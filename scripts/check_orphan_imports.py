#!/usr/bin/env python3
"""Detect import statements in tracked .lean files that reference untracked
or missing Lean modules — the pattern that builds clean locally but breaks
CI on a fresh checkout.

Usage:
    python3 scripts/check_orphan_imports.py
        Exits 0 with "OK" if every import of one of this repository's modules
        (`Linglib.X.Y`, `Studies.X`) resolves to a git-tracked file.
        Exits 1 with a list of orphan imports otherwise.

Install as a pre-push hook:
    cp scripts/git-hooks/pre-push .git/hooks/pre-push
    chmod +x .git/hooks/pre-push
    # or set core.hooksPath = scripts/git-hooks for the whole hook dir.

Background: at 0.230.799 and 0.230.801, two CI failures landed because
`Linglib.lean` import lines pointed to files that existed on the author's
machine but were never `git add`ed (`ParasiticAttitudes`,
`VerbMovementParameter`, ...). `lake build` succeeds locally because the
file is on disk; CI fails because the file is not in the git index.
This check closes that gap.

The same pass checks the layering of imports: no shared file of `Linglib/Syntax/` or
`Linglib/Morphology/` imports a framework, no framework of syntax imports another and no framework
of morphology imports another, and nothing in `Linglib/Data/` imports outside `Linglib/Core/` and
`Linglib/Data/`.

It also rejects circles between folders. The folders inside `Linglib/Syntax/`, `Linglib/Semantics/`
and `Linglib/Morphology/` can be read in an order in which each imports only earlier ones, and a
circle is a set of folders that no order puts right. Those three folders do import each other, so
only the folders inside them are compared.

Dependencies: pure stdlib + `git`.
"""

import re
import subprocess
import sys
from collections import deque
from pathlib import Path


IMPORT_RE = re.compile(
    r'^\s*(?:(?:public|private)\s+)?(?:meta\s+)?import\s+(?:all\s+)?((?:Linglib|Studies)(?:\.[A-Za-z0-9_]+)+)\s*$')


# The frameworks of syntax, each a directory of `Linglib/Syntax/`, and the frameworks of
# morphology, each a directory of `Linglib/Morphology/`. A framework of morphology may build on
# one of syntax.
SYNTAX_FRAMEWORKS = ("Minimalist", "HPSG", "CCG", "DependencyGrammar", "ConstructionGrammar",
                     "Mereological")
MORPHOLOGY_FRAMEWORKS = ("DistributedMorphology", "Nanosyntax", "ParadigmFunctionMorphology",
                         "ConstructionMorphology")


def framework_of(module: str) -> str | None:
    """The framework a module belongs to, or None for a module shared by all of them."""
    parts = module.split(".")
    if len(parts) >= 3 and parts[1] == "Syntax" and parts[2] in SYNTAX_FRAMEWORKS:
        return parts[2]
    if len(parts) >= 3 and parts[1] == "Morphology" and parts[2] in MORPHOLOGY_FRAMEWORKS:
        return parts[2]
    return None


def layering_error(importer: str, imported: str) -> str | None:
    """Why `importer` may not import `imported`, or None when it may.

    A file of `Linglib/Syntax/` or `Linglib/Morphology/` outside the frameworks is shared by
    them, and one framework of syntax or of morphology does not build on another of its kind.
    `Linglib/Data/` holds observations and coding schemes that theory files import, so it
    imports no theory itself."""
    if importer.startswith("Linglib.Data.") and not imported.startswith(
            ("Linglib.Data.", "Linglib.Core.")):
        return "a file of Data imports outside Core and Data"
    target = framework_of(imported)
    if target is None:
        return None
    source = framework_of(importer)
    if importer.startswith("Linglib.Syntax.") and source is None:
        return f"a shared file of Syntax imports the framework {target}"
    if importer.startswith("Linglib.Morphology.") and source is None:
        return f"a shared file of Morphology imports the framework {target}"
    for frameworks in (SYNTAX_FRAMEWORKS, MORPHOLOGY_FRAMEWORKS):
        if source in frameworks and target in frameworks and source != target:
            return f"the framework {source} imports the framework {target}"
    return None


# The top folders whose inner folders are compared one by one. Any other top folder is one unit.
DIVIDED = ("Syntax", "Semantics", "Morphology")

# Folders that may import each other, each set read as one unit. An argument frame stores the
# adposition a verb selects, and a verb's entry stores its frames.
READ_TOGETHER = (frozenset({"Syntax/ArgumentFrame", "Syntax/Category"}),)


def folder_of(module: str) -> str:
    """The unit of the reading order a module belongs to, such as `Syntax/Person` or `Core`. A file
    directly inside a divided folder is a unit of its own."""
    parts = module.split(".")
    if parts[0] != "Linglib" or len(parts) < 3:
        return parts[0]
    folder = "/".join(parts[1:3]) if parts[1] in DIVIDED else parts[1]
    for together in READ_TOGETHER:
        if folder in together:
            return " and ".join(sorted(together))
    return folder


def folder_circles(imports: list[tuple[str, str]]) -> list[list[tuple[str, str]]]:
    """Shortest circles of folders, each as one import for every step, given the pairs of an importing
    and an imported module. Circles that share a folder with one already listed are left out."""
    steps: dict[str, dict[str, tuple[str, str]]] = {}
    for importer, imported in sorted(imports):
        source, target = folder_of(importer), folder_of(imported)
        if source != target:
            steps.setdefault(source, {}).setdefault(target, (importer, imported))
    circles = []
    for start in sorted(steps):
        came_from: dict[str, str] = {}
        queue = deque([start])
        while queue and start not in came_from:
            folder = queue.popleft()
            for target in steps.get(folder, {}):
                if target not in came_from:
                    came_from[target] = folder
                    queue.append(target)
        if start in came_from:
            circle, folder = [], start
            while not circle or folder != start:
                circle.append(steps[came_from[folder]][folder])
                folder = came_from[folder]
            circles.append(circle[::-1])
    listed: set[str] = set()
    distinct = []
    for circle in sorted(circles, key=len):
        folders = {folder_of(importer) for importer, _ in circle}
        if not folders & listed:
            distinct.append(circle)
            listed |= folders
    return distinct


def tracked_lean_files() -> set[str]:
    """All .lean paths tracked by git, relative to repo root."""
    out = subprocess.check_output(
        ['git', 'ls-files', '*.lean'],
        text=True,
        cwd=_repo_root(),
    )
    return set(out.strip().splitlines())


def _repo_root() -> Path:
    out = subprocess.check_output(['git', 'rev-parse', '--show-toplevel'], text=True)
    return Path(out.strip())


def file_to_module(path: str) -> str:
    """Linglib/Data/Examples/Schema.lean -> Linglib.Data.Examples.Schema"""
    if not path.endswith('.lean'):
        raise ValueError(f"not a .lean path: {path}")
    return path[:-len('.lean')].replace('/', '.')


def main() -> int:
    root = _repo_root()
    tracked = tracked_lean_files()
    tracked_modules = {file_to_module(f) for f in tracked}

    errors: list[tuple[str, int, str]] = []  # (file, line_no, missing_module)
    layering: list[tuple[str, int, str, str]] = []  # (file, line_no, module, reason)
    imports: list[tuple[str, str]] = []  # (importing module, imported module)
    for rel_path in sorted(tracked):
        full = root / rel_path
        try:
            text = full.read_text(encoding='utf-8')
        except (FileNotFoundError, UnicodeDecodeError):
            continue
        for line_no, line in enumerate(text.splitlines(), start=1):
            m = IMPORT_RE.match(line)
            if not m:
                continue
            mod = m.group(1)
            if mod not in tracked_modules:
                errors.append((rel_path, line_no, mod))
            imports.append((file_to_module(rel_path), mod))
            why = layering_error(file_to_module(rel_path), mod)
            if why:
                layering.append((rel_path, line_no, mod, why))

    if errors:
        print("ORPHAN IMPORTS DETECTED", file=sys.stderr)
        print("", file=sys.stderr)
        for f, line, mod in errors:
            print(f"  {f}:{line}: imports untracked module {mod}", file=sys.stderr)
        print("", file=sys.stderr)
        print(
            "These imports reference Lean modules whose files are not tracked by git.\n"
            "lake build passes locally (the file exists on disk) but CI will fail on\n"
            "a clean checkout. Either:\n"
            "  (a) git add the missing files, or\n"
            "  (b) remove the import lines from the importing file(s)",
            file=sys.stderr,
        )
        return 1

    if layering:
        print("IMPORTS AGAINST THE LAYERING", file=sys.stderr)
        print("", file=sys.stderr)
        for f, line, mod, why in layering:
            print(f"  {f}:{line}: {why} ({mod})", file=sys.stderr)
        print("", file=sys.stderr)
        print(
            "A framework's map into a shared type lives in the framework, in a file named for\n"
            "the type. Move the declaration that needs the import into the framework.",
            file=sys.stderr,
        )
        return 1

    circles = folder_circles(imports)
    if circles:
        print("FOLDERS THAT IMPORT EACH OTHER IN A CIRCLE", file=sys.stderr)
        for circle in circles:
            print("", file=sys.stderr)
            for importer, imported in circle:
                print(f"  {folder_of(importer)} -> {folder_of(imported)}: "
                      f"{importer} imports {imported}", file=sys.stderr)
        print("", file=sys.stderr)
        print(
            "No order of reading puts these folders right. Cut one of the imports, or move the\n"
            "declaration that needs it to the folder read later.",
            file=sys.stderr,
        )
        return 1

    print(f"OK: {len(tracked)} tracked .lean files, no orphan imports, "
          "no circles between folders")
    return 0


if __name__ == '__main__':
    sys.exit(main())
