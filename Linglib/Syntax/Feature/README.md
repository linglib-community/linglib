# `Linglib/Syntax/Feature/`: person, number, gender and case

A *feature* here is a category of inflection with a set of values, as number has the singular and
the plural. The word is descriptive. A directory here does not claim that grammars have a
primitive feature of that name, which is disputed for case and for others.

## What goes here

- **The values of a feature**, in the `Basic.lean` or `Defs.lean` of its directory.
- **Theory about one feature**: how its values decompose, which of them a language has, and how a
  noun or a noun phrase comes to bear one. It sits beside the values because it is about the same
  object. This costs nothing to a file that needs only the values, since imports name files and
  not directories.
- **What the features share**: bundles of them (`Agreement.lean`), slots that a value may fill
  (`Slot.lean`) and feature structures (`Structure.lean`).

## What goes elsewhere

- **A relation that involves several features**, such as agreement: `Syntax/Agreement/`.
- **An account on which the feature is something else**, such as a syntactic head or a category:
  the directory of its framework, or its study. It can still use the values here as labels, as
  `Studies/Caha2009.lean` uses those of case.

## Case

Person, number and gender are mostly properties of a noun and its referent. Case comes from the
place of the noun phrase in the clause, so its theory has more syntax in it, and could be taken for
a subject of its own. It is here because it is still theory about one feature. `Case/Assignment.lean`
and `Case/Dependent.lean` say which value fills the case slot of a noun phrase, and are built on
`Slot.lean`, so they do assume that case is a feature that can be valued. Accounts that deny this
are named in `Case/Basic.lean`.

| File in `Case/` | Holds |
|---|---|
| `Basic`, `Spatial`, `Function` | the values, and the functions they are named for |
| `Assignment` | case rules and their passes over a domain, for any values |
| `Dependent` | dependent case: the high, the low and the elsewhere rule |
| `Alignment` | what relates case to alignment, so that the other files need not import it |
