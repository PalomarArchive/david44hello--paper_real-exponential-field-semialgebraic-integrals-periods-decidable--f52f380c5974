# One polynomial equality decides an identity on a differential chart

For a given connected real differential chart, Lean proves that a single polynomial test at any marked sample suffices to check an identity throughout the chart. A Turing-computable procedure builds the test from the polynomial equations and the proposed identity. It never sees the solution or the sample.

This gives an unconditional decision procedure at the zero state. At any fixed state, deciding all these chart identities is equivalent to deciding integer polynomial equality at that state.

[Paper](https://doi.org/10.5281/zenodo.25163620) · [How to verify](lean/README.md) · [Statement](lean/RegistryChallenge.lean) · [Proof](lean/RegistrySolution.lean) · [Guide](lean/WHAT_TO_READ.md)

The single comparison supplements the test on a chosen patch in §4.1, used in the proof of Theorem 2.1. Finding a sample on an unknown implicit graph and deciding the full first-order theories remain outside this result. The supporting library contains 30 further declarations.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
