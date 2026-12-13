# A computable identity test for differential charts

The [paper](https://doi.org/10.5281/zenodo.25163620) describes the precision problem in Theorem 2.1 and the test on a chosen patch in §4.1.

The [single comparison](RegistryChallenge.lean) reduces an identity on a given real differential chart to one integer polynomial equality at a marked sample. The derivative cutoff and the reduction are Turing-computable. At the zero initial state this yields a decision procedure with no further input. General initial states require exactly the ability to decide polynomial equality there.

The [guide](WHAT_TO_READ.md) describes the hypotheses on solutions, the scope of the result and the 30 supporting declarations. The full first-order decidability theorems require further inputs.

## How to verify

Install Lean through elan, Git, Python 3, Bash and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first build downloads the pinned dependencies. The statement file contains one intentional comparison placeholder. The proof and supporting library have none. The final line is

```text
Verified 31 mapped declarations, including 1 standalone comparison target.
```

Run `lake comparator` in this directory to compare the proof with the independent statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
