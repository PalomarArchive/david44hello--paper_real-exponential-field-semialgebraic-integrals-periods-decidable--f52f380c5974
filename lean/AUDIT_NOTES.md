# Scope of the verification

The [comparison](comparator.json) selects only `ChartIdentity.computable_chart_identity`. The independent Challenge contains one intentional placeholder. Its public definitions are repeated in the Solution. The Solution uses Mathlib alone. The semantic conditions are stated in `chart` and `correctAt`. The latter requires correctness for every actual solution at the fixed state. See the [guide](WHAT_TO_READ.md).

[Audit.lean](Audit.lean) requests reports for that result and 30 supporting declarations. [PrintAxioms.lean](PrintAxioms.lean) displays the compared theorem and its dependencies. Only propositional extensionality, classical choice and quotient soundness are permitted.

The [supporting catalog](RealPeriodDecidability/Paper/Statements.lean) has 20 results without external input records and 10 deductions from [explicit inputs](RealPeriodDecidability/Defs/Hypotheses.lean). In particular, its precision deduction takes both semidecisions, approximation and Miller's criterion. The exponential transfer uses sound and complete proof search and existence of quantifier elimination. The integral and volume reductions take the translations and the target decider. The chart identity theorem does not discharge all of these premises.

After the [build and audit](README.md), `lake comparator --paranoid` runs the extended comparison. For separate replay of the solution and library use `bash scripts/kernel_replay.sh` with ripgrep, GNU time and the Lean checkers installed. That script runs the default and paranoid Lean checkers, Lean4Lean, NanoDa, con-leche and con-ron. The independent statement module stays outside the solution replay.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
