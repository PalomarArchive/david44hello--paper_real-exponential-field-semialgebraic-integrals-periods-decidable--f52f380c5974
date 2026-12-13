# From an identity on a patch to one polynomial at a point

## What the procedure reads

[ChartIdentity.computable_chart_identity](RegistryChallenge.lean) is the sole comparison. Fix n state variables and s directions. The input consists of s polynomial vector fields Fⱼ in the state variables and one polynomial P. Integer coefficients are represented by sums of signed monomials. A monomial is a word of variable indices, and the empty word represents 1.

The [compiler](RegistrySolution.lean) reads only this finite input and returns a polynomial Q in the same variables. Both the derivative cutoff and the compiler have Mathlib `Computable` proofs. The dimensions are fixed for each such procedure. The cutoff uses n and the maximum written monomial lengths of P and the fields, independently of s. Cancellations can make the actual degrees lower.

## What the output means

Suppose U is a connected open subset of real s-space with a marked point a. The state y on U and a nowhere-zero scalar rate r are continuous. Along each line in direction v, the derivative of y at a point x of U is

```text
r(x) times the sum over j of v_j F_j(y(x)).
```

A common nonvanishing denominator can be handled by taking its reciprocal as the rate. The fields need not commute. The result applies wherever an actual solution satisfies these equations. Neither the rate nor the real point is encoded as part of the compiler input.

**Q vanishes at y(a) exactly when P vanishes throughout y(U).** Fixing b = y(a), a computable Boolean procedure correct for every such solution exists exactly when vanishing of integer polynomials at b is decidable. The reverse direction uses the constant chart at b with all fields zero. At b = 0 the polynomial equality test simply counts positive and negative constant terms. Inconsistent systems impose no correctness condition on a Boolean answer.

For an example, take y(t) = (t, exp(t) − 1), rate 1, and P = Y − X. The field is (1, 1 + Y). At zero both P and its first derivative vanish. The second derivative has value 1, so the identity fails. With the field (1 + Y, 1 + Y) and solution (exp(t) − 1, exp(t) − 1), the same identity holds. These examples illustrate why the compiler uses the equations as well as P.

## Why the search ends

1. Starting with P, retain the current list and append each derivative of every member under every Fⱼ. Write B and d for the two input degree bounds. At level i all resulting polynomials have degree at most B + i d. All orders of differentiation occur.
2. At every strict increase of the ideal, choose a new generator and minimize the graded lexicographic leading monomial modulo the preceding ideal. No earlier chosen head divides it. Otherwise a subtraction cancels the head and contradicts minimality. This adapts the [uniform pullback proof](https://github.com/david44hello/paper_morton-silverman-projective-plane-dynamical-lang/blob/aee9c8771daeb82417fcd9bbbe517233562679cd/lean/RegistrySolution.lean) to a family of derivations.
3. The procedure enumerates finite lists of exponent vectors. At position i each coordinate ranges from 0 to B + i d. Discard extensions whenever an earlier vector is componentwise at most a later vector. Dickson's lemma rules out an infinite surviving sequence. Compactness of the product of finite boxes gives one finite length at which no list survives. The emptiness test is primitive recursive, so Mathlib's `Computable.find` gives a computable cutoff. The proof uses minimal representatives, but the procedure never has to compute them.
4. The resulting redundant level makes the generated ideal closed under all the derivations by the product rule. The compiler forms the sum of the squares of the polynomial list at the cutoff, counting repetitions. The search can be very large.

## Why one sample suffices

If P vanishes throughout the chart, differentiation in each coordinate direction and cancellation of the nonzero rate show that every member of the list vanishes. Conversely, Q vanishing at the sample forces every summand to vanish there. Differential closure expresses the derivatives of the finite list as polynomial linear combinations of its members. Along each compact segment in U the evaluated list satisfies a linear differential system with bounded coefficients. Mathlib's Grönwall inequality propagates zero along the segment. Small balls give openness of the simultaneous zero set in U. Continuity gives closedness, and connectedness finishes the proof. No analyticity assumption is needed.

## Relation to the paper

Section 4.1 tests identities on a chosen patch with a known sample as part of a larger search. The present theorem treats the polynomial directional systems specified above. It does not construct charts from arbitrary period data, decide compatibility of the fields, find a sample on the unknown implicit graph of §4.2 or decide arbitrary period constants. The full Precision Theorem and the first-order decidability of the expanded real fields are outside the comparison.

The [supporting library](RealPeriodDecidability/Paper/Statements.lean) includes the Euler–Sylvester recurrence, algebraic and analytic estimates, and computability deductions from [specified inputs](RealPeriodDecidability/Defs/Hypotheses.lean). See the [claim map](CLAIM_MAP.tsv) and [audit notes](AUDIT_NOTES.md).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
