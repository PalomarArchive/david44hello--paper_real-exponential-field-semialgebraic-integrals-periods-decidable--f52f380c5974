-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Computability.RE
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.Reduce
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Connected.Basic
public import Mathlib.RingTheory.Ideal.Span

/-!
# Deciding polynomial identities on marked differential charts

A supplement to the precision problem of Theorem 2.1, specifically the
identity test on a chosen patch in §4.1. The reduction uses a single
polynomial equality at a known sample. It applies to actual solutions
and does not require an analytic continuation procedure.
-/

@[expose] public section
namespace ChartIdentity

open MvPolynomial
variable {n s : ℕ}

/-- A sign (true for positive) and a word of variable indices.
Repeated summands encode arbitrary integer coefficients. -/
abbrev Term (n : ℕ) := Bool × List (Fin n)
abbrev Code (n : ℕ) := List (Term n)
abbrev Fields (s n : ℕ) := Fin s → Fin n → Code n
abbrev Input (s n : ℕ) := Fields s n × Code n
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ
abbrev Vec (n : ℕ) := Fin n → ℝ

noncomputable def term (u : Term n) : Poly n :=
  (if u.1 then 1 else -1) * (u.2.map X).prod

noncomputable def poly (p : Code n) : Poly n := (p.map term).sum

noncomputable def value (p : Code n) (b : Vec n) : ℝ := eval b (poly p)

/-- Derivation with the prescribed polynomial right-hand sides. -/
noncomputable def D (F : Fields s n) (j : Fin s) : Derivation ℝ (Poly n) (Poly n) :=
  mkDerivation ℝ (fun i => poly (F j i))

/-- Cumulative lists. Repetitions do not change the vanishing test. -/
noncomputable def jets (F : Fields s n) (P : Poly n) : ℕ → List (Poly n)
  | 0 => [P]
  | k+1 => jets F P k ++ (jets F P k).flatMap fun p =>
      (List.finRange s).map fun j => D F j p

/-- The maximal written total degree, allowing cancellation. -/
def size (p : Code n) : ℕ := p.foldr (fun a r => max a.2.length r) 0

def limits (q : Input s n) : ℕ × ℕ :=
  (size q.2, size ((List.finRange s).flatMap fun j =>
    (List.finRange n).flatMap fun i => q.1 j i))

/-- The directional system on an open patch. The continuous scalar rate
can be the reciprocal of a common nonvanishing denominator. -/
def chart (F : Fields s n) (U : Set (Vec s)) (y : Vec s → Vec n) (rate : Vec s → ℝ) : Prop :=
  IsOpen U ∧ IsPreconnected U ∧ ContinuousOn y U ∧ ContinuousOn rate U ∧
  (∀ x ∈ U, rate x ≠ 0) ∧
  ∀ (x v : Vec s) (t : ℝ), x + t • v ∈ U → ∀ i : Fin n,
    HasDerivAt (fun u : ℝ => y (x + u • v) i)
      (rate (x + t • v) * ∑ j, v j * value (F j i) (y (x + t • v))) t

/-- A procedure need be correct only on actual solutions at the given state.
No existence or uniqueness of a solution is part of the input. -/
def correctAt (b : Vec n) (answer : Input s n → Bool) : Prop :=
  ∀ (q : Input s n) (U : Set (Vec s)) (y : Vec s → Vec n) (rate : Vec s → ℝ)
    (a : Vec s), chart q.1 U y rate → a ∈ U → y a = b →
      (answer q = true ↔ ∀ x ∈ U, value q.2 (y x) = 0)

noncomputable def generated (l : List (Poly n)) : Ideal (Poly n) :=
  Ideal.span {p | p ∈ l}

/-- For each state dimension a Turing-computable derivative cutoff depends
only on the two written degree bounds. In each base dimension a computable
map sends a system and test polynomial to a single sum of squares. The ideal
at the cutoff is closed under each of the specified derivations. On a connected open
patch satisfying the directional equations with a common continuous nonzero
rate, the output vanishes at a marked sample exactly when the input vanishes
identically. At a fixed initial state, existence of a computable decision
procedure on all such solutions is equivalent to decidability of polynomial
equality at that state. At zero this is unconditional. No commutation,
analyticity, degree cutoff or identity oracle is supplied. -/
theorem computable_chart_identity (n : ℕ) :
    ∃ cutoff : ℕ × ℕ → ℕ, Computable cutoff ∧
    ∀ s : ℕ, ∃ build : Input s n → Code n, Computable build ∧
      (∀ q : Input s n,
        let J := jets q.1 (poly q.2) (cutoff (limits q))
        poly (build q) = (J.map (fun p => p ^ 2)).sum ∧
        (∀ j p, p ∈ generated J → D q.1 j p ∈ generated J) ∧
        ∀ (U : Set (Vec s)) (y : Vec s → Vec n) (rate : Vec s → ℝ) (a : Vec s),
          chart q.1 U y rate → a ∈ U →
          (value (build q) (y a) = 0 ↔ ∀ x ∈ U, value q.2 (y x) = 0)) ∧
      (∀ b : Vec n, (∃ answer : Input s n → Bool, Computable answer ∧ correctAt b answer) ↔
        ComputablePred (fun p : Code n => value p b = 0)) ∧
      (∃ answer : Input s n → Bool, Computable answer ∧ correctAt 0 answer) := by
  sorry

end ChartIdentity
