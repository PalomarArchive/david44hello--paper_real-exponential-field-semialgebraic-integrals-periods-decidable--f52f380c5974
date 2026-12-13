/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Computability.RE
public import Mathlib.Computability.Reduce
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Topology.MetricSpace.Contracting

/-! # Core Pure-Mathlib Definitions for *The Real Exponential Field Expanded by Semialgebraic Integrals and Restricted Periods Is Decidable*

Provides the pure-Mathlib definitions appearing in the unconditional engines and
computability-based main theorem statements across Sections 1--7. -/

@[expose] public section
noncomputable section

namespace RealPeriodDecidability

open Matrix Finset

/-! ### 1. Matrix derivations, Sylvester operator, finite Neumann inverse, and jet recursions (§§3, 5.2) -/

/-- Entrywise application of a derivation `D` to a square matrix. -/
def matDeriv {R : Type*} [CommRing R] {r : ℕ}
    (D : Derivation ℤ R R) (M : Matrix (Fin r) (Fin r) R) : Matrix (Fin r) (Fin r) R :=
  M.map D

/-- The Sylvester linear operator `X ↦ X * N - A * X` on `r × r` matrices (Section 5.2). -/
def sylvesterOp {R : Type*} [CommRing R] {r : ℕ}
    (A N : Matrix (Fin r) (Fin r) R) :
    Matrix (Fin r) (Fin r) R →ₗ[R] Matrix (Fin r) (Fin r) R where
  toFun X := X * N - A * X
  map_add' X Y := by
    rw [add_mul, mul_add, add_sub_add_comm]
  map_smul' c X := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_sub, RingHom.id_apply]

/-- The explicit finite Neumann-series inverse `(q · Id + L)⁻¹` of length `2r - 1` (eq. (5.6)). -/
def neumannInv {R : Type*} [CommRing R] [Algebra ℚ R] {r : ℕ}
    (A N : Matrix (Fin r) (Fin r) R) (q : ℕ) (Y : Matrix (Fin r) (Fin r) R) :
    Matrix (Fin r) (Fin r) R :=
  ∑ t ∈ Finset.range (2 * r - 1),
    ((-1 : R) ^ t * (algebraMap ℚ R ((q : ℚ)⁻¹)) ^ (t + 1)) •
      ((sylvesterOp A N) ^ t) Y

/-- Recursive jet solution to the normal-order Euler--Sylvester equation
`q • F_q + L_0(F_q) = ∑_{j=0}^{q-1} A_{j+1} * F_{q - 1 - j}` from `F₀` and connection jets `A`. -/
def eulerSylvesterJet {R : Type*} [CommRing R] [Algebra ℚ R] {r : ℕ}
    (A : ℕ → Matrix (Fin r) (Fin r) R) (N F₀ : Matrix (Fin r) (Fin r) R) :
    ℕ → Matrix (Fin r) (Fin r) R
  | 0 => F₀
  | q + 1 =>
      neumannInv (A 0) N (q + 1)
        (∑ j ∈ Finset.range (q + 1), A (j + 1) * eulerSylvesterJet A N F₀ (q - j))

/-- Recursive jet solution for the inverse matrix `D(z) = C(z)⁻¹` from `C(z) * D(z) = 1`. -/
def matrixInvJet {R : Type*} [CommRing R] {r : ℕ}
    (C : ℕ → Matrix (Fin r) (Fin r) R) (D₀ : Matrix (Fin r) (Fin r) R) :
    ℕ → Matrix (Fin r) (Fin r) R
  | 0 => D₀
  | q + 1 =>
      -(D₀ * ∑ j ∈ Finset.range (q + 1), C (j + 1) * matrixInvJet C D₀ (q - j))

/-! ### 2. Iterated derivation-ideal chain (§4.1) -/

/-- One stabilization step adjoining `D_j(I)` for all `j : Fin s` to an ideal `I`. -/
def derivationStep {R : Type*} [CommRing R] {s : ℕ}
    (D : Fin s → Derivation ℤ R R) (I : Ideal R) : Ideal R :=
  I ⊔ ⨆ j : Fin s, Ideal.span (D j '' (I : Set R))

/-- The ascending chain of ideals `I₀ = I`, `I_{k+1} = derivationStep D I_k` (§4.1). -/
def derivationIdealSeq {R : Type*} [CommRing R] {s : ℕ}
    (D : Fin s → Derivation ℤ R R) (I : Ideal R) : ℕ → Ideal R
  | 0 => I
  | k + 1 => derivationStep D (derivationIdealSeq D I k)

/-! ### 3. Stereographic half-circle arcs for the Cauchy boundary torus (§5.3) -/

/-- Right counterclockwise algebraic half-circle parametrization `γ_{j,0}(t)` on `[-1, 1]`. -/
def stereographicRight (ρ t : ℝ) : ℂ :=
  ⟨ρ * (1 - t ^ 2) / (1 + t ^ 2), ρ * (2 * t) / (1 + t ^ 2)⟩

/-- Left counterclockwise algebraic half-circle parametrization `γ_{j,1}(t) = -γ_{j,0}(t)`. -/
def stereographicLeft (ρ t : ℝ) : ℂ :=
  -(stereographicRight ρ t)

/-! ### 4. Rotated right-half-plane argument using only `arctan|_{[-1, 1]}` (§6.2) -/

/-- The rational quotient passed to `Real.arctan` in `argPlus` (always in `[-1, 1]` for `u > 0`). -/
def argPlusInput (u v : ℝ) : ℝ :=
  if |v| ≤ u then v / u else u / v

/-- Piecewise right-half-plane principal argument `arg₊(u, v) ∈ (-π/2, π/2)` evaluated solely
via `Real.arctan` on `[-1, 1]` (Theorem 6.4, Section 6.2). -/
def argPlus (u v : ℝ) : ℝ :=
  if |v| ≤ u then Real.arctan (v / u)
  else if u < v then Real.pi / 2 - Real.arctan (u / v)
  else -(Real.pi / 2) - Real.arctan (u / v)

/-! ### 5. Sum-of-squares polar locus (§6.2), encoded rationals, and functional graphs (§§1.1, 6.3) -/

/-- Homogeneous degree-`2M₀` sum-of-squares polar polynomial `F_λ(Z)` (Section 6.2, eq. (6.2)). -/
def sosPolar {t N : ℕ} (g : Fin t → (Fin (N + 1) → ℝ) → ℝ)
    (d : Fin t → ℕ) (M₀ : ℕ) (Z : Fin (N + 1) → ℝ) : ℝ :=
  ∑ a : Fin t, (g a Z) ^ 2 * (∑ i : Fin (N + 1), (Z i) ^ 2) ^ (M₀ - d a)

/-- Real value of a `Primcodable`-encoded rational pair `(p, d) : ℤ × ℕ` denoting `p / (d + 1)`. -/
def ratCodeVal (r : ℤ × ℕ) : ℝ :=
  (r.1 : ℝ) / ((r.2 : ℝ) + 1)

/-- Single-valuedness (functionality) of a graph relation `R : α → β → Prop`. -/
def IsFunctionalRel {α β : Type*} (R : α → β → Prop) : Prop :=
  ∀ a y₁ y₂, R a y₁ → R a y₂ → y₁ = y₂

/-- Convergence domain predicate `Conv_Φ(a) ↔ ∃ y, I_Φ(a, y)` (Definition 1.1). -/
def ConvPred {α β : Type*} (R : α → β → Prop) (a : α) : Prop :=
  ∃ y, R a y

/-! ### 6. Rising factorials and hypergeometric Maclaurin coefficients (§7.3) -/

/-- Rising factorial (Pochhammer symbol) `(x)_n = x (x + 1) ⋯ (x + n - 1)`. -/
def risingFact {R : Type*} [Semiring R] (x : R) : ℕ → R
  | 0 => 1
  | n + 1 => risingFact x n * (x + (n : R))

/-- Maclaurin coefficient `c_n = ∏_{j=1}^p (a_j)_n / (b_j)_n` of `{}_p F_{p-1}` (with `b_p = 1`). -/
def hypergeomCoeff {p : ℕ} (a b : Fin p → ℚ) (n : ℕ) : ℚ :=
  ∏ j : Fin p, risingFact (a j) n / risingFact (b j) n

end RealPeriodDecidability
end
