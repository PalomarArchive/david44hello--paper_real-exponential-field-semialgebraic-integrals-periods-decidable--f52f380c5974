/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import RealPeriodDecidability.Defs.Basic
public import RealPeriodDecidability.Defs.Hypotheses
import RealPeriodDecidability.Proofs.LaneA_TransversalityCert
import RealPeriodDecidability.Proofs.LaneA_EulerSylvesterCauchy
import RealPeriodDecidability.Proofs.LaneB_ExpAndKZ
import RealPeriodDecidability.Proofs.LaneB_SpecialFunctions

/-! # Paper Statements for *The Real Exponential Field Expanded by Semialgebraic Integrals and Restricted Periods Is Decidable*

Supporting results from Sections 1–7. These include the Euler–Sylvester
recursion and Turing-computability deductions from the explicit inputs in
`RealPeriodDecidability/Defs/Hypotheses.lean`. -/

@[expose] public section
noncomputable section

namespace RealPeriodDecidability

open Matrix Finset

/-! ### Sections 1--4: Transversality, Precision Certification, Sample Equality, and Restricted Decidability -/

/-- **Section 3 (Flatness & Discrepancy 1-Form Identity).**
For invertible matrices `c, σ` over a differential ring with `∇c = dc - A c = 0`, the discrepancy
`Ψ = c⁻¹ σ` satisfies `Ω = Ψ⁻¹ dΨ = σ⁻¹ (dσ - A σ)`. -/
theorem discrepancy_omega_eq_nabla
    {R : Type*} [CommRing R] {r : ℕ}
    (D : Derivation ℤ R R) (A c cInv σ σInv : Matrix (Fin r) (Fin r) R)
    (hc1 : c * cInv = 1) (hc2 : cInv * c = 1)
    (hσ1 : σ * σInv = 1) (hσ2 : σInv * σ = 1)
    (hflat : matDeriv D c = A * c) :
    (σInv * c) * matDeriv D (cInv * σ) = σInv * (matDeriv D σ - A * σ) :=
  discrepancy_omega_eq_nabla_proved D A c cInv σ σInv hc1 hc2 hσ1 hσ2 hflat

/-- **Lemma 3.1 Core (Transversality Tangent-Sum, Dimension Formula, and Realification Averaging).** -/
theorem transversality_tangent_sum_and_realification
    {K TE L E : Type*} [Field K]
    [AddCommGroup TE] [Module K TE] [FiniteDimensional K TE]
    [AddCommGroup L] [Module K L] [FiniteDimensional K L]
    [AddCommGroup E] [Module ℂ E] :
    (∀ (Ω : TE →ₗ[K] L) (TW : Submodule K TE),
      LinearMap.range Ω ≤ TW.map Ω →
      TW ⊔ LinearMap.ker Ω = ⊤ ∧
      Module.finrank K TE =
        Module.finrank K (LinearMap.ker Ω) + Module.finrank K (LinearMap.range Ω)) ∧
    (∀ (τ : E →ₛₗ[starRingEnd ℂ] E) (W Γ : Submodule ℂ E),
      (∀ x, τ (τ x) = x) →
      (∀ x ∈ W, τ x ∈ W) →
      (∀ x ∈ Γ, τ x ∈ Γ) →
      W ⊔ Γ = ⊤ →
      ∀ v : E, τ v = v →
        ∃ w ∈ W, ∃ g ∈ Γ, τ w = w ∧ τ g = g ∧ v = w + g) :=
  transversality_tangent_sum_and_realification_proved

/-- **Section 3 (Maurer--Cartan Lie Bracket Closure & Jacobi Identity).** -/
theorem maurer_cartan_bracket_closure
    {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (d A₀ : Submodule K A)
    (hA₀_mul : ∀ u ∈ A₀, ∀ v ∈ A₀, u * v ∈ A₀)
    (hMC : ∀ u ∈ d ⊓ A₀, ∀ v ∈ d ⊓ A₀, u * v - v * u ∈ d) :
    (∀ u ∈ d ⊓ A₀, ∀ v ∈ d ⊓ A₀, u * v - v * u ∈ d ⊓ A₀) ∧
    (∀ u v w : A,
      (u * (v * w - w * v) - (v * w - w * v) * u) +
      (v * (w * u - u * w) - (w * u - u * w) * v) +
      (w * (u * v - v * u) - (u * v - v * u) * w) = 0) :=
  maurer_cartan_bracket_closure_proved d A₀ hA₀_mul hMC

/-- **Lemma 3.1 (Transversality Lemma; Section 3).**
Given the split inputs from `[ZP]`, `[LL26]`, `[BPS12]` and the smooth `H`-torsor `E → S`,
`T_p W + T_p Γ = T_p E`, `dim E = dim S + dim H`, and the real fixed-point tangent spaces
satisfy the same sum equality. -/
theorem lem_3_1_transversality (inp : TransversalityInputs) :
    inp.TW ⊔ inp.TGamma = ⊤ ∧
    Module.finrank ℂ inp.TE = inp.dimS + inp.dimH ∧
    (∀ v : inp.TE, inp.tau v = v →
      ∃ w ∈ inp.TW, ∃ g ∈ inp.TGamma,
        inp.tau w = w ∧ inp.tau g = g ∧ v = w + g) :=
  lem_3_1_transversality_proved inp

/-- **Section 4.1 (Noetherian Derivation-Stable Ideal Stabilization & Finite-Generator Closure).** -/
theorem derivation_ideal_stabilizes
    {R : Type*} [CommRing R] [IsNoetherianRing R] {s : ℕ}
    (D : Fin s → Derivation ℤ R R) (I : Ideal R) :
    Monotone (derivationIdealSeq D I) ∧
    (∃ N : ℕ,
      I ≤ derivationIdealSeq D I N ∧
      derivationIdealSeq D I (N + 1) = derivationIdealSeq D I N ∧
      ∀ (j : Fin s) (x : R), x ∈ derivationIdealSeq D I N → D j x ∈ derivationIdealSeq D I N) ∧
    (∀ (S : Set R) (J : Ideal R), J = Ideal.span S →
      (∀ (j : Fin s), ∀ g ∈ S, D j g ∈ J) →
      ∀ (j : Fin s) (x : R), x ∈ J → D j x ∈ J) :=
  derivation_ideal_stabilizes_proved D I

/-- **Section 4.2 (Local Contraction Zero Witness on `Q`, Ideal Witness Soundness, & Codimension).**
(1) If `T(z) = z - A(g z)` maps a nonempty closed subset `Q` of a complete normed space into `Q`
and is a `K`-contraction on `Q` alone (`K < 1`), with injective additive `A`, then `g` has a
unique zero in `Q`;
(2) If `b * f ∈ I ⊔ J` in an integral domain, `eval` vanishes on `I` and `J`, and `eval b ≠ 0`,
then `eval f = 0`;
(3) Codimension arithmetic: `r = s + h - w` and `w - h = d` imply `s - r = d`. -/
theorem contraction_unique_zero_and_witness_sound
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {R D : Type*} [CommRing R] [CommRing D] [IsDomain D] :
    (∀ (Q : Set E), Q.Nonempty → IsClosed Q →
      ∀ (A : E →+ E), Function.Injective A → ∀ (g : E → E) (K : NNReal),
      K < 1 →
      Set.MapsTo (fun z => z - A (g z)) Q Q →
      (∀ x ∈ Q, ∀ y ∈ Q, edist (x - A (g x)) (y - A (g y)) ≤ K * edist x y) →
      ∃! z ∈ Q, g z = 0) ∧
    (∀ (eval : R →+* D) (I J : Ideal R) (b f : R),
      b * f ∈ I ⊔ J →
      (∀ x ∈ I, eval x = 0) →
      (∀ y ∈ J, eval y = 0) →
      eval b ≠ 0 →
      eval f = 0) ∧
    (∀ (s h w d : ℕ), h ≤ w → w ≤ s + h → w - h = d → s - (s + h - w) = d) :=
  contraction_unique_zero_and_witness_sound_proved

/-- **Proposition 4.1 Core (Gap-to-Decision Threshold Criterion; Section 4.3).**
If `x ≥ 0` satisfies the gap dichotomy `x = 0 ∨ 2^{-n} ≤ x` and `|a - x| < 2^{-(n+2)}`,
then `x = 0 ↔ |a| < 2^{-(n+1)}`. -/
theorem gap_to_decision
    (x a : ℝ) (n : ℕ) (hx : 0 ≤ x)
    (hgap : x = 0 ∨ (2 : ℝ) ^ (-(n : ℤ)) ≤ x)
    (herr : |a - x| < (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ))) :
    x = 0 ↔ |a| < (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) :=
  gap_to_decision_proved x a n hx hgap herr

/-- **Proposition 4.1 (Algebraic-Sample Equality Is Turing-Decidable; Section 4.3).**
Given computable gap exponents and computable rational approximations within `< 2^{-(n+2)}`,
the exact algebraic-sample equality predicate `evalMod q = 0` is `ComputablePred`. -/
theorem prop_4_1_sample_eq_computable {Query : Type} [Primcodable Query]
    (inp : SampleEqualityInputs Query) :
    ComputablePred (fun q => inp.evalMod q = 0) :=
  prop_4_1_sample_eq_computable_proved inp

/-- **Theorem 2.1 (Precision Theorem; Section 2.2 & Section 4.2).**
By Post's theorem (`REPred` positive and negative searches), the precision test is
`ComputablePred`; combined with the `REPred` approximation oracle via Miller's criterion
`[Mil10]` Theorem 16.1, `Th(R_S)` is `ComputablePred`. -/
theorem thm_2_1_precision_computable {ApproxQuery PrecQuery Sentence : Type}
    [Primcodable ApproxQuery] [Primcodable PrecQuery] [Primcodable Sentence]
    (inp : PrecisionOracleInputs ApproxQuery PrecQuery Sentence) :
    ComputablePred inp.IsZeroOnGraph ∧ ComputablePred inp.ThRS :=
  thm_2_1_precision_computable_proved inp

/-- **Theorem 1.3 (Restricted Period Decidability, Constant Comparison, & Dyadic Approximation).**
From `PrecisionOracleInputs` and `DefinableConstantInputs`, proves:
(1) `ComputablePred ThRS`;
(2) `ComputablePred IsSingleton`;
(3) a `Computable` comparator deciding `val ψ₁ < val ψ₂` on singletons;
(4) a `Computable` dyadic interval approximator `approx : Formula1 × ℕ → ℤ` returning `m` with
`m / 2^k ≤ val ψ < (m + 1) / 2^k` for every singleton `ψ` and precision `k`. -/
theorem thm_1_3_restricted_computable {ApproxQuery PrecQuery Formula1 Sentence : Type}
    [Primcodable ApproxQuery] [Primcodable PrecQuery]
    [Primcodable Formula1] [Primcodable Sentence]
    (pinp : PrecisionOracleInputs ApproxQuery PrecQuery Sentence)
    (cinp : DefinableConstantInputs Formula1 Sentence)
    (hTh : cinp.ThRS = pinp.ThRS) :
    ComputablePred pinp.ThRS ∧
    ComputablePred cinp.IsSingleton ∧
    (∃ cmp : Formula1 × Formula1 → Bool, Computable cmp ∧
      ∀ ψ₁ ψ₂, cinp.IsSingleton ψ₁ → cinp.IsSingleton ψ₂ →
        (cmp (ψ₁, ψ₂) = true ↔ cinp.val ψ₁ < cinp.val ψ₂)) ∧
    (∃ approx : Formula1 × ℕ → ℤ, Computable approx ∧
      ∀ ψ k, cinp.IsSingleton ψ →
        (approx (ψ, k) : ℝ) / ((2 : ℝ) ^ k) ≤ cinp.val ψ ∧
        cinp.val ψ < ((approx (ψ, k) + 1 : ℤ) : ℝ) / ((2 : ℝ) ^ k)) :=
  thm_1_3_restricted_computable_proved pinp cinp hTh

/-! ### Section 5: Commuting Nilpotents, Euler--Sylvester Recursion, and Cauchy Approximation Oracle -/

/-- **Section 5.1 (Engel's Theorem for Pairwise Commuting Nilpotent Matrices).**
Over any field `K`, every `r`-fold product of pairwise commuting nilpotent `r × r` matrices
vanishes. -/
theorem commuting_nilpotent_product_zero
    {K : Type*} [Field K] {r s : ℕ}
    (N : Fin s → Matrix (Fin r) (Fin r) K)
    (hcomm : ∀ i j, N i * N j = N j * N i)
    (hnil : ∀ i, IsNilpotent (N i)) :
    ∀ f : Fin r → Fin s,
      (List.ofFn (fun k : Fin r => N (f k))).prod = 0 :=
  commuting_nilpotent_product_zero_proved N hcomm hnil

/-- **Proposition 5.1 (Euler--Sylvester Nilpotency, Finite Neumann Inverse, PDE, & Jet Recursion).**
Algebraic recursion for the supporting library. -/
theorem prop_5_1_euler_sylvester_recursion
    {R : Type*} [CommRing R] [Algebra ℚ R] {r : ℕ} (hr : 1 ≤ r) :
    (∀ (A N : Matrix (Fin r) (Fin r) R), A ^ r = 0 → N ^ r = 0 →
      (sylvesterOp A N) ^ (2 * r - 1) = 0 ∧
      (∀ C D : Matrix (Fin r) (Fin r) R, C * D = 1 → D * C = 1 → (C * N * D) ^ r = 0) ∧
      (∀ (q : ℕ), 1 ≤ q → ∀ Y : Matrix (Fin r) (Fin r) R,
        (q : R) • neumannInv A N q Y + sylvesterOp A N (neumannInv A N q Y) = Y ∧
        neumannInv A N q ((q : R) • Y + sylvesterOp A N Y) = Y)) ∧
    (∀ (D : Derivation ℤ R R) (z : R) (A Creg E EInv N : Matrix (Fin r) (Fin r) R),
      E * EInv = 1 → EInv * E = 1 → E * N = N * E → z • matDeriv D E = E * N →
      (z • matDeriv D (Creg * E) = A * (Creg * E) ↔
       z • matDeriv D Creg + Creg * N = A * Creg)) ∧
    (∀ (A : ℕ → Matrix (Fin r) (Fin r) R) (N F₀ : Matrix (Fin r) (Fin r) R),
      (A 0) ^ r = 0 → N ^ r = 0 →
      (∀ q : ℕ, 1 ≤ q →
        (q : R) • eulerSylvesterJet A N F₀ q +
          sylvesterOp (A 0) N (eulerSylvesterJet A N F₀ q) =
          ∑ j ∈ Finset.range q, A (j + 1) * eulerSylvesterJet A N F₀ (q - 1 - j)) ∧
      (∀ F : ℕ → Matrix (Fin r) (Fin r) R, F 0 = F₀ →
        (∀ q : ℕ, 1 ≤ q →
          (q : R) • F q + sylvesterOp (A 0) N (F q) =
            ∑ j ∈ Finset.range q, A (j + 1) * F (q - 1 - j)) →
        ∀ q, F q = eulerSylvesterJet A N F₀ q)) ∧
    (∀ (C : ℕ → Matrix (Fin r) (Fin r) R) (D₀ : Matrix (Fin r) (Fin r) R),
      C 0 * D₀ = 1 → D₀ * C 0 = 1 →
      (∀ q : ℕ,
        ∑ j ∈ Finset.range (q + 1), C j * matrixInvJet C D₀ (q - j) =
          if q = 0 then 1 else 0) ∧
      (∀ D : ℕ → Matrix (Fin r) (Fin r) R,
        (∀ q : ℕ, ∑ j ∈ Finset.range (q + 1), C j * D (q - j) = if q = 0 then 1 else 0) →
        ∀ q, D q = matrixInvJet C D₀ q)) :=
  prop_5_1_euler_sylvester_recursion_proved hr

/-- **Theorem 5.3 Core (Picard Iterated-Integral Tail Bound; Section 5.3).** -/
theorem picard_tail_bound
    (b : ℝ) (hb : 0 ≤ b) (m : ℕ) (hm : 2 * b ≤ (m : ℝ) + 2) :
    Summable (fun k : ℕ => b ^ (m + 1 + k) / ((m + 1 + k).factorial : ℝ)) ∧
    (∑' k : ℕ, b ^ (m + 1 + k) / ((m + 1 + k).factorial : ℝ)) ≤
      2 * b ^ (m + 1) / ((m + 1).factorial : ℝ) :=
  picard_tail_bound_proved b hb m hm

/-- **Theorem 5.3 Core (Stereographic Half-Circle Torus & Cauchy Margin Clearance; Section 5.3).**
Proves norm, half-plane signs, endpoints, surjectivity onto both closed half-circles,
counterclockwise argument `Complex.arg (stereographicRight ρ t) = 2 * Real.arctan t`,
and Cauchy polydisk clearance margin `‖ζ - (u + iv)‖ ≥ δ`. -/
theorem cauchy_margin_and_stereographic_torus :
    (∀ (ρ : ℝ), 0 < ρ → ∀ t : ℝ, t ∈ Set.Icc (-1 : ℝ) 1 →
      ‖stereographicRight ρ t‖ = ρ ∧
      0 ≤ (stereographicRight ρ t).re ∧
      Complex.arg (stereographicRight ρ t) = 2 * Real.arctan t ∧
      ‖stereographicLeft ρ t‖ = ρ ∧
      (stereographicLeft ρ t).re ≤ 0) ∧
    (∀ (ρ : ℝ), 0 < ρ →
      (∀ ζ : ℂ, ‖ζ‖ = ρ → 0 ≤ ζ.re → ∃ t ∈ Set.Icc (-1 : ℝ) 1, stereographicRight ρ t = ζ) ∧
      (∀ ζ : ℂ, ‖ζ‖ = ρ → ζ.re ≤ 0 → ∃ t ∈ Set.Icc (-1 : ℝ) 1, stereographicLeft ρ t = ζ)) ∧
    (∀ (ρ : ℝ), 0 < ρ →
      stereographicRight ρ (-1) = ⟨0, -ρ⟩ ∧
      stereographicRight ρ 0 = ⟨ρ, 0⟩ ∧
      stereographicRight ρ 1 = ⟨0, ρ⟩) ∧
    (∀ (r ρ δ : ℝ), 0 ≤ r → 0 < δ → δ < ρ → 2 * r ^ 2 < (ρ - δ) ^ 2 →
      ∀ (u v : ℝ) (ζ : ℂ), |u| ≤ r → |v| ≤ r → ‖ζ‖ = ρ →
        δ ≤ ‖ζ - (⟨u, v⟩ : ℂ)‖) :=
  cauchy_margin_and_stereographic_torus_proved

/-- **Theorem 5.3 Core (Lipschitz Subdivision Enclosure Width & Dyadic Mesh; Section 5.3).** -/
theorem subdivision_enclosure_width
    {X : Type*} [PseudoMetricSpace X] :
    (∀ (f : X → ℝ) (L h : ℝ) (c : X) (Q : Set X) (yHat : ℝ),
      0 ≤ L → 0 ≤ h →
      (∀ x ∈ Q, dist x c ≤ h) →
      (∀ x ∈ Q, |f x - f c| ≤ L * dist x c) →
      |yHat - f c| ≤ L * h →
      (∀ x ∈ Q, yHat - 2 * L * h ≤ f x ∧ f x ≤ yHat + 2 * L * h) ∧
      (yHat + 2 * L * h) - (yHat - 2 * L * h) = 4 * L * h) ∧
    (∀ (L ε : ℝ), 1 ≤ L → 0 < ε → ∃ n : ℕ, 4 * L * ((2 : ℝ) ^ n)⁻¹ ≤ ε) :=
  subdivision_enclosure_width_proved

/-- **Theorem 5.3 (Certified `C^∞` Approximation Oracle Is Recursively Enumerable; Section 5.3).**
Given computable finite rational subdivision enclosures, strict containment of the derivative
image in the open rational interval `(lo q, hi q)` is `REPred`. -/
theorem thm_5_3_approx_oracle_re {Query : Type} [Primcodable Query]
    (inp : CauchyOracleInputs Query) :
    REPred (fun q =>
      ∀ x : inp.Point q, ratCodeVal (inp.lo q) < inp.val q x ∧ inp.val q x < ratCodeVal (inp.hi q)) :=
  thm_5_3_approx_oracle_re_proved inp

/-! ### Section 6: Global Exponentiation, Parametric Semialgebraic Integrals, and Model Completeness -/

/-- **Theorem 1.4 Core (Exponential Growth Scheme `x ≥ n² → x^n ≤ exp x` & Restricted Log Bounds).** -/
theorem exp_growth_scheme_and_restricted_log :
    ((1 : ℝ) / 4 < Real.exp (-1) ∧ Real.exp 1 < 4) ∧
    (∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 → Real.exp x ∈ Set.Ioo ((1 : ℝ) / 4) 4) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ x : ℝ, (n : ℝ) ^ 2 ≤ x → x ^ n ≤ Real.exp x) :=
  exp_growth_scheme_and_restricted_log_proved

/-- **Theorem 1.4 (Real Exponential-Period Decidability & Computable QE; Section 6.1).**
Recursive proof search over `T^{Sk} ∪ ExpAxioms` yields `ComputablePred ThExp` via Post's
theorem and a genuinely `Computable` quantifier-elimination selector `qe : FormulaExp → FormulaExp`. -/
theorem thm_1_4_exp_computable {SentenceExp FormulaExp : Type}
    [Primcodable SentenceExp] [Primcodable FormulaExp]
    (inp : ExpTransferInputs SentenceExp FormulaExp) :
    ComputablePred inp.ThExp ∧
    (∃ qe : FormulaExp → FormulaExp, Computable qe ∧
      ∀ φ : FormulaExp, inp.IsQF (qe φ) ∧ inp.EquivFormula φ (qe φ)) :=
  thm_1_4_exp_computable_proved inp

/-- **Lemma 6.1(4) Core (Exact Orthant Convergence/Divergence Criterion; Section 6.2).**
For any `δ > 0` and integer `e : ℤ`, `x ↦ x ^ e` is integrable on `(0, δ)` iff `0 ≤ e`. -/
theorem orthant_integral_diverges_iff (δ : ℝ) (hδ : 0 < δ) (e : ℤ) :
    MeasureTheory.IntegrableOn (fun x : ℝ => x ^ e) (Set.Ioo 0 δ) MeasureTheory.volume ↔ 0 ≤ e :=
  orthant_integral_diverges_iff_proved δ hδ e

/-- **Lemma 6.1 (Semialgebraicity of the Stratified Convergence Locus; Section 6.2).** -/
theorem lem_6_1_snc_strat_semialg {Param : Type} (inp : SNCStratInputs Param) :
    (∀ a, inp.IsFiniteVol a ↔ ∃ s, inp.inStratum s a ∧ ¬ inp.touchesPoleWall s a) ∧
    inp.isSemialgebraic inp.IsFiniteVol :=
  lem_6_1_snc_strat_semialg_proved inp

/-- **Section 6.2 & Appendix A Core (SOS Polar Zero Locus, Homogeneity, Suspension Codimension, & Mod-4 Bound).** -/
theorem sos_polar_zero_iff_and_suspension_codim :
    (∀ {t N : ℕ} (g : Fin t → (Fin (N + 1) → ℝ) → ℝ) (d : Fin t → ℕ) (M₀ : ℕ)
      (Z : Fin (N + 1) → ℝ),
      (∀ a, d a ≤ M₀) →
      (∃ i : Fin (N + 1), Z i ≠ 0) →
      (sosPolar g d M₀ Z = 0 ↔ ∀ a : Fin t, g a Z = 0)) ∧
    (∀ {t N : ℕ} (g : Fin t → (Fin (N + 1) → ℝ) → ℝ) (d : Fin t → ℕ) (M₀ : ℕ)
      (c : ℝ) (Z : Fin (N + 1) → ℝ),
      (∀ a, d a ≤ M₀) →
      (∀ a, g a (c • Z) = c ^ (d a) * g a Z) →
      sosPolar g d M₀ (c • Z) = c ^ (2 * M₀) * sosPolar g d M₀ Z) ∧
    (∀ (r₀ c' q : ℕ), 1 ≤ q → q ≤ r₀ → q ≤ c' →
      (r₀ - q) + (c' - q) + 2 ≤ r₀ + c') ∧
    (∀ (deg N : ℕ), 1 ≤ deg → 1 ≤ deg * 4 ^ (N ^ 2)) :=
  sos_polar_zero_iff_and_suspension_codim_proved

/-- **Theorem 6.4 Core (Rotated Half-Plane Sector Cover & `argPlus` Using Only `arctan|_{[-1,1]}`).** -/
theorem rotated_sector_cover_and_arg_plus :
    (∀ z : ℂ, z ≠ 0 → ∃ σ : Fin 4, 0 < ((-Complex.I) ^ (σ : ℕ) * z).re) ∧
    (∀ u v : ℝ, 0 < u →
      argPlusInput u v ∈ Set.Icc (-1 : ℝ) 1 ∧
      argPlus u v = Complex.arg ⟨u, v⟩ ∧
      argPlus u v ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
    (∀ (u v : ℝ) (σ : Fin 4) (ℓ : ℤ),
      let z : ℂ := ⟨u, v⟩
      let w : ℂ := (-Complex.I) ^ (σ : ℕ) * z
      0 < w.re →
      Complex.exp
        (↑(Real.log (u ^ 2 + v ^ 2) / 2) +
          Complex.I * ↑(argPlus w.re w.im + (σ : ℝ) * (Real.pi / 2) + 2 * Real.pi * (ℓ : ℝ))) = z) :=
  rotated_sector_cover_and_arg_plus_proved

/-- **Theorems 6.4 & 1.5 (Sentence-Level Many-One Translation & Decidability of `R_{KZ,exp}` and `R_{Vol}`).** -/
theorem thm_1_5_and_6_4_kz_computable {SentKZ SentVol SentPerExp : Type}
    [Primcodable SentKZ] [Primcodable SentVol] [Primcodable SentPerExp]
    (inp : KZTranslationInputs SentKZ SentVol SentPerExp) :
    ManyOneReducible inp.ThVol inp.ThPerExp ∧
    ComputablePred inp.ThKZ ∧
    ComputablePred inp.ThVol :=
  thm_1_5_and_6_4_kz_computable_proved inp

/-- **Section 6.3 Core (Existential Negated-Literal Rewrite for Functional Integral Graphs).** -/
theorem neg_integral_literal_iff {α β : Type*} (I : α → β → Prop)
    (hfn : IsFunctionalRel I) (a : α) (y : β) :
    ¬ I a y ↔ ¬ ConvPred I a ∨ ∃ v, I a v ∧ v ≠ y :=
  neg_integral_literal_iff_proved I hfn a y

/-- **Theorem 1.6 (Effective Model Completeness in `L_{KZ}`, `L_{KZ,exp}`, and `L_{Vol}`; Section 6.3).**
Given `ComputablePred Th` and a computable existential-formula enumerator, constructs a genuinely
`Computable` reduction function `red : Formula → Formula` returning an equivalent existential formula. -/
theorem thm_1_6_effective_model_completeness {Formula Sentence : Type}
    [Primcodable Formula] [Primcodable Sentence]
    (inp : ModelCompletenessInputs Formula Sentence) :
    ∃ red : Formula → Formula, Computable red ∧
      ∀ φ : Formula, inp.IsExistential (red φ) ∧ inp.Equiv φ (red φ) :=
  thm_1_6_effective_model_completeness_proved inp

/-! ### Section 7: Classical Special Functions (Elementary, Elliptic, Modular, Hypergeometric, Polylogs) -/

/-- **Section 7.1 (Elementary Weierstrass Half-Angle, Trig Doubling, and `arccos` Identities).** -/
theorem elementary_trig_and_log_identities :
    (4 * Real.arctan 1 = Real.pi) ∧
    (∀ x : ℝ, Real.arccos x = Real.pi / 2 - Real.arcsin x) ∧
    (∀ x : ℝ, -Real.pi < x → x < Real.pi →
      Real.sin x = 2 * Real.tan (x / 2) / (1 + Real.tan (x / 2) ^ 2) ∧
      Real.cos x = (1 - Real.tan (x / 2) ^ 2) / (1 + Real.tan (x / 2) ^ 2)) ∧
    (∀ u : ℝ,
      Real.sin (2 * u) = 2 * Real.sin u * Real.cos u ∧
      Real.cos (2 * u) = Real.cos u ^ 2 - Real.sin u ^ 2) ∧
    (∀ M : ℚ, 0 < M → ∃ r : ℕ, (M : ℝ) < (2 : ℝ) ^ r * Real.pi) :=
  elementary_trig_and_log_identities_proved

/-- **Proposition 7.2 Core (Uniform Bounded Abel-Map Defect Trick Across Fibers; Section 7.2).**
If on every fiber `τ` the Abel lift `A τ` is bounded by some fiber-dependent `M_τ` and its
additive defect `A τ (P + Q) - A τ P - A τ Q` is uniformly bounded by `C` across all fibers `τ`,
then `‖A τ P‖_∞ ≤ C` uniformly for all `τ` and all `P`. -/
theorem abel_defect_uniform_bound
    {ι : Type*} {G : ι → Type*} [∀ τ, AddGroup (G τ)]
    (A : ∀ τ, G τ → ℝ × ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hbdd : ∀ τ, ∃ M : ℝ, ∀ P : G τ, max |(A τ P).1| |(A τ P).2| ≤ M)
    (hdef : ∀ τ (P Q : G τ),
      max |(A τ (P + Q)).1 - (A τ P).1 - (A τ Q).1|
          |(A τ (P + Q)).2 - (A τ P).2 - (A τ Q).2| ≤ C) :
    ∀ τ (P : G τ), max |(A τ P).1| |(A τ P).2| ≤ C :=
  abel_defect_uniform_bound_proved A C hC hbdd hdef

/-- **Proposition 7.3 Core (Hypergeometric Rising-Factorial Shift, Beta Moments, & Gap `liminf = 0`).** -/
theorem hypergeom_beta_shift_and_gap_liminf
    {R : Type*} [CommRing R] :
    (∀ (x : R) (l L : ℕ),
      risingFact x L * risingFact (x + (L : R)) l =
      risingFact x l * risingFact (x + (l : R)) L) ∧
    (∀ (A B : ℝ), 0 < A → A < B → ∀ l : ℕ,
      (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (A + (l : ℝ) - 1) * (1 - t) ^ (B - A - 1)) =
      (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (A - 1) * (1 - t) ^ (B - A - 1)) *
        (risingFact A l / risingFact B l)) ∧
    (∀ (δ₀ : ℝ), 0 < δ₀ → ∀ g : ℝ → ℝ,
      (∀ δ ∈ Set.Ioo (0 : ℝ) δ₀, 0 ≤ g δ) →
      MeasureTheory.IntegrableOn (fun δ => δ⁻¹ * g δ) (Set.Ioo 0 δ₀) MeasureTheory.volume →
      ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → η ≤ δ₀ →
        ∃ δ ∈ Set.Ioo (0 : ℝ) η, g δ < ε) :=
  hypergeom_beta_shift_and_gap_liminf_proved

/-- **Proposition 7.4 Core (Classical & Multiple Polylogarithm Coefficient Identities; Section 7.3).** -/
theorem polylog_series_identities
    {R : Type*} [CommRing R] :
    (∀ (s n : ℕ),
      (risingFact (1 : ℚ) n) ^ (s + 1) / ((risingFact (2 : ℚ) n) ^ s * risingFact (1 : ℚ) n) =
        1 / ((n + 1 : ℚ) ^ s)) ∧
    (∀ (r : ℕ) (z : Fin r → R) (d : Fin r → ℕ),
      (∏ j : Fin r, (∏ k ∈ Finset.univ.filter (fun k : Fin r => j ≤ k), z k) ^ (d j)) =
      (∏ k : Fin r, (z k) ^ (∑ j ∈ Finset.univ.filter (fun j : Fin r => j ≤ k), d j))) :=
  polylog_series_identities_proved

/-- **Theorem 1.7 (Joint Decidability with Special Functions via Many-One Reduction; Section 7).** -/
theorem thm_1_7_special_functions_computable {SentSpecial SentPerExp : Type}
    [Primcodable SentSpecial] [Primcodable SentPerExp]
    (inp : SpecialFunctionsInputs SentSpecial SentPerExp) :
    ComputablePred inp.ThSpecial :=
  thm_1_7_special_functions_computable_proved inp

end RealPeriodDecidability
end
