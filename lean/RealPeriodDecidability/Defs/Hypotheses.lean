/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import RealPeriodDecidability.Defs.Basic

/-! # Split External-Input Records Using Genuine Mathlib Computability

Every effectiveness, decidability, semidecidability, and reduction statement uses Mathlib's
genuine Turing-computability classes (`Computable`, `ComputablePred`, `REPred`,
`ManyOneReducible`) over `Primcodable` encoded types.

Each record explicitly distinguishes:
- **(a) Cited external literature inputs**: `[Mil10]`, `[ZP]`, `[LL26]`, `[BPS12]`, `[vDS00]`,
  `[BM97, Vil89]`, `[Har80, BCR98]`, `[DMM94]`;
- **(b) Paper-level geometric/analytic constructions** outside pure Mathlib (supplied as typed
  inputs here, with zero custom axioms). -/

@[expose] public section
noncomputable section

namespace RealPeriodDecidability

/-! ### Section 3: Transversality Lemma inputs (`[ZP]`, `[LL26]`, `[BPS12]`) -/

/-- Split inputs for Lemma 3.1 (Transversality Lemma):
- `(a)` `[ZP]` Thm. 7.6(i)--(ii), Lemmas 6.1 & 6.3, Thm. 10.4; `[LL26]` Lemma 2.1 & Prop. 3.1;
  `[BPS12]` Thm. 1 & Cor. 2; `[Del70]` regular singular Riemann--Hilbert;
- `(b)` smooth `H`-torsor `E` over `k` and antilinear realification involution `τ`. -/
structure TransversalityInputs where
  TE : Type
  [instAddTE : AddCommGroup TE]
  [instModTE : Module ℂ TE]
  [instFinTE : FiniteDimensional ℂ TE]
  L : Type
  [instAddL : AddCommGroup L]
  [instModL : Module ℂ L]
  [instFinL : FiniteDimensional ℂ L]
  Omega : TE →ₗ[ℂ] L
  TGamma : Submodule ℂ TE
  TW : Submodule ℂ TE
  ker_eq : LinearMap.ker Omega = TGamma
  dimS : ℕ
  dimS_eq : Module.finrank ℂ TGamma = dimS
  dimH : ℕ
  dimH_eq : Module.finrank ℂ (LinearMap.range Omega) = dimH
  /-- `(a)` Generic MT surjectivity `Lie(H)_ℂ ⊆ Ω_p(T_p W)` (`[ZP, LL26, BPS12]`). -/
  mt_surj : LinearMap.range Omega ≤ TW.map Omega
  /-- `(b)` Antilinear realification involution `τ` on `T_p E`. -/
  tau : TE →ₛₗ[starRingEnd ℂ] TE
  tau_invol : ∀ x, tau (tau x) = x
  tau_TW : ∀ x ∈ TW, tau x ∈ TW
  tau_TGamma : ∀ x ∈ TGamma, tau x ∈ TGamma

attribute [instance] TransversalityInputs.instAddTE TransversalityInputs.instModTE
  TransversalityInputs.instFinTE TransversalityInputs.instAddL TransversalityInputs.instModL
  TransversalityInputs.instFinL

/-! ### Sections 2, 4, 5: Sample Equality, Cauchy Approximation, Precision & Restricted Decidability -/

/-- Split inputs for Proposition 4.1 (Algebraic-sample equality):
- `(a)+(b)` Computable uniform gap exponent `gapExp` (derived in Section 4.3 from `[ZP]` Lemma 7.1,
  Theorem 7.6(ii), Lemma 10.3, Theorem 10.4) and computable rational approximation `approx`
  (from Section 5.3 Theorem 5.3) within `< 2^{-(gapExp q + 2)}`. -/
structure SampleEqualityInputs (Query : Type) [Primcodable Query] where
  evalMod : Query → ℝ
  evalMod_nonneg : ∀ q, 0 ≤ evalMod q
  gapExp : Query → ℕ
  gapExp_comp : Computable gapExp
  gap_property : ∀ q, evalMod q = 0 ∨ (2 : ℝ) ^ (-(gapExp q : ℤ)) ≤ evalMod q
  approx : Query → ℤ × ℕ
  approx_comp : Computable approx
  approx_err : ∀ q, |ratCodeVal (approx q) - evalMod q| < (2 : ℝ) ^ (-((gapExp q + 2 : ℕ) : ℤ))

/-- Split inputs for Theorem 5.3 (Certified `C^∞` approximation oracle, §5.3):
- `(a)+(b)` Computable finite rational subdivision enclosures on each query `q` at stage `k`,
  with soundness and completeness for strict containment in the open rational interval `(lo q, hi q)`. -/
structure CauchyOracleInputs (Query : Type) [Primcodable Query] where
  Point : Query → Type
  val : ∀ q, Point q → ℝ
  lo : Query → ℤ × ℕ
  hi : Query → ℤ × ℕ
  lo_comp : Computable lo
  hi_comp : Computable hi
  enclosureCount : Query × ℕ → ℕ
  enclosureCount_comp : Computable enclosureCount
  enclosureLo : Query × ℕ × ℕ → ℤ × ℕ
  enclosureHi : Query × ℕ × ℕ → ℤ × ℕ
  enclosureLo_comp : Computable enclosureLo
  enclosureHi_comp : Computable enclosureHi
  enclosure_sound : ∀ q k (x : Point q),
    ∃ a < enclosureCount (q, k),
      ratCodeVal (enclosureLo (q, k, a)) ≤ val q x ∧
      val q x ≤ ratCodeVal (enclosureHi (q, k, a))
  enclosure_complete : ∀ q,
    (∀ x : Point q, ratCodeVal (lo q) < val q x ∧ val q x < ratCodeVal (hi q)) →
    ∃ k, ∀ a < enclosureCount (q, k),
      ratCodeVal (lo q) < ratCodeVal (enclosureLo (q, k, a)) ∧
      ratCodeVal (enclosureHi (q, k, a)) < ratCodeVal (hi q)

/-- Split inputs for Theorem 2.1 (Precision Theorem) and Theorem 1.3 (Restricted Period Decidability):
- `(a)` `[Mil10]` Theorem 16.1 explicitly requiring BOTH the `REPred` approximation oracle AND
  the `ComputablePred` precision oracle to deduce `ComputablePred ThRS`;
- `(b)` recursively enumerable positive witness search (§4.1--4.2 + Lemma 3.1) and recursively
  enumerable negative rational-input search (§4.2). -/
structure PrecisionOracleInputs (ApproxQuery PrecQuery Sentence : Type)
    [Primcodable ApproxQuery] [Primcodable PrecQuery] [Primcodable Sentence] where
  ApproxOK : ApproxQuery → Prop
  approx_re : REPred ApproxOK
  IsZeroOnGraph : PrecQuery → Prop
  pos_re : REPred IsZeroOnGraph
  neg_re : REPred (fun q => ¬ IsZeroOnGraph q)
  ThRS : Sentence → Prop
  /-- `(a)` `[Mil10]` Theorem 16.1: BOTH the approximation oracle (`REPred`) and the precision
  oracle (`ComputablePred`) are explicitly required premises. -/
  miller_criterion : REPred ApproxOK → ComputablePred IsZeroOnGraph → ComputablePred ThRS

/-- Computable sentence builders for definable constants in Theorem 1.3 (singleton test,
constant comparison, and dyadic rational ordering `val ψ < m / 2^k`). -/
structure DefinableConstantInputs (Formula1 Sentence : Type)
    [Primcodable Formula1] [Primcodable Sentence] where
  ThRS : Sentence → Prop
  IsSingleton : Formula1 → Prop
  val : Formula1 → ℝ
  singletonSent : Formula1 → Sentence
  singletonSent_comp : Computable singletonSent
  singletonSent_iff : ∀ ψ, ThRS (singletonSent ψ) ↔ IsSingleton ψ
  ltConstSent : Formula1 × Formula1 → Sentence
  ltConstSent_comp : Computable ltConstSent
  ltConstSent_iff : ∀ ψ₁ ψ₂, IsSingleton ψ₁ → IsSingleton ψ₂ →
    (ThRS (ltConstSent (ψ₁, ψ₂)) ↔ val ψ₁ < val ψ₂)
  /-- Sentence asserting `val ψ < m / 2^k` for `m : ℤ`, `k : ℕ`. -/
  ltDyadicSent : Formula1 × ℤ × ℕ → Sentence
  ltDyadicSent_comp : Computable ltDyadicSent
  ltDyadicSent_iff : ∀ ψ m k, IsSingleton ψ →
    (ThRS (ltDyadicSent (ψ, m, k)) ↔ val ψ < (m : ℝ) / ((2 : ℝ) ^ k))

/-! ### Section 6: Global Exponentiation, Parametric KZ Integrals, and Model Completeness -/

/-- Split inputs for Theorem 1.4 (Real Exponential-Period Decidability & Effective QE):
- `(a)` `[vDS00]` Theorem B supplies completeness and quantifier elimination over `T^{Sk}`;
- `(b)` recursive effectivity is supplied separately by the computable proof-search verifier
  `proves`, negation `negSent`, QF enumerator `qfEnum`, and equivalence-sentence builder `equivSent`. -/
structure ExpTransferInputs (SentenceExp FormulaExp : Type)
    [Primcodable SentenceExp] [Primcodable FormulaExp] where
  ThExp : SentenceExp → Prop
  negSent : SentenceExp → SentenceExp
  negSent_comp : Computable negSent
  negSent_iff : ∀ φ, ThExp (negSent φ) ↔ ¬ ThExp φ
  proves : SentenceExp × ℕ → Bool
  proves_comp : Computable proves
  proves_sound : ∀ φ n, proves (φ, n) = true → ThExp φ
  proves_complete : ∀ φ, ThExp φ → ∃ n, proves (φ, n) = true
  IsQF : FormulaExp → Prop
  EquivFormula : FormulaExp → FormulaExp → Prop
  qfEnum : ℕ → FormulaExp
  qfEnum_comp : Computable qfEnum
  qfEnum_isQF : ∀ k, IsQF (qfEnum k)
  equivSent : FormulaExp × FormulaExp → SentenceExp
  equivSent_comp : Computable equivSent
  equivSent_iff : ∀ φ ψ, ThExp (equivSent (φ, ψ)) ↔ EquivFormula φ ψ
  qe_exists : ∀ φ, ∃ k, EquivFormula φ (qfEnum k)

/-- Split inputs for Lemma 6.1 (Constructive SNC Stratification & Semialgebraic Convergence Locus):
- `(a)` `[BM97, Vil89]` algorithmic embedded SNC resolution and Tarski QE `[BCR98]`;
- `(b)` finite smooth affine stratification and polar-divisor avoidance equivalence. -/
structure SNCStratInputs (Param : Type) where
  IsFiniteVol : Param → Prop
  Stratum : Type
  [instFinStratum : Fintype Stratum]
  inStratum : Stratum → Param → Prop
  stratum_cover : ∀ a, ∃ s, inStratum s a
  touchesPoleWall : Stratum → Param → Prop
  conv_iff_disjoint_pole : ∀ s a, inStratum s a → (IsFiniteVol a ↔ ¬ touchesPoleWall s a)
  isSemialgebraic : (Param → Prop) → Prop
  stratum_semialg : ∀ s, isSemialgebraic (fun a => inStratum s a ∧ ¬ touchesPoleWall s a)
  semialg_finUnion : ∀ {ι : Type} [Fintype ι] (P : ι → Param → Prop),
    (∀ i, isSemialgebraic (P i)) → isSemialgebraic (fun a => ∃ i, P i a)

attribute [instance] SNCStratInputs.instFinStratum

/-- Split inputs for Theorem 6.4 (sentence-level effective translation) and Theorem 1.5
(`Th(R_{KZ,exp})` and `Th(R_{Vol})` decidability). -/
structure KZTranslationInputs (SentKZ SentVol SentPerExp : Type)
    [Primcodable SentKZ] [Primcodable SentVol] [Primcodable SentPerExp] where
  ThKZ : SentKZ → Prop
  ThVol : SentVol → Prop
  ThPerExp : SentPerExp → Prop
  perExp_decidable : ComputablePred ThPerExp
  /-- `(b)` Computable many-one translation of `L_{KZ,exp}` sentences into `L_{per,exp}` (Thm. 6.4). -/
  kz_to_perExp : ManyOneReducible ThKZ ThPerExp
  /-- `(b)` Computable many-one translation of `L_{Vol}` sentences into `L_{KZ,exp}`. -/
  vol_to_kz : ManyOneReducible ThVol ThKZ

/-- Split inputs for Theorem 1.6 (Effective Model Completeness in `L_{KZ}`, `L_{KZ,exp}`, `L_{Vol}`):
- `(a)` `[Mil10]` Theorem 16.2 & Theorem 1.5 decidability;
- `(b)` computable existential-formula enumerator `existEnum`, equivalence-sentence builder
  `equivSent`, and the paper-level §6.3 existence input `existential_exists`. -/
structure ModelCompletenessInputs (Formula Sentence : Type)
    [Primcodable Formula] [Primcodable Sentence] where
  Th : Sentence → Prop
  th_decidable : ComputablePred Th
  IsExistential : Formula → Prop
  Equiv : Formula → Formula → Prop
  existEnum : ℕ → Formula
  existEnum_comp : Computable existEnum
  existEnum_isExist : ∀ k, IsExistential (existEnum k)
  equivSent : Formula × Formula → Sentence
  equivSent_comp : Computable equivSent
  equivSent_iff : ∀ φ ψ, Th (equivSent (φ, ψ)) ↔ Equiv φ ψ
  existential_exists : ∀ φ, ∃ k, Equiv φ (existEnum k)

/-! ### Section 7: Special Functions (Theorem 1.7) -/

/-- Split inputs for Theorem 1.7 (joint decidability of `R_{exp}` expanded by items (1)--(5)). -/
structure SpecialFunctionsInputs (SentSpecial SentPerExp : Type)
    [Primcodable SentSpecial] [Primcodable SentPerExp] where
  ThSpecial : SentSpecial → Prop
  ThPerExp : SentPerExp → Prop
  perExp_decidable : ComputablePred ThPerExp
  special_to_perExp : ManyOneReducible ThSpecial ThPerExp

end RealPeriodDecidability
end
