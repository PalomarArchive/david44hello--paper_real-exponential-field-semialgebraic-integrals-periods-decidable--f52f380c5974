/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import RealPeriodDecidability.Defs.Basic
public import RealPeriodDecidability.Defs.Hypotheses
import Mathlib.Computability.Primrec.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Tactic.NoncommRing

@[expose] public section
noncomputable section

namespace RealPeriodDecidability

open Matrix Finset

/-! ### 1. Section 3: Flatness, Transversality Linear Algebra, Maurer--Cartan, and Lemma 3.1 -/

private lemma matDeriv_mul' {R : Type*} [CommRing R] {r : ℕ}
    (D : Derivation ℤ R R) (M N : Matrix (Fin r) (Fin r) R) :
    matDeriv D (M * N) = matDeriv D M * N + M * matDeriv D N := by
  ext i j
  simp only [matDeriv, Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    D.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

private lemma matDeriv_one' {R : Type*} [CommRing R] {r : ℕ}
    (D : Derivation ℤ R R) :
    matDeriv D (1 : Matrix (Fin r) (Fin r) R) = 0 := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [matDeriv, Matrix.one_apply_eq]
  · simp [matDeriv, Matrix.one_apply_ne h]

theorem discrepancy_omega_eq_nabla_proved
    {R : Type*} [CommRing R] {r : ℕ}
    (D : Derivation ℤ R R) (A c cInv σ σInv : Matrix (Fin r) (Fin r) R)
    (hc1 : c * cInv = 1) (_hc2 : cInv * c = 1)
    (_hσ1 : σ * σInv = 1) (_hσ2 : σInv * σ = 1)
    (hflat : matDeriv D c = A * c) :
    (σInv * c) * matDeriv D (cInv * σ) = σInv * (matDeriv D σ - A * σ) := by
  have h1 : matDeriv D c * cInv + c * matDeriv D cInv = 0 := by
    rw [← matDeriv_mul', hc1, matDeriv_one']
  have h2 : c * matDeriv D cInv = -A := by
    have hA : matDeriv D c * cInv = A := by
      rw [hflat, Matrix.mul_assoc, hc1, mul_one]
    rw [hA] at h1
    exact eq_neg_of_add_eq_zero_right h1
  calc (σInv * c) * matDeriv D (cInv * σ)
      = (σInv * c) * (matDeriv D cInv * σ + cInv * matDeriv D σ) := by rw [matDeriv_mul']
    _ = σInv * ((c * matDeriv D cInv) * σ + (c * cInv) * matDeriv D σ) := by
        simp only [mul_add, Matrix.mul_assoc]
    _ = σInv * ((-A) * σ + 1 * matDeriv D σ) := by rw [h2, hc1]
    _ = σInv * (matDeriv D σ - A * σ) := by
        rw [one_mul, Matrix.neg_mul, neg_add_eq_sub]

theorem transversality_tangent_sum_and_realification_proved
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
        ∃ w ∈ W, ∃ g ∈ Γ, τ w = w ∧ τ g = g ∧ v = w + g) := by
  constructor
  · intro Ω TW hsurj
    constructor
    · rw [eq_top_iff]
      intro x _
      have hx_mem : Ω x ∈ TW.map Ω := hsurj ⟨x, rfl⟩
      obtain ⟨w, hw, hΩw⟩ := hx_mem
      have hker : x - w ∈ LinearMap.ker Ω := by
        rw [LinearMap.mem_ker, map_sub, hΩw, sub_self]
      have hsum : w + (x - w) = x := add_sub_cancel w x
      rw [← hsum]
      exact Submodule.add_mem_sup hw hker
    · have h := LinearMap.finrank_range_add_finrank_ker Ω
      omega
  · intro τ W Γ hinvol hW hΓ htop v hv
    have hv_mem : v ∈ W ⊔ Γ := by rw [htop]; trivial
    obtain ⟨w₀, hw₀, g₀, hg₀, hv_eq⟩ := Submodule.mem_sup.mp hv_mem
    let half : ℂ := (2 : ℂ)⁻¹
    have hhalf_conj : starRingEnd ℂ half = half := by
      simp [half, map_inv₀, map_ofNat]
    let w : E := half • (w₀ + τ w₀)
    let g : E := half • (g₀ + τ g₀)
    refine ⟨w, W.smul_mem half (W.add_mem hw₀ (hW w₀ hw₀)),
      g, Γ.smul_mem half (Γ.add_mem hg₀ (hΓ g₀ hg₀)), ?_, ?_, ?_⟩
    · simp only [w, map_smulₛₗ, map_add, hhalf_conj, hinvol, add_comm]
    · simp only [g, map_smulₛₗ, map_add, hhalf_conj, hinvol, add_comm]
    · have hsum : w + g = half • (v + τ v) := by
        simp only [w, g, ← smul_add, ← hv_eq, map_add]
        congr 1
        abel
      rw [hsum, hv, ← two_smul ℂ v, smul_smul]
      simp [half]

theorem maurer_cartan_bracket_closure_proved
    {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (d A₀ : Submodule K A)
    (hA₀_mul : ∀ u ∈ A₀, ∀ v ∈ A₀, u * v ∈ A₀)
    (hMC : ∀ u ∈ d ⊓ A₀, ∀ v ∈ d ⊓ A₀, u * v - v * u ∈ d) :
    (∀ u ∈ d ⊓ A₀, ∀ v ∈ d ⊓ A₀, u * v - v * u ∈ d ⊓ A₀) ∧
    (∀ u v w : A,
      (u * (v * w - w * v) - (v * w - w * v) * u) +
      (v * (w * u - u * w) - (w * u - u * w) * v) +
      (w * (u * v - v * u) - (u * v - v * u) * w) = 0) := by
  constructor
  · intro u hu v hv
    exact ⟨hMC u hu v hv, A₀.sub_mem (hA₀_mul u hu.2 v hv.2) (hA₀_mul v hv.2 u hu.2)⟩
  · intro u v w
    noncomm_ring

theorem lem_3_1_transversality_proved (inp : TransversalityInputs) :
    inp.TW ⊔ inp.TGamma = ⊤ ∧
    Module.finrank ℂ inp.TE = inp.dimS + inp.dimH ∧
    (∀ v : inp.TE, inp.tau v = v →
      ∃ w ∈ inp.TW, ∃ g ∈ inp.TGamma,
        inp.tau w = w ∧ inp.tau g = g ∧ v = w + g) := by
  have hcore := @transversality_tangent_sum_and_realification_proved
    ℂ inp.TE inp.L inp.TE _ _ _ _ _ _ _ _ _
  obtain ⟨htop, hdim⟩ := hcore.1 inp.Omega inp.TW inp.mt_surj
  rw [inp.ker_eq] at htop hdim
  rw [inp.dimS_eq, inp.dimH_eq] at hdim
  exact ⟨htop, hdim, hcore.2 inp.tau inp.TW inp.TGamma inp.tau_invol inp.tau_TW inp.tau_TGamma htop⟩

/-! ### 2. Section 4: Derivation-Stable Ideal, Local Contraction, Gap-to-Decision, and Computability -/

theorem derivation_ideal_stabilizes_proved
    {R : Type*} [CommRing R] [IsNoetherianRing R] {s : ℕ}
    (D : Fin s → Derivation ℤ R R) (I : Ideal R) :
    Monotone (derivationIdealSeq D I) ∧
    (∃ N : ℕ,
      I ≤ derivationIdealSeq D I N ∧
      derivationIdealSeq D I (N + 1) = derivationIdealSeq D I N ∧
      ∀ (j : Fin s) (x : R), x ∈ derivationIdealSeq D I N → D j x ∈ derivationIdealSeq D I N) ∧
    (∀ (S : Set R) (J : Ideal R), J = Ideal.span S →
      (∀ (j : Fin s), ∀ g ∈ S, D j g ∈ J) →
      ∀ (j : Fin s) (x : R), x ∈ J → D j x ∈ J) := by
  have hmono : Monotone (derivationIdealSeq D I) := by
    refine monotone_nat_of_le_succ fun k => ?_
    exact le_sup_left
  refine ⟨hmono, ?_, ?_⟩
  · have hstab := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R)
      ⟨derivationIdealSeq D I, hmono⟩
    obtain ⟨N, hN⟩ := hstab
    have hstep : derivationIdealSeq D I (N + 1) = derivationIdealSeq D I N :=
      (hN (N + 1) (Nat.le_succ N)).symm
    refine ⟨N, hmono (Nat.zero_le N), hstep, ?_⟩
    intro j x hx
    have hmem : D j x ∈ derivationIdealSeq D I (N + 1) := by
      have hspan : Ideal.span (D j '' (derivationIdealSeq D I N : Set R)) ≤
          derivationIdealSeq D I (N + 1) := by
        exact le_trans
          (le_iSup (fun j : Fin s => Ideal.span (D j '' (derivationIdealSeq D I N : Set R))) j)
          le_sup_right
      exact hspan (Ideal.subset_span ⟨x, hx, rfl⟩)
    rwa [hstep] at hmem
  · intro S J hJ hgen j x hx
    rw [hJ] at hx
    refine Submodule.span_induction (p := fun y _ => D j y ∈ J) ?_ ?_ ?_ ?_ hx
    · intro g hg
      exact hgen j g hg
    · simp [J.zero_mem]
    · intro a b _ _ ha hb
      rw [map_add]
      exact J.add_mem ha hb
    · intro r a ha hDa
      change D j (r * a) ∈ J
      rw [(D j).leibniz, smul_eq_mul, smul_eq_mul]
      have haJ : a ∈ J := by rwa [hJ]
      exact J.add_mem (J.mul_mem_left r hDa) (J.mul_mem_right (D j r) haJ)

theorem contraction_unique_zero_and_witness_sound_proved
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
    (∀ (s h w d : ℕ), h ≤ w → w ≤ s + h → w - h = d → s - (s + h - w) = d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Q hQ_ne hQ_cl A hA_inj g K hK hmaps hlip
    have : CompleteSpace Q := hQ_cl.completeSpace_coe
    obtain ⟨z₀, hz₀⟩ := hQ_ne
    have : Nonempty Q := ⟨⟨z₀, hz₀⟩⟩
    let T : Q → Q := fun x => ⟨x.1 - A (g x.1), hmaps x.2⟩
    have hcontr : ContractingWith K T := ⟨hK, fun x y => hlip x.1 x.2 y.1 y.2⟩
    let fp : Q := hcontr.fixedPoint T
    have hfp_fix : T fp = fp := hcontr.fixedPoint_isFixedPt
    have hfix_iff : ∀ x : Q, T x = x ↔ g x.1 = 0 := by
      intro x
      constructor
      · intro hx
        have hval : x.1 - A (g x.1) = x.1 := congrArg Subtype.val hx
        have hA0 : A (g x.1) = 0 := sub_eq_self.mp hval
        exact hA_inj (by rwa [map_zero])
      · intro hgx
        apply Subtype.ext
        change x.1 - A (g x.1) = x.1
        rw [hgx, map_zero, sub_zero]
    refine ⟨fp.1, ⟨fp.2, (hfix_iff fp).mp hfp_fix⟩, ?_⟩
    rintro y ⟨hyQ, hgy⟩
    have hy_fix : T ⟨y, hyQ⟩ = ⟨y, hyQ⟩ := (hfix_iff ⟨y, hyQ⟩).mpr hgy
    have heq : (⟨y, hyQ⟩ : Q) = fp := hcontr.fixedPoint_unique hy_fix
    exact congrArg Subtype.val heq
  · intro eval I J b f hmem hI hJ hb
    have hle : I ⊔ J ≤ RingHom.ker eval := sup_le hI hJ
    have hker : eval (b * f) = 0 := hle hmem
    rw [map_mul] at hker
    exact (mul_eq_zero.mp hker).resolve_left hb
  · intro s h w d _ _ _
    omega

theorem gap_to_decision_proved
    (x a : ℝ) (n : ℕ) (_hx : 0 ≤ x)
    (hgap : x = 0 ∨ (2 : ℝ) ^ (-(n : ℤ)) ≤ x)
    (herr : |a - x| < (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ))) :
    x = 0 ↔ |a| < (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
  let ε : ℝ := (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ))
  have hε_pos : 0 < ε := by positivity
  have h2ε : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = 2 * ε := by
    simp only [ε]
    rw [show (-((n + 1 : ℕ) : ℤ)) = 1 + (-((n + 2 : ℕ) : ℤ)) by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  have h4ε : (2 : ℝ) ^ (-(n : ℤ)) = 4 * ε := by
    simp only [ε]
    rw [show (-(n : ℤ)) = 2 + (-((n + 2 : ℕ) : ℤ)) by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  rw [h2ε]
  constructor
  · intro hx0
    rw [hx0, sub_zero] at herr
    linarith
  · intro ha
    rcases hgap with hx0 | hge
    · exact hx0
    · exfalso
      rw [h4ε] at hge
      have hsub := (abs_lt.mp herr).1
      have ha_pos : 0 < a := by linarith
      rw [abs_of_pos ha_pos] at ha
      linarith

private lemma encode_int_ofNat (k : ℕ) : Encodable.encode (Int.ofNat k) = 2 * k := rfl
private lemma encode_int_negSucc (k : ℕ) : Encodable.encode (Int.negSucc k) = 2 * k + 1 := rfl

private lemma primrec_int_natAbs : Primrec (Int.natAbs : ℤ → ℕ) := by
  have h : Primrec (fun z : ℤ => (Encodable.encode z + 1) / 2) :=
    Primrec.nat_div.comp (Primrec.succ.comp Primrec.encode) (Primrec.const 2)
  refine h.of_eq fun z => ?_
  cases z with
  | ofNat k =>
      rw [encode_int_ofNat]
      change (2 * k + 1) / 2 = k
      omega
  | negSucc k =>
      rw [encode_int_negSucc]
      change (2 * k + 1 + 1) / 2 = k + 1
      omega

private lemma primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

theorem prop_4_1_sample_eq_computable_proved {Query : Type} [Primcodable Query]
    (inp : SampleEqualityInputs Query) :
    ComputablePred (fun q => inp.evalMod q = 0) := by
  let test : Query → Bool := fun q =>
    decide ((inp.approx q).1.natAbs * 2 ^ (inp.gapExp q + 1) < (inp.approx q).2 + 1)
  have htest_comp : Computable test := by
    have hnum : Computable (fun q : Query => (inp.approx q).1.natAbs) :=
      primrec_int_natAbs.to_comp.comp (Computable.fst.comp inp.approx_comp)
    have hpow : Computable (fun q : Query => 2 ^ (inp.gapExp q + 1)) :=
      primrec_nat_pow.to_comp.comp
        (Computable.const 2) (Primrec.succ.to_comp.comp inp.gapExp_comp)
    have hlhs : Computable (fun q : Query => (inp.approx q).1.natAbs * 2 ^ (inp.gapExp q + 1)) :=
      Primrec.nat_mul.to_comp.comp hnum hpow
    have hrhs : Computable (fun q : Query => (inp.approx q).2 + 1) :=
      Primrec.succ.to_comp.comp (Computable.snd.comp inp.approx_comp)
    have hlt_prim : Primrec (fun p : ℕ × ℕ => decide (p.1 < p.2)) := by
      convert Primrec.nat_lt.choose_spec
    exact hlt_prim.to_comp.comp (hlhs.pair hrhs)
  rw [ComputablePred.computable_iff]
  refine ⟨test, htest_comp, funext fun q => propext ?_⟩
  rw [gap_to_decision_proved (inp.evalMod q) (ratCodeVal (inp.approx q)) (inp.gapExp q)
    (inp.evalMod_nonneg q) (inp.gap_property q) (inp.approx_err q)]
  simp only [test, decide_eq_true_eq, ratCodeVal]
  have hd_pos : (0 : ℝ) < ((inp.approx q).2 : ℝ) + 1 := by positivity
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (inp.gapExp q + 1) := by positivity
  have hpow_eq : (2 : ℝ) ^ (-((inp.gapExp q + 1 : ℕ) : ℤ)) = ((2 : ℝ) ^ (inp.gapExp q + 1))⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  rw [hpow_eq, abs_div, abs_of_pos hd_pos, ← Int.cast_abs,
    show |(inp.approx q).1| = ((inp.approx q).1.natAbs : ℤ) from Int.abs_eq_natAbs _,
    Int.cast_natCast, div_lt_iff₀ hd_pos, mul_comm ((2 : ℝ) ^ (inp.gapExp q + 1))⁻¹,
    ← div_eq_mul_inv, lt_div_iff₀ hpow_pos]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

theorem thm_2_1_precision_computable_proved {ApproxQuery PrecQuery Sentence : Type}
    [Primcodable ApproxQuery] [Primcodable PrecQuery] [Primcodable Sentence]
    (inp : PrecisionOracleInputs ApproxQuery PrecQuery Sentence) :
    ComputablePred inp.IsZeroOnGraph ∧ ComputablePred inp.ThRS := by
  have hprec : ComputablePred inp.IsZeroOnGraph :=
    ComputablePred.computable_iff_re_compl_re'.mpr ⟨inp.pos_re, inp.neg_re⟩
  exact ⟨hprec, inp.miller_criterion inp.approx_re hprec⟩

private lemma primrec_ofNat_int : Primrec (Denumerable.ofNat ℤ) :=
  Primrec.encode_iff.mp (Primrec.id.of_eq fun n => (Equiv.apply_symm_apply _ n).symm)

private lemma primrec_int_succ : Primrec (fun z : ℤ => z + 1) := by
  rw [← Primrec.encode_iff]
  let f : ℕ → ℕ := fun e => if e % 2 = 0 then e + 2 else if e = 1 then 0 else e - 2
  have hf : Primrec f := by
    have h1 : PrimrecPred (fun e : ℕ => e % 2 = 0) :=
      Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)
    have h2 : PrimrecPred (fun e : ℕ => e = 1) :=
      Primrec.eq.comp Primrec.id (Primrec.const 1)
    exact Primrec.ite h1
      (Primrec.nat_add.comp Primrec.id (Primrec.const 2))
      (Primrec.ite h2 (Primrec.const 0) (Primrec.nat_sub.comp Primrec.id (Primrec.const 2)))
  refine (hf.comp Primrec.encode).of_eq fun z => ?_
  cases z with
  | ofNat k =>
      change f (Encodable.encode (Int.ofNat k)) = Encodable.encode (Int.ofNat (k + 1))
      rw [encode_int_ofNat, encode_int_ofNat]
      simp only [f]
      split_ifs <;> omega
  | negSucc k =>
      cases k with
      | zero =>
          change f (Encodable.encode (Int.negSucc 0)) = Encodable.encode (Int.ofNat 0)
          rw [encode_int_negSucc, encode_int_ofNat]
          simp [f]
      | succ k =>
          change f (Encodable.encode (Int.negSucc (k + 1))) = Encodable.encode (Int.negSucc k)
          rw [encode_int_negSucc, encode_int_negSucc]
          simp only [f]
          split_ifs <;> omega

theorem thm_1_3_restricted_computable_proved {ApproxQuery PrecQuery Formula1 Sentence : Type}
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
        cinp.val ψ < ((approx (ψ, k) + 1 : ℤ) : ℝ) / ((2 : ℝ) ^ k)) := by
  have hThRS : ComputablePred pinp.ThRS := (thm_2_1_precision_computable_proved pinp).2
  obtain ⟨decTh, hdecTh_comp, hdecTh_eq⟩ := ComputablePred.computable_iff.mp hThRS
  have hdecTh_iff : ∀ s : Sentence, decTh s = true ↔ cinp.ThRS s := by
    intro s
    rw [hTh]
    have := congrFun hdecTh_eq s
    simpa using this.symm
  have hSing : ComputablePred cinp.IsSingleton := by
    rw [ComputablePred.computable_iff]
    refine ⟨fun ψ => decTh (cinp.singletonSent ψ), hdecTh_comp.comp cinp.singletonSent_comp,
      funext fun ψ => propext ?_⟩
    rw [← cinp.singletonSent_iff, ← hdecTh_iff]
  have hCmp : ∃ cmp : Formula1 × Formula1 → Bool, Computable cmp ∧
      ∀ ψ₁ ψ₂, cinp.IsSingleton ψ₁ → cinp.IsSingleton ψ₂ →
        (cmp (ψ₁, ψ₂) = true ↔ cinp.val ψ₁ < cinp.val ψ₂) := by
    refine ⟨fun p => decTh (cinp.ltConstSent p), hdecTh_comp.comp cinp.ltConstSent_comp, ?_⟩
    intro ψ₁ ψ₂ h1 h2
    rw [hdecTh_iff, cinp.ltConstSent_iff ψ₁ ψ₂ h1 h2]
  have hApprox : ∃ approx : Formula1 × ℕ → ℤ, Computable approx ∧
      ∀ ψ k, cinp.IsSingleton ψ →
        (approx (ψ, k) : ℝ) / ((2 : ℝ) ^ k) ≤ cinp.val ψ ∧
        cinp.val ψ < ((approx (ψ, k) + 1 : ℤ) : ℝ) / ((2 : ℝ) ^ k) := by
    let P : (Formula1 × ℕ) → ℕ → Prop := fun p n =>
      (decTh (cinp.singletonSent p.1) = false) ∨
      (decTh (cinp.ltDyadicSent (p.1, Denumerable.ofNat ℤ n, p.2)) = false ∧
       decTh (cinp.ltDyadicSent (p.1, Denumerable.ofNat ℤ n + 1, p.2)) = true)
    let Pbool : (Formula1 × ℕ) × ℕ → Bool := fun ⟨⟨ψ, k⟩, n⟩ =>
      (!decTh (cinp.singletonSent ψ)) ||
      ((!decTh (cinp.ltDyadicSent (ψ, Denumerable.ofNat ℤ n, k))) &&
        decTh (cinp.ltDyadicSent (ψ, Denumerable.ofNat ℤ n + 1, k)))
    have hPbool_comp : Computable Pbool := by
      have hψ : Computable (fun q : (Formula1 × ℕ) × ℕ => q.1.1) :=
        Computable.fst.comp Computable.fst
      have hk : Computable (fun q : (Formula1 × ℕ) × ℕ => q.1.2) :=
        Computable.snd.comp Computable.fst
      have hz : Computable (fun q : (Formula1 × ℕ) × ℕ => Denumerable.ofNat ℤ q.2) :=
        primrec_ofNat_int.to_comp.comp Computable.snd
      have hz1 : Computable (fun q : (Formula1 × ℕ) × ℕ => Denumerable.ofNat ℤ q.2 + 1) :=
        primrec_int_succ.to_comp.comp hz
      have hb0 : Computable (fun q : (Formula1 × ℕ) × ℕ => !decTh (cinp.singletonSent q.1.1)) :=
        (Primrec.dom_bool (!·)).to_comp.comp (hdecTh_comp.comp (cinp.singletonSent_comp.comp hψ))
      have hb1 : Computable (fun q : (Formula1 × ℕ) × ℕ =>
          !decTh (cinp.ltDyadicSent (q.1.1, Denumerable.ofNat ℤ q.2, q.1.2))) :=
        (Primrec.dom_bool (!·)).to_comp.comp
          (hdecTh_comp.comp (cinp.ltDyadicSent_comp.comp (hψ.pair (hz.pair hk))))
      have hb2 : Computable (fun q : (Formula1 × ℕ) × ℕ =>
          decTh (cinp.ltDyadicSent (q.1.1, Denumerable.ofNat ℤ q.2 + 1, q.1.2))) :=
        hdecTh_comp.comp (cinp.ltDyadicSent_comp.comp (hψ.pair (hz1.pair hk)))
      have hand : Computable (fun q : (Formula1 × ℕ) × ℕ =>
          (!decTh (cinp.ltDyadicSent (q.1.1, Denumerable.ofNat ℤ q.2, q.1.2))) &&
          decTh (cinp.ltDyadicSent (q.1.1, Denumerable.ofNat ℤ q.2 + 1, q.1.2))) :=
        (Primrec.dom_bool₂ (· && ·)).to_comp.comp hb1 hb2
      exact (Primrec.dom_bool₂ (· || ·)).to_comp.comp hb0 hand
    have hP_comp : ComputablePred (fun q : (Formula1 × ℕ) × ℕ => P q.1 q.2) := by
      rw [ComputablePred.computable_iff]
      refine ⟨Pbool, hPbool_comp, funext fun ⟨⟨ψ, k⟩, n⟩ => propext ?_⟩
      simp [P, Pbool]
    have hP_ex : ∀ p : Formula1 × ℕ, ∃ n : ℕ, P p n := by
      rintro ⟨ψ, k⟩
      by_cases hs : cinp.IsSingleton ψ
      · let m : ℤ := ⌊cinp.val ψ * (2 : ℝ) ^ k⌋
        refine ⟨Encodable.encode m, Or.inr ⟨?_, ?_⟩⟩
        · rw [Denumerable.ofNat_encode, Bool.eq_false_iff]
          intro htrue
          have hlt := (cinp.ltDyadicSent_iff ψ m k hs).mp ((hdecTh_iff _).mp htrue)
          have hfl : (m : ℝ) ≤ cinp.val ψ * (2 : ℝ) ^ k := Int.floor_le _
          have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          have hle : (m : ℝ) / (2 : ℝ) ^ k ≤ cinp.val ψ := (div_le_iff₀ h2k).mpr hfl
          linarith
        · rw [Denumerable.ofNat_encode, hdecTh_iff, cinp.ltDyadicSent_iff ψ (m + 1) k hs]
          have hlt : cinp.val ψ * (2 : ℝ) ^ k < (m : ℝ) + 1 := Int.lt_floor_add_one _
          have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          rw [lt_div_iff₀ h2k]
          exact_mod_cast hlt
      · refine ⟨0, Or.inl ?_⟩
        rw [Bool.eq_false_iff]
        intro htrue
        exact hs ((cinp.singletonSent_iff ψ).mp ((hdecTh_iff _).mp htrue))
    classical
    have hfind_comp : Computable (fun p : Formula1 × ℕ => Nat.find (hP_ex p)) :=
      Computable.find hP_comp hP_ex
    refine ⟨fun p => Denumerable.ofNat ℤ (Nat.find (hP_ex p)),
      primrec_ofNat_int.to_comp.comp hfind_comp, ?_⟩
    intro ψ k hsing
    have hspec := Nat.find_spec (hP_ex (ψ, k))
    have hsing_true : decTh (cinp.singletonSent ψ) = true :=
      (hdecTh_iff _).mpr ((cinp.singletonSent_iff ψ).mpr hsing)
    rcases hspec with hfalse | ⟨hge, hlt⟩
    · rw [hsing_true] at hfalse
      contradiction
    · constructor
      · by_contra hnot
        push Not at hnot
        have htrue : decTh (cinp.ltDyadicSent (ψ, Denumerable.ofNat ℤ (Nat.find (hP_ex (ψ, k))), k)) = true :=
          (hdecTh_iff _).mpr ((cinp.ltDyadicSent_iff _ _ _ hsing).mpr hnot)
        rw [htrue] at hge
        contradiction
      · exact (cinp.ltDyadicSent_iff _ _ _ hsing).mp ((hdecTh_iff _).mp hlt)
  exact ⟨hThRS, hSing, hCmp, hApprox⟩

end RealPeriodDecidability
end
