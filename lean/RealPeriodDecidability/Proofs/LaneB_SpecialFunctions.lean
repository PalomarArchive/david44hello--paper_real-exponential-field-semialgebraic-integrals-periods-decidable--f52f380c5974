/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import RealPeriodDecidability.Defs.Basic
public import RealPeriodDecidability.Defs.Hypotheses
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section
noncomputable section

namespace RealPeriodDecidability

open Finset

theorem elementary_trig_and_log_identities_proved :
    (4 * Real.arctan 1 = Real.pi) ∧
    (∀ x : ℝ, Real.arccos x = Real.pi / 2 - Real.arcsin x) ∧
    (∀ x : ℝ, -Real.pi < x → x < Real.pi →
      Real.sin x = 2 * Real.tan (x / 2) / (1 + Real.tan (x / 2) ^ 2) ∧
      Real.cos x = (1 - Real.tan (x / 2) ^ 2) / (1 + Real.tan (x / 2) ^ 2)) ∧
    (∀ u : ℝ,
      Real.sin (2 * u) = 2 * Real.sin u * Real.cos u ∧
      Real.cos (2 * u) = Real.cos u ^ 2 - Real.sin u ^ 2) ∧
    (∀ M : ℚ, 0 < M → ∃ r : ℕ, (M : ℝ) < (2 : ℝ) ^ r * Real.pi) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.arctan_one]
    ring
  · intro x
    rfl
  · intro x hlo hhi
    set u : ℝ := x / 2 with hu_def
    have hcos_pos : 0 < Real.cos u :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hu_def], by linarith [hu_def]⟩
    have hcos_ne : Real.cos u ≠ 0 := ne_of_gt hcos_pos
    have hx2 : x = 2 * u := by linarith [hu_def]
    have hsc : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
    have h1tan : 1 + Real.tan u ^ 2 = (Real.cos u ^ 2)⁻¹ := by
      rw [Real.tan_eq_sin_div_cos, div_pow]
      field_simp [hcos_ne]
      linarith
    rw [hx2, Real.sin_two_mul, Real.cos_two_mul, h1tan, Real.tan_eq_sin_div_cos]
    constructor
    · field_simp [hcos_ne]
    · field_simp [hcos_ne]
      linarith
  · intro u
    refine ⟨Real.sin_two_mul u, ?_⟩
    rw [Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq u]
  · intro M _
    obtain ⟨r, hr⟩ := exists_nat_gt (M : ℝ)
    refine ⟨r, ?_⟩
    have hpow : (r : ℝ) < (2 : ℝ) ^ r := by exact_mod_cast Nat.lt_two_pow_self
    have hpi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
    nlinarith

theorem abel_defect_uniform_bound_proved
    {ι : Type*} {G : ι → Type*} [∀ τ, AddGroup (G τ)]
    (A : ∀ τ, G τ → ℝ × ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hbdd : ∀ τ, ∃ M : ℝ, ∀ P : G τ, max |(A τ P).1| |(A τ P).2| ≤ M)
    (hdef : ∀ τ (P Q : G τ),
      max |(A τ (P + Q)).1 - (A τ P).1 - (A τ Q).1|
          |(A τ (P + Q)).2 - (A τ P).2 - (A τ Q).2| ≤ C) :
    ∀ τ (P : G τ), max |(A τ P).1| |(A τ P).2| ≤ C := by
  intro τ
  have _ := hC
  let f : G τ → ℝ := fun P => max |(A τ P).1| |(A τ P).2|
  let S : Set ℝ := Set.range f
  have hS_ne : S.Nonempty := ⟨f 0, 0, rfl⟩
  obtain ⟨M, hM⟩ := hbdd τ
  have hS_bdd : BddAbove S := by
    refine ⟨M, ?_⟩
    rintro _ ⟨P, rfl⟩
    exact hM P
  set m₀ : ℝ := sSup S
  have hf_le : ∀ P : G τ, f P ≤ m₀ := fun P => le_csSup hS_bdd ⟨P, rfl⟩
  have h2f : ∀ P : G τ, 2 * f P ≤ m₀ + C := by
    intro P
    have hPP : f (P + P) ≤ m₀ := hf_le (P + P)
    have hd := hdef τ P P
    have h1 : 2 * |(A τ P).1| ≤ m₀ + C := by
      have htri : |(A τ P).1 + (A τ P).1| ≤
          |(A τ (P + P)).1| + |(A τ (P + P)).1 - (A τ P).1 - (A τ P).1| := by
        have heq : (A τ P).1 + (A τ P).1 =
            (A τ (P + P)).1 - ((A τ (P + P)).1 - (A τ P).1 - (A τ P).1) := by ring
        rw [heq]
        exact abs_sub _ _
      have h2x : |(A τ P).1 + (A τ P).1| = 2 * |(A τ P).1| := by
        rw [← two_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h1a : |(A τ (P + P)).1| ≤ m₀ := le_trans (le_max_left _ _) hPP
      have h1b : |(A τ (P + P)).1 - (A τ P).1 - (A τ P).1| ≤ C := le_trans (le_max_left _ _) hd
      linarith
    have h2 : 2 * |(A τ P).2| ≤ m₀ + C := by
      have htri : |(A τ P).2 + (A τ P).2| ≤
          |(A τ (P + P)).2| + |(A τ (P + P)).2 - (A τ P).2 - (A τ P).2| := by
        have heq : (A τ P).2 + (A τ P).2 =
            (A τ (P + P)).2 - ((A τ (P + P)).2 - (A τ P).2 - (A τ P).2) := by ring
        rw [heq]
        exact abs_sub _ _
      have h2x : |(A τ P).2 + (A τ P).2| = 2 * |(A τ P).2| := by
        rw [← two_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h2a : |(A τ (P + P)).2| ≤ m₀ := le_trans (le_max_right _ _) hPP
      have h2b : |(A τ (P + P)).2 - (A τ P).2 - (A τ P).2| ≤ C := le_trans (le_max_right _ _) hd
      linarith
    have hfP : f P ≤ (m₀ + C) / 2 := max_le (by linarith) (by linarith)
    linarith
  have hm₀_le : m₀ ≤ (m₀ + C) / 2 := by
    refine csSup_le hS_ne ?_
    rintro _ ⟨P, rfl⟩
    linarith [h2f P]
  have hm₀_C : m₀ ≤ C := by linarith
  intro P
  exact le_trans (hf_le P) hm₀_C

private lemma risingFact_add {R : Type*} [CommRing R] (x : R) (a b : ℕ) :
    risingFact x (a + b) = risingFact x a * risingFact (x + (a : R)) b := by
  induction b with
  | zero => simp [risingFact]
  | succ b ih =>
    rw [Nat.add_succ, risingFact, risingFact, ih, mul_assoc]
    congr 1
    push_cast
    ring

private lemma real_beta_eq_complex_beta (α β : ℝ) :
    ((∫ t in Set.Ioo (0 : ℝ) 1, t ^ (α - 1) * (1 - t) ^ (β - 1) : ℝ) : ℂ) =
      Complex.betaIntegral (α : ℂ) (β : ℂ) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    ← intervalIntegral.integral_ofReal]
  unfold Complex.betaIntegral
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with t ht
  rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
  -- Note: `t = 1` is a single point, so avoid `t = 1` via `ae` or use `0 ≤ t`, `0 ≤ 1 - t`!
  -- Actually `ht : 0 < t ∧ t ≤ 1`. At `t = 1`, `1 - t = 0`, and both `0 ^ (β - 1)` match!
  have ht0 : 0 ≤ t := le_of_lt ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  push_cast
  rw [Complex.ofReal_cpow ht0, Complex.ofReal_cpow ht1]
  push_cast
  rfl

private lemma real_beta_step (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (α + 1 - 1) * (1 - t) ^ (β - 1)) =
      (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (α - 1) * (1 - t) ^ (β - 1)) * (α / (α + β)) := by
  have hαC : 0 < (α : ℂ).re := by simpa using hα
  have hβC : 0 < (β : ℂ).re := by simpa using hβ
  have hα1C : 0 < ((α : ℂ) + 1).re := by simp; linarith
  have hrec := Complex.betaIntegral_recurrence hαC hβC
  have hsplit : Complex.betaIntegral (α : ℂ) ((β : ℂ) + 1) =
      Complex.betaIntegral (α : ℂ) (β : ℂ) - Complex.betaIntegral ((α : ℂ) + 1) (β : ℂ) := by
    unfold Complex.betaIntegral
    rw [← intervalIntegral.integral_sub
      (Complex.betaIntegral_convergent hαC hβC)
      (Complex.betaIntegral_convergent hα1C hβC)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    by_cases h1 : t = 1
    · subst h1
      have hβ_ne : (β : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hβ
      simp [Complex.one_cpow, Complex.zero_cpow hβ_ne]
    · have ht_lt : t < 1 := lt_of_le_of_ne ht.2 h1
      have ht_ne : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht.1
      have h1t_ne : (1 - (t : ℂ)) ≠ 0 := by
        intro h0
        have : (1 - t : ℝ) = 0 := by exact_mod_cast h0
        linarith
      have hA : (t : ℂ) ^ ((α : ℂ) + 1 - 1) = (t : ℂ) ^ ((α : ℂ) - 1) * (t : ℂ) := by
        rw [show (α : ℂ) + 1 - 1 = ((α : ℂ) - 1) + 1 by ring, Complex.cpow_add _ _ ht_ne,
          Complex.cpow_one]
      have hB : (1 - (t : ℂ)) ^ ((β : ℂ) + 1 - 1) =
          (1 - (t : ℂ)) ^ ((β : ℂ) - 1) * (1 - (t : ℂ)) := by
        rw [show (β : ℂ) + 1 - 1 = ((β : ℂ) - 1) + 1 by ring, Complex.cpow_add _ _ h1t_ne,
          Complex.cpow_one]
      rw [hA, hB]
      ring
  have hC : ((α : ℂ) + (β : ℂ)) * Complex.betaIntegral ((α : ℂ) + 1) (β : ℂ) =
      (α : ℂ) * Complex.betaIntegral (α : ℂ) (β : ℂ) := by
    rw [hsplit] at hrec
    linear_combination -hrec
  have hcast1 : ((α + 1 : ℝ) : ℂ) = (α : ℂ) + 1 := by push_cast; rfl
  rw [← hcast1, ← real_beta_eq_complex_beta (α + 1) β, ← real_beta_eq_complex_beta α β] at hC
  have hR : (α + β) * (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (α + 1 - 1) * (1 - t) ^ (β - 1)) =
      α * (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (α - 1) * (1 - t) ^ (β - 1)) := by
    exact_mod_cast hC
  have hab_ne : α + β ≠ 0 := ne_of_gt (add_pos hα hβ)
  field_simp [hab_ne]
  linarith

theorem hypergeom_beta_shift_and_gap_liminf_proved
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
        ∃ δ ∈ Set.Ioo (0 : ℝ) η, g δ < ε) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x l L
    rw [← risingFact_add, ← risingFact_add, add_comm]
  · intro A B hA hAB l
    have hBA : 0 < B - A := sub_pos.mpr hAB
    induction l with
    | zero =>
      simp [risingFact]
    | succ l ih =>
      have hAl : 0 < A + (l : ℝ) := by positivity
      have hstep := real_beta_step (A + (l : ℝ)) (B - A) hAl hBA
      have hsum : A + (l : ℝ) + (B - A) = B + (l : ℝ) := by ring
      rw [hsum] at hstep
      have hcast : A + ((l + 1 : ℕ) : ℝ) - 1 = A + (l : ℝ) + 1 - 1 := by push_cast; ring
      rw [hcast, hstep, ih, risingFact, risingFact]
      have hBl_ne : B + (l : ℝ) ≠ 0 := by linarith
      have hrB_ne : risingFact B l ≠ 0 := by
        have hpos : ∀ k : ℕ, 0 < risingFact B k := by
          intro k
          induction k with
          | zero => simp [risingFact]
          | succ k ihk =>
            rw [risingFact]
            have : 0 < B + (k : ℝ) := by linarith
            exact mul_pos ihk this
        exact ne_of_gt (hpos l)
      field_simp [hBl_ne, hrB_ne]
  · intro δ₀ _ g hg_nonneg hg_int ε hε η hη hη_le
    by_contra hcontra
    push Not at hcontra
    have hsub : Set.Ioo (0 : ℝ) η ⊆ Set.Ioo (0 : ℝ) δ₀ :=
      Set.Ioo_subset_Ioo le_rfl hη_le
    have hg_η : MeasureTheory.IntegrableOn (fun δ => δ⁻¹ * g δ) (Set.Ioo 0 η) MeasureTheory.volume :=
      hg_int.mono_set hsub
    have hscaled : MeasureTheory.IntegrableOn (fun δ => ε⁻¹ * (δ⁻¹ * g δ)) (Set.Ioo 0 η) MeasureTheory.volume :=
      hg_η.const_mul ε⁻¹
    have hinv_int : MeasureTheory.IntegrableOn (fun δ : ℝ => δ ^ (-1 : ℝ)) (Set.Ioo 0 η) MeasureTheory.volume := by
      refine hscaled.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with δ hδ
      rw [Real.rpow_neg_one, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hδ.1))]
      have hge : ε ≤ g δ := hcontra δ hδ
      have hδinv : 0 ≤ δ⁻¹ := inv_nonneg.mpr (le_of_lt hδ.1)
      have h1 : ε * δ⁻¹ ≤ δ⁻¹ * g δ := by nlinarith
      have h2 : ε⁻¹ * (ε * δ⁻¹) ≤ ε⁻¹ * (δ⁻¹ * g δ) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hε))
      have h3 : ε⁻¹ * (ε * δ⁻¹) = δ⁻¹ := by field_simp [ne_of_gt hε]
      linarith
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff hη] at hinv_int
    exact lt_irrefl (-1 : ℝ) hinv_int

private lemma risingFact_one_eq_factorial (n : ℕ) :
    risingFact (1 : ℚ) n = (n.factorial : ℚ) := by
  induction n with
  | zero => simp [risingFact]
  | succ n ih =>
    rw [risingFact, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma risingFact_two_eq_factorial_succ (n : ℕ) :
    risingFact (2 : ℚ) n = ((n + 1).factorial : ℚ) := by
  induction n with
  | zero => simp [risingFact]
  | succ n ih =>
    rw [risingFact, ih, Nat.factorial_succ (n + 1)]
    push_cast
    ring

theorem polylog_series_identities_proved
    {R : Type*} [CommRing R] :
    (∀ (s n : ℕ),
      (risingFact (1 : ℚ) n) ^ (s + 1) / ((risingFact (2 : ℚ) n) ^ s * risingFact (1 : ℚ) n) =
        1 / ((n + 1 : ℚ) ^ s)) ∧
    (∀ (r : ℕ) (z : Fin r → R) (d : Fin r → ℕ),
      (∏ j : Fin r, (∏ k ∈ Finset.univ.filter (fun k : Fin r => j ≤ k), z k) ^ (d j)) =
      (∏ k : Fin r, (z k) ^ (∑ j ∈ Finset.univ.filter (fun j : Fin r => j ≤ k), d j))) := by
  refine ⟨?_, ?_⟩
  · intro s n
    rw [risingFact_one_eq_factorial, risingFact_two_eq_factorial_succ]
    have hfac_ne : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hsucc : ((n + 1).factorial : ℚ) = ((n + 1 : ℚ)) * (n.factorial : ℚ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hn1_ne : (n + 1 : ℚ) ≠ 0 := by positivity
    rw [hsucc, mul_pow, pow_succ]
    field_simp [hfac_ne, hn1_ne]
  · intro r z d
    calc
      (∏ j : Fin r, (∏ k ∈ Finset.univ.filter (fun k : Fin r => j ≤ k), z k) ^ (d j))
          = ∏ j : Fin r, ∏ k ∈ Finset.univ.filter (fun k : Fin r => j ≤ k), (z k) ^ (d j) := by
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [Finset.prod_pow]
      _ = ∏ j : Fin r, ∏ k : Fin r, if j ≤ k then (z k) ^ (d j) else 1 := by
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [Finset.prod_filter]
      _ = ∏ k : Fin r, ∏ j : Fin r, if j ≤ k then (z k) ^ (d j) else 1 := by
            rw [Finset.prod_comm]
      _ = ∏ k : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r => j ≤ k), (z k) ^ (d j) := by
            refine Finset.prod_congr rfl fun k _ => ?_
            rw [← Finset.prod_filter]
      _ = ∏ k : Fin r, (z k) ^ (∑ j ∈ Finset.univ.filter (fun j : Fin r => j ≤ k), d j) := by
            refine Finset.prod_congr rfl fun k _ => ?_
            rw [Finset.prod_pow_eq_pow_sum]

theorem thm_1_7_special_functions_computable_proved {SentSpecial SentPerExp : Type}
    [Primcodable SentSpecial] [Primcodable SentPerExp]
    (inp : SpecialFunctionsInputs SentSpecial SentPerExp) :
    ComputablePred inp.ThSpecial :=
  inp.perExp_decidable.computable_of_manyOneReducible inp.special_to_perExp

end RealPeriodDecidability
end
