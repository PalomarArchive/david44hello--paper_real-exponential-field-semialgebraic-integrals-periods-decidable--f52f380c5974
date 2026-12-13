/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import RealPeriodDecidability.Defs.Basic
public import RealPeriodDecidability.Defs.Hypotheses
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section
noncomputable section

namespace RealPeriodDecidability

open Finset

theorem exp_growth_scheme_and_restricted_log_proved :
    ((1 : ℝ) / 4 < Real.exp (-1) ∧ Real.exp 1 < 4) ∧
    (∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 → Real.exp x ∈ Set.Ioo ((1 : ℝ) / 4) 4) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ x : ℝ, (n : ℝ) ^ 2 ≤ x → x ^ n ≤ Real.exp x) := by
  have he4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have hquarter : (1 : ℝ) / 4 < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ hepos he4
  refine ⟨⟨hquarter, he4⟩, ?_, ?_⟩
  · intro x hx
    exact ⟨lt_of_lt_of_le hquarter (Real.exp_le_exp.mpr hx.1),
      lt_of_le_of_lt (Real.exp_le_exp.mpr hx.2) he4⟩
  · intro n hn x hx
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
    set y : ℝ := x / (n : ℝ) with hy_def
    have hy_ge : (n : ℝ) ≤ y := by
      rw [hy_def, le_div_iff₀ hn_pos]
      nlinarith
    have hy_nonneg : 0 ≤ y := le_trans (le_of_lt hn_pos) hy_ge
    have hxy : (n : ℝ) * y = x := mul_div_cancel₀ x (ne_of_gt hn_pos)
    have hsum : (∑ i ∈ Finset.range 4, y ^ i / (i.factorial : ℝ)) ≤ Real.exp y :=
      Real.sum_le_exp_of_nonneg hy_nonneg 4
    have hpoly : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y := by
      simpa [Finset.sum_range_succ, Nat.factorial] using hsum
    have hny : (n : ℝ) * y ≤ Real.exp y := by
      have hny_poly : (n : ℝ) * y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 := by
        rcases eq_or_lt_of_le hn with rfl | hn2
        · simp only [Nat.cast_one, one_mul]
          nlinarith [sq_nonneg y]
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with rfl | hn3
          · have : ((Nat.succ 1 : ℕ) : ℝ) = 2 := by norm_num
            rw [this]
            nlinarith [sq_nonneg (y - 1)]
          · have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn3
            have h1 : (n : ℝ) ^ 2 * y ≤ y ^ 3 := by
              have : (n : ℝ) ^ 2 ≤ y ^ 2 := by nlinarith
              nlinarith
            have h2 : (n : ℝ) * y ≤ y ^ 2 := by nlinarith
            nlinarith
      exact le_trans hny_poly hpoly
    have hx_nonneg : 0 ≤ x := le_trans (sq_nonneg _) hx
    calc
      x ^ n = ((n : ℝ) * y) ^ n := by rw [hxy]
      _ ≤ (Real.exp y) ^ n := pow_le_pow_left₀ (by rw [hxy]; exact hx_nonneg) hny n
      _ = Real.exp ((n : ℝ) * y) := by rw [← Real.exp_nat_mul]
      _ = Real.exp x := by rw [hxy]

theorem thm_1_4_exp_computable_proved {SentenceExp FormulaExp : Type}
    [Primcodable SentenceExp] [Primcodable FormulaExp]
    (inp : ExpTransferInputs SentenceExp FormulaExp) :
    ComputablePred inp.ThExp ∧
    (∃ qe : FormulaExp → FormulaExp, Computable qe ∧
      ∀ φ : FormulaExp, inp.IsQF (qe φ) ∧ inp.EquivFormula φ (qe φ)) := by
  have hre_pos : REPred inp.ThExp := by
    have hr : Partrec (fun φ : SentenceExp =>
        Nat.rfind (fun n => Part.some (inp.proves (φ, n)))) :=
      Partrec.rfind inp.proves_comp.partrec
    refine hr.dom_re.of_eq fun φ => ?_
    have hdom := Nat.rfind_dom (p := (fun n => Part.some (inp.proves (φ, n)) : ℕ →. Bool))
    rw [hdom]
    constructor
    · rintro ⟨n, hn, -⟩
      exact inp.proves_sound φ n (by simpa using hn)
    · intro hφ
      obtain ⟨n, hn⟩ := inp.proves_complete φ hφ
      exact ⟨n, by simpa using hn, fun _ => trivial⟩
  have hre_neg : REPred (fun φ => ¬ inp.ThExp φ) := by
    have hcomp_neg : Computable (fun p : SentenceExp × ℕ => inp.proves (inp.negSent p.1, p.2)) :=
      inp.proves_comp.comp ((inp.negSent_comp.comp Computable.fst).pair Computable.snd)
    have hr : Partrec (fun φ : SentenceExp =>
        Nat.rfind (fun n => Part.some (inp.proves (inp.negSent φ, n)))) :=
      Partrec.rfind hcomp_neg.partrec
    refine hr.dom_re.of_eq fun φ => ?_
    have hdom := Nat.rfind_dom (p := (fun n => Part.some (inp.proves (inp.negSent φ, n)) : ℕ →. Bool))
    rw [hdom, ← inp.negSent_iff]
    constructor
    · rintro ⟨n, hn, -⟩
      exact inp.proves_sound (inp.negSent φ) n (by simpa using hn)
    · intro hφ
      obtain ⟨n, hn⟩ := inp.proves_complete (inp.negSent φ) hφ
      exact ⟨n, by simpa using hn, fun _ => trivial⟩
  have hcomp : ComputablePred inp.ThExp :=
    ComputablePred.computable_iff_re_compl_re'.mpr ⟨hre_pos, hre_neg⟩
  refine ⟨hcomp, ?_⟩
  classical
  have hP : ComputablePred (fun p : FormulaExp × ℕ => inp.EquivFormula p.1 (inp.qfEnum p.2)) := by
    have hred : ManyOneReducible
        (fun p : FormulaExp × ℕ => inp.EquivFormula p.1 (inp.qfEnum p.2)) inp.ThExp := by
      refine ⟨fun p => inp.equivSent (p.1, inp.qfEnum p.2),
        inp.equivSent_comp.comp (Computable.fst.pair (inp.qfEnum_comp.comp Computable.snd)), ?_⟩
      intro p
      exact (inp.equivSent_iff p.1 (inp.qfEnum p.2)).symm
    exact hcomp.computable_of_manyOneReducible hred
  have hfind : Computable (fun φ : FormulaExp => Nat.find (inp.qe_exists φ)) :=
    Computable.find hP inp.qe_exists
  refine ⟨fun φ => inp.qfEnum (Nat.find (inp.qe_exists φ)), inp.qfEnum_comp.comp hfind, ?_⟩
  intro φ
  exact ⟨inp.qfEnum_isQF _, Nat.find_spec (inp.qe_exists φ)⟩

theorem orthant_integral_diverges_iff_proved (δ : ℝ) (hδ : 0 < δ) (e : ℤ) :
    MeasureTheory.IntegrableOn (fun x : ℝ => x ^ e) (Set.Ioo 0 δ) MeasureTheory.volume ↔ 0 ≤ e := by
  have heq : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ e) (Set.Ioo 0 δ) MeasureTheory.volume ↔
      MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (e : ℝ)) (Set.Ioo 0 δ) MeasureTheory.volume := by
    refine MeasureTheory.integrableOn_congr_fun (fun x _ => ?_) measurableSet_Ioo
    exact (Real.rpow_intCast x e).symm
  rw [heq, intervalIntegral.integrableOn_Ioo_rpow_iff hδ]
  constructor
  · intro h
    have h' : (-1 : ℤ) < e := by exact_mod_cast h
    omega
  · intro h
    have h' : (-1 : ℤ) < e := by omega
    exact_mod_cast h'

theorem lem_6_1_snc_strat_semialg_proved {Param : Type} (inp : SNCStratInputs Param) :
    (∀ a, inp.IsFiniteVol a ↔ ∃ s, inp.inStratum s a ∧ ¬ inp.touchesPoleWall s a) ∧
    inp.isSemialgebraic inp.IsFiniteVol := by
  have hiff : ∀ a, inp.IsFiniteVol a ↔ ∃ s, inp.inStratum s a ∧ ¬ inp.touchesPoleWall s a := by
    intro a
    constructor
    · intro hfin
      obtain ⟨s, hs⟩ := inp.stratum_cover a
      exact ⟨s, hs, (inp.conv_iff_disjoint_pole s a hs).mp hfin⟩
    · rintro ⟨s, hs, hdisj⟩
      exact (inp.conv_iff_disjoint_pole s a hs).mpr hdisj
  refine ⟨hiff, ?_⟩
  have hfun : inp.IsFiniteVol = fun a => ∃ s, inp.inStratum s a ∧ ¬ inp.touchesPoleWall s a :=
    funext fun a => propext (hiff a)
  rw [hfun]
  exact inp.semialg_finUnion _ inp.stratum_semialg

theorem sos_polar_zero_iff_and_suspension_codim_proved :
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
    (∀ (deg N : ℕ), 1 ≤ deg → 1 ≤ deg * 4 ^ (N ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t N g d M₀ Z _ hZ
    obtain ⟨i₀, hi₀⟩ := hZ
    have hZsq_pos : 0 < ∑ i : Fin (N + 1), (Z i) ^ 2 := by
      have hpos : 0 < (Z i₀) ^ 2 := sq_pos_of_ne_zero hi₀
      have hle : (Z i₀) ^ 2 ≤ ∑ i : Fin (N + 1), (Z i) ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg (Z i)) (Finset.mem_univ i₀)
      linarith
    unfold sosPolar
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ => by positivity)]
    constructor
    · intro h a
      have ha := h a (Finset.mem_univ a)
      have hpow_ne : (∑ i : Fin (N + 1), (Z i) ^ 2) ^ (M₀ - d a) ≠ 0 :=
        pow_ne_zero _ (ne_of_gt hZsq_pos)
      have hsq : (g a Z) ^ 2 = 0 := (mul_eq_zero.mp ha).resolve_right hpow_ne
      exact sq_eq_zero_iff.mp hsq
    · intro h a _
      simp [h a]
  · intro t N g d M₀ c Z hd hhom
    unfold sosPolar
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hZsum : (∑ i : Fin (N + 1), ((c • Z) i) ^ 2) =
        c ^ 2 * ∑ i : Fin (N + 1), (Z i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [hhom a, hZsum, mul_pow, mul_pow]
    have hexp : 2 * d a + 2 * (M₀ - d a) = 2 * M₀ := by have := hd a; omega
    calc
      (c ^ d a) ^ 2 * (g a Z) ^ 2 * ((c ^ 2) ^ (M₀ - d a) * (∑ i, (Z i) ^ 2) ^ (M₀ - d a))
          = (c ^ (2 * d a) * c ^ (2 * (M₀ - d a))) *
              ((g a Z) ^ 2 * (∑ i, (Z i) ^ 2) ^ (M₀ - d a)) := by
            rw [← pow_mul, ← pow_mul, mul_comm (d a) 2]
            ring
      _ = c ^ (2 * M₀) * ((g a Z) ^ 2 * (∑ i, (Z i) ^ 2) ^ (M₀ - d a)) := by
            rw [← pow_add, hexp]
  · intro r₀ c' q hq1 hqr hqc
    omega
  · intro deg N hdeg
    have hpow : 1 ≤ 4 ^ (N ^ 2) := Nat.one_le_pow _ _ (by norm_num)
    exact Nat.mul_pos hdeg hpow

private lemma arg_of_re_pos_eq_arctan (u v : ℝ) (hu : 0 < u) :
    Complex.arg ⟨u, v⟩ = Real.arctan (v / u) := by
  set z : ℂ := ⟨u, v⟩
  have hz_ne : z ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [z] at this
    linarith
  have hcos_pos : 0 < Real.cos (Complex.arg z) := by
    rw [Complex.cos_arg hz_ne]
    exact div_pos hu (norm_pos_iff.mpr hz_ne)
  have harg_lo : -(Real.pi / 2) < Complex.arg z := by
    by_contra h
    push Not at h
    have hgt : -Real.pi < Complex.arg z := Complex.neg_pi_lt_arg z
    have hcos_le : Real.cos (Complex.arg z) ≤ 0 := by
      have : Real.cos (Complex.arg z) = Real.cos (-Complex.arg z) := (Real.cos_neg _).symm
      rw [this]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    linarith
  have harg_hi : Complex.arg z < Real.pi / 2 := by
    by_contra h
    push Not at h
    have hle : Complex.arg z ≤ Real.pi + Real.pi / 2 := by
      linarith [Complex.arg_le_pi z, Real.pi_pos]
    have hcos_le : Real.cos (Complex.arg z) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le h hle
    linarith
  have htan : Real.tan (Complex.arg z) = v / u := by
    rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hz_ne]
    have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz_ne
    change (v / ‖z‖) / (u / ‖z‖) = v / u
    field_simp [hnorm]
  rw [← htan, Real.arctan_tan harg_lo harg_hi]

theorem rotated_sector_cover_and_arg_plus_proved :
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
          Complex.I * ↑(argPlus w.re w.im + (σ : ℝ) * (Real.pi / 2) + 2 * Real.pi * (ℓ : ℝ))) = z) := by
  have harg : ∀ u v : ℝ, 0 < u →
      argPlusInput u v ∈ Set.Icc (-1 : ℝ) 1 ∧
      argPlus u v = Complex.arg ⟨u, v⟩ ∧
      argPlus u v ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro u v hu
    have harg_eq : Complex.arg ⟨u, v⟩ = Real.arctan (v / u) := arg_of_re_pos_eq_arctan u v hu
    have hplus_eq : argPlus u v = Real.arctan (v / u) := by
      unfold argPlus
      by_cases h1 : |v| ≤ u
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : u < v
        · simp only [h2, ↓reduceIte]
          have hv : 0 < v := lt_trans hu h2
          have hinv : v / u = (u / v)⁻¹ := (inv_div u v).symm
          rw [hinv, Real.arctan_inv_of_pos (div_pos hu hv)]
        · simp only [h2, ↓reduceIte]
          have hv_neg : v < 0 := by
            rcases le_or_gt 0 v with hv0 | hv0
            · exfalso
              rw [abs_of_nonneg hv0] at h1
              exact h2 (lt_of_not_ge h1)
            · exact hv0
          have hinv : v / u = (u / v)⁻¹ := (inv_div u v).symm
          rw [hinv, Real.arctan_inv_of_neg (div_neg_of_pos_of_neg hu hv_neg)]
    refine ⟨?_, by rw [hplus_eq, harg_eq], ?_⟩
    · unfold argPlusInput
      split_ifs with h1
      · rw [Set.mem_Icc, le_div_iff₀ hu, div_le_iff₀ hu]
        have habs := abs_le.mp h1
        constructor <;> linarith
      · push Not at h1
        have hv_ne : v ≠ 0 := by
          intro hv0
          rw [hv0, abs_zero] at h1
          linarith
        rw [Set.mem_Icc]
        rcases lt_or_gt_of_ne hv_ne with hv_neg | hv_pos
        · have hv_abs : |v| = -v := abs_of_neg hv_neg
          rw [le_div_iff_of_neg hv_neg, div_le_iff_of_neg hv_neg]
          constructor <;> linarith
        · have hv_abs : |v| = v := abs_of_pos hv_pos
          rw [le_div_iff₀ hv_pos, div_le_iff₀ hv_pos]
          constructor <;> linarith
    · rw [hplus_eq]
      exact Real.arctan_mem_Ioo (v / u)
  refine ⟨?_, harg, ?_⟩
  · intro z hz
    by_cases h1 : 0 < z.re
    · exact ⟨0, by simpa using h1⟩
    · by_cases h2 : 0 < z.im
      · exact ⟨1, by simpa using h2⟩
      · by_cases h3 : z.re < 0
        · exact ⟨2, by simpa [sq] using neg_pos.mpr h3⟩
        · by_cases h4 : z.im < 0
          · refine ⟨3, ?_⟩
            have hI3 : (-Complex.I) ^ (3 : ℕ) = Complex.I := by
              calc (-Complex.I) ^ (3 : ℕ) = (-Complex.I) * (-Complex.I) * (-Complex.I) := by ring
              _ = Complex.I := by simp
            rw [show ((3 : Fin 4) : ℕ) = 3 from rfl, hI3]
            simpa using neg_pos.mpr h4
          · exfalso
            apply hz
            apply Complex.ext <;> simp <;> linarith
  · intro u v σ ℓ z w hw
    have hnorm_w : ‖w‖ = ‖z‖ := by
      simp [w, norm_pow]
    have hnorm_z : ‖z‖ = Real.sqrt (u ^ 2 + v ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [z, sq]
    have hpos_sum : 0 < u ^ 2 + v ^ 2 := by
      have hw_ne : w ≠ 0 := by
        intro h0
        rw [h0, Complex.zero_re] at hw
        exact lt_irrefl _ hw
      have hz_ne : z ≠ 0 := by
        intro hz0
        apply hw_ne
        simp [w, hz0]
      have : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      rw [hnorm_z, Real.sqrt_pos] at this
      exact this
    have hexp_mag : Complex.exp (↑(Real.log (u ^ 2 + v ^ 2) / 2) : ℂ) = (‖w‖ : ℂ) := by
      rw [← Complex.ofReal_exp]
      have hsq : Real.exp (Real.log (u ^ 2 + v ^ 2) / 2) = Real.sqrt (u ^ 2 + v ^ 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos_sum]
        ring_nf
      rw [hsq, ← hnorm_z, ← hnorm_w]
    have harg_w : argPlus w.re w.im = Complex.arg w := by
      have h := (harg w.re w.im hw).2.1
      simpa using h
    have hexp_split :
        Complex.exp (Complex.I * ↑(argPlus w.re w.im + (σ : ℝ) * (Real.pi / 2) + 2 * Real.pi * (ℓ : ℝ))) =
        Complex.exp (↑(Complex.arg w) * Complex.I) * Complex.I ^ (σ : ℕ) := by
      rw [harg_w]
      have h1 : Complex.I * ↑(Complex.arg w + (σ : ℝ) * (Real.pi / 2) + 2 * Real.pi * (ℓ : ℝ)) =
          (↑(Complex.arg w) * Complex.I) +
          ((σ : ℕ) : ℂ) * (Real.pi / 2 * Complex.I) +
          (ℓ : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [h1, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
    rw [Complex.exp_add, hexp_mag, hexp_split, ← mul_assoc, Complex.norm_mul_exp_arg_mul_I]
    calc
      w * Complex.I ^ (σ : ℕ) = Complex.I ^ (σ : ℕ) * ((-Complex.I) ^ (σ : ℕ) * z) := by
        rw [mul_comm]
      _ = (Complex.I * (-Complex.I)) ^ (σ : ℕ) * z := by
        rw [← mul_assoc, ← mul_pow]
      _ = z := by
        have hII : Complex.I * (-Complex.I) = 1 := by simp
        rw [hII, one_pow, one_mul]

theorem thm_1_5_and_6_4_kz_computable_proved {SentKZ SentVol SentPerExp : Type}
    [Primcodable SentKZ] [Primcodable SentVol] [Primcodable SentPerExp]
    (inp : KZTranslationInputs SentKZ SentVol SentPerExp) :
    ManyOneReducible inp.ThVol inp.ThPerExp ∧
    ComputablePred inp.ThKZ ∧
    ComputablePred inp.ThVol := by
  have hvol : ManyOneReducible inp.ThVol inp.ThPerExp :=
    inp.vol_to_kz.trans inp.kz_to_perExp
  exact ⟨hvol,
    inp.perExp_decidable.computable_of_manyOneReducible inp.kz_to_perExp,
    inp.perExp_decidable.computable_of_manyOneReducible hvol⟩

theorem neg_integral_literal_iff_proved {α β : Type*} (I : α → β → Prop)
    (hfn : IsFunctionalRel I) (a : α) (y : β) :
    ¬ I a y ↔ ¬ ConvPred I a ∨ ∃ v, I a v ∧ v ≠ y := by
  constructor
  · intro hnot
    by_cases hconv : ConvPred I a
    · right
      obtain ⟨v, hv⟩ := hconv
      refine ⟨v, hv, ?_⟩
      rintro rfl
      exact hnot hv
    · left
      exact hconv
  · rintro (hnotconv | ⟨v, hv, hne⟩)
    · intro h
      exact hnotconv ⟨y, h⟩
    · intro h
      exact hne (hfn a v y hv h)

theorem thm_1_6_effective_model_completeness_proved {Formula Sentence : Type}
    [Primcodable Formula] [Primcodable Sentence]
    (inp : ModelCompletenessInputs Formula Sentence) :
    ∃ red : Formula → Formula, Computable red ∧
      ∀ φ : Formula, inp.IsExistential (red φ) ∧ inp.Equiv φ (red φ) := by
  classical
  have hP : ComputablePred (fun p : Formula × ℕ => inp.Equiv p.1 (inp.existEnum p.2)) := by
    have hred : ManyOneReducible
        (fun p : Formula × ℕ => inp.Equiv p.1 (inp.existEnum p.2)) inp.Th := by
      refine ⟨fun p => inp.equivSent (p.1, inp.existEnum p.2),
        inp.equivSent_comp.comp (Computable.fst.pair (inp.existEnum_comp.comp Computable.snd)), ?_⟩
      intro p
      exact (inp.equivSent_iff p.1 (inp.existEnum p.2)).symm
    exact inp.th_decidable.computable_of_manyOneReducible hred
  have hfind : Computable (fun φ : Formula => Nat.find (inp.existential_exists φ)) :=
    Computable.find hP inp.existential_exists
  refine ⟨fun φ => inp.existEnum (Nat.find (inp.existential_exists φ)),
    inp.existEnum_comp.comp hfind, ?_⟩
  intro φ
  exact ⟨inp.existEnum_isExist _, Nat.find_spec (inp.existential_exists φ)⟩

end RealPeriodDecidability
end
