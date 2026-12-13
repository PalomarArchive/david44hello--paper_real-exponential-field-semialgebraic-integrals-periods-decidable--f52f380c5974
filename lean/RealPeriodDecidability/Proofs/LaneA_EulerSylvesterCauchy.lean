/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import RealPeriodDecidability.Defs.Basic
public import RealPeriodDecidability.Defs.Hypotheses
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Computability.Primrec.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section
noncomputable section

namespace RealPeriodDecidability

open Matrix Finset

/-! ### 1. Commuting nilpotent matrices: Engel's theorem (`commuting_nilpotent_product_zero_proved`) -/

private lemma exists_common_ker_of_comm_nilpotent
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hV : Nontrivial V) :
    ∀ {s : ℕ} (T : Fin s → Module.End K V),
      (∀ i j, T i * T j = T j * T i) →
      (∀ i, IsNilpotent (T i)) →
      ∃ v : V, v ≠ 0 ∧ ∀ i : Fin s, T i v = 0 := by
  intro s
  induction s generalizing V with
  | zero =>
      intro _ _ _
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      exact ⟨v, hv, fun i => i.elim0⟩
  | succ s ih =>
      intro T hcomm hnil
      classical
      have h0 : ∃ k : ℕ, (T 0) ^ k = 0 := hnil 0
      let m := Nat.find h0
      have hm : (T 0) ^ m = 0 := Nat.find_spec h0
      have hm_pos : 0 < m := by
        by_contra h
        have hm0 : m = 0 := Nat.eq_zero_of_not_pos h
        rw [hm0, pow_zero] at hm
        obtain ⟨v, hv⟩ := exists_ne (0 : V)
        have : (1 : Module.End K V) v = (0 : Module.End K V) v := congrArg (fun f => f v) hm
        simp at this
        exact hv this
      have hm_pred : (T 0) ^ (m - 1) ≠ 0 := Nat.find_min h0 (Nat.sub_lt hm_pos Nat.one_pos)
      have hW_ne : ∃ w : V, w ≠ 0 ∧ T 0 w = 0 := by
        have : ∃ x : V, ((T 0) ^ (m - 1)) x ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hm_pred
          ext x
          exact hall x
        obtain ⟨x, hx⟩ := this
        refine ⟨((T 0) ^ (m - 1)) x, hx, ?_⟩
        have hstep : T 0 (((T 0) ^ (m - 1)) x) = ((T 0) ^ m) x := by
          have : m = m - 1 + 1 := (Nat.sub_add_cancel hm_pos).symm
          conv_rhs => rw [this, pow_succ']
          rfl
        rw [hstep, hm]
        rfl
      let W : Submodule K V := LinearMap.ker (T 0)
      have hW_nontriv : Nontrivial W := by
        obtain ⟨w, hw_ne, hw0⟩ := hW_ne
        refine ⟨⟨⟨w, hw0⟩, 0, ?_⟩⟩
        intro h
        exact hw_ne (congrArg Subtype.val h)
      have hpres : ∀ i : Fin s, ∀ x ∈ W, T i.succ x ∈ W := by
        intro i x hx
        change T 0 (T i.succ x) = 0
        have hc : (T 0 * T i.succ) x = (T i.succ * T 0) x :=
          congrArg (fun f => f x) (hcomm 0 i.succ)
        change (T 0 * T i.succ) x = 0
        rw [hc]
        change T i.succ (T 0 x) = 0
        rw [show T 0 x = 0 from hx, map_zero]
      let T' : Fin s → Module.End K W :=
        fun i => (T i.succ).restrict (hpres i)
      have hT'_apply : ∀ (i : Fin s) (x : W), (T' i x).1 = T i.succ x.1 := fun _ _ => rfl
      have hT'_pow : ∀ (i : Fin s) (k : ℕ) (x : W), (((T' i) ^ k) x).1 = ((T i.succ) ^ k) x.1 := by
        intro i k
        induction k with
        | zero => intro x; rfl
        | succ k ihk =>
            intro x
            rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hT'_apply, ihk]
      have hcomm' : ∀ i j : Fin s, T' i * T' j = T' j * T' i := by
        intro i j
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change (T' i (T' j x)).1 = (T' j (T' i x)).1
        rw [hT'_apply, hT'_apply, hT'_apply, hT'_apply]
        exact congrArg (fun f => f x.1) (hcomm i.succ j.succ)
      have hnil' : ∀ i : Fin s, IsNilpotent (T' i) := by
        intro i
        obtain ⟨k, hk⟩ := hnil i.succ
        refine ⟨k, ?_⟩
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change (((T' i) ^ k) x).1 = 0
        rw [hT'_pow, hk]
        rfl
      obtain ⟨u, hu_ne, hu_ker⟩ := ih hW_nontriv T' hcomm' hnil'
      refine ⟨u.1, ?_, ?_⟩
      · intro h
        exact hu_ne (Subtype.ext h)
      · intro i
        refine Fin.cases ?_ ?_ i
        · exact u.2
        · intro j
          have := congrArg Subtype.val (hu_ker j)
          simpa [hT'_apply] using this

private lemma end_comm_nilpotent_prod_zero
    {K : Type*} [Field K] :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (_hdim : Module.finrank K V ≤ n) {s : ℕ} (T : Fin s → Module.End K V)
      (_hcomm : ∀ i j, T i * T j = T j * T i)
      (_hnil : ∀ i, IsNilpotent (T i))
      (f : Fin n → Fin s),
      (List.ofFn (fun k : Fin n => T (f k))).prod = 0 := by
  intro n
  induction n with
  | zero =>
      intro V _ _ _ hdim s T _ _ f
      have h0 : Module.finrank K V = 0 := Nat.eq_zero_of_le_zero hdim
      have hsub : Subsingleton V := Module.finrank_zero_iff.mp h0
      apply LinearMap.ext
      intro x
      exact Subsingleton.elim _ _
  | succ n ih =>
      intro V _ _ _ hdim s T hcomm hnil f
      by_cases hV0 : Module.finrank K V = 0
      · have hsub : Subsingleton V := Module.finrank_zero_iff.mp hV0
        apply LinearMap.ext
        intro x
        exact Subsingleton.elim _ _
      · have hVpos : 0 < Module.finrank K V := Nat.pos_of_ne_zero hV0
        have hVnontriv : Nontrivial V := Module.nontrivial_of_finrank_pos hVpos
        let U : Submodule K V := ⨅ i : Fin s, LinearMap.ker (T i)
        obtain ⟨v₀, hv₀_ne, hv₀_ker⟩ := exists_common_ker_of_comm_nilpotent hVnontriv T hcomm hnil
        have hv₀_mem : v₀ ∈ U := by
          rw [Submodule.mem_iInf]
          exact hv₀_ker
        have hU_pos : 0 < Module.finrank K U :=
          Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v₀, hv₀_mem⟩, by
            intro h; exact hv₀_ne (congrArg Subtype.val h)⟩
        have hquot_lt : Module.finrank K (V ⧸ U) < Module.finrank K V := by
          have hsum := Submodule.finrank_quotient_add_finrank U
          omega
        have hquot_le : Module.finrank K (V ⧸ U) ≤ n := by omega
        have hU_inv : ∀ i : Fin s, U ≤ U.comap (T i) := by
          intro i x hx
          rw [Submodule.mem_comap]
          have hzero : T i x = 0 := by
            rw [Submodule.mem_iInf] at hx
            exact hx i
          rw [hzero]
          exact U.zero_mem
        let Tbar : Fin s → Module.End K (V ⧸ U) :=
          fun i => Submodule.mapQ U U (T i) (hU_inv i)
        have hTbar_mkQ : ∀ (i : Fin s) (x : V), Tbar i (U.mkQ x) = U.mkQ (T i x) :=
          fun _ _ => rfl
        have hTbar_pow : ∀ (i : Fin s) (k : ℕ) (x : V),
            ((Tbar i) ^ k) (U.mkQ x) = U.mkQ (((T i) ^ k) x) := by
          intro i k
          induction k with
          | zero => intro x; rfl
          | succ k ihk =>
              intro x
              rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ihk, hTbar_mkQ]
        have hcomm_bar : ∀ i j : Fin s, Tbar i * Tbar j = Tbar j * Tbar i := by
          intro i j
          apply LinearMap.ext
          intro x
          obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective U x
          change Tbar i (Tbar j (U.mkQ v)) = Tbar j (Tbar i (U.mkQ v))
          rw [hTbar_mkQ, hTbar_mkQ, hTbar_mkQ, hTbar_mkQ]
          exact congrArg U.mkQ (congrArg (fun g => g v) (hcomm i j))
        have hnil_bar : ∀ i : Fin s, IsNilpotent (Tbar i) := by
          intro i
          obtain ⟨k, hk⟩ := hnil i
          refine ⟨k, ?_⟩
          apply LinearMap.ext
          intro x
          obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective U x
          rw [hTbar_pow, hk]
          simp
        have hprod_bar := ih hquot_le Tbar hcomm_bar hnil_bar (fun k : Fin n => f k.succ)
        have hmkQ_list : ∀ (l : List (Fin s)) (x : V),
            (l.map Tbar).prod (U.mkQ x) = U.mkQ ((l.map T).prod x) := by
          intro l
          induction l with
          | nil => intro x; rfl
          | cons a tl ihl =>
              intro x
              simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ihl, hTbar_mkQ]
        apply LinearMap.ext
        intro x
        have hlist : List.ofFn (fun k : Fin (n + 1) => T (f k)) =
            T (f 0) :: (List.ofFn (fun k : Fin n => f k.succ)).map T := by
          rw [List.ofFn_succ, List.map_ofFn]
          rfl
        rw [hlist, List.prod_cons, Module.End.mul_apply, LinearMap.zero_apply]
        have hmemU : ((List.ofFn (fun k : Fin n => f k.succ)).map T).prod x ∈ U := by
          rw [← Submodule.Quotient.mk_eq_zero]
          change U.mkQ (((List.ofFn (fun k : Fin n => f k.succ)).map T).prod x) = 0
          rw [← hmkQ_list]
          have hbar_eq : (List.ofFn (fun k : Fin n => f k.succ)).map Tbar =
              List.ofFn (fun k : Fin n => Tbar (f k.succ)) := by
            rw [List.map_ofFn]
            rfl
          rw [hbar_eq, hprod_bar]
          rfl
        rw [Submodule.mem_iInf] at hmemU
        exact hmemU (f 0)

theorem commuting_nilpotent_product_zero_proved
    {K : Type*} [Field K] {r s : ℕ}
    (N : Fin s → Matrix (Fin r) (Fin r) K)
    (hcomm : ∀ i j, N i * N j = N j * N i)
    (hnil : ∀ i, IsNilpotent (N i)) :
    ∀ f : Fin r → Fin s,
      (List.ofFn (fun k : Fin r => N (f k))).prod = 0 := by
  intro f
  let e : Matrix (Fin r) (Fin r) K ≃ₐ[K] Module.End K (Fin r → K) := Matrix.toLinAlgEquiv'
  let T : Fin s → Module.End K (Fin r → K) := fun i => e (N i)
  have hcommT : ∀ i j, T i * T j = T j * T i := by
    intro i j
    simp only [T, ← map_mul, hcomm i j]
  have hnilT : ∀ i, IsNilpotent (T i) := by
    intro i
    obtain ⟨k, hk⟩ := hnil i
    exact ⟨k, by simp [T, ← map_pow, hk]⟩
  have hdim : Module.finrank K (Fin r → K) ≤ r := by
    simp
  have hTzero := end_comm_nilpotent_prod_zero r hdim T hcommT hnilT f
  have hmap : e ((List.ofFn (fun k : Fin r => N (f k))).prod) =
      (List.ofFn (fun k : Fin r => T (f k))).prod := by
    rw [map_list_prod, List.map_ofFn]
    rfl
  apply e.injective
  rw [hmap, hTzero, map_zero]

/-! ### 2. Proposition 5.1: Euler--Sylvester PDE, Sylvester Nilpotency, Neumann Inverse, & Jet Recursions -/

private lemma matDeriv_mul {R : Type*} [CommRing R] {r : ℕ}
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

private lemma sylvesterOp_pow_zero
    {R : Type*} [CommRing R] {r : ℕ} (_hr : 1 ≤ r)
    (A N : Matrix (Fin r) (Fin r) R) (hA : A ^ r = 0) (hN : N ^ r = 0) :
    (sylvesterOp A N) ^ (2 * r - 1) = 0 := by
  let Rop : Module.End R (Matrix (Fin r) (Fin r) R) :=
    { toFun := fun X => X * N
      map_add' := fun X Y => add_mul X Y N
      map_smul' := fun c X => smul_mul_assoc c X N }
  let Lop : Module.End R (Matrix (Fin r) (Fin r) R) :=
    { toFun := fun X => -(A * X)
      map_add' := fun X Y => by simp [mul_add]; abel
      map_smul' := fun c X => by simp }
  have hsylv : sylvesterOp A N = Rop + Lop := by
    apply LinearMap.ext
    intro X
    simp [sylvesterOp, Rop, Lop, sub_eq_add_neg]
  have hcomm : Commute Rop Lop := by
    apply LinearMap.ext
    intro X
    change (-(A * X)) * N = -(A * (X * N))
    simp [Matrix.mul_assoc]
  have hRpow : ∀ k X, (Rop ^ k) X = X * N ^ k := by
    intro k
    induction k with
    | zero => intro X; simp
    | succ k ih =>
        intro X
        rw [pow_succ', Module.End.mul_apply, ih]
        change (X * N ^ k) * N = X * N ^ (k + 1)
        rw [pow_succ, Matrix.mul_assoc]
  have hLpow : ∀ k X, (Lop ^ k) X = (-1 : R) ^ k • (A ^ k * X) := by
    intro k
    induction k with
    | zero => intro X; simp
    | succ k ih =>
        intro X
        rw [pow_succ', Module.End.mul_apply, ih]
        change -(A * ((-1 : R) ^ k • (A ^ k * X))) = (-1 : R) ^ (k + 1) • (A ^ (k + 1) * X)
        rw [mul_smul_comm, ← Matrix.mul_assoc, ← pow_succ', ← neg_smul, pow_succ (-1 : R) k,
          mul_neg_one]
  have hRzero : ∀ k, r ≤ k → Rop ^ k = 0 := by
    intro k hk
    apply LinearMap.ext
    intro X
    rw [hRpow]
    have hNk : N ^ k = 0 := by
      rw [show k = r + (k - r) by omega, pow_add, hN, zero_mul]
    simp [hNk]
  have hLzero : ∀ k, r ≤ k → Lop ^ k = 0 := by
    intro k hk
    apply LinearMap.ext
    intro X
    rw [hLpow]
    have hAk : A ^ k = 0 := by
      rw [show k = r + (k - r) by omega, pow_add, hA, zero_mul]
    simp [hAk]
  rw [hsylv, hcomm.add_pow]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.mem_range] at hp
  by_cases hpr : r ≤ p
  · rw [hRzero p hpr, zero_mul, zero_mul]
  · have hq : r ≤ 2 * r - 1 - p := by omega
    rw [hLzero (2 * r - 1 - p) hq, mul_zero, zero_mul]

private lemma neumannInv_left_right
    {R : Type*} [CommRing R] [Algebra ℚ R] {r : ℕ} (hr : 1 ≤ r)
    (A N : Matrix (Fin r) (Fin r) R) (hA : A ^ r = 0) (hN : N ^ r = 0)
    (q : ℕ) (hq : 1 ≤ q) (Y : Matrix (Fin r) (Fin r) R) :
    (q : R) • neumannInv A N q Y + sylvesterOp A N (neumannInv A N q Y) = Y ∧
    neumannInv A N q ((q : R) • Y + sylvesterOp A N Y) = Y := by
  let L := sylvesterOp A N
  let m := 2 * r - 1
  have hLm : L ^ m = 0 := sylvesterOp_pow_zero hr A N hA hN
  let qi : R := algebraMap ℚ R ((q : ℚ)⁻¹)
  have hq_mul : (q : R) * qi = 1 := by
    have hq0 : (q : ℚ) ≠ 0 := by positivity
    have h1 : ((q : ℚ) * (q : ℚ)⁻¹) = 1 := mul_inv_cancel₀ hq0
    have h2 := congrArg (algebraMap ℚ R) h1
    simpa [qi, map_mul, map_natCast, map_one] using h2
  have htelescope : ∀ Z : Matrix (Fin r) (Fin r) R,
      (∑ t ∈ Finset.range m, ((-1 : R) ^ t * qi ^ t) • ((L ^ t) Z)) +
      (∑ t ∈ Finset.range m, ((-1 : R) ^ t * qi ^ (t + 1)) • ((L ^ (t + 1)) Z)) = Z := by
    intro Z
    let f : ℕ → Matrix (Fin r) (Fin r) R := fun t => ((-1 : R) ^ t * qi ^ t) • ((L ^ t) Z)
    have hsub : ∀ t, ((-1 : R) ^ t * qi ^ (t + 1)) • ((L ^ (t + 1)) Z) = -f (t + 1) := by
      intro t
      simp only [f, pow_succ, mul_neg_one, neg_mul, neg_smul, neg_neg]
    have hsum : (∑ t ∈ Finset.range m, f t) + (∑ t ∈ Finset.range m, -f (t + 1)) = f 0 - f m := by
      rw [← Finset.sum_add_distrib]
      have : ∀ t, f t + -f (t + 1) = f t - f (t + 1) := fun t => (sub_eq_add_neg _ _).symm
      simp_rw [this]
      exact Finset.sum_range_sub' f m
    simp_rw [hsub]
    rw [hsum]
    have hf0 : f 0 = Z := by simp [f]
    have hfm : f m = 0 := by simp [f, hLm]
    rw [hf0, hfm, sub_zero]
  constructor
  · have h1 : (q : R) • neumannInv A N q Y =
        ∑ t ∈ Finset.range m, ((-1 : R) ^ t * qi ^ t) • ((L ^ t) Y) := by
      simp only [neumannInv, L, qi, m, Finset.smul_sum, smul_smul]
      apply Finset.sum_congr rfl
      intro t _
      congr 1
      calc (q : R) * ((-1 : R) ^ t * qi ^ (t + 1))
          = (-1 : R) ^ t * (((q : R) * qi) * qi ^ t) := by rw [pow_succ']; ring
        _ = (-1 : R) ^ t * qi ^ t := by rw [hq_mul, one_mul]
    have h2 : L (neumannInv A N q Y) =
        ∑ t ∈ Finset.range m, ((-1 : R) ^ t * qi ^ (t + 1)) • ((L ^ (t + 1)) Y) := by
      simp only [neumannInv, L, qi, m, map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro t _
      congr 1
      rw [pow_succ', Module.End.mul_apply]
    rw [h1, h2]
    exact htelescope Y
  · have h1 : neumannInv A N q ((q : R) • Y + L Y) =
        (∑ t ∈ Finset.range m, ((-1 : R) ^ t * qi ^ t) • ((L ^ t) Y)) +
        (∑ t ∈ Finset.range m, ((-1 : R) ^ t * qi ^ (t + 1)) • ((L ^ (t + 1)) Y)) := by
      simp only [neumannInv, L, qi, m, map_add, map_smul, smul_add, Finset.sum_add_distrib,
        smul_smul]
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      congr 1
      calc ((-1 : R) ^ t * qi ^ (t + 1)) * (q : R)
          = (-1 : R) ^ t * (((q : R) * qi) * qi ^ t) := by rw [pow_succ']; ring
        _ = (-1 : R) ^ t * qi ^ t := by rw [hq_mul, one_mul]
    rw [h1]
    exact htelescope Y

theorem prop_5_1_euler_sylvester_recursion_proved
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
        ∀ q, D q = matrixInvJet C D₀ q)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A N hA hN
    refine ⟨sylvesterOp_pow_zero hr A N hA hN, ?_, ?_⟩
    · intro C D _ hDC
      have hconj : ∀ k : ℕ, 1 ≤ k → (C * N * D) ^ k = C * N ^ k * D := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
            cases k with
            | zero => simp
            | succ k =>
                rw [pow_succ, ih (by omega)]
                calc C * N ^ (k + 1) * D * (C * N * D)
                    = C * N ^ (k + 1) * (D * C) * N * D := by simp only [Matrix.mul_assoc]
                  _ = C * N ^ (k + 1) * N * D := by rw [hDC, mul_one]
                  _ = C * (N ^ (k + 1) * N) * D := by simp only [Matrix.mul_assoc]
                  _ = C * N ^ (k + 2) * D := by rw [← pow_succ]
      rw [hconj r hr, hN, mul_zero, zero_mul]
    · intro q hq Y
      exact neumannInv_left_right hr A N hA hN q hq Y
  · intro D z A Creg E EInv N hE1 _ hEN hzE
    have hLHS : z • matDeriv D (Creg * E) = (z • matDeriv D Creg + Creg * N) * E := by
      rw [matDeriv_mul, smul_add, ← Matrix.smul_mul, ← Matrix.mul_smul, hzE, hEN, add_mul,
        Matrix.mul_assoc]
    rw [hLHS, ← Matrix.mul_assoc A Creg E]
    constructor
    · intro h
      have h2 := congrArg (fun M => M * EInv) h
      simpa only [Matrix.mul_assoc, hE1, mul_one] using h2
    · intro h
      rw [h]
  · intro A N F₀ hA0 hN
    constructor
    · intro q hq
      cases q with
      | zero => omega
      | succ k =>
          change ((k + 1 : ℕ) : R) • eulerSylvesterJet A N F₀ (k + 1) +
              sylvesterOp (A 0) N (eulerSylvesterJet A N F₀ (k + 1)) =
            ∑ j ∈ Finset.range (k + 1), A (j + 1) * eulerSylvesterJet A N F₀ (k - j)
          rw [eulerSylvesterJet]
          exact (neumannInv_left_right hr (A 0) N hA0 hN (k + 1) (by omega) _).1
    · intro F hF0 hFrec q
      induction q using Nat.strong_induction_on with
      | h q ih =>
          cases q with
          | zero =>
              rw [eulerSylvesterJet]
              exact hF0
          | succ k =>
              have hstep := hFrec (k + 1) (by omega)
              have hinv := (neumannInv_left_right hr (A 0) N hA0 hN (k + 1) (by omega) (F (k + 1))).2
              rw [← hinv, hstep, eulerSylvesterJet]
              congr 1
              apply Finset.sum_congr rfl
              intro j hj
              rw [Finset.mem_range] at hj
              have hsub : k + 1 - 1 - j = k - j := by omega
              rw [hsub, ih (k - j) (by omega)]
  · intro C D₀ hCD hDC
    constructor
    · intro q
      cases q with
      | zero =>
          simp [matrixInvJet, hCD]
      | succ k =>
          rw [ite_eq_right (Nat.succ_ne_zero k), Finset.sum_range_succ']
          simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
          rw [matrixInvJet, Matrix.mul_neg, ← Matrix.mul_assoc, hCD, one_mul, add_neg_cancel]
    · intro D hD q
      induction q using Nat.strong_induction_on with
      | h q ih =>
          cases q with
          | zero =>
              have h0 : C 0 * D 0 = 1 := by simpa using hD 0
              calc D 0 = (D₀ * C 0) * D 0 := by rw [hDC, one_mul]
                _ = D₀ * (C 0 * D 0) := by rw [Matrix.mul_assoc]
                _ = D₀ := by rw [h0, mul_one]
                _ = matrixInvJet C D₀ 0 := by rw [matrixInvJet]
          | succ k =>
              have hk := hD (k + 1)
              rw [ite_eq_right (Nat.succ_ne_zero k), Finset.sum_range_succ'] at hk
              simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub] at hk
              have hC0D : C 0 * D (k + 1) =
                  -(∑ j ∈ Finset.range (k + 1), C (j + 1) * D (k - j)) :=
                eq_neg_of_add_eq_zero_right hk
              calc D (k + 1) = (D₀ * C 0) * D (k + 1) := by rw [hDC, one_mul]
                _ = D₀ * (C 0 * D (k + 1)) := by rw [Matrix.mul_assoc]
                _ = -(D₀ * ∑ j ∈ Finset.range (k + 1), C (j + 1) * D (k - j)) := by
                    rw [hC0D, Matrix.mul_neg]
                _ = matrixInvJet C D₀ (k + 1) := by
                    rw [matrixInvJet]
                    congr 2
                    apply Finset.sum_congr rfl
                    intro j hj
                    rw [Finset.mem_range] at hj
                    rw [ih (k - j) (by omega)]

/-! ### 3. Theorem 5.3 Core: Picard Iterated-Integral Tail Bound (`picard_tail_bound_proved`) -/

private lemma factorial_ge_mul_pow (m k : ℕ) :
    ((m + 1).factorial : ℝ) * ((m : ℝ) + 2) ^ k ≤ ((m + 1 + k).factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hsucc : (m + 1 + (k + 1)).factorial = (m + 1 + k + 1) * (m + 1 + k).factorial := by
        rw [← Nat.add_assoc, Nat.factorial_succ]
      rw [hsucc, Nat.cast_mul, pow_succ, ← mul_assoc]
      have hle : (m : ℝ) + 2 ≤ ((m + 1 + k + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      calc ((m + 1).factorial : ℝ) * ((m : ℝ) + 2) ^ k * ((m : ℝ) + 2)
          ≤ ((m + 1 + k).factorial : ℝ) * ((m : ℝ) + 2) :=
              mul_le_mul_of_nonneg_right ih (by positivity)
        _ ≤ ((m + 1 + k).factorial : ℝ) * ((m + 1 + k + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hle (by positivity)
        _ = ((m + 1 + k + 1 : ℕ) : ℝ) * ((m + 1 + k).factorial : ℝ) := mul_comm _ _

theorem picard_tail_bound_proved
    (b : ℝ) (hb : 0 ≤ b) (m : ℕ) (hm : 2 * b ≤ (m : ℝ) + 2) :
    Summable (fun k : ℕ => b ^ (m + 1 + k) / ((m + 1 + k).factorial : ℝ)) ∧
    (∑' k : ℕ, b ^ (m + 1 + k) / ((m + 1 + k).factorial : ℝ)) ≤
      2 * b ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  let c : ℝ := b ^ (m + 1) / ((m + 1).factorial : ℝ)
  have hle : ∀ k : ℕ,
      b ^ (m + 1 + k) / ((m + 1 + k).factorial : ℝ) ≤ c * ((1 : ℝ) / 2) ^ k := by
    intro k
    have hfac := factorial_ge_mul_pow m k
    have hdenom_pos : 0 < ((m + 1).factorial : ℝ) * ((m : ℝ) + 2) ^ k := by positivity
    have hdiv : b ^ (m + 1 + k) / ((m + 1 + k).factorial : ℝ) ≤
        b ^ (m + 1 + k) / (((m + 1).factorial : ℝ) * ((m : ℝ) + 2) ^ k) :=
      div_le_div_of_nonneg_left (by positivity) hdenom_pos hfac
    have hratio : b / ((m : ℝ) + 2) ≤ (1 : ℝ) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hpow : (b / ((m : ℝ) + 2)) ^ k ≤ ((1 : ℝ) / 2) ^ k :=
      pow_le_pow_left₀ (by positivity) hratio k
    calc b ^ (m + 1 + k) / ((m + 1 + k).factorial : ℝ)
        ≤ b ^ (m + 1 + k) / (((m + 1).factorial : ℝ) * ((m : ℝ) + 2) ^ k) := hdiv
      _ = c * (b / ((m : ℝ) + 2)) ^ k := by
          simp only [c, pow_add, div_pow]
          ring
      _ ≤ c * ((1 : ℝ) / 2) ^ k := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hgeom : Summable (fun k : ℕ => c * ((1 : ℝ) / 2) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left c
  have hsumm : Summable (fun k : ℕ => b ^ (m + 1 + k) / ((m + 1 + k).factorial : ℝ)) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hle hgeom
  refine ⟨hsumm, ?_⟩
  calc ∑' k : ℕ, b ^ (m + 1 + k) / ((m + 1 + k).factorial : ℝ)
      ≤ ∑' k : ℕ, c * ((1 : ℝ) / 2) ^ k := hsumm.tsum_le_tsum hle hgeom
    _ = c * ∑' k : ℕ, ((1 : ℝ) / 2) ^ k := tsum_mul_left
    _ = c * ((1 - (1 : ℝ) / 2)⁻¹) := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 2 * b ^ (m + 1) / ((m + 1).factorial : ℝ) := by simp only [c]; ring

/-! ### 4. Theorem 5.3 Core: Stereographic Half-Circles & Cauchy Margin (`cauchy_margin_and_stereographic_torus_proved`) -/

private lemma stereographicRight_eq_polar (ρ t : ℝ) :
    stereographicRight ρ t =
      (ρ : ℂ) * (Complex.cos ↑(2 * Real.arctan t) + Complex.sin ↑(2 * Real.arctan t) * Complex.I) := by
  have hcos : Real.cos (2 * Real.arctan t) = (1 - t ^ 2) / (1 + t ^ 2) := by
    rw [Real.cos_two_mul, Real.cos_arctan]
    have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
    rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
    field_simp [hpos.ne']
    ring
  have hsin : Real.sin (2 * Real.arctan t) = (2 * t) / (1 + t ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have hsq : Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) = 1 + t ^ 2 :=
      Real.mul_self_sqrt hpos.le
    calc 2 * (t / Real.sqrt (1 + t ^ 2)) * (1 / Real.sqrt (1 + t ^ 2))
        = (2 * t) / (Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2)) := by ring
      _ = (2 * t) / (1 + t ^ 2) := by rw [hsq]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  apply Complex.ext
  · simp only [stereographicRight, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · simp only [stereographicRight, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

theorem cauchy_margin_and_stereographic_torus_proved :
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
        δ ≤ ‖ζ - (⟨u, v⟩ : ℂ)‖) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ρ hρ t ht
    have hnorm : ‖stereographicRight ρ t‖ = ρ := by
      have hsq : ‖stereographicRight ρ t‖ ^ 2 = ρ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [stereographicRight]
        have hd : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
        field_simp [hd]
        ring
      have hnn : 0 ≤ ‖stereographicRight ρ t‖ := norm_nonneg _
      nlinarith
    have hre : 0 ≤ (stereographicRight ρ t).re := by
      simp only [stereographicRight]
      have hnum : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      exact div_nonneg (mul_nonneg hρ.le hnum) (by positivity)
    have harg : Complex.arg (stereographicRight ρ t) = 2 * Real.arctan t := by
      rw [stereographicRight_eq_polar, Complex.arg_real_mul _ hρ]
      have hlo : -Real.pi < 2 * Real.arctan t := by
        have := Real.arctan_mono ht.1
        rw [Real.arctan_neg, Real.arctan_one] at this
        linarith [Real.pi_pos]
      have hhi : 2 * Real.arctan t ≤ Real.pi := by
        have := Real.arctan_mono ht.2
        rw [Real.arctan_one] at this
        linarith [Real.pi_pos]
      exact Complex.arg_cos_add_sin_mul_I ⟨hlo, hhi⟩
    refine ⟨hnorm, hre, harg, ?_, ?_⟩
    · simp only [stereographicLeft, norm_neg, hnorm]
    · simp only [stereographicLeft, Complex.neg_re]
      linarith
  · intro ρ hρ
    have hright : ∀ ζ : ℂ, ‖ζ‖ = ρ → 0 ≤ ζ.re →
        ∃ t ∈ Set.Icc (-1 : ℝ) 1, stereographicRight ρ t = ζ := by
      intro ζ hζ hre
      have hsq : ζ.re ^ 2 + ζ.im ^ 2 = ρ ^ 2 := by
        have := congrArg (fun x => x ^ 2) hζ
        rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
      have hden_pos : 0 < ρ + ζ.re := by linarith
      refine ⟨ζ.im / (ρ + ζ.re), ?_, ?_⟩
      · have him_le : |ζ.im| ≤ ρ := by
          have : ζ.im ^ 2 ≤ ρ ^ 2 := by nlinarith
          have := sq_le_sq.mp this
          rwa [abs_of_pos hρ] at this
        have habs : |ζ.im| ≤ ρ + ζ.re := by linarith
        rw [Set.mem_Icc]
        constructor
        · rw [le_div_iff₀ hden_pos]
          linarith [(abs_le.mp habs).1]
        · rw [div_le_iff₀ hden_pos]
          linarith [(abs_le.mp habs).2]
      · have him2 : ζ.im ^ 2 = ρ ^ 2 - ζ.re ^ 2 := by linarith
        have hden_ne : (ρ + ζ.re) ≠ 0 := hden_pos.ne'
        have h1t : 1 + (ζ.im / (ρ + ζ.re)) ^ 2 = 2 * ρ / (ρ + ζ.re) := by
          field_simp [hden_ne]
          rw [him2]
          ring
        have h1t_ne : 1 + (ζ.im / (ρ + ζ.re)) ^ 2 ≠ 0 := by positivity
        apply Complex.ext
        · simp only [stereographicRight]
          rw [h1t]
          field_simp [hden_ne, hρ.ne']
          rw [him2]
          ring
        · simp only [stereographicRight]
          rw [h1t]
          field_simp [hden_ne, hρ.ne']
    refine ⟨hright, ?_⟩
    intro ζ hζ hre
    obtain ⟨t, ht, hst⟩ := hright (-ζ) (by simpa using hζ) (by simp; linarith)
    refine ⟨t, ht, ?_⟩
    simp only [stereographicLeft, hst, neg_neg]
  · intro ρ _
    refine ⟨?_, ?_, ?_⟩
    · apply Complex.ext
      · simp [stereographicRight]
      · simp [stereographicRight]; ring
    · apply Complex.ext <;> simp [stereographicRight]
    · apply Complex.ext
      · simp [stereographicRight]
      · simp [stereographicRight]; ring
  · intro r ρ δ _ hδ hδρ hr2 u v ζ hu hv hζ
    have hz_sq : ‖(⟨u, v⟩ : ℂ)‖ ^ 2 ≤ 2 * r ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hu2 : u ^ 2 ≤ r ^ 2 := by
        rw [← sq_abs u]
        nlinarith [abs_nonneg u, hu]
      have hv2 : v ^ 2 ≤ r ^ 2 := by
        rw [← sq_abs v]
        nlinarith [abs_nonneg v, hv]
      nlinarith
    have hz_lt : ‖(⟨u, v⟩ : ℂ)‖ < ρ - δ := by
      have h1 : ‖(⟨u, v⟩ : ℂ)‖ ^ 2 < (ρ - δ) ^ 2 := lt_of_le_of_lt hz_sq hr2
      have h2 : 0 ≤ ‖(⟨u, v⟩ : ℂ)‖ := norm_nonneg _
      have h3 : 0 < ρ - δ := by linarith
      nlinarith
    have htri := norm_sub_norm_le ζ (⟨u, v⟩ : ℂ)
    rw [hζ] at htri
    linarith

/-! ### 5. Theorem 5.3 Core & REPred Approximation Oracle -/

theorem subdivision_enclosure_width_proved
    {X : Type*} [PseudoMetricSpace X] :
    (∀ (f : X → ℝ) (L h : ℝ) (c : X) (Q : Set X) (yHat : ℝ),
      0 ≤ L → 0 ≤ h →
      (∀ x ∈ Q, dist x c ≤ h) →
      (∀ x ∈ Q, |f x - f c| ≤ L * dist x c) →
      |yHat - f c| ≤ L * h →
      (∀ x ∈ Q, yHat - 2 * L * h ≤ f x ∧ f x ≤ yHat + 2 * L * h) ∧
      (yHat + 2 * L * h) - (yHat - 2 * L * h) = 4 * L * h) ∧
    (∀ (L ε : ℝ), 1 ≤ L → 0 < ε → ∃ n : ℕ, 4 * L * ((2 : ℝ) ^ n)⁻¹ ≤ ε) := by
  constructor
  · intro f L h c Q yHat hL _ hdiam hLip hcen
    refine ⟨?_, by ring⟩
    intro x hx
    have h1 : |f x - f c| ≤ L * h := le_trans (hLip x hx) (mul_le_mul_of_nonneg_left (hdiam x hx) hL)
    have h2 : |f x - yHat| ≤ 2 * L * h := by
      have htri : |f x - yHat| ≤ |f x - f c| + |f c - yHat| := by
        simpa [sub_add_sub_cancel] using abs_add_le (f x - f c) (f c - yHat)
      rw [abs_sub_comm (f c) yHat] at htri
      linarith
    have habs := abs_le.mp h2
    constructor <;> linarith
  · intro L ε hL hε
    have hpos : 0 < ε / (4 * L) := by positivity
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (show (1 : ℝ) / 2 < 1 by norm_num)
    refine ⟨n, ?_⟩
    have hpow : ((2 : ℝ) ^ n)⁻¹ = ((1 : ℝ) / 2) ^ n := by rw [one_div, inv_pow]
    rw [hpow]
    have h4L : 0 < 4 * L := by positivity
    have := (lt_div_iff₀ h4L).mp hn
    linarith

private lemma encode_int_ofNat' (k : ℕ) : Encodable.encode (Int.ofNat k) = 2 * k := rfl
private lemma encode_int_negSucc' (k : ℕ) : Encodable.encode (Int.negSucc k) = 2 * k + 1 := rfl

private lemma primrec_int_natAbs' : Primrec (Int.natAbs : ℤ → ℕ) := by
  have h : Primrec (fun z : ℤ => (Encodable.encode z + 1) / 2) :=
    Primrec.nat_div.comp (Primrec.succ.comp Primrec.encode) (Primrec.const 2)
  refine h.of_eq fun z => ?_
  cases z with
  | ofNat k =>
      rw [encode_int_ofNat']
      change (2 * k + 1) / 2 = k
      omega
  | negSucc k =>
      rw [encode_int_negSucc']
      change (2 * k + 1 + 1) / 2 = k + 1
      omega

private def intIsNeg (z : ℤ) : Bool :=
  decide (Encodable.encode z % 2 = 1)

private lemma intIsNeg_iff (z : ℤ) : intIsNeg z = true ↔ z < 0 := by
  cases z with
  | ofNat k =>
      change decide (Encodable.encode (Int.ofNat k) % 2 = 1) = true ↔ (k : ℤ) < 0
      rw [encode_int_ofNat']
      simp
  | negSucc k =>
      change decide (Encodable.encode (Int.negSucc k) % 2 = 1) = true ↔ Int.negSucc k < 0
      rw [encode_int_negSucc']
      simp [Int.negSucc_lt_zero]

private lemma primrec_intIsNeg : Primrec intIsNeg := by
  have h : PrimrecPred (fun z : ℤ => Encodable.encode z % 2 = 1) :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 1)
  exact h.choose_spec.of_eq fun z => by
    simp only [intIsNeg, decide_eq_decide]

private def ratCodeLt (r₁ r₂ : ℤ × ℕ) : Bool :=
  match intIsNeg r₁.1, intIsNeg r₂.1 with
  | true, false => true
  | false, true => false
  | false, false => decide (r₁.1.natAbs * (r₂.2 + 1) < r₂.1.natAbs * (r₁.2 + 1))
  | true, true => decide (r₂.1.natAbs * (r₁.2 + 1) < r₁.1.natAbs * (r₂.2 + 1))

private lemma ratCodeLt_iff (r₁ r₂ : ℤ × ℕ) :
    ratCodeLt r₁ r₂ = true ↔ ratCodeVal r₁ < ratCodeVal r₂ := by
  rcases r₁ with ⟨p₁, d₁⟩
  rcases r₂ with ⟨p₂, d₂⟩
  have hd1 : (0 : ℝ) < (d₁ : ℝ) + 1 := by positivity
  have hd2 : (0 : ℝ) < (d₂ : ℝ) + 1 := by positivity
  simp only [ratCodeVal]
  rw [div_lt_div_iff₀ hd1 hd2]
  have hcast : (p₁ : ℝ) * ((d₂ : ℝ) + 1) < (p₂ : ℝ) * ((d₁ : ℝ) + 1) ↔
      p₁ * ((d₂ : ℤ) + 1) < p₂ * ((d₁ : ℤ) + 1) := by
    exact_mod_cast Iff.rfl
  rw [hcast]
  cases hp1 : intIsNeg p₁ <;> cases hp2 : intIsNeg p₂
  · have h1 : 0 ≤ p₁ := not_lt.mp (by rw [← intIsNeg_iff, hp1]; decide)
    have h2 : 0 ≤ p₂ := not_lt.mp (by rw [← intIsNeg_iff, hp2]; decide)
    simp only [ratCodeLt, hp1, hp2, decide_eq_true_eq]
    zify
    rw [abs_of_nonneg h1, abs_of_nonneg h2]
  · have h1 : 0 ≤ p₁ := not_lt.mp (by rw [← intIsNeg_iff, hp1]; decide)
    have h2 : p₂ < 0 := (intIsNeg_iff p₂).mp hp2
    simp only [ratCodeLt, hp1, hp2, Bool.false_eq_true, false_iff, not_lt]
    have ha : (0 : ℤ) ≤ p₁ * ((d₂ : ℤ) + 1) := by positivity
    have hb : p₂ * ((d₁ : ℤ) + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h2.le (by positivity)
    linarith
  · have h1 : p₁ < 0 := (intIsNeg_iff p₁).mp hp1
    have h2 : 0 ≤ p₂ := not_lt.mp (by rw [← intIsNeg_iff, hp2]; decide)
    simp only [ratCodeLt, hp1, hp2, true_iff]
    have ha : p₁ * ((d₂ : ℤ) + 1) < 0 := mul_neg_of_neg_of_pos h1 (by positivity)
    have hb : (0 : ℤ) ≤ p₂ * ((d₁ : ℤ) + 1) := by positivity
    linarith
  · have h1 : p₁ < 0 := (intIsNeg_iff p₁).mp hp1
    have h2 : p₂ < 0 := (intIsNeg_iff p₂).mp hp2
    simp only [ratCodeLt, hp1, hp2, decide_eq_true_eq]
    zify
    rw [abs_of_neg h1, abs_of_neg h2]
    constructor <;> intro h <;> linarith

private lemma primrec_ratCodeLt : Primrec₂ ratCodeLt := by
  have hs1 : Primrec (fun p : (ℤ × ℕ) × (ℤ × ℕ) => intIsNeg p.1.1) :=
    primrec_intIsNeg.comp (Primrec.fst.comp Primrec.fst)
  have hs2 : Primrec (fun p : (ℤ × ℕ) × (ℤ × ℕ) => intIsNeg p.2.1) :=
    primrec_intIsNeg.comp (Primrec.fst.comp Primrec.snd)
  have hL : Primrec (fun p : (ℤ × ℕ) × (ℤ × ℕ) => p.1.1.natAbs * (p.2.2 + 1)) :=
    Primrec.nat_mul.comp
      (primrec_int_natAbs'.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))
  have hR : Primrec (fun p : (ℤ × ℕ) × (ℤ × ℕ) => p.2.1.natAbs * (p.1.2 + 1)) :=
    Primrec.nat_mul.comp
      (primrec_int_natAbs'.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
  have hlt1 : Primrec (fun p : (ℤ × ℕ) × (ℤ × ℕ) => decide (p.1.1.natAbs * (p.2.2 + 1) < p.2.1.natAbs * (p.1.2 + 1))) := by
    have h := Primrec.nat_lt.comp hL hR
    convert h.choose_spec
  have hlt2 : Primrec (fun p : (ℤ × ℕ) × (ℤ × ℕ) => decide (p.2.1.natAbs * (p.1.2 + 1) < p.1.1.natAbs * (p.2.2 + 1))) := by
    have h := Primrec.nat_lt.comp hR hL
    convert h.choose_spec
  have hcomb : Primrec (fun p : (ℤ × ℕ) × (ℤ × ℕ) =>
      cond (intIsNeg p.1.1)
        (cond (intIsNeg p.2.1)
          (decide (p.2.1.natAbs * (p.1.2 + 1) < p.1.1.natAbs * (p.2.2 + 1)))
          true)
        (cond (intIsNeg p.2.1)
          false
          (decide (p.1.1.natAbs * (p.2.2 + 1) < p.2.1.natAbs * (p.1.2 + 1))))) :=
    Primrec.cond hs1
      (Primrec.cond hs2 hlt2 (Primrec.const true))
      (Primrec.cond hs2 (Primrec.const false) hlt1)
  refine hcomb.of_eq fun p => ?_
  cases h1 : intIsNeg p.1.1 <;> cases h2 : intIsNeg p.2.1 <;> simp [ratCodeLt, h1, h2]

private lemma rePred_exists_computable {α : Type*} [Primcodable α]
    {p : α × ℕ → Bool} (hp : Computable p) :
    REPred (fun a => ∃ k : ℕ, p (a, k) = true) := by
  have hpart : Partrec (fun a : α => Nat.rfind (fun k => Part.some (p (a, k)))) :=
    Partrec.rfind hp.partrec
  refine hpart.dom_re.of_eq fun a => ?_
  have hdom := Nat.rfind_dom (p := (fun k => Part.some (p (a, k)) : ℕ →. Bool))
  rw [hdom]
  constructor
  · rintro ⟨k, hk, -⟩
    exact ⟨k, by simpa using hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa using hk, fun _ => trivial⟩

theorem thm_5_3_approx_oracle_re_proved {Query : Type} [Primcodable Query]
    (inp : CauchyOracleInputs Query) :
    REPred (fun q =>
      ∀ x : inp.Point q, ratCodeVal (inp.lo q) < inp.val q x ∧ inp.val q x < ratCodeVal (inp.hi q)) := by
  let okPiece : (Query × ℕ) × ℕ → Bool := fun ⟨⟨q, k⟩, a⟩ =>
    ratCodeLt (inp.lo q) (inp.enclosureLo (q, k, a)) &&
    ratCodeLt (inp.enclosureHi (q, k, a)) (inp.hi q)
  have hokPiece : Computable okPiece := by
    have hq : Computable (fun p : (Query × ℕ) × ℕ => p.1.1) :=
      Computable.fst.comp Computable.fst
    have hk : Computable (fun p : (Query × ℕ) × ℕ => p.1.2) :=
      Computable.snd.comp Computable.fst
    have ha : Computable (fun p : (Query × ℕ) × ℕ => p.2) := Computable.snd
    have htriple : Computable (fun p : (Query × ℕ) × ℕ => (p.1.1, p.1.2, p.2)) :=
      hq.pair (hk.pair ha)
    have h1 : Computable (fun p : (Query × ℕ) × ℕ =>
        ratCodeLt (inp.lo p.1.1) (inp.enclosureLo (p.1.1, p.1.2, p.2))) :=
      primrec_ratCodeLt.to_comp.comp (inp.lo_comp.comp hq) (inp.enclosureLo_comp.comp htriple)
    have h2 : Computable (fun p : (Query × ℕ) × ℕ =>
        ratCodeLt (inp.enclosureHi (p.1.1, p.1.2, p.2)) (inp.hi p.1.1)) :=
      primrec_ratCodeLt.to_comp.comp (inp.enclosureHi_comp.comp htriple) (inp.hi_comp.comp hq)
    exact (Primrec.dom_bool₂ (· && ·)).to_comp.comp h1 h2
  let stopPred : (Query × ℕ) → ℕ → Prop := fun p a =>
    a = inp.enclosureCount p ∨ okPiece (p, a) = false
  have hstop_comp : ComputablePred (fun x : (Query × ℕ) × ℕ => stopPred x.1 x.2) := by
    have heq_b : Computable (fun x : (Query × ℕ) × ℕ => decide (x.2 = inp.enclosureCount x.1)) := by
      have hprim : Primrec (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
        convert (Primrec.eq : PrimrecRel ((· = ·) : ℕ → ℕ → Prop)).choose_spec
      exact hprim.to_comp.comp (Computable.snd.pair (inp.enclosureCount_comp.comp Computable.fst))
    have hbad_b : Computable (fun x : (Query × ℕ) × ℕ => !okPiece x) :=
      (Primrec.dom_bool (!·)).to_comp.comp hokPiece
    rw [ComputablePred.computable_iff]
    refine ⟨fun x => decide (x.2 = inp.enclosureCount x.1) || !okPiece x,
      (Primrec.dom_bool₂ (· || ·)).to_comp.comp heq_b hbad_b, funext fun x => propext ?_⟩
    simp [stopPred]
  have hstop_ex : ∀ p : Query × ℕ, ∃ a : ℕ, stopPred p a :=
    fun p => ⟨inp.enclosureCount p, Or.inl rfl⟩
  classical
  have hfind : Computable (fun p : Query × ℕ => Nat.find (hstop_ex p)) :=
    Computable.find hstop_comp hstop_ex
  have hstageOK : Computable (fun p : Query × ℕ =>
      decide (Nat.find (hstop_ex p) = inp.enclosureCount p)) := by
    have hprim : Primrec (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
      convert (Primrec.eq : PrimrecRel ((· = ·) : ℕ → ℕ → Prop)).choose_spec
    exact hprim.to_comp.comp (hfind.pair inp.enclosureCount_comp)
  have hstage_iff : ∀ p : Query × ℕ,
      decide (Nat.find (hstop_ex p) = inp.enclosureCount p) = true ↔
        ∀ a < inp.enclosureCount p, okPiece (p, a) = true := by
    intro p
    rw [decide_eq_true_eq]
    constructor
    · intro hEq a ha
      have hmin := Nat.find_min (hstop_ex p) (hEq ▸ ha)
      simp only [stopPred, not_or] at hmin
      exact Bool.eq_true_of_not_eq_false hmin.2
    · intro hall
      apply le_antisymm
      · exact Nat.find_le (Or.inl rfl)
      · by_contra hlt
        push Not at hlt
        rcases Nat.find_spec (hstop_ex p) with heq | hfalse
        · omega
        · have htrue := hall (Nat.find (hstop_ex p)) hlt
          rw [htrue] at hfalse
          contradiction
  have hre := rePred_exists_computable hstageOK
  refine hre.of_eq fun q => ?_
  constructor
  · rintro ⟨k, hk⟩ x
    obtain ⟨a, ha, hlo_x, hx_hi⟩ := inp.enclosure_sound q k x
    have hpiece : okPiece ((q, k), a) = true := (hstage_iff (q, k)).mp hk a ha
    have hboth := Bool.and_eq_true_iff.mp hpiece
    have h1 := (ratCodeLt_iff _ _).mp hboth.1
    have h2 := (ratCodeLt_iff _ _).mp hboth.2
    exact ⟨lt_of_lt_of_le h1 hlo_x, lt_of_le_of_lt hx_hi h2⟩
  · intro hall
    obtain ⟨k, hk⟩ := inp.enclosure_complete q hall
    refine ⟨k, (hstage_iff (q, k)).mpr ?_⟩
    intro a ha
    obtain ⟨h1, h2⟩ := hk a ha
    exact Bool.and_eq_true_iff.mpr ⟨(ratCodeLt_iff _ _).mpr h1, (ratCodeLt_iff _ _).mpr h2⟩

end RealPeriodDecidability
end
