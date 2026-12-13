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

import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Order.WellQuasiOrder
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.MvPolynomial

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

section Bound
abbrev Index (n : ℕ) := Fin n → ℕ

private def tuples (k : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | m+1 => (tuples k m).flatMap fun l => (List.range (k+1)).map (fun i => i :: l)

private theorem in_tuples {k : ℕ} {l : List ℕ} :
    l ∈ tuples k n ↔ l.length = n ∧ ∀ a ∈ l, a ≤ k := by
  induction n generalizing l with
  | zero => simp [tuples]; grind
  | succ n ih =>
    cases l with
    | nil => simp [tuples]
    | cons a l =>
      simp [tuples, List.mem_flatMap, List.mem_map, ih]
      grind

private def box (n k : ℕ) : List (Index n) :=
  (tuples k n).map fun l i => l.getD i.val 0

private theorem in_box {k : ℕ} {v : Index n} :
    v ∈ box n k ↔ ∀ j, v j ≤ k := by
  constructor
  · intro h j
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
    obtain ⟨hlen,hb⟩ := in_tuples.mp hl
    have hj : j.val < l.length := hlen.symm ▸ j.isLt
    simpa [List.getD_eq_getElem?_getD, hj] using hb l[j.val] (List.getElem_mem hj)
  · intro h
    apply List.mem_map.mpr
    refine ⟨List.ofFn v, in_tuples.mpr ⟨List.length_ofFn, ?_⟩, ?_⟩
    · simpa [List.mem_ofFn] using h
    · funext i
      simp [List.getD_eq_getElem?_getD, i.isLt]

private def short (v w : Index n) : Bool :=
  (List.finRange n).all (fun j => decide (v j ≤ w j))

private def extend (b : ℕ) (ls : List (List (Index n))) : List (List (Index n)) :=
  ls.flatMap fun l => (box n b).flatMap fun v =>
    if l.all (fun u => !(short u v)) then [l ++ [v]] else []

private def paths (n B d : ℕ) : ℕ → List (List (Index n))
  | 0 => [[]]
  | i+1 => extend (B + i*d) (paths n B d i)

private theorem mem_extend {b : ℕ} {ls : List (List (Index n))} {u : List (Index n)} :
    u ∈ extend b ls ↔ ∃ l ∈ ls, ∃ v : Index n, (∀ j, v j ≤ b) ∧
      (∀ w ∈ l, ¬ w ≤ v) ∧ u = l ++ [v] := by
  have hs (a b : Index n) : short a b = true ↔ a ≤ b := by
    simp [short, List.all_eq_true, Pi.le_def]
  simp only [extend, List.mem_flatMap, in_box]
  refine exists_congr fun l => and_congr_right fun _ => exists_congr fun v =>
    and_congr_right fun _ => ?_
  split <;> simp_all [List.all_eq_true, ← Bool.not_eq_true]

private def Bad (B d k : ℕ) (v : ℕ → Index n) : Prop :=
  (∀ i < k, ∀ j, v i j ≤ B + i*d) ∧ (∀ i j, i < j → j < k → ¬ v i ≤ v j)

private theorem path_of_bad {B d k : ℕ} {v : ℕ → Index n} (h : Bad B d k v) :
    (List.range k).map v ∈ paths n B d k := by
  induction k with
  | zero => simp [paths]
  | succ k ih =>
    have h0 : Bad B d k v := ⟨fun i hi => h.1 i (by omega),
      fun i j hij hj => h.2 i j hij (by omega)⟩
    rw [paths, mem_extend]
    refine ⟨_, ih h0, v k, h.1 k (by omega), ?_, by simp [List.range_succ]⟩
    intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    exact h.2 i k (List.mem_range.mp hi) (by omega)

private theorem bad_of_path {B d k : ℕ} {l : List (Index n)} (h : l ∈ paths n B d k) :
    ∃ v : ℕ → Index n, l = (List.range k).map v ∧ Bad B d k v := by
  induction k generalizing l with
  | zero =>
    simp [paths] at h
    exact ⟨fun _ => 0, by simp [h], by simp [Bad]⟩
  | succ k ih =>
    obtain ⟨r,hr,w,hw,hno,rfl⟩ := mem_extend.mp h
    obtain ⟨v,rfl,hv⟩ := ih hr
    let u : ℕ → Index n := fun i => if i = k then w else v i
    have hu : ∀ i < k, u i = v i := fun i hi => ite_eq_right (by omega)
    have hk : u k = w := ite_eq_left rfl
    refine ⟨u, ?_, ?_, ?_⟩
    · rw [List.range_succ, List.map_append, List.map_singleton, hk]
      exact congrArg (· ++ [w]) (List.map_congr_left fun i hi => (hu i (List.mem_range.mp hi)).symm)
    · intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi
      · rwa [hk]
      rw [hu i hi]
      exact hv.1 i hi
    · intro i j hij hj
      rw [hu i (by omega)]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj
      · rw [hk]
        exact hno _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hij,rfl⟩)
      rw [hu j hj]
      exact hv.2 i j hij hj

private theorem ends (n B d : ℕ) : ∃ L, paths n B d (L+2) = [] := by
  let A := fun i : ℕ => Fin n → Fin (B + i*d + 1)
  let X := (i : ℕ) → A i
  let e := fun {i : ℕ} (a : A i) (j : Fin n) => (a j).val
  let U := fun p : ℕ × ℕ => {a : X | p.1 < p.2 ∧ e (a p.1) ≤ e (a p.2)}
  have ho : ∀ p, IsOpen (U p) := by
    rintro ⟨i, j⟩
    let t := {v : A i × A j | i < j ∧ e v.1 ≤ e v.2}
    exact (isOpen_discrete t).preimage ((continuous_apply i).prodMk (continuous_apply j))
  have hc : Set.univ ⊆ ⋃ p, U p := by
    intro a _
    obtain ⟨i,j,hij,h⟩ := wellQuasiOrdered_le (fun i => e (a i))
    exact Set.mem_iUnion.mpr ⟨(i,j), hij,h⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U ho hc
  let L := t.sup Prod.snd
  refine ⟨L, ?_⟩
  by_contra hh
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ hh
  obtain ⟨v,_,hv⟩ := bad_of_path hl
  let a : X := fun i j => ⟨min (v i j) (B + i*d), Nat.lt_succ_of_le (min_le_right _ _)⟩
  have ha (i : ℕ) (hi : i < L+2) : e (a i) = v i :=
    funext fun j => min_eq_left (hv.1 i hi j)
  obtain ⟨⟨i,j⟩,hp⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ a))
  obtain ⟨hm,hij,h⟩ := Set.mem_iUnion.mp hp
  have hj : j ≤ L := Finset.le_sup (f := Prod.snd) hm
  change i < j at hij
  change e (a i) ≤ e (a j) at h
  rw [ha i (by omega), ha j (by omega)] at h
  exact hv.2 i j hij (by omega) h
end Bound

section ComputeLength
open Primrec
variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

private theorem pr_all {f : α → List β} {g : α → β → Bool}
    (hf : Primrec f) (hg : Primrec₂ g) : Primrec fun a => (f a).all (g a) := by
  refine (list_foldr (h := fun a p => g a p.1 && p.2) hf (const true)
    (Primrec.and.comp (hg.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq ?_
  intro a
  induction (f a) with
  | nil => rfl
  | cons i l ih => simp [ih]

private theorem pr_iter {f : α → ℕ → β} {start : α → β} {step : α → ℕ × β → β}
    (hz : ∀ a, f a 0 = start a) (hs : ∀ a k, f a (k+1) = step a (k,f a k))
    (h0 : Primrec start) (h1 : Primrec₂ step) : Primrec₂ f := by
  refine (nat_rec' (h := fun p : α × ℕ => step p.1) snd (h0.comp fst)
     (h1.comp (fst.comp fst) snd).to₂).of_eq ?_
  rintro ⟨a,k⟩
  change Nat.rec (start a) (fun i b => step a (i,b)) k = f a k
  induction k <;> simp [*]

private theorem pr_tuples : Primrec₂ tuples := by
  refine pr_iter (start := fun _ => [[]]) (step := fun k p =>
    p.2.flatMap fun l => (List.range (k+1)).map (fun i => i :: l))
    (fun _ => rfl) (fun _ _ => rfl) (const _) ?_
  unfold Primrec₂; dsimp only
  refine list_flatMap (snd.comp snd) ?_
  unfold Primrec₂; dsimp only
  refine list_map (list_range.comp (succ.comp (fst.comp fst))) ?_
  exact (list_cons.comp snd (snd.comp fst)).to₂

private theorem pr_box (n : ℕ) : Primrec (box n) := by
  unfold box
  refine list_map (pr_tuples.comp .id (const n)) ?_
  unfold Primrec₂; dsimp only
  apply fin_curry.mpr
  exact ((list_getD 0).comp (snd.comp fst) (fin_val.comp snd)).to₂

private theorem pr_short : Primrec₂ (@short n) := by
  unfold Primrec₂
  unfold short
  refine pr_all (const (List.finRange n)) ?_
  exact ((nat_le.comp (fin_app.comp (fst.comp fst) snd)
     (fin_app.comp (snd.comp fst) snd)).decide).to₂

private theorem pr_extend : Primrec₂ (@extend n) := by
  unfold Primrec₂
  unfold extend
  refine list_flatMap snd ?_
  unfold Primrec₂; dsimp only
  refine list_flatMap ((pr_box n).comp (fst.comp fst)) ?_
  unfold Primrec₂; dsimp only
  have ht : Primrec fun p : ((ℕ × List (List (Index n))) × List (Index n)) × Index n =>
      p.1.2.all (fun u => !(short u p.2)) :=
    pr_all (snd.comp fst) (Primrec.not.comp (pr_short.comp snd (snd.comp fst))).to₂
  exact Primrec.ite (Primrec.eq.comp ht (const true))
    (list_cons.comp (list_concat.comp (snd.comp fst) snd) (const [])) (const [])

private theorem pr_paths (n : ℕ) :
    Primrec₂ fun a : ℕ × ℕ => paths n a.1 a.2 := by
  refine pr_iter (start := fun _ => [[]])
    (step := fun a p => extend (a.1 + p.1*a.2) p.2)
    (fun _ => rfl) (fun _ _ => rfl) (const _) ?_
  exact (pr_extend.comp (nat_add.comp (fst.comp fst)
     (nat_mul.comp (fst.comp snd) (snd.comp fst))) (snd.comp snd)).to₂

private def bound (n : ℕ) (a : ℕ × ℕ) := Nat.find (ends n a.1 a.2)

private theorem bound_comp (n : ℕ) : Computable (bound n) := by
  apply Computable.find (P := fun a : ℕ × ℕ => fun k => paths n a.1 a.2 (k+2) = [])
    (hP_ex := fun a => ends n a.1 a.2)
  rw [ComputablePred.computable_iff]
  exact ⟨_, ((Primrec.eq.comp ((pr_paths n).comp fst (succ.comp (succ.comp snd)))
    (const [])).decide).to_comp, by simp⟩
end ComputeLength

section Compiler
private def times (u v : Term n) : Term n := (u.1 == v.1, u.2 ++ v.2)

private def mulCode (p q : Code n) : Code n :=
  p.flatMap fun u => q.map (times u)

private def dword (F : Fin n → Code n) : List (Fin n) → Code n
  | [] => []
  | i :: l => mulCode (F i) [(true,l)] ++ mulCode [(true,[i])] (dword F l)

private def derivCode (F : Fin n → Code n) (p : Code n) : Code n :=
  p.flatMap fun u => mulCode [(u.1, [])] (dword F u.2)

private def expand (F : Fields s n) (l : List (Code n)) : List (Code n) :=
  l ++ l.flatMap fun p => (List.finRange s).map fun j => derivCode (F j) p

private def series (q : Input s n) : ℕ → List (Code n)
  | 0 => [q.2]
  | k+1 => expand q.1 (series q k)

private def squareSum (l : List (Code n)) : Code n :=
  l.flatMap fun p => mulCode p p

private def compile (q : Input s n) : Code n :=
  squareSum (series q (bound n (limits q)))

private def countSign (b : Bool) (p : Code n) : ℕ :=
  p.foldr (fun u r => if u = (b,[]) then r+1 else r) 0

private def atZero (p : Code n) : Bool := countSign true p == countSign false p

open Primrec

private theorem pr_mul : Primrec₂ (@mulCode n) := by
  have ht : Primrec₂ (@times n) :=
    ((Primrec.beq.comp (fst.comp fst) (fst.comp snd)).pair
      (list_append.comp (snd.comp fst) (snd.comp snd))).to₂
  unfold Primrec₂ mulCode
  refine list_flatMap fst ?_
  unfold Primrec₂
  exact list_map (snd.comp fst) (ht.comp (snd.comp fst) snd).to₂

private theorem pr_word : Primrec₂ (@dword n) := by
  let step := fun (x : (Fin n → Code n) × List (Fin n))
    (t : Fin n × List (Fin n) × Code n) =>
    mulCode (x.1 t.1) [(true,t.2.1)] ++ mulCode [(true,[t.1])] t.2.2
  have hs : Primrec₂ step := by
    unfold Primrec₂ step
    exact list_append.comp
      (pr_mul.comp (fin_app.comp (fst.comp fst) (fst.comp snd))
        (list_cons.comp ((const true).pair (fst.comp (snd.comp snd))) (const [])))
      (pr_mul.comp (list_cons.comp ((const true).pair
        (list_cons.comp (fst.comp snd) (const []))) (const [])) (snd.comp (snd.comp snd)))
  refine (list_rec snd (const []) hs).of_eq ?_
  rintro ⟨F,l⟩
  induction l with
  | nil => rfl
  | cons i l ih => simp only [dword, step] at *; rw [ih]

private theorem pr_deriv : Primrec₂ (@derivCode n) := by
  unfold Primrec₂ derivCode
  refine list_flatMap snd ?_
  exact (pr_mul.comp (list_cons.comp ((fst.comp snd).pair (const [])) (const []))
    (pr_word.comp (fst.comp fst) (snd.comp snd))).to₂

private theorem pr_expand : Primrec₂ (@expand n s) := by
  unfold Primrec₂ expand
  refine list_append.comp snd (list_flatMap snd ?_)
  unfold Primrec₂
  refine list_map (const (List.finRange s)) ?_
  exact (pr_deriv.comp (fin_app.comp (fst.comp (fst.comp fst)) snd) (snd.comp fst)).to₂

private theorem pr_series : Primrec₂ (@series n s) := by
  refine pr_iter (start := fun q => [q.2]) (step := fun q p => expand q.1 p.2)
    (fun _ => rfl) (fun _ _ => rfl) (list_cons.comp snd (const [])) ?_
  exact (pr_expand.comp (fst.comp fst) (snd.comp snd)).to₂

private theorem pr_size : Primrec (@size n) := by
  unfold size
  exact list_foldr (h := fun _ (p : Term n × ℕ) => max p.1.2.length p.2) .id (const 0)
    (nat_max.comp (list_length.comp (snd.comp (fst.comp snd))) (snd.comp snd)).to₂

private theorem pr_limits : Primrec (@limits n s) := by
  unfold limits
  refine (pr_size.comp snd).pair (pr_size.comp (list_flatMap (const (List.finRange s)) ?_))
  unfold Primrec₂
  refine list_flatMap (const (List.finRange n)) ?_
  exact (fin_app.comp (fin_app.comp (fst.comp (fst.comp fst)) (snd.comp fst)) snd).to₂

private theorem compile_comp : Computable (@compile n s) := by
  have hsq : Primrec (@squareSum n) :=
    list_flatMap .id (pr_mul.comp snd snd).to₂
  exact hsq.to_comp.comp (pr_series.to_comp.comp Computable.id
    ((bound_comp n).comp pr_limits.to_comp))

private theorem atZero_comp : Computable (@atZero n) := by
  have hc (b : Bool) : Primrec (@countSign n b) := by
    unfold countSign
    exact list_foldr (h := fun _ p => if p.1 = (b,[]) then p.2+1 else p.2)
      .id (const 0) (Primrec.ite (Primrec.eq.comp (fst.comp snd) (const (b,[])))
        (succ.comp (snd.comp snd)) (snd.comp snd)).to₂
  exact (Primrec.beq.comp (hc true) (hc false)).to_comp
end Compiler

section Syntax
private theorem times_ok (a b : Term n) : term (times a b) = term a * term b := by
  rcases a with ⟨a,l⟩
  rcases b with ⟨b,m⟩
  cases a <;> cases b <;> simp [times,term,List.prod_append]

private theorem plus_ok (p q : Code n) : poly (p ++ q) = poly p + poly q := by
  simp [poly]

private theorem mul_ok (p q : Code n) : poly (mulCode p q) = poly p * poly q := by
  have h (a : Term n) : poly (q.map (times a)) = term a * poly q := by
    induction q with
    | nil => simp [poly]
    | cons b l ih =>
      simp only [poly, List.map_cons, List.sum_cons, mul_add, times_ok] at *
      rw [ih]
  induction p with
  | nil => simp [mulCode,poly]
  | cons a p ih =>
    rw [show mulCode (a::p) q = q.map (times a) ++ mulCode p q from rfl, plus_ok, h, ih]
    simp [poly,add_mul]

private theorem word_ok (F : Fin n → Code n) (l : List (Fin n)) :
    poly (dword F l) = mkDerivation ℝ (fun i => poly (F i)) (l.map X).prod := by
  induction l with
  | nil => simp [poly,dword]
  | cons i l ih =>
    rw [dword, plus_ok, mul_ok, mul_ok, ih, List.map_cons, List.prod_cons, Derivation.leibniz]
    simp [poly,term,smul_eq_mul]
    ring

private theorem deriv_ok (F : Fields s n) (p : Code n) (j : Fin s) :
    poly (derivCode (F j) p) = D F j (poly p) := by
  induction p with
  | nil => simp [poly,derivCode]
  | cons a p ih =>
    rw [show derivCode (F j) (a::p) =
       mulCode [(a.1, [])] (dword (F j) a.2) ++ derivCode (F j) p from rfl,
       plus_ok, mul_ok, word_ok, ih]
    rw [show poly (a::p) = term a + poly p from rfl, map_add]
    cases ha : a.1 <;> simp [poly,term,ha,D]

private theorem series_ok (q : Input s n) (i : ℕ) :
    (series q i).map poly = jets q.1 (poly q.2) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [series, expand, List.map_append, jets, ← ih, List.map_flatMap, List.flatMap_map]
    simp only [List.map_map, Function.comp_def, deriv_ok]

private theorem squares_ok (l : List (Code n)) (b : Vec n) :
    value (squareSum l) b = 0 ↔ ∀ p ∈ l.map poly, eval b p = 0 := by
  have nn (t : List (Code n)) : 0 ≤ value (squareSum t) b := by
    induction t with
    | nil => simp [value, poly, squareSum]
    | cons a l ih =>
      unfold value at *
      rw [show squareSum (a::l) = mulCode a a ++ squareSum l from rfl, plus_ok, mul_ok,
        map_add, map_mul]
      exact add_nonneg (mul_self_nonneg _) ih
  induction l with
  | nil => simp [value, poly, squareSum]
  | cons a l ih =>
    have hl := nn l
    unfold value at *
    rw [show squareSum (a::l) = mulCode a a ++ squareSum l from rfl, plus_ok, mul_ok,
      map_add, map_mul, add_eq_zero_iff_of_nonneg (mul_self_nonneg _) hl]
    simp only [List.map_cons, List.forall_mem_cons, mul_eq_zero, or_self]
    exact and_congr_right fun _ => ih

private theorem zero_ok (p : Code n) : atZero p = true ↔ value p 0 = 0 := by
  have h : value p 0 = (countSign true p : ℝ) - (countSign false p : ℝ) := by
    induction p with
    | nil => simp [value,poly,countSign]
    | cons a p ih =>
      rcases a with ⟨s,l⟩
      rw [show value ((s,l)::p) 0 = eval (0 : Vec n) (term (s,l)) + value p 0 from
        map_add (eval (0 : Vec n)) _ _, ih]
      cases s <;> cases l <;> simp [term,countSign] <;> ring
  rw [h,sub_eq_zero]
  simp [atZero]
end Syntax

section Algebra
private theorem size_mem {t : Term n} {p : Code n} (ht : t ∈ p) :
    t.2.length ≤ size p := by
  induction p with
  | nil => simp at ht
  | cons a p ih =>
    rw [show size (a::p) = max a.2.length (size p) from rfl]
    rcases List.mem_cons.mp ht with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem deg_code {p : Code n} {b : ℕ} (hp : ∀ t ∈ p, t.2.length ≤ b) :
    (poly p).totalDegree ≤ b := by
  induction p with
  | nil => simp [poly]
  | cons a p ih =>
    rw [show poly (a::p) = term a + poly p from rfl]
    refine (totalDegree_add ..).trans (max_le ?_ (ih fun t ht => hp t (by simp [ht])))
    refine le_trans ?_ (hp a (by simp))
    have hprod (l : List (Fin n)) :
        ((l.map X).prod : Poly n).totalDegree ≤ l.length := by
      induction l with
      | nil => simp
      | cons i l ih =>
        rw [List.map_cons,List.prod_cons,List.length_cons]
        refine (totalDegree_mul ..).trans ?_
        rw [totalDegree_X,add_comm]
        exact Nat.succ_le_succ ih
    unfold term
    split <;> simpa using hprod a.2

private theorem degrees (q : Input s n) :
    (poly q.2).totalDegree ≤ (limits q).1 ∧
    ∀ j i, (poly (q.1 j i)).totalDegree ≤ (limits q).2 := by
  refine ⟨deg_code fun _ h => size_mem h, fun j i => deg_code fun t ht => ?_⟩
  apply size_mem
  exact List.mem_flatMap.mpr ⟨j, by simp, List.mem_flatMap.mpr ⟨i, by simp,ht⟩⟩

variable {F : Fields s n} {P : Poly n} {B d : ℕ}

private theorem d_le (hF : ∀ j i, (poly (F j i)).totalDegree ≤ d)
    (j : Fin s) (p : Poly n) : (D F j p).totalDegree ≤ p.totalDegree + d := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [D,mkDerivation_monomial]
  refine (totalDegree_smul_le ..).trans ?_
  unfold Finsupp.sum
  apply totalDegree_finsetSum_le
  intro i _
  dsimp only
  rw [smul_eq_mul]
  refine (totalDegree_mul ..).trans (Nat.add_le_add ?_ (hF j i))
  refine (totalDegree_monomial_le ..).trans ?_
  exact (Finsupp.degree_mono (show m - Finsupp.single i 1 ≤ m from tsub_le_self)).trans (le_totalDegree hm)

private theorem mem_jets {i : ℕ} {p : Poly n} :
    p ∈ jets F P (i+1) ↔ p ∈ jets F P i ∨
      ∃ u ∈ jets F P i, ∃ j, D F j u = p := by
  simp [jets, List.mem_flatMap, List.mem_map]

private theorem jet_degree (hP : P.totalDegree ≤ B)
    (hF : ∀ j i, (poly (F j i)).totalDegree ≤ d) (k : ℕ) (p : Poly n)
    (hp : p ∈ jets F P k) : p.totalDegree ≤ B + k*d := by
  induction k generalizing p with
  | zero =>
    simp [jets] at hp
    simpa [hp] using hP
  | succ k ih =>
    rw [Nat.succ_mul, ← add_assoc]
    rcases mem_jets.mp hp with hp | ⟨u,hu,j,rfl⟩
    · exact (ih p hp).trans (Nat.le_add_right _ _)
    exact (d_le hF j u).trans (Nat.add_le_add_right (ih _ hu) _)

private theorem jet_mono (F : Fields s n) (P : Poly n) :
    Monotone fun i => generated (jets F P i) := by
  apply monotone_nat_of_le_succ
  intro i
  apply Ideal.span_mono
  exact fun _ h => mem_jets.mpr (Or.inl h)

private theorem generator {p : Poly n} {l : List (Poly n)} (h : p ∈ l) :
    p ∈ generated l := Ideal.subset_span (show p ∈ {p | p ∈ l} from h)

open MonomialOrder
/-- A strict step contributes a new leading exponent of controlled size.
Minimize over the whole coset. -/
private theorem fresh {I : Ideal (Poly n)} {p : Poly n}
    (hout : p ∉ I) :
    ∃ r, p - r ∈ I ∧ r ≠ 0 ∧ r.totalDegree ≤ p.totalDegree ∧
      ∀ b ∈ I, b ≠ 0 → ¬ degLex.degree b ≤ degLex.degree r := by
  let m : MonomialOrder (Fin n) := degLex
  let S : Set m.syn := {a | ∃ r, p - r ∈ I ∧ m.toSyn (m.degree r) = a}
  have hp : m.toSyn (m.degree p) ∈ S := ⟨p, by simp, rfl⟩
  obtain ⟨_, ⟨r, hr, rfl⟩, hmin⟩ := m.wellFoundedLT_syn.has_min S ⟨_, hp⟩
  have hne : r ≠ 0 := by
    intro hr0
    exact hout (by simpa [hr0] using hr)
  refine ⟨r, hr, hne, degLex_totalDegree_monotone (le_of_not_gt (hmin _ hp)), ?_⟩
  intro b hb hbn hle
  have hunit : IsUnit (m.leadingCoeff b) := isUnit_iff_ne_zero.mpr (m.leadingCoeff_ne_zero_iff.mpr hbn)
  have hrdeg : m.degree r ≠ 0 := by
    intro hz
    have hbz : m.degree b = 0 := le_antisymm (hle.trans hz.le) bot_le
    have he : IsUnit b := (eq_C_of_degree_eq_zero hbz).symm ▸ hunit.map C
    exact hout (show p ∈ I by rw [Ideal.eq_top_of_isUnit_mem I hb he]; exact Submodule.mem_top)
  have hstep : p - m.reduce hunit r ∈ I := by
    rw [MonomialOrder.reduce, sub_sub_eq_add_sub, add_sub_right_comm]
    exact I.add_mem hr (I.mul_mem_left _ hb)
  exact hmin _ ⟨_, hstep, rfl⟩ (degree_reduce_lt hunit hle hrdeg)


private theorem closed_at (q : Input s n) :
    let L := bound n (limits q)
    let I := generated (jets q.1 (poly q.2) L)
    ∀ j p, p ∈ I → D q.1 j p ∈ I := by
  let F := q.1
  let P := poly q.2
  let B := (limits q).1
  let d := (limits q).2
  let L := bound n (limits q)
  let J (i : ℕ) := generated (jets F P i)
  let I : ℕ → Ideal (Poly n) := fun i => if i = 0 then ⊥ else J (i-1)
  have hm : Monotone J := jet_mono F P
  have hi (i : ℕ) : I i ≤ J i := by
    dsimp [I]
    split
    · exact bot_le
    exact hm (by omega)
  have hj {i j : ℕ} (h : i < j) : J i ≤ I j := by
    simp only [I, ite_eq_right (show j ≠ 0 by omega)]
    exact hm (by omega)
  have hgood : ∃ i ≤ L+1, J i ≤ I i := by
    by_contra! hbad
    have has (i : ℕ) : ∃ p : Poly n, i ≤ L+1 → p ∈ jets F P i ∧ p ∉ I i := by
      by_cases h : i ≤ L+1
      · have he : ∃ p ∈ jets F P i, p ∉ I i := by
          by_contra! hn
          exact (hbad i h) (Ideal.span_le.mpr fun _ hp => hn _ hp)
        obtain ⟨p,hp⟩ := he
        exact ⟨p, fun _ => hp⟩
      exact ⟨0,fun h' => (h h').elim⟩
    choose p hp using has
    have reps (i : ℕ) : ∃ r : Poly n, i ≤ L+1 →
        r ∈ J i ∧ r ≠ 0 ∧ r.totalDegree ≤ B + i*d ∧
        ∀ b ∈ I i, b ≠ 0 → ¬ degLex.degree b ≤ degLex.degree r := by
      by_cases h : i ≤ L+1
      · obtain ⟨r,hr,hne,hdeg,hfresh⟩ := fresh (hp i h).2
        have hm' : p i ∈ J i := generator (hp i h).1
        have hr' : r ∈ J i := by simpa using (J i).sub_mem hm' (hi i hr)
        exact ⟨r,fun _ => ⟨hr',hne,hdeg.trans
          (jet_degree (degrees q).1 (degrees q).2 i _ (hp i h).1),hfresh⟩⟩
      exact ⟨0,fun h' => (h h').elim⟩
    choose r hr using reps
    let v : ℕ → Index n := fun i k => degLex.degree (r i) k
    have hv : Bad B d (L+2) v := by
      constructor
      · intro i h k
        have he := Finsupp.le_degree k (degLex.degree (r i))
        rw [degree_degLexDegree] at he
        exact he.trans (hr i (by omega)).2.2.1
      · intro i j hij h hle
        exact (hr j (by omega)).2.2.2 (r i) (hj hij (hr i (by omega)).1)
          (hr i (by omega)).2.1 hle
    have ht : paths n B d (L+2) = [] := Nat.find_spec (ends n B d)
    have h := path_of_bad hv
    simp [ht] at h
  obtain ⟨i,hi',he⟩ := hgood
  have hstable : ∀ j p, p ∈ I i → D F j p ∈ I i := by
    intro j p hp
    by_cases hz : i = 0
    · simp [I,hz] at hp ⊢
      simp [hp]
    rw [show I i = generated (jets F P (i-1)) from ite_eq_right hz] at hp
    refine Submodule.span_induction (p := fun y _ => D F j y ∈ I i) ?_ ?_ ?_ ?_ hp
    · intro g hg
      apply he
      have hg' : D F j g ∈ jets F P (i-1+1) := mem_jets.mpr (Or.inr ⟨g,hg,j,rfl⟩)
      rw [Nat.sub_add_cancel (by omega)] at hg'
      exact generator hg'
    · simp
    · intro a b _ _ ha hb
      rw [map_add]
      exact (I i).add_mem ha hb
    · intro a b hb hdb
      rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have hbi : b ∈ I i := by rw [show I i = generated (jets F P (i-1)) from ite_eq_right hz]; exact hb
      exact (I i).add_mem ((I i).mul_mem_left _ hdb) ((I i).mul_mem_right _ hbi)
  have sub : ∀ k, J k ≤ I i := by
    intro k
    induction k with
    | zero => exact le_trans (hm (Nat.zero_le i)) he
    | succ k ih =>
      apply Ideal.span_le.mpr
      intro g hg
      rcases mem_jets.mp hg with h | ⟨u,hu,j,rfl⟩
      · exact ih (generator h)
      exact hstable _ _ (ih (generator hu))
  have heq : I i = J L := by
    refine le_antisymm ?_ (sub L)
    dsimp [I]
    split
    · exact bot_le
    exact hm (by omega)
  rw [heq] at hstable
  exact hstable
end Algebra

section Analysis
open Set Filter Topology
variable {F : Fields s n} {U : Set (Vec s)} {y : Vec s → Vec n} {r : Vec s → ℝ}

private theorem along (hc : chart F U y r) (p : Poly n) (x v : Vec s)
    (t : ℝ) (ht : x + t • v ∈ U) :
    HasDerivAt (fun u : ℝ => eval (y (x + u • v)) p)
      (r (x + t • v) * ∑ j, v j * eval (y (x + t • v)) (D F j p)) t := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc0 (j : Fin s) : D F j (C c) = 0 := (D F j).map_algebraMap c
    simpa [hc0] using hasDerivAt_const t c
  | add a b ha hb =>
    simpa only [map_add, mul_add, Finset.sum_add_distrib] using ha.fun_add hb
  | mul_X p i hp =>
    have hvar (j : Fin s) : D F j (X i) = poly (F j i) :=
      mkDerivation_X ℝ _ _
    have h := hp.fun_mul (hc.2.2.2.2.2 x v t ht i)
    simp only [map_mul, eval_X, Derivation.leibniz, smul_eq_mul, map_add, hvar,
      mul_add, Finset.sum_add_distrib]
    convert h using 1
    simp only [value]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

private theorem zero_step (hc : chart F U y r) (p : Poly n)
    (hz : ∀ x ∈ U, eval (y x) p = 0) (j : Fin s) :
    ∀ x ∈ U, eval (y x) (D F j p) = 0 := by
  intro x hx
  let v : Vec s := fun k => if k = j then 1 else 0
  have ht : x + (0 : ℝ) • v ∈ U := by simpa using hx
  have he : (fun u : ℝ => eval (y (x + u • v)) p) =ᶠ[𝓝 0] (fun _ => (0 : ℝ)) := by
    have hcont : Continuous (fun u : ℝ => x + u • v) := by fun_prop
    have hu : {u : ℝ | x + u • v ∈ U} ∈ 𝓝 0 :=
      hcont.continuousAt.preimage_mem_nhds (hc.1.mem_nhds ht)
    exact Filter.Eventually.mono hu (fun _ h => hz _ h)
  have h0 := (along hc p x v 0 ht).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq he)
  simpa [v,ite_mul,hc.2.2.2.2.1 x hx] using h0

private theorem zero_jets (hc : chart F U y r) (p : Poly n)
    (hz : ∀ x ∈ U, eval (y x) p = 0) (k : ℕ) :
    ∀ q ∈ jets F p k, ∀ x ∈ U, eval (y x) q = 0 := by
  induction k with
  | zero => simpa [jets] using hz
  | succ k ih =>
    intro q hq
    rcases mem_jets.mp hq with h | ⟨u,hu,j,rfl⟩
    · exact ih q h
    exact zero_step hc u (ih u hu) j

private theorem linear_zero {ι : Type} [Fintype ι]
    (z : ℝ → ι → ℝ) (A : ℝ → ι → ι → ℝ)
    (hA : ContinuousOn A (Icc 0 1)) (hz : ContinuousOn z (Icc 0 1))
    (hderiv : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, HasDerivAt (fun u => z u i)
      (∑ j, A t i j * z t j) t) (hzero : z 0 = 0) : z 1 = 0 := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl,zero_le_one⟩)
  let z' := fun t i => ∑ j, A t i j * z t j
  refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f' := z') (K := (Fintype.card ι : ℝ) * C) hz ?_ hzero ?_ 1 ⟨zero_le_one,le_rfl⟩
  · exact fun t ht => (hasDerivAt_pi.mpr (hderiv t (Ico_subset_Icc_self ht))).hasDerivWithinAt
  · intro t ht
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    refine (norm_sum_le _ _).trans ?_
    rw [mul_assoc, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul]
    exact mul_le_mul ((norm_le_pi_norm (A t i) j).trans
      ((norm_le_pi_norm (A t) i).trans (hC t (Ico_subset_Icc_self ht))))
      (norm_le_pi_norm (z t) j) (norm_nonneg _) hc

private theorem transport {ι : Type} [Fintype ι] (hc : chart F U y r)
    (g : ι → Poly n)
    (c : Fin s → ι → ι → Poly n)
    (heq : ∀ j i, ∑ k, c j i k * g k = D F j (g i))
    (x v : Vec s) (hseg : ∀ t ∈ Icc (0:ℝ) 1, x + t • v ∈ U)
    (hzero : ∀ i, eval (y x) (g i) = 0) :
    ∀ i, eval (y (x+v)) (g i) = 0 := by
  let u : ℝ → Vec s := fun t => x + t • v
  have hu : Continuous u := by unfold u; fun_prop
  have hy := hc.2.2.1.comp hu.continuousOn (show MapsTo u (Icc 0 1) U from hseg)
  have hr := hc.2.2.2.1.comp hu.continuousOn (show MapsTo u (Icc 0 1) U from hseg)
  let z := fun (t : ℝ) i => eval (y (u t)) (g i)
  let A := fun (t : ℝ) i k => r (u t) * ∑ j, v j * eval (y (u t)) (c j i k)
  have hA : ContinuousOn A (Icc 0 1) := by
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun k => hr.mul ?_
    exact continuousOn_finsetSum _ fun j _ =>
      continuousOn_const.mul ((MvPolynomial.continuous_eval _).comp_continuousOn hy)
  have hz : ContinuousOn z (Icc 0 1) :=
    continuousOn_pi.mpr fun i => (MvPolynomial.continuous_eval (g i)).comp_continuousOn hy
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (i : ι) :
      HasDerivAt (fun t' => z t' i) (∑ k, A t i k * z t k) t := by
    have h := along hc (g i) x v t (hseg t ht)
    simp_rw [← heq, map_sum, map_mul, Finset.mul_sum] at h
    unfold A z u
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    exact h
  have h0 : z 0 = 0 := by ext i; simpa [z,u] using hzero i
  have h1 := linear_zero z A hA hz hd h0
  intro i
  simpa [z,u] using congrFun h1 i
end Analysis

section Global
open Set
variable {F : Fields s n} {U : Set (Vec s)} {y : Vec s → Vec n} {r : Vec s → ℝ}
    {a : Vec s}

private theorem propagate (hc : chart F U y r) (ha : a ∈ U)
    (l : List (Poly n)) (hs : ∀ j p, p ∈ generated l → D F j p ∈ generated l)
    (h0 : ∀ p ∈ l, eval (y a) p = 0) :
    ∀ x ∈ U, ∀ p ∈ l, eval (y x) p = 0 := by
  let g : Fin l.length → Poly n := l.get
  have hg : generated l = Ideal.span (range g) := by
    unfold generated
    congr 1
    ext p
    exact List.mem_iff_get
  have hcoeff : ∀ j i, ∃ c : Fin l.length → Poly n,
      ∑ k, c k * g k = D F j (g i) := by
    intro j i
    rw [← Ideal.mem_span_range_iff_exists_fun, ← hg]
    exact hs _ _ (generator (List.get_mem l i))
  choose c heq using hcoeff
  let Z : Set U := {x | ∀ i, eval (y x.val) (g i) = 0}
  have hcl : IsClosed Z := by
    change IsClosed {x : U | ∀ i, eval (y x.val) (g i) = 0}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq
      ((MvPolynomial.continuous_eval (g i)).comp (continuousOn_iff_continuous_domRestrict.mp hc.2.2.1))
      continuous_const
  have hop : IsOpen Z := by
    apply Metric.isOpen_iff.mpr
    intro x hx
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hc.1 x.val x.property
    refine ⟨ε,hε,?_⟩
    intro w hw
    have hw' : w.val ∈ Metric.ball x.val ε := hw
    have hseg : ∀ t ∈ Icc (0:ℝ) 1, x.val + t • (w.val - x.val) ∈ U :=
      fun _ ht => hball ((convex_ball x.val ε).add_smul_sub_mem (Metric.mem_ball_self hε) hw' ht)
    have h := transport hc g c heq x.val (w.val - x.val) hseg hx
    rw [add_sub_cancel] at h
    exact h
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hc.2.1
  have haZ : (⟨a,ha⟩ : U) ∈ Z := fun i => h0 _ (List.get_mem l i)
  have hu := (isClopen_iff.mp ⟨hcl,hop⟩).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨_, haZ⟩)
  intro x hx p hp
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
  have hxZ : (⟨x,hx⟩ : U) ∈ Z := hu.symm ▸ Set.mem_univ _
  exact hxZ i

private theorem initial (F : Fields s n) (p : Poly n) (k : ℕ) : p ∈ jets F p k := by
  induction k with
  | zero => simp [jets]
  | succ k ih => exact mem_jets.mpr (Or.inl ih)

private theorem reduces (q : Input s n) (hc : chart q.1 U y r) (ha : a ∈ U) :
    value (compile q) (y a) = 0 ↔ ∀ x ∈ U, value q.2 (y x) = 0 := by
  rw [compile, squares_ok, series_ok]
  constructor
  · intro h x hx
    exact propagate hc ha _ (closed_at q) h x hx _ (initial _ _ _)
  · intro h p hp
    exact zero_jets hc _ h _ _ hp a ha

private theorem const_chart (b : Vec n) :
    chart (fun _ _ => [] : Fields s n) Set.univ (fun _ => b) (fun _ => 1) := by
  refine ⟨isOpen_univ, isPreconnected_univ, continuousOn_const, continuousOn_const,
    fun _ _ => one_ne_zero, ?_⟩
  intro x v t _ i
  simpa [value,poly] using hasDerivAt_const t (b i)
end Global

private theorem square_formula (l : List (Code n)) :
    poly (squareSum l) = ((l.map poly).map (fun p => p ^ 2)).sum := by
  induction l with
  | nil => simp [squareSum,poly]
  | cons a l ih =>
    rw [show squareSum (a::l) = mulCode a a ++ squareSum l from rfl, plus_ok, mul_ok, ih]
    simp [pow_two]

private theorem reverse_test (s : ℕ) (b : Vec n) :
    (∃ answer : Input s n → Bool, Computable answer ∧ correctAt b answer) ↔
      ComputablePred (fun p : Code n => value p b = 0) := by
  rw [ComputablePred.computable_iff]
  constructor
  · rintro ⟨answer, hc, hs⟩
    let q := fun p : Code n => ((fun _ _ => [] : Fields s n), p)
    refine ⟨fun p => answer (q p), hc.comp ((Computable.const _).pair Computable.id), ?_⟩
    funext p
    apply propext
    have h := hs (q p) Set.univ (fun _ => b) (fun _ => 1) 0 (const_chart b)
      (Set.mem_univ _) rfl
    simpa only [q, Set.mem_univ, forall_const, implies_true, true_implies] using h.symm
  · rintro ⟨test,hc,he⟩
    refine ⟨fun q => test (compile q), hc.comp compile_comp, ?_⟩
    intro q U y r a h ha hb
    have h' := congrFun he (compile q)
    change (value (compile q) b = 0) = (test (compile q) = true) at h'
    rw [← h', ← hb]
    exact reduces q h ha

private theorem zero_test (s n : ℕ) :
    ∃ answer : Input s n → Bool, Computable answer ∧ correctAt 0 answer := by
  rw [reverse_test, ComputablePred.computable_iff]
  exact ⟨atZero, atZero_comp, funext fun p => propext (zero_ok p).symm⟩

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
  refine ⟨bound n, bound_comp n, fun s =>
    ⟨compile, compile_comp, ?_, reverse_test s, zero_test s n⟩⟩
  intro q
  refine ⟨?_, closed_at q, fun _ _ _ _ hc ha => reduces q hc ha⟩
  rw [compile, square_formula, series_ok]

end ChartIdentity
