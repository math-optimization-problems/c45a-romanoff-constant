module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


namespace RomanoffUpperBound

public abbrev Leaf := ℕ × ℕ
public abbrev N4 (α : Type) := α × α × α × α
public abbrev T128 := N4 (N4 (N4 Leaf)) × N4 (N4 (N4 Leaf))

@[expose] public def zeroN4 {α : Type} (z : α) : N4 α := (z, z, z, z)
@[expose] public def zero64 : N4 (N4 (N4 Leaf)) := zeroN4 (zeroN4 (zeroN4 (0, 0)))
@[expose] public def zero128 : T128 := (zero64, zero64)

@[expose] public def addN4 {α : Type} (f : α → α) (idx : ℕ) (t : N4 α) : N4 α :=
  match idx with
  | 0 => (f t.1, t.2.1, t.2.2.1, t.2.2.2)
  | 1 => (t.1, f t.2.1, t.2.2.1, t.2.2.2)
  | 2 => (t.1, t.2.1, f t.2.2.1, t.2.2.2)
  | _ => (t.1, t.2.1, t.2.2.1, f t.2.2.2)

@[expose] public def add64 (bi dw dwx : ℕ) (t : N4 (N4 (N4 Leaf))) : N4 (N4 (N4 Leaf)) :=
  addN4 (addN4 (addN4 (fun p => (p.1 + dw, p.2 + dwx)) (bi % 4)) ((bi / 4) % 4)) (bi / 16) t

@[expose] public def add128 (bi dw dwx : ℕ) (t : T128) : T128 :=
  if bi < 64 then (add64 bi dw dwx t.1, t.2) else (t.1, add64 (bi - 64) dw dwx t.2)

@[expose] public def toListN4 {α β : Type} (f : α → List β → List β) (t : N4 α) (acc : List β) : List β :=
  f t.1 (f t.2.1 (f t.2.2.1 (f t.2.2.2 acc)))

@[expose] public def leaves64 (t : N4 (N4 (N4 Leaf))) (acc : List Leaf) : List Leaf :=
  toListN4 (toListN4 (toListN4 (fun p a => if p.1 == 0 then a else p :: a))) t acc

@[expose] public def extractLeaf (Mc m : ℕ) (p : Leaf) : ℕ × ℕ :=
  match (p.1 + Mc - 1) / Mc with
  | nw =>
    match nw * Mc * m with
    | den => ((p.2 + den - 1) / den, nw)

@[expose] public def extract128 (Mc m : ℕ) (t : T128) : List (ℕ × ℕ) :=
  (leaves64 t.1 (leaves64 t.2 [])).map (extractLeaf Mc m)

@[expose] public def bucket128 (S m xh : ℕ) : ℕ :=
  match 4 * S * m with
  | lo =>
    if xh * 10 ≤ lo then 0
    else
      match 1 + ((xh * 10 - lo) * 127) / (6 * S * m) with
      | bi => if bi < 128 then bi else 127

@[expose] public def jensenStep128 (S m Mc : ℕ) (law dist : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  match dist.foldl (fun t p =>
    law.foldl (fun t2 q =>
      match p.1 * q.1, p.2 * q.2 with
      | xh, wc => add128 (bucket128 S m xh) wc (wc * xh) t2) t) zero128 with
  | acc => extract128 Mc m acc

@[expose] public def runJensen128 (S : ℕ) (steps : List (ℕ × ℕ × List (ℕ × ℕ)))
    (dist : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  steps.foldl (fun d st => jensenStep128 S st.1 st.2.1 st.2.2 d) dist


public noncomputable def evalDist (A B : ℝ) (S : ℕ) (dist : List (ℕ × ℕ)) : ℝ :=
  (dist.map fun p => ((p.2 : ℕ) : ℝ) * min A (B * ((p.1 : ℕ) : ℝ) / (S : ℝ))).sum

private noncomputable def leafSub (A B : ℝ) (Sm : ℕ) (p : Leaf) : ℝ :=
  min (A * (p.1 : ℝ)) (B * (p.2 : ℝ) / (Sm : ℝ))

private noncomputable def treeSubN4 {α : Type} (f : α → ℝ) (t : N4 α) : ℝ :=
  f t.1 + f t.2.1 + f t.2.2.1 + f t.2.2.2

private noncomputable def treeSub64 (A B : ℝ) (Sm : ℕ) (t : N4 (N4 (N4 Leaf))) : ℝ :=
  treeSubN4 (treeSubN4 (treeSubN4 (leafSub A B Sm))) t

private noncomputable def treeSub128 (A B : ℝ) (Sm : ℕ) (t : T128) : ℝ :=
  treeSub64 A B Sm t.1 + treeSub64 A B Sm t.2

private lemma leafSub_add_ge (A B : ℝ) (Sm : ℕ) (p : Leaf) (dw dwx : ℕ) :
    leafSub A B Sm p + leafSub A B Sm (dw, dwx) ≤ leafSub A B Sm (p.1 + dw, p.2 + dwx) := by
  unfold leafSub
  have h1 : A * ((p.1 + dw : ℕ) : ℝ) = A * (p.1 : ℝ) + A * (dw : ℝ) := by push_cast; ring
  have h2 : B * ((p.2 + dwx : ℕ) : ℝ) / (Sm : ℝ) =
      B * (p.2 : ℝ) / (Sm : ℝ) + B * (dwx : ℝ) / (Sm : ℝ) := by push_cast; ring
  rw [h1, h2]
  exact le_min (add_le_add (min_le_left _ _) (min_le_left _ _))
    (add_le_add (min_le_right _ _) (min_le_right _ _))

private lemma treeSubN4_addN4_ge {α : Type} (val : α → ℝ) (f : α → α) (Δ : ℝ)
    (hf : ∀ x, val x + Δ ≤ val (f x)) (idx : ℕ) (t : N4 α) :
    treeSubN4 val t + Δ ≤ treeSubN4 val (addN4 f idx t) := by
  rcases idx with _ | _ | _ | _ <;>
    simp only [treeSubN4, addN4]
  · linarith [hf t.1]
  · linarith [hf t.2.1]
  · linarith [hf t.2.2.1]
  · linarith [hf t.2.2.2]

private lemma treeSub64_add64_ge (A B : ℝ) (Sm : ℕ) (bi dw dwx : ℕ) (t : N4 (N4 (N4 Leaf))) :
    treeSub64 A B Sm t + leafSub A B Sm (dw, dwx) ≤ treeSub64 A B Sm (add64 bi dw dwx t) := by
  unfold treeSub64 add64
  refine treeSubN4_addN4_ge _ _ _ (fun u => ?_) _ _
  refine treeSubN4_addN4_ge _ _ _ (fun v => ?_) _ _
  refine treeSubN4_addN4_ge _ _ _ (fun p => ?_) _ _
  exact leafSub_add_ge A B Sm p dw dwx

private lemma treeSub128_add128_ge (A B : ℝ) (Sm : ℕ) (bi dw dwx : ℕ) (t : T128) :
    treeSub128 A B Sm t + leafSub A B Sm (dw, dwx) ≤ treeSub128 A B Sm (add128 bi dw dwx t) := by
  unfold treeSub128 add128
  split_ifs
  · linarith [treeSub64_add64_ge A B Sm bi dw dwx t.1]
  · linarith [treeSub64_add64_ge A B Sm (bi - 64) dw dwx t.2]

private lemma treeSub128_zero (A B : ℝ) (Sm : ℕ) : treeSub128 A B Sm zero128 = 0 := by
  simp [treeSub128, treeSub64, treeSubN4, zero128, zero64, zeroN4, leafSub]

private lemma nat_le_ceil_div_mul {a d : ℕ} (hd : 0 < d) : a ≤ ((a + d - 1) / d) * d := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have h1 := Nat.div_add_mod (a + d - 1) d
    have h2 := Nat.mod_lt (a + d - 1) hd
    rw [mul_comm]
    omega

private lemma leafSub_le_extractLeaf {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {S m Mc : ℕ} (hS : 0 < S) (hm : 0 < m) (hMc : 0 < Mc) (p : Leaf) (hp : p.1 ≠ 0) :
    leafSub A B (S * m) p ≤
      (Mc : ℝ) * (((extractLeaf Mc m p).2 : ℕ) : ℝ) *
        min A (B * (((extractLeaf Mc m p).1 : ℕ) : ℝ) / (S : ℝ)) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hMcpos : (0 : ℝ) < (Mc : ℝ) := Nat.cast_pos.mpr hMc
  set nw : ℕ := (p.1 + Mc - 1) / Mc
  have hnw_ge : p.1 ≤ nw * Mc := nat_le_ceil_div_mul hMc
  have hnw_pos : 0 < nw := by
    by_contra h0
    have hnw0 : nw = 0 := by
      have : nw ≤ 0 := Nat.le_of_not_lt h0
      exact Nat.eq_zero_of_le_zero this
    rw [hnw0, zero_mul] at hnw_ge
    exact hp (Nat.eq_zero_of_le_zero hnw_ge)
  set den : ℕ := nw * Mc * m
  have hden_pos : 0 < den := Nat.mul_pos (Nat.mul_pos hnw_pos hMc) hm
  set nx : ℕ := (p.2 + den - 1) / den
  have hnx_ge : p.2 ≤ nx * den := nat_le_ceil_div_mul hden_pos
  have hex : extractLeaf Mc m p = (nx, nw) := rfl
  rw [hex]
  dsimp only
  rw [mul_min_of_nonneg _ _ (by positivity)]
  unfold leafSub
  refine min_le_min ?_ ?_
  · have hnwR : (p.1 : ℝ) ≤ (Mc : ℝ) * (nw : ℝ) := by
      have : p.1 ≤ Mc * nw := by simpa [mul_comm] using hnw_ge
      exact_mod_cast this
    calc A * (p.1 : ℝ) ≤ A * ((Mc : ℝ) * (nw : ℝ)) := mul_le_mul_of_nonneg_left hnwR hA
      _ = (Mc : ℝ) * (nw : ℝ) * A := by ring
  · have hnxR : (p.2 : ℝ) ≤ (Mc : ℝ) * (nw : ℝ) * (nx : ℝ) * (m : ℝ) := by
      have : p.2 ≤ Mc * nw * nx * m := by
        have hEq : nx * den = Mc * nw * nx * m := by simp only [den]; ring
        omega
      exact_mod_cast this
    calc B * (p.2 : ℝ) / ((S * m : ℕ) : ℝ)
        ≤ B * ((Mc : ℝ) * (nw : ℝ) * (nx : ℝ) * (m : ℝ)) / ((S : ℝ) * (m : ℝ)) := by
          push_cast; gcongr
      _ = (Mc : ℝ) * (nw : ℝ) * (B * (nx : ℝ) / (S : ℝ)) := by
          field_simp [hSpos.ne', hmpos.ne']

private lemma treeSubN4_toListN4_le {α : Type} (val : α → ℝ) (toL : α → List Leaf → List Leaf)
    (evalL : Leaf → ℝ)
    (hstep : ∀ x acc, val x + (acc.map evalL).sum ≤ ((toL x acc).map evalL).sum)
    (t : N4 α) (acc : List Leaf) :
    treeSubN4 val t + (acc.map evalL).sum ≤ ((toListN4 toL t acc).map evalL).sum := by
  unfold treeSubN4 toListN4
  have h4 := hstep t.2.2.2 acc
  have h3 := hstep t.2.2.1 (toL t.2.2.2 acc)
  have h2 := hstep t.2.1 (toL t.2.2.1 (toL t.2.2.2 acc))
  have h1 := hstep t.1 (toL t.2.1 (toL t.2.2.1 (toL t.2.2.2 acc)))
  linarith

private lemma treeSub64_le_leaves64 {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {S m Mc : ℕ} (hS : 0 < S) (hm : 0 < m) (hMc : 0 < Mc)
    (t : N4 (N4 (N4 Leaf))) (acc : List Leaf) :
    treeSub64 A B (S * m) t +
        (acc.map fun p => (Mc : ℝ) * (((extractLeaf Mc m p).2 : ℕ) : ℝ) *
          min A (B * (((extractLeaf Mc m p).1 : ℕ) : ℝ) / (S : ℝ))).sum
      ≤ ((leaves64 t acc).map fun p => (Mc : ℝ) * (((extractLeaf Mc m p).2 : ℕ) : ℝ) *
          min A (B * (((extractLeaf Mc m p).1 : ℕ) : ℝ) / (S : ℝ))).sum := by
  let evalL : Leaf → ℝ := fun p =>
    (Mc : ℝ) * (((extractLeaf Mc m p).2 : ℕ) : ℝ) *
      min A (B * (((extractLeaf Mc m p).1 : ℕ) : ℝ) / (S : ℝ))
  unfold treeSub64 leaves64
  refine treeSubN4_toListN4_le _ _ evalL (fun u a => ?_) t acc
  refine treeSubN4_toListN4_le _ _ evalL (fun v b => ?_) u a
  refine treeSubN4_toListN4_le _ _ evalL (fun p c => ?_) v b
  by_cases hp : p.1 = 0
  · simp only [hp, beq_self_eq_true, ↓reduceIte]
    have hle0 : leafSub A B (S * m) p ≤ 0 := by
      unfold leafSub; rw [hp]; simp
    linarith
  · have hbeq : (p.1 == 0) = false := beq_false_of_ne hp
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
    linarith [leafSub_le_extractLeaf hA hB hS hm hMc p hp]

private lemma list_mul_sum {α : Type} (c : ℝ) (f : α → ℝ) (xs : List α) :
    c * (xs.map f).sum = (xs.map fun x => c * f x).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp [mul_add, ih]

private lemma list_sum_mul {α : Type} (c : ℝ) (f : α → ℝ) (xs : List α) :
    (xs.map f).sum * c = (xs.map fun x => f x * c).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp [add_mul, ih]

private lemma treeSub128_le_extract128 {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {S m Mc : ℕ} (hS : 0 < S) (hm : 0 < m) (hMc : 0 < Mc) (t : T128) :
    treeSub128 A B (S * m) t ≤ (Mc : ℝ) * evalDist A B S (extract128 Mc m t) := by
  let evalL : Leaf → ℝ := fun p =>
    (Mc : ℝ) * (((extractLeaf Mc m p).2 : ℕ) : ℝ) *
      min A (B * (((extractLeaf Mc m p).1 : ℕ) : ℝ) / (S : ℝ))
  have h2 := treeSub64_le_leaves64 hA hB hS hm hMc t.2 []
  have h1 := treeSub64_le_leaves64 hA hB hS hm hMc t.1 (leaves64 t.2 [])
  have hsum : treeSub128 A B (S * m) t ≤
      ((leaves64 t.1 (leaves64 t.2 [])).map evalL).sum := by
    unfold treeSub128
    simp only [List.map_nil, List.sum_nil, add_zero] at h2
    linarith
  refine hsum.trans_eq ?_
  unfold evalDist extract128
  rw [List.map_map, list_mul_sum]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply, evalL]
  ring

private lemma foldl_law_ge {A B : ℝ} {S m : ℕ} (p : ℕ × ℕ)
    (law : List (ℕ × ℕ)) (t0 : T128) :
    treeSub128 A B (S * m) t0 +
        (law.map fun q =>
          ((p.2 * q.2 : ℕ) : ℝ) *
            min A (B * ((p.1 * q.1 : ℕ) : ℝ) / ((S * m : ℕ) : ℝ))).sum
      ≤ treeSub128 A B (S * m)
          (law.foldl (fun t2 q =>
            match p.1 * q.1, p.2 * q.2 with
            | xh, wc => add128 (bucket128 S m xh) wc (wc * xh) t2) t0) := by
  induction law generalizing t0 with
  | nil => simp
  | cons q rest ih =>
    simp only [List.map_cons, List.sum_cons, List.foldl_cons]
    have hstep := treeSub128_add128_ge A B (S * m) (bucket128 S m (p.1 * q.1))
      (p.2 * q.2) ((p.2 * q.2) * (p.1 * q.1)) t0
    have hleaf : leafSub A B (S * m) (p.2 * q.2, (p.2 * q.2) * (p.1 * q.1)) =
        ((p.2 * q.2 : ℕ) : ℝ) * min A (B * ((p.1 * q.1 : ℕ) : ℝ) / ((S * m : ℕ) : ℝ)) := by
      unfold leafSub
      rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
      congr 1
      · ring
      · push_cast; ring
    have hrec := ih (add128 (bucket128 S m (p.1 * q.1)) (p.2 * q.2) ((p.2 * q.2) * (p.1 * q.1)) t0)
    linarith

private lemma foldl_dist_ge {A B : ℝ} {S m : ℕ} (law dist : List (ℕ × ℕ)) (t0 : T128) :
    treeSub128 A B (S * m) t0 +
        (dist.map fun p =>
          (law.map fun q =>
            ((p.2 * q.2 : ℕ) : ℝ) *
              min A (B * ((p.1 * q.1 : ℕ) : ℝ) / ((S * m : ℕ) : ℝ))).sum).sum
      ≤ treeSub128 A B (S * m)
          (dist.foldl (fun t p =>
            law.foldl (fun t2 q =>
              match p.1 * q.1, p.2 * q.2 with
              | xh, wc => add128 (bucket128 S m xh) wc (wc * xh) t2) t) t0) := by
  induction dist generalizing t0 with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, List.foldl_cons]
    have h1 := foldl_law_ge (A := A) (B := B) (S := S) (m := m) p law t0
    have h2 := ih (law.foldl (fun t2 q =>
      match p.1 * q.1, p.2 * q.2 with
      | xh, wc => add128 (bucket128 S m xh) wc (wc * xh) t2) t0)
    linarith

public theorem jensenStep128_sound {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {S m Mc : ℕ} (hS : 0 < S) (hm : 0 < m) (hMc : 0 < Mc)
    (law dist : List (ℕ × ℕ)) :
    (dist.map fun p =>
      (law.map fun q =>
        ((p.2 * q.2 : ℕ) : ℝ) *
          min A (B * ((p.1 * q.1 : ℕ) : ℝ) / ((S * m : ℕ) : ℝ))).sum).sum
      ≤ (Mc : ℝ) * evalDist A B S (jensenStep128 S m Mc law dist) := by
  unfold jensenStep128
  dsimp only
  have h1 := foldl_dist_ge (A := A) (B := B) (S := S) (m := m) law dist zero128
  rw [treeSub128_zero, zero_add] at h1
  exact h1.trans (treeSub128_le_extract128 hA hB hS hm hMc _)

public lemma evalDist_mul_law_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {S m Mc : ℕ} (hS : 0 < S) (hm : 0 < m) (hMc : 0 < Mc)
    (law dist : List (ℕ × ℕ)) :
    (law.map fun q => ((q.2 : ℕ) : ℝ) * evalDist A (B * (q.1 : ℝ) / (m : ℝ)) S dist).sum
      ≤ (Mc : ℝ) * evalDist A B S (jensenStep128 S m Mc law dist) := by
  have heq :
      (law.map fun q => ((q.2 : ℕ) : ℝ) * evalDist A (B * (q.1 : ℝ) / (m : ℝ)) S dist).sum =
      (dist.map fun p =>
        (law.map fun q =>
          ((p.2 * q.2 : ℕ) : ℝ) *
            min A (B * ((p.1 * q.1 : ℕ) : ℝ) / ((S * m : ℕ) : ℝ))).sum).sum := by
    have hstep1 :
        (law.map fun q => ((q.2 : ℕ) : ℝ) * evalDist A (B * (q.1 : ℝ) / (m : ℝ)) S dist).sum =
        (law.map fun q =>
          (dist.map fun p =>
            ((p.2 * q.2 : ℕ) : ℝ) *
              min A (B * ((p.1 * q.1 : ℕ) : ℝ) / ((S * m : ℕ) : ℝ))).sum).sum := by
      congr 1
      refine List.map_congr_left fun q _ => ?_
      unfold evalDist
      rw [list_mul_sum]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      push_cast
      have harg : B * (q.1 : ℝ) / (m : ℝ) * (p.1 : ℝ) / (S : ℝ) =
          B * ((p.1 : ℝ) * (q.1 : ℝ)) / ((S : ℝ) * (m : ℝ)) := by ring
      rw [harg]
      ring
    have hswap : ∀ (l1 l2 : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ × ℕ → ℝ),
        (l1.map fun a => (l2.map fun b => f a b).sum).sum =
        (l2.map fun b => (l1.map fun a => f a b).sum).sum := by
      intro l1 l2 f
      induction l1 with
      | nil => simp
      | cons a rest ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        clear ih
        induction l2 with
        | nil => simp
        | cons b tl ih2 =>
          simp only [List.map_cons, List.sum_cons]
          linarith
    rw [hstep1, hswap]
  rw [heq]
  exact jensenStep128_sound hA hB hS hm hMc law dist

public lemma evalDist_singleton_unit {A B : ℝ} {S W : ℕ} (hS : 0 < S) :
    evalDist A B S [(S, W)] = (W : ℝ) * min A B := by
  unfold evalDist
  have hSpos : (S : ℝ) ≠ 0 := (Nat.cast_pos.mpr hS).ne'
  simp [mul_div_cancel_right₀ B hSpos]

public lemma evalDist_mono_B {A B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) (S : ℕ) (dist : List (ℕ × ℕ)) :
    evalDist A B₁ S dist ≤ evalDist A B₂ S dist := by
  unfold evalDist
  induction dist with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hterm : ((p.2 : ℕ) : ℝ) * min A (B₁ * (p.1 : ℝ) / (S : ℝ)) ≤
        ((p.2 : ℕ) : ℝ) * min A (B₂ * (p.1 : ℝ) / (S : ℝ)) := by
      gcongr
    linarith

@[expose] public def evalDistInt (N_num N_den S : ℕ) (dist : List (ℕ × ℕ)) : ℕ :=
  dist.foldl (fun acc p => acc + p.2 * min (N_den * S) (2 * N_num * p.1)) 0

public lemma evalDist_eq_evalDistInt (N_num N_den S : ℕ) (hden : 0 < N_den) (hS : 0 < S)
    (dist : List (ℕ × ℕ)) :
    evalDist ((1 : ℝ) / 2) ((N_num : ℝ) / (N_den : ℝ)) S dist =
      (evalDistInt N_num N_den S dist : ℝ) / ((2 * N_den * S : ℕ) : ℝ) := by
  have hdenR : (0 : ℝ) < (N_den : ℝ) := Nat.cast_pos.mpr hden
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have h2dS : (0 : ℝ) < ((2 * N_den * S : ℕ) : ℝ) := by positivity
  rw [eq_div_iff h2dS.ne']
  have hfold : ∀ (init : ℕ) (xs : List (ℕ × ℕ)),
      ((xs.foldl (fun acc p => acc + p.2 * min (N_den * S) (2 * N_num * p.1)) init : ℕ) : ℝ) =
        (init : ℝ) +
          (xs.map fun p => ((p.2 : ℕ) : ℝ) *
            min (((N_den * S : ℕ) : ℝ)) (((2 * N_num * p.1 : ℕ) : ℝ))).sum := by
    intro init xs
    induction xs generalizing init with
    | nil => simp
    | cons p rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      push_cast
      ring
  unfold evalDistInt evalDist
  rw [hfold 0 dist, Nat.cast_zero, zero_add, list_sum_mul]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  have hmul_min :
      ((p.2 : ℕ) : ℝ) * min ((1 : ℝ) / 2) ((N_num : ℝ) / (N_den : ℝ) * (p.1 : ℝ) / (S : ℝ)) *
        ((2 * N_den * S : ℕ) : ℝ) =
      ((p.2 : ℕ) : ℝ) *
        (min ((1 : ℝ) / 2) ((N_num : ℝ) / (N_den : ℝ) * (p.1 : ℝ) / (S : ℝ)) *
          ((2 * N_den * S : ℕ) : ℝ)) := by ring
  rw [hmul_min, min_mul_of_nonneg _ _ h2dS.le]
  congr 1
  congr 1
  · push_cast; ring
  · push_cast; field_simp [hdenR.ne', hSR.ne']

end RomanoffUpperBound
