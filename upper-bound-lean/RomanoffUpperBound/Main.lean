module

public import RomanoffUpperBound.Defs

import RomanoffUpperBound.ShardC1_0
import RomanoffUpperBound.ShardC1_1
import RomanoffUpperBound.ShardOth_0
import RomanoffUpperBound.ShardOth_1
import RomanoffUpperBound.ShardOth_2
import RomanoffUpperBound.ShardOth_3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


namespace RomanoffUpperBound

private def countTag (tag : ℕ) : ℕ :=
  (List.range 1365).foldl (fun acc n => if (classify1365 n).1 == tag then acc + 1 else acc) 0

private theorem tag_counts_cert :
    countTag 0 = 24 ∧ countTag 1 = 180 ∧ countTag 2 = 160 ∧
    countTag 3 = 36 ∧ countTag 4 = 36 ∧ countTag 5 = 929 := by
  decide +kernel

private theorem tag_card_eq (tag : ℕ) :
    ((Finset.univ : Finset (ZMod 1365)).filter (fun a₀ => (classify1365 a₀.val).1 = tag)).card =
      countTag tag := by
  have hbij : ((Finset.univ : Finset (ZMod 1365)).filter (fun a₀ => (classify1365 a₀.val).1 = tag)).card =
      ((Finset.range 1365).filter (fun n => (classify1365 n).1 = tag)).card := by
    refine Finset.card_bij (fun (a₀ : ZMod 1365) _ => a₀.val) ?_ ?_ ?_
    · intro a₀ ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at ha ⊢
      exact ⟨a₀.val_lt, ha⟩
    · intro a₁ _ a₂ _ h; exact ZMod.val_injective 1365 h
    · intro n hn; simp only [Finset.mem_filter, Finset.mem_range] at hn
      refine ⟨(n : ZMod 1365), ?_, ZMod.val_natCast_of_lt hn.1⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast_of_lt hn.1, hn.2]
  rw [hbij]
  have hfold : ∀ (k : ℕ) (init : ℕ),
      (List.range k).foldl (fun acc n => if (classify1365 n).1 == tag then acc + 1 else acc) init =
        init + ((Finset.range k).filter (fun n => (classify1365 n).1 = tag)).card := by
    intro k
    induction k with
    | zero => intro init; simp
    | succ r ih =>
      intro init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Finset.range_add_one, Finset.filter_insert, ih]
      by_cases h : (classify1365 r).1 = tag
      · simp only [h, beq_self_eq_true, ↓reduceIte, Finset.card_insert_of_notMem
          (by simp : r ∉ (Finset.range r).filter (fun n => (classify1365 n).1 = tag))]
        omega
      · have hf : ((classify1365 r).1 == tag) = false := beq_false_of_ne h
        simp only [hf, Bool.false_eq_true, h, ↓reduceIte]
  unfold countTag
  simpa using (hfold 1365 0).symm

private def DEN_BASE : ℕ := 1365 * (g4.prod * g3.prod * g5.prod) * 2 * K_DEN * S_SCALE * W_INIT
private def SUM_048 : ℕ := SUM_048_a + SUM_048_b
private def SUM_OTH : ℕ := SUM_oth_0 + SUM_oth_1 + SUM_oth_2 + SUM_oth_3
private def NUM_TOT : ℕ :=
  24 * SUM_0 + 180 * SUM_04 + 160 * SUM_048 + 72 * SUM_OTH +
    929 * (g4.prod * g3.prod * g5.prod) * K_DEN * S_SCALE * W_INIT

private theorem final_ineq_cert : NUM_TOT * 10000 < 4894 * DEN_BASE := by decide +kernel

private theorem tag_lt_6 (n : ℕ) : (classify1365 n).1 < 6 := by
  unfold classify1365
  dsimp only
  split_ifs <;> omega

private lemma liftedSum_congr_M {M₀ M M' T : ℕ} [NeZero M₀] [NeZero M] [NeZero M']
    (hMM' : M = M') (hdvd : M₀ ∣ M) (hdvd' : M₀ ∣ M') (a₀ : ZMod M₀) :
    liftedSum M₀ M T hdvd a₀ = liftedSum M₀ M' T hdvd' a₀ := by
  subst hMM'; rfl

private theorem liftedSum_inv_1365 {qs₁ : List ℕ} {M T : ℕ} [NeZero M]
    (hM : M = ([3, 5, 7, 13] ++ qs₁).prod)
    (hnd : ([3, 5, 7, 13] ++ qs₁).Nodup)
    (hp : ∀ q ∈ [3, 5, 7, 13] ++ qs₁, q.Prime ∧ Odd q)
    (hT : 0 < T)
    (hpow : (2 : ZMod M) ^ T = 1)
    (hdvd : 1365 ∣ M)
    (b : ZMod 1365) :
    let e0 : ZMod 1365 ≃ ZMod 1365 :=
      invZModProd [3, 5, 7, 13] coreQs_nodup (fun q hq => (coreQs_prime_odd q hq).1)
    liftedSum 1365 M T hdvd (e0 b) = liftedSum 1365 M T hdvd b := by
  intro e0
  subst hM
  exact liftedSum_inv (qs₀ := [3, 5, 7, 13]) (qs₁ := qs₁) hnd hp hT hpow b

public theorem romanoff_ub_4894 : RomanoffC45aUB.romanoffUpperDensity < (4894 : ℝ) / 10000 := by
  have hall1_nd : ([3, 5, 7, 13] ++ g4 ++ g3 ++ g5 ++ clusters1.flatMap Prod.snd).Nodup := allQs1_nodup
  have hall1_po : ∀ q ∈ [3, 5, 7, 13] ++ g4 ++ g3 ++ g5 ++ clusters1.flatMap Prod.snd, q.Prime ∧ Odd q :=
    allQs1_prime_odd
  have hK1_b :
      ([3, 5, 7, 13] ++ g4 ++ g3 ++ g5 ++ clusters1.flatMap Prod.snd).prod * 10000000000 * K_DEN ≤
        K1_NUM * 720 * (([3, 5, 7, 13] ++ g4 ++ g3 ++ g5 ++ clusters1.flatMap Prod.snd).map (fun q => q - 1)).prod *
          6931471803 := by
    have h := K1_bound_cert; unfold allQs1 at h; exact h
  have hall2_nd : ([3, 5, 7, 13] ++ g4 ++ g3 ++ g5 ++ clusters2.flatMap Prod.snd).Nodup := allQs2_nodup
  have hall2_po : ∀ q ∈ [3, 5, 7, 13] ++ g4 ++ g3 ++ g5 ++ clusters2.flatMap Prod.snd, q.Prime ∧ Odd q :=
    allQs2_prime_odd
  have hK2_b :
      ([3, 5, 7, 13] ++ g4 ++ g3 ++ g5 ++ clusters2.flatMap Prod.snd).prod * 10000000000 * K_DEN ≤
        K2_NUM * 720 * (([3, 5, 7, 13] ++ g4 ++ g3 ++ g5 ++ clusters2.flatMap Prod.snd).map (fun q => q - 1)).prod *
          6931471803 := by
    have h := K2_bound_cert; unfold allQs2 at h; exact h
  generalize hM1_def : allQs1.prod = M1
  generalize hM2_def : allQs2.prod = M2
  have hM1_pos : 0 < M1 := hM1_def ▸ prod_pos_of_forall_prime (fun q hq => (allQs1_prime_odd q hq).1)
  have hM2_pos : 0 < M2 := hM2_def ▸ prod_pos_of_forall_prime (fun q hq => (allQs2_prime_odd q hq).1)
  have : NeZero M1 := ⟨hM1_pos.ne'⟩
  have : NeZero M2 := ⟨hM2_pos.ne'⟩
  have : NeZero ([3, 5, 7, 13] ++ g4 ++ g3 ++ g5 ++ clusters1.flatMap Prod.snd).prod :=
    ⟨(prod_pos_of_forall_prime (fun q hq => (hall1_po q hq).1)).ne'⟩
  have : NeZero ([3, 5, 7, 13] ++ g4 ++ g3 ++ g5 ++ clusters2.flatMap Prod.snd).prod :=
    ⟨(prod_pos_of_forall_prime (fun q hq => (hall2_po q hq).1)).ne'⟩
  have hM1_eq : M1 = ([3, 5, 7, 13] ++ g4 ++ g3 ++ g5 ++ clusters1.flatMap Prod.snd).prod := hM1_def.symm
  have hM2_eq : M2 = ([3, 5, 7, 13] ++ g4 ++ g3 ++ g5 ++ clusters2.flatMap Prod.snd).prod := hM2_def.symm
  have hM1_odd : Odd M1 := hM1_def ▸ prod_odd_of_forall_odd (fun q hq => (allQs1_prime_odd q hq).2)
  have hM2_odd : Odd M2 := hM2_def ▸ prod_odd_of_forall_odd (fun q hq => (allQs2_prime_odd q hq).2)
  have hpow_T1 : (2 : ZMod M1) ^ (720 * clustersPer clusters1) = 1 := allQs1_pow_T1 hM1_def.symm
  have hpow_T2 : (2 : ZMod M2) ^ (720 * clustersPer clusters2) = 1 := allQs2_pow_T2 hM2_def.symm
  have hT1_pos : 0 < 720 * clustersPer clusters1 :=
    Nat.mul_pos (by omega) (prod_pos_of_forall_prime (fun m hm => by
      rcases List.mem_map.mp hm with ⟨c, hc, rfl⟩; exact (clusters1_valid c hc).1))
  have hT2_pos : 0 < 720 * clustersPer clusters2 :=
    Nat.mul_pos (by omega) (prod_pos_of_forall_prime (fun m hm => by
      rcases List.mem_map.mp hm with ⟨c, hc, rfl⟩; exact (clusters2_valid c hc).1))
  have hdvd1 : 1365 ∣ M1 := by
    have h1365 : ([3, 5, 7, 13] : List ℕ).prod = 1365 := by decide +kernel
    have hsp : M1 = ([3, 5, 7, 13] : List ℕ).prod * (g4 ++ g3 ++ g5 ++ clusters1.flatMap Prod.snd).prod := by
      rw [← hM1_def]; simp only [allQs1, List.append_assoc, List.prod_append]
    rw [hsp, h1365]; exact dvd_mul_right _ _
  have hdvd2 : 1365 ∣ M2 := by
    have h1365 : ([3, 5, 7, 13] : List ℕ).prod = 1365 := by decide +kernel
    have hsp : M2 = ([3, 5, 7, 13] : List ℕ).prod * (g4 ++ g3 ++ g5 ++ clusters2.flatMap Prod.snd).prod := by
      rw [← hM2_def]; simp only [allQs2, List.append_assoc, List.prod_append]
    rw [hsp, h1365]; exact dvd_mul_right _ _
  let valTag : ℕ → ℝ := fun t =>
    match t with
    | 0 => (SUM_0 : ℝ) / (DEN_BASE : ℝ)
    | 1 => (SUM_04 : ℝ) / (DEN_BASE : ℝ)
    | 2 => (SUM_048 : ℝ) / (DEN_BASE : ℝ)
    | 3 => (SUM_OTH : ℝ) / (DEN_BASE : ℝ)
    | 4 => (SUM_OTH : ℝ) / (DEN_BASE : ℝ)
    | _ => (1 : ℝ) / (2 * (1365 : ℝ))
  let B : ZMod 1365 → ℝ := fun a₀ => valTag (classify1365 a₀.val).1
  have hB : ∀ a₀ : ZMod 1365, ∀ ε > 0, ∀ᶠ (N : ℕ) in Filter.atTop,
      (classCount 1365 a₀ N : ℝ) ≤ (B a₀ + ε) * (N : ℝ) := by
    intro a₀ ε hε
    have hspec := classify1365_spec a₀
    set cl := classify1365 a₀.val
    set b : ZMod 1365 := (2 : ZMod 1365) ^ ((12 - cl.2) % 12) * a₀
    match hcl : cl.1 with
    | 0 =>
      have hb_spec := hspec.1 hcl
      have hl := liftedSum_canon_le_dotEval256 (g4 := g4) (g3 := g3) (g5 := g5) (cs := clusters1)
        (step := 4) (S := S_SCALE) (W := W_INIT) (K_num := K1_NUM) (K_den := K_DEN)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        hall1_nd hall1_po g4_pow48 g3_pow36 g5_pow60 clusters1_m_nodup clusters1_valid
        0 4 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        true false false ⟨fun _ => by decide +kernel, fun h => by simp at h, fun h => by simp at h⟩
        b (fun s hs => by rw [hb_spec s hs]; simp) hK1_b
      have hval : liftedSum 1365 M1 (720 * clustersPer clusters1) hdvd1 a₀ ≤ (SUM_0 : ℝ) / (DEN_BASE : ℝ) := by
        rw [← liftedSum_shift hdvd1 hM1_odd hT1_pos hpow_T1 ((12 - cl.2) % 12) a₀,
            liftedSum_congr_M hM1_eq hdvd1 _ b]
        refine hl.trans_eq ?_
        simp only [ite_true, Bool.false_eq_true, ite_false, p43_0_eq, p5_0_eq, runJensen1_eq, U1Tab_eq, dot_0_eq, DEN_BASE]
      filter_upwards [classCount_eventually_le_lifted hdvd1 hM1_odd hT1_pos hpow_T1 a₀ ε hε] with N hN
      rw [← liftedSum_def] at hN
      have hB0 : B a₀ = (SUM_0 : ℝ) / (DEN_BASE : ℝ) := by simp [B, valTag, cl, hcl]
      rw [hB0]; exact hN.trans (mul_le_mul_of_nonneg_right (add_le_add hval le_rfl) (Nat.cast_nonneg N))
    | 1 =>
      have hb_spec := hspec.2.1 hcl
      have hl := liftedSum_canon_le_dotEval256 (g4 := g4) (g3 := g3) (g5 := g5) (cs := clusters1)
        (step := 4) (S := S_SCALE) (W := W_INIT) (K_num := K1_NUM) (K_den := K_DEN)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        hall1_nd hall1_po g4_pow48 g3_pow36 g5_pow60 clusters1_m_nodup clusters1_valid
        0 4 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        true true false ⟨fun _ => by decide +kernel, fun _ => by decide +kernel, fun h => by simp at h⟩
        b (fun s hs => by rw [hb_spec s hs]; simp) hK1_b
      have hval : liftedSum 1365 M1 (720 * clustersPer clusters1) hdvd1 a₀ ≤ (SUM_04 : ℝ) / (DEN_BASE : ℝ) := by
        rw [← liftedSum_shift hdvd1 hM1_odd hT1_pos hpow_T1 ((12 - cl.2) % 12) a₀,
            liftedSum_congr_M hM1_eq hdvd1 _ b]
        refine hl.trans_eq ?_
        simp only [ite_true, Bool.false_eq_true, ite_false, p43_04_eq, p5_04_eq, runJensen1_eq, U1Tab_eq, dot_04_eq, DEN_BASE]
      filter_upwards [classCount_eventually_le_lifted hdvd1 hM1_odd hT1_pos hpow_T1 a₀ ε hε] with N hN
      rw [← liftedSum_def] at hN
      have hB1 : B a₀ = (SUM_04 : ℝ) / (DEN_BASE : ℝ) := by simp [B, valTag, cl, hcl]
      rw [hB1]; exact hN.trans (mul_le_mul_of_nonneg_right (add_le_add hval le_rfl) (Nat.cast_nonneg N))
    | 2 =>
      have hb_spec := hspec.2.2.1 hcl
      have hl := liftedSum_canon_le_dotEval256 (g4 := g4) (g3 := g3) (g5 := g5) (cs := clusters1)
        (step := 4) (S := S_SCALE) (W := W_INIT) (K_num := K1_NUM) (K_den := K_DEN)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        hall1_nd hall1_po g4_pow48 g3_pow36 g5_pow60 clusters1_m_nodup clusters1_valid
        0 4 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        true true true ⟨fun _ => by decide +kernel, fun _ => by decide +kernel, fun _ => by decide +kernel⟩
        b (fun s hs => by rw [hb_spec s hs]; simp) hK1_b
      have hval : liftedSum 1365 M1 (720 * clustersPer clusters1) hdvd1 a₀ ≤ (SUM_048 : ℝ) / (DEN_BASE : ℝ) := by
        rw [← liftedSum_shift hdvd1 hM1_odd hT1_pos hpow_T1 ((12 - cl.2) % 12) a₀,
            liftedSum_congr_M hM1_eq hdvd1 _ b]
        refine hl.trans_eq ?_
        simp only [ite_true, p43_048_eq, p5_048_eq, runJensen1_eq, U1Tab_eq, dotEval256_append,
          dot_048_a_eq, dot_048_b_eq, SUM_048, DEN_BASE]
      filter_upwards [classCount_eventually_le_lifted hdvd1 hM1_odd hT1_pos hpow_T1 a₀ ε hε] with N hN
      rw [← liftedSum_def] at hN
      have hB2 : B a₀ = (SUM_048 : ℝ) / (DEN_BASE : ℝ) := by simp [B, valTag, cl, hcl]
      rw [hB2]; exact hN.trans (mul_le_mul_of_nonneg_right (add_le_add hval le_rfl) (Nat.cast_nonneg N))
    | 3 =>
      have hb_spec := hspec.2.2.2.1 hcl
      have hl := liftedSum_canon_le_dotEval256 (g4 := g4) (g3 := g3) (g5 := g5) (cs := clusters2)
        (step := 2) (S := S_SCALE) (W := W_INIT) (K_num := K2_NUM) (K_den := K_DEN)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        hall2_nd hall2_po g4_pow48 g3_pow36 g5_pow60 clusters2_m_nodup clusters2_valid
        0 2 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        true true true ⟨fun _ => by decide +kernel, fun _ => by decide +kernel, fun _ => by decide +kernel⟩
        b (fun s hs => by rw [hb_spec s hs]; simp) hK2_b
      have hval : liftedSum 1365 M2 (720 * clustersPer clusters2) hdvd2 a₀ ≤ (SUM_OTH : ℝ) / (DEN_BASE : ℝ) := by
        rw [← liftedSum_shift hdvd2 hM2_odd hT2_pos hpow_T2 ((12 - cl.2) % 12) a₀,
            liftedSum_congr_M hM2_eq hdvd2 _ b]
        refine hl.trans_eq ?_
        simp only [ite_true, p43_oth_eq, p5_oth_eq, runJensen2_eq, U2Tab_eq, dotEval256_append,
          dot_oth_0_eq, dot_oth_1_eq, dot_oth_2_eq, dot_oth_3_eq, SUM_OTH, DEN_BASE]
      filter_upwards [classCount_eventually_le_lifted hdvd2 hM2_odd hT2_pos hpow_T2 a₀ ε hε] with N hN
      rw [← liftedSum_def] at hN
      have hB3 : B a₀ = (SUM_OTH : ℝ) / (DEN_BASE : ℝ) := by simp [B, valTag, cl, hcl]
      rw [hB3]; exact hN.trans (mul_le_mul_of_nonneg_right (add_le_add hval le_rfl) (Nat.cast_nonneg N))
    | 4 =>
      have hb_spec := hspec.2.2.2.2 hcl
      let qs₁ := g4 ++ g3 ++ g5 ++ clusters2.flatMap Prod.snd
      have hall2_eq : ([3, 5, 7, 13] ++ qs₁) = allQs2 := by simp [qs₁, allQs2, List.append_assoc]
      let e0 : ZMod 1365 ≃ ZMod 1365 :=
        invZModProd [3, 5, 7, 13] coreQs_nodup (fun q hq => (coreQs_prime_odd q hq).1)
      let d : ZMod 1365 := (2 : ZMod 1365) ^ 6 * (e0 b)
      have hd_spec : ∀ s < 12, IsUnit (d - (2 : ZMod 1365) ^ s) ↔ s = 0 ∨ s = 2 ∨ s = 6 :=
        tag4_reflect_shift_spec coreQs_nodup coreQs_prime_odd b hb_spec
      have hl := liftedSum_canon_le_dotEval256 (g4 := g4) (g3 := g3) (g5 := g5) (cs := clusters2)
        (step := 2) (S := S_SCALE) (W := W_INIT) (K_num := K2_NUM) (K_den := K_DEN)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        hall2_nd hall2_po g4_pow48 g3_pow36 g5_pow60 clusters2_m_nodup clusters2_valid
        0 2 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        true true true ⟨fun _ => by decide +kernel, fun _ => by decide +kernel, fun _ => by decide +kernel⟩
        d (fun s hs => by rw [hd_spec s hs]; simp) hK2_b
      have hinv_eq :
          liftedSum 1365 M2 (720 * clustersPer clusters2) hdvd2 (e0 b) =
            liftedSum 1365 M2 (720 * clustersPer clusters2) hdvd2 b := by
        have hM2_qs : M2 = ([3, 5, 7, 13] ++ qs₁).prod := by rw [← hM2_def, hall2_eq]
        have hnd' : ([3, 5, 7, 13] ++ qs₁).Nodup := hall2_eq ▸ allQs2_nodup
        have hp' : ∀ q ∈ [3, 5, 7, 13] ++ qs₁, q.Prime ∧ Odd q := hall2_eq ▸ allQs2_prime_odd
        exact liftedSum_inv_1365 hM2_qs hnd' hp' hT2_pos hpow_T2 hdvd2 b
      have hval : liftedSum 1365 M2 (720 * clustersPer clusters2) hdvd2 a₀ ≤ (SUM_OTH : ℝ) / (DEN_BASE : ℝ) := by
        rw [← liftedSum_shift hdvd2 hM2_odd hT2_pos hpow_T2 ((12 - cl.2) % 12) a₀,
            ← hinv_eq,
            ← liftedSum_shift hdvd2 hM2_odd hT2_pos hpow_T2 6 (e0 b),
            liftedSum_congr_M hM2_eq hdvd2 _ d]
        refine hl.trans_eq ?_
        simp only [ite_true, p43_oth_eq, p5_oth_eq, runJensen2_eq, U2Tab_eq, dotEval256_append,
          dot_oth_0_eq, dot_oth_1_eq, dot_oth_2_eq, dot_oth_3_eq, SUM_OTH, DEN_BASE]
      filter_upwards [classCount_eventually_le_lifted hdvd2 hM2_odd hT2_pos hpow_T2 a₀ ε hε] with N hN
      rw [← liftedSum_def] at hN
      have hB4 : B a₀ = (SUM_OTH : ℝ) / (DEN_BASE : ℝ) := by simp [B, valTag, cl, hcl]
      rw [hB4]; exact hN.trans (mul_le_mul_of_nonneg_right (add_le_add hval le_rfl) (Nat.cast_nonneg N))
    | _ + 5 =>
      have hB5 : B a₀ = (1 : ℝ) / (2 * (1365 : ℝ)) := by simp [B, valTag, cl, hcl]
      rw [hB5]
      exact classCount_eventually_le_trivial (M := 1365) (by exact ⟨682, by omega⟩) a₀ ε hε
  have hdens := romanoffUpperDensity_le_of_partition B hB
  have hsum_B : ∑ a₀ : ZMod 1365, B a₀ = (NUM_TOT : ℝ) / (DEN_BASE : ℝ) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (ZMod 1365))) (t := Finset.range 6)
      (g := fun a₀ : ZMod 1365 => (classify1365 a₀.val).1) (f := B)
      (fun a₀ _ => Finset.mem_range.mpr (tag_lt_6 a₀.val))
    rw [← hfib]
    have hconst : ∀ tag ∈ Finset.range 6,
        ∑ a₀ ∈ (Finset.univ : Finset (ZMod 1365)).filter (fun a₀ => (classify1365 a₀.val).1 = tag), B a₀ =
        (countTag tag : ℝ) * valTag tag := by
      intro tag _
      have heq : ∀ a₀ ∈ (Finset.univ : Finset (ZMod 1365)).filter (fun a₀ => (classify1365 a₀.val).1 = tag),
          B a₀ = valTag tag := by
        intro a₀ ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        simp only [B, ha]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, tag_card_eq]
    rw [Finset.sum_congr rfl hconst]
    have hrange6 : Finset.range 6 = {0, 1, 2, 3, 4, 5} := by decide +kernel
    rw [hrange6]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
      tag_counts_cert, valTag]
    have hden_pos : (0 : ℝ) < (DEN_BASE : ℝ) := by
      have : 0 < DEN_BASE := by decide +kernel
      exact Nat.cast_pos.mpr this
    have hden_eq : (DEN_BASE : ℝ) = (2 * (1365 : ℝ)) * (((g4.prod * g3.prod * g5.prod) * K_DEN * S_SCALE * W_INIT : ℕ) : ℝ) := by
      simp only [DEN_BASE]; push_cast; ring
    have hnum_eq : (NUM_TOT : ℝ) =
        24 * (SUM_0 : ℝ) + 180 * (SUM_04 : ℝ) + 160 * (SUM_048 : ℝ) + 72 * (SUM_OTH : ℝ) +
          929 * (((g4.prod * g3.prod * g5.prod) * K_DEN * S_SCALE * W_INIT : ℕ) : ℝ) := by
      simp only [NUM_TOT]; push_cast; ring
    rw [hnum_eq]
    have hfac_ne : (((g4.prod * g3.prod * g5.prod) * K_DEN * S_SCALE * W_INIT : ℕ) : ℝ) ≠ 0 := by
      have : 0 < (g4.prod * g3.prod * g5.prod) * K_DEN * S_SCALE * W_INIT := by decide +kernel
      exact (Nat.cast_pos.mpr this).ne'
    have htriv : (929 : ℝ) * ((1 : ℝ) / (2 * (1365 : ℝ))) =
        929 * (((g4.prod * g3.prod * g5.prod) * K_DEN * S_SCALE * W_INIT : ℕ) : ℝ) / (DEN_BASE : ℝ) := by
      rw [hden_eq]; field_simp [hfac_ne]
    simp only [Nat.cast_ofNat]
    rw [htriv]
    ring
  rw [hsum_B] at hdens
  have hden_pos : (0 : ℝ) < (DEN_BASE : ℝ) := by
    have : 0 < DEN_BASE := by decide +kernel
    exact Nat.cast_pos.mpr this
  have hlt : (NUM_TOT : ℝ) / (DEN_BASE : ℝ) < (4894 : ℝ) / 10000 := by
    rw [div_lt_div_iff₀ hden_pos (by positivity)]
    exact_mod_cast final_ineq_cert
  exact lt_of_le_of_lt hdens hlt

end RomanoffUpperBound
