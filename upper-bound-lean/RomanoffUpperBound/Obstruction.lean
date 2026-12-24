module

public import RomanoffUpperBound.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import RomanoffUpperBound.PNTInAP_Newman
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


namespace RomanoffUpperBound

open Filter Topology

public noncomputable def survCount (M T : ℕ) (a : ZMod M) : ℕ :=
  letI := Classical.decPred (fun r : ℕ => IsUnit (a - (2 : ZMod M) ^ r))
  ((Finset.range T).filter (fun r => IsUnit (a - (2 : ZMod M) ^ r))).card

public theorem survCount_def (M T : ℕ) (a : ZMod M) :
    survCount M T a =
      letI := Classical.decPred (fun r : ℕ => IsUnit (a - (2 : ZMod M) ^ r))
      ((Finset.range T).filter (fun r => IsUnit (a - (2 : ZMod M) ^ r))).card := by rfl

public noncomputable def classCount (M : ℕ) (a : ZMod M) (N : ℕ) : ℕ :=
  letI := Classical.decPred (fun n : ℕ => RomanoffC45aUB.IsRomanoff n ∧ (n : ZMod M) = a)
  ((Finset.Icc 1 N).filter (fun n => RomanoffC45aUB.IsRomanoff n ∧ (n : ZMod M) = a)).card

public lemma classCount_le_trivial {M : ℕ} [NeZero M] (hModd : Odd M) (a : ZMod M) (N : ℕ) :
    classCount M a N ≤ N / (2 * M) + 1 := by
  classical
  unfold classCount
  set S := (Finset.Icc 1 N).filter (fun n => RomanoffC45aUB.IsRomanoff n ∧ (n : ZMod M) = a)
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have h2Mpos : 0 < 2 * M := by omega
  have hcop : Nat.Coprime 2 M := by
    rcases hModd with ⟨k, rfl⟩
    exact Nat.coprime_two_left.mpr (by exact ⟨k, rfl⟩)
  have hmaps : Set.MapsTo (fun n : ℕ => n / (2 * M)) (S : Set ℕ)
      (Finset.range (N / (2 * M) + 1) : Set ℕ) := by
    intro n hn
    simp only [Finset.mem_coe, Finset.mem_range, S, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2)
  have hinj : Set.InjOn (fun n : ℕ => n / (2 * M)) (S : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ hdiv
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
    have heq_of_le : ∀ {x y : ℕ}, x ≤ y → Odd x → Odd y →
        (x : ZMod M) = a → (y : ZMod M) = a → x / (2 * M) = y / (2 * M) → x = y := by
      intro x y hxy hx hy hxa hya hq
      have h2dvd : 2 ∣ (y - x) := by
        rcases hx with ⟨k1, rfl⟩
        rcases hy with ⟨k2, rfl⟩
        refine ⟨k2 - k1, ?_⟩
        omega
      have hMdvd : M ∣ (y - x) := by
        have hmod : x % M = y % M := by
          have hx' : (x % M) = a.val := by rw [← ZMod.val_natCast, hxa]
          have hy' : (y % M) = a.val := by rw [← ZMod.val_natCast, hya]
          exact hx'.trans hy'.symm
        exact (Nat.modEq_iff_dvd' hxy).mp hmod
      have h2Mdvd : 2 * M ∣ (y - x) := hcop.mul_dvd_of_dvd_of_dvd h2dvd hMdvd
      have hlt : y - x < 2 * M := by
        have hx1 := Nat.div_add_mod x (2 * M)
        have hy1 := Nat.div_add_mod y (2 * M)
        rw [hq] at hx1
        have hx2 := Nat.mod_lt x h2Mpos
        have hy2 := Nat.mod_lt y h2Mpos
        omega
      have hzero : y - x = 0 := Nat.eq_zero_of_dvd_of_lt h2Mdvd hlt
      omega
    rcases le_total n₁ n₂ with hle | hle
    · exact heq_of_le hle hn₁.2.1.1 hn₂.2.1.1 hn₁.2.2 hn₂.2.2 hdiv
    · exact (heq_of_le hle hn₂.2.1.1 hn₁.2.1.1 hn₂.2.2 hn₁.2.2 hdiv.symm).symm
  have hle := Finset.card_le_card_of_injOn (fun n => n / (2 * M)) hmaps hinj
  rw [Finset.card_range] at hle
  refine le_trans (le_of_eq ?_) hle
  congr 1
  exact Finset.filter_congr_decidable _ _ _

public lemma classCount_eventually_le_trivial {M : ℕ} [NeZero M] (hModd : Odd M) (a : ZMod M) :
    ∀ ε > 0, ∀ᶠ (N : ℕ) in atTop,
      (classCount M a N : ℝ) ≤ ((1 : ℝ) / (2 * (M : ℝ)) + ε) * (N : ℝ) := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
  refine eventually_atTop.mpr ⟨max 1 N₀, fun N hN => ?_⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hNge : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr ((le_max_right 1 N₀).trans hN)
  have h1 : (1 : ℝ) ≤ ε * (N : ℝ) := by
    have h2 : 1 / ε < (N : ℝ) := lt_of_lt_of_le hN₀ hNge
    have h3 := (div_lt_iff₀ hε).mp h2
    linarith
  have htriv : (classCount M a N : ℝ) ≤ (N / (2 * M) : ℕ) + 1 := by
    exact_mod_cast classCount_le_trivial hModd a N
  have hdiv : ((N / (2 * M) : ℕ) : ℝ) ≤ (N : ℝ) / (2 * (M : ℝ)) := by
    have hmul : (N / (2 * M)) * (2 * M) ≤ N := Nat.div_mul_le_self N (2 * M)
    have hmulR : ((N / (2 * M) : ℕ) : ℝ) * (2 * (M : ℝ)) ≤ (N : ℝ) := by exact_mod_cast hmul
    exact (le_div_iff₀ (by positivity)).mpr hmulR
  calc (classCount M a N : ℝ)
      ≤ ((N / (2 * M) : ℕ) : ℝ) + 1 := htriv
    _ ≤ (N : ℝ) / (2 * (M : ℝ)) + ε * (N : ℝ) := add_le_add hdiv h1
    _ = ((1 : ℝ) / (2 * (M : ℝ)) + ε) * (N : ℝ) := by ring

private lemma card_filter_mod_le (K T r : ℕ) :
    ((Finset.range (K + 1)).filter (fun k => k % T = r)).card ≤ K / T + 1 := by
  have hmaps : Set.MapsTo (fun k : ℕ => k / T)
      (((Finset.range (K + 1)).filter (fun k => k % T = r)) : Set ℕ)
      (Finset.range (K / T + 1) : Set ℕ) := by
    intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.lt_succ_iff.mp hk.1))
  have hinj : Set.InjOn (fun k : ℕ => k / T)
      (((Finset.range (K + 1)).filter (fun k => k % T = r)) : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ hdiv
    simp only [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
    dsimp only at hdiv
    have h1 := Nat.div_add_mod k₁ T
    have h2 := Nat.div_add_mod k₂ T
    rw [hdiv] at h1
    omega
  simpa using Finset.card_le_card_of_injOn (fun k => k / T) hmaps hinj

public lemma classCount_eventually_le_pnt {M T : ℕ} [NeZero M]
    (hT : 0 < T) (hpow : (2 : ZMod M) ^ T = 1) (a : ZMod M) :
    ∀ ε > 0, ∀ᶠ (N : ℕ) in atTop,
      (classCount M a N : ℝ) ≤
        ((survCount M T a : ℝ) / ((T : ℝ) * (M.totient : ℝ) * Real.log 2) + ε) * (N : ℝ) := by
  classical
  intro ε hε
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let F : Finset ℕ := (Finset.range T).filter (fun r => IsUnit (a - (2 : ZMod M) ^ r))
  have hF_card : F.card = survCount M T a := by
    unfold survCount
    convert rfl
  let ε₁ : ℝ := ε * (T : ℝ) * Real.log 2 / (3 * ((F.card : ℝ) + 1))
  have hε₁_pos : 0 < ε₁ := by positivity
  have hpnt_all : ∀ᶠ (N : ℕ) in atTop, ∀ r ∈ F,
      (((Finset.range (N + 1)).filter
        (fun p : ℕ => p.Prime ∧ (p : ZMod M) = a - (2 : ZMod M) ^ r)).card : ℝ)
        ≤ ((M.totient : ℝ)⁻¹ + ε₁) * ((N : ℝ) / Real.log (N : ℝ)) := by
    rw [Filter.eventually_all_finset]
    intro r hr
    have hunit : IsUnit (a - (2 : ZMod M) ^ r) := (Finset.mem_filter.mp hr).2
    exact primeCounting_ap_limsup_le hunit ε₁ hε₁_pos
  have hlog_div_N : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  have hbad_small : ∀ᶠ (N : ℕ) in atTop,
      ((M : ℝ) + 1) * (Real.log (N : ℝ) / Real.log 2 + 1) ≤ (ε / 3) * (N : ℝ) := by
    have ht : Tendsto (fun x : ℝ =>
        ((M : ℝ) + 1) * ((Real.log x / x) / Real.log 2 + x⁻¹)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => (Real.log x / x) / Real.log 2 + x⁻¹) atTop (𝓝 (0 / Real.log 2 + 0)) :=
        (hlog_div_N.div_const (Real.log 2)).add tendsto_inv_atTop_zero
      simpa using h1.const_mul ((M : ℝ) + 1)
    have h1 : ∀ᶠ (N : ℕ) in atTop,
        ((M : ℝ) + 1) * ((Real.log (N : ℝ) / (N : ℝ)) / Real.log 2 + (N : ℝ)⁻¹) < ε / 3 :=
      tendsto_natCast_atTop_atTop.eventually ((tendsto_order.mp ht).2 (ε / 3) (by positivity))
    filter_upwards [h1, eventually_ge_atTop 1] with N hN hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hmul := mul_le_mul_of_nonneg_right hN.le hNpos.le
    calc ((M : ℝ) + 1) * (Real.log (N : ℝ) / Real.log 2 + 1)
        = ((M : ℝ) + 1) * ((Real.log (N : ℝ) / (N : ℝ)) / Real.log 2 + (N : ℝ)⁻¹) * (N : ℝ) := by
            field_simp [hNpos.ne', hlog2_pos.ne']
      _ ≤ (ε / 3) * (N : ℝ) := hmul
  have htail_small : ∀ᶠ (N : ℕ) in atTop,
      (F.card : ℝ) * (((M.totient : ℝ)⁻¹ + ε₁) / Real.log (N : ℝ)) ≤ ε / 3 := by
    have ht : Tendsto (fun x : ℝ =>
        (F.card : ℝ) * (((M.totient : ℝ)⁻¹ + ε₁) * (Real.log x)⁻¹)) atTop (𝓝 0) := by
      have h1 := tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
      simpa using (h1.const_mul ((M.totient : ℝ)⁻¹ + ε₁)).const_mul (F.card : ℝ)
    have h1 : ∀ᶠ (N : ℕ) in atTop,
        (F.card : ℝ) * (((M.totient : ℝ)⁻¹ + ε₁) * (Real.log (N : ℝ))⁻¹) < ε / 3 :=
      tendsto_natCast_atTop_atTop.eventually ((tendsto_order.mp ht).2 (ε / 3) (by positivity))
    filter_upwards [h1] with N hN
    simpa [div_eq_mul_inv] using hN.le
  filter_upwards [hpnt_all, hbad_small, htail_small, eventually_ge_atTop 2] with
    N hNpnt hNbad hNtail hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN2
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hNgt1
  set K : ℕ := Nat.log 2 N
  have hK_le : (K : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
    have h2K : 2 ^ K ≤ N := Nat.pow_log_le_self 2 (by omega)
    have h2KR : (2 : ℝ) ^ K ≤ (N : ℝ) := by exact_mod_cast h2K
    have hlog := Real.log_le_log (by positivity) h2KR
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ hlog2_pos).mpr hlog
  set S := (Finset.Icc 1 N).filter (fun n => RomanoffC45aUB.IsRomanoff n ∧ (n : ZMod M) = a)
  let S_bad : Finset ℕ :=
    ((Finset.range (M + 1)) ×ˢ (Finset.range (K + 1))).image (fun pk => pk.1 + 2 ^ pk.2)
  let S_r : ℕ → Finset ℕ := fun r =>
    (((Finset.range (K + 1)).filter (fun k => k % T = r)) ×ˢ
      ((Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ZMod M) = a - (2 : ZMod M) ^ r))).image
      (fun kp => kp.2 + 2 ^ kp.1)
  have hcover : S ⊆ S_bad ∪ F.biUnion S_r := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn.2.1.2 with ⟨p, k, hp, rfl⟩
    have hpN : p ≤ N := by
      have : 0 < 2 ^ k := by positivity
      omega
    have hkK : k ≤ K := Nat.le_log_of_pow_le one_lt_two (by omega)
    by_cases hpM : p ≤ M
    · refine Finset.mem_union_left _ ?_
      simp only [S_bad, Finset.mem_image, Finset.mem_product, Finset.mem_range]
      exact ⟨(p, k), ⟨Nat.lt_succ_of_le hpM, Nat.lt_succ_of_le hkK⟩, rfl⟩
    · refine Finset.mem_union_right _ ?_
      have hcop : Nat.Coprime p M := by
        rw [hp.coprime_iff_not_dvd]
        intro hdvd
        exact hpM (Nat.le_of_dvd hMpos hdvd)
      have hpUnit : IsUnit (p : ZMod M) := (ZMod.isUnit_iff_coprime p M).mpr hcop
      let r : ℕ := k % T
      have hrT : r < T := Nat.mod_lt k hT
      have h2k : (2 : ZMod M) ^ k = (2 : ZMod M) ^ r := by
        conv_lhs => rw [← Nat.div_add_mod k T]
        rw [pow_add, pow_mul, hpow, one_pow, one_mul]
      have hp_res : (p : ZMod M) = a - (2 : ZMod M) ^ r := by
        have hadd : (p : ZMod M) + (2 : ZMod M) ^ r = a := by
          rw [← h2k]
          simpa using hn.2.2
        exact eq_sub_of_add_eq hadd
      have hrF : r ∈ F := by
        simp only [F, Finset.mem_filter, Finset.mem_range]
        exact ⟨hrT, hp_res ▸ hpUnit⟩
      rw [Finset.mem_biUnion]
      refine ⟨r, hrF, ?_⟩
      simp only [S_r, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_range]
      exact ⟨(k, p), ⟨⟨Nat.lt_succ_of_le hkK, rfl⟩, ⟨Nat.lt_succ_of_le hpN, hp, hp_res⟩⟩, rfl⟩
  have hcard_nat : S.card ≤ S_bad.card + ∑ r ∈ F, (S_r r).card :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hbad_card : (S_bad.card : ℝ) ≤ ((M : ℝ) + 1) * (Real.log (N : ℝ) / Real.log 2 + 1) := by
    have h1 : S_bad.card ≤ (M + 1) * (K + 1) := by
      calc S_bad.card
          ≤ ((Finset.range (M + 1)) ×ˢ (Finset.range (K + 1))).card := Finset.card_image_le
        _ = (M + 1) * (K + 1) := by simp
    calc (S_bad.card : ℝ)
        ≤ ((M : ℝ) + 1) * ((K : ℝ) + 1) := by exact_mod_cast h1
      _ ≤ ((M : ℝ) + 1) * (Real.log (N : ℝ) / Real.log 2 + 1) := by gcongr
  have hSr_bound : ∀ r ∈ F,
      ((S_r r).card : ℝ) ≤
        ((Real.log (N : ℝ) / ((T : ℝ) * Real.log 2) + 1) *
          (((M.totient : ℝ)⁻¹ + ε₁) * ((N : ℝ) / Real.log (N : ℝ)))) := by
    intro r hr
    have h1 : (S_r r).card ≤
        ((Finset.range (K + 1)).filter (fun k => k % T = r)).card *
        ((Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ZMod M) = a - (2 : ZMod M) ^ r)).card := by
      calc (S_r r).card
          ≤ (((Finset.range (K + 1)).filter (fun k => k % T = r)) ×ˢ
              ((Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ZMod M) = a - (2 : ZMod M) ^ r))).card :=
            Finset.card_image_le
        _ = _ := Finset.card_product _ _
    have hk_card : (((Finset.range (K + 1)).filter (fun k => k % T = r)).card : ℝ) ≤
        Real.log (N : ℝ) / ((T : ℝ) * Real.log 2) + 1 := by
      have hc1 : (((Finset.range (K + 1)).filter (fun k => k % T = r)).card : ℝ) ≤
          ((K / T : ℕ) : ℝ) + 1 := by exact_mod_cast card_filter_mod_le K T r
      have hc2 : ((K / T : ℕ) : ℝ) ≤ (K : ℝ) / (T : ℝ) := by
        have hmul : (K / T) * T ≤ K := Nat.div_mul_le_self K T
        exact (le_div_iff₀ hTpos).mpr (by exact_mod_cast hmul)
      calc (((Finset.range (K + 1)).filter (fun k => k % T = r)).card : ℝ)
          ≤ (K : ℝ) / (T : ℝ) + 1 := by linarith
        _ ≤ (Real.log (N : ℝ) / Real.log 2) / (T : ℝ) + 1 := by gcongr
        _ = Real.log (N : ℝ) / ((T : ℝ) * Real.log 2) + 1 := by ring
    calc ((S_r r).card : ℝ)
        ≤ (((Finset.range (K + 1)).filter (fun k => k % T = r)).card : ℝ) *
          (((Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ZMod M) = a - (2 : ZMod M) ^ r)).card : ℝ) := by
          exact_mod_cast h1
      _ ≤ (Real.log (N : ℝ) / ((T : ℝ) * Real.log 2) + 1) *
          (((M.totient : ℝ)⁻¹ + ε₁) * ((N : ℝ) / Real.log (N : ℝ))) :=
          mul_le_mul hk_card (hNpnt r hr) (by positivity) (by positivity)
  have hsum_Sr :
      (∑ r ∈ F, ((S_r r).card : ℝ)) ≤
        (F.card : ℝ) * (((M.totient : ℝ)⁻¹ + ε₁) / ((T : ℝ) * Real.log 2)) * (N : ℝ) +
        (F.card : ℝ) * (((M.totient : ℝ)⁻¹ + ε₁) / Real.log (N : ℝ)) * (N : ℝ) := by
    have h1 := Finset.sum_le_sum hSr_bound
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    refine h1.trans_eq ?_
    field_simp [hTpos.ne', hlog2_pos.ne', hlogN_pos.ne']
  have hε1_bound : (F.card : ℝ) * (ε₁ / ((T : ℝ) * Real.log 2)) ≤ ε / 3 := by
    simp only [ε₁]
    have hden_pos : (0 : ℝ) < (F.card : ℝ) + 1 := by positivity
    have hle1 : (F.card : ℝ) / ((F.card : ℝ) + 1) ≤ 1 :=
      (div_le_one hden_pos).mpr (by linarith)
    calc (F.card : ℝ) * (ε * (T : ℝ) * Real.log 2 / (3 * ((F.card : ℝ) + 1)) / ((T : ℝ) * Real.log 2))
        = (ε / 3) * ((F.card : ℝ) / ((F.card : ℝ) + 1)) := by
            field_simp [hTpos.ne', hlog2_pos.ne', hden_pos.ne']
      _ ≤ (ε / 3) * 1 := by gcongr
      _ = ε / 3 := mul_one _
  have hclass_eq : classCount M a N = S.card := by
    unfold classCount
    convert rfl
  rw [hclass_eq, ← hF_card]
  have hcast : (S.card : ℝ) ≤ (S_bad.card : ℝ) + ∑ r ∈ F, ((S_r r).card : ℝ) := by
    exact_mod_cast hcard_nat
  calc (S.card : ℝ)
      ≤ (S_bad.card : ℝ) + ∑ r ∈ F, ((S_r r).card : ℝ) := hcast
    _ ≤ (ε / 3) * (N : ℝ) +
        ((F.card : ℝ) * (((M.totient : ℝ)⁻¹ + ε₁) / ((T : ℝ) * Real.log 2)) * (N : ℝ) +
         (F.card : ℝ) * (((M.totient : ℝ)⁻¹ + ε₁) / Real.log (N : ℝ)) * (N : ℝ)) :=
        add_le_add (hbad_card.trans hNbad) hsum_Sr
    _ ≤ (ε / 3) * (N : ℝ) +
        ((F.card : ℝ) / ((T : ℝ) * (M.totient : ℝ) * Real.log 2) * (N : ℝ) +
         (ε / 3) * (N : ℝ) + (ε / 3) * (N : ℝ)) := by
        have hmain_split :
            (F.card : ℝ) * (((M.totient : ℝ)⁻¹ + ε₁) / ((T : ℝ) * Real.log 2)) * (N : ℝ) =
              (F.card : ℝ) / ((T : ℝ) * (M.totient : ℝ) * Real.log 2) * (N : ℝ) +
              ((F.card : ℝ) * (ε₁ / ((T : ℝ) * Real.log 2))) * (N : ℝ) := by
          field_simp [hTpos.ne', hlog2_pos.ne']
        rw [hmain_split]
        have h_a : ((F.card : ℝ) * (ε₁ / ((T : ℝ) * Real.log 2))) * (N : ℝ) ≤ (ε / 3) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hε1_bound hNpos.le
        have h_b : (F.card : ℝ) * (((M.totient : ℝ)⁻¹ + ε₁) / Real.log (N : ℝ)) * (N : ℝ) ≤
            (ε / 3) * (N : ℝ) := mul_le_mul_of_nonneg_right hNtail hNpos.le
        linarith
    _ = ((F.card : ℝ) / ((T : ℝ) * (M.totient : ℝ) * Real.log 2) + ε) * (N : ℝ) := by ring

public lemma classCount_eventually_le_min {M T : ℕ} [NeZero M]
    (hModd : Odd M) (hT : 0 < T) (hpow : (2 : ZMod M) ^ T = 1) (a : ZMod M) :
    ∀ ε > 0, ∀ᶠ (N : ℕ) in atTop,
      (classCount M a N : ℝ) ≤
        (min ((1 : ℝ) / (2 * (M : ℝ)))
             ((survCount M T a : ℝ) / ((T : ℝ) * (M.totient : ℝ) * Real.log 2)) + ε) * (N : ℝ) := by
  intro ε hε
  filter_upwards [classCount_eventually_le_trivial hModd a ε hε,
    classCount_eventually_le_pnt hT hpow a ε hε] with N h1 h2
  rw [min_add, min_mul_of_nonneg _ _ (Nat.cast_nonneg N)]
  exact le_min h1 h2

public lemma classCount_split_of_dvd {M₀ M : ℕ} [NeZero M₀] [NeZero M] (hdvd : M₀ ∣ M)
    (a₀ : ZMod M₀) (N : ℕ) :
    classCount M₀ a₀ N =
      ∑ a ∈ (Finset.univ : Finset (ZMod M)).filter (fun a => ZMod.castHom hdvd (ZMod M₀) a = a₀),
        classCount M a N := by
  classical
  unfold classCount
  set S₀ := (Finset.Icc 1 N).filter (fun n => RomanoffC45aUB.IsRomanoff n ∧ (n : ZMod M₀) = a₀)
  set A := (Finset.univ : Finset (ZMod M)).filter (fun a => ZMod.castHom hdvd (ZMod M₀) a = a₀)
  have hpart : S₀ = A.biUnion (fun a =>
      (Finset.Icc 1 N).filter (fun n => RomanoffC45aUB.IsRomanoff n ∧ (n : ZMod M) = a)) := by
    ext n
    simp only [S₀, A, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hn1, hrom, hmod⟩
      refine ⟨(n : ZMod M), ?_, hn1, hrom, rfl⟩
      simpa using hmod
    · rintro ⟨a, ha, hn1, hrom, rfl⟩
      exact ⟨hn1, hrom, by simpa using ha⟩
  have hcard_eq : S₀.card = ∑ a ∈ A,
      ((Finset.Icc 1 N).filter (fun n => RomanoffC45aUB.IsRomanoff n ∧ (n : ZMod M) = a)).card := by
    rw [hpart, Finset.card_biUnion]
    intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    simp only [Finset.mem_filter] at hn₁ hn₂
    exact hne (hn₁.2.2.symm.trans hn₂.2.2)
  refine (congrArg Finset.card (by ext n; simp [S₀])).trans (hcard_eq.trans ?_)
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1; ext n; simp only [Finset.mem_filter]

public theorem romanoffUpperDensity_le_of_partition {M₀ : ℕ} [NeZero M₀] (B : ZMod M₀ → ℝ)
    (hB : ∀ a₀ : ZMod M₀, ∀ ε > 0, ∀ᶠ (N : ℕ) in atTop,
      (classCount M₀ a₀ N : ℝ) ≤ (B a₀ + ε) * (N : ℝ)) :
    RomanoffC45aUB.romanoffUpperDensity ≤ ∑ a₀ : ZMod M₀, B a₀ := by
  classical
  unfold RomanoffC45aUB.romanoffUpperDensity
  have hM₀pos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M₀))
  have hcard_M₀ : (Fintype.card (ZMod M₀) : ℝ) = (M₀ : ℝ) := by
    exact_mod_cast ZMod.card M₀
  have hcount_split : ∀ N : ℕ,
      RomanoffC45aUB.romanoffCount N = ∑ a₀ : ZMod M₀, classCount M₀ a₀ N := by
    intro N
    unfold RomanoffC45aUB.romanoffCount classCount
    set S := (Finset.Icc 1 N).filter RomanoffC45aUB.IsRomanoff
    have hpart : S = (Finset.univ : Finset (ZMod M₀)).biUnion (fun a₀ =>
        (Finset.Icc 1 N).filter (fun n => RomanoffC45aUB.IsRomanoff n ∧ (n : ZMod M₀) = a₀)) := by
      ext n
      simp only [S, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hn, hrom⟩; exact ⟨(n : ZMod M₀), hn, hrom, rfl⟩
      · rintro ⟨_, hn, hrom, _⟩; exact ⟨hn, hrom⟩
    have hcard_eq : S.card = ∑ a₀ : ZMod M₀,
        ((Finset.Icc 1 N).filter (fun n => RomanoffC45aUB.IsRomanoff n ∧ (n : ZMod M₀) = a₀)).card := by
      rw [hpart, Finset.card_biUnion]
      intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro n hn₁ hn₂
      simp only [Finset.mem_filter] at hn₁ hn₂
      exact hne (hn₁.2.2.symm.trans hn₂.2.2)
    refine (congrArg Finset.card (by ext n; simp [S])).trans (hcard_eq.trans ?_)
    refine Finset.sum_congr rfl fun a₀ _ => ?_
    congr 1; ext n; simp only [Finset.mem_filter]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hε_pos : 0 < δ / (M₀ : ℝ) := div_pos hδ hM₀pos
  have hall : ∀ᶠ (N : ℕ) in atTop, ∀ a₀ : ZMod M₀,
      (classCount M₀ a₀ N : ℝ) ≤ (B a₀ + δ / (M₀ : ℝ)) * (N : ℝ) := by
    rw [Filter.eventually_all]
    intro a₀
    exact hB a₀ (δ / (M₀ : ℝ)) hε_pos
  have hev_le : ∀ᶠ (N : ℕ) in atTop,
      (RomanoffC45aUB.romanoffCount N : ℝ) / (N : ℝ) ≤ (∑ a₀ : ZMod M₀, B a₀) + δ := by
    filter_upwards [hall, eventually_ge_atTop 1] with N hN hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    rw [div_le_iff₀ hNpos, hcount_split N, Nat.cast_sum]
    calc ∑ a₀ : ZMod M₀, (classCount M₀ a₀ N : ℝ)
        ≤ ∑ a₀ : ZMod M₀, (B a₀ + δ / (M₀ : ℝ)) * (N : ℝ) :=
          Finset.sum_le_sum fun a₀ _ => hN a₀
      _ = (∑ a₀ : ZMod M₀, (B a₀ + δ / (M₀ : ℝ))) * (N : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = ((∑ a₀ : ZMod M₀, B a₀) + (Fintype.card (ZMod M₀) : ℝ) * (δ / (M₀ : ℝ))) * (N : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ((∑ a₀ : ZMod M₀, B a₀) + δ) * (N : ℝ) := by
          rw [hcard_M₀, mul_div_cancel₀ δ hM₀pos.ne']
  have hcobdd : atTop.IsCoboundedUnder (· ≤ ·)
      (fun N : ℕ => (RomanoffC45aUB.romanoffCount N : ℝ) / (N : ℝ)) :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop
      (Filter.Eventually.of_forall fun N => by positivity)
  exact Filter.limsup_le_of_le hcobdd hev_le

public lemma classCount_eventually_le_lifted {M₀ M T : ℕ} [NeZero M₀] [NeZero M]
    (hdvd : M₀ ∣ M) (hModd : Odd M) (hT : 0 < T) (hpow : (2 : ZMod M) ^ T = 1) (a₀ : ZMod M₀) :
    ∀ ε > 0, ∀ᶠ (N : ℕ) in atTop,
      (classCount M₀ a₀ N : ℝ) ≤
        ((∑ a ∈ (Finset.univ : Finset (ZMod M)).filter (fun a => ZMod.castHom hdvd (ZMod M₀) a = a₀),
            min ((1 : ℝ) / (2 * (M : ℝ)))
                ((survCount M T a : ℝ) / ((T : ℝ) * (M.totient : ℝ) * Real.log 2))) + ε) * (N : ℝ) := by
  intro ε hε
  let A : Finset (ZMod M) :=
    (Finset.univ : Finset (ZMod M)).filter (fun a => ZMod.castHom hdvd (ZMod M₀) a = a₀)
  let ε₁ : ℝ := ε / ((A.card : ℝ) + 1)
  have hε₁_pos : 0 < ε₁ := by positivity
  have hall : ∀ᶠ (N : ℕ) in atTop, ∀ a ∈ A,
      (classCount M a N : ℝ) ≤
        (min ((1 : ℝ) / (2 * (M : ℝ)))
             ((survCount M T a : ℝ) / ((T : ℝ) * (M.totient : ℝ) * Real.log 2)) + ε₁) * (N : ℝ) := by
    rw [Filter.eventually_all_finset]
    intro a _
    exact classCount_eventually_le_min hModd hT hpow a ε₁ hε₁_pos
  filter_upwards [hall] with N hN
  rw [classCount_split_of_dvd hdvd a₀ N, Nat.cast_sum]
  have hsum := Finset.sum_le_sum fun a ha => hN a ha
  have hA_le : (A.card : ℝ) * ε₁ ≤ ε := by
    simp only [ε₁]
    have hden : (0 : ℝ) < (A.card : ℝ) + 1 := by positivity
    calc (A.card : ℝ) * (ε / ((A.card : ℝ) + 1))
        = ε * ((A.card : ℝ) / ((A.card : ℝ) + 1)) := by ring
      _ ≤ ε * 1 := by gcongr; exact (div_le_one hden).mpr (by linarith)
      _ = ε := mul_one ε
  calc ∑ a ∈ A, (classCount M a N : ℝ)
      ≤ ∑ a ∈ A, (min ((1 : ℝ) / (2 * (M : ℝ)))
          ((survCount M T a : ℝ) / ((T : ℝ) * (M.totient : ℝ) * Real.log 2)) + ε₁) * (N : ℝ) := hsum
    _ = ((∑ a ∈ A, min ((1 : ℝ) / (2 * (M : ℝ)))
          ((survCount M T a : ℝ) / ((T : ℝ) * (M.totient : ℝ) * Real.log 2))) +
          (A.card : ℝ) * ε₁) * (N : ℝ) := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((∑ a ∈ A, min ((1 : ℝ) / (2 * (M : ℝ)))
          ((survCount M T a : ℝ) / ((T : ℝ) * (M.totient : ℝ) * Real.log 2))) + ε) * (N : ℝ) := by
        gcongr

end RomanoffUpperBound
