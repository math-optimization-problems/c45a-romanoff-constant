module

public import RomanoffUpperBound.CRTBase
public import Mathlib.Analysis.Complex.ExponentialBounds

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


namespace RomanoffUpperBound


public noncomputable def liftedSum (M₀ M T : ℕ) [NeZero M₀] [NeZero M] (hdvd : M₀ ∣ M)
    (a₀ : ZMod M₀) : ℝ :=
  ∑ a ∈ (Finset.univ : Finset (ZMod M)).filter (fun a => ZMod.castHom hdvd (ZMod M₀) a = a₀),
    min ((1 : ℝ) / (2 * (M : ℝ)))
        ((survCount M T a : ℝ) / ((T : ℝ) * (M.totient : ℝ) * Real.log 2))

public theorem liftedSum_def (M₀ M T : ℕ) [NeZero M₀] [NeZero M] (hdvd : M₀ ∣ M)
    (a₀ : ZMod M₀) :
    liftedSum M₀ M T hdvd a₀ =
      ∑ a ∈ (Finset.univ : Finset (ZMod M)).filter (fun a => ZMod.castHom hdvd (ZMod M₀) a = a₀),
        min ((1 : ℝ) / (2 * (M : ℝ)))
            ((survCount M T a : ℝ) / ((T : ℝ) * (M.totient : ℝ) * Real.log 2)) := by
  rfl

private lemma zmod_prime_one_ne_zero {q : ℕ} (hq : q.Prime) : (1 : ZMod q) ≠ 0 := by
  intro h
  have hdvd : q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 q).mp (by simpa using h)
  have hle := Nat.le_of_dvd one_pos hdvd
  have h2 := hq.two_le
  omega

private lemma zmod_prime_mul_inv {q : ℕ} (hq : q.Prime) {x : ZMod q} (hx : x ≠ 0) :
    x * x⁻¹ = 1 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  rw [ZMod.mul_inv_eq_gcd]
  have hndvd : ¬ q ∣ x.val := fun hdvd =>
    hx (by rw [← ZMod.natCast_zmod_val x]; exact (ZMod.natCast_eq_zero_iff x.val q).mpr hdvd)
  have hcop : Nat.Coprime x.val q := (hq.coprime_iff_not_dvd.mpr hndvd).symm
  rw [hcop.gcd_eq_one, Nat.cast_one]

private lemma zmod_prime_inv_inv {q : ℕ} (hq : q.Prime) (x : ZMod q) : x⁻¹⁻¹ = x := by
  by_cases hx : x = 0
  · subst hx; simp [ZMod.inv_zero]
  · have h1 : x * x⁻¹ = 1 := zmod_prime_mul_inv hq hx
    have hinv_ne : x⁻¹ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h1
      exact zmod_prime_one_ne_zero hq h1.symm
    have h2 : x⁻¹ * x⁻¹⁻¹ = 1 := zmod_prime_mul_inv hq hinv_ne
    calc x⁻¹⁻¹ = 1 * x⁻¹⁻¹ := (one_mul _).symm
      _ = (x * x⁻¹) * x⁻¹⁻¹ := by rw [h1]
      _ = x * (x⁻¹ * x⁻¹⁻¹) := mul_assoc _ _ _
      _ = x * 1 := by rw [h2]
      _ = x := mul_one x

private lemma zmod_prime_inv_eq_of_mul_eq_one {q : ℕ} (hq : q.Prime) {x y : ZMod q}
    (hxy : x * y = 1) : x⁻¹ = y := by
  have hx : x ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hxy
    exact zmod_prime_one_ne_zero hq hxy.symm
  have h1 : x * x⁻¹ = 1 := zmod_prime_mul_inv hq hx
  calc x⁻¹ = x⁻¹ * 1 := (mul_one _).symm
    _ = x⁻¹ * (x * y) := by rw [hxy]
    _ = (x * x⁻¹) * y := by ring
    _ = 1 * y := by rw [h1]
    _ = y := one_mul y

private def invEquivPrime {q : ℕ} (hq : q.Prime) : ZMod q ≃ ZMod q where
  toFun := Inv.inv
  invFun := Inv.inv
  left_inv := zmod_prime_inv_inv hq
  right_inv := zmod_prime_inv_inv hq

public lemma survCount_mul_two_pow {M T : ℕ} [NeZero M] (hModd : Odd M) (hT : 0 < T)
    (hpow : (2 : ZMod M) ^ T = 1) (t : ℕ) (a : ZMod M) :
    survCount M T ((2 : ZMod M) ^ t * a) = survCount M T a := by
  classical
  have h2u : IsUnit (2 : ZMod M) := (ZMod.isUnit_iff_coprime 2 M).mpr (Nat.coprime_two_left.mpr hModd)
  have h2tu : IsUnit ((2 : ZMod M) ^ t) := h2u.pow t
  rw [survCount_def, survCount_def]
  refine Finset.card_bij (fun r _ => (r + T - t % T) % T) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    refine ⟨Nat.mod_lt _ hT, ?_⟩
    have hexp : (2 : ZMod M) ^ (t + (r + T - t % T) % T) = (2 : ZMod M) ^ r := by
      have hmod : (t + (r + T - t % T) % T) % T = r := by
        have h1 : t % T < T := Nat.mod_lt t hT
        have h2 : (t + (r + T - t % T) % T) % T = (t % T + (r + T - t % T)) % T := by
          calc (t + (r + T - t % T) % T) % T
              = (t % T + (r + T - t % T) % T % T) % T := Nat.add_mod _ _ _
            _ = (t % T + (r + T - t % T) % T) % T := by rw [Nat.mod_mod]
            _ = (t % T % T + (r + T - t % T) % T) % T := by rw [Nat.mod_mod]
            _ = (t % T + (r + T - t % T)) % T := (Nat.add_mod _ _ _).symm
        rw [h2]
        have h3 : t % T + (r + T - t % T) = r + T := by omega
        rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt hr.1]
      conv_lhs => rw [← Nat.div_add_mod (t + (r + T - t % T) % T) T, hmod]
      rw [pow_add, pow_mul, hpow, one_pow, one_mul]
    have hmul_eq : (2 : ZMod M) ^ t * (a - (2 : ZMod M) ^ ((r + T - t % T) % T)) =
        (2 : ZMod M) ^ t * a - (2 : ZMod M) ^ r := by
      rw [mul_sub, ← pow_add, hexp]
    have hu : IsUnit ((2 : ZMod M) ^ t * (a - (2 : ZMod M) ^ ((r + T - t % T) % T))) := by
      rw [hmul_eq]; exact hr.2
    exact (IsUnit.mul_iff.mp hu).2
  · intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    have ht : t % T < T := Nat.mod_lt t hT
    have h1 : (r₁ + T - t % T) % T = if t % T ≤ r₁ then r₁ - t % T else r₁ + T - t % T := by
      split_ifs with hle
      · have : r₁ + T - t % T = (r₁ - t % T) + T := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    have h2 : (r₂ + T - t % T) % T = if t % T ≤ r₂ then r₂ - t % T else r₂ + T - t % T := by
      split_ifs with hle
      · have : r₂ + T - t % T = (r₂ - t % T) + T := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [h1, h2] at heq
    split_ifs at heq <;> omega
  · intro r' hr'
    simp only [Finset.mem_filter, Finset.mem_range] at hr'
    refine ⟨(r' + t) % T, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ hT, ?_⟩
      have hexp : (2 : ZMod M) ^ ((r' + t) % T) = (2 : ZMod M) ^ t * (2 : ZMod M) ^ r' := by
        have h1 : (2 : ZMod M) ^ (r' + t) = (2 : ZMod M) ^ ((r' + t) % T) := by
          conv_lhs => rw [← Nat.div_add_mod (r' + t) T]
          rw [pow_add, pow_mul, hpow, one_pow, one_mul]
        rw [← h1, add_comm, pow_add]
      rw [hexp, ← mul_sub]
      exact h2tu.mul hr'.2
    · have ht : t % T < T := Nat.mod_lt t hT
      have h1 : ((r' + t) % T + T - t % T) % T = r' := by
        have h2 : (r' + t) % T = (r' + t % T) % T := by
          rw [Nat.add_mod, Nat.add_mod r' (t % T), Nat.mod_mod]
        rw [h2]
        by_cases hlt : r' + t % T < T
        · rw [Nat.mod_eq_of_lt hlt]
          have : r' + t % T + T - t % T = r' + T := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr'.1]
        · have h3 : (r' + t % T) % T = r' + t % T - T := by
            have hadd : r' + t % T = (r' + t % T - T) + T := by omega
            conv_lhs => rw [hadd]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h3]
          have : r' + t % T - T + T - t % T = r' := by omega
          rw [this, Nat.mod_eq_of_lt hr'.1]
      exact h1

public lemma liftedSum_shift {M₀ M T : ℕ} [NeZero M₀] [NeZero M] (hdvd : M₀ ∣ M)
    (hModd : Odd M) (hT : 0 < T) (hpow : (2 : ZMod M) ^ T = 1) (t : ℕ) (a₀ : ZMod M₀) :
    liftedSum M₀ M T hdvd ((2 : ZMod M₀) ^ t * a₀) = liftedSum M₀ M T hdvd a₀ := by
  have h2u : IsUnit (2 : ZMod M) := (ZMod.isUnit_iff_coprime 2 M).mpr (Nat.coprime_two_left.mpr hModd)
  obtain ⟨u, hu⟩ := h2u.pow t
  have hM₀odd : Odd M₀ := by
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    have h2 : 2 ∣ M := dvd_trans (even_iff_two_dvd.mp hev) hdvd
    rcases h2 with ⟨a, ha⟩
    rcases hModd with ⟨n, hn⟩
    omega
  obtain ⟨v, hv⟩ := (show IsUnit (2 : ZMod M₀) from
    (ZMod.isUnit_iff_coprime 2 M₀).mpr (Nat.coprime_two_left.mpr hM₀odd)).pow t
  unfold liftedSum
  refine Finset.sum_bij (fun a _ => ((u⁻¹ : (ZMod M)ˣ) : ZMod M) * a) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    have hmul : (2 : ZMod M) ^ t * (((u⁻¹ : (ZMod M)ˣ) : ZMod M) * a) = a := by
      rw [← hu, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    have hcast := congrArg (ZMod.castHom hdvd (ZMod M₀)) hmul
    rw [map_mul, map_pow, map_ofNat, ha, ← hv] at hcast
    have hcan := congrArg (fun z => ((v⁻¹ : (ZMod M₀)ˣ) : ZMod M₀) * z) hcast
    simp only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at hcan
    exact hcan
  · intro a₁ _ a₂ _ heq
    have hcan := congrArg (fun x => (u : ZMod M) * x) heq
    simp only [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] at hcan
    exact hcan
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨(2 : ZMod M) ^ t * b, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, map_pow, map_ofNat, hb]
    · rw [← hu, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  · intro a _
    have hmul : a = (2 : ZMod M) ^ t * (((u⁻¹ : (ZMod M)ˣ) : ZMod M) * a) := by
      rw [← hu, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    conv_lhs => rw [hmul]
    rw [survCount_mul_two_pow hModd hT hpow t]

public noncomputable def invZModProd :
    (qs : List ℕ) → qs.Nodup → (∀ q ∈ qs, q.Prime) → (ZMod qs.prod ≃ ZMod qs.prod)
  | [], _, _ => Equiv.refl (ZMod 1)
  | q :: rest, hnd, hqs =>
    let hq : q.Prime := hqs q (by simp)
    let hrest : ∀ r ∈ rest, r.Prime := fun r hr => hqs r (by simp [hr])
    let hnd' := List.nodup_cons.mp hnd
    let hcop : Nat.Coprime q rest.prod := coprime_prod_of_not_mem hq hrest hnd'.1
    let eq_q : ZMod q ≃ ZMod q := invEquivPrime hq
    let eq_r : ZMod rest.prod ≃ ZMod rest.prod := invZModProd rest hnd'.2 hrest
    let crt := (ZMod.chineseRemainder hcop).toEquiv
    (crt.trans (Equiv.prodCongr eq_q eq_r)).trans crt.symm

public lemma invZModProd_cast_prime {qs : List ℕ} (hnd : qs.Nodup) (hqs : ∀ q ∈ qs, q.Prime)
    {p : ℕ} (hp : p ∈ qs) (a : ZMod qs.prod) :
    ZMod.castHom (List.dvd_prod hp) (ZMod p) (invZModProd qs hnd hqs a) =
      (ZMod.castHom (List.dvd_prod hp) (ZMod p) a)⁻¹ := by
  induction qs with
  | nil => simp at hp
  | cons q rest ih =>
    have hq : q.Prime := hqs q (by simp)
    have hrest : ∀ r ∈ rest, r.Prime := fun r hr => hqs r (by simp [hr])
    have hnd' := List.nodup_cons.mp hnd
    have hcop : Nat.Coprime q rest.prod := coprime_prod_of_not_mem hq hrest hnd'.1
    rcases List.mem_cons.mp hp with hpq | hmem
    · subst hpq
      let a' : ZMod (p * rest.prod) := a
      change ZMod.castHom (dvd_mul_right p rest.prod) (ZMod p)
        ((ZMod.chineseRemainder hcop).symm
          (invEquivPrime hq ((ZMod.chineseRemainder hcop) a').1,
           invZModProd rest hnd'.2 hrest ((ZMod.chineseRemainder hcop) a').2)) =
        (ZMod.castHom (dvd_mul_right p rest.prod) (ZMod p) a')⁻¹
      rw [chineseRemainder_symm_cast_left, chineseRemainder_fst]
      rfl
    · let a' : ZMod (q * rest.prod) := a
      change ZMod.castHom (dvd_mul_of_dvd_right (List.dvd_prod hmem) q) (ZMod p)
        ((ZMod.chineseRemainder hcop).symm
          (invEquivPrime hq ((ZMod.chineseRemainder hcop) a').1,
           invZModProd rest hnd'.2 hrest ((ZMod.chineseRemainder hcop) a').2)) =
        (ZMod.castHom (dvd_mul_of_dvd_right (List.dvd_prod hmem) q) (ZMod p) a')⁻¹
      have hcomp : ZMod.castHom (dvd_mul_of_dvd_right (List.dvd_prod hmem) q) (ZMod p) =
          (ZMod.castHom (List.dvd_prod hmem) (ZMod p)).comp
            (ZMod.castHom (dvd_mul_left rest.prod q) (ZMod rest.prod)) := zmod_ringHom_eq _ _
      rw [hcomp, RingHom.comp_apply, RingHom.comp_apply,
          chineseRemainder_symm_cast_right, ← chineseRemainder_snd hcop a']
      exact ih hnd'.2 hrest hmem ((ZMod.chineseRemainder hcop) a').2

public lemma isUnit_zmod_prod_iff {qs : List ℕ} (hnd : qs.Nodup) (hqs : ∀ q ∈ qs, q.Prime)
    (x : ZMod qs.prod) :
    IsUnit x ↔ ∀ p (hp : p ∈ qs), ZMod.castHom (List.dvd_prod hp) (ZMod p) x ≠ 0 := by
  induction qs with
  | nil =>
    let x1 : ZMod 1 := x
    change IsUnit x1 ↔ ∀ p (hp : p ∈ ([] : List ℕ)), _
    simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, iff_true]
    exact isUnit_of_subsingleton x1
  | cons q rest ih =>
    have hq : q.Prime := hqs q (by simp)
    have hrest : ∀ r ∈ rest, r.Prime := fun r hr => hqs r (by simp [hr])
    have hnd' := List.nodup_cons.mp hnd
    have hcop : Nat.Coprime q rest.prod := coprime_prod_of_not_mem hq hrest hnd'.1
    let x' : ZMod (q * rest.prod) := x
    change IsUnit x' ↔ ∀ p (hp : p ∈ q :: rest), ZMod.castHom (List.dvd_prod hp) (ZMod p) x' ≠ 0
    rw [isUnit_zmod_mul_iff hcop, isUnit_zmod_prime_iff hq, ih hnd'.2 hrest]
    constructor
    · rintro ⟨hq0, hr0⟩ p hp
      rcases List.mem_cons.mp hp with hpq | hmem
      · subst hpq; exact hq0
      · have hcomp : ZMod.castHom (dvd_mul_of_dvd_right (List.dvd_prod hmem) q) (ZMod p) =
            (ZMod.castHom (List.dvd_prod hmem) (ZMod p)).comp
              (ZMod.castHom (dvd_mul_left rest.prod q) (ZMod rest.prod)) := zmod_ringHom_eq _ _
        change ZMod.castHom (dvd_mul_of_dvd_right (List.dvd_prod hmem) q) (ZMod p) x' ≠ 0
        rw [hcomp, RingHom.comp_apply]
        exact hr0 p hmem
    · intro hall
      refine ⟨hall q (by simp), fun p hmem => ?_⟩
      have hcomp : ZMod.castHom (dvd_mul_of_dvd_right (List.dvd_prod hmem) q) (ZMod p) =
          (ZMod.castHom (List.dvd_prod hmem) (ZMod p)).comp
            (ZMod.castHom (dvd_mul_left rest.prod q) (ZMod rest.prod)) := zmod_ringHom_eq _ _
      have hp' : ZMod.castHom (dvd_mul_of_dvd_right (List.dvd_prod hmem) q) (ZMod p) x' ≠ 0 :=
        hall p (List.mem_cons_of_mem q hmem)
      rwa [hcomp, RingHom.comp_apply] at hp'

public lemma isUnit_invZModProd_sub_two_pow_iff {qs : List ℕ} {T : ℕ} (hnd : qs.Nodup)
    (hqs : ∀ q ∈ qs, q.Prime ∧ Odd q) (_hT : 0 < T)
    (hpow : (2 : ZMod qs.prod) ^ T = 1) (a : ZMod qs.prod) {r : ℕ} (hr : r < T) :
    IsUnit (invZModProd qs hnd (fun q hq => (hqs q hq).1) a - (2 : ZMod qs.prod) ^ r) ↔
      IsUnit (a - (2 : ZMod qs.prod) ^ ((T - r) % T)) := by
  have hqsP : ∀ q ∈ qs, q.Prime := fun q hq => (hqs q hq).1
  rw [isUnit_zmod_prod_iff hnd hqsP, isUnit_zmod_prod_iff hnd hqsP]
  refine forall₂_congr fun p hp => ?_
  have hp_prime : p.Prime := (hqs p hp).1
  have hpow_p : (2 : ZMod p) ^ T = 1 := by
    have := congrArg (ZMod.castHom (List.dvd_prod hp) (ZMod p)) hpow
    rw [map_pow, map_ofNat, map_one] at this
    exact this
  have hinv2 : ((2 : ZMod p) ^ r)⁻¹ = (2 : ZMod p) ^ ((T - r) % T) := by
    apply zmod_prime_inv_eq_of_mul_eq_one hp_prime
    rw [← pow_add]
    have hmod : (r + (T - r) % T) % T = 0 := by
      by_cases hr0 : r = 0
      · subst hr0; simp
      · have h1 : (T - r) % T = T - r := Nat.mod_eq_of_lt (by omega)
        rw [h1, show r + (T - r) = T by omega, Nat.mod_self]
    conv_lhs => rw [← Nat.div_add_mod (r + (T - r) % T) T, hmod, add_zero]
    rw [pow_mul, hpow_p, one_pow]
  rw [map_sub, map_pow, map_ofNat, invZModProd_cast_prime hnd hqsP hp,
      map_sub, map_pow, map_ofNat, sub_ne_zero, sub_ne_zero]
  constructor
  · intro hne heq
    apply hne
    rw [heq, ← hinv2, zmod_prime_inv_inv hp_prime]
  · intro hne heq
    apply hne
    have := congrArg Inv.inv heq
    rwa [zmod_prime_inv_inv hp_prime, hinv2] at this

public lemma survCount_invZModProd {qs : List ℕ} {T : ℕ} (hnd : qs.Nodup)
    (hqs : ∀ q ∈ qs, q.Prime ∧ Odd q) (hT : 0 < T)
    (hpow : (2 : ZMod qs.prod) ^ T = 1) (a : ZMod qs.prod) :
    survCount qs.prod T (invZModProd qs hnd (fun q hq => (hqs q hq).1) a) =
      survCount qs.prod T a := by
  classical
  rw [survCount_def, survCount_def]
  refine Finset.card_bij (fun r _ => (T - r) % T) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    exact ⟨Nat.mod_lt _ hT, (isUnit_invZModProd_sub_two_pow_iff hnd hqs hT hpow a hr.1).mp hr.2⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    by_cases h1 : r₁ = 0 <;> by_cases h2 : r₂ = 0
    · omega
    · subst h1; simp only [Nat.sub_zero, Nat.mod_self] at heq
      rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
    · subst h2; simp only [Nat.sub_zero, Nat.mod_self] at heq
      rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
  · intro r' hr'
    simp only [Finset.mem_filter, Finset.mem_range] at hr'
    have hinv_r : (T - (T - r') % T) % T = r' := by
      by_cases hr0 : r' = 0
      · subst hr0; simp
      · have h1 : (T - r') % T = T - r' := Nat.mod_eq_of_lt (by omega)
        rw [h1, show T - (T - r') = r' by omega, Nat.mod_eq_of_lt hr'.1]
    refine ⟨(T - r') % T, ?_, hinv_r⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ hT, ?_⟩
    rw [isUnit_invZModProd_sub_two_pow_iff hnd hqs hT hpow a (Nat.mod_lt _ hT), hinv_r]
    exact hr'.2

public lemma liftedSum_inv {qs₀ qs₁ : List ℕ} {T : ℕ}
    (hnd : (qs₀ ++ qs₁).Nodup) (hqs : ∀ q ∈ qs₀ ++ qs₁, q.Prime ∧ Odd q)
    (hT : 0 < T) (hpow : (2 : ZMod (qs₀ ++ qs₁).prod) ^ T = 1)
    (a₀ : ZMod qs₀.prod) :
    let hqs₀ : ∀ q ∈ qs₀, q.Prime := fun q hq => (hqs q (by simp [hq])).1
    let hqsAll : ∀ q ∈ qs₀ ++ qs₁, q.Prime := fun q hq => (hqs q hq).1
    let hnd₀ : qs₀.Nodup := (List.nodup_append.mp hnd).1
    letI : NeZero qs₀.prod := ⟨(prod_pos_of_forall_prime hqs₀).ne'⟩
    letI : NeZero (qs₀ ++ qs₁).prod := ⟨(prod_pos_of_forall_prime hqsAll).ne'⟩
    let hdvd : qs₀.prod ∣ (qs₀ ++ qs₁).prod := by rw [List.prod_append]; exact dvd_mul_right _ _
    liftedSum qs₀.prod (qs₀ ++ qs₁).prod T hdvd (invZModProd qs₀ hnd₀ hqs₀ a₀) =
      liftedSum qs₀.prod (qs₀ ++ qs₁).prod T hdvd a₀ := by
  intro hqs₀ hqsAll hnd₀ hdvd
  let eAll := invZModProd (qs₀ ++ qs₁) hnd hqsAll
  let e₀ := invZModProd qs₀ hnd₀ hqs₀
  have hcomm : ∀ a : ZMod (qs₀ ++ qs₁).prod,
      ZMod.castHom hdvd (ZMod qs₀.prod) (eAll a) = e₀ (ZMod.castHom hdvd (ZMod qs₀.prod) a) := by
    intro a
    have hproj_eq : ∀ (l : List ℕ) (hlnd : l.Nodup) (hlp : ∀ q ∈ l, q.Prime) (x y : ZMod l.prod),
        (∀ p (hp : p ∈ l), ZMod.castHom (List.dvd_prod hp) (ZMod p) x =
          ZMod.castHom (List.dvd_prod hp) (ZMod p) y) → x = y := by
      intro l
      induction l with
      | nil =>
        intro _ _ x y _
        let x1 : ZMod 1 := x
        let y1 : ZMod 1 := y
        exact Subsingleton.elim x1 y1
      | cons q rest ih =>
        intro hlnd hlp x y hall
        have hq : q.Prime := hlp q (by simp)
        have hrest : ∀ r ∈ rest, r.Prime := fun r hr => hlp r (by simp [hr])
        have hnd' := List.nodup_cons.mp hlnd
        have hcop : Nat.Coprime q rest.prod := coprime_prod_of_not_mem hq hrest hnd'.1
        let x' : ZMod (q * rest.prod) := x
        let y' : ZMod (q * rest.prod) := y
        change x' = y'
        apply (ZMod.chineseRemainder hcop).injective
        ext
        · rw [chineseRemainder_fst, chineseRemainder_fst]
          exact hall q (by simp)
        · rw [chineseRemainder_snd, chineseRemainder_snd]
          apply ih hnd'.2 hrest
          intro p hmem
          have hcomp : ZMod.castHom (dvd_mul_of_dvd_right (List.dvd_prod hmem) q) (ZMod p) =
              (ZMod.castHom (List.dvd_prod hmem) (ZMod p)).comp
                (ZMod.castHom (dvd_mul_left rest.prod q) (ZMod rest.prod)) := zmod_ringHom_eq _ _
          have hx' : ZMod.castHom (dvd_mul_of_dvd_right (List.dvd_prod hmem) q) (ZMod p) x' =
              ZMod.castHom (dvd_mul_of_dvd_right (List.dvd_prod hmem) q) (ZMod p) y' :=
            hall p (List.mem_cons_of_mem q hmem)
          rw [hcomp, RingHom.comp_apply, RingHom.comp_apply] at hx'
          exact hx'
    apply hproj_eq qs₀ hnd₀ hqs₀
    intro p hp
    have hpAll : p ∈ qs₀ ++ qs₁ := List.mem_append_left qs₁ hp
    have hcomp1 : (ZMod.castHom (List.dvd_prod hp) (ZMod p)).comp (ZMod.castHom hdvd (ZMod qs₀.prod)) =
        ZMod.castHom (List.dvd_prod hpAll) (ZMod p) := zmod_ringHom_eq _ _
    calc ZMod.castHom (List.dvd_prod hp) (ZMod p) (ZMod.castHom hdvd (ZMod qs₀.prod) (eAll a))
        = ZMod.castHom (List.dvd_prod hpAll) (ZMod p) (eAll a) := by
            rw [← RingHom.comp_apply, hcomp1]
      _ = (ZMod.castHom (List.dvd_prod hpAll) (ZMod p) a)⁻¹ :=
            invZModProd_cast_prime hnd hqsAll hpAll a
      _ = (ZMod.castHom (List.dvd_prod hp) (ZMod p) (ZMod.castHom hdvd (ZMod qs₀.prod) a))⁻¹ := by
            rw [← RingHom.comp_apply, hcomp1]
      _ = ZMod.castHom (List.dvd_prod hp) (ZMod p) (e₀ (ZMod.castHom hdvd (ZMod qs₀.prod) a)) :=
            (invZModProd_cast_prime hnd₀ hqs₀ hp _).symm
  unfold liftedSum
  refine Finset.sum_bij (fun a _ => eAll.symm a) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    apply e₀.injective
    rw [← hcomm, eAll.apply_symm_apply, ha]
  · intro a₁ _ a₂ _ h; exact eAll.symm.injective h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨eAll b, ?_, eAll.symm_apply_apply b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcomm, hb]
    rfl
  · intro a _
    have hsc := survCount_invZModProd hnd hqs hT hpow (eAll.symm a)
    change survCount (qs₀ ++ qs₁).prod T (eAll (eAll.symm a)) =
      survCount (qs₀ ++ qs₁).prod T (eAll.symm a) at hsc
    rw [eAll.apply_symm_apply] at hsc
    rw [hsc]


public abbrev T256 := N4 (N4 (N4 (N4 ℕ)))

@[expose] public def getN4 {α : Type} (idx : ℕ) (t : N4 α) : α :=
  match idx with
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2.1
  | _ => t.2.2.2

@[expose] public def get256 (t : T256) (i : ℕ) : ℕ :=
  getN4 (i % 4) (getN4 ((i / 4) % 4) (getN4 ((i / 16) % 4) (getN4 (i / 64) t)))

@[expose] public def buildN4 {α : Type} (f : ℕ → α) (base stride : ℕ) : N4 α :=
  (f base, f (base + stride), f (base + 2 * stride), f (base + 3 * stride))

@[expose] public def build256 (f : ℕ → ℕ) : T256 :=
  buildN4 (fun a =>
    buildN4 (fun b =>
      buildN4 (fun c =>
        buildN4 f c 1) b 4) a 16) 0 64

public lemma get256_build256 (f : ℕ → ℕ) {i : ℕ} (hi : i < 256) :
    get256 (build256 f) i = f i := by
  have hgetN4 : ∀ {α : Type} (g : ℕ → α) (base stride idx : ℕ), idx < 4 →
      getN4 idx (buildN4 g base stride) = g (base + idx * stride) := by
    intro α g base stride idx hidx
    match idx with
    | 0 => simp [getN4, buildN4]
    | 1 => simp [getN4, buildN4]
    | 2 => simp [getN4, buildN4]
    | 3 => simp [getN4, buildN4]
    | n + 4 => omega
  unfold get256 build256
  rw [hgetN4 _ 0 64 (i / 64) (by omega),
      hgetN4 _ _ 16 ((i / 16) % 4) (Nat.mod_lt _ (by omega)),
      hgetN4 _ _ 4 ((i / 4) % 4) (Nat.mod_lt _ (by omega)),
      hgetN4 _ _ 1 (i % 4) (Nat.mod_lt _ (by omega))]
  congr 1
  omega

@[expose] public def eqN4 {α : Type} (eq : α → α → Bool) (a b : N4 α) : Bool :=
  eq a.1 b.1 && eq a.2.1 b.2.1 && eq a.2.2.1 b.2.2.1 && eq a.2.2.2 b.2.2.2

@[expose] public def eq256 (a b : T256) : Bool :=
  eqN4 (eqN4 (eqN4 (eqN4 (· == ·)))) a b

private lemma eqN4_sound {α : Type} {eq : α → α → Bool}
    (heq : ∀ x y, eq x y = true → x = y) {a b : N4 α} (h : eqN4 eq a b = true) : a = b := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  unfold eqN4 at h
  simp only [Bool.and_eq_true] at h
  rw [heq a0 b0 h.1.1.1, heq a1 b1 h.1.1.2, heq a2 b2 h.1.2, heq a3 b3 h.2]

public lemma eq256_sound {a b : T256} (h : eq256 a b = true) : a = b :=
  eqN4_sound (fun _ _ h1 => eqN4_sound (fun _ _ h2 => eqN4_sound (fun _ _ h3 =>
    eqN4_sound (fun _ _ hx => beq_iff_eq.mp hx) h3) h2) h1) h

public lemma evalKV_mulProfile3 (p4 p3 : List ((ℕ × ℕ × ℕ) × ℕ)) (F : ℕ × ℕ × ℕ → ℝ) :
    ((mulProfile3 p4 p3).map fun p => (p.2 : ℝ) * F p.1).sum =
      (p4.map fun a => (p3.map fun b =>
        ((a.2 * b.2 : ℕ) : ℝ) * F (a.1.1 * b.1.1, a.1.2.1 * b.1.2.1, a.1.2.2 * b.1.2.2)).sum).sum := by
  exact evalKV_fold2_bmap64 profHash3 (op := fun a b : ℕ × ℕ × ℕ => (a.1 * b.1, a.2.1 * b.2.1, a.2.2 * b.2.2)) p4 p3 F

@[expose] public def dotEval256 (p43 p5 : List ((ℕ × ℕ × ℕ) × ℕ)) (tab : T256) : ℕ :=
  p43.foldl (fun acc a =>
    p5.foldl (fun acc2 b =>
      acc2 + a.2 * b.2 * get256 tab (a.1.1 * b.1.1 + a.1.2.1 * b.1.2.1 + a.1.2.2 * b.1.2.2)) acc) 0

public lemma dotEval256_eq_sum (p43 p5 : List ((ℕ × ℕ × ℕ) × ℕ)) (f : ℕ → ℕ)
    (hbdd : ∀ a ∈ p43, ∀ b ∈ p5, a.1.1 * b.1.1 + a.1.2.1 * b.1.2.1 + a.1.2.2 * b.1.2.2 < 256) :
    ((dotEval256 p43 p5 (build256 f) : ℕ) : ℝ) =
      (p43.map fun a => (p5.map fun b =>
        ((a.2 * b.2 : ℕ) : ℝ) * (f (a.1.1 * b.1.1 + a.1.2.1 * b.1.2.1 + a.1.2.2 * b.1.2.2) : ℝ)).sum).sum := by
  have hinner : ∀ (init : ℕ) (a : (ℕ × ℕ × ℕ) × ℕ) (bs : List ((ℕ × ℕ × ℕ) × ℕ)),
      (∀ b ∈ bs, a.1.1 * b.1.1 + a.1.2.1 * b.1.2.1 + a.1.2.2 * b.1.2.2 < 256) →
      ((bs.foldl (fun acc2 b =>
        acc2 + a.2 * b.2 * get256 (build256 f) (a.1.1 * b.1.1 + a.1.2.1 * b.1.2.1 + a.1.2.2 * b.1.2.2)) init : ℕ) : ℝ) =
      (init : ℝ) + (bs.map fun b =>
        ((a.2 * b.2 : ℕ) : ℝ) * (f (a.1.1 * b.1.1 + a.1.2.1 * b.1.2.1 + a.1.2.2 * b.1.2.2) : ℝ)).sum := by
    intro init a bs hbs
    induction bs generalizing init with
    | nil => simp
    | cons b rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih _ (fun x hx => hbs x (by simp [hx])), get256_build256 f (hbs b (by simp))]
      push_cast; ring
  have houter : ∀ (init : ℕ) (as : List ((ℕ × ℕ × ℕ) × ℕ)),
      (∀ a ∈ as, ∀ b ∈ p5, a.1.1 * b.1.1 + a.1.2.1 * b.1.2.1 + a.1.2.2 * b.1.2.2 < 256) →
      ((as.foldl (fun acc a =>
        p5.foldl (fun acc2 b =>
          acc2 + a.2 * b.2 * get256 (build256 f) (a.1.1 * b.1.1 + a.1.2.1 * b.1.2.1 + a.1.2.2 * b.1.2.2)) acc) init : ℕ) : ℝ) =
      (init : ℝ) + (as.map fun a => (p5.map fun b =>
        ((a.2 * b.2 : ℕ) : ℝ) * (f (a.1.1 * b.1.1 + a.1.2.1 * b.1.2.1 + a.1.2.2 * b.1.2.2) : ℝ)).sum).sum := by
    intro init as has
    induction as generalizing init with
    | nil => simp
    | cons a rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih _ (fun x hx => has x (by simp [hx])), hinner init a p5 (has a (by simp))]
      ring
  unfold dotEval256
  simpa using houter 0 p43 hbdd

public lemma dotEval256_append (xs ys p5 : List ((ℕ × ℕ × ℕ) × ℕ)) (tab : T256) :
    dotEval256 (xs ++ ys) p5 tab = dotEval256 xs p5 tab + dotEval256 ys p5 tab := by
  have hshift : ∀ (init : ℕ) (zs : List ((ℕ × ℕ × ℕ) × ℕ)),
      zs.foldl (fun acc a => p5.foldl (fun acc2 b =>
        acc2 + a.2 * b.2 * get256 tab (a.1.1 * b.1.1 + a.1.2.1 * b.1.2.1 + a.1.2.2 * b.1.2.2)) acc) init =
      init + dotEval256 zs p5 tab := by
    have hinner : ∀ (init : ℕ) (a : (ℕ × ℕ × ℕ) × ℕ) (bs : List ((ℕ × ℕ × ℕ) × ℕ)),
        bs.foldl (fun acc2 b =>
          acc2 + a.2 * b.2 * get256 tab (a.1.1 * b.1.1 + a.1.2.1 * b.1.2.1 + a.1.2.2 * b.1.2.2)) init =
        init + bs.foldl (fun acc2 b =>
          acc2 + a.2 * b.2 * get256 tab (a.1.1 * b.1.1 + a.1.2.1 * b.1.2.1 + a.1.2.2 * b.1.2.2)) 0 := by
      intro init a bs
      induction bs generalizing init with
      | nil => simp
      | cons b rest ih =>
        simp only [List.foldl_cons, zero_add]
        rw [ih, ih (a.2 * b.2 * get256 tab _)]
        omega
    intro init zs
    induction zs generalizing init with
    | nil => simp [dotEval256]
    | cons a rest ih =>
      simp only [dotEval256, List.foldl_cons] at ih ⊢
      rw [ih, hinner init a p5, ih (p5.foldl _ 0)]
      omega
  unfold dotEval256
  rw [List.foldl_append, hshift]
  rfl


private lemma pow_eq_of_mod_eq {M T x y : ℕ} (hpow : (2 : ZMod M) ^ T = 1)
    (hmod : x % T = y % T) : (2 : ZMod M) ^ x = (2 : ZMod M) ^ y := by
  have hx : (2 : ZMod M) ^ x = (2 : ZMod M) ^ (x % T) := by
    conv_lhs => rw [← Nat.div_add_mod x T]
    rw [pow_add, pow_mul, hpow, one_pow, one_mul]
  have hy : (2 : ZMod M) ^ y = (2 : ZMod M) ^ (y % T) := by
    conv_lhs => rw [← Nat.div_add_mod y T]
    rw [pow_add, pow_mul, hpow, one_pow, one_mul]
  rw [hx, hy, hmod]

private lemma mod_mul_eq_of_coprime {a b x y : ℕ} (hcop : Nat.Coprime a b)
    (ha : x % a = y % a) (hb : x % b = y % b) : x % (a * b) = y % (a * b) := by
  have hdvd_diff : ∀ u v : ℕ, u ≤ v → u % a = v % a → u % b = v % b → u % (a * b) = v % (a * b) := by
    intro u v huv hua hub
    have hda : a ∣ (v - u) := (Nat.modEq_iff_dvd' huv).mp hua
    have hdb : b ∣ (v - u) := (Nat.modEq_iff_dvd' huv).mp hub
    exact (Nat.modEq_iff_dvd' huv).mpr (hcop.mul_dvd_of_dvd_of_dvd hda hdb)
  rcases le_total x y with hle | hle
  · exact hdvd_diff x y hle ha hb
  · exact (hdvd_diff y x hle ha.symm hb.symm).symm

public lemma survCount_mul_cluster {M₁ M₂ T₁ m step : ℕ} [NeZero M₁] [NeZero M₂]
    (hT₁ : 0 < T₁) (hm : 0 < m)
    (hcopM : Nat.Coprime M₁ M₂) (hcopT : Nat.Coprime T₁ m)
    (hstepT : step ∣ T₁) (hcopS : Nat.Coprime step m)
    (hpow1 : (2 : ZMod M₁) ^ T₁ = 1) (hpow2 : (2 : ZMod M₂) ^ (step * m) = 1)
    (a₁ : ZMod M₁) (a₂ : ZMod M₂)
    (hdiv : ∀ r < T₁, IsUnit (a₁ - (2 : ZMod M₁) ^ r) → step ∣ r) :
    survCount (M₁ * M₂) (T₁ * m) ((ZMod.chineseRemainder hcopM).symm (a₁, a₂)) =
      survCount M₁ T₁ a₁ *
        ((Finset.range m).filter (fun j => IsUnit (a₂ - (2 : ZMod M₂) ^ (step * j)))).card := by
  classical
  have : NeZero T₁ := ⟨hT₁.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (T₁ * m) := ⟨(Nat.mul_pos hT₁ hm).ne'⟩
  let a : ZMod (M₁ * M₂) := (ZMod.chineseRemainder hcopM).symm (a₁, a₂)
  let S₁ : Finset ℕ := (Finset.range T₁).filter (fun r => IsUnit (a₁ - (2 : ZMod M₁) ^ r))
  let S₂ : Finset ℕ := (Finset.range m).filter (fun j => IsUnit (a₂ - (2 : ZMod M₂) ^ (step * j)))
  let S : Finset ℕ := (Finset.range (T₁ * m)).filter (fun r => IsUnit (a - (2 : ZMod (M₁ * M₂)) ^ r))
  have hunit_split : ∀ r : ℕ,
      IsUnit (a - (2 : ZMod (M₁ * M₂)) ^ r) ↔
        IsUnit (a₁ - (2 : ZMod M₁) ^ r) ∧ IsUnit (a₂ - (2 : ZMod M₂) ^ r) := by
    intro r
    rw [isUnit_zmod_mul_iff hcopM]
    have h1 : ZMod.castHom (dvd_mul_right M₁ M₂) (ZMod M₁) (a - (2 : ZMod (M₁ * M₂)) ^ r) =
        a₁ - (2 : ZMod M₁) ^ r := by
      rw [map_sub, map_pow, map_ofNat, chineseRemainder_symm_cast_left]
    have h2 : ZMod.castHom (dvd_mul_left M₂ M₁) (ZMod M₂) (a - (2 : ZMod (M₁ * M₂)) ^ r) =
        a₂ - (2 : ZMod M₂) ^ r := by
      rw [map_sub, map_pow, map_ofNat, chineseRemainder_symm_cast_right]
    rw [h1, h2]
  have hcard : S.card = (S₁ ×ˢ S₂).card := by
    symm
    refine Finset.card_bij
      (fun p _ => ZMod.val ((ZMod.chineseRemainder hcopT).symm ((p.1 : ZMod T₁), ((step * p.2 : ℕ) : ZMod m))))
      ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, S₁, S₂, S, Finset.mem_filter, Finset.mem_range] at hp ⊢
      set z : ZMod (T₁ * m) := (ZMod.chineseRemainder hcopT).symm ((p.1 : ZMod T₁), ((step * p.2 : ℕ) : ZMod m))
      refine ⟨ZMod.val_lt z, ?_⟩
      rw [hunit_split]
      have hmodT : z.val % T₁ = p.1 := by
        have hcast : (z.val : ZMod T₁) = (p.1 : ZMod T₁) := by
          have := chineseRemainder_symm_cast_left hcopT (p.1 : ZMod T₁) ((step * p.2 : ℕ) : ZMod m)
          change ZMod.castHom (dvd_mul_right T₁ m) (ZMod T₁) z = (p.1 : ZMod T₁) at this
          rwa [← ZMod.natCast_zmod_val z, map_natCast] at this
        have hEq := (ZMod.natCast_eq_natCast_iff z.val p.1 T₁).mp hcast
        change z.val % T₁ = p.1 % T₁ at hEq
        rwa [Nat.mod_eq_of_lt hp.1.1] at hEq
      have hmodm : z.val % m = (step * p.2) % m := by
        have hcast : (z.val : ZMod m) = ((step * p.2 : ℕ) : ZMod m) := by
          have := chineseRemainder_symm_cast_right hcopT (p.1 : ZMod T₁) ((step * p.2 : ℕ) : ZMod m)
          change ZMod.castHom (dvd_mul_left m T₁) (ZMod m) z = ((step * p.2 : ℕ) : ZMod m) at this
          rwa [← ZMod.natCast_zmod_val z, map_natCast] at this
        exact (ZMod.natCast_eq_natCast_iff z.val (step * p.2) m).mp hcast
      have hstep_dvd_z : step ∣ z.val := by
        have hs1 : step ∣ p.1 := hdiv p.1 hp.1.1 hp.1.2
        have hdiv_add := Nat.div_add_mod z.val T₁
        rw [hmodT] at hdiv_add
        rw [← hdiv_add]
        exact dvd_add (dvd_mul_of_dvd_left hstepT _) hs1
      have hmodS : z.val % step = (step * p.2) % step := by
        rw [Nat.mod_eq_zero_of_dvd hstep_dvd_z, Nat.mul_mod_right]
      have hmodSm : z.val % (step * m) = (step * p.2) % (step * m) :=
        mod_mul_eq_of_coprime hcopS hmodS hmodm
      refine ⟨?_, ?_⟩
      · rw [pow_eq_of_mod_eq hpow1 (hmodT.trans (Nat.mod_eq_of_lt hp.1.1).symm)]
        exact hp.1.2
      · rw [pow_eq_of_mod_eq hpow2 hmodSm]
        exact hp.2.2
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_product, S₁, S₂, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
      have hz : (ZMod.chineseRemainder hcopT).symm ((p₁.1 : ZMod T₁), ((step * p₁.2 : ℕ) : ZMod m)) =
          (ZMod.chineseRemainder hcopT).symm ((p₂.1 : ZMod T₁), ((step * p₂.2 : ℕ) : ZMod m)) :=
        ZMod.val_injective (T₁ * m) heq
      have hpair := (ZMod.chineseRemainder hcopT).symm.injective hz
      have h1 : (p₁.1 : ZMod T₁) = (p₂.1 : ZMod T₁) := congrArg Prod.fst hpair
      have h2 : ((step * p₁.2 : ℕ) : ZMod m) = ((step * p₂.2 : ℕ) : ZMod m) := congrArg Prod.snd hpair
      have hp1_eq : p₁.1 = p₂.1 := by
        have hm' := (ZMod.natCast_eq_natCast_iff p₁.1 p₂.1 T₁).mp h1
        change p₁.1 % T₁ = p₂.1 % T₁ at hm'
        rwa [Nat.mod_eq_of_lt hp₁.1.1, Nat.mod_eq_of_lt hp₂.1.1] at hm'
      have hp2_eq : p₁.2 = p₂.2 := by
        obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime step m).mpr hcopS
        rw [Nat.cast_mul, Nat.cast_mul, ← hu] at h2
        have hcan := congrArg (fun x => ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * x) h2
        simp only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at hcan
        have hm' := (ZMod.natCast_eq_natCast_iff p₁.2 p₂.2 m).mp hcan
        change p₁.2 % m = p₂.2 % m at hm'
        rwa [Nat.mod_eq_of_lt hp₁.2.1, Nat.mod_eq_of_lt hp₂.2.1] at hm'
      exact Prod.ext hp1_eq hp2_eq
    · intro r hr
      simp only [S, Finset.mem_filter, Finset.mem_range] at hr
      have hru := (hunit_split r).mp hr.2
      let r₁ : ℕ := r % T₁
      have hr₁_lt : r₁ < T₁ := Nat.mod_lt r hT₁
      have hr₁_u : IsUnit (a₁ - (2 : ZMod M₁) ^ r₁) := by
        rw [← pow_eq_of_mod_eq hpow1 (Nat.mod_mod r T₁).symm]
        exact hru.1
      have hstep_dvd_r : step ∣ r := by
        have hs1 : step ∣ r₁ := hdiv r₁ hr₁_lt hr₁_u
        have hda := Nat.div_add_mod r T₁
        rw [← hda]
        exact dvd_add (dvd_mul_of_dvd_left hstepT _) hs1
      let j : ℕ := (r / step) % m
      have hj_lt : j < m := Nat.mod_lt _ hm
      have hmodm : (step * j) % m = r % m := by
        have h1 : (step * j) % m = (step * (r / step)) % m := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        rw [h1, Nat.mul_div_cancel' hstep_dvd_r]
      have hmodS : (step * j) % step = r % step := by
        rw [Nat.mul_mod_right, Nat.mod_eq_zero_of_dvd hstep_dvd_r]
      have hmodSm : (step * j) % (step * m) = r % (step * m) :=
        mod_mul_eq_of_coprime hcopS hmodS hmodm
      have hj_u : IsUnit (a₂ - (2 : ZMod M₂) ^ (step * j)) := by
        rw [pow_eq_of_mod_eq hpow2 hmodSm]
        exact hru.2
      refine ⟨(r₁, j), ?_, ?_⟩
      · simp only [Finset.mem_product, S₁, S₂, Finset.mem_filter, Finset.mem_range]
        exact ⟨⟨hr₁_lt, hr₁_u⟩, ⟨hj_lt, hj_u⟩⟩
      · have hz_eq : (ZMod.chineseRemainder hcopT).symm ((r₁ : ZMod T₁), ((step * j : ℕ) : ZMod m)) =
            (r : ZMod (T₁ * m)) := by
          apply (ZMod.chineseRemainder hcopT).injective
          rw [(ZMod.chineseRemainder hcopT).apply_symm_apply]
          ext
          · rw [chineseRemainder_fst, map_natCast]
            exact (ZMod.natCast_eq_natCast_iff r₁ r T₁).mpr (Nat.mod_mod r T₁)
          · rw [chineseRemainder_snd, map_natCast]
            exact (ZMod.natCast_eq_natCast_iff (step * j) r m).mpr hmodm
        rw [hz_eq, ZMod.val_natCast, Nat.mod_eq_of_lt hr.1]
  have hS_eq : survCount (M₁ * M₂) (T₁ * m) a = S.card := by
    rw [survCount_def]; congr 1; exact Finset.filter_congr_decidable _ _ _
  have hS1_eq : survCount M₁ T₁ a₁ = S₁.card := by
    rw [survCount_def]; congr 1; exact Finset.filter_congr_decidable _ _ _
  rw [hS_eq, hS1_eq, hcard, Finset.card_product]

@[expose] public def clustersMod (cs : List (ℕ × List ℕ)) : ℕ :=
  (cs.flatMap Prod.snd).prod

@[expose] public def clustersPer (cs : List (ℕ × List ℕ)) : ℕ :=
  (cs.map Prod.fst).prod

@[expose] public def clustersToSteps (cs : List (ℕ × List ℕ)) : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  cs.map fun c => (c.1, c.2.prod, primeMLaw c.1 c.2)

public lemma clustersMod_pos {cs : List (ℕ × List ℕ)}
    (hqs : ∀ c ∈ cs, ∀ q ∈ c.2, q.Prime) : 0 < clustersMod cs := by
  apply prod_pos_of_forall_prime
  intro q hq
  rcases List.mem_flatMap.mp hq with ⟨c, hc, hqc⟩
  exact hqs c hc q hqc

public lemma clustersPer_pos {cs : List (ℕ × List ℕ)}
    (hms : ∀ c ∈ cs, c.1.Prime) : 0 < clustersPer cs := by
  apply prod_pos_of_forall_prime
  intro m hm
  rcases List.mem_map.mp hm with ⟨c, hc, rfl⟩
  exact hms c hc

public theorem sum_clusters_le_runJensen128
    {M_b T_b step S W : ℕ} [NeZero M_b]
    (hT_b : 0 < T_b) (hstepT : step ∣ T_b)
    (hS : 0 < S)
    (cs : List (ℕ × List ℕ))
    (hnd_m : (cs.map Prod.fst).Nodup)
    (hnd_q : (cs.flatMap Prod.snd).Nodup)
    (hcop_bM : Nat.Coprime M_b (clustersMod cs))
    (hcop_bT : Nat.Coprime T_b (clustersPer cs))
    (hcs : ∀ c ∈ cs, c.1.Prime ∧ Nat.Coprime step c.1 ∧
      ∀ q ∈ c.2, q.Prime ∧ (2 : ZMod q) ^ (step * c.1) = 1 ∧ (2 : ZMod q) ^ step ≠ 1)
    (hpow_b : (2 : ZMod M_b) ^ T_b = 1)
    (a_b : ZMod M_b)
    (hdiv_b : ∀ r < T_b, IsUnit (a_b - (2 : ZMod M_b) ^ r) → step ∣ r)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    letI : NeZero (clustersMod cs) := ⟨(clustersMod_pos (fun c hc q hq => ((hcs c hc).2.2 q hq).1)).ne'⟩
    (W : ℝ) * ∑ a_cs : ZMod (clustersMod cs),
      min A (B * (survCount (M_b * clustersMod cs) (T_b * clustersPer cs)
        ((ZMod.chineseRemainder hcop_bM).symm (a_b, a_cs)) : ℝ) / (clustersPer cs : ℝ))
      ≤ (clustersMod cs : ℝ) *
          evalDist A (B * (survCount M_b T_b a_b : ℝ)) S
            (runJensen128 S (clustersToSteps cs) [(S, W)]) := by
  have hgen : ∀ (l : List (ℕ × List ℕ))
      (hlm : (l.map Prod.fst).Nodup)
      (hlq : (l.flatMap Prod.snd).Nodup)
      (hcbM : Nat.Coprime M_b (clustersMod l))
      (hcbT : Nat.Coprime T_b (clustersPer l))
      (hlc : ∀ c ∈ l, c.1.Prime ∧ Nat.Coprime step c.1 ∧
        ∀ q ∈ c.2, q.Prime ∧ (2 : ZMod q) ^ (step * c.1) = 1 ∧ (2 : ZMod q) ^ step ≠ 1)
      (B' : ℝ) (hB' : 0 ≤ B'),
      letI : NeZero (clustersMod l) := ⟨(clustersMod_pos (fun c hc q hq => ((hlc c hc).2.2 q hq).1)).ne'⟩
      (W : ℝ) * ∑ a_cs : ZMod (clustersMod l),
        min A (B' * (survCount (M_b * clustersMod l) (T_b * clustersPer l)
          ((ZMod.chineseRemainder hcbM).symm (a_b, a_cs)) : ℝ) / (clustersPer l : ℝ))
        ≤ (clustersMod l : ℝ) *
            evalDist A (B' * (survCount M_b T_b a_b : ℝ)) S
              (runJensen128 S (clustersToSteps l) [(S, W)]) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _ _ hcbM _ _ B' _
      have : NeZero (clustersMod []) := ⟨Nat.one_ne_zero⟩
      have : Unique (ZMod (clustersMod [])) := inferInstanceAs (Unique (ZMod 1))
      have hsum1 : ∀ (f : ZMod (clustersMod []) → ℝ),
          ∑ a_cs : ZMod (clustersMod []), f a_cs = f (0 : ZMod (clustersMod [])) := by
        intro f
        exact (Fintype.sum_unique f).trans (congrArg f (Subsingleton.elim _ _))
      rw [hsum1]
      have hcm : clustersMod [] = 1 := rfl
      have hcp : clustersPer [] = 1 := rfl
      have hrun : runJensen128 S (clustersToSteps []) [(S, W)] = [(S, W)] := rfl
      rw [hrun, evalDist_singleton_unit hS]
      have hcpR : (clustersPer [] : ℝ) = 1 := by rw [hcp]; norm_num
      have hcmR : (clustersMod [] : ℝ) = 1 := by rw [hcm]; norm_num
      rw [hcpR, hcmR, div_one, one_mul]
      have hsc : survCount (M_b * clustersMod []) (T_b * clustersPer [])
          ((ZMod.chineseRemainder hcbM).symm (a_b, (0 : ZMod (clustersMod [])))) = survCount M_b T_b a_b := by
        classical
        rw [survCount_def, survCount_def, hcp, mul_one]
        refine Finset.card_bij (fun r _ => r) ?_ (fun _ _ _ _ h => h) ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
          refine ⟨hr.1, ?_⟩
          have hu := (isUnit_zmod_mul_iff hcbM _).mp hr.2
          have h1 : ZMod.castHom (dvd_mul_right M_b (clustersMod [])) (ZMod M_b)
              ((ZMod.chineseRemainder hcbM).symm (a_b, (0 : ZMod (clustersMod []))) - (2 : ZMod (M_b * clustersMod [])) ^ r) =
              a_b - (2 : ZMod M_b) ^ r := by
            rw [map_sub, map_pow, map_ofNat, chineseRemainder_symm_cast_left]
          exact h1 ▸ hu.1
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
          refine ⟨r, ⟨hr.1, ?_⟩, rfl⟩
          rw [isUnit_zmod_mul_iff hcbM]
          have h1 : ZMod.castHom (dvd_mul_right M_b (clustersMod [])) (ZMod M_b)
              ((ZMod.chineseRemainder hcbM).symm (a_b, (0 : ZMod (clustersMod []))) - (2 : ZMod (M_b * clustersMod [])) ^ r) =
              a_b - (2 : ZMod M_b) ^ r := by
            rw [map_sub, map_pow, map_ofNat, chineseRemainder_symm_cast_left]
          rw [h1]
          have hsub : Subsingleton (ZMod (clustersMod [])) := inferInstanceAs (Subsingleton (ZMod 1))
          exact ⟨hr.2, @isUnit_of_subsingleton _ _ hsub _⟩
      rw [hsc]
    | append_singleton rest c ih =>
      intro hlm hlq hcbM hcbT hlc B' hB'
      rcases c with ⟨m, qs⟩
      have hlm_r : (rest.map Prod.fst).Nodup := by
        rw [List.map_append] at hlm; exact (List.nodup_append.mp hlm).1
      have hm_not_mem : m ∉ rest.map Prod.fst := by
        rw [List.map_append] at hlm
        intro hmem; exact (List.nodup_append.mp hlm).2.2 m hmem m (by simp) rfl
      have hlq_r : (rest.flatMap Prod.snd).Nodup := by
        rw [List.flatMap_append] at hlq; exact (List.nodup_append.mp hlq).1
      have hqs_nd : qs.Nodup := by
        rw [List.flatMap_append] at hlq
        simpa using (List.nodup_append.mp hlq).2.1
      have hdisj_q : ∀ p ∈ rest.flatMap Prod.snd, p ∉ qs := by
        rw [List.flatMap_append] at hlq
        intro p hp hqp
        exact (List.nodup_append.mp hlq).2.2 p hp p (by simpa using hqp) rfl
      have hlc_r : ∀ c ∈ rest, c.1.Prime ∧ Nat.Coprime step c.1 ∧
          ∀ q ∈ c.2, q.Prime ∧ (2 : ZMod q) ^ (step * c.1) = 1 ∧ (2 : ZMod q) ^ step ≠ 1 :=
        fun c hc => hlc c (by simp [hc])
      have hc_prop := hlc (m, qs) (by simp)
      have hm_p : m.Prime := hc_prop.1
      have hcop_sm : Nat.Coprime step m := hc_prop.2.1
      have hqs_prop := hc_prop.2.2
      have hmod_eq : clustersMod (rest ++ [(m, qs)]) = clustersMod rest * qs.prod := by
        simp [clustersMod, List.flatMap_append, List.prod_append]
      have hper_eq : clustersPer (rest ++ [(m, qs)]) = clustersPer rest * m := by
        simp [clustersPer, List.map_append, List.prod_append]
      have hcbM_r : Nat.Coprime M_b (clustersMod rest) := by
        rw [hmod_eq] at hcbM; exact (Nat.coprime_mul_iff_right.mp hcbM).1
      have hcbM_c : Nat.Coprime M_b qs.prod := by
        rw [hmod_eq] at hcbM; exact (Nat.coprime_mul_iff_right.mp hcbM).2
      have hcop_rc : Nat.Coprime (clustersMod rest) qs.prod := by
        have hcop_list : ∀ l1 l2 : List ℕ, (∀ p ∈ l1, p.Prime) → (∀ q ∈ l2, q.Prime) →
            (∀ p ∈ l1, p ∉ l2) → Nat.Coprime l1.prod l2.prod := by
          intro l1 l2 hl1 hl2 hdisj
          induction l1 with
          | nil => simp
          | cons x xs ihx =>
            rw [List.prod_cons]
            exact (coprime_prod_of_not_mem (hl1 x (by simp)) hl2 (hdisj x (by simp))).mul_left
              (ihx (fun p hp => hl1 p (by simp [hp])) (fun p hp => hdisj p (by simp [hp])))
        exact hcop_list (rest.flatMap Prod.snd) qs
          (fun p hp => by rcases List.mem_flatMap.mp hp with ⟨c', hc', hpc'⟩; exact ((hlc_r c' hc').2.2 p hpc').1)
          (fun q hq => (hqs_prop q hq).1) hdisj_q
      have hcop_br_c : Nat.Coprime (M_b * clustersMod rest) qs.prod := hcbM_c.mul_left hcop_rc
      have hcbT_r : Nat.Coprime T_b (clustersPer rest) := by
        rw [hper_eq] at hcbT; exact (Nat.coprime_mul_iff_right.mp hcbT).1
      have hcbT_c : Nat.Coprime T_b m := by
        rw [hper_eq] at hcbT; exact (Nat.coprime_mul_iff_right.mp hcbT).2
      have hcop_pm : Nat.Coprime (clustersPer rest) m := by
        exact (coprime_prod_of_not_mem hm_p (fun p hp => by
          rcases List.mem_map.mp hp with ⟨c', hc', rfl⟩; exact (hlc_r c' hc').1) hm_not_mem).symm
      have hcop_T_m : Nat.Coprime (T_b * clustersPer rest) m := hcbT_c.mul_left hcop_pm
      have hM_r_pos : 0 < clustersMod rest := clustersMod_pos (fun c' hc' q hq => ((hlc_r c' hc').2.2 q hq).1)
      have hM_c_pos : 0 < qs.prod := prod_pos_of_forall_prime (fun q hq => (hqs_prop q hq).1)
      have hP_r_pos : 0 < clustersPer rest := clustersPer_pos (fun c' hc' => (hlc_r c' hc').1)
      have : NeZero (clustersMod rest) := ⟨hM_r_pos.ne'⟩
      have : NeZero qs.prod := ⟨hM_c_pos.ne'⟩
      have : NeZero (M_b * clustersMod rest) := ⟨mul_ne_zero (NeZero.ne M_b) hM_r_pos.ne'⟩
      have : NeZero (clustersMod (rest ++ [(m, qs)])) := ⟨by rw [hmod_eq]; exact mul_ne_zero hM_r_pos.ne' hM_c_pos.ne'⟩
      have hpow_c : (2 : ZMod qs.prod) ^ (step * m) = 1 :=
        two_pow_eq_one_prod hqs_nd (fun q hq => (hqs_prop q hq).1) (fun q hq => (hqs_prop q hq).2.1)
      have hpow_br : (2 : ZMod (M_b * clustersMod rest)) ^ (T_b * clustersPer rest) = 1 := by
        have hpow_r : (2 : ZMod (clustersMod rest)) ^ (T_b * clustersPer rest) = 1 := by
          apply two_pow_eq_one_prod hlq_r
          · intro q hq; rcases List.mem_flatMap.mp hq with ⟨c', hc', hqc'⟩; exact ((hlc_r c' hc').2.2 q hqc').1
          · intro q hq
            rcases List.mem_flatMap.mp hq with ⟨c', hc', hqc'⟩
            have hdvd_sc : step * c'.1 ∣ T_b * clustersPer rest :=
              mul_dvd_mul hstepT (List.dvd_prod (List.mem_map.mpr ⟨c', hc', rfl⟩))
            rcases hdvd_sc with ⟨k, hk⟩
            rw [hk, pow_mul, ((hlc_r c' hc').2.2 q hqc').2.1, one_pow]
        apply (ZMod.chineseRemainder hcbM_r).injective
        ext
        · rw [chineseRemainder_fst, chineseRemainder_fst, map_pow, map_ofNat, map_one, pow_mul, hpow_b, one_pow]
        · rw [chineseRemainder_snd, chineseRemainder_snd, map_pow, map_ofNat, map_one, hpow_r]
      let eMod : ZMod (clustersMod (rest ++ [(m, qs)])) ≃+* ZMod (clustersMod rest * qs.prod) :=
        ZMod.ringEquivCongr hmod_eq
      have hsum_split :
          ∑ a_cs : ZMod (clustersMod (rest ++ [(m, qs)])),
            min A (B' * (survCount (M_b * clustersMod (rest ++ [(m, qs)])) (T_b * clustersPer (rest ++ [(m, qs)]))
              ((ZMod.chineseRemainder hcbM).symm (a_b, a_cs)) : ℝ) / (clustersPer (rest ++ [(m, qs)]) : ℝ)) =
          ∑ a_c : ZMod qs.prod, ∑ a_r : ZMod (clustersMod rest),
            min A ((B' * (((Finset.range m).filter (fun j => IsUnit (a_c - (2 : ZMod qs.prod) ^ (step * j)))).card : ℝ) / (m : ℝ)) *
              (survCount (M_b * clustersMod rest) (T_b * clustersPer rest)
                ((ZMod.chineseRemainder hcbM_r).symm (a_b, a_r)) : ℝ) / (clustersPer rest : ℝ)) := by
        rw [← Equiv.sum_comp eMod.symm.toEquiv, sum_zmod_mul_eq hcop_rc, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a_c _ => Finset.sum_congr rfl fun a_r _ => ?_
        have hM_assoc : M_b * clustersMod (rest ++ [(m, qs)]) = (M_b * clustersMod rest) * qs.prod := by
          rw [hmod_eq, mul_assoc]
        have hT_assoc : T_b * clustersPer (rest ++ [(m, qs)]) = (T_b * clustersPer rest) * m := by
          rw [hper_eq, mul_assoc]
        let eAll : ZMod (M_b * clustersMod (rest ++ [(m, qs)])) ≃+* ZMod ((M_b * clustersMod rest) * qs.prod) :=
          ZMod.ringEquivCongr hM_assoc
        have heAll_eq :
            eAll ((ZMod.chineseRemainder hcbM).symm (a_b, eMod.symm ((ZMod.chineseRemainder hcop_rc).symm (a_r, a_c)))) =
            (ZMod.chineseRemainder hcop_br_c).symm ((ZMod.chineseRemainder hcbM_r).symm (a_b, a_r), a_c) := by
          apply (ZMod.chineseRemainder hcop_br_c).injective
          rw [(ZMod.chineseRemainder hcop_br_c).apply_symm_apply]
          ext
          · apply (ZMod.chineseRemainder hcbM_r).injective
            rw [(ZMod.chineseRemainder hcbM_r).apply_symm_apply]
            ext
            · have hcomp1 : (ZMod.castHom (dvd_mul_right M_b (clustersMod rest)) (ZMod M_b)).comp
                  ((ZMod.castHom (dvd_mul_right (M_b * clustersMod rest) qs.prod) (ZMod (M_b * clustersMod rest))).comp eAll.toRingHom) =
                  ZMod.castHom (dvd_mul_right M_b (clustersMod (rest ++ [(m, qs)]))) (ZMod M_b) := zmod_ringHom_eq _ _
              rw [chineseRemainder_fst, chineseRemainder_fst]
              change ((ZMod.castHom (dvd_mul_right M_b (clustersMod rest)) (ZMod M_b)).comp
                ((ZMod.castHom (dvd_mul_right (M_b * clustersMod rest) qs.prod) (ZMod (M_b * clustersMod rest))).comp eAll.toRingHom)) _ = a_b
              rw [hcomp1, chineseRemainder_symm_cast_left]
            · have hcomp2 : (ZMod.castHom (dvd_mul_left (clustersMod rest) M_b) (ZMod (clustersMod rest))).comp
                  ((ZMod.castHom (dvd_mul_right (M_b * clustersMod rest) qs.prod) (ZMod (M_b * clustersMod rest))).comp eAll.toRingHom) =
                  ((ZMod.castHom (dvd_mul_right (clustersMod rest) qs.prod) (ZMod (clustersMod rest))).comp eMod.toRingHom).comp
                    (ZMod.castHom (dvd_mul_left (clustersMod (rest ++ [(m, qs)])) M_b) (ZMod (clustersMod (rest ++ [(m, qs)])))) :=
                zmod_ringHom_eq _ _
              rw [chineseRemainder_snd, chineseRemainder_fst]
              change ((ZMod.castHom (dvd_mul_left (clustersMod rest) M_b) (ZMod (clustersMod rest))).comp
                ((ZMod.castHom (dvd_mul_right (M_b * clustersMod rest) qs.prod) (ZMod (M_b * clustersMod rest))).comp eAll.toRingHom)) _ = a_r
              rw [hcomp2, RingHom.comp_apply, chineseRemainder_symm_cast_right, RingHom.comp_apply]
              exact (by simpa using chineseRemainder_symm_cast_left hcop_rc a_r a_c)
          · have hcomp3 : (ZMod.castHom (dvd_mul_left qs.prod (M_b * clustersMod rest)) (ZMod qs.prod)).comp eAll.toRingHom =
                ((ZMod.castHom (dvd_mul_left qs.prod (clustersMod rest)) (ZMod qs.prod)).comp eMod.toRingHom).comp
                  (ZMod.castHom (dvd_mul_left (clustersMod (rest ++ [(m, qs)])) M_b) (ZMod (clustersMod (rest ++ [(m, qs)])))) :=
              zmod_ringHom_eq _ _
            rw [chineseRemainder_snd]
            change ((ZMod.castHom (dvd_mul_left qs.prod (M_b * clustersMod rest)) (ZMod qs.prod)).comp eAll.toRingHom) _ = a_c
            rw [hcomp3, RingHom.comp_apply, chineseRemainder_symm_cast_right, RingHom.comp_apply]
            exact (by simpa using chineseRemainder_symm_cast_right hcop_rc a_r a_c)
        have hsc_iso :
            survCount (M_b * clustersMod (rest ++ [(m, qs)])) (T_b * clustersPer (rest ++ [(m, qs)]))
              ((ZMod.chineseRemainder hcbM).symm (a_b, eMod.symm ((ZMod.chineseRemainder hcop_rc).symm (a_r, a_c)))) =
            survCount ((M_b * clustersMod rest) * qs.prod) ((T_b * clustersPer rest) * m)
              ((ZMod.chineseRemainder hcop_br_c).symm ((ZMod.chineseRemainder hcbM_r).symm (a_b, a_r), a_c)) := by
          classical
          rw [← heAll_eq, hT_assoc, survCount_def, survCount_def]
          congr 1; ext r; simp only [Finset.mem_filter]
          refine and_congr_right fun _ => ?_
          have hmap : eAll ((ZMod.chineseRemainder hcbM).symm (a_b, eMod.symm ((ZMod.chineseRemainder hcop_rc).symm (a_r, a_c))) -
              (2 : ZMod (M_b * clustersMod (rest ++ [(m, qs)]))) ^ r) =
              eAll ((ZMod.chineseRemainder hcbM).symm (a_b, eMod.symm ((ZMod.chineseRemainder hcop_rc).symm (a_r, a_c)))) -
              (2 : ZMod ((M_b * clustersMod rest) * qs.prod)) ^ r := by
            rw [map_sub, map_pow, map_ofNat]
          rw [← hmap]
          exact (MulEquiv.isUnit_map eAll.toMulEquiv).symm
        have hdiv_br : ∀ r < T_b * clustersPer rest,
            IsUnit ((ZMod.chineseRemainder hcbM_r).symm (a_b, a_r) - (2 : ZMod (M_b * clustersMod rest)) ^ r) → step ∣ r := by
          intro r _ hu
          have hu1 := (isUnit_zmod_mul_iff hcbM_r _).mp hu
          have h1 : ZMod.castHom (dvd_mul_right M_b (clustersMod rest)) (ZMod M_b)
              ((ZMod.chineseRemainder hcbM_r).symm (a_b, a_r) - (2 : ZMod (M_b * clustersMod rest)) ^ r) =
              a_b - (2 : ZMod M_b) ^ r := by
            rw [map_sub, map_pow, map_ofNat, chineseRemainder_symm_cast_left]
          rw [h1, ← pow_eq_of_mod_eq hpow_b (Nat.mod_mod r T_b)] at hu1
          have hs1 : step ∣ r % T_b := hdiv_b (r % T_b) (Nat.mod_lt r hT_b) hu1.1
          rw [← Nat.div_add_mod r T_b]
          exact dvd_add (dvd_mul_of_dvd_left hstepT _) hs1
        change min A (B' * (survCount (M_b * clustersMod (rest ++ [(m, qs)])) (T_b * clustersPer (rest ++ [(m, qs)]))
            ((ZMod.chineseRemainder hcbM).symm (a_b, eMod.symm ((ZMod.chineseRemainder hcop_rc).symm (a_r, a_c)))) : ℝ) /
            (clustersPer (rest ++ [(m, qs)]) : ℝ)) = _
        rw [hsc_iso, survCount_mul_cluster (Nat.mul_pos hT_b hP_r_pos) hm_p.pos hcop_br_c hcop_T_m
          (dvd_mul_of_dvd_left hstepT _) hcop_sm hpow_br hpow_c _ _ hdiv_br, hper_eq]
        congr 1; push_cast; ring
      rw [hsum_split, Finset.mul_sum]
      have hstep_ih :
          ∑ a_c : ZMod qs.prod, (W : ℝ) * ∑ a_r : ZMod (clustersMod rest),
            min A ((B' * (((Finset.range m).filter (fun j => IsUnit (a_c - (2 : ZMod qs.prod) ^ (step * j)))).card : ℝ) / (m : ℝ)) *
              (survCount (M_b * clustersMod rest) (T_b * clustersPer rest)
                ((ZMod.chineseRemainder hcbM_r).symm (a_b, a_r)) : ℝ) / (clustersPer rest : ℝ)) ≤
          ∑ a_c : ZMod qs.prod, (clustersMod rest : ℝ) *
            evalDist A ((B' * (survCount M_b T_b a_b : ℝ)) *
              (((Finset.range m).filter (fun j => IsUnit (a_c - (2 : ZMod qs.prod) ^ (step * j)))).card : ℝ) / (m : ℝ))
              S (runJensen128 S (clustersToSteps rest) [(S, W)]) := by
        refine Finset.sum_le_sum fun a_c _ => ?_
        have hih := ih hlm_r hlq_r hcbM_r hcbT_r hlc_r
          (B' * (((Finset.range m).filter (fun j => IsUnit (a_c - (2 : ZMod qs.prod) ^ (step * j)))).card : ℝ) / (m : ℝ))
          (by positivity)
        refine hih.trans_eq ?_
        congr 2; ring
      refine hstep_ih.trans ?_
      rw [← Finset.mul_sum, sum_cluster_eq_primeMLaw hm_p hqs_nd hqs_prop
        (fun h => evalDist A ((B' * (survCount M_b T_b a_b : ℝ)) * (h : ℝ) / (m : ℝ)) S
          (runJensen128 S (clustersToSteps rest) [(S, W)]))]
      have hjens := evalDist_mul_law_le hA (by positivity : 0 ≤ B' * (survCount M_b T_b a_b : ℝ))
        hS hm_p.pos hM_c_pos (primeMLaw m qs) (runJensen128 S (clustersToSteps rest) [(S, W)])
      have hrun_step : runJensen128 S (clustersToSteps (rest ++ [(m, qs)])) [(S, W)] =
          jensenStep128 S m qs.prod (primeMLaw m qs) (runJensen128 S (clustersToSteps rest) [(S, W)]) := by
        simp [runJensen128, clustersToSteps, List.map_append, List.foldl_append]
      rw [hrun_step, hmod_eq, Nat.cast_mul]
      calc (clustersMod rest : ℝ) * _
          ≤ (clustersMod rest : ℝ) * ((qs.prod : ℝ) * evalDist A (B' * (survCount M_b T_b a_b : ℝ)) S
              (jensenStep128 S m qs.prod (primeMLaw m qs) (runJensen128 S (clustersToSteps rest) [(S, W)]))) :=
            mul_le_mul_of_nonneg_left hjens (Nat.cast_nonneg _)
        _ = (clustersMod rest : ℝ) * (qs.prod : ℝ) * _ := by ring
  exact hgen cs hnd_m hnd_q hcop_bM hcop_bT hcs B hB

private lemma fullMask_bit {k j : ℕ} (hj : j < k) : ((2 ^ k - 1) / 2 ^ j) % 2 = 1 := by
  have hpow : 2 ^ k = 2 ^ (k - j) * 2 ^ j := by rw [← pow_add, show k - j + j = k by omega]
  have hge1 : 1 ≤ 2 ^ (k - j) := Nat.one_le_pow _ _ (by omega)
  have hge2 : 2 ≤ 2 ^ (k - j) := by
    have : 2 ^ 1 ≤ 2 ^ (k - j) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  have hsplit : 2 ^ k - 1 = (2 ^ (k - j) - 1) * 2 ^ j + (2 ^ j - 1) := by
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by omega)
    have h2 : (2 ^ (k - j) - 1) * 2 ^ j + 2 ^ j = 2 ^ (k - j) * 2 ^ j := by
      have := Nat.sub_add_cancel hge1
      calc (2 ^ (k - j) - 1) * 2 ^ j + 2 ^ j
          = ((2 ^ (k - j) - 1) + 1) * 2 ^ j := by ring
        _ = 2 ^ (k - j) * 2 ^ j := by rw [this]
    omega
  have hdiv : (2 ^ k - 1) / 2 ^ j = 2 ^ (k - j) - 1 := by
    have h2j : 0 < 2 ^ j := by positivity
    rw [hsplit, add_comm, Nat.add_mul_div_right _ _ h2j, Nat.div_eq_of_lt (by omega)]
    omega
  rw [hdiv]
  have heven : 2 ∣ 2 ^ (k - j) := dvd_pow_self 2 (by omega)
  rcases heven with ⟨t, ht⟩
  omega

private lemma crt60_diff_zero : ∀ d < 60, d % 4 = 0 → d % 3 = 0 → d % 5 = 0 → d = 0 := by
  decide +kernel

private lemma sub_mod_eq_zero_of_mod_eq {a b m : ℕ} (hle : b ≤ a) (h : a % m = b % m) :
    (a - b) % m = 0 := by
  have ha := Nat.div_add_mod a m
  have hb := Nat.div_add_mod b m
  have hdiv : b / m ≤ a / m := Nat.div_le_div_right hle
  have hsub : a - b = m * (a / m - b / m) := by
    rw [Nat.mul_sub_left_distrib]
    omega
  rw [hsub, Nat.mul_mod_right]

private lemma crt60_inj {u₁ u₂ : ℕ} (h1 : u₁ < 60) (h2 : u₂ < 60)
    (h4 : u₁ % 4 = u₂ % 4) (h3 : u₁ % 3 = u₂ % 3) (h5 : u₁ % 5 = u₂ % 5) : u₁ = u₂ := by
  rcases le_total u₂ u₁ with hle | hle
  · have h0 := crt60_diff_zero (u₁ - u₂) (by omega)
      (sub_mod_eq_zero_of_mod_eq hle h4) (sub_mod_eq_zero_of_mod_eq hle h3) (sub_mod_eq_zero_of_mod_eq hle h5)
    omega
  · have h0 := crt60_diff_zero (u₂ - u₁) (by omega)
      (sub_mod_eq_zero_of_mod_eq hle h4.symm) (sub_mod_eq_zero_of_mod_eq hle h3.symm) (sub_mod_eq_zero_of_mod_eq hle h5.symm)
    omega

private lemma crt60_surj {a b c : ℕ} (ha : a < 4) (hb : b < 3) (hc : c < 5) :
    let u := (45 * a + 40 * b + 36 * c) % 60
    u < 60 ∧ u % 4 = a ∧ u % 3 = b ∧ u % 5 = c := by
  refine ⟨Nat.mod_lt _ (by omega), ?_, ?_, ?_⟩
  · have h4 : 4 ∣ 60 := ⟨15, rfl⟩
    rw [Nat.mod_mod_of_dvd _ h4]
    have : 45 * a + 40 * b + 36 * c = a + 4 * (11 * a + 10 * b + 9 * c) := by omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  · have h3 : 3 ∣ 60 := ⟨20, rfl⟩
    rw [Nat.mod_mod_of_dvd _ h3]
    have : 45 * a + 40 * b + 36 * c = b + 3 * (15 * a + 13 * b + 12 * c) := by omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  · have h5 : 5 ∣ 60 := ⟨12, rfl⟩
    rw [Nat.mod_mod_of_dvd _ h5]
    have : 45 * a + 40 * b + 36 * c = c + 5 * (9 * a + 8 * b + 7 * c) := by omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

private lemma add12_mul_mod_eq {s u v d : ℕ} (h : u % d = v % d) :
    (s + 12 * u) % (12 * d) = (s + 12 * v) % (12 * d) := by
  have hu : u = u % d + d * (u / d) := (Nat.mod_add_div u d).symm
  have hv : v = v % d + d * (v / d) := (Nat.mod_add_div v d).symm
  conv_lhs => rw [hu]
  conv_rhs => rw [hv]
  have h1 : s + 12 * (u % d + d * (u / d)) = (s + 12 * (u % d)) + (12 * d) * (u / d) := by ring
  have h2 : s + 12 * (v % d + d * (v / d)) = (s + 12 * (v % d)) + (12 * d) * (v / d) := by ring
  rw [h1, h2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, h]

open scoped Classical in
private lemma survCount_base720_slice
    {M4 M3 M5 : ℕ} [NeZero M4] [NeZero M3] [NeZero M5]
    (hpow4 : (2 : ZMod M4) ^ 48 = 1)
    (hpow3 : (2 : ZMod M3) ^ 36 = 1)
    (hpow5 : (2 : ZMod M5) ^ 60 = 1)
    (a4 : ZMod M4) (a3 : ZMod M3) (a5 : ZMod M5) (b : Bool) (s : ℕ) :
    (if b = true then
      ((Finset.range 60).filter (fun u =>
        IsUnit (a4 - (2 : ZMod M4) ^ (s + 12 * u)) ∧
        IsUnit (a3 - (2 : ZMod M3) ^ (s + 12 * u)) ∧
        IsUnit (a5 - (2 : ZMod M5) ^ (s + 12 * u)))).card
     else 0) =
      ((Finset.range 4).filter (fun j =>
        ((if b then 15 else 0) / 2 ^ j) % 2 = 1 ∧ IsUnit (a4 - (2 : ZMod M4) ^ (s + 12 * j)))).card *
      ((Finset.range 3).filter (fun j =>
        ((if b then 7 else 0) / 2 ^ j) % 2 = 1 ∧ IsUnit (a3 - (2 : ZMod M3) ^ (s + 12 * j)))).card *
      ((Finset.range 5).filter (fun j =>
        ((if b then 31 else 0) / 2 ^ j) % 2 = 1 ∧ IsUnit (a5 - (2 : ZMod M5) ^ (s + 12 * j)))).card := by
  classical
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_div, Nat.zero_mod, zero_ne_one,
      false_and, Finset.filter_false, Finset.card_empty, zero_mul]
  | true =>
    simp only [↓reduceIte]
    have hbit4 : ∀ j ∈ Finset.range 4, (15 / 2 ^ j) % 2 = 1 :=
      fun j hj => fullMask_bit (k := 4) (Finset.mem_range.mp hj)
    have hbit3 : ∀ j ∈ Finset.range 3, (7 / 2 ^ j) % 2 = 1 :=
      fun j hj => fullMask_bit (k := 3) (Finset.mem_range.mp hj)
    have hbit5 : ∀ j ∈ Finset.range 5, (31 / 2 ^ j) % 2 = 1 :=
      fun j hj => fullMask_bit (k := 5) (Finset.mem_range.mp hj)
    have hS4 : (Finset.range 4).filter (fun j => (15 / 2 ^ j) % 2 = 1 ∧ IsUnit (a4 - (2 : ZMod M4) ^ (s + 12 * j))) =
        (Finset.range 4).filter (fun j => IsUnit (a4 - (2 : ZMod M4) ^ (s + 12 * j))) := by
      ext j; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hj, _, hu⟩; exact ⟨hj, hu⟩
      · rintro ⟨hj, hu⟩; exact ⟨hj, hbit4 j hj, hu⟩
    have hS3 : (Finset.range 3).filter (fun j => (7 / 2 ^ j) % 2 = 1 ∧ IsUnit (a3 - (2 : ZMod M3) ^ (s + 12 * j))) =
        (Finset.range 3).filter (fun j => IsUnit (a3 - (2 : ZMod M3) ^ (s + 12 * j))) := by
      ext j; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hj, _, hu⟩; exact ⟨hj, hu⟩
      · rintro ⟨hj, hu⟩; exact ⟨hj, hbit3 j hj, hu⟩
    have hS5 : (Finset.range 5).filter (fun j => (31 / 2 ^ j) % 2 = 1 ∧ IsUnit (a5 - (2 : ZMod M5) ^ (s + 12 * j))) =
        (Finset.range 5).filter (fun j => IsUnit (a5 - (2 : ZMod M5) ^ (s + 12 * j))) := by
      ext j; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hj, _, hu⟩; exact ⟨hj, hu⟩
      · rintro ⟨hj, hu⟩; exact ⟨hj, hbit5 j hj, hu⟩
    rw [hS4, hS3, hS5]
    set F4 := (Finset.range 4).filter (fun j => IsUnit (a4 - (2 : ZMod M4) ^ (s + 12 * j)))
    set F3 := (Finset.range 3).filter (fun j => IsUnit (a3 - (2 : ZMod M3) ^ (s + 12 * j)))
    set F5 := (Finset.range 5).filter (fun j => IsUnit (a5 - (2 : ZMod M5) ^ (s + 12 * j)))
    have hprod_card : ((F4 ×ˢ F3) ×ˢ F5).card = F4.card * F3.card * F5.card := by
      rw [Finset.card_product, Finset.card_product]
    rw [← hprod_card]
    refine Finset.card_bij (fun u _ => ((u % 4, u % 3), u % 5)) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product, F4, F3, F5] at hu ⊢
      refine ⟨⟨⟨Nat.mod_lt u (by omega), ?_⟩, ⟨Nat.mod_lt u (by omega), ?_⟩⟩, ⟨Nat.mod_lt u (by omega), ?_⟩⟩
      · rw [pow_eq_of_mod_eq hpow4 (add12_mul_mod_eq (d := 4) (Nat.mod_mod u 4))]
        exact hu.2.1
      · rw [pow_eq_of_mod_eq hpow3 (add12_mul_mod_eq (d := 3) (Nat.mod_mod u 3))]
        exact hu.2.2.1
      · rw [pow_eq_of_mod_eq hpow5 (add12_mul_mod_eq (d := 5) (Nat.mod_mod u 5))]
        exact hu.2.2.2
    · intro u₁ hu₁ u₂ hu₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at hu₁ hu₂
      exact crt60_inj hu₁.1 hu₂.1 (congrArg (fun p => p.1.1) heq)
        (congrArg (fun p => p.1.2) heq) (congrArg Prod.snd heq)
    · intro p hp
      simp only [Finset.mem_product, F4, F3, F5, Finset.mem_filter, Finset.mem_range] at hp
      have hsurj := crt60_surj hp.1.1.1 hp.1.2.1 hp.2.1
      let u := (45 * p.1.1 + 40 * p.1.2 + 36 * p.2) % 60
      refine ⟨u, ?_, by rw [hsurj.2.1, hsurj.2.2.1, hsurj.2.2.2]⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨hsurj.1, ?_, ?_, ?_⟩
      · rw [pow_eq_of_mod_eq hpow4 (add12_mul_mod_eq (d := 4) (hsurj.2.1.trans (Nat.mod_eq_of_lt hp.1.1.1).symm))]
        exact hp.1.1.2
      · rw [pow_eq_of_mod_eq hpow3 (add12_mul_mod_eq (d := 3) (hsurj.2.2.1.trans (Nat.mod_eq_of_lt hp.1.2.1).symm))]
        exact hp.1.2.2
      · rw [pow_eq_of_mod_eq hpow5 (add12_mul_mod_eq (d := 5) (hsurj.2.2.2.trans (Nat.mod_eq_of_lt hp.2.1).symm))]
        exact hp.2.2

private lemma two_pow_12_mod_1365 : (2 : ZMod 1365) ^ 12 = 1 := by decide +kernel

private lemma card_filter_mul12 (K : ℕ) (P0 P1 : ℕ → Prop)
    [DecidablePred P0] [DecidablePred P1]
    (hP0 : ∀ r, P0 r ↔ P0 (r % 12)) :
    ((Finset.range (12 * K)).filter (fun r => P0 r ∧ P1 r)).card =
      ∑ s ∈ Finset.range 12,
        if P0 s then ((Finset.range K).filter (fun u => P1 (s + 12 * u))).card else 0 := by
  let fiber : ℕ → Finset ℕ := fun s =>
    if P0 s then ((Finset.range K).filter (fun u => P1 (s + 12 * u))).image (fun u => s + 12 * u) else ∅
  have hEq : (Finset.range (12 * K)).filter (fun r => P0 r ∧ P1 r) = (Finset.range 12).biUnion fiber := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion]
    constructor
    · rintro ⟨hr, h0, h1⟩
      have h0m : P0 (r % 12) := (hP0 r).mp h0
      refine ⟨r % 12, Nat.mod_lt r (by omega), ?_⟩
      simp only [fiber, h0m, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      refine ⟨r / 12, ⟨by omega, ?_⟩, by omega⟩
      have hreq : r % 12 + 12 * (r / 12) = r := by omega
      rwa [hreq]
    · rintro ⟨s, hs, hmem⟩
      by_cases h0 : P0 s
      · simp only [fiber, h0, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hmem
        rcases hmem with ⟨u, ⟨huK, h1⟩, rfl⟩
        refine ⟨by omega, ?_, h1⟩
        rw [hP0 (s + 12 * u), show (s + 12 * u) % 12 = s by omega]
        exact h0
      · simp only [fiber, h0, ↓reduceIte, Finset.notMem_empty] at hmem
  rw [hEq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h0 : P0 s
    · simp only [fiber, h0, ↓reduceIte]
      exact Finset.card_image_of_injective _ (fun u₁ u₂ h => by omega)
    · simp only [fiber, h0, ↓reduceIte, Finset.card_empty]
  · intro s₁ hs₁ s₂ hs₂ hne
    simp only [Finset.mem_coe, Finset.mem_range] at hs₁ hs₂
    show Disjoint (fiber s₁) (fiber s₂)
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    by_cases h1 : P0 s₁
    · by_cases h2 : P0 s₂
      · simp only [fiber, h1, h2, ↓reduceIte, Finset.mem_image] at hr₁ hr₂
        rcases hr₁ with ⟨u₁, _, rfl⟩
        rcases hr₂ with ⟨u₂, _, heq⟩
        omega
      · simp only [fiber, h2, ↓reduceIte, Finset.notMem_empty] at hr₂
    · simp only [fiber, h1, ↓reduceIte, Finset.notMem_empty] at hr₁

private lemma isUnit_base720_iff
    {M4 M3 M5 : ℕ}
    (hcop43 : Nat.Coprime M4 M3)
    (hcop435 : Nat.Coprime (M4 * M3) M5)
    (hcop0 : Nat.Coprime 1365 ((M4 * M3) * M5))
    (a₀ : ZMod 1365) (a4 : ZMod M4) (a3 : ZMod M3) (a5 : ZMod M5) (r : ℕ) :
    let a43 : ZMod (M4 * M3) := (ZMod.chineseRemainder hcop43).symm (a4, a3)
    let a435 : ZMod ((M4 * M3) * M5) := (ZMod.chineseRemainder hcop435).symm (a43, a5)
    let a : ZMod (1365 * ((M4 * M3) * M5)) := (ZMod.chineseRemainder hcop0).symm (a₀, a435)
    IsUnit (a - (2 : ZMod (1365 * ((M4 * M3) * M5))) ^ r) ↔
      IsUnit (a₀ - (2 : ZMod 1365) ^ r) ∧
      (IsUnit (a4 - (2 : ZMod M4) ^ r) ∧
       IsUnit (a3 - (2 : ZMod M3) ^ r) ∧
       IsUnit (a5 - (2 : ZMod M5) ^ r)) := by
  intro a43 a435 a
  rw [isUnit_zmod_mul_iff hcop0]
  have h0 : ZMod.castHom (dvd_mul_right 1365 ((M4 * M3) * M5)) (ZMod 1365)
      (a - (2 : ZMod (1365 * ((M4 * M3) * M5))) ^ r) = a₀ - (2 : ZMod 1365) ^ r := by
    rw [map_sub, map_pow, map_ofNat, chineseRemainder_symm_cast_left]
  have hrest : ZMod.castHom (dvd_mul_left ((M4 * M3) * M5) 1365) (ZMod ((M4 * M3) * M5))
      (a - (2 : ZMod (1365 * ((M4 * M3) * M5))) ^ r) = a435 - (2 : ZMod ((M4 * M3) * M5)) ^ r := by
    rw [map_sub, map_pow, map_ofNat, chineseRemainder_symm_cast_right]
  rw [h0, hrest, isUnit_zmod_mul_iff hcop435]
  have h43 : ZMod.castHom (dvd_mul_right (M4 * M3) M5) (ZMod (M4 * M3))
      (a435 - (2 : ZMod ((M4 * M3) * M5)) ^ r) = a43 - (2 : ZMod (M4 * M3)) ^ r := by
    rw [map_sub, map_pow, map_ofNat, chineseRemainder_symm_cast_left]
  have h5 : ZMod.castHom (dvd_mul_left M5 (M4 * M3)) (ZMod M5)
      (a435 - (2 : ZMod ((M4 * M3) * M5)) ^ r) = a5 - (2 : ZMod M5) ^ r := by
    rw [map_sub, map_pow, map_ofNat, chineseRemainder_symm_cast_right]
  rw [h43, h5, isUnit_zmod_mul_iff hcop43]
  have h4 : ZMod.castHom (dvd_mul_right M4 M3) (ZMod M4) (a43 - (2 : ZMod (M4 * M3)) ^ r) =
      a4 - (2 : ZMod M4) ^ r := by
    rw [map_sub, map_pow, map_ofNat, chineseRemainder_symm_cast_left]
  have h3 : ZMod.castHom (dvd_mul_left M3 M4) (ZMod M3) (a43 - (2 : ZMod (M4 * M3)) ^ r) =
      a3 - (2 : ZMod M3) ^ r := by
    rw [map_sub, map_pow, map_ofNat, chineseRemainder_symm_cast_right]
  rw [h4, h3, and_assoc]

open scoped Classical in
private lemma survCount_base720_part
    {M4 M3 M5 : ℕ} [NeZero M4] [NeZero M3] [NeZero M5]
    (K : ℕ)
    (hcop43 : Nat.Coprime M4 M3)
    (hcop435 : Nat.Coprime (M4 * M3) M5)
    (hcop0 : Nat.Coprime 1365 ((M4 * M3) * M5))
    (a₀ : ZMod 1365) (a4 : ZMod M4) (a3 : ZMod M3) (a5 : ZMod M5) :
    let a43 : ZMod (M4 * M3) := (ZMod.chineseRemainder hcop43).symm (a4, a3)
    let a435 : ZMod ((M4 * M3) * M5) := (ZMod.chineseRemainder hcop435).symm (a43, a5)
    let a : ZMod (1365 * ((M4 * M3) * M5)) := (ZMod.chineseRemainder hcop0).symm (a₀, a435)
    survCount (1365 * ((M4 * M3) * M5)) (12 * K) a =
      ∑ s ∈ Finset.range 12,
        if IsUnit (a₀ - (2 : ZMod 1365) ^ s) then
          ((Finset.range K).filter (fun u =>
            IsUnit (a4 - (2 : ZMod M4) ^ (s + 12 * u)) ∧
            IsUnit (a3 - (2 : ZMod M3) ^ (s + 12 * u)) ∧
            IsUnit (a5 - (2 : ZMod M5) ^ (s + 12 * u)))).card
        else 0 := by
  intro a43 a435 a
  rw [survCount_def]
  refine (congrArg Finset.card
    (show _ = (Finset.range (12 * K)).filter (fun r =>
        IsUnit (a₀ - (2 : ZMod 1365) ^ r) ∧
        (IsUnit (a4 - (2 : ZMod M4) ^ r) ∧
         IsUnit (a3 - (2 : ZMod M3) ^ r) ∧
         IsUnit (a5 - (2 : ZMod M5) ^ r))) from by
      ext r
      simp only [Finset.mem_filter]
      exact and_congr_right fun _ => isUnit_base720_iff hcop43 hcop435 hcop0 a₀ a4 a3 a5 r)).trans ?_
  exact card_filter_mul12 K
    (fun r => IsUnit (a₀ - (2 : ZMod 1365) ^ r))
    (fun r => IsUnit (a4 - (2 : ZMod M4) ^ r) ∧ IsUnit (a3 - (2 : ZMod M3) ^ r) ∧ IsUnit (a5 - (2 : ZMod M5) ^ r))
    (fun r => by rw [pow_eq_of_mod_eq two_pow_12_mod_1365 (Nat.mod_mod r 12).symm])

public lemma survCount_base720_eq
    {M4 M3 M5 : ℕ} [NeZero M4] [NeZero M3] [NeZero M5]
    (hcop43 : Nat.Coprime M4 M3)
    (hcop435 : Nat.Coprime (M4 * M3) M5)
    (hcop0 : Nat.Coprime 1365 ((M4 * M3) * M5))
    (hpow4 : (2 : ZMod M4) ^ 48 = 1)
    (hpow3 : (2 : ZMod M3) ^ 36 = 1)
    (hpow5 : (2 : ZMod M5) ^ 60 = 1)
    (s0 s1 s2 : ℕ) (hs0 : s0 < 12) (hs1 : s1 < 12) (hs2 : s2 < 12)
    (hs01 : s0 ≠ s1) (hs02 : s0 ≠ s2) (hs12 : s1 ≠ s2)
    (b0 b1 b2 : Bool) (a₀ : ZMod 1365)
    (ha₀ : ∀ s < 12, IsUnit (a₀ - (2 : ZMod 1365) ^ s) ↔
      (b0 = true ∧ s = s0) ∨ (b1 = true ∧ s = s1) ∨ (b2 = true ∧ s = s2))
    (a4 : ZMod M4) (a3 : ZMod M3) (a5 : ZMod M5) :
    let a43 : ZMod (M4 * M3) := (ZMod.chineseRemainder hcop43).symm (a4, a3)
    let a435 : ZMod ((M4 * M3) * M5) := (ZMod.chineseRemainder hcop435).symm (a43, a5)
    let a : ZMod (1365 * ((M4 * M3) * M5)) := (ZMod.chineseRemainder hcop0).symm (a₀, a435)
    let c4 := fun (b : Bool) (s : ℕ) =>
      ((Finset.range 4).filter (fun j =>
        ((if b then 15 else 0) / 2 ^ j) % 2 = 1 ∧ IsUnit (a4 - (2 : ZMod M4) ^ (s + 12 * j)))).card
    let c3 := fun (b : Bool) (s : ℕ) =>
      ((Finset.range 3).filter (fun j =>
        ((if b then 7 else 0) / 2 ^ j) % 2 = 1 ∧ IsUnit (a3 - (2 : ZMod M3) ^ (s + 12 * j)))).card
    let c5 := fun (b : Bool) (s : ℕ) =>
      ((Finset.range 5).filter (fun j =>
        ((if b then 31 else 0) / 2 ^ j) % 2 = 1 ∧ IsUnit (a5 - (2 : ZMod M5) ^ (s + 12 * j)))).card
    survCount (1365 * ((M4 * M3) * M5)) 720 a =
      c4 b0 s0 * c3 b0 s0 * c5 b0 s0 +
      c4 b1 s1 * c3 b1 s1 * c5 b1 s1 +
      c4 b2 s2 * c3 b2 s2 * c5 b2 s2 := by
  classical
  intro a43 a435 a c4 c3 c5
  rw [show (720 : ℕ) = 12 * 60 from rfl, survCount_base720_part 60 hcop43 hcop435 hcop0 a₀ a4 a3 a5]
  let g : ℕ → ℕ := fun s =>
    ((Finset.range 60).filter (fun u =>
      IsUnit (a4 - (2 : ZMod M4) ^ (s + 12 * u)) ∧
      IsUnit (a3 - (2 : ZMod M3) ^ (s + 12 * u)) ∧
      IsUnit (a5 - (2 : ZMod M5) ^ (s + 12 * u)))).card
  have hsum12 :
      (∑ s ∈ Finset.range 12, if IsUnit (a₀ - (2 : ZMod 1365) ^ s) then g s else 0) =
      (if b0 = true then g s0 else 0) + (if b1 = true then g s1 else 0) + (if b2 = true then g s2 else 0) := by
    let T3 : Finset ℕ := {s0, s1, s2}
    have hT3_sub : T3 ⊆ Finset.range 12 := by
      intro s hs
      simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hs
      simp only [Finset.mem_range]
      rcases hs with rfl | rfl | rfl <;> assumption
    rw [← Finset.sum_subset hT3_sub]
    · have hcard3 : ∑ s ∈ T3, (if IsUnit (a₀ - (2 : ZMod 1365) ^ s) then g s else 0) =
          (if IsUnit (a₀ - (2 : ZMod 1365) ^ s0) then g s0 else 0) +
          (if IsUnit (a₀ - (2 : ZMod 1365) ^ s1) then g s1 else 0) +
          (if IsUnit (a₀ - (2 : ZMod 1365) ^ s2) then g s2 else 0) := by
        simp only [T3, Finset.sum_insert (show s0 ∉ ({s1, s2} : Finset ℕ) by simp [hs01, hs02]),
          Finset.sum_pair hs12, add_assoc]
      rw [hcard3]
      have h0 : IsUnit (a₀ - (2 : ZMod 1365) ^ s0) ↔ b0 = true := by
        rw [ha₀ s0 hs0]; simp [hs01, hs02]
      have h1 : IsUnit (a₀ - (2 : ZMod 1365) ^ s1) ↔ b1 = true := by
        rw [ha₀ s1 hs1]; simp [hs01.symm, hs12]
      have h2 : IsUnit (a₀ - (2 : ZMod 1365) ^ s2) ↔ b2 = true := by
        rw [ha₀ s2 hs2]; simp [hs02.symm, hs12.symm]
      simp only [h0, h1, h2]
    · intro s hs hnot
      simp only [T3, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hnotu : ¬ IsUnit (a₀ - (2 : ZMod 1365) ^ s) := by
        rw [ha₀ s (Finset.mem_range.mp hs)]
        rintro (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩)
        · exact hnot.1 rfl
        · exact hnot.2.1 rfl
        · exact hnot.2.2 rfl
      simp only [hnotu, ↓reduceIte]
  rw [hsum12, survCount_base720_slice hpow4 hpow3 hpow5 a4 a3 a5 b0 s0,
      survCount_base720_slice hpow4 hpow3 hpow5 a4 a3 a5 b1 s1,
      survCount_base720_slice hpow4 hpow3 hpow5 a4 a3 a5 b2 s2]

private lemma foldBaseProfile3_bdd (qs : List ℕ) (k s0 s1 s2 m0 m1 m2 : ℕ) :
    ∀ p ∈ foldBaseProfile3 qs k s0 s1 s2 m0 m1 m2,
      p.1.1 ≤ k ∧ p.1.2.1 ≤ k ∧ p.1.2.2 ≤ k :=
  mem_toListCount256 k _

private lemma mulProfile3_bdd {p4 p3 : List ((ℕ × ℕ × ℕ) × ℕ)}
    (hb4 : ∀ a ∈ p4, a.1.1 ≤ 4 ∧ a.1.2.1 ≤ 4 ∧ a.1.2.2 ≤ 4)
    (hb3 : ∀ a ∈ p3, a.1.1 ≤ 3 ∧ a.1.2.1 ≤ 3 ∧ a.1.2.2 ≤ 3) :
    ∀ a ∈ mulProfile3 p4 p3, a.1.1 ≤ 12 ∧ a.1.2.1 ≤ 12 ∧ a.1.2.2 ≤ 12 := by
  have hinv : ∀ (xs : List ((ℕ × ℕ × ℕ) × ℕ)) (init : BMap64 (ℕ × ℕ × ℕ)),
      (∀ x ∈ xs, x.1.1 ≤ 4 ∧ x.1.2.1 ≤ 4 ∧ x.1.2.2 ≤ 4) →
      (∀ z ∈ toListBMap64 init, z.1.1 ≤ 12 ∧ z.1.2.1 ≤ 12 ∧ z.1.2.2 ≤ 12) →
      ∀ z ∈ toListBMap64 (xs.foldl (fun acc x => p3.foldl (fun acc2 d =>
        addBMap64 profHash3 (x.1.1 * d.1.1, x.1.2.1 * d.1.2.1, x.1.2.2 * d.1.2.2) (x.2 * d.2) acc2) acc) init),
        z.1.1 ≤ 12 ∧ z.1.2.1 ≤ 12 ∧ z.1.2.2 ≤ 12 := by
    intro xs; induction xs with
    | nil => intro init _ hinit z hz; exact hinit z hz
    | cons x tl ihtl =>
      intro init hxs hinit
      apply ihtl _ (fun y hy => hxs y (by simp [hy]))
      have hx := hxs x (by simp)
      have hin : ∀ (bs : List ((ℕ × ℕ × ℕ) × ℕ)) (init2 : BMap64 (ℕ × ℕ × ℕ)),
          (∀ d ∈ bs, d.1.1 ≤ 3 ∧ d.1.2.1 ≤ 3 ∧ d.1.2.2 ≤ 3) →
          (∀ z ∈ toListBMap64 init2, z.1.1 ≤ 12 ∧ z.1.2.1 ≤ 12 ∧ z.1.2.2 ≤ 12) →
          ∀ z ∈ toListBMap64 (bs.foldl (fun acc2 d =>
            addBMap64 profHash3 (x.1.1 * d.1.1, x.1.2.1 * d.1.2.1, x.1.2.2 * d.1.2.2) (x.2 * d.2) acc2) init2),
            z.1.1 ≤ 12 ∧ z.1.2.1 ≤ 12 ∧ z.1.2.2 ≤ 12 := by
        intro bs; induction bs with
        | nil => intro init2 _ h2 z hz; exact h2 z hz
        | cons d bt ihbt =>
          intro init2 hbs h2
          apply ihbt _ (fun y hy => hbs y (by simp [hy]))
          intro z hz
          rcases mem_toListBMap64_addBMap64 profHash3 _ _ _ z hz with heq | ⟨w, hw, hw1⟩
          · rw [heq]
            have hd := hbs d (by simp)
            exact ⟨Nat.mul_le_mul hx.1 hd.1, Nat.mul_le_mul hx.2.1 hd.2.1, Nat.mul_le_mul hx.2.2 hd.2.2⟩
          · rw [← hw1]; exact h2 w hw
      exact hin p3 init hb3 hinit
  exact hinv p4 emptyBMap64 hb4 (fun z hz => absurd hz (mem_toListBMap64_empty z))

private lemma coprime_of_nodup_append {l1 l2 : List ℕ} (hnd : (l1 ++ l2).Nodup)
    (hl1 : ∀ q ∈ l1, q.Prime) (hl2 : ∀ q ∈ l2, q.Prime) : Nat.Coprime l1.prod l2.prod := by
  have hdisj : ∀ p ∈ l1, p ∉ l2 := fun p hp1 hp2 => (List.nodup_append.mp hnd).2.2 p hp1 p hp2 rfl
  induction l1 with
  | nil => simp
  | cons x xs ihx =>
    rw [List.prod_cons]
    exact (coprime_prod_of_not_mem (hl1 x (by simp)) hl2 (hdisj x (by simp))).mul_left
      (ihx (List.nodup_cons.mp (by simpa using hnd)).2
        (fun p hp => hl1 p (by simp [hp])) (fun p hp => hdisj p (by simp [hp])))

public theorem liftedSum_canon_le_dotEval256
    {g4 g3 g5 : List ℕ} {cs : List (ℕ × List ℕ)}
    {step S W K_num K_den : ℕ}
    (hS : 0 < S) (hW : 0 < W) (hK_den : 0 < K_den)
    (hstep12 : step ∣ 12)
    (hall_nd : ([3, 5, 7, 13] ++ g4 ++ g3 ++ g5 ++ cs.flatMap Prod.snd).Nodup)
    (hall_prime : ∀ q ∈ [3, 5, 7, 13] ++ g4 ++ g3 ++ g5 ++ cs.flatMap Prod.snd, q.Prime ∧ Odd q)
    (hpow4 : ∀ q ∈ g4, (2 : ZMod q) ^ 48 = 1)
    (hpow3 : ∀ q ∈ g3, (2 : ZMod q) ^ 36 = 1)
    (hpow5 : ∀ q ∈ g5, (2 : ZMod q) ^ 60 = 1)
    (hnd_m : (cs.map Prod.fst).Nodup)
    (hcs : ∀ c ∈ cs, c.1.Prime ∧ Nat.Coprime 720 c.1 ∧
      ∀ q ∈ c.2, (2 : ZMod q) ^ (step * c.1) = 1 ∧ (2 : ZMod q) ^ step ≠ 1)
    (s0 s1 s2 : ℕ) (hs0 : s0 < 12) (hs1 : s1 < 12) (hs2 : s2 < 12)
    (hs01 : s0 ≠ s1) (hs02 : s0 ≠ s2) (hs12 : s1 ≠ s2)
    (b0 b1 b2 : Bool)
    (hs_step : (b0 = true → step ∣ s0) ∧ (b1 = true → step ∣ s1) ∧ (b2 = true → step ∣ s2))
    (a₀ : ZMod 1365)
    (ha₀ : ∀ s < 12, IsUnit (a₀ - (2 : ZMod 1365) ^ s) ↔
      (b0 = true ∧ s = s0) ∨ (b1 = true ∧ s = s1) ∨ (b2 = true ∧ s = s2))
    (hK_bound :
      ([3, 5, 7, 13] ++ g4 ++ g3 ++ g5 ++ cs.flatMap Prod.snd).prod * 10000000000 * K_den ≤
      K_num * 720 *
        (([3, 5, 7, 13] ++ g4 ++ g3 ++ g5 ++ cs.flatMap Prod.snd).map (fun q => q - 1)).prod *
        6931471803) :
    let allQs := [3, 5, 7, 13] ++ g4 ++ g3 ++ g5 ++ cs.flatMap Prod.snd
    let M := allQs.prod
    let T := 720 * clustersPer cs
    letI : NeZero M := ⟨(prod_pos_of_forall_prime (fun q hq => (hall_prime q hq).1)).ne'⟩
    let hdvd : 1365 ∣ M := by
      have h1365 : ([3, 5, 7, 13] : List ℕ).prod = 1365 := by decide +kernel
      have : M = ([3, 5, 7, 13] : List ℕ).prod * (g4 ++ g3 ++ g5 ++ cs.flatMap Prod.snd).prod := by
        simp only [M, allQs, List.prod_append, List.prod_cons, List.prod_nil]; ring
      rw [this, h1365]; exact dvd_mul_right _ _
    let p4 := foldBaseProfile3 g4 4 s0 s1 s2 (if b0 then 15 else 0) (if b1 then 15 else 0) (if b2 then 15 else 0)
    let p3 := foldBaseProfile3 g3 3 s0 s1 s2 (if b0 then 7 else 0) (if b1 then 7 else 0) (if b2 then 7 else 0)
    let p43 := mulProfile3 p4 p3
    let p5 := foldBaseProfile3 g5 5 s0 s1 s2 (if b0 then 31 else 0) (if b1 then 31 else 0) (if b2 then 31 else 0)
    let z_final := runJensen128 S (clustersToSteps cs) [(S, W)]
    let tab := build256 (fun nu => evalDistInt (K_num * nu) K_den S z_final)
    liftedSum 1365 M T hdvd a₀ ≤
      (dotEval256 p43 p5 tab : ℝ) /
        ((1365 * (g4.prod * g3.prod * g5.prod) * 2 * K_den * S * W : ℕ) : ℝ) := by
  intro allQs M T hdvd p4 p3 p43 p5 z_final tab
  have hnd_assoc : ([3, 5, 7, 13] ++ (g4 ++ (g3 ++ (g5 ++ cs.flatMap Prod.snd)))).Nodup := by
    simpa [List.append_assoc] using hall_nd
  have h0_split := List.nodup_append.mp hnd_assoc
  have h4_split := List.nodup_append.mp h0_split.2.1
  have h3_split := List.nodup_append.mp h4_split.2.1
  have h5_split := List.nodup_append.mp h3_split.2.1
  have hnd_g4 : g4.Nodup := h4_split.1
  have hnd_g3 : g3.Nodup := h3_split.1
  have hnd_g5 : g5.Nodup := h5_split.1
  have hnd_csq : (cs.flatMap Prod.snd).Nodup := h5_split.2.1
  have hprime_all : ∀ q ∈ allQs, q.Prime := fun q hq => (hall_prime q hq).1
  have hp1365 : ∀ q ∈ ([3, 5, 7, 13] : List ℕ), q.Prime := fun q hq =>
    hprime_all q (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hq))))))))
  have hp4 : ∀ q ∈ g4, q.Prime := fun q hq =>
    hprime_all q (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hq))))))))
  have hp3 : ∀ q ∈ g3, q.Prime := fun q hq =>
    hprime_all q (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hq))))))
  have hp5 : ∀ q ∈ g5, q.Prime := fun q hq =>
    hprime_all q (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hq))))
  have hpcs : ∀ q ∈ cs.flatMap Prod.snd, q.Prime := fun q hq =>
    hprime_all q (List.mem_append.mpr (Or.inr hq))
  have h1365_eq : ([3, 5, 7, 13] : List ℕ).prod = 1365 := by decide +kernel
  have hnd_43 : (g4 ++ g3).Nodup :=
    List.nodup_append.mpr ⟨hnd_g4, hnd_g3, fun a ha b hb => h4_split.2.2 a ha b (List.mem_append.mpr (Or.inl hb))⟩
  have hnd_435 : ((g4 ++ g3) ++ g5).Nodup :=
    List.nodup_append.mpr ⟨hnd_43, hnd_g5, fun a ha b hb => by
      rcases List.mem_append.mp ha with ha4 | ha3
      · exact h4_split.2.2 a ha4 b (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hb))))
      · exact h3_split.2.2 a ha3 b (List.mem_append.mpr (Or.inl hb))⟩
  have hcop43 : Nat.Coprime g4.prod g3.prod := coprime_of_nodup_append hnd_43 hp4 hp3
  have hcop435 : Nat.Coprime (g4.prod * g3.prod) g5.prod := by
    rw [← List.prod_append]
    exact coprime_of_nodup_append hnd_435
      (fun q hq => (List.mem_append.mp hq).elim (hp4 q) (hp3 q)) hp5
  have hcop0_435 : Nat.Coprime 1365 ((g4.prod * g3.prod) * g5.prod) := by
    rw [← h1365_eq, ← List.prod_append, ← List.prod_append]
    have hnd0_435 : ([3, 5, 7, 13] ++ ((g4 ++ g3) ++ g5)).Nodup :=
      List.nodup_append.mpr ⟨h0_split.1, hnd_435, fun a ha b hb => by
        rcases List.mem_append.mp hb with hb43 | hb5
        · rcases List.mem_append.mp hb43 with hb4 | hb3
          · exact h0_split.2.2 a ha b (List.mem_append.mpr (Or.inl hb4))
          · exact h0_split.2.2 a ha b (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hb3))))
        · exact h0_split.2.2 a ha b (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hb5))))))⟩
    exact coprime_of_nodup_append hnd0_435 hp1365
      (fun q hq => (List.mem_append.mp hq).elim (fun h => (List.mem_append.mp h).elim (hp4 q) (hp3 q)) (hp5 q))
  have hcop_b_cs : Nat.Coprime (1365 * ((g4.prod * g3.prod) * g5.prod)) (clustersMod cs) := by
    have heqL : 1365 * ((g4.prod * g3.prod) * g5.prod) = ([3, 5, 7, 13] ++ g4 ++ g3 ++ g5).prod := by
      simp only [List.prod_append, h1365_eq]; ring
    rw [heqL]
    exact coprime_of_nodup_append hall_nd
      (fun q hq => hprime_all q (List.mem_append.mpr (Or.inl hq))) hpcs
  have hcop_435_cs : Nat.Coprime ((g4.prod * g3.prod) * g5.prod) (clustersMod cs) :=
    (Nat.coprime_mul_iff_left.mp hcop_b_cs).2
  have hcop_0_rest : Nat.Coprime 1365 (((g4.prod * g3.prod) * g5.prod) * clustersMod cs) :=
    hcop0_435.mul_right (Nat.coprime_mul_iff_left.mp hcop_b_cs).1
  have hM_eq : M = 1365 * (((g4.prod * g3.prod) * g5.prod) * clustersMod cs) := by
    simp only [M, allQs, clustersMod, List.prod_append, List.prod_cons, List.prod_nil]; ring
  have hM_b_eq : M = (1365 * ((g4.prod * g3.prod) * g5.prod)) * clustersMod cs := by
    rw [hM_eq]; ring
  have : NeZero M := ⟨(prod_pos_of_forall_prime hprime_all).ne'⟩
  have hM4_pos : 0 < g4.prod := prod_pos_of_forall_prime hp4
  have hM3_pos : 0 < g3.prod := prod_pos_of_forall_prime hp3
  have hM5_pos : 0 < g5.prod := prod_pos_of_forall_prime hp5
  have hM435_pos : 0 < (g4.prod * g3.prod) * g5.prod := Nat.mul_pos (Nat.mul_pos hM4_pos hM3_pos) hM5_pos
  have hMcs_pos : 0 < clustersMod cs := clustersMod_pos (fun c hc q hq => hpcs q (List.mem_flatMap.mpr ⟨c, hc, hq⟩))
  have hMb_pos : 0 < 1365 * ((g4.prod * g3.prod) * g5.prod) := Nat.mul_pos (by omega) hM435_pos
  have : NeZero g4.prod := ⟨hM4_pos.ne'⟩
  have : NeZero g3.prod := ⟨hM3_pos.ne'⟩
  have : NeZero g5.prod := ⟨hM5_pos.ne'⟩
  have : NeZero (g4.prod * g3.prod) := ⟨(Nat.mul_pos hM4_pos hM3_pos).ne'⟩
  have : NeZero ((g4.prod * g3.prod) * g5.prod) := ⟨hM435_pos.ne'⟩
  have : NeZero (1365 * ((g4.prod * g3.prod) * g5.prod)) := ⟨hMb_pos.ne'⟩
  have : NeZero (clustersMod cs) := ⟨hMcs_pos.ne'⟩
  have : NeZero (((g4.prod * g3.prod) * g5.prod) * clustersMod cs) := ⟨(Nat.mul_pos hM435_pos hMcs_pos).ne'⟩
  have htot_eq : M.totient = (allQs.map (fun q => q - 1)).prod := totient_prod_primes hall_nd hprime_all
  have htot_pos : 0 < M.totient := Nat.totient_pos.mpr (prod_pos_of_forall_prime hprime_all)
  have hlog2_lb : (6931471803 : ℝ) / (10000000000 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hB_le : (M : ℝ) / ((720 : ℝ) * (M.totient : ℝ) * Real.log 2) ≤ (K_num : ℝ) / (K_den : ℝ) := by
    have hK_boundR : (M : ℝ) * (10000000000 : ℝ) * (K_den : ℝ) ≤
        (K_num : ℝ) * (720 : ℝ) * (M.totient : ℝ) * (6931471803 : ℝ) := by
      rw [htot_eq]; exact_mod_cast hK_bound
    have hstep1 : (M : ℝ) * (K_den : ℝ) ≤ (K_num : ℝ) * ((720 : ℝ) * (M.totient : ℝ) * Real.log 2) := by
      have h1 : (M : ℝ) * (K_den : ℝ) ≤
          (K_num : ℝ) * (720 : ℝ) * (M.totient : ℝ) * ((6931471803 : ℝ) / (10000000000 : ℝ)) := by
        linarith
      have h2 : (K_num : ℝ) * (720 : ℝ) * (M.totient : ℝ) * ((6931471803 : ℝ) / (10000000000 : ℝ)) ≤
          (K_num : ℝ) * (720 : ℝ) * (M.totient : ℝ) * Real.log 2 := by
        have hnn : 0 ≤ (K_num : ℝ) * (720 : ℝ) * (M.totient : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left hlog2_lb.le hnn
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact hstep1
  have hpow4_prod : (2 : ZMod g4.prod) ^ 48 = 1 := two_pow_eq_one_prod hnd_g4 hp4 hpow4
  have hpow3_prod : (2 : ZMod g3.prod) ^ 36 = 1 := two_pow_eq_one_prod hnd_g3 hp3 hpow3
  have hpow5_prod : (2 : ZMod g5.prod) ^ 60 = 1 := two_pow_eq_one_prod hnd_g5 hp5 hpow5
  have hpow0_prod : (2 : ZMod 1365) ^ 12 = 1 := by decide +kernel
  have hpow_b : (2 : ZMod (1365 * ((g4.prod * g3.prod) * g5.prod))) ^ 720 = 1 := by
    apply (ZMod.chineseRemainder hcop0_435).injective
    ext
    · rw [chineseRemainder_fst, chineseRemainder_fst, map_pow, map_ofNat, map_one]
      change (2 : ZMod 1365) ^ (12 * 60) = 1
      rw [pow_mul, hpow0_prod, one_pow]
    · rw [chineseRemainder_snd, chineseRemainder_snd, map_pow, map_ofNat, map_one]
      apply (ZMod.chineseRemainder hcop435).injective
      ext
      · rw [chineseRemainder_fst, chineseRemainder_fst, map_pow, map_ofNat, map_one]
        apply (ZMod.chineseRemainder hcop43).injective
        ext
        · rw [chineseRemainder_fst, chineseRemainder_fst, map_pow, map_ofNat, map_one]
          change (2 : ZMod g4.prod) ^ (48 * 15) = 1
          rw [pow_mul, hpow4_prod, one_pow]
        · rw [chineseRemainder_snd, chineseRemainder_snd, map_pow, map_ofNat, map_one]
          change (2 : ZMod g3.prod) ^ (36 * 20) = 1
          rw [pow_mul, hpow3_prod, one_pow]
      · rw [chineseRemainder_snd, chineseRemainder_snd, map_pow, map_ofNat, map_one]
        change (2 : ZMod g5.prod) ^ (60 * 12) = 1
        rw [pow_mul, hpow5_prod, one_pow]
  have hcop_720_cs : Nat.Coprime 720 (clustersPer cs) := by
    have h1 : ∀ l : List ℕ, (∀ m ∈ l, Nat.Coprime 720 m) → Nat.Coprime 720 l.prod := by
      intro l hl; induction l with | nil => simp | cons x xs ih => rw [List.prod_cons]; exact (hl x (by simp)).mul_right (ih fun y hy => hl y (by simp [hy]))
    exact h1 (cs.map Prod.fst) (fun m hm => by rcases List.mem_map.mp hm with ⟨c, hc, rfl⟩; exact (hcs c hc).2.1)
  have hstep720 : step ∣ 720 := dvd_trans hstep12 (by decide +kernel)
  have hcs_full : ∀ c ∈ cs, c.1.Prime ∧ Nat.Coprime step c.1 ∧
      ∀ q ∈ c.2, q.Prime ∧ (2 : ZMod q) ^ (step * c.1) = 1 ∧ (2 : ZMod q) ^ step ≠ 1 := by
    intro c hc
    have hci := hcs c hc
    refine ⟨hci.1, Nat.Coprime.coprime_dvd_left hstep720 hci.2.1, fun q hq => ?_⟩
    exact ⟨hpcs q (List.mem_flatMap.mpr ⟨c, hc, hq⟩), hci.2.2 q hq⟩
  let eM : ZMod M ≃+* ZMod (1365 * (((g4.prod * g3.prod) * g5.prod) * clustersMod cs)) :=
    ZMod.ringEquivCongr hM_eq
  let eMb : ZMod M ≃+* ZMod ((1365 * ((g4.prod * g3.prod) * g5.prod)) * clustersMod cs) :=
    ZMod.ringEquivCongr hM_b_eq
  have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (prod_pos_of_forall_prime hprime_all)
  have hlifted_eq :
      (M : ℝ) * (W : ℝ) * liftedSum 1365 M T hdvd a₀ =
      ∑ a4 : ZMod g4.prod, ∑ a3 : ZMod g3.prod, ∑ a5 : ZMod g5.prod,
        (W : ℝ) * ∑ a_cs : ZMod (clustersMod cs),
          min ((1 : ℝ) / 2)
            (((M : ℝ) / ((720 : ℝ) * (M.totient : ℝ) * Real.log 2)) *
              (survCount ((1365 * ((g4.prod * g3.prod) * g5.prod)) * clustersMod cs) (720 * clustersPer cs)
                ((ZMod.chineseRemainder hcop_b_cs).symm
                  ((ZMod.chineseRemainder hcop0_435).symm
                    (a₀, (ZMod.chineseRemainder hcop435).symm ((ZMod.chineseRemainder hcop43).symm (a4, a3), a5)),
                   a_cs)) : ℝ) / (clustersPer cs : ℝ)) := by
    unfold liftedSum
    rw [Finset.mul_sum]
    let A := (Finset.univ : Finset (ZMod M)).filter (fun a => ZMod.castHom hdvd (ZMod 1365) a = a₀)
    have hbij :
        ∑ a ∈ A, (M : ℝ) * (W : ℝ) * min ((1 : ℝ) / (2 * (M : ℝ)))
          ((survCount M T a : ℝ) / ((T : ℝ) * (M.totient : ℝ) * Real.log 2)) =
        ∑ x : ZMod (((g4.prod * g3.prod) * g5.prod) * clustersMod cs),
          (W : ℝ) * min ((1 : ℝ) / 2)
            (((M : ℝ) / ((720 : ℝ) * (M.totient : ℝ) * Real.log 2)) *
              (survCount M T (eM.symm ((ZMod.chineseRemainder hcop_0_rest).symm (a₀, x))) : ℝ) / (clustersPer cs : ℝ)) := by
      symm
      refine Finset.sum_bij (fun x _ => eM.symm ((ZMod.chineseRemainder hcop_0_rest).symm (a₀, x))) ?_ ?_ ?_ ?_
      · intro x _
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        have hcomp : (ZMod.castHom hdvd (ZMod 1365)).comp eM.symm.toRingHom =
            ZMod.castHom (dvd_mul_right 1365 _) (ZMod 1365) := zmod_ringHom_eq _ _
        change ((ZMod.castHom hdvd (ZMod 1365)).comp eM.symm.toRingHom) _ = a₀
        rw [hcomp, chineseRemainder_symm_cast_left]
      · intro x₁ _ x₂ _ heq
        have h1 := (ZMod.chineseRemainder hcop_0_rest).symm.injective (eM.symm.injective heq)
        exact congrArg Prod.snd h1
      · intro a ha
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        refine ⟨((ZMod.chineseRemainder hcop_0_rest) (eM a)).2, Finset.mem_univ _, ?_⟩
        have hfst : ((ZMod.chineseRemainder hcop_0_rest) (eM a)).1 = a₀ := by
          rw [chineseRemainder_fst]
          have hcomp : (ZMod.castHom (dvd_mul_right 1365 _) (ZMod 1365)).comp eM.toRingHom =
              ZMod.castHom hdvd (ZMod 1365) := zmod_ringHom_eq _ _
          change ((ZMod.castHom (dvd_mul_right 1365 _) (ZMod 1365)).comp eM.toRingHom) a = a₀
          rw [hcomp, ha]
        rw [← hfst, Prod.mk.eta, (ZMod.chineseRemainder hcop_0_rest).symm_apply_apply, eM.symm_apply_apply]
      · intro x _
        have hmul_min :
            (M : ℝ) * (W : ℝ) * min ((1 : ℝ) / (2 * (M : ℝ)))
              ((survCount M T (eM.symm ((ZMod.chineseRemainder hcop_0_rest).symm (a₀, x))) : ℝ) /
                ((T : ℝ) * (M.totient : ℝ) * Real.log 2)) =
            (W : ℝ) * ((M : ℝ) * min ((1 : ℝ) / (2 * (M : ℝ)))
              ((survCount M T (eM.symm ((ZMod.chineseRemainder hcop_0_rest).symm (a₀, x))) : ℝ) /
                ((T : ℝ) * (M.totient : ℝ) * Real.log 2))) := by ring
        rw [hmul_min, mul_min_of_nonneg _ _ hMposR.le]
        congr 1; congr 1
        · field_simp [hMposR.ne']
        · have hTpos : (0 : ℝ) < (clustersPer cs : ℝ) :=
            Nat.cast_pos.mpr (clustersPer_pos (fun c hc => (hcs c hc).1))
          simp only [T, Nat.cast_mul]; field_simp [hTpos.ne', hlog2_pos.ne']; push_cast; ring
    rw [hbij, sum_zmod_mul_eq hcop_435_cs, sum_zmod_mul_eq hcop435, sum_zmod_mul_eq hcop43]
    refine Finset.sum_congr rfl fun a4 _ => Finset.sum_congr rfl fun a3 _ =>
      Finset.sum_congr rfl fun a5 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a_cs _ => ?_
    have heMb_eq :
        eMb (eM.symm ((ZMod.chineseRemainder hcop_0_rest).symm
          (a₀, (ZMod.chineseRemainder hcop_435_cs).symm
            ((ZMod.chineseRemainder hcop435).symm ((ZMod.chineseRemainder hcop43).symm (a4, a3), a5), a_cs)))) =
        (ZMod.chineseRemainder hcop_b_cs).symm
          ((ZMod.chineseRemainder hcop0_435).symm
            (a₀, (ZMod.chineseRemainder hcop435).symm ((ZMod.chineseRemainder hcop43).symm (a4, a3), a5)), a_cs) := by
      let a435 := (ZMod.chineseRemainder hcop435).symm ((ZMod.chineseRemainder hcop43).symm (a4, a3), a5)
      apply (ZMod.chineseRemainder hcop_b_cs).injective
      rw [(ZMod.chineseRemainder hcop_b_cs).apply_symm_apply]
      ext
      · apply (ZMod.chineseRemainder hcop0_435).injective
        rw [(ZMod.chineseRemainder hcop0_435).apply_symm_apply]
        ext
        · have hc : (ZMod.castHom (dvd_mul_right 1365 _) (ZMod 1365)).comp
              ((ZMod.castHom (dvd_mul_right _ (clustersMod cs)) (ZMod _)).comp (eMb.toRingHom.comp eM.symm.toRingHom)) =
              ZMod.castHom (dvd_mul_right 1365 _) (ZMod 1365) := zmod_ringHom_eq _ _
          rw [chineseRemainder_fst, chineseRemainder_fst]
          change ((ZMod.castHom (dvd_mul_right 1365 _) (ZMod 1365)).comp
            ((ZMod.castHom (dvd_mul_right _ (clustersMod cs)) (ZMod _)).comp (eMb.toRingHom.comp eM.symm.toRingHom))) _ = a₀
          rw [hc, chineseRemainder_symm_cast_left]
        · have hc : (ZMod.castHom (dvd_mul_left _ 1365) (ZMod _)).comp
              ((ZMod.castHom (dvd_mul_right _ (clustersMod cs)) (ZMod _)).comp (eMb.toRingHom.comp eM.symm.toRingHom)) =
              (ZMod.castHom (dvd_mul_right _ (clustersMod cs)) (ZMod _)).comp
                (ZMod.castHom (dvd_mul_left _ 1365) (ZMod _)) := zmod_ringHom_eq _ _
          rw [chineseRemainder_snd, chineseRemainder_fst]
          change ((ZMod.castHom (dvd_mul_left _ 1365) (ZMod _)).comp
            ((ZMod.castHom (dvd_mul_right _ (clustersMod cs)) (ZMod _)).comp (eMb.toRingHom.comp eM.symm.toRingHom))) _ = a435
          rw [hc, RingHom.comp_apply, chineseRemainder_symm_cast_right, chineseRemainder_symm_cast_left]
      · have hc : (ZMod.castHom (dvd_mul_left (clustersMod cs) _) (ZMod (clustersMod cs))).comp
            (eMb.toRingHom.comp eM.symm.toRingHom) =
            (ZMod.castHom (dvd_mul_left (clustersMod cs) _) (ZMod (clustersMod cs))).comp
              (ZMod.castHom (dvd_mul_left _ 1365) (ZMod _)) := zmod_ringHom_eq _ _
        rw [chineseRemainder_snd]
        change ((ZMod.castHom (dvd_mul_left (clustersMod cs) _) (ZMod (clustersMod cs))).comp
          (eMb.toRingHom.comp eM.symm.toRingHom)) _ = a_cs
        rw [hc, RingHom.comp_apply, chineseRemainder_symm_cast_right, chineseRemainder_symm_cast_right]
    have hsc_eq : survCount M T (eM.symm ((ZMod.chineseRemainder hcop_0_rest).symm
        (a₀, (ZMod.chineseRemainder hcop_435_cs).symm
          ((ZMod.chineseRemainder hcop435).symm ((ZMod.chineseRemainder hcop43).symm (a4, a3), a5), a_cs)))) =
        survCount ((1365 * ((g4.prod * g3.prod) * g5.prod)) * clustersMod cs) (720 * clustersPer cs)
          ((ZMod.chineseRemainder hcop_b_cs).symm
            ((ZMod.chineseRemainder hcop0_435).symm
              (a₀, (ZMod.chineseRemainder hcop435).symm ((ZMod.chineseRemainder hcop43).symm (a4, a3), a5)), a_cs)) := by
      classical
      let xM : ZMod M := eM.symm ((ZMod.chineseRemainder hcop_0_rest).symm
        (a₀, (ZMod.chineseRemainder hcop_435_cs).symm
          ((ZMod.chineseRemainder hcop435).symm ((ZMod.chineseRemainder hcop43).symm (a4, a3), a5), a_cs)))
      change survCount M T xM = _
      rw [← heMb_eq, survCount_def, survCount_def]
      congr 1; ext r; simp only [Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      have hmap : eMb (xM - (2 : ZMod M) ^ r) = eMb xM - (2 : ZMod ((1365 * ((g4.prod * g3.prod) * g5.prod)) * clustersMod cs)) ^ r := by
        rw [map_sub, map_pow, map_ofNat]
      rw [← hmap]
      exact (MulEquiv.isUnit_map eMb.toMulEquiv).symm
    rw [hsc_eq]
  have hinner_le :
      (M : ℝ) * (W : ℝ) * liftedSum 1365 M T hdvd a₀ ≤
      (clustersMod cs : ℝ) / ((2 * K_den * S : ℕ) : ℝ) *
        ∑ a4 : ZMod g4.prod, ∑ a3 : ZMod g3.prod, ∑ a5 : ZMod g5.prod,
          (evalDistInt (K_num * survCount (1365 * ((g4.prod * g3.prod) * g5.prod)) 720
            ((ZMod.chineseRemainder hcop0_435).symm
              (a₀, (ZMod.chineseRemainder hcop435).symm ((ZMod.chineseRemainder hcop43).symm (a4, a3), a5))))
            K_den S z_final : ℝ) := by
    rw [hlifted_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun a4 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a3 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a5 _ => ?_
    set a_b := (ZMod.chineseRemainder hcop0_435).symm
      (a₀, (ZMod.chineseRemainder hcop435).symm ((ZMod.chineseRemainder hcop43).symm (a4, a3), a5))
    have hdiv_b : ∀ r < 720, IsUnit (a_b - (2 : ZMod (1365 * ((g4.prod * g3.prod) * g5.prod))) ^ r) → step ∣ r := by
      intro r _ hu
      have hu0 := (isUnit_zmod_mul_iff hcop0_435 _).mp hu
      have h0 : ZMod.castHom (dvd_mul_right 1365 _) (ZMod 1365) (a_b - (2 : ZMod _) ^ r) = a₀ - (2 : ZMod 1365) ^ r := by
        rw [map_sub, map_pow, map_ofNat, chineseRemainder_symm_cast_left]
      rw [h0, ← pow_eq_of_mod_eq hpow0_prod (Nat.mod_mod r 12)] at hu0
      have hmem := (ha₀ (r % 12) (Nat.mod_lt r (by omega))).mp hu0.1
      have hdvd_mod : step ∣ r % 12 := by
        rcases hmem with ⟨hb0, hs⟩ | ⟨hb1, hs⟩ | ⟨hb2, hs⟩
        · rw [hs]; exact hs_step.1 hb0
        · rw [hs]; exact hs_step.2.1 hb1
        · rw [hs]; exact hs_step.2.2 hb2
      rw [← Nat.div_add_mod r 12]
      exact dvd_add (dvd_mul_of_dvd_left hstep12 _) hdvd_mod
    have hj := sum_clusters_le_runJensen128 (W := W) (A := (1 : ℝ) / 2)
      (B := (M : ℝ) / ((720 : ℝ) * (M.totient : ℝ) * Real.log 2))
      (by omega) hstep720 hS cs hnd_m hnd_csq
      hcop_b_cs hcop_720_cs hcs_full hpow_b a_b hdiv_b (by positivity) (by positivity)
    have hmono : evalDist ((1 : ℝ) / 2)
        (((M : ℝ) / ((720 : ℝ) * (M.totient : ℝ) * Real.log 2)) * (survCount _ 720 a_b : ℝ)) S z_final ≤
        evalDist ((1 : ℝ) / 2) (((K_num * survCount _ 720 a_b : ℕ) : ℝ) / (K_den : ℝ)) S z_final := by
      apply evalDist_mono_B
      calc ((M : ℝ) / ((720 : ℝ) * (M.totient : ℝ) * Real.log 2)) * (survCount _ 720 a_b : ℝ)
          ≤ ((K_num : ℝ) / (K_den : ℝ)) * (survCount _ 720 a_b : ℝ) :=
            mul_le_mul_of_nonneg_right hB_le (Nat.cast_nonneg _)
        _ = ((K_num * survCount _ 720 a_b : ℕ) : ℝ) / (K_den : ℝ) := by push_cast; ring
    have heval := evalDist_eq_evalDistInt (K_num * survCount _ 720 a_b) K_den S hK_den hS z_final
    calc _ ≤ (clustersMod cs : ℝ) * evalDist _ _ S z_final := hj
      _ ≤ (clustersMod cs : ℝ) * evalDist _ (((K_num * survCount _ 720 a_b : ℕ) : ℝ) / (K_den : ℝ)) S z_final :=
          mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _)
      _ = (clustersMod cs : ℝ) / ((2 * K_den * S : ℕ) : ℝ) *
          (evalDistInt (K_num * survCount _ 720 a_b) K_den S z_final : ℝ) := by rw [heval]; ring
  let f : ℕ → ℕ := fun nu => evalDistInt (K_num * nu) K_den S z_final
  have htriple_eq :
      ∑ a4 : ZMod g4.prod, ∑ a3 : ZMod g3.prod, ∑ a5 : ZMod g5.prod,
        (f (survCount (1365 * ((g4.prod * g3.prod) * g5.prod)) 720
          ((ZMod.chineseRemainder hcop0_435).symm
            (a₀, (ZMod.chineseRemainder hcop435).symm ((ZMod.chineseRemainder hcop43).symm (a4, a3), a5)))) : ℝ) =
      (dotEval256 p43 p5 tab : ℝ) := by
    let c4 : ZMod g4.prod → Bool → ℕ → ℕ := fun a4 b s =>
      ((Finset.range 4).filter (fun j => ((if b then 15 else 0) / 2 ^ j) % 2 = 1 ∧ IsUnit (a4 - (2 : ZMod g4.prod) ^ (s + 12 * j)))).card
    let c3 : ZMod g3.prod → Bool → ℕ → ℕ := fun a3 b s =>
      ((Finset.range 3).filter (fun j => ((if b then 7 else 0) / 2 ^ j) % 2 = 1 ∧ IsUnit (a3 - (2 : ZMod g3.prod) ^ (s + 12 * j)))).card
    let c5 : ZMod g5.prod → Bool → ℕ → ℕ := fun a5 b s =>
      ((Finset.range 5).filter (fun j => ((if b then 31 else 0) / 2 ^ j) % 2 = 1 ∧ IsUnit (a5 - (2 : ZMod g5.prod) ^ (s + 12 * j)))).card
    have h1 : ∀ (a4 : ZMod g4.prod) (a3 : ZMod g3.prod) (a5 : ZMod g5.prod),
        survCount (1365 * ((g4.prod * g3.prod) * g5.prod)) 720
          ((ZMod.chineseRemainder hcop0_435).symm
            (a₀, (ZMod.chineseRemainder hcop435).symm ((ZMod.chineseRemainder hcop43).symm (a4, a3), a5))) =
        c4 a4 b0 s0 * c3 a3 b0 s0 * c5 a5 b0 s0 +
        c4 a4 b1 s1 * c3 a3 b1 s1 * c5 a5 b1 s1 +
        c4 a4 b2 s2 * c3 a3 b2 s2 * c5 a5 b2 s2 :=
      fun a4 a3 a5 => survCount_base720_eq hcop43 hcop435 hcop0_435 hpow4_prod hpow3_prod hpow5_prod
        s0 s1 s2 hs0 hs1 hs2 hs01 hs02 hs12 b0 b1 b2 a₀ ha₀ a4 a3 a5
    simp_rw [h1]
    have hstep5 : ∀ (a4 : ZMod g4.prod) (a3 : ZMod g3.prod),
        ∑ a5 : ZMod g5.prod,
          (f (c4 a4 b0 s0 * c3 a3 b0 s0 * c5 a5 b0 s0 +
              c4 a4 b1 s1 * c3 a3 b1 s1 * c5 a5 b1 s1 +
              c4 a4 b2 s2 * c3 a3 b2 s2 * c5 a5 b2 s2) : ℝ) =
        (p5.map fun b => (b.2 : ℝ) *
          (f (c4 a4 b0 s0 * c3 a3 b0 s0 * b.1.1 +
              c4 a4 b1 s1 * c3 a3 b1 s1 * b.1.2.1 +
              c4 a4 b2 s2 * c3 a3 b2 s2 * b.1.2.2) : ℝ)).sum := by
      intro a4 a3
      exact sum_baseGroup_eq_foldBaseProfile3 (qs := g5) (kFactor := 5)
        (s0 := s0) (s1 := s1) (s2 := s2)
        (m0 := if b0 then 31 else 0) (m1 := if b1 then 31 else 0) (m2 := if b2 then 31 else 0)
        (by omega) (by cases b0 <;> decide) (by cases b1 <;> decide) (by cases b2 <;> decide)
        (by omega) (by omega) (by omega) hnd_g5 hp5
        (fun t5 => (f (c4 a4 b0 s0 * c3 a3 b0 s0 * t5.1 +
                       c4 a4 b1 s1 * c3 a3 b1 s1 * t5.2.1 +
                       c4 a4 b2 s2 * c3 a3 b2 s2 * t5.2.2) : ℝ))
    simp_rw [hstep5]
    have hstep3 : ∀ (a4 : ZMod g4.prod),
        ∑ a3 : ZMod g3.prod,
          (p5.map fun b => (b.2 : ℝ) *
            (f (c4 a4 b0 s0 * c3 a3 b0 s0 * b.1.1 +
                c4 a4 b1 s1 * c3 a3 b1 s1 * b.1.2.1 +
                c4 a4 b2 s2 * c3 a3 b2 s2 * b.1.2.2) : ℝ)).sum =
        (p3.map fun r3 => (r3.2 : ℝ) *
          (p5.map fun b => (b.2 : ℝ) *
            (f (c4 a4 b0 s0 * r3.1.1 * b.1.1 +
                c4 a4 b1 s1 * r3.1.2.1 * b.1.2.1 +
                c4 a4 b2 s2 * r3.1.2.2 * b.1.2.2) : ℝ)).sum).sum := by
      intro a4
      exact sum_baseGroup_eq_foldBaseProfile3 (qs := g3) (kFactor := 3)
        (s0 := s0) (s1 := s1) (s2 := s2)
        (m0 := if b0 then 7 else 0) (m1 := if b1 then 7 else 0) (m2 := if b2 then 7 else 0)
        (by omega) (by cases b0 <;> decide) (by cases b1 <;> decide) (by cases b2 <;> decide)
        (by omega) (by omega) (by omega) hnd_g3 hp3
        (fun t3 => (p5.map fun b => (b.2 : ℝ) *
          (f (c4 a4 b0 s0 * t3.1 * b.1.1 +
              c4 a4 b1 s1 * t3.2.1 * b.1.2.1 +
              c4 a4 b2 s2 * t3.2.2 * b.1.2.2) : ℝ)).sum)
    simp_rw [hstep3]
    have hstep4 :
        ∑ a4 : ZMod g4.prod,
          (p3.map fun r3 => (r3.2 : ℝ) *
            (p5.map fun b => (b.2 : ℝ) *
              (f (c4 a4 b0 s0 * r3.1.1 * b.1.1 +
                  c4 a4 b1 s1 * r3.1.2.1 * b.1.2.1 +
                  c4 a4 b2 s2 * r3.1.2.2 * b.1.2.2) : ℝ)).sum).sum =
        (p4.map fun a => (a.2 : ℝ) * (p3.map fun r3 => (r3.2 : ℝ) *
          (p5.map fun b => (b.2 : ℝ) *
            (f (a.1.1 * r3.1.1 * b.1.1 + a.1.2.1 * r3.1.2.1 * b.1.2.1 + a.1.2.2 * r3.1.2.2 * b.1.2.2) : ℝ)).sum).sum).sum :=
      sum_baseGroup_eq_foldBaseProfile3 (qs := g4) (kFactor := 4)
        (s0 := s0) (s1 := s1) (s2 := s2)
        (m0 := if b0 then 15 else 0) (m1 := if b1 then 15 else 0) (m2 := if b2 then 15 else 0)
        (by omega) (by cases b0 <;> decide) (by cases b1 <;> decide) (by cases b2 <;> decide)
        (by omega) (by omega) (by omega) hnd_g4 hp4
        (fun t4 => (p3.map fun r3 => (r3.2 : ℝ) *
          (p5.map fun b => (b.2 : ℝ) *
            (f (t4.1 * r3.1.1 * b.1.1 + t4.2.1 * r3.1.2.1 * b.1.2.1 + t4.2.2 * r3.1.2.2 * b.1.2.2) : ℝ)).sum).sum)
    rw [hstep4]
    have hmul_sum : ∀ (c : ℝ) (xs : List ((ℕ × ℕ × ℕ) × ℕ)) (G : (ℕ × ℕ × ℕ) × ℕ → ℝ),
        c * (xs.map G).sum = (xs.map fun x => c * G x).sum := by
      intro c xs G; induction xs with | nil => simp | cons x t ih => simp [mul_add, ih]
    have hp43_eq :
        (p4.map fun a => (a.2 : ℝ) * (p3.map fun c3 => (c3.2 : ℝ) *
          (p5.map fun b => (b.2 : ℝ) *
            (f (a.1.1 * c3.1.1 * b.1.1 + a.1.2.1 * c3.1.2.1 * b.1.2.1 + a.1.2.2 * c3.1.2.2 * b.1.2.2) : ℝ)).sum).sum).sum =
        (p43.map fun a => (a.2 : ℝ) * (p5.map fun b => (b.2 : ℝ) *
          (f (a.1.1 * b.1.1 + a.1.2.1 * b.1.2.1 + a.1.2.2 * b.1.2.2) : ℝ)).sum).sum := by
      dsimp only [p43]
      rw [evalKV_mulProfile3 p4 p3 (fun t =>
        (p5.map fun b => (b.2 : ℝ) * (f (t.1 * b.1.1 + t.2.1 * b.1.2.1 + t.2.2 * b.1.2.2) : ℝ)).sum)]
      apply congrArg List.sum
      refine List.map_congr_left fun a _ => ?_
      rw [hmul_sum]
      apply congrArg List.sum
      refine List.map_congr_left fun c3 _ => by push_cast; ring
    rw [hp43_eq]
    have hb4 : ∀ a ∈ p4, a.1.1 ≤ 4 ∧ a.1.2.1 ≤ 4 ∧ a.1.2.2 ≤ 4 :=
      foldBaseProfile3_bdd g4 4 s0 s1 s2 _ _ _
    have hb3 : ∀ a ∈ p3, a.1.1 ≤ 3 ∧ a.1.2.1 ≤ 3 ∧ a.1.2.2 ≤ 3 :=
      foldBaseProfile3_bdd g3 3 s0 s1 s2 _ _ _
    have hb5 : ∀ b ∈ p5, b.1.1 ≤ 5 ∧ b.1.2.1 ≤ 5 ∧ b.1.2.2 ≤ 5 :=
      foldBaseProfile3_bdd g5 5 s0 s1 s2 _ _ _
    have hb43 : ∀ a ∈ p43, a.1.1 ≤ 12 ∧ a.1.2.1 ≤ 12 ∧ a.1.2.2 ≤ 12 :=
      mulProfile3_bdd hb4 hb3
    have hbdd : ∀ a ∈ p43, ∀ b ∈ p5, a.1.1 * b.1.1 + a.1.2.1 * b.1.2.1 + a.1.2.2 * b.1.2.2 < 256 := by
      intro a ha b hb
      have h1 := hb43 a ha
      have h2 := hb5 b hb
      have m1 := Nat.mul_le_mul h1.1 h2.1
      have m2 := Nat.mul_le_mul h1.2.1 h2.2.1
      have m3 := Nat.mul_le_mul h1.2.2 h2.2.2
      omega
    change _ = ((dotEval256 p43 p5 (build256 f) : ℕ) : ℝ)
    rw [dotEval256_eq_sum p43 p5 f hbdd]
    apply congrArg List.sum
    refine List.map_congr_left fun a _ => ?_
    rw [hmul_sum]
    apply congrArg List.sum
    refine List.map_congr_left fun b _ => by push_cast; ring
  rw [htriple_eq] at hinner_le
  have hden_pos : (0 : ℝ) < ((1365 * (g4.prod * g3.prod * g5.prod) * 2 * K_den * S * W : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hden_pos]
  have hMW_pos : (0 : ℝ) < (M : ℝ) * (W : ℝ) := by positivity
  have hM_splitR : (M : ℝ) = ((1365 * (g4.prod * g3.prod * g5.prod) : ℕ) : ℝ) * (clustersMod cs : ℝ) := by
    rw [hM_b_eq]; push_cast; ring
  have h2KS_pos : (0 : ℝ) < ((2 * K_den * S : ℕ) : ℝ) := by positivity
  have hMcs_posR : (0 : ℝ) < (clustersMod cs : ℝ) := Nat.cast_pos.mpr hMcs_pos
  have hmul_both := mul_le_mul_of_nonneg_left hinner_le h2KS_pos.le
  have hL : ((2 * K_den * S : ℕ) : ℝ) * ((M : ℝ) * (W : ℝ) * liftedSum 1365 M T hdvd a₀) =
      (clustersMod cs : ℝ) * (liftedSum 1365 M T hdvd a₀ *
        ((1365 * (g4.prod * g3.prod * g5.prod) * 2 * K_den * S * W : ℕ) : ℝ)) := by
    rw [hM_splitR]; push_cast; ring
  have hR : ((2 * K_den * S : ℕ) : ℝ) *
      ((clustersMod cs : ℝ) / ((2 * K_den * S : ℕ) : ℝ) * (dotEval256 p43 p5 tab : ℝ)) =
      (clustersMod cs : ℝ) * (dotEval256 p43 p5 tab : ℝ) := by
    rw [← mul_assoc, mul_div_cancel₀ _ h2KS_pos.ne']
  rw [hL, hR] at hmul_both
  exact le_of_mul_le_mul_left hmul_both hMcs_posR


@[expose] public def mask12 (n : ℕ) : ℕ :=
  (List.range 12).foldl (fun acc s =>
    match (n + 1365 - (2 ^ s) % 1365) % 1365 with
    | d => if Nat.gcd d 1365 == 1 then acc + 2 ^ s else acc) 0

@[expose] public def rot12 (t m : ℕ) : ℕ :=
  (List.range 12).foldl (fun acc s =>
    if (m / 2 ^ s) % 2 == 1 then acc + 2 ^ ((s + t) % 12) else acc) 0

@[expose] public def findShift12 (target m : ℕ) : ℕ :=
  (List.range 12).foldl (fun acc t =>
    if acc < 12 then acc else if rot12 t target == m then t else 12) 12

@[expose] public def classify1365 (n : ℕ) : ℕ × ℕ :=
  match mask12 n with
  | m =>
    match findShift12 1 m with
    | t0 => if t0 < 12 then (0, t0) else
      match findShift12 17 m with
      | t1 => if t1 < 12 then (1, t1) else
        match findShift12 273 m with
        | t2 => if t2 < 12 then (2, t2) else
          match findShift12 69 m with
          | t3 => if t3 < 12 then (3, t3) else
            match findShift12 81 m with
            | t4 => if t4 < 12 then (4, t4) else (5, 0)

public lemma isUnit_1365_sub_two_pow_iff (a₀ : ZMod 1365) {s : ℕ} (hs : s < 12) :
    IsUnit (a₀ - (2 : ZMod 1365) ^ s) ↔ (mask12 a₀.val / 2 ^ s) % 2 = 1 := by
  have hbit : ∀ k j, j < k →
      (((List.range k).foldl (fun acc r =>
        match (a₀.val + 1365 - (2 ^ r) % 1365) % 1365 with
        | d => if Nat.gcd d 1365 == 1 then acc + 2 ^ r else acc) 0) / 2 ^ j) % 2 =
      if Nat.gcd ((a₀.val + 1365 - (2 ^ j) % 1365) % 1365) 1365 = 1 then 1 else 0 := by
    intro k
    induction k with
    | zero => intro j hj; omega
    | succ k' ih =>
      intro j hj
      have hlt : (List.range k').foldl (fun acc r =>
          match (a₀.val + 1365 - (2 ^ r) % 1365) % 1365 with
          | d => if Nat.gcd d 1365 == 1 then acc + 2 ^ r else acc) 0 < 2 ^ k' := by
        clear ih hj
        induction k' with
        | zero => simp
        | succ r ihr =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pow_succ']
          dsimp only at ihr ⊢
          split_ifs <;> omega
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      by_cases hjk : j < k'
      · by_cases hg : (Nat.gcd ((a₀.val + 1365 - (2 ^ k') % 1365) % 1365) 1365 == 1) = true
        · simp only [hg, ↓reduceIte]
          rcases Nat.pow_dvd_pow 2 hjk with ⟨c, hc⟩
          have h1' : 2 ^ k' = 2 ^ j * (2 * c) := by rw [hc, pow_succ]; ring
          rw [h1', Nat.add_mul_div_left _ _ (by positivity)]
          have hmod2 : ∀ u, (u + 2 * c) % 2 = u % 2 := fun u => by omega
          rw [hmod2]; exact ih j hjk
        · have hf : (Nat.gcd ((a₀.val + 1365 - (2 ^ k') % 1365) % 1365) 1365 == 1) = false :=
            Bool.eq_false_iff.mpr hg
          simp only [hf, Bool.false_eq_true, ↓reduceIte]
          exact ih j hjk
      · have hjeq : j = k' := by omega
        subst hjeq
        have hdiv0 := Nat.div_eq_of_lt hlt
        by_cases hg : Nat.gcd ((a₀.val + 1365 - (2 ^ j) % 1365) % 1365) 1365 = 1
        · simp only [hg, beq_self_eq_true, ↓reduceIte]
          set acc0 := (List.range j).foldl (fun acc r =>
            match (a₀.val + 1365 - (2 ^ r) % 1365) % 1365 with
            | d => if Nat.gcd d 1365 == 1 then acc + 2 ^ r else acc) 0
          have h1' : (acc0 + 2 ^ j) / 2 ^ j = 1 := by
            have := Nat.add_div_right acc0 (show 0 < 2 ^ j by positivity)
            omega
          rw [h1']
        · have hf : (Nat.gcd ((a₀.val + 1365 - (2 ^ j) % 1365) % 1365) 1365 == 1) = false := beq_false_of_ne hg
          simp only [hf, Bool.false_eq_true, hg, ↓reduceIte, hdiv0]
  unfold mask12
  rw [hbit 12 s hs]
  have hcast : (((a₀.val + 1365 - (2 ^ s) % 1365) % 1365 : ℕ) : ZMod 1365) = a₀ - (2 : ZMod 1365) ^ s := by
    have hlt : (2 ^ s) % 1365 < 1365 := Nat.mod_lt _ (by omega)
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val,
        ZMod.natCast_self, add_zero, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat]
  rw [← hcast, ZMod.isUnit_iff_coprime]
  change Nat.Coprime _ 1365 ↔ _
  rw [Nat.coprime_iff_gcd_eq_one]
  by_cases hg : Nat.gcd ((a₀.val + 1365 - (2 ^ s) % 1365) % 1365) 1365 = 1 <;> simp [hg]

public lemma classify1365_spec (a₀ : ZMod 1365) :
    let cl := classify1365 a₀.val
    let b := (2 : ZMod 1365) ^ ((12 - cl.2) % 12) * a₀
    (cl.1 = 0 → ∀ s < 12, IsUnit (b - (2 : ZMod 1365) ^ s) ↔ s = 0) ∧
    (cl.1 = 1 → ∀ s < 12, IsUnit (b - (2 : ZMod 1365) ^ s) ↔ s = 0 ∨ s = 4) ∧
    (cl.1 = 2 → ∀ s < 12, IsUnit (b - (2 : ZMod 1365) ^ s) ↔ s = 0 ∨ s = 4 ∨ s = 8) ∧
    (cl.1 = 3 → ∀ s < 12, IsUnit (b - (2 : ZMod 1365) ^ s) ↔ s = 0 ∨ s = 2 ∨ s = 6) ∧
    (cl.1 = 4 → ∀ s < 12, IsUnit (b - (2 : ZMod 1365) ^ s) ↔ s = 0 ∨ s = 4 ∨ s = 6) := by
  have hpow0 : (2 : ZMod 1365) ^ 12 = 1 := by decide +kernel
  have h2u : IsUnit (2 : ZMod 1365) := (ZMod.isUnit_iff_coprime 2 1365).mpr (by decide +kernel)
  have hshift_u : ∀ (t s : ℕ), t < 12 → s < 12 →
      (IsUnit ((2 : ZMod 1365) ^ ((12 - t) % 12) * a₀ - (2 : ZMod 1365) ^ s) ↔
        IsUnit (a₀ - (2 : ZMod 1365) ^ ((s + t) % 12))) := by
    intro t s ht hs
    have hexp : (2 : ZMod 1365) ^ ((12 - t) % 12) * (2 : ZMod 1365) ^ ((s + t) % 12) = (2 : ZMod 1365) ^ s := by
      rw [← pow_add]
      apply pow_eq_of_mod_eq hpow0
      omega
    have hmul : (2 : ZMod 1365) ^ ((12 - t) % 12) * (a₀ - (2 : ZMod 1365) ^ ((s + t) % 12)) =
        (2 : ZMod 1365) ^ ((12 - t) % 12) * a₀ - (2 : ZMod 1365) ^ s := by
      rw [mul_sub, hexp]
    rw [← hmul]
    exact ⟨fun h => (IsUnit.mul_iff.mp h).2, fun h => (h2u.pow _).mul h⟩
  have hfind_sound : ∀ (target m : ℕ), findShift12 target m < 12 →
      rot12 (findShift12 target m) target = m := by
    intro target m hlt
    have hfold : ∀ (ts : List ℕ) (acc : ℕ),
        (acc < 12 → rot12 acc target = m) →
        (ts.foldl (fun a t => if a < 12 then a else if rot12 t target == m then t else 12) acc < 12) →
        rot12 (ts.foldl (fun a t => if a < 12 then a else if rot12 t target == m then t else 12) acc) target = m := by
      intro ts
      induction ts with
      | nil => intro acc hacc h; exact hacc h
      | cons t rest ih =>
        intro acc hacc h
        simp only [List.foldl_cons] at h ⊢
        apply ih _ _ h
        by_cases ha : acc < 12
        · simp only [ha, ↓reduceIte]; exact fun _ => hacc ha
        · simp only [ha, ↓reduceIte]
          by_cases heq : (rot12 t target == m) = true
          · simp only [heq, ↓reduceIte]; exact fun _ => beq_iff_eq.mp heq
          · have hf : (rot12 t target == m) = false := Bool.eq_false_iff.mpr heq
            simp only [hf, Bool.false_eq_true, ↓reduceIte]; omega
    exact hfold (List.range 12) 12 (by omega) hlt
  have hrot_bit : ∀ (target : ℕ),
      (target = 1 ∨ target = 17 ∨ target = 273 ∨ target = 69 ∨ target = 81) →
      ∀ (t s : ℕ), t < 12 → s < 12 →
        (rot12 t target / 2 ^ ((s + t) % 12)) % 2 = (target / 2 ^ s) % 2 := by
    intro target ht t s ht12 hs12
    have hfin : ∀ t' : Fin 12, ∀ s' : Fin 12,
        (rot12 t'.val target / 2 ^ ((s'.val + t'.val) % 12)) % 2 = (target / 2 ^ s'.val) % 2 := by
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    exact hfin ⟨t, ht12⟩ ⟨s, hs12⟩
  have ht_bits_1 : ∀ s < 12, (1 / 2 ^ s) % 2 = 1 ↔ s = 0 := by
    intro s hs; exact (show ∀ s' : Fin 12, (1 / 2 ^ s'.val) % 2 = 1 ↔ s'.val = 0 by decide +kernel) ⟨s, hs⟩
  have ht_bits_17 : ∀ s < 12, (17 / 2 ^ s) % 2 = 1 ↔ s = 0 ∨ s = 4 := by
    intro s hs; exact (show ∀ s' : Fin 12, (17 / 2 ^ s'.val) % 2 = 1 ↔ s'.val = 0 ∨ s'.val = 4 by decide +kernel) ⟨s, hs⟩
  have ht_bits_273 : ∀ s < 12, (273 / 2 ^ s) % 2 = 1 ↔ s = 0 ∨ s = 4 ∨ s = 8 := by
    intro s hs; exact (show ∀ s' : Fin 12, (273 / 2 ^ s'.val) % 2 = 1 ↔ s'.val = 0 ∨ s'.val = 4 ∨ s'.val = 8 by decide +kernel) ⟨s, hs⟩
  have ht_bits_69 : ∀ s < 12, (69 / 2 ^ s) % 2 = 1 ↔ s = 0 ∨ s = 2 ∨ s = 6 := by
    intro s hs; exact (show ∀ s' : Fin 12, (69 / 2 ^ s'.val) % 2 = 1 ↔ s'.val = 0 ∨ s'.val = 2 ∨ s'.val = 6 by decide +kernel) ⟨s, hs⟩
  have ht_bits_81 : ∀ s < 12, (81 / 2 ^ s) % 2 = 1 ↔ s = 0 ∨ s = 4 ∨ s = 6 := by
    intro s hs; exact (show ∀ s' : Fin 12, (81 / 2 ^ s'.val) % 2 = 1 ↔ s'.val = 0 ∨ s'.val = 4 ∨ s'.val = 6 by decide +kernel) ⟨s, hs⟩
  have hmain : ∀ (target : ℕ),
      (target = 1 ∨ target = 17 ∨ target = 273 ∨ target = 69 ∨ target = 81) →
      ∀ (t : ℕ), t < 12 → rot12 t target = mask12 a₀.val →
      ∀ s < 12, IsUnit ((2 : ZMod 1365) ^ ((12 - t) % 12) * a₀ - (2 : ZMod 1365) ^ s) ↔
        (target / 2 ^ s) % 2 = 1 := by
    intro target htar t ht hrot s hs
    rw [hshift_u t s ht hs, isUnit_1365_sub_two_pow_iff a₀ (Nat.mod_lt _ (by omega)),
        ← hrot, hrot_bit target htar t s ht hs]
  dsimp only [classify1365]
  by_cases h0 : findShift12 1 (mask12 a₀.val) < 12
  · simp only [h0, ↓reduceIte]
    refine ⟨fun _ s hs => (hmain 1 (by simp) _ h0 (hfind_sound 1 _ h0) s hs).trans (ht_bits_1 s hs),
      by omega, by omega, by omega, by omega⟩
  · simp only [h0, ↓reduceIte]
    by_cases h1 : findShift12 17 (mask12 a₀.val) < 12
    · simp only [h1, ↓reduceIte]
      refine ⟨by omega,
        fun _ s hs => (hmain 17 (by simp) _ h1 (hfind_sound 17 _ h1) s hs).trans (ht_bits_17 s hs),
        by omega, by omega, by omega⟩
    · simp only [h1, ↓reduceIte]
      by_cases h2 : findShift12 273 (mask12 a₀.val) < 12
      · simp only [h2, ↓reduceIte]
        refine ⟨by omega, by omega,
          fun _ s hs => (hmain 273 (by simp) _ h2 (hfind_sound 273 _ h2) s hs).trans (ht_bits_273 s hs),
          by omega, by omega⟩
      · simp only [h2, ↓reduceIte]
        by_cases h3 : findShift12 69 (mask12 a₀.val) < 12
        · simp only [h3, ↓reduceIte]
          refine ⟨by omega, by omega, by omega,
            fun _ s hs => (hmain 69 (by simp) _ h3 (hfind_sound 69 _ h3) s hs).trans (ht_bits_69 s hs),
            by omega⟩
        · simp only [h3, ↓reduceIte]
          by_cases h4 : findShift12 81 (mask12 a₀.val) < 12
          · simp only [h4, ↓reduceIte]
            refine ⟨by omega, by omega, by omega, by omega,
              fun _ s hs => (hmain 81 (by simp) _ h4 (hfind_sound 81 _ h4) s hs).trans (ht_bits_81 s hs)⟩
          · simp only [h4, ↓reduceIte]
            exact ⟨by omega, by omega, by omega, by omega, by omega⟩

public lemma tag4_reflect_shift_spec
    (hnd0 : ([3, 5, 7, 13] : List ℕ).Nodup)
    (hqs0 : ∀ q ∈ ([3, 5, 7, 13] : List ℕ), q.Prime ∧ Odd q)
    (b : ZMod 1365)
    (hb : ∀ s < 12, IsUnit (b - (2 : ZMod 1365) ^ s) ↔ s = 0 ∨ s = 4 ∨ s = 6) :
    let e0 : ZMod 1365 ≃ ZMod 1365 :=
      invZModProd [3, 5, 7, 13] hnd0 (fun q hq => (hqs0 q hq).1)
    let d : ZMod 1365 := (2 : ZMod 1365) ^ 6 * (e0 b)
    ∀ s < 12, IsUnit (d - (2 : ZMod 1365) ^ s) ↔ s = 0 ∨ s = 2 ∨ s = 6 := by
  intro e0 d s hs
  have hpow0 : (2 : ZMod 1365) ^ 12 = 1 := by decide +kernel
  have h2u : IsUnit (2 : ZMod 1365) := (ZMod.isUnit_iff_coprime 2 1365).mpr (by decide +kernel)
  have hexp : (2 : ZMod 1365) ^ 6 * (2 : ZMod 1365) ^ ((s + 6) % 12) = (2 : ZMod 1365) ^ s := by
    rw [← pow_add]; apply pow_eq_of_mod_eq hpow0; omega
  have hmul : (2 : ZMod 1365) ^ 6 * ((e0 b : ZMod 1365) - (2 : ZMod 1365) ^ ((s + 6) % 12)) =
      d - (2 : ZMod 1365) ^ s := by
    dsimp only [d]; rw [mul_sub, hexp]
  rw [← hmul]
  have hu_iff : IsUnit ((2 : ZMod 1365) ^ 6 * ((e0 b : ZMod 1365) - (2 : ZMod 1365) ^ ((s + 6) % 12))) ↔
      IsUnit ((e0 b : ZMod 1365) - (2 : ZMod 1365) ^ ((s + 6) % 12)) :=
    ⟨fun h => (IsUnit.mul_iff.mp h).2, fun h => (h2u.pow 6).mul h⟩
  rw [hu_iff]
  let b' : ZMod ([3, 5, 7, 13] : List ℕ).prod := b
  have hinv := isUnit_invZModProd_sub_two_pow_iff hnd0 hqs0 (T := 12) (by omega) hpow0 b' (Nat.mod_lt (s + 6) (by omega))
  have hlt12 : (12 - (s + 6) % 12) % 12 < 12 := Nat.mod_lt _ (by omega)
  exact hinv.trans ((hb _ hlt12).trans (by omega))

end RomanoffUpperBound
