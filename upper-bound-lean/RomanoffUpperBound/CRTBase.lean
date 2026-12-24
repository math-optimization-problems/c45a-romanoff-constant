module

public import RomanoffUpperBound.Obstruction
public import RomanoffUpperBound.JensenZDP
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


namespace RomanoffUpperBound


@[expose] public def trialDiv (n d : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if n < d * d then true
    else if n % d == 0 then false
    else trialDiv n (d + 2) fuel

@[expose] public def isPrimeCheck (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else trialDiv n 3 260

private lemma trialDiv_sound {n d fuel : ℕ} (hd_odd : Odd d) (hd3 : 3 ≤ d)
    (hodd : Odd n) (h : trialDiv n d fuel = true) :
    ∀ k : ℕ, d ≤ k → k * k ≤ n → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero => simp [trialDiv] at h
  | succ f ih =>
    unfold trialDiv at h
    by_cases hlt : n < d * d
    · intro k hk hsq
      have : d * d ≤ k * k := Nat.mul_le_mul hk hk
      omega
    · simp only [hlt, ↓reduceIte] at h
      by_cases hdvd : n % d = 0
      · simp [hdvd] at h
      · have hbeq : (n % d == 0) = false := beq_false_of_ne hdvd
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
        intro k hk hsq hkn
        rcases eq_or_lt_of_le hk with rfl | hkgt
        · exact hdvd (Nat.mod_eq_zero_of_dvd hkn)
        · have hk_odd : Odd k := by
            rcases hodd with ⟨m, rfl⟩
            by_contra heven
            rw [Nat.not_odd_iff_even] at heven
            have h2dvd : 2 ∣ (2 * m + 1) := dvd_trans (even_iff_two_dvd.mp heven) hkn
            omega
          have hk_ge : d + 2 ≤ k := by
            rcases hd_odd with ⟨a, rfl⟩
            rcases hk_odd with ⟨b, rfl⟩
            omega
          exact ih (by rcases hd_odd with ⟨a, rfl⟩; exact ⟨a + 1, by omega⟩) (by omega) h k hk_ge hsq hkn

public theorem prime_of_isPrimeCheck {n : ℕ} (h : isPrimeCheck n = true) : Nat.Prime n := by
  unfold isPrimeCheck at h
  by_cases hlt2 : n < 2
  · simp [hlt2] at h
  · simp only [hlt2, ↓reduceIte] at h
    by_cases h2 : n = 2
    · subst h2; exact Nat.prime_two
    · have hbeq2 : (n == 2) = false := beq_false_of_ne h2
      simp only [hbeq2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hev : n % 2 = 0
      · simp [hev] at h
      · have hbeqe : (n % 2 == 0) = false := beq_false_of_ne hev
        simp only [hbeqe, Bool.false_eq_true, ↓reduceIte] at h
        have hodd : Odd n := ⟨n / 2, by omega⟩
        have hnodiv := trialDiv_sound ⟨1, rfl⟩ le_rfl hodd h
        rw [Nat.prime_def]
        refine ⟨by omega, fun d hd => ?_⟩
        by_cases hd1 : d = 1
        · exact Or.inl hd1
        · by_cases hdn : d = n
          · exact Or.inr hdn
          · exfalso
            have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
            have hd_lt : d < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) hdn
            have hq_dvd : n / d ∣ n := Nat.div_dvd_of_dvd hd
            have hq_ge2 : 2 ≤ n / d := by
              by_contra hlt
              have hle : n / d ≤ 1 := by omega
              have hmul : n = (n / d) * d := (Nat.div_mul_cancel hd).symm
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
              · rw [h0, zero_mul] at hmul; omega
              · rw [h1, one_mul] at hmul; exact hdn hmul.symm
            have hd_ge2 : 2 ≤ d := by omega
            let k := min d (n / d)
            have hk_dvd : k ∣ n := by
              change min d (n / d) ∣ n
              rcases min_choice d (n / d) with hk | hk <;> rw [hk] <;> assumption
            have hk_ge2 : 2 ≤ k := le_min hd_ge2 hq_ge2
            have hk_odd : Odd k := by
              by_contra hev'
              rw [Nat.not_odd_iff_even] at hev'
              have h2dvd : 2 ∣ n := dvd_trans (even_iff_two_dvd.mp hev') hk_dvd
              rcases hodd with ⟨m, hm⟩
              omega
            have hk_ge3 : 3 ≤ k := by
              rcases hk_odd with ⟨a, ha⟩
              omega
            have hk_sq : k * k ≤ n := by
              have hmul : k * k ≤ d * (n / d) :=
                Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
              rwa [Nat.mul_div_cancel' hd] at hmul
            exact hnodiv k hk_ge3 hk_sq hk_dvd

@[expose] public def powModFuel (b e m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | fuel + 1 =>
    if e == 0 then 1 % m
    else
      match powModFuel ((b * b) % m) (e / 2) m fuel with
      | half => if e % 2 == 1 then (b * half) % m else half

@[expose] public def powMod32 (b e m : ℕ) : ℕ := powModFuel (b % m) e m 32

private lemma powModFuel_eq (b e m fuel : ℕ) (he : e < 2 ^ fuel) :
    powModFuel b e m fuel = (b ^ e) % m := by
  induction fuel generalizing b e with
  | zero =>
    have he0 : e = 0 := by simpa using he
    subst he0; simp [powModFuel]
  | succ f ih =>
    unfold powModFuel
    by_cases he0 : e = 0
    · subst he0; simp
    · have hbeq : (e == 0) = false := beq_false_of_ne he0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hdiv_lt : e / 2 < 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      rw [ih ((b * b) % m) (e / 2) hdiv_lt]
      have hsq : ((b * b) % m) ^ (e / 2) % m = (b ^ (2 * (e / 2))) % m := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← sq, ← pow_mul]
      by_cases hpar : e % 2 = 1
      · simp only [hpar, beq_self_eq_true, ↓reduceIte]
        rw [hsq, Nat.mul_mod_mod, ← pow_succ']
        congr 2; omega
      · have hbeq1 : (e % 2 == 1) = false := beq_false_of_ne hpar
        simp only [hbeq1, Bool.false_eq_true, ↓reduceIte]
        rw [hsq]
        congr 2; omega

public lemma powMod32_eq {b e m : ℕ} (he : e < 2 ^ 32) :
    powMod32 b e m = (b ^ e) % m := by
  unfold powMod32
  rw [powModFuel_eq (b % m) e m 32 he, ← Nat.pow_mod]

public lemma two_pow_eq_one_zmod {q e : ℕ} (he : e < 2 ^ 32) (hq : 1 < q)
    (h : powMod32 2 e q = 1) : (2 : ZMod q) ^ e = 1 := by
  have hm : (2 ^ e) % q = 1 % q := by
    rw [← powMod32_eq he, h, Nat.mod_eq_of_lt hq]
  have hcast : ((2 ^ e : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
  simpa using hcast

public lemma two_pow_ne_one_zmod {q e : ℕ} (he : e < 2 ^ 32) (hq : 1 < q)
    (h : powMod32 2 e q ≠ 1) : (2 : ZMod q) ^ e ≠ 1 := by
  intro heq
  have hcast : ((2 ^ e : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by simpa using heq
  have hm : (2 ^ e) % q = 1 % q := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  rw [Nat.mod_eq_of_lt hq, ← powMod32_eq he] at hm
  exact h hm


public lemma prod_odd_of_forall_odd {qs : List ℕ} (h : ∀ q ∈ qs, Odd q) : Odd qs.prod := by
  induction qs with
  | nil => exact odd_one
  | cons q rest ih =>
    rw [List.prod_cons]
    exact (h q (by simp)).mul (ih fun r hr => h r (by simp [hr]))

public lemma prod_pos_of_forall_prime {qs : List ℕ} (h : ∀ q ∈ qs, q.Prime) : 0 < qs.prod := by
  induction qs with
  | nil => simp
  | cons q rest ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h q (by simp)).pos (ih fun r hr => h r (by simp [hr]))

public lemma coprime_prod_of_not_mem {q : ℕ} {qs : List ℕ}
    (hq : q.Prime) (hqs : ∀ r ∈ qs, r.Prime) (hnot : q ∉ qs) :
    Nat.Coprime q qs.prod := by
  induction qs with
  | nil => simp
  | cons r rest ih =>
    rw [List.prod_cons]
    have hne : q ≠ r := fun heq => hnot (by simp [heq])
    have hcr : Nat.Coprime q r := (hq.coprime_iff_not_dvd).mpr fun hdvd =>
      hne ((Nat.prime_dvd_prime_iff_eq hq (hqs r (by simp))).mp hdvd)
    exact hcr.mul_right (ih (fun x hx => hqs x (by simp [hx])) fun hm => hnot (by simp [hm]))

public lemma coprime_prod_of_disjoint {qs1 qs2 : List ℕ}
    (h1 : ∀ q ∈ qs1, q.Prime) (h2 : ∀ q ∈ qs2, q.Prime)
    (hdisj : ∀ q ∈ qs1, q ∉ qs2) : Nat.Coprime qs1.prod qs2.prod := by
  induction qs1 with
  | nil => simp
  | cons q rest ih =>
    rw [List.prod_cons]
    exact (coprime_prod_of_not_mem (h1 q (by simp)) h2 (hdisj q (by simp))).mul_left
      (ih (fun r hr => h1 r (by simp [hr])) (fun r hr => hdisj r (by simp [hr])))

public lemma totient_prod_primes {qs : List ℕ} (hnodup : qs.Nodup)
    (hqs : ∀ q ∈ qs, q.Prime) :
    qs.prod.totient = (qs.map (· - 1)).prod := by
  induction qs with
  | nil => simp
  | cons q rest ih =>
    rw [List.nodup_cons] at hnodup
    have hq : q.Prime := hqs q (by simp)
    have hrest : ∀ r ∈ rest, r.Prime := fun r hr => hqs r (by simp [hr])
    have hcop : Nat.Coprime q rest.prod := coprime_prod_of_not_mem hq hrest hnodup.1
    rw [List.prod_cons, List.map_cons, List.prod_cons, Nat.totient_mul hcop,
      Nat.totient_prime hq, ih hnodup.2 hrest]

public lemma two_pow_eq_one_prod {qs : List ℕ} {T : ℕ} (hnodup : qs.Nodup)
    (hqs : ∀ q ∈ qs, q.Prime) (hpow : ∀ q ∈ qs, (2 : ZMod q) ^ T = 1) :
    (2 : ZMod qs.prod) ^ T = 1 := by
  induction qs with
  | nil => rw [List.prod_nil]; exact Subsingleton.elim _ _
  | cons q rest ih =>
    rw [List.nodup_cons] at hnodup
    have hq : q.Prime := hqs q (by simp)
    have hrest : ∀ r ∈ rest, r.Prime := fun r hr => hqs r (by simp [hr])
    have hcop : Nat.Coprime q rest.prod := coprime_prod_of_not_mem hq hrest hnodup.1
    rw [List.prod_cons]
    apply (ZMod.chineseRemainder hcop).injective
    rw [map_pow, map_one, map_ofNat]
    ext
    · simpa using hpow q (by simp)
    · simpa using ih hnodup.2 hrest (fun r hr => hpow r (by simp [hr]))

public lemma zmod_ringHom_eq {n : ℕ} {R : Type*} [Semiring R] (f g : ZMod n →+* R) : f = g := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact RingHom.ext_int f g
  · have : NeZero n := ⟨hn⟩
    ext x
    rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]

public lemma chineseRemainder_fst {M₁ M₂ : ℕ} (hcop : Nat.Coprime M₁ M₂) (x : ZMod (M₁ * M₂)) :
    ((ZMod.chineseRemainder hcop) x).1 = ZMod.castHom (dvd_mul_right M₁ M₂) (ZMod M₁) x := by
  have h : (RingHom.fst (ZMod M₁) (ZMod M₂)).comp (ZMod.chineseRemainder hcop).toRingHom =
      ZMod.castHom (dvd_mul_right M₁ M₂) (ZMod M₁) := zmod_ringHom_eq _ _
  exact congrArg (fun f => f x) h

public lemma chineseRemainder_snd {M₁ M₂ : ℕ} (hcop : Nat.Coprime M₁ M₂) (x : ZMod (M₁ * M₂)) :
    ((ZMod.chineseRemainder hcop) x).2 = ZMod.castHom (dvd_mul_left M₂ M₁) (ZMod M₂) x := by
  have h : (RingHom.snd (ZMod M₁) (ZMod M₂)).comp (ZMod.chineseRemainder hcop).toRingHom =
      ZMod.castHom (dvd_mul_left M₂ M₁) (ZMod M₂) := zmod_ringHom_eq _ _
  exact congrArg (fun f => f x) h

public lemma chineseRemainder_symm_cast_left {M₁ M₂ : ℕ} (hcop : Nat.Coprime M₁ M₂)
    (a₁ : ZMod M₁) (a₂ : ZMod M₂) :
    ZMod.castHom (dvd_mul_right M₁ M₂) (ZMod M₁) ((ZMod.chineseRemainder hcop).symm (a₁, a₂)) = a₁ := by
  rw [← chineseRemainder_fst hcop, (ZMod.chineseRemainder hcop).apply_symm_apply]

public lemma chineseRemainder_symm_cast_right {M₁ M₂ : ℕ} (hcop : Nat.Coprime M₁ M₂)
    (a₁ : ZMod M₁) (a₂ : ZMod M₂) :
    ZMod.castHom (dvd_mul_left M₂ M₁) (ZMod M₂) ((ZMod.chineseRemainder hcop).symm (a₁, a₂)) = a₂ := by
  rw [← chineseRemainder_snd hcop, (ZMod.chineseRemainder hcop).apply_symm_apply]

public lemma isUnit_zmod_mul_iff {M₁ M₂ : ℕ} (hcop : Nat.Coprime M₁ M₂) (x : ZMod (M₁ * M₂)) :
    IsUnit x ↔
      IsUnit (ZMod.castHom (dvd_mul_right M₁ M₂) (ZMod M₁) x) ∧
      IsUnit (ZMod.castHom (dvd_mul_left M₂ M₁) (ZMod M₂) x) := by
  have heq : IsUnit x ↔ IsUnit ((ZMod.chineseRemainder hcop) x) :=
    (MulEquiv.isUnit_map (ZMod.chineseRemainder hcop).toMulEquiv).symm
  rw [heq, Prod.isUnit_iff, chineseRemainder_fst, chineseRemainder_snd]

public lemma isUnit_zmod_prime_iff {q : ℕ} (hq : q.Prime) (x : ZMod q) :
    IsUnit x ↔ x ≠ 0 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime, Nat.coprime_comm,
      hq.coprime_iff_not_dvd]
  constructor
  · intro hndvd h0
    exact hndvd ((ZMod.natCast_eq_zero_iff x.val q).mp h0)
  · intro hne hdvd
    exact hne ((ZMod.natCast_eq_zero_iff x.val q).mpr hdvd)

public lemma sum_zmod_mul_eq {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (hcop : Nat.Coprime M₁ M₂) (F : ZMod (M₁ * M₂) → ℝ) :
    letI : NeZero (M₁ * M₂) := ⟨mul_ne_zero (NeZero.ne M₁) (NeZero.ne M₂)⟩
    ∑ a : ZMod (M₁ * M₂), F a =
      ∑ a₁ : ZMod M₁, ∑ a₂ : ZMod M₂, F ((ZMod.chineseRemainder hcop).symm (a₁, a₂)) := by
  have : NeZero (M₁ * M₂) := ⟨mul_ne_zero (NeZero.ne M₁) (NeZero.ne M₂)⟩
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (ZMod.chineseRemainder hcop).symm.toEquiv F).symm


@[expose] public def addKV {α : Type} [BEq α] (k : α) (v : ℕ) : List (α × ℕ) → List (α × ℕ)
  | [] => [(k, v)]
  | (k', v') :: rest => if k == k' then (k', v' + v) :: rest else (k', v') :: addKV k v rest

public lemma evalKV_addKV {α : Type} [BEq α] [LawfulBEq α] (k : α) (v : ℕ)
    (xs : List (α × ℕ)) (F : α → ℝ) :
    ((addKV k v xs).map fun p => (p.2 : ℝ) * F p.1).sum =
      (xs.map fun p => (p.2 : ℝ) * F p.1).sum + (v : ℝ) * F k := by
  induction xs with
  | nil => simp [addKV]
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    unfold addKV
    by_cases h : k = k'
    · subst h
      simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, Nat.cast_add]
      ring
    · have hbeq : (k == k') = false := beq_false_of_ne h
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]
      ring

@[expose] public def coalesceMap {α β : Type} [BEq β] (g : α → β) (xs : List (α × ℕ)) : List (β × ℕ) :=
  xs.foldl (fun acc p => addKV (g p.1) p.2 acc) []

public lemma evalKV_coalesceMap {α β : Type} [BEq β] [LawfulBEq β] (g : α → β)
    (xs : List (α × ℕ)) (F : β → ℝ) :
    ((coalesceMap g xs).map fun p => (p.2 : ℝ) * F p.1).sum =
      (xs.map fun p => (p.2 : ℝ) * F (g p.1)).sum := by
  have hgen : ∀ (acc : List (β × ℕ)) (ys : List (α × ℕ)),
      ((ys.foldl (fun a p => addKV (g p.1) p.2 a) acc).map fun p => (p.2 : ℝ) * F p.1).sum =
        (acc.map fun p => (p.2 : ℝ) * F p.1).sum +
        (ys.map fun p => (p.2 : ℝ) * F (g p.1)).sum := by
    intro acc ys
    induction ys generalizing acc with
    | nil => simp
    | cons p rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, evalKV_addKV]
      ring
  unfold coalesceMap
  simpa using hgen [] xs

@[expose] public def stepPrimeLaw (q : ℕ) (st : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  st.foldl (fun acc p =>
    match addKV p.1 (p.2 * (q - p.1)) acc with
    | acc1 => if p.1 == 0 then acc1 else addKV (p.1 - 1) (p.2 * p.1) acc1) []

@[expose] public def primeMLaw (m : ℕ) (qs : List ℕ) : List (ℕ × ℕ) :=
  qs.foldl (fun st q => stepPrimeLaw q st) [(m, 1)]

private lemma evalKV_stepPrimeLaw (q : ℕ) (st : List (ℕ × ℕ)) (F : ℕ → ℝ) :
    ((stepPrimeLaw q st).map fun p => (p.2 : ℝ) * F p.1).sum =
      (st.map fun p => (p.2 : ℝ) *
        (((q - p.1 : ℕ) : ℝ) * F p.1 + (p.1 : ℝ) * F (p.1 - 1))).sum := by
  have hgen : ∀ (acc : List (ℕ × ℕ)) (ys : List (ℕ × ℕ)),
      ((ys.foldl (fun a p =>
        match addKV p.1 (p.2 * (q - p.1)) a with
        | acc1 => if p.1 == 0 then acc1 else addKV (p.1 - 1) (p.2 * p.1) acc1) acc).map
          fun p => (p.2 : ℝ) * F p.1).sum =
        (acc.map fun p => (p.2 : ℝ) * F p.1).sum +
        (ys.map fun p => (p.2 : ℝ) *
          (((q - p.1 : ℕ) : ℝ) * F p.1 + (p.1 : ℝ) * F (p.1 - 1))).sum := by
    intro acc ys
    induction ys generalizing acc with
    | nil => simp
    | cons p rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      by_cases hp0 : p.1 = 0
      · simp only [hp0, beq_self_eq_true, ↓reduceIte, evalKV_addKV, Nat.cast_zero, zero_mul,
          add_zero, Nat.cast_mul]
        ring
      · have hbeq : (p.1 == 0) = false := beq_false_of_ne hp0
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, evalKV_addKV, Nat.cast_mul]
        ring
  unfold stepPrimeLaw
  simpa using hgen [] st

private lemma pow_step_injOn_range {q m step : ℕ} (hm : m.Prime)
    (h1 : (2 : ZMod q) ^ (step * m) = 1) (hne : (2 : ZMod q) ^ step ≠ 1) :
    Set.InjOn (fun j : ℕ => (2 : ZMod q) ^ (step * j)) (Finset.range m : Set ℕ) := by
  set g : ZMod q := (2 : ZMod q) ^ step
  have hgm : g ^ m = 1 := by simpa [g, pow_mul] using h1
  have hne_of_lt : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → j₂ < m → g ^ j₁ ≠ g ^ j₂ := by
    intro j₁ j₂ hlt hm2 heq
    have hd_pos : 0 < j₂ - j₁ := by omega
    have hd_lt : j₂ - j₁ < m := by omega
    have hgd : g ^ (j₂ - j₁) = 1 := by
      have hmul := congrArg (g ^ (m - j₁) * ·) heq
      have hL : g ^ (m - j₁) * g ^ j₁ = 1 := by
        rw [← pow_add, show m - j₁ + j₁ = m by omega, hgm]
      have hR : g ^ (m - j₁) * g ^ j₂ = g ^ (j₂ - j₁) := by
        rw [← pow_add, show m - j₁ + j₂ = m + (j₂ - j₁) by omega, pow_add, hgm, one_mul]
      rw [hL, hR] at hmul
      exact hmul.symm
    have hcop_dm : Nat.Coprime (j₂ - j₁) m := by
      rw [Nat.coprime_comm, hm.coprime_iff_not_dvd]
      intro hdvd
      have := Nat.le_of_dvd hd_pos hdvd
      omega
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime (j₂ - j₁) m).mpr hcop_dm
    have : NeZero m := ⟨hm.ne_zero⟩
    let a : ℕ := ZMod.val ((u⁻¹ : (ZMod m)ˣ) : ZMod m)
    have ha_mul : (a * (j₂ - j₁)) % m = 1 := by
      have hcast : ((a * (j₂ - j₁) : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← hu, ← Units.val_mul, inv_mul_cancel,
            Units.val_one, Nat.cast_one]
      have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
      change (a * (j₂ - j₁)) % m = 1 % m at hmod
      rwa [Nat.mod_eq_of_lt hm.one_lt] at hmod
    have hdiv_eq : a * (j₂ - j₁) = m * ((a * (j₂ - j₁)) / m) + 1 := by
      have := Nat.div_add_mod (a * (j₂ - j₁)) m
      omega
    have hg1 : g = 1 := by
      calc g = g ^ 1 := (pow_one g).symm
        _ = (g ^ m) ^ ((a * (j₂ - j₁)) / m) * g ^ 1 := by rw [hgm, one_pow, one_mul]
        _ = g ^ (m * ((a * (j₂ - j₁)) / m) + 1) := by rw [pow_add, pow_mul]
        _ = g ^ (a * (j₂ - j₁)) := by rw [← hdiv_eq]
        _ = (g ^ (j₂ - j₁)) ^ a := by rw [mul_comm, pow_mul]
        _ = 1 := by rw [hgd, one_pow]
    exact hne hg1
  intro j₁ hj₁ j₂ hj₂ heq
  simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
  have hgj : g ^ j₁ = g ^ j₂ := by simpa [g, pow_mul] using heq
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact absurd hgj (hne_of_lt hlt hj₂)
  · rfl
  · exact absurd hgj.symm (hne_of_lt hgt hj₁)

private lemma sum_single_prime_subset {q m step : ℕ} (hq : q.Prime) (hm : m.Prime)
    (h1 : (2 : ZMod q) ^ (step * m) = 1) (hne : (2 : ZMod q) ^ step ≠ 1)
    (S : Finset ℕ) (hS : S ⊆ Finset.range m) (F : ℕ → ℝ) :
    letI : NeZero q := ⟨hq.ne_zero⟩
    ∑ a : ZMod q,
      F ((S.filter (fun j => a ≠ (2 : ZMod q) ^ (step * j))).card) =
    ((q - S.card : ℕ) : ℝ) * F S.card + (S.card : ℝ) * F (S.card - 1) := by
  classical
  have : NeZero q := ⟨hq.ne_zero⟩
  have hinj : Set.InjOn (fun j : ℕ => (2 : ZMod q) ^ (step * j)) (S : Set ℕ) :=
    (pow_step_injOn_range hm h1 hne).mono (Finset.coe_subset.mpr hS)
  let Im : Finset (ZMod q) := S.image (fun j => (2 : ZMod q) ^ (step * j))
  have hIm_card : Im.card = S.card := Finset.card_image_of_injOn hinj
  have hcompl_card : ((Finset.univ : Finset (ZMod q)) \ Im).card = q - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card q, hIm_card]
  rw [← Finset.sum_sdiff (Finset.subset_univ Im)]
  congr 1
  · have hconst : ∀ a ∈ (Finset.univ : Finset (ZMod q)) \ Im,
        F ((S.filter (fun j => a ≠ (2 : ZMod q) ^ (step * j))).card) = F S.card := by
      intro a ha
      have hnot : a ∉ Im := (Finset.mem_sdiff.mp ha).2
      have hfilt : S.filter (fun j => a ≠ (2 : ZMod q) ^ (step * j)) = S := by
        rw [Finset.filter_eq_self]
        intro j hj heq
        exact hnot (Finset.mem_image.mpr ⟨j, hj, heq.symm⟩)
      rw [hfilt]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcompl_card, nsmul_eq_mul]
  · have hconst : ∀ a ∈ Im,
        F ((S.filter (fun j => a ≠ (2 : ZMod q) ^ (step * j))).card) = F (S.card - 1) := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨j₀, hj₀, rfl⟩
      have hfilt : S.filter (fun j => (2 : ZMod q) ^ (step * j₀) ≠ (2 : ZMod q) ^ (step * j)) =
          S.erase j₀ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hj, hne'⟩
          exact ⟨fun hjj => hne' (by rw [hjj]), hj⟩
        · rintro ⟨hne', hj⟩
          exact ⟨hj, fun heq => hne' (hinj hj hj₀ heq.symm)⟩
      rw [hfilt, Finset.card_erase_of_mem hj₀]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hIm_card, nsmul_eq_mul]

open scoped Classical in
public theorem sum_cluster_eq_primeMLaw {m step : ℕ} {qs : List ℕ}
    (hm : m.Prime) (hnodup : qs.Nodup)
    (hqs : ∀ q ∈ qs, q.Prime ∧ (2 : ZMod q) ^ (step * m) = 1 ∧ (2 : ZMod q) ^ step ≠ 1)
    (F : ℕ → ℝ) :
    letI : NeZero qs.prod := ⟨(prod_pos_of_forall_prime (fun q hq => (hqs q hq).1)).ne'⟩
    ∑ a : ZMod qs.prod,
      F (((Finset.range m).filter (fun j => IsUnit (a - (2 : ZMod qs.prod) ^ (step * j)))).card) =
    ((primeMLaw m qs).map fun p => (p.2 : ℝ) * F p.1).sum := by
  have hsnoc : ∀ (l : List ℕ) (hlnd : l.Nodup)
      (hlqs : ∀ q ∈ l, q.Prime ∧ (2 : ZMod q) ^ (step * m) = 1 ∧ (2 : ZMod q) ^ step ≠ 1)
      (G : ℕ → ℝ),
        letI : NeZero l.prod := ⟨(prod_pos_of_forall_prime (fun q hq => (hlqs q hq).1)).ne'⟩
        ∑ a : ZMod l.prod,
          G (((Finset.range m).filter (fun j => IsUnit (a - (2 : ZMod l.prod) ^ (step * j)))).card) =
        ((primeMLaw m l).map fun p => (p.2 : ℝ) * G p.1).sum := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _ _ G
      change ∑ a : ZMod 1,
        G (((Finset.range m).filter (fun j => IsUnit (a - (2 : ZMod 1) ^ (step * j)))).card) =
        ((primeMLaw m []).map fun p => (p.2 : ℝ) * G p.1).sum
      simp only [primeMLaw, List.foldl_nil, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.cast_one, one_mul, add_zero, Fintype.sum_unique]
      congr 1
      rw [Finset.filter_eq_self.mpr (fun j _ => isUnit_of_subsingleton _), Finset.card_range]
    | append_singleton rest q ih =>
      intro hnd hall G
      have hnd_rest : rest.Nodup := (List.nodup_append.mp hnd).1
      have hq_not_mem : q ∉ rest := fun hm' => (List.nodup_append.mp hnd).2.2 q hm' q (by simp) rfl
      have hrest_all : ∀ r ∈ rest, r.Prime ∧ (2 : ZMod r) ^ (step * m) = 1 ∧ (2 : ZMod r) ^ step ≠ 1 :=
        fun r hr => hall r (by simp [hr])
      have hq_prop := hall q (by simp)
      have hcop : Nat.Coprime rest.prod q :=
        (coprime_prod_of_not_mem hq_prop.1 (fun r hr => (hrest_all r hr).1) hq_not_mem).symm
      have : NeZero rest.prod := ⟨(prod_pos_of_forall_prime (fun r hr => (hrest_all r hr).1)).ne'⟩
      have : NeZero q := ⟨hq_prop.1.ne_zero⟩
      have : NeZero (rest ++ [q]).prod := ⟨by rw [List.prod_append, List.prod_singleton]; exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
      have hprod_eq : (rest ++ [q]).prod = rest.prod * q := by simp
      have hprime_law : primeMLaw m (rest ++ [q]) = stepPrimeLaw q (primeMLaw m rest) := by
        simp [primeMLaw, List.foldl_append]
      rw [hprime_law, evalKV_stepPrimeLaw]
      rw [← ih hnd_rest hrest_all (fun s => ((q - s : ℕ) : ℝ) * G s + (s : ℝ) * G (s - 1))]
      have heq_sum :
          ∑ a : ZMod (rest ++ [q]).prod,
            G (((Finset.range m).filter (fun j => IsUnit (a - (2 : ZMod (rest ++ [q]).prod) ^ (step * j)))).card) =
          ∑ a₁ : ZMod rest.prod, ∑ a₂ : ZMod q,
            G ((((Finset.range m).filter (fun j => IsUnit (a₁ - (2 : ZMod rest.prod) ^ (step * j)))).filter
              (fun j => a₂ ≠ (2 : ZMod q) ^ (step * j))).card) := by
        have hcast_eq :
            ∑ a : ZMod (rest ++ [q]).prod,
              G (((Finset.range m).filter (fun j => IsUnit (a - (2 : ZMod (rest ++ [q]).prod) ^ (step * j)))).card) =
            ∑ a : ZMod (rest.prod * q),
              G (((Finset.range m).filter (fun j => IsUnit (a - (2 : ZMod (rest.prod * q)) ^ (step * j)))).card) := by
          let e : ZMod (rest ++ [q]).prod ≃+* ZMod (rest.prod * q) := ZMod.ringEquivCongr hprod_eq
          rw [← Equiv.sum_comp e.symm.toEquiv]
          refine Finset.sum_congr rfl fun a _ => ?_
          congr 2
          ext j
          simp only [Finset.mem_filter]
          refine and_congr_right fun _ => ?_
          have hmap : e (e.symm a - (2 : ZMod (rest ++ [q]).prod) ^ (step * j)) =
              a - (2 : ZMod (rest.prod * q)) ^ (step * j) := by
            rw [map_sub, map_pow, map_ofNat, e.apply_symm_apply]
          rw [← hmap]
          exact (MulEquiv.isUnit_map e.toMulEquiv).symm
        rw [hcast_eq, sum_zmod_mul_eq hcop]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
        congr 2
        ext j
        simp only [Finset.mem_filter]
        have h1 : ZMod.castHom (dvd_mul_right rest.prod q) (ZMod rest.prod)
            ((ZMod.chineseRemainder hcop).symm (a₁, a₂) - (2 : ZMod (rest.prod * q)) ^ (step * j)) =
            a₁ - (2 : ZMod rest.prod) ^ (step * j) := by
          rw [map_sub, map_pow, map_ofNat, chineseRemainder_symm_cast_left]
        have h2 : ZMod.castHom (dvd_mul_left q rest.prod) (ZMod q)
            ((ZMod.chineseRemainder hcop).symm (a₁, a₂) - (2 : ZMod (rest.prod * q)) ^ (step * j)) =
            a₂ - (2 : ZMod q) ^ (step * j) := by
          rw [map_sub, map_pow, map_ofNat, chineseRemainder_symm_cast_right]
        rw [isUnit_zmod_mul_iff hcop, h1, h2, isUnit_zmod_prime_iff hq_prop.1, sub_ne_zero]
        tauto
      rw [heq_sum]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      exact sum_single_prime_subset hq_prop.1 hm hq_prop.2.1 hq_prop.2.2
        ((Finset.range m).filter (fun j => IsUnit (a₁ - (2 : ZMod rest.prod) ^ (step * j))))
        (Finset.filter_subset _ _) G
  exact hsnoc qs hnodup hqs F


public abbrev BMap64 (α : Type) := N4 (N4 (N4 (List (α × ℕ))))

@[expose] public def updN4 {α : Type} (idx : ℕ) (f : α → α) (q : N4 α) : N4 α :=
  match idx with
  | 0 => (f q.1, q.2.1, q.2.2.1, q.2.2.2)
  | 1 => (q.1, f q.2.1, q.2.2.1, q.2.2.2)
  | 2 => (q.1, q.2.1, f q.2.2.1, q.2.2.2)
  | _ => (q.1, q.2.1, q.2.2.1, f q.2.2.2)

@[expose] public def getN4Idx {α : Type} (idx : ℕ) (q : N4 α) : α :=
  match idx with
  | 0 => q.1
  | 1 => q.2.1
  | 2 => q.2.2.1
  | _ => q.2.2.2

@[expose] public def flatN4 {α β : Type} (g : α → List β) (q : N4 α) : List β :=
  g q.1 ++ g q.2.1 ++ g q.2.2.1 ++ g q.2.2.2

@[expose] public def emptyBMap64 {α : Type} : BMap64 α :=
  ((([], [], [], []), ([], [], [], []), ([], [], [], []), ([], [], [], [])),
   (([], [], [], []), ([], [], [], []), ([], [], [], []), ([], [], [], [])),
   (([], [], [], []), ([], [], [], []), ([], [], [], []), ([], [], [], [])),
   (([], [], [], []), ([], [], [], []), ([], [], [], []), ([], [], [], [])))

@[expose] public def addBMap64 {α : Type} [BEq α] (h : α → ℕ) (k : α) (v : ℕ) (m : BMap64 α) : BMap64 α :=
  match h k with
  | idx => updN4 ((idx / 16) % 4) (updN4 ((idx / 4) % 4) (updN4 (idx % 4) (addKV k v))) m

@[expose] public def toListBMap64 {α : Type} (m : BMap64 α) : List (α × ℕ) :=
  flatN4 (flatN4 (flatN4 id)) m

public lemma addKV_mem {α : Type} [BEq α] [LawfulBEq α] (k : α) (v : ℕ) (xs : List (α × ℕ)) (p : α × ℕ)
    (hp : p ∈ addKV k v xs) : p.1 = k ∨ ∃ q ∈ xs, q.1 = p.1 := by
  induction xs with
  | nil => simp [addKV] at hp; exact Or.inl (congrArg Prod.fst hp)
  | cons x rest ih =>
    unfold addKV at hp
    by_cases hkx : (k == x.1) = true
    · simp only [hkx, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hrest
      · exact Or.inr ⟨x, by simp, rfl⟩
      · exact Or.inr ⟨p, by simp [hrest], rfl⟩
    · have hf : (k == x.1) = false := Bool.eq_false_iff.mpr hkx
      simp only [hf, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hrest
      · exact Or.inr ⟨x, by simp, rfl⟩
      · rcases ih hrest with h1 | ⟨q, hq, hq1⟩
        · exact Or.inl h1
        · exact Or.inr ⟨q, by simp [hq], hq1⟩

private lemma evalKV_flatN4_updN4 {α β : Type} (g : β → List (α × ℕ)) (f : β → β)
    (F : α → ℝ) (delta : ℝ)
    (hf : ∀ x, ((g (f x)).map fun p => (p.2 : ℝ) * F p.1).sum =
      ((g x).map fun p => (p.2 : ℝ) * F p.1).sum + delta)
    (idx : ℕ) (q : N4 β) :
    ((flatN4 g (updN4 idx f q)).map fun p => (p.2 : ℝ) * F p.1).sum =
      ((flatN4 g q).map fun p => (p.2 : ℝ) * F p.1).sum + delta := by
  match idx with
  | 0 => simp only [updN4, flatN4, List.map_append, List.sum_append, hf]; ring
  | 1 => simp only [updN4, flatN4, List.map_append, List.sum_append, hf]; ring
  | 2 => simp only [updN4, flatN4, List.map_append, List.sum_append, hf]; ring
  | _ + 3 => simp only [updN4, flatN4, List.map_append, List.sum_append, hf]; ring

public lemma evalKV_toListBMap64_addBMap64 {α : Type} [BEq α] [LawfulBEq α]
    (h : α → ℕ) (k : α) (v : ℕ) (m : BMap64 α) (F : α → ℝ) :
    ((toListBMap64 (addBMap64 h k v m)).map fun p => (p.2 : ℝ) * F p.1).sum =
      ((toListBMap64 m).map fun p => (p.2 : ℝ) * F p.1).sum + (v : ℝ) * F k := by
  unfold toListBMap64 addBMap64
  dsimp only
  apply evalKV_flatN4_updN4 (flatN4 (flatN4 id)) _ F ((v : ℝ) * F k)
  intro x1
  apply evalKV_flatN4_updN4 (flatN4 id) _ F ((v : ℝ) * F k)
  intro x2
  apply evalKV_flatN4_updN4 id _ F ((v : ℝ) * F k)
  intro xs
  exact evalKV_addKV k v xs F

public lemma evalKV_toListBMap64_empty {α : Type} (F : α → ℝ) :
    ((toListBMap64 (emptyBMap64 : BMap64 α)).map fun p => (p.2 : ℝ) * F p.1).sum = 0 := by
  simp [toListBMap64, emptyBMap64, flatN4]

private lemma mem_flatN4_updN4 {α β : Type} (g : β → List (α × ℕ)) (f : β → β) (k : α)
    (hf : ∀ x p, p ∈ g (f x) → p.1 = k ∨ ∃ q ∈ g x, q.1 = p.1)
    (idx : ℕ) (q : N4 β) (p : α × ℕ) (hp : p ∈ flatN4 g (updN4 idx f q)) :
    p.1 = k ∨ ∃ r ∈ flatN4 g q, r.1 = p.1 := by
  match idx with
  | 0 =>
    simp only [updN4, flatN4, List.mem_append] at hp ⊢
    rcases hp with ((h1 | h2) | h3) | h4
    · rcases hf q.1 p h1 with hk | ⟨r, hr, hr1⟩
      · exact Or.inl hk
      · exact Or.inr ⟨r, Or.inl (Or.inl (Or.inl hr)), hr1⟩
    · exact Or.inr ⟨p, Or.inl (Or.inl (Or.inr h2)), rfl⟩
    · exact Or.inr ⟨p, Or.inl (Or.inr h3), rfl⟩
    · exact Or.inr ⟨p, Or.inr h4, rfl⟩
  | 1 =>
    simp only [updN4, flatN4, List.mem_append] at hp ⊢
    rcases hp with ((h1 | h2) | h3) | h4
    · exact Or.inr ⟨p, Or.inl (Or.inl (Or.inl h1)), rfl⟩
    · rcases hf q.2.1 p h2 with hk | ⟨r, hr, hr1⟩
      · exact Or.inl hk
      · exact Or.inr ⟨r, Or.inl (Or.inl (Or.inr hr)), hr1⟩
    · exact Or.inr ⟨p, Or.inl (Or.inr h3), rfl⟩
    · exact Or.inr ⟨p, Or.inr h4, rfl⟩
  | 2 =>
    simp only [updN4, flatN4, List.mem_append] at hp ⊢
    rcases hp with ((h1 | h2) | h3) | h4
    · exact Or.inr ⟨p, Or.inl (Or.inl (Or.inl h1)), rfl⟩
    · exact Or.inr ⟨p, Or.inl (Or.inl (Or.inr h2)), rfl⟩
    · rcases hf q.2.2.1 p h3 with hk | ⟨r, hr, hr1⟩
      · exact Or.inl hk
      · exact Or.inr ⟨r, Or.inl (Or.inr hr), hr1⟩
    · exact Or.inr ⟨p, Or.inr h4, rfl⟩
  | _ + 3 =>
    simp only [updN4, flatN4, List.mem_append] at hp ⊢
    rcases hp with ((h1 | h2) | h3) | h4
    · exact Or.inr ⟨p, Or.inl (Or.inl (Or.inl h1)), rfl⟩
    · exact Or.inr ⟨p, Or.inl (Or.inl (Or.inr h2)), rfl⟩
    · exact Or.inr ⟨p, Or.inl (Or.inr h3), rfl⟩
    · rcases hf q.2.2.2 p h4 with hk | ⟨r, hr, hr1⟩
      · exact Or.inl hk
      · exact Or.inr ⟨r, Or.inr hr, hr1⟩

public lemma mem_toListBMap64_addBMap64 {α : Type} [BEq α] [LawfulBEq α]
    (h : α → ℕ) (k : α) (v : ℕ) (m : BMap64 α) (p : α × ℕ)
    (hp : p ∈ toListBMap64 (addBMap64 h k v m)) :
    p.1 = k ∨ ∃ q ∈ toListBMap64 m, q.1 = p.1 := by
  unfold toListBMap64 at hp ⊢
  unfold addBMap64 at hp
  dsimp only at hp
  exact mem_flatN4_updN4 (flatN4 (flatN4 id)) _ k
    (fun x1 p1 hp1 => mem_flatN4_updN4 (flatN4 id) _ k
      (fun x2 p2 hp2 => mem_flatN4_updN4 id _ k
        (fun xs p3 hp3 => addKV_mem k v xs p3 hp3) _ x2 p2 hp2) _ x1 p1 hp1) _ m p hp

public lemma mem_toListBMap64_empty {α : Type} (p : α × ℕ) :
    p ∉ toListBMap64 (emptyBMap64 : BMap64 α) := by
  simp [toListBMap64, emptyBMap64, flatN4]

public abbrev Count256 := N4 (N4 (N4 (N4 ℕ)))

@[expose] public def zeroCount256 : Count256 :=
  ((((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)),
    ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)),
    ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)),
    ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0))),
   (((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)),
    ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)),
    ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)),
    ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0))),
   (((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)),
    ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)),
    ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)),
    ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0))),
   (((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)),
    ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)),
    ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)),
    ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0))))

@[expose] public def getCount256 (t : Count256) (i : ℕ) : ℕ :=
  getN4Idx (i % 4) (getN4Idx ((i / 4) % 4) (getN4Idx ((i / 16) % 4) (getN4Idx (i / 64) t)))

@[expose] public def addCount256 (i w : ℕ) (t : Count256) : Count256 :=
  updN4 (i / 64) (updN4 ((i / 16) % 4) (updN4 ((i / 4) % 4) (updN4 (i % 4) (· + w)))) t

@[expose] public def toListCount256 (kMax : ℕ) (t : Count256) : List ((ℕ × ℕ × ℕ) × ℕ) :=
  (List.range (kMax + 1)).foldl (fun acc0 c0 =>
    (List.range (kMax + 1)).foldl (fun acc1 c1 =>
      (List.range (kMax + 1)).foldl (fun acc2 c2 =>
        match getCount256 t (c0 * 36 + c1 * 6 + c2) with
        | 0 => acc2
        | w + 1 => ((c0, c1, c2), w + 1) :: acc2) acc1) acc0) []

private lemma getN4Idx_const {α : Type} (x : α) (j : ℕ) : getN4Idx j (x, x, x, x) = x := by
  match j with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => rfl

private lemma getCount256_zero (i : ℕ) : getCount256 zeroCount256 i = 0 := by
  unfold getCount256 zeroCount256
  rw [getN4Idx_const, getN4Idx_const, getN4Idx_const, getN4Idx_const]

private lemma getN4Idx_updN4 {α : Type} (i j : ℕ) (hi : i < 4) (hj : j < 4) (f : α → α) (q : N4 α) :
    getN4Idx j (updN4 i f q) = if i = j then f (getN4Idx j q) else getN4Idx j q := by
  rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j <;>
    first | omega | simp [getN4Idx, updN4]

private lemma getCount256_addCount256 {i j : ℕ} (hi : i < 256) (hj : j < 256) (w : ℕ) (t : Count256) :
    getCount256 (addCount256 i w t) j = getCount256 t j + if i = j then w else 0 := by
  unfold getCount256 addCount256
  rw [getN4Idx_updN4 (i / 64) (j / 64) (by omega) (by omega)]
  by_cases h3 : i / 64 = j / 64
  · simp only [h3, ↓reduceIte]
    rw [getN4Idx_updN4 ((i / 16) % 4) ((j / 16) % 4) (by omega) (by omega)]
    by_cases h2 : (i / 16) % 4 = (j / 16) % 4
    · simp only [h2, ↓reduceIte]
      rw [getN4Idx_updN4 ((i / 4) % 4) ((j / 4) % 4) (by omega) (by omega)]
      by_cases h1 : (i / 4) % 4 = (j / 4) % 4
      · simp only [h1, ↓reduceIte]
        rw [getN4Idx_updN4 (i % 4) (j % 4) (by omega) (by omega)]
        by_cases h0 : i % 4 = j % 4
        · have hij : i = j := by omega
          simp only [hij, ↓reduceIte]
        · have hij : i ≠ j := by omega
          simp only [h0, hij, ↓reduceIte, add_zero]
      · have hij : i ≠ j := by omega
        simp only [h1, hij, ↓reduceIte, add_zero]
    · have hij : i ≠ j := by omega
      simp only [h2, hij, ↓reduceIte, add_zero]
  · have hij : i ≠ j := by omega
    simp only [h3, hij, ↓reduceIte, add_zero]

public lemma mem_toListCount256 (kMax : ℕ) (t : Count256) :
    ∀ p ∈ toListCount256 kMax t, p.1.1 ≤ kMax ∧ p.1.2.1 ≤ kMax ∧ p.1.2.2 ≤ kMax := by
  have hfold : ∀ (n : ℕ) (P : ((ℕ × ℕ × ℕ) × ℕ) → Prop)
      (step : List ((ℕ × ℕ × ℕ) × ℕ) → ℕ → List ((ℕ × ℕ × ℕ) × ℕ)),
      (∀ (acc : List ((ℕ × ℕ × ℕ) × ℕ)) (c : ℕ), c < n →
        (∀ p ∈ acc, P p) → ∀ p ∈ step acc c, P p) →
      ∀ (init : List ((ℕ × ℕ × ℕ) × ℕ)), (∀ p ∈ init, P p) →
        ∀ p ∈ (List.range n).foldl step init, P p := by
    intro n P step hstep
    induction n with
    | zero => intro init hinit p hp; simpa using hinit p hp
    | succ m ih =>
      intro init hinit p hp
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hp
      exact hstep _ m (Nat.lt_succ_self m)
        (ih (fun acc c hc => hstep acc c (Nat.lt_succ_of_lt hc)) init hinit) p hp
  unfold toListCount256
  refine hfold (kMax + 1) (fun p => p.1.1 ≤ kMax ∧ p.1.2.1 ≤ kMax ∧ p.1.2.2 ≤ kMax) _ ?_ [] (fun _ h => by simp at h)
  intro acc0 c0 hc0 hacc0
  refine hfold (kMax + 1) _ _ ?_ acc0 hacc0
  intro acc1 c1 hc1 hacc1
  refine hfold (kMax + 1) _ _ ?_ acc1 hacc1
  intro acc2 c2 hc2 hacc2 p hp
  have hv : ∃ v, getCount256 t (c0 * 36 + c1 * 6 + c2) = v := ⟨_, rfl⟩
  rcases hv with ⟨v, hget⟩
  rw [hget] at hp
  cases v with
  | zero => exact hacc2 p hp
  | succ w =>
    rcases List.mem_cons.mp hp with rfl | hrest
    · dsimp only; exact ⟨by omega, by omega, by omega⟩
    · exact hacc2 p hrest

private lemma evalKV_toListCount256 (kMax : ℕ) (t : Count256) (F : ℕ × ℕ × ℕ → ℝ) :
    ((toListCount256 kMax t).map fun p => (p.2 : ℝ) * F p.1).sum =
      ∑ c0 ∈ Finset.range (kMax + 1), ∑ c1 ∈ Finset.range (kMax + 1), ∑ c2 ∈ Finset.range (kMax + 1),
        (getCount256 t (c0 * 36 + c1 * 6 + c2) : ℝ) * F (c0, c1, c2) := by
  have hrange : ∀ (n : ℕ) (step : List ((ℕ × ℕ × ℕ) × ℕ) → ℕ → List ((ℕ × ℕ × ℕ) × ℕ))
      (g : ℕ → ℝ),
      (∀ acc c, ((step acc c).map fun p => (p.2 : ℝ) * F p.1).sum =
        (acc.map fun p => (p.2 : ℝ) * F p.1).sum + g c) →
      ∀ init, (((List.range n).foldl step init).map fun p => (p.2 : ℝ) * F p.1).sum =
        (init.map fun p => (p.2 : ℝ) * F p.1).sum + ∑ c ∈ Finset.range n, g c := by
    intro n step g hstep
    induction n with
    | zero => intro init; simp
    | succ m ih =>
      intro init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Finset.sum_range_succ, hstep, ih]
      ring
  unfold toListCount256
  rw [hrange (kMax + 1) _ (fun c0 => ∑ c1 ∈ Finset.range (kMax + 1), ∑ c2 ∈ Finset.range (kMax + 1),
    (getCount256 t (c0 * 36 + c1 * 6 + c2) : ℝ) * F (c0, c1, c2))]
  · simp
  · intro acc0 c0
    rw [hrange (kMax + 1) _ (fun c1 => ∑ c2 ∈ Finset.range (kMax + 1),
      (getCount256 t (c0 * 36 + c1 * 6 + c2) : ℝ) * F (c0, c1, c2))]
    intro acc1 c1
    rw [hrange (kMax + 1) _ (fun c2 => (getCount256 t (c0 * 36 + c1 * 6 + c2) : ℝ) * F (c0, c1, c2))]
    intro acc2 c2
    have hv : ∃ v, getCount256 t (c0 * 36 + c1 * 6 + c2) = v := ⟨_, rfl⟩
    rcases hv with ⟨v, hget⟩
    rw [hget]
    cases v with
    | zero => simp
    | succ w => simp [add_comm]

private lemma evalKV_toListCount256_zero (kMax : ℕ) (F : ℕ × ℕ × ℕ → ℝ) :
    ((toListCount256 kMax zeroCount256).map fun p => (p.2 : ℝ) * F p.1).sum = 0 := by
  rw [evalKV_toListCount256]
  simp [getCount256_zero]

private lemma evalKV_toListCount256_addCount256 {kMax c0 c1 c2 : ℕ}
    (hk : kMax ≤ 5) (h0 : c0 ≤ kMax) (h1 : c1 ≤ kMax) (h2 : c2 ≤ kMax)
    (w : ℕ) (t : Count256) (F : ℕ × ℕ × ℕ → ℝ) :
    ((toListCount256 kMax (addCount256 (c0 * 36 + c1 * 6 + c2) w t)).map fun p => (p.2 : ℝ) * F p.1).sum =
      ((toListCount256 kMax t).map fun p => (p.2 : ℝ) * F p.1).sum + (w : ℝ) * F (c0, c1, c2) := by
  rw [evalKV_toListCount256, evalKV_toListCount256]
  have hstep : ∀ d0 ∈ Finset.range (kMax + 1), ∀ d1 ∈ Finset.range (kMax + 1), ∀ d2 ∈ Finset.range (kMax + 1),
      (getCount256 (addCount256 (c0 * 36 + c1 * 6 + c2) w t) (d0 * 36 + d1 * 6 + d2) : ℝ) * F (d0, d1, d2) =
        (getCount256 t (d0 * 36 + d1 * 6 + d2) : ℝ) * F (d0, d1, d2) +
          if d0 = c0 ∧ d1 = c1 ∧ d2 = c2 then (w : ℝ) * F (d0, d1, d2) else 0 := by
    intro d0 hd0 d1 hd1 d2 hd2
    simp only [Finset.mem_range] at hd0 hd1 hd2
    rw [getCount256_addCount256 (by omega) (by omega)]
    have hiff : (c0 * 36 + c1 * 6 + c2 = d0 * 36 + d1 * 6 + d2) ↔ (d0 = c0 ∧ d1 = c1 ∧ d2 = c2) := by omega
    by_cases h : d0 = c0 ∧ d1 = c1 ∧ d2 = c2
    · have heq := hiff.mpr h
      simp only [h, heq, and_self, ↓reduceIte, Nat.cast_add]; ring
    · have hne : ¬ (c0 * 36 + c1 * 6 + c2 = d0 * 36 + d1 * 6 + d2) := fun h' => h (hiff.mp h')
      simp only [h, hne, ↓reduceIte, add_zero]
  have hsum :
      (∑ d0 ∈ Finset.range (kMax + 1), ∑ d1 ∈ Finset.range (kMax + 1), ∑ d2 ∈ Finset.range (kMax + 1),
        (getCount256 (addCount256 (c0 * 36 + c1 * 6 + c2) w t) (d0 * 36 + d1 * 6 + d2) : ℝ) * F (d0, d1, d2)) =
      (∑ d0 ∈ Finset.range (kMax + 1), ∑ d1 ∈ Finset.range (kMax + 1), ∑ d2 ∈ Finset.range (kMax + 1),
        (getCount256 t (d0 * 36 + d1 * 6 + d2) : ℝ) * F (d0, d1, d2)) +
      (∑ d0 ∈ Finset.range (kMax + 1), ∑ d1 ∈ Finset.range (kMax + 1), ∑ d2 ∈ Finset.range (kMax + 1),
        if d0 = c0 ∧ d1 = c1 ∧ d2 = c2 then (w : ℝ) * F (d0, d1, d2) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d0 hd0 => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d1 hd1 => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d2 hd2 => hstep d0 hd0 d1 hd1 d2 hd2
  rw [hsum]
  congr 1
  have hdelta :
      (∑ d0 ∈ Finset.range (kMax + 1), ∑ d1 ∈ Finset.range (kMax + 1), ∑ d2 ∈ Finset.range (kMax + 1),
        if d0 = c0 ∧ d1 = c1 ∧ d2 = c2 then (w : ℝ) * F (d0, d1, d2) else 0) = (w : ℝ) * F (c0, c1, c2) := by
    have h2' : ∀ d0 d1,
        (∑ d2 ∈ Finset.range (kMax + 1),
          if d0 = c0 ∧ d1 = c1 ∧ d2 = c2 then (w : ℝ) * F (d0, d1, d2) else 0) =
        if d0 = c0 ∧ d1 = c1 then (w : ℝ) * F (d0, d1, c2) else 0 := by
      intro d0 d1
      by_cases h01 : d0 = c0 ∧ d1 = c1
      · simp only [h01.1, h01.2, true_and, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_range]
        simp [show c2 < kMax + 1 by omega]
      · have hne : ∀ d2, ¬ (d0 = c0 ∧ d1 = c1 ∧ d2 = c2) := fun _ h => h01 ⟨h.1, h.2.1⟩
        simp only [h01, hne, ↓reduceIte, Finset.sum_const_zero]
    simp_rw [h2']
    have h1' : ∀ d0,
        (∑ d1 ∈ Finset.range (kMax + 1),
          if d0 = c0 ∧ d1 = c1 then (w : ℝ) * F (d0, d1, c2) else 0) =
        if d0 = c0 then (w : ℝ) * F (d0, c1, c2) else 0 := by
      intro d0
      by_cases h0' : d0 = c0
      · simp only [h0', true_and, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_range]
        simp [show c1 < kMax + 1 by omega]
      · simp only [h0', false_and, ↓reduceIte, Finset.sum_const_zero]
    simp_rw [h1']
    simp only [Finset.sum_ite_eq', Finset.mem_range, show c0 < kMax + 1 by omega, ↓reduceIte]
  exact hdelta

@[expose] public def popAnd (k a b : ℕ) : ℕ :=
  match k with
  | 0 => 0
  | k' + 1 => (a % 2) * (b % 2) + popAnd k' (a / 2) (b / 2)

private lemma mul_mod2_eq_ite (x y : ℕ) :
    (x % 2) * (y % 2) = if x % 2 = 1 ∧ y % 2 = 1 then 1 else 0 := by
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> simp [hx, hy]

private lemma popAnd_le (k a b : ℕ) : popAnd k a b ≤ k := by
  induction k generalizing a b with
  | zero => simp [popAnd]
  | succ k' ih =>
    unfold popAnd
    have := ih (a / 2) (b / 2)
    rw [mul_mod2_eq_ite]
    split_ifs <;> omega

private lemma popAnd_eq_card (k a b : ℕ) :
    popAnd k a b =
      ((Finset.range k).filter (fun j => (a / 2 ^ j) % 2 = 1 ∧ (b / 2 ^ j) % 2 = 1)).card := by
  have hsum : ∀ n x y, popAnd n x y =
      ∑ j ∈ Finset.range n, if (x / 2 ^ j) % 2 = 1 ∧ (y / 2 ^ j) % 2 = 1 then 1 else 0 := by
    intro n
    induction n with
    | zero => intro x y; simp [popAnd]
    | succ m ih =>
      intro x y
      rw [Finset.sum_range_succ']
      unfold popAnd
      have h0 : (x % 2) * (y % 2) =
          if (x / 2 ^ 0) % 2 = 1 ∧ (y / 2 ^ 0) % 2 = 1 then 1 else 0 := by
        simpa using mul_mod2_eq_ite x y
      have htail : popAnd m (x / 2) (y / 2) =
          ∑ j ∈ Finset.range m, if (x / 2 ^ (j + 1)) % 2 = 1 ∧ (y / 2 ^ (j + 1)) % 2 = 1 then 1 else 0 := by
        rw [ih (x / 2) (y / 2)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ']
      rw [h0, htail, add_comm]
  rw [hsum k a b, Finset.card_filter]

@[expose] public def maskHash3 (m : ℕ × ℕ × ℕ) : ℕ :=
  (m.1 % 4) * 16 + (m.2.1 % 4) * 4 + (m.2.2 % 4)

@[expose] public def profHash3 (t : ℕ × ℕ × ℕ) : ℕ :=
  (t.1 % 8) * 8 + (t.2.1 % 8)

@[expose] public def popcount7 (n : ℕ) : ℕ :=
  (n % 2) + ((n / 2) % 2) + ((n / 4) % 2) + ((n / 8) % 2) +
  ((n / 16) % 2) + ((n / 32) % 2) + ((n / 64) % 2)

@[expose] public def sliceSurvMask (q s kFactor a : ℕ) : ℕ :=
  (List.range kFactor).foldl (fun mask j =>
    if powMod32 2 (s + 12 * j) q == a then mask else mask + 2 ^ j) 0

@[expose] public def slicePowList (q s kFactor : ℕ) : List ℕ :=
  (List.range kFactor).map (fun j => powMod32 2 (s + 12 * j) q)

@[expose] public def maskFromPows (pows : List ℕ) (a : ℕ) : ℕ :=
  (pows.foldl (fun (st : ℕ × ℕ) p =>
    match Nat.beq p a with
    | true => (st.1, 2 * st.2)
    | false => (st.1 + st.2, 2 * st.2)) (0, 1)).1

private lemma maskFromPows_slicePowList (q s kFactor a : ℕ) :
    maskFromPows (slicePowList q s kFactor) a = sliceSurvMask q s kFactor a := by
  have hgen : ∀ n,
      ((List.range n).map (fun j => powMod32 2 (s + 12 * j) q)).foldl (fun (st : ℕ × ℕ) p =>
        match Nat.beq p a with
        | true => (st.1, 2 * st.2)
        | false => (st.1 + st.2, 2 * st.2)) (0, 1) =
      (sliceSurvMask q s n a, 2 ^ n) := by
    intro n
    induction n with
    | zero => simp [sliceSurvMask]
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      have hss : sliceSurvMask q s (m + 1) a =
          if powMod32 2 (s + 12 * m) q == a then sliceSurvMask q s m a else sliceSurvMask q s m a + 2 ^ m := by
        unfold sliceSurvMask
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hss, pow_succ']
      cases hb : Nat.beq (powMod32 2 (s + 12 * m) q) a with
      | true =>
        have hbeq : (powMod32 2 (s + 12 * m) q == a) = true := hb
        simp [hbeq]
      | false =>
        have hbeq : (powMod32 2 (s + 12 * m) q == a) = false := hb
        simp [hbeq]
  exact congrArg Prod.fst (hgen kFactor)

@[expose] public def maskAnd (kFactor a b : ℕ) : ℕ :=
  match kFactor with
  | 0 => 0
  | k + 1 => (a % 2) * (b % 2) + 2 * maskAnd k (a / 2) (b / 2)

@[expose] public def primeMaskDist3 (q kFactor s0 s1 s2 : ℕ) : List ((ℕ × ℕ × ℕ) × ℕ) :=
  match slicePowList q s0 kFactor, slicePowList q s1 kFactor, slicePowList q s2 kFactor with
  | p0, p1, p2 =>
    (List.range q).foldl (fun acc a =>
      addKV (maskFromPows p0 a, maskFromPows p1 a, maskFromPows p2 a) 1 acc) []

@[expose] public def foldBaseMasks3 (qs : List ℕ) (kFactor s0 s1 s2 m0 m1 m2 : ℕ) :
    List ((ℕ × ℕ × ℕ) × ℕ) :=
  qs.foldl (fun st q =>
    match primeMaskDist3 q kFactor s0 s1 s2 with
    | pdist =>
      toListBMap64 (st.foldl (fun acc p =>
        pdist.foldl (fun acc2 d =>
          addBMap64 maskHash3
            (maskAnd kFactor p.1.1 d.1.1, maskAnd kFactor p.1.2.1 d.1.2.1,
             maskAnd kFactor p.1.2.2 d.1.2.2) (p.2 * d.2) acc2) acc) emptyBMap64)) [((m0, m1, m2), 1)]

@[expose] public def combineMasksStep (kFactor : ℕ) (stR : List ((ℕ × ℕ × ℕ) × ℕ))
    (acc : Count256) (p : (ℕ × ℕ × ℕ) × ℕ) : Count256 :=
  stR.foldl (fun t q =>
    match popAnd kFactor p.1.1 q.1.1, popAnd kFactor p.1.2.1 q.1.2.1, popAnd kFactor p.1.2.2 q.1.2.2 with
    | c0, c1, c2 => addCount256 (c0 * 36 + c1 * 6 + c2) (p.2 * q.2) t) acc

@[expose] public def foldBaseProfile3 (qs : List ℕ) (kFactor s0 s1 s2 m0 m1 m2 : ℕ) :
    List ((ℕ × ℕ × ℕ) × ℕ) :=
  match qs.length / 2 with
  | half =>
    match foldBaseMasks3 (qs.take half) kFactor s0 s1 s2 m0 m1 m2,
          foldBaseMasks3 (qs.drop half) kFactor s0 s1 s2 m0 m1 m2 with
    | stL, stR =>
      toListCount256 kFactor (stL.foldl (combineMasksStep kFactor stR) zeroCount256)

@[expose] public def mulProfile3 (pA pB : List ((ℕ × ℕ × ℕ) × ℕ)) : List ((ℕ × ℕ × ℕ) × ℕ) :=
  toListBMap64 (pA.foldl (fun acc a =>
    pB.foldl (fun acc2 b =>
      addBMap64 profHash3 (a.1.1 * b.1.1, a.1.2.1 * b.1.2.1, a.1.2.2 * b.1.2.2) (a.2 * b.2) acc2) acc) emptyBMap64)

public lemma evalKV_primeMaskDist3 (q kFactor s0 s1 s2 : ℕ) (hq : 0 < q)
    (F : ℕ × ℕ × ℕ → ℝ) :
    letI : NeZero q := ⟨hq.ne'⟩
    ((primeMaskDist3 q kFactor s0 s1 s2).map fun p => (p.2 : ℝ) * F p.1).sum =
      ∑ a : ZMod q,
        F (sliceSurvMask q s0 kFactor a.val, sliceSurvMask q s1 kFactor a.val,
           sliceSurvMask q s2 kFactor a.val) := by
  have : NeZero q := ⟨hq.ne'⟩
  have hgen : ∀ (acc : List ((ℕ × ℕ × ℕ) × ℕ)) (xs : List ℕ),
      ((xs.foldl (fun ac a =>
        addKV (maskFromPows (slicePowList q s0 kFactor) a,
               maskFromPows (slicePowList q s1 kFactor) a,
               maskFromPows (slicePowList q s2 kFactor) a) 1 ac) acc).map fun p => (p.2 : ℝ) * F p.1).sum =
        (acc.map fun p => (p.2 : ℝ) * F p.1).sum +
        (xs.map fun a => F (sliceSurvMask q s0 kFactor a, sliceSurvMask q s1 kFactor a,
                            sliceSurvMask q s2 kFactor a)).sum := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp
    | cons a rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, evalKV_addKV, Nat.cast_one,
        one_mul]
      simp only [maskFromPows_slicePowList]
      ring
  unfold primeMaskDist3
  dsimp only
  rw [hgen [] (List.range q)]
  simp only [List.map_nil, List.sum_nil, zero_add]
  have hfin : (Finset.univ : Finset (ZMod q)).sum (fun a =>
      F (sliceSurvMask q s0 kFactor a.val, sliceSurvMask q s1 kFactor a.val,
         sliceSurvMask q s2 kFactor a.val)) =
      ∑ a ∈ Finset.range q,
        F (sliceSurvMask q s0 kFactor a, sliceSurvMask q s1 kFactor a,
           sliceSurvMask q s2 kFactor a) := by
    refine Finset.sum_bij (fun (a : ZMod q) _ => a.val)
      (fun a _ => Finset.mem_range.mpr a.val_lt)
      (fun a₁ _ a₂ _ h => ZMod.val_injective q h)
      (fun n hn => ⟨(n : ZMod q), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)⟩)
      (fun _ _ => rfl)
  rw [hfin]
  have hrange_sum : ∀ (g : ℕ → ℝ) (n : ℕ), ((List.range n).map g).sum = ∑ a ∈ Finset.range n, g a := by
    intro g n
    induction n with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Finset.sum_range_succ, ih]
  exact hrange_sum _ q

public lemma evalKV_fold2_bmap64 {α β γ : Type} [BEq γ] [LawfulBEq γ]
    (h : γ → ℕ) (op : α → β → γ) (xs : List (α × ℕ)) (ys : List (β × ℕ)) (F : γ → ℝ) :
    ((toListBMap64 (xs.foldl (fun acc a =>
      ys.foldl (fun acc2 b => addBMap64 h (op a.1 b.1) (a.2 * b.2) acc2) acc) emptyBMap64)).map
        fun p => (p.2 : ℝ) * F p.1).sum =
      (xs.map fun a => (ys.map fun b => ((a.2 * b.2 : ℕ) : ℝ) * F (op a.1 b.1)).sum).sum := by
  have hinner : ∀ (acc : BMap64 γ) (a : α × ℕ) (bs : List (β × ℕ)),
      ((toListBMap64 (bs.foldl (fun acc2 b => addBMap64 h (op a.1 b.1) (a.2 * b.2) acc2) acc)).map
        fun p => (p.2 : ℝ) * F p.1).sum =
      ((toListBMap64 acc).map fun p => (p.2 : ℝ) * F p.1).sum +
      (bs.map fun b => ((a.2 * b.2 : ℕ) : ℝ) * F (op a.1 b.1)).sum := by
    intro acc a bs
    induction bs generalizing acc with
    | nil => simp
    | cons b rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, evalKV_toListBMap64_addBMap64]
      ring
  have houter : ∀ (acc : BMap64 γ) (as : List (α × ℕ)),
      ((toListBMap64 (as.foldl (fun acc1 a =>
        ys.foldl (fun acc2 b => addBMap64 h (op a.1 b.1) (a.2 * b.2) acc2) acc1) acc)).map
        fun p => (p.2 : ℝ) * F p.1).sum =
      ((toListBMap64 acc).map fun p => (p.2 : ℝ) * F p.1).sum +
      (as.map fun a => (ys.map fun b => ((a.2 * b.2 : ℕ) : ℝ) * F (op a.1 b.1)).sum).sum := by
    intro acc as
    induction as generalizing acc with
    | nil => simp
    | cons a rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, hinner]
      ring
  rw [houter emptyBMap64 xs, evalKV_toListBMap64_empty, zero_add]

public lemma evalKV_fold2 {α β γ : Type} [BEq γ] [LawfulBEq γ]
    (op : α → β → γ) (xs : List (α × ℕ)) (ys : List (β × ℕ)) (F : γ → ℝ) :
    ((xs.foldl (fun acc a =>
      ys.foldl (fun acc2 b => addKV (op a.1 b.1) (a.2 * b.2) acc2) acc) []).map
        fun p => (p.2 : ℝ) * F p.1).sum =
      (xs.map fun a => (ys.map fun b => ((a.2 * b.2 : ℕ) : ℝ) * F (op a.1 b.1)).sum).sum := by
  have hinner : ∀ (acc : List (γ × ℕ)) (a : α × ℕ) (bs : List (β × ℕ)),
      ((bs.foldl (fun acc2 b => addKV (op a.1 b.1) (a.2 * b.2) acc2) acc).map
        fun p => (p.2 : ℝ) * F p.1).sum =
      (acc.map fun p => (p.2 : ℝ) * F p.1).sum +
      (bs.map fun b => ((a.2 * b.2 : ℕ) : ℝ) * F (op a.1 b.1)).sum := by
    intro acc a bs
    induction bs generalizing acc with
    | nil => simp
    | cons b rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, evalKV_addKV]
      ring
  have houter : ∀ (acc : List (γ × ℕ)) (as : List (α × ℕ)),
      ((as.foldl (fun acc1 a =>
        ys.foldl (fun acc2 b => addKV (op a.1 b.1) (a.2 * b.2) acc2) acc1) acc).map
        fun p => (p.2 : ℝ) * F p.1).sum =
      (acc.map fun p => (p.2 : ℝ) * F p.1).sum +
      (as.map fun a => (ys.map fun b => ((a.2 * b.2 : ℕ) : ℝ) * F (op a.1 b.1)).sum).sum := by
    intro acc as
    induction as generalizing acc with
    | nil => simp
    | cons a rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, hinner]
      ring
  simpa using houter [] xs

open scoped Classical in
private noncomputable def mkMask (kFactor M : ℕ) (s m : ℕ) (a : ZMod M) : ℕ :=
  (List.range kFactor).foldl (fun acc j =>
    if (m / 2 ^ j) % 2 = 1 ∧ IsUnit (a - (2 : ZMod M) ^ (s + 12 * j)) then acc + 2 ^ j else acc) 0

private lemma eq_of_bits : ∀ (k x y : ℕ), x < 2 ^ k → y < 2 ^ k →
    (∀ j < k, (x / 2 ^ j) % 2 = (y / 2 ^ j) % 2) → x = y := by
  intro k
  induction k with
  | zero => intro x y hx hy _; omega
  | succ k' ih =>
    intro x y hx hy hbits
    have hx' : x / 2 < 2 ^ k' := by rw [pow_succ'] at hx; omega
    have hy' : y / 2 < 2 ^ k' := by rw [pow_succ'] at hy; omega
    have h0 := hbits 0 (by omega)
    simp only [pow_zero, Nat.div_one] at h0
    have hdiv : x / 2 = y / 2 := ih (x / 2) (y / 2) hx' hy' fun j hj => by
      have := hbits (j + 1) (by omega)
      simpa [pow_succ', ← Nat.div_div_eq_div_mul] using this
    omega

open scoped Classical in
private lemma mkMask_lt (kFactor M s m : ℕ) (a : ZMod M) : mkMask kFactor M s m a < 2 ^ kFactor := by
  unfold mkMask
  induction kFactor with
  | zero => simp
  | succ r ihr =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pow_succ']
    split_ifs <;> omega

open scoped Classical in
private lemma bit_mkMask (kFactor M s m : ℕ) (a : ZMod M) (j : ℕ) (hj : j < kFactor) :
    (mkMask kFactor M s m a / 2 ^ j) % 2 =
      if (m / 2 ^ j) % 2 = 1 ∧ IsUnit (a - (2 : ZMod M) ^ (s + 12 * j)) then 1 else 0 := by
  unfold mkMask
  induction kFactor with
  | zero => omega
  | succ k' ih =>
    have hlt_prev : (List.range k').foldl (fun acc r =>
        if (m / 2 ^ r) % 2 = 1 ∧ IsUnit (a - (2 : ZMod M) ^ (s + 12 * r)) then acc + 2 ^ r else acc) 0 < 2 ^ k' :=
      mkMask_lt k' M s m a
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hjk : j < k'
    · have hdvd : 2 ^ (j + 1) ∣ 2 ^ k' := Nat.pow_dvd_pow 2 hjk
      by_cases hk' : (m / 2 ^ k') % 2 = 1 ∧ IsUnit (a - (2 : ZMod M) ^ (s + 12 * k'))
      · simp only [hk'.1, hk'.2, and_self, ↓reduceIte]
        rcases hdvd with ⟨c, hc⟩
        have h1' : 2 ^ k' = 2 ^ j * (2 * c) := by rw [hc, pow_succ]; ring
        rw [h1', Nat.add_mul_div_left _ _ (by positivity)]
        have hmod2 : ∀ u, (u + 2 * c) % 2 = u % 2 := fun u => by omega
        rw [hmod2]
        exact ih hjk
      · simp only [hk', ↓reduceIte]
        exact ih hjk
    · have hjeq : j = k' := by omega
      subst hjeq
      have hdiv0 := Nat.div_eq_of_lt hlt_prev
      by_cases hj' : (m / 2 ^ j) % 2 = 1 ∧ IsUnit (a - (2 : ZMod M) ^ (s + 12 * j))
      · simp only [hj'.1, hj'.2, and_self, ↓reduceIte]
        have h1' : ((List.range j).foldl (fun acc r =>
            if (m / 2 ^ r) % 2 = 1 ∧ IsUnit (a - (2 : ZMod M) ^ (s + 12 * r)) then acc + 2 ^ r else acc) 0 + 2 ^ j) / 2 ^ j = 1 := by
          have := Nat.add_div_right ((List.range j).foldl (fun acc r =>
            if (m / 2 ^ r) % 2 = 1 ∧ IsUnit (a - (2 : ZMod M) ^ (s + 12 * r)) then acc + 2 ^ r else acc) 0)
            (show 0 < 2 ^ j by positivity)
          omega
        rw [h1']
      · simp only [hj', ↓reduceIte, hdiv0]

open scoped Classical in
private lemma popcount7_mkMask {kFactor : ℕ} (hk : kFactor ≤ 7) (M s m : ℕ) (a : ZMod M) :
    popcount7 (mkMask kFactor M s m a) =
      ((Finset.range kFactor).filter (fun j =>
        (m / 2 ^ j) % 2 = 1 ∧ IsUnit (a - (2 : ZMod M) ^ (s + 12 * j)))).card := by
  have hlt := mkMask_lt kFactor M s m a
  have hsum : popcount7 (mkMask kFactor M s m a) = ∑ j ∈ Finset.range 7, (mkMask kFactor M s m a / 2 ^ j) % 2 := by
    simp [popcount7, Finset.sum_range_succ]
  rw [hsum]
  have hsplit : ∑ j ∈ Finset.range 7, (mkMask kFactor M s m a / 2 ^ j) % 2 =
      ∑ j ∈ Finset.range kFactor, (mkMask kFactor M s m a / 2 ^ j) % 2 := by
    have hsub : Finset.range kFactor ⊆ Finset.range 7 := Finset.range_mono hk
    rw [← Finset.sum_sdiff hsub]
    have hzero : ∑ j ∈ Finset.range 7 \ Finset.range kFactor, (mkMask kFactor M s m a / 2 ^ j) % 2 = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hj
      have hpow_le : 2 ^ kFactor ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj.2
      rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlt hpow_le), Nat.zero_mod]
    omega
  rw [hsplit, Finset.card_filter]
  refine Finset.sum_congr rfl fun j hj => ?_
  exact bit_mkMask kFactor M s m a j (Finset.mem_range.mp hj)

private lemma maskAnd_lt : ∀ (k x y : ℕ), maskAnd k x y < 2 ^ k := by
  intro k
  induction k with
  | zero => intro x y; simp [maskAnd]
  | succ r ihr =>
    intro x y
    unfold maskAnd
    have h1' := ihr (x / 2) (y / 2)
    have hb : (x % 2) * (y % 2) ≤ 1 := by rw [mul_mod2_eq_ite]; split_ifs <;> omega
    rw [pow_succ']; omega

private lemma bit_maskAnd : ∀ (k x y j : ℕ), j < k →
    ((maskAnd k x y) / 2 ^ j) % 2 = if (x / 2 ^ j) % 2 = 1 ∧ (y / 2 ^ j) % 2 = 1 then 1 else 0 := by
  intro k
  induction k with
  | zero => intro x y j hj'; omega
  | succ k' ih =>
    intro x y j hj'
    unfold maskAnd
    cases j with
    | zero =>
      simp only [pow_zero, Nat.div_one]
      rw [mul_mod2_eq_ite]
      by_cases hx : x % 2 = 1 <;> by_cases hy : y % 2 = 1 <;> simp [hx, hy]
    | succ j' =>
      have hb : (x % 2) * (y % 2) ≤ 1 := by rw [mul_mod2_eq_ite]; split_ifs <;> omega
      have hdiv : ∀ b r : ℕ, b ≤ 1 → (b + 2 * r) / 2 ^ (j' + 1) = r / 2 ^ j' := by
        intro b r hb'
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        have h2r : (b + 2 * r) / 2 = r := by omega
        rw [h2r]
      rw [hdiv _ _ hb, ih (x / 2) (y / 2) j' (by omega)]
      simp only [Nat.div_div_eq_div_mul, ← pow_succ']

private lemma sliceSurvMask_lt (q s k a : ℕ) : sliceSurvMask q s k a < 2 ^ k := by
  induction k with
  | zero => simp [sliceSurvMask]
  | succ r ihr =>
    have hs' : sliceSurvMask q s (r + 1) a =
        sliceSurvMask q s r a + if powMod32 2 (s + 12 * r) q == a then 0 else 2 ^ r := by
      unfold sliceSurvMask
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split_ifs <;> omega
    rw [hs', pow_succ']; split_ifs <;> omega

private lemma bit_sliceSurvMask {q : ℕ} (hq : q.Prime) (s k : ℕ) (a₂ : ZMod q)
    (j : ℕ) (hj : j < k) (h32 : s + 12 * k < 2 ^ 32) :
    ((sliceSurvMask q s k a₂.val) / 2 ^ j) % 2 =
      if a₂ ≠ (2 : ZMod q) ^ (s + 12 * j) then 1 else 0 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  induction k with
  | zero => omega
  | succ k' ihk =>
    have hstep : sliceSurvMask q s (k' + 1) a₂.val =
        sliceSurvMask q s k' a₂.val + if powMod32 2 (s + 12 * k') q == a₂.val then 0 else 2 ^ k' := by
      unfold sliceSurvMask
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split_ifs <;> omega
    have hltp : sliceSurvMask q s k' a₂.val < 2 ^ k' := sliceSurvMask_lt q s k' a₂.val
    rw [hstep]
    by_cases hjk' : j < k'
    · by_cases hhit : (powMod32 2 (s + 12 * k') q == a₂.val) = true
      · simp only [hhit, ↓reduceIte, add_zero]
        exact ihk hjk' (by omega)
      · have hfalse : (powMod32 2 (s + 12 * k') q == a₂.val) = false := Bool.eq_false_iff.mpr hhit
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        rcases Nat.pow_dvd_pow 2 hjk' with ⟨c, hc⟩
        have h1' : 2 ^ k' = 2 ^ j * (2 * c) := by rw [hc, pow_succ]; ring
        rw [h1', Nat.add_mul_div_left _ _ (by positivity)]
        have : ∀ u, (u + 2 * c) % 2 = u % 2 := fun u => by omega
        rw [this]; exact ihk hjk' (by omega)
    · have hjeq : j = k' := by omega
      subst hjeq
      have hdiv0 : sliceSurvMask q s j a₂.val / 2 ^ j = 0 := Nat.div_eq_of_lt hltp
      have hcast_a2 : ((a₂.val : ℕ) : ZMod q) = a₂ := ZMod.natCast_zmod_val a₂
      have hne_iff : (powMod32 2 (s + 12 * j) q == a₂.val) = false ↔
          a₂ ≠ (2 : ZMod q) ^ (s + 12 * j) := by
        rw [beq_eq_false_iff_ne, powMod32_eq (by omega)]
        constructor
        · intro hne heq
          apply hne
          have hcast : ((2 ^ (s + 12 * j) : ℕ) : ZMod q) = (a₂.val : ZMod q) := by
            rw [hcast_a2]; simpa using heq.symm
          have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
          change (2 ^ (s + 12 * j)) % q = a₂.val % q at hm
          rwa [Nat.mod_eq_of_lt a₂.val_lt] at hm
        · intro hne heq
          apply hne
          have hm : (2 ^ (s + 12 * j)) % q = a₂.val % q := by rw [heq, Nat.mod_eq_of_lt a₂.val_lt]
          have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
          rw [hcast_a2] at hcast; simpa using hcast.symm
      by_cases hhit : (powMod32 2 (s + 12 * j) q == a₂.val) = true
      · have hnotne : ¬ (a₂ ≠ (2 : ZMod q) ^ (s + 12 * j)) := by
          intro hne; have := hne_iff.mpr hne; simp [hhit] at this
        simp [hhit, hnotne, hdiv0]
      · have hfalse : (powMod32 2 (s + 12 * j) q == a₂.val) = false := Bool.eq_false_iff.mpr hhit
        have hne : a₂ ≠ (2 : ZMod q) ^ (s + 12 * j) := hne_iff.mp hfalse
        have h1' : (sliceSurvMask q s j a₂.val + 2 ^ j) / 2 ^ j = 1 := by
          have := Nat.add_div_right (sliceSurvMask q s j a₂.val) (show 0 < 2 ^ j by positivity)
          omega
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, h1']
        simp [hne]

open scoped Classical in
private lemma maskAnd_mkMask_crt {kFactor M q : ℕ} (hq : q.Prime) (hcop : Nat.Coprime M q)
    (s m : ℕ) (hs : s + 12 * kFactor < 2 ^ 32) (a₁ : ZMod M) (a₂ : ZMod q) :
    maskAnd kFactor (mkMask kFactor M s m a₁) (sliceSurvMask q s kFactor a₂.val) =
      mkMask kFactor (M * q) s m ((ZMod.chineseRemainder hcop).symm (a₁, a₂)) := by
  apply eq_of_bits kFactor _ _ (maskAnd_lt kFactor _ _) (mkMask_lt kFactor (M * q) s m _)
  intro j hj
  rw [bit_maskAnd kFactor _ _ j hj, bit_mkMask kFactor M s m a₁ j hj,
      bit_sliceSurvMask hq s kFactor a₂ j hj hs, bit_mkMask kFactor (M * q) s m _ j hj]
  have hunit_crt :
      IsUnit ((ZMod.chineseRemainder hcop).symm (a₁, a₂) - (2 : ZMod (M * q)) ^ (s + 12 * j)) ↔
        IsUnit (a₁ - (2 : ZMod M) ^ (s + 12 * j)) ∧ a₂ ≠ (2 : ZMod q) ^ (s + 12 * j) := by
    rw [isUnit_zmod_mul_iff hcop]
    have h1 : ZMod.castHom (dvd_mul_right M q) (ZMod M)
        ((ZMod.chineseRemainder hcop).symm (a₁, a₂) - (2 : ZMod (M * q)) ^ (s + 12 * j)) =
        a₁ - (2 : ZMod M) ^ (s + 12 * j) := by
      rw [map_sub, map_pow, map_ofNat, chineseRemainder_symm_cast_left]
    have h2 : ZMod.castHom (dvd_mul_left q M) (ZMod q)
        ((ZMod.chineseRemainder hcop).symm (a₁, a₂) - (2 : ZMod (M * q)) ^ (s + 12 * j)) =
        a₂ - (2 : ZMod q) ^ (s + 12 * j) := by
      rw [map_sub, map_pow, map_ofNat, chineseRemainder_symm_cast_right]
    rw [h1, h2, isUnit_zmod_prime_iff hq, sub_ne_zero]
  simp only [hunit_crt]
  by_cases hm_bit : (m / 2 ^ j) % 2 = 1 <;>
    by_cases hu1 : IsUnit (a₁ - (2 : ZMod M) ^ (s + 12 * j)) <;>
    by_cases hu2 : a₂ ≠ (2 : ZMod q) ^ (s + 12 * j) <;>
    simp [hm_bit, hu1, hu2]

open scoped Classical in
private lemma popAnd_mkMask_crt (kFactor : ℕ) {M1 M2 : ℕ} (hcop : Nat.Coprime M1 M2)
    (s m : ℕ) (a₁ : ZMod M1) (a₂ : ZMod M2) :
    popAnd kFactor (mkMask kFactor M1 s m a₁) (mkMask kFactor M2 s m a₂) =
      ((Finset.range kFactor).filter (fun j =>
        (m / 2 ^ j) % 2 = 1 ∧
          IsUnit ((ZMod.chineseRemainder hcop).symm (a₁, a₂) - (2 : ZMod (M1 * M2)) ^ (s + 12 * j)))).card := by
  rw [popAnd_eq_card]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun hj => ?_
  rw [bit_mkMask kFactor M1 s m a₁ j hj, bit_mkMask kFactor M2 s m a₂ j hj]
  have hunit :
      IsUnit ((ZMod.chineseRemainder hcop).symm (a₁, a₂) - (2 : ZMod (M1 * M2)) ^ (s + 12 * j)) ↔
        IsUnit (a₁ - (2 : ZMod M1) ^ (s + 12 * j)) ∧ IsUnit (a₂ - (2 : ZMod M2) ^ (s + 12 * j)) := by
    rw [isUnit_zmod_mul_iff hcop]
    have h1 : ZMod.castHom (dvd_mul_right M1 M2) (ZMod M1)
        ((ZMod.chineseRemainder hcop).symm (a₁, a₂) - (2 : ZMod (M1 * M2)) ^ (s + 12 * j)) =
        a₁ - (2 : ZMod M1) ^ (s + 12 * j) := by
      rw [map_sub, map_pow, map_ofNat, chineseRemainder_symm_cast_left]
    have h2 : ZMod.castHom (dvd_mul_left M2 M1) (ZMod M2)
        ((ZMod.chineseRemainder hcop).symm (a₁, a₂) - (2 : ZMod (M1 * M2)) ^ (s + 12 * j)) =
        a₂ - (2 : ZMod M2) ^ (s + 12 * j) := by
      rw [map_sub, map_pow, map_ofNat, chineseRemainder_symm_cast_right]
    rw [h1, h2]
  rw [hunit]
  by_cases hm : (m / 2 ^ j) % 2 = 1 <;>
    by_cases hu1 : IsUnit (a₁ - (2 : ZMod M1) ^ (s + 12 * j)) <;>
    by_cases hu2 : IsUnit (a₂ - (2 : ZMod M2) ^ (s + 12 * j)) <;>
    simp [hm, hu1, hu2]

open scoped Classical in
public theorem sum_baseGroup_eq_foldBaseProfile3
    {qs : List ℕ} {kFactor s0 s1 s2 m0 m1 m2 : ℕ}
    (hk : kFactor ≤ 5) (hm0 : m0 < 2 ^ kFactor) (hm1 : m1 < 2 ^ kFactor) (hm2 : m2 < 2 ^ kFactor)
    (hs0 : s0 + 12 * kFactor < 2 ^ 32)
    (hs1 : s1 + 12 * kFactor < 2 ^ 32) (hs2 : s2 + 12 * kFactor < 2 ^ 32)
    (hnodup : qs.Nodup) (hqs : ∀ q ∈ qs, q.Prime)
    (F : ℕ × ℕ × ℕ → ℝ) :
    letI : NeZero qs.prod := ⟨(prod_pos_of_forall_prime hqs).ne'⟩
    ∑ a : ZMod qs.prod,
      F (((Finset.range kFactor).filter (fun j =>
            (m0 / 2 ^ j) % 2 = 1 ∧ IsUnit (a - (2 : ZMod qs.prod) ^ (s0 + 12 * j)))).card,
         ((Finset.range kFactor).filter (fun j =>
            (m1 / 2 ^ j) % 2 = 1 ∧ IsUnit (a - (2 : ZMod qs.prod) ^ (s1 + 12 * j)))).card,
         ((Finset.range kFactor).filter (fun j =>
            (m2 / 2 ^ j) % 2 = 1 ∧ IsUnit (a - (2 : ZMod qs.prod) ^ (s2 + 12 * j)))).card) =
    ((foldBaseProfile3 qs kFactor s0 s1 s2 m0 m1 m2).map fun p => (p.2 : ℝ) * F p.1).sum := by
  have : NeZero qs.prod := ⟨(prod_pos_of_forall_prime hqs).ne'⟩
  have hmasks : ∀ (l : List ℕ) (hlnd : l.Nodup) (hlp : ∀ q ∈ l, q.Prime)
      (G : ℕ × ℕ × ℕ → ℝ),
        letI : NeZero l.prod := ⟨(prod_pos_of_forall_prime hlp).ne'⟩
        ∑ a : ZMod l.prod,
          G (mkMask kFactor l.prod s0 m0 a, mkMask kFactor l.prod s1 m1 a, mkMask kFactor l.prod s2 m2 a) =
        ((foldBaseMasks3 l kFactor s0 s1 s2 m0 m1 m2).map fun p => (p.2 : ℝ) * G p.1).sum := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _ _ G
      change ∑ a : ZMod 1,
        G (mkMask kFactor 1 s0 m0 a, mkMask kFactor 1 s1 m1 a, mkMask kFactor 1 s2 m2 a) =
        ((foldBaseMasks3 [] kFactor s0 s1 s2 m0 m1 m2).map fun p => (p.2 : ℝ) * G p.1).sum
      simp only [foldBaseMasks3, List.foldl_nil, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.cast_one, one_mul, add_zero, Fintype.sum_unique]
      have h1_eq : ∀ s m (a : ZMod 1), m < 2 ^ kFactor → mkMask kFactor 1 s m a = m := by
        intro s m a hm
        apply eq_of_bits kFactor _ _ (mkMask_lt kFactor 1 s m a) hm
        intro j hj
        rw [bit_mkMask kFactor 1 s m a j hj]
        have hu : IsUnit (a - (2 : ZMod 1) ^ (s + 12 * j)) := isUnit_of_subsingleton _
        have hlt2 : (m / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by omega)
        by_cases hb : (m / 2 ^ j) % 2 = 1
        · simp only [hb, hu, and_self, ↓reduceIte]
        · have h0 : (m / 2 ^ j) % 2 = 0 := by omega
          simp only [h0, zero_ne_one, false_and, ↓reduceIte]
      rw [h1_eq s0 m0 _ hm0, h1_eq s1 m1 _ hm1, h1_eq s2 m2 _ hm2]
    | append_singleton rest q ih =>
      intro hnd hall G
      have hnd_rest : rest.Nodup := (List.nodup_append.mp hnd).1
      have hq_not_mem : q ∉ rest := fun hm' => (List.nodup_append.mp hnd).2.2 q hm' q (by simp) rfl
      have hrest_all : ∀ r ∈ rest, r.Prime := fun r hr => hall r (by simp [hr])
      have hq_p : q.Prime := hall q (by simp)
      have hcop : Nat.Coprime rest.prod q :=
        (coprime_prod_of_not_mem hq_p hrest_all hq_not_mem).symm
      have : NeZero rest.prod := ⟨(prod_pos_of_forall_prime hrest_all).ne'⟩
      have : NeZero q := ⟨hq_p.ne_zero⟩
      have : NeZero (rest ++ [q]).prod := ⟨by rw [List.prod_append, List.prod_singleton]; exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
      have hprod_eq : (rest ++ [q]).prod = rest.prod * q := by simp
      have hfold_step : foldBaseMasks3 (rest ++ [q]) kFactor s0 s1 s2 m0 m1 m2 =
          toListBMap64 ((foldBaseMasks3 rest kFactor s0 s1 s2 m0 m1 m2).foldl (fun acc p =>
            (primeMaskDist3 q kFactor s0 s1 s2).foldl (fun acc2 d =>
              addBMap64 maskHash3 (maskAnd kFactor p.1.1 d.1.1, maskAnd kFactor p.1.2.1 d.1.2.1,
                maskAnd kFactor p.1.2.2 d.1.2.2) (p.2 * d.2) acc2) acc) emptyBMap64) := by
        simp [foldBaseMasks3, List.foldl_append]
      rw [hfold_step, evalKV_fold2_bmap64 maskHash3 (op := fun x y : ℕ × ℕ × ℕ =>
        (maskAnd kFactor x.1 y.1, maskAnd kFactor x.2.1 y.2.1, maskAnd kFactor x.2.2 y.2.2))]
      have hrhs :
          ((foldBaseMasks3 rest kFactor s0 s1 s2 m0 m1 m2).map fun p =>
            ((primeMaskDist3 q kFactor s0 s1 s2).map fun d =>
              ((p.2 * d.2 : ℕ) : ℝ) *
                G (maskAnd kFactor p.1.1 d.1.1, maskAnd kFactor p.1.2.1 d.1.2.1,
                   maskAnd kFactor p.1.2.2 d.1.2.2)).sum).sum =
          ((foldBaseMasks3 rest kFactor s0 s1 s2 m0 m1 m2).map fun p =>
            (p.2 : ℝ) * ∑ a₂ : ZMod q,
              G (maskAnd kFactor p.1.1 (sliceSurvMask q s0 kFactor a₂.val),
                 maskAnd kFactor p.1.2.1 (sliceSurvMask q s1 kFactor a₂.val),
                 maskAnd kFactor p.1.2.2 (sliceSurvMask q s2 kFactor a₂.val))).sum := by
        congr 1
        refine List.map_congr_left fun p _ => ?_
        rw [← evalKV_primeMaskDist3 q kFactor s0 s1 s2 hq_p.pos
          (fun d => G (maskAnd kFactor p.1.1 d.1, maskAnd kFactor p.1.2.1 d.2.1,
                       maskAnd kFactor p.1.2.2 d.2.2))]
        have hmul : ∀ (c : ℝ) (xs : List ((ℕ × ℕ × ℕ) × ℕ)) (f : (ℕ × ℕ × ℕ) × ℕ → ℝ),
            (xs.map fun d => c * f d).sum = c * (xs.map f).sum := by
          intro c xs f; induction xs with | nil => simp | cons x t iht => simp [mul_add, iht]
        rw [← hmul]
        congr 1
        refine List.map_congr_left fun d _ => by push_cast; ring
      rw [hrhs, ← ih hnd_rest hrest_all (fun p => ∑ a₂ : ZMod q,
        G (maskAnd kFactor p.1 (sliceSurvMask q s0 kFactor a₂.val),
           maskAnd kFactor p.2.1 (sliceSurvMask q s1 kFactor a₂.val),
           maskAnd kFactor p.2.2 (sliceSurvMask q s2 kFactor a₂.val)))]
      have hcast_eq :
          ∑ a : ZMod (rest ++ [q]).prod,
            G (mkMask kFactor (rest ++ [q]).prod s0 m0 a, mkMask kFactor (rest ++ [q]).prod s1 m1 a,
               mkMask kFactor (rest ++ [q]).prod s2 m2 a) =
          ∑ a : ZMod (rest.prod * q),
            G (mkMask kFactor (rest.prod * q) s0 m0 a, mkMask kFactor (rest.prod * q) s1 m1 a,
               mkMask kFactor (rest.prod * q) s2 m2 a) := by
        let e : ZMod (rest ++ [q]).prod ≃+* ZMod (rest.prod * q) := ZMod.ringEquivCongr hprod_eq
        rw [← Equiv.sum_comp e.symm.toEquiv]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hmk : ∀ s m, mkMask kFactor (rest ++ [q]).prod s m (e.symm a) = mkMask kFactor (rest.prod * q) s m a := by
          intro s m
          apply eq_of_bits kFactor _ _ (mkMask_lt kFactor _ s m _) (mkMask_lt kFactor _ s m _)
          intro j hj
          rw [bit_mkMask kFactor _ s m _ j hj, bit_mkMask kFactor _ s m _ j hj]
          have hmap : e (e.symm a - (2 : ZMod (rest ++ [q]).prod) ^ (s + 12 * j)) =
              a - (2 : ZMod (rest.prod * q)) ^ (s + 12 * j) := by
            rw [map_sub, map_pow, map_ofNat, e.apply_symm_apply]
          have hu_iff : IsUnit (e.symm a - (2 : ZMod (rest ++ [q]).prod) ^ (s + 12 * j)) ↔
              IsUnit (a - (2 : ZMod (rest.prod * q)) ^ (s + 12 * j)) := by
            rw [← hmap]; exact (MulEquiv.isUnit_map e.toMulEquiv).symm
          simp only [hu_iff]
          by_cases h : (m / 2 ^ j) % 2 = 1 ∧ IsUnit (a - (2 : ZMod (rest.prod * q)) ^ (s + 12 * j)) <;> simp [h]
        change G (mkMask kFactor (rest ++ [q]).prod s0 m0 (e.symm a),
                  mkMask kFactor (rest ++ [q]).prod s1 m1 (e.symm a),
                  mkMask kFactor (rest ++ [q]).prod s2 m2 (e.symm a)) = _
        rw [hmk s0 m0, hmk s1 m1, hmk s2 m2]
      rw [hcast_eq, sum_zmod_mul_eq hcop]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
      rw [maskAnd_mkMask_crt hq_p hcop s0 m0 hs0 a₁ a₂,
          maskAnd_mkMask_crt hq_p hcop s1 m1 hs1 a₁ a₂,
          maskAnd_mkMask_crt hq_p hcop s2 m2 hs2 a₁ a₂]
  let half := qs.length / 2
  let qsL := qs.take half
  let qsR := qs.drop half
  have hsplit : qsL ++ qsR = qs := List.take_append_drop half qs
  have hnd_split : (qsL ++ qsR).Nodup := hsplit.symm ▸ hnodup
  have hndL : qsL.Nodup := (List.nodup_append.mp hnd_split).1
  have hndR : qsR.Nodup := (List.nodup_append.mp hnd_split).2.1
  have hpL : ∀ q ∈ qsL, q.Prime := fun q hq => hqs q (hsplit ▸ List.mem_append_left _ hq)
  have hpR : ∀ q ∈ qsR, q.Prime := fun q hq => hqs q (hsplit ▸ List.mem_append_right _ hq)
  have hdisjLR : ∀ q ∈ qsL, q ∉ qsR := fun q hq hqR => (List.nodup_append.mp hnd_split).2.2 q hq q hqR rfl
  have hcopLR : Nat.Coprime qsL.prod qsR.prod := coprime_prod_of_disjoint hpL hpR hdisjLR
  have : NeZero qsL.prod := ⟨(prod_pos_of_forall_prime hpL).ne'⟩
  have : NeZero qsR.prod := ⟨(prod_pos_of_forall_prime hpR).ne'⟩
  have hprodLR : qs.prod = qsL.prod * qsR.prod := by rw [← hsplit, List.prod_append]
  have : NeZero (qsL.prod * qsR.prod) := ⟨hprodLR ▸ NeZero.ne qs.prod⟩
  let stL := foldBaseMasks3 qsL kFactor s0 s1 s2 m0 m1 m2
  let stR := foldBaseMasks3 qsR kFactor s0 s1 s2 m0 m1 m2
  have hcomb :
      ((foldBaseProfile3 qs kFactor s0 s1 s2 m0 m1 m2).map fun p => (p.2 : ℝ) * F p.1).sum =
      (stL.map fun p => (stR.map fun q =>
        ((p.2 * q.2 : ℕ) : ℝ) *
          F (popAnd kFactor p.1.1 q.1.1, popAnd kFactor p.1.2.1 q.1.2.1, popAnd kFactor p.1.2.2 q.1.2.2)).sum).sum := by
    have hstep_eval : ∀ (t0 : Count256) (p : (ℕ × ℕ × ℕ) × ℕ) (rs : List ((ℕ × ℕ × ℕ) × ℕ)),
        ((toListCount256 kFactor (combineMasksStep kFactor rs t0 p)).map fun x => (x.2 : ℝ) * F x.1).sum =
          ((toListCount256 kFactor t0).map fun x => (x.2 : ℝ) * F x.1).sum +
            (rs.map fun q => ((p.2 * q.2 : ℕ) : ℝ) *
              F (popAnd kFactor p.1.1 q.1.1, popAnd kFactor p.1.2.1 q.1.2.1, popAnd kFactor p.1.2.2 q.1.2.2)).sum := by
      intro t0 p rs
      unfold combineMasksStep
      induction rs generalizing t0 with
      | nil => simp
      | cons q rest ih =>
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
        rw [evalKV_toListCount256_addCount256 hk (popAnd_le kFactor _ _) (popAnd_le kFactor _ _) (popAnd_le kFactor _ _)]
        ring
    have houter : ∀ (t0 : Count256) (ls : List ((ℕ × ℕ × ℕ) × ℕ)),
        ((toListCount256 kFactor (ls.foldl (combineMasksStep kFactor stR) t0)).map fun x => (x.2 : ℝ) * F x.1).sum =
          ((toListCount256 kFactor t0).map fun x => (x.2 : ℝ) * F x.1).sum +
            (ls.map fun p => (stR.map fun q => ((p.2 * q.2 : ℕ) : ℝ) *
              F (popAnd kFactor p.1.1 q.1.1, popAnd kFactor p.1.2.1 q.1.2.1, popAnd kFactor p.1.2.2 q.1.2.2)).sum).sum := by
      intro t0 ls
      induction ls generalizing t0 with
      | nil => simp
      | cons p rest ih =>
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, hstep_eval]
        ring
    unfold foldBaseProfile3
    dsimp only
    rw [show qs.take (qs.length / 2) = qsL from rfl, show qs.drop (qs.length / 2) = qsR from rfl]
    change ((toListCount256 kFactor (stL.foldl (combineMasksStep kFactor stR) zeroCount256)).map
      fun x => (x.2 : ℝ) * F x.1).sum = _
    rw [houter zeroCount256 stL, evalKV_toListCount256_zero, zero_add]
  rw [hcomb]
  have hmul : ∀ (c : ℝ) (xs : List ((ℕ × ℕ × ℕ) × ℕ)) (f : (ℕ × ℕ × ℕ) × ℕ → ℝ),
      (xs.map fun q => c * f q).sum = c * (xs.map f).sum := by
    intro c xs f; induction xs with | nil => simp | cons x t iht => simp [mul_add, iht]
  have hrewriteR :
      (stL.map fun p => (stR.map fun q =>
        ((p.2 * q.2 : ℕ) : ℝ) *
          F (popAnd kFactor p.1.1 q.1.1, popAnd kFactor p.1.2.1 q.1.2.1, popAnd kFactor p.1.2.2 q.1.2.2)).sum).sum =
      (stL.map fun p => (p.2 : ℝ) * ∑ a₂ : ZMod qsR.prod,
        F (popAnd kFactor p.1.1 (mkMask kFactor qsR.prod s0 m0 a₂),
           popAnd kFactor p.1.2.1 (mkMask kFactor qsR.prod s1 m1 a₂),
           popAnd kFactor p.1.2.2 (mkMask kFactor qsR.prod s2 m2 a₂))).sum := by
    congr 1
    refine List.map_congr_left fun p _ => ?_
    rw [hmasks qsR hndR hpR (fun q => F (popAnd kFactor p.1.1 q.1, popAnd kFactor p.1.2.1 q.2.1,
      popAnd kFactor p.1.2.2 q.2.2))]
    rw [← hmul]
    congr 1
    refine List.map_congr_left fun q _ => by push_cast; ring
  rw [hrewriteR, ← hmasks qsL hndL hpL (fun p => ∑ a₂ : ZMod qsR.prod,
    F (popAnd kFactor p.1 (mkMask kFactor qsR.prod s0 m0 a₂),
       popAnd kFactor p.2.1 (mkMask kFactor qsR.prod s1 m1 a₂),
       popAnd kFactor p.2.2 (mkMask kFactor qsR.prod s2 m2 a₂)))]
  let e : ZMod qs.prod ≃+* ZMod (qsL.prod * qsR.prod) := ZMod.ringEquivCongr hprodLR
  rw [← Equiv.sum_comp e.symm.toEquiv, sum_zmod_mul_eq hcopLR]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
  rw [popAnd_mkMask_crt kFactor hcopLR s0 m0 a₁ a₂,
      popAnd_mkMask_crt kFactor hcopLR s1 m1 a₁ a₂,
      popAnd_mkMask_crt kFactor hcopLR s2 m2 a₁ a₂]
  have hcard_e : ∀ s m,
      ((Finset.range kFactor).filter (fun j =>
        (m / 2 ^ j) % 2 = 1 ∧ IsUnit (e.symm ((ZMod.chineseRemainder hcopLR).symm (a₁, a₂)) - (2 : ZMod qs.prod) ^ (s + 12 * j)))).card =
      ((Finset.range kFactor).filter (fun j =>
        (m / 2 ^ j) % 2 = 1 ∧ IsUnit ((ZMod.chineseRemainder hcopLR).symm (a₁, a₂) - (2 : ZMod (qsL.prod * qsR.prod)) ^ (s + 12 * j)))).card := by
    intro s m
    congr 1; ext j; simp only [Finset.mem_filter]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    have hmap : e (e.symm ((ZMod.chineseRemainder hcopLR).symm (a₁, a₂)) - (2 : ZMod qs.prod) ^ (s + 12 * j)) =
        (ZMod.chineseRemainder hcopLR).symm (a₁, a₂) - (2 : ZMod (qsL.prod * qsR.prod)) ^ (s + 12 * j) := by
      rw [map_sub, map_pow, map_ofNat, e.apply_symm_apply]
    rw [← hmap]; exact (MulEquiv.isUnit_map e.toMulEquiv).symm
  simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
  rw [hcard_e s0 m0, hcard_e s1 m1, hcard_e s2 m2]
  convert rfl

end RomanoffUpperBound
