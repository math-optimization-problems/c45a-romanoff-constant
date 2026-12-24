module

public import RomanoffUpperBound.CRTCollapse


namespace RomanoffUpperBound

@[expose] public def g4 : List ℕ := [97, 673, 17, 257, 241]
@[expose] public def g3 : List ℕ := [73, 19, 37, 109]
@[expose] public def g5 : List ℕ := [31, 11, 41, 61, 151, 331]

@[expose] public def clusters1 : List (ℕ × List ℕ) :=
[
  (7, [127, 43, 29, 113]),
  (11, [23, 89, 397, 683, 2113]),
  (13, [53, 157, 1613, 2731, 8191]),
  (23, [47, 277, 1013, 1657, 30269]),
  (29, [59, 233, 1103, 2089]),
  (17, [137, 953, 26317, 43691]),
  (37, [149, 223, 593, 1777]),
  (19, [229, 457]),
  (41, [83, 10169, 13367]),
  (43, [173, 431, 9719]),
  (53, [107, 6361]),
  (83, [167, 499, 997, 1163, 2657]),
  (47, [283, 2351, 3761, 4513]),
  (73, [293, 439, 1753, 9929]),
  (89, [179, 1069]),
  (67, [269]),
  (97, [389, 971, 1553, 3881, 4657, 5821, 11447, 31817]),
  (79, [317, 2687]),
  (113, [227, 3391, 23279, 48817]),
  (131, [263, 1049]),
  (61, [733, 1709]),
  (59, [1181, 2833, 3541, 37171]),
  (107, [643, 857]),
  (71, [569]),
  (179, [359, 1433]),
  (173, [347, 4153]),
  (127, [509, 18797, 26417]),
  (191, [383, 3821]),
  (139, [557]),
  (233, [467, 1399, 27961, 30757]),
  (101, [809]),
  (239, [479, 1913, 5737]),
  (31, [5581, 8681, 49477]),
  (163, [653, 9781]),
  (149, [1193, 1789]),
  (193, [773, 3089, 6563])
]

@[expose] public def clusters2 : List (ℕ × List ℕ) :=
[
  (7, [127, 43]),
  (11, [23, 89]),
  (23, [47]),
  (29, [233, 1103, 2089]),
  (37, [223]),
  (83, [167]),
  (43, [431, 9719]),
  (73, [439]),
  (131, [263]),
  (179, [359, 1433]),
  (47, [2351, 4513]),
  (191, [383]),
  (239, [479, 1913, 5737]),
  (13, [8191]),
  (251, [503]),
  (79, [2687])
]

@[expose] public def S_SCALE : ℕ := 1000000000
@[expose] public def W_INIT : ℕ := 1152921504606846976
@[expose] public def K_DEN : ℕ := 1000000000000
@[expose] public def K1_NUM : ℕ := 9726396459
@[expose] public def K2_NUM : ℕ := 7902942293

@[expose] public def allQs1 : List ℕ := [3, 5, 7, 13] ++ g4 ++ g3 ++ g5 ++ clusters1.flatMap Prod.snd
@[expose] public def allQs2 : List ℕ := [3, 5, 7, 13] ++ g4 ++ g3 ++ g5 ++ clusters2.flatMap Prod.snd

private def checkPrimeOdd (q : ℕ) : Bool :=
  isPrimeCheck q && (q % 2 == 1)

private def checkCluster (step : ℕ) (c : ℕ × List ℕ) : Bool :=
  isPrimeCheck c.1 && (Nat.gcd 720 c.1 == 1) &&
    c.2.all (fun q => powMod32 2 (step * c.1) q == 1 && !(powMod32 2 step q == 1))

private lemma checkPrimeOdd_sound {q : ℕ} (h : checkPrimeOdd q = true) : q.Prime ∧ Odd q := by
  unfold checkPrimeOdd at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨prime_of_isPrimeCheck h.1, ⟨q / 2, by omega⟩⟩

public theorem allQs1_nodup : allQs1.Nodup := by decide +kernel
public theorem allQs2_nodup : allQs2.Nodup := by decide +kernel
public theorem clusters1_m_nodup : (clusters1.map Prod.fst).Nodup := by decide +kernel
public theorem clusters2_m_nodup : (clusters2.map Prod.fst).Nodup := by decide +kernel
public theorem coreQs_nodup : ([3, 5, 7, 13] : List ℕ).Nodup := by decide +kernel

private theorem allQs1_check : allQs1.all checkPrimeOdd = true := by decide +kernel
private theorem allQs2_check : allQs2.all checkPrimeOdd = true := by decide +kernel

public theorem allQs1_prime_odd : ∀ q ∈ allQs1, q.Prime ∧ Odd q := fun q hq =>
  checkPrimeOdd_sound (List.all_eq_true.mp allQs1_check q hq)

public theorem allQs2_prime_odd : ∀ q ∈ allQs2, q.Prime ∧ Odd q := fun q hq =>
  checkPrimeOdd_sound (List.all_eq_true.mp allQs2_check q hq)

public theorem coreQs_prime_odd : ∀ q ∈ ([3, 5, 7, 13] : List ℕ), q.Prime ∧ Odd q := fun q hq =>
  allQs1_prime_odd q (by simp only [allQs1, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl hq))))

private theorem g4_pow48_check : g4.all (fun q => powMod32 2 48 q == 1) = true := by decide +kernel
private theorem g3_pow36_check : g3.all (fun q => powMod32 2 36 q == 1) = true := by decide +kernel
private theorem g5_pow60_check : g5.all (fun q => powMod32 2 60 q == 1) = true := by decide +kernel

public theorem g4_pow48 : ∀ q ∈ g4, (2 : ZMod q) ^ 48 = 1 := fun q hq => by
  have h1 : powMod32 2 48 q = 1 := beq_iff_eq.mp (List.all_eq_true.mp g4_pow48_check q hq)
  have hgt : 1 < q := (allQs1_prime_odd q (by simp [allQs1, hq])).1.one_lt
  exact two_pow_eq_one_zmod (by omega) hgt h1

public theorem g3_pow36 : ∀ q ∈ g3, (2 : ZMod q) ^ 36 = 1 := fun q hq => by
  have h1 : powMod32 2 36 q = 1 := beq_iff_eq.mp (List.all_eq_true.mp g3_pow36_check q hq)
  have hgt : 1 < q := (allQs1_prime_odd q (by simp [allQs1, hq])).1.one_lt
  exact two_pow_eq_one_zmod (by omega) hgt h1

public theorem g5_pow60 : ∀ q ∈ g5, (2 : ZMod q) ^ 60 = 1 := fun q hq => by
  have h1 : powMod32 2 60 q = 1 := beq_iff_eq.mp (List.all_eq_true.mp g5_pow60_check q hq)
  have hgt : 1 < q := (allQs1_prime_odd q (by simp [allQs1, hq])).1.one_lt
  exact two_pow_eq_one_zmod (by omega) hgt h1

private theorem clusters1_check : clusters1.all (checkCluster 4) = true := by decide +kernel
private theorem clusters2_check : clusters2.all (checkCluster 2) = true := by decide +kernel
private theorem clusters1_exp_lt : clusters1.all (fun c => 4 * c.1 < 2 ^ 32) = true := by decide +kernel
private theorem clusters2_exp_lt : clusters2.all (fun c => 2 * c.1 < 2 ^ 32) = true := by decide +kernel

private lemma clusters_valid_of_check {step : ℕ} (hstep_lt : step < 2 ^ 32)
    {cs : List (ℕ × List ℕ)}
    (hchk : cs.all (checkCluster step) = true)
    (helt : cs.all (fun c => step * c.1 < 2 ^ 32) = true)
    (hgt1 : ∀ c ∈ cs, ∀ q ∈ c.2, 1 < q) :
    ∀ c ∈ cs, c.1.Prime ∧ Nat.Coprime 720 c.1 ∧
      ∀ q ∈ c.2, (2 : ZMod q) ^ (step * c.1) = 1 ∧ (2 : ZMod q) ^ step ≠ 1 := by
  intro c hc
  have h1 := List.all_eq_true.mp hchk c hc
  have h2 := decide_eq_true_eq.mp (List.all_eq_true.mp helt c hc)
  unfold checkCluster at h1
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  refine ⟨prime_of_isPrimeCheck h1.1.1, Nat.coprime_iff_gcd_eq_one.mpr h1.1.2, fun q hq => ?_⟩
  have hqchk := List.all_eq_true.mp h1.2 q hq
  rw [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hqchk
  exact ⟨two_pow_eq_one_zmod h2 (hgt1 c hc q hq) hqchk.1, two_pow_ne_one_zmod hstep_lt (hgt1 c hc q hq) hqchk.2⟩

public theorem clusters1_valid :
    ∀ c ∈ clusters1, c.1.Prime ∧ Nat.Coprime 720 c.1 ∧
      ∀ q ∈ c.2, (2 : ZMod q) ^ (4 * c.1) = 1 ∧ (2 : ZMod q) ^ 4 ≠ 1 :=
  clusters_valid_of_check (by omega) clusters1_check clusters1_exp_lt fun c hc q hq =>
    (allQs1_prime_odd q (by simp only [allQs1, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨c, hc, hq⟩)).1.one_lt

public theorem clusters2_valid :
    ∀ c ∈ clusters2, c.1.Prime ∧ Nat.Coprime 720 c.1 ∧
      ∀ q ∈ c.2, (2 : ZMod q) ^ (2 * c.1) = 1 ∧ (2 : ZMod q) ^ 2 ≠ 1 :=
  clusters_valid_of_check (by omega) clusters2_check clusters2_exp_lt fun c hc q hq =>
    (allQs2_prime_odd q (by simp only [allQs2, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨c, hc, hq⟩)).1.one_lt

public theorem K1_bound_cert :
    allQs1.prod * 10000000000 * K_DEN ≤
      K1_NUM * 720 * (allQs1.map (fun q => q - 1)).prod * 6931471803 := by decide +kernel

public theorem K2_bound_cert :
    allQs2.prod * 10000000000 * K_DEN ≤
      K2_NUM * 720 * (allQs2.map (fun q => q - 1)).prod * 6931471803 := by decide +kernel

private theorem two_pow_T_of_valid {step M : ℕ} (hstep12 : step ∣ 12)
    {cs : List (ℕ × List ℕ)} {qs : List ℕ}
    (hqs_eq : qs = [3, 5, 7, 13] ++ g4 ++ g3 ++ g5 ++ cs.flatMap Prod.snd)
    (hM : M = qs.prod)
    (hnd : qs.Nodup)
    (hp : ∀ q ∈ qs, q.Prime ∧ Odd q)
    (hcs : ∀ c ∈ cs, c.1.Prime ∧ Nat.Coprime 720 c.1 ∧
      ∀ q ∈ c.2, (2 : ZMod q) ^ (step * c.1) = 1 ∧ (2 : ZMod q) ^ step ≠ 1) :
    (2 : ZMod M) ^ (720 * clustersPer cs) = 1 := by
  subst hM
  apply two_pow_eq_one_prod hnd (fun q hq => (hp q hq).1)
  intro q hq
  have hq' : q ∈ [3, 5, 7, 13] ++ g4 ++ g3 ++ g5 ++ cs.flatMap Prod.snd := hqs_eq ▸ hq
  simp only [List.mem_append] at hq'
  rcases hq' with (((hq0 | hq4) | hq3) | hq5) | hqc
  · have h12 : (2 : ZMod q) ^ 12 = 1 := by
      have : ∀ r ∈ ([3, 5, 7, 13] : List ℕ), powMod32 2 12 r = 1 := by decide +kernel
      exact two_pow_eq_one_zmod (by omega) (hp q hq).1.one_lt (this q hq0)
    have hdvd : 12 ∣ 720 * clustersPer cs := dvd_mul_of_dvd_left (by decide +kernel) _
    rcases hdvd with ⟨k, hk⟩; rw [hk, pow_mul, h12, one_pow]
  · have hdvd : 48 ∣ 720 * clustersPer cs := dvd_mul_of_dvd_left (by decide +kernel) _
    rcases hdvd with ⟨k, hk⟩; rw [hk, pow_mul, g4_pow48 q hq4, one_pow]
  · have hdvd : 36 ∣ 720 * clustersPer cs := dvd_mul_of_dvd_left (by decide +kernel) _
    rcases hdvd with ⟨k, hk⟩; rw [hk, pow_mul, g3_pow36 q hq3, one_pow]
  · have hdvd : 60 ∣ 720 * clustersPer cs := dvd_mul_of_dvd_left (by decide +kernel) _
    rcases hdvd with ⟨k, hk⟩; rw [hk, pow_mul, g5_pow60 q hq5, one_pow]
  · rcases List.mem_flatMap.mp hqc with ⟨c, hc, hqc'⟩
    have hdvd : step * c.1 ∣ 720 * clustersPer cs :=
      mul_dvd_mul (dvd_trans hstep12 (by decide +kernel)) (List.dvd_prod (List.mem_map.mpr ⟨c, hc, rfl⟩))
    rcases hdvd with ⟨k, hk⟩
    rw [hk, pow_mul, ((hcs c hc).2.2 q hqc').1, one_pow]

public theorem allQs1_pow_T1 {M : ℕ} (hM : M = allQs1.prod) :
    (2 : ZMod M) ^ (720 * clustersPer clusters1) = 1 :=
  two_pow_T_of_valid (by decide +kernel) rfl hM allQs1_nodup allQs1_prime_odd clusters1_valid

public theorem allQs2_pow_T2 {M : ℕ} (hM : M = allQs2.prod) :
    (2 : ZMod M) ^ (720 * clustersPer clusters2) = 1 :=
  two_pow_T_of_valid (by decide +kernel) rfl hM allQs2_nodup allQs2_prime_odd clusters2_valid

end RomanoffUpperBound
