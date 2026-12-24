module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Finset.Card
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum


namespace RomanoffUpperBound

open Complex MeasureTheory Filter Topology Set
open ArithmeticFunction.vonMangoldt
open DirichletCharacter


private lemma hasDerivAt_inv_horiz (c : ℝ) (hc : c ≠ 0) (x : ℝ) :
    HasDerivAt
      (fun t : ℝ =>
        ((Real.log (t ^ 2 + c ^ 2) / 2 : ℝ) : ℂ) -
          (Real.arctan (t / c) : ℂ) * I)
      (((x : ℂ) + (c : ℂ) * I)⁻¹) x := by
  have hpos : 0 < x ^ 2 + c ^ 2 := by positivity
  have hre : HasDerivAt (fun t : ℝ => Real.log (t ^ 2 + c ^ 2) / 2) (x / (x ^ 2 + c ^ 2)) x := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + c ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (c ^ 2)
    have h2 := (h1.log hpos.ne').div_const 2
    convert h2 using 1
    field_simp
  have him : HasDerivAt (fun t : ℝ => Real.arctan (t / c)) (c / (x ^ 2 + c ^ 2)) x := by
    have h1 : HasDerivAt (fun t : ℝ => t / c) (1 / c) x := by
      simpa using (hasDerivAt_id x).div_const c
    have h2 := h1.arctan
    convert h2 using 1
    field_simp
    ring
  have hcomb : HasDerivAt
      (fun t : ℝ =>
        ((Real.log (t ^ 2 + c ^ 2) / 2 : ℝ) : ℂ) - (Real.arctan (t / c) : ℂ) * I)
      (((x / (x ^ 2 + c ^ 2) : ℝ) : ℂ) - ((c / (x ^ 2 + c ^ 2) : ℝ) : ℂ) * I) x :=
    hre.ofReal_comp.sub (him.ofReal_comp.mul_const I)
  convert hcomb using 1
  have hz : ((x : ℂ) + (c : ℂ) * I) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp [hc] at this
  have hden : (x : ℂ) ^ 2 + (c : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hpos.ne'
  apply inv_eq_of_mul_eq_one_right
  push_cast
  field_simp [hden]
  calc ((x : ℂ) + (c : ℂ) * I) * ((x : ℂ) - (c : ℂ) * I)
      = (x : ℂ) ^ 2 - (c : ℂ) ^ 2 * I ^ 2 := by ring
    _ = (x : ℂ) ^ 2 + (c : ℂ) ^ 2 := by rw [Complex.I_sq]; ring

private lemma hasDerivAt_inv_vert (a : ℝ) (ha : a ≠ 0) (y : ℝ) :
    HasDerivAt
      (fun t : ℝ =>
        ((Real.log (a ^ 2 + t ^ 2) / 2 : ℝ) : ℂ) +
          (Real.arctan (t / a) : ℂ) * I)
      (I * ((a : ℂ) + (y : ℂ) * I)⁻¹) y := by
  have hpos : 0 < a ^ 2 + y ^ 2 := by positivity
  have hre : HasDerivAt (fun t : ℝ => Real.log (a ^ 2 + t ^ 2) / 2) (y / (a ^ 2 + y ^ 2)) y := by
    have h1 : HasDerivAt (fun t : ℝ => a ^ 2 + t ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add (a ^ 2)
    have h2 := (h1.log hpos.ne').div_const 2
    convert h2 using 1
    field_simp
  have him : HasDerivAt (fun t : ℝ => Real.arctan (t / a)) (a / (a ^ 2 + y ^ 2)) y := by
    have h1 : HasDerivAt (fun t : ℝ => t / a) (1 / a) y := by
      simpa using (hasDerivAt_id y).div_const a
    have h2 := h1.arctan
    convert h2 using 1
    field_simp
  have hcomb : HasDerivAt
      (fun t : ℝ =>
        ((Real.log (a ^ 2 + t ^ 2) / 2 : ℝ) : ℂ) + (Real.arctan (t / a) : ℂ) * I)
      (((y / (a ^ 2 + y ^ 2) : ℝ) : ℂ) + ((a / (a ^ 2 + y ^ 2) : ℝ) : ℂ) * I) y :=
    hre.ofReal_comp.add (him.ofReal_comp.mul_const I)
  convert hcomb using 1
  have hz : ((a : ℂ) + (y : ℂ) * I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [ha] at this
  have hden : (a : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hpos.ne'
  apply mul_right_cancel₀ hz
  rw [mul_assoc, inv_mul_cancel₀ hz, mul_one]
  push_cast
  field_simp [hden]
  calc I * ((a : ℂ) ^ 2 + (y : ℂ) ^ 2)
      = (a : ℂ) * (y : ℂ) + ((a : ℂ) ^ 2 + (y : ℂ) ^ 2) * I + (a : ℂ) * (y : ℂ) * (-1) := by ring
    _ = (a : ℂ) * (y : ℂ) + ((a : ℂ) ^ 2 + (y : ℂ) ^ 2) * I + (a : ℂ) * (y : ℂ) * I ^ 2 := by
        rw [Complex.I_sq]
    _ = ((y : ℂ) + I * (a : ℂ)) * ((a : ℂ) + I * (y : ℂ)) := by ring

private lemma rect_boundary_integral_inv {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    (∫ x : ℝ in (-δ)..R, (((x : ℂ) + (-R : ℝ) * I)⁻¹)) -
    (∫ x : ℝ in (-δ)..R, (((x : ℂ) + (R : ℝ) * I)⁻¹)) +
    I • (∫ y : ℝ in (-R)..R, (((R : ℂ) + (y : ℂ) * I)⁻¹)) -
    I • (∫ y : ℝ in (-R)..R, (((-δ : ℝ) + (y : ℂ) * I)⁻¹)) =
      2 * Real.pi * I := by
  have hcont_h : ∀ (c : ℝ), c ≠ 0 → Continuous (fun x : ℝ => ((x : ℂ) + (c : ℂ) * I)⁻¹) := by
    intro c hc
    refine Continuous.inv₀ (by fun_prop) fun x => ?_
    intro h
    have := congrArg Complex.im h
    simp [hc] at this
  have hcont_v : ∀ (a : ℝ), a ≠ 0 → Continuous (fun y : ℝ => I * ((a : ℂ) + (y : ℂ) * I)⁻¹) := by
    intro a ha
    refine continuous_const.mul <| Continuous.inv₀ (by fun_prop) fun y => ?_
    intro h
    have := congrArg Complex.re h
    simp [ha] at this
  have hbot :
      (∫ x : ℝ in (-δ)..R, (((x : ℂ) + (-R : ℝ) * I)⁻¹)) =
        (((Real.log (R ^ 2 + (-R) ^ 2) / 2 : ℝ) : ℂ) - (Real.arctan (R / (-R)) : ℂ) * I) -
        (((Real.log ((-δ) ^ 2 + (-R) ^ 2) / 2 : ℝ) : ℂ) - (Real.arctan ((-δ) / (-R)) : ℂ) * I) := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_inv_horiz (-R) (neg_ne_zero.mpr hR.ne') x)
      ((hcont_h (-R) (neg_ne_zero.mpr hR.ne')).intervalIntegrable (-δ) R)
    simpa [Complex.ofReal_neg] using this
  have htop :
      (∫ x : ℝ in (-δ)..R, (((x : ℂ) + (R : ℝ) * I)⁻¹)) =
        (((Real.log (R ^ 2 + R ^ 2) / 2 : ℝ) : ℂ) - (Real.arctan (R / R) : ℂ) * I) -
        (((Real.log ((-δ) ^ 2 + R ^ 2) / 2 : ℝ) : ℂ) - (Real.arctan ((-δ) / R) : ℂ) * I) := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_inv_horiz R hR.ne' x)
      ((hcont_h R hR.ne').intervalIntegrable (-δ) R)
  have hright :
      I • (∫ y : ℝ in (-R)..R, (((R : ℂ) + (y : ℂ) * I)⁻¹)) =
        (((Real.log (R ^ 2 + R ^ 2) / 2 : ℝ) : ℂ) + (Real.arctan (R / R) : ℂ) * I) -
        (((Real.log (R ^ 2 + (-R) ^ 2) / 2 : ℝ) : ℂ) + (Real.arctan ((-R) / R) : ℂ) * I) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => hasDerivAt_inv_vert R hR.ne' y)
      ((hcont_v R hR.ne').intervalIntegrable (-R) R)
  have hleft :
      I • (∫ y : ℝ in (-R)..R, (((-δ : ℝ) + (y : ℂ) * I)⁻¹)) =
        (((Real.log ((-δ) ^ 2 + R ^ 2) / 2 : ℝ) : ℂ) + (Real.arctan (R / (-δ)) : ℂ) * I) -
        (((Real.log ((-δ) ^ 2 + (-R) ^ 2) / 2 : ℝ) : ℂ) + (Real.arctan ((-R) / (-δ)) : ℂ) * I) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => hasDerivAt_inv_vert (-δ) (neg_ne_zero.mpr hδ.ne') y)
      ((hcont_v (-δ) (neg_ne_zero.mpr hδ.ne')).intervalIntegrable (-R) R)
    simpa [Complex.ofReal_neg] using this
  rw [hbot, htop, hright, hleft]
  have h1 : R / R = 1 := div_self hR.ne'
  have h2 : R / (-R) = -1 := by rw [div_neg, h1]
  have h3 : (-R) / R = -1 := by rw [neg_div, h1]
  have h4 : (-δ) / (-R) = δ / R := neg_div_neg_eq δ R
  have h5 : (-δ) / R = -(δ / R) := neg_div R δ
  have h6 : R / (-δ) = -(R / δ) := div_neg R
  have h7 : (-R) / (-δ) = R / δ := neg_div_neg_eq R δ
  have hat : Real.arctan (R / δ) = Real.pi / 2 - Real.arctan (δ / R) := by
    have := Real.arctan_inv_of_pos (div_pos hδ hR)
    simpa [inv_div] using this
  simp only [neg_sq, h1, h2, h3, h4, h5, h6, h7, Real.arctan_neg, Real.arctan_one, hat]
  push_cast
  ring


private lemma integral_Ioi_exp_neg_complex {z : ℂ} (hz : 0 < z.re) (a : ℝ) :
    ∫ t in Ioi a, Complex.exp (-z * (t : ℂ)) = Complex.exp (-z * (a : ℂ)) / z := by
  have hzne : z ≠ 0 := by intro h; simp [h] at hz
  have hderiv : ∀ x ∈ Ici a,
      HasDerivAt (fun t : ℝ => -Complex.exp (-z * (t : ℂ)) / z)
        (Complex.exp (-z * (x : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -z * (t : ℂ)) (-z) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-z)
    have h2 := (h1.cexp.neg).div_const z
    convert h2 using 1
    field_simp [hzne]
  have hint : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ))) (Ioi a) := by
    refine Integrable.mono' (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) a)
      (by fun_prop) ?_
    filter_upwards with t
    rw [Complex.norm_exp]
    simp [neg_mul]
  have htend : Tendsto (fun t : ℝ => -Complex.exp (-z * (t : ℂ)) / z) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun t : ℝ => Real.exp (-(z.re * t)) / ‖z‖) atTop (𝓝 (0 / ‖z‖)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hz)).div_const ‖z‖
    rw [zero_div] at h1
    refine h1.congr fun t => ?_
    rw [norm_div, norm_neg, Complex.norm_exp]
    simp [neg_mul]
  have hres := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa [neg_div, neg_mul] using hres

private lemma integral_Ioi_exp_neg_real {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ∫ t in Ioi a, Real.exp (-σ * t) = Real.exp (-σ * a) / σ := by
  have hderiv : ∀ x ∈ Ici a, HasDerivAt (fun t : ℝ => -Real.exp (-σ * t) / σ)
      (Real.exp (-σ * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -σ * t) (-σ) x := by
      simpa using (hasDerivAt_id x).const_mul (-σ)
    have h2 := (h1.exp.neg).div_const σ
    convert h2 using 1
    field_simp [hσ.ne']
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-σ * t)) (Ioi a) :=
    integrableOn_exp_mul_Ioi (a := -σ) (neg_lt_zero.mpr hσ) a
  have htend : Tendsto (fun t : ℝ => -Real.exp (-σ * t) / σ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (-(σ * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hσ)
    have h2 : Tendsto (fun t : ℝ => -Real.exp (-σ * t) / σ) atTop (𝓝 (-0 / σ)) := by
      simpa [neg_mul] using (h1.neg).div_const σ
    simpa using h2
  have hres := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa [neg_div, neg_mul] using hres

private theorem newman_tauberian_rect
    (f : ℝ → ℝ) (Cf : ℝ) (hCf : 0 < Cf)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    (hf_bdd : ∀ t, 0 ≤ t → |f t| ≤ Cf)
    (G : ℂ → ℂ)
    (hG_open : ∃ U : Set ℂ, IsOpen U ∧ {z : ℂ | 0 ≤ z.re} ⊆ U ∧ DifferentiableOn ℂ G U)
    (hG_laplace : ∀ z : ℂ, 0 < z.re →
      G z = ∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-z * (t : ℂ))) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, (f t : ℂ)) atTop (𝓝 (G 0)) := by
  let g : ℝ → ℂ → ℂ := fun T z => ∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * (t : ℂ))
  have hg_diff : ∀ T : ℝ, 0 ≤ T → Differentiable ℂ (g T) := by
    intro T hT z₀
    have hball : Metric.ball z₀ 1 ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ zero_lt_one
    have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable
        (fun t : ℝ => (f t : ℂ) * Complex.exp (-z * (t : ℂ))) (volume.restrict (Ioc 0 T)) :=
      Filter.Eventually.of_forall fun z =>
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (hf_meas.mono_set Ioc_subset_Ioi_self)).mul (by fun_prop)
    have hF_int : Integrable (fun t : ℝ => (f t : ℂ) * Complex.exp (-z₀ * (t : ℂ)))
        (volume.restrict (Ioc 0 T)) := by
      refine Integrable.mono'
        (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := Cf * Real.exp (‖z₀‖ * T)))
        (hF_meas.self_of_nhds) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul, Complex.norm_real, Complex.norm_exp]
      have hre : (-z₀ * (t : ℂ)).re ≤ ‖z₀‖ * T := by
        calc (-z₀ * (t : ℂ)).re = -z₀.re * t := by simp
          _ ≤ |-z₀.re| * t := mul_le_mul_of_nonneg_right (le_abs_self _) ht.1.le
          _ = |z₀.re| * t := by rw [abs_neg]
          _ ≤ ‖z₀‖ * t := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z₀) ht.1.le
          _ ≤ ‖z₀‖ * T := mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _)
      exact mul_le_mul (hf_bdd t ht.1.le) (Real.exp_le_exp.mpr hre) (by positivity) (by positivity)
    let F' : ℂ → ℝ → ℂ := fun z t =>
      (f t : ℂ) * (Complex.exp (-z * (t : ℂ)) * -(t : ℂ))
    have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioc 0 T)) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (hf_meas.mono_set Ioc_subset_Ioi_self)).mul (by fun_prop)
    let B : ℝ := Cf * Real.exp ((‖z₀‖ + 1) * T) * T
    have h_bound : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ z ∈ Metric.ball z₀ 1, ‖F' z t‖ ≤ B := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
      have hzn : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have h1 : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
        calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
          _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ ≤ 1 + ‖z₀‖ := by linarith
          _ = ‖z₀‖ + 1 := by ring
      have hre : (-z * (t : ℂ)).re ≤ (‖z₀‖ + 1) * T := by
        calc (-z * (t : ℂ)).re = -z.re * t := by simp
          _ ≤ |z.re| * t := mul_le_mul_of_nonneg_right (neg_le_abs z.re) ht.1.le
          _ ≤ ‖z‖ * t := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) ht.1.le
          _ ≤ (‖z₀‖ + 1) * t := mul_le_mul_of_nonneg_right hzn ht.1.le
          _ ≤ (‖z₀‖ + 1) * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
      simp only [F', norm_mul, norm_neg, Complex.norm_real, Complex.norm_exp]
      rw [Real.norm_of_nonneg ht.1.le]
      have h1 : |f t| * Real.exp (-z * (t : ℂ)).re ≤ Cf * Real.exp ((‖z₀‖ + 1) * T) :=
        mul_le_mul (hf_bdd t ht.1.le) (Real.exp_le_exp.mpr hre) (by positivity) (by positivity)
      calc |f t| * (Real.exp (-z * (t : ℂ)).re * t)
          = (|f t| * Real.exp (-z * (t : ℂ)).re) * t := by ring
        _ ≤ (Cf * Real.exp ((‖z₀‖ + 1) * T)) * T :=
            mul_le_mul h1 ht.2 ht.1.le (by positivity)
    have h_deriv : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ z ∈ Metric.ball z₀ 1,
        HasDerivAt (fun w : ℂ => (f t : ℂ) * Complex.exp (-w * (t : ℂ))) (F' z t) z := by
      filter_upwards with t z _
      have h1 : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) z := by
        simpa using (hasDerivAt_id z).neg.mul_const (t : ℂ)
      exact (h1.cexp).const_mul (f t : ℂ)
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas hF_int hF'_meas
      h_bound (integrableOn_const (hs := measure_Ioc_lt_top.ne)) h_deriv
    have heq : (fun z => ∫ t in Ioc 0 T, (f t : ℂ) * Complex.exp (-z * (t : ℂ))) = g T := by
      ext z
      exact (intervalIntegral.integral_of_le hT).symm
    rw [heq] at hres
    exact hres.2.differentiableAt
  have hexp_int_Ioi : ∀ (a σ : ℝ), 0 < σ →
      ∫ t in Ioi a, Real.exp (-σ * t) = Real.exp (-σ * a) / σ := by
    intro a σ hσ
    have hderiv : ∀ x ∈ Ici a, HasDerivAt (fun t : ℝ => -Real.exp (-σ * t) / σ)
        (Real.exp (-σ * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => -σ * t) (-σ) x := by
        simpa using (hasDerivAt_id x).const_mul (-σ)
      have h2 := (h1.exp.neg).div_const σ
      convert h2 using 1
      field_simp [hσ.ne']
    have hint : IntegrableOn (fun t : ℝ => Real.exp (-σ * t)) (Ioi a) :=
      integrableOn_exp_mul_Ioi (a := -σ) (neg_lt_zero.mpr hσ) a
    have htend : Tendsto (fun t : ℝ => -Real.exp (-σ * t) / σ) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => Real.exp (-(σ * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hσ)
      have h2 : Tendsto (fun t : ℝ => -Real.exp (-σ * t) / σ) atTop (𝓝 (-0 / σ)) := by
        simpa [neg_mul] using (h1.neg).div_const σ
      simpa using h2
    have hres := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
    simpa [neg_div] using hres
  have htail_pos : ∀ {T : ℝ} {z : ℂ}, 0 ≤ T → 0 < z.re →
      ‖G z - g T z‖ ≤ Cf * Real.exp (-z.re * T) / z.re := by
    intro T z hT hz
    rw [hG_laplace z hz]
    have hIoi_int : IntegrableOn (fun t : ℝ => (f t : ℂ) * Complex.exp (-z * (t : ℂ))) (Ioi 0) := by
      refine Integrable.mono'
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul Cf)
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas).mul (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_real, Complex.norm_exp]
      simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right (hf_bdd t ht.le) (by positivity)
    have hsplit : (∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-z * (t : ℂ))) =
        g T z + ∫ t in Ioi T, (f t : ℂ) * Complex.exp (-z * (t : ℂ)) := by
      have hunion : Ioi (0 : ℝ) = Ioc 0 T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi hT).symm
      rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hIoi_int.mono_set Ioc_subset_Ioi_self) (hIoi_int.mono_set (Ioi_subset_Ioi hT))]
      congr 1
      exact (intervalIntegral.integral_of_le hT).symm
    rw [hsplit, add_sub_cancel_left]
    have hbound : ‖∫ t in Ioi T, (f t : ℂ) * Complex.exp (-z * (t : ℂ))‖ ≤
        ∫ t in Ioi T, Cf * Real.exp (-z.re * t) := by
      refine MeasureTheory.norm_integral_le_of_norm_le
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) T).const_mul Cf) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_real, Complex.norm_exp]
      simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right (hf_bdd t (hT.trans ht.le)) (by positivity)
    calc ‖∫ t in Ioi T, (f t : ℂ) * Complex.exp (-z * (t : ℂ))‖
        ≤ ∫ t in Ioi T, Cf * Real.exp (-z.re * t) := hbound
      _ = Cf * ∫ t in Ioi T, Real.exp (-z.re * t) := integral_const_mul _ _
      _ = Cf * (Real.exp (-z.re * T) / z.re) := by rw [hexp_int_Ioi T z.re hz]
      _ = Cf * Real.exp (-z.re * T) / z.re := by ring
  have htail_neg : ∀ {T : ℝ} {z : ℂ}, 0 ≤ T → z.re < 0 →
      ‖g T z‖ ≤ Cf * Real.exp (-z.re * T) / (-z.re) := by
    intro T z hT hz
    have hσ : 0 < -z.re := neg_pos.mpr hz
    have hbound : ‖∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * (t : ℂ))‖ ≤
        ∫ t in (0 : ℝ)..T, Cf * Real.exp (-z.re * t) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hT ?_
        ((continuous_const.mul (by fun_prop : Continuous fun t : ℝ => Real.exp (-z.re * t))).intervalIntegrable 0 T)
      filter_upwards with t ht
      rw [norm_mul, Complex.norm_real, Complex.norm_exp]
      simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right (hf_bdd t ht.1.le) (by positivity)
    have hint_exp : ∫ t in (0 : ℝ)..T, Real.exp (-z.re * t) =
        (Real.exp (-z.re * T) - 1) / (-z.re) := by
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
          HasDerivAt (fun u : ℝ => Real.exp (-z.re * u) / (-z.re)) (Real.exp (-z.re * t)) t := by
        intro t _
        have h1 : HasDerivAt (fun u : ℝ => -z.re * u) (-z.re) t := by
          simpa using (hasDerivAt_id t).const_mul (-z.re)
        have h2 := h1.exp.div_const (-z.re)
        convert h2 using 1
        have hzne : z.re ≠ 0 := hz.ne
        field_simp [hzne]
      have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun t : ℝ => Real.exp (-z.re * t)).intervalIntegrable 0 T)
      simpa [sub_div] using hres
    calc ‖g T z‖
        ≤ ∫ t in (0 : ℝ)..T, Cf * Real.exp (-z.re * t) := hbound
      _ = Cf * ∫ t in (0 : ℝ)..T, Real.exp (-z.re * t) := intervalIntegral.integral_const_mul _ _
      _ = Cf * ((Real.exp (-z.re * T) - 1) / (-z.re)) := by rw [hint_exp]
      _ ≤ Cf * (Real.exp (-z.re * T) / (-z.re)) := by gcongr; linarith
      _ = Cf * Real.exp (-z.re * T) / (-z.re) := by ring
  let K : ℝ → ℝ → ℂ → ℂ := fun T R z =>
    Complex.exp ((T : ℂ) * z) * (1 + z ^ 2 / (R : ℂ) ^ 2) / z
  have hK_horiz : ∀ {T R x s : ℝ}, 0 < R → |s| = R → x ≠ 0 →
      ‖K T R ((x : ℂ) + (s : ℂ) * I)‖ ≤ Real.exp (T * x) * (2 * |x| / R ^ 2) := by
    intro T R x s hR hs hx
    simp only [K, norm_div, norm_mul, Complex.norm_exp]
    have hre : ((T : ℂ) * ((x : ℂ) + (s : ℂ) * I)).re = T * x := by simp
    rw [hre]
    have hfactor :
        1 + ((x : ℂ) + (s : ℂ) * I) ^ 2 / (R : ℂ) ^ 2 =
          (x : ℂ) * ((x : ℂ) + 2 * (s : ℂ) * I) / (R : ℂ) ^ 2 := by
      have hs2 : (s : ℂ) ^ 2 = (R : ℂ) ^ 2 := by
        have : s ^ 2 = R ^ 2 := by nlinarith [sq_abs s]
        exact_mod_cast this
      have hRne : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
      have hsq_exp : ((x : ℂ) + (s : ℂ) * I) ^ 2 =
          (x : ℂ) ^ 2 - (s : ℂ) ^ 2 + 2 * (x : ℂ) * (s : ℂ) * I := by
        calc ((x : ℂ) + (s : ℂ) * I) ^ 2
            = (x : ℂ) ^ 2 + (s : ℂ) ^ 2 * I ^ 2 + 2 * (x : ℂ) * (s : ℂ) * I := by ring
          _ = (x : ℂ) ^ 2 - (s : ℂ) ^ 2 + 2 * (x : ℂ) * (s : ℂ) * I := by rw [Complex.I_sq]; ring
      rw [hsq_exp, hs2]
      field_simp [hRne]
      ring
    rw [hfactor, norm_div, norm_mul, Complex.norm_real, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
    have hnorm_ratio :
        ‖(x : ℂ) + 2 * (s : ℂ) * I‖ / ‖(x : ℂ) + (s : ℂ) * I‖ ≤ 2 := by
      have hden_pos : 0 < ‖(x : ℂ) + (s : ℂ) * I‖ := by
        rw [norm_pos_iff]
        intro h
        have := congrArg Complex.re h
        simp [hx] at this
      rw [div_le_iff₀ hden_pos]
      have hsq : ‖(x : ℂ) + 2 * (s : ℂ) * I‖ ^ 2 ≤ (2 * ‖(x : ℂ) + (s : ℂ) * I‖) ^ 2 := by
        rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [add_re, ofReal_re, mul_re, re_ofNat, im_ofNat, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_zero, add_zero, add_im, mul_im, zero_add]
        nlinarith
      nlinarith [norm_nonneg ((x : ℂ) + 2 * (s : ℂ) * I), norm_nonneg ((x : ℂ) + (s : ℂ) * I)]
    calc Real.exp (T * x) * (|x| * ‖(x : ℂ) + 2 * (s : ℂ) * I‖ / R ^ 2) / ‖(x : ℂ) + (s : ℂ) * I‖
        = Real.exp (T * x) * (|x| / R ^ 2) *
            (‖(x : ℂ) + 2 * (s : ℂ) * I‖ / ‖(x : ℂ) + (s : ℂ) * I‖) := by ring
      _ ≤ Real.exp (T * x) * (|x| / R ^ 2) * 2 := by gcongr
      _ = Real.exp (T * x) * (2 * |x| / R ^ 2) := by ring
  have hK_rect_bound : ∀ {T R x y : ℝ}, 0 < R → |x| ≤ R → |y| ≤ R → x ≠ 0 →
      ‖K T R ((x : ℂ) + (y : ℂ) * I)‖ ≤ Real.exp (T * x) * (3 / |x|) := by
    intro T R x y hR hxR hyR hx
    simp only [K, norm_div, norm_mul, Complex.norm_exp]
    have hre : ((T : ℂ) * ((x : ℂ) + (y : ℂ) * I)).re = T * x := by simp
    rw [hre]
    have hnorm_z : |x| ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
      simpa using Complex.abs_re_le_norm ((x : ℂ) + (y : ℂ) * I)
    have hnorm_sq : ‖(x : ℂ) + (y : ℂ) * I‖ ^ 2 ≤ 2 * R ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
        add_zero, add_im, mul_im, zero_add]
      nlinarith [sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y]
    have hnum : ‖1 + ((x : ℂ) + (y : ℂ) * I) ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 := by
      calc ‖1 + ((x : ℂ) + (y : ℂ) * I) ^ 2 / (R : ℂ) ^ 2‖
          ≤ ‖(1 : ℂ)‖ + ‖((x : ℂ) + (y : ℂ) * I) ^ 2 / (R : ℂ) ^ 2‖ := norm_add_le _ _
        _ = 1 + ‖(x : ℂ) + (y : ℂ) * I‖ ^ 2 / R ^ 2 := by
            rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg hR.le]
        _ ≤ 1 + (2 * R ^ 2) / R ^ 2 := by gcongr
        _ = 3 := by field_simp [hR.ne']; ring
    have hxpos : 0 < |x| := abs_pos.mpr hx
    calc Real.exp (T * x) * ‖1 + ((x : ℂ) + (y : ℂ) * I) ^ 2 / (R : ℂ) ^ 2‖ /
            ‖(x : ℂ) + (y : ℂ) * I‖
        ≤ Real.exp (T * x) * 3 / |x| := by gcongr
      _ = Real.exp (T * x) * (3 / |x|) := by ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨U, hU_open, hU_sub, hG_diffU⟩ := hG_open
  let R : ℝ := max 1 (20 * Cf / (Real.pi * ε))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_ge : 20 * Cf / (Real.pi * ε) ≤ R := le_max_right _ _
  have hseg_compact : IsCompact ((Set.Icc (0 : ℝ) 0) ×ℂ (Set.Icc (-R) R)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hseg_sub : (Set.Icc (0 : ℝ) 0) ×ℂ (Set.Icc (-R) R) ⊆ U := by
    intro z hz; exact hU_sub (show 0 ≤ z.re from hz.1.1)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hseg_compact.exists_thickening_subset_open hU_open hseg_sub
  let δ : ℝ := min (δ₀ / 2) (min (1 / 2) (R / 2))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_R : δ < R := by
    have : δ ≤ R / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hδ_lt_δ₀ : δ < δ₀ := by
    have : δ ≤ δ₀ / 2 := min_le_left _ _
    linarith
  have hQ1_sub : (Set.Icc (-δ) R) ×ℂ (Set.Icc (-R) R) ⊆ U := by
    intro z hz
    by_cases hre : 0 ≤ z.re
    · exact hU_sub hre
    · push Not at hre
      apply hδ₀_sub
      rw [Metric.mem_thickening_iff]
      refine ⟨(0 : ℂ) + (z.im : ℂ) * I, ⟨⟨by simp, by simp⟩, ?_⟩, ?_⟩
      · simpa using hz.2
      · rw [dist_eq_norm]
        have hdiff : z - ((0 : ℂ) + (z.im : ℂ) * I) = (z.re : ℂ) := by
          apply Complex.ext <;> simp
        rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hre]
        linarith [hz.1.1]
  have hQ1_compact : IsCompact ((Set.Icc (-δ) R) ×ℂ (Set.Icc (-R) R)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hG_cont_Q1 : ContinuousOn G ((Set.Icc (-δ) R) ×ℂ (Set.Icc (-R) R)) :=
    (hG_diffU.mono hQ1_sub).continuousOn
  obtain ⟨MR₀, hMR₀⟩ := hQ1_compact.exists_bound_of_continuousOn hG_cont_Q1
  let MR : ℝ := max 1 MR₀
  have hMR_pos : 0 < MR := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hG_bdd_Q1 : ∀ z ∈ (Set.Icc (-δ) R) ×ℂ (Set.Icc (-R) R), ‖G z‖ ≤ MR :=
    fun z hz => (hMR₀ z hz).trans (le_max_right _ _)
  have hmain_T : ∀ T : ℝ, 0 < T →
      2 * Real.pi * ‖G 0 - g T 0‖ ≤
        20 * Cf / R + MR * (6 * R / δ * Real.exp (-T * δ) + 4 * δ / (R ^ 2 * T)) := by
    intro T hT
    let Φ : ℂ → ℂ := fun z => (G z - g T z) * Complex.exp ((T : ℂ) * z) * (1 + z ^ 2 / (R : ℂ) ^ 2)
    have hΦ_diff : DifferentiableOn ℂ Φ U := by
      intro z hz
      exact (((hG_diffU z hz).sub ((hg_diff T hT.le z).differentiableWithinAt)).mul
        ((by fun_prop : Differentiable ℂ fun w : ℂ => Complex.exp ((T : ℂ) * w)) z).differentiableWithinAt).mul
        ((by fun_prop : Differentiable ℂ fun w : ℂ => 1 + w ^ 2 / (R : ℂ) ^ 2) z).differentiableWithinAt
    have h0_mem_U : (0 : ℂ) ∈ U := hU_sub (by simp)
    have hΦ_diff0 : DifferentiableAt ℂ Φ 0 := hΦ_diff.differentiableAt (hU_open.mem_nhds h0_mem_U)
    have hΦ0 : Φ 0 = G 0 - g T 0 := by simp [Φ]
    let z1 : ℂ := (-δ : ℝ) + (-R : ℝ) * I
    let w1 : ℂ := (R : ℝ) + (R : ℝ) * I
    have hz1_re : z1.re = -δ := by simp [z1]
    have hz1_im : z1.im = -R := by simp [z1]
    have hw1_re : w1.re = R := by simp [w1]
    have hw1_im : w1.im = R := by simp [w1]
    have huIcc_x1 : uIcc z1.re w1.re = Icc (-δ) R := by
      rw [hz1_re, hw1_re, uIcc_of_le (by linarith)]
    have huIcc_y1 : uIcc z1.im w1.im = Icc (-R) R := by
      rw [hz1_im, hw1_im, uIcc_of_le (by linarith)]
    have hQ1_nhds0 : (uIcc z1.re w1.re) ×ℂ (uIcc z1.im w1.im) ∈ 𝓝 (0 : ℂ) := by
      rw [huIcc_x1, huIcc_y1]
      have hopen : IsOpen (Ioo (-δ) R ×ℂ Ioo (-R) R) := isOpen_Ioo.reProdIm isOpen_Ioo
      have h0mem : (0 : ℂ) ∈ Ioo (-δ) R ×ℂ Ioo (-R) R :=
        ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
      exact Filter.mem_of_superset (hopen.mem_nhds h0mem)
        (fun z hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩)
    have hdslope_cont : ContinuousOn (dslope Φ 0) ((uIcc z1.re w1.re) ×ℂ (uIcc z1.im w1.im)) := by
      rw [continuousOn_dslope hQ1_nhds0]
      refine ⟨(hΦ_diff.mono ?_).continuousOn, hΦ_diff0⟩
      rw [huIcc_x1, huIcc_y1]; exact hQ1_sub
    have hdslope_diff : ∀ z ∈ (Ioo (min z1.re w1.re) (max z1.re w1.re) ×ℂ
        Ioo (min z1.im w1.im) (max z1.im w1.im)) \ {(0 : ℂ)},
        DifferentiableAt ℂ (dslope Φ 0) z := by
      intro z hz
      rw [differentiableAt_dslope_of_ne hz.2]
      refine hΦ_diff.differentiableAt (hU_open.mem_nhds (hQ1_sub ?_))
      have hx := hz.1.1; have hy := hz.1.2
      rw [hz1_re, hw1_re, min_eq_left (by linarith), max_eq_right (by linarith)] at hx
      rw [hz1_im, hw1_im, min_eq_left (by linarith), max_eq_right (by linarith)] at hy
      exact ⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hy⟩
    have hCG1 := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      (dslope Φ 0) z1 w1 {(0 : ℂ)} (Set.countable_singleton 0) hdslope_cont hdslope_diff
    simp only [hz1_re, hz1_im, hw1_re, hw1_im] at hCG1
    let F1 : ℂ → ℂ := fun z => (G z - g T z) * K T R z
    let F2 : ℂ → ℂ := fun z => -(g T z) * K T R z
    let FG : ℂ → ℂ := fun z => G z * K T R z
    have hdslope_eq : ∀ z : ℂ, z ≠ 0 →
        dslope Φ 0 z = F1 z - (G 0 - g T 0) * z⁻¹ := by
      intro z hz
      rw [dslope_of_ne _ hz, slope_def_field, sub_zero, hΦ0]
      simp only [Φ, F1, K]
      ring
    let z2 : ℂ := (-R : ℝ) + (-R : ℝ) * I
    let w2 : ℂ := (-δ : ℝ) + (R : ℝ) * I
    have hz2_re : z2.re = -R := by simp [z2]
    have hz2_im : z2.im = -R := by simp [z2]
    have hw2_re : w2.re = -δ := by simp [w2]
    have hw2_im : w2.im = R := by simp [w2]
    have hF2_diff : DifferentiableOn ℂ F2 ((uIcc z2.re w2.re) ×ℂ (uIcc z2.im w2.im)) := by
      intro z hz
      have hzne : z ≠ 0 := by
        intro h0
        have hre : z.re ≤ -δ := by
          have := hz.1
          rw [hz2_re, hw2_re, uIcc_of_le (by linarith)] at this
          exact this.2
        simp [h0] at hre
        linarith
      refine (((hg_diff T hT.le z).neg).mul ?_).differentiableWithinAt
      exact (((by fun_prop : Differentiable ℂ fun w : ℂ => Complex.exp ((T : ℂ) * w)) z).mul
        ((by fun_prop : Differentiable ℂ fun w : ℂ => 1 + w ^ 2 / (R : ℂ) ^ 2) z)).div
        (differentiableAt_id) hzne
    have hCG2 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F2 z2 w2 hF2_diff
    simp only [hz2_re, hz2_im, hw2_re, hw2_im] at hCG2
    have hne_h : ∀ (s : ℝ), s ≠ 0 → ∀ (x : ℝ), ((x : ℂ) + (s : ℂ) * I) ≠ 0 := by
      intro s hs x h; have := congrArg Complex.im h; simp [hs] at this
    have hne_v : ∀ (a : ℝ), a ≠ 0 → ∀ (y : ℝ), ((a : ℂ) + (y : ℂ) * I) ≠ 0 := by
      intro a ha y h; have := congrArg Complex.re h; simp [ha] at this
    have hint_K_h : ∀ (a b s : ℝ), s ≠ 0 →
        ContinuousOn (fun x : ℝ => K T R ((x : ℂ) + (s : ℂ) * I)) (uIcc a b) := by
      intro a b s hs
      exact (Continuous.continuousOn (by fun_prop)).div
        (Continuous.continuousOn (by fun_prop)) (fun x _ => hne_h s hs x)
    have hint_K_v : ∀ (a c d : ℝ), a ≠ 0 →
        ContinuousOn (fun y : ℝ => K T R ((a : ℂ) + (y : ℂ) * I)) (uIcc c d) := by
      intro a c d ha
      exact (Continuous.continuousOn (by fun_prop)).div
        (Continuous.continuousOn (by fun_prop)) (fun y _ => hne_v a ha y)
    have hint_G_h : ∀ (a b s : ℝ), -δ ≤ a → a ≤ b → b ≤ R → |s| = R →
        ContinuousOn (fun x : ℝ => G ((x : ℂ) + (s : ℂ) * I)) (uIcc a b) := by
      intro a b s ha hab hb hs
      refine hG_cont_Q1.comp (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (s : ℂ) * I).continuousOn ?_
      intro x hx
      rw [uIcc_of_le hab] at hx
      exact ⟨⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩, by simpa using abs_le.mp hs.le⟩
    have hint_G_v : ∀ (a : ℝ), a ∈ Icc (-δ) R →
        ContinuousOn (fun y : ℝ => G ((a : ℂ) + (y : ℂ) * I)) (uIcc (-R) R) := by
      intro a ha
      refine hG_cont_Q1.comp (by fun_prop : Continuous fun y : ℝ => (a : ℂ) + (y : ℂ) * I).continuousOn ?_
      intro y hy
      rw [uIcc_of_le (by linarith)] at hy
      exact ⟨by simpa using ha, by simpa using hy⟩
    have hint_g_h : ∀ (a b s : ℝ),
        ContinuousOn (fun x : ℝ => g T ((x : ℂ) + (s : ℂ) * I)) (uIcc a b) := by
      intro a b s
      exact ((hg_diff T hT.le).continuous.comp (by fun_prop)).continuousOn
    have hint_g_v : ∀ (a : ℝ),
        ContinuousOn (fun y : ℝ => g T ((a : ℂ) + (y : ℂ) * I)) (uIcc (-R) R) := by
      intro a
      exact ((hg_diff T hT.le).continuous.comp (by fun_prop)).continuousOn
    have hsplit_h : ∀ (s : ℝ), |s| = R →
        (∫ x in (-δ)..R, dslope Φ 0 ((x : ℂ) + (s : ℂ) * I)) =
        (∫ x in (-δ)..R, F1 ((x : ℂ) + (s : ℂ) * I)) -
        (G 0 - g T 0) * (∫ x in (-δ)..R, (((x : ℂ) + (s : ℂ) * I)⁻¹)) := by
      intro s hs
      have hsne : s ≠ 0 := by intro h; rw [h, abs_zero] at hs; linarith
      have hcongr : (∫ x in (-δ)..R, dslope Φ 0 ((x : ℂ) + (s : ℂ) * I)) =
          ∫ x in (-δ)..R, (F1 ((x : ℂ) + (s : ℂ) * I) -
            (G 0 - g T 0) * ((x : ℂ) + (s : ℂ) * I)⁻¹) :=
        intervalIntegral.integral_congr fun x _ => hdslope_eq _ (hne_h s hsne x)
      rw [hcongr, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
      · exact (((hint_G_h (-δ) R s le_rfl (by linarith) le_rfl hs).sub (hint_g_h (-δ) R s)).mul
          (hint_K_h (-δ) R s hsne)).intervalIntegrable
      · exact (continuousOn_const.mul ((Continuous.continuousOn (by fun_prop)).inv₀
          (fun x _ => hne_h s hsne x))).intervalIntegrable
    have hsplit_v : ∀ (a : ℝ), a ∈ Icc (-δ) R → a ≠ 0 →
        (∫ y in (-R)..R, dslope Φ 0 ((a : ℂ) + (y : ℂ) * I)) =
        (∫ y in (-R)..R, F1 ((a : ℂ) + (y : ℂ) * I)) -
        (G 0 - g T 0) * (∫ y in (-R)..R, (((a : ℂ) + (y : ℂ) * I)⁻¹)) := by
      intro a ha hane
      have hcongr : (∫ y in (-R)..R, dslope Φ 0 ((a : ℂ) + (y : ℂ) * I)) =
          ∫ y in (-R)..R, (F1 ((a : ℂ) + (y : ℂ) * I) -
            (G 0 - g T 0) * ((a : ℂ) + (y : ℂ) * I)⁻¹) :=
        intervalIntegral.integral_congr fun y _ => hdslope_eq _ (hne_v a hane y)
      rw [hcongr, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
      · exact (((hint_G_v a ha).sub (hint_g_v a)).mul (hint_K_v a (-R) R hane)).intervalIntegrable
      · exact (continuousOn_const.mul ((Continuous.continuousOn (by fun_prop)).inv₀
          (fun y _ => hne_v a hane y))).intervalIntegrable
    have hbot1 := hsplit_h (-R) (by rw [abs_neg, abs_of_pos hR_pos])
    have htop1 := hsplit_h R (abs_of_pos hR_pos)
    have hright1 := hsplit_v R ⟨by linarith, le_rfl⟩ hR_pos.ne'
    have hleft1 := hsplit_v (-δ) ⟨le_rfl, by linarith⟩ (neg_ne_zero.mpr hδ_pos.ne')
    simp only [Complex.ofReal_neg] at hbot1 hleft1
    have hQ1_eq :
        (G 0 - g T 0) * (2 * Real.pi * I) =
          (∫ x in (-δ)..R, F1 ((x : ℂ) + (-R : ℝ) * I)) -
          (∫ x in (-δ)..R, F1 ((x : ℂ) + (R : ℝ) * I)) +
          I • (∫ y in (-R)..R, F1 ((R : ℂ) + (y : ℂ) * I)) -
          I • (∫ y in (-R)..R, F1 ((-δ : ℝ) + (y : ℂ) * I)) := by
      have hres_inv := rect_boundary_integral_inv hδ_pos hR_pos
      simp only [Complex.ofReal_neg] at hres_inv hCG1 ⊢
      rw [← hres_inv]
      rw [hbot1, htop1, hright1, hleft1] at hCG1
      simp only [smul_eq_mul] at hCG1 ⊢
      linear_combination -hCG1
    have hhoriz_decomp : ∀ (s : ℝ), |s| = R →
        (∫ x in (-δ)..R, F1 ((x : ℂ) + (s : ℂ) * I)) +
        (∫ x in (-R)..(-δ), F2 ((x : ℂ) + (s : ℂ) * I)) =
        (∫ x in (0 : ℝ)..R, F1 ((x : ℂ) + (s : ℂ) * I)) +
        (∫ x in (-R)..(0 : ℝ), F2 ((x : ℂ) + (s : ℂ) * I)) +
        (∫ x in (-δ)..(0 : ℝ), FG ((x : ℂ) + (s : ℂ) * I)) := by
      intro s hs
      have hsne : s ≠ 0 := by intro h; rw [h, abs_zero] at hs; linarith
      have hi_F1_l : IntervalIntegrable (fun x : ℝ => F1 ((x : ℂ) + (s : ℂ) * I)) volume (-δ) 0 :=
        (((hint_G_h (-δ) 0 s le_rfl (by linarith) hR_pos.le hs).sub (hint_g_h (-δ) 0 s)).mul
          (hint_K_h (-δ) 0 s hsne)).intervalIntegrable
      have hi_F1_r : IntervalIntegrable (fun x : ℝ => F1 ((x : ℂ) + (s : ℂ) * I)) volume 0 R :=
        (((hint_G_h 0 R s (by linarith) hR_pos.le le_rfl hs).sub (hint_g_h 0 R s)).mul
          (hint_K_h 0 R s hsne)).intervalIntegrable
      have hi_FG_l : IntervalIntegrable (fun x : ℝ => FG ((x : ℂ) + (s : ℂ) * I)) volume (-δ) 0 :=
        ((hint_G_h (-δ) 0 s le_rfl (by linarith) hR_pos.le hs).mul
          (hint_K_h (-δ) 0 s hsne)).intervalIntegrable
      have hi_F2_l : IntervalIntegrable (fun x : ℝ => F2 ((x : ℂ) + (s : ℂ) * I)) volume (-δ) 0 :=
        (((hint_g_h (-δ) 0 s).neg).mul (hint_K_h (-δ) 0 s hsne)).intervalIntegrable
      have hi_F2_ll : IntervalIntegrable (fun x : ℝ => F2 ((x : ℂ) + (s : ℂ) * I)) volume (-R) (-δ) :=
        (((hint_g_h (-R) (-δ) s).neg).mul (hint_K_h (-R) (-δ) s hsne)).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hi_F1_l hi_F1_r]
      have hF1_split : (∫ x in (-δ)..(0 : ℝ), F1 ((x : ℂ) + (s : ℂ) * I)) =
          (∫ x in (-δ)..(0 : ℝ), FG ((x : ℂ) + (s : ℂ) * I)) +
          (∫ x in (-δ)..(0 : ℝ), F2 ((x : ℂ) + (s : ℂ) * I)) := by
        rw [← intervalIntegral.integral_add hi_FG_l hi_F2_l]
        refine intervalIntegral.integral_congr fun x _ => ?_
        simp only [F1, FG, F2]; ring
      rw [hF1_split]
      have hF2_merge := intervalIntegral.integral_add_adjacent_intervals hi_F2_ll hi_F2_l
      linear_combination hF2_merge
    have hvert_cancel :
        (∫ y in (-R)..R, F2 ((-δ : ℝ) + (y : ℂ) * I)) -
        (∫ y in (-R)..R, F1 ((-δ : ℝ) + (y : ℂ) * I)) =
        -(∫ y in (-R)..R, FG ((-δ : ℝ) + (y : ℂ) * I)) := by
      have hi_F2 : IntervalIntegrable (fun y : ℝ => F2 ((-δ : ℝ) + (y : ℂ) * I)) volume (-R) R :=
        (((hint_g_v (-δ)).neg).mul (hint_K_v (-δ) (-R) R (neg_ne_zero.mpr hδ_pos.ne'))).intervalIntegrable
      have hi_F1 : IntervalIntegrable (fun y : ℝ => F1 ((-δ : ℝ) + (y : ℂ) * I)) volume (-R) R :=
        (((hint_G_v (-δ) ⟨le_rfl, by linarith⟩).sub (hint_g_v (-δ))).mul
          (hint_K_v (-δ) (-R) R (neg_ne_zero.mpr hδ_pos.ne'))).intervalIntegrable
      rw [← intervalIntegral.integral_sub hi_F2 hi_F1, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [F1, F2, FG]; ring
    have hbot_d := hhoriz_decomp (-R) (by rw [abs_neg, abs_of_pos hR_pos])
    have htop_d := hhoriz_decomp R (abs_of_pos hR_pos)
    simp only [Complex.ofReal_neg] at hbot_d htop_d hvert_cancel hQ1_eq hCG2
    have hmaster :
        (G 0 - g T 0) * (2 * Real.pi * I) =
          (∫ x in (0 : ℝ)..R, F1 ((x : ℂ) + (-(R : ℂ)) * I)) -
          (∫ x in (0 : ℝ)..R, F1 ((x : ℂ) + (R : ℂ) * I)) +
          (∫ x in (-R)..(0 : ℝ), F2 ((x : ℂ) + (-(R : ℂ)) * I)) -
          (∫ x in (-R)..(0 : ℝ), F2 ((x : ℂ) + (R : ℂ) * I)) +
          (∫ x in (-δ)..(0 : ℝ), FG ((x : ℂ) + (-(R : ℂ)) * I)) -
          (∫ x in (-δ)..(0 : ℝ), FG ((x : ℂ) + (R : ℂ) * I)) +
          I • (∫ y in (-R)..R, F1 ((R : ℂ) + (y : ℂ) * I)) -
          I • (∫ y in (-R)..R, F2 ((-(R : ℂ)) + (y : ℂ) * I)) -
          I • (∫ y in (-R)..R, FG ((-(δ : ℂ)) + (y : ℂ) * I)) := by
      simp only [smul_eq_mul] at hQ1_eq hCG2 ⊢
      linear_combination hQ1_eq - hCG2 + hbot_d - htop_d + I * hvert_cancel
    have hb_F1_h : ∀ (s : ℝ), |s| = R →
        ‖∫ x in (0 : ℝ)..R, F1 ((x : ℂ) + (s : ℂ) * I)‖ ≤ 2 * Cf / R := by
      intro s hs
      have h1 : ‖∫ x in (0 : ℝ)..R, F1 ((x : ℂ) + (s : ℂ) * I)‖ ≤ (2 * Cf / R ^ 2) * |R - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
        rw [Set.uIoc_of_le hR_pos.le] at hx
        have hxpos : 0 < x := hx.1
        simp only [F1, norm_mul]
        have ht := htail_pos (T := T) (z := (x : ℂ) + (s : ℂ) * I) hT.le (by simpa using hxpos)
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
          add_zero] at ht
        have hK := hK_horiz (T := T) (R := R) (x := x) (s := s) hR_pos hs hxpos.ne'
        rw [abs_of_pos hxpos] at hK
        calc ‖G ((x : ℂ) + (s : ℂ) * I) - g T ((x : ℂ) + (s : ℂ) * I)‖ *
                ‖K T R ((x : ℂ) + (s : ℂ) * I)‖
            ≤ (Cf * Real.exp (-x * T) / x) * (Real.exp (T * x) * (2 * x / R ^ 2)) :=
              mul_le_mul ht hK (norm_nonneg _) (by positivity)
          _ = (Cf * (Real.exp (-x * T) * Real.exp (T * x))) * (2 / R ^ 2) * (x / x) := by ring
          _ = 2 * Cf / R ^ 2 := by
              rw [← Real.exp_add, show -x * T + T * x = 0 by ring, Real.exp_zero, mul_one,
                div_self hxpos.ne', mul_one]; ring
      rw [sub_zero, abs_of_pos hR_pos] at h1
      calc ‖∫ x in (0 : ℝ)..R, F1 ((x : ℂ) + (s : ℂ) * I)‖
          ≤ (2 * Cf / R ^ 2) * R := h1
        _ = 2 * Cf / R := by field_simp [hR_pos.ne']
    have hb_F2_h : ∀ (s : ℝ), |s| = R →
        ‖∫ x in (-R)..(0 : ℝ), F2 ((x : ℂ) + (s : ℂ) * I)‖ ≤ 2 * Cf / R := by
      intro s hs
      have h1 : ‖∫ x in (-R)..(0 : ℝ), F2 ((x : ℂ) + (s : ℂ) * I)‖ ≤
          (2 * Cf / R ^ 2) * |0 - (-R)| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
        have hae : ∀ᵐ x : ℝ ∂volume, x ≠ (0 : ℝ) := by
          rw [ae_iff]; simp
        filter_upwards [hae] with x hxne hx
        rw [Set.uIoc_of_le (by linarith)] at hx
        have hxneg : x < 0 := lt_of_le_of_ne hx.2 hxne
        simp only [F2, norm_mul, norm_neg]
        have ht := htail_neg (T := T) (z := (x : ℂ) + (s : ℂ) * I) hT.le (by simpa using hxneg)
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
          add_zero] at ht
        have hK := hK_horiz (T := T) (R := R) (x := x) (s := s) hR_pos hs hxne
        rw [abs_of_neg hxneg] at hK
        have hnx : 0 < -x := neg_pos.mpr hxneg
        calc ‖g T ((x : ℂ) + (s : ℂ) * I)‖ * ‖K T R ((x : ℂ) + (s : ℂ) * I)‖
            ≤ (Cf * Real.exp (-x * T) / (-x)) * (Real.exp (T * x) * (2 * (-x) / R ^ 2)) :=
              mul_le_mul ht hK (norm_nonneg _) (by positivity)
          _ = (Cf * (Real.exp (-x * T) * Real.exp (T * x))) * (2 / R ^ 2) * ((-x) / (-x)) := by ring
          _ = 2 * Cf / R ^ 2 := by
              rw [← Real.exp_add, show -x * T + T * x = 0 by ring, Real.exp_zero, mul_one,
                div_self hnx.ne', mul_one]; ring
      rw [sub_neg_eq_add, zero_add, abs_of_pos hR_pos] at h1
      calc ‖∫ x in (-R)..(0 : ℝ), F2 ((x : ℂ) + (s : ℂ) * I)‖
          ≤ (2 * Cf / R ^ 2) * R := h1
        _ = 2 * Cf / R := by field_simp [hR_pos.ne']
    have hb_FG_h : ∀ (s : ℝ), |s| = R →
        ‖∫ x in (-δ)..(0 : ℝ), FG ((x : ℂ) + (s : ℂ) * I)‖ ≤ MR * (2 * δ / (R ^ 2 * T)) := by
      intro s hs
      have h1 : ‖∫ x in (-δ)..(0 : ℝ), FG ((x : ℂ) + (s : ℂ) * I)‖ ≤
          ∫ x in (-δ)..(0 : ℝ), (MR * (2 * δ / R ^ 2)) * Real.exp (T * x) := by
        refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
          ((continuous_const.mul (by fun_prop : Continuous fun x : ℝ => Real.exp (T * x))).intervalIntegrable (-δ) 0)
        have hae : ∀ᵐ x : ℝ ∂volume, x ≠ (0 : ℝ) := by rw [ae_iff]; simp
        filter_upwards [hae] with x hxne hx
        have hmem : ((x : ℂ) + (s : ℂ) * I) ∈ Icc (-δ) R ×ℂ Icc (-R) R :=
          ⟨⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩, by simpa using abs_le.mp hs.le⟩
        have hK := hK_horiz (T := T) (R := R) (x := x) (s := s) hR_pos hs hxne
        have habs : |x| ≤ δ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        simp only [FG, norm_mul]
        calc ‖G ((x : ℂ) + (s : ℂ) * I)‖ * ‖K T R ((x : ℂ) + (s : ℂ) * I)‖
            ≤ MR * (Real.exp (T * x) * (2 * |x| / R ^ 2)) :=
              mul_le_mul (hG_bdd_Q1 _ hmem) hK (norm_nonneg _) hMR_pos.le
          _ ≤ MR * (Real.exp (T * x) * (2 * δ / R ^ 2)) := by gcongr
          _ = (MR * (2 * δ / R ^ 2)) * Real.exp (T * x) := by ring
      have hint_exp : ∫ x in (-δ)..(0 : ℝ), Real.exp (T * x) = (1 - Real.exp (-T * δ)) / T := by
        have hderiv : ∀ x ∈ uIcc (-δ) (0 : ℝ),
            HasDerivAt (fun u : ℝ => Real.exp (T * u) / T) (Real.exp (T * x)) x := by
          intro x _
          have h1 : HasDerivAt (fun u : ℝ => T * u) T x := by simpa using (hasDerivAt_id x).const_mul T
          have h2 := h1.exp.div_const T
          convert h2 using 1; field_simp [hT.ne']
        have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((by fun_prop : Continuous fun x : ℝ => Real.exp (T * x)).intervalIntegrable (-δ) 0)
        simpa [mul_neg, sub_div] using hres
      calc ‖∫ x in (-δ)..(0 : ℝ), FG ((x : ℂ) + (s : ℂ) * I)‖
          ≤ ∫ x in (-δ)..(0 : ℝ), (MR * (2 * δ / R ^ 2)) * Real.exp (T * x) := h1
        _ = (MR * (2 * δ / R ^ 2)) * ∫ x in (-δ)..(0 : ℝ), Real.exp (T * x) :=
            intervalIntegral.integral_const_mul _ _
        _ = (MR * (2 * δ / R ^ 2)) * ((1 - Real.exp (-T * δ)) / T) := by rw [hint_exp]
        _ ≤ (MR * (2 * δ / R ^ 2)) * (1 / T) := by
            gcongr; linarith [Real.exp_pos (-T * δ)]
        _ = MR * (2 * δ / (R ^ 2 * T)) := by ring
    have hb_F1_r : ‖I • ∫ y in (-R)..R, F1 ((R : ℂ) + (y : ℂ) * I)‖ ≤ 6 * Cf / R := by
      rw [norm_smul, norm_I, one_mul]
      have h1 : ‖∫ y in (-R)..R, F1 ((R : ℂ) + (y : ℂ) * I)‖ ≤ (3 * Cf / R ^ 2) * |R - (-R)| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
        rw [Set.uIoc_of_le (by linarith)] at hy
        simp only [F1, norm_mul]
        have ht := htail_pos (T := T) (z := (R : ℂ) + (y : ℂ) * I) hT.le (by simpa using hR_pos)
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
          add_zero] at ht
        have hK := hK_rect_bound (T := T) (R := R) (x := R) (y := y) hR_pos
          (by rw [abs_of_pos hR_pos]) (abs_le.mpr ⟨hy.1.le, hy.2⟩) hR_pos.ne'
        rw [abs_of_pos hR_pos] at hK
        calc ‖G ((R : ℂ) + (y : ℂ) * I) - g T ((R : ℂ) + (y : ℂ) * I)‖ *
                ‖K T R ((R : ℂ) + (y : ℂ) * I)‖
            ≤ (Cf * Real.exp (-R * T) / R) * (Real.exp (T * R) * (3 / R)) :=
              mul_le_mul ht hK (norm_nonneg _) (by positivity)
          _ = (Cf * (Real.exp (-R * T) * Real.exp (T * R))) * (3 / R ^ 2) := by ring
          _ = 3 * Cf / R ^ 2 := by
              rw [← Real.exp_add, show -R * T + T * R = 0 by ring, Real.exp_zero, mul_one]; ring
      rw [sub_neg_eq_add, show R + R = 2 * R by ring, abs_of_pos (by positivity)] at h1
      calc ‖∫ y in (-R)..R, F1 ((R : ℂ) + (y : ℂ) * I)‖
          ≤ (3 * Cf / R ^ 2) * (2 * R) := h1
        _ = 6 * Cf / R := by field_simp [hR_pos.ne']; ring
    have hb_F2_l : ‖I • ∫ y in (-R)..R, F2 ((-(R : ℂ)) + (y : ℂ) * I)‖ ≤ 6 * Cf / R := by
      rw [norm_smul, norm_I, one_mul]
      have h1 : ‖∫ y in (-R)..R, F2 ((-(R : ℂ)) + (y : ℂ) * I)‖ ≤ (3 * Cf / R ^ 2) * |R - (-R)| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
        rw [Set.uIoc_of_le (by linarith)] at hy
        simp only [F2, norm_mul, norm_neg]
        have ht := htail_neg (T := T) (z := ((-R : ℝ) : ℂ) + (y : ℂ) * I) hT.le (by simpa using hR_pos)
        simp only [Complex.ofReal_neg, add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero,
          ofReal_im, I_im, mul_one, sub_zero, add_zero, neg_neg] at ht
        have hK := hK_rect_bound (T := T) (R := R) (x := -R) (y := y) hR_pos
          (by rw [abs_neg, abs_of_pos hR_pos]) (abs_le.mpr ⟨hy.1.le, hy.2⟩) (neg_ne_zero.mpr hR_pos.ne')
        simp only [Complex.ofReal_neg, abs_neg, abs_of_pos hR_pos, mul_neg] at hK
        calc ‖g T (-(R : ℂ) + (y : ℂ) * I)‖ * ‖K T R (-(R : ℂ) + (y : ℂ) * I)‖
            ≤ (Cf * Real.exp (R * T) / R) * (Real.exp (-(T * R)) * (3 / R)) :=
              mul_le_mul ht hK (norm_nonneg _) (by positivity)
          _ = (Cf * (Real.exp (R * T) * Real.exp (-(T * R)))) * (3 / R ^ 2) := by ring
          _ = 3 * Cf / R ^ 2 := by
              rw [← Real.exp_add, show R * T + -(T * R) = 0 by ring, Real.exp_zero, mul_one]; ring
      rw [sub_neg_eq_add, show R + R = 2 * R by ring, abs_of_pos (by positivity)] at h1
      calc ‖∫ y in (-R)..R, F2 ((-(R : ℂ)) + (y : ℂ) * I)‖
          ≤ (3 * Cf / R ^ 2) * (2 * R) := h1
        _ = 6 * Cf / R := by field_simp [hR_pos.ne']; ring
    have hb_FG_mid : ‖I • ∫ y in (-R)..R, FG ((-(δ : ℂ)) + (y : ℂ) * I)‖ ≤
        MR * (6 * R / δ * Real.exp (-T * δ)) := by
      rw [norm_smul, norm_I, one_mul]
      have h1 : ‖∫ y in (-R)..R, FG ((-(δ : ℂ)) + (y : ℂ) * I)‖ ≤
          (MR * (Real.exp (-T * δ) * (3 / δ))) * |R - (-R)| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
        rw [Set.uIoc_of_le (by linarith)] at hy
        have hmem : (-(δ : ℂ) + (y : ℂ) * I) ∈ Icc (-δ) R ×ℂ Icc (-R) R :=
          ⟨⟨by simp, by simp; linarith⟩, ⟨by simp; linarith [hy.1], by simp; linarith [hy.2]⟩⟩
        have hK := hK_rect_bound (T := T) (R := R) (x := -δ) (y := y) hR_pos
          (by rw [abs_neg, abs_of_pos hδ_pos]; exact hδ_lt_R.le)
          (abs_le.mpr ⟨hy.1.le, hy.2⟩) (neg_ne_zero.mpr hδ_pos.ne')
        simp only [Complex.ofReal_neg, abs_neg, abs_of_pos hδ_pos, mul_neg] at hK
        simp only [FG, norm_mul]
        calc ‖G (-(δ : ℂ) + (y : ℂ) * I)‖ * ‖K T R (-(δ : ℂ) + (y : ℂ) * I)‖
            ≤ MR * (Real.exp (-(T * δ)) * (3 / δ)) :=
              mul_le_mul (hG_bdd_Q1 _ hmem) hK (norm_nonneg _) hMR_pos.le
          _ = MR * (Real.exp (-T * δ) * (3 / δ)) := by ring_nf
      rw [sub_neg_eq_add, show R + R = 2 * R by ring, abs_of_pos (by positivity)] at h1
      calc ‖∫ y in (-R)..R, FG ((-(δ : ℂ)) + (y : ℂ) * I)‖
          ≤ (MR * (Real.exp (-T * δ) * (3 / δ))) * (2 * R) := h1
        _ = MR * (6 * R / δ * Real.exp (-T * δ)) := by ring
    have hnorm_lhs : ‖(G 0 - g T 0) * (2 * Real.pi * I)‖ = 2 * Real.pi * ‖G 0 - g T 0‖ := by
      rw [norm_mul, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      ring
    have hb1 := hb_F1_h (-R) (by rw [abs_neg, abs_of_pos hR_pos]); simp only [Complex.ofReal_neg] at hb1
    have hb2 := hb_F1_h R (abs_of_pos hR_pos)
    have hb3 := hb_F2_h (-R) (by rw [abs_neg, abs_of_pos hR_pos]); simp only [Complex.ofReal_neg] at hb3
    have hb4 := hb_F2_h R (abs_of_pos hR_pos)
    have hb5 := hb_FG_h (-R) (by rw [abs_neg, abs_of_pos hR_pos]); simp only [Complex.ofReal_neg] at hb5
    have hb6 := hb_FG_h R (abs_of_pos hR_pos)
    have htri : ‖(G 0 - g T 0) * (2 * Real.pi * I)‖ ≤
        2 * Cf / R + 2 * Cf / R + 2 * Cf / R + 2 * Cf / R +
        MR * (2 * δ / (R ^ 2 * T)) + MR * (2 * δ / (R ^ 2 * T)) +
        6 * Cf / R + 6 * Cf / R + MR * (6 * R / δ * Real.exp (-T * δ)) := by
      rw [hmaster]
      refine (norm_sub_le _ _).trans ?_
      refine add_le_add ?_ hb_FG_mid
      refine (norm_sub_le _ _).trans ?_
      refine add_le_add ?_ hb_F2_l
      refine (norm_add_le _ _).trans ?_
      refine add_le_add ?_ hb_F1_r
      refine (norm_sub_le _ _).trans ?_
      refine add_le_add ?_ hb6
      refine (norm_add_le _ _).trans ?_
      refine add_le_add ?_ hb5
      refine (norm_sub_le _ _).trans ?_
      refine add_le_add ?_ hb4
      refine (norm_add_le _ _).trans ?_
      refine add_le_add ?_ hb3
      exact (norm_sub_le _ _).trans (add_le_add hb1 hb2)
    rw [hnorm_lhs] at htri
    calc 2 * Real.pi * ‖G 0 - g T 0‖
        ≤ 2 * Cf / R + 2 * Cf / R + 2 * Cf / R + 2 * Cf / R +
            MR * (2 * δ / (R ^ 2 * T)) + MR * (2 * δ / (R ^ 2 * T)) +
            6 * Cf / R + 6 * Cf / R + MR * (6 * R / δ * Real.exp (-T * δ)) := htri
      _ = 20 * Cf / R + MR * (6 * R / δ * Real.exp (-T * δ) + 4 * δ / (R ^ 2 * T)) := by ring
  have htend_err : Tendsto (fun T : ℝ =>
      MR * (6 * R / δ * Real.exp (-T * δ) + 4 * δ / (R ^ 2 * T))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => 6 * R / δ * Real.exp (-T * δ)) atTop (𝓝 0) := by
      have ha : Tendsto (fun T : ℝ => Real.exp (-(δ * T))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ_pos)
      simpa [mul_comm, neg_mul] using ha.const_mul (6 * R / δ)
    have h2 : Tendsto (fun T : ℝ => 4 * δ / (R ^ 2 * T)) atTop (𝓝 0) := by
      have ha : Tendsto (fun T : ℝ => (4 * δ / R ^ 2) * T⁻¹) atTop (𝓝 ((4 * δ / R ^ 2) * 0)) :=
        tendsto_inv_atTop_zero.const_mul (4 * δ / R ^ 2)
      rw [mul_zero] at ha
      refine ha.congr fun T => ?_
      ring
    simpa using (h1.add h2).const_mul MR
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp htend_err) (Real.pi * ε) (by positivity)
  refine ⟨max 1 T₀, fun T hT => ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_left 1 T₀).trans hT)
  have hT_ge : T₀ ≤ T := (le_max_right 1 T₀).trans hT
  have herr_lt : MR * (6 * R / δ * Real.exp (-T * δ) + 4 * δ / (R ^ 2 * T)) < Real.pi * ε := by
    have hdist := hT₀ T hT_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact hdist
  have hfirst_le : 20 * Cf / R ≤ Real.pi * ε := by
    rw [div_le_iff₀ hR_pos]
    have h2 := (div_le_iff₀ (show 0 < Real.pi * ε by positivity)).mp hR_ge
    linarith
  have hbound := hmain_T T hT_pos
  have hg0 : g T 0 = ∫ t in (0 : ℝ)..T, (f t : ℂ) := by simp [g]
  rw [dist_eq_norm, norm_sub_rev, ← hg0]
  have hpi2 : 0 < 2 * Real.pi := by positivity
  nlinarith


private noncomputable def psiAP {M : ℕ} (b : ZMod M) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, residueClass b n

private lemma psiAP_mono {M : ℕ} (b : ZMod M) : Monotone (psiAP b) := by
  intro x y hxy
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxy))
    (fun n _ _ => residueClass_nonneg b n)

private lemma psiAP_nonneg {M : ℕ} (b : ZMod M) (x : ℝ) : 0 ≤ psiAP b x :=
  Finset.sum_nonneg fun n _ => residueClass_nonneg b n

private lemma psiAP_le_psi {M : ℕ} (b : ZMod M) (x : ℝ) : psiAP b x ≤ Chebyshev.psi x :=
  Finset.sum_le_sum fun n _ => residueClass_le b n

private lemma LFunctionResidueClassAux_open_holo {M : ℕ} [NeZero M] (b : ZMod M) :
    ∃ U : Set ℂ, IsOpen U ∧ {z : ℂ | 0 ≤ z.re} ⊆ U ∧
      DifferentiableOn ℂ (fun z : ℂ =>
        (LFunctionResidueClassAux b (z + 1) - (M.totient : ℂ)⁻¹) / (z + 1)) U := by
  classical
  let U0 : Set ℂ := {z : ℂ | z + 1 ≠ 0}
  let U1 : Set ℂ := {z : ℂ | LFunctionTrivChar₁ M (z + 1) ≠ 0}
  let Uχ : DirichletCharacter ℂ M → Set ℂ :=
    fun χ => if χ = 1 then Set.univ else {z : ℂ | LFunction χ (z + 1) ≠ 0}
  let U : Set ℂ := U0 ∩ U1 ∩ ⋂ χ : DirichletCharacter ℂ M, Uχ χ
  have hU0 : IsOpen U0 := isOpen_ne.preimage (by fun_prop)
  have hU1 : IsOpen U1 := isOpen_ne.preimage ((differentiable_LFunctionTrivChar₁ M).continuous.comp (by fun_prop))
  have hUχ : ∀ χ : DirichletCharacter ℂ M, IsOpen (Uχ χ) := by
    intro χ
    by_cases hχ : χ = 1
    · simp only [Uχ, hχ, ↓reduceIte]; exact isOpen_univ
    · simp only [Uχ, hχ, ↓reduceIte]
      exact isOpen_ne.preimage ((differentiable_LFunction hχ).continuous.comp
        (continuous_id.add continuous_const))
  have hU_open : IsOpen U := (hU0.inter hU1).inter (isOpen_iInter_of_finite hUχ)
  have hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U := by
    intro z hz
    have hz_re : 0 ≤ z.re := hz
    have hre1 : 1 ≤ (z + 1).re := by simp only [add_re, one_re]; linarith
    refine ⟨⟨?_, ?_⟩, Set.mem_iInter.mpr fun χ => ?_⟩
    · show z + 1 ≠ 0
      intro h; have h2 := congrArg Complex.re h; simp only [add_re, one_re, zero_re] at h2; linarith
    · show LFunctionTrivChar₁ M (z + 1) ≠ 0
      rcases eq_or_ne (z + 1) 1 with h1 | h1
      · rw [h1]; exact LFunctionTrivChar₁_apply_one_ne_zero M
      · change Function.update (fun s => (s - 1) * LFunctionTrivChar M s) 1 _ (z + 1) ≠ 0
        rw [Function.update_of_ne h1]
        exact mul_ne_zero (sub_ne_zero.mpr h1) (LFunction_ne_zero_of_one_le_re 1 (.inr h1) hre1)
    · by_cases hχ : χ = 1
      · simp only [Uχ, hχ, ↓reduceIte]; trivial
      · simp only [Uχ, hχ, ↓reduceIte]
        exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hre1
  refine ⟨U, hU_open, hU_sub, fun z hz => ?_⟩
  have hz0 : z + 1 ≠ 0 := hz.1.1
  have hz1 : LFunctionTrivChar₁ M (z + 1) ≠ 0 := hz.1.2
  have hzχ : ∀ χ : DirichletCharacter ℂ M, χ ≠ 1 → LFunction χ (z + 1) ≠ 0 := by
    intro χ hχ
    have := Set.mem_iInter.mp hz.2 χ
    simpa [Uχ, hχ] using this
  have hadd1 : DifferentiableAt ℂ (fun w : ℂ => w + 1) z :=
    differentiableAt_id.add (differentiableAt_const 1)
  have hdiff_aux : DifferentiableAt ℂ (fun w : ℂ => LFunctionResidueClassAux b (w + 1)) z := by
    unfold LFunctionResidueClassAux
    refine DifferentiableAt.const_mul ?_ _
    refine DifferentiableAt.sub ?_ ?_
    · have hT := differentiable_LFunctionTrivChar₁ M
      have hnum : DifferentiableAt ℂ (fun w : ℂ => -deriv (LFunctionTrivChar₁ M) (w + 1)) z :=
        (DifferentiableAt.comp (f := fun w : ℂ => w + 1) (g := deriv (LFunctionTrivChar₁ M)) z
          (hT.deriv (z + 1)) hadd1).neg
      have hden : DifferentiableAt ℂ (fun w : ℂ => LFunctionTrivChar₁ M (w + 1)) z :=
        DifferentiableAt.comp (f := fun w : ℂ => w + 1) (g := LFunctionTrivChar₁ M) z
          (hT (z + 1)) hadd1
      exact hnum.div hden hz1
    · refine DifferentiableAt.fun_sum fun χ hχ => ?_
      have hχne : χ ≠ 1 := by simpa using hχ
      have hL := differentiable_LFunction hχne
      have hnum : DifferentiableAt ℂ (fun w : ℂ => χ b⁻¹ * deriv (LFunction χ) (w + 1)) z :=
        (DifferentiableAt.comp (f := fun w : ℂ => w + 1) (g := deriv (LFunction χ)) z
          (hL.deriv (z + 1)) hadd1).const_mul (χ b⁻¹)
      have hden : DifferentiableAt ℂ (fun w : ℂ => LFunction χ (w + 1)) z :=
        DifferentiableAt.comp (f := fun w : ℂ => w + 1) (g := LFunction χ) z
          (hL (z + 1)) hadd1
      exact hnum.div hden (hzχ χ hχne)
  exact ((hdiff_aux.sub (differentiableAt_const _)).div hadd1 hz0).differentiableWithinAt

private lemma laplace_psiAP_eq {M : ℕ} [NeZero M] {b : ZMod M} (hb : IsUnit b)
    {z : ℂ} (hz : 0 < z.re) :
    (LFunctionResidueClassAux b (z + 1) - (M.totient : ℂ)⁻¹) / (z + 1) =
      ∫ t in Ioi (0 : ℝ),
        ((Real.exp (-t) * psiAP b (Real.exp t) - (M.totient : ℝ)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-z * (t : ℂ)) := by
  let s : ℂ := z + 1
  have hs : 1 < s.re := by simp [s]; linarith
  have hs_pos : 0 < s.re := by linarith
  have hs_ne : s ≠ 0 := by intro h; simp [h] at hs_pos
  have hz_ne : z ≠ 0 := by intro h; simp [h] at hz
  let F : ℕ → ℝ → ℂ := fun n t =>
    (Ici (Real.log (n : ℝ))).indicator
      (fun u : ℝ => (residueClass b n : ℂ) * Complex.exp (-s * (u : ℂ))) t
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioi (0 : ℝ))) := by
    intro n
    have hbase : IntegrableOn (fun u : ℝ => (residueClass b n : ℂ) * Complex.exp (-s * (u : ℂ)))
        (Ioi (0 : ℝ)) := by
      refine Integrable.mono'
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs_pos) 0).const_mul (residueClass b n))
        (by fun_prop) ?_
      filter_upwards with u
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (residueClass_nonneg b n),
        Complex.norm_exp]
      simp [neg_mul]
    exact hbase.indicator measurableSet_Ici
  have hF_eval : ∀ n : ℕ,
      ∫ t in Ioi (0 : ℝ), F n t = LSeries.term (fun k => (residueClass b k : ℂ)) s n / s := by
    intro n
    rcases le_or_gt n 1 with hn1 | hn2
    · have hres0 : residueClass b n = 0 := by
        interval_cases n
        · exact residueClass_apply_zero b
        · simp [residueClass]
      have hF0 : ∀ t, F n t = 0 := fun t => by simp [F, hres0]
      simp only [hF0, integral_zero]
      by_cases hn0 : n = 0
      · simp [hn0]
      · simp [LSeries.term_of_ne_zero hn0, hres0]
    · have hn0 : n ≠ 0 := by omega
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
      have hsub : Ici (Real.log (n : ℝ)) ⊆ Ioi (0 : ℝ) := fun t ht => lt_of_lt_of_le hlog_pos ht
      have h1 : ∫ t in Ioi (0 : ℝ), F n t =
          ∫ t in Ici (Real.log (n : ℝ)), (residueClass b n : ℂ) * Complex.exp (-s * (t : ℂ)) := by
        rw [MeasureTheory.integral_indicator measurableSet_Ici,
          Measure.restrict_restrict measurableSet_Ici, Set.inter_eq_left.mpr hsub]
      rw [h1, MeasureTheory.integral_Ici_eq_integral_Ioi, integral_const_mul,
        integral_Ioi_exp_neg_complex hs_pos (Real.log (n : ℝ)), LSeries.term_of_ne_zero hn0]
      have hcpow : Complex.exp (-s * (Real.log (n : ℝ) : ℂ)) = ((n : ℂ) ^ s)⁻¹ := by
        rw [← Complex.cpow_neg, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn0),
          ← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
        ring_nf
      rw [hcpow]
      ring
  have hF_norm_eval : ∀ n : ℕ,
      ∫ t in Ioi (0 : ℝ), ‖F n t‖ =
        ‖LSeries.term (fun k => (residueClass b k : ℂ)) s n‖ / s.re := by
    intro n
    rcases le_or_gt n 1 with hn1 | hn2
    · have hres0 : residueClass b n = 0 := by
        interval_cases n
        · exact residueClass_apply_zero b
        · simp [residueClass]
      have hF0 : ∀ t, ‖F n t‖ = 0 := fun t => by simp [F, hres0]
      simp only [hF0, integral_zero]
      by_cases hn0 : n = 0
      · simp [hn0]
      · simp [LSeries.term_of_ne_zero hn0, hres0]
    · have hn0 : n ≠ 0 := by omega
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
      have hsub : Ici (Real.log (n : ℝ)) ⊆ Ioi (0 : ℝ) := fun t ht => lt_of_lt_of_le hlog_pos ht
      have hnormF : (fun t => ‖F n t‖) =
          (Ici (Real.log (n : ℝ))).indicator (fun u => residueClass b n * Real.exp (-s.re * u)) := by
        ext t
        by_cases ht : t ∈ Ici (Real.log (n : ℝ))
        · simp [F, ht, Real.norm_of_nonneg (residueClass_nonneg b n), Complex.norm_exp, neg_mul]
        · simp [F, ht]
      rw [hnormF, MeasureTheory.integral_indicator measurableSet_Ici,
        Measure.restrict_restrict measurableSet_Ici, Set.inter_eq_left.mpr hsub,
        MeasureTheory.integral_Ici_eq_integral_Ioi, integral_const_mul,
        integral_Ioi_exp_neg_real hs_pos (Real.log (n : ℝ)), LSeries.term_of_ne_zero hn0,
        norm_div, Complex.norm_real, Real.norm_of_nonneg (residueClass_nonneg b n),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
      have hrpow : Real.exp (-s.re * Real.log (n : ℝ)) = ((n : ℝ) ^ s.re)⁻¹ := by
        rw [← Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_def_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))]
        ring_nf
      rw [hrpow]
      ring
  have hF_sum_norm : Summable fun n : ℕ => ∫ t in Ioi (0 : ℝ), ‖F n t‖ := by
    simp_rw [hF_norm_eval]
    have hLsum : LSeriesSummable (fun k => (residueClass b k : ℂ)) s :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re
        ((abscissaOfAbsConv_residueClass_le_one b).trans_lt (by exact_mod_cast hs))
    exact hLsum.norm.div_const s.re
  have htsum_eq := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum_norm
  have hpt : ∀ t : ℝ, 0 < t →
      (∑' n : ℕ, F n t) = (psiAP b (Real.exp t) : ℂ) * Complex.exp (-s * (t : ℂ)) := by
    intro t ht
    rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊Real.exp t⌋₊)]
    · simp only [psiAP, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn_pos : 0 < n := (Finset.mem_Ioc.mp hn).1
      have hn_le : (n : ℝ) ≤ Real.exp t :=
        (Nat.le_floor_iff (Real.exp_nonneg t)).mp (Finset.mem_Ioc.mp hn).2
      have hlog_le : Real.log (n : ℝ) ≤ t := by
        rw [← Real.log_exp t]
        exact Real.log_le_log (Nat.cast_pos.mpr hn_pos) hn_le
      simp [F, hlog_le]
    · intro n hn
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [F, residueClass_apply_zero]
      · have hn_gt : ⌊Real.exp t⌋₊ < n := by
          simp only [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hn
          rcases hn with h0 | hgt
          · omega
          · exact hgt
        have hgt_exp : Real.exp t < (n : ℝ) := (Nat.lt_of_floor_lt hn_gt)
        have hnot : ¬ (Real.log (n : ℝ) ≤ t) := by
          intro hle
          have := Real.exp_le_exp.mpr hle
          rw [Real.exp_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))] at this
          linarith
        simp [F, hnot]
  have hint_psi :
      ∫ t in Ioi (0 : ℝ), (psiAP b (Real.exp t) : ℂ) * Complex.exp (-s * (t : ℂ)) =
        LSeries (fun k => (residueClass b k : ℂ)) s / s := by
    have hcongr : ∫ t in Ioi (0 : ℝ), (∑' n : ℕ, F n t) =
        ∫ t in Ioi (0 : ℝ), (psiAP b (Real.exp t) : ℂ) * Complex.exp (-s * (t : ℂ)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => hpt t ht
    rw [← hcongr, ← htsum_eq]
    simp_rw [hF_eval, tsum_div_const]
    rfl
  have hint_const :
      ∫ t in Ioi (0 : ℝ), ((M.totient : ℝ)⁻¹ : ℂ) * Complex.exp (-z * (t : ℂ)) =
        (M.totient : ℂ)⁻¹ / z := by
    rw [integral_const_mul, integral_Ioi_exp_neg_complex hz 0]
    simp [div_eq_mul_inv]
  have hint_psi_int : IntegrableOn
      (fun t : ℝ => (psiAP b (Real.exp t) : ℂ) * Complex.exp (-s * (t : ℂ))) (Ioi (0 : ℝ)) := by
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ => (psiAP b (Real.exp t) : ℂ) * Complex.exp (-s * (t : ℂ)))
        (volume.restrict (Ioi (0 : ℝ))) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((psiAP_mono b).measurable.comp Real.continuous_exp.measurable).aestronglyMeasurable).mul
        (by fun_prop)
    refine Integrable.mono'
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul (Real.log 4 + 4)) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (psiAP_nonneg b _), Complex.norm_exp]
    have hle : psiAP b (Real.exp t) ≤ (Real.log 4 + 4) * Real.exp t :=
      (psiAP_le_psi b _).trans (Chebyshev.psi_le_const_mul_self (Real.exp_nonneg t))
    have hre : (-s * (t : ℂ)).re = -z.re * t - t := by simp [s]; ring
    rw [hre, sub_eq_add_neg, Real.exp_add]
    calc psiAP b (Real.exp t) * (Real.exp (-z.re * t) * Real.exp (-t))
        ≤ ((Real.log 4 + 4) * Real.exp t) * (Real.exp (-z.re * t) * Real.exp (-t)) := by gcongr
      _ = (Real.log 4 + 4) * Real.exp (-z.re * t) * (Real.exp t * Real.exp (-t)) := by ring
      _ = (Real.log 4 + 4) * Real.exp (-z.re * t) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hint_const_int : IntegrableOn
      (fun t : ℝ => ((M.totient : ℝ)⁻¹ : ℂ) * Complex.exp (-z * (t : ℂ))) (Ioi (0 : ℝ)) := by
    refine Integrable.mono'
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul (M.totient : ℝ)⁻¹)
      (by fun_prop) ?_
    filter_upwards with t
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_natCast, Complex.norm_exp]
    simp [neg_mul]
  have hsub_int :
      ∫ t in Ioi (0 : ℝ),
        ((Real.exp (-t) * psiAP b (Real.exp t) - (M.totient : ℝ)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-z * (t : ℂ)) =
        LSeries (fun k => (residueClass b k : ℂ)) s / s - (M.totient : ℂ)⁻¹ / z := by
    rw [← hint_psi, ← hint_const, ← integral_sub hint_psi_int hint_const_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have hexp_comb : ((Real.exp (-t) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)) =
        Complex.exp (-s * (t : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      simp only [s, Complex.ofReal_neg]
      ring
    calc ((Real.exp (-t) * psiAP b (Real.exp t) - (M.totient : ℝ)⁻¹ : ℝ) : ℂ) *
            Complex.exp (-z * (t : ℂ))
        = (psiAP b (Real.exp t) : ℂ) * (((Real.exp (-t) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ))) -
            ((M.totient : ℝ)⁻¹ : ℂ) * Complex.exp (-z * (t : ℂ)) := by push_cast; ring
      _ = (psiAP b (Real.exp t) : ℂ) * Complex.exp (-s * (t : ℂ)) -
            ((M.totient : ℝ)⁻¹ : ℂ) * Complex.exp (-z * (t : ℂ)) := by rw [hexp_comb]
  rw [hsub_int]
  have heq := eqOn_LFunctionResidueClassAux hb (show s ∈ {w : ℂ | 1 < w.re} from hs)
  simp only [s] at heq hs_ne ⊢
  rw [heq]
  have hsub1 : z + 1 - 1 = z := by ring
  rw [hsub1]
  field_simp [hs_ne, hz_ne]
  ring

private lemma psiAP_eventually_le {M : ℕ} [NeZero M] {b : ZMod M} (hb : IsUnit b) :
    ∀ ε > 0, ∀ᶠ (x : ℝ) in atTop, psiAP b x ≤ ((M.totient : ℝ)⁻¹ + ε) * x := by
  let c : ℝ := (M.totient : ℝ)⁻¹
  let f : ℝ → ℝ := fun t => Real.exp (-t) * psiAP b (Real.exp t) - c
  let G : ℂ → ℂ := fun z => (LFunctionResidueClassAux b (z + 1) - (M.totient : ℂ)⁻¹) / (z + 1)
  have hCf_pos : 0 < Real.log 4 + 5 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))) := by
    have hm : Measurable f :=
      ((Real.continuous_exp.comp continuous_neg).measurable.mul
        ((psiAP_mono b).measurable.comp Real.continuous_exp.measurable)).sub measurable_const
    exact hm.aestronglyMeasurable
  have hf_bdd : ∀ t : ℝ, 0 ≤ t → |f t| ≤ Real.log 4 + 5 := by
    intro t _
    have h0 : 0 ≤ Real.exp (-t) * psiAP b (Real.exp t) :=
      mul_nonneg (Real.exp_nonneg _) (psiAP_nonneg b _)
    have h1 : Real.exp (-t) * psiAP b (Real.exp t) ≤ Real.log 4 + 4 := by
      have hle := (psiAP_le_psi b (Real.exp t)).trans (Chebyshev.psi_le_const_mul_self (Real.exp_nonneg t))
      calc Real.exp (-t) * psiAP b (Real.exp t)
          ≤ Real.exp (-t) * ((Real.log 4 + 4) * Real.exp t) := by gcongr
        _ = (Real.log 4 + 4) * (Real.exp (-t) * Real.exp t) := by ring
        _ = Real.log 4 + 4 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hc_le : c ≤ 1 := by
      have htot : (1 : ℝ) ≤ (M.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
      exact inv_le_one_of_one_le₀ htot
    have hc_nonneg : 0 ≤ c := by positivity
    rw [abs_le]
    constructor <;> linarith
  have htend_C := newman_tauberian_rect f (Real.log 4 + 5) hCf_pos hf_meas hf_bdd G
    (LFunctionResidueClassAux_open_holo b) (fun z hz => laplace_psiAP_eq hb hz)
  have htend_R : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 (G 0).re) := by
    have h1 := (Complex.continuous_re.tendsto (G 0)).comp htend_C
    refine h1.congr fun T => ?_
    simp [intervalIntegral.integral_ofReal]
  intro ε hε
  have hc_nonneg : 0 ≤ c := by positivity
  let η : ℝ := ε / (2 * (c + ε))
  have hη_pos : 0 < η := by positivity
  have htend_diff : Tendsto (fun T : ℝ => ∫ t in T..(T + η), f t) atTop (𝓝 0) := by
    have hshift : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..(T + η), f t) atTop (𝓝 (G 0).re) :=
      htend_R.comp (tendsto_id.atTop_add tendsto_const_nhds)
    have hsub : Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..(T + η), f t) - ∫ t in (0 : ℝ)..T, f t)
        atTop (𝓝 ((G 0).re - (G 0).re)) := hshift.sub htend_R
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have hint1 : IntervalIntegrable f volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := Real.log 4 + 5))
        (hf_meas.mono_set Ioc_subset_Ioi_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simpa using hf_bdd t ht.1.le
    have hint2 : IntervalIntegrable f volume T (T + η) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := Real.log 4 + 5))
        (hf_meas.mono_set (fun t ht => lt_of_le_of_lt hT ht.1)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simpa using hf_bdd t (hT.trans ht.1.le)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, add_sub_cancel_left]
  have hsmall : ∀ᶠ T : ℝ in atTop, ∫ t in T..(T + η), f t < η * (ε / 2) :=
    (tendsto_order.mp htend_diff).2 (η * (ε / 2)) (by positivity)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hsmall.and (eventually_ge_atTop (0 : ℝ)))
  refine eventually_atTop.mpr ⟨Real.exp T₀, fun x hx => ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos T₀) hx
  set T : ℝ := Real.log x
  have hT_ge : T₀ ≤ T := by
    rw [← Real.log_exp T₀]
    exact Real.log_le_log (Real.exp_pos T₀) hx
  have ⟨hT_lt, hT_nn⟩ := hT₀ T hT_ge
  by_contra hnot
  push Not at hnot
  have hge_on : ∀ t ∈ Ioc T (T + η), ε / 2 ≤ f t := by
    intro t ht
    have hmono : psiAP b x ≤ psiAP b (Real.exp t) :=
      psiAP_mono b (by rw [← Real.exp_log hx_pos]; exact Real.exp_le_exp.mpr ht.1.le)
    have hexp_ge : 1 - η ≤ Real.exp (-(t - T)) := by
      have h1 := Real.add_one_le_exp (-(t - T))
      linarith [ht.2]
    have hmul : Real.exp (-t) * x = Real.exp (-(t - T)) := by
      rw [← Real.exp_log hx_pos, ← Real.exp_add]
      congr 1; ring
    have hstep1 : (c + ε) * Real.exp (-(t - T)) ≤ Real.exp (-t) * psiAP b (Real.exp t) := by
      calc (c + ε) * Real.exp (-(t - T))
          = Real.exp (-t) * ((c + ε) * x) := by rw [← hmul]; ring
        _ ≤ Real.exp (-t) * psiAP b x := by gcongr
        _ ≤ Real.exp (-t) * psiAP b (Real.exp t) := by gcongr
    have hstep2 : c + ε / 2 ≤ (c + ε) * (1 - η) := by
      have hprod : (c + ε) * η = ε / 2 := by
        simp only [η]; field_simp [show c + ε ≠ 0 by positivity]
      nlinarith
    have hstep3 : (c + ε) * (1 - η) ≤ (c + ε) * Real.exp (-(t - T)) := by gcongr
    simp only [f]
    linarith
  have hint_f : IntervalIntegrable f volume T (T + η) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := Real.log 4 + 5))
      (hf_meas.mono_set (fun t ht => lt_of_le_of_lt hT_nn ht.1)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa using hf_bdd t (hT_nn.trans ht.1.le)
  have hlow : η * (ε / 2) ≤ ∫ t in T..(T + η), f t := by
    calc η * (ε / 2)
        = ∫ _ in T..(T + η), (ε / 2 : ℝ) := by simp [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ t in T..(T + η), f t :=
          intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint_f
            (fun t ht => by
              by_cases hteq : t = T
              · subst hteq
                have hmul : Real.exp (-T) * x = 1 := by
                  rw [← Real.exp_log hx_pos, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
                simp only [f]
                have : (c + ε) * 1 ≤ Real.exp (-T) * psiAP b x := by
                  rw [← hmul]; calc (c + ε) * (Real.exp (-T) * x) = Real.exp (-T) * ((c + ε) * x) := by ring
                    _ ≤ Real.exp (-T) * psiAP b x := by gcongr
                rw [Real.exp_log hx_pos]
                linarith
              · exact hge_on t ⟨lt_of_le_of_ne ht.1 (Ne.symm hteq), ht.2⟩)
  linarith


open scoped Classical in
public theorem primeCounting_ap_limsup_le {M : ℕ} [NeZero M] {b : ZMod M} (hb : IsUnit b) :
    ∀ ε > 0, ∀ᶠ (N : ℕ) in Filter.atTop,
      (((Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ZMod M) = b)).card : ℝ)
        ≤ ((M.totient : ℝ)⁻¹ + ε) * ((N : ℝ) / Real.log N) := by
  intro ε hε
  let c : ℝ := (M.totient : ℝ)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))))
  let δ : ℝ := min (1 / 4) (ε / (8 * (c + 1)))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1mδ_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt_one
  let ε₁ : ℝ := ε / 4
  have hε₁_pos : 0 < ε₁ := by positivity
  have hconst_le : (c + ε₁) / (1 - δ) + ε / 4 ≤ c + ε := by
    have hδ_le1 : δ ≤ 1 / 4 := min_le_left _ _
    have hδ_le2 : δ ≤ ε / (8 * (c + 1)) := min_le_right _ _
    have hδc : δ * (c + 1) ≤ ε / 8 := by
      have h1 := (le_div_iff₀ (show 0 < 8 * (c + 1) by positivity)).mp hδ_le2
      linarith
    have hsub : (c + ε₁) / (1 - δ) ≤ c + ε - ε / 4 := by
      rw [div_le_iff₀ h1mδ_pos]
      have hδε : δ * ε ≤ ε / 4 := by nlinarith
      have hδc2 : δ * c ≤ ε / 8 := by nlinarith
      simp only [ε₁]
      linarith
    linarith
  have hpsi : ∀ᶠ (N : ℕ) in atTop, psiAP b (N : ℝ) ≤ (c + ε₁) * (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (psiAP_eventually_le hb ε₁ hε₁_pos)
  have hlog_littleO : Tendsto (fun x : ℝ => Real.log x / x ^ δ) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hδ_pos).tendsto_div_nhds_zero
  have hlog_small : ∀ᶠ (N : ℕ) in atTop, Real.log (N : ℝ) / (N : ℝ) ^ δ ≤ ε / 4 := by
    have h1 : ∀ᶠ (N : ℕ) in atTop, Real.log (N : ℝ) / (N : ℝ) ^ δ < ε / 4 :=
      tendsto_natCast_atTop_atTop.eventually ((tendsto_order.mp hlog_littleO).2 (ε / 4) (by positivity))
    filter_upwards [h1] with N hN using hN.le
  filter_upwards [hpsi, hlog_small, eventually_ge_atTop 3] with N hN_psi hN_log hN3
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  let S := (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ZMod M) = b)
  let y : ℝ := (N : ℝ) ^ (1 - δ)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hN_pos (1 - δ)
  let S_lo : Finset ℕ := S.filter (fun p : ℕ => (p : ℝ) ≤ y)
  let S_hi : Finset ℕ := S.filter (fun p : ℕ => y < (p : ℝ))
  have hcard_split : (S.card : ℝ) = (S_lo.card : ℝ) + (S_hi.card : ℝ) := by
    have hdisj : Disjoint S_lo S_hi := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [S_lo, S_hi, Finset.mem_filter] at hp1 hp2
      linarith
    have hunion : S_lo ∪ S_hi = S := by
      ext p
      simp only [Finset.mem_union, S_lo, S_hi, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases le_or_gt (p : ℝ) y with hle | hgt
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, hgt⟩
    have h1 : S.card = S_lo.card + S_hi.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    exact_mod_cast h1
  have hlo_le : (S_lo.card : ℝ) ≤ y := by
    have hsub : S_lo ⊆ Finset.Icc 1 ⌊y⌋₊ := by
      intro p hp
      simp only [S_lo, S, Finset.mem_filter, Finset.mem_range] at hp
      rw [Finset.mem_Icc]
      exact ⟨hp.1.2.1.one_lt.le, Nat.le_floor hp.2⟩
    have hcard : S_lo.card ≤ ⌊y⌋₊ := by
      simpa using Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hy_pos.le)
  have hhi_le : (S_hi.card : ℝ) * ((1 - δ) * Real.log (N : ℝ)) ≤ psiAP b (N : ℝ) := by
    have hsub : S_hi ⊆ Finset.Ioc 0 ⌊(N : ℝ)⌋₊ := by
      intro p hp
      simp only [S_hi, S, Finset.mem_filter, Finset.mem_range] at hp
      rw [Finset.mem_Ioc, Nat.floor_natCast]
      exact ⟨hp.1.2.1.pos, Nat.lt_succ_iff.mp hp.1.1⟩
    calc (S_hi.card : ℝ) * ((1 - δ) * Real.log (N : ℝ))
        = ∑ _p ∈ S_hi, ((1 - δ) * Real.log (N : ℝ)) := by simp
      _ ≤ ∑ p ∈ S_hi, residueClass b p := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [S_hi, S, Finset.mem_filter] at hp
          have hlog_y : (1 - δ) * Real.log (N : ℝ) = Real.log y := by
            simp only [y, Real.log_rpow hN_pos]
          rw [hlog_y]
          have hp_eq : residueClass b p = Real.log (p : ℝ) := by
            simp [residueClass, hp.1.2.2, ArithmeticFunction.vonMangoldt_apply_prime hp.1.2.1]
          rw [hp_eq]
          exact Real.log_le_log hy_pos hp.2.le
      _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊(N : ℝ)⌋₊, residueClass b n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => residueClass_nonneg b n
  have hhi_div : (S_hi.card : ℝ) ≤ (c + ε₁) / (1 - δ) * ((N : ℝ) / Real.log (N : ℝ)) := by
    have h1 : (S_hi.card : ℝ) ≤ psiAP b (N : ℝ) / ((1 - δ) * Real.log (N : ℝ)) :=
      (le_div_iff₀ (mul_pos h1mδ_pos hlogN_pos)).mpr hhi_le
    calc (S_hi.card : ℝ)
        ≤ psiAP b (N : ℝ) / ((1 - δ) * Real.log (N : ℝ)) := h1
      _ ≤ ((c + ε₁) * (N : ℝ)) / ((1 - δ) * Real.log (N : ℝ)) := by gcongr
      _ = (c + ε₁) / (1 - δ) * ((N : ℝ) / Real.log (N : ℝ)) := by
          field_simp [h1mδ_pos.ne', hlogN_pos.ne']
  have hlo_div : (S_lo.card : ℝ) ≤ (ε / 4) * ((N : ℝ) / Real.log (N : ℝ)) := by
    have hy_eq : y = (N : ℝ) / (N : ℝ) ^ δ := by
      simp only [y, Real.rpow_sub hN_pos, Real.rpow_one]
    calc (S_lo.card : ℝ) ≤ y := hlo_le
      _ = (Real.log (N : ℝ) / (N : ℝ) ^ δ) * ((N : ℝ) / Real.log (N : ℝ)) := by
          rw [hy_eq]; field_simp [hlogN_pos.ne']
      _ ≤ (ε / 4) * ((N : ℝ) / Real.log (N : ℝ)) := by gcongr
  rw [hcard_split]
  calc (S_lo.card : ℝ) + (S_hi.card : ℝ)
      ≤ (ε / 4) * ((N : ℝ) / Real.log (N : ℝ)) +
          (c + ε₁) / (1 - δ) * ((N : ℝ) / Real.log (N : ℝ)) := add_le_add hlo_div hhi_div
    _ = ((c + ε₁) / (1 - δ) + ε / 4) * ((N : ℝ) / Real.log (N : ℝ)) := by ring
    _ ≤ (c + ε) * ((N : ℝ) / Real.log (N : ℝ)) := by gcongr

end RomanoffUpperBound
