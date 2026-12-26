module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Differentiation of an integral over one parameterized turn. An exact time
derivative with equal endpoint values contributes zero to its variation. -/

public section
namespace PlanarDynamics
open Set Filter MeasureTheory
open scoped Topology

theorem hasDerivAt_parametric_intervalIntegral {u : Set ℝ} {r a b : ℝ}
    {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ} (hu : u ∈ 𝓝 r)
    (hf : ContDiffOn ℝ 1 f (u ×ˢ uIcc a b)) (hg : ContinuousOn g (uIcc a b))
    (hd : ∀ t ∈ uIcc a b, HasDerivAt (fun s => f (s,t)) (g t) r) :
    HasDerivAt (fun s => ∫ t in a..b, f (s,t)) (∫ t in a..b, g t) r := by
  let L := fun t => ContinuousLinearMap.toSpanSingleton ℝ (g t)
  have hL : ContinuousOn L (uIcc a b) :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous).comp_continuousOn hg
  have e : ∀ t ∈ uIcc a b, fderiv ℝ (fun s => f (s,t)) r = L t :=
    fun t ht => (hd t ht).hasFDerivAt.fderiv
  have H := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := fun s t => f (s,t)) hu hf).hasDerivAt
  rw [intervalIntegral.integral_congr e, ContinuousLinearMap.intervalIntegral_apply hL.intervalIntegrable] at H
  simpa only [L, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using H

theorem hasDerivAt_integral_of_closed_correction {u : Set ℝ} {r a b : ℝ}
    {f : ℝ × ℝ → ℝ} {normal correction primitive : ℝ → ℝ} (hu : u ∈ 𝓝 r)
    (hf : ContDiffOn ℝ 1 f (u ×ˢ uIcc a b))
    (hn : ContinuousOn normal (uIcc a b)) (hc : ContinuousOn correction (uIcc a b))
    (hd : ∀ t ∈ uIcc a b, HasDerivAt (fun s => f (s,t)) (normal t + correction t) r)
    (hp : ∀ t ∈ uIcc a b, HasDerivAt primitive (correction t) t) (hclosed : primitive b = primitive a) :
    HasDerivAt (fun s => ∫ t in a..b, f (s,t)) (∫ t in a..b, normal t) r := by
  have H := hasDerivAt_parametric_intervalIntegral hu hf (hn.add hc) hd
  have C := intervalIntegral.integral_eq_sub_of_hasDerivAt hp hc.intervalIntegrable
  rw [hclosed, sub_self] at C
  simpa only [Pi.add_apply, intervalIntegral.integral_add hn.intervalIntegrable hc.intervalIntegrable,
    C, add_zero] using H

end PlanarDynamics
