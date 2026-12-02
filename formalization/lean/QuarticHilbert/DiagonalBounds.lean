module

public import QuarticHilbert.EnergyTransfer
public import QuarticHilbert.OvalBoundary

/-! Quantitative C¹ comparison of the moving-oval diagonal with the oriented
edge integral. The same two vertical bounds work for every kernel input in
the chosen windows. -/

@[expose] public noncomputable section
namespace QuarticHilbert.Oval
open Real Set Function Filter
open scoped Topology ContDiff Real

theorem edgeFlux_hasDerivAt_input {k : ℝ → Point → ℝ} (hk : ContDiff ℝ 1 k.uncurry) (t : ℝ) :
    HasDerivAt (fun u => edgeFlux (k u)) (edgeFlux (inputSlope k t)) t := by
  have edge (v : ℝ) : HasDerivAt (fun u => ∫ x in (-1:ℝ)..1, k u (x,v))
      (∫ x in (-1:ℝ)..1, inputSlope k t (x,v)) t := by
    have sc : Continuous (inputSlope k t) :=
      (((hk.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const)
    have hf : ContDiff ℝ 1 (fun z : Point => k z.1 (z.2,v)) :=
      hk.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
    exact PlanarDynamics.hasDerivAt_parametric_intervalIntegral (f := fun z : Point => k z.1 (z.2,v))
      (u := univ) univ_mem hf.contDiffOn (sc.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun x _ => kernel_hasDerivAt_input hk t (x,v))
  exact (edge 0).sub (edge 1)

/-- Positive energy, variation of the input, and the motion of the oval are
all accounted for in the error in the ordinary derivative. -/
theorem diagonal_energyFlux_errors {k : ℝ → Point → ℝ} (hk : ContDiff ℝ 1 k.uncurry)
    {σ t B C : ℝ} (hσ : 0 < σ) (ht : 0 < t) (hh : σ*t < 1/4)
    (hs : ContDiff ℝ 1 (inputSlope k t))
    (hv : ∀ p ∈ box, |(fderiv ℝ (k t) p) (0,1)| ≤ B)
    (hvt : ∀ p ∈ box, |(fderiv ℝ (inputSlope k t) p) (0,1)| ≤ C) :
    |energyFlux (k t) (σ*t) - edgeFlux (k t)| ≤ 2*π*B*sqrt (σ*t) ∧
    |deriv (fun u => energyFlux (k u) (σ*u)) t - deriv (fun u => edgeFlux (k u)) t| ≤
      2*π*C*sqrt (σ*t) + π*B*sqrt (σ/t) := by
  have reg : σ*t ∈ Ioo 0 (1/4) := ⟨mul_pos hσ ht, hh⟩
  have hkt : ContDiff ℝ 1 (k t) := hk.comp (contDiff_const.prodMk contDiff_id)
  have hvalue := energyFlux_error_of_boundary_limit hkt hv (energyFlux_tendsto_edgeFlux (k t) hkt.continuous) reg
  have hinput := energyFlux_error_of_boundary_limit hs hvt (energyFlux_tendsto_edgeFlux (inputSlope k t) hs.continuous) reg
  have he := abs_deriv_energyFlux_le hkt hv reg
  have sr : σ / sqrt (σ*t) = sqrt (σ/t) := by
    rw [Real.sqrt_mul hσ.le, Real.sqrt_div hσ.le]
    field_simp [(Real.sqrt_pos.mpr hσ).ne', (Real.sqrt_pos.mpr ht).ne']
    nlinarith [Real.sq_sqrt hσ.le]
  refine ⟨hvalue, ?_⟩
  rw [(diagonal_energyFlux_hasDerivAt hk σ t reg).deriv, (edgeFlux_hasDerivAt_input hk t).deriv,
    add_sub_assoc]
  calc
    _ ≤ |σ * deriv (energyFlux (k t)) (σ*t)| +
        |energyFlux (inputSlope k t) (σ*t) - edgeFlux (inputSlope k t)| := abs_add_le _ _
    _ ≤ σ * (π*B/sqrt (σ*t)) + 2*π*C*sqrt (σ*t) := by
      rw [abs_mul, abs_of_pos hσ]
      exact add_le_add (mul_le_mul_of_nonneg_left he hσ.le) hinput
    _ = _ := by rw [← sr]; ring

end QuarticHilbert.Oval
