module

public import QuarticHilbert.MovingOval
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! At positive energy the oval is parametrized by an angle. At energy zero
the angular line integral specializes to the two horizontal box edges, with
opposite orientations. The integrand vanishes at the two pinching vertices. -/

@[expose] public noncomputable section
namespace QuarticHilbert.Oval

open Real Set Filter Function MeasureTheory
open scoped Topology Real

def edgeFlux (k : Point → ℝ) : ℝ :=
  (∫ x in (-1:ℝ)..1, k (x, 0)) - ∫ x in (-1:ℝ)..1, k (x, 1)

theorem boxAngle_one_lower {θ : ℝ} (hc : 0 < cos θ) : boxAngle 1 θ = (sin θ, 0) := by
  have hsq : 1 - sin θ ^ 2 = cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
  simp [boxAngle, fromDisk, diskAngle, hsq, sqrt_sq_eq_abs, abs_of_pos hc, hc.ne']

theorem boxAngle_one_upper {θ : ℝ} (hc : cos θ < 0) : boxAngle 1 θ = (sin θ, 1) := by
  have hsq : 1 - sin θ ^ 2 = cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
  simp [boxAngle, fromDisk, diskAngle, hsq, sqrt_sq_eq_abs, abs_of_neg hc, hc.ne]

private theorem lower_integrand {k : Point → ℝ} {θ : ℝ} (hθ : 0 ≤ cos θ) :
    k (boxAngle 1 θ) * cos θ = k (sin θ, 0) * cos θ := by
  rcases hθ.eq_or_lt with h | h
  · simp [← h]
  · rw [boxAngle_one_lower h]

private theorem upper_integrand {k : Point → ℝ} {θ : ℝ} (hθ : cos θ ≤ 0) :
    k (boxAngle 1 θ) * cos θ = k (sin θ, 1) * cos θ := by
  rcases hθ.eq_or_lt with h | h
  · simp [h]
  · rw [boxAngle_one_upper h]

/-- The limiting angle integral is the lower edge with increasing x minus the
upper edge with increasing x. Each identity holds right up to the vertices. -/
theorem lineFlux_one_eq_edgeFlux (k : Point → ℝ) (hk : Continuous k) : lineFlux k 1 = edgeFlux k := by
  let f : ℝ → ℝ := fun θ => k (boxAngle 1 θ) * cos θ
  let a := -(π/2)
  let b := π/2
  let c := π + π/2
  have hab : a ≤ b := by dsimp [a,b]; linarith [pi_pos]
  have hbc : b ≤ c := by dsimp [b,c]; linarith [pi_pos]
  have hshift : a + 2*π = c := by dsimp [a,c]; ring
  have per : Periodic f (2*π) := by
    intro θ
    simp [f, boxAngle, diskAngle, sin_periodic θ, cos_periodic θ]
  have hl : EqOn f (fun θ => k (sin θ, 0) * cos θ) (uIcc a b) := by
    intro θ hθ
    rw [uIcc_of_le hab] at hθ
    exact lower_integrand (cos_nonneg_of_mem_Icc hθ)
  have hu : EqOn f (fun θ => k (sin θ, 1) * cos θ) (uIcc b c) := by
    intro θ hθ
    rw [uIcc_of_le hbc] at hθ
    exact upper_integrand (cos_nonpos_of_pi_div_two_le_of_le hθ.1 hθ.2)
  have he (y : ℝ) : Continuous (fun θ => k (sin θ,y) * cos θ) :=
    (hk.comp (continuous_sin.prodMk continuous_const)).mul continuous_cos
  have hli : IntervalIntegrable f volume a b := ((he 0).continuousOn.congr hl).intervalIntegrable
  have hui : IntervalIntegrable f volume b c := ((he 1).continuousOn.congr hu).intervalIntegrable
  have subst (y A B : ℝ) : (∫ θ in A..B, k (sin θ,y) * cos θ) = ∫ x in sin A..sin B, k (x,y) :=
    intervalIntegral.integral_comp_mul_deriv (fun θ _ => hasDerivAt_sin θ) continuous_cos.continuousOn
      (hk.comp (continuous_id.prodMk continuous_const))
  have hs := per.intervalIntegral_add_eq 0 a
  rw [zero_add, hshift, ← intervalIntegral.integral_add_adjacent_intervals hli hui,
    intervalIntegral.integral_congr hl, intervalIntegral.integral_congr hu, subst 0 a b, subst 1 b c] at hs
  have hsa : sin a = -1 := by simp [a]
  have hsb : sin b = 1 := sin_pi_div_two
  have hsc : sin c = -1 := by simp [c, sin_add]
  rw [hsa, hsb, hsc, intervalIntegral.integral_symm (f := fun x => k (x, 1)) (-1 : ℝ) 1] at hs
  simpa only [lineFlux, one_mul, edgeFlux, sub_eq_add_neg, f] using hs

/-- The positive-energy line integrals converge to the exact oriented edge
integrals as the disk radius tends to one from below. -/
theorem lineFlux_tendsto_edgeFlux (k : Point → ℝ) (hk : Continuous k) :
    Tendsto (lineFlux k) (𝓝[<] 1) (𝓝 (edgeFlux k)) := by
  rw [← lineFlux_one_eq_edgeFlux k hk]
  let F := fun r θ : ℝ => k (boxAngle r θ) * (r * cos θ)
  let Q := Icc (-1:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn hk.continuousOn
  have near : ∀ᶠ r in 𝓝[<] (1:ℝ), r ∈ Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (F := F) (fun _ => M)
  · filter_upwards [near] with r hr
    have hcont : Continuous (fun θ => boxAngle r θ) := continuous_iff_continuousAt.mpr fun θ =>
      (smoothAt_boxAngle (p := (r, θ)) hr).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)
    exact ((hk.comp hcont).mul (continuous_const.mul continuous_cos)).aestronglyMeasurable
  · filter_upwards [near] with r hr
    apply ae_of_all
    intro θ _
    have hp := fromDisk_mem (diskAngle_mem hr θ)
    have hfst : (boxAngle r θ).1 ^ 2 < 1 := hp.1
    have hbox : boxAngle r θ ∈ Q := ⟨⟨by nlinarith [sq_nonneg ((boxAngle r θ).1 + 1)],
      by nlinarith [sq_nonneg ((boxAngle r θ).1 - 1)]⟩, hp.2.1.le, hp.2.2.le⟩
    have hc : ‖r * cos θ‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr.1]
      calc
        _ ≤ r * 1 := mul_le_mul_of_nonneg_left (abs_cos_le_one θ) hr.1.le
        _ ≤ 1 := by simpa using hr.2.le
    calc
      ‖F r θ‖ = ‖k (boxAngle r θ)‖ * ‖r * cos θ‖ := norm_mul _ _
      _ ≤ ‖k (boxAngle r θ)‖ * 1 := mul_le_mul_of_nonneg_left hc (norm_nonneg _)
      _ ≤ M := by simpa using hM _ hbox
  · exact intervalIntegrable_const
  · apply ae_of_all
    intro θ _
    by_cases hcos : cos θ = 0
    · simp [F, hcos]
    · have hx : (diskAngle 1 θ).1 ^ 2 < 1 := by
        simp only [diskAngle, one_mul]
        nlinarith [sin_sq_add_cos_sq θ, sq_pos_of_ne_zero hcos]
      have hd : ContinuousAt (fun r => diskAngle r θ) 1 := by
        dsimp [diskAngle]; fun_prop
      have hb : ContinuousAt (fun r => boxAngle r θ) 1 := ContinuousAt.comp (f := fun r => diskAngle r θ) (smoothAt_fromDisk hx).continuousAt hd
      exact ((hk.continuousAt.comp hb).mul (continuousAt_id.mul continuousAt_const)).continuousWithinAt

/-- Limit in the physical energy variable h down to zero. -/
theorem energyFlux_tendsto_edgeFlux (k : Point → ℝ) (hk : Continuous k) :
    Tendsto (energyFlux k) (𝓝[>] 0) (𝓝 (edgeFlux k)) := by
  have hc : Continuous radius := Real.continuous_sqrt.comp
    (continuous_const.sub (continuous_const.mul continuous_id))
  have h0 : radius 0 = 1 := by simp [radius]
  have hr : Tendsto radius (𝓝[>] 0) (𝓝[<] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨h0 ▸ hc.continuousAt.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with h hh
    exact radius_lt_one hh
  exact (lineFlux_tendsto_edgeFlux k hk).comp hr

/-- Quantitative value transfer all the way to the oriented edge integral. -/
theorem energyFlux_error_le (k : Point → ℝ) (hk : ContDiff ℝ 1 k) {B : ℝ}
    (bound : ∀ p ∈ box, |(fderiv ℝ k p) (0,1)| ≤ B) {h : ℝ} (hh : h ∈ Ioo 0 (1/4)) :
    |energyFlux k h - edgeFlux k| ≤ 2*π*B*sqrt h :=
  energyFlux_error_of_boundary_limit hk bound (energyFlux_tendsto_edgeFlux k hk.continuous) hh

end QuarticHilbert.Oval
