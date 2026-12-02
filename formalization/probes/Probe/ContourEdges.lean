module

public import Probe.ContourMoment
public import TauCeti.Analysis.Contour.Curve.Integrability

/-! The orientation and tangent factors of the two nonconstant physical edges. -/

@[expose] public section

namespace QuarticProbe.PinchedContour

open Complex TauCeti Set MeasureTheory

noncomputable def lowerEdge (x : ℝ) : ℂ := (x : ℂ) * I
noncomputable def upperEdge (x : ℝ) : ℂ := ((x^2-1 : ℝ) : ℂ) + (x : ℂ) * I

theorem lowerEdge_hasDerivAt (x : ℝ) : HasDerivAt lowerEdge I x := by
  have hc : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  unfold lowerEdge
  simpa only [one_mul] using! hc.mul_const I

theorem upperEdge_hasDerivAt (x : ℝ) : HasDerivAt upperEdge (2 * (x : ℂ) + I) x := by
  have hc : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  have hp : HasDerivAt (fun r : ℝ => r^2-1) (2*x) x := by
    simpa using ((hasDerivAt_id x).pow 2).sub_const 1
  unfold upperEdge
  simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, one_mul, Pi.add_def] using!
    hp.ofReal_comp.add (hc.mul_const I)

private theorem integral_affine_piece (f : ℂ → ℂ) {a b : ℝ} (hab : a ≤ b) (m c : ℝ)
    (edge velocity : ℝ → ℂ) (hd : ∀ x, HasDerivAt edge (velocity x) x)
    (hcell : ∀ t ∈ Icc a b, contour t = edge (m*t+c)) :
    (∫ t in a..b, deriv contour t • f (contour t)) =
      ∫ x in (m*a+c)..(m*b+c), velocity x * f (edge x) := by
  calc
    _ = ∫ t in a..b, m • (velocity (m*t+c) * f (edge (m*t+c))) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hab
      intro t ht
      have haff : HasDerivAt (fun y : ℝ => m*y+c) m t := by
        simpa using ((hasDerivAt_id t).const_mul m).add_const c
      have hcurve : HasDerivAt contour (m • velocity (m*t+c)) t := by
        apply ((hd _).scomp t haff).congr_of_eventuallyEq
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
        exact hcell u hu
      change deriv contour t • f (contour t) = _
      rw [hcurve.deriv, hcell t (Ioo_subset_Icc_self ht)]
      simp [Complex.real_smul, mul_assoc]
    _ = _ := by
      rw [intervalIntegral.integral_smul]
      exact intervalIntegral.smul_integral_comp_mul_add (fun x => velocity x * f (edge x)) m c

private theorem integral_constant_piece (f : ℂ → ℂ) {a b : ℝ} (hab : a ≤ b) (w : ℂ)
    (hcell : ∀ t ∈ Icc a b, contour t = w) :
    (∫ t in a..b, deriv contour t • f (contour t)) = 0 := by
  calc
    _ = ∫ _ in a..b, (0 : ℂ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hab
      intro t ht
      have hder : HasDerivAt contour 0 t := by
        apply (hasDerivAt_const t w).congr_of_eventuallyEq
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
        exact hcell u hu
      simp [hder.deriv]
    _ = _ := by simp

/-- For every integrand continuous on the contour, its complex integral is the
lower-edge integral in increasing x minus the upper-edge integral in increasing x.
The upper tangent 2x+i and lower tangent i appear explicitly. -/
theorem integral_eq_two_edges (f : ℂ → ℂ) (hf : ContinuousOn f (contour '' uIcc 0 4)) :
    (∫ t in (0:ℝ)..4, deriv contour t • f (contour t)) =
      (∫ x in (-1:ℝ)..1, I * f (lowerEdge x)) -
      (∫ x in (-1:ℝ)..1, (2 * (x : ℂ) + I) * f (upperEdge x)) := by
  have hlin : IsPiecewiseC1On contour 0 4 := deformation_piecewiseC1 1
  have hint := hlin.intervalIntegrable_deriv_smul_comp hf
  have hsub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 4) :
      IntervalIntegrable (fun t => deriv contour t • f (contour t)) volume a b := by
    apply hint.mono_set
    rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (0:ℝ) ≤ 4)]
    exact Icc_subset_Icc ha hb
  have hzero := integral_constant_piece f (by norm_num : (0:ℝ) ≤ 1) (-I)
    (fun _ ht => contour_bottom ht)
  have hone := integral_affine_piece f (by norm_num : (1:ℝ) ≤ 2) 2 (-3)
    lowerEdge (fun _ => I) lowerEdge_hasDerivAt (fun _ ht => by
      simpa only [sub_eq_add_neg, lowerEdge] using contour_segment ht)
  have htwo := integral_constant_piece f (by norm_num : (2:ℝ) ≤ 3) I
    (fun _ ht => contour_top ht)
  have hthree := integral_affine_piece f (by norm_num : (3:ℝ) ≤ 4) (-2) 7
    upperEdge (fun x => 2 * (x : ℂ) + I) upperEdge_hasDerivAt (fun t ht => by
      rw [show -2*t+7 = 7-2*t by ring]; exact contour_parabola ht)
  norm_num only at hone hthree
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:=3) (hsub (by norm_num) (by norm_num) (by norm_num))
    (hsub (by norm_num) (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (b:=2) (hsub (by norm_num) (by norm_num) (by norm_num))
      (hsub (by norm_num) (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (b:=1) (hsub (by norm_num) (by norm_num) (by norm_num))
      (hsub (by norm_num) (by norm_num) (by norm_num)), hzero, hone, htwo, hthree,
    intervalIntegral.integral_symm (-1:ℝ) 1]
  abel

/-- The denominator need only avoid the curve in the edge decomposition. -/
theorem complexMoment_two_edges (p : Polynomial ℂ) (d : ℕ)
    (hoff : ∀ t ∈ uIcc (0:ℝ) 4, p.eval (contour t) ≠ 0) :
    complexMoment p d =
      (∫ x in (-1:ℝ)..1, I * weightedLogDeriv p d (lowerEdge x)) -
      (∫ x in (-1:ℝ)..1, (2 * (x:ℂ) + I) * weightedLogDeriv p d (upperEdge x)) := by
  apply integral_eq_two_edges
  rintro _ ⟨t, ht, rfl⟩
  exact (((continuousAt_id.pow d).mul p.derivative.differentiable.continuous.continuousAt).div
    p.differentiable.continuous.continuousAt (hoff t ht)).continuousWithinAt

end QuarticProbe.PinchedContour
