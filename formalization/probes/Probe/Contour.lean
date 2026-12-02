module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.CauchyIntegral
public import TauCeti.Analysis.Complex.Conformal.Rouche
public import TauCeti.Analysis.Contour.Residue.Cycle
public import TauCeti.Analysis.Contour.Residue.Quotient
public import TauCeti.Analysis.Contour.Residue.Rectangle
public import TauCeti.Analysis.Contour.Residue.LogDeriv
public import TauCeti.Analysis.Contour.Residue.SimplePole
public import TauCeti.Analysis.Contour.Winding.Number.Homotopy
public import TauCeti.Analysis.Contour.Winding.Number.Rectangle
public import TauCeti.Analysis.ODE.LocalFlow

public section

namespace QuarticProbe

open Complex TauCeti.Contour

/-- A trial local disk around a simple linear factor. -/
theorem zero_in_perturbed_disk {c : ℂ} {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall c r))
    (hb : ∀ w ∈ Metric.sphere c r, ‖(w - c) - g w‖ < r) :
    ∃ z ∈ Metric.ball c r, g z = 0 := by
  have hf : AnalyticOnNhd ℂ (fun w : ℂ => w - c) (Metric.closedBall c r) :=
    analyticOnNhd_id.sub analyticOnNhd_const
  apply (TauCeti.rouche_exists_eq_zero_iff hf hg ?_).mp
  · exact ⟨c, Metric.mem_ball_self hr, sub_self c⟩
  · intro w hw
    exact (hb w hw).trans_eq ((Metric.mem_sphere.mp hw).symm.trans (dist_eq_norm w c))

/-- The weight in the paper survives cancellation of the derivative at a simple pole. -/
theorem weighted_residue_at_simple_root (p : Polynomial ℂ) (d : ℕ) (z : ℂ)
    (hz : p.eval z = 0) (hs : p.derivative.eval z ≠ 0) :
    residue (fun w => w ^ d * p.derivative.eval w / p.eval w) z = z ^ d := by
  have hnum : AnalyticAt ℂ (fun w => w ^ d * p.derivative.eval w) z :=
    (analyticAt_id.pow d).mul (p.derivative.differentiable.analyticAt z)
  rw [residue_div_of_zero_deriv_ne_zero hnum (p.differentiable.analyticAt z) hz
    (by simpa only [Polynomial.deriv] using hs), Polynomial.deriv]
  exact mul_div_cancel_right₀ _ hs

/-- Rectangle used before pinching its horizontal edges to the contour vertices. -/
theorem rectangle_winds_once {a b : ℝ} (ha : -1 < a) (ha' : a < 0)
    (hb : -1 < b) (hb' : b < 1) :
    windingNumber (rectBoundary ⟨-1, -1⟩ ⟨0, 1⟩) 0 4 ⟨a, b⟩ = 1 :=
  windingNumber_rectBoundary_eq_one ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩

/-- On the moving left edge, at a small root's height, the edge stays to its left. -/
theorem pinched_left_of_root {a b s : ℝ} (ha : -(1 / 4 : ℝ) < a)
    (hb : |b| < 1 / 4) (hs : s ≤ 1) : -(1 - s * b ^ 2) < a := by
  obtain ⟨hl, hr⟩ := abs_lt.mp hb
  have hmul := mul_le_mul_of_nonneg_right hs (sq_nonneg b)
  nlinarith [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hl)]

end QuarticProbe
