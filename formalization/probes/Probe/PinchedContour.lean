module

public import Probe.Contour
public import Mathlib.Analysis.Complex.RealDeriv

/-! Homotopy from an oriented rectangle to the paper's segment and parabola. -/

@[expose] public section

namespace QuarticProbe.PinchedContour

open Complex TauCeti TauCeti.Contour Set

def lowerCorner : ℂ := ⟨-1, -1⟩
def upperCorner : ℂ := ⟨0, 1⟩
noncomputable def boxLoop : ℝ → ℂ := rectBoundary lowerCorner upperCorner

noncomputable def pinch (s : ℝ) (u : ℂ) : ℂ :=
  (((1 - s * u.im ^ 2) * u.re : ℝ) : ℂ) + (u.im : ℂ) * I

noncomputable def deformation (s t : ℝ) : ℂ := pinch s (boxLoop t)

noncomputable def contour : ℝ → ℂ := deformation 1

@[simp] theorem pinch_re (s : ℝ) (u : ℂ) : (pinch s u).re = (1 - s * u.im^2) * u.re := by
  unfold pinch
  rw [← mk_eq_add_mul_I]

@[simp] theorem pinch_im (s : ℝ) (u : ℂ) : (pinch s u).im = u.im := by
  unfold pinch
  rw [← mk_eq_add_mul_I]

@[simp] theorem pinch_zero (u : ℂ) : pinch 0 u = u := by
  apply Complex.ext <;> simp

private theorem deform_continuous : Continuous (Function.uncurry deformation) := by
  have hbox : Continuous boxLoop := continuous_rectBoundary _ _
  unfold Function.uncurry deformation pinch
  fun_prop

theorem deformation_piecewiseC1 (s : ℝ) : IsPiecewiseC1On (deformation s) 0 4 := by
  have hof : ContDiff ℝ 1 (fun r : ℝ => (r : ℂ)) := ofRealCLM.contDiff
  have hre : ContDiff ℝ 1 Complex.re := reCLM.contDiff
  have him : ContDiff ℝ 1 Complex.im := imCLM.contDiff
  have hpinch : ContDiff ℝ 1 (pinch s) := by unfold pinch; fun_prop (disch := assumption)
  have hrect : IsPiecewiseC1On boxLoop 0 4 := isPiecewiseC1On_rectBoundary _ _
  obtain ⟨p, hp, h⟩ := hrect.exists_breakpoints
  refine .of_breakpoints (hpinch.continuous.comp_continuousOn hrect.continuousOn) p hp ?_
  intro c d hsub hdis
  exact hpinch.comp_contDiffOn (h c d hsub hdis)

theorem deformation_closed (s : ℝ) : deformation s 0 = deformation s 4 := by
  simp [deformation, boxLoop]

private theorem boxLoop_edge (t : ℝ) (ht : t ∈ uIcc 0 4) :
    (boxLoop t).im = -1 ∨ (boxLoop t).re = 0 ∨
    (boxLoop t).im = 1 ∨ (boxLoop t).re = -1 := by
  rw [uIcc_of_le (by norm_num)] at ht
  rcases le_total t 1 with h₁ | h₁
  · left
    rw [boxLoop, rectBoundary_of_mem_Icc_zero_one ⟨ht.1, h₁⟩]
    simp [lowerCorner]
  rcases le_total t 2 with h₂ | h₂
  · right; left
    rw [boxLoop, rectBoundary_of_mem_Icc_one_two ⟨h₁, h₂⟩]
    simp [upperCorner]
  rcases le_total t 3 with h₃ | h₃
  · right; right; left
    rw [boxLoop, rectBoundary_of_mem_Icc_two_three ⟨h₂, h₃⟩]
    simp [upperCorner]
  · right; right; right
    rw [boxLoop, rectBoundary_of_mem_Icc_three_four ⟨h₃, ht.2⟩]
    simp [lowerCorner]

/-- Any point between the descending parabola and the vertical line, or to the
right of the line at the same heights, is missed by the entire homotopy. -/
theorem deformation_avoids {w : ℂ} (hi : |w.im| < 1) (hr : w.re ≠ 0)
    (hl : w.im^2 - 1 < w.re) {s : ℝ} (hs : s ∈ Icc 0 1)
    {t : ℝ} (ht : t ∈ uIcc 0 4) : deformation s t ≠ w := by
  intro heq
  have him : (boxLoop t).im = w.im := by simpa only [deformation, pinch_im] using congrArg Complex.im heq
  have hre : (1 - s * (boxLoop t).im ^ 2) * (boxLoop t).re = w.re := by
    simpa only [deformation, pinch_re] using congrArg Complex.re heq
  rw [him] at hre
  obtain ⟨hi₁, hi₂⟩ := abs_lt.mp hi
  rcases boxLoop_edge t ht with h | h | h | h
  · linarith
  · rw [h, mul_zero] at hre
    exact hr hre.symm
  · linarith
  · rw [h] at hre
    nlinarith [mul_le_mul_of_nonneg_right hs.2 (sq_nonneg w.im)]

theorem winding_eq_rectangle {w : ℂ} (hi : |w.im| < 1) (hr : w.re ≠ 0)
    (hl : w.im^2 - 1 < w.re) : windingNumber contour 0 4 w = windingNumber boxLoop 0 4 w := by
  have h := windingNumber_eq_of_continuousOn_uncurry (S := Icc (0 : ℝ) 1) isPreconnected_Icc
    deform_continuous.continuousOn (fun p _ => deformation_piecewiseC1 p)
    (fun p _ => deformation_closed p) (fun _ hp _ ht => deformation_avoids hi hr hl hp ht)
    (p := 1) (q := 0) (by norm_num) (by norm_num)
  simpa only [contour, show deformation 0 = boxLoop by ext t : 1; simp [deformation]] using h

/-- The oriented contour has index one everywhere in the stated parabolic domain. -/
theorem winding_inside {w : ℂ} (hi : |w.im| < 1) (hr : w.re < 0)
    (hl : w.im^2 - 1 < w.re) : windingNumber contour 0 4 w = 1 := by
  rw [winding_eq_rectangle hi hr.ne hl]
  exact QuarticProbe.rectangle_winds_once (by nlinarith [sq_nonneg w.im]) hr (abs_lt.mp hi).1 (abs_lt.mp hi).2

/-- The index is zero to the right of the vertical edge at the relevant heights. -/
theorem winding_right {w : ℂ} (hi : |w.im| < 1) (hr : 0 < w.re) :
    windingNumber contour 0 4 w = 0 := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hi
  have hp := mul_pos (sub_pos.mpr hhi) (show 0 < w.im + 1 by linarith)
  have hs : w.im ^ 2 < 1 := by nlinarith
  rw [winding_eq_rectangle hi hr.ne' (by linarith)]
  apply windingNumber_rectBoundary_eq_zero
  intro hw
  have h := hw.1
  change w.re ∈ uIcc (-1 : ℝ) 0 at h
  rw [uIcc_of_le (by norm_num)] at h
  exact hr.not_ge h.2

theorem contour_bottom {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : contour t = -I := by
  rw [contour, deformation, boxLoop, rectBoundary_of_mem_Icc_zero_one ht]
  apply Complex.ext <;> simp [lowerCorner, upperCorner]

theorem contour_segment {t : ℝ} (ht : t ∈ Icc (1:ℝ) 2) :
    contour t = ((2*t-3 : ℝ) : ℂ) * I := by
  rw [contour, deformation, boxLoop, rectBoundary_of_mem_Icc_one_two ht]
  apply Complex.ext
  · simp [lowerCorner, upperCorner]
  · simp [lowerCorner, upperCorner]
    ring

theorem contour_top {t : ℝ} (ht : t ∈ Icc (2:ℝ) 3) : contour t = I := by
  rw [contour, deformation, boxLoop, rectBoundary_of_mem_Icc_two_three ht]
  apply Complex.ext <;> simp [lowerCorner, upperCorner]

theorem contour_parabola {t : ℝ} (ht : t ∈ Icc (3:ℝ) 4) :
    contour t = (((7-2*t)^2-1 : ℝ) : ℂ) + ((7-2*t : ℝ) : ℂ) * I := by
  rw [← mk_eq_add_mul_I, contour, deformation, boxLoop, rectBoundary_of_mem_Icc_three_four ht]
  apply Complex.ext <;> simp [lowerCorner, upperCorner] <;> ring

end QuarticProbe.PinchedContour
