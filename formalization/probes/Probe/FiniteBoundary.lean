module

public import Probe.FiniteEdgeError
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! The finite regularized boundary converges in value and slope with the two
explicit appendix error budgets. -/

@[expose] public section

namespace QuarticProbe.FiniteBox

open FiniteTrace FiniteTrace.Dyadic PinchedContour Set

private theorem edgeP_ne_open (upper : Bool) (x t : ℝ) (ht : t ∈ Ioo (11/2:ℝ) 10) :
    edgeP upper x t ≠ 0 := by
  rw [edgeP_eq_pencil]
  intro hz
  obtain ⟨hn, _, _, hr⟩ := pencil_root_inside t ht (edgePoint upper x) hz
  cases upper
  · simp [edgePoint,lowerEdge] at hr
  · change Complex.normSq (upperEdge x) < 1/16 at hn
    rw [upperEdge,← Complex.mk_eq_add_mul_I,Complex.normSq_mk] at hn
    nlinarith [sq_nonneg (x^2-1/2)]

private theorem edge_joint (upper : Bool) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ => edgeP upper q.2 q.1) ∧
    ContDiff ℝ 1 (fun q : ℝ × ℝ => edgeB upper q.2 q.1) := by
  have hof : ContDiff ℝ 1 (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  cases upper <;> constructor <;>
    simp only [edgeP,edgeB,edgeDatum,Bool.false_eq_true,↓reduceIte,lowerEdge,upperEdge] <;>
    fun_prop (disch := assumption)

private theorem edgeError_joint (upper : Bool) :
    ContDiffOn ℝ 1 (Function.uncurry (fun t x : ℝ => edgeError upper x t))
      (Ioo (11/2:ℝ) 10 ×ˢ uIcc (-1:ℝ) 1) := by
  rintro q hq
  obtain ⟨hP,hB⟩ := edge_joint upper
  have hden : ‖edgeP upper q.2 q.1‖^2 + (delta:ℝ)^2 ≠ 0 := by
    have : 0 < (delta:ℝ)^2 := by norm_num [delta]
    positivity
  have h₁ : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => edgeB upper p.2 p.1 / edgeP upper p.2 p.1) q := by
    simpa only [div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply] using!
      hB.contDiffAt.mul (hP.contDiffAt.inv (edgeP_ne_open upper q.2 q.1 hq.1))
  have h₂ : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => (edgeB upper p.2 p.1 / edgeP upper p.2 p.1).im) q :=
    Complex.imCLM.contDiff.contDiffAt.comp q h₁
  exact ((contDiffAt_const.mul h₂).div ((hP.contDiffAt.norm_sq ℝ).add contDiffAt_const) hden).contDiffWithinAt

noncomputable def errorIntegral (upper : Bool) (t : ℝ) : ℝ :=
  ∫ x in (-1:ℝ)..1, edgeError upper x t

private theorem abs_x_of_uIoc {x : ℝ} (hx : x ∈ uIoc (-1:ℝ) 1) : |x| ≤ 1 := by
  rw [uIoc_of_le (by norm_num)] at hx
  exact abs_le.mpr ⟨hx.1.le,hx.2⟩

theorem errorIntegral_bounds (upper : Bool) (t : ℝ) (ht : t ∈ Icc (6:ℝ) 9) :
    |errorIntegral upper t| ≤ 2*((delta:ℝ)^2 * 64 / (pencilFloor:ℝ)^3) ∧
    |deriv (errorIntegral upper) t| ≤ 2*((delta:ℝ)^2 *
      (7/(pencilFloor:ℝ)^3 + 384/(pencilFloor:ℝ)^4)) := by
  have hO := closedWindow_subset_open ht
  have hi := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
    (f := fun t x : ℝ => edgeError upper x t) (Ioo_mem_nhds hO.1 hO.2) (edgeError_joint upper)
  constructor
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(-1:ℝ)) (b:=1) (f:=fun x => edgeError upper x t)
      (fun x hx => (edgeError_bounds upper x t (abs_x_of_uIoc hx) ht).1)
    norm_num [errorIntegral,Real.norm_eq_abs] at h ⊢
    linarith
  · rw [← Real.norm_eq_abs,norm_deriv_eq_norm_fderiv]
    change ‖fderiv ℝ (fun t => ∫ x in (-1:ℝ)..1, edgeError upper x t) t‖ ≤ _
    rw [hi.fderiv]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(-1:ℝ)) (b:=1)
      (f := fun x => fderiv ℝ (edgeError upper x) t) (fun x hx => by
        rw [← norm_deriv_eq_norm_fderiv,Real.norm_eq_abs]
        exact (edgeError_bounds upper x t (abs_x_of_uIoc hx) ht).2)
    norm_num at h
    linarith

/-- Equation (mom) after regularization, still on the limiting boundary. -/
noncomputable def regularBoundary (t : ℝ) : ℝ :=
  (∫ x in (-1:ℝ)..1, kernel x 0 t) - (∫ x in (-1:ℝ)..1, kernel x 1 t)

private theorem edge_log (upper : Bool) (x t : ℝ) :
    tangent upper x * weightedLogDeriv (pencilPoly t) 12 (edgePoint upper x) =
      edgeB upper x t / edgeP upper x t := by
  have hd (w : ℂ) : (pencilPoly t).derivative.eval w =
      ((2*(1-t):ℝ):ℂ) * w + (((t-10)/4:ℝ):ℂ) := by
    simp [pencilPoly,Polynomial.derivative_mul]
    ring
  rw [weightedLogDeriv,hd,eval_pencilPoly,edgeP_eq_pencil,edgeB_formula]
  ring

private theorem p_cont (upper : Bool) (t : ℝ) :
    Continuous (fun x => edgeP upper x t) := by
  cases upper <;> simp only [edgeP,edgeDatum,Bool.false_eq_true,↓reduceIte,lowerEdge,upperEdge] <;> fun_prop

private theorem ratio_cont (upper : Bool) (t : ℝ) (ht : t ∈ Ioo (11/2:ℝ) 10) :
    Continuous (fun x => edgeB upper x t / edgeP upper x t) := by
  have hb : Continuous (fun x : ℝ => edgeB upper x t) := by
    cases upper <;> simp only [edgeB,edgeDatum,Bool.false_eq_true,↓reduceIte,lowerEdge,upperEdge] <;> fun_prop
  exact hb.div (p_cont upper t) (fun x => edgeP_ne_open upper x t ht)

private theorem regularBoundary_eq (t : ℝ) (ht : t ∈ Ioo (11/2:ℝ) 10) :
    regularBoundary t = boundaryMoment t - (errorIntegral false t - errorIntegral true t) := by
  have hp (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 4) : (pencilPoly t).eval (contour u) ≠ 0 := by
    intro hz
    obtain ⟨_,hi,hl,hr⟩ := pencil_root_inside t ht (contour u) ((eval_pencilPoly _ _).symm ▸ hz)
    exact deformation_avoids hi hr.ne hl (s:=1) (by norm_num) hu rfl
  have him (s : Bool) :
      (∫ x in (-1:ℝ)..1, tangent s x * weightedLogDeriv (pencilPoly t) 12 (edgePoint s x)).im =
        ∫ x in (-1:ℝ)..1, rawEdge s x t := by
    simp_rw [edge_log]
    exact (Complex.imCLM.intervalIntegral_comp_comm ((ratio_cont s t ht).intervalIntegrable _ _)).symm
  have hm : boundaryMoment t =
      (∫ x in (-1:ℝ)..1, rawEdge false x t) - (∫ x in (-1:ℝ)..1, rawEdge true x t) := by
    rw [boundaryMoment,complexMoment_two_edges _ _ hp,Complex.sub_im]
    exact congrArg₂ Sub.sub (him false) (him true)
  have he (s : Bool) :
      (∫ x in (-1:ℝ)..1, kernel x (if s then 1 else 0) t) =
        (∫ x in (-1:ℝ)..1, rawEdge s x t) - errorIntegral s t := by
    have hc : Continuous (fun x => rawEdge s x t) := Complex.imCLM.continuous.comp (ratio_cont s t ht)
    have hδ : (0:ℝ) < (delta:ℝ)^2 := by norm_num [delta]
    have hce : Continuous (fun x => edgeError s x t) :=
      (continuous_const.mul hc).div (((p_cont s t).norm.pow 2).add continuous_const) (fun x =>
        (add_pos_of_nonneg_of_pos (sq_nonneg _) hδ).ne')
    rw [errorIntegral,← intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hce.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro x _
    linarith [raw_sub_kernel s x t]
  have h₀ := he false
  have h₁ := he true
  simp only [Bool.false_eq_true,↓reduceIte] at h₀ h₁
  rw [regularBoundary,hm,h₀,h₁]
  ring

private theorem errorIntegral_diff (s : Bool) (t : ℝ) (ht : t ∈ Ioo (11/2:ℝ) 10) :
    DifferentiableAt ℝ (errorIntegral s) t :=
  (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
    (f := fun t x : ℝ => edgeError s x t) (Ioo_mem_nhds ht.1 ht.2) (edgeError_joint s)).differentiableAt

theorem regularBoundary_hasDerivAt (t : ℝ) (ht : t ∈ Icc (6:ℝ) 9) :
    HasDerivAt regularBoundary
      (deriv boundaryMoment t - (deriv (errorIntegral false) t - deriv (errorIntegral true) t)) t := by
  have hO := closedWindow_subset_open ht
  have hd := ((rootTrace_hasDerivAt t hO.1).const_mul (2*Real.pi)).congr_of_eventuallyEq
    (boundaryMoment_eventuallyEq t ht)
  apply (hd.differentiableAt.hasDerivAt.sub
    ((errorIntegral_diff false t hO).hasDerivAt.sub (errorIntegral_diff true t hO).hasDerivAt)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hO.1 hO.2] with u hu using regularBoundary_eq u hu

/-- The dyadic constants E₀ and E₁ bound the errors from the actual residue
integral and its ordinary derivative, including at the endpoints. -/
theorem regularBoundary_errors (t : ℝ) (ht : t ∈ Icc (6:ℝ) 9) :
    |regularBoundary t - boundaryMoment t| ≤ (edgeValue:ℝ) ∧
    |deriv regularBoundary t - deriv boundaryMoment t| ≤ (edgeSlope:ℝ) := by
  obtain ⟨h₀,h₁⟩ := errorIntegral_bounds false t ht
  obtain ⟨g₀,g₁⟩ := errorIntegral_bounds true t ht
  rw [regularBoundary_eq t (closedWindow_subset_open ht),(regularBoundary_hasDerivAt t ht).deriv]
  simp only [sub_sub_cancel_left,abs_neg]
  constructor
  · unfold edgeValue
    push_cast
    calc
      _ ≤ _ := (abs_sub _ _).trans (add_le_add h₀ g₀)
      _ = _ := by ring
  · unfold edgeSlope
    push_cast
    calc
      _ ≤ _ := (abs_sub _ _).trans (add_le_add h₁ g₁)
      _ = _ := by ring

end QuarticProbe.FiniteBox
