module

public import Probe.FiniteBoxDerivative
public import Probe.FiniteMoment
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Values of the canonical box kernel on the two arcs and the uniform bounds
for the original finite pencil and its weighted numerator. -/

@[expose] public section

namespace QuarticProbe.FiniteBox

open QuarticProbe.PinchedContour
open QuarticProbe.FiniteTrace (pencil pencil_edge_floor)
open QuarticProbe.FiniteTrace.Dyadic

noncomputable def edgePoint (upper : Bool) (x : ℝ) := if upper then upperEdge x else lowerEdge x
noncomputable def tangent (upper : Bool) (x : ℝ) : ℂ := if upper then 2*(x:ℂ) + Complex.I else Complex.I
noncomputable def edgeP (upper : Bool) (x t : ℝ) : ℂ :=
  edgeDatum .denominatorA upper x - (t : ℂ) * edgeDatum .denominatorB upper x
noncomputable def edgeB (upper : Bool) (x t : ℝ) : ℂ :=
  edgeDatum .numeratorA upper x - (t : ℂ) * edgeDatum .numeratorB upper x

theorem physicalLift_at_edge (a b : Datum) (upper : Bool) (x t : ℝ) :
    physicalLift a b x (if upper then 1 else 0) t =
      edgeDatum a upper x - (t:ℂ) * edgeDatum b upper x := by
  rw [← source_correct a upper x, ← source_correct b upper x]
  cases upper <;> apply Complex.ext <;>
    simp [physicalLift,ComplexPoly.eval,selectPart,BoxPolynomial.boxEval_join_lower,
      BoxPolynomial.boxEval_join_upper,Complex.mul_re,Complex.mul_im]

theorem kernel_at_edge (upper : Bool) (x t : ℝ) :
    kernel x (if upper then 1 else 0) t =
      (edgeB upper x t * (starRingEnd ℂ) (edgeP upper x t)).im /
        (Complex.normSq (edgeP upper x t) + (delta:ℝ)^2) := by
  unfold kernel edgeP edgeB
  rw [physicalLift_at_edge,physicalLift_at_edge]

theorem edgeP_eq_pencil (upper : Bool) (x t : ℝ) :
    edgeP upper x t = pencil t (edgePoint upper x) := by
  unfold edgeP edgeDatum pencil edgePoint
  ring

theorem edgeB_formula (upper : Bool) (x t : ℝ) :
    edgeB upper x t = edgePoint upper x ^ 12 *
      ((((2*(1-t):ℝ):ℂ) * edgePoint upper x) + (((t-10)/4:ℝ):ℂ)) * tangent upper x := by
  unfold edgeB edgeDatum edgePoint tangent
  push_cast
  ring

theorem edge_norms (upper : Bool) (x : ℝ) (hx : |x| ≤ 1) :
    ‖edgePoint upper x‖ ≤ 1 ∧ ‖tangent upper x‖ ≤ 5/2 := by
  rcases abs_le.mp hx with ⟨hxlo,hxhi⟩
  have hxs : x^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hxhi) (show 0≤x+1 by linarith)]
  cases upper
  · simp [edgePoint,lowerEdge,tangent,Complex.norm_real,Real.norm_eq_abs,hx]
    norm_num
  · have hw : Complex.normSq (upperEdge x) ≤ 1 := by
      rw [upperEdge, ← Complex.mk_eq_add_mul_I, Complex.normSq_mk]
      nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hxs)]
    have hs : Complex.normSq (2*(x:ℂ) + Complex.I) ≤ 5 := by
      rw [Complex.normSq_apply]
      simp [Complex.mul_re,Complex.mul_im]
      nlinarith
    rw [Complex.normSq_eq_norm_sq] at hw hs
    simp only [edgePoint,tangent,↓reduceIte]
    constructor
    · nlinarith [sq_nonneg (‖upperEdge x‖-1)]
    · nlinarith [sq_nonneg (‖2*(x:ℂ)+Complex.I‖-5/2)]

theorem edgeP_floor (upper : Bool) (x t : ℝ) (ht : t ∈ Set.Icc (6:ℝ) 9) :
    (pencilFloor:ℝ) < ‖edgeP upper x t‖ := by
  rw [edgeP_eq_pencil]
  obtain ⟨hl,hu⟩ := pencil_edge_floor t ht x
  have hle : lowerEdge x = FiniteTrace.segment x := by apply Complex.ext <;> simp [lowerEdge,FiniteTrace.segment]
  have hue : upperEdge x = FiniteTrace.parabola x := by
    rw [upperEdge,← Complex.mk_eq_add_mul_I]; rfl
  cases upper
  · simpa [edgePoint,hle,pencilFloor] using hl
  · simpa [edgePoint,hue,pencilFloor] using hu

private theorem mul_abs_le {a b : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) :
    ‖a*b‖ ≤ A*B := by
  rw [norm_mul]
  exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)

theorem edgeB_norm (upper : Bool) (x t : ℝ) (hx : |x| ≤ 1) (ht : t ∈ Set.Icc (6:ℝ) 9) :
    ‖edgeB upper x t‖ < 64 := by
  obtain ⟨hw,hv⟩ := edge_norms upper x hx
  have hpow : ‖edgePoint upper x ^ 12‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw
  have ha : ‖((2*(1-t):ℝ):ℂ)‖ ≤ 16 := by
    rw [Complex.norm_real,Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hb : ‖(((t-10)/4:ℝ):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hsum := (norm_add_le (((2*(1-t):ℝ):ℂ) * edgePoint upper x) (((t-10)/4:ℝ):ℂ)).trans
    (add_le_add (mul_abs_le ha hw) hb)
  rw [edgeB_formula]
  exact (mul_abs_le (mul_abs_le hpow hsum) hv).trans_lt (by norm_num)

theorem edgeDatum_B_norms (upper : Bool) (x : ℝ) (hx : |x| ≤ 1) :
    ‖edgeDatum .denominatorB upper x‖ < 2 ∧ ‖edgeDatum .numeratorB upper x‖ < 7 := by
  obtain ⟨hw,hv⟩ := edge_norms upper x hx
  have hpow (n : ℕ) : ‖edgePoint upper x ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw
  have hc : ‖(1/4 : ℂ)‖ ≤ 1/4 := by norm_num [norm_div]
  have hcc : ‖(1/16 : ℂ)‖ ≤ 1/16 := by norm_num [norm_div]
  have htwo : ‖(2:ℂ)‖ ≤ 2 := by norm_num
  apply And.intro
  · change ‖edgePoint upper x ^ 2 - (1/4:ℂ) * edgePoint upper x + 1/16‖ < 2
    exact ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (hpow 2) (mul_abs_le hc hw))) hcc)).trans_lt (by norm_num)
  · change ‖edgePoint upper x ^ 12 * ((2:ℂ) * edgePoint upper x - 1/4) * tangent upper x‖ < 7
    exact (mul_abs_le (mul_abs_le (hpow 12) ((norm_sub_le _ _).trans
      (add_le_add (mul_abs_le htwo hw) hc))) hv).trans_lt (by norm_num)

theorem edgeP_hasDerivAt (upper : Bool) (x t : ℝ) :
    HasDerivAt (edgeP upper x) (-edgeDatum .denominatorB upper x) t := by
  have hc : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  simpa only [edgeP,one_mul,zero_sub,Pi.sub_def] using!
    (hasDerivAt_const t (edgeDatum .denominatorA upper x)).sub (hc.mul_const _)

theorem edgeB_hasDerivAt (upper : Bool) (x t : ℝ) :
    HasDerivAt (edgeB upper x) (-edgeDatum .numeratorB upper x) t := by
  have hc : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  simpa only [edgeB,one_mul,zero_sub,Pi.sub_def] using!
    (hasDerivAt_const t (edgeDatum .numeratorA upper x)).sub (hc.mul_const _)

end QuarticProbe.FiniteBox
