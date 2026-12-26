module

public import Probe.KernelSmooth
public import QuarticHilbert.OvalGeometry
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The appendix's original end-strip bound for the portion of the box
omitted by a positive-energy oval. -/

@[expose] public noncomputable section

namespace QuarticProbe.OmittedStrips

open Real Set QuarticHilbert.Oval FiniteTrace.Dyadic

def lowerArc (h x : ℝ) := (1-sqrt (1-4*h/(1-x^2)))/2
def upperArc (h x : ℝ) := (1+sqrt (1-4*h/(1-x^2)))/2

/-- For a vertical slice meeting the superlevel set, the retained points
lie exactly between the two stated arcs. -/
theorem superlevel_slice {h x : ℝ} (hh : 0 < h) (hx : 4*h ≤ 1-x^2) (v : ℝ) :
    h ≤ boxEnergy (x,v) ↔ v ∈ Icc (lowerArc h x) (upperArc h x) := by
  let w := 1-x^2
  have hp : 0 < w := (show 0 < 4*h by positivity).trans_le hx
  have hd : 0 ≤ 1-4*h/w := sub_nonneg.mpr ((div_le_one hp).2 hx)
  have eq : (1-4*h/w) - (2*v-1)^2 = 4*(w*v*(1-v)-h)/w := by field_simp; ring
  change h ≤ w*v*(1-v) ↔ (1 - sqrt (1-4*h/w))/2 ≤ v ∧ v ≤ (1+sqrt (1-4*h/w))/2
  have hr : h ≤ w*v*(1-v) ↔ (2*v-1)^2 ≤ 1-4*h/w := by
    conv_rhs => rw [← sub_nonneg,eq,le_div_iff₀ hp]
    constructor <;> intro h' <;> linarith
  rw [hr, Real.sq_le hd]
  constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith

theorem superlevel_empty {h x : ℝ} (hx : |x| ≤ 1) (hout : 1-x^2 < 4*h) (v : ℝ) :
    boxEnergy (x,v) < h := by
  have hq : x^2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  change (1-x^2)*v*(1-v) < h
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg (2*v-1))]

/-- Full omitted vertical height. Capping the denominator at 4h gives
height one wherever the oval fails to reach the slice. -/
def height (h x : ℝ) := 1-sqrt (1-4*h / max (4*h) (1-x^2))

theorem height_inside {h x : ℝ} (hx : 4*h ≤ 1-x^2) :
    height h x = lowerArc h x + (1-upperArc h x) := by
  simp only [height,lowerArc,upperArc,max_eq_right hx]
  ring

theorem height_outside {h x : ℝ} (hh : 0 < h) (hx : 1-x^2 ≤ 4*h) :
    height h x = 1 := by
  simp only [height,max_eq_left hx,div_self (show 4*h ≠ 0 by positivity),sub_self,sqrt_zero,sub_zero]

theorem height_le_one (h x : ℝ) : height h x ≤ 1 := sub_le_self _ (sqrt_nonneg _)

theorem height_continuous {h : ℝ} (hh : 0 < h) : Continuous (height h) := by
  have hne (x : ℝ) : max (4*h) (1-x^2) ≠ 0 :=
    (lt_of_lt_of_le (show 0 < 4*h by positivity) (le_max_left _ _)).ne'
  unfold height
  fun_prop (disch := exact hne)

/-- Both arcs exist in the middle strip and the lower one is bounded by
2h/a, with the same distance from the upper arc to the top of the box. -/
theorem middle_arc_bound {a h x : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hh : 0 < h)
    (hcut : 4*h ≤ a) (hx : |x| ≤ 1-a) :
    a ≤ 1-x^2 ∧ lowerArc h x = 1-upperArc h x ∧ lowerArc h x ≤ 2*h/a := by
  have hxs : x^2 ≤ (1-a)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hw : a ≤ 1-x^2 := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha₁)]
  have hw' : 0 < 1-x^2 := ha.trans_le hw
  have hd : 4*h/(1-x^2) ≤ 1 := (div_le_one hw').mpr (hcut.trans hw)
  have hq : 0 ≤ 4*h/(1-x^2) := by positivity
  have hs : 1-4*h/(1-x^2) ≤ sqrt (1-4*h/(1-x^2)) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg hq (sub_nonneg.mpr hd)]
  refine ⟨hw,by unfold lowerArc upperArc; ring,?_⟩
  have hdiv := div_le_div_of_nonneg_left (show 0 ≤ 4*h by positivity) ha hw
  unfold lowerArc
  calc
    _ ≤ (4*h/(1-x^2))/2 := by linarith only [hs]
    _ ≤ (4*h/a)/2 := by gcongr
    _ = _ := by ring

def area (h : ℝ) := ∫ x in (-1:ℝ)..1, height h x

/-- The two end strips have total width 2a. The middle strip has omitted
height at most 4h/a over a horizontal interval of length at most two. -/
theorem area_bound {a h : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hh : 0 < h) (hcut : 4*h ≤ a) :
    area h ≤ 2*a+8*h/a := by
  have hI (c d : ℝ) := (height_continuous hh).intervalIntegrable (μ:=MeasureTheory.volume) c d
  have bound {c d M : ℝ} (hcd : c ≤ d) (hm : ∀ x ∈ Icc c d, height h x ≤ M) :
      (∫ x in c..d, height h x) ≤ (d-c)*M := by
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using
      intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) hcd (hI c d) intervalIntegrable_const hm
  have l := bound (show -1 ≤ -1+a by linarith) (fun x _ => height_le_one h x)
  have r := bound (show 1-a ≤ 1 by linarith) (fun x _ => height_le_one h x)
  have mid := bound (show -1+a ≤ 1-a by linarith) (M:=4*h/a) (fun x hx => by
    obtain ⟨hw,he,hl⟩ := middle_arc_bound ha ha₁ hh hcut (abs_le.mpr ⟨by linarith [hx.1],hx.2⟩)
    rw [height_inside (hcut.trans hw),← he]
    exact (add_le_add hl hl).trans_eq (by ring))
  have e₁ := intervalIntegral.integral_add_adjacent_intervals (hI (-1) (-1+a)) (hI (-1+a) (1-a))
  have e₂ := intervalIntegral.integral_add_adjacent_intervals (hI (-1) (1-a)) (hI (1-a) 1)
  unfold area
  rw [← e₂,← e₁]
  have hn : 0 ≤ 4*h/a := by positivity
  calc
    _ ≤ _ := add_le_add (add_le_add l mid) r
    _ ≤ a + 2*(4*h/a) + a := by
      have hmid := mul_le_mul_of_nonneg_right (show (1-a)-(-1+a) ≤ 2 by linarith) hn
      linarith only [hmid]
    _ = _ := by ring

/-- With the appendix's a₀ and σ, the actual omitted area is at most U. -/
theorem finite_area_bound {h : ℝ} (hh : 0 < h) (hs : h ≤ 9*(sigma:ℝ)) :
    area h ≤ (omittedArea:ℝ) := by
  have ha : (0:ℝ) < (cutoff:ℝ) := Rat.cast_pos.mpr (by decide +kernel)
  have ha₁ : (cutoff:ℝ) ≤ 1 := by exact_mod_cast (show cutoff ≤ 1 by decide +kernel)
  have hc : 4*(9*(sigma:ℝ)) < (cutoff:ℝ) := by exact_mod_cast error_budgets.1
  have hbound := area_bound ha ha₁ hh (show 4*h ≤ (cutoff:ℝ) by linarith)
  apply hbound.trans
  simp only [omittedArea,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat]
  gcongr

/-- The exact rational coefficient majorants give a strict upper bound on
both derivative suprema, including the v derivative of the input slope. -/
theorem finite_derivative_certificate :
    FiniteBox.vBound < 2^301 ∧ FiniteBox.mixedBound < 2^438 ∧
      ∀ (z : ℝ × ℝ) (t : ℝ), |z.1| ≤ 1 → z.2 ∈ Icc (0:ℝ) 1 → t ∈ Icc (6:ℝ) 9 →
        |fderiv ℝ (fun p : ℝ × ℝ => FiniteBox.kernel p.1 p.2 t) z (0,1)| ≤ (FiniteBox.vBound:ℝ) ∧
        |fderiv ℝ (fun p : ℝ × ℝ => FiniteBox.kernelT p.1 p.2 t) z (0,1)| ≤ (FiniteBox.mixedBound:ℝ) := by
  refine ⟨FiniteBox.bound_sizes.1,FiniteBox.bound_sizes.2,?_⟩
  rintro ⟨x,v⟩ t hx hv ht
  rw [FiniteBox.kernel_vertical,FiniteBox.kernelT_vertical]
  have h := FiniteBox.kernel_majorants (v:=v) (t:=t) hx
    (by simpa [abs_of_nonneg hv.1] using hv.2)
    (by simpa [abs_of_nonneg (show 0 ≤ t by linarith [ht.1])] using ht.2)
  exact ⟨h.2.1,h.2.2.2⟩

end QuarticProbe.OmittedStrips
