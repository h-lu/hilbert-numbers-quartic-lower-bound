module

public import Probe.Certificate
public import Probe.FiniteTrace
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-! The two roots of the explicit degree-78 pencil, their twelfth power sum,
and the three simple trace zeros from Proposition A.1. -/

@[expose] public section

namespace QuarticProbe.FiniteTrace

open LeanCert.Engine

noncomputable def realTrace (t : ℝ) :=
  Polynomial.aeval t (tracePair 12).1.toPoly / (t - 1) ^ 12

private theorem eval_base (x : ℝ) : Polynomial.aeval x base.toPoly = x - 1 := by
  norm_num [base, QPoly.toPoly, QPoly.listToPoly]
  ring

private theorem eval_rootSum (x : ℝ) :
    Polynomial.aeval x rootSum.toPoly = (x - 10) / 4 := by
  norm_num [rootSum, QPoly.toPoly, QPoly.listToPoly]
  ring

private theorem eval_negRootProduct (x : ℝ) :
    Polynomial.aeval x negRootProduct.toPoly = -((x - 4) * (x - 1) / 16) := by
  norm_num [negRootProduct, QPoly.toPoly, QPoly.listToPoly]
  ring

private theorem eval_basePower (x : ℝ) (k : ℕ) :
    Polynomial.aeval x (basePower k).toPoly = (x - 1) ^ k := by
  induction k with
  | zero => simp [basePower]
  | succ k ih =>
      simp only [basePower, QPoly.toPoly_trim, QPoly.toPoly_mul, map_mul, ih, eval_base, pow_succ]

/-- The scaled roots (t−1) z₊ and (t−1) z₋. -/
noncomputable def scaledPlus (t : ℝ) : ℂ :=
  ⟨(t - 10) / 8, Real.sqrt (3 * t ^ 2 - 84) / 8⟩

noncomputable def scaledMinus (t : ℝ) : ℂ :=
  ⟨(t - 10) / 8, -(Real.sqrt (3 * t ^ 2 - 84) / 8)⟩

noncomputable def rootPlus (t : ℝ) : ℂ := scaledPlus t / ((t - 1 : ℝ) : ℂ)
noncomputable def rootMinus (t : ℝ) : ℂ := scaledMinus t / ((t - 1 : ℝ) : ℂ)

/-- A−tB for one scale r=1/4. -/
noncomputable def pencil (t : ℝ) (w : ℂ) : ℂ :=
  (w ^ 2 - 10 * (1/4) * w + 4 * (1/4) ^ 2) -
    (t : ℂ) * (w ^ 2 - (1/4) * w + (1/4) ^ 2)

private theorem scaled_sum (t : ℝ) :
    scaledPlus t + scaledMinus t = (((t - 10) / 4 : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [scaledPlus, scaledMinus]
    ring
  · simp [scaledPlus, scaledMinus]

private theorem scaled_product (t : ℝ) (ht : 11 / 2 < t) :
    scaledPlus t * scaledMinus t = (((t - 4) * (t - 1) / 16 : ℝ) : ℂ) := by
  have hs := Real.sq_sqrt (show 0 ≤ 3 * t ^ 2 - 84 by nlinarith [sq_nonneg (t - 11 / 2)])
  apply Complex.ext
  · simp [scaledPlus, scaledMinus, Complex.mul_re]
    nlinarith
  · simp [scaledPlus, scaledMinus, Complex.mul_im]
    ring

/-- Factorization certifies exhaustiveness of the two displayed roots. -/
theorem pencil_factorization_of_gt (t : ℝ) (ht : 11 / 2 < t) (w : ℂ) :
    pencil t w = (1 - t) * (w - rootPlus t) * (w - rootMinus t) := by
  have hne : ((t : ℂ) - 1) ≠ 0 := by
    have : t - 1 ≠ 0 := by linarith
    exact_mod_cast this
  have hsum := scaled_sum t
  have hprod := scaled_product t ht
  push_cast at hsum hprod
  unfold rootPlus rootMinus
  push_cast
  symm
  calc
    _ = (1 - (t : ℂ)) * (w^2 - ((scaledPlus t + scaledMinus t) / (t - 1)) * w +
        (scaledPlus t * scaledMinus t) / (t - 1)^2) := by field_simp; ring
    _ = _ := by rw [hsum, hprod]; unfold pencil; field_simp; ring

theorem pencil_eq_zero_iff_of_gt (t : ℝ) (ht : 11 / 2 < t) (w : ℂ) :
    pencil t w = 0 ↔ w = rootPlus t ∨ w = rootMinus t := by
  have hne : (1 - (t : ℂ)) ≠ 0 := by
    have : (1 : ℝ) - t ≠ 0 := by linarith
    exact_mod_cast this
  simp [pencil_factorization_of_gt t ht, hne, mul_eq_zero, sub_eq_zero]

theorem roots_distinct_of_gt (t : ℝ) (ht : 11 / 2 < t) :
    rootPlus t ≠ rootMinus t := by
  have hpos : 0 < Real.sqrt (3 * t^2 - 84) :=
    Real.sqrt_pos.2 (by nlinarith [sq_nonneg (t - 11/2)])
  have hden : 0 < t - 1 := by linarith
  intro heq
  have him := congrArg Complex.im heq
  simp only [rootPlus, rootMinus, Complex.div_ofReal_im, scaledPlus, scaledMinus] at him
  have : Real.sqrt (3 * t^2 - 84) / 8 / (t - 1) =
      -(Real.sqrt (3 * t^2 - 84) / 8 / (t - 1)) := by simpa only [neg_div] using him
  linarith [div_pos (div_pos hpos (by norm_num : (0 : ℝ) < 8)) hden]

theorem root_coordinates (t : ℝ) (ht : 11 / 2 < t) (w : ℂ) (hw : pencil t w = 0) :
    w.re = (t - 10) / 8 / (t - 1) ∧ Complex.normSq w = (t - 4) / (16 * (t - 1)) := by
  have hden : 0 < t - 1 := by linarith
  have hsq := Real.sq_sqrt (show 0 ≤ 3 * t ^ 2 - 84 by nlinarith [sq_nonneg (t - 11/2)])
  have hsp : Complex.normSq (scaledPlus t) = (t - 4) * (t - 1) / 16 := by
    rw [Complex.normSq_apply]
    change ((t - 10) / 8) * ((t - 10) / 8) +
      (Real.sqrt (3 * t^2 - 84) / 8) * (Real.sqrt (3 * t^2 - 84) / 8) = _
    nlinarith
  have hsm : Complex.normSq (scaledMinus t) = Complex.normSq (scaledPlus t) := by
    simp [Complex.normSq_apply, scaledPlus, scaledMinus]
  rcases (pencil_eq_zero_iff_of_gt t ht w).1 hw with rfl | rfl <;> constructor
  · rw [rootPlus, Complex.div_ofReal_re]; rfl
  · rw [rootPlus, Complex.normSq_div, Complex.normSq_ofReal, hsp]
    field_simp
  · rw [rootMinus, Complex.div_ofReal_re]; rfl
  · rw [rootMinus, Complex.normSq_div, Complex.normSq_ofReal, hsm, hsp]
    field_simp

theorem closedWindow_subset_open : Set.Icc (6:ℝ) 9 ⊆ Set.Ioo (11/2) 10 :=
  fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem pencil_factorization (t : ℝ) (ht : t ∈ Set.Icc (6 : ℝ) 9) (w : ℂ) :
    pencil t w = (1 - t) * (w - rootPlus t) * (w - rootMinus t) :=
  pencil_factorization_of_gt t (closedWindow_subset_open ht).1 w

theorem pencil_eq_zero_iff (t : ℝ) (ht : t ∈ Set.Icc (6 : ℝ) 9) (w : ℂ) :
    pencil t w = 0 ↔ w = rootPlus t ∨ w = rootMinus t :=
  pencil_eq_zero_iff_of_gt t (closedWindow_subset_open ht).1 w

theorem roots_distinct (t : ℝ) (ht : t ∈ Set.Icc (6 : ℝ) 9) :
    rootPlus t ≠ rootMinus t := roots_distinct_of_gt t (closedWindow_subset_open ht).1

/-- Strict containment persists on an open neighborhood of the entire window.
This gives ordinary two-sided input derivatives at its endpoints. -/
theorem pencil_root_inside (t : ℝ) (ht : t ∈ Set.Ioo (11/2 : ℝ) 10) (w : ℂ)
    (hw : pencil t w = 0) :
    Complex.normSq w < 1/16 ∧ |w.im| < 1 ∧ w.im^2 - 1 < w.re ∧ w.re < 0 := by
  have parts := root_coordinates t ht.1 w hw
  have hden : 0 < t - 1 := by linarith [ht.1]
  have hre : w.re < 0 := by
    rw [parts.1]
    exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith [ht.2]) (by norm_num)) hden
  have hnorm : Complex.normSq w < 1/16 := by
    rw [parts.2, div_lt_iff₀ (by positivity)]; linarith
  have hcon := hnorm
  rw [Complex.normSq_apply] at hcon
  have habs : |w.im| < 1 := abs_lt.mpr ⟨by nlinarith [sq_nonneg w.re, sq_nonneg (w.im+1)],
    by nlinarith [sq_nonneg w.re, sq_nonneg (w.im-1)]⟩
  have hl : -1/4 < w.re := by nlinarith [sq_nonneg w.im, sq_nonneg (w.re+1/4)]
  exact ⟨hnorm, habs, by nlinarith [sq_nonneg w.re], hre⟩

/-- The appendix's real-part separation and squared-norm bound on [6,9]. -/
theorem pencil_root_location (t : ℝ) (ht : t ∈ Set.Icc (6 : ℝ) 9) (w : ℂ)
    (hw : pencil t w = 0) :
    w.re ≤ -1/64 ∧ Complex.normSq w < 1/16 ∧
      |w.im| < 1 ∧ w.im ^ 2 - 1 < w.re ∧ w.re < 0 := by
  have hO := closedWindow_subset_open ht
  refine ⟨?_, pencil_root_inside t hO w hw⟩
  rw [(root_coordinates t hO.1 w hw).1, div_le_iff₀ (show 0 < t - 1 by linarith [ht.1])]
  linarith [ht.2]

/-- The whole rational-array recurrence evaluated at t is the scaled power sum. -/
theorem scaled_power_sum (t : ℝ) (ht : 11 / 2 < t) (k : ℕ) :
    ((Polynomial.aeval t (tracePair k).1.toPoly : ℝ) : ℂ) =
      scaledPlus t ^ k + scaledMinus t ^ k := by
  suffices hp : ((Polynomial.aeval t (tracePair k).1.toPoly : ℝ) : ℂ) =
      scaledPlus t ^ k + scaledMinus t ^ k ∧
      ((Polynomial.aeval t (tracePair k).2.toPoly : ℝ) : ℂ) =
      scaledPlus t ^ (k+1) + scaledMinus t ^ (k+1) from hp.1
  induction k with
  | zero =>
    constructor
    · norm_num [tracePair]
    · simpa only [tracePair, eval_rootSum, zero_add, pow_one] using (scaled_sum t).symm
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    simp only [tracePair, QPoly.toPoly_trim, QPoly.toPoly_add, QPoly.toPoly_mul,
      map_add, map_mul, eval_rootSum, eval_negRootProduct, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_neg, ih.1, ih.2, ← scaled_sum t, ← scaled_product t ht]
    ring

/-- At every real input in the full window the certified rational trace is
the sum of the twelfth powers of the two specified roots. -/
theorem realTrace_eq_power_sum (t : ℝ) (ht : 11 / 2 < t) :
    ((realTrace t : ℝ) : ℂ) = rootPlus t ^ 12 + rootMinus t ^ 12 := by
  simp only [realTrace, rootPlus, rootMinus, Complex.ofReal_div, Complex.ofReal_pow,
    scaled_power_sum t ht, div_pow, add_div]

theorem realTrace_hasDerivAt (t : ℝ) (ht : t ≠ 1) :
    HasDerivAt realTrace
      (((t - 1) * Polynomial.aeval t (tracePair 12).1.toPoly.derivative -
        12 * Polynomial.aeval t (tracePair 12).1.toPoly) / (t - 1) ^ 13) t := by
  have hn : t - 1 ≠ 0 := sub_ne_zero.mpr ht
  have hbase : HasDerivAt (fun x : ℝ => x - 1) 1 t := (hasDerivAt_id t).sub_const 1
  convert ((tracePair 12).1.toPoly.hasDerivAt_aeval t).div (hbase.pow 12) (pow_ne_zero _ hn) using 1
  · rfl
  · simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, mul_one]
    field_simp

private theorem eval_slopeMargin (t : ℝ) (s : ℚ) :
    Polynomial.aeval t (slopeMargin s).toPoly =
      (s : ℝ) * ((t - 1) * Polynomial.aeval t (tracePair 12).1.toPoly.derivative -
        12 * Polynomial.aeval t (tracePair 12).1.toPoly) - (margin : ℝ) * (t - 1)^13 := by
  simp [slopeMargin, QPoly.toPoly_mul, QPoly.toPoly_add, QPoly.toPoly_derivative,
    eval_base, eval_basePower]
  ring

theorem realTrace_rat (q : ℚ) : realTrace (q : ℝ) = (traceValue q : ℝ) := by
  simp only [realTrace, traceValue, Rat.cast_div, Rat.cast_pow, Rat.cast_sub, Rat.cast_one,
    QPoly.cast_evalRat, QPoly.eval_toExpr]


/-- The trace as an actual complex root power sum followed by real part. -/
noncomputable def rootTrace (t : ℝ) : ℝ := (rootPlus t ^ 12 + rootMinus t ^ 12).re

private theorem rootTrace_eventuallyEq (t : ℝ) (ht : 11 / 2 < t) :
    rootTrace =ᶠ[nhds t] realTrace := by
  filter_upwards [lt_mem_nhds ht] with u hu
  simpa only [rootTrace, Complex.ofReal_re] using
    (congrArg Complex.re (realTrace_eq_power_sum u hu)).symm

/-- Signed value and derivative margins of the appendix. -/
structure SignedBracket (f : ℝ → ℝ) (a b d : ℝ) : Prop where
  left : (margin : ℝ) < -(d * f a)
  right : (margin : ℝ) < d * f b
  slope : ∀ x ∈ Set.Icc a b, (margin : ℝ) < d * deriv f x

private theorem signed_of_certificate {a b d : ℚ} (ha : (11/2 : ℚ) < a) (hab : a ≤ b)
    (hl : margin < -(d * traceValue a)) (hr : margin < d * traceValue b)
    (hs : positiveOn (slopeMargin d) a b) :
    SignedBracket rootTrace (a : ℝ) (b : ℝ) (d : ℝ) := by
  have hara : (11/2 : ℝ) < (a : ℝ) := by
    have hh : ((11/2 : ℚ) : ℝ) < (a : ℝ) := by exact_mod_cast ha
    norm_num at hh ⊢
    exact hh
  have habr : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  constructor
  · rw [(rootTrace_eventuallyEq _ hara).eq_of_nhds, realTrace_rat]
    exact_mod_cast hl
  · rw [(rootTrace_eventuallyEq _ (lt_of_lt_of_le hara habr)).eq_of_nhds, realTrace_rat]
    exact_mod_cast hr
  · intro x hx
    have hx' := lt_of_lt_of_le hara hx.1
    have hden : 0 < x - 1 := by linarith
    have hp := hs x hx
    rw [eval_slopeMargin] at hp
    rw [(rootTrace_eventuallyEq x hx').deriv_eq,
      (realTrace_hasDerivAt x (by linarith)).deriv, ← mul_div_assoc]
    apply (lt_div_iff₀ (pow_pos hden 13)).2
    linarith

theorem rootTrace_hasDerivAt (t : ℝ) (ht : 11/2 < t) :
    HasDerivAt rootTrace (deriv realTrace t) t :=
  (realTrace_hasDerivAt t (by linarith)).differentiableAt.hasDerivAt.congr_of_eventuallyEq
    (rootTrace_eventuallyEq t ht)

theorem rootTrace_signed_brackets :
    SignedBracket rootTrace 6 (49/8) 1 ∧
    SignedBracket rootTrace (27/4) (55/8) (-1) ∧
    SignedBracket rootTrace (67/8) (17/2) 1 := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := endpoint_margins
  obtain ⟨s₁, s₂, s₃⟩ := slope_margins
  refine ⟨?_, ?_, ?_⟩
  · convert signed_of_certificate (by norm_num) (by norm_num) (by simpa using e₁)
        (by simpa using e₂) s₁ using 1 <;> norm_num
  · convert signed_of_certificate (by norm_num) (by norm_num) (by simpa using e₃)
        (by simpa using e₄) s₂ using 1 <;> norm_num
  · convert signed_of_certificate (by norm_num) (by norm_num) (by simpa using e₅)
        (by simpa using e₆) s₃ using 1 <;> norm_num

/-- A simple interior zero with uniqueness on the entire closed bracket. -/
def UniqueSimpleZero (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ x ∈ Set.Ioo a b, f x = 0 ∧ deriv f x ≠ 0 ∧
    ∀ y ∈ Set.Icc a b, f y = 0 → y = x

theorem SignedBracket.uniqueSimpleZero {f : ℝ → ℝ} {a b d : ℝ}
    (h : SignedBracket f a b d) (hab : a ≤ b) (hc : ContinuousOn f (Set.Icc a b)) :
    UniqueSimpleZero f a b := by
  have hm : (0 : ℝ) < (margin : ℝ) := by norm_num [margin]
  have hstart := hm.trans h.left
  have hstop := hm.trans h.right
  have hd : d ≠ 0 := by rintro rfl; simp at hstop
  have hcont : ContinuousOn (fun x => d * f x) (Set.Icc a b) := continuousOn_const.mul hc
  have hmono : StrictMonoOn (fun x => d * f x) (Set.Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hcont fun x hx => by
      rw [deriv_const_mul_field]
      exact hm.trans (h.slope x (interior_subset hx))
  obtain ⟨x, hx, heq⟩ := intermediate_value_Ioo hab hcont
    (show (0 : ℝ) ∈ Set.Ioo (d * f a) (d * f b) from ⟨by linarith, hstop⟩)
  have hz : f x = 0 := (mul_eq_zero.mp heq).resolve_left hd
  refine ⟨x, hx, hz, ?_, ?_⟩
  · intro hd0
    have hs := hm.trans (h.slope x (Set.Ioo_subset_Icc_self hx))
    simp [hd0] at hs
  · intro y hy hy0
    exact hmono.injOn hy (Set.Ioo_subset_Icc_self hx) (by simp [hy0, hz])

private theorem rootTrace_continuousOn {a b : ℝ} (ha : 11 / 2 < a) :
    ContinuousOn rootTrace (Set.Icc a b) := by
  intro x hx
  have hlt := lt_of_lt_of_le ha hx.1
  have hder := (realTrace_hasDerivAt x (by linarith)).congr_of_eventuallyEq
    (rootTrace_eventuallyEq x hlt)
  exact hder.continuousAt.continuousWithinAt

/-- Three independently located simple zeros of the actual sum of root powers. -/
theorem rootTrace_three_simple_zeros :
    UniqueSimpleZero rootTrace 6 (49/8) ∧
    UniqueSimpleZero rootTrace (27/4) (55/8) ∧
    UniqueSimpleZero rootTrace (67/8) (17/2) := by
  obtain ⟨h₁, h₂, h₃⟩ := rootTrace_signed_brackets
  exact ⟨h₁.uniqueSimpleZero (by norm_num) (rootTrace_continuousOn (by norm_num)),
    h₂.uniqueSimpleZero (by norm_num) (rootTrace_continuousOn (by norm_num)),
    h₃.uniqueSimpleZero (by norm_num) (rootTrace_continuousOn (by norm_num))⟩

end QuarticProbe.FiniteTrace
