module

public import Probe.ContourEdges
public import Probe.FiniteTransfer

/-! The residue integral of the original degree-78 pencil equals the certified
quadratic trace, including ordinary derivatives at all bracket endpoints. -/

@[expose] public section

namespace QuarticProbe.FiniteTrace

open Complex Polynomial PinchedContour

/-- The finite pencil as an actual polynomial in the complex contour variable. -/
noncomputable def pencilPoly (t : ℝ) : Polynomial ℂ :=
  (X ^ 2 - C (10 * (1/4)) * X + C (4 * (1/4) ^ 2)) -
    C (t : ℂ) * (X ^ 2 - C (1/4) * X + C ((1/4)^2))

theorem eval_pencilPoly (t : ℝ) (w : ℂ) : (pencilPoly t).eval w = pencil t w := by
  simp [pencilPoly, pencil]

private theorem pencilPoly_factorization (t : ℝ) (ht : 11 / 2 < t) :
    pencilPoly t = C (1 - (t : ℂ)) * (X - C (rootPlus t)) * (X - C (rootMinus t)) := by
  apply Polynomial.funext
  intro w
  simpa only [eval_pencilPoly, eval_mul, eval_sub, eval_X, eval_C] using pencil_factorization_of_gt t ht w

theorem pencilPoly_derivative_ne (t : ℝ) (ht : 11 / 2 < t) (z : ℂ)
    (hz : (pencilPoly t).eval z = 0) : (pencilPoly t).derivative.eval z ≠ 0 := by
  have hcoef : 1 - (t : ℂ) ≠ 0 := by
    have hh : (1 : ℝ) - t ≠ 0 := by linarith
    exact_mod_cast hh
  have hne := roots_distinct_of_gt t ht
  rw [eval_pencilPoly, pencil_eq_zero_iff_of_gt t ht] at hz
  rcases hz with rfl | rfl <;>
    simp [pencilPoly_factorization t ht, derivative_mul,
      hcoef, sub_ne_zero.mpr hne, sub_ne_zero.mpr hne.symm]

/-- The full complex residue identity holds for any natural weight, on the
actual segment–parabola contour and at every parameter of the finite window. -/
theorem finite_complexMoment_open (t : ℝ) (ht : t ∈ Set.Ioo (11 / 2 : ℝ) 10) (d : ℕ) :
    complexMoment (pencilPoly t) d = 2 * (Real.pi : ℂ) * I * (rootPlus t^d + rootMinus t^d) := by
  classical
  let S : Finset ℂ := {rootPlus t, rootMinus t}
  have hm (z : ℂ) : (pencilPoly t).eval z = 0 ↔ z ∈ S := by
    simp [S, eval_pencilPoly, pencil_eq_zero_iff_of_gt t ht.1]
  have hloc (z : ℂ) (hz : z ∈ S) := pencil_root_inside t ht z
    ((eval_pencilPoly _ _).symm ▸ (hm z).2 hz)
  have hb (z : ℂ) (hz : z ∈ S) : |z.im| < 1 ∧ z.re ≠ 0 ∧ z.im^2 - 1 < z.re :=
    ⟨(hloc z hz).2.1, (hloc z hz).2.2.2.ne, (hloc z hz).2.2.1⟩
  have hfilter : S.filter (fun z => z.re < 0) = S := by
    apply Finset.filter_true_of_mem
    exact fun z hz => (hloc z hz).2.2.2
  rw [complexMoment_eq_sum _ _ _ hm (fun z hz => pencilPoly_derivative_ne t ht.1 z ((hm z).2 hz))
    hb, hfilter]
  simp [S, roots_distinct_of_gt t ht.1]

theorem finite_complexMoment (t : ℝ) (ht : t ∈ Set.Icc (6 : ℝ) 9) (d : ℕ) :
    complexMoment (pencilPoly t) d = 2 * (Real.pi : ℂ) * I * (rootPlus t^d + rootMinus t^d) :=
  finite_complexMoment_open t (closedWindow_subset_open ht) d

noncomputable def boundaryMoment (t : ℝ) : ℝ := (complexMoment (pencilPoly t) 12).im

/-- Equation (moment) specializes to the twelfth-power trace used in Proposition A.1. -/
theorem finite_moment_eq_trace (t : ℝ) (ht : t ∈ Set.Icc (6 : ℝ) 9) :
    (complexMoment (pencilPoly t) 12).im = 2 * Real.pi * rootTrace t := by
  rw [finite_complexMoment t ht, rootTrace]
  simp [Complex.mul_im]

/-- The two functions agree on a full neighborhood of every point of [6,9]. -/
theorem boundaryMoment_eventuallyEq (t : ℝ) (ht : t ∈ Set.Icc (6 : ℝ) 9) :
    boundaryMoment =ᶠ[nhds t] (fun x => 2 * Real.pi * rootTrace x) := by
  have hO := closedWindow_subset_open ht
  filter_upwards [Ioo_mem_nhds hO.1 hO.2] with u hu
  rw [boundaryMoment, finite_complexMoment_open u hu, rootTrace]
  simp [Complex.mul_im]

theorem boundaryMoment_deriv (t : ℝ) (ht : t ∈ Set.Icc (6 : ℝ) 9) :
    deriv boundaryMoment t = 2 * Real.pi * deriv rootTrace t := by
  rw [(boundaryMoment_eventuallyEq t ht).deriv_eq, deriv_const_mul_field]

/-- The finite pencil clears the parametrized contour at every time. -/
theorem pencilPoly_ne_on_contour (t : ℝ) (ht : t ∈ Set.Icc (6:ℝ) 9)
    (s : ℝ) (hs : s ∈ Set.uIcc (0:ℝ) 4) : (pencilPoly t).eval (contour s) ≠ 0 := by
  intro hzero
  obtain ⟨_, _, hi, hl, hr⟩ := pencil_root_location t ht (contour s)
    ((eval_pencilPoly _ _).symm ▸ hzero)
  exact deformation_avoids hi hr.ne hl (s := 1) (by norm_num) hs rfl

/-- The segment runs upwards and the parabola downwards, with the two x-tangents
in the original edge data. This is the unregularized boundary value for transfer. -/
theorem finite_edge_moment (t : ℝ) (ht : t ∈ Set.Icc (6:ℝ) 9) :
    ((∫ x in (-1:ℝ)..1, I * weightedLogDeriv (pencilPoly t) 12 (lowerEdge x)) -
      (∫ x in (-1:ℝ)..1, (2 * (x:ℂ) + I) *
        weightedLogDeriv (pencilPoly t) 12 (upperEdge x))).im = 2 * Real.pi * rootTrace t := by
  rw [← complexMoment_two_edges _ _ (pencilPoly_ne_on_contour t ht)]
  exact finite_moment_eq_trace t ht

private theorem bracketSet_subset_window : bracketSet ⊆ Set.Icc (6:ℝ) 9 := by
  intro t ht
  rcases ht with (h | h) | h <;> constructor <;> linarith [h.1,h.2]

theorem boundaryMoment_three_simple_zeros :
    UniqueSimpleZero boundaryMoment 6 (49/8) ∧
    UniqueSimpleZero boundaryMoment (27/4) (55/8) ∧
    UniqueSimpleZero boundaryMoment (67/8) (17/2) := by
  have hm : (0 : ℝ) < (margin : ℝ) := by norm_num [margin]
  apply three_simple_zeros_of_transfer
  · intro t ht
    have hO := closedWindow_subset_open (bracketSet_subset_window ht)
    exact (((rootTrace_hasDerivAt t hO.1).const_mul (2*Real.pi)).congr_of_eventuallyEq
      (boundaryMoment_eventuallyEq t (bracketSet_subset_window ht))).continuousAt.continuousWithinAt
  · intro t ht
    rw [(boundaryMoment_eventuallyEq t (bracketSet_subset_window ht)).eq_of_nhds]
    simpa using hm
  · intro t ht
    rw [boundaryMoment_deriv t (bracketSet_subset_window ht)]
    simpa using hm

/-- The physical transfer in Proposition A.1 can now compare directly with the
actual boundary contour integral and its ordinary derivative throughout the brackets. -/
theorem three_simple_zeros_of_boundary_errors {F : ℝ → ℝ}
    (hc : ContinuousOn F bracketSet)
    (e₀ : ∀ x ∈ bracketSet, |F x - boundaryMoment x| < (margin : ℝ))
    (e₁ : ∀ x ∈ bracketSet, |deriv F x - deriv boundaryMoment x| < (margin : ℝ)) :
    UniqueSimpleZero F 6 (49/8) ∧ UniqueSimpleZero F (27/4) (55/8) ∧
      UniqueSimpleZero F (67/8) (17/2) := by
  apply three_simple_zeros_of_transfer hc
  · intro t ht
    simpa only [(boundaryMoment_eventuallyEq t (bracketSet_subset_window ht)).eq_of_nhds]
      using e₀ t ht
  · intro t ht
    simpa only [boundaryMoment_deriv t (bracketSet_subset_window ht)] using e₁ t ht

end QuarticProbe.FiniteTrace
