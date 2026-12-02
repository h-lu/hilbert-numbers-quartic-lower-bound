module

public import Probe.PinchedContour

/-! The oriented weighted logarithmic-derivative identity for the pencil's
simple-root configurations. -/

@[expose] public section

namespace QuarticProbe.PinchedContour

open Complex TauCeti TauCeti.Contour Set

noncomputable def weightedLogDeriv (p : Polynomial ℂ) (d : ℕ) (w : ℂ) : ℂ :=
  w ^ d * p.derivative.eval w / p.eval w

noncomputable def complexMoment (p : Polynomial ℂ) (d : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..4, deriv contour t • weightedLogDeriv p d (contour t)

/-- Every root is simple, clears the vertical segment and lies strictly to
the right of the parabola at its height. Exactly the left-half-plane roots
are counted, with their actual complex weights. -/
theorem complexMoment_eq_sum (p : Polynomial ℂ) (d : ℕ) (roots : Finset ℂ)
    (hroots : ∀ z, p.eval z = 0 ↔ z ∈ roots)
    (hsimple : ∀ z ∈ roots, p.derivative.eval z ≠ 0)
    (hloc : ∀ z ∈ roots, |z.im| < 1 ∧ z.re ≠ 0 ∧ z.im^2 - 1 < z.re) :
    complexMoment p d = 2 * (Real.pi : ℂ) * I *
      ∑ z ∈ roots with z.re < 0, z ^ d := by
  classical
  have hnum (z : ℂ) : AnalyticAt ℂ (fun w : ℂ => w^d * p.derivative.eval w) z :=
    (analyticAt_id.pow d).mul (p.derivative.differentiable.analyticAt z)
  have hden (z : ℂ) : AnalyticAt ℂ p.eval z := p.differentiable.analyticAt z
  have hdiff : DifferentiableOn ℂ (weightedLogDeriv p d) (univ \ (roots : Set ℂ)) := by
    intro z hz
    exact ((hnum z).differentiableAt.div (hden z).differentiableAt
      (fun heq => hz.2 ((hroots z).1 heq))).differentiableWithinAt
  have hmero (z : ℂ) : MeromorphicAt (weightedLogDeriv p d) z :=
    (hnum z).meromorphicAt.div (hden z).meromorphicAt
  have hoff : ∀ t ∈ uIcc (0 : ℝ) 4, contour t ∉ (roots : Set ℂ) := by
    intro t ht hz
    obtain ⟨hi, hr, hl⟩ := hloc (contour t) hz
    exact deformation_avoids hi hr hl (s := 1) (by norm_num) ht rfl
  have hnull : TauCeti.Contour.IsNullHomologous contour 0 4 univ := by
    rw [isNullHomologous_iff]
    exact fun z hz => (hz (mem_univ z)).elim
  rw [complexMoment, classicalResidueTheorem_nullHomologous (γ := contour) isOpen_univ hdiff
    (fun z _ _ => hmero z) (deformation_piecewiseC1 1) (fun z _ => mem_univ _)
    (deformation_closed 1) hoff hnull, Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨hi, hr, hl⟩ := hloc z hz
  by_cases hleft : z.re < 0
  · rw [ite_eq_left hleft, winding_inside hi hleft hl, one_mul]
    exact QuarticProbe.weighted_residue_at_simple_root p d z ((hroots z).2 hz) (hsimple z hz)
  · rw [ite_eq_right hleft, winding_right hi (lt_of_le_of_ne (le_of_not_gt hleft) (Ne.symm hr)), zero_mul]

end QuarticProbe.PinchedContour
