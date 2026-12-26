module

public import LeanCert.Engine.Algebra.QPolyBernstein

@[expose] public section

namespace QuarticProbe

open LeanCert.Core LeanCert.Engine

/-- The negative of the limiting quadratic discriminant on the active window. -/
def negDiscriminant : QPoly :=
  (QPoly.constant (-84)).add ((QPoly.constant 3).mul (QPoly.X.mul QPoly.X))

theorem active_discriminant_negative (x : ℝ) (hx : x ∈ Set.Icc (6 : ℝ) 9) :
    84 - 3 * x ^ 2 < 0 := by
  let box : IntervalRat := ⟨6, 9, by decide⟩
  have hc : QPoly.bernsteinCheck .strictLower negDiscriminant 0 box 0 = true := by decide +kernel
  have hx' : x ∈ box := by simpa [IntervalRat.mem_def, box] using hx
  have h := QPoly.lt_aeval_of_bernsteinCheck hc x hx'
  simp [negDiscriminant, QPoly.toPoly_add, QPoly.toPoly_mul,
    QPoly.toPoly_constant, QPoly.toPoly_X] at h
  nlinarith

end QuarticProbe
