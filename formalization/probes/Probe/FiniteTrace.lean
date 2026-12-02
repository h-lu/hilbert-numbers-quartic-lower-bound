module

public import LeanCert.Engine.Algebra.QPolyBernstein

/-! Rational power-sum recurrence and Bernstein tests from Proposition A.1.
The analytic identification with the contour moment is a separate obligation. -/

@[expose] public section

namespace QuarticProbe.FiniteTrace

open LeanCert.Core LeanCert.Engine

/-- Ascending coefficients of t - 1, (t - 10)/4 and -(t - 4)(t - 1)/16. -/
def base : QPoly := ⟨#[-1, 1]⟩
def rootSum : QPoly := ⟨#[-5/2, 1/4]⟩
def negRootProduct : QPoly := ⟨#[-1/4, 5/16, -1/16]⟩

/-- The pair (gₖ,gₖ₊₁) of consecutive polynomial trace numerators. -/
def tracePair : ℕ → QPoly × QPoly
  | 0 => (QPoly.constant 2, rootSum)
  | k + 1 =>
    let (a, b) := tracePair k
    (b, ((rootSum.mul b).add (negRootProduct.mul a)).trim)

def traceValue (t : ℚ) : ℚ := (tracePair 12).1.evalRat t / (t - 1) ^ 12

def margin : ℚ := (1 / 2) ^ 40

theorem endpoint_margins :
    margin < -traceValue 6 ∧ margin < traceValue (49/8) ∧
    margin < traceValue (27/4) ∧ margin < -traceValue (55/8) ∧
    margin < -traceValue (67/8) ∧ margin < traceValue (17/2) := by
  decide +kernel

def basePower : ℕ → QPoly
  | 0 => QPoly.constant 1
  | k + 1 => ((basePower k).mul base).trim

/-- ξ ((t-1)g'₁₂ - 12g₁₂) - 2⁻⁴⁰ (t-1)¹³. -/
def slopeMargin (direction : ℚ) : QPoly :=
  let g := (tracePair 12).1
  let numerator := (base.mul g.derivative).add ((QPoly.constant (-12)).mul g)
  ((QPoly.constant direction).mul numerator).add ((QPoly.constant (-margin)).mul (basePower 13))

def positiveOn (p : QPoly) (lo hi : ℚ) : Prop :=
  ∀ x ∈ Set.Icc (lo : ℝ) (hi : ℝ), 0 < Polynomial.aeval x p.toPoly

private theorem positiveOn_of_check (p : QPoly) (lo hi : ℚ) (hle : lo ≤ hi)
    (hc : QPoly.bernsteinCheck .strictLower p 0 ⟨lo, hi, hle⟩ 0 = true) :
    positiveOn p lo hi := by
  intro x hx
  simpa only [Rat.cast_zero] using QPoly.lt_aeval_of_bernsteinCheck hc x hx

theorem slope_margins :
    positiveOn (slopeMargin 1) 6 (49/8) ∧
    positiveOn (slopeMargin (-1)) (27/4) (55/8) ∧
    positiveOn (slopeMargin 1) (67/8) (17/2) := by
  refine ⟨positiveOn_of_check _ _ _ (by norm_num) ?_,
    positiveOn_of_check _ _ _ (by norm_num) ?_, positiveOn_of_check _ _ _ (by norm_num) ?_⟩
  all_goals decide +kernel

end QuarticProbe.FiniteTrace
