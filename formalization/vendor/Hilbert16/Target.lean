/- From AscendFoam/hilbert16-power-lower-bound-lean, lean/Hilbert16/Target.lean
   Apache-2.0. Modified for Lean 4.36 and public module visibility.
   See formalization/companion/LICENSE.upstream and REUSE.md. -/
module

public import QuarticHilbert.Definitions
public import Mathlib

@[expose] public section

noncomputable section

namespace Hilbert16Target

-- See QuarticHilbert.Definitions for Plane.
-- See QuarticHilbert.Definitions for PolynomialVectorField.

-- See QuarticHilbert.Definitions for fieldValue.

-- See QuarticHilbert.Definitions for divergence.

-- See QuarticHilbert.Definitions for PeriodicSolution.

-- See QuarticHilbert.Definitions for PeriodicOrbit.

-- See QuarticHilbert.Definitions for IsolatedOrbit.

-- See QuarticHilbert.Definitions for HyperbolicLimitCycle.

/-- 2.221004, expressed exactly as a rational real exponent. -/
def exponent : ℝ := (555251 : ℝ) / 250000

/-- Finite witnesses for the asymptotic Hilbert-number lower bound. -/
def MainClaim : Prop :=
  ∃ (c : ℝ) (D₀ : ℕ), 0 < c ∧ ∀ D : ℕ, D₀ ≤ D →
    ∃ (X : PolynomialVectorField) (k : ℕ) (O : Fin k → Set Plane),
      (∀ i, (X i).totalDegree ≤ D) ∧
      c * (D : ℝ) ^ exponent ≤ (k : ℝ) ∧
      Function.Injective O ∧ ∀ j, HyperbolicLimitCycle X (O j)

end Hilbert16Target
