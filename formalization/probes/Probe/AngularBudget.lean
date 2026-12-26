module

public import Probe.FiniteTransfer
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Numerical margins for angular energy estimates in the finite certificate. -/

@[expose] public section

namespace QuarticProbe.FiniteTrace.Dyadic

def sqrtSigma : ℚ := (1/2)^1024

theorem sqrt_sigma_sq : sigma = sqrtSigma^2 := by decide +kernel

/-- Bound the energy radius and the parameter chain-rule factor throughout
the three finite brackets. -/
theorem angular_radii (t : ℝ) (ht : t ∈ Set.Icc (6:ℝ) 9) :
    Real.sqrt ((sigma:ℝ)*t) ≤ 3*(sqrtSigma:ℝ) ∧
    Real.sqrt ((sigma:ℝ)/t) ≤ (sqrtSigma:ℝ) := by
  have hp : 0 < (sqrtSigma:ℝ) := by norm_num [sqrtSigma]
  have hs : (sigma:ℝ) = (sqrtSigma:ℝ)^2 := by exact_mod_cast sqrt_sigma_sq
  constructor
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [hs]
    nlinarith [mul_nonneg (sq_nonneg (sqrtSigma:ℝ)) (sub_nonneg.mpr ht.2)]
  · apply Real.sqrt_le_iff.mpr
    refine ⟨hp.le,?_⟩
    rw [hs,div_le_iff₀ (show 0 < t by linarith [ht.1])]
    nlinarith [mul_nonneg (sq_nonneg (sqrtSigma:ℝ)) (show 0 ≤ t-1 by linarith [ht.1])]

private theorem angular_rational_budgets :
    edgeValue + 2*4*2^301*(3*sqrtSigma) < (1/2:ℚ)^89 ∧
    edgeSlope + 2*4*2^438*(3*sqrtSigma) + 4*2^301*sqrtSigma < (1/2:ℚ)^76 := by
  decide +kernel

/-- The endpoint value error and the ordinary derivative error have room
below the certified sign margins after the angular moving-oval estimate. -/
theorem angular_budgets (t : ℝ) (ht : t ∈ Set.Icc (6:ℝ) 9) :
    (edgeValue:ℝ) + 2*Real.pi*2^301*Real.sqrt ((sigma:ℝ)*t) < (1/2:ℝ)^89 ∧
    (edgeSlope:ℝ) + 2*Real.pi*2^438*Real.sqrt ((sigma:ℝ)*t) +
      Real.pi*2^301*Real.sqrt ((sigma:ℝ)/t) < (1/2:ℝ)^76 := by
  obtain ⟨hh,hd⟩ := angular_radii t ht
  have hp := Real.pi_lt_four.le
  obtain ⟨he₀,he₁⟩ := angular_rational_budgets
  constructor
  · calc
      _ ≤ (edgeValue:ℝ) + 2*4*2^301*(3*(sqrtSigma:ℝ)) := by gcongr
      _ < _ := by
        have h := (Rat.cast_lt (K:=ℝ)).2 he₀
        simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using h
  · calc
      _ ≤ (edgeSlope:ℝ) + 2*4*2^438*(3*(sqrtSigma:ℝ)) + 4*2^301*(sqrtSigma:ℝ) := by gcongr
      _ < _ := by
        have h := (Rat.cast_lt (K:=ℝ)).2 he₁
        simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using h

end QuarticProbe.FiniteTrace.Dyadic
