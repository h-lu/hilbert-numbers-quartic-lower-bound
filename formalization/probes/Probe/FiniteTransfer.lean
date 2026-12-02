module

public import Probe.FinitePowerSum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Quantitative transfer of all three appendix trace brackets, and the explicit
lower bound for the finite pencil on the two physical edges. -/

@[expose] public section

namespace QuarticProbe.FiniteTrace

/-- The two nonconstant edges of the contour in eq. contour. -/
def segment (x : ℝ) : ℂ := ⟨0, x⟩
noncomputable def parabola (x : ℝ) : ℂ := ⟨x ^ 2 - 1, x⟩

private theorem root_distance_on_edges (t : ℝ) (ht : t ∈ Set.Icc (6 : ℝ) 9)
    (z : ℂ) (hz : pencil t z = 0) (x : ℝ) :
    1/64 ≤ ‖segment x - z‖ ∧ 1/64 ≤ ‖parabola x - z‖ := by
  obtain ⟨hre, hnorm, _⟩ := pencil_root_location t ht z hz
  have hsegre : (segment x - z).re = -z.re := by simp [segment]
  have hpos := Complex.re_le_norm (segment x - z)
  rw [hsegre] at hpos
  have hpar : 3/4 ≤ Complex.normSq (parabola x) := by
    rw [Complex.normSq_apply]
    change 3 / 4 ≤ (x^2 - 1) * (x^2 - 1) + x * x
    nlinarith [sq_nonneg (x^2-1/2)]
  rw [Complex.normSq_eq_norm_sq] at hpar hnorm
  have hzsmall : ‖z‖ < 1/4 := by nlinarith [norm_nonneg z, sq_nonneg (‖z‖-1/4)]
  have hlarge : 1/2 ≤ ‖parabola x‖ := by
    by_contra! hl
    nlinarith [mul_nonneg (show 0 ≤ 1/2 - ‖parabola x‖ by linarith)
      (show 0 ≤ 1/2 + ‖parabola x‖ by positivity)]
  exact ⟨by linarith, by linarith [norm_sub_norm_le (parabola x) z]⟩

/-- The same rational floor works everywhere on both edges, also at the vertices. -/
theorem pencil_edge_floor (t : ℝ) (ht : t ∈ Set.Icc (6 : ℝ) 9) (x : ℝ) :
    (1/2 : ℝ)^10 < ‖pencil t (segment x)‖ ∧
    (1/2 : ℝ)^10 < ‖pencil t (parabola x)‖ := by
  have hp := root_distance_on_edges t ht (rootPlus t) ((pencil_eq_zero_iff t ht _).2 (Or.inl rfl)) x
  have hm := root_distance_on_edges t ht (rootMinus t) ((pencil_eq_zero_iff t ht _).2 (Or.inr rfl)) x
  have hfac : 5 ≤ ‖(1 : ℂ) - (t : ℂ)‖ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith [ht.1])]
    linarith [ht.1]
  have aux (w : ℂ) (a : 1/64 ≤ ‖w - rootPlus t‖) (b : 1/64 ≤ ‖w - rootMinus t‖) :
      (1/2 : ℝ)^10 < ‖pencil t w‖ := by
    rw [pencil_factorization t ht, norm_mul, norm_mul]
    apply lt_of_lt_of_le (show (1/2 : ℝ)^10 < 5 * (1/64) * (1/64) by norm_num)
    gcongr
  exact ⟨aux _ hp.1 hm.1, aux _ hp.2 hm.2⟩

/-- Finite transfer is needed only on the union of the three certificate brackets. -/
noncomputable def bracketSet : Set ℝ :=
  Set.Icc 6 (49/8) ∪ Set.Icc (27/4) (55/8) ∪ Set.Icc (67/8) (17/2)

private theorem signed_compare {y z e : ℝ} (hm : 0 < e) (hy : e < y)
    (hz : |z - 2 * Real.pi * y| < e) : e < z := by
  have h₂ : 2 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hp := mul_le_mul_of_nonneg_right h₂ (le_of_lt (hm.trans hy))
  linarith [(abs_lt.mp hz).1]

private theorem SignedBracket.transfer {a b d : ℝ} (h : SignedBracket rootTrace a b d)
    (hd : d = 1 ∨ d = -1) (hab : a ≤ b) {F : ℝ → ℝ}
    (e₀ : ∀ x ∈ Set.Icc a b, |F x - 2 * Real.pi * rootTrace x| < (margin : ℝ))
    (e₁ : ∀ x ∈ Set.Icc a b, |deriv F x - 2 * Real.pi * deriv rootTrace x| < (margin : ℝ)) :
    SignedBracket F a b d := by
  have hm : (0 : ℝ) < (margin : ℝ) := by norm_num [margin]
  have aI : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have bI : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have signedError (v w ξ : ℝ) (hs : ξ = 1 ∨ ξ = -1)
      (he : |v - 2 * Real.pi * w| < (margin : ℝ)) :
      |ξ * v - 2 * Real.pi * (ξ * w)| < (margin : ℝ) := by
    rw [show ξ * v - 2 * Real.pi * (ξ * w) = ξ * (v - 2 * Real.pi * w) by ring, abs_mul]
    rcases hs with rfl | rfl <;> simpa using he
  constructor
  · rw [← neg_mul]
    have hy := h.left
    rw [← neg_mul] at hy
    have hs : -d = 1 ∨ -d = -1 := by rcases hd with rfl | rfl <;> norm_num
    exact signed_compare hm hy (signedError _ _ _ hs (e₀ _ aI))
  · exact signed_compare hm h.right (signedError _ _ _ hd (e₀ _ bI))
  · intro x hx
    exact signed_compare hm (h.slope x hx) (signedError _ _ _ hd (e₁ x hx))

/-- Any continuous first variation with the stated pointwise value and derivative
errors inherits all three distinct simple zeros. Only values on the brackets enter. -/
theorem three_simple_zeros_of_transfer {F : ℝ → ℝ}
    (hc : ContinuousOn F bracketSet)
    (e₀ : ∀ x ∈ bracketSet, |F x - 2 * Real.pi * rootTrace x| < (margin : ℝ))
    (e₁ : ∀ x ∈ bracketSet, |deriv F x - 2 * Real.pi * deriv rootTrace x| < (margin : ℝ)) :
    UniqueSimpleZero F 6 (49/8) ∧ UniqueSimpleZero F (27/4) (55/8) ∧
      UniqueSimpleZero F (67/8) (17/2) := by
  obtain ⟨h₁, h₂, h₃⟩ := rootTrace_signed_brackets
  have applyBracket {a b d : ℝ} (h : SignedBracket rootTrace a b d) (hd : d = 1 ∨ d = -1)
      (hab : a ≤ b) (hs : Set.Icc a b ⊆ bracketSet) : UniqueSimpleZero F a b :=
    (h.transfer hd hab (fun x hx => e₀ x (hs hx)) (fun x hx => e₁ x (hs hx))).uniqueSimpleZero
      hab (hc.mono hs)
  exact ⟨applyBracket h₁ (Or.inl rfl) (by norm_num) (fun _ hx => Or.inl (Or.inl hx)),
    applyBracket h₂ (Or.inr rfl) (by norm_num) (fun _ hx => Or.inl (Or.inr hx)),
    applyBracket h₃ (Or.inl rfl) (by norm_num) (fun _ hx => Or.inr hx)⟩

namespace Dyadic

def delta : ℚ := (1/2)^64
def sigma : ℚ := (1/2)^2048
def cutoff : ℚ := (1/2)^800
def pencilFloor : ℚ := (1/2)^10
def edgeValue : ℚ := 4 * delta^2 * 64 / pencilFloor^3
def edgeSlope : ℚ := 4 * delta^2 * (7 / pencilFloor^3 + 384 / pencilFloor^4)
def omittedArea : ℚ := 2 * cutoff + 8 * (9 * sigma) / cutoff

/-- Rational arithmetic for the actual dyadics, using the stated upper bounds
2^301 and 2^438 for the box derivatives. The estimates on these derivatives of
the lifted kernel are independent analytic obligations. -/
theorem error_budgets :
    4 * (9 * sigma) < cutoff ∧
    edgeValue = (1/2)^90 ∧ edgeSlope < (1/2)^77 ∧ omittedArea < (1/2)^798 ∧
    edgeValue + omittedArea * 2^301 < (1/2)^89 ∧
    edgeSlope + omittedArea * 2^438 + 4 * (1/2)^1024 * 2^301 < (1/2)^76 ∧
    (1/2 : ℚ)^89 < margin ∧ (1/2 : ℚ)^76 < margin := by
  decide +kernel

end Dyadic
end QuarticProbe.FiniteTrace
