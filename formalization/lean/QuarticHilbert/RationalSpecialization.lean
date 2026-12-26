module

public import QuarticHilbert.PolynomialField

/-! A rational parameter gives a polynomial over ℚ in the two spatial variables. -/
public noncomputable section
namespace QuarticHilbert.Field

/-- Specialization at any rational ε commutes with embedding coefficients
into the reals. The statement also works for arbitrary rational families. -/
theorem specialize_rat (ε : ℚ) (p : Plane (Polynomial ℚ)) :
    specialize (ε:ℝ) p = realCoefficients (MvPolynomial.map (Polynomial.evalRingHom ε) p) := by
  unfold specialize realCoefficients
  rw [MvPolynomial.map_map]
  have e : Polynomial.eval₂RingHom (algebraMap ℚ ℝ) (ε:ℝ) =
      (algebraMap ℚ ℝ).comp (Polynomial.evalRingHom ε) := by
    ext q <;> simp
  rw [e]

/-- The degree-fixing homogeneous coefficient in the appendix example at
ε = 1/7 is exactly −1/49, both before and after translating y. -/
theorem degree78_at_one_seventh (τ σ δ shift : ℚ) :
    let p := rationalFamily 6 1 78 τ σ δ shift
    MvPolynomial.homogeneousComponent 78 (specialize (1/7) p.1) = 0 ∧
    MvPolynomial.homogeneousComponent 78 (specialize (1/7) p.2) =
      MvPolynomial.C (-(1/49 : ℝ)) * MvPolynomial.X 0^78 := by
  have H := (exact_degree_family (D := 78) (by decide) τ σ δ shift (1/7) (by norm_num)).2
  norm_num at H ⊢
  exact H
end QuarticHilbert.Field
