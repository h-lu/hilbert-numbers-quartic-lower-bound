module

public import QuarticHilbert.PolynomialField
public import QuarticHilbert.FieldDisplacement

/-! Evaluation of the rational polynomial family on the real phase plane. -/
@[expose] public noncomputable section
namespace QuarticHilbert.Field

open MvPolynomial Pencil
open scoped ContDiff

def coordinates (z : Oval.Point) (i : Fin 2) : ℝ := if i = 0 then z.1 else z.2

def atPoint (z : Oval.Point) : Plane ℚ →+* ℝ := eval₂Hom (algebraMap ℚ ℝ) (coordinates z)

theorem smooth_atPoint (p : Plane ℚ) : ContDiff ℝ ∞ (fun z : Oval.Point => atPoint z p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa only [atPoint, eval₂Hom_C] using (contDiff_const (c := (algebraMap ℚ ℝ) r) : ContDiff ℝ ∞ (fun _ : Oval.Point => (algebraMap ℚ ℝ) r))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have h : ContDiff ℝ ∞ (fun z : Oval.Point => atPoint z (X i)) := by
      by_cases hi : i = 0
      · simpa only [atPoint, eval₂Hom_X', coordinates, ite_eq_left hi] using (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Oval.Point → ℝ))
      · simpa only [atPoint, eval₂Hom_X', coordinates, ite_eq_right hi] using (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : Oval.Point → ℝ))
    simpa only [map_mul] using hp.mul h

theorem atPoint_translateY (z : Oval.Point) (c : ℚ) (p : Plane ℚ) :
    atPoint z (translateY c p) = atPoint (z.1,z.2+c) p := by
  have h : (atPoint z).comp (translateY c) = atPoint (z.1,z.2+c) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [atPoint, translateY]
    · intro i
      by_cases hi : i = 0
      · simp [atPoint, translateY, coordinates, hi]
      · simp [atPoint, translateY, coordinates, hi]
  exact DFunLike.congr_fun h p

theorem atPoint_energy (m : ℕ) (z : Oval.Point) : atPoint z (energyPoly m) = Oval.energy m z := by
  simp [atPoint, energyPoly, transverse, coordinates, Oval.energy, Oval.boxEnergy, Oval.unshear]

theorem atPoint_hamiltonian (m : ℕ) (z : Oval.Point) :
    (atPoint z (hamiltonianX m), atPoint z (hamiltonianY m)) = Oval.hamiltonian m z := by
  simp [atPoint, hamiltonianX, hamiltonianY, transverse, coordinates, Oval.hamiltonian, Oval.unshear]

/-- Realized value of the polynomial family after y is translated by a rational shift. -/
theorem evaluated_family (m n D : ℕ) (τ σ δ shift : ℚ) (ε : ℝ) (z : Oval.Point) :
    let p := rationalFamily m n D τ σ δ shift
    (eval (coordinates z) (specialize ε p.1), eval (coordinates z) (specialize ε p.2)) =
      Oval.field m D (fun u => atPoint u (speedPoly m n τ σ δ))
        (fun u => atPoint u (perturbationPoly m n τ σ)) ε (z.1,z.2+shift) := by
  dsimp only
  obtain ⟨ha, hb⟩ := specialize_family m n D τ σ δ shift ε
  have hmap (p : Plane ℚ) : eval (coordinates z) (realCoefficients p) = atPoint z p :=
    eval_map ..
  rw [ha, hb]
  simp only [map_add, map_mul, map_pow, eval_C, eval_X, hmap, fieldParts, atPoint_translateY]
  have he := atPoint_hamiltonian m (z.1,z.2+shift)
  rw [Prod.ext_iff] at he
  dsimp only at he
  simp [Oval.field, coordinates, he.1, he.2, sub_eq_add_neg, neg_mul]

/-- The physical denominator and perturbation supplied to the return
construction are globally smooth, and the denominator is everywhere positive. -/
theorem field_inputs (m n : ℕ) (τ σ δ : ℚ) (hδ : δ ≠ 0) :
    ContDiff ℝ ∞ (fun z : Oval.Point => atPoint z (speedPoly m n τ σ δ)) ∧
    ContDiff ℝ ∞ (fun z : Oval.Point => atPoint z (perturbationPoly m n τ σ)) ∧
    ∀ z : Oval.Point, 0 < atPoint z (speedPoly m n τ σ δ) :=
  ⟨smooth_atPoint _, smooth_atPoint _, fun z => speedPoly_pos m n τ σ δ hδ (coordinates z)⟩

noncomputable def complexAt (z : Fin 2 → ℝ) : Plane Gaussian →+* ℂ :=
  eval₂Hom complexEmbedding (fun i => (z i : ℂ))

theorem evaluated_components (z : Fin 2 → ℝ) (p : Plane Gaussian) :
    eval₂Hom (algebraMap ℚ ℝ) z (component QuadraticAlgebra.re p) = (complexAt z p).re ∧
    eval₂Hom (algebraMap ℚ ℝ) z (component QuadraticAlgebra.im p) = (complexAt z p).im := by
  let mon (d : Fin 2 →₀ ℕ) : ℝ := ∏ i ∈ d.support, (z i)^(d i)
  have hmon (d : Fin 2 →₀ ℕ) :
      (∏ i ∈ d.support, (z i : ℂ)^(d i)) = (mon d : ℂ) := by
    simp [mon]
  have hsum : complexAt z p =
      ∑ d ∈ p.support, complexEmbedding (p.coeff d) * (mon d : ℂ) := by
    unfold complexAt
    rw [coe_eval₂Hom, eval₂_eq]
    simp_rw [hmon]
  rw [hsum, Complex.re_sum, Complex.im_sum]
  simp only [component, map_sum, eval₂Hom_monomial]
  constructor
  · apply Finset.sum_congr rfl
    intro d _
    change ((p.coeff d).re : ℝ) * mon d = (complexEmbedding (p.coeff d) * (mon d : ℂ)).re
    simp only [Complex.mul_re, complexEmbedding_re, complexEmbedding_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  · apply Finset.sum_congr rfl
    intro d _
    change ((p.coeff d).im : ℝ) * mon d = (complexEmbedding (p.coeff d) * (mon d : ℂ)).im
    simp only [Complex.mul_im, complexEmbedding_re, complexEmbedding_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add]


/-- The two rational functions fed to the physical vector field are the
specified norm-square regularization and imaginary numerator. -/
theorem evaluated_regularization (m n : ℕ) (τ σ δ : ℚ) (z : Oval.Point) :
    let P := complexAt (coordinates z) (physicalPencil m n τ σ)
    let B := complexAt (coordinates z) (physicalNumerator m n τ σ)
    atPoint z (speedPoly m n τ σ δ) = Complex.normSq P + (δ:ℝ)^2 ∧
    atPoint z (perturbationPoly m n τ σ) = (B * star P).im := by
  have hp := evaluated_components (coordinates z) (physicalPencil m n τ σ)
  have hb := evaluated_components (coordinates z) (physicalNumerator m n τ σ)
  simp only [speedPoly, perturbationPoly, atPoint, map_add, map_mul, map_sub, map_pow, eval₂Hom_C,
    hp.1, hp.2, hb.1, hb.2, Complex.normSq_apply, Complex.mul_im, Complex.star_def,
    Complex.conj_im, Complex.conj_re]
  change _ + (δ:ℝ)^2 = _ ∧ _
  constructor <;> ring

theorem complexAt_energyInput (m : ℕ) (σ : ℚ) (z : Oval.Point) :
    complexAt (coordinates z) (energyInput m σ) = (Oval.energy m z : ℂ)/(σ:ℂ) := by
  simp only [complexAt, energyInput, energyPoly, transverse, map_mul, map_sub, map_one,
    map_pow, eval₂Hom_X', eval₂Hom_C, complexEmbedding_rat, Rat.cast_inv, coordinates,
    ite_true, one_ne_zero, ite_false, Oval.energy, Oval.boxEnergy, Oval.unshear,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow,
    div_eq_mul_inv]
  ring

end QuarticHilbert.Field
