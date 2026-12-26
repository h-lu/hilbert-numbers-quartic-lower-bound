module

public import QuarticHilbert.Definitions
public import QuarticHilbert.PencilData
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Rational spatial polynomials and the exact-degree perturbation family. -/
@[expose] public noncomputable section
namespace QuarticHilbert.Field

open MvPolynomial Pencil

variable {R : Type*} [CommRing R]

private theorem deg_mul {p q : Plane R} {a b : ℕ} (hp : p.totalDegree ≤ a)
    (hq : q.totalDegree ≤ b) : (p*q).totalDegree ≤ a+b :=
  (totalDegree_mul ..).trans (Nat.add_le_add hp hq)

private theorem deg_sub {p q : Plane R} {a : ℕ} (hp : p.totalDegree ≤ a)
    (hq : q.totalDegree ≤ a) : (p-q).totalDegree ≤ a :=
  (totalDegree_sub ..).trans (max_le hp hq)

private theorem deg_add {p q : Plane R} {a : ℕ} (hp : p.totalDegree ≤ a)
    (hq : q.totalDegree ≤ a) : (p+q).totalDegree ≤ a :=
  (totalDegree_add ..).trans (max_le hp hq)

private theorem deg_C_mul {p : Plane R} {a : ℕ} (c : R) (hp : p.totalDegree ≤ a) :
    (C c * p).totalDegree ≤ a := by simpa only [totalDegree_C, Nat.zero_add] using
      (totalDegree_mul (C c) p).trans (Nat.add_le_add_left hp (C c : Plane R).totalDegree)

-- See QuarticHilbert.Definitions for energyPoly.

-- See QuarticHilbert.Definitions for hamiltonianX.

-- See QuarticHilbert.Definitions for hamiltonianY.

theorem hamiltonian_degree_bounds [Nontrivial R] {m : ℕ} (hm : 0 < m) :
    (energyPoly (R := R) m).totalDegree ≤ 2*m+2 ∧
    (hamiltonianX (R := R) m).totalDegree ≤ 2*m+1 ∧
    (hamiltonianY (R := R) m).totalDegree ≤ 2*m+1 := by
  have hv : (transverse (R := R) m).totalDegree ≤ m :=
    deg_sub (by rw [totalDegree_X]; omega) (by simp)
  have h1v : (1 - transverse (R := R) m).totalDegree ≤ m := deg_sub (by simp) hv
  have h2 : ((1 : Plane R) - X 0^2).totalDegree ≤ 2 := deg_sub (by simp) (by simp)
  have hx : (hamiltonianX (R := R) m).totalDegree ≤ 2 + m :=
    deg_mul h2 (deg_sub (by simp) (deg_C_mul 2 hv))
  have hy1 := deg_mul (deg_C_mul (m:R) (le_of_eq (totalDegree_X_pow (R := R) (0 : Fin 2) (m-1)))) hx
  have hy2 := deg_mul (deg_mul (deg_C_mul (2:R) (le_of_eq (totalDegree_X (R := R) (0 : Fin 2)))) hv) h1v
  exact ⟨(deg_mul (deg_mul h2 hv) h1v).trans (by omega), hx.trans (by omega),
    deg_add (hy1.trans (by omega)) (hy2.trans (by omega))⟩

-- See QuarticHilbert.Definitions for component.

theorem totalDegree_component (f : Gaussian → ℚ) (p : Plane Gaussian) :
    (component f p).totalDegree ≤ p.totalDegree := by
  apply totalDegree_finsetSum_le
  intro d hd
  exact (totalDegree_monomial_le ..).trans (le_totalDegree hd)

-- See QuarticHilbert.Definitions for energyInput.

-- See QuarticHilbert.Definitions for physicalPencil.
-- See QuarticHilbert.Definitions for physicalNumerator.

theorem physical_lift_degrees {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hbudget : 28*n ≤ m*m)
    (τ σ : ℚ) : (physicalPencil m n τ σ).totalDegree ≤ 5*m+2 ∧
    (physicalNumerator m n τ σ).totalDegree ≤ 5*m+2 := by
  obtain ⟨hp₀, hp₁, hb₀, hb₁⟩ := lifted_degree_bounds hm hn hbudget τ
  have ht := deg_C_mul (algebraMap ℚ Gaussian σ⁻¹) (hamiltonian_degree_bounds (R := Gaussian) hm).1
  exact ⟨deg_sub (hp₀.trans (by omega)) ((deg_mul ht hp₁).trans (by omega)),
    deg_sub (hb₀.trans (by omega)) ((deg_mul ht hb₁).trans (by omega))⟩

-- See QuarticHilbert.Definitions for speedPoly.

-- See QuarticHilbert.Definitions for perturbationPoly.

theorem regularization_degrees {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hbudget : 28*n ≤ m*m)
    (τ σ δ : ℚ) : (speedPoly m n τ σ δ).totalDegree ≤ 10*m+4 ∧
    (perturbationPoly m n τ σ).totalDegree ≤ 10*m+4 := by
  obtain ⟨hp, hb⟩ := physical_lift_degrees hm hn hbudget τ σ
  have hs (f : Gaussian → ℚ) :=
    (totalDegree_component f (physicalPencil m n τ σ)).trans hp
  have hn' (f : Gaussian → ℚ) :=
    (totalDegree_component f (physicalNumerator m n τ σ)).trans hb
  have hsq (f : Gaussian → ℚ) :
      ((component f (physicalPencil m n τ σ))^2).totalDegree ≤ 10*m+4 := by
    rw [sq]
    exact (deg_mul (hs f) (hs f)).trans (by omega)
  exact ⟨deg_add (deg_add (hsq _) (hsq _)) (by rw [totalDegree_C]; omega),
    deg_sub ((deg_mul (hn' _) (hs _)).trans (by omega)) ((deg_mul (hn' _) (hs _)).trans (by omega))⟩

/-- The denominator is positive on every real point for a nonzero rational δ. -/
theorem speedPoly_pos (m n : ℕ) (τ σ δ : ℚ) (hδ : δ ≠ 0) (z : Fin 2 → ℝ) :
    0 < eval₂ (algebraMap ℚ ℝ) z (speedPoly m n τ σ δ) := by
  have hd : (0 : ℝ) < (δ : ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hδ)
  simp only [speedPoly, eval₂_add, eval₂_pow, eval₂_C, map_pow]
  exact add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _)) hd


-- See QuarticHilbert.Definitions for translateY.

theorem totalDegree_translateY [Nontrivial R] (c : R) (p : Plane R) :
    (translateY c p).totalDegree ≤ p.totalDegree := by
  let vars : Fin 2 → Plane R := fun i => if i = 0 then X 0 else X 1 + C c
  have hvars (i : Fin 2) : (vars i).totalDegree ≤ 1 := by
    dsimp only [vars]
    split
    · simp
    · exact deg_add (by simp) (by simp)
  change (eval₂ C vars p).totalDegree ≤ p.totalDegree
  rw [eval₂_eq]
  apply totalDegree_finsetSum_le
  intro d hd
  apply (deg_C_mul (p.coeff d) ?_)
  refine (totalDegree_finsetProd ..).trans ((Finset.sum_le_sum ?_).trans (le_totalDegree hd))
  intro i _
  exact (totalDegree_pow ..).trans ((Nat.mul_le_mul_left _ (hvars i)).trans_eq (Nat.mul_one _))

/-- The floor choices in the all-degree theorem. -/
def liftDegree (D : ℕ) := (D-6)/12
def windowCount (D : ℕ) := (liftDegree D * liftDegree D)/28

theorem counts_of_degree {D : ℕ} (hD : 78 ≤ D) :
    6 ≤ liftDegree D ∧ 0 < windowCount D ∧
    28 * windowCount D ≤ liftDegree D * liftDegree D ∧ 12 * liftDegree D + 5 < D := by
  have hm : 6 ≤ liftDegree D := by unfold liftDegree; omega
  have hsq : 36 ≤ liftDegree D * liftDegree D := Nat.mul_le_mul hm hm
  unfold windowCount
  refine ⟨hm, by omega, by omega, ?_⟩
  unfold liftDegree
  omega

-- See QuarticHilbert.Definitions for FieldParts.

-- See QuarticHilbert.Definitions for fieldParts.

-- See QuarticHilbert.Definitions for rationalFamily.

-- See QuarticHilbert.Definitions for specialize.

-- See QuarticHilbert.Definitions for realCoefficients.

theorem specialize_family (m n D : ℕ) (τ σ δ shift : ℚ) (ε : ℝ) :
    let L := fieldParts m n τ σ δ shift
    let p := rationalFamily m n D τ σ δ shift
    specialize ε p.1 = realCoefficients L.horizontal ∧
    specialize ε p.2 = realCoefficients L.vertical + C ε * realCoefficients L.rate +
      C (-(ε^2)) * X 0^D := by
  have hc (p : Plane ℚ) : specialize ε (map Polynomial.C p) = realCoefficients p := by
    unfold specialize realCoefficients
    rw [map_map, Polynomial.eval₂RingHom_comp_C]
  dsimp only [rationalFamily]
  rw [hc, map_add, map_add, map_mul, map_mul, hc, hc, map_pow]
  simp [specialize]

theorem low_degree_parts {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hbudget : 28*n ≤ m*m)
    (τ σ δ shift : ℚ) :
    let L := fieldParts m n τ σ δ shift
    L.horizontal.totalDegree ≤ 12*m+5 ∧ L.vertical.totalDegree ≤ 12*m+5 ∧
      L.rate.totalDegree ≤ 10*m+4 := by
  obtain ⟨hs, hr⟩ := regularization_degrees hm hn hbudget τ σ δ
  obtain ⟨_, hx, hy⟩ := hamiltonian_degree_bounds (R := ℚ) hm
  exact ⟨(totalDegree_translateY ..).trans ((deg_mul hs hx).trans (by omega)),
    (totalDegree_translateY ..).trans ((deg_mul hs hy).trans (by omega)),
    (totalDegree_translateY ..).trans hr⟩

private theorem exact_of_lower {D : ℕ} (A B : Plane ℝ) (ε : ℝ) (he : ε ≠ 0)
    (hA : A.totalDegree < D) (hB : B.totalDegree < D) :
    let Y := B + C (-(ε^2)) * X 0^D
    max A.totalDegree Y.totalDegree = D ∧ homogeneousComponent D A = 0 ∧
      homogeneousComponent D Y = C (-(ε^2)) * X 0^D := by
  have htop : (C (-(ε^2)) * X (0 : Fin 2)^D : Plane ℝ).totalDegree = D := by
    rw [C_mul_X_pow_eq_monomial, totalDegree_monomial _ (neg_ne_zero.mpr (pow_ne_zero _ he))]
    simp
  refine ⟨?_, homogeneousComponent_eq_zero D A hA, ?_⟩
  · rw [totalDegree_add_eq_right_of_totalDegree_lt (hB.trans_eq htop.symm), htop, max_eq_right hA.le]
  · rw [map_add, homogeneousComponent_eq_zero D B hB, zero_add,
      homogeneousComponent_eq_self (isHomogeneous_C_mul_X_pow ..)]

private theorem ten_le_twelve (m : ℕ) : 10*m+4 ≤ 12*m+5 := by omega

/-- Both homogeneous degree-D parts and the exact specialized total degree.
Applies to every nonzero real ε and every rational vertical shift. -/
theorem exact_degree_family {D : ℕ} (hD : 78 ≤ D) (τ σ δ shift : ℚ) (ε : ℝ) (he : ε ≠ 0) :
    let p := rationalFamily (liftDegree D) (windowCount D) D τ σ δ shift
    let A := specialize ε p.1
    let B := specialize ε p.2
    max A.totalDegree B.totalDegree = D ∧ homogeneousComponent D A = 0 ∧
      homogeneousComponent D B = C (-(ε^2)) * X 0^D := by
  let m := liftDegree D
  let n := windowCount D
  let L := fieldParts m n τ σ δ shift
  obtain ⟨hm, hn, hbud, hgap⟩ := counts_of_degree hD
  have hm' : 0 < m := lt_of_lt_of_le (by decide : 0 < 6) hm
  obtain ⟨hx, hy, hr⟩ := low_degree_parts (m := m) (n := n) hm' hn hbud τ σ δ shift
  have hdeg (p : Plane ℚ) : (realCoefficients p).totalDegree ≤ p.totalDegree :=
    Finset.sup_mono (support_map_subset (algebraMap ℚ ℝ) p)
  have hA : (realCoefficients L.horizontal).totalDegree < D := (hdeg _).trans_lt (hx.trans_lt hgap)
  have hr' : (realCoefficients L.rate).totalDegree ≤ 12*m+5 :=
    (hdeg _).trans (hr.trans (ten_le_twelve m))
  have hB : (realCoefficients L.vertical + C ε * realCoefficients L.rate).totalDegree < D :=
    (deg_add ((hdeg _).trans hy) (deg_C_mul ε hr')).trans_lt hgap
  obtain ⟨ha, hb⟩ := specialize_family m n D τ σ δ shift ε
  dsimp only
  rw [ha, hb]
  exact exact_of_lower _ _ ε he hA hB

end QuarticHilbert.Field
