module

public import QuarticHilbert.PolynomialField

/-! The strict-input refinement of Lemma `lem:lift` and the sharper
`12m+1` degree estimate in the exact-degree subsection. -/
@[expose] public noncomputable section
namespace QuarticHilbert

open MvPolynomial
variable {R : Type*} [CommRing R]

private theorem prod_bound {p q : Plane R} {a b : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) : (p*q).totalDegree ≤ a+b :=
  (totalDegree_mul ..).trans (Nat.add_le_add hp hq)

private theorem sub_bound {p q : Plane R} {b : ℕ}
    (hp : p.totalDegree ≤ b) (hq : q.totalDegree ≤ b) : (p-q).totalDegree ≤ b :=
  (totalDegree_sub ..).trans (max_le hp hq)

private theorem sum_bound {p q : Plane R} {b : ℕ}
    (hp : p.totalDegree ≤ b) (hq : q.totalDegree ≤ b) : (p+q).totalDegree ≤ b :=
  (totalDegree_add ..).trans (max_le hp hq)

private theorem scalar_bound (a : R) {p : Plane R} {b : ℕ} (hp : p.totalDegree ≤ b) :
    (C a*p).totalDegree ≤ b := by
  simpa only [Nat.zero_add] using prod_bound (totalDegree_C (σ := Fin 2) (a := a)).le hp

/-- For q<m², both Euclidean digits are at most m−1. -/
theorem totalDegree_edgeLift_strict [Nontrivial R] {m : ℕ} (hm : 0 < m) (side : R)
    (p : Polynomial R) (hp : p.natDegree < m*m) : (edgeLift m side p).totalDegree ≤ 2*m-2 := by
  apply totalDegree_finsetSum_le
  intro q hq
  have hqm := (Nat.le_of_lt_succ (Finset.mem_range.mp hq)).trans_lt hp
  have hd : q/m < m := (Nat.div_lt_iff_lt_mul hm).mpr hqm
  have hr := Nat.mod_lt q hm
  have hv : (X 1-C side : Plane R).totalDegree ≤ 1 :=
    (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X _)
  have hpow : ((X 1-C side : Plane R)^(q/m)).totalDegree ≤ q/m :=
    (totalDegree_pow ..).trans ((Nat.mul_le_mul_left _ hv).trans_eq (Nat.mul_one _))
  exact scalar_bound _ ((prod_bound (totalDegree_X_pow (R := R) (0:Fin 2) (q%m)).le hpow).trans (by omega))

/-- Strictly subquadratic edge degrees yield the sharper joint lift bound. -/
theorem totalDegree_twoEdgeLift_strict [Nontrivial R] {m : ℕ} (hm : 0 < m)
    (p q : Polynomial R) (hp : p.natDegree < m*m) (hq : q.natDegree < m*m) :
    (twoEdgeLift m p q).totalDegree ≤ 3*m-2 := by
  have hv : (transverse (R := R) m).totalDegree ≤ m :=
    sub_bound (by rw [totalDegree_X]; omega) (by simp)
  have h1v : (1-transverse (R := R) m).totalDegree ≤ m := sub_bound (by simp) hv
  exact sum_bound
    ((prod_bound h1v (totalDegree_edgeLift_strict hm 0 p hp)).trans (by omega))
    ((prod_bound hv (totalDegree_edgeLift_strict hm 1 q hq)).trans (by omega))

namespace Pencil

theorem lifted_degree_bounds_strict {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hbudget : 28*n ≤ m*m)
    (τ : ℚ) :
    (polynomialLift m n τ).constant.totalDegree ≤ 3*m-2 ∧
    (polynomialLift m n τ).slope.totalDegree ≤ 3*m-2 ∧
    (numeratorLift m n τ).constant.totalDegree ≤ 3*m-2 ∧
    (numeratorLift m n τ).slope.totalDegree ≤ 3*m-2 := by
  have ha := edge_degree_bounds hn _ (natDegree_factors n τ 10 4)
  have hb := edge_degree_bounds hn _ (natDegree_factors n τ 1 1)
  refine ⟨totalDegree_twoEdgeLift_strict hm _ _ ?_ ?_, totalDegree_twoEdgeLift_strict hm _ _ ?_ ?_,
    totalDegree_twoEdgeLift_strict hm _ _ ?_ ?_, totalDegree_twoEdgeLift_strict hm _ _ ?_ ?_⟩ <;> omega

end Pencil

namespace Field
open Pencil

theorem physical_lift_degrees_strict {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hbudget : 28*n ≤ m*m) (τ σ : ℚ) :
    (physicalPencil m n τ σ).totalDegree ≤ 5*m ∧ (physicalNumerator m n τ σ).totalDegree ≤ 5*m := by
  obtain ⟨ha,hb,hc,hd⟩ := lifted_degree_bounds_strict hm hn hbudget τ
  have ht := scalar_bound (algebraMap ℚ Gaussian σ⁻¹) (hamiltonian_degree_bounds (R := Gaussian) hm).1
  exact ⟨sub_bound (ha.trans (by omega)) ((prod_bound ht hb).trans (by omega)),
    sub_bound (hc.trans (by omega)) ((prod_bound ht hd).trans (by omega))⟩

theorem regularization_degrees_strict {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hbudget : 28*n ≤ m*m) (τ σ δ : ℚ) :
    (speedPoly m n τ σ δ).totalDegree ≤ 10*m ∧ (perturbationPoly m n τ σ).totalDegree ≤ 10*m := by
  obtain ⟨hp, hb⟩ := physical_lift_degrees_strict hm hn hbudget τ σ
  have hs (f : Gaussian → ℚ) := (totalDegree_component f (physicalPencil m n τ σ)).trans hp
  have ht (f : Gaussian → ℚ) := (totalDegree_component f (physicalNumerator m n τ σ)).trans hb
  have hsq (f : Gaussian → ℚ) : ((component f (physicalPencil m n τ σ))^2).totalDegree ≤ 10*m := by
    rw [sq]
    exact (prod_bound (hs f) (hs f)).trans (by omega)
  exact ⟨sum_bound (sum_bound (hsq _) (hsq _)) (by rw [totalDegree_C]; omega),
    sub_bound ((prod_bound (ht _) (hs _)).trans (by omega)) ((prod_bound (ht _) (hs _)).trans (by omega))⟩

/-- Both translated unperturbed components have degree at most 12m+1.
The first-order rate has degree at most 10m. -/
theorem low_degree_parts_strict {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hbudget : 28*n ≤ m*m)
    (τ σ δ shift : ℚ) :
    let L := fieldParts m n τ σ δ shift
    L.horizontal.totalDegree ≤ 12*m+1 ∧ L.vertical.totalDegree ≤ 12*m+1 ∧
      L.rate.totalDegree ≤ 10*m := by
  obtain ⟨hs,hr⟩ := regularization_degrees_strict hm hn hbudget τ σ δ
  obtain ⟨_,hx,hy⟩ := hamiltonian_degree_bounds (R := ℚ) hm
  exact ⟨(totalDegree_translateY ..).trans ((prod_bound hs hx).trans (by omega)),
    (totalDegree_translateY ..).trans ((prod_bound hs hy).trans (by omega)),
    (totalDegree_translateY ..).trans hr⟩

end Field
end QuarticHilbert
