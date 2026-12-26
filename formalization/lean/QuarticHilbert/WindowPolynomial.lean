module

public import QuarticHilbert.RootWindows
public import Mathlib.Algebra.Polynomial.Roots

/-! Complex specialization at real window parameters, its exact degree,
and exhaustion of the root multiset by separated scale labels. -/
@[expose] public noncomputable section
namespace QuarticHilbert.RootWindows

open Polynomial Pencil
open scoped BigOperators

def quadPoly (α β r : ℂ) : Polynomial ℂ :=
  X^2 - C (α*r)*X + C (β*r^2)

def factorPoly (n : ℕ) (τ α β : ℂ) : Polynomial ℂ :=
  ∏ k : Fin n, quadPoly α β (radius τ k)

def complexPencil (n : ℕ) (τ t : ℂ) : Polynomial ℂ :=
  factorPoly n τ 10 4 - C t * factorPoly n τ 1 1

theorem factorPoly_map (n : ℕ) (τ α β : ℚ) :
    (factors n τ α β).map complexEmbedding = factorPoly n τ α β := by
  simp only [factors, factorPoly, quadPoly, Polynomial.map_prod, Polynomial.map_add,
    Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, scale, radius, map_mul, map_pow, complexEmbedding_rat]

theorem complexPencil_map (n : ℕ) (τ : ℚ) (t : Gaussian) :
    (pencil n τ t).map complexEmbedding = complexPencil n τ (complexEmbedding t) := by
  simp [pencil, complexPencil, factorPoly_map]

theorem complexPencil_eval_scaled {n : ℕ} (τ : ℂ) (j k : Fin n) (s u : ℂ) :
    (complexPencil n τ (window j s)).eval (radius τ k*u) =
      normalization τ k * normalizedPencil τ j k s u := by
  have he (α β : ℂ) : (factorPoly n τ α β).eval (radius τ k*u) =
      normalization τ k * normalizedProduct τ α β k u := by
    simpa [factorPoly, quadPoly, scaledQuad, eval_prod] using product_normalization τ α β k u
  simp only [complexPencil, eval_sub, eval_mul, eval_C, he, normalizedPencil]
  ring

theorem quadPoly_degree (α β r : ℂ) :
    (quadPoly α β r).natDegree = 2 ∧ (quadPoly α β r).Monic := by
  have hd : (quadPoly α β r).natDegree ≤ 2 := (natDegree_add_le ..).trans (max_le
    ((natDegree_sub_le ..).trans (max_le (natDegree_X_pow_le _)
      ((natDegree_C_mul_le ..).trans (by simp)))) (by rw [natDegree_C]; decide))
  have hc : (quadPoly α β r).coeff 2 = 1 := by
    simp only [quadPoly, coeff_add, coeff_sub, coeff_C_mul_X, coeff_C, coeff_X_pow_self]
    norm_num
  exact ⟨natDegree_eq_of_le_of_coeff_ne_zero hd (hc ▸ one_ne_zero),
    monic_of_natDegree_le_of_coeff_eq_one _ hd hc⟩

theorem factorPoly_degree (n : ℕ) (τ α β : ℂ) :
    (factorPoly n τ α β).natDegree = 2*n ∧ (factorPoly n τ α β).Monic := by
  unfold factorPoly
  have h (k : Fin n) := quadPoly_degree α β (radius τ k)
  refine ⟨?_, monic_prod_of_monic _ _ fun i _ => (h i).2⟩
  rw [natDegree_prod _ _ fun i _ => (h i).2.ne_zero]
  simp [fun i => (h i).1, Nat.mul_comm]

theorem complexPencil_degree (n : ℕ) (τ : ℂ) {t : ℂ} (ht : t ≠ 1) :
    (complexPencil n τ t).natDegree = 2*n ∧
      (complexPencil n τ t).coeff (2*n) = 1-t ∧ complexPencil n τ t ≠ 0 := by
  obtain ⟨ha, hma⟩ := factorPoly_degree n τ 10 4
  obtain ⟨hb, hmb⟩ := factorPoly_degree n τ 1 1
  have hca := hma.coeff_natDegree
  have hcb := hmb.coeff_natDegree
  rw [ha] at hca
  rw [hb] at hcb
  have hc : (complexPencil n τ t).coeff (2*n) = 1-t := by
    simp [complexPencil, coeff_C_mul, hca, hcb]
  have hne : (complexPencil n τ t).coeff (2*n) ≠ 0 := hc ▸ sub_ne_zero.mpr ht.symm
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero ?_ hne, hc, fun h => hne (by simp [h])⟩
  exact (natDegree_sub_le ..).trans (max_le ha.le ((natDegree_C_mul_le ..).trans hb.le))

theorem window_ne_one {n : ℕ} (j : Fin n) {s : ℝ} (hs : 6 ≤ s) : window j s ≠ 1 := by
  have hp : (1:ℝ) ≤ 4^(n-1-j.val) := one_le_pow₀ (by norm_num)
  have h : (1:ℝ) < 4^(n-1-j.val)*s := by
    nlinarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ s by linarith)]
  unfold window
  exact_mod_cast h.ne'

/-- The equality is an equality of multisets, and therefore also certifies
simplicity of every labeled root. -/
theorem roots_exhausted {n : ℕ} (j : Fin n) {s : ℝ} (hs : 6 ≤ s) (τ : ℂ)
    (v : Fin n × Bool ↪ ℂ)
    (hv : ∀ i, (complexPencil n τ (window j s)).eval (v i) = 0) :
    (complexPencil n τ (window j s)).roots = (Finset.univ.map v).val := by
  obtain ⟨hd, _, hn⟩ := complexPencil_degree n τ (window_ne_one j hs)
  apply roots_eq_of_natDegree_le_card_of_ne_zero _ _ hn
  · intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
    exact hv i
  · simp [hd, Nat.mul_comm]

end QuarticHilbert.RootWindows
