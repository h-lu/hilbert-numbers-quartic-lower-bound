module

public import Probe.CompactTransfer
public import PlanarDynamics.SimpleZeroBrackets
public import QuarticHilbert.WindowPolynomial
public import Mathlib.Analysis.Calculus.Deriv.CompMul

/-! From the signed windows of Proposition 3.2 to distinct simple zeros
of the exact physical first-variation integral for simultaneous persistence. -/

@[expose] public noncomputable section

namespace QuarticProbe.LiftedMoment

open QuarticHilbert QuarticHilbert.Oval Set Function

def contourMoment (n : ℕ) (τ : ℚ) (t : ℝ) : ℝ :=
  (PinchedContour.complexMoment (RootWindows.complexPencil n (τ:ℂ) (t:ℂ)) (12*n)).im

theorem affine_eq_complexPencil (n : ℕ) (τ : ℚ) (t : ℝ) :
    PencilRegularization.affine (polynomialA n τ) (polynomialB n τ) t =
      RootWindows.complexPencil n (τ:ℂ) (t:ℂ) := by
  simp [PencilRegularization.affine,polynomialA,polynomialB,RootWindows.complexPencil,
    RootWindows.factorPoly_map]

theorem residueMoment_eq (n : ℕ) (τ : ℚ) :
    PencilRegularization.residueMoment (polynomialA n τ) (polynomialB n τ) (12*n) = contourMoment n τ := by
  funext t
  rw [PencilRegularization.residueMoment,affine_eq_complexPencil,contourMoment]

private theorem signed_zero {F J : ℝ → ℝ} {l r ξ η : ℝ} (hlr : l < r)
    (hξ : ξ = 1 ∨ ξ = -1) (hl : η ≤ -(ξ * J l)) (hr : η ≤ ξ * J r)
    (hd : ∀ x ∈ Icc l r, η ≤ ξ * deriv J x)
    (e : ∀ x ∈ Icc l r, |F x - J x| < η ∧ |deriv F x - deriv J x| < η) :
    ∃ x ∈ Ioo l r, F x = 0 ∧ deriv F x ≠ 0 := by
  have hξ' : |ξ| = 1 := by rcases hξ with rfl | rfl <;> norm_num
  have bound {x y : ℝ} (h : |x-y| < η) : |ξ*x-ξ*y| < η := by
    simpa only [← mul_sub,abs_mul,hξ',one_mul] using h
  have left : ξ*F l < 0 := by
    linarith [(abs_lt.mp (bound (e l (left_mem_Icc.mpr hlr.le)).1)).2]
  have right : 0 < ξ*F r := by
    linarith [(abs_lt.mp (bound (e r (right_mem_Icc.mpr hlr.le)).1)).1]
  have slope (x : ℝ) (hx : x ∈ Icc l r) : deriv F x ≠ 0 := by
    have hh := hd x hx
    have he := (abs_lt.mp (bound (e x hx).2)).1
    intro hn
    rw [hn,mul_zero] at he
    linarith
  have hc : ContinuousOn (fun t => ξ * F t) (Icc l r) := continuousOn_const.mul (fun x hx =>
    (differentiableAt_of_deriv_ne_zero (slope x hx)).continuousAt.continuousWithinAt)
  obtain ⟨x,hx,hzero⟩ := intermediate_value_Ioo hlr.le hc (show 0 ∈ Ioo (ξ*F l) (ξ*F r) from ⟨left,right⟩)
  have hξn : ξ ≠ 0 := by rcases hξ with rfl | rfl <;> norm_num
  exact ⟨x,hx,(mul_eq_zero.mp hzero).resolve_left hξn,slope x (Ioo_subset_Icc_self hx)⟩

/-- Positive disjoint brackets with the contour's signed margins are
sufficient to produce all initial data needed by the cycle-persistence
theorem. Every index uses the same two positive rational parameters. -/
theorem small_physical_energies_of_signed_brackets {I : Type*} [Finite I] (m n : ℕ) (τ : ℚ)
    {a b : ℝ} {p : I → ℝ} (W : PlanarDynamics.SignedBrackets (contourMoment n τ) a b p)
    (hpos : ∀ i, 0 < W.left i)
    (hclear : ∀ i, ∀ t ∈ Icc (W.left i) (W.right i), ∀ u ∈ uIcc (0:ℝ) 4,
      (RootWindows.complexPencil n (τ:ℂ) (t:ℂ)).eval (PinchedContour.contour u) ≠ 0) :
    ForSmallRational (fun δ => ForSmallRational (fun σ => ∃ h : I → ℝ, Injective h ∧
      ∀ i, h i ∈ Ioo (0:ℝ) (1/4) ∧
        h i ∈ Ioo ((σ:ℝ)*W.left i) ((σ:ℝ)*W.right i) ∧
        fieldMoment m n τ σ δ (h i) = 0 ∧ deriv (fieldMoment m n τ σ δ) (h i) ≠ 0)) := by
  let T := ⋃ i, Icc (W.left i) (W.right i)
  have hT : IsCompact T := isCompact_iUnion (fun _ => isCompact_Icc)
  have hW (i : I) : Icc (W.left i) (W.right i) ⊆ T :=
    subset_iUnion (fun j : I => Icc (W.left j) (W.right j)) i
  have ht (t : ℝ) (h : t ∈ T) : 0 < t := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact (hpos i).trans_le hi.1
  have hn (t : ℝ) (h : t ∈ T) : PencilRegularization.Clear (polynomialA n τ) (polynomialB n τ) t := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    intro u hu
    rw [affine_eq_complexPencil]
    exact hclear i t hi u hu
  apply (small_physical_approximation m n τ hT ht hn W.positive).mono
  intro δ _ D
  apply D.mono
  intro σ hσ close
  have hs : (0:ℝ) < (σ:ℝ) := by exact_mod_cast hσ
  let F (t : ℝ) := fieldMoment m n τ σ δ ((σ:ℝ)*t)
  have zeros (i : I) : ∃ t ∈ Ioo (W.left i) (W.right i), F t = 0 ∧ deriv F t ≠ 0 := by
    have endpts := W.endpoints i
    apply signed_zero (endpts.2.1.trans endpts.2.2.1) (W.orientation i)
      (W.left_bound i) (W.right_bound i) (W.slope_bound i)
    intro t ht
    simpa only [F,← residueMoment_eq] using (close t (hW i ht)).2
  choose t hmem hz hd using zeros
  refine ⟨fun i => (σ:ℝ)*t i,?_,?_⟩
  · intro i j he
    by_contra hn
    have te : t i = t j := mul_left_cancel₀ hs.ne' he
    exact Set.disjoint_left.mp (W.disjoint i j hn) (Ioo_subset_Icc_self (hmem i))
      (te ▸ Ioo_subset_Icc_self (hmem j))
  · intro i
    refine ⟨(close _ (hW i (Ioo_subset_Icc_self (hmem i)))).1,
      ⟨mul_lt_mul_of_pos_left (hmem i).1 hs,mul_lt_mul_of_pos_left (hmem i).2 hs⟩,hz i,?_⟩
    have h := hd i
    change deriv (fun u => fieldMoment m n τ σ δ ((σ:ℝ)*u)) (t i) ≠ 0 at h
    rw [deriv_comp_mul_left,smul_eq_mul] at h
    exact right_ne_zero_of_mul h

theorem physical_energies_of_signed_brackets {I : Type*} [Finite I] (m n : ℕ) (τ : ℚ)
    {a b : ℝ} {p : I → ℝ} (W : PlanarDynamics.SignedBrackets (contourMoment n τ) a b p)
    (hpos : ∀ i, 0 < W.left i)
    (hclear : ∀ i, ∀ t ∈ Icc (W.left i) (W.right i), ∀ u ∈ uIcc (0:ℝ) 4,
      (RootWindows.complexPencil n (τ:ℂ) (t:ℂ)).eval (PinchedContour.contour u) ≠ 0) :
    ∃ (δ σ : ℚ) (h : I → ℝ), 0 < δ ∧ 0 < σ ∧ Injective h ∧
      ∀ i, h i ∈ Ioo (0:ℝ) (1/4) ∧
        h i ∈ Ioo ((σ:ℝ)*W.left i) ((σ:ℝ)*W.right i) ∧
        fieldMoment m n τ σ δ (h i) = 0 ∧ deriv (fieldMoment m n τ σ δ) (h i) ≠ 0 := by
  obtain ⟨δ,hδ,H⟩ := (small_physical_energies_of_signed_brackets m n τ W hpos hclear).exists_pos
  obtain ⟨σ,hσ,h,hi,hh⟩ := H.exists_pos
  exact ⟨δ,σ,h,hδ,hσ,hi,hh⟩

end QuarticProbe.LiftedMoment
