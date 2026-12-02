module

public import PlanarDynamics.SimpleZeroBrackets
public import QuarticHilbert.PhaseZeros

/-! Quantitative limiting-moment brackets and the separation of their actual
input windows in Proposition `prop:brackets`. -/

@[expose] public noncomputable section
namespace QuarticHilbert.RootWindows
open Real Set Function Filter PlanarDynamics
open scoped ContDiff Topology

/-- The real part of the two labeled active contributions. -/
def activeSum (d : ℕ) (s : ℝ) : ℝ := (upper s^d+lower s^d).re

theorem activeSum_smooth (d : ℕ) : ContDiffOn ℝ 1 (activeSum d) (Ioo (6:ℝ) 9) := by
  intro s hs
  have h₁ : 0 < s-1 := by linarith [hs.1]
  have h₄ : 0 < s-4 := by linarith [hs.1]
  have hQ : 0 < (s-1)*(s-4) := mul_pos h₁ h₄
  have hD : ContDiffAt ℝ 1 (fun u : ℝ => sqrt ((u-1)*(u-4))) s :=
    ((contDiffAt_id.sub contDiffAt_const).mul (contDiffAt_id.sub contDiffAt_const)).sqrt hQ.ne'
  have c : ContDiffAt ℝ 1 activeCos s := (contDiffAt_id.sub contDiffAt_const).div
    (contDiffAt_const.mul hD) (mul_ne_zero (by norm_num) (sqrt_pos.mpr hQ).ne')
  have bounds := activeCos_range (Ioo_subset_Icc_self hs)
  have θ : ContDiffAt ℝ 1 activeAngle s := (contDiffAt_arccos bounds.1.ne' (by linarith [bounds.2])).comp s c
  have r : ContDiffAt ℝ 1 activeRadius s :=
    ((contDiffAt_id.sub contDiffAt_const).div (contDiffAt_id.sub contDiffAt_const) h₁.ne').sqrt (div_pos h₄ h₁).ne'
  have mf : ContDiffAt ℝ 1 (modelMoment d) s := (contDiffAt_const.mul (r.pow d)).mul ((contDiffAt_const.mul θ).cos)
  apply ContDiffAt.contDiffWithinAt
  apply mf.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht using (modelMoment_eq_powerSum d (Ioo_subset_Icc_self ht)).symm

/-- Opposite signs at the endpoints and a nonzero signed derivative throughout
each of `2*n` disjoint closed subintervals, with one common positive margin. -/
theorem activePowerSum_brackets {n : ℕ} (hn : 0 < n) : ∃ p : Fin (2*n) → ℝ,
    Injective p ∧ (∀ i, activeSum (12*n) (p i) = 0 ∧ deriv (activeSum (12*n)) (p i) ≠ 0) ∧
      Nonempty (SignedBrackets (activeSum (12*n)) 6 9 p) := by
  obtain ⟨p,hp,hs⟩ := activePowerSum_simple_zeros hn
  exact ⟨p,hp,fun i => (hs i).2,signedBrackets_of_simple_zeros (activeSum_smooth _) p hp
    (fun i => (hs i).1) (fun i => (hs i).2.1) (fun i => (hs i).2.2)⟩

/-- Window conversion from the common shape variable to the pencil's real input. -/
def windowScale {n : ℕ} (i : Fin n) : ℝ := 4^(n-1-i.val)

theorem windowScale_pos {n : ℕ} (i : Fin n) : 0 < windowScale i := pow_pos (by norm_num) _

theorem real_window {n : ℕ} (i : Fin n) (s : ℝ) : (window i (s:ℂ)) = ((windowScale i*s : ℝ):ℂ) := by
  simp [window,windowScale]

theorem windowScale_separated {n : ℕ} {i j : Fin n} (hij : i < j) :
    windowScale j*9 < windowScale i*6 := by
  have h : n-1-j.val+1 ≤ n-1-i.val := by have := i.isLt; have := j.isLt; change i.val < j.val at hij; omega
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) h
  rw [pow_succ] at hp
  change windowScale j * 4 ≤ windowScale i at hp
  linarith [windowScale_pos j]

/-- Distinct labels in different windows stay distinct after multiplication
by their window scales. The argument only uses the real window endpoints. -/
theorem injective_scaled_window_roots {n : ℕ} {I : Type*} (p : Fin n → I → ℝ)
    (hp : ∀ j, Injective (p j)) (hw : ∀ j i, p j i ∈ Icc (6:ℝ) 9) :
    Injective (fun (q : Fin n × I) => windowScale q.1 * p q.1 q.2) := by
  rintro ⟨j,i⟩ ⟨l,k⟩ he
  change windowScale j * p j i = windowScale l * p l k at he
  have separate {j l : Fin n} (hj : j < l) (i k : I) : windowScale l * p l k < windowScale j * p j i :=
    (mul_le_mul_of_nonneg_left (hw l k).2 (windowScale_pos l).le).trans_lt
      ((windowScale_separated hj).trans_le (mul_le_mul_of_nonneg_left (hw j i).1 (windowScale_pos j).le))
  rcases lt_trichotomy j l with h | rfl | h
  · exact ((separate h i k).ne he.symm).elim
  · exact Prod.ext rfl (hp _ (mul_left_cancel₀ (windowScale_pos j).ne' he))
  · exact ((separate h k i).ne he).elim

/-- Uniform approximation of both values and ordinary derivatives picks the
same signed brackets for every scale window and perturbation sufficiently
near the limit. It yields `n * (2*n)` distinct scaled input witnesses. -/
theorem stable_window_roots {A : Type*} {L : Filter A} {n : ℕ} (hn : 0 < n)
    (G : A → Fin n → ℝ → ℝ)
    (hc : ∀ᶠ z in L, ∀ j, ContinuousOn (G z j) (Ioo (6:ℝ) 9))
    (hC1 : ∀ η > 0, ∀ᶠ z in L, ∀ j s, s ∈ Icc (6:ℝ) 9 →
      |G z j s-activeSum (12*n) s| < η ∧ |deriv (G z j) s-deriv (activeSum (12*n)) s| < η) :
    ∃ (p : Fin (2*n) → ℝ) (B : SignedBrackets (activeSum (12*n)) 6 9 p), ∀ᶠ z in L,
      (∀ j, ∃ C : SignedBrackets (G z j) 6 9 p, C.left = B.left ∧ C.right = B.right ∧
        C.sign = B.sign ∧ C.margin = B.margin/2) ∧
      ∃ q : Fin n → Fin (2*n) → ℝ, Injective (fun (i : Fin n × Fin (2*n)) => windowScale i.1*q i.1 i.2) ∧
        ∀ j i, q j i ∈ Ioo (B.left i) (B.right i) ∧ G z j (q j i) = 0 ∧ deriv (G z j) (q j i) ≠ 0 := by
  obtain ⟨p,_,_,⟨B⟩⟩ := activePowerSum_brackets hn
  refine ⟨p,B,?_⟩
  filter_upwards [hc,hC1 (B.margin/2) (half_pos B.positive)] with z hz hclose
  have sub (i) : Icc (B.left i) (B.right i) ⊆ Ioo (6:ℝ) 9 := fun x hx =>
    ⟨(B.endpoints i).1.trans_le hx.1,hx.2.trans_lt (B.endpoints i).2.2.2⟩
  let C (j : Fin n) := B.perturb (g := G z j) (fun i s hs => (hclose j s (Ioo_subset_Icc_self (sub i hs))).1)
    (fun i s hs => (hclose j s (Ioo_subset_Icc_self (sub i hs))).2)
  have simple (j : Fin n) := (C j).simple_zeros (fun i => (hz j).mono (sub i))
  choose q hi hq using simple
  exact ⟨fun j => ⟨C j,rfl,rfl,rfl,rfl⟩,q,injective_scaled_window_roots q hi
    (fun j i => Ioo_subset_Icc_self (sub i (Ioo_subset_Icc_self (hq j i).1))),hq⟩

end QuarticHilbert.RootWindows
