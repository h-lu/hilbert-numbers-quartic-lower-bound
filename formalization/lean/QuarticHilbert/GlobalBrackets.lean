module

public import QuarticHilbert.PhaseBrackets
public import Mathlib.Analysis.Calculus.Deriv.CompMul

/-! Assemble the scaled brackets from `prop:brackets` into a single family
for the original input and original normalization of the contour moment. -/

@[expose] public noncomputable section
namespace QuarticHilbert.RootWindows
open Real Set Function Filter PlanarDynamics
open scoped Topology

/-- Gluing signed brackets from the disjoint pencil windows after a positive
change of input and moment scale. A single positive margin controls all
unscaled endpoint values and all ordinary input derivatives. -/
theorem global_window_brackets {n : ℕ} {I : Type*} (J : ℝ → ℝ) (G : Fin n → ℝ → ℝ)
    (w : Fin n → ℝ) (hw : ∀ j, 0 < w j) (p : Fin n → I → ℝ)
    (B : ∀ j, SignedBrackets (G j) 6 9 (p j))
    (he : ∀ j s, s ∈ Ioo (6:ℝ) 9 → J (windowScale j*s) = w j*G j s) :
    ∃ C : SignedBrackets J 0 (10*4^n) (fun z : Fin n × I => windowScale z.1*p z.1 z.2),
      (∀ j i, C.left (j,i) = windowScale j*(B j).left i ∧ C.right (j,i) = windowScale j*(B j).right i ∧
        C.sign (j,i) = (B j).sign i) := by
  let l := fun z : Fin n × I => windowScale z.1*(B z.1).left z.2
  let u := fun z : Fin n × I => windowScale z.1*(B z.1).right z.2
  have inm (j i) : Icc ((B j).left i) ((B j).right i) ⊆ Ioo (6:ℝ) 9 := fun _ hx =>
    ⟨((B j).endpoints i).1.trans_le hx.1,hx.2.trans_lt ((B j).endpoints i).2.2.2⟩
  have margins (j : Fin n) : ∀ᶠ η in 𝓝 (0:ℝ), η < w j*(B j).margin ∧ η < w j*(B j).margin/windowScale j :=
    (gt_mem_nhds (mul_pos (hw j) (B j).positive)).and
      (gt_mem_nhds (div_pos (mul_pos (hw j) (B j).positive) (windowScale_pos j)))
  have positive : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η := self_mem_nhdsWithin
  obtain ⟨η,hη,hm⟩ := (positive.and ((eventually_all.mpr margins).filter_mono nhdsWithin_le_nhds)).exists
  have between {j : Fin n} {i : I} {x : ℝ} (hx : x ∈ Icc (l (j,i)) (u (j,i))) :
      x/windowScale j ∈ Icc ((B j).left i) ((B j).right i) := by
    exact ⟨(le_div_iff₀ (windowScale_pos j)).2 (by simpa only [l,mul_comm] using hx.1),
      (div_le_iff₀ (windowScale_pos j)).2 (by simpa only [u,mul_comm] using hx.2)⟩
  have sep {j k : Fin n} (hjk : j < k) (i v : I) : u (k,v) < l (j,i) :=
    (mul_lt_mul_of_pos_left ((B k).endpoints v).2.2.2 (windowScale_pos k)).trans
      ((windowScale_separated hjk).trans (mul_lt_mul_of_pos_left ((B j).endpoints i).1 (windowScale_pos j)))
  have disj (z y : Fin n × I) (hne : z ≠ y) : Disjoint (Icc (l z) (u z)) (Icc (l y) (u y)) := by
    obtain ⟨j,i⟩ := z
    obtain ⟨k,v⟩ := y
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases lt_trichotomy j k with hj | rfl | hj
    · exact (sep hj i v).not_ge (hx.1.trans hy.2)
    · exact Set.disjoint_left.mp ((B j).disjoint i v (fun h => hne (Prod.ext rfl h))) (between hx) (between hy)
    · exact (sep hj v i).not_ge (hy.1.trans hx.2)
  have slope (j : Fin n) {s : ℝ} (hs : s ∈ Ioo (6:ℝ) 9) :
      windowScale j * deriv J (windowScale j*s) = w j * deriv (G j) s := by
    have eq : (fun r => J (windowScale j*r)) =ᶠ[𝓝 s] (fun r => w j*G j r) :=
      Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) (fun x hx => he j x hx)
    simpa only [deriv_comp_mul_left,smul_eq_mul,deriv_const_mul_field] using eq.deriv_eq
  refine ⟨⟨l,u,fun z => (B z.1).sign z.2,η,hη,fun z => (B _).orientation z.2,?_,disj,?_,?_,?_⟩,fun _ _ => ⟨rfl,rfl,rfl⟩⟩
  · rintro ⟨j,i⟩
    have e := (B j).endpoints i
    have hs := windowScale_pos j
    have hc : windowScale j ≤ 4^n := pow_le_pow_right₀ (by norm_num) (by omega)
    exact ⟨mul_pos hs (by linarith [e.1]),mul_lt_mul_of_pos_left e.2.1 hs,
      mul_lt_mul_of_pos_left e.2.2.1 hs,(mul_lt_mul_of_pos_left e.2.2.2 hs).trans (by nlinarith)⟩
  · rintro ⟨j,i⟩
    have e := (B j).endpoints i
    change η ≤ -((B j).sign i * J (windowScale j*(B j).left i))
    rw [he j _ (inm j i (left_mem_Icc.mpr (e.2.1.trans e.2.2.1).le))]
    nlinarith [(hm j).1, mul_le_mul_of_nonneg_left ((B j).left_bound i) (hw j).le]
  · rintro ⟨j,i⟩
    have e := (B j).endpoints i
    change η ≤ (B j).sign i * J (windowScale j*(B j).right i)
    rw [he j _ (inm j i (right_mem_Icc.mpr (e.2.1.trans e.2.2.1).le))]
    nlinarith [(hm j).1, mul_le_mul_of_nonneg_left ((B j).right_bound i) (hw j).le]
  · rintro ⟨j,i⟩ x hx
    have h := between hx
    have ds := slope j (inm j i h)
    rw [mul_div_cancel₀ _ (windowScale_pos j).ne'] at ds
    have hmargin := (lt_div_iff₀ (windowScale_pos j)).mp (hm j).2
    apply (le_of_mul_le_mul_right _ (windowScale_pos j) : η ≤ (B j).sign i * deriv J x)
    nlinarith [mul_le_mul_of_nonneg_left ((B j).slope_bound i _ h) (hw j).le,
      congrArg ((B j).sign i * ·) ds]

end QuarticHilbert.RootWindows
