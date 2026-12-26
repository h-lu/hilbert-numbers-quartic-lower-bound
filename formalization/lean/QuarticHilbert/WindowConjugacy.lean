module

public import QuarticHilbert.WindowExhaustion

/-! Conjugacy, reality and uniform annular bounds for the labeled roots. -/
@[expose] public noncomputable section
namespace QuarticHilbert.RootWindows

open Set Filter
open scoped Topology ContDiff

def conjugateLabel {n : ℕ} (j k : Fin n) (b : Bool) : Bool := if k < j then b else !b

theorem limitLabel_star {n : ℕ} (j k : Fin n) (b : Bool) (s : ℝ) :
    star (limitLabel j k b s) = limitLabel j k (conjugateLabel j k b) s := by
  cases b <;> by_cases h : k < j <;>
    simp [limitLabel, conjugateLabel, firstLimit, secondLimit, h, lower]

theorem normalizedPencil_star {n : ℕ} (j k : Fin n) (τ s : ℝ) (u : ℂ) :
    normalizedPencil τ j k s (star u) = star (normalizedPencil τ j k s u) := by
  have hf (α β : ℝ) (l : Fin n) : normalizedFactor τ α β k l (star u) =
      star (normalizedFactor τ α β k l u) := by
    by_cases h : l < k
    · simp [normalizedFactor,h,scaledQuad, mul_comm]
    · by_cases he : l=k <;> simp [normalizedFactor,h,he,quad,mul_comm]
  have hp (α β : ℝ) : normalizedProduct τ α β k (star u) =
      star (normalizedProduct τ α β k u) := by
    simp only [normalizedProduct, hf, star_prod]
  have ha := hp 10 4
  have hb := hp 1 1
  norm_num at ha hb
  simp [normalizedPencil,ha,hb,window,mul_comm]

/-- A shared threshold suffices to make each real label real and the
positive/negative imaginary labels conjugate on every compact window. -/
theorem all_conjugate (n : ℕ) :
    ∀ᶠ τ : ℝ in 𝓝 0, ∀ j k : Fin n, ∀ b, ∀ s ∈ Icc (6:ℝ) 9,
      star (windowRoot j k b (τ,s)) = windowRoot j k (conjugateLabel j k b) (τ,s) := by
  refine eventually_all.mpr fun j => eventually_all.mpr fun k => eventually_all.mpr fun b => ?_
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro s hs
  have h0 := windowRoot_germ j k b hs
  have h1 := windowRoot_germ j k (conjugateLabel j k b) hs
  have hc : ContinuousAt (fun q => (q,star (windowRoot j k b q))) (0,s) :=
    continuousAt_id.prodMk (continuous_star.continuousAt.comp h0.2.1.continuousAt)
  have ht : Tendsto (fun q => (q,star (windowRoot j k b q))) (𝓝 (0,s))
      (𝓝 ((0,s),limitLabel j k (conjugateLabel j k b) s)) := by
    simpa only [h0.1,limitLabel_star] using hc.tendsto
  filter_upwards [ht h1.2.2.2, h0.2.2.1] with q hq hz
  apply Eq.symm ∘ hq
  rw [normalizedPencil_star,hz,star_zero]

theorem all_annular_bounds (n : ℕ) : ∃ c C : ℝ, 0<c ∧ 0<C ∧
    ∀ᶠ τ : ℝ in 𝓝 0, ∀ j k : Fin n, ∀ b, ∀ s ∈ Icc (6:ℝ) 9,
      c < ‖windowRoot j k b (τ,s)‖ ∧ ‖windowRoot j k b (τ,s)‖ < C ∧
      c < |(windowRoot j k b (τ,s)).re| := by
  have hbounds (j k : Fin n) (b : Bool) : ∀ᶠ e : ℝ in 𝓝 0, ∀ s ∈ Icc (6:ℝ) 9,
      e < |(limitLabel j k b s).re| ∧ e * ‖limitLabel j k b s‖ < 1 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    have hc : ContinuousAt (fun q : ℝ × ℝ => limitLabel j k b q.2) (0,s) := by
      simpa only [Function.comp_def] using! (limitLabel_continuousAt j k b hs).comp
        (f := Prod.snd) (continuousAt_snd (p := ((0:ℝ),s)))
    have hr : ContinuousAt (fun q : ℝ × ℝ => |(limitLabel j k b q.2).re|) (0,s) :=
      (Complex.continuous_re.continuousAt.comp hc).abs
    have he : (limitLabel j k b s).re ≠ 0 := by
      by_cases h : insideIndex j k b
      · exact ((limitLabel_sign j k b hs).1 h).ne
      · exact ((limitLabel_sign j k b hs).2 h).ne'
    have hlo : ∀ᶠ q : ℝ × ℝ in 𝓝 (0,s), q.1 < |(limitLabel j k b q.2).re| :=
      continuousAt_fst.eventually_lt hr (abs_pos.mpr he)
    have hhi : ∀ᶠ q : ℝ × ℝ in 𝓝 (0,s), q.1*‖limitLabel j k b q.2‖ < 1 :=
      (continuousAt_fst.mul hc.norm).eventually_lt continuousAt_const (by simp)
    exact hlo.and hhi
  have hall := eventually_all.mpr fun j => eventually_all.mpr fun k => eventually_all.mpr (hbounds j k)
  obtain ⟨d,hd,hdB⟩ := Metric.mem_nhds_iff.mp hall
  let c := d/2
  have hc : 0 < c := half_pos hd
  have hcref := hdB (show c ∈ Metric.ball 0 d by
    simpa [Real.dist_eq,abs_of_pos hd,c] using half_lt_self hd)
  refine ⟨c,1/c,hc,one_div_pos.mpr hc, eventually_all.mpr fun j => eventually_all.mpr fun k =>
    eventually_all.mpr fun b => ?_⟩
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro s hs
  obtain ⟨hlo,hhi⟩ := hcref j k b s hs
  obtain ⟨he,hreg,_,_⟩ := windowRoot_germ j k b hs
  have hr := (Complex.continuous_re.continuousAt.comp hreg.continuousAt).abs
  have hsgn : ∀ᶠ q : ℝ × ℝ in 𝓝 (0,s), c < |(windowRoot j k b q).re| :=
    continuousAt_const.eventually_lt hr (he ▸ hlo)
  have hmax : ∀ᶠ q : ℝ × ℝ in 𝓝 (0,s), ‖windowRoot j k b q‖ < 1/c :=
    hreg.continuousAt.norm.eventually_lt continuousAt_const
      (he ▸ (lt_div_iff₀ hc).mpr (by simpa [mul_comm] using hhi))
  filter_upwards [hsgn,hmax] with q hl hh
  exact ⟨hl.trans_le (Complex.abs_re_le_norm _),hh,hl⟩

end QuarticHilbert.RootWindows
