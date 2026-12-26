module

public import QuarticHilbert.WindowFamily
public import QuarticHilbert.WindowPolynomial

/-! A common positive scale threshold, all the simple roots of the physical
pencil, and the exact labels on the left of the imaginary axis. -/
@[expose] public noncomputable section
namespace QuarticHilbert.RootWindows

open Set Filter
open scoped Topology ContDiff

def insideIndex {n : ℕ} (j k : Fin n) (b : Bool) : Prop :=
  k = j ∨ k.val+1 = j.val ∧ b = false

theorem limitLabel_sign {n : ℕ} (j k : Fin n) (b : Bool) {s : ℝ} (hs : s ∈ Icc 6 9) :
    (insideIndex j k b → (limitLabel j k b s).re < 0) ∧
    (¬insideIndex j k b → 0 < (limitLabel j k b s).re) := by
  obtain ⟨hlo, hprev, heq, hhi⟩ := realParameter_ranges j k hs
  rcases lt_trichotomy k j with h|rfl|h
  · have hk : k.val < j.val := h
    by_cases h2 : k.val+2 ≤ j.val
    · have hn : k.val+1 ≠ j.val := by omega
      obtain ⟨ha, hab, _⟩ := two_positive (hlo h2).1 (hlo h2).2
      cases b <;> simp [limitLabel, firstLimit, secondLimit, insideIndex, h, h.ne, hn,
        ha, ha.trans hab]
    · have hp : k.val+1 = j.val := by omega
      obtain ⟨hb,ha,_⟩ := opposite_signs (hprev hp).1 (hprev hp).2
      cases b <;> simp [limitLabel, firstLimit, secondLimit, insideIndex, h, h.ne, hp, ha, hb]
  · obtain ⟨ha,hb,_⟩ := active_pair hs.1 hs.2
    cases b <;> simp [limitLabel, firstLimit, secondLimit, insideIndex, heq rfl, ha, hb]
  · obtain ⟨ha,hb,_⟩ := higher_pair (hhi h)
    have hk : j.val < k.val := h
    have hn : k.val+1 ≠ j.val := by omega
    cases b <;> simp [limitLabel, firstLimit, secondLimit, insideIndex, not_lt_of_ge h.le,
      h.ne', hn, ha, hb]

theorem limitLabel_ne_zero {n : ℕ} (j k : Fin n) (b : Bool) {s : ℝ} (hs : s ∈ Icc 6 9) :
    limitLabel j k b s ≠ 0 := by
  cases b
  · exact (indexed_simplePair j k hs).right_ne
  · exact (indexed_simplePair j k hs).left_ne

def physicalRoot {n : ℕ} (j : Fin n) (q : ℝ × ℝ) (i : Fin n × Bool) : ℂ :=
  radius q.1 i.1 * windowRoot j i.1 i.2 q

theorem physicalRoot_eval {n : ℕ} (j : Fin n) (q : ℝ × ℝ) (i : Fin n × Bool)
    (hz : normalizedPencil q.1 j i.1 q.2 (windowRoot j i.1 i.2 q) = 0) :
    (complexPencil n q.1 (window j q.2)).eval (physicalRoot j q i) = 0 := by
  rw [physicalRoot, complexPencil_eval_scaled, hz, mul_zero]

private theorem eventually_unequal_scales {n : ℕ} (j : Fin n) (i v : Fin n × Bool)
    (hlt : i.1 < v.1) {s : ℝ} (hs : s ∈ Icc 6 9) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (0,s), q.1 ≠ 0 → physicalRoot j q i ≠ physicalRoot j q v := by
  have hi := windowRoot_germ j i.1 i.2 hs
  have hv := windowRoot_germ j v.1 v.2 hs
  have hd : v.1.val-i.1.val ≠ 0 := Nat.sub_ne_zero_of_lt hlt
  let scaled : ℝ × ℝ → ℂ := fun q => (q.1:ℂ)^(v.1.val-i.1.val) * windowRoot j i.1 i.2 q
  have hc : ContinuousAt scaled (0,s) :=
    (((Complex.ofRealCLM.continuous.continuousAt.comp continuousAt_fst).pow _).mul hi.2.1.continuousAt)
  have h0 : scaled (0,s) ≠ windowRoot j v.1 v.2 (0,s) := by
    simpa [scaled, hd, hv.1] using (limitLabel_ne_zero j v.1 v.2 hs).symm
  filter_upwards [(hc.ne_iff_eventually_ne hv.2.1.continuousAt).mp h0] with q hq hτ he
  have he' : radius q.1 v.1 * scaled q = radius q.1 v.1 * windowRoot j v.1 v.2 q := by
    simpa only [physicalRoot, radius_ratio (q.1:ℂ) hlt.le, mul_assoc, scaled] using he
  have hr : radius q.1 v.1 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hτ)
  exact hq (mul_left_cancel₀ hr he')

private theorem eventually_injective {n : ℕ} (j : Fin n) {s : ℝ} (hs : s ∈ Icc 6 9) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (0,s), q.1 ≠ 0 → Function.Injective (physicalRoot j q) := by
  have h (i v : Fin n × Bool) : ∀ᶠ q : ℝ × ℝ in 𝓝 (0,s),
      q.1 ≠ 0 → physicalRoot j q i = physicalRoot j q v → i = v := by
    rcases lt_trichotomy i.1 v.1 with hlt|he|hlt
    · exact (eventually_unequal_scales j i v hlt hs).mono fun _ h hτ he => (h hτ he).elim
    · rcases i with ⟨k,a⟩
      rcases v with ⟨l,b⟩
      change k=l at he
      subst l
      by_cases hab : a=b
      · subst b
        exact Eventually.of_forall fun _ _ _ => rfl
      have ha := windowRoot_germ j k a hs
      have hb := windowRoot_germ j k b hs
      have hne : windowRoot j k a (0,s) ≠ windowRoot j k b (0,s) := by
        rw [ha.1,hb.1]
        cases a <;> cases b <;> simp_all only [ne_eq, not_true_eq_false]
        · exact (indexed_simplePair j k hs).distinct.symm
        · exact (indexed_simplePair j k hs).distinct
      filter_upwards [(ha.2.1.continuousAt.ne_iff_eventually_ne hb.2.1.continuousAt).mp hne] with q hq hτ he
      have hr : radius q.1 k ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hτ)
      exact (hq (mul_left_cancel₀ hr he)).elim
    · exact (eventually_unequal_scales j v i hlt hs).mono fun _ h hτ he => (h hτ he.symm).elim
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (h i)] with q hq hτ i v he
  exact hq i v hτ he

private theorem eventually_graded {n : ℕ} (j k : Fin n) (b : Bool) {s : ℝ} (hs : s ∈ Icc 6 9) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (0,s), ContDiffAt ℝ 1 (windowRoot j k b) q ∧
      normalizedPencil q.1 j k q.2 (windowRoot j k b q) = 0 ∧
      ‖physicalRoot j q (k,b)‖ < 1/4 ∧
      (0 < q.1 → (insideIndex j k b → (physicalRoot j q (k,b)).re < 0) ∧
        (¬insideIndex j k b → 0 < (physicalRoot j q (k,b)).re)) := by
  obtain ⟨he, hc, hz, _⟩ := windowRoot_germ j k b hs
  have hrad : Continuous (fun q : ℝ × ℝ => radius q.1 k) :=
    (Complex.ofRealCLM.continuous.comp continuous_fst).pow _
  have hsize := (hrad.continuousAt.mul hc.continuousAt).norm
  have hd : n-k.val ≠ 0 := Nat.sub_ne_zero_of_lt k.isLt
  have hsmall : ∀ᶠ q : ℝ × ℝ in 𝓝 (0,s), ‖physicalRoot j q (k,b)‖ < 1/4 :=
    hsize.eventually_lt continuousAt_const (by simp [radius, hd])
  have hr := Complex.continuous_re.continuousAt.comp hc.continuousAt
  have hsign := limitLabel_sign j k b hs
  have hclass : ∀ᶠ q : ℝ × ℝ in 𝓝 (0,s),
      (insideIndex j k b → (windowRoot j k b q).re < 0) ∧
      (¬insideIndex j k b → 0 < (windowRoot j k b q).re) := by
    by_cases hi : insideIndex j k b
    · filter_upwards [hr.eventually_lt continuousAt_const (he ▸ hsign.1 hi)] with q h
      exact ⟨fun _ => h, fun hn => (hn hi).elim⟩
    · filter_upwards [continuousAt_const.eventually_lt hr (he ▸ hsign.2 hi)] with q h
      exact ⟨fun hy => (hi hy).elim, fun _ => h⟩
  filter_upwards [hc.eventually (by simp), hz, hsmall, hclass] with q hq hzq hsiz hsign
  refine ⟨hq,hzq,hsiz, fun hτ => ?_⟩
  have hpos : 0 < q.1^(n-k.val) := pow_pos hτ _
  have hre : (physicalRoot j q (k,b)).re = q.1^(n-k.val)*(windowRoot j k b q).re := by
    simp only [physicalRoot, radius, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [hre]
  exact ⟨fun hi => mul_neg_of_pos_of_neg hpos (hsign.1 hi), fun hi => mul_pos hpos (hsign.2 hi)⟩

/-- Lemma `lem:roots` on every closed window. The threshold depends on n
alone. Multiset equality gives all roots with multiplicity, and injectivity
gives simplicity. The radius and real-part inequalities determine winding. -/
theorem all_window_roots (n : ℕ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ∈ Ioo 0 τ₀, ∀ j : Fin n, ∀ s ∈ Icc (6:ℝ) 9,
      let q := (τ,s)
      ∃ h : Function.Injective (physicalRoot j q),
        (complexPencil n τ (window j s)).roots =
          (Finset.univ.map ⟨physicalRoot j q,h⟩).val ∧
        ∀ k b, ContDiffAt ℝ 1 (windowRoot j k b) q ∧
          ‖physicalRoot j q (k,b)‖ < 1/4 ∧
          (insideIndex j k b → (physicalRoot j q (k,b)).re < 0) ∧
          (¬insideIndex j k b → 0 < (physicalRoot j q (k,b)).re) := by
  have hall (j : Fin n) : ∀ᶠ τ : ℝ in 𝓝 0, ∀ s ∈ Icc (6:ℝ) 9,
      (0 < τ → Function.Injective (physicalRoot j (τ,s))) ∧
      ∀ k b, ContDiffAt ℝ 1 (windowRoot j k b) (τ,s) ∧
        normalizedPencil τ j k s (windowRoot j k b (τ,s)) = 0 ∧
        ‖physicalRoot j (τ,s) (k,b)‖ < 1/4 ∧
        (0 < τ → (insideIndex j k b → (physicalRoot j (τ,s) (k,b)).re < 0) ∧
          (¬insideIndex j k b → 0 < (physicalRoot j (τ,s) (k,b)).re)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    filter_upwards [eventually_injective j hs, eventually_all.mpr fun k =>
      eventually_all.mpr fun b => eventually_graded j k b hs] with q hq h
    exact ⟨fun hτ => hq hτ.ne',h⟩
  obtain ⟨τ₀,hτ₀,hball⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr hall)
  refine ⟨τ₀,hτ₀, fun τ hτ j s hs => ?_⟩
  have hh := hball (show τ ∈ Metric.ball 0 τ₀ by simpa [Real.dist_eq, abs_of_pos hτ.1] using hτ.2) j s hs
  have hinj := hh.1 hτ.1
  refine ⟨hinj, roots_exhausted j hs.1 τ ⟨_,hinj⟩ (fun i => physicalRoot_eval j _ i (hh.2 i.1 i.2).2.1), ?_⟩
  intro k b
  obtain ⟨hc,_,hd,hk⟩ := hh.2 k b
  exact ⟨hc,hd,hk hτ.1⟩

end QuarticHilbert.RootWindows
