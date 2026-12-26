module

public import SmoothFirstReturn
public import QuarticHilbert.AngularField

@[expose] public section

/-! The paper's perturbed polynomial form has genuine returns on a shared
neighborhood of every compact set of regular energies. The normalized
displacement is jointly C¹ across the unperturbed parameter. -/

namespace QuarticHilbert.Oval

open Set Filter Function PlanarDynamics QuarticCompanion
open scoped Topology ContDiff
noncomputable section

theorem smoothAt_lowerPoint {h : ℝ} (hh : h < 1/4) : ContDiffAt ℝ 1 lowerPoint h := by
  have hs : 1 - 4*h ≠ 0 := by linarith
  have d : ContDiffAt ℝ 1 (fun u : ℝ => Real.sqrt (1-4*u)) h :=
    ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).sqrt hs)
  exact contDiffAt_const.prodMk ((contDiffAt_const.sub d).div_const 2)

theorem field_lower_transverse {m D : ℕ} (hm : m ≠ 0) (S R : Point → ℝ) {h : ℝ}
    (hh : h < 1/4) (hs : 0 < S (lowerPoint h)) :
    0 < (field m D S R 0 (lowerPoint h)).1 := by
  change 0 < S (lowerPoint h) * _
  apply mul_pos hs
  have e : (hamiltonian m (lowerPoint h)).1 = radius h := by
    simp [hamiltonian, lowerPoint, unshear, hm]
    ring
  rw [e]
  exact radius_pos hh

private theorem energy_lowerPoint {m : ℕ} (hm : m ≠ 0) {h : ℝ} (h0 : 0 < h) (h1 : h < 1/4) :
    energy m (lowerPoint h) = h := (oval_lowerPoint hm h0 h1).2

/-- Discharge the reference-flight, transversality and section hypotheses on
the physical oval. The image of one closed turn is the entire level. -/
theorem regular_reference_solution {m D : ℕ} (hm : m ≠ 0) {h : ℝ}
    (h0 : 0 < h) (h1 : h < 1/4) (S R : Point → ℝ) (hS : Continuous S)
    (hpos : ∀ p, 0 < S p) :
    ∃ T γ, RegularReferenceSolution (field m D S R) lowerPoint lowerSection Prod.fst 0 h T γ ∧
      γ '' Icc 0 T = physicalOval m h ∧
      ∀ k : Point → ℝ, Continuous k →
        (∫ t in 0..T, k (γ t) * (S (γ t) * (hamiltonian m (γ t)).1)) = angularIntegral m h k := by
  obtain ⟨T, hp, γ, hinit, hran, hd, hper, _, havoid, _, hline⟩ :=
    exists_regular_oval_flight_with_integrals hm h0 h1 S hS (fun p _ => hpos p)
  have same : γ T = lowerPoint h := by
    have e := hper.1.2 0
    simpa only [zero_add, hinit] using e
  have trans : fderiv ℝ (@Prod.fst ℝ ℝ) (lowerPoint h) (field m D S R 0 (lowerPoint h)) ≠ 0 := by
    rw [hasFDerivAt_fst.fderiv]
    exact (field_lower_transverse (D := D) hm S R h1 (hpos _)).ne'
  refine ⟨T, γ, ⟨hp, (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)).continuousOn,
    (fun t _ => by simpa only [field_zero] using hd t), hinit, ?_, ?_, ?_, hinit ▸ trans,
    same ▸ trans, havoid⟩, ?_, hline⟩
  · filter_upwards [Ioo_mem_nhds h0 h1] with u hu using lowerPoint_section hu.1 hu.2
  · rw [same]
    exact lowerPoint_section h0 h1
  · rw [same]
    have sl := lowerPoint_section h0 h1
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Ioo_mem_nhds sl.2.1 sl.2.2)]
      with p hp using (fun z => ⟨z, hp⟩)
  · rw [← hran]
    refine Subset.antisymm (image_subset_range _ _) ?_
    rintro p ⟨t, rfl⟩
    obtain ⟨s, hs, he⟩ := hper.1.2.exists_mem_Ico₀ hp t
    exact ⟨s, ⟨hs.1, hs.2.le⟩, he.symm⟩

/-- All section energies in one compact set share a neighborhood of zero in
the perturbation parameter. The actual first-return energy minus its starting
energy equals ε times a C¹ path integral, even at ε=0. -/
theorem compact_energy_first_returns {m D : ℕ} (hm : m ≠ 0) {S R : Point → ℝ}
    (hS : ContDiff ℝ ∞ S) (hR : ContDiff ℝ ∞ R) (hpos : ∀ p, 0 < S p)
    (K : Set ℝ) (hc : IsCompact K) (hK : K ⊆ Ioo 0 (1/4)) :
    ∃ (V : Set ℝ) (U : Set (ℝ × ℝ)) (φ : (ℝ × ℝ) × ℝ → Point) (τ : ℝ × ℝ → ℝ),
      IsOpen V ∧ (0:ℝ) ∈ V ∧ IsOpen U ∧ V ×ˢ K ⊆ U ∧
      ContDiffOn ℝ 1 τ U ∧ ContDiffOn ℝ 1 (fun q => energy m (φ (q, τ q))) U ∧
      ContDiffOn ℝ 1 (fun q => normalizedIntegral m D S R q.1 (fun t => φ (q,t)) (τ q)) U ∧
      (∀ h ∈ K, (fun t => φ ((0,h),t)) '' Icc 0 (τ (0,h)) = physicalOval m h) ∧
      (∀ h ∈ K, normalizedIntegral m D S R 0 (fun t => φ ((0,h),t)) (τ (0,h)) =
        angularIntegral m h (fun p => R p / S p)) ∧
      ∀ q ∈ U, φ (q,0) = lowerPoint q.2 ∧ IsFirstReturn (fun t => φ (q,t)) lowerSection (τ q) ∧
        (∀ t ∈ Icc 0 (τ q), ContDiffAt ℝ 1 φ (q,t) ∧
          HasDerivAt (fun s => φ (q,s)) (field m D S R q.1 (φ (q,t))) t) ∧
        energy m (φ (q,τ q)) - q.2 =
          q.1 * normalizedIntegral m D S R q.1 (fun t => φ (q,t)) (τ q) := by
  classical
  have witnesses (h : ℝ) : ∃ T γ, h ∈ K →
      RegularReferenceSolution (field m D S R) lowerPoint lowerSection Prod.fst 0 h T γ ∧
      γ '' Icc 0 T = physicalOval m h ∧
      (∀ k : Point → ℝ, Continuous k →
        (∫ t in 0..T, k (γ t) * (S (γ t) * (hamiltonian m (γ t)).1)) = angularIntegral m h k) := by
    by_cases hh : h ∈ K
    · obtain ⟨T, γ, d⟩ := regular_reference_solution (D := D) hm (hK hh).1 (hK hh).2 S R hS.continuous hpos
      exact ⟨T, γ, fun _ => d⟩
    · exact ⟨0, fun _ => (0,0), fun h' => (hh h').elim⟩
  choose T γ href using witnesses
  obtain ⟨V, W, φ, τ, hV, hv, hW, hprod, hτ, hend, hbase, hdata⟩ :=
    exists_firstReturn_of_compact_reference_solutions (field m D S R) (smooth_field m D hS hR)
      lowerPoint lowerSection Prod.fst contDiff_fst (fun _ h => h.1) 0 K hc
      (fun _ h => smoothAt_lowerPoint (hK h).2) T γ (fun b hb => (href b hb).1)
  let U := W ∩ Prod.snd ⁻¹' Ioo (0:ℝ) (1/4)
  have ho : IsOpen U := hW.inter (isOpen_Ioo.preimage continuous_snd)
  have sub : U ⊆ W := inter_subset_left
  have ht := hτ.mono sub
  let Ω := {z : (ℝ × ℝ) × ℝ | z.1 ∈ U ∧ z.2 ∈ Icc 0 (τ z.1)}
  have hφ : ContDiffOn ℝ 1 φ Ω := fun z hz =>
    ((hdata _ (sub hz.1)).2.2.1 _ hz.2).1.contDiffWithinAt
  have stay (q : ℝ × ℝ) (hq : q ∈ U) (u : ℝ) (hu : u ∈ Icc 0 1) : (q,u*τ q) ∈ Ω := by
    have hp := (hdata _ (sub hq)).2.1.positive.le
    exact ⟨hq, mul_nonneg hu.1 hp, (mul_le_mul_of_nonneg_right hu.2 hp).trans_eq (one_mul _)⟩
  refine ⟨V, U, φ, τ, hV, hv, ho, (fun q hq => ⟨hprod hq, hK hq.2⟩), ht,
    ((smooth_energy m).of_le (by simp)).comp_contDiffOn (hend.mono sub),
    contDiffOn_normalizedIntegral hS hR hpos ho hφ ht stay, ?_, ?_, ?_⟩
  · intro h hh
    obtain ⟨hT, hγ⟩ := hbase h hh
    rw [hT, ← (href h hh).2.1]
    exact Set.EqOn.image_eq hγ
  · intro h hh
    obtain ⟨hT, hγ⟩ := hbase h hh
    rw [hT]
    simp only [normalizedIntegral, zero_mul, sub_zero]
    refine Eq.trans (intervalIntegral.integral_congr ?_) ((href h hh).2.2 _
      (hR.continuous.div hS.continuous (fun p => (hpos p).ne')))
    intro t ht
    rw [uIcc_of_le (href h hh).1.positive.le] at ht
    dsimp only
    rw [hγ t ht]
    rfl
  · intro q hq
    obtain ⟨hi, first, ode, _⟩ := hdata q (sub hq)
    refine ⟨hi, first, ode, ?_⟩
    have ed := energy_displacement first.positive.le hS.continuous hR.continuous
      (fun t _ => hpos (φ (q,t))) (fun t ht => (ode t ht).2)
    simpa only [hi, energy_lowerPoint hm hq.2.1 hq.2.2] using ed

end
end QuarticHilbert.Oval
