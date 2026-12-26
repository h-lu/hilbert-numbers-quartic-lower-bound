module

public import Probe.LiftedMoment
public import QuarticHilbert.DiagonalBounds

/-! Simultaneous rational regularization and energy scaling for the full
polynomial family, at arbitrary m,n and any finite union of compact windows. -/

@[expose] public noncomputable section

namespace QuarticProbe.LiftedMoment

open QuarticHilbert.Oval Set Filter
open scoped ContDiff Topology

private theorem continuous_vertical {k : ℝ → Point → ℝ} (hk : ContDiff ℝ 1 k.uncurry) :
    Continuous (fun q : ℝ × Point => (fderiv ℝ (k q.1) q.2) (0,1)) := by
  have h : ContDiff ℝ 1 (Function.uncurry (fun q : ℝ × Point => k q.1)) :=
    hk.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have hd : ContDiff ℝ 0 (fun q : ℝ × Point => fderiv ℝ (k q.1) q.2) :=
    h.fderiv (f:=fun q : ℝ × Point => k q.1) contDiff_snd (by simp)
  exact (hd.clm_apply contDiff_const).continuous

private theorem vertical_bound {k : ℝ → Point → ℝ} (hk : ContDiff ℝ 1 k.uncurry)
    {T : Set ℝ} (hT : IsCompact T) :
    ∃ B : ℝ, ∀ t ∈ T, ∀ p ∈ box, |(fderiv ℝ (k t) p) (0,1)| ≤ B := by
  have compact : IsCompact (T ×ˢ (Icc (-1:ℝ) 1 ×ˢ Icc (0:ℝ) 1)) :=
    hT.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨B,hB⟩ := compact.bddAbove_image (continuous_vertical hk).abs.continuousOn
  refine ⟨B,?_⟩
  intro t ht p hp
  apply hB
  exact ⟨(t,p),⟨ht,⟨by nlinarith [hp.1],by nlinarith [hp.1]⟩,hp.2.1.le,hp.2.2.le⟩,rfl⟩

/-- On a compact positive input set, a single rational scale controls the
moving-oval value and ordinary input derivative for every member. -/
theorem small_energy_scale {k : ℝ → Point → ℝ} (hk : ContDiff ℝ ∞ k.uncurry)
    {T : Set ℝ} (hT : IsCompact T) (hp : ∀ t ∈ T, 0 < t) {η : ℝ} (hη : 0 < η) :
    ForSmallRational (fun σ => ∀ t ∈ T, (σ:ℝ)*t ∈ Ioo (0:ℝ) (1/4) ∧
      |energyFlux (k t) ((σ:ℝ)*t) - edgeFlux (k t)| < η ∧
      |deriv (fun u => energyFlux (k u) ((σ:ℝ)*u)) t - deriv (fun u => edgeFlux (k u)) t| < η) := by
  have hk₁ : ContDiff ℝ 1 k.uncurry := hk.of_le (by simp)
  have hK : ContDiff ℝ 1 (inputSlope k).uncurry :=
    (hk.fderiv_right (show (1:ℕ∞ω)+1 ≤ ∞ by simp)).clm_apply contDiff_const
  obtain ⟨B,hB⟩ := vertical_bound hk₁ hT
  obtain ⟨C,hC⟩ := vertical_bound hK hT
  have small : ∀ᶠ a : ℝ in 𝓝 0, ∀ t ∈ T, a*t < 1/4 ∧
      2*Real.pi*B*Real.sqrt (a*t) < η ∧
      2*Real.pi*C*Real.sqrt (a*t) + Real.pi*B*Real.sqrt (a/t) < η := by
    apply hT.eventually_forall_of_forall_eventually
    intro t ht
    have hnt := (hp t ht).ne'
    have e : ContinuousAt (fun q : ℝ × ℝ => q.1*q.2) (0,t) := by fun_prop
    have v : ContinuousAt (fun q : ℝ × ℝ => 2*Real.pi*B*Real.sqrt (q.1*q.2)) (0,t) := by fun_prop
    have d : ContinuousAt (fun q : ℝ × ℝ => 2*Real.pi*C*Real.sqrt (q.1*q.2) +
      Real.pi*B*Real.sqrt (q.1/q.2)) (0,t) := by fun_prop (disch := exact hnt)
    exact (e.eventually_lt_const (by norm_num)).and ((v.eventually_lt_const (by simpa using hη)).and
      (d.eventually_lt_const (by simpa using hη)))
  apply (ForSmallRational.of_nhds small).mono
  intro σ hσ H t ht
  have hσr : (0:ℝ) < (σ:ℝ) := by exact_mod_cast hσ
  obtain ⟨hh,ev,ed⟩ := H t ht
  have hslope : ContDiff ℝ 1 (inputSlope k t) := hK.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨v,d⟩ := diagonal_energyFlux_errors hk₁ hσr (hp t ht) hh hslope (hB t ht) (hC t ht)
  exact ⟨⟨mul_pos hσr (hp t ht),hh⟩,v.trans_lt ev,d.trans_lt ed⟩

theorem exists_energy_scale {k : ℝ → Point → ℝ} (hk : ContDiff ℝ ∞ k.uncurry)
    {T : Set ℝ} (hT : IsCompact T) (hp : ∀ t ∈ T, 0 < t) {η : ℝ} (hη : 0 < η) :
    ∃ σ : ℚ, 0 < σ ∧ ∀ t ∈ T, (σ:ℝ)*t ∈ Ioo (0:ℝ) (1/4) ∧
      |energyFlux (k t) ((σ:ℝ)*t) - edgeFlux (k t)| < η ∧
      |deriv (fun u => energyFlux (k u) ((σ:ℝ)*u)) t - deriv (fun u => edgeFlux (k u)) t| < η :=
  (small_energy_scale hk hT hp hη).exists_pos

/-- Lemma 4.1 for the actual rational pencil and field. The hypotheses are
compactness, positive inputs, and clearance of the contour. The error is
measured against the contour moment at the original input t, including its
ordinary derivative at endpoints of T. -/
theorem small_physical_approximation (m n : ℕ) (τ : ℚ) {T : Set ℝ} (hT : IsCompact T)
    (hp : ∀ t ∈ T, 0 < t)
    (hn : ∀ t ∈ T, PencilRegularization.Clear (polynomialA n τ) (polynomialB n τ) t)
    {η : ℝ} (hη : 0 < η) :
    ForSmallRational (fun δ => ForSmallRational (fun σ => ∀ t ∈ T, (σ:ℝ)*t ∈ Ioo (0:ℝ) (1/4) ∧
      |fieldMoment m n τ σ δ ((σ:ℝ)*t) - PencilRegularization.residueMoment
        (polynomialA n τ) (polynomialB n τ) (12*n) t| < η ∧
      |deriv (fun u => fieldMoment m n τ σ δ ((σ:ℝ)*u)) t - deriv (PencilRegularization.residueMoment
        (polynomialA n τ) (polynomialB n τ) (12*n)) t| < η)) := by
  apply (small_edge_regularization m n τ hT hn (half_pos hη)).mono
  intro δ hδ E
  apply (small_energy_scale (smooth_kernel m n τ δ hδ.ne') hT hp (half_pos hη)).mono
  intro σ hσ D t ht
  obtain ⟨reg,dv,dd⟩ := D t ht
  obtain ⟨ev,ed⟩ := E t ht
  have hσr : (σ:ℝ) ≠ 0 := by exact_mod_cast hσ.ne'
  have e : (fun u => fieldMoment m n τ σ δ ((σ:ℝ)*u)) =ᶠ[𝓝 t]
      (fun u => energyFlux (kernel m n τ δ u) ((σ:ℝ)*u)) := by
    have hcont : Continuous (fun u : ℝ => (σ:ℝ)*u) := continuous_const.mul continuous_id
    filter_upwards [hcont.continuousAt.eventually (Ioo_mem_nhds reg.1 reg.2)] with u hu
    rw [fieldMoment_eq m n τ σ δ hu,show (σ:ℝ)*u/(σ:ℝ) = u by field_simp]
  refine ⟨reg,?_,?_⟩
  · have eq : fieldMoment m n τ σ δ ((σ:ℝ)*t) = energyFlux (kernel m n τ δ t) ((σ:ℝ)*t) :=
      e.eq_of_nhds
    rw [eq]
    exact (abs_sub_le _ _ _).trans_lt ((add_lt_add dv ev).trans_eq (add_halves η))
  · rw [e.deriv_eq]
    exact (abs_sub_le _ _ _).trans_lt ((add_lt_add dd ed).trans_eq (add_halves η))

theorem exists_physical_approximation (m n : ℕ) (τ : ℚ) {T : Set ℝ} (hT : IsCompact T)
    (hp : ∀ t ∈ T, 0 < t)
    (hn : ∀ t ∈ T, PencilRegularization.Clear (polynomialA n τ) (polynomialB n τ) t)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ σ : ℚ, 0 < δ ∧ 0 < σ ∧ ∀ t ∈ T, (σ:ℝ)*t ∈ Ioo (0:ℝ) (1/4) ∧
      |fieldMoment m n τ σ δ ((σ:ℝ)*t) - PencilRegularization.residueMoment
        (polynomialA n τ) (polynomialB n τ) (12*n) t| < η ∧
      |deriv (fun u => fieldMoment m n τ σ δ ((σ:ℝ)*u)) t - deriv (PencilRegularization.residueMoment
        (polynomialA n τ) (polynomialB n τ) (12*n)) t| < η := by
  obtain ⟨δ,hδ,H⟩ := (small_physical_approximation m n τ hT hp hn hη).exists_pos
  obtain ⟨σ,hσ,h⟩ := H.exists_pos
  exact ⟨δ,σ,hδ,hσ,h⟩

end QuarticProbe.LiftedMoment
