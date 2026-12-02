module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

/-! Qualitative edge regularization for the general-degree pencil, on an
arbitrary compact set of input parameters. -/

@[expose] public noncomputable section

namespace QuarticProbe.EdgeRegularization

open Set Filter
open scoped Topology

abbrev Data := ℝ × ℝ → ℂ

def edgeKernel (p b : Data) (δ t x : ℝ) : ℝ :=
  (b (t,x) * (starRingEnd ℂ) (p (t,x))).im / (Complex.normSq (p (t,x)) + δ^2)

def moment (p b : Bool → Data) (q : ℝ × ℝ) : ℝ :=
  (∫ x in (-1:ℝ)..1, edgeKernel (p false) (b false) q.1 q.2 x) -
  (∫ x in (-1:ℝ)..1, edgeKernel (p true) (b true) q.1 q.2 x)

theorem edgeKernel_zero (p b : Data) (t x : ℝ) :
    edgeKernel p b 0 t x = (b (t,x) / p (t,x)).im := by
  simp [edgeKernel,Complex.div_im,Complex.mul_im]
  ring

theorem moment_zero (p b : Bool → Data) (t : ℝ) :
    moment p b (0,t) =
      (∫ x in (-1:ℝ)..1, (b false (t,x)/p false (t,x)).im) -
      (∫ x in (-1:ℝ)..1, (b true (t,x)/p true (t,x)).im) := by
  simp [moment,edgeKernel_zero]

private def avoids (p : Data) : Set (ℝ × ℝ) :=
  {q | ∀ x ∈ uIcc (-1:ℝ) 1, p (q.2,x) ≠ 0}

private theorem avoids_open (p : Data) (hp : Continuous p) : IsOpen (avoids p) := by
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  apply isCompact_uIcc.eventually_forall_of_forall_eventually
  intro x hx
  have hd : Continuous (fun y : (ℝ × ℝ) × ℝ => p (y.1.2,y.2)) :=
    hp.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  exact hd.continuousAt.eventually_ne (hq x hx)

private theorem edge_integral_c1 (p b : Data) (hp : ContDiff ℝ 1 p) (hb : ContDiff ℝ 1 b) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ => ∫ x in (-1:ℝ)..1, edgeKernel p b q.1 q.2 x) (avoids p) := by
  let A := (ℝ × ℝ) × ℝ
  have hpair : ContDiff ℝ 1 (fun z : A => (z.1.2,z.2)) :=
    (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  have hP := hp.comp hpair
  have hB := hb.comp hpair
  have hconj : ContDiff ℝ 1 (fun z : A => (starRingEnd ℂ) (p (z.1.2,z.2))) :=
    Complex.conjCLE.contDiff.comp hP
  have hnum : ContDiff ℝ 1 (fun z : A => (b (z.1.2,z.2) * (starRingEnd ℂ) (p (z.1.2,z.2))).im) :=
    Complex.imCLM.contDiff.comp (hB.mul hconj)
  have hden : ContDiff ℝ 1 (fun z : A => Complex.normSq (p (z.1.2,z.2)) + z.1.1^2) := by
    simp only [Complex.normSq_eq_norm_sq]
    exact (hP.norm_sq ℝ).add ((contDiff_fst.comp contDiff_fst).pow 2)
  apply ContDiffOn.parametric_intervalIntegral (avoids_open p hp.continuous)
  intro z hz
  exact (hnum.contDiffAt.div hden.contDiffAt (add_pos_of_pos_of_nonneg
    (Complex.normSq_pos.mpr (hz.1 z.2 hz.2)) (sq_nonneg z.1.1)).ne').contDiffWithinAt

/-- Ordinary two-parameter C¹ regularity at zero regularization when both
edges avoid zeros of the pencil at the reference input. -/
theorem moment_c1 (p b : Bool → Data) (hp : ∀ s, ContDiff ℝ 1 (p s))
    (hb : ∀ s, ContDiff ℝ 1 (b s)) (t : ℝ)
    (hn : ∀ s, ∀ x ∈ uIcc (-1:ℝ) 1, p s (t,x) ≠ 0) : ContDiffAt ℝ 1 (moment p b) (0,t) := by
  have h (s : Bool) := (edge_integral_c1 (p s) (b s) (hp s) (hb s)).contDiffAt
    ((avoids_open _ (hp s).continuous).mem_nhds (show (0,t) ∈ avoids (p s) from hn s))
  exact (h false).sub (h true)

private theorem slope_continuousAt {F : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (h : ContDiffAt ℝ 1 F q) :
    ContinuousAt (fun z : ℝ × ℝ => deriv (fun t => F (z.1,t)) z.2) q := by
  have hc := (h.continuousAt_fderiv (by decide)).clm_apply (continuousAt_const (y:=((0,1):ℝ × ℝ)))
  apply hc.congr_of_eventuallyEq
  filter_upwards [h.eventually (by decide)] with z hz
  have da : HasDerivAt (fun t : ℝ => (z.1,t)) (0,1) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  exact ((hz.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z.2 da).deriv

private theorem compare_near {F : ℝ × ℝ → ℝ} {t η : ℝ} (hc : ContinuousAt F (0,t)) (hη : 0 < η) :
    ∀ᶠ q in 𝓝 ((0,t) : ℝ × ℝ), |F q - F (0,q.2)| < η := by
  have hm : Continuous (fun q : ℝ × ℝ => ((0:ℝ),q.2)) := continuous_const.prodMk continuous_snd
  have hs : ContinuousAt (fun q : ℝ × ℝ => F (0,q.2)) (0,t) :=
    hc.comp_of_eq hm.continuousAt rfl
  exact (hc.sub hs).abs.eventually_lt_const (by simpa using hη)

/-- Joint C¹ regularity along the zero slice gives uniform convergence of
both values and ordinary input derivatives on a compact input set. -/
theorem parameter_c1_compact (F : ℝ × ℝ → ℝ) {T : Set ℝ} (hT : IsCompact T)
    (hF : ∀ t ∈ T, ContDiffAt ℝ 1 F (0,t)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ a : ℝ in 𝓝 0, ∀ t ∈ T, |F (a,t) - F (0,t)| < η ∧
      |deriv (fun u => F (a,u)) t - deriv (fun u => F (0,u)) t| < η := by
  apply hT.eventually_forall_of_forall_eventually
  intro t ht
  have h := hF t ht
  exact (compare_near h.continuousAt hη).and (compare_near (slope_continuousAt h) hη)

/-- A single positive rational δ works for both value and input derivative
on every closed bracket, taken together as a compact parameter set. -/
theorem exists_rational_regularization (p b : Bool → Data)
    (hp : ∀ s, ContDiff ℝ 1 (p s)) (hb : ∀ s, ContDiff ℝ 1 (b s))
    {T : Set ℝ} (hT : IsCompact T) (hn : ∀ t ∈ T, ∀ s, ∀ x ∈ uIcc (-1:ℝ) 1, p s (t,x) ≠ 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ t ∈ T,
      |moment p b (δ,t) - moment p b (0,t)| < η ∧
      |deriv (fun u => moment p b (δ,u)) t - deriv (fun u => moment p b (0,u)) t| < η := by
  have he := parameter_c1_compact (moment p b) hT (fun t ht => moment_c1 p b hp hb t (hn t ht)) hη
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨δ,hδ,hl⟩ := exists_rat_btwn hr
  have hd : (δ:ℝ) ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hδ]
    exact hl
  exact ⟨δ,by exact_mod_cast hδ,hball hd⟩

end QuarticProbe.EdgeRegularization
