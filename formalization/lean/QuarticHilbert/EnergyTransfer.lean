module

public import QuarticHilbert.MovingOval

/-! Input variation and the diagonal h=σt on the physical ovals of Lemma 4.1. -/

@[expose] public noncomputable section
namespace QuarticHilbert.Oval
open Real Set Filter MeasureTheory Function
open scoped Topology ContDiff Real

/-- First coordinate of the kernel is its independent scalar input. -/
def inputSlope (k : ℝ → Point → ℝ) (t : ℝ) (p : Point) : ℝ :=
  (fderiv ℝ k.uncurry (t,p)) (1,0)

theorem kernel_hasDerivAt_input {k : ℝ → Point → ℝ} (hk : ContDiff ℝ 1 k.uncurry)
    (t : ℝ) (p : Point) : HasDerivAt (fun u => k u p) (inputSlope k t p) t := by
  change HasDerivAt (k.uncurry ∘ fun u : ℝ => (u,p)) ((fderiv ℝ k.uncurry (t,p)) (1,0)) t
  exact (hk.differentiable (by simp) (t,p)).hasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (u,p)) t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t p))

theorem smoothAt_radius {h : ℝ} (hh : h < 1/4) : ContDiffAt ℝ ∞ radius h :=
  (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).sqrt (by
    change (1:ℝ) - 4*h ≠ 0
    linarith)

def familyFlux (k : ℝ → Point → ℝ) (q : Point) := energyFlux (k q.2) q.1

theorem contDiffOn_familyFlux {k : ℝ → Point → ℝ} (hk : ContDiff ℝ 1 k.uncurry) :
    ContDiffOn ℝ 1 (familyFlux k) (Ioo (0:ℝ) (1/4) ×ˢ univ) := by
  let f := fun (q : Point) (θ : ℝ) => k q.2 (boxAngle (radius q.1) θ) * (radius q.1*cos θ)
  apply ContDiffOn.parametric_intervalIntegral (μ := volume) (f := f) (isOpen_Ioo.prod isOpen_univ)
  intro z hz
  have hh : z.1.1 ∈ Ioo (0:ℝ) (1/4) := hz.1.1
  have hr : radius z.1.1 ∈ Ioo 0 1 := ⟨radius_pos hh.2, radius_lt_one hh.1⟩
  have cr : ContDiffAt ℝ 1 (fun w : Point × ℝ => radius w.1.1) z :=
    ((smoothAt_radius hh.2).of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).comp (f := fun w : Point × ℝ => w.1.1) z (contDiffAt_fst.comp z contDiffAt_fst)
  have ca := ((smoothAt_boxAngle (p := (radius z.1.1,z.2)) hr).of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).comp z
    (cr.prodMk contDiffAt_snd)
  apply ContDiffAt.contDiffWithinAt
  exact (hk.contDiffAt.comp z ((contDiffAt_snd.comp z contDiffAt_fst).prodMk ca)).mul
    (cr.mul (Real.contDiff_cos.contDiffAt.comp z contDiffAt_snd))

theorem energyFlux_hasDerivAt_input {k : ℝ → Point → ℝ} (hk : ContDiff ℝ 1 k.uncurry)
    {h : ℝ} (hh : h ∈ Ioo 0 (1/4)) (t : ℝ) :
    HasDerivAt (fun u => energyFlux (k u) h) (energyFlux (inputSlope k t) h) t := by
  let r := radius h
  have hr : r ∈ Ioo 0 1 := ⟨radius_pos hh.2, radius_lt_one hh.1⟩
  let f := fun z : Point => k z.1 (boxAngle r z.2) * (r*cos z.2)
  have bz θ : ContDiffAt ℝ 1 (boxAngle r) θ :=
    ((smoothAt_boxAngle (p := (r,θ)) hr).of_le (by simp)).comp θ (contDiffAt_const.prodMk contDiffAt_id)
  have hf : ContDiff ℝ 1 f := contDiff_iff_contDiffAt.mpr fun z =>
    (hk.contDiffAt.comp z (contDiffAt_fst.prodMk ((bz z.2).comp z contDiffAt_snd))).mul
      (contDiffAt_const.mul (Real.contDiff_cos.contDiffAt.comp z contDiffAt_snd))
  have bc : Continuous (boxAngle r) := continuous_iff_continuousAt.mpr fun θ => (bz θ).continuousAt
  have sc : Continuous (inputSlope k t) :=
    (((hk.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const)
  apply PlanarDynamics.hasDerivAt_parametric_intervalIntegral (f := f) (u := univ)
    (univ_mem) hf.contDiffOn ((sc.comp bc).mul (continuous_const.mul Real.continuous_cos)).continuousOn
  intro θ _
  exact (kernel_hasDerivAt_input hk t (boxAngle r θ)).mul_const (r*cos θ)

/-- Chain rule including the motion of the curve as its scalar input varies. -/
theorem diagonal_energyFlux_hasDerivAt {k : ℝ → Point → ℝ} (hk : ContDiff ℝ 1 k.uncurry)
    (σ t : ℝ) (hh : σ*t ∈ Ioo 0 (1/4)) :
    HasDerivAt (fun u => energyFlux (k u) (σ*u))
      (σ * deriv (energyFlux (k t)) (σ*t) + energyFlux (inputSlope k t) (σ*t)) t := by
  let q := (σ*t,t)
  let A := fderiv ℝ (familyFlux k) q
  have hq : q ∈ Ioo (0:ℝ) (1/4) ×ˢ (univ : Set ℝ) := ⟨hh, mem_univ _⟩
  have dc : ContDiffAt ℝ 1 (familyFlux k) q := (contDiffOn_familyFlux hk).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq)
  have d : HasFDerivAt (familyFlux k) A q := (dc.differentiableAt (by simp)).hasFDerivAt
  have c₁ : HasDerivAt (fun u : ℝ => (u,t)) (1,0) (σ*t) :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ t)
  have c₂ : HasDerivAt (fun u : ℝ => (σ*t,u)) (0,1) t :=
    (hasDerivAt_const _ (σ*t)).prodMk (hasDerivAt_id _)
  have e₁ : deriv (energyFlux (k t)) (σ*t) = A (1,0) := (d.comp_hasDerivAt (l := familyFlux k) (f := fun u : ℝ => (u,t)) (σ*t) c₁).deriv
  have e₂ : energyFlux (inputSlope k t) (σ*t) = A (0,1) :=
    (energyFlux_hasDerivAt_input hk hh t).unique (d.comp_hasDerivAt (l := familyFlux k) (f := fun u : ℝ => (σ*t,u)) t c₂)
  have path : HasDerivAt (fun u : ℝ => (σ*u,u)) (σ,1) t := by
    simpa using ((hasDerivAt_id t).const_mul σ).prodMk (hasDerivAt_id t)
  have eq : (σ,1) = σ • ((1,0) : Point) + ((0,1) : Point) := by ext <;> simp
  have value : A (σ,1) = σ*A (1,0) + A (0,1) := by
    calc
      A (σ,1) = A (σ • ((1,0) : Point) + ((0,1) : Point)) := congrArg A eq
      _ = _ := by rw [map_add, map_smul]; rfl
  rw [e₁, e₂, ← value]
  exact d.comp_hasDerivAt (l := familyFlux k) (f := fun u : ℝ => (σ*u,u)) t path

end QuarticHilbert.Oval
