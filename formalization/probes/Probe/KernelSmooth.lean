module

public import Probe.FiniteBoxDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smoothness, commuting mixed derivatives and the vertical Fréchet
derivatives used when varying the physical oval. -/

@[expose] public section

open scoped ContDiff

namespace QuarticProbe.BoxPolynomial

theorem smooth_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x v t : E → ℝ} (hx : ContDiff ℝ ∞ x) (hv : ContDiff ℝ ∞ v) (ht : ContDiff ℝ ∞ t)
    (p : Poly) : ContDiff ℝ ∞ (fun z => eval (x z) (v z) (t z) p) := by
  induction p with
  | nil => exact contDiff_const
  | cons ec p ih =>
    rcases ec with ⟨e,c⟩
    exact (contDiff_const.mul (((hx.pow e.x).mul (hv.pow e.v)).mul (ht.pow e.t))).add ih

theorem dt_dv (p : Poly) : dt (dv p) = dv (dt p) := by
  induction p with
  | nil => rfl
  | cons ec p ih =>
    rcases ec with ⟨e,c⟩
    simp only [dt,dv,List.map_cons] at ih ⊢
    rw [ih,mul_right_comm]

end QuarticProbe.BoxPolynomial

namespace QuarticProbe.FiniteBox

open FiniteTrace.Dyadic BoxPolynomial

theorem smooth_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x v t : E → ℝ} (hx : ContDiff ℝ ∞ x) (hv : ContDiff ℝ ∞ v) (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ (fun z => kernel (x z) (v z) (t z)) := by
  simp only [kernel_eq_quotient]
  refine (smooth_eval hx hv ht numerator).div (smooth_eval hx hv ht denominator) ?_
  intro z
  exact ((show 0 < (delta:ℝ)^2 by norm_num [delta]).trans_le (denominator_floor ..)).ne'

theorem smooth_kernelT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x v t : E → ℝ} (hx : ContDiff ℝ ∞ x) (hv : ContDiff ℝ ∞ v) (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ (fun z => kernelT (x z) (v z) (t z)) := by
  refine ((smooth_eval hx hv ht (dt numerator)).sub
    ((smooth_kernel hx hv ht).mul (smooth_eval hx hv ht (dt denominator)))).div
    (smooth_eval hx hv ht denominator) ?_
  intro z
  exact ((show 0 < (delta:ℝ)^2 by norm_num [delta]).trans_le (denominator_floor ..)).ne'

/-- In particular, the v derivative of the parameter derivative is the same
quantity whose coefficient bound was verified in the finite certificate. -/
theorem kernelT_hasDerivAt_v (x v t : ℝ) :
    HasDerivAt (fun w => kernelT x w t) (kernelVT x v t) v := by
  have ha := ((show 0 < (delta:ℝ)^2 by norm_num [delta]).trans_le (denominator_floor x v t)).ne'
  have hn := (hasDerivAt_v (dt numerator) x v t).sub
    ((kernel_hasDerivAt_v x v t).mul (hasDerivAt_v (dt denominator) x v t))
  apply (hn.div (hasDerivAt_v denominator x v t) ha).congr_deriv
  unfold kernelVT kernelT
  dsimp
  rw [dt_dv,dt_dv]
  field_simp
  ring

private theorem vertical_fderiv {k : ℝ × ℝ → ℝ} {b x v : ℝ}
    (hs : ContDiff ℝ ∞ k) (hv : HasDerivAt (fun u => k (x,u)) b v) :
    fderiv ℝ k (x,v) (0,1) = b := by
  have hp : HasDerivAt (fun u : ℝ => (x,u)) (0,1) v := (hasDerivAt_const v x).prodMk (hasDerivAt_id v)
  exact ((hs.differentiable (by simp) (x,v)).hasFDerivAt.comp_hasDerivAt v hp).unique hv

theorem kernel_vertical (x v t : ℝ) :
    fderiv ℝ (fun z : ℝ × ℝ => kernel z.1 z.2 t) (x,v) (0,1) = kernelV x v t :=
  vertical_fderiv (smooth_kernel contDiff_fst contDiff_snd contDiff_const) (kernel_hasDerivAt_v x v t)

theorem kernelT_vertical (x v t : ℝ) :
    fderiv ℝ (fun z : ℝ × ℝ => kernelT z.1 z.2 t) (x,v) (0,1) = kernelVT x v t :=
  vertical_fderiv (smooth_kernelT contDiff_fst contDiff_snd contDiff_const) (kernelT_hasDerivAt_v x v t)

theorem vertical_derivative_bounds (z : ℝ × ℝ) {t : ℝ} (hx : |z.1| ≤ 1)
    (hv : z.2 ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (6:ℝ) 9) :
    |fderiv ℝ (fun p : ℝ × ℝ => kernel p.1 p.2 t) z (0,1)| ≤ 2^301 ∧
    |fderiv ℝ (fun p : ℝ × ℝ => kernelT p.1 p.2 t) z (0,1)| ≤ 2^438 := by
  obtain ⟨x,v⟩ := z
  rw [kernel_vertical,kernelT_vertical]
  obtain ⟨_,h₁,_,h₂⟩ := kernel_majorants (v:=v) (t:=t) hx
    (by simpa [abs_of_nonneg hv.1] using hv.2)
    (by simpa [abs_of_nonneg (show 0 ≤ t by linarith [ht.1])] using ht.2)
  exact ⟨h₁.trans (by exact_mod_cast bound_sizes.1.le),h₂.trans (by exact_mod_cast bound_sizes.2.le)⟩

end QuarticProbe.FiniteBox
