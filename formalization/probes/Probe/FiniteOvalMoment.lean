module

public import Probe.AngularBudget
public import Probe.FiniteBoundary
public import Probe.FieldKernel
public import QuarticHilbert.DiagonalBounds

/-! The three simple zeros of the moving-oval moment on positive energies. -/

@[expose] public noncomputable section

namespace QuarticProbe.FiniteBox

open QuarticHilbert.Oval FiniteTrace FiniteTrace.Dyadic Set
open QuarticHilbert.Field
open scoped ContDiff

def independentKernel (t : ℝ) (p : Point) : ℝ := kernel p.1 p.2 t

def diagonalMoment (t : ℝ) : ℝ := energyFlux (independentKernel t) ((sigma:ℝ)*t)

theorem independentKernel_smooth : ContDiff ℝ ∞ (Function.uncurry independentKernel) :=
  smooth_kernel (contDiff_fst.comp contDiff_snd) (contDiff_snd.comp contDiff_snd) contDiff_fst

theorem inputSlope_eq (t : ℝ) :
    inputSlope independentKernel t = (fun p : Point => kernelT p.1 p.2 t) := by
  funext p
  exact (kernel_hasDerivAt_input (independentKernel_smooth.of_le (by simp)) t p).unique
    (kernel_hasDerivAt_t p.1 p.2 t)

theorem positiveEnergy (t : ℝ) (ht : t ∈ Icc (6:ℝ) 9) :
    (sigma:ℝ)*t ∈ Ioo (0:ℝ) (1/4) := by
  have hs : (0:ℝ) < (sigma:ℝ) := Rat.cast_pos.mpr (by decide +kernel)
  have hq : sigma*9 < 1/4 := by decide +kernel
  have h : (sigma:ℝ)*9 < 1/4 := by
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_lt (K:=ℝ)).2 hq
  exact ⟨mul_pos hs (by linarith [ht.1]),(mul_le_mul_of_nonneg_left ht.2 hs.le).trans_lt h⟩

theorem diagonalMoment_errors (t : ℝ) (ht : t ∈ Icc (6:ℝ) 9) :
    |diagonalMoment t - boundaryMoment t| < (1/2:ℝ)^89 ∧
    |deriv diagonalMoment t - deriv boundaryMoment t| < (1/2:ℝ)^76 := by
  have hv (p : Point) (hp : p ∈ box) := vertical_derivative_bounds (t:=t) p
    (abs_le.mpr ⟨by nlinarith [hp.1],by nlinarith [hp.1]⟩) ⟨hp.2.1.le,hp.2.2.le⟩ ht
  have hs : (0:ℝ) < (sigma:ℝ) := Rat.cast_pos.mpr (by decide +kernel)
  have hk := independentKernel_smooth.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
  have hₜ : ContDiff ℝ 1 (inputSlope independentKernel t) := by
    rw [inputSlope_eq]
    exact (smooth_kernelT contDiff_fst contDiff_snd contDiff_const).of_le (by simp)
  obtain ⟨h₀,h₁⟩ := diagonal_energyFlux_errors hk hs (show 0 < t by linarith [ht.1])
    (positiveEnergy t ht).2 hₜ (fun p hp => (hv p hp).1)
    (fun p hp => by rw [inputSlope_eq]; exact (hv p hp).2)
  change |diagonalMoment t - regularBoundary t| ≤ _ at h₀
  change |deriv diagonalMoment t - deriv regularBoundary t| ≤ _ at h₁
  obtain ⟨g₀,g₁⟩ := regularBoundary_errors t ht
  obtain ⟨b₀,b₁⟩ := angular_budgets t ht
  constructor
  · apply ((abs_sub_le _ _ _).trans (add_le_add h₀ g₀)).trans_lt
    rwa [add_comm]
  · apply ((abs_sub_le _ _ _).trans (add_le_add h₁ g₁)).trans_lt
    rwa [add_comm _ (edgeSlope:ℝ),← add_assoc]

private theorem inWindow {t : ℝ} (h : t ∈ bracketSet) : t ∈ Icc (6:ℝ) 9 := by
  rcases h with (h | h) | h <;> constructor <;> linarith [h.1,h.2]

theorem regularBoundary_three_simple_zeros :
    UniqueSimpleZero regularBoundary 6 (49/8) ∧ UniqueSimpleZero regularBoundary (27/4) (55/8) ∧
      UniqueSimpleZero regularBoundary (67/8) (17/2) := by
  apply three_simple_zeros_of_boundary_errors
  · intro t ht
    exact (regularBoundary_hasDerivAt t (inWindow ht)).continuousAt.continuousWithinAt
  · intro t ht
    exact (regularBoundary_errors t (inWindow ht)).1.trans_lt (by
      exact_mod_cast (show edgeValue < margin by decide +kernel))
  · intro t ht
    exact (regularBoundary_errors t (inWindow ht)).2.trans_lt (by
      exact_mod_cast (show edgeSlope < margin by decide +kernel))

/-- At the actual positive energy h=σt, the ordinary derivative is nonzero
and the zero is unique in each of the three certified intervals. -/
theorem diagonalMoment_three_simple_zeros :
    UniqueSimpleZero diagonalMoment 6 (49/8) ∧ UniqueSimpleZero diagonalMoment (27/4) (55/8) ∧
      UniqueSimpleZero diagonalMoment (67/8) (17/2) := by
  apply three_simple_zeros_of_boundary_errors
  · intro t ht
    exact (diagonal_energyFlux_hasDerivAt (independentKernel_smooth.of_le (by simp))
      (sigma:ℝ) t (positiveEnergy t (inWindow ht))).continuousAt.continuousWithinAt
  · intro t ht
    exact (diagonalMoment_errors t (inWindow ht)).1.trans (by norm_num [margin])
  · intro t ht
    exact (diagonalMoment_errors t (inWindow ht)).2.trans (by norm_num [margin])

/-- The angular integral along the actual regular oval in phase coordinates.
Its integrand uses the rational polynomial numerator and speed of the field. -/
def physicalMoment (h : ℝ) : ℝ := angularIntegral 6 h (fun p =>
  atPoint p (perturbationPoly 6 1 (1/4) sigma) / atPoint p (speedPoly 6 1 (1/4) sigma delta))

theorem physicalMoment_eq_diagonal (h : ℝ) (hh : h ∈ Ioo (0:ℝ) (1/4)) :
    physicalMoment h = diagonalMoment (h/(sigma:ℝ)) := by
  have hs : (sigma:ℝ) ≠ 0 := (Rat.cast_pos.mpr (by decide +kernel) : (0:ℝ) < (sigma:ℝ)).ne'
  have cancel : (sigma:ℝ)*(h/(sigma:ℝ)) = h := by field_simp
  unfold physicalMoment diagonalMoment energyFlux angularIntegral lineFlux
  rw [cancel]
  apply intervalIntegral.integral_congr
  intro θ _
  have hz : physicalAngle 6 (radius h) θ ∈ physicalOval 6 h :=
    range_physicalAngle 6 hh.1 hh.2 ▸ mem_range_self θ
  have he : boxEnergy (boxAngle (radius h) θ) = h := by
    simpa only [physicalAngle,energy_shear,boxAngle] using hz.2
  let z := boxAngle (radius h) θ
  have hi := field_kernel z.1 z.2
  change _ / _ * _ = independentKernel (h/(sigma:ℝ)) z * _
  exact congrArg (fun a : ℝ => a*((radius h)*Real.cos θ))
    (hi.trans (congrArg (fun e : ℝ => kernel z.1 z.2 (e/(sigma:ℝ))) he))

private theorem scaleZero {a b : ℝ} (hab : Icc a b ⊆ Icc (6:ℝ) 9)
    (hz : UniqueSimpleZero diagonalMoment a b) :
    UniqueSimpleZero physicalMoment ((sigma:ℝ)*a) ((sigma:ℝ)*b) := by
  have hs : (0:ℝ) < (sigma:ℝ) := Rat.cast_pos.mpr (by decide +kernel)
  obtain ⟨u,hu,hu₀,hu₁,unique⟩ := hz
  let σ : ℝ := sigma
  have hh := positiveEnergy u (hab ⟨hu.1.le,hu.2.le⟩)
  have cancel : σ*u/σ = u := by field_simp [show σ ≠ 0 from hs.ne']
  have eq : physicalMoment =ᶠ[nhds (σ*u)] (fun h => diagonalMoment (h/σ)) := by
    filter_upwards [Ioo_mem_nhds hh.1 hh.2] with h hreg using physicalMoment_eq_diagonal h hreg
  have de : HasDerivAt diagonalMoment (deriv diagonalMoment u) (σ*u/σ) := by
    rw [cancel]; exact (differentiableAt_of_deriv_ne_zero hu₁).hasDerivAt
  have d := (de.comp (σ*u) ((hasDerivAt_id (σ*u)).div_const σ)).congr_of_eventuallyEq eq
  refine ⟨σ*u,⟨mul_lt_mul_of_pos_left hu.1 hs,mul_lt_mul_of_pos_left hu.2 hs⟩,
    eq.eq_of_nhds.trans ((congrArg diagonalMoment cancel).trans hu₀),?_,?_⟩
  · rw [d.deriv]
    exact mul_ne_zero hu₁ (div_ne_zero one_ne_zero hs.ne')
  · intro y hy hy₀
    have hy' : y/σ ∈ Icc a b := ⟨(le_div_iff₀ hs).mpr (by linarith [hy.1]),
      (div_le_iff₀ hs).mpr (by linarith [hy.2])⟩
    have hcy : (sigma:ℝ)*(y/σ) = y := by change σ*(y/σ) = y; field_simp [show σ ≠ 0 from hs.ne']
    have yreg := positiveEnergy (y/σ) (hab hy')
    rw [hcy] at yreg
    have hy_eq := unique _ hy' ((physicalMoment_eq_diagonal y yreg).symm.trans hy₀)
    rw [← hy_eq,hcy]

/-- Three distinct simple zeros in the regular positive-energy brackets
of the exact degree-78 field; uniqueness includes both endpoints. -/
theorem physicalMoment_three_simple_zeros :
    UniqueSimpleZero physicalMoment ((sigma:ℝ)*6) ((sigma:ℝ)*(49/8)) ∧
    UniqueSimpleZero physicalMoment ((sigma:ℝ)*(27/4)) ((sigma:ℝ)*(55/8)) ∧
    UniqueSimpleZero physicalMoment ((sigma:ℝ)*(67/8)) ((sigma:ℝ)*(17/2)) := by
  obtain ⟨h₁,h₂,h₃⟩ := diagonalMoment_three_simple_zeros
  exact ⟨scaleZero (fun _ h => ⟨h.1,by linarith [h.2]⟩) h₁,
    scaleZero (fun _ h => ⟨by linarith [h.1],by linarith [h.2]⟩) h₂,
    scaleZero (fun _ h => ⟨by linarith [h.1],by linarith [h.2]⟩) h₃⟩

/-- Ordered, distinct regular energy levels for simultaneous persistence. -/
theorem three_regular_energies :
    ∃ h : Fin 3 → ℝ, StrictMono h ∧ ∀ i, 0 < h i ∧ h i < 1/4 ∧
      physicalMoment (h i) = 0 ∧ deriv physicalMoment (h i) ≠ 0 := by
  obtain ⟨⟨a,ha,va,da,_⟩,⟨b,hb,vb,db,_⟩,⟨c,hc,vc,dc,_⟩⟩ := physicalMoment_three_simple_zeros
  have hs : (0:ℝ) < (sigma:ℝ) := Rat.cast_pos.mpr (by decide +kernel)
  have hm := (positiveEnergy 9 (by constructor <;> norm_num)).2
  refine ⟨![a,b,c],Fin.strictMono_iff_lt_succ.mpr ?_,?_⟩
  · intro i
    fin_cases i
    · change a < b
      linarith [ha.2,hb.1]
    · change b < c
      linarith [hb.2,hc.1]
  · intro i
    fin_cases i
    · exact ⟨by change 0 < a; linarith [ha.1],by change a < _; linarith [ha.2],va,da⟩
    · exact ⟨by change 0 < b; linarith [hb.1],by change b < _; linarith [hb.2],vb,db⟩
    · exact ⟨by change 0 < c; linarith [hc.1],by change c < _; linarith [hc.2],vc,dc⟩

end QuarticProbe.FiniteBox
