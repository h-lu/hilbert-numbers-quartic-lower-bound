module

public import Probe.FiniteBoxBounds

/-! Derivative bounds of the actual regularized kernel throughout the closed
(x,v,t) box in the degree-78 appendix. All derivatives are ordinary derivatives
with the other variables held independent. -/

@[expose] public section

namespace QuarticProbe.FiniteBox

open QuarticProbe.FiniteTrace.Dyadic
open BoxPolynomial (eval dv dt mass abs_eval_le_mass hasDerivAt_v hasDerivAt_t)

private theorem deltaSq_pos : 0 < (delta : ℝ)^2 := by norm_num [delta]

theorem denominator_floor (x v t : ℝ) : (delta : ℝ)^2 ≤ eval x v t denominator := by
  rw [denominator_correct]
  exact le_add_of_nonneg_left (Complex.normSq_nonneg _)

noncomputable def kernelV (x v t : ℝ) : ℝ :=
  (eval x v t (dv numerator) - kernel x v t * eval x v t (dv denominator)) / eval x v t denominator

noncomputable def kernelT (x v t : ℝ) : ℝ :=
  (eval x v t (dt numerator) - kernel x v t * eval x v t (dt denominator)) / eval x v t denominator

noncomputable def kernelVT (x v t : ℝ) : ℝ :=
  (eval x v t (dt (dv numerator))
    - kernelV x v t * eval x v t (dt denominator)
    - kernelT x v t * eval x v t (dv denominator)
    - kernel x v t * eval x v t (dt (dv denominator))) / eval x v t denominator

theorem kernel_hasDerivAt_v (x v t : ℝ) :
    HasDerivAt (fun w => kernel x w t) (kernelV x v t) v := by
  have ha := (deltaSq_pos.trans_le (denominator_floor x v t)).ne'
  have hh := (hasDerivAt_v numerator x v t).div (hasDerivAt_v denominator x v t) ha
  apply (hh.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun w => kernel_eq_quotient x w t))).congr_deriv
  unfold kernelV
  rw [kernel_eq_quotient]
  field_simp

theorem kernel_hasDerivAt_t (x v t : ℝ) :
    HasDerivAt (fun w => kernel x v w) (kernelT x v t) t := by
  have ha := (deltaSq_pos.trans_le (denominator_floor x v t)).ne'
  have hh := (hasDerivAt_t numerator x v t).div (hasDerivAt_t denominator x v t) ha
  apply (hh.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun w => kernel_eq_quotient x v w))).congr_deriv
  unfold kernelT
  rw [kernel_eq_quotient]
  field_simp

theorem kernelV_hasDerivAt_t (x v t : ℝ) :
    HasDerivAt (fun w => kernelV x v w) (kernelVT x v t) t := by
  have ha := (deltaSq_pos.trans_le (denominator_floor x v t)).ne'
  have hn := (hasDerivAt_t (dv numerator) x v t).sub
    ((kernel_hasDerivAt_t x v t).mul (hasDerivAt_t (dv denominator) x v t))
  apply (hn.div (hasDerivAt_t denominator x v t) ha).congr_deriv
  unfold kernelVT kernelV
  dsimp
  field_simp
  ring

private theorem abs_div_bound {u a M d : ℝ} (hu : |u| ≤ M) (hd : 0 < d) (ha : d ≤ a) :
    |u/a| ≤ M/d := by
  rw [abs_div,abs_of_pos (hd.trans_le ha)]
  exact div_le_div₀ ((abs_nonneg _).trans hu) hu hd ha

private theorem abs_sub_mul_bound {f g d F G D : ℝ} (hf : |f| ≤ F) (hg : |g| ≤ G)
    (hd : |d| ≤ D) : |f-g*d| ≤ F + G*D := by
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add hf (mul_le_mul hg hd (abs_nonneg _) ((abs_nonneg _).trans hg))

/-- The rational majorants bound all four derivative expressions simultaneously. -/
theorem kernel_majorants {x v t : ℝ} (hx : |x| ≤ 1) (hv : |v| ≤ 1) (ht : |t| ≤ 9) :
    |kernel x v t| ≤ kernelBound ∧ |kernelV x v t| ≤ vBound ∧
      |kernelT x v t| ≤ tBound ∧ |kernelVT x v t| ≤ mixedBound := by
  have h (p : BoxPolynomial.Poly) : |eval x v t p| ≤ (mass p : ℝ) :=
    abs_eval_le_mass p hx hv ht
  have quotient {u M : ℝ} (hu : |u| ≤ M) :
      |u / eval x v t denominator| ≤ M / (delta : ℝ)^2 :=
    abs_div_bound hu deltaSq_pos (denominator_floor x v t)
  have h₀ : |kernel x v t| ≤ kernelBound := by
    rw [kernel_eq_quotient]
    simpa only [kernelBound,Rat.cast_div,Rat.cast_pow] using quotient (h numerator)
  have hᵥ : |kernelV x v t| ≤ vBound := by
    simpa only [kernelV,vBound,Rat.cast_div,Rat.cast_pow,Rat.cast_add,Rat.cast_mul] using
      quotient (abs_sub_mul_bound (h (dv numerator)) h₀ (h (dv denominator)))
  have hₜ : |kernelT x v t| ≤ tBound := by
    simpa only [kernelT,tBound,Rat.cast_div,Rat.cast_pow,Rat.cast_add,Rat.cast_mul] using
      quotient (abs_sub_mul_bound (h (dt numerator)) h₀ (h (dt denominator)))
  refine ⟨h₀,hᵥ,hₜ,?_⟩
  simpa only [kernelVT,mixedBound,Rat.cast_div,Rat.cast_pow,Rat.cast_add,Rat.cast_mul] using
    quotient (abs_sub_mul_bound (abs_sub_mul_bound
      (abs_sub_mul_bound (h (dt (dv numerator))) hᵥ (h (dt denominator)))
      hₜ (h (dv denominator))) h₀ (h (dt (dv denominator))))

/-- Exact bounds for the actual partial derivatives k_v and k_vt on the
full closed box. They apply also at the endpoints by ordinary differentiation. -/
theorem kernel_derivative_bounds {x v t : ℝ} (hx : |x| ≤ 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (6:ℝ) 9) :
    |deriv (fun w => kernel x w t) v| < 2^301 ∧
    |deriv (fun s => deriv (fun w => kernel x w s) v) t| < 2^438 := by
  have h := kernel_majorants (v:=v) (t:=t) hx (by simpa [abs_of_nonneg hv.1] using hv.2)
    (by simpa [abs_of_nonneg (show 0 ≤ t by linarith [ht.1])] using ht.2)
  have e : (fun s => deriv (fun w => kernel x w s) v) = fun s => kernelV x v s :=
    funext (fun s => (kernel_hasDerivAt_v x v s).deriv)
  rw [(kernel_hasDerivAt_v x v t).deriv,e,(kernelV_hasDerivAt_t x v t).deriv]
  obtain ⟨hvN,hmN⟩ := bound_sizes
  exact ⟨lt_of_le_of_lt h.2.1 (by exact_mod_cast hvN),
    lt_of_le_of_lt h.2.2.2 (by exact_mod_cast hmN)⟩

end QuarticProbe.FiniteBox
