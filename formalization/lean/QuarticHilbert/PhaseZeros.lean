module

public import QuarticHilbert.QuadraticWindows
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Phase counting for the active conjugate pair in Proposition `prop:brackets`. -/

@[expose] public noncomputable section
namespace QuarticHilbert.RootWindows

open Set Real Function Filter
open scoped Topology

def activeCos (s : ℝ) := (s-10)/(2*sqrt ((s-1)*(s-4)))
def activeAngle (s : ℝ) := arccos (activeCos s)
def activeRadius (s : ℝ) := sqrt ((s-4)/(s-1))
def modelMoment (d : ℕ) (s : ℝ) := 2 * activeRadius s ^ d * cos ((d:ℝ)*activeAngle s)

theorem activeCos_range {s : ℝ} (hs : s ∈ Icc (6:ℝ) 9) : -1 < activeCos s ∧ activeCos s < 0 := by
  have h₁ : 0 < s-1 := by linarith [hs.1]
  have h₄ : 0 < s-4 := by linarith [hs.1]
  have hr := sqrt_pos.mpr (mul_pos h₁ h₄)
  have hw : (s-10)^2 < 4*((s-1)*(s-4)) := by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 6) hs.1]
  have hlt : (s-10)^2 < (2*sqrt ((s-1)*(s-4)))^2 := by nlinarith [sq_sqrt (mul_pos h₁ h₄).le]
  exact ⟨(lt_div_iff₀ (by positivity)).2 (by nlinarith [abs_lt_of_sq_lt_sq' hlt]),
    div_neg_of_neg_of_pos (by linarith [hs.2]) (by positivity)⟩

/-- The cosine increases at every point of the closed window. -/
theorem activeCos_hasDerivAt_pos {s : ℝ} (hs : s ∈ Icc (6:ℝ) 9) :
    ∃ c > 0, HasDerivAt activeCos c s := by
  have h₁ : 0 < s-1 := by linarith [hs.1]
  have h₄ : 0 < s-4 := by linarith [hs.1]
  have hp := mul_pos h₁ h₄
  have hr := sqrt_pos.mpr hp
  have hd := (((hasDerivAt_id s).sub_const 1).mul ((hasDerivAt_id s).sub_const 4)).sqrt hp.ne'
  have hd' := ((hasDerivAt_id s).sub_const 10).div (hd.const_mul 2) (by change 2*sqrt ((s-1)*(s-4)) ≠ 0; positivity)
  refine ⟨_,?_,hd'⟩
  change 0 < (1 * (2*sqrt ((s-1)*(s-4))) - (s-10)*(2*((1*(s-4)+(s-1)*1)/(2*sqrt ((s-1)*(s-4)))))) / (2*sqrt ((s-1)*(s-4)))^2
  have hneg : s-10 < 0 := by linarith [hs.2]
  apply div_pos _ (sq_pos_of_pos (by positivity))
  exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg hneg.le (by positivity)).trans_lt (by positivity))

theorem activeAngle_hasDerivAt_neg {s : ℝ} (hs : s ∈ Icc (6:ℝ) 9) :
    ∃ c < 0, HasDerivAt activeAngle c s := by
  obtain ⟨c,hc,d⟩ := activeCos_hasDerivAt_pos hs
  obtain ⟨ha,hb⟩ := activeCos_range hs
  have h : 0 < 1-(activeCos s)^2 := by nlinarith [mul_pos (by linarith : 0 < activeCos s+1) (by linarith : 0 < 1-activeCos s)]
  have dr := (hasDerivAt_arccos ha.ne' (by linarith)).comp s d
  exact ⟨_,mul_neg_of_neg_of_pos (neg_neg_of_pos (one_div_pos.mpr (sqrt_pos.mpr h))) hc,dr⟩

/-- The endpoint angle variation exceeds π/6. The estimate uses the global
1-Lipschitz inequality for cosine and certified rational bounds for π. -/
theorem activeAngle_gap : π/6 < activeAngle 6 - activeAngle 9 := by
  have h6 := activeCos_range (s := 6) (by constructor <;> norm_num)
  have h9 := activeCos_range (s := 9) (by constructor <;> norm_num)
  have q := sq_sqrt (by norm_num : (0:ℝ) ≤ 10)
  have qr : 0 < sqrt 10 := by positivity
  have h40 : sqrt 40 = 2*sqrt 10 := by
    have := sq_sqrt (by norm_num : (0:ℝ) ≤ 40)
    nlinarith [sqrt_nonneg 40, sq_nonneg (sqrt 40 - 2*sqrt 10)]
  have c6 : activeCos 6 = -2/sqrt 10 := by norm_num [activeCos]; ring
  have c9 : activeCos 9 = -1/(4*sqrt 10) := by norm_num [activeCos,h40]; ring
  have diff : activeCos 9-activeCos 6 = 7/(4*sqrt 10) := by rw [c6,c9]; ring
  have gap : π/6 < activeCos 9-activeCos 6 := by
    rw [diff,lt_div_iff₀ (by positivity)]
    have hr : sqrt 10 < 13/4 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right Real.pi_lt_d2 qr]
  have hAng : activeAngle 9 < activeAngle 6 := Real.arccos_lt_arccos h6.1.le
    (by linarith [pi_pos]) (by linarith [h9.2])
  have hi := abs_cos_sub_cos_le (activeAngle 9) (activeAngle 6)
  rw [abs_of_nonpos (sub_nonpos.mpr hAng.le)] at hi
  simp only [activeAngle, cos_arccos h9.1.le (by linarith [h9.2]), cos_arccos h6.1.le (by linarith [h6.2])] at hi
  change π/6 < arccos (activeCos 6) - arccos (activeCos 9)
  linarith [le_abs_self (activeCos 9-activeCos 6)]

theorem activeRadius_pos {s : ℝ} (hs : 6 ≤ s) : 0 < activeRadius s :=
  sqrt_pos.mpr (div_pos (by linarith) (by linarith))

theorem activeRadius_diff {s : ℝ} (hs : 6 ≤ s) : DifferentiableAt ℝ activeRadius s := by
  have h₁ : 0 < s-1 := by linarith
  have h₄ : 0 < s-4 := by linarith
  have dr := ((hasDerivAt_id s).sub_const 4).div ((hasDerivAt_id s).sub_const 1) h₁.ne'
  exact (dr.sqrt (div_pos h₄ h₁).ne').differentiableAt

/-- A half-integral scaled angle produces a simple zero of the limiting moment. -/
theorem modelMoment_simple_of_half {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : s ∈ Icc (6:ℝ) 9)
    {k : ℤ} (hk : (d:ℝ)*activeAngle s/π = (k:ℝ)+1/2) :
    modelMoment d s = 0 ∧ deriv (modelMoment d) s ≠ 0 := by
  obtain ⟨c,hc,dc⟩ := activeAngle_hasDerivAt_neg hs
  have eq : (d:ℝ)*activeAngle s = (k:ℝ)*π+π/2 := by
    have := (div_eq_iff pi_pos.ne').mp hk
    linarith
  have cz : cos ((d:ℝ)*activeAngle s) = 0 := by rw [eq,cos_add_pi_div_two,sin_int_mul_pi,neg_zero]
  have sn : sin ((d:ℝ)*activeAngle s) ≠ 0 := by
    intro hn
    have := sin_sq_add_cos_sq ((d:ℝ)*activeAngle s)
    simp [hn,cz] at this
  have dr := ((activeRadius_diff hs.1).hasDerivAt.pow d).const_mul 2
  have da := (dc.const_mul (d:ℝ)).cos
  have dF := dr.mul da
  have ht : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨by simp [modelMoment,cz],?_⟩
  change deriv ((fun u => 2*(activeRadius^d) u) * fun u => cos ((d:ℝ)*activeAngle u)) s ≠ 0
  rw [dF.deriv]
  simp only [cz,mul_zero,zero_add]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (activeRadius_pos hs.1).ne'))
    (mul_ne_zero (neg_ne_zero.mpr sn) (mul_ne_zero ht hc.ne))

/-- The phase spans more than `2*n` consecutive half-integers. Each preimage
lies strictly inside the active window and is a simple zero. -/
theorem modelMoment_simple_zeros {n : ℕ} (hn : 0 < n) : ∃ p : Fin (2*n) → ℝ,
    Injective p ∧ ∀ i, p i ∈ Ioo (6:ℝ) 9 ∧ modelMoment (12*n) (p i) = 0 ∧
      deriv (modelMoment (12*n)) (p i) ≠ 0 := by
  let f : ℝ → ℝ := fun s => ((12*n:ℕ):ℝ)*activeAngle s/π
  have hcn : ContinuousOn f (Icc (6:ℝ) 9) := by
    intro s hs
    obtain ⟨c,_,dc⟩ := activeAngle_hasDerivAt_neg hs
    exact (continuousAt_const.mul dc.continuousAt |>.div_const _).continuousWithinAt
  have width : f 9 + (2*n:ℕ) < f 6 := by
    dsimp [f]
    push_cast
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [div_add', div_lt_div_iff_of_pos_right pi_pos]
    nlinarith [mul_lt_mul_of_pos_right activeAngle_gap hn']
    exact pi_pos.ne'
  let k : Fin (2*n) → ℤ := fun i => ⌊f 9-1/2⌋+1+(i:ℕ)
  have htarget (i : Fin (2*n)) : (k i:ℝ)+1/2 ∈ Ioo (f 9) (f 6) := by
    have hlo := Int.lt_floor_add_one (f 9-1/2)
    have hup := Int.floor_le (f 9-1/2)
    have hinc : (i:ℕ)+1 ≤ 2*n := i.isLt
    have hui : (i:ℝ)+1 ≤ (2*n:ℕ) := by exact_mod_cast hinc
    have hzi : 0 ≤ (i:ℝ) := by positivity
    dsimp [k]
    push_cast
    constructor <;> linarith
  choose p hp hv using fun i => intermediate_value_Ioo' (by norm_num : (6:ℝ) ≤ 9) hcn (htarget i)
  refine ⟨p,?_,fun i => ⟨hp i,modelMoment_simple_of_half (Nat.mul_pos (by decide) hn) (Ioo_subset_Icc_self (hp i)) (hv i)⟩⟩
  intro i j he
  have eq := (hv i).symm.trans ((congrArg f he).trans (hv j))
  have ek : k i = k j := by exact_mod_cast add_right_cancel eq
  apply Fin.ext
  dsimp [k] at ek
  exact_mod_cast add_left_cancel ek

/-- Polar coordinates of the limiting upper root, with the positive imaginary
part fixing the branch of the argument. -/
theorem upper_polar {s : ℝ} (hs : s ∈ Icc (6:ℝ) 9) :
    ‖upper s‖ = activeRadius s ∧ (upper s).arg = activeAngle s := by
  have h₁ : 0 < s-1 := by linarith [hs.1]
  have h₄ : 0 < s-4 := by linarith [hs.1]
  have hd : 0 ≤ -discriminant s := by
    unfold discriminant
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 6) hs.1]
  have hn : ‖upper s‖ = activeRadius s := by
    rw [Complex.norm_def]
    unfold activeRadius
    congr 1
    change center s * center s + imaginaryGap s * imaginaryGap s = _
    have hh := sq_sqrt hd
    unfold center imaginaryGap
    generalize he : sqrt (-discriminant s) = t at hh ⊢
    unfold discriminant at hh
    field_simp [h₁.ne']
    nlinarith
  have rs : activeRadius s^2 = (s-4)/(s-1) := sq_sqrt (div_pos h₄ h₁).le
  have pr : (s-1)*activeRadius s = sqrt ((s-1)*(s-4)) := by
    apply (sq_eq_sq₀ (mul_pos h₁ (activeRadius_pos hs.1)).le (sqrt_nonneg _)).mp
    rw [mul_pow, rs, sq_sqrt (mul_pos h₁ h₄).le]
    field_simp
  refine ⟨hn,?_⟩
  rw [Complex.arg_of_im_pos (active_pair hs.1 hs.2).2.2.1,hn]
  unfold activeAngle activeCos
  congr 1
  change (s-10)/(2*(s-1))/activeRadius s = _
  rw [← pr,div_div, mul_assoc]

/-- The model moment equals the real part of the actual conjugate-pair power
sum, with the exact exponent and no asymptotic factor left over. -/
theorem modelMoment_eq_powerSum (d : ℕ) {s : ℝ} (hs : s ∈ Icc (6:ℝ) 9) :
    modelMoment d s = (upper s^d+lower s^d).re := by
  obtain ⟨hn,ha⟩ := upper_polar hs
  have e := Complex.cpow_ofReal_re (upper s) (d:ℝ)
  rw [Complex.ofReal_natCast, Complex.cpow_natCast, Real.rpow_natCast, hn, ha, mul_comm (activeAngle s)] at e
  simp only [Complex.add_re, lower, ← map_pow (starRingEnd ℂ), Complex.star_def, Complex.conj_re]
  rw [e]
  unfold modelMoment
  ring

/-- `2*n` distinct simple zeros of the active roots' limiting power sum. -/
theorem activePowerSum_simple_zeros {n : ℕ} (hn : 0 < n) : ∃ p : Fin (2*n) → ℝ,
    Injective p ∧ ∀ i, p i ∈ Ioo (6:ℝ) 9 ∧ (upper (p i)^(12*n)+lower (p i)^(12*n)).re = 0 ∧
      deriv (fun s => (upper s^(12*n)+lower s^(12*n)).re) (p i) ≠ 0 := by
  obtain ⟨p,hp,zeros⟩ := modelMoment_simple_zeros hn
  refine ⟨p,hp,fun i => ?_⟩
  obtain ⟨hi,hz,hd⟩ := zeros i
  have he : modelMoment (12*n) =ᶠ[𝓝 (p i)] (fun s => (upper s^(12*n)+lower s^(12*n)).re) := by
    filter_upwards [Ioo_mem_nhds hi.1 hi.2] with s hs using modelMoment_eq_powerSum _ (Ioo_subset_Icc_self hs)
  exact ⟨hi,he.eq_of_nhds ▸ hz,he.deriv_eq ▸ hd⟩

end QuarticHilbert.RootWindows
