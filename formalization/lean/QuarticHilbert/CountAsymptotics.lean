module

public import QuarticHilbert.PolynomialField
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas

/-! The leading quartic term and the comparison with `D³ log D` in Eq.
`eq:asymptotic`, for the two integer floors used by the construction. -/

@[expose] public noncomputable section
namespace QuarticHilbert.Field
open Filter Asymptotics Real
open scoped Topology

/-- The selected number of cycles in Eq. `eq:count`. -/
def guaranteedCount (D : ℕ) : ℕ := 2 * windowCount D ^ 2

/-- An explicit cubic error bound for the leading term. Both floor errors
are carried through the square before the final degree comparison. -/
theorem count_quartic_error {D : ℕ} (hD : 78 ≤ D) :
    0 ≤ (D:ℝ)^4/8128512 - (guaranteedCount D:ℝ) ∧
      (D:ℝ)^4/8128512 - (guaranteedCount D:ℝ) ≤ (D:ℝ)^3 := by
  let m := liftDegree D
  let n := windowCount D
  have hm : 12*m ≤ D ∧ D ≤ 12*m+17 := by dsimp [m,liftDegree]; omega
  have hn : 28*n ≤ m^2 ∧ m^2 ≤ 28*n+27 := by dsimp [n,windowCount,m]; rw [pow_two]; omega
  have hm₁ : 12*(m:ℝ) ≤ D := by exact_mod_cast hm.1
  have hm₂ : (D:ℝ) ≤ 12*m+17 := by exact_mod_cast hm.2
  have hn₁ : 28*(n:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hn.1
  have hn₂ : (m:ℝ)^2 ≤ 28*n+27 := by exact_mod_cast hn.2
  have hD' : (78:ℝ) ≤ D := by exact_mod_cast hD
  have hM : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  let a := (D:ℝ)^2/4032
  have nle : (n:ℝ) ≤ a := by
    dsimp [a]
    nlinarith [mul_self_le_mul_self (by positivity : (0:ℝ) ≤ 12*m) hm₁]
  have dist : a - n ≤ D := by
    have d := mul_le_mul_of_nonneg_right (show (D:ℝ)-12*m ≤ 17 by linarith) (show (0:ℝ) ≤ D+12*m by positivity)
    dsimp [a]
    nlinarith
  have an : 0 ≤ a+n := by dsimp [a]; positivity
  have id : (D:ℝ)^4/8128512 - (guaranteedCount D:ℝ) = 2*(a-n)*(a+n) := by
    dsimp [guaranteedCount,a,n]
    push_cast
    ring
  rw [id]
  constructor
  · exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr nle)) an
  · have hlow := mul_le_mul_of_nonneg_right dist an
    have hhigh := mul_le_mul_of_nonneg_left (show a+n ≤ 2*a by linarith) (Nat.cast_nonneg D : (0:ℝ) ≤ D)
    dsimp [a] at hlow hhigh ⊢
    nlinarith [pow_nonneg (Nat.cast_nonneg D : (0:ℝ) ≤ D) 3]

/-- The quartic lower-bound count has the precise leading coefficient
`1/8128512` and a remainder of order `D³`. -/
theorem count_quartic_asymptotic :
    (fun D : ℕ => (guaranteedCount D:ℝ) - (D:ℝ)^4/8128512) =O[atTop] (fun D : ℕ => (D:ℝ)^3) := by
  apply isBigO_iff.mpr
  refine ⟨1,?_⟩
  filter_upwards [eventually_ge_atTop 78] with D hD
  obtain ⟨hn,he⟩ := count_quartic_error hD
  rw [Real.norm_eq_abs,abs_of_nonpos (by linarith),Real.norm_eq_abs,abs_of_nonneg (by positivity),one_mul]
  linarith

/-- The lower bound grows strictly faster than `D³ log D`, along all degrees. -/
theorem count_div_cubic_log_tendsto : Tendsto
    (fun D : ℕ => (guaranteedCount D:ℝ)/((D:ℝ)^3*Real.log D)) atTop atTop := by
  have hlog : Tendsto (fun D : ℕ => Real.log D / D) atTop (𝓝 (0:ℝ)) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hpos : Tendsto (fun D : ℕ => Real.log D / D) atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr ⟨hlog,?_⟩
    filter_upwards [eventually_ge_atTop 2] with D hD
    have hD' : (1:ℝ) < D := by exact_mod_cast (show 1 < D by omega)
    exact div_pos (log_pos hD') (by positivity)
  have hr : Tendsto (fun D : ℕ => (D:ℝ) / Real.log D) atTop atTop := by
    simpa only [Function.comp_def,inv_div] using tendsto_inv_nhdsGT_zero.comp hpos
  refine tendsto_atTop_mono' _ ?_ (hr.const_mul_atTop (show (0:ℝ) < 1/16257024 by norm_num))
  filter_upwards [eventually_ge_atTop 16257024] with D hD
  have hD' : (16257024:ℝ) ≤ D := by exact_mod_cast hD
  have hd : 0 < (D:ℝ) := by linarith
  have hl : 0 < Real.log D := Real.log_pos (by linarith)
  have he := (count_quartic_error (D := D) (by omega)).2
  have lower : (D:ℝ)^4/16257024 ≤ (guaranteedCount D:ℝ) := by
    nlinarith [mul_nonneg (pow_nonneg hd.le 3) (sub_nonneg.mpr hD')]
  calc (1/16257024:ℝ)*((D:ℝ)/Real.log D) = ((D:ℝ)^4/16257024)/((D:ℝ)^3*Real.log D) := by
         field_simp [hd.ne',hl.ne']
       _ ≤ _ := div_le_div_of_nonneg_right lower (mul_nonneg (pow_nonneg hd.le 3) hl.le)

/-- The comparison on p. 2 with the cited cubic count is eventually strict.
The threshold follows directly from the preceding cubic remainder estimate. -/
theorem eventually_gt_cubic_count :
    ∀ᶠ D : ℕ in atTop, 2*((D+1)/20)^3 < guaranteedCount D := by
  filter_upwards [eventually_ge_atTop 24385537] with D hD
  have hD' : (24385537:ℝ) ≤ D := by exact_mod_cast hD
  have hd : 0 < (D:ℝ) := by linarith
  have he := (count_quartic_error (D := D) (by omega)).2
  have hh : 2*(D:ℝ)^3 < (guaranteedCount D:ℝ) := by
    nlinarith [mul_pos (pow_pos hd 3) (by linarith : 0 < (D:ℝ)-24385536)]
  have hc : (D+1)/20 ≤ D := by omega
  exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hc 3)).trans_lt (by exact_mod_cast hh)

/-- The exact numerical comparisons given after the main theorem. -/
theorem printed_counts :
    liftDegree 78 = 6 ∧ windowCount 78 = 1 ∧ guaranteedCount 78 = 2 ∧
    2*((78+1)/20)^3 = (54:ℕ) ∧ liftDegree 10000 = 832 ∧ windowCount 10000 = 24722 ∧
    guaranteedCount 10000 = 1222354568 ∧ 2*((10000+1)/20)^3 = (250000000:ℕ) := by
  decide +kernel

end QuarticHilbert.Field
