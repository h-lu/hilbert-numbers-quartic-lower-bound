module

public import Probe.FiniteRegularization

/-! Exact value and derivative control of the regularization on the physical
edges. The parameter derivative is taken before substituting the energy. -/

@[expose] public section

namespace QuarticProbe.FiniteBox

open FiniteTrace.Dyadic

noncomputable def rawEdge (upper : Bool) (x t : ℝ) : ℝ := (edgeB upper x t / edgeP upper x t).im

noncomputable def edgeError (upper : Bool) (x t : ℝ) : ℝ :=
  (delta:ℝ)^2 * rawEdge upper x t / (‖edgeP upper x t‖^2 + (delta:ℝ)^2)

private theorem delta_pos : 0 < (delta : ℝ) := by norm_num [delta]
private theorem mu_pos : 0 < (pencilFloor : ℝ) := by norm_num [pencilFloor]

theorem raw_sub_kernel (upper : Bool) (x t : ℝ) :
    rawEdge upper x t - kernel x (if upper then 1 else 0) t = edgeError upper x t := by
  rw [kernel_at_edge,edgeError,rawEdge,← Complex.normSq_eq_norm_sq]
  let p := edgeP upper x t
  let b := edgeB upper x t
  change (b/p).im - (b * (starRingEnd ℂ) p).im / (Complex.normSq p + (delta:ℝ)^2) =
    (delta:ℝ)^2 * (b/p).im / (Complex.normSq p + (delta:ℝ)^2)
  by_cases hp : p = 0
  · simp [hp]
  have hn : 0 < Complex.normSq p := Complex.normSq_pos.mpr hp
  have hA : 0 < Complex.normSq p + (delta:ℝ)^2 := by positivity
  rw [Complex.div_im,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  field_simp
  ring

theorem edgeError_bounds (upper : Bool) (x t : ℝ) (hx : |x| ≤ 1) (ht : t ∈ Set.Icc (6:ℝ) 9) :
    |edgeError upper x t| ≤ (delta:ℝ)^2 * 64 / (pencilFloor:ℝ)^3 ∧
    |deriv (edgeError upper x) t| ≤
      (delta:ℝ)^2 * (7 / (pencilFloor:ℝ)^3 + 384 / (pencilFloor:ℝ)^4) := by
  let P := edgeP upper x
  let B := edgeB upper x
  let p' := -edgeDatum .denominatorB upper x
  let b' := -edgeDatum .numeratorB upper x
  let r := ‖P t‖
  let A (s : ℝ) := ‖P s‖^2 + (delta:ℝ)^2
  let α := 2 * inner ℝ (P t) p'
  let q (s : ℝ) := (B s / P s).im
  let η := (b'/P t - B t*p' / (P t)^2).im
  have hμ := mu_pos
  have hδ := delta_pos
  have hpr : (pencilFloor:ℝ) < r := edgeP_floor upper x t ht
  have hr : 0 < r := hμ.trans hpr
  have hr' : P t ≠ 0 := norm_pos_iff.mp hr
  have hA : r^2 ≤ A t := le_add_of_nonneg_right (sq_nonneg _)
  have hApos : 0 < A t := (sq_pos_of_pos hr).trans_le hA
  have hb : ‖B t‖ ≤ 64 := (edgeB_norm upper x t hx ht).le
  obtain ⟨hp₁,hb₁⟩ := edgeDatum_B_norms upper x hx
  have hp' : ‖p'‖ ≤ 2 := by simpa only [p',norm_neg] using hp₁.le
  have hb' : ‖b'‖ ≤ 7 := by simpa only [b',norm_neg] using hb₁.le
  have hq : |q t| ≤ 64 / r := by
    apply (Complex.abs_im_le_norm _).trans
    rw [norm_div]
    exact div_le_div_of_nonneg_right hb hr.le
  have hη : |η| ≤ 7/r + 64*2/r^2 := by
    apply (Complex.abs_im_le_norm _).trans
    apply (norm_sub_le _ _).trans
    rw [norm_div,norm_div,norm_mul,norm_pow]
    exact add_le_add (div_le_div_of_nonneg_right hb' hr.le)
      (div_le_div_of_nonneg_right (mul_le_mul hb hp' (norm_nonneg _) (by norm_num)) (sq_nonneg _))
  have hα : |α| ≤ 2*r*2 := by
    dsimp only [α]
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    calc
      _ ≤ 2 * (r * ‖p'‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
      _ ≤ _ := by dsimp only [r]; nlinarith [mul_le_mul_of_nonneg_left hp' (norm_nonneg (P t))]
  have hP : HasDerivAt P p' t := edgeP_hasDerivAt upper x t
  have hB : HasDerivAt B b' t := edgeB_hasDerivAt upper x t
  have haD : HasDerivAt A α t := hP.norm_sq.add_const _
  have hquot : HasDerivAt (fun u => B u / P u) (b'/P t - B t*p' / (P t)^2) t := by
    apply (hB.div hP hr').congr_deriv
    field_simp
  have hqD : HasDerivAt q η t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hquot
  have hErr : HasDerivAt (edgeError upper x)
      ((delta:ℝ)^2 * (η/A t - q t * α / (A t)^2)) t := by
    apply ((hqD.const_mul ((delta:ℝ)^2)).div haD hApos.ne').congr_deriv
    field_simp
  have hfirst : |η| / A t ≤ 7 / (pencilFloor:ℝ)^3 + 128 / (pencilFloor:ℝ)^4 := by
    calc
      _ ≤ (7/r+64*2/r^2) / r^2 := div_le_div₀ ((abs_nonneg _).trans hη) hη (sq_pos_of_pos hr) hA
      _ = 7/r^3+128/r^4 := by field_simp; ring
      _ ≤ _ := by gcongr
  have hsecond : |q t| * |α| / (A t)^2 ≤ 256 / (pencilFloor:ℝ)^4 := by
    calc
      _ ≤ ((64/r)*(2*r*2))/(r^2)^2 := by
        apply div_le_div₀ (by positivity) (mul_le_mul hq hα (abs_nonneg _) (by positivity)) (by positivity)
        gcongr
      _ = 256/r^4 := by field_simp; norm_num
      _ ≤ _ := by gcongr
  constructor
  · change |(delta:ℝ)^2 * q t / A t| ≤ _
    rw [abs_div,abs_mul,abs_of_pos hApos,abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ ((delta:ℝ)^2 * (64/r))/r^2 := div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hq (sq_nonneg _)) (sq_pos_of_pos hr) hA
      _ = (delta:ℝ)^2 * 64 / r^3 := by field_simp
      _ ≤ _ := by gcongr
  · rw [hErr.deriv,abs_mul,abs_of_nonneg (sq_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply (abs_sub _ _).trans
    simp only [abs_div,abs_mul,abs_of_pos hApos,abs_of_nonneg (sq_nonneg (A t))]
    exact (add_le_add hfirst hsecond).trans_eq (by ring)

end QuarticProbe.FiniteBox
