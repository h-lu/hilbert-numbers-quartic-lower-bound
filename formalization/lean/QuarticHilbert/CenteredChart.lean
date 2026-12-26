module
public import QuarticHilbert.OvalTopology

/-! A fixed oriented plane chart for comparing positive-angle perturbed flights. -/

@[expose] public noncomputable section

open Set Metric
open scoped ContDiff
namespace QuarticHilbert.Oval

/-- Centered sheared coordinates as a global homeomorphism to the complex plane.
Its determinant along a flight is the angular numerator in the field calculation. -/
def centeredCoordinate (m : ℕ) (p : Point) : ℂ :=
  Complex.equivRealProdCLM.symm (p.1, (unshear m p).2 - 1 / 2)

@[simp] theorem centeredCoordinate_re (m : ℕ) (p : Point) : (centeredCoordinate m p).re = p.1 := rfl

@[simp] theorem centeredCoordinate_im (m : ℕ) (p : Point) :
    (centeredCoordinate m p).im = (unshear m p).2 - 1/2 := rfl

theorem smooth_centeredCoordinate (m : ℕ) : ContDiff ℝ ∞ (centeredCoordinate m) :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    (contDiff_fst.prodMk ((smooth_unshear m).snd.sub contDiff_const))

def centeredChart (m : ℕ) : Point ≃ₜ ℂ where
  toFun := centeredCoordinate m
  invFun z := shear m (z.re, z.im + 1 / 2)
  left_inv p := by
    simp [shear, unshear]
  right_inv z := by
    apply Complex.ext <;> simp [shear, unshear]
  continuous_toFun := (smooth_centeredCoordinate m).continuous
  continuous_invFun := (smooth_shear m).continuous.comp
    (Complex.continuous_re.prodMk (Complex.continuous_im.add continuous_const))

@[simp] theorem centeredChart_apply (m : ℕ) (p : Point) : centeredChart m p = centeredCoordinate m p := rfl

@[simp] theorem centeredCoordinate_center (m : ℕ) : centeredCoordinate m (center m) = 0 := by
  apply Complex.ext <;> simp [center, shear, unshear]

theorem centeredCoordinate_ne_zero {m : ℕ} {p : Point} (h : energy m p < 1 / 4) :
    centeredCoordinate m p ≠ 0 := by
  intro he
  have hx := congrArg Complex.re he
  have hv := congrArg Complex.im he
  simp only [centeredCoordinate_re, Complex.zero_re] at hx
  simp only [centeredCoordinate_im, Complex.zero_im] at hv
  have hw : (unshear m p).2 = 1/2 := by linarith
  change (1 - p.1 ^ 2) * (unshear m p).2 * (1 - (unshear m p).2) < 1/4 at h
  norm_num [hx, hw] at h

/-- The unit point on the downward ray. -/
def downward : Circle := ⟨-Complex.I, mem_sphere_zero_iff_norm.mpr (by simp)⟩

theorem direction_eq_downward_iff {z : ℂ} (hz : z ≠ 0) :
    PlanarDynamics.direction z = downward ↔ z.re = 0 ∧ z.im < 0 := by
  constructor
  · intro he
    have h := PlanarDynamics.norm_smul_direction z
    rw [he] at h
    have hx := congrArg Complex.re h
    have hy := congrArg Complex.im h
    simp [downward, Complex.real_smul] at hx hy
    exact ⟨hx.symm, hy ▸ neg_lt_zero.mpr (norm_pos_iff.mpr hz)⟩
  · rintro ⟨hx, hy⟩
    have he : z = (-z.im) • (downward : ℂ) := by
      apply Complex.ext <;> simp [downward, Complex.real_smul, hx]
    calc
      PlanarDynamics.direction z = PlanarDynamics.direction ((-z.im) • (downward : ℂ)) := congrArg _ he
      _ = downward := (PlanarDynamics.direction_pos_smul _ (neg_pos.mpr hy) _).trans (PlanarDynamics.direction_circle _)

theorem lowerSection_iff_direction {m : ℕ} (hm : m ≠ 0) {p : Point}
    (hb : unshear m p ∈ box) (he : energy m p < 1/4) :
    p ∈ lowerSection ↔ PlanarDynamics.direction (centeredCoordinate m p) = downward := by
  rw [direction_eq_downward_iff (centeredCoordinate_ne_zero he), centeredCoordinate_re, centeredCoordinate_im]
  constructor
  · rintro ⟨hx, _, hy⟩
    exact ⟨hx, by simpa [unshear, hx, hm] using sub_neg.mpr hy⟩
  · rintro ⟨hx, hy⟩
    have hpos := hb.2.1
    simp [unshear, hx, hm] at hy hpos
    exact ⟨hx, hpos, by linarith⟩

end QuarticHilbert.Oval
