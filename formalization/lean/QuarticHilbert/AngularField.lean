module

public import QuarticHilbert.FieldDisplacement

/-! Angular orientation of the perturbation in the centered, sheared box. -/

@[expose] public noncomputable section
namespace QuarticHilbert.Oval
open Set Filter
open scoped Topology

/-- Numerator x w' - w x' of the angular velocity, with w=y-x^m-1/2. -/
def angularNumerator (m D : ℕ) (S R : Point → ℝ) (ε : ℝ) (p : Point) : ℝ :=
  let X := field m D S R ε p
  let w := (unshear m p).2 - 1/2
  p.1 * (X.2 - (m:ℝ)*p.1^(m-1)*X.1) - w*X.1

theorem angularNumerator_eq (m D : ℕ) (S R : Point → ℝ) (ε : ℝ) (p : Point) :
    let x := p.1
    let w := (unshear m p).2 - 1/2
    angularNumerator m D S R ε p =
      2 * S p * (x^2 * (1/4 - w^2) + w^2 * (1-x^2)) +
      x * (ε * R p - ε^2 * x^D) := by
  dsimp [angularNumerator, field, hamiltonian, unshear]
  ring

theorem angularNumerator_zero_pos {m D : ℕ} {S R : Point → ℝ} {p : Point}
    (hb : unshear m p ∈ box) (hc : energy m p < 1/4) (hs : 0 < S p) :
    0 < angularNumerator m D S R 0 p := by
  rw [angularNumerator_eq]
  let v := (unshear m p).2
  let w := v - 1/2
  have hv : v ∈ Ioo 0 1 := hb.2
  have hx : p.1^2 < 1 := hb.1
  have hw : 0 < 1/4 - w^2 := by
    dsimp [w]
    nlinarith [mul_pos hv.1 (sub_pos.mpr hv.2)]
  have hsum : 0 < p.1^2 * (1/4-w^2) + w^2*(1-p.1^2) := by
    by_cases ha : p.1 = 0
    · have hn : w ≠ 0 := by
        intro h
        change (1-p.1^2)*v*(1-v) < 1/4 at hc
        have hvh : v = 1/2 := sub_eq_zero.mp h
        norm_num [ha, hvh] at hc
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hw.le)
        (mul_pos (sq_pos_of_ne_zero hn) (sub_pos.mpr hx))
    · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero ha) hw)
        (mul_nonneg (sq_nonneg _) (sub_pos.mpr hx).le)
  simpa only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_zero,
    add_zero] using mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hs) hsum

/-- One parameter neighborhood preserves positive angular speed on the entire
compact union of regular bands. -/
theorem eventually_angularNumerator_pos {m D : ℕ} {S R : Point → ℝ} {K : Set Point}
    (hK : IsCompact K) (hbox : ∀ p ∈ K, unshear m p ∈ box)
    (henergy : ∀ p ∈ K, energy m p < 1/4) (hpos : ∀ p ∈ K, 0 < S p)
    (hS : Continuous S) (hR : Continuous R) :
    ∀ᶠ ε in 𝓝 0, ∀ p ∈ K, 0 < angularNumerator m D S R ε p := by
  have H : Continuous (fun z : ℝ × Point => angularNumerator m D S R z.1 z.2) := by
    dsimp [angularNumerator, field, hamiltonian, unshear]
    fun_prop
  apply hK.eventually_forall_of_forall_eventually
  intro p hp
  exact H.continuousAt.eventually (Ioi_mem_nhds
    (angularNumerator_zero_pos (hbox p hp) (henergy p hp) (hpos p hp)))

end QuarticHilbert.Oval
