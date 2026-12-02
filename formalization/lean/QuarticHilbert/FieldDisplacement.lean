module

public import PlanarDynamics.FlightIntegral
public import QuarticHilbert.OvalFlight
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The exact physical energy displacement, including the quadratic term used
to fix the spatial degree. The integrals use the actual perturbed solution. -/

@[expose] public noncomputable section
namespace QuarticHilbert.Oval

open Set Filter Function MeasureTheory
open scoped Topology ContDiff

/-- Equation (field) before translating the center. -/
def field (m D : ℕ) (S R : Point → ℝ) (ε : ℝ) (p : Point) : Point :=
  let X := hamiltonian m p
  (S p * X.1, S p * X.2 + ε * R p - ε^2 * p.1^D)

theorem field_zero (m D : ℕ) (S R : Point → ℝ) (p : Point) :
    field m D S R 0 p = S p • hamiltonian m p := by
  ext <;> simp [field]

theorem smooth_field (m D : ℕ) {S R : Point → ℝ} (hs : ContDiff ℝ ∞ S) (hr : ContDiff ℝ ∞ R) :
    ContDiff ℝ ∞ (fun a : ℝ × Point => field m D S R a.1 a.2) := by
  dsimp [field, hamiltonian, unshear]
  fun_prop

/-- Exact chain rule evaluated on solutions, also when ε vanishes. -/
theorem energy_along_solution {m D : ℕ} {S R : Point → ℝ} {ε t : ℝ} {γ : ℝ → Point}
    (hd : HasDerivAt γ (field m D S R ε (γ t)) t) :
    HasDerivAt (fun u => energy m (γ u))
      (ε * (hamiltonian m (γ t)).1 * (R (γ t) - ε * (γ t).1^D)) t := by
  let x := fun u => (γ u).1
  let y := fun u => (γ u).2
  have dx : HasDerivAt x (field m D S R ε (γ t)).1 t :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t hd
  have dy : HasDerivAt y (field m D S R ε (γ t)).2 t :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t hd
  have dv := dy.sub (dx.pow m)
  have dA := (hasDerivAt_const t (1:ℝ)).sub (dx.pow 2)
  convert (dA.mul dv).mul ((hasDerivAt_const t (1:ℝ)).sub dv) using 1 <;>
    first | rfl | (dsimp [field, hamiltonian, energy, unshear, boxEnergy, x, y]; ring)

/-- The integral defining the smooth extension of normalized displacement.
The derivative of the physical x coordinate is represented by the field's
first component evaluated along the path. -/
def normalizedIntegral (m D : ℕ) (S R : Point → ℝ) (ε : ℝ) (γ : ℝ → Point) (T : ℝ) : ℝ :=
  (∫ t in 0..T, R (γ t) / S (γ t) * (field m D S R ε (γ t)).1) -
  ε * ∫ t in 0..T, (γ t).1^D / S (γ t) * (field m D S R ε (γ t)).1

/-- Equation (return) on any finite solution segment, endpoints included.
At a first return the left side is precisely the change of section energy. -/
theorem energy_displacement {m D : ℕ} {S R : Point → ℝ} {ε T : ℝ} {γ : ℝ → Point}
    (hT : 0 ≤ T) (hs : Continuous S) (hr : Continuous R)
    (hpos : ∀ t ∈ Icc 0 T, 0 < S (γ t))
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt γ (field m D S R ε (γ t)) t) :
    energy m (γ T) - energy m (γ 0) = ε * normalizedIntegral m D S R ε γ T := by
  let X := fun t => (field m D S R ε (γ t)).1
  let f := fun t => R (γ t) / S (γ t) * X t
  let g := fun t => (γ t).1^D / S (γ t) * X t
  have cγ : ContinuousOn γ (Icc 0 T) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have cX : ContinuousOn X (Icc 0 T) := by
    have H : Continuous (fun p : Point => (field m D S R ε p).1) := by
      dsimp [field, hamiltonian, unshear]
      fun_prop
    exact H.comp_continuousOn cγ
  have hs' := hs.comp_continuousOn cγ
  have cf : ContinuousOn f (Icc 0 T) :=
    ((hr.comp_continuousOn cγ).div hs' (fun t ht => (hpos t ht).ne')).mul cX
  have cg : ContinuousOn g (Icc 0 T) :=
    ((cγ.fst.pow D).div hs' (fun t ht => (hpos t ht).ne')).mul cX
  have fint : IntervalIntegrable f volume 0 T := (uIcc_of_le hT ▸ cf : ContinuousOn f (uIcc 0 T)).intervalIntegrable
  have gint : IntervalIntegrable g volume 0 T := (uIcc_of_le hT ▸ cg : ContinuousOn g (uIcc 0 T)).intervalIntegrable
  have de (t : ℝ) (ht : t ∈ uIcc 0 T) :
      HasDerivAt (fun t => energy m (γ t)) (ε*(f t - ε*g t)) t := by
    rw [uIcc_of_le hT] at ht
    convert energy_along_solution (hd t ht) using 1
    dsimp [f, g, X, field]
    field_simp [(hpos t ht).ne']
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt de
    ((fint.sub (gint.const_mul ε)).const_mul ε)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub fint (gint.const_mul ε),
    intervalIntegral.integral_const_mul] at e
  exact e.symm

/-- A flight strip and genuine return duration supply a C¹ extension of the
first displacement, including at parameter zero. The two integrals use the
points of the varying flight, and hence differentiate its motion as well. -/
theorem contDiffOn_normalizedIntegral {m D : ℕ} {S R : Point → ℝ} {U : Set (ℝ × ℝ)}
    {V : Set ((ℝ × ℝ) × ℝ)} {φ : (ℝ × ℝ) × ℝ → Point} {τ : ℝ × ℝ → ℝ}
    (hs : ContDiff ℝ ∞ S) (hr : ContDiff ℝ ∞ R) (hpos : ∀ p, 0 < S p)
    (ho : IsOpen U) (hφ : ContDiffOn ℝ 1 φ V) (hτ : ContDiffOn ℝ 1 τ U)
    (hstay : ∀ q ∈ U, ∀ u ∈ Icc (0:ℝ) 1, (q, u * τ q) ∈ V) :
    ContDiffOn ℝ 1 (fun q => normalizedIntegral m D S R q.1 (fun t => φ (q,t)) (τ q)) U := by
  have hε : ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ => z.1.1) V := contDiff_fst.fst.contDiffOn
  have hx : ContDiffOn ℝ 1 (fun z => (field m D S R z.1.1 (φ z)).1) V :=
    (((smooth_field m D hs hr).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp_contDiffOn
      (hε.prodMk hφ)).fst
  have hS : ContDiffOn ℝ 1 (fun z => S (φ z)) V :=
    (hs.of_le (by simp)).comp_contDiffOn hφ
  have hR : ContDiffOn ℝ 1 (fun z => R (φ z)) V :=
    (hr.of_le (by simp)).comp_contDiffOn hφ
  have hne : ∀ z ∈ V, S (φ z) ≠ 0 := fun z _ => (hpos _).ne'
  exact (PlanarDynamics.contDiffOn_integral_to_time ho hτ ((hR.div hS hne).mul hx) hstay).sub
    (contDiffOn_fst.mul (PlanarDynamics.contDiffOn_integral_to_time ho hτ
      (((hφ.fst.pow D).div hS hne).mul hx) hstay))

end QuarticHilbert.Oval
