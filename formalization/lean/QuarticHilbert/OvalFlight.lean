module

public import QuarticHilbert.OvalGeometry
public import PlanarDynamics.PositiveClock
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

/-! A global physical solution on each regular oval of the positively rescaled
Hamiltonian. Its lower-section return time is the first positive hit. -/

@[expose] public noncomputable section

namespace QuarticHilbert.Oval

open Real Set Function
open scoped Real

/-- A circle traversed counterclockwise, starting on the negative vertical ray. -/
def diskAngle (r θ : ℝ) : Point := (r * sin θ, -r * cos θ)

def physicalAngle (m : ℕ) (r θ : ℝ) : Point := shear m (fromDisk (diskAngle r θ))

theorem radiusSq_diskAngle (r θ : ℝ) : radiusSq (diskAngle r θ) = r^2 := by
  dsimp [radiusSq, diskAngle]
  linear_combination r^2 * Real.sin_sq_add_cos_sq θ

theorem diskAngle_mem {r : ℝ} (hr : r ∈ Ioo 0 1) (θ : ℝ) : diskAngle r θ ∈ disk := by
  change radiusSq _ < 1
  rw [radiusSq_diskAngle]
  nlinarith [hr.1, hr.2]

theorem physicalAngle_zero (m : ℕ) (hm : m ≠ 0) (h : ℝ) :
    physicalAngle m (radius h) 0 = lowerPoint h := by
  ext <;> simp [physicalAngle, diskAngle, fromDisk, shear, lowerPoint, hm, sub_eq_add_neg]

theorem physicalAngle_periodic (m : ℕ) (r : ℝ) : Periodic (physicalAngle m r) (2*π) := by
  intro θ
  simp [physicalAngle, diskAngle, Real.sin_periodic θ, Real.cos_periodic θ]

theorem range_physicalAngle (m : ℕ) {h : ℝ} (h0 : 0 < h) (h1 : h < 1/4) :
    range (physicalAngle m (radius h)) = physicalOval m h := by
  let r := radius h
  have hr : r ∈ Ioo 0 1 := ⟨radius_pos h1, radius_lt_one h0⟩
  ext p
  constructor
  · rintro ⟨θ, rfl⟩
    have hd := diskAngle_mem hr θ
    have hb : unshear m (physicalAngle m r θ) ∈ box := by
      simpa only [physicalAngle, unshear_shear] using fromDisk_mem hd
    apply (mem_oval_iff_disk_circle hb).2
    simp only [physicalAngle, unshear_shear, toDisk_fromDisk (disk_fst_sq_lt hd),
      radiusSq_diskAngle]
    exact radius_sq h1.le
  · intro hp
    let q := toDisk (unshear m p)
    have hq : radiusSq q = r^2 := ((mem_oval_iff_disk_circle hp.1).1 hp).trans (radius_sq h1.le).symm
    let w : ℂ := ⟨-q.2, q.1⟩
    have hw : ‖w‖ = r := by
      have hs := Complex.sq_norm w
      simp only [Complex.normSq_apply, w] at hs
      dsimp [radiusSq] at hq
      nlinarith [norm_nonneg w, hr.1]
    have he : diskAngle r w.arg = q := by
      ext
      · simpa only [diskAngle, ← hw] using Complex.norm_mul_sin_arg w
      · have hh := Complex.norm_mul_cos_arg w
        change -r * cos w.arg = q.2
        change ‖w‖ * cos w.arg = -q.2 at hh
        rw [hw] at hh
        linarith
    exact ⟨w.arg, by
      change shear m (fromDisk (diskAngle r w.arg)) = p
      rw [he, fromDisk_toDisk hp.1.1, shear_unshear]⟩

/-- Geometric avoidance of the whole closed lower half-axis, which in
particular excludes the closure of the paper's open lower section. -/
theorem physicalAngle_avoids_lower {m : ℕ} (hm : m ≠ 0) {r : ℝ} (hr : 0 < r)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 (2*π)) :
    physicalAngle m r θ ∉ {p : Point | p.1 = 0 ∧ p.2 ≤ 1/2} := by
  rintro ⟨hx, hy⟩
  change r * sin θ = 0 at hx
  have hsin := (mul_eq_zero.mp hx).resolve_left hr.ne'
  have hneg : cos θ = -1 := by
    rcases Real.sin_eq_zero_iff_cos_eq.mp hsin with h|h
    · have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hθ.1, Real.pi_pos]) hθ.2).mp h
      linarith [hθ.1]
    · exact h
  simp [physicalAngle, shear, fromDisk, diskAngle, hsin, hneg, hm] at hy
  linarith

/-- Hamiltonian vector (H_y,-H_x) in the physical coordinates of the paper. -/
def hamiltonian (m : ℕ) (p : Point) : Point :=
  let x := p.1
  let v := (unshear m p).2
  let a := (1-x^2)*(1-2*v)
  (a, (m:ℝ)*x^(m-1)*a + 2*x*v*(1-v))

theorem hamiltonian_partials (m : ℕ) (p : Point) :
    HasDerivAt (fun y => energy m (p.1,y)) (hamiltonian m p).1 p.2 ∧
    HasDerivAt (fun x => energy m (x,p.2)) (-(hamiltonian m p).2) p.1 := by
  let x := p.1
  let y := p.2
  have hvy := (hasDerivAt_id y).sub_const (x^m)
  have hvx := (hasDerivAt_const x y).sub ((hasDerivAt_id x).pow m)
  have dax := (hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2)
  constructor
  · convert (hvy.const_mul (1-x^2)).mul ((hasDerivAt_const y (1:ℝ)).sub hvy) using 1 <;> first | rfl | (dsimp [energy, boxEnergy, unshear, hamiltonian, x, y, id]; ring)
  · convert (dax.mul hvx).mul ((hasDerivAt_const x (1:ℝ)).sub hvx) using 1 <;> first | rfl | (dsimp [energy, boxEnergy, unshear, hamiltonian, x, y, id]; ring)

/-- Angular velocity of the physical field S(H_y,-H_x) on an oval. -/
def angularSpeed (m : ℕ) (S : Point → ℝ) (r θ : ℝ) : ℝ :=
  S (physicalAngle m r θ) * sqrt (1 - (diskAngle r θ).1^2)

private theorem angle_tangent (m : ℕ) {r : ℝ} (hr : r ∈ Ioo 0 1) (θ : ℝ) :
    HasDerivAt (physicalAngle m r)
      ((sqrt (1-(diskAngle r θ).1^2))⁻¹ • hamiltonian m (physicalAngle m r θ)) θ := by
  let x : ℝ → ℝ := fun u => r * sin u
  let z : ℝ → ℝ := fun u => -r * cos u
  let s : ℝ → ℝ := fun u => sqrt (1 - x u ^ 2)
  let v : ℝ → ℝ := fun u => (1 + z u / s u) / 2
  have hx : HasDerivAt x (-(z θ)) θ := by simpa [x,z] using (Real.hasDerivAt_sin θ).const_mul r
  have hz : HasDerivAt z (x θ) θ := by simpa [x,z] using (Real.hasDerivAt_cos θ).const_mul (-r)
  have hs0 : 0 < 1 - x θ^2 := sub_pos.mpr (disk_fst_sq_lt (diskAngle_mem hr θ))
  have hs : 0 < s θ := Real.sqrt_pos.mpr hs0
  have hsq : s θ^2 = 1 - x θ^2 := Real.sq_sqrt hs0.le
  have ds := ((((hasDerivAt_const θ (1:ℝ)).sub (hx.pow 2))).sqrt hs0.ne')
  have dv := (((hasDerivAt_const θ (1:ℝ)).add (hz.div ds hs.ne')).div_const 2)
  have dy := (hx.pow m).add dv
  convert hx.prodMk dy using 1 <;> try rfl
  apply Prod.ext
  · change (s θ)⁻¹ * ((1 - x θ^2) * (1 - 2 * (unshear m (physicalAngle m r θ)).2)) = -z θ
    rw [physicalAngle, unshear_shear]
    change (s θ)⁻¹ * ((1-x θ^2) * (1-2*((1+z θ/s θ)/2))) = -z θ
    rw [← hsq]
    field_simp
    ring
  · simp only [Prod.smul_mk, smul_eq_mul, hamiltonian, physicalAngle, unshear_shear]
    change (s θ)⁻¹ * (m * x θ^(m-1)*((1-x θ^2)*(1-2*v θ)) + 2*x θ*v θ*(1-v θ)) = _
    simp only [v]
    change _ = m * x θ^(m-1) * -z θ +
      (0 + (x θ * s θ - z θ * ((0-2*x θ^(2-1)* -z θ)/(2*s θ))) / (s θ)^2) / 2
    rw [← hsq]
    field_simp
    ring

theorem closure_lowerSection_subset :
    closure lowerSection ⊆ {p : Point | p.1 = 0 ∧ p.2 ≤ 1/2} :=
  closure_minimal (fun _ hp => ⟨hp.1, hp.2.2.le⟩)
    ((isClosed_eq continuous_fst continuous_const).inter (isClosed_le continuous_snd continuous_const))

/-- Integral of K dx around the positively oriented physical oval in angle. -/
def angularIntegral (m : ℕ) (h : ℝ) (K : Point → ℝ) : ℝ :=
  ∫ θ in 0..2*π, K (physicalAngle m (radius h) θ) * (radius h * cos θ)

private theorem horizontal_component (m : ℕ) {r : ℝ} (hr : r ∈ Ioo 0 1) (θ : ℝ) :
    (hamiltonian m (physicalAngle m r θ)).1 =
      sqrt (1-(diskAngle r θ).1^2) * (r * cos θ) := by
  have hp : 0 < 1-(diskAngle r θ).1^2 := sub_pos.mpr (disk_fst_sq_lt (diskAngle_mem hr θ))
  let s := sqrt (1-(diskAngle r θ).1^2)
  have hsq : s^2 = 1-(diskAngle r θ).1^2 := Real.sq_sqrt hp.le
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  change (1-(diskAngle r θ).1^2)*(1-2*(unshear m (physicalAngle m r θ)).2) = s * (r * cos θ)
  rw [physicalAngle, unshear_shear]
  change (1-(diskAngle r θ).1^2)*(1-2*((1+(-r*cos θ)/s)/2)) = s * (r * cos θ)
  rw [← hsq]
  field_simp [hs]
  ring

/-- Each regular oval is the image of a global solution of the actual positive
multiple of the Hamiltonian. Its least positive period is its first return
to the lower section, and its open turn avoids even the section's closure. -/
theorem exists_regular_oval_flight_with_integrals {m : ℕ} (hm : m ≠ 0) {h : ℝ} (h0 : 0 < h) (h1 : h < 1/4)
    (S : Point → ℝ) (hc : Continuous S) (hpos : ∀ p ∈ physicalOval m h, 0 < S p) :
    ∃ T > 0, ∃ γ : ℝ → Point,
      γ 0 = lowerPoint h ∧ range γ = physicalOval m h ∧
      (∀ t, HasDerivAt γ (S (γ t) • hamiltonian m (γ t)) t) ∧
      IsLeast {s : ℝ | 0 < s ∧ Periodic γ s} T ∧
      IsLeast {s : ℝ | 0 < s ∧ γ s ∈ lowerSection} T ∧
      (∀ t ∈ Ioo 0 T, γ t ∉ closure lowerSection) ∧ (∃ t, γ t ≠ γ 0) ∧
      ∀ K : Point → ℝ, Continuous K →
        (∫ t in 0..T, K (γ t) * (S (γ t) * (hamiltonian m (γ t)).1)) = angularIntegral m h K := by
  let r := radius h
  let a := physicalAngle m r
  let w := angularSpeed m S r
  have hr : r ∈ Ioo 0 1 := ⟨radius_pos h1, radius_lt_one h0⟩
  have hsq (θ : ℝ) : 0 < sqrt (1 - (diskAngle r θ).1^2) :=
    Real.sqrt_pos.mpr (sub_pos.mpr (disk_fst_sq_lt (diskAngle_mem hr θ)))
  have hpath : Continuous a := continuous_iff_continuousAt.mpr fun θ =>
    (angle_tangent m hr θ).continuousAt
  have ran : range a = physicalOval m h := range_physicalAngle m h0 h1
  have hw : Continuous w := by
    apply (hc.comp hpath).mul
    dsimp [diskAngle]
    fun_prop
  have hp (θ : ℝ) : 0 < w θ :=
    mul_pos (hpos (a θ) (ran ▸ mem_range_self θ)) (hsq θ)
  have hrep : Periodic w (2*π) := by
    intro θ
    simp [w, angularSpeed, physicalAngle_periodic m r θ, diskAngle, Real.sin_periodic θ]
  let c := PlanarDynamics.angularClock (by positivity : 0 < 2*π) hw hp hrep
  let tangent := fun θ => (sqrt (1-(diskAngle r θ).1^2))⁻¹ • hamiltonian m (a θ)
  have hfield (θ : ℝ) : w θ • tangent θ = S (a θ) • hamiltonian m (a θ) := by
    dsimp only [w, angularSpeed, tangent, a]
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hsq θ).ne', mul_one]
  have az : a 0 = lowerPoint h := physicalAngle_zero m hm h
  have hab (θ : ℝ) (hθ : θ ∈ Ioo 0 (2*π)) : a θ ∉ closure lowerSection :=
    fun hmemb => physicalAngle_avoids_lower hm hr.1 hθ (closure_lowerSection_subset hmemb)
  obtain ⟨dγ, rep, start, image, first⟩ := c.periodic_flight a tangent
    (fun p => S p • hamiltonian m p) lowerSection (angle_tangent m hr) hfield
    (physicalAngle_periodic m r) (az ▸ lowerPoint_section h0 h1)
    (fun θ hθ hy => hab θ hθ (subset_closure hy))
  refine ⟨c.period, c.period_pos, _, start.trans az, image.trans ran, dγ, ⟨⟨c.period_pos, rep⟩, ?_⟩,
    first, (fun t ht => hab _ (c.phase_mem_first_turn ht)), ?_, ?_⟩
  · intro s hs
    apply first.2
    refine ⟨hs.1, ?_⟩
    have hz := hs.2 0
    simp only [zero_add] at hz
    change a (c.phase s) ∈ lowerSection
    rw [hz, c.phase_zero, az]
    exact lowerPoint_section h0 h1
  · refine ⟨c.phase.symm (π/2), ?_⟩
    rw [c.phase.apply_symm_apply, c.phase_zero, az]
    intro bad
    have hx := congrArg Prod.fst bad
    change r * sin (π/2) = 0 at hx
    rw [Real.sin_pi_div_two, mul_one] at hx
    exact hr.1.ne' hx

  · intro K hk
    have hi := c.integral_one_turn hw (fun θ => K (a θ) * (r * cos θ))
      ((hk.comp hpath).mul (continuous_const.mul Real.continuous_cos))
    apply Eq.trans _ hi
    apply intervalIntegral.integral_congr
    intro t _
    simp only [a, horizontal_component m hr, w, angularSpeed]
    ring

/-- Each regular oval is the image of a global solution of the actual positive
multiple of the Hamiltonian. Its least positive period is its first return
to the lower section, and its open turn avoids even the section's closure. -/
theorem exists_regular_oval_flight {m : ℕ} (hm : m ≠ 0) {h : ℝ} (h0 : 0 < h) (h1 : h < 1/4)
    (S : Point → ℝ) (hc : Continuous S) (hpos : ∀ p ∈ physicalOval m h, 0 < S p) :
    ∃ T > 0, ∃ γ : ℝ → Point,
      γ 0 = lowerPoint h ∧ range γ = physicalOval m h ∧
      (∀ t, HasDerivAt γ (S (γ t) • hamiltonian m (γ t)) t) ∧
      IsLeast {s : ℝ | 0 < s ∧ Periodic γ s} T ∧
      IsLeast {s : ℝ | 0 < s ∧ γ s ∈ lowerSection} T ∧
      (∀ t ∈ Ioo 0 T, γ t ∉ closure lowerSection) ∧ (∃ t, γ t ≠ γ 0) := by
  obtain ⟨T, hT, γ, hγ, hrange, hode, hper, hfirst, havoid, hnon, _⟩ :=
    exists_regular_oval_flight_with_integrals hm h0 h1 S hc hpos
  exact ⟨T, hT, γ, hγ, hrange, hode, hper, hfirst, havoid, hnon⟩

end QuarticHilbert.Oval
