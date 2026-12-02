module

public import QuarticHilbert.OvalGeometry
public import PlanarDynamics.RadialGraph
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Separation.Hausdorff

/-! The physical fiber is homeomorphic to the unit circle. -/

@[expose] public noncomputable section

namespace QuarticHilbert.Oval

open Set Metric Bornology

/-- A point on the Euclidean circle at energy h in rectified disk coordinates. -/
def diskPoint (h : ℝ) (z : Circle) : Point :=
  (radius h * (z : ℂ).re, radius h * (z : ℂ).im)

theorem radiusSq_diskPoint (h : ℝ) (z : Circle) : radiusSq (diskPoint h z) = radius h ^ 2 := by
  have hnorm := z.normSq_coe
  rw [Complex.normSq_apply] at hnorm
  change (radius h * _) ^ 2 + (radius h * _) ^ 2 = _
  calc
    _ = radius h ^ 2 * ((z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im) := by ring
    _ = _ := by rw [hnorm, mul_one]

theorem diskPoint_mem {h : ℝ} (h0 : 0 < h) (h1 : h < 1 / 4) (z : Circle) :
    diskPoint h z ∈ disk := by
  change radiusSq _ < 1
  rw [radiusSq_diskPoint, radius_sq h1.le]
  linarith

/-- Explicit circle parametrization in the sheared physical plane. -/
def ovalPoint (m : ℕ) (h : ℝ) (z : Circle) : Point := shear m (fromDisk (diskPoint h z))

theorem ovalPoint_mem (m : ℕ) {h : ℝ} (h0 : 0 < h) (h1 : h < 1 / 4) (z : Circle) :
    ovalPoint m h z ∈ physicalOval m h := by
  have hd := diskPoint_mem h0 h1 z
  have hb : unshear m (ovalPoint m h z) ∈ box := by simpa [ovalPoint] using fromDisk_mem hd
  rw [mem_oval_iff_disk_circle hb]
  simp only [ovalPoint, unshear_shear, toDisk_fromDisk (disk_fst_sq_lt hd), radiusSq_diskPoint,
    radius_sq h1.le]

theorem continuous_diskPoint (h : ℝ) : Continuous (diskPoint h) := by
  change Continuous (fun z : Circle => (radius h * (z : ℂ).re, radius h * (z : ℂ).im))
  exact (continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val)).prodMk
    (continuous_const.mul (Complex.continuous_im.comp continuous_subtype_val))

theorem continuous_ovalPoint (m : ℕ) {h : ℝ} (h0 : 0 < h) (h1 : h < 1 / 4) :
    Continuous (ovalPoint m h) := continuous_iff_continuousAt.mpr fun z =>
  (smooth_shear m).continuous.continuousAt.comp
    ((smoothAt_fromDisk (disk_fst_sq_lt (diskPoint_mem h0 h1 z))).continuousAt.comp
      (continuous_diskPoint h).continuousAt)

theorem ovalPoint_injective (m : ℕ) {h : ℝ} (h0 : 0 < h) (h1 : h < 1 / 4) :
    Function.Injective (ovalPoint m h) := by
  intro z w eq
  have hzw := congrArg (fun p => toDisk (unshear m p)) eq
  simp only [ovalPoint, unshear_shear, toDisk_fromDisk (disk_fst_sq_lt (diskPoint_mem h0 h1 z)),
    toDisk_fromDisk (disk_fst_sq_lt (diskPoint_mem h0 h1 w))] at hzw
  apply Circle.ext
  apply Complex.ext
  · exact mul_left_cancel₀ (radius_pos h1).ne' (congrArg Prod.fst hzw)
  · exact mul_left_cancel₀ (radius_pos h1).ne' (congrArg Prod.snd hzw)

theorem exists_ovalPoint {p : Point} {m : ℕ} {h : ℝ} (h1 : h < 1 / 4)
    (hp : p ∈ physicalOval m h) : ∃ z : Circle, ovalPoint m h z = p := by
  let q := toDisk (unshear m p)
  let u : ℂ := ⟨q.1 / radius h, q.2 / radius h⟩
  have hr := (radius_pos h1).ne'
  have hq : radiusSq q = radius h ^ 2 :=
    ((mem_oval_iff_disk_circle hp.1).1 hp).trans (radius_sq h1.le).symm
  have hu : Complex.normSq u = 1 := by
    rw [Complex.normSq_apply]
    change (q.1 / radius h) * (q.1 / radius h) + (q.2 / radius h) * (q.2 / radius h) = 1
    field_simp
    simpa [radiusSq, sq] using hq
  have hun : ‖u‖ = 1 := by
    rw [← u.sq_norm] at hu
    nlinarith [norm_nonneg u]
  let z : Circle := ⟨u, mem_sphere_zero_iff_norm.mpr hun⟩
  have hz : diskPoint h z = q := by
    apply Prod.ext
    · change radius h * (q.1 / radius h) = q.1
      field_simp
    · change radius h * (q.2 / radius h) = q.2
      field_simp
  exact ⟨z, by simp only [ovalPoint, hz, q, fromDisk_toDisk hp.1.1, shear_unshear]⟩

/-- The actual fiber with its subspace topology is a topological circle. -/
def ovalHomeomorph (m : ℕ) {h : ℝ} (h0 : 0 < h) (h1 : h < 1 / 4) :
    Circle ≃ₜ physicalOval m h := by
  let f : Circle → physicalOval m h := fun z => ⟨ovalPoint m h z, ovalPoint_mem m h0 h1 z⟩
  have hf : Continuous f := (continuous_ovalPoint m h0 h1).subtype_mk _
  let e := Equiv.ofBijective f ⟨fun _ _ hzw => ovalPoint_injective m h0 h1 (congrArg Subtype.val hzw),
    fun p => (exists_ovalPoint h1 p.2).imp fun z hz => Subtype.ext hz⟩
  exact e.toHomeomorphOfContinuousClosed hf hf.isClosedMap

/-- At a fixed positive energy, clipping the chart's vertical scale away from
zero extends it to the whole plane and agrees on and inside the energy circle. -/
def chartWeight (h x : ℝ) : ℝ := Real.sqrt (max (1 - x ^ 2) (4 * h))

theorem chartWeight_pos {h : ℝ} (hh : 0 < h) (x : ℝ) : 0 < chartWeight h x :=
  Real.sqrt_pos.mpr (lt_of_lt_of_le (by linarith : 0 < 4 * h) (le_max_right _ _))

theorem continuous_chartWeight (h : ℝ) : Continuous (chartWeight h) :=
  Real.continuous_sqrt.comp ((continuous_const.sub (continuous_id.pow 2)).max continuous_const)

def extendedDisk (h : ℝ) (p : Point) : Point := (p.1, (2 * p.2 - 1) * chartWeight h p.1)

def extendedDiskInv (h : ℝ) (q : Point) : Point := (q.1, (1 + q.2 / chartWeight h q.1) / 2)

def extendedDiskHomeomorph {h : ℝ} (hh : 0 < h) : Point ≃ₜ Point where
  toFun := extendedDisk h
  invFun := extendedDiskInv h
  left_inv p := by
    apply Prod.ext
    · rfl
    · simp only [extendedDisk, extendedDiskInv, mul_div_cancel_right₀ _ (chartWeight_pos hh p.1).ne']
      ring
  right_inv q := by
    apply Prod.ext
    · rfl
    · simp only [extendedDisk, extendedDiskInv]
      field_simp [(chartWeight_pos hh q.1).ne']
      ring
  continuous_toFun := continuous_fst.prodMk
    (((continuous_const.mul continuous_snd).sub continuous_const).mul
      ((continuous_chartWeight h).comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk
    ((continuous_const.add (continuous_snd.div ((continuous_chartWeight h).comp continuous_fst)
      fun p => (chartWeight_pos hh p.1).ne')).div_const 2)

def shearHomeomorph (m : ℕ) : Point ≃ₜ Point where
  toFun := shear m
  invFun := unshear m
  left_inv := unshear_shear m
  right_inv := shear_unshear m
  continuous_toFun := (smooth_shear m).continuous
  continuous_invFun := (smooth_unshear m).continuous

/-- A global plane homeomorphism adapted to one regular physical energy. -/
def globalChart (m : ℕ) {h : ℝ} (hh : 0 < h) : Point ≃ₜ ℂ :=
  ((shearHomeomorph m).symm.trans (extendedDiskHomeomorph hh)).trans
    Complex.equivRealProdCLM.symm.toHomeomorph

theorem globalChart_sq (m : ℕ) {h : ℝ} (hh : 0 < h) (p : Point) :
    ‖globalChart m hh p‖ ^ 2 = radiusSq (extendedDisk h (unshear m p)) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  change _ * _ + _ * _ = _ ^ 2 + _ ^ 2
  simp only [sq]
  rfl

theorem extendedDisk_eq_toDisk {h : ℝ} {p : Point} (hp : p.1 ^ 2 ≤ 1 - 4 * h) :
    extendedDisk h p = toDisk p := by
  simp only [extendedDisk, toDisk, chartWeight, max_eq_left (by linarith : 4*h ≤ 1 - p.1 ^ 2)]

private theorem first_sq_le_radiusSq (q : Point) : q.1 ^ 2 ≤ radiusSq q :=
  le_add_of_nonneg_right (sq_nonneg q.2)

/-- Both sides of the energy oval use the original chart wherever the global
radius is at most the oval radius. In particular this region lies in the box. -/
private theorem globalChart_inner {m : ℕ} {h : ℝ} (hh : 0 < h) {p : Point}
    (hp : ‖globalChart m hh p‖ ^ 2 ≤ 1 - 4 * h) :
    unshear m p ∈ box ∧ ‖globalChart m hh p‖ ^ 2 = 1 - 4 * energy m p := by
  have hsq := globalChart_sq m hh p
  have hx : (unshear m p).1 ^ 2 ≤ 1 - 4 * h :=
    (first_sq_le_radiusSq (extendedDisk h (unshear m p))).trans (hsq ▸ hp)
  rw [extendedDisk_eq_toDisk hx] at hsq
  have hstrip : (unshear m p).1 ^ 2 < 1 := by linarith
  have hdisk : toDisk (unshear m p) ∈ disk := by
    change radiusSq _ < 1
    linarith
  exact ⟨by simpa [fromDisk_toDisk hstrip] using fromDisk_mem hdisk,
    hsq.trans (radiusSq_toDisk hstrip.le)⟩

private theorem globalChart_sq_of_energy_le {m : ℕ} {h : ℝ} (hh : 0 < h) {p : Point}
    (hb : unshear m p ∈ box) (he : h ≤ energy m p) :
    ‖globalChart m hh p‖ ^ 2 = 1 - 4 * energy m p := by
  have hsq : radiusSq (toDisk (unshear m p)) = 1 - 4 * energy m p :=
    radiusSq_toDisk hb.1.le
  have hx := first_sq_le_radiusSq (toDisk (unshear m p))
  change (unshear m p).1 ^ 2 ≤ _ at hx
  rw [globalChart_sq, extendedDisk_eq_toDisk (by linarith : (unshear m p).1 ^ 2 ≤ 1 - 4*h)]
  exact hsq

theorem interior_eq_preimage_ball (m : ℕ) {h : ℝ} (h0 : 0 < h) (h1 : h < 1/4) :
    physicalInterior m h = globalChart m h0 ⁻¹' ball 0 (radius h) := by
  ext p
  change (_ ∧ h < energy m p) ↔ dist (globalChart m h0 p) 0 < radius h
  rw [dist_zero_right]
  have hr := radius_pos h1
  have hr2 := radius_sq h1.le
  constructor
  · rintro ⟨hb, he⟩
    have hs := globalChart_sq_of_energy_le h0 hb he.le
    nlinarith [norm_nonneg (globalChart m h0 p)]
  · intro hlt
    have hs : ‖globalChart m h0 p‖ ^ 2 < 1 - 4 * h := by
      rw [← hr2]
      exact sq_lt_sq' (by linarith [norm_nonneg (globalChart m h0 p)]) hlt
    obtain ⟨hb, he⟩ := globalChart_inner h0 hs.le
    exact ⟨hb, by linarith⟩

theorem oval_eq_preimage_sphere (m : ℕ) {h : ℝ} (h0 : 0 < h) (h1 : h < 1/4) :
    physicalOval m h = globalChart m h0 ⁻¹' sphere 0 (radius h) := by
  ext p
  change (_ ∧ energy m p = h) ↔ dist (globalChart m h0 p) 0 = radius h
  rw [dist_zero_right]
  have hr := radius_pos h1
  have hr2 := radius_sq h1.le
  constructor
  · rintro ⟨hb, he⟩
    have hs := globalChart_sq_of_energy_le h0 hb he.ge
    rw [he, ← hr2] at hs
    exact (sq_eq_sq₀ (norm_nonneg _) hr.le).mp hs
  · intro hlen
    have hs : ‖globalChart m h0 p‖ ^ 2 = 1 - 4 * h := by rw [hlen, hr2]
    obtain ⟨hb, he⟩ := globalChart_inner h0 hs.le
    exact ⟨hb, by linarith⟩

/-- The common center before the rational translation. -/
def center (m : ℕ) : Point := shear m (0, 1 / 2)

theorem center_mem_interior (m : ℕ) {h : ℝ} (hh : h < 1/4) : center m ∈ physicalInterior m h := by
  change unshear m (shear m _) ∈ box ∧ h < energy m (shear m _)
  rw [unshear_shear, energy_shear]
  exact ⟨by norm_num [box], by norm_num [boxEnergy]; linarith⟩

theorem interior_eq_connectedComponent {m : ℕ} {h : ℝ} (h0 : 0 < h) (h1 : h < 1/4)
    {p : Point} (hp : p ∈ physicalInterior m h) :
    physicalInterior m h = connectedComponentIn (physicalOval m h)ᶜ p := by
  rw [interior_eq_preimage_ball m h0 h1] at hp ⊢
  rw [oval_eq_preimage_sphere m h0 h1]
  exact (PlanarDynamics.component_preimage_sphere_compl_of_norm_lt (globalChart m h0)
    (by simpa [mem_ball] using hp)).symm

/-- Every point off the oval belongs to a bounded complementary component
exactly when it lies in the open physical superlevel. -/
theorem bounded_component_iff_interior {m : ℕ} {h : ℝ} (h0 : 0 < h) (h1 : h < 1/4)
    {p : Point} (hp : p ∉ physicalOval m h) :
    IsBounded (connectedComponentIn (physicalOval m h)ᶜ p) ↔ p ∈ physicalInterior m h := by
  rw [oval_eq_preimage_sphere m h0 h1] at hp ⊢
  rw [interior_eq_preimage_ball m h0 h1]
  exact PlanarDynamics.bounded_component_preimage_sphere_compl_iff _ (radius_pos h1).le hp

theorem interior_bounded (m : ℕ) {h : ℝ} (h0 : 0 < h) (h1 : h < 1/4) :
    IsBounded (physicalInterior m h) := by
  have hmem := center_mem_interior m h1
  have hoff : center m ∉ physicalOval m h := fun hc => (ne_of_gt hmem.2) hc.2
  exact (interior_eq_connectedComponent h0 h1 hmem).symm ▸
    ((bounded_component_iff_interior h0 h1 hoff).2 hmem)

theorem frontier_interior_eq_oval (m : ℕ) {h : ℝ} (h0 : 0 < h) (h1 : h < 1/4) :
    frontier (physicalInterior m h) = physicalOval m h := by
  rw [interior_eq_preimage_ball m h0 h1, oval_eq_preimage_sphere m h0 h1,
    ← Homeomorph.preimage_frontier, frontier_ball _ (radius_pos h1).ne']

theorem interior_isOpen (m : ℕ) {h : ℝ} (h0 : 0 < h) (h1 : h < 1/4) :
    IsOpen (physicalInterior m h) := by
  rw [interior_eq_preimage_ball m h0 h1]
  exact isOpen_ball.preimage (globalChart m h0).continuous

theorem oval_isCompact (m : ℕ) {h : ℝ} (h0 : 0 < h) (h1 : h < 1/4) :
    IsCompact (physicalOval m h) := by
  rw [oval_eq_preimage_sphere m h0 h1]
  exact (globalChart m h0).isCompact_preimage.2 (isCompact_sphere _ _)

/-- The regular region of the polynomial energy, in the sheared physical box. -/
def physicalAnnulus (m : ℕ) : Set Point := {p | unshear m p ∈ box ∧ energy m p < 1 / 4}

def diskCoordinate (m : ℕ) (p : Point) : ℂ := Complex.equivRealProdCLM.symm (toDisk (unshear m p))

theorem diskCoordinate_ovalPoint (m : ℕ) {h : ℝ} (h0 : 0 < h) (h1 : h < 1/4) (u : Circle) :
    diskCoordinate m (ovalPoint m h u) = radius h • (u : ℂ) := by
  rw [diskCoordinate, ovalPoint, unshear_shear, toDisk_fromDisk (disk_fst_sq_lt (diskPoint_mem h0 h1 u))]
  apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply, diskPoint, Complex.real_smul]

theorem direction_diskCoordinate_ovalPoint (m : ℕ) {h : ℝ} (h0 : 0 < h) (h1 : h < 1/4)
    (u : Circle) : PlanarDynamics.direction (diskCoordinate m (ovalPoint m h u)) = u := by
  rw [diskCoordinate_ovalPoint m h0 h1, PlanarDynamics.direction_pos_smul _ (radius_pos h1) _,
    PlanarDynamics.direction_circle]

/-- One product chart for all regular energies, with the second coordinate equal
to the actual polynomial energy and the first a point of the unit circle. -/
def periodAnnulusHomeomorph (m : ℕ) :
    (Circle × Ioo (0 : ℝ) (1/4)) ≃ₜ physicalAnnulus m := by
  let F : (Circle × Ioo (0 : ℝ) (1/4)) → physicalAnnulus m := fun p =>
    let h := ovalPoint_mem m p.2.2.1 p.2.2.2 p.1
    ⟨ovalPoint m p.2 p.1, h.1, h.2.trans_lt p.2.2.2⟩
  let G : (physicalAnnulus m) → Circle × Ioo (0 : ℝ) (1/4) := fun p =>
    (PlanarDynamics.direction (diskCoordinate m p), ⟨energy m p, boxEnergy_pos p.2.1, p.2.2⟩)
  refine ⟨⟨F, G, ?_, ?_⟩, ?_, ?_⟩
  · intro p
    apply Prod.ext
    · exact direction_diskCoordinate_ovalPoint m p.2.2.1 p.2.2.2 p.1
    · exact Subtype.ext (ovalPoint_mem m p.2.2.1 p.2.2.2 p.1).2
  · intro p
    have hp : (p : Point) ∈ physicalOval m (energy m p) := ⟨p.2.1, rfl⟩
    obtain ⟨u, hu⟩ := exists_ovalPoint p.2.2 hp
    have hdir := direction_diskCoordinate_ovalPoint m (boxEnergy_pos p.2.1) p.2.2 u
    change PlanarDynamics.direction (diskCoordinate m (ovalPoint m (energy m p) u)) = u at hdir
    rw [hu] at hdir
    apply Subtype.ext
    change ovalPoint m (energy m p) (PlanarDynamics.direction (diskCoordinate m p)) = _
    rwa [hdir]
  · apply Continuous.subtype_mk
    have hv : Continuous (fun p : Circle × Ioo (0 : ℝ) (1/4) => (p.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have hr : Continuous (fun p : Circle × Ioo (0 : ℝ) (1/4) => radius p.2) :=
      Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul hv))
    have hc : Continuous (fun p : Circle × Ioo (0 : ℝ) (1/4) => (p.1 : ℂ)) :=
      continuous_subtype_val.comp continuous_fst
    have hd : Continuous (fun p : Circle × Ioo (0 : ℝ) (1/4) => diskPoint p.2 p.1) :=
      (hr.mul (Complex.continuous_re.comp hc)).prodMk (hr.mul (Complex.continuous_im.comp hc))
    have hfrom : Continuous (fun p : Circle × Ioo (0 : ℝ) (1/4) => fromDisk (diskPoint p.2 p.1)) := by
      apply continuous_iff_continuousAt.mpr
      intro p
      exact ContinuousAt.comp (g := fromDisk) (f := fun q : Circle × Ioo (0 : ℝ) (1/4) =>
        diskPoint q.2 q.1) (smoothAt_fromDisk (disk_fst_sq_lt (diskPoint_mem p.2.2.1 p.2.2.2 p.1))).continuousAt
          hd.continuousAt
    exact (smooth_shear m).continuous.comp hfrom
  · apply Continuous.prodMk
    · apply continuous_iff_continuousAt.mpr
      intro p
      have hp : (p : Point) ∈ physicalOval m (energy m p) := ⟨p.2.1, rfl⟩
      obtain ⟨u, hu⟩ := exists_ovalPoint p.2.2 hp
      have hne : diskCoordinate m p ≠ 0 := by
        calc
          diskCoordinate m p = diskCoordinate m (ovalPoint m (energy m p) u) := congrArg _ hu.symm
          _ = radius (energy m p) • (u : ℂ) := diskCoordinate_ovalPoint m (boxEnergy_pos p.2.1) p.2.2 u
          _ ≠ 0 := smul_ne_zero (radius_pos p.2.2).ne' (Circle.coe_ne_zero _)
      have hs : Continuous (fun q : physicalAnnulus m => unshear m q) :=
        (smooth_unshear m).continuous.comp continuous_subtype_val
      have ht : ContinuousAt (fun q : physicalAnnulus m => toDisk (unshear m q)) p :=
        ContinuousAt.comp (f := fun q : physicalAnnulus m => unshear m q)
          (smoothAt_toDisk p.2.1.1).continuousAt hs.continuousAt
      have hz : ContinuousAt (fun q : physicalAnnulus m => diskCoordinate m q) p :=
        ContinuousAt.comp (f := fun q : physicalAnnulus m => toDisk (unshear m q))
          Complex.equivRealProdCLM.symm.continuous.continuousAt ht
      exact ContinuousAt.comp (f := fun q : physicalAnnulus m => diskCoordinate m q)
        (PlanarDynamics.continuousAt_direction hne) hz
    · exact ((smooth_energy m).continuous.comp continuous_subtype_val).subtype_mk _

end QuarticHilbert.Oval
