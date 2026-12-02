module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! The period-annulus coordinates of Section 2. The square of the Euclidean
radius is written explicitly, since the product norm on ℝ × ℝ is the max norm. -/

@[expose] public noncomputable section

namespace QuarticHilbert.Oval

open Set
open scoped ContDiff

abbrev Point := ℝ × ℝ

def shear (m : ℕ) (p : Point) : Point := (p.1, p.1 ^ m + p.2)

def unshear (m : ℕ) (p : Point) : Point := (p.1, p.2 - p.1 ^ m)

@[simp] theorem unshear_shear (m : ℕ) (p : Point) : unshear m (shear m p) = p := by
  simp [shear, unshear]

@[simp] theorem shear_unshear (m : ℕ) (p : Point) : shear m (unshear m p) = p := by
  simp [shear, unshear]

theorem smooth_shear (m : ℕ) : ContDiff ℝ ∞ (shear m) :=
  contDiff_fst.prodMk ((contDiff_fst.pow m).add contDiff_snd)

theorem smooth_unshear (m : ℕ) : ContDiff ℝ ∞ (unshear m) :=
  contDiff_fst.prodMk (contDiff_snd.sub (contDiff_fst.pow m))

def boxEnergy (p : Point) : ℝ := (1 - p.1 ^ 2) * p.2 * (1 - p.2)

def energy (m : ℕ) (p : Point) : ℝ := boxEnergy (unshear m p)

@[simp] theorem energy_shear (m : ℕ) (p : Point) : energy m (shear m p) = boxEnergy p := by
  simp [energy]

theorem smooth_boxEnergy : ContDiff ℝ ∞ boxEnergy :=
  ((contDiff_const.sub (contDiff_fst.pow 2)).mul contDiff_snd).mul
    (contDiff_const.sub contDiff_snd)

theorem smooth_energy (m : ℕ) : ContDiff ℝ ∞ (energy m) :=
  smooth_boxEnergy.comp (smooth_unshear m)

def radiusSq (p : Point) : ℝ := p.1 ^ 2 + p.2 ^ 2

def box : Set Point := {p | p.1 ^ 2 < 1 ∧ 0 < p.2 ∧ p.2 < 1}

def disk : Set Point := {p | radiusSq p < 1}

def toDisk (p : Point) : Point := (p.1, (2 * p.2 - 1) * Real.sqrt (1 - p.1 ^ 2))

def fromDisk (p : Point) : Point := (p.1, (1 + p.2 / Real.sqrt (1 - p.1 ^ 2)) / 2)

theorem disk_fst_sq_lt {p : Point} (hp : p ∈ disk) : p.1 ^ 2 < 1 := by
  change p.1 ^ 2 + p.2 ^ 2 < 1 at hp
  linarith [sq_nonneg p.2]

theorem radiusSq_toDisk {p : Point} (hp : p.1 ^ 2 ≤ 1) :
    radiusSq (toDisk p) = 1 - 4 * boxEnergy p := by
  simp only [radiusSq, toDisk, boxEnergy, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hp)]
  ring

theorem boxEnergy_pos {p : Point} (hp : p ∈ box) : 0 < boxEnergy p :=
  mul_pos (mul_pos (sub_pos.mpr hp.1) hp.2.1) (sub_pos.mpr hp.2.2)

theorem toDisk_mem {p : Point} (hp : p ∈ box) : toDisk p ∈ disk := by
  change radiusSq (toDisk p) < 1
  rw [radiusSq_toDisk hp.1.le]
  linarith [boxEnergy_pos hp]

theorem fromDisk_mem {p : Point} (hp : p ∈ disk) : fromDisk p ∈ box := by
  have hx := disk_fst_sq_lt hp
  have hs := Real.sqrt_pos.mpr (sub_pos.mpr hx)
  change p.1 ^ 2 + p.2 ^ 2 < 1 at hp
  have hb : p.2 ^ 2 < 1 - p.1 ^ 2 := by linarith
  have lt := Real.lt_sqrt_of_sq_lt hb
  have gt := Real.neg_sqrt_lt_of_sq_lt hb
  have hu := (div_lt_one hs).2 lt
  have hl : -1 < p.2 / Real.sqrt (1 - p.1 ^ 2) := (lt_div_iff₀ hs).2 (by linarith)
  exact ⟨hx, by change 0 < (1 + p.2 / _) / 2; linarith,
    by change (1 + p.2 / _) / 2 < 1; linarith⟩

theorem fromDisk_toDisk {p : Point} (hp : p.1 ^ 2 < 1) : fromDisk (toDisk p) = p := by
  have hs := (Real.sqrt_pos.mpr (sub_pos.mpr hp)).ne'
  apply Prod.ext
  · rfl
  · simp only [fromDisk, toDisk, mul_div_cancel_right₀ _ hs]
    ring

theorem toDisk_fromDisk {p : Point} (hp : p.1 ^ 2 < 1) : toDisk (fromDisk p) = p := by
  have hs := (Real.sqrt_pos.mpr (sub_pos.mpr hp)).ne'
  apply Prod.ext
  · rfl
  · simp only [toDisk, fromDisk]
    field_simp
    ring

theorem smoothAt_toDisk {p : Point} (hp : p.1 ^ 2 < 1) : ContDiffAt ℝ ∞ toDisk p := by
  apply contDiffAt_fst.prodMk
  exact ((contDiffAt_const.mul contDiffAt_snd).sub contDiffAt_const).mul
    ((contDiffAt_const.sub (contDiffAt_fst.pow 2)).sqrt (sub_pos.mpr hp).ne')

theorem smoothAt_fromDisk {p : Point} (hp : p.1 ^ 2 < 1) : ContDiffAt ℝ ∞ fromDisk p := by
  apply contDiffAt_fst.prodMk
  apply ContDiffAt.div_const
  exact contDiffAt_const.add (contDiffAt_snd.div
    ((contDiffAt_const.sub (contDiffAt_fst.pow 2)).sqrt (sub_pos.mpr hp).ne')
    (Real.sqrt_pos.mpr (sub_pos.mpr hp)).ne')

/-- A global homeomorphism of the open box with the open Euclidean disk. -/
def boxDiskHomeomorph : box ≃ₜ disk where
  toFun p := ⟨toDisk p, toDisk_mem p.2⟩
  invFun q := ⟨fromDisk q, fromDisk_mem q.2⟩
  left_inv p := Subtype.ext (fromDisk_toDisk p.2.1)
  right_inv q := Subtype.ext (toDisk_fromDisk (disk_fst_sq_lt q.2))
  continuous_toFun := Continuous.subtype_mk
    (continuous_iff_continuousAt.mpr fun p =>
      (smoothAt_toDisk p.2.1).continuousAt.comp continuousAt_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_iff_continuousAt.mpr fun q =>
      (smoothAt_fromDisk (disk_fst_sq_lt q.2)).continuousAt.comp continuousAt_subtype_val) _

/-- Euclidean radius of the energy circle. -/
def radius (h : ℝ) : ℝ := Real.sqrt (1 - 4 * h)

theorem radius_pos {h : ℝ} (hh : h < 1 / 4) : 0 < radius h :=
  Real.sqrt_pos.mpr (by linarith)

theorem radius_sq {h : ℝ} (hh : h ≤ 1 / 4) : radius h ^ 2 = 1 - 4 * h :=
  Real.sq_sqrt (by linarith)

theorem radius_lt_one {h : ℝ} (hh : 0 < h) : radius h < 1 :=
  (Real.sqrt_lt' zero_lt_one).mpr (by nlinarith)

/-- The unique lower crossing in box coordinates. -/
def lowerPoint (h : ℝ) : Point := (0, (1 - radius h) / 2)

def lowerSection : Set Point := {p | p.1 = 0 ∧ 0 < p.2 ∧ p.2 < 1 / 2}

theorem lowerPoint_section {h : ℝ} (h0 : 0 < h) (h1 : h < 1 / 4) :
    lowerPoint h ∈ lowerSection :=
  ⟨rfl, by change 0 < (1 - radius h) / 2; linarith [radius_lt_one h0],
    by change (1 - radius h) / 2 < 1 / 2; linarith [radius_pos h1]⟩

theorem lowerPoint_mem {h : ℝ} (h0 : 0 < h) (h1 : h < 1 / 4) : lowerPoint h ∈ box := by
  have hs := lowerPoint_section h0 h1
  exact ⟨by norm_num [lowerPoint], hs.2.1, hs.2.2.trans (by norm_num)⟩

@[simp] theorem boxEnergy_lowerPoint {h : ℝ} (hh : h ≤ 1 / 4) :
    boxEnergy (lowerPoint h) = h := by
  simp only [boxEnergy, lowerPoint, zero_pow (by decide : 2 ≠ 0), sub_zero, one_mul]
  nlinarith [radius_sq hh]

@[simp] theorem toDisk_lowerPoint (h : ℝ) : toDisk (lowerPoint h) = (0, -radius h) := by
  apply Prod.ext
  · rfl
  · simp [toDisk, lowerPoint]
    ring

@[simp] theorem shear_lowerPoint {m : ℕ} (hm : m ≠ 0) (h : ℝ) :
    shear m (lowerPoint h) = lowerPoint h := by simp [shear, lowerPoint, hm]

theorem lowerSection_unique {h : ℝ} (h0 : 0 < h) (h1 : h < 1 / 4)
    {p : Point} (hp : p ∈ lowerSection) (he : boxEnergy p = h) : p = lowerPoint h := by
  have hx : p.1 = 0 := hp.1
  have hu := hp.2.2
  have hv := (lowerPoint_section h0 h1).2.2
  have he' := boxEnergy_lowerPoint h1.le
  have hfactor : (p.2 - (lowerPoint h).2) * (1 - p.2 - (lowerPoint h).2) = 0 := by
    simp [boxEnergy, hx] at he
    change (1 - (0 : ℝ) ^ 2) * (lowerPoint h).2 * (1 - (lowerPoint h).2) = h at he'
    norm_num at he'
    nlinarith
  have hpos : 0 < 1 - p.2 - (lowerPoint h).2 := by linarith
  exact Prod.ext hx (sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hpos.ne'))

/-- The physical regular fiber and its open superlevel domain inside the sheared box. -/
def physicalOval (m : ℕ) (h : ℝ) : Set Point := {p | unshear m p ∈ box ∧ energy m p = h}

def physicalInterior (m : ℕ) (h : ℝ) : Set Point := {p | unshear m p ∈ box ∧ h < energy m p}

theorem mem_oval_iff_disk_circle {p : Point} {m : ℕ} {h : ℝ}
    (hp : unshear m p ∈ box) : p ∈ physicalOval m h ↔
    radiusSq (toDisk (unshear m p)) = 1 - 4 * h := by
  rw [radiusSq_toDisk hp.1.le]
  change (_ ∧ boxEnergy (unshear m p) = h) ↔ _
  constructor
  · rintro ⟨_, he⟩
    rw [he]
  · intro he
    exact ⟨hp, by linarith⟩

theorem mem_interior_iff_disk_lt {p : Point} {m : ℕ} {h : ℝ}
    (hp : unshear m p ∈ box) : p ∈ physicalInterior m h ↔
    radiusSq (toDisk (unshear m p)) < 1 - 4 * h := by
  rw [radiusSq_toDisk hp.1.le]
  change (_ ∧ h < boxEnergy (unshear m p)) ↔ _
  constructor
  · rintro ⟨_, he⟩
    linarith
  · intro he
    exact ⟨hp, by linarith⟩

theorem oval_lowerPoint {m : ℕ} (hm : m ≠ 0) {h : ℝ} (h0 : 0 < h) (h1 : h < 1 / 4) :
    lowerPoint h ∈ physicalOval m h := by
  have hfixed : unshear m (lowerPoint h) = lowerPoint h := by
    simpa only [shear_lowerPoint hm] using unshear_shear m (lowerPoint h)
  exact ⟨by rw [hfixed]; exact lowerPoint_mem h0 h1, by simp [energy, hfixed, boxEnergy_lowerPoint h1.le]⟩

theorem interior_strictly_nested (m : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1/4) :
    physicalInterior m b ⊂ physicalInterior m a := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun p hp => ⟨hp.1, hab.trans hp.2⟩, ?_⟩
  intro heq
  have hw := lowerPoint_mem (ha.trans hab) hb
  have hm : shear m (lowerPoint b) ∈ physicalInterior m a := by
    exact ⟨by simpa using hw, by simpa [boxEnergy_lowerPoint hb.le] using hab⟩
  rw [← heq] at hm
  exact (lt_irrefl b) (by simpa [boxEnergy_lowerPoint hb.le] using hm.2)

theorem boxEnergy_partials (p : Point) :
    fderiv ℝ boxEnergy p (1, 0) = -2 * p.1 * p.2 * (1 - p.2) ∧
    fderiv ℝ boxEnergy p (0, 1) = (1 - p.1 ^ 2) * (1 - 2 * p.2) := by
  have he := (smooth_boxEnergy.differentiable (by norm_num)).differentiableAt (x := p)
  have h₁ := he.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const _ p.2))
  have h₂ := he.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const _ p.1).prodMk (hasDerivAt_id p.2))
  have hx := (((hasDerivAt_const p.1 1).sub ((hasDerivAt_id p.1).pow 2)).mul_const p.2).mul_const (1 - p.2)
  have hv := (((hasDerivAt_id p.2).const_mul (1 - p.1 ^ 2)).mul ((hasDerivAt_const p.2 1).sub (hasDerivAt_id p.2)))
  constructor
  · simpa using h₁.unique hx
  · have e := h₂.unique hv
    change _ = (1 - p.1 ^ 2) * 1 * (1 - p.2) + (1 - p.1 ^ 2) * p.2 * (0 - 1) at e
    rw [e]
    ring

theorem regular_boxEnergy {p : Point} (hp : p ∈ box) (he : boxEnergy p < 1 / 4) :
    fderiv ℝ boxEnergy p ≠ 0 := by
  intro h
  obtain ⟨hx, hv⟩ := boxEnergy_partials p
  rw [h] at hx hv
  simp only [zero_apply] at hx hv
  have hv' : 1 - 2 * p.2 = 0 :=
    (mul_eq_zero.mp hv.symm).resolve_left (sub_pos.mpr hp.1).ne'
  have hx' := (mul_eq_zero.mp hx.symm).resolve_right (sub_pos.mpr hp.2.2).ne'
  have hx'' := (mul_eq_zero.mp hx').resolve_right hp.2.1.ne'
  have hz : p.1 = 0 := by linarith
  have hh : p.2 = 1/2 := by linarith
  norm_num [boxEnergy, hz, hh] at he

theorem regular_energy {m : ℕ} {h : ℝ} {p : Point} (hp : p ∈ physicalOval m h) (hh : h < 1/4) :
    fderiv ℝ (energy m) p ≠ 0 := by
  intro hzero
  have hreg := regular_boxEnergy hp.1 (hp.2.trans_lt hh)
  have heq : (energy m) ∘ (shear m) = boxEnergy := funext (energy_shear m)
  have hcomp := fderiv_comp (𝕜 := ℝ) (unshear m p)
    ((smooth_energy m).differentiable (by norm_num) _) ((smooth_shear m).differentiable (by norm_num) _)
  rw [heq, shear_unshear, hzero, ContinuousLinearMap.zero_comp] at hcomp
  exact hreg hcomp
end QuarticHilbert.Oval
