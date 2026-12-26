module

public import QuarticHilbert.OvalFlight
public import PlanarDynamics.LineIntegralVariation

/-! The moving-oval estimate in Lemma 4.1. Differentiating the angular
parametrization and integrating a full angular derivative removes the
horizontal derivative of the kernel. -/

@[expose] public noncomputable section
namespace QuarticHilbert.Oval
open Real Set Filter
open scoped Topology ContDiff Real

def boxAngle (r θ : ℝ) : Point := fromDisk (diskAngle r θ)

def lineFlux (k : Point → ℝ) (r : ℝ) : ℝ :=
  ∫ θ in 0..2*π, k (boxAngle r θ) * (r*cos θ)

def width (r θ : ℝ) : ℝ := sqrt (1-(diskAngle r θ).1^2)

theorem width_pos {r : ℝ} (hr : r ∈ Ioo 0 1) (θ : ℝ) : 0 < width r θ :=
  sqrt_pos.mpr (sub_pos.mpr (disk_fst_sq_lt (diskAngle_mem hr θ)))

theorem continuous_width : Continuous (Function.uncurry width) := by
  change Continuous (fun p : Point => sqrt (1-(p.1*sin p.2)^2))
  fun_prop

theorem smoothAt_boxAngle {p : Point} (hr : p.1 ∈ Ioo 0 1) :
    ContDiffAt ℝ ∞ (Function.uncurry boxAngle) p :=
  (smoothAt_fromDisk (disk_fst_sq_lt (diskAngle_mem hr p.2))).comp p (by
    dsimp [diskAngle]
    fun_prop)

/-- Differential of the inverse chart's vertical coordinate. -/
def verticalSpeed (x z s dx dz : ℝ) := (dz/s + z*x*dx/s^3)/2

private theorem hasDerivAt_fromDisk_curve {x z : ℝ → ℝ} {dx dz t : ℝ}
    (hx : HasDerivAt x dx t) (hz : HasDerivAt z dz t) (h : x t ^ 2 < 1) :
    HasDerivAt (fun t => fromDisk (x t,z t))
      (dx,verticalSpeed (x t) (z t) (sqrt (1-x t^2)) dx dz) t := by
  let s := sqrt (1-x t^2)
  have hs : 0 < s := sqrt_pos.mpr (sub_pos.mpr h)
  have ds := (((hasDerivAt_const t (1:ℝ)).sub (hx.pow 2)).sqrt (sub_pos.mpr h).ne')
  have dv := ((hasDerivAt_const t (1:ℝ)).add (hz.div ds hs.ne')).div_const 2
  apply hx.prodMk
  convert dv using 1
  change (dz/s + z t*x t*dx/s^3)/2 =
    (0 + (dz*s - z t*((0-2*x t^(2-1)*dx)/(2*s)))/s^2)/2
  field_simp [hs.ne']
  ring

def radiusTangent (r θ : ℝ) : Point :=
  let p := diskAngle r θ
  (sin θ, verticalSpeed p.1 p.2 (width r θ) (sin θ) (-cos θ))

def angleTangent (r θ : ℝ) : Point :=
  let p := diskAngle r θ
  (r*cos θ, verticalSpeed p.1 p.2 (width r θ) (r*cos θ) (r*sin θ))

theorem radius_deriv_boxAngle {r : ℝ} (hr : r ∈ Ioo 0 1) (θ : ℝ) :
    HasDerivAt (fun s => boxAngle s θ) (radiusTangent r θ) r := by
  apply hasDerivAt_fromDisk_curve (x := fun s => s*sin θ) (z := fun s => -s*cos θ)
    (dx := sin θ) (dz := -cos θ)
  · simpa using (hasDerivAt_id r).mul_const (sin θ)
  · simpa using (hasDerivAt_id r).neg.mul_const (cos θ)
  · exact disk_fst_sq_lt (diskAngle_mem hr θ)

theorem angle_deriv_boxAngle {r : ℝ} (hr : r ∈ Ioo 0 1) (θ : ℝ) :
    HasDerivAt (boxAngle r) (angleTangent r θ) θ := by
  apply hasDerivAt_fromDisk_curve (x := fun s => r*sin s) (z := fun s => -r*cos s)
    (dx := r*cos θ) (dz := r*sin θ)
  · exact (Real.hasDerivAt_sin θ).const_mul r
  · simpa using (Real.hasDerivAt_cos θ).const_mul (-r)
  · exact disk_fst_sq_lt (diskAngle_mem hr θ)

theorem boxAngle_jacobian {r : ℝ} (hr : r ∈ Ioo 0 1) (θ : ℝ) :
    (radiusTangent r θ).2 * (r*cos θ) - (angleTangent r θ).2 * sin θ = -r / (2*width r θ) := by
  let s := width r θ
  have hs : s ≠ 0 := (width_pos hr θ).ne'
  dsimp only [radiusTangent, angleTangent, verticalSpeed, diskAngle]
  change ((-cos θ/s + (-r*cos θ)*(r*sin θ)*sin θ/s^3)/2) * (r*cos θ) -
    ((r*sin θ/s + (-r*cos θ)*(r*sin θ)*(r*cos θ)/s^3)/2) * sin θ = -r / (2*s)
  field_simp [hs]
  linear_combination -r * s^2 * Real.sin_sq_add_cos_sq θ

private theorem components (A : Point →L[ℝ] ℝ) (v : Point) :
    A v = v.1 * A (1,0) + v.2 * A (0,1) := by
  have e : v = v.1 • ((1,0) : ℝ × ℝ) + v.2 • ((0,1) : ℝ × ℝ) := by ext <;> simp
  calc
    A v = A (v.1 • ((1,0) : Point) + v.2 • ((0,1) : Point)) := congrArg A e
    _ = _ := by rw [map_add, map_smul, map_smul]; rfl

/-- Radial variation of the oriented integral of k dx. -/
theorem lineFlux_hasDerivAt (k : Point → ℝ) (hk : ContDiff ℝ 1 k) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt (lineFlux k)
      (∫ θ in 0..2*π, (fderiv ℝ k (boxAngle r θ)) (0,1) * (-r/(2*width r θ))) r := by
  let z := boxAngle r
  let A := fun θ => fderiv ℝ k (z θ)
  let n := fun θ => A θ (0,1) * (-r/(2*width r θ))
  let C := fun θ => A θ (angleTangent r θ)*sin θ + k (z θ)*cos θ
  let f := fun q : Point => k (boxAngle q.1 q.2) * (q.1*cos q.2)
  have zn : Continuous z := continuous_iff_continuousAt.mpr fun θ => (angle_deriv_boxAngle hr θ).continuousAt
  have wn : Continuous (width r) := continuous_width.comp (continuous_const.prodMk continuous_id)
  have An : Continuous A := (hk.continuous_fderiv (by simp)).comp zn
  have vc : Continuous (angleTangent r) := by
    change Continuous (fun θ => (r*cos θ, ((r*sin θ)/width r θ + (-r*cos θ)*(r*sin θ)*(r*cos θ)/(width r θ)^3)/2))
    have hn : ∀ θ, width r θ ≠ 0 := fun θ => (width_pos hr θ).ne'
    fun_prop (disch := first | exact hn | exact fun θ => pow_ne_zero _ (hn θ) | norm_num)
  have cn : Continuous n := by
    exact (An.clm_apply continuous_const).mul (continuous_const.div (continuous_const.mul wn) (fun θ => mul_ne_zero (by norm_num) (width_pos hr θ).ne'))
  have cc : Continuous C := ((An.clm_apply vc).mul Real.continuous_sin).add
    ((hk.continuous.comp zn).mul Real.continuous_cos)
  have cf : ContDiffOn ℝ 1 f (Ioo (0:ℝ) 1 ×ˢ uIcc 0 (2*π)) := by
    intro p hp
    apply ContDiffAt.contDiffWithinAt
    exact (hk.contDiffAt.comp p ((smoothAt_boxAngle hp.1).of_le (by simp))).mul
      (contDiffAt_fst.mul (Real.contDiff_cos.contDiffAt.comp p contDiffAt_snd))
  have dkt θ := (hk.differentiable (by simp) (z θ)).hasFDerivAt.comp_hasDerivAt θ (angle_deriv_boxAngle hr θ)
  have dkr θ := (hk.differentiable (by simp) (z θ)).hasFDerivAt.comp_hasDerivAt r (radius_deriv_boxAngle hr θ)
  apply PlanarDynamics.hasDerivAt_integral_of_closed_correction (f := f)
    (u := Ioo 0 1) (normal := n) (correction := C) (primitive := fun θ => k (z θ)*sin θ)
    (Ioo_mem_nhds hr.1 hr.2) cf cn.continuousOn cc.continuousOn
  · intro θ _
    have de := (dkr θ).mul ((hasDerivAt_id r).mul_const (cos θ))
    convert de using 1
    · rfl
    change n θ + C θ = A θ (radiusTangent r θ)*(r*cos θ) + k (z θ)*(1*cos θ)
    dsimp only [n,C]
    rw [← boxAngle_jacobian hr θ, components (A θ) (angleTangent r θ),
        components (A θ) (radiusTangent r θ)]
    dsimp only [angleTangent, radiusTangent]
    ring
  · intro θ _
    exact (dkt θ).mul (Real.hasDerivAt_sin θ)
  · simp

/-- Signed energy derivative of the angular integral at an interior oval. -/
def energyFlux (k : Point → ℝ) (h : ℝ) := lineFlux k (radius h)

theorem radius_hasDerivAt {h : ℝ} (h1 : h < 1/4) :
    HasDerivAt radius (-2 / radius h) h := by
  have hn : 0 < 1-4*h := by linarith
  have d := ((hasDerivAt_const h (1:ℝ)).sub ((hasDerivAt_id h).const_mul 4)).sqrt hn.ne'
  convert d using 1
  · rfl
  change -2 / radius h = (0-4*1)/(2*radius h)
  ring

theorem energyFlux_hasDerivAt (k : Point → ℝ) (hk : ContDiff ℝ 1 k) {h : ℝ}
    (hh : h ∈ Ioo 0 (1/4)) : HasDerivAt (energyFlux k)
      (∫ θ in 0..2*π, (fderiv ℝ k (boxAngle (radius h) θ)) (0,1) / width (radius h) θ) h := by
  have hr : radius h ∈ Ioo 0 1 := ⟨radius_pos hh.2, radius_lt_one hh.1⟩
  have d := (lineFlux_hasDerivAt k hk hr).comp h (radius_hasDerivAt hh.2)
  convert d using 1
  · rfl
  rw [← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  field_simp [hr.1.ne', (width_pos hr θ).ne']

theorem sqrt_energy_le_width {h : ℝ} (hh : h ∈ Ioo 0 (1/4)) (θ : ℝ) :
    2*sqrt h ≤ width (radius h) θ := by
  have hr : radius h ∈ Ioo 0 1 := ⟨radius_pos hh.2, radius_lt_one hh.1⟩
  have hw := width_pos hr θ
  have he : width (radius h) θ ^ 2 = 1 - (radius h * sin θ)^2 :=
    Real.sq_sqrt (sub_nonneg.mpr (disk_fst_sq_lt (diskAngle_mem hr θ)).le)
  have hi : sin θ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (cos θ)]
  have hp := mul_le_mul_of_nonneg_left hi (sq_nonneg (radius h))
  nlinarith [Real.sq_sqrt hh.1.le, Real.sqrt_nonneg h, radius_sq hh.2.le]

/-- The singularity in the energy derivative is integrable at the pinched oval. -/
theorem abs_deriv_energyFlux_le {k : Point → ℝ} (hk : ContDiff ℝ 1 k) {B : ℝ}
    (bound : ∀ p ∈ box, |(fderiv ℝ k p) (0,1)| ≤ B) {h : ℝ} (hh : h ∈ Ioo 0 (1/4)) :
    |deriv (energyFlux k) h| ≤ π*B/sqrt h := by
  let r := radius h
  have hr : r ∈ Ioo 0 1 := ⟨radius_pos hh.2, radius_lt_one hh.1⟩
  have hs := Real.sqrt_pos.mpr hh.1
  rw [(energyFlux_hasDerivAt k hk hh).deriv]
  have hbound (θ : ℝ) : ‖(fderiv ℝ k (boxAngle r θ)) (0,1) / width r θ‖ ≤ B/(2*sqrt h) := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (width_pos hr θ)]
    have hb := bound (boxAngle r θ) (fromDisk_mem (diskAngle_mem hr θ))
    exact div_le_div₀ ((abs_nonneg _).trans hb) hb (by positivity) (sqrt_energy_le_width hh θ)
  have I := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2*π) (fun θ _ => hbound θ)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : 0 < 2*π)] at I
  convert I using 1
  ring

/-- The substitution h=u² removes the singularity in the energy derivative. -/
theorem energyFlux_modulus {k : Point → ℝ} (hk : ContDiff ℝ 1 k) {B : ℝ}
    (bound : ∀ p ∈ box, |(fderiv ℝ k p) (0,1)| ≤ B) {a h : ℝ}
    (ha : 0 < a) (hah : a ≤ h) (hh : h < 1/4) :
    |energyFlux k h - energyFlux k a| ≤ 2*π*B*(sqrt h - sqrt a) := by
  let F := fun u : ℝ => energyFlux k (u^2)
  let S := Icc (sqrt a) (sqrt h)
  have regular {u : ℝ} (hu : u ∈ S) : u^2 ∈ Ioo (0:ℝ) (1/4) := by
    have u0 := lt_of_lt_of_le (Real.sqrt_pos.mpr ha) hu.1
    have up := hu.2
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt (ha.le.trans hah), Real.sqrt_nonneg h,
        mul_nonneg (sub_nonneg.mpr up) (add_nonneg (Real.sqrt_nonneg h) u0.le)]
  have d {u : ℝ} (hu : u ∈ S) :
      HasDerivAt F (deriv (energyFlux k) (u^2)*(2*u)) u := by
    have hd := (energyFlux_hasDerivAt k hk (regular hu)).differentiableAt.hasDerivAt
    have du : HasDerivAt (fun s : ℝ => s^2) (2*u) u := by simpa using hasDerivAt_pow 2 u
    exact hd.comp (h := fun s : ℝ => s^2) u du
  have db {u : ℝ} (hu : u ∈ S) : ‖deriv F u‖ ≤ 2*π*B := by
    have u0 : 0 < u := (Real.sqrt_pos.mpr ha).trans_le hu.1
    have hb := abs_deriv_energyFlux_le hk bound (regular hu)
    rw [Real.sqrt_sq u0.le] at hb
    rw [(d hu).deriv, Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < 2*u by positivity)]
    calc
      _ ≤ (π*B/u)*(2*u) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = _ := by field_simp
  have hs := Real.sqrt_le_sqrt hah
  have H := (convex_Icc (𝕜 := ℝ) (sqrt a) (sqrt h)).norm_image_sub_le_of_norm_deriv_le
    (fun _ hu => (d hu).differentiableAt) (fun _ hu => db hu) (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs)
  simpa only [F, Real.sq_sqrt ha.le, Real.sq_sqrt (ha.le.trans hah), Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hs)] using H

theorem energyFlux_error_of_boundary_limit {k : Point → ℝ} (hk : ContDiff ℝ 1 k) {B b : ℝ}
    (bound : ∀ p ∈ box, |(fderiv ℝ k p) (0,1)| ≤ B)
    (hb : Tendsto (energyFlux k) (𝓝[>] 0) (𝓝 b))
    {h : ℝ} (hh : h ∈ Ioo 0 (1/4)) :
    |energyFlux k h - b| ≤ 2*π*B*sqrt h := by
  have hr : radius h ∈ Ioo 0 1 := ⟨radius_pos hh.2, radius_lt_one hh.1⟩
  have B0 := (abs_nonneg _).trans (bound _ (fromDisk_mem (diskAngle_mem hr 0)))
  apply le_of_tendsto ((tendsto_const_nhds.sub hb).abs)
  filter_upwards [Ioo_mem_nhdsGT hh.1] with a ha
  refine (energyFlux_modulus hk bound ha.1 ha.2.le hh.2).trans ?_
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg a)) (by positivity)

end QuarticHilbert.Oval
