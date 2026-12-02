module

public import QuarticHilbert.RootContinuation
public import Mathlib.Topology.Order.Compact

/-! Gluing local simple-root graphs across the compact parameter windows. -/
@[expose] public noncomputable section
namespace QuarticHilbert.RootWindows

open Set Filter
open scoped Topology ContDiff

section Selection

variable {P Y : Type*} [TopologicalSpace P] [PseudoMetricSpace Y]

def IsClosest (Z : P → Y → Prop) (r : P → Y) (q : P) (u : Y) : Prop :=
  Z q u ∧ ∀ v, Z q v → dist u (r q) ≤ dist v (r q)

/-- Select a zero closest to the reference label whenever it exists. In the
open simple-root neighborhood, local graph uniqueness determines this choice. -/
noncomputable def closestZero (Z : P → Y → Prop) (r : P → Y) (q : P) : Y :=
  open Classical in if h : ∃ u, IsClosest Z r q u then h.choose else r q

theorem closestZero_eventuallyEq {Z : P → Y → Prop} {r f : P → Y} {p : P}
    (hr : ContinuousAt r p) (hf : ContinuousAt f p) (he : f p = r p)
    (hz : ∀ᶠ q in 𝓝 p, Z q (f q))
    (hu : ∀ᶠ z : P × Y in 𝓝 (p,r p), Z z.1 z.2 → f z.1 = z.2) :
    closestZero Z r =ᶠ[𝓝 p] f := by
  obtain ⟨U, hp, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hu
  obtain ⟨d, hd, hdV⟩ := Metric.mem_nhds_iff.mp hV
  have hdist : Tendsto (fun q => dist (f q) (r q)) (𝓝 p) (𝓝 0) := by
    simpa only [he, dist_self] using hf.dist hr
  have h3 : 0 < d/3 := by linarith
  filter_upwards [hp, hr (Metric.ball_mem_nhds _ h3), hdist (gt_mem_nhds h3), hz] with q hq hrq hfq hzq
  have hunique (w : Y) (hw : Z q w) (hclose : dist w (r q) ≤ dist (f q) (r q)) :
      f q = w := by
    have hball : w ∈ Metric.ball (r p) d := by
      have htri := dist_triangle w (r q) (r p)
      change dist (r q) (r p) < d/3 at hrq
      change dist (f q) (r q) < d/3 at hfq
      change dist w (r p) < d
      linarith
    exact hUV (show (q,w) ∈ U ×ˢ V from ⟨hq, hdV hball⟩) hw
  have hnear : IsClosest Z r q (f q) := by
    refine ⟨hzq, fun w hw => le_of_not_gt fun hlt => ?_⟩
    exact hlt.ne (congrArg (fun u => dist u (r q)) (hunique w hw hlt.le).symm)
  have h : ∃ u, IsClosest Z r q u := ⟨f q, hnear⟩
  rw [closestZero, dite_eq_left h]
  exact (hunique h.choose h.choose_spec.1 (h.choose_spec.2 _ hzq)).symm

end Selection

def limitLabel {n : ℕ} (j k : Fin n) (b : Bool) (s : ℝ) : ℂ :=
  if b then firstLimit j k s else secondLimit j k s

def windowRoot {n : ℕ} (j k : Fin n) (b : Bool) (q : ℝ × ℝ) : ℂ :=
  closestZero (fun (p : ℝ × ℝ) u => normalizedPencil p.1 j k p.2 u = 0)
    (fun p => limitLabel j k b p.2) q

theorem limitLabel_continuousAt {n : ℕ} (j k : Fin n) (b : Bool) {s : ℝ}
    (hs : s ∈ Icc 6 9) : ContinuousAt (limitLabel j k b) s := by
  have hl := (indexed_simplePair j k hs).leading_ne
  have h1 : realParameter j k s-1 ≠ 0 := by
    intro h
    have he : realParameter j k s = 1 := sub_eq_zero.mp h
    simp [he] at hl
  have hden : 2*(realParameter j k s-1) ≠ 0 := mul_ne_zero (by norm_num) h1
  have hp : Continuous (realParameter j k) := by unfold realParameter; fun_prop
  have hc : ContinuousAt (fun x => center (realParameter j k x)) s := by
    unfold center
    fun_prop (disch := assumption)
  have hg : ContinuousAt (fun x => realGap (realParameter j k x)) s := by
    unfold realGap discriminant
    fun_prop (disch := assumption)
  have hi : ContinuousAt (fun x => imaginaryGap (realParameter j k x)) s := by
    unfold imaginaryGap discriminant
    fun_prop (disch := assumption)
  have hupper : ContinuousAt (fun x => upper (realParameter j k x)) s :=
    Complex.equivRealProdCLM.symm.continuous.continuousAt.comp (hc.prodMk hi)
  cases b
  · change ContinuousAt (fun x => secondLimit j k x) s
    by_cases h : k < j
    · simpa only [secondLimit, h, ite_true, Function.comp_def, Pi.sub_def, Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.continuous.continuousAt.comp (hc.sub hg)
    · simpa only [secondLimit, h, ite_false, lower, Function.comp_def] using! continuous_star.continuousAt.comp hupper
  · change ContinuousAt (fun x => firstLimit j k x) s
    by_cases h : k < j
    · simpa only [firstLimit, h, ite_true, Function.comp_def, Pi.add_def, Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.continuous.continuousAt.comp (hc.add hg)
    · simpa only [firstLimit, h, ite_false] using hupper

theorem windowRoot_germ {n : ℕ} (j k : Fin n) (b : Bool) {s : ℝ} (hs : s ∈ Icc 6 9) :
    windowRoot j k b (0,s) = limitLabel j k b s ∧ ContDiffAt ℝ 1 (windowRoot j k b) (0,s) ∧
      (∀ᶠ q : ℝ × ℝ in 𝓝 (0,s), normalizedPencil q.1 j k q.2 (windowRoot j k b q) = 0) ∧
      (∀ᶠ z : (ℝ × ℝ) × ℂ in 𝓝 ((0,s),limitLabel j k b s),
        normalizedPencil z.1.1 j k z.1.2 z.2 = 0 → windowRoot j k b z.1 = z.2) := by
  have ha : limitLabel j k b s = firstLimit j k s ∨ limitLabel j k b s = secondLimit j k s := by
    cases b <;> simp [limitLabel]
  obtain ⟨f,hf,hreg,hz,hu⟩ := exists_indexed_root_branch j k hs ha
  let castPair : ℝ × ℝ → ℂ × ℂ := fun q => (q.1,q.2)
  have hcast : ContDiff ℝ 1 castPair :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).prodMk (Complex.ofRealCLM.contDiff.comp contDiff_snd)
  have hc0 : castPair (0,s) = (0,(s:ℂ)) := by simp [castPair]
  have hreal : ContDiffAt ℝ 1 (f ∘ castPair) (0,s) := by
    apply ContDiffAt.comp _ _ hcast.contDiffAt
    rw [hc0]
    exact hreg.restrict_scalars ℝ
  have he : f (castPair (0,s)) = limitLabel j k b s := hc0 ▸ hf
  have hlim : ContinuousAt (fun q : ℝ × ℝ => limitLabel j k b q.2) (0,s) := by
    simpa only [Function.comp_def] using! (limitLabel_continuousAt j k b hs).comp (f := Prod.snd) (continuousAt_snd (p := ((0:ℝ),s)))
  have hbase : Tendsto castPair (𝓝 (0,s)) (𝓝 (0,(s:ℂ))) := hc0 ▸ hcast.continuous.continuousAt.tendsto
  have hspec : ∀ᶠ z : (ℝ × ℝ) × ℂ in 𝓝 ((0,s),limitLabel j k b s),
      normalizedPencil z.1.1 j k z.1.2 z.2 = 0 → f (castPair z.1) = z.2 := by
    have hc : Continuous (fun z : (ℝ × ℝ) × ℂ => (castPair z.1,z.2)) :=
      (hcast.continuous.comp continuous_fst).prodMk continuous_snd
    have ht : Tendsto (fun z : (ℝ × ℝ) × ℂ => (castPair z.1,z.2))
        (𝓝 ((0,s),limitLabel j k b s)) (𝓝 ((0,(s:ℂ)),limitLabel j k b s)) := by
      simpa only [hc0] using (hc.continuousAt (x := ((0,s),limitLabel j k b s))).tendsto
    filter_upwards [ht hu] with z h
    exact h.mp
  have hall : windowRoot j k b =ᶠ[𝓝 (0,s)] f ∘ castPair :=
    closestZero_eventuallyEq hlim hreal.continuousAt he (hbase hz) hspec
  refine ⟨hall.self_of_nhds.trans he, hreal.congr_of_eventuallyEq hall, ?_, ?_⟩
  · filter_upwards [hall, hbase hz] with q h hh
    rw [h]
    exact hh
  · filter_upwards [hspec, (continuousAt_fst (p := ((0,s),limitLabel j k b s))).tendsto hall] with z hu h hz
    exact h.trans (hu hz)

end QuarticHilbert.RootWindows
