module

public import QuarticHilbert.WindowExhaustion
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Compact C¹ convergence of the enclosed power sum in Proposition
`prop:brackets`, after factoring out the positive active scale. -/
@[expose] public noncomputable section
namespace QuarticHilbert.RootWindows

open Set Filter
open scoped Topology ContDiff BigOperators

def enclosedIndices {n : ℕ} (j : Fin n) : Finset (Fin n × Bool) :=
  open Classical in Finset.univ.filter fun i => insideIndex j i.1 i.2

@[simp] theorem mem_enclosedIndices {n : ℕ} {j : Fin n} {i : Fin n × Bool} :
    i ∈ enclosedIndices j ↔ insideIndex j i.1 i.2 := by simp [enclosedIndices]

def enclosedMoment {n : ℕ} (j : Fin n) (d : ℕ) (q : ℝ × ℝ) : ℂ :=
  ∑ i ∈ enclosedIndices j, (physicalRoot j q i)^d

def scaledMoment {n : ℕ} (j : Fin n) (d : ℕ) (q : ℝ × ℝ) : ℂ :=
  ∑ i ∈ enclosedIndices j, ((q.1:ℂ)^(j.val-i.1.val) * windowRoot j i.1 i.2 q)^d

/-- Exact rescaling of the physical moment; no division or nonzero-parameter
assumption enters the identity. -/
theorem enclosedMoment_eq {n : ℕ} (j : Fin n) (d : ℕ) (q : ℝ × ℝ) :
    enclosedMoment j d q = (radius q.1 j)^d * scaledMoment j d q := by
  unfold enclosedMoment scaledMoment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hx : insideIndex j i.1 i.2 := mem_enclosedIndices.mp hi
  have hle : i.1 ≤ j := by
    rcases hx with hj|h
    · exact hj.le
    · apply Fin.le_iff_val_le_val.mpr
      omega
  rw [physicalRoot, radius_ratio _ hle, mul_assoc, mul_pow]

theorem scaledMoment_contDiffAt {n : ℕ} (j : Fin n) (d : ℕ) {s : ℝ} (hs : s ∈ Icc 6 9) :
    ContDiffAt ℝ 1 (scaledMoment j d) (0,s) := by
  unfold scaledMoment
  apply ContDiffAt.sum
  intro i _
  have hc := (windowRoot_germ j i.1 i.2 hs).2.1
  exact ((((Complex.ofRealCLM.contDiff.comp contDiff_fst).contDiffAt.pow _).mul hc).pow d)

theorem scaledMoment_zero {n : ℕ} (j : Fin n) {d : ℕ} (hd : d ≠ 0) {s : ℝ} (hs : s ∈ Icc 6 9) :
    scaledMoment j d (0,s) = upper s^d + lower s^d := by
  classical
  have hterm (i : Fin n × Bool) (hi : i ∈ enclosedIndices j) :
      (((0:ℝ):ℂ)^(j.val-i.1.val) * windowRoot j i.1 i.2 (0,s))^d =
        if i.1 = j then (limitLabel j j i.2 s)^d else 0 := by
    rcases i with ⟨k,b⟩
    have hx := mem_enclosedIndices.mp hi
    change insideIndex j k b at hx
    by_cases he : k = j
    · subst k
      simp [(windowRoot_germ j j b hs).1]
    · have hp := (hx.resolve_left he).1
      have hdiff : j.val-k.val ≠ 0 := by omega
      simp [he,hdiff,hd]
  calc
    _ = ∑ i ∈ enclosedIndices j, if i.1 = j then (limitLabel j j i.2 s)^d else 0 :=
      Finset.sum_congr rfl hterm
    _ = ∑ i : Fin n × Bool, if i.1 = j then (limitLabel j j i.2 s)^d else 0 := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hn : i.1 ≠ j := fun he => hi (mem_enclosedIndices.mpr (Or.inl he))
      simp [hn]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [limitLabel, firstLimit, secondLimit, realParameter_above le_rfl,
        add_comm]

/-- Compact C¹ convergence for a jointly C¹ family along the slice τ=0.
The ordinary derivative in the second coordinate is used on both sides. -/
theorem c1_compact_slices {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {K : Set ℝ} (hK : IsCompact K)
    (hf : ∀ s ∈ K, ContDiffAt ℝ 1 f (0,s)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ τ : ℝ in 𝓝 0, ∀ s ∈ K, ContDiffAt ℝ 1 f (τ,s) ∧
      dist (f (τ,s)) (f (0,s)) < η ∧
      dist (deriv (fun x => f (τ,x)) s) (deriv (fun x => f (0,x)) s) < η := by
  apply hK.eventually_forall_of_forall_eventually
  intro s hs
  let D : ℝ × ℝ → E := fun q => deriv (fun x => f (q.1,x)) q.2
  let D' : ℝ × ℝ → E := fun q => fderiv ℝ f q (0,1)
  have hc := hf s hs
  have hcont : ContinuousAt D' (0,s) :=
    (hc.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have heq : D =ᶠ[𝓝 (0,s)] D' := by
    filter_upwards [hc.eventually (by simp)] with q hq
    rcases q with ⟨a,b⟩
    exact ((hq.differentiableAt (by simp)).hasFDerivAt.comp b
      (hasFDerivAt_prodMk_right a b)).hasDerivAt.deriv
  have hcD : ContinuousAt D (0,s) := (continuousAt_congr heq).mpr hcont
  have hz : ContinuousAt (fun q : ℝ × ℝ => ((0:ℝ),q.2)) (0,s) :=
    continuousAt_const.prodMk continuousAt_snd
  have near (g : ℝ × ℝ → E) (hg : ContinuousAt g (0,s)) :
      ∀ᶠ q : ℝ × ℝ in 𝓝 (0,s), dist (g q) (g (0,q.2)) < η := by
    have hgz : ContinuousAt (fun q : ℝ × ℝ => g (0,q.2)) (0,s) := by
      simpa only [Function.comp_def] using! hg.comp (f := fun q : ℝ × ℝ => ((0:ℝ),q.2)) hz
    exact (hg.dist hgz).eventually_lt continuousAt_const (by simpa using hη)
  filter_upwards [hc.eventually (by simp), near f hc.continuousAt, near D hcD] with q hq hv hd
  exact ⟨hq,hv,hd⟩

theorem activePair_diffAt {s : ℝ} (hs : s ∈ Icc 6 9) (d : ℕ) :
    DifferentiableAt ℝ (fun x => upper x^d+lower x^d) s := by
  have h1 : s-1 ≠ 0 := by linarith [hs.1]
  have hδ : -discriminant s ≠ 0 := by
    unfold discriminant
    nlinarith [mul_self_le_mul_self (show (0:ℝ) ≤ 6 by norm_num) hs.1]
  have hc : DifferentiableAt ℝ center s := by unfold center; fun_prop (disch := positivity)
  have hden : 2*(s-1) ≠ 0 := mul_ne_zero (by norm_num) h1
  have hi : DifferentiableAt ℝ imaginaryGap s := by
    unfold imaginaryGap
    have hi' : DifferentiableAt ℝ (fun x => -discriminant x) s := by unfold discriminant; fun_prop
    exact (hi'.sqrt hδ).div (by fun_prop) hden
  have hu : DifferentiableAt ℝ upper s :=
    Complex.equivRealProdCLM.symm.differentiableAt.comp s (hc.prodMk hi)
  exact (hu.pow _).add ((Complex.conjCLE.differentiableAt.comp s hu).pow _)

/-- The same scale interval works for every fixed degree's windows and every
point of [6,9], including its endpoints, for both values and derivatives. -/
theorem scaledMoment_c1 {n d : ℕ} (hd : d ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ τ : ℝ in 𝓝 0, ∀ j : Fin n, ∀ s ∈ Icc (6:ℝ) 9,
      ContDiffAt ℝ 1 (scaledMoment j d) (τ,s) ∧
      dist (scaledMoment j d (τ,s)) (upper s^d+lower s^d) < η ∧
      dist (deriv (fun x => scaledMoment j d (τ,x)) s)
        (deriv (fun x => upper x^d+lower x^d) s) < η := by
  apply eventually_all.mpr
  intro j
  have hzero : Set.EqOn (fun s => scaledMoment j d (0,s)) (fun s => upper s^d+lower s^d)
      (Icc (6:ℝ) 9) := fun _ hs => scaledMoment_zero j hd hs
  filter_upwards [c1_compact_slices isCompact_Icc (fun _ hs => scaledMoment_contDiffAt j d hs) hη]
    with τ hτ s hs
  have hdiff := (scaledMoment_contDiffAt j d hs).differentiableAt (by simp)
  have hsmooth : DifferentiableAt ℝ (fun x => scaledMoment j d (0,x)) s :=
    hdiff.comp s ((differentiableAt_const (0:ℝ)).prodMk differentiableAt_id)
  have hu := uniqueDiffOn_Icc (show (6:ℝ) < 9 by norm_num) _ hs
  have he : deriv (fun x => scaledMoment j d (0,x)) s = deriv (fun x => upper x^d+lower x^d) s := by
    rw [← hsmooth.derivWithin hu, ← (activePair_diffAt hs d).derivWithin hu]
    exact derivWithin_congr hzero (hzero hs)
  simpa only [← hzero hs, ← he] using hτ s hs

/-- Real-part version for the oriented contour and signed bracket margins. -/
theorem scaledMoment_real_c1 {n d : ℕ} (hd : d ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ τ : ℝ in 𝓝 0, ∀ j : Fin n, ∀ s ∈ Icc (6:ℝ) 9,
      ContDiffAt ℝ 1 (fun q => (scaledMoment j d q).re) (τ,s) ∧
      |(scaledMoment j d (τ,s)).re - (upper s^d+lower s^d).re| < η ∧
      |deriv (fun x => (scaledMoment j d (τ,x)).re) s -
        deriv (fun x => (upper x^d+lower x^d).re) s| < η := by
  apply eventually_all.mpr
  intro j
  let f : ℝ × ℝ → ℝ := fun q => (scaledMoment j d q).re
  have hc (s : ℝ) (hs : s ∈ Icc 6 9) : ContDiffAt ℝ 1 f (0,s) :=
    Complex.reCLM.contDiff.contDiffAt.comp _ (scaledMoment_contDiffAt j d hs)
  have hzero : Set.EqOn (fun s => f (0,s)) (fun s => (upper s^d+lower s^d).re)
      (Icc (6:ℝ) 9) := fun _ hs => congrArg Complex.re (scaledMoment_zero j hd hs)
  filter_upwards [c1_compact_slices isCompact_Icc hc hη] with τ h s hs
  have hdiff := (hc s hs).differentiableAt (by simp)
  have hf : DifferentiableAt ℝ (fun x => f (0,x)) s :=
    hdiff.comp s ((differentiableAt_const (0:ℝ)).prodMk differentiableAt_id)
  have hg : DifferentiableAt ℝ (fun x => (upper x^d+lower x^d).re) s :=
    Complex.reCLM.differentiableAt.comp s (activePair_diffAt hs d)
  have hu := uniqueDiffOn_Icc (show (6:ℝ) < 9 by norm_num) _ hs
  have he : deriv (fun x => f (0,x)) s = deriv (fun x => (upper x^d+lower x^d).re) s := by
    rw [← hf.derivWithin hu, ← hg.derivWithin hu]
    exact derivWithin_congr hzero (hzero hs)
  simpa only [Real.dist_eq, ← hzero hs, ← he] using h s hs

end QuarticHilbert.RootWindows
