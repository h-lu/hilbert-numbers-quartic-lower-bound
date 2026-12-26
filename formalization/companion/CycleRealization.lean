module

public import QuarticHilbert.Definitions
public import NestedFlights

@[expose] public section

/-! From finitely many distinct simple physical first-variation zeros to
hyperbolic cycles of the same rational polynomial family, on one interval. -/

noncomputable section
namespace QuarticHilbert.SectionChart

open Oval Function Filter Set PlanarDynamics QuarticCompanion
open scoped Topology ContDiff
open Hilbert16Target (Plane HyperbolicLimitCycle PeriodicOrbit PeriodicSolution)

-- See QuarticHilbert.Definitions for referenceOval.

/-- Every reference fiber in the open annulus is an orbit of the actual
unperturbed polynomial field. -/
theorem referenceOval_periodic {m : ℕ} (hm : m ≠ 0) (n D : ℕ) (τ σ δ shift : ℚ) (hδ : δ ≠ 0)
    {h : ℝ} (hh : h ∈ Ioo 0 (1/4)) :
    PeriodicOrbit (realizedField m n D τ σ δ shift 0) (referenceOval m shift h) := by
  obtain ⟨hs,_,hp⟩ := Field.field_inputs m n τ σ δ hδ
  obtain ⟨T,hT,γ,_,image,d,per,_,_,u,hne⟩ := exists_regular_oval_flight hm hh.1 hh.2
    (speed m n τ σ δ) hs.continuous (fun p _ => hp p)
  refine ⟨phaseChart shift ∘ γ,T,⟨hT,fun t => congrArg (phaseChart shift) (per.1.2 t), ?_,
    ⟨u,0,fun e => hne ((phaseChart shift).injective e)⟩⟩,?_⟩
  · intro t
    rw [Function.comp_apply, fieldValue_phaseChart, field_zero]
    exact hasDerivAt_phaseChart shift (d t)
  · rw [range_comp, image]
    rfl

theorem phaseChart_half_center {m : ℕ} (hm : m ≠ 0) : phaseChart (1/2) (Oval.center m) = 0 := by
  ext i
  fin_cases i <;> simp [phaseChart, phaseForward, Field.coordinates, Oval.center, shear, hm]

/-- Each regular energy has a compact neighborhood inside the annulus and a
finite union supplies all of them at once. -/
private theorem compact_energy_neighborhoods {I : Type*} [Finite I] (h : I → ℝ)
    (hr : ∀ i, h i ∈ Ioo 0 (1/4)) :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo 0 (1/4) ∧ ∀ i, K ∈ 𝓝 (h i) := by
  let a := fun i => h i / 2
  let b := fun i => (h i + 1/4)/2
  refine ⟨⋃ i, Icc (a i) (b i), isCompact_iUnion (fun _ => isCompact_Icc), ?_, ?_⟩
  · rintro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have := hr i
    change h i/2 ≤ x ∧ x ≤ (h i + 1/4)/2 at hi
    exact ⟨by linarith [hi.1,this.1], by linarith [hi.2,this.2]⟩
  · intro i
    apply Filter.mem_of_superset (Icc_mem_nhds (x := h i) (a := a i) (b := b i) ?_ ?_) (subset_iUnion (fun j => Icc (a j) (b j)) i)
    · dsimp [a]; linarith [(hr i).1]
    · dsimp [b]; linarith [(hr i).2]

/-- Cycles are labeled on one epsilon interval. They converge as compact
images to distinct regular fibers of the explicitly charted common annulus. -/
theorem cycles_of_simple_physical_zeros {m n D : ℕ} (hm : m ≠ 0) (τ σ δ shift : ℚ)
    (hδ : δ ≠ 0) {I : Type*} [Finite I] (h : I → ℝ) (hi : Injective h)
    (hr : ∀ i, h i ∈ Ioo 0 (1/4))
    (hz : ∀ i, angularIntegral m (h i) (fun p => perturbation m n τ σ p / speed m n τ σ δ p) = 0)
    (hd : ∀ i, deriv (fun u => angularIntegral m u (fun p => perturbation m n τ σ p /
      speed m n τ σ δ p)) (h i) ≠ 0) :
    ∃ (ε₀ : ℝ) (O : ℝ → I → Set Hilbert16Target.Plane), 0 < ε₀ ∧
      (∀ i, Tendsto (fun ε => Metric.hausdorffDist (O ε i) (referenceOval m shift (h i)))
          (𝓝[>] 0) (𝓝 0)) ∧
      ∀ ε ∈ Ioo 0 ε₀, Injective (O ε) ∧ OneNest (phaseChart shift (Oval.center m)) (O ε) ∧
        ∀ i, HyperbolicLimitCycle (realizedField m n D τ σ δ shift ε) (O ε i) := by
  classical
  obtain ⟨K,hc,hK,hn⟩ := compact_energy_neighborhoods h hr
  have hmK i : h i ∈ K := mem_of_mem_nhds (hn i)
  obtain ⟨A⟩ := compact_signed_returns hm n D τ σ δ hδ K hc hK
  let g := normalized m n D τ σ δ A.flight A.time
  let s := fun i => h i - 1/8
  let S := signedSection m hm shift
  let F := realizedField m n D τ σ δ shift
  let φ := A.phaseFlight shift
  have si : Injective s := fun i j he => hi (sub_left_injective he)
  have base i : (0,s i) ∈ A.domain := A.covers 0 A.zero_mem (h i) (hmK i)
  have dom i := A.domain_open.mem_nhds (base i)
  have gReg i : ContDiffAt ℝ 1 g (0,s i) := A.normalized_regular.contDiffAt (dom i)
  have gZero i : g (0,s i) = 0 := (A.reference_normalized _ (hmK i)).trans (hz i)
  have gSimple i : deriv (fun y => g (0,y)) (s i) ≠ 0 := by
    rw [show deriv (fun y => g (0,y)) (s i) = _ from A.reference_derivative (hn i)]
    exact hd i
  have tube i t (ht : t ∈ Icc 0 (A.time (0,s i))) : ContinuousAt φ ((0,s i),t) :=
    (smooth_phaseForward shift).continuous.continuousAt.comp (A.regular _ (base i) _ ht).continuousAt
  have data (ε : ℝ) : IsSignedReturn (F ε) S (A.slice ε) (fun y t => φ ((ε,y),t))
      (fun y => A.time (ε,y)) ∧ ContDiffOn ℝ 1 (fun y => g (ε,y)) (A.slice ε) ∧
      EqOn (fun y => S.coordinate (φ ((ε,y), A.time (ε,y)))) (fun y => y + ε*g (ε,y)) (A.slice ε) :=
    ⟨A.isSignedReturn hm hδ shift ε, A.normalized_regular.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hq => hq),
      fun y hy => A.coordinate_displacement hm shift (ε,y) hy⟩
  obtain ⟨b,e,he,hb,hC⟩ := labeled_hyperbolicCycles_tendsto_reference F S A.slice φ A.time g s si
    gReg gZero gSimple dom (fun i => A.time_regular.continuousOn.continuousAt (dom i))
    (fun i => (A.first _ (base i)).positive) tube (.of_forall data)
  let O := fun (ε : ℝ) (i : I) => (fun t => φ ((ε,b i ε),t)) '' Icc 0 (A.time (ε,b i ε))
  have early : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo 0 e := Ioo_mem_nhdsGT he
  have nest := A.eventually_oneNest hm hδ shift hK h hi hmK b (fun i => (hb i).1)
    (fun i => (hb i).2.1.continuousAt) (early.mono (fun ε eh i => ((hC ε eh).2.2 i).1))
  obtain ⟨ε₀,hε₀,good⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp (early.and nest)
  refine ⟨ε₀,O,hε₀,?_,?_⟩
  · intro i
    have eq : ((fun t => φ ((0,s i),t)) '' Icc 0 (A.time (0,s i))) = referenceOval m shift (h i) := by
      change (phaseChart shift ∘ fun t => A.flight ((0,s i),t)) '' _ = phaseChart shift '' _
      rw [Set.image_comp, A.reference_image _ (hmK i)]
    simpa only [← eq] using (hb i).2.2
  · intro ε eh
    obtain ⟨small,nested⟩ := good eh
    exact ⟨(hC ε small).2.1,nested,fun i => ((hC ε small).2.2 i).2.2⟩

end QuarticHilbert.SectionChart
