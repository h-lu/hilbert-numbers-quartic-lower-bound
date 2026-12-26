module

public import SectionChart
public import PlanarDynamics.NestTransport
public import Probe.AngularFieldReturn

@[expose] public section

/-! Finite families of true fixed-return branches of the quartic field form
one nest around the translated center. The proof keeps the full compact
flight inside the regular annulus and controls its angular velocity. -/

noncomputable section
open Set Filter Function PlanarDynamics QuarticCompanion
open scoped Topology ContDiff

namespace QuarticCompanion.IsSignedReturn

/-- A fixed coordinate of a genuine signed return closes its physical path. -/
theorem closes_at_fixed {F S U path T} (A : IsSignedReturn F S U path T)
    {s : ℝ} (hs : s ∈ U) (hf : S.coordinate (path s (T s)) = s) : path s (T s) = path s 0 := by
  obtain ⟨v,hv,he⟩ := (A.first s hs).returns
  rw [← he, S.left_inverse v hv] at hf
  rw [← he, hf, A.starts s hs]

end QuarticCompanion.IsSignedReturn

namespace QuarticHilbert.SectionChart.SignedFlights
open Oval

/-- A finite family of continuous fixed-return labels, starting from distinct
regular energies, has disjoint cycles in strict nested order on a shared
positive perturbation interval. Both the cycles and the center are in the
translated plane of the rational polynomial field. -/
theorem eventually_oneNest {m n D : ℕ} {τ σ δ : ℚ} {K : Set ℝ} (A : SignedFlights m n D τ σ δ K)
    (hm : m ≠ 0) (hδ : δ ≠ 0) (shift : ℚ) (hK : K ⊆ Ioo 0 (1/4))
    {I : Type*} [Finite I] (h : I → ℝ) (hi : Injective h) (hh : ∀ i, h i ∈ K) (b : I → ℝ → ℝ)
    (hb : ∀ i, b i 0 = h i - 1/8) (hc : ∀ i, ContinuousAt (b i) 0)
    (hfixed : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, (signedSection m hm shift).coordinate
      (A.phaseFlight shift ((ε,b i ε),A.time (ε,b i ε))) = b i ε) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), OneNest (phaseChart shift (center m)) (fun i =>
      (fun t => A.phaseFlight shift ((ε,b i ε),t)) '' Icc 0 (A.time (ε,b i ε))) := by
  let q : I → ℝ → ℝ × ℝ := fun i ε => (ε,b i ε)
  let T : I → ℝ → ℝ := fun i ε => A.time (q i ε)
  let φ : I → ℝ × ℝ → Point := fun i z => A.flight (q i z.1,z.2)
  let C : I → ℝ → Set Point := fun i ε => (fun t => φ i (ε,t)) '' Icc 0 (T i ε)
  have hq (i : I) : ContinuousAt (q i) 0 := continuousAt_id.prodMk (hc i)
  have q0 (i : I) : q i 0 ∈ A.domain := by simpa [q,hb i] using A.covers 0 A.zero_mem (h i) (hh i)
  have hT (i : I) : 0 < T i 0 := (A.first _ (q0 i)).positive
  have hTc (i : I) : ContinuousAt (T i) 0 :=
    ((A.time_regular.contDiffAt (A.domain_open.mem_nhds (q0 i))).continuousAt).comp (hq i)
  have cφ (i : I) (t : ℝ) (ht : t ∈ Icc 0 (T i 0)) : ContinuousAt (φ i) (0,t) := by
    have cq : ContinuousAt (fun z : ℝ × ℝ => q i z.1) (0,t) :=
      ContinuousAt.comp (g := q i) (f := @Prod.fst ℝ ℝ) (x := (0,t)) (hq i) continuousAt_fst
    exact ContinuousAt.comp (f := fun z : ℝ × ℝ => (q i z.1,z.2))
      (A.regular _ (q0 i) _ ht).continuousAt (cq.prodMk continuousAt_snd)
  have ref (i : I) (t : ℝ) (ht : t ∈ Icc 0 (T i 0)) : φ i (0,t) ∈ physicalOval m (h i) := by
    rw [← A.reference_image (h i) (hh i)]
    simpa [φ,q,T,hb i] using
      (mem_image_of_mem (fun t => A.flight (q i 0,t)) ht)
  have hdis := eventually_disjoint_flights_of_distinct_energies m (0:ℝ) T φ h hi hT hTc cφ
    (fun i t ht => (ref i t ht).2)
  obtain ⟨hS,hR,hs⟩ := Field.field_inputs m n τ σ δ hδ
  have oAnn : IsOpen (physicalAnnulus m) := by
    have ob : IsOpen box := by
      change IsOpen ({p : Point | p.1^2 < 1} ∩ ({p : Point | 0 < p.2} ∩ {p : Point | p.2 < 1}))
      exact (isOpen_lt (continuous_fst.pow 2) continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
    exact (ob.preimage (smooth_unshear m).continuous).inter (isOpen_lt (smooth_energy m).continuous continuous_const)
  have θc : Continuous (fun z : ℝ × Point => angularNumerator m D (speed m n τ σ δ)
      (perturbation m n τ σ) z.1 z.2) := by
    have cs : Continuous (speed m n τ σ δ) := hS.continuous
    have cr : Continuous (perturbation m n τ σ) := hR.continuous
    dsimp [angularNumerator, field, hamiltonian, unshear]
    fun_prop
  have near : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ i t, t ∈ Icc 0 (T i ε) → φ i (ε,t) ∈ physicalAnnulus m ∧
      0 < angularNumerator m D (speed m n τ σ δ) (perturbation m n τ σ) ε (φ i (ε,t)) := by
    apply eventually_all.mpr
    intro i
    apply eventually_forall_Icc_varying_time (hT i) (hTc i) rfl
    intro t ht
    have hv := ref i t ht
    have ha : φ i (0,t) ∈ physicalAnnulus m := ⟨hv.1,hv.2 ▸ (hK (hh i)).2⟩
    have hθ := angularNumerator_zero_pos (m := m) (D := D) (R := perturbation m n τ σ)
      (S := speed m n τ σ δ) ha.1 ha.2 (hs _)
    exact ((cφ i t ht).eventually (oAnn.mem_nhds ha)).and
      ((θc.continuousAt.comp (continuousAt_fst.prodMk (cφ i t ht))).eventually (Ioi_mem_nhds hθ))
  have domain : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ i, q i ε ∈ A.domain :=
    eventually_all.mpr (fun i => (hq i).eventually (A.domain_open.mem_nhds (q0 i)))
  filter_upwards [hfixed, ((hdis.and near).and domain).filter_mono nhdsWithin_le_nhds]
    with ε fixed hall
  obtain ⟨⟨disjoint,band⟩,mem⟩ := hall
  have graphs (i : I) : ∃ r : C(Circle,ℝ), (∀ u, 0 < r u) ∧
      (centeredChart m) '' C i ε = radialGraph r := by
    have first := A.first (q i ε) (mem i)
    have loop := (A.isSignedReturn hm hδ shift ε).closes_at_fixed (mem i) (fixed i)
    apply radialGraph_of_field_first_return hm first.positive
      (fun t ht => (A.regular _ (mem i) t ht).comp t (contDiffAt_const.prodMk contDiffAt_id))
      (fun t ht => A.solves _ (mem i) t (Ioo_subset_Icc_self ht))
      (fun t ht => (band i t ht).1) (fun t ht => (band i t (Ioo_subset_Icc_self ht)).2)
      ((phaseChart shift).injective loop) first.starts first.avoids
  choose r rp rg using graphs
  have hn : OneNest (center m) (fun i => C i ε) :=
    ⟨disjoint,centered_graphs_one_nest m _ r rp rg disjoint⟩
  simpa only [C,φ,q,T,phaseFlight,image_image,Function.comp_def] using hn.image (phaseChart shift)

end QuarticHilbert.SectionChart.SignedFlights
