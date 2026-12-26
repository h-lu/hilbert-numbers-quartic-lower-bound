module
public import QuarticHilbert.CenteredChart
public import QuarticHilbert.AngularField
public import Probe.AngularLift
public import PlanarDynamics.FirstReturn

/-! From the actual quartic lower-section return to a closed radial graph. -/

@[expose] public noncomputable section

open Set Metric Bornology Filter
open scoped ContDiff Topology
namespace QuarticHilbert.Oval

/-- The angular determinant of a solution in centered coordinates is exactly
the polynomial numerator used for the uniform compact-annulus estimate. -/
theorem centered_angularDet_along_field {m D : ℕ} {S R : Point → ℝ} {ε t : ℝ} {γ : ℝ → Point}
    (hγ : HasDerivAt γ (field m D S R ε (γ t)) t) :
    PlanarDynamics.angularDet (centeredCoordinate m (γ t)) (deriv (centeredCoordinate m ∘ γ) t)
      = angularNumerator m D S R ε (γ t) := by
  let X := field m D S R ε (γ t)
  have hx : HasDerivAt (fun s => (γ s).1) X.1 t :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t hγ
  have hy : HasDerivAt (fun s => (γ s).2) X.2 t :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t hγ
  have hw := ((hy.sub (hx.pow m)).sub_const (1/2))
  have hod := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t (hx.prodMk hw)
  change HasDerivAt (centeredCoordinate m ∘ γ)
    (Complex.equivRealProdCLM.symm (X.1, X.2 - (m : ℝ) * (γ t).1 ^ (m - 1) * X.1)) t at hod
  rw [hod.deriv]
  rfl

/-- A true first return of this paper's field to the lower section at a fixed
point gives a radial graph in centered sheared coordinates. -/
theorem radialGraph_of_field_first_return {m D : ℕ} (hm : m ≠ 0) {S R : Point → ℝ} {ε a b : ℝ}
    (hab : a < b) {γ : ℝ → Point} (hC : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 γ t)
    (hODE : ∀ t ∈ Ioo a b, HasDerivAt γ (field m D S R ε (γ t)) t)
    (hband : ∀ t ∈ Icc a b, γ t ∈ physicalAnnulus m)
    (hpos : ∀ t ∈ Ioo a b, 0 < angularNumerator m D S R ε (γ t))
    (hloop : γ b = γ a) (hstart : γ a ∈ lowerSection) (hfirst : ∀ t ∈ Ioo a b, γ t ∉ lowerSection) :
    ∃ r : C(Circle, ℝ), (∀ u, 0 < r u) ∧
      (centeredChart m) '' (γ '' Icc a b) = PlanarDynamics.radialGraph r := by
  let ζ := centeredCoordinate m ∘ γ
  have ha := hband a (left_mem_Icc.mpr hab.le)
  have hdown := (lowerSection_iff_direction hm ha.1 ha.2).mp hstart
  have hex := PlanarDynamics.radialGraph_of_positive_first_ray_return (γ := ζ) hab
    (fun t ht => ((smooth_centeredCoordinate m).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt.comp t (hC t ht))
    (fun t ht => centeredCoordinate_ne_zero (hband t ht).2)
    (fun t ht => (centered_angularDet_along_field (hODE t ht)).symm ▸ hpos t ht)
    (congrArg (centeredCoordinate m) hloop) (by
      intro t ht eq
      have hb := hband t (Ioo_subset_Icc_self ht)
      exact hfirst t ht ((lowerSection_iff_direction hm hb.1 hb.2).mpr (eq.trans hdown)))
  simpa only [image_image, centeredChart_apply, ζ, Function.comp_def] using hex

/-- Nearby varying-time flights remain in any open annular band containing the
compact reference turn. Boundaries and all intermediate times are included. -/
theorem eventually_flight_in_open_band {Q : Type*} [TopologicalSpace Q]
    {q₀ : Q} {T : Q → ℝ} {φ : Q × ℝ → Point} {B : Set Point}
    (hT : 0 < T q₀) (hc : ContinuousAt T q₀) (hB : IsOpen B)
    (hφ : ∀ t ∈ Icc 0 (T q₀), ContinuousAt φ (q₀, t))
    (href : ∀ t ∈ Icc 0 (T q₀), φ (q₀, t) ∈ B) :
    ∀ᶠ q in 𝓝 q₀, ∀ t ∈ Icc 0 (T q), φ (q, t) ∈ B := by
  apply PlanarDynamics.eventually_forall_Icc_varying_time hT hc rfl
  exact fun t ht => (hφ t ht).eventually (hB.mem_nhds (href t ht))

/-- Distinct constant energies on finitely many reference turns provide one
neighborhood in which the entire nearby physical flights are pairwise disjoint. -/
theorem eventually_disjoint_flights_of_distinct_energies {I Q : Type*} [Finite I] [TopologicalSpace Q]
    (m : ℕ) (q₀ : Q) (T : I → Q → ℝ) (φ : I → Q × ℝ → Point) (h : I → ℝ)
    (hinj : Function.Injective h) (hT : ∀ i, 0 < T i q₀)
    (hTc : ∀ i, ContinuousAt (T i) q₀)
    (hc : ∀ i t, t ∈ Icc 0 (T i q₀) → ContinuousAt (φ i) (q₀, t))
    (he : ∀ i t, t ∈ Icc 0 (T i q₀) → energy m (φ i (q₀, t)) = h i) :
    ∀ᶠ q in 𝓝 q₀, ∀ i j, i ≠ j →
      Disjoint ((fun t => φ i (q,t)) '' Icc 0 (T i q)) ((fun t => φ j (q,t)) '' Icc 0 (T j q)) := by
  have sep (i j : I) (hij : h i < h j) :
      ∀ᶠ q in 𝓝 q₀, Disjoint ((fun t => φ i (q,t)) '' Icc 0 (T i q))
        ((fun t => φ j (q,t)) '' Icc 0 (T j q)) := by
    let c := (h i + h j) / 2
    have hlo : h i < c := by dsimp [c]; linarith
    have hhi : c < h j := by dsimp [c]; linarith
    have low := eventually_flight_in_open_band (φ := φ i) (hT i) (hTc i)
      (isOpen_Iio.preimage (smooth_energy m).continuous : IsOpen (energy m ⁻¹' Iio c))
      (hc i) (fun t ht => by change energy m (φ i (q₀, t)) < c; rwa [he i t ht])
    have high := eventually_flight_in_open_band (φ := φ j) (hT j) (hTc j)
      (isOpen_Ioi.preimage (smooth_energy m).continuous : IsOpen (energy m ⁻¹' Ioi c))
      (hc j) (fun t ht => by change c < energy m (φ j (q₀, t)); rwa [he j t ht])
    filter_upwards [low, high] with q hL hH
    apply Set.disjoint_left.mpr
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, eq⟩
    have hl := hL s hs
    have hh := hH t ht
    change energy m (φ i (q,s)) < c at hl
    change c < energy m (φ j (q,t)) at hh
    change φ j (q,t) = φ i (q,s) at eq
    rw [eq] at hh
    exact hl.asymm hh
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases hne : i = j
  · exact .of_forall (fun _ h => (h hne).elim)
  · rcases lt_or_gt_of_ne (hinj.ne hne) with hp | hp
    · exact (sep i j hp).mono (fun _ hd _ => hd)
    · exact (sep j i hp).mono (fun _ hd _ => hd.symm)

/-- For a family of disjoint charted radial graphs all bounded complementary
components contain the same physical center and every pair is strictly nested. -/
theorem centered_graphs_one_nest {I : Type*} (m : ℕ) (K : I → Set Point)
    (R : I → C(Circle, ℝ)) (hpos : ∀ i u, 0 < R i u)
    (hgraph : ∀ i, (centeredChart m) '' K i = PlanarDynamics.radialGraph (R i))
    (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) :
    (∀ i, center m ∈ connectedComponentIn (K i)ᶜ (center m) ∧
      IsBounded (connectedComponentIn (K i)ᶜ (center m)) ∧
      (∀ p ∉ K i, IsBounded (connectedComponentIn (K i)ᶜ p) ↔
        p ∈ connectedComponentIn (K i)ᶜ (center m))) ∧
    (∀ i j, i ≠ j →
      connectedComponentIn (K i)ᶜ (center m) ⊂ connectedComponentIn (K j)ᶜ (center m) ∨
      connectedComponentIn (K j)ᶜ (center m) ⊂ connectedComponentIn (K i)ᶜ (center m)) := by
  let e := centeredChart m
  have hc : e (center m) = 0 := centeredCoordinate_center m
  have hsets (i : I) : K i = e ⁻¹' PlanarDynamics.radialGraph (R i) := by
    rw [← hgraph, e.preimage_image]
  have hm (i : I) : e (center m) ∈ PlanarDynamics.radialInterior (R i) := by
    rw [hc]; exact PlanarDynamics.zero_mem_radialInterior (hpos i)
  have hinside (i : I) : e ⁻¹' PlanarDynamics.radialInterior (R i) =
      connectedComponentIn (K i)ᶜ (center m) := by
    rw [hsets]
    exact PlanarDynamics.charted_radialInterior_eq_component e (hpos i) (hm i)
  constructor
  · intro i
    have hoff : center m ∉ K i := by
      rw [hsets]
      change e (center m) ∉ PlanarDynamics.radialGraph _
      rw [hc, PlanarDynamics.mem_radialGraph_iff (hpos i), norm_zero]
      exact (hpos _ _).ne
    have hb (p : Point) (hx : p ∉ K i) : IsBounded (connectedComponentIn (K i)ᶜ p) ↔
        e p ∈ PlanarDynamics.radialInterior (R i) := by
      rw [hsets i] at hx ⊢
      exact PlanarDynamics.charted_radial_bounded_component_iff e (hpos i) hx
    refine ⟨mem_connectedComponentIn hoff, (hb _ hoff).2 (hm i), ?_⟩
    intro p hx
    rw [← hinside i]
    exact hb p hx
  · intro i j hne
    rw [← hinside, ← hinside]
    apply PlanarDynamics.charted_strict_nest_of_disjoint_radialGraphs e (hpos i) (hpos j)
    rw [← hgraph i, ← hgraph j]
    exact Set.disjoint_image_of_injective e.injective (hd i j hne)

end QuarticHilbert.Oval
