module

public import Paper.Analysis.FiniteSimpleZeroStability
public import Paper.Analysis.SmoothODEDependence
public import Paper.Geometry.C1FirstReturnCycle
public import Paper.Geometry.ReturnMultiplierIdentity
public import Paper.Geometry.ReturnOrbitIsolation

@[expose] public section

/-! A compact-flight interface for the quartic family, at reference parameter
and initial time zero. The open solution domain extends past one full turn. -/

namespace QuarticCompanion

open Set
open scoped ContDiff

theorem compactReferenceFlight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ℝ → E → E)
    (hX : ContDiff ℝ ∞ (fun z : ℝ × E => X z.1 z.2))
    {T : ℝ} (hT : 0 < T) (γ : ℝ → E) (hc : ContinuousOn γ (Icc 0 T))
    (hγ : ∀ t ∈ Ioo 0 T, HasDerivAt γ (X 0 (γ t)) t) :
    ∃ (η : ℝ) (W : Set (ℝ × ℝ × E)) (Φ : (ℝ × ℝ × E) → ℝ → E),
      0 < η ∧ IsOpen W ∧ (0, 0, γ 0) ∈ W ∧
      ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ × E) × ℝ => Φ z.1 z.2) (W ×ˢ Ioo (-η) (T + η)) ∧
      (∀ d ∈ W, Φ d d.2.1 = d.2.2) ∧
      (∀ d ∈ W, ∀ t ∈ Ioo (-η) (T + η), HasDerivAt (Φ d) (X d.1 (Φ d t)) t) ∧
      (∀ t ∈ Icc 0 T, Φ (0, 0, γ 0) t = γ t) := by
  have hv : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × E => X z.1 z.2.2) univ :=
    (hX.comp (contDiff_fst.prodMk contDiff_snd.snd)).contDiffOn
  obtain ⟨η, W, Φ, hη, hW, hbase, _, hsm, hinit, _, hode, href, _⟩ :=
    Hilbert16.smoothODEDependence univ (fun p _ x => X p x) isOpen_univ hv
      0 T 0 0 γ hT.le ⟨le_rfl, hT.le⟩ hc hγ (fun _ _ => mem_univ _)
  exact ⟨η, W, Φ, hη, hW, hbase, by simpa only [zero_sub] using hsm, hinit,
    by simpa only [zero_sub] using hode, href⟩

end QuarticCompanion

#print axioms QuarticCompanion.compactReferenceFlight
#print axioms Hilbert16.smoothODEDependence
#print axioms Hilbert16.finiteSimpleZeroStability
#print axioms Hilbert16.c1FirstReturnCycle
#print axioms Hilbert16.returnMultiplierIdentity
#print axioms Hilbert16.returnOrbitIsolation
