module

public import FamilyConclusion
public import HilbertNumber
public import Probe.AllEnergies
public import QuarticHilbert.CountAsymptotics

@[expose] public section

/-! Theorem th:main and the resulting lower bound on the Hilbert number. -/

noncomputable section
namespace QuarticHilbert
open Set Function Filter
open scoped Topology

/-- The scale separation, regularization, and energy scale may be chosen
successively in positive open intervals in the rational coefficient family.
Each resulting family still works for all small positive real perturbations. -/
theorem quartic_hilbert_small_rational (D : ℕ) (hD : 78 ≤ D) :
    QuarticProbe.ForSmallRational (fun τ => τ < 1 ∧ QuarticProbe.ForSmallRational (fun δ =>
      QuarticProbe.ForSmallRational (fun σ => FamilyConclusion D (Field.liftDegree D)
        (Field.windowCount D) τ σ δ (Field.guaranteedCount D)))) := by
  let m := Field.liftDegree D
  let n := Field.windowCount D
  have hn : 0 < n := (Field.counts_of_degree hD).2.1
  let e : Fin (Field.guaranteedCount D) ≃ Fin n × Fin (2*n) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_prod]
    change 2*n^2 = n*(2*n)
    ring)
  apply (QuarticProbe.LiftedMoment.all_small_regular_energies m hn).mono
  intro τ _ hτ
  refine ⟨hτ.1, hτ.2.mono fun δ hδ small => small.mono fun σ _ zeros => ?_⟩
  obtain ⟨h,hi,hr⟩ := zeros
  exact familyConclusion_of_zeros hD τ σ δ hδ.ne' (h ∘ e)
    (hi.comp e.injective) (fun i => (hr (e i)).1) (fun i => (hr (e i)).2.1)
    (fun i => (hr (e i)).2.2)

/-- Theorem th:main. One rational polynomial family at each D ≥ 78 has
exact degree D and at least 2⌊⌊(D−6)/12⌋²/28⌋² hyperbolic cycles for every
sufficiently small real ε > 0. FamilyConclusion specifies the labels, the
bounded interiors containing the origin, and the limits on one annulus. -/
theorem quartic_hilbert_main (D : ℕ) (hD : 78 ≤ D) :
    ∃ τ δ σ : ℚ, 0 < τ ∧ τ < 1 ∧ 0 < δ ∧ 0 < σ ∧
      FamilyConclusion D (Field.liftDegree D) (Field.windowCount D) τ σ δ (Field.guaranteedCount D) := by
  obtain ⟨τ,ht,ht1,hδs⟩ := (quartic_hilbert_small_rational D hD).exists_pos
  obtain ⟨δ,hδ,hσs⟩ := hδs.exists_pos
  obtain ⟨σ,hσ,h⟩ := hσs.exists_pos
  exact ⟨τ,δ,σ,ht,ht1,hδ,hσ,h⟩

theorem quartic_hilbert_dyadic (D : ℕ) (hD : 78 ≤ D) :
    ∃ a b c : ℕ, FamilyConclusion D (Field.liftDegree D) (Field.windowCount D)
      ((1/2:ℚ)^a) ((1/2:ℚ)^c) ((1/2:ℚ)^b) (Field.guaranteedCount D) := by
  obtain ⟨a,_,small⟩ := (quartic_hilbert_small_rational D hD).exists_dyadic
  obtain ⟨b,small'⟩ := small.exists_dyadic
  obtain ⟨c,h⟩ := small'.exists_dyadic
  exact ⟨a,b,c,h⟩

/-- Integer-degree spelling of the floor conventions in equation eq:count. -/
theorem quartic_hilbert_main_int (D : ℤ) (hD : 78 ≤ D) :
    let m := (D-6)/12
    let n := (m*m)/28
    ∃ τ δ σ : ℚ, 0 < τ ∧ τ < 1 ∧ 0 < δ ∧ 0 < σ ∧
      FamilyConclusion D.toNat m.toNat n.toNat τ σ δ (2*n.toNat^2) := by
  have hm : (Field.liftDegree D.toNat : ℤ) = (D-6)/12 := by unfold Field.liftDegree; omega
  have hn : (Field.windowCount D.toNat : ℤ) =
      (((D-6)/12)*((D-6)/12))/28 := by
    rw [← hm]
    unfold Field.windowCount
    norm_cast
  dsimp only
  rw [← hn, ← hm, Int.toNat_natCast, Int.toNat_natCast]
  exact quartic_hilbert_main D.toNat (by omega)

theorem hilbertNumber_quartic_lower_bound (D : ℕ) (hD : 78 ≤ D) :
    (Field.guaranteedCount D : ℕ∞) ≤ hilbertNumber D := by
  obtain ⟨_,_,_,_,_,_,_,hp⟩ := quartic_hilbert_main D hD
  exact hp.le_hilbertNumber

end QuarticHilbert
