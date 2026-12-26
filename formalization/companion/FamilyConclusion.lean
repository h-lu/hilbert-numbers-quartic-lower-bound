module

public import QuarticHilbert.Definitions
public import PeriodAnnulus

@[expose] public section

/-! Exact degree, one shared perturbation interval, and limits on a common regular period annulus. -/

noncomputable section
namespace QuarticHilbert
open SectionChart PlanarDynamics Oval Set Filter Function
open scoped Topology
open Hilbert16Target (HyperbolicLimitCycle)

-- See QuarticHilbert.Definitions for FamilyConclusion.

/-- All the dynamical, geometric and exact-degree conclusions follow from
simple zeros of this family's physical first variation. -/
theorem familyConclusion_of_zeros {D N : ℕ} (hD : 78 ≤ D) (τ σ δ : ℚ) (hδ : δ ≠ 0)
    (h : Fin N → ℝ) (hi : Injective h) (hr : ∀ i, h i ∈ RegularEnergy)
    (hz : ∀ i, angularIntegral (Field.liftDegree D) (h i) (fun p =>
      perturbation (Field.liftDegree D) (Field.windowCount D) τ σ p /
      speed (Field.liftDegree D) (Field.windowCount D) τ σ δ p) = 0)
    (hd : ∀ i, deriv (fun u => angularIntegral (Field.liftDegree D) u (fun p =>
      perturbation (Field.liftDegree D) (Field.windowCount D) τ σ p /
      speed (Field.liftDegree D) (Field.windowCount D) τ σ δ p)) (h i) ≠ 0) :
    FamilyConclusion D (Field.liftDegree D) (Field.windowCount D) τ σ δ N := by
  let m := Field.liftDegree D
  let n := Field.windowCount D
  have h6 := (Field.counts_of_degree hD).1
  have hm : m ≠ 0 := by dsimp [m]; omega
  obtain ⟨e,O,he,lim,cy⟩ := cycles_of_simple_physical_zeros (D := D) hm τ σ δ (1/2) hδ h hi hr hz hd
  refine ⟨realized_period_annulus hm n D τ σ δ (1/2) hδ, e,h,O,he,hi,hr,
    fun i j hij => referenceOval_disjoint _ (hi.ne hij),lim,?_⟩
  intro ε hε
  have hcycles := cy ε hε
  rw [phaseChart_half_center hm] at hcycles
  have deg := (Field.exact_degree_family hD τ σ δ (1/2) ε hε.1.ne').1
  exact ⟨by simpa only [realizedField, ite_true, one_ne_zero, ite_false] using deg, hcycles⟩

end QuarticHilbert
