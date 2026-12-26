module

public import FamilyConclusion
public import Probe.FiniteOvalMoment

@[expose] public section

/-! Proposition `prop:finite` with its fixed rational parameters. The same
specified polynomial family has the asserted cycles on a common positive
interval; the branch labels have Hausdorff limits on one period annulus. -/

noncomputable section
namespace QuarticHilbert
namespace FiniteAppendix
open QuarticProbe.FiniteBox QuarticProbe.FiniteTrace QuarticProbe.FiniteTrace.Dyadic

/-- The three specified diagonal brackets contain unique simple zeros, and
the exact translated degree-78 family has three distinct hyperbolic cycles
surrounding the origin and tending to distinct regular ovals. -/
theorem degree78 :
    (UniqueSimpleZero diagonalMoment 6 (49/8) ∧ UniqueSimpleZero diagonalMoment (27/4) (55/8) ∧
      UniqueSimpleZero diagonalMoment (67/8) (17/2)) ∧
    FamilyConclusion 78 6 1 (1/4) sigma delta 3 := by
  refine ⟨diagonalMoment_three_simple_zeros, ?_⟩
  obtain ⟨h,hi,hr⟩ := three_regular_energies
  exact familyConclusion_of_zeros (D := 78) (by decide) (1/4) sigma delta (by decide +kernel) h
    hi.injective (fun i => ⟨(hr i).1,(hr i).2.1⟩) (fun i => (hr i).2.2.1) (fun i => (hr i).2.2.2)

open Set Filter
open scoped Topology

/-- The input in the paper is t, and the energy in its physical first
variation is σt. This form of the proposition exposes the two arguments. -/
theorem degree78_physical :
    let M := fun t => physicalMoment ((sigma:ℝ)*t)
    (UniqueSimpleZero M 6 (49/8) ∧ UniqueSimpleZero M (27/4) (55/8) ∧
      UniqueSimpleZero M (67/8) (17/2)) ∧ FamilyConclusion 78 6 1 (1/4) sigma delta 3 := by
  let M := fun t => physicalMoment ((sigma:ℝ)*t)
  have hs : (sigma:ℝ) ≠ 0 := (Rat.cast_pos.mpr (by decide +kernel) : (0:ℝ) < (sigma:ℝ)).ne'
  have eq : EqOn M diagonalMoment (Icc (6:ℝ) 9) := by
    intro t ht
    change physicalMoment ((sigma:ℝ)*t) = _
    rw [physicalMoment_eq_diagonal _ (positiveEnergy t ht), mul_div_cancel_left₀ t hs]
  have transfer {a b : ℝ} (sub : Icc a b ⊆ Icc (6:ℝ) 9)
      (h : UniqueSimpleZero diagonalMoment a b) : UniqueSimpleZero M a b := by
    obtain ⟨t,ht,hz,hd,hu⟩ := h
    have near : M =ᶠ[𝓝 t] diagonalMoment := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu using eq (sub hu)
    exact ⟨t,ht,near.eq_of_nhds.trans hz,near.deriv_eq ▸ hd,
      fun y hy hyz => hu y hy ((eq (sub hy)).symm.trans hyz)⟩
  obtain ⟨⟨a,b,c⟩,cycles⟩ := degree78
  exact ⟨⟨transfer (fun _ h => ⟨h.1, by linarith [h.2]⟩) a,
    transfer (fun _ h => ⟨by linarith [h.1],by linarith [h.2]⟩) b,
    transfer (fun _ h => ⟨by linarith [h.1],by linarith [h.2]⟩) c⟩,cycles⟩

end FiniteAppendix
end QuarticHilbert
