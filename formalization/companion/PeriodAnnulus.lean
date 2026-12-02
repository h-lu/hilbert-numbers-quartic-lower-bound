import CycleRealization

/-! The common unperturbed period annulus after translating the center. -/

noncomputable section
namespace QuarticHilbert.SectionChart

open Oval Set Function
open Hilbert16Target (PeriodicOrbit)
open scoped ContDiff

abbrev RegularEnergy := Ioo (0:ℝ) (1/4)

def translatedAnnulus (m : ℕ) (shift : ℚ) : Set Hilbert16Target.Plane :=
  phaseChart shift '' physicalAnnulus m

def translatedEnergy (m : ℕ) (shift : ℚ) (p : Hilbert16Target.Plane) := energy m ((phaseChart shift).symm p)

/-- One open annulus homeomorphic to the circle times the entire energy
interval. A single smooth energy labels its fibers, which are all regular
periodic orbits of the zero-parameter vector field. -/
def IsRegularPeriodAnnulus (F : Hilbert16Target.PolynomialVectorField)
    (A : Set Hilbert16Target.Plane) (E : Hilbert16Target.Plane → ℝ) (Γ : ℝ → Set Hilbert16Target.Plane) : Prop :=
  IsOpen A ∧ ContDiff ℝ ∞ E ∧
    (∃ c : (Circle × RegularEnergy) ≃ₜ A, ∀ u, E (c u) = u.2) ∧
    ∀ h ∈ RegularEnergy, Γ h = A ∩ E ⁻¹' {h} ∧ PeriodicOrbit F (Γ h) ∧
      ∀ p ∈ Γ h, fderiv ℝ E p ≠ 0

theorem realized_period_annulus {m : ℕ} (hm : m ≠ 0) (n D : ℕ) (τ σ δ shift : ℚ) (hδ : δ ≠ 0) :
    IsRegularPeriodAnnulus (realizedField m n D τ σ δ shift 0) (translatedAnnulus m shift)
      (translatedEnergy m shift) (referenceOval m shift) := by
  let e := phaseChart shift
  have hb : IsOpen box := by
    change IsOpen ({p : Point | p.1^2 < 1} ∩ ({p : Point | 0 < p.2} ∩ {p : Point | p.2 < 1}))
    exact (isOpen_lt (continuous_fst.pow 2) continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
  have ha : IsOpen (physicalAnnulus m) := (hb.preimage (smooth_unshear m).continuous).inter
    (isOpen_lt (smooth_energy m).continuous continuous_const)
  have sm : ContDiff ℝ ∞ (translatedEnergy m shift) := (smooth_energy m).comp (smooth_phaseBackward shift)
  refine ⟨e.isOpenMap _ ha, sm, ?_, ?_⟩
  · refine ⟨(periodAnnulusHomeomorph m).trans (e.image _),fun u => ?_⟩
    change energy m (e.symm (e (ovalPoint m u.2 u.1))) = u.2
    rw [Homeomorph.symm_apply_apply]
    exact (ovalPoint_mem m u.2.2.1 u.2.2.2 u.1).2
  · intro h hh
    refine ⟨?_,referenceOval_periodic hm n D τ σ δ shift hδ hh,?_⟩
    · ext p
      obtain ⟨z,rfl⟩ := e.surjective p
      change e z ∈ e '' physicalOval m h ↔ e z ∈ e '' physicalAnnulus m ∧ energy m (e.symm (e z)) = h
      rw [e.symm_apply_apply, e.injective.mem_set_image, e.injective.mem_set_image]
      exact ⟨fun hp => ⟨⟨hp.1,hp.2.trans_lt hh.2⟩,hp.2⟩, fun hp => ⟨hp.1.1,hp.2⟩⟩
    · rintro _ ⟨p,hp,rfl⟩ bad
      have heq : translatedEnergy m shift ∘ e = energy m := by
        funext z
        exact congrArg (energy m) (e.symm_apply_apply z)
      have d := fderiv_comp (𝕜 := ℝ) p (sm.differentiable (by simp) _) ((smooth_phaseForward shift).differentiable (by simp) _)
      change _ = (fderiv ℝ (translatedEnergy m shift) (e p)).comp _ at d
      rw [show fderiv ℝ (translatedEnergy m shift) (e p) = 0 from bad, ContinuousLinearMap.zero_comp] at d
      exact regular_energy hp hh.2 (heq ▸ d)

theorem referenceOval_disjoint {m : ℕ} (shift : ℚ) {h k : ℝ} (hne : h ≠ k) :
    Disjoint (referenceOval m shift h) (referenceOval m shift k) := by
  apply Set.disjoint_image_of_injective (phaseChart shift).injective
  exact Set.disjoint_left.mpr fun _ ha hb => hne (ha.2.symm.trans hb.2)

end QuarticHilbert.SectionChart
