module

public import Probe.WindowContour
public import QuarticHilbert.GlobalBrackets

/-! Proposition prop:brackets with real scale, before any rational choice. -/

@[expose] public noncomputable section
namespace QuarticProbe.WindowContour
open QuarticHilbert.RootWindows Set Filter PlanarDynamics
open scoped Topology

def realContourMoment (n : ℕ) (τ t : ℝ) :=
  (PinchedContour.complexMoment (complexPencil n (τ:ℂ) (t:ℂ)) (12*n)).im

/-- Every sufficiently small positive real scale gives 2n disjoint signed
brackets in each open window for the actual, unnormalized contour integral.
The signed derivative bound holds on each whole closed bracket. -/
theorem real_window_brackets {n : ℕ} (hn : 0 < n) :
    ∃ r > 0, ∀ τ ∈ Ioo (0:ℝ) r, ∃ (p : Fin n × Fin (2*n) → ℝ)
      (B : SignedBrackets (realContourMoment n τ) 0 (10*4^n) p),
      ∀ i, windowScale i.1*6 < B.left i ∧ B.right i < windowScale i.1*9 := by
  classical
  have hd : 12*n ≠ 0 := by omega
  have hc : ∀ᶠ τ : ℝ in 𝓝 0, ∀ j : Fin n, ContinuousOn (reducedMoment (12*n) τ j) (Ioo (6:ℝ) 9) := by
    filter_upwards [scaledMoment_real_c1 (n := n) hd (by norm_num : (0:ℝ) < 1)] with τ H j s hs
    exact ((H j s (Ioo_subset_Icc_self hs)).1.continuousAt.comp_of_eq
      (continuous_const.prodMk continuous_id).continuousAt rfl).continuousWithinAt
  obtain ⟨p,_,stable⟩ := stable_window_roots hn (reducedMoment (12*n)) hc
    (fun η hη => (scaledMoment_real_c1 (n := n) hd hη).mono fun _ H j s hs => (H j s hs).2)
  obtain ⟨r,hr,windows⟩ := contour_windows n
  obtain ⟨r',hr',both⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp
    ((stable.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hr))
  refine ⟨r',hr',?_⟩
  intro τ ht
  obtain ⟨⟨hc',_⟩,hτ⟩ := both ht
  choose C _ using hc'
  have he j s (hs : s ∈ Ioo (6:ℝ) 9) :
      realContourMoment n τ (windowScale j*s) = windowFactor (12*n) τ j * reducedMoment (12*n) τ j s :=
    (windows τ hτ j s (Ioo_subset_Icc_self hs)).2 _
  obtain ⟨B,endpoints⟩ := global_window_brackets _ _ _ (fun j => windowFactor_pos hτ.1 j) (fun _ => p) C he
  refine ⟨_,B,?_⟩
  rintro ⟨j,i⟩
  obtain ⟨hl,hr,_⟩ := endpoints j i
  rw [hl,hr]
  exact ⟨mul_lt_mul_of_pos_left ((C j).endpoints i).1 (windowScale_pos j),
    mul_lt_mul_of_pos_left ((C j).endpoints i).2.2.2 (windowScale_pos j)⟩

end QuarticProbe.WindowContour
