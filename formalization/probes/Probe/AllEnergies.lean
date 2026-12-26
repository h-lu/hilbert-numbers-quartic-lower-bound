module

public import Probe.WindowContour
public import QuarticHilbert.GlobalBrackets

/-! Joint choice of a positive rational scale separation and physical
energy parameters from the normalized power sums. -/

@[expose] public noncomputable section

namespace QuarticProbe.LiftedMoment

open QuarticHilbert QuarticHilbert.RootWindows QuarticProbe.WindowContour Set Filter Function
open scoped Topology

theorem small_energies_of_reduced_limit (m : ℕ) {n : ℕ} (hn : 0 < n)
    (hc : ∀ᶠ τ : ℝ in 𝓝 0, ∀ j : Fin n, ContinuousOn (reducedMoment (12*n) τ j) (Ioo (6:ℝ) 9))
    (hC1 : ∀ η > 0, ∀ᶠ τ : ℝ in 𝓝 0, ∀ j : Fin n, ∀ s ∈ Icc (6:ℝ) 9,
      |reducedMoment (12*n) τ j s - activeSum (12*n) s| < η ∧
      |deriv (reducedMoment (12*n) τ j) s - deriv (activeSum (12*n)) s| < η) :
    ForSmallRational (fun τ => τ < 1 ∧ ForSmallRational (fun δ => ForSmallRational (fun σ =>
      ∃ h : Fin n × Fin (2*n) → ℝ,
      Injective h ∧ ∀ i, h i ∈ Ioo (0:ℝ) (1/4) ∧ fieldMoment m n τ σ δ (h i) = 0 ∧
        deriv (fieldMoment m n τ σ δ) (h i) ≠ 0))) := by
  classical
  obtain ⟨r,hr,windows⟩ := contour_windows n
  obtain ⟨p,B,bs⟩ := stable_window_roots hn (reducedMoment (12*n)) hc hC1
  have near := bs.and (gt_mem_nhds (show (0:ℝ) < min r 1 from lt_min hr zero_lt_one))
  apply (ForSmallRational.of_nhds near).mono
  intro τ hτ' H
  have hτ : (0:ℝ) < (τ:ℝ) := by exact_mod_cast hτ'
  obtain ⟨⟨hb,_⟩,hsmall⟩ := H
  have range : (τ:ℝ) ∈ Ioo 0 r := ⟨hτ,(lt_min_iff.mp hsmall).1⟩
  choose C hC using hb
  have eq (j : Fin n) (s : ℝ) (hs : s ∈ Ioo (6:ℝ) 9) :
      contourMoment n τ (windowScale j*s) =
        windowFactor (12*n) (τ:ℝ) j * reducedMoment (12*n) (τ:ℝ) j s :=
    (windows (τ:ℝ) range j s (Ioo_subset_Icc_self hs)).2 (12*n)
  obtain ⟨W,edges⟩ := global_window_brackets (contourMoment n τ) (reducedMoment (12*n) (τ:ℝ))
    (windowFactor (12*n) (τ:ℝ)) (fun j => windowFactor_pos hτ j) (fun _ => p) C eq
  have clear (i : Fin n × Fin (2*n)) (t : ℝ) (ht : t ∈ Icc (W.left i) (W.right i)) :
      ∀ u ∈ uIcc (0:ℝ) 4, (complexPencil n (τ:ℂ) (t:ℂ)).eval (PinchedContour.contour u) ≠ 0 := by
    obtain ⟨j,i⟩ := i
    obtain ⟨l,r,_⟩ := edges j i
    rw [l,r] at ht
    have c := windowScale_pos j
    have hi := (C j).endpoints i
    have hwin : t/windowScale j ∈ Icc (6:ℝ) 9 := by
      refine ⟨hi.1.le.trans ((le_div_iff₀ c).2 ?_), ((div_le_iff₀ c).2 ?_).trans hi.2.2.2.le⟩
      · simpa only [mul_comm] using ht.1
      · simpa only [mul_comm] using ht.2
    have hw := (windows (τ:ℝ) range j (t/windowScale j) hwin).1
    simpa only [mul_div_cancel₀ _ c.ne',Complex.ofReal_ratCast] using hw
  refine ⟨by exact_mod_cast (lt_min_iff.mp hsmall).2,?_⟩
  apply (small_physical_energies_of_signed_brackets m n τ W (fun i => (W.endpoints i).1) clear).mono
  intro δ _ H
  apply H.mono
  rintro σ _ ⟨h,hinj,hw⟩
  exact ⟨h,hinj,fun i => ⟨(hw i).1,(hw i).2.2⟩⟩

theorem physical_energies_of_reduced_limit (m : ℕ) {n : ℕ} (hn : 0 < n)
    (hc : ∀ᶠ τ : ℝ in 𝓝 0, ∀ j : Fin n, ContinuousOn (reducedMoment (12*n) τ j) (Ioo (6:ℝ) 9))
    (hC1 : ∀ η > 0, ∀ᶠ τ : ℝ in 𝓝 0, ∀ j : Fin n, ∀ s ∈ Icc (6:ℝ) 9,
      |reducedMoment (12*n) τ j s - activeSum (12*n) s| < η ∧
      |deriv (reducedMoment (12*n) τ j) s - deriv (activeSum (12*n)) s| < η) :
    ∃ (τ δ σ : ℚ) (h : Fin n × Fin (2*n) → ℝ), 0 < τ ∧ τ < 1 ∧ 0 < δ ∧ 0 < σ ∧
      Injective h ∧ ∀ i, h i ∈ Ioo (0:ℝ) (1/4) ∧ fieldMoment m n τ σ δ (h i) = 0 ∧
        deriv (fieldMoment m n τ σ δ) (h i) ≠ 0 := by
  obtain ⟨τ,hτ,h₁,D⟩ := (small_energies_of_reduced_limit m hn hc hC1).exists_pos
  obtain ⟨δ,hδ,S⟩ := D.exists_pos
  obtain ⟨σ,hσ,h,hi,hs⟩ := S.exists_pos
  exact ⟨τ,δ,σ,h,hτ,h₁,hδ,hσ,hi,hs⟩

/-- The 2n² distinct simple regular-oval energies of the actual rational
field. All windows use the same positive rational τ,δ,σ. -/
theorem all_small_regular_energies (m : ℕ) {n : ℕ} (hn : 0 < n) :
    ForSmallRational (fun τ => τ < 1 ∧ ForSmallRational (fun δ => ForSmallRational (fun σ =>
      ∃ h : Fin n × Fin (2*n) → ℝ,
      Injective h ∧ ∀ i, h i ∈ Ioo (0:ℝ) (1/4) ∧ fieldMoment m n τ σ δ (h i) = 0 ∧
        deriv (fieldMoment m n τ σ δ) (h i) ≠ 0))) := by
  have hd : 12*n ≠ 0 := by omega
  apply small_energies_of_reduced_limit m hn
  · filter_upwards [scaledMoment_real_c1 (n:=n) hd (by norm_num : (0:ℝ) < 1)] with τ H j s hs
    have h := (H j s (Ioo_subset_Icc_self hs)).1.continuousAt
    exact (h.comp_of_eq (continuous_const.prodMk continuous_id).continuousAt rfl).continuousWithinAt
  · intro η hη
    filter_upwards [scaledMoment_real_c1 (n:=n) hd hη] with τ H j s hs
    exact (H j s hs).2

/-- The arithmetic family can use exact powers of one half at all three
successive parameter choices. -/
theorem dyadic_regular_energies (m : ℕ) {n : ℕ} (hn : 0 < n) :
    ∃ (a b c : ℕ) (h : Fin n × Fin (2*n) → ℝ),
      let τ := (1/2:ℚ)^a
      let δ := (1/2:ℚ)^b
      let σ := (1/2:ℚ)^c
      τ < 1 ∧ Injective h ∧ ∀ i, h i ∈ Ioo (0:ℝ) (1/4) ∧ fieldMoment m n τ σ δ (h i) = 0 ∧
        deriv (fieldMoment m n τ σ δ) (h i) ≠ 0 := by
  obtain ⟨a,ha,D⟩ := (all_small_regular_energies m hn).exists_dyadic
  obtain ⟨b,S⟩ := D.exists_dyadic
  obtain ⟨c,h,hi,hw⟩ := S.exists_dyadic
  exact ⟨a,b,c,h,ha,hi,hw⟩

theorem all_regular_energies (m : ℕ) {n : ℕ} (hn : 0 < n) :
    ∃ (τ δ σ : ℚ) (h : Fin n × Fin (2*n) → ℝ), 0 < τ ∧ τ < 1 ∧ 0 < δ ∧ 0 < σ ∧
      Injective h ∧ ∀ i, h i ∈ Ioo (0:ℝ) (1/4) ∧ fieldMoment m n τ σ δ (h i) = 0 ∧
        deriv (fieldMoment m n τ σ δ) (h i) ≠ 0 := by
  obtain ⟨τ,hτ,h₁,D⟩ := (all_small_regular_energies m hn).exists_pos
  obtain ⟨δ,hδ,S⟩ := D.exists_pos
  obtain ⟨σ,hσ,h,hi,hs⟩ := S.exists_pos
  exact ⟨τ,δ,σ,h,hτ,h₁,hδ,hσ,hi,hs⟩

end QuarticProbe.LiftedMoment
