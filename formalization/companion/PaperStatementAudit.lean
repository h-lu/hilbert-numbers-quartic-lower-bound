import QuarticIntegration

/- Independent consumer of the public library. Run with lake env lean, without -o. -/

noncomputable section
namespace StatementAudit

open Set Function Filter QuarticHilbert QuarticHilbert.SectionChart Hilbert16Target
open scoped Topology

abbrev State := Fin 2 → ℝ
abbrev CoefficientFamily := Fin 2 → MvPolynomial (Fin 2) (Polynomial ℚ)

def evaluated (P : CoefficientFamily) (ε : ℝ) : PolynomialVectorField :=
  fun j => MvPolynomial.map (Polynomial.eval₂RingHom (algebraMap ℚ ℝ) ε) (P j)

def paperM (D : ℤ) : ℤ := ⌊((D : ℝ) - 6) / 12⌋
def paperN (D : ℤ) : ℤ := ⌊((paperM D : ℝ) ^ 2) / 28⌋

theorem paperM_eq (D : ℤ) : paperM D = (D - 6) / 12 := by
  simpa [paperM] using Int.floor_div_natCast ((D : ℝ) - 6) 12

theorem paperN_eq (D : ℤ) : paperN D = ((D - 6) / 12 * ((D - 6) / 12)) / 28 := by
  have h := Int.floor_div_natCast (((paperM D : ℤ) ^ 2 : ℤ) : ℝ) 28
  rw [Int.floor_intCast] at h
  simpa [paperN, Int.cast_pow, paperM_eq, pow_two] using h

theorem floors_nat (D : ℤ) (hD : 78 ≤ D) :
    (Field.liftDegree D.toNat : ℤ) = paperM D ∧
    (Field.windowCount D.toNat : ℤ) = paperN D := by
  have hm : (Field.liftDegree D.toNat : ℤ) = (D - 6) / 12 := by
    unfold Field.liftDegree
    omega
  refine ⟨hm.trans (paperM_eq D).symm, ?_⟩
  rw [paperN_eq, ← hm]
  unfold Field.windowCount
  norm_cast

/-- A global time-parametrized orbit in this field and the ordinary positive
Floquet multiplier different from one. The competitors include all periodic orbits. -/
def physicalCycle (X : PolynomialVectorField) (O : Set State) : Prop :=
  (∃ U : Set State, IsOpen U ∧ O ⊆ U ∧
    ∀ K, PeriodicOrbit X K → K ⊆ U → K = O) ∧
  ∃ (γ : ℝ → State) (T : ℝ), 0 < T ∧ (∀ t, γ (t + T) = γ t) ∧
    (∀ t, HasDerivAt γ (fun j => MvPolynomial.eval (γ t) (X j)) t) ∧
    (∃ s t, γ s ≠ γ t) ∧ range γ = O ∧
    Real.exp (∫ t in (0 : ℝ)..T, ∑ j, MvPolynomial.eval (γ t) (MvPolynomial.pderiv j (X j))) ≠ 1

theorem physicalCycle_of_target {X O} (c : HyperbolicLimitCycle X O) : physicalCycle X O := by
  obtain ⟨isolated, γ, T, ⟨hT, per, ode, varying⟩, image, integral⟩ := c
  refine ⟨isolated, γ, T, hT, per, ode, varying, image, ?_⟩
  intro multiplier
  exact integral ((Real.exp_eq_one_iff _).mp multiplier)

theorem compact_nonempty_orbit {X O} (c : PeriodicOrbit X O) : IsCompact O ∧ O.Nonempty := by
  obtain ⟨γ, T, ⟨hT, per, ode, _⟩, rfl⟩ := c
  have continuous : Continuous γ := continuous_iff_continuousAt.mpr fun t => (ode t).continuousAt
  rw [← per.image_Icc hT 0]
  exact ⟨isCompact_Icc.image continuous, ⟨γ 0, 0, ⟨le_rfl, by simpa using hT.le⟩, rfl⟩⟩

/-- A periodic extension of an actual first-return flight has that flight's least period. -/
theorem leastPeriod_of_firstReturn {Y : Type*} {S : Set Y} {path γ : ℝ → Y} {T : ℝ}
    (first : PlanarDynamics.IsFirstReturn path S T) (agree : EqOn γ path (Icc 0 T))
    (per : Periodic γ T) : IsLeast {s : ℝ | 0 < s ∧ Periodic γ s} T := by
  refine ⟨⟨first.positive, per⟩, ?_⟩
  intro s hs
  by_contra! hlt
  have hγ : γ s = γ 0 := by simpa using hs.2 0
  have same : path s = path 0 :=
    (agree ⟨hs.1.le, hlt.le⟩).symm.trans (hγ.trans (agree ⟨le_rfl, first.positive.le⟩))
  exact first.avoids s ⟨hs.1, hlt⟩ (same.symm ▸ first.starts)

theorem branch_periods_tendsto {m n D : ℕ} {τ σ δ : ℚ} {K : Set ℝ}
    (A : SignedFlights m n D τ σ δ K) {b : ℝ → ℝ} {s : ℝ}
    (dom : (0, s) ∈ A.domain) (base : b 0 = s) (cb : ContinuousAt b 0) :
    Tendsto (fun ε => A.time (ε, b ε)) (𝓝[>] 0) (𝓝 (A.time (0, s))) := by
  have ct : ContinuousAt A.time (0, b 0) := by
    rw [base]
    exact A.time_regular.continuousOn.continuousAt (A.domain_open.mem_nhds dom)
  have path : ContinuousAt (fun ε : ℝ => (ε, b ε)) 0 := continuousAt_id.prodMk cb
  have joint := ContinuousAt.comp (f := fun ε : ℝ => (ε, b ε)) (g := A.time) (x := 0) ct path
  simpa only [Function.comp_def, base] using joint.tendsto.mono_left nhdsWithin_le_nhds

/-- This statement quantifies first over the two polynomials, then over one real
interval with one family of labels. It uses mathematical floors in the original domain. -/
theorem extracted_paper_statement (D : ℤ) (hD : 78 ≤ D) :
    let N := 2 * (paperN D).toNat ^ 2
    ∃ (P : CoefficientFamily) (e : ℝ) (A : Set State) (E : State → ℝ) (Γ : ℝ → Set State)
      (h : Fin N → ℝ) (O : ℝ → Fin N → Set State),
      0 < e ∧ IsRegularPeriodAnnulus (evaluated P 0) A E Γ ∧
      Injective h ∧ (∀ i, h i ∈ Ioo (0 : ℝ) (1/4)) ∧
      (∀ i j, i ≠ j → Disjoint (Γ (h i)) (Γ (h j))) ∧
      (∀ i, Tendsto (fun ε => Metric.hausdorffDist (O ε i) (Γ (h i))) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε → ε < e →
        ((max ((evaluated P ε) 0).totalDegree ((evaluated P ε) 1).totalDegree : ℕ) : ℤ) = D ∧
        Injective (O ε) ∧ PlanarDynamics.OneNest 0 (O ε) ∧ ∀ i, physicalCycle (evaluated P ε) (O ε i)) ∧
      ∀ q : ℚ, ∃ Q : Fin 2 → MvPolynomial (Fin 2) ℚ, ∀ j,
        evaluated P (q : ℝ) j = MvPolynomial.map (algebraMap ℚ ℝ) (Q j) := by
  dsimp only
  rw [paperN_eq]
  let m := (D - 6) / 12
  let n := m * m / 28
  obtain ⟨τ, δ, σ, _, _, _, _, family⟩ := quartic_hilbert_main_int D hD
  change FamilyConclusion D.toNat m.toNat n.toNat τ σ δ (2*n.toNat^2) at family
  let pair := Field.rationalFamily m.toNat n.toNat D.toNat τ σ δ (1/2)
  let P : CoefficientFamily := fun j => if j = 0 then pair.1 else pair.2
  have same (ε : ℝ) : evaluated P ε = realizedField m.toNat n.toNat D.toNat τ σ δ (1/2) ε := by
    funext j
    by_cases hj : j = 0 <;> simp [evaluated, P, pair, realizedField, Field.specialize, hj]
  obtain ⟨ann, e, h, O, he, hinj, hr, disj, lim, allε⟩ := family
  refine ⟨P, e, _, _, _, h, O, he, (same 0).symm ▸ ann, hinj, hr, disj, lim, ?_, ?_⟩
  · intro ε hlo hhi
    rw [same]
    obtain ⟨deg, inj, nest, cycles⟩ := allε ε ⟨hlo, hhi⟩
    exact ⟨(congrArg (Nat.cast : ℕ → ℤ) deg).trans (Int.toNat_of_nonneg (by omega)),
      inj, nest, fun i => physicalCycle_of_target (cycles i)⟩
  · intro q
    rw [same]
    exact realizedField_rational m.toNat n.toNat D.toNat τ σ δ (1/2) q

/-- Supremum of the total number of isolated periodic images in each unrestricted real field. -/
def allIsolated (F : PolynomialVectorField) : Set (Set State) :=
  {O | PeriodicOrbit F O ∧ IsolatedOrbit F O}

abbrev FieldsAtMost (D : ℕ) := {F : PolynomialVectorField //
  max (F 0).totalDegree (F 1).totalDegree ≤ D}

theorem hilbert_eq_unrestricted_sup (D : ℕ) :
    hilbertNumber D = ⨆ F : FieldsAtMost D, (allIsolated F.val).encard := by
  apply le_antisymm
  · apply iSup_le
    intro k
    obtain ⟨F, O, degree, inj, cycles⟩ := k.property
    apply le_iSup_of_le (⟨F, degree⟩ : FieldsAtMost D)
    exact ((allIsolated F).le_encard_iff_exists_fin_injective k.val).mpr ⟨O, cycles, inj⟩
  · refine iSup_le fun F => ENat.forall_natCast_le_iff_le.mp ?_
    intro k hk
    obtain ⟨O, cycles, inj⟩ := ((allIsolated F.val).le_encard_iff_exists_fin_injective k).mp hk
    exact le_hilbertNumber ⟨F.val, O, F.property, inj, cycles⟩

theorem unrestricted_bound_int (D : ℤ) (hD : 78 ≤ D) :
    ((2 * (paperN D).toNat ^ 2 : ℕ) : ℕ∞) ≤
      ⨆ F : FieldsAtMost D.toNat, (allIsolated F.val).encard := by
  rw [← hilbert_eq_unrestricted_sup, ← (floors_nat D hD).2, Int.toNat_natCast]
  exact hilbertNumber_quartic_lower_bound D.toNat (by omega)

example : Field.guaranteedCount 78 = 2 ∧ Field.guaranteedCount 89 = 2 ∧
    Field.liftDegree 90 = 7 ∧ Field.guaranteedCount 101 = 2 ∧
    Field.guaranteedCount 102 = 8 ∧ Field.guaranteedCount 10000 = 1222354568 := by decide +kernel

end StatementAudit

open Lean in
run_cmd do
  let allowed := ["propext", "Classical.choice", "Quot.sound"].map String.toName
  for s in ["QuarticHilbert.quartic_hilbert_main", "QuarticHilbert.quartic_hilbert_main_int",
      "QuarticHilbert.quartic_hilbert_small_rational", "QuarticHilbert.quartic_hilbert_dyadic",
      "QuarticHilbert.hilbertNumber_quartic_lower_bound", "QuarticHilbert.realizedField_rational",
      "QuarticHilbert.Field.count_quartic_asymptotic", "QuarticHilbert.Field.count_div_cubic_log_tendsto",
      "StatementAudit.extracted_paper_statement", "StatementAudit.hilbert_eq_unrestricted_sup",
      "StatementAudit.unrestricted_bound_int", "StatementAudit.leastPeriod_of_firstReturn",
      "StatementAudit.branch_periods_tendsto", "StatementAudit.compact_nonempty_orbit",
      "QuarticHilbert.FiniteAppendix.degree78", "QuarticHilbert.FiniteAppendix.degree78_physical"] do
    let n := s.toName
    unless (← getConstInfo n).isTheorem do throwError "{n} is not a theorem"
    let used ← collectAxioms n
    unless used.all allowed.contains do throwError "Unexpected axiom in {n}: {used}"
    logInfo m!"{n}: {used}"
