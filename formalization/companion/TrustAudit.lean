import QuarticIntegration
import Lean.Util.CollectAxioms

open Lean Elab Command

/- Audit every theorem owned by the scientific modules brought into this environment. -/
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut names : Array String := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[idx.toNat]!.toString
    unless modName.startsWith "QuarticHilbert." || modName.startsWith "PlanarDynamics." ||
      modName.startsWith "Probe." || ["CompanionProbe", "SmoothFirstReturn", "QuarticReturn", "SectionChart", "NestedFlights", "CycleRealization", "PeriodAnnulus", "FamilyConclusion", "FiniteAppendix", "HilbertNumber", "PaperMain"].contains modName do
      continue
    if !names.contains modName then names := names.push modName
    if info.isAxiom then throwError "Local axiom {name} in {modName}"
    if let .thmInfo _ := info then
      let axioms ← collectAxioms name
      for a in axioms do
        unless allowed.contains a do throwError "Unexpected axiom {a} in {name} ({modName})"
      count := count + 1
  if count == 0 then throwError "No project theorems reached the audit."
  logInfo m!"Checked the transitive axioms of {count} project theorems in {names.size} modules."
  logInfo m!"{names.qsort (· < ·)}"

#print axioms QuarticHilbert.Oval.exists_regular_oval_flight
#print axioms QuarticHilbert.Oval.compact_energy_first_returns
#print axioms QuarticHilbert.Oval.energy_displacement
#print axioms QuarticCompanion.finite_hyperbolicCycles_of_normalized_displacement
#print axioms QuarticCompanion.labeled_hyperbolicCycles_tendsto_reference
#print axioms QuarticProbe.PinchedContour.complexMoment_eq_sum
#print axioms QuarticProbe.FiniteTrace.boundaryMoment_three_simple_zeros
#print axioms Hilbert16.smoothODEDependence
#print axioms Hilbert16.finiteSimpleZeroStability
#print axioms Hilbert16.c1FirstReturnCycle
#print axioms Hilbert16.returnMultiplierIdentity
#print axioms Hilbert16.returnOrbitIsolation

#print axioms QuarticHilbert.Field.exact_degree_family
#print axioms QuarticHilbert.Oval.diagonal_energyFlux_errors
#print axioms QuarticProbe.FiniteBox.regularBoundary_errors
#print axioms QuarticProbe.FiniteBox.physicalMoment_three_simple_zeros
#print axioms QuarticHilbert.SectionChart.realized_period_annulus
#print axioms QuarticHilbert.SectionChart.cycles_of_simple_physical_zeros
#print axioms QuarticHilbert.FiniteAppendix.degree78

#print axioms QuarticHilbert.RootWindows.all_window_roots
#print axioms QuarticProbe.LiftedMoment.all_regular_energies
#print axioms QuarticHilbert.quartic_hilbert_main
#print axioms QuarticHilbert.hilbertNumber_quartic_lower_bound
#print axioms QuarticHilbert.Field.count_quartic_asymptotic
#print axioms QuarticHilbert.Field.count_div_cubic_log_tendsto

#print axioms QuarticHilbert.quartic_hilbert_small_rational
#print axioms QuarticHilbert.quartic_hilbert_dyadic
#print axioms QuarticHilbert.realizedField_rational

#print axioms QuarticHilbert.FiniteAppendix.degree78_physical

#print axioms QuarticProbe.WindowContour.real_window_brackets
#print axioms QuarticProbe.OmittedStrips.finite_area_bound
#print axioms QuarticProbe.OmittedStrips.finite_derivative_certificate
#print axioms QuarticHilbert.Field.low_degree_parts_strict

#print axioms QuarticHilbert.quartic_hilbert_main_int
