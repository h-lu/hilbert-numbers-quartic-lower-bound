module

public import QuarticIntegration
import all CompanionProbe
import all CycleRealization
import all FamilyConclusion
import all FiniteAppendix
import all HilbertNumber
import all NestedFlights
import all PaperMain
import all PeriodAnnulus
import all PlanarDynamics.FirstReturn
import all PlanarDynamics.FlightIntegral
import all PlanarDynamics.LineIntegralVariation
import all PlanarDynamics.NestTransport
import all PlanarDynamics.PositiveClock
import all PlanarDynamics.RadialGraph
import all PlanarDynamics.SimpleZeroBrackets
import all PlanarDynamics.SphereComponents
import all Probe.AllEnergies
import all Probe.AngularBudget
import all Probe.AngularFieldReturn
import all Probe.AngularLift
import all Probe.BoxLift
import all Probe.BoxPolynomial
import all Probe.Certificate
import all Probe.CompactTransfer
import all Probe.Contour
import all Probe.ContourEdges
import all Probe.ContourMoment
import all Probe.EdgeRegularization
import all Probe.FieldKernel
import all Probe.FiniteBoundary
import all Probe.FiniteBoxBounds
import all Probe.FiniteBoxDerivative
import all Probe.FiniteEdgeData
import all Probe.FiniteEdgeError
import all Probe.FiniteMoment
import all Probe.FiniteOvalMoment
import all Probe.FinitePowerSum
import all Probe.FiniteRegularization
import all Probe.FiniteTrace
import all Probe.FiniteTransfer
import all Probe.IndexedContour
import all Probe.KernelSmooth
import all Probe.LiftedMoment
import all Probe.OmittedStrips
import all Probe.PencilRegularization
import all Probe.PhysicalBrackets
import all Probe.PinchedContour
import all Probe.RationalIntervals
import all Probe.RealWindowBrackets
import all Probe.WindowContour
import all QuarticHilbert.AngularField
import all QuarticHilbert.CenteredChart
import all QuarticHilbert.CountAsymptotics
import all QuarticHilbert.Definitions
import all QuarticHilbert.DiagonalBounds
import all QuarticHilbert.EnergyTransfer
import all QuarticHilbert.FieldDisplacement
import all QuarticHilbert.FieldRealization
import all QuarticHilbert.GlobalBrackets
import all QuarticHilbert.MovingOval
import all QuarticHilbert.OvalBoundary
import all QuarticHilbert.OvalFlight
import all QuarticHilbert.OvalGeometry
import all QuarticHilbert.OvalTopology
import all QuarticHilbert.PencilData
import all QuarticHilbert.PhaseBrackets
import all QuarticHilbert.PhaseZeros
import all QuarticHilbert.PolynomialField
import all QuarticHilbert.QuadraticWindows
import all QuarticHilbert.RationalSpecialization
import all QuarticHilbert.RootContinuation
import all QuarticHilbert.RootWindows
import all QuarticHilbert.SharpDegree
import all QuarticHilbert.TraceLift
import all QuarticHilbert.WindowConjugacy
import all QuarticHilbert.WindowExhaustion
import all QuarticHilbert.WindowFamily
import all QuarticHilbert.WindowMoment
import all QuarticHilbert.WindowPolynomial
import all QuarticReturn
import all SectionChart
import all SmoothFirstReturn
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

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
