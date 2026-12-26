module

import Solution
import all Analysis.Calculus.MvPolynomialEvalPDeriv
import all CompanionProbe
import all CycleRealization
import all FamilyConclusion
import all FiniteAppendix
import all Hilbert16.Target
import all HilbertNumber
import all NestedFlights
import all Paper.Analysis.C1FlowVariationalIdentity
import all Paper.Analysis.CompactFlowGluing
import all Paper.Analysis.ContinuousEndpointUniqueness
import all Paper.Analysis.FiniteIntervalMesh
import all Paper.Analysis.FiniteLocalFlowChain
import all Paper.Analysis.FiniteSimpleZeroStability
import all Paper.Analysis.JointC1FromTimeState
import all Paper.Analysis.LinearVolterraDependence
import all Paper.Analysis.LocalC1Dependence
import all Paper.Analysis.LocalPicardBounds
import all Paper.Analysis.LocalReturnCycles
import all Paper.Analysis.PicardStateDerivative
import all Paper.Analysis.PlanarInverseFieldNeighborhood
import all Paper.Analysis.ProlongedFlowRegularity
import all Paper.Analysis.SmoothFlightReconstruction
import all Paper.Analysis.SmoothFlowBootstrap
import all Paper.Analysis.SmoothMixedVariations
import all Paper.Analysis.SmoothNonautonomousFlow
import all Paper.Analysis.SmoothODEDependence
import all Paper.Analysis.SmoothPeriodicGluing
import all Paper.Analysis.SmoothSolutionVariations
import all Paper.Analysis.UniformFirstOrderRemainder
import all Paper.Analysis.VolterraOperatorBounds
import all Paper.Geometry.AlignedPeriodicTube
import all Paper.Geometry.AnnularPeriodicCrossings
import all Paper.Geometry.C1FirstReturnCycle
import all Paper.Geometry.ClosedOrbitExtension
import all Paper.Geometry.ClosedReturnImages
import all Paper.Geometry.FloquetOrbitBridge
import all Paper.Geometry.PeriodicStripEmbedding
import all Paper.Geometry.PeriodicTubeCapture
import all Paper.Geometry.PolynomialJacobian
import all Paper.Geometry.ReturnMultiplierIdentity
import all Paper.Geometry.ReturnOrbitIsolation
import all Paper.Geometry.SeparatrixGap
import all Paper.Geometry.SmoothTransverseHit
import all PaperMain
import all PeriodAnnulus
import all PlanarDynamics
import all PlanarDynamics.FirstReturn
import all PlanarDynamics.FlightIntegral
import all PlanarDynamics.LineIntegralVariation
import all PlanarDynamics.NestTransport
import all PlanarDynamics.PositiveClock
import all PlanarDynamics.RadialGraph
import all PlanarDynamics.SimpleZeroBrackets
import all PlanarDynamics.SphereComponents
import all Probe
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
import all QuarticHilbert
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
import all QuarticIntegration
import all QuarticReturn
import all SectionChart
import all SmoothFirstReturn
import all PaperStatementAudit
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/- Verify every compared theorem and all public theorems in the local closure,
including the selected upstream ODE and Floquet modules. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let names := #[
    "StatementAudit.extracted_paper_statement",
    "StatementAudit.unrestricted_bound_int",
    "QuarticHilbert.trace_edgeLift",
    "QuarticHilbert.trace_twoEdgeLift_lower",
    "QuarticHilbert.trace_twoEdgeLift_upper",
    "QuarticHilbert.totalDegree_edgeLift",
    "QuarticHilbert.totalDegree_twoEdgeLift",
    "QuarticHilbert.exists_affine_twoEdgeLift",
    "QuarticHilbert.totalDegree_edgeLift_strict",
    "QuarticHilbert.totalDegree_twoEdgeLift_strict",
    "QuarticHilbert.Field.exact_degree_family",
    "QuarticHilbert.Field.low_degree_parts_strict",
    "QuarticHilbert.realizedField_rational",
    "QuarticHilbert.Field.count_quartic_error",
    "QuarticHilbert.Field.count_quartic_asymptotic",
    "QuarticHilbert.Field.count_div_cubic_log_tendsto",
    "QuarticHilbert.Field.eventually_gt_cubic_count",
    "QuarticHilbert.Field.printed_counts",
    "QuarticHilbert.quartic_hilbert_small_rational",
    "QuarticHilbert.quartic_hilbert_main",
    "QuarticHilbert.quartic_hilbert_dyadic",
    "QuarticHilbert.quartic_hilbert_main_int",
    "QuarticHilbert.hilbertNumber_quartic_lower_bound",
    "StatementAudit.hilbert_eq_unrestricted_sup",
    "QuarticHilbert.FiniteAppendix.degree78_physical"]
  let mut modules : NameSet := {}
  let mut num : Nat := 0
  for (n, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    if mod == `Challenge then throwError "Challenge imported by Solution"
    let root := mod.getRoot.toString
    unless ["Paper", "Analysis", "Hilbert16", "Probe", "QuarticHilbert", "PlanarDynamics",
      "CompanionProbe", "SmoothFirstReturn", "QuarticReturn", "SectionChart", "NestedFlights",
      "CycleRealization", "PeriodAnnulus", "FamilyConclusion", "FiniteAppendix", "HilbertNumber",
      "PaperMain", "PaperStatementAudit", "QuarticIntegration", "Solution"].contains root do
      continue
    if info.isAxiom then throwError "Local axiom {n} in {mod}"
    if info.isTheorem then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Unexpected axiom in {n} ({mod}) {axs}"
      num := num + 1
      modules := modules.insert mod
  logInfo m!"Local theorems checked {num} in {modules.toArray.size} modules"
  for s in names do
    let n := s.toName
    unless (← getConstInfo n).isTheorem do throwError "Expected a theorem {n}"
    let some i := env.getModuleIdxFor? n | throwError "No source for {n}"
    let mod := env.header.moduleNames[i.toNat]!
    unless modules.contains mod do throwError "Unexpected source {mod} for {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Unexpected axiom in {n} {axs}"
    logInfo m!"PASS {n} from {mod} uses {axs}"
  logInfo m!"All selected declarations passed ({names.size})"
