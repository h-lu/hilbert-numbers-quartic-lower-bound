module

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Analysis.SpecialFunctions.Bernstein

#check MvPolynomial.totalDegree_finsetSum_le
#check Polynomial.as_sum_range_C_mul_X_pow
#check MvPolynomial.homogeneousComponent
#check Polynomial.count_roots
#check Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero
#check Polynomial.hasDerivAt
#check ContDiffAt.implicitFunction
#check ContDiffAt.eventually_apply_eq_iff_implicitFunction
#check ContDiffAt.contDiffAt_implicitFunction
#check Real.deriv_arccos
#check Real.pi_lt_d2
#check strictMonoOn_of_deriv_pos
#check curveIntegral_trans
#check curveIntegral_symm
#check Complex.integral_boundary_rect_eq_zero_of_differentiableOn
#check hasDerivAt_integral_of_dominated_loc_of_deriv_le
#check integral_comp_polarCoord_symm
#check IsPicardLindelof.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
#check ODE_solution_unique_of_mem_Icc
#check Metric.hausdorffDist_le_of_mem_dist
#check bernsteinPolynomial.sum

/-- Specialization of the coefficient parameter in a spatial polynomial family. -/
noncomputable example (ε : ℝ) :
    MvPolynomial (Fin 2) (Polynomial ℚ) →+* MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.map (Polynomial.eval₂RingHom (algebraMap ℚ ℝ) ε)
