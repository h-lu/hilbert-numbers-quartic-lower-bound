module

public import Probe.BoxLift
public import Probe.FiniteEdgeData
public import Probe.FiniteTransfer

/-! The m=6 regularized lifted kernel in physical box coordinates. The seven
coefficient norms and resulting derivative bounds are rational certificates. -/

@[expose] public section

namespace QuarticProbe.FiniteBox

open QuarticProbe.FiniteTrace.Dyadic

def selectPart (imag : Bool) (q : ComplexPoly) := if imag then q.2 else q.1

def lifted (k : Datum) (imag : Bool) : BoxPolynomial.Poly :=
  BoxPolynomial.join (selectPart imag (source k false)).coeffs.toList
    (selectPart imag (source k true)).coeffs.toList

def affine (a b : Datum) (imag : Bool) : BoxPolynomial.Poly :=
  BoxPolynomial.add (lifted a imag) (BoxPolynomial.neg (BoxPolynomial.mul BoxPolynomial.T (lifted b imag)))

def pRe := affine .denominatorA .denominatorB false
def pIm := affine .denominatorA .denominatorB true
def bRe := affine .numeratorA .numeratorB false
def bIm := affine .numeratorA .numeratorB true

def denominator := BoxPolynomial.add (BoxPolynomial.add (BoxPolynomial.mul pRe pRe) (BoxPolynomial.mul pIm pIm)) (BoxPolynomial.const (delta^2))
def numerator := BoxPolynomial.add (BoxPolynomial.mul bIm pRe) (BoxPolynomial.neg (BoxPolynomial.mul bRe pIm))

/-- Each stored component evaluates to the original repository's degree-six
two-edge interpolant on the physical point (x,x⁶+v). -/
theorem lifted_correct (k : Datum) (imag : Bool) (x v t : ℝ) :
    BoxPolynomial.eval x v t (lifted k imag) = BoxPolynomial.boxEval x v (QuarticHilbert.twoEdgeLift 6
      (selectPart imag (source k false)).toPoly (selectPart imag (source k true)).toPoly) := by
  unfold lifted
  rw [BoxPolynomial.eval_join,toPoly_eq_ofCoeffList,toPoly_eq_ofCoeffList]

noncomputable def physicalLift (a b : Datum) (x v t : ℝ) : ℂ :=
  let part (k : Datum) (imag : Bool) := BoxPolynomial.boxEval x v (QuarticHilbert.twoEdgeLift 6
    (selectPart imag (source k false)).toPoly (selectPart imag (source k true)).toPoly)
  ⟨part a false - t*part b false, part a true - t*part b true⟩

noncomputable def kernel (x v t : ℝ) : ℝ :=
  let p := physicalLift .denominatorA .denominatorB x v t
  let b := physicalLift .numeratorA .numeratorB x v t
  (b * (starRingEnd ℂ) p).im / (Complex.normSq p + (delta : ℝ)^2)

theorem denominator_correct (x v t : ℝ) :
    BoxPolynomial.eval x v t denominator = Complex.normSq (physicalLift .denominatorA .denominatorB x v t) +
      (delta : ℝ)^2 := by
  simp [denominator,pRe,pIm,affine,physicalLift,Complex.normSq_apply,lifted_correct,sub_eq_add_neg]

theorem numerator_correct (x v t : ℝ) :
    BoxPolynomial.eval x v t numerator = (physicalLift .numeratorA .numeratorB x v t *
      (starRingEnd ℂ) (physicalLift .denominatorA .denominatorB x v t)).im := by
  simp [numerator,pRe,pIm,bRe,bIm,affine,physicalLift,Complex.mul_im,lifted_correct,sub_eq_add_neg]
  ring

theorem kernel_eq_quotient (x v t : ℝ) :
    kernel x v t = BoxPolynomial.eval x v t numerator / BoxPolynomial.eval x v t denominator := by
  rw [kernel,numerator_correct,denominator_correct]

set_option maxRecDepth 100000 in
/-- Canonical absolute coefficient sums on the box from the seven polynomials
in the twice-differentiated mass–flux identity. -/
theorem coefficient_masses :
    BoxPolynomial.mass numerator = 539454013611/64 ∧
    BoxPolynomial.mass (BoxPolynomial.dv numerator) = 354240457363/16 ∧
    BoxPolynomial.mass (BoxPolynomial.dt numerator) = 2842650095/2 ∧
    BoxPolynomial.mass (BoxPolynomial.dt (BoxPolynomial.dv numerator)) = 58684012335/16 ∧
    BoxPolynomial.mass (BoxPolynomial.dv denominator) = 40563/16 ∧
    BoxPolynomial.mass (BoxPolynomial.dt denominator) = 39373/128 ∧
    BoxPolynomial.mass (BoxPolynomial.dt (BoxPolynomial.dv denominator)) = 427 := by
  decide +kernel

def kernelBound : ℚ := BoxPolynomial.mass numerator / delta^2
def vBound : ℚ := (BoxPolynomial.mass (BoxPolynomial.dv numerator) +
  kernelBound * BoxPolynomial.mass (BoxPolynomial.dv denominator)) / delta^2
def tBound : ℚ := (BoxPolynomial.mass (BoxPolynomial.dt numerator) +
  kernelBound * BoxPolynomial.mass (BoxPolynomial.dt denominator)) / delta^2
def mixedBound : ℚ := (BoxPolynomial.mass (BoxPolynomial.dt (BoxPolynomial.dv numerator)) +
  vBound * BoxPolynomial.mass (BoxPolynomial.dt denominator) +
  tBound * BoxPolynomial.mass (BoxPolynomial.dv denominator) +
  kernelBound * BoxPolynomial.mass (BoxPolynomial.dt (BoxPolynomial.dv denominator))) / delta^2

theorem bound_sizes : vBound < 2^301 ∧ mixedBound < 2^438 := by
  obtain ⟨b,bv,bt,bvt,av,at',avt⟩ := coefficient_masses
  simp only [mixedBound,vBound,tBound,kernelBound,b,bv,bt,bvt,av,at',avt]
  decide +kernel

end QuarticProbe.FiniteBox
