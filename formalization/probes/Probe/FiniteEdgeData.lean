module

public import Probe.ContourEdges
public import LeanCert.Engine.Algebra.QPoly
public import Mathlib.Algebra.Polynomial.CoeffList

/-! Executable rational real/imaginary coefficient arrays for the four
univariate edge prescriptions at m=6 and r=1/4. -/

@[expose] public section

namespace QuarticProbe.FiniteBox

open LeanCert.Engine
open QuarticProbe.PinchedContour

abbrev ComplexPoly := QPoly × QPoly

namespace ComplexPoly

def rational (c : ℚ) : ComplexPoly := (QPoly.constant c, QPoly.zero)
def X : ComplexPoly := (QPoly.X, QPoly.zero)
def I : ComplexPoly := (QPoly.zero, QPoly.constant 1)

def add (p q : ComplexPoly) : ComplexPoly := ((p.1.add q.1).trim,(p.2.add q.2).trim)
def neg (p : ComplexPoly) : ComplexPoly :=
  (((QPoly.constant (-1)).mul p.1).trim,((QPoly.constant (-1)).mul p.2).trim)
def sub (p q : ComplexPoly) : ComplexPoly := add p (neg q)
def mul (p q : ComplexPoly) : ComplexPoly :=
  (((p.1.mul q.1).add ((QPoly.constant (-1)).mul (p.2.mul q.2))).trim,
   ((p.1.mul q.2).add (p.2.mul q.1)).trim)
def pow (p : ComplexPoly) : ℕ → ComplexPoly
  | 0 => rational 1
  | n+1 => mul (pow p n) p

noncomputable def eval (p : ComplexPoly) (x : ℝ) : ℂ :=
  ⟨Polynomial.aeval x p.1.toPoly, Polynomial.aeval x p.2.toPoly⟩

@[simp] theorem eval_rational (q : ℚ) (x : ℝ) : eval (rational q) x = (q : ℂ) := by
  apply Complex.ext <;> simp [eval,rational]

@[simp] theorem eval_X (x : ℝ) : eval X x = (x : ℂ) := by
  apply Complex.ext <;> simp [eval,X]

@[simp] theorem eval_I (x : ℝ) : eval I x = Complex.I := by
  apply Complex.ext <;> simp [eval,I]

@[simp] theorem eval_add (p q : ComplexPoly) (x : ℝ) :
    eval (add p q) x = eval p x + eval q x := by
  apply Complex.ext <;> simp [eval,add,QPoly.toPoly_trim,QPoly.toPoly_add]

@[simp] theorem eval_neg (p : ComplexPoly) (x : ℝ) : eval (neg p) x = -eval p x := by
  apply Complex.ext <;> simp [eval,neg,QPoly.toPoly_trim,QPoly.toPoly_mul]

@[simp] theorem eval_sub (p q : ComplexPoly) (x : ℝ) :
    eval (sub p q) x = eval p x - eval q x := by simp [sub,sub_eq_add_neg]

@[simp] theorem eval_mul (p q : ComplexPoly) (x : ℝ) :
    eval (mul p q) x = eval p x * eval q x := by
  apply Complex.ext <;> simp [eval,mul,QPoly.toPoly_trim,QPoly.toPoly_mul,QPoly.toPoly_add,
    Complex.mul_re,Complex.mul_im,sub_eq_add_neg]

@[simp] theorem eval_pow (p : ComplexPoly) (n : ℕ) (x : ℝ) :
    eval (pow p n) x = eval p x ^ n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => simp [pow,ih,pow_succ]

end ComplexPoly

inductive Datum | denominatorA | denominatorB | numeratorA | numeratorB
deriving DecidableEq

/-- The paper's four independent edge prescriptions before multiplication by t. -/
def source (kind : Datum) (upper : Bool) : ComplexPoly :=
  let line := ComplexPoly.mul ComplexPoly.X ComplexPoly.I
  let w := if upper then
      ComplexPoly.add (ComplexPoly.sub (ComplexPoly.pow ComplexPoly.X 2) (ComplexPoly.rational 1)) line
    else line
  let tangent := if upper then ComplexPoly.add (ComplexPoly.mul (ComplexPoly.rational 2) ComplexPoly.X)
      ComplexPoly.I else ComplexPoly.I
  let quadratic (a b : ℚ) := ComplexPoly.add
    (ComplexPoly.sub (ComplexPoly.pow w 2) (ComplexPoly.mul (ComplexPoly.rational a) w))
    (ComplexPoly.rational b)
  let weighted (a : ℚ) := ComplexPoly.mul (ComplexPoly.mul (ComplexPoly.pow w 12)
    (ComplexPoly.sub (ComplexPoly.mul (ComplexPoly.rational 2) w) (ComplexPoly.rational a))) tangent
  match kind with
  | .denominatorA => quadratic (5/2) (1/4)
  | .denominatorB => quadratic (1/4) (1/16)
  | .numeratorA => weighted (5/2)
  | .numeratorB => weighted (1/4)

noncomputable def edgeDatum (kind : Datum) (upper : Bool) (x : ℝ) : ℂ :=
  let w := if upper then upperEdge x else lowerEdge x
  let tangent := if upper then 2*(x:ℂ) + Complex.I else Complex.I
  match kind with
  | .denominatorA => w^2 - 5/2*w + 1/4
  | .denominatorB => w^2 - 1/4*w + 1/16
  | .numeratorA => w^12 * (2*w - 5/2) * tangent
  | .numeratorB => w^12 * (2*w - 1/4) * tangent

theorem source_correct (kind : Datum) (upper : Bool) (x : ℝ) :
    ComplexPoly.eval (source kind upper) x = edgeDatum kind upper x := by
  cases kind <;> cases upper <;> simp [source,edgeDatum,lowerEdge,upperEdge]

/-- The identical coefficient convention is used by LeanCert and Mathlib. -/
theorem toPoly_eq_ofCoeffList (q : QPoly) :
    q.toPoly = Polynomial.ofCoeffList q.coeffs.toList := by
  unfold QPoly.toPoly
  induction q.coeffs.toList with
  | nil => simp [QPoly.listToPoly]
  | cons a l ih => simp [QPoly.listToPoly,Polynomial.ofCoeffList_cons,ih]

end QuarticProbe.FiniteBox
