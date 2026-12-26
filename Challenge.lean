module

public import Mathlib

/-!
# A quartic lower bound for Hilbert numbers via nested limit cycles

Theorem 1.1 of Lu, Ni and Wu (2 December 2026) appears first in physical
coordinates. One pair of polynomials over ℚ[ε] works for an entire interval
of real ε. The orbit labels survive in the limit on one regular annulus.
The unrestricted Hilbert number counts isolated periodic images, including
nonhyperbolic ones. No upper bound or solution of the finiteness problem is claimed.

The rest specifies the two-edge polynomial family, its parameter choices,
the asymptotic count and the independent three-cycle example of Proposition A.1.
The chart below only changes coordinates. All inputs to the compared statements
are specified here. The deliberate theorem holes belong to this file alone.

The Hilbert16Target definitions are adapted from AscendFoam's
hilbert16-power-lower-bound-lean, revision 45c42d03ac134216ecc9f448831e73edfd129331,
under Apache-2.0. See REUSE.md for attribution and modifications.
-/

@[expose] public noncomputable section

namespace Hilbert16Target

/-- The real phase plane with two coordinates. -/
abbrev Plane := Fin 2 → ℝ

/-- Two spatial polynomials with real coefficients. -/
abbrev PolynomialVectorField := Fin 2 → MvPolynomial (Fin 2) ℝ

/-- The vector obtained by evaluating the two components at a point. -/
def fieldValue (X : PolynomialVectorField) (x : Plane) : Plane :=
  fun i => MvPolynomial.eval x (X i)

/-- The trace of the spatial Jacobian, evaluated at a point. -/
def divergence (X : PolynomialVectorField) (x : Plane) : ℝ :=
  ∑ i : Fin 2, MvPolynomial.eval x (MvPolynomial.pderiv i (X i))

/-- A nonconstant global trajectory with a positive period T. -/
def PeriodicSolution (X : PolynomialVectorField) (γ : ℝ → Plane) (T : ℝ) : Prop :=
  0 < T ∧ Function.Periodic γ T ∧
  (∀ t, HasDerivAt γ (fieldValue X (γ t)) t) ∧ ∃ s t, γ s ≠ γ t

/-- The entire image of a periodic solution, independent of its phase or period choice. -/
def PeriodicOrbit (X : PolynomialVectorField) (O : Set Plane) : Prop :=
  ∃ (γ : ℝ → Plane) (T : ℝ), PeriodicSolution X γ T ∧ Set.range γ = O

/-- Some open neighborhood contains no distinct periodic image in its entirety. -/
def IsolatedOrbit (X : PolynomialVectorField) (O : Set Plane) : Prop :=
  ∃ U : Set Plane, IsOpen U ∧ O ⊆ U ∧
    ∀ O' : Set Plane, PeriodicOrbit X O' → O' ⊆ U → O' = O

/-- An isolated orbit with nonzero divergence integral over a period. Its transverse multiplier differs from one. -/
def HyperbolicLimitCycle (X : PolynomialVectorField) (O : Set Plane) : Prop :=
  IsolatedOrbit X O ∧ ∃ (γ : ℝ → Plane) (T : ℝ),
    PeriodicSolution X γ T ∧ Set.range γ = O ∧
    (∫ t in (0 : ℝ)..T, divergence X (γ t)) ≠ 0

end Hilbert16Target

namespace PlanarDynamics
open Set Bornology

/-- The curves are disjoint. Their unique bounded complementary components contain c and are strictly ordered by inclusion. -/
def OneNest {I X : Type*} [MetricSpace X] (c : X) (K : I → Set X) : Prop :=
  (∀ i j, i ≠ j → Disjoint (K i) (K j)) ∧
  (∀ i, c ∈ connectedComponentIn (K i)ᶜ c ∧ IsBounded (connectedComponentIn (K i)ᶜ c) ∧
    ∀ p ∉ K i, IsBounded (connectedComponentIn (K i)ᶜ p) ↔ p ∈ connectedComponentIn (K i)ᶜ c) ∧
  (∀ i j, i ≠ j → connectedComponentIn (K i)ᶜ c ⊂ connectedComponentIn (K j)ᶜ c ∨
    connectedComponentIn (K j)ᶜ c ⊂ connectedComponentIn (K i)ᶜ c)

end PlanarDynamics

namespace QuarticHilbert.SectionChart
open Set Hilbert16Target
open scoped ContDiff

/-- The open interval of regular energy labels. -/
abbrev RegularEnergy := Ioo (0:ℝ) (1/4)

/-- An open cylinder parametrized by a circle and energy. Each fiber is a periodic orbit on which the smooth energy has nonzero differential. -/
def IsRegularPeriodAnnulus (F : Hilbert16Target.PolynomialVectorField)
    (A : Set Hilbert16Target.Plane) (E : Hilbert16Target.Plane → ℝ) (Γ : ℝ → Set Hilbert16Target.Plane) : Prop :=
  IsOpen A ∧ ContDiff ℝ ∞ E ∧
    (∃ c : (Circle × RegularEnergy) ≃ₜ A, ∀ u, E (c u) = u.2) ∧
    ∀ h ∈ RegularEnergy, Γ h = A ∩ E ⁻¹' {h} ∧ PeriodicOrbit F (Γ h) ∧
      ∀ p ∈ Γ h, fderiv ℝ E p ≠ 0

end QuarticHilbert.SectionChart

namespace StatementAudit
open Set Function Filter QuarticHilbert QuarticHilbert.SectionChart Hilbert16Target
open scoped Topology

/-- A state of the real planar ODE. -/
abbrev State := Fin 2 → ℝ

/-- Two spatial polynomials over ℚ[ε], so all three variables have rational coefficients. -/
abbrev CoefficientFamily := Fin 2 → MvPolynomial (Fin 2) (Polynomial ℚ)

/-- Evaluate ε at a real value while retaining the two spatial variables. -/
def evaluated (P : CoefficientFamily) (ε : ℝ) : PolynomialVectorField :=
  fun j => MvPolynomial.map (Polynomial.eval₂RingHom (algebraMap ℚ ℝ) ε) (P j)

/-- The floor of (D − 6) / 12 in Theorem 1.1. -/
def paperM (D : ℤ) : ℤ := ⌊((D : ℝ) - 6) / 12⌋

/-- The floor of m² / 28 in Theorem 1.1. -/
def paperN (D : ℤ) : ℤ := ⌊((paperM D : ℝ) ^ 2) / 28⌋

/-- An isolated periodic image with an explicit global ODE solution and transverse multiplier exp(∫ div X) different from one. -/
def physicalCycle (X : PolynomialVectorField) (O : Set State) : Prop :=
  (∃ U : Set State, IsOpen U ∧ O ⊆ U ∧
    ∀ K, PeriodicOrbit X K → K ⊆ U → K = O) ∧
  ∃ (γ : ℝ → State) (T : ℝ), 0 < T ∧ (∀ t, γ (t + T) = γ t) ∧
    (∀ t, HasDerivAt γ (fun j => MvPolynomial.eval (γ t) (X j)) t) ∧
    (∃ s t, γ s ≠ γ t) ∧ range γ = O ∧
    Real.exp (∫ t in (0 : ℝ)..T, ∑ j, MvPolynomial.eval (γ t) (MvPolynomial.pderiv j (X j))) ≠ 1

/-- Theorem 1.1. The same interval and family work for all labels. As ε decreases to zero the cycles converge in Hausdorff distance to disjoint regular ovals. Rational specialization preserves rational spatial coefficients. -/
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
        evaluated P (q : ℝ) j = MvPolynomial.map (algebraMap ℚ ℝ) (Q j) := by sorry

/-- All isolated periodic images, with no hyperbolicity or nesting requirement. -/
def allIsolated (F : PolynomialVectorField) : Set (Set State) :=
  {O | PeriodicOrbit F O ∧ IsolatedOrbit F O}

/-- All real planar polynomial fields of total degree at most D. -/
abbrev FieldsAtMost (D : ℕ) := {F : PolynomialVectorField //
  max (F 0).totalDegree (F 1).totalDegree ≤ D}

/-- The unrestricted supremum of orbit counts in the extended naturals is at least the stated quartic count. -/
theorem unrestricted_bound_int (D : ℤ) (hD : 78 ≤ D) :
    ((2 * (paperN D).toNat ^ 2 : ℕ) : ℕ∞) ≤
      ⨆ F : FieldsAtMost D.toNat, (allIsolated F.val).encard := by sorry

end StatementAudit

/-! ## Traces on the two edges and the rational pencil -/

namespace QuarticHilbert
open MvPolynomial

/-- The polynomial ring in two spatial variables over R. -/
abbrev Plane (R : Type*) [CommRing R] := MvPolynomial (Fin 2) R

variable {R : Type*} [CommRing R]

/-- Restrict to the graph y = xᵐ + side. -/
noncomputable def edgeTrace (m : ℕ) (side : R) : Plane R →+* Polynomial R :=
  eval₂Hom Polynomial.C fun i =>
    if i = 0 then Polynomial.X else Polynomial.X ^ m + Polynomial.C side

/-- The sheared coordinate v = y − xᵐ. -/
noncomputable def transverse (m : ℕ) : Plane R := X 1 - X 0 ^ m

/-- Replace the quotient and remainder of each exponent by powers of y − side and x respectively. -/
noncomputable def edgeLift (m : ℕ) (side : R) (p : Polynomial R) : Plane R :=
  ∑ q ∈ Finset.range (p.natDegree + 1),
    C (p.coeff q) * (X 0 ^ (q % m) * (X 1 - C side) ^ (q / m))

/-- Interpolate the prescribed lower and upper traces with weights 1 − v and v. -/
noncomputable def twoEdgeLift (m : ℕ) (lower upper : Polynomial R) : Plane R :=
  (1 - transverse m) * edgeLift m 0 lower + transverse m * edgeLift m 1 upper

/-- The single lift realizes the requested graph trace. -/
theorem trace_edgeLift (m : ℕ) (side : R) (p : Polynomial R) :
    edgeTrace m side (edgeLift m side p) = p := by sorry

/-- The joint lift restricts to the prescribed polynomial on the lower edge. -/
theorem trace_twoEdgeLift_lower (m : ℕ) (lower upper : Polynomial R) :
    edgeTrace m 0 (twoEdgeLift m lower upper) = lower := by sorry

/-- The joint lift restricts to the prescribed polynomial on the upper edge. -/
theorem trace_twoEdgeLift_upper (m : ℕ) (lower upper : Polynomial R) :
    edgeTrace m 1 (twoEdgeLift m lower upper) = upper := by sorry

section
variable [Nontrivial R]

/-- Degree at most m² on a single edge costs at most 2m in the plane for m positive. -/
theorem totalDegree_edgeLift {m : ℕ} (hm : 0 < m) (side : R) (p : Polynomial R)
    (hp : p.natDegree ≤ m * m) : (edgeLift m side p).totalDegree ≤ 2 * m := by sorry

/-- Two independent traces cost at most 3m in the plane. -/
theorem totalDegree_twoEdgeLift {m : ℕ} (hm : 0 < m) (lower upper : Polynomial R)
    (hl : lower.natDegree ≤ m * m) (hu : upper.natDegree ≤ m * m) :
    (twoEdgeLift m lower upper).totalDegree ≤ 3 * m := by sorry

/-- Lemma 2.1. Lifting both coefficients separately works for every value of the affine parameter. -/
theorem exists_affine_twoEdgeLift {m : ℕ} (hm : 0 < m)
    (a₀ a₁ b₀ b₁ : Polynomial R)
    (ha₀ : a₀.natDegree ≤ m * m) (ha₁ : a₁.natDegree ≤ m * m)
    (hb₀ : b₀.natDegree ≤ m * m) (hb₁ : b₁.natDegree ≤ m * m) :
    ∃ A B : Plane R, A.totalDegree ≤ 3 * m ∧ B.totalDegree ≤ 3 * m ∧
      ∀ t : R, (A + C t * B).totalDegree ≤ 3 * m ∧
        edgeTrace m 0 (A + C t * B) = a₀ + Polynomial.C t * b₀ ∧
        edgeTrace m 1 (A + C t * B) = a₁ + Polynomial.C t * b₁ := by sorry

end

/-- Strict input degree below m² improves the single-edge bound to 2m − 2. -/
theorem totalDegree_edgeLift_strict [Nontrivial R] {m : ℕ} (hm : 0 < m) (side : R)
    (p : Polynomial R) (hp : p.natDegree < m*m) : (edgeLift m side p).totalDegree ≤ 2*m-2 := by sorry

/-- Strict input degree improves the joint bound to 3m − 2. -/
theorem totalDegree_twoEdgeLift_strict [Nontrivial R] {m : ℕ} (hm : 0 < m)
    (p q : Polynomial R) (hp : p.natDegree < m*m) (hq : q.natDegree < m*m) :
    (twoEdgeLift m p q).totalDegree ≤ 3*m-2 := by sorry

end QuarticHilbert

namespace QuarticHilbert.Pencil

/-- The quadratic algebra ℚ[i] with i² = −1. -/
abbrev Gaussian := QuadraticAlgebra ℚ (-1) 0

/-- Univariate polynomials in the pencil variable over the Gaussian rationals. -/
abbrev UP := Polynomial Gaussian

/-- The generator i of the quadratic algebra. -/
def imaginaryUnit : Gaussian := QuadraticAlgebra.omega

/-- The root scale τ^(n−k) in zero-based indexing. -/
def scale (n : ℕ) (τ : ℚ) (k : Fin n) : Gaussian :=
  algebraMap ℚ Gaussian (τ ^ (n - k.val))

/-- Product of the n quadratics with scaled linear coefficient α and constant coefficient β. -/
def factors (n : ℕ) (τ α β : ℚ) : UP :=
  ∏ k : Fin n, (Polynomial.X^2 - Polynomial.C (algebraMap ℚ Gaussian α * scale n τ k) * Polynomial.X
    + Polynomial.C (algebraMap ℚ Gaussian β * (scale n τ k)^2))

/-- The vertical contour edge w = ix. -/
def lowerArg : UP := Polynomial.C imaginaryUnit * Polynomial.X

/-- The parabolic contour edge w = x² − 1 + ix. -/
def upperArg : UP := Polynomial.X^2 - 1 + lowerArg

/-- The numerator w^(12n) p′(w) w′ along a parametrized edge. -/
def weighted (n : ℕ) (p w : UP) : UP := w^(12*n) * p.derivative.comp w * w.derivative

/-- A pair of spatial polynomials giving the constant and subtracted linear coefficient. -/
structure AffineLift where
  constant : Plane Gaussian
  slope : Plane Gaussian

/-- Substitute a spatial polynomial for the affine input. -/
def AffineLift.atInput (data : AffineLift) (t : Plane Gaussian) : Plane Gaussian :=
  data.constant - t * data.slope

/-- Lift the two edge traces of each coefficient of the pencil. -/
def liftEdges (m n : ℕ) (τ : ℚ) (edge : UP → UP → UP) : AffineLift :=
  let lift (p : UP) := twoEdgeLift m (edge p lowerArg) (edge p upperArg)
  ⟨lift (factors n τ 10 4), lift (factors n τ 1 1)⟩

/-- The lifted denominator before substituting the energy. -/
def polynomialLift (m n : ℕ) (τ : ℚ) := liftEdges m n τ Polynomial.comp

/-- The lifted weighted derivative numerator before substituting the energy. -/
def numeratorLift (m n : ℕ) (τ : ℚ) := liftEdges m n τ (weighted n)

end QuarticHilbert.Pencil

/-! ## The field and its degree -/

namespace QuarticHilbert.Field
open MvPolynomial Pencil
variable {R : Type*} [CommRing R]

/-- The polynomial Hamiltonian H = (1 − x²)v(1 − v). -/
def energyPoly (m : ℕ) : Plane R :=
  (1-X 0^2) * transverse m * (1-transverse m)

/-- The first Hamiltonian component H_y. -/
def hamiltonianX (m : ℕ) : Plane R := (1-X 0^2) * (1-C 2 * transverse m)

/-- The second Hamiltonian component −H_x, including the derivative of the shear. -/
def hamiltonianY (m : ℕ) : Plane R :=
  C (m : R) * X 0^(m-1) * hamiltonianX m +
    C 2 * X 0 * transverse m * (1-transverse m)

/-- Apply a rational coordinate projection to each Gaussian coefficient. -/
def component (f : Gaussian → ℚ) (p : Plane Gaussian) : Plane ℚ :=
  ∑ d ∈ p.support, monomial d (f (p.coeff d))

/-- The energy H divided by the fixed scale σ. -/
def energyInput (m : ℕ) (σ : ℚ) : Plane Gaussian :=
  C (algebraMap ℚ Gaussian σ⁻¹) * energyPoly m

/-- The denominator at the physical input H/σ. -/
def physicalPencil (m n : ℕ) (τ σ : ℚ) : Plane Gaussian :=
  (polynomialLift m n τ).atInput (energyInput m σ)

/-- The weighted numerator at the physical input H/σ. -/
def physicalNumerator (m n : ℕ) (τ σ : ℚ) : Plane Gaussian :=
  (numeratorLift m n τ).atInput (energyInput m σ)

/-- The squared modulus of the denominator plus δ². -/
def speedPoly (m n : ℕ) (τ σ δ : ℚ) : Plane ℚ :=
  let p := physicalPencil m n τ σ
  (component QuadraticAlgebra.re p)^2 + (component QuadraticAlgebra.im p)^2 + C (δ^2)

/-- The imaginary part of the numerator times the conjugate denominator. -/
def perturbationPoly (m n : ℕ) (τ σ : ℚ) : Plane ℚ :=
  let p := physicalPencil m n τ σ
  let b := physicalNumerator m n τ σ
  component QuadraticAlgebra.im b * component QuadraticAlgebra.re p -
    component QuadraticAlgebra.re b * component QuadraticAlgebra.im p

/-- Substitute y + c for the second spatial variable. -/
def translateY (c : R) : Plane R →+* Plane R :=
  eval₂Hom C (fun i => if i = 0 then X 0 else X 1 + C c)

/-- Natural division giving the lift degree m. -/
def liftDegree (D : ℕ) := (D-6)/12

/-- The number n of separated windows. -/
def windowCount (D : ℕ) := (liftDegree D * liftDegree D)/28

/-- The two unperturbed components and the first-order vertical perturbation. -/
structure FieldParts where
  horizontal : Plane ℚ
  vertical : Plane ℚ
  rate : Plane ℚ

/-- The three rational spatial polynomials after translating the center. -/
def fieldParts (m n : ℕ) (τ σ δ shift : ℚ) : FieldParts :=
  let S := speedPoly m n τ σ δ
  ⟨translateY shift (S * hamiltonianX m), translateY shift (S * hamiltonianY m),
    translateY shift (perturbationPoly m n τ σ)⟩

/-- Equation for the field over ℚ[ε], with the degree-D term −ε²xᴰ in its second component. -/
def rationalFamily (m n D : ℕ) (τ σ δ shift : ℚ) :
    Plane (Polynomial ℚ) × Plane (Polynomial ℚ) :=
  let L := fieldParts m n τ σ δ shift
  (map Polynomial.C L.horizontal,
    map Polynomial.C L.vertical + C Polynomial.X * map Polynomial.C L.rate +
      C (-(Polynomial.X^2)) * X 0^D)

/-- Evaluate the polynomial coefficients at a real ε. -/
def specialize (ε : ℝ) : Plane (Polynomial ℚ) →+* Plane ℝ :=
  map (Polynomial.eval₂RingHom (algebraMap ℚ ℝ) ε)

/-- Embed rational spatial coefficients into the reals. -/
def realCoefficients : Plane ℚ →+* Plane ℝ := map (algebraMap ℚ ℝ)

/-- Every nonzero ε gives degree exactly D. The homogeneous part of that degree is (0, −ε²xᴰ). -/
theorem exact_degree_family {D : ℕ} (hD : 78 ≤ D) (τ σ δ shift : ℚ) (ε : ℝ) (he : ε ≠ 0) :
    let p := rationalFamily (liftDegree D) (windowCount D) D τ σ δ shift
    let A := specialize ε p.1
    let B := specialize ε p.2
    max A.totalDegree B.totalDegree = D ∧ homogeneousComponent D A = 0 ∧
      homogeneousComponent D B = C (-(ε^2)) * X 0^D := by sorry

/-- The strict input bound limits the two unperturbed parts to degree 12m + 1 and the rate to 10m. -/
theorem low_degree_parts_strict {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hbudget : 28*n ≤ m*m)
    (τ σ δ shift : ℚ) :
    let L := fieldParts m n τ σ δ shift
    L.horizontal.totalDegree ≤ 12*m+1 ∧ L.vertical.totalDegree ≤ 12*m+1 ∧
      L.rate.totalDegree ≤ 10*m := by sorry

end QuarticHilbert.Field

/-! ## Ovals and the translated annulus -/

namespace QuarticHilbert.Oval
open Real Set Function
open scoped Real

/-- Real ordered pairs before the vertical translation. -/
abbrev Point := ℝ × ℝ

/-- The map from (x,v) to (x,xᵐ+v). -/
def shear (m : ℕ) (p : Point) : Point := (p.1, p.1 ^ m + p.2)

/-- Recover (x,v) from (x,y). -/
def unshear (m : ℕ) (p : Point) : Point := (p.1, p.2 - p.1 ^ m)

/-- The Hamiltonian in rectangle coordinates. -/
def boxEnergy (p : Point) : ℝ := (1 - p.1 ^ 2) * p.2 * (1 - p.2)

/-- The spatial Hamiltonian before translating the center. -/
def energy (m : ℕ) (p : Point) : ℝ := boxEnergy (unshear m p)

/-- The open rectangle −1 < x < 1, 0 < v < 1. -/
def box : Set Point := {p | p.1 ^ 2 < 1 ∧ 0 < p.2 ∧ p.2 < 1}

/-- Recover the rectangle coordinates from the open unit disk. -/
def fromDisk (p : Point) : Point := (p.1, (1 + p.2 / Real.sqrt (1 - p.1 ^ 2)) / 2)

/-- The disk radius at energy h. -/
def radius (h : ℝ) : ℝ := Real.sqrt (1 - 4 * h)

/-- The energy-h level in the sheared open rectangle. -/
def physicalOval (m : ℕ) (h : ℝ) : Set Point := {p | unshear m p ∈ box ∧ energy m p = h}

/-- The sheared rectangle with its central maximum removed. -/
def physicalAnnulus (m : ℕ) : Set Point := {p | unshear m p ∈ box ∧ energy m p < 1 / 4}

/-- A circle starting on the negative vertical axis and moving counterclockwise. -/
def diskAngle (r θ : ℝ) : Point := (r * sin θ, -r * cos θ)

/-- The corresponding angular parametrization in physical coordinates. -/
def physicalAngle (m : ℕ) (r θ : ℝ) : Point := shear m (fromDisk (diskAngle r θ))

/-- Integrate K dx along a regular oval, with dx = r cos(θ) dθ. -/
def angularIntegral (m : ℕ) (h : ℝ) (K : Point → ℝ) : ℝ :=
  ∫ θ in 0..2*π, K (physicalAngle m (radius h) θ) * (radius h * cos θ)

end QuarticHilbert.Oval

namespace QuarticHilbert.Field
open MvPolynomial

/-- Write an ordered pair as a function of the two coordinate indices. -/
def coordinates (z : Oval.Point) (i : Fin 2) : ℝ := if i = 0 then z.1 else z.2

/-- Evaluate a rational spatial polynomial on a real ordered pair. -/
def atPoint (z : Oval.Point) : Plane ℚ →+* ℝ := eval₂Hom (algebraMap ℚ ℝ) (coordinates z)

end QuarticHilbert.Field

namespace QuarticHilbert.SectionChart
open Oval Set Function Hilbert16Target
open scoped ContDiff

/-- Send the center down by the indicated rational shift. -/
def phaseForward (shift : ℚ) (p : Point) : Hilbert16Target.Plane := Field.coordinates (p.1, p.2-shift)

/-- Undo the vertical translation. -/
def phaseBackward (shift : ℚ) (z : Hilbert16Target.Plane) : Point := (z 0, z 1+shift)

/-- Smoothness of the coordinate map used to define the homeomorphism. -/
theorem smooth_phaseForward (shift : ℚ) : ContDiff ℝ ∞ (phaseForward shift) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · simpa [phaseForward, Field.coordinates] using
      (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Point → ℝ))
  · simpa [phaseForward, Field.coordinates] using
      (contDiff_snd.sub contDiff_const : ContDiff ℝ ∞ (fun p : Point => p.2-(shift:ℝ)))

/-- Smoothness of the inverse coordinate map. -/
theorem smooth_phaseBackward (shift : ℚ) : ContDiff ℝ ∞ (phaseBackward shift) :=
  (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).prodMk
    ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).add contDiff_const)

/-- The translation as a homeomorphism of real planes. -/
def phaseChart (shift : ℚ) : Point ≃ₜ Hilbert16Target.Plane where
  toFun := phaseForward shift
  invFun := phaseBackward shift
  left_inv p := by simp [phaseForward, phaseBackward, Field.coordinates]
  right_inv z := by ext i; fin_cases i <;> simp [phaseForward, phaseBackward, Field.coordinates]
  continuous_toFun := (smooth_phaseForward shift).continuous
  continuous_invFun := (smooth_phaseBackward shift).continuous

/-- The two specialized components of the translated field, indexed by Fin 2. -/
def realizedField (m n D : ℕ) (τ σ δ shift : ℚ) (ε : ℝ) : PolynomialVectorField :=
  let f := Field.rationalFamily m n D τ σ δ shift
  fun i => if i = 0 then Field.specialize ε f.1 else Field.specialize ε f.2

/-- The common annulus in translated coordinates. -/
def translatedAnnulus (m : ℕ) (shift : ℚ) : Set Hilbert16Target.Plane :=
  phaseChart shift '' physicalAnnulus m

/-- The energy pulled back under the inverse translation. -/
def translatedEnergy (m : ℕ) (shift : ℚ) (p : Hilbert16Target.Plane) := energy m ((phaseChart shift).symm p)

/-- The translated unperturbed oval at energy h. -/
def referenceOval (m : ℕ) (shift : ℚ) (h : ℝ) : Set Hilbert16Target.Plane :=
  phaseChart shift '' physicalOval m h

end QuarticHilbert.SectionChart

namespace QuarticProbe

/-- The property holds for every positive rational smaller than some positive real threshold. -/
def ForSmallRational (P : ℚ → Prop) : Prop := ∃ r : ℝ, 0 < r ∧ ∀ q : ℚ, 0 < q → (q:ℝ) < r → P q

end QuarticProbe

/-! ## Explicit witnesses for Theorem 1.1 and the growth of the count -/

namespace QuarticHilbert
open SectionChart PlanarDynamics Oval Set Filter Function
open scoped Topology
open Hilbert16Target (HyperbolicLimitCycle PeriodicOrbit PolynomialVectorField IsolatedOrbit)

/-- One fixed family centered by a shift of 1/2. All N selected hyperbolic cycles coexist, nest around zero, and tend to distinct fibers of one regular annulus. -/
def FamilyConclusion (D m n : ℕ) (τ σ δ : ℚ) (N : ℕ) : Prop :=
  let shift : ℚ := 1/2
  let F := realizedField m n D τ σ δ shift
  let Γ := referenceOval m shift
  IsRegularPeriodAnnulus (F 0) (translatedAnnulus m shift) (translatedEnergy m shift) Γ ∧
    ∃ (ε₀ : ℝ) (h : Fin N → ℝ) (O : ℝ → Fin N → Set Hilbert16Target.Plane), 0 < ε₀ ∧
      Injective h ∧ (∀ i, h i ∈ RegularEnergy) ∧
      (∀ i j, i ≠ j → Disjoint (Γ (h i)) (Γ (h j))) ∧
      (∀ i, Tendsto (fun ε => Metric.hausdorffDist (O ε i) (Γ (h i))) (𝓝[>] 0) (𝓝 0)) ∧
      ∀ ε ∈ Ioo 0 ε₀, max ((F ε) 0).totalDegree ((F ε) 1).totalDegree = D ∧
        Injective (O ε) ∧ OneNest 0 (O ε) ∧ ∀ i, HyperbolicLimitCycle (F ε) (O ε i)

/-- A single field of degree at most D has at least k distinct isolated periodic images. -/
def Achievable (D k : ℕ) : Prop :=
  ∃ (F : PolynomialVectorField) (O : Fin k → Set Hilbert16Target.Plane),
    max (F 0).totalDegree (F 1).totalDegree ≤ D ∧ Injective O ∧
    ∀ i, PeriodicOrbit F (O i) ∧ IsolatedOrbit F (O i)

/-- The supremum of achievable finite counts, allowing infinity. -/
def hilbertNumber (D : ℕ) : ℕ∞ := ⨆ k : {j : ℕ // Achievable D j}, (k.val : ℕ∞)

/-- Specialization at every rational ε yields rational coefficients. -/
theorem realizedField_rational (m n D : ℕ) (τ σ δ shift ε : ℚ) :
    ∃ Q : Fin 2 → QuarticHilbert.Plane ℚ, ∀ i,
      realizedField m n D τ σ δ shift ε i = Field.realCoefficients (Q i) := by sorry

namespace Field
open Asymptotics Real

/-- The lower bound N(D) = 2n². -/
def guaranteedCount (D : ℕ) : ℕ := 2 * windowCount D ^ 2

/-- The leading term overestimates the count by at most D³ for D ≥ 78. -/
theorem count_quartic_error {D : ℕ} (hD : 78 ≤ D) :
    0 ≤ (D:ℝ)^4/8128512 - (guaranteedCount D:ℝ) ∧
      (D:ℝ)^4/8128512 - (guaranteedCount D:ℝ) ≤ (D:ℝ)^3 := by sorry

/-- The count has quartic leading coefficient 1/8128512 and cubic error. -/
theorem count_quartic_asymptotic :
    (fun D : ℕ => (guaranteedCount D:ℝ) - (D:ℝ)^4/8128512) =O[atTop] (fun D : ℕ => (D:ℝ)^3) := by sorry

/-- The count divided by D³ log D tends to positive infinity. -/
theorem count_div_cubic_log_tendsto : Tendsto
    (fun D : ℕ => (guaranteedCount D:ℝ)/((D:ℝ)^3*Real.log D)) atTop atTop := by sorry

/-- Eventually the count exceeds the cubic formula compared in Section 1. -/
theorem eventually_gt_cubic_count :
    ∀ᶠ D : ℕ in atTop, 2*((D+1)/20)^3 < guaranteedCount D := by sorry

/-- The exact comparisons at D = 78 and D = 10000 in Section 1. -/
theorem printed_counts :
    liftDegree 78 = 6 ∧ windowCount 78 = 1 ∧ guaranteedCount 78 = 2 ∧
    2*((78+1)/20)^3 = (54:ℕ) ∧ liftDegree 10000 = 832 ∧ windowCount 10000 = 24722 ∧
    guaranteedCount 10000 = 1222354568 ∧ 2*((10000+1)/20)^3 = (250000000:ℕ) := by sorry

end Field

/-- Choose τ, δ and σ successively in small positive rational intervals. The final ε still ranges over the reals. -/
theorem quartic_hilbert_small_rational (D : ℕ) (hD : 78 ≤ D) :
    QuarticProbe.ForSmallRational (fun τ => τ < 1 ∧ QuarticProbe.ForSmallRational (fun δ =>
      QuarticProbe.ForSmallRational (fun σ => FamilyConclusion D (Field.liftDegree D)
        (Field.windowCount D) τ σ δ (Field.guaranteedCount D)))) := by sorry

/-- Natural-degree form with positive rational parameters fixed before the real perturbation. -/
theorem quartic_hilbert_main (D : ℕ) (hD : 78 ≤ D) :
    ∃ τ δ σ : ℚ, 0 < τ ∧ τ < 1 ∧ 0 < δ ∧ 0 < σ ∧
      FamilyConclusion D (Field.liftDegree D) (Field.windowCount D) τ σ δ (Field.guaranteedCount D) := by sorry

/-- Positive powers of one half, allowing exponent zero, suffice for the three auxiliary choices. -/
theorem quartic_hilbert_dyadic (D : ℕ) (hD : 78 ≤ D) :
    ∃ a b c : ℕ, FamilyConclusion D (Field.liftDegree D) (Field.windowCount D)
      ((1/2:ℚ)^a) ((1/2:ℚ)^c) ((1/2:ℚ)^b) (Field.guaranteedCount D) := by sorry

/-- The same explicit family with integer degree and Euclidean division for both floors. -/
theorem quartic_hilbert_main_int (D : ℤ) (hD : 78 ≤ D) :
    let m := (D-6)/12
    let n := (m*m)/28
    ∃ τ δ σ : ℚ, 0 < τ ∧ τ < 1 ∧ 0 < δ ∧ 0 < σ ∧
      FamilyConclusion D.toNat m.toNat n.toNat τ σ δ (2*n.toNat^2) := by sorry

/-- The supremum over achievable finite counts dominates N(D). -/
theorem hilbertNumber_quartic_lower_bound (D : ℕ) (hD : 78 ≤ D) :
    (Field.guaranteedCount D : ℕ∞) ≤ hilbertNumber D := by sorry

end QuarticHilbert

namespace StatementAudit
open QuarticHilbert

/-- Taking the supremum of finite attainable counts gives the same number as taking the supremum of all orbit cardinalities in ℕ∞. -/
theorem hilbert_eq_unrestricted_sup (D : ℕ) :
    hilbertNumber D = ⨆ F : FieldsAtMost D, (allIsolated F.val).encard := by sorry

end StatementAudit

/-! ## Proposition A.1 at degree 78 -/

namespace QuarticProbe.FiniteTrace

/-- One interior zero with nonzero derivative and no other zero in the closed interval. -/
def UniqueSimpleZero (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ x ∈ Set.Ioo a b, f x = 0 ∧ deriv f x ≠ 0 ∧
    ∀ y ∈ Set.Icc a b, f y = 0 → y = x

namespace Dyadic

/-- Fixed regularization parameter 2⁻⁶⁴. -/
def delta : ℚ := (1/2)^64

/-- Fixed energy scale 2⁻²⁰⁴⁸. -/
def sigma : ℚ := (1/2)^2048

end Dyadic
end QuarticProbe.FiniteTrace

namespace QuarticProbe.FiniteBox
open QuarticHilbert.Oval FiniteTrace.Dyadic QuarticHilbert.Field

/-- The actual first variation ∮ (R/S) dx at energy h in the specified m = 6, n = 1, τ = 1/4 family. -/
def physicalMoment (h : ℝ) : ℝ := angularIntegral 6 h (fun p =>
  atPoint p (perturbationPoly 6 1 (1/4) sigma) / atPoint p (speedPoly 6 1 (1/4) sigma delta))

end QuarticProbe.FiniteBox

namespace QuarticHilbert.FiniteAppendix
open QuarticProbe.FiniteBox QuarticProbe.FiniteTrace QuarticProbe.FiniteTrace.Dyadic

/-- Proposition A.1. Each bracket contains one simple zero of the physical moment at energy σt. The same fixed degree-78 family yields at least three simultaneous nested hyperbolic cycles. -/
theorem degree78_physical :
    let M := fun t => physicalMoment ((sigma:ℝ)*t)
    (UniqueSimpleZero M 6 (49/8) ∧ UniqueSimpleZero M (27/4) (55/8) ∧
      UniqueSimpleZero M (67/8) (17/2)) ∧ FamilyConclusion 78 6 1 (1/4) sigma delta 3 := by sorry

end QuarticHilbert.FiniteAppendix
