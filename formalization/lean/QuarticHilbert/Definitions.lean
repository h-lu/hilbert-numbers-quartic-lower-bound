module

public import Mathlib

/-!
# Definitions used in the proof of the quartic bound

These are the original definitions and the two original smoothness proofs
needed for the change of coordinates. Keeping the definitions together lets
Lean share the same auxiliary proofs for numerals, casts and instances.
The proof modules import this file. It contains no comparison targets.

The initial Hilbert16Target declarations come from Hilbert16/Target.lean
in AscendFoam/hilbert16-power-lower-bound-lean at
45c42d03ac134216ecc9f448831e73edfd129331. They have been moved and annotated.
The Apache-2.0 text is in formalization/companion/LICENSE.upstream.
See REUSE.md and records/relocations.json for all source locations.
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

/-- For a planar periodic orbit the transverse multiplier is the exponential
of the divergence integral over the period. -/
def HyperbolicLimitCycle (X : PolynomialVectorField) (O : Set Plane) : Prop :=
  IsolatedOrbit X O ∧ ∃ (γ : ℝ → Plane) (T : ℝ),
    PeriodicSolution X γ T ∧ Set.range γ = O ∧
    (∫ t in (0 : ℝ)..T, divergence X (γ t)) ≠ 0

end Hilbert16Target

namespace PlanarDynamics
open Set Bornology

/-- Every member encloses the same point. The component containing that point
is its unique bounded complementary component, and these components form a
strict nest. Disjointness is required of the actual sets themselves. -/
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

/-- One open annulus homeomorphic to the circle times the entire energy
interval. A single smooth energy labels its fibers, which are all regular
periodic orbits of the zero-parameter vector field. -/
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

/-- A global time-parametrized orbit in this field and the ordinary positive
Floquet multiplier different from one. The competitors include all periodic orbits. -/
def physicalCycle (X : PolynomialVectorField) (O : Set State) : Prop :=
  (∃ U : Set State, IsOpen U ∧ O ⊆ U ∧
    ∀ K, PeriodicOrbit X K → K ⊆ U → K = O) ∧
  ∃ (γ : ℝ → State) (T : ℝ), 0 < T ∧ (∀ t, γ (t + T) = γ t) ∧
    (∀ t, HasDerivAt γ (fun j => MvPolynomial.eval (γ t) (X j)) t) ∧
    (∃ s t, γ s ≠ γ t) ∧ range γ = O ∧
    Real.exp (∫ t in (0 : ℝ)..T, ∑ j, MvPolynomial.eval (γ t) (MvPolynomial.pderiv j (X j))) ≠ 1

/-- All real planar polynomial fields of total degree at most D. -/
abbrev FieldsAtMost (D : ℕ) := {F : PolynomialVectorField //
  max (F 0).totalDegree (F 1).totalDegree ≤ D}

end StatementAudit

/-! ## Traces on the two edges and the rational pencil -/

namespace QuarticHilbert
open MvPolynomial

/-- The polynomial ring in two spatial variables over R. -/
abbrev Plane (R : Type*) [CommRing R] := MvPolynomial (Fin 2) R

variable {R : Type*} [CommRing R]

/-- Restriction to the graph of the polynomial x ↦ x^m + side. -/
noncomputable def edgeTrace (m : ℕ) (side : R) : Plane R →+* Polynomial R :=
  eval₂Hom Polynomial.C fun i =>
    if i = 0 then Polynomial.X else Polynomial.X ^ m + Polynomial.C side

/-- The box coordinate v in the physical plane. -/
noncomputable def transverse (m : ℕ) : Plane R := X 1 - X 0 ^ m

/-- Replace the quotient and remainder of each exponent by powers of y − side and x respectively. -/
noncomputable def edgeLift (m : ℕ) (side : R) (p : Polynomial R) : Plane R :=
  ∑ q ∈ Finset.range (p.natDegree + 1),
    C (p.coeff q) * (X 0 ^ (q % m) * (X 1 - C side) ^ (q / m))

/-- Interpolate the prescribed lower and upper traces with weights 1 − v and v. -/
noncomputable def twoEdgeLift (m : ℕ) (lower upper : Polynomial R) : Plane R :=
  (1 - transverse m) * edgeLift m 0 lower + transverse m * edgeLift m 1 upper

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

/-- Each factor is w² − αr w + βr². Index zero has scale τⁿ. -/
def factors (n : ℕ) (τ α β : ℚ) : UP :=
  ∏ k : Fin n, (Polynomial.X^2 - Polynomial.C (algebraMap ℚ Gaussian α * scale n τ k) * Polynomial.X
    + Polynomial.C (algebraMap ℚ Gaussian β * (scale n τ k)^2))

/-- The vertical contour edge w = ix. -/
def lowerArg : UP := Polynomial.C imaginaryUnit * Polynomial.X

/-- The parabolic contour edge w = x² − 1 + ix. -/
def upperArg : UP := Polynomial.X^2 - 1 + lowerArg

/-- Weighted logarithmic-derivative numerator along a parametrized polynomial edge. -/
def weighted (n : ℕ) (p w : UP) : UP := w^(12*n) * p.derivative.comp w * w.derivative

/-- A pair of spatial polynomials giving the constant and subtracted linear coefficient. -/
structure AffineLift where
  constant : Plane Gaussian
  slope : Plane Gaussian

/-- Substitute a spatial polynomial for the affine input. -/
def AffineLift.atInput (data : AffineLift) (t : Plane Gaussian) : Plane Gaussian :=
  data.constant - t * data.slope

/-- Constant and subtracted slope coefficients at independent input. -/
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

/-- Extract a rational coordinate from each Gaussian coefficient. -/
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

/-- Substitute y+c for y, fixing the first coordinate. -/
def translateY (c : R) : Plane R →+* Plane R :=
  eval₂Hom C (fun i => if i = 0 then X 0 else X 1 + C c)

/-- The three lower-degree pieces of the translated vector field. -/
structure FieldParts where
  horizontal : Plane ℚ
  vertical : Plane ℚ
  rate : Plane ℚ

/-- The three rational spatial polynomials after translating the center. -/
def fieldParts (m n : ℕ) (τ σ δ shift : ℚ) : FieldParts :=
  let S := speedPoly m n τ σ δ
  ⟨translateY shift (S * hamiltonianX m), translateY shift (S * hamiltonianY m),
    translateY shift (perturbationPoly m n τ σ)⟩

/-- The single family over ℚ[ε], before any real specialization. Shift zero
is the original field; shift 1/2 puts its center at the origin. -/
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

/-- Euclidean radius of the energy circle. -/
def radius (h : ℝ) : ℝ := Real.sqrt (1 - 4 * h)

/-- The physical regular fiber and its open superlevel domain inside the sheared box. -/
def physicalOval (m : ℕ) (h : ℝ) : Set Point := {p | unshear m p ∈ box ∧ energy m p = h}

/-- The regular region of the polynomial energy, in the sheared physical box. -/
def physicalAnnulus (m : ℕ) : Set Point := {p | unshear m p ∈ box ∧ energy m p < 1 / 4}

/-- A circle traversed counterclockwise, starting on the negative vertical ray. -/
def diskAngle (r θ : ℝ) : Point := (r * sin θ, -r * cos θ)

/-- The corresponding angular parametrization in physical coordinates. -/
def physicalAngle (m : ℕ) (r θ : ℝ) : Point := shear m (fromDisk (diskAngle r θ))

/-- Integral of K dx around the positively oriented physical oval in angle. -/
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

/-- The ambient coordinates after translating the origin vertically. -/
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

/-- The ambient homeomorphism transfers cycle images and complementary components. -/
def phaseChart (shift : ℚ) : Point ≃ₜ Hilbert16Target.Plane where
  toFun := phaseForward shift
  invFun := phaseBackward shift
  left_inv p := by simp [phaseForward, phaseBackward, Field.coordinates]
  right_inv z := by ext i; fin_cases i <;> simp [phaseForward, phaseBackward, Field.coordinates]
  continuous_toFun := (smooth_phaseForward shift).continuous
  continuous_invFun := (smooth_phaseBackward shift).continuous

/-- The exact specialization as a polynomial vector field in the companion API. -/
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

/-! ## Explicit witnesses for Theorem 1.1 and the growth of the count -/

namespace QuarticHilbert
open SectionChart PlanarDynamics Oval Set Filter Function
open scoped Topology
open Hilbert16Target (HyperbolicLimitCycle PeriodicOrbit PolynomialVectorField IsolatedOrbit)

/-- The main conclusion for one *specified* rational family and a finite
selection of cycles. The rational family is defined before ε is specialized
to an arbitrary real value. -/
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

/-- At least k distinct isolated periodic orbit images for a single field
of spatial degree at most D. -/
def Achievable (D k : ℕ) : Prop :=
  ∃ (F : PolynomialVectorField) (O : Fin k → Set Hilbert16Target.Plane),
    max (F 0).totalDegree (F 1).totalDegree ≤ D ∧ Injective O ∧
    ∀ i, PeriodicOrbit F (O i) ∧ IsolatedOrbit F (O i)

end QuarticHilbert
