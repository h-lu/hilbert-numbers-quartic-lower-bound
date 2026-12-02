import FamilyConclusion
import QuarticHilbert.RationalSpecialization

/-! The supremum formulation of the Hilbert number, allowing infinitely
many achievable finite counts. -/

noncomputable section
namespace QuarticHilbert

open Set Function SectionChart Hilbert16Target

/-- At least k distinct isolated periodic orbit images for a single field
of spatial degree at most D. -/
def Achievable (D k : ℕ) : Prop :=
  ∃ (F : PolynomialVectorField) (O : Fin k → Set Hilbert16Target.Plane),
    max (F 0).totalDegree (F 1).totalDegree ≤ D ∧ Injective O ∧
    ∀ i, PeriodicOrbit F (O i) ∧ IsolatedOrbit F (O i)

def hilbertNumber (D : ℕ) : ℕ∞ := ⨆ k : {j : ℕ // Achievable D j}, (k.val : ℕ∞)

theorem le_hilbertNumber {k D : ℕ} (h : Achievable D k) : (k : ℕ∞) ≤ hilbertNumber D :=
  le_iSup_of_le (⟨k,h⟩ : {j : ℕ // Achievable D j}) le_rfl

/-- Rational specializations of the constructed real vector field have
rational spatial coefficients, with one family valid throughout the interval. -/
theorem realizedField_rational (m n D : ℕ) (τ σ δ shift ε : ℚ) :
    ∃ Q : Fin 2 → QuarticHilbert.Plane ℚ, ∀ i,
      realizedField m n D τ σ δ shift ε i = Field.realCoefficients (Q i) := by
  let P := Field.rationalFamily m n D τ σ δ shift
  refine ⟨fun i => MvPolynomial.map (Polynomial.evalRingHom ε) (if i = 0 then P.1 else P.2),?_⟩
  intro i
  by_cases hi : i = 0 <;> simp only [realizedField, P, hi, ite_true, ite_false, Field.specialize_rat]

theorem FamilyConclusion.le_hilbertNumber {D m n N : ℕ} {τ σ δ : ℚ}
    (h : FamilyConclusion D m n τ σ δ N) : (N : ℕ∞) ≤ hilbertNumber D := by
  obtain ⟨_, e, _, O, he, _, _, _, _, hall⟩ := h
  let ε := e/2
  have mem : ε ∈ Ioo 0 e := ⟨half_pos he, half_lt_self he⟩
  obtain ⟨deg,hi,_,cy⟩ := hall ε mem
  apply QuarticHilbert.le_hilbertNumber
  refine ⟨realizedField m n D τ σ δ (1/2) ε,O ε,deg.le,hi,?_⟩
  intro i
  obtain ⟨isolated,γ,T,per,image,_⟩ := cy i
  exact ⟨⟨γ,T,per,image⟩,isolated⟩

end QuarticHilbert
