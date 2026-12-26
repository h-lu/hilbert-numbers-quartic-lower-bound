module

public import Probe.KernelSmooth
public import Probe.FiniteRegularization
public import QuarticHilbert.FieldRealization

/-! Identifying the finite certificate, coefficient by coefficient, with
the rational polynomial vector field realized on the phase plane. -/

@[expose] public noncomputable section

namespace QuarticProbe.FiniteBox

open QuarticHilbert QuarticHilbert.Pencil QuarticHilbert.Field

/-- The four Gaussian polynomials used by the rational field before the
two-edge lift. -/
def fieldEdge (d : Datum) (upper : Bool) : UP :=
  let w := if upper then upperArg else lowerArg
  match d with
  | .denominatorA => (factors 1 (1/4) 10 4).comp w
  | .denominatorB => (factors 1 (1/4) 1 1).comp w
  | .numeratorA => weighted 1 (factors 1 (1/4) 10 4) w
  | .numeratorB => weighted 1 (factors 1 (1/4) 1 1) w

private theorem single_factor (a b : ℚ) :
    (factors 1 (1/4) a b).map complexEmbedding =
      Polynomial.X^2 - Polynomial.C ((a:ℂ)/4)*Polynomial.X + Polynomial.C ((b:ℂ)/16) := by
  apply Polynomial.funext
  intro w
  rw [← Polynomial.eval₂_eq_eval_map,eval_factors]
  simp [complexFactor]
  ring

private theorem fieldEdge_eval (d : Datum) (s : Bool) (x : ℝ) :
    (fieldEdge d s).eval₂ complexEmbedding (x:ℂ) = edgeDatum d s x := by
  have hlow : lowerArg.eval₂ complexEmbedding (x:ℂ) = PinchedContour.lowerEdge x := by
    rw [(eval_edgeArgs x).1,PinchedContour.lowerEdge,mul_comm]
  have hupp : upperArg.eval₂ complexEmbedding (x:ℂ) = PinchedContour.upperEdge x := by
    rw [(eval_edgeArgs x).2,PinchedContour.upperEdge]; push_cast; ring
  have ht₀ := (eval_edgeTangents x).1
  have ht₁ := (eval_edgeTangents x).2
  rw [Polynomial.eval₂_eq_eval_map] at hlow hupp ht₀ ht₁
  cases d <;> cases s <;>
    simp only [fieldEdge,edgeDatum,Bool.false_eq_true,↓reduceIte,eval_weighted] <;>
    simp only [Polynomial.eval₂_eq_eval_map,Polynomial.map_comp,Polynomial.eval_comp,
      hlow,hupp,ht₀,ht₁] <;> rw [single_factor] <;> norm_num

private def splitPolynomial (q : ComplexPoly) : Polynomial ℂ :=
  q.1.toPoly.map (algebraMap ℚ ℂ) + Polynomial.C Complex.I * q.2.toPoly.map (algebraMap ℚ ℂ)

private theorem eval_split (q : ComplexPoly) (x : ℝ) :
    (splitPolynomial q).eval (x:ℂ) = ComplexPoly.eval q x := by
  have hc (p : Polynomial ℚ) :
      (p.map (algebraMap ℚ ℂ)).eval (x:ℂ) = ((Polynomial.aeval x p : ℝ):ℂ) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp,hq]
    | monomial n r => simp [Polynomial.aeval_monomial]
  simp only [splitPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,hc]
  apply Complex.ext <;> simp [ComplexPoly.eval,Complex.mul_re,Complex.mul_im]

/-- This coefficient identity also checks trailing and identically zero
real or imaginary components. -/
theorem fieldEdge_coeff (d : Datum) (s : Bool) (j : ℕ) :
    complexEmbedding ((fieldEdge d s).coeff j) =
      (((source d s).1.toPoly.coeff j : ℚ):ℂ) +
        Complex.I * (((source d s).2.toPoly.coeff j : ℚ):ℂ) := by
  have h : (fieldEdge d s).map complexEmbedding = splitPolynomial (source d s) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro _ ⟨x,rfl⟩
    exact (Polynomial.eval₂_eq_eval_map _).symm.trans
      ((fieldEdge_eval d s x).trans ((source_correct d s x).symm.trans (eval_split _ x).symm))
  have hcast (r : ℚ) : algebraMap ℚ ℂ r = (r : ℂ) :=
    DFunLike.congr_fun (Subsingleton.elim (algebraMap ℚ ℂ) (Rat.castHom ℂ)) r
  simpa only [splitPolynomial,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_map,hcast]
    using congrArg (fun p : Polynomial ℂ => p.coeff j) h

private theorem padded_edgeLift {R : Type*} [CommRing R] (m N : ℕ) (side : R)
    (p : Polynomial R) (h : p.natDegree < N) :
    edgeLift m side p = ∑ j ∈ Finset.range N, MvPolynomial.C (p.coeff j) *
      (MvPolynomial.X 0^(j%m) * (MvPolynomial.X 1 - MvPolynomial.C side)^(j/m)) := by
  unfold edgeLift
  apply Finset.sum_subset (Finset.range_mono h)
  intro j _ hj
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < j by
    simp only [Finset.mem_range] at hj; omega)]
  simp

private theorem field_edgeLift (d : Datum) (s : Bool) (u : ℚ) (x v : ℝ) :
    complexAt (coordinates (Oval.shear 6 (x,v))) (edgeLift 6 (algebraMap ℚ Gaussian u) (fieldEdge d s)) =
      ((BoxPolynomial.boxEval x v (edgeLift 6 u (source d s).1.toPoly) : ℝ):ℂ) +
      Complex.I * ((BoxPolynomial.boxEval x v (edgeLift 6 u (source d s).2.toPoly) : ℝ):ℂ) := by
  let N := max (fieldEdge d s).natDegree (max (source d s).1.toPoly.natDegree (source d s).2.toPoly.natDegree) + 1
  have h₀ : (fieldEdge d s).natDegree < N := by dsimp [N]; omega
  have h₁ : (source d s).1.toPoly.natDegree < N := by dsimp [N]; omega
  have h₂ : (source d s).2.toPoly.natDegree < N := by dsimp [N]; omega
  rw [padded_edgeLift 6 N _ _ h₀,padded_edgeLift 6 N _ _ h₁,padded_edgeLift 6 N _ _ h₂]
  simp only [map_sum,Complex.ofReal_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hcast (r : ℚ) : algebraMap ℚ ℝ r = (r : ℝ) :=
    DFunLike.congr_fun (Subsingleton.elim (algebraMap ℚ ℝ) (Rat.castHom ℝ)) r
  simp only [complexAt,BoxPolynomial.boxEval,map_mul,map_sub,map_pow,
    MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',coordinates,Oval.shear,
    one_ne_zero,↓reduceIte,complexEmbedding_rat,fieldEdge_coeff,hcast]
  push_cast
  ring

private def fieldLift (d : Datum) : Plane Gaussian :=
  twoEdgeLift 6 (fieldEdge d false) (fieldEdge d true)

private def partValue (d : Datum) (imag : Bool) (x v : ℝ) : ℝ :=
  BoxPolynomial.boxEval x v (twoEdgeLift 6 (selectPart imag (source d false)).toPoly
    (selectPart imag (source d true)).toPoly)

private theorem fieldLift_value (d : Datum) (x v : ℝ) :
    complexAt (coordinates (Oval.shear 6 (x,v))) (fieldLift d) =
      (partValue d false x v : ℂ) + Complex.I * (partValue d true x v : ℂ) := by
  have hs₀ := field_edgeLift d false 0 x v
  have hs₁ := field_edgeLift d true 1 x v
  simp only [map_zero,map_one] at hs₀ hs₁
  simp only [fieldLift,partValue,selectPart,Bool.false_eq_true,↓reduceIte,twoEdgeLift,
    map_add,map_mul,map_sub,map_one,hs₀,hs₁]
  simp [transverse,complexAt,BoxPolynomial.boxEval,coordinates,Oval.shear]
  ring

private theorem affine_fieldLift (d e : Datum) (x v t : ℝ) :
    complexAt (coordinates (Oval.shear 6 (x,v))) (fieldLift d) -
      (t:ℂ)*complexAt (coordinates (Oval.shear 6 (x,v))) (fieldLift e) =
      physicalLift d e x v t := by
  rw [fieldLift_value,fieldLift_value]
  apply Complex.ext <;> simp [physicalLift,partValue,Complex.mul_re,Complex.mul_im]

open FiniteTrace.Dyadic

/-- The certified finite kernel at its physical energy input is the
quotient R/S of the actual rational polynomial field, at every point. -/
theorem field_kernel (x v : ℝ) :
    atPoint (Oval.shear 6 (x,v)) (perturbationPoly 6 1 (1/4) sigma) /
      atPoint (Oval.shear 6 (x,v)) (speedPoly 6 1 (1/4) sigma delta) =
        kernel x v (Oval.boxEnergy (x,v) / (sigma:ℝ)) := by
  let z := Oval.shear 6 (x,v)
  have en : complexAt (coordinates z) (energyInput 6 sigma) =
      (((Oval.boxEnergy (x,v)/(sigma:ℝ):ℝ)):ℂ) := by
    rw [complexAt_energyInput,Oval.energy_shear]
    push_cast
    rfl
  have hp : complexAt (coordinates z) (physicalPencil 6 1 (1/4) sigma) =
      physicalLift .denominatorA .denominatorB x v (Oval.boxEnergy (x,v)/(sigma:ℝ)) := by
    change complexAt (coordinates z) (fieldLift .denominatorA - energyInput 6 sigma * fieldLift .denominatorB) = _
    rw [map_sub,map_mul,en]
    exact affine_fieldLift ..
  have hb : complexAt (coordinates z) (physicalNumerator 6 1 (1/4) sigma) =
      physicalLift .numeratorA .numeratorB x v (Oval.boxEnergy (x,v)/(sigma:ℝ)) := by
    change complexAt (coordinates z) (fieldLift .numeratorA - energyInput 6 sigma * fieldLift .numeratorB) = _
    rw [map_sub,map_mul,en]
    exact affine_fieldLift ..
  obtain ⟨hS,hR⟩ := evaluated_regularization 6 1 (1/4) sigma delta z
  change atPoint z _ / atPoint z _ = _
  rw [hS,hR,hp,hb]
  rfl

end QuarticProbe.FiniteBox
