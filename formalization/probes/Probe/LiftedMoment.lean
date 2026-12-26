module

public import Probe.PencilRegularization
public import QuarticHilbert.FieldRealization
public import QuarticHilbert.OvalBoundary

/-! The independent-input kernel of the general rational vector field
and its two physical boundary restrictions. -/

@[expose] public noncomputable section

namespace QuarticProbe.LiftedMoment

open QuarticHilbert QuarticHilbert.Pencil QuarticHilbert.Field QuarticHilbert.Oval
open Complex Set
open scoped ContDiff

def sideR (s : Bool) : ℝ := if s then 1 else 0
def sideG (s : Bool) : Gaussian := if s then 1 else 0
def argument (s : Bool) : UP := if s then upperArg else lowerArg

def liftAt (m : ℕ) (F : AffineLift) (t : ℝ) (z : Point) : ℂ :=
  complexAt (coordinates (shear m z)) F.constant - (t:ℂ) * complexAt (coordinates (shear m z)) F.slope

def kernel (m n : ℕ) (τ δ : ℚ) (t : ℝ) (z : Point) : ℝ :=
  let p := liftAt m (polynomialLift m n τ) t z
  let b := liftAt m (numeratorLift m n τ) t z
  (b * (starRingEnd ℂ) p).im / (Complex.normSq p + (δ:ℝ)^2)

def polynomialA (n : ℕ) (τ : ℚ) := (factors n τ 10 4).map complexEmbedding
def polynomialB (n : ℕ) (τ : ℚ) := (factors n τ 1 1).map complexEmbedding

private theorem smooth_complexAt (p : Plane Gaussian) :
    ContDiff ℝ ∞ (fun z : Point => complexAt (coordinates z) p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [complexAt,MvPolynomial.eval₂Hom_C]
    exact contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have hX : ContDiff ℝ ∞ (fun z : Point => complexAt (coordinates z) (MvPolynomial.X i)) := by
      by_cases hi : i = 0
      · simpa only [complexAt,MvPolynomial.eval₂Hom_X',coordinates,ite_eq_left hi,Function.comp_def,ofRealCLM_apply] using
          (ofRealCLM.contDiff.comp (contDiff_fst (E:=ℝ) (F:=ℝ)) : ContDiff ℝ ∞ _)
      · simpa only [complexAt,MvPolynomial.eval₂Hom_X',coordinates,ite_eq_right hi,Function.comp_def,ofRealCLM_apply] using
          (ofRealCLM.contDiff.comp (contDiff_snd (E:=ℝ) (F:=ℝ)) : ContDiff ℝ ∞ _)
    simpa only [map_mul] using hp.mul hX

theorem smooth_liftAt (m : ℕ) (F : AffineLift) :
    ContDiff ℝ ∞ (Function.uncurry (liftAt m F)) := by
  have hc : ContDiff ℝ ∞ (fun q : ℝ × Point => shear m q.2) := (smooth_shear m).comp contDiff_snd
  exact ((smooth_complexAt F.constant).comp hc).sub
    ((ofRealCLM.contDiff.comp contDiff_fst).mul ((smooth_complexAt F.slope).comp hc))

theorem smooth_kernel (m n : ℕ) (τ δ : ℚ) (hδ : δ ≠ 0) :
    ContDiff ℝ ∞ (Function.uncurry (kernel m n τ δ)) := by
  have hP := smooth_liftAt m (polynomialLift m n τ)
  have hB := smooth_liftAt m (numeratorLift m n τ)
  have num := imCLM.contDiff.comp (hB.mul (conjCLE.contDiff.comp hP))
  have hd (q : ℝ × Point) : Complex.normSq (liftAt m (polynomialLift m n τ) q.1 q.2) + (δ:ℝ)^2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (sq_pos_of_ne_zero (by exact_mod_cast hδ))).ne'
  simp only [Complex.normSq_eq_norm_sq] at hd
  change ContDiff ℝ ∞ (fun q : ℝ × Point => _ / (Complex.normSq _ + (δ:ℝ)^2))
  simp only [Complex.normSq_eq_norm_sq]
  exact num.div ((hP.norm_sq ℝ).add contDiff_const) hd

theorem eval_trace (m : ℕ) (p : Plane Gaussian) (s : Bool) (x : ℝ) :
    complexAt (coordinates (shear m (x,sideR s))) p =
      (edgeTrace m (sideG s) p).eval₂ complexEmbedding (x:ℂ) := by
  have h : complexAt (coordinates (shear m (x,sideR s))) =
      (Polynomial.eval₂RingHom complexEmbedding (x:ℂ)).comp (edgeTrace m (sideG s)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [complexAt,edgeTrace]
    · intro i
      fin_cases i <;> cases s <;> simp [complexAt,coordinates,shear,edgeTrace,sideR,sideG,Polynomial.eval₂_pow]
  exact DFunLike.congr_fun h p

private theorem edge_lift (m : ℕ) (lo hi : UP) (s : Bool) (x : ℝ) :
    complexAt (coordinates (shear m (x,sideR s))) (twoEdgeLift m lo hi) =
      (if s then hi else lo).eval₂ complexEmbedding (x:ℂ) := by
  rw [eval_trace]
  cases s <;> simp [sideG,trace_twoEdgeLift_lower,trace_twoEdgeLift_upper]

private theorem arg_value (s : Bool) (x : ℝ) :
    (argument s).eval₂ complexEmbedding (x:ℂ) = PencilRegularization.arg s x := by
  cases s
  · simpa only [argument,PencilRegularization.arg,Bool.false_eq_true,↓reduceIte,PinchedContour.lowerEdge,mul_comm] using
      (eval_edgeArgs x).1
  · change upperArg.eval₂ complexEmbedding (x:ℂ) = PinchedContour.upperEdge x
    rw [(eval_edgeArgs x).2,PinchedContour.upperEdge]
    push_cast
    ring

private theorem speed_value (s : Bool) (x : ℝ) :
    (argument s).derivative.eval₂ complexEmbedding (x:ℂ) = PencilRegularization.speed s x := by
  cases s
  · exact (eval_edgeTangents x).1
  · exact (eval_edgeTangents x).2

private theorem on_edge (m n : ℕ) (τ : ℚ) (s : Bool) (t x : ℝ) :
    liftAt m (polynomialLift m n τ) t (x,sideR s) =
      PencilRegularization.denominator (polynomialA n τ) (polynomialB n τ) s (t,x) ∧
    liftAt m (numeratorLift m n τ) t (x,sideR s) =
      PencilRegularization.numerator (polynomialA n τ) (polynomialB n τ) (12*n) s (t,x) := by
  have he {p : UP} {F : UP → UP → UP} :
      complexAt (coordinates (shear m (x,sideR s))) (twoEdgeLift m (F p lowerArg) (F p upperArg)) =
        (F p (argument s)).eval₂ complexEmbedding (x:ℂ) := by
    rw [edge_lift]
    cases s <;> rfl
  simp only [liftAt,polynomialLift,numeratorLift,liftEdges,he,Polynomial.eval₂_comp,eval_weighted,
    arg_value,speed_value,PencilRegularization.denominator,PencilRegularization.numerator,
    polynomialA,polynomialB]
  simp only [Polynomial.eval₂_eq_eval_map]
  constructor
  · trivial
  · ring

theorem kernel_edge (m n : ℕ) (τ δ : ℚ) (s : Bool) (t x : ℝ) :
    kernel m n τ δ t (x,sideR s) = EdgeRegularization.edgeKernel
      (PencilRegularization.denominator (polynomialA n τ) (polynomialB n τ) s)
      (PencilRegularization.numerator (polynomialA n τ) (polynomialB n τ) (12*n) s) (δ:ℝ) t x := by
  simp only [kernel,EdgeRegularization.edgeKernel,(on_edge m n τ s t x).1,(on_edge m n τ s t x).2]

theorem edgeFlux_eq (m n : ℕ) (τ δ : ℚ) (t : ℝ) :
    edgeFlux (kernel m n τ δ t) =
      PencilRegularization.regularized (polynomialA n τ) (polynomialB n τ) (12*n) (δ,t) := by
  change (∫ x in (-1:ℝ)..1, kernel m n τ δ t (x,sideR false)) -
    (∫ x in (-1:ℝ)..1, kernel m n τ δ t (x,sideR true)) = _
  simp only [kernel_edge,PencilRegularization.regularized,EdgeRegularization.moment]

/-- Substitution of the energy into the independent-input kernel produces
the exact R/S ratio in the realized physical polynomial vector field. -/
theorem field_ratio (m n : ℕ) (τ σ δ : ℚ) (z : Point) :
    atPoint (shear m z) (perturbationPoly m n τ σ) /
      atPoint (shear m z) (speedPoly m n τ σ δ) = kernel m n τ δ (boxEnergy z/(σ:ℝ)) z := by
  obtain ⟨hS,hR⟩ := evaluated_regularization m n τ σ δ (shear m z)
  simp only [hS,hR,physicalPencil,physicalNumerator,AffineLift.atInput,map_sub,map_mul,
    complexAt_energyInput,energy_shear,kernel,liftAt]
  push_cast
  simp only [Complex.star_def,map_sub,map_mul]

def fieldMoment (m n : ℕ) (τ σ δ : ℚ) (h : ℝ) :=
  angularIntegral m h (fun p => atPoint p (perturbationPoly m n τ σ) /
    atPoint p (speedPoly m n τ σ δ))

theorem fieldMoment_eq (m n : ℕ) (τ σ δ : ℚ) {h : ℝ} (hh : h ∈ Ioo (0:ℝ) (1/4)) :
    fieldMoment m n τ σ δ h = energyFlux (kernel m n τ δ (h/(σ:ℝ))) h := by
  unfold fieldMoment angularIntegral energyFlux lineFlux
  apply intervalIntegral.integral_congr
  intro θ _
  have hz : physicalAngle m (radius h) θ ∈ physicalOval m h :=
    range_physicalAngle m hh.1 hh.2 ▸ mem_range_self θ
  have he : boxEnergy (boxAngle (radius h) θ) = h := by
    simpa only [physicalAngle,energy_shear,boxAngle] using hz.2
  let z := boxAngle (radius h) θ
  exact congrArg (fun a : ℝ => a*((radius h)*Real.cos θ))
    ((field_ratio m n τ σ δ z).trans (congrArg (fun e : ℝ => kernel m n τ δ (e/(σ:ℝ)) z) he))

/-- Uniform boundary transfer for the actual two-edge lift at every n and
m, before the energy substitution. -/
theorem small_edge_regularization (m n : ℕ) (τ : ℚ) {T : Set ℝ} (hT : IsCompact T)
    (hn : ∀ t ∈ T, PencilRegularization.Clear (polynomialA n τ) (polynomialB n τ) t)
    {η : ℝ} (hη : 0 < η) :
    ForSmallRational (fun δ => ∀ t ∈ T,
      |edgeFlux (kernel m n τ δ t) - PencilRegularization.residueMoment
        (polynomialA n τ) (polynomialB n τ) (12*n) t| < η ∧
      |deriv (fun u => edgeFlux (kernel m n τ δ u)) t - deriv (PencilRegularization.residueMoment
        (polynomialA n τ) (polynomialB n τ) (12*n)) t| < η) := by
  simpa only [edgeFlux_eq] using PencilRegularization.small_regularized_pencil (polynomialA n τ)
    (polynomialB n τ) (12*n) hT hn hη

theorem exists_edge_regularization (m n : ℕ) (τ : ℚ) {T : Set ℝ} (hT : IsCompact T)
    (hn : ∀ t ∈ T, PencilRegularization.Clear (polynomialA n τ) (polynomialB n τ) t)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ t ∈ T,
      |edgeFlux (kernel m n τ δ t) - PencilRegularization.residueMoment
        (polynomialA n τ) (polynomialB n τ) (12*n) t| < η ∧
      |deriv (fun u => edgeFlux (kernel m n τ δ u)) t - deriv (PencilRegularization.residueMoment
        (polynomialA n τ) (polynomialB n τ) (12*n)) t| < η :=
  (small_edge_regularization m n τ hT hn hη).exists_pos

end QuarticProbe.LiftedMoment
