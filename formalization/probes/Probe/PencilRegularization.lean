module

public import Probe.EdgeRegularization
public import Probe.RationalIntervals
public import Probe.ContourEdges
public import QuarticHilbert.PencilData

/-! Uniform C¹ transfer from the true logarithmic-derivative contour moment
to a rationally regularized boundary for an arbitrary affine pencil. -/

@[expose] public noncomputable section

namespace QuarticProbe.PencilRegularization

open Complex Set Filter PinchedContour EdgeRegularization
open scoped Topology

def affine (A B : Polynomial ℂ) (t : ℝ) := A - Polynomial.C (t:ℂ)*B
def arg (s : Bool) (x : ℝ) : ℂ := if s then upperEdge x else lowerEdge x
def speed (s : Bool) (x : ℝ) : ℂ := if s then 2*(x:ℂ)+I else I

def denominator (A B : Polynomial ℂ) (s : Bool) (q : ℝ × ℝ) : ℂ :=
  A.eval (arg s q.2) - (q.1:ℂ)*B.eval (arg s q.2)

def numerator (A B : Polynomial ℂ) (d : ℕ) (s : Bool) (q : ℝ × ℝ) : ℂ :=
  arg s q.2 ^ d * (A.derivative.eval (arg s q.2) - (q.1:ℂ)*B.derivative.eval (arg s q.2)) * speed s q.2

def regularized (A B : Polynomial ℂ) (d : ℕ) := moment (denominator A B) (numerator A B d)
def residueMoment (A B : Polynomial ℂ) (d : ℕ) (t : ℝ) := (complexMoment (affine A B t) d).im

private theorem polynomial_c1 (p : Polynomial ℂ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → ℂ} (hw : ContDiff ℝ 1 w) : ContDiff ℝ 1 (fun z => p.eval (w z)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial j c => simpa using ((contDiff_const (c:=c)).mul (hw.pow j))

private theorem arg_c1 (s : Bool) : ContDiff ℝ 1 (arg s) := by
  have hof : ContDiff ℝ 1 (fun x : ℝ => (x:ℂ)) := ofRealCLM.contDiff
  cases s
  · change ContDiff ℝ 1 (fun x : ℝ => (x:ℂ)*I)
    fun_prop (disch := assumption)
  · change ContDiff ℝ 1 (fun x : ℝ => ((x^2-1:ℝ):ℂ)+(x:ℂ)*I)
    fun_prop (disch := assumption)

private theorem speed_c1 (s : Bool) : ContDiff ℝ 1 (speed s) := by
  have hof : ContDiff ℝ 1 (fun x : ℝ => (x:ℂ)) := ofRealCLM.contDiff
  cases s
  · exact contDiff_const
  · change ContDiff ℝ 1 (fun x : ℝ => 2*(x:ℂ)+I)
    fun_prop (disch := assumption)

theorem denominator_c1 (A B : Polynomial ℂ) (s : Bool) : ContDiff ℝ 1 (denominator A B s) := by
  have hw := (arg_c1 s).comp (contDiff_snd (E:=ℝ))
  exact (polynomial_c1 A hw).sub ((ofRealCLM.contDiff.comp contDiff_fst).mul (polynomial_c1 B hw))

theorem numerator_c1 (A B : Polynomial ℂ) (d : ℕ) (s : Bool) : ContDiff ℝ 1 (numerator A B d s) := by
  have hw := (arg_c1 s).comp (contDiff_snd (E:=ℝ))
  exact ((hw.pow d).mul ((polynomial_c1 A.derivative hw).sub
    ((ofRealCLM.contDiff.comp contDiff_fst).mul (polynomial_c1 B.derivative hw)))).mul
    ((speed_c1 s).comp contDiff_snd)

def Clear (A B : Polynomial ℂ) (t : ℝ) : Prop :=
  ∀ u ∈ uIcc (0:ℝ) 4, (affine A B t).eval (contour u) ≠ 0

private theorem arg_on_contour (s : Bool) {x : ℝ} (hx : x ∈ uIcc (-1:ℝ) 1) :
    arg s x ∈ contour '' uIcc (0:ℝ) 4 := by
  rw [uIcc_of_le (by norm_num)] at hx ⊢
  cases s
  · refine ⟨(x+3)/2,⟨by linarith [hx.1],by linarith [hx.2]⟩,?_⟩
    rw [contour_segment ⟨by linarith [hx.1],by linarith [hx.2]⟩]
    change ((2*((x+3)/2)-3:ℝ):ℂ)*I = (x:ℂ)*I
    congr 2
    ring
  · refine ⟨(7-x)/2,⟨by linarith [hx.2],by linarith [hx.1]⟩,?_⟩
    rw [contour_parabola ⟨by linarith [hx.2],by linarith [hx.1]⟩]
    have he : 7-2*((7-x)/2) = x := by ring
    rw [he]
    rfl

theorem edge_ne {A B : Polynomial ℂ} {t : ℝ} (h : Clear A B t) (s : Bool)
    {x : ℝ} (hx : x ∈ uIcc (-1:ℝ) 1) : denominator A B s (t,x) ≠ 0 := by
  obtain ⟨u,hu,e⟩ := arg_on_contour s hx
  simpa [affine,e,denominator] using h u hu

private theorem clear_near {A B : Polynomial ℂ} {t : ℝ} (h : Clear A B t) :
    ∀ᶠ u in 𝓝 t, Clear A B u := by
  have hC : IsCompact (contour '' uIcc (0:ℝ) 4) :=
    isCompact_uIcc.image_of_continuousOn (deformation_piecewiseC1 1).continuousOn
  have hc : Continuous (fun q : ℝ × ℂ => A.eval q.2 - (q.1:ℂ)*B.eval q.2) :=
    (A.continuous.comp continuous_snd).sub ((continuous_ofReal.comp continuous_fst).mul
      (B.continuous.comp continuous_snd))
  have hh : ∀ᶠ u : ℝ in 𝓝 t, ∀ z ∈ contour '' uIcc (0:ℝ) 4, A.eval z - (u:ℂ)*B.eval z ≠ 0 := by
    apply hC.eventually_forall_of_forall_eventually
    rintro _ ⟨x,hx,rfl⟩
    exact (hc.continuousAt (x:=(t,contour x))).eventually_ne (by simpa [affine] using h x hx)
  filter_upwards [hh] with u hu x hx
  simpa [affine] using hu _ (mem_image_of_mem contour hx)

private theorem weighted_edge (A B : Polynomial ℂ) (d : ℕ) (s : Bool) (x t : ℝ) :
    speed s x * weightedLogDeriv (affine A B t) d (arg s x) =
      numerator A B d s (t,x) / denominator A B s (t,x) := by
  simp only [weightedLogDeriv,affine,numerator,denominator,Polynomial.derivative_sub,
    Polynomial.derivative_C_mul,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C]
  ring

theorem regularized_zero_eq {A B : Polynomial ℂ} (d : ℕ) {t : ℝ} (h : Clear A B t) :
    regularized A B d (0,t) = residueMoment A B d t := by
  have he (s : Bool) :
      (∫ x in (-1:ℝ)..1, speed s x * weightedLogDeriv (affine A B t) d (arg s x)).im =
        ∫ x in (-1:ℝ)..1, (numerator A B d s (t,x)/denominator A B s (t,x)).im := by
    simp_rw [weighted_edge]
    have hc : Continuous (fun x : ℝ => (t,x)) := continuous_const.prodMk continuous_id
    have h₁ : Continuous (fun x => numerator A B d s (t,x)) := (numerator_c1 A B d s).continuous.comp hc
    have h₂ : Continuous (fun x => denominator A B s (t,x)) := (denominator_c1 A B s).continuous.comp hc
    exact (Complex.imCLM.intervalIntegral_comp_comm
      ((h₁.continuousOn.div h₂.continuousOn (fun _ hx => edge_ne h s hx)).intervalIntegrable)).symm
  rw [regularized,moment_zero,residueMoment,complexMoment_two_edges _ _ h,Complex.sub_im]
  exact congrArg₂ Sub.sub (he false).symm (he true).symm

/-- A single positive rational δ controls the error from the actual
segment–parabola contour moment and its ordinary derivative across T. -/
theorem small_regularized_pencil (A B : Polynomial ℂ) (d : ℕ)
    {T : Set ℝ} (hT : IsCompact T) (hn : ∀ t ∈ T, Clear A B t) {η : ℝ} (hη : 0 < η) :
    ForSmallRational (fun δ => ∀ t ∈ T,
      |regularized A B d (δ,t) - residueMoment A B d t| < η ∧
      |deriv (fun u => regularized A B d (δ,u)) t - deriv (residueMoment A B d) t| < η) := by
  have hc (t : ℝ) (ht : t ∈ T) : ContDiffAt ℝ 1 (regularized A B d) (0,t) :=
    moment_c1 (denominator A B) (numerator A B d) (denominator_c1 A B) (numerator_c1 A B d) t
      (fun s _ hx => edge_ne (hn t ht) s hx)
  apply (ForSmallRational.of_nhds (parameter_c1_compact (regularized A B d) hT hc hη)).mono
  intro δ _ h t ht
  have e : (fun u => regularized A B d (0,u)) =ᶠ[𝓝 t] residueMoment A B d :=
    (clear_near (hn t ht)).mono (fun _ hu => regularized_zero_eq d hu)
  rw [←e.eq_of_nhds,←e.deriv_eq]
  exact h t ht

theorem exists_regularized_pencil (A B : Polynomial ℂ) (d : ℕ)
    {T : Set ℝ} (hT : IsCompact T) (hn : ∀ t ∈ T, Clear A B t) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ t ∈ T,
      |regularized A B d (δ,t) - residueMoment A B d t| < η ∧
      |deriv (fun u => regularized A B d (δ,u)) t - deriv (residueMoment A B d) t| < η :=
  (small_regularized_pencil A B d hT hn hη).exists_pos

end QuarticProbe.PencilRegularization
