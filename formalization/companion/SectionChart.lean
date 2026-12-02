import QuarticReturn
import QuarticHilbert.FieldRealization

/-! The lower transverse section of the translated rational polynomial field.
Its signed parameter is `s = h - 1/8` throughout the entire regular annulus. -/

noncomputable section
namespace QuarticHilbert.SectionChart

open Set Filter Function PlanarDynamics QuarticCompanion Oval
open Hilbert16Target (PolynomialVectorField fieldValue)
open Hilbert16.SeparatrixGap (SignedSection)
open scoped Topology ContDiff

/-- The ambient coordinates after translating the origin vertically. -/
def phaseForward (shift : ℚ) (p : Point) : Hilbert16Target.Plane := Field.coordinates (p.1, p.2-shift)

def phaseBackward (shift : ℚ) (z : Hilbert16Target.Plane) : Point := (z 0, z 1+shift)

theorem smooth_phaseForward (shift : ℚ) : ContDiff ℝ ∞ (phaseForward shift) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · simpa [phaseForward, Field.coordinates] using
      (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Point → ℝ))
  · simpa [phaseForward, Field.coordinates] using
      (contDiff_snd.sub contDiff_const : ContDiff ℝ ∞ (fun p : Point => p.2-(shift:ℝ)))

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

theorem hasDerivAt_phaseChart (shift : ℚ) {γ : ℝ → Point} {t : ℝ} {v : Point}
    (hd : HasDerivAt γ v t) : HasDerivAt (fun u => phaseChart shift (γ u)) (Field.coordinates v) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [phaseChart, phaseForward, Field.coordinates, Function.comp_def] using
      (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t hd
  · simpa [phaseChart, phaseForward, Field.coordinates] using
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t hd).sub_const (shift:ℝ)

/-- The exact specialization as a polynomial vector field in the companion API. -/
def realizedField (m n D : ℕ) (τ σ δ shift : ℚ) (ε : ℝ) : PolynomialVectorField :=
  let f := Field.rationalFamily m n D τ σ δ shift
  fun i => if i = 0 then Field.specialize ε f.1 else Field.specialize ε f.2

def speed (m n : ℕ) (τ σ δ : ℚ) : Point → ℝ := fun p => Field.atPoint p (Field.speedPoly m n τ σ δ)

def perturbation (m n : ℕ) (τ σ : ℚ) : Point → ℝ := fun p => Field.atPoint p (Field.perturbationPoly m n τ σ)

theorem fieldValue_phaseChart (m n D : ℕ) (τ σ δ shift : ℚ) (ε : ℝ) (p : Point) :
    fieldValue (realizedField m n D τ σ δ shift ε) (phaseChart shift p) =
      Field.coordinates (field m D (speed m n τ σ δ) (perturbation m n τ σ) ε p) := by
  have he := Field.evaluated_family m n D τ σ δ shift ε (p.1, p.2-shift)
  simp only [sub_add_cancel, Prod.mk.eta] at he
  ext i
  fin_cases i
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

def signedParam (shift : ℚ) (s : ℝ) : Hilbert16Target.Plane := phaseChart shift (lowerPoint (s+1/8))

theorem hasDerivAt_signedParam (shift : ℚ) {s : ℝ} (hs : s < 1/8) :
    HasDerivAt (signedParam shift) (Field.coordinates (0, (radius (s+1/8))⁻¹)) s := by
  apply hasDerivAt_phaseChart
  apply HasDerivAt.prodMk
  · exact hasDerivAt_const s 0
  · have h : 1-4*(s+1/8) ≠ 0 := by linarith
    have hd := (hasDerivAt_const s (1:ℝ)).sub (((hasDerivAt_id s).add_const (1/8 : ℝ)).const_mul 4)
    have ds := ((hasDerivAt_const s (1:ℝ)).sub (hd.sqrt h)).div_const 2
    convert ds using 1
    · rfl
    · change (radius (s+1/8))⁻¹ = (0 - (0 - 4 * 1) / (2 * radius (s+1/8))) / 2
      ring

theorem smoothAt_signedParam (shift : ℚ) {s : ℝ} (hs : s < 1/8) : ContDiffAt ℝ ∞ (signedParam shift) s := by
  apply (smooth_phaseForward shift).contDiffAt.comp s
  apply contDiffAt_const.prodMk
  have h : 1-4*(s+1/8) ≠ 0 := by linarith
  exact (contDiffAt_const.sub ((contDiffAt_const.sub (contDiffAt_const.mul
    (contDiffAt_id.add contDiffAt_const))).sqrt h)).div_const 2

/-- The inverse signed coordinate extends polynomially over the whole plane. -/
def signedSection (m : ℕ) (hm : m ≠ 0) (shift : ℚ) : SignedSection where
  radius := 1/8
  radius_pos := by norm_num
  parametrization := signedParam shift
  parametrization_smooth := fun _ hs => (smoothAt_signedParam shift hs.2).contDiffWithinAt
  coordinateDomain := univ
  coordinateDomain_open := isOpen_univ
  coordinate := fun z => energy m ((phaseChart shift).symm z)-1/8
  coordinate_smooth := (((smooth_energy m).comp (smooth_phaseBackward shift)).sub contDiff_const).contDiffOn
  image_in_domain := fun _ _ => mem_univ _
  left_inverse s hs := by
    change energy m ((phaseChart shift).symm (phaseChart shift (lowerPoint (s+1/8))))-1/8 = s
    rw [Homeomorph.symm_apply_apply, (oval_lowerPoint hm (h := s+1/8) (by linarith [hs.1]) (by linarith [hs.2])).2]
    ring
  regular s hs := by
    rw [(hasDerivAt_signedParam shift hs.2).deriv]
    intro h
    have v := congrFun h 1
    have hp := radius_pos (h := s+1/8) (by linarith [hs.2])
    apply (inv_ne_zero hp.ne')
    exact v

/-- The signed chart covers exactly the physical lower crossing. -/
theorem mem_signedSection_image_iff (m : ℕ) (hm : m ≠ 0) (shift : ℚ) (p : Point) :
    phaseChart shift p ∈ (signedSection m hm shift).image ↔ p ∈ lowerSection := by
  constructor
  · rintro ⟨s, hs, he⟩
    change phaseChart shift (lowerPoint (s+1/8)) = phaseChart shift p at he
    rw [← (phaseChart shift).injective he]
    change s ∈ Ioo (-(1/8 : ℝ)) (1/8) at hs
    exact lowerPoint_section (by linarith [hs.1]) (by linarith [hs.2])
  · intro hp
    have hx := hp.1
    have hy := hp.2.1
    have hy' := hp.2.2
    have he : boxEnergy p = p.2*(1-p.2) := by simp [boxEnergy, hx]
    have ha : 0 < boxEnergy p := by rw [he]; exact mul_pos hy (by linarith)
    have hb : boxEnergy p < 1/4 := by rw [he]; nlinarith [sq_pos_of_pos (sub_pos.mpr hy')]
    refine ⟨boxEnergy p-1/8, ⟨by change -(1/8 : ℝ) < _; linarith, by change _ < (1/8 : ℝ); linarith⟩, ?_⟩
    change phaseChart shift (lowerPoint (boxEnergy p-1/8+1/8)) = phaseChart shift p
    rw [sub_add_cancel, ← lowerSection_unique ha hb hp rfl]

theorem realizedField_transverse {m : ℕ} (hm : m ≠ 0) (n D : ℕ) (τ σ δ shift : ℚ)
    (hδ : δ ≠ 0) (ε : ℝ) {s : ℝ} (hs : s ∈ Ioo (-(1/8 : ℝ)) (1/8)) :
    let C := signedSection m hm shift
    deriv C.parametrization s 0 * fieldValue (realizedField m n D τ σ δ shift ε) (C.parametrization s) 1 -
      deriv C.parametrization s 1 * fieldValue (realizedField m n D τ σ δ shift ε) (C.parametrization s) 0 ≠ 0 := by
  change deriv (signedParam shift) s 0 * _ - deriv (signedParam shift) s 1 * _ ≠ 0
  rw [(hasDerivAt_signedParam shift hs.2).deriv]
  have hh : s+1/8 < 1/4 := by linarith [hs.2]
  have hp := (Field.field_inputs m n τ σ δ hδ).2.2 (lowerPoint (s+1/8))
  have hv := field_lower_transverse (D := D) hm (speed m n τ σ δ) (perturbation m n τ σ) hh hp
  change _ * fieldValue _ (phaseChart shift _) 1 - _ * fieldValue _ (phaseChart shift _) 0 ≠ 0
  rw [fieldValue_phaseChart]
  simp only [Field.coordinates, ite_true, one_ne_zero, ite_false, zero_mul, zero_sub, neg_ne_zero]
  exact mul_ne_zero (inv_ne_zero (radius_pos hh).ne') hv.ne'

/-- The signed-coordinate extension of the physical return displacement. -/
def normalized (m n D : ℕ) (τ σ δ : ℚ) (φ : (ℝ × ℝ) × ℝ → Point) (T : ℝ × ℝ → ℝ)
    (q : ℝ × ℝ) : ℝ := normalizedIntegral m D (speed m n τ σ δ) (perturbation m n τ σ)
      q.1 (fun t => φ (q,t)) (T q)

/-- Joint flight data, retaining the unshifted physical trajectory so angular
positivity and bounded-component theorems apply directly. `K` consists of
physical energies; the family's second parameter is signed energy. -/
structure SignedFlights (m n D : ℕ) (τ σ δ : ℚ) (K : Set ℝ) where
  parameters : Set ℝ
  domain : Set (ℝ × ℝ)
  flight : (ℝ × ℝ) × ℝ → Point
  time : ℝ × ℝ → ℝ
  parameters_open : IsOpen parameters
  zero_mem : 0 ∈ parameters
  domain_open : IsOpen domain
  covers : ∀ ε ∈ parameters, ∀ h ∈ K, (ε,h-1/8) ∈ domain
  range_s : ∀ q ∈ domain, q.2 ∈ Ioo (-(1/8 : ℝ)) (1/8)
  time_regular : ContDiffOn ℝ 1 time domain
  normalized_regular : ContDiffOn ℝ 1 (normalized m n D τ σ δ flight time) domain
  reference_image : ∀ h ∈ K, (fun t => flight ((0,h-1/8),t)) '' Icc 0 (time (0,h-1/8)) = physicalOval m h
  reference_normalized : ∀ h ∈ K, normalized m n D τ σ δ flight time (0,h-1/8) =
    angularIntegral m h (fun p => perturbation m n τ σ p / speed m n τ σ δ p)
  starts : ∀ q ∈ domain, flight (q,0) = lowerPoint (q.2+1/8)
  first : ∀ q ∈ domain, IsFirstReturn (fun t => flight (q,t)) lowerSection (time q)
  regular : ∀ q ∈ domain, ∀ t ∈ Icc 0 (time q), ContDiffAt ℝ 1 flight (q,t)
  solves : ∀ q ∈ domain, ∀ t ∈ Icc 0 (time q), HasDerivAt (fun u => flight (q,u))
    (field m D (speed m n τ σ δ) (perturbation m n τ σ) q.1 (flight (q,t))) t
  displacement : ∀ q ∈ domain, energy m (flight (q,time q)) - (q.2+1/8) =
    q.1 * normalized m n D τ σ δ flight time q

/-- One shared open perturbation interval for any compact set of regular
energies. The normalized displacement is C¹ across ε = 0. -/
theorem compact_signed_returns {m : ℕ} (hm : m ≠ 0) (n D : ℕ) (τ σ δ : ℚ) (hδ : δ ≠ 0)
    (K : Set ℝ) (hc : IsCompact K) (hK : K ⊆ Ioo 0 (1/4)) : Nonempty (SignedFlights m n D τ σ δ K) := by
  obtain ⟨hs,hr,hpos⟩ := Field.field_inputs m n τ σ δ hδ
  obtain ⟨V,W,φ,T,hV,h0,hW,hcover,hT,_,hg,href,hbase,hdata⟩ :=
    compact_energy_first_returns (D := D) hm hs hr hpos K hc hK
  let qh : ℝ × ℝ → ℝ × ℝ := fun q => (q.1,q.2+1/8)
  have hqh : ContDiff ℝ 1 qh := contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
  let qt : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun z => (qh z.1,z.2)
  have hqt : ContDiff ℝ 1 qt := (hqh.comp contDiff_fst).prodMk contDiff_snd
  let U := qh ⁻¹' W ∩ Prod.snd ⁻¹' Ioo (-(1/8 : ℝ)) (1/8)
  have memW {q : ℝ × ℝ} (hq : q ∈ U) : qh q ∈ W := hq.1
  refine ⟨⟨V,U,φ ∘ qt,T ∘ qh,hV,h0,(hW.preimage hqh.continuous).inter
    (isOpen_Ioo.preimage continuous_snd),?_,fun _ hq => hq.2,
    hT.comp hqh.contDiffOn (fun _ hx => memW hx),
    hg.comp hqh.contDiffOn (fun _ hx => memW hx),?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro ε hε h hh
    have hh' := hK hh
    exact ⟨by simpa [qh] using (hcover (show (ε,h) ∈ V ×ˢ K from ⟨hε,hh⟩)),
      by change -(1/8:ℝ) < h-1/8 ∧ h-1/8 < 1/8; constructor <;> linarith [hh'.1,hh'.2]⟩
  · intro h hh
    simpa [qh,qt] using href h hh
  · intro h hh
    dsimp only [normalized, Function.comp_apply, qh, qt]
    rw [sub_add_cancel]
    exact hbase h hh
  · intro q hq
    exact (hdata _ (memW hq)).1
  · intro q hq
    exact (hdata _ (memW hq)).2.1
  · intro q hq t ht
    exact ((hdata _ (memW hq)).2.2.1 t ht).1.comp (q,t) hqt.contDiffAt
  · intro q hq t ht
    exact ((hdata _ (memW hq)).2.2.1 t ht).2
  · intro q hq
    exact (hdata _ (memW hq)).2.2.2

namespace SignedFlights
variable {m n D : ℕ} {τ σ δ : ℚ} {K : Set ℝ} (A : SignedFlights m n D τ σ δ K)

def phaseFlight (shift : ℚ) (z : (ℝ × ℝ) × ℝ) : Hilbert16Target.Plane := phaseChart shift (A.flight z)

def slice (ε : ℝ) : Set ℝ := {s | (ε,s) ∈ A.domain}

/-- The polynomial field itself has a smooth, transverse first return on the
signed section. Endpoint membership and avoidance at all intermediate times
are transported from the physical flight using the exact image equality. -/
theorem isSignedReturn (hm : m ≠ 0) (hδ : δ ≠ 0) (shift : ℚ) (ε : ℝ) :
    IsSignedReturn (realizedField m n D τ σ δ shift ε) (signedSection m hm shift)
      (A.slice ε) (fun s t => A.phaseFlight shift ((ε,s),t)) (fun s => A.time (ε,s)) := by
  let j : ℝ → ℝ × ℝ := fun s => (ε,s)
  have cj : ContDiff ℝ 1 j := contDiff_const.prodMk contDiff_id
  have ht : ContDiffOn ℝ 1 (A.time ∘ j) (A.slice ε) :=
    A.time_regular.comp cj.contDiffOn (fun _ h => h)
  have ho : IsOpen (A.slice ε) := A.domain_open.preimage cj.continuous
  refine ⟨ho, fun _ h => A.range_s _ h, fun _ hs => realizedField_transverse hm n D τ σ δ shift hδ ε hs,
    ht, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hT := ht.contDiffAt (ho.mem_nhds hs)
    have first := A.first (ε,s) hs
    have cf := A.regular _ hs _ (right_mem_Icc.mpr first.positive.le)
    exact ((smooth_phaseForward shift).contDiffAt.of_le (by simp : (1 : ℕ∞ω) ≤ ∞) |>.comp s
      (cf.comp s (cj.contDiffAt.prodMk hT)) ).contDiffWithinAt
  · intro s hs
    have first := A.first (ε,s) hs
    have hit (t : ℝ) := mem_signedSection_image_iff m hm shift (A.flight ((ε,s),t))
    exact ⟨first.positive,(hit 0).2 first.starts,(hit _).2 first.returns,
      fun t ht he => first.avoids t ht ((hit t).1 he)⟩
  · intro s hs
    exact congrArg (phaseChart shift) (A.starts (ε,s) hs)
  · intro s hs t ht
    have hd := hasDerivAt_phaseChart shift (A.solves (ε,s) hs t ht)
    rw [← fieldValue_phaseChart] at hd
    exact hd.hasDerivWithinAt

/-- In signed coordinates the endpoint coordinate is exactly its initial
value plus ε times the normalized path integral. -/
theorem coordinate_displacement (hm : m ≠ 0) (shift : ℚ) (q : ℝ × ℝ) (hq : q ∈ A.domain) :
    (signedSection m hm shift).coordinate (A.phaseFlight shift (q,A.time q)) =
      q.2 + q.1 * normalized m n D τ σ δ A.flight A.time q := by
  change energy m ((phaseChart shift).symm (phaseChart shift (A.flight (q,A.time q)))) - 1/8 = _
  rw [Homeomorph.symm_apply_apply]
  linarith [A.displacement q hq]

/-- Changing from energy to signed energy is a translation, so it preserves
simplicity of every zero in the interior of the chosen energy set. -/
theorem reference_derivative {h : ℝ} (hh : K ∈ 𝓝 h) :
    deriv (fun s => normalized m n D τ σ δ A.flight A.time (0,s)) (h-1/8) =
      deriv (fun u => angularIntegral m u (fun p => perturbation m n τ σ p / speed m n τ σ δ p)) h := by
  let f : ℝ → ℝ := fun u => angularIntegral m u (fun p => perturbation m n τ σ p / speed m n τ σ δ p)
  have t : Tendsto (fun s : ℝ => s+1/8) (𝓝 (h-1/8)) (𝓝 h) := by
    simpa only [id_eq, sub_add_cancel] using (continuousAt_id.add_const (1/8 : ℝ) (x := h-1/8)).tendsto
  have e : (fun s => normalized m n D τ σ δ A.flight A.time (0,s)) =ᶠ[𝓝 (h-1/8)]
      (fun s => f (s+1/8)) := by
    filter_upwards [t hh] with s hs
    simpa only [add_sub_cancel_right] using A.reference_normalized (s+1/8) hs
  rw [e.deriv_eq, deriv_comp_add_const, sub_add_cancel]

end SignedFlights
end QuarticHilbert.SectionChart
