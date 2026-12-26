module

public import Probe.IndexedContour
public import Probe.PhysicalBrackets
public import QuarticHilbert.WindowMoment
public import QuarticHilbert.PhaseBrackets

/-! On each true window, exactly the active root pair and the possible
predecessor contribute to the actual contour moment. -/

@[expose] public noncomputable section

namespace QuarticProbe.WindowContour

open QuarticHilbert QuarticHilbert.RootWindows PinchedContour Set

def reducedMoment {n : ℕ} (d : ℕ) (τ : ℝ) (j : Fin n) (s : ℝ) : ℝ := (scaledMoment j d (τ,s)).re

def windowFactor {n : ℕ} (d : ℕ) (τ : ℝ) (j : Fin n) : ℝ :=
  2*Real.pi*(τ^(n-j.val))^d

theorem windowFactor_pos {n d : ℕ} {τ : ℝ} (hτ : 0 < τ) (j : Fin n) :
    0 < windowFactor d τ j := by unfold windowFactor; positivity

/-- The same τ-threshold works for every root, exponent, scale window
and input parameter. The contour clearance is stated at the original,
unscaled t, in the same type used by the final physical transfer. -/
theorem contour_windows (n : ℕ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ∈ Ioo (0:ℝ) τ₀, ∀ j : Fin n, ∀ s ∈ Icc (6:ℝ) 9,
      (∀ u ∈ uIcc (0:ℝ) 4,
        (complexPencil n (τ:ℂ) ((windowScale j*s:ℝ):ℂ)).eval (contour u) ≠ 0) ∧
      ∀ d : ℕ, (complexMoment (complexPencil n (τ:ℂ) ((windowScale j*s:ℝ):ℂ)) d).im =
        windowFactor d τ j * reducedMoment d τ j s := by
  classical
  obtain ⟨τ₀,h₀,all⟩ := all_window_roots n
  refine ⟨τ₀,h₀,?_⟩
  intro τ hτ j s hs
  obtain ⟨inj,hroots,hlabels⟩ := all τ hτ j s hs
  let z : Fin n × Bool ↪ ℂ := ⟨physicalRoot j (τ,s),inj⟩
  have hp := (complexPencil_degree n (τ:ℂ) (window_ne_one j hs.1)).2.2
  have m (d : ℕ) := moment_of_indexed_roots _ hp d z hroots (fun i => insideIndex j i.1 i.2)
    (fun i => (hlabels i.1 i.2).2.1) (fun i => (hlabels i.1 i.2).2.2.1)
    (fun i => (hlabels i.1 i.2).2.2.2)
  rw [← real_window j s]
  refine ⟨(m 0).1,?_⟩
  intro d
  have heq := (m d).2
  change complexMoment _ _ = 2*(Real.pi:ℂ)*Complex.I* enclosedMoment j d (τ,s) at heq
  rw [heq,enclosedMoment_eq]
  simp only [radius,← Complex.ofReal_pow,reducedMoment,windowFactor,Complex.mul_im,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  norm_num
  ring

end QuarticProbe.WindowContour
