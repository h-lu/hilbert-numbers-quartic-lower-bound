module

public import Probe.ContourMoment
public import Mathlib.Algebra.Polynomial.FieldDivision

/-! Converting an injective enumeration of the complete multiset of small
roots into contour clearance and an indexed, weighted residue sum. -/

@[expose] public noncomputable section

namespace QuarticProbe.PinchedContour

open Complex Set

private theorem small_location {z : ℂ} (h : ‖z‖ < 1/4) :
    |z.im| < 1 ∧ z.im^2-1 < z.re := by
  have hi := (abs_lt.mp ((Complex.abs_im_le_norm z).trans_lt h))
  have hr := (abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt h))
  constructor
  · exact (Complex.abs_im_le_norm z).trans_lt (by linarith)
  · nlinarith [mul_nonneg (show 0 ≤ 1/4-z.im by linarith) (show 0 ≤ 1/4+z.im by linarith)]

theorem moment_of_indexed_roots {I : Type*} [Fintype I] (p : Polynomial ℂ) (hp : p ≠ 0)
    (d : ℕ) (z : I ↪ ℂ) (roots : p.roots = (Finset.univ.map z).val)
    (inside : I → Prop) [DecidablePred inside] (size : ∀ i, ‖z i‖ < 1/4)
    (neg : ∀ i, inside i → (z i).re < 0) (pos : ∀ i, ¬inside i → 0 < (z i).re) :
    (∀ t ∈ uIcc (0:ℝ) 4, p.eval (contour t) ≠ 0) ∧
    complexMoment p d = 2 * (Real.pi:ℂ) * Complex.I * ∑ i with inside i, (z i)^d := by
  classical
  let S := Finset.univ.map z
  have hroot (w : ℂ) : p.eval w = 0 ↔ w ∈ S := by
    rw [← Polynomial.IsRoot.def,← Polynomial.mem_roots hp,roots]
    rfl
  have hz (w : ℂ) (hw : w ∈ S) : p.derivative.eval w ≠ 0 := by
    intro h
    have hm := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp).2 ⟨(hroot w).2 hw,h⟩
    rw [← Polynomial.count_roots,roots,Multiset.count_eq_one_of_mem S.nodup hw] at hm
    exact hm.false
  have re_ne (i : I) : (z i).re ≠ 0 := by
    by_cases h : inside i
    · exact (neg i h).ne
    · exact (pos i h).ne'
  have loc (w : ℂ) (hw : w ∈ S) : |w.im| < 1 ∧ w.re ≠ 0 ∧ w.im^2-1 < w.re := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨hi,hl⟩ := small_location (size i)
    exact ⟨hi,re_ne i,hl⟩
  constructor
  · intro t ht he
    obtain ⟨hi,hr,hl⟩ := loc _ ((hroot _).1 he)
    exact deformation_avoids hi hr hl (s:=1) (by norm_num) ht rfl
  · rw [complexMoment_eq_sum p d S hroot hz loc]
    congr 1
    simp only [S,Finset.filter_map,Finset.sum_map,Function.comp_apply]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    apply Finset.filter_congr
    intro i _
    exact ⟨fun h => by_contra fun hi => (h.not_gt (pos i hi)),neg i⟩

end QuarticProbe.PinchedContour
