module

public import Probe.BoxPolynomial
public import QuarticHilbert.TraceLift
public import Mathlib.Algebra.Polynomial.CoeffList

/-! A rational coefficient representation of the very same two-edge lift as
Lemma 2.1, already substituted at y=x⁶+v. -/

@[expose] public section

namespace QuarticProbe.BoxPolynomial

def finiteSum (p : ℕ → Poly) : ℕ → Poly
  | 0 => []
  | n+1 => add (finiteSum p n) (p n)

private theorem eval_finiteSum (x v t : ℝ) (p : ℕ → Poly) (n : ℕ) :
    eval x v t (finiteSum p n) = ∑ i ∈ Finset.range n, eval x v t (p i) := by
  induction n with
  | zero => simp [finiteSum,eval]
  | succ k ih => simp [finiteSum,ih,Finset.sum_range_succ]

def single (side : ℚ) (cs : List ℚ) : Poly :=
  finiteSum (fun q =>
    let c := cs.getD q 0
    if c = 0 then [] else
      mul (const c) (mul (pow X (q % 6))
        (pow (add (add (pow X 6) V) (const (-side))) (q / 6)))) cs.length

def join (lo hi : List ℚ) : Poly :=
  add (mul (add (const 1) (neg V)) (single 0 lo)) (mul V (single 1 hi))

noncomputable def boxEval (x v : ℝ) : QuarticHilbert.Plane ℚ →+* ℝ :=
  MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) (fun i => if i = 0 then x else x^6 + v)

/-- Agreement including leading zero coefficients and the zero input polynomial. -/
theorem eval_single (x v t : ℝ) (side : ℚ) (cs : List ℚ) :
    eval x v t (single side cs) =
      boxEval x v (QuarticHilbert.edgeLift 6 side (Polynomial.ofCoeffList cs)) := by
  let p := Polynomial.ofCoeffList cs
  let term (q : ℕ) : ℝ := (cs.getD q 0 : ℝ) * (x^(q%6) * (x^6+v-side)^(q/6))
  let full := max cs.length (p.natDegree + 1)
  have extendRange (n : ℕ) (hn : n ≤ full) (hz : ∀ k, n ≤ k → term k = 0) :
      ∑ k ∈ Finset.range n, term k = ∑ k ∈ Finset.range full, term k := by
    apply Finset.sum_subset (Finset.range_mono hn)
    intro k _ hk
    exact hz k (by simpa using hk)
  calc
    _ = ∑ k ∈ Finset.range cs.length, term k := by
      rw [single,eval_finiteSum]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hc : cs.getD k 0 = 0
      · simp only [List.getD_eq_getElem?_getD] at hc
        simp [hc,eval,term]
      · simp only [List.getD_eq_getElem?_getD] at hc
        simp [hc,term,sub_eq_add_neg]
    _ = ∑ k ∈ Finset.range full, term k := extendRange _ (le_max_left ..) fun k hk => by
      simp [term,List.getElem?_eq_none hk]
    _ = ∑ k ∈ Finset.range (p.natDegree+1), term k := by
      symm
      apply extendRange _ (le_max_right ..)
      intro k hk
      have hzero := Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (n := k) (by omega)
      simp only [p,Polynomial.coeff_ofCoeffList] at hzero
      simp only [List.getD_eq_getElem?_getD] at hzero
      simp [term,hzero]
    _ = _ := by
      simp [QuarticHilbert.edgeLift,term,p,boxEval]

theorem eval_join (x v t : ℝ) (lo hi : List ℚ) :
    eval x v t (join lo hi) =
      boxEval x v (QuarticHilbert.twoEdgeLift 6 (Polynomial.ofCoeffList lo) (Polynomial.ofCoeffList hi)) := by
  simp [join,eval_single,QuarticHilbert.twoEdgeLift,QuarticHilbert.transverse,boxEval,sub_eq_add_neg]

theorem boxEval_trace (x : ℝ) (s : ℚ) (p : QuarticHilbert.Plane ℚ) :
    boxEval x s p = Polynomial.aeval x (QuarticHilbert.edgeTrace 6 s p) := by
  have h : boxEval x s = (Polynomial.aeval x).toRingHom.comp (QuarticHilbert.edgeTrace 6 s) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [boxEval,QuarticHilbert.edgeTrace]
    · intro i; fin_cases i <;> simp [boxEval,QuarticHilbert.edgeTrace]
  exact DFunLike.congr_fun h p

theorem boxEval_join_lower (x : ℝ) (lo hi : Polynomial ℚ) :
    boxEval x 0 (QuarticHilbert.twoEdgeLift 6 lo hi) = Polynomial.aeval x lo := by
  simpa [QuarticHilbert.trace_twoEdgeLift_lower] using boxEval_trace x 0 (QuarticHilbert.twoEdgeLift 6 lo hi)

theorem boxEval_join_upper (x : ℝ) (lo hi : Polynomial ℚ) :
    boxEval x 1 (QuarticHilbert.twoEdgeLift 6 lo hi) = Polynomial.aeval x hi := by
  simpa [QuarticHilbert.trace_twoEdgeLift_upper] using boxEval_trace x 1 (QuarticHilbert.twoEdgeLift 6 lo hi)

end QuarticProbe.BoxPolynomial
