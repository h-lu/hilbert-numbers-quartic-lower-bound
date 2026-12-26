module

public import QuarticHilbert.OvalFlight

public section

open Set Function QuarticHilbert.Oval

/-- A concrete, noncircular physical oval. The rational polynomial multiplier
1+x² changes its physical speed. Its first hit of the lower section closes the orbit. -/
theorem degreeSixShearExample :
    ∃ T > 0, ∃ γ : ℝ → Point,
      γ 0 = lowerPoint (1/8) ∧ range γ = physicalOval 6 (1/8) ∧
      (∀ t, HasDerivAt γ ((1 + (γ t).1^2) • hamiltonian 6 (γ t)) t) ∧
      IsLeast {s : ℝ | 0 < s ∧ Periodic γ s} T ∧
      IsLeast {s : ℝ | 0 < s ∧ γ s ∈ lowerSection} T ∧
      (∀ t ∈ Ioo 0 T, γ t ∉ closure lowerSection) ∧ (∃ t, γ t ≠ γ 0) :=
  exists_regular_oval_flight (by decide) (by norm_num) (by norm_num)
    (fun p => 1 + p.1^2) (by fun_prop) (fun p _ => by positivity)

#print axioms degreeSixShearExample
