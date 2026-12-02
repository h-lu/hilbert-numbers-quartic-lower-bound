module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.NormNum

/-! Passing from open small-parameter bounds to consecutive positive dyadic
choices in the rational polynomial family. -/

@[expose] public section

namespace QuarticProbe

open Filter Set
open scoped Topology

/-- Every rational parameter in some positive real interval has the property. -/
def ForSmallRational (P : ℚ → Prop) : Prop := ∃ r : ℝ, 0 < r ∧ ∀ q : ℚ, 0 < q → (q:ℝ) < r → P q

namespace ForSmallRational

theorem mono {P Q : ℚ → Prop} (h : ForSmallRational P) (hq : ∀ q, 0 < q → P q → Q q) :
    ForSmallRational Q := by
  obtain ⟨r,hr,h⟩ := h
  exact ⟨r,hr,fun q h₀ hq' => hq q h₀ (h q h₀ hq')⟩

theorem of_nhds {P : ℝ → Prop} (h : ∀ᶠ q : ℝ in 𝓝 0, P q) : ForSmallRational (fun q => P (q:ℝ)) := by
  obtain ⟨r,hr,H⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨r,hr,fun q hq hq' => H ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by exact_mod_cast hq)]
  exact hq'

theorem exists_dyadic {P : ℚ → Prop} (h : ForSmallRational P) :
    ∃ k : ℕ, P ((1/2:ℚ)^k) := by
  obtain ⟨r,hr,h⟩ := h
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1/2:ℝ) < 1)
  exact ⟨k,h _ (pow_pos (by norm_num) _) (by simpa using hk)⟩

theorem exists_pos {P : ℚ → Prop} (h : ForSmallRational P) : ∃ q : ℚ, 0 < q ∧ P q := by
  obtain ⟨k,hk⟩ := h.exists_dyadic
  exact ⟨_,pow_pos (by norm_num) k,hk⟩

end ForSmallRational
end QuarticProbe
