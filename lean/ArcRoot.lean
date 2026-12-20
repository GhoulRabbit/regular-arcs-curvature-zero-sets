import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The repeated-root equation after smooth preparation. -/
namespace Arc
def DoubleRoot (p q r u : ℝ) : Prop :=
  u^4 + p*u^2 + q*u + r = 0 ∧ 4*u^3 + 2*p*u + q = 0

theorem repeated (p q r u : ℝ) :
    DoubleRoot p q r u ↔ q = -4*u^3 - 2*p*u ∧ r = 3*u^4 + p*u^2 := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨by linear_combination k, by linear_combination h - u*k⟩
  · rintro ⟨eq,er⟩
    rw [eq,er]
    unfold DoubleRoot
    exact ⟨by ring, by ring⟩
theorem invariants {p q r u : ℝ} (h : DoubleRoot p q r u) :
    (6*u^2+p)^2 = p^2+12*r ∧
      2*(6*u^2+p)^3 = 2*p^3-72*p*r+27*q^2 := by
  obtain ⟨h₁,h₂⟩ := (repeated ..).mp h
  rw [h₁,h₂]
  exact ⟨by ring, by ring⟩

theorem cube_unique {x y : ℝ} (h : x^3 = y^3) : x = y := by
  have h' : (x-y)*(x^2+x*y+y^2) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h₁|h₂
  · exact sub_eq_zero.mp h₁
  have : (x-y)^2 ≤ 0 := by nlinarith [sq_nonneg (x+y)]
  nlinarith [sq_nonneg (x-y)]

theorem same_square {p q r u v : ℝ} (hu : DoubleRoot p q r u)
    (hv : DoubleRoot p q r v) : u^2 = v^2 := by
  have hc : (6*u^2+p)^3 = (6*v^2+p)^3 := by
    linarith only [(invariants hu).2, (invariants hv).2]
  linarith only [cube_unique hc]

theorem two_roots {p q r u v : ℝ} (hu : DoubleRoot p q r u)
    (hv : DoubleRoot p q r v) : u = v ∨ u = -v := by
  have h : (u-v)*(u+v) = 0 := by linear_combination same_square hu hv
  rcases mul_eq_zero.mp h with h|h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

end Arc

#print axioms Arc.repeated
#print axioms Arc.invariants
#print axioms Arc.cube_unique
#print axioms Arc.same_square
#print axioms Arc.two_roots
