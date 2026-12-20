import ArcRoot

/-! The restriction of the lowest homogeneous form to X = 1 has
degree at most four. The coefficient of degree four may be zero. -/
namespace Arc
structure Form where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ

namespace Form
noncomputable section

def atSlope (P : Form) (x : ℝ) : ℝ :=
  P.a + P.b*x + P.c*x^2 + P.d*x^3 + P.e*x^4

def vertical (P : Form) (x : ℝ) : ℝ :=
  P.b + 2*P.c*x + 3*P.d*x^2 + 4*P.e*x^3

theorem split (P : Form) {u v : ℝ} (h : u ≠ v)
    (fu : P.atSlope u = 0) (gu : P.vertical u = 0)
    (fv : P.atSlope v = 0) (gv : P.vertical v = 0) (x : ℝ) :
    P.atSlope x = P.e*(x-u)^2*(x-v)^2 := by
  unfold atSlope at fu fv ⊢
  unfold vertical at gu gv
  have h0 : u-v ≠ 0 := sub_ne_zero.mpr h
  have hd : P.d+2*(u+v)*P.e = 0 := by
    apply (mul_eq_zero.mp (show (u-v)^3*(P.d+2*(u+v)*P.e)=0 from ?_)).resolve_left
      (pow_ne_zero _ h0)
    linear_combination (u-v)*gu + (u-v)*gv - 2*fu + 2*fv
  have hc : P.c - (u^2+4*u*v+v^2)*P.e = 0 := by
    have t : (u-v)*(2*(P.c - (u^2+4*u*v+v^2)*P.e)) = 0 := by
      linear_combination gu - gv - 3*(u^2-v^2)*hd
    linarith only [(mul_eq_zero.mp t).resolve_left h0]
  linear_combination fu + (x-u)*gu + (x-u)^2*hc + (x-u)^2*(x+2*u)*hd

theorem separates (P : Form) {u v w : ℝ}
    (fu : P.atSlope u = 0) (gu : P.vertical u = 0)
    (fv : P.atSlope v = 0) (gv : P.vertical v = 0)
    (hne : ∃ x : ℝ, P.atSlope x ≠ 0)
    (hu : u < w) (hv : w < v) : P.e ≠ 0 ∧ P.atSlope w ≠ 0 := by
  have H := split P (ne_of_lt (hu.trans hv)) fu gu fv gv
  have h : P.e ≠ 0 := by
    obtain ⟨x,hx⟩ := hne
    intro ho
    apply hx
    rw [H x,ho]; ring
  refine ⟨h, ?_⟩
  rw [H w]
  exact mul_ne_zero (mul_ne_zero h (pow_ne_zero _ (sub_ne_zero.mpr hu.ne')))
    (pow_ne_zero _ (sub_ne_zero.mpr hv.ne))

end
end Form
end Arc

#print axioms Arc.Form.split
#print axioms Arc.Form.separates
