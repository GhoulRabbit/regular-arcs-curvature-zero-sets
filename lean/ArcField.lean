import ArcRoot
import Mathlib.Algebra.Field.Subfield.Basic

/-! Descent of a repeated root in any characteristic-zero overfield. -/
namespace Arc
variable {L : Type*} [Field L] {S : Subfield L}

theorem powers {z : L} (h₂ : z^2 ∈ S) (h₃ : z^3 ∈ S) : z ∈ S := by
  by_cases h : z = 0
  · rw [h]
    exact S.zero_mem
  have e : z^3 / z^2 = z := by field_simp; ring
  rw [← e]
  exact S.div_mem h₃ h₂

theorem linear_vanish {z a b : L} (h : z ∉ S) (ha : a ∈ S) (hb : b ∈ S)
    (he : a + b*z = 0) : a = 0 ∧ b = 0 := by
  by_cases h₁ : b = 0
  · simpa [h₁] using he
  have h₂ : z = -a / b := by
    rw [eq_div_iff h₁]
    linear_combination he
  exact (h (h₂.symm ▸ S.div_mem (S.neg_mem ha) hb)).elim
variable [CharZero L]

theorem square_descends {p q r z : L} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    (h : z^4 + p*z^2+q*z+r = 0) (k : 4*z^3+2*p*z+q=0) : z^2 ∈ S := by
  have hr' : r = 3*z^4+p*z^2 := by linear_combination h - z*k
  have hq' : q = -4*z^3-2*p*z := by linear_combination k
  have m : 6*z^2+p ∈ S := by
    apply powers
    · rw [show (6*z^2+p)^2 = p^2+12*r by rw [hr']; ring]
      exact S.add_mem (S.pow_mem hp _) (S.mul_mem (ofNat_mem S 12) hr)
    · have hc : (6*z^2+p)^3 = p^3-36*p*r+27*q^2/2 := by
        rw [hr',hq']
        ring
      rw [hc]
      exact S.add_mem (S.sub_mem (S.pow_mem hp _) (S.mul_mem (S.mul_mem
        (ofNat_mem S 36) hp) hr)) (S.div_mem (S.mul_mem (ofNat_mem S 27)
        (S.pow_mem hq _)) (ofNat_mem S 2))
  have hc : (6*z^2+p-p)/6 = z^2 := by ring
  exact hc ▸ S.div_mem (S.sub_mem m hp) (ofNat_mem S 6)

theorem nonsplit {p q r z : L} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    (h : z^4 + p*z^2+q*z+r = 0) (k : 4*z^3+2*p*z+q=0) (hz : z ∉ S) :
    q = 0 ∧ p = -2*z^2 ∧ r = (z^2)^2 := by
  have hm := square_descends hp hq hr h k
  obtain ⟨a,b⟩ := linear_vanish hz hq
    (S.add_mem (S.mul_mem (ofNat_mem S 4) hm) (S.mul_mem (ofNat_mem S 2) hp))
    (by linear_combination k)
  refine ⟨a,by linear_combination b/2,?_⟩
  linear_combination h - z*a - z^2*b/2


theorem eliminate {p q r z a b c d : L} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    (h : z^4 + p*z^2+q*z+r = 0) (k : 4*z^3+2*p*z+q=0) (hz : z ∉ S)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (he : a+b*z+c*z^2+d*z^3=0) : a-c*p/2=0 ∧ b-d*p/2=0 := by
  have hm := square_descends hp hq hr h k
  obtain ⟨e₁,e₂⟩ := linear_vanish hz (S.add_mem ha (S.mul_mem hc hm))
    (S.add_mem hb (S.mul_mem hd hm)) (by linear_combination he)
  rw [(nonsplit hp hq hr h k hz).2.1]
  exact ⟨by linear_combination e₁,by linear_combination e₂⟩

end Arc

#print axioms Arc.powers
#print axioms Arc.linear_vanish
#print axioms Arc.square_descends
#print axioms Arc.nonsplit
#print axioms Arc.eliminate
