import ArcControl
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Arc
open Set Filter Topology

theorem sample_between {F p : ℝ → ℝ} {x y : ℝ}
    (h : ∀ t ∈ uIcc x y, HasDerivAt F (p t) t) (hne : y ≠ x) :
    ∃ z ∈ uIcc x y, p z = slope F x y := by
  have aux {a b : ℝ} (hab : a < b) (H : ∀ t ∈ uIcc a b, HasDerivAt F (p t) t) :
      ∃ z ∈ uIcc a b, p z = slope F a b := by
    rw [uIcc_of_le hab.le] at H ⊢
    obtain ⟨z,hz,hp⟩ := exists_hasDerivAt_eq_slope F p hab
      (fun t ht => (H t ht).continuousAt.continuousWithinAt)
      (fun t ht => H t (Ioo_subset_Icc_self ht))
    exact ⟨z,Ioo_subset_Icc_self hz,by rw [slope_def_field]; exact hp⟩
  rcases lt_or_gt_of_ne hne with hy|hy
  · rw [uIcc_comm,slope_comm]
    exact aux hy (by rwa [uIcc_comm])
  exact aux hy h

end Arc

#print axioms Arc.sample_between
