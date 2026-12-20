import ArcSlope

namespace Arc
open Set Filter Topology

/-- The Lipschitz remainder in §9, written in terms of secants. -/
def Controls (s : Set ℝ) (f F : ℝ → ℝ) (eps : ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, y ≠ x → dist (slope f x y) (slope F x y) ≤ eps

variable {s : Set ℝ} {f F g G : ℝ → ℝ} {x a b e d : ℝ}
theorem compare [NeBot (𝓝[s \ {x}] x)] (hx : x ∈ s)
    (hf : ContinuousWithinAt f s x) (hg : ContinuousWithinAt g s x)
    (ha : ∀ y ∈ s, |f y| = |g y|) (hF : HasDerivWithinAt F a s x)
    (hG : HasDerivWithinAt G b s x) (h1 : Controls s f F e) (h2 : Controls s g G d) :
    dist |a| |b| ≤ e+d := by
  apply le_of_tendsto (((hasDerivWithinAt_iff_tendsto_slope.mp hF).abs).dist
    (hasDerivWithinAt_iff_tendsto_slope.mp hG).abs)
  filter_upwards [equal_abs_slopes hf hg hx ha,self_mem_nhdsWithin] with y he hy
  have hl := h1 x hx y hy.1 hy.2
  have hr := h2 x hx y hy.1 hy.2
  have step {u v k : ℝ} (h : dist u v ≤ k) : dist |u| |v| ≤ k := by
    rw [Real.dist_eq] at h ⊢
    exact (abs_abs_sub_abs_le u v).trans h
  change dist |slope F x y| |slope G x y| ≤ e+d
  refine (dist_triangle _ |slope f x y| _).trans (add_le_add ?_ ?_)
  · rw [dist_comm]
    exact step hl
  · rw [he]
    exact step hr

end Arc

#print axioms Arc.compare
