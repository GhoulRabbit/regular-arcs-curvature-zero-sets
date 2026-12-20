import ArcMean

/-! A uniform limit of the approximating derivatives is the derivative
of the pointwise limit, with the errors controlled on secants. -/
namespace Arc
open Set Filter Topology

theorem recover_deriv {s : Set ℝ} (hseg : ∀ x ∈ s, ∀ y ∈ s, uIcc x y ⊆ s)
    {f F P : ℕ → ℝ → ℝ} {v p : ℝ → ℝ} {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hc : ∀ n, Controls s (f n) (F n) (e n))
    (hF : ∀ n, ∀ t ∈ s, HasDerivAt (F n) (P n t) t)
    (hv : ∀ t ∈ s, Tendsto (fun n => f n t) atTop (𝓝 (v t)))
    (hu : TendstoUniformlyOn P p atTop s) (hp : ContinuousOn p s) :
    ∀ x ∈ s, HasDerivWithinAt v (p x) s x := by
  intro x hx
  rw [hasDerivWithinAt_iff_tendsto_slope,Metric.tendsto_nhds]
  intro ε hε
  have he4 : 0 < ε/4 := by linarith
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp (hp x hx) _ he4
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ)] with y hy hy'
  have hne : y ≠ x := hy.2
  have hsl : Tendsto (fun n => slope (f n) x y) atTop (𝓝 (slope v x y)) := by
    simp only [slope_def_field]
    exact ((hv y hy.1).sub (hv x hx)).div_const _
  have ht : Tendsto (fun n => dist (slope (f n) x y) (p x)) atTop
      (𝓝 (dist (slope v x y) (p x))) := hsl.dist tendsto_const_nhds
  refine lt_of_le_of_lt (b := 3*(ε/4)) (le_of_tendsto ht ?_) (by linarith)
  filter_upwards [he.eventually (gt_mem_nhds he4),
    Metric.tendstoUniformlyOn_iff.mp hu _ he4] with n hn hun
  have seg := hseg x hx y hy.1
  obtain ⟨z,hz,hm⟩ := sample_between (fun t h => hF n t (seg h)) hne
  have hd' := hd (seg hz) (by
    rw [dist_comm]
    exact (Real.dist_left_le_of_mem_uIcc hz).trans_lt (by rw [dist_comm]; exact hy'))
  have hc' := hc n x hx y hy.1 hne
  rw [← hm] at hc'
  have hu' := hun z (seg hz)
  rw [dist_comm] at hu'
  change e n < ε/4 at hn
  linarith only [hc',hn,hu',hd',dist_triangle (slope (f n) x y) (P n z) (p x),
    dist_triangle (P n z) (p z) (p x),dist_comm (p x) (p z)]

end Arc

#print axioms Arc.recover_deriv
