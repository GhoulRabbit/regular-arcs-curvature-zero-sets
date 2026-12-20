import ArcRoot
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! Real lifts of an equicontinuous family of magnitudes. -/
namespace Arc
open Set

theorem sign_or_zero (x y : ℝ) :
    dist x y = dist |x| |y| ∨ (0 : ℝ) ∈ uIcc x y := by
  rcases le_total x 0 with hx|hx <;> rcases le_total y 0 with hy|hy
  · left
    rw [abs_of_nonpos hx,abs_of_nonpos hy,Real.dist_eq,Real.dist_eq]
    rw [show -x - -y = -(x-y) by ring, abs_neg]
  · exact Or.inr (Icc_subset_uIcc ⟨hx,hy⟩)
  · right
    rw [uIcc_comm]
    exact Icc_subset_uIcc ⟨hy,hx⟩
  · left
    rw [abs_of_nonneg hx,abs_of_nonneg hy]
theorem lift_interval {f : ℝ → ℝ} {a b ε : ℝ}
    (hf : ContinuousOn f (uIcc a b)) (he : 0 < ε)
    (hm : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, dist |f x| |f y| < ε) :
    dist (f a) (f b) < 2*ε := by
  have ha : a ∈ uIcc a b := left_mem_uIcc
  have hb : b ∈ uIcc a b := right_mem_uIcc
  rcases sign_or_zero (f a) (f b) with h|h
  · rw [h]
    linarith [hm a ha b hb]
  obtain ⟨z,hz,h0⟩ := intermediate_value_uIcc hf h
  have ha' := hm a ha z hz
  have hb' := hm b hb z hz
  rw [h0, abs_zero, Real.dist_eq, sub_zero, abs_abs] at ha' hb'
  rw [Real.dist_eq]
  linarith [abs_sub (f a) (f b)]

theorem lift_family {ι : Type*} {f : ι → ℝ → ℝ} (hf : ∀ i, Continuous (f i))
    (hm : UniformEquicontinuous (fun i x => |f i x|)) :
    UniformEquicontinuous f := by
  rw [Metric.uniformEquicontinuous_iff] at hm ⊢
  intro ε hε
  obtain ⟨δ,hd,h⟩ := hm (ε/2) (half_pos hε)
  refine ⟨δ,hd,?_⟩
  intro a b hab i
  have hk (x : ℝ) (hx : x ∈ uIcc a b) (y : ℝ) (hy : y ∈ uIcc a b) :
      dist |f i x| |f i y| < ε/2 :=
    h x y ((Real.dist_le_of_mem_uIcc hx hy).trans_lt hab) i
  linarith only [lift_interval (hf i).continuousOn (half_pos hε) hk]

end Arc

#print axioms Arc.sign_or_zero
#print axioms Arc.lift_interval
#print axioms Arc.lift_family
