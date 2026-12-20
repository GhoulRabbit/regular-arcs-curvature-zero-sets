import ArcThin
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

namespace Arc
open Set Filter Topology
variable {X I : Type*} [TopologicalSpace X] [TopologicalSpace I]
    [LocallyConnectedSpace I] {R : Set (X × I × ℝ)}

theorem thin_equicontinuous [CompactSpace X] (hr : IsClosed R) (hh : Thin R)
    {J : Set ℝ} (hj : IsCompact J) {ι : Type*} {F : ι → I → ℝ}
    (hc : ∀ i, Continuous (F i))
    (hg : ∀ i, ∃ p, ∀ x, (p,x,F i x) ∈ R ∧ F i x ∈ J) :
    Equicontinuous F := by
  intro x
  rw [Metric.equicontinuousAt_iff_right]
  intro ε he
  obtain ⟨U,hU,h⟩ := thin_near hr hh hj x he
  obtain ⟨V,hv,ho,hx,hc'⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp ‹LocallyConnectedSpace I› x U hU
  filter_upwards [ho.mem_nhds hx] with y hy i
  obtain ⟨p,hp⟩ := hg i
  have hm : (F i x + F i y)/2 ∈ F i '' V := by
    rcases le_total (F i x) (F i y) with t|t
    · exact hc'.isPreconnected.intermediate_value hx hy (hc i).continuousOn
        ⟨by linarith,by linarith⟩
    · exact hc'.isPreconnected.intermediate_value hy hx (hc i).continuousOn
        ⟨by linarith,by linarith⟩
  obtain ⟨z,hz,heq⟩ := hm
  refine h y (hv hy) z (hv hz) p _ (hp x).2 _ (hp y).2 (hp x).1 (hp y).1 ?_
  rw [← heq]
  exact (hp z).1

end Arc

#print axioms Arc.thin_equicontinuous
