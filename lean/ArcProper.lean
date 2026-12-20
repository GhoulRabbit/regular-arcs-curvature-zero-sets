import ArcEq
import Mathlib.Topology.Sequences

/-! A closed set of graph witnesses may impose other closed conditions
as well. Its projection is proper for general metrizable data. -/
namespace Arc
open Set Topology BoundedContinuousFunction
variable {X I : Type*} [MetricSpace X] [TopologicalSpace I]
    [LocallyConnectedSpace I] [CompactSpace I] {R : Set (X × I × ℝ)}
    {A : Set (X × (I →ᵇ ℝ))} {J : Set ℝ}

def graphParam (A : Set (X × (I →ᵇ ℝ))) : A → X := fun w => w.val.1

theorem compact_graphs (hr : IsClosed R) (hh : Thin R) (hj : IsCompact J)
    (ha : IsClosed A)
    (hg : ∀ w ∈ A, ∀ x, (w.1,x,w.2 x) ∈ R ∧ w.2 x ∈ J)
    {K : Set X} (hk : IsCompact K) : IsCompact (A ∩ Prod.fst ⁻¹' K) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let R' : Set (K × I × ℝ) := {w | ((w.1 : X),w.2) ∈ R}
  have hr' : IsClosed R' := hr.preimage
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hh' : Thin R' := fun p => hh p.val
  let S := Prod.snd '' (A ∩ Prod.fst ⁻¹' K)
  have hs : ∀ f : S, ∃ p, ∀ x, (p,x,f.val x) ∈ R' ∧ f.val x ∈ J := by
    rintro ⟨f,⟨w,⟨hw,hK⟩,rfl⟩⟩
    exact ⟨⟨w.1,hK⟩,hg w hw⟩
  have he : Equicontinuous ((↑) : S → I → ℝ) :=
    thin_equicontinuous hr' hh' hj (fun f => f.val.continuous) hs
  have hJ : ∀ f : I →ᵇ ℝ, ∀ x : I, f ∈ S → f x ∈ J := by
    intro f x hf
    obtain ⟨_,hp⟩ := hs ⟨f,hf⟩
    exact (hp x).2
  have cs : IsCompact (closure S) := arzela_ascoli J hj S hJ he
  refine (hk.prod cs).of_isClosed_subset
    (ha.inter (hk.isClosed.preimage continuous_fst)) ?_
  intro w hw
  exact ⟨hw.2,subset_closure ⟨w,hw,rfl⟩⟩

theorem proper_target_metric {Z : Type*} [TopologicalSpace Z] {f : Z → X}
    (hc : Continuous f) (pre : ∀ K, IsCompact K → IsCompact (f ⁻¹' K)) :
    IsProperMap f := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨hc,?_,fun x => pre {x} isCompact_singleton⟩
  intro C hC
  apply isSeqClosed_iff_isClosed.mp
  intro s x hs hx
  have h := (((pre _ hx.isCompact_insert_range).inter_left hC).image hc).isClosed
  have hall : ∀ n, s n ∈ f '' (C ∩ f ⁻¹' insert x (range s)) := by
    intro n
    obtain ⟨z,hz,h'⟩ := hs n
    exact ⟨z,⟨hz,Or.inr ⟨n,h'.symm⟩⟩,h'⟩
  obtain ⟨z,hz,h'⟩ := h.mem_of_tendsto hx (Filter.Eventually.of_forall hall)
  exact ⟨z,hz.1,h'⟩

theorem proper_graphs (hr : IsClosed R) (hh : Thin R) (hj : IsCompact J)
    (ha : IsClosed A)
    (hg : ∀ w ∈ A, ∀ x, (w.1,x,w.2 x) ∈ R ∧ w.2 x ∈ J) :
    IsProperMap (graphParam A) := by
  refine proper_target_metric (continuous_fst.comp continuous_subtype_val) ?_
  intro K hk
  have h := ha.isProperMap_subtypeVal.isCompact_preimage
    (compact_graphs hr hh hj ha hg hk)
  have e : (graphParam A ⁻¹' K) =
      ((↑) : A → _) ⁻¹' (A ∩ Prod.fst ⁻¹' K) := by
    ext w
    exact ⟨fun h' => ⟨w.property,h'⟩,fun h' => h'.2⟩
  rw [e]
  exact h

end Arc

#print axioms Arc.compact_graphs
#print axioms Arc.proper_target_metric
#print axioms Arc.proper_graphs
