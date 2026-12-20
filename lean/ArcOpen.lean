import ArcFibre

namespace Arc
open Set

variable {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace T]

theorem compact_forall [CompactSpace T] {B : Set (X × T)} (hb : IsGδ B) :
    IsGδ {x : X | ∀ t : T, (x,t) ∈ B} := by
  obtain ⟨U,hu,rfl⟩ := hb.eq_iInter_nat
  have hs : {x : X | ∀ t : T, (x,t) ∈ ⋂ i, U i} =
      ⋂ i, ((Prod.fst '' (U i)ᶜ)ᶜ : Set X) := by
    ext x
    simp [Set.mem_iInter, Set.mem_image]
    exact forall_comm
  rw [hs]
  exact IsGδ.iInter_of_isOpen fun i =>
    (isClosedMap_fst_of_compactSpace _ (hu i).isClosed_compl).isOpen_compl

theorem feasible_closed {f : Y → X} (hf : IsProperMap f)
    {P : Set (Y × T)} (hp : IsClosed P) (n : ℕ) :
    IsClosed {a : X × (Fin n → T) | ∃ y, f y = a.1 ∧ ∀ i, (y,a.2 i) ∈ P} := by
  let B := {a : Y × (Fin n → T) | ∀ i, (a.1,a.2 i) ∈ P}
  have hb : IsClosed B := by
    unfold B
    rw [setOf_forall]
    exact isClosed_iInter fun i => hp.preimage
      (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  have e : {a : X × (Fin n → T) | ∃ y, f y = a.1 ∧ ∀ i, (y,a.2 i) ∈ P} =
      Prod.map f id '' B := by
    ext ⟨x,t⟩
    constructor
    · rintro ⟨y,rfl,hy⟩
      exact ⟨(y,t),hy,rfl⟩
    · rintro ⟨⟨y,u⟩,hy,h⟩
      change (f y,u) = (x,t) at h
      cases h
      exact ⟨y,rfl,hy⟩
  rw [e]
  exact hf.universally_closed _ _ hb

end Arc

#print axioms Arc.compact_forall
#print axioms Arc.feasible_closed
