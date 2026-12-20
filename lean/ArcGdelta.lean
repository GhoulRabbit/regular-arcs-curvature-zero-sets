import ArcOpen
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! The crossing criterion is a Gδ set under properness of the family
of continuous selections and closedness of validity and passing. -/
namespace Arc
open Set
variable {X Y T : Type*} [PseudoMetricSpace X] [TopologicalSpace Y] [PseudoMetricSpace T]
    [CompactSpace T]

theorem crossing_gdelta {f : Y → X} (hf : IsProperMap f)
    {V : ℕ → Set (X × T)} {P : Set (Y × T)} (hp : IsClosed P)
    (hc : ∀ n, IsClosed (V n)) (hv : Monotone V) :
    IsGδ {x | passes V P f x} := by
  have hh : {x | passes V P f x} =
      ⋂ (m : ℕ) (n : ℕ), {x | ∀ t : Fin n → T,
        (∀ i, (x,t i) ∈ V m) → ∃ y, f y = x ∧ ∀ i, (y,t i) ∈ P} := by
    ext x
    simp only [mem_iInter, mem_setOf_eq, compact_tests hf hp hv, finiteTest]
  rw [hh]
  apply IsGδ.iInter
  intro m
  apply IsGδ.iInter
  intro n
  let A := {a : X × (Fin n → T) | ∀ i, (a.1,a.2 i) ∈ V m}
  let B := {a : X × (Fin n → T) | ∃ y, f y = a.1 ∧ ∀ i, (y,a.2 i) ∈ P}
  have ha : IsClosed A := by
    unfold A
    rw [setOf_forall]
    exact isClosed_iInter fun i => (hc m).preimage
      (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  have hb : IsClosed B := feasible_closed hf hp n
  have h := compact_forall (ha.isOpen_compl.isGδ.union hb.isGδ)
  simpa only [A,B,mem_union,mem_compl_iff,mem_setOf_eq, ← imp_iff_not_or] using h

end Arc

#print axioms Arc.crossing_gdelta
