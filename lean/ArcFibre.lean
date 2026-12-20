import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.GDelta.UniformSpace
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Lattice.Fold

/-! A proper family of witnesses and a compact space of test parameters.
A test can be valid starting at any precision m. -/
namespace Arc
open Set

variable {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
  {f : Y → X}

def passes (V : ℕ → Set (X × T)) (P : Set (Y × T)) (f : Y → X) (x : X) : Prop :=
  ∃ y, f y = x ∧ ∀ (m : ℕ) (t : T), (x,t) ∈ V m → (y,t) ∈ P

def finiteTest (V : ℕ → Set (X × T)) (P : Set (Y × T)) (f : Y → X) (x : X) : Prop :=
  ∀ (m n : ℕ) (t : Fin n → T), (∀ i, (x,t i) ∈ V m) →
    ∃ y, f y = x ∧ ∀ i, (y,t i) ∈ P
theorem compact_tests (hf : IsProperMap f) {V : ℕ → Set (X × T)}
    {P : Set (Y × T)} (hp : IsClosed P) (hv : Monotone V) (x : X) :
    passes V P f x ↔ finiteTest V P f x := by
  classical
  constructor
  · rintro ⟨y,hy,h⟩ m n t ht
    exact ⟨y,hy,fun i => h m (t i) (ht i)⟩
  intro H
  by_contra hn
  let A := {v : ℕ × T // (x,v.2) ∈ V v.1}
  let U (a : A) := {y : Y | (y, a.val.2) ∉ P}
  have ho : ∀ a, IsOpen (U a) := fun _ =>
    hp.isOpen_compl.preimage (continuous_id.prodMk continuous_const)
  have hsub : f ⁻¹' {x} ⊆ ⋃ a, U a := by
    intro y hy
    by_contra h
    apply hn
    refine ⟨y,hy,fun m t ht => ?_⟩
    by_contra hyt
    exact h (mem_iUnion.mpr ⟨⟨(m,t),ht⟩,hyt⟩)

  obtain ⟨s,hs⟩ := (hf.isCompact_preimage (isCompact_singleton (x := x))).elim_finite_subcover U ho hsub
  let e := (Fintype.equivFin ↥s).symm
  let m := s.sup (fun a => a.val.1)
  have hh (i : Fin (Fintype.card ↥s)) : (x,(e i).val.val.2) ∈ V m :=
    hv (Finset.le_sup (f := fun a : A => a.val.1) (e i).property) (e i).val.property
  obtain ⟨y,hy,hyp⟩ := H m _ (fun i => (e i).val.val.2) hh
  obtain ⟨a, ha, hya⟩ := mem_iUnion₂.mp (hs (show y ∈ f ⁻¹' {x} from hy))
  obtain ⟨i,hi⟩ := e.surjective ⟨a,ha⟩
  have hh' := hyp i
  rw [hi] at hh'
  exact hya hh'

end Arc

#print axioms Arc.compact_tests
