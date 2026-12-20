import Mathlib.Topology.Basic
import Mathlib.Data.Set.Lattice
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Ring.Parity

namespace Arc
open Set

def First {X : Type*} (V : ℕ → Set X) (x : X) (n : ℕ) : Prop :=
  x ∈ V n ∧ ∀ k, k < n → x ∉ V k

def OddEntry {X : Type*} (V : ℕ → Set X) (x : X) : Prop :=
  ∃ n, First V x n ∧ Odd n
variable {X ι : Type*} {V : ι → ℕ → Set X} {x : X} {n : ℕ}

theorem unique_first {U : ℕ → Set X} {a b : ℕ} (ha : First U x a) (hb : First U x b) :
    a = b := by
  rcases lt_trichotomy a b with h|h|h
  · exact (hb.2 a h ha.1).elim
  · exact h
  · exact (ha.2 b h hb.1).elim

theorem chart_first (h : First (fun k => ⋃ i, V i k) x n) :
    ∃ i, First (V i) x n := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp h.1
  exact ⟨i,hi,fun j hj h' => h.2 j hj (mem_iUnion.mpr ⟨i,h'⟩)⟩

theorem parity_glue (U : ι → Set X) (A : Set X)
    (cover : ∀ y, ∃ i, y ∈ U i) (loc : ∀ i k, V i k ⊆ U i)
    (agree : ∀ i y, y ∈ U i → (y ∈ A ↔ OddEntry (V i) y)) :
    x ∈ A ↔ OddEntry (fun k => ⋃ i, V i k) x := by
  classical
  constructor
  · intro ha
    obtain ⟨i,hi⟩ := cover x
    obtain ⟨m,h₁,_⟩ := (agree i x hi).mp ha
    have he : ∃ k, x ∈ ⋃ j, V j k := ⟨m,mem_iUnion.mpr ⟨i,h₁.1⟩⟩
    have hf : First (fun k => ⋃ i, V i k) x (Nat.find he) :=
      ⟨Nat.find_spec he,fun _ hk => Nat.find_min he hk⟩
    obtain ⟨j,hj⟩ := chart_first hf
    obtain ⟨b,hb,ho⟩ := (agree j x (loc j _ hj.1)).mp ha
    exact ⟨_,hf,unique_first hb hj ▸ ho⟩
  · rintro ⟨k,hk,ho⟩
    obtain ⟨j,hj⟩ := chart_first hk
    exact (agree j x (loc j k hj.1)).mpr ⟨k,hj,ho⟩

theorem glue_open [TopologicalSpace X] (hv : ∀ i n, IsOpen (V i n)) (hm : ∀ i, Monotone (V i)) :
    (∀ n, IsOpen (⋃ i, V i n)) ∧ Monotone (fun n => ⋃ i, V i n) :=
  ⟨fun n => isOpen_iUnion fun i => hv i n,
    fun _ _ h => iUnion_mono fun i => hm i h⟩

end Arc

#print axioms Arc.unique_first
#print axioms Arc.chart_first
#print axioms Arc.parity_glue
#print axioms Arc.glue_open
