import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Lattice
import Mathlib.Data.Finset.Range

/-! Quantifiers in the differentiability construction.
The numbers i, j and l are row, stage, and window. -/
namespace Arc

def BoundedRow (L : ℕ → ℕ → Prop) : Prop :=
  ∃ a b : ℕ, ∀ j l, L j l → j ≤ a ∧ l ≤ b

theorem finite_window {L : ℕ → ℕ → Prop}
    (ha : ∃ a, ∀ j l, L j l → j ≤ a)
    (hb : ∀ j, ∃ b, ∀ l, L j l → l ≤ b) : BoundedRow L := by
  obtain ⟨a,h⟩ := ha
  choose b hb using hb
  refine ⟨a,(Finset.range (a+1)).sup b, fun j l H => ⟨h j l H, (hb j l H).trans ?_⟩⟩
  exact Finset.le_sup (f := b) (Finset.mem_range.mpr (Nat.lt_succ_of_le (h j l H)))
theorem detect {L U : ℕ → ℕ → Prop} {cert : ℕ → Prop}
    (inc : Monotone cert)
    (finite : ∀ j, ∃ b, ∀ l, L j l → l ≤ b)
    (silent : ∀ j l, L j l → ¬ cert j)
    (unitSignal : ∀ j, ¬ cert j → ∃ l, U j l)
    (pos : ∀ j l, U j l → L j l) :
    ((∃ j, cert j) ↔ BoundedRow L) ∧
      (¬ BoundedRow L ↔ ∀ j, ∃ l, U j l) := by
  have h : ((∃ j, cert j) ↔ BoundedRow L) := by
    constructor
    · rintro ⟨k,hk⟩
      refine finite_window ⟨k,fun j l H => ?_⟩ finite
      exact le_of_not_gt (fun hj => silent j l H (inc hj.le hk))
    · rintro ⟨k,_,H⟩
      by_contra hn
      obtain ⟨l,hl⟩ := unitSignal (k+1) (fun hc => hn ⟨_,hc⟩)
      exact (Nat.not_succ_le_self k) (H _ _ (pos _ _ hl)).1
  refine ⟨h,fun hn j => unitSignal j (fun hj => hn (h.mp ⟨_,hj⟩)),?_⟩
  intro hu hb
  obtain ⟨k,_,H⟩ := hb
  obtain ⟨l,hl⟩ := hu (k+1)
  exact (Nat.not_succ_le_self k) (H _ _ (pos _ _ hl)).1

end Arc

#print axioms Arc.finite_window
#print axioms Arc.detect
