import ArcRows

/-! Two levels of eventual vanishing give simultaneous bounds at
each fixed derivative order on one common neighbourhood. -/
namespace Arc

/-- A whole finite-order family at k,m is finite if the internal
certificate bounds i+j and each (i,j) has only finitely many windows. -/
theorem within_band {L : ℕ → ℕ → ℕ → Prop}
    (cap : ∃ a, ∀ i j l, L i j l → i+j < a)
    (window : ∀ i j, ∃ b, ∀ l, L i j l → l ≤ b) :
    ∃ N, ∀ i j l, L i j l → i ≤ N ∧ j ≤ N ∧ l ≤ N := by
  obtain ⟨a,ha⟩ := cap
  have ob (i : ℕ) : BoundedRow (L i) := by
    refine finite_window ⟨a,fun j l h => ?_⟩ (window i)
    exact (Nat.le_add_left j i).trans (ha i j l h).le
  have rows (i : ℕ) : ∃ b, ∀ l, (∃ j, L i j l) → l ≤ b := by
    obtain ⟨_,b,h⟩ := ob i
    exact ⟨b,by rintro l ⟨j,hj⟩; exact (h j l hj).2⟩
  have first : ∃ c, ∀ i l, (∃ j, L i j l) → i ≤ c := by
    refine ⟨a,?_⟩
    rintro i l ⟨j,hj⟩
    exact (Nat.le_add_right i j).trans (ha i j l hj).le
  obtain ⟨_,b,h⟩ := finite_window first rows
  exact ⟨max a b,fun i j l hij => ⟨le_max_of_le_left
    ((Nat.le_add_right i j).trans (ha i j l hij).le),le_max_of_le_left
    ((Nat.le_add_left j i).trans (ha i j l hij).le),
    le_max_of_le_right (h i l ⟨j,hij⟩).2⟩⟩

/-- k is the order being tested, m the annulus, n the interval index. -/
theorem tail {L : ℕ → ℕ → ℕ → Prop}
    (inner : ∀ k m, ∃ N, ∀ n, L k m n → n ≤ N)
    (outer : ∀ k, ∃ M, ∀ m n, L k m n → m ≤ M) (d : ℕ) :
    ∃ N, ∀ k m n, L k m n → N < n → d < k := by
  have h (k : ℕ) : ∃ N, ∀ n, (k ≤ d ∧ ∃ m, L k m n) → n ≤ N := by
    obtain ⟨_,N,hn⟩ := finite_window (outer k) (inner k)
    exact ⟨N,by rintro n ⟨_,m,h'⟩; exact (hn m n h').2⟩
  obtain ⟨_,N,H⟩ := finite_window ⟨d,fun _ _ h' => h'.1⟩ h
  refine ⟨N,fun k m n ht hn => lt_of_not_ge fun hk => ?_⟩
  exact (not_le_of_gt hn) (H k n ⟨hk,m,ht⟩).2

end Arc

#print axioms Arc.within_band
#print axioms Arc.tail
