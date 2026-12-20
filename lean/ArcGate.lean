import ArcFirst
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic

/-! For first entry at 2j only the j-th condition can force the
opposite sign on the left eventually.  The bound works for all
larger indices simultaneously. -/
namespace Arc
open Filter Set Topology

def Forces (τ e : ℕ → ℝ) (K : ℕ → ℕ → Prop) (m i : ℕ) : Prop :=
  0 < i ∧ i ≤ m ∧ 0 < τ (2*i) ∧ τ (2*i-1) < e m ∧ ¬ K i m

theorem forced_sign {X : Type*} {U : ℕ → Set X} {x : X}
    {τ e : ℕ → ℝ} {K : ℕ → ℕ → Prop} {j : ℕ}
    (ht : Monotone τ) (htU : ∀ n, 0 < τ n ↔ x ∈ U n)
    (he : Tendsto e atTop (𝓝 0)) (he' : ∀ᶠ n in atTop, 0 < e n)
    (hk : ∀ i, Monotone (K i)) (hj : 0 < j)
    (hf : First U x (2*j)) :
    ∀ᶠ m in atTop, ∀ i, Forces τ e K m i ↔ i = j ∧ ¬ ∃ l, K j l := by
  have hp := (htU _).mpr hf.1
  have hs : τ (2*j-1) ≤ 0 :=
    le_of_not_gt (fun h => hf.2 _ (by omega) ((htU _).mp h))
  have cert : ∀ᶠ m in atTop, (∃ l, K j l) → K j m := by
    by_cases h : ∃ l, K j l
    · obtain ⟨l,hl⟩ := h
      exact (eventually_ge_atTop l).mono fun _ hm _ => hk j hm hl
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [cert, he.eventually (gt_mem_nhds hp), he', eventually_ge_atTop j]
    with m hc hlt hpos hm i
  constructor
  · rintro ⟨_,_,hi,hs',hn⟩
    have eq : i = j := by
      rcases lt_trichotomy i j with h|h|h
      · exact (hf.2 _ (by omega) ((htU _).mp hi)).elim
      · exact h
      · exact (not_lt_of_ge (ht (show 2*j ≤ 2*i-1 by omega))
          (lt_trans hs' hlt)).elim
    subst i
    exact ⟨rfl,fun h => hn (hc h)⟩
  · rintro ⟨rfl,h⟩
    exact ⟨hj,hm,hp,hs.trans_lt hpos,fun hl => h ⟨m,hl⟩⟩

end Arc

#print axioms Arc.forced_sign
