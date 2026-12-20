import ArcGraph
import ArcRolle

/-! The endpoint sign test with arbitrary compact test coordinates.
Validity at precision n is required to be closed and increasing. -/
namespace Arc
open Set Topology BoundedContinuousFunction
variable {X I T : Type*} [MetricSpace X] [TopologicalSpace I]
    [LocallyConnectedSpace I] [CompactSpace I]
    [PseudoMetricSpace T] [CompactSpace T]

theorem endpoint_gdelta
    {R : Set (X × I × ℝ)} (hr : IsClosed R)
    {J : Set ℝ} (hj : IsCompact J) (hord : OrdConnected J)
    {G : X → I → ℝ → ℝ} (hf : ∀ p x, Fourth J (G p x))
    (h : ∀ p x y, (p,x,y) ∈ R →
      y ∈ J ∧ G p x y = 0 ∧ deriv (G p x) y = 0)
    {B : Set (X × (I →ᵇ ℝ))} (hb : IsClosed B)
    {V : ℕ → Set (X × T)} (hc : ∀ n, IsClosed (V n)) (hv : Monotone V)
    {a b : T → I} {l r : T → ℝ} (ha : Continuous a) (hb' : Continuous b)
    (hl : Continuous l) (hr' : Continuous r) :
    IsGδ {p | ∃ f : I →ᵇ ℝ, (p,f) ∈ B ∧
      (∀ x, (p,x,f x) ∈ R) ∧
      ∀ n t, (p,t) ∈ V n → (f (a t)-l t)*(f (b t)-r t) ≤ 0} := by
  let P := {w : (I →ᵇ ℝ) × T |
    (w.1 (a w.2)-l w.2)*(w.1 (b w.2)-r w.2) ≤ 0}
  have ev (s : T → I) (hs : Continuous s) :
      Continuous (fun w : (I →ᵇ ℝ) × T => w.1 (s w.2)) :=
    BoundedContinuousFunction.continuous_eval.comp
      (continuous_fst.prodMk (hs.comp continuous_snd))
  have hp : IsClosed P := isClosed_le
    (((ev a ha).sub (hl.comp continuous_snd)).mul
      ((ev b hb').sub (hr'.comp continuous_snd))) continuous_const
  have gg := graph_gdelta hr (fourth_thin hord hf h) hj hb hp hc hv
  convert gg using 1
  ext p
  simp only [mem_setOf_eq]
  exact ⟨by
    rintro ⟨f,hf',hg,ht⟩
    exact ⟨f,hf',fun x => ⟨hg x,(h p x _ (hg x)).1⟩,ht⟩,by
    rintro ⟨f,hf',hg,ht⟩
    exact ⟨f,hf',fun x => (hg x).1,ht⟩⟩

end Arc

#print axioms Arc.endpoint_gdelta
