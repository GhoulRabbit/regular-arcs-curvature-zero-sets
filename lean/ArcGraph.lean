import ArcProper
import ArcGdelta

/-! Existence of a continuous selection passing every valid test
is G-delta in the data when fibres have no nontrivial arithmetic triple. -/
namespace Arc
open Set Topology BoundedContinuousFunction
variable {X I T : Type*} [MetricSpace X] [TopologicalSpace I]
    [LocallyConnectedSpace I] [CompactSpace I]
    [PseudoMetricSpace T] [CompactSpace T]
    {R : Set (X × I × ℝ)} {B : Set (X × (I →ᵇ ℝ))} {J : Set ℝ}

def Selections (R : Set (X × I × ℝ)) (J : Set ℝ) (B : Set (X × (I →ᵇ ℝ))) :
    Set (X × (I →ᵇ ℝ)) :=
  B ∩ {w | ∀ x, (w.1,x,w.2 x) ∈ R ∧ w.2 x ∈ J}

omit [LocallyConnectedSpace I] [CompactSpace I] in
theorem closed_selections (hr : IsClosed R) (hj : IsClosed J)
    (hb : IsClosed B) : IsClosed (Selections R J B) := by
  refine hb.inter ?_
  rw [setOf_forall]
  apply isClosed_iInter
  intro x
  have ev : Continuous (fun w : X × (I →ᵇ ℝ) => w.2 x) :=
    BoundedContinuousFunction.continuous_eval_const.comp continuous_snd
  exact (hr.preimage (continuous_fst.prodMk (continuous_const.prodMk ev))).inter
    (hj.preimage ev)
theorem graph_gdelta (hr : IsClosed R) (hh : Thin R) (hj : IsCompact J)
    (hb : IsClosed B) {V : ℕ → Set (X × T)} {P : Set ((I →ᵇ ℝ) × T)}
    (hp : IsClosed P) (hc : ∀ n, IsClosed (V n)) (hv : Monotone V) :
    IsGδ {p | ∃ f : I →ᵇ ℝ, (p,f) ∈ B ∧
      (∀ x, (p,x,f x) ∈ R ∧ f x ∈ J) ∧
      ∀ n t, (p,t) ∈ V n → (f,t) ∈ P} := by
  let A := Selections R J B
  have hA : IsProperMap (graphParam A) :=
    proper_graphs hr hh hj (closed_selections hr hj.isClosed hb) (fun _ h => h.2)
  let Q : Set (A × T) := {w | (w.1.val.2,w.2) ∈ P}
  have hQ : IsClosed Q := hp.preimage
    ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  have h := crossing_gdelta hA hQ hc hv
  convert h using 1
  ext p
  simp only [mem_setOf_eq,passes]
  constructor
  · rintro ⟨f,hf,hg,ht⟩
    exact ⟨⟨(p,f),hf,hg⟩,rfl,ht⟩
  · rintro ⟨⟨⟨q,f⟩,hf,hg⟩,he,ht⟩
    change q = p at he
    subst q
    exact ⟨f,hf,hg,ht⟩

end Arc

#print axioms Arc.closed_selections
#print axioms Arc.graph_gdelta
