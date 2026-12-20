import ArcRoot
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-! An equicontinuity criterion requiring no derivatives or choice of
a continuous root. It suffices to exclude three equally spaced values. -/
namespace Arc
open Filter Set Topology
variable {X I : Type*}

def Thin (R : Set (X × I × ℝ)) : Prop :=
  ∀ p x a b, (p,x,a) ∈ R → (p,x,b) ∈ R → (p,x,(a+b)/2) ∈ R → a = b

theorem thin_of_two {R : Set (X × I × ℝ)}
    (h : ∀ p x a b c, (p,x,a) ∈ R → (p,x,b) ∈ R → (p,x,c) ∈ R →
      a=b ∨ a=c ∨ b=c) : Thin R := by
  intro p x a b ha hb hc
  rcases h p x a b _ ha hb hc with t|t|t <;> linarith

variable [TopologicalSpace X] [TopologicalSpace I]
    {R : Set (X × I × ℝ)}

theorem thin_near [CompactSpace X] (hr : IsClosed R) (hh : Thin R)
    {J : Set ℝ} (hj : IsCompact J) (x : I) {ε : ℝ} (he : 0 < ε) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, ∀ p, ∀ a ∈ J, ∀ b ∈ J,
      (p,x,a) ∈ R → (p,y,b) ∈ R → (p,z,(a+b)/2) ∈ R → dist a b < ε := by
  letI : CompactSpace J := isCompact_iff_compactSpace.mp hj
  let B := {w : (I × I) × X × J × J |
    (w.2.1, x, (w.2.2.1 : ℝ)) ∈ R ∧
    (w.2.1, w.1.1, (w.2.2.2 : ℝ)) ∈ R ∧
    (w.2.1, w.1.2, ((w.2.2.1 : ℝ) + (w.2.2.2 : ℝ))/2) ∈ R ∧
    ε ≤ dist (w.2.2.1 : ℝ) (w.2.2.2 : ℝ)}
  have hc : IsClosed B := by
    unfold B
    simp only [setOf_and]
    refine (hr.preimage ?_).inter ((hr.preimage ?_).inter
      ((hr.preimage ?_).inter (isClosed_le continuous_const ?_))) <;> fun_prop
  have hcl := isClosedMap_fst_of_compactSpace _ hc
  have hn : (x,x) ∈ (Prod.fst '' B)ᶜ := by
    rintro ⟨⟨⟨y,z⟩,p,a,b⟩,⟨ha,hb,hm,hd⟩,h⟩
    change (y,z) = (x,x) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    have h' := hh p _ a b ha hb hm
    change ε ≤ dist (a : ℝ) (b : ℝ) at hd
    rw [h', dist_self] at hd
    exact (not_le_of_gt he) hd
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (hcl.isOpen_compl.mem_nhds hn)
  refine ⟨U ∩ V,inter_mem hU hV,?_⟩
  intro y hy z hz p a ha b hb h₁ h₂ h₃
  exact lt_of_not_ge fun h =>
    hUV (show (y,z) ∈ U ×ˢ V from ⟨hy.1,hz.2⟩)
      ⟨((y,z),p,⟨a,ha⟩,⟨b,hb⟩),⟨h₁,h₂,h₃,h⟩,rfl⟩

end Arc

#print axioms Arc.thin_of_two
#print axioms Arc.thin_near
