import ArcTest

/-! Positive lower bounds in the line test. Each point of the line,
including the contact point, may be indexed separately. -/
namespace Arc
open Set Topology BoundedContinuousFunction
variable {X I T Q : Type*} [MetricSpace X] [TopologicalSpace I]
    [LocallyConnectedSpace I] [CompactSpace I]
    [PseudoMetricSpace T] [CompactSpace T]

theorem margin_gdelta
    {R : Set (X × I × ℝ)} (hr : IsClosed R)
    {J : Set ℝ} (hj : IsCompact J) (hord : OrdConnected J)
    {G : X → I → ℝ → ℝ} (hf : ∀ p x, Fourth J (G p x))
    (h : ∀ p x y, (p,x,y) ∈ R →
      y ∈ J ∧ G p x y = 0 ∧ deriv (G p x) y = 0)
    {B : Set (X × (I →ᵇ ℝ))} (hb : IsClosed B)

    {C : Set (X × T)} (hc : IsClosed C)
    {d : T → ℝ} (hd : Continuous d)
    {L : Q → T → ℝ} (hL : ∀ q, Continuous (L q))
    {E : Q → X × T → ℝ} (hE : ∀ q, Continuous (E q))
    {a b : T → I} {l r : T → ℝ} (ha : Continuous a) (hb' : Continuous b)
    (hl : Continuous l) (hr' : Continuous r) :
    IsGδ {p | ∃ f : I →ᵇ ℝ, (p,f) ∈ B ∧
      (∀ x, (p,x,f x) ∈ R) ∧
      ∀ t, (p,t) ∈ C → 0 < d t →
        (∃ δ : ℝ, 0 < δ ∧ ∀ q, (L q t)^4 ≤ δ * |E q (p,t)|) →
        (f (a t)-l t)*(f (b t)-r t) ≤ 0} := by
  let V (n : ℕ) := {w : X × T | w ∈ C ∧
    1 ≤ (n:ℝ) * max (d w.2) 0 ∧
      ∀ q, (L q w.2)^4 ≤ (n:ℝ) * |E q w|}
  have cl (n : ℕ) : IsClosed (V n) := by
    unfold V
    rw [setOf_and,setOf_and,setOf_forall]
    refine hc.inter ((isClosed_le continuous_const ?_).inter (isClosed_iInter fun q => ?_))
    · exact continuous_const.mul ((hd.comp continuous_snd).max continuous_const)
    · exact isClosed_le ((hL q).comp continuous_snd |>.pow 4)
        (continuous_const.mul (hE q).abs)
  have mo : Monotone V := by
    intro m n hmn w hw
    have hm : (m:ℝ) ≤ n := Nat.cast_le.mpr hmn
    exact ⟨hw.1,hw.2.1.trans (mul_le_mul_of_nonneg_right hm (le_max_right _ _)),
      fun q => (hw.2.2 q).trans (mul_le_mul_of_nonneg_right hm (abs_nonneg _))⟩
  have gg := endpoint_gdelta hr hj hord hf h hb cl mo ha hb' hl hr'
  convert gg using 1
  ext p
  simp only [mem_setOf_eq]
  constructor
  · rintro ⟨f,hB,hg,hpass⟩
    refine ⟨f,hB,hg,?_⟩
    intro n t ht
    refine hpass t ht.1 ?_ ?_
    · by_contra! h0
      have h1 : 1 ≤ (n:ℝ) * max (d t) 0 := ht.2.1
      rw [max_eq_right h0,mul_zero] at h1
      exact not_le_of_gt zero_lt_one h1
    · exact ⟨(n:ℝ)+1,by positivity,fun q => (ht.2.2 q).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _))⟩
  · rintro ⟨f,hB,hg,hpass⟩
    refine ⟨f,hB,hg,?_⟩
    rintro t ht ht' ⟨δ,_,hδ⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (max (1 / d t) δ)
    have h₁ := (le_max_left _ _).trans hn.le
    have h₂ := (le_max_right _ _).trans hn.le
    refine hpass n t ⟨ht,?_,fun q => (hδ q).trans
      (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _))⟩
    change 1 ≤ (n:ℝ) * max (d t) 0
    rw [max_eq_left ht'.le]
    exact (div_le_iff₀ ht').mp h₁

end Arc

#print axioms Arc.margin_gdelta
