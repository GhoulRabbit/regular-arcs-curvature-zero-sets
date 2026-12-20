import ArcThin
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

namespace Arc
open Set
noncomputable abbrev D2 (f : ℝ → ℝ) := deriv (deriv f)
noncomputable abbrev D3 (f : ℝ → ℝ) := deriv (D2 f)
noncomputable abbrev D4 (f : ℝ → ℝ) := deriv (D3 f)

theorem fourth_zero {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (hf : ContinuousOn f (Icc a c)) (h₁ : ContinuousOn (deriv f) (Icc a c))
    (h₂ : ContinuousOn (D2 f) (Icc a c)) (h₃ : ContinuousOn (D3 f) (Icc a c))
    (hv : f a = f b)
    (ha : deriv f a = 0) (hb : deriv f b = 0) (hc : deriv f c = 0) :
    ∃ t ∈ Ioo a c, D4 f t = 0 := by
  obtain ⟨d,⟨had,hdb⟩,hd⟩ :=
    exists_deriv_eq_zero hab (hf.mono <| Icc_subset_Icc_right hbc.le) hv
  obtain ⟨u,⟨hau,hud⟩,hu⟩ :=
    exists_deriv_eq_zero had (h₁.mono <| Icc_subset_Icc_right (hdb.trans hbc).le)
      (ha.trans hd.symm)
  obtain ⟨v,⟨hdv,hvb⟩,hv'⟩ :=
    exists_deriv_eq_zero hdb (h₁.mono <| Icc_subset_Icc had.le hbc.le)
      (hd.trans hb.symm)
  obtain ⟨w,⟨hbw,hwc⟩,hw⟩ :=
    exists_deriv_eq_zero hbc (h₁.mono <| Icc_subset_Icc_left hab.le)
      (hb.trans hc.symm)
  obtain ⟨l,⟨hul,hlv⟩,hl⟩ :=
    exists_deriv_eq_zero (hud.trans hdv)
      (h₂.mono <| Icc_subset_Icc hau.le (hvb.trans hbc).le) (hu.trans hv'.symm)
  obtain ⟨r,⟨hvr,hrw⟩,hr⟩ :=
    exists_deriv_eq_zero (hvb.trans hbw)
      (h₂.mono <| Icc_subset_Icc (had.trans hdv).le hwc.le) (hv'.trans hw.symm)
  have hal := hau.trans hul
  have hrc := hrw.trans hwc
  obtain ⟨t,⟨hlt,htr⟩,ht⟩ := exists_deriv_eq_zero (hlv.trans hvr)
    (h₃.mono <| Icc_subset_Icc hal.le hrc.le) (hl.trans hr.symm)
  exact ⟨t,⟨hal.trans hlt,htr.trans hrc⟩,ht⟩

variable {X I : Type*}
def Fourth (J : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f J ∧ ContinuousOn (deriv f) J ∧ ContinuousOn (D2 f) J ∧
    ContinuousOn (D3 f) J ∧ ∀ y ∈ J, D4 f y ≠ 0

theorem fourth_thin {R : Set (X × I × ℝ)} {J : Set ℝ} (hj : OrdConnected J)
    {G : X → I → ℝ → ℝ} (hf : ∀ p x, Fourth J (G p x))
    (h : ∀ p x y, (p,x,y) ∈ R →
      y ∈ J ∧ G p x y = 0 ∧ deriv (G p x) y = 0) :
    Thin R := by
  intro p x
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hf p x
  have no (a b c : ℝ) (ha : (p,x,a) ∈ R) (hb : (p,x,b) ∈ R)
      (hc : (p,x,c) ∈ R) (hab : a < b) (hbc : b < c) : False := by
    have sub := hj.out (h p x a ha).1 (h p x c hc).1
    obtain ⟨t,ht,hz⟩ := fourth_zero hab hbc (h₀.mono sub) (h₁.mono sub)
      (h₂.mono sub) (h₃.mono sub) ((h p x a ha).2.1.trans (h p x b hb).2.1.symm)
      (h p x a ha).2.2 (h p x b hb).2.2 (h p x c hc).2.2
    exact h₄ t (sub (Ioo_subset_Icc_self ht)) hz
  intro a b ha hb hm
  rcases lt_trichotomy a b with ab|ab|ab
  · exact (no a _ b ha hm hb (by linarith) (by linarith)).elim
  · exact ab
  · exact (no b _ a hb hm ha (by linarith) (by linarith)).elim

end Arc

#print axioms Arc.fourth_zero
#print axioms Arc.fourth_thin
