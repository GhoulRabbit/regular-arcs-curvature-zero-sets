import ArcLift
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Agreement of absolute values gives local equality of absolute slopes. -/
namespace Arc
open Set Filter Topology

theorem sign_dist {a b : ℝ} (h : 0 < a*b) : |b-a| = abs (|b| - |a|) := by
  rcases mul_pos_iff.mp h with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [abs_of_pos ha,abs_of_pos hb]
  · rw [abs_of_neg ha,abs_of_neg hb,show -b - -a = -(b-a) by ring,abs_neg]

theorem near_slope {s : Set ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContinuousWithinAt f s x) :
    ∀ᶠ y in 𝓝[s] x, |slope f x y| = |slope (fun z => |f z|) x y| := by
  by_cases h : f x = 0
  · filter_upwards with y
    simp [slope_def_field,h,abs_div]
  have hpos : ∀ᶠ y in 𝓝[s] x, 0 < f x * f y :=
    (tendsto_const_nhds.mul hf).eventually (lt_mem_nhds (mul_self_pos.mpr h))
  filter_upwards [hpos] with y hy
  simpa only [slope_def_field,abs_div] using
    congrArg (fun a => a / |y-x|) (sign_dist hy)

theorem equal_abs_slopes {s : Set ℝ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContinuousWithinAt f s x) (hg : ContinuousWithinAt g s x)
    (hx : x ∈ s) (ha : ∀ y ∈ s, |f y| = |g y|) :
    ∀ᶠ y in 𝓝[s \ {x}] x, |slope f x y| = |slope g x y| := by
  apply Filter.Eventually.filter_mono (nhdsWithin_mono x (diff_subset (t := {x})))
  filter_upwards [near_slope hf, near_slope hg, self_mem_nhdsWithin] with y h₁ h₂ hy
  rw [h₁,h₂]
  simp only [slope_def_field, ha x hx, ha y hy]

theorem equal_abs_derivs {s : Set ℝ} {f g : ℝ → ℝ} {x a b : ℝ}
    [NeBot (𝓝[s \ {x}] x)]
    (hf : HasDerivWithinAt f a s x) (hg : HasDerivWithinAt g b s x)
    (hx : x ∈ s) (ha : ∀ y ∈ s, |f y| = |g y|) : |a| = |b| := by
  have h := equal_abs_slopes hf.continuousWithinAt hg.continuousWithinAt hx ha
  exact tendsto_nhds_unique ((hasDerivWithinAt_iff_tendsto_slope.mp hf).abs.congr' h)
    (hasDerivWithinAt_iff_tendsto_slope.mp hg).abs

end Arc

#print axioms Arc.sign_dist
#print axioms Arc.near_slope
#print axioms Arc.equal_abs_slopes
#print axioms Arc.equal_abs_derivs
