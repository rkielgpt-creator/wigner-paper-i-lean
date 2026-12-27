module
public import OpposingCenterGram
public import OpposingCenterPhases

@[expose] public section

/-!
Paper I supplement, center of Proposition 6.1. Apply the exact phase
gaps to the Gram kernel. The low-frequency input estimate is uniform
for all pairs, with no division into comparable and distant scales.
-/
noncomputable section
namespace Flandrin.OpposingCenter
open MeasureTheory Real Set

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {K u p t : ℝ}

def gramCost (b : ℝ) := (13*π^2/6) * (phaseCost b)^2

theorem gramCost_nonneg (b : ℝ) : 0 ≤ gramCost b := by
  unfold gramCost
  positivity

theorem ratio_decay (hu : 0 ≤ u) (hp : 0 ≤ p) (ht : 0 ≤ t)
    (h₀ : u ≤ K) (h₁ : u*t ≤ K*p) :
    u^2 * ((13*π^2/6)/(1+p)^2) ≤ ((13*π^2/6)*K^2)/(1+t)^2 := by
  have he : u*(1+t) ≤ K*(1+p) := by linarith only [h₀,h₁]
  have hf := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,mul_pow] at hf
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hf (show 0 ≤ 13*π^2/6 by positivity)]

variable {b σ x y q : ℝ}

def fixedVector (hd : Module.finrank ℝ V = 4) (σ a : ℝ) (w : V) (hσ : 0 < σ) :=
  vector hd (1/√σ) a w (by positivity)

def smallVector (hd : Module.finrank ℝ V = 4) (σ x a : ℝ) (w : V) (hσ : 0 < σ) (hx : 0 < x) :=
  vector hd (x/√σ) a w (by positivity)

theorem fixed_decay (hd : Module.finrank ℝ V = 4) (hb : 1 ≤ b)
    (hσ : 0 < σ) (hxy : x ≤ y) (hq : 0 < q) {a a' : ℝ} (w z : V)
    (hg : y - x ≤ phaseCost b * q^2 * |a'-a|) :
    ‖inner ℂ (fixedVector hd σ a w hσ) (fixedVector hd σ a' z hσ)‖ ≤
      gramCost b / (1 + |x-y|/(σ*q^2))^2 := by
  have h := gram_bound hd (l:=1/√σ) (m:=1/√σ) (by positivity) (by positivity) a a' w z
  rw [div_self (by positivity)] at h
  refine h.trans (ratio_decay zero_le_one (by positivity) (by positivity) (phaseCost_one hb) ?_)
  rw [one_mul,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hxy),div_pow,
    Real.sq_sqrt hσ.le,one_pow]
  field_simp
  linarith only [hg]

theorem small_decay (hd : Module.finrank ℝ V = 4) (hb : 1 ≤ b)
    (hσ : 0 < σ) (hx : 0 < x) (hxy : x ≤ y) (w z : V) :
    ‖inner ℂ (smallVector hd σ x (beta b x) w hσ hx)
      (smallVector hd σ y (beta b y) z hσ (hx.trans_le hxy))‖ ≤
      gramCost b / (1 + |x-y|/σ)^2 := by
  have hy := hx.trans_le hxy
  have h := gram_bound hd (l:=x/√σ) (m:=y/√σ) (by positivity) (by positivity)
    (beta b x) (beta b y) w z
  rw [div_div_div_cancel_right₀ (by positivity)] at h
  refine h.trans (ratio_decay (by positivity) (by positivity) (by positivity)
    (((div_le_one hy).mpr hxy).trans (phaseCost_one hb)) ?_)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hxy),div_pow,Real.sq_sqrt hσ.le]
  have hv : 2*b ≤ phaseCost b := by linarith only [phaseCost_eight b,hb]
  have hm := (beta_gap hb hx hxy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv hx.le) hy.le)
    (abs_nonneg _))
  field_simp
  linarith only [hm]

theorem output_decay (hd : Module.finrank ℝ V = 4) (hb : 1 ≤ b)
    (hσ : 0 < σ) (hq : 1 ≤ q) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 2*q) (w z : V) :
    ‖inner ℂ (fixedVector hd σ (-alpha b x) w hσ) (fixedVector hd σ (-alpha b y) z hσ)‖ ≤
      gramCost b / (1 + |x-y|/(σ*q^2))^2 := by
  refine fixed_decay hd hb hσ hxy (by positivity) w z ?_
  rw [neg_sub_neg,abs_sub_comm]
  exact alpha_gap hb hq hx hxy hy

theorem input_large_decay (hd : Module.finrank ℝ V = 4) (hb : 1 ≤ b)
    (hσ : 0 < σ) (hq : 1 ≤ q) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 2*q) (w z : V) :
    ‖inner ℂ (fixedVector hd σ (beta b x) w hσ) (fixedVector hd σ (beta b y) z hσ)‖ ≤
      gramCost b / (1 + |x-y|/(σ*q^2))^2 :=
  fixed_decay hd hb hσ hxy (by positivity) w z (beta_gap_large hb hx hxy hy)

#print axioms fixed_decay
#print axioms small_decay
#print axioms output_decay
#print axioms input_large_decay
end Flandrin.OpposingCenter
