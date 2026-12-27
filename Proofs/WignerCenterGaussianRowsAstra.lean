module
public import WignerCenterGaussianGramAstra

@[expose] public section
/-! The actual Gaussian phases need not be replaced by their boundary
values. Bounded errors in the normalized quadratic coefficients preserve
the same time scale in both Gram estimates. -/
noncomputable section
namespace Flandrin.OpposingCenter.Pure
open MeasureTheory Set Real OpposingCutoff OpposingGram

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {b r s x y a a₀ a' a₀' H q σ : ℝ}

def cost (b H : ℝ) := (1+2*H)^2 * gramCost b

theorem cost_nonneg (b H : ℝ) : 0 ≤ cost b H :=
  mul_nonneg (sq_nonneg _) (gramCost_nonneg b)

theorem perturbed_decay (hd : Module.finrank ℝ V = 4)
    (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r) (hH : 0 ≤ H)
    (ha : |a-a₀| ≤ H*r) (ha' : |a'-a₀'| ≤ H*s) (w z : V) :
    ‖inner ℂ (vec r a w) (vec s a' z)‖ ≤
      (1+2*H)^2 * ((s/r) * ((13*π^2/6)/(1+|a₀'-a₀|/r)^2)) := by
  have h : |a₀'-a₀| ≤ |a'-a|+2*H*r := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,
      (abs_le.mp ha').1,(abs_le.mp ha').2,(abs_le.mp (le_refl |a'-a|)).1,
      (abs_le.mp (le_refl |a'-a|)).2, mul_le_mul_of_nonneg_left hsr hH]
  have h' : 1+|a₀'-a₀|/r ≤ (1+2*H)*(1+|a'-a|/r) := by
    field_simp
    nlinarith only [h,mul_nonneg hH (abs_nonneg (a'-a))]
  refine (vec_decay hd hr hs a a' w z).trans ?_
  rw [mul_left_comm ((1+2*H)^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← mul_div_assoc ((1+2*H)^2),div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h' 2)
    (show 0 ≤ 13*π^2/6 by positivity) using 1
  ring

theorem fixed_row (hd : Module.finrank ℝ V = 4) (hb : 1 ≤ b)
    (hσ : 0 < σ) (hxy : x ≤ y) (hq : 0 < q) (hH : 0 ≤ H)
    (ha : |a-a₀| ≤ H*σ) (ha' : |a'-a₀'| ≤ H*σ) (w z : V)
    (hg : y - x ≤ phaseCost b * q^2 * |a₀'-a₀|) :
    ‖inner ℂ (vec σ a w) (vec σ a' z)‖ ≤ cost b H / (1+|x-y|/(σ*q^2))^2 := by
  have hl := perturbed_decay hd hσ hσ le_rfl hH ha ha' w z
  rw [show σ/σ=(1:ℝ)^2 by rw [div_self hσ.ne',one_pow]] at hl
  refine hl.trans ?_
  unfold cost
  rw [mul_div_assoc ((1+2*H)^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine
    (ratio_decay zero_le_one (by positivity) (by positivity) (phaseCost_one hb) ?_)
  rw [one_mul,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr hxy)]
  field_simp
  linarith only [hg]

theorem small_row (hd : Module.finrank ℝ V = 4) (hb : 1 ≤ b)
    (hσ : 0 < σ) (hx : 0 < x) (hxy : x ≤ y) (hH : 0 ≤ H)
    (ha : |a-beta b x| ≤ H*(σ/x^2)) (ha' : |a'-beta b y| ≤ H*(σ/y^2)) (w z : V) :
    ‖inner ℂ (vec (σ/x^2) a w) (vec (σ/y^2) a' z)‖ ≤ cost b H / (1+|x-y|/σ)^2 := by
  have hy := hx.trans_le hxy
  have hsr : σ/y^2 ≤ σ/x^2 :=
    div_le_div_of_nonneg_left hσ.le (by positivity) (pow_le_pow_left₀ hx.le hxy 2)
  have hl := perturbed_decay hd (by positivity) (by positivity) hsr hH ha ha' w z
  rw [show σ/y^2/(σ/x^2) = (x/y)^2 by field_simp] at hl
  refine hl.trans ?_
  unfold cost
  rw [mul_div_assoc ((1+2*H)^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (ratio_decay (by positivity) (by positivity) (by positivity)
    (((div_le_one hy).mpr hxy).trans (phaseCost_one hb)) ?_)
  rw [abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr hxy)]
  have hv : 2*b ≤ phaseCost b := by linarith only [phaseCost_eight b,hb]
  have hm := (beta_gap hb hx hxy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv hx.le) hy.le)
    (abs_nonneg _))
  field_simp
  linarith only [hm]

theorem analysis_sq (hd : Module.finrank ℝ V = 4) {r a : ℝ → ℝ} {w : ℝ → V}
    {S : Set ℝ} (hS : IsCompact S) (hr : ContinuousOn r S) (ha : ContinuousOn a S)
    (hw : ContinuousOn w S) (hr₀ : ∀ t ∈ S, 0 < r t)
    {B L : ℝ} (hB : 0 ≤ B) (hL : 0 < L)
    (hrow : ∀ x ∈ S, ∀ y ∈ S, x ≤ y →
      ‖inner ℂ (vec (r x) (a x) (w x)) (vec (r y) (a y) (w y))‖ ≤ B/(1+|x-y|/L)^2)
    (u : Lp ℂ 2 (volume : Measure V)) :
    (∫ t in S, ‖inner ℂ (vec (r t) (a t) (w t)) u‖ ^ 2) ≤ B * π * L * ‖u‖^2 := by
  let f (t : ℝ) := vec (r t) (a t) (w t)
  have hf := vec_mem hd hS hr ha hw hr₀
  have hg : ∀ x y, ‖inner ℂ (S.indicator f x) (S.indicator f y)‖ ≤ B/(1+|x-y|/L)^2 := by
    refine sorted hB (fun x hx => indicator_of_notMem hx f) ?_
    intro x hx y hy hxy
    rw [indicator_of_mem hx, indicator_of_mem hy]
    exact hrow x hx y hy hxy
  have hm : 0 ≤ B*π*L := by positivity
  have he := analysis hf (center_analysis hf hB hL hg) hm u
  have he' := pow_le_pow_left₀ (ltwo_nonneg _) he 2
  rw [ltwo_sq,mul_pow,Real.sq_sqrt hm] at he'
  refine le_trans (le_of_eq ?_) he'
  rw [← integral_indicator hS.measurableSet]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  by_cases ht : t ∈ S <;> simp [ht]

theorem output_analysis (hd : Module.finrank ℝ V = 4) (hb : 1 ≤ b) (hσ : 0 < σ)
    (hq : 1 ≤ q) (hH : 0 ≤ H) {a : ℝ → ℝ} {w : ℝ → V}
    {S : Set ℝ} (hS : IsCompact S) (hs : S ⊆ Ioc 0 (2*q))
    (ha : ContinuousOn a S) (hw : ContinuousOn w S)
    (hphase : ∀ t ∈ S, |a t - -alpha b t| ≤ H*σ)
    (u : Lp ℂ 2 (volume : Measure V)) :
    (∫ t in S, ‖inner ℂ (vec σ (a t) (w t)) u‖ ^ 2) ≤
      cost b H * π * (σ*q^2) * ‖u‖^2 := by
  refine analysis_sq hd hS continuousOn_const ha hw (fun _ _ => hσ)
    (cost_nonneg _ _) (by positivity) ?_ u
  intro x hx y hy hxy
  refine fixed_row hd hb hσ hxy (zero_lt_one.trans_le hq) hH (hphase x hx) (hphase y hy) _ _ ?_
  rw [neg_sub_neg,abs_sub_comm]
  exact alpha_gap hb hq (hs hx).1 hxy (hs hy).2

theorem input_high_analysis (hd : Module.finrank ℝ V = 4) (hb : 1 ≤ b) (hσ : 0 < σ)
    (hq : 1 ≤ q) (hH : 0 ≤ H) {a : ℝ → ℝ} {w : ℝ → V}
    {S : Set ℝ} (hS : IsCompact S) (hs : S ⊆ Ioc 0 (2*q))
    (ha : ContinuousOn a S) (hw : ContinuousOn w S)
    (hphase : ∀ t ∈ S, |a t - beta b t| ≤ H*σ)
    (u : Lp ℂ 2 (volume : Measure V)) :
    (∫ t in S, ‖inner ℂ (vec σ (a t) (w t)) u‖ ^ 2) ≤
      cost b H * π * (σ*q^2) * ‖u‖^2 := by
  refine analysis_sq hd hS continuousOn_const ha hw (fun _ _ => hσ)
    (cost_nonneg _ _) (by positivity) ?_ u
  intro x hx y hy hxy
  exact fixed_row hd hb hσ hxy (zero_lt_one.trans_le hq) hH (hphase x hx) (hphase y hy) _ _
    (beta_gap_large hb (hs hx).1 hxy (hs hy).2)

theorem input_low_analysis (hd : Module.finrank ℝ V = 4) (hb : 1 ≤ b) (hσ : 0 < σ)
    (hH : 0 ≤ H) {a : ℝ → ℝ} {w : ℝ → V}
    {S : Set ℝ} (hS : IsCompact S) (hs : ∀ t ∈ S, 0 < t)
    (ha : ContinuousOn a S) (hw : ContinuousOn w S)
    (hphase : ∀ t ∈ S, |a t - beta b t| ≤ H*(σ/t^2))
    (u : Lp ℂ 2 (volume : Measure V)) :
    (∫ t in S, ‖inner ℂ (vec (σ/t^2) (a t) (w t)) u‖ ^ 2) ≤
      cost b H * π * σ * ‖u‖^2 := by
  have hr : ContinuousOn (fun t => σ/t^2) S :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun t ht => pow_ne_zero _ (hs t ht).ne')
  refine analysis_sq hd hS hr ha hw (fun t ht => div_pos hσ (pow_pos (hs t ht) 2))
    (cost_nonneg _ _) hσ ?_ u
  intro x hx y hy hxy
  exact small_row hd hb hσ (hs x hx) hxy hH (hphase x hx) (hphase y hy) _ _

end Flandrin.OpposingCenter.Pure
