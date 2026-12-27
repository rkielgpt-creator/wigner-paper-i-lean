module
public import FixedCountMidpoint
@[expose] public section

/-! Scalar correlation for L² pairs with a bounded midpoint multiplier.
Localization by an L¹ multiplier makes the joint lag integral absolute. -/

noncomputable section
namespace Flandrin.FixedCount
open MeasureTheory Filter Topology Complex
open scoped ComplexConjugate

namespace FlatLag
variable {n : ℕ} {a : Vec n → ℂ} (ha : Measurable a) (hb : ∀ q, ‖a q‖ ≤ 1)

def translate (f : FlatSpace n) (x : Vec n) : FlatSpace n :=
  Lp.compMeasurePreserving _ (measurePreserving_add_right volume x) f

theorem translate_ae (f : FlatSpace n) (x : Vec n) :
    ∀ᵐ q, translate f x q = f (q+x) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume x)

theorem translate_continuous (f : FlatSpace n) : Continuous (translate f) := by
  let T : C(Vec n × Vec n, Vec n) := ⟨fun y => y.2 + y.1, continuous_snd.add continuous_fst⟩
  have hm (x : Vec n) : MeasurePreserving (T.curry x) volume volume :=
    measurePreserving_add_right volume x
  exact (continuous_const (y := f)).compMeasurePreservingLp T.curry.continuous hm (by norm_num)

include ha hb in
theorem mul_mem (f : FlatSpace n) : MemLp (fun x => a x * f x) 2 volume := by
  apply (Lp.memLp f).of_le (ha.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  filter_upwards with x
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb x)

def mul (f : FlatSpace n) : FlatSpace n := (mul_mem ha hb f).toLp _

theorem mul_ae (f : FlatSpace n) : ∀ᵐ x, mul ha hb f x = a x * f x :=
  (mul_mem ha hb f).coeFn_toLp

theorem mul_continuous : Continuous (mul ha hb) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (mul ha hb f) (mul ha hb g),Lp.coeFn_sub f g,
      mul_ae ha hb f,mul_ae ha hb g] with x h h' hf hg
  rw [h,h',Pi.sub_apply,Pi.sub_apply,hf,hg,← mul_sub,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb x)

def lag (f g : FlatSpace n) (q u : Vec n) :=
  f (q+(1/2:ℝ) • u) * conj (g (q-(1/2:ℝ) • u))

theorem lag_measurable (f g : FlatSpace n) :
    Measurable (fun y : Pair n => lag f g y.1 y.2) := by
  have hf := (Lp.stronglyMeasurable f).measurable
  have hg := (Lp.stronglyMeasurable g).measurable
  unfold lag
  exact (hf.comp (by fun_prop)).mul (Complex.continuous_conj.measurable.comp (hg.comp (by fun_prop)))

theorem lag_integrable_q (f g : FlatSpace n) (u : Vec n) :
    Integrable (fun q => lag f g q u) volume := by
  exact ((Lp.memLp f).comp_measurePreserving
    (measurePreserving_add_right volume ((1/2:ℝ) • u))).integrable_mul
      ((Lp.memLp g).comp_measurePreserving
        (measurePreserving_sub_right volume ((1/2:ℝ) • u))).star

def correlation (a : Vec n → ℂ) (f g : FlatSpace n) (u : Vec n) :=
  ∫ q : Vec n, a q * lag f g q u

include ha hb in
theorem correlation_continuous (f g : FlatSpace n) : Continuous (correlation a f g) := by
  have he : correlation a f g = fun u =>
      inner ℂ (translate g (-((1/2:ℝ) • u))) (mul ha hb (translate f ((1/2:ℝ) • u))) := by
    funext u
    rw [correlation,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [translate_ae f ((1/2:ℝ) • u), translate_ae g (-((1/2:ℝ) • u)),
      mul_ae ha hb (translate f ((1/2:ℝ) • u))] with x hf hg hm
    rw [RCLike.inner_apply,hm,hf,hg,← sub_eq_add_neg,lag,mul_assoc]
  rw [he]
  exact ((translate_continuous g).comp (by fun_prop)).inner
    ((mul_continuous ha hb).comp ((translate_continuous f).comp (by fun_prop)))

include ha in
private theorem side_integrable (ha' : Integrable a volume)
    (f : FlatSpace n) (b : ℝ) (hb' : b ≠ 0) :
    Integrable (fun y : Pair n => ‖a y.1‖ * ‖f (y.1 + b • y.2)‖^2) (volume.prod volume) := by
  let G := fun x => ‖f x‖^2
  have hi : Integrable G volume := by
    simpa only [G,ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp f).integrable_norm_rpow (by norm_num) (by norm_num)
  have hM : Measurable (fun y : Pair n => G (y.1 + b • y.2)) := by
    have hf := (Lp.stronglyMeasurable f).measurable
    exact ((hf.comp (by fun_prop)).norm.pow_const 2)
  apply (integrable_prod_iff
    (((ha.comp measurable_fst).norm.aestronglyMeasurable).mul hM.aestronglyMeasurable)).mpr
  constructor
  · filter_upwards with q
    exact (((measurePreserving_add_left volume q).integrable_comp_of_integrable hi).comp_smul
      hb').const_mul ‖a q‖
  · let C := |(b ^ Module.finrank ℝ (Vec n))⁻¹| * ∫ x, G x
    apply (ha'.norm.mul_const C).congr
    filter_upwards with q
    change ‖a q‖ * C = ∫ u, ‖‖a q‖ * ‖f (q + b • u)‖^2‖
    simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
    rw [integral_const_mul, Measure.integral_comp_smul volume (fun x => G (q+x)) b,
      integral_add_left_eq_self]
    rfl

include ha in
theorem lag_integrable (ha' : Integrable a volume) (f g : FlatSpace n) :
    Integrable (fun y : Pair n => a y.1 * lag f g y.1 y.2) (volume.prod volume) := by
  have h := (side_integrable ha ha' f (1/2) (by norm_num)).add
    (side_integrable ha ha' g (-(1/2)) (by norm_num))
  refine h.mono' (((ha.comp measurable_fst).aestronglyMeasurable).mul
    (lag_measurable f g).aestronglyMeasurable) ?_
  filter_upwards with y
  simp only [Pi.add_apply,lag,norm_mul,norm_conj,neg_smul,← sub_eq_add_neg,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  nlinarith [sq_nonneg (‖f (y.1 + (1/2:ℝ) • y.2)‖ - ‖g (y.1 - (1/2:ℝ) • y.2)‖)]

include ha in
theorem correlation_integrable (ha' : Integrable a volume) (f g : FlatSpace n) :
    Integrable (correlation a f g) volume :=
  (lag_integrable ha ha' f g).integral_prod_right

#print axioms correlation_continuous
#print axioms correlation_integrable
end FlatLag
end Flandrin.FixedCount
