module
public import FixedCountInversion
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

@[expose] public section

/-! The physical flat Weyl form for arbitrary L² representatives. The single
integrability assumption is precisely that the Wigner pairing is absolute.
Localization in q avoids evaluating an L² function at a prescribed point. -/

noncomputable section
namespace Flandrin.FixedCount
open MeasureTheory Filter Topology Complex Matrix
open scoped ComplexConjugate
open FlatLag

variable {n : ℕ}

/-- Fourier inversion for each fixed lag and almost every base point. -/
theorem wignerN_lag_inversion_ae (f g : FlatSpace n)
    (hW : Integrable (fun y : Pair n => wignerN f g y.1 y.2) volume) (v : Vec n) :
    ∀ᵐ q : Vec n, (∫ p : Vec n, exp (-↑(v ⬝ᵥ p) * I) * wignerN f g q p) =
      f (q - (1/2:ℝ) • v) * conj (g (q + (1/2:ℝ) • v)) := by
  rw [Measure.volume_eq_prod] at hW
  let Z := fun p : Vec n => exp (-↑(v ⬝ᵥ p) * I)
  have hZ : Measurable Z := by unfold Z dotProduct; fun_prop
  have hJ : Integrable (fun y : Pair n => Z y.2 * wignerN f g y.1 y.2)
      (volume.prod volume) := by
    apply hW.bdd_mul (c := 1) (hZ.comp measurable_snd).aestronglyMeasurable
    filter_upwards with y
    simp [Z,norm_exp]
  let H := fun q => ∫ p, Z p * wignerN f g q p
  have he : H =ᵐ[volume] fun q => lag f g q (-v) := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hJ.integral_prod_left
      (lag_integrable_q f g (-v))
    intro S hS hfin
    let a := S.indicator (fun _ => (1:ℂ))
    have ha : Measurable a := measurable_const.indicator hS
    have hb (q) : ‖a q‖ ≤ 1 := by by_cases hq : q ∈ S <;> simp [a,hq]
    have hi : Integrable a volume := (integrableOn_const hfin.ne).integrable_indicator hS
    have hmask (b : Vec n → ℂ) : (∫ q, a q * b q) = ∫ q in S, b q := by
      rw [← integral_indicator hS]
      apply integral_congr_ae
      filter_upwards with q
      by_cases hq : q ∈ S <;> simp [a,hq]
    rw [← hmask H,← hmask (fun q => lag f g q (-v))]
    exact localized_inversion ha hb hi f g hW v
  filter_upwards [he] with q hq
  simpa only [H,Z,lag,smul_neg,← sub_eq_add_neg,sub_neg_eq_add] using hq

namespace FlatData
variable {ι : Type*} [Fintype ι] (D : FlatData ι n)

theorem continuous_energy (t : ι → ℝ) : Continuous (D.energy t) := by
  simp_rw [show D.energy t = fun x => ∑ i, t i *
    (x ⬝ᵥ (D.B i *ᵥ x) + D.b i ⬝ᵥ x + D.c i) from funext (D.energy_sum t)]
  unfold Matrix.mulVec dotProduct
  fun_prop

/-- Full product-space pairing for the Wigner formula of the flat
multiplier, in the order linear in f and conjugate linear in g. -/
theorem wignerN_midpoint_L2 (t : ι → ℝ) (f g : FlatSpace n)
    (hW : Integrable (fun y : Pair n => wignerN f g y.1 y.2) volume) :
    (∫ y : Pair n, exp (↑(D.energy t y.1 - D.shift t ⬝ᵥ y.2) * I) *
      wignerN f g y.1 y.2) =
      exp (-↑(D.cubic t) * I) * inner ℂ g (D.U t f) := by
  let A := fun y : Pair n => exp (↑(D.energy t y.1 - D.shift t ⬝ᵥ y.2) * I)
  have hA : Measurable A := by
    have := D.continuous_energy t
    unfold A dotProduct
    fun_prop
  have hj : Integrable (fun y : Pair n => A y * wignerN f g y.1 y.2) volume := by
    exact hW.bdd_mul (c := 1) hA.aestronglyMeasurable
      (Eventually.of_forall fun y => (norm_exp_ofReal_mul_I _).le)
  rw [Measure.volume_eq_prod] at hj ⊢
  rw [integral_prod _ hj]
  have he (q p : Vec n) : A (q,p) * wignerN f g q p =
      exp (↑(D.energy t q)*I) * (exp (-↑(D.shift t ⬝ᵥ p)*I) * wignerN f g q p) := by
    dsimp only [A]
    rw [ofReal_sub,sub_eq_add_neg,add_mul,exp_add,mul_assoc]
  change (∫ q : Vec n, ∫ p : Vec n, A (q,p) * wignerN f g q p) = _
  simp_rw [he,integral_const_mul]
  have hinv := wignerN_lag_inversion_ae f g hW (D.shift t)
  have hm := (measurePreserving_sub_right volume ((1/2:ℝ) • D.shift t)).quasiMeasurePreserving
  rw [← integral_sub_right_eq_self _ ((1/2:ℝ) • D.shift t), L2.inner_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hm.ae hinv,D.midpoint_U t f] with x hx hU
  have hv : x - (1/2:ℝ) • D.shift t - (1/2:ℝ) • D.shift t = x - D.shift t := by
    rw [sub_sub,← add_smul,add_halves,one_smul]
  rw [hx,hv,sub_add_cancel,RCLike.inner_apply,← mul_assoc,hU,mul_assoc]

#print axioms wignerN_midpoint_L2
end FlatData
#print axioms wignerN_lag_inversion_ae
end Flandrin.FixedCount
