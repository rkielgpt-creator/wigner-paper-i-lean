module
public import CarrierSmoothing
public import CorrelationTest
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! Lemma 3.4. Express smoothing as a Bochner integral in physical L².
Schwartz test functions suffice for the exchange of integrals by density. -/
noncomputable section
namespace Wigner.NegativeCorrection
open MeasureTheory Real Set Filter Topology Wigner.Fock
open scoped SchwartzMap ComplexConjugate

def translatedKernel (σ y : ℝ) : WaveSpace :=
  shifted ((smoothingKernel σ).toLp 2 volume) (-y)

theorem translatedKernel_continuous (σ : ℝ) : Continuous (translatedKernel σ) :=
  (shifted_continuous _).comp continuous_neg

theorem translatedKernel_ae (σ y : ℝ) :
    ∀ᵐ x : ℝ, translatedKernel σ y x = smoothingKernel σ (x-y) := by
  have he := (measurePreserving_sub_right volume y).quasiMeasurePreserving.ae_eq_comp
    ((smoothingKernel σ).coeFn_toLp (p:=2) (by norm_num) volume)
  filter_upwards [shifted_ae ((smoothingKernel σ).toLp 2 volume) (-y),he] with x hx hx'
  unfold translatedKernel
  rw [hx,← sub_eq_add_neg]
  exact hx'

theorem integrable_translatedKernel (σ : ℝ) (e : 𝓢(ℝ,ℂ)) :
    Integrable (fun y => e y • translatedKernel σ y) := by
  refine e.integrable.smul_bdd ‖(smoothingKernel σ).toLp 2 volume‖
    (translatedKernel_continuous σ).aestronglyMeasurable ?_
  exact ae_of_all _ fun y => (Lp.norm_compMeasurePreserving _ _).le

private lemma smoothCarrier_Fubini (σ : ℝ) (e k : 𝓢(ℝ,ℂ)) :
    Integrable (fun p : ℝ × ℝ => e p.1 * smoothingKernel σ (p.2-p.1) * conj (k p.2))
      (volume.prod volume) := by
  let C := SchwartzMap.seminorm ℂ 0 0 (smoothingKernel σ)
  have hc : Continuous (fun p : ℝ × ℝ =>
      e p.1 * smoothingKernel σ (p.2-p.1) * conj (k p.2)) := by fun_prop
  refine ((e.integrable.norm.mul_prod k.integrable.norm).mul_const C).mono'
    hc.aestronglyMeasurable ?_
  filter_upwards with p
  rw [norm_mul,norm_mul,RCLike.norm_conj,mul_right_comm]
  exact mul_le_mul_of_nonneg_left ((smoothingKernel σ).norm_le_seminorm ℂ _)
    (by positivity)

theorem smoothCarrier_toLp (σ : ℝ) (e : 𝓢(ℝ,ℂ)) :
    (smoothCarrier σ e).toLp 2 (volume : Measure ℝ) =
      ∫ y : ℝ, e y • translatedKernel σ y := by
  let u := (smoothCarrier σ e).toLp 2 (volume : Measure ℝ)
  let v := ∫ y : ℝ, e y • translatedKernel σ y
  have hd := SchwartzMap.denseRange_toLpCLM (F := ℂ) (p := 2) (μ := (volume : Measure ℝ))
    (by norm_num)
  apply ext_inner_left ℂ
  have he : (fun w : WaveSpace => inner ℂ w u) = (fun w => inner ℂ w v) := by
    apply hd.equalizer (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    funext k
    change inner ℂ (k.toLp 2 volume) u = inner ℂ (k.toLp 2 volume) v
    let K := k.toLp 2 (volume : Measure ℝ)
    let J := fun y x => e y * smoothingKernel σ (x-y) * conj (k x)
    calc
      _ = ∫ x : ℝ, ∫ y : ℝ, J y x := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [(smoothCarrier σ e).coeFn_toLp (p:=2) (by norm_num) volume,
          k.coeFn_toLp (p:=2) (by norm_num) volume] with x hx hk
        unfold u J
        rw [RCLike.inner_apply,hx,hk,smoothCarrier_apply,integral_mul_const]
      _ = ∫ y : ℝ, ∫ x : ℝ, J y x :=
        (integral_integral_swap (f:=J) (smoothCarrier_Fubini σ e k)).symm
      _ = _ := by
        change _ = (innerSL ℂ K) (∫ y : ℝ, e y • translatedKernel σ y)
        rw [← ContinuousLinearMap.integral_comp_comm (innerSL ℂ K) (integrable_translatedKernel σ e)]
        apply integral_congr_ae
        filter_upwards with y
        change _ = inner ℂ K (e y • translatedKernel σ y)
        rw [inner_smul_right,L2.inner_def,← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [translatedKernel_ae σ y,k.coeFn_toLp (p:=2) (by norm_num) volume]
          with x hx hk
        unfold K J
        rw [RCLike.inner_apply,hx,hk,mul_assoc]
  exact fun w => congrFun he w

#print axioms smoothCarrier_toLp
end Wigner.NegativeCorrection
