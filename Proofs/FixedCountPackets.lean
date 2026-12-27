module
public import FixedCountRegular

@[expose] public section

/-! # Rescaled packets for transference

Insert a fixed normalized L² cutoff into both test vectors. The change of
scale is on the representation, so no large-box volume estimates are needed.
-/
noncomputable section
namespace Flandrin.FixedCount.Transfer
open MeasureTheory Filter Topology FourierTransform
open scoped ComplexInnerProductSpace

variable {ι H : Type*} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Test (ι H : Type*) [Fintype ι] [NormedAddCommGroup H] := Wave (EuclideanSpace ℝ ι) H

theorem exists_test (ι : Type*) [Fintype ι] : ∃ χ : Test ι ℂ, ‖χ‖ = 1 := by
  let s := Metric.ball (0 : EuclideanSpace ℝ ι) 1
  have hm : volume s ≠ ⊤ := measure_ball_lt_top.ne
  have hp : 0 < volume s := Metric.isOpen_ball.measure_pos volume
    (Metric.nonempty_ball.mpr zero_lt_one)
  let F : Test ι ℂ := indicatorConstLp 2 Metric.isOpen_ball.measurableSet hm 1
  have hF : 0 < ‖F‖ := by
    rw [show F = _ from rfl,norm_indicatorConstLp (by norm_num) (by norm_num),norm_one,one_mul]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hp.ne' hm) _
  refine ⟨‖F‖⁻¹ • F,?_⟩
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hF.ne']

def corr (χ : Test ι ℂ) (r : ℝ) (t : ι → ℝ) : ℂ := ⟪χ,right (frequency r t) χ⟫

theorem corr_norm {χ : Test ι ℂ} (hc : ‖χ‖ = 1) (r : ℝ) (t : ι → ℝ) :
    ‖corr χ r t‖ ≤ 1 := by
  refine (norm_inner_le_norm χ (right (frequency r t) χ)).trans ?_
  rw [LinearIsometry.norm_map,hc,one_mul]

theorem continuous_corr (χ : Test ι ℂ) (r : ℝ) : Continuous (corr χ r) :=
  continuous_const.inner ((continuous_right χ).comp (continuous_frequency r))

theorem corr_limit {χ : Test ι ℂ} (hc : ‖χ‖ = 1) (t : ι → ℝ) :
    Tendsto (fun r => corr χ r t) (𝓝[≠] (0:ℝ)) (𝓝 1) := by
  have h : Continuous (fun r => corr χ r t) := by
    have hr : Continuous (fun r => frequency r t) := continuous_id.smul continuous_const
    exact continuous_const.inner ((continuous_right χ).comp hr)
  have hz : corr χ 0 t = 1 := by
    rw [corr,frequency,zero_smul,right_zero,inner_self_eq_norm_sq_to_K,hc]
    simp
  exact hz ▸ (h.tendsto 0).mono_left nhdsWithin_le_nhds

variable (V : (ι → ℝ) → H ≃ₗᵢ[ℂ] H) (hV : ∀ u, Continuous (fun t => V t u))

include hV in
theorem packet_mem (χ : Test ι ℂ) (r : ℝ) (u : H) :
    MemLp (fun x => χ x • V (r⁻¹ • x.ofLp) u) 2 volume := by
  have hv : Continuous (fun x : EuclideanSpace ℝ ι => V (r⁻¹ • x.ofLp) u) :=
    (hV u).comp ((continuous_const (y := r⁻¹)).smul (PiLp.continuous_ofLp 2 (fun _ : ι => ℝ)))
  exact (Lp.memLp χ).of_le_mul (c := ‖u‖)
    ((Lp.aestronglyMeasurable χ).smul hv.aestronglyMeasurable)
    (Eventually.of_forall fun x => by rw [norm_smul,LinearIsometryEquiv.norm_map,mul_comm])

def packet (χ : Test ι ℂ) (r : ℝ) (u : H) : Test ι H := (packet_mem V hV χ r u).toLp _

theorem packet_ae (χ : Test ι ℂ) (r : ℝ) (u : H) :
    ∀ᵐ x, packet V hV χ r u x = χ x • V (r⁻¹ • x.ofLp) u :=
  (packet_mem V hV χ r u).coeFn_toLp

theorem packet_norm {χ : Test ι ℂ} (hc : ‖χ‖ = 1) (r : ℝ) (u : H) :
    ‖packet V hV χ r u‖ ≤ ‖u‖ := by
  have h : ‖packet V hV χ r u‖ ≤ ‖u‖ * ‖χ‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [packet_ae V hV χ r u] with x hx
    rw [hx,norm_smul,LinearIsometryEquiv.norm_map,mul_comm]
  rwa [hc,mul_one] at h

theorem packet_inner (hA : ∀ t s u, V (t+s) u = V t (V s u)) (χ : Test ι ℂ)
    {r : ℝ} (hr : r ≠ 0) (u v : H) (t : ι → ℝ) :
    ⟪packet V hV χ r v, right (frequency r t) (packet V hV χ r u)⟫ =
      corr χ r t * ⟪v,V t u⟫ := by
  have hm := (measurePreserving_add_right volume (frequency r t)).quasiMeasurePreserving
  rw [corr,L2.inner_def,L2.inner_def,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [packet_ae V hV χ r v, right_ae (frequency r t) (packet V hV χ r u),
    hm.ae (packet_ae V hV χ r u),right_ae (frequency r t) χ] with x h₁ h₂ h₃ h₄
  have id : r⁻¹ • (x + frequency r t).ofLp = r⁻¹ • x.ofLp + t := by
    rw [frequency,WithLp.ofLp_add,WithLp.ofLp_smul,WithLp.ofLp_toLp,smul_add,inv_smul_smul₀ hr]
  rw [h₁,h₂,h₃,h₄,id,hA,inner_smul_left,inner_smul_right,LinearIsometryEquiv.inner_map_map,
    RCLike.inner_apply',mul_assoc]

#print axioms packet_inner
#print axioms corr_limit
end Flandrin.FixedCount.Transfer
