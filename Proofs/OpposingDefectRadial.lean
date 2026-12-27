module
public import OpposingDefectFixed
public import OpposingLowContinuousBand

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff Interval
open Real
namespace Defect

variable {a b c d r e δ μ ε : ℝ}

theorem radial_bound (hp : Panel a b c d r) (hb : Band (shearB e) δ μ)
    (hd : 2*ε ≤ δ) (hε : ε ≤ 1/(8*shearB e)) :
    ∃ τ, 0 < τ ∧ ∀ (ι : Type) (L : ℝ) (f : ι → Params) (H : ι → VAmplitude)
      (j : ℕ) (χ : ℝ → ℂ),
      ContDiff ℝ ∞ χ → UniformChartMaskDot a b c d H →
      (∀ i, Shell ε L (f i)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, (f i).q ≤ τ*(f i).rho → 2*(f i).eta ≤ τ*(f i).rho →
        ∀ n, ∀ U, ∀ W ∈ Icc a b, away (shearB e) a b (f i).rho U →
          ‖radialKernel e j χ (H i) n (f i) U W‖ ≤
            C/(f i).M^3*density (f i).rho U := by
  obtain ⟨τ,hτ,hf⟩ := fixed_bound hp hb hd hε
  refine ⟨τ,hτ,?_⟩
  intro I L f H j χ hχ hh hs
  obtain ⟨C,hC,h⟩ := hf (I × ℝ) L (fun i => withAngle (f i.1) i.2)
    (fun i => H i.1) j χ hχ
    (by
      obtain ⟨S,hS,hsub,hzero⟩ := hh.space
      exact ⟨fun i => hh.smooth i.1,⟨S,hS,hsub,fun i => hzero i.1⟩,
        fun i => hh.band i.1,hh.control.pre Prod.fst⟩)
    (fun i => (hs i.1).angle i.2)
  refine ⟨‖sphericalConstant‖*C,by positivity,?_⟩
  intro i hq he n U W hW ho
  have hm : 0 < (f i).M :=
    mul_pos (mul_pos (zero_lt_one.trans_le (hs i).R) (hs i).q) (sq_pos_of_pos (hs i).rho)
  let B := C/(f i).M^3*density (f i).rho U
  have hB : 0 ≤ B := mul_nonneg (by positivity) (density_nonneg (hs i).rho U)
  let G := harmonicFamily e j χ (H i) n (f i)
  have ht (θ : ℝ) : ‖G θ U W‖ ≤ B := by
    by_cases hu : U ∈ Icc c d
    · exact h (i,θ) hq he U hu W hW ho n
    · rw [show G θ U W = 0 from (hh.chartMask i).zero_family e j n χ (f i) U hu θ W,norm_zero]
      exact hB
  have hmean : ‖angularMean G U W‖ ≤ B := by
    unfold angularMean
    rw [norm_mul,norm_inv,Complex.norm_of_nonneg (by positivity : 0 ≤ 2*π)]
    refine (mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => ht t)) (by positivity)).trans ?_
    rw [sub_zero,abs_of_pos (by positivity : 0 < 2*π)]
    exact le_of_eq (by field_simp)
  rw [radial_eq_low hp hb hd hε j n hχ (hh.chartMask i) (hs i)]
  dsimp only
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left hmean (norm_nonneg _)).trans_eq (by unfold B; ring)

#print axioms radial_bound

end Defect
end Flandrin.OpposingTemporal.Stationary.Low
