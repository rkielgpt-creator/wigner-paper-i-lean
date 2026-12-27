module
public import OpposingDefectIBP

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff Interval
open Real
namespace Defect

variable {ι : Type} {a b c d r e δ μ ε L : ℝ} {f : ι → Params} {H : ι → VAmplitude}

theorem fixed_bound (hp : Panel a b c d r) (hb : Band (shearB e) δ μ)
    (hd : 2*ε ≤ δ) (hε : ε ≤ 1/(8*shearB e)) :
    ∃ τ, 0 < τ ∧ ∀ (ι : Type) (L : ℝ) (f : ι → Params) (H : ι → VAmplitude)
      (j : ℕ) (χ : ℝ → ℂ),
      ContDiff ℝ ∞ χ → UniformChartMaskDot a b c d H →
      (∀ i, Shell ε L (f i)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, (f i).q ≤ τ*(f i).rho → 2*(f i).eta ≤ τ*(f i).rho →
        ∀ U ∈ Icc c d, ∀ W ∈ Icc a b, away (shearB e) a b (f i).rho U →
          ∀ n, ‖resonantShell e j χ (H i) n (f i) U W‖ ≤
            C/(f i).M^3*density (f i).rho U := by
  have hβ := zero_lt_one.trans_le hb.base
  obtain ⟨τ,hτ,hI⟩ := uniform_inverse hβ (hp.margin.trans hp.left) b c d
  obtain ⟨D,hD,hi⟩ := hI 4
  refine ⟨τ,hτ,?_⟩
  intro I L f H j χ hχ hh hs
  let F (i : I) (x : VPoint) := source e j χ (H i) (Pars (f i),x)
  obtain ⟨hF,hc⟩ := nonres_uniform_source_control_dot hp hb hd hε hs j hχ hh
  have hout (i : I) (x : Physical) (hx : x ∉ basicBox a b c d) (g : ℝ) : F i (x,g) = 0 :=
    source_zero (x:=(Pars (f i),x,g)) ((hh.chartMask i).outside hx g) e j χ
  have hg₀ (i : I) (x : Physical) (g : ℝ) (hg : g ∉ gBand) : F i (x,g) = 0 :=
    source_zero (x:=(Pars (f i),x,g)) (hh.band i x g hg) e j χ
  obtain ⟨C,hC,hjet⟩ := extend_jets 4 hc hout
  have hcost := cost_nonneg hC hD
  refine ⟨4*cost C D,by positivity,?_⟩
  intro i hq he U hu W hw ho n
  have hl : 0 < (f i).lambda := mul_pos (zero_lt_one.trans_le (hs i).R) (hs i).q
  have hm : 0 < (f i).M := mul_pos hl (sq_pos_of_pos (hs i).rho)
  have hh' := nonres_integrand_continuous_dot hβ (hs i).q (hF i).continuous
    (fun x hx => hout i x.1 (fun ht => hx ht.2.1) x.2)
  rw [nonres_physical_shell_eq_dot (χ:=χ) hp hb hd (hs i) j n (hh.chartMask i),
    norm_mul,norm_wave,one_mul,nonres_integrated_swap_dot (by norm_num) hh']
  dsimp only
  rw [intervalIntegral.integral_of_le (by norm_num : (-2:ℝ) ≤ 2),← integral_Icc_eq_integral_Ioc]
  refine (Wide.interval_outer (C:=cost C D/(f i).M^3*density (f i).rho U)
    (by norm_num) ?_).trans_eq (by ring)
  intro g _
  by_cases hg : g ∈ gBand
  · have hv := (((hs i).within hg).valid (by linarith [hb.small])).mono hd
    exact z_ibp hb hv ((hp.margin.trans hp.right).le.trans hu.1)
      ((hp.margin.trans hp.left).le.trans hw.1) (hF i)
      (fun z hz => hout i (W,z,U) (fun ht => hz ht.2.1) g)
      hC hD (hjet i U hu W hw g hg) (hi _ (location_mem (hs i) hg hq he hu hw ho))
  · change ‖nonresGKernelDot (shearB e) (f i) (F i) g U W‖ ≤ _
    simp only [nonresGKernelDot,nonresIntegrandDot,hg₀ i _ g hg,zero_mul,
      intervalIntegral.integral_zero,mul_zero,norm_zero]
    exact mul_nonneg (div_nonneg hcost (pow_pos hm _).le) (density_nonneg (hs i).rho U)

#print axioms fixed_bound

end Defect
end Flandrin.OpposingTemporal.Stationary.Low
