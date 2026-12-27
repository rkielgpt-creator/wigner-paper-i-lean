module
public import CauchyMix
public import DampedSqueeze

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Finset
noncomputable section
/-- Exact averaged common-threshold physical functional for any one-plane
    integrable input. The phase frequency here is cycles; dampChirp is angular. -/
theorem shear_product_clock (d:ℕ) {b e s:ℝ} (hb:0<b) (he:0<e) (hs:0<s)
 (W:ℝ×ℝ→ℂ) (hW:Integrable W (volume.prod volume)) :
 (∫R, (∫x:PhaseX d in shearCut b e R, ∏i,W (x i) ∂phaseVolume d) ∂ProbabilityTheory.expMeasure s)=
 ∫v:ℝ,(cauchyFreq (s*e) v:ℂ)*(∫z:ℝ×ℝ,dampChirp s b (-(2*Real.pi*v)) z.1 z.2*W z ∂volume.prod volume)^d := by
  let μ := phaseVolume d
  letI : SigmaFinite (phaseVolume d) := by unfold phaseVolume;infer_instance
  let P (x:PhaseX d) := ∏i,W (x i)
  have hi : Integrable P (phaseVolume d) := Integrable.fintype_prod (μ:=fun _:Fin d=>volume.prod volume) (f:=fun (_:Fin d) z=>W z) (fun _=>hW)
  have hn (x:PhaseX d) : 0≤shearS b x := Finset.sum_nonneg fun i _=> add_nonneg (sq_nonneg _) (mul_nonneg hb.le (sq_nonneg _))
  let V (x:PhaseX d) : ℂ := (Real.exp (-(s*shearS b x)):ℂ)*P x
  have hV : Integrable V (phaseVolume d) := by
    apply hi.norm.mono'
    · apply AEStronglyMeasurable.mul _ hi.aestronglyMeasurable
      unfold shearS;fun_prop
    · filter_upwards with x; dsimp only [V];rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le (hn x))))
  rw [shear_clock b e s hb.le he.le hs _ hi]
  rw [show (fun x:PhaseX d=>(Real.exp (-(s*shearS b x)):ℂ)*(Real.exp (-(s*e)*|shearT x|):ℂ)*P x)=
    (fun x=>(Real.exp (-(s*e)*|shearT x|):ℂ)*V x) by funext x;unfold V;ring]
  rw [cauchy_mix (phaseVolume d) (mul_pos hs he) shearT (by unfold shearT;fun_prop) V hV]
  apply integral_congr_ae
  filter_upwards with v
  congr 1
  have ident (x:PhaseX d) : Complex.exp (↑(2*Real.pi*(shearT x*v))*I)*V x =
     ∏i,dampChirp s b (-(2*Real.pi*v)) (x i).1 (x i).2*W (x i) := by
    rw [Finset.prod_mul_distrib];unfold V P;rw [←mul_assoc]
    congr 1
    simp only [dampChirp,←Complex.exp_sum,Complex.ofReal_exp,←Complex.exp_add]
    congr 1; unfold shearT shearS
    push_cast
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
    ring_nf
    simp only [Finset.mul_sum,←Finset.sum_neg_distrib,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
  simp_rw [ident]
  unfold phaseVolume
  rw [integral_fintype_prod_eq_prod (μ:=fun _:Fin d=>(volume:Measure ℝ).prod (volume:Measure ℝ)) (fun (_:Fin d) (z:ℝ×ℝ)=>dampChirp s b (-(2*Real.pi*v)) z.1 z.2*W z)]
  simp
#print axioms shear_product_clock
end
end Flandrin