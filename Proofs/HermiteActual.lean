module
public import Mode
public import StrongPackets
public import FockFourier
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
namespace Flandrin
open Complex MeasureTheory Finset
open scoped ComplexInnerProductSpace ComplexConjugate BigOperators Topology
noncomputable section
def phaseParam {d:ℕ} (t:Fin d→TorusOne) : Fin d→ℂ := fun i=>phaseMon 1 (t i)
theorem phaseParam_cont (d:ℕ) : Continuous (@phaseParam d) :=
  continuous_pi fun i=>(phaseMon_cont 1).comp (continuous_apply i)
theorem phaseWeight_cont {d:ℕ} (k:Fin d→ℕ) : Continuous (phaseWeight k) := by
  unfold phaseWeight
  exact continuous_finsetProd _ (fun i _=>(phaseMon_cont _).comp (continuous_apply i))
instance torus_prob_inst (d:ℕ) : IsProbabilityMeasure (torusProb d) := by unfold torusProb; infer_instance
def hermiteTorusNorm {d:ℕ} (k:Fin d→ℕ) : ℂ := (Real.sqrt (gramMass d):ℂ) *
  ∏ i,(Real.sqrt ((2:ℝ)^k i/(Nat.factorial (k i):ℝ)):ℂ)
theorem hermiteTorusNorm_ne {d:ℕ} (k:Fin d→ℕ) : hermiteTorusNorm k ≠ 0 := by
  apply mul_ne_zero
  · exact_mod_cast (Real.sqrt_pos.mpr (gramMass_pos d)).ne'
  · apply Finset.prod_ne_zero_iff.mpr; intro i _; exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0<(2:ℝ)^k i/(Nat.factorial (k i):ℝ))).ne'
def modeIntegrand {d:ℕ} (k:Fin d→ℕ) (t:Fin d→TorusOne) : PhysicalH d :=
  conj (phaseWeight k t) • packetLp (phaseParam t)
theorem modeIntegrable {d:ℕ} (k:Fin d→ℕ) : Integrable (modeIntegrand k) (torusProb d) := by
  have h : Continuous (modeIntegrand k) := Complex.continuous_conj.comp (phaseWeight_cont k) |>.smul ((packetLp_continuous d).comp (phaseParam_cont d))
  exact h.integrable_of_hasCompactSupport (.of_compactSpace _)
def rawHermite {d:ℕ} (k:Fin d→ℕ) : PhysicalH d := ∫ t, modeIntegrand k t ∂torusProb d
def coordB {d:ℕ} (m:Fin d→ℕ) : PhysicalH d →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _:Fin d→ℕ=>ℂ) 2 m).comp (bargmann d).toContinuousLinearMap
theorem coordB_apply {d:ℕ} (m:Fin d→ℕ) (F:PhysicalH d) : coordB m F=bargmann d F m := rfl
theorem phase_eval {d:ℕ} (m:Fin d→ℕ) (t:Fin d→TorusOne) :
    coordB m (packetLp (phaseParam t))=hermiteTorusNorm m * phaseWeight m t := by
  rw [coordB_apply,bargmann_packet]
  change (Real.sqrt (gramMass d):ℂ) * gammaCoeff (phaseParam t) m=_
  simp only [gammaCoeff,phaseParam,phaseMon_pow,Finset.prod_mul_distrib,hermiteTorusNorm,phaseWeight]
  ring
theorem coordB_raw {d:ℕ} (m k:Fin d→ℕ) :
    coordB m (rawHermite k) = hermiteTorusNorm m * (if k=m then 1 else 0) := by
  classical
  unfold rawHermite
  rw [←(coordB m).integral_comp_comm (modeIntegrable k),← torus_orthogonal m k,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [modeIntegrand,map_smul,phase_eval,smul_eq_mul]
  ring
def physicalHermite {d:ℕ} (k:Fin d→ℕ) : PhysicalH d := (hermiteTorusNorm k)⁻¹ • rawHermite k
theorem bargmann_hermite {d:ℕ} (k:Fin d→ℕ) :
    bargmann d (physicalHermite k) = lp.single 2 k (1:ℂ) := by
  classical
  ext m
  change coordB m (physicalHermite k)=_
  rw [physicalHermite,map_smul,smul_eq_mul,coordB_raw]
  by_cases h:k=m
  · subst m; simp [hermiteTorusNorm_ne]
  · simp [h,lp.single_apply_ne _ _ _ (Ne.symm h)]
#print axioms bargmann_hermite
end
end Flandrin