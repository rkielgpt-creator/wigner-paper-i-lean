module
public import SquaredLaguerreSecondMoment
public import EntireRealJets

@[expose] public section
namespace Flandrin
open MeasureTheory Real Set
noncomputable section
def squareLagMass (n:ℕ)(u:ℝ):ℝ:=(Real.exp (-u)*laguerre n u)*laguerre n u
theorem squareLag_nonneg (n:ℕ)(u:ℝ):0≤squareLagMass n u:=by
 rw [squareLagMass,mul_assoc,←sq];positivity
theorem squareLag_moments (n:ℕ):
 (∫u:ℝ in Ioi 0,squareLagMass n u)=1 ∧
 (∫u:ℝ in Ioi 0,u*squareLagMass n u)=2*(n:ℝ)+1 ∧
 (∫u:ℝ in Ioi 0,u^2*squareLagMass n u)=6*(n:ℝ)^2+6*n+2:=by
 refine ⟨laguerre_ortho_norm n,?_,?_⟩
 · simpa only [squareLagMass,pow_one,mul_assoc] using intLag01 n
 · simpa only [squareLagMass,mul_assoc] using intLag02 n
def bulkCut : ContDiffBump (1/2:ℝ):=⟨2/5,9/20,by norm_num,by norm_num⟩
theorem bulkCut_minorizes (t:ℝ):(t-1/10)*(9/10-t)≤bulkCut t:=by
 by_cases h:t∈Icc (1/10:ℝ) (9/10)
 · have hm:t∈Metric.closedBall (1/2:ℝ) bulkCut.rIn:=by
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le];exact ⟨by dsimp [bulkCut];linarith [h.1],by dsimp [bulkCut];linarith [h.2]⟩
   rw [bulkCut.one_of_mem_closedBall hm];nlinarith [sq_nonneg (t-1/2)]
 · refine le_trans ?_ bulkCut.nonneg
   rcases lt_or_ge t (1/10) with ht|ht
   · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
   · have ht':9/10<t:=lt_of_not_ge fun hw=>h ⟨ht,hw⟩
     exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
theorem bulk_squared_mass (n:ℕ)(hn:1≤n):
 1/50 < ∫u:ℝ in Ioi 0,bulkCut (u/(2*(2*n+1)))*squareLagMass n u:=by
 let E:=2*(n:ℝ)+1
 have hE:3≤E:=by dsimp [E];exact_mod_cast (show 3≤2*n+1 by omega)
 have ne:E≠0:=by linarith
 obtain ⟨m0,m1,m2⟩:=squareLag_moments n
 have h0:IntegrableOn (squareLagMass n) (Ioi 0):=Integrable.of_integral_ne_zero (m0.trans_ne one_ne_zero)
 have h1:IntegrableOn (fun u:ℝ=>u*squareLagMass n u) (Ioi 0):=Integrable.of_integral_ne_zero (m1.trans_ne (by positivity))
 have h2:IntegrableOn (fun u:ℝ=>u^2*squareLagMass n u) (Ioi 0):=Integrable.of_integral_ne_zero (m2.trans_ne (by positivity))
 let P:=fun u:ℝ=>(u/(2*E)-1/10)*(9/10-u/(2*E))
 have eq(u:ℝ):P u*squareLagMass n u=(-(9/100):ℝ)*squareLagMass n u+(1/(2*E))*(u*squareLagMass n u)-(1/(4*E^2))*(u^2*squareLagMass n u):=by
  dsimp [P];field_simp [ne];ring
 have hi:IntegrableOn (fun u:ℝ=>P u*squareLagMass n u) (Ioi 0):=by
  simp_rw [eq];exact ((h0.const_mul _).add (h1.const_mul _)).sub (h2.const_mul _)
 have hP: (∫u:ℝ in Ioi 0,P u*squareLagMass n u)=7/200-1/(8*E^2):=by
  simp_rw [eq];rw [integral_sub (f:=fun u:ℝ=>(-(9/100):ℝ)*squareLagMass n u+(1/(2*E))*(u*squareLagMass n u)) (g:=fun u:ℝ=>(1/(4*E^2))*(u^2*squareLagMass n u)) ((h0.const_mul _).add (h1.const_mul _)) (h2.const_mul _),integral_add (f:=fun u:ℝ=>(-(9/100):ℝ)*squareLagMass n u) (g:=fun u:ℝ=>(1/(2*E))*(u*squareLagMass n u)) (h0.const_mul _) (h1.const_mul _)]
  simp_rw [integral_const_mul];rw [m0,m1,m2];dsimp [E] at ne ⊢;field_simp;ring
 have hm:IntegrableOn (fun u:ℝ=>bulkCut (u/(2*E))*squareLagMass n u) (Ioi 0):=by
  apply h0.mono' ((bulkCut.continuous.comp (by fun_prop:Continuous (fun u:ℝ=>u/(2*E)))).aestronglyMeasurable.mul h0.aestronglyMeasurable)
  exact ae_of_all _ fun u=>by
   change |bulkCut (u/(2*E))*squareLagMass n u|≤squareLagMass n u
   rw [abs_mul,abs_of_nonneg bulkCut.nonneg,abs_of_nonneg (squareLag_nonneg _ _)]
   exact mul_le_of_le_one_left (squareLag_nonneg _ _) bulkCut.le_one
 have HL: (∫u:ℝ in Ioi 0,P u*squareLagMass n u)≤∫u:ℝ in Ioi 0,bulkCut (u/(2*E))*squareLagMass n u:=
  integral_mono hi hm (fun u=>mul_le_mul_of_nonneg_right (bulkCut_minorizes _) (squareLag_nonneg _ _))
 rw [hP] at HL;apply lt_of_lt_of_le _ HL
 have :1/(8*E^2)≤1/72:=(div_le_div_iff₀ (by positivity:0<8*E^2) (by norm_num:0<(72:ℝ))).mpr (by nlinarith [sq_nonneg (E-3)])
 linarith
#print axioms bulk_squared_mass
end
end Flandrin