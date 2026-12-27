module
public import Chirp
public import Reflect
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Filter
open scoped ComplexConjugate BigOperators
noncomputable section
def jacSpace {d:ℕ} (A:Xspace d≃ₗ[ℝ]Xspace d) : ℝ := |LinearMap.det A.toLinearMap|
theorem jacSpace_pos {d:ℕ} (A:Xspace d≃ₗ[ℝ]Xspace d) : 0<jacSpace A := by
  unfold jacSpace; rw [←LinearEquiv.coe_det]; exact abs_pos.mpr (Units.ne_zero _)
theorem spatial_map {d:ℕ} (A:Xspace d≃ₗ[ℝ]Xspace d) :
    Measure.map A volume=ENNReal.ofReal (jacSpace A)⁻¹ • volume := by
  rw [show Measure.map A volume=Measure.map A.toLinearMap volume from rfl,
    Measure.map_linearMap_addHaar_eq_smul_addHaar]
  · rw [abs_inv]; rfl
  · rw [←LinearEquiv.coe_det]; exact Units.ne_zero _
theorem spatial_integral {d:ℕ} (A:Xspace d≃ₗ[ℝ]Xspace d) {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F:Xspace d→E) :
    (∫x,F (A x))=(jacSpace A)⁻¹ • ∫x,F x := by
  have h:=integral_map_equiv (μ:=(volume:Measure (Xspace d))) A.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv F
  change (∫x,F x ∂Measure.map A volume) = (∫x,F (A x)) at h
  rw [←h,spatial_map,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr (jacSpace_pos A).le)]
def rawSpatial {d:ℕ} (A:Xspace d≃ₗ[ℝ]Xspace d) (f:Xspace d→ℂ) (x:Xspace d) := (Real.sqrt (jacSpace A):ℂ)*f (A x)
theorem spatial_half {d:ℕ} (A:Xspace d≃ₗ[ℝ]Xspace d) (q u:Xspace d) (r:ℝ) :
    A (fun i=>q i+r*u i)=fun i=>A q i+r*A u i := by
  change A (q+r•u)=A q+r•A u; simp
set_option maxHeartbeats 1400000 in
theorem wigner_spatial_raw {d:ℕ} (A:Xspace d≃ₗ[ℝ]Xspace d) (p v:Xspace d) (hdual:∀u,dotPh (A u) v=dotPh u p)
    (f g:Xspace d→ℂ) (q:Xspace d) :
    wignerN (rawSpatial A f) (rawSpatial A g) q p=wignerN f g (A q) v := by
  let K (u:Xspace d) := phI (-dotPh u v)*f (fun i=>A q i+u i/2)*conj (g (fun i=>A q i-u i/2))
  have hp (u:Xspace d) : A (fun i=>q i+u i/2)=fun i=>A q i+A u i/2 := by simpa only [div_eq_inv_mul,mul_one] using spatial_half A q u (1/2)
  have hm (u:Xspace d) : A (fun i=>q i-u i/2)=fun i=>A q i-A u i/2 := by
    have e (x y:ℝ) : x-y/2=x+(-1/2:ℝ)*y := by ring
    simp only [e]; exact spatial_half A q u (-1/2)
  have hh : (Real.sqrt (jacSpace A):ℂ)*(Real.sqrt (jacSpace A):ℂ)=(jacSpace A:ℂ) := by exact_mod_cast Real.mul_self_sqrt (jacSpace_pos A).le
  unfold wignerN; apply congrArg (fun t:ℂ=>(1/(2*(Real.pi:ℂ)))^d*t)
  simp_rw [oscillation_eq,rawSpatial,map_mul,Complex.conj_ofReal,hp,hm]
  have he (u:Xspace d) : phI (-dotPh u p)*((Real.sqrt (jacSpace A):ℂ)*f (fun i=>A q i+A u i/2))*
    ((Real.sqrt (jacSpace A):ℂ)*conj (g (fun i=>A q i-A u i/2)))=(jacSpace A:ℂ)*K (A u) := by
    unfold K; rw [hdual,←hh]; ring
  simp_rw [he]; rw [integral_const_mul]
  change (jacSpace A:ℂ)*(∫u:Xspace d,K (A u))=∫u,K u
  rw [spatial_integral A K]
  rw [Algebra.smul_def]; change (jacSpace A:ℂ)*(↑((jacSpace A)⁻¹)*(∫u,K u))=_
  rw [Complex.ofReal_inv,←mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (jacSpace_pos A).ne'),one_mul]
#print axioms wigner_spatial_raw
end
end Flandrin
