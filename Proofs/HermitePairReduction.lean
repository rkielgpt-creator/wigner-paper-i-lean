module
public import PacketReflection

@[expose] public section
namespace Flandrin
open Complex MeasureTheory Finset Filter
open scoped ComplexInnerProductSpace ComplexConjugate BigOperators
noncomputable section
def reflectedCoord {d:ℕ} (q p:Xspace d) (k:Fin d→ℕ) : PhysicalH d→L[ℂ]ℂ :=
  (innerSL ℂ (physicalHermite k)).comp (phaseReflect q p).toContinuousLinearMap
theorem reflectedCoord_apply {d:ℕ} (q p:Xspace d) (k:Fin d→ℕ) (G:PhysicalH d) :
    reflectedCoord q p k G=⟪physicalHermite k,phaseReflect q p G⟫ := rfl
theorem reflectedCoord_packet {d:ℕ} (q p:Xspace d) (k:Fin d→ℕ) (w:Fin d→ℂ) :
    reflectedCoord q p k (packetLp w)=reflectScalar q p w * hermiteTorusNorm k *
      ∏i, (classicalParam q p i-w i)^(k i) := by
  rw [reflectedCoord_apply,reflect_arbitrary_packet,inner_smul_right,←inner_conj_symm (physicalHermite k) (packetLp _),coherent_inner_hermite]
  simp only [map_mul,Complex.conj_ofReal,conj_conj,gammaCoeff,Pi.sub_apply,Finset.prod_mul_distrib,hermiteTorusNorm]
  ring
def diagonalChar {d:ℕ} (q p:Xspace d) (k:Fin d→ℕ) (i:Fin d) (t:TorusOne) : ℂ :=
  Complex.exp (2*((q i:ℂ)-I*p i)*phaseMon 1 t)*
  (classicalParam q p i-phaseMon 1 t)^(k i)*conj (phaseMon (k i:ℤ) t)
theorem reflectedCoord_hermite {d:ℕ} (q p:Xspace d) (k:Fin d→ℕ) :
    reflectedCoord q p k (physicalHermite k) =
    gaussianFactor q p * ∏ i,(∫t,diagonalChar q p k i t ∂AddCircle.haarAddCircle) := by
  simp only [physicalHermite,map_smul,smul_eq_mul,rawHermite,←(reflectedCoord q p k).integral_comp_comm (modeIntegrable k)]
  rw [← integral_fintype_prod_eq_prod (μ:=fun _:Fin d=>(AddCircle.haarAddCircle:Measure TorusOne)) (diagonalChar q p k)]
  change (hermiteTorusNorm k)⁻¹*(∫ t,reflectedCoord q p k (modeIntegrand k t) ∂torusProb d)=
    gaussianFactor q p*∫ t,∏i,diagonalChar q p k i (t i) ∂torusProb d
  rw [←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae; filter_upwards with t
  simp only [modeIntegrand,map_smul,smul_eq_mul,reflectedCoord_packet]
  have h (i:Fin d) :
    Complex.exp (-(q i:ℂ)^2-(p i:ℂ)^2+2*((q i:ℂ)-I*p i)*phaseParam t i) =
    (Real.exp (-(q i)^2-(p i)^2):ℂ)*Complex.exp (2*((q i:ℂ)-I*p i)*phaseMon 1 (t i)) := by
    rw [Complex.exp_add]; simp [phaseParam]
  simp only [reflectScalar]
  simp_rw [h]
  simp only [phaseWeight,map_prod,diagonalChar,Finset.prod_mul_distrib,gaussianFactor,phaseParam]
  field_simp [hermiteTorusNorm_ne k]
#print axioms reflectedCoord_hermite
end
end Flandrin