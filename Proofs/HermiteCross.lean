module
public import HermiteActual
public import Weyl

@[expose] public section
namespace Flandrin
open Complex MeasureTheory Finset Filter
open scoped ComplexConjugate ComplexInnerProductSpace BigOperators
noncomputable section
def classicalParam {d:ℕ} (q p:Xspace d) (i:Fin d) : ℂ := (q i:ℂ)+I*p i
def gaussianFactor {d:ℕ} (q p:Xspace d) : ℂ := ∏ i, (Real.exp (-(q i)^2-(p i)^2):ℂ)
theorem reflect_vacuum_point (q p x:ℝ) :
    conj (Complex.exp (-(I*(2*((x:ℂ)-q))*(p:ℂ)))) * hermitePacket 0 (2*q-x) =
    (Real.exp (-q^2-p^2):ℂ)*hermitePacket ((q:ℂ)+I*p) x := by
  unfold hermitePacket
  rw [←Complex.exp_conj,Complex.ofReal_exp,←Complex.exp_add,←Complex.exp_add]
  congr 1
  push_cast
  simp [map_ofNat]
  ring_nf
  simp [Complex.I_sq] <;> ring
theorem reflect_vacuum_packet {d:ℕ} (q p:Xspace d) :
    phaseReflect q p (packetLp 0) = gaussianFactor q p • packetLp (classicalParam q p) := by
  apply Lp.ext
  filter_upwards [phaseReflect_ae q p (packetLp 0),(reflect_preserving q).quasiMeasurePreserving.ae (packetLp_ae 0),
    Lp.coeFn_smul (gaussianFactor q p) (packetLp (classicalParam q p)),packetLp_ae (classicalParam q p)] with x ha hb hc hd
  rw [ha,hb,hc,Pi.smul_apply,hd,smul_eq_mul]
  unfold packetPhase gaussianFactor packetVec packetTensor
  rw [Complex.exp_sum,map_prod,←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro i _
  exact reflect_vacuum_point (q i) (p i) (x i)
theorem physicalHermite_zero (d:ℕ) :
    physicalHermite (0:Fin d→ℕ) = ((Real.sqrt (gramMass d):ℂ)⁻¹) • packetLp 0 := by
  apply (bargmann d).injective
  have hv : feature (0:Fin d→ℂ)=lp.single 2 (0:Fin d→ℕ) (1:ℂ) := feature_vacuum
  rw [bargmann_hermite,map_smul,bargmann_packet,scaledFeature,hv,smul_smul]
  simp [show (Real.sqrt (gramMass d):ℂ)≠0 by exact_mod_cast (Real.sqrt_pos.mpr (gramMass_pos d)).ne']
theorem coherent_inner_hermite {d:ℕ} (k:Fin d→ℕ) (z:Fin d→ℂ) :
    ⟪packetLp z,physicalHermite k⟫=(Real.sqrt (gramMass d):ℂ)*conj (gammaCoeff z k) := by
  classical
  rw [←(bargmann d).inner_map_map,bargmann_packet,bargmann_hermite,lp.inner_single_right]
  change (1:ℂ)*conj ((Real.sqrt (gramMass d):ℂ)*gammaCoeff z k)=_
  simp
/-- Actual pointwise cross-Wigner of the unit physical k-Hermite and the unit
vacuum. The literal oscillatory integral is built from their L² representatives. -/
theorem physicalHermite_vacuum_cross {d:ℕ} (k:Fin d→ℕ) (q p:Xspace d) :
    wignerN (physicalHermite k) (physicalHermite (0:Fin d→ℕ)) q p =
    ((Real.pi:ℂ)⁻¹)^d*gaussianFactor q p*conj (gammaCoeff (classicalParam q p) k) := by
  rw [wigner_hilbert _ _ _ _ EventuallyEq.rfl EventuallyEq.rfl,physicalHermite_zero,map_smul,
    reflect_vacuum_packet,inner_smul_left,inner_smul_left,coherent_inner_hermite]
  simp only [map_inv₀,Complex.conj_ofReal,gaussianFactor,map_prod]
  have h:(Real.sqrt (gramMass d):ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr (gramMass_pos d)).ne'
  field_simp
#print axioms physicalHermite_vacuum_cross
end
end Flandrin