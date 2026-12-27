module
public import WignerSupplementRealPhaseGaussianResolventDot
public import FixedPhaseIntegral
public import SympMeasure
public import CovGroup
public import Forms

@[expose] public section

/-! Actual normalized coherent-matrix-element Gaussian of the Weyl
phase in Supplement (5.4). The author's exact physical cross-Wigner
packet formula and Haar coordinate split supply the integrable
Gaussian, and the frame-free resolvent supplies its quadratic exponent.
This is an equality of genuine physical Wigner pairings; identifying
the normalized Weyl operator with the chosen local metaplectic unitary
is a separate step. -/
open Complex MeasureTheory Matrix
open scoped Matrix BigOperators ComplexConjugate ComplexInnerProductSpace

noncomputable section
namespace Wigner.SupplementPV
open Flandrin

theorem splitP_measurePreserving_dot (d:ℕ) :
    MeasurePreserving (splitP d) (phaseVolume d) (volume:Measure (IndexP d→ℝ)) := by
  change MeasurePreserving (splitP d) volume volume
  let e₁:=MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)
  let e₂:=(MeasurableEquiv.sumPiEquivProdPi (fun _:IndexP d=>ℝ)).symm
  have h₁ : MeasurePreserving e₁ := volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)
  have h₂ : MeasurePreserving e₂ := volume_measurePreserving_sumPiEquivProdPi_symm
    (fun _:IndexP d=>ℝ)
  exact h₂.comp h₁

theorem splitP_integral_dot (d:ℕ) (f:(IndexP d→ℝ)→ℂ) :
    (∫ x:PhaseX d,f (splitP d x) ∂phaseVolume d)=∫ u:IndexP d→ℝ,f u :=
  (splitP_measurePreserving_dot d).integral_comp
    (splitP d).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding f

def rawPacketLinearDot {d:ℕ} (z w:Fin d→ℂ) : IndexP d→ℂ :=
  Sum.elim (fun i=>2*(z i+conj (w i))) (fun i=>2*Complex.I*(conj (w i)-z i))

def rawPacketCrossDot {d:ℕ} (z w:Fin d→ℂ) : ℂ := -2*∑ i,z i*conj (w i)

def rawPacketWignerConstantDot : ℂ :=
  (1/(2*(Real.pi:ℂ)))*(((Real.pi:ℂ)/ -(-(1/4:ℂ)))^(1/2:ℂ))

def phaseSignDot {d:ℕ} (L:Matrix (IndexP d) (IndexP d) ℝ) (x:PhaseX d) : ℂ :=
  Complex.exp (-Complex.I*((splitP d x⬝ᵥ(L*ᵥsplitP d x):ℝ):ℂ))

def rawCoherentWeylDot {d:ℕ} (L:Matrix (IndexP d) (IndexP d) ℝ)
    (z w:Fin d→ℂ) : ℂ :=
  ∫ x:PhaseX d,phaseSignDot L x*wignerPhase (packetLp z) (packetLp w) x ∂phaseVolume d

theorem rawPacketWigner_exponential_dot {d:ℕ} (z w:Fin d→ℂ) (x:PhaseX d) :
    wignerPhase (packetLp z) (packetLp w) x=(rawPacketWignerConstantDot^d)*
      Complex.exp (rawPacketCrossDot z w) * realPhaseGaussianDot
        (0:Matrix (IndexP d) (IndexP d) ℝ) (rawPacketLinearDot z w) (splitP d x) := by
  rw [Flandrin.FixedCount.Oscillator.packet_product]
  simp only [phasePlane,wigner1_packets,← rawPacketWignerConstantDot.eq_def,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Complex.exp_sum]
  unfold realPhaseGaussianDot
  simp only [Matrix.zero_mulVec,dotProduct_zero,Complex.ofReal_zero,mul_zero,sub_zero]
  rw [mul_assoc,←Complex.exp_add]
  congr 2
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  change (∑ i:Fin d,(-((x i).1:ℂ)^2-((x i).2:ℂ)^2+
      2*(((x i).1:ℂ)-Complex.I*(x i).2)*z i+
      2*(((x i).1:ℂ)+Complex.I*(x i).2)*conj (w i)-2*z i*conj (w i))) =
    (-2*∑ i,z i*conj (w i)) +
      (-( (∑ i:Fin d,((x i).1:ℂ)^2)+(∑ i:Fin d,((x i).2:ℂ)^2))+
       ((∑ i:Fin d,2*(z i+conj (w i))*((x i).1:ℂ))+
        (∑ i:Fin d,2*Complex.I*(conj (w i)-z i)*((x i).2:ℂ))))
  calc
    _ = ∑ i:Fin d, (-2*(z i*conj (w i)) -
        ((x i).1:ℂ)^2 - ((x i).2:ℂ)^2 +
        2*(z i+conj (w i))*((x i).1:ℂ) +
        2*Complex.I*(conj (w i)-z i)*((x i).2:ℂ)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
        Finset.sum_sub_distrib,←Finset.mul_sum]
      ring

theorem phaseSign_gaussian_product_dot {d:ℕ} (L:Matrix (IndexP d) (IndexP d) ℝ)
    (c:IndexP d→ℂ) (x:PhaseX d) :
    phaseSignDot L x * realPhaseGaussianDot
      (0:Matrix (IndexP d) (IndexP d) ℝ) c (splitP d x) =
        realPhaseGaussianDot L c (splitP d x) := by
  unfold phaseSignDot realPhaseGaussianDot
  simp only [Matrix.zero_mulVec,dotProduct_zero,Complex.ofReal_zero,mul_zero,sub_zero]
  rw [←Complex.exp_add]
  congr 1
  ring

theorem rawCoherentWeyl_gaussian_dot {d:ℕ} (L:Matrix (IndexP d) (IndexP d) ℝ)
    (z w:Fin d→ℂ) :
    rawCoherentWeylDot L z w=(rawPacketWignerConstantDot^d)*Complex.exp (rawPacketCrossDot z w)*
      ∫ u:IndexP d→ℝ,realPhaseGaussianDot L (rawPacketLinearDot z w) u := by
  unfold rawCoherentWeylDot
  have he (x:PhaseX d) :
      phaseSignDot L x*wignerPhase (packetLp z) (packetLp w) x =
        ((rawPacketWignerConstantDot^d)*Complex.exp (rawPacketCrossDot z w)) *
          realPhaseGaussianDot L (rawPacketLinearDot z w) (splitP d x) := by
    rw [rawPacketWigner_exponential_dot,←phaseSign_gaussian_product_dot L]
    ring
  simp_rw [he]
  rw [integral_const_mul,splitP_integral_dot]

theorem rawCoherentWeyl_integrable_dot {d:ℕ} (L:Matrix (IndexP d) (IndexP d) ℝ)
    (h:L.IsHermitian) (z w:Fin d→ℂ) :
    Integrable (fun x:PhaseX d=>phaseSignDot L x*wignerPhase (packetLp z) (packetLp w) x) (phaseVolume d) := by
  have he (x:PhaseX d) :
      phaseSignDot L x*wignerPhase (packetLp z) (packetLp w) x =
        ((rawPacketWignerConstantDot^d)*Complex.exp (rawPacketCrossDot z w)) *
          realPhaseGaussianDot L (rawPacketLinearDot z w) (splitP d x) := by
    rw [rawPacketWigner_exponential_dot,←phaseSign_gaussian_product_dot L]
    ring
  simp_rw [he]
  exact ((splitP_measurePreserving_dot d).integrable_comp_of_integrable
      (realPhaseGaussian_integrable_dot L h (rawPacketLinearDot z w))).const_mul _

def coherentParamDot {d:ℕ} (z:Fin d→ℂ) : Fin d→ℂ :=
  fun i=>z i/(Real.sqrt 2:ℂ)

def normalizedCoherentDot {d:ℕ} (z:Fin d→ℂ) : PhysicalH d :=
  (Real.sqrt (gramMass d):ℂ)⁻¹ • packetLp (coherentParamDot z)

/-- Sesquilinearity of the actual physical Wigner distribution, not
a formal convenience about the packet coefficients. -/
theorem wignerPhase_scale_dot {d:ℕ} (a b:ℂ) (F G:PhysicalH d) (x:PhaseX d) :
    wignerPhase (a•F) (b•G) x=(a*conj b)*wignerPhase F G x := by
  rw [literalHilbert,literalHilbert,map_smul,inner_smul_left,inner_smul_right]
  ring

def normalizedCoherentWeylDot {d:ℕ} (L:Matrix (IndexP d) (IndexP d) ℝ)
    (z w:Fin d→ℂ) : ℂ :=
  ∫ x:PhaseX d,phaseSignDot L x*wignerPhase (normalizedCoherentDot z)
    (normalizedCoherentDot w) x ∂phaseVolume d

theorem normalizedCoherentWeyl_raw_dot {d:ℕ} (L:Matrix (IndexP d) (IndexP d) ℝ)
    (z w:Fin d→ℂ) :
    normalizedCoherentWeylDot L z w=(gramMass d:ℂ)⁻¹*
      rawCoherentWeylDot L (coherentParamDot z) (coherentParamDot w) := by
  let a:ℂ := (Real.sqrt (gramMass d):ℂ)⁻¹
  have hnorm : a*conj a=(gramMass d:ℂ)⁻¹ := by
    have hsq : (Real.sqrt (gramMass d):ℂ)^2=(gramMass d:ℂ) := by
      exact_mod_cast Real.sq_sqrt (gramMass_pos d).le
    dsimp [a]
    rw [map_inv₀,Complex.conj_ofReal,←_root_.mul_inv_rev,←pow_two,hsq]
  unfold normalizedCoherentWeylDot rawCoherentWeylDot
  have he (x:PhaseX d) :
      phaseSignDot L x*wignerPhase (normalizedCoherentDot z) (normalizedCoherentDot w) x =
        (gramMass d:ℂ)⁻¹*(phaseSignDot L x*wignerPhase (packetLp (coherentParamDot z))
          (packetLp (coherentParamDot w)) x) := by
    change phaseSignDot L x*wignerPhase (a•packetLp (coherentParamDot z))
      (a•packetLp (coherentParamDot w)) x=_
    rw [wignerPhase_scale_dot,hnorm]
    ring
  simp_rw [he]
  rw [integral_const_mul]

def normalizedCoherentVacuumDot {d:ℕ} (L:Matrix (IndexP d) (IndexP d) ℝ) : ℂ :=
  normalizedCoherentWeylDot L 0 0

def coherentQuadraticExponentDot {d:ℕ} (L:Matrix (IndexP d) (IndexP d) ℝ)
    (z w:Fin d→ℂ) : ℂ :=
  let c:=rawPacketLinearDot (coherentParamDot z) (coherentParamDot w)
  rawPacketCrossDot (coherentParamDot z) (coherentParamDot w)+
    (c⬝ᵥ(gaussianResolventDot L*ᵥc))/4

/-- The actual Gaussian packet-integral kernel with rational quadratic
coefficient and actual scalar vacuum coefficient. This holds for every
real symmetric phase matrix, even indefinite and repeated-spectrum. -/
theorem normalizedCoherentWeyl_kernel_dot {d:ℕ} (L:Matrix (IndexP d) (IndexP d) ℝ)
    (h:L.IsHermitian) (z w:Fin d→ℂ) :
    normalizedCoherentWeylDot L z w=normalizedCoherentVacuumDot L *
      Complex.exp (coherentQuadraticExponentDot L z w) := by
  have hparam : coherentParamDot (0:Fin d→ℂ)=0 := by ext i;simp [coherentParamDot]
  have hlin : rawPacketLinearDot (0:Fin d→ℂ) 0=0 := by
    ext i;cases i <;> simp [rawPacketLinearDot]
  have hcross : rawPacketCrossDot (0:Fin d→ℂ) 0=0 := by simp [rawPacketCrossDot]
  unfold normalizedCoherentVacuumDot coherentQuadraticExponentDot
  rw [normalizedCoherentWeyl_raw_dot L z w,normalizedCoherentWeyl_raw_dot L 0 0,
    rawCoherentWeyl_gaussian_dot,rawCoherentWeyl_gaussian_dot,hparam,hlin,hcross,Complex.exp_zero,
    mul_one,realPhaseGaussian_resolvent_integral_dot L h]
  rw [Complex.exp_add]
  simp only [gaussianVacuumIntegralDot]
  ring

theorem normalizedCoherentVacuum_zero_dot (d:ℕ) :
    normalizedCoherentVacuumDot (0:Matrix (IndexP d) (IndexP d) ℝ)=1 := by
  have hr:=Flandrin.FixedCount.Oscillator.oscillator_packet (0:Fin d→ℝ) (0:Fin d→ℂ) 0
  have hraw : rawCoherentWeylDot (0:Matrix (IndexP d) (IndexP d) ℝ) 0 0=(gramMass d:ℂ) := by
    simpa [rawCoherentWeylDot,phaseSignDot,Flandrin.quadraticWindow,
      Flandrin.FixedCount.Oscillator.packetScalar,Flandrin.FixedCount.Oscillator.rotate,
      packetLp_gram,gramMass] using hr
  unfold normalizedCoherentVacuumDot
  rw [normalizedCoherentWeyl_raw_dot]
  have hparam:coherentParamDot (0:Fin d→ℂ)=0 := by ext i;simp [coherentParamDot]
  rw [hparam,hraw,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (gramMass_pos d).ne')]

#print axioms splitP_measurePreserving_dot
#print axioms splitP_integral_dot
#print axioms rawPacketWigner_exponential_dot
#print axioms phaseSign_gaussian_product_dot
#print axioms rawCoherentWeyl_gaussian_dot
#print axioms rawCoherentWeyl_integrable_dot
#print axioms wignerPhase_scale_dot
#print axioms normalizedCoherentWeyl_raw_dot
#print axioms normalizedCoherentWeyl_kernel_dot
#print axioms normalizedCoherentVacuum_zero_dot
end Wigner.SupplementPV

