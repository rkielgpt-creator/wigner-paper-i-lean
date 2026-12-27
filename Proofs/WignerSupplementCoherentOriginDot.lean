module
public import WignerSupplementCoherentPhysicalGaussianDot
public import FixedPacketGaussianDot

@[expose] public section

/-! Exact identification with the normalized generating packet in the
original paper (now the author's actual Schwartz map as well), the
usual Bargmann normalized monomial coefficients, and the exact
identity exponent (5.4). No basis approximation or matrix positivity
premise is added. All equalities are on the actual physical L²/packet
objects, not a substitute abstract coherent system. -/
open Complex MeasureTheory Matrix
open scoped Matrix BigOperators SchwartzMap ENNReal ComplexConjugate

noncomputable section
namespace Wigner.SupplementPV
open Flandrin

theorem coherentParam_quadratic_dot (z:ℂ) :
    (z/(Real.sqrt 2:ℂ))^2=z^2/2 := by
  have hsq : (Real.sqrt 2:ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  rw [div_pow,hsq]

theorem coherentParam_linear_dot (z:ℂ) :
    2*(z/(Real.sqrt 2:ℂ))=(Real.sqrt 2:ℂ)*z := by
  have hs : (Real.sqrt 2:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  have hsq : (Real.sqrt 2:ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  rw [←hsq]
  field_simp [hs] <;> ring

theorem normalizedCoherentScale_real_dot (d:ℕ) :
    (Real.sqrt (gramMass d))⁻¹=(Real.pi^(-(1/4:ℝ)))^d := by
  unfold gramMass
  rw [Real.sqrt_eq_rpow ((Real.sqrt Real.pi)^d),←Real.rpow_natCast (Real.sqrt Real.pi) d,
    ←Real.rpow_mul (Real.sqrt_nonneg Real.pi),Real.sqrt_eq_rpow Real.pi,
    ←Real.rpow_mul Real.pi_pos.le,←Real.rpow_neg Real.pi_pos.le,
    ←Real.rpow_natCast (Real.pi^(-(1/4:ℝ))) d,←Real.rpow_mul Real.pi_pos.le]
  congr 1
  ring

theorem normalizedCoherent_eq_authorPacket_dot {d:ℕ} (z:Fin d→ℂ) :
    normalizedCoherentDot z=(WignerPaperIFixedPacket.normalizedPacket d z).toLp 2 volume := by
  let a:ℂ:=(Real.sqrt (gramMass d):ℂ)⁻¹
  have hmass : a=((Real.pi^(-(1/4:ℝ)):ℝ):ℂ)^d := by
    unfold a
    exact_mod_cast normalizedCoherentScale_real_dot d
  unfold normalizedCoherentDot
  change a•packetLp (coherentParamDot z)=_
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul a (packetLp (coherentParamDot z)),packetLp_ae (coherentParamDot z),
    (WignerPaperIFixedPacket.normalizedPacket d z).coeFn_toLp (by norm_num : (2:ℝ≥0∞)≠0) volume]
    with x hx hp hs
  rw [hx,Pi.smul_apply,hp,hs,WignerPaperIFixedPacket.normalizedPacket_apply,
    hmass,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  change _*(∏ i,hermitePacket (coherentParamDot z i) (x i))=_
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  unfold hermitePacket coherentParamDot
  rw [coherentParam_quadratic_dot,coherentParam_linear_dot]

theorem normalizedCoherent_bargmann_dot {d:ℕ} (z:Fin d→ℂ) :
    bargmann d (normalizedCoherentDot z)=feature (coherentParamDot z) := by
  have hnm : (Real.sqrt (gramMass d):ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (gramMass_pos d)).ne'
  rw [normalizedCoherentDot,map_smul,bargmann_packet,scaledFeature,smul_smul,
    inv_mul_cancel₀ hnm,one_smul]

theorem sqrt_two_pow_dot (n:ℕ) :
    Real.sqrt ((2:ℝ)^n)=(Real.sqrt 2)^n := by
  apply (mul_self_inj_of_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _)).mp
  rw [Real.mul_self_sqrt (by positivity : 0≤(2:ℝ)^n),←mul_pow,
    Real.mul_self_sqrt (by norm_num : (0:ℝ)≤2)]

theorem normalizedCoherentMonomial_dot {d:ℕ} (z:Fin d→ℂ) (k:Fin d→ℕ) :
    bargmann d (normalizedCoherentDot z) k=
      ∏ i,(z i)^(k i)/(Real.sqrt (Nat.factorial (k i):ℝ):ℂ) := by
  rw [normalizedCoherent_bargmann_dot]
  change gammaCoeff (coherentParamDot z) k=_
  unfold gammaCoeff
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.sqrt_div (by positivity),sqrt_two_pow_dot]
  push_cast
  unfold coherentParamDot
  have h₂ : (Real.sqrt 2:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  have hk : (Real.sqrt (Nat.factorial (k i):ℝ):ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos (k i))).ne'
  rw [div_pow]
  field_simp [h₂,hk] <;> ring

theorem coherentParam_cross_dot (z w:ℂ) :
    2*(z/(Real.sqrt 2:ℂ))*conj (w/(Real.sqrt 2:ℂ))=z*conj w := by
  have hs : (Real.sqrt 2:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  have hsq : (Real.sqrt 2:ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  rw [map_div₀,Complex.conj_ofReal,←hsq]
  field_simp [hs]

theorem rawCoherent_axis_exponent_dot (a b:ℂ) :
    -2*(a*b)+(2*(a+b))^2/4+(2*Complex.I*(b-a))^2/4=2*a*b := by
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem gaussianResolvent_zero_dot (ι:Type*) [Fintype ι] [DecidableEq ι] :
    gaussianResolventDot (0:Matrix ι ι ℝ)=1 := by
  have hzero : realComplexMatrixDot (0:Matrix ι ι ℝ)=0 := by
    ext i j;simp [realComplexMatrixDot]
  simp [gaussianResolventDot,gaussianComplexMatrixDot,hzero]

/-- At the origin the actual normalized coherent Gaussian exponent is
precisely the reproducing kernel exponent z·conj w, not merely a
quadratic with unspecified central coefficients. -/
theorem coherentQuadraticExponent_zero_dot {d:ℕ} (z w:Fin d→ℂ) :
    coherentQuadraticExponentDot (0:Matrix (IndexP d) (IndexP d) ℝ) z w =
      ∑ i,z i*conj (w i) := by
  unfold coherentQuadraticExponentDot
  dsimp only
  rw [gaussianResolvent_zero_dot,Matrix.one_mulVec,dotProduct,Fintype.sum_sum_type]
  unfold rawPacketCrossDot rawPacketLinearDot
  simp only [Sum.elim_inl,Sum.elim_inr,←pow_two]
  rw [Finset.mul_sum,add_div,Finset.sum_div,Finset.sum_div,
    ←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←add_assoc,rawCoherent_axis_exponent_dot]
  exact coherentParam_cross_dot (z i) (w i)

theorem normalizedCoherentWeyl_zero_dot {d:ℕ} (z w:Fin d→ℂ) :
    normalizedCoherentWeylDot (0:Matrix (IndexP d) (IndexP d) ℝ) z w =
      Complex.exp (∑ i,z i*conj (w i)) := by
  rw [normalizedCoherentWeyl_kernel_dot _ (by simp) z w,
    normalizedCoherentVacuum_zero_dot,one_mul,coherentQuadraticExponent_zero_dot]

#print axioms coherentParam_quadratic_dot
#print axioms coherentParam_linear_dot
#print axioms normalizedCoherentScale_real_dot
#print axioms normalizedCoherent_eq_authorPacket_dot
#print axioms normalizedCoherent_bargmann_dot
#print axioms sqrt_two_pow_dot
#print axioms normalizedCoherentMonomial_dot
#print axioms coherentParam_cross_dot
#print axioms rawCoherent_axis_exponent_dot
#print axioms gaussianResolvent_zero_dot
#print axioms coherentQuadraticExponent_zero_dot
#print axioms normalizedCoherentWeyl_zero_dot
end Wigner.SupplementPV

