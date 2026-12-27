module
public import WignerSupplementVacuumDeterminantDot
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-! True near-origin branch of the physical vacuum scalar, and the
smooth scalar prefactor for the normalized metaplectic coherent
kernel. The phase is fixed by the actual vacuum integral at zero,
not by independently choosing square roots for each parameter.
Local C² and uniform 0,1,2 derivative bounds are proved without
differentiating a chosen eigenframe. -/
open Complex MeasureTheory Matrix Filter
open scoped Matrix BigOperators Topology Matrix.Norms.Elementwise ComplexInnerProductSpace
noncomputable section
namespace Wigner.SupplementPV
open Flandrin

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

def gaussianVacuumPrincipalDot (L:Matrix ι ι ℝ) : ℂ :=
  (gaussianComplexMatrixDot L).det^(-(1/2:ℂ))

theorem complexNegativeHalfPower_square_dot {z:ℂ} (hz:z≠0) :
    (z^(-(1/2:ℂ)))^2*z=1 := by
  rw [←Complex.cpow_nat_mul,show ((↑(2:ℕ)):ℂ)*(-(1/2:ℂ)) = -1 by norm_num,
    Complex.cpow_neg_one,inv_mul_cancel₀ hz]

theorem gaussianVacuumPrincipal_zero_dot (ι:Type*) [Fintype ι] [DecidableEq ι] :
    gaussianVacuumPrincipalDot (0:Matrix ι ι ℝ)=1 := by
  simp [gaussianVacuumPrincipalDot,gaussianComplexMatrix_zero_dot]

theorem gaussianComplexDet_contDiff_dot :
    ContDiff ℝ 2 (fun L:Matrix ι ι ℝ=>(gaussianComplexMatrixDot L).det) := by
  classical
  unfold gaussianComplexMatrixDot realComplexMatrixDot
  simp_rw [Matrix.det_apply',Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,
    show ∀ x : ℝ, Complex.ofRealHom x = Complex.ofRealCLM x from fun _ => rfl]
  fun_prop

theorem metaplecticDet_contDiff_dot (J:Matrix ι ι ℝ) :
    ContDiff ℝ 2 (fun L:Matrix ι ι ℝ=>((1+J*L).det:ℂ)) := by
  classical
  have hreal : ContDiff ℝ 2 (fun L:Matrix ι ι ℝ=>(1+J*L).det) := by
    simp_rw [Matrix.det_apply',Matrix.add_apply,Matrix.mul_apply]
    fun_prop
  exact Complex.ofRealCLM.contDiff.comp hreal

theorem complexPower_contDiffAtOne_dot (p:ℂ) :
    ContDiffAt ℝ 2 (fun z:ℂ=>z^p) (1:ℂ) := by
  have h₁ : AnalyticAt ℂ (fun z:ℂ=>z) (1:ℂ):=analyticAt_id
  have h₂ : AnalyticAt ℂ (fun _:ℂ=>p) (1:ℂ):=analyticAt_const
  have ha := h₁.cpow h₂ (by simp [Complex.mem_slitPlane_iff])
  exact (ha.contDiffAt : ContDiffAt ℂ 2 (fun z:ℂ=>z^p) 1).restrict_scalars ℝ

theorem gaussianVacuumPrincipal_contDiffAtZero_dot :
    ContDiffAt ℝ 2 (gaussianVacuumPrincipalDot (ι:=ι)) 0 := by
  have hd : (gaussianComplexMatrixDot (0:Matrix ι ι ℝ)).det=1 := by
    simp [gaussianComplexMatrix_zero_dot]
  have hc : ContDiffAt ℝ 2 (fun z:ℂ=>z^(-(1/2:ℂ)))
      (gaussianComplexMatrixDot (0:Matrix ι ι ℝ)).det := by
    rw [hd]
    exact complexPower_contDiffAtOne_dot (-(1/2:ℂ))
  exact hc.comp 0 gaussianComplexDet_contDiff_dot.contDiffAt

/-- Local scalar equality, with the branch selected by actual integral
continuity and the exact V(0)=1. No sign ambiguity remains. The only
matrix condition is the literal real symmetry required by the paper. -/
theorem normalizedVacuum_principal_eventually_dot {E:Type*} [TopologicalSpace E] {d:ℕ}
    (L:E→Matrix (IndexP d) (IndexP d) ℝ) (x₀:E)
    (hL₀:L x₀=0) (hs:∀ x,(L x).IsHermitian) (hL:ContinuousAt L x₀) :
    (fun x=>normalizedCoherentVacuumDot (L x)) =ᶠ[𝓝 x₀]
      (fun x=>gaussianVacuumPrincipalDot (L x)) := by
  have hV : ContinuousAt (fun x=>normalizedCoherentVacuumDot (L x)) x₀ :=
    (normalizedVacuum_continuous_dot d).continuousAt.comp hL
  have hroot : ContinuousAt (gaussianVacuumPrincipalDot (ι:=IndexP d)) (L x₀) := by
    rw [hL₀]
    exact gaussianVacuumPrincipal_contDiffAtZero_dot.continuousAt
  have hR : ContinuousAt (fun x=>gaussianVacuumPrincipalDot (L x)) x₀ := hroot.comp hL
  have hsum : ContinuousAt (fun x=>normalizedCoherentVacuumDot (L x)+gaussianVacuumPrincipalDot (L x)) x₀ :=
    hV.add hR
  have hsum₀ : normalizedCoherentVacuumDot (L x₀)+gaussianVacuumPrincipalDot (L x₀)≠0 := by
    rw [hL₀,normalizedCoherentVacuum_zero_dot,gaussianVacuumPrincipal_zero_dot]
    norm_num
  filter_upwards [hsum.eventually_ne hsum₀] with x hx
  have hd := gaussianComplexMatrix_det_ne_zero_dot (L x) (hs x)
  have hv:=normalizedVacuum_square_det_dot (L x) (hs x)
  have hr : (gaussianVacuumPrincipalDot (L x))^2*(gaussianComplexMatrixDot (L x)).det=1 :=
    complexNegativeHalfPower_square_dot hd
  have hsq : (normalizedCoherentVacuumDot (L x))^2=(gaussianVacuumPrincipalDot (L x))^2 :=
    mul_right_cancel₀ hd (hv.trans hr.symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he|he
  · exact he
  · exfalso
    apply hx
    rw [he,neg_add_cancel]

theorem normalizedVacuum_contDiffAt_dot {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d:ℕ}
    (L:E→Matrix (IndexP d) (IndexP d) ℝ) (x₀:E)
    (hL₀:L x₀=0) (hs:∀ x,(L x).IsHermitian) (hL:ContDiffAt ℝ 2 L x₀) :
    ContDiffAt ℝ 2 (fun x=>normalizedCoherentVacuumDot (L x)) x₀ := by
  have hp : ContDiffAt ℝ 2 (gaussianVacuumPrincipalDot (ι:=IndexP d)) (L x₀) := by
    rw [hL₀];exact gaussianVacuumPrincipal_contDiffAtZero_dot
  exact (hp.comp x₀ hL).congr_of_eventuallyEq
    (normalizedVacuum_principal_eventually_dot L x₀ hL₀ hs hL.continuousAt)

/-- This is exactly the determinant amplitude of (5.1). In the paper's
q,p convention J is Matrix.J (Fin d) ℝ. Positivity near zero fixes the
positive real root. No normalization of the physical operator is
assumed in this definition. -/
def metaplecticAmplitudeDot (J L:Matrix ι ι ℝ) : ℂ :=
  ((1+J*L).det:ℂ)^(-(1/2:ℂ))

theorem metaplecticAmplitude_inverse_dot (J L:Matrix ι ι ℝ) :
    (metaplecticAmplitudeDot J L)⁻¹=((1+J*L).det:ℂ)^(1/2:ℂ) := by
  rw [metaplecticAmplitudeDot,Complex.cpow_neg,inv_inv]

theorem metaplecticAmplitude_positiveRoot_dot (J L:Matrix ι ι ℝ) (h:0<(1+J*L).det) :
    metaplecticAmplitudeDot J L=((Real.sqrt ((1+J*L).det):ℂ))⁻¹ := by
  unfold metaplecticAmplitudeDot
  rw [Complex.cpow_neg,Real.sqrt_eq_rpow,Complex.ofReal_cpow h.le] <;> norm_num

theorem metaplecticAmplitude_inverse_contDiffAtZero_dot (J:Matrix ι ι ℝ) :
    ContDiffAt ℝ 2 (fun L=>(metaplecticAmplitudeDot J L)⁻¹) 0 := by
  have hd : ((1+J*(0:Matrix ι ι ℝ)).det:ℂ)=1 := by simp
  have h : ContDiffAt ℝ 2 (fun z:ℂ=>z^(1/2:ℂ)) ((1+J*(0:Matrix ι ι ℝ)).det:ℂ) := by
    rw [hd]
    exact complexPower_contDiffAtOne_dot (1/2:ℂ)
  simp_rw [metaplecticAmplitude_inverse_dot]
  exact h.comp (f:=fun L : Matrix ι ι ℝ => ((1+J*L).det:ℂ)) 0
    (metaplecticDet_contDiff_dot J).contDiffAt

def normalizedCayleyVacuumDot {d:ℕ} (J L:Matrix (IndexP d) (IndexP d) ℝ) : ℂ :=
  (metaplecticAmplitudeDot J L)⁻¹*normalizedCoherentVacuumDot L

theorem normalizedCayleyVacuum_zero_dot {d:ℕ} (J:Matrix (IndexP d) (IndexP d) ℝ) :
    normalizedCayleyVacuumDot J 0=1 := by
  simp [normalizedCayleyVacuumDot,metaplecticAmplitudeDot,normalizedCoherentVacuum_zero_dot]

theorem normalizedCayleyVacuum_contDiffAt_dot {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d:ℕ}
    (J:Matrix (IndexP d) (IndexP d) ℝ) (L:E→Matrix (IndexP d) (IndexP d) ℝ) (x₀:E)
    (hL₀:L x₀=0) (hs:∀ x,(L x).IsHermitian) (hL:ContDiffAt ℝ 2 L x₀) :
    ContDiffAt ℝ 2 (fun x=>normalizedCayleyVacuumDot J (L x)) x₀ := by
  have hm : ContDiffAt ℝ 2 (fun X=>(metaplecticAmplitudeDot J X)⁻¹) (L x₀) := by
    rw [hL₀]
    exact metaplecticAmplitude_inverse_contDiffAtZero_dot J
  exact (hm.comp x₀ hL).mul (normalizedVacuum_contDiffAt_dot L x₀ hL₀ hs hL)

/-- General uniform derivative statement needed by the weighted
Gaussian envelope; compactness is not postulated: finite-order
continuity at the origin yields a genuine neighborhood and bound. -/
theorem contDiffAt_two_local_derivative_bound_dot {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f:E→ℂ) (x₀:E) (hf:ContDiffAt ℝ 2 f x₀) :
    ∃ ε C:ℝ,0<ε ∧ 0≤C ∧ ∀ x:E,dist x x₀<ε →
      ContDiffAt ℝ 2 f x ∧ ∀ k:ℕ,k≤2→‖iteratedFDeriv ℝ k f x‖≤C := by
  let C:ℝ:=1+‖iteratedFDeriv ℝ 0 f x₀‖+‖iteratedFDeriv ℝ 1 f x₀‖+
    ‖iteratedFDeriv ℝ 2 f x₀‖
  have h₀ : ∀ᶠ x in 𝓝 x₀,‖iteratedFDeriv ℝ 0 f x‖<C :=
    (hf.continuousAt_iteratedFDeriv (k:=0) (by norm_num)).norm.eventually_lt continuousAt_const (by
      dsimp [C]; linarith [norm_nonneg (iteratedFDeriv ℝ 1 f x₀),norm_nonneg (iteratedFDeriv ℝ 2 f x₀)])
  have h₁ : ∀ᶠ x in 𝓝 x₀,‖iteratedFDeriv ℝ 1 f x‖<C :=
    (hf.continuousAt_iteratedFDeriv (k:=1) (by norm_num)).norm.eventually_lt continuousAt_const (by
      dsimp [C]; linarith [norm_nonneg (iteratedFDeriv ℝ 0 f x₀),norm_nonneg (iteratedFDeriv ℝ 2 f x₀)])
  have h₂ : ∀ᶠ x in 𝓝 x₀,‖iteratedFDeriv ℝ 2 f x‖<C :=
    (hf.continuousAt_iteratedFDeriv (k:=2) (by norm_num)).norm.eventually_lt continuousAt_const (by
      dsimp [C]; linarith [norm_nonneg (iteratedFDeriv ℝ 0 f x₀),norm_nonneg (iteratedFDeriv ℝ 1 f x₀)])
  have hh : ∀ᶠ x in 𝓝 x₀,ContDiffAt ℝ 2 f x ∧ ∀ k:ℕ,k≤2→‖iteratedFDeriv ℝ k f x‖≤C := by
    filter_upwards [hf.eventually (by norm_num),h₀,h₁,h₂] with x hx hx₀ hx₁ hx₂
    refine ⟨hx,?_⟩
    intro k hk
    interval_cases k
    · exact hx₀.le
    · exact hx₁.le
    · exact hx₂.le
  obtain ⟨ε,hε,h⟩:=Metric.eventually_nhds_iff.mp hh
  exact ⟨ε,C,hε,by positivity,fun x hx=>h hx⟩

/-- Literal two-axis phase matrix and actual bounded C² scalar
prefactor for (5.4). No artificial envelope assumption is needed
for this part of the physical kernel. -/
def coherentPhaseXYDot {d:ℕ} (P Q:Matrix (IndexP d) (IndexP d) ℝ) (xy:ℝ×ℝ) :
    Matrix (IndexP d) (IndexP d) ℝ := xy.1 • P+xy.2 • Q

theorem coherentPhaseXY_hermitian_dot {d:ℕ} (P Q:Matrix (IndexP d) (IndexP d) ℝ)
    (hP:P.IsHermitian) (hQ:Q.IsHermitian) (xy:ℝ×ℝ) :
    (coherentPhaseXYDot P Q xy).IsHermitian :=
  (hP.smul (show IsSelfAdjoint xy.1 by simp [IsSelfAdjoint])).add
    (hQ.smul (show IsSelfAdjoint xy.2 by simp [IsSelfAdjoint]))

theorem coherentPhaseXY_contDiff_dot {d:ℕ} (P Q:Matrix (IndexP d) (IndexP d) ℝ) :
    ContDiff ℝ 2 (coherentPhaseXYDot P Q) := by
  unfold coherentPhaseXYDot
  fun_prop

theorem normalizedCayleyVacuum_xy_local_bounds_dot {d:ℕ}
    (P Q:Matrix (IndexP d) (IndexP d) ℝ) (hP:P.IsHermitian) (hQ:Q.IsHermitian) :
    let f:=fun xy:ℝ×ℝ=>normalizedCayleyVacuumDot (Matrix.J (Fin d) ℝ) (coherentPhaseXYDot P Q xy)
    ∃ ε C:ℝ,0<ε ∧ 0≤C ∧ ∀ xy:ℝ×ℝ,dist xy 0<ε→
      ContDiffAt ℝ 2 f xy ∧ ∀ k:ℕ,k≤2→‖iteratedFDeriv ℝ k f xy‖≤C := by
  dsimp only
  apply contDiffAt_two_local_derivative_bound_dot
  exact normalizedCayleyVacuum_contDiffAt_dot (Matrix.J (Fin d) ℝ) (coherentPhaseXYDot P Q) 0
    (by simp [coherentPhaseXYDot]) (coherentPhaseXY_hermitian_dot P Q hP hQ)
    (coherentPhaseXY_contDiff_dot P Q).contDiffAt

/-- The determinant is genuinely positive in a neighborhood of the
identity; the branch above is exactly the paper's real amplitude. -/
theorem metaplecticDet_eventually_positive_dot (J:Matrix ι ι ℝ) :
    ∀ᶠ L in 𝓝 (0:Matrix ι ι ℝ),0<(1+J*L).det := by
  have hc : ContinuousAt (fun L:Matrix ι ι ℝ=>(1+J*L).det) 0 := by
    simp_rw [Matrix.det_apply', Matrix.add_apply, Matrix.mul_apply]
    apply Continuous.continuousAt
    fun_prop
  exact continuousAt_const.eventually_lt hc (by simp)

theorem metaplecticAmplitude_ne_zero_dot (J L:Matrix ι ι ℝ) (h:0<(1+J*L).det) :
    metaplecticAmplitudeDot J L≠0 := by
  rw [metaplecticAmplitude_positiveRoot_dot J L h]
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h).ne')

/-- Actual normalized physical Weyl packet form. This is already a
physical Gaussian, not an arbitrary chosen symbol; identifying the
form with a metaplectic unitary remains the separate (5.1) theorem. -/
def normalizedCayleyWeylDot {d:ℕ} (J L:Matrix (IndexP d) (IndexP d) ℝ)
    (z w:Fin d→ℂ) : ℂ :=
  (metaplecticAmplitudeDot J L)⁻¹*normalizedCoherentWeylDot L z w

theorem normalizedCayleyWeyl_kernel_dot {d:ℕ} (J L:Matrix (IndexP d) (IndexP d) ℝ)
    (h:L.IsHermitian) (z w:Fin d→ℂ) :
    normalizedCayleyWeylDot J L z w=normalizedCayleyVacuumDot J L*
      Complex.exp (coherentQuadraticExponentDot L z w) := by
  simp only [normalizedCayleyWeylDot,normalizedCoherentWeyl_kernel_dot L h,
    normalizedCayleyVacuumDot,mul_assoc]

/-- Thin exact join for an independently proved literal (5.1)
realization; it does not assert that realization as a new theorem. -/
theorem normalizedCayleyWeyl_of_exact_pairing_dot {d:ℕ} (J L:Matrix (IndexP d) (IndexP d) ℝ)
    (h:L.IsHermitian) (hm:0<(1+J*L).det) (U:PhysicalH d→L[ℂ]PhysicalH d) (z w:Fin d→ℂ)
    (hphysical:normalizedCoherentWeylDot L z w=metaplecticAmplitudeDot J L*
      ⟪normalizedCoherentDot w,U (normalizedCoherentDot z)⟫) :
    ⟪normalizedCoherentDot w,U (normalizedCoherentDot z)⟫ =
      normalizedCayleyVacuumDot J L*Complex.exp (coherentQuadraticExponentDot L z w) := by
  have he : normalizedCayleyWeylDot J L z w=
      ⟪normalizedCoherentDot w,U (normalizedCoherentDot z)⟫ := by
    rw [normalizedCayleyWeylDot,hphysical,←mul_assoc,
      inv_mul_cancel₀ (metaplecticAmplitude_ne_zero_dot J L hm),one_mul]
  exact he.symm.trans (normalizedCayleyWeyl_kernel_dot J L h z w)

#print axioms metaplecticDet_eventually_positive_dot
#print axioms metaplecticAmplitude_ne_zero_dot
#print axioms normalizedCayleyWeyl_kernel_dot
#print axioms normalizedCayleyWeyl_of_exact_pairing_dot
#print axioms complexNegativeHalfPower_square_dot
#print axioms gaussianVacuumPrincipal_zero_dot
#print axioms gaussianComplexDet_contDiff_dot
#print axioms metaplecticDet_contDiff_dot
#print axioms complexPower_contDiffAtOne_dot
#print axioms gaussianVacuumPrincipal_contDiffAtZero_dot
#print axioms normalizedVacuum_principal_eventually_dot
#print axioms normalizedVacuum_contDiffAt_dot
#print axioms metaplecticAmplitude_inverse_dot
#print axioms metaplecticAmplitude_positiveRoot_dot
#print axioms metaplecticAmplitude_inverse_contDiffAtZero_dot
#print axioms normalizedCayleyVacuum_zero_dot
#print axioms normalizedCayleyVacuum_contDiffAt_dot
#print axioms contDiffAt_two_local_derivative_bound_dot
#print axioms coherentPhaseXY_hermitian_dot
#print axioms coherentPhaseXY_contDiff_dot
#print axioms normalizedCayleyVacuum_xy_local_bounds_dot
end Wigner.SupplementPV

