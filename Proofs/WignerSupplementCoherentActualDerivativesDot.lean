module
public import WignerSupplementCoherentWeightedMarginDot
public import WignerSupplementCoherentDerivativeEnvelopeDot
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section
/-! Actual local derivative bounds in (5.4), from the frame-free
resolvent and actual normalized vacuum scalar. Matrix inverse
entries are rational near zero. The fixed packet exponent is a real
linear functional of that inverse plus a constant, so all derivative
bounds are quadratic in the packet energy. -/
open Complex MeasureTheory Matrix Filter
open scoped Matrix.Norms.Elementwise Matrix BigOperators Topology ComplexConjugate ComplexInnerProductSpace

noncomputable section
namespace Wigner.SupplementPV
open Flandrin

theorem gaussianResolvent_contDiffAt_zero_weighted_dot (d:ℕ) :
    ContDiffAt ℝ 2
      (gaussianResolventDot : Matrix (IndexP d) (IndexP d) ℝ→
        Matrix (IndexP d) (IndexP d) ℂ) 0 := by
  classical
  apply contDiffAt_pi.2
  intro i
  apply contDiffAt_pi.2
  intro j
  have hd := (gaussianComplexDet_contDiff_dot (ι:=IndexP d)).contDiffAt (x:=0)
  have hd0 : (gaussianComplexMatrixDot (0:Matrix (IndexP d) (IndexP d) ℝ)).det≠0 := by
    simp [gaussianComplexMatrix_zero_weightedBand_dot]
  have hi := hd.inv hd0
  have hAdj : ContDiff ℝ 2 (fun L:Matrix (IndexP d) (IndexP d) ℝ =>
      (gaussianComplexMatrixDot L).adjugate i j) := by
    simp_rw [Matrix.adjugate_apply,Matrix.det_apply']
    apply ContDiff.sum
    intro σ _
    apply contDiff_const.mul
    apply contDiff_prod
    intro k _
    by_cases hk : σ k=j
    · simp only [hk, Matrix.updateRow_self]; exact contDiff_const
    · simp only [Matrix.updateRow_ne hk,gaussianComplexMatrixDot,
        realComplexMatrixDot,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply, 
        show ∀ x : ℝ, Complex.ofRealHom x = Complex.ofRealCLM x from fun _ => rfl]
      fun_prop
  simpa [gaussianResolventDot,Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
    using hi.mul hAdj.contDiffAt

theorem coherentResolventXY_contDiffAt_zero_dot {d:ℕ} (P Q:Matrix (IndexP d) (IndexP d) ℝ) :
    ContDiffAt ℝ 2 (fun p:XYDot=>gaussianResolventDot (coherentPhaseXYDot P Q p)) 0 := by
  have h := gaussianResolvent_contDiffAt_zero_weighted_dot d
  have h0 : coherentPhaseXYDot P Q (0:XYDot)=0:=by simp [coherentPhaseXYDot]
  rw [←h0] at h
  exact h.comp 0 (coherentPhaseXY_contDiff_dot P Q).contDiffAt

/-- Matrix-valued variant of the author's compact local C² bound,
using genuine continuity of the iterated derivative at zero. -/
theorem localC2_normed_bounds_dot {E0 F0:Type*} [NormedAddCommGroup E0] [NormedSpace ℝ E0]
    [NormedAddCommGroup F0] [NormedSpace ℝ F0]
    (f:E0→F0) (x₀:E0) (hf:ContDiffAt ℝ 2 f x₀) :
    ∃ r C:ℝ,0<r ∧ 0≤C ∧ ∀ x,dist x x₀<r →
      ContDiffAt ℝ 2 f x ∧ ∀ n:ℕ,n≤2→‖iteratedFDeriv ℝ n f x‖≤C := by
  let C:=1+‖iteratedFDeriv ℝ 0 f x₀‖+‖iteratedFDeriv ℝ 1 f x₀‖+‖iteratedFDeriv ℝ 2 f x₀‖
  have h0 : ∀ᶠ x in 𝓝 x₀,‖iteratedFDeriv ℝ 0 f x‖<C :=
    (hf.continuousAt_iteratedFDeriv (k:=0) (by norm_num)).norm.eventually_lt continuousAt_const
      (by dsimp [C]; linarith [norm_nonneg (iteratedFDeriv ℝ 1 f x₀),norm_nonneg (iteratedFDeriv ℝ 2 f x₀)])
  have h1 : ∀ᶠ x in 𝓝 x₀,‖iteratedFDeriv ℝ 1 f x‖<C :=
    (hf.continuousAt_iteratedFDeriv (k:=1) (by norm_num)).norm.eventually_lt continuousAt_const
      (by dsimp [C]; linarith [norm_nonneg (iteratedFDeriv ℝ 0 f x₀),norm_nonneg (iteratedFDeriv ℝ 2 f x₀)])
  have h2 : ∀ᶠ x in 𝓝 x₀,‖iteratedFDeriv ℝ 2 f x‖<C :=
    (hf.continuousAt_iteratedFDeriv (k:=2) (by norm_num)).norm.eventually_lt continuousAt_const
      (by dsimp [C]; linarith [norm_nonneg (iteratedFDeriv ℝ 0 f x₀),norm_nonneg (iteratedFDeriv ℝ 1 f x₀)])
  have hh : ∀ᶠ x in 𝓝 x₀,ContDiffAt ℝ 2 f x ∧ ∀ n:ℕ,n≤2→‖iteratedFDeriv ℝ n f x‖≤C := by
    filter_upwards [hf.eventually (by norm_num),h0,h1,h2] with x hx hx0 hx1 hx2
    refine ⟨hx,?_⟩
    intro n hn
    interval_cases n
    · exact hx0.le
    · exact hx1.le
    · exact hx2.le
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp hh
  exact ⟨r,C,hr,by dsimp [C]; positivity,fun x hx=>h hx⟩

def coherentExponentLinearDot {d:ℕ} (c:IndexP d→ℂ) :
    Matrix (IndexP d) (IndexP d) ℂ→ₗ[ℝ]ℂ where
  toFun A := (c⬝ᵥ(A*ᵥc))/4
  map_add' A B := by simp [Matrix.add_mulVec,dotProduct_add]; ring
  map_smul' r A := by simp [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]; ring

def coherentExponentCLM_Dot {d:ℕ} (c:IndexP d→ℂ) :
    Matrix (IndexP d) (IndexP d) ℂ→L[ℝ]ℂ :=
  LinearMap.toContinuousLinearMap (coherentExponentLinearDot c)

theorem coherentExponentCLM_norm_dot {d:ℕ} (c:IndexP d→ℂ) :
    (coherentExponentCLM_Dot c).opNorm≤(Fintype.card (IndexP d))*(∑ i,‖c i‖^2)/4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro A
  have h (i j:IndexP d) : ‖A i j‖≤‖A‖:=
    Matrix.norm_apply_le_norm A
  have hB := complex_bilinear_entry_bound_dot A c (norm_nonneg A) h
  change ‖(c⬝ᵥ(A*ᵥc))/4‖≤_
  rw [norm_div]
  calc
    _ ≤ ‖A‖*(Fintype.card (IndexP d))*(∑ i,‖c i‖^2)/4 := by
      simpa using div_le_div_of_nonneg_right hB (by norm_num : (0:ℝ)≤4)
    _ = _ := by ring

theorem coherentExponentXY_contDiff_bound_dot {d:ℕ} (P Q:Matrix (IndexP d) (IndexP d) ℝ)
    (p:XYDot) (z w:Fin d→ℂ) {C:ℝ} (hC:0≤C)
    (hR:ContDiffAt ℝ 2 (fun x:XYDot=>gaussianResolventDot (coherentPhaseXYDot P Q x)) p)
    (hRbound:∀ n:ℕ,n≤2→‖iteratedFDeriv ℝ n
      (fun x:XYDot=>gaussianResolventDot (coherentPhaseXYDot P Q x)) p‖≤C) :
    ContDiffAt ℝ 2 (fun x:XYDot=>coherentQuadraticExponentDot (coherentPhaseXYDot P Q x) z w) p ∧
      ∀ n:ℕ,1≤n→n≤2→‖iteratedFDeriv ℝ n
        (fun x:XYDot=>coherentQuadraticExponentDot (coherentPhaseXYDot P Q x) z w) p‖≤
          C*(Fintype.card (IndexP d))*(coherentSqSumDot z+coherentSqSumDot w) := by
  let c:=rawPacketLinearDot (coherentParamDot z) (coherentParamDot w)
  let B:=coherentExponentCLM_Dot c
  let R:=fun x:XYDot=>gaussianResolventDot (coherentPhaseXYDot P Q x)
  let k:=rawPacketCrossDot (coherentParamDot z) (coherentParamDot w)
  have he : (fun x:XYDot=>coherentQuadraticExponentDot (coherentPhaseXYDot P Q x) z w)=
      fun x=>B (R x)+k := by
    funext x
    unfold coherentQuadraticExponentDot
    change k+(c⬝ᵥ(R x*ᵥc))/4=(c⬝ᵥ(R x*ᵥc))/4+k
    ring
  rw [he]
  refine ⟨(B.contDiff.contDiffAt.comp p hR).add contDiffAt_const,?_⟩
  intro n hn hn2
  rw [iteratedFDeriv_add_const_apply hn]
  have hh := B.iteratedFDeriv_comp_left (i:=n) hR (by exact_mod_cast hn2)
  change iteratedFDeriv ℝ n (B ∘ R) p = _ at hh
  rw [show (fun x=>B (R x))=B∘R by rfl,hh]
  have hB := coherentExponentCLM_norm_dot c
  dsimp [c] at hB
  rw [rawPacketLinear_normSq_dot] at hB
  have hpz := coherentSqSum_nonneg_dot z
  have hpw := coherentSqSum_nonneg_dot w
  calc
    _ ≤ B.opNorm*‖iteratedFDeriv ℝ n R p‖ := B.norm_compContinuousMultilinearMap_le _
    _ ≤ ((Fintype.card (IndexP d))*(4*(coherentSqSumDot z+coherentSqSumDot w))/4)*C :=
      mul_le_mul hB (hRbound n hn2) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem exponentDerivative_from_iterated_dot {f:XYDot→ℂ} {p:XYDot} {C:ℝ}
    (hC:0≤C) (hf:ContDiffAt ℝ 2 f p)
    (h:∀ n:ℕ,1≤n→n≤2→‖iteratedFDeriv ℝ n f p‖≤C) :
    ∀ α:Fin 4,α≠0→‖coherentDerivativeDot α f p‖≤C := by
  intro α hα
  fin_cases α
  · exact (hα rfl).elim
  · exact (partial_norm_le_iterated_dot f p axisXDot (by simp [axisXDot])).trans
      (h 1 (by norm_num) (by norm_num))
  · exact (partial_norm_le_iterated_dot f p axisYDot (by simp [axisYDot])).trans
      (h 1 (by norm_num) (by norm_num))
  · exact (partial_mixed_norm_le_iterated_dot hf (v:=axisYDot) (w:=axisXDot)
      (by simp [axisYDot]) (by simp [axisXDot])).trans (h 2 (by norm_num) (by norm_num))

theorem scalarDerivative_from_iterated_dot {f:XYDot→ℂ} {p:XYDot} {C:ℝ}
    (hC:0≤C) (hf:ContDiffAt ℝ 2 f p)
    (h:∀ n:ℕ,n≤2→‖iteratedFDeriv ℝ n f p‖≤C) :
    ∀ α:Fin 4,‖coherentDerivativeDot α f p‖≤C := by
  intro α
  by_cases hα:α=0
  · subst α
    simpa [coherentDerivativeDot,norm_iteratedFDeriv_zero] using h 0 (by norm_num)
  · exact exponentDerivative_from_iterated_dot hC hf (fun n _ hn=>h n hn) α hα

/-- Actual normalized Cayley coherent kernel, both weighting
orientations and all four manuscript derivatives. The only remaining
physical identification is the author's exact metaplectic pairing
on the same region; this theorem concerns the literal normalized
phase form itself. -/
theorem normalizedCayley_four_derivative_envelope_dot {d:ℕ}
    (P Q:Matrix (IndexP d) (IndexP d) ℝ) (hP:P.IsHermitian) (hQ:Q.IsHermitian)
    {a:ℝ} (ha:0<a) :
    ∃ r q C:ℝ,0<r ∧ 0<q ∧ q<1 ∧ 0≤C ∧
      ∀ p:XYDot,dist p 0<r→∀ z w:Fin d→ℂ,∀ α:Fin 4,
      ‖coherentDerivativeDot α (fun x=>normalizedCayleyWeylDot (Matrix.J (Fin d) ℝ)
          (coherentPhaseXYDot P Q x) (weightedCoherentRightDot a z) (weightedCoherentLeftDot a w)) p‖ ≤
        C*Real.exp (q*(coherentSqSumDot z+coherentSqSumDot w)/2) ∧
      ‖coherentDerivativeDot α (fun x=>normalizedCayleyWeylDot (Matrix.J (Fin d) ℝ)
          (coherentPhaseXYDot P Q x) (weightedCoherentLeftDot a z) (weightedCoherentRightDot a w)) p‖ ≤
        C*Real.exp (q*(coherentSqSumDot z+coherentSqSumDot w)/2) := by
  let c:=fun p:XYDot=>normalizedCayleyVacuumDot (Matrix.J (Fin d) ℝ) (coherentPhaseXYDot P Q p)
  obtain ⟨rc,C0,hrc,hC0,hc⟩ := normalizedCayleyVacuum_xy_local_bounds_dot P Q hP hQ
  let R:=fun p:XYDot=>gaussianResolventDot (coherentPhaseXYDot P Q p)
  obtain ⟨rr,CR,hrr,hCR,hR⟩ := localC2_normed_bounds_dot R 0 (coherentResolventXY_contDiffAt_zero_dot P Q)
  obtain ⟨rm,hrm,hm⟩ := weightedCoherent_both_margins_small_square_dot P Q ha
  let C1:=CR*(Fintype.card (IndexP d))*Real.exp (4*a)
  have hC1:0≤C1:=by dsimp [C1]; positivity
  have hq0:=weightedCoherentQ_bounds_dot ha
  obtain ⟨q,C,hq,hq1,hC,hD⟩ := four_coherent_derivative_envelope_dot hq0.2.2 hC0 hC1
  refine ⟨min rc (min rr rm),q,C,by positivity,by linarith [hq0.1,hq0.2.1],hq1,hC,?_⟩
  intro p hp z w α
  have hpc:dist p 0<rc:=hp.trans_le (min_le_left _ _)
  have hpr:dist p 0<rr:=hp.trans_le ((min_le_right rc _).trans (min_le_left _ _))
  have hpm:dist p 0<rm:=hp.trans_le ((min_le_right rc _).trans (min_le_right _ _))
  simp only [Prod.dist_eq,Real.dist_eq,Prod.fst_zero,Prod.snd_zero,sub_zero,max_lt_iff] at hpm
  obtain ⟨hcc,hcb⟩ := hc p hpc
  obtain ⟨hRR,hRb⟩ := hR p hpr
  have hcD := scalarDerivative_from_iterated_dot hC0 hcc hcb
  obtain ⟨hmL,hmR⟩ := hm p.1 p.2 hpm.1.le hpm.2.le z w
  let B:=coherentSqSumDot z+coherentSqSumDot w
  have hB:0≤B:=add_nonneg (coherentSqSum_nonneg_dot _) (coherentSqSum_nonneg_dot _)
  have run (z' w':Fin d→ℂ)
      (hERe:(coherentQuadraticExponentDot (coherentPhaseXYDot P Q p) z' w').re≤weightedCoherentQDot a*B/2)
      (hsize:coherentSqSumDot z'+coherentSqSumDot w'≤Real.exp (4*a)*B) :
      ‖coherentDerivativeDot α (fun x=>normalizedCayleyWeylDot (Matrix.J (Fin d) ℝ)
        (coherentPhaseXYDot P Q x) z' w') p‖≤C*Real.exp (q*B/2) := by
    let E:=fun x:XYDot=>coherentQuadraticExponentDot (coherentPhaseXYDot P Q x) z' w'
    obtain ⟨hE,hEb⟩ := coherentExponentXY_contDiff_bound_dot P Q p z' w' hCR hRR hRb
    have hEb' (n:ℕ) (hn:1≤n) (hn2:n≤2) : ‖iteratedFDeriv ℝ n E p‖≤C1*B := by
      apply (hEb n hn hn2).trans
      dsimp [C1]
      calc
        _ ≤ CR*(Fintype.card (IndexP d))*(Real.exp (4*a)*B) :=
          mul_le_mul_of_nonneg_left hsize (by positivity)
        _ = _ := by ring
    have heD := exponentDerivative_from_iterated_dot (show 0≤C1*B by positivity) hE hEb'
    have heq : (fun x=>normalizedCayleyWeylDot (Matrix.J (Fin d) ℝ) (coherentPhaseXYDot P Q x) z' w') =
        fun x=>c x*Complex.exp (E x) := by
      funext x
      exact normalizedCayleyWeyl_kernel_dot _ _ (coherentPhaseXY_hermitian_dot P Q hP hQ x) z' w'
    rw [heq]
    exact hD c E p B hB hcc hE hcD heD hERe α
  constructor
  · exact run _ _ (by simpa [coherentPhaseXYDot,B] using hmR)
      (by simpa [B,add_comm] using weightedCoherent_sqSum_bound_dot ha w z)
  · exact run _ _ (by simpa [coherentPhaseXYDot,B] using hmL)
      (weightedCoherent_sqSum_bound_dot ha z w)

#print axioms gaussianResolvent_contDiffAt_zero_weighted_dot
#print axioms localC2_normed_bounds_dot
#print axioms coherentExponentCLM_norm_dot
#print axioms coherentExponentXY_contDiff_bound_dot
#print axioms normalizedCayley_four_derivative_envelope_dot

end Wigner.SupplementPV
