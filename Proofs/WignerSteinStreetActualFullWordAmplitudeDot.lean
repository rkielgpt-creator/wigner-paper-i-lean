module
public import WignerSteinStreetActualFullWordMovingUniformDot

@[expose] public section
/-! Product amplitudes of all 160 independent real parameters in the
untouched 80-factor word. Each profile is genuinely compact,
cancelling and smooth. Its complex conjugate remains so. The
product differentiates in any actual full parameter direction of
norm ≤1 with a uniform constant depending only on the two first
profile jets and the fixed number of factors. -/
noncomputable section
namespace WignerPaperISteinStreet
open Matrix NormedSpace Complex MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator BigOperators ContDiff ComplexConjugate

structure ScalarCancellationProfileDot (r A:ℝ) (ψ:ℝ→ℂ) : Prop where
  smooth:ContDiff ℝ ∞ ψ
  vanish:∀ t, r≤|t|→ψ t=0
  cancel:(∫ t,ψ t)=0
  norm_bound:∀ t,‖ψ t‖≤A
  deriv_bound:∀ t,‖deriv ψ t‖≤A

theorem ScalarCancellationProfileDot.conj {r A:ℝ} {ψ:ℝ→ℂ}
    (h:ScalarCancellationProfileDot r A ψ) :
    ScalarCancellationProfileDot r A (fun t=>conj (ψ t)) := by
  refine ⟨Complex.conjCLE.contDiff.comp h.smooth,?_,?_,?_,?_⟩
  · intro t ht
    rw [h.vanish t ht,map_zero]
  · have hψ:Integrable ψ volume:=h.smooth.continuous.integrable_of_hasCompactSupport
      ((isCompact_closedBall (0:ℝ) r).of_isClosed_subset (isClosed_tsupport _) (by
        apply closure_minimal _ Metric.isClosed_closedBall
        intro p hp
        rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
        exact le_of_not_ge (fun he=>hp (h.vanish p he))))
    rw [integral_conj,h.cancel,map_zero]
  · intro t
    simpa using h.norm_bound t
  · intro t
    have hD:=Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((h.smooth.differentiable (by simp) t).hasDerivAt)
    change ‖deriv (Complex.conjCLE.toContinuousLinearMap ∘ ψ) t‖ ≤ A
    rw [hD.deriv]
    simpa using h.deriv_bound t

abbrev FullScalarIndexDot:=Fin 5×Fin 4×Fin 4×Bool

def fullScalarExtractDot (i:FullScalarIndexDot) : FullParam→L[ℝ] ℝ :=
  (if i.2.2.2 then ContinuousLinearMap.snd ℝ ℝ ℝ
    else ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (fullFactorExtractDot i.1 i.2.1 i.2.2.1)

theorem fullScalarExtract_apply_dot (i:FullScalarIndexDot) (p:FullParam):
    fullScalarExtractDot i p=(if i.2.2.2 then (p i.1 i.2.1 i.2.2.1).2
      else (p i.1 i.2.1 i.2.2.1).1) := by
  simp [fullScalarExtractDot,fullFactorExtractDot,ContinuousLinearMap.comp_apply]
  split <;> rfl

theorem fullScalarExtract_norm_dot (i:FullScalarIndexDot) (p:FullParam) :
    ‖fullScalarExtractDot i p‖≤‖p‖ := by
  rw [fullScalarExtract_apply_dot]
  have hNorm:‖p i.1 i.2.1 i.2.2.1‖≤‖p‖:=
    (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _))
  split
  · exact (norm_snd_le _).trans hNorm
  · exact (norm_fst_le _).trans hNorm

theorem fullScalarExtract_all_norm_dot (p:FullParam) (r:ℝ)
    (h:∀ i:FullScalarIndexDot,‖fullScalarExtractDot i p‖≤r) : ‖p‖≤r := by
  simp only [pi_norm_le_iff_of_nonempty,norm_prod_le_iff]
  intro i j k
  exact ⟨by simpa [fullScalarExtract_apply_dot] using h (i,j,k,false),
    by simpa [fullScalarExtract_apply_dot] using h (i,j,k,true)⟩

/-- Profiles match the exact γ_j* γ_k γ_k* γ_j block, with
the raw parameter sign kept in the word, not the weight. -/
def fullScalarProfileDot (ψj χj ψk χk:ℝ→ℂ) (i:FullScalarIndexDot) : ℝ→ℂ :=
  let a:=i.2.2.1
  let b:=i.2.2.2
  if a=0 then (fun t=>conj ((if b then χj else ψj) t))
  else if a=1 then (if b then χk else ψk)
  else if a=2 then (fun t=>conj ((if b then χk else ψk) t))
  else (if b then χj else ψj)

theorem fullScalarProfile_cancelling_dot {r A:ℝ} {ψj χj ψk χk:ℝ→ℂ}
    (hψj:ScalarCancellationProfileDot r A ψj) (hχj:ScalarCancellationProfileDot r A χj)
    (hψk:ScalarCancellationProfileDot r A ψk) (hχk:ScalarCancellationProfileDot r A χk)
    (i:FullScalarIndexDot) :
    ScalarCancellationProfileDot r A (fullScalarProfileDot ψj χj ψk χk i) := by
  rcases i with ⟨a,b,c,d⟩
  fin_cases c <;> cases d <;> simp [fullScalarProfileDot] <;>
    first | exact hψj | exact hχj | exact hψk | exact hχk |
      exact hψj.conj | exact hχj.conj | exact hψk.conj | exact hχk.conj

def fullWordAmplitudeDot (ψj χj ψk χk:ℝ→ℂ) (p:FullParam) : ℂ :=
  ∏ i:FullScalarIndexDot,fullScalarProfileDot ψj χj ψk χk i (fullScalarExtractDot i p)

theorem fullWordAmplitude_card_dot : Fintype.card FullScalarIndexDot=160:=by simp [FullScalarIndexDot]

theorem fullWordAmplitude_contDiff_dot {r A:ℝ} {ψj χj ψk χk:ℝ→ℂ}
    (hψj:ScalarCancellationProfileDot r A ψj) (hχj:ScalarCancellationProfileDot r A χj)
    (hψk:ScalarCancellationProfileDot r A ψk) (hχk:ScalarCancellationProfileDot r A χk) :
    ContDiff ℝ ∞ (fullWordAmplitudeDot ψj χj ψk χk) :=
  contDiff_prod (fun i _=>(fullScalarProfile_cancelling_dot hψj hχj hψk hχk i).smooth.comp
    (fullScalarExtractDot i).contDiff)

theorem fullWordAmplitude_support_dot {r A:ℝ} {ψj χj ψk χk:ℝ→ℂ}
    (hψj:ScalarCancellationProfileDot r A ψj) (hχj:ScalarCancellationProfileDot r A χj)
    (hψk:ScalarCancellationProfileDot r A ψk) (hχk:ScalarCancellationProfileDot r A χk) :
    tsupport (fullWordAmplitudeDot ψj χj ψk χk)⊆Metric.closedBall 0 r := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro p hp
  rw [Metric.mem_closedBall,dist_zero_right]
  apply fullScalarExtract_all_norm_dot
  intro i
  rw [Real.norm_eq_abs]
  by_contra! he
  apply hp
  unfold fullWordAmplitudeDot
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    ((fullScalarProfile_cancelling_dot hψj hχj hψk hχk i).vanish _ he.le)

theorem fullWordAmplitude_pointwise_bound_dot {r A:ℝ} {ψj χj ψk χk:ℝ→ℂ}
    (hψj:ScalarCancellationProfileDot r A ψj) (hχj:ScalarCancellationProfileDot r A χj)
    (hψk:ScalarCancellationProfileDot r A ψk) (hχk:ScalarCancellationProfileDot r A χk)
    (hA:1≤A) (p:FullParam) :
    ‖fullWordAmplitudeDot ψj χj ψk χk p‖≤A^160 := by
  unfold fullWordAmplitudeDot
  calc
    _=∏ i:FullScalarIndexDot,‖fullScalarProfileDot ψj χj ψk χk i (fullScalarExtractDot i p)‖:=norm_prod _ _
    _≤∏ i:FullScalarIndexDot,A:=Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _)
      (fun i _=>(fullScalarProfile_cancelling_dot hψj hχj hψk hχk i).norm_bound _)
    _=_:=by simp [fullWordAmplitude_card_dot]

/-- Directional product derivative with an explicit finite bound,
including all 160 directions. No parameter-count dependence on the
dyadic scales or comparison frame. -/
theorem fullWordAmplitude_derivative_bound_dot {r A:ℝ} {ψj χj ψk χk:ℝ→ℂ}
    (hψj:ScalarCancellationProfileDot r A ψj) (hχj:ScalarCancellationProfileDot r A χj)
    (hψk:ScalarCancellationProfileDot r A ψk) (hχk:ScalarCancellationProfileDot r A χk)
    (hA:1≤A) (p v:FullParam) (hv:‖v‖≤1) :
    ‖fderiv ℝ (fullWordAmplitudeDot ψj χj ψk χk) p v‖≤160*A^161 := by
  classical
  let g:=fun (i:FullScalarIndexDot) (p:FullParam)=>
    fullScalarProfileDot ψj χj ψk χk i (fullScalarExtractDot i p)
  have hg(i:FullScalarIndexDot):ContDiff ℝ ∞ (g i):=
    (fullScalarProfile_cancelling_dot hψj hχj hψk hχk i).smooth.comp (fullScalarExtractDot i).contDiff
  have hD(i:FullScalarIndexDot):‖fderiv ℝ (g i) p v‖≤A:=by
    let ψ:=fullScalarProfileDot ψj χj ψk χk i
    let L:=fullScalarExtractDot i
    have hψ:=fullScalarProfile_cancelling_dot hψj hχj hψk hχk i
    have hL:HasDerivAt (fun t:ℝ=>p+t•v) v 0:=by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
    have hL':HasDerivAt (fun t:ℝ=>L (p+t•v)) (L v) 0:=L.hasFDerivAt.comp_hasDerivAt 0 hL
    have hψ':HasDerivAt ψ (deriv ψ (L p)) (L p):=(hψ.smooth.differentiable (by simp) _).hasDerivAt
    have hComp:=hψ'.scomp_of_eq 0 hL' (by simp)
    have hCLM:=((hg i).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 0 hL (by simp)
    have he:fderiv ℝ (g i) p v=(L v) • deriv ψ (L p):=hCLM.deriv.symm.trans hComp.deriv
    rw [he,norm_smul]
    exact (mul_le_mul (fullScalarExtract_norm_dot i v |>.trans hv) (hψ.deriv_bound _) (norm_nonneg _) zero_le_one).trans (by simp)
  have hP:∀ i:FullScalarIndexDot,‖g i p‖≤A:=fun i=>(fullScalarProfile_cancelling_dot hψj hχj hψk hχk i).norm_bound _
  change ‖fderiv ℝ (fun p=>∏ i:FullScalarIndexDot,g i p) p v‖≤_
  rw [fderiv_finsetProd (fun i _=>(hg i).differentiable (by simp) p)]
  simp only [FunLike.coe_sum,Finset.sum_apply,FunLike.coe_smul,Pi.smul_apply]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i:FullScalarIndexDot,A^160*A:=by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,norm_prod]
      apply mul_le_mul _ (hD i) (norm_nonneg _) (pow_nonneg (by linarith) _)
      calc
        _≤∏ j∈(Finset.univ:Finset FullScalarIndexDot).erase i,A:=
          Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun j _=>hP j)
        _≤A^160:=by
          rw [Finset.prod_const]
          apply pow_le_pow_right₀ hA
          exact (Finset.card_erase_le).trans_eq (by simp [fullWordAmplitude_card_dot])
    _=_:=by rw [Finset.sum_const,Finset.card_univ,fullWordAmplitude_card_dot,nsmul_eq_mul,←pow_succ]; norm_num

#print axioms ScalarCancellationProfileDot.conj
#print axioms fullWordAmplitude_support_dot
#print axioms fullWordAmplitude_pointwise_bound_dot
#print axioms fullWordAmplitude_derivative_bound_dot
end WignerPaperISteinStreet
