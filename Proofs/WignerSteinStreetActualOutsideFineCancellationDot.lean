module
public import WignerSteinStreetActualScalarProfileBoundsDot
public import WignerSteinStreetActualReservedBlockSmoothingDot
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
/-! Genuine cancellation of the outside fine-coordinate profile.
The zero-coordinate baseline is independent of that coordinate
and disappears by the actual integral-zero condition. The
resulting norm estimate integrates the uniform reserved-block
difference against the true absolute profile mass. -/
noncomputable section
namespace WignerPaperISteinStreet
set_option synthInstance.maxSize 8192
attribute [local instance] realPlaneHaar
open Matrix NormedSpace Complex MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator BigOperators ENNReal ComplexConjugate

/-- Actual compact cancellation, with no cancellation of the
absolute-value kernels assumed. -/
theorem compact_profile_cancellation_bound_dot {r A:ℝ} {ψ g:ℝ→ℂ}
    (hψ:ScalarCancellationProfileDot r A ψ) (hg:Continuous g)
    {L:ℝ} (hL:0≤L)
    (hG:∀ x∈Metric.closedBall (0:ℝ) r,‖g x-g 0‖≤L) :
    ‖∫ x,ψ x*g x‖≤L*(∫ x,‖ψ x‖) := by
  have hI:Integrable (fun x=>ψ x*g x) volume:=
    (hψ.smooth.continuous.mul hg).integrable_of_hasCompactSupport hψ.compact.mul_right
  have hJ:Integrable (fun x=>ψ x*g 0) volume:=hψ.integrable.mul_const _
  have he:(∫ x,ψ x*g x)=(∫ x,ψ x*(g x-g 0)):=by
    simp_rw [mul_sub,integral_sub hI hJ,integral_mul_const,hψ.cancel,zero_mul,sub_zero]
  rw [he]
  calc
    _≤∫ x,‖ψ x*(g x-g 0)‖:=norm_integral_le_integral_norm _
    _≤∫ x,L*‖ψ x‖:=by
      apply integral_mono (by simpa [mul_sub] using (hI.sub hJ).norm)
        (hψ.integrable.norm.const_mul L)
      intro x
      dsimp only
      rw [norm_mul,mul_comm L]
      by_cases hx:x∈Metric.closedBall (0:ℝ) r
      · exact mul_le_mul_of_nonneg_left (hG x hx) (norm_nonneg _)
      · have h0:ψ x=0:=image_eq_zero_of_notMem_tsupport (fun he=>hx (hψ.tsupport_subset he))
        simp [h0]
    _=_:=integral_const_mul L _

section ParameterIntegral
variable {E P:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume:Measure E)]
  [TopologicalSpace P] [FirstCountableTopology P]

/-- Continuity through an actual weighted scalar integral, using
a fixed compact amplitude and globally bounded test function.
Both actual parameter sections are assumed continuous, not
merely a pointwise formal expression. -/
theorem compact_weighted_integral_continuous_dot {a:E→ℂ} {F:P→E→ℂ}
    (ha:Continuous a) (hsa:HasCompactSupport a) (hF:∀ z,Continuous (F z))
    (hFP:∀ p,Continuous (fun z=>F z p)) {M:ℝ} (hM:0≤M) (hfB:∀ z p,‖F z p‖≤M) :
    Continuous (fun z=>∫ p,a p*F z p) := by
  apply continuous_of_dominated (bound:=fun p=>M*‖a p‖)
  · intro z
    exact (ha.mul (hF z)).aestronglyMeasurable
  · intro z
    filter_upwards with p
    change ‖a p * F z p‖ ≤ M * ‖a p‖
    rw [norm_mul,mul_comm M]
    exact mul_le_mul_of_nonneg_left (hfB z p) (norm_nonneg _)
  · exact (ha.norm.integrable_of_hasCompactSupport hsa.norm).const_mul M
  · filter_upwards with p
    exact continuous_const.mul (hFP p)

end ParameterIntegral

def innerWordCoefficientDot (e dj hj dk hk:ℝ) (ψj χj ψk χk:ℝ→ℂ)
    (f:Aug→ℂ) (p:Fin 3→ℝ×ℝ) (x y:ℝ):ℂ :=
  ∫ q,fullWordAmplitudeDot ψj χj ψk χk q*
    f (groupMul (gammaInv e dj hj x y)
      (groupMul (reserveSuffixDot e dj hj dk hk p) (fullProduct e dj hj dk hk q)))

private theorem negateArguments (G : ℝ → ℝ → Aug)
    (hg : Continuous (fun z : ℝ × ℝ => G z.1 z.2)) :
    Continuous (fun z : ℝ × ℝ => G (-z.1) (-z.2)) :=
  hg.comp (continuous_fst.neg.prodMk continuous_snd.neg)

theorem gammaInv_pair_continuous (e d h : ℝ) :
    Continuous (fun z : ℝ × ℝ => gammaInv e d h z.1 z.2) :=
  negateArguments (gamma e d h) (gamma_contDiff_dot e d h).continuous

theorem reserveSuffix_continuous_dot (e dj hj dk hk:ℝ) :
    Continuous (reserveSuffixDot e dj hj dk hk) := by
  let G:=fun (p:Fin 3→ℝ×ℝ)=>gamma e dk hk (p 0).1 (p 0).2
  let H:=fun (p:Fin 3→ℝ×ℝ)=>gammaInv e dk hk (p 1).1 (p 1).2
  let K:=fun (p:Fin 3→ℝ×ℝ)=>gamma e dj hj (p 2).1 (p 2).2
  have hG:Continuous G:=(gamma_contDiff_dot e dk hk).continuous.comp (continuous_apply 0)
  have hH:Continuous H:=by
    exact (gammaInv_pair_continuous e dk hk).comp (continuous_apply 1)
  have hK:Continuous K:=(gamma_contDiff_dot e dj hj).continuous.comp (continuous_apply 2)
  let hMul:Continuous (fun z:Aug×Aug=>groupMul z.1 z.2):=(actualGroupMul_contDiff_dot 1).continuous
  exact hMul.comp (hG.prodMk (hMul.comp (hH.prodMk hK)))

theorem innerWordCoefficient_continuous_dot (e dj hj dk hk:ℝ)
    {r A M:ℝ} {ψj χj ψk χk:ℝ→ℂ} {f:Aug→ℂ}
    (hψj:ScalarCancellationProfileDot r A ψj) (hχj:ScalarCancellationProfileDot r A χj)
    (hψk:ScalarCancellationProfileDot r A ψk) (hχk:ScalarCancellationProfileDot r A χk)
    (hf:Continuous f) (hM:0≤M) (hfB:∀ G,‖f G‖≤M) :
    Continuous (fun z:(Fin 3→ℝ×ℝ)×ℝ×ℝ=>
      innerWordCoefficientDot e dj hj dk hk ψj χj ψk χk f z.1 z.2.1 z.2.2) := by
  let a:=fullWordAmplitudeDot ψj χj ψk χk
  have ha:Continuous a:=(fullWordAmplitude_contDiff_dot hψj hχj hψk hχk).continuous
  have hsa:HasCompactSupport a:=(isCompact_closedBall (0:FullParam) r).of_isClosed_subset
     (isClosed_tsupport a) (fullWordAmplitude_support_dot hψj hχj hψk hχk)
  let F:=fun (z:(Fin 3→ℝ×ℝ)×ℝ×ℝ) q=>f (groupMul (gammaInv e dj hj z.2.1 z.2.2)
    (groupMul (reserveSuffixDot e dj hj dk hk z.1) (fullProduct e dj hj dk hk q)))
  have hMul:Continuous (fun z:Aug×Aug=>groupMul z.1 z.2):=(actualGroupMul_contDiff_dot 1).continuous
  have hF(z:(Fin 3→ℝ×ℝ)×ℝ×ℝ):Continuous (F z):=
    hf.comp (hMul.comp ((continuous_const (y:=gammaInv e dj hj z.2.1 z.2.2)).prodMk
      (hMul.comp ((continuous_const (y:=reserveSuffixDot e dj hj dk hk z.1)).prodMk (actualFullProduct_contDiff_dot e dj hj dk hk).continuous))))
  have hFP(q:FullParam):Continuous (fun z=>F z q):=by
    have hG:Continuous (fun z:(Fin 3→ℝ×ℝ)×ℝ×ℝ=>gammaInv e dj hj z.2.1 z.2.2):=
      (gammaInv_pair_continuous e dj hj).comp continuous_snd
    exact hf.comp (hMul.comp (hG.prodMk
      (hMul.comp (((reserveSuffix_continuous_dot e dj hj dk hk).comp continuous_fst).prodMk (continuous_const (y:=fullProduct e dj hj dk hk q))))))
  exact compact_weighted_integral_continuous_dot ha hsa hF hFP hM (fun z p=>hfB _)

/-- The exact first inverse factor's fine canceled coordinate.
For x-fine integrate ψj* in x, for y-fine integrate χj* in y.
The other coordinate and the frozen suffix remain untouched. -/
def outsideFineCoefficientDot (axis:Bool) (e dj hj dk hk:ℝ)
    (ψj χj ψk χk:ℝ→ℂ) (f:Aug→ℂ) (p:Fin 3→ℝ×ℝ) (other:ℝ) : ℂ :=
  if axis then
    ∫ t,conj (χj t)*innerWordCoefficientDot e dj hj dk hk ψj χj ψk χk f p other t
  else
    ∫ t,conj (ψj t)*innerWordCoefficientDot e dj hj dk hk ψj χj ψk χk f p t other

private theorem continuous_slices
    (F : (Fin 3 → ℝ × ℝ) → ℝ → ℝ → ℂ)
    (hf : Continuous (fun z : (Fin 3 → ℝ × ℝ) × ℝ × ℝ => F z.1 z.2.1 z.2.2))
    (p : Fin 3 → ℝ × ℝ) (v : ℝ) :
    Continuous (fun t => F p t v) ∧ Continuous (fun t => F p v t) :=
  ⟨hf.comp ((continuous_const (y:=p)).prodMk (continuous_id.prodMk (continuous_const (y:=v)))),
   hf.comp ((continuous_const (y:=p)).prodMk ((continuous_const (y:=v)).prodMk continuous_id))⟩

/-- Uniform estimate for the actual cancelled outside coordinate.
This is precisely the bound needed before integrating the other
seven outer real parameters and identifying the positive norm
power. It does not claim the operator norm until those steps. -/
theorem outsideFineCoefficient_bound_dot (e:ℝ) :
    ∃ r lam₀ K:ℝ,0<r∧r≤1∧0<lam₀∧lam₀≤1∧1≤K∧
      ∀ dj hj dk hk:ℝ,
      dj∈Set.Ioc (0:ℝ) 1→hj∈Set.Ioc (0:ℝ) 1→dk∈Set.Ioc (0:ℝ) 1→hk∈Set.Ioc (0:ℝ) 1→
      ∀ pick:Fin 5→GI,IsMaxFrame e (max dj dk) (max hj hk) pick→
      (frameMatrix e (max dj dk) (max hj hk) pick).det≠0→
      ∀ (axis:Bool) (other:ℝ),|other|≤1→
      ∀ p:Fin 3→ℝ×ℝ,(∀ i,|(p i).1|≤1∧|(p i).2|≤1)→
      ∀ ψj χj ψk χk:ℝ→ℂ,∀ A:ℝ,1≤A→
      ScalarCancellationProfileDot r A ψj→ScalarCancellationProfileDot r A χj→
      ScalarCancellationProfileDot r A ψk→ScalarCancellationProfileDot r A χk→
      ∀ (f:Aug→ℂ) M lam,0≤M→0<lam→lam≤lam₀→
      reserveFineRatioDot axis (max dj dk) (max hj hk) dj hj≤lam^41→
      ContDiff ℝ 1 f→(∀ G,‖f G‖≤M)→
      ‖outsideFineCoefficientDot axis e dj hj dk hk ψj χj ψk χk f p other‖≤
        K*(160*A^161)*M*lam*(2*r*A) := by
  obtain ⟨r,lam₀,K,hr,hr1,hlam₀,hlam01,hK,h⟩:=reserveFineBlock_smoothing_dot e
  refine ⟨r,lam₀,K,hr,hr1,hlam₀,hlam01,hK,?_⟩
  intro dj hj dk hk hdj hhj hdk hhk pick hm hn axis other ho p hp ψj χj ψk χk A hA
    hψj hχj hψk hχk f M lam hM hlam hlam1 hFine hf hfB
  let H:=innerWordCoefficientDot e dj hj dk hk ψj χj ψk χk f p
  let L:=K*(160*A^161)*M*lam
  have hL:0≤L:=by positivity
  have hc:=innerWordCoefficient_continuous_dot e dj hj dk hk hψj hχj hψk hχk hf.continuous hM hfB
  have hs := continuous_slices (innerWordCoefficientDot e dj hj dk hk ψj χj ψk χk f) hc p other
  cases axis
  · have hG:Continuous (fun t=>H t other):=
      hs.1
    have hBound(t:ℝ)(ht:t∈Metric.closedBall (0:ℝ) r):‖H t other-H 0 other‖≤L:=by
      have ht':|t|≤1:=((by simpa [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using ht):|t|≤r).trans hr1
      have hh:=h dj hj dk hk hdj hhj hdk hhk pick hm hn false t other ht' ho p hp
        ψj χj ψk χk A hA hψj hχj hψk hχk f M lam hM hlam hlam1 hFine hf hfB
      simpa only [H,innerWordCoefficientDot,reserveFinePathDot, Bool.false_eq_true, if_false, if_true, one_mul, zero_mul,fineInverseXPathDot] using! hh
    exact (compact_profile_cancellation_bound_dot hψj.conj hG hL hBound).trans
      (mul_le_mul_of_nonneg_left (hψj.conj.mass_bound hr (by linarith)) hL)
  · have hG:Continuous (fun t=>H other t):=
      hs.2
    have hBound(t:ℝ)(ht:t∈Metric.closedBall (0:ℝ) r):‖H other t-H other 0‖≤L:=by
      have ht':|t|≤1:=((by simpa [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using ht):|t|≤r).trans hr1
      have hh:=h dj hj dk hk hdj hhj hdk hhk pick hm hn true other t ho ht' p hp
        ψj χj ψk χk A hA hψj hχj hψk hχk f M lam hM hlam hlam1 hFine hf hfB
      simpa only [H,innerWordCoefficientDot,reserveFinePathDot, Bool.false_eq_true, if_false, if_true, one_mul, zero_mul,fineInverseYPathDot] using! hh
    exact (compact_profile_cancellation_bound_dot hχj.conj hG hL hBound).trans
      (mul_le_mul_of_nonneg_left (hχj.conj.mass_bound hr (by linarith)) hL)

#print axioms compact_profile_cancellation_bound_dot
#print axioms innerWordCoefficient_continuous_dot
#print axioms outsideFineCoefficient_bound_dot
end WignerPaperISteinStreet
