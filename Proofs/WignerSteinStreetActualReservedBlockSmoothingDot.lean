module
public import WignerSteinStreetActualReserveSuffixDot

@[expose] public section
/-! Quantitative smoothing with exactly three frozen factors
from one reserved outside convolution block and eighty untouched
independent factors. The moving fine inverse factor is conjugated
by the frozen suffix, so the same determinant and same compact
parameter amplitude apply. Both fine-axis orientations retain the
true scale ratio; no radial-only assumption. -/
noncomputable section
namespace WignerPaperISteinStreet
open Matrix NormedSpace Complex MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator BigOperators

def reserveConjugatedPathDot (B Binv:Aug) (A:ℝ→Aug) (t:ℝ):Aug :=
  groupMul Binv (groupMul (A t) B)

theorem reserveConjugatedPath_contDiff_dot (B Binv:Aug) (A:ℝ→Aug)
    (hA:ContDiff ℝ 1 A) : ContDiff ℝ 1 (reserveConjugatedPathDot B Binv A) :=
  (actualGroupMul_contDiff_dot 1).comp
    (contDiff_const.prodMk ((actualGroupMul_contDiff_dot 1).comp (hA.prodMk contDiff_const)))

/-- Left-logarithmic derivative of B⁻¹ A(t) B. The ONLY
conjugating element is the fixed suffix, so its uniform bound is
independent of all eighty integration parameters. -/
theorem reserveConjugatedPath_leftLog_dot (B Binv:Aug) (A:ℝ→Aug) (V:ℝ→Aug)
    (hInv:groupMul B Binv=groupOne)
    (hA:∀ t,HasDerivAt A (actualLeftTangentDot (A t) (V t)) t) (t:ℝ) :
    HasDerivAt (reserveConjugatedPathDot B Binv A)
      (actualLeftTangentDot (reserveConjugatedPathDot B Binv A t)
        (physicalConjugation Binv B (V t))) t := by
  have hI:B.1*Binv.1=(1:M):=congrArg Prod.fst hInv
  have h₁ : HasDerivAt (fun u => (A u).1) (actualLeftTangentDot (A t) (V t)).1 t :=
    (ContinuousLinearMap.fst ℝ M (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt (f' := actualLeftTangentDot (A t) (V t)) t (hA t)
  have h₂ : HasDerivAt (fun u => (A u).2) (actualLeftTangentDot (A t) (V t)).2 t :=
    (ContinuousLinearMap.snd ℝ M (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt (f' := actualLeftTangentDot (A t) (V t)) t (hA t)
  have hD:=((h₁.mul_const B.1).const_mul Binv.1).prodMk
    ((h₂.add_const B.2).const_add Binv.2)
  convert! hD using 1
  · apply Prod.ext
    · simp only [reserveConjugatedPathDot,groupMul,actualLeftTangent_apply_dot,
        physicalConjugation]
      calc
        _=Binv.1*(A t).1*(B.1*Binv.1)*(V t).1*B.1:=by noncomm_ring
        _=_:=by rw [hI,mul_one];noncomm_ring
    · simp [reserveConjugatedPathDot,actualLeftTangent_apply_dot,physicalConjugation]

theorem reserveConjugatedPath_test_dot (B Binv:Aug) (A:ℝ→Aug)
    (hInv:groupMul B Binv=groupOne) (t:ℝ) (G:Aug) :
    groupMul B (groupMul (reserveConjugatedPathDot B Binv A t) G)=
      groupMul (A t) (groupMul B G) := by
  unfold reserveConjugatedPathDot
  simp only [groupMul_assoc]
  rw [←groupMul_assoc B Binv,hInv,one_groupMul]

def reserveFinePathDot (axis:Bool) (e d h x y:ℝ) : ℝ→Aug :=
  if axis then fineInverseYPathDot e d h x y else fineInverseXPathDot e d h x y

def reserveFineLogDot (axis:Bool) (e δ η d h x y:ℝ) (pick:Fin 5→GI):ℝ→V5 :=
  if axis then fineInverseYLogDot e δ η d h x y pick else fineInverseXLogDot e δ η d h x y pick

def reserveFineRatioDot (axis:Bool) (δ η d h:ℝ):ℝ :=
  if axis then |h/η| else |d/δ|

theorem reserveFinePath_contDiff_dot (axis:Bool) (e d h x y:ℝ) :
    ContDiff ℝ 1 (reserveFinePathDot axis e d h x y) := by
  cases axis
  · exact fineInverseXPath_contDiff_dot e d h x y
  · exact fineInverseYPath_contDiff_dot e d h x y

theorem reserveFinePath_leftLog_dot (axis:Bool) (e δ η d h x y:ℝ) (pick:Fin 5→GI)
    (hδ:δ≠0) (hη:η≠0) (hn:(frameMatrix e δ η pick).det≠0) (t:ℝ) :
    HasDerivAt (reserveFinePathDot axis e d h x y)
      (actualLeftTangentDot (reserveFinePathDot axis e d h x y t)
        (reconstruct e δ η pick (reserveFineLogDot axis e δ η d h x y pick t))) t := by
  cases axis
  · exact fineInverseXPath_leftLog_dot e δ η d h x y pick hδ hη hn t
  · exact fineInverseYPath_leftLog_dot e δ η d h x y pick hδ hη hn t

theorem reserveFineLog_norm_dot (axis:Bool) (e δ η d h x y:ℝ) (pick:Fin 5→GI)
    (hδ:δ≠0) (hη:η≠0) (hδ1:|δ|≤1) (hη1:|η|≤1)
    (hm:IsMaxFrame e δ η pick) (hn:(frameMatrix e δ η pick).det≠0)
    (hd:|d/δ|≤1) (hh:|h/η|≤1) (hx:|x|≤1) (hy:|y|≤1)
    (t:ℝ) (ht:t∈Set.Icc 0 1) :
    ‖reserveFineLogDot axis e δ η d h x y pick t‖≤
      reserveFineRatioDot axis δ η d h*(7*partialBound e) := by
  cases axis
  · exact fineInverseXLog_norm_dot e δ η d h x y pick hδ hη hm hn hd hh hx hy t ht
  · exact fineInverseYLog_norm_dot e δ η d h x y pick hδ hη hδ1 hη1 hm hn hd hh hx hy t ht

/-- The actual reserved outer block with either fine x or fine y
coordinate: compare the fine coordinate with zero while holding
the other coordinate and the three outer factors fixed. The eighty
inner factors and their genuine product weight are unchanged.
The test bound is uniform in all fine/coarse scale ratios. -/
theorem reserveFineBlock_smoothing_dot (e:ℝ) :
    ∃ r lam₀ K:ℝ,0<r∧r≤1∧0<lam₀∧lam₀≤1∧1≤K∧
      ∀ dj hj dk hk:ℝ,
      dj∈Set.Ioc (0:ℝ) 1→hj∈Set.Ioc (0:ℝ) 1→dk∈Set.Ioc (0:ℝ) 1→hk∈Set.Ioc (0:ℝ) 1→
      ∀ pick:Fin 5→GI,IsMaxFrame e (max dj dk) (max hj hk) pick→
      (frameMatrix e (max dj dk) (max hj hk) pick).det≠0→
      ∀ (axis:Bool) (x y:ℝ),|x|≤1→|y|≤1→
      ∀ p:Fin 3→ℝ×ℝ,(∀ i,|(p i).1|≤1∧|(p i).2|≤1)→
      ∀ ψj χj ψk χk:ℝ→ℂ,∀ A:ℝ,1≤A→
      ScalarCancellationProfileDot r A ψj→ScalarCancellationProfileDot r A χj→
      ScalarCancellationProfileDot r A ψk→ScalarCancellationProfileDot r A χk→
      ∀ (f:Aug→ℂ) M lam,0≤M→0<lam→lam≤lam₀→
      reserveFineRatioDot axis (max dj dk) (max hj hk) dj hj≤lam^41→
      ContDiff ℝ 1 f→(∀ G,‖f G‖≤M)→
      ‖(∫ q,fullWordAmplitudeDot ψj χj ψk χk q*
          f (groupMul (reserveFinePathDot axis e dj hj x y 1)
            (groupMul (reserveSuffixDot e dj hj dk hk p) (fullProduct e dj hj dk hk q))))-
        (∫ q,fullWordAmplitudeDot ψj χj ψk χk q*
          f (groupMul (reserveFinePathDot axis e dj hj x y 0)
            (groupMul (reserveSuffixDot e dj hj dk hk p) (fullProduct e dj hj dk hk q))))‖≤
        K*(160*A^161)*M*lam := by
  obtain ⟨r,lam₀,K0,hr,hr1,hlam₀,hlam01,hK0,hS⟩:=actualFullWord_moving_smoothing_dot e
  obtain ⟨K1,hK1,hAd⟩:=reserveSuffixInvAd_uniform_dot e
  let U:=K1*(7*partialBound e)
  let K:=K0*(1+U)
  have hU:0≤U:=by unfold U partialBound;positivity
  refine ⟨r,lam₀,K,hr,hr1,hlam₀,hlam01,by unfold K;nlinarith,?_⟩
  intro dj hj dk hk hdj hhj hdk hhk pick hm hn axis x y hx hy p hp ψj χj ψk χk A hA
    hψj hχj hψk hχk f M lam hM hlam hlam1 hFine hf hfB
  let δ:=max dj dk
  let η:=max hj hk
  let B:=reserveSuffixDot e dj hj dk hk p
  let Binv:=reserveSuffixInvDot e dj hj dk hk p
  let T:=reserveFinePathDot axis e dj hj x y
  let u0:=reserveFineLogDot axis e δ η dj hj x y pick
  let Ξ:=reserveConjugatedPathDot B Binv T
  let u:=fun t:ℝ=>reserveSuffixInvAdDot e δ η dj hj dk hk pick p*ᵥu0 t
  let F:=fun G=>f (groupMul B G)
  let a:=fullWordAmplitudeDot ψj χj ψk χk
  have hδ:δ∈Set.Ioc (0:ℝ) 1:=⟨hdj.1.trans_le (le_max_left _ _),max_le hdj.2 hdk.2⟩
  have hη:η∈Set.Ioc (0:ℝ) 1:=⟨hhj.1.trans_le (le_max_left _ _),max_le hhj.2 hhk.2⟩
  have hBInv:groupMul B Binv=groupOne:=reserveSuffix_inverse_dot e dj hj dk hk p
  have hΞ:ContDiff ℝ 1 Ξ:=reserveConjugatedPath_contDiff_dot B Binv T
    (reserveFinePath_contDiff_dot axis e dj hj x y)
  have hL(t:ℝ):HasDerivAt Ξ (actualLeftTangentDot (Ξ t)
      (reconstruct e δ η pick (u t))) t:=by
    rw [show reconstruct e δ η pick (u t)=
      physicalConjugation Binv B (reconstruct e δ η pick (u0 t)) from
        reserveSuffixInvAd_reconstruct_dot e δ η dj hj dk hk pick hδ.1.ne' hη.1.ne' hn p (u0 t)]
    exact reserveConjugatedPath_leftLog_dot B Binv T (fun t=>reconstruct e δ η pick (u0 t)) hBInv
      (reserveFinePath_leftLog_dot axis e δ η dj hj x y pick hδ.1.ne' hη.1.ne' hn) t
  have hδj:|dj/δ|≤1:=by
    rw [abs_of_nonneg (div_nonneg hdj.1.le hδ.1.le)]
    exact (div_le_iff₀ hδ.1).2 (by simp [δ,le_max_left])
  have hηj:|hj/η|≤1:=by
    rw [abs_of_nonneg (div_nonneg hhj.1.le hη.1.le)]
    exact (div_le_iff₀ hη.1).2 (by simp [η,le_max_left])
  have hu(t:ℝ)(ht:t∈Set.Icc (0:ℝ) 1):‖u t‖≤U*lam^41:=by
    calc
      _≤K1*‖u0 t‖:=hAd δ η hδ hη pick hm hn dj hj dk hk hdj.1.le
        (le_max_left _ _) hhj.1.le (le_max_left _ _) hdk.1.le (le_max_right _ _)
        hhk.1.le (le_max_right _ _) p hp _
      _≤K1*(reserveFineRatioDot axis δ η dj hj*(7*partialBound e)):=
        mul_le_mul_of_nonneg_left
          (reserveFineLog_norm_dot axis e δ η dj hj x y pick hδ.1.ne' hη.1.ne'
            (by simpa [abs_of_pos hδ.1] using hδ.2)
            (by simpa [abs_of_pos hη.1] using hη.2) hm hn hδj hηj hx hy t ht) (by linarith)
      _≤U*lam^41:=by
        unfold U
        have hP:0≤7*partialBound e:=by unfold partialBound;positivity
        calc
          _≤K1*(lam^41*(7*partialBound e)):=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFine hP) (by linarith)
          _=_:=by ring
  have hF:ContDiff ℝ 1 F:=hf.comp ((actualGroupMul_contDiff_dot 1).comp (contDiff_const.prodMk contDiff_id))
  have hFB(G:Aug):‖F G‖≤M:=hfB _
  have hA':1≤160*A^161:=by
    have h:=one_le_pow₀ hA (n:=161)
    linarith
  have ha0(q:FullParam)(_ : q∈Metric.closedBall 0 r):‖a q‖≤160*A^161:=by
    apply (fullWordAmplitude_pointwise_bound_dot hψj hχj hψk hχk hA q).trans
    have h:=pow_le_pow_right₀ hA (by decide : 160≤161)
    exact h.trans (by nlinarith [pow_nonneg (by linarith : 0≤A) 161])
  have ha1(q:FullParam)(_ : q∈Metric.closedBall 0 r)(j:Fin 5):
      ‖fderiv ℝ a q (actualLoopDirectionDot dj hj dk hk pick j)‖≤160*A^161:=
    fullWordAmplitude_derivative_bound_dot hψj hχj hψk hχk hA q _
      (actualLoopDirection_norm_dot dj hj dk hk pick j)
  have hTV:=hS dj hj dk hk hdj hhj hdk hhk pick hm hn a Ξ u F (160*A^161) U M lam
    hA' hU hM hlam hlam1
    ((fullWordAmplitude_contDiff_dot hψj hχj hψk hχk).of_le (by norm_num))
    (fullWordAmplitude_support_dot hψj hχj hψk hχk)
    ha0 ha1 hΞ hL hu hF hFB
  have hEq(t:ℝ)(q:FullParam):F (groupMul (Ξ t) (fullProduct e dj hj dk hk q))=
      f (groupMul (T t) (groupMul B (fullProduct e dj hj dk hk q))):=
    congrArg f (reserveConjugatedPath_test_dot B Binv T hBInv t _)
  simp_rw [hEq] at hTV
  calc
    _≤K0*(160*A^161)*(1+U)*M*lam:=hTV
    _=_:=by unfold K;ring

#print axioms reserveConjugatedPath_leftLog_dot
#print axioms reserveConjugatedPath_test_dot
#print axioms reserveFineBlock_smoothing_dot
end WignerPaperISteinStreet
