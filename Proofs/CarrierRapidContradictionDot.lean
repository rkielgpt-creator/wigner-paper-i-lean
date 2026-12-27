module
public import CarrierRapidMixedDot
public import CarrierReflection
public import CarrierPolynomialBranch

@[expose] public section

/-! Exclusion of superpolynomial growth along either real ray. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Filter Set Complex Flandrin
open scoped Topology ComplexConjugate

set_option maxHeartbeats 1200000

theorem carrier_clipped_rate_continuousAt {g:ℂ→ℂ}(hg:Continuous g)(x:ℝ)
    (L R:ℝ→ℂ)(hL:Continuous L)(hR:Continuous R)(u v:ℝ)
    (hu:0<(L u).re)(hv:0<(R v).re):
    ContinuousAt (fun p:ℝ×ℝ=>complexCarrierRate g x
      (carrierRightPoint (L p.1)) (carrierRightPoint (R p.2))) (u,v):=by
  have hBase:Continuous (fun p:ℝ×ℝ=>complexCarrierRate g x (L p.1) (R p.2)):=
    by unfold complexCarrierRate; fun_prop
  have hLP:Continuous (fun p:ℝ×ℝ=>(L p.1).re):=continuous_re.comp (hL.comp continuous_fst)
  have hRP:Continuous (fun p:ℝ×ℝ=>(R p.2).re):=continuous_re.comp (hR.comp continuous_snd)
  refine hBase.continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [(hLP.continuousAt (x := (u,v))).tendsto.eventually_const_lt hu,
      (hRP.continuousAt (x := (u,v))).tendsto.eventually_const_lt hv] with p hp hq
  simp only [carrierRightPoint_eq hp,carrierRightPoint_eq hq]

theorem carrier_clipped_rate_deriv {g:ℂ→ℂ}(hg:Differentiable ℂ g)
    (x:ℝ)(z w α β:ℂ)(s t:ℝ)
    (hs:0<(carrierRealLine z α s).re)(ht:0<(carrierRealLine w β t).re):
    HasDerivAt (fun a:ℝ=>complexCarrierRate g x
      (carrierRightPoint (carrierRealLine z α a)) (carrierRightPoint (carrierRealLine w β t)))
      (carrierRateLineLeft g x z w α β s t) s ∧
    HasDerivAt (carrierRateLineLeft g x z w α β s)
      (carrierRateLineMixed g x z w α β s t) t:=by
  obtain ⟨h₁,h₂⟩:=carrier_rate_line_derivatives hg x z w α β s t
  refine ⟨h₁.congr_of_eventuallyEq ?_,h₂⟩
  have hCont:Continuous (fun a:ℝ=>(carrierRealLine z α a).re):=by
    unfold carrierRealLine
    fun_prop
  filter_upwards [(hCont.continuousAt (x := s)).tendsto.eventually_const_lt hs] with a ha
  simp only [carrierRightPoint_eq ha,carrierRightPoint_eq ht]

/-- The growth construction contradicts the actual finite-square
condition. This argument is independent of the proof of that
condition, so it also applies directly to a reflected entire trace. -/
theorem carrier_no_rapid_positive_tail {F:ℂ→ℂ}{k:ℕ}
    (hF:Differentiable ℂ F)(hr:∀t:ℝ,(F t).im=0)
    (hv:∀ x y:ℝ,(F ((x:ℂ)+(y:ℂ)*I)).re≤(F x).re)
    (hK:CarrierAmplificationIndex F k):
    ¬ CarrierNoPolynomialTail (fun t:ℝ=>(F t).re):=by
  intro hRapid
  have hconvex:ConvexOn ℝ univ (fun t:ℝ=>(F t).re):=
    convexOn_of_verticalProfile_nonpos hF (fun x t=>sub_nonpos.mpr (hv x t))
  obtain ⟨D⟩:=carrier_rapid_family_of_growth hF hr hconvex hRapid
  obtain ⟨g,φ,hφ,hg,hLoc,hgr,hgn,hgm,hg0,hg1⟩:=carrier_rapid_limit D hF hr hv
  have hφTop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  obtain ⟨x,z,w,hz,hw,hpos,hDD⟩:=exists_positive_curved_pair hg hgr hgn hgm hg0 hg1
  obtain ⟨α,β,hH⟩:=carrier_positive_mixed_directions (g:=g) (x:=x) hz hw hDD
  let L:=carrierRealLine z α
  let R:=carrierRealLine w β
  let rate (z w:ℂ):ℝ:=complexCarrierRate g x (carrierRightPoint z) (carrierRightPoint w)
  let G:=carrierRateLineLeft g x z w α β
  let H:=carrierRateLineMixed g x z w α β
  have hL:Continuous L:=by unfold L carrierRealLine;fun_prop
  have hR:Continuous R:=by unfold R carrierRealLine;fun_prop
  have hL0:L 0=z:=by simp [L,carrierRealLine]
  have hR0:R 0=w:=by simp [R,carrierRealLine]
  have hz0:0<(L 0).re:=by rwa [hL0]
  have hw0:0<(R 0).re:=by rwa [hR0]
  have hRate0:0<rate (L 0) (R 0):=by
    dsimp [rate]
    rwa [hL0,hR0,carrierRightPoint_eq hz,carrierRightPoint_eq hw]
  have hLL:=carrier_clipped_rate_continuousAt hg.continuous x L L hL hL 0 0 hz0 hz0
  have hRR:=carrier_clipped_rate_continuousAt hg.continuous x R R hR hR 0 0 hw0 hw0
  have hLR:=carrier_clipped_rate_continuousAt hg.continuous x L R hL hR 0 0 hz0 hw0
  have hLpos:Continuous (fun p:ℝ×ℝ=>(L p.1).re):=continuous_re.comp (hL.comp continuous_fst)
  have hRpos:Continuous (fun p:ℝ×ℝ=>(R p.2).re):=continuous_re.comp (hR.comp continuous_snd)
  have hD:∀ᶠ p in 𝓝 ((0:ℝ),(0:ℝ)),
      HasDerivAt (fun t=>rate (L t) (R p.2)) (G p.1 p.2) p.1∧
      HasDerivAt (G p.1) (H p.1 p.2) p.2:=by
    filter_upwards [(hLpos.continuousAt (x := ((0:ℝ),(0:ℝ)))).tendsto.eventually_const_lt hz0,
        (hRpos.continuousAt (x := ((0:ℝ),(0:ℝ)))).tendsto.eventually_const_lt hw0] with p hpL hpR
    exact carrier_clipped_rate_deriv hg x z w α β p.1 p.2 hpL hpR
  have hHcont:Continuous H.uncurry:=carrier_rate_line_mixed_continuous hg x z w α β
  have hτ:Tendsto (fun n=>D.tau (φ n)) atTop atTop:=D.tau_top.comp hφTop
  obtain ⟨pts,hpts⟩:=exists_negative_carrier
    (K:=fun n z w=>D.scaledKernel x (φ n) z w) (D:=rate)
    (f:=L) (g:=R) (u:=0) (v:=0) (G:=G) (H:=H) hτ
    (fun z w=>Eventually.of_forall (fun n=>D.scaledKernel_swap hF hr x (φ n) z w))
    (fun z w=>Eventually.of_forall (fun n=>D.scaledKernel_ne hr x (φ n) z w))
    (D.scaledKernel_rate hr x hφTop hLoc)
    (fun z=>complexCarrierRate_diag x (carrierRightPoint z)) hRate0
    hLL hRR hLR hD (Eventually.of_forall fun _=>hHcont.continuousAt) hH k
  obtain ⟨n,hneg⟩:=hpts.exists
  exact hneg (hK (D.X (φ n)+D.d (φ n)*x)
    (fun i=>(D.d (φ n):ℂ)*carrierRightPoint (pts i))
    (fun i=>D.scaledPoint_pos (φ n) (pts i)))

/-- The original entire finite-index height has polynomial upper
growth; this discharges the missing superpolynomial branch. -/
theorem finite_index_polynomial_upper_growth_dot {F:ℂ→ℂ}{k:ℕ}
    (hF:Differentiable ℂ F)(hr:∀t:ℝ,(F t).im=0)
    (hk:IndexLE (subgraphForm (fun q:ℝ=>(F q).re)) k):
    ∃ (C:ℝ)(m:ℕ),0<C∧∀ x:ℝ,(F x).re≤C*(1+|x|)^m:=by
  have hv:=finite_index_vertical hF hr hk
  have hK:=carrier_amplification_index_of_physical hF hr hk
  have hPlus:=carrier_no_rapid_positive_tail hF hr hv hK
  have hFneg:Differentiable ℂ (carrierReflect F):=by unfold carrierReflect;fun_prop
  have hrneg:∀ t:ℝ,((carrierReflect F) t).im=0:=by
    intro t
    unfold carrierReflect
    rw [←Complex.ofReal_neg]
    exact hr _
  have hvneg:∀ x y:ℝ,((carrierReflect F) ((x:ℂ)+(y:ℂ)*I)).re≤((carrierReflect F) x).re:=by
    intro x y
    unfold carrierReflect
    have he:-((x:ℂ)+(y:ℂ)*I)=((-x:ℝ):ℂ)+((-y:ℝ):ℂ)*I:=by push_cast;ring
    rw [he,←Complex.ofReal_neg]
    exact hv (-x) (-y)
  have hMinus:=carrier_no_rapid_positive_tail hFneg hrneg hvneg
    (carrier_amplification_index_reflect hF hr hK)
  unfold CarrierNoPolynomialTail at hPlus hMinus
  push Not at hPlus hMinus
  obtain ⟨C,m,hC,hPos⟩:=hPlus
  obtain ⟨B,n,hB,hNeg⟩:=hMinus
  refine ⟨max C B,max m n,hC.trans_le (le_max_left _ _),?_⟩
  intro x
  by_cases hx:0≤x
  · rw [abs_of_nonneg hx]
    exact (hPos x hx).trans (mul_le_mul (le_max_left _ _)
      (pow_le_pow_right₀ (by linarith) (le_max_left _ _)) (by positivity) (by linarith [le_max_left C B]))
  · have hxn:x<0:=lt_of_not_ge hx
    have hx':0≤-x:=by linarith
    have hh:=hNeg (-x) hx'
    unfold carrierReflect at hh
    rw [Complex.ofReal_neg,neg_neg] at hh
    rw [abs_of_nonpos hxn.le]
    exact hh.trans (mul_le_mul (le_max_right _ _)
      (pow_le_pow_right₀ (by linarith) (le_max_right _ _)) (by positivity) (by linarith [le_max_right C B]))

/-- Complete rigidity of an entire extension of the actual finite-index
height. The continuous case follows in CarrierWholeLine. -/
theorem finite_index_quadratic_entire_dot {F:ℂ→ℂ}{k:ℕ}
    (hF:Differentiable ℂ F)(hr:∀t:ℝ,(F t).im=0)
    (hk:IndexLE (subgraphForm (fun q:ℝ=>(F q).re)) k):
    ∃ a b c:ℝ,0≤a∧∀ x:ℝ,(F x).re=a*x^2+b*x+c:=by
  obtain ⟨C,m,hC,hGrowth⟩:=finite_index_polynomial_upper_growth_dot hF hr hk
  exact finite_index_quadratic_of_growth hF hr hk hC hGrowth

#print axioms carrier_no_rapid_positive_tail
#print axioms finite_index_polynomial_upper_growth_dot
#print axioms finite_index_quadratic_entire_dot
end Wigner.NegativeCorrection
