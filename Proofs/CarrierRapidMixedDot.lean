module
public import CarrierRapidKernelDot
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

/-!
# Mixed derivative on the actual positive complex pair

Paper I p.18. The independent analytic variables z,v are used until
v=conj w. The computed mixed derivative is (z+v)g''(q)/4.
The two diagonal terms depend on just one real line parameter each.
-/
noncomputable section
namespace Wigner.NegativeCorrection
open Filter Set Complex
open scoped Topology ComplexConjugate

def carrierCrossArg (x:ℝ)(z v:ℂ):ℂ:=(x:ℂ)+I*(z-v)/2

def carrierCross (g:ℂ→ℂ)(x:ℝ)(z v:ℂ):ℂ:=(z+v)*g (carrierCrossArg x z v)

def carrierCrossLeft (g:ℂ→ℂ)(x:ℝ)(z v α:ℂ):ℂ:=
  α*g (carrierCrossArg x z v)+(z+v)*deriv g (carrierCrossArg x z v)*(I*α/2)

def carrierCrossMixed (g:ℂ→ℂ)(x:ℝ)(z v α β:ℂ):ℂ:=
  (z+v)*deriv (deriv g) (carrierCrossArg x z v)*α*β/4

theorem carrier_cross_left_derivative {g:ℂ→ℂ}(hg:Differentiable ℂ g)
    (x:ℝ)(z v α t:ℂ):
    HasDerivAt (fun u:ℂ=>carrierCross g x (z+u*α) v)
      (carrierCrossLeft g x (z+t*α) v α) t := by
  have hLine:HasDerivAt (fun u:ℂ=>z+u*α) α t:=
    by simpa only [one_mul] using ((hasDerivAt_id' t).mul_const α).const_add z
  have hSum:=hLine.add_const v
  have hArg:HasDerivAt (fun u:ℂ=>carrierCrossArg x (z+u*α) v) (I*α/2) t:=
    (((hLine.sub_const v).const_mul I).div_const 2).const_add (x:ℂ)
  have hG:HasDerivAt (fun u:ℂ=>g (carrierCrossArg x (z+u*α) v))
      (deriv g (carrierCrossArg x (z+t*α) v)*(I*α/2)) t:=
    (hg _).hasDerivAt.comp t hArg
  have h:=hSum.mul hG
  unfold carrierCrossLeft
  rw [mul_assoc (z+t*α+v)]
  exact h

theorem carrier_cross_mixed_derivative {g:ℂ→ℂ}(hg:Differentiable ℂ g)
    (x:ℝ)(z v α β t:ℂ):
    HasDerivAt (fun u:ℂ=>carrierCrossLeft g x z (v+u*β) α)
      (carrierCrossMixed g x z (v+t*β) α β) t := by
  have hLine:HasDerivAt (fun u:ℂ=>v+u*β) β t:=
    by simpa only [one_mul] using ((hasDerivAt_id' t).mul_const β).const_add v
  have hSum:=hLine.const_add z
  have hArg:HasDerivAt (fun u:ℂ=>carrierCrossArg x z (v+u*β)) (-I*β/2) t := by
    rw [show -I*β/2=I*(-β)/2 by ring]
    exact (((hLine.const_sub z).const_mul I).div_const 2).const_add (x:ℂ)
  have hG:HasDerivAt (fun u:ℂ=>g (carrierCrossArg x z (v+u*β)))
      (deriv g (carrierCrossArg x z (v+t*β))*(-I*β/2)) t:=
    (hg _).hasDerivAt.comp t hArg
  have hG':HasDerivAt (fun u:ℂ=>deriv g (carrierCrossArg x z (v+u*β)))
      (deriv (deriv g) (carrierCrossArg x z (v+t*β))*(-I*β/2)) t:=
    (hg.deriv _).hasDerivAt.comp t hArg
  have h:=(hG.const_mul α).add ((hSum.mul hG').mul_const (I*α/2))
  convert h using 1
  · rfl
  · unfold carrierCrossMixed
    ring_nf
    simp only [I_sq]
    ring

def carrierRealLine (z α:ℂ)(t:ℝ):ℂ:=z+(t:ℂ)*α

theorem carrierRealLine_conj (z α:ℂ)(t:ℝ):
    conj (carrierRealLine z α t)=carrierRealLine (conj z) (conj α) t := by
  unfold carrierRealLine
  simp only [map_add,map_mul,Complex.conj_ofReal]

def carrierRateLineDiag (g:ℂ→ℂ)(x:ℝ)(z α:ℂ)(t:ℝ):ℝ:=
  (carrierRealLine z α t).re*(g (↑(x-(carrierRealLine z α t).im):ℂ)).re

theorem carrier_rate_line_diag_diff {g:ℂ→ℂ}(hg:Differentiable ℂ g)
    (x:ℝ)(z α:ℂ):Differentiable ℝ (carrierRateLineDiag g x z α) := by
  intro t
  have hLine:AnalyticAt ℝ (carrierRealLine z α) t:=
    analyticAt_const.fun_add ((Complex.ofRealCLM.analyticAt t).fun_mul analyticAt_const)
  have hRe:AnalyticAt ℝ (fun t:ℝ=>(carrierRealLine z α t).re) t:=
    (Complex.reCLM.analyticAt _).fun_comp hLine
  have hIm:AnalyticAt ℝ (fun t:ℝ=>(carrierRealLine z α t).im) t:=
    (Complex.imCLM.analyticAt _).fun_comp hLine
  have hArg:AnalyticAt ℝ (fun t:ℝ=>(↑(x-(carrierRealLine z α t).im):ℂ)) t:=
    (Complex.ofRealCLM.analyticAt _).fun_comp (analyticAt_const.fun_sub hIm)
  have hImage:AnalyticAt ℝ
      (fun t:ℝ=>g (↑(x-(carrierRealLine z α t).im):ℂ)) t:=
    ((hg.analyticAt _).restrictScalars (𝕜:=ℝ)).fun_comp hArg
  exact (hRe.fun_mul ((Complex.reCLM.analyticAt _).fun_comp hImage)).differentiableAt

def carrierRateLineLeft (g:ℂ→ℂ)(x:ℝ)(z w α β:ℂ)(s t:ℝ):ℝ:=
  (carrierCrossLeft g x (carrierRealLine z α s)
    (conj (carrierRealLine w β t)) α).re-deriv (carrierRateLineDiag g x z α) s

def carrierRateLineMixed (g:ℂ→ℂ)(x:ℝ)(z w α β:ℂ)(s t:ℝ):ℝ:=
  (carrierCrossMixed g x (carrierRealLine z α s)
    (conj (carrierRealLine w β t)) α (conj β)).re

theorem carrier_rate_line_derivatives {g:ℂ→ℂ}(hg:Differentiable ℂ g)
    (x:ℝ)(z w α β:ℂ)(s t:ℝ):
    HasDerivAt (fun a:ℝ=>complexCarrierRate g x (carrierRealLine z α a) (carrierRealLine w β t))
      (carrierRateLineLeft g x z w α β s t) s ∧
    HasDerivAt (carrierRateLineLeft g x z w α β s)
      (carrierRateLineMixed g x z w α β s t) t := by
  constructor
  · have hCross:HasDerivAt (fun a:ℝ=>
        (carrierCross g x (carrierRealLine z α a) (conj (carrierRealLine w β t))).re)
        (carrierCrossLeft g x (carrierRealLine z α s) (conj (carrierRealLine w β t)) α).re s:=
      (carrier_cross_left_derivative hg x z (conj (carrierRealLine w β t)) α s).real_of_complex
    have hD := (carrier_rate_line_diag_diff hg x z α s).hasDerivAt
    have h := (hCross.sub hD).sub_const (carrierRateLineDiag g x w β t)
    exact h
  · have hCross:HasDerivAt (fun b:ℝ=>
        (carrierCrossLeft g x (carrierRealLine z α s)
          (carrierRealLine (conj w) (conj β) b) α).re)
        (carrierCrossMixed g x (carrierRealLine z α s)
          (carrierRealLine (conj w) (conj β) t) α (conj β)).re t:=
      (carrier_cross_mixed_derivative hg x (carrierRealLine z α s) (conj w) α (conj β) t).real_of_complex
    unfold carrierRateLineLeft
    simpa only [carrierRateLineMixed,carrierRealLine_conj] using
      hCross.sub_const (deriv (carrierRateLineDiag g x z α) s)

theorem carrier_rate_line_mixed_continuous {g:ℂ→ℂ}(hg:Differentiable ℂ g)
    (x:ℝ)(z w α β:ℂ):
    Continuous (fun p : ℝ × ℝ => carrierRateLineMixed g x z w α β p.1 p.2) := by
  have hDD:Continuous (deriv (deriv g)):=hg.deriv.deriv.continuous
  unfold carrierRateLineMixed carrierCrossMixed carrierCrossArg carrierRealLine
  fun_prop

/-- Nonnegativity of the real trace rules out an affine normalized
limit with g(0)=1 and g(1)=2. -/
theorem carrier_rapid_deriv2_nontrivial {g:ℂ→ℂ}(hg:Differentiable ℂ g)
    (hn:∀ t:ℝ,0≤(g t).re)(h0:g 0=1)(h1:g 1=2):
    ¬ (∀ z:ℂ, deriv (deriv g) z=0) := by
  intro hZero
  have hConst (z:ℂ):deriv g z=deriv g 0:=
    is_const_of_deriv_eq_zero hg.deriv hZero z 0
  let p (z:ℂ):ℂ:=g z-z*deriv g 0
  have hpDiff:Differentiable ℂ p := by unfold p;fun_prop
  have hpZero (z:ℂ):deriv p z=0 := by
    have h := (hg z).hasDerivAt.sub ((hasDerivAt_id' z).mul_const (deriv g 0))
    rw [one_mul,hConst z,sub_self] at h
    exact h.deriv
  have hgAffine (z:ℂ):g z=g 0+z*deriv g 0 := by
    have h:=is_const_of_deriv_eq_zero hpDiff hpZero z 0
    dsimp [p] at h
    linear_combination h
  have hc:deriv g 0=1 := by
    have h:=hgAffine 1
    rw [h0,h1,one_mul] at h
    linear_combination -h
  have hBad:=hn (-2)
  rw [hgAffine (↑(-2:ℝ):ℂ),h0,hc] at hBad
  norm_num at hBad

/-- Nearby cross arguments can be realized by moving just the first
point. This keeps both strict inequalities valid by continuity. -/
theorem carrierCrossArg_nearby {g : ℂ → ℂ} (hg : Continuous g)
    {x : ℝ} {z w : ℂ} (hz : 0 < z.re) (hpos : 0 < complexCarrierRate g x z w) :
    ∀ᶠ q in 𝓝 (carrierCrossArg x z (conj w)),
      ∃ u : ℂ, 0 < u.re ∧ 0 < complexCarrierRate g x u w ∧
        carrierCrossArg x u (conj w) = q := by
  let q₀ := carrierCrossArg x z (conj w)
  let Z (q : ℂ) := z + (2 * (q - q₀)) / I
  have hAt : Z q₀ = z := by simp [Z]
  have hCont : Continuous Z := by unfold Z; fun_prop
  have hRe : Continuous (fun q => (Z q).re) := continuous_re.comp hCont
  have hRate : Continuous (fun q => complexCarrierRate g x (Z q) w) :=
    by unfold complexCarrierRate; fun_prop
  have h1 : 0 < (Z q₀).re := by rwa [hAt]
  have h2 : 0 < complexCarrierRate g x (Z q₀) w := by rwa [hAt]
  filter_upwards [(hRe.continuousAt (x := q₀)).tendsto.eventually_const_lt h1,
    (hRate.continuousAt (x := q₀)).tendsto.eventually_const_lt h2] with q hq hq'
  refine ⟨Z q, hq, hq', ?_⟩
  unfold Z q₀ carrierCrossArg
  rw [show z + 2 * (q - ((x:ℂ) + I * (z - conj w) / 2)) / I - conj w =
      z - conj w + 2 * (q - ((x:ℂ) + I * (z - conj w) / 2)) / I by ring,
    mul_add I, mul_div_cancel₀ _ Complex.I_ne_zero]
  ring

theorem carrier_nonzero_in_open {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ¬ ∀ z : ℂ, f z = 0) (q₀ : ℂ) {P : ℂ → Prop}
    (hP : ∀ᶠ q in 𝓝 q₀, P q) : ∃ q : ℂ, P q ∧ f q ≠ 0 := by
  by_contra hNo
  have hVan : f =ᶠ[𝓝 q₀] (fun _ => 0) := by
    filter_upwards [hP] with q hq
    by_contra h
    exact hNo ⟨q, hq, h⟩
  have he : f = fun _ => 0 :=
    AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (fun t _ => hf.analyticAt t)
      (fun _ _ => analyticAt_const) hVan
  exact hne (fun q => congrFun he q)

/-- The positive-pair open set contains a point at which the
holomorphic mixed derivative is nonzero. -/
theorem exists_positive_curved_pair {g:ℂ→ℂ}(hg:Differentiable ℂ g)
    (hr:∀ t:ℝ,(g t).im=0)(hn:∀ t:ℝ,0≤(g t).re)
    (hm:Monotone (fun t:ℝ=>(g t).re))(h0:g 0=1)(h1:g 1=2):
    ∃ (x:ℝ)(z w:ℂ),0<z.re∧0<w.re∧0<complexCarrierRate g x z w∧
      deriv (deriv g) (carrierCrossArg x z (conj w))≠0 := by
  have hdist:g 0≠g 1 := by rw [h0,h1];norm_num
  obtain ⟨x,z,w,hz,hw,hpos⟩:=exists_positive_complex_pair hg hr hn hm hdist
  obtain ⟨q, ⟨u, hu, hpu, he⟩, hq⟩ :=
    carrier_nonzero_in_open hg.deriv.deriv (carrier_rapid_deriv2_nontrivial hg hn h0 h1)
      _ (carrierCrossArg_nearby hg.continuous hz hpos)
  exact ⟨x, u, w, hu, hw, hpu, by rwa [he]⟩

/-- A canonical choice of line directions makes the mixed derivative
strictly positive. Its value is the squared norm of the complex coefficient. -/
theorem carrier_positive_mixed_oriented {g : ℂ → ℂ} {x : ℝ} {z w : ℂ}
    (hz : 0 < z.re) (hw : 0 < w.re)
    (hDD : deriv (deriv g) (carrierCrossArg x z (conj w)) ≠ 0) :
    ∃ α : ℂ, 0 < carrierRateLineMixed g x z w α 1 0 0 := by
  let C : ℂ := (z + conj w) * deriv (deriv g) (carrierCrossArg x z (conj w)) / 4
  have hC : C ≠ 0 := div_ne_zero (mul_ne_zero (carrier_sum_ne hz hw) hDD) (by norm_num)
  have he : carrierRateLineMixed g x z w (conj C) 1 0 0 = (C * conj C).re := by
    simp only [carrierRateLineMixed, carrierCrossMixed, carrierRealLine, Complex.ofReal_zero,
      zero_mul, add_zero, map_one, mul_one]
    congr 1
    unfold C
    ring
  refine ⟨conj C, ?_⟩
  rw [he, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact sq_pos_of_pos (norm_pos_iff.mpr hC)

/-- Real parameter directions giving a nonzero real mixed derivative. -/
theorem carrier_positive_mixed_directions {g:ℂ→ℂ}{x:ℝ}{z w:ℂ}
    (hz:0<z.re)(hw:0<w.re)
    (hDD:deriv (deriv g) (carrierCrossArg x z (conj w))≠0):
    ∃ α β:ℂ,carrierRateLineMixed g x z w α β 0 0≠0 := by
  obtain ⟨α,hα⟩ := carrier_positive_mixed_oriented hz hw hDD
  exact ⟨α,1,hα.ne'⟩

#print axioms carrier_cross_left_derivative
#print axioms carrier_cross_mixed_derivative
#print axioms carrier_rate_line_derivatives
#print axioms exists_positive_curved_pair
#print axioms carrier_positive_mixed_oriented
#print axioms carrier_positive_mixed_directions
end Wigner.NegativeCorrection

