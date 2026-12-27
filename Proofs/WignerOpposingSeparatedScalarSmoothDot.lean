module
public import WignerOpposingSeparatedScalarWeightDot
public import WignerOpposingSeparatedReciprocalDot
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

/-! The literal normalized scalar and cutoff smoothness on a compact
parameter chart. All branch/denominator guards are explicit; extension
across inverse high scale and the inner cutoff boundary is proved
rather than invoking a fictitious uniform derivative bound. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Real Complex Set Filter Topology
open scoped ContDiff Topology

/-- r=1/q, a=sigma/q, sigma, k=sigma/eta, z, eta, g, nu=sigma*q,
X, Y, theta. The actual differential directions g,X,Y are coordinates
6,8,9, so all band parameters remain fixed during these derivatives. -/
abbrev SeparatedAmplitudeChartDot := Fin 11 → ℝ

def separatedBandPointDot (p : SeparatedAmplitudeChartDot) : BandPoint :=
  ((p 0,p 5*p 6),p 4)

def separatedScalarChartDot (e : ℝ) (j : ℕ) (p : SeparatedAmplitudeChartDot) : ℂ :=
  separatedNormalizedBandScalarDot e (p 0) (p 1) (p 2) (p 3)
    (p 4) (p 5) (p 6) j

def separatedScalarDomainDot (e : ℝ) : Set SeparatedAmplitudeChartDot :=
  {p | 0 < highRad (shearB e) (separatedBandPointDot p) ∧
    separatedNormalizedDeltaDot (shearB e) (p 0) (p 2) (p 4) (p 5*p 6) ∈ Complex.slitPlane ∧
    separatedNormalizedDenDot e (p 0) (p 1) (p 4) (p 5*p 6) ≠ 0 ∧
    frequency (p 1) (p 4) ≠ 0 ∧
    separatedDetuningDenDot (p 1) (p 3) (p 4) (p 6) ≠ 0}

theorem separatedBandPoint_smooth_dot :
    ContDiff ℝ ∞ separatedBandPointDot := by
  unfold separatedBandPointDot
  fun_prop

theorem separatedScalarDomain_open_dot (e : ℝ) :
    IsOpen (separatedScalarDomainDot e) := by
  have hr : Continuous (fun p : SeparatedAmplitudeChartDot =>
      highRad (shearB e) (separatedBandPointDot p)) := by
    unfold highRad separatedBandPointDot
    fun_prop
  have hd : Continuous (fun p : SeparatedAmplitudeChartDot =>
      separatedNormalizedDeltaDot (shearB e) (p 0) (p 2) (p 4) (p 5*p 6)) := by
    unfold separatedNormalizedDeltaDot
    fun_prop
  have hD : Continuous (fun p : SeparatedAmplitudeChartDot =>
      separatedNormalizedDenDot e (p 0) (p 1) (p 4) (p 5*p 6)) := by
    unfold separatedNormalizedDenDot frequency
    fun_prop
  have hF : Continuous (fun p : SeparatedAmplitudeChartDot => frequency (p 1) (p 4)) := by
    unfold frequency; fun_prop
  have hZ : Continuous (fun p : SeparatedAmplitudeChartDot =>
      separatedDetuningDenDot (p 1) (p 3) (p 4) (p 6)) := by
    unfold separatedDetuningDenDot; fun_prop
  exact (isOpen_lt continuous_const hr).inter
    ((Complex.isOpen_slitPlane.preimage hd).inter
      ((isOpen_ne_fun hD continuous_const).inter
        ((isOpen_ne_fun hF continuous_const).inter (isOpen_ne_fun hZ continuous_const))))

theorem separatedCpow_smoothOn_dot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℂ} {S : Set E}
    (hf : ContDiffOn ℝ ∞ f S) (hS : MapsTo f S Complex.slitPlane) (z : ℂ) :
    ContDiffOn ℝ ∞ (fun p => f p ^ z) S := by
  have hlog : ContDiffOn ℝ ∞ Complex.log Complex.slitPlane := fun p hp =>
    ((Complex.contDiffAt_log (n:=∞) hp).restrict_scalars ℝ).contDiffWithinAt
  have hArg : ContDiffOn ℝ ∞ (fun p => Complex.log (f p)*z) S :=
    (hlog.comp hf hS).mul contDiffOn_const
  have h := hArg.cexp
  refine h.congr (fun p hp => ?_)
  exact Complex.cpow_def_of_ne_zero (fun h0 => Complex.zero_notMem_slitPlane (h0 ▸ hS hp)) z

theorem separatedScalarChart_smoothOn_dot (e : ℝ) (j : ℕ) :
    ContDiffOn ℝ ∞ (separatedScalarChartDot e j) (separatedScalarDomainDot e) := by
  let S := separatedScalarDomainDot e
  let b := shearB e
  have hb : 0 < b := by unfold b shearB; positivity
  let H (p : SeparatedAmplitudeChartDot) := highRad b (separatedBandPointDot p)
  have hH : ContDiff ℝ ∞ H := by unfold H highRad separatedBandPointDot; fun_prop
  have hroot : ContDiffOn ℝ ∞ (fun p => Real.sqrt (H p)) S :=
    hH.contDiffOn.sqrt (fun p hp => (show 0 < H p from hp.1).ne')
  let δ (p : SeparatedAmplitudeChartDot) :=
    separatedNormalizedDeltaDot b (p 0) (p 2) (p 4) (p 5*p 6)
  let D (p : SeparatedAmplitudeChartDot) :=
    separatedNormalizedDenDot e (p 0) (p 1) (p 4) (p 5*p 6)
  let F (p : SeparatedAmplitudeChartDot) := frequency (p 1) (p 4)
  let Z (p : SeparatedAmplitudeChartDot) := separatedDetuningDenDot (p 1) (p 3) (p 4) (p 6)

  have hCast (g : SeparatedAmplitudeChartDot→ℝ) (hg : ContDiff ℝ ∞ g) :
      ContDiff ℝ ∞ (fun p => (g p:ℂ)) := Complex.ofRealCLM.contDiff.comp hg
  have hδ : ContDiff ℝ ∞ δ := by
    unfold δ separatedNormalizedDeltaDot
    exact (hCast (fun p => p 0*(2+(1+b)*p 2+b*(p 2)^2)+2*b*p 4*(p 5*p 6)) (by fun_prop)).add
      ((hCast (fun p => p 4*(1+b+2*b*p 2)) (by fun_prop)).mul contDiff_const)
  have hF : ContDiff ℝ ∞ F := by
    unfold F frequency
    exact (hCast (fun p => p 1) (by fun_prop)).add ((hCast (fun p => p 4) (by fun_prop)).mul contDiff_const)
  have hD : ContDiff ℝ ∞ D := by
    unfold D separatedNormalizedDenDot
    exact (contDiff_const.mul (hF.pow 2)).add
      (hCast (fun p => 4*((p 0)^2+shearB e*(p 4)^2+2*shearB e*p 0*p 4*(p 5*p 6))) (by fun_prop))
  have hZ : ContDiff ℝ ∞ Z := by
    unfold Z separatedDetuningDenDot
    exact (hCast (fun p => p 1*p 3+2*p 4*p 6) (by fun_prop)).add
      ((hCast (fun p => 2*p 4*p 3) (by fun_prop)).mul contDiff_const)
  have hδS : MapsTo δ S Complex.slitPlane := fun p hp => hp.2.1
  have hDn : ∀ p∈S, D p≠0 := fun p hp => hp.2.2.1
  have hFn : ∀ p∈S, F p≠0 := fun p hp => hp.2.2.2.1
  have hZn : ∀ p∈S, Z p≠0 := fun p hp => hp.2.2.2.2
  have hδpow : ContDiffOn ℝ ∞ (fun p => δ p ^ ((j:ℂ)/2)) S :=
    separatedCpow_smoothOn_dot (S:=S) hδ.contDiffOn hδS _
  have hWnum : ContDiffOn ℝ ∞ (fun p => (e:ℂ)*Complex.exp 1*δ p^((j:ℂ)/2)) S :=
    (show ContDiffOn ℝ ∞ (fun _ : SeparatedAmplitudeChartDot => (e:ℂ)*Complex.exp 1) S from contDiffOn_const).mul hδpow
  have hWden : ContDiffOn ℝ ∞ (fun p => (Real.pi:ℂ)*D p) S :=
    (show ContDiffOn ℝ ∞ (fun _ : SeparatedAmplitudeChartDot => (Real.pi:ℂ)) S from contDiffOn_const).mul hD.contDiffOn
  have hW : ContDiffOn ℝ ∞ (fun p => (e:ℂ)*Complex.exp 1*
      δ p^((j:ℂ)/2)/((Real.pi:ℂ)*D p)) S := by
    have hi := hWden.fun_inv (fun p hp => mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (hDn p hp))
    simpa only [div_eq_mul_inv] using hWnum.mul hi
  have hGauss : ContDiffOn ℝ ∞ (fun p =>
      ((4*(Real.pi:ℂ)*(b:ℂ)*F p)^2)⁻¹) S :=
    ((contDiffOn_const.mul hF.contDiffOn).pow 2).inv
      (fun p hp => pow_ne_zero _ (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          (Complex.ofReal_ne_zero.mpr hb.ne')) (hFn p hp)))
  have hRatio : ContDiffOn ℝ ∞ (fun p => -2*F p/Z p) S := by
    have hR : ContDiffOn ℝ ∞ (fun p => -2*F p) S :=
      (show ContDiffOn ℝ ∞ (fun _ : SeparatedAmplitudeChartDot => (-2:ℂ)) S from contDiffOn_const).mul hF.contDiffOn
    simpa only [div_eq_mul_inv] using hR.mul (hZ.contDiffOn.fun_inv hZn)
  have hNum : ContDiff ℝ ∞ (fun p : SeparatedAmplitudeChartDot => 2*b*p 4) := by fun_prop
  have hJac : ContDiffOn ℝ ∞ (fun p => ((2*b*p 4/Real.sqrt (H p):ℝ):ℂ)) S := by
    have hh := hNum.contDiffOn.div hroot (fun p hp => (Real.sqrt_pos.mpr hp.1).ne')
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn hh
  exact ((hW.mul hGauss).mul hRatio).mul hJac

/-- This guards the dyadic cutoff ζ(large variable/small band scale)
at zero scale. On the detuned region the actual function is identically
zero on a neighborhood of y=0, so it extends smoothly there. -/
def separatedRatioCutoffDot (ζ : ℝ → ℝ) (p : ℝ×ℝ) : ℝ :=
  if p.2=0 then 0 else ζ (p.1/p.2)

theorem separatedRatioCutoff_smoothOn_dot {ζ : ℝ→ℝ} (hζ : ContDiff ℝ ∞ ζ)
    {L : ℝ} (hL : 0 < L) (hζ0 : ∀ x, L ≤ |x| → ζ x=0) :
    ContDiffOn ℝ ∞ (separatedRatioCutoffDot ζ) {p : ℝ×ℝ | p.1≠0} := by
  intro p hp
  have hp1 : p.1≠0 := hp
  by_cases hp2 : p.2=0
  · have hGap : 0 < |p.1| / 2 := by positivity
    have hU : ∀ᶠ q : ℝ×ℝ in 𝓝 p, |p.1| / 2 < |q.1| :=
      (continuous_abs.comp continuous_fst).continuousAt.eventually
        (lt_mem_nhds (by linarith only [hGap] : |p.1| / 2 < |p.1|))
    have hV : ∀ᶠ q : ℝ×ℝ in 𝓝 p, |q.2| < |p.1| / (2*L) :=
      (continuous_abs.comp continuous_snd).continuousAt.eventually
        (gt_mem_nhds (by change |p.2| < |p.1| / (2*L); rw [hp2,abs_zero]; positivity))
    have hEq : separatedRatioCutoffDot ζ =ᶠ[𝓝 p] (fun _ => (0:ℝ)) := by
      filter_upwards [hU,hV] with q hq1 hq2
      unfold separatedRatioCutoffDot
      by_cases hq : q.2=0
      · simp [hq]
      · rw [ite_eq_right hq]
        apply hζ0
        rw [abs_div]
        apply (le_div_iff₀ (abs_pos.mpr hq)).mpr
        have hv := mul_lt_mul_of_pos_left hq2 hL
        have he : L*(|p.1| / (2*L))=|p.1| / 2 := by field_simp [hL.ne']
        rw [he] at hv
        linarith
    have hc0 : ContDiffAt ℝ ∞ (fun _ : ℝ×ℝ => (0:ℝ)) p := contDiffAt_const
    exact (hc0.congr_of_eventuallyEq hEq).contDiffWithinAt
  · have hRat : ContDiffAt ℝ ∞ (fun q : ℝ×ℝ => q.1/q.2) p :=
      contDiffAt_fst.div contDiffAt_snd hp2
    have hEq : separatedRatioCutoffDot ζ =ᶠ[𝓝 p] (fun q => ζ (q.1/q.2)) := by
      filter_upwards [continuous_snd.continuousAt.eventually_ne hp2] with q hq
      simp [separatedRatioCutoffDot,hq]
    exact ((hζ.contDiffAt.comp p hRat).congr_of_eventuallyEq hEq).contDiffWithinAt

/-- A smooth supported extension agrees on an open neighborhood of a
compact chart, preserving all mixed derivative values there. -/
theorem separated_smooth_extension_dot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {O K : Set E}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K⊆O)
    {f : E→ℂ} (hf : ContDiffOn ℝ ∞ f O) :
    ∃ F : E→ℂ, ContDiff ℝ ∞ F ∧ ∃ U : Set E, IsOpen U ∧ K⊆U ∧ U⊆O ∧
      ∀ x∈U, F x=f x := by
  classical
  rcases eq_empty_or_nonempty K with rfl|hne
  · exact ⟨0,contDiff_const,∅,isOpen_empty,empty_subset _,empty_subset _,by simp⟩
  obtain ⟨a,haS,ha,hav⟩ := hO.exists_contDiff_support_eq (n:=⊤)
  obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn hne ha.continuous.continuousOn
  have ha0 (y : E) : 0 ≤ a y := (hav (mem_range_self _)).1
  have hax : a x ≠ 0 := by
    have h := hKO hx
    rw [←haS] at h
    exact h
  let c := a x/4
  have hc : 0 < c := by unfold c; exact div_pos (lt_of_le_of_ne (ha0 x) hax.symm) (by norm_num)
  let χ (y : E) := smoothTransition ((a y-c)/c)
  have hχ : ContDiff ℝ ∞ χ := smoothTransition.contDiff.comp
    ((ha.sub contDiff_const).div_const _)
  let U : Set E := {y | 2*c < a y}
  have hU : IsOpen U := isOpen_lt continuous_const ha.continuous
  have hKU : K⊆U := by
    intro y hy
    have h : a x≤a y := hmin hy
    have hPos : 0<a x := lt_of_le_of_ne (ha0 x) hax.symm
    change 2*c < a y
    unfold c
    linarith
  have hUO : U⊆O := by
    intro y hy
    rw [←haS]
    exact ne_of_gt ((by positivity : 0 < 2*c).trans (show 2*c < a y from hy))
  have hχ1 (y : E) (hy : y∈U) : χ y=1 := by
    apply smoothTransition.one_of_one_le
    exact (le_div_iff₀ hc).mpr (by change 2*c < a y at hy; linarith)
  have hSupp : tsupport χ ⊆ O := by
    have hclosed : IsClosed {y : E | c ≤ a y} := isClosed_le continuous_const ha.continuous
    have hh : Function.support χ ⊆ {y : E | c ≤ a y} := by
      intro y hy
      by_contra h
      have h' : a y ≤ c := le_of_lt (lt_of_not_ge h)
      have hzero : χ y=0 :=
        smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') hc.le)
      exact hy hzero
    have hh' : tsupport χ ⊆ {y : E | c ≤ a y} := closure_minimal hh hclosed
    intro y hy
    rw [←haS]
    exact ne_of_gt (hc.trans_le (hh' hy))
  let F : E→ℂ := fun y => (χ y:ℂ)*f y
  have hF : ContDiff ℝ ∞ F := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y∈O
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y hχ.contDiffAt).mul
        (hf.contDiffAt (hO.mem_nhds hy))
    · have hys : y ∉ tsupport χ := fun h => hy (hSupp h)
      have he : F =ᶠ[𝓝 y] (fun _ => (0:ℂ)) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hys] with z hz
        have hχ0 : χ z=0 := image_eq_zero_of_notMem_tsupport hz
        simp [F,hχ0]
      exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E => (0:ℂ)) y).congr_of_eventuallyEq he
  exact ⟨F,hF,U,hU,hKU,hUO,fun y hy => by simp [F,hχ1 y hy]⟩

#print axioms separatedBandPoint_smooth_dot
#print axioms separatedScalarDomain_open_dot
#print axioms separatedCpow_smoothOn_dot
#print axioms separatedScalarChart_smoothOn_dot
#print axioms separatedRatioCutoff_smoothOn_dot
#print axioms separated_smooth_extension_dot

end Wigner.Opposing.Tube
