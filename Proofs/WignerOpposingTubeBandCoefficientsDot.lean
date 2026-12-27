module
public import WignerOpposingTubeCoordinatesDot
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic.FunProp

@[expose] public section

/-! The actual normalized low/high angular coefficient functions of
supplement §6.4, equation (6.7) and the high expansion in 1/q.
They are smooth at q=0 (low) or 1/q=0 (high); the same compact
neighborhood carries all fixed derivative orders. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Real Set Filter Topology
open scoped ContDiff

abbrev BandPoint := (ℝ×ℝ)×ℝ

def lowRad (b : ℝ) (p : BandPoint) : ℝ :=
  1+b*p.1.1^2*p.2^2+2*b*p.1.1*p.2*p.1.2

def lowRoot (b : ℝ) (p : BandPoint) : ℝ := Real.sqrt (lowRad b p)

def lowDen (b : ℝ) (p : BandPoint) : ℝ :=
  lowRoot b p+1+b*p.1.1*p.2*p.1.2

def lowA (b : ℝ) (p : BandPoint) : ℝ :=
  p.2*(1-b*p.1.2^2)/(2*lowDen b p)

def lowC (b : ℝ) (p : BandPoint) : ℝ :=
  p.1.1^2*lowA b p-lowRoot b p/(b*p.2)

def highRad (b : ℝ) (p : BandPoint) : ℝ :=
  b*p.2^2+2*b*p.1.1*p.2*p.1.2+p.1.1^2

def highRoot (b : ℝ) (p : BandPoint) : ℝ := Real.sqrt (highRad b p)

def highDen (b : ℝ) (p : BandPoint) : ℝ :=
  highRoot b p+Real.sqrt b*p.2

def highCorr (b : ℝ) (p : BandPoint) : ℝ :=
  (p.1.1+2*b*p.2*p.1.2)/highDen b p

def highA (b : ℝ) (p : BandPoint) : ℝ :=
  (highCorr b p-1)/(2*b*p.2)

def highC (b : ℝ) (p : BandPoint) : ℝ :=
  -(highCorr b p+1)/(2*b*p.2)

def normalizedDomain (b : ℝ) : Set BandPoint :=
  {p | 0 < p.2 ∧ 0 < lowRad b p ∧ 0 < lowDen b p ∧
    0 < highRad b p ∧ 0 < highDen b p}

theorem normalizedDomain_open (b : ℝ) : IsOpen (normalizedDomain b) := by
  have h1 : Continuous (lowRad b) := by unfold lowRad; fun_prop
  have h2 : Continuous (lowDen b) := by unfold lowDen lowRoot; fun_prop
  have h3 : Continuous (highRad b) := by unfold highRad; fun_prop
  have h4 : Continuous (highDen b) := by unfold highDen highRoot; fun_prop
  exact (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_const h1).inter
      ((isOpen_lt continuous_const h2).inter
        ((isOpen_lt continuous_const h3).inter (isOpen_lt continuous_const h4))))

theorem normalizedDomain_base {b z : ℝ} (hb : 0 < b) (hz : 0 < z) :
    ((0,0),z) ∈ normalizedDomain b := by
  change 0<z ∧ _ 
  refine ⟨hz,?_,?_,?_,?_⟩
  · simp [lowRad]
  · simp [lowDen,lowRoot,lowRad]
  · simp [highRad]; positivity
  · simp [highDen,highRoot,highRad]; positivity

theorem low_coefficients_exact {b q z t : ℝ} (hb : 0 < b) (hq : 0 < q)
    (hz : 0 < z) (ht : 0 < t) :
    let g := gamma b (q*z) t
    let p : BandPoint := ((q,g),z)
    p ∈ normalizedDomain b →
      lowA b p = alpha b (q*z) t/q ∧ lowC b p=q*beta b (q*z) t := by
  intro g p hp
  have hg := gamma_identity (t:=t) hb.ne' (mul_ne_zero hq.ne' hz.ne')
  change t^2/4=1+b*(q*z)^2+2*b*(q*z)*g at hg
  have hr : lowRad b p=(t/2)^2 := by unfold lowRad p; nlinarith only [hg]
  have hroot : lowRoot b p=t/2 := by
    unfold lowRoot
    rw [hr,Real.sqrt_sq (by positivity)]
  have hden : 0 < lowDen b p := hp.2.2.1
  have hdiff : (t/2-1-b*q*z*g)*lowDen b p = b*q^2*z^2*(1-b*g^2) := by
    unfold lowDen
    rw [hroot]
    unfold p
    nlinarith only [hg]
  have hA : lowA b p=alpha b (q*z) t/q := by
    unfold lowA alpha
    change z*(1-b*g^2)/(2*lowDen b p) = ((t-2)/(4*b*(q*z))-g/2)/q
    calc
      _ = (t/2-1-b*q*z*g)/(2*b*q^2*z) := by
        apply (div_eq_div_iff (mul_ne_zero two_ne_zero hden.ne')
          (by positivity : 2*b*q^2*z ≠ 0)).mpr
        nlinarith only [hdiff]
      _ = _ := by field_simp [hb.ne',hq.ne',hz.ne']; ring
  refine ⟨hA,?_⟩
  unfold lowC
  rw [hA,hroot]
  unfold alpha beta p
  field_simp [hb.ne',hq.ne',hz.ne']; ring

theorem high_coefficients_exact {b q z t : ℝ} (hb : 0 < b) (hq : 0 < q)
    (hz : 0 < z) (ht : 0 < t) :
    let g := gamma b (q*z) t
    let p : BandPoint := ((1/q,g),z)
    p ∈ normalizedDomain b →
      highA b p = q*(alpha b (q*z) t-(1/(2*Real.sqrt b)-g/2)) ∧
        highC b p = q*(beta b (q*z) t-(-1/(2*Real.sqrt b)-g/2)) := by
  intro g p hp
  have hg := gamma_identity (t:=t) hb.ne' (mul_ne_zero hq.ne' hz.ne')
  change t^2/4=1+b*(q*z)^2+2*b*(q*z)*g at hg
  have hr : highRad b p=(t/(2*q))^2 := by
    unfold highRad p
    field_simp [hq.ne']; nlinarith only [hg]
  have hroot : highRoot b p=t/(2*q) := by
    unfold highRoot
    rw [hr,Real.sqrt_sq (by positivity)]
  have hden : 0 < highDen b p := hp.2.2.2.2
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hsbsq : (Real.sqrt b)^2=b := Real.sq_sqrt hb.le
  have hprod : (t/2-q*Real.sqrt b*z)*(t/2+q*Real.sqrt b*z)=1+2*b*q*z*g := by
    calc
      _ = (t/2)^2-q^2*(Real.sqrt b)^2*z^2 := by ring
      _ = _ := by rw [hsbsq]; nlinarith only [hg]
  have hCorr : highCorr b p=t/2-q*Real.sqrt b*z := by
    unfold highCorr
    apply (div_eq_iff hden.ne').mpr
    unfold highDen
    rw [hroot]
    change 1/q+2*b*z*g = (t/2-q*Real.sqrt b*z)*(t/(2*q)+Real.sqrt b*z)
    calc
      _ = (1+2*b*q*z*g)/q := by field_simp [hq.ne']
      _ = _ := by rw [←hprod]; field_simp [hq.ne']
  have hratio : Real.sqrt b/b=1/Real.sqrt b := by
    apply (div_eq_div_iff hb.ne' hsb.ne').mpr
    nlinarith only [hsbsq]
  constructor
  · unfold highA alpha
    rw [hCorr]
    change (t/2-q*Real.sqrt b*z-1)/(2*b*z) =
      q*((t-2)/(4*b*(q*z))-g/2-(1/(2*Real.sqrt b)-g/2))
    calc
      _ = (t-2)/(4*b*z)-q*(Real.sqrt b/b)/2 := by
        field_simp [hb.ne',hz.ne']; ring
      _ = _ := by rw [hratio]; field_simp [hb.ne',hq.ne',hz.ne',hsb.ne']; ring
  · unfold highC beta
    rw [hCorr]
    change -(t/2-q*Real.sqrt b*z+1)/(2*b*z) =
      q*(-(t+2)/(4*b*(q*z))-g/2-(-1/(2*Real.sqrt b)-g/2))
    calc
      _ = -(t+2)/(4*b*z)+q*(Real.sqrt b/b)/2 := by
        field_simp [hb.ne',hz.ne']; ring
      _ = _ := by rw [hratio]; field_simp [hb.ne',hq.ne',hz.ne',hsb.ne']; ring

theorem low_base_values {b z : ℝ} (hb : 0 < b) (hz : 0 < z) :
    lowA b ((0,0),z)=z/4 ∧ lowC b ((0,0),z)= -1/(b*z) := by
  constructor <;> simp [lowA,lowC,lowDen,lowRoot,lowRad] <;> field_simp [hb.ne',hz.ne']; ring

theorem high_base_values {b z : ℝ} (hb : 0 < b) (hz : 0 < z) :
    highA b ((0,0),z)= -1/(2*b*z) ∧ highC b ((0,0),z)= -1/(2*b*z) := by
  have hs : Real.sqrt (b*z^2)=Real.sqrt b*z := by
    rw [Real.sqrt_mul hb.le,Real.sqrt_sq hz.le]
  have hden : 0 < highDen b ((0,0),z) := (normalizedDomain_base hb hz).2.2.2.2
  simp [highA,highC,highCorr,highDen,highRoot,highRad,hs]

theorem lowRoot_smooth (b : ℝ) :
    ContDiffOn ℝ ∞ (lowRoot b) (normalizedDomain b) := by
  have hh : ContDiff ℝ ∞ (lowRad b) := by unfold lowRad; fun_prop
  exact hh.contDiffOn.sqrt (fun p hp => (hp.2.1).ne')

theorem highRoot_smooth (b : ℝ) :
    ContDiffOn ℝ ∞ (highRoot b) (normalizedDomain b) := by
  have hh : ContDiff ℝ ∞ (highRad b) := by unfold highRad; fun_prop
  exact hh.contDiffOn.sqrt (fun p hp => (hp.2.2.2.1).ne')

theorem lowDen_smooth (b : ℝ) :
    ContDiffOn ℝ ∞ (lowDen b) (normalizedDomain b) := by
  have hh : ContDiff ℝ ∞ (fun p : BandPoint => 1+b*p.1.1*p.2*p.1.2) := by fun_prop
  unfold lowDen
  simpa only [add_assoc] using (lowRoot_smooth b).add hh.contDiffOn

theorem highDen_smooth (b : ℝ) :
    ContDiffOn ℝ ∞ (highDen b) (normalizedDomain b) := by
  have hh : ContDiff ℝ ∞ (fun p : BandPoint => Real.sqrt b*p.2) := by fun_prop
  exact (highRoot_smooth b).add hh.contDiffOn

theorem lowA_smooth (b : ℝ) :
    ContDiffOn ℝ ∞ (lowA b) (normalizedDomain b) := by
  have hh : ContDiff ℝ ∞ (fun p : BandPoint => p.2*(1-b*p.1.2^2)) := by fun_prop
  have hd : ContDiffOn ℝ ∞ (fun p => 2*lowDen b p) (normalizedDomain b) :=
    contDiffOn_const.mul (lowDen_smooth b)
  exact hh.contDiffOn.div hd (fun p hp => mul_ne_zero two_ne_zero hp.2.2.1.ne')

theorem lowC_smooth {b : ℝ} (hb : 0 < b) :
    ContDiffOn ℝ ∞ (lowC b) (normalizedDomain b) := by
  have hq : ContDiff ℝ ∞ (fun p : BandPoint => p.1.1^2) := by fun_prop
  have hz : ContDiff ℝ ∞ (fun p : BandPoint => b*p.2) := by fun_prop
  exact (hq.contDiffOn.mul (lowA_smooth b)).sub
    ((lowRoot_smooth b).div hz.contDiffOn (fun p hp => mul_ne_zero hb.ne' hp.1.ne'))

theorem highCorr_smooth (b : ℝ) :
    ContDiffOn ℝ ∞ (highCorr b) (normalizedDomain b) := by
  have hh : ContDiff ℝ ∞ (fun p : BandPoint => p.1.1+2*b*p.2*p.1.2) := by fun_prop
  exact hh.contDiffOn.div (highDen_smooth b) (fun p hp => hp.2.2.2.2.ne')

theorem highA_smooth {b : ℝ} (hb : 0 < b) :
    ContDiffOn ℝ ∞ (highA b) (normalizedDomain b) := by
  have hz : ContDiff ℝ ∞ (fun p : BandPoint => 2*b*p.2) := by fun_prop
  exact ((highCorr_smooth b).sub contDiffOn_const).div hz.contDiffOn
    (fun p hp => mul_ne_zero (mul_ne_zero two_ne_zero hb.ne') hp.1.ne')

theorem highC_smooth {b : ℝ} (hb : 0 < b) :
    ContDiffOn ℝ ∞ (highC b) (normalizedDomain b) := by
  have hz : ContDiff ℝ ∞ (fun p : BandPoint => 2*b*p.2) := by fun_prop
  exact ((highCorr_smooth b).add contDiffOn_const).neg.div hz.contDiffOn
    (fun p hp => mul_ne_zero (mul_ne_zero two_ne_zero hb.ne') hp.1.ne')

-- Define the constructor index by cases to avoid Lean's unsafe runtime helper.
set_option genCtorIdx false in
inductive BandPart where
  | lowFirst | lowSecond | highFirst | highSecond

def BandPart.ctorIdx : BandPart → ℕ
  | .lowFirst => 0
  | .lowSecond => 1
  | .highFirst => 2
  | .highSecond => 3

deriving instance DecidableEq for BandPart

def bandCoeff (b : ℝ) (i : BandPart) : BandPoint → ℝ :=
  match i with
  | .lowFirst => lowA b
  | .lowSecond => lowC b
  | .highFirst => highA b
  | .highSecond => highC b

theorem bandCoeff_smooth {b : ℝ} (hb : 0 < b) (i : BandPart) :
    ContDiffOn ℝ ∞ (bandCoeff b i) (normalizedDomain b) := by
  cases i
  · exact lowA_smooth b
  · exact lowC_smooth hb
  · exact highA_smooth hb
  · exact highC_smooth hb

def bandDz (f : BandPoint → ℝ) (p : BandPoint) : ℝ :=
  fderiv ℝ f p ((0,0),1)

theorem bandDz_continuousOn {b : ℝ} (hb : 0 < b) (i : BandPart) :
    ContinuousOn (bandDz (bandCoeff b i)) (normalizedDomain b) :=
  ((bandCoeff_smooth hb i).continuousOn_fderiv_of_isOpen
    (normalizedDomain_open b) (by simp)).clm_apply continuousOn_const

theorem bandDz_actual {b : ℝ} (hb : 0 < b) (i : BandPart) {p : BandPoint}
    (hp : p ∈ normalizedDomain b) :
    HasDerivAt (fun z => bandCoeff b i (p.1,z)) (bandDz (bandCoeff b i) p) p.2 := by
  have hcd := (bandCoeff_smooth hb i).contDiffAt ((normalizedDomain_open b).mem_nhds hp)
  have hf := (hcd.differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun z : ℝ => (p.1,z)) ((0,0),1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact hf.comp_hasDerivAt p.2 hline

theorem bandDz_base {b z : ℝ} (hb : 0 < b) (hz : 0 < z) :
    bandDz (lowA b) ((0,0),z)=1/4 ∧
      bandDz (lowC b) ((0,0),z)=1/(b*z^2) ∧
      bandDz (highA b) ((0,0),z)=1/(2*b*z^2) ∧
      bandDz (highC b) ((0,0),z)=1/(2*b*z^2) := by
  have hmem := normalizedDomain_base hb hz
  have hv1 : (fun w => lowA b ((0,0),w)) =ᶠ[𝓝 z] (fun w => w/4) := by
    filter_upwards [Ioi_mem_nhds hz] with w hw
    exact (low_base_values hb hw).1
  have hv2 : (fun w => lowC b ((0,0),w)) =ᶠ[𝓝 z] (fun w => -1/(b*w)) := by
    filter_upwards [Ioi_mem_nhds hz] with w hw
    exact (low_base_values hb hw).2
  have hv3 : (fun w => highA b ((0,0),w)) =ᶠ[𝓝 z] (fun w => -1/(2*b*w)) := by
    filter_upwards [Ioi_mem_nhds hz] with w hw
    exact (high_base_values hb hw).1
  have hv4 : (fun w => highC b ((0,0),w)) =ᶠ[𝓝 z] (fun w => -1/(2*b*w)) := by
    filter_upwards [Ioi_mem_nhds hz] with w hw
    exact (high_base_values hb hw).2
  have hder1 : HasDerivAt (fun w : ℝ => w/4) (1/4) z := (hasDerivAt_id z).div_const 4
  have hder2 : HasDerivAt (fun w : ℝ => -1/(b*w)) (1/(b*z^2)) z := by
    have hh := ((hasDerivAt_id z).inv hz.ne').const_mul (-1/b)
    convert hh using 1
    · funext w
      simp [div_eq_mul_inv,mul_inv_rev]; ring
    · simp [div_eq_mul_inv,mul_inv_rev]; ring
  have hder3 : HasDerivAt (fun w : ℝ => -1/(2*b*w)) (1/(2*b*z^2)) z := by
    have hh := ((hasDerivAt_id z).inv hz.ne').const_mul (-1/(2*b))
    convert hh using 1
    · funext w
      simp [div_eq_mul_inv,mul_inv_rev]; ring
    · simp [div_eq_mul_inv,mul_inv_rev]; ring
  exact ⟨(bandDz_actual hb .lowFirst hmem).deriv.symm.trans (hv1.deriv_eq.trans hder1.deriv),
    (bandDz_actual hb .lowSecond hmem).deriv.symm.trans (hv2.deriv_eq.trans hder2.deriv),
    (bandDz_actual hb .highFirst hmem).deriv.symm.trans (hv3.deriv_eq.trans hder3.deriv),
    (bandDz_actual hb .highSecond hmem).deriv.symm.trans (hv4.deriv_eq.trans hder3.deriv)⟩

/-- Compact tube on which all four actual normalized z derivatives are
positive and every fixed order of normalized derivatives is bounded. -/
theorem bandCoeff_uniform_jets {b : ℝ} (hb : 1 ≤ b) :
    ∃ δ m : ℝ, 0 < δ ∧ 0 < m ∧
      (∀ p : BandPoint, p ∈ Metric.closedBall (0:ℝ×ℝ) δ ×ˢ Icc (1/2:ℝ) 2 →
        p ∈ normalizedDomain b ∧ ∀ i : BandPart, m < bandDz (bandCoeff b i) p) ∧
      ∀ i : BandPart, ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ p : BandPoint, p ∈ Metric.closedBall (0:ℝ×ℝ) δ ×ˢ Icc (1/2:ℝ) 2 →
          ‖iteratedFDeriv ℝ n (bandCoeff b i) p‖ ≤ C := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  let m := min (1/8:ℝ) (1/(16*b))
  have hm : 0 < m := lt_min (by norm_num) (by positivity)
  let V : Set BandPoint := {p | p ∈ normalizedDomain b ∧
    ∀ i : BandPart, m < bandDz (bandCoeff b i) p}
  have hO := normalizedDomain_open b
  have hV : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hd (i : BandPart) := (bandDz_continuousOn hb0 i).continuousAt (hO.mem_nhds hp.1)
    have hh (i : BandPart) : ∀ᶠ q in 𝓝 p, m < bandDz (bandCoeff b i) q :=
      (hd i).eventually (lt_mem_nhds (hp.2 i))
    filter_upwards [hO.mem_nhds hp.1,hh .lowFirst,hh .lowSecond,hh .highFirst,hh .highSecond]
      with q hq h1 h2 h3 h4
    refine ⟨hq,?_⟩
    intro i
    cases i <;> assumption
  have hbase : ({(0:ℝ×ℝ)} : Set (ℝ×ℝ)) ×ˢ Icc (1/2:ℝ) 2 ⊆ V := by
    rintro ⟨p,z⟩ ⟨hp,hz⟩
    have hp' : p=0 := Set.mem_singleton_iff.mp hp
    subst p
    have hz0 : 0 < z := by linarith only [hz.1]
    have hdz := bandDz_base hb0 hz0
    have hzsq : z^2 ≤ 4 := by nlinarith only [pow_le_pow_left₀ hz0.le hz.2 2]
    have hL : 1/(16*b) < 1/(2*b*z^2) := by
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hzsq (show 0 ≤ 2*b by positivity),hb0]
    have hL' : 1/(16*b) < 1/(b*z^2) := by
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hzsq hb0.le,hb0]
    refine ⟨normalizedDomain_base hb0 hz0,?_⟩
    intro i
    cases i
    · change m < bandDz (lowA b) ((0,0),z)
      rw [hdz.1]
      exact (min_le_left _ _).trans_lt (by norm_num)
    · change m < bandDz (lowC b) ((0,0),z)
      rw [hdz.2.1]
      exact (min_le_right _ _).trans_lt hL'
    · change m < bandDz (highA b) ((0,0),z)
      rw [hdz.2.2.1]
      exact (min_le_right _ _).trans_lt hL
    · change m < bandDz (highC b) ((0,0),z)
      rw [hdz.2.2.2]
      exact (min_le_right _ _).trans_lt hL
  obtain ⟨U,T,hU,hT,h0,hI,hUT⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_Icc hV hbase
  have h0' : (0:ℝ×ℝ) ∈ U := h0 (by simp)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0')
  let δ := ε/2
  have hδ : 0 < δ := by unfold δ; positivity
  let K := Metric.closedBall (0:ℝ×ℝ) δ ×ˢ Icc (1/2:ℝ) 2
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hKV : K ⊆ V := by
    rintro ⟨p,z⟩ ⟨hp,hz⟩
    apply hUT
    exact ⟨hball (Metric.mem_ball.mpr (by
      have hh := Metric.mem_closedBall.mp hp
      unfold δ at hh
      linarith)),hI hz⟩
  have hKD : K ⊆ normalizedDomain b := fun p hp => (hKV hp).1
  refine ⟨δ,m,hδ,hm,fun p hp => hKV hp,?_⟩
  intro i n
  let f := bandCoeff b i
  have hsmooth := bandCoeff_smooth hb0 i
  have hcont := hsmooth.continuousOn_iteratedFDerivWithin
    (m:=n) (by simp) hO.uniqueDiffOn
  have hEq (p : BandPoint) (hp : p ∈ K) :
      iteratedFDerivWithin ℝ n f (normalizedDomain b) p = iteratedFDeriv ℝ n f p :=
    iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn
      ((hsmooth.of_le (by simp)).contDiffAt (hO.mem_nhds (hKD hp))) (hKD hp)
  have hcont' : ContinuousOn (iteratedFDeriv ℝ n f) K :=
    (hcont.mono hKD).congr (fun p hp => (hEq p hp).symm)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hcont'
  exact ⟨|C|+1,by positivity,fun p hp => (hC p hp).trans (by linarith [le_abs_self C])⟩

#print axioms low_coefficients_exact
#print axioms high_coefficients_exact
#print axioms bandDz_actual
#print axioms bandDz_base
#print axioms bandCoeff_uniform_jets

end Wigner.Opposing.Tube
