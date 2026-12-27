module
public import WignerOpposingTubeBandCoefficientsDot
public import Mathlib.Analysis.Calculus.Deriv.Add
@[expose] public section

/-! Actual intermediate and high temporal data on enlarged positive
compact z collars. The rationalized author's highA/highC extend
through 1/q=0 and have strictly positive z slopes throughout the
signed small-detuning chart, not just at the base point. At h=1 the
same derivatives are the intermediate ones after a z-independent
phase constant; the exact physical identities are preserved. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set Real Filter Topology
open scoped ContDiff

def tubeBandL (b:ℝ) (p:BandPoint):ℝ:=p.1.1+b*p.2*p.1.2

theorem tube_band_domain_exact {b h g z:ℝ} (hb:0<b) (hz:0<z)
    (hg:0<1-b*g^2):
    ((h,g),z)∈normalizedDomain b := by
  have hlowEq: lowRad b ((h,g),z)=(1+b*h*z*g)^2+b*h^2*z^2*(1-b*g^2):=by
    unfold lowRad
    ring
  have hhighEq: highRad b ((h,g),z)=(h+b*z*g)^2+b*z^2*(1-b*g^2):=by
    unfold highRad
    ring
  have hHR:0<highRad b ((h,g),z):=by
    rw [hhighEq]
    positivity
  have hHD:0<highDen b ((h,g),z):=by
    unfold highDen highRoot
    positivity
  have hLR:0<lowRad b ((h,g),z):=by
    by_cases hh:h=0
    · simp [lowRad,hh]
    · rw [hlowEq]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
  have hLD:0<lowDen b ((h,g),z):=by
    by_cases hh:h=0
    · simp [lowDen,lowRoot,lowRad,hh]
    · have hsq:(1+b*h*z*g)^2<lowRad b ((h,g),z):=by
        rw [hlowEq]
        exact lt_add_of_pos_right _ (by positivity)
      have hroot:0<lowRoot b ((h,g),z):=Real.sqrt_pos.2 hLR
      have hroot2:lowRoot b ((h,g),z)^2=lowRad b ((h,g),z):=Real.sq_sqrt hLR.le
      have hpos:-(1+b*h*z*g)<lowRoot b ((h,g),z):=by
        by_contra! hf
        have hh0:0≤-(1+b*h*z*g):=hroot.le.trans hf
        have hh1:=pow_le_pow_left₀ hroot.le hf 2
        nlinarith only [hroot2,hsq,hh1]
      unfold lowDen
      linarith
  exact ⟨hz,hLR,hLD,hHR,hHD⟩

theorem tube_band_root_strict {b h g z:ℝ} (hb:0<b) (hz:0<z)
    (hg:0<1-b*g^2):
    let S:=highRoot b ((h,g),z)
    let L:=tubeBandL b ((h,g),z)
    0<S ∧ 0<S-L ∧ 0<S+L := by
  intro S L
  have hp:=tube_band_domain_exact (h:=h) hb hz hg
  have hS:0<S:=Real.sqrt_pos.2 hp.2.2.2.1
  have hs:S^2=highRad b ((h,g),z):=Real.sq_sqrt hp.2.2.2.1.le
  have ht:S^2-L^2=b*z^2*(1-b*g^2):=by
    rw [hs]
    change highRad b ((h,g),z)-(h+b*z*g)^2=b*z^2*(1-b*g^2)
    unfold highRad
    ring
  have hp0:0<S^2-L^2:=by rw [ht];positivity
  have hLt:L<S:=by
    by_contra! hf
    nlinarith only [pow_le_pow_left₀ hS.le hf 2,hp0]
  have hGt:-S<L:=by
    by_contra! hf
    have hh:S≤-L:=by linarith
    nlinarith only [pow_le_pow_left₀ hS.le hh 2,hp0]
  exact ⟨hS,sub_pos.mpr hLt,by linarith⟩

theorem tube_highCorr_rational {b h g z:ℝ} (hb:0<b) (hz:0<z)
    (hg:0<1-b*g^2) (hh:h≠0):
    highCorr b ((h,g),z)=
      (highRoot b ((h,g),z)-Real.sqrt b*z)/h := by
  have hp:=tube_band_domain_exact (h:=h) hb hz hg
  have hs:highRoot b ((h,g),z)^2=highRad b ((h,g),z):=Real.sq_sqrt hp.2.2.2.1.le
  have hsb:(Real.sqrt b)^2=b:=Real.sq_sqrt hb.le
  unfold highCorr highDen
  change (h+2*b*z*g)/(highRoot b ((h,g),z)+Real.sqrt b*z)=_
  apply (div_eq_div_iff hp.2.2.2.2.ne' hh).mpr
  calc
    _ = highRad b ((h,g),z)-b*z^2:=by unfold highRad;ring
    _ = _ :=by
      change highRad b ((h,g),z)-b*z^2=
        (highRoot b ((h,g),z)-Real.sqrt b*z)*(highRoot b ((h,g),z)+Real.sqrt b*z)
      calc
        _ = highRoot b ((h,g),z)^2-(Real.sqrt b*z)^2 := by rw [hs,mul_pow,hsb]
        _ = _ := by ring

theorem tube_highRoot_derivative {b h g z:ℝ} (hb:0<b) (hz:0<z)
    (hg:0<1-b*g^2):
    HasDerivAt (fun w=>highRoot b ((h,g),w))
      ((b*z+b*h*g)/highRoot b ((h,g),z)) z := by
  have hp:=tube_band_domain_exact (h:=h) hb hz hg
  have hd:HasDerivAt (fun w:ℝ=>b*w^2+2*b*h*w*g+h^2)
      (2*b*z+2*b*h*g) z:=by
    have h1 : HasDerivAt (fun w:ℝ => b*w^2) (b*(2*z)) z := by
      simpa using HasDerivAt.const_mul b (HasDerivAt.pow (hasDerivAt_id z) 2)
    have h2 : HasDerivAt (fun w:ℝ => 2*b*h*w*g) (2*b*h*g) z := by
      simpa using HasDerivAt.mul_const (HasDerivAt.const_mul (2*b*h) (hasDerivAt_id z)) g
    have h3 := HasDerivAt.add (HasDerivAt.add h1 h2) (hasDerivAt_const z (h^2))
    convert h3 using 1
    ring
  have hs:=hd.sqrt hp.2.2.2.1.ne'
  convert hs using 1
  · ext w
    rfl
  · have hh:0<highRoot b ((h,g),z):=Real.sqrt_pos.2 hp.2.2.2.1
    change (b*z+b*h*g)/highRoot b ((h,g),z)=(2*b*z+2*b*h*g)/(2*highRoot b ((h,g),z))
    field_simp [hh.ne']

/-- Exact positive derivative formulas for all nonzero h. In the
physical high chart h=1/q>0, while h=1 gives the intermediate chart. -/
theorem tube_high_z_derivatives {b h g z:ℝ} (hb:0<b) (hz:0<z)
    (hg:0<1-b*g^2) (hh:h≠0):
    let p:BandPoint:=((h,g),z)
    let S:=highRoot b p
    let L:=tubeBandL b p
    bandDz (highA b) p=(S-L)/(2*b*z^2*S) ∧
      bandDz (highC b) p=(S+L)/(2*b*z^2*S) := by
  intro p S L
  have hP:=tube_band_domain_exact (h:=h) hb hz hg
  have hS:0<S:=(tube_band_root_strict (h:=h) hb hz hg).1
  have hSsq:S^2=highRad b p:=Real.sq_sqrt hP.2.2.2.1.le
  let d:ℝ:=(b*z+b*h*g)/S
  have hder:HasDerivAt (fun w=>highRoot b ((h,g),w)) d z:=tube_highRoot_derivative hb hz hg
  have hA0:HasDerivAt
      (fun w=>(highRoot b ((h,g),w)-h)/w/(2*b*h)-Real.sqrt b/(2*b*h))
      (((d*z-(S-h))/z^2)/(2*b*h)) z:=by
    have hNum : HasDerivAt (fun w => highRoot b ((h,g),w)-h) d z := by
      exact (hasDerivAt_sub_const_iff h).mpr hder
    have hDiv := HasDerivAt.fun_div hNum (hasDerivAt_id z) hz.ne'
    have hScale := HasDerivAt.div_const hDiv (2*b*h)
    have hFinal := (hasDerivAt_sub_const_iff (Real.sqrt b/(2*b*h))).mpr hScale
    simpa only [id_eq,mul_one,S,p] using hFinal
  have hC0:HasDerivAt
      (fun w=>-(highRoot b ((h,g),w)+h)/w/(2*b*h)+Real.sqrt b/(2*b*h))
      (((-d*z+(S+h))/z^2)/(2*b*h)) z:=by
    have hSum : HasDerivAt (fun w => highRoot b ((h,g),w)+h) d z := by
      exact (hasDerivAt_add_const_iff h).mpr hder
    have hNum : HasDerivAt (fun w => -(highRoot b ((h,g),w)+h)) (-d) z :=
      HasDerivAt.neg hSum
    have hDiv := HasDerivAt.fun_div hNum (hasDerivAt_id z) hz.ne'
    have hScale := HasDerivAt.div_const hDiv (2*b*h)
    have hFinal := (hasDerivAt_add_const_iff (Real.sqrt b/(2*b*h))).mpr hScale
    simpa only [id_eq,mul_one,sub_neg_eq_add,S,p] using hFinal
  have eA:(fun w=> (highRoot b ((h,g),w)-h)/w/(2*b*h)-Real.sqrt b/(2*b*h)) =ᶠ[𝓝 z]
      (fun w=>highA b ((h,g),w)):=by
    filter_upwards [Ioi_mem_nhds hz] with w hw
    unfold highA
    rw [tube_highCorr_rational hb hw hg hh]
    field_simp [hb.ne',hw.ne',hh] <;> ring
  have eC:(fun w=> -(highRoot b ((h,g),w)+h)/w/(2*b*h)+Real.sqrt b/(2*b*h)) =ᶠ[𝓝 z]
      (fun w=>highC b ((h,g),w)):=by
    filter_upwards [Ioi_mem_nhds hz] with w hw
    unfold highC
    rw [tube_highCorr_rational hb hw hg hh]
    field_simp [hb.ne',hw.ne',hh] <;> ring
  have enA:d*z-(S-h)=h*(S-L)/S:=by
    unfold d L tubeBandL p
    field_simp [hS.ne'] 
    nlinarith only [hSsq,show highRad b ((h,g),z)=b*z^2+2*b*h*z*g+h^2 by rfl]
  have enC:-d*z+(S+h)=h*(S+L)/S:=by
    unfold d L tubeBandL p
    field_simp [hS.ne']
    nlinarith only [hSsq,show highRad b ((h,g),z)=b*z^2+2*b*h*z*g+h^2 by rfl]
  have hActA:=hA0.congr_of_eventuallyEq eA.symm
  have hActC:=hC0.congr_of_eventuallyEq eC.symm
  have hbA:HasDerivAt (fun w=>highA b ((h,g),w)) (bandDz (highA b) p) z:=
    bandDz_actual hb .highFirst hP
  have hbC:HasDerivAt (fun w=>highC b ((h,g),w)) (bandDz (highC b) p) z:=
    bandDz_actual hb .highSecond hP
  rw [hbA.unique hActA,hbC.unique hActC,enA,enC]
  constructor <;> field_simp [hb.ne',hz.ne',hh,hS.ne'] <;> ring

/-- The h=0 extension also has genuinely positive slopes for every
small signed detuning, not just g=0. -/
theorem tube_high_z_positive_zero {b g z:ℝ} (hb:0<b) (hz:0<z)
    (hg:0<1-b*g^2):
    0<bandDz (highA b) ((0,g),z) ∧ 0<bandDz (highC b) ((0,g),z) := by
  have hP:=tube_band_domain_exact (h:=0) hb hz hg
  have hs:0<Real.sqrt b:=Real.sqrt_pos.2 hb
  have hs2:(Real.sqrt b)^2=b:=Real.sq_sqrt hb.le
  have hGsq:(Real.sqrt b*g)^2=b*g^2:=by rw [mul_pow,hs2]
  have hGm:-1<Real.sqrt b*g:=by
    by_contra! hh
    have hq:1≤-(Real.sqrt b*g):=by linarith
    nlinarith only [pow_le_pow_left₀ (show (0:ℝ)≤1 by norm_num) hq 2,hGsq,hg]
  have hGp:Real.sqrt b*g<1:=by
    by_contra! hh
    nlinarith only [pow_le_pow_left₀ (show (0:ℝ)≤1 by norm_num) hh 2,hGsq,hg]
  have hCorr(w:ℝ)(hw:0<w):highCorr b ((0,g),w)=Real.sqrt b*g:=by
    have hr:highRoot b ((0,g),w)=Real.sqrt b*w:=by
      change Real.sqrt (b*w^2+2*b*0*w*g+0^2)=Real.sqrt b*w
      rw [show b*w^2+2*b*0*w*g+0^2=b*w^2 by ring,Real.sqrt_mul hb.le,Real.sqrt_sq hw.le]
    unfold highCorr highDen
    rw [hr]
    change (0+2*b*w*g)/(Real.sqrt b*w+Real.sqrt b*w)=_
    apply (div_eq_iff (by positivity)).mpr
    linear_combination (norm:=ring) (-2*w*g)*hs2
  have eA:(fun w=>(Real.sqrt b*g-1)/(2*b)*w⁻¹)=ᶠ[𝓝 z]
      (fun w=>highA b ((0,g),w)):=by
    filter_upwards [Ioi_mem_nhds hz] with w hw
    unfold highA
    rw [hCorr w hw]
    field_simp [hb.ne',hw.ne']
  have eC:(fun w=>-(Real.sqrt b*g+1)/(2*b)*w⁻¹)=ᶠ[𝓝 z]
      (fun w=>highC b ((0,g),w)):=by
    filter_upwards [Ioi_mem_nhds hz] with w hw
    unfold highC
    rw [hCorr w hw]
    field_simp [hb.ne',hw.ne']
  have ha:=(((hasDerivAt_id z).inv hz.ne').const_mul ((Real.sqrt b*g-1)/(2*b))).congr_of_eventuallyEq eA.symm
  have hc:=(((hasDerivAt_id z).inv hz.ne').const_mul (-(Real.sqrt b*g+1)/(2*b))).congr_of_eventuallyEq eC.symm
  have hbA:HasDerivAt (fun w=>highA b ((0,g),w)) (bandDz (highA b) ((0,g),z)) z:=
    bandDz_actual hb .highFirst hP
  have hbC:HasDerivAt (fun w=>highC b ((0,g),w)) (bandDz (highC b) ((0,g),z)) z:=
    bandDz_actual hb .highSecond hP
  rw [hbA.unique ha,hbC.unique hc]
  have hneg:-(1:ℝ)/z^2<0:=div_neg_of_neg_of_pos (by norm_num) (by positivity)
  constructor
  · exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (sub_neg.mpr hGp) (by positivity)) hneg
  · exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos (by linarith)) (by positivity)) hneg

theorem tube_high_z_positive {b h g z:ℝ} (hb:0<b) (hz:0<z)
    (hg:0<1-b*g^2):
    0<bandDz (highA b) ((h,g),z) ∧ 0<bandDz (highC b) ((h,g),z):=by
  by_cases hh:h=0
  · subst h
    exact tube_high_z_positive_zero hb hz hg
  · obtain ⟨ha,hc⟩:=tube_high_z_derivatives hb hz hg hh
    obtain ⟨hs,hminus,hplus⟩:=tube_band_root_strict (h:=h) hb hz hg
    rw [ha,hc]
    exact ⟨div_pos hminus (by positivity),div_pos hplus (by positivity)⟩

/-- Same compact uniform estimates on any positive enlarged z collar
and the entire bounded high inverse-scale range, including h=1.
The constants are common to both slopes and all individual fixed jet
orders, with no dependence on a varying q, detuning, or angular degree. -/
theorem tube_high_collar_uniform {b δ l r:ℝ} (hb:0<b) (hδ:0≤δ)
    (hsmall:b*δ^2<1) (hl:0<l) (hlr:l≤r):
    let K: Set BandPoint:=(Icc 0 1×ˢ Icc (-δ) δ)×ˢ Icc l r
    ∃ m:ℝ,0<m ∧
      (∀ p∈K,p∈normalizedDomain b ∧ m<bandDz (highA b) p ∧ m<bandDz (highC b) p) ∧
      ∀ n:ℕ,∃ C:ℝ,0<C ∧∀ p∈K,
        ‖iteratedFDeriv ℝ n (highA b) p‖≤C ∧ ‖iteratedFDeriv ℝ n (highC b) p‖≤C := by
  intro K
  have hK:IsCompact K:=(isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have h0:((0,0),l)∈K:=by refine ⟨⟨⟨le_rfl,by norm_num⟩,⟨by linarith,hδ⟩⟩,⟨le_rfl,hlr⟩⟩
  have hguards(p:BandPoint)(hp:p∈K):0<p.2 ∧ 0<1-b*p.1.2^2:=by
    have hg0:|p.1.2|≤δ:=abs_le.mpr hp.1.2
    have hgs:p.1.2^2≤δ^2:=by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hg0 2
    exact ⟨hl.trans_le hp.2.1,by nlinarith only [mul_le_mul_of_nonneg_left hgs hb.le,hsmall]⟩
  have hD:K⊆normalizedDomain b:=by
    rintro ⟨⟨h,g⟩,z⟩ hp
    exact tube_band_domain_exact hb (hguards _ hp).1 (hguards _ hp).2
  have hpos(p:BandPoint)(hp:p∈K):
      0<bandDz (highA b) p ∧ 0<bandDz (highC b) p:=by
    rcases p with ⟨⟨h,g⟩,z⟩
    exact tube_high_z_positive hb (hguards _ hp).1 (hguards _ hp).2
  obtain ⟨x,hx,hminA⟩:=hK.exists_isMinOn ⟨_,h0⟩
    ((bandDz_continuousOn hb .highFirst).mono hD)
  obtain ⟨y,hy,hminC⟩:=hK.exists_isMinOn ⟨_,h0⟩
    ((bandDz_continuousOn hb .highSecond).mono hD)
  let m:=min (bandDz (highA b) x) (bandDz (highC b) y)/2
  have hm:0<m:=by unfold m; exact half_pos (lt_min (hpos x hx).1 (hpos y hy).2)
  refine ⟨m,hm,?_,?_⟩
  · intro p hp
    refine ⟨hD hp,?_,?_⟩
    · exact (show m<bandDz (highA b) x by unfold m; linarith [min_le_left (bandDz (highA b) x) (bandDz (highC b) y),(hpos x hx).1]).trans_le (hminA hp)
    · exact (show m<bandDz (highC b) y by unfold m; linarith [min_le_right (bandDz (highA b) x) (bandDz (highC b) y),(hpos y hy).2]).trans_le (hminC hp)
  · intro n
    have hJ(f:BandPoint→ℝ)(hf:ContDiffOn ℝ ∞ f (normalizedDomain b)):
        ContinuousOn (iteratedFDeriv ℝ n f) K:=by
      have hO:=normalizedDomain_open b
      have hcont:=hf.continuousOn_iteratedFDerivWithin (m:=n) (by simp) hO.uniqueDiffOn
      exact (hcont.mono hD).congr (fun p hp=>(iteratedFDerivWithin_eq_iteratedFDeriv
        hO.uniqueDiffOn ((hf.of_le (by simp)).contDiffAt (hO.mem_nhds (hD hp))) (hD hp)).symm)
    obtain ⟨A,hA⟩:=hK.exists_bound_of_continuousOn (hJ _ (highA_smooth hb))
    obtain ⟨C,hC⟩:=hK.exists_bound_of_continuousOn (hJ _ (highC_smooth hb))
    exact ⟨|A|+|C|+1,by positivity,fun p hp=>⟨(hA p hp).trans (by linarith [le_abs_self A,abs_nonneg C]),
      (hC p hp).trans (by linarith [le_abs_self C,abs_nonneg A])⟩⟩

def tubeMidA (b:ℝ) (g z:ℝ):ℝ:=highA b ((1,g),z)+(1/(2*Real.sqrt b)-g/2)
def tubeMidC (b:ℝ) (g z:ℝ):ℝ:=highC b ((1,g),z)+(-1/(2*Real.sqrt b)-g/2)

theorem tube_mid_coefficients_exact {b z t:ℝ} (hb:0<b) (hz:0<z) (ht:0<t)
    (hg:0<1-b*(gamma b z t)^2):
    tubeMidA b (gamma b z t) z=alpha b z t ∧
      tubeMidC b (gamma b z t) z=beta b z t:=by
  have hP:=tube_band_domain_exact (h:=1) hb hz hg
  obtain ⟨ha,hc⟩:=high_coefficients_exact hb (q:=1) (by norm_num) hz ht (by simpa using hP)
  simp only [one_mul,one_div,inv_one] at ha hc
  unfold tubeMidA tubeMidC
  rw [ha,hc]
  constructor <;> ring

#print axioms tube_band_domain_exact
#print axioms tube_band_root_strict
#print axioms tube_highCorr_rational
#print axioms tube_highRoot_derivative
#print axioms tube_high_z_derivatives
#print axioms tube_high_z_positive_zero
#print axioms tube_high_z_positive
#print axioms tube_high_collar_uniform
#print axioms tube_mid_coefficients_exact
end Wigner.Opposing.Tube
