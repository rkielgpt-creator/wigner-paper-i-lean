module
public import WignerOpposingSeparatedGPhaseCoreDot
public import WignerOpposingTubeBandCoefficientsDot

@[expose] public section

/-! Literal z-coefficient derivatives and uniform positive bounds
for the two intermediate/high radial Plancherel charts in §6.4–6.6. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Real Set Filter Topology

def separatedIntermediateADot (b γ z : ℝ) : ℝ :=
  (angularT b z γ-2)/(4*b*z)-γ/2

def separatedIntermediateCDot (b γ z : ℝ) : ℝ :=
  -(angularT b z γ+2)/(4*b*z)-γ/2

def separatedIntermediateDzADot (b γ z : ℝ) : ℝ :=
  (2*angularT b z γ-4-4*b*z*γ)/(4*b*z^2*angularT b z γ)

def separatedIntermediateDzCDot (b γ z : ℝ) : ℝ :=
  (2*angularT b z γ+4+4*b*z*γ)/(4*b*z^2*angularT b z γ)

def separatedIntermediateDomainDot (b : ℝ) : Set (ℝ×ℝ) :=
  {p | 0<p.2 ∧ 0<1+b*p.2^2+2*b*p.2*p.1}

theorem separatedIntermediate_coefficients_actual_dot {b γ z : ℝ} (hb : b≠0) (hz : z≠0)
    (hRad : 0≤1+b*z^2+2*b*z*γ) :
    separatedIntermediateADot b γ z=alpha b z (angularT b z γ) ∧
    separatedIntermediateCDot b γ z=beta b z (angularT b z γ) := by
  unfold separatedIntermediateADot separatedIntermediateCDot alpha beta
  rw [separated_gamma_angularT_dot hb hz hRad]
  exact ⟨rfl,rfl⟩

theorem separatedAngularT_z_derivative_dot {b γ z : ℝ}
    (hRad : 0<1+b*z^2+2*b*z*γ) :
    HasDerivAt (fun z => angularT b z γ) (4*b*(z+γ)/angularT b z γ) z := by
  have h1 := ((hasDerivAt_id z).fun_pow 2).const_mul b
  have h2 := ((hasDerivAt_id z).const_mul (2*b)).mul_const γ
  have h := (((hasDerivAt_const z 1).add h1).add h2).sqrt hRad.ne'
  convert h.const_mul 2 using 1
  · rfl
  · unfold angularT
    simp only [Pi.add_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,zero_add]
    field_simp [show Real.sqrt (1+b*z^2+2*b*z*γ)≠0 by positivity]
    ring

theorem separatedIntermediate_derivatives_dot {b γ z : ℝ} (hb : b≠0) (hz : z≠0)
    (hRad : 0<1+b*z^2+2*b*z*γ) :
    HasDerivAt (separatedIntermediateADot b γ) (separatedIntermediateDzADot b γ z) z ∧
    HasDerivAt (separatedIntermediateCDot b γ) (separatedIntermediateDzCDot b γ z) z := by
  let t := angularT b z γ
  have ht : 0<t := by unfold t angularT; positivity
  have htsq : t^2=4*(1+b*z^2+2*b*z*γ) := by
    unfold t angularT
    rw [mul_pow,Real.sq_sqrt hRad.le]
    ring
  have hT := separatedAngularT_z_derivative_dot hRad
  have hden := (hasDerivAt_id z).const_mul (4*b)
  have hden0 : 4*b*z≠0 := mul_ne_zero (mul_ne_zero (by norm_num) hb) hz
  have hA := ((hT.sub (hasDerivAt_const z 2)).div hden hden0).sub
    (hasDerivAt_const z (γ/2))
  have hC := (((hT.add (hasDerivAt_const z 2)).neg).div hden hden0).sub
    (hasDerivAt_const z (γ/2))
  constructor
  · convert hA using 1
    · rfl
    · unfold separatedIntermediateDzADot
      change (2*t-4-4*b*z*γ)/(4*b*z^2*t)=_
      simp only [Pi.sub_apply,id_eq,sub_zero,mul_one]
      change (2*t-4-4*b*z*γ)/(4*b*z^2*t) = ((4*b*(z+γ)/t)*(4*b*z)-(t-2)*(4*b))/(4*b*z)^2
      field_simp [hb,hz,ht.ne']; nlinarith only [htsq]
  · convert hC using 1
    · rfl
    · unfold separatedIntermediateDzCDot
      change (2*t+4+4*b*z*γ)/(4*b*z^2*t)=_
      simp only [Pi.add_apply,Pi.neg_apply,id_eq,add_zero,sub_zero,mul_one]
      change (2*t+4+4*b*z*γ)/(4*b*z^2*t) = ((-(4*b*(z+γ)/t))*(4*b*z)-(-(t+2))*(4*b))/(4*b*z)^2
      field_simp [hb,hz,ht.ne']; nlinarith only [htsq]

theorem separatedIntermediateDomain_open_dot (b : ℝ) :
    IsOpen (separatedIntermediateDomainDot b) := by
  have h : Continuous (fun p : ℝ×ℝ => 1+b*p.2^2+2*b*p.2*p.1) := by fun_prop
  exact (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_const h)

theorem separatedIntermediate_derivative_continuousOn_dot {b : ℝ} (hb : b≠0) :
    ContinuousOn (fun p : ℝ×ℝ => separatedIntermediateDzADot b p.1 p.2)
      (separatedIntermediateDomainDot b) ∧
    ContinuousOn (fun p : ℝ×ℝ => separatedIntermediateDzCDot b p.1 p.2)
      (separatedIntermediateDomainDot b) := by
  let O := separatedIntermediateDomainDot b
  have hT : Continuous (fun p : ℝ×ℝ => angularT b p.2 p.1) := by unfold angularT; fun_prop
  have hN₁ : Continuous (fun p : ℝ×ℝ => 2*angularT b p.2 p.1-4-4*b*p.2*p.1) :=
    ((continuous_const.mul hT).sub continuous_const).sub (by fun_prop)
  have hN₂ : Continuous (fun p : ℝ×ℝ => 2*angularT b p.2 p.1+4+4*b*p.2*p.1) :=
    ((continuous_const.mul hT).add continuous_const).add (by fun_prop)
  have hD : Continuous (fun p : ℝ×ℝ => 4*b*p.2^2*angularT b p.2 p.1) :=
    (by fun_prop : Continuous (fun p : ℝ×ℝ => 4*b*p.2^2)).mul hT
  have hD0 (p : ℝ×ℝ) (hp : p∈O) : 4*b*p.2^2*angularT b p.2 p.1≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hb) (pow_ne_zero _ hp.1.ne'))
      (by unfold angularT; have := hp.2; positivity)
  exact ⟨hN₁.continuousOn.div hD.continuousOn hD0,
    hN₂.continuousOn.div hD.continuousOn hD0⟩

theorem separatedIntermediate_base_positive_dot {b z : ℝ} (hb : 1≤b) (hz : 0<z) :
    0<separatedIntermediateDzADot b 0 z ∧ 0<separatedIntermediateDzCDot b 0 z := by
  have ht := (separatedT_lower_dot (τ₀:=z) hb hz (le_refl z) (by simp; positivity : |(0:ℝ)|≤z/4))
  have ht2 : 2<angularT b z 0 := ht.1.trans_le ht.2.1
  have hb0 : 0<b := zero_lt_one.trans_le hb
  have ht0 : 0<angularT b z 0 := by linarith
  unfold separatedIntermediateDzADot separatedIntermediateDzCDot
  refine ⟨div_pos ?_ (by positivity),div_pos ?_ (by positivity)⟩
  · simp only [mul_zero,sub_zero]
    linarith
  · simp only [mul_zero,add_zero]
    linarith

theorem separatedIntermediate_uniform_z_slopes_dot {b z₀ z₁ : ℝ}
    (hb : 1≤b) (hz₀ : 0<z₀) (hz : z₀≤z₁) :
    ∃ m δ : ℝ, 0<m ∧ 0<δ ∧
      ∀ γ z, |γ|≤δ → z∈Icc z₀ z₁ →
        m≤separatedIntermediateDzADot b γ z ∧ m≤separatedIntermediateDzCDot b γ z ∧
        HasDerivAt (separatedIntermediateADot b γ) (separatedIntermediateDzADot b γ z) z ∧
        HasDerivAt (separatedIntermediateCDot b γ) (separatedIntermediateDzCDot b γ z) z := by
  have hb0 : 0<b := zero_lt_one.trans_le hb
  let K := ({0}:Set ℝ) ×ˢ Icc z₀ z₁
  have hK : IsCompact K := isCompact_singleton.prod isCompact_Icc
  have hKne : K.Nonempty := ⟨(0,z₀),by simp [K,hz]⟩
  have hKO : K⊆separatedIntermediateDomainDot b := by
    rintro ⟨γ,z⟩ ⟨hγ,hz'⟩
    have : γ=0 := hγ
    subst γ
    have hzpos : 0<z := hz₀.trans_le hz'.1
    refine ⟨hzpos,?_⟩
    change 0<1+b*z^2+2*b*z*0
    positivity
  obtain ⟨hA,hC⟩ := separatedIntermediate_derivative_continuousOn_dot hb0.ne'
  let A (p : ℝ×ℝ) := separatedIntermediateDzADot b p.1 p.2
  let C (p : ℝ×ℝ) := separatedIntermediateDzCDot b p.1 p.2
  let f (p : ℝ×ℝ) := min (A p) (C p)
  have hf : ContinuousOn f (separatedIntermediateDomainDot b) := by
    have hAbs := continuous_abs.comp_continuousOn (hA.sub hC)
    have hc' : ContinuousOn (fun p => (A p+C p-|A p-C p|)/2) (separatedIntermediateDomainDot b) :=
      ((hA.add hC).sub hAbs).div_const 2
    apply hc'.congr
    intro q _
    change min (A q) (C q)=(A q+C q-|A q-C q|)/2
    by_cases h : A q≤C q
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · have h' : C q≤A q := le_of_not_ge h
      rw [min_eq_right h',abs_of_nonneg (sub_nonneg.mpr h')]
      ring
  obtain ⟨p,hp,hmin⟩ := hK.exists_isMinOn hKne (hf.mono hKO)
  have hp0 : p.1=0 := hp.1
  have hpz : 0<p.2 := hz₀.trans_le hp.2.1
  have hpos : 0<f p := by
    unfold f A C
    rw [hp0]
    exact lt_min (separatedIntermediate_base_positive_dot hb hpz).1
      (separatedIntermediate_base_positive_dot hb hpz).2
  let m := f p/2
  have hm : 0<m := by unfold m; positivity
  let O := {q | q∈separatedIntermediateDomainDot b ∧ m<f q}
  have hO : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    have h1 := (separatedIntermediateDomain_open_dot b).mem_nhds hq.1
    have h2 := (hf.continuousAt h1).eventually (lt_mem_nhds hq.2)
    filter_upwards [h1,h2] with a ha hb'
    exact ⟨ha,hb'⟩
  have hKO' : K⊆O := fun q hq => ⟨hKO hq,by
    have h : f p≤f q := hmin hq
    change m<f q
    unfold m
    linarith⟩
  obtain ⟨U,V,hU,hV,h0,hI,hUV⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_Icc hO hKO'
  have h0' : 0∈U := h0 (by simp)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0')
  let δ := ε/2
  have hδ : 0<δ := by unfold δ; positivity
  refine ⟨m,δ,hm,hδ,?_⟩
  intro γ z hγ hz'
  have hγ' : γ∈U := hball (Metric.mem_ball.mpr (by
    rw [dist_zero_right,Real.norm_eq_abs]
    unfold δ at hγ; linarith))
  have hpair : (γ,z)∈U ×ˢ V := ⟨hγ',hI hz'⟩
  have hh := hUV hpair
  have hdom : (γ,z)∈separatedIntermediateDomainDot b := hh.1
  have hmin' : m<min (separatedIntermediateDzADot b γ z)
      (separatedIntermediateDzCDot b γ z) := hh.2
  exact ⟨(hmin'.trans_le (min_le_left _ _)).le,(hmin'.trans_le (min_le_right _ _)).le,
    (separatedIntermediate_derivatives_dot hb0.ne' hdom.1.ne' hdom.2).1,
    (separatedIntermediate_derivatives_dot hb0.ne' hdom.1.ne' hdom.2).2⟩

/-- Exact reuse of the author's already staged high-band positive
z-slope chart, with the correct 1/q and gamma compact domain. -/
theorem separatedHigh_uniform_z_slopes_dot {b : ℝ} (hb : 1≤b) :
    ∃ δ m : ℝ, 0<δ ∧ 0<m ∧
      ∀ r γ z, (r,γ)∈Metric.closedBall (0:ℝ×ℝ) δ → z∈Icc (1/2:ℝ) 2 →
        m≤bandDz (highA b) ((r,γ),z) ∧ m≤bandDz (highC b) ((r,γ),z) ∧
        HasDerivAt (fun w => highA b ((r,γ),w)) (bandDz (highA b) ((r,γ),z)) z ∧
        HasDerivAt (fun w => highC b ((r,γ),w)) (bandDz (highC b) ((r,γ),z)) z := by
  obtain ⟨δ,m,hδ,hm,h,_⟩ := bandCoeff_uniform_jets hb
  refine ⟨δ,m,hδ,hm,?_⟩
  intro r γ z hr hz
  obtain ⟨hp,hP⟩ := h ((r,γ),z) ⟨hr,hz⟩
  have ha := bandDz_actual (zero_lt_one.trans_le hb) .highFirst hp
  have hc := bandDz_actual (zero_lt_one.trans_le hb) .highSecond hp
  exact ⟨(hP .highFirst).le,(hP .highSecond).le,ha,hc⟩

#print axioms separatedIntermediate_coefficients_actual_dot
#print axioms separatedAngularT_z_derivative_dot
#print axioms separatedIntermediate_derivatives_dot
#print axioms separatedIntermediateDomain_open_dot
#print axioms separatedIntermediate_derivative_continuousOn_dot
#print axioms separatedIntermediate_base_positive_dot
#print axioms separatedIntermediate_uniform_z_slopes_dot
#print axioms separatedHigh_uniform_z_slopes_dot

end Wigner.Opposing.Tube
