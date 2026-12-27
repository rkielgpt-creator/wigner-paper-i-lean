module
public import WignerOpposingSeparatedDirectRowsDot

@[expose] public section

/-! Compact physical parameter guard, including the inverse scale
σ→0. The analytic extension includes negative σ down to -1/4;
the actual physical chart still has σ=1/R>0. A fixed smooth cutoff
is one on the retained compact core, so it does not alter the
original inner/outer cutoffs. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Real Complex Set Metric
open scoped ContDiff Topology

def separatedStrictParameterGuardDot (M b z₀ g₀ : ℝ) : Set SeparatedAmplitudeChartDot :=
  ball 0 M ∩
    {p | z₀<p 4 ∧ -(1/4:ℝ)<p 2 ∧ g₀ < |p 6| ∧ |p 1*p 3|<p 4*g₀ ∧
      |p 0*(p 5*p 6)|<p 4/(4*b) ∧ |b*p 0*p 4*(p 5*p 6)|<1/4}

theorem separatedStrictParameterGuard_open_dot (M b z₀ g₀ : ℝ) :
    IsOpen (separatedStrictParameterGuardDot M b z₀ g₀) := by
  have h4 : Continuous (fun p : SeparatedAmplitudeChartDot=>p 4) := by fun_prop
  have h2 : Continuous (fun p : SeparatedAmplitudeChartDot=>p 2) := by fun_prop
  have h6 : Continuous (fun p : SeparatedAmplitudeChartDot=>|p 6|) := by fun_prop
  have h13 : Continuous (fun p : SeparatedAmplitudeChartDot=>|p 1*p 3|) := by fun_prop
  have hz : Continuous (fun p : SeparatedAmplitudeChartDot=>p 4*g₀) := by fun_prop
  have h056 : Continuous (fun p : SeparatedAmplitudeChartDot=>|p 0*(p 5*p 6)|) := by fun_prop
  have hz' : Continuous (fun p : SeparatedAmplitudeChartDot=>p 4/(4*b)) := by fun_prop
  have h0456 : Continuous (fun p : SeparatedAmplitudeChartDot=>|b*p 0*p 4*(p 5*p 6)|) := by fun_prop
  exact isOpen_ball.inter ((isOpen_lt continuous_const h4).inter ((isOpen_lt continuous_const h2).inter
    ((isOpen_lt continuous_const h6).inter ((isOpen_lt h13 hz).inter ((isOpen_lt h056 hz').inter
      (isOpen_lt h0456 continuous_const))))))

theorem separatedStrictParameterGuard_subset_dot (M b z₀ g₀ : ℝ) :
    separatedStrictParameterGuardDot M b z₀ g₀⊆separatedParameterOnlyGuardDot M b z₀ g₀ := by
  rintro p ⟨hb,h1,h2,h3,h4,h5,h6⟩
  exact ⟨ball_subset_closedBall hb,h1.le,h2.le,h3.le,h4.le,h5.le,h6.le⟩

def separatedPhysicalParameterCoreDot (M₀ b z₀ g₀ : ℝ) : Set SeparatedAmplitudeChartDot :=
  closedBall 0 M₀ ∩ {p | 2*z₀≤p 4 ∧ 0≤p 2 ∧ 2*g₀≤|p 6| ∧
    |p 1*p 3|≤p 4*g₀/2 ∧ |p 0*(p 5*p 6)|≤p 4/(8*b) ∧
    |b*p 0*p 4*(p 5*p 6)|≤1/8}

theorem separatedPhysicalParameterCore_compact_dot (M₀ b z₀ g₀ : ℝ) :
    IsCompact (separatedPhysicalParameterCoreDot M₀ b z₀ g₀) := by
  have h4 : Continuous (fun p : SeparatedAmplitudeChartDot=>p 4) := by fun_prop
  have h2 : Continuous (fun p : SeparatedAmplitudeChartDot=>p 2) := by fun_prop
  have h6 : Continuous (fun p : SeparatedAmplitudeChartDot=>|p 6|) := by fun_prop
  have h13 : Continuous (fun p : SeparatedAmplitudeChartDot=>|p 1*p 3|) := by fun_prop
  have hz : Continuous (fun p : SeparatedAmplitudeChartDot=>p 4*g₀/2) := by fun_prop
  have h056 : Continuous (fun p : SeparatedAmplitudeChartDot=>|p 0*(p 5*p 6)|) := by fun_prop
  have hz' : Continuous (fun p : SeparatedAmplitudeChartDot=>p 4/(8*b)) := by fun_prop
  have h0456 : Continuous (fun p : SeparatedAmplitudeChartDot=>|b*p 0*p 4*(p 5*p 6)|) := by fun_prop
  exact (isCompact_closedBall _ _).inter_right
    ((isClosed_le continuous_const h4).inter ((isClosed_le continuous_const h2).inter
    ((isClosed_le continuous_const h6).inter ((isClosed_le h13 hz).inter
      ((isClosed_le h056 hz').inter (isClosed_le h0456 continuous_const))))))

theorem separatedPhysicalParameterCore_subset_dot {M₀ M b z₀ g₀ : ℝ}
    (hM : M₀<M) (hb : 0<b) (hz : 0<z₀) (hg : 0<g₀) :
    separatedPhysicalParameterCoreDot M₀ b z₀ g₀⊆separatedStrictParameterGuardDot M b z₀ g₀ := by
  rintro p ⟨hp,h1,h2,h3,h4,h5,h6⟩
  have hz' : 0<p 4 := by linarith
  have h4' : 0<p 4*g₀ := by positivity
  have h5' : p 4/(8*b)<p 4/(4*b) := by
    exact div_lt_div_of_pos_left hz' (by positivity) (by linarith)
  exact ⟨closedBall_subset_ball hM hp,by linarith,by linarith,by linarith,
    by linarith,h5.trans_lt h5',by linarith⟩

/-- A globally smooth compact cutoff that is identically one on
the whole physical compact parameter core. The enlarged guard is
open even around the σ=0 limit. -/
theorem separatedParameterCutoff_exists_dot {M₀ M b z₀ g₀ : ℝ}
    (hM : M₀<M) (hb : 0<b) (hz : 0<z₀) (hg : 0<g₀) :
    ∃ χ : SeparatedAmplitudeChartDot→ℝ, ContDiff ℝ ∞ χ ∧
      (∀ p,0≤χ p ∧ χ p≤1) ∧
      (∀ p∈separatedPhysicalParameterCoreDot M₀ b z₀ g₀,χ p=1) ∧
      (∀ p∉separatedParameterOnlyGuardDot M b z₀ g₀,χ p=0) := by
  let K := separatedPhysicalParameterCoreDot M₀ b z₀ g₀
  let O := separatedStrictParameterGuardDot M b z₀ g₀
  have hK := separatedPhysicalParameterCore_compact_dot M₀ b z₀ g₀
  have hO := separatedStrictParameterGuard_open_dot M b z₀ g₀
  have hKO := separatedPhysicalParameterCore_subset_dot hM hb hz hg
  rcases eq_empty_or_nonempty K with hEmpty|hne
  · refine ⟨0,contDiff_const,by simp,?_,by simp⟩
    intro p hp
    change p ∈ K at hp
    rw [hEmpty] at hp
    simp at hp
  obtain ⟨a,haS,ha,hav⟩ := hO.exists_contDiff_support_eq (n:=⊤)
  obtain ⟨p,hp,hmin⟩ := hK.exists_isMinOn hne ha.continuous.continuousOn
  have hpos : 0<a p := by
    have hne' : a p≠0 := by
      have h := hKO hp
      rw [←haS] at h
      exact h
    exact lt_of_le_of_ne (hav (mem_range_self p)).1 hne'.symm
  let c := a p/4
  have hc : 0<c := by unfold c; positivity
  let χ (x : SeparatedAmplitudeChartDot) := smoothTransition ((a x-c)/c)
  refine ⟨χ,smoothTransition.contDiff.comp ((ha.sub contDiff_const).div_const _),
    fun _=>⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩,?_,?_⟩
  · intro x hx
    apply smoothTransition.one_of_one_le
    apply (le_div_iff₀ hc).2
    have h : a p≤a x := hmin hx
    unfold c at *
    linarith
  · intro x hx
    have hx' : x∉O := fun h=>hx (separatedStrictParameterGuard_subset_dot M b z₀ g₀ h)
    have ha0 : a x=0 := by
      by_contra h
      apply hx'
      change x ∈ separatedStrictParameterGuardDot M b z₀ g₀
      rw [←haS]
      exact h
    exact smoothTransition.zero_of_nonpos (by rw [ha0]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le)

/-- Normalized detuning factor has a uniform fixed-g bound, using
the literal positive square-root denominator, independent of q. -/
theorem separatedDetuningFactor_abs_bound_dot {b : ℝ} (hb : 0<b)
    (p : SeparatedAmplitudeChartDot) (hz : 0<p 4) :
    |separatedDetuningFactorDot b p|≤4*Real.sqrt b*|p 6| := by
  let D := highRoot b (separatedBandPointDot p)+Real.sqrt ((p 0)^2+b*(p 4)^2)
  have hD : Real.sqrt b*p 4≤D := by
    have hh : Real.sqrt (b*(p 4)^2)≤Real.sqrt ((p 0)^2+b*(p 4)^2) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p 0)])
    rw [Real.sqrt_mul hb.le,Real.sqrt_sq hz.le] at hh
    exact hh.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have hD0 : 0<D := (by positivity : 0<Real.sqrt b*p 4).trans_le hD
  unfold separatedDetuningFactorDot
  change |4*b*p 4*p 6/D|≤_
  rw [abs_div,abs_of_pos hD0,abs_mul,abs_of_nonneg (by positivity : 0≤4*b*p 4)]
  apply (div_le_iff₀ hD0).2
  have h := mul_le_mul_of_nonneg_left hD (by positivity : 0≤4*Real.sqrt b*|p 6|)
  rw [show 4*Real.sqrt b*|p 6| * (Real.sqrt b*p 4)=4*b*p 4*|p 6| by
    calc
      _ = 4*(Real.sqrt b)^2*p 4*|p 6| := by ring
      _ = _ := by rw [Real.sq_sqrt hb.le]] at h
  exact h

/-- The actual nonzero inner detuning cutoff forces k=σ/η into a
fixed compact interval. This is the crucial parameter bound; μ≥1
alone would not bound k in the high band. -/
theorem separatedRetained_k_bound_dot {b L : ℝ} (hb : 0<b) (hL : 0<L)
    (ζ : ℝ→ℝ) (hζ : ∀ x,|x|≤1 → ζ x=1)
    (p : SeparatedAmplitudeChartDot) (hz : 0<p 4) (hk : 0<p 3)
    (hRet : 1-ζ (separatedDetuningFactorDot b p/(L*p 3))≠0) :
    p 3<4*Real.sqrt b*|p 6| / L := by
  have hD : 1 < |separatedDetuningFactorDot b p/(L*p 3)| := by
    by_contra h
    apply hRet
    rw [hζ _ (le_of_not_gt h),sub_self]
  rw [abs_div,abs_of_pos (mul_pos hL hk)] at hD
  have h' := (lt_div_iff₀ (mul_pos hL hk)).mp hD
  apply (lt_div_iff₀ hL).2
  rw [mul_comm]
  have hh : L*p 3 < |separatedDetuningFactorDot b p| := by simpa only [one_mul] using h'
  exact hh.trans_le (separatedDetuningFactor_abs_bound_dot hb p hz)

/-- Literal physical retained chart belongs to the fixed compact
core. The nonzero inner plateau supplies k's bound; q²≤R supplies
the high chart ν=q/R bound. All remaining restrictions are explicit
choices of the fixed cutoffs. Signed roots are allowed throughout. -/
theorem separatedRetained_physical_core_dot
    {b L M₀ z₀ g₀ q R η z g X Y θ U₀ G₀ W₀ : ℝ}
    (hb : 0<b) (hL : 0<L) (hz₀ : 0<z₀) (hg₀ : 0<g₀)
    (hq : 1≤q) (hR : 1≤R) (hqR : q^2≤R) (hη : 0<η) (hη1 : η≤1)
    (hz : 2*z₀≤z) (hzU : z≤U₀) (hg : 2*g₀≤|g|) (hgG : |g|≤G₀)
    (hX : |X|≤W₀) (hY : |Y|≤W₀) (hθ : |θ|≤2*Real.pi)
    (hM1 : 1≤M₀) (hMU : U₀≤M₀) (hMG : G₀≤M₀) (hMW : W₀≤M₀)
    (hMθ : 2*Real.pi≤M₀) (hML : 4*Real.sqrt b*G₀/L≤M₀)
    (hSmallK : 4*Real.sqrt b*G₀/L≤z₀*g₀)
    (hSmallγ : η*G₀≤z₀/(4*b)) (hSmallγ' : b*U₀*(η*G₀)≤1/8)
    (ζ : ℝ→ℝ) (hζ : ∀ x,|x|≤1 → ζ x=1)
    (hRet : let p := separatedPhysicalChartPointDot (1/q) (1/(R*q)) (1/R) ((1/R)/η) z η g (q/R) X Y θ
      1-ζ (separatedDetuningFactorDot b p/(L*p 3))≠0) :
    separatedPhysicalChartPointDot (1/q) (1/(R*q)) (1/R) ((1/R)/η) z η g (q/R) X Y θ∈
      separatedPhysicalParameterCoreDot M₀ b z₀ g₀ := by
  let p := separatedPhysicalChartPointDot (1/q) (1/(R*q)) (1/R) ((1/R)/η) z η g (q/R) X Y θ
  have hq0 : 0<q := zero_lt_one.trans_le hq
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have hzp : 0<z := by linarith
  have hk : 0<p 3 := by change 0<(1/R)/η; positivity
  have hk' := separatedRetained_k_bound_dot hb hL ζ hζ p hzp hk hRet
  have hkmax : p 3≤4*Real.sqrt b*G₀/L :=
    hk'.le.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgG (by positivity)) hL.le)
  have ha0 : 0<p 1 := by change 0<1/(R*q); positivity
  have ha : p 1≤1 := by
    change 1/(R*q)≤1
    apply (div_le_iff₀ (mul_pos hR0 hq0)).2
    nlinarith [mul_le_mul_of_nonneg_left hq hR0.le]
  have hr : (1/q:ℝ)≤1 := (div_le_one hq0).2 hq
  have hσ : (1/R:ℝ)≤1 := (div_le_one hR0).2 hR
  have hν : q/R≤1 := (div_le_one hR0).2 (by nlinarith [mul_le_mul_of_nonneg_left hq hq0.le])
  have hCore : ‖p‖≤M₀ := by
    apply (pi_norm_le_iff_of_nonneg (by linarith : 0≤M₀)).2
    intro i
    fin_cases i
    · change |(1/q:ℝ)|≤M₀
      rw [abs_of_nonneg (by positivity)]
      exact hr.trans hM1
    · change |(1/(R*q):ℝ)|≤M₀
      rw [abs_of_nonneg (by positivity)]
      exact ha.trans hM1
    · change |(1/R:ℝ)|≤M₀
      rw [abs_of_nonneg (by positivity)]
      exact hσ.trans hM1
    · change |p 3|≤M₀
      rw [abs_of_nonneg hk.le]
      exact hkmax.trans hML
    · change |z|≤M₀
      rw [abs_of_pos hzp]
      exact hzU.trans hMU
    · change |η|≤M₀
      rw [abs_of_pos hη]
      exact hη1.trans hM1
    · exact hgG.trans hMG
    · change |q/R|≤M₀
      rw [abs_of_nonneg (by positivity)]
      exact hν.trans hM1
    · exact hX.trans hMW
    · exact hY.trans hMW
    · exact hθ.trans hMθ
  have hProd : |p 1*p 3|≤z*g₀/2 := by
    rw [abs_of_nonneg (mul_nonneg ha0.le hk.le)]
    calc
      _ ≤ 1*p 3 := mul_le_mul_of_nonneg_right ha hk.le
      _ ≤ z₀*g₀ := by simpa using hkmax.trans hSmallK
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hz hg₀.le]
  have hργ : |p 0*(p 5*p 6)|≤z/(8*b) := by
    change |(1/q)*(η*g)|≤_
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(1/q:ℝ)),abs_of_pos hη]
    calc
      _ ≤ 1*(η*G₀) := mul_le_mul hr (mul_le_mul_of_nonneg_left hgG hη.le)
        (mul_nonneg hη.le (abs_nonneg _)) (by norm_num)
      _ ≤ z₀/(4*b) := by simpa using hSmallγ
      _ = (2*z₀)/(8*b) := by ring
      _ ≤ z/(8*b) := div_le_div_of_nonneg_right hz (by positivity)
  have hργ' : |b*p 0*p 4*(p 5*p 6)|≤1/8 := by
    change |b*(1/q)*z*(η*g)|≤_
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤b*(1/q)*z),abs_mul,abs_of_pos hη]
    have hZ : 0≤U₀ := hzp.le.trans hzU
    calc
      _ ≤ (b*1*U₀)*(η*G₀) := mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hr hb.le) hzU hzp.le (by positivity))
        (mul_le_mul_of_nonneg_left hgG hη.le) (by positivity) (by positivity)
      _ = b*U₀*(η*G₀) := by ring
      _ ≤ _ := hSmallγ'
  change p ∈ separatedPhysicalParameterCoreDot M₀ b z₀ g₀
  exact ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using hCore,hz,
    by change 0≤(1/R:ℝ); positivity,hg,hProd,hργ,hργ'⟩

#print axioms separatedRetained_physical_core_dot
#print axioms separatedStrictParameterGuard_open_dot
#print axioms separatedStrictParameterGuard_subset_dot
#print axioms separatedPhysicalParameterCore_compact_dot
#print axioms separatedPhysicalParameterCore_subset_dot
#print axioms separatedParameterCutoff_exists_dot
#print axioms separatedDetuningFactor_abs_bound_dot
#print axioms separatedRetained_k_bound_dot

end Wigner.Opposing.Tube
