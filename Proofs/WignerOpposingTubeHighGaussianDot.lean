module
public import WignerOpposingTubeGaussianJetsDot
public import WignerOpposingTubeResidualDot
public import WignerOpposingTubeAngularDampingDot
public import WignerOpposingTubeLowGaussianDot
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! High-frequency true complex Gaussian residual with the retained
q²|X+Y|²+|X−Y|² damping. Its real part uses the exact normalized
Cartesian square, and its imaginary correction keeps σq bounded.
Every fixed parameter derivative is controlled by a weaker *same*
Gaussian, rather than losing the high angular localization. -/
noncomputable section
namespace Wigner.Opposing.Tube
open scoped ContDiff BigOperators
open Set

def highScaledP (q : ℝ) (X Y : Fin 4→ℝ) : Fin 4→ℝ :=
  fun i => q*highP X Y i

def highEnergy (q : ℝ) (X Y : Fin 4→ℝ) : ℝ :=
  squareNorm (highScaledP q X Y)+squareNorm (highD X Y)

theorem highEnergy_nonneg (q : ℝ) (X Y : Fin 4→ℝ) : 0≤highEnergy q X Y :=
  add_nonneg (squareNorm_nonneg _) (squareNorm_nonneg _)

theorem highEnergy_dominates {q:ℝ} (hq:1≤q) (X Y:Fin 4→ℝ) :
    2*(squareNorm X+squareNorm Y)≤highEnergy q X Y := by
  have he : squareNorm (highP X Y)+squareNorm (highD X Y)=
      2*(squareNorm X+squareNorm Y) := by
    have hP := squareNorm_mix 1 1 X Y
    have hD := squareNorm_mix 1 (-1) X Y
    simp at hP hD
    unfold highP highD
    simp only [sub_eq_add_neg]
    linarith only [hP,hD]
  unfold highEnergy highScaledP
  rw [squareNorm_scale,←he]
  have hp : 1≤q^2 := by nlinarith [sq_nonneg (q-1)]
  exact add_le_add (le_mul_of_one_le_left (squareNorm_nonneg _) hp) le_rfl

def highResidualSix (b : ℝ) (i : Fin 6) (p : HighResidualPoint) : ℝ :=
  match i.val with
  | 0 => -1/4-highRoot b p.2^2/(4*b*scaledDen p.1.1 p.2)
  | 1 => -1/(4*b*scaledDen p.1.1 p.2)
  | 2 => highRoot b p.2/(2*b*scaledDen p.1.1 p.2)
  | 3 => highImagCoeff b .A p
  | 4 => highImagCoeff b .B p
  | _ => highImagCoeff b .C p

theorem highResidualSix_smooth {b : ℝ} (hb : 0<b) (i : Fin 6) :
    ContDiffOn ℝ ∞ (highResidualSix b i) (highResidualDomain b) := by
  let U := highResidualDomain b
  have hproj : ContDiff ℝ ∞ (fun p : HighResidualPoint => p.2) := by fun_prop
  have hroot : ContDiffOn ℝ ∞ (fun p : HighResidualPoint => highRoot b p.2) U :=
    (highRoot_smooth b).comp hproj.contDiffOn (fun _ hp=>hp)
  have hd4 : ContDiff ℝ ∞ (fun p : HighResidualPoint => 4*b*scaledDen p.1.1 p.2) := by
    unfold scaledDen
    fun_prop
  have hd2 : ContDiff ℝ ∞ (fun p : HighResidualPoint => 2*b*scaledDen p.1.1 p.2) := by
    unfold scaledDen
    fun_prop
  have h4 p (hp:p∈U) : 4*b*scaledDen p.1.1 p.2≠0 := by
    have hz : 0<p.2.2 := (show p.2∈normalizedDomain b from hp).1
    unfold scaledDen
    positivity
  have h2 p (hp:p∈U) : 2*b*scaledDen p.1.1 p.2≠0 := by
    have hz : 0<p.2.2 := (show p.2∈normalizedDomain b from hp).1
    unfold scaledDen
    positivity
  fin_cases i
  · exact contDiffOn_const.sub ((hroot.pow 2).div hd4.contDiffOn h4)
  · exact contDiffOn_const.div hd4.contDiffOn h4
  · exact hroot.div hd2.contDiffOn h2
  · exact highImagCoeff_smooth hb .A
  · exact highImagCoeff_smooth hb .B
  · exact highImagCoeff_smooth hb .C

def highWeights (q : ℝ) (X Y : Fin 4→ℝ) : Fin 6→ℂ :=
  ![(squareNorm (highScaledP q X Y):ℂ),(squareNorm (highD X Y):ℂ),
    (scalarProd (highScaledP q X Y) (highD X Y):ℂ),
    -(squareNorm X:ℂ)*Complex.I,-(squareNorm Y:ℂ)*Complex.I,(scalarProd X Y:ℂ)*Complex.I]

theorem highWeights_bound {q:ℝ} (hq:1≤q) (X Y:Fin 4→ℝ) (i:Fin 6) :
    ‖highWeights q X Y i‖≤1+highEnergy q X Y := by
  have hP := squareNorm_nonneg (highScaledP q X Y)
  have hD := squareNorm_nonneg (highD X Y)
  have hX := squareNorm_nonneg X
  have hY := squareNorm_nonneg Y
  have hPD := scalarProd_abs_energy (highScaledP q X Y) (highD X Y)
  have hXY := scalarProd_abs_energy X Y
  have hdom := highEnergy_dominates hq X Y
  fin_cases i <;>
    simp [highWeights,Complex.norm_I,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hP,abs_of_nonneg hD,abs_of_nonneg hX,abs_of_nonneg hY] <;>
    unfold highEnergy at hdom ⊢ <;> linarith

def highResidualExponent (b q : ℝ) (X Y : Fin 4→ℝ) : HighResidualPoint→ℂ :=
  coeffExponent (highResidualSix b) (highWeights q X Y)

theorem high_residual_re_exact (b q : ℝ) (X Y : Fin 4→ℝ) (p : HighResidualPoint) :
    (highResidualExponent b q X Y p).re=
      -(squareNorm (highScaledP q X Y)/4+
        squareNorm (fun i => highD X Y i-highRoot b p.2*highScaledP q X Y i)/
          (4*b*scaledDen p.1.1 p.2)) := by
  unfold highResidualExponent coeffExponent
  have hsmul (a : ℝ) (w : ℂ) : (a • w).re = a*w.re := Complex.smul_re a w
  simp only [Fin.sum_univ_six,Complex.add_re,hsmul]
  simp [highResidualSix,highWeights]
  rw [show (fun i => highD X Y i-highRoot b p.2*highScaledP q X Y i)=
    (fun i=>1*highD X Y i+(-highRoot b p.2)*highScaledP q X Y i) by funext i; ring,
    squareNorm_mix]
  have hs : scalarProd (highD X Y) (highScaledP q X Y)=
      scalarProd (highScaledP q X Y) (highD X Y) := by
    unfold scalarProd
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs]
  ring

theorem high_residual_im_exact (b q : ℝ) (X Y : Fin 4→ℝ) (p : HighResidualPoint) :
    (highResidualExponent b q X Y p).im=
      -highAIm b p.1.1 p.1.2 p.2*squareNorm X-
      highBIm b p.1.1 p.1.2 p.2*squareNorm Y+
      highCIm b p.1.1 p.1.2 p.2*scalarProd X Y := by
  unfold highResidualExponent coeffExponent
  have hsmul (a : ℝ) (w : ℂ) : (a • w).im = a*w.im := Complex.smul_im a w
  simp only [Fin.sum_univ_six,Complex.add_im,hsmul]
  simp [highResidualSix,highWeights,highImagCoeff] <;> ring

theorem high_residual_exponent_exact {b R q z t : ℝ} (hb:0<b) (hR:0<R)
    (hq:0<q) (hz:0<z) (ht:0<t) (X Y:Fin 4→ℝ) :
    let τ := q*z
    let σ := 1/R
    let p : HighResidualPoint := ((σ/q,σ*q),((1/q,gamma b τ t),z))
    let x := fun i:Fin 4=>q*Real.sqrt R*X i
    let y := fun i:Fin 4=>q*Real.sqrt R*Y i
    highResidualExponent b q X Y p=
      exponent b (frequency σ τ) t x y-exponent b (frequency 0 τ) t x y := by
  intro τ σ p x y
  have hτ : 0<τ := by unfold τ; positivity
  have hσ : 0<σ := by unfold σ; positivity
  obtain ⟨ha,hb',hc⟩ := undamped_coefficients hb.ne' hτ.ne' t
  have hzero : (exponent b (frequency 0 τ) t x y).re=0 := by
    unfold exponent
    rw [ha,hb',hc]
    simp [Complex.mul_re]
  have hroot : highRoot b p.2=t/(2*q) := by
    have hg := gamma_identity (t:=t) hb.ne' hτ.ne'
    change t^2/4=1+b*(q*z)^2+2*b*(q*z)*gamma b (q*z) t at hg
    have he : highRad b p.2=(t/(2*q))^2 := by
      change b*z^2+2*b*(1/q)*z*gamma b (q*z) t+(1/q)^2=(t/(2*q))^2
      calc
        _=(1+b*(q*z)^2+2*b*(q*z)*gamma b (q*z) t)/q^2 := by
          field_simp [hq.ne'] <;> ring
        _=(t^2/4)/q^2 := by rw [←hg]
        _=_ := by field_simp [hq.ne'] <;> ring
    rw [highRoot,he,Real.sqrt_sq (by positivity)]
  have hden : σ^2+τ^2=q^2*scaledDen p.1.1 p.2 := by
    unfold p scaledDen τ
    field_simp [hq.ne'] <;> ring
  have hden0 : scaledDen p.1.1 p.2≠0 := by unfold p scaledDen; positivity
  apply Complex.ext
  · rw [Complex.sub_re,hzero,sub_zero,high_residual_re_exact]
    have hd := high_damping_exact hb hR (τ:=τ) (q:=q) t X Y
    change -(exponent b (frequency σ τ) t x y).re=
      highDamping b q (Real.sqrt (σ^2+τ^2)) t X Y at hd
    rw [show (exponent b (frequency σ τ) t x y).re=
      -highDamping b q (Real.sqrt (σ^2+τ^2)) t X Y by linarith only [hd]]
    unfold highDamping
    rw [Real.sq_sqrt (by positivity),hden,hroot]
    have he : (fun i => highD X Y i-(t/(2*q))*highScaledP q X Y i)=highB t X Y := by
      funext i
      unfold highScaledP highB
      field_simp [hq.ne'] <;> ring
    have hScale : squareNorm (highScaledP q X Y)=q^2*squareNorm (highP X Y) :=
      squareNorm_scale q (highP X Y)
    rw [he,hScale]
    field_simp [hb.ne',hq.ne',hden0] <;> ring
  · rw [Complex.sub_im,high_residual_im_exact]
    obtain ⟨hAi,hBi,hCi⟩ := high_imaginary_residuals_exact (σ:=σ) hb hσ hq hz ht
    change q^2/σ*((coeffA b (frequency σ τ) t).im-alpha b τ t)=highAIm b p.1.1 p.1.2 p.2 at hAi
    change q^2/σ*((coeffB b (frequency σ τ) t).im-beta b τ t)=highBIm b p.1.1 p.1.2 p.2 at hBi
    change q^2/σ*((coeffC b (frequency σ τ) t).im-gamma b τ t)=highCIm b p.1.1 p.1.2 p.2 at hCi
    have hs:σ⁻¹=R := by unfold σ; simp [one_div]
    simp only [div_eq_mul_inv,hs] at hAi hBi hCi
    unfold exponent
    rw [ha,hb',hc]
    unfold x y
    rw [squareNorm_scale,squareNorm_scale,scalarProd_scale,mul_pow,Real.sq_sqrt hR.le]
    rw [show (q*Real.sqrt R)*(q*Real.sqrt R)=q^2*R by rw [←pow_two,mul_pow,Real.sq_sqrt hR.le]]
    simp only [Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.neg_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,add_zero,zero_add,
      mul_one]
    simp only [←hAi,←hBi,←hCi]
    ring

theorem high_actual_gaussian_all_parameter_jets {b:ℝ} (hb:1≤b)
    {K:Set BandPoint} (hK:IsCompact K) (hsub:K⊆normalizedDomain b)
    (n:ℕ) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧
      ∀ {R q z t:ℝ} (X Y:Fin 4→ℝ),
        1≤R → 1≤q → q≤R → 0<z → z≤2 →
        |t-center b (q*z)|≤1/(16*b) →
        ((1/q,gamma b (q*z) t),z)∈K →
        ‖iteratedFDeriv ℝ n (fun p=>Complex.exp (highResidualExponent b q X Y p))
          (((1/R)/q,(1/R)*q),((1/q,gamma b (q*z) t),z))‖≤
          C*Real.exp (-c*highEnergy q X Y) := by
  have hb0:0<b := zero_lt_one.trans_le hb
  let L := 4+2*(7*b)^2+8*b*3^2
  have hL:0<L := by unfold L; positivity
  obtain ⟨C,hC,hbound⟩ := compact_coefficient_gaussian_jets
    (K:=(Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)×ˢK) (U:=highResidualDomain b)
    (f:=highResidualSix b) ((isCompact_Icc.prod isCompact_Icc).prod hK)
    (highResidualDomain_open b) (fun _ hp=>hsub hp.2)
    (highResidualSix_smooth hb0) n (c:=1/L) (by positivity)
  refine ⟨C,(1/L)/2,hC,by positivity,?_⟩
  intro R q z t X Y hR hq hqR hz hz2 ht hk
  have hR0:0<R := zero_lt_one.trans_le hR
  have hq0:0<q := zero_lt_one.trans_le hq
  have hτ:0<q*z := by positivity
  have ht0:0<t := (tube_square_error hb hτ.le ht).1
  let p : HighResidualPoint := (((1/R)/q,(1/R)*q),((1/q,gamma b (q*z) t),z))
  have hp1:1/R≤1 := (div_le_one hR0).mpr hR
  have hp2:(1/R)*q≤1 := by
    have hh: q/R≤1 := (div_le_one hR0).mpr hqR
    simpa [div_eq_mul_inv,mul_comm] using hh
  have hp:p∈(Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)×ˢK :=
    ⟨⟨⟨by positivity,(div_le_one hq0).mpr (hp1.trans hq)⟩,⟨by positivity,hp2⟩⟩,hk⟩
  have hco:=high_actual_normalized_gaussian hb hR hq hz hz2 rfl ht X Y
  have he:=high_residual_exponent_exact hb0 hR0 hq0 hz ht0 X Y
  change highResidualExponent b q X Y p=_ at he
  obtain ⟨ha,hb',hc⟩ := undamped_coefficients hb0.ne' hτ.ne' t
  have hzero : (exponent b (frequency 0 (q*z)) t
      (fun i=>q*Real.sqrt R*X i) (fun i=>q*Real.sqrt R*Y i)).re=0 := by
    unfold exponent
    rw [ha,hb',hc]
    simp [Complex.mul_re]
  have hdecay : (highResidualExponent b q X Y p).re≤ -(1/L)*highEnergy q X Y := by
    rw [he,Complex.sub_re,hzero,sub_zero]
    have hco' : highEnergy q X Y≤L*(-(exponent b (frequency (1/R) (q*z)) t
          (fun i=>q*Real.sqrt R*X i) (fun i=>q*Real.sqrt R*Y i)).re) := by
      unfold highEnergy highScaledP
      rw [squareNorm_scale]
      exact hco
    have hd : highEnergy q X Y/L≤ -(exponent b (frequency (1/R) (q*z)) t
          (fun i=>q*Real.sqrt R*X i) (fun i=>q*Real.sqrt R*Y i)).re :=
      (div_le_iff₀ hL).mpr (by simpa [mul_comm] using hco')
    linarith only [hd,show highEnergy q X Y/L=(1/L)*highEnergy q X Y by ring]
  exact hbound (highWeights q X Y) (highEnergy q X Y) p hp
    (highEnergy_nonneg _ _ _) (highWeights_bound hq X Y) hdecay

#print axioms high_residual_exponent_exact
#print axioms high_actual_gaussian_all_parameter_jets

end Wigner.Opposing.Tube
