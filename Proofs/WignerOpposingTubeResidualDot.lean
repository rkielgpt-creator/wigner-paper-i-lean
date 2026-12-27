module
public import WignerOpposingTubeBandCoefficientsDot

@[expose] public section

/-! Exact complex residual coefficients after the manuscript's
low and high unitary Cartesian rescalings. The low scaled coefficients
extend smoothly to q=0; in the high regime the imaginary coefficients
have the actual bounded prefactor σq. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Real Complex Set
open scoped ContDiff

def lowMinusRatio (b : ℝ) (p : BandPoint) : ℝ :=
  -(b*p.2*(p.1.1*p.2+2*p.1.2))/(lowRoot b p+1)

def lowPlus (b : ℝ) (p : BandPoint) : ℝ := 1+lowRoot b p

def highMinusRatio (b : ℝ) (p : BandPoint) : ℝ := p.1.1-highRoot b p

def highPlusRatio (b : ℝ) (p : BandPoint) : ℝ := p.1.1+highRoot b p

theorem low_u_ratios {b q z t : ℝ} (hb : 0 < b) (hq : 0 < q)
    (hz : 0 < z) (ht : 0 < t) :
    let g := gamma b (q*z) t
    let p : BandPoint := ((q,g),z)
    uMinus t=q*lowMinusRatio b p ∧ uPlus t=lowPlus b p := by
  intro g p
  have hg := gamma_identity (t:=t) hb.ne' (mul_ne_zero hq.ne' hz.ne')
  change t^2/4=1+b*(q*z)^2+2*b*(q*z)*g at hg
  have hr : lowRad b p=(t/2)^2 := by unfold lowRad p; nlinarith only [hg]
  have hroot : lowRoot b p=t/2 := by
    unfold lowRoot
    rw [hr,Real.sqrt_sq (by positivity)]
  constructor
  · unfold uMinus lowMinusRatio
    rw [hroot]
    unfold p
    field_simp [show t/2+1 ≠ 0 by positivity]; nlinarith only [hg]
  · simp [uPlus,lowPlus,hroot]

theorem high_u_ratios {b q z t : ℝ} (hb : 0 < b) (hq : 0 < q)
    (hz : 0 < z) (ht : 0 < t) :
    let g := gamma b (q*z) t
    let p : BandPoint := ((1/q,g),z)
    uMinus t=q*highMinusRatio b p ∧ uPlus t=q*highPlusRatio b p := by
  intro g p
  have hg := gamma_identity (t:=t) hb.ne' (mul_ne_zero hq.ne' hz.ne')
  change t^2/4=1+b*(q*z)^2+2*b*(q*z)*g at hg
  have hr : highRad b p=(t/(2*q))^2 := by
    unfold highRad p
    field_simp [hq.ne']; nlinarith only [hg]
  have hroot : highRoot b p=t/(2*q) := by
    unfold highRoot
    rw [hr,Real.sqrt_sq (by positivity)]
  constructor <;> simp only [uMinus, uPlus, highMinusRatio, highPlusRatio] <;>
    rw [hroot] <;> unfold p <;> field_simp [hq.ne']

private theorem inv_frequency_im_diff {σ τ : ℝ} (hτ : 0 < τ) :
    ((frequency σ τ)⁻¹).im-((frequency 0 τ)⁻¹).im =
      σ^2/(τ*(σ^2+τ^2)) := by
  simp [frequency,Complex.inv_im,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two]
  field_simp [hτ.ne',show σ^2+τ^2 ≠ 0 by positivity]; ring

/-- Exact imaginary residuals prior to physical scaling. -/
theorem coefficient_im_residuals {b σ τ : ℝ} (hb : 0 < b) (hτ : 0 < τ) (t : ℝ) :
    (coeffA b (frequency σ τ) t).im-alpha b τ t =
      uMinus t^2/(4*b)*(σ^2/(τ*(σ^2+τ^2))) ∧
    (coeffB b (frequency σ τ) t).im-beta b τ t =
      uPlus t^2/(4*b)*(σ^2/(τ*(σ^2+τ^2))) ∧
    (coeffC b (frequency σ τ) t).im-gamma b τ t =
      uMinus t*uPlus t/(2*b)*(σ^2/(τ*(σ^2+τ^2))) := by
  obtain ⟨hA,hB,hC⟩ := undamped_coefficients hb.ne' hτ.ne' t
  have hAi : (coeffA b (frequency 0 τ) t).im=alpha b τ t := by rw [hA]; simp [Complex.mul_im]
  have hBi : (coeffB b (frequency 0 τ) t).im=beta b τ t := by rw [hB]; simp [Complex.mul_im]
  have hCi : (coeffC b (frequency 0 τ) t).im=gamma b τ t := by rw [hC]; simp [Complex.mul_im]
  have hdiff := inv_frequency_im_diff (σ:=σ) hτ
  constructor
  · rw [←hAi]
    have he : (coeffA b (frequency σ τ) t).im-(coeffA b (frequency 0 τ) t).im =
      uMinus t^2/(4*b)*(((frequency σ τ)⁻¹).im-((frequency 0 τ)⁻¹).im) := by
      simp only [coeffA, Complex.add_im, Complex.div_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      norm_num [frequency, Complex.mul_re, Complex.mul_im]; ring
    rw [he,hdiff]
  constructor
  · rw [←hBi]
    have he : (coeffB b (frequency σ τ) t).im-(coeffB b (frequency 0 τ) t).im =
      uPlus t^2/(4*b)*(((frequency σ τ)⁻¹).im-((frequency 0 τ)⁻¹).im) := by
      simp only [coeffB, Complex.add_im, Complex.div_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      norm_num [frequency, Complex.mul_re, Complex.mul_im]; ring
    rw [he,hdiff]
  · rw [←hCi]
    have he : (coeffC b (frequency σ τ) t).im-(coeffC b (frequency 0 τ) t).im =
      uMinus t*uPlus t/(2*b)*(((frequency σ τ)⁻¹).im-((frequency 0 τ)⁻¹).im) := by
      simp only [coeffC, Complex.add_im, Complex.div_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im]
      norm_num [frequency, Complex.mul_re, Complex.mul_im]; ring
    rw [he,hdiff]

def scaledDen (a : ℝ) (p : BandPoint) : ℝ := a^2+p.2^2

def lowARe (b a : ℝ) (p : BandPoint) : ℝ :=
  1/4+lowMinusRatio b p^2/(4*b*scaledDen a p)
def lowBRe (b a : ℝ) (p : BandPoint) : ℝ :=
  p.1.1^2/4+lowPlus b p^2/(4*b*scaledDen a p)
def lowCRe (b a : ℝ) (p : BandPoint) : ℝ :=
  -p.1.1/2+lowMinusRatio b p*lowPlus b p/(2*b*scaledDen a p)
def lowAIm (b a : ℝ) (p : BandPoint) : ℝ :=
  a*lowMinusRatio b p^2/(4*b*p.2*scaledDen a p)
def lowBIm (b a : ℝ) (p : BandPoint) : ℝ :=
  a*lowPlus b p^2/(4*b*p.2*scaledDen a p)
def lowCIm (b a : ℝ) (p : BandPoint) : ℝ :=
  a*lowMinusRatio b p*lowPlus b p/(2*b*p.2*scaledDen a p)

def highAIm (b a ν : ℝ) (p : BandPoint) : ℝ :=
  ν*highMinusRatio b p^2/(4*b*p.2*scaledDen a p)
def highBIm (b a ν : ℝ) (p : BandPoint) : ℝ :=
  ν*highPlusRatio b p^2/(4*b*p.2*scaledDen a p)
def highCIm (b a ν : ℝ) (p : BandPoint) : ℝ :=
  ν*highMinusRatio b p*highPlusRatio b p/(2*b*p.2*scaledDen a p)

/-- All six literal scaled low-frequency real and imaginary residual
coefficients appearing in the manuscript at x=√R X, y=q√R Y. -/
theorem low_residuals_exact {b σ q z t : ℝ} (hb : 0 < b) (hσ : 0 < σ)
    (hq : 0 < q) (hz : 0 < z) (ht : 0 < t) :
    let τ := q*z
    let p : BandPoint := ((q,gamma b τ t),z)
    let a := σ/q
    let s := frequency σ τ
    (1/σ)*(coeffA b s t).re=lowARe b a p ∧
      q^2/σ*(coeffB b s t).re=lowBRe b a p ∧
      q/σ*(coeffC b s t).re=lowCRe b a p ∧
      1/σ*((coeffA b s t).im-alpha b τ t)=lowAIm b a p ∧
      q^2/σ*((coeffB b s t).im-beta b τ t)=lowBIm b a p ∧
      q/σ*((coeffC b s t).im-gamma b τ t)=lowCIm b a p := by
  intro τ p a s
  have hτ : 0 < τ := by unfold τ; positivity
  have hr : σ^2+τ^2 ≠ 0 := by positivity
  have hr' : scaledDen a p ≠ 0 := by unfold scaledDen p; positivity
  have hratio : σ^2+τ^2=q^2*scaledDen a p := by
    unfold τ scaledDen a p
    field_simp [hq.ne']
  obtain ⟨hm,hp⟩ := low_u_ratios hb hq hz ht
  change uMinus t=q*lowMinusRatio b p at hm
  change uPlus t=lowPlus b p at hp
  obtain ⟨hiA,hiB,hiC⟩ := coefficient_im_residuals (σ:=σ) hb hτ t
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [coeffA_re,hm,hratio]
    unfold lowARe
    field_simp [hb.ne',hσ.ne',hq.ne',hr']
  · rw [coeffB_re,hp,hratio]
    unfold lowBRe p
    field_simp [hb.ne',hσ.ne',hq.ne',hr']
  · rw [coeffC_re,hm,hp,hratio]
    unfold lowCRe p
    field_simp [hb.ne',hσ.ne',hq.ne',hr']
  · rw [hiA,hm,hratio]
    unfold lowAIm p a τ
    field_simp [hb.ne',hσ.ne',hq.ne',hz.ne',hr']
  · rw [hiB,hp,hratio]
    unfold lowBIm p a τ
    field_simp [hb.ne',hσ.ne',hq.ne',hz.ne',hr']
  · rw [hiC,hm,hp,hratio]
    unfold lowCIm p a τ
    field_simp [hb.ne',hσ.ne',hq.ne',hz.ne',hr']

/-- At high frequencies the physical imaginary residuals in all three
quadratic coefficients contain the bounded prefactor ν=σq exactly. -/
theorem high_imaginary_residuals_exact {b σ q z t : ℝ} (hb : 0 < b) (hσ : 0 < σ)
    (hq : 0 < q) (hz : 0 < z) (ht : 0 < t) :
    let τ := q*z
    let p : BandPoint := ((1/q,gamma b τ t),z)
    let a := σ/q
    let ν := σ*q
    let s := frequency σ τ
    q^2/σ*((coeffA b s t).im-alpha b τ t)=highAIm b a ν p ∧
      q^2/σ*((coeffB b s t).im-beta b τ t)=highBIm b a ν p ∧
      q^2/σ*((coeffC b s t).im-gamma b τ t)=highCIm b a ν p := by
  intro τ p a ν s
  have hτ : 0 < τ := by unfold τ; positivity
  have hr' : scaledDen a p ≠ 0 := by unfold scaledDen p; positivity
  have hratio : σ^2+τ^2=q^2*scaledDen a p := by
    unfold τ scaledDen a p
    field_simp [hq.ne']
  obtain ⟨hm,hp⟩ := high_u_ratios hb hq hz ht
  change uMinus t=q*highMinusRatio b p at hm
  change uPlus t=q*highPlusRatio b p at hp
  obtain ⟨hiA,hiB,hiC⟩ := coefficient_im_residuals (σ:=σ) hb hτ t
  refine ⟨?_,?_,?_⟩
  · rw [hiA,hm,hratio]
    unfold highAIm p a ν τ
    field_simp [hb.ne',hσ.ne',hq.ne',hz.ne',hr']
  · rw [hiB,hp,hratio]
    unfold highBIm p a ν τ
    field_simp [hb.ne',hσ.ne',hq.ne',hz.ne',hr']
  · rw [hiC,hm,hp,hratio]
    unfold highCIm p a ν τ
    field_simp [hb.ne',hσ.ne',hq.ne',hz.ne',hr']

theorem lowMinusRatio_smooth (b : ℝ) :
    ContDiffOn ℝ ∞ (lowMinusRatio b) (normalizedDomain b) := by
  have hn : ContDiff ℝ ∞ (fun p : BandPoint => -(b*p.2*(p.1.1*p.2+2*p.1.2))) := by fun_prop
  exact hn.contDiffOn.div ((lowRoot_smooth b).add contDiffOn_const)
    (fun p _ => by unfold lowRoot; positivity)

theorem lowPlus_smooth (b : ℝ) :
    ContDiffOn ℝ ∞ (lowPlus b) (normalizedDomain b) :=
  contDiffOn_const.add (lowRoot_smooth b)

theorem highMinusRatio_smooth (b : ℝ) :
    ContDiffOn ℝ ∞ (highMinusRatio b) (normalizedDomain b) := by
  have hh : ContDiff ℝ ∞ (fun p : BandPoint => p.1.1) := by fun_prop
  exact hh.contDiffOn.sub (highRoot_smooth b)

theorem highPlusRatio_smooth (b : ℝ) :
    ContDiffOn ℝ ∞ (highPlusRatio b) (normalizedDomain b) := by
  have hh : ContDiff ℝ ∞ (fun p : BandPoint => p.1.1) := by fun_prop
  exact hh.contDiffOn.add (highRoot_smooth b)

abbrev LowResidualPoint := ℝ×BandPoint
abbrev HighResidualPoint := (ℝ×ℝ)×BandPoint

def lowResidualDomain (b : ℝ) : Set LowResidualPoint :=
  {p | p.2 ∈ normalizedDomain b}

def highResidualDomain (b : ℝ) : Set HighResidualPoint :=
  {p | p.2 ∈ normalizedDomain b}

theorem lowResidualDomain_open (b : ℝ) : IsOpen (lowResidualDomain b) :=
  (normalizedDomain_open b).preimage continuous_snd
theorem highResidualDomain_open (b : ℝ) : IsOpen (highResidualDomain b) :=
  (normalizedDomain_open b).preimage continuous_snd

-- Define the constructor index by cases to avoid Lean's unsafe runtime helper.
set_option genCtorIdx false in
inductive ResidualPart where
  | ARe | BRe | CRe | AIm | BIm | CIm

def ResidualPart.ctorIdx : ResidualPart → ℕ
  | .ARe => 0
  | .BRe => 1
  | .CRe => 2
  | .AIm => 3
  | .BIm => 4
  | .CIm => 5

deriving instance DecidableEq for ResidualPart

-- Define the constructor index by cases to avoid Lean's unsafe runtime helper.
set_option genCtorIdx false in
inductive HighImagPart where
  | A | B | C

def HighImagPart.ctorIdx : HighImagPart → ℕ
  | .A => 0
  | .B => 1
  | .C => 2

deriving instance DecidableEq for HighImagPart

def lowResidualCoeff (b : ℝ) (i : ResidualPart) (p : LowResidualPoint) : ℝ :=
  match i with
  | .ARe => lowARe b p.1 p.2
  | .BRe => lowBRe b p.1 p.2
  | .CRe => lowCRe b p.1 p.2
  | .AIm => lowAIm b p.1 p.2
  | .BIm => lowBIm b p.1 p.2
  | .CIm => lowCIm b p.1 p.2

def highImagCoeff (b : ℝ) (i : HighImagPart) (p : HighResidualPoint) : ℝ :=
  match i with
  | .A => highAIm b p.1.1 p.1.2 p.2
  | .B => highBIm b p.1.1 p.1.2 p.2
  | .C => highCIm b p.1.1 p.1.2 p.2

theorem lowResidualCoeff_smooth {b : ℝ} (hb : 0 < b) (i : ResidualPart) :
    ContDiffOn ℝ ∞ (lowResidualCoeff b i) (lowResidualDomain b) := by
  let U := lowResidualDomain b
  have hproj : ContDiff ℝ ∞ (fun p : LowResidualPoint => p.2) := by fun_prop
  have hm : ContDiffOn ℝ ∞ (fun p : LowResidualPoint => lowMinusRatio b p.2) U :=
    (lowMinusRatio_smooth b).comp hproj.contDiffOn (fun _ hp => hp)
  have hp : ContDiffOn ℝ ∞ (fun p : LowResidualPoint => lowPlus b p.2) U :=
    (lowPlus_smooth b).comp hproj.contDiffOn (fun _ hp => hp)
  have ha : ContDiff ℝ ∞ (fun p : LowResidualPoint => p.1) := by fun_prop
  have hq : ContDiff ℝ ∞ (fun p : LowResidualPoint => p.2.1.1) := by fun_prop
  have hD4 : ContDiff ℝ ∞ (fun p : LowResidualPoint => 4*b*scaledDen p.1 p.2) := by unfold scaledDen; fun_prop
  have hD2 : ContDiff ℝ ∞ (fun p : LowResidualPoint => 2*b*scaledDen p.1 p.2) := by unfold scaledDen; fun_prop
  have hI4 : ContDiff ℝ ∞ (fun p : LowResidualPoint => 4*b*p.2.2*scaledDen p.1 p.2) := by unfold scaledDen; fun_prop
  have hI2 : ContDiff ℝ ∞ (fun p : LowResidualPoint => 2*b*p.2.2*scaledDen p.1 p.2) := by unfold scaledDen; fun_prop
  have hz (p : LowResidualPoint) (h : p ∈ U) : 0 < p.2.2 := (show p.2∈normalizedDomain b from h).1
  have hd4 (p : LowResidualPoint) (h : p∈U) : 4*b*scaledDen p.1 p.2 ≠ 0 := by
    have := hz p h
    unfold scaledDen
    positivity
  have hd2 (p : LowResidualPoint) (h : p∈U) : 2*b*scaledDen p.1 p.2 ≠ 0 := by
    have := hz p h
    unfold scaledDen
    positivity
  have hi4 (p : LowResidualPoint) (h : p∈U) : 4*b*p.2.2*scaledDen p.1 p.2 ≠ 0 := by
    have := hz p h
    unfold scaledDen
    positivity
  have hi2 (p : LowResidualPoint) (h : p∈U) : 2*b*p.2.2*scaledDen p.1 p.2 ≠ 0 := by
    have := hz p h
    unfold scaledDen
    positivity
  cases i
  · exact contDiffOn_const.add ((hm.pow 2).div hD4.contDiffOn hd4)
  · exact ((hq.pow 2).contDiffOn.div_const 4).add ((hp.pow 2).div hD4.contDiffOn hd4)
  · exact ((hq.neg).contDiffOn.div_const 2).add ((hm.mul hp).div hD2.contDiffOn hd2)
  · exact (ha.contDiffOn.mul (hm.pow 2)).div hI4.contDiffOn hi4
  · exact (ha.contDiffOn.mul (hp.pow 2)).div hI4.contDiffOn hi4
  · exact ((ha.contDiffOn.mul hm).mul hp).div hI2.contDiffOn hi2

theorem highImagCoeff_smooth {b : ℝ} (hb : 0 < b) (i : HighImagPart) :
    ContDiffOn ℝ ∞ (highImagCoeff b i) (highResidualDomain b) := by
  let U := highResidualDomain b
  have hproj : ContDiff ℝ ∞ (fun p : HighResidualPoint => p.2) := by fun_prop
  have hm : ContDiffOn ℝ ∞ (fun p : HighResidualPoint => highMinusRatio b p.2) U :=
    (highMinusRatio_smooth b).comp hproj.contDiffOn (fun _ hp => hp)
  have hp : ContDiffOn ℝ ∞ (fun p : HighResidualPoint => highPlusRatio b p.2) U :=
    (highPlusRatio_smooth b).comp hproj.contDiffOn (fun _ hp => hp)
  have hν : ContDiff ℝ ∞ (fun p : HighResidualPoint => p.1.2) := by fun_prop
  have hI4 : ContDiff ℝ ∞ (fun p : HighResidualPoint => 4*b*p.2.2*scaledDen p.1.1 p.2) := by unfold scaledDen; fun_prop
  have hI2 : ContDiff ℝ ∞ (fun p : HighResidualPoint => 2*b*p.2.2*scaledDen p.1.1 p.2) := by unfold scaledDen; fun_prop
  have hi4 (p : HighResidualPoint) (h : p∈U) : 4*b*p.2.2*scaledDen p.1.1 p.2 ≠ 0 := by
    have hz : 0 < p.2.2 := (show p.2∈normalizedDomain b from h).1
    unfold scaledDen
    positivity
  have hi2 (p : HighResidualPoint) (h : p∈U) : 2*b*p.2.2*scaledDen p.1.1 p.2 ≠ 0 := by
    have hz : 0 < p.2.2 := (show p.2∈normalizedDomain b from h).1
    unfold scaledDen
    positivity
  cases i
  · exact (hν.contDiffOn.mul (hm.pow 2)).div hI4.contDiffOn hi4
  · exact (hν.contDiffOn.mul (hp.pow 2)).div hI4.contDiffOn hi4
  · exact ((hν.contDiffOn.mul hm).mul hp).div hI2.contDiffOn hi2

/-- All fixed derivative orders of the actual residual coefficient
functions, uniformly on compact domains, including normalized σ/q
and σq parameters. -/
private theorem compact_smooth_jet_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hsub : K ⊆ U)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ‖iteratedFDeriv ℝ n f x‖ ≤ C := by
  have hcont := hf.continuousOn_iteratedFDerivWithin (m:=n) (by simp) hU.uniqueDiffOn
  have heq (x : E) (hx : x ∈ K) :
      iteratedFDerivWithin ℝ n f U x=iteratedFDeriv ℝ n f x :=
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      ((hf.of_le (by simp)).contDiffAt (hU.mem_nhds (hsub hx))) (hsub hx)
  have hcont' : ContinuousOn (iteratedFDeriv ℝ n f) K :=
    (hcont.mono hsub).congr (fun x hx => (heq x hx).symm)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hcont'
  exact ⟨|C|+1,by positivity,fun x hx => (hC x hx).trans (by linarith [le_abs_self C])⟩

theorem low_residual_uniform_jets {b : ℝ} (hb : 0 < b)
    {K : Set BandPoint} (hK : IsCompact K) (hsub : K ⊆ normalizedDomain b)
    (i : ResidualPart) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ Icc (0:ℝ) 1 ×ˢ K,
      ‖iteratedFDeriv ℝ n (lowResidualCoeff b i) p‖ ≤ C :=
  compact_smooth_jet_bound (K := Icc (0:ℝ) 1 ×ˢ K) (isCompact_Icc.prod hK) (lowResidualDomain_open b)
    (fun _ hp => hsub hp.2) (lowResidualCoeff_smooth hb i) n

theorem high_residual_uniform_jets {b : ℝ} (hb : 0 < b)
    {K : Set BandPoint} (hK : IsCompact K) (hsub : K ⊆ normalizedDomain b)
    (i : HighImagPart) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ×ˢ K,
      ‖iteratedFDeriv ℝ n (highImagCoeff b i) p‖ ≤ C :=
  compact_smooth_jet_bound (K := (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ×ˢ K)
    ((isCompact_Icc.prod isCompact_Icc).prod hK)
    (highResidualDomain_open b) (fun _ hp => hsub hp.2) (highImagCoeff_smooth hb i) n

#print axioms low_u_ratios
#print axioms high_u_ratios
#print axioms coefficient_im_residuals
#print axioms low_residuals_exact
#print axioms high_imaginary_residuals_exact
#print axioms low_residual_uniform_jets
#print axioms high_residual_uniform_jets

end Wigner.Opposing.Tube
