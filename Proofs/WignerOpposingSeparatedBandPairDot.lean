module
public import WignerOpposingSeparatedModulatedRadialDot
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! The actual full fixed-(g,theta) energy pairing is summed over the
absolutely convergent fixed-root rectangle Fourier series. Integration
is with the product of dz,dU,dV; both radial transforms remain literal.
All interchanges follow from dominated convergence and Fubini. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Set Real MeasureTheory Filter SchwartzMap
open scoped SchwartzMap

def separatedEnergyWaveDot (β U : ℝ) : ℂ :=
  Complex.exp (((β*U:ℝ):ℂ)*Complex.I)

theorem separatedEnergyWave_norm_dot (β U : ℝ) :
    ‖separatedEnergyWaveDot β U‖=1 := by
  unfold separatedEnergyWaveDot
  exact Complex.norm_exp_ofReal_mul_I _

theorem separatedEnergyWave_continuous_dot :
    Continuous (fun p : ℝ×ℝ => separatedEnergyWaveDot p.1 p.2) := by
  unfold separatedEnergyWaveDot
  fun_prop

def separatedBandPairIntegrandDot (F : ℝ→ℝ→ℝ→ℂ)
    (P : ℝ→ℂ) (a c : ℝ→ℝ) (lam W β γ : ℝ)
    (f v : 𝓢(ℝ,ℂ)) (q : ℝ×ℝ×ℝ) : ℂ :=
  P q.1*F q.1 (separatedRootCoordinateDot W q.2.1)
    (separatedRootCoordinateDot W q.2.2)*
  (separatedEnergyWaveDot (-lam*a q.1) q.2.1*
    separatedEnergyWaveDot β q.2.1*f q.2.1)*
  (separatedEnergyWaveDot (-lam*c q.1) q.2.2*
    separatedEnergyWaveDot γ q.2.2*v q.2.2)

def separatedBandFourierTermDot (coef : (ℤ×ℤ)→ℝ→ℂ)
    (P : ℝ→ℂ) (a c : ℝ→ℝ) (lam W β γ : ℝ)
    (f v : 𝓢(ℝ,ℂ)) (s : ℤ×ℤ) (q : ℝ×ℝ×ℝ) : ℂ :=
  (P q.1*coef s q.1)*
  ((separatedEnergyWaveDot (-lam*a q.1) q.2.1)*
    separatedRadialMultiplierDot W β s.1 q.2.1*f q.2.1)*
  ((separatedEnergyWaveDot (-lam*c q.1) q.2.2)*
    separatedRadialMultiplierDot W γ s.2 q.2.2*v q.2.2)

theorem separatedBandFourierTerm_continuous_dot (coef : (ℤ×ℤ)→ℝ→ℂ)
    (P : ℝ→ℂ) (a c : ℝ→ℝ) (lam W β γ : ℝ) (f v : 𝓢(ℝ,ℂ))
    (hP : Continuous P) (ha : Continuous a) (hc : Continuous c)
    (hcoef : ∀ s,Continuous (coef s)) (s : ℤ×ℤ) :
    Continuous (separatedBandFourierTermDot coef P a c lam W β γ f v s) := by
  let A (q : ℝ×ℝ×ℝ) := (-lam*a q.1,q.2.1)
  let B (q : ℝ×ℝ×ℝ) := (-lam*c q.1,q.2.2)
  have hA : Continuous A := (continuous_const.mul (ha.comp continuous_fst)).prodMk
    (continuous_fst.comp continuous_snd)
  have hB : Continuous B := (continuous_const.mul (hc.comp continuous_fst)).prodMk
    (continuous_snd.comp continuous_snd)
  have hL := separatedEnergyWave_continuous_dot.comp hA
  have hR := separatedEnergyWave_continuous_dot.comp hB
  have hη : Continuous (fun q : ℝ×ℝ×ℝ => separatedRadialMultiplierDot W β s.1 q.2.1) :=
    (separatedRadialMultiplier_continuous_dot W β s.1).comp (continuous_fst.comp continuous_snd)
  have hν : Continuous (fun q : ℝ×ℝ×ℝ => separatedRadialMultiplierDot W γ s.2 q.2.2) :=
    (separatedRadialMultiplier_continuous_dot W γ s.2).comp (continuous_snd.comp continuous_snd)
  exact (((hP.comp continuous_fst).mul ((hcoef s).comp continuous_fst)).mul
    ((hL.mul hη).mul (f.continuous.comp (continuous_fst.comp continuous_snd)))).mul
      ((hR.mul hν).mul (v.continuous.comp (continuous_snd.comp continuous_snd)))

theorem separatedBandFourierTerm_norm_dot (coef : (ℤ×ℤ)→ℝ→ℂ)
    (P : ℝ→ℂ) (a c : ℝ→ℝ) (lam W β γ : ℝ) (f v : 𝓢(ℝ,ℂ))
    (s : ℤ×ℤ) (q : ℝ×ℝ×ℝ) (hP : ‖P q.1‖=1) :
    ‖separatedBandFourierTermDot coef P a c lam W β γ f v s q‖ =
      ‖coef s q.1‖*(‖f q.2.1‖*‖v q.2.2‖) := by
  unfold separatedBandFourierTermDot
  simp only [norm_mul,separatedEnergyWave_norm_dot,separatedRadialMultiplier_norm_dot,hP,one_mul]
  ring

theorem separatedBandFourierTerm_hasSum_dot {W : ℝ} (hW : 0<W)
    (F : ℝ→ℝ→ℝ→ℂ) (coef : (ℤ×ℤ)→ℝ→ℂ)
    (P : ℝ→ℂ) (a c : ℝ→ℝ) (lam β γ : ℝ) (f v : 𝓢(ℝ,ℂ))
    (hf : tsupport (f:ℝ→ℂ)⊆Ioo 0 (W^2))
    (hv : tsupport (v:ℝ→ℂ)⊆Ioo 0 (W^2))
    (q : ℝ×ℝ×ℝ)
    (hS : ∀ x∈Ioc (0:ℝ) 1,∀ y∈Ioc (0:ℝ) 1,
      HasSum (fun s : ℤ×ℤ => coef s q.1*separatedUnitModeDot s.1 x*
        separatedUnitModeDot s.2 y) (F q.1 x y)) :
    HasSum (fun s => separatedBandFourierTermDot coef P a c lam W β γ f v s q)
      (separatedBandPairIntegrandDot F P a c lam W β γ f v q) := by
  by_cases hf0 : f q.2.1=0
  · simp [separatedBandFourierTermDot,separatedBandPairIntegrandDot,hf0]
  by_cases hv0 : v q.2.2=0
  · simp [separatedBandFourierTermDot,separatedBandPairIntegrandDot,hv0]
  have hfu := hf (subset_tsupport _ hf0)
  have hvu := hv (subset_tsupport _ hv0)
  let x := separatedRootCoordinateDot W q.2.1
  let y := separatedRootCoordinateDot W q.2.2
  let G := P q.1*
    (separatedEnergyWaveDot (-lam*a q.1) q.2.1*separatedEnergyWaveDot β q.2.1*f q.2.1)*
    (separatedEnergyWaveDot (-lam*c q.1) q.2.2*separatedEnergyWaveDot γ q.2.2*v q.2.2)
  have hh := (hS x (separatedRootCoordinate_mem_dot hW hfu.1.le hfu.2.le)
    y (separatedRootCoordinate_mem_dot hW hvu.1.le hvu.2.le)).mul_left G
  convert hh using 1
  · funext s
    unfold separatedBandFourierTermDot separatedRadialMultiplierDot G x y separatedEnergyWaveDot
    ring
  · unfold separatedBandPairIntegrandDot G x y
    ring

/-- Exact equality of a single integrated term with the two actual
Schwartz Fourier transforms. No absolute value is taken before the
oscillatory z pairing. -/
theorem separatedBandFourierTerm_integral_dot (coef : (ℤ×ℤ)→ℝ→ℂ)
    (P : ℝ→ℂ) (a c : ℝ→ℝ) (lam W β γ l r : ℝ)
    (f v : 𝓢(ℝ,ℂ)) (fC : HasCompactSupport (f:ℝ→ℂ)) (vC : HasCompactSupport (v:ℝ→ℂ))
    (fS : tsupport (f:ℝ→ℂ)⊆Ioi 0) (vS : tsupport (v:ℝ→ℂ)⊆Ioi 0)
    (s : ℤ×ℤ)
    (hI : Integrable (separatedBandFourierTermDot coef P a c lam W β γ f v s)
      ((volume.restrict (Icc l r)).prod (volume.prod volume))) :
    (∫ q,separatedBandFourierTermDot coef P a c lam W β γ f v s q
      ∂(volume.restrict (Icc l r)).prod (volume.prod volume)) =
      ∫ z in Icc l r, (P z*coef s z)*
        separatedPhysicalRadialTransformDot lam a
          (separatedModulatedSchwartzDot W β s.1 f fC fS) z *
        separatedPhysicalRadialTransformDot lam c
          (separatedModulatedSchwartzDot W γ s.2 v vC vS) z := by
  rw [integral_prod _ hI]
  apply integral_congr_ae
  filter_upwards with z
  let L (U : ℝ) := separatedEnergyWaveDot (-lam*a z) U*
    separatedRadialMultiplierDot W β s.1 U*f U
  let R (V : ℝ) := separatedEnergyWaveDot (-lam*c z) V*
    separatedRadialMultiplierDot W γ s.2 V*v V
  have heq : (fun uv : ℝ×ℝ =>
      separatedBandFourierTermDot coef P a c lam W β γ f v s (z,uv)) =
      fun uv => (P z*coef s z)*(L uv.1*R uv.2) := by
    funext uv
    unfold separatedBandFourierTermDot L R
    ring
  have hL : (∫ U,L U)=separatedPhysicalRadialTransformDot lam a
      (separatedModulatedSchwartzDot W β s.1 f fC fS) z := by
    unfold separatedPhysicalRadialTransformDot
    apply integral_congr_ae
    filter_upwards with x
    rw [separatedModulatedSchwartz_apply_dot]
    unfold L separatedEnergyWaveDot
    push_cast
    ring
  have hR : (∫ V,R V)=separatedPhysicalRadialTransformDot lam c
      (separatedModulatedSchwartzDot W γ s.2 v vC vS) z := by
    unfold separatedPhysicalRadialTransformDot
    apply integral_congr_ae
    filter_upwards with x
    rw [separatedModulatedSchwartz_apply_dot]
    unfold R separatedEnergyWaveDot
    push_cast
    ring
  rw [heq,integral_const_mul,integral_prod_mul,hL,hR]
  ring

/-- Full actual fixed-(g,theta) energy pairing with a root Fourier
series. The angle and high pure radial phases are unitary multipliers.
The λ prefactor cancels by the two proven radial Plancherel factors.
The only surviving norm cost is the coefficient ℓ¹ majorant. -/
theorem separatedBandFourier_pair_bound_dot {lam m l r W C : ℝ}
    (hLam : 0<lam) (hm : 0<m) (hW : 0<W) (hC : 0≤C)
    (F : ℝ→ℝ→ℝ→ℂ) (coef : (ℤ×ℤ)→ℝ→ℂ) (P : ℝ→ℂ)
    (a da c dc : ℝ→ℝ) (β γ : ℝ) (f v : 𝓢(ℝ,ℂ))
    (fC : HasCompactSupport (f:ℝ→ℂ)) (vC : HasCompactSupport (v:ℝ→ℂ))
    (fS : tsupport (f:ℝ→ℂ)⊆Ioo 0 (W^2)) (vS : tsupport (v:ℝ→ℂ)⊆Ioo 0 (W^2))
    (hP : Continuous P) (hP1 : ∀ z∈Icc l r,‖P z‖=1)
    (ha : ∀ z∈Icc l r,HasDerivAt a (da z) z)
    (hc : ∀ z∈Icc l r,HasDerivAt c (dc z) z)
    (hAc : Continuous a) (hBc : Continuous c)
    (haD : ∀ z∈Icc l r,m≤da z) (hcD : ∀ z∈Icc l r,m≤dc z)
    (hcoefC : ∀ s,Continuous (coef s))
    (hcoef : ∀ s z, z∈Icc l r → ‖coef s z‖ ≤
      C*(separatedFourierWeightDot s.1*separatedFourierWeightDot s.2))
    (hS : ∀ z∈Icc l r,∀ x∈Ioc (0:ℝ) 1,∀ y∈Ioc (0:ℝ) 1,
      HasSum (fun s : ℤ×ℤ => coef s z*separatedUnitModeDot s.1 x*
        separatedUnitModeDot s.2 y) (F z x y)) :
    ‖(lam:ℂ)*(∫ q,separatedBandPairIntegrandDot F P a c lam W β γ f v q
      ∂(volume.restrict (Icc l r)).prod (volume.prod volume))‖ ≤
      (2*Real.pi/m)*C*(∑' s : ℤ×ℤ,
        separatedFourierWeightDot s.1*separatedFourierWeightDot s.2)*
      Real.sqrt (∫ U,‖f U‖^2)*Real.sqrt (∫ V,‖v V‖^2) := by
  let μz : Measure ℝ := volume.restrict (Icc l r)
  let μ : Measure (ℝ×ℝ×ℝ) := μz.prod (volume.prod volume)
  let w (s : ℤ×ℤ) := C*(separatedFourierWeightDot s.1*separatedFourierWeightDot s.2)
  let R (q : ℝ×ℝ×ℝ) := ‖f q.2.1‖*‖v q.2.2‖
  let T := separatedBandFourierTermDot coef P a c lam W β γ f v
  have hw : Summable w := separatedFourierWeight_product_summable_dot.mul_left C
  have hw0 (s : ℤ×ℤ) : 0≤w s := by
    unfold w
    exact mul_nonneg hC (mul_nonneg (separatedFourierWeight_nonneg_dot _) (separatedFourierWeight_nonneg_dot _))
  have hR : Integrable R μ := by
    have h1 : Integrable (fun _ : ℝ=> (1:ℝ)) μz := by
      exact integrableOn_const (by simp : volume (Icc l r)≠⊤)
    have h2 : Integrable (fun uv : ℝ×ℝ => ‖f uv.1‖*‖v uv.2‖)
        ((volume:Measure ℝ).prod (volume:Measure ℝ)) :=
      (f.integrable (μ:=(volume:Measure ℝ))).norm.mul_prod
        ((v.integrable (μ:=(volume:Measure ℝ))).norm)
    have h3 := h1.mul_prod h2
    simpa [R,μ] using h3
  have hAE : ∀ᵐ q ∂μ, q.1∈Icc l r :=
    (Measure.quasiMeasurePreserving_fst (μ:=μz)
      (ν:=(volume:Measure ℝ).prod (volume:Measure ℝ))).ae
      (ae_restrict_mem measurableSet_Icc)
  have hMeas (s : ℤ×ℤ) : AEStronglyMeasurable (T s) μ :=
    (separatedBandFourierTerm_continuous_dot coef P a c lam W β γ f v hP hAc hBc hcoefC s).aestronglyMeasurable
  have hBound (s : ℤ×ℤ) : ∀ᵐ q ∂μ, ‖T s q‖≤w s*R q := by
    filter_upwards [hAE] with q hq
    rw [separatedBandFourierTerm_norm_dot coef P a c lam W β γ f v s q (hP1 q.1 hq)]
    exact mul_le_mul_of_nonneg_right (hcoef s q.1 hq) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hI (s : ℤ×ℤ) : Integrable (T s) μ :=
    (hR.const_mul (w s)).mono' (hMeas s) (hBound s)
  have hLim : ∀ᵐ q ∂μ, HasSum (fun s => T s q)
      (separatedBandPairIntegrandDot F P a c lam W β γ f v q) := by
    filter_upwards [hAE] with q hq
    exact separatedBandFourierTerm_hasSum_dot hW F coef P a c lam β γ f v fS vS q (hS q.1 hq)
  have hSum := hasSum_integral_of_dominated_convergence (μ:=μ)
    (fun s q => w s*R q) hMeas hBound
    (Filter.Eventually.of_forall fun q => hw.mul_right (R q))
    (by simp_rw [tsum_mul_right]; exact hR.const_mul _)
    hLim
  have hSum' := hSum.mul_left (lam:ℂ)
  let D := (2*Real.pi/m)*Real.sqrt (∫ U,‖f U‖^2)*Real.sqrt (∫ V,‖v V‖^2)
  have hD0 : 0≤D := by unfold D; positivity
  have hPair (s : ℤ×ℤ) : ‖(lam:ℂ)*(∫ q,T s q ∂μ)‖≤D*w s := by
    rw [separatedBandFourierTerm_integral_dot coef P a c lam W β γ l r f v fC vC
      (fS.trans (fun _ h => h.1)) (vS.trans (fun _ h => h.1)) s (hI s)]
    have hPC : ContinuousOn (fun z=>P z*coef s z) (Icc l r) :=
      (hP.mul (hcoefC s)).continuousOn
    have hPbound (z : ℝ) (hz : z∈Icc l r) : ‖P z*coef s z‖≤w s := by
      rw [norm_mul,hP1 z hz,one_mul]
      exact hcoef s z hz
    have h := separatedModulatedRadial_pair_bound_dot hLam hm (hw0 s) a da c dc ha hc haD hcD
      f v fC vC (fS.trans (fun _ h => h.1)) (vS.trans (fun _ h => h.1))
      W β γ s.1 s.2 (fun z => P z*coef s z) hPC hPbound
    apply h.trans_eq
    unfold D
    ring
  have hNS : Summable (fun s => ‖(lam:ℂ)*(∫ q,T s q ∂μ)‖) :=
    (hw.mul_left D).of_nonneg_of_le (fun _ => norm_nonneg _) hPair
  rw [←hSum'.tsum_eq]
  calc
    _ ≤ ∑' s,‖(lam:ℂ)*(∫ q,T s q ∂μ)‖ := norm_tsum_le_tsum_norm hNS
    _ ≤ ∑' s,D*w s := hNS.tsum_le_tsum hPair (hw.mul_left D)
    _ = _ := by
      simp only [tsum_mul_left,w,D]
      ring

#print axioms separatedEnergyWave_norm_dot
#print axioms separatedEnergyWave_continuous_dot
#print axioms separatedBandFourierTerm_continuous_dot
#print axioms separatedBandFourierTerm_norm_dot
#print axioms separatedBandFourierTerm_hasSum_dot
#print axioms separatedBandFourierTerm_integral_dot
#print axioms separatedBandFourier_pair_bound_dot

end Wigner.Opposing.Tube
