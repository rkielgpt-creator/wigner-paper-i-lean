module
public import CarrierRapidMontelDot
public import CarrierPositivePair
public import CarrierDistinct
public import CarrierVerticalMaximum
public import HalfplaneCarrierIndex

@[expose] public section

/-!
# Exact physical rescaled carrier and limiting logarithmic rate

Paper I p.18. The logarithm retains the true normalization of the
physical finite-index kernel. The common positive scale δ cancels
out of its scalar prefactor. The right-half-plane clipping is only a
total-function device for the finite-list theorem; all local arcs
near the chosen pair use their original, unmodified points.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Filter Set Complex Flandrin
open scoped Topology ComplexConjugate

def carrierComplexPrefactor (z w:ℂ):ℝ:=
  (Real.log (2*z.re)+Real.log (2*w.re))/2-Real.log ‖z+conj w‖

theorem carrier_sum_ne {z w:ℂ}(hz:0<z.re)(hw:0<w.re):z+conj w≠0 := by
  intro h
  have h':=congrArg Complex.re h
  simp only [Complex.add_re,Complex.conj_re,Complex.zero_re] at h'
  linarith

theorem log_normalizedCarrier_complex {F : ℂ→ℂ}
    (hr:∀ t:ℝ,(F t).im=0)(x:ℝ){z w:ℂ}
    (hz:0<z.re)(hw:0<w.re):
    Real.log ‖normalizedCarrier F x z w‖=
      complexCarrierRate F x z w + carrierComplexPrefactor z w := by
  have hs : 0<‖z+conj w‖:=norm_pos_iff.mpr (carrier_sum_ne hz hw)
  have hCross : ‖carrierPolar F x z (conj w)‖=
      Real.exp (((z+conj w)*F ((x:ℂ)+I*(z-conj w)/2)).re)/‖z+conj w‖ := by
    unfold carrierPolar
    rw [norm_div,Complex.norm_exp]
    rw [show (z-conj w)/2*I = I*(z-conj w)/2 by ring]
  have hdz : (carrierPolar F x z (conj z)).re=
      Real.exp (2*z.re*(F (↑(x-z.im):ℂ)).re)/(2*z.re) := by
    rw [carrier_diagonal hr x,Complex.ofReal_re]
  have hdw : (carrierPolar F x w (conj w)).re=
      Real.exp (2*w.re*(F (↑(x-w.im):ℂ)).re)/(2*w.re) := by
    rw [carrier_diagonal hr x,Complex.ofReal_re]
  rw [normalizedCarrier,norm_div,hCross,hdz,hdw,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_sqrt (by positivity),Real.log_sqrt (by positivity)]
  repeat' rw [Real.log_div (by positivity) (by positivity)]
  simp only [Real.log_exp,complexCarrierRate,carrierComplexPrefactor]
  ring

theorem carrier_complex_prefactor_scale (d:ℝ)(hd:0<d){z w:ℂ}(hz:0<z.re)(hw:0<w.re):
    carrierComplexPrefactor ((d:ℂ)*z) ((d:ℂ)*w)=carrierComplexPrefactor z w := by
  have hs:0<‖z+conj w‖:=norm_pos_iff.mpr (carrier_sum_ne hz hw)
  have hsum : (d:ℂ)*z+conj ((d:ℂ)*w)=(d:ℂ)*(z+conj w) := by
    rw [map_mul,Complex.conj_ofReal,mul_add]
  have hz' : 2*((d:ℂ)*z).re=d*(2*z.re) := by
    simp [Complex.mul_re];ring
  have hw' : 2*((d:ℂ)*w).re=d*(2*w.re) := by
    simp [Complex.mul_re];ring
  unfold carrierComplexPrefactor
  rw [hsum,hz',hw',norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  repeat' rw [Real.log_mul (by positivity) (by positivity)]
  ring

theorem carrier_profile_consistent (F:ℂ→ℂ)(X d A:ℝ)(hA:0<A)(t:ℂ):
    F ((X:ℂ)+(d:ℂ)*t)=(A:ℂ)*carrierRapidProfile F X d A t := by
  unfold carrierRapidProfile
  exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hA.ne')).symm

theorem complexCarrierRate_scale (F:ℂ→ℂ)(X d A x:ℝ)(hA:0<A)(z w:ℂ):
    complexCarrierRate F (X+d*x) ((d:ℂ)*z) ((d:ℂ)*w)=
      (A*d)*complexCarrierRate (carrierRapidProfile F X d A) x z w := by
  let g:=carrierRapidProfile F X d A
  let Z:ℂ:=(d:ℂ)*z
  let W:ℂ:=(d:ℂ)*w
  have hsum : Z+conj W=(d:ℂ)*(z+conj w) := by
    dsimp [Z,W];rw [map_mul,Complex.conj_ofReal,mul_add]
  have harg : ((X+d*x:ℝ):ℂ)+I*(Z-conj W)/2=
      (X:ℂ)+(d:ℂ)*((x:ℂ)+I*(z-conj w)/2) := by
    simp only [Z,W,map_mul,Complex.conj_ofReal,Complex.ofReal_add,Complex.ofReal_mul]
    ring
  have hzre:Z.re=d*z.re := by simp [Z,Complex.mul_re]
  have hwre:W.re=d*w.re := by simp [W,Complex.mul_re]
  have hzim:Z.im=d*z.im := by simp [Z,Complex.mul_im]
  have hwim:W.im=d*w.im := by simp [W,Complex.mul_im]
  have hargz:((X+d*x-Z.im:ℝ):ℂ)=(X:ℂ)+(d:ℂ)*((x-z.im:ℝ):ℂ) := by
    rw [hzim]
    push_cast
    ring
  have hargw:((X+d*x-W.im:ℝ):ℂ)=(X:ℂ)+(d:ℂ)*((x-w.im:ℝ):ℂ) := by
    rw [hwim]
    push_cast
    ring
  change complexCarrierRate F (X+d*x) Z W=(A*d)*complexCarrierRate g x z w
  unfold complexCarrierRate
  rw [hsum,harg,hargz,hargw,hzre,hwre]
  rw [carrier_profile_consistent F X d A hA ((x:ℂ)+I*(z-conj w)/2),
    carrier_profile_consistent F X d A hA ((x-z.im:ℝ):ℂ),
    carrier_profile_consistent F X d A hA ((x-w.im:ℝ):ℂ)]
  unfold g
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  ring

/-- Total right-half-plane representative, equal to its argument
throughout the open right half-plane. -/
def carrierRightPoint (z:ℂ):ℂ:=if 0<z.re then z else 1

theorem carrierRightPoint_pos (z:ℂ):0<(carrierRightPoint z).re := by
  unfold carrierRightPoint
  split
  · assumption
  · simp

theorem carrierRightPoint_eq {z:ℂ}(hz:0<z.re):carrierRightPoint z=z:=ite_eq_left hz

theorem carrierRightPoint_eventuallyEq {z:ℂ}(hz:0<z.re):
    carrierRightPoint=ᶠ[𝓝 z] id := by
  filter_upwards [continuous_re.continuousAt.tendsto.eventually_const_lt hz] with w hw
  exact carrierRightPoint_eq hw

namespace CarrierRapidFamily
variable {F:ℂ→ℂ}(D:CarrierRapidFamily F)

def tau (n:ℕ):ℝ:=D.A n*D.d n

def scaledKernel (x:ℝ)(n:ℕ)(z w:ℂ):ℂ:=
  normalizedCarrier F (D.X n+D.d n*x)
    ((D.d n:ℂ)*carrierRightPoint z) ((D.d n:ℂ)*carrierRightPoint w)

theorem scaledPoint_pos (n:ℕ)(z:ℂ):
    0<((D.d n:ℂ)*carrierRightPoint z).re := by
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_pos (D.d_pos n) (carrierRightPoint_pos z)

theorem scaledKernel_swap (hF:Differentiable ℂ F)(hr:∀ t:ℝ,(F t).im=0)
    (x:ℝ)(n:ℕ)(z w:ℂ):
    D.scaledKernel x n w z=conj (D.scaledKernel x n z w):=
  normalizedCarrier_swap hF hr _ _ _

theorem scaledKernel_diagonal (hr:∀ t:ℝ,(F t).im=0)(x:ℝ)(n:ℕ)(z:ℂ):
    D.scaledKernel x n z z=1:=
  normalizedCarrier_diagonal hr _ (D.scaledPoint_pos n z)

theorem scaledKernel_ne (hr:∀ t:ℝ,(F t).im=0)(x:ℝ)(n:ℕ)(z w:ℂ):
    D.scaledKernel x n z w≠0:=
  normalizedCarrier_ne_zero hr _ (D.scaledPoint_pos n z) (D.scaledPoint_pos n w)

theorem scaledKernel_index {ι:Type*}[Fintype ι]{k:ℕ}
    (hF:Differentiable ℂ F)(hr:∀ t:ℝ,(F t).im=0)
    (hk:IndexLE (subgraphForm (fun q:ℝ=>(F q).re)) k)
    (x:ℝ)(n:ℕ)(pts:ι→ℂ):
    AtMostNegSquares k (fun i j=>D.scaledKernel x n (pts i) (pts j)):=
  normalizedCarrier_index hF hr hk _
    (fun i=>(D.d n:ℂ)*carrierRightPoint (pts i)) (fun i=>D.scaledPoint_pos n (pts i))

theorem scaledKernel_log (hr:∀t:ℝ,(F t).im=0)(x:ℝ)(n:ℕ)(z w:ℂ):
    Real.log ‖D.scaledKernel x n z w‖=
      D.tau n*complexCarrierRate (D.profile n) x (carrierRightPoint z) (carrierRightPoint w)+
        carrierComplexPrefactor (carrierRightPoint z) (carrierRightPoint w) := by
  unfold scaledKernel
  rw [log_normalizedCarrier_complex hr _ (D.scaledPoint_pos n z) (D.scaledPoint_pos n w),
      complexCarrierRate_scale F (D.X n) (D.d n) (D.A n) x (D.A_pos n),
      carrier_complex_prefactor_scale (D.d n) (D.d_pos n) (carrierRightPoint_pos z) (carrierRightPoint_pos w)]
  rfl

theorem scaledKernel_rate (hr:∀t:ℝ,(F t).im=0)(x:ℝ){g:ℂ→ℂ}{φ:ℕ→ℕ}
    (hφ:Tendsto φ atTop atTop)(hConv:TendstoLocallyUniformly (fun n=>D.profile (φ n)) g atTop)
    (z w:ℂ):
    Tendsto (fun n=>(D.tau (φ n))⁻¹*Real.log ‖D.scaledKernel x (φ n) z w‖) atTop
      (𝓝 (complexCarrierRate g x (carrierRightPoint z) (carrierRightPoint w))) := by
  let u:=carrierRightPoint z
  let v:=carrierRightPoint w
  have hτ:Tendsto (fun n=>D.tau (φ n)) atTop atTop:=D.tau_top.comp hφ
  have hConvOn:TendstoLocallyUniformlyOn (fun n=>D.profile (φ n)) g atTop univ:=
    tendstoLocallyUniformlyOn_univ.mpr hConv
  have hPoint (q:ℂ):Tendsto (fun n=>D.profile (φ n) q) atTop (𝓝 (g q)):=
    hConvOn.tendsto_at (mem_univ q)
  have hCross:=continuous_re.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x:=u+conj v)).mul (hPoint ((x:ℂ)+I*(u-conj v)/2)))
  have hZ: Tendsto (fun n=>u.re*(D.profile (φ n) (↑(x-u.im):ℂ)).re) atTop
      (𝓝 (u.re*(g (↑(x-u.im):ℂ)).re)):=
    tendsto_const_nhds.mul (continuous_re.continuousAt.tendsto.comp (hPoint _))
  have hW: Tendsto (fun n=>v.re*(D.profile (φ n) (↑(x-v.im):ℂ)).re) atTop
      (𝓝 (v.re*(g (↑(x-v.im):ℂ)).re)):=
    tendsto_const_nhds.mul (continuous_re.continuousAt.tendsto.comp (hPoint _))
  have hRate:Tendsto (fun n=>complexCarrierRate (D.profile (φ n)) x u v) atTop
      (𝓝 (complexCarrierRate g x u v)):=(hCross.sub hZ).sub hW
  have hSmall:Tendsto (fun n=>carrierComplexPrefactor u v/(D.tau (φ n))) atTop (𝓝 0):=
    (tendsto_const_nhds (x:=carrierComplexPrefactor u v)).div_atTop hτ
  have hResult:=hRate.add hSmall
  rw [add_zero] at hResult
  refine hResult.congr (fun n=>?_ )
  rw [D.scaledKernel_log hr]
  have ht:0<D.tau (φ n):=mul_pos (D.A_pos _) (D.d_pos _)
  dsimp [u,v]
  field_simp [ht.ne']
end CarrierRapidFamily

theorem complexCarrierRate_diag {g:ℂ→ℂ}(x:ℝ)(z:ℂ):
    complexCarrierRate g x z z=0 := by
  have hs:z+conj z=((2*z.re:ℝ):ℂ) := by
    apply Complex.ext <;> simp
    ring
  have ha:(x:ℂ)+I*(z-conj z)/2=((x-z.im:ℝ):ℂ) := by
    apply Complex.ext <;> norm_num [Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im]
    ring
  unfold complexCarrierRate
  rw [hs,ha,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem complexCarrierRate_continuous {g:ℂ→ℂ}(hg:Continuous g)(x:ℝ):
    Continuous (fun p : ℂ × ℂ => complexCarrierRate g x p.1 p.2) := by
  unfold complexCarrierRate
  fun_prop

#print axioms log_normalizedCarrier_complex
#print axioms complexCarrierRate_scale
#print axioms CarrierRapidFamily.scaledKernel_diagonal
#print axioms CarrierRapidFamily.scaledKernel_index
#print axioms CarrierRapidFamily.scaledKernel_log
#print axioms CarrierRapidFamily.scaledKernel_rate
end Wigner.NegativeCorrection

