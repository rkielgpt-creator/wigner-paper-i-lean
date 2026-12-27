module
public import WignerCenterConvolutionAstra

@[expose] public section
/-! Exact localization of the Cartesian pairing by the Gaussian frame.
The scalar factor R may have any continuous phase. -/
noncomputable section
namespace Flandrin.OpposingCenter.Pure
open MeasureTheory Real OpposingCutoff OpposingCutoff.Small
open scoped RealInnerProductSpace ComplexConjugate

def framePair (r d : ℝ) (R : Four → Four → ℂ) (f g : H4)
    (z : Four) (p : Four × Four) : ℂ :=
  conj (g p.2) * (chirp (2*r) (2*d) (p.2-z) * chirp (2*r) (2*d) (p.1+z) * R p.2 p.1) * f p.1

def frameKernel (r d : ℝ) (R : Four → Four → ℂ) (z x y : Four) : ℂ :=
  chirp r (2*d) x * chirp r (2*d) y * R (x+z) (y+ -z)

theorem frame_integrable {r : ℝ} (hr : 0 < r) (d : ℝ) {R : Four → Four → ℂ}
    (hc : Continuous (Function.uncurry R)) (hn : ∀ x y, ‖R x y‖ ≤ 1) (f g : H4) :
    Integrable (Function.uncurry (framePair r d R f g))
      (volume.prod (volume : Measure (Four × Four))) := by
  have hm : Measurable (Function.uncurry (framePair r d R f g)) := by
    have hf := (Lp.stronglyMeasurable f).measurable
    have hg := (Lp.stronglyMeasurable g).measurable
    have hr' : Measurable (fun t : Four × Four × Four => R t.2.2 t.2.1) :=
      hc.measurable.comp (measurable_snd.snd.prodMk measurable_snd.fst)
    unfold Function.uncurry framePair chirp
    fun_prop
  refine (cover_integrable hr f g).mono' hm.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rcases t with ⟨z,y,x⟩
  simp only [Function.uncurry,framePair,cover,norm_mul,Complex.norm_conj,chirp_norm,sub_neg_eq_add]
  let a := taper (2*r) (x-z)
  let b := taper (2*r) (y+z)
  have ha : 0 < a := taper_pos _ _
  have hb : 0 < b := taper_pos _ _
  have hp : ‖g x‖ * ‖f y‖ ≤ ‖f y‖^2+‖g x‖^2 := by
    nlinarith only [sq_nonneg (‖g x‖-‖f y‖),sq_nonneg ‖g x‖,sq_nonneg ‖f y‖]
  calc
    _ ≤ ‖g x‖ * (a*b*1) * ‖f y‖ := by gcongr; exact hn x y
    _ ≤ b*‖f y‖^2*a+b*(a*‖g x‖^2) := by
      nlinarith only [mul_le_mul_of_nonneg_left hp (mul_pos ha hb).le]

theorem chirp_split (r d : ℝ) (x : Four) :
    chirp (2*r) (2*d) x = (taper r x:ℂ) * chirp r (2*d) x := by
  rw [chirp_eq,chirp_eq,← taper_sq,Complex.ofReal_pow,sq,mul_assoc]

theorem frame_local {r : ℝ} (hr : 0 < r) (d : ℝ) (R : Four → Four → ℂ)
    (f g : H4) (z : Four) :
    (∫ y : Four, ∫ x : Four, framePair r d R f g z (y,x)) =
    form (localData hr f (-z)) (localData hr g z) (frameKernel r d R z) := by
  rw [← integral_add_right_eq_self (fun y => ∫ x : Four, framePair r d R f g z (y,x)) (-z)]
  unfold form
  apply integral_congr_ae
  filter_upwards [localData_ae hr f (-z)] with y hy
  rw [hy,← integral_mul_const,← integral_add_right_eq_self (fun x => framePair r d R f g z (y+ -z,x)) z]
  apply integral_congr_ae
  filter_upwards [localData_ae hr g z] with x hx
  simp only [hx,framePair,frameKernel,map_mul,Complex.conj_ofReal,add_sub_cancel_right,
    neg_add_cancel_right,chirp_split]
  ring

theorem frame_exchange {r : ℝ} (hr : 0 < r) (d : ℝ) {R : Four → Four → ℂ}
    (hc : Continuous (Function.uncurry R)) (hn : ∀ x y, ‖R x y‖ ≤ 1) (f g : H4) :
    form f g (fun x y => chirp r d (x+y) * R x y) =
      convFactor r d * ∫ z, form (localData hr f (-z)) (localData hr g z) (frameKernel r d R z) := by
  have hi := frame_integrable hr d hc hn f g
  have he : (∫ z : Four, ∫ p : Four × Four, framePair r d R f g z p) =
      (∫ z, form (localData hr f (-z)) (localData hr g z) (frameKernel r d R z)) := by
    apply integral_congr_ae
    filter_upwards [hi.prod_right_ae] with z hz
    exact (integral_prod (μ:=volume) (ν:=volume) _ hz).trans (frame_local hr d R f g z)
  rw [← he,integral_integral_swap hi]
  have hm : Integrable (fun p : Four × Four => ∫ z, framePair r d R f g z p)
      (volume.prod volume) := hi.integral_prod_right
  rw [Measure.volume_eq_prod,integral_prod _ hm]
  unfold form
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_mul_const,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [framePair,integral_mul_const,integral_const_mul,chirp_convolution hr d x y]
  ring

end Flandrin.OpposingCenter.Pure
