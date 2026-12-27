module
public import OpposingRetainedMultiplier

@[expose] public section

/-! A compact positive output annulus separates the gradient from zero.
The q and γ thresholds are chosen after the spatial windows. -/
noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Filter Real Set InverseCutoff OpposingGlobal OpposingGlobal.Swap
open Wigner.Opposing.Tube OpposingTemporal OpposingTemporal.Stationary.Low Topology
open scoped SchwartzMap RealInnerProductSpace Real ContDiff

variable {β δ μ A s a R T M q ε u v γ z t : ℝ}

theorem lowA_lower (hb : 0 < β) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ disk δ, ∀ z ∈ times, 1/32 < lowA β (p,z) := by
  let D := {p : BandPoint | p ∈ normalizedDomain β ∧ 1/32 < lowA β p}
  have ho : IsOpen D := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hn := (normalizedDomain_open β).mem_nhds hp.1
    have ha : ContinuousAt (lowA β) p := (lowA_smooth β).continuousOn.continuousAt hn
    filter_upwards [hn,ha.eventually (lt_mem_nhds hp.2)] with x hx hy
    exact ⟨hx,hy⟩
  have h (z : ℝ) (hz : z ∈ times) : ((0:ℝ × ℝ),z) ∈ D := by
    refine ⟨normalizedDomain_base hb (times_pos hz),?_⟩
    change 1/32 < lowA β ((0,0),z)
    rw [(low_base_values hb (times_pos hz)).1]
    linarith [hz.1]
  obtain ⟨d,hd,hδ⟩ := tube ho h
  exact ⟨d,hd,fun p hp z hz => (hδ (a:=(p,z)) ⟨hp,hz⟩).2⟩

structure OutputWindow (ε s T δ A d u v : ℝ) : Prop where
  small : 0 < s
  large : 0 < T
  threshold : 0 < d
  within : d ≤ δ
  inner : 0 < u
  outer : 0 < v
  separation : ∀ q z t : ℝ, 0 < q → q ≤ d → z ∈ times → 0 < t →
    |gamma (paperB ε) (q*z) t| ≤ d →
    |alpha (paperB ε) (q*z) t/q| ≤ A ∧
    ∀ x y : Four, s/2 ≤ ‖x‖ → ‖x‖ ≤ 2*T → ‖y‖ ≤ 2*T →
      ‖(2*π*√(paperB ε)) • grad (alpha (paperB ε) (q*z) t/q)
          (gamma (paperB ε) (q*z) t) y x‖ ∈ Ioo u v

theorem grad_annulus {α γ : ℝ} (hs : 0 < s) (hT : 0 < T) (ε : ℝ)
    (ha : 1/32 < α) (ha' : |α| ≤ A) (hg : |γ| ≤ 1)
    (hγ : |γ| *(2*T) ≤ s/64) (x y : Four) (hx : s/2 ≤ ‖x‖)
    (hx' : ‖x‖ ≤ 2*T) (hy : ‖y‖ ≤ 2*T) :
    ‖(2*π*√(paperB ε)) • grad α γ y x‖ ∈
      Ioo (√(paperB ε)*(s/128)) (√(paperB ε)*(4*A*T+2*T+1)) := by
  have hb := Real.sqrt_pos.mpr (paperB_pos ε)
  rw [grad,smul_smul,mul_right_comm (2*π),mul_inv_cancel₀ (by positivity),one_mul,
    norm_smul,Real.norm_eq_abs,abs_of_pos hb]
  have hy' := mul_le_mul_of_nonneg_left hy (abs_nonneg γ)
  have hn : ‖(-2*α) • x‖ = 2*|α| *‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hm : ‖γ • y‖ = |γ| *‖y‖ := by rw [norm_smul,Real.norm_eq_abs]
  constructor
  · apply mul_lt_mul_of_pos_left _ hb
    have hn₁ := norm_sub_norm_le ((-2*α) • x) (-(γ • y))
    rw [norm_neg,sub_neg_eq_add] at hn₁
    refine lt_of_lt_of_le ?_ hn₁
    rw [hn,hm]
    have hu := mul_le_mul (show (2:ℝ)*(1/32) ≤ 2*|α| by linarith [le_abs_self α])
      hx (half_pos hs).le (by positivity)
    linarith
  · apply mul_lt_mul_of_pos_left _ hb
    refine (norm_add_le _ _).trans_lt ?_
    rw [hn,hm]
    have hv := mul_le_mul (show 2*|α| ≤ 2*A by linarith) hx'
      (norm_nonneg _) (by linarith [abs_nonneg α])
    linarith only [hv,hy',mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ 2*T)]


theorem output_window (w : LowWindow (paperB ε) δ μ A a R)
    (hs : 0 < s) (hT : 0 < T) :
    ∃ d u v, OutputWindow ε s T δ A d u v := by
  have hb := paperB_pos ε
  obtain ⟨r,hr,hl⟩ := lowA_lower hb
  let d := min δ (min r ((s/64)/(2*T)))
  have hd : 0 < d := lt_min w.initial.band.radius (lt_min hr (by positivity))
  have hδ : d ≤ δ := min_le_left _ _
  have h₁ : d ≤ 1 := hδ.trans w.initial.band.small
  have h₂ : d ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : d ≤ (s/64)/(2*T) := (min_le_right _ _).trans (min_le_right _ _)
  have ha := w.initial.one
  refine ⟨d,√(paperB ε)*(s/128),√(paperB ε)*(4*A*T+2*T+1),
    hs,hT,hd,hδ,by positivity,by positivity,?_⟩
  intro q z t hq hq' hz ht hg
  have hp := disk_mem hq.le (hq'.trans hδ) (hg.trans hδ)
  have he := low_coefficients_exact hb hq (times_pos hz) ht
    (w.initial.band.domain ⟨hp,hz⟩)
  have hu := (w.initial.bounds _ hp _ hz).1
  have hv := hl _ (disk_mem hq.le (hq'.trans h₂) (hg.trans h₂)) z hz
  rw [← he.1]
  exact ⟨hu,grad_annulus hs hT ε hv hu (hg.trans h₁)
    ((le_div_iff₀ (by positivity)).mp (hg.trans h₃))⟩

variable {d : ℝ}

theorem OutputWindow.flat (hw : OutputWindow ε s T δ A d u v)
    (hq : 0 < q) (hq' : q ≤ d) (hz : z ∈ times) (ht : 0 < t)
    (hg : |gamma (paperB ε) (q*z) t| ≤ d) {y : Four} (hy : ‖y‖ ≤ 2*T)
    (H : 𝓢(Four,ℂ)) (hx : ∀ x ∈ tsupport (H : Four → ℂ), s/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2*T) :
    flatOn (grad (alpha (paperB ε) (q*z) t/q) (gamma (paperB ε) (q*z) t) y)
      (outputProfile u ε hw.outer) H 1 := by
  intro x h
  have hn := (hw.separation q z t hq hq' hz ht hg).2 x y (hx _ h).1 (hx _ h).2 hy
  have hc : Continuous (fun ξ : Four => ‖(2*π*√(paperB ε)) • ξ‖) := by fun_prop
  filter_upwards [hc.continuousAt (isOpen_Ioo.mem_nhds hn)] with ξ hξ
  change ((annularMask u v).fn (‖(2*π*√(paperB ε)) • ξ‖^2):ℂ) = 1
  rw [annularMask_one hw.inner hξ.1.le hξ.2.le,Complex.ofReal_one]

end Flandrin.OpposingCutoff.Small
