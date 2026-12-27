module
public import WignerCenterParametersAstra
public import WignerCenterGaussianRowsAstra

@[expose] public section
/-! The low central kernel admits an explicit Gaussian splitting.
Reserve a uniform positive real coefficient for the two packet windows
and a third for the complex mixed Gaussian. The remaining real part
is a sum of two squares with continuous coefficients. -/
noncomputable section
namespace Flandrin.OpposingCenter.Pure
open MeasureTheory Set Real OpposingCutoff
open Wigner.Opposing.Tube hiding alpha beta

def remA (b k : ℝ) (p : Params) := left b p - 2*k
def remB (b k : ℝ) (p : Params) := right b p - 2*k - (cross b p-k)^2/remA b k p
def slope (b k : ℝ) (p : Params) := (cross b p-k)/remA b k p

theorem damping_cont {b : ℝ} (hb : 0 < b) :
    Continuous (left b) ∧ Continuous (right b) ∧ Continuous (cross b) := by
  have hd : Continuous (den b) := by unfold den; fun_prop
  have hu : Continuous U := by unfold U; fun_prop
  have hv : Continuous V := by unfold V; fun_prop
  unfold left right cross
  exact ⟨continuous_const.add ((hu.pow 2).div₀ hd (fun p => (den_pos hb p).ne')),
    Continuous.add (by fun_prop) ((hv.pow 2).div₀ hd (fun p => (den_pos hb p).ne')),
    Continuous.sub (by fun_prop) ((hu.mul hv).div₀ hd (fun p => (den_pos hb p).ne'))⟩

theorem remA_pos {b k : ℝ} (hb : 0 < b) (hk : k ≤ 1/32) (p : Params) :
    0 < remA b k p := by
  unfold remA left
  linarith [div_nonneg (sq_nonneg (U p)) (den_pos hb p).le]

theorem rem_cont {b k : ℝ} (hb : 0 < b) (hk : k ≤ 1/32) :
    Continuous (remA b k) ∧ Continuous (remB b k) ∧ Continuous (slope b k) := by
  obtain ⟨ha,hb',hc⟩ := damping_cont hb
  have hr : Continuous (remA b k) := ha.sub continuous_const
  have hd := fun p => (remA_pos hb hk p).ne'
  exact ⟨hr,(hb'.sub continuous_const).sub (((hc.sub continuous_const).pow 2).div₀ hr hd),
    (hc.sub continuous_const).div₀ hr hd⟩

theorem low_width {b : ℝ} (hb : 1 ≤ b) (L : ℝ) :
    ∃ k : ℝ, 0 < k ∧ k ≤ 1/32 ∧ ∀ σ τ h : ℝ,
      0 < σ → σ ≤ τ → τ ≤ 1 → |h| ≤ L → 0 ≤ remB b k (params b σ τ h τ) := by
  have hb₀ := zero_lt_one.trans_le hb
  obtain ⟨ha,hd,hc⟩ := damping_cont hb₀
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:Params) (3+b+L)).exists_bound_of_continuousOn
    ((ha.add hd).sub hc).continuousOn
  let k := 1/(32*b*max 1 K)
  have hk0 : 0 < k := by unfold k; positivity
  have hk : k ≤ 1/32 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith only [one_le_mul_of_one_le_of_one_le hb (le_max_left 1 K)]
  refine ⟨k,hk0,hk,?_⟩
  intro σ τ h hσ hτ ht hh
  let p := params b σ τ h τ
  have ht₀ := hσ.trans_le hτ
  have hp : p ∈ Metric.closedBall (0:Params) (3+b+L) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact params_bound hb hσ hτ hh ht₀ ht le_rfl
  have hkp : left b p + right b p - cross b p ≤ max 1 K := by
    exact (le_abs_self _).trans ((hK p hp).trans (le_max_right 1 K))
  have hden : den b p ≤ 8*b := by
    have hr : σ/τ ≤ 1 := (div_le_one ht₀).mpr hτ
    have hr₂ : (σ/τ)^2 ≤ 1 := pow_le_one₀ (by positivity) hr
    change 4*b*(1+(σ/τ)^2) ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left hr₂ hb₀.le]
  have hsmall : 2*k*(left b p+right b p-cross b p) ≤ 1/den b p := by
    refine (mul_le_mul_of_nonneg_left hkp (by positivity : 0 ≤ 2*k)).trans ?_
    refine le_trans ?_ (one_div_le_one_div_of_le (den_pos hb₀ p) hden)
    unfold k
    field_simp
    norm_num
  have he : left b p * right b p - cross b p ^ 2 = 1 / den b p := low_determinant ht₀
  rw [← he] at hsmall
  change 0 ≤ remB b k p
  rw [remB,sub_nonneg,div_le_iff₀ (remA_pos hb₀ hk p)]
  unfold remA
  nlinarith only [hsmall,sq_nonneg k]

theorem rem_identity {b k : ℝ} (hb : 0 < b) (hk : k ≤ 1/32) (p : Params) (x y z : ℝ) :
    left b p*x + right b p*y + 2*cross b p*z =
    k*(x+y) + k*(x+y+2*z) +
      remA b k p*(x+slope b k p ^ 2*y+2*slope b k p*z) + remB b k p*y := by
  have ha := remA_pos hb hk p
  unfold slope remB
  field_simp
  unfold remA
  ring

def outPhase (b σ τ h m : ℝ) : ℝ :=
  let p := params b σ τ h m
  (-alpha b τ) - σ*(errA b p + errC b p/2)

def inPhase (b σ τ h m : ℝ) : ℝ :=
  let p := params b σ τ h m
  beta b τ + σ/m^2*(errB b p + errC b p/2)

theorem phase_close {b σ τ h m H k : ℝ} (hσ : 0 < σ) (hm : 0 < m) (hk : 0 < k)
    (he : let p := params b σ τ h m
          |errA b p| ≤ H ∧ |errB b p| ≤ H ∧ |errC b p| ≤ H) :
    |outPhase b σ τ h m - -alpha b τ| ≤ (2*H/k)*(k*σ) ∧
    |inPhase b σ τ h m - beta b τ| ≤ (2*H/k)*(k*σ/m^2) := by
  let p := params b σ τ h m
  obtain ⟨ha,hb',hc⟩ := he
  have he' (x : ℝ) (hx : |x| ≤ H) : |x + errC b p/2| ≤ 2*H := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [show |errC b p| ≤ H from hc, abs_nonneg x]
  simp only [outPhase,inPhase,sub_right_comm (-alpha b τ), sub_self,zero_sub,abs_neg,
    add_sub_cancel_left, abs_mul, abs_of_pos hσ, abs_of_pos (by positivity : 0 < σ/m^2)]
  constructor
  · exact (mul_le_mul_of_nonneg_left (he' _ ha) hσ.le).trans_eq (by field_simp)
  · exact (mul_le_mul_of_nonneg_left (he' _ hb') (by positivity : 0 ≤ σ/m^2)).trans_eq
      (by field_simp)

theorem params_cont (b σ h : ℝ) {m : ℝ → ℝ} {S : Set ℝ}
    (hm : ContinuousOn m S) (hs : ∀ t ∈ S, 0 < t) :
    ContinuousOn (fun t => params b σ t h (m t)) S := by
  unfold params root
  fun_prop (disch:=intro t ht; exact (hs t ht).ne')

theorem phase_cont {b : ℝ} (hb : 0 < b) (σ h : ℝ) {m : ℝ → ℝ} {S : Set ℝ}
    (hm : ContinuousOn m S) (hs : ∀ t ∈ S, 0 < t) (hm' : ∀ t ∈ S, 0 < m t) :
    ContinuousOn (fun t => outPhase b σ t h (m t)) S ∧
    ContinuousOn (fun t => inPhase b σ t h (m t)) S := by
  obtain ⟨ha,hb',hc⟩ := err_cont hb
  have hp := params_cont b σ h hm hs
  have h₁ := ha.comp_continuousOn hp
  have h₂ := hb'.comp_continuousOn hp
  have h₃ := hc.comp_continuousOn hp
  have ha' : ContinuousOn (alpha b) S := by
    unfold alpha root; fun_prop (disch:=intro t ht; positivity)
  have hb'' : ContinuousOn (beta b) S := by
    unfold beta root; fun_prop (disch:=intro t ht; have := hs t ht; positivity)
  exact ⟨ha'.neg.sub ((continuousOn_const (c:=σ)).mul (h₁.add (h₃.div_const 2))),
    hb''.add (((continuousOn_const (c:=σ)).div (hm.pow 2)
      (fun t ht => pow_ne_zero _ (hm' t ht).ne')).mul (h₂.add (h₃.div_const 2)))⟩

end Flandrin.OpposingCenter.Pure
