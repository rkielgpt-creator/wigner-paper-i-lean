module
public import OpposingCompPass
public import OpposingCompGrid

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

attribute [local instance] Measure.Subtype.measureSpace interval_volume
variable {a b c d n κ C : ℝ} {F A B : ℝ → ℝ → ℝ → ℂ}

theorem test_bound {K : ℝ → ℝ → ℂ} {v : ℝ → ℂ}
    (hv : MemLp v 2) (hz : ∀ x ∉ Icc c d, v x = 0) (h : Bound a b K C) (u : energy a b) :
    ‖∫ x : Icc c d, applyKernel K u x * conj (v x)‖ ≤ C * ‖u‖ * ltwo v := by
  have hx : (∫ x : Icc c d, applyKernel K u x * conj (v x)) =
      ∫ x, applyKernel K u x * conj (v x) := by
    rw [integral_subtype measurableSet_Icc (fun x => applyKernel K u x * conj (v x))]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hz _ hx,map_zero,mul_zero])
  rw [hx]
  have hp := (h u).1
  have he : ⟪hv.toLp v,hp.toLp (applyKernel K u)⟫_ℂ = ∫ x, applyKernel K u x * conj (v x) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp,hp.coeFn_toLp] with x hx hy
    rw [RCLike.inner_apply',hx,hy,mul_comm]
  rw [← he]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_comm,← ltwo_toLp hv,← ltwo_toLp hp]
  exact mul_le_mul_of_nonneg_right (h u).2 (ltwo_nonneg v)

theorem applied (hF : jointly F) (u : energy a b) :
    Continuous (fun p : ℝ × ℝ => applyKernel (F p.1) u p.2) := by
  have h : Continuous (Function.uncurry
      (fun (p : ℝ × ℝ) (w : Icc a b) => F p.1 p.2 w)) :=
    hF.comp (show Continuous (fun p : (ℝ × ℝ) × Icc a b => (p.1.1,p.1.2,(p.2:ℝ))) by fun_prop)
  exact weighted_cont h ((Lp.memLp u).integrable (by norm_num))

def test (u : energy a b) (c d : ℝ) (v : ℝ → ℂ)
    (G : ℝ → ℝ → ℝ → ℂ) (θ : ℝ) := ∫ x : Icc c d, applyKernel (G θ) u x * conj (v x)

theorem test_mode (hF : jointly F) (hA : jointly A) (hB : jointly B)
    (h : ∀ x y, Mode n κ (fun t => F t x y) (fun t => A t x y) (fun t => B t x y))
    (u : energy a b) (c d : ℝ) {v : ℝ → ℂ} (hv : Continuous v) :
    Mode n κ (test u c d v F) (test u c d v A) (test u c d v B) := by
  have h₁ (G : ℝ → ℝ → ℝ → ℂ) (hg : jointly G) :
      Continuous (Function.uncurry (fun θ (x : Icc c d) => applyKernel (G θ) u x)) :=
    (applied hg u).comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hw : Integrable (fun x : Icc c d => conj (v x)) :=
    (show Continuous (fun x : Icc c d => conj (v x)) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine pass (h₁ F hF) (h₁ A hA) (h₁ B hB) hw ?_
  intro x
  have h₂ (G : ℝ → ℝ → ℝ → ℂ) (hg : jointly G) :
      Continuous (Function.uncurry (fun θ (y : Icc a b) => G θ x y)) :=
    hg.comp (show Continuous (fun p : ℝ × Icc a b => (p.1,(x:ℝ),(p.2:ℝ))) by fun_prop)
  exact pass (h₂ F hF) (h₂ A hA) (h₂ B hB) ((Lp.memLp u).integrable (by norm_num))
    (fun y => h x y)

theorem test_self (hF : jointly F) (u : energy a b)
    (hz : ∀ x ∉ Icc c d, ∀ t y, F t x y = 0) :
    let v := applyKernel (angleIntegral F) u
    Continuous v ∧ MemLp v 2 ∧ (∀ x ∉ Icc c d, v x = 0) ∧
    (∫ θ in (0:ℝ)..2*π, test u c d v F θ) = (ltwo v:ℂ)^2 := by
  let v := applyKernel (angleIntegral F) u
  have h₁ : Continuous v := by
    have h := continuous_parametric_integral_of_continuous (μ:=volume)
      (f:=fun x (t : Circle) => applyKernel (F t) u x) (hF.apply u) isCompact_univ
    simp only [setIntegral_univ] at h
    exact h.congr (fun x => (hF.swap u x).symm)
  have h₂ (x : ℝ) (hx : x ∉ Icc c d) : v x = 0 := by
    simp [v,applyKernel,angleIntegral,hz x hx]
  refine ⟨h₁,h₁.memLp_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc h₂),h₂,?_⟩
  let g (t : Circle) (x : Icc c d) := applyKernel (F t) u x * conj (v x)
  have hc : Continuous (Function.uncurry g) :=
    ((hF.apply u).comp (show Continuous (fun p : Circle × Icc c d => ((p.2:ℝ),p.1)) by fun_prop)).mul
      (Complex.conjCLE.continuous.comp (h₁.comp (continuous_subtypeVal.comp continuous_snd)))
  have hi : Integrable (Function.uncurry g) (volume.prod volume) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← circle_integral,← Complex.ofReal_pow,ltwo_sq,← integral_complex_ofReal]
  refine (integral_integral_swap (f:=g) hi).trans ?_
  have h₃ : (∫ x : Icc c d, (↑(‖v x‖^2):ℂ)) = ∫ x, (↑(‖v x‖^2):ℂ) := by
    rw [integral_subtype measurableSet_Icc (fun x => (↑(‖v x‖^2):ℂ))]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [h₂ x hx])
  refine Eq.trans ?_ h₃
  apply integral_congr_ae
  filter_upwards with x
  simp only [g,integral_mul_const,← hF.swap u x,Complex.mul_conj,Complex.normSq_eq_norm_sq,v]



theorem angular_bound (hF : jointly F) (hA : jointly A) (hB : jointly B)
    (h : ∀ x y, Mode n κ (fun t => F t x y) (fun t => A t x y) (fun t => B t x y))
    (hz : ∀ x ∉ Icc c d, ∀ t y, F t x y = 0)
    (hn : 1 ≤ n) (hk : 0 < κ) (hc : 0 ≤ C)
    (hf : ∀ t, Bound a b (F t) C) (ha : ∀ t, Bound a b (A t) C)
    (hb : ∀ t, Bound a b (B t) C) : Bound a b (angularMean F) (60*C*gain n κ) := by
  have hg := gain_nonneg (zero_lt_one.trans_le hn) hk
  have hi : Bound a b (angleIntegral F) (60*C*gain n κ) := by
    intro u
    obtain ⟨hv,hm,hz',he⟩ := test_self hF u hz
    let v := applyKernel (angleIntegral F) u
    have hu := (test_mode hF hA hB h u c d hv).bound hn hk
      (fun t => test_bound hm hz' (hf t) u) (fun t => test_bound hm hz' (ha t) u)
      (fun t => test_bound hm hz' (hb t) u)
    rw [he,norm_pow,Complex.norm_of_nonneg (ltwo_nonneg _)] at hu
    refine ⟨hm,?_⟩
    rcases (ltwo_nonneg v).eq_or_lt with h₀|h₀
    · change ltwo v ≤ _
      rw [← h₀]
      positivity
    apply (mul_le_mul_iff_left₀ h₀).mp
    rw [← sq]
    exact hu.trans_eq (by unfold v; ring)
  have hn' := hi.const (((2*π:ℝ):ℂ)⁻¹)
  rw [norm_inv,Complex.norm_of_nonneg (by positivity : 0 ≤ 2*π)] at hn'
  have he : angularMean F = fun U W => ((2*π:ℝ):ℂ)⁻¹ * angleIntegral F U W := by
    funext U W
    rw [angularMean,angleIntegral,circle_integral (fun θ => F θ U W)]
  rw [he]
  exact hn'.mono (mul_le_of_le_one_left (by positivity)
    (inv_le_one_of_one_le₀ (by linarith [two_le_pi])))

end Flandrin.OpposingTemporal.Stationary.Low.Comparable

