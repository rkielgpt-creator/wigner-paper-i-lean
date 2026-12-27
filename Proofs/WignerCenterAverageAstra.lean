module
public import WignerCenterPhysicalLowAstra

@[expose] public section
/-! A nonnegative comparison for weak matrix coefficients. This permits
integrating the time variable first under the Gaussian envelope. -/
noncomputable section
namespace Flandrin.OpposingCenter.Pure
open MeasureTheory Set Real OpposingCutoff OpposingCutoff.Small InverseCutoff OpposingGlobal
open Wigner.Opposing.Tube hiding alpha beta

theorem column_estimate {Z : Type*} [TopologicalSpace Z] [MeasureSpace Z] [OpensMeasurableSpace Z]
    [SecondCountableTopology Z] [SFinite (volume : Measure Z)] {S : Set ℝ} (hs : IsCompact S)
    {T : ℝ → Z → ℝ} (ht : ContinuousOn (Function.uncurry T) (S ×ˢ univ))
    (ht₀ : ∀ t z, 0 ≤ T t z)
    {M : Z → ℝ} (hm : Integrable M) (hb : ∀ z, (∫ t in S, T t z) ≤ M z)
    {C : ℝ} (hc : 0 ≤ C) {g : ℝ → ℝ} (hg : ∀ t, 0 ≤ g t)
    (h : ∀ t ∈ S, Integrable (T t) → g t ≤ C * ∫ z, T t z) :
    (∫ t in S, g t) ≤ C * ∫ z, M z := by
  have hme : AEStronglyMeasurable (Function.uncurry T)
      (((volume : Measure ℝ).restrict S).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact ht.aestronglyMeasurable (hs.measurableSet.prod MeasurableSet.univ)
  have hi : Integrable (Function.uncurry T) (((volume : Measure ℝ).restrict S).prod volume) := by
    refine (integrable_prod_iff' hme).2 ⟨?_,?_⟩
    · refine ae_of_all _ fun z => ?_
      have ht' : ContinuousOn (fun t => T t z) S :=
        ht.comp (continuousOn_id.prodMk continuousOn_const)
          (fun _ hx => ⟨hx,mem_univ z⟩)
      exact ht'.integrableOn_compact hs
    · refine hm.mono' hme.prod_swap.norm.integral_prod_right' ?_
      refine ae_of_all _ fun z => ?_
      have hi₀ : 0 ≤ ∫ t in S, T t z := integral_nonneg (fun t => ht₀ t z)
      simp only [Function.uncurry,Real.norm_eq_abs,abs_of_nonneg (ht₀ _ _),
        abs_of_nonneg hi₀]
      exact hb z
  refine (integral_mono_of_nonneg (ae_of_all _ hg) (hi.integral_prod_left.const_mul C) ?_).trans ?_
  · filter_upwards [ae_restrict_mem hs.measurableSet,hi.prod_right_ae] with t ht hit
    exact h t ht hit
  · simp only [Function.uncurry]
    rw [integral_const_mul,integral_integral_swap hi]
    exact mul_le_mul_of_nonneg_left (integral_mono hi.integral_prod_right hm hb) hc

def score (b k σ h : ℝ) (f g : H4) (τ : ℝ) (z : Aux) : ℝ :=
  ‖inner ℂ (input b k σ h τ z) f‖^2 + ‖inner ℂ (output b k σ h τ z) g‖^2

theorem score_nonneg (b k σ h : ℝ) (f g : H4) (τ : ℝ) (z : Aux) :
    0 ≤ score b k σ h f g τ z := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem score_cont {b k σ : ℝ} (hb : 0 < b) (hσ : 0 < σ) (hk₀ : 0 < k)
    (hk : k ≤ 1/32) (h : ℝ) {S : Set ℝ} (hs : ∀ t ∈ S, 0 < t) (f g : H4) :
    ContinuousOn (Function.uncurry (score b k σ h f g)) (S ×ˢ univ) := by
  have hm : MapsTo Prod.fst (S ×ˢ (univ : Set Aux)) S := fun _ h => h.1
  obtain ⟨ho,hi⟩ := phase_cont hb σ h (m:=id) continuousOn_id hs hs
  obtain ⟨hu,hv⟩ := linear_continuous hb hk σ h hs
  have hout : ContinuousOn (Function.uncurry (output b k σ h)) (S ×ˢ univ) :=
    vec_continuousOn four_dim continuousOn_const (ho.comp continuous_fst.continuousOn hm)
      hu (fun _ _ => mul_pos hk₀ hσ)
  have hr : ContinuousOn (fun t : ℝ × Aux => k*σ/t.1^2) (S ×ˢ univ) :=
    continuousOn_const.div (continuous_fst.continuousOn.pow 2)
      (fun t ht => pow_ne_zero _ (hs t.1 ht.1).ne')
  have hin : ContinuousOn (Function.uncurry (input b k σ h)) (S ×ˢ univ) :=
    vec_continuousOn four_dim hr (hi.comp continuous_fst.continuousOn hm) hv
      (fun t ht => div_pos (mul_pos hk₀ hσ) (pow_pos (hs t.1 ht.1) 2))
  exact ((hin.inner (𝕜:=ℂ) (continuousOn_const (c:=f))).norm.pow 2).add
    ((hout.inner (𝕜:=ℂ) (continuousOn_const (c:=g))).norm.pow 2)

theorem polar_cont (k H : ℝ) : Continuous (polarMajor k H) := by
  unfold polarMajor major; fun_prop

theorem score_integral {b k σ H h : ℝ} (hb : 1 ≤ b) (hσ : 0 < σ) (hk₀ : 0 < k)
    (hk : k ≤ 1/32) (hH : 0 ≤ H) {S : Set ℝ} (hS : IsCompact S) (hs : S ⊆ Ioc 0 1)
    (he : ∀ τ ∈ S, let p := params b σ τ h τ
      |errA b p| ≤ H ∧ |errB b p| ≤ H ∧ |errC b p| ≤ H)
    (f g : H4) (z : Aux) :
    (∫ τ in S, score b k σ h f g τ z) ≤
      cost b (2*H/k)*π*(k*σ) * (‖f‖^2+‖g‖^2) := by
  have ht : ∀ t ∈ S, 0 < t := fun _ ht => (hs ht).1
  have hb₀ := zero_lt_one.trans_le hb
  have hc : 0 ≤ 2*H/k := by positivity
  have hr : 0 < k*σ := by positivity
  have hm : MapsTo (fun t => (t,z)) S (S ×ˢ (univ : Set Aux)) := fun _ h => ⟨h,mem_univ z⟩
  obtain ⟨ho,hi⟩ := phase_cont hb₀ σ h (m:=id) continuousOn_id ht ht
  obtain ⟨hu,hv⟩ := linear_continuous hb₀ hk σ h ht
  have hu' := hu.comp (continuousOn_id.prodMk continuousOn_const) hm
  have hv' := hv.comp (continuousOn_id.prodMk continuousOn_const) hm
  have h₁ := fun τ hτ => (phase_close hσ (ht τ hτ) hk₀ (he τ hτ)).1
  have h₂ := fun τ hτ => (phase_close hσ (ht τ hτ) hk₀ (he τ hτ)).2
  have hr' : ContinuousOn (fun τ => k*σ/τ^2) S := continuousOn_const.div (continuousOn_id.pow 2)
    (fun t h => pow_ne_zero 2 (ht t h).ne')
  have hO : ContinuousOn (fun τ => output b k σ h τ z) S :=
    vec_continuousOn four_dim continuousOn_const ho hu' (fun _ _ => hr)
  have hI : ContinuousOn (fun τ => input b k σ h τ z) S :=
    vec_continuousOn four_dim hr' hi hv' (fun t h => div_pos hr (pow_pos (ht t h) 2))
  have hs' : S ⊆ Ioc 0 (2*1) := fun t h => ⟨ht t h, (hs h).2.trans (by norm_num)⟩
  have hA := output_analysis four_dim hb hr (le_refl 1) hc hS hs' ho hu' h₁ g
  have hB := input_low_analysis four_dim hb hr hc hS ht hi hv' h₂ f
  simp only [one_pow, mul_one] at hA
  unfold score
  rw [integral_add (f:=fun τ => ‖inner ℂ (input b k σ h τ z) f‖^2)
    (g:=fun τ => ‖inner ℂ (output b k σ h τ z) g‖^2) (((hI.inner (𝕜:=ℂ) (continuousOn_const (c:=f))).norm.pow 2).integrableOn_compact hS)
    (((hO.inner (𝕜:=ℂ) (continuousOn_const (c:=g))).norm.pow 2).integrableOn_compact hS),mul_add]
  exact add_le_add hB hA

def lowCost (b k H : ℝ) := (∫ z, polarMajor k H z) * cost b (2*H/k)*π/k

theorem lowCost_nonneg (b H : ℝ) {k : ℝ} (hk : 0 < k) : 0 ≤ lowCost b k H :=
  div_nonneg (mul_nonneg (mul_nonneg (integral_nonneg (polar_nonneg _ _))
    (cost_nonneg _ _)) pi_pos.le) hk.le

theorem low_central_slice {ε k σ H h : ℝ} (hσ : 0 < σ) (hk₀ : 0 < k)
    (hk : k ≤ 1/32) (hH : 0 ≤ H) {S : Set ℝ} (hS : IsCompact S) (hs : S ⊆ Ioc 0 1)
    (he : ∀ τ ∈ S, let p := params (shearB ε) σ τ h τ
      |errA (shearB ε) p| ≤ H ∧ |errB (shearB ε) p| ≤ H ∧ |errC (shearB ε) p| ≤ H)
    (hrem : ∀ τ ∈ S, 0 ≤ remB (shearB ε) k (params (shearB ε) σ τ h τ))
    (f g : PhysicalH 4) :
    (∫ τ in S, ‖inner ℂ g (globalShearFamily 4 ε hσ (τ,time (shearB ε) σ τ h) f)‖) ≤
      lowCost (shearB ε) k H / σ * (‖f‖^2+‖g‖^2) := by
  let b := shearB ε
  let F := cartesianView 4 f
  let G := cartesianView 4 g
  let T := fun τ z => polarMajor k H z * score b k σ h F G τ z
  let D := cost b (2*H/k)*π*(k*σ) * (‖F‖^2+‖G‖^2)
  have ht : ∀ t ∈ S, 0 < t := fun _ ht => (hs ht).1
  have hb : 1 ≤ b := shearB_one_le ε
  have hc : ContinuousOn (Function.uncurry T) (S ×ˢ univ) := by
    exact ((polar_cont k H).comp continuous_snd).continuousOn.mul
      (score_cont (zero_lt_one.trans_le hb) hσ hk₀ hk h ht F G)
  have hn : ∀ τ z, 0 ≤ T τ z := fun τ z =>
    mul_nonneg (polar_nonneg _ _ _) (score_nonneg _ _ _ _ _ _ τ z)
  have hm := (polar_integrable hk₀ H).mul_const D
  have hu (z : Aux) : (∫ τ in S, T τ z) ≤ polarMajor k H z * D := by
    unfold T
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (score_integral hb hσ hk₀ hk hH hS hs he F G z)
      (polar_nonneg _ _ _)
  refine (column_estimate hS hc hn hm hu (show 0 ≤ ((k*σ)^2)⁻¹ by positivity)
    (fun _ => norm_nonneg _) ?_).trans_eq ?_
  · intro τ hτ hi
    rw [physical_low_resolve hσ (ht τ hτ) hk₀ hk (hrem τ hτ),norm_mul]
    refine mul_le_mul (lowFactor_bound hb hσ (ht τ hτ) hk₀) ?_ (norm_nonneg _) (by positivity)
    refine norm_integral_le_of_norm_le hi (ae_of_all _ fun z => ?_)
    rw [norm_mul,norm_mul,norm_inner_symm (cartesianView 4 g)]
    have hC : |errC b (params b σ τ h τ)/2| ≤ H := by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith only [hH,show |errC b (params b σ τ h τ)| ≤ H from (he τ hτ).2.2]
    refine mul_le_mul (polar_bound hk₀ hC _) ?_ (by positivity) (polar_nonneg _ _ _)
    let u := ‖inner ℂ (input b k σ h τ z) F‖
    let v := ‖inner ℂ (output b k σ h τ z) G‖
    change u*v ≤ u^2 + v^2
    nlinarith only [sq_nonneg (u-v),sq_nonneg u,sq_nonneg v]
  · rw [integral_mul_const]
    unfold D F G lowCost b
    simp only [LinearIsometryEquiv.norm_map]
    field_simp

/-- Uniform bound on the whole low time interval, in the original
operator variables, including the Jacobian σ from dt=σ dh. -/
theorem physical_low_uniform (ε L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, ∀ hσ : 0 < σ, ∀ h : ℝ, |h| ≤ L →
    ∀ f g : PhysicalH 4, σ * (∫ τ in Icc σ 1,
      ‖inner ℂ g (globalShearFamily 4 ε hσ (τ,time (shearB ε) σ τ h) f)‖) ≤
        C * (‖f‖^2+‖g‖^2) := by
  have hb := shearB_one_le ε
  obtain ⟨k,hk₀,hk,hr⟩ := low_width hb L
  obtain ⟨H,hH,he⟩ := err_bound hb L
  refine ⟨lowCost (shearB ε) k H, lowCost_nonneg _ _ hk₀, ?_⟩
  intro σ hσ h hh f g
  have hm : Icc σ 1 ⊆ Ioc 0 1 := fun _ h => ⟨hσ.trans_le h.1,h.2⟩
  have h₁ := low_central_slice hσ hk₀ hk (zero_le_one.trans hH) isCompact_Icc hm
    (fun τ ht => he σ τ h τ hσ ht.1 hh (hσ.trans_le ht.1) ht.2 le_rfl)
    (fun τ ht => hr σ τ h hσ ht.1 ht.2 hh) f g
  exact (mul_le_mul_of_nonneg_left h₁ hσ.le).trans_eq (by field_simp)

end Flandrin.OpposingCenter.Pure
