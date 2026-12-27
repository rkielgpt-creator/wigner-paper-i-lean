module
public import WignerCenterPhysicalHighAstra

@[expose] public section
/-! Applying the two time-analysis bounds to every translated pair,
uniformly over the modulation frequency and the translation. -/
noncomputable section
namespace Flandrin.OpposingCenter.Pure
open MeasureTheory Set Real OpposingCutoff OpposingCutoff.Small OpposingGlobal
open Wigner.Opposing.Tube hiding alpha beta

variable {b σ τ H q h : ℝ} {S : Set ℝ}

theorem high_phases_close (hσ : 0 < σ)
    (he : let p := params b σ τ h 1
      |errA b p| ≤ H ∧ |errB b p| ≤ H ∧ |errC b p| ≤ H) :
    |hpA b σ h τ + 2*hpD b σ h τ - -alpha b τ| ≤ (12*H)*(σ/4) ∧
    |hpB b σ h τ - 2*hpD b σ h τ - beta b τ| ≤ (12*H)*(σ/4) := by
  have ha : |hpA b σ h τ - -alpha b τ| ≤ (2*H/1)*(1*σ) :=
    (phase_close hσ zero_lt_one zero_lt_one he).1
  have hc : |hpB b σ h τ - beta b τ| ≤ (2*H/1)*(1*σ/1^2) :=
    (phase_close hσ zero_lt_one zero_lt_one he).2
  have hd := hpD_bound hσ he.2.2
  rw [abs_le] at ha hc hd
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem high_cont (hb : 0 < b) (σ h : ℝ) (hs : ∀ t ∈ S, 0 < t) :
    ContinuousOn (fun t => hpA b σ h t + 2*hpD b σ h t) S ∧
    ContinuousOn (fun t => hpB b σ h t - 2*hpD b σ h t) S ∧
    ContinuousOn (Function.uncurry (hpOut b σ h)) (S ×ˢ univ) ∧
    ContinuousOn (Function.uncurry (hpIn b σ h)) (S ×ˢ univ) := by
  have hm : ContinuousOn (fun _ : ℝ => (1:ℝ)) S := continuousOn_const
  obtain ⟨ha,hc⟩ := phase_cont hb σ h hm hs (fun _ _ => zero_lt_one)
  have hp := params_cont b σ h hm hs
  have hen : Continuous (den b) := by unfold den; fun_prop
  have ht := (continuousOn_const (c:=σ)).div (hen.comp_continuousOn hp)
    (fun t _ => (den_pos hb _).ne')
  have hu : ContinuousOn (hpU b σ h) S :=
    ht.sqrt.mul ((show Continuous U by unfold U; fun_prop).comp_continuousOn hp)
  have hv : ContinuousOn (hpV b σ h) S :=
    ht.sqrt.mul ((show Continuous V by unfold V; fun_prop).comp_continuousOn hp)
  have hd : ContinuousOn (hpD b σ h) S :=
    continuousOn_const.mul (((err_cont hb).2.2.comp_continuousOn hp).div_const 2)
  have h₂ : ContinuousOn (fun t => 2*hpD b σ h t) S := continuousOn_const.mul hd
  have hf : MapsTo Prod.fst (S ×ˢ (univ : Set HighAux)) S := fun _ h => h.1
  change ContinuousOn (hpA b σ h) S at ha
  change ContinuousOn (hpB b σ h) S at hc
  have ha' := ha.comp continuous_fst.continuousOn hf
  have hc' := hc.comp continuous_fst.continuousOn hf
  have hu' := hu.comp continuous_fst.continuousOn hf
  have hv' := hv.comp continuous_fst.continuousOn hf
  refine ⟨ha.add h₂, hc.sub h₂, ?_, ?_⟩
  · unfold Function.uncurry hpOut highOutLinear
    exact ((continuousOn_const (c:=(2:ℝ))).mul ha').smul (by fun_prop) |>.add
      (((continuousOn_const (c:=(2:ℝ))).mul hu').smul (by fun_prop))
  · unfold Function.uncurry hpIn highInLinear
    exact ((continuousOn_const (c:=(-2:ℝ))).mul hc').smul (by fun_prop) |>.add
      (((continuousOn_const (c:=(2:ℝ))).mul hv').smul (by fun_prop))

theorem highScore_cont (hb : 0 < b) (hσ : 0 < σ) (h : ℝ)
    (hs : ∀ t ∈ S, 0 < t) (f g : H4) :
    ContinuousOn (Function.uncurry (highScore b hσ h f g)) (S ×ˢ univ) := by
  obtain ⟨ha,hc,hu,hv⟩ := high_cont hb σ h hs
  have hf : MapsTo Prod.fst (S ×ˢ (univ : Set HighAux)) S := fun _ h => h.1
  have ho : ContinuousOn (Function.uncurry (hpOutput b σ h)) (S ×ˢ univ) :=
    vec_continuousOn four_dim continuousOn_const (ha.comp continuous_fst.continuousOn hf) hu
      (fun _ _ => quarter_pos hσ)
  have hi : ContinuousOn (Function.uncurry (hpInput b σ h)) (S ×ˢ univ) :=
    vec_continuousOn four_dim continuousOn_const (hc.comp continuous_fst.continuousOn hf) hv
      (fun _ _ => quarter_pos hσ)
  have hF : Continuous (fun t : ℝ × HighAux => localData (quarter_pos hσ) f (-t.2.1)) :=
    (localData_continuous _ _).comp (by fun_prop)
  have hG : Continuous (fun t : ℝ × HighAux => localData (quarter_pos hσ) g t.2.1) :=
    (localData_continuous _ _).comp (by fun_prop)
  have hm : Continuous (fun t : ℝ × HighAux => major 1 0 t.2.2) := by unfold major; fun_prop
  exact hm.continuousOn.mul (((hi.inner (𝕜:=ℂ) hF.continuousOn).norm.pow 2).add
    ((ho.inner (𝕜:=ℂ) hG.continuousOn).norm.pow 2))

def scoreCost (b H σ q : ℝ) := cost b (12*H)*π*(σ/4*q^2)

theorem highScore_integral (hb : 1 ≤ b) (hσ : 0 < σ) (hq : 1 ≤ q) (hH : 0 ≤ H)
    (hS : IsCompact S) (hs : S ⊆ Ioc 0 (2*q))
    (he : ∀ τ ∈ S, let p := params b σ τ h 1
      |errA b p| ≤ H ∧ |errB b p| ≤ H ∧ |errC b p| ≤ H)
    (f g : H4) (w : HighAux) :
    (∫ τ in S, highScore b hσ h f g τ w) ≤
      localSum (quarter_pos hσ) f g w.1 * major 1 0 w.2 * scoreCost b H σ q := by
  have ht : ∀ t ∈ S, 0 < t := fun _ ht => (hs ht).1
  have hC : 0 ≤ 12*H := by positivity
  have hr := quarter_pos hσ
  have hm : MapsTo (fun t => (t,w)) S (S ×ˢ (univ : Set HighAux)) := fun _ h => ⟨h,mem_univ w⟩
  obtain ⟨ha,hc,hu,hv⟩ := high_cont (zero_lt_one.trans_le hb) σ h ht
  have hu' := hu.comp (continuousOn_id.prodMk continuousOn_const) hm
  have hv' := hv.comp (continuousOn_id.prodMk continuousOn_const) hm
  have h₁ := fun τ hτ => (high_phases_close hσ (he τ hτ)).1
  have h₂ := fun τ hτ => (high_phases_close hσ (he τ hτ)).2
  have hO : ContinuousOn (fun τ => hpOutput b σ h τ w) S :=
    vec_continuousOn four_dim continuousOn_const ha hu' (fun _ _ => hr)
  have hI : ContinuousOn (fun τ => hpInput b σ h τ w) S :=
    vec_continuousOn four_dim continuousOn_const hc hv' (fun _ _ => hr)
  let F := localData hr f (-w.1)
  let G := localData hr g w.1
  have hA := output_analysis four_dim hb hr hq hC hS hs ha hu' h₁ G
  have hB := input_high_analysis four_dim hb hr hq hC hS hs hc hv' h₂ F
  unfold highScore
  rw [integral_const_mul,integral_add (f:=fun τ => ‖inner ℂ (hpInput b σ h τ w) F‖^2)
    (g:=fun τ => ‖inner ℂ (hpOutput b σ h τ w) G‖^2)
    (((hI.inner (𝕜:=ℂ) (continuousOn_const (c:=F))).norm.pow 2).integrableOn_compact hS)
    (((hO.inner (𝕜:=ℂ) (continuousOn_const (c:=G))).norm.pow 2).integrableOn_compact hS)]
  refine (mul_le_mul_of_nonneg_left (add_le_add hB hA) (major_nonneg 1 0 w.2)).trans_eq ?_
  unfold F G scoreCost localSum
  ring

theorem high_auxiliary_bound (b : ℝ) (hσ : 0 < σ) (h : ℝ) (f g : H4) (τ : ℝ)
    (hi : Integrable (highScore b hσ h f g τ) (volume : Measure HighAux)) :
    ‖∫ z, ∫ ξ, highPair b hσ h f g τ (z,ξ)‖ ≤ ∫ w, highScore b hσ h f g τ w := by
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  refine norm_integral_le_of_norm_le hi.integral_prod_left ?_
  filter_upwards [hi.prod_right_ae] with z hz
  exact norm_integral_le_of_norm_le hz (ae_of_all _ fun ξ => highPair_bound _ _ _ _ _ _ (z,ξ))

def highCost (b H : ℝ) :=
  16*(1+(2*H)^2) * (∫ ξ, major 1 0 ξ) * cost b (12*H) * π

theorem highCost_nonneg (b H : ℝ) : 0 ≤ highCost b H := by
  have h : 0 ≤ ∫ ξ, major 1 0 ξ := integral_nonneg (major_nonneg _ _)
  have hg := cost_nonneg b (12*H)
  unfold highCost; positivity

/-- Uniform estimate over each full high dyadic band, with dt=σ dh.
The spectator factor will contribute a further q⁻¹ for j≤2. -/
theorem physical_high_uniform (ε L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, ∀ hσ : 0 < σ, σ ≤ 1 →
    ∀ h : ℝ, |h| ≤ L → ∀ q : ℝ, 1 ≤ q → ∀ f g : PhysicalH 4,
    σ * (∫ τ in Icc q (2*q),
      ‖inner ℂ g (globalShearFamily 4 ε hσ (τ,time (shearB ε) σ τ h) f)‖) ≤
        C * (‖f‖^2+‖g‖^2) := by
  let b := shearB ε
  have hb : 1 ≤ b := shearB_one_le ε
  obtain ⟨H,hH,he⟩ := err_bound hb L
  refine ⟨highCost b H,highCost_nonneg _ _,?_⟩
  intro σ hσ hσ1 h hh q hq f g
  let F := cartesianView 4 f
  let G := cartesianView 4 g
  let S := Icc q (2*q)
  have hq₀ := zero_lt_one.trans_le hq
  have hs : S ⊆ Ioc 0 (2*q) := fun τ hτ => ⟨hq₀.trans_le hτ.1,hτ.2⟩
  have h₁ := fun τ (hτ : τ ∈ S) => he σ τ h 1 hσ ((hσ1.trans hq).trans hτ.1)
    hh zero_lt_one le_rfl (hq.trans hτ.1)
  have hc := highScore_cont (zero_lt_one.trans_le hb) hσ h (S:=S) (fun τ ht => (hs ht).1) F G
  obtain ⟨hl,hl'⟩ := localSum_integral (quarter_pos hσ) F G
  have hi : Integrable (fun w : HighAux => localSum (quarter_pos hσ) F G w.1 * major 1 0 w.2 *
      scoreCost b H σ q) (volume : Measure HighAux) :=
    (hl.mul_prod (major_integrable zero_lt_one 0)).mul_const _
  have hu := highScore_integral hb hσ hq (zero_le_one.trans hH) isCompact_Icc hs h₁ F G
  have hB : 0 ≤ 16*(1+(2*H)^2)/(π^2*q^2) := by positivity
  have ht (τ : ℝ) (hτ : τ ∈ S) (hj : Integrable (highScore b hσ h F G τ)) :
      ‖inner ℂ g (globalShearFamily 4 ε hσ (τ,time b σ τ h) f)‖ ≤
        16*(1+(2*H)^2)/(π^2*q^2) * ∫ w, highScore b hσ h F G τ w := by
    rw [physical_high_resolve hσ (hs hτ).1,norm_mul]
    exact mul_le_mul (normalized_high_bound hb hσ hq hτ.1 (h₁ τ hτ).2.2)
      (high_auxiliary_bound b hσ h F G τ hj) (norm_nonneg _) hB
  have hbound := column_estimate isCompact_Icc hc (highScore_nonneg b hσ h F G) hi hu
    hB (fun τ => norm_nonneg (inner ℂ g (globalShearFamily 4 ε hσ (τ,time b σ τ h) f))) ht
  refine (mul_le_mul_of_nonneg_left hbound hσ.le).trans_eq ?_
  rw [integral_mul_const,Measure.volume_eq_prod,integral_prod_mul
    (localSum (quarter_pos hσ) F G) (major 1 0),hl']
  unfold F G scoreCost highCost
  simp only [LinearIsometryEquiv.norm_map]
  field_simp
  ring

end Flandrin.OpposingCenter.Pure
