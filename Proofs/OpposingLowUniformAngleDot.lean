module
public import OpposingLowUniformFamilyBoundDot
public import OpposingLowNonresonantAngleDot

@[expose] public section

/-! Apply the full uniform-family estimate to the actual normalized
angular mean, then instantiate the literal scale-dependent inner
and relative cutoffs (not an abstract uniform-control hypothesis).
The mask is independent of θ for each fixed scale, as in the
manuscript, but varies over scales. Identically zero shells are
removed without imposing an artificial lower-detuning condition. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingCutoff Flandrin.OpposingByParts Flandrin.OpposingTemporal
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace
attribute [local instance] Measure.Subtype.measureSpace

variable {ι κ : Type} {a b c d r δ₀ L : ℝ}

theorem UniformChartMaskDot.reindex {H : ι→VAmplitude}
    (h : UniformChartMaskDot a b c d H) (f : κ→ι) :
    UniformChartMaskDot a b c d (fun k=>H (f k)) := by
  obtain ⟨P,hP,hPi,hP0⟩ := h.space
  exact ⟨fun k=>h.smooth (f k),⟨P,hP,hPi,fun k=>hP0 (f k)⟩,
    fun k=>h.band (f k),h.control.pre f⟩

theorem nonresonant_uniform_angle_dot (hp : Panel a b c d r) (e : ℝ) :
    ∃ δ₀ K0 : ℝ, 0<δ₀ ∧ 0<K0 ∧
      ∀ (ι : Type) (N j : ℕ) (L : ℝ) (χ : ℝ→ℂ)
        (f : ι→Params) (H : ι→VAmplitude),
        ContDiff ℝ ∞ χ → UniformChartMaskDot a b c d H →
        (∀ i, Shell δ₀ L (f i)) →
        (∀ i, K0*(f i).rho≤(f i).eta) →
        (∀ i, (f i).eta≤(f i).q/64 ∨ 32*(f i).q≤(f i).eta) →
        ∃ C : ℝ, 1≤C ∧ ∀ i (n : ℕ),
          Bound a b (angularMean (harmonicFamily e j χ (H i) n (f i)))
            (C*(√(f i).lambda*(f i).rho)/(1+nonresRateDot (f i))^N) := by
  obtain ⟨v,K0,hv,hK,hFixed⟩ := nonresonant_uniform_fixed_angle_dot hp e
  obtain ⟨δ,μ,hb⟩ := band_exists (shear_pos e)
  let δ₀ := min v (min (δ/2) (1/(8*shearB e)))
  have hdv : δ₀≤v := min_le_left _ _
  have hd8 : δ₀≤1/(8*shearB e) := (min_le_right _ _).trans (min_le_right _ _)
  have hd : 2*δ₀≤δ := by
    have hh : δ₀≤δ/2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hβ0 : 0<shearB e := zero_lt_one.trans_le (shear_pos e)
  have hd0 : 0<δ₀ := lt_min hv (lt_min (half_pos hb.radius) (by positivity))
  refine ⟨δ₀,K0,hd0,hK,?_⟩
  intro I N j L χ f H hχ hh hs hin hband
  let clamp (θ : ℝ) := max 0 (min (2*Real.pi) θ)
  have hcl (θ : ℝ) : |clamp θ|≤2*Real.pi := by
    have h0 : 0≤clamp θ := le_max_left _ _
    rw [abs_of_nonneg h0]
    exact max_le (by positivity) (min_le_left _ _)
  let J := I × ℝ
  let fJ (k : J) := withAngle (f k.1) (clamp k.2)
  let HJ (k : J) := H k.1
  obtain ⟨C,hC,hFixed'⟩ := hFixed J N j L χ fJ HJ hχ (hh.reindex Prod.fst)
    (fun k=>((hs k.1).angle _).extend hdv) (fun k=>hin k.1)
    (fun k=>hband k.1) (fun k=>hcl k.2)
  refine ⟨C,hC,?_⟩
  intro i n
  let s := f i
  let F := harmonicFamily e j χ (H i) n s
  let G (θ U W : ℝ) := F (clamp θ) U W
  have hF : jointly F := nonres_harmonic_joint_dot hp hb hd hd8 (hs i) j n hχ (hh.chartMask i)
  have hG : jointly G := by
    unfold jointly G
    exact hF.comp (show Continuous (fun p : Physical=>(clamp p.1,p.2.1,p.2.2)) by
      unfold clamp
      fun_prop)
  have ht (θ : ℝ) : Bound a b (G θ)
      (C*(√s.lambda*s.rho)/(1+nonresRateDot s)^N) := hFixed' (i,θ) n
  have hz (U : ℝ) (hU : U∉Icc c d) (θ W : ℝ) : G θ U W=0 :=
    (hh.chartMask i).zero_family e j n χ s U hU (clamp θ) W
  have hC0 : 0≤C*(√s.lambda*s.rho)/(1+nonresRateDot s)^N :=
    div_nonneg (mul_nonneg (zero_le_one.trans hC)
      (mul_nonneg (sqrt_nonneg _) (hs i).rho.le))
      (pow_nonneg (add_nonneg zero_le_one (nonres_rate_pos_dot (hs i)).le) _)
  have hMean := hG.mean_bound (isCompact_Icc (a:=c) (b:=d)) hz hC0 ht
  have he : angularMean G=angularMean F := by
    funext U W
    unfold angularMean G
    congr 1
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le (by positivity : (0:ℝ)≤2*Real.pi)] at hθ
    have hc : clamp θ=θ := by simp [clamp,min_eq_right hθ.2,max_eq_right hθ.1]
    change F (clamp θ) U W = F θ U W
    rw [hc]
  rw [he] at hMean
  exact hMean

/-- A vanishing literal mask implies an actual zero harmonic kernel,
including after the original angular normalization. -/
theorem lowLiteralMask_zero_angle_dot (e : ℝ) (j n : ℕ) (χ : ℝ→ℂ)
    (H : VAmplitude) (s : Params) (hz : ∀ x,H x=0) :
    angularMean (harmonicFamily e j χ H n s) = fun _ _=>0 := by
  funext U W
  simp [angularMean,harmonicFamily,resonantShell,atPhysicalG,hz]

theorem nonres_zero_bound_dot {C : ℝ} (hC : 0≤C) :
    Bound a b (fun _ _=>0) C := by
  intro u
  have he : applyKernel (fun _ _=>0) u = 0 := by
    funext U
    simp [applyKernel]
  rw [he]
  refine ⟨MemLp.zero,?_⟩
  simp [ltwo,mul_nonneg hC (norm_nonneg u)]

/-- Actual manuscript (6.11) on the two separated nonresonant low
tails, including the varying transition cutoffs. The sole fixed
mask is a smooth dyadic/positive-panel localization. Both inner
complements, relative detuning, low τ and retained total energy
are explicit physical factors. L≥16β is a harmless fixed large
cutoff choice; the relaxed shell follows from the actual retained
inner factor, and zero-mask shells are exactly zero. The small
q,η index ranges are the established low-frequency branch, not
extra per-shell derivative hypotheses. -/
theorem nonresonant_literal_transition_shell_dot (hp : Panel a b c d r) (e : ℝ) :
    ∃ δ₀ K0 : ℝ, 0<δ₀ ∧ 0<K0 ∧
      ∀ (N j : ℕ) (L c₀ : ℝ) (ζ ψτ ψE : ℝ→ℝ) (χ : ℝ→ℂ) (H : VAmplitude),
        16*shearB e≤L → 0<c₀ → LowPlateauDot ζ →
        ContDiff ℝ ∞ ψτ → ContDiff ℝ ∞ ψE → ContDiff ℝ ∞ χ → ChartMask a b c d H →
        ∃ C : ℝ, 1≤C ∧ ∀ s : Params,
          1≤s.R → 0<s.q → s.q≤δ₀ → 0<s.eta → s.eta≤δ₀ →
          s.g∈gBand → 0<s.rho → s.rho≤1 →
          K0*s.rho≤s.eta → (s.eta≤s.q/64 ∨ 32*s.q≤s.eta) → ∀ n : ℕ,
          Bound a b (angularMean (harmonicFamily e j χ
            (lowLiteralMaskDot (shearB e) c₀ L ζ ψτ ψE H s) n s))
            (C*(√s.lambda*s.rho)/(1+nonresRateDot s)^N) := by
  obtain ⟨v,K0,hv,hK,hbound⟩ := nonresonant_uniform_angle_dot hp e
  obtain ⟨δ,μ,hb⟩ := band_exists (shear_pos e)
  let δ₀ := min v (δ/2)
  have hdv : δ₀≤v := min_le_left _ _
  have hd : 2*δ₀≤δ := by
    have hh : δ₀≤δ/2 := min_le_right _ _
    linarith
  have hd0 : 0<δ₀ := lt_min hv (half_pos hb.radius)
  refine ⟨δ₀,K0,hd0,hK,?_⟩
  intro N j L c₀ ζ ψτ ψE χ H hL hc₀ hζ hτ hE hχ hh
  let I := {s : Params // Shell δ₀ (L/(16*shearB e)) s ∧
    K0*s.rho≤s.eta ∧ (s.eta≤s.q/64 ∨ 32*s.q≤s.eta)}
  let f : I→Params := Subtype.val
  let H' (i : I) := lowLiteralMaskDot (shearB e) c₀ L ζ ψτ ψE H (f i)
  have hs (i : I) : Shell δ₀ (L/(16*shearB e)) (f i) := i.property.1
  have hu : UniformChartMaskDot a b c d H' :=
    lowLiteralMask_uniform_dot hb hd hc₀ hL hζ hτ hE hh hs
  obtain ⟨C,hC,hbnd⟩ := hbound I N j (L/(16*shearB e)) χ f H' hχ hu
    (fun i=>(hs i).extend hdv) (fun i=>i.property.2.1) (fun i=>i.property.2.2)
  refine ⟨C,hC,?_⟩
  intro s hR hq hq' he he' hg hr hr' hinput hband n
  by_cases hz : ∃ x,lowLiteralMaskDot (shearB e) c₀ L ζ ψτ ψE H s x≠0
  · have hs' := lowLiteralMask_shell_guard_dot hb hd hL hζ hh hR hq hq' he he' hr hr' hg hz
    exact hbnd ⟨s,hs',hinput,hband⟩ n
  · have hzero : ∀ x,lowLiteralMaskDot (shearB e) c₀ L ζ ψτ ψE H s x=0 := by
      intro x
      by_contra h
      exact hz ⟨x,h⟩
    rw [lowLiteralMask_zero_angle_dot e j n χ _ s hzero]
    apply nonres_zero_bound_dot
    have hrate : 0<nonresRateDot s :=
      mul_pos (mul_pos (mul_pos (zero_lt_one.trans_le hR) hq) he) (lowNonresScale_pos_dot hq)
    exact div_nonneg (mul_nonneg (zero_le_one.trans hC) (mul_nonneg (sqrt_nonneg _) hr.le))
      (pow_nonneg (add_nonneg zero_le_one hrate.le) _)

#print axioms UniformChartMaskDot.reindex
#print axioms nonresonant_uniform_angle_dot
#print axioms lowLiteralMask_zero_angle_dot
#print axioms nonres_zero_bound_dot
#print axioms nonresonant_literal_transition_shell_dot
end Flandrin.OpposingTemporal.Stationary.Low
