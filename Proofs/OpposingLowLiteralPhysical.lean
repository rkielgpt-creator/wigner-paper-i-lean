module
public import OpposingLowContinuousBand

@[expose] public section

/-! Both low estimates on a *common* physical kernel. The dyadic mask H
is the only fixed panel factor. The central deletions, relative cutoff,
low-frequency cutoff and retained total-energy cutoff vary with the
shell, and are included before radialization. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff Flandrin.OpposingByParts
open scoped ContDiff Interval Topology

variable {a b c d r δ μ K : ℝ} {s : Params}

theorem WholeBound.mono {G : ℝ → ℝ → ℂ} {C D : ℝ}
    (h : WholeBound G C) (hcd : C ≤ D) : WholeBound G D := by
  intro f hf
  exact ⟨(h f hf).1,(h f hf).2.trans (mul_le_mul_of_nonneg_right hcd (ltwo_nonneg f))⟩

def literalBand (e c₀ L : ℝ) (j : ℕ) (χ : ℝ → ℂ) (ζ ψτ ψE : ℝ → ℝ)
    (H : VAmplitude) (s : Params) (n : ℕ) :=
  radialBand e j χ (lowLiteralMaskDot (shearB e) c₀ L ζ ψτ ψE H s) n s

def fastRate (N : ℕ) (s : Params) := √s.lambda*s.rho/(1+nonresRateDot s)^N

theorem fastRate_nonneg (N : ℕ) (hR : 1 ≤ s.R) (hq : 0 < s.q)
    (he : 0 < s.eta) (hr : 0 < s.rho) : 0 ≤ fastRate N s := by
  have ht : 0 < nonresRateDot s :=
    mul_pos (mul_pos (mul_pos (zero_lt_one.trans_le hR) hq) he) (lowNonresScale_pos_dot hq)
  unfold fastRate
  positivity

/-- Uniform bounds in physical energy coordinates across the central
ratios and both nonresonant tails. Smallness of q and η is deduced
from the cutoffs on active shells. The threshold K is at least one. -/
theorem literal_physical_low (hp : Panel a b c d r) (e : ℝ) :
    ∃ δ₀ K : ℝ, 0 < δ₀ ∧ 1 ≤ K ∧
      ∀ (N j : ℕ) (L c₀ τ₀ : ℝ) (ζ ψτ ψE : ℝ → ℝ) (χ : ℝ → ℂ) (H : VAmplitude),
        16*shearB e ≤ L → 0 < c₀ → c₀ ≤ 1 → 5*c₀ ≤ δ₀ → τ₀ ≤ 1/4 → 2*τ₀ ≤ δ₀ →
        LowPlateauDot ζ → (∀ x, τ₀ < x → ψτ x = 0) →
        ContDiff ℝ ∞ ψτ → ContDiff ℝ ∞ ψE → ContDiff ℝ ∞ χ → ChartMask a b c d H →
        ∃ C : ℝ, 1 ≤ C ∧ ∀ s : Params,
          1 ≤ s.R → 0 < s.q → 0 < s.eta → s.g ∈ gBand → 0 < s.rho → s.rho ≤ 1 →
          ∀ n : ℕ,
          Continuous (Function.uncurry (literalBand e c₀ L j χ ζ ψτ ψE H s n)) ∧
          (Scene s 64 → WholeBound (literalBand e c₀ L j χ ζ ψτ ψE H s n)
            (C*(s.rho/s.eta))) ∧
          (K*s.rho ≤ s.eta → (s.eta ≤ s.q/64 ∨ 32*s.q ≤ s.eta) →
            WholeBound (literalBand e c₀ L j χ ζ ψτ ψE H s n) (C*fastRate N s)) := by
  obtain ⟨v,hv,hcentral⟩ := resonant_family hp e 64
  obtain ⟨w,K₀,hw,_,hfast⟩ := nonresonant_uniform_angle_dot hp e
  obtain ⟨δ,μ,hb⟩ := band_exists (shear_pos e)
  let δ₀ := min (min v w) (min (δ/2) (1/(8*shearB e)))
  have hdv : δ₀ ≤ v := (min_le_left _ _).trans (min_le_left _ _)
  have hdw : δ₀ ≤ w := (min_le_left _ _).trans (min_le_right _ _)
  have hd8 : δ₀ ≤ 1/(8*shearB e) := (min_le_right _ _).trans (min_le_right _ _)
  have hd : 2*δ₀ ≤ δ := by
    have hh : δ₀ ≤ δ/2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hβ : 0 < shearB e := zero_lt_one.trans_le (shear_pos e)
  have hd₀ : 0 < δ₀ := lt_min (lt_min hv hw) (lt_min (half_pos hb.radius) (by positivity))
  refine ⟨δ₀,max 1 K₀,hd₀,le_max_left _ _,?_⟩
  intro N j L c₀ τ₀ ζ ψτ ψE χ H hL hc₀ hc₁ hcδ hτ₀ hτδ hζ hτsupp hτ hE hχ hh
  let A := L/(16*shearB e)
  let J := lowLiteralMaskDot (shearB e) c₀ L ζ ψτ ψE H
  let I := {s : Params // Shell δ₀ A s ∧ Scene s 64}
  let T := {s : Params // Shell δ₀ A s ∧ K₀*s.rho ≤ s.eta ∧
    (s.eta ≤ s.q/64 ∨ 32*s.q ≤ s.eta)}
  have hu (ι : Type) (f : ι → Params) (hs : ∀ i, Shell δ₀ A (f i)) :
      UniformChartMaskDot a b c d (fun i => J (f i)) :=
    lowLiteralMask_uniform_dot hb hd hc₀ hL hζ hτ hE hh hs
  have hI := hu I Subtype.val (fun i => i.property.1)
  have hT := hu T Subtype.val (fun i => i.property.1)
  obtain ⟨C,hC,hc⟩ := hcentral I A j χ (fun i => J i.val) Subtype.val hχ
    ⟨hI.chartMask,hI.control⟩ (fun i => i.property.1.extend hdv) (fun i => i.property.2)
  obtain ⟨D,hD,ht⟩ := hfast T N j A χ Subtype.val (fun i => J i.val) hχ hT
    (fun i => i.property.1.extend hdw) (fun i => i.property.2.1) (fun i => i.property.2.2)
  let P := max 1 (max (‖sphericalConstant‖*C) (‖sphericalConstant‖*D))
  have hp₁ : 1 ≤ P := le_max_left _ _
  have hp₀ := zero_le_one.trans hp₁
  refine ⟨P,hp₁,?_⟩
  intro s hR hq he hg hr hr' n
  have hf := fastRate_nonneg N hR hq he hr
  by_cases hz : ∃ x, J s x ≠ 0
  · obtain ⟨hq',he'⟩ := lowLiteralMask_active_small_dot (shear_pos e) hc₀ hc₁
      hτ₀ hτsupp hζ hh hq he hz
    have hs := lowLiteralMask_shell_guard_dot hb hd hL hζ hh hR hq (hq'.trans hτδ)
      he (he'.trans hcδ) hr hr' hg hz
    have hm := (hu Unit (fun _ => s) (fun _ => hs)).chartMask ()
    refine ⟨radial_continuous_low hp hb hd hd8 j n hχ hm hs,?_,?_⟩
    · intro hscene
      let i : I := ⟨s,hs,hscene⟩
      have hl := radial_lift_low hp hb hd hd8 j n hχ (hI.chartMask i) hs
        (C:=C*(s.rho/s.eta)) (by positivity) (hc i n)
      rw [← mul_assoc] at hl
      exact hl.mono (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
    · intro hin htail
      have hk := (mul_le_mul_of_nonneg_right (le_max_right 1 K₀) hr.le).trans hin
      let i : T := ⟨s,hs,hk,htail⟩
      have hbound : Bound a b (angularMean (harmonicFamily e j χ (J s) n s))
          (D*fastRate N s) := by
        rw [fastRate,← mul_div_assoc]
        exact ht i n
      have hl := radial_lift_low hp hb hd hd8 j n hχ (hT.chartMask i) hs
        (mul_nonneg (zero_le_one.trans hD) hf) hbound
      rw [← mul_assoc] at hl
      exact hl.mono (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) hf)
  · have hzero : ∀ x, J s x = 0 := by
      intro x
      by_contra h
      exact hz ⟨x,h⟩
    have hnil : radialBand e j χ (J s) n s = fun _ _ => 0 := by
      funext u v
      simp [radialBand,hzero]
    refine ⟨?_,fun _ => radial_zero_low e j n χ s hzero (by positivity),
      fun _ _ => radial_zero_low e j n χ s hzero (mul_nonneg hp₀ hf)⟩
    change Continuous (Function.uncurry (radialBand e j χ (J s) n s))
    rw [hnil]
    exact continuous_const

end Flandrin.OpposingTemporal.Stationary.Low
