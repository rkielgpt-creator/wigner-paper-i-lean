module
public import OpposingLowUniformAngleDot

@[expose] public section

/-! The literal relative cutoff itself enforces the small η branch.
This is a physical support calculation on the positive t branch,
not an assumption that an arbitrary scale-dependent mask is
uniformly regular. The exact qη and γ=ηg distinctions are retained.
A sufficiently small fixed low-τ cutoff enforces small q as well. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingCutoff Flandrin.OpposingByParts Flandrin.OpposingTemporal
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace
attribute [local instance] Measure.Subtype.measureSpace

variable {β c₀ τ t η g q z : ℝ} {ζ : ℝ→ℝ}

theorem low_relative_eta_bound_dot (hb : 1≤β) (hc₀ : 0<c₀) (hc₁ : c₀≤1)
    (hτ : 0<τ) (hτ' : τ≤1) (ht : 0≤t)
    (he : 0≤η) (hg : 1/2≤|g|)
    (hγ : gamma β τ t=η*g) (hζ : LowPlateauDot ζ)
    (hr : ζ ((t-Wigner.Opposing.Tube.center β τ)/(c₀*τ))≠0) :
    η≤5*c₀ := by
  let T := Wigner.Opposing.Tube.center β τ
  have hβ : 0<β := zero_lt_one.trans_le hb
  have hT := center_bounds hb hτ.le
  have hD : |t-T|≤2*(c₀*τ) := plateau_factor_nonzero_dot hζ (mul_pos hc₀ hτ) hr
  have hT4 : T≤4*β := by
    have h := mul_le_mul_of_nonneg_left hτ' (show 0≤2*β by positivity)
    have hT' : T≤2*β*(1+τ) := hT.2
    nlinarith only [hT',h]
  have hC : c₀*τ≤1 :=
    (mul_le_mul hc₁ hτ' hτ.le zero_le_one).trans_eq (by norm_num)
  have hsum : t+T≤10*β := by
    have hd := (abs_le.mp hD).2
    nlinarith only [hT4,hd,hC,hb]
  have hsum0 : 0≤t+T := add_nonneg ht ((by norm_num : (0:ℝ)≤2).trans hT.1)
  have heq := angular_detuning_exact (t:=t) hβ hτ
  rw [hγ] at heq
  have habs : |t-T| *(t+T)=8*β*τ*η*|g| := by
    calc
      _ = |(t-T)*(t+T)| := by rw [abs_mul,abs_of_nonneg hsum0]
      _ = |8*β*τ*(η*g)| := congrArg abs heq
      _ = _ := by
        simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8),
          abs_of_pos hβ,abs_of_pos hτ,abs_of_nonneg he] <;> ring
  have hup : |t-T| *(t+T)≤(2*(c₀*τ))*(10*β) :=
    mul_le_mul hD hsum hsum0 (by positivity)
  have hl := mul_le_mul_of_nonneg_left hg (show 0≤8*β*τ*η by positivity)
  have he' : (4*β*τ)*η≤(4*β*τ)*(5*c₀) := by
    nlinarith only [habs,hup,hl]
  exact (mul_le_mul_iff_right₀ (by positivity : 0<4*β*τ)).1 he'

variable {a b c d R δ₀ L τ₀ : ℝ}

/-- Direct support calculation even before placing the shell in
the small chart: on the retained positive-frequency and relative
cutoffs, the parameters obey q≤2τ₀ and η≤5c₀. In the totalized
auxiliary sqrt chart, the retained relative cutoff excludes t=0,
so the true γ identity follows from the same actual positive root. -/
theorem lowLiteralMask_active_small_dot (hb : 1≤β) (hc₀ : 0<c₀) (hc₁ : c₀≤1)
    (hτ₀ : τ₀≤1/4) {ψτ ψE : ℝ→ℝ} (hτsupp : ∀ x, τ₀<x → ψτ x=0)
    (hζ : LowPlateauDot ζ) {H : VAmplitude} (hh : ChartMask a b c d H)
    {s : Params} (hq : 0<s.q) (he : 0<s.eta)
    (hn : ∃ x, lowLiteralMaskDot β c₀ L ζ ψτ ψE H s x≠0) :
    s.q≤2*τ₀ ∧ s.eta≤5*c₀ := by
  obtain ⟨x,hx⟩ := hn
  have hH : H x≠0 := by
    intro hz
    exact hx (by simp [lowLiteralMaskDot,hz])
  have hp : x.1∈basicBox a b c d := by
    by_contra hn
    exact hH (hh.outside hn _)
  have hg : x.2∈gBand := by
    by_contra hn
    exact hH (hh.band _ _ hn)
  let z := x.1.2.1
  let τ := s.q*z
  let t := (withG s x.2).time β z
  let T := Wigner.Opposing.Tube.center β τ
  have hz : 1/2≤z := hp.2.1.1
  have hz0 : 0<z := by linarith
  have hτ : 0<τ := mul_pos hq hz0
  have hψ : ψτ τ≠0 := by
    intro hh'
    change ψτ (s.q*x.1.2.1)=0 at hh'
    exact hx (by simp [lowLiteralMaskDot,hh'])
  have hτ' : τ≤τ₀ := by
    by_contra hn
    exact hψ (hτsupp _ (lt_of_not_ge hn))
  have hq' : s.q≤2*τ₀ := by
    have hqz := mul_le_mul_of_nonneg_left hz hq.le
    change s.q*z≤τ₀ at hτ'
    linarith
  have hr : ζ ((t-T)/(c₀*τ))≠0 := by
    intro hh'
    change ζ (lowPhysicalDetuneDot β s x/(c₀*(s.q*x.1.2.1)))=0 at hh'
    exact hx (by simp [lowLiteralMaskDot,hh'])
  have hD := plateau_factor_nonzero_dot hζ (mul_pos hc₀ hτ) hr
  have hT := center_bounds hb hτ.le
  have h₁ : c₀*τ≤1/4 := by
    have h := mul_le_mul hc₁ (hτ'.trans hτ₀) hτ.le zero_le_one
    simpa using h
  have ht : 0<t := by
    change |t-T|≤2*(c₀*τ) at hD
    have hd := (abs_le.mp hD).1
    have hlo : 2≤T := hT.1
    linarith only [hd,hlo,h₁]
  have hroot : 0<lowRad β ((s.q,s.eta*x.2),z) := by
    apply Real.sqrt_pos.mp
    change 0<2*Real.sqrt (lowRad β ((s.q,s.eta*x.2),z)) at ht
    linarith
  have ht2 : t^2/4=1+β*(s.q*z)^2+2*β*(s.q*z)*(s.eta*x.2) := by
    change (2*Real.sqrt (lowRad β ((s.q,s.eta*x.2),z)))^2/4=_
    rw [mul_pow,Real.sq_sqrt hroot.le]
    unfold lowRad
    ring
  have hβ : 0<β := zero_lt_one.trans_le hb
  have hγ : gamma β τ t=s.eta*x.2 := by
    unfold gamma
    change (t^2/4-1-β*(s.q*z)^2)/(2*β*(s.q*z))=s.eta*x.2
    rw [ht2]
    field_simp [hβ.ne',hq.ne',hz0.ne'] <;> ring
  exact ⟨hq',low_relative_eta_bound_dot hb hc₀ hc₁ hτ
    (hτ'.trans (hτ₀.trans (by norm_num))) ht.le he.le hg.1 hγ hζ hr⟩

/-- Full literal low nonresonant cutoffs: the two small scale
conditions are now consequences of the selected smooth cutoffs,
except for identically zero shells which are treated exactly.
The remaining q,eta ratio classification and eta≥K0 rho specify
only the assigned two nonresonant branches of (6.11). -/
theorem nonresonant_literal_cutoff_shell_dot {r : ℝ} (hp : Panel a b c d r) (e : ℝ) :
    ∃ δ₀ K0 : ℝ, 0<δ₀ ∧ 0<K0 ∧
      ∀ (N j : ℕ) (L c₀ τ₀ : ℝ) (ζ ψτ ψE : ℝ→ℝ) (χ : ℝ→ℂ) (H : VAmplitude),
        16*shearB e≤L → 0<c₀ → c₀≤1 → 5*c₀≤δ₀ → τ₀≤1/4 → 2*τ₀≤δ₀ →
        LowPlateauDot ζ → (∀ x, τ₀<x → ψτ x=0) →
        ContDiff ℝ ∞ ψτ → ContDiff ℝ ∞ ψE → ContDiff ℝ ∞ χ → ChartMask a b c d H →
        ∃ C : ℝ, 1≤C ∧ ∀ s : Params,
          1≤s.R → 0<s.q → 0<s.eta → s.g∈gBand → 0<s.rho → s.rho≤1 →
          K0*s.rho≤s.eta → (s.eta≤s.q/64 ∨ 32*s.q≤s.eta) → ∀ n : ℕ,
          Bound a b (angularMean (harmonicFamily e j χ
            (lowLiteralMaskDot (shearB e) c₀ L ζ ψτ ψE H s) n s))
            (C*(√s.lambda*s.rho)/(1+nonresRateDot s)^N) := by
  obtain ⟨δ₀,K0,hδ,hK,hbound⟩ := nonresonant_literal_transition_shell_dot hp e
  refine ⟨δ₀,K0,hδ,hK,?_⟩
  intro N j L c₀ τ₀ ζ ψτ ψE χ H hL hc₀ hc₁ hcδ hτ₀ hτδ hζ hτsupp hτ hE hχ hh
  obtain ⟨C,hC,hbnd⟩ := hbound N j L c₀ ζ ψτ ψE χ H hL hc₀ hζ hτ hE hχ hh
  refine ⟨C,hC,?_⟩
  intro s hR hq he hg hr hr' hin hband n
  by_cases hz : ∃ x,lowLiteralMaskDot (shearB e) c₀ L ζ ψτ ψE H s x≠0
  · obtain ⟨hq',he'⟩ := lowLiteralMask_active_small_dot (shear_pos e) hc₀ hc₁
      hτ₀ hτsupp hζ hh hq he hz
    exact hbnd s hR hq (hq'.trans hτδ) he (he'.trans hcδ) hg hr hr' hin hband n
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

#print axioms low_relative_eta_bound_dot
#print axioms lowLiteralMask_active_small_dot
#print axioms nonresonant_literal_cutoff_shell_dot
end Flandrin.OpposingTemporal.Stationary.Low
