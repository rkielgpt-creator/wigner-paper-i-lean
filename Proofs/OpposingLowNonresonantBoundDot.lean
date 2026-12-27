module
public import OpposingLowNonresonantGainDot

@[expose] public section

/-! # Literal fixed-angle estimate (6.11), nonresonant detuning

Use the author's actual rough temporal Data.first on the transformed
damped packets, once after zero integrations and once after N signed-g
integrations. No replacement by a pointwise kernel estimate, no
resonant hypothesis, no double attachment of damping. Constants
are chosen before each family and every harmonic. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingCutoff Flandrin.OpposingByParts Flandrin.OpposingTemporal
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace
attribute [local instance] Measure.Subtype.measureSpace

variable {ι : Type} {e β a b c d r δ μ δ₀ A ε η L : ℝ}

/-- The original first temporal estimate applied directly to a
damped Cutoffs family. In contrast to Chart.rough_bound this does
not call Chart.packet and does not attach an extra Gaussian. -/
theorem nonres_cutoffs_rough_dot
    (h : Chart β a b c d r δ μ A)
    {f : ι → Params} {H : ι → Amp}
    (hv : ∀ i, Valid δ (f i)) (hc : Cutoffs a b c d H)
    (hd : Data h.setup (fun i=>(f i).rho) (fun i=>(f i).alphaZ β)
      (fun i=>(f i).gammaZ β) (fun i=>(f i).field) ε η) :
    ∃ C, 1≤C ∧ ∀ i, Bound a b
      (original (1/2) 2 (f i).lambda (f i).rho
        (temporalPhase ((f i).alphaZ β) ((f i).gammaZ β) (f i).field (f i).rho)
        (H i)) (C*(√(f i).lambda*(f i).rho)) := by
  obtain ⟨B,hB⟩ := hc.amplitude
  obtain ⟨K,he⟩ := hd.first B
  refine ⟨max 1 K,le_max_left _ _,?_⟩
  intro i
  have hP := (hB i).packet (L:=(f i).lambda) h.panel.input h.panel.output
    (by norm_num : (1/2:ℝ)≤2) le_rfl
    (by rw [one_pow]; exact (hv i).lambda) (hv i).radial (hv i).small
  exact Bound.mono (he i _ _ _ hP) (mul_le_mul_of_nonneg_right
    (le_max_right _ _) (mul_nonneg (sqrt_nonneg _) (hv i).radial.le))

/-- The actual original fixed-angle physical g-shell (the author's
name resonantShell denotes the raw kernel also on nonresonant tails)
equals a unit harmonic factor times the integrated damped kernel. -/
theorem nonres_physical_shell_eq_dot (hp : Panel a b c d r)
    (hb : Band (shearB e) δ μ) (hd : 2*δ₀≤δ)
    {s : Params} (hS : Shell δ₀ L s) (j n : ℕ)
    {χ : ℝ → ℂ} {H : VAmplitude} (hh : ChartMask a b c d H) :
    resonantShell e j χ H n s = fun U W=>
      wave (-(n:ℝ)*s.theta) *
        nonresIntegratedDot (shearB e) s (fun x=>source e j χ H (Pars s,x)) (-2) 2 U W := by
  let A (x : VPoint) := source e j χ H (Pars s,x)
  have hδ : δ₀≤1 := by linarith [hd,hb.small]
  have he (p : Physical) (g : ℝ) :
      atG e j χ H s p g = nonresIntegrandDot (shearB e) s A (p,g) := by
    by_cases hH : H (p,g)=0
    · have h0 : A (p,g)=0 := source_zero (x:=(Pars s,p,g)) hH e j χ
      change A (p,g)*_ = A (p,g)*_
      rw [h0,zero_mul,zero_mul]
    have hg : g∈gBand := by by_contra hn; exact hH (hh.band _ _ hn)
    have hP : p∈basicBox a b c d := by by_contra hn; exact hH (hh.outside hn _)
    have hv := ((hS.within hg).valid hδ).mono hd
    have hu : 0≤p.2.2 := ((hp.margin.trans hp.right).trans_le hP.2.2.1).le
    have hw : 0≤p.1 := ((hp.margin.trans hp.left).trans_le hP.1.1).le
    have hz := (hp.box hP).2.1
    have hphase := lowNonres_author_phase_eq_dot hb hv hz hu hw
    have hreal := hv.phase_in_time (p:=p) hb hz hu hw
    have hEq : lowNonresPhaseDot (shearB e) s p.2.1 p.2.2 p.1 g =
        realPhase (shearB e) s p g := hphase.trans hreal
    exact congrArg (fun t => A (p,g)*wave t) hEq.symm
  funext U W
  unfold resonantShell nonresIntegratedDot
  simp only [nonres_exact_g_dot hp hb hd j n hh hS,he,
    intervalIntegral.integral_const_mul]
  rw [mul_left_comm]

/-- Fixed-angle literal estimate (6.11), valid on the two actual
separated eta/q ranges and the small-input range eta >= K0 rho.
The angle is taken in the angular integration range [−2π,2π];
the next wrapper applies the exact angular mean. -/
theorem nonresonant_shell_fixed_angle_dot (hp : Panel a b c d r) (e : ℝ) :
    ∃ δ₀ K0 : ℝ, 0<δ₀ ∧ 0<K0 ∧
      ∀ (N j : ℕ) (L : ℝ) (χ : ℝ → ℂ) (H : VAmplitude),
        ContDiff ℝ ∞ χ → ChartMask a b c d H →
        ∃ C : ℝ, 1≤C ∧ ∀ s : Params, Shell δ₀ L s →
          K0*s.rho≤s.eta → (s.eta≤s.q/64 ∨ 32*s.q≤s.eta) →
          |s.theta|≤2*Real.pi → ∀ n : ℕ,
          Bound a b (resonantShell e j χ H n s)
            (C*(√s.lambda*s.rho)/(1+nonresRateDot s)^N) := by
  let β := shearB e
  have hβ : 1≤β := shear_pos e
  have hβ0 := zero_lt_one.trans_le hβ
  obtain ⟨δ,μ,A,h⟩ := chart_exists hp hβ
  obtain ⟨v,hv0,hvδ,hr⟩ := h.rough
  let δ₀ := min (v/2) (min (1/(8*β)) (1/(40*β)))
  have hdv : 2*δ₀≤v := by
    have hh : δ₀≤v/2 := min_le_left _ _
    linarith
  have hd : 2*δ₀≤δ := hdv.trans hvδ
  have hd8 : δ₀≤1/(8*β) := (min_le_right _ _).trans (min_le_left _ _)
  have hd40 : δ₀≤1/(40*β) := (min_le_right _ _).trans (min_le_right _ _)
  have hd0 : 0<δ₀ := lt_min (half_pos hv0) (lt_min (by positivity) (by positivity))
  have hd1 : δ₀≤1 := by linarith [hd,h.band.small]
  let K0 := 2*detuningRatioCutoff c d b
  have hc0 : 0<c := hp.margin.trans hp.right
  have ha0 : 0<a := hp.margin.trans hp.left
  have hK0 : 0<K0 := by
    have hu : 0≤d := hc0.le.trans hp.output
    have hw : 0≤b := ha0.le.trans hp.input
    unfold K0 detuningRatioCutoff
    positivity
  refine ⟨δ₀,K0,hd0,hK0,?_⟩
  intro N j L χ H hχ hh
  let I := {s : Params // Shell δ₀ L s ∧ K0*s.rho≤s.eta ∧
    (s.eta≤s.q/64 ∨ 32*s.q≤s.eta) ∧ |s.theta|≤2*Real.pi}
  let f : I → Params := Subtype.val
  have hs (i : I) : Shell δ₀ L (f i) := i.property.1
  have hinput (i : I) : K0*(f i).rho≤(f i).eta := i.property.2.1
  have hband (i : I) : (f i).eta≤(f i).q/64 ∨ 32*(f i).q≤(f i).eta := i.property.2.2.1
  have hθ (i : I) : |(f i).theta|≤2*Real.pi := i.property.2.2.2
  have hsmall (i : I) : 4*β*(f i).q^2+8*β*(f i).q*(f i).eta≤1/2 := by
    have hq1 := (hs i).upper.trans hd1
    have hη1 := (hs i).small.trans hd1
    have hqβ : β*(f i).q≤1/40 := by
      calc
        _ ≤ β*(1/(40*β)) := mul_le_mul_of_nonneg_left ((hs i).upper.trans hd40) hβ0.le
        _ = _ := by field_simp [hβ0.ne']
    have h₁ := mul_le_mul hqβ hq1 (hs i).q.le (by norm_num : (0:ℝ)≤1/40)
    have h₂ := mul_le_mul hqβ hη1 (hs i).eta.le (by norm_num : (0:ℝ)≤1/40)
    nlinarith only [h₁,h₂]
  obtain ⟨R,hRs,hRc,hRi⟩ :=
    nonres_family_reciprocal_dot hp h.band hd hs hsmall (show
      2*detuningRatioCutoff c d b≤K0 from le_rfl) hinput hband hθ
  let F (i : I) (x : VPoint) := source e j χ H (Pars (f i),x)
  obtain ⟨hFs,hFc⟩ := nonres_source_control_dot hp h.band hd hd8 hs j hχ hh
  obtain ⟨P,hP,hPi,hP0⟩ := hh.space
  have hPbox : P⊆basicBox a b c d := hPi.trans interior_subset
  have hSpace (i : I) (p : Physical) (hp : p∉P) (g : ℝ) : F i (p,g)=0 :=
    source_zero (x:=(Pars (f i),p,g)) (hP0 p hp g) e j χ
  have hAnn (i : I) (p : Physical) (g : ℝ) (hg : g∉gBand) : F i (p,g)=0 :=
    source_zero (x:=(Pars (f i),p,g)) (hh.band p g hg) e j χ
  let G (m : ℕ) (i : I) := paramIBPAuxDot (R i) (F i) m
  have hGs (m : ℕ) (i : I) : ContDiff ℝ ∞ (G m i) :=
    paramIBPAux_smooth_dot (hRs i) (hFs i) m
  have hGspace (m : ℕ) (i : I) (p : Physical) (hp' : p∉basicBox a b c d) (g : ℝ) :
      G m i (p,g)=0 :=
    nonres_aux_spatial_zero_dot hP (hSpace i) m p (fun hmem : p ∈ P => hp' (hPbox hmem)) g
  have hGann (m : ℕ) (i : I) (p : Physical) (g : ℝ) (hg : g∉gBand) :
      G m i (p,g)=0 := paramIBPAux_annular_zero_dot (hAnn i) m p g hg
  let J := I × ↥gBand
  let fG (k : J) := withG (f k.1) k.2
  have hvG (k : J) : Valid v (fG k) :=
    (((hs k.1).within k.2.property).valid hd1).mono hdv
  have hvD (k : J) : Valid δ (fG k) := (hvG k).mono hvδ
  have hData := hr J fG hvG
  have hB (m : ℕ) : ∃ C : ℝ, 1≤C ∧ ∀ i, Bound a b
      (nonresIntegratedDot β (f i) (G m i) (-2) 2)
      (4*C*(√(f i).lambda*(f i).rho)) := by
    have hcut := nonres_paramIBP_cutoffs_dot (e:=e) (f:=f) j hh hRc hFc m
    obtain ⟨C,hC,hbound⟩ := nonres_cutoffs_rough_dot h hvD hcut hData
    refine ⟨C,hC,?_⟩
    intro i
    have hSlice (g : ℝ) (hg : g∈gBand) :
        Bound a b (nonresGKernelDot β (f i) (G m i) g)
          (C*(√(f i).lambda*(f i).rho)) := by
      rw [nonres_g_kernel_author_dot (s:=f i) (F:=G m i) (g:=g) hp h.band (hvD (i,⟨g,hg⟩))
        (fun p hp'=>hGspace m i p hp' g)]
      exact hbound (i,⟨g,hg⟩)
    have hbound' := nonres_integrated_bound_dot hβ0 (hs i).q
      (hGs m i).continuous (hGspace m i) (hGann m i)
      (mul_nonneg (zero_le_one.trans hC) (mul_nonneg (sqrt_nonneg _) (hs i).rho.le)) hSlice
    convert hbound' using 1 <;> ring
  obtain ⟨C0,hC0,hB0⟩ := hB 0
  obtain ⟨CN,hCN,hBN⟩ := hB N
  let C := (2:ℝ)^N*(4*max C0 CN)
  have hC : 1≤C := by
    have h1 : (1:ℝ)≤(2:ℝ)^N := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
    have h2 : (1:ℝ)≤4*max C0 CN := by linarith [hC0,le_max_left C0 CN]
    exact one_le_mul_of_one_le_of_one_le h1 h2
  refine ⟨C,hC,?_⟩
  intro s hs' hi hb hθ' n
  let i : I := ⟨s,hs',hi,hb,hθ'⟩
  have ht : 0<nonresRateDot s := nonres_rate_pos_dot hs'
  let Z : ℂ := ((nonresRateDot s:ℂ)*Complex.I)^N
  let JN : ℂ := (-1:ℂ)^N
  have hZ : ‖Z‖=(nonresRateDot s)^N := by
    unfold Z
    rw [norm_pow,norm_mul,Complex.norm_I,mul_one,Complex.norm_of_nonneg ht.le]
  have hZ0 : Z≠0 := by
    intro hz
    rw [hz,norm_zero] at hZ
    exact (pow_pos ht N).ne' hZ.symm
  have hID (U W : ℝ) : Z*nonresIntegratedDot β s (F i) (-2) 2 U W =
      JN*nonresIntegratedDot β s (G N i) (-2) 2 U W :=
    nonres_integrated_IBP_dot hp h.band hd hs' (hRs i) (hFs i) hP hPbox
      (hSpace i) (hAnn i) (fun p hp' g hg=>hRi i (p,g) ⟨hp',hg⟩) N U W
  have he : nonresIntegratedDot β s (F i) (-2) 2 =
      fun U W=>Z⁻¹*(JN*nonresIntegratedDot β s (G N i) (-2) 2 U W) := by
    funext U W
    rw [← hID U W,← mul_assoc,inv_mul_cancel₀ hZ0,one_mul]
  have hNraw : Bound a b (nonresIntegratedDot β s (G N i) (-2) 2)
      (4*CN*(√s.lambda*s.rho)) := hBN i
  have hN' := (hNraw.const JN).const Z⁻¹
  rw [← he,norm_inv,hZ] at hN'
  have hnJ : ‖JN‖=1 := by simp [JN,norm_pow]
  rw [hnJ,one_mul] at hN'
  have h0' : Bound a b (nonresIntegratedDot β s (F i) (-2) 2)
      (4*C0*(√s.lambda*s.rho)) := hB0 i
  have hB' : Bound a b (nonresIntegratedDot β s (F i) (-2) 2)
      (C*(√s.lambda*s.rho)/(1+nonresRateDot s)^N) := by
    intro u
    refine ⟨(h0' u).1,?_⟩
    let X := ltwo (applyKernel (nonresIntegratedDot β s (F i) (-2) 2) u)
    let V := (√s.lambda*s.rho)*‖u‖
    have hV : 0≤V := mul_nonneg (mul_nonneg (sqrt_nonneg _) hs'.rho.le) (norm_nonneg _)
    have h₀ : X≤4*C0*V := by
      exact (h0' u).2.trans_eq (by unfold V; ring)
    have hN : X≤(4*CN*V)/(nonresRateDot s)^N := by
      exact (hN' u).2.trans_eq (by unfold V; rw [div_eq_mul_inv]; ring)
    have hD0 : 4*C0*V≤4*max C0 CN*V :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) hV
    have hDN : 4*CN*V≤4*max C0 CN*V :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) hV
    have hX := nonres_decay_combine_dot (C:=4*max C0 CN*V)
      (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (hC0.trans (le_max_left _ _)))) hV) ht hD0 hDN N h₀ hN
    exact hX.trans_eq (by unfold C V; rw [div_eq_mul_inv,div_eq_mul_inv]; ring)
  have hFinal := hB'.const (wave (-(n:ℝ)*s.theta))
  rw [norm_wave,one_mul] at hFinal
  have hPhys := nonres_physical_shell_eq_dot (χ:=χ) hp h.band hd hs' j n hh
  rw [hPhys]
  exact hFinal

#print axioms nonres_cutoffs_rough_dot
#print axioms nonres_physical_shell_eq_dot
#print axioms nonresonant_shell_fixed_angle_dot
end Flandrin.OpposingTemporal.Stationary.Low
