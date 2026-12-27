module
public import OpposingLowUniformPlateauDot
public import OpposingLowNonresonantSourceDot

@[expose] public section

/-! The actual normalized retained cutoff, not an arbitrary varying
amplitude assumption. The five scale coordinates are q, eta, rho,
a=σ/q, w=Lσ/(qη). The last two coordinates are independent compact
variables, never differentiated as singular original ratios.
The outer tube cutoff χ remains in the author's source; the present
mask includes the two central complements, relative low-detuning
cutoff, low-frequency and retained-energy cutoffs, and the fixed
dyadic/spatial mask. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

abbrev LowCutoffScaleDot := Plane × (ℝ × Plane)
abbrev LowCutoffPointDot := LowCutoffScaleDot × VPoint

def lowCutoffParsDot (L : ℝ) (s : Params) : LowCutoffScaleDot :=
  ((s.q,s.eta),(s.rho,(1/s.R)/s.q,L*(1/s.R)/(s.q*s.eta)))

def lowCutoffArenaDot (δ M : ℝ) : Set LowCutoffScaleDot :=
  (Icc 0 δ ×ˢ Icc 0 δ) ×ˢ (Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 M))

theorem lowCutoffArena_compact_dot (δ M : ℝ) : IsCompact (lowCutoffArenaDot δ M) :=
  (isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

def lowCutoffFrequencyDot (x : LowCutoffPointDot) : BandPoint :=
  ((x.1.1.1,x.1.1.2*x.2.2),x.2.1.2.1)

def lowCutoffTimeDot (β : ℝ) (x : LowCutoffPointDot) : ℝ :=
  2*lowRoot β (lowCutoffFrequencyDot x)

def lowCutoffCenterDot (β : ℝ) (x : LowCutoffPointDot) : ℝ :=
  Wigner.Opposing.Tube.center β (x.1.1.1*x.2.1.2.1)

def lowCutoffADot (β : ℝ) (x : LowCutoffPointDot) : ℝ :=
  8*β*x.2.1.2.1*x.2.2/(lowCutoffTimeDot β x+lowCutoffCenterDot β x)

def lowCutoffRelativeDot (β c₀ : ℝ) (x : LowCutoffPointDot) : ℝ :=
  8*β*x.1.1.2*x.2.2/(c₀*(lowCutoffTimeDot β x+lowCutoffCenterDot β x))

def lowCutoffFactorDot (β c₀ : ℝ) (ζ ψτ ψE : ℝ → ℝ)
    (x : LowCutoffPointDot) : ℝ :=
  (1-plateauRatioDot ζ (x.2.1.2.1,x.1.2.2.1))*
    (1-plateauRatioDot ζ (lowCutoffADot β x,x.1.2.2.2))*
    ζ (lowCutoffRelativeDot β c₀ x) *
    ψτ (x.1.1.1*x.2.1.2.1) *
    ψE (x.2.1.2.2+x.1.2.1^2*x.2.1.1)

def lowCutoffMaskDot (β c₀ : ℝ) (ζ ψτ ψE : ℝ → ℝ) (H : VAmplitude)
    (x : LowCutoffPointDot) : ℂ :=
  H x.2 * (lowCutoffFactorDot β c₀ ζ ψτ ψE x : ℂ)

/-- The normalized chart, including zero limits, stays strictly in
the author's positive-time smooth domain. Signed g is not replaced
by its absolute value in the detuning formula. -/
theorem lowCutoff_domain_dot {β δ μ δ₀ M : ℝ} (hb : Band β δ μ)
    (hd : 2*δ₀≤δ) {x : LowCutoffPointDot}
    (hx : x.1∈lowCutoffArenaDot δ₀ M)
    (hz : x.2.1.2.1∈Icc (1/2:ℝ) 2) (hg : x.2.2∈gBand) :
    lowCutoffFrequencyDot x∈normalizedDomain β := by
  have hq : x.1.1.1≤δ := by linarith [hx.1.1.2,hb.radius,hd]
  have hγ : |x.1.1.2*x.2.2|≤δ := by
    rw [abs_mul,abs_of_nonneg hx.1.2.1,mul_comm]
    exact (mul_le_mul hg.2 hx.1.2.2 hx.1.2.1 (by norm_num)).trans hd
  apply hb.domain
  exact ⟨disk_mem hx.1.1.1 hq hγ,⟨(by norm_num : (1/4:ℝ)≤1/2).trans hz.1,hz.2.trans (by norm_num)⟩⟩

theorem lowCutoff_time_center_dot {β : ℝ} (hb : 1≤β)
    {x : LowCutoffPointDot} (hd : lowCutoffFrequencyDot x∈normalizedDomain β) :
    ContDiffAt ℝ ∞ (lowCutoffTimeDot β) x ∧
      ContDiffAt ℝ ∞ (lowCutoffCenterDot β) x ∧
      0<lowCutoffTimeDot β x ∧ 2≤lowCutoffCenterDot β x := by
  have hmap : ContDiffAt ℝ ∞ lowCutoffFrequencyDot x := by unfold lowCutoffFrequencyDot; fun_prop
  have ht : ContDiffAt ℝ ∞ (lowCutoffTimeDot β) x :=
    (contDiffAt_const (c:=(2:ℝ))).mul
      (((lowRoot_smooth β).contDiffAt ((normalizedDomain_open β).mem_nhds hd)).comp x hmap)
  have hpoly : ContDiffAt ℝ ∞
      (fun y : LowCutoffPointDot => 1+β*(y.1.1.1*y.2.1.2.1)^2) x := by fun_prop
  have hβ : 0≤β := zero_le_one.trans hb
  have hpos : 0<1+β*(x.1.1.1*x.2.1.2.1)^2 := by positivity
  have hc : ContDiffAt ℝ ∞ (lowCutoffCenterDot β) x := by
    unfold lowCutoffCenterDot Wigner.Opposing.Tube.center
    exact contDiffAt_const.mul (hpoly.sqrt hpos.ne')
  have ht0 : 0<lowCutoffTimeDot β x :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr hd.2.1)
  have hc0 : 2≤lowCutoffCenterDot β x := by
    unfold lowCutoffCenterDot Wigner.Opposing.Tube.center
    have h := (Real.le_sqrt zero_le_one hpos.le).2
      (by nlinarith only [mul_nonneg hβ (sq_nonneg (x.1.1.1*x.2.1.2.1))])
    linarith
  exact ⟨ht,hc,ht0,hc0⟩

/-- The exact rationalization d₀=qη A on the positive t branch,
including when q or η vanish in the auxiliary chart. -/
theorem lowCutoff_detuning_identity_dot {β : ℝ} (hb : 1≤β)
    {x : LowCutoffPointDot} (hd : lowCutoffFrequencyDot x∈normalizedDomain β) :
    lowCutoffTimeDot β x-lowCutoffCenterDot β x =
      x.1.1.1*x.1.1.2*lowCutoffADot β x := by
  obtain ⟨_,_,ht,hc⟩ := lowCutoff_time_center_dot hb hd
  have hden : lowCutoffTimeDot β x+lowCutoffCenterDot β x≠0 :=
    (add_pos_of_pos_of_nonneg ht ((by norm_num : (0:ℝ)≤2).trans hc)).ne'
  have ht2 : (lowCutoffTimeDot β x)^2 =
      4*(1+β*(x.1.1.1*x.2.1.2.1)^2+
        2*β*(x.1.1.1*x.2.1.2.1)*(x.1.1.2*x.2.2)) := by
    unfold lowCutoffTimeDot lowRoot
    rw [mul_pow,Real.sq_sqrt hd.2.1.le]
    unfold lowCutoffFrequencyDot lowRad
    ring
  have hc2 : (lowCutoffCenterDot β x)^2=4*(1+β*(x.1.1.1*x.2.1.2.1)^2) :=
    center_sq (zero_le_one.trans hb)
  unfold lowCutoffADot
  field_simp [hden] <;> nlinarith only [ht2,hc2]

theorem lowCutoff_A_nonzero_dot {β : ℝ} (hb : 1≤β)
    {x : LowCutoffPointDot} (hd : lowCutoffFrequencyDot x∈normalizedDomain β)
    (hz : 0<x.2.1.2.1) (hg : x.2.2≠0) : lowCutoffADot β x≠0 := by
  obtain ⟨_,_,ht,hc⟩ := lowCutoff_time_center_dot hb hd
  unfold lowCutoffADot
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (zero_lt_one.trans_le hb).ne') hz.ne') hg)
    (add_pos_of_pos_of_nonneg ht ((by norm_num : (0:ℝ)≤2).trans hc)).ne'

/-- A conservative exact uniform maximum of |A|. Only the upper
bound is needed to relax the manuscript's original inner guard. -/
theorem lowCutoff_A_upper_dot {β : ℝ} (hb : 1≤β)
    {x : LowCutoffPointDot} (hd : lowCutoffFrequencyDot x∈normalizedDomain β)
    (hz : x.2.1.2.1∈Icc (1/2:ℝ) 2) (hg : x.2.2∈gBand) :
    |lowCutoffADot β x|≤16*β := by
  obtain ⟨_,_,ht,hc⟩ := lowCutoff_time_center_dot hb hd
  have hβ : 0<β := zero_lt_one.trans_le hb
  have hz0 : 0≤x.2.1.2.1 := by linarith [hz.1]
  have hden : 0<lowCutoffTimeDot β x+lowCutoffCenterDot β x := by linarith
  unfold lowCutoffADot
  rw [abs_div,abs_of_pos hden,abs_mul,abs_of_nonneg (by positivity : 0≤8*β*x.2.1.2.1)]
  apply (div_le_iff₀ hden).2
  have hzg : x.2.1.2.1*|x.2.2|≤4 :=
    (mul_le_mul hz.2 hg.2 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hl := mul_le_mul_of_nonneg_left hzg (show 0≤8*β by positivity)
  have hr := mul_le_mul_of_nonneg_left (show 2≤lowCutoffTimeDot β x+lowCutoffCenterDot β x
    by linarith) (show 0≤16*β by positivity)
  nlinarith only [hl,hr]

/-- The retained cutoff is locally infinitely differentiable on
the whole compact chart, even where either normalized inner scale
is zero. Every composition has its actual nonsingular numerator. -/
theorem lowCutoff_factor_smooth_dot {β c₀ : ℝ} (hb : 1≤β) (hc₀ : 0<c₀)
    {ζ ψτ ψE : ℝ→ℝ} (hζ : LowPlateauDot ζ)
    (hτ : ContDiff ℝ ∞ ψτ) (hE : ContDiff ℝ ∞ ψE)
    {x : LowCutoffPointDot} (hd : lowCutoffFrequencyDot x∈normalizedDomain β)
    (hz : 0<x.2.1.2.1) (hg : x.2.2≠0) :
    ContDiffAt ℝ ∞ (lowCutoffFactorDot β c₀ ζ ψτ ψE) x := by
  obtain ⟨ht,hC,ht0,hC0⟩ := lowCutoff_time_center_dot hb hd
  have hn : lowCutoffTimeDot β x+lowCutoffCenterDot β x≠0 := by linarith
  have hA : ContDiffAt ℝ ∞ (lowCutoffADot β) x := by
    unfold lowCutoffADot
    exact (show ContDiffAt ℝ ∞ (fun y : LowCutoffPointDot =>
      8*β*y.2.1.2.1*y.2.2) x by fun_prop).div (ht.add hC) hn
  have hrel : ContDiffAt ℝ ∞ (lowCutoffRelativeDot β c₀) x := by
    unfold lowCutoffRelativeDot
    exact (show ContDiffAt ℝ ∞ (fun y : LowCutoffPointDot =>
      8*β*y.1.1.2*y.2.2) x by fun_prop).div
      (contDiffAt_const.mul (ht.add hC)) (mul_ne_zero hc₀.ne' hn)
  have h₁ : ContDiffAt ℝ ∞ (fun y : LowCutoffPointDot =>
      plateauRatioDot ζ (y.2.1.2.1,y.1.2.2.1)) x :=
    (plateauRatio_smooth_dot (p:=(x.2.1.2.1,x.1.2.2.1)) hζ hz.ne').comp
      (g:=plateauRatioDot ζ) (f:=fun y : LowCutoffPointDot => (y.2.1.2.1,y.1.2.2.1)) x
      (show ContDiffAt ℝ ∞ (fun y : LowCutoffPointDot =>
        (y.2.1.2.1,y.1.2.2.1)) x by fun_prop)
  have h₂ : ContDiffAt ℝ ∞ (fun y : LowCutoffPointDot =>
      plateauRatioDot ζ (lowCutoffADot β y,y.1.2.2.2)) x :=
    (plateauRatio_smooth_dot (p:=(lowCutoffADot β x,x.1.2.2.2)) hζ
      (lowCutoff_A_nonzero_dot hb hd hz hg)).comp (g:=plateauRatioDot ζ)
        (f:=fun y : LowCutoffPointDot => (lowCutoffADot β y,y.1.2.2.2)) x
        (hA.prodMk (show ContDiffAt ℝ ∞ (fun y : LowCutoffPointDot =>
          y.1.2.2.2) x by fun_prop))
  have h₃ := hζ.smooth.contDiffAt.comp x hrel
  have h₄ := hτ.contDiffAt.comp x (show ContDiffAt ℝ ∞
    (fun y : LowCutoffPointDot=>y.1.1.1*y.2.1.2.1) x by fun_prop)
  have h₅ := hE.contDiffAt.comp x (show ContDiffAt ℝ ∞
    (fun y : LowCutoffPointDot=>y.2.1.2.2+y.1.2.1^2*y.2.1.1) x by fun_prop)
  exact ((((contDiffAt_const.sub h₁).mul (contDiffAt_const.sub h₂)).mul h₃).mul h₄).mul h₅

#print axioms lowCutoffArena_compact_dot
#print axioms lowCutoff_domain_dot
#print axioms lowCutoff_time_center_dot
#print axioms lowCutoff_detuning_identity_dot
#print axioms lowCutoff_A_nonzero_dot
#print axioms lowCutoff_A_upper_dot
#print axioms lowCutoff_factor_smooth_dot
end Flandrin.OpposingTemporal.Stationary.Low
