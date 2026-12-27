module
public import WignerOpposingTubeSmallInputDot
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Low-frequency small input, nonresonant detuning

The existing SmallInput theorem proves the actual detuning gradient
(6.10), its rationalization, and separation in the two unbalanced
ranges of the *actual* detuning gamma. Here the band parameter eta
is distinct from gamma=eta*g. Divide (6.10) by D=max(q,eta) via an
explicit compact-chart expression in the bounded ratios q/D, eta/D,
rho/D; this removes all singular scale divisions from its smooth
coefficient. The lower bound and uniform reciprocal mixed jets are
the precise input to the subsequent actual g integration by parts.
No resonant estimate or temporal lemma is assumed/proved here.
Source-only until native author replay. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Set Filter
open scoped ContDiff

/-- Coordinates q, eta, rho, q/D, eta/D, rho/D, z, g, U, W, theta.
The first and second entries, not the ratios, occur in the radicand.
Using separate ratio coordinates is what makes the chart smooth
through the limit q,eta,rho -> 0. -/
abbrev LowNonresPoint := Fin 11 → ℝ

def lowNonresScaleDot (q η : ℝ) : ℝ := max q η

def lowNonresPointDot (q η ρ z g U W θ : ℝ) : LowNonresPoint :=
  ![q,η,ρ,q/lowNonresScaleDot q η,η/lowNonresScaleDot q η,
      ρ/lowNonresScaleDot q η,z,g,U,W,θ]

def lowNonresRadDot (b : ℝ) (p : LowNonresPoint) : ℝ :=
  1+b*(p 0*p 6)^2+2*b*(p 0*p 6)*(p 1*p 7)

def lowNonresTDot (b : ℝ) (p : LowNonresPoint) : ℝ :=
  2*Real.sqrt (lowNonresRadDot b p)

/-- Literal rationalized L1/D from (6.10), in its nonsingular
parameter chart. -/
def lowNonresNormalizedDerivativeDot (b : ℝ) (p : LowNonresPoint) : ℝ :=
  (2*b*(p 3*(p 6)^2+2*p 6*p 4*p 7)/
      (lowNonresTDot b p*(lowNonresTDot b p+2)))*p 8+
    (1/2+1/lowNonresTDot b p)*p 3*(p 2)^2*p 9+
    p 5*Real.sqrt (p 8*p 9)*Real.cos (p 10)

def lowNonresReciprocalDot (b : ℝ) (p : LowNonresPoint) : ℝ :=
  (lowNonresNormalizedDerivativeDot b p)⁻¹

theorem lowNonresScale_pos_dot {q η : ℝ} (hq : 0<q) :
    0<lowNonresScaleDot q η :=
  hq.trans_le (le_max_left _ _)

theorem lowNonresT_actual_dot {b q η ρ z g U W θ t : ℝ}
    (hb : 0<b) (hq : 0<q) (hz : 0<z) (ht : 0≤t)
    (hγ : gamma b (q*z) t=η*g) :
    lowNonresTDot b (lowNonresPointDot q η ρ z g U W θ)=t := by
  change 2*Real.sqrt (1+b*(q*z)^2+2*b*(q*z)*(η*g))=t
  have h := gamma_center (t:=t) hb (mul_pos hq hz) ht
  rw [hγ] at h
  exact h.symm

/-- Exact scale conversion, using the existing rationalization
rather than assuming a new derivative formula. -/
theorem lowNonres_normalized_eq_dot {b q η ρ z g U W θ t : ℝ}
    (hb : 0<b) (hq : 0<q) (hz : 0<z) (ht : 0<t)
    (hγ : gamma b (q*z) t=η*g) :
    lowNonresScaleDot q η*
        lowNonresNormalizedDerivativeDot b (lowNonresPointDot q η ρ z g U W θ)=
      normalizedDetuningDerivative q ρ t U W θ := by
  let D := lowNonresScaleDot q η
  have hD : 0<D := lowNonresScale_pos_dot hq
  have ht' := lowNonresT_actual_dot
    (ρ:=ρ) (U:=U) (W:=W) (θ:=θ) hb hq hz ht.le hγ
  unfold lowNonresNormalizedDerivativeDot
  rw [ht']
  change D*((2*b*((q/D)*z^2+2*z*(η/D)*g)/(t*(t+2)))*U+
      (1/2+1/t)*(q/D)*ρ^2*W+(ρ/D)*Real.sqrt (U*W)*Real.cos θ)=_
  unfold normalizedDetuningDerivative
  rw [show (1/2-1/t)*U/q=((1/2-1/t)/q)*U by ring,
    rationalized_low_coefficient hb.ne' hq.ne' hz.ne' ht hγ]
  field_simp [hD.ne',ht.ne',show t+2≠0 by positivity]

/-- The two literal unbalanced detuning ranges in eta, on the
dyadic g support. The intermediate bounded eta/q range is NOT
included. The existing 6.10 result uses |gamma|, so both support
inequalities are explicitly used rather than replacing |gamma|
by eta. -/
theorem lowNonres_normalized_lower_dot
    {b q η ρ z g U W θ t u0 U1 W1 K0 : ℝ}
    (hb : 1≤b) (hq : 0<q) (hq' : q≤1) (hη : 0<η)
    (hz : 1/2≤z) (hz' : z≤2) (ht : 1≤t) (ht' : t≤3)
    (hγ : gamma b (q*z) t=η*g)
    (hρ : 0≤ρ) (hρ' : ρ≤1)
    (hu0 : 0<u0) (hU0 : u0≤U) (hU1 : U≤U1)
    (hW0 : 0≤W) (hW1 : W≤W1)
    (hg0 : 1/2≤|g|) (hg1 : |g|≤2)
    (hK : 2*detuningRatioCutoff u0 U1 W1≤K0)
    (hsmallInput : K0*ρ≤η)
    (hBand : η≤q/64 ∨ 32*q≤η) :
    u0/120≤|lowNonresNormalizedDerivativeDot b
      (lowNonresPointDot q η ρ z g U W θ)| := by
  have hb0 : 0<b := zero_lt_one.trans_le hb
  have hz0 : 0<z := by linarith
  have ht0 : 0<t := zero_lt_one.trans_le ht
  have habs : |η*g|=η*|g| := by rw [abs_mul,abs_of_pos hη]
  have hRatio : ρ*detuningRatioCutoff u0 U1 W1≤|η*g| := by
    rw [habs]
    have h1 := mul_le_mul_of_nonneg_left hK hρ
    have h2 := mul_le_mul_of_nonneg_left hg0 hη.le
    nlinarith only [h1,h2,hsmallInput]
  have hsep := normalized_detuning_separation hb hq hq' hz hz' ht ht'
    hγ hρ hρ' hu0 hU0 hU1 hW0 hW1 hRatio θ
  let D := lowNonresScaleDot q η
  have hD : 0<D := lowNonresScale_pos_dot hq
  have hRaw : u0*D/120≤|normalizedDetuningDerivative q ρ t U W θ| := by
    rcases hBand with hs|hl
    · have hγs : |η*g|≤q/32 := by
        rw [habs]
        nlinarith only [mul_le_mul_of_nonneg_left hg1 hη.le,hs]
      have hDq : D=q := max_eq_left (by linarith [hs,hq])
      rw [hDq]
      exact hsep.1 hγs
    · have hγl : 16*q≤|η*g| := by
        rw [habs]
        nlinarith only [mul_le_mul_of_nonneg_left hg0 hη.le,hl]
      have hDη : D=η := max_eq_right (by linarith [hl,hq])
      rw [hDη]
      apply le_trans _ (hsep.2 hγl)
      rw [habs]
      have h := mul_le_mul_of_nonneg_left hg0 (mul_nonneg hu0.le hη.le)
      nlinarith only [h,mul_nonneg hu0.le hη.le]
  have he := lowNonres_normalized_eq_dot
    (U:=U) (W:=W) (θ:=θ) (ρ:=ρ) hb0 hq hz0 ht0 hγ
  change D*lowNonresNormalizedDerivativeDot b
    (lowNonresPointDot q η ρ z g U W θ)=_ at he
  rw [← he,abs_mul,abs_of_pos hD] at hRaw
  apply (mul_le_mul_iff_right₀ hD).mp
  nlinarith only [hRaw]

/-- The actual full g-phase derivative factors with exactly
lambda*eta*max(q,eta), lambda=R*q. -/
theorem lowNonres_actual_phase_derivative_dot
    {b R q η ρ z g U W θ t : ℝ}
    (hb : 0<b) (hR : 0≤R) (hq : 0<q) (hz : 0<z) (hρ : 0≤ρ)
    (hU : 0≤U) (hW : 0≤W) (ht : 0<t)
    (hγ : gamma b (q*z) t=η*g) :
    HasDerivAt (fun w : ℝ =>
      angularPhaseInGamma b (q*z) (R*U) (R*q^2*ρ^2*W) θ (η*w))
      (R*q*η*lowNonresScaleDot q η*
        lowNonresNormalizedDerivativeDot b (lowNonresPointDot q η ρ z g U W θ)) g := by
  have hτ : 0<q*z := mul_pos hq hz
  have hRad : 0<1+b*(q*z)^2+2*b*(q*z)*(η*g) := by
    rw [← hγ,← gamma_identity hb.ne' hτ.ne']
    positivity
  have htEq : t=angularT b (q*z) (η*g) := by
    unfold angularT
    rw [← hγ]
    exact gamma_center hb hτ ht.le
  have hh := low_angular_gamma_derivative hb.ne' hq hz hρ hR hU hW
    (γ:=η*g) (η:=η) (g:=g) rfl hRad θ
  rw [← htEq,← lowNonres_normalized_eq_dot hb hq hz ht hγ] at hh
  convert hh using 1
  ring

/-- The open smooth chart, separate from the actual compact
nonresonant support. -/
def lowNonresSmoothDomainDot (b : ℝ) : Set LowNonresPoint :=
  {p | 0<lowNonresRadDot b p ∧ 0<p 8 ∧ 0<p 9}

theorem lowNonres_smoothDomain_open_dot (b : ℝ) :
    IsOpen (lowNonresSmoothDomainDot b) := by
  have hr : Continuous (lowNonresRadDot b) := by unfold lowNonresRadDot; fun_prop
  have hU : Continuous (fun p : LowNonresPoint=>p 8) := by fun_prop
  have hW : Continuous (fun p : LowNonresPoint=>p 9) := by fun_prop
  change IsOpen ({p : LowNonresPoint | (0:ℝ)<lowNonresRadDot b p} ∩
    ({p : LowNonresPoint | (0:ℝ)<p 8} ∩ {p : LowNonresPoint | (0:ℝ)<p 9}))
  exact (isOpen_lt continuous_const hr).inter
    ((isOpen_lt continuous_const hU).inter (isOpen_lt continuous_const hW))

theorem lowNonresT_smooth_dot (b : ℝ) :
    ContDiffOn ℝ ∞ (lowNonresTDot b) (lowNonresSmoothDomainDot b) := by
  have hr : ContDiff ℝ ∞ (lowNonresRadDot b) := by
    unfold lowNonresRadDot
    fun_prop
  unfold lowNonresTDot
  exact contDiffOn_const.mul (hr.contDiffOn.sqrt fun p hp=>hp.1.ne')

theorem lowNonresT_positive_dot (b : ℝ) {p : LowNonresPoint}
    (hp : p∈lowNonresSmoothDomainDot b) : 0<lowNonresTDot b p := by
  unfold lowNonresTDot
  exact mul_pos (by norm_num) (Real.sqrt_pos.2 hp.1)

theorem lowNonresNormalized_smooth_dot (b : ℝ) :
    ContDiffOn ℝ ∞ (lowNonresNormalizedDerivativeDot b) (lowNonresSmoothDomainDot b) := by
  let S := lowNonresSmoothDomainDot b
  have ht : ContDiffOn ℝ ∞ (lowNonresTDot b) S := lowNonresT_smooth_dot b
  have ht0 (p : LowNonresPoint) (hp : p∈S) : lowNonresTDot b p≠0 :=
    (lowNonresT_positive_dot b hp).ne'
  have hden (p : LowNonresPoint) (hp : p∈S) :
      lowNonresTDot b p*(lowNonresTDot b p+2)≠0 :=
    mul_ne_zero (ht0 p hp) (by
      have h := lowNonresT_positive_dot b hp
      linarith)
  have hnum : ContDiffOn ℝ ∞
      (fun p : LowNonresPoint=>2*b*(p 3*(p 6)^2+2*p 6*p 4*p 7)) S := by fun_prop
  have hA := hnum.div (ht.mul (ht.add contDiffOn_const)) hden
  have h_inv : ContDiffOn ℝ ∞ (fun p=>1/lowNonresTDot b p) S :=
    contDiffOn_const.div ht ht0
  have hHalf : ContDiffOn ℝ ∞ (fun _ : LowNonresPoint=>(1:ℝ)/2) S := contDiffOn_const
  have hQratio : ContDiffOn ℝ ∞ (fun p : LowNonresPoint=>p 3) S := by fun_prop
  have hRhoSq : ContDiffOn ℝ ∞ (fun p : LowNonresPoint=>(p 2)^2) S := by fun_prop
  have hW : ContDiffOn ℝ ∞ (fun p : LowNonresPoint=>p 9) S := by fun_prop
  have hB := (((hHalf.add h_inv).mul hQratio).mul hRhoSq).mul hW
  have hroot : ContDiffOn ℝ ∞ (fun p : LowNonresPoint=>Real.sqrt (p 8*p 9)) S := by
    have h : ContDiffOn ℝ ∞ (fun p : LowNonresPoint=>p 8*p 9) S := by fun_prop
    exact h.sqrt fun p hp=>mul_ne_zero hp.2.1.ne' hp.2.2.ne'
  have hU : ContDiffOn ℝ ∞ (fun p : LowNonresPoint=>p 8) S := by fun_prop
  have hRho : ContDiffOn ℝ ∞ (fun p : LowNonresPoint=>p 5) S := by fun_prop
  have hCos : ContDiffOn ℝ ∞ (fun p : LowNonresPoint=>Real.cos (p 10)) S := by fun_prop
  unfold lowNonresNormalizedDerivativeDot
  exact ((hA.mul hU).add hB).add ((hRho.mul hroot).mul hCos)

def lowNonresReciprocalDomainDot (b : ℝ) : Set LowNonresPoint :=
  lowNonresSmoothDomainDot b ∩ (lowNonresNormalizedDerivativeDot b) ⁻¹' ({0}:Set ℝ)ᶜ

theorem lowNonresReciprocal_domain_open_dot (b : ℝ) :
    IsOpen (lowNonresReciprocalDomainDot b) :=
  (lowNonresNormalized_smooth_dot b).continuousOn.isOpen_inter_preimage
    (lowNonres_smoothDomain_open_dot b) isClosed_singleton.isOpen_compl

theorem lowNonresReciprocal_smooth_dot (b : ℝ) :
    ContDiffOn ℝ ∞ (lowNonresReciprocalDot b) (lowNonresReciprocalDomainDot b) := by
  unfold lowNonresReciprocalDot
  exact ((lowNonresNormalized_smooth_dot b).mono Set.inter_subset_left).inv
    (fun _ hp=>by simpa only [Set.mem_preimage,Set.mem_compl_iff,Set.mem_singleton_iff] using hp.2)

/-- All mixed ambient Fréchet jets of the actual normalized inverse
are uniformly bounded on a bounded closed parameter family with
strict positive radicand, positive energies and the checked
nonresonant lower bound. This is compactness in the nonsingular
enlarged parameter chart, so constants have no scale dependence. -/
theorem lowNonresReciprocal_uniform_jets_dot (b M u0 w0 m : ℝ)
    (hu0 : 0<u0) (hw0 : 0<w0) (hm : 0<m) (n : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ p : LowNonresPoint, ‖p‖≤M →
      (1/4:ℝ)≤lowNonresRadDot b p → u0≤p 8 → w0≤p 9 →
      m≤|lowNonresNormalizedDerivativeDot b p| →
      ‖iteratedFDeriv ℝ n (lowNonresReciprocalDot b) p‖≤C := by
  let K0 : Set LowNonresPoint := Metric.closedBall 0 M ∩
    (lowNonresRadDot b) ⁻¹' Ici (1/4:ℝ) ∩
    (fun p : LowNonresPoint=>p 8) ⁻¹' Ici u0 ∩
    (fun p : LowNonresPoint=>p 9) ⁻¹' Ici w0
  have hr : Continuous (lowNonresRadDot b) := by unfold lowNonresRadDot; fun_prop
  have hU : Continuous (fun p : LowNonresPoint=>p 8) := by fun_prop
  have hW : Continuous (fun p : LowNonresPoint=>p 9) := by fun_prop
  have hK0 : IsCompact K0 :=
    (((isCompact_closedBall (0:LowNonresPoint) M).inter_right (isClosed_Ici.preimage hr)).inter_right
      (isClosed_Ici.preimage hU)).inter_right (isClosed_Ici.preimage hW)
  have hK0D : K0⊆lowNonresSmoothDomainDot b := by
    intro p hp
    exact ⟨(by norm_num : (0:ℝ)<1/4).trans_le hp.1.1.2,
      hu0.trans_le hp.1.2,hw0.trans_le hp.2⟩
  let K : Set LowNonresPoint := K0 ∩
    (fun p=>|lowNonresNormalizedDerivativeDot b p|) ⁻¹' Ici m
  have hcont : ContinuousOn (fun p=>|lowNonresNormalizedDerivativeDot b p|) K0 :=
    ((lowNonresNormalized_smooth_dot b).continuousOn.mono hK0D).abs
  have hKC : IsClosed K :=
    hcont.preimage_isClosed_of_isClosed hK0.isClosed isClosed_Ici
  have hK : IsCompact K := hK0.of_isClosed_subset hKC Set.inter_subset_left
  have hKD : K⊆lowNonresReciprocalDomainDot b := by
    intro p hp
    refine ⟨hK0D hp.1,?_⟩
    change lowNonresNormalizedDerivativeDot b p≠0
    intro hz
    have h : m≤|lowNonresNormalizedDerivativeDot b p| := hp.2
    rw [hz,abs_zero] at h
    exact (not_le_of_gt hm) h
  have hO := lowNonresReciprocal_domain_open_dot b
  have hs := lowNonresReciprocal_smooth_dot b
  have hj := hs.continuousOn_iteratedFDerivWithin (m:=n) (by simp) hO.uniqueDiffOn
  have hEq (p : LowNonresPoint) (hp : p∈K) :
      iteratedFDerivWithin ℝ n (lowNonresReciprocalDot b)
          (lowNonresReciprocalDomainDot b) p =
      iteratedFDeriv ℝ n (lowNonresReciprocalDot b) p :=
    iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn
      ((hs.of_le (by simp)).contDiffAt (hO.mem_nhds (hKD hp))) (hKD hp)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hj.mono hKD)
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro p hM hrad hU0 hW0 hL
  have hp0 : p∈K0 := ⟨⟨⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using hM,
    hrad⟩,hU0⟩,hW0⟩
  have hp : p∈K := ⟨hp0,hL⟩
  rw [← hEq p hp]
  exact (hC p hp).trans (le_max_left _ _)

#print axioms lowNonresScale_pos_dot
#print axioms lowNonresT_actual_dot
#print axioms lowNonres_normalized_eq_dot
#print axioms lowNonres_normalized_lower_dot
#print axioms lowNonres_actual_phase_derivative_dot
#print axioms lowNonres_smoothDomain_open_dot
#print axioms lowNonresT_smooth_dot
#print axioms lowNonresT_positive_dot
#print axioms lowNonresNormalized_smooth_dot
#print axioms lowNonresReciprocal_domain_open_dot
#print axioms lowNonresReciprocal_smooth_dot
#print axioms lowNonresReciprocal_uniform_jets_dot

end Wigner.Opposing.Tube
