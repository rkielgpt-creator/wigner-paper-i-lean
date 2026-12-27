module
public import WignerOpposingTubeRetainedMiddleRadialBandDot

@[expose] public section

/-! Actual good high/intermediate band receiver for the author's
middle energy panel and radialBand. The threshold H is chosen prior
to the tube cutoff. Both branches use the same fixed-harmonic decay
parameters, retaining k dependence for the subsequent dyadic sum. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Complex
open scoped ContDiff Topology ComplexConjugate SchwartzMap

/-- A single fixed-harmonic physical radial band, after the
positive-side time cutoff and rescaled test invariance. -/
theorem retained_middle_radial_geometry_first_dot
    (high : Bool) {e a b c d l u r ηmax νmax rmax ε : ℝ}
    (he : 0 < e) (hr : 0 < r) (hza : 0 < l-r) (haa : 0 < a-r) (hca : 0 < c-r)
    (hηmax : 0 ≤ ηmax)
    (hab : a ≤ b) (hcd : c ≤ d) (hz0 : l ≤ u) (hz2 : high = true → u ≤ 2)
    (hsmall : 2*shearB e*(ηmax*2) ≤ 1)
    (hsmall2 : shearB e*(ηmax*2)^2 < 1)
    (hνchart : νmax < (1/2:ℝ)*min a c/4)
    (hνfield : νmax ≤ (1/2:ℝ)*Real.sqrt (c-r)*Real.sqrt (a-r)/4)
    (hε : 0 < ε) (hνmax : νmax < (1/2:ℝ)*ε/4) (hεa : 2*ε ≤ a) (hεc : 2*ε ≤ c)
    (hrmax : rmax*((2:ℝ)*Real.sqrt d*Real.sqrt b) ≤ 1/2) :
    ∃ H : ℝ, 0 < H ∧ H ≤ 1 ∧
      ∀ (j : ℕ) {L : ℝ} (hL : 0 < L) (hcap : 4*Real.sqrt (shearB e)*2 ≤ L)
        {χTube : ℝ → ℝ} (hTube : ContDiff ℝ ∞ χTube)
        (hTubeS : tsupport χTube ⊆ Icc (-1/(16*shearB e)) (1/(16*shearB e)))
        {χz : ℝ → ℝ} (hz : ContDiff ℝ ∞ χz)
        (hzS : ∀ z, 0 < z → χz z ≠ 0 → z ∈ Icc l u)
        {E : ℝ × ℝ → ℝ} (hE : ContDiff ℝ ∞ E)
        (hES : tsupport E ⊆ Ioo c d ×ˢ Ioo a b),
      ∃ J : ℝ, 0 ≤ J ∧
      ∀ {R q η : ℝ}, 1 ≤ R → 1 ≤ q → q^2 ≤ R → 0 < η → η ≤ ηmax →
        (high = false → q = 1) → q*η ≤ H → η*2 ≤ q*l/4 →
        ∀ k : ℕ, ∀ v f : 𝓢(ℝ,ℂ),
          HasCompactSupport (v:ℝ → ℂ) → HasCompactSupport (f:ℝ → ℂ) →
          ‖radialBand e L R q η l u j k χTube χz E v f‖ ≤
          (3*(Real.pi*(q^((j:ℝ)/2)/q^2)*
            (J*Real.sqrt q*tubeEqualEnergyRegimeDecay νmax rmax q (R*q^2*η) (k+1)))) *
            (‖v.toLp 2 volume‖*‖f.toLp 2 volume‖) := by
  have hl : 0 < l := by linarith
  obtain ⟨H,hH,hH1,hB⟩ := retained_middle_mode_geometry_first_dot high he hr hza haa hca
    hηmax (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)≤2)
    hab hcd hz0 hz2 hsmall hsmall2 hνchart hνfield hε hνmax hεa hεc hrmax
  refine ⟨H,hH,hH1,?_⟩
  intro j L hL hcap χTube hTube hTubeS χz hz hzS E hE hES
  obtain ⟨J,hJ,hK⟩ := hB j hL hcap hTube hTubeS retained_middle_plateau_dot
    (retained_positive_mask_smooth_dot (l:=l) hz) retained_shell_smooth
    (retained_positive_mask_support_dot hl hzS) retained_shell_support hE hES
  refine ⟨J,hJ,?_⟩
  intro R q η hR hq hqR hη hηup hInter hqη hdet k v f hv hf
  let W := 1+Real.sqrt (max b d+1)
  have hb0 : 0 < b := by linarith
  have hd0 : 0 < d := by linarith
  have hm : 0 ≤ max b d+1 := by positivity
  have hW : max b d < W^2 := by
    unfold W
    nlinarith only [Real.sq_sqrt hm,Real.sqrt_nonneg (max b d+1)]
  have hbW : b < W^2 := (le_max_left _ _).trans_lt hW
  have hdW : d < W^2 := (le_max_right _ _).trans_lt hW
  have hTS : HasCompactSupport χTube :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport χTube) hTubeS
  apply retained_middle_radialBand_from_mode_bound_dot he (zero_lt_one.trans_le hR)
    (zero_lt_one.trans_le hq) hl hbW hdW j k hTube.continuous hz.continuous
    hTS hzS hE.continuous hES ?_ v f hv hf
  intro v' f' hv' hf' hvL hfL
  have h := hK hR hq hqR hη hηup hInter hqη hdet hbW hdW k hv' hf' hvL hfL
  norm_num at h
  exact h

/-- One shared set of geometric thresholds for both actual retained
frequency selectors, followed by the fixed-harmonic sharp bound
for the literal middle-energy panel. All constants precede R,q,η,k.
The author can sum this explicit bound at a fixed k. -/
theorem retained_middle_actual_high_intermediate_dot
    {e l E₀ E₁ C₁ C₀ ρ₀ ρ εE : ℝ} (he : 0 < e)
    (hl : 0 < l) (hl' : l ≤ 1/2)
    (hE₀ : 0 < E₀) (hE : E₀ < E₁) (hC : C₁ < C₀)
    (hρ₀ : 0 < ρ₀) (hρ : ρ₀ ≤ ρ) (hρ' : ρ < 1)
    (hεE : 0 < εE) (hεbound : εE ≤ (ρ^2-ρ₀^2)*E₀/(1+ρ₀^2)) (n : ℕ) :
    ∃ ηmax H νmax rmax : ℝ, 0 < ηmax ∧ 0 < H ∧ H ≤ 1 ∧
      0 < νmax ∧ 0 < rmax ∧ rmax ≤ 1 ∧
      ∀ (j : ℕ) {L : ℝ} (hL : 0 < L) (hcap : 4*Real.sqrt (shearB e)*2 ≤ L)
        {χTube : ℝ → ℝ} (hTube : ContDiff ℝ ∞ χTube)
        (hTubeS : tsupport χTube ⊆ Icc (-1/(16*shearB e)) (1/(16*shearB e))),
      ∃ J : ℝ, 0 ≤ J ∧
      let E := retainedEnergyMiddle E₀ E₁ C₁ C₀ ρ εE
      (∀ {R q η : ℝ}, 1 ≤ R → 1 ≤ q → q^2 ≤ R → 0 < η → η ≤ ηmax →
        q*η ≤ H → ∀ k : ℕ, ∀ v f : 𝓢(ℝ,ℂ),
          HasCompactSupport (v:ℝ → ℂ) → HasCompactSupport (f:ℝ → ℂ) →
          ‖radialBand e L R q η (1/2) 2 j k χTube retainedShell E v f‖ ≤
          (3*(Real.pi*(q^((j:ℝ)/2)/q^2)*
            (J*Real.sqrt q*tubeEqualEnergyRegimeDecay νmax rmax q (R*q^2*η) (k+1)))) *
              (‖v.toLp 2 volume‖*‖f.toLp 2 volume‖)) ∧
      (∀ {R η : ℝ}, 1 ≤ R → 0 < η → η ≤ ηmax → η ≤ H →
        ∀ k : ℕ, ∀ v f : 𝓢(ℝ,ℂ),
          HasCompactSupport (v:ℝ → ℂ) → HasCompactSupport (f:ℝ → ℂ) →
          ‖radialBand e L R 1 η l (2*unequalQ n) j k χTube (retainedIntermediate l n) E v f‖ ≤
          (3*(Real.pi*(J*tubeEqualEnergyRegimeDecay νmax rmax 1 (R*η) (k+1)))) *
            (‖v.toLp 2 volume‖*‖f.toLp 2 volume‖)) := by
  let a := retainedEnergyFloor E₀ ρ₀/2
  let b := max C₀ (retainedEnergyFloor E₀ ρ₀)+1
  let r := min a l/2
  let ηmax := min (l/8) (1/(16*shearB e))
  have hflo : 0 < retainedEnergyFloor E₀ ρ₀ := by unfold retainedEnergyFloor; positivity
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < retainedEnergyFloor E₀ ρ₀ := by unfold a; linarith
  have hb' : C₀ < b := by unfold b; linarith only [le_max_left C₀ (retainedEnergyFloor E₀ ρ₀)]
  have hab : a ≤ b := by
    unfold a b
    linarith only [le_max_right C₀ (retainedEnergyFloor E₀ ρ₀),hflo]
  have hr : 0 < r := by unfold r; positivity
  have haa : 0 < a-r := by unfold r; linarith only [min_le_left a l,ha]
  have hla : 0 < l-r := by unfold r; linarith only [min_le_right a l,hl]
  have hhalf : 0 < (1/2:ℝ)-r := by linarith only [hla,hl']
  have hβ : 1 ≤ shearB e := by unfold shearB; nlinarith only [sq_nonneg e]
  have hβ0 : 0 < shearB e := zero_lt_one.trans_le hβ
  have hηmax : 0 < ηmax := by unfold ηmax; positivity
  have hηl : ηmax ≤ l/8 := min_le_left _ _
  have hηb : ηmax ≤ 1/(16*shearB e) := min_le_right _ _
  have hprod : shearB e*ηmax ≤ 1/16 := by
    have h := (le_div_iff₀ (show 0 < 16*shearB e by positivity)).mp hηb
    linarith only [h]
  have hsmall : 2*shearB e*(ηmax*2) ≤ 1 := by nlinarith only [hprod]
  have hη1 : ηmax ≤ 1/16 := by
    calc
      ηmax = 1*ηmax := by ring
      _ ≤ shearB e*ηmax := mul_le_mul_of_nonneg_right hβ hηmax.le
      _ ≤ 1/16 := hprod
  have hsmall2 : shearB e*(ηmax*2)^2 < 1 := by
    have hmul := mul_le_mul hprod hη1 hηmax.le (by norm_num : (0:ℝ)≤1/16)
    nlinarith only [hmul]
  obtain ⟨ε,νmax,rmax,hε,hν,hrmax,hrmax1,hεa,hεc,hνchart,hνfield,hνmax,hfield⟩ :=
    tube_equal_energy_angular_thresholds_exist (b:=b) (d:=b) haa haa hr
      (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)≤2)
  obtain ⟨HH,hHH,hHH1,hHi⟩ := retained_middle_radial_geometry_first_dot true he hr hhalf
    haa haa hηmax.le hab hab (by norm_num : (1/2:ℝ)≤2) (fun _ => le_rfl)
    hsmall hsmall2 hνchart hνfield hε hνmax hεa hεc hfield
  have hqₙ := unequalQ_one_le n
  have hmid : l ≤ 2*unequalQ n := by linarith only [hl',hqₙ]
  obtain ⟨HM,hHM,hHM1,hMi⟩ := retained_middle_radial_geometry_first_dot false he hr hla
    haa haa hηmax.le hab hab hmid (by intro h; contradiction)
    hsmall hsmall2 hνchart hνfield hε hνmax hεa hεc hfield
  let H := min HH HM
  have hH : 0 < H := lt_min hHH hHM
  refine ⟨ηmax,H,νmax,rmax,hηmax,hH,(min_le_left _ _).trans hHH1,hν,hrmax,hrmax1,?_⟩
  intro j L hL hcap χTube hTube hTubeS
  let E := retainedEnergyMiddle E₀ E₁ C₁ C₀ ρ εE
  have hPanel := retainedEnergy_panel hE₀ hE hC hρ₀ hρ hρ' hεE hεbound ha' ha' hb' hb'
  obtain ⟨JH,hJH,hBH⟩ := hHi j hL hcap hTube hTubeS retained_shell_smooth
    retained_high_positive_shell_guard_dot hPanel.1 hPanel.2
  obtain ⟨JM,hJM,hBM⟩ := hMi j hL hcap hTube hTubeS (retained_intermediate_smooth l n)
    (retained_mid_positive_shell_guard_dot hl hl' n) hPanel.1 hPanel.2
  let J := max JH JM
  have hJ : 0 ≤ J := hJH.trans (le_max_left _ _)
  refine ⟨J,hJ,?_⟩
  constructor
  · intro R q η hR hq hqR hη hηup hqη k v f hv hf
    have hdet : η*2 ≤ q*(1/2:ℝ)/4 := by
      have hδ : η ≤ l/8 := hηup.trans hηl
      nlinarith only [hδ,hl',hq]
    have hHη : q*η ≤ HH := hqη.trans (min_le_left _ _)
    have Hbound := hBH hR hq hqR hη hηup (by intro h; contradiction) hHη hdet k v f hv hf
    have hμ : 0 < R*q^2*η := by positivity
    have hdec := retained_middle_regime_decay_nonneg_dot (q:=q) (νmax:=νmax)
      (rmax:=rmax) hμ (k+1)
    have hJle : JH ≤ J := le_max_left _ _
    have hj := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hJle (Real.sqrt_nonneg q)) hdec
    have hP : 0 ≤ Real.pi*(q^((j:ℝ)/2)/q^2) := by positivity
    have hc0 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj hP)
      (by norm_num : (0:ℝ)≤3)
    exact Hbound.trans (mul_le_mul_of_nonneg_right hc0 (by positivity))
  · intro R η hR hη hηup hHη k v f hv hf
    have hdet : η*2 ≤ (1:ℝ)*l/4 := by linarith only [hηup.trans hηl]
    have hMη : (1:ℝ)*η ≤ HM := by rw [one_mul]; exact hHη.trans (min_le_right _ _)
    have Mbound := hBM hR (le_rfl : (1:ℝ)≤1) (by simpa using hR)
      hη hηup (fun _ => rfl) hMη hdet k v f hv hf
    have hμ : 0 < R*η := by positivity
    have hdec := retained_middle_regime_decay_nonneg_dot (q:=1) (νmax:=νmax)
      (rmax:=rmax) hμ (k+1)
    simp only [Real.one_rpow,one_pow,div_one,Real.sqrt_one,mul_one] at Mbound
    have hJle : JM ≤ J := le_max_right _ _
    have hj := mul_le_mul_of_nonneg_right hJle hdec
    have hc0 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj Real.pi_pos.le)
      (by norm_num : (0:ℝ)≤3)
    exact Mbound.trans (mul_le_mul_of_nonneg_right hc0 (by positivity))

#print axioms retained_middle_radial_geometry_first_dot
#print axioms retained_middle_actual_high_intermediate_dot
end Wigner.Opposing.Tube
