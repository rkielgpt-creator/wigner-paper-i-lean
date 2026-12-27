module
public import StripProfileBudget
public import StripStirlingGap
public import ProfileGammaDifference

@[expose] public section

/-! The exact real trace of the holomorphic weight matches the linear term
in the incomplete gamma difference, with all constants retained. -/
noncomputable section
namespace Wigner.Oval.StripProfile
open Real Set Filter Topology Wigner.Strip.Generic Wigner.Fock Wigner.Strip.Chord
variable {s : ℝ} {symm boundary : Prop}

private theorem scale_density (k : ℕ) {L u : ℝ} (hL : 0 ≤ L) (hu : 0 ≤ u) :
    gammaDensity k L * exp (L*(1-u^2)) * u^k = gammaDensity k (L*u^2) := by
  have he : (u^2)^((k:ℝ)/2) = u^k := by
    rw [← Real.rpow_natCast_mul hu, Nat.cast_ofNat,
      show (2:ℝ)*(k/2) = k by ring,Real.rpow_natCast]
  rw [gammaDensity,gammaDensity,Real.mul_rpow hL (sq_nonneg _),he,
    show -(L*u^2) = -L + L*(1-u^2) by ring,exp_add]
  ring

theorem real_shapeWeight (P : StripProfile s symm boundary) (k : ℕ) (L t : ℝ) :
    P.shapeWeight k L t = ↑((P.F t).re * exp (L*(1-((P.F t).re/P.minRadius)^2)) *
      ((P.F t).re/P.minRadius)^k) := by
  have he : ((P.F t).re : ℂ) = P.F t := by
    apply Complex.ext <;> simp [P.real_on_real]
  unfold shapeWeight
  push_cast
  rw [he]

theorem continuous_shapeWeight (P : StripProfile s symm boundary) (hs : 0 < s) (k : ℕ) (L : ℝ) :
    Continuous (fun t : ℝ => P.shapeWeight k L t) := by
  simp_rw [real_shapeWeight]
  have hc := generic_trace_continuous hs P.holomorphic
  fun_prop

theorem gamma_shapeWeight (P : StripProfile s symm boundary) (hs : 0 < s) (k : ℕ) (R t : ℝ) :
    (gammaDensity k (R^2*P.minRadius^2) : ℂ) * P.shapeWeight k (R^2*P.minRadius^2) t =
      ↑((P.F t).re * gammaDensity k (R^2*(P.F t).re^2)) := by
  have hm := P.minRadius_pos hs
  have hr := (P.polar t).1
  rw [P.real_shapeWeight,← Complex.ofReal_mul]
  congr 1
  have he := scale_density k (show 0 ≤ R^2*P.minRadius^2 by positivity)
    (div_nonneg hr.le hm.le)
  rw [show R^2*P.minRadius^2*((P.F t).re/P.minRadius)^2 = R^2*(P.F t).re^2
    by field_simp] at he
  rw [← he]
  ring

theorem phase_error (P : StripProfile s symm boundary) (hs : 0 < s) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ {R η : ℝ} {k : ℕ} (hR : 0 < R),
      0 ≤ η → 2 ≤ R^2*P.minRadius^2 → (k:ℝ) ≤ 2*(R^2*P.minRadius^2)+1 →
      R^2*η ≤ δ → ∀ (n : ℕ) (β : ℝ) (Q U : StripProfile s symm boundary),
      (∀ t : ℝ, (Q.F t).re = (P.F t).re + η*cos (n*t + β)) →
      (∀ t : ℝ, (U.F t).re = (P.F t).re + -η*cos (n*t + β)) →
      ∀ t, ‖(Q.physicalMask hs hR).gammaDifference (U.physicalMask hs hR) k t -
        ((4*(R^2*η)*gammaDensity k (R^2*P.minRadius^2):ℝ):ℂ) *
          modulate n β (fun x : ℝ => P.shapeWeight k (R^2*P.minRadius^2) x) t‖ ≤
        C*(R^2*η)^2*gammaDensity k (R^2*P.minRadius^2) := by
  obtain ⟨M,hM⟩ := P.bounded
  have hupper (t : ℝ) : (P.F t).re ≤ M :=
    (Complex.re_le_norm _).trans (hM t (by simpa using hs))
  obtain ⟨C,δ,hC,hδ,he⟩ := gamma_difference_estimate (P.minRadius_pos hs)
    ((P.polar 0).1.trans_le (hupper 0))
  refine ⟨C,δ,hC,hδ,?_⟩
  intro R η k hR hη hL hk hd n β Q U hQ hU t
  let r := (P.F t).re
  let q := cos (n*t + β)
  let L := R^2*P.minRadius^2
  have herr := he hR hη ((P.minRadius_least hs).2 (mem_range_self t)) (hupper t)
    (abs_cos_le_one (n*t+β)) hL hk hd
  have heq : ((4*(R^2*η)*gammaDensity k L:ℝ):ℂ) *
        modulate n β (fun x : ℝ => P.shapeWeight k L x) t =
        ((4*(R^2*η)*r*q*gammaDensity k (R^2*r^2):ℝ):ℂ) := by
    calc
      _ = ((4*(R^2*η):ℝ):ℂ) * ↑q * (↑(gammaDensity k L) * P.shapeWeight k L t) := by
        simp only [modulate,q,Complex.ofReal_mul]
        ring
      _ = _ := by
        unfold L
        rw [P.gamma_shapeWeight hs]
        unfold r
        push_cast
        ring
  unfold L at heq
  rw [heq,TestMask.gammaDifference,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  change |gammaTail k ((R*(U.F t).re)^2) - gammaTail k ((R*(Q.F t).re)^2) - _| ≤ _
  rw [hU t,hQ t,neg_mul,← sub_eq_add_neg,mul_pow,mul_pow R]
  exact herr

#print axioms gamma_shapeWeight
#print axioms phase_error

private theorem scale_and_frequency (hs : 0 < s) (hs' : s ≤ log 2 / 2)
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ k j : ℕ, |(k:ℝ)-2*exp (-2*s)*L| ≤ 1 → (j:ℝ) ≤ L/4 →
      k ≠ 0 ∧ j ≤ k ∧ (k:ℝ) ≤ 2*L+1 ∧ exp (-s*((k-j:ℕ):ℝ))/m^2 ≤ δ := by
  have hlo : 1 ≤ 2*exp (-2*s) := by
    have h := exp_le_exp.mpr (show 2*s ≤ log 2 by linarith)
    rw [exp_log (by norm_num)] at h
    rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),one_mul]
    exact h
  have hhi : 2*exp (-2*s) ≤ 2 :=
    mul_le_of_le_one_right (by norm_num) (exp_le_one_iff.mpr (by linarith))
  have ht : Tendsto (fun L : ℝ => exp (-(s/2 * L))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (half_pos hs))
  filter_upwards [eventually_ge_atTop 4,
    ht.eventually (gt_mem_nhds (show 0 < δ*m^2 by positivity))] with L hL hδ' k j hk hj
  have hL0 : 0 ≤ L := by linarith
  have hl : L-1 ≤ (k:ℝ) := by
    linarith only [(abs_le.mp hk).1,mul_le_mul_of_nonneg_right hlo hL0]
  have hjk : j ≤ k := by exact_mod_cast (show (j:ℝ) ≤ (k:ℝ) by linarith)
  refine ⟨?_,hjk,?_,(div_le_iff₀ (sq_pos_of_pos hm)).mpr ?_⟩
  · rintro rfl
    simp only [Nat.cast_zero] at hl
    linarith
  · linarith only [(abs_le.mp hk).2,mul_le_mul_of_nonneg_right hhi hL0]
  · refine le_trans (exp_le_exp.mpr ?_) (le_of_lt hδ')
    rw [Nat.cast_sub hjk,neg_mul,neg_le_neg_iff]
    linarith only [mul_le_mul_of_nonneg_left (show L/2 ≤ (k:ℝ)-j by linarith) hs.le]

/- The actual perturbation of a varying profile. A single Fourier gain serves
all large real dilations and all prescribed accuracies. -/
set_option maxHeartbeats 1000000 in
theorem perturbation_of_fourier_gain (P : StripProfile s symm boundary)
    (hs : 0 < s) (hs' : s ≤ log 2 / 2) (hg : P.FourierGain) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∃ Q, dist P Q < ε ∧
      Q.beats hs (2 * (1 - exp (-2 * s)) - c) R := by
  obtain ⟨c,A,hc,hc',hA,hgain⟩ := hg
  obtain ⟨C,δ,hC,hδ,herr⟩ := P.phase_error hs
  obtain ⟨D,hD,hbud⟩ := P.physical_budget hs
  obtain ⟨d,hd,hpert⟩ := P.phase_perturbation hs
  let m := P.minRadius
  have hm : 0 < m := P.minRadius_pos hs
  let a := 2*(1-exp (-2*s))-c
  have ha : 0 ≤ a := by unfold a; linarith
  have ha1 : a ≤ 1 := by
    have h := exp_le_exp.mpr (show 2*s ≤ log 2 by linarith)
    rw [exp_log (by norm_num)] at h
    have hlo : 1 ≤ 2*exp (-2*s) := by
      rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),one_mul]
      exact h
    unfold a
    linarith
  have hgap := stirlingGap hs hs' c A C D m hc hc' hA hC hD hm
  have hLtop : Tendsto (fun R : ℝ => R^2*m^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_mul_const (sq_pos_of_pos hm)
  have hinv : Tendsto (fun R : ℝ => (R^2*m^2)⁻¹) atTop (𝓝 0) := hLtop.inv_tendsto_atTop
  refine ⟨c,hc,?_⟩
  intro ε hε
  filter_upwards [eventually_ge_atTop 1, hLtop.eventually_ge_atTop 2,
    hinv.eventually (gt_mem_nhds hε),hinv.eventually (gt_mem_nhds hd),hLtop.eventually hgain,
    hLtop.eventually hgap,hLtop.eventually (scale_and_frequency hs hs' hm hδ)]
    with R hR1 hL2 hε' hd' hgain' hgap' hscale
  let L := R^2*m^2
  change 2 ≤ L at hL2
  have hL : 0 < L := by linarith
  have hR : 0 < R := by linarith
  obtain ⟨k,j,hk,hnear,hj,hpar,hgain''⟩ := hgain'
  obtain ⟨hk0,hjk,hk',hv⟩ := hscale k j hnear hj
  let n := k-j
  let η := L⁻¹ * exp (-s*(n:ℝ))
  have hη : 0 ≤ η := by unfold η; positivity
  have heta : R^2*η = exp (-s*(n:ℝ))/m^2 := by
    unfold η L
    field_simp
  have hηd : |η| * exp (s*n) = L⁻¹ := by
    rw [abs_of_nonneg hη]
    unfold η
    rw [mul_assoc,← exp_add,neg_mul,neg_add_cancel,exp_zero,mul_one]
  have hn : symm → Even n := fun h => hk.tsub (hpar h)
  let F : ℝ → ℂ := fun t => P.shapeWeight k L t
  have hF : Continuous F := P.continuous_shapeWeight hs k L
  obtain ⟨β,_,hβ⟩ := choose_phase hjk hF
  obtain ⟨Q,hQ,hQ'⟩ := hpert n hn β η (hηd.trans_le (le_of_lt hd'))
  obtain ⟨U,hU,hU'⟩ := hpert n hn β (-η) (by rw [abs_neg,hηd]; exact le_of_lt hd')
  rw [hηd] at hQ
  rw [abs_neg,hηd] at hU
  let B := √(D*L*exp (-a*L))
  let E (Y : StripProfile s symm boundary) := exp (-a * Y.minRadius^2 * R^2)
  have hcost (Y : StripProfile s symm boundary) (hY : dist P Y ≤ L⁻¹) :
      (Y.physicalMask hs hR).budget (E Y) ≤ B^2 := by
    rw [show B^2 = D*L*exp (-a*L) from sq_sqrt (by positivity)]
    exact hbud hR ha ha1 hR1 (by change 1 ≤ L; linarith) Y hY
  have hlin := herr hR hη hL2 hk' (heta.trans_le hv) n β Q U hQ' hU'
  have hw : 0 ≤ 4*(R^2*η)*gammaDensity k L := by unfold gammaDensity; positivity
  have hcoeff : A*exp (c*L)/exp (s*j)/2 ≤ ‖coeff k (modulate n β F)‖ := by
    apply le_trans _ hβ
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [div_le_iff₀ (exp_pos _),mul_comm _ (exp (s*j))]
    exact hgain''
  have hfinal : 2*B < TestMask.prefactor k *
      (4*(R^2*η)*gammaDensity k L * ‖coeff k (modulate n β F)‖ -
        C*(R^2*η)^2*gammaDensity k L) := by
    have h := hgap' k j hnear hj
    change 2*B < TestMask.prefactor k *
      (4*(exp (-s*(n:ℝ))/m^2)*gammaDensity k L*(A*exp (c*L)/exp (s*j)/2) -
        C*(exp (-s*(n:ℝ))/m^2)^2*gammaDensity k L) at h
    rw [← heta] at h
    exact h.trans_le (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hcoeff hw) _)
      (by unfold TestMask.prefactor; positivity))
  rcases TestMask.signed_test _ _ hk0 (modulate_continuous n β hF) hw hlin
    (hcost Q hQ) (hcost U hU) (sqrt_nonneg _) hfinal with h | h
  · exact ⟨Q,hQ.trans_lt hε',h⟩
  · exact ⟨U,hU.trans_lt hε',h⟩

theorem prescribed_rate_of_fourier_gain (symm boundary : Prop)
    (hs : 0 < s) (hs' : s ≤ log 2 / 2) (D : Set ℝ) (hD : ¬ BddAbove D)
    (hg : ∀ P : StripProfile s symm boundary, P.Varies → P.FourierGain) :
    {P : StripProfile s symm boundary | 0 < P.lowerRate hs D ∧
      P.lowerRate hs D < ((2 * (1 - exp (-2 * s)) : ℝ) : EReal)}
      ∈ residual (StripProfile s symm boundary) :=
  prescribed_rate_of_perturbation symm boundary hs hs' D hD
    (fun P hP => P.perturbation_of_fourier_gain hs hs' (hg P hP))

#print axioms perturbation_of_fourier_gain
#print axioms prescribed_rate_of_fourier_gain
end Wigner.Oval.StripProfile
