module
public import WignerEndpointWeightedPartsDot
public import CarrierAbsorb

@[expose] public section

/-! Lemma 3.7: an exponentially small modulated cross pairing implies
exponential decay of the actual weighted moment, contradicting the
finite one-sided endpoint. The finite modulation window is explicit. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Real MeasureTheory Set Filter Topology

theorem endpointWeightedParts_gaussian_dot {D : Set ℝ} {f : ℝ → ℝ}
    (hD : MeasurableSet D) (hf : Measurable f) {σ κ M : ℝ}
    (hσ : 0<σ) (hκ : 0≤κ) (hM : 0<M) (hs : σ^2=1/M)
    (Δ : ℝ) (z : ℂ) :
    let F := fun l => gaussianH (endpointWeightedGDot D f κ M σ Δ l) M z
    (√π:ℂ)*gaussianH (endpointWeightedMomentDot D f κ Δ σ M) M z =
      F (-(M/4))-F (M/4)-((κ:ℂ)+Complex.I*(Δ:ℂ))*
        (∫ l in Ioc (-(M/4)) (M/4),F l) := by
  let a := M/4
  let c := (κ:ℂ)+Complex.I*(Δ:ℂ)
  let K := fun l y => gaussianFactor M z y*endpointWeightedGDot D f κ M σ Δ l y
  let b : ℂ := (√(M/π):ℝ)
  have ha : 0≤a := by unfold a; positivity
  have hG (l : ℝ) (hl : |l|≤a) : Integrable (K l) := by
    refine gaussian_bounded_integrable hM
      (((endpointWeightedG_measurable_dot hD hf hσ κ M Δ).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (B:=Real.exp (κ*M/4)*√π) ?_ z
    intro y
    exact endpointWeightedG_bound_dot hσ hκ hM.le hl Δ y
  have hneg : Integrable (K (-a)) := hG _ (by rw [abs_neg,abs_of_nonneg ha])
  have hpos : Integrable (K a) := hG _ (abs_of_nonneg ha).le
  have hprod : Integrable (Function.uncurry K)
      ((volume.restrict (Ioc (-a) a)).prod volume) := by
    have hg : Integrable (gaussianFactor M z) := by
      simpa using gaussian_bounded_integrable hM
        (h:=fun _ => 1) (B:=1) aestronglyMeasurable_const (by simp) z
    refine (hg.comp_snd (volume.restrict (Ioc (-a) a))).mul_bdd
      (c:=Real.exp (κ*M/4)*√π)
      (endpointWeightedG_measurable_dot hD hf hσ κ M Δ).aestronglyMeasurable ?_
    have hm : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc (-a) a)).prod volume),
        p.1∈ Ioc (-a) a :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hm] with p hp
    exact endpointWeightedG_bound_dot hσ hκ hM.le
      (abs_le.mpr ⟨hp.1.le,hp.2⟩) Δ p.2
  have hi : Integrable (fun y => ∫ l in Ioc (-a) a,K l y) :=
    hprod.integral_prod_right
  have he : (√π:ℂ)*(∫ y,gaussianFactor M z y*
        endpointWeightedMomentDot D f κ Δ σ M y) =
      (∫ y,K (-a) y)-(∫ y,K a y)-c*(∫ l in Ioc (-a) a,∫ y,K l y) := by
    rw [integral_integral_swap (f:=K) hprod,← integral_const_mul,
      ← integral_const_mul,
      ← integral_sub hneg hpos,
      ← integral_sub (f:=fun y=>K (-a) y-K a y)
        (g:=fun y=>c*(∫ l in Ioc (-a) a,K l y)) (hneg.sub hpos) (hi.const_mul c)]
    apply integral_congr_ae
    filter_upwards with y
    change (√π:ℂ)*(gaussianFactor M z y*endpointWeightedMomentDot D f κ Δ σ M y) =
      K (-a) y-K a y-c*(∫ l in Ioc (-a) a,K l y)
    unfold K
    rw [integral_const_mul,mul_left_comm,endpointWeightedParts_point_dot hσ hM hs κ Δ y]
    unfold a c
    ring
  change (√π:ℂ)*(b*(∫ y,gaussianFactor M z y*
      endpointWeightedMomentDot D f κ Δ σ M y)) =
    b*(∫ y,K (-a) y)-b*(∫ y,K a y)-
      c*(∫ l in Ioc (-a) a,b*(∫ y,K l y))
  rw [mul_left_comm,he,integral_const_mul]
  ring

set_option linter.unusedVariables false in
theorem endpointWeightedParts_bound_dot {D : Set ℝ} {f : ℝ → ℝ}
    (hD : MeasurableSet D) (hf : Measurable f) {σ κ M B : ℝ}
    (hσ : 0<σ) (hκ : 0≤κ) (hM : 0<M) (hs : σ^2=1/M)
    (hB : 0≤B) (Δ : ℝ) (z : ℂ)
    (hF : ∀ l, |l|≤M/4 →
      ‖gaussianH (endpointModulatedGDot D f σ Δ l) M z‖≤B) :
    ‖gaussianH (endpointWeightedMomentDot D f κ Δ σ M) M z‖ ≤
      (2+‖((κ:ℂ)+Complex.I*(Δ:ℂ))‖*(M/2))*
        Real.exp (κ*M/4)*B/√π := by
  let F := fun l => gaussianH (endpointWeightedGDot D f κ M σ Δ l) M z
  let a := M/4
  let c := (κ:ℂ)+Complex.I*(Δ:ℂ)
  let C := Real.exp (κ*M/4)*B
  have ha : 0≤a := by unfold a; positivity
  have hFb (l : ℝ) (hl : |l|≤a) : ‖F l‖≤C := by
    have he : F l=(endpointWeightDot κ M l:ℂ)*
        gaussianH (endpointModulatedGDot D f σ Δ l) M z := by
      unfold F gaussianH endpointWeightedGDot
      have h : (fun y : ℝ => Complex.exp (-(M:ℂ)*(((y:ℂ)-z)^2-
          2*Complex.I*((y:ℂ)-z)))*
          ((endpointWeightDot κ M l:ℂ)*endpointModulatedGDot D f σ Δ l y)) =
        (fun y : ℝ => (endpointWeightDot κ M l:ℂ)*
          (Complex.exp (-(M:ℂ)*(((y:ℂ)-z)^2-2*Complex.I*((y:ℂ)-z)))*
            endpointModulatedGDot D f σ Δ l y)) := by
        funext y
        ring
      rw [h,integral_const_mul]
      ring
    rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0≤endpointWeightDot κ M l from (Real.exp_pos _).le)]
    exact mul_le_mul (endpointWeight_bound_dot hκ hM.le hl)
      (hF l hl) (norm_nonneg _) (Real.exp_pos _).le
  have hneg := hFb (-a) (by rw [abs_neg,abs_of_nonneg ha])
  have hpos := hFb a (abs_of_nonneg ha).le
  have hI : ‖∫ l in Ioc (-a) a,F l‖≤C*(M/2) := by
    have h : ∀ l∈uIoc (-a) a,‖F l‖≤C := by
      rw [uIoc_of_le (neg_le_self ha)]
      exact fun l hl => hFb l (abs_le.mpr ⟨hl.1.le,hl.2⟩)
    have ht := intervalIntegral.norm_integral_le_of_norm_le_const h
    rwa [intervalIntegral.integral_of_le (neg_le_self ha),
      show a- -a=M/2 by unfold a; ring,abs_of_nonneg (by positivity : 0≤M/2)] at ht
  have hparts := endpointWeightedParts_gaussian_dot hD hf hσ hκ hM hs Δ z
  change (√π:ℂ)*gaussianH (endpointWeightedMomentDot D f κ Δ σ M) M z =
    F (-a)-F a-c*(∫ l in Ioc (-a) a,F l) at hparts
  have hnorm : √π*‖gaussianH (endpointWeightedMomentDot D f κ Δ σ M) M z‖ ≤
      C+C+‖c‖*(C*(M/2)) := by
    rw [← Real.norm_of_nonneg (sqrt_nonneg π),← Complex.norm_real,← norm_mul,hparts]
    calc
      _ ≤ ‖F (-a)-F a‖+‖c*(∫ l in Ioc (-a) a,F l)‖ := norm_sub_le _ _
      _ ≤ C+C+‖c‖*(C*(M/2)) := by
        rw [norm_mul]
        exact add_le_add ((norm_sub_le _ _).trans (add_le_add hneg hpos))
          (mul_le_mul_of_nonneg_left hI (norm_nonneg c))
  apply (le_div_iff₀ (sqrt_pos.mpr pi_pos)).2
  calc
    _ = √π*‖gaussianH (endpointWeightedMomentDot D f κ Δ σ M) M z‖ := mul_comm _ _
    _ ≤ _ := hnorm
    _ = _ := by unfold c C; ring

theorem endpointWeighted_decay_from_primitive_dot {D : Set ℝ} {f : ℝ → ℝ}
    {κ Δ a r c C : ℝ} (hD : MeasurableSet D) (hf : Measurable f)
    (hκ : 0≤κ) (hc : κ/4<c) (hC : 0≤C)
    (hdec : ∀ᶠ M : ℝ in atTop,∀ x : ℝ, |x-a|≤r/4 → ∀ l,|l|≤M/4 →
      ‖gaussianH (endpointModulatedGDot D f (endpointWidthDot M) Δ l) M x‖ ≤
        C*Real.exp (-c*M)) :
    ∃ d : ℝ,0<d ∧ ∀ᶠ M : ℝ in atTop,∀ x : ℝ, |x-a|≤r/4 →
      ‖gaussianH (endpointWeightedMomentDot D f κ Δ (endpointWidthDot M) M) M x‖ ≤
        Real.exp (-d*M) := by
  let d := (c-κ/4)/2
  let K := (2+‖((κ:ℂ)+Complex.I*(Δ:ℂ))‖/2)*C/√π
  have hd : 0<d := by unfold d; linarith
  have hK : 0≤K := by unfold K; positivity
  have hlim : Tendsto (fun M : ℝ => K*M*exp (-d*M)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one, mul_zero, mul_assoc] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 d hd).const_mul K
  refine ⟨d,hd,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hdec,
    hlim.eventually (gt_mem_nhds zero_lt_one)] with M hM hdecM hp
  intro x hx
  have hMp : 0<M := by linarith
  have h := endpointWeightedParts_bound_dot hD hf (endpointWidth_pos_dot hMp) hκ hMp
    (endpointWidth_sq_dot hMp) (B:=C*exp (-c*M)) (by positivity) Δ (x:ℂ) (hdecM x hx)
  calc
    _ ≤ _ := h
    _ = ((2+‖((κ:ℂ)+Complex.I*(Δ:ℂ))‖*(M/2))*C/√π)*
        exp (-(2*d)*M) := by
      have he : exp (κ*M/4)*exp (-c*M)=exp (-(2*d)*M) := by
        rw [← exp_add]
        congr 1
        unfold d
        ring
      rw [← he]
      ring
    _ ≤ K*M*exp (-(2*d)*M) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      unfold K
      have hcoef : 2+‖((κ:ℂ)+Complex.I*(Δ:ℂ))‖*(M/2) ≤
          (2+‖((κ:ℂ)+Complex.I*(Δ:ℂ))‖/2)*M := by
        linarith only [hM]
      calc
        _ ≤ ((2+‖((κ:ℂ)+Complex.I*(Δ:ℂ))‖/2)*M)*C/√π :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hC) (sqrt_nonneg _)
        _ = _ := by ring
    _ = (K*M*exp (-d*M))*exp (-d*M) := by
      rw [show exp (-(2*d)*M)=exp (-d*M)*exp (-d*M) by
        rw [← exp_add]; congr 1; ring]
      ring
    _ ≤ _ := mul_le_of_le_one_left (exp_pos _).le hp.le

theorem endpointPrimitive_no_decay_dot {D : Set ℝ} {f : ℝ → ℝ}
    {κ Δ a r A B c C : ℝ} (hD : IsOpen D) (hf : ContinuousOn f D)
    (hm : Measurable f) (hκ : 0<κ) (hκ' : κ≤1/8)
    (hA : 0≤A) (hB : 0≤B) (hr : 0<r)
    (hleft : ∀ y,y<a → y∉D) (hright : Ioo a (a+r)⊆D)
    (hLower : ∀ y∈D,-B-A*|y-a|≤f y)
    (hc : κ/4<c) (hC : 0≤C)
    (hdec : ∀ᶠ M : ℝ in atTop,∀ x : ℝ, |x-a|≤r/4 → ∀ l,|l|≤M/4 →
      ‖gaussianH (endpointModulatedGDot D f (endpointWidthDot M) Δ l) M x‖ ≤
        C*exp (-c*M)) : False := by
  obtain ⟨d,hd,hdec'⟩ := endpointWeighted_decay_from_primitive_dot
    hD.measurableSet hm hκ.le hc hC hdec
  exact endpointWeighted_no_decay_dot hD hf hm hκ hκ' hA hB hr hleft hright
    hLower hd (C:=1) (by norm_num) (by simpa using hdec')

#print axioms endpointWeightedParts_gaussian_dot
#print axioms endpointWeightedParts_bound_dot
#print axioms endpointWeighted_decay_from_primitive_dot
#print axioms endpointPrimitive_no_decay_dot
end Wigner.NegativeCorrection
