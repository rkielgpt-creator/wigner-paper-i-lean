module
public import EndpointTranslation
public import EndpointPayment
public import WignerEndpointRegionMixtureDot

@[expose] public section

/-!
# Physical packet estimates on the restricted space

Apply the regional mixture identity to the clipped packets. Their
compact center set guarantees a uniform Wigner mass bound, independently
for each width. This auxiliary bound is used only for Fubini.
-/
noncomputable section
set_option maxHeartbeats 900000
namespace Wigner.NegativeCorrection
open Filter MeasureTheory Real Topology Set Wigner.Fock
open scoped SchwartzMap ComplexConjugate

variable {D I S : Set ℝ} {f : ℝ → ℝ}

theorem endpoint_mixed_identity (D : Set ℝ) (f : ℝ → ℝ)
    (χ : EndpointTestsDot I) (hχ : ∀ t, ‖χ.val t‖ ≤ 1) (hS : IsCompact S)
    {σ : ℝ} (hσ : 0 < σ) {w : ℝ → ℂ} (hw : Continuous w)
    {ρ : ℝ} {e : EndpointTestsDot I} (p : EndpointTestsDot I)
    (he : e.val.toLp 2 (volume : Measure ℝ) = (ρ:ℂ) • ∫ y in S,
      w y • (endpointPacket χ σ y 0).val.toLp 2 (volume : Measure ℝ)) :
    endpointRestrictedFormDot D f I p e = (ρ:ℂ) * ∫ y in S,
      conj (w y) * endpointRestrictedFormDot D f I p (endpointPacket χ σ y 0) := by
  have hc := (endpoint_wigner_mass_continuous p.val).comp
    (endpointPacket_schwartz_continuous χ hσ)
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn hc.continuousOn
  exact endpointRegionMixture_identity_dot D f hS (ρ:=ρ) (w:=w) (C:=C) (φ:=fun y => (endpointPacket χ σ y 0).val)
    (e:=e.val) (p:=p.val) (endpointPacket_continuous χ hχ hσ 0) hw he
    (fun y hy => (Real.le_norm_self _).trans (hC y hy))

/-- The uncut physical pairing at width squared 1/M. -/
def endpointPair (D : Set ℝ) (f : ℝ → ℝ) (M x y m n : ℝ) : ℂ :=
  endpointProperFormDot D f (modPacket (√(1/M)) x m) (modPacket (√(1/M)) y n)

/-- The restricted pairing at width squared 1/M. -/
def endpointRestrictedPair (D : Set ℝ) (f : ℝ → ℝ) (χ : EndpointTestsDot I)
    (M x y m n : ℝ) : ℂ :=
  endpointRestrictedFormDot D f I (endpointPacket χ (√(1/M)) x m)
    (endpointPacket χ (√(1/M)) y n)

/-- The two Gaussian input estimates, before applying the finite index
argument. The frequency condition only concerns the mean of the two
modulations. -/
def EndpointInteriorBounds (D : Set ℝ) (f : ℝ → ℝ) (a L : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → η < L/10 → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ M : ℝ in atTop, ∀ x y m n : ℝ, ‖endpointPair D f M x y m n‖ ≤ 1 ∧
      ((x+y)/2 ∈ Icc (a+η) (a+L) → M/4 ≤ (m+n)/2 →
        ‖endpointPair D f M x y m n‖ ≤ 4 * exp (-c*M))

def EndpointCutoffBounds (D : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ (I : Set ℝ) (χ : EndpointTestsDot I), (∀ t, ‖χ.val t‖ ≤ 1) →
    ∀ R r : ℝ, 0 ≤ R → 0 < r → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ M : ℝ in atTop, ∀ x y m n : ℝ,
      |x| ≤ R → |y| ≤ R → |m| ≤ 2*M → |n| ≤ 2*M →
      (∀ t, |t-x| < r → χ.val t = 1) → (∀ t, |t-y| < r → χ.val t = 1) →
      ‖endpointRestrictedPair D f χ M x y m n - endpointPair D f M x y m n‖ ≤ exp (-c*M)

private def endpointAdmissible (χ : EndpointTestsDot I) (R r M x m : ℝ) : Prop :=
  |x| ≤ R ∧ |m| ≤ 2*M ∧ ∀ t, |t-x| < r → χ.val t = 1

private theorem endpoint_triangle (z w : ℂ) : ‖z‖ ≤ ‖z-w‖ + ‖w‖ :=
  (congrArg norm (sub_add_cancel z w)).symm.le.trans (norm_add_le _ _)

private theorem endpoint_combined_estimates {a L : ℝ} (hraw : EndpointInteriorBounds D f a L)
    (hcut : EndpointCutoffBounds D f) {η : ℝ} (hη : 0 < η) (hη' : η < L/10)
    (χ : EndpointTestsDot I) (hχ : ∀ t, ‖χ.val t‖ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧
    ∀ᶠ M : ℝ in atTop, ∀ x y m n : ℝ,
      endpointAdmissible χ (|a|+L) (η/4) M x m →
      endpointAdmissible χ (|a|+L) (η/4) M y n →
      ‖endpointRestrictedPair D f χ M x y m n - endpointPair D f M x y m n‖ ≤ exp (-c*M) ∧
      ‖endpointRestrictedPair D f χ M x y m n‖ ≤ 5 ∧
      ((x+y)/2 ∈ Icc (a+η) (a+L) → M/4 ≤ (m+n)/2 →
        ‖endpointRestrictedPair D f χ M x y m n‖ ≤ 5 * exp (-c*M)) := by
  have hL : 0 < L := by linarith
  obtain ⟨c₁,hc₁,h₁⟩ := hraw η hη hη'
  obtain ⟨c₂,hc₂,h₂⟩ := hcut I χ hχ (|a|+L) (η/4) (by positivity) (by positivity)
  let c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),h₁,h₂] with M hM h₁ h₂
  intro x y m n hx hy
  have hclip : ‖endpointRestrictedPair D f χ M x y m n - endpointPair D f M x y m n‖ ≤
      exp (-c*M) := (h₂ x y m n hx.1 hy.1 hx.2.1 hy.2.1 hx.2.2 hy.2.2).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right c₁ c₂)) hM.le))
  have he := (endpoint_triangle (endpointRestrictedPair D f χ M x y m n)
    (endpointPair D f M x y m n)).trans (add_le_add hclip le_rfl)
  obtain ⟨hsmall,hfast⟩ := h₁ x y m n
  refine ⟨hclip,?_,fun hq hp => ?_⟩
  · have ht : exp (-c*M) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    exact he.trans ((add_le_add ht hsmall).trans (by norm_num))
  · have h' : ‖endpointPair D f M x y m n‖ ≤ 4*exp (-c*M) :=
      (hfast hq hp).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left c₁ c₂)) hM.le))
      (by norm_num : (0:ℝ) ≤ 4))
    exact he.trans ((add_le_add (le_refl (exp (-c*M))) h').trans_eq (by ring))

/-- Finite index forces exponential decay of the uncut, displaced
Gaussian pair. Neither the separation nor the compact mixing support
is an extra input. This is the form of the estimate needed for the
finite modulation-window contradiction. -/
theorem endpoint_physical_decay {k : ℕ} {a L : ℝ} (hL : 0 < L)
    (hk : IndexLE (complementRegionForm {z : ℂ | z.re ∈ D ∧ f z.re ≤ z.im}) k)
    (hraw : EndpointInteriorBounds D f a L) (hcut : EndpointCutoffBounds D f) :
    ∃ η Δ c : ℝ, 0 < η ∧ η < L/10 ∧ 0 < Δ ∧ 0 < c ∧
      ∀ᶠ M : ℝ in atTop, ∀ x : ℝ, |x-a| ≤ η/4 → ∀ l : ℝ, |l| ≤ M/4 →
        ‖endpointPair D f M (x+Δ/2) (x-Δ/2) (l+M) (l-M)‖ ≤ 2 * exp (-c*M) := by
  obtain ⟨n,S,η,W,χ,_,hi,hS,_,hη,hη',hgap,hfix,hχ,hW,hm⟩ := endpoint_moving_mixture a hL hk
  obtain ⟨c,hc,hest⟩ := endpoint_combined_estimates hraw hcut hη hη' χ hχ
  have hwin := endpoint_window_geometry hη hη' hgap χ.val hfix
  refine ⟨η,2*(L-η),c/4,hη,hη',by linarith,by positivity,?_⟩
  filter_upwards [hm,hest,endpoint_packet_decay hi (A:=5) (by norm_num) hW hc hS,
    eventually_gt_atTop (0:ℝ)] with M hmix he hp hM
  obtain ⟨v,w,hv,hw,hw',hrep⟩ := hmix
  intro x hx l hl
  rw [show 2*(L-η)/2 = L-η by ring]
  have hs : 0 < √(1/M) := by positivity
  let u (x m : ℝ) := endpointPacket χ (√(1/M)) x m
  let x₁ := x+(L-η)
  let x₂ := x-(L-η)
  obtain ⟨h₁,h₂,h₁x,hmid⟩ := hwin.2 x hx
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  obtain ⟨hl₁,hl₂⟩ := abs_le.mp hl
  have hr (z : ℝ) (hz : |z-a| ≤ L) : |z| ≤ |a|+L := by
    have ht := abs_add_le a (z-a)
    rw [show a+(z-a) = z by ring] at ht
    exact ht.trans (add_le_add le_rfl hz)
  have ha₁ : endpointAdmissible χ (|a|+L) (η/4) M x₁ (l+M) :=
    ⟨hr _ (abs_le.mpr (by unfold x₁; constructor <;> linarith)),
     abs_le.mpr ⟨by linarith,by linarith⟩,h₁⟩
  have ha₂ : endpointAdmissible χ (|a|+L) (η/4) M x₂ (l-M) :=
    ⟨hr _ (abs_le.mpr (by unfold x₂; constructor <;> linarith)),
     abs_le.mpr ⟨by linarith,by linarith⟩,h₂⟩
  have hay (y : ℝ) (hy : y ∈ S) : endpointAdmissible χ (|a|+L) (η/4) M y 0 :=
    ⟨hr _ ((hgap y hy).trans (by linarith)),by rw [abs_zero]; positivity,hwin.1 y hy⟩
  have hbound : ‖endpointRestrictedPair D f χ M x₁ x₂ (l+M) (l-M)‖ ≤ exp (-(c/4)*M) := by
    refine hp v (u x₁ (l+M)) (u x₂ (l-M)) (fun y => u y 0) w hv
      (fun i => (hw i).continuousOn.integrableOn_compact hS) hw'
      (fun p _ i => endpoint_mixed_identity D f χ hχ hS hs (hw i) p (hrep i))
      ((he _ _ _ _ ha₁ ha₁).2.2 ?_ (by linarith))
      (he _ _ _ _ ha₂ ha₂).2.1
      (fun y hy => (he _ _ _ _ ha₁ (hay y hy)).2.2 (hmid y hy) (by linarith))
      (fun y hy => (he _ _ _ _ ha₂ (hay y hy)).2.1)
    rw [show (x₁+x₁)/2 = x₁ by ring]
    exact h₁x
  have hd := (he _ _ _ _ ha₁ ha₂).1
  rw [norm_sub_rev] at hd
  have hle : exp (-c*M) ≤ exp (-(c/4)*M) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hM.le)
  refine (endpoint_triangle _ _).trans ((add_le_add (hd.trans hle) hbound).trans_eq ?_)
  ring

#print axioms endpoint_mixed_identity
#print axioms endpoint_physical_decay
end Wigner.NegativeCorrection
