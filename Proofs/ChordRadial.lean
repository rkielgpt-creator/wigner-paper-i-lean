module
public import ChordAnnulus
public import ChordPeriodic
public import ChordCauchy
public import ChordProduct

@[expose] public section

/-!
# From the periodic radius to the analytic chord factor

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's strip.tex at 4a7e60ef, lines 68-107 and 115-120. The direction
strip below is open and can contain any narrower closed strip.
-/
open Set Metric
noncomputable section
namespace Wigner.Strip.Chord

def polarX (f : ℂ → ℂ) (t w : ℂ) := polarLift f t w * diskX w
def polarY (f : ℂ → ℂ) (t w : ℂ) := polarLift f t w * diskY w

/-- Control both coordinates and their derivatives on the closed annulus. -/
theorem radial_coordinates {σ η s : ℝ} (hs : σ + η < s) :
    let U := {t : ℂ | |t.im| < σ}
    let A := {w : ℂ | Real.exp (-η) ≤ ‖w‖ ∧ ‖w‖ ≤ Real.exp η}
    ∃ M : ℝ, 0 < M ∧ ∀ {ε : ℝ} {f : ℂ → ℂ}, 0 ≤ ε →
      Function.Periodic f (2 * Real.pi) →
      AnalyticOnNhd ℂ f {z : ℂ | |z.im| < s} →
      (∀ z : ℂ, |z.im| < s → ‖f z - 1‖ ≤ ε) →
      AnalyticOnNhd ℂ (Function.uncurry (polarX f)) (U ×ˢ A) ∧
      AnalyticOnNhd ℂ (Function.uncurry (polarY f)) (U ×ˢ A) ∧
      ∀ t ∈ U, ∀ w ∈ A,
        ‖polarX f t w - diskX w‖ ≤ M*ε ∧ ‖polarY f t w - diskY w‖ ≤ M*ε ∧
        ‖deriv (polarX f t) w - deriv diskX w‖ ≤ M*ε ∧
        ‖deriv (polarY f t) w - deriv diskY w‖ ≤ M*ε := by
  intro U A
  let d := (s - (σ + η)) / 2
  have hd : 0 < d := by unfold d; linarith
  have hgap : σ + η + d < s := by unfold d; linarith
  have hr := Real.exp_pos (-η)
  obtain ⟨M,hM,hprod⟩ := diskError_mul (R := Real.exp η) hr
    (show 0 < 1 / d / Real.exp (-η) by positivity)
  refine ⟨M,hM,?_⟩
  intro ε f hε hp hf he
  have hn {w : ℂ} (hw : w ∈ A) : w ≠ 0 := norm_pos_iff.mp (hr.trans_le hw.1)
  have hm {t w : ℂ} (ht : t ∈ U) (hw : w ∈ A) :=
    log_shift_margin (t := t) (w := w) ht hw.1 hw.2 hgap
  have hz {t w : ℂ} (ht : t ∈ U) (hw : w ∈ A) :
      |(t - Complex.I * Complex.log w).im| < s :=
    (lt_add_of_pos_right _ hd).trans (hm ht hw)
  have ha : AnalyticOnNhd ℂ (Function.uncurry (polarLift f)) (U ×ˢ A) :=
    fun _ h => analyticAt_polarLift hp hf (hn h.2) (hz h.1 h.2)
  obtain ⟨hx,hy⟩ := disk_analytic_annulus (R := Real.exp η) hr
  refine ⟨fun p h => (ha p h).fun_mul ((hx _ h.2).fun_comp analyticAt_snd),
    fun p h => (ha p h).fun_mul ((hy _ h.2).fun_comp analyticAt_snd), ?_⟩
  intro t ht
  apply hprod (F := polarLift f t) hε
  intro w hw
  refine ⟨(ha.curry_right (x := t)) w ⟨ht,hw⟩, he _ (hz ht hw), ?_⟩
  rw [deriv_polarLift hp hf (hn hw) (hz ht hw), norm_mul, norm_div, norm_neg,
    Complex.norm_I]
  calc
    _ ≤ ε / d * (1 / Real.exp (-η)) :=
      mul_le_mul (strip_deriv_le hf he hd (hm ht hw)) (one_div_le_one_div_of_le hr hw.1)
        (by positivity) (by positivity)
    _ = _ := by ring

/-- Uniform analytic factorization of the contour discriminant, including
at the two moving zeros. No ordering of the roots is needed. -/
theorem radial_chord_family {σ η s : ℝ} (hη : 0 < η) (hs : σ + η < s) :
    let U := {t : ℂ | |t.im| < σ}
    let D := fun f t => chordD (Real.exp (-η)) (Real.exp η) (polarX f t) (polarY f t)
    ∃ (V : Set ℂ) (K C ε₀ : ℝ), IsOpen V ∧ Bornology.IsBounded V ∧
      Complex.ofReal '' Icc (-1) 1 ⊆ V ∧ 0 < K ∧ 0 < C ∧ 0 < ε₀ ∧
      ∀ {ε : ℝ} {f : ℂ → ℂ}, 0 ≤ ε → ε < ε₀ →
      Function.Periodic f (2 * Real.pi) →
      AnalyticOnNhd ℂ f {z : ℂ | |z.im| < s} →
      (∀ z : ℂ, |z.im| < s → ‖f z - 1‖ ≤ ε) →
      ∃ a b : ℂ → ℂ, AnalyticOnNhd ℂ a U ∧ AnalyticOnNhd ℂ b U ∧
        AnalyticOnNhd ℂ (fun p : ℂ × ℂ =>
          factor (D f p.1) (a p.1) (b p.1) p.2) (U ×ˢ V) ∧
        ∀ t ∈ U, a t ∈ V ∧ b t ∈ V ∧ a t ≠ b t ∧
          ‖a t + 1‖ ≤ K * ε ∧ ‖b t - 1‖ ≤ K * ε ∧
          Continuation (D f t) (a t) (b t) V (C * ε) := by
  intro U D
  have hr := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hη)
  have hR := Real.one_lt_exp_iff.mpr hη
  obtain ⟨V,K,C,e,ho,hb,hi,hK,hC,he,hfam⟩ :=
    annular_chord_family (Real.exp_pos _) hr hR
  obtain ⟨M,hM,hcoord⟩ := radial_coordinates hs
  refine ⟨V,K*M,C*M,e/M,ho,hb,hi,by positivity,by positivity,by positivity,?_⟩
  intro ε f hε hsmall hp hf herr
  have hU : IsOpen U := isOpen_lt Complex.continuous_im.abs continuous_const
  have hsub : rims (Real.exp (-η)) (Real.exp η) ⊆
      {w : ℂ | Real.exp (-η) ≤ ‖w‖ ∧ ‖w‖ ≤ Real.exp η} := by
    intro w hw
    simp only [rims, mem_union, mem_sphere, dist_zero_right] at hw
    rcases hw with hw | hw <;> exact ⟨by linarith, by linarith⟩
  obtain ⟨hx,hy,hest⟩ := hcoord hε hp hf herr
  have hme : M * ε < e := by rw [mul_comm]; exact (lt_div_iff₀ hM).mp hsmall
  simp only [mul_assoc]
  apply hfam hU hme (X := polarX f) (Y := polarY f)
    (hx.mono (fun _ h => ⟨h.1,hsub h.2⟩)) (hy.mono (fun _ h => ⟨h.1,hsub h.2⟩))
  intro t ht w hw
  obtain ⟨ex,ey,ed,_⟩ := hest t ht w (hsub hw)
  exact ⟨ex,ey,ed⟩

#print axioms radial_coordinates
#print axioms radial_chord_family
end Wigner.Strip.Chord
