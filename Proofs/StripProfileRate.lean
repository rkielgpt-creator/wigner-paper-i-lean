module
public import GenericPhysicalBaire
public import OvalRealCriterion
public import OvalExcessConverse
public import Mathlib.Data.EReal.Basic

@[expose] public section

/-! Section 8. The minimum radius, the physical spectral excess, and the
strict lower inequality in (8.1), for arbitrary prescribed scales. -/
noncomputable section
namespace Wigner.Oval.StripProfile
open Real Set Filter Topology Wigner.Fock Wigner.Strip.Chord Wigner.Strip.Interior

variable {s : ℝ} {symm boundary : Prop}

def minRadius (P : StripProfile s symm boundary) : ℝ :=
  sInf (range fun t : ℝ => (P.F t).re)

theorem minRadius_least (P : StripProfile s symm boundary) (hs : 0 < s) :
    IsLeast (range fun t : ℝ => (P.F t).re) P.minRadius := by
  have hc := generic_trace_continuous hs P.holomorphic
  have hp := generic_trace_periodic hs P.periodic
  obtain ⟨x,hx,hm⟩ := (hp.compact_of_continuous two_pi_pos.ne' hc).exists_isMinOn
    (range_nonempty _) continuous_id.continuousOn
  have h : IsLeast (range fun t : ℝ => (P.F t).re) x := ⟨hx,fun _ hy => hm hy⟩
  rwa [minRadius,h.csInf_eq]

theorem minRadius_pos (P : StripProfile s symm boundary) (hs : 0 < s) :
    0 < P.minRadius := by
  obtain ⟨t,ht⟩ := (P.minRadius_least hs).1
  exact ht ▸ (P.polar t).1

theorem minRadius_sub_le (P Q : StripProfile s symm boundary) (hs : 0 < s) :
    P.minRadius - Q.minRadius ≤ dist P Q := by
  obtain ⟨t,ht⟩ := (Q.minRadius_least hs).1
  have hz : |(t:ℂ).im| < s := by simpa using hs
  have h : dist (P.F t) (Q.F t) ≤ dist P Q :=
    BoundedContinuousFunction.dist_coe_le_dist
      (f := P.restriction) (g := Q.restriction) ⟨(t:ℂ),hz⟩
  rw [dist_eq_norm] at h
  rw [← ht]
  exact (sub_le_sub_right ((P.minRadius_least hs).2 (mem_range_self t)) _).trans
    ((Complex.re_le_norm (P.F t - Q.F t)).trans h)

theorem continuous_minRadius (symm boundary : Prop) (hs : 0 < s) :
    Continuous (minRadius (s := s) (symm := symm) (boundary := boundary)) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro P Q
  rw [Real.dist_eq,NNReal.coe_one,one_mul,abs_sub_le_iff]
  exact ⟨P.minRadius_sub_le Q hs, (Q.minRadius_sub_le P hs).trans_eq (dist_comm _ _)⟩

theorem analytic_frontier (P : StripProfile s symm boundary) (hs : 0 < s) :
    RealAnalyticFrontier (radialBody P.F) := by
  obtain ⟨_,_,_,_,hf⟩ := generic_admissible_body hs P.periodic P.holomorphic P.polar
  obtain ⟨hd,hd',_⟩ := generic_trace_smooth hs P.holomorphic
  intro z hz
  rw [← hf] at hz
  obtain ⟨t,rfl⟩ := hz
  have hh := P.holomorphic.analyticOnNhd
    (isOpen_lt Complex.continuous_im.abs continuous_const) t (by simpa using hs)
  have hr : AnalyticAt ℝ (fun u : ℝ => (P.F u).re) t :=
    (Complex.reCLM.analyticAt _).comp ((hh.restrictScalars (𝕜:=ℝ)).comp
      (f:=Complex.ofRealCLM) (Complex.ofRealCLM.analyticAt t))
  refine ⟨fun u => (polarPoint P.F u).re,fun u => (polarPoint P.F u).im,t,?_,?_,
    Complex.re_add_im _,?_,(polarPoint_regular (f:=P.F) hd hd' P.polar t).2.ne'⟩
  · simpa [polarPoint,circleMap_zero_re] using hr.fun_mul (analyticAt_cos (x := t))
  · simpa [polarPoint,circleMap_zero_im] using hr.fun_mul (analyticAt_sin (x := t))
  · apply Eventually.of_forall
    intro u
    rw [coordinate,Complex.re_add_im,← hf]
    exact mem_range_self _

def excess (P : StripProfile s symm boundary) (hs : 0 < s) (R : ℝ) : ℝ :=
  localizationExcess (h:=1) zero_lt_one
    ((generic_admissible_body hs P.periodic P.holomorphic P.polar).1.smul R)

theorem excess_le_iff (P : StripProfile s symm boundary) (hs : 0 < s) (R E : ℝ) :
    P.excess hs R ≤ E ↔ 0 ≤ E ∧ ∀ f, P.mass R f ≤ (1 + E) * ‖f‖^2 :=
  localizationExcess_le_iff zero_lt_one _

theorem excess_nonneg (P : StripProfile s symm boundary) (hs : 0 < s) (R : ℝ) :
    0 ≤ P.excess hs R := ((P.excess_le_iff hs R _).mp le_rfl).1

theorem excess_pos_iff (P : StripProfile s symm boundary) (hs : 0 < s) (R : ℝ) :
    0 < P.excess hs R ↔ ∃ f, ‖f‖ = 1 ∧ 1 < P.mass R f := by
  refine ⟨generic_positive_excess_unit_wave _, ?_⟩
  rintro ⟨f,hf,h⟩
  by_contra! h'
  have hle := ((P.excess_le_iff hs R 0).mp h').2 f
  exact h.not_ge (by simpa [hf] using hle)

theorem exponential (P : StripProfile s symm boundary) (hs : 0 < s) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ᶠ R : ℝ in atTop, P.excess hs R ≤ A * exp (-c*R^2) := by
  obtain ⟨hk,hc,hi,_⟩ := generic_admissible_body hs P.periodic P.holomorphic P.polar
  obtain ⟨A,c,hA,hc',h⟩ :=
    real_analytic_oval_dilates hk hc.convex ⟨0,hi⟩ (P.analytic_frontier hs)
  exact ⟨A,c,hA,hc',h.mono fun _ hR => hR.2.2⟩

/-- The value at zero excess is positive infinity, even for a vanishing denominator. -/
def decay (P : StripProfile s symm boundary) (hs : 0 < s) (R : ℝ) : EReal :=
  if P.excess hs R = 0 then ⊤ else ((-log (P.excess hs R) / (P.minRadius^2 * R^2) : ℝ) : EReal)

def lowerRate (P : StripProfile s symm boundary) (hs : 0 < s) (D : Set ℝ) : EReal :=
  liminf (P.decay hs) (atTop ⊓ 𝓟 D)

theorem lowerRate_pos (P : StripProfile s symm boundary) (hs : 0 < s) (D : Set ℝ) :
    0 < P.lowerRate hs D := by
  obtain ⟨A,c,hA,hc,h⟩ := P.exponential hs
  have hm := P.minRadius_pos hs
  have ht : Tendsto (fun R : ℝ => c / 2 * R^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop (half_pos hc)
  refine lt_of_lt_of_le (EReal.coe_pos.mpr (show 0 < c / 2 / P.minRadius^2 by positivity)) ?_
  rw [lowerRate,liminf_eq]
  apply le_sSup
  change ∀ᶠ R : ℝ in (atTop ⊓ 𝓟 D), (↑(c / 2 / P.minRadius^2 : ℝ) : EReal) ≤ P.decay hs R
  apply Eventually.filter_mono inf_le_left
  filter_upwards [h, ht.eventually (eventually_ge_atTop (log A)), eventually_gt_atTop 0]
    with R hR hlog hpos
  rw [decay]
  split
  · exact le_top
  · next he =>
      have hp := lt_of_le_of_ne (P.excess_nonneg hs R) (Ne.symm he)
      have hle := log_le_log hp hR
      rw [log_mul hA.ne' (exp_pos _).ne',log_exp] at hle
      rw [EReal.coe_le_coe_iff,le_div_iff₀ (by positivity),← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero _ hm.ne')]
      linarith

#print axioms analytic_frontier
#print axioms continuous_minRadius
#print axioms lowerRate_pos
end Wigner.Oval.StripProfile
