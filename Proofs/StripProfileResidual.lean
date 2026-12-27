module
public import StripProfileRate
public import StripProfileDensity
public import Mathlib.Topology.LocallyClosed

@[expose] public section

/-! Section 8. Constant traces are closed and nowhere dense. -/
noncomputable section
namespace Wigner.Oval.StripProfile
open Real Set Filter Topology

variable {s : ℝ} {symm boundary : Prop}

def Varies (P : StripProfile s symm boundary) : Prop :=
  ∃ t : ℝ, (P.F t).re ≠ (P.F 0).re

theorem isOpen_varies (symm boundary : Prop) (hs : 0 < s) :
    IsOpen {P : StripProfile s symm boundary | P.Varies} := by
  have hc : Continuous (restriction (s := s) (symm := symm) (boundary := boundary)) :=
    continuous_induced_dom
  have he (t : ℝ) : Continuous (fun P : StripProfile s symm boundary => (P.F t).re) :=
    Complex.continuous_re.comp (hc.eval (continuous_const
      (y := (⟨(t:ℂ),by simpa using hs⟩ : {z : ℂ // |z.im| < s}))))
  apply isOpen_iff_forall_mem_open.mpr
  rintro P ⟨t,ht⟩
  refine ⟨{Q | (Q.F t).re ≠ (Q.F 0).re},fun _ h => ⟨t,h⟩,?_,ht⟩
  have heq := (isClosed_eq (he t) (he 0)).isOpen_compl
  simp only [Complex.ofReal_zero] at heq
  exact heq

theorem dense_varies (symm boundary : Prop) (hs : 0 < s) (hs' : s ≤ log 2 / 2) :
    Dense {P : StripProfile s symm boundary | P.Varies} := by
  apply Metric.dense_iff.mpr
  intro P ε hε
  by_cases hP : P.Varies
  · exact ⟨P,by simpa using hε,hP⟩
  have h : GenericStripAdmissible s P.F :=
    ⟨P.bounded,P.periodic,P.holomorphic,P.real_on_real,P.polar⟩
  obtain ⟨c,hc,he⟩ := h.eventual_perturbations hs hs'
  obtain ⟨j,hj⟩ := eventually_atTop.mp
    ((he.and (generic_eventual_signed_close P.F (half_pos hε))).and (eventually_gt_atTop 0))
  let k := j+j
  obtain ⟨⟨hp,hb⟩,hk⟩ := hj k (Nat.le_add_right j j)
  let a := genericAmplitude k
  have ha : 0 < a := by unfold a genericAmplitude; positivity
  have haa : |a| ≤ genericAmplitude k := (abs_of_pos ha).le
  have hG := (hp a haa).2
  let Q : StripProfile s symm boundary :=
    ⟨_,hG.bounded,hG.periodic,hG.holomorphic,hG.real_on_real,hG.polar,
      fun h t => generic_perturbation_half_period (F:=P.F) (k:=k) ⟨j,rfl⟩ a t (P.half h t),
      fun h => generic_perturbation_continuousOn (P.extend h) k a⟩
  refine ⟨Q, ?_, π / (k : ℝ), ?_⟩
  · change dist Q.restriction P.restriction < ε
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply (BoundedContinuousFunction.dist_le (half_pos hε).le).mpr
    intro z
    rw [dist_eq_norm]
    exact (hb a haa z (z.property.le.trans hs')).le
  · have hk' : (k:ℝ) ≠ 0 := by positivity
    have ht : (P.F (↑(π / (k:ℝ)))).re = (P.F 0).re :=
      Classical.byContradiction fun hne => hP ⟨π / (k:ℝ),hne⟩
    change (genericPerturbation P.F k a ↑(π / (k:ℝ))).re ≠
      (genericPerturbation P.F k a ↑(0:ℝ)).re
    rw [generic_perturbation_real,generic_perturbation_real,
      mul_div_cancel₀ _ hk',cos_pi,mul_zero,cos_zero,Complex.add_re,
      Complex.add_re,Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_zero,ht]
    linarith

#print axioms isOpen_varies
#print axioms dense_varies

/-! Category argument in Theorem 8.2. The exceptional set is removed globally
using the boundaries of the open violations at rational rates. Only the local
strict perturbation estimate is an input. -/
open Wigner.Fock

def beats (P : StripProfile s symm boundary) (hs : 0 < s) (a R : ℝ) : Prop :=
  exp (-a * P.minRadius ^ 2 * R ^ 2) < P.excess hs R

theorem beats_iff (P : StripProfile s symm boundary) (hs : 0 < s) (a R : ℝ) :
    P.beats hs a R ↔ ∃ f : WaveSpace,
      (1 + exp (-a * P.minRadius ^ 2 * R ^ 2)) * ‖f‖^2 < P.mass R f := by
  rw [beats,← not_le,P.excess_le_iff,and_iff_right (exp_pos _).le]
  simp only [not_forall, not_le]

theorem beats.mono {P : StripProfile s symm boundary} {hs : 0 < s} {a b R : ℝ}
    (h : P.beats hs a R) (hab : a ≤ b) : P.beats hs b R := by
  exact lt_of_le_of_lt (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg hab) (sq_nonneg _)) (sq_nonneg _))) h

theorem beats.decay_lt {P : StripProfile s symm boundary} {hs : 0 < s} {a R : ℝ}
    (h : P.beats hs a R) (hR : 0 < R) : P.decay hs R < (a : EReal) := by
  have hm := P.minRadius_pos hs
  unfold beats at h
  have hp := (exp_pos _).trans h
  have hg := log_lt_log (exp_pos _) h
  rw [log_exp] at hg
  rw [decay,ite_eq_right hp.ne',EReal.coe_lt_coe_iff,div_lt_iff₀ (by positivity)]
  linarith

def lateAt (symm boundary : Prop) (hs : 0 < s) (D : Set ℝ) (a : ℝ) (n : ℕ) :
    Set (StripProfile s symm boundary) := {P | ∃ R ∈ D, (n : ℝ) < R ∧ P.beats hs a R}

theorem lateAt_open (symm boundary : Prop) (hs : 0 < s) (D : Set ℝ) (a : ℝ) (n : ℕ) :
    IsOpen (lateAt symm boundary hs D a n) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro P ⟨R,hD,hR,hP⟩
  obtain ⟨f,hf⟩ := (P.beats_iff hs a R).mp hP
  have hm := continuous_minRadius symm boundary hs
  refine ⟨{Q | (1 + exp (-a * Q.minRadius ^ 2 * R ^ 2)) * ‖f‖^2 < Q.mass R f},
    fun Q hQ => ⟨R,hD,hR,(Q.beats_iff hs a R).mpr ⟨f,hQ⟩⟩,?_,hf⟩
  apply isOpen_lt _ (continuous_mass (polar_formula hs) hs R
    ((Nat.cast_nonneg _).trans_lt hR) f)
  fun_prop

/-- It suffices to find arbitrarily close perturbations at a fixed improved
rate for each nonconstant trace. No uniformity across profiles is required. -/
def LocalRateGain (symm boundary : Prop) (hs : 0 < s) (D : Set ℝ) (b : ℝ) : Prop :=
  ∀ P : StripProfile s symm boundary, P.Varies → ∃ a : ℝ, a < b ∧
    ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ Q, dist P Q < ε ∧
      ∃ R ∈ D, (n:ℝ) < R ∧ Q.beats hs a R

theorem residual_rate_of_gain (symm boundary : Prop) (hs : 0 < s) (hs' : s ≤ log 2 / 2)
    (D : Set ℝ) (b : ℝ) (gain : LocalRateGain symm boundary hs D b) :
    {P : StripProfile s symm boundary | 0 < P.lowerRate hs D ∧ P.lowerRate hs D < (b : EReal)}
      ∈ residual (StripProfile s symm boundary) := by
  let U := fun (q : ℚ) n => lateAt symm boundary hs D (q:ℝ) n
  have hU : (⋂ q : ℚ, ⋂ n : ℕ, coborder (U q n)) ∈ residual (StripProfile s symm boundary) := by
    apply countable_iInter_mem.mpr
    intro q
    apply countable_iInter_mem.mpr
    intro n
    refine residual_of_dense_open ?_ dense_coborder
    rw [coborder_eq_union_closure_compl]
    exact (lateAt_open symm boundary hs D q n).union isClosed_closure.isOpen_compl
  have hv := residual_of_dense_open (isOpen_varies symm boundary hs)
    (dense_varies symm boundary hs hs')
  refine mem_of_superset (inter_mem hv hU) ?_
  rintro P ⟨hP,hmem⟩
  obtain ⟨a,ha,hgain⟩ := gain P hP
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ha
  have hlate (n : ℕ) : P ∈ U q n := by
    have hcl : P ∈ closure (U q n) := by
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨Q,hQ,R,hD,hR,hb⟩ := hgain n ε hε
      exact ⟨Q,⟨R,hD,hR,hb.mono hq.le⟩,hQ⟩
    have hc := mem_iInter.mp (mem_iInter.mp hmem q) n
    rw [coborder_eq_union_closure_compl] at hc
    rcases hc with hm | hn
    · exact hm
    · exact (hn hcl).elim
  refine ⟨P.lowerRate_pos hs D,lt_of_le_of_lt ?_ (EReal.coe_lt_coe_iff.mpr hq')⟩
  apply liminf_le_of_frequently_le'
  rw [frequently_inf_principal,frequently_atTop]
  intro N
  obtain ⟨n,hn⟩ := exists_nat_gt N
  obtain ⟨R,hD,hR,hb⟩ := hlate n
  exact ⟨R,(hn.trans hR).le,hD,(hb.decay_lt ((Nat.cast_nonneg _).trans_lt hR)).le⟩

/-- The missing analytic input is the physical perturbation estimate
for each nonconstant profile at all sufficiently large real dilations. -/
def PerturbationGain (symm boundary : Prop) (hs : 0 < s) : Prop :=
  ∀ P : StripProfile s symm boundary, P.Varies → ∃ c : ℝ, 0 < c ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∃ Q, dist P Q < ε ∧
      Q.beats hs (2 * (1 - exp (-2 * s)) - c) R

theorem prescribed_rate_of_perturbation (symm boundary : Prop)
    (hs : 0 < s) (hs' : s ≤ log 2 / 2) (D : Set ℝ) (hD : ¬ BddAbove D)
    (h : PerturbationGain symm boundary hs) :
    {P : StripProfile s symm boundary | 0 < P.lowerRate hs D ∧
      P.lowerRate hs D < ((2 * (1 - exp (-2 * s)) : ℝ) : EReal)}
      ∈ residual (StripProfile s symm boundary) := by
  apply residual_rate_of_gain symm boundary hs hs' D
  intro P hP
  obtain ⟨c,hc,hpert⟩ := h P hP
  refine ⟨_,sub_lt_self _ hc,?_⟩
  intro n ε hε
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((hpert ε hε).and (eventually_gt_atTop (n:ℝ)))
  have hex : ∃ R ∈ D, M < R := by
    by_contra! hno
    exact hD ⟨M, fun _ hy => hno _ hy⟩
  obtain ⟨R,hRD,hR⟩ := hex
  obtain ⟨⟨Q,hQ,hb⟩,hn⟩ := hM R hR.le
  exact ⟨Q,hQ,R,hRD,hn,hb⟩

#print axioms prescribed_rate_of_perturbation
#print axioms lateAt_open
#print axioms residual_rate_of_gain

/-! The final sharpness comparison in Section 8. The local upper estimate of
Theorem 5.6 is a separate input. -/
/-- The constant unit profile belongs to all four admissible spaces. -/
def unitProfile (s : ℝ) (symm boundary : Prop) : StripProfile s symm boundary where
  F := fun _ => 1
  bounded := ⟨1,fun _ _ => by simp⟩
  periodic := fun _ _ => rfl
  holomorphic := differentiableOn_const _
  real_on_real := fun _ => rfl
  polar := by intro r t; simp [r]
  half := fun _ _ => rfl
  extend := fun _ => continuousOn_const

theorem minRadius_unit (s : ℝ) (symm boundary : Prop) :
    (unitProfile s symm boundary).minRadius = 1 := by
  simp [minRadius,unitProfile]

/-- Any rate strictly below the exponential bound survives normalization,
irrespective of the constant multiplier and the prescribed scales. -/
theorem lowerRate_ge_of_exponential (P : StripProfile s symm boundary)
    (hs : 0 < s) (D : Set ℝ) {A c a : ℝ} (hA : 0 < A)
    (hac : a * P.minRadius ^ 2 < c)
    (h : ∀ᶠ R : ℝ in atTop, P.excess hs R ≤ A * exp (-c*R^2)) :
    (a : EReal) ≤ P.lowerRate hs D := by
  have hm := P.minRadius_pos hs
  have ht : Tendsto (fun R : ℝ => (c - a * P.minRadius ^ 2) * R^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop (sub_pos.mpr hac)
  rw [lowerRate,liminf_eq]
  apply le_sSup
  change ∀ᶠ R : ℝ in (atTop ⊓ 𝓟 D), (a : EReal) ≤ P.decay hs R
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
      rw [EReal.coe_le_coe_iff,le_div_iff₀ (by positivity)]
      linarith

/-- A residual upper bound cannot be smaller than a rate available on
a whole neighbourhood of the unit disk. -/
theorem residual_bound_ge_uniform (symm boundary : Prop) (hs : 0 < s)
    (D : Set ℝ) {b c : ℝ}
    (hres : {P : StripProfile s symm boundary | P.lowerRate hs D ≤ (b:EReal)}
      ∈ residual (StripProfile s symm boundary))
    (hnear : ∀ᶠ P : StripProfile s symm boundary in 𝓝 (unitProfile s symm boundary),
      ∃ A : ℝ, 0 < A ∧ ∀ᶠ R : ℝ in atTop, P.excess hs R ≤ A * exp (-c * R^2)) :
    c ≤ b := by
  by_contra! h
  obtain ⟨a,hba,hac⟩ := exists_between h
  let _ := baire symm boundary hs
  have hc : Continuous (fun P : StripProfile s symm boundary => a * P.minRadius ^ 2) :=
    continuous_const.mul ((continuous_minRadius symm boundary hs).pow 2)
  have hsmall : ∀ᶠ P : StripProfile s symm boundary in 𝓝 (unitProfile s symm boundary),
      a * P.minRadius ^ 2 < c :=
    hc.continuousAt.eventually (gt_mem_nhds (by simpa [minRadius_unit] using hac))
  have hd := mem_closure_iff_frequently.mp
    ((dense_of_mem_residual hres) (unitProfile s symm boundary))
  obtain ⟨P,hresP,⟨A,hA,hP⟩,hb⟩ := (hd.and_eventually (hnear.and hsmall)).exists
  exact (EReal.coe_lt_coe_iff.mpr hba).not_ge
    ((P.lowerRate_ge_of_exponential hs D hA hb hP).trans hresP)

#print axioms residual_bound_ge_uniform
end Wigner.Oval.StripProfile
