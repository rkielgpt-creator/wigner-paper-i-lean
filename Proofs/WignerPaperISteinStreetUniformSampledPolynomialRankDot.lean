module

public import WignerPaperISteinStreetSampledOrbitCompactRankDot
public import WignerPaperISteinStreetFiniteSampleTaylorDot
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Basic

@[expose] public section
noncomputable section
open Set
open scoped BigOperators

namespace Wigner.SupplementPV.AnalyticWordControlDot

/-- A selected maximal frame need not select the same literal words
for every scale. A finite original certificate family is enough: each
coordinate may use whichever word actually gives that coordinate at
the parameter in question. This finite choice remains closed. -/
theorem bounded_sampled_finite_polynomial_gram_uniform_dot
    {d : ℕ} {I J S T Q : Type*} [Fintype S] [Fintype T] [Finite Q]
    (WA : I → S → ℝ) (WV : J → T → ℝ)
    (P : Q → OrbitVectorPolynomialDot I J (Fin d → ℝ))
    (K : Set (SampledOrbitDataDot d S T)) (R : ℝ)
    (hBound : ∀ p ∈ K, ‖p‖ ≤ R)
    {e : ℝ} (he : 0 ≤ e) (hSmall : (d:ℝ)*e < 1)
    (hClose : ∀ p ∈ K, ∀ j : Fin d, ∃ q : Q,
      ‖(P q).eval (sampledEstimatedDataDot WA WV p) -
        (Pi.single j (1:ℝ) : Fin d → ℝ)‖ ≤ e) :
    ∃ c : ℝ, 0 < c ∧ ∀ p ∈ K, c ≤ sampledOrbitGramDetDot p := by
  classical
  let G : Set (SampledOrbitDataDot d S T) := {p | ∀ j : Fin d, ∃ q : Q,
    ‖(P q).eval (sampledEstimatedDataDot WA WV p) -
      (Pi.single j (1:ℝ) : Fin d → ℝ)‖ ≤ e}
  have hG : IsClosed G := by
    have hEq : G = ⋂ j : Fin d, ⋃ q : Q, {p : SampledOrbitDataDot d S T |
        ‖(P q).eval (sampledEstimatedDataDot WA WV p) -
          (Pi.single j (1:ℝ) : Fin d → ℝ)‖ ≤ e} := by
      ext p
      simp [G]
    rw [hEq]
    apply isClosed_iInter
    intro j
    apply isClosed_iUnion_of_finite
    intro q
    exact isClosed_le (((P q).continuous_eval.comp
      (sampled_estimated_data_continuous_dot WA WV)).sub continuous_const).norm continuous_const
  let L := Metric.closedBall (0 : SampledOrbitDataDot d S T) R ∩ G
  have hL : IsCompact L := (isCompact_closedBall _ _).inter_right hG
  have hKL : K ⊆ L := by
    intro p hp
    refine ⟨?_,hClose p hp⟩
    simpa only [Metric.mem_closedBall,dist_zero_right] using hBound p hp
  have hPos : ∀ p ∈ L, 0 < sampledOrbitGramDetDot p := by
    intro p hp
    have hs : ∀ j : Fin d, ∃ q : Q, ‖(P q).eval (sampledEstimatedDataDot WA WV p) -
        (Pi.single j (1:ℝ) : Fin d → ℝ)‖ ≤ e := hp.2
    choose q hq using hs
    exact sampled_polynomial_gram_pos_dot WA WV p (fun j => P (q j)) he hSmall hq
  obtain ⟨c,hc,hLower⟩ := hL.exists_forall_le'
    sampled_orbit_gram_continuous_dot.continuousOn hPos
  exact ⟨c,hc,fun p hp => hLower p (hKL hp)⟩

abbrev AxisSampleIndexDot (A : Type*) (N : ℕ) := A × Fin (N+1)

def axisSampleWeightsDot {A : Type*} [DecidableEq A] {N : ℕ} (h : ℝ)
    (i j : AxisSampleIndexDot A N) : ℝ :=
  if i.1 = j.1 then (h^i.2.val)⁻¹ * finiteSampleWeightsDot N i.2 j.2 else 0

/-- Block-diagonal weights apply the actual inverse Vandermonde formula
separately to each original axis. No samples from another axis enter
the estimate. -/
theorem axis_sample_coefficient_combination_dot {A F : Type*} [DecidableEq A] [Fintype A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {N : ℕ}
    (f : A → ℝ → F) (h : ℝ) (i : AxisSampleIndexDot A N) :
    (∑ j : AxisSampleIndexDot A N, axisSampleWeightsDot h i j •
      f j.1 (h*(j.2.val:ℝ))) = finiteSampleCoefficientDot (f i.1) h i.2 := by
  classical
  rw [Fintype.sum_prod_type,finite_sample_coefficient_linear_combination_dot]
  rw [Finset.sum_eq_single i.1]
  · apply Finset.sum_congr rfl
    intro k _
    simp [axisSampleWeightsDot]
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro k _
    simp [axisSampleWeightsDot,Ne.symm ha]
  · simp

def actualAxisSampleArrayDot {d : ℕ} {A : Type*} {N : ℕ}
    (a : A → ℝ → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (v : A → ℝ → Fin d → ℝ) (h : ℝ) :
    SampledOrbitDataDot d (AxisSampleIndexDot A N) (AxisSampleIndexDot A N) :=
  (fun j => a j.1 (h*(j.2.val:ℝ)),fun j => v j.1 (h*(j.2.val:ℝ)))

def actualAxisCoefficientArrayDot {d : ℕ} {A : Type*} {N : ℕ}
    (a : A → ℕ → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (v : A → ℕ → Fin d → ℝ) :
    SampledOrbitDataDot d (AxisSampleIndexDot A N) (AxisSampleIndexDot A N) :=
  (fun j => a j.1 j.2.val,fun j => v j.1 j.2.val)

theorem common_actual_finite_sample_step_dot (N : ℕ) {r C e : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C) (he : 0 < e) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ h*((N+1 : ℕ):ℝ) ≤ r ∧
      C*finiteSampleCoefficientBoundDot N*h ≤ e := by
  let D : ℝ := ((N+1 : ℕ):ℝ)
  let B : ℝ := C*finiteSampleCoefficientBoundDot N
  have hD : 0 < D := by dsimp [D]; positivity
  have hB : 0 ≤ B := mul_nonneg hC (finite_sample_coefficient_bound_nonneg_dot N)
  have hB1 : 0 < 1+B := by linarith
  let h := min 1 (min (r/D) (e/(1+B)))
  have hh : 0 < h := lt_min zero_lt_one (lt_min (div_pos hr hD) (div_pos he hB1))
  have hh1 : h ≤ 1 := min_le_left _ _
  have hhr : h*D ≤ r := (le_div_iff₀ hD).mp
    (le_trans (min_le_right _ _) (min_le_left _ _))
  have hhe : h ≤ e/(1+B) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hBe : B*h ≤ e := by
    have hmul := (le_div_iff₀ hB1).mp hhe
    nlinarith only [hmul,hh.le]
  exact ⟨h,hh,hh1,hhr,hBe⟩

/-- Uniform finite-sample rank: the input is the *actual* uniform true
Taylor remainder for the original operator and vector fields. A fixed
finite family of continuous polynomial certificates exactly recovers
each selected coordinate on true coefficients. One positive sample
mesh h and one positive rectangular Gram lower bound work uniformly
over the entire parameter family. -/
theorem actual_finite_sample_polynomial_rank_uniform_dot
    {d N : ℕ} {A Q P : Type*} [Fintype A] [DecidableEq A] [Fintype Q]
    (K : Set P)
    (a : P → A → ℝ → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (v : P → A → ℝ → Fin d → ℝ)
    (ac : P → A → ℕ → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (vc : P → A → ℕ → Fin d → ℝ)
    (cert : Q → OrbitVectorPolynomialDot (AxisSampleIndexDot A N)
      (AxisSampleIndexDot A N) (Fin d → ℝ))
    {r C R B e : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (he : 0 < e) (hSmall : (d:ℝ)*e < 1)
    (hCoeff : ∀ p ∈ K, ‖actualAxisCoefficientArrayDot (N:=N) (ac p) (vc p)‖ ≤ R)
    (hField : ∀ p ∈ K, ∀ i : A, ∀ t : ℝ, |t| ≤ r →
      ‖a p i t‖ ≤ B ∧ ‖v p i t‖ ≤ B)
    (hRemA : ∀ p ∈ K, ∀ i : A, ∀ t : ℝ, |t| ≤ r →
      ‖a p i t - finiteTaylorPolynomialDot (fun n : Fin (N+1) => ac p i n.val) t‖ ≤ C*|t|^(N+1))
    (hRemV : ∀ p ∈ K, ∀ i : A, ∀ t : ℝ, |t| ≤ r →
      ‖v p i t - finiteTaylorPolynomialDot (fun n : Fin (N+1) => vc p i n.val) t‖ ≤ C*|t|^(N+1))
    (hExact : ∀ p ∈ K, ∀ j : Fin d, ∃ q : Q, (cert q).eval
      (actualAxisCoefficientArrayDot (N:=N) (ac p) (vc p)) =
        (Pi.single j (1:ℝ) : Fin d → ℝ)) :
    ∃ h c : ℝ, 0 < h ∧ h ≤ 1 ∧ h*((N+1 : ℕ):ℝ) ≤ r ∧ 0 < c ∧
      ∀ p ∈ K, c ≤ sampledOrbitGramDetDot (actualAxisSampleArrayDot (N:=N) (a p) (v p) h) := by
  classical
  let D := SampledOrbitDataDot d (AxisSampleIndexDot A N) (AxisSampleIndexDot A N)
  let F (z : D) : Q → Fin d → ℝ := fun q => (cert q).eval z
  have hF : Continuous F := continuous_pi fun q => (cert q).continuous_eval
  let L : Set D := Metric.closedBall 0 (R+1)
  have hL : IsCompact L := isCompact_closedBall _ _
  have hU := hL.uniformContinuousOn_of_continuous hF.continuousOn
  obtain ⟨δ,hδ,hδU⟩ := (Metric.uniformContinuousOn_iff_le.mp hU) e he
  let ε := min 1 δ
  have hε : 0 < ε := lt_min zero_lt_one hδ
  have hεδ : ε ≤ δ := min_le_right _ _
  have hε1 : ε ≤ 1 := min_le_left _ _
  obtain ⟨h,hh,hh1,hhr,hError⟩ := common_actual_finite_sample_step_dot N hr hC hε
  let S (p : P) : D := actualAxisSampleArrayDot (N:=N) (a p) (v p) h
  let T (p : P) : D := actualAxisCoefficientArrayDot (N:=N) (ac p) (vc p)
  let W : AxisSampleIndexDot A N → AxisSampleIndexDot A N → ℝ := axisSampleWeightsDot h
  let E (p : P) : D := sampledEstimatedDataDot W W (S p)
  have hDist (p : P) (hp : p ∈ K) : ‖E p-T p‖ ≤ ε := by
    rw [Prod.norm_def,max_le_iff]
    constructor
    · apply (pi_norm_le_iff_of_nonneg hε.le).mpr
      intro i
      change ‖(∑ j : AxisSampleIndexDot A N, axisSampleWeightsDot h i j •
        a p j.1 (h*(j.2.val:ℝ))) - ac p i.1 i.2.val‖ ≤ ε
      rw [axis_sample_coefficient_combination_dot (a p) h i]
      exact (finite_sample_coefficient_error_dot (a p i.1)
        (fun n : Fin (N+1) => ac p i.1 n.val) hC hh hh1 hhr (hRemA p hp i.1) i.2).trans hError
    · apply (pi_norm_le_iff_of_nonneg hε.le).mpr
      intro i
      change ‖(∑ j : AxisSampleIndexDot A N, axisSampleWeightsDot h i j •
        v p j.1 (h*(j.2.val:ℝ))) - vc p i.1 i.2.val‖ ≤ ε
      rw [axis_sample_coefficient_combination_dot (v p) h i]
      exact (finite_sample_coefficient_error_dot (v p i.1)
        (fun n : Fin (N+1) => vc p i.1 n.val) hC hh hh1 hhr (hRemV p hp i.1) i.2).trans hError
  have hTrue (p : P) (hp : p ∈ K) : T p ∈ L := by
    change dist (T p) 0 ≤ R+1
    rw [dist_zero_right]
    exact (hCoeff p hp).trans (le_add_of_nonneg_right zero_le_one)
  have hEst (p : P) (hp : p ∈ K) : E p ∈ L := by
    change dist (E p) 0 ≤ R+1
    rw [dist_zero_right]
    have ht := norm_add_le (E p-T p) (T p)
    rw [sub_add_cancel] at ht
    have hTP : ‖T p‖ ≤ R := hCoeff p hp
    linarith only [ht,hDist p hp,hTP,hε1]
  have hNear (p : P) (hp : p ∈ K) : ∀ j : Fin d, ∃ q : Q,
      ‖(cert q).eval (E p) - (Pi.single j (1:ℝ) : Fin d → ℝ)‖ ≤ e := by
    have hδdist : dist (E p) (T p) ≤ δ := by
      rw [dist_eq_norm]
      exact (hDist p hp).trans hεδ
    have hunif := hδU (E p) (hEst p hp) (T p) (hTrue p hp) hδdist
    have hn : ‖F (E p)-F (T p)‖ ≤ e := by
      simpa only [dist_eq_norm] using hunif
    intro j
    obtain ⟨q,hq⟩ := hExact p hp j
    refine ⟨q,?_⟩
    change (cert q).eval (T p) = (Pi.single j (1:ℝ) : Fin d → ℝ) at hq
    rw [←hq]
    exact (norm_le_pi_norm (F (E p)-F (T p)) q).trans hn
  have hSample (p : P) (hp : p ∈ K) : ‖S p‖ ≤ B := by
    have hTime (j : AxisSampleIndexDot A N) : |h*(j.2.val:ℝ)| ≤ r := by
      have h0 : 0 ≤ h*(j.2.val:ℝ) := by positivity
      have hj : (j.2.val:ℝ) ≤ ((N+1 : ℕ):ℝ) := by exact_mod_cast (Nat.le_of_lt j.2.isLt)
      rw [abs_of_nonneg h0]
      exact (mul_le_mul_of_nonneg_left hj hh.le).trans hhr
    rw [Prod.norm_def,max_le_iff]
    constructor
    · exact (pi_norm_le_iff_of_nonneg hB).mpr fun j => (hField p hp j.1 _ (hTime j)).1
    · exact (pi_norm_le_iff_of_nonneg hB).mpr fun j => (hField p hp j.1 _ (hTime j)).2
  have hBound' : ∀ z ∈ S '' K, ‖z‖ ≤ B := by
    rintro z ⟨p,hp,rfl⟩
    exact hSample p hp
  have hClose' : ∀ z ∈ S '' K, ∀ j : Fin d, ∃ q : Q,
      ‖(cert q).eval (sampledEstimatedDataDot W W z) -
        (Pi.single j (1:ℝ) : Fin d → ℝ)‖ ≤ e := by
    rintro z ⟨p,hp,rfl⟩
    exact hNear p hp
  obtain ⟨c,hc,hLower⟩ := bounded_sampled_finite_polynomial_gram_uniform_dot
    W W cert (S '' K) B hBound' he.le hSmall hClose'
  exact ⟨h,c,hh,hh1,hhr,hc,fun p hp => hLower (S p) ⟨p,hp,rfl⟩⟩

#print axioms bounded_sampled_finite_polynomial_gram_uniform_dot
#print axioms axis_sample_coefficient_combination_dot
#print axioms common_actual_finite_sample_step_dot
#print axioms actual_finite_sample_polynomial_rank_uniform_dot

end Wigner.SupplementPV.AnalyticWordControlDot
