module

public import WignerPaperISteinStreetUniformSampledPolynomialRankDot
public import WignerPaperISteinStreetActualPureAxisSampledRankDot

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Set Filter Metric Matrix
open scoped BigOperators Matrix

/-- Prescribed sufficiently small mesh version of the actual
Vandermonde sampled-rank argument. The uniform polynomial
certificate tolerance is chosen *before* the sample mesh.
For every smaller positive mesh, a positive Gram lower bound
(possibly depending on that common mesh) is obtained. This is
needed when finitely many actual variable-rank chart cases
must use one mesh, not a separate mesh for each case. -/
theorem actual_finite_sample_polynomial_rank_for_all_small_steps_dot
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
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ h₀*((N+1 : ℕ):ℝ) ≤ r ∧
      ∀ h : ℝ, 0<h → h≤h₀ → ∃ c : ℝ,0<c ∧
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
  obtain ⟨h₀,hh₀,hh₀1,hh₀r,hError₀⟩ := common_actual_finite_sample_step_dot N hr hC hε
  refine ⟨h₀,hh₀,hh₀1,hh₀r,?_⟩
  intro h hh hSmallStep
  have hh1 : h≤1 := hSmallStep.trans hh₀1
  have hhr : h*((N+1:ℕ):ℝ)≤r :=
    (mul_le_mul_of_nonneg_right hSmallStep (Nat.cast_nonneg _)).trans hh₀r
  have hError : C*finiteSampleCoefficientBoundDot N*h≤ε :=
    (mul_le_mul_of_nonneg_left hSmallStep (mul_nonneg hC (finite_sample_coefficient_bound_nonneg_dot N))).trans hError₀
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
  exact ⟨c,hc,fun p hp => hLower (S p) ⟨p,hp,rfl⟩⟩

/-- The corresponding actual pure-word coefficient recurrence
receiver has the same sufficiently-small-mesh quantifier. The
actual generator coordinate certificates are unchanged. -/
theorem actual_pure_axis_sampled_orbit_for_all_small_steps_dot
    {d N : ℕ} {P Q : Type*} [Fintype Q] (K : Set P)
    (a : P → Bool → ℝ → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (v : P → Bool → ℝ → Fin d → ℝ)
    (A : P → Bool → ℕ → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (L : P → Bool → ℕ → Fin d → ℝ)
    (B : P → (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (ad : P → (Fin d → ℝ) →L[ℝ] ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
    (hApply : ∀ p ∈ K, ∀ x y, ad p x y = B p x y)
    (hComm : ∀ p ∈ K, ∀ x y,
      ad p (B p x y) = ad p x * ad p y - ad p y * ad p x)
    (hRad : ∀ p ∈ K, ∀ axis : Bool, FormalRadialAdjointDot (B p) (L p axis)
      (fun n => (A p axis n).toLinearMap))
    (w : Q → PureBigradedBracketWordDot)
    (hDegree : ∀ q, (pureWordDegreeDot (w q)).1+(pureWordDegreeDot (w q)).2 ≤ N)
    (hSelected : ∀ p ∈ K, ∀ j : Fin d, ∃ q : Q,
      pureWordEvalDot (B p) (L p true) (L p false) (w q) =
        (Pi.single j (1:ℝ) : Fin d → ℝ))
    {r C R M e : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (he : 0 < e) (hSmall : (d:ℝ)*e < 1)
    (hCoeff : ∀ p ∈ K, ‖actualAxisCoefficientArrayDot (N:=N) (A p) (L p)‖ ≤ R)
    (hField : ∀ p ∈ K, ∀ i : Bool, ∀ t : ℝ, |t| ≤ r →
      ‖a p i t‖ ≤ M ∧ ‖v p i t‖ ≤ M)
    (hRemA : ∀ p ∈ K, ∀ i : Bool, ∀ t : ℝ, |t| ≤ r →
      ‖a p i t-finiteTaylorPolynomialDot (fun n : Fin (N+1) => A p i n.val) t‖ ≤ C*|t|^(N+1))
    (hRemL : ∀ p ∈ K, ∀ i : Bool, ∀ t : ℝ, |t| ≤ r →
      ‖v p i t-finiteTaylorPolynomialDot (fun n : Fin (N+1) => L p i n.val) t‖ ≤ C*|t|^(N+1)) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ h₀*((N+1 : ℕ):ℝ) ≤ r ∧
      ∀ h : ℝ, 0<h → h≤h₀ → ∃ c : ℝ,0<c ∧
        ∀ p ∈ K, c ≤ sampledOrbitGramDetDot (actualAxisSampleArrayDot (N:=N) (a p) (v p) h) := by
  obtain ⟨cert,hCert⟩ := actual_pure_axis_finite_word_certificates_dot K A L B ad
    hApply hComm hRad w hDegree
  have hExact : ∀ p ∈ K, ∀ j : Fin d, ∃ q : Q, (cert q).eval
      (actualAxisCoefficientArrayDot (N:=N) (A p) (L p)) =
        (Pi.single j (1:ℝ) : Fin d → ℝ) := by
    intro p hp j
    obtain ⟨q,hq⟩ := hSelected p hp j
    exact ⟨q,(hCert q p hp).trans hq⟩
  exact actual_finite_sample_polynomial_rank_for_all_small_steps_dot K a v A L cert hr hC hM he hSmall
    hCoeff hField hRemA hRemL hExact

#print axioms actual_finite_sample_polynomial_rank_for_all_small_steps_dot
#print axioms actual_pure_axis_sampled_orbit_for_all_small_steps_dot

end Wigner.SupplementPV.AnalyticWordControlDot
