module
public import OpposingSmallSum

@[expose] public section

/-! Both dyadic sums of the small-output error. The band with
detuning η at most 2⁻ᵏ keeps its gain η in the Cartesian prefactor. -/
noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Filter Real Set Metric
open scoped SchwartzMap ComplexInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

def CartesianBand (ν : Measure Ω) (b : OrthonormalBasis ι ℝ V)
    (L r R s A C J : ℝ) (k : ℕ) (B : Space V →L[ℂ] Space V) : Prop :=
  ∃ (z a c γ : Ω → ℝ) (E : Ω → ℂ) (H : Ω → V → 𝓢(V,ℂ)),
    Represents ν z a c γ E H L R B ∧
    (∀ t, |a t| ≤ A) ∧
    (∀ t, ‖E t‖ ≤ C * (1/2:ℝ)^k * L^2) ∧
    (∀ t y, ‖y‖ ≤ R → ∀ x ∈ tsupport (H t y : V → ℂ), ‖x‖ ≤ s) ∧
    (∀ t, 2 * |a t| * s + |γ t| * R < π*r) ∧
    (∀ t y, ‖y‖ ≤ R → jet b 3 (H t y) ≤ J)

def errorCost (ν : Measure Ω) (b : OrthonormalBasis ι ℝ V)
    {r : ℝ} (hr : 0 < r) (R A C J : ℝ) :=
  C * cost b A 3 (low V hr) * J * windowNorm V R * ν.real univ

variable {ν : Measure Ω} {T B : Space V →L[ℂ] Space V}
  {L r R s A C J : ℝ} {q k : ℕ} {b : OrthonormalBasis ι ℝ V}

theorem errorCost_nonneg (ν : Measure Ω) (b : OrthonormalBasis ι ℝ V)
    (hr : 0 < r) (R : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hJ : 0 ≤ J) :
    0 ≤ errorCost ν b hr R A C J := by
  have hK := cost_nonneg b hA 3 (low V hr)
  have hW := windowNorm_nonneg (V := V) R
  have hv : 0 ≤ ν.real univ := measureReal_nonneg
  unfold errorCost
  positivity

theorem geometric_le (S : Finset ℕ) : (∑ i ∈ S, (1/2:ℝ)^i) ≤ 2 := by
  have h := summable_geometric_of_lt_one (r := 1/2) (by norm_num) (by norm_num)
  refine (h.sum_le_tsum S (fun _ _ => by positivity)).trans ?_
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

variable [IsFiniteMeasure ν]

theorem CartesianBand.filtered (h : CartesianBand ν b L r R s A C J k B)
    (hT : Shell L r T) (hr : 0 < r) (hL : (2:ℝ)^q ≤ L)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hJ : 0 ≤ J) :
    ‖T.comp B‖ ≤ (errorCost ν b hr R A C J * (1/2:ℝ)^q) * (1/2:ℝ)^k := by
  obtain ⟨z,a,c,γ,E,H,h,ha,he,hx,hg,hj⟩ := h
  have hL' : 1 ≤ L := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hL
  have hK := cost_nonneg b hA 3 (low V hr)
  have hW := windowNorm_nonneg (V := V) R
  have hv : 0 ≤ ν.real univ := measureReal_nonneg
  refine (h.shell_bound hT hr hL' hA (by positivity : 0 ≤ C * (1/2:ℝ)^k)
    hJ ha he hx hg hj).trans ?_
  exact (mul_le_mul_of_nonneg_left (cubic_gain hL) (by positivity)).trans_eq
    (by unfold errorCost; ring)

theorem filter_bands (S : Finset ℕ) (B : ℕ → Space V →L[ℂ] Space V)
    (h : ∀ k ∈ S, CartesianBand ν b L r R s A C J k (B k))
    (hT : Shell L r T) (hr : 0 < r) (hL : (2:ℝ)^q ≤ L)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hJ : 0 ≤ J) :
    ‖∑ k ∈ S, T.comp (B k)‖ ≤ (2 * errorCost ν b hr R A C J) * (1/2:ℝ)^q := by
  have hn := errorCost_nonneg ν b hr R hA hC hJ
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun k hk => (h k hk).filtered hT hr hL hA hC hJ)).trans ?_)
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (geometric_le S) (by positivity)).trans_eq (by ring)

#print axioms CartesianBand.filtered
#print axioms filter_bands
end Flandrin.OpposingCutoff.Small
