module
public import CarrierCombine
public import CarrierFormContinuous
public import CarrierSchwartzBasis
public import CarrierSmoothMixture
public import CarrierMixedPayment
public import CarrierPartsScale
public import CarrierPolynomialBranch

@[expose] public section

/-! Lemmas 3.4 and 3.5 for all finite indices, and the polynomial
growth case of Theorem 3.2. The width of the smoothing varies with
the carrier frequency. The fixed functions in the moving basis
supply a bound valid for all sufficiently high frequencies. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Filter Real MeasureTheory Set
open Flandrin
open scoped SchwartzMap

variable {f : ℝ → ℝ} {k : ℕ}

/-- Lemma 3.4. Finite negative index gives an entire extension of the
original continuous height. -/
theorem finite_index_entire (hf : Continuous f) (hk : IndexLE (subgraphForm f) k) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ t : ℝ, F t = (f t : ℂ) := by
  obtain ⟨n,_,hn,e,C,hC,hs,ht⟩ := moving_negative_basis hk (subgraphForm_hermitian f)
    (subgraphForm_continuous f) smoothCarrier (fun u _ => tendsto_smoothCarrier u)
  apply entire_of_pairingG_decay hf (c := 1/512) (by norm_num)
  apply pairingG_of_moving_basis hf hn
  filter_upwards [compact_interval_eventually hs, eventually_gt_atTop (0:ℝ)] with a he ha
  obtain ⟨W,hW,hcomb⟩ := combine_packet_mixtures a C hC.le
    (fun i y => mixtureConstant * e i y) (fun i => (e i).continuous.const_mul _)
  refine ⟨W,hW,?_⟩
  filter_upwards [(carrier_width_tendsto ha).eventually ht,
    eventually_gt_atTop (0:ℝ)] with M hu hM
  obtain ⟨b,hb,hB⟩ := hu
  have hσ := sqrt_pos.mpr (div_pos ha hM)
  have hr := hcomb (fun i => smoothCarrier (√(a/M)) (e i))
    (fun y => (modPacket (√(a/M)) y 0).toLp 2 (volume : Measure ℝ))
    (√(√(a/M)):ℂ)⁻¹ (modPacket_toLp_continuous hσ 0)
    (fun j => smoothCarrier_mixture hσ (e j) (he j))
  choose w hw hw' hw'' using fun i => hr (b i) (hb i)
  exact ⟨fun i => ∑ j, b i j • smoothCarrier (√(a/M)) (e j), w, hB, hw, hw', hw''⟩

/-- Lemma 3.5. The same extension works for every real base point
and every finite list of points in the open right half-plane. -/
theorem finite_index_halfplane (hf : Continuous f) (hk : IndexLE (subgraphForm f) k) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ t : ℝ, F t = (f t : ℂ)) ∧
      ∀ (n : ℕ) (x : ℝ) (z : Fin n → ℂ), (∀ i, 0 < (z i).re) →
        AtMostNegSquares k (halfplaneGram F x z) := by
  obtain ⟨F,hF,hr⟩ := finite_index_entire hf hk
  have him (t : ℝ) : (F t).im = 0 := by rw [hr]; rfl
  have he : (fun t : ℝ => (F t).re) = f := funext fun t => by rw [hr]; rfl
  rw [← he] at hk
  exact ⟨F,hF,hr,fun _ x z hz => halfplaneGram_negative_squares hF him hk x z hz⟩

theorem continuous_finite_index_convex (hf : Continuous f) (hk : IndexLE (subgraphForm f) k) :
    ConvexOn ℝ Set.univ f := by
  obtain ⟨F,hF,hr⟩ := finite_index_entire hf hk
  have him (t : ℝ) : (F t).im = 0 := by rw [hr]; rfl
  have he : (fun t : ℝ => (F t).re) = f := funext fun t => by rw [hr]; rfl
  rw [← he] at hk ⊢
  exact finite_index_convex hF him hk

/-- An upper bound of polynomial growth gives the quadratic conclusion,
including the affine and constant cases. -/
theorem continuous_finite_index_quadratic_of_growth (hf : Continuous f)
    (hk : IndexLE (subgraphForm f) k) {n : ℕ} {C : ℝ} (hC : 0 < C)
    (hg : ∀ x : ℝ, f x ≤ C * (1 + |x|) ^ n) :
    ∃ a b c : ℝ, 0 ≤ a ∧ ∀ x : ℝ, f x = a*x^2 + b*x + c := by
  obtain ⟨F,hF,hr⟩ := finite_index_entire hf hk
  have him (t : ℝ) : (F t).im = 0 := by rw [hr]; rfl
  have he : (fun t : ℝ => (F t).re) = f := funext fun t => by rw [hr]; rfl
  rw [← he] at hk hg ⊢
  exact finite_index_quadratic_of_growth hF him hk hC hg

#print axioms finite_index_entire
#print axioms finite_index_halfplane
#print axioms continuous_finite_index_convex
#print axioms continuous_finite_index_quadratic_of_growth
end Wigner.NegativeCorrection
