module
public import WignerSupplementGeneratedPureLieProjectionDot

@[expose] public section

/-! Actual fixed analytic symmetric matrix-curve normalized
data in its own genuinely generated Lie subalgebra. One finite
original pure-word subfamily preserves every bidegree downset,
has a fixed restricted bracket table, admits nonzero maximum
frames with uniform bracket constants at independent scales,
and has uniform all finite mixed derivatives of the literal
scaled radial body in every admissible frame. This is not the
finite-word rank, TV smoothing or scalar Radon theorem. -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet Set
open scoped Matrix.Norms.Operator BigOperators Topology
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra


/-- Homogeneous actual pure coefficients are members of the
generated subspace before any projection. -/
theorem paperActualSymmetricMatrixBody_coeff_mem_generated_dot {d : ℕ} (X Y : ℝ → Mat d)
    (hX : AnalyticAt ℝ X 0) (hY : AnalyticAt ℝ Y 0) (hX₀ : X 0 = 1) (hY₀ : Y 0 = 1)
    (i j : ℕ) :
    let W := ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y)
    W i j ∈ paperGeneratedPureLieDot (fun n => W n 0) (fun n => W 0 n) := by
  let W := ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y)
  let A := fun n => W n 0
  let B := fun n => W 0 n
  change W i j ∈ Submodule.span ℝ (Set.range (paperLiePureWordAmbientDot A B))
  have h := paperActualSymmetricMatrixBody_bigraded_control_dot X Y hX hY hX₀ hY₀ i j
  dsimp only at h
  rw [paperMatrixAd_forget_eq_lie_dot d] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨w,_,rfl⟩
  exact ⟨w,rfl⟩

/-- The literal actual analytic radial body takes values in its
own generated Lie subalgebra on a genuine small square. This
uses closedness of the actual finite-dimensional subspace and
the genuine absolute Taylor sum; projected coefficients alone
would not justify it. -/
theorem paperActualSymmetricMatrixBody_mem_generated_dot {d : ℕ} (X Y : ℝ → Mat d)
    (hX : AnalyticAt ℝ X 0) (hY : AnalyticAt ℝ Y 0) (hX₀ : X 0 = 1) (hY₀ : Y 0 = 1) :
    let W := ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y)
    ∃ r : ℝ, 0 < r ∧ ∀ x y : ℝ, |x| ≤ r → |y| ≤ r →
      paperActualSymmetricMatrixBodyDot X Y x y ∈
        paperGeneratedPureLieDot (fun n => W n 0) (fun n => W 0 n) := by
  let W := ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y)
  let A := fun n => W n 0
  let B := fun n => W 0 n
  let G := paperGeneratedPureLieDot A B
  let P := G.toSubmodule
  have hclosed : IsClosed (P : Set (Mat d)) := P.isClosed_of_finiteDimensional
  obtain ⟨r,hr,hf⟩ := paperActualSymmetricMatrixBody_hasSum_abs_dot X Y hX hY hX₀ hY₀
  refine ⟨r,hr,?_⟩
  intro x y hx hy
  change paperActualSymmetricMatrixBodyDot X Y x y ∈ (P : Set (Mat d))
  apply hclosed.mem_of_tendsto (hf x y hx hy).2
  refine Filter.Eventually.of_forall fun S => ?_
  apply P.sum_mem
  intro k _
  exact P.smul_mem _ (paperActualSymmetricMatrixBody_coeff_mem_generated_dot X Y hX hY hX₀ hY₀ k.1 k.2)

theorem paperActualSymmetricMatrixBody_generatedFiniteFrames_dot {d : ℕ} {J : Type*}
    [Fintype J] [DecidableEq J]
    (X Y : ℝ → Mat d) (hX : AnalyticAt ℝ X 0) (hY : AnalyticAt ℝ Y 0)
    (hX₀ : X 0 = 1) (hY₀ : Y 0 = 1) (T : ℝ) (hT : 1 ≤ T) :
    let W := ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y)
    let A := fun n => W n 0
    let B := fun n => W 0 n
    let G := paperGeneratedPureLieDot A B
    ∀ b : Module.Basis J ℝ G,
      ∃ q : Mat d →ₗ[ℝ] G, (∀ z : G,q (z:Mat d)=z) ∧
      ∃ S : Finset PureBigradedBracketWordDot,
      let v := fun k : S => paperGeneratedPureWordDot A B k
      let deg := fun k : S => pureWordDegreeDot k
      (∀ i j, weightedDownspanDot ℝ (paperGeneratedPureWordDot A B) pureWordDegreeDot i j =
        weightedDownspanDot ℝ v deg i j) ∧
      (∃ c : S → S → S → ℝ, gradedBracketTableDot v deg c) ∧
      gradedUniformFrameBoundDot b v deg ∧ gradedUniformFrameTailBoundDot b v deg ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
        (∀ δ η : ℝ, 0 < δ → δ ≤ ρ → 0 < η → η ≤ ρ →
          ∀ x y : ℝ, x ∈ Ioo (-T) T → y ∈ Ioo (-T) T →
            (q (paperActualSymmetricMatrixBodyDot X Y (δ*x) (η*y)) : Mat d) =
              paperActualSymmetricMatrixBodyDot X Y (δ*x) (η*y)) ∧
        ∀ p s : ℕ, ∃ M : ℝ, 0 ≤ M ∧
        ∀ pick : J → S, ∀ δ η : ℝ, 0 < δ → δ ≤ ρ → 0 < η → η ≤ ρ →
          gradedIsMaxFrameDot b (gradedScaledWordDot v deg δ η) pick →
          (gradedFrameMatrixDot b (gradedScaledWordDot v deg δ η) pick).det ≠ 0 →
          ∀ x y : ℝ, x ∈ Ioo (-T) T → y ∈ Ioo (-T) T →
            ‖iteratedDeriv s (fun t => iteratedDeriv p (fun z =>
              gradedFrameCoordDot b (gradedScaledWordDot v deg δ η) pick
                (q (paperActualSymmetricMatrixBodyDot X Y (δ*z) (η*t)))) x) y‖ ≤ M := by
  dsimp only
  intro b
  let W := ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y)
  let A := fun n => W n 0
  let B := fun n => W 0 n
  let G := paperGeneratedPureLieDot A B
  let : FiniteDimensional ℝ G := by
    change FiniteDimensional ℝ G.toSubmodule
    infer_instance
  obtain ⟨q,hq,hW⟩ := paperActualSymmetricMatrixBody_generatedProjection_dot X Y hX hY hX₀ hY₀
  obtain ⟨S,hdown,c,hc,hframe,hTail⟩ :=
    finite_pure_words_uniform_frame_and_tail_dot b (paperGeneratedPureWordDot A B) pureWordDegreeDot
      (paperGeneratedPureWords_span_top_dot A B) (paperGeneratedPureWords_bracketGuard_dot A B)
  let v := fun k : S => paperGeneratedPureWordDot A B k
  let deg := fun k : S => pureWordDegreeDot k
  have hW' (i j : ℕ) : q (W i j) ∈ weightedDownspanDot ℝ v deg i j := by
    rw [← hdown i j]
    exact hW i j
  let D₁ := ∑ k : S, (deg k).1
  let D₂ := ∑ k : S, (deg k).2
  have hD (k : S) : (deg k).1 ≤ D₁ ∧ (deg k).2 ≤ D₂ := by
    exact ⟨Finset.single_le_sum (fun l _ => Nat.zero_le (deg l).1) (Finset.mem_univ k),
      Finset.single_le_sum (fun l _ => Nat.zero_le (deg l).2) (Finset.mem_univ k)⟩
  obtain ⟨r,hr,hf⟩ := paperActualSymmetricMatrixBody_hasSum_abs_dot X Y hX hY hX₀ hY₀
  obtain ⟨C,K,hC,hK,hgeom⟩ := paperActualSymmetricMatrixBody_geometric_dot X Y hX hY hX₀ hY₀
  obtain ⟨σ,hσ,hσ₁,hderiv⟩ := paperActualMaxFrameMixedDerivative_uniform_dot
    (paperActualSymmetricMatrixBodyDot X Y) q b v deg r C K T hr (zero_le_one.trans hC) hK hT
    D₁ D₂ hD (fun x y hx hy => (hf x y hx hy).2) hgeom hW' hTail
  obtain ⟨r₀,hr₀,hmem⟩ := paperActualSymmetricMatrixBody_mem_generated_dot X Y hX hY hX₀ hY₀
  let ρ := min σ (r₀/T)
  have hT' : 0 < T := zero_lt_one.trans_le hT
  have hρ : 0 < ρ := lt_min hσ (div_pos hr₀ hT')
  have hρσ : ρ ≤ σ := min_le_left _ _
  refine ⟨q,hq,S,hdown,⟨c,hc⟩,hframe,hTail,ρ,hρ,hρσ.trans hσ₁,?_,?_⟩
  · intro δ η hδ hdρ hη heρ x y hx hy
    have hd : δ*T ≤ r₀ := (le_div_iff₀ hT').mp (hdρ.trans (min_le_right _ _))
    have he : η*T ≤ r₀ := (le_div_iff₀ hT').mp (heρ.trans (min_le_right _ _))
    have hx' : |δ*x| ≤ r₀ := by
      rw [abs_mul,abs_of_nonneg hδ.le]
      exact (mul_le_mul_of_nonneg_left (abs_lt.mpr hx).le hδ.le).trans hd
    have hy' : |η*y| ≤ r₀ := by
      rw [abs_mul,abs_of_nonneg hη.le]
      exact (mul_le_mul_of_nonneg_left (abs_lt.mpr hy).le hη.le).trans he
    let z : G := ⟨paperActualSymmetricMatrixBodyDot X Y (δ*x) (η*y),hmem _ _ hx' hy'⟩
    exact congrArg (fun u : G => (u:Mat d)) (hq z)
  · intro p s
    obtain ⟨M,hM,h⟩ := hderiv p s
    exact ⟨M,hM,fun pick δ η hδ hdρ hη heρ hm hn x y hx hy =>
      h pick δ η hδ (hdρ.trans hρσ) hη (heρ.trans hρσ) hm hn x y hx hy⟩

#print axioms paperActualSymmetricMatrixBody_coeff_mem_generated_dot
#print axioms paperActualSymmetricMatrixBody_mem_generated_dot
#print axioms paperActualSymmetricMatrixBody_generatedFiniteFrames_dot
end Flandrin.Graph
