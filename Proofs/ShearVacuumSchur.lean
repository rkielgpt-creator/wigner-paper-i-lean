module
public import CompareInput
public import ShearVacuumIdentification
public import WignerSupplementSeparatedAuthorBumpsDot
public import SupplementGraphIdentity
@[expose] public section
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV InverseCutoff MeasureTheory Set
open scoped ComplexInnerProductSpace Real Topology
variable {d : ℕ} {P Q : Mat d}

theorem normalized_cancellation :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ R r : ℝ, 1 ≤ R → 0 < r → r ≤ 1 →
      ∀ n j : ℕ, CancellingBump (normalizedOdd R r n j) A := by
  obtain ⟨A,hA,ha⟩ := profile_cancelling
  refine ⟨A,hA,?_⟩
  intro R r hR hr hr' n j
  obtain ⟨h₁,h₂,h₃⟩ := normalizedOdd_parameters hR hr' n
  obtain ⟨ha',hb'⟩ := oddProfile_params h₁ hr h₂ h₃ j
  exact ha _ ha' _ hb'

theorem localPhysical_id (P Q : Mat d) :
    localPhysical P Q 0 = ContinuousLinearMap.id ℂ (PhysicalH d) := by
  apply ContinuousLinearMap.ext
  intro v
  change physical (mix P Q 0 0) v = v
  rw [mix,zero_smul,zero_smul,zero_add,physical_zero]
  rfl

def SeparatedEstimate (P Q : Mat d) : Prop :=
  ∃ t C c : ℝ, 0 < t ∧ 0 ≤ C ∧ 0 < c ∧
    ∀ i j (v u : PhysicalH d), Band ((2:ℝ)^i) v → Band ((2:ℝ)^j) u →
      8*min ((2:ℝ)^i) ((2:ℝ)^j) ≤ max ((2:ℝ)^i) ((2:ℝ)^j) →
      ContDiffOn ℝ 2 (fun p => ⟪v,localPhysical P Q p u⟫) (Metric.ball 0 t) ∧
      ∀ p ∈ Metric.ball (0:XYDot) t, ∀ α : Fin 4,
        ‖coherentDerivativeDot α (fun x => ⟪v,localPhysical P Q x u⟫) p‖ ≤
          C * Real.exp (-c*max ((2:ℝ)^i) ((2:ℝ)^j)) * (‖v‖*‖u‖)

theorem mask_norm (hd : 0 < d) (hp : P.PosDef) (hq : Q.PosDef)
    (h₁ : SpProfileInput P Q) (h₂ : SpProfileInput Q P) (h₃ : SeparatedEstimate P Q) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ M : ℝ, 0 ≤ M ∧
      ∀ R : ℝ, 1 ≤ R → ∀ (n : ℕ) (a b : ℝ) (s : Finset MaskIndex)
      (F : PhysicalH d →L[ℂ] PhysicalH d),
      (∀ v, F v = profileVector P Q s R r n a b v) → ‖F‖ ≤ M := by
  obtain ⟨r₀,B,hr₀,hB,hi⟩ := profile_input hd hp hq h₁ h₂
  obtain ⟨t,C,c,ht,hC,hc,he⟩ := h₃
  obtain ⟨A,hA,hψ⟩ := normalized_cancellation
  obtain ⟨u,hu,hs⟩ := localPhysical_cont hd hp.isHermitian.isSymm hq.isHermitian.isSymm
  let w := min u (t/2)
  have hw : 0 < w := by dsimp [w]; positivity
  have hw' : separatedLocalSquareDot w ⊆ Metric.ball (0:XYDot) t := by
    intro p h
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact lt_of_le_of_lt (max_le (abs_le.mpr h.1) (abs_le.mpr h.2))
      (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have hs' : separatedLocalSquareDot w ⊆ separatedLocalSquareDot u :=
    Set.prod_mono (Set.Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
      (Set.Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
  refine ⟨min (min r₀ 1) (w/2), by positivity, ?_⟩
  intro r hr hr'
  obtain ⟨hrr,hrw⟩ := le_min_iff.mp hr'
  obtain ⟨hrb,hr1⟩ := le_min_iff.mp hrr
  let K := C * separatedIntegratedCostDot r (8*A) (8*A) (48*A) (48*A)
  refine ⟨max (blockCost B K c) 0,le_max_right _ _,?_⟩
  intro R hR n a b s F hF
  have hf := separatedBand_far_author_bumps_dot (localPhysical P Q) F s
    (normalizedOdd R r n) (normalizedOdd R r n) A A a b w r C c hr.le
    (by linarith) hC hc (hψ R r hR hr hr1 n) (hψ R r hR hr hr1 n)
    (localPhysical_id P Q) (fun v => (hs v).mono hs') hF
    (fun i j v u hv hu hsep p h =>
      ((he i j v u hv hu hsep).1 p (hw' h)).contDiffAt (Metric.isOpen_ball.mem_nhds (hw' h)))
    (fun i j v u hv hu hsep p h => (he i j v u hv hu hsep).2 p (hw' h))
  have hm : BandSchurData F B K c := ⟨hB,hf.1,hc,hi R r hR hr hrb n a b s F hF,hf.2.2⟩
  exact (hm.norm_bound hd).trans (le_max_left _ _)

#print axioms mask_norm
end Flandrin.Graph
