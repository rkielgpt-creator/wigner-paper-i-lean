module
public import FixedCountBlockSpace
public import FixedPacketPair

@[expose] public section

/-! The full-dimensional oscillatory Weyl form. All coordinates
use the phase volume of the article. In the flat block the canonical
rotation has already changed (q,p) to (p,-q). -/

noncomputable section
namespace Flandrin.FixedCount
open Complex MeasureTheory Filter Matrix Oscillator
open scoped ComplexInnerProductSpace Matrix ComplexConjugate

variable {α β : Type*} [Fintype α] [Fintype β] {d n : ℕ}

theorem wignerPhase_finite (f : α → PhysicalH d) (g : β → PhysicalH d) (x : PhaseX d) :
    wignerPhase (∑ i, f i) (∑ j, g j) x = ∑ i, ∑ j, wignerPhase (f i) (g j) x := by
  have he (F G : PhysicalH d) : wignerPhase F G x = ((Real.pi:ℂ)⁻¹)^d *
      ⟪phaseReflect (qCoord x) (pCoord x) G,F⟫ :=
    wigner_hilbert _ _ _ _ EventuallyEq.rfl EventuallyEq.rfl _ _
  simp only [he,map_sum,inner_sum,sum_inner,Finset.mul_sum]

theorem packet_block_norm (z : α → Fin d → ℂ) (f : α → FlatSpace n) :
    ‖∑ i, packetModes (z i) (f i)‖ = ‖∑ i, blockLp (packetLp (z i)) (f i)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [packet_parseval,← inner_self_eq_norm_sq (𝕜 := ℂ)]
  simp only [inner_sum,sum_inner,blockLp_inner]
  rfl

namespace FlatData
variable {ι : Type*} [Fintype ι] (D : FlatData ι n) (a : Fin d → ι → ℝ)

def normalPhase (t : ι → ℝ) (x : PhaseX (d+n)) : ℝ :=
  quadraticWindow (rows a t) (splitPhase d n x).1 +
    (D.energy t (splitPhase d n x).2.1 - D.shift t ⬝ᵥ (splitPhase d n x).2.2)

def normalPolynomial (i : ι) (x : PhaseX (d+n)) : ℝ :=
  let y := splitPhase d n x
  quadraticWindow (fun j => a j i) y.1 +
    (y.2.1 ⬝ᵥ (D.B i *ᵥ y.2.1) + D.b i ⬝ᵥ y.2.1 + D.c i - D.v i ⬝ᵥ y.2.2)

theorem normalPhase_sum (t : ι → ℝ) (x : PhaseX (d+n)) :
    D.normalPhase a t x = ∑ i, t i * D.normalPolynomial a i x := by
  have hosc (z : PhaseX d) : quadraticWindow (rows a t) z =
      ∑ i, t i * quadraticWindow (fun j => a j i) z := by
    simp only [quadraticWindow,rows,dotProduct,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [normalPhase,hosc,D.energy_sum,shift,sum_dotProduct]
  simp only [normalPolynomial,mul_add,mul_sub,smul_dotProduct,smul_eq_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem normalPhase_measurable (t : ι → ℝ) : Measurable (D.normalPhase a t) := by
  let P := fun y : PhaseX d × Pair n =>
    quadraticWindow (rows a t) y.1 + (D.energy t y.2.1 - D.shift t ⬝ᵥ y.2.2)
  have hm : Measurable P := by
    have := D.continuous_energy t
    unfold P quadraticWindow dotProduct
    fun_prop
  exact hm.comp (splitPhase d n).measurable

def physicalPair (F G : PhysicalH (d+n)) (t : ι → ℝ) :=
  ∫ x, exp (↑(D.normalPhase a t x) * I) * wignerPhase F G x ∂phaseVolume (d+n)

theorem physicalPair_packet (z w : Fin d → ℂ) (f g : FlatSpace n)
    (hw : Integrable (fun y : Pair n => wignerN f g y.1 y.2) volume) (t : ι → ℝ) :
    D.physicalPair a (blockLp (packetLp z) f) (blockLp (packetLp w) g) t =
      ⟪packetLp w, operator (rows a t) (packetLp z)⟫ *
      (exp (-↑(D.cubic t) * I) * ⟪g,D.U t f⟫) := by
  rw [← physical_multiplier,← D.wignerN_midpoint_L2 t f g hw]
  unfold physicalPair normalPhase
  simp_rw [ofReal_add,add_mul,exp_add]
  exact wignerPhase_blocks_integral _ _ _ _
    (fun y => exp (↑(quadraticWindow (rows a t) y) * I))
    (fun y => exp (↑(D.energy t y.1 - D.shift t ⬝ᵥ y.2) * I))

theorem physicalPair_finite (F : α → PhysicalH (d+n)) (G : β → PhysicalH (d+n))
    (hw : ∀ i j, Integrable (wignerPhase (F i) (G j)) (phaseVolume (d+n))) (t : ι → ℝ) :
    D.physicalPair a (∑ i, F i) (∑ j, G j) t =
      ∑ i, ∑ j, D.physicalPair a (F i) (G j) t := by
  have hi (i : α) (j : β) : Integrable
      (fun x => exp (↑(D.normalPhase a t x)*I) * wignerPhase (F i) (G j) x)
      (phaseVolume (d+n)) := by
    refine (hw i j).bdd_mul (c := 1) ?_
      (Eventually.of_forall fun x => (norm_exp_ofReal_mul_I _).le)
    have h := D.normalPhase_measurable a t
    fun_prop
  unfold physicalPair
  simp_rw [wignerPhase_finite F G, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_finsetSum _ (fun j _ => hi i j)

variable (θ ε M : ι → ℝ)

theorem physical_pair_series (z w : Fin d → ℂ) (f g : FlatSpace n)
    (hw : Integrable (fun y : Pair n => wignerN f g y.1 y.2) volume) (t : ι → ℝ) :
    HasSum (fun k => D.density a θ ε M (packetModes z f) (packetModes w g) k t)
      (pvWeight θ ε M t * D.physicalPair a (blockLp (packetLp z) f)
        (blockLp (packetLp w) g) t) := by
  apply (D.density_sum a θ ε M _ _ t).hasSum_iff.mpr
  rw [D.physicalPair_packet a z w f g hw]
  have h := packet_pair_series (rows a t) z w f g (D.U t)
  have he : pvWeight θ ε M t * exp (-↑(D.cubic t)*I) = D.baseWeight θ ε M t := by
    by_cases ht : t ∈ cut ε M
    · rw [pvWeight,baseWeight,Set.indicator_of_mem ht,Set.indicator_of_mem ht]
      ring
    · simp [baseWeight,pvWeight,ht]
  rw [show ∀ (a b c d : ℂ), a*(b*(c*d)) = (a*c)*(b*d) by intros; ring,he,h,← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [density,inner_smul_right,D.kernel_factor,mul_assoc]

theorem physical_packet_series
    (z : α → Fin d → ℂ) (w : β → Fin d → ℂ) (f : α → FlatSpace n) (g : β → FlatSpace n)
    (hw : ∀ i j, Integrable (fun y : Pair n => wignerN (f i) (g j) y.1 y.2) volume)
    (t : ι → ℝ) :
    (∑' k, D.density a θ ε M (∑ i, packetModes (z i) (f i))
      (∑ j, packetModes (w j) (g j)) k t) =
    pvWeight θ ε M t * D.physicalPair a (∑ i, blockLp (packetLp (z i)) (f i))
      (∑ j, blockLp (packetLp (w j)) (g j)) t := by
  let F (i : α) (j : β) (k : Fin d → ℕ) :=
    D.density a θ ε M (packetModes (z i) (f i)) (packetModes (w j) (g j)) k t
  let A (i : α) (j : β) := pvWeight θ ε M t *
    D.physicalPair a (blockLp (packetLp (z i)) (f i)) (blockLp (packetLp (w j)) (g j)) t
  have h : HasSum (fun k => ∑ i, ∑ j, F i j k) (∑ i, ∑ j, A i j) := by
    apply hasSum_sum
    intro i _
    exact hasSum_sum (f := F i) (a := A i) fun j _ =>
      D.physical_pair_series a θ ε M (z i) (w j) (f i) (g j) (hw i j) t
  rw [D.physicalPair_finite a _ _ (fun i j => wignerPhase_blocks_integrable _ _ _ _
    (wigner_packet_integrable (z i) (w j)) (hw i j))]
  simp only [Finset.mul_sum]
  refine Eq.trans (tsum_congr fun k => ?_) h.tsum_eq
  simp only [F,density,FunLike.coe_sum,Finset.sum_apply,map_sum,Finset.smul_sum,inner_sum,sum_inner]

/-- For each finite superposition the form uses the normalized physical
Wigner integral, and the norms on the right are the physical L² norms. -/
theorem physical_packet_truncation_bound
    {B : ℝ} (hB : 0 ≤ B) (h : ScalarEstimate ι (Fin d) B)
    (ha : ∀ j i, 0 ≤ a j i) (he : ∀ i, 0 < ε i) (hM : ∀ i, ε i < M i)
    (z : α → Fin d → ℂ) (w : β → Fin d → ℂ) (f : α → FlatSpace n) (g : β → FlatSpace n)
    (hw : ∀ i j, Integrable (fun y : Pair n => wignerN (f i) (g j) y.1 y.2) volume) :
    let F := ∑ i, blockLp (packetLp (z i)) (f i)
    let G := ∑ j, blockLp (packetLp (w j)) (g j)
    ‖∫ t, pvWeight θ ε M t * D.physicalPair a F G t‖ ≤ B * ‖F‖ * ‖G‖ := by
  have ht := D.series_bound a θ ε M hB h ha he hM
    (∑ i, packetModes (z i) (f i)) (∑ j, packetModes (w j) (g j))
  rw [D.series_integral a θ ε M he,packet_block_norm,packet_block_norm] at ht
  simp_rw [D.physical_packet_series a θ ε M z w f g hw] at ht
  exact ht

#print axioms normalPhase_sum
#print axioms physicalPair_packet
#print axioms physical_packet_series
#print axioms physical_packet_truncation_bound
end FlatData
#print axioms packet_block_norm
end Flandrin.FixedCount
