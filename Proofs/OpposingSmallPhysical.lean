module
public import OpposingSmallBands
public import ShearVacuumSmallSum

@[expose] public section

/-! Physical small-output errors. Input and output scalings can
differ and can depend on q. Only the output scaling acts on the
Fourier multiplier. -/
noncomputable section
namespace Flandrin.OpposingGlobal.Swap
open MeasureTheory Set InverseCutoff OpposingCutoff.Small

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {d q : ℕ}

/-- Cartesian representation for one normalized low-frequency block.
U scales output position, W scales input position. The first identity
identifies the transformed position cutoff with its Fourier symbol.
The second is the finite detuning decomposition in scaled variables. -/
def SmallModel (ν : Measure Ω) (b : OrthonormalBasis ι ℝ V)
    (r R s A C J : ℝ) (q : ℕ) (F Y : PhysOp d) : Prop :=
  ∃ (U W : PhysicalH d ≃ₗᵢ[ℂ] Space V) (L : ℝ) (T : Space V →L[ℂ] Space V)
      (S : Finset ℕ) (B : ℕ → Space V →L[ℂ] Space V),
    (2:ℝ)^q ≤ L ∧ Shell L r T ∧
    (∀ f, U (F f) = T (U f)) ∧
    (∀ f, U (Y f) = ∑ k ∈ S, B k (W f)) ∧
    (∀ k ∈ S, CartesianBand ν b L r R s A C J k (B k))

variable {ν : Measure Ω} [IsFiniteMeasure ν] {b : OrthonormalBasis ι ℝ V}
  {r R s A C J : ℝ} {F Y : PhysOp d}

theorem SmallModel.bound (h : SmallModel ν b r R s A C J q F Y)
    (hr : 0 < r) (hA : 0 ≤ A) (hC : 0 ≤ C) (hJ : 0 ≤ J) :
    ‖F.comp Y‖ ≤ (2 * errorCost ν b hr R A C J) * (1/2:ℝ)^q := by
  obtain ⟨U,W,L,T,S,B,hL,hT,hU,hW,hB⟩ := h
  have hD := errorCost_nonneg ν b hr R hA hC hJ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun f => ?_)
  have he : U ((F.comp Y) f) = (∑ k ∈ S, T.comp (B k)) (W f) := by
    simp only [ContinuousLinearMap.comp_apply,hU,hW,map_sum,FunLike.coe_sum,Finset.sum_apply]
  rw [← U.norm_map ((F.comp Y) f),he]
  simpa only [W.norm_map] using (∑ k ∈ S, T.comp (B k)).le_of_opNorm_le
    (filter_bands S B hB hT hr hL hA hC hJ) (W f)

variable (ε : ℝ) (I : Finset ℕ) (X : PhysOp d) (H P : ℕ → PhysOp d)

theorem physical_error_sum (hr : 0 < r) (hA : 0 ≤ A) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hm : ∀ q ∈ I, SmallModel ν b r R s A C J q
      (transform d ε (P q)) (smallOutput X H P q)) :
    (∑ q ∈ I, ‖(transform d ε (P q)).comp (smallOutput X H P q)‖) ≤
      4 * errorCost ν b hr R A C J := by
  have hn := errorCost_nonneg ν b hr R hA hC hJ
  refine (Finset.sum_le_sum (fun q hq => (hm q hq).bound hr hA hC hJ)).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (geometric_le I) (by positivity)).trans_eq (by ring)

/-- The two remaining estimates concern the large-output remainder.
The small-output part costs a fixed constant, independent of both scales. -/
theorem ordered_from_cartesian (hr : 0 < r) (hA : 0 ≤ A) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hm : ∀ q ∈ I, SmallModel ν b r R s A C J q
      (transform d ε (P q)) (smallOutput X H P q))
    (hh : ∀ q ∈ I, transform d ε (H q) = H q) (hx : ‖X‖ ≤ 1)
    {D E : ℝ}
    (hg : ‖∑ q ∈ I, remainder X H P q‖ ≤ D)
    (hf : ‖∑ q ∈ I, (transform d ε (P q)).comp (remainder X H P q)‖ ≤ E) :
    ‖∑ q ∈ I, H q‖ ≤ D + (E + 4 * errorCost ν b hr R A C J) :=
  ordered_bound ε I X H P hh hx hg hf (physical_error_sum ε I X H P hr hA hC hJ hm)

#print axioms SmallModel.bound
#print axioms physical_error_sum
#print axioms ordered_from_cartesian
end Flandrin.OpposingGlobal.Swap
