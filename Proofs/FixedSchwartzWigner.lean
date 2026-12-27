module
public import FixedPacketPhysicalExtensionDot
public import FixedSchwartzPackets

@[expose] public section

/-! Identification with the physical Wigner transform and extension of
indicator estimates to arbitrary Schwartz inputs. -/

noncomputable section
namespace Flandrin.FixedCount
open Complex MeasureTheory Filter WignerPaperIFixedPacket Set
open scoped SchwartzMap

variable {n : ℕ}

/-- The two conventions agree literally, including the lag measure. -/
theorem paperWigner_eq (f g : 𝓢(Vec n,ℂ)) (q p : Vec n) :
    paperWigner f g q p = wignerN f g q p := rfl

theorem schwartz_wignerPhase (f g : 𝓢(Vec n,ℂ)) (x : PhaseX n) :
    wignerPhase (f.toLp 2 volume) (g.toLp 2 volume) x =
      wignerN f g (qCoord x) (pCoord x) := by
  rw [wignerPhase,wigner_hilbert _ _ _ _ EventuallyEq.rfl EventuallyEq.rfl,
    wigner_hilbert f g _ _ (f.coeFn_toLp (p:=2) two_ne_zero volume)
      (g.coeFn_toLp (p:=2) two_ne_zero volume)]

theorem schwartz_wignerN_integrable (f g : 𝓢(Vec n,ℂ)) :
    Integrable (fun y : Pair n => wignerN f g y.1 y.2) volume := by
  let e := (coords n).prodCongr (coords n)
  have hm : MeasurePreserving e (volume.prod volume) (volume.prod volume) :=
    (coords_preserving n).prod (coords_preserving n)
  rw [Measure.volume_eq_prod]
  apply (hm.integrable_comp_emb e.measurableEmbedding).mp
  let H := correlationSchwartz (liftFromCoordinates n f) (liftFromCoordinates n g)
  let r := Module.finrank ℝ (REuclidean n)
  have hi := lagFourier_scaled_integrable H (r+1) (Nat.lt_succ_self _) physicalScale_ne_zero
  refine (hi.const_mul (((2*(Real.pi:ℂ))⁻¹)^r)).congr ?_
  filter_upwards with y
  exact physicalWigner_coords f g y.1 y.2

theorem schwartz_wignerPhase_integrable (f g : 𝓢(Vec n,ℂ)) :
    Integrable (wignerPhase (f.toLp 2 volume) (g.toLp 2 volume)) (phaseVolume n) := by
  have mp : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))
      (phaseVolume n) (volume : Measure (Pair n)) :=
    volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
  refine (mp.integrable_comp_of_integrable (schwartz_wignerN_integrable f g)).congr ?_
  exact Eventually.of_forall fun x => (schwartz_wignerPhase f g x).symm

def cutSymbol (E : Set (PhaseX n)) : Pair n → ℂ :=
  E.indicator (fun _ => (1:ℂ)) ∘ (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm

theorem paperPairing_cut (E : Set (PhaseX n)) (hE : MeasurableSet E) (f g : 𝓢(Vec n,ℂ)) :
    paperPairing (cutSymbol E) f g =
      ∫ x in E, wignerPhase (f.toLp 2 volume) (g.toLp 2 volume) x ∂phaseVolume n := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have mp : MeasurePreserving e (phaseVolume n) (volume.prod volume) :=
    volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
  unfold paperPairing
  rw [← mp.integral_comp', ← integral_indicator hE]
  apply integral_congr_ae
  filter_upwards with x
  change E.indicator (fun _ => (1:ℂ)) (e.symm (e x)) *
    paperWigner f g (qCoord x) (pCoord x) = _
  rw [e.symm_apply_apply,paperWigner_eq]
  by_cases hx : x ∈ E <;> simp [hx,schwartz_wignerPhase]

/-- Once a measurable cut has the L² bound on ordinary finite packet
sums, the same constant works on the physical Schwartz class. -/
theorem schwartz_cut_bound (E : Set (PhaseX n)) (hE : MeasurableSet E) (C : ℝ)
    (h : ∀ (S T : Finset (Fin n → ℂ)) (c : ↥S → ℂ) (e : ↥T → ℂ)
      (z : ↥S → Fin n → ℂ) (w : ↥T → Fin n → ℂ),
      ‖∫ x in E, wignerPhase (∑ i, c i • packetLp (z i)) (∑ j, e j • packetLp (w j)) x
        ∂phaseVolume n‖ ≤ C * ‖∑ i, c i • packetLp (z i)‖ * ‖∑ j, e j • packetLp (w j)‖)
    (f g : 𝓢(Vec n,ℂ)) :
    ‖∫ x in E, wignerPhase (f.toLp 2 volume) (g.toLp 2 volume) x ∂phaseVolume n‖ ≤
      C * ‖f.toLp 2 volume‖ * ‖g.toLp 2 volume‖ := by
  have hm : Measurable (cutSymbol E) :=
    (measurable_const.indicator hE).comp
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm.measurable
  have hb (x : Pair n) : ‖cutSymbol E x‖ ≤ 1 := by
    by_cases hx : (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm x ∈ E <;> simp [cutSymbol,hx]
  rw [← paperPairing_cut E hE]
  refine paperPairing_bound_of_packet_span n (cutSymbol E) hm 1 hb C ?_ f g
  intro F G hF hG
  obtain ⟨S,c,z,hz⟩ := normalizedSpan_L2 F hF
  obtain ⟨T,e,w,hw⟩ := normalizedSpan_L2 G hG
  rw [paperPairing_cut E hE,hz,hw]
  exact h S T c e z w

#print axioms schwartz_wignerPhase
#print axioms schwartz_wignerN_integrable
#print axioms schwartz_wignerPhase_integrable
#print axioms paperPairing_cut
#print axioms schwartz_cut_bound
#print axioms WignerPaperIFixedPacket.normalizedPacket_split
#print axioms WignerPaperIFixedPacket.paperPairing_continuous
#print axioms WignerPaperIFixedPacket.paperPairing_bound_of_packet_span
end Flandrin.FixedCount

