module
public import FixedPacketWignerContinuityDot
public import FixedPacketGaussianDot

@[expose] public section

noncomputable section
namespace WignerPaperIFixedPacket
open scoped SchwartzMap ComplexConjugate
open MeasureTheory Filter Set Real Complex
open scoped FourierTransform ContDiff Topology BigOperators RealInnerProductSpace

def coords (d : ℕ) : REuclidean d ≃ᵐ (Fin d→ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin d→ℝ)).symm

theorem coords_preserving (d : ℕ) : MeasurePreserving (coords d) :=
  EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)

def liftFromCoordinates (d : ℕ) :
    𝓢(Fin d→ℝ,ℂ) →L[ℂ] 𝓢(REuclidean d,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin d))

/-- This is the literal lag integral and physical momentum convention of
WignerN.wignerN and of manuscript (1.1), with the same prefactor. -/
def paperWigner {d : ℕ} (f g : 𝓢(Fin d→ℝ,ℂ)) (q p : Fin d→ℝ) : ℂ :=
  (1/(2*(Real.pi:ℂ)))^d * ∫ y : Fin d→ℝ,
    Complex.exp (∑ i, -(Complex.I*(y i:ℂ)*(p i:ℂ))) *
      f (fun i=>q i+y i/2) * conj (g (fun i=>q i-y i/2))

theorem physicalWigner_coords {d : ℕ} (f g : 𝓢(Fin d→ℝ,ℂ))
    (q p : REuclidean d) :
    physicalWigner (liftFromCoordinates d f) (liftFromCoordinates d g) q p =
      paperWigner f g (coords d q) (coords d p) := by
  rw [physicalWigner_integral, paperWigner]
  simp only [finrank_euclideanSpace, Fintype.card_fin, one_div (2 * (Real.pi:ℂ))]
  congr 1
  rw [← (coords_preserving d).integral_comp' (f:=coords d)]
  apply integral_congr_ae
  filter_upwards with y
  have hExp : -(Complex.I) * (inner ℝ y p:ℂ) =
      ∑ i, -(Complex.I*((coords d y) i:ℂ)*((coords d p) i:ℂ)) := by
    rw [PiLp.inner_apply, Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [coords]
    ring
  rw [hExp]
  have hplus : EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin d) (q+(1/2:ℝ)•y) =
      (fun i => (coords d q) i + (coords d y) i / 2) := by
    ext i
    change (q i+(1/2:ℝ)*y i) = q i+y i / 2
    ring
  have hminus : EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin d) (q-(1/2:ℝ)•y) =
      (fun i => (coords d q) i - (coords d y) i / 2) := by
    ext i
    change (q i-(1/2:ℝ)*y i) = q i-y i / 2
    ring
  change _ * f (EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin d) (q+(1/2:ℝ)•y)) *
    conj (g (EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin d) (q-(1/2:ℝ)•y))) = _
  rw [hplus,hminus]

def paperPairing {d : ℕ} (a : (Fin d→ℝ)×(Fin d→ℝ)→ℂ)
    (f g : 𝓢(Fin d→ℝ,ℂ)) : ℂ :=
  ∫ x : (Fin d→ℝ)×(Fin d→ℝ), a x * paperWigner f g x.1 x.2 ∂volume.prod volume

theorem paperPairing_eq {d : ℕ} (a : (Fin d→ℝ)×(Fin d→ℝ)→ℂ)
    (f g : 𝓢(Fin d→ℝ,ℂ)) :
    paperPairing a f g =
      physicalPairing (a ∘ (coords d).prodCongr (coords d))
        (liftFromCoordinates d f) (liftFromCoordinates d g) := by
  unfold paperPairing physicalPairing
  have hm : MeasurePreserving ((coords d).prodCongr (coords d)) (volume.prod volume) (volume.prod volume) :=
    (coords_preserving d).prod (coords_preserving d)
  rw [← hm.integral_comp']
  apply integral_congr_ae
  filter_upwards with z
  change a (coords d z.1,coords d z.2) * paperWigner f g (coords d z.1) (coords d z.2) = _
  rw [physicalWigner_coords]
  rfl

theorem paperPairing_continuous {d : ℕ} (a : (Fin d→ℝ)×(Fin d→ℝ)→ℂ)
    (ha : Measurable a) (B : ℝ) (hB : ∀ x, ‖a x‖ ≤ B) :
    Continuous (fun fg : 𝓢(Fin d→ℝ,ℂ)×𝓢(Fin d→ℝ,ℂ) => paperPairing a fg.1 fg.2) := by
  have hm : Continuous (fun p : 𝓢(Fin d→ℝ,ℂ) × 𝓢(Fin d→ℝ,ℂ) =>
      (liftFromCoordinates d p.1, liftFromCoordinates d p.2)) :=
    ((liftFromCoordinates d).continuous.comp continuous_fst).prodMk
      ((liftFromCoordinates d).continuous.comp continuous_snd)
  have ht := physicalPairing_continuous (a ∘ (coords d).prodCongr (coords d))
    (ha.comp ((coords d).prodCongr (coords d)).measurable) B
    (fun x => hB _)
  simp_rw [paperPairing_eq]
  simpa only [Function.comp_def] using ht.comp hm

/-- The repeated product packet belongs to the exact mixed
oscillator/remaining-variable family in supplement §1.6. -/
theorem normalizedPacket_split (r n : ℕ) (u : Fin (r+n)→ℂ) (x : Fin (r+n)→ℝ) :
    normalizedPacket (r+n) u x =
      normalizedPacket r (fun i => u (Fin.castAdd n i)) (fun i=>x (Fin.castAdd n i)) *
      normalizedPacket n (fun j => u (Fin.natAdd r j)) (fun j=>x (Fin.natAdd r j)) := by
  simp only [normalizedPacket_apply]
  exact Fin.prod_univ_add _

/-- The exact analytic extension step used in the fixed-count proof.
The assumed estimate is only on the finite packet span, not on all
Schwartz functions. The symbol is merely bounded and measurable.
No bounded Weyl operator or Hilbert-space density is used to extend it. -/
theorem paperPairing_bound_of_packet_span (d : ℕ)
    (a : (Fin d→ℝ)×(Fin d→ℝ)→ℂ) (ha : Measurable a) (B : ℝ)
    (hB : ∀ x, ‖a x‖ ≤ B) (C : ℝ)
    (h : ∀ f g : 𝓢(Fin d→ℝ,ℂ),
      f ∈ Submodule.span ℂ (range (normalizedPacket d)) →
      g ∈ Submodule.span ℂ (range (normalizedPacket d)) →
      ‖paperPairing a f g‖ ≤ C * ‖f.toLp 2 volume‖ * ‖g.toLp 2 volume‖) :
    ∀ f g : 𝓢(Fin d→ℝ,ℂ),
      ‖paperPairing a f g‖ ≤ C * ‖f.toLp 2 volume‖ * ‖g.toLp 2 volume‖ := by
  let S : Set 𝓢(Fin d→ℝ,ℂ) := ↑(Submodule.span ℂ (range (normalizedPacket d)))
  let T : Set (𝓢(Fin d→ℝ,ℂ)×𝓢(Fin d→ℝ,ℂ)) := {p |
    ‖paperPairing a p.1 p.2‖ ≤ C * ‖p.1.toLp 2 volume‖ * ‖p.2.toLp 2 volume‖}
  have hLp : Continuous fun f : 𝓢(Fin d→ℝ,ℂ) => f.toLp 2 volume :=
    (SchwartzMap.toLpCLM ℂ ℂ 2 volume).continuous
  have hclosed : IsClosed T := isClosed_le (paperPairing_continuous a ha B hB).norm
    ((continuous_const.mul (hLp.comp continuous_fst).norm).mul (hLp.comp continuous_snd).norm)
  have hST : S ×ˢ S ⊆ T := fun p hp => h p.1 p.2 hp.1 hp.2
  have hd : Dense (S ×ˢ S) := (normalizedPacket_dense d).prod (normalizedPacket_dense d)
  intro f g
  exact hclosed.closure_subset_iff.mpr hST (show (f,g) ∈ closure (S ×ˢ S) by rw [hd.closure_eq]; simp)

end WignerPaperIFixedPacket
end
