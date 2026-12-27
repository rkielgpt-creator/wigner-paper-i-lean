module
public import Headline
public import QuadraticOrder

@[expose] public section

/-!
# The unit Gaussian and both extremal Wigner masses

Theorem 1.1 of the integrated paper (Wigner source 37937ab3). The original
physical proof uses an unnormalised vacuum packet. Here its full squared
norm is recovered from the cut pairing, and the packet is rescaled. The
formula refers to the prescribed Williamson frame, with a separate theorem
starting from an arbitrary positive definite matrix.
-/

namespace Flandrin
open MeasureTheory Matrix Set
open scoped Matrix ComplexConjugate ComplexInnerProductSpace
noncomputable section

private theorem normalize_top_vector {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →L[ℂ] H) (v : H) (m : ℝ) (hp : 0 < m)
    (hn : ‖v‖ ^ 2 = m) (he : A v = (‖A‖ : ℂ) • v)
    (hl : ∀ f, ‖A f‖ = ‖A‖ * ‖f‖ → ∃ c : ℂ, f = c • v) :
    let g := (Real.sqrt m : ℂ)⁻¹ • v
    ‖g‖ = 1 ∧ A g = (‖A‖ : ℂ) • g ∧
      ∀ f, ‖A f‖ = ‖A‖ * ‖f‖ ↔ ∃ c : ℂ, f = c • g := by
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.mpr hp
  have hs' : (Real.sqrt m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  dsimp only
  refine ⟨?_, ?_, fun f => ⟨?_, ?_⟩⟩
  · rw [norm_smul, norm_inv, Complex.norm_of_nonneg hs.le, ← hn, Real.sqrt_sq (norm_nonneg _)]
    exact inv_mul_cancel₀ (by rw [← Real.sqrt_sq (norm_nonneg v), hn]; exact hs.ne')
  · rw [map_smul, he, smul_comm]
  · intro h
    obtain ⟨c, rfl⟩ := hl f h
    exact ⟨c * Real.sqrt m, by rw [smul_smul, mul_inv_cancel_right₀ hs']⟩
  · rintro ⟨c, rfl⟩
    rw [map_smul, map_smul, he, norm_smul, norm_smul, norm_smul,
      norm_smul, norm_smul, Complex.norm_of_nonneg (norm_nonneg A)]
    ac_rfl

private theorem two_unit_maxima {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →L[ℂ] H) (g : H) (W : H → ℂ)
    (hW : ∀ f, W f = ⟪f, A f⟫) (hg : ‖g‖ = 1) (he : A g = (‖A‖ : ℂ) • g)
    (hl : ∀ f, ‖A f‖ = ‖A‖ * ‖f‖ ↔ ∃ c : ℂ, f = c • g) :
    W g = (‖A‖ : ℂ) ∧
    IsGreatest ((fun f => (W f).re) '' {f | ‖f‖ = 1}) ‖A‖ ∧
    IsGreatest ((fun f => ‖W f‖) '' {f | ‖f‖ = 1}) ‖A‖ ∧
    ∀ f, ‖f‖ = 1 → ‖W f‖ = ‖A‖ → ∃ c : ℂ, ‖c‖ = 1 ∧ f = c • g := by
  have hw : W g = (‖A‖ : ℂ) := by
    rw [hW, he, inner_smul_right, inner_self_eq_norm_sq_to_K, hg]
    simp
  have hbound (f : H) (hf : ‖f‖ = 1) : ‖W f‖ ≤ ‖A f‖ := by
    rw [hW]
    simpa only [hf, one_mul] using norm_inner_le_norm (𝕜 := ℂ) f (A f)
  have hu (f : H) (hf : ‖f‖ = 1) : ‖W f‖ ≤ ‖A‖ :=
    (hbound f hf).trans ((A.le_opNorm f).trans_eq (by rw [hf, mul_one]))
  refine ⟨hw, ⟨⟨g, hg, ?_⟩, ?_⟩, ⟨⟨g, hg, ?_⟩, ?_⟩, ?_⟩
  · exact (congrArg Complex.re hw).trans (Complex.ofReal_re _)
  · rintro _ ⟨f, hf, rfl⟩
    exact (Complex.re_le_norm _).trans (hu f hf)
  · exact (congrArg norm hw).trans (Complex.norm_of_nonneg (norm_nonneg _))
  · rintro _ ⟨f, hf, rfl⟩
    exact hu f hf
  · intro f hf h
    have htop : ‖A f‖ = ‖A‖ * ‖f‖ :=
      le_antisymm (A.le_opNorm f) (by rw [hf, mul_one, ← h]; exact hbound f hf)
    obtain ⟨c, hc⟩ := (hl f).mp htop
    rw [hc, norm_smul, hg, mul_one] at hf
    exact ⟨c, hf, hc⟩

variable {d : ℕ}

private theorem scale_vacuum_wigner (v : PhysicalH d) (x : PhaseX d) :
    let g := (Real.sqrt (gramMass d) : ℂ)⁻¹ • v
    wignerPhase g g x = (gramMass d : ℂ)⁻¹ * wignerPhase v v x := by
  have hs : (Real.sqrt (gramMass d) : ℂ) ^ 2 = (gramMass d : ℂ) := by
    exact_mod_cast Real.sq_sqrt (gramMass_pos d).le
  dsimp only
  rw [literalHilbert, literalHilbert, map_smul, inner_smul_left, inner_smul_right,
    map_inv₀, Complex.conj_ofReal, ← hs, ← inv_pow, sq]
  ac_rfl

private theorem packet_zero_inner (d : ℕ) :
    ⟪packetLp (0 : Fin d → ℂ), packetLp 0⟫ = (gramMass d : ℂ) := by
  rw [packetLp_gram]
  simp [gramMass]

/-- The manuscript's angular-momentum convention: the exponent is the
negative squared Euclidean length of the vector S(z−m). -/
def unitGaussian (S : Matrix (JIx d) (JIx d) ℝ)
    (m : JIx d → ℝ) (x : PhaseX d) : ℂ :=
  ((Real.pi : ℂ)⁻¹) ^ d *
    (Real.exp (-(∑ i, (S *ᵥ (splitP d x - m)) i ^ 2)) : ℂ)

private theorem unitGaussian_coordinates (S : Matrix (JIx d) (JIx d) ℝ)
    (m : JIx d → ℝ) (x : PhaseX d) :
    unitGaussian S m x =
      let y := (splitP d).symm (-(S *ᵥ m)) + (splitP d).symm (S *ᵥ splitP d x)
      ((Real.pi : ℂ)⁻¹) ^ d *
        (Real.exp (-(∑ i, ((y i).1 ^ 2 + (y i).2 ^ 2))) : ℂ) := by
  dsimp only
  rw [unitGaussian, Matrix.mulVec_sub, sub_eq_neg_add, Fintype.sum_sum_type,
    Finset.sum_add_distrib]
  rfl

private theorem divide_gaussProf (x : PhaseX d) :
    (gramMass d : ℂ)⁻¹ * gaussProf x =
    ((Real.pi : ℂ)⁻¹) ^ d *
      (Real.exp (-(∑ i, ((x i).1 ^ 2 + (x i).2 ^ 2))) : ℂ) := by
  have hm : (gramMass d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (gramMass_pos d).ne'
  have he : (Real.sqrt Real.pi : ℂ) ^ d = (gramMass d : ℂ) := (Complex.ofReal_pow _ _).symm
  rw [gaussProf, div_pow, he, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel_left₀ hm, inv_pow]

private theorem physical_packet_norm_sq (v : PhysicalH d)
    (hinner : ⟪v, v⟫ = ⟪packetLp (0 : Fin d → ℂ), packetLp 0⟫) :
    ‖v‖ ^ 2 = gramMass d := by
  rw [packet_zero_inner, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow] at hinner
  exact Complex.ofReal_injective hinner

/-- For the unnormalised transported vacuum, comparing its expectation
with the corresponding diagonal one recovers its squared norm. Positivity
at the chosen threshold justifies cancelling the common eigenvalue. -/
private theorem transported_vacuum_norm {a : Fin (d+1) → ℝ} (ha : ∀ i, 0 < a i)
    {R : ℝ} (hR : 0 < R)
    (T : PhaseX (d+1) → PhaseX (d+1))
    (hm : MeasurePreserving T (phaseVolume (d+1)) (phaseVolume (d+1)))
    (hemb : MeasurableEmbedding T)
    (A : PhysicalH (d+1) →L[ℂ] PhysicalH (d+1)) (v : PhysicalH (d+1))
    (he : A v = (vacuumMass a R : ℂ) • v)
    (hW : ∀ x, wignerPhase v v x = gaussProf (T x))
    (hp : (∫ x in T ⁻¹' phaseCut (fun i => (a i)⁻¹) R,
      wignerPhase v v x ∂phaseVolume (d+1)) = ⟪v, A v⟫) :
    ‖v‖ ^ 2 = gramMass (d+1) := by
  obtain ⟨B, hB, _, hb, _⟩ := diagonal_physical_norm_unique a ha R hR
  have hsame : ⟪v, A v⟫ = ⟪packetLp 0, B (packetLp 0)⟫ := by
    rw [← hp, ← hB]
    simp_rw [hW, ← vacuum_wigner_physical]
    exact hm.setIntegral_preimage_emb hemb (wignerPhase (packetLp 0) (packetLp 0))
      (phaseCut (fun i => (a i)⁻¹) R)
  rw [he, hb, inner_smul_right, inner_smul_right] at hsame
  have hne := Complex.ofReal_ne_zero.mpr (vacuumMass_pos_lt_one a ha R hR).1.ne'
  exact physical_packet_norm_sq v (mul_left_cancel₀ hne hsame)

/-- All conclusions for a single physical ellipsoid and a specified frame.
The diagonal Wigner mass is complex-valued in the notation of the cross
pairing, so the signed maximum uses its real part. -/
structure UnitEllipsoid (E : Set (PhaseX d)) (r : Fin d → ℝ) (R : ℝ)
    (S : Matrix (JIx d) (JIx d) ℝ) (m : JIx d → ℝ)
    (A : PhysicalH d →L[ℂ] PhysicalH d) (g : PhysicalH d) : Prop where
  compact : IsCompact E
  pairing : ∀ F G, (∫ x in E, wignerPhase F G x ∂phaseVolume d) = ⟪G, A F⟫
  unique : ∀ B : PhysicalH d →L[ℂ] PhysicalH d, representsCut E B → B = A
  selfadjoint : IsSelfAdjoint A
  diagonal_real : ∀ f, (∫ x in E, wignerPhase f f x ∂phaseVolume d).im = 0
  probability : ‖A‖ = (expVector r).real {y | sumLaw y < R}
  positive : 0 < ‖A‖
  strict : ‖A‖ < 1
  unit : ‖g‖ = 1
  eigenvector : A g = (‖A‖ : ℂ) • g
  profile : ∀ x, wignerPhase g g x = unitGaussian S m x
  phase_unique : ∀ f, ‖f‖ = 1 → (∀ x, wignerPhase f f x = unitGaussian S m x) →
    ∃ c : ℂ, ‖c‖ = 1 ∧ f = c • g
  attainers : ∀ f, ‖A f‖ = ‖A‖ * ‖f‖ ↔ ∃ c : ℂ, f = c • g
  mass : (∫ x in E, wignerPhase g g x ∂phaseVolume d) = (‖A‖ : ℂ)
  signed_max : IsGreatest
    ((fun f => (∫ x in E, wignerPhase f f x ∂phaseVolume d).re) '' {f | ‖f‖ = 1}) ‖A‖
  absolute_max : IsGreatest
    ((fun f => ‖∫ x in E, wignerPhase f f x ∂phaseVolume d‖) '' {f | ‖f‖ = 1}) ‖A‖
  absolute_unique : ∀ f, ‖f‖ = 1 → ‖∫ x in E, wignerPhase f f x ∂phaseVolume d‖ = ‖A‖ →
    ∃ c : ℂ, ‖c‖ = 1 ∧ f = c • g

/-- Theorem 1.1 for every choice of Williamson coordinates in the paper.
The exponential rates can repeat and may be in any order. -/
theorem unit_ellipsoid_of_frame
    (Q : Matrix (JIx (d+1)) (JIx (d+1)) ℝ)
    (m : JIx (d+1) → ℝ) (R : ℝ) (hR : 0 < R)
    (r : Fin (d+1) → ℝ) (hr : ∀ i, 0 < r i)
    (S : Matrix (JIx (d+1)) (JIx (d+1)) ℝ)
    (hS : S ∈ symplecticGroup (Fin (d+1)) ℝ) (hQ : Q = Sᵀ * frameDiag r * S) :
    ∃ A g, UnitEllipsoid (centeredCut Q m R) r R S m A g := by
  let b := (splitP (d+1)).symm (-(S *ᵥ m))
  let T := affSymp b S hS
  let E := centeredCut Q m R
  have hE := centeredCut_eq Q m r S hS hQ R
  obtain ⟨A, v, hp, hN, he, hw, hl⟩ := oriented_physical_localization r hr R hR b S hS
  have hnorm := transported_vacuum_norm hr hR T (affSymp_preserving b S hS)
    (affSymp_emb b S hS) A v he hw (hp v v)
  have hpair (f g : PhysicalH (d+1)) :
      (∫ x in E, wignerPhase f g x ∂phaseVolume (d+1)) = ⟪g, A f⟫ := by
    rw [show E = _ from hE]
    exact hp f g
  have hrep : representsCut E A := fun f g _ => hpair f g
  have hK : IsCompact E := by
    rw [show E = _ from hE]
    let U := (sympP S hS).toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addLeft b)
    exact U.isCompact_preimage.mpr
      (phaseCut_compact (fun i => (r i)⁻¹) (fun i => inv_pos.mpr (hr i)) R hR.le)
  rw [← hN] at he hl
  let g := (Real.sqrt (gramMass (d+1)) : ℂ)⁻¹ • v
  obtain ⟨hunit, heig, hatt⟩ :=
    normalize_top_vector A v (gramMass (d+1)) (gramMass_pos _) hnorm he hl
  have hprofile (x : PhaseX (d+1)) : wignerPhase g g x = unitGaussian S m x := by
    dsimp only [g]
    rw [scale_vacuum_wigner, hw, divide_gaussProf, unitGaussian_coordinates]
    rfl
  let W := fun f : PhysicalH (d+1) => ∫ x in E, wignerPhase f f x ∂phaseVolume (d+1)
  obtain ⟨hmass, hmax, habs, hu⟩ :=
    two_unit_maxima A g W (fun f => hpair f f) hunit heig hatt
  obtain ⟨hpos, hlt⟩ := vacuumMass_pos_lt_one r hr R hR
  refine ⟨A, g, hK, hpair, fun _ h => representsCut_unique h hrep,
    representsCut_selfadjoint hrep, ?_, hN.trans (vacuumMass_prob r hr R hR),
    hpos.trans_eq hN.symm, hN.trans_lt hlt, hunit, heig, hprofile, ?_, hatt,
    hmass, hmax, habs, hu⟩
  · intro f
    have hr : conj (W f) = W f := by
      unfold W
      rw [← integral_conj]
      exact integral_congr_ae (Filter.Eventually.of_forall (fun x => wigner_conj_swap f f x))
    exact Complex.conj_eq_iff_im.mp hr
  intro f hf hwf
  apply hu f hf
  have hwg : W f = W g := by
    unfold W
    simp_rw [hwf, hprofile]
  rw [hwg, hmass, Complex.norm_of_nonneg (norm_nonneg A)]

/-- Bare matrix version, including existence of the symplectic frame. -/
theorem unit_ellipsoid_of_posDef
    (Q : Matrix (JIx (d+1)) (JIx (d+1)) ℝ) (hQ : Q.PosDef)
    (m : JIx (d+1) → ℝ) (R : ℝ) (hR : 0 < R) :
    ∃ (r : Fin (d+1) → ℝ) (S : Matrix (JIx (d+1)) (JIx (d+1)) ℝ),
      (∀ i, 0 < r i) ∧ S ∈ symplecticGroup (Fin (d+1)) ℝ ∧
      Q = Sᵀ * frameDiag r * S ∧ ∃ A g, UnitEllipsoid (centeredCut Q m R) r R S m A g := by
  obtain ⟨r, S, hr, hS, hframe⟩ := matrix_williamson Q hQ
  exact ⟨r, S, hr, hS, hframe, unit_ellipsoid_of_frame Q m R hR r hr S hS hframe⟩

#print axioms unit_ellipsoid_of_frame
#print axioms unit_ellipsoid_of_posDef

end
end Flandrin
