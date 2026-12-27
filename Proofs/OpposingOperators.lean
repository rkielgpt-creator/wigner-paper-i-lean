module
public import OpposingVacua
public import ShearGeometry
public import Mass
public import Localization

@[expose] public section

/-! Supplement, Proposition 3.2. The two physical operators cannot
commute. Their simple top eigenlines are distinct and nonorthogonal. -/
noncomputable section
namespace Flandrin
open MeasureTheory Complex Set
open scoped ComplexInnerProductSpace

private theorem noncommute_of_top_lines {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B : H →L[ℂ] H}
    {a b : ℝ} {u v : H} (ha : 0 < a) (hb : 0 < b)
    (hau : A u = (a:ℂ) • u) (hbv : B v = (b:ℂ) • v)
    (hua : ∀ f, ‖A f‖ = a*‖f‖ → ∃ c : ℂ, f = c • u)
    (hvb : ∀ f, ‖B f‖ = b*‖f‖ → ∃ c : ℂ, f = c • v)
    (hB : IsSelfAdjoint B) (hN : ⟪u,v⟫ ≠ 0) (hD : ¬ ∃ c : ℂ, u = c • v) :
    ¬ Commute A B := by
  intro h
  have hAB : A (B u) = B (A u) := DFunLike.congr_fun h.eq u
  obtain ⟨c,hc⟩ := hua (B u) (by
    rw [hAB,hau,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha])
  have had : B.adjoint = B := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact hB
  have he := ContinuousLinearMap.adjoint_inner_left B u v
  rw [had,hbv,hc,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at he
  have hc' : (b:ℂ) = c := mul_right_cancel₀ (fun h => hN (by
    rw [← inner_conj_symm, h, map_zero])) he
  apply hD
  exact hvb u (by rw [hc,← hc',norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb])

def opposingLift (d : ℕ) (h : ℝ) : PhysicalH d ≃ₗᵢ[ℂ] PhysicalH d :=
  (quarterTurn d).symm.trans ((chirpUnitary (opposingChirp d h)).trans (quarterTurn d))

theorem opposingLift_vacuum (d : ℕ) (h : ℝ) :
    opposingLift d h (packetLp 0) = quarterTurn d (opposingVacuum d h) := by
  have hv : (quarterTurn d).symm (packetLp 0) = packetLp 0 := by
    apply (quarterTurn d).injective
    rw [LinearIsometryEquiv.apply_symm_apply,quarterTurn_packet]
    have hz : turnParam (0 : Fin d → ℂ) = 0 := by ext; simp [turnParam]
    rw [hz]
  unfold opposingLift
  simp only [LinearIsometryEquiv.trans_apply, hv]
  rfl

theorem opposingLift_wigner {d : ℕ} (h : ℝ) (u v : PhysicalH d) (x : PhaseX d) :
    wignerPhase (opposingLift d h u) (opposingLift d h v) x =
      wignerPhase u v (tiltPhase h x) := by
  have hs (i j : Fin d) : opposingChirp d h i j = opposingChirp d h j i := by
    simp [opposingChirp, eq_comm]
  have he : -qCoord x - Bvec (opposingChirp d h) (pCoord x) = -qCoord (tiltPhase h x) := by
    ext i
    simp [Bvec,opposingChirp,ite_mul,qCoord,pCoord,tiltPhase]
    <;> ring
  unfold wignerPhase opposingLift
  simp only [LinearIsometryEquiv.trans_apply]
  rw [wigner_quarterTurn, wigner_chirp_hilbert _ hs, he]
  simpa only [LinearIsometryEquiv.apply_symm_apply,show pCoord (tiltPhase h x) = pCoord x from rfl] using
    (wigner_quarterTurn ((quarterTurn d).symm u) ((quarterTurn d).symm v)
      (qCoord (tiltPhase h x)) (pCoord (tiltPhase h x))).symm


theorem tilted_operator {d : ℕ} (h : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ A : PhysicalH (d+1) →L[ℂ] PhysicalH (d+1),
    representsCut (tiltPhase h ⁻¹' phaseCut (fun _ => 1) R) A ∧
    ‖A‖ = vacuumMass (fun _ : Fin (d+1) => 1) R ∧
    A (quarterTurn _ (opposingVacuum (d+1) h)) =
      (vacuumMass (fun _ : Fin (d+1) => 1) R:ℂ) • quarterTurn _ (opposingVacuum (d+1) h) ∧
    ∀ f, ‖A f‖ = vacuumMass (fun _ : Fin (d+1) => 1) R * ‖f‖ →
      ∃ c : ℂ, f = c • quarterTurn _ (opposingVacuum (d+1) h) := by
  let a : Fin (d+1) → ℝ := fun _ => 1
  have ha : ∀ i, 0 < a i := fun _ => one_pos
  let T := @tiltPhase (d+1) h
  let U := opposingLift (d+1) h
  have ht : (⇑(sympP _ (tilt_symplectic (d+1) h))) = T := funext (tilt_phase_eq h)
  have hm : MeasurePreserving T (phaseVolume (d+1)) (phaseVolume (d+1)) := by
    rw [← ht]; exact sympP_preserving _ _
  have he : MeasurableEmbedding T := by
    rw [← ht]
    exact (sympP _ (tilt_symplectic _ h)).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hU (F G : PhysicalH (d+1)) x : wignerPhase (U F) (U G) x = wignerPhase F G (T x) :=
    opposingLift_wigner h F G x
  obtain ⟨A,hA,hN,hv,hu⟩:=diagonal_physical_norm_unique a ha R hR
  let L:PhysicalH (d+1)→L[ℂ]PhysicalH (d+1):=(U:PhysicalH (d+1)→L[ℂ]PhysicalH (d+1)).comp (A.comp (U.symm:PhysicalH (d+1)→L[ℂ]PhysicalH (d+1)))
  have hl (f:PhysicalH (d+1)) : L f=U (A (U.symm f)) := rfl
  refine ⟨L,?_,?_,?_,?_⟩
  · intro F G _
    have hw (x) : wignerPhase F G x=wignerPhase (U.symm F) (U.symm G) (T x) := by simpa using hU (U.symm F) (U.symm G) x
    simp_rw [hw]
    rw [hm.setIntegral_preimage_emb he (wignerPhase (U.symm F) (U.symm G)),show phaseCut (fun _ : Fin (d+1) => 1) R = phaseCut (fun i => (a i)⁻¹) R by simp [a],hA,hl]
    simpa using (U.inner_map_map (U.symm G) (A (U.symm F))).symm
  · calc
      _=‖A.comp (U.symm:PhysicalH (d+1)→L[ℂ]PhysicalH (d+1))‖ := ContinuousLinearMap.opNorm_linearIsometryEquiv_comp U _
      _=‖A‖ := ContinuousLinearMap.opNorm_comp_linearIsometryEquiv A U.symm
      _=_ := hN
  · rw [← opposingLift_vacuum]
    change L (U (packetLp 0)) = _ • U (packetLp 0)
    rw [hl,U.symm_apply_apply,hv,U.map_smul]
  · intro f h
    rw [hl,U.norm_map] at h
    obtain ⟨c,hc⟩:=hu (U.symm f) (by simpa using h)
    rw [← opposingLift_vacuum]
    exact ⟨c, by simpa using congrArg U hc⟩

theorem opposing_operator_noncommutation (d : ℕ) (hd : 0 < d) {e R : ℝ}
    (he : 0 < e) (hR : 0 < R) :
    ∃ A B : PhysicalH d →L[ℂ] PhysicalH d,
      representsCut (tiltPhase (e/2) ⁻¹' phaseCut (fun _ => 1) R) A ∧
      representsCut (tiltPhase (-(e/2)) ⁻¹' phaseCut (fun _ => 1) R) B ∧
      0 < ‖A‖ ∧ ‖A‖ < 1 ∧ 0 < ‖B‖ ∧ ‖B‖ < 1 ∧ ¬ Commute A B := by
  cases d with
  | zero => exact False.elim (lt_irrefl 0 hd)
  | succ d =>
    obtain ⟨A,hA,ha,hau,hua⟩ := tilted_operator (d:=d) (e/2) hR
    obtain ⟨B,hB,hb,hbv,hvb⟩ := tilted_operator (d:=d) (-(e/2)) hR
    obtain ⟨hp,hl⟩ := vacuumMass_pos_lt_one (fun _ : Fin (d+1) => 1) (fun _ => one_pos) R hR
    refine ⟨A,B,hA,hB,ha.symm ▸ hp,ha.symm ▸ hl,hb.symm ▸ hp,hb.symm ▸ hl,?_⟩
    apply noncommute_of_top_lines hp hp hau hbv hua hvb (representsCut_selfadjoint hB)
    · rw [LinearIsometryEquiv.inner_map_map]
      exact opposing_vacuum_overlap _ _
    · rintro ⟨c,hc⟩
      rw [← map_smul] at hc
      exact opposing_vacua_distinct _ hd (half_pos he) ⟨c,(quarterTurn _).injective hc⟩

#print axioms opposingLift_wigner
#print axioms tilted_operator
#print axioms opposing_operator_noncommutation
end Flandrin
