module
public import LocalShiftEstimate
public import SupplementGraphMoving

@[expose] public section

/-! High-energy estimate on a physical Hermite band. The remaining
input is a graph-domain description of the actual twice-shifted
evolution, with uniform ellipticity and derivative bounds. -/

noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV MeasureTheory Set
open scoped ComplexInnerProductSpace

variable {d : ℕ} {hd : 0 < d} {δ N R M P c : ℝ} {ψ : ℝ → ℂ}

/-- Data for the logarithmic differential of a shifted unitary. We
ask for the evolution equation only where integration by parts is used. -/
def ShiftDifferential (hd : 0 < d) (u : ℝ → PhysicalH d) (c R M : ℝ) : Prop :=
  ∃ (B : ℝ → GraphEquiv d) (T : ℝ → FockH d →L[ℝ] PhysicalH d),
    (∀ t, Resolves hd (B t) R) ∧
    (∀ t, HasDerivAt (fun s => (B s).toContinuousLinearMap) (T t) t) ∧
    Continuous T ∧ (∀ t, Symmetric hd (T t)) ∧ (∀ t, ‖T t‖ ≤ M) ∧
    (∀ t ∈ Icc (-4:ℝ) 4, ∃ x, embed hd x = u t ∧
      HasDerivAt u ((Complex.I * (c:ℂ)) • B t x) t)

theorem ShiftDifferential.inverse_window {u : ℝ → PhysicalH d}
    (h : ShiftDifferential hd u c R M) (hN : 0 < N)
    (v : PhysicalH d) (hv : ‖v‖ ≤ 1) (hband : Band N v) :
    InverseOnWindow u v c N (max R (M*R*R)) := by
  obtain ⟨B,T,hB,hD,hT,hs,hm,hu⟩ := h
  obtain ⟨z,dz,hc,hz,hzN,hdzN,hmove⟩ :=
    moving_inverse hd B T R M hB hD hT hs hm N hN v hv hband
  refine ⟨z,dz,hc.continuousOn,fun t ht =>
    ⟨hz t,(hzN t).trans (div_le_div_of_nonneg_right (le_max_left _ _) hN.le),
    (hdzN t).trans (div_le_div_of_nonneg_right (le_max_right _ _) hN.le),?_⟩⟩
  obtain ⟨x,hx,hdx⟩ := hu t ht
  refine ⟨_,hdx,?_⟩
  rw [inner_smul_right,hmove t x,hx]

theorem band_oscillatory_bound (hd : 0 < d)
    (hb : LocalBump ψ P) (U : ℝ → PhysicalH d ≃ₗᵢ[ℂ] PhysicalH d)
    (hU : ∀ v, Continuous (fun t => U t v)) (hN : 0 < N) (hδ : 0 < δ)
    (hR : 0 ≤ R) (v : PhysicalH d) (hv : ‖v‖ ≤ 1) (hband : Band N v)
    (hg : ∀ h k : ℝ, h ∈ Icc (-4:ℝ) 4 → k ∈ Icc (-4:ℝ) 4 →
      1 < N*|δ^3*h*k| → ShiftDifferential hd (twiceShift U h k v) (δ^3*h*k) R M)
    (freq : ℝ) :
    ‖∫ t, (ψ t * shiftCharacterDot (freq*δ) t) • U t v‖ ≤
      shiftLoss P (max R (M*R*R)) * (1+N*δ^3)^(-1/8:ℝ) :=
  hb.vdc U hU hN hδ (le_max_of_le_left hR) v hv
    (fun h k hh hk hhk => (hg h k hh hk hhk).inverse_window hN v hv hband) freq

#print axioms ShiftDifferential.inverse_window
#print axioms band_oscillatory_bound
end Flandrin.Graph
