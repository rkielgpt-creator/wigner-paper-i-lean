module
public import SupplementGraphTransport

@[expose] public section

/-! # The inverse test vector and its derivative on a physical energy band -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV
open scoped ComplexInnerProductSpace

variable {d : ℕ} {hd : 0 < d} {R M : ℝ} {B : GraphEquiv d}

theorem Resolves.inverse_norm (h : Resolves hd B R) :
    ‖B.symm.toContinuousLinearMap‖ ≤ R :=
  ContinuousLinearMap.opNorm_le_bound _ h.nonneg h.bound

theorem Resolves.forward (h : Resolves hd B R) :
    ‖(synth d).toContinuousLinearMap.comp B.symm.toContinuousLinearMap‖ ≤ R := by
  apply ContinuousLinearMap.opNorm_le_bound _ h.nonneg
  intro v
  change ‖synth d (B.symm v)‖ ≤ _
  rw [synth_norm]
  exact h.bound v

theorem Resolves.reverse (h : Resolves hd B R) (x : FockH d) :
    ‖embed hd (B.symm (synth d x))‖ ≤ R * ‖embed hd x‖ :=
  graph_inverse_reverse_norm_dot (embed hd) B (synth d).toContinuousLinearMap h.symmetric.real
    (synth_symmetric hd).real R h.forward x

theorem Resolves.band (h : Resolves hd B R) {N : ℝ} (hN : 0 < N)
    (v : PhysicalH d) (hv : ‖v‖ ≤ 1) (hband : Band N v) :
    ‖embed hd (B.symm v)‖ ≤ R/N :=
  energy_band_inverse_vector_dot (embed hd) B (synth d) h.symmetric.real (synth_symmetric hd).real
    N R hN h.forward v (embed_band hd hN v hv hband)

theorem Resolves.derivative_product (h : Resolves hd B R)
    {T : FockH d →L[ℝ] PhysicalH d} (hm : ‖T‖ ≤ M) :
    ‖T.comp B.symm.toContinuousLinearMap‖ ≤ M*R :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hm h.inverse_norm (norm_nonneg _) ((norm_nonneg _).trans hm))

theorem Resolves.transfer (h : Resolves hd B R) (v : PhysicalH d) (x : FockH d) :
    ⟪embed hd (B.symm v),B x⟫ = ⟪v,embed hd x⟫ := by
  have he := h.symmetric (B.symm v) x
  change ⟪embed hd (B.symm v),B x⟫ = ⟪B (B.symm v),embed hd x⟫ at he
  rw [B.apply_symm_apply] at he
  exact he

theorem moving_inverse (hd : 0 < d) (B : ℝ → GraphEquiv d)
    (T : ℝ → FockH d →L[ℝ] PhysicalH d) (R M : ℝ)
    (hB : ∀ t, Resolves hd (B t) R)
    (hD : ∀ t, HasDerivAt (fun s => (B s).toContinuousLinearMap) (T t) t)
    (hT : Continuous T) (hs : ∀ t, Symmetric hd (T t)) (hm : ∀ t, ‖T t‖ ≤ M)
    (N : ℝ) (hN : 0 < N) (v : PhysicalH d) (hv : ‖v‖ ≤ 1) (hband : Band N v) :
    ∃ z dz : ℝ → PhysicalH d, Continuous dz ∧ (∀ t, HasDerivAt z (dz t) t) ∧
      (∀ t, ‖z t‖ ≤ R/N) ∧ (∀ t, ‖dz t‖ ≤ (M*R)*R/N) ∧
      (∀ t x, ⟪z t,B t x⟫ = ⟪v,embed hd x⟫) := by
  let z := fun t => embed hd ((B t).symm v)
  let dz := fun t => embed hd (-((B t).symm (T t ((B t).symm v))))
  have hc : Continuous (fun t => (B t).symm.toContinuousLinearMap) :=
    continuous_iff_continuousAt.mpr fun t =>
      (graph_inverse_derivative_dot B t (T t) (hD t)).continuousAt
  have hd' (t : ℝ) : HasDerivAt z (dz t) t := by
    have hi := graph_inverse_derivative_dot B t (T t) (hD t)
    have hit := hi.clm_apply (hasDerivAt_const t v)
    have hj := (embed hd).hasFDerivAt.comp_hasDerivAt t hit
    simpa [z,dz,Function.comp_def] using hj
  refine ⟨z,dz,?_,hd',fun t => (hB t).band hN v hv hband,?_,fun t => (hB t).transfer v⟩
  · exact (embed hd).continuous.comp
      (hc.clm_apply (hT.clm_apply (hc.clm_apply (continuous_const (y := v))))).neg
  · intro t
    obtain ⟨u,hu,hb⟩ := energy_band_inverse_derivative_dot (embed hd) B (synth d)
      t (T t) (hD t) (hB t).symmetric.real (hs t).real (synth_symmetric hd).real
      N R (M*R) hN (hB t).forward ((hB t).derivative_product (hm t)) v
      (embed_band hd hN v hv hband)
    exact ((congrArg norm ((hd' t).unique hu)).le).trans hb

#print axioms Resolves.forward
#print axioms Resolves.reverse
#print axioms moving_inverse
end Flandrin.Graph
