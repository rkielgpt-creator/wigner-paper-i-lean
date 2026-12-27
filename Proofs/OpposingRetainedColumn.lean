module
public import OpposingRetainedGradient

@[expose] public section

/-! Apply the annular multiplier to each actual normalized column.
The weak kernel integral keeps the whole detuning support together. -/
noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Filter FourierTransform Real Set InverseCutoff OpposingGlobal OpposingGlobal.Swap
open Wigner.Opposing.Tube OpposingTemporal.Stationary.Low Topology
open scoped SchwartzMap ComplexInnerProductSpace Real ContDiff

variable {δ A s T M q ε u v d γ z t C J : ℝ} {ι : Type*} [Fintype ι]

def outputDefect (hM : 0 < M) (ε q u v : ℝ) :=
  ContinuousLinearMap.id ℂ (Space Four) -
    normalized (scaler 4 hM) (outputProjection ε M q u v)

theorem OutputWindow.column (hw : OutputWindow ε s T δ A d u v)
    (hM : 0 < M) (hq : 0 < q) (hq' : q ≤ d) (hL : 1 ≤ M*q)
    (hz : z ∈ times) (ht : 0 < t) (hg : |gamma (paperB ε) (q*z) t| ≤ d)
    {y : Four} (hy : ‖y‖ ≤ 2*T) (b : OrthonormalBasis ι ℝ Four) (n : ℕ)
    (H : 𝓢(Four,ℂ)) (hx : ∀ x ∈ tsupport (H : Four → ℂ), s/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2*T) :
    ‖outputDefect hM ε q u v (Small.column z (alpha (paperB ε) (q*z) t/q)
      (q*beta (paperB ε) (q*z) t) (gamma (paperB ε) (q*z) t) (M*q) y H)‖ ≤
      cost b A n (outputProfile u ε hw.outer) * (M*q)^(-(n:ℤ)) * jet b n H := by
  let α := alpha (paperB ε) (q*z) t/q
  let ϒ := gamma (paperB ε) (q*z) t
  let c := q*beta (paperB ε) (q*z) t
  have ha := (hw.separation q z t hq hq' hz ht hg).1
  have hp := packet_lp z α c ϒ (M*q) y H
  have hq₀ := phase_quad b z α c ϒ y
  have hf := hw.flat hq hq' hz ht hg hy H hx
  have he := cutoff_memLp hq₀ (grad_continuous _ _ _) (quad_continuous b _)
    (mul_pos hM hq) (outputProfile u ε hw.outer) H
  have hm := hp.sub he
  rw [sub_sub_cancel] at hm
  have hk := outputProjection_column hM hq u ε hw.outer
    (packet_cont z α c ϒ (M*q) y H) (packet_int z α c ϒ (M*q) y H) hp hm
  have hb := quadratic_cutoff b hq₀ (grad_continuous _ _ _) ((abs_nonneg _).trans ha)
    (coeff_le ha) n _ _ hf hL
  rw [ltwo_eq (hp.sub hm),hp.toLp_sub hm,← hk] at hb
  exact hb

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {B : Space Four →L[ℂ] Space Four} {b : OrthonormalBasis ι ℝ Four}
  {Z t₀ : Ω → ℝ} {E : Ω → ℂ} {W : Ω → Four → Four → ℂ}
  {H : Ω → Four → 𝓢(Four,ℂ)}

theorem OutputWindow.defect (hw : OutputWindow ε s T δ A d u v)
    (hM : 0 < M) (hq : 0 < q) (hq' : q ≤ d) (hL : 1 ≤ M*q)
    (h : DampedPairing ν (paperB ε) M q (2*T) Z t₀ E W B)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hz : ∀ w, Z w ∈ times) (ht : ∀ w, 0 < t₀ w)
    (hg : ∀ w, |gamma (paperB ε) (q*Z w) (t₀ w)| ≤ d)
    (he : ∀ w, ‖E w‖ ≤ C * (M*q)^2)
    (ha : Attached (paperB ε) M q (2*T) Z t₀ H W)
    (hx : ∀ w y, ‖y‖ ≤ 2*T → ∀ x ∈ tsupport (H w y : Four → ℂ), s/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2*T)
    (hj : ∀ w y, ‖y‖ ≤ 2*T → jet b 3 (H w y) ≤ J) :
    ‖(outputDefect hM ε q u v).comp B‖ ≤
      C * cost b A 3 (outputProfile u ε hw.outer) * J * windowNorm Four (2*T) *
        ν.real univ * ((M*q)^2 * (M*q)^(-((3:ℕ):ℤ))) := by
  have hr := h.represents (paperB_pos ε) hM hq (fun w => times_pos (hz w)) ht ha
  have hK := cost_nonneg b hA 3 (outputProfile u ε hw.outer)
  have hW := windowNorm_nonneg (V := Four) (2*T)
  have hv : 0 ≤ ν.real univ := measureReal_nonneg
  let D := cost b A 3 (outputProfile u ε hw.outer) * (M*q)^(-((3:ℕ):ℤ)) * J
  have hd : 0 ≤ D := by unfold D; positivity
  apply pairing_op_bound _ (by positivity)
  intro f g
  rw [ContinuousLinearMap.comp_apply,← ContinuousLinearMap.adjoint_inner_left,hr]
  refine (norm_integral_le_of_norm_le_const (C := C*(M*q)^2 *
    ((‖g‖ * D) * (windowNorm Four (2*T) * ‖f‖))) (ae_of_all _ fun w => ?_)).trans ?_
  · rw [norm_mul]
    refine mul_le_mul (he w) ?_ (norm_nonneg _) (by positivity)
    refine pair_column_bound f g (outputDefect hM ε q u v)
      (fun y => Small.column (Z w) _ _ _ (M*q) y (H w y)) hd ?_
    intro y hy
    exact (hw.column hM hq hq' hL (hz w) (ht w) (hg w) hy b 3 (H w y) (hx w y hy)).trans
      (mul_le_mul_of_nonneg_left (hj w y hy) (by positivity))
  · unfold D
    exact le_of_eq (by ring)

end Flandrin.OpposingCutoff.Small
