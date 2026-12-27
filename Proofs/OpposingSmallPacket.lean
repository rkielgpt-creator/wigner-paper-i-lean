module
public import OpposingSmallPhase

@[expose] public section

/-! Apply the quadratic cutoff estimate to each column of the
small-output block. A shell multiplier kills the low component. -/
noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Filter FourierTransform Real Topology LineDeriv Set Metric
open scoped SchwartzMap RealInnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι : Type*} [Fintype ι] {z a c γ L r R s A : ℝ} {y : V}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem phase_continuous (z a c γ : ℝ) (y : V) : Continuous (phase z a c γ y) := by
  unfold phase
  fun_prop

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem packet_cont (z a c γ L : ℝ) (y : V) (H : 𝓢(V,ℂ)) :
    Continuous (packet (phase z a c γ y) L H) :=
  (wave_continuous.comp (continuous_const.mul (phase_continuous z a c γ y))).mul H.continuous

theorem packet_int (z a c γ L : ℝ) (y : V) (H : 𝓢(V,ℂ)) :
    Integrable (packet (phase z a c γ y) L H) := by
  refine H.integrable.norm.mono' (packet_cont z a c γ L y H).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by simp [packet,norm_wave]

theorem packet_lp (z a c γ L : ℝ) (y : V) (H : 𝓢(V,ℂ)) :
    MemLp (packet (phase z a c γ y) L H) 2 := by
  refine (H.memLp 2 two_ne_zero volume).of_le
    (packet_cont z a c γ L y H).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by simp [packet,norm_wave]

def column (z a c γ L : ℝ) (y : V) (H : 𝓢(V,ℂ)) : Space V :=
  (packet_lp z a c γ L y H).toLp _

variable {T : Space V →L[ℂ] Space V}

theorem Shell.column_bound (h : Shell L r T) (hr : 0 < r) (hL : 1 ≤ L)
    (b : OrthonormalBasis ι ℝ V) (ha : |a| ≤ A) (n : ℕ) (H : 𝓢(V,ℂ))
    (hx : ∀ x ∈ tsupport (H : V → ℂ), ‖x‖ ≤ s) (hy : ‖y‖ ≤ R)
    (hg : 2 * |a| * s + |γ| * R < π*r) (z c : ℝ) :
    ‖T (column z a c γ L y H)‖ ≤
      cost b A n (low V hr) * L^(-(n:ℤ)) * jet b n H := by
  have hp := packet_lp z a c γ L y H
  have hq := phase_quad b z a c γ y
  have hf := low_flat hr hx hy hg
  have he := cutoff_memLp hq (grad_continuous _ _ _) (quad_continuous b _)
    (zero_lt_one.trans_le hL) (low V hr) H
  have hm := hp.sub he
  rw [sub_sub_cancel] at hm
  have hk := h.kill (low_out hr) (packet_cont z a c γ L y H) (packet_int z a c γ L y H) hm
  have hb := quadratic_cutoff b hq (grad_continuous _ _ _) ((abs_nonneg _).trans ha)
    (coeff_le ha) n _ _ hf hL
  rw [ltwo_eq (hp.sub hm),hp.toLp_sub hm] at hb
  refine le_trans ?_ hb
  have t := h.bound (hp.toLp _ - hm.toLp _)
  rw [map_sub,hk,sub_zero] at t
  exact t

#print axioms Shell.column_bound
end Flandrin.OpposingCutoff.Small
