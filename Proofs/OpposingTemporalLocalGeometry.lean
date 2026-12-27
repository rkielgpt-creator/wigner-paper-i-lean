module
public import OpposingTemporalLocalModel

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology

variable {a b c d z₀ z₁ r μ A ε η T : ℝ} {ι : Type}
  {q : Setup a b c d z₀ z₁ r μ A} {ρ : ι → ℝ} {α γ : ι → ℝ → ℝ} {φ : ι → ℝ → ℝ → ℝ}

namespace Data

variable (h : Data q ρ α γ φ ε η)
include h

theorem extendsA (i : ι) {z : ℝ} (hz : z ∈ Icc z₀ z₁) :
    q.timeExt (α i) z = α i z := h.alpha.ext_eq q.timeMap i hz

theorem extendsC (i : ι) {z : ℝ} (hz : z ∈ Icc z₀ z₁) :
    q.timeExt (γ i) z = γ i z := h.gamma.ext_eq q.timeMap i hz

omit h in
theorem extendsF (q : Setup a b c d z₀ z₁ r μ A) (φ : ι → ℝ → ℝ → ℝ) (i : ι) {w t : ℝ} (hw : w ∈ Icc a b) (ht : t ∈ Icc c d) :
    q.fieldExt (φ i) t w = φ i t w := by
  change q.planeMap.cut (t,w) * φ i t w = _
  rw [q.planeMap.full t ht w hw,one_mul]

theorem physical_data (i : ι) :
    LocalPhase a b c d z₀ z₁ μ (q.M η) (q.cost*ε) (ρ i)
      (q.timeExt (α i)) (q.timeExt (γ i)) (q.fieldExt (φ i)) :=
  ⟨(h.model i).smoothA,(h.model i).smoothC,h.smoothF i,q.lower,q.M_nn h.curve_nn,
    mul_nonneg (zero_le_one.trans q.cost_one) h.phase_nn,
    h.small.trans_lt (half_lt_self (sq_pos_of_pos q.lower)),fun z _ => h.slope i z,
    fun _ hw z _ _ ht => h.curve i z (q.t_abs (collar.inside q.margin ht))
      (q.w_abs (collar.inside q.margin hw)),fun w _ t _ => (h.field_bound i w t).2⟩

theorem bounded (i : ι) {z : ℝ} (hz : z ∈ Icc z₀ z₁) :
    |q.timeExt (α i) z| ≤ A := by
  rw [h.extendsA i hz]
  exact h.valueA i _ (collar.inside q.margin hz)

theorem output : ∃ N, 0 ≤ N ∧ ∀ i, outputBounds (q.timeExt (α i)) (q.fieldExt (φ i))
    a b c d z₀ z₁ (q.R ε) N := by
  obtain ⟨N,hN,hn⟩ := h.global_field.du.du.du.value
  refine ⟨max (q.cost*ε) N,hN.trans (le_max_right _ _),fun i w _ z hz t _ =>
    ⟨?_,(h.field_bound i w t).2.trans (le_max_left _ _),?_⟩⟩
  · refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    refine (add_le_add (h.bounded i hz) (h.field_bound i w t).1).trans ?_
    unfold Setup.R
    linarith
  · rw [← Real.norm_eq_abs]
    exact (hn i (t,w) (mem_univ _)).trans (le_max_right _ _)

theorem enlargement (i : ι) :
    Enlargement (q.timeExt (α i)) (q.timeExt (γ i)) (q.fieldExt (φ i)) (ρ i)
      a b (-q.extent) q.extent (z₀-q.shift ε) (z₁+q.shift ε) (q.R ε) := by
  have h₀ := q.shift_nn h.phase_nn
  have h₁ : μ*q.shift ε = q.R ε+1+A+q.cost*ε := by
    unfold Setup.shift
    exact mul_div_cancel₀ _ q.lower.ne'
  have grow := mul_sub_le_image_sub_of_le_deriv ((h.model i).smoothA.differentiable
    (by simp)) (h.slope i)
  refine ⟨?_,?_,fun z _ _ hw => abs_le.mp (h.position i z hw)⟩
  · intro w _
    have hg := grow (sub_le_self z₀ h₀)
    have hv := (abs_le.mp (h.bounded i (left_mem_Icc.mpr q.time))).2
    have hd := (abs_le.mp (h.field_bound i w
      (energyCoord (q.timeExt (α i)) (q.timeExt (γ i)) (ρ i) (z₀-q.shift ε) w)).1).1
    unfold reduced
    linarith
  · intro w _
    have hg := grow (le_add_of_nonneg_right h₀ : z₁ ≤ z₁+q.shift ε)
    have hv := (abs_le.mp (h.bounded i (right_mem_Icc.mpr q.time))).1
    have hd := (abs_le.mp (h.field_bound i w
      (energyCoord (q.timeExt (α i)) (q.timeExt (γ i)) (ρ i) (z₁+q.shift ε) w)).1).2
    unfold reduced
    linarith

theorem rectangle (g : Scaled q ρ φ η T) (i : ι) :
    Rectangle a b c d z₀ z₁ (-q.extent) q.extent (z₀-q.shift ε) (z₁+q.shift ε)
      μ (q.M η) (q.cost*ε) (q.cost*T) (q.R ε) (ρ i) (q.timeExt (α i))
      (q.timeExt (γ i)) (q.fieldExt (φ i)) := by
  refine ⟨h.model i,?_,h.enlargement i,?_,fun w _ t _ => (h.field_bound i w t).2,
    fun w _ t _ => h.field_mixed g i w t,(h.physical_data i).curvature_nn,(h.physical_data i).phase_nn,
    (h.physical_data i).small,g.small⟩
  · intro p hp
    have hd := q.shift_nn h.phase_nn
    exact ⟨⟨(sub_le_self _ hd).trans hp.1.1,hp.1.2.trans (le_add_of_nonneg_right hd)⟩,
      abs_le.mp (q.t_abs (collar.inside q.margin hp.2))⟩
  · intro w hw z _ t ht
    rw [uIcc_of_le q.input] at hw
    exact h.curve i z (abs_le.mpr ht) (q.w_abs (collar.inside q.margin hw))

end Data

end Flandrin.OpposingTemporal.Stationary.Local
