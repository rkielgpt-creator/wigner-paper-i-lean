module
public import SupplementGraphWeyl

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

variable {x : ℝ} {U : ℝ → Lift d}

theorem strong_extend {H : Type*} [PseudoMetricSpace H] {F : PhysicalH d → ℝ → H}
    (h : ∀ z, ContinuousAt (F (packetLp z)) x)
    (hzero : ContinuousAt (F 0) x)
    (hadd : ∀ v w, ContinuousAt (F v) x → ContinuousAt (F w) x → ContinuousAt (F (v+w)) x)
    (hsmul : ∀ (a : ℂ) v, ContinuousAt (F v) x → ContinuousAt (F (a • v)) x)
    {K : ℝ} (hk : 0 < K)
    (hb : ∀ t v w, dist (F v t) (F w t) ≤ dist v w * K) (v : PhysicalH d) :
    ContinuousAt (F v) x := by
  apply continuousAt_of_locally_uniform_approx_of_continuousAt
  intro u hu
  obtain ⟨ε,hε,hU⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨w,hw,hvw⟩ := (packet_span_dense d).exists_dist_lt v (div_pos hε hk)
  refine ⟨Set.univ,univ_mem,F w,?_,fun t _ => hU ((hb t v w).trans_lt
    ((lt_div_iff₀ hk).mp hvw))⟩
  change w ∈ Submodule.span ℂ (Set.range (@packetLp d)) at hw
  clear hvw
  induction hw using Submodule.span_induction with
  | mem v hv => obtain ⟨z,rfl⟩ := hv; exact h z
  | zero => exact hzero
  | add v w _ _ hv hw => exact hadd _ _ hv hw
  | smul a v _ hv => exact hsmul _ _ hv

theorem weak_continuity (h : ∀ z w, ContinuousAt (fun t => matrixElement (U t) z w) x)
    (z : Params d) (w : PhysicalH d) :
    ContinuousAt (fun t => ⟪w,U t (packetLp z)⟫) x := by
  apply strong_extend (F := fun v t => ⟪v,U t (packetLp z)⟫) (h z) _ _ _
    (K := ‖packetLp z‖+1) (by positivity) _ w
  · simp only [inner_zero_left]; exact continuousAt_const
  · intro a b ha hb; simp only [inner_add_left]; exact ha.add hb
  · intro a b hb; simp only [inner_smul_left]; exact continuousAt_const.mul hb
  · intro t a b
    rw [dist_eq_norm,dist_eq_norm,←inner_sub_left]
    exact (norm_inner_le_norm _ _).trans (by rw [(U t).norm_map]; nlinarith [norm_nonneg (a-b)])

theorem strong_of_coeff (h : ∀ z w, ContinuousAt (fun t => matrixElement (U t) z w) x) :
    StrongAt U x := by
  intro v
  apply strong_extend (F := fun v t => U t v) _ _ _ _ (K := 1) zero_lt_one _ v
  · intro z
    let y := U x (packetLp z)
    have he (t : ℝ) : dist (U t (packetLp z)) y =
        Real.sqrt (‖y‖^2 - 2*(⟪y,U t (packetLp z)⟫:ℂ).re + ‖packetLp z‖^2) := by
      rw [dist_comm,dist_eq_norm,← Real.sqrt_sq (norm_nonneg _),
        norm_sub_sq (𝕜 := ℂ) y,(U t).norm_map]
      rfl
    have hc : ContinuousAt (fun t => dist (U t (packetLp z)) y) x := by
      simp_rw [he]
      exact (continuousAt_const.sub (continuousAt_const.mul
        (Complex.continuous_re.continuousAt.comp (weak_continuity h z y))) |>.add
        continuousAt_const).sqrt
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [dist_self,y] using hc.tendsto
  · simp only [map_zero]; exact continuousAt_const
  · intro a b ha hb; simp only [map_add]; exact ha.add hb
  · intro a b hb; simp only [map_smul]; exact (continuousAt_const (y := a)).smul hb
  · intro t a b; rw [(U t).isometry.dist_eq,mul_one]

#print axioms strong_of_coeff
end Flandrin.Graph
