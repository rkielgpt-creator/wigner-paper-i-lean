module
public import CompareDerivative

@[expose] public section

/-! The entire compact connecting arc lies in one regular chart,
uniformly for all sufficiently small pairs. -/
noncomputable section
namespace Flandrin.Graph
open Filter NormedSpace Matrix Set
open scoped Topology Matrix.Norms.Operator
variable {d : ℕ} {P Q : Mat d}

theorem motion_chart (P Q : Mat d) :
    ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ∀ t ∈ Icc (0:ℝ) 1,
      IsUnit (comparisonMotion P Q p.1 p.2 t + 1).det := by
  let U := fun z : (ℝ × ℝ) × ℝ => comparisonMotion P Q z.1.1 z.1.2 z.2 + 1
  let V := {z | IsUnit (U z)}
  have ht : ({(0 : ℝ × ℝ)} ×ˢ Icc (0:ℝ) 1) ⊆ interior V := by
    rintro ⟨p,t⟩ ⟨hp,_⟩
    have hz : p = 0 := hp
    subst p
    have hc : ContinuousAt U (0,t) := by
      have hf := (comparisonC_smooth P Q).continuousAt
      have hl := ((relativeLog_smooth P Q).congr_of_eventuallyEq
        (comparisonLog_eq P Q)).continuousAt
      have h₁ : ContinuousAt (fun z : (ℝ × ℝ) × ℝ => comparisonC P Q z.1.1 z.1.2) (0,t) :=
        ContinuousAt.comp (g := Function.uncurry (comparisonC P Q)) (x := (0,t)) (f := @Prod.fst (ℝ × ℝ) ℝ) hf continuous_fst.continuousAt
      have h₂ : ContinuousAt (fun z : (ℝ × ℝ) × ℝ => comparisonLog P Q z.1.1 z.1.2) (0,t) :=
        ContinuousAt.comp (g := Function.uncurry (comparisonLog P Q)) (x := (0,t)) (f := @Prod.fst (ℝ × ℝ) ℝ) hl continuous_fst.continuousAt
      have h₃ : ContinuousAt (fun z : (ℝ × ℝ) × ℝ =>
          z.2 • comparisonLog P Q z.1.1 z.1.2) (0,t) :=
        continuous_snd.continuousAt.smul h₂
      have h₄ : ContinuousAt (fun z : (ℝ × ℝ) × ℝ =>
          exp (z.2 • comparisonLog P Q z.1.1 z.1.2)) (0,t) :=
        NormedSpace.exp_continuous.continuousAt.comp h₃
      exact (h₁.mul h₄).add (continuousAt_const (y := (1:Mat d)))
    have hu : IsUnit (U (0,t)) := by
      have h : IsUnit (1+1 : Mat d) := by
        have h' : IsUnit ((1:ℝ) + 1) := isUnit_iff_ne_zero.mpr (by norm_num)
        simpa using h'.map (algebraMap ℝ (Mat d))
      simpa [U,comparisonMotion,comparisonLog,comparisonC_zero] using! h
    exact mem_interior_iff_mem_nhds.mpr (hc.eventually (Units.isOpen.eventually_mem hu))
  obtain ⟨u,v,hu,_,hz,hs,hin⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior ht
  filter_upwards [hu.mem_nhds (hz (mem_singleton _))] with p hpu
  intro t ht'
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  exact interior_subset (hin (show (p,t) ∈ u ×ˢ v from ⟨hpu,hs ht'⟩))

def chartMotion (P Q : Mat d) (x y t : ℝ) := cayleyChart (comparisonMotion P Q x y t)

theorem chartMotion_near (hP : P.IsSymm) (hQ : Q.IsSymm) :
    ∀ᶠ p in 𝓝 (0:ℝ × ℝ),
      chartMotion P Q p.1 p.2 0 = cayleyChart (comparisonC P Q p.1 p.2) ∧
      chartMotion P Q p.1 p.2 1 = mix P Q p.1 p.2 ∧
      ∀ t ∈ Icc (0:ℝ) 1,
        IsUnit (1 - paperJ d * chartMotion P Q p.1 p.2 t).det ∧
        (∀ᶠ u in 𝓝 t, (chartMotion P Q p.1 p.2 u).IsSymm) ∧
        ∃ D, HasDerivAt (chartMotion P Q p.1 p.2) D t ∧
          body D (chartMotion P Q p.1 p.2 t) = lieQuadratic (comparisonLog P Q p.1 p.2) := by
  have ht : Continuous (fun p : ℝ × ℝ => 1 - paperJ d * mix P Q p.1 p.2) := by
    unfold mix
    fun_prop
  have hu : ∀ᶠ p in 𝓝 (0:ℝ × ℝ), IsUnit (1 - paperJ d * mix P Q p.1 p.2) :=
    (ht.tendsto 0).eventually (Units.isOpen.eventually_mem
      (show IsUnit (1 - paperJ d * mix P Q 0 0) by simp [mix]))
  filter_upwards [motion_chart P Q,comparisonMotion_path hP hQ,hu] with p hi he hp
  obtain ⟨h₀,h₁,_,hs⟩ := he
  refine ⟨?_,?_,?_⟩
  · rw [chartMotion,h₀]
  · rw [chartMotion,h₁]
    apply cayleyChart_left ((Matrix.isUnit_iff_isUnit_det _).mp hp)
    have h' := hi 1 (by simp)
    rwa [h₁] at h'
  · intro t ht'
    have hd := comparisonMotion_deriv P Q p.1 p.2 t
    refine ⟨cayleyChart_regular (hi t ht'),?_,chart_body hd (hs t) (hi t ht')⟩
    have h' : ∀ᶠ u in 𝓝 t, IsUnit (comparisonMotion P Q p.1 p.2 u + 1) :=
      (hd.add_const 1).continuousAt.eventually (Units.isOpen.eventually_mem
        ((Matrix.isUnit_iff_isUnit_det _).mpr (hi t ht')))
    filter_upwards [h'] with u hu' using
      cayleyChart_symmetric ((Matrix.isUnit_iff_isUnit_det _).mp hu') (hs u)

#print axioms motion_chart
#print axioms chartMotion_near
end Flandrin.Graph
