module
public import SupplementGraphLaw

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open Set
open scoped Matrix Matrix.Norms.Operator

theorem product_chart_window (d : ℕ) :
    ∀ᶠ p in 𝓝 ((1:Mat d), (1:Mat d)), ∀ t ∈ Icc (0:ℝ) 1,
      IsUnit (NormedSpace.exp (t • localLog p.2) + 1).det ∧
      IsUnit (p.1 * NormedSpace.exp (t • localLog p.2) + 1).det := by
  let U := fun z : (Mat d × Mat d) × ℝ => NormedSpace.exp (z.2 • localLog z.1.2)
  let V := {z | IsUnit (U z + 1) ∧ IsUnit (z.1.1 * U z + 1)}
  let e := ((1:Mat d),(1:Mat d))
  have ht : ({e} ×ˢ Icc (0:ℝ) 1) ⊆ interior V := by
    rintro ⟨p,t⟩ ⟨hp,_⟩
    have hz : p = e := hp
    subst p
    have hc : ContinuousAt U (e,t) := by
      have hh := (localLog_diff d).continuousAt.comp
        (f := fun z : (Mat d × Mat d) × ℝ => z.1.2) (x := (e,t))
        (continuous_snd.comp continuous_fst).continuousAt
      exact NormedSpace.exp_continuous.continuousAt.comp (continuousAt_snd.smul hh)
    have hu : U (e,t) = 1 := by simp [U,e,localLog_one,NormedSpace.exp_zero]
    have h₁ : IsUnit (1+1 : Mat d) := by
      have h' : IsUnit ((1:ℝ) + 1) := isUnit_iff_ne_zero.mpr (by norm_num)
      simpa using h'.map (algebraMap ℝ (Mat d))
    have h₂ : ContinuousAt (fun z : (Mat d × Mat d) × ℝ => z.1.1*U z + 1) (e,t) :=
      ((continuous_fst.comp continuous_fst).continuousAt.mul hc).add continuousAt_const
    apply mem_interior_iff_mem_nhds.mpr
    exact ((hc.add (continuousAt_const (y := (1:Mat d)))).eventually
      (Units.isOpen.eventually_mem (by change IsUnit (U (e,t) + 1); rwa [hu]))).and
      (h₂.eventually (Units.isOpen.eventually_mem (by change IsUnit (1 * U (e,t)+1); rwa [hu,one_mul])))
  obtain ⟨u,v,hu,_,hz,hs,hin⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior ht
  filter_upwards [hu.mem_nhds (hz (mem_singleton _))] with p hpu
  intro t ht'
  have hx : (p,t) ∈ V := interior_subset (hin (show (p,t) ∈ u ×ˢ v from ⟨hpu,hs ht'⟩))
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mp hx.1,(Matrix.isUnit_iff_isUnit_det _).mp hx.2⟩

theorem chart_product (hd : 0 < d) :
    ∀ᶠ p in 𝓝 ((1:Mat d), (1:Mat d)),
      p.1 ∈ Matrix.symplecticGroup (Fin d) ℝ → p.2 ∈ Matrix.symplecticGroup (Fin d) ℝ →
        chartLift (p.1*p.2) = (chartLift p.2).trans (chartLift p.1) := by
  have hs : Tendsto Prod.snd (𝓝 ((1:Mat d), (1:Mat d))) (𝓝 1) := continuousAt_snd
  filter_upwards [product_chart_window d,hs.eventually (localLog_hamiltonian d),
    hs.eventually (exp_localLog d)] with p h hp he
  intro hx hy
  have hh := chart_arc hd hx (hp hy) h
  rw [he] at hh
  exact hh

#print axioms chart_product
end Flandrin.Graph
