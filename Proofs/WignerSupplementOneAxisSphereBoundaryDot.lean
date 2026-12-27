module
public import WignerSupplementOneAxisActualCotlarDot

@[expose] public section

/-! # Compactified sphere boundary: actual finite strong continuity

The regular-chart estimate excludes the two coordinate axes only
while doing chart inversion. For each fixed finite array the actual
ambient Hilbert operators are strongly continuous in the sphere
mode. At a zero coordinate use a continuous sup-norm-sphere path
through modes with both coordinates nonzero. This extends the SAME
uniform norm bound, with no assertion of a nondegenerate chart at
σ=0 or k=0 and no uniformity in e beyond fixed e≠0. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix WignerPaperISteinStreet Flandrin.Graph Flandrin.Graph.MatrixStreet
  MeasureTheory Set Filter Metric Complex
open scoped Matrix Matrix.Norms.Operator Flandrin.Graph.MatrixStreet ContDiff Topology ENNReal InnerProductSpace ComplexConjugate BigOperators

theorem lineAtomOp_eval_continuous_dot (e a:ℝ) (ha:0≤a)
    (hreg:∀ u∈sphere (0:ℝ×ℝ) 1,∀ t:ℝ,|t|≤a→
      IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u t).det)
    (s:ℝ) (β:ℝ→ℂ) (hβ:Integrable β volume) (inv:Bool) (w:LineAmbientH) :
    Continuous (fun u:sphere (0:ℝ×ℝ) 1=>lineAtomOp e a ha hreg u s β hβ inv w) := by
  simp_rw [lineAtomOp,integratedKernel_apply_dot]
  change Continuous (fun u:sphere (0:ℝ×ℝ) 1=>∫ t,
    lineSignedBump β inv t • lineAmbientRightCLM (lineUnitFactor e a ha hreg u (s*t) inv) w)
  apply continuous_of_dominated (F:=fun u t => lineSignedBump β inv t • lineAmbientRightCLM (lineUnitFactor e a ha hreg u (s*t) inv) w) (bound:=fun t=>‖lineSignedBump β inv t‖*‖w‖)
  · intro u
    exact (lineAtomKernel e a ha hreg u s β hβ inv).integrable_weight.aestronglyMeasurable.smul
      ((lineAtomKernel e a ha hreg u s β hβ inv).stronglyMeasurable_apply w)
  · intro u
    exact Filter.Eventually.of_forall fun t=>by rw [norm_smul,lineAmbientRightCLM_norm_apply_dot]
  · exact (lineSignedBump_integrable_dot hβ inv).norm.mul_const _
  · filter_upwards with t
    have hi := (lineUnitFactor_continuous_dot e a ha hreg inv).comp'
      (show Continuous (fun u:sphere (0:ℝ×ℝ) 1 => (u,s*t)) from by fun_prop)
    have hc := (lineAmbientRightCLM_continuous_dot w).comp' hi
    exact (continuous_const (y:=lineSignedBump β inv t)).smul hc

theorem lineSphere_norm_dot (u:sphere (0:ℝ×ℝ) 1) : ‖u.1‖=1 := by
  simpa only [mem_sphere,dist_zero_right] using u.2

def lineSpherePath1 (u:sphere (0:ℝ×ℝ) 1) (hu:u.1.1=0) (t:ℝ) :
    sphere (0:ℝ×ℝ) 1 :=
  ⟨(min 1 |t|,u.1.2),by
    have hnorm:=lineSphere_norm_dot u
    rw [Prod.norm_def,hu,norm_zero,Real.norm_eq_abs,max_eq_right (abs_nonneg _)] at hnorm
    rw [mem_sphere,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,hnorm,
      abs_of_nonneg (le_min zero_le_one (abs_nonneg _)),max_eq_right (min_le_left _ _)]⟩

def lineSpherePath2 (u:sphere (0:ℝ×ℝ) 1) (hu:u.1.2=0) (t:ℝ) :
    sphere (0:ℝ×ℝ) 1 :=
  ⟨(u.1.1,min 1 |t|),by
    have hnorm:=lineSphere_norm_dot u
    rw [Prod.norm_def,hu,norm_zero,Real.norm_eq_abs,max_eq_left (abs_nonneg _)] at hnorm
    rw [mem_sphere,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,hnorm,
      abs_of_nonneg (le_min zero_le_one (abs_nonneg _)),max_eq_left (min_le_left _ _)]⟩

theorem lineSpherePath1_continuous_dot (u:sphere (0:ℝ×ℝ) 1) (hu:u.1.1=0) :
    Continuous (lineSpherePath1 u hu) := by
  apply Continuous.subtype_mk
  exact (continuous_const.min continuous_abs).prodMk continuous_const

theorem lineSpherePath2_continuous_dot (u:sphere (0:ℝ×ℝ) 1) (hu:u.1.2=0) :
    Continuous (lineSpherePath2 u hu) := by
  apply Continuous.subtype_mk
  exact continuous_const.prodMk (continuous_const.min continuous_abs)

theorem lineSpherePath1_zero_dot (u:sphere (0:ℝ×ℝ) 1) (hu:u.1.1=0) :
    lineSpherePath1 u hu 0=u := by
  apply Subtype.ext
  apply Prod.ext <;> simp [lineSpherePath1,hu]

theorem lineSpherePath2_zero_dot (u:sphere (0:ℝ×ℝ) 1) (hu:u.1.2=0) :
    lineSpherePath2 u hu 0=u := by
  apply Subtype.ext
  apply Prod.ext <;> simp [lineSpherePath2,hu]

/-- Any continuous real observable bounded on the regular modes
has the same bound on the entire compact sup-norm sphere. -/
theorem lineSphere_extend_upper_dot {F:sphere (0:ℝ×ℝ) 1→ℝ}
    (hF:Continuous F) {B:ℝ}
    (h:∀ u:sphere (0:ℝ×ℝ) 1,u.1.1≠0→u.1.2≠0→F u≤B) :
    ∀ u,F u≤B := by
  intro u
  have hnon:u.1≠0:=sphere_ne_zero u.2
  by_cases hu₁:u.1.1=0
  · have hu₂:u.1.2≠0:=fun h₂=>hnon (Prod.ext hu₁ h₂)
    let P:=lineSpherePath1 u hu₁
    have hC:Continuous (F ∘ P):=hF.comp (lineSpherePath1_continuous_dot u hu₁)
    have hP0:P 0=u:=lineSpherePath1_zero_dot u hu₁
    have hbound:∀ᶠ t:ℝ in 𝓝[Set.Ioi 0] 0,(F ∘ P) t≤B:=by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact h (P t) (ne_of_gt (lt_min one_pos (abs_pos.mpr (ne_of_gt ht)))) hu₂
    have hh: (F ∘ P) 0≤B:=le_of_tendsto hC.continuousAt.continuousWithinAt hbound
    simpa [hP0] using hh
  · by_cases hu₂:u.1.2=0
    · let P:=lineSpherePath2 u hu₂
      have hC:Continuous (F ∘ P):=hF.comp (lineSpherePath2_continuous_dot u hu₂)
      have hP0:P 0=u:=lineSpherePath2_zero_dot u hu₂
      have hbound:∀ᶠ t:ℝ in 𝓝[Set.Ioi 0] 0,(F ∘ P) t≤B:=by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact h (P t) hu₁ (ne_of_gt (lt_min one_pos (abs_pos.mpr (ne_of_gt ht))))
      have hh: (F ∘ P) 0≤B:=le_of_tendsto hC.continuousAt.continuousWithinAt hbound
      simpa [hP0] using hh
    · exact h u hu₁ hu₂

theorem lineActualArray_all_modes_dot (e:ℝ) (he:e≠0) :
    ∃ a:ℝ,∃ ha:0<a,
    ∃ hreg:∀ u∈sphere (0:ℝ×ℝ) 1,∀ t:ℝ,|t|≤a→
      IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u t).det,
    ∀ J:ℕ→ℝ,∃ B:ℝ,0≤B∧
    ∀ u:sphere (0:ℝ×ℝ) 1,
    ∀ m n:ℕ,∀ ψ:ℕ→ℝ→ℂ,(hψ:∀ j,StreetBump a J (ψ j))→
      ‖∑ j:Fin n,lineAtomOp e a ha.le hreg u (lineDyadicScale a m j)
        (lineNormalizedBump a (ψ j))
        ((lineNormalizedBump_smooth_dot (hψ j)).continuous.integrable_of_hasCompactSupport
          (lineNormalizedBump_hasCompactSupport_dot ha (hψ j))) false‖≤B := by
  obtain ⟨a,ha,hreg,hA⟩:=lineActualArray_regular_dot e he
  refine ⟨a,ha,hreg,?_⟩
  intro J
  obtain ⟨B,hB,hR⟩:=hA J
  refine ⟨B,hB,?_⟩
  intro u m n ψ hψ
  let T:=fun (u:sphere (0:ℝ×ℝ) 1) (j:Fin n)=>
    lineAtomOp e a ha.le hreg u (lineDyadicScale a m j)
      (lineNormalizedBump a (ψ j))
      ((lineNormalizedBump_smooth_dot (hψ j)).continuous.integrable_of_hasCompactSupport
        (lineNormalizedBump_hasCompactSupport_dot ha (hψ j))) false
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro w
  let F:=fun u=>‖∑ j:Fin n,T u j w‖
  have hF:Continuous F:=(continuous_finsetSum _ fun j _=>
    lineAtomOp_eval_continuous_dot e a ha.le hreg _ _ _ false w).norm
  have hh(u:sphere (0:ℝ×ℝ) 1)(h₀:u.1.1≠0)(h₁:u.1.2≠0):F u≤B*‖w‖:=by
    unfold F
    rw [show (∑ j:Fin n,T u j w)=(∑ j:Fin n,T u j) w by simp]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hR u h₀ h₁ m n ψ hψ) (norm_nonneg _))
  simpa [F,T] using lineSphere_extend_upper_dot hF hh u

#print axioms lineAtomOp_eval_continuous_dot
#print axioms lineSpherePath1_continuous_dot
#print axioms lineSpherePath2_continuous_dot
#print axioms lineSphere_extend_upper_dot
#print axioms lineActualArray_all_modes_dot
end Wigner.SupplementLine
end
