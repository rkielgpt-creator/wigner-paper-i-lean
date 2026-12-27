module
public import OpposingTemporalHessian

@[expose] public section

/-!
Differentiation in the energy parameter under the integral over the scaled
plane. Compact support only has to be uniform in the parameter for a fixed
scale. None of the geometric constants below enter the oscillatory bound.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set Filter

abbrev Family := ℝ → Scalar
def joint (F : Family) := Continuous (Function.uncurry F)
def boundedFamily (F : Family) :=
  joint F ∧ ∃ T : Set Plane, IsCompact T ∧ ∀ w, Function.support (F w) ⊆ T
def integrate (F : Family) (w : ℝ) : ℂ := ∫ z, F w z
def parameterDeriv (F G : Family) := ∀ w z, HasDerivAt (fun t => F t z) (G w z) w

variable {F G U V : Family} {T : Set Plane}

theorem joint.slice (h : joint F) (w : ℝ) : Continuous (F w) :=
  h.comp (continuous_const.prodMk continuous_id : Continuous (fun z : Plane => (w,z)))

theorem joint.mul (h : joint F) (g : joint G) : joint (F*G) := Continuous.mul h g

theorem joint.add (h : joint F) (g : joint G) : joint (F+G) := Continuous.add h g

theorem boundedFamily.add (hf : boundedFamily F) (hg : boundedFamily G) :
    boundedFamily (F+G) := by
  obtain ⟨hf,S,hS,hf'⟩ := hf
  obtain ⟨hg,T,hT,hg'⟩ := hg
  exact ⟨hf.add hg,S∪T,hS.union hT,fun w =>
    (Function.support_add _ _).trans (union_subset_union (hf' w) (hg' w))⟩

theorem boundedFamily.mul (hf : joint F) (hg : boundedFamily G) : boundedFamily (F*G) := by
  obtain ⟨hg,T,hT,hg'⟩ := hg
  exact ⟨hf.mul hg,T,hT,fun w => (Function.support_mul_subset_right _ _).trans (hg' w)⟩

theorem boundedFamily.slice (h : boundedFamily F) (w : ℝ) : Integrable (F w) := by
  obtain ⟨h,T,hT,ht⟩ := h
  exact (h.slice w).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hT (ht w))

theorem boundedFamily.cont (h : boundedFamily F) : Continuous (integrate F) := by
  obtain ⟨h,T,hT,ht⟩ := h
  apply continuousOn_univ.mp
  exact continuousOn_integral_of_compact_support (f:=F) hT (Continuous.continuousOn h)
    (fun w z _ hz => by by_contra hn; exact hz (ht w hn))

theorem boundedFamily.deriv (hf : boundedFamily F) (hg : boundedFamily G)
    (hd : parameterDeriv F G) (w : ℝ) :
    HasDerivAt (integrate F) (integrate G w) w := by
  obtain ⟨U,hU,hw⟩ := exists_compact_mem_nhds w
  obtain ⟨hG,T,hT,ht⟩ := hg
  obtain ⟨M,hM⟩ := (hU.prod hT).exists_bound_of_continuousOn (Continuous.continuousOn hG)
  let D := T.indicator (fun _ => M)
  have hD : Integrable D := (integrable_indicator_iff hT.measurableSet).mpr
    (integrableOn_const hT.measure_ne_top)
  have he (z : Plane) (u : ℝ) (hu : u ∈ U) : ‖G u z‖ ≤ D z := by
    by_cases hz : z ∈ T
    · rw [show D z = M from indicator_of_mem hz _]
      exact hM (u,z) ⟨hu,hz⟩
    · have hzero : G u z = 0 := by
        by_contra hn
        exact hz (ht u hn)
      rw [show D z = 0 from indicator_of_notMem hz _,hzero,norm_zero]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G) hw
    (Eventually.of_forall fun u => (hf.slice u).aestronglyMeasurable) (hf.slice w)
    (hG.slice w).aestronglyMeasurable (ae_of_all _ he) hD
    (ae_of_all _ fun z u _ => hd u z)).2

theorem parameterDeriv.add (h : parameterDeriv F U) (g : parameterDeriv G V) :
    parameterDeriv (F+G) (U+V) := fun w z => (h w z).add (g w z)

theorem parameterDeriv.mul (h : parameterDeriv F U) (g : parameterDeriv G V) :
    parameterDeriv (F*G) (U*G+F*V) := fun w z => (h w z).fun_mul (g w z)

theorem parameterDeriv.wave_mul {Q : Family} (h : parameterDeriv F (F*Q))
    (g : parameterDeriv G V) :
    parameterDeriv (F*G) (F*(V+Q*G)) := by
  rw [show F*(V+Q*G) = F*Q*G+F*V by ring]
  exact h.mul g

def moved (r : ℝ) (y : ℝ → Plane) (A : Family) : Family :=
  fun w z => A w (affine r (y w) z)

theorem joint.moved {y : ℝ → Plane} (h : joint F) (hy : Continuous y) (r : ℝ) :
    joint (Stationary.moved r y F) :=
  Continuous.comp h (show Continuous (fun q : ℝ × Plane => (q.1,affine r (y q.1) q.2))
    by unfold affine; fun_prop)

theorem boundedFamily.moved {a b r : ℝ} {y : ℝ → Plane} (h : joint F) (hy : Continuous y)
    (hr : 0 < r) (ht : IsCompact T)
    (hs : ∀ w z, F w z ≠ 0 → w ∈ Icc a b ∧ z ∈ T) :
    boundedFamily (Stationary.moved r y F) := by
  let f (q : ℝ × Plane) := r • (q.2-y q.1)
  have hc : Continuous f := by unfold f; fun_prop
  refine ⟨h.moved hy r,f '' (Icc a b ×ˢ T),(isCompact_Icc.prod ht).image hc,?_⟩
  intro w z hz
  refine ⟨(w,affine r (y w) z),hs w _ hz,?_⟩
  simp [f,affine,smul_inv_smul₀ hr.ne']

end Flandrin.OpposingTemporal.Stationary
