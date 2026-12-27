module
public import EndpointPhysical
public import WignerEndpointFiberTailDot
public import WignerEndpointPhysicalJoinDot
public import EndpointExclusionDef

@[expose] public section

/-!
# Gaussian estimates on an interior compact interval

The unshifted and mixed packets differ only in their center, mean
frequency and unit phase. On every fixed compact interval the graph
height is bounded uniformly in a slightly larger window, so the fiber
tail applies to both pairs with the same constants.
-/
noncomputable section
namespace Wigner.NegativeCorrection
open Filter Set MeasureTheory Real Wigner.Fock
open scoped SchwartzMap

variable {D : Set ℝ} {f : ℝ → ℝ} {a L : ℝ}

theorem endpointPair_eq_fiber (hD : MeasurableSet D) (hf : Measurable f)
    {M : ℝ} (hM : 0 < M) (x y m n : ℝ) :
    endpointPair D f M x y m n =
      ∫ q : ℝ, ∫ p in endpointFiberDot D f q,
        endpointCrossDensityDot (√(1/M)) ((m-n)/2) ((x+y)/2) ((m+n)/2) (x-y) q p := by
  rw [← endpointPhysicalCrossPair_dot hD hf (σ:=√(1/M)) (by positivity),
    show (x+y)/2+(x-y)/2 = x by ring,show (x+y)/2-(x-y)/2 = y by ring,
    show (m+n)/2+(m-n)/2 = m by ring,show (m+n)/2-(m-n)/2 = n by ring,
    endpointPair,endpointProperForm_apply_dot,modPacket_toLp,modPacket_toLp]

theorem endpoint_interior_bounds (hD : IsOpen D) (hf : ContinuousOn f D)
    (hm : Measurable f) (hright : Ioc a (a+2*L) ⊆ D) :
    EndpointInteriorBounds D f a L := by
  intro η hη hη'
  let J := Icc (a+η/2) (a+L+η/2)
  have hJ : J ⊆ D := by
    intro q hq
    obtain ⟨hl,hr⟩ := hq
    exact hright ⟨by linarith,by linarith⟩
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.mono hJ)
  refine ⟨min ((η/2)^2) (1/64)/2,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (8*C)] with M hM hM'
  intro x y m n
  rw [endpointPair_eq_fiber hD.measurableSet hm hM]
  have hσ : 0 < √(1/M) := by positivity
  refine ⟨endpointFiberGaussian_le_one_dot hσ _ _ _ _, fun hx hm' => ?_⟩
  rw [← neg_div]
  apply endpointFiberGaussian_tail_dot hσ hM (sq_sqrt (by positivity))
    (show 0 < η/2 by positivity) hm'
  intro q hq
  obtain ⟨hl,hr⟩ := hx
  obtain ⟨hl',hr'⟩ := abs_le.mp hq
  have hqJ : q ∈ J := ⟨by linarith,by linarith⟩
  exact ⟨hJ hqJ, (Real.le_norm_self _).trans ((hC q hqJ).trans (by linarith))⟩

/-- The only remaining input to the finite endpoint argument is Gaussian
cutoff error control. The exclusion uses both sides of the interval and
allows an arbitrary supporting lower bound on the height. -/
theorem finiteLeftEndpointExclusion_of_cutoff
    (hcut : ∀ (D : Set ℝ) (f : ℝ → ℝ), EndpointCutoffBounds D f) :
    FiniteLeftEndpointExclusion := by
  intro D f a L A B hD hf hm hL hA hB hleft hright hLower k hk
  obtain ⟨η,Δ,c,hη,hη',_,hc,hdec⟩ := endpoint_physical_decay hL hk
    (endpoint_interior_bounds hD hf hm hright) (hcut D f)
  let κ := min c (1/8:ℝ)
  have hκ : 0 < κ := lt_min hc (by norm_num)
  have hκ' : κ ≤ 1/8 := min_le_right _ _
  have hnew : κ/4 < c := by linarith [show κ ≤ c from min_le_left _ _]
  have hinterval : Ioo a (a+η) ⊆ D := by
    intro t ht
    exact hright ⟨ht.1,by linarith [ht.2]⟩
  refine endpointPhysical_no_decay_dot (Δ:=Δ) (C:=2) hD hf hm hκ hκ' hA hB hη
    hleft hinterval hLower hnew (by norm_num) ?_
  filter_upwards [hdec] with M hM
  intro x hx l hl
  have h := hM x hx l hl
  rw [endpointPair,endpointProperForm_apply_dot,modPacket_toLp,modPacket_toLp] at h
  exact h

#print axioms finiteLeftEndpointExclusion_of_cutoff
#print axioms endpointPair_eq_fiber
#print axioms endpoint_interior_bounds
end Wigner.NegativeCorrection
