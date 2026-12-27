module
public import OpposingLowPolarTests

@[expose] public section

/-! The Cartesian radial-angular tensors are total. Measurable rectangles
test the weighted pullback on each bounded energy interval. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Wigner.Opposing.Tube Filter Flandrin.OpposingShell
open OpposingCutoff.Small (Four)
open scoped InnerProductSpace Topology ENNReal

theorem ae_zero_rectangles {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure (X × Y)} {f : X × Y → ℂ} (hi : Integrable f μ)
    (h : ∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
      (∫ p in A ×ˢ B, f p ∂μ) = 0) : f =ᵐ[μ] 0 := by
  have hz : (∫ p, f p ∂μ) = 0 := by
    simpa using h univ univ MeasurableSet.univ MeasurableSet.univ
  have hs (s : Set (X × Y)) (hs : MeasurableSet s) : (∫ p in s, f p ∂μ) = 0 := by
    induction s, hs using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
    | empty => simp
    | basic s hs =>
      obtain ⟨A,hA,B,hB,rfl⟩ := hs
      exact h A B hA hB
    | compl s hs ih => rw [setIntegral_compl hs hi,hz,ih,sub_zero]
    | iUnion s hd hm ih => rw [integral_iUnion hm hd hi.integrableOn]; simp [ih]
  exact hi.ae_eq_zero_of_forall_setIntegral_eq_zero fun s h _ => hs s h

def weightedPullback (x : Data Four) (n : ℕ) (p : SphereRadius) :=
  ⟪x (fromPolar p),polarWeight n p⟫_ℂ

theorem weightedPullback_integrable (x : Data Four) (n : ℕ) :
    Integrable (weightedPullback x n) polarMeasure := by
  obtain ⟨g,f,h⟩ := polar_rectangle n (MeasurableSet.univ (α:=TubeSphere))
    (MeasurableSet.univ (α:=Ioi (0:ℝ)))
  have hi := L2.integrable_inner (𝕜:=ℂ) x (cartesianLift g f)
  refine ((fromPolar_preserving.integrable_comp hi.aestronglyMeasurable).mpr hi).congr ?_
  filter_upwards [h] with p hp
  simp only [Function.comp_apply,hp,univ_prod_univ,indicator_univ,weightedPullback]

theorem weightedPullback_zero (x : Data Four)
    (hx : ∀ g f, ⟪x,cartesianLift g f⟫_ℂ = 0) (n : ℕ) :
    weightedPullback x n =ᵐ[polarMeasure] 0 := by
  apply ae_zero_rectangles (weightedPullback_integrable x n)
  intro A B hA hB
  obtain ⟨g,f,h⟩ := polar_rectangle n hA hB
  rw [← integral_indicator (hA.prod hB),← hx g f,L2.inner_def,
    ← fromPolar_preserving.integral_comp fromPolar_embedding]
  apply integral_congr_ae
  filter_upwards [h] with p hp
  by_cases ht : p ∈ A ×ˢ B <;> simp [hp,ht,weightedPullback]

theorem cartesian_tensors_total (x : Data Four)
    (hx : ∀ g f, ⟪x,cartesianLift g f⟫_ℂ = 0) : x = 0 := by
  have hz : ∀ᵐ y ∂(volume : Measure Four), x y = 0 := by
    let F : Four → ℂ := x
    change ∀ᵐ y ∂(volume : Measure Four), F y = 0
    rw [← fromPolar_preserving.map_eq,fromPolar_embedding.ae_map_iff]
    filter_upwards [ae_all_iff.mpr (weightedPullback_zero x hx)] with p hp
    obtain ⟨n,hn⟩ := exists_nat_gt ((p.2:ℝ)^2)
    have hr : 0 < (p.2:ℝ) := p.2.property
    have hm : (p.2:ℝ)^2 ∈ Ioc (0:ℝ) n := ⟨by positivity,hn.le⟩
    have hw : polarWeight n p ≠ 0 := by
      rw [polarWeight,radialValue,indicator_of_mem hm]
      exact div_ne_zero one_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    have he := hp n
    rw [weightedPullback,RCLike.inner_apply',Pi.zero_apply] at he
    exact star_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hw)
  apply Lp.ext
  filter_upwards [hz,Lp.coeFn_zero ℂ 2 (volume : Measure Four)] with y hy hh
  exact hy.trans hh.symm

end Flandrin.OpposingTemporal.Stationary.Low
