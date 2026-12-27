module
public import InteriorFormula

@[expose] public section
open Set Metric Filter MeasureTheory
open scoped Topology Interval
noncomputable section
namespace Wigner.Strip.Interior
variable {V W : Set ℂ} {g : ℂ → ℂ} {a b x : ℂ} {ε δ : ℝ}

lemma correction_bound (hV : Convex ℝ V) (hx : x ∈ V) (ha : a ∈ V) (hb : b ∈ V)
    {B : ℝ} (hB : ∀ z ∈ V, ‖deriv g z‖ ≤ B) :
    ‖correction g a b x‖ ≤ B * 2 := by
  have he : |(1:ℝ)-(-1)| = 2 := by norm_num
  rw [← he]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro v hv
  have h : ‖weight v‖ ≤ 1 := by
    rw [weight, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) h).trans
  have hi := point_mem hV ha hb (uIoc_subset_uIcc hv)
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun s => deriv g (seg x (point a b v) s))
    (fun _ hs => hB _ (seg_mem hV hx hi (uIoc_subset_uIcc hs)))
  simpa [dd] using hh

lemma first_estimate (hg : AnalyticOnNhd ℂ g W) (he : ∀ z ∈ W, ‖g z - 1‖ ≤ ε)
    (hd : 0 < δ) (hs : closedBall x δ ⊆ W) : ‖deriv g x‖ ≤ ε / δ := by
  have hdiff := (hg.differentiableOn.sub (differentiableOn_const (c := (1:ℂ))))
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd
    (hdiff.diffContOnCl_ball hs) (fun z hz => he z (hs (sphere_subset_closedBall hz)))
  simpa only [Pi.sub_def, deriv_sub_const] using h

lemma hh_estimate (hV : Convex ℝ V) (ha : a ∈ V) (hb : b ∈ V)
    (hg : AnalyticOnNhd ℂ g W) (he : ∀ z ∈ W, ‖g z - 1‖ ≤ ε)
    (hd : 0 < δ) (hs : ∀ z ∈ V, closedBall z δ ⊆ W) (hx : x ∈ V) :
    ‖halfHilbert g a b x - (x - (a+b)/2)‖ ≤
      ‖x-(a+b)/2‖ * ε + ‖((b-a)/2)^2 / (Real.pi:ℂ)‖ * (ε / δ * 2) := by
  have h := correction_bound hV hx ha hb (fun z hz => first_estimate hg he hd (hs z hz))
  rw [halfHilbert, sub_right_comm, ← mul_sub_one]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (he _ (hs _ hx (mem_closedBall_self hd.le)))
    (norm_nonneg _)) (mul_le_mul_of_nonneg_left h (norm_nonneg _))


theorem halfHilbert_slice (hV : Convex ℝ V) (ho : IsOpen V) (ha : a ∈ V) (hb : b ∈ V)
    (hg : AnalyticOnNhd ℂ g V) : AnalyticOnNhd ℂ (halfHilbert g a b) V := by
  have H := halfHilbert_joint (U := univ) (a := fun _ => a) (b := fun _ => b)
    (g := fun _ => g) isOpen_univ ho hV (fun p hp => (hg _ hp.2).fun_comp analyticAt_snd)
    (fun _ _ => analyticAt_const) (fun _ _ => analyticAt_const) (fun _ _ => ha) (fun _ _ => hb)
  exact (H.curry_right (x := 0)).mono (fun _ hz => ⟨trivial,hz⟩)

/-- Quantitative continuation estimate with a fixed collar δ on each of
the two Cauchy steps. Its right hand side is linear in ε. -/
theorem interiorF_bound (hV : Convex ℝ V) (ho : IsOpen V) (ha : a ∈ V) (hb : b ∈ V)
    (hg : AnalyticOnNhd ℂ g W) (he : ∀ z ∈ W, ‖g z - 1‖ ≤ ε)
    (hd : 0 < δ) (hs : ∀ z ∈ V, closedBall z δ ⊆ W) (hx : closedBall x δ ⊆ V) :
    ‖interiorF g a b x‖ ≤
      ((δ + ‖x-(a+b)/2‖) * ε + ‖((b-a)/2)^2 / (Real.pi:ℂ)‖ * (ε / δ * 2)) / δ := by
  have hsub : V ⊆ W := fun z hz => hs z hz (mem_closedBall_self hd.le)
  have hh := halfHilbert_slice hV ho ha hb (hg.mono hsub)
  let f (z : ℂ) := z - (a+b)/2 - halfHilbert g a b z
  have hf : DifferentiableOn ℂ f V :=
    (differentiableOn_id.sub (differentiableOn_const _)).sub hh.differentiableOn
  have hdx := (hh _ (hx (mem_closedBall_self hd.le))).differentiableAt
  have hder : deriv f x = interiorF g a b x :=
    (((hasDerivAt_id' x).sub_const ((a+b)/2)).sub hdx.hasDerivAt).deriv
  rw [← hder]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd (hf.diffContOnCl_ball hx)
  intro z hz
  have he0 := (norm_nonneg _).trans (he _ (hsub ha))
  unfold f
  rw [norm_sub_rev]
  refine (hh_estimate hV ha hb hg he hd hs (hx (sphere_subset_closedBall hz))).trans ?_
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ he0) le_rfl
  have ht := norm_sub_le_norm_sub_add_norm_sub z x ((a+b)/2)
  rw [show ‖z - x‖ = δ by rw [← dist_eq_norm, mem_sphere.mp hz] ] at ht
  exact ht

#print axioms halfHilbert_slice
#print axioms interiorF_bound
end Wigner.Strip.Interior
