module
public import CompareSingle
public import LocalBandAssembly

@[expose] public section

/-! A strongly continuous extension can be used outside the small
square. Every masked integral is unchanged because each rescaled
profile is supported in the fixed interval. -/
noncomputable section
namespace Flandrin.Graph
open Filter Matrix Metric Set Wigner.SupplementPV MeasureTheory
open scoped Topology Matrix.Norms.Operator
variable {d : ℕ} {hd : 0 < d} {P Q : Mat d} {U V : LocalFamily d}

theorem BodyLaw.congr (h : BodyLaw hd U P Q)
    (he : Function.uncurry V =ᶠ[𝓝 0] Function.uncurry U) : BodyLaw hd V P Q := by
  filter_upwards [h,he.eventuallyEq_nhds] with p hp he'
  have ht : Tendsto (fun t => (t,p.2)) (𝓝 p.1) (𝓝 p) :=
    (continuous_id.prodMk continuous_const).tendsto _
  have hv : (fun t => V t p.2) =ᶠ[𝓝 p.1] (fun t => U t p.2) := he'.comp_tendsto ht
  have hz : V p.1 p.2 = U p.1 p.2 := hv.self_of_nhds
  refine ⟨?_,hp.sympl,?_,hp.symm,?_⟩
  · intro v
    exact (hp.strong v).congr (hv.mono fun _ heq => congrArg (fun A : Lift d => A v) heq.symm)
  · rw [hz]
    exact hp.cov
  · intro v
    rw [hz]
    exact (hp.deriv v).congr_of_eventuallyEq
      (hv.mono fun _ heq => congrArg (fun A : Lift d => A (embed hd v)) heq)

theorem physical_extension (hd : 0 < d) (hp : P.IsSymm) (hq : Q.IsSymm) :
    ∃ U : LocalFamily d, (∀ w, Continuous (fun p : ℝ × ℝ => U p.1 p.2 w)) ∧
      Function.uncurry U =ᶠ[𝓝 0] Function.uncurry (physicalPair P Q) := by
  obtain ⟨r,hr,he⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (physical_regular P Q)
  let f := fun t : ℝ => min r (max (-r) t)
  have hc : Continuous f := by unfold f;fun_prop
  have hb (t : ℝ) : |f t| ≤ r := by
    apply abs_le.mpr
    exact ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩
  let L := fun p : ℝ × ℝ => mix P Q (f p.1) (f p.2)
  have hl : Continuous L := by unfold L mix;fun_prop
  refine ⟨(fun x y => physicalPair P Q (f x) (f y)),?_,?_⟩
  · intro w
    apply continuous_iff_continuousAt.mpr
    intro p
    have hu : good P Q (f p.2) (f p.1) := by
      apply he (x := (f p.1,f p.2))
      rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      exact max_le (hb _) (hb _)
    exact (lineBody hd).strong (hl.continuousAt (x := p))
      (Eventually.of_forall fun _ => mix_symmetric hp hq _ _) hu w
  · filter_upwards [closedBall_mem_nhds (0:ℝ × ℝ) hr] with p hp'
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
      max_le_iff] at hp'
    have hf {t : ℝ} (ht : |t| ≤ r) : f t = t := by
      rw [show f t = min r (max (-r) t) from rfl,max_eq_right (abs_le.mp ht).1,
        min_eq_right (abs_le.mp ht).2]
    change physicalPair P Q (f p.1) (f p.2) = physicalPair P Q p.1 p.2
    rw [hf hp'.1,hf hp'.2]

theorem bandPiece_eq_on {r A : ℝ} (hr : 0 < r)
    (he : ∀ x y : ℝ, |x| ≤ 2*r → |y| ≤ 2*r → U x y = V x y)
    (v : PhysicalH d) (ψ χ : ℕ × ℕ → ℝ → ℂ) (a b : ℝ) (p : ℕ × ℕ)
    (hψ : LocalBump (ψ p) A) (hχ : LocalBump (χ p) A) :
    bandPiece U v ψ χ a b r p = bandPiece V v ψ χ a b r p := by
  have hb {t u : ℝ} (ht : t ∈ Icc (-2:ℝ) 2) (hu : 0 < u) (hur : u ≤ r) :
      |u*t| ≤ 2*r := by
    rw [abs_mul,abs_of_pos hu,mul_comm]
    exact mul_le_mul (abs_le.mpr ht) hur hu.le (by norm_num)
  have h₁ := scale_pos hr p.1
  have h₂ := scale_le hr.le p.1
  unfold bandPiece scaledPiece productPiece axisPiece
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : s ∈ Icc (-2:ℝ) 2
  · apply congrArg (fun z : PhysicalH d => (χ p s * _) • z)
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ Icc (-2:ℝ) 2
    · rw [he _ _ (hb ht h₁ h₂) (hb hs (scale_pos h₁ p.2) ((scale_le h₁.le p.2).trans h₂))]
    · simp [hψ.support t ht]
  · simp [hχ.support s hs]

#print axioms physical_extension
#print axioms bandPiece_eq_on
end Flandrin.Graph
