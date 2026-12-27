module
public import CompareOrbit
public import CompareClip

@[expose] public section

/-! Transfer of a finite mask needs only the intertwined action on
the window and only where the two profiles are nonzero. -/
noncomputable section
namespace Flandrin.Graph
open Filter Matrix Metric Set Wigner.SupplementPV MeasureTheory
open scoped Topology Matrix.Norms.Operator ENNReal
variable {d : ℕ} {P Q : Mat d} {r A : ℝ} {s : Finset MaskIndex}
    {ψ χ : MaskIndex → ℝ → ℂ}

theorem chart_mask_transfer {G : Type*} [TopologicalSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [Mul G] [Nonempty G]
    (μ : Measure G) (S T : Set G) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hS₀ : μ S ≠ 0) (hSfin : μ S ≠ ∞) (hTfin : μ T ≠ ∞)
    (π : G → Lift d) (g : ℝ × ℝ → G) (V : LocalFamily d)
    (hπ : ∀ v, Continuous (fun h => π h v))
    (hV : ∀ v, Continuous (fun p : ℝ × ℝ => V p.1 p.2 v))
    (hr : 0 < r) (htr : ∀ h ∈ S, ∀ p : ℝ × ℝ,
      |p.1| ≤ 2*r → |p.2| ≤ 2*r →
        h*g p ∈ T ∧ ∀ v, π (h*g p) v = π h (V p.1 p.2 v))
    (hψ : ∀ p ∈ s, LocalBump (ψ p) A) (hχ : ∀ p ∈ s, LocalBump (χ p) A)
    (a b C : ℝ) (hC : 0 ≤ C) (hscalar : ScalarMaskEstimate μ S T g s ψ χ a b r C)
    (v : PhysicalH d) :
    ‖∑ p ∈ s, bandPiece V v ψ χ a b r p‖ ≤
      C * √((μ T).toReal/(μ S).toReal) * ‖v‖ := by
  have hi := orbit_integrable (Function.uncurry V) hV
    (maskMap_measurable s (measurable_id : Measurable (@id (ℝ × ℝ))) r)
    (maskKernel_integrable hψ hχ a b r) v
  have he : representationIntegralDot (maskMeasure s) (Function.uncurry V)
      (maskMap s id r) (maskKernel s ψ χ a b r) v =
      ∑ p ∈ s, bandPiece V v ψ χ a b r p :=
    mask_integral (Function.uncurry V) measurable_id hV hψ hχ a b r v
  rw [←he]
  apply chart_orbit_transfer μ _ π (maskMap s g r) (maskKernel s ψ χ a b r)
    S T hS hT hS₀ hSfin hTfin v (fun z => Function.uncurry V (maskMap s id r z) v)
    _ hπ hi C hC hscalar
  intro h hh
  refine ae_of_all _ fun z hz => ?_
  have hsmall := maskArgs_small hr z.1 (maskWeight_support
    (hψ z.1 z.1.2) (hχ z.1 z.1.2) a b r (z := z.2) hz)
  have h' := htr h hh _ hsmall.1 hsmall.2
  exact ⟨h'.1,h'.2 v⟩

theorem chart_product_window (hd : 0 < d) :
    ∃ (π : Mat d → Lift d) (ρ : ℝ), 0 < ρ ∧ (∀ v, Continuous (fun S => π S v)) ∧
      (∀ᶠ S in 𝓝 (1:Mat d), S ∈ Matrix.symplecticGroup (Fin d) ℝ → π S = chartLift S) ∧
      ∀ S ∈ closedBall (1:Mat d) ρ, S ∈ Matrix.symplecticGroup (Fin d) ℝ →
      ∀ T ∈ closedBall (1:Mat d) ρ, T ∈ Matrix.symplecticGroup (Fin d) ℝ →
      π (S*T) = (π T).trans (π S) := by
  obtain ⟨π,hπ,he⟩ := chart_section hd
  let e := ((1:Mat d),(1:Mat d))
  have hl : Tendsto Prod.fst (𝓝 e) (𝓝 (1:Mat d)) := continuous_fst.tendsto e
  have hr : Tendsto Prod.snd (𝓝 e) (𝓝 (1:Mat d)) := continuous_snd.tendsto e
  have hm : Tendsto (fun p => p.1*p.2) (𝓝 e) (𝓝 (1:Mat d)) := by
    simpa only [Matrix.one_mul] using! hl.mul hr
  obtain ⟨ρ,hρ,hh⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((chart_product hd).and ((hl.eventually he).and ((hr.eventually he).and (hm.eventually he))))
  refine ⟨π,ρ,hρ,hπ,he,?_⟩
  intro S hS hs T hT ht
  have h : (S,T) ∈ closedBall e ρ := by
    rw [mem_closedBall,Prod.dist_eq,max_le_iff]
    exact ⟨hS,hT⟩
  obtain ⟨hp,h₁,h₂,h₃⟩ := hh h
  rw [h₃ (mul_mem hs ht),h₂ ht,h₁ hs,hp hs ht]

theorem chart_intertwines (hd : 0 < d) (hp : P.IsSymm) (hq : Q.IsSymm) :
    ∃ (π : Mat d → Lift d) (V : LocalFamily d) (ρ R : ℝ),
      0 < ρ ∧ 0 < R ∧ (∀ v, Continuous (fun S => π S v)) ∧
      (∀ v, Continuous (fun p : ℝ × ℝ => V p.1 p.2 v)) ∧
      Function.uncurry V =ᶠ[𝓝 0] Function.uncurry (comparisonPair P Q) ∧
      ∀ S ∈ closedBall (1:Mat d) ρ, S ∈ Matrix.symplecticGroup (Fin d) ℝ →
      ∀ x y : ℝ, |x| ≤ R → |y| ≤ R →
        π (S * comparisonC P Q x y) = (V x y).trans (π S) := by
  obtain ⟨π,ρ,hρ,hπ,he,hh⟩ := chart_product_window hd
  let F := Function.uncurry (comparisonC P Q)
  have hf : ∀ᶠ p in 𝓝 0, ContinuousAt F p :=
    ((comparisonC_smooth P Q).eventually (by simp)).mono fun _ h => h.continuousAt
  obtain ⟨u,hu,hf',hu'⟩ := neighborhood_retraction hf
  let V := fun x y => π (F (u (x,y)))
  have ht : Tendsto F (𝓝 0) (𝓝 1) := by
    rw [←show F 0 = 1 from comparisonC_zero P Q]
    exact hf.self_of_nhds
  have hv (v : PhysicalH d) : Continuous (fun p : ℝ × ℝ => V p.1 p.2 v) :=
    (hπ v).comp (f := F ∘ u) (continuous_iff_continuousAt.mpr
      fun p => (hf' p).comp hu.continuousAt)
  have hs := comparisonC_symplectic hp hq
  obtain ⟨R,hR,hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (hu'.and (hs.and (ht.eventually (closedBall_mem_nhds 1 hρ))))
  refine ⟨π,V,ρ,R,hρ,hR,hπ,hv,?_,?_⟩
  · filter_upwards [hu',hs,ht.eventually he] with p hp' hs' he'
    change π (F (u p)) = chartLift (F p)
    rw [hp',id_eq]
    exact he' hs'
  · intro S hS hs' x y hx hy
    have h : (x,y) ∈ closedBall (0:ℝ × ℝ) R := by
      rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      exact max_le hx hy
    obtain ⟨he',hp',hc⟩ := hb h
    unfold V
    rw [he',id_eq]
    exact hh _ hS hs' _ hc hp'

#print axioms chart_mask_transfer
#print axioms chart_intertwines
end Flandrin.Graph
