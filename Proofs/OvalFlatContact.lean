module
public import OvalFlatNontrivial
public import OvalFlatOrder

@[expose] public section

/-! At a failure of nonzero turning, the physical boundary supplies the
finite even contact graph used by the flat blowup. -/
noncomputable section
namespace Wigner.Oval
open Real Filter Set Topology Wigner.Fock

variable {K : Set ℂ} {P : ℂ} {t : ℝ} {f : ℝ → ℝ}

private theorem affine_graph_jet (ha : AnalyticAt ℝ f 0) (c a b : ℝ) :
    let g := fun x => c + (a*x + b*f x)
    AnalyticAt ℝ g 0 ∧ deriv g 0 = a + b*deriv f 0 ∧
      deriv (deriv g) 0 = b*deriv (deriv f) 0 := by
  intro g
  have he : deriv g =ᶠ[𝓝 0] fun x => a + b*deriv f x := by
    filter_upwards [ha.eventually_analyticAt] with x hx
    have h := (((hasDerivAt_id x).const_mul a).add
      (hx.differentiableAt.hasDerivAt.const_mul b)).const_add c
    simpa [g,id] using h.deriv
  have h' := (ha.deriv.differentiableAt.hasDerivAt.const_mul b).const_add a
  exact ⟨analyticAt_const.fun_add ((analyticAt_const.fun_mul analyticAt_id).fun_add
    (analyticAt_const.fun_mul ha)),he.self_of_nhds,he.deriv_eq.trans h'.deriv⟩

/-- The determinant of the first and second Cartesian derivatives of a
rotated graph is its scalar second derivative. -/
theorem rotated_graph_turning (ha : AnalyticAt ℝ f 0) (hf : f 0 = 0)
    (hg : ∀ᶠ x in 𝓝 0, P + planeRotation t (coordinate x (f x)) ∈ frontier K) :
    ∃ (X Y : ℝ → ℝ), AnalyticAt ℝ X 0 ∧ AnalyticAt ℝ Y 0 ∧
      coordinate (X 0) (Y 0) = P ∧ (∀ᶠ x in 𝓝 0, coordinate (X x) (Y x) ∈ frontier K) ∧
      deriv X 0 * deriv (deriv Y) 0 - deriv Y 0 * deriv (deriv X) 0 = deriv (deriv f) 0 := by
  let X := fun x => P.re + (cos t*x + (-sin t)*f x)
  let Y := fun x => P.im + (sin t*x + cos t*f x)
  have he (x : ℝ) : coordinate (X x) (Y x) =
      P + planeRotation t (coordinate x (f x)) := by
    change _ = P + circleMap 0 1 t * coordinate x (f x)
    apply Complex.ext <;>
      simp only [coordinate,X,Y,Complex.add_re,Complex.add_im,Complex.ofReal_re,
        Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.mul_re,Complex.mul_im,
        circleMap_zero_re,circleMap_zero_im] <;> ring
  obtain ⟨hX,hX',hX''⟩ := affine_graph_jet ha P.re (cos t) (-sin t)
  obtain ⟨hY,hY',hY''⟩ := affine_graph_jet ha P.im (sin t) (cos t)
  refine ⟨X,Y,hX,hY,?_,?_,?_⟩
  · rw [he,hf]; simp [coordinate]
  · filter_upwards [hg] with x hx using (he x).symm ▸ hx
  · unfold X Y
    rw [hX',hY',hX'',hY'']
    linear_combination deriv (deriv f) 0 * Real.cos_sq_add_sin_sq t

/-- Produce all geometric inputs of the analytic flat-order theorem from
regular analytic arcs and a failure of the positive-curvature condition. -/
theorem HasRegularAnalyticArcs.exists_flat_epigraph (harc : HasRegularAnalyticArcs K)
    (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hflat : ¬ RealAnalyticFrontier K) :
    ∃ P ∈ frontier K, ∃ (t : ℝ) (f : ℝ → ℝ),
      (∀ᶠ z : ℂ in 𝓝 0, P + planeRotation t z ∈ K ↔ f z.re ≤ z.im) ∧
      AnalyticAt ℝ f 0 ∧ (∀ᶠ x in 𝓝 0, 0 ≤ f x) ∧ f 0 = 0 ∧
      deriv (deriv f) 0 = 0 ∧ ¬ ∀ᶠ x in 𝓝 0, f x = 0 := by
  unfold RealAnalyticFrontier at hflat
  obtain ⟨P,h⟩ := not_forall.mp hflat
  obtain ⟨hP,hn⟩ := not_forall.mp h
  obtain ⟨t,f,ha,h0,hf,hne,hg,he⟩ := harc.nontrivial_epigraph hK hc hi hP
  refine ⟨P,hP,t,f,he,ha,hf,h0,?_,hne⟩
  by_contra h2
  obtain ⟨X,Y,hX,hY,hp,hb,ht⟩ := rotated_graph_turning ha h0 hg
  exact hn ⟨X,Y,0,hX,hY,hp,hb,ht ▸ h2⟩

/-- A missing nonzero-turning arc forces a genuine even-order contact
in the physical coordinates of the body. -/
theorem HasRegularAnalyticArcs.exists_flat_contact (harc : HasRegularAnalyticArcs K)
    (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hflat : ¬ RealAnalyticFrontier K) :
    ∃ P ∈ frontier K, ∃ (t : ℝ) (k : ℕ), 4 ≤ k ∧ Even k ∧
      ∃ g : ℝ → ℝ, 0 < g 0 ∧ HasContactGraph K P t k g := by
  obtain ⟨P,hP,t,_,he,ha,hf,h0,h2,hn⟩ := harc.exists_flat_epigraph hK hc hi hflat
  exact ⟨P,hP,t,exists_even_contactGraph he ha hf h0 h2 hn⟩

#print axioms rotated_graph_turning
#print axioms HasRegularAnalyticArcs.exists_flat_epigraph
#print axioms HasRegularAnalyticArcs.exists_flat_contact
end Wigner.Oval
