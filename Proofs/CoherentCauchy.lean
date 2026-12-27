module
public import CoherentTaylorMean

@[expose] public section

/-! The segment chart supplies the actual Taylor coefficients at every projected
coherent center in the collar. No joint choice of holomorphic charts is required. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Metric Wigner.Fock Wigner.Strip.Interior

/-- Take the real part of each holomorphic Taylor coefficient before quantization. -/
def realTaylorCoeff (F : ℂ → ℂ) (s : ℝ) (n : ℕ) : ℂ :=
  ((iteratedDeriv n F (s:ℂ) / (n.factorial:ℂ)).re : ℂ)

theorem realTaylorCoeff_le {F : ℂ → ℂ} {d M s : ℝ} (hd : 0 < d)
    (hf : DifferentiableOn ℂ F (closedBall (s:ℂ) d))
    (hb : ∀ w ∈ closedBall (s:ℂ) d, ‖F w‖ ≤ M) (n : ℕ) :
    ‖realTaylorCoeff F s n‖ ≤ M / d^n := by
  rw [realTaylorCoeff, Complex.norm_real, Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_div, Complex.norm_natCast]
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hd
    (hf.mono closure_ball_subset_closedBall).diffContOnCl (fun w hw => hb w (sphere_subset_closedBall hw))
  refine (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (n.factorial:ℝ))).trans_eq ?_
  have hn : (n.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

theorem realTaylorCoeff_hasSum {F : ℂ → ℂ} {d s x : ℝ}
    (hf : DifferentiableOn ℂ F (closedBall (s:ℂ) d)) (hx : |x-s| < d) :
    HasSum (fun n => realTaylorCoeff F s n * ((x-s:ℝ):ℂ)^n) ((F (x:ℂ)).re : ℂ) := by
  have hx' : (x:ℂ) ∈ ball (s:ℂ) d := by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hx
  have ht := Complex.hasSum_taylorSeries_on_ball (hf.mono ball_subset_closedBall) hx'
  apply (Complex.ofRealCLM.hasSum (Complex.reCLM.hasSum ht)).congr_fun
  intro n
  simp only [realTaylorCoeff, Complex.ofRealCLM_apply, Complex.reCLM_apply, smul_eq_mul]
  rw [show (n.factorial:ℂ)⁻¹ * (((x:ℂ)-s)^n * iteratedDeriv n F (s:ℂ)) =
      (((x-s)^n:ℝ):ℂ) * (iteratedDeriv n F (s:ℂ) / (n.factorial:ℂ)) by
    push_cast
    ring, Complex.re_ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, mul_comm]

variable {K : Set ℂ} {R δ ε ρ : ℝ} {l u : ℝ → ℝ} {G : ℝ → ℂ → ℂ} {χ : ℝ → ℝ}
    (hc : ∀ t, ∃ V W, SegmentRampChart R δ ε V W K t (l t) (u t) (G t))
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))

include hc hp in
theorem ovalGamma_segment_bound (hρ : 3*ρ ≤ δ)
    (hχ : ∀ v, χ v ∈ Icc (0:ℝ) 1) (hcut : ∀ v, 3*ρ ≤ v → χ v = 0) (p : ℝ × ℝ) :
    |ovalFamilyGamma K l u G χ p| ≤ segmentInteriorBound R δ ε := by
  obtain ⟨_,_,h⟩ := hc p.1
  exact ovalGamma_bound h.interiorBound_nonneg hρ hχ hcut
    (fun _ hx => h.interior_bound_of_dist (hp p.1) hx) p.2

include hc hp in
/-- The same radius works at every point of the closed collar. -/
theorem ovalGamma_segment_taylor (hk : IsCompact K) (hne : K.Nonempty)
    (hρ : 0 < ρ) (hδ : ρ ≤ δ) (hχ : ∀ v, v ∈ Icc (0:ℝ) (2*ρ) → χ v = 1)
    {z : ℂ} (hz : infDist z K ≤ ρ) :
    ∃ a : ℝ → ℕ → ℂ,
      (∀ t n, ‖a t n‖ ≤ segmentInteriorBound R δ ε / ρ^n) ∧
      (∀ t x, |x - lineProjection t z| < ρ →
        HasSum (fun n => a t n * ((x-lineProjection t z : ℝ):ℂ)^n)
          (ovalFamilyGamma K l u G χ (t,x) : ℂ)) := by
  obtain ⟨y,hy,he⟩ := hk.exists_infDist_eq_dist hne z
  let F := fun t => interiorF (G t) (l t) (u t)
  have hs (t : ℝ) : dist (lineProjection t z) (lineProjection t y) ≤ ρ :=
    (dist_lineProjection_le t z y).trans (he.symm.le.trans hz)
  have hdisc (t : ℝ) : DifferentiableOn ℂ (F t) (closedBall (lineProjection t z : ℂ) ρ) ∧
      ∀ w ∈ closedBall (lineProjection t z : ℂ) ρ, ‖F t w‖ ≤ segmentInteriorBound R δ ε := by
    obtain ⟨V,W,h⟩ := hc t
    have hy' := (hp t).subset (mem_image_of_mem (lineProjection t) hy)
    have hdist : dist (lineProjection t z:ℂ) (lineProjection t y:ℂ) ≤ ρ := by
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
      exact hs t
    have hw (w : ℂ) (hmem : w ∈ closedBall (lineProjection t z : ℂ) ρ) :=
      h.interior_disc hy' (z := w)
        ((dist_triangle w (lineProjection t z:ℂ) (lineProjection t y:ℂ)).trans
          (by linarith [mem_closedBall.mp hmem]))
    refine ⟨?_,fun w hmem => (hw w hmem).2⟩
    have hH := halfHilbert_slice h.convex h.opened
      (h.mem_segment (left_mem_Icc.mpr h.order.le))
      (h.mem_segment (right_mem_Icc.mpr h.order.le)) (h.analytic.mono h.sub)
    have ha : AnalyticOnNhd ℂ (F t) V := fun w hw => analyticAt_const.fun_sub (hH w hw).deriv
    exact ha.differentiableOn.mono (fun w hmem => (hw w hmem).1 (mem_closedBall_self h.width.le))
  refine ⟨fun t => realTaylorCoeff (F t) (lineProjection t z),
    fun t n => realTaylorCoeff_le hρ (hdisc t).1 (hdisc t).2 n, ?_⟩
  intro t x hx
  have hv : infDist x (lineProjection t '' K) ≤ 2*ρ := by
    refine (infDist_le_dist_of_mem (mem_image_of_mem _ hy)).trans ?_
    refine (dist_triangle _ (lineProjection t z) _).trans ?_
    linarith [hs t, show dist x (lineProjection t z) < ρ by rwa [Real.dist_eq]]
  rw [ovalFamilyGamma, ovalGamma, hχ _ ⟨infDist_nonneg,hv⟩, one_mul]
  exact realTaylorCoeff_hasSum (hdisc t).1 hx

#print axioms realTaylorCoeff_le
#print axioms realTaylorCoeff_hasSum
#print axioms ovalGamma_segment_bound
#print axioms ovalGamma_segment_taylor
end Wigner.Oval
