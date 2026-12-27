module
public import AngularDecayCut
public import RealChart

@[expose] public section

/-!
The constant in bp:angular from the actual holomorphic chord data.
The same two Cauchy collars give the same stripError as on the real axis.
-/

noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Metric Wigner.Fock

variable {R σ δ ε : ℝ} {a b : ℝ → ℝ} {g : ℝ → ℂ → ℂ}
  {U V W : Set ℂ} {G : ℂ → ℂ → ℂ} {A B : ℂ → ℂ}

/-- An endpoint norm bound suffices on the complex band. No use of an
ordering or conjugation of the two continued endpoints is made. -/
theorem complex_stripError_bound {u v : ℂ} {k : ℂ → ℂ} {x : ℝ}
    (hd : 0 < δ) (he : 0 ≤ ε) (ho : IsOpen V) (hV : Convex ℝ V)
    (hs : ∀ z ∈ V, closedBall z δ ⊆ W) (hx : closedBall (x : ℂ) δ ⊆ V)
    (hu : u ∈ V) (hv : v ∈ V) (hk : AnalyticOnNhd ℂ k W) (hε : ∀ z ∈ W, ‖k z - 1‖ ≤ ε)
    (hu' : ‖u‖ ≤ R) (hv' : ‖v‖ ≤ R) (hx' : |x| ≤ R) :
    ‖interiorF k u v x‖ ≤ stripError R δ ε := by
  have hm : ‖(x : ℂ) - (u + v) / 2‖ ≤ 2 * R := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    linarith [norm_add_le u v]
  have hl : ‖((v - u) / 2) ^ 2 / (π : ℂ)‖ ≤ R ^ 2 / π := by
    rw [norm_div, norm_pow, norm_div, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    exact pow_le_pow_left₀ (by positivity) (by linarith [norm_sub_le v u]) 2
  refine (interiorF_bound hV ho hu hv hk hε hd hs hx).trans ?_
  exact div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hm) he)
    (mul_le_mul_of_nonneg_right hl (by positivity))) hd.le

/-- A single open angular neighborhood of the closed band and uniform
spatial collars yield decay for the precise physical cutoff average.
Only the real multiplier is required to be periodic. -/
theorem angularCoeff_cutGamma_chart
    (hσ : 0 ≤ σ) (hR : 0 < R) (hd : 0 < δ) (he : 0 ≤ ε)
    (hU : IsOpen U) (hband : angleBand σ ⊆ U) (ho : IsOpen V) (hV : Convex ℝ V)
    (hinner : ∀ x : ℝ, |x| ≤ R → closedBall (x : ℂ) δ ⊆ V)
    (houter : ∀ z ∈ V, closedBall z δ ⊆ W)
    (hG : AnalyticOnNhd ℂ (Function.uncurry G) (U ×ˢ W))
    (ha : AnalyticOnNhd ℂ A U) (hb : AnalyticOnNhd ℂ B U)
    (ma : MapsTo A U V) (mb : MapsTo B U V)
    (hbound : ∀ z ∈ angleBand σ, ‖A z‖ ≤ R ∧ ‖B z‖ ≤ R ∧ ∀ y ∈ W, ‖G z y - 1‖ ≤ ε)
    (htrace : ∀ t : ℝ, EqOn (G t) (g t) V ∧ A t = ↑(a t) ∧ B t = ↑(b t))
    (hp : ∀ x, Function.Periodic (fun t => cutGamma R a b g (t, x)) (2 * π))
    (ρ : ℝ) (j : ℤ) :
    ‖angularCoeff (ridgeAverage (cutGamma R a b g)) ρ j‖ ≤
      stripError R δ ε * exp (-σ * |(j : ℝ)|) := by
  have hsub : V ⊆ W := fun z hz => houter z hz (mem_closedBall_self hd.le)
  have hg : AnalyticOnNhd ℂ (Function.uncurry G) (U ×ˢ V) :=
    hG.mono (prod_mono Subset.rfl hsub)
  have ht (t : ℝ) : (t : ℂ) ∈ U := hband (by simpa [angleBand] using hσ)
  have hx (x : ℝ) (h : |x| ≤ R) : (x : ℂ) ∈ V :=
    hinner x h (mem_closedBall_self hd.le)
  have hc : ContinuousOn (fun p : ℝ × ℝ => interiorF (g p.1) (a p.1) (b p.1) p.2)
      {p | |p.2| ≤ R} :=
    interiorF_continuousOn_local fun t => ⟨U, V, G, A, B, hU, ho, hV, hg, ha, hb,
      ma, mb, ht t, hx, Eventually.of_forall htrace⟩
  refine angularCoeff_cutGamma_bound hσ (by unfold stripError; positivity) hp hc ?_ ρ j
  intro x hxr
  have hf := interiorF_joint hU ho hV hg ha hb ma mb
  refine ⟨fun z => interiorF (G z) (A z) (B z) x,
    (hf.curry_left (y := (x : ℂ))).mono (fun _ hz => ⟨hband hz, hx x hxr⟩), ?_, ?_⟩
  · intro t
    obtain ⟨htg, hta, htb⟩ := htrace t
    rw [← hta, ← htb]
    exact interiorF_congr_on ho hV (ma (ht t)) (mb (ht t)) (hx x hxr) htg
  · intro z hz
    obtain ⟨hu, hv, hε⟩ := hbound z hz
    exact complex_stripError_bound hd he ho hV houter (hinner x hxr)
      (ma (hband hz)) (mb (hband hz))
      ((hG.curry_right (x := z)).mono (fun _ hy => ⟨hband hz, hy⟩)) hε hu hv hxr

#print axioms complex_stripError_bound
#print axioms angularCoeff_cutGamma_chart

end Wigner.Strip.Interior
