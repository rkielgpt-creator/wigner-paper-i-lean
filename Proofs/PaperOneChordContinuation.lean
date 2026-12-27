module
public import ChordGeometry
public import AngularDecayChart

@[expose] public section

/-! Joint continuation on a fixed neighborhood of the closed strip and
the real unit interval. All constants are chosen before the radial function. -/
noncomputable section
namespace Wigner.Strip.Chord
open Set Metric MeasureTheory Wigner.Fock Wigner.Strip.Interior

theorem complex_interior_bound {R δ ε : ℝ} {V W : Set ℂ}
    {u v x : ℂ} {k : ℂ → ℂ}
    (hd : 0 < δ) (he : 0 ≤ ε) (ho : IsOpen V) (hV : Convex ℝ V)
    (hs : ∀ z ∈ V, closedBall z δ ⊆ W) (hx : closedBall x δ ⊆ V)
    (hu : u ∈ V) (hv : v ∈ V) (hk : AnalyticOnNhd ℂ k W) (hε : ∀ z ∈ W, ‖k z - 1‖ ≤ ε)
    (hu' : ‖u‖ ≤ R) (hv' : ‖v‖ ≤ R) (hx' : ‖x‖ ≤ R) :
    ‖interiorF k u v x‖ ≤ stripError R δ ε := by
  have hm : ‖x - (u + v) / 2‖ ≤ 2 * R := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, Complex.norm_ofNat]
    linarith [norm_add_le u v]
  have hl : ‖((v - u) / 2) ^ 2 / (Real.pi : ℂ)‖ ≤ R ^ 2 / Real.pi := by
    rw [norm_div, norm_pow, norm_div, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    exact pow_le_pow_left₀ (by positivity) (by linarith [norm_sub_le v u]) 2
  refine (interiorF_bound hV ho hu hv hk hε hd hs hx).trans ?_
  exact div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hm) he)
    (mul_le_mul_of_nonneg_right hl (by positivity))) hd.le

set_option maxHeartbeats 1000000 in
theorem chord_continuation {σ s : ℝ} (hσ : 0 < σ) (hs : σ < s) :
    ∃ (U Z : Set ℂ) (C e : ℝ), IsOpen U ∧ IsOpen Z ∧
      {t : ℂ | |t.im| ≤ σ} ⊆ U ∧ (∀ x : ℝ, |x| ≤ 1 → (x : ℂ) ∈ Z) ∧
      0 < C ∧ 0 < e ∧ ∀ {ε : ℝ} {f : ℂ → ℂ}, 0 ≤ ε → ε < e →
      Function.Periodic f (2 * Real.pi) →
      AnalyticOnNhd ℂ f {z : ℂ | |z.im| < s} →
      (∀ z : ℂ, |z.im| < s → ‖f z - 1‖ ≤ ε) →
      (∀ u : ℝ, (f u).im = 0) → Convex ℝ (radialBody f) →
      ∃ (A B : ℂ → ℂ) (G : ℂ → ℂ → ℂ), AnalyticOnNhd ℂ A U ∧ AnalyticOnNhd ℂ B U ∧
        AnalyticOnNhd ℂ (Function.uncurry G) (U ×ˢ Z) ∧
        AnalyticOnNhd ℂ (fun p : ℂ × ℂ => interiorF (G p.1) (A p.1) (B p.1) p.2) (U ×ˢ Z) ∧
        (∀ t ∈ U, ∀ z ∈ Z, ‖G t z - 1‖ ≤ C * ε ∧
                          ‖interiorF (G t) (A t) (B t) z‖ ≤ C * ε) ∧
        ∀ t : ℝ, A t = ↑(A t).re ∧ B t = ↑(B t).re ∧
          ‖A t + 1‖ ≤ C * ε ∧ ‖B t - 1‖ ≤ C * ε ∧
          lineProjection t '' radialBody f = Icc (A t).re (B t).re ∧
          chordSlice (radialBody f) t =ᵐ[volume]
            (Ioc (A t).re (B t).re).indicator (fun u : ℝ =>
              2 * (↑(Real.sqrt ((u - (A t).re) * ((B t).re - u))) : ℂ) * G t u) := by
  let τ := (σ + s) / 2
  let U := {t : ℂ | |t.im| < τ}
  have hστ : σ < τ := by unfold τ; linarith
  have hτs : τ < s := by unfold τ; linarith
  have hU : IsOpen U := isOpen_lt Complex.continuous_im.abs continuous_const
  obtain ⟨V,W,r,R,δ,K,C,e,hr,hR,hd,ho,hv,_,_,hin,hout,hK,hC,he,hchart⟩ :=
    radial_physical_chart (hσ.trans hστ) (show 0 < (s-τ)/2 by linarith)
      (show τ + (s-τ)/2 < s by linarith)
  let Z := ⋃ (x : ℝ) (_ : |x| ≤ 1), ball (x : ℂ) δ
  have hZ : IsOpen Z := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  have hzin (z : ℂ) (hz : z ∈ Z) : closedBall z δ ⊆ V ∧ ‖z‖ ≤ R + δ := by
    obtain ⟨x,h⟩ := mem_iUnion.mp hz
    obtain ⟨hx,hxz⟩ := mem_iUnion.mp h
    have hdist := mem_ball.mp hxz
    have hxr : |x| ≤ R := hx.trans (hr.trans hR).le
    constructor
    · intro y hy
      apply hin x (abs_le.mp hxr)
      exact mem_closedBall.mpr (by linarith [mem_closedBall.mp hy, dist_triangle y z (x:ℂ)])
    · have hx' : ‖(x : ℂ)‖ ≤ R := by rwa [Complex.norm_real,Real.norm_eq_abs]
      have htri := dist_triangle z (x : ℂ) 0
      rw [dist_zero_right, dist_zero_right] at htri
      linarith
  have hvz : Z ⊆ V := fun z hz => (hzin z hz).1 (mem_closedBall_self hd.le)
  have hvw : V ⊆ W := fun z hz => hout z hz (mem_closedBall_self hd.le)
  let D := max K (max C (stripError (R + δ) δ C))
  have hdK : K ≤ D := le_max_left _ _
  have hdC : C ≤ D := le_max_of_le_right (le_max_left _ _)
  have hdF : stripError (R + δ) δ C ≤ D := le_max_of_le_right (le_max_right _ _)
  refine ⟨U,Z,D,e,hU,hZ,(fun _ ht => lt_of_le_of_lt ht hστ),
    (fun x hx => mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hx,mem_ball_self hd⟩⟩),hK.trans_le hdK,he,?_⟩
  intro ε f hε hε' hp hf hb hi hc
  obtain ⟨_,_,A,B,G,ha,hb',hg,ma,mb,hbounds,hreal⟩ := hchart hε hε' hp hf hb hi hc
  have hgv : AnalyticOnNhd ℂ (Function.uncurry G) (U ×ˢ V) :=
    hg.mono (fun _ h => ⟨h.1,hvw h.2⟩)
  refine ⟨A,B,G,ha,hb',hgv.mono (fun _ h => ⟨h.1,hvz h.2⟩),
    (interiorF_joint hU ho hv hgv ha hb' ma mb).mono (fun _ h => ⟨h.1,hvz h.2⟩),?_,?_⟩
  · intro t ht z hz
    obtain ⟨hu,hw,hk⟩ := hbounds t ht
    refine ⟨(hk z (hvw (hvz hz))).trans (mul_le_mul_of_nonneg_right hdC hε),?_⟩
    refine (complex_interior_bound hd (mul_nonneg hC.le hε) ho hv hout (hzin z hz).1
      (ma ht) (mb ht) ((hg.curry_right (x := t)).mono (fun _ h => ⟨ht,h⟩)) hk
      (hu.trans (by linarith : r ≤ R + δ)) (hw.trans (by linarith)) (hzin z hz).2).trans ?_
    convert mul_le_mul_of_nonneg_right hdF hε using 1
    unfold stripError
    ring
  · intro t
    obtain ⟨a,b,u,v,w⟩ := hreal t
    exact ⟨a,b,u.trans (mul_le_mul_of_nonneg_right hdK hε),
      v.trans (mul_le_mul_of_nonneg_right hdK hε),w⟩

#print axioms complex_interior_bound
#print axioms chord_continuation
end Wigner.Strip.Chord
