module
public import AnnularRadial
public import ChordLaw

@[expose] public section

/-!
# The two complex roots account for every physical chord
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's strip.tex 112-115 (blob 24243d13). A stationary contact consumes
both factors. A pair of distinct contacts exhausts them in either order.
-/
open Set Metric
open scoped Topology
noncomputable section
namespace Wigner.Strip.Chord

lemma TwoRoots.stationary {r R : ℝ} {X : ℂ → ℂ} {x a b u : ℂ}
    (h : TwoRoots r R X x a b) (hu : u ∈ ringRegion r R) (hx : X u = x)
    (hd : deriv X u = 0) : u = a ∧ u = b := by
  have he := (h.eq_iff hu).mp hx
  obtain ⟨_,_,_,_,Q,hQ,hn,hf⟩ := h
  have hxu : HasDerivAt X (((1*(u-b)+(u-a)*1)*Q u +
      (u-a)*(u-b)*deriv Q u) + 0) u := by
    rw [add_zero]
    apply HasDerivAt.congr_of_eventuallyEq
      (((((hasDerivAt_id' u).sub_const a).mul ((hasDerivAt_id' u).sub_const b)).mul
        (hQ u hu).differentiableAt.hasDerivAt).add_const x)
    exact (hf u hu).mono fun _ hz => sub_eq_iff_eq_add.mp hz
  rw [hxu.deriv] at hd
  have hne := hn u hu
  rcases he with rfl | rfl <;> simp [hne, sub_eq_zero] at hd ⊢ <;> exact hd

lemma TwoRoots.contacts {r R : ℝ} {X : ℂ → ℂ} {x a b u v : ℂ}
    (h : TwoRoots r R X x a b) (hu : u ∈ ringRegion r R) (hv : v ∈ ringRegion r R)
    (hx : X u = x) (hy : X v = x) (hd : u = v → deriv X u = 0) :
    (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  by_cases he : u = v
  · subst v
    exact Or.inl (h.stationary hu hx (hd rfl))
  rcases (h.eq_iff hu).mp hx with h₁ | h₁ <;>
    rcases (h.eq_iff hv).mp hy with h₂ | h₂ <;> grind

theorem counted_contact_law {σ η s : ℝ} (hη : 0 < η) (hs : σ + η < s) :
    ∃ e : ℝ, 0 < e ∧ ∀ {ε : ℝ} {f : ℂ → ℂ}, 0 ≤ ε → ε < e →
      Function.Periodic f (2 * Real.pi) →
      AnalyticOnNhd ℂ f {z : ℂ | |z.im| < s} →
      (∀ z : ℂ, |z.im| < s → ‖f z - 1‖ ≤ ε) →
      ∀ t : ℂ, |t.im| < σ → ContactLaw η f t := by
  obtain ⟨V,_,e,ho,_,_,hi,_,he,roots⟩ := radial_complex_roots hη hs
  have hS : IsCompact (Complex.ofReal '' Icc (-1) 1) :=
    isCompact_Icc.image Complex.continuous_ofReal
  obtain ⟨d,hd,hsub⟩ := hS.exists_thickening_subset_open ho hi
  obtain ⟨M,hM,coord⟩ := radial_coordinates hs
  refine ⟨min e (d/M), by positivity, ?_⟩
  intro ε f hε hsmall hp hf herr t ht u v x hu hv hxu hxv hstat j
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hsmall
  have hr := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hη)
  have hR := Real.one_lt_exp_iff.mpr hη
  have hmem {w : ℂ} (hw : ‖w‖ = 1) : w ∈ ringRegion (Real.exp (-η)) (Real.exp η) := by
    exact mem_of_mem_nhds (ring_nhds ⟨hr.trans_eq hw.symm,hw.trans_lt hR⟩)
  have hreal : diskX u = u.re := by
    rw [diskX, Complex.inv_eq_conj hu, Complex.add_conj, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring
  have hm : diskX u ∈ Complex.ofReal '' Icc (-1) 1 :=
    ⟨u.re, abs_le.mp ((Complex.abs_re_le_norm u).trans hu.le), hreal.symm⟩
  have hx : x ∈ V := by
    apply hsub
    refine mem_thickening_iff.mpr ⟨diskX u,hm,?_⟩
    rw [dist_eq_norm, ← hxu]
    exact ((coord hε hp hf herr).2.2 t ht u
      ⟨hr.le.trans hu.ge, hu.le.trans hR.le⟩).1.trans_lt
        (by rw [mul_comm]; exact (lt_div_iff₀ hM).mp h₂)
  obtain ⟨a,b,h,hmom,_,_⟩ := (roots hε h₁ hp hf herr).2 t ht x hx
  rw [momentAt, hmom j]
  rcases h.contacts (hmem hu) (hmem hv) hxu hxv hstat with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact add_comm _ _

#print axioms counted_contact_law
end Wigner.Strip.Chord
