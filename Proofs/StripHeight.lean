module
public import StripProfileGain
public import OvalRealGerm
public import Mathlib.Analysis.Complex.AbsMax

@[expose] public section

/-! Section 8. A periodic holomorphic phase real on the real axis grows
by an arbitrarily small multiple of the height on a narrow strip. -/
noncomputable section
namespace Wigner.Oval.StripProfile
open Real Set Filter Topology Metric
open scoped ComplexConjugate

variable {s : ℝ} {g : ℂ → ℂ}

theorem period_tube (hs : 0 < s) (p : ℂ → Prop)
    (hp : ∀ t : ℝ, ∀ᶠ z : ℂ in 𝓝 (t:ℂ), p z)
    (hper : ∀ z : ℂ, |z.im| < s → (p (z + 2*π) ↔ p z)) :
    ∃ d : ℝ, 0 < d ∧ d ≤ s ∧ ∀ z : ℂ, |z.im| < d → p z := by
  let K := Complex.ofReal '' Icc (0:ℝ) (2*π)
  have hc : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hi : K ⊆ interior {z : ℂ | p z} := by
    rintro _ ⟨x,_,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (hp x)
  obtain ⟨d,hd,hsub⟩ := hc.exists_thickening_subset_open isOpen_interior hi
  refine ⟨min d s,lt_min hd hs,min_le_right _ _,?_⟩
  intro z hz
  have hu : Function.Periodic (fun t : ℝ => p (t + z.im * Complex.I)) (2*π) := by
    intro t
    have h := hper ((t:ℂ) + z.im*Complex.I) (by simpa using (lt_min_iff.mp hz).2)
    push_cast
    rw [add_right_comm]
    exact propext h
  obtain ⟨x,⟨hx,hx'⟩,he⟩ := hu.exists_mem_Ico two_pi_pos z.re 0
  rw [zero_add] at hx'
  rw [Complex.re_add_im] at he
  rw [he]
  refine interior_subset (hsub ?_)
  refine mem_thickening_iff.mpr ⟨x, ⟨x,⟨hx,hx'.le⟩,rfl⟩,?_⟩
  simpa [dist_eq_norm, norm_mul] using (lt_min_iff.mp hz).1


theorem strip_preconnected (s : ℝ) :
    IsPreconnected {z : ℂ | |z.im| < s} := by
  have he : {z : ℂ | |z.im| < s} = Complex.imCLM.toLinearMap ⁻¹' Ioo (-s) s := by
    ext z
    simp [abs_lt]
  rw [he]
  exact ((convex_Ioo (-s) s).linear_preimage Complex.imCLM.toLinearMap).isPreconnected

theorem phase_tube (hs : 0 < s)
    (ha : AnalyticOnNhd ℂ g {z | |z.im| < s})
    (hr : ∀ t : ℝ, (g t).im = 0)
    (hp : ∀ z : ℂ, |z.im| < s → g (z + 2*π) = g z) :
    ∃ d : ℝ, 0 < d ∧ d ≤ s ∧ ∀ z : ℂ, |z.im| < d → |(deriv g z).im| < 1/16 := by
  apply period_tube hs
  · intro x
    have hx := ha (x:ℂ) (by simp [hs])
    have he : (conj ∘ g ∘ conj) =ᶠ[𝓝 (x:ℂ)] g := by
      filter_upwards [ReflectsAt.of_real hx (Eventually.of_forall hr)] with z hz
      simp [hz]
    have hd := he.deriv_eq
    simp only [deriv_conj_conj, Function.comp_apply, Complex.conj_ofReal] at hd
    have h0 := Complex.conj_eq_iff_im.mp hd
    exact ((Complex.continuous_im.continuousAt.comp hx.deriv.continuousAt).abs).eventually
      (gt_mem_nhds (by norm_num [Function.comp_def,h0] : |(deriv g x).im| < 1/16))
  · intro z hz
    have he : (fun u => g (u+2*π)) =ᶠ[𝓝 z] g := by
      filter_upwards [Complex.continuous_im.abs.continuousAt.eventually
        (gt_mem_nhds hz)] with u hu
      exact hp u hu
    have hd := he.deriv_eq
    rw [deriv_comp_add_const] at hd
    rw [hd]


theorem phase_upper {d t : ℝ} (hds : d ≤ s) (ht : 0 < t) (htd : 2*t < d)
    (ha : AnalyticOnNhd ℂ g {z | |z.im| < s})
    (h0 : ∀ x : ℝ, (g x).re ≤ 0)
    (hd : ∀ z : ℂ, |z.im| < d → |(deriv g z).im| < 1/16) (x : ℝ) :
    (g (x + (↑(2*t):ℂ)*Complex.I)).re ≤ t/8 := by
  let Z (z : ℂ) := (x:ℂ) + z*Complex.I
  let r (y : ℝ) := (g (Z y)).re
  have hz (z : ℂ) : HasDerivAt Z Complex.I z := by
    simpa only [one_mul] using (((hasDerivAt_id' z).mul_const Complex.I).const_add (x:ℂ))
  have hmem (y : ℝ) (hy : y ∈ Icc 0 (2*t)) : |(Z y).im| < d := by
    simpa [Z,abs_of_nonneg hy.1] using hy.2.trans_lt htd
  have hr (y : ℝ) (hy : y ∈ Icc 0 (2*t)) :
      HasDerivAt r (deriv g (Z y) * Complex.I).re y :=
    ((ha (Z y) ((hmem y hy).trans_le hds)).differentiableAt.hasDerivAt.comp
      (y:ℂ) (hz y)).real_of_complex
  have hb (y : ℝ) (hy : y ∈ Icc 0 (2*t)) : ‖(deriv g (Z y) * Complex.I).re‖ ≤ 1/16 := by
    simpa [Real.norm_eq_abs] using (hd _ (hmem y hy)).le
  have h := (convex_Icc 0 (2*t)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (hr y hy).hasDerivWithinAt) hb (left_mem_Icc.mpr (by positivity))
    (right_mem_Icc.mpr (by positivity))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_pos (by positivity : 0 < 2*t)] at h
  have hh := (le_abs_self _).trans h
  simp only [r,Z,Complex.ofReal_zero,zero_mul,add_zero] at hh
  linarith [h0 x]


theorem phase_positive (hs : 0 < s)
    (ha : AnalyticOnNhd ℂ g {z | |z.im| < s})
    (hr : ∀ x : ℝ, (g x).im = 0)
    (hp : ∀ z : ℂ, |z.im| < s → g (z + 2*π) = g z)
    (h0 : ∀ x : ℝ, (g x).re ≤ 0)
    (he : ∃ x : ℝ, (g x).re = 0)
    (hne : ∃ x : ℝ, (g x).re < 0) :
    ∃ t : ℝ, 0 < t ∧ 2*t < s ∧ ∃ x : ℝ, 0 < (g (x + (t:ℂ)*Complex.I)).re := by
  obtain ⟨d,hd,hds,hd'⟩ := period_tube hs (fun z => g (conj z) = conj (g z))
    (fun x => ReflectsAt.of_real (ha (x:ℂ) (by simp [hs])) (Eventually.of_forall hr))
    (by
      intro z hz
      simp only [map_add, map_mul, map_ofNat, Complex.conj_ofReal, hp z hz,
        hp (conj z) (by simpa using hz)])
  let U := {z : ℂ | |z.im| < d/2}
  have ho : IsOpen U := isOpen_lt Complex.continuous_im.abs continuous_const
  have hu (x : ℝ) : (x:ℂ) ∈ U := by simpa [U] using half_pos hd
  have hx : U ⊆ {z : ℂ | |z.im| < s} := fun z hz =>
    lt_trans hz ((half_lt_self hd).trans_le hds)
  have hgain : ∃ z ∈ U, 0 < (g z).re := by
    by_contra! h
    obtain ⟨x,hx0⟩ := he
    obtain ⟨y,hy⟩ := hne
    have hm : IsMaxOn (norm ∘ (fun z => Complex.exp (g z))) U (x:ℂ) := by
      intro z hz
      simp only [Function.comp_apply, Complex.norm_exp, hx0]
      exact Real.exp_le_exp.mpr (h z hz)
    have hh := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
      (strip_preconnected (d/2)) ho (ha.differentiableOn.mono hx).cexp (hu x) hm
    have ha' : ‖Complex.exp (g y)‖ = ‖Complex.exp (g x)‖ := hh (hu y)
    rw [Complex.norm_exp, Complex.norm_exp, Real.exp_eq_exp, hx0] at ha'
    exact hy.ne ha'

  obtain ⟨z,hz,hg⟩ := hgain
  change |z.im| < d/2 at hz
  have hn : z.im ≠ 0 := by
    intro heq
    have h := h0 z.re
    rw [show (z.re : ℂ) = z by apply Complex.ext <;> simp [heq]] at h
    exact hg.not_ge h
  refine ⟨|z.im|,abs_pos.mpr hn,by linarith,z.re,?_⟩
  rcases hn.lt_or_gt with h | h
  · have heq : (z.re:ℂ) + (↑|z.im|:ℂ) *Complex.I = conj z := by
      rw [abs_of_neg h]
      apply Complex.ext <;> simp
    rw [heq,hd' z (hz.trans (half_lt_self hd)),Complex.conj_re]
    exact hg
  · rwa [abs_of_pos h, Complex.re_add_im]

#print axioms period_tube
#print axioms phase_tube
#print axioms phase_upper
#print axioms phase_positive
end Wigner.Oval.StripProfile
