module
public import GenericStripArea

@[expose] public section

/-! Eventual production of a strict excess by one sign of the high-mode perturbation. -/
noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology Wigner.Fock Wigner.Strip.Generic

/-- For all large integers one sign of the high mode has strict excess at scale √k/m.
The conclusion holds for every compact set with the indicated perturbed radial profile. -/
theorem generic_eventual_sign_excess {s M : ℝ} {F : ℂ → ℂ}
    (hs : 0 < s)
    (hper : ∀ z : ℂ, |z.im| < s → F (z + 2*π) = F z)
    (hf : DifferentiableOn ℂ F {z : ℂ | |z.im| < s})
    (hreal : ∀ t : ℝ, (F t).im = 0)
    (hpos : ∀ t : ℝ, 0 < (F t).re) (hmax : ∀ t : ℝ, (F t).re ≤ M) :
    let r := fun t : ℝ => (F t).re
    ∃ m : ℝ, 0 < m ∧ IsLeast (range r) m ∧
      ∀ᶠ k : ℕ in atTop, ∃ z : ℝ, (z = -genericAmplitude k ∨ z = genericAmplitude k) ∧
        ∀ (K : Set ℂ) (hK : IsCompact K),
          HasRadialMask K (fun t => √((k : ℝ)/m^2)*(r t + z*cos ((k:ℝ)*t))) →
          0 < localizationExcess (h := 1) zero_lt_one hK := by
  intro r
  obtain ⟨m,hm,hmLeast,c,d,hc,hd,hΓ⟩ := generic_strip_gamma hs hper hf hreal hpos
  have hmin (t : ℝ) : m ≤ r t := hmLeast.2 (mem_range_self t)
  have hM : 0 < M := hm.trans_le ((hmin 0).trans (hmax 0))
  have hrc : Continuous r := by
    have ho : IsOpen {z : ℂ | |z.im| < s} := isOpen_lt Complex.continuous_im.abs continuous_const
    exact continuous_iff_continuousAt.mpr (fun t =>
      ((hf.differentiableAt (ho.mem_nhds (show (t:ℂ) ∈ {z : ℂ | |z.im| < s} by
        simpa using hs))).hasDerivAt.real_of_complex).continuousAt)
  have hpr : Function.Periodic r (2*π) := fun t => by
    exact congrArg Complex.re (by
      simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat] using
        hper (t:ℂ) (by simpa using hs))
  let B := 1 + (M+m)/m
  have hB : 0 < B := by unfold B; positivity
  have hsmall : ∀ᶠ k : ℕ in atTop, (k : ℝ)*genericAmplitude k <
      min (m/2) (m^2/(2*M)) := by
    have h : {x : ℝ | x < min (m/2) (m^2/(2*M))} ∈ 𝓝 0 :=
      gt_mem_nhds (lt_min (by positivity) (by positivity))
    simpa only [rpow_one] using (generic_scaled_amplitude_tendsto 1).eventually h
  refine ⟨m,hm,hmLeast,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),hsmall,
    generic_perturbation_eventually_large (m:=m) (B:=B) (δ:=1) (loss:=1) hc hd]
    with k hk hkl hlarge
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have h1k : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  let T := (k:ℝ)/m^2
  let η := genericAmplitude k
  have hη : 0 ≤ η := by unfold η genericAmplitude; positivity
  have hηm : η ≤ m := by
    have h₁ := (le_mul_of_one_le_left hη h1k).trans_lt ((lt_min_iff.mp hkl).1)
    linarith
  have hδ : 2*T*m*η ≤ 1 := by
    have ha := (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).mp ((lt_min_iff.mp hkl).1)
    unfold T
    field_simp
    nlinarith only [ha]
  have hL : 2*T*M*η ≤ 1 := by
    have ha := (lt_div_iff₀ (by positivity : 0 < 2*M)).mp ((lt_min_iff.mp hkl).2)
    unfold T
    field_simp
    nlinarith only [ha]
  obtain ⟨hI,z,hz,hzl⟩ := hΓ k hk η hη hηm
  have hzle : |z| ≤ η := by
    rcases hz with h | h
    · rw [h, abs_neg, abs_of_nonneg hη]
    · rw [h, abs_of_nonneg hη]
  refine ⟨z,hz,?_⟩
  intro K hK hmask
  have harea := HasRadialMask.generic_perturbation_area hk hm hM.le hmax hηm hzle hmask
  exact HasRadialMask.generic_selected_sign_excess hk hm hB hc hd hK hrc hpr
    (fun t => ⟨hmin t,hmax t⟩) hzle hδ hL hI hzl harea hlarge hmask

#print axioms generic_eventual_sign_excess

end Wigner.Oval
