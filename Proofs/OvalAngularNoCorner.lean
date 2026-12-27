module
public import OvalAngularComparison

@[expose] public section

/-! Excluding unequal one-sided slopes of the squared radial profile.
The derivative representative is the right derivative everywhere. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Wigner.Fock
open scoped NNReal Pointwise

variable {s : ℝ → ℝ} {θ a b : ℝ} {L : ℝ≥0}

private theorem angular_right_bound (hL : LipschitzWith L s) (t : ℝ) :
    ‖derivWithin s (Ioi t) t‖ ≤ L := by
  by_cases hd : DifferentiableWithinAt ℝ s (Ioi t) t
  · have h := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd.hasDerivWithinAt
    apply le_of_tendsto h.norm
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_field,norm_div,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr
      (show t < x from hx).ne'))]
    exact hL.norm_sub_le x t
  · rw [derivWithin_zero_of_not_differentiableWithinAt hd,norm_zero]
    positivity

private def tangentVector (q d : ℝ) : ℂ :=
  ↑(d/(2*√q)*exp (1-q) + √q*(exp (1-q)*(-d))) + Complex.I*↑(√q*exp (1-q))

private theorem tangentVector_im {q : ℝ} (hq : 0 < q) (d : ℝ) : 0 < (tangentVector q d).im := by
  simp only [tangentVector,Complex.add_im,Complex.ofReal_im,Complex.ofReal_re,Complex.mul_im,
    Complex.I_im,Complex.I_re,mul_zero,zero_add,one_mul]
  positivity

private theorem angular_tangent_vector {S : Set ℝ} (hs : 0 < s θ)
    (ha : HasDerivWithinAt s a S θ) :
    HasDerivWithinAt (radialMomentCurve s) (Complex.exp (θ*Complex.I) * tangentVector (s θ) a)
      S θ := by
  have hv := ((ha.sqrt hs.ne').fun_mul (ha.const_sub 1).exp).ofReal_comp
  have he := (((hasDerivAt_id' θ).ofReal_comp).mul_const Complex.I).cexp
  have ht := he.hasDerivWithinAt.fun_mul hv
  rw [Complex.ofReal_one,one_mul] at ht
  unfold tangentVector
  rw [mul_add, ← mul_assoc (Complex.exp _) Complex.I, add_comm]
  exact ht

private theorem tangentVector_ratio {q c : ℝ} (hq : 0 < q) (hc : 0 < c)
    (h : ↑(c*a) / tangentVector q a = ↑(c*b) / tangentVector q b) : a = b := by
  have hn (x) : tangentVector q x ≠ 0 := by
    intro he
    have hi := tangentVector_im hq x
    rw [he,Complex.zero_im] at hi
    exact irrefl _ hi
  have he := congrArg Complex.im ((div_eq_div_iff (hn _) (hn _)).mp h)
  simp only [tangentVector,Complex.add_im,Complex.ofReal_im,Complex.ofReal_re,Complex.mul_im,
    Complex.I_im,Complex.I_re,mul_zero,zero_add,one_mul,zero_mul,add_zero] at he
  exact mul_left_cancel₀ hc.ne' (mul_right_cancel₀ (by positivity : √q*exp (1-q) ≠ 0) he)

variable {K : Set ℂ} {r : ℝ → ℝ} {κ ρ l D : ℝ}

/-- Above the threshold, the squared profile is differentiable wherever it
has finite one-sided derivatives and its right derivative tends to the two
respective one-sided values. The two values are allowed to differ in the inputs. -/
theorem HasRadialMask.angular_no_corner (hr : HasRadialMask K r) (hK : IsCompact K)
    (hc : Continuous r) (hκ : 0 < κ) (hρ : |ρ| ≤ 1/2) (hl : 0 < l)
    (hs : ∀ t, l ≤ κ * r t^2) (hD : 0 ≤ D)
    (hE : ∀ᶠ k : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
      (hK.smul (√(κ*(k+ρ)))) ≤ D*exp (-l*k))
    (hL : LipschitzWith L (fun t => κ*r t^2))
    (hd : ∀ᵐ t, DifferentiableAt ℝ (fun u => κ*r u^2) t)
    (hγ : exp (-(critical-(1-l)/2)) < ‖radialMomentCurve (fun t => κ*r t^2) θ‖)
    (ha : HasDerivWithinAt (fun t => κ*r t^2) a (Ioi θ) θ)
    (hb : HasDerivWithinAt (fun t => κ*r t^2) b (Iio θ) θ)
    (hta : Tendsto (fun t => derivWithin (fun u => κ*r u^2) (Ioi t) t) (𝓝[>] θ) (𝓝 a))
    (htb : Tendsto (fun t => derivWithin (fun u => κ*r u^2) (Ioi t) t) (𝓝[<] θ) (𝓝 b)) :
    a = b ∧ HasDerivAt (fun t => κ*r t^2) a θ ∧
      ContinuousAt (fun t => derivWithin (fun u => κ*r u^2) (Ioi t) t) θ := by
  let s := fun t => κ*r t^2
  let w := fun t => exp (-ρ*s t)
  let g := fun t => (↑(w t * derivWithin s (Ioi t) t) : ℂ)
  have hp : Function.Periodic s (2*π) := hr.periodic.comp (fun x => κ*x^2)
  obtain ⟨U,hU⟩ := (hp.compact_of_continuous (by positivity) hL.continuous).bddAbove
  have hU' (t) : s t ∈ Icc l U := ⟨hs t, hU (mem_range_self t)⟩
  have hg' : Continuous w := (hL.continuous.const_mul _).rexp
  have hg : Measurable g :=
    Complex.continuous_ofReal.measurable.comp (hg'.measurable.mul (measurable_derivWithin_Ioi _))
  have hpw : Function.Periodic w (2*π) := hp.comp (fun x => exp (-ρ*x))
  obtain ⟨B,hB⟩ := (hpw.compact_of_continuous (by positivity) hg').isBounded.exists_norm_le
  have hgB (t) : ‖g t‖ ≤ B*L := by
    unfold g
    rw [Complex.norm_real,norm_mul]
    exact mul_le_mul (hB _ (mem_range_self t)) (angular_right_bound hL t)
      (norm_nonneg _) ((norm_nonneg _).trans (hB _ (mem_range_self t)))
  have hdf : ∀ᵐ t, HasDerivAt (angularDensity ρ s) (g t) t := by
    filter_upwards [hd,(angularDensity_regular hL hU' hd ρ).2] with t ht ht'
    unfold g
    rw [ht.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi t)]
    exact ht'
  have hpos : Tendsto (fun h : ℝ => θ+h) (𝓝[>] 0) (𝓝[>] θ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [id_eq,add_zero] using (tendsto_id.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).const_add θ
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact lt_add_of_pos_right θ (show 0 < h from hh)
  have hneg : Tendsto (fun h : ℝ => θ-h) (𝓝[>] 0) (𝓝[<] θ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [id_eq,sub_zero] using (tendsto_id.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).const_sub θ
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact sub_lt_self θ (show 0 < h from hh)
  have hθ : 0 < s θ := hl.trans_le (hs θ)
  have hv₁ := ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
    (angular_tangent_vector hθ ha)).comp hpos
  have hv₂ := ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp
    (angular_tangent_vector hθ hb)).comp hneg
  have hu₁ := (((hg'.tendsto _).mono_left nhdsWithin_le_nhds).mul hta).ofReal.comp hpos
  have hu₂ := (((hg'.tendsto _).mono_left nhdsWithin_le_nhds).mul htb).ofReal.comp hneg
  have he : a = b := by
    apply tangentVector_ratio hθ (show 0 < w θ from exp_pos _)
    apply hr.angular_slope_ratio hK hc hκ hρ hl hs hD hE hL hd hγ hg hgB hdf
      (tangentVector_im hθ _).ne' (tangentVector_im hθ _).ne' _ _ hu₁ hu₂
    · simpa only [Function.comp_def,slope_def_module,add_sub_cancel_left,
        Complex.real_smul,Complex.ofReal_inv,div_eq_inv_mul] using hv₁
    · simpa only [Function.comp_def,slope_def_module,sub_right_comm,sub_self,zero_sub,
        Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_neg,div_eq_inv_mul] using hv₂
  subst b
  refine ⟨rfl,(ha.union hb.Iic_of_Iio).hasDerivAt (by rw [Ioi_union_Iic]; exact univ_mem),?_⟩
  rw [continuousAt_iff_punctured_nhds,← nhdsLT_sup_nhdsGT,ha.derivWithin (uniqueDiffWithinAt_Ioi θ)]
  exact htb.sup hta

#print axioms HasRadialMask.angular_no_corner
end Wigner.Oval
end
