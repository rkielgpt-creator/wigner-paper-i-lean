module
public import OpposingLowResidualCount

@[expose] public section

/-! Uniform size and output support of the actual scalar residual
weight for every finite selection of bands. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.InverseCutoff
open Flandrin.OpposingShell (Data dyadic dyadic_pos)
open scoped Real Interval ComplexConjugate
variable {a b c d e M T r : ℝ} {H : VAmplitude} {ψE : ℝ → ℝ}

theorem selected_uniform (hp : Panel a b c d r) (hh : ChartMask a b c d H)
    (hE : Continuous ψE) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Params), 0 < p.rho → p.rho ≤ 1 →
      ∀ (e U V : ℝ) (x : ℝ × ℝ), ‖selectedWeight e ψE H p U V x‖ ≤ C := by
  have hs : IsCompact (basicBox a b c d ×ˢ Icc (-2:ℝ) 2) :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod isCompact_Icc
  obtain ⟨A,hA⟩ := hs.exists_bound_of_continuousOn hh.smooth.continuous.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=d+b)).exists_bound_of_continuousOn
    hE.continuousOn
  refine ⟨|A| * |B|,by positivity,?_⟩
  intro p hr hr' e U V x
  let y := selectedCoordinate e p (x,U,V)
  change ‖H y * (ψE (y.1.2.2+p.rho^2*y.1.1):ℂ)‖ ≤ _
  by_cases h : H y = 0
  · rw [h,zero_mul,norm_zero]
    positivity
  have hy : y.1 ∈ basicBox a b c d := Classical.byContradiction fun h' => h (hh.outside h' y.2)
  have hg : y.2 ∈ gBand := Classical.byContradiction fun h' => h (hh.band _ _ h')
  have h₁ := (hp.margin.trans hp.left).trans_le hy.1.1
  have h₂ := (hp.margin.trans hp.right).trans_le hy.2.2.1
  have he : y.1.2.2 + p.rho^2*y.1.1 ∈ Icc (0:ℝ) (d+b) :=
    ⟨by positivity,add_le_add hy.2.2.2
      ((mul_le_of_le_one_left h₁.le (pow_le_one₀ hr.le hr')).trans hy.1.2)⟩
  rw [norm_mul,Complex.norm_real]
  exact mul_le_mul ((hA y ⟨hy,abs_le.mp hg.2⟩).trans (le_abs_self _))
    ((hB _ he).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)

theorem residualWeight_bound (hp : Panel a b c d r) (hh : ChartMask a b c d H)
    (hE : Continuous ψE) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e M s T : ℝ, 0 < M → ∀ J : Finset Triple,
      (∀ p ∈ J, dyadic p.2.2 ≤ 1) → ∀ i x, ‖residualWeight e M s T ψE H J i x‖ ≤ C := by
  obtain ⟨B,hB,hb⟩ := selected_uniform hp hh hE
  have ha := hp.margin.trans hp.left
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (b/a) (by norm_num : (1:ℝ) < 4)
  have hn' : b ≤ a*4^n := by rw [mul_comm];exact ((div_lt_iff₀ ha).mp hn).le
  refine ⟨1+↑(3*(n+1))*B,by positivity,?_⟩
  intro e M s T hM J hJ i x
  let F (p : Triple) := selectedWeight e ψE H (dyadicParams M p) x.2.1 x.2.2 x.1
  let K := J.filter (fun p => p.1 = i)
  let I := K.filter (fun p => F p ≠ 0)
  have hc := selected_support_count ha hn' hh hM e ψE i x I (by
    intro p h
    obtain ⟨hk,hf⟩ := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_filter.mp hk).2,hf⟩)
  have hz : ∑ p ∈ I, F p = ∑ p ∈ K, F p :=
    Finset.sum_filter_of_ne fun _ _ h => h
  refine (norm_sub_le _ _).trans (add_le_add (retainedEnergyMask_bound _ _ _ _ _) ?_)
  change ‖∑ p ∈ K, F p‖ ≤ _
  rw [← hz]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g:=fun _ => B) ?_).trans ?_)
  · intro p h
    have h₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
    exact hb _ (dyadic_pos _) (hJ p h₁) _ _ _ _
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hB

theorem residualWeight_support {i : ℤ} {J : Finset Triple} {s : ℝ} {x : (ℝ × ℝ) × (ℝ × ℝ)}
    (hh : ChartMask a b c d H) (hT : 0 < T) (hM : 0 < M)
    (h : residualWeight e M s T ψE H J i x ≠ 0) :
    x.2.1 ≤ max ((2*T)^2) d * M := by
  by_contra! hx
  have hd := (mul_le_mul_of_nonneg_right (le_max_right _ _) hM.le).trans_lt hx
  have ht := (mul_le_mul_of_nonneg_right (le_max_left _ _) hM.le).trans_lt hx
  have hz : lowEnergyMask M (dyadic i) s T x.2 = 0 := by
    exact tinyMask_outer hM hT _ _ ht
  have ho (p : Triple) :
      selectedWeight e ψE H (dyadicParams M p) x.2.1 x.2.2 x.1 = 0 := by
    have hw : d < x.2.1/M := (lt_div_iff₀ hM).mpr hd
    rw [selectedWeight,hh.outside (fun h' => hw.not_ge h'.2.2.2),zero_mul]
  exact h (by simp only [residualWeight,hz,ho,Finset.sum_const_zero,sub_zero])

end Flandrin.OpposingTemporal.Stationary.Low
