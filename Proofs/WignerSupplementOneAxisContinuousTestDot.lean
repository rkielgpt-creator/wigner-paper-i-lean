module
public import WignerSupplementOneAxisWordTranslationBoundDot
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

@[expose] public section

/-! # Continuous bounded test transport

Uniformity of the normalized estimate in the test's sup norm allows
approximation on only the two compact image sets of the word.
The test need not be C¹ and no uniform derivative bound on its
approximation is assumed. This is the actual bridge to ambient
right-translation matrix coefficients. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix WignerPaperISteinStreet MeasureTheory Set Filter
open scoped Matrix Matrix.Norms.Operator ContDiff Topology ENNReal BigOperators

theorem lineSmoothApprox_on_compact_dot {f : LineRawPoint→ℂ} (hf : Continuous f)
    {M : ℝ} (hM : 0≤M) (hB : ∀ q,‖f q‖≤M)
    {K : Set LineRawPoint} (hK : IsCompact K) {δ : ℝ} (hδ : 0<δ) :
    ∃ g : LineRawPoint→ℂ,ContDiff ℝ ∞ g ∧ (∀ q,‖g q‖≤3*M) ∧
      ∀ q∈K,‖g q-f q‖≤δ := by
  have hu : UniformContinuousOn f (Metric.cthickening 1 K) :=
    hK.cthickening.uniformContinuousOn_of_continuous hf.continuousOn
  rcases Metric.uniformContinuousOn_iff.mp hu δ hδ with ⟨ρ,hρ,hρb⟩
  obtain ⟨g,hg,hgA⟩:=hf.exists_contDiff_dist_le_of_forall_mem_ball_dist_le
    (lt_min one_pos hρ)
  refine ⟨g,hg,?_,?_⟩
  · intro q
    have hD:=hgA q (2*M) (fun x _=>by rw [dist_eq_norm];exact (norm_sub_le _ _).trans (by linarith [hB x,hB q]))
    rw [dist_eq_norm] at hD
    calc
      ‖g q‖=‖(g q-f q)+f q‖:=by rw [sub_add_cancel]
      _≤‖g q-f q‖+‖f q‖:=norm_add_le _ _
      _≤3*M:=by linarith [hB q]
  · intro q hq
    have hh:=hgA q δ (fun w hw=>by
      rw [Metric.mem_ball,lt_min_iff] at hw
      exact (hρb w (Metric.mem_cthickening_of_dist_le _ q _ _ hq hw.1.le) _
        (Metric.self_subset_cthickening _ hq) hw.2).le)
    simpa only [dist_eq_norm] using hh

def lineMovingArgument (e σ k η : ℝ) (flip:Bool) (h : LineRawPoint)
    (t:ℝ) (p:LineRawPoint) : LineRawPoint :=
  lineSafeProduct e σ k η (lineSafeWord e σ k η flip p) (linePathTime t • h)

theorem lineMovingArgument_continuous_dot (e σ k η : ℝ) (flip:Bool) (h:LineRawPoint) (t:ℝ):
    Continuous (lineMovingArgument e σ k η flip h t) := by
  have hw := (lineSafeWord_smooth_dot e σ k η flip).continuous
  unfold lineMovingArgument
  fun_prop

theorem lineMovingTest_approx_bound_dot (e σ k η : ℝ) (flip:Bool) (h:LineRawPoint)
    (t:ℝ) {r δ : ℝ} {f g:LineRawPoint→ℂ} (hf:Continuous f) (hg:Continuous g)
    {a:LineRawPoint→ℂ} (ha:Continuous a) (hs:∀ p,r<‖p‖→a p=0)
    (happrox:∀ p,‖p‖≤r→‖g (lineMovingArgument e σ k η flip h t p)-
      f (lineMovingArgument e σ k η flip h t p)‖≤δ) :
    ‖(∫ p,a p*lineMovingTest e σ k η flip h g t p)-
      (∫ p,a p*lineMovingTest e σ k η flip h f t p)‖≤δ*(∫ p,‖a p‖) := by
  let u:=lineMovingArgument e σ k η flip h t
  have hu:=lineMovingArgument_continuous_dot e σ k η flip h t
  have hsa:=lineCompactSupport_of_ball_dot hs
  have hI:Integrable (fun p=>a p*g (u p)) volume :=
    (ha.mul (hg.comp hu)).integrable_of_hasCompactSupport hsa.mul_right
  have hJ:Integrable (fun p=>a p*f (u p)) volume :=
    (ha.mul (hf.comp hu)).integrable_of_hasCompactSupport hsa.mul_right
  change ‖(∫ p,a p*g (u p))-(∫ p,a p*f (u p))‖≤_
  rw [←integral_sub hI hJ,←integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (hI.sub hJ).norm
    (ha.norm.integrable_of_hasCompactSupport hsa.norm |>.const_mul δ)
  intro p
  simp only [Pi.sub_apply]
  rw [←mul_sub,norm_mul]
  by_cases hp:‖p‖≤r
  · rw [mul_comm δ]
    exact mul_le_mul_of_nonneg_left (happrox p hp) (norm_nonneg _)
  · simp [hs p (lt_of_not_ge hp)]

theorem lineWord_translation_continuous_dot (e : ℝ) (he:e≠0) {r:ℝ} (hr:0<r) :
    ∃ η₀ lam₀ C : ℝ,0<η₀∧0<lam₀∧0≤C∧lam₀≤1∧η₀≤1∧
      ∀ σ k η : ℝ,σ∈Icc (0:ℝ) 1→k∈Icc (-(1/2:ℝ)) (1/2)→
      σ≠0→k≠0→η≠0→|η|≤η₀→∀ flip:Bool,
      ∀ lam:ℝ,0<lam→lam≤lam₀→∀ h:LineRawPoint,‖h‖≤lam^41→
      ∀ A M:ℝ,0≤A→0≤M→∀ a:LineRawPoint→ℂ,ContDiff ℝ 1 a→
        (∀ p,r<‖p‖→a p=0)→(∀ p,‖a p‖≤A)→
        (∀ p j,‖fderiv ℝ a p (Pi.single j 1)‖≤A)→
      ∀ f:LineRawPoint→ℂ,Continuous f→(∀ q,‖f q‖≤M)→
        ‖(∫ p,a p*lineMovingTest e σ k η flip h f 1 p)-
          (∫ p,a p*lineMovingTest e σ k η flip h f 0 p)‖≤C*A*M*lam := by
  obtain ⟨η₀,lam₀,C,hη₀,hlam₀,hC,hlam₁,hη₁,hU⟩:=lineWord_translation_uniform_dot e he hr
  refine ⟨η₀,lam₀,3*C,hη₀,hlam₀,by positivity,hlam₁,hη₁,?_⟩
  intro σ k η hσ hk hσn hkn hηn hη flip lam hlam hlamlam h hh A M hA hM a ha hs ha0 ha1 f hf hfB
  let K0:=(lineMovingArgument e σ k η flip h 0) '' Metric.closedBall (0:LineRawPoint) r
  let K1:=(lineMovingArgument e σ k η flip h 1) '' Metric.closedBall (0:LineRawPoint) r
  have hK:IsCompact (K0∪K1):=
    ((isCompact_closedBall _ _).image (lineMovingArgument_continuous_dot e σ k η flip h 0)).union
      ((isCompact_closedBall _ _).image (lineMovingArgument_continuous_dot e σ k η flip h 1))
  let If:=fun t=>∫ p,a p*lineMovingTest e σ k η flip h f t p
  let V:=∫ p,‖a p‖
  have hV:0≤V:=integral_nonneg (fun _=>norm_nonneg _)
  by_contra! hlt
  let δ:=(‖If 1-If 0‖-3*C*A*M*lam)/(4*(V+1))
  have hδ:0<δ:=div_pos (sub_pos.mpr hlt) (by positivity)
  obtain ⟨g,hg,hgB,hgf⟩:=lineSmoothApprox_on_compact_dot hf hM hfB hK hδ
  let Ig:=fun t=>∫ p,a p*lineMovingTest e σ k η flip h g t p
  have hg1:‖Ig 1-Ig 0‖≤C*A*(3*M)*lam:=
    hU σ k η hσ hk hσn hkn hηn hη flip lam hlam hlamlam h hh A (3*M) hA
      (by positivity) a ha hs ha0 ha1 g (hg.of_le (by simp)) hgB
  have hg0:‖Ig 0-If 0‖≤δ*V:=
    lineMovingTest_approx_bound_dot e σ k η flip h 0 hf hg.continuous ha.continuous hs
      (fun p hp=>hgf _ (Or.inl ⟨p,by simpa [Metric.mem_closedBall,dist_zero_right] using hp,rfl⟩))
  have hg2:‖Ig 1-If 1‖≤δ*V:=
    lineMovingTest_approx_bound_dot e σ k η flip h 1 hf hg.continuous ha.continuous hs
      (fun p hp=>hgf _ (Or.inr ⟨p,by simpa [Metric.mem_closedBall,dist_zero_right] using hp,rfl⟩))
  have hF:‖If 1-If 0‖≤3*C*A*M*lam+2*δ*V:=by
    rw [show If 1-If 0=(If 1-Ig 1)+(Ig 1-Ig 0)+(Ig 0-If 0) by abel]
    calc
      _≤(‖If 1-Ig 1‖+‖Ig 1-Ig 0‖)+‖Ig 0-If 0‖:=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _≤δ*V+C*A*(3*M)*lam+δ*V:=add_le_add
        (add_le_add (by rw [norm_sub_rev];exact hg2) hg1) hg0
      _=_:=by ring
  have hd:δ*(4*(V+1))=‖If 1-If 0‖-3*C*A*M*lam:=
    div_mul_cancel₀ _ (by positivity)
  nlinarith only [hF,hd,hδ,hV,mul_nonneg hδ.le hV]

#print axioms lineSmoothApprox_on_compact_dot
#print axioms lineMovingArgument_continuous_dot
#print axioms lineMovingTest_approx_bound_dot
#print axioms lineWord_translation_continuous_dot
end Wigner.SupplementLine
end
