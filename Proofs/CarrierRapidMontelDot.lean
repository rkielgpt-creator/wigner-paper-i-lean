module
public import CarrierDyadicProfileDot
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.UniformSpace.CompleteSeparated
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.Sequences

@[expose] public section

/-!
# Actual locally uniform entire limit in Paper I pp.17–18

The real compact bounds proved in the preceding module yield complex
bounds by the same doubled-disk Borel-Carathéodory estimate as the
manuscript's coefficient argument. Montel is implemented directly by
the Cauchy derivative estimate and the existing Mathlib Arzelà–Ascoli
theorem for compact convergence. No normal-family theorem is assumed.
SOURCE ONLY.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Filter Set Complex Metric Bornology
open scoped Topology

namespace CarrierRapidFamily
variable {F : ℂ→ℂ} (D : CarrierRapidFamily F)

def profile (n : ℕ) : ℂ→ℂ := carrierRapidProfile F (D.X n) (D.d n) (D.A n)

theorem profile_diff (hF : Differentiable ℂ F) (n : ℕ):
    Differentiable ℂ (D.profile n):=
  carrier_rapid_profile_differentiable hF _ _ _

theorem profile_real (hr : ∀ t:ℝ,(F t).im=0) (n:ℕ)(t:ℝ):
    (D.profile n (t:ℂ)).im=0:=by
  unfold profile
  rw [carrier_rapid_profile_real hr,Complex.ofReal_im]

theorem eventual_norm_bound (hF:Differentiable ℂ F)
    (hv:∀ x y:ℝ,(F ((x:ℂ)+(y:ℂ)*I)).re≤(F x).re)
    (R:ℝ)(hR:0<R):
    ∃ M:ℝ,0<M∧∀ᶠ n in atTop,∀ z:ℂ,‖z‖≤R→‖D.profile n z‖≤M:=by
  obtain ⟨B,hB,hBound⟩:=D.trace_bound (2*R) (by positivity)
  refine ⟨2*B+3,by linarith,?_⟩
  filter_upwards [hBound] with n hBn
  intro z hz
  have hMap : MapsTo (D.profile n) (ball 0 (2*R)) {w|w.re≤B}:=by
    intro w hw
    have hnorm:=mem_ball_zero_iff.mp hw
    change (D.profile n w).re≤B
    have hv' :=carrier_rapid_profile_vertical hv (D.X n) (D.d n) (D.A n)
      (D.A_pos n) w
    have hAbs:|w.re|≤2*R:=(abs_re_le_norm w).trans hnorm.le
    exact hv'.trans (hBn w.re hAbs)
  have hBall:z∈ball 0 (2*R):=mem_ball_zero_iff.mpr (by linarith)
  have h := Complex.borelCaratheodory hB (D.profile_diff hF n).differentiableOn hMap
    (by positivity : 0<2*R) hBall
  have h0:D.profile n 0=1:=D.value_zero n
  rw [h0,norm_one,one_mul] at h
  have hDen:0<2*R-‖z‖:=by linarith
  have h₁:2*B*‖z‖/(2*R-‖z‖)≤2*B:=by
    apply (div_le_iff₀ hDen).mpr
    have hp:=mul_nonneg hB.le (show 0≤R-‖z‖ by linarith)
    nlinarith only [hp]
  have h₂:(2*R+‖z‖)/(2*R-‖z‖)≤3:=
    (div_le_iff₀ hDen).mpr (by linarith)
  exact h.trans (add_le_add h₁ h₂)

/-- Finitely many early profiles are added without altering the
eventual estimate or the selected subsequence. -/
theorem all_norm_bound (hF:Differentiable ℂ F)
    (hv:∀ x y:ℝ,(F ((x:ℂ)+(y:ℂ)*I)).re≤(F x).re)
    (R:ℝ)(hR:0<R):
    ∃ M:ℝ,0<M∧∀ n:ℕ,∀ z:ℂ,‖z‖≤R→‖D.profile n z‖≤M:=by
  classical
  obtain ⟨B,hB,hEventually⟩:=D.eventual_norm_bound hF hv R hR
  obtain ⟨N,hN⟩:=eventually_atTop.mp hEventually
  have individual (n:ℕ):∃ b:ℝ,0≤b∧∀ z:ℂ,‖z‖≤R→‖D.profile n z‖≤b:=by
    have hbounded : IsBounded ((D.profile n) '' closedBall (0:ℂ) R):=
      ((isCompact_closedBall (0:ℂ) R).image (D.profile_diff hF n).continuous).isBounded
    obtain ⟨b,hb⟩:=isBounded_iff_forall_norm_le.mp hbounded
    refine ⟨max 0 b,le_max_left _ _,?_⟩
    intro z hz
    have hm:z∈closedBall (0:ℂ) R:=mem_closedBall_zero_iff.mpr hz
    exact (hb _ ⟨z,hm,rfl⟩).trans (le_max_right _ _)
  choose b hb using individual
  let M:=B+∑ n∈Finset.range N,b n
  have hSum : 0≤∑ n∈Finset.range N,b n:=Finset.sum_nonneg (fun n _=>(hb n).1)
  refine ⟨M,by dsimp [M];linarith,?_⟩
  intro n z hz
  by_cases h:N≤n
  · exact (hN n h z hz).trans (by dsimp [M];linarith)
  · have hmem:n∈Finset.range N:=Finset.mem_range.mpr (lt_of_not_ge h)
    have hsingle:=Finset.single_le_sum (fun n _=>(hb n).1) hmem
    exact ((hb n).2 z hz).trans (by dsimp [M];linarith)
end CarrierRapidFamily

/-- A Cauchy derivative bound on a fixed unit neighborhood, from a
common bound on the slightly larger absolute disk. -/
theorem carrier_cauchy_unit_deriv {G:ℕ→ℂ→ℂ}(hG:∀ n,Differentiable ℂ (G n))
    (x:ℂ)(M:ℝ)(hM:∀ n z,‖z‖≤‖x‖+2→‖G n z‖≤M)
    (n:ℕ)(z:ℂ)(hz:z∈closedBall x 1):
    ‖deriv (G n) z‖≤M:=by
  have hEq:Complex.cderiv 1 (G n) z=deriv (G n) z:=
    Complex.cderiv_eq_deriv isOpen_univ (hG n).differentiableOn (by norm_num)
      (subset_univ _)
  rw [←hEq]
  have hCircle : ∀ w ∈ sphere z 1, ‖G n w‖≤M:=by
    intro w hw
    have hwz:=mem_sphere.mp hw
    have hzx:=mem_closedBall.mp hz
    have h1:=dist_triangle w z x
    have h2:=dist_triangle w x 0
    simp only [dist_zero_right] at h2
    exact hM n w (by linarith)
  have h := Complex.norm_cderiv_le (z:=z) (f:=G n) (M:=M) (r:=1)
    (by norm_num) hCircle
  simpa using h

theorem carrier_entire_family_equicontinuous {G:ℕ→ℂ→ℂ}
    (hG:∀ n,Differentiable ℂ (G n))
    (hb:∀ R:ℝ,0<R→∃ M:ℝ,0<M∧∀ n z,‖z‖≤R→‖G n z‖≤M):
    Equicontinuous G:=by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨M,hM,hbound⟩:=hb (‖x‖+2) (by positivity)
  let δ:=min 1 (ε/(M+1))
  have hδ:0<δ:=lt_min zero_lt_one (div_pos hε (by linarith))
  refine ⟨δ,hδ,?_⟩
  intro y hy n
  have hy1:dist y x<1:=hy.trans_le (min_le_left _ _)
  have hyBall:y∈closedBall x 1:=mem_closedBall.mpr hy1.le
  have hxBall:x∈closedBall x 1:=mem_closedBall_self (by norm_num)
  have hDeriv (z:ℂ)(hz:z∈closedBall x 1):‖fderiv ℂ (G n) z‖≤M:=by
    rw [←norm_deriv_eq_norm_fderiv]
    exact carrier_cauchy_unit_deriv hG x M hbound n z hz
  have hLip:=Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _=>(hG n z)) hDeriv (convex_closedBall x 1) hxBall hyBall
  have hδe:dist y x<ε/(M+1):=hy.trans_le (min_le_right _ _)
  rw [dist_eq_norm] at hδe
  have hstrict:(M+1)*‖y-x‖<ε:=by
    rw [mul_comm]
    exact (lt_div_iff₀ (by linarith : 0<M+1)).mp hδe
  rw [dist_comm,dist_eq_norm]
  calc
    _≤M*‖y-x‖:=hLip
    _≤(M+1)*‖y-x‖:=mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _<_:=hstrict

/-- Montel's theorem for the actual entire sequence, derived from
the pinned library's compact-convergence Arzelà–Ascoli theorem. -/
theorem carrier_entire_family_montel {G:ℕ→ℂ→ℂ}
    (hG:∀ n,Differentiable ℂ (G n))
    (hb:∀ R:ℝ,0<R→∃ M:ℝ,0<M∧∀ n z,‖z‖≤R→‖G n z‖≤M):
    ∃ (g:ℂ→ℂ)(φ:ℕ→ℕ),StrictMono φ∧Differentiable ℂ g∧
      TendstoLocallyUniformly (fun n=>G (φ n)) g atTop:=by
  classical
  let Gc (n:ℕ):C(ℂ,ℂ):=⟨G n,(hG n).continuous⟩
  let S:Set C(ℂ,ℂ):=range Gc
  have hEq:=carrier_entire_family_equicontinuous hG hb
  have hEqS:Equicontinuous (fun i:S=>(i.val:ℂ→ℂ)):=by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨δ,hδ,hclose⟩:=Metric.equicontinuousAt_iff.mp (hEq x) ε hε
    refine ⟨δ,hδ,?_⟩
    intro y hy i
    obtain ⟨n,hn⟩:=i.property
    change Gc n=i.val at hn
    rw [←hn]
    exact hclose y hy n
  have hCover : ⋃₀ {K:Set ℂ|IsCompact K}=univ :=
    eq_univ_iff_forall.mpr (fun z=>mem_sUnion_of_mem (mem_singleton z) isCompact_singleton)
  let _ : T2Space (UniformOnFun ℂ ℂ {K:Set ℂ|IsCompact K}) :=
    UniformOnFun.t2Space_of_covering hCover
  have hEmb : Topology.IsClosedEmbedding
      (UniformOnFun.ofFun {K:Set ℂ|IsCompact K} ∘ (fun f:C(ℂ,ℂ)=>(f:ℂ→ℂ))) :=
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  have hCompact:IsCompact (closure S):=
    ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (𝔖:={K:Set ℂ|IsCompact K})
      (fun _ h=>h) hEmb
      (fun K _=>hEqS.equicontinuousOn K)
      (fun _ _ z _=>by
        obtain ⟨M,hM,hB⟩:=hb (‖z‖+1) (by positivity)
        refine ⟨closedBall (0:ℂ) M,isCompact_closedBall _ _,?_⟩
        intro f hf
        obtain ⟨n,rfl⟩:=hf
        apply mem_closedBall_zero_iff.mpr
        exact hB n z (by linarith))
  obtain ⟨g,_hg,φ,hφ,hConv⟩:=hCompact.tendsto_subseq
    (fun n=>subset_closure (mem_range_self n):∀ n,Gc n∈closure S)
  have hloc:TendstoLocallyUniformly (fun n=>G (φ n)) g atTop:=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hConv
  have hlocOn:TendstoLocallyUniformlyOn (fun n=>G (φ n)) g atTop univ:=
    tendstoLocallyUniformlyOn_univ.mpr hloc
  have hDiff:Differentiable ℂ g:=differentiableOn_univ.mp
    (hlocOn.differentiableOn (Eventually.of_forall fun n=>(hG (φ n)).differentiableOn) isOpen_univ)
  exact ⟨g,φ,hφ,hDiff,hloc⟩

theorem carrier_rapid_limit {F:ℂ→ℂ}(D:CarrierRapidFamily F)
    (hF:Differentiable ℂ F)(hr:∀ t:ℝ,(F t).im=0)
    (hv:∀ x y:ℝ,(F ((x:ℂ)+(y:ℂ)*I)).re≤(F x).re):
    ∃ (g:ℂ→ℂ)(φ:ℕ→ℕ),StrictMono φ∧Differentiable ℂ g∧
      TendstoLocallyUniformly (fun n=>D.profile (φ n)) g atTop∧
      (∀ t:ℝ,(g t).im=0)∧(∀ t:ℝ,0≤(g t).re)∧
      Monotone (fun t:ℝ=>(g t).re)∧g 0=1∧g 1=2:=by
  obtain ⟨g,φ,hφ,hg,hConv⟩:=carrier_entire_family_montel
    (D.profile_diff hF) (D.all_norm_bound hF hv)
  have hφTop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hConvOn:TendstoLocallyUniformlyOn (fun n=>D.profile (φ n)) g atTop univ:=
    tendstoLocallyUniformlyOn_univ.mpr hConv
  have hpoint (z:ℂ) : Tendsto (fun n=>D.profile (φ n) z) atTop (𝓝 (g z)):=
    hConvOn.tendsto_at (mem_univ z)
  refine ⟨g,φ,hφ,hg,hConv,?_,?_,?_,?_,?_⟩
  · intro t
    have hi: Tendsto (fun n=>(D.profile (φ n) t).im) atTop (𝓝 (g t).im):=
      continuous_im.continuousAt.tendsto.comp (hpoint t)
    have hz: Tendsto (fun n=>(D.profile (φ n) t).im) atTop (𝓝 0):=by
      simpa only [D.profile_real hr] using (tendsto_const_nhds (x:=0):Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0))
    exact tendsto_nhds_unique hi hz
  · intro t
    have hRe: Tendsto (fun n=>(D.profile (φ n) t).re) atTop (𝓝 (g t).re):=
      continuous_re.continuousAt.tendsto.comp (hpoint t)
    apply ge_of_tendsto hRe
    filter_upwards [hφTop.eventually (D.trace_nonneg |t| (abs_nonneg t))] with n hn
    exact hn t le_rfl
  · intro s t hst
    have hs: Tendsto (fun n=>(D.profile (φ n) s).re) atTop (𝓝 (g s).re):=
      continuous_re.continuousAt.tendsto.comp (hpoint s)
    have ht: Tendsto (fun n=>(D.profile (φ n) t).re) atTop (𝓝 (g t).re):=
      continuous_re.continuousAt.tendsto.comp (hpoint t)
    apply le_of_tendsto_of_tendsto hs ht
    filter_upwards [hφTop.eventually (D.trace_monotone (max |s| |t|) ((abs_nonneg s).trans (le_max_left _ _)))] with n hn
    exact hn s t (le_max_left _ _) (le_max_right _ _) hst
  · apply tendsto_nhds_unique (hpoint 0)
    simpa only [CarrierRapidFamily.profile,D.value_zero] using
      (tendsto_const_nhds (x:=(1:ℂ)):Tendsto (fun _ : ℕ=>(1:ℂ)) atTop (𝓝 1))
  · apply tendsto_nhds_unique (hpoint 1)
    simpa only [CarrierRapidFamily.profile,D.value_one] using
      (tendsto_const_nhds (x:=(2:ℂ)):Tendsto (fun _ : ℕ=>(2:ℂ)) atTop (𝓝 2))

#print axioms carrier_entire_family_equicontinuous
#print axioms carrier_entire_family_montel
#print axioms carrier_rapid_limit
end Wigner.NegativeCorrection
