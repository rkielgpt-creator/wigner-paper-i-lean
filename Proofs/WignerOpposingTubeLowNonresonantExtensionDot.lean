module
public import WignerOpposingTubeLowNonresonantDot
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! # Uniform smooth extension of the nonresonant reciprocal

The actual normalized phase derivative can vanish outside its
nonresonant band; a globally defined algebraic inverse is not globally
smooth. Extend it by a genuine smooth cutoff on the nonsingular
compact parameter chart. The extension is chosen before the individual
scales, and all jets on the entire actual bounded chart are uniformly
bounded. No assumption of absence of resonances outside the band. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set Filter
open scoped ContDiff BigOperators Topology

/-- Compact extension using a cutoff supported strictly inside the
open smoothness domain. The inverse itself is not assumed smooth
outside that domain. -/
theorem lowNonres_reciprocal_global_dot (b M u0 w0 m : ℝ)
    (hu0 : 0<u0) (hw0 : 0<w0) (hm : 0<m) :
    ∃ r : LowNonresPoint → ℂ, ContDiff ℝ ∞ r ∧
      (∀ p : LowNonresPoint, ‖p‖≤M →
        (1/4:ℝ)≤lowNonresRadDot b p → u0≤p 8 → w0≤p 9 →
        m≤|lowNonresNormalizedDerivativeDot b p| →
        r p=(lowNonresReciprocalDot b p:ℂ)) ∧
      ∀ n : ℕ, ∃ C : ℝ, 0<C ∧ ∀ p : LowNonresPoint, ‖p‖≤M →
        ‖iteratedFDeriv ℝ n r p‖≤C := by
  let K0 : Set LowNonresPoint := Metric.closedBall 0 M ∩
    (lowNonresRadDot b) ⁻¹' Ici (1/4:ℝ) ∩
    (fun p : LowNonresPoint=>p 8) ⁻¹' Ici u0 ∩
    (fun p : LowNonresPoint=>p 9) ⁻¹' Ici w0
  have hr : Continuous (lowNonresRadDot b) := by unfold lowNonresRadDot; fun_prop
  have hU : Continuous (fun p : LowNonresPoint=>p 8) := by fun_prop
  have hW : Continuous (fun p : LowNonresPoint=>p 9) := by fun_prop
  have hK0 : IsCompact K0 :=
    (((isCompact_closedBall _ _).inter_right (isClosed_Ici.preimage hr)).inter_right
      (isClosed_Ici.preimage hU)).inter_right (isClosed_Ici.preimage hW)
  have hK0D : K0⊆lowNonresSmoothDomainDot b := by
    intro p hp
    exact ⟨(by norm_num : (0:ℝ)<1/4).trans_le hp.1.1.2,
      hu0.trans_le hp.1.2,hw0.trans_le hp.2⟩
  let K : Set LowNonresPoint := K0 ∩
    (fun p=>|lowNonresNormalizedDerivativeDot b p|) ⁻¹' Ici m
  have hcont : ContinuousOn (fun p=>|lowNonresNormalizedDerivativeDot b p|) K0 :=
    ((lowNonresNormalized_smooth_dot b).continuousOn.mono hK0D).abs
  have hKC : IsClosed K := hcont.preimage_isClosed_of_isClosed hK0.isClosed isClosed_Ici
  let D := lowNonresReciprocalDomainDot b
  have hKD : K⊆D := by
    intro p hp
    refine ⟨hK0D hp.1,?_⟩
    change lowNonresNormalizedDerivativeDot b p≠0
    intro hz
    have h : m≤|lowNonresNormalizedDerivativeDot b p| := hp.2
    rw [hz,abs_zero] at h
    exact (not_le_of_gt hm) h
  have hO : IsOpen D := lowNonresReciprocal_domain_open_dot b
  obtain ⟨V,hV,hKV,hVD⟩ := normal_exists_closure_subset hKC hO hKD
  obtain ⟨χ,hχ,_,hsupp,hχ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n:=(⊤:ℕ∞)) hV hKC hKV
  let F (p : LowNonresPoint) := χ p*lowNonresReciprocalDot b p
  have hF : ContDiff ℝ ∞ F := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p∈D
    · exact (hχ.contDiffAt).mul
        ((lowNonresReciprocal_smooth_dot b).contDiffAt (hO.mem_nhds hp))
    · have hp' : p∈(closure V)ᶜ := fun h => hp (hVD h)
      have he : F =ᶠ[𝓝 p] (fun _ => (0:ℝ)) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hp'] with x hx
        have hxV : x∉V := fun hv => hx (subset_closure hv)
        rw [← hsupp] at hxV
        have hxχ : χ x=0 := Function.notMem_support.mp hxV
        simp [F,hxχ]
      exact contDiffAt_const.congr_of_eventuallyEq he
  let r : LowNonresPoint → ℂ := fun p => (F p:ℂ)
  have hR : ContDiff ℝ ∞ r := Complex.ofRealCLM.contDiff.comp hF
  refine ⟨r,hR,?_,?_⟩
  · intro p hM hrad hpU hpW hpL
    have hp0 : p∈K0 := ⟨⟨⟨by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hM,hrad⟩,hpU⟩,hpW⟩
    have hp : p∈K := ⟨hp0,hpL⟩
    change ((χ p*lowNonresReciprocalDot b p:ℝ):ℂ)=_
    rw [(hχ1 p).mp hp,one_mul]
  · intro n
    have hJ := hR.continuous_iteratedFDeriv (m:=n) (by simp)
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0:LowNonresPoint) M).exists_bound_of_continuousOn
      hJ.continuousOn
    refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),fun p hp => ?_⟩
    exact (hC p (by simpa only [Metric.mem_closedBall,dist_zero_right] using hp)).trans
      (le_max_right _ _)

/-- z,U,W are the three coordinates retained by the temporal kernel;
g is the detuning integration coordinate. -/
abbrev LowNonresEnergyParam := ℝ × (ℝ × ℝ)
abbrev LowNonresParam := LowNonresEnergyParam × ℝ

def lowNonresChartLinearDot : LowNonresParam →L[ℝ] LowNonresPoint :=
  let L := ContinuousLinearMap.fst ℝ LowNonresEnergyParam ℝ
  let Z := (ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)).comp L
  let P := (ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ)).comp L
  let U := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp P
  let W := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp P
  let G := ContinuousLinearMap.snd ℝ LowNonresEnergyParam ℝ
  ContinuousLinearMap.pi ![0,0,0,0,0,0,Z,G,U,W,0]

def lowNonresChartDot (q η ρ θ : ℝ) (p : LowNonresParam) : LowNonresPoint :=
  lowNonresPointDot q η ρ p.1.1 p.2 p.1.2.1 p.1.2.2 θ

theorem lowNonresChart_affine_dot (q η ρ θ : ℝ) (p : LowNonresParam) :
    lowNonresChartDot q η ρ θ p =
      lowNonresChartLinearDot p + lowNonresPointDot q η ρ 0 0 0 0 θ := by
  ext i
  fin_cases i <;> simp [lowNonresChartDot,lowNonresChartLinearDot,lowNonresPointDot]

theorem lowNonresChart_smooth_dot (q η ρ θ : ℝ) :
    ContDiff ℝ ∞ (lowNonresChartDot q η ρ θ) := by
  have h : lowNonresChartDot q η ρ θ =
      fun p => lowNonresChartLinearDot p + lowNonresPointDot q η ρ 0 0 0 0 θ :=
    funext (lowNonresChart_affine_dot q η ρ θ)
  rw [h]
  exact lowNonresChartLinearDot.contDiff.add contDiff_const

/-- All chart jets are bounded with constants chosen before the
scales. The exact affine pullback, not an unsupported bound for
un-normalized q or eta derivatives, gives the mixed temporal/g jets. -/
theorem lowNonres_parameter_reciprocal_dot (b M u0 w0 m : ℝ)
    (hu0 : 0<u0) (hw0 : 0<w0) (hm : 0<m) (N : ℕ) :
    ∃ r : LowNonresPoint → ℂ, ∃ B : ℝ, 0<B ∧
      (∀ q η ρ θ : ℝ, ContDiff ℝ ∞ (r ∘ lowNonresChartDot q η ρ θ)) ∧
      (∀ (q η ρ θ : ℝ) (p : LowNonresParam),
        ‖lowNonresChartDot q η ρ θ p‖≤M →
        (1/4:ℝ)≤lowNonresRadDot b (lowNonresChartDot q η ρ θ p) →
        u0≤p.1.2.1 → w0≤p.1.2.2 →
        m≤|lowNonresNormalizedDerivativeDot b (lowNonresChartDot q η ρ θ p)| →
        r (lowNonresChartDot q η ρ θ p)*
          (lowNonresNormalizedDerivativeDot b (lowNonresChartDot q η ρ θ p):ℂ)=1) ∧
      ∀ (q η ρ θ : ℝ) (p : LowNonresParam), ‖lowNonresChartDot q η ρ θ p‖≤M →
      ∀ j≤N, ‖iteratedFDeriv ℝ j (r ∘ lowNonresChartDot q η ρ θ) p‖≤B := by
  obtain ⟨r,hr,hrEq,hJet⟩ := lowNonres_reciprocal_global_dot b M u0 w0 m hu0 hw0 hm
  choose C hC hCJ using hJet
  let T := lowNonresChartLinearDot
  let B := 1+∑ j ∈ Finset.range (N+1), C j*‖T‖^j
  have hB : 0<B := by
    unfold B
    have hS : 0≤∑ j ∈ Finset.range (N+1), C j*‖T‖^j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hC j).le (pow_nonneg (norm_nonneg _) _)
    linarith
  refine ⟨r,B,hB,fun q η ρ θ => hr.comp (lowNonresChart_smooth_dot q η ρ θ),?_,?_⟩
  · intro q η ρ θ p hM hrad hU hW hL
    let x := lowNonresChartDot q η ρ θ p
    have hU' : u0≤x 8 := by simpa [x,lowNonresChartDot,lowNonresPointDot] using hU
    have hW' : w0≤x 9 := by simpa [x,lowNonresChartDot,lowNonresPointDot] using hW
    have hz : lowNonresNormalizedDerivativeDot b x≠0 := by
      intro hz
      change m≤|lowNonresNormalizedDerivativeDot b x| at hL
      rw [hz,abs_zero] at hL
      exact (not_le_of_gt hm) hL
    change r x*(lowNonresNormalizedDerivativeDot b x:ℂ)=1
    rw [hrEq x hM hrad hU' hW' hL]
    unfold lowNonresReciprocalDot
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast hz)
  · intro q η ρ θ p hM j hj
    let c := lowNonresPointDot q η ρ 0 0 0 0 θ
    have hshift : ContDiff ℝ ∞ (fun y : LowNonresPoint => r (y+c)) :=
      hr.comp (contDiff_id.add contDiff_const)
    have he :
        (r ∘ lowNonresChartDot q η ρ θ)= (fun y : LowNonresPoint => r (y+c)) ∘ T := by
      funext x
      change r (lowNonresChartDot q η ρ θ x)=r (T x+c)
      rw [lowNonresChart_affine_dot]
    rw [he,T.iteratedFDeriv_comp_right hshift p (i:=j) (by simp),
      iteratedFDeriv_comp_add_right]
    have hx : ‖T p+c‖≤M := by
      rw [← lowNonresChart_affine_dot q η ρ θ p]
      exact hM
    calc
      _ ≤ ‖iteratedFDeriv ℝ j r (T p+c)‖ * ∏ _ : Fin j, ‖T‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖iteratedFDeriv ℝ j r (T p+c)‖*‖T‖^j := by simp
      _ ≤ C j*‖T‖^j := mul_le_mul_of_nonneg_right (hCJ j (T p+c) hx)
        (pow_nonneg (norm_nonneg _) _)
      _ ≤ ∑ i ∈ Finset.range (N+1), C i*‖T‖^i :=
        Finset.single_le_sum
          (fun i _ => mul_nonneg (hC i).le (pow_nonneg (norm_nonneg T) i))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      _ ≤ B := by unfold B; linarith

#print axioms lowNonres_reciprocal_global_dot
#print axioms lowNonresChart_affine_dot
#print axioms lowNonresChart_smooth_dot
#print axioms lowNonres_parameter_reciprocal_dot
end Wigner.Opposing.Tube
