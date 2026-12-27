module
public import WignerOpposingTubeNonstatActualRegularDot
@[expose] public section

/-! Uniform actual physical phase, guarded reciprocal and dressed
amplitude joint derivatives on the closed temporal Packet box.
These are the precise hypotheses of the already native-checked
normalized 24-step periodic angular derivative theorem. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)
open scoped ContDiff Topology BigOperators

def tubeNonstatBox (a b c d z₀ z₁:ℝ):Set TubeNonstatFreeCoord:=
  Icc a b×ˢ (Icc z₀ z₁×ˢ Icc c d)
theorem tubeNonstatBox_compact (a b c d z₀ z₁:ℝ):
    IsCompact (tubeNonstatBox a b c d z₀ z₁):=isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem tubeNonstat_phase_and_reciprocal_uniform
    (high large:Bool) {ηmax gmin G νmax rmax ε:ℝ}
    (hε:0<ε) (hgmin:0<gmin) (a b c d z₀ z₁:ℝ) (k:ℕ):
    let ι:=TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax
    let T:=tubeNonstatBox a b c d z₀ z₁×ˢ Icc (0:ℝ) (2*Real.pi)
    ∃ C D:ℝ,0<C ∧0<D ∧∀ i:ι,∀ y∈T,
      ‖iteratedFDeriv ℝ k (tubeNonstatActualPhase large ε i) y‖≤C ∧
      ‖iteratedFDeriv ℝ k (tubeNonstatActualReciprocal large ε gmin i) y‖≤D:=by
  intro ι T
  let P:=tubeAngularSignedBand gmin G×ˢ Icc (0:ℝ) (if large then rmax else νmax)
  have hP:IsCompact P:=(tube_angular_signed_band_compact_dot gmin G).prod isCompact_Icc
  have hT:IsCompact T:=(tubeNonstatBox_compact a b c d z₀ z₁).prod isCompact_Icc
  let F:((ℝ×ℝ)×(TubeNonstatFreeCoord×ℝ))→ℝ:=fun x=>tubeNonstatPhase large ε x.1.1 x.1.2 x.2
  let dguard:ℝ:=if large then 1/2 else 2*(gmin*ε)*tubeAngularPartitionInnerDot
  have hdguard:0<dguard:=by
    have hInner:=tube_angular_partition_inner_outer_dot.1
    unfold dguard; split
    · exact div_pos zero_lt_one zero_lt_two
    · exact mul_pos (mul_pos zero_lt_two (mul_pos hgmin hε)) hInner
  let H:((ℝ×ℝ)×(TubeNonstatFreeCoord×ℝ))→ℝ:=fun x=>tubeNonstatReciprocal large dguard ε x.1.1 x.1.2 x.2
  have hF:ContDiff ℝ ∞ F:=tubeNonstatPhase_joint_smooth large hε
  have hH:ContDiff ℝ ∞ H:=tubeNonstatReciprocal_joint_smooth large hdguard hε
  obtain ⟨C,hC,hFC⟩:=tubeNonstat_fixed_compact_jets F hP hT
    (fun _ _ _ _=>hF.contDiffAt) k
  obtain ⟨D,hD,hHD⟩:=tubeNonstat_fixed_compact_jets H hP hT
    (fun _ _ _ _=>hH.contDiffAt) k
  refine ⟨C,D,hC,hD,?_⟩
  intro i y hy
  have hi:(i.g,tubeNonstatActualRatio i)∈P:=
    ⟨tubeNonstatActualSignedG_mem i hgmin,tubeNonstatActualRatio_mem i⟩
  exact ⟨hFC _ hi y hy,hHD _ hi y hy⟩

theorem tubeNonstat_rest_uniform {ηmax gmin G νmax rmax ε:ℝ} (high:Bool)
    (hε:0<ε) (hgmin:0<gmin) (hνmax:νmax<gmin*ε/4)
    (a b c d z₀ z₁:ℝ) (k:ℕ):
    let ι:=TubeNonstatPhysicalIndex high false ηmax gmin G νmax rmax
    let T:=tubeNonstatBox a b c d z₀ z₁×ˢ Icc (0:ℝ) (2*Real.pi)
    ∃ C:ℝ,0<C ∧∀ i:ι,∀ y∈T,
      ‖iteratedFDeriv ℝ k (fun y=>(tubeNonstatRestMask ε i.g (tubeNonstatActualRatio i) y:ℂ)) y‖≤C:=by
  intro ι T
  let P:=tubeAngularSignedBand gmin G×ˢ Icc (0:ℝ) νmax
  have hP:IsCompact P:=(tube_angular_signed_band_compact_dot gmin G).prod isCompact_Icc
  have hT:IsCompact T:=(tubeNonstatBox_compact a b c d z₀ z₁).prod isCompact_Icc
  let W:((ℝ×ℝ)×(TubeNonstatFreeCoord×ℝ))→ℝ:=fun x=>tubeNonstatRestMask ε x.1.1 x.1.2 x.2
  have hW:∀ p∈P,∀ y∈T,ContDiffAt ℝ ∞ W (p,y):=fun p hp y _=>
    tubeNonstatRestMask_joint_smoothAt hε hgmin (tube_angular_signed_band_lower_dot hp.1)
      hp.2.1 hp.2.2 hνmax y
  obtain ⟨C,hC,hJ⟩:=tubeNonstat_fixed_compact_jets W hP hT hW k
  refine ⟨C,hC,?_⟩
  intro i y hy
  have hi:(i.g,tubeNonstatActualRatio i)∈P:=
    ⟨tubeNonstatActualSignedG_mem i hgmin,tubeNonstatActualRatio_mem i⟩
  have hW0:ContDiff ℝ ∞ (tubeNonstatRestMask ε i.g (tubeNonstatActualRatio i)):=
    tubeNonstatRestMask_smooth hε hgmin i.hgmin hi.2.1 hi.2.2 hνmax
  rw [show (fun y=>(tubeNonstatRestMask ε i.g (tubeNonstatActualRatio i) y:ℂ))=
      Complex.ofRealLI∘tubeNonstatRestMask ε i.g (tubeNonstatActualRatio i) from rfl,
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left hW0.contDiffAt (by simp : (k:ℕ∞ω)≤∞)]
  exact hJ _ hi y hy

/-- Uniform product of actual base C p^k mixed jets and the fixed
small-rest mask's bounded mixed jets. -/
theorem tubeNonstat_uniform_mul_jets {ι:Type*} {S:Set (TubeNonstatFreeCoord×ℝ)}
    (B W:ι→TubeNonstatFreeCoord×ℝ→ℂ) (p:ι→ℝ)
    (hp:∀i,1≤p i) (hB:∀i,ContDiff ℝ ∞ (B i)) (hW:∀i,ContDiff ℝ ∞ (W i))
    (hBJ:∀k:ℕ,∃ C:ℝ,0<C ∧∀i,∀y∈S,‖iteratedFDeriv ℝ k (B i) y‖≤C*(p i)^k)
    (hWJ:∀k:ℕ,∃ C:ℝ,0<C ∧∀i,∀y∈S,‖iteratedFDeriv ℝ k (W i) y‖≤C)
    (k:ℕ):
    ∃ C:ℝ,0<C ∧∀i,∀y∈S,‖iteratedFDeriv ℝ k (fun u=>B i u*W i u) y‖≤C*(p i)^k:=by
  choose A hA hAJ using hBJ
  choose D hD hDJ using hWJ
  obtain ⟨A₀,c₁,hA₀,hc₁,hA'⟩:=tube_finite_uniform_pos_constants A (fun _=>1) hA (fun _=>zero_lt_one) k
  obtain ⟨D₀,c₂,hD₀,hc₂,hD'⟩:=tube_finite_uniform_pos_constants D (fun _=>1) hD (fun _=>zero_lt_one) k
  refine ⟨A₀*D₀*(2:ℝ)^k,by positivity,?_⟩
  intro i y hy
  apply (norm_iteratedFDeriv_mul_le (hB i) (hW i) y (by simp : (k:ℕ∞ω)≤∞)).trans
  calc
    _≤∑ j∈Finset.range (k+1),(k.choose j:ℝ)*(A₀*(p i)^k*D₀):=by
      apply Finset.sum_le_sum
      intro j hj
      have hj':j≤k:=by have :=Finset.mem_range.mp hj;omega
      have hA'' := (hAJ j i y hy).trans (mul_le_mul (hA' j hj').1
        (pow_le_pow_right₀ (hp i) hj') (pow_nonneg (zero_le_one.trans (hp i)) _) hA₀.le)
      have hD'' := (hDJ (k-j) i y hy).trans (hD' _ (by omega)).1
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hA'' hD'' (norm_nonneg _)
        (mul_nonneg hA₀.le (pow_nonneg (zero_le_one.trans (hp i)) _))) (by positivity)
    _=(A₀*D₀*(2:ℝ)^k)*(p i)^k:=by
      rw [←Finset.sum_mul,←Nat.cast_sum,Nat.sum_range_choose]
      push_cast
      ring

theorem tubeNonstat_actual_amplitude_uniform_jets
    (high large:Bool) (e Q ε:ℝ) (j k:ℕ)
    {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    (hχS:tsupport χ⊆Icc (-1/(16*shearB e)) (1/(16*shearB e)))
    {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ) {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
    {z₀ z₁ a b c d ηmax gmin G νmax rmax:ℝ}
    (hz₀:0<z₀) (ha:0<a) (hc:0<c) (hη:0≤ηmax) (hgmin:0<gmin) (hG:0≤G)
    (hDS:tsupport D⊆Icc z₀ z₁×ˢ univ) (hES:tsupport E⊆Icc c d×ˢ Icc a b)
    (hz2:high=true→z₁≤2)
    (hsmall:2*shearB e*(ηmax*G)≤1) (hsmall2:shearB e*(ηmax*G)^2<1)
    (hε:0<ε) (hνmax:νmax<gmin*ε/4):
    let ι:=TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax
    let T:=tubeNonstatBox a b c d z₀ z₁×ˢ Icc (0:ℝ) (2*Real.pi)
    ∃ C:ℝ,0<C ∧∀i:ι,∀y∈T,‖iteratedFDeriv ℝ k
      (tubeNonstatActualAmplitude high large e L Q ε j χ ζ FreqMid D E i) y‖≤C*i.q^k:=by
  intro ι T
  let B:ι→TubeNonstatFreeCoord×ℝ→ℂ:=fun i=>tubeNonstatBase high e L Q j χ ζ FreqMid D E
    (1/i.R) i.q i.η i.g
  have hBJ:∀k:ℕ,∃ C:ℝ,0<C ∧∀i:ι,∀y∈T,‖iteratedFDeriv ℝ k (B i) y‖≤C*i.q^k:=by
    intro k
    obtain ⟨C,hC,hJ⟩:=tube_actual_nonstat_base_uniform_jets high e Q j k hL hχ hχS hζ hMid hD hE
      hz₀ ha hc hη hgmin hG hDS hES hz2 hsmall hsmall2
    exact ⟨C,hC,fun i y hy=>hJ i.hR i.hq i.hRet i.hRη i.hη i.hηmax i.hgmin i.hgmax i.hq1 y hy.2⟩
  have hB:∀i:ι,ContDiff ℝ ∞ (B i):=by
    intro i
    have hg:i.g≠0:=by intro he;have h:=i.hgmin;rw [he,abs_zero] at h;linarith
    obtain ⟨hγ,hγ2⟩:=tubeNonstatGamma_small i.hη i.hηmax hG i.hgmax hsmall hsmall2
    exact tubeNonstatBase_smooth high e Q j hL hχ hζ hMid hD hE hz₀ ha hc hDS hES
      (one_div_pos.mpr (zero_lt_one.trans_le i.hR)) (zero_lt_one.trans_le i.hq) i.hη hg hγ hγ2
  cases large
  · let W:ι→TubeNonstatFreeCoord×ℝ→ℂ:=fun i y=>
      (tubeNonstatRestMask ε i.g (tubeNonstatActualRatio i) y:ℂ)
    have hW:∀i:ι,ContDiff ℝ ∞ (W i):=by
      intro i
      have hν:=tubeNonstatActualRatio_mem i
      exact Complex.ofRealCLM.contDiff.comp (tubeNonstatRestMask_smooth hε hgmin i.hgmin hν.1 hν.2 hνmax)
    have hWJ:∀k:ℕ,∃ C:ℝ,0<C ∧∀ i:ι,∀y∈T,‖iteratedFDeriv ℝ k (W i) y‖≤C:=
      fun k=>tubeNonstat_rest_uniform high hε hgmin hνmax a b c d z₀ z₁ k
    exact tubeNonstat_uniform_mul_jets B W (fun i=>i.q) (fun i=>i.hq) hB hW hBJ hWJ k
  · exact hBJ k

#print axioms tubeNonstatBox_compact
#print axioms tubeNonstat_phase_and_reciprocal_uniform
#print axioms tubeNonstat_rest_uniform
#print axioms tubeNonstat_uniform_mul_jets
#print axioms tubeNonstat_actual_amplitude_uniform_jets
end Wigner.Opposing.Tube
