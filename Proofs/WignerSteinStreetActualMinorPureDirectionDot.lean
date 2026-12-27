module
public import WignerSteinStreetActualMinorNonzeroJetDot
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section
/-! Uniform finite-type pure directions via compactness, rather than
a large formal polarization expansion. A nonzero symmetric jet has
nonzero diagonal polynomial by the exact Mathlib iterated derivative
of a multilinear map's diagonal. A compact finite subcover then
chooses finitely many unit directions and a fixed positive threshold
for all admissible data. Uniform continuity gives a single small
cube of derivative lower bounds. -/
noncomputable section
namespace WignerPaperISteinStreet
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
open Matrix NormedSpace Set
open scoped Matrix Matrix.Norms.Operator BigOperators ContDiff

section Diag
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem symmetricJet_diagonal_nonzero_dot {n:ℕ} (T:E[×n]→L[ℝ]ℝ)
    (hS:∀ (w:Fin n→E) (σ:Equiv.Perm (Fin n)),T (w∘σ)=T w)
    (hT:T≠0) :
    ∃ v:E,T (fun _=>v)≠0 := by
  by_contra! h
  have he:(fun v:E=>T (fun _=>v))=0:=by funext v;exact h v
  apply hT
  ext w
  have hh:=T.iteratedFDeriv_comp_diagonal (0:E) w
  rw [he,iteratedFDeriv_zero,Pi.zero_apply,ContinuousMultilinearMap.zero_apply] at hh
  have hs:(∑ σ:Equiv.Perm (Fin n),T (fun i=>w (σ i)))=
      (Fintype.card (Equiv.Perm (Fin n)):ℝ)*T w:=by
    calc
      _ = ∑ _σ:Equiv.Perm (Fin n), T w := Finset.sum_congr rfl (fun σ _=> hS w σ)
      _ = _ := by simp
  rw [hs] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left
    (by exact_mod_cast Fintype.card_ne_zero)

theorem symmetricJet_diagonal_unit_dot {n:ℕ} (T:E[×n]→L[ℝ]ℝ)
    (hS:∀ (w:Fin n→E) (σ:Equiv.Perm (Fin n)),T (w∘σ)=T w)
    (hT:T≠0) :
    ∃ v:E,‖v‖≤1∧(n=0∨‖v‖=1)∧0< |T (fun _=>v)| := by
  obtain ⟨v,hv⟩:=symmetricJet_diagonal_nonzero_dot T hS hT
  by_cases hn:n=0
  · subst n
    refine ⟨0,by simp,Or.inl rfl,abs_pos.mpr ?_⟩
    have he:(fun _:Fin 0=>(0:E))=(fun _=>v):=by funext i;exact Fin.elim0 i
    rwa [he]
  · have hv0:v≠0:=by
      intro he
      subst v
      exact hv (T.map_coord_zero (⟨0,Nat.pos_of_ne_zero hn⟩:Fin n) rfl)
    let w:=‖v‖⁻¹ • v
    have hp:0<‖v‖:=norm_pos_iff.mpr hv0
    have hw:‖w‖=1:=by simp [w,norm_smul,Real.norm_eq_abs,abs_of_pos hp,hp.ne']
    refine ⟨w,hw.le,Or.inr hw,abs_pos.mpr ?_⟩
    have hm:T (fun _:Fin n=>w)=((‖v‖⁻¹)^n) • T (fun _=>v):=by
      simpa [w] using T.map_smul_univ (fun _:Fin n=>‖v‖⁻¹) (fun _=>v)
    rw [hm,smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hp.ne')) hv

end Diag

section Compact
variable {P E:Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def modelSectionJetDot (G:P×E→ℝ) (n:ℕ) (D:P) (p:E) : E[×n]→L[ℝ]ℝ :=
  iteratedFDeriv ℝ n (fun z=>G (D,z)) p

theorem modelSectionJet_symm_dot {G:P×E→ℝ} (hG:ContDiff ℝ ω G)
    (n:ℕ) (D:P) (p:E) (w:Fin n→E) (σ:Equiv.Perm (Fin n)) :
    modelSectionJetDot G n D p (w∘σ)=modelSectionJetDot G n D p w := by
  have h:ContDiff ℝ ω (fun z:E=>G (D,z)):=hG.comp (contDiff_const.prodMk contDiff_id)
  exact h.contDiffAt.iteratedFDeriv_comp_perm w σ

/-- The compact parameter set of norm≥1 jets has a finite cover
by open positive-diagonal conditions. We retain a fixed positive
lower bound independent of the actual frame selection. -/
theorem compactModel_diag_lower_dot (G:P×E→ℝ) (hG:ContDiff ℝ ω G)
    (K:ℝ) (n:ℕ) :
    ∃ c:ℝ,0<c∧∀ D:P,‖D‖≤K→1≤‖modelSectionJetDot G n D 0‖→
      ∃ v:E,‖v‖≤1∧(n=0∨‖v‖=1)∧c≤|modelSectionJetDot G n D 0 (fun _=>v)| := by
  classical
  let T:=fun D:P=>modelSectionJetDot G n D 0
  have hT:Continuous T:=(section_iteratedFDeriv_continuous_dot G (hG.of_le le_top) n).comp
    (continuous_id.prodMk continuous_const)
  let S:=Metric.closedBall (0:P) K ∩ {D:P|1≤‖T D‖}
  have hS:IsCompact S:=(isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const hT.norm)
  let I:Type _:= {i:ℝ×E // 0 < i.1∧‖i.2‖≤1∧(n=0∨‖i.2‖=1)}
  let U:=fun i:I=>{D:P|i.1.1< |T D (fun _=>i.1.2)|}
  have hUo(i:I):IsOpen (U i):=isOpen_lt continuous_const
    (((ContinuousMultilinearMap.apply ℝ (fun _:Fin n=>E) ℝ (fun _=>i.1.2)).continuous.comp hT).abs)
  have hcover:S⊆⋃ i:I,U i:=by
    intro D hD
    have hne:T D≠0:=by
      intro he
      have hh : 1 ≤ ‖T D‖ := hD.2
      rw [he,norm_zero] at hh
      norm_num at hh
    obtain ⟨v,hv,hvu,hTv⟩:=symmetricJet_diagonal_unit_dot (T D)
      (modelSectionJet_symm_dot hG n D 0) hne
    let i:I:=⟨(|T D (fun _=>v)|/2,v),by positivity,hv,hvu⟩
    exact Set.mem_iUnion.mpr ⟨i,by dsimp [U,i];linarith⟩
  obtain ⟨t,ht⟩:=hS.elim_finite_subcover U hUo hcover
  let c:=∏ i∈t,min 1 i.1.1
  have hc:0<c:=Finset.prod_pos (fun i _=>lt_min one_pos i.2.1)
  have hci(i:I)(hi:i∈t):c≤ i.1.1:=by
    unfold c
    rw [←Finset.mul_prod_erase t (fun i=>min 1 i.1.1) hi]
    exact (mul_le_of_le_one_right (le_of_lt (lt_min one_pos i.2.1))
      (Finset.prod_le_one₀ (fun j _=>le_of_lt (lt_min one_pos j.2.1)) (fun j _=>min_le_left _ _))).trans
      (min_le_right _ _)
  refine ⟨c,hc,?_⟩
  intro D hD hN
  have hDS:D∈S:=⟨by simpa [Metric.mem_closedBall,dist_zero_right] using hD,hN⟩
  have h:=ht hDS
  simp only [Set.mem_iUnion] at h
  obtain ⟨i,hi,hD'⟩:=h
  exact ⟨i.1.2,i.2.2.1,i.2.2.2,(hci i hi).trans (le_of_lt hD')⟩

/-- Joint continuity on a compact data/parameter ball yields one
radius for all data. Directional derivative lower bounds hold on
the WHOLE small cube; they are not merely values at its center. -/
theorem compactModel_pure_direction_dot (G:P×E→ℝ) (hG:ContDiff ℝ ω G)
    (K:ℝ) (n:ℕ) :
    ∃ c ρ:ℝ,0<c∧0<ρ∧ρ≤1∧∀ D:P,‖D‖≤K→1≤‖modelSectionJetDot G n D 0‖→
      ∃ v:E,‖v‖≤1∧(n=0∨‖v‖=1)∧∀ p:E,‖p‖≤ρ→
        c≤|modelSectionJetDot G n D p (fun _=>v)| := by
  obtain ⟨c,hc,hDiag⟩:=compactModel_diag_lower_dot G hG K n
  let T:=fun z:P×E=>modelSectionJetDot G n z.1 z.2
  let S:=Metric.closedBall (0:P) K ×ˢ Metric.closedBall (0:E) 1
  have hS:IsCompact S:=(isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hT:Continuous T:=section_iteratedFDeriv_continuous_dot G (hG.of_le le_top) n
  obtain ⟨δ,hδ,hU⟩:=Metric.uniformContinuousOn_iff.mp
    (hS.uniformContinuousOn_of_continuous hT.continuousOn) (c/2) (by positivity)
  let ρ:=min 1 (δ/2)
  have hρ:0<ρ:=lt_min one_pos (by positivity)
  refine ⟨c/2,ρ,by positivity,hρ,min_le_left _ _,?_⟩
  intro D hD hN
  obtain ⟨v,hv,hvu,hv0⟩:=hDiag D hD hN
  refine ⟨v,hv,hvu,?_⟩
  intro p hp
  have hD' : D∈Metric.closedBall (0:P) K:=by simpa [Metric.mem_closedBall,dist_zero_right] using hD
  have hp' : p∈Metric.closedBall (0:E) 1:=by
    simpa [Metric.mem_closedBall,dist_zero_right] using hp.trans (min_le_left _ _)
  have hZ:(D,(0:E))∈S:=⟨hD',by simp⟩
  have hP:(D,p)∈S:=⟨hD',hp'⟩
  have hDist:dist (D,p) (D,(0:E))<δ:=by
    simp only [Prod.dist_eq,dist_self,dist_zero_right]
    rw [max_eq_right (norm_nonneg _)]
    exact hp.trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hDiff:=hU _ hP _ hZ hDist
  rw [dist_eq_norm] at hDiff
  have hEval:|T (D,p) (fun _=>v)-T (D,0) (fun _=>v)|≤‖T (D,p)-T (D,0)‖:=by
    rw [←ContinuousMultilinearMap.sub_apply,←Real.norm_eq_abs]
    exact (ContinuousMultilinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _)
        (Finset.prod_le_one₀ (fun i _=>norm_nonneg _) (fun i _=>hv)))
  have hTri:|T (D,0) (fun _=>v)|≤
      |T (D,p) (fun _=>v)-T (D,0) (fun _=>v)|+|T (D,p) (fun _=>v)|:=by
    calc
      _ = |(T (D,0) (fun _=>v)-T (D,p) (fun _=>v))+T (D,p) (fun _=>v)|:=by rw [sub_add_cancel]
      _ ≤ _:=by simpa only [abs_sub_comm] using abs_add_le (T (D,0) (fun _=>v)-T (D,p) (fun _=>v)) (T (D,p) (fun _=>v))
  change c≤|T (D,0) (fun _=>v)| at hv0
  change c/2≤|T (D,p) (fun _=>v)|
  linarith

end Compact

/-- A single radius and threshold for all possible jet orders up to
ten, for the actual full independent product and all positive
dyadic scales. No assumption on which coarse frame maximizes the
determinant. -/
theorem actualFullMinor_uniform_pure_direction_dot (e:ℝ) :
    ∃ c ρ:ℝ,0<c∧0<ρ∧ρ≤1∧∀ δj ηj δk ηk:ℝ,
      δj∈Set.Ioc (0:ℝ) 1→ηj∈Set.Ioc (0:ℝ) 1→
      δk∈Set.Ioc (0:ℝ) 1→ηk∈Set.Ioc (0:ℝ) 1→
      ∀ pick:Fin 5→GI,IsMaxFrame e (max δj δk) (max ηj ηk) pick→
      (frameMatrix e (max δj δk) (max ηj ηk) pick).det≠0→
      ∃ (n:ℕ) (v:FullParam),n≤10∧‖v‖≤1∧(n=0∨‖v‖=1)∧
        ∀ p:FullParam,‖p‖≤ρ→c≤
          |iteratedFDeriv ℝ n (fun z=>(actualFullMinorDot e δj ηj δk ηk pick z).det) p (fun _=>v)| := by
  classical
  obtain ⟨K,hK,hData⟩:=actualMinorData_uniform_dot e
  let G:=fun q:MinorDataDot×FullParam=>(minorModelDot e q.1 q.2).det
  have hG:ContDiff ℝ ω G:=minorModelDet_analytic_dot e
  choose c ρ hc hρ hρ1 hU using fun n:Fin 11=>compactModel_pure_direction_dot G hG K n.val
  let c0:=∏ n:Fin 11,min 1 (c n)
  let ρ0:=∏ n:Fin 11,ρ n
  have hc0:0<c0:=Finset.prod_pos (fun i _=>lt_min one_pos (hc i))
  have hρ0:0<ρ0:=Finset.prod_pos (fun i _=>hρ i)
  have hρ01:ρ0≤1:=Finset.prod_le_one₀ (fun i _=>(hρ i).le) (fun i _=>hρ1 i)
  have hcL(i:Fin 11):c0≤c i:=by
    unfold c0
    rw [←Finset.mul_prod_erase Finset.univ (fun n=>min 1 (c n)) (Finset.mem_univ i)]
    exact (mul_le_of_le_one_right (le_of_lt (lt_min one_pos (hc i)))
      (Finset.prod_le_one₀ (fun j _=>le_of_lt (lt_min one_pos (hc j))) (fun j _=>min_le_left _ _))).trans
      (min_le_right _ _)
  have hρL(i:Fin 11):ρ0≤ρ i:=by
    unfold ρ0
    rw [←Finset.mul_prod_erase Finset.univ ρ (Finset.mem_univ i)]
    exact mul_le_of_le_one_right (hρ i).le
      (Finset.prod_le_one₀ (fun j _=>(hρ j).le) (fun j _=>hρ1 j))
  refine ⟨c0,ρ0,hc0,hρ0,hρ01,?_⟩
  intro δj ηj δk ηk hdj hhj hdk hhk pick hm hn
  have hδ:max δj δk≠0:=(hdj.1.trans_le (le_max_left _ _)).ne'
  have hη:max ηj ηk≠0:=(hhj.1.trans_le (le_max_left _ _)).ne'
  obtain ⟨n,hn10,hJ⟩:=actualFullMinor_det_nonzero_jet_dot e δj ηj δk ηk pick hδ hη hn
  let i:Fin 11:=⟨n,by omega⟩
  let D:=actualMinorDataDot e δj ηj δk ηk pick
  have hD:‖D‖≤K:=hData δj ηj δk ηk hdj hhj hdk hhk pick hm hn
  rw [actualFullMinor_model_dot] at hJ
  have hJ':1≤‖modelSectionJetDot G i.val D 0‖:=hJ
  obtain ⟨v,hv,hvu,hvL⟩:=hU i D hD hJ'
  refine ⟨n,v,hn10,hv,hvu,?_⟩
  intro p hp
  rw [actualFullMinor_model_dot]
  exact (hcL i).trans (hvL p (hp.trans (hρL i)))

#print axioms symmetricJet_diagonal_nonzero_dot
#print axioms symmetricJet_diagonal_unit_dot
#print axioms compactModel_diag_lower_dot
#print axioms compactModel_pure_direction_dot
#print axioms actualFullMinor_uniform_pure_direction_dot
end WignerPaperISteinStreet
