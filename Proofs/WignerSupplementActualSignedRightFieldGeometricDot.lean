module
public import WignerSupplementActualAdjointUniformGeometricDot
public import WignerSupplementActualSignedAtomsRightFieldsDot

@[expose] public section

/-! The actual normalized signed right fields have genuine
uniform geometric ordinary Taylor coefficient bounds. The
forward right body is inverse adjoint applied to the actual
ordinary left field; the inverse letter right body is its
negative. Actual signed right adjoints are the actual
normalized inverse and forward adjoints respectively.
The coefficient proof is by actual local germ identities
and true analytic coefficient convolution. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Filter Set
open scoped ContDiff Topology BigOperators

/-- Uniform geometric coefficient bounds for actual varying
continuous linear map application, from exact convolution. -/
theorem paperUniformTaylorGeomBound_clmApply_dot {P E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : P→ℝ→(E→L[ℝ] E)) (f : P→ℝ→E)
    (hA : ∀ p,ContDiffAt ℝ ∞ (A p) 0) (hf : ∀ p,ContDiffAt ℝ ∞ (f p) 0)
    (hGeomA : paperUniformTaylorGeomBoundDot A) (hGeomF : paperUniformTaylorGeomBoundDot f) :
    paperUniformTaylorGeomBoundDot (fun p t=>A p t (f p t)) := by
  obtain ⟨C₁,K₁,hC₁,hK₁,h₁⟩ := hGeomA
  obtain ⟨C₂,K₂,hC₂,hK₂,h₂⟩ := hGeomF
  let K := max K₁ K₂
  have hK : 1≤K := le_trans hK₁ (le_max_left _ _)
  refine ⟨3*C₁*C₂,2*K,by positivity,by linarith,?_⟩
  intro p n
  rw [ordinaryTaylorCoeff_clm_apply_dot (A p) (f p) n (hA p) (hf p)]
  have hSum : ‖∑ k∈Finset.range (n+1),ordinaryTaylorCoeffDot (A p) k
      (ordinaryTaylorCoeffDot (f p) (n-k))‖≤(n+1:ℕ)*(C₁*C₂*K^n) := by
    calc
      _ ≤ ∑ k∈Finset.range (n+1),‖ordinaryTaylorCoeffDot (A p) k
          (ordinaryTaylorCoeffDot (f p) (n-k))‖ := norm_sum_le _ _
      _ ≤ ∑ _∈Finset.range (n+1),C₁*C₂*K^n := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' : k≤n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have h₁' := (h₁ p k).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (zero_le_one.trans hK₁) (le_max_left K₁ K₂) k) hC₁)
        have h₂' := (h₂ p (n-k)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (zero_le_one.trans hK₂) (le_max_right K₁ K₂) (n-k)) hC₂)
        calc
          _ ≤ (C₁*K^k)*(C₂*K^(n-k)) :=
            ((ordinaryTaylorCoeffDot (A p) k).le_opNorm _).trans
              (mul_le_mul h₁' h₂' (norm_nonneg _) (by positivity))
          _ = C₁*C₂*K^n := by
            rw [show (C₁*K^k)*(C₂*K^(n-k))=C₁*C₂*(K^k*K^(n-k)) by ring,←pow_add,Nat.add_sub_of_le hk']
      _ = _ := by simp [nsmul_eq_mul]
  refine hSum.trans ?_
  have hn : ((n+1:ℕ):ℝ)≤3*(2:ℝ)^n := by
    exact_mod_cast ((Nat.add_le_add_left (by norm_num : (1:ℕ)≤3) n).trans (paper_three_plus_le_geometric_dot n))
  calc
    _ ≤ (3*(2:ℝ)^n)*(C₁*C₂*K^n) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = 3*C₁*C₂*(2*K)^n := by rw [mul_pow]; ring

/-- Combine geometric bounds for two actual germs selected
by a Boolean label, including any actual germ-equal
receiver functions. -/
theorem paperUniformTaylorGeomBound_boolGerm_dot {P E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : P→ℝ→E) (F : P×Bool→ℝ→E)
    (hf : ∀ p,F (p,true)=ᶠ[𝓝 0] f p)
    (hg : ∀ p,F (p,false)=ᶠ[𝓝 0] g p)
    (hF : paperUniformTaylorGeomBoundDot f) (hG : paperUniformTaylorGeomBoundDot g) :
    paperUniformTaylorGeomBoundDot F := by
  obtain ⟨C₁,K₁,hC₁,hK₁,h₁⟩ := hF
  obtain ⟨C₂,K₂,hC₂,hK₂,h₂⟩ := hG
  let K := max K₁ K₂
  refine ⟨C₁+C₂,K,add_nonneg hC₁ hC₂,hK₁.trans (le_max_left _ _),?_⟩
  intro p n
  rcases p with ⟨p,flag⟩
  cases flag
  · rw [ordinaryTaylorCoeff_congr_dot (hg p)]
    exact (h₂ p n).trans (mul_le_mul (le_add_of_nonneg_left hC₁)
      (pow_le_pow_left₀ (zero_le_one.trans hK₂) (le_max_right _ _) n)
      (pow_nonneg (zero_le_one.trans hK₂) _) (add_nonneg hC₁ hC₂))
  · rw [ordinaryTaylorCoeff_congr_dot (hf p)]
    exact (h₁ p n).trans (mul_le_mul (le_add_of_nonneg_right hC₂)
      (pow_le_pow_left₀ (zero_le_one.trans hK₁) (le_max_left _ _) n)
      (pow_nonneg (zero_le_one.trans hK₁) _) (add_nonneg hC₁ hC₂))

theorem paperUniformTaylorGeomBound_neg_dot {P E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : P→ℝ→E)
    (h : paperUniformTaylorGeomBoundDot f) :
    paperUniformTaylorGeomBoundDot (fun p t=> -f p t) := by
  obtain ⟨C,K,hC,hK,hB⟩ := h
  exact ⟨C,K,hC,hK,fun p n=>by simpa only [ordinaryTaylorCoeff_neg_dot,norm_neg] using hB p n⟩

#print axioms paperUniformTaylorGeomBound_clmApply_dot
#print axioms paperUniformTaylorGeomBound_boolGerm_dot
#print axioms paperUniformTaylorGeomBound_neg_dot
end Wigner.SupplementPV.AnalyticWordControlDot

namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot Matrix Filter Set Ring
open scoped Matrix.Norms.Operator Topology ContDiff
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

theorem paperActualSignedAtoms_uniform_geometric_dot {d m : ℕ} {P : Type*}
    (G : LieSubalgebra ℝ (Mat d)) (b : P→Module.Basis (Fin m) ℝ G) (q : Mat d→ₗ[ℝ] G)
    (hq : ∀ v : G,q (v:Mat d)=v) (Z : P→ℝ→Mat d) (I : Set ℝ) (hI : IsOpen I)
    (h₀ : (0:ℝ)∈I) (hData : PaperActualBasisPureDataDot G b q Z I)
    (C : ℝ) (hC : 0≤C) (hBr : ∀ p i j l, |(b p).equivFun ⁅b p i,b p j⁆ l|≤C)
    (hRad : paperUniformTaylorGeomBoundDot (fun p=>paperActualBasisRadialDot G (b p) q (Z p))) :
    paperUniformTaylorGeomBoundDot (fun p : P×Bool => fun t =>
      paperBasisAmbientCoordinateDot G (b p.1) q (paperMatrixRightBodyDot (paperSignedPureCurveDot (Z p.1) p.2) t)) ∧
    paperUniformTaylorGeomBoundDot (fun p : P×Bool => fun t =>
      paperActualBasisRightAdjointDot G (b p.1) q (paperSignedPureCurveDot (Z p.1) p.2 t)) := by
  let ℓ := fun p t=>paperBasisAmbientCoordinateDot G (b p) q (paperMatrixLeftBodyDot (Z p) t)
  let A := fun p=>paperActualBasisAdjointDot G (b p) q (Z p)
  let B := fun p t=>Ring.inverse (A p t)
  have hℓ := paperActualBasisPureData_ordinary_geometric_dot G b q Z I h₀ hData hRad
  have hAB := paperActualBasisPureData_adjoint_geometric_dot G b q hq Z I hI h₀ hData C hC hBr hRad
  have hAa (p : P) : AnalyticAt ℝ (A p) 0 :=
    paperActualBasisAdjoint_analyticAt_unit_dot G (b p) q (Z p) 0
      (hData.localData p 0 h₀).1 (hData.localData p 0 h₀).2.1
  have hA₀ (p : P) : A p 0=1 := paperActualBasisAdjoint_zero_dot G (b p) q hq (Z p) (hData.origin p)
  have hBa (p : P) : AnalyticAt ℝ (B p) 0 := by
    have hi : AnalyticAt ℝ Ring.inverse (A p 0) := by
      rw [hA₀ p]
      simpa only [Units.val_one] using (analyticAt_inverse (𝕜:=ℝ) (1:((Fin m→ℝ)→L[ℝ] (Fin m→ℝ))ˣ))
    exact hi.comp (hAa p)
  have hℓa (p : P) : AnalyticAt ℝ (ℓ p) 0 :=
    ((paperBasisAmbientCoordinateDot G (b p) q).analyticAt _).comp
      (paperMatrixLeftBody_analyticAt_unit_dot (Z p) 0
        (hData.localData p 0 h₀).1 (hData.localData p 0 h₀).2.1)
  have hAu (p : P) : ∀ᶠ t in 𝓝 0,IsUnit (A p t) :=
    (hAa p).continuousAt.eventually (Units.isOpen.eventually_mem
      (show IsUnit (A p 0) by rw [hA₀]; exact isUnit_one))
  let F := fun p : P×Bool => fun t=>paperBasisAmbientCoordinateDot G (b p.1) q
    (paperMatrixRightBodyDot (paperSignedPureCurveDot (Z p.1) p.2) t)
  let U := fun p : P×Bool => fun t=>paperActualBasisRightAdjointDot G (b p.1) q (paperSignedPureCurveDot (Z p.1) p.2 t)
  have hF₁ (p : P) : F (p,true)=ᶠ[𝓝 0] (fun t=>B p t (ℓ p t)) := by
    filter_upwards [hI.mem_nhds h₀,hAu p] with t ht hu
    have hl := hData.localData p t ht
    exact (paperActualBasisRightBody_eq_inverse_action_dot G (b p) q hq (Z p) t hl.2.1
      (hData.preserve p t ht) hu hl.2.2).2
  have hF₀ (p : P) : F (p,false)=ᶠ[𝓝 0] (fun t=> -ℓ p t) := by
    filter_upwards [hI.mem_nhds h₀] with t ht
    have hl := hData.localData p t ht
    simp only [F,paperSignedPureCurveDot,Bool.false_eq_true,ite_false,
      paperMatrixRightBody_inverse_dot _ _ hl.1.differentiableAt hl.2.1,map_neg,ℓ]
  have hU₁ (p : P) : U (p,true)=ᶠ[𝓝 0] B p := by
    filter_upwards [hI.mem_nhds h₀,hAu p] with t ht hu
    exact paperActualBasisRightAdjoint_eq_inverse_dot G (b p) q hq (Z p) t
      (hData.localData p t ht).2.1 (hData.preserve p t ht) hu
  have hU₀ (p : P) : U (p,false)=ᶠ[𝓝 0] A p := by
    filter_upwards [hI.mem_nhds h₀] with t ht
    exact paperActualBasisRightAdjoint_inverse_atom_dot G (b p) q (Z p) t (hData.localData p t ht).2.1
  exact ⟨paperUniformTaylorGeomBound_boolGerm_dot _ _ F hF₁ hF₀
    (paperUniformTaylorGeomBound_clmApply_dot B ℓ (fun p=>(hBa p).contDiffAt)
      (fun p=>(hℓa p).contDiffAt) hAB.2 hℓ)
    (paperUniformTaylorGeomBound_neg_dot ℓ hℓ),
    paperUniformTaylorGeomBound_boolGerm_dot B A U hU₁ hU₀ hAB.2 hAB.1⟩

#print axioms paperActualSignedAtoms_uniform_geometric_dot
end Flandrin.Graph
