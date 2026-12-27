module
public import WignerSupplementOneParameterActualUniformLiteralReserveTVDot
public import WignerSupplementGenericActualCompactAnalyticGramMovingGeometryDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Metric Matrix MeasureTheory Wigner.SupplementPV
open WignerPaperISteinStreet Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology Matrix BigOperators ContDiff

section Actual
variable {G E X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G]
  (C : PaperLocalAnalyticGroupChartDot G E) (g : X→ℝ→G)

/-- Actual literal one-axis moving-word estimate, now uniform
over all physical scales, compact finite-dimensional real parameters, generated
ranks and signs. Each numerical rank/flip uses its own genuine
compact analytic coefficient Gram family. The common finite
type exponent is the maximum of the finitely many exponents;
the common threshold is their positive minimum; the bound is
their maximum. No fixed-rank assumption or moving-frame
continuity is required.

The word length is already a literal 2^w−1 positive blocks.
The only remaining data are the arbitrary smooth inner
amplitude and bounded continuous group test, with their actual
support and first derivative bounds. The hypothesis on the
ratio ρ is the true physical fine/coarse ratio condition, not
a rank or scalar assumption. -/
theorem oneParamGenericActualLine_literalReserve_uniformTV_dot
    (K : Set X) (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g) :
    ∃ w N : ℕ,0<w ∧ 0<N ∧ ∃ τ «λ₀» Ctv : ℝ,0<τ ∧ τ≤1 ∧ 0<«λ₀» ∧ «λ₀»≤1 ∧ 0≤Ctv ∧
      let n := 2^w-1
      ∀ u∈K,∀ δ∈Icc (0:ℝ) 1,∀ ρ∈Icc (0:ℝ) 1,∀ flip : Bool,
      ∀ (z : Fin 3→ℝ),‖z‖≤3→∀ t : ℝ,|t|≤3→
      ∀ «λ» : ℝ,0<«λ»→«λ»≤«λ₀»→ρ≤«λ»^(8*N+1)→
      let h₀ := fun q : ℝ=>g u (δ*q)
      let W := oneParamActualLiteralInnerWordDot h₀ n τ ρ flip
      let M := oneParamActualLiteralReserveMotionDot h₀ τ ρ flip z t
      ∀ (a : (Fin (n*4)→ℝ)→ℂ) (B : ℝ),1≤B→ContDiff ℝ 1 a→
        tsupport a⊆closedBall (0:Fin (n*4)→ℝ) 3→
        (∀ x∈closedBall (0:Fin (n*4)→ℝ) 3,‖a x‖≤B)→
        (∀ x∈closedBall (0:Fin (n*4)→ℝ) 3,∀ j : Fin (n*4),
          ‖fderiv ℝ a x (Pi.single j (1:ℝ))‖≤B)→
      ∀ (f : G→ℂ) (L : ℝ),0≤L→Continuous f→(∀ q,‖f q‖≤L)→
        ‖(∫ x,a x*f (M 1*W x))-(∫ x,a x*f (M 0*W x))‖≤Ctv*B*L*«λ» := by
  classical
  obtain ⟨Nmesh,τ,C₀,K₀,h,c,V₀,_,hτ,hτ1,hV₀,_,_,_,_,hCompact,hGeo⟩ :=
    oneParamGenericActualLine_literalReserve_compactGeometry_dot C g K hK hg
  let m := Module.finrank ℝ E
  let w := oneParamIntrinsicCommonReserveExponentDot m Nmesh
  let n := oneParamIntrinsicCommonReserveCountDot m Nmesh
  have hw : 0<w := by
    unfold w oneParamIntrinsicCommonReserveExponentDot
    omega
  let I := Fin (m+1)×Bool
  let P := fun i : I=>oneParamIntrinsicCanonicalCompactParamDot i.1.val Nmesh n h τ C₀ K₀ c i.2
  have hCases := fun i : I=>
    oneParamCompactGram_actualReserve_TV_dot C (P i)
      (hCompact i.1.val (Nat.le_of_lt_succ i.1.isLt) i.2).1
      (oneParamCanonicalCoefficientWordMatrixDot τ) (oneParamCanonicalCoefficientGramDot τ)
      (hCompact i.1.val (Nat.le_of_lt_succ i.1.isLt) i.2).2.1
      (hCompact i.1.val (Nat.le_of_lt_succ i.1.isLt) i.2).2.2.1
      (hCompact i.1.val (Nat.le_of_lt_succ i.1.isLt) i.2).2.2.2
      (fun θ _ x _=>oneParamCanonicalCoefficientGram_matrix_eq_dot τ θ x
        (oneParamCanonicalCoefficientWordMatrixDot τ θ x) rfl) V₀ hV₀
  choose D hD «λ₁» C₁ «hλ₁» «hλ₁1» hC₁ hTV using hCases
  have hne : (Finset.univ : Finset I).Nonempty := Finset.univ_nonempty
  obtain ⟨iD,_,hDmax⟩ := (Finset.univ : Finset I).exists_max_image D hne
  obtain ⟨«iλ»,_,«hλmin»⟩ := (Finset.univ : Finset I).exists_min_image «λ₁» hne
  obtain ⟨iC,_,hCmax⟩ := (Finset.univ : Finset I).exists_max_image C₁ hne
  let N := D iD
  let «λ₀» := «λ₁» «iλ»
  let Ctv := C₁ iC
  refine ⟨w,N,hw,hD iD,τ,«λ₀»,Ctv,hτ,hτ1,«hλ₁» «iλ»,«hλ₁1» «iλ»,hC₁ iC,?_⟩
  dsimp only
  intro u hu δ hδ ρ hρ flip z hz t ht «λ» «hλ» hsmall hRatio a B hB ha hSupp ha0 ha1 f L hL hf hfB
  obtain ⟨d,hd,θ,hθ,⟨H⟩⟩ := hGeo u hu δ hδ ρ hρ flip z hz t ht
  let i : I := (⟨d,Nat.lt_succ_of_le hd⟩,flip)
  have «hλi» : «λ»≤«λ₁» i := hsmall.trans («hλmin» i (Finset.mem_univ i))
  have «hλone» : «λ»≤1 := hsmall.trans («hλ₁1» «iλ»)
  have hDi : D i≤N := hDmax i (Finset.mem_univ i)
  have hExp : 8*D i+1≤8*N+1 := by omega
  have hRatio' : ρ≤«λ»^(8*D i+1) :=
    hRatio.trans (pow_le_pow_of_le_one «hλ».le «hλone» hExp)
  have hBound := hTV i θ hθ «λ» «hλ» «hλi» ρ hρ.1 hRatio' _ _ H
    a B hB ha hSupp ha0 ha1 f L hL hf hfB
  exact hBound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hCmax i (Finset.mem_univ i)) (zero_le_one.trans hB)) hL) «hλ».le)

end Actual

#check oneParamGenericActualLine_literalReserve_uniformTV_dot
#print axioms oneParamGenericActualLine_literalReserve_uniformTV_dot

end Wigner.Supplement51.Parametric
