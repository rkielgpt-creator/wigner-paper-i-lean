module
public import WignerSupplementActualPureTaylorSampleDataDot

@[expose] public section

/-! True uniform geometric Taylor coefficient bounds for the
actual pure matrix radial fields in their same admissible
scaled maximum frames. This is stronger than uniform C∞
bounds, and is the analytic compactness input for the actual
word determinant family. It uses the actual all-downset tail
bound; no compact-limit group or ambient frame inverse. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open scoped ContDiff

def paperUniformTaylorGeomBoundDot {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : P→ℝ→E) : Prop :=
  ∃ C K : ℝ, 0≤C ∧ 1≤K ∧ ∀ p n, ‖ordinaryTaylorCoeffDot (f p) n‖≤C*K^n

end Wigner.SupplementPV.AnalyticWordControlDot

namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet Matrix Set
open scoped Matrix.Norms.Operator Topology ContDiff BigOperators
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

/-- Actual pure X and Y² normalized radial coefficient
geometric bound, in every valid maximum frame, from the
literal bidegree coefficients of the actual symmetric
matrix radial body and exact finite downset control. -/
theorem paperActualSelectedPureRadial_uniform_geometric_dot {d m : ℕ}
    (X Y : ℝ→Mat d) (hX : AnalyticAt ℝ X 0) (hY : AnalyticAt ℝ Y 0)
    (hX₀ : X 0=1) (hY₀ : Y 0=1) :
    let Body := paperActualSymmetricMatrixBodyDot X Y
    let W := ordinaryBivariateTaylorCoeffDot Body
    let A := fun k => W k 0
    let B := fun k => W 0 k
    let G := paperGeneratedPureLieDot A B
    ∀ q : Mat d→ₗ[ℝ] G, (∀ z : G,q (z:Mat d)=z) →
      ∀ b : Module.Basis (Fin m) ℝ G, ∀ S : Finset PureBigradedBracketWordDot,
        let v := fun k : S => paperGeneratedPureWordDot A B k
        let deg := fun k : S => pureWordDegreeDot k
        (∀ i j, weightedDownspanDot ℝ (paperGeneratedPureWordDot A B) pureWordDegreeDot i j =
          weightedDownspanDot ℝ v deg i j) →
        gradedUniformFrameTailBoundDot b v deg →
        ∀ (ρ Cframe : ℝ), ρ≤1 →
          paperUniformTaylorGeomBoundDot
            (fun p : (PaperAdmissibleScaledFrameDot b v deg ρ Cframe)×Bool =>
              paperActualBasisRadialDot G (paperAdmissibleFrameBasisDot b v deg p.1) q
                (paperActualSelectedPureCurveDot X Y p.1.δ p.1.η p.2)) := by
  dsimp only
  intro q hq b S hdown hTail ρ Cframe hρ
  let Body := paperActualSymmetricMatrixBodyDot X Y
  let W := ordinaryBivariateTaylorCoeffDot Body
  let A := fun k => W k 0
  let B := fun k => W 0 k
  let v := fun k : S => paperGeneratedPureWordDot A B k
  let deg := fun k : S => pureWordDegreeDot k
  let G := paperGeneratedPureLieDot A B
  let D₁ := ∑ k : S,(deg k).1
  let D₂ := ∑ k : S,(deg k).2
  have hD (k : S) : (deg k).1≤D₁ ∧ (deg k).2≤D₂ :=
    ⟨Finset.single_le_sum (fun l _=>Nat.zero_le (deg l).1) (Finset.mem_univ k),
      Finset.single_le_sum (fun l _=>Nat.zero_le (deg l).2) (Finset.mem_univ k)⟩
  have hW (i j : ℕ) : q (W i j)∈weightedDownspanDot ℝ v deg i j := by
    have h := paperActualSymmetricMatrixBody_bigraded_control_dot X Y hX hY hX₀ hY₀ i j
    dsimp only at h
    rw [paperMatrixAd_forget_eq_lie_dot d] at h
    rw [←hdown]
    exact paperGeneratedPureGrade_projected_downspan_dot A B q hq i j _ h
  obtain ⟨C₀,K,hC₀,hK,hGeom⟩ := paperActualSymmetricMatrixBody_geometric_dot X Y hX hY hX₀ hY₀
  obtain ⟨C,hC,hTail'⟩ := paperGuardedFrameTaylor_coordinateTail_dot Body q b v deg C₀ K
    (zero_le_one.trans hC₀) hK D₁ D₂ hD hGeom hW hTail
  let F := PaperAdmissibleScaledFrameDot b v deg ρ Cframe
  let bF := fun f : F=>paperAdmissibleFrameBasisDot b v deg f
  have hCoord (f : F) (i j : ℕ) :
      ‖paperBasisAmbientCoordinateDot G (bF f) q ((f.δ^i*f.η^j) • W i j)‖≤C*K^(i+j) := by
    have hδ : f.δ∈Ioc (0:ℝ) 1 := ⟨f.hδ,f.hdρ.trans hρ⟩
    have hη : f.η∈Ioc (0:ℝ) 1 := ⟨f.hη,f.heρ.trans hρ⟩
    have h := hTail' f.pick f.δ f.η hδ hη i j
    rw [paperScaledTaylorCoordinateDot,paperGuardedFrameCLM_of_valid_dot q b v deg f.pick f.δ f.η
      f.maximal f.nonsing,paperActualFrameCLM_apply_dot] at h
    have hpowδ : f.δ^(i-D₁)≤1 := by
      simpa only [pow_zero] using pow_right_anti₀ f.hδ.le hδ.2 (Nat.zero_le (i-D₁))
    have hpowη : f.η^(j-D₂)≤1 := by
      simpa only [pow_zero] using pow_right_anti₀ f.hη.le hη.2 (Nat.zero_le (j-D₂))
    have hh : C*K^(i+j)*f.δ^(i-D₁)*f.η^(j-D₂)≤C*K^(i+j) := by
      calc
        _ ≤ C*K^(i+j)*1*1 := mul_le_mul
          (mul_le_mul_of_nonneg_left hpowδ (by positivity)) hpowη (pow_nonneg f.hη.le _) (by positivity)
        _ = _ := by ring
    simpa only [bF,paperAdmissibleFrameBasisDot,paperBasisAmbientCoordinate_apply_dot,
      paperFrameBasis_equivFun_dot] using h.trans hh
  refine ⟨C,K,hC,hK,?_⟩
  intro p n
  have h := paperActualSelectedPureCurve_radial_coeff_dot X Y hX hY hX₀ hY₀ G (bF p.1) q p.1.δ p.1.η n
  cases hp : p.2
  · simp only [hp]
    rw [h.2]
    simpa only [pow_zero,one_mul,zero_add,bF] using hCoord p.1 0 n
  · simp only [hp]
    rw [h.1]
    simpa only [pow_zero,mul_one,add_zero,bF] using hCoord p.1 n 0

/-- Actual normalized ordinary left coefficient is the next
actual radial coefficient. No differentiation assumption
beyond the local actual pure data. -/
theorem paperActualBasisPureData_ordinary_geometric_dot {d m : ℕ} {P : Type*}
    (G : LieSubalgebra ℝ (Mat d)) (b : P→Module.Basis (Fin m) ℝ G) (q : Mat d→ₗ[ℝ] G)
    (Z : P→ℝ→Mat d) (I : Set ℝ) (h₀ : (0:ℝ)∈I)
    (hData : PaperActualBasisPureDataDot G b q Z I)
    (hRad : paperUniformTaylorGeomBoundDot (fun p=>paperActualBasisRadialDot G (b p) q (Z p))) :
    paperUniformTaylorGeomBoundDot
      (fun p t=>paperBasisAmbientCoordinateDot G (b p) q (paperMatrixLeftBodyDot (Z p) t)) := by
  obtain ⟨C,K,hC,hK,h⟩ := hRad
  refine ⟨C*K,K,by positivity,hK,?_⟩
  intro p n
  let ℓ := fun t=>paperBasisAmbientCoordinateDot G (b p) q (paperMatrixLeftBodyDot (Z p) t)
  have hl := hData.localData p 0 h₀
  have hℓ : ContDiffAt ℝ ∞ ℓ 0 :=
    (((paperBasisAmbientCoordinateDot G (b p) q).analyticAt _).comp
      (paperMatrixLeftBody_analyticAt_unit_dot (Z p) 0 hl.1 hl.2.1)).contDiffAt
  have he : paperActualBasisRadialDot G (b p) q (Z p)=fun t=>t•ℓ t := by
    funext t
    simp only [paperActualBasisRadialDot,paperMatrixRadialBodyDot,paperMatrixLeftBodyDot,ℓ,map_smul]
  have hh := h p (n+1)
  dsimp only at hh
  rw [he,ordinaryTaylorCoeff_t_smul_succ_dot ℓ n hℓ,pow_succ] at hh
  simpa only [mul_assoc,mul_left_comm,mul_comm,ℓ] using hh

#print axioms paperActualSelectedPureRadial_uniform_geometric_dot
#print axioms paperActualBasisPureData_ordinary_geometric_dot
end Flandrin.Graph
