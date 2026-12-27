module
public import WignerSupplementUniformActualScaledCurveBasesDot

@[expose] public section

/-! Literal actual fixed-curve common normalized coordinate
realization for both X(δt), Y(ηt) in the SAME admissible
scaled maximum frame selected from ONE original pure-word
family. Uniform scale radius and coordinate interval precede
all independently varying scales and actual frame selections.
No ambient inverse-frame norm, compact-limit group, or full
ambient rank. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open WignerPaperISteinStreet Matrix

/-- Actual admissible frame data with independent scales,
the chosen literal nonzero maximum frame and its true
uniform structure-constant bound. -/
structure PaperAdmissibleScaledFrameDot {L I J : Type*} [LieRing L] [LieAlgebra ℝ L]
    [Fintype J] [DecidableEq J]
    (b : Module.Basis J ℝ L) (v : I → L) (deg : I → ℕ×ℕ) (ρ C : ℝ) where
  δ : ℝ
  η : ℝ
  hδ : 0<δ
  hdρ : δ≤ρ
  hη : 0<η
  heρ : η≤ρ
  pick : J → I
  maximal : gradedIsMaxFrameDot b (gradedScaledWordDot v deg δ η) pick
  nonsing : (gradedFrameMatrixDot b (gradedScaledWordDot v deg δ η) pick).det≠0
  bracketBound : ∀ i j l : J,
    |gradedFrameCoordDot b (gradedScaledWordDot v deg δ η) pick
      (⁅gradedScaledWordDot v deg δ η (pick i),gradedScaledWordDot v deg δ η (pick j)⁆) l|≤C

end Wigner.SupplementPV.AnalyticWordControlDot

namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet Set Filter Metric
open scoped Matrix.Norms.Operator Topology NNReal
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

/-- True uniform common-scale coordinate realization in the
actual same selected frame for X and the actual half curve Y.
The supplied downset/frame data are precisely those proved by
paperActualSymmetricMatrixBody_generatedFiniteFrames_dot.
The parametric compactness here is only of normalized adjoint
operators for these fixed analytic curves. -/
theorem paperActualSymmetricCurves_uniformSelectedFrame_realization_dot {d m : ℕ}
    (X Y : ℝ → Mat d) (hX : AnalyticAt ℝ X 0) (hY : AnalyticAt ℝ Y 0)
    (hX₀ : X 0=1) (hY₀ : Y 0=1) :
    let W := ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y)
    let A := fun k => W k 0
    let B := fun k => W 0 k
    let G := paperGeneratedPureLieDot A B
    ∀ q : Mat d →ₗ[ℝ] G, (∀ z : G,q (z:Mat d)=z) →
      ∀ b : Module.Basis (Fin m) ℝ G, ∀ S : Finset PureBigradedBracketWordDot,
        let v := fun k : S => paperGeneratedPureWordDot A B k
        let deg := fun k : S => pureWordDegreeDot k
        (∀ i j, weightedDownspanDot ℝ (paperGeneratedPureWordDot A B) pureWordDegreeDot i j =
          weightedDownspanDot ℝ v deg i j) →
        gradedUniformFrameTailBoundDot b v deg →
        gradedUniformFrameBoundDot b v deg →
        ∃ ρ C : ℝ, 0<ρ ∧ ρ≤1 ∧ 0≤C ∧
          (∀ δ η : ℝ, 0<δ → δ≤ρ → 0<η → η≤ρ →
            ∃ pick : Fin m→S,
              gradedIsMaxFrameDot b (gradedScaledWordDot v deg δ η) pick ∧
              (gradedFrameMatrixDot b (gradedScaledWordDot v deg δ η) pick).det≠0 ∧
              (∀ i j l : Fin m, |gradedFrameCoordDot b (gradedScaledWordDot v deg δ η) pick
                (⁅gradedScaledWordDot v deg δ η (pick i),gradedScaledWordDot v deg δ η (pick j)⁆) l|≤C)) ∧
          (∀ F : PaperAdmissibleScaledFrameDot b v deg ρ C,
            ∀ t∈Icc (-(1/2:ℝ)) (1/2),
              (AnalyticAt ℝ X (F.δ*t) ∧ IsUnit (X (F.δ*t)) ∧
                paperMatrixLeftBodyDot X (F.δ*t)∈G) ∧
              (AnalyticAt ℝ Y (F.η*t) ∧ IsUnit (Y (F.η*t)) ∧
                paperMatrixLeftBodyDot Y (F.η*t)∈G)) ∧
          (∀ p : ℕ, ∃ V : ℝ, 0≤V ∧
            ∀ F : PaperAdmissibleScaledFrameDot b v deg ρ C, ∀ t∈Ioo (-(1:ℝ)) 1,
              ‖iteratedDeriv p (fun x => gradedFrameCoordDot b (gradedScaledWordDot v deg F.δ F.η) F.pick
                (q (F.δ • paperMatrixLeftBodyDot X (F.δ*x)))) t‖≤V ∧
              ‖iteratedDeriv p (fun x => gradedFrameCoordDot b (gradedScaledWordDot v deg F.δ F.η) F.pick
                (q (F.η • paperMatrixLeftBodyDot Y (F.η*x)))) t‖≤V) ∧
          ∃ a : ℝ≥0, 0<a ∧ ∃ ε : ℝ, 0<ε ∧ ε≤1/2 ∧ ∃ M : ℝ≥0,
            ∀ F : PaperAdmissibleScaledFrameDot b v deg ρ C,
              ∃ cX cY : ℝ → (Fin m → ℝ), cX 0=0 ∧ cY 0=0 ∧
                ∀ t∈Ioo (-ε) ε,
                  cX t∈Metric.closedBall (0 : Fin m → ℝ) (a:ℝ) ∧ cY t∈Metric.closedBall (0 : Fin m → ℝ) (a:ℝ) ∧
                  ‖deriv cX t‖≤(M:ℝ) ∧ ‖deriv cY t‖≤(M:ℝ) ∧
                  X (F.δ*t) = paperBasisExpProductDot (List.finRange m)
                    (fun i => (gradedScaledWordDot v deg F.δ F.η (F.pick i)).val) (cX t) ∧
                  Y (F.η*t) = paperBasisExpProductDot (List.finRange m)
                    (fun i => (gradedScaledWordDot v deg F.δ F.η (F.pick i)).val) (cY t) := by
  dsimp only
  intro q hq b S hdown hTail hFrame
  let W := ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y)
  let A := fun k => W k 0
  let B := fun k => W 0 k
  let G := paperGeneratedPureLieDot A B
  let v := fun k : S => paperGeneratedPureWordDot A B k
  let deg := fun k : S => pureWordDegreeDot k
  obtain ⟨C,hC,hFrames⟩ := hFrame
  obtain ⟨r,hR,hr₁,hVel⟩ := paperActualPureLeftBodies_uniformSelectedFrame_dot X Y hX hY hX₀ hY₀
    1 le_rfl q hq b S hdown hTail
  obtain ⟨V,hV,hVel₀⟩ := hVel 0
  let VB : ℝ≥0 := ⟨V,hV⟩
  have hXu : ∀ᶠ t in 𝓝 0, IsUnit (X t) :=
    hX.continuousAt.eventually (Units.isOpen.eventually_mem
      (show IsUnit (X 0) by rw [hX₀]; exact isUnit_one))
  have hYu : ∀ᶠ t in 𝓝 0, IsUnit (Y t) :=
    hY.continuousAt.eventually (Units.isOpen.eventually_mem
      (show IsUnit (Y 0) by rw [hY₀]; exact isUnit_one))
  have hLeft := paperActualPureLeftBodies_eventually_mem_generated_dot X Y hX hY hX₀ hY₀
  have hLocal : ∀ᶠ t in 𝓝 0,
      (AnalyticAt ℝ X t ∧ IsUnit (X t) ∧ paperMatrixLeftBodyDot X t∈G) ∧
      (AnalyticAt ℝ Y t ∧ IsUnit (Y t) ∧ paperMatrixLeftBodyDot Y t∈G) := by
    filter_upwards [hX.eventually_analyticAt,hXu,hLeft.1,hY.eventually_analyticAt,hYu,hLeft.2]
      with t hxa hxu hxl hya hyu hyl
    exact ⟨⟨hxa,hxu,hxl⟩,⟨hya,hyu,hyl⟩⟩
  obtain ⟨R,hR₀,hLoc⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hLocal
  let ρ := min r R
  have hρ : 0<ρ := lt_min hR hR₀
  have hρr : ρ≤r := min_le_left _ _
  have hρR : ρ≤R := min_le_right _ _
  have hρ₁ : ρ≤1 := hρr.trans hr₁
  let F := PaperAdmissibleScaledFrameDot b v deg ρ C
  let Θ := F × Bool
  let bθ := fun θ : Θ =>
    paperFrameBasisDot b (gradedScaledWordDot v deg θ.1.δ θ.1.η) θ.1.pick θ.1.nonsing
  let Z := fun θ : Θ => if θ.2 then X else Y
  let «λs» := fun θ : Θ => if θ.2 then θ.1.δ else θ.1.η
  have hBr (θ : Θ) (i j l : Fin m) : |(bθ θ).equivFun ⁅bθ θ i,bθ θ j⁆ l|≤C := by
    dsimp only [bθ]
    simp only [paperFrameBasis_equivFun_dot,paperFrameBasis_apply_dot]
    exact θ.1.bracketBound i j l
  have hZ₀ (θ : Θ) : Z θ 0=1 := by
    cases h : θ.2 <;> simp [Z,h,hX₀,hY₀]
  have hscale (θ : Θ) : 0<«λs» θ ∧ «λs» θ≤ρ := by
    cases h : θ.2
    · simpa [«λs»,h] using ⟨θ.1.hη,θ.1.heρ⟩
    · simpa [«λs»,h] using ⟨θ.1.hδ,θ.1.hdρ⟩
  have hAll (θ : Θ) (t : ℝ) (ht : t∈Icc (-(1/2:ℝ)) (1/2)) :
      AnalyticAt ℝ (Z θ) («λs» θ*t) ∧ IsUnit (Z θ («λs» θ*t)) ∧
        paperMatrixLeftBodyDot (Z θ) («λs» θ*t)∈G := by
    have ht' : |t|≤1 := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have harg : «λs» θ*t∈closedBall (0:ℝ) R := by
      rw [mem_closedBall,Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg (hscale θ).1.le]
      calc
        _ ≤ «λs» θ*1 := mul_le_mul_of_nonneg_left ht' (hscale θ).1.le
        _ ≤ R := by rw [mul_one]; exact (hscale θ).2.trans hρR
    have hh := hLoc (x := «λs» θ*t) harg
    cases h : θ.2
    · simpa [Z,h] using hh.2
    · simpa [Z,h] using hh.1
  have hVel' (θ : Θ) (t : ℝ) (ht : t∈Icc (-(1/2:ℝ)) (1/2)) :
      ‖paperBasisAmbientCoordinateDot G (bθ θ) q
        («λs» θ • paperMatrixLeftBodyDot (Z θ) («λs» θ*t))‖≤VB := by
    have ht' : t∈Ioo (-(1:ℝ)) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have h := hVel₀ θ.1.pick θ.1.δ θ.1.η θ.1.hδ (θ.1.hdρ.trans hρr)
      θ.1.hη (θ.1.heρ.trans hρr) θ.1.maximal θ.1.nonsing t ht'
    simp only [iteratedDeriv_zero] at h
    simp only [paperBasisAmbientCoordinate_apply_dot,bθ,paperFrameBasis_equivFun_dot]
    change ‖gradedFrameCoordDot b (gradedScaledWordDot v deg θ.1.δ θ.1.η) θ.1.pick
      (q («λs» θ • paperMatrixLeftBodyDot (Z θ) («λs» θ*t)))‖≤V
    cases hs : θ.2
    · simpa [«λs»,Z,hs] using h.2
    · simpa [«λs»,Z,hs] using h.1
  obtain ⟨a,ha,ε,hε,hε₁,M,hSol⟩ := paperUniformScaledMatrixCurveInBases_realization_dot G bθ q hq
    C hC hBr Z «λs» hZ₀ (1/2:ℝ) (by norm_num) VB hAll hVel'
  refine ⟨ρ,C,hρ,hρ₁,hC,?_,?_,?_,a,ha,ε,hε,hε₁,M,?_⟩
  · intro δ η hδ hdρ hη heρ
    obtain ⟨pick,hm,hn,_,hbr⟩ := hFrames δ η ⟨hδ,hdρ.trans hρ₁⟩ ⟨hη,heρ.trans hρ₁⟩
    exact ⟨pick,hm,hn,hbr⟩
  · intro F t ht
    exact ⟨by simpa [Z,«λs»] using hAll (F,true) t ht,
      by simpa [Z,«λs»] using hAll (F,false) t ht⟩
  · intro p
    obtain ⟨V',hV',hP⟩ := hVel p
    refine ⟨V',hV',?_⟩
    intro F t ht
    exact hP F.pick F.δ F.η F.hδ (F.hdρ.trans hρr)
      F.hη (F.heρ.trans hρr) F.maximal F.nonsing t ht
  · intro F
    obtain ⟨cX,hXc,hXeq⟩ := hSol (F,true)
    obtain ⟨cY,hYc,hYeq⟩ := hSol (F,false)
    refine ⟨cX,cY,hXc,hYc,?_⟩
    intro t ht
    have hx := hXeq t ht
    have hy := hYeq t ht
    refine ⟨hx.1,hy.1,hx.2.1,hy.2.1,?_,?_⟩
    · simpa [«λs»,Z,bθ,paperFrameBasis_apply_dot] using hx.2.2
    · simpa [«λs»,Z,bθ,paperFrameBasis_apply_dot] using hy.2.2

#print axioms paperActualSymmetricCurves_uniformSelectedFrame_realization_dot
end Flandrin.Graph
