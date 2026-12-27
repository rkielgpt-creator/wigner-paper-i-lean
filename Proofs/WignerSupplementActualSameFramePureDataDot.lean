module
public import WignerSupplementUniformActualTaylorRemainderDot

@[expose] public section

/-! Actual same-frame pure curve family, X(δt) and the true
second pure curve Y(ηt)². Both are honest matrix group curves
in their actually generated Lie algebra, including the
proper/zero-dimensional case. The common interval and all
uniform finite radial and adjoint derivative bounds precede
all scales and actual admissible selected maximum frames. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open WignerPaperISteinStreet

def paperAdmissibleFrameBasisDot {L I J : Type*} [LieRing L] [LieAlgebra ℝ L]
    [Fintype J] [DecidableEq J] (b : Module.Basis J ℝ L) (v : I→L) (deg : I→ℕ×ℕ)
    {ρ C : ℝ} (F : PaperAdmissibleScaledFrameDot b v deg ρ C) : Module.Basis J ℝ L :=
  paperFrameBasisDot b (gradedScaledWordDot v deg F.δ F.η) F.pick F.nonsing

end Wigner.SupplementPV.AnalyticWordControlDot

namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet Matrix Filter Set Metric
open scoped Matrix.Norms.Operator Topology ContDiff
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

/-- Both actual half curves (X, Y), in the same selected
frame used for the actual pure X and Y² fields. -/
def paperActualSelectedHalfCurveDot {d : ℕ} (X Y : ℝ→Mat d) (δ η : ℝ) (axis : Bool) :
    ℝ→Mat d := fun t => (if axis then X else Y) ((if axis then δ else η)*t)

def paperActualSelectedPureCurveDot {d : ℕ} (X Y : ℝ→Mat d) (δ η : ℝ) (axis : Bool) :
    ℝ→Mat d :=
  if axis then (fun t => X (δ*t)) else (fun t => Y (η*t)*Y (η*t))

def paperActualBasisRadialDot {d m : ℕ} (G : LieSubalgebra ℝ (Mat d))
    (b : Module.Basis (Fin m) ℝ G) (q : Mat d→ₗ[ℝ] G) (Z : ℝ→Mat d) (t : ℝ) : Fin m→ℝ :=
  paperBasisAmbientCoordinateDot G b q (paperMatrixRadialBodyDot Z t)

/-- The actual (not postulated formal) normalized pure fields.
No assertion about ambient full Lie algebra rank. -/
structure PaperActualBasisPureDataDot {d m : ℕ} {P : Type*}
    (G : LieSubalgebra ℝ (Mat d)) (b : P→Module.Basis (Fin m) ℝ G)
    (q : Mat d→ₗ[ℝ] G) (Z : P→ℝ→Mat d) (I : Set ℝ) : Prop where
  origin : ∀ p,Z p 0=1
  localData : ∀ p t, t∈I → AnalyticAt ℝ (Z p) t ∧ IsUnit (Z p t) ∧
    paperMatrixLeftBodyDot (Z p) t∈G
  preserve : ∀ p t, t∈I → ∀ v∈G,paperMatrixAdjointDot (Z p) t v∈G
  ordinaryBound : paperUniformDerivativeBoundDot
    (fun p t => paperBasisAmbientCoordinateDot G (b p) q (paperMatrixLeftBodyDot (Z p) t)) I
  radialBound : paperUniformDerivativeBoundDot (fun p => paperActualBasisRadialDot G (b p) q (Z p)) I
  adjointBound : paperUniformDerivativeBoundDot (fun p => paperActualBasisAdjointDot G (b p) q (Z p)) I

/-- Actual adjacent square conjugation identity on ambient
vectors. Used only to preserve the actual generated G. -/
theorem paperMatrixAdjoint_square_apply_dot {d : ℕ} (Z : ℝ→Mat d) (t : ℝ) (v : Mat d) :
    paperMatrixAdjointDot (fun s => Z s*Z s) t v =
      paperMatrixAdjointDot Z t (paperMatrixAdjointDot Z t v) := by
  simp only [paperMatrixAdjoint_apply_dot,Matrix.mul_inv_rev]
  noncomm_ring

theorem paperActualSymmetricCurves_uniformSelectedHalfAndPureData_dot {d m : ℕ}
    (X Y : ℝ→Mat d) (hX : AnalyticAt ℝ X 0) (hY : AnalyticAt ℝ Y 0)
    (hX₀ : X 0=1) (hY₀ : Y 0=1) :
    let W := ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y)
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
        gradedUniformFrameBoundDot b v deg →
        ∃ ρ C : ℝ, 0<ρ ∧ ρ≤1 ∧ 0≤C ∧
          (∀ δ η : ℝ, 0<δ → δ≤ρ → 0<η → η≤ρ →
            ∃ pick : Fin m→S,
              gradedIsMaxFrameDot b (gradedScaledWordDot v deg δ η) pick ∧
              (gradedFrameMatrixDot b (gradedScaledWordDot v deg δ η) pick).det≠0 ∧
              (∀ i j l : Fin m, |gradedFrameCoordDot b (gradedScaledWordDot v deg δ η) pick
                (⁅gradedScaledWordDot v deg δ η (pick i),gradedScaledWordDot v deg δ η (pick j)⁆) l|≤C)) ∧
          ∃ ε : ℝ, 0<ε ∧ ε≤1/2 ∧
            PaperActualBasisPureDataDot G
              (fun p : (PaperAdmissibleScaledFrameDot b v deg ρ C)×Bool =>
                paperAdmissibleFrameBasisDot b v deg p.1) q
              (fun p => paperActualSelectedHalfCurveDot X Y p.1.δ p.1.η p.2) (Ioo (-ε) ε) ∧
            PaperActualBasisPureDataDot G
              (fun p : (PaperAdmissibleScaledFrameDot b v deg ρ C)×Bool =>
                paperAdmissibleFrameBasisDot b v deg p.1) q
              (fun p => paperActualSelectedPureCurveDot X Y p.1.δ p.1.η p.2) (Ioo (-ε) ε) := by
  dsimp only
  intro q hq b S hdown hTail hFrame
  let W := ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y)
  let A := fun k => W k 0
  let B := fun k => W 0 k
  let G := paperGeneratedPureLieDot A B
  let v := fun k : S => paperGeneratedPureWordDot A B k
  let deg := fun k : S => pureWordDegreeDot k
  obtain ⟨ρ,C,hρ,hρ₁,hC,hFrames,hLoc,hVel,a,ha,ε,hε,hε₁,M,hChart⟩ :=
    paperActualSymmetricCurves_uniformSelectedFrame_realization_dot X Y hX hY hX₀ hY₀
      q hq b S hdown hTail hFrame
  let F := PaperAdmissibleScaledFrameDot b v deg ρ C
  let P := F×Bool
  let bP := fun p : P => paperAdmissibleFrameBasisDot b v deg p.1
  let Z₀ := fun p : P => if p.2 then X else Y
  let scale := fun p : P => if p.2 then p.1.δ else p.1.η
  let Z := fun p : P => fun t => Z₀ p (scale p*t)
  let I := Ioo (-ε) ε
  have hI : IsOpen I := isOpen_Ioo
  have hSub (t : ℝ) (ht : t∈I) : t∈Icc (-(1/2:ℝ)) (1/2) :=
    ⟨by dsimp [I] at ht; linarith [ht.1],by dsimp [I] at ht; linarith [ht.2]⟩
  have hUnitI (t : ℝ) (ht : t∈I) : t∈Ioo (-1:ℝ) 1 := by
    have hh := hSub t ht
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have hLoc' (p : P) (t : ℝ) (ht : t∈I) :
      AnalyticAt ℝ (Z₀ p) (scale p*t) ∧ IsUnit (Z p t) ∧
      paperMatrixLeftBodyDot (Z₀ p) (scale p*t)∈G := by
    have hh := hLoc p.1 t (hSub t ht)
    cases hs : p.2
    · simpa [Z,Z₀,scale,hs] using hh.2
    · simpa [Z,Z₀,scale,hs] using hh.1
  have hZ (p : P) (t : ℝ) (ht : t∈I) :
      AnalyticAt ℝ (Z p) t ∧ IsUnit (Z p t) ∧ paperMatrixLeftBodyDot (Z p) t∈G := by
    have hh := hLoc' p t ht
    have hs : AnalyticAt ℝ (fun x : ℝ => scale p*x) t := analyticAt_const.mul analyticAt_id
    refine ⟨hh.1.comp hs,hh.2.1,?_⟩
    change paperMatrixLeftBodyDot (fun u => Z₀ p (scale p*u)) t∈G
    rw [paperMatrixLeftBody_scaled_dot _ _ _ hh.1.differentiableAt]
    exact G.smul_mem _ hh.2.2
  have hBr (p : P) (i j l : Fin m) : |(bP p).equivFun ⁅bP p i,bP p j⁆ l|≤C := by
    simpa only [bP,paperAdmissibleFrameBasisDot,paperFrameBasis_equivFun_dot,paperFrameBasis_apply_dot]
      using p.1.bracketBound i j l
  let ℓ := fun p t => paperBasisAmbientCoordinateDot G (bP p) q (paperMatrixLeftBodyDot (Z p) t)
  let ℓraw := fun p t => gradedFrameCoordDot b (gradedScaledWordDot v deg p.1.δ p.1.η) p.1.pick
    (q (scale p • paperMatrixLeftBodyDot (Z₀ p) (scale p*t)))
  have hℓraw : paperUniformDerivativeBoundDot ℓraw I := by
    intro n
    obtain ⟨V,hV,hV'⟩ := hVel n
    refine ⟨V,hV,?_⟩
    intro p t ht
    have hh := hV' p.1 t (hUnitI t ht)
    cases hs : p.2
    · simpa [ℓraw,Z₀,scale,hs] using hh.2
    · simpa [ℓraw,Z₀,scale,hs] using hh.1
  have hEq (p : P) (t : ℝ) (ht : t∈I) : ℓraw p t=ℓ p t := by
    simp only [ℓraw,ℓ,bP,paperAdmissibleFrameBasisDot,paperBasisAmbientCoordinate_apply_dot,
      paperFrameBasis_equivFun_dot,Z,paperMatrixLeftBody_scaled_dot _ _ _ (hLoc' p t ht).1.differentiableAt]
  have hℓ := paperUniformDerivativeBound_congr_dot ℓraw ℓ I hI hEq hℓraw
  have hReal (p : P) : ∃ c : ℝ→(Fin m→ℝ), ∀ t∈I, ‖c t‖≤a ∧
      Z p t=paperBasisExpProductDot (List.finRange m) (fun i => (bP p i:Mat d)) (c t) := by
    obtain ⟨cX,cY,_,_,hc⟩ := hChart p.1
    cases hs : p.2
    · refine ⟨cY,fun t ht => ⟨?_,?_⟩⟩
      · have hh := (hc t ht).2.1
        rwa [mem_closedBall,dist_zero_right] at hh
      · simpa [bP,paperAdmissibleFrameBasisDot,paperFrameBasis_apply_dot,Z,Z₀,scale,hs] using
          (hc t ht).2.2.2.2.2
    · refine ⟨cX,fun t ht => ⟨?_,?_⟩⟩
      · have hh := (hc t ht).1
        rwa [mem_closedBall,dist_zero_right] at hh
      · simpa [bP,paperAdmissibleFrameBasisDot,paperFrameBasis_apply_dot,Z,Z₀,scale,hs] using
          (hc t ht).2.2.2.2.1
  have hAd (p : P) (t : ℝ) (ht : t∈I) : ∀ w∈G,paperMatrixAdjointDot (Z p) t w∈G := by
    obtain ⟨c,hc⟩ := hReal p
    exact (paperActualBasisAdjoint_eq_word_dot G (bP p) q hq (Z p) t (c t) (hc t ht).2).2
  let U := fun p => paperActualBasisAdjointDot G (bP p) q (Z p)
  have hU : paperUniformDerivativeBoundDot U I :=
    paperUniformActualBasisAdjoint_derivatives_dot G bP q hq Z I hI C a hC ha.le hBr hZ hℓ hReal
  have hSq := paperUniformActualBasisSquare_derivatives_dot G q hq bP Z I hI hZ hAd hℓ hU
  let Zp := fun p : P => paperActualSelectedPureCurveDot X Y p.1.δ p.1.η p.2
  have hpLocal (p : P) (t : ℝ) (ht : t∈I) :
      AnalyticAt ℝ (Zp p) t ∧ IsUnit (Zp p t) ∧ paperMatrixLeftBodyDot (Zp p) t∈G := by
    have hh := hZ p t ht
    have hs : AnalyticAt ℝ (fun x => Z p x*Z p x) t := hh.1.mul hh.1
    have hsU : IsUnit (Z p t*Z p t) := hh.2.1.mul hh.2.1
    have hsD : paperMatrixLeftBodyDot (fun x => Z p x*Z p x) t∈G := by
      rw [paperMatrixLeftBody_mul_dot (Z p) (Z p) t hh.1.differentiableAt hh.1.differentiableAt hh.2.1]
      exact G.add_mem (hAd p t ht _ hh.2.2) hh.2.2
    cases hb : p.2
    · simpa [Zp,paperActualSelectedPureCurveDot,Z,Z₀,scale,hb] using And.intro hs (And.intro hsU hsD)
    · simpa [Zp,paperActualSelectedPureCurveDot,Z,Z₀,scale,hb] using hh
  have hpAd (p : P) (t : ℝ) (ht : t∈I) (w : Mat d) (hw : w∈G) :
      paperMatrixAdjointDot (Zp p) t w∈G := by
    have hs : paperMatrixAdjointDot (fun x => Z p x*Z p x) t w∈G := by
      rw [paperMatrixAdjoint_square_apply_dot]
      exact hAd p t ht _ (hAd p t ht w hw)
    cases hb : p.2
    · simpa [Zp,paperActualSelectedPureCurveDot,Z,Z₀,scale,hb] using hs
    · simpa [Zp,paperActualSelectedPureCurveDot,Z,Z₀,scale,hb] using hAd p t ht w hw
  let ℓp := fun p t => paperBasisAmbientCoordinateDot G (bP p) q (paperMatrixLeftBodyDot (Zp p) t)
  have hpVel : paperUniformDerivativeBoundDot ℓp I := by
    intro n
    obtain ⟨M₁,hM₁,h₁⟩ := hℓ n
    obtain ⟨M₂,hM₂,h₂⟩ := hSq.1 n
    refine ⟨M₁+M₂,add_nonneg hM₁ hM₂,?_⟩
    intro p t ht
    cases hb : p.2
    · have hh := (h₂ p t ht).trans (le_add_of_nonneg_left hM₁)
      simpa [ℓp,Zp,paperActualSelectedPureCurveDot,Z,Z₀,scale,hb] using hh
    · have hh := (h₁ p t ht).trans (le_add_of_nonneg_right hM₂)
      simpa [ℓp,ℓ,Zp,paperActualSelectedPureCurveDot,Z,Z₀,scale,hb] using hh
  have hpℓSmooth (p : P) (t : ℝ) (ht : t∈I) : ContDiffAt ℝ ∞ (ℓp p) t :=
    (((paperBasisAmbientCoordinateDot G (bP p) q).analyticAt _).comp
      (paperMatrixLeftBody_analyticAt_unit_dot (Zp p) t (hpLocal p t ht).1 (hpLocal p t ht).2.1)).contDiffAt
  have hpRad : paperUniformDerivativeBoundDot (fun p => paperActualBasisRadialDot G (bP p) q (Zp p)) I := by
    have hh := paperUniformDerivativeBound_radial_dot ℓp I 1
      (fun t ht => (abs_lt.mpr (hUnitI t ht)).le) hpℓSmooth hpVel
    apply paperUniformDerivativeBound_congr_dot _ _ I hI _ hh
    intro p t _
    simp only [paperActualBasisRadialDot,paperMatrixRadialBodyDot,paperMatrixLeftBodyDot,ℓp,map_smul]
  have hpU : paperUniformDerivativeBoundDot (fun p => paperActualBasisAdjointDot G (bP p) q (Zp p)) I := by
    intro n
    obtain ⟨M₁,hM₁,h₁⟩ := hU n
    obtain ⟨M₂,hM₂,h₂⟩ := hSq.2 n
    refine ⟨M₁+M₂,add_nonneg hM₁ hM₂,?_⟩
    intro p t ht
    cases hb : p.2
    · have hh := (h₂ p t ht).trans (le_add_of_nonneg_left hM₁)
      simpa [Zp,paperActualSelectedPureCurveDot,Z,Z₀,scale,hb] using hh
    · have hh := (h₁ p t ht).trans (le_add_of_nonneg_right hM₂)
      simpa [U,Zp,paperActualSelectedPureCurveDot,Z,Z₀,scale,hb] using hh
  have hp₀ (p : P) : Zp p 0=1 := by
    cases hb : p.2 <;> simp [Zp,paperActualSelectedPureCurveDot,hb,hX₀,hY₀]
  have hHalf₀ (p : P) : Z p 0=1 := by
    cases hb : p.2 <;> simp [Z,Z₀,scale,hb,hX₀,hY₀]
  have hHalfℓSmooth (p : P) (t : ℝ) (ht : t∈I) : ContDiffAt ℝ ∞ (ℓ p) t :=
    (((paperBasisAmbientCoordinateDot G (bP p) q).analyticAt _).comp
      (paperMatrixLeftBody_analyticAt_unit_dot (Z p) t (hZ p t ht).1 (hZ p t ht).2.1)).contDiffAt
  have hHalfRad : paperUniformDerivativeBoundDot (fun p => paperActualBasisRadialDot G (bP p) q (Z p)) I := by
    have hh := paperUniformDerivativeBound_radial_dot ℓ I 1
      (fun t ht => (abs_lt.mpr (hUnitI t ht)).le) hHalfℓSmooth hℓ
    apply paperUniformDerivativeBound_congr_dot _ _ I hI _ hh
    intro p t _
    simp only [paperActualBasisRadialDot,paperMatrixRadialBodyDot,paperMatrixLeftBodyDot,ℓ,map_smul]
  have hHalf : PaperActualBasisPureDataDot G bP q Z I :=
    ⟨hHalf₀,hZ,hAd,hℓ,hHalfRad,hU⟩
  exact ⟨ρ,C,hρ,hρ₁,hC,hFrames,ε,hε,hε₁,hHalf,⟨hp₀,hpLocal,hpAd,hpVel,hpRad,hpU⟩⟩

/-- The original pure-only interface, with the same statement,
is the direct projection of the stronger same-frame witness. -/
theorem paperActualSymmetricCurves_uniformSelectedPureData_dot {d m : ℕ}
    (X Y : ℝ→Mat d) (hX : AnalyticAt ℝ X 0) (hY : AnalyticAt ℝ Y 0)
    (hX₀ : X 0=1) (hY₀ : Y 0=1) :
    let W := ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y)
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
        gradedUniformFrameBoundDot b v deg →
        ∃ ρ C : ℝ, 0<ρ ∧ ρ≤1 ∧ 0≤C ∧
          (∀ δ η : ℝ, 0<δ → δ≤ρ → 0<η → η≤ρ →
            ∃ pick : Fin m→S,
              gradedIsMaxFrameDot b (gradedScaledWordDot v deg δ η) pick ∧
              (gradedFrameMatrixDot b (gradedScaledWordDot v deg δ η) pick).det≠0 ∧
              (∀ i j l : Fin m, |gradedFrameCoordDot b (gradedScaledWordDot v deg δ η) pick
                (⁅gradedScaledWordDot v deg δ η (pick i),gradedScaledWordDot v deg δ η (pick j)⁆) l|≤C)) ∧
          ∃ ε : ℝ, 0<ε ∧ ε≤1/2 ∧
            PaperActualBasisPureDataDot G
              (fun p : (PaperAdmissibleScaledFrameDot b v deg ρ C)×Bool =>
                paperAdmissibleFrameBasisDot b v deg p.1) q
              (fun p => paperActualSelectedPureCurveDot X Y p.1.δ p.1.η p.2) (Ioo (-ε) ε) := by
  dsimp only
  intro q hq b S hdown hTail hFrame
  obtain ⟨ρ,C,hρ,hρ₁,hC,hFrames,ε,hε,hε₁,_,hPure⟩ :=
    paperActualSymmetricCurves_uniformSelectedHalfAndPureData_dot X Y hX hY hX₀ hY₀ q hq b S hdown hTail hFrame
  exact ⟨ρ,C,hρ,hρ₁,hC,hFrames,ε,hε,hε₁,hPure⟩

#print axioms paperMatrixAdjoint_square_apply_dot
#print axioms paperActualSymmetricCurves_uniformSelectedHalfAndPureData_dot
#print axioms paperActualSymmetricCurves_uniformSelectedPureData_dot
end Flandrin.Graph
