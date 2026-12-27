module

public import WignerPaperISteinStreetActualTwoAxisUniformJetSampleRankDot
public import WignerSupplementActualIntrinsicSelectedPureWordCoordinateDot
public import WignerSupplementActualIntrinsicUniformHalfAndPureFieldsDot
public import WignerSupplementActualIntrinsicTwoAxisSampleLoopDerivativeDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Set Filter Finset Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet
open scoped Topology ContDiff BigOperators Ring

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

/-- The actual intrinsic same-frame pure X/Y² fields provide the
genuine uniform sampled orbit rank and actual sample-loop tangents.
The original finite word degree is fixed by the already selected S,
BEFORE choosing the common field collar and any small real mesh.
The same half and pure data, including forward and inverse adjoint,
are retained for the actual positive physical word and fine speed.
The conclusion holds for EVERY sufficiently small mesh, so the
future word collar may impose an additional positive cap without
reselecting the original generator family or the adapted frame.

All rank inputs are derived from actual analytic curves, their
genuine intrinsic Lie algebra, exact pure coefficients and normalized
adjoint recurrence. Only the already constructed graded finite-frame
data are inputs. No matrix embedding, compact-limit group, ambient
full rank, assumption of analytic word rank, or scalar norm bound. -/
theorem intrinsicActualHalfAndPure_uniformSampledRank_dot {m : ℕ}
    (X Y : ℝ→G) (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y) :
    letI : LieRing E := intrinsicChartLieRingDot C
    letI : LieAlgebra ℝ E := intrinsicChartLieAlgebraDot C
    let W := ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y)
    let U := fun n=>W n 0
    let V := fun n=>W 0 n
    let P := paperGeneratedPureLieDot U V
    ∀ q : E→ₗ[ℝ]P,(∀ z : P,q (z:E)=z)→
      ∀ b : Module.Basis (Fin m) ℝ P,∀ S : Finset PureBigradedBracketWordDot,
        let v := fun k : S=>paperGeneratedPureWordDot U V k
        let deg := fun k : S=>pureWordDegreeDot k
        let N := ∑ k ∈ S, ((pureWordDegreeDot k).1+(pureWordDegreeDot k).2)
        (∀ i j,weightedDownspanDot ℝ (paperGeneratedPureWordDot U V) pureWordDegreeDot i j =
          weightedDownspanDot ℝ v deg i j) →
        gradedUniformFrameTailBoundDot b v deg →
        ∀ ρ B : ℝ,ρ≤1→0≤B →
        let F := PaperAdmissibleScaledFrameDot b v deg ρ B
        let Fam := F×Bool×Bool
        let bP := fun p : Fam=>paperAdmissibleFrameBasisDot b v deg p.1
        let Z := fun p : Fam=>intrinsicSelectedHalfOrPureCurveDot X Y p.1.δ p.1.η p.2.1 p.2.2
        let Left := fun p=>intrinsicActualBasisLeftBodyDot C (bP p) q (Z p)
        let Rad := fun p=>intrinsicActualBasisRadialBodyDot C (bP p) q (Z p)
        let Inv := fun p=>intrinsicActualBasisInverseAdjointDot C P.toSubmodule (bP p) q (Z p)
        let Fwd := fun p=>intrinsicActualBasisForwardAdjointDot C P.toSubmodule (bP p) q (Z p)
        let a := fun (f : F) axis=>Inv (f,false,axis)
        let l := fun (f : F) axis=>Rad (f,false,axis)
        ∃ r : ℝ,0<r ∧
          (∀ p,IntrinsicGeneratedCurveDataDot C P.toSubmodule (Z p)) ∧
          (∀ p t,t∈Ioo (-r) r→IntrinsicActualLocalCurvePointDot C P.toSubmodule (Z p) t) ∧
          IntrinsicUniformAnalyticFieldDot Left r ∧ IntrinsicUniformAnalyticFieldDot Rad r ∧
          IntrinsicUniformAnalyticFieldDot Inv r ∧ IntrinsicUniformAnalyticFieldDot Fwd r ∧
          (∀ p,FormalRadialAdjointDot
            (forgetContinuousBracketDot (paperNormalizedBracketCLMDot (paperBasisAdOperatorDot (bP p))))
            (ordinaryTaylorCoeffDot (Rad p))
            (fun n=>(ordinaryTaylorCoeffDot (Inv p) n).toLinearMap)) ∧
          ∃ h₀ : ℝ,0<h₀ ∧ h₀≤1 ∧ h₀*((N+1:ℕ):ℝ)≤r/2 ∧
            ∀ h : ℝ,0<h→h≤h₀→∃ c : ℝ,0<c ∧
              (∀ f : F,c≤sampledOrbitGramDetDot
                (actualAxisSampleArrayDot (N:=N) (a f) (l f) h)) ∧
              ∀ (f : F) (k : PureAxisColumnDot m N),
                let z := fun axis=>Z (f,false,axis)
                let A := actualAxisSampleArrayDot (N:=N) (a f) (l f) h
                HasDerivAt (fun u : ℝ=>C.chart (intrinsicSampledTwoAxisColumnLoopDot z h k u))
                  (intrinsicBasisAmbientEmbeddingDot P.toSubmodule (bP (f,false,true))
                    (sampledOrbitColumnDot A k)) 0 ∧
                HasDerivAt (fun u : ℝ=>intrinsicBasisAmbientCoordinateDot (bP (f,false,true)) q
                  (C.chart (intrinsicSampledTwoAxisColumnLoopDot z h k u)))
                  (sampledOrbitColumnDot A k) 0 := by
  let : LieRing E := intrinsicChartLieRingDot C
  let : LieAlgebra ℝ E := intrinsicChartLieAlgebraDot C
  dsimp only
  intro q hq b S hDown hTail ρ B hρ hB
  let W := ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y)
  let U := fun n=>W n 0
  let V := fun n=>W 0 n
  let P := paperGeneratedPureLieDot U V
  let v := fun k : S=>paperGeneratedPureWordDot U V k
  let deg := fun k : S=>pureWordDegreeDot k
  let N := ∑ k ∈ S, ((pureWordDegreeDot k).1+(pureWordDegreeDot k).2)
  let F := PaperAdmissibleScaledFrameDot b v deg ρ B
  let Fam := F×Bool×Bool
  let bF := fun f : F=>paperAdmissibleFrameBasisDot b v deg f
  let bP := fun p : Fam=>bF p.1
  let Z := fun p : Fam=>intrinsicSelectedHalfOrPureCurveDot X Y p.1.δ p.1.η p.2.1 p.2.2
  let Left := fun p=>intrinsicActualBasisLeftBodyDot C (bP p) q (Z p)
  let Rad := fun p=>intrinsicActualBasisRadialBodyDot C (bP p) q (Z p)
  let Inv := fun p=>intrinsicActualBasisInverseAdjointDot C P.toSubmodule (bP p) q (Z p)
  let Fwd := fun p=>intrinsicActualBasisForwardAdjointDot C P.toSubmodule (bP p) q (Z p)
  let a := fun (f : F) axis=>Inv (f,false,axis)
  let l := fun (f : F) axis=>Rad (f,false,axis)
  let J := fun f : F=>paperNormalizedBracketCLMDot (paperBasisAdOperatorDot (bF f))
  obtain ⟨r,hr,hData,hLocal,hLeft,hRad,hInv,hFwd,hFormal⟩ :=
    intrinsicActualHalfAndPure_uniformFields_dot C X Y hX hY q hq b S hDown hTail ρ B hρ hB
  have hDegree (k : S) : (pureWordDegreeDot k.1).1+(pureWordDegreeDot k.1).2≤N :=
    Finset.single_le_sum (fun j _=>Nat.zero_le ((pureWordDegreeDot j).1+(pureWordDegreeDot j).2)) k.2
  have hSel (f : F) (j : Fin m) : ∃ k : S,
      pureWordEvalDot (forgetContinuousBracketDot (J f))
        (ordinaryTaylorCoeffDot (l f true)) (ordinaryTaylorCoeffDot (l f false))
        k.1 = (Pi.single j (1:ℝ) : Fin m→ℝ) := by
    refine ⟨f.pick j,?_⟩
    exact intrinsicActualSelectedPureWord_coordinate_dot C X Y hX hY q hq b S ρ B f j
  have hAs (p : F×Bool) (t : ℝ) (ht : t∈Ioo (-r) r) :
      ContDiffAt ℝ ∞ (a p.1 p.2) t :=
    (hInv.analytic (p.1,false,p.2) t ht).contDiffAt
  have hLs (p : F×Bool) (t : ℝ) (ht : t∈Ioo (-r) r) :
      ContDiffAt ℝ ∞ (l p.1 p.2) t :=
    (hRad.analytic (p.1,false,p.2) t ht).contDiffAt
  have hAb : paperUniformDerivativeBoundDot (fun p : F×Bool=>a p.1 p.2) (Ioo (-r) r) := by
    intro n
    obtain ⟨M,hM,hM'⟩ := hInv.jets n
    exact ⟨M,hM,fun p t ht=>hM' (p.1,false,p.2) t ht⟩
  have hLb : paperUniformDerivativeBoundDot (fun p : F×Bool=>l p.1 p.2) (Ioo (-r) r) := by
    intro n
    obtain ⟨M,hM,hM'⟩ := hRad.jets n
    exact ⟨M,hM,fun p t ht=>hM' (p.1,false,p.2) t ht⟩
  obtain ⟨h₀,hh₀,hh₁,hhR,hGood⟩ :=
    twoAxisActualUniformJetSampledRank_forAllSmallSteps_dot a l
      (fun f=>forgetContinuousBracketDot (J f)) J (fun _ _ _=>rfl)
      (fun f x y=>paperActualNormalizedBracket_commutator_dot (bF f) x y)
      (fun f axis=>hFormal (f,false,axis)) (fun k : S=>k.1)
      hDegree hSel r hr hAs hLs hAb hLb
  refine ⟨r,hr,hData,hLocal,hLeft,hRad,hInv,hFwd,hFormal,h₀,hh₀,hh₁,hhR,?_⟩
  intro h hh hle
  obtain ⟨c,hc,hRank⟩ := hGood h hh hle
  refine ⟨c,hc,hRank,?_⟩
  intro f k
  have hhr : h*((N+1:ℕ):ℝ)≤r/2 :=
    (mul_le_mul_of_nonneg_right hle (by positivity : 0≤((N+1:ℕ):ℝ))).trans hhR
  exact intrinsicActualSampledTwoAxisColumnLoop_hasDerivAt_dot C P.toSubmodule (bF f) q hq
    (fun axis=>Z (f,false,axis)) r hr (fun axis=>(hData (f,false,axis)).actual)
    (fun axis t ht=>(hLocal (f,false,axis) t ht).conjInv)
    (fun axis t ht=>(hLocal (f,false,axis) t ht).inverse)
    (fun axis t ht=>(hLocal (f,false,axis) t ht).left)
    (fun axis t ht=>(hLocal (f,false,axis) t ht).leftIncrement) h hh hhr k

#print axioms intrinsicActualHalfAndPure_uniformSampledRank_dot

end Wigner.Supplement51.Parametric
