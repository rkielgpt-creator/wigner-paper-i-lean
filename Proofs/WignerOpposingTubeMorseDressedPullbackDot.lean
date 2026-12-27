module
public import WignerOpposingTubeHighDressedAmplitudeDot
public import WignerOpposingTubeMorseCompactExtensionDot
@[expose] public section

/-! Exact physical inverse-Morse chart pullback of the actual normalized
Gaussian amplitude, with the one reciprocal Jacobian included in the
smooth mask. Parameters remain joint (including all fixed scales), so
all derivative constants are fixed by the common compact inverse chart,
not by q or angular degree. The global zero extension agrees locally
with this formula in the actual open chart image. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set Filter
open scoped ContDiff Topology

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def tubeMorsePulledMask (v:E×ℝ→ℝ) (G:E×ℝ→E×ℝ)
    (M:E×ℝ→ℂ) (y:E×ℝ):ℂ:=
  (tubeChartJacobian v (G y))⁻¹ • M (G y)

theorem tube_morse_pulled_mask_smooth
    {U R:Set (E×ℝ)} (hU:IsOpen U)
    {v:E×ℝ→ℝ} (hv:ContDiffOn ℝ ∞ v U)
    (hJ:∀x∈U,0<tubeChartJacobian v x)
    {G:E×ℝ→E×ℝ} (hG:ContDiffOn ℝ ∞ G R) (hMap:MapsTo G R U)
    {M:E×ℝ→ℂ} (hM:ContDiffOn ℝ ∞ M U):
    ContDiffOn ℝ ∞ (tubeMorsePulledMask v G M) R := by
  have hReal:ContDiffOn ℝ ∞ (fun y=>tubeChartJacobian v (G y)) R:=
    (tubeChartJacobian_smooth hU hv).comp hG hMap
  have hInv:ContDiffOn ℝ ∞ (fun y=>(tubeChartJacobian v (G y))⁻¹) R:=
    hReal.fun_inv (fun y hy=>(hJ _ (hMap hy)).ne')
  exact hInv.fun_smul (hM.comp hG hMap)

/-- Actual compact extension identity forces the reciprocal-Jacobian
formula on the open inverse-chart image. Neither a second Jacobian
nor an absolute value of the original scalar is introduced. -/
theorem tube_morse_actual_dressed_eqOn
    (e:ℝ) (j:ℕ) (q:ℝ) (χ:ℝ→ℂ)
    (P:E×ℝ→HighResidualPoint) (Z:E×ℝ→TubeMixData) (M:E×ℝ→ℂ)
    (X Y:E×ℝ→Fin 4→ℝ) (v:E×ℝ→ℝ)
    {U R:Set (E×ℝ)} (hJ:∀x∈U,0<tubeChartJacobian v x)
    (G:E×ℝ→E×ℝ) (hMap:MapsTo G R U)
    (hRight:∀y∈R,tubeTriangular v (G y)=y)
    (H:E×ℝ→ℂ)
    (hId:∀x∈U,H (tubeTriangular v x)*(tubeChartJacobian v x:ℂ)=
      highDressedAmplitude e j q χ P Z M X Y x):
    EqOn H (highDressedAmplitude e j q χ (P∘G) (Z∘G)
      (tubeMorsePulledMask v G M) (X∘G) (Y∘G)) R := by
  intro y hy
  have hJ0:(tubeChartJacobian v (G y):ℂ)≠0:=
    Complex.ofReal_ne_zero.mpr (hJ _ (hMap hy)).ne'
  have h:=hId (G y) (hMap hy)
  rw [hRight y hy] at h
  calc
    _ = highDressedAmplitude e j q χ P Z M X Y (G y)/
      (tubeChartJacobian v (G y):ℂ):=(eq_div_iff hJ0).mpr h
    _ = _ :=by
      unfold highDressedAmplitude highDressedScalar tubeMorsePulledMask
      simp only [Function.comp_apply,Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv]
      ring

theorem tube_morse_actual_dressed_iterated_eq
    (e:ℝ) (j n:ℕ) (q:ℝ) (χ:ℝ→ℂ)
    (P:E×ℝ→HighResidualPoint) (Z:E×ℝ→TubeMixData) (M:E×ℝ→ℂ)
    (X Y:E×ℝ→Fin 4→ℝ) (v:E×ℝ→ℝ)
    {U R:Set (E×ℝ)} (hR:IsOpen R) (hJ:∀x∈U,0<tubeChartJacobian v x)
    (G:E×ℝ→E×ℝ) (hMap:MapsTo G R U)
    (hRight:∀y∈R,tubeTriangular v (G y)=y)
    (H:E×ℝ→ℂ)
    (hId:∀x∈U,H (tubeTriangular v x)*(tubeChartJacobian v x:ℂ)=
      highDressedAmplitude e j q χ P Z M X Y x)
    {y:E×ℝ} (hy:y∈R):
    iteratedFDeriv ℝ n H y=
      iteratedFDeriv ℝ n (highDressedAmplitude e j q χ (P∘G) (Z∘G)
      (tubeMorsePulledMask v G M) (X∘G) (Y∘G)) y:=by
  have he:=tube_morse_actual_dressed_eqOn e j q χ P Z M X Y v hJ G hMap hRight H hId
  have hEv:H=ᶠ[𝓝 y] highDressedAmplitude e j q χ (P∘G) (Z∘G)
      (tubeMorsePulledMask v G M) (X∘G) (Y∘G):=by
    filter_upwards [hR.mem_nhds hy] with z hz
    exact he hz
  exact (Filter.EventuallyEq.iteratedFDeriv ℝ hEv n).eq_of_nhds

/-- The actual compact high inverse-chart Gaussian derivative loss
remains q^n at the ORIGINAL angle and energy. Inverse chart and
reciprocal Jacobian are smooth on the common joint open image;
the constants depend on its compact support, not on q. -/
theorem tube_high_morse_pullback_joint_jets (e:ℝ) (j n:ℕ)
    {U R K':Set (E×ℝ)} (hU:IsOpen U) (hR:IsOpen R)
    (hK:IsCompact K') (hKR:K'⊆R)
    {v:E×ℝ→ℝ} (hv:ContDiffOn ℝ ∞ v U)
    (hJ:∀x∈U,0<tubeChartJacobian v x)
    {G:E×ℝ→E×ℝ} (hG:ContDiffOn ℝ ∞ G R) (hMap:MapsTo G R U)
    (hRight:∀y∈R,tubeTriangular v (G y)=y)
    {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    {P:E×ℝ→HighResidualPoint} (hP:ContDiffOn ℝ ∞ P U)
    (hPS:MapsTo P U (tubeHighScalarDomain e))
    (hPR:MapsTo P U (highResidualDomain (shearB e)))
    {Z:E×ℝ→TubeMixData} (hZ:ContDiffOn ℝ ∞ Z U)
    (hZD:MapsTo Z U tubeMixedDomain)
    {M:E×ℝ→ℂ} (hM:ContDiffOn ℝ ∞ M U)
    {X Y:E×ℝ→Fin 4→ℝ}
    (hX:∀i,ContDiffOn ℝ ∞ (fun x=>X x i) U)
    (hY:∀i,ContDiffOn ℝ ∞ (fun x=>Y x i) U):
    ∃ C c:ℝ,0<C ∧0<c ∧∀ {R₀ q z t:ℝ} {y:E×ℝ} (H:E×ℝ→ℂ),
      (∀x∈U,H (tubeTriangular v x)*(tubeChartJacobian v x:ℂ)=
        highDressedAmplitude e j q χ P Z M X Y x) →
      y∈K'→1≤R₀→1≤q→0<z→z≤2→
      |t-center (shearB e) (q*z)|≤1/(16*shearB e) →
      P (G y)=(((1/R₀)/q,(1/R₀)*q),((1/q,gamma (shearB e) (q*z) t),z)) →
      ‖iteratedFDeriv ℝ n H y‖≤
        C*q^n*Real.exp (-c*highEnergy q (X (G y)) (Y (G y))):=by
  have hM':ContDiffOn ℝ ∞ (tubeMorsePulledMask v G M) R:=
    tube_morse_pulled_mask_smooth hU hv hJ hG hMap hM
  obtain ⟨C,c,hC,hc,hB⟩:=high_dressed_amplitude_jets e j hK hR hKR hχ
    (hP.comp hG hMap) (hPS.comp hMap) (hPR.comp hMap)
    (hZ.comp hG hMap) (hZD.comp hMap) hM'
    (fun i=>(hX i).comp hG hMap) (fun i=>(hY i).comp hG hMap) n
  refine ⟨C,c,hC,hc,?_⟩
  intro R₀ q z t y H hId hy hR0 hq hz hz2 ht hp
  rw [tube_morse_actual_dressed_iterated_eq e j n q χ P Z M X Y v hR hJ G hMap hRight H hId (hKR hy)]
  exact hB hy hR0 hq hz hz2 ht hp

/-- For q=1 in the actual intermediate chart, the same one-Jacobian
pullback has bounded fixed derivatives on the joint compact support.
No artificial angular Gaussian width p>1 is imposed. -/
theorem tube_intermediate_morse_pullback_joint_jets (e:ℝ) (j n:ℕ)
    {U R K':Set (E×ℝ)} (hU:IsOpen U) (hR:IsOpen R)
    (hK:IsCompact K') (hKR:K'⊆R)
    {v:E×ℝ→ℝ} (hv:ContDiffOn ℝ ∞ v U)
    (hJ:∀x∈U,0<tubeChartJacobian v x)
    {G:E×ℝ→E×ℝ} (hG:ContDiffOn ℝ ∞ G R) (hMap:MapsTo G R U)
    (hRight:∀y∈R,tubeTriangular v (G y)=y)
    {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    {P:E×ℝ→HighResidualPoint} (hP:ContDiffOn ℝ ∞ P U)
    (hPS:MapsTo P U (tubeHighScalarDomain e))
    (hPR:MapsTo P U (highResidualDomain (shearB e)))
    {Z:E×ℝ→TubeMixData} (hZ:ContDiffOn ℝ ∞ Z U)
    (hZD:MapsTo Z U tubeMixedDomain)
    {M:E×ℝ→ℂ} (hM:ContDiffOn ℝ ∞ M U)
    {X Y:E×ℝ→Fin 4→ℝ}
    (hX:∀i,ContDiffOn ℝ ∞ (fun x=>X x i) U)
    (hY:∀i,ContDiffOn ℝ ∞ (fun x=>Y x i) U):
    ∃ C:ℝ,0<C ∧∀ (H:E×ℝ→ℂ),
      (∀x∈U,H (tubeTriangular v x)*(tubeChartJacobian v x:ℂ)=
        highDressedAmplitude e j 1 χ P Z M X Y x) →
      ∀y∈K',‖iteratedFDeriv ℝ n H y‖≤C:=by
  have hb:0<shearB e:=by unfold shearB;positivity
  have hM':ContDiffOn ℝ ∞ (tubeMorsePulledMask v G M) R:=
    tube_morse_pulled_mask_smooth hU hv hJ hG hMap hM
  have hS:=highDressedScalar_smooth e j hχ (hP.comp hG hMap)
    (hPS.comp hMap) (hPR.comp hMap) (hZ.comp hG hMap) (hZD.comp hMap) hM'
  have hE:=high_joint_exp_smooth hb 1 (hP.comp hG hMap) (hPR.comp hMap)
    (fun i=>(hX i).comp hG hMap) (fun i=>(hY i).comp hG hMap)
  obtain ⟨C,hC,hB⟩:=tube_compact_scalar_jets hR hK hKR (hS.mul hE) n
  refine ⟨C,hC,?_⟩
  intro H hId y hy
  rw [tube_morse_actual_dressed_iterated_eq e j n 1 χ P Z M X Y v hR hJ G hMap hRight H hId (hKR hy)]
  exact hB y hy

#print axioms tube_morse_pulled_mask_smooth
#print axioms tube_morse_actual_dressed_eqOn
#print axioms tube_morse_actual_dressed_iterated_eq
#print axioms tube_high_morse_pullback_joint_jets
#print axioms tube_intermediate_morse_pullback_joint_jets
end Wigner.Opposing.Tube
