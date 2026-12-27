module
public import WignerSupplementCoherentParametricTorusDot
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
/-! Supplement (5.4): actual joint smoothness of the normalized
phase coherent kernel and continuous angular substitution. The
double-torus integral is carried to finite-dimensional packet
coordinates by its continuous map; ordinary parametric integral
C² applies on that compact image. -/
open Complex MeasureTheory Matrix Filter
open scoped Matrix.Norms.Elementwise Matrix BigOperators Topology ComplexConjugate ComplexInnerProductSpace

noncomputable section
namespace Wigner.SupplementPV
open Flandrin

abbrev PacketPairDot (d:ℕ) := (Fin d→ℂ)×(Fin d→ℂ)

theorem complex_conj_real_contDiff_dot : ContDiff ℝ 2 (conj:ℂ→ℂ) :=
  Complex.conjCLE.contDiff

theorem rawCoherentLinear_joint_smooth_dot (d:ℕ) (i:IndexP d) :
    ContDiff ℝ 2 (fun z:PacketPairDot d=>
      rawPacketLinearDot (coherentParamDot z.1) (coherentParamDot z.2) i) := by
  cases i <;> simp only [rawPacketLinearDot, Sum.elim_inl, Sum.elim_inr, coherentParamDot,
    show ∀ t:ℂ, conj t = Complex.conjCLE t from fun _ => rfl] <;> fun_prop













theorem rawCoherentCross_joint_smooth_dot (d:ℕ) :
    ContDiff ℝ 2 (fun z:PacketPairDot d=>rawPacketCrossDot
      (coherentParamDot z.1) (coherentParamDot z.2)) := by
  unfold rawPacketCrossDot coherentParamDot
  simp_rw [show ∀ t:ℂ, conj t = Complex.conjCLE t from fun _ => rfl]
  fun_prop






theorem coherentExponent_joint_contDiffOn_dot {d:ℕ} (P Q:Matrix (IndexP d) (IndexP d) ℝ)
    (u:Set XYDot)
    (hR:ContDiffOn ℝ 2 (fun p:XYDot=>gaussianResolventDot (coherentPhaseXYDot P Q p)) u) :
    ContDiffOn ℝ 2 (fun z:XYDot×PacketPairDot d=>
      coherentQuadraticExponentDot (coherentPhaseXYDot P Q z.1) z.2.1 z.2.2) (u×ˢ Set.univ) := by
  let R:=fun p:XYDot=>gaussianResolventDot (coherentPhaseXYDot P Q p)
  have hR' : ContDiffOn ℝ 2 (fun z:XYDot×PacketPairDot d=>R z.1) (u×ˢ Set.univ) :=
    hR.comp contDiffOn_fst (fun z hz=>hz.1)
  have hentry (i j:IndexP d) : ContDiffOn ℝ 2
      (fun z:XYDot×PacketPairDot d=>R z.1 i j) (u×ˢ Set.univ) :=
    contDiffOn_pi.mp (contDiffOn_pi.mp hR' i) j


  let c:=fun z:XYDot×PacketPairDot d=>rawPacketLinearDot (coherentParamDot z.2.1) (coherentParamDot z.2.2)
  have hc (i:IndexP d) : ContDiffOn ℝ 2 (fun z:XYDot×PacketPairDot d=>c z i) (u×ˢ Set.univ) :=
    ((rawCoherentLinear_joint_smooth_dot d i).comp contDiff_snd).contDiffOn
  have hcross : ContDiffOn ℝ 2 (fun z:XYDot×PacketPairDot d=>rawPacketCrossDot
      (coherentParamDot z.2.1) (coherentParamDot z.2.2)) (u×ˢ Set.univ) :=
    ((rawCoherentCross_joint_smooth_dot d).comp contDiff_snd).contDiffOn
  unfold coherentQuadraticExponentDot
  change ContDiffOn ℝ 2 (fun z:XYDot×PacketPairDot d=>rawPacketCrossDot
      (coherentParamDot z.2.1) (coherentParamDot z.2.2)+(c z⬝ᵥ(R z.1*ᵥc z))/4) (u×ˢ Set.univ)
  apply hcross.add
  apply ContDiffOn.div_const
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  exact (hc i).mul ((hentry i j).mul (hc j))

theorem normalizedCayley_joint_contDiffOn_dot {d:ℕ} (P Q:Matrix (IndexP d) (IndexP d) ℝ)
    (hP:P.IsHermitian) (hQ:Q.IsHermitian) (u:Set XYDot)
    (hc:ContDiffOn ℝ 2 (fun p:XYDot=>normalizedCayleyVacuumDot (Matrix.J (Fin d) ℝ)
        (coherentPhaseXYDot P Q p)) u)
    (hR:ContDiffOn ℝ 2 (fun p:XYDot=>gaussianResolventDot (coherentPhaseXYDot P Q p)) u):
    ContDiffOn ℝ 2 (fun z:XYDot×PacketPairDot d=>normalizedCayleyWeylDot
      (Matrix.J (Fin d) ℝ) (coherentPhaseXYDot P Q z.1) z.2.1 z.2.2) (u×ˢ Set.univ) := by
  simp_rw [normalizedCayleyWeyl_kernel_dot _ _ (coherentPhaseXY_hermitian_dot P Q hP hQ _)]
  apply ContDiffOn.mul _ (coherentExponent_joint_contDiffOn_dot P Q u hR).cexp
  exact hc.comp contDiffOn_fst (fun z hz=>hz.1)


/-- Compose any smooth finite-dimensional kernel with the continuous
torus packet-parameter map; all partial derivatives remain jointly
continuous. -/
theorem smoothTorus_of_joint_dot {d:ℕ} {u:Set XYDot} (hu:IsOpen u)
    (K:XYDot→PacketPairDot d→ℂ)
    (hK:ContDiffOn ℝ 2 (Function.uncurry K) (u×ˢ Set.univ))
    (g:CoherentTorusPairDot d→PacketPairDot d) (hg:Continuous g) :
    SmoothTorusFamilyDot (fun x t=>K x (g t)) u := by
  let G:=fun z:XYDot×CoherentTorusPairDot d=>(z.1,g z.2)
  have hG : Continuous G:=continuous_fst.prodMk (hg.comp continuous_snd)
  have hmap : Set.MapsTo G (u×ˢ Set.univ) (u×ˢ Set.univ) :=
    fun z hz=>⟨hz.1,Set.mem_univ _⟩
  have hD := hK.fderiv_left hu (n:=1)
  have hDX : ContDiffOn ℝ 1 (fun z:XYDot×PacketPairDot d=>
      coherentPartialDot axisXDot (fun x=>K x z.2) z.1) (u×ˢ Set.univ) :=
      (ContinuousLinearMap.apply ℝ ℂ axisXDot).contDiff.contDiffOn.comp hD (Set.mapsTo_univ _ _)
  let Kx := fun (x:XYDot) (y:PacketPairDot d) => coherentPartialDot axisXDot (fun t=>K t y) x
  have hx : ContDiffOn ℝ (0+1) (Function.uncurry Kx) (u×ˢ Set.univ) := by rw [zero_add]; exact hDX
  have hD2 := hx.fderiv_left hu (n:=0)
  refine ⟨hu,?_,hK.continuousOn.comp hG.continuousOn hmap,
    hD.continuousOn.comp hG.continuousOn hmap,hD2.continuousOn.comp hG.continuousOn hmap⟩
  intro p hp t
  apply (hK.comp (show ContDiffOn ℝ 2 (fun x:XYDot=>(x,g t)) u by fun_prop)
    (fun x hx=>⟨hx,Set.mem_univ _⟩) p hp).contDiffAt
  exact hu.mem_nhds hp

/-- Smooth integral on a compact topological angle space, by its
continuous image in the finite packet-coordinate space. This uses
Mathlib's actual parametric integral theorem rather than assuming
smoothness of scalar matrix entries. -/
theorem compact_image_paramIntegral_C2_dot {A H0:Type*} [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup H0] [NormedSpace ℝ H0]
    [MeasurableSpace H0] [BorelSpace H0] [SecondCountableTopology H0]
    (μ:Measure A) [IsFiniteMeasure μ] (g:A→H0) (hg:Continuous g)
    (K:XYDot→H0→ℂ) {u:Set XYDot} (hu:IsOpen u)
    (hK:ContDiffOn ℝ 2 (Function.uncurry K) (u×ˢ Set.univ)) :
    ContDiffOn ℝ 2 (fun x=>∫ t,K x (g t) ∂μ) u := by
  let ν:=Measure.map g μ
  let S:=Set.range g
  have hS:IsCompact S:=isCompact_range hg
  have hSm:MeasurableSet S:=hS.measurableSet
  have hfull : ν Sᶜ=0 := by
    rw [show ν=Measure.map g μ by rfl,Measure.map_apply hg.measurable hSm.compl]
    simp [S]
  have hν : ν.restrict S=ν := Measure.restrict_eq_self_of_ae_mem
    (by rw [ae_iff]; exact hfull)
  have hfin : ν S≠⊤ := measure_ne_top _ _
  have h := (hK.mono (Set.prod_mono_right (Set.subset_univ S))).parametric_integral
    hu hS (Set.Subset.rfl) hfin
  apply h.congr
  intro x hx
  rw [hν]
  symm
  apply integral_map hg.measurable.aemeasurable
  have hc : Continuous (K x) := by
    rw [←continuousOn_univ]
    exact hK.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t _=>⟨hx,Set.mem_univ _⟩)
  exact hc.aestronglyMeasurable

#print axioms coherentExponent_joint_contDiffOn_dot
#print axioms normalizedCayley_joint_contDiffOn_dot
#print axioms smoothTorus_of_joint_dot
#print axioms compact_image_paramIntegral_C2_dot

end Wigner.SupplementPV
