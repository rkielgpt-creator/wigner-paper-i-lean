module
public import ActualGain
public import FiniteWeyl

@[expose] public section
namespace Flandrin
open Real Complex MeasureTheory Set
open scoped ComplexInnerProductSpace
noncomputable section
theorem actualTest_even {d :ℕ}(j:ℕ)(B:ℝ)(ϵ:(Fin d→ℕ)→ℝ)(x:PhaseX d):
 actualTest (4*j+2) B ϵ (-x)=actualTest (4*j+2) B ϵ x :=by
  have en:roundEnergy (-x)=roundEnergy x:=by unfold roundEnergy quadraticWindow;apply Finset.sum_congr rfl;intro i _;simp
  have zz:phaseZ (-x)=fun i=>(-1:ℂ)*phaseZ x i:=by funext i;simp [phaseZ,classicalParam,qCoord,pCoord];ring
  have ev:(-1:ℂ)^(4*j+2)=1 :=by rw [pow_add,pow_mul];norm_num
  rw [actualTest_eq,actualTest_eq,en,zz,signed_homogeneous,ev,one_mul]
/-- For finite compact almost-round masks the high positive integral is a
literal Rayleigh quotient of a bounded self-adjoint Weyl operator, with the raw
cross-Wigner formula on all L² pairs (no assumption of global cross-Wigner L¹). -/
theorem compact_large_operator {d:ℕ}(E:Set (PhaseX d))(hc:IsCompact E)(G:PhysicalH d)(hG:‖G‖=1)(m:ℝ)
 (H:m<∫x in E,(wignerPhase G G x).re ∂phaseVolume d):
 ∃L:PhysicalH d→L[ℂ]PhysicalH d,IsSelfAdjoint L ∧ m<‖L‖ ∧ m<(⟪G,L G⟫:ℂ).re ∧
 ∀F H:PhysicalH d,(∫x in E,wignerPhase F H x ∂phaseVolume d)=⟪H,L F⟫ :=by
  let μ:Measure (PhaseX d):=(phaseVolume d).restrict E
  letI : IsFiniteMeasureOnCompacts (phaseVolume d):=by unfold phaseVolume;infer_instance
  letI : IsFiniteMeasure ((phaseVolume d).restrict E):=⟨by simpa using hc.measure_lt_top (μ:=phaseVolume d)⟩
  obtain ⟨L,hL,h⟩:=finite_physical_cut_operator E
  have hreal:(∫x in E,(wignerPhase G G x).re ∂phaseVolume d)=(∫x in E,wignerPhase G G x ∂phaseVolume d).re:=integral_re (phase_L1 μ G G)
  rw [hreal,h] at H
  have hb:(⟪G,L G⟫:ℂ).re≤‖L‖ :=by
    apply (Complex.re_le_norm _).trans
    apply (norm_inner_le_norm G (L G)).trans
    rw [hG,one_mul]
    simpa [hG] using L.le_opNorm G
  exact ⟨L,hL,H.trans_le hb,H,h⟩
#print axioms actualTest_even
#print axioms compact_large_operator
end
end Flandrin