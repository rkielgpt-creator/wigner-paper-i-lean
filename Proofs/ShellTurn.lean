module
public import HermiteShellSpace
public import HermiteCross
public import Rotation
public import ShellKernel

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Finset Set
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
theorem gamma_scale {d:ℕ} (c:ℂ) (z:Fin d→ℂ) (α:Fin d→ℕ) :
 gammaCoeff (fun i=>c*z i) α=c^(∑i,α i)*gammaCoeff z α := by
  unfold gammaCoeff
  simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  ring
theorem physicalHermite_turn {d:ℕ} (α:Fin d→ℕ) :
 quarterTurn d (physicalHermite α)=I^(∑i,α i) • physicalHermite α := by
  let U:=quarterTurn d
  let f:=physicalHermite α
  let c:=I^(∑i,α i)
  have hd:Dense (Submodule.span ℂ (range (@packetLp d)):Set (PhysicalH d)):=by
    rw [←Finsupp.range_linearCombination];exact packetLp_dense d
  have he:innerSL ℂ (U f)=innerSL ℂ (c • f) := by
    apply ContinuousLinearMap.ext_on hd
    rintro _ ⟨z,rfl⟩
    let w:Fin d→ℂ:=fun i=>(-I)*z i
    have hw:turnParam w=z := by funext i;simp [turnParam,w,←mul_assoc,Complex.I_mul_I]
    have hprev:U (packetLp w)=packetLp z := by change quarterTurn d (packetLp w)=_;rw [quarterTurn_packet,hw]
    change ⟪U f,packetLp z⟫=⟪c • f,packetLp z⟫
    rw [←hprev,U.inner_map_map]
    rw [hprev,inner_smul_left,←inner_conj_symm f (packetLp w),←inner_conj_symm f (packetLp z)]
    simp only [f,coherent_inner_hermite,conj_mul,map_mul,starRingEnd_self_apply,Complex.conj_ofReal]
    rw [gamma_scale]
    simp [c,Complex.conj_I,pow_mul, mul_assoc,mul_comm,mul_left_comm]
  apply ext_inner_right ℂ
  intro g;exact DFunLike.congr_fun he g
theorem physical_shell_turn {d k:ℕ} (c:(Fin d→ℕ)→ℂ) :
 quarterTurn d (hermiteSuperposition (degreeShell d k) c) =
 I^k • hermiteSuperposition (degreeShell d k) c := by
  simp only [hermiteSuperposition,map_sum,map_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl;intro α hα
  have hs:∑i,α i=k := (Finset.mem_piAntidiag.mp hα).1
  rw [physicalHermite_turn,hs,smul_comm]
#print axioms physicalHermite_turn
#print axioms physical_shell_turn
end
end Flandrin