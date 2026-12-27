module
public import ShellKernel
public import HermiteShellSpace
public import HermiteCross
public import Forms

@[expose] public section
namespace Flandrin
open Finset Real Complex MeasureTheory Filter
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
theorem gamma_shell {d k:ℕ} {α:Fin d→ℕ} (h:α∈degreeShell d k) (z:Fin d→ℂ) :
 gammaCoeff z α=(Real.sqrt ((2:ℝ)^k/(k.factorial:ℝ)):ℂ)*shellMon α z := by
  have hs: ∑i,α i=k := (Finset.mem_piAntidiag.mp h).1
  have hfac : (∏i,((α i).factorial:ℝ))*(Nat.multinomial univ α:ℝ)=(k.factorial:ℝ) := by
    exact_mod_cast (Nat.multinomial_spec univ α).trans (congrArg Nat.factorial hs)
  have hp:0<(∏i,((α i).factorial:ℝ)):=Finset.prod_pos (fun i _=>by positivity)
  have hk: (0:ℝ)<k.factorial:=by positivity
  have hc:(∏i,((2:ℝ)^(α i)/((α i).factorial:ℝ)))=((2:ℝ)^k/(k.factorial:ℝ))*(Nat.multinomial univ α:ℝ) := by
    rw [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,hs]
    field_simp
    exact hfac.symm
  have hr:=congrArg Real.sqrt hc
  rw [Real.sqrt_prod univ (fun i _=>by positivity), Real.sqrt_mul (by positivity)] at hr
  unfold gammaCoeff shellMon;rw [Finset.prod_mul_distrib,←Complex.ofReal_prod,hr,Complex.ofReal_mul];ring
theorem shell_wigner_polynomial {d k:ℕ} (c:(Fin d→ℕ)→ℂ) (x:PhaseX d) :
 wignerPhase (hermiteSuperposition (degreeShell d k) c) (physicalHermite (0:Fin d→ℕ)) x =
 ((Real.pi:ℂ)⁻¹)^d*gaussianFactor (qCoord x) (pCoord x)*(Real.sqrt ((2:ℝ)^k/(k.factorial:ℝ)):ℂ)*
 ∑α∈degreeShell d k,c α*conj (shellMon α (classicalParam (qCoord x) (pCoord x))) := by
  have h (α:Fin d→ℕ) (hα:α∈degreeShell d k) :
    wignerPhase (physicalHermite α) (physicalHermite (0:Fin d→ℕ)) x=
    ((Real.pi:ℂ)⁻¹)^d*gaussianFactor (qCoord x) (pCoord x)*(Real.sqrt ((2:ℝ)^k/(k.factorial:ℝ)):ℂ)*conj (shellMon α (classicalParam (qCoord x) (pCoord x))) := by
    unfold wignerPhase;rw [physicalHermite_vacuum_cross,gamma_shell hα,map_mul,Complex.conj_ofReal];ring
  have lin: wignerPhase (hermiteSuperposition (degreeShell d k) c) (physicalHermite (0:Fin d→ℕ)) x =
    ∑α∈degreeShell d k,c α*wignerPhase (physicalHermite α) (physicalHermite (0:Fin d→ℕ)) x := by
    simp only [hermiteSuperposition,literalHilbert,inner_sum,inner_smul_right,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro α _;ring
  rw [lin,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro α hα;rw [h α hα];ring
#print axioms gamma_shell
#print axioms shell_wigner_polynomial
end
end Flandrin