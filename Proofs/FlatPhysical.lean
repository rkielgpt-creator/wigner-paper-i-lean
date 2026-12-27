module
public import SignedShellState
public import FlatShell
public import PhysicalShellCross
public import HermitianCut

@[expose] public section
namespace Flandrin
open Finset Complex Real MeasureTheory
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
def mixedVacuum {d:ℕ} (ψ:PhysicalH d):PhysicalH d :=
  ((Real.sqrt 2:ℂ)⁻¹) • (physicalHermite (0:Fin d→ℕ)+ψ)
theorem vacuum_norm (d:ℕ):‖physicalHermite (0:Fin d→ℕ)‖=1:=
  (hermite_orthonormal d).norm_eq_one _
theorem mixedVacuum_norm {d:ℕ} (ψ:PhysicalH d) (hψ:‖ψ‖=1)
 (horth:⟪physicalHermite (0:Fin d→ℕ),ψ⟫=0): ‖mixedVacuum ψ‖=1 := by
  have hg:=vacuum_norm d
  have h2:=norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [hψ,hg] at h2
  have h: ‖physicalHermite (0:Fin d→ℕ)+ψ‖=Real.sqrt 2:= by
    nlinarith [norm_nonneg (physicalHermite (0:Fin d→ℕ)+ψ), Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.sqrt_nonneg (2:ℝ)]
  unfold mixedVacuum;rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),h,inv_mul_cancel₀ (by positivity)]
theorem mixedVacuum_wigner {d:ℕ} (ψ:PhysicalH d) (x:PhaseX d):
 (wignerPhase (mixedVacuum ψ) (mixedVacuum ψ) x).re =
 ((wignerPhase (physicalHermite (0:Fin d→ℕ)) (physicalHermite (0:Fin d→ℕ)) x).re +
  (wignerPhase ψ ψ x).re)/2 + (wignerPhase ψ (physicalHermite (0:Fin d→ℕ)) x).re := by
  let g:=physicalHermite (0:Fin d→ℕ)
  have he (F G:PhysicalH d) (c:ℂ): wignerPhase (c•F) (c•G) x=(c*conj c)*wignerPhase F G x := by
    simp only [literalHilbert,map_smul,inner_smul_left,inner_smul_right];ring
  have ha : wignerPhase (g+ψ) (g+ψ) x=wignerPhase g g x+wignerPhase g ψ x+wignerPhase ψ g x+wignerPhase ψ ψ x := by
    simp only [literalHilbert,map_add,inner_add_left,inner_add_right];ring
  have hq: (((Real.sqrt 2:ℂ)⁻¹)*conj ((Real.sqrt 2:ℂ)⁻¹))=(2:ℂ)⁻¹:=by
    rw [map_inv₀,Complex.conj_ofReal,←mul_inv,←Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)];norm_num
  have hh:=congrArg Complex.re (wigner_conj_swap ψ g x)
  simp only [Complex.conj_re] at hh
  change (wignerPhase ((Real.sqrt 2:ℂ)⁻¹ • (g+ψ)) ((Real.sqrt 2:ℂ)⁻¹ • (g+ψ)) x).re=_
  rw [he,hq,ha]
  change _=((wignerPhase g g x).re+_)/2+(wignerPhase ψ g x).re
  norm_num [Complex.add_re,Complex.mul_re] <;> linarith
theorem flat_physical_shell (d k:ℕ) (hk:0<k) :
 ∃ϵ:(Fin (d+1)→ℕ)→ℝ,(∀i,ϵ i=1 ∨ ϵ i= -1) ∧
 ‖signState k ϵ‖=1 ∧ ‖mixedVacuum (signState k ϵ)‖=1 ∧
 (∀z:Fin (d+1)→ℂ,(∑i,‖z i‖^2)=1 → ‖signedShell k ϵ z‖≤meshBound (d+1) k) ∧
 (∀x:PhaseX (d+1),wignerPhase (signState k ϵ) (physicalHermite (0:Fin (d+1)→ℕ)) x=
 ((Real.pi:ℂ)⁻¹)^(d+1)*gaussianFactor (qCoord x) (pCoord x)*(Real.sqrt ((2:ℝ)^k/(k.factorial:ℝ)):ℂ)*
 (Real.sqrt ((degreeShell (d+1) k).card:ℝ):ℂ)⁻¹*conj (signedShell k ϵ (classicalParam (qCoord x) (pCoord x)))) := by
  obtain ⟨ϵ,he,H⟩:=flat_signed_shell (d+1) k
  refine ⟨ϵ,he,signState_norm k ϵ he,mixedVacuum_norm _ (signState_norm k ϵ he) (vacuum_shell_orthogonal hk _),H,?_⟩
  intro x
  unfold signState
  rw [shell_wigner_polynomial,signedShell,map_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro α _
  simp only [normalizedSigns,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv,map_mul,Complex.conj_ofReal];ring
#print axioms mixedVacuum_wigner
#print axioms flat_physical_shell
end
end Flandrin