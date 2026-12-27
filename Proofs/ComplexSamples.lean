module
public import FlatNetSigns
public import ShellKernel

@[expose] public section
namespace Flandrin
open Finset Complex Real
noncomputable section
/-- Finite simultaneous *complex* samples, in both signs for each coordinate. -/
theorem complex_sample_signs {ι J:Type*} [DecidableEq ι] [Fintype J] [Nonempty J]
 (s:Finset ι) (a:J→ι→ℂ) (ha:∀j,∑i∈s,‖a j i‖^2≤1) :
 ∃ϵ:ι→ℝ,(∀i,ϵ i=1 ∨ ϵ i= -1) ∧ ∀j,
 ‖∑i∈s,(ϵ i:ℂ)*a j i‖ ≤ 2*(Real.log (4*Fintype.card J)+1/2) := by
  classical
  let A (j:J×Bool×Bool) (i:ι):ℝ:=
    let v:=if j.2.1 then (a j.1 i).im else (a j.1 i).re
    if j.2.2 then -v else v
  have hA (j:J×Bool×Bool): ∑i∈s,(A j i)^2≤1 := by
    refine (Finset.sum_le_sum (g:=fun i=>‖a j.1 i‖^2) ?_).trans (ha j.1)
    intro i _
    rcases j with ⟨j,b,c⟩
    cases b <;> cases c <;> simp [A] <;> first
      | exact (sq_le_sq).mpr (by simpa using abs_re_le_norm (a j i))
      | exact (sq_le_sq).mpr (by simpa using abs_im_le_norm (a j i))
  obtain ⟨ϵ,hϵ,H⟩:=finite_grid_signs s A hA
  refine ⟨ϵ,hϵ,?_⟩
  intro j
  let B:ℝ:=Real.log (4*Fintype.card J)+1/2
  have hc: (Fintype.card (J×Bool×Bool):ℝ)=4*Fintype.card J := by simp;ring
  have h (b c:Bool): ∑i∈s,ϵ i*A (j,b,c) i ≤ B := by
    simpa [B,hc,mul_comm] using H (j,b,c)
  let Z:ℂ:=∑i∈s,(ϵ i:ℂ)*a j i
  have hr: |Z.re|≤B := by
    rw [abs_le]
    have h1:=h false false;have h2:=h false true
    simp [A,Finset.sum_neg_distrib] at h1 h2
    dsimp [Z];simp only [Complex.re_sum,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    constructor <;> linarith
  have hi: |Z.im|≤B := by
    rw [abs_le]
    have h1:=h true false;have h2:=h true true
    simp [A,Finset.sum_neg_distrib] at h1 h2
    dsimp [Z];simp only [Complex.im_sum,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
    constructor <;> linarith
  have hZ:‖Z‖≤|Z.re|+|Z.im| := by
    calc ‖Z‖=‖(Z.re:ℂ)+(Z.im:ℂ)*I‖ := by rw [Complex.re_add_im]
         _ ≤ ‖(Z.re:ℂ)‖+‖(Z.im:ℂ)*I‖ := norm_add_le _ _
         _ = _ := by simp [norm_mul,Real.norm_eq_abs]
  change ‖Z‖≤2*B;linarith
#print axioms complex_sample_signs
end
end Flandrin