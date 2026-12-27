module
public import ComplexSamples
public import ComplexGrid
public import ShellContinuity
public import ShellSize

@[expose] public section
namespace Flandrin
open Finset Complex Real
noncomputable section
def shellMesh (d k:ℕ):ℕ:=1+4*k*d*(degreeShell d k).card
def meshBound (d k:ℕ):ℝ:=1+2*(Real.log (4*(Fintype.card (CGrid d (shellMesh d k)):ℝ))+1/2)
theorem flat_signed_shell (d k:ℕ) : ∃ϵ:(Fin d→ℕ)→ℝ,(∀i,ϵ i=1 ∨ ϵ i= -1) ∧
 ∀z:Fin d→ℂ,(∑i,‖z i‖^2)=1 → ‖signedShell k ϵ z‖≤meshBound d k := by
  classical
  let n:=shellMesh d k
  have hn:0<n := by dsimp [n,shellMesh];omega
  let A (b:CGrid d n) (α:Fin d→ℕ):ℂ:=shellMon α (netRep b)
  have hA (b:CGrid d n):∑α∈degreeShell d k,‖A b α‖^2≤1 := by
    dsimp only [A];rw [monomial_norm_sum]
    exact pow_le_one₀ (Finset.sum_nonneg (fun _ _=>sq_nonneg _)) (netRep_bound b)
  obtain ⟨ϵ,he,H⟩:=complex_sample_signs (degreeShell d k) A hA
  refine ⟨ϵ,he,?_⟩;intro z hz
  let b:=gridCell n z
  let w:=netRep b
  have hw:=netRep_near hn z hz
  have hs:((degreeShell d k).card:ℝ)*(2*(k:ℝ)*d*(2/(n:ℝ)))≤1 := by
    rw [show ((degreeShell d k).card:ℝ)*(2*(k:ℝ)*d*(2/(n:ℝ)))=
       (4*(k:ℝ)*d*(degreeShell d k).card)/(n:ℝ) by ring,div_le_iff₀ (by exact_mod_cast hn)]
    simp [n,shellMesh]
  have h1:=signed_near k he z w hz hw.1 (show 0≤2/(n:ℝ) by positivity) hw.2 hs
  have h2: ‖signedShell k ϵ w‖≤2*(Real.log (4*(Fintype.card (CGrid d n):ℝ))+1/2) := H b
  have ht:=norm_add_le (signedShell k ϵ z-signedShell k ϵ w) (signedShell k ϵ w)
  rw [sub_add_cancel] at ht
  exact ht.trans (add_le_add h1 h2)
theorem mesh_explicit (d k:ℕ): meshBound d k=
  1+2*(Real.log (4*((2*shellMesh d k+1:ℕ):ℝ)^(2*d))+1/2) := by
  simp [meshBound,CGrid,Fintype.card_prod,mul_comm]
  rw [mul_comm d 2,pow_mul,pow_two]
#print axioms flat_signed_shell
#print axioms mesh_explicit
end
end Flandrin