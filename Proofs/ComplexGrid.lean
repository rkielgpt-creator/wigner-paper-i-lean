module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Finset Complex
noncomputable section
def gridBin (n:ℕ) (x:ℝ) : Fin (2*n+1) :=
 ⟨min ⌊(x+1)*(n:ℝ)⌋₊ (2*n),Nat.lt_succ_of_le (min_le_right _ _)⟩
theorem gridBin_val {x:ℝ} (n:ℕ) (hx:x≤1) : (gridBin n x).val=⌊(x+1)*(n:ℝ)⌋₊ := by
  apply min_eq_left
  apply Nat.floor_le_of_le
  push_cast; exact (mul_le_mul_of_nonneg_right (show x+1≤2 by linarith) (Nat.cast_nonneg (α:=ℝ) n))
theorem gridBin_diff {n:ℕ} (hn:0<n) {x y:ℝ} (hx:|x|≤1) (hy:|y|≤1) (h:gridBin n x=gridBin n y) :
 |x-y|≤1/(n:ℝ) := by
  have hh:=congrArg Fin.val h
  rw [gridBin_val n (abs_le.mp hx).2,gridBin_val n (abs_le.mp hy).2] at hh
  have hxf:=Nat.floor_le (show 0≤(x+1)*(n:ℝ) from mul_nonneg (by linarith [(abs_le.mp hx).1]) (Nat.cast_nonneg _))
  have hyf:=Nat.floor_le (show 0≤(y+1)*(n:ℝ) from mul_nonneg (by linarith [(abs_le.mp hy).1]) (Nat.cast_nonneg _))
  have hxl:=Nat.lt_floor_add_one ((x+1)*(n:ℝ))
  have hyl:=Nat.lt_floor_add_one ((y+1)*(n:ℝ))
  rw [hh] at hxf hxl
  rw [le_div_iff₀ (by exact_mod_cast hn),←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),←abs_mul,abs_le]
  constructor <;> linarith
abbrev CGrid (d n:ℕ) := Fin d → Fin (2*n+1) × Fin (2*n+1)
def gridCell {d:ℕ} (n:ℕ) (z:Fin d→ℂ) : CGrid d n :=
 fun i=>(gridBin n (z i).re,gridBin n (z i).im)
def netRep {d n:ℕ} (b:CGrid d n) : Fin d→ℂ := by
 classical
 exact if h:∃z:Fin d→ℂ, (∑i,‖z i‖^2)=1 ∧ gridCell n z=b then Classical.choose h else 0
theorem netRep_bound {d n:ℕ} (b:CGrid d n) : (∑i,‖netRep b i‖^2)≤1 := by
  unfold netRep
  split_ifs with h
  · exact (Classical.choose_spec h).1.le
  · simp
theorem sphere_coord_le {d:ℕ} {z:Fin d→ℂ} (hz:∑i,‖z i‖^2=1) (i:Fin d) : ‖z i‖≤1 := by
  have H:=Finset.single_le_sum (f:=fun j:Fin d=>‖z j‖^2) (fun j _=>sq_nonneg _) (mem_univ i)
  rw [hz] at H;nlinarith
theorem netRep_near {d n:ℕ} (hn:0<n) (z:Fin d→ℂ) (hz:(∑i,‖z i‖^2)=1) :
 (∑i,‖netRep (gridCell n z) i‖^2)=1 ∧ ∀i,‖z i-netRep (gridCell n z) i‖≤2/(n:ℝ) := by
  let b:=gridCell n z
  have h:∃w:Fin d→ℂ, (∑i,‖w i‖^2)=1 ∧ gridCell n w=b:=⟨z,hz,rfl⟩
  let w:=netRep b
  have hw: (∑i,‖w i‖^2)=1 ∧ gridCell n w=b := by
    dsimp [w,netRep];rw [dif_pos h];exact Classical.choose_spec h
  refine ⟨hw.1,?_⟩
  intro i
  have ce:=congrFun hw.2 i
  change (gridBin n (w i).re,gridBin n (w i).im)=(gridBin n (z i).re,gridBin n (z i).im) at ce
  have rr:=gridBin_diff hn ((abs_re_le_norm _).trans (sphere_coord_le hz i)) ((abs_re_le_norm _).trans (sphere_coord_le hw.1 i)) (congrArg Prod.fst ce.symm)
  have ii:=gridBin_diff hn ((abs_im_le_norm _).trans (sphere_coord_le hz i)) ((abs_im_le_norm _).trans (sphere_coord_le hw.1 i)) (congrArg Prod.snd ce.symm)
  have hh:=Complex.norm_le_abs_re_add_abs_im (z i-w i)
  simp only [sub_re,sub_im] at hh
  change ‖z i-w i‖≤2/(n:ℝ)
  exact hh.trans ((add_le_add rr ii).trans_eq (by ring))
#print axioms netRep_near
end
end Flandrin