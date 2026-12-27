module
public import WignerSteinStreetScaledLieDot
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-! Uniform adapted linear coordinates for all independent two-parameter
scales. The ambient group is the actual SL(2,R) block with two
translation coordinates. The five-coordinate determinant of the four
pure generators and their first commutator is explicit. We avoid
assuming a uniform inverse of that particular (possibly ill-conditioned)
frame: select the maximum-volume frame of the seven weighted generators. -/
noncomputable section
namespace WignerPaperISteinStreet
open Matrix
open scoped Matrix BigOperators

abbrev V5 := Fin 5 → ℝ
abbrev M5 := Matrix (Fin 5) (Fin 5) ℝ

def coord : Aug →ₗ[ℝ] V5 where
  toFun X := ![X.1 0 0,X.1 0 1,X.1 1 0,X.2.1,X.2.2]
  map_add' X Y := by
    ext i
    fin_cases i <;> rfl
  map_smul' r X := by
    ext i
    fin_cases i <;> rfl

def baseIdx : Fin 5 → GI := ![0,1,2,3,4]

def frameMatrix (e δ η : ℝ) (pick : Fin 5 → GI) : M5 :=
  Matrix.of fun i j => coord (scaledGen e δ η (pick j)) i

theorem baseMatrix_entries (e : ℝ) :
    frameMatrix e 1 1 baseIdx =
      !![e,-e,-e,e,0;
        2*b e,2*b e,-2*b e,-2*b e,2*e*b e;
        -2,-2,2,2,2*e;
        1,0,0,0,0;
        0,1,0,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [frameMatrix,coord,baseIdx,scaledGen,gen,degree,
      X1,Y1,X3,Y3,C11_eq,Z,bracket,A_entries,B_entries,
      Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem baseMatrix_det (e : ℝ) : (frameMatrix e 1 1 baseIdx).det = 16*e^2*b e := by
  rw [baseMatrix_entries]
  let F : M5 := !![e,-e,-e,e,0;
    2*b e,2*b e,-2*b e,-2*b e,2*e*b e;
    -2,-2,2,2,2*e; 1,0,0,0,0; 0,1,0,0,0]
  change F.det = _
  let G : Matrix (Fin 4) (Fin 4) ℝ :=
    !![-e,-e,e,0; 2*b e,-2*b e,-2*b e,2*e*b e; -2,2,2,2*e; 1,0,0,0]
  have hG : F.submatrix (3:Fin 5).succAbove (0:Fin 5).succAbove = G := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [F,G,Fin.succAbove]
  let H : Matrix (Fin 3) (Fin 3) ℝ :=
    !![-e,e,0; -2*b e,-2*b e,2*e*b e; 2,2,2*e]
  have hH : G.submatrix (3:Fin 4).succAbove (0:Fin 4).succAbove = H := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [G,H,Fin.succAbove]
  have hFrow (j:Fin 5) : F 3 j=(if j=0 then 1 else 0) := by
    fin_cases j <;> rfl
  have hGrow (j:Fin 4) : G 3 j=(if j=0 then 1 else 0) := by
    fin_cases j <;> rfl
  have h1 : F.det = -G.det := by
    rw [Matrix.det_succ_row F 3,Finset.sum_eq_single 0]
    · rw [hFrow,ite_eq_left rfl,hG]
      norm_num
    · intro j _ hj
      rw [hFrow,ite_eq_right hj,mul_zero,zero_mul]
    · simp
  have h2 : G.det = -H.det := by
    rw [Matrix.det_succ_row G 3,Finset.sum_eq_single 0]
    · rw [hGrow,ite_eq_left rfl,hH]
      norm_num
    · intro j _ hj
      rw [hGrow,ite_eq_right hj,mul_zero,zero_mul]
    · simp
  rw [h1,h2,neg_neg,Matrix.det_fin_three]
  simp [H]
  ring

theorem frame_scaled (e δ η : ℝ) (pick : Fin 5 → GI) :
    frameMatrix e δ η pick = Matrix.of (fun i j =>
      (δ^(degree (pick j)).1 * η^(degree (pick j)).2) *
        frameMatrix e 1 1 pick i j) := by
  ext i j
  simp [frameMatrix,scaledGen,map_smul,smul_eq_mul]

/-- Exact determinant, including arbitrarily disparate positive scales. -/
theorem baseMatrix_scaled_det (e δ η : ℝ) :
    (frameMatrix e δ η baseIdx).det = 16*e^2*b e * δ^5 * η^5 := by
  rw [frame_scaled,Matrix.det_mul_row,baseMatrix_det]
  norm_num [baseIdx,degree,Fin.prod_univ_succ]
  ring

theorem baseMatrix_scaled_det_pos {e δ η : ℝ}
    (he : 0 < e) (hd : 0 < δ) (hh : 0 < η) :
    0 < (frameMatrix e δ η baseIdx).det := by
  rw [baseMatrix_scaled_det]
  unfold b
  positivity

def IsMaxFrame (e δ η : ℝ) (pick : Fin 5 → GI) : Prop :=
    ∀ p : Fin 5 → GI,
      |(frameMatrix e δ η p).det| ≤ |(frameMatrix e δ η pick).det|

theorem exists_max_frame (e δ η : ℝ) (he : 0 < e) (hd : 0 < δ) (hh : 0 < η) :
    ∃ pick : Fin 5 → GI, IsMaxFrame e δ η pick ∧
      (frameMatrix e δ η pick).det ≠ 0 := by
  classical
  obtain ⟨pick,_,hm⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin 5 → GI)) (fun p => |(frameMatrix e δ η p).det|)
    Finset.univ_nonempty
  have h : IsMaxFrame e δ η pick := fun p => hm p (Finset.mem_univ _)
  exact ⟨pick,h,abs_pos.mp ((abs_pos.mpr (baseMatrix_scaled_det_pos he hd hh).ne').trans_le (h baseIdx))⟩

def frameCoords (e δ η : ℝ) (pick : Fin 5 → GI) : Aug →ₗ[ℝ] V5 :=
  (Matrix.mulVecLin (frameMatrix e δ η pick)⁻¹).comp coord

theorem frameCoords_apply (e δ η : ℝ) (pick : Fin 5 → GI) (V : Aug) :
    frameCoords e δ η pick V = (frameMatrix e δ η pick)⁻¹ *ᵥ coord V := rfl

theorem frameCoord_reconstruct (e δ η : ℝ) (pick : Fin 5 → GI)
    (h : (frameMatrix e δ η pick).det ≠ 0) (V : Aug) :
    frameMatrix e δ η pick *ᵥ frameCoords e δ η pick V = coord V := by
  rw [frameCoords_apply,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
    Matrix.one_mulVec]

theorem frame_update (e δ η : ℝ) (pick : Fin 5 → GI) (i : Fin 5) (j : GI) :
    (frameMatrix e δ η pick).updateCol i (coord (scaledGen e δ η j)) =
      frameMatrix e δ η (Function.update pick i j) := by
  ext a d
  by_cases hd : d = i
  · subst d
    simp [frameMatrix]
  · simp [frameMatrix,Matrix.updateCol_ne hd,Function.update_of_ne hd]

/-- Cramer's rule/maximal determinant gives |each coordinate|≤1 for every
scaled field. This is uniform even as δ/η tends to zero or infinity. -/
theorem scaledGen_frameCoord_abs (e δ η : ℝ) (pick : Fin 5 → GI)
    (hm : IsMaxFrame e δ η pick) (hn : (frameMatrix e δ η pick).det ≠ 0)
    (j : GI) (i : Fin 5) :
    |frameCoords e δ η pick (scaledGen e δ η j) i| ≤ 1 := by
  let F := frameMatrix e δ η pick
  have h := F.det_smul_inv_mulVec_eq_cramer (coord (scaledGen e δ η j))
    (isUnit_iff_ne_zero.mpr hn)
  have h' := congrFun h i
  rw [Pi.smul_apply,Matrix.cramer_apply,frame_update] at h'
  change F.det * frameCoords e δ η pick (scaledGen e δ η j) i =
    (frameMatrix e δ η (Function.update pick i j)).det at h'
  have ha := congrArg abs h'
  rw [abs_mul] at ha
  have hF : 0 < |F.det| := abs_pos.mpr hn
  apply le_of_mul_le_mul_left _ hF
  rw [mul_one,ha]
  exact hm _

theorem frame_bracketCoord_sum (e δ η : ℝ) (pick : Fin 5 → GI) (i j : Fin 5) :
    frameCoords e δ η pick (augBracket (scaledGen e δ η (pick i))
      (scaledGen e δ η (pick j))) =
    ∑ k : GI, scaledCoeff e δ η (pick i) (pick j) k •
      frameCoords e δ η pick (scaledGen e δ η k) := by
  rw [scaled_bracket_table,map_sum]
  simp [map_smul]

/-- Uniform adapted frame structure constants, without any bound on the
inverse of the initial five-generator frame. -/
theorem uniform_adapted_structure_constants (e : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ η : ℝ, δ ∈ Set.Icc (0:ℝ) 1 →
      η ∈ Set.Icc (0:ℝ) 1 → ∀ pick : Fin 5 → GI,
      IsMaxFrame e δ η pick → (frameMatrix e δ η pick).det ≠ 0 →
      ∀ i j l : Fin 5,
      |frameCoords e δ η pick
        (augBracket (scaledGen e δ η (pick i)) (scaledGen e δ η (pick j))) l| ≤ C := by
  obtain ⟨K,hK,hu⟩ := uniform_scaled_bracket e
  refine ⟨7*K,by positivity,?_⟩
  intro δ η hδ hη pick hm hn i j l
  rw [frame_bracketCoord_sum,Finset.sum_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ k : GI, K := by
      apply Finset.sum_le_sum
      intro k _
      rw [Pi.smul_apply,smul_eq_mul,abs_mul]
      exact (mul_le_mul_of_nonneg_left (scaledGen_frameCoord_abs e δ η pick hm hn k l)
          (abs_nonneg _)).trans (by simpa using hu δ η hδ hη (pick i) (pick j) k)
    _ = _ := by simp

#print axioms baseMatrix_entries
#print axioms baseMatrix_det
#print axioms frame_scaled
#print axioms baseMatrix_scaled_det
#print axioms baseMatrix_scaled_det_pos
#print axioms exists_max_frame
#print axioms frameCoord_reconstruct
#print axioms frame_update
#print axioms scaledGen_frameCoord_abs
#print axioms frame_bracketCoord_sum
#print axioms uniform_adapted_structure_constants

end WignerPaperISteinStreet
end
