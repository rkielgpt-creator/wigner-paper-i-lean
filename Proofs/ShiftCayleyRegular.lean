module
public import SupplementGraphCoefficients
public import ShiftMixedLocal
public import ShiftLocalMatrix

@[expose] public section

/-! Smoothness, two exact axis cancellations and symmetry of the
matrix of the double shifted Cayley curve. -/
noncomputable section
namespace Flandrin.Graph
open Matrix Filter Wigner.SupplementPV
open scoped Topology Matrix.Norms.Operator
variable {d : ℕ} {P Q : Mat d}

def coeffFamily (P Q : Mat d) (p : ShiftArgs) :=
  coeffH P Q p.1 p.2.1 p.2.2.1 p.2.2.2

theorem coeffC_zero (P Q : Mat d) : coeffC P Q 0 0 = 1 := by
  simp [coeffC,cayley,mix]

theorem matinv_diff {f : ShiftArgs → Mat d} (hf : ContDiffAt ℝ 3 f 0)
    (h : IsUnit (f 0)) : ContDiffAt ℝ 3 (fun p => (f p)⁻¹) 0 := by
  have hi : ContDiffAt ℝ 3 Ring.inverse (f 0) := by
    obtain ⟨u,hu⟩ := h
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact hi.comp 0 hf

def matTranspose (d : ℕ) : Mat d →L[ℝ] Mat d :=
  (Matrix.transposeLinearEquiv (JIx d) (JIx d) ℝ ℝ).toLinearMap.toContinuousLinearMap

theorem transpose_diff {f : ShiftArgs → Mat d} (hf : ContDiffAt ℝ 3 f 0) :
    ContDiffAt ℝ 3 (fun p => (f p)ᵀ) 0 :=
  (matTranspose d).contDiff.contDiffAt.comp 0 hf

theorem coeffCG_diff (P Q : Mat d) {f g : ShiftArgs → ℝ}
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (hz : f 0 = 0) (hw : g 0 = 0) :
    ContDiffAt ℝ 3 (fun p => coeffC P Q (f p) (g p)) 0 ∧
    ContDiffAt ℝ 3 (fun p => coeffG P Q (f p) (g p)) 0 := by
  have hj : ContDiffAt ℝ 3 (fun p => paperJ d * mix P Q (f p) (g p)) 0 :=
    contDiffAt_const.mul ((hf.contDiffAt.smul contDiffAt_const).add
      (hg.contDiffAt.smul contDiffAt_const))
  have hi := matinv_diff ((contDiffAt_const (c := (1 : Mat d))).sub hj)
    (by simp [mix,hz,hw])
  exact ⟨hi.mul (contDiffAt_const.add hj),((transpose_diff hi).neg.mul contDiffAt_const).mul hi⟩

theorem push_diff {f g : ShiftArgs → Mat d} (hf : ContDiffAt ℝ 3 f 0)
    (hg : ContDiffAt ℝ 3 g 0) (hz : f 0 = 1) :
    ContDiffAt ℝ 3 (fun p => push (f p) (g p)) 0 := by
  have hi := matinv_diff hf (by rw [hz];exact isUnit_one)
  exact ((transpose_diff hi).mul hg).mul hi

theorem coeffFamily_diff (P Q : Mat d) : ContDiffAt ℝ 3 (coeffFamily P Q) 0 := by
  have h₀ := coeffCG_diff P Q (f := fun p => p.1) (g := fun p => p.2.1)
    (by fun_prop) (by fun_prop) rfl rfl
  have h₁ := coeffCG_diff P Q (f := fun p => p.1+p.2.2.1) (g := fun p => p.2.1)
    (by fun_prop) (by fun_prop) (by simp) rfl
  have h₂ := coeffCG_diff P Q (f := fun p => p.1+p.2.2.2) (g := fun p => p.2.1)
    (by fun_prop) (by fun_prop) (by simp) rfl
  have h₃ := coeffCG_diff P Q (f := fun p => p.1+p.2.2.2+p.2.2.1) (g := fun p => p.2.1)
    (by fun_prop) (by fun_prop) (by simp) rfl
  have ht := (matinv_diff h₁.1 (by simp [coeffC_zero])).mul h₀.1
  have hu := (ht.mul (matinv_diff h₂.1 (by simp [coeffC_zero]))).mul h₃.1
  exact (h₁.2.neg.add (push_diff ht (h₀.2.sub h₂.2) (by simp [coeffC_zero]))).add
    (push_diff hu h₃.2 (by simp [coeffC_zero]))

theorem coeffFamily_flat (P Q : Mat d) : ShiftArgs.flatNear (coeffFamily P Q) := by
  have h₀ := coeffCG_diff P Q (f := fun p => p.1) (g := fun p => p.2.1)
    (by fun_prop) (by fun_prop) rfl rfl
  have h₁ := coeffCG_diff P Q (f := fun p => p.1+p.2.2.1) (g := fun p => p.2.1)
    (by fun_prop) (by fun_prop) (by simp) rfl
  have h₂ := coeffCG_diff P Q (f := fun p => p.1+p.2.2.2) (g := fun p => p.2.1)
    (by fun_prop) (by fun_prop) (by simp) rfl
  have hu {f : ShiftArgs → Mat d} (hf : ContDiffAt ℝ 3 f 0) (hz : f 0 = 1) :
      ∀ᶠ p in 𝓝 0, IsUnit (f p) :=
    hf.continuousAt.eventually (Units.isOpen.eventually_mem (show IsUnit (f 0) by
      rw [hz];exact isUnit_one))
  filter_upwards [hu h₀.1 (coeffC_zero _ _),hu h₁.1 (by simp [coeffC_zero]),
    hu h₂.1 (by simp [coeffC_zero])] with p hp h₁' h₂'
  rcases p with ⟨x,y,h,k⟩
  change h*k = 0 → coeffH P Q x y h k = 0
  intro hhk
  rcases mul_eq_zero.mp hhk with rfl|rfl
  · have he := (coeffC P Q x y).nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det _).mp hp)
    have hf := (coeffC P Q (x+k) y).nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det _).mp h₂')
    simp [coeffH,push,he,hf]
    abel
  · have he := (coeffC P Q x y).mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).mp hp)
    have hf := (coeffC P Q (x+h) y).nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det _).mp h₁')
    simp only [coeffH,add_zero,sub_self]
    rw [Matrix.mul_assoc _ (coeffC P Q x y),he,Matrix.mul_one,hf]
    simp [push]

theorem hermitian_pull (T : Mat d) {G : Mat d} (h : G.IsHermitian) :
    (Tᵀ * G * T).IsHermitian := by
  have ht : Gᵀ = G := by simpa using h.eq
  simp [Matrix.IsHermitian,ht,Matrix.mul_assoc]

theorem coeffFamily_hermitian (hP : P.IsHermitian) (Q : Mat d) (p : ShiftArgs) :
    (coeffFamily P Q p).IsHermitian := by
  have hg (x y : ℝ) : (coeffG P Q x y).IsHermitian := by
    unfold coeffG body
    rw [Matrix.neg_mul,Matrix.neg_mul]
    exact (hermitian_pull _ hP).neg
  exact ((hg _ _).neg.add (hermitian_pull _ ((hg _ _).sub (hg _ _)))).add
    (hermitian_pull _ (hg _ _))

#print axioms coeffFamily_diff
#print axioms coeffFamily_flat
#print axioms coeffFamily_hermitian
end Flandrin.Graph
