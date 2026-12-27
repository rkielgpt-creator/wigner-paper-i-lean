module
public import ShiftCayleyRegular

@[expose] public section

/-! Actual second derivatives of the Cayley curve and the quadratic
coefficient at the origin, in the paper's symplectic convention. -/
noncomputable section
namespace Flandrin.Graph
open Matrix Filter Wigner.SupplementPV
open scoped Topology Matrix.Norms.Operator
variable {d : ℕ} {f g : ℝ → Mat d} {a b c u v w P : Mat d}

theorem inv_deriv {t : ℝ} (hf : HasDerivAt f a t) (hu : IsUnit (f t)) :
    HasDerivAt (fun x => (f x)⁻¹) (-((f t)⁻¹ * a * (f t)⁻¹)) t := by
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact inverse_curve_hasDerivAt_dot f t a hf hu

theorem transpose_deriv {t : ℝ} (hf : HasDerivAt f a t) :
    HasDerivAt (fun x => (f x)ᵀ) aᵀ t :=
  (matTranspose d).hasFDerivAt.comp_hasDerivAt t hf

structure AxisJet (f : ℝ → Mat d) (a b c : Mat d) : Prop where
  value : f 0 = a
  first : HasDerivAt f b 0
  nearby : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ f t
  second : HasDerivAt (deriv f) c 0

theorem AxisJet.const (a : Mat d) : AxisJet (fun _ => a) a 0 0 := by
  refine ⟨rfl,hasDerivAt_const _ _,Eventually.of_forall fun _ => differentiableAt_const _,?_⟩
  rw [show deriv (fun _ : ℝ => a) = fun _ => 0 from funext fun t => (hasDerivAt_const t a).deriv]
  exact hasDerivAt_const _ _

theorem AxisJet.linear (a b : Mat d) : AxisJet (fun t : ℝ => a + t • b) a b 0 := by
  have he (t : ℝ) : HasDerivAt (fun x : ℝ => a + x • b) b t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const b).const_add a
  refine ⟨by simp,he 0,Eventually.of_forall fun t => (he t).differentiableAt,?_⟩
  rw [show deriv (fun x : ℝ => a + x • b) = fun _ => b from funext fun t => (he t).deriv]
  exact hasDerivAt_const _ _

theorem AxisJet.mul (hf : AxisJet f a b c) (hg : AxisJet g u v w) :
    AxisJet (fun x => f x * g x) (a*u) (b*u+a*v)
      (c*u+b*v+(b*v+a*w)) := by
  refine ⟨by rw [hf.value,hg.value],?_,?_,?_⟩
  · rw [← hf.value,← hg.value]
    exact hf.first.mul hg.first
  · filter_upwards [hf.nearby,hg.nearby] with t h₁ h₂ using h₁.mul h₂
  · have hh := (hf.second.mul hg.first).add (hf.first.mul hg.second)
    rw [hf.value,hg.value,hf.first.deriv,hg.first.deriv] at hh
    apply hh.congr_of_eventuallyEq
    filter_upwards [hf.nearby,hg.nearby] with t h₁ h₂
    exact (h₁.hasDerivAt.mul h₂.hasDerivAt).deriv

theorem AxisJet.transpose (hf : AxisJet f a b c) :
    AxisJet (fun x => (f x)ᵀ) aᵀ bᵀ cᵀ := by
  refine ⟨by rw [hf.value],transpose_deriv hf.first,?_,?_⟩
  · filter_upwards [hf.nearby] with t h using (transpose_deriv h.hasDerivAt).differentiableAt
  · apply (transpose_deriv hf.second).congr_of_eventuallyEq
    filter_upwards [hf.nearby] with t h using (transpose_deriv h.hasDerivAt).deriv

theorem AxisJet.inv_linear (a : Mat d) :
    AxisJet (fun t : ℝ => ((1 : Mat d) + t • (-a))⁻¹) 1 a (a*a + a*a) := by
  let f : ℝ → Mat d := fun t => 1 + t • (-a)
  have hf : AxisJet f 1 (-a) 0 := linear _ _
  have hz : (f 0)⁻¹ = 1 := by simp [hf.value]
  have hu : ∀ᶠ t in 𝓝 0, IsUnit (f t) :=
    hf.first.continuousAt.eventually (Units.isOpen.eventually_mem (show IsUnit (f 0) by
      rw [hf.value];exact isUnit_one))
  have hi := inv_deriv hf.first hu.self_of_nhds
  rw [hz,Matrix.one_mul,Matrix.mul_one,neg_neg] at hi
  refine ⟨hz,hi,?_,?_⟩
  · filter_upwards [hu,hf.nearby] with t ht hd using
      (inv_deriv hd.hasDerivAt ht).differentiableAt
  · have hh := ((hi.mul hf.second).mul hi).neg
    simp only [Pi.mul_apply,hz,hf.first.deriv,Matrix.one_mul,Matrix.mul_one,Matrix.mul_zero,add_zero,
      Matrix.neg_mul,Matrix.mul_neg,neg_add,neg_neg] at hh
    apply hh.congr_of_eventuallyEq
    filter_upwards [hu,hf.nearby] with t ht hd using (inv_deriv hd.hasDerivAt ht).deriv

def firstC (P : Mat d) := paperJ d * P + paperJ d * P
def secondG (P : Mat d) :=
  -(P * (paperJ d * P) * (paperJ d * P)) + -(P * (paperJ d * P) * (paperJ d * P))

theorem coeffC_jet (P Q : Mat d) :
    AxisJet (fun x => coeffC P Q x 0) 1 (firstC P) (firstC P * firstC P) := by
  let a := paperJ d * P
  have he : (fun x => coeffC P Q x 0) =
      fun x : ℝ => ((1:Mat d)+x • (-a))⁻¹ * (1+x • a) := by
    ext x
    simp [coeffC,cayley,mix,a,sub_eq_add_neg]
  rw [he]
  have h := (AxisJet.inv_linear a).mul (AxisJet.linear 1 a)
  change AxisJet _ _ (a+a) ((a+a)*(a+a))
  convert h using 1 <;> noncomm_ring

theorem coeffG_jet (hP : P.IsHermitian) (Q : Mat d) :
    AxisJet (fun x => coeffG P Q x 0) (-P) 0 (secondG P) := by
  let a := paperJ d * P
  have he : (fun x => coeffG P Q x 0) =
      fun x : ℝ => (((1:Mat d)+x • (-a))⁻¹)ᵀ * (-P) * ((1:Mat d)+x • (-a))⁻¹ := by
    funext x
    simp [coeffG,body,mix,a,sub_eq_add_neg]
  rw [he]
  have ht : aᵀ = -(P * paperJ d) := by
    have hp : Pᵀ = P := by simpa using hP.eq
    simp [a,paperJ_eq,Matrix.J_transpose,hp]
  have h := ((AxisJet.inv_linear a).transpose.mul (AxisJet.const (-P))).mul
    (AxisJet.inv_linear a)
  simp only [Matrix.transpose_one,Matrix.transpose_add,Matrix.transpose_mul,ht] at h
  unfold a at h
  unfold secondG
  convert h using 1 <;> noncomm_ring

theorem secondG_posDef (hP : P.PosDef) : (secondG P).PosDef := by
  apply cayley_axis_generator_curvature_posDot P (paperJ d) hP
  · simp [paperJ_eq,Matrix.J_transpose]
  · rw [paperJ_eq,Matrix.det_neg]
    exact (isUnit_one.neg.pow _).mul (Matrix.isUnit_det_J _ _)

#print axioms coeffC_jet
#print axioms coeffG_jet
#print axioms secondG_posDef
end Flandrin.Graph
