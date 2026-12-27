module
public import ShiftCayleyJet

@[expose] public section

/-! The double-shift derivative at the corner. The logarithmic
velocity correction and the transported difference both have
vanishing first derivative there. -/
noncomputable section
namespace Flandrin.Graph
open Matrix Filter Wigner.SupplementPV
open scoped Topology Matrix.Norms.Operator
variable {d : ℕ} {f g : ℝ → Mat d} {a b c u v w P : Mat d}

def cornerVelocity (f : ℝ → Mat d) (x : ℝ) := (f x)⁻¹ * deriv f x

theorem AxisJet.velocity_deriv (hf : AxisJet f 1 a (a*a)) :
    HasDerivAt (cornerVelocity f) 0 0 := by
  have hi := inv_deriv hf.first (by rw [hf.value];exact isUnit_one)
  have hh := hi.mul hf.second
  rw [hf.value,hf.first.deriv,inv_one,Matrix.one_mul,Matrix.mul_one,Matrix.neg_mul,
    Matrix.one_mul,neg_add_cancel] at hh
  exact hh

theorem shift_deriv {x : ℝ} (hf : HasDerivAt f a x) :
    HasDerivAt (fun h => f (x+h)) a 0 := by
  have hs : HasDerivAt (fun h : ℝ => x+h) 1 0 := (hasDerivAt_id' 0).const_add x
  have hh := hf.scomp_of_eq 0 hs (by simp)
  rw [one_smul] at hh
  exact hh

def prefixC (f : ℝ → Mat d) (h : ℝ) := (f h)⁻¹ * f 0
def transportC (f : ℝ → Mat d) (k h : ℝ) := prefixC f h * (f k)⁻¹ * f (k+h)

theorem AxisJet.prefix_deriv (hf : AxisJet f 1 a (a*a)) :
    HasDerivAt (prefixC f) (-a) 0 := by
  have hi := inv_deriv hf.first (by rw [hf.value];exact isUnit_one)
  have hh := hi.mul_const (f 0)
  simp only [hf.value,inv_one,Matrix.one_mul,Matrix.mul_one] at hh
  unfold prefixC
  rw [hf.value]
  simpa only [Matrix.mul_one] using! hh

theorem AxisJet.prefix_zero (hf : AxisJet f 1 a (a*a)) : prefixC f 0 = 1 := by
  simp [prefixC,hf.value]

theorem AxisJet.total_deriv (hf : AxisJet f 1 a (a*a)) {k : ℝ}
    (hk : DifferentiableAt ℝ f k) (hu : IsUnit (f k)) :
    transportC f k 0 = 1 ∧ HasDerivAt (transportC f k) (-a + cornerVelocity f k) 0 := by
  have he := (f k).nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  constructor
  · simp [transportC,hf.prefix_zero,he]
  · have hh := (hf.prefix_deriv.mul_const (f k)⁻¹).mul (shift_deriv hk.hasDerivAt)
    simp only [add_zero,hf.prefix_zero,Matrix.one_mul,Matrix.mul_assoc,he,Matrix.mul_one] at hh
    exact hh

def pushD (a u v : Mat d) := (-a)ᵀ * u + v + u * (-a)

theorem push_deriv (h : f 0 = 1) (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0) :
    HasDerivAt (fun t => push (f t) (g t)) (pushD a (g 0) b) 0 := by
  have hi := inv_deriv hf (by rw [h];exact isUnit_one)
  have hh := ((transpose_deriv hi).mul hg).mul hi
  simp only [Pi.mul_apply,h,inv_one,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one] at hh
  exact hh

def offAxis (f g : ℝ → Mat d) (h k : ℝ) :=
  -g h + push (prefixC f h) (g 0 - g k) + push (transportC f k h) (g (k+h))

theorem offAxis_deriv (hf : AxisJet f 1 a (a*a)) (hg : AxisJet g u 0 v) :
    ∀ᶠ k in 𝓝 0, deriv (fun h => offAxis f g h k) 0 =
      pushD (-a) (g 0 - g k) 0 + pushD (-a + cornerVelocity f k) (g k) (deriv g k) := by
  have hu : ∀ᶠ t in 𝓝 0, IsUnit (f t) :=
    hf.first.continuousAt.eventually (Units.isOpen.eventually_mem (show IsUnit (f 0) by
      rw [hf.value];exact isUnit_one))
  filter_upwards [hf.nearby,hg.nearby,hu] with k hk hk' hku
  obtain ⟨he,hh⟩ := hf.total_deriv hk hku
  have ht := (hg.first.neg.add
    (push_deriv hf.prefix_zero hf.prefix_deriv (hasDerivAt_const 0 (g 0-g k)))).add
    (push_deriv he hh (shift_deriv hk'.hasDerivAt))
  rw [neg_zero,zero_add,add_zero] at ht
  exact ht.deriv

theorem pushD_deriv {j : ℝ → Mat d} (hf : HasDerivAt f 0 0)
    (hg : HasDerivAt g 0 0) (hj : HasDerivAt j v 0) :
    HasDerivAt (fun t => pushD (f t) (g t) (j t)) v 0 := by
  have hh := (((transpose_deriv hf.neg).mul hg).add hj).add (hg.mul hf.neg)
  simp only [neg_zero,Matrix.transpose_zero,Matrix.zero_mul,Matrix.mul_zero,
    add_zero,zero_add] at hh
  exact hh

theorem offAxis_corner (hf : AxisJet f 1 a (a*a)) (hg : AxisJet g u 0 v) :
    deriv (fun k => deriv (fun h => offAxis f g h k) 0) 0 = v := by
  have hd : HasDerivAt (fun k => g 0 - g k) 0 0 := by
    have hh := HasDerivAt.const_sub (g 0) hg.first
    rw [neg_zero] at hh
    exact hh
  have hj := (pushD_deriv (hasDerivAt_const 0 (-a)) hd
    (hasDerivAt_const 0 (0 : Mat d))).add
    (pushD_deriv (hf.velocity_deriv.const_add (-a)) hg.first hg.second)
  rw [zero_add] at hj
  exact (hj.congr_of_eventuallyEq (offAxis_deriv hf hg)).deriv

theorem coeffFamily_corner (hP : P.IsHermitian) (Q : Mat d) :
    ShiftArgs.corner (coeffFamily P Q) = secondG P := by
  have he : (fun h k => coeffFamily P Q (0,0,h,k)) =
      offAxis (fun x => coeffC P Q x 0) (fun x => coeffG P Q x 0) := by
    funext h k
    simp only [coeffFamily,coeffH,offAxis,prefixC,transportC,zero_add]
  unfold ShiftArgs.corner
  simpa only [show ∀ h k, coeffFamily P Q (0,0,h,k) =
      offAxis (fun x => coeffC P Q x 0) (fun x => coeffG P Q x 0) h k from
      fun h k => congrFun (congrFun he h) k] using!
    offAxis_corner (coeffC_jet P Q) (coeffG_jet hP Q)

theorem coeffFamily_positive (hP : P.PosDef) (Q : Mat d) :
    (ShiftArgs.corner (coeffFamily P Q)).PosDef := by
  rw [coeffFamily_corner hP.isHermitian]
  exact secondG_posDef hP

#print axioms offAxis_corner
#print axioms coeffFamily_corner
#print axioms coeffFamily_positive
end Flandrin.Graph
