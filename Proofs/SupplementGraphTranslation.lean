module
public import SupplementGraphTwice

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix

abbrev Phase (d : ℕ) := JIx d → ℝ
abbrev Mat (d : ℕ) := Matrix (JIx d) (JIx d) ℝ

def param (s : Phase d) := classicalParam (s ∘ Sum.inl) (s ∘ Sum.inr)
def refl (s : Phase d) := phaseReflect (s ∘ Sum.inl) (s ∘ Sum.inr)
def displace (s : Phase d) := (refl s).comp (refl 0)

theorem displace_packet (s : Phase d) (t : ℝ) (z : Fin d → ℂ) :
    displace (t • s) (packetLp z) = trail z (param s) t := by
  have h : refl 0 (packetLp z) = packetLp (-z) := by
    unfold refl
    rw [reflect_arbitrary_packet]
    have he : classicalParam 0 0 = (0:Fin d → ℂ) := by
      ext; simp [classicalParam]
    simp [he,reflectScalar]
  change refl (t • s) (refl 0 (packetLp z)) = _
  rw [h,refl,reflect_arbitrary_packet,trail]
  congr 1
  · unfold reflectScalar exponent
    rw [Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    simp only [param,classicalParam,Function.comp_apply,Pi.smul_apply,smul_eq_mul,
      Pi.neg_apply,ofReal_mul,map_add,map_mul,conj_ofReal,conj_I]
    ring_nf
    simp [I_sq]
    ring
  · congr 1
    funext i
    simp [affine,param,classicalParam]
    ring

theorem displace_back (s : Phase d) (t : ℝ) (z : Fin d → ℂ) :
    displace (t • s) (trail z (param s) (-t)) = packetLp z := by
  rw [trail,map_smul,displace_packet,trail,smul_smul,←Complex.exp_add]
  have he : exponent z (param s) (-t) +
      exponent (affine z (param s) (-t)) (param s) t = 0 := by
    rw [exponent,exponent,←Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    simp only [affine,ofReal_neg]
    ring
  have ha : affine (affine z (param s) (-t)) (param s) t = z := by
    funext i
    simp only [affine,ofReal_neg]
    ring
  rw [he,Complex.exp_zero,one_smul,ha]

def Covers (U : Lift d) (M : Mat d) : Prop :=
  ∀ F G x, wg (U F) (U G) x = wg F G (M *ᵥ x)

theorem Covers.refl_map {U : Lift d} {M : Mat d} (h : Covers U M)
    (s : Phase d) (v : PhysicalH d) : refl s (U v) = U (refl (M *ᵥ s) v) := by
  apply ext_inner_right ℂ
  intro u
  obtain ⟨u,rfl⟩ := U.surjective u
  rw [U.inner_map_map]
  have hh := h u v s
  unfold wg at hh
  rw [wigner_hilbert _ _ _ _ EventuallyEq.rfl EventuallyEq.rfl,
      wigner_hilbert _ _ _ _ EventuallyEq.rfl EventuallyEq.rfl] at hh
  exact mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))) hh

#print axioms displace_back
#print axioms Covers.refl_map
end Flandrin.Graph
