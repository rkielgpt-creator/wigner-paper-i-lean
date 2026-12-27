module
public import OpposingTemporalGradient

@[expose] public section

/-!
The minimum of the norm of the gradient is a valid center even when the
critical point lies outside the physical box. A quantitative one-to-one
bound on the gradient controls the scaled weight on the entire amplitude
support. No stationary chart or estimate on an annular integral is assumed.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open Flandrin.OpposingCutoff

def separation (S : Set Plane) (K : ℝ) (P : Plane → ℝ) :=
  ∀ z ∈ S, ∀ y ∈ S, ‖z-y‖ ≤ K *
    (|grad P true z - grad P true y| + |grad P false z - grad P false y|)

def size (P : Plane → ℝ) (z : Plane) := |grad P true z| + |grad P false z|

variable {S : Set Plane} {C K p B L r : ℝ} {n : ℕ} {P : Plane → ℝ} {y : Plane} {A : Scalar}

theorem size.continuous (hP : regular S B n P) : Continuous (size P) := by
  have hu (i : Bool) : Continuous (grad P i) := by
    have hi := (hP.2 i).cont
    exact (show (grad P i) = fun z => (component (grad P i) z).re by
      funext z; simp [component]) ▸ hi.re
  exact (hu true).abs.add (hu false).abs

theorem size.nonneg (P : Plane → ℝ) (z : Plane) : 0 ≤ size P z :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem scaleWeight.value (hr : 0 < r) (P : Plane → ℝ) (y z : Plane) :
    scaleWeight P r y z = 1 + r*size P (affine r y z) := by
  simp only [scaleWeight,weight,slope,pulled,size,abs_mul,abs_of_pos hr,mul_add,add_assoc]

theorem centered_growth (hr : 0 < r) (hK : 0 ≤ K)
    (h : ∀ z ∈ S, ‖z-y‖ ≤ K*size P z) :
    ∀ z ∈ affine r y ⁻¹' S, 1 + ‖z‖ ≤ (1+K) * scaleWeight P r y z := by
  intro z hz
  have he : r * ‖affine r y z - y‖ = ‖z‖ := by
    rw [affine,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      mul_inv_cancel_left₀ hr.ne']
  rw [scaleWeight.value hr,← he]
  have h₁ := mul_le_mul_of_nonneg_left (h (affine r y z) hz) hr.le
  have h₂ := mul_nonneg hr.le (size.nonneg P (affine r y z))
  nlinarith only [h₁,h₂,hK]

theorem separation.center (h : separation S K P) (hK : 0 ≤ K)
    (hP : regular S B n P) (hs : IsCompact S) (hne : S.Nonempty) :
    ∃ y, ∀ z ∈ S, ‖z-y‖ ≤ (2*K)*size P z := by
  obtain ⟨y,hy,hm⟩ := hs.exists_isMinOn hne (size.continuous hP).continuousOn
  refine ⟨y,fun z hz => (h z hz y hy).trans ?_⟩
  rw [show 2*K*size P z = K * (size P z + size P z) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hK
  have ht : size P y ≤ size P z := hm hz
  unfold size at *
  linarith only [ht,abs_sub (grad P true z) (grad P true y),
    abs_sub (grad P false z) (grad P false y)]

theorem root_scale (hp : 1 ≤ p) (hL : p^3 ≤ L) : 1 ≤ L ∧ p ≤ √L := by
  have hp' := zero_le_one.trans hp
  have hL' := (one_le_pow₀ hp (n:=3)).trans hL
  refine ⟨hL', (Real.le_sqrt hp' (zero_le_one.trans hL')).mpr ?_⟩
  exact (pow_le_pow_right₀ hp (by decide : 2 ≤ 3)).trans hL

theorem centered_zero_order (hK : 0 ≤ K) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hp : 1 ≤ p) (hL : p^3 ≤ L) (hs : IsCompact S) (hP : regular S B 4 P)
    (h : ∀ z ∈ S, ‖z-y‖ ≤ K*size P z)
    (hA : Jet S p 4 C A) (ht : Function.support A ⊆ S) (ψ : ℝ) :
    ‖centered L y ψ P A‖ ≤ stationaryCost (1+K) B 4 * C := by
  obtain ⟨hL',hpr⟩ := root_scale hp hL
  have hr := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hL')
  obtain ⟨hc,ht'⟩ := scaled_support (lt_of_lt_of_le zero_lt_one hL') hs ht y
  have hw : ∀ z ∈ affine (√L) y ⁻¹' S, 1 ≤ scaleWeight P (√L) y z :=
    fun _ _ => weight.one_le _ _ _
  exact scaled_bound hL' (by positivity) hB hC hP (centered_growth hr hK h)
    (hA.amp hC (zero_le_one.trans hp) hpr hr y hw) hc ht'

end Flandrin.OpposingTemporal.Stationary
