module
public import OpposingTemporalQuadratic

@[expose] public section

/-!
Two energy derivatives of E A, where E' = E Q and the first two
derivatives of A are U and V. The resulting amplitudes have growth orders
two and four. Eight spatial derivatives suffice for both applications of
the stationary bound.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set

def first {α : Type} [Add α] [Mul α] (A U Q : α) := U+Q*A
def second {α : Type} [Add α] [Mul α] (A U V Q R : α) :=
  V + (R*A + Q*U) + Q*first A U Q

variable {F A U V Q R : Family}

theorem wave_first (hF : parameterDeriv F (F*Q)) (hA : parameterDeriv A U) :
    parameterDeriv (F*A) (F*first A U Q) := hF.wave_mul hA

theorem wave_second (hF : parameterDeriv F (F*Q)) (hA : parameterDeriv A U)
    (hU : parameterDeriv U V) (hQ : parameterDeriv Q R) :
    parameterDeriv (F*first A U Q) (F*second A U V Q R) :=
  hF.wave_mul (hU.add (hQ.mul hA))

theorem first_bounded (hA : boundedFamily A) (hU : boundedFamily U) (hQ : joint Q) :
    boundedFamily (first A U Q) :=
  hU.add (boundedFamily.mul hQ hA)

theorem second_bounded (hA : boundedFamily A) (hU : boundedFamily U) (hV : boundedFamily V)
    (hQ : joint Q) (hR : joint R) : boundedFamily (second A U V Q R) :=
  (hV.add ((boundedFamily.mul hR hA).add (boundedFamily.mul hQ hU))).add
    (boundedFamily.mul hQ (first_bounded hA hU hQ))

def derivativeCost (C D : ℝ) := C + 3*(2^8*D)*C + (2^8*D)^2*C

variable {C D p : ℝ} {S : Set Plane} {W : Plane → ℝ}

theorem derivativeCost.le (hC : 0 ≤ C) (hD : 0 ≤ D) : C ≤ derivativeCost C D := by
  unfold derivativeCost
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem derivativeCost.first (hC : 0 ≤ C) (hD : 0 ≤ D) (hp : 1 ≤ p) :
    C*p+2^8*D*C ≤ derivativeCost C D*p := by
  have h₁ : C+2^8*D*C ≤ derivativeCost C D := by
    unfold derivativeCost
    nlinarith only [show 0 ≤ D*C by positivity,show 0 ≤ D^2*C by positivity]
  have h₂ := le_mul_of_one_le_right (by positivity : 0 ≤ 2^8*D*C) hp
  refine (add_le_add le_rfl h₂).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans hp)

theorem derivativeCost.second (hC : 0 ≤ C) (hD : 0 ≤ D) (hp : 1 ≤ p) :
    C*p^2 + (2^8*D*C + 2^8*D*(C*p)) + 2^8*D*(C*p + 2^8*D*C) ≤ derivativeCost C D*p^2 := by
  have hp₁ := le_self_pow₀ hp (by decide : 2 ≠ (0:ℕ))
  have hp₂ := hp.trans hp₁
  have h₁ := mul_le_mul_of_nonneg_left hp₂ (show 0 ≤ D*C by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hp₁ (show 0 ≤ D*C by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hp₂ (show 0 ≤ D^2*C by positivity)
  unfold derivativeCost
  nlinarith only [h₁,h₂,h₃]

theorem derivative_sym {A U V Q R : Scalar}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hp : 1 ≤ p) (hw : ∀ z ∈ S, 1 ≤ W z)
    (hA : Sym S W 0 C 8 A) (hU : Sym S W 0 (C*p) 8 U) (hV : Sym S W 0 (C*p^2) 8 V)
    (hQ : Sym S W 2 D 8 Q) (hR : Sym S W 2 D 8 R) :
    Sym S W 4 (derivativeCost C D) 8 A ∧
    Sym S W 4 (derivativeCost C D*p) 8 (first A U Q) ∧
    Sym S W 4 (derivativeCost C D*p^2) 8 (second A U V Q R) := by
  have h₁ : Sym S W 2 (C*p+2^8*D*C) 8 (first A U Q) :=
    (hU.mono hw (by norm_num) (by positivity) le_rfl).add (hQ.mul hA hw hD hC)
  have h₂ : Sym S W 4 (C*p^2+(2^8*D*C+2^8*D*(C*p))+2^8*D*(C*p+2^8*D*C))
      8 (second A U V Q R) :=
    ((hV.mono hw (by norm_num) (by positivity) le_rfl).add
      (((hR.mul hA hw hD hC).add (hQ.mul hU hw hD (by positivity))).mono hw
        (by norm_num) (by positivity) le_rfl)).add (hQ.mul h₁ hw hD (by positivity))
  exact ⟨hA.mono hw (by norm_num) hC (derivativeCost.le hC hD),
    h₁.mono hw (by norm_num) (by positivity) (derivativeCost.first hC hD hp),
    h₂.mono hw le_rfl (by positivity) (derivativeCost.second hC hD hp)⟩

theorem first_support {A U : Scalar} (hA : tsupport A ⊆ S) (hU : tsupport U ⊆ S)
    (Q : Scalar) : tsupport (first A U Q) ⊆ S :=
  (tsupport_add _ _).trans (union_subset hU (tsupport_mul_subset_right.trans hA))

theorem second_support {A U V : Scalar} (hA : tsupport A ⊆ S) (hU : tsupport U ⊆ S)
    (hV : tsupport V ⊆ S) (Q R : Scalar) : tsupport (second A U V Q R) ⊆ S :=
  (tsupport_add _ _).trans (union_subset ((tsupport_add _ _).trans
    (union_subset hV ((tsupport_add _ _).trans (union_subset
      (tsupport_mul_subset_right.trans hA) (tsupport_mul_subset_right.trans hU)))))
    (tsupport_mul_subset_right.trans (first_support hA hU Q)))

end Flandrin.OpposingTemporal.Stationary
