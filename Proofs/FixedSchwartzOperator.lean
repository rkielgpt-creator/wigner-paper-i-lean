module
public import FixedSchwartzRiesz
public import FixedSchwartzBoolean
public import FixedSchwartzWave
public import HermitianCut

@[expose] public section

/-! Self-adjointness, existence and uniqueness of the bounded physical
operator on the full L² space, with the Wigner identity on Schwartz tests. -/

noncomputable section
namespace Flandrin.FixedCount
open Complex MeasureTheory Filter Set
open scoped SchwartzMap ComplexConjugate ComplexInnerProductSpace

variable {m : ℕ}

def testInclusion (m : ℕ) : 𝓢(Vec m,ℂ) →ₗ[ℂ] PhysicalH m :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume).toLinearMap

theorem testInclusion_dense (m : ℕ) : DenseRange (testInclusion m) :=
  SchwartzMap.denseRange_toLpCLM (E:=Vec m) (F:=ℂ) (p:=2) (μ:=volume) (by simp)

def cutSesq (E : Set (PhaseX m)) :
    𝓢(Vec m,ℂ) →ₗ⋆[ℂ] 𝓢(Vec m,ℂ) →ₗ[ℂ] ℂ := by
  let e := testInclusion m
  let K (u v : 𝓢(Vec m,ℂ)) := ∫ x in E, wignerPhase (e v) (e u) x ∂phaseVolume m
  have hi (u v : 𝓢(Vec m,ℂ)) :
      Integrable (wignerPhase (e v) (e u)) ((phaseVolume m).restrict E) :=
    (schwartz_wignerPhase_integrable v u).restrict
  refine LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) K ?_ ?_ ?_ ?_
  · intro u w v
    unfold K
    rw [map_add,← integral_add (hi u v) (hi w v)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [literalHilbert,map_add,inner_add_left,mul_add]
  · intro c u v
    unfold K
    rw [map_smul,smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [literalHilbert,map_smul,inner_smul_left]
    ring
  · intro u v w
    unfold K
    rw [map_add,← integral_add (hi u v) (hi u w)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [literalHilbert,inner_add_right,mul_add]
  · intro c u v
    unfold K
    rw [map_smul,RingHom.id_apply,smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [literalHilbert,inner_smul_right]
    ring

theorem cutSesq_symm (E : Set (PhaseX m)) (u v : 𝓢(Vec m,ℂ)) :
    conj (cutSesq E u v) = cutSesq E v u := by
  change conj (∫ x in E, wignerPhase (testInclusion m v) (testInclusion m u) x ∂phaseVolume m) =
    ∫ x in E, wignerPhase (testInclusion m u) (testInclusion m v) x ∂phaseVolume m
  rw [← integral_conj]
  exact integral_congr_ae (Eventually.of_forall (wigner_conj_swap _ _))

theorem schwartz_cut_operator (E : Set (PhaseX m)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f g : 𝓢(Vec m,ℂ),
      ‖∫ x in E, wignerPhase (f.toLp 2 volume) (g.toLp 2 volume) x ∂phaseVolume m‖ ≤
      C * ‖f.toLp 2 volume‖ * ‖g.toLp 2 volume‖) :
    ∃ L : PhysicalH m →L[ℂ] PhysicalH m, ‖L‖ ≤ C ∧ IsSelfAdjoint L ∧
      ∀ F G, IsSchwartzWave F → IsSchwartzWave G →
        (∫ x in E, wignerPhase F G x ∂phaseVolume m) = ⟪G,L F⟫ := by
  have hb (u v : 𝓢(Vec m,ℂ)) : ‖cutSesq E u v‖ ≤ C * ‖testInclusion m u‖ * ‖testInclusion m v‖ := by
    rw [mul_right_comm]
    exact h v u
  obtain ⟨L,hn,hs,he⟩ := bounded_hermitian_extension (testInclusion m)
    (testInclusion_dense m) (cutSesq E) hC hb (cutSesq_symm E)
  refine ⟨L,hn,hs,?_⟩
  rintro F G ⟨u,rfl⟩ ⟨v,rfl⟩
  exact he u v

theorem schwartz_cut_unique {E : Set (PhaseX m)} {A B : PhysicalH m →L[ℂ] PhysicalH m}
    (hA : ∀ F G, IsSchwartzWave F → IsSchwartzWave G →
        (∫ x in E, wignerPhase F G x ∂phaseVolume m) = ⟪G,A F⟫)
    (hB : ∀ F G, IsSchwartzWave F → IsSchwartzWave G →
        (∫ x in E, wignerPhase F G x ∂phaseVolume m) = ⟪G,B F⟫) : A = B := by
  let e := testInclusion m
  have hd : DenseRange e := testInclusion_dense m
  have hs (u) : IsSchwartzWave (e u) := ⟨u,rfl⟩
  apply DFunLike.coe_injective
  refine hd.equalizer A.continuous B.continuous ?_
  funext u
  apply ext_inner_left ℂ
  intro x
  have hi := hd.equalizer (g:=fun y => ⟪y,A (e u)⟫) (h:=fun y => ⟪y,B (e u)⟫)
    (by fun_prop) (by fun_prop) (funext fun v =>
      (hA _ _ (hs u) (hs v)).symm.trans (hB _ _ (hs u) (hs v)))
  exact congrFun hi x

namespace FlatData
variable {ι : Type*} [Fintype ι] {d n : ℕ} (D : FlatData ι n)
    (a : Fin d → ι → ℝ) (θ : ι → ℝ)

/-- Full normal-coordinate operator, conditional on the scalar estimate
for all subcollections. Its representation uses the physical Wigner
integral on every pair with Schwartz representatives. -/
theorem schwartz_boolean_operator
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ S : Finset ι, ScalarEstimate (↥S) (Fin d) B)
    (ha : ∀ j i, 0 ≤ a j i) (φ : (ι → Bool) → Prop) :
    ∃ L : PhysicalH (d+n) →L[ℂ] PhysicalH (d+n),
      ‖L‖ ≤ 4^Fintype.card ι * B ∧ IsSelfAdjoint L ∧
      ∀ F G, IsSchwartzWave F → IsSchwartzWave G →
        (∫ x in D.normalPattern a θ φ, wignerPhase F G x ∂phaseVolume (d+n)) = ⟪G,L F⟫ :=
  schwartz_cut_operator _ (by positivity) (D.schwartz_boolean_bound a θ hB h ha φ)

#print axioms schwartz_boolean_operator
end FlatData
#print axioms testInclusion_dense
#print axioms schwartz_cut_operator
#print axioms schwartz_cut_unique
end Flandrin.FixedCount

