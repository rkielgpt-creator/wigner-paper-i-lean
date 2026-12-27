module
public import Chirp
public import Weyl

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Filter
open scoped ComplexConjugate ComplexInnerProductSpace BigOperators
noncomputable section
theorem phI_unit (t:ℝ) : ‖phI t‖=1 := by simp [phI,Complex.norm_exp,Complex.mul_re]
theorem chirp_mem {d:ℕ} (B:Fin d→Fin d→ℝ) (g:PhysicalH d) : MemLp (rawChirp B g) 2 volume := by
  apply (memLp_congr_norm _ (Lp.memLp g).aestronglyMeasurable _).mpr (Lp.memLp g)
  · exact ((by unfold phI qB; fun_prop : Continuous (fun x=>phI (qB B x/2))).stronglyMeasurable.mul (Lp.stronglyMeasurable g)).aestronglyMeasurable
  · exact Eventually.of_forall (fun x=>by simp [rawChirp,phI_unit])
def chirpVec {d:ℕ} (B:Fin d→Fin d→ℝ) (g:PhysicalH d) : PhysicalH d := (chirp_mem B g).toLp _
theorem chirp_ae {d:ℕ} (B:Fin d→Fin d→ℝ) (g:PhysicalH d) : chirpVec B g =ᵐ[volume] rawChirp B g := (chirp_mem B g).coeFn_toLp
def chirpIso {d:ℕ} (B:Fin d→Fin d→ℝ) : PhysicalH d→ₗᵢ[ℂ]PhysicalH d where
  toFun := chirpVec B
  map_add' g h := by
    apply Lp.ext
    filter_upwards [chirp_ae B (g+h),chirp_ae B g,chirp_ae B h,Lp.coeFn_add g h,Lp.coeFn_add (chirpVec B g) (chirpVec B h)] with x h1 h2 h3 h4 h5
    rw [h1,h5,Pi.add_apply,h2,h3]; simp only [rawChirp,h4,Pi.add_apply,mul_add]
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [chirp_ae B (c•g),chirp_ae B g,Lp.coeFn_smul c g,Lp.coeFn_smul c (chirpVec B g)] with x h1 h2 h3 h4
    simp only [RingHom.id_apply]; rw [h1,h4,Pi.smul_apply,h2]; simp [rawChirp,h3,mul_left_comm]
  norm_map' g := by
    apply Lp.norm_eq_norm_of_ae_eq
    filter_upwards [chirp_ae B g] with x hx
    simp [hx,rawChirp,phI_unit]
theorem chirp_neg (B:Fin d→Fin d→ℝ) (F:PhysicalH d) : chirpIso B (chirpIso (-B) F)=F := by
  apply Lp.ext
  filter_upwards [chirp_ae B (chirpIso (-B) F),chirp_ae (-B) F] with x hx hy
  change chirpVec B (chirpIso (-B) F) x=_; rw [hx]
  change phI (qB B x/2) * chirpVec (-B) F x=_
  rw [hy]; unfold rawChirp
  have he : qB (-B) x= -(qB B x) := by simp [qB,Finset.sum_neg_distrib]
  rw [he,←mul_assoc,←phI_add,show qB B x/2 + -qB B x/2=0 by ring]; simp [phI]
def chirpUnitary {d:ℕ} (B:Fin d→Fin d→ℝ) : PhysicalH d≃ₗᵢ[ℂ]PhysicalH d :=
  LinearIsometryEquiv.ofSurjective (chirpIso B) (fun f=>⟨_,chirp_neg B f⟩)
theorem wigner_chirp_hilbert {d:ℕ} (B:Fin d→Fin d→ℝ) (hB:∀i j,B i j=B j i)
    (F G:PhysicalH d) (q p:Xspace d) :
    wignerN (chirpUnitary B F) (chirpUnitary B G) q p=wignerN F G q (p-Bvec B q) := by
  change wignerN (chirpVec B F) (chirpVec B G) q p=_
  calc
    _ = wignerN (rawChirp B F) (rawChirp B G) q p := by
      rw [wigner_hilbert _ _ (chirpVec B F) (chirpVec B G) EventuallyEq.rfl EventuallyEq.rfl,
        wigner_hilbert _ _ _ _ (chirp_ae B F) (chirp_ae B G)]
    _ = _ := wigner_chirp_raw B hB F G q p
#print axioms wigner_chirp_hilbert
end
end Flandrin
