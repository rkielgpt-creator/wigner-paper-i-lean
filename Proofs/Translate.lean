module
public import Rotation
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Filter
open scoped ComplexInnerProductSpace
noncomputable section
def posShift {d:ℕ} (b:Xspace d) : PhysicalH d→ₗᵢ[ℂ]PhysicalH d :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x=>b+x) (measurePreserving_add_left volume b)
theorem posShift_ae {d:ℕ} (b:Xspace d) (F:PhysicalH d) :
    posShift b F=ᵐ[volume](fun x=>F (b+x)) := Lp.coeFn_compMeasurePreserving F (measurePreserving_add_left volume b)
theorem posShift_inverse {d:ℕ} (b:Xspace d) (F:PhysicalH d) : posShift b (posShift (-b) F)=F := by
  apply Lp.ext
  filter_upwards [posShift_ae b (posShift (-b) F),(measurePreserving_add_left volume b).quasiMeasurePreserving.ae (posShift_ae (-b) F)] with x hx hy
  rw [hx,hy]; simp
def posUnit {d:ℕ} (b:Xspace d) : PhysicalH d≃ₗᵢ[ℂ]PhysicalH d :=
  LinearIsometryEquiv.ofSurjective (posShift b) (fun F=>⟨_,posShift_inverse b F⟩)
theorem wigner_posShift {d:ℕ} (b:Xspace d) (F G:PhysicalH d) (q p:Xspace d) :
    wignerN (posUnit b F) (posUnit b G) q p=wignerN F G (b+q) p := by
  change wignerN (posShift b F) (posShift b G) q p=_
  calc
    _=wignerN (fun x=>F (b+x)) (fun x=>G (b+x)) q p := by
      rw [wigner_hilbert _ _ _ _ EventuallyEq.rfl EventuallyEq.rfl,wigner_hilbert _ _ _ _ (posShift_ae b F) (posShift_ae b G)]
    _=_ := by
      unfold wignerN
      apply congrArg (fun t:ℂ=>(1/(2*(Real.pi:ℂ)))^d*t); apply integral_congr_ae; apply Eventually.of_forall; intro u
      have hp : b+(fun i=>q i+u i/2)=(fun i=>(b+q) i+u i/2) := by ext i; change b i+(q i+u i/2)=(b i+q i)+u i/2; ring
      have hm : b+(fun i=>q i-u i/2)=(fun i=>(b+q) i-u i/2) := by ext i; change b i+(q i-u i/2)=(b i+q i)-u i/2; ring
      dsimp only; rw [hp,hm]
theorem wigner_invTurn {d:ℕ} (F G:PhysicalH d) (q p:Xspace d) :
    wignerN ((quarterTurn d).symm F) ((quarterTurn d).symm G) q p=wignerN F G (-p) q := by
  simpa using (wigner_quarterTurn ((quarterTurn d).symm F) ((quarterTurn d).symm G) (-p) q).symm
def momUnit {d:ℕ} (c:Xspace d) : PhysicalH d≃ₗᵢ[ℂ]PhysicalH d :=
  ((quarterTurn d).trans (posUnit (-c))).trans (quarterTurn d).symm
theorem wigner_momShift {d:ℕ} (c:Xspace d) (F G:PhysicalH d) (q p:Xspace d) :
    wignerN (momUnit c F) (momUnit c G) q p=wignerN F G q (c+p) := by
  unfold momUnit; simp only [LinearIsometryEquiv.trans_apply,wigner_invTurn,wigner_posShift,wigner_quarterTurn,neg_add_rev,neg_neg,add_comm p c]
def phaseShift {d:ℕ} (b c:Xspace d) : PhysicalH d≃ₗᵢ[ℂ]PhysicalH d := (posUnit b).trans (momUnit c)
theorem wigner_phaseShift {d:ℕ} (b c:Xspace d) (F G:PhysicalH d) (q p:Xspace d) :
    wignerN (phaseShift b c F) (phaseShift b c G) q p=wignerN F G (b+q) (c+p) := by
  simp only [phaseShift,LinearIsometryEquiv.trans_apply,wigner_momShift,wigner_posShift]
#print axioms wigner_phaseShift
end
end Flandrin
