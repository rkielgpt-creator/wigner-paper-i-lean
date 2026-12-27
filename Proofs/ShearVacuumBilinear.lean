module
public import ShearVacuumDecay
@[expose] public section
/-! Both orders of integration are valid for finite sums. -/
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Complex Filter FixedCount OpposingGlobal
open scoped Real
variable {d : ℕ} {ε : ℝ} {F G : PhysicalH d} {f g h : ℝ → ℂ}

theorem pair_integrable (ε : ℝ) (hF : IsSchwartzWave F) (hG : IsSchwartzWave G)
    (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (fun p : ℝ × ℝ => f p.1 * g p.2 * undampedForm ε p F G)
      (volume.prod volume) := by
  let C := ∫ z, ‖wignerPhase F G z‖ ∂phaseVolume d
  apply ((hf.norm.mul_prod hg.norm).mul_const C).mono'
  · exact (hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd).mul
      (undampedForm_meas ε F G).aestronglyMeasurable
  filter_upwards with p
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (undampedForm_bound ε hF hG p) (by positivity)

theorem pairing_add_right (ε : ℝ) (hF : IsSchwartzWave F) (hG : IsSchwartzWave G)
    (hf : Integrable f volume) (hg : Integrable g volume) (hh : Integrable h volume) :
    pairing ε F G f (g+h) = pairing ε F G f g + pairing ε F G f h := by
  simp only [pairing,Measure.volume_eq_prod,Pi.add_apply,mul_add,add_mul]
  exact integral_add (pair_integrable ε hF hG hf hg) (pair_integrable ε hF hG hf hh)

theorem pairing_add_left (ε : ℝ) (hF : IsSchwartzWave F) (hG : IsSchwartzWave G)
    (hf : Integrable f volume) (hg : Integrable g volume) (hh : Integrable h volume) :
    pairing ε F G (f+g) h = pairing ε F G f h + pairing ε F G g h := by
  simp only [pairing,Measure.volume_eq_prod,Pi.add_apply,add_mul]
  exact integral_add (pair_integrable ε hF hG hf hh) (pair_integrable ε hF hG hg hh)

def point (flip : Bool) (x y : ℝ) : ℝ × ℝ := if flip then (y,x) else (x,y)

def sliceForm (flip : Bool) (ε : ℝ) (F G : PhysicalH d) (g : ℝ → ℂ) (x : ℝ) :=
  ∫ y, g y * undampedForm ε (point flip x y) F G

def oriented (flip : Bool) (ε : ℝ) (F G : PhysicalH d) (f g : ℝ → ℂ) :=
  if flip then pairing ε F G g f else pairing ε F G f g

theorem oriented_iterated (flip : Bool) (ε : ℝ) (hF : IsSchwartzWave F) (hG : IsSchwartzWave G)
    (hf : Integrable f volume) (hg : Integrable g volume) :
    oriented flip ε F G f g = ∫ x, f x * sliceForm flip ε F G g x := by
  cases flip
  · simp only [oriented,Bool.false_eq_true,ite_false,pairing,Measure.volume_eq_prod]
    rw [integral_prod _ (pair_integrable ε hF hG hf hg)]
    simp only [sliceForm,point,Bool.false_eq_true,ite_false,mul_assoc,integral_const_mul]
  · simp only [oriented,ite_true,pairing,Measure.volume_eq_prod]
    rw [integral_prod_symm _ (pair_integrable ε hF hG hg hf)]
    simp only [sliceForm,point,ite_true,mul_comm (g _) (f _),mul_assoc,integral_const_mul]

theorem slice_even (flip : Bool) {w : ℝ} (hw : 0 < w) (hs : (2+ε^2)*w ≤ 1)
    {R : ℝ} (hR : 1 ≤ R) (n j : ℕ) (x : ℝ) (hF : IsSchwartzWave F) (hG : IsSchwartzWave G) :
    ‖sliceForm flip ε F G (evenLeg w R n j) x‖ ≤ decay d x * ‖G‖ * ‖F‖ := by
  let C := decay d x * ‖G‖ * ‖F‖
  have hC : 0 ≤ C := by unfold C decay; positivity
  have hi := (evenLeg_regular w R hR n j).norm.mul_const C
  apply le_trans (norm_integral_le_of_norm_le hi _)
  · rw [integral_mul_const]
    exact mul_le_of_le_one_left hC (evenLeg_mass hR w n j)
  filter_upwards with y
  rw [norm_mul]
  by_cases h : evenLeg w R n j y = 0
  · rw [h,norm_zero,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hk : |(2+ε^2)*(2*π*y)| ≤ 1 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2+ε^2)]
    exact (mul_le_mul_of_nonneg_left (evenLeg_support hw h) (by positivity)).trans hs
  cases flip
  · exact strip_x hk hF hG
  · exact strip_y hk hF hG

#print axioms slice_even
#print axioms oriented_iterated
end Flandrin.InverseCutoff
