module
public import OpposingExtModel

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Ext
open Real Set Filter Flandrin.OpposingCutoff.Small Flandrin.OpposingShell
open Flandrin.OpposingTemporal.Stationary.Low
open scoped Real ContDiff Topology

def total (X Y : Four) := 1+‖X‖^2+‖Y‖^2

def data (X Y : Four) : Geom :=
  let H := total X Y
  (H⁻¹,‖X‖^2/H,‖Y‖^2/H,scalarProd (coord X) (coord Y)/H)

theorem total_pos (X Y : Four) : 0 < total X Y := by unfold total; positivity

theorem data_mem (X Y : Four) : data X Y ∈ Metric.closedBall (0:Geom) 1 := by
  have ht := total_pos X Y
  have hm := squareNorm_nonneg (fun i => 1*coord X i+(-1:ℝ)*coord Y i)
  have hp := squareNorm_nonneg (fun i => 1*coord X i+(1:ℝ)*coord Y i)
  rw [squareNorm_mix,coord_square,coord_square] at hm hp
  simp only [Metric.mem_closedBall,dist_zero_right,data,Prod.norm_def,Real.norm_eq_abs,max_le_iff]
  rw [abs_of_pos (inv_pos.mpr ht),abs_of_nonneg (div_nonneg (sq_nonneg _) ht.le),
    abs_of_nonneg (div_nonneg (sq_nonneg _) ht.le),abs_div,abs_of_pos ht,
    div_le_one ht,div_le_one ht,div_le_one ht,abs_le]
  have hh : 1 ≤ total X Y := by unfold total; linarith [sq_nonneg ‖X‖,sq_nonneg ‖Y‖]
  exact ⟨inv_le_one_of_one_le₀ hh,by unfold total; linarith [sq_nonneg ‖Y‖],
    by unfold total; linarith [sq_nonneg ‖X‖],
    by unfold total; linarith [sq_nonneg ‖X‖,sq_nonneg ‖Y‖],
    by unfold total; linarith [sq_nonneg ‖X‖,sq_nonneg ‖Y‖]⟩

theorem slope_base {b z : ℝ} (hb : 1 ≤ b) (hz : z ∈ band) (g : Geom) :
    slope b ((0,g),z) = g.1 - deriv (timeA b (0,0)) z * g.2.1 -
      deriv (timeC b (0,0)) z * g.2.2.1 := by
  have hb' := zero_lt_one.trans_le hb
  have hz' := lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/8) hz.1
  have ha : DifferentiableAt ℝ (timeA b (0,0)) z :=
    (bandDz_actual hb' .lowFirst (normalizedDomain_base hb' hz')).differentiableAt
  have hc : DifferentiableAt ℝ (timeC b (0,0)) z :=
    (bandDz_actual hb' .lowSecond (normalizedDomain_base hb' hz')).differentiableAt
  have hh := (((hasDerivAt_id' z).mul_const g.1).sub (ha.hasDerivAt.mul_const g.2.1)).sub
    (hc.hasDerivAt.mul_const g.2.2.1)
  rw [one_mul] at hh
  unfold slope
  apply HasDerivAt.deriv
  apply hh.congr_of_eventuallyEq
  have hsq : 1/8 < z^2 := by nlinarith only [hz.1,sq_nonneg (z-3/8)]
  filter_upwards [Ioi_mem_nhds hz', (continuousAt_id.pow 2).eventually (lt_mem_nhds hsq)] with t ht ht'
  have ht₀ : 0 < t := ht
  have hu : 1/8 ≤ |t^2| := le_trans (show 1/8 < t^2 from ht').le (le_abs_self _)
  obtain ⟨he,hf⟩ := low_base_values hb' ht₀
  simp only [Pi.sub_apply,phase,quadP,quadTerm,quadB,move,Wide.drift,Prod.fst_zero,Prod.snd_zero,
    zero_mul,mul_zero,zero_div,zero_pow (by norm_num : 2 ≠ 0),zero_add,add_zero,
    Wide.reciprocal_eq (by norm_num) hu,timeA,timeC,he,hf]
  field_simp
  ring

def gap (μ : ℝ) := min (1/2) (μ/2)

theorem exterior_gap {e δ μ A a R s T d u v z : ℝ}
    (w : RetainedWindows e δ μ A a R s T d u v) (hz : z ∈ band)
    (X Y : Four) (hm : exteriorMask s a R T Y X ≠ 0) :
    gap μ < |slope (shearB e) ((0,data X Y),z)| := by
  have hδ := w.window.initial.band.radius
  have hp := disk_mem (le_refl 0) hδ.le (by rw [abs_zero]; exact hδ.le : |(0:ℝ)| ≤ δ)
  have hn := w.exterior hp (show z ∈ times from ⟨by linarith only [hz.1],hz.2⟩) X Y hm
  have ht := total_pos X Y
  rw [slope_base (shear_pos e) hz]
  unfold data
  dsimp only
  rw [← one_div,← mul_div_assoc,← mul_div_assoc,← sub_div,← sub_div,abs_div,
    abs_of_pos ht,lt_div_iff₀ ht]
  exact lt_of_not_ge hn

#print axioms total_pos
#print axioms data_mem
#print axioms slope_base
#print axioms exterior_gap
end Wigner.Opposing.Tube.Ext
