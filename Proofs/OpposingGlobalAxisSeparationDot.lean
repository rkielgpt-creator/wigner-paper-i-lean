module
public import OpposingGlobalAssemblyDot

@[expose] public section

/-! Exact global geometric seam from Supplement §5.2: the narrow
caustic tube is separated uniformly from both original Cauchy axes.
Therefore sufficiently small fixed axis cutoffs have no intersection
with the tube. This is only a scalar support identity, not a local PV
or exterior estimate. -/
noncomputable section
namespace Flandrin.OpposingGlobal
open Wigner.Opposing.Tube
open MeasureTheory Set Filter

def tubeAxisGap (ε : ℝ) : ℝ := (2*ε*(2*shearB ε+2+ε))⁻¹

theorem tubeAxisGap_pos {ε : ℝ} (hε : 0 < ε) : 0 < tubeAxisGap ε := by
  have hb := shearB_one_le ε
  unfold tubeAxisGap
  positivity

theorem axis_separation {ε δ : ℝ} (hε : 0 < ε) (hδ : δ≤1/(16*shearB ε))
    (p : ℝ × ℝ) (hp : absoluteTubeCond ε δ p) :
    tubeAxisGap ε ≤ |angularAxisX ε p| ∧ tubeAxisGap ε ≤ |angularAxisY ε p| := by
  let b := shearB ε
  let U := 1+|p.1|
  let C := 2*b+2+ε
  have hb : 1≤b := shearB_one_le ε
  have hb0 : 0<b := zero_lt_one.trans_le hb
  have hU : 0 < U := by dsimp [U]; positivity
  have hU1 : 1≤U := by dsimp [U]; linarith [abs_nonneg p.1]
  have hC : 0<C := by dsimp [C]; positivity
  have ht : abs (|p.2| - center b |p.1|) ≤ 1/(16*b) := by
    rw [center_abs_eq]
    exact hp.trans hδ
  obtain ⟨_,herr⟩ := tube_square_error hb (abs_nonneg p.1) ht
  rw [sq_abs,center_abs_eq,center_sq hb0.le] at herr
  have herr' := (abs_le.mp herr).1
  have he : ε^2 = 4*(b-1) := by unfold b shearB; ring
  have hgap : U^2 ≤ p.2^2-ε^2*p.1^2 := by
    have heq : p.2^2-ε^2*p.1^2 = 4+4*p.1^2+(p.2^2-4*(1+b*p.1^2)) := by
      rw [he]; ring
    rw [heq]
    dsimp [U]
    nlinarith only [herr',sq_nonneg (|p.1|-1),sq_abs p.1,sq_nonneg p.1]
  have hS : |p.2|+ε*|p.1| ≤ C*U := by
    have hg := tube_t_growth hδ p hp
    have ha : ε*|p.1|≤ε*U := mul_le_mul_of_nonneg_left (by dsimp [U]; linarith) hε.le
    dsimp [C] at *
    linarith
  let a := |p.2|-ε*|p.1|
  let s := |p.2|+ε*|p.1|
  have hs : 0≤s := by unfold s; positivity
  have hprod : U^2≤a*s := by
    have hsq : a*s=p.2^2-ε^2*p.1^2 := by
      unfold a s
      rw [mul_comm,← sq_sub_sq,mul_pow,sq_abs,sq_abs]
    rwa [hsq]
  have ha : 0<a := by
    by_contra! h
    have hn := mul_nonpos_of_nonpos_of_nonneg h hs
    nlinarith only [hprod,hn,sq_pos_of_ne_zero hU.ne']
  have h' : U^2≤a*(C*U) := hprod.trans (mul_le_mul_of_nonneg_left hS ha.le)
  have hdiv : U≤a*C := by
    apply le_of_mul_le_mul_right _ hU
    nlinarith only [h']
  have hmin : C⁻¹≤a := by
    rw [inv_eq_one_div,div_le_iff₀ hC]
    exact hU1.trans hdiv
  have hx0 : |p.2/ε|≤|p.1+p.2/ε|+|p.1| := by
    calc
      _ = |(p.1+p.2/ε)-p.1| := by congr 1; ring
      _ ≤ _ := by simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (p.1+p.2/ε) 0 p.1
  have hy0 : |p.2/ε|≤|p.1-p.2/ε|+|p.1| := by
    calc
      _ = |p.1-(p.1-p.2/ε)| := by congr 1; ring
      _ ≤ |p.1|+|p.1-p.2/ε| := by simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le p.1 0 (p.1-p.2/ε)
      _ = _ := add_comm _ _
  rw [abs_div,abs_of_pos hε] at hx0 hy0
  have hx : a≤2*ε*|angularAxisX ε p| := by
    unfold angularAxisX
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := (div_le_iff₀ hε).mp hx0
    dsimp [a]
    nlinarith only [h]
  have hy : a≤2*ε*|angularAxisY ε p| := by
    unfold angularAxisY
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := (div_le_iff₀ hε).mp hy0
    dsimp [a]
    nlinarith only [h]
  have hgapExact : tubeAxisGap ε = C⁻¹/(2*ε) := by
    unfold tubeAxisGap C b
    field_simp [hε.ne',hC.ne'] <;> ring
  rw [hgapExact]
  constructor
  · apply (div_le_iff₀ (by positivity : 0<2*ε)).2
    simpa only [mul_comm] using hmin.trans hx
  · apply (div_le_iff₀ (by positivity : 0<2*ε)).2
    simpa only [mul_comm] using hmin.trans hy

theorem local_masks_vanish_in_tube {ε δ wide narrow : ℝ} (hε : 0 < ε)
    (hδ : δ≤1/(16*shearB ε)) (hw : 0 < wide) (hn : 0 < narrow)
    (hwn : narrow≤wide/2) (hwgap : wide≤tubeAxisGap ε) (p : ℝ × ℝ)
    (hp : absoluteTubeCond ε δ p) :
    smallSquareMask ε hw p=0 ∧ residualXMask ε hw hn p=0 ∧ residualYMask ε hw hn p=0 := by
  obtain ⟨hx,hy⟩ := axis_separation hε hδ p hp
  have hxw := centeredBump_zero hw (angularAxisX ε p) (hwgap.trans hx)
  have hyw := centeredBump_zero hw (angularAxisY ε p) (hwgap.trans hy)
  have hnw : narrow≤wide := by linarith
  have hxn := centeredBump_zero hn (angularAxisX ε p) (hnw.trans (hwgap.trans hx))
  have hyn := centeredBump_zero hn (angularAxisY ε p) (hnw.trans (hwgap.trans hy))
  simp [smallSquareMask,residualXMask,residualYMask,hxw,hyw,hxn,hyn]

/-- Exact equalities permit local estimates with no additional χ
multiplier on the two Cauchy axes and the small square. -/
theorem off_local_masks_equal {ε δ wide narrow : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hδwidth : δ≤1/(16*shearB ε)) (hw : 0 < wide) (hn : 0 < narrow)
    (hwn : narrow≤wide/2) (hwgap : wide≤tubeAxisGap ε) :
    offSmallPiece ε hδ hw = smallSquareMask ε hw ∧
      offXPiece ε hδ hw hn = residualXMask ε hw hn ∧
        offYPiece ε hδ hw hn = residualYMask ε hw hn := by
  have h (p : ℝ × ℝ) :
      offSmallPiece ε hδ hw p = smallSquareMask ε hw p ∧
      offXPiece ε hδ hw hn p = residualXMask ε hw hn p ∧
      offYPiece ε hδ hw hn p = residualYMask ε hw hn p := by
    by_cases hp : absoluteTubeCond ε δ p
    · obtain ⟨hL,hX,hY⟩ := local_masks_vanish_in_tube hε hδwidth hw hn hwn hwgap p hp
      simp [offSmallPiece,offXPiece,offYPiece,hL,hX,hY]
    · have he : globalTubeMask ε hδ p=0 := tubeMask_support ε hδ p (le_of_lt (lt_of_not_ge hp))
      simp [offSmallPiece,offXPiece,offYPiece,globalOffTubeMask,he]
  exact ⟨funext (fun p=>(h p).1),funext (fun p=>(h p).2.1),funext (fun p=>(h p).2.2)⟩

theorem opposing_uniform_from_unmasked_local_and_tube {d n : ℕ} (hd : 0 < d)
    (h4 : d+n=4) (hn₂ : n≤2) {ε δ wide narrow : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hδwidth : δ≤1/(16*shearB ε))
    (hw : 0 < wide) (hn : 0 < narrow) (hwn : narrow≤wide/2) (hwgap : wide≤tubeAxisGap ε)
    (hL : LocalMaskedBound d ε (smallSquareMask ε hw))
    (hX : LocalMaskedBound d ε (residualXMask ε hw hn))
    (hY : LocalMaskedBound d ε (residualYMask ε hw hn))
    (hT : WeightedTubeBound ε hδ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0<R,
      ‖Flandrin.InverseCutoff.paperCutOperator (d:=d) ε hR‖≤C := by
  obtain ⟨heL,heX,heY⟩ := off_local_masks_equal hε hδ hδwidth hw hn hwn hwgap
  exact opposing_uniform_from_local_and_tube hd h4 hn₂ hε hδ hδwidth hw hn hwn
    (heL.symm ▸ hL) (heX.symm ▸ hX) (heY.symm ▸ hY) hT

#print axioms axis_separation
#print axioms off_local_masks_equal
#print axioms opposing_uniform_from_unmasked_local_and_tube
end Flandrin.OpposingGlobal
