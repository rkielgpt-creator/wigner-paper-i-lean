module
public import WignerSupplementOneParameterActualVariableRankFrameDot
public import WignerOpposingTubeAffineSliceDot
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set
open scoped Topology BigOperators ContDiff

/-- The ordinary time slice of the joint scale/time/parameter
coefficient has isometric free direction. The scale and parameter,
and later the selected frame, are held fixed. -/
def oneParamBodyTimeIsoDot : ℝ →ₗᵢ[ℝ] (ℝ×(ℝ×ℝ)) where
  toLinearMap :=
    { toFun := fun t => (0,(t,0))
      map_add' := by intro t s; simp
      map_smul' := by intro c t; simp }
  norm_map' := by
    intro t
    change max ‖(0:ℝ)‖ (max ‖t‖ ‖(0:ℝ)‖) = ‖t‖
    simp

theorem oneParamBodyTimeIso_translate_dot (δ y t : ℝ) :
    (δ,(0,y)) + oneParamBodyTimeIsoDot t = (δ,(t,y)) := by
  change (δ+0,(0+t,y+0)) = _
  simp

section Local
variable {m : ℕ} {f : ℝ → ℝ → Fin m → ℝ} {p : ℝ}
    {B : (Fin m→ℝ) →L[ℝ] (Fin m→ℝ) →L[ℝ] (Fin m→ℝ)}
    (A : OneParamWordBodyChartDot f p B) (δ x : ℝ)

abbrev oneParamWordPointFrameDot :=
  OneParamFiniteSpanFrameDot (oneParamWordBodyChartScaledColumnDot A δ x)

abbrev oneParamWordPointRankDot :=
  oneParamFiniteSpanRankDot (oneParamWordBodyChartScaledColumnDot A δ x)

/-- The literal normalized left body expressed in the chosen
pointwise maximal-volume frame. The original jointly analytic
coefficients are used, with no derivative of the moving frame. -/
def oneParamNormalizedBodyInFrameDot (F : oneParamWordPointFrameDot A δ x) (t : ℝ) :
    Fin (oneParamWordPointRankDot A δ x) → ℝ :=
  ∑ k : A.table.indices,A.coeff k δ t (x-p) • F.coord k

/-- The actual selected-frame bracket coefficients from the
intrinsic scaled word table and actual original frame coordinates. -/
def oneParamNormalizedBracketInFrameDot (F : oneParamWordPointFrameDot A δ x)
    (i j : Fin (oneParamWordPointRankDot A δ x)) :
    Fin (oneParamWordPointRankDot A δ x) → ℝ :=
  ∑ k : A.table.indices,oneParamBracketScaledCoeffDot A.table δ (F.pick i) (F.pick j) k x • F.coord k

theorem oneParamNormalizedBodyInFrame_reconstruct_dot (F : oneParamWordPointFrameDot A δ x)
    (hδ : δ ∈ Icc (0:ℝ) 1) {t : ℝ} (ht : |t| ≤ A.radius) (hx : |x-p| ≤ A.radius) :
    oneParamFrameSynthesisDot (oneParamWordBodyChartScaledColumnDot A δ x) F.pick
      (oneParamNormalizedBodyInFrameDot A δ x F t) = δ • f (δ*t) x := by
  unfold oneParamNormalizedBodyInFrameDot
  rw [map_sum]
  simp only [map_smul,F.reconstruct]
  funext l
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,oneParamWordBodyChartScaledColumnDot]
  have h := A.identity δ hδ t (x-p) ht hx l
  simpa only [sub_add_cancel] using h.symm

theorem oneParamNormalizedBracketInFrame_reconstruct_dot (F : oneParamWordPointFrameDot A δ x)
    (hx : x ∈ Metric.closedBall p A.table.radius) (i j : Fin (oneParamWordPointRankDot A δ x)) :
    oneParamFrameSynthesisDot (oneParamWordBodyChartScaledColumnDot A δ x) F.pick
      (oneParamNormalizedBracketInFrameDot A δ x F i j) =
      B (oneParamWordBodyChartScaledColumnDot A δ x (F.pick i))
        (oneParamWordBodyChartScaledColumnDot A δ x (F.pick j)) := by
  unfold oneParamNormalizedBracketInFrameDot
  rw [map_sum]
  simp only [map_smul,F.reconstruct]
  exact (oneParamWordBodyChart_scaled_bracket_dot A δ (F.pick i) (F.pick j) hx).symm

/-- Actual normalized bracket coefficients are bounded by the
finite number of the same original selected columns times the
true scaled analytic table cap. The frame is fixed at this point;
only its original-column coordinates bounded by one are used. -/
theorem oneParamNormalizedBracketInFrame_norm_le_dot (F : oneParamWordPointFrameDot A δ x)
    (i j : Fin (oneParamWordPointRankDot A δ x)) {M : ℝ} (hM : 0≤M)
    (h : ∀ k : A.table.indices,
      ‖oneParamBracketScaledCoeffDot A.table δ (F.pick i) (F.pick j) k x‖≤M) :
    ‖oneParamNormalizedBracketInFrameDot A δ x F i j‖≤(Fintype.card A.table.indices:ℝ)*M := by
  unfold oneParamNormalizedBracketInFrameDot
  calc
    _ ≤ ∑ k : A.table.indices,
        ‖oneParamBracketScaledCoeffDot A.table δ (F.pick i) (F.pick j) k x • F.coord k‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _k : A.table.indices,M := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_smul]
      simpa only [mul_one] using mul_le_mul (h k) (F.coord_bound k) (norm_nonneg _) hM
    _ = _ := by simp [nsmul_eq_mul]

/-- Uniform ordinary time-jet cap of the exact normalized body.
Use the already native generic local affine-isometry restriction
on each joint scalar coefficient, then a finite sum of fixed frame
coordinates of norm at most one. No frame derivative appears. -/
theorem oneParamNormalizedBodyInFrame_jet_le_dot (F : oneParamWordPointFrameDot A δ x)
    (n : ℕ) (hδ : δ ∈ Icc (0:ℝ) 1) {t : ℝ} (ht : |t| ≤ A.radius) (hx : |x-p| ≤ A.radius)
    {M : ℝ} (h : ∀ k : A.table.indices,
      ‖iteratedFDeriv ℝ n (fun z : ℝ×(ℝ×ℝ) => A.coeff k z.1 z.2.1 z.2.2)
        (δ,(t,x-p))‖≤M) :
    ‖iteratedFDeriv ℝ n (oneParamNormalizedBodyInFrameDot A δ x F) t‖
      ≤(Fintype.card A.table.indices:ℝ)*M := by
  classical
  have hm : (δ,(t,x-p)) ∈ Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:ℝ×ℝ) A.radius := by
    refine ⟨hδ,?_⟩
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le ht hx
  have hScalar (k : A.table.indices) :
      ContDiffAt ℝ ∞ (fun s : ℝ => A.coeff k δ s (x-p)) t ∧
      ‖iteratedFDeriv ℝ n (fun s : ℝ => A.coeff k δ s (x-p)) t‖≤M := by
    have ha : ContDiffAt ℝ ∞ (fun z : ℝ×(ℝ×ℝ) => A.coeff k z.1 z.2.1 z.2.2)
        ((δ,(0,x-p))+oneParamBodyTimeIsoDot t) := by
      rw [oneParamBodyTimeIso_translate_dot]
      exact (A.analytic_neighborhood k _ hm).contDiffAt
    obtain ⟨hs,hj⟩ := Wigner.Opposing.Tube.affineSlice_allJets_le_dot
      (δ,(0,x-p)) oneParamBodyTimeIsoDot ha
    refine ⟨?_,?_⟩
    · simpa only [oneParamBodyTimeIso_translate_dot] using hs
    · have h' : ‖iteratedFDeriv ℝ n (fun s : ℝ => A.coeff k δ s (x-p)) t‖≤
          ‖iteratedFDeriv ℝ n (fun z : ℝ×(ℝ×ℝ) => A.coeff k z.1 z.2.1 z.2.2)
            (δ,(t,x-p))‖ := by
        simpa only [oneParamBodyTimeIso_translate_dot] using hj n
      exact h'.trans (h k)
  let a := fun k : A.table.indices => fun s : ℝ => A.coeff k δ s (x-p) • F.coord k
  have ha (k : A.table.indices) : ContDiffAt ℝ n (a k) t :=
    ((hScalar k).1.of_le (by simp)).smul contDiffAt_const
  have hEach (k : A.table.indices) : ‖iteratedFDeriv ℝ n (a k) t‖≤M := by
    let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (F.coord k)
    have hL : ‖L‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by
      intro s
      change ‖s • F.coord k‖≤1*‖s‖
      rw [norm_smul,one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (F.coord_bound k))
    have h' : ‖iteratedFDeriv ℝ n (a k) t‖ ≤
        ‖L‖*‖iteratedFDeriv ℝ n (fun s : ℝ => A.coeff k δ s (x-p)) t‖ :=
      L.norm_iteratedFDeriv_comp_left (hScalar k).1 (by simp)
    exact h'.trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (hScalar k).2)
  change ‖iteratedFDeriv ℝ n (fun s : ℝ => ∑ k : A.table.indices,a k s) t‖≤_
  rw [iteratedFDeriv_fun_sum_apply (f:=a) (u:=Finset.univ) (n:=n) (x:=t) (fun k _=>ha k)]
  calc
    _ ≤ ∑ k : A.table.indices,‖iteratedFDeriv ℝ n (a k) t‖ := norm_sum_le _ _
    _ ≤ ∑ _k : A.table.indices,M := Finset.sum_le_sum (fun k _=>hEach k)
    _ = _ := by simp [nsmul_eq_mul]

end Local

/-- Uniform pointwise normalized frames throughout the compact actual
parameter family. The chart and the frame are chosen before any
time derivative order, and the constants before all parameters and
scales. The frame rank and inverse determinant may vary freely;
the same selected original body and bracket coefficients give the
uniform normalized jets and genuine bracket constants. -/
theorem oneParamWordBodyChartCompact_uniform_frame_data_dot {m : ℕ}
    {f : ℝ → ℝ → Fin m → ℝ}
    {B : (Fin m→ℝ) →L[ℝ] (Fin m→ℝ) →L[ℝ] (Fin m→ℝ)}
    {K : Set ℝ} (A : OneParamWordBodyChartCompactCoverDot f B K) :
    ∃ C : ℕ→ℝ, (∀ n,0≤C n) ∧
      ∀ u ∈ K, ∃ p ∈ A.selected, ∀ x : ℝ, |x-u| ≤ A.radius →
        ∀ δ ∈ Icc (0:ℝ) 1, ∃ F : oneParamWordPointFrameDot (A.chart p) δ x,
          (∀ t : ℝ, |t|≤A.radius →
            oneParamFrameSynthesisDot (oneParamWordBodyChartScaledColumnDot (A.chart p) δ x) F.pick
              (oneParamNormalizedBodyInFrameDot (A.chart p) δ x F t) = δ • f (δ*t) x) ∧
          (∀ i j : Fin (oneParamWordPointRankDot (A.chart p) δ x),
            oneParamFrameSynthesisDot (oneParamWordBodyChartScaledColumnDot (A.chart p) δ x) F.pick
              (oneParamNormalizedBracketInFrameDot (A.chart p) δ x F i j) =
            B (oneParamWordBodyChartScaledColumnDot (A.chart p) δ x (F.pick i))
              (oneParamWordBodyChartScaledColumnDot (A.chart p) δ x (F.pick j))) ∧
          (∀ i j : Fin (oneParamWordPointRankDot (A.chart p) δ x),
            ‖oneParamNormalizedBracketInFrameDot (A.chart p) δ x F i j‖≤C 0) ∧
          ∀ n : ℕ, ∀ t : ℝ, |t|≤A.radius →
            ‖iteratedFDeriv ℝ n (oneParamNormalizedBodyInFrameDot (A.chart p) δ x F) t‖≤C n := by
  classical
  let N := ∑ p ∈ A.selected,(Fintype.card (A.chart p).table.indices:ℝ)
  let M (n : ℕ) := (A.jets n).choose
  have hM (n : ℕ) := (A.jets n).choose_spec
  have hN : 0≤N := Finset.sum_nonneg (fun _ _=>Nat.cast_nonneg _)
  refine ⟨fun n => N*M n,fun n=>mul_nonneg hN (hM n).1,?_⟩
  intro u hu
  obtain ⟨p,hp,_,hNear⟩ := A.cover u hu
  refine ⟨p,hp,?_⟩
  intro x hx δ hδ
  let D := A.chart p
  have hParam : |x-p.1|≤D.radius := hNear x hx
  have hHalf : D.radius/2≤D.radius := div_le_self D.radius_pos.le one_le_two
  have hr : A.radius≤D.radius := (A.radius_half p hp).trans hHalf
  have hBall : x ∈ Metric.closedBall p.1 D.table.radius := by
    rw [Metric.mem_closedBall,Real.dist_eq]
    exact hParam.trans D.radius_table
  have hCard : (Fintype.card D.table.indices:ℝ)≤N :=
    Finset.single_le_sum (fun q _ => (Nat.cast_nonneg (Fintype.card (A.chart q).table.indices) : (0:ℝ) ≤ _)) hp
  obtain ⟨F⟩ := oneParamWordBodyChart_pointwise_frame_dot D δ x
  refine ⟨F,?_,?_,?_,?_⟩
  · intro t ht
    exact oneParamNormalizedBodyInFrame_reconstruct_dot D δ x F hδ (ht.trans hr) hParam
  · intro i j
    exact oneParamNormalizedBracketInFrame_reconstruct_dot D δ x F hBall i j
  · intro i j
    have hCoeff (k : D.table.indices) :
        ‖oneParamBracketScaledCoeffDot D.table δ (F.pick i) (F.pick j) k x‖≤M 0 := by
      have hk := ((hM 0).2 p hp).2 δ hδ (F.pick i) (F.pick j) k x hBall
      refine le_trans ?_ hk
      rw [norm_iteratedFDeriv_zero]
    exact (oneParamNormalizedBracketInFrame_norm_le_dot D δ x F i j (hM 0).1 hCoeff).trans
      (mul_le_mul_of_nonneg_right hCard (hM 0).1)
  · intro n t ht
    have hm : (δ,(t,x-p.1)) ∈ Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:ℝ×ℝ) D.radius := by
      refine ⟨hδ,?_⟩
      rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      exact max_le (ht.trans hr) hParam
    have hCoeff (k : D.table.indices) :
        ‖iteratedFDeriv ℝ n (fun z : ℝ×(ℝ×ℝ) => D.coeff k z.1 z.2.1 z.2.2)
          (δ,(t,x-p.1))‖≤M n :=
      ((hM n).2 p hp).1 k _ hm
    exact (oneParamNormalizedBodyInFrame_jet_le_dot D δ x F n hδ (ht.trans hr) hParam hCoeff).trans
      (mul_le_mul_of_nonneg_right hCard (hM n).1)

#check oneParamBodyTimeIsoDot
#print axioms oneParamBodyTimeIsoDot
#check oneParamBodyTimeIso_translate_dot
#print axioms oneParamBodyTimeIso_translate_dot
#check oneParamNormalizedBodyInFrameDot
#print axioms oneParamNormalizedBodyInFrameDot
#check oneParamNormalizedBracketInFrameDot
#print axioms oneParamNormalizedBracketInFrameDot
#check oneParamNormalizedBodyInFrame_reconstruct_dot
#print axioms oneParamNormalizedBodyInFrame_reconstruct_dot
#check oneParamNormalizedBracketInFrame_reconstruct_dot
#print axioms oneParamNormalizedBracketInFrame_reconstruct_dot
#check oneParamNormalizedBracketInFrame_norm_le_dot
#print axioms oneParamNormalizedBracketInFrame_norm_le_dot
#check oneParamNormalizedBodyInFrame_jet_le_dot
#print axioms oneParamNormalizedBodyInFrame_jet_le_dot
#check oneParamWordBodyChartCompact_uniform_frame_data_dot
#print axioms oneParamWordBodyChartCompact_uniform_frame_data_dot

end Wigner.Supplement51.Parametric
