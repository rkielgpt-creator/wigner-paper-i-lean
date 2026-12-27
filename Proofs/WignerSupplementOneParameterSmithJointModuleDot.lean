module
public import WignerSupplementOneParameterBasisRealizationDot
public import WignerSupplementOneParameterJointAnalyticDivisionDot
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Module Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology BigOperators

/-- Transfer an actual common square to a product-space neighborhood. -/
theorem oneParam_square_eventually_dot {P : ℝ × ℝ → Prop} {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ x y : ℝ, |x| ≤ ρ → |y| ≤ ρ → P (x,y)) :
    ∀ᶠ z in 𝓝 (0:ℝ × ℝ), P z := by
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (0:ℝ × ℝ) hρ) ?_
  intro z hz
  have hnorm : ‖z‖ < ρ := by simpa only [Metric.mem_ball,dist_zero_right] using hz
  have hx : |z.1| ≤ ‖z‖ := by
    rw [← Real.norm_eq_abs,Prod.norm_def]
    exact le_max_left _ _
  have hy : |z.2| ≤ ‖z‖ := by
    rw [← Real.norm_eq_abs,Prod.norm_def]
    exact le_max_right _ _
  exact h z.1 z.2 (hx.trans hnorm.le) (hy.trans hnorm.le)

/-- Conversely, a product-space neighborhood contains one closed square. -/
theorem oneParam_eventually_square_dot {P : ℝ × ℝ → Prop}
    (h : ∀ᶠ z in 𝓝 (0:ℝ × ℝ), P z) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x y : ℝ, |x| ≤ ρ → |y| ≤ ρ → P (x,y) := by
  obtain ⟨ρ,hρ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  refine ⟨ρ,hρ,?_⟩
  intro x y hx hy
  apply hb
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le hx hy

/-- Actual chosen diagonal representative and centered-power factorization. -/
structure OneParamDiagonalDataDot (a : RealAnalyticGermDot 0) where
  rep : ℝ → ℝ
  repAnalytic : AnalyticAt ℝ rep 0
  repGerm : realAnalyticGermOfDot 0 rep repAnalytic = a
  order : ℕ
  unitRep : ℝ → ℝ
  unitAnalytic : AnalyticAt ℝ unitRep 0
  unitNonzero : unitRep 0 ≠ 0
  factor : rep =ᶠ[𝓝 0] fun y => y^order * unitRep y

def oneParamDiagonalDataDot (a : RealAnalyticGermDot 0) (ha : a ≠ 0) :
    OneParamDiagonalDataDot a := Classical.choice (show Nonempty (OneParamDiagonalDataDot a) from by
  obtain ⟨f,hf,hrep⟩ := realAnalyticGerm_rep_dot 0 a
  have hne : realAnalyticGermOfDot 0 f hf ≠ 0 := by rw [hrep]; exact ha
  obtain ⟨u,hu,hu0,heq⟩ := hf.analyticOrderAt_ne_top.mp
    (realAnalyticGerm_nonzero_order_dot hf hne)
  exact ⟨⟨f,hf,hrep,analyticOrderNatAt f 0,u,hu,hu0,by
    simpa only [sub_zero,smul_eq_mul] using heq⟩⟩)

/-- One actual local analytic coefficient which is divisible in the germ
ring by a Smith diagonal element has a local centered-power factorization.
This uses the unit representative without evaluating a singular division. -/
theorem oneParamGerm_dvd_diagonal_power_dot (a : RealAnalyticGermDot 0)
    (D : OneParamDiagonalDataDot a) (f : ℝ → ℝ) (hf : AnalyticAt ℝ f 0)
    (h : a ∣ realAnalyticGermOfDot 0 f hf) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ f =ᶠ[𝓝 0] fun y => y^D.order • g y := by
  obtain ⟨c,hc⟩ := h
  let g := oneParamGermRepFunDot 0 c
  have hg : AnalyticAt ℝ g 0 := oneParamGermRep_analytic_dot _ _
  have heq : realAnalyticGermOfDot 0 f hf =
      realAnalyticGermOfDot 0 D.rep D.repAnalytic * realAnalyticGermOfDot 0 g hg := by
    simpa only [D.repGerm,g,oneParamGermRep_eq_dot] using hc
  have hreal : f =ᶠ[𝓝 0] fun y => D.rep y * g y := by
    have hval := congrArg (realAnalyticGermRingDot 0).subtype heq
    rw [map_mul] at hval
    change (f : Germ (𝓝 (0:ℝ)) ℝ) =
      (D.rep : Germ (𝓝 (0:ℝ)) ℝ) * (g : Germ (𝓝 (0:ℝ)) ℝ) at hval
    rw [← Germ.coe_mul] at hval
    exact Germ.coe_eq.mp hval
  refine ⟨D.unitRep * g,D.unitAnalytic.mul hg,?_⟩
  filter_upwards [hreal,D.factor] with y hy hD
  change f y = y^D.order • (D.unitRep y * g y)
  rw [hy,hD,smul_eq_mul,mul_assoc]

section MatrixReconstruction
variable {m : ℕ}
variable (B : Basis (Fin m) (RealAnalyticGermDot 0) (Fin m → RealAnalyticGermDot 0))
variable (f : ℝ → ℝ → Fin m → ℝ)

theorem oneParamBasisTransform_reconstruct_eventually_dot :
    ∀ᶠ z in 𝓝 (0:ℝ × ℝ), ∀ j : Fin m,
      f z.1 z.2 j = ∑ k : Fin m, oneParamBasisTransformDot B f z.1 z.2 k *
        oneParamBasisBackwardDot B j k z.2 := by
  have hsnd : Tendsto (fun z : ℝ × ℝ => z.2) (𝓝 0) (𝓝 0) :=
    continuous_snd.continuousAt.tendsto
  filter_upwards [hsnd.eventually (oneParamBasis_matrix_inverse_dot B)] with z hInv
  intro j
  symm
  calc
    _ = ∑ k : Fin m, (∑ l : Fin m, oneParamBasisForwardDot B k l z.2 * f z.1 z.2 l) *
        oneParamBasisBackwardDot B j k z.2 := rfl
    _ = ∑ k : Fin m, ∑ l : Fin m,
        (oneParamBasisForwardDot B k l z.2 * oneParamBasisBackwardDot B j k z.2) * f z.1 z.2 l := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = ∑ l : Fin m, ∑ k : Fin m,
        (oneParamBasisForwardDot B k l z.2 * oneParamBasisBackwardDot B j k z.2) * f z.1 z.2 l :=
      Finset.sum_comm
    _ = ∑ l : Fin m,
        (∑ k : Fin m, oneParamBasisForwardDot B k l z.2 *
          oneParamBasisBackwardDot B j k z.2) * f z.1 z.2 l := by
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_mul]
    _ = ∑ l : Fin m, (if j=l then 1 else 0) * f z.1 z.2 l := by
      simp only [hInv]
    _ = _ := by simp [ite_mul]

end MatrixReconstruction

/-- A local analytic function whose time-Taylor coefficient germs all belong
to a fixed analytic germ submodule admits a jointly analytic coefficient
representation in a finite intrinsic basis of that module. In contrast to
per-index germ division, the reconstruction holds on one actual common
square, even at rank drops. -/
theorem oneParamSmith_joint_module_dot {m : ℕ} (f : ℝ → ℝ → Fin m → ℝ)
    (hf : ∀ j, AnalyticAt ℝ (fun z : ℝ × ℝ => f z.1 z.2 j) 0)
    (N : Submodule (RealAnalyticGermDot 0) (Fin m → RealAnalyticGermDot 0))
    (hMem : ∀ i : ℕ, (fun j =>
      realAnalyticGermOfDot 0 (fun y => ordinaryTaylorCoeffDot (fun x => f x y j) i)
        (oneParamBiv_coefficient_analytic_dot _ (hf j) i)) ∈ N) :
    ∃ (n : ℕ) (w : Fin n → ℝ → Fin m → ℝ)
      (hw : ∀ i j, AnalyticAt ℝ (fun y => w i y j) 0),
      (∀ i, (fun j => realAnalyticGermOfDot 0 (fun y => w i y j) (hw i j)) ∈ N) ∧
      ∃ c : Fin n → ℝ → ℝ → ℝ,
        (∀ i, AnalyticAt ℝ (fun z : ℝ × ℝ => c i z.1 z.2) 0) ∧
        ∃ ρ : ℝ, 0 < ρ ∧ ∀ x y : ℝ, |x| ≤ ρ → |y| ≤ ρ → ∀ j : Fin m,
          f x y j = ∑ i : Fin n, c i x y * w i y j := by
  classical
  let sn := oneParameterGermSmithDot 0 m N
  let n := sn.1
  let S := sn.2
  let T := oneParamBasisTransformDot S.bM f
  let D (i : Fin n) := oneParamDiagonalDataDot (S.a i)
    (oneParameterGermSmith_diagonal_nonzero_dot S i)
  have hT (k : Fin m) : AnalyticAt ℝ (fun z : ℝ × ℝ => T z.1 z.2 k) 0 :=
    oneParamBasisTransform_analytic_dot S.bM f hf k
  have hDvd (i : Fin n) (j : ℕ) :
      S.a i ∣ realAnalyticGermOfDot 0
        (fun y => ordinaryTaylorCoeffDot (fun x => T x y (S.f i)) j)
        (oneParamBiv_coefficient_analytic_dot _ (hT (S.f i)) j) := by
    rw [oneParamBasisTransform_coefficient_germ_dot S.bM f hf j (S.f i)]
    exact ((oneParameterGermSmith_mem_iff_dot S _).mp (hMem j)).1 i
  have hDiv (i : Fin n) (j : ℕ) :
      ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧
        (fun y => ordinaryTaylorCoeffDot (fun x => T x y (S.f i)) j) =ᶠ[𝓝 0]
        fun y => y^(D i).order • g y :=
    oneParamGerm_dvd_diagonal_power_dot _ (D i) _
      (oneParamBiv_coefficient_analytic_dot _ (hT (S.f i)) j) (hDvd i j)
  have hFactor (i : Fin n) :
      ∃ g : ℝ → ℝ → ℝ, AnalyticAt ℝ (fun z : ℝ × ℝ => g z.1 z.2) 0 ∧
        ∀ᶠ z in 𝓝 (0:ℝ × ℝ), T z.1 z.2 (S.f i) = z.2^(D i).order * g z.1 z.2 := by
    obtain ⟨g,hg,ρ,hρ,heq⟩ := oneParamBiv_joint_from_coefficient_germs_dot
      (fun x y => T x y (S.f i)) (hT (S.f i)) (D i).order (hDiv i)
    exact ⟨g,hg,oneParam_square_eventually_dot hρ (fun x y hx hy => by
      simpa only [smul_eq_mul] using heq x y hx hy)⟩
  let g (i : Fin n) := (hFactor i).choose
  have hg (i : Fin n) : AnalyticAt ℝ (fun z : ℝ × ℝ => g i z.1 z.2) 0 :=
    (hFactor i).choose_spec.1
  have hgeq (i : Fin n) :
      ∀ᶠ z in 𝓝 (0:ℝ × ℝ), T z.1 z.2 (S.f i) = z.2^(D i).order * g i z.1 z.2 :=
    (hFactor i).choose_spec.2
  let c (i : Fin n) (x y : ℝ) := g i x y / (D i).unitRep y
  have hc (i : Fin n) : AnalyticAt ℝ (fun z : ℝ × ℝ => c i z.1 z.2) 0 := by
    have hUnit : AnalyticAt ℝ (fun z : ℝ × ℝ => (D i).unitRep z.2) 0 :=
      (D i).unitAnalytic.compContinuousLinearMap (u:=ContinuousLinearMap.snd ℝ ℝ ℝ)
    exact (hg i).div hUnit (D i).unitNonzero
  have hsnd : Tendsto (fun z : ℝ × ℝ => z.2) (𝓝 0) (𝓝 0) :=
    continuous_snd.continuousAt.tendsto
  have hDiag (i : Fin n) :
      ∀ᶠ z in 𝓝 (0:ℝ × ℝ), T z.1 z.2 (S.f i) = (D i).rep z.2 * c i z.1 z.2 := by
    have hne : ∀ᶠ y in 𝓝 (0:ℝ), (D i).unitRep y ≠ 0 :=
      (D i).unitAnalytic.continuousAt.preimage_mem_nhds
        (compl_singleton_mem_nhds_iff.2 (D i).unitNonzero)
    filter_upwards [hgeq i,(D i).factor.comp_tendsto hsnd,hsnd.eventually hne] with z hz hfactor hunit
    dsimp only [Function.comp_apply] at hfactor
    rw [hz,hfactor]
    change z.2^(D i).order * g i z.1 z.2 =
      (z.2^(D i).order * (D i).unitRep z.2) * (g i z.1 z.2 / (D i).unitRep z.2)
    symm
    calc
      _ = z.2^(D i).order * ((g i z.1 z.2 / (D i).unitRep z.2) * (D i).unitRep z.2) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hunit]
  have hZero (k : Fin m) (hk : k ∉ Set.range S.f) :
      ∀ᶠ z in 𝓝 (0:ℝ × ℝ), T z.1 z.2 k = 0 := by
    have hcoeff (j : ℕ) :
        (fun y => ordinaryTaylorCoeffDot (fun x => T x y k) j) =ᶠ[𝓝 0] 0 := by
      have hz : realAnalyticGermOfDot 0 (fun y => ordinaryTaylorCoeffDot (fun x => T x y k) j)
          (oneParamBiv_coefficient_analytic_dot _ (hT k) j) = 0 := by
        rw [oneParamBasisTransform_coefficient_germ_dot S.bM f hf j k]
        exact ((oneParameterGermSmith_mem_iff_dot S _).mp (hMem j)).2 k hk
      have hval := congrArg (realAnalyticGermRingDot 0).subtype hz
      change ((fun y => ordinaryTaylorCoeffDot (fun x => T x y k) j) : Germ (𝓝 (0:ℝ)) ℝ) =
        ((0:ℝ → ℝ) : Germ (𝓝 (0:ℝ)) ℝ) at hval
      exact Germ.coe_eq.mp hval
    obtain ⟨ρ,hρ,h⟩ := oneParamBiv_joint_zero_from_coefficient_germs_dot
      (fun x y => T x y k) (hT k) hcoeff
    exact oneParam_square_eventually_dot hρ h
  have hZero' (k : Fin m) : ∀ᶠ z in 𝓝 (0:ℝ × ℝ), k ∉ Set.range S.f → T z.1 z.2 k = 0 := by
    by_cases hk : k ∉ Set.range S.f
    · exact (hZero k hk).mono (fun _ h _ => h)
    · exact Eventually.of_forall (fun _ h => (hk h).elim)
  let w (i : Fin n) (y : ℝ) (j : Fin m) :=
    (D i).rep y * oneParamBasisBackwardDot S.bM j (S.f i) y
  have hw (i : Fin n) (j : Fin m) : AnalyticAt ℝ (fun y => w i y j) 0 :=
    (D i).repAnalytic.mul (oneParamBasisBackward_analytic_dot S.bM j (S.f i))
  have hwMem (i : Fin n) :
      (fun j => realAnalyticGermOfDot 0 (fun y => w i y j) (hw i j)) ∈ N := by
    have heq : (fun j => realAnalyticGermOfDot 0 (fun y => w i y j) (hw i j)) =
        (S.bN i : Fin m → RealAnalyticGermDot 0) := by
      funext j
      have hprod : realAnalyticGermOfDot 0 (fun y => w i y j) (hw i j) =
          realAnalyticGermOfDot 0 (D i).rep (D i).repAnalytic *
            realAnalyticGermOfDot 0 (oneParamBasisBackwardDot S.bM j (S.f i))
              (oneParamBasisBackward_analytic_dot S.bM j (S.f i)) := rfl
      calc
        _ = S.a i * S.bM (S.f i) j := by rw [hprod,(D i).repGerm,oneParamBasisBackward_germ_dot]
        _ = _ := (congrArg (fun v : Fin m → RealAnalyticGermDot 0 => v j) (S.snf i)).symm
    rw [heq]
    exact (S.bN i).property
  refine ⟨n,w,hw,hwMem,c,hc,?_⟩
  apply oneParam_eventually_square_dot (P := fun z => ∀ j, f z.1 z.2 j = ∑ i, c i z.1 z.2 * w i z.2 j)
  have hAllD := Filter.eventually_all.mpr hDiag
  have hAllZ := Filter.eventually_all.mpr hZero'
  filter_upwards [oneParamBasisTransform_reconstruct_eventually_dot S.bM f,
    hAllD,hAllZ] with z hRec hd hz
  intro j
  rw [hRec j]
  have hsum :
      (∑ k : Fin m, T z.1 z.2 k * oneParamBasisBackwardDot S.bM j k z.2) =
        ∑ i : Fin n, T z.1 z.2 (S.f i) * oneParamBasisBackwardDot S.bM j (S.f i) z.2 := by
    rw [← Finset.sum_image (f := fun k => T z.1 z.2 k * oneParamBasisBackwardDot S.bM j k z.2)
      (g := S.f) (s := Finset.univ) (fun _ _ _ _ heq => S.f.injective heq)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    have hk' : k ∉ Set.range S.f := by
      rintro ⟨i,rfl⟩
      exact hk (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    rw [hz k hk',zero_mul]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hd i]
  unfold w
  ring

#print axioms oneParam_square_eventually_dot
#print axioms oneParam_eventually_square_dot
#print axioms oneParamDiagonalDataDot
#print axioms oneParamGerm_dvd_diagonal_power_dot
#print axioms oneParamBasisTransform_reconstruct_eventually_dot
#print axioms oneParamSmith_joint_module_dot

end Wigner.Supplement51.Parametric
