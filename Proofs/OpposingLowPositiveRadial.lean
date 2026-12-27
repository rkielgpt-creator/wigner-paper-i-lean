module
public import OpposingLowFiniteZonalSum

@[expose] public section

/-! The Hilbert space of positive energies, with an isometric Cartesian
lift for every normalized angular vector. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Wigner.Opposing.Tube Flandrin.OpposingShell
open OpposingCutoff.Small (Four)
open scoped InnerProductSpace

def positiveMask : Symbol ℝ where
  value := (Ioi (0:ℝ)).indicator (fun _ => (1:ℂ))
  measurable := measurable_const.indicator measurableSet_Ioi
  bound u := by by_cases h : u ∈ Ioi (0:ℝ) <;> simp [h]

def positiveEnergy : Submodule ℂ (Data ℝ) :=
  ((posOp positiveMask - 1 : Operator ℝ).toLinearMap).ker

instance : CompleteSpace positiveEnergy :=
  (posOp positiveMask - 1 : Operator ℝ).isClosed_ker.completeSpace_coe

theorem positiveEnergy_mem (f : Data ℝ) :
    f ∈ positiveEnergy ↔ posOp positiveMask f = f :=
  sub_eq_zero

theorem positiveEnergy_ae (f : positiveEnergy) :
    ∀ᵐ u ∂volume, u ≤ 0 → (f : Data ℝ) u = 0 := by
  have h := pos_ae positiveMask (f : Data ℝ)
  rw [(positiveEnergy_mem f).mp f.property] at h
  filter_upwards [h] with u hu h
  rw [hu]
  simp [positiveMask,not_lt.mpr h]

def energyCut : Data ℝ →L[ℂ] positiveEnergy :=
  (posOp positiveMask).codRestrict positiveEnergy (fun x => by
    rw [positiveEnergy_mem]
    apply Lp.ext
    filter_upwards [pos_ae positiveMask (posOp positiveMask x),pos_ae positiveMask x]
      with u hu hv
    rw [hu,hv]
    by_cases h : u ∈ Ioi (0:ℝ) <;> simp [positiveMask,h])

theorem energyCut_norm : ‖energyCut‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  exact (posOp positiveMask).le_of_opNorm_le
    (positiveMask.norm_cutoff (LinearIsometryEquiv.refl ℂ (Data ℝ))) f

theorem cartesianLift_cut (g : TubeAngularL2) (f : Data ℝ) :
    cartesianLift g (energyCut f) = cartesianLift g f := by
  rw [← sub_eq_zero,← map_sub,← norm_eq_zero]
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_sq_le_sq _ le_rfl
  rw [cartesianLift_sq,zero_pow (by decide : 2 ≠ 0)]
  have hz : (∫ u in Ioi (0:ℝ), ‖((energyCut f : Data ℝ)-f) u‖^2) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (Lp.coeFn_sub (energyCut f : Data ℝ) f),
      ae_restrict_of_ae (pos_ae positiveMask f)] with u hu hh hv
    change (energyCut f : Data ℝ) u = _ at hv
    rw [hh,Pi.sub_apply,hv]
    simp [positiveMask,hu]
  rw [hz,mul_zero]

theorem energyWindow_cut {a b S : ℝ} (ha : 0 < a) (hs : 0 < S) (f : Data ℝ) :
    posOp (energyWindow a b S) (energyCut f) = posOp (energyWindow a b S) f := by
  apply Lp.ext
  filter_upwards [pos_ae (energyWindow a b S) (energyCut f),pos_ae (energyWindow a b S) f,
    pos_ae positiveMask f] with u hu hv hh
  change (energyCut f : Data ℝ) u = _ at hh
  rw [hu,hv,hh]
  by_cases h : u ∈ Icc (S*a) (S*b)
  · have hx : u ∈ Ioi (0:ℝ) := (mul_pos hs ha).trans_le h.1
    simp [positiveMask,hx]
  · simp [energyWindow,h]

def positiveOp (T : Operator ℝ) : positiveEnergy →L[ℂ] positiveEnergy :=
  energyCut.comp (T.comp positiveEnergy.subtypeL)

theorem positiveOp_norm (T : Operator ℝ) : ‖positiveOp T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  refine le_trans (energyCut.le_of_opNorm_le energyCut_norm (T f)) ?_
  rw [one_mul]
  exact T.le_opNorm (f : Data ℝ)

def radialIsometry (g : TubeAngularL2) (hg : ‖g‖ = 1) : positiveEnergy →ₗᵢ[ℂ] Data Four where
  toLinearMap := ((cartesianLift g).comp positiveEnergy.subtypeL).toLinearMap
  norm_map' f := by
    have h := cartesianLift_positive g f (positiveEnergy_ae f)
    rw [hg,one_pow,one_mul] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem radialIsometry_positiveOp (g : TubeAngularL2) (hg : ‖g‖ = 1)
    (T : Operator ℝ) (f : positiveEnergy) :
    radialIsometry g hg (positiveOp T f) = cartesianLift g (T f) :=
  cartesianLift_cut g (T f)

end Flandrin.OpposingTemporal.Stationary.Low
