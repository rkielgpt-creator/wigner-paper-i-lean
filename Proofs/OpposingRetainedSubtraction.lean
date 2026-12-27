module
public import OpposingRetainedJointBand

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory Flandrin.OpposingGlobal
open scoped InnerProductSpace SchwartzMap

theorem retained_joint_sub {e L R q η l u : ℝ} (he : 0 < e) (hR : 0 < R)
    (hq : 0 < q) (hl : 0 < l) (j ℓ : ℕ)
    {χ χz : ℝ → ℝ} (hχ : Continuous χ) (hz : Continuous χz) (hχs : HasCompactSupport χ)
    {E D : ℝ × ℝ → ℝ} (hE : Continuous E) (hD : Continuous D) {B C : ℝ}
    (hB : ∀ p, |E p| ≤ B) (hC : ∀ p, |D p| ≤ C)
    (h g : TubeAngularL2) (v f : 𝓢(ℝ,ℂ)) (hv : HasCompactSupport (v:ℝ → ℂ))
    (hf : HasCompactSupport (f:ℝ → ℂ)) :
    let A := fun M => retainedWeylBand e L j χ retainedCut χz retainedShell M R q η l u
      h (angularZonalProj ℓ g) v f
    A (E-D) = A E - A D := by
  intro A
  let V := retainedRescale (R*q^2) v
  let F := retainedRescale (R*q^2) f
  let J (M : ℝ × ℝ → ℝ) := retainedJointEntry e L R q η j ℓ χ χz M V F
  have hK := mul_pos hR (pow_pos hq 2)
  have hi (M : ℝ × ℝ → ℝ) (hM : Continuous M) :
      Integrable (J M) (retainedJointMeasure q l u) :=
    retained_joint_integrable he hR (mul_pos hq hl) j ℓ hχ hz hχs hM
      (retainedRescaledTest hK v hv).continuous (retainedRescaledTest hK f hf).continuous
      (retained_rescale_compact hK hv) (retained_rescale_compact hK hf)
  have hA (M : ℝ × ℝ → ℝ) (hM : Continuous M) {b : ℝ} (hb : ∀ p, |M p| ≤ b) :
      A M = (∫ p, J M p ∂retainedJointMeasure q l u) * ⟪h,angularZonalProj ℓ g⟫_ℂ :=
    retained_joint_band he hR hq hl L η u j ℓ hχ hz hχs hM hb h g v f hv hf
  have hsub (p : ℝ × ℝ) : |(E-D) p| ≤ B+C :=
    (abs_sub _ _).trans (add_le_add (hB p) (hC p))
  rw [hA (E-D) (hE.sub hD) hsub,hA E hE hB,hA D hD hC,← sub_mul,
    ← integral_sub (hi E hE) (hi D hD)]
  apply congrArg (· * ⟪h,angularZonalProj ℓ g⟫_ℂ)
  apply integral_congr_ae
  filter_upwards with p
  simp only [J,retainedJointEntry,retainedOriginalModeValue,retainedOriginalMask,
    Pi.sub_apply,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

theorem retained_selection_sub {e L R l : ℝ} {j n N K : ℕ}
    (he : 0 < e) (hR : 0 < R) (hl : 0 < l) {χ : ℝ → ℝ}
    (hχ : Continuous χ) (hχs : HasCompactSupport χ)
    {E D : ℝ × ℝ → ℝ} (hE : Continuous E) (hD : Continuous D) {B C : ℝ}
    (hB : ∀ p, |E p| ≤ B) (hC : ∀ p, |D p| ≤ C) {S T : PhysOp 4}
    (hS : RetainedSelectionRealization e L R l j χ n N K E S)
    (hT : RetainedSelectionRealization e L R l j χ n N K D T) :
    RetainedSelectionRealization e L R l j χ n N K (E-D) (S-T) := by
  intro ℓ h g v f hv hf hvp hfp
  rw [sub_apply,inner_sub_right,hS ℓ h g v f hv hf hvp hfp,hT ℓ h g v f hv hf hvp hfp]
  unfold retainedWeylSum
  rw [add_sub_add_comm,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro k _
    exact (retained_joint_sub (L:=L) (u:=2*unequalQ n) (η:=unequalEta k) he hR
      one_pos hl j ℓ hχ (retained_intermediate_smooth l n).continuous hχs hE hD hB hC h g v f hv hf).symm
  · apply Finset.sum_congr rfl
    intro m _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    exact (retained_joint_sub (L:=L) (u:=2) (η:=unequalEta k) he hR
      (zero_lt_one.trans_le (unequalQ_one_le m)) (by norm_num : (0:ℝ)<1/2)
      j ℓ hχ retained_shell_smooth.continuous hχs hE hD hB hC h g v f hv hf).symm

#print axioms retained_joint_sub
#print axioms retained_selection_sub
end Wigner.Opposing.Tube
