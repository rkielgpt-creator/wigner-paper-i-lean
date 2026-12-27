module
public import OpposingRetainedDiagonal

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Flandrin.OpposingShell Wigner.PaperOneTrapasso ContinuousLinearMap
open scoped SchwartzMap InnerProductSpace

def retainedBandPullback {R q : ℝ} (hR : 0 < R) (hq : 0 < q) (T : Operator ℝ) : Operator ℝ :=
  let S := (retainedDilation (mul_pos hR (pow_pos hq 2))).toContinuousLinearMap
  (adjoint S).comp (T.comp S)

theorem retained_weyl_band_entry {e L R q η l u W : ℝ} {j ℓ : ℕ}
    {χTube ζ χz χg : ℝ → ℝ} {E : ℝ × ℝ → ℝ} {T : Operator ℝ}
    (hT : RetainedModeRealization e L j ℓ χTube ζ χz χg E R q η l u W T)
    (hE : Continuous E) (hB : ∀ p, |E p| ≤ 1)
    (hS : ∀ U V : ℝ, 0 < U → 0 < V → E (U,V) ≠ 0 → U < W^2 ∧ V < W^2)
    (hR : 0 < R) (hq : 0 < q) (h g : TubeAngularL2)
    (v f : 𝓢(ℝ,ℂ)) (hv : HasCompactSupport (v:ℝ → ℂ)) (hf : HasCompactSupport (f:ℝ → ℂ)) :
    retainedWeylBand e L j χTube ζ χz χg E R q η l u h (angularZonalProj ℓ g) v f =
      ⟪v.toLp 2 volume, retainedBandPullback hR hq T (f.toLp 2 volume)⟫_ℂ *
        ⟪h,angularZonalProj ℓ g⟫_ℂ := by
  have hK := mul_pos hR (pow_pos hq 2)
  let V := retainedRescaledTest hK v hv
  let F := retainedRescaledTest hK f hf
  have hid := hT F V (retained_rescale_compact hK hf) (retained_rescale_compact hK hv)
  rw [retained_weyl_band_mode e L j ℓ χTube ζ χz χg hE hB hS hR hq η l u h g
    v.continuous f.continuous (v.memLp 2 two_ne_zero volume) (f.memLp 2 two_ne_zero volume),
    retainedBandPullback,comp_apply,comp_apply,adjoint_inner_right]
  change _ = ⟪retainedDilation hK (v.toLp 2 volume), T (retainedDilation hK (f.toLp 2 volume))⟫_ℂ * _
  rw [retained_dilation_test hK v hv,retained_dilation_test hK f hf,hid]
  rfl

def retainedDyadicOp {R : ℝ} (hR : 0 < R) (s t : Finset ℕ) (w : ℕ → Finset ℕ)
    (I : ℕ → Operator ℝ) (H : ℕ → ℕ → Operator ℝ) : Operator ℝ :=
  (∑ k ∈ s, retainedBandPullback hR (q:=1) one_pos (I k)) +
    (∑ m ∈ t, ∑ k ∈ w m, retainedBandPullback hR (zero_lt_one.trans_le (unequalQ_one_le m))
      (H m k))

theorem retained_dyadic_norm {R C : ℝ} (hR : 0 < R) {s t : Finset ℕ} {w : ℕ → Finset ℕ}
    {I : ℕ → Operator ℝ} {H : ℕ → ℕ → Operator ℝ}
    (hn : (∑ k ∈ s, ‖I k‖) + (∑ m ∈ t, ∑ k ∈ w m, ‖H m k‖) ≤ C) :
    ‖retainedDyadicOp hR s t w I H‖ ≤ C := by
  let D (m : ℕ) := retainedDilation (mul_pos hR (pow_pos (zero_lt_one.trans_le (unequalQ_one_le m)) 2))
  let B (m : ℕ) := (D m).toContinuousLinearMap
  have hB (m : ℕ) : ‖B m‖ ≤ 1 := (D m).norm_toContinuousLinearMap_le
  have hA (m : ℕ) : ‖adjoint (B m)‖ ≤ 1 := (adjoint.norm_map _).le.trans (hB m)
  have hh := unequal_rescaled_sum_norm hn (fun m => adjoint (B m)) B hA hB
  have he (T : Operator ℝ) : (adjoint (B 0)).comp (T.comp (B 0)) =
      retainedBandPullback hR (q:=1) one_pos T := by
    change retainedBandPullback hR (zero_lt_one.trans_le (unequalQ_one_le 0)) T = _
    simp only [show unequalQ 0 = 1 by simp [unequalQ]]
  simp only [he] at hh
  exact hh

def retainedWeylSum (e L : ℝ) (j : ℕ) (χTube ζ χI χH χg : ℝ → ℝ) (E : ℝ × ℝ → ℝ)
    (R l u : ℝ) (s t : Finset ℕ) (w : ℕ → Finset ℕ)
    (h g : TubeAngularL2) (v f : ℝ → ℂ) : ℂ :=
  (∑ k ∈ s, retainedWeylBand e L j χTube ζ χI χg E R 1 (unequalEta k) l u h g v f) +
    (∑ m ∈ t, ∑ k ∈ w m, retainedWeylBand e L j χTube ζ χH χg E R (unequalQ m)
      (unequalEta k) (1/2) 2 h g v f)

theorem retained_weyl_sum_entry {e L R l u W : ℝ} {j ℓ : ℕ}
    {χTube ζ χI χH χg : ℝ → ℝ} {E : ℝ × ℝ → ℝ}
    {s t : Finset ℕ} {w : ℕ → Finset ℕ} {I : ℕ → Operator ℝ} {H : ℕ → ℕ → Operator ℝ}
    (hI : ∀ k ∈ s, RetainedModeRealization e L j ℓ χTube ζ χI χg E R 1 (unequalEta k)
      l u W (I k))
    (hH : ∀ m ∈ t, ∀ k ∈ w m, RetainedModeRealization e L j ℓ χTube ζ χH χg E R (unequalQ m)
      (unequalEta k) (1/2) 2 W (H m k))
    (hE : Continuous E) (hB : ∀ p, |E p| ≤ 1)
    (hS : ∀ U V : ℝ, 0 < U → 0 < V → E (U,V) ≠ 0 → U < W^2 ∧ V < W^2)
    (hR : 0 < R) (h g : TubeAngularL2)
    (v f : 𝓢(ℝ,ℂ)) (hv : HasCompactSupport (v:ℝ → ℂ)) (hf : HasCompactSupport (f:ℝ → ℂ)) :
    retainedWeylSum e L j χTube ζ χI χH χg E R l u s t w h (angularZonalProj ℓ g) v f =
      ⟪v.toLp 2 volume,retainedDyadicOp hR s t w I H (f.toLp 2 volume)⟫_ℂ *
        ⟪h,angularZonalProj ℓ g⟫_ℂ := by
  simp only [retainedWeylSum,retainedDyadicOp,add_apply,op_sum_apply,
    inner_add_right,inner_sum,add_mul,Finset.sum_mul]
  apply congrArg₂ (· + ·)
  · exact Finset.sum_congr rfl fun k hk =>
      retained_weyl_band_entry (hI k hk) hE hB hS hR one_pos h g v f hv hf
  · exact Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun k hk =>
      retained_weyl_band_entry (hH m hm k hk) hE hB hS hR
        (zero_lt_one.trans_le (unequalQ_one_le m)) h g v f hv hf

#print axioms retained_weyl_band_entry
#print axioms retained_dyadic_norm
#print axioms retained_weyl_sum_entry
end Wigner.Opposing.Tube
