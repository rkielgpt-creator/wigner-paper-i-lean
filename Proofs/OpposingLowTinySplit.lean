module
public import OpposingLowTinyGain

@[expose] public section

/-! Split a radial L² datum into two positive-energy data without
any cost in the norm of either part. The selected large-detuning
bands annihilate the short input part exactly. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff

theorem positiveEnergy_restrict (f : positiveEnergy) {S : Set ℝ} (hS : MeasurableSet S) :
    ∃ g : positiveEnergy, ‖g‖ ≤ ‖f‖ ∧
      ∀ᵐ u, (g:Data ℝ) u = S.indicator (f:Data ℝ) u := by
  let P : Symbol ℝ := {
    value := S.indicator (fun _ => (1:ℂ))
    measurable := measurable_const.indicator hS
    bound := fun u => by by_cases h : u ∈ S <;> simp [h] }
  let x := posOp P (f:Data ℝ)
  have hx : x ∈ positiveEnergy := by
    rw [positiveEnergy_mem]
    apply Lp.ext
    filter_upwards [pos_ae positiveMask x,pos_ae P (f:Data ℝ),positiveEnergy_ae f]
      with u hu hv hf
    change x u = _ at hv
    rw [hu,hv]
    by_cases h : 0 < u
    · simp [positiveMask,h]
    · simp [hf (not_lt.mp h)]
  refine ⟨⟨x,hx⟩,?_,?_⟩
  · exact ((posOp P).le_of_opNorm_le
      (P.norm_cutoff (LinearIsometryEquiv.refl ℂ (Data ℝ))) (f:Data ℝ)).trans_eq (one_mul _)
  · change ∀ᵐ u, x u = _
    filter_upwards [pos_ae P (f:Data ℝ)] with u hu
    unfold x
    rw [hu]
    by_cases h : u ∈ S <;> simp [P,h]

theorem tiny_split (f : positiveEnergy) (A : ℝ) :
    ∃ g h : positiveEnergy, ‖g‖ ≤ ‖f‖ ∧ ‖h‖ ≤ ‖f‖ ∧
      (f:Data ℝ) = (g:Data ℝ) + (h:Data ℝ) ∧
      (∀ᵐ V, A < V → (g:Data ℝ) V = 0) ∧
      (∀ᵐ V, V < A → (h:Data ℝ) V = 0) ∧
      (∀ᵐ V, A ≤ V → (h:Data ℝ) V = (f:Data ℝ) V) := by
  obtain ⟨g,hg,eg⟩ := positiveEnergy_restrict f (measurableSet_Iio (a:=A))
  obtain ⟨h,hh,eh⟩ := positiveEnergy_restrict f (measurableSet_Ici (a:=A))
  refine ⟨g,h,hg,hh,?_,?_,?_,?_⟩
  · apply Lp.ext
    filter_upwards [eg,eh,Lp.coeFn_add (g:Data ℝ) (h:Data ℝ)] with u hu hv ha
    rw [ha,Pi.add_apply,hu,hv]
    rcases lt_or_ge u A with h|h <;> simp [h,not_lt,not_le]
  · filter_upwards [eg] with u hu ha
    rw [hu,indicator_of_notMem (not_lt.mpr ha.le)]
  · filter_upwards [eh] with u hu ha
    rw [hu,indicator_of_notMem (not_le.mpr ha)]
  · filter_upwards [eh] with u hu ha
    rw [hu,indicator_of_mem ha]

theorem actualBand_lower {a b c d : ℝ} {H : VAmplitude} (hh : ChartMask a b c d H)
    (e a₁ c₁ L c₀ : ℝ) (j : ℕ) (χ ψ ψE : ℝ → ℝ) {p : Params}
    (hp : 0 < inputScale p) (n : ℕ) (u v : ℝ) (hv : v < inputScale p*a) :
    actualBand e a₁ c₁ L c₀ j χ ψ ψE H p n u v = 0 := by
  have hw : v / inputScale p < a := (div_lt_iff₀ hp).mpr (by rw [mul_comm];exact hv)
  have hz (z g : ℝ) : H ((v/inputScale p,z,u/p.R),g) = 0 :=
    hh.outside (fun hx => hw.not_ge hx.1.1) g
  simp only [actualBand,radialBand,actualAmplitude,hz,zero_mul,mul_zero,intervalIntegral.integral_zero]

theorem actualFiber_restrict {a b c d M : ℝ} {H : VAmplitude} (hh : ChartMask a b c d H)
    (e a₁ c₁ L c₀ : ℝ) (j : ℕ) (χ ψ ψE : ℝ → ℝ) (hM : 0 < M) {J : Finset Triple}
    (hJ : ∀ p ∈ J, tinyEnergy M (dyadic p.1) ≤ inputScale (dyadicParams M p)*a)
    (i : ℤ) (n : ℕ) (v f g : Data ℝ) (hg : ∀ᵐ V, tinyEnergy M (dyadic i) ≤ V → g V = f V) :
    scalarFiberPair (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) M J i n v g =
      scalarFiberPair (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) M J i n v f := by
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
  have ha := hJ p h₁
  rw [h₂] at ha
  have hs : 0 < inputScale (dyadicParams M p) :=
    mul_pos (mul_pos hM (pow_pos (dyadic_pos _) _)) (pow_pos (dyadic_pos _) _)
  apply integral_congr_ae
  filter_upwards with u
  apply congrArg (conj (v u) * ·)
  apply integral_congr_ae
  filter_upwards [hg] with V hv
  rcases lt_or_ge V (tinyEnergy M (dyadic i)) with h|h
  · rw [actualBand_lower hh e a₁ c₁ L c₀ j χ ψ ψE hs n u V (h.trans_le ha),zero_mul,zero_mul]
  · rw [hv h]

end Flandrin.OpposingTemporal.Stationary.Low
