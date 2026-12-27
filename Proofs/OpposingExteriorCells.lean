module
public import OpposingExteriorRadial
public import OpposingRowCellInput

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Exterior
open MeasureTheory Set Filter
open scoped ComplexConjugate SchwartzMap ContDiff

/-- A scalar exterior estimate with the literal signed-g time chart.
The physical factor q^(j/2)/q² is explicit. The bound is uniform in
the angular index and precedes radial, signed-g or dyadic summation. -/
def Pointwise (e : ℝ) : Prop :=
  ∀ (high : Bool) (n j : ℕ), j ≤ 2 → ∀ {l ηmax : ℝ}, 0 < l → l ≤ 1/2 →
    0 < ηmax → ηmax ≤ l/8 → 2*shearB e*(ηmax*2) ≤ 1 → shearB e*(ηmax*2)^2 < 1 →
    ∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₀ < a₁ ∧
    ∀ {L : ℝ}, 0 < L → 4*Real.sqrt (shearB e)*2 ≤ L →
    ∀ {χ : ℝ → ℝ}, ContDiff ℝ ∞ χ →
      tsupport χ ⊆ Icc (-1/(16*shearB e)) (1/(16*shearB e)) →
    ∀ {E : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ E → (∀ p, |E p| ≤ 1) →
      (∀ U V, 0 < U → 0 < V → E (U,V) ≠ 0 → U+V ≤ a₀ ∨ a₁ ≤ U+V) →
    ∃ J δ : ℝ, 0 ≤ J ∧ 0 < δ ∧
    ∀ {R q η : ℝ}, 1 ≤ R → 1 ≤ q → q^2 ≤ R → 1 ≤ R*η → 0 < η → η ≤ ηmax →
      q*η ≤ 1 → (high = false → q = 1) →
    ∀ g : ℝ, 1/2 ≤ |g| → |g| ≤ 2 → ∀ k : ℕ, ∀ U V : ℝ, 0 < U → 0 < V →
      ‖kernel e L R q η (if high then 1/2 else l) (if high then 2 else 2*unequalQ n)
        j k χ (if high then retainedShell else retainedIntermediate l n) E g U V‖ ≤
        (q^((j:ℝ)/2)/q^2)*(J/(R*q))*Real.exp (-δ*(U+V))

theorem cells {e : ℝ} (he : 0 < e) (hp : Pointwise e) : RowExteriorCells e := by
  intro high n j hj l ηmax hl hl' hηm hηl hs hs'
  obtain ⟨a₀,a₁,ha₀,ha,hB⟩ := hp high n j hj hl hl' hηm hηl hs hs'
  refine ⟨a₀,a₁,ha₀,ha,?_⟩
  intro L hL hcap χ hχ hχs E hE hE₁ hEx
  obtain ⟨J,δ,hJ,hδ,hK⟩ := hB hL hcap hχ hχs hE hE₁ hEx
  refine ⟨4*Real.pi*(J/(2*δ)),by positivity,?_⟩
  intro R q η hR hq hqR hRη hη hη' hqη hhigh k v f hv hf _ _
  have hR₀ := zero_lt_one.trans_le hR
  have hq₀ := zero_lt_one.trans_le hq
  let l' := if high then 1/2 else l
  have hl₀ : l ≤ l' := by unfold l'; split <;> first | exact hl' | exact le_rfl
  have hxl : 2*η ≤ q*l'/4 := by
    have hh : l ≤ q*l' := hl₀.trans (le_mul_of_one_le_left (hl.trans_le hl₀).le hq)
    linarith
  have hz : Continuous (if high then retainedShell else retainedIntermediate l n) := by
    split
    · exact retained_shell_smooth.continuous
    · exact (retained_intermediate_smooth l n).continuous
  have hT : HasCompactSupport χ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport χ) hχs
  have hb := radial_bound he hR₀ hq₀ (hl.trans_le hl₀) hη hxl j k hχ.continuous hz hT
    hE.continuous hδ (show 0 ≤ (q^((j:ℝ)/2)/q^2)*(J/(R*q)) by positivity)
    (fun g hg hg' => hK hR hq hqR hRη hη hη' hqη hhigh g hg hg' k) v f hv hf
  have hpow : q^((j:ℝ)/2)/q^2 ≤ 1 := by
    have hj' : (j:ℝ) ≤ 2 := by exact_mod_cast hj
    rw [div_le_one (by positivity),show q^2 = q^(2:ℝ) by rw [Real.rpow_two]]
    exact Real.rpow_le_rpow_of_exponent_le hq (by linarith)
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [show 4*Real.pi*(J/(2*δ))/(R*q) = 4*Real.pi*(J/(R*q)/(2*δ)) by ring]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) hpow) (by positivity))
    (by positivity)

end Wigner.Opposing.Tube.Exterior
