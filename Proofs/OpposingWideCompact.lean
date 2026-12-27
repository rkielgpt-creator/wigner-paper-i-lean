module
public import OpposingWideEnergy

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Wide
open Real Set
open scoped ContDiff

theorem compact_boxes {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × (ℝ × ℝ) → ℂ} (hf : ContDiff ℝ ∞ f) {D : Set E} (hd : IsCompact D) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ D, BoxJets N B (fun t => f (p,t)) := by
  let S := Icc (-3:ℝ) 3
  have hs : IsCompact S := isCompact_Icc
  have h₁ : ContDiff ℝ ∞ (fun p : (E × ℝ) × ℝ => f (p.1.1,p.2,p.1.2)) :=
    hf.comp (show ContDiff ℝ ∞ (fun p : (E × ℝ) × ℝ => (p.1.1,p.2,p.1.2)) by fun_prop)
  have h₂ : ContDiff ℝ ∞ (fun p : (E × ℝ) × ℝ => f (p.1.1,p.1.2,p.2)) :=
    hf.comp (show ContDiff ℝ ∞ (fun p : (E × ℝ) × ℝ => (p.1.1,p.1.2,p.2)) by fun_prop)
  obtain ⟨B,hB,hb⟩ := compact_slices h₁ (hd.prod hs) hs N
  obtain ⟨C,hC,hc⟩ := compact_slices h₂ (hd.prod hs) hs N
  refine ⟨B+C,by positivity,?_⟩
  intro p hp z hz k _ hk n hn
  have hk' : k ∈ S := abs_le.mp hk
  have hz' : z ∈ S := ⟨(by norm_num : (-3:ℝ) ≤ 3/8).trans hz.1,hz.2⟩
  exact ⟨(hb (p,k) ⟨hp,hk'⟩ z hz' n hn).trans (le_add_of_nonneg_right hC),
    (hc (p,z) ⟨hp,hz'⟩ k hk' n hn).trans (le_add_of_nonneg_left hB)⟩

abbrev Data := ℝ × ℝ × ℝ × ℝ × ℝ

def model (b : ℝ) (p : Data × (ℝ × ℝ)) : ℂ :=
  let a := p.1.1
  let k := p.2.2
  let v := k^2/4*p.1.2.2.1+4*p.1.2.2.2.1+2*k*p.1.2.2.2.2
  ((-p.1.2.1/4 - v/(4*b) * reciprocal (1/8) (a^2+p.2.1^2)) : ℝ)

def exponent (b a K : ℝ) (P Y : Fin 4 → ℝ) (p : ℝ × ℝ) : ℂ :=
  ((-squareNorm P/4 - squareNorm (farB K p.2 P Y)/(4*b) *
    reciprocal (1/8) (a^2+p.1^2)) : ℝ)

theorem model_smooth (b : ℝ) : ContDiff ℝ ∞ (model b) := by
  have hf := (reciprocal_smooth (1/8)).comp
    (show ContDiff ℝ ∞ (fun p : Data × (ℝ × ℝ) => p.1.1^2+p.2.1^2) by fun_prop)
  unfold model
  exact Complex.ofRealCLM.contDiff.comp (ContDiff.sub (by fun_prop) (ContDiff.mul (by fun_prop) hf))

theorem exponent_smooth (b a K : ℝ) (P Y : Fin 4 → ℝ) :
    ContDiff ℝ ∞ (exponent b a K P Y) := by
  have hf := (reciprocal_smooth (1/8)).comp
    (show ContDiff ℝ ∞ (fun p : ℝ × ℝ => a^2+p.1^2) by fun_prop)
  unfold exponent squareNorm farB
  exact Complex.ofRealCLM.contDiff.comp (ContDiff.sub (by fun_prop) (ContDiff.mul (by fun_prop) hf))

def modelData (a K T : ℝ) (P Y : Fin 4 → ℝ) : Data :=
  (a,squareNorm P/T,K^2*squareNorm P/T,squareNorm Y/T,K*scalarProd P Y/T)

theorem exponent_eq {T : ℝ} (hT : 0 < T) (b a K : ℝ) (P Y : Fin 4 → ℝ) (p : ℝ × ℝ) :
    exponent b a K P Y p = (T:ℂ)*model b (modelData a K T P Y,p) := by
  unfold exponent farB model modelData
  dsimp only
  rw [squareNorm_mix,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  field_simp
  ring

def smallBox : Set Data :=
  let I := Icc (-2:ℝ) 2
  I ×ˢ I ×ˢ I ×ˢ I ×ˢ I

theorem model_mem {a K k : ℝ} (ha : |a| ≤ 1/4) (hK : 0 < K) (hk : |k| ≤ 3)
    (P Y : Fin 4 → ℝ) :
    modelData a K (size K (energy K k P Y)) P Y ∈ smallBox := by
  let T := size K (energy K k P Y)
  have he := energy_nonneg K k P Y
  have hp := squareNorm_nonneg P
  have hy := squareNorm_nonneg Y
  have ht : 0 < T := by unfold T size; positivity
  obtain ⟨h₁,h₂,h₃,h₄⟩ := coefficient_control hK hk P Y
  have hh {t : ℝ} (h : |t| ≤ 2*T) : t/T ∈ Icc (-2:ℝ) 2 :=
    abs_le.mp (by rw [abs_div,abs_of_pos ht,div_le_iff₀ ht]; exact h)
  refine ⟨abs_le.mp (ha.trans (by norm_num)),hh ?_,hh ?_,hh ?_,hh h₄⟩
  · rw [abs_of_nonneg hp]
    change squareNorm P ≤ T at h₁
    linarith
  · rw [abs_of_nonneg (by positivity)]
    change K^2*squareNorm P ≤ T at h₂
    linarith
  · rwa [abs_of_nonneg hy]

#print axioms compact_boxes
#print axioms model_smooth
#print axioms exponent_smooth
#print axioms exponent_eq
#print axioms model_mem
end Wigner.Opposing.Tube.Wide
