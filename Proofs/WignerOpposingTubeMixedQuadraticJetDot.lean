module
public import WignerOpposingTubeScaledSpatialJetDot

@[expose] public section

/-! Finite actual complex quadratic exponents with variable
coefficients and coordinate factors. Uniform compact derivative
bounds, together with a single spatial energy, imply the precise
scale-to-order Gaussian derivative loss. -/
noncomputable section
namespace Wigner.Opposing.Tube
open scoped ContDiff BigOperators
open Set

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem compact_finite_chart_jets {ι:Type*} [Fintype ι]
    {K U:Set E} (hK:IsCompact K) (hU:IsOpen U) (hsub:K⊆U)
    {f:ι→E→ℝ} (hf:∀i,ContDiffOn ℝ ∞ (f i) U) (n:ℕ) :
    ∃ A:ℝ,1≤A ∧ ∀ i k, k≤n→∀ x∈K,‖iteratedFDeriv ℝ k (f i) x‖≤A := by
  classical
  have hex (j:ι×Fin (n+1)) :
      ∃ C:ℝ,0≤C ∧ ∀x∈K,‖iteratedFDeriv ℝ (j.2:ℕ) (f j.1) x‖≤C := by
    have hcont := (hf j.1).continuousOn_iteratedFDerivWithin (m:=(j.2:ℕ)) (by simp) hU.uniqueDiffOn
    have heq (x:E) (hx:x∈K) :
        iteratedFDerivWithin ℝ (j.2:ℕ) (f j.1) U x=
          iteratedFDeriv ℝ (j.2:ℕ) (f j.1) x :=
      iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
        (((hf j.1).of_le (by simp)).contDiffAt (hU.mem_nhds (hsub hx))) (hsub hx)
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
      ((hcont.mono hsub).congr (fun x hx=>(heq x hx).symm))
    exact ⟨|C|,abs_nonneg _,fun x hx=>(hC x hx).trans (le_abs_self _)⟩
  choose C hC hjet using hex
  have hsum : 0 ≤ ∑ j : ι × Fin (n+1), C j :=
    Finset.sum_nonneg (fun j _ => hC j)
  refine ⟨1 + (∑ j : ι × Fin (n+1), C j), by linarith only [hsum], ?_⟩
  intro i k hk x hx
  let j : ι × Fin (n+1) :=(i,⟨k,by omega⟩)
  exact (hjet j x hx).trans (by
    have h:=Finset.single_le_sum (f:=C) (fun j (_:j∈Finset.univ)=>hC j) (Finset.mem_univ j)
    linarith)

def mixedQuadraticExponent {ι:Type*} [Fintype ι] (a u v:ι→E→ℝ)
    (w:ι→ℂ) : E→ℂ :=
  coeffExponent (fun i x=>a i x*(u i x*v i x)) w

theorem mixed_quadratic_gaussian_jets {ι:Type*} [Fintype ι]
    {U:Set E} (hU:IsOpen U) {x:E} (hx:x∈U)
    {a u v:ι→E→ℝ} {w:ι→ℂ}
    (ha:∀i,ContDiffOn ℝ ∞ (a i) U) (hu:∀i,ContDiffOn ℝ ∞ (u i) U)
    (hv:∀i,ContDiffOn ℝ ∞ (v i) U)
    (n:ℕ) {A p Q c:ℝ} (hA:1≤A) (hp:1≤p) (hQ:0≤Q) (hc:0<c)
    (hw:∀i,‖w i‖≤1)
    (haj:∀ i k, k≤n→‖iteratedFDeriv ℝ k (a i) x‖≤A*p^k)
    (huj:∀ i k, k≤n→‖iteratedFDeriv ℝ k (u i) x‖≤A*Real.sqrt (1+Q)*p^k)
    (hvj:∀ i k, k≤n→‖iteratedFDeriv ℝ k (v i) x‖≤A*Real.sqrt (1+Q)*p^k)
    (hre:(mixedQuadraticExponent a u v w x).re≤ -c*Q) :
    let M := 1+(Fintype.card ι:ℝ)*A^3*3^n
    ‖iteratedFDeriv ℝ n (fun y=>Complex.exp (mixedQuadraticExponent a u v w y)) x‖≤
      p^n*((n.factorial:ℝ)^2*M^n*(2/c)^n*Real.exp (c/2))*Real.exp (-(c/2)*Q) := by
  classical
  intro M
  have hM : 1 ≤ M := by
    unfold M
    have ht : 0 ≤ (Fintype.card ι : ℝ)*A^3*3^n := by positivity
    linarith
  have hs : ContDiffOn ℝ ∞ (mixedQuadraticExponent a u v w) U :=
    coeffExponent_smooth (fun i=>(ha i).mul ((hu i).mul (hv i))) w
  apply scaled_gaussian_jet_absorption hU hs hx n hM hc hQ hp hre
  intro k hk hkn
  let F:=fun (i:ι) (y:E)=>a i y*(u i y*v i y)
  have hf (i:ι):ContDiffOn ℝ ∞ (F i) U := (ha i).mul ((hu i).mul (hv i))
  have hj (i:ι):‖iteratedFDeriv ℝ k (F i) x‖≤
      (A^3*3^n)*(1+Q)*p^k := by
    have h:=scaled_quadratic_term_jets hU hx (ha i) (hu i) (hv i) k
      (zero_le_one.trans hA) (zero_le_one.trans hp) hQ
      (fun j hj=>haj i j (hj.trans hkn))
      (fun j hj=>huj i j (hj.trans hkn))
      (fun j hj=>hvj i j (hj.trans hkn))
    exact h.trans (by gcongr; norm_num)
  have hcw (i:ι) : ContDiffAt ℝ k (fun y=>F i y • w i) x :=
    (((hf i).smul contDiffOn_const).of_le (by simp)).contDiffAt (hU.mem_nhds hx)
  have hj' (i:ι):‖iteratedFDeriv ℝ k (fun y=>F i y • w i) x‖≤
      (A^3*3^n)*(1+Q)*p^k := by
    let L:ℝ→L[ℝ]ℂ:=(ContinuousLinearMap.id ℝ ℝ).smulRight (w i)
    have hh:= L.norm_iteratedFDeriv_comp_left (n:=k)
      ((hf i).contDiffAt (hU.mem_nhds hx)) (by simp)
    change ‖iteratedFDeriv ℝ k (fun y=>F i y • w i) x‖≤_ at hh
    exact hh.trans ((mul_le_mul ((scalar_coefficient_clm_bound _).trans (hw i))
      (hj i) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  unfold mixedQuadraticExponent coeffExponent
  change ‖iteratedFDeriv ℝ k (fun y=>∑ i,F i y • w i) x‖≤_
  rw [iteratedFDeriv_fun_sum_apply (u:=Finset.univ) (fun i _=>hcw i)]
  calc
    _ ≤ ∑ i:ι,‖iteratedFDeriv ℝ k (fun y=>F i y • w i) x‖ := norm_sum_le _ _
    _ ≤ ∑ _i:ι,(A^3*3^n)*(1+Q)*p^k := Finset.sum_le_sum (fun i _=>hj' i)
    _ = ((Fintype.card ι:ℝ)*A^3*3^n)*(1+Q)*p^k := by simp [mul_assoc]
    _ ≤ M*(1+Q)*p^k := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold M
      linarith

#print axioms compact_finite_chart_jets
#print axioms mixed_quadratic_gaussian_jets

end Wigner.Opposing.Tube
