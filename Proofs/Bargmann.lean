module
public import GramLift
public import Features
public import PacketSpace

@[expose] public section
namespace Flandrin
open Complex MeasureTheory Finset
open scoped ComplexConjugate ComplexInnerProductSpace BigOperators
noncomputable section
def gramMass (d:ℕ) : ℝ := (Real.sqrt Real.pi)^d
theorem gramMass_pos (d:ℕ) : 0<gramMass d := pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _
def scaledFeature {d:ℕ} (z:Fin d→ℂ) := (Real.sqrt (gramMass d):ℂ) • feature z
theorem scaled_gram {d:ℕ} (z w:Fin d→ℂ) :
    ⟪scaledFeature w,scaledFeature z⟫=⟪packetLp w,packetLp z⟫ := by
  unfold scaledFeature
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,feature_gram,packetLp_gram,←mul_assoc,←sq]
  have hs : (Real.sqrt (gramMass d):ℂ)^2=(gramMass d:ℂ) := by exact_mod_cast Real.sq_sqrt (gramMass_pos d).le
  rw [hs]; simp [gramMass]
theorem exists_bargmann (d:ℕ) : ∃T:PhysicalH d→ₗᵢ[ℂ]FockH d,∀z,T (packetLp z)=scaledFeature z :=
  coherent_gram_lift _ _ (packetLp_dense d) (fun w z=>scaled_gram z w)
def bargmann (d:ℕ) := Classical.choose (exists_bargmann d)
theorem bargmann_packet {d:ℕ} (z:Fin d→ℂ) : bargmann d (packetLp z)=scaledFeature z :=
  Classical.choose_spec (exists_bargmann d) z
theorem feature_vacuum {d:ℕ} : feature (fun _:Fin d=>0)=lp.single 2 (fun _:Fin d=>0) (1:ℂ) := by
  classical
  ext k
  change gammaCoeff (fun _=>0) k=_
  by_cases h:k=(fun _=>0)
  · subst k; simp [gammaCoeff]
  · rw [lp.single_apply_ne _ _ _ h]
    obtain ⟨i,hi⟩ : ∃i,k i≠0 := by simpa only [funext_iff,not_forall] using h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
#print axioms bargmann_packet
#print axioms feature_vacuum
end
end Flandrin
