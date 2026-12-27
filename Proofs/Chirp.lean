module
public import WignerN

@[expose] public section
namespace Flandrin
open Complex MeasureTheory Finset
open scoped ComplexConjugate BigOperators
noncomputable section
def phI (t:ℝ) := Complex.exp (I*(t:ℂ))
theorem phI_add (s t:ℝ) : phI (s+t)=phI s*phI t := by simp [phI,mul_add,Complex.exp_add]
theorem phI_conj (t:ℝ) : conj (phI t)=phI (-t) := by rw [phI,←Complex.exp_conj]; simp [phI]
def dotPh {d:ℕ} (u p:Fin d→ℝ) := ∑i,u i*p i
theorem oscillation_eq {d:ℕ} (u p:Fin d→ℝ) :
    Complex.exp (∑i,-(I*(u i)*(p i))) = phI (-dotPh u p) := by
  unfold phI dotPh; congr 1; push_cast
  simp only [mul_neg,Finset.mul_sum,←Finset.sum_neg_distrib,mul_assoc]
def qB {d:ℕ} (B:Fin d→Fin d→ℝ) (x:Fin d→ℝ) := ∑i,∑j,B i j*x i*x j
def Bvec {d:ℕ} (B:Fin d→Fin d→ℝ) (q:Fin d→ℝ) (i:Fin d) := ∑j,B i j*q j
theorem qB_difference {d:ℕ} (B:Fin d→Fin d→ℝ) (hB:∀i j,B i j=B j i) (q u:Fin d→ℝ) :
    qB B (fun i=>q i+u i/2)-qB B (fun i=>q i-u i/2)=2*dotPh u (Bvec B q) := by
  let P (i j:Fin d) := B i j*u i*q j
  have S : (∑i,∑j,P j i)=∑i,∑j,P i j := Finset.sum_comm
  unfold qB dotPh Bvec
  simp only [←Finset.sum_sub_distrib,Finset.mul_sum]
  calc
    _ = ∑i,∑j,(P i j+P j i) := by
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
      unfold P; rw [←hB i j]; ring
    _ = 2*∑i,∑j,P i j := by simp only [Finset.sum_add_distrib,S]; ring
    _ = _ := by
      simp_rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; dsimp [P]; ring
def rawChirp {d:ℕ} (B:Fin d→Fin d→ℝ) (f:(Fin d→ℝ)→ℂ) (x:Fin d→ℝ) := phI (qB B x / 2)*f x
set_option maxHeartbeats 1000000 in
theorem wigner_chirp_raw {d:ℕ} (B:Fin d→Fin d→ℝ) (hB:∀i j,B i j=B j i)
    (f g:(Fin d→ℝ)→ℂ) (q p:Fin d→ℝ) :
    wignerN (rawChirp B f) (rawChirp B g) q p=wignerN f g q (p-Bvec B q) := by
  unfold wignerN; apply congrArg (fun t:ℂ=>(1/(2*(Real.pi:ℂ)))^d*t); apply integral_congr_ae; apply Filter.Eventually.of_forall; intro u
  let xp (i:Fin d):=q i+u i/2
  let xm (i:Fin d):=q i-u i/2
  have H : -dotPh u p + qB B xp/2 + -(qB B xm/2) = -dotPh u (p-Bvec B q) := by
    have h := qB_difference B hB q u
    change qB B xp - qB B xm=_ at h
    have hp : dotPh u (p-Bvec B q)=dotPh u p-dotPh u (Bvec B q) := by simp [dotPh,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
    rw [hp]; linarith
  dsimp only
  rw [oscillation_eq u p,oscillation_eq u (p-Bvec B q)]; unfold rawChirp
  rw [map_mul,phI_conj]
  change phI (-dotPh u p)*(phI (qB B xp/2)*f xp)*(phI (-(qB B xm/2))*conj (g xm))=_
  rw [←H,phI_add,phI_add]; ring
#print axioms wigner_chirp_raw
end
end Flandrin
