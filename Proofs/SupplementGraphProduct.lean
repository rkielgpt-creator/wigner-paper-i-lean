module
public import SupplementGraphFlow

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix
variable {S T A B : Mat d} {U V : ℝ → Lift d} {hd : 0 < d} {t : ℝ}

def compose (U V : ℝ → Lift d) (t : ℝ) := (V t).trans (U t)

theorem LeftAt.mul (h : LeftAt hd U S A t) (g : LeftAt hd V T B t) :
    LeftAt hd (compose U V) (S*T) (A + push S B) t := by
  refine ⟨fun v => h.strong.vary le_rfl (g.strong v),
    (Matrix.symplecticGroup _ _).mul_mem h.sympl g.sympl,?_,
    h.symm.add (push_symm S g.symm),?_⟩
  · intro u v x
    change wg (U t (V t u)) (U t (V t v)) x = _
    rw [h.cov,g.cov,Matrix.mulVec_mulVec,Matrix.mul_inv_rev]
  · intro x
    obtain ⟨y,hy,hdy⟩ := g.deriv x
    obtain ⟨z,hz,hdz⟩ := h.deriv y
    refine ⟨z,show U t (V t _) = _ by rw [hy,hz],?_⟩
    have he : HasDerivAt (fun s => U s (V t (embed hd x))) (I • symbol hd A z) t := by
      rw [hy]
      exact hdz
    have hh := h.strong.product hdy he
    rw [map_smul,h.cov.symbol_map (inv_sympl h.sympl) hd g.symm y z hz,add_comm,
      ←smul_add] at hh
    rw [map_add,FunLike.coe_add,Pi.add_apply]
    exact hh

theorem BodyAt.shift {r : ℝ} (h : BodyAt hd U S A (t+r)) :
    BodyAt hd (fun u => U (u+r)) S A t := by
  refine ⟨fun v => (h.strong v).comp (f := fun s => s+r) (by fun_prop),
    h.sympl,h.cov,h.symm,?_⟩
  intro x
  have hx := (h.deriv x).scomp t ((hasDerivAt_id' t).add_const r)
  rw [one_smul] at hx
  exact hx

#print axioms LeftAt.mul
end Flandrin.Graph
