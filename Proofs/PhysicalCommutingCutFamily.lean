module
public import PhysicalEllipsoidCommutation
public import Localization
public import Mass

@[expose] public section
namespace Flandrin
open Real Set MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
/-- Simultaneous, physical commutation for the Weyl quantizations of the
actual diagonal ellipsoid masks, with their common geometric threshold, and
the strict contraction for each. The oscillator rates are RECIPROCALS of the
coefficients in the defining quadratic inequalities. -/
theorem physical_commuting_cut_family {d:ℕ}(S:Finset (Fin (d+1)→ℝ))(R:ℝ)(hR:0<R)
 (hS:∀a∈S,∀i,0<a i):
 ∃B:({a:Fin (d+1)→ℝ//a∈S})→PhysicalH (d+1)→L[ℂ]PhysicalH (d+1),
  (∀a,0<‖B a‖∧‖B a‖<1∧∀f g:PhysicalH (d+1),(∫x in phaseCut a.1 R,wignerPhase f g x ∂phaseVolume (d+1))=⟪g,B a f⟫)∧
  ∀a b,(B a).comp (B b)=(B b).comp (B a):=by
 let r:=fun a:{a:Fin (d+1)→ℝ//a∈S}=>fun i:Fin (d+1)=>(a.1 i)⁻¹
 have hp(a)(i):0<r a i:=inv_pos.mpr (hS a.1 a.2 i)
 refine ⟨fun a=>ellipsoidDiag (r a) (hp a) R hR,?_,?_⟩
 · intro a
   have h:=vacuumMass_pos_lt_one (r a) (hp a) R hR
   rw [ellipseDiag_norm]
   refine ⟨h.1,h.2,?_⟩
   intro f g
   simpa [r] using diagonal_physical_localization (r a) (hp a) R hR f g
 · intro a b;exact physical_ellipsoid_diagonal_commute (r a) (r b) (hp a) (hp b) R R hR hR
#print axioms physical_commuting_cut_family
end
end Flandrin