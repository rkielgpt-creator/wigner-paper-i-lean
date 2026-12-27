module
public import PhysicalFiniteSupports
public import CompactRayleigh
public import CommutingTangents

@[expose] public section
namespace Flandrin
open MeasureTheory Real Set Finset Complex
open scoped ComplexInnerProductSpace
noncomputable section
theorem full_hermite_mass (d:ℕ)(k:Fin d→ℕ):
 (∫x,(wignerPhase (physicalHermite k) (physicalHermite k) x).re ∂phaseVolume d)=1:=by
 have h:=hermite_region_real k (Set.univ) MeasurableSet.univ
 have j:=mode_tilt k (1:Fin d→ℝ) (fun _=>zero_lt_one) 0 le_rfl
 simpa using (by simpa using h: (∫x,(wignerPhase (physicalHermite k) (physicalHermite k) x).re ∂phaseVolume d)=∫y,modeWeight k 1 y ∂radiiAxis d).trans (by simpa using j)
theorem physical_finite_family_operator {d:ℕ}{ι:Type*}[Nonempty ι](k:Fin (d+1)→ℕ)(D:Set (Fin (d+1)→ℝ))
 (hm:MeasurableSet D)(a:ι→Fin (d+1)→ℝ)(R M δ:ℝ)(hR:0<R)
 (hp:∀i j,0<a i j)(hnear:∀i j,|a i j-1|<δ)
 (hc:∀i,energies ⁻¹' D⊆phaseCut (a i) R)
 (hs:∀x:PhaseX (d+1),energies x∉D→∃i,x∉phaseCut (a i) R)
 (hmass:max 1 M<∫y in D,modeWeight k 1 y ∂radiiAxis (d+1)):
 ∃S:Finset (Fin (d+1)→ℝ), S.Nonempty ∧ (∀v∈S,∀j,0<v j∧|v j-1|<δ) ∧
  IsCompact (⋂v∈S,phaseCut v R) ∧ ‖physicalHermite k‖=1 ∧
  ∃A:PhysicalH (d+1)→L[ℂ]PhysicalH (d+1),IsSelfAdjoint A ∧ M<‖A‖ ∧
    M<(⟪physicalHermite k,A (physicalHermite k)⟫:ℂ).re ∧
    ∀F H:PhysicalH (d+1),(∫x in ⋂v∈S,phaseCut v R,wignerPhase F H x ∂phaseVolume (d+1))=⟪H,A F⟫:=by
 classical
 obtain ⟨T,hT⟩:=hermite_finite_supports k D hm a R (max 1 M) hc hs hmass
 have hn:T.Nonempty:=by
  by_contra h
  have h0:T=∅:=Finset.not_nonempty_iff_eq_empty.mp h
  have hbad:max 1 M<1:=by simpa [h0,full_hermite_mass] using hT
  exact (not_lt_of_ge (le_max_left (1:ℝ) M)) hbad
 let S:=T.image a
 have he:(⋂v∈S,phaseCut v R)=(⋂i∈T,phaseCut (a i) R):=by ext x;simp [S]
 have hpS(v)(hv:v∈S):∀j,0<v j∧|v j-1|<δ:=by
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv;exact fun j=>⟨hp i j,hnear i j⟩
 obtain ⟨i,hi⟩:=hn
 have hcompact:IsCompact (⋂v∈S,phaseCut v R):=by
  apply (phaseCut_compact (a i) (hp i) R hR.le).of_isClosed_subset (isClosed_iInter fun v=>isClosed_iInter fun _=>phaseCut_closed v R)
  exact fun x hx=>Set.mem_iInter₂.mp hx (a i) (Finset.mem_image_of_mem _ hi)
 have hunit:‖physicalHermite k‖=1:=(hermite_orthonormal (d+1)).norm_eq_one k
 apply Exists.intro S
 refine ⟨⟨a i,Finset.mem_image_of_mem _ hi⟩,hpS,hcompact,hunit,?_⟩
 apply compact_large_operator _ hcompact _ hunit
 rw [he];exact (le_max_right 1 M).trans_lt hT
#print axioms full_hermite_mass
#print axioms physical_finite_family_operator
end
end Flandrin