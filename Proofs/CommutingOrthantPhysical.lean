module
public import PhysicalFiniteFamilyOperator
public import CommutingGradientSupport

@[expose] public section
namespace Flandrin
open Set MeasureTheory Real Finset Complex
open scoped ComplexInnerProductSpace 
noncomputable section
theorem cutDot_orthant_bounds {d:ℕ}(v x:Fin d→ℝ)(e:ℝ)(hv:∀i,1-e≤v i∧v i≤1+e)(hx:∀i,0≤x i):
 (1-e)*∑i,x i≤cutDot v x∧cutDot v x≤(1+e)*∑i,x i:=by
 unfold cutDot;rw [Finset.mul_sum,Finset.mul_sum]
 exact ⟨sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (hv i).1 (hx i),sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (hv i).2 (hx i)⟩
/-- Converting differentiable convex squared-radius energies to genuine
finite near-isotropic physical ellipsoid families. The tangent hypothesis is
a first-order support statement on the orthant, not a hidden Wigner bound. -/
theorem orthant_excess_to_ellipsoids {d:ℕ}(k:Fin (d+1)→ℕ)(F:(Fin (d+1)→ℝ)→ℝ)(g:(Fin (d+1)→ℝ)→Fin (d+1)→ℝ)
 (R M δ e:ℝ)(hR:0<R)(he:0≤e)(heu:e≤1/12)(hδ:9*e<δ)
 (hm:Measurable F)(hzero:F 0=0)
 (hc:∀x:Fin (d+1)→ℝ,(∀i,0≤x i)→ContinuousOn (fun s:ℝ=>F (s • x)) (Icc 0 1))
 (hg:∀y,(∀i,0≤y i)→∀j,1-e≤g y j∧g y j≤1+e)
 (ht:∀x y,(∀i,0≤x i)→(∀i,0≤y i)→F y+cutDot (g y) (x-y)≤F x)
 (hlarge:max 1 M<∫y in {y|F y≤R},modeWeight k 1 y ∂radiiAxis (d+1)):
 ∃S:Finset (Fin (d+1)→ℝ),S.Nonempty ∧ (∀v∈S,∀j,0<v j∧|v j-1|<δ) ∧
  IsCompact (⋂v∈S,phaseCut v R) ∧ ‖physicalHermite k‖=1 ∧
  ∃A:PhysicalH (d+1)→L[ℂ]PhysicalH (d+1),IsSelfAdjoint A ∧ M<‖A‖ ∧
   M<(⟪physicalHermite k,A (physicalHermite k)⟫:ℂ).re ∧
   ∀u v:PhysicalH (d+1),(∫x in ⋂r∈S,phaseCut r R,wignerPhase u v x ∂phaseVolume (d+1))=⟪v,A u⟫:=by
 classical
 have zeroN:∀i:Fin (d+1),0≤(0:Fin (d+1)→ℝ) i:=fun i=>le_rfl
 have low(x:Fin (d+1)→ℝ)(hx:∀i,0≤x i):(1-e)*∑i,x i≤F x:=by
  have h:=ht x 0 hx zeroN
  rw [hzero,sub_zero,zero_add] at h
  exact (cutDot_orthant_bounds _ x e (hg 0 zeroN) hx).1.trans h
 have pay(y:Fin (d+1)→ℝ)(hy:∀i,0≤y i):F y≤cutDot (g y) y:=by
  have h:=ht 0 y zeroN hy
  rw [hzero,cutDot_sub] at h;simp [cutDot] at h ⊢;linarith
 have hp(y:Fin (d+1)→ℝ)(hy:∀i,0≤y i)(hr:F y=R):0<cutDot (g y) y:=by linarith [pay y hy]
 let Y:Type:={y:Fin (d+1)→ℝ//(∀i,0≤y i) ∧ F y=R}
 let v:=fun y:Y=>(R/cutDot (g y.1) y.1) • (g y.1)
 have rates(y:Y):
   (∀i,1-9*e≤v y i∧v y i≤1+9*e) ∧ (∀x,cutDot (v y) x≤R↔cutDot (g y.1) x≤cutDot (g y.1) y.1):=by
  let t:=∑i,y.1 i
  have hsum:(1-e)*t≤R:=(low y.1 y.2.1).trans_eq y.2.2
  have U:cutDot (g y.1) y.1≤(1+e)*t:=(cutDot_orthant_bounds _ _ e (hg y.1 y.2.1) y.2.1).2
  have htr: t≤R/(1-e):=(le_div_iff₀ (by linarith)).mpr (by linarith)
  have hx:(1+e)*(R/(1-e))≤(1+3*e)*R:=by
   rw [←mul_div_assoc,div_le_iff₀ (by linarith:0<1-e)]
   calc (1+e)*R≤((1+3*e)*(1-e))*R:=by
         apply mul_le_mul_of_nonneg_right _ hR.le
         nlinarith [mul_nonneg he (show 0≤1-3*e by linarith)]
        _ = _:=by ring
  have hw:(1-3*e)*R≤cutDot (g y.1) y.1 ∧ cutDot (g y.1) y.1≤(1+3*e)*R:=
   ⟨by have h:=pay y.1 y.2.1;rw [y.2.2] at h;nlinarith [mul_nonneg he hR.le],
    U.trans ((mul_le_mul_of_nonneg_left htr (by linarith)).trans hx)⟩
  have H:=normalized_tangent_bound (g y.1) y.1 R (3*e) hR (by linarith) (by linarith) (fun i=>⟨by linarith [(hg y.1 y.2.1 i).1],by linarith [(hg y.1 y.2.1 i).2]⟩) hw
  exact ⟨fun i=>⟨by linarith [(H.1 i).1],by linarith [(H.1 i).2]⟩,H.2⟩
 have hR0:F 0<R:=by rwa [hzero]
 have hyexist:Nonempty Y:=by
  let x:Fin (d+1)→ℝ:=Pi.single 0 (2*R+1)
  have hx:∀j,0≤x j:=by
   intro j
   by_cases hj:j=0
   · subst j; simp [x]; linarith
   · simp [x,Pi.single_eq_of_ne hj]
  have hsum:∑j,x j=2*R+1:=by simp [x]
  have h0:=low x hx;rw [hsum] at h0
  have h1:R<F x:=by nlinarith [mul_nonneg (show 0≤1-2*e by linarith) hR.le]
  obtain ⟨y,hy,hr,_⟩:=orthant_tangent_separates_on_ray F g hc R hR0 hp x hx h1
  exact ⟨⟨y,hy,hr⟩⟩
 letI : Nonempty Y:=hyexist
 have en(x:PhaseX (d+1))(i):0≤energies x i:=by unfold energies energyOne;positivity
 apply physical_finite_family_operator k {y|F y≤R} (measurableSet_le hm measurable_const) v R M δ hR (fun y i=>by have h:=(rates y).1 i;linarith [h.1]) (fun y i=>abs_lt.mpr ⟨by linarith [((rates y).1 i).1],by linarith [((rates y).1 i).2]⟩) _ _ hlarge
 · intro y x hx
   change cutDot (v y) (energies x)≤R
   apply ((rates y).2 _).mpr
   have H:=ht (energies x) y.1 (en x) y.2.1
   rw [cutDot_sub,y.2.2] at H
   change F (energies x)≤R at hx;linarith
 · intro x hx
   change ¬F (energies x)≤R at hx
   obtain ⟨y,hy,hr,hstrict⟩:=orthant_tangent_separates_on_ray F g hc R hR0 hp (energies x) (en x) (lt_of_not_ge hx)
   let z:Y:=⟨y,hy,hr⟩
   exact ⟨z,fun hz=>(not_le_of_gt hstrict) (((rates z).2 _).mp hz)⟩
#print axioms orthant_excess_to_ellipsoids
end
end Flandrin