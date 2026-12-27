module
public import CommutingUniformSignedJets
public import CommutingThreshold
public import CommutingTiltIntegrable
public import CommutingAssemblyScale
public import CommutingGrowthScale
public import CommutingEnergyGeometry
public import CommutingOrthantPhysical

@[expose] public section
namespace Flandrin
open MeasureTheory Real Set Finset
set_option maxHeartbeats 1500000
open scoped ComplexInnerProductSpace
noncomputable section
/-- In each fixed physical dimension at least five, a finite intersection of
centered ellipsoids diagonal in one common system, with ONE positive
threshold and arbitrary spectral closeness to the identity, already gives a
large positive Hermite Rayleigh quotient. Its operator is not the product
of the commuting individual cutoffs. The finite count is not uniform. -/
theorem finite_near_commuting_intersection (d:ℕ)(hd:5≤d)(M δ:ℝ)(hδ:0<δ):
 ∃R:ℝ,0<R ∧ ∃S:Finset (Fin d→ℝ),S.Nonempty ∧ (∀v∈S,∀j,0<v j∧|v j-1|<δ) ∧
  IsCompact (⋂v∈S,phaseCut v R) ∧ ∃n:ℕ,
  let G:=physicalHermite (fun _:Fin d=>n)
  ‖G‖=1 ∧ ∃A:PhysicalH d→L[ℂ]PhysicalH d,IsSelfAdjoint A ∧ M<‖A‖ ∧ M<(⟪G,A G⟫:ℂ).re ∧
  ∀u v:PhysicalH d,(∫x in ⋂r∈S,phaseCut r R,wignerPhase u v x ∂phaseVolume d)=⟪v,A u⟫:=by
 classical
 cases d with
 | zero=>omega
 | succ d=>
  obtain ⟨K,hK,HK⟩:=normalized_signed_bulk_jets
  let B:=(4*K)^(d+1)
  have hB:0<B:=by dsimp [B];positivity
  obtain ⟨b,C,hb,hb1,hC,he,hδb,HC⟩:=commuting_parameters B δ hB hδ
  let c:ℝ:=Real.exp (-1)/100
  have hc:0<c:=by dsimp [c];positivity
  obtain ⟨m,hm,hmass⟩:=choose_commuting_scale hd c b C (max 1 M) hc hb hC
  let n:=2*m*(m+1)
  let E:=2*(n:ℝ)+1
  have hn:20≤n:=by dsimp [n];nlinarith
  have hn1:1≤n:=by omega
  have hE:40≤E:=by dsimp [E];exact_mod_cast (show 40≤2*n+1 by omega)
  have he0:0<E:=by linarith
  let a:=b/(C*E)
  have ha:0<a:=div_pos hb (mul_pos hC he0)
  obtain ⟨hden,hgain,hgrad⟩:=HC E (by linarith)
  let g:=signedBulk n
  let F:=logProductEnergy (d:=d+1) E b a g
  have H:Jet2Bound g K:=HK n hE
  have hz(u:ℝ)(hu:E<u):g u=0:=by
   have hb0:bulkCut (u/E)=0:=by
    by_contra h;have z:=(bulk_local he0 h).2
    have h:1<u/E:=(one_lt_div he0).mpr hu
    linarith
   change Real.sqrt E*bulkCut (u/E)*radial n 1 u=0;rw [hb0];ring
  have G0:g 0=0:=by
   have hb0:bulkCut (0/E)=0:=by
    by_contra h;have z:=(bulk_local he0 h).1;simp at z;linarith
   change Real.sqrt E*bulkCut (0/E)*radial n 1 0=0;rw [hb0];ring
  have F0:F 0=0:=by
    dsimp [F,logProductEnergy,logBasePotential];simp [G0]
  have hmF:Measurable F:=by
   have hg:Measurable g:=H.diff.continuous.measurable
   change Measurable (fun x:Fin (d+1)→ℝ=>(∑i,(x i-E*Real.log (1+b*(1-Real.exp (-(x i/E))))))-E*Real.log (1+(a/E)*∏i,g (x i)))
   fun_prop
  have hcont(x:Fin (d+1)→ℝ)(hx:∀i,0≤x i):ContinuousOn (fun s:ℝ=>F (s • x)) (Icc 0 1):=by
   intro s hs
   have hy(i):0≤(s • x) i:=mul_nonneg hs.1 (hx i)
   have hf:=logEnergy_orthant_diff he0 hb.le ha.le g H hden (s • x) hy
   have hl:Continuous (fun z:ℝ=>z • x):=by fun_prop
   exact (hf.continuousAt.comp (f:=fun z:ℝ=>z • x) (x:=s) hl.continuousAt).continuousWithinAt
  have Hgrad(y:Fin (d+1)→ℝ)(hy:∀i,0≤y i)(j:Fin (d+1)):
   1-2*b≤orthantGrad F y j∧orthantGrad F y j≤1+2*b:=by
   have H:=logEnergy_gradient_bound he0 hb.le ha.le g H hden y hy j
   exact ⟨by linarith [H.1],by linarith [H.2]⟩
  have Ht(x y:Fin (d+1)→ℝ)(hx:∀i,0≤x i)(hy:∀i,0≤y i):
   F y+cutDot (orthantGrad F y) (x-y)≤F x:=logEnergy_tangent he0 hb.le hb1 ha.le g H hz hden hgain x y hx hy
  have Hpos(x:Fin (d+1)→ℝ)(hx:∀i,0≤x i):0≤F x:=by
   have h:=Ht x 0 hx (fun i=>le_rfl);rw [F0,zero_add,sub_zero] at h
   exact (sum_nonneg fun i _=>mul_nonneg (by have h1:=(Hgrad 0 (fun i=>le_rfl) i).1;linarith) (hx i)).trans h
  have hlog(x:Fin (d+1)→ℝ)(_hx:∀i,0≤x i):0<1+(a/E)*∏i,g (x i):=by
   have h1:=log_denominator_lower he0 ha.le g H hden x 0 0
   simp [lineTensor] at h1;linarith
  have hU:=signed_base_integrable n (inv_nonneg.mpr he0.le) b
  have hV:=signed_weighted_integrable n (inv_nonneg.mpr he0.le) b g H
  have hv:=weighted_bulk_positive n hn1 hb.le hV
  have hu:=tilt_baseline_bound n (inv_nonneg.mpr he0.le) hb.le
  have hr:max 1 M< -(1+2*b)^(d+1)+(a/E)*(c*Real.sqrt E)^(d+1):=by
   have hh:a/E=b/(C*E^2):=by dsimp [a];ring
   rw [hh];exact hmass
  have gain:=moment_power_gain hb.le ha.le he0 hc hu (show c*Real.sqrt E≤_ from (by convert hv.le using 1 <;> dsimp [c,E] <;> ring)) hr
  obtain ⟨R,hR,hmR⟩:=logProduct_threshold (d:=d+1) (n:=n) he0 hb.le g hmF Hpos hlog hU hV (show 0≤max 1 M by linarith [le_max_left (1:ℝ) M]) gain
  obtain ⟨S,hS,hvS,hcomp,hunit,hop⟩:=orthant_excess_to_ellipsoids (fun _:Fin (d+1)=>n) F (orthantGrad F) R M δ (2*b) hR (by positivity) he hδb hmF F0 hcont Hgrad Ht hmR
  exact ⟨R,hR,S,hS,hvS,hcomp,n,hunit,hop⟩
#print axioms finite_near_commuting_intersection
end
end Flandrin