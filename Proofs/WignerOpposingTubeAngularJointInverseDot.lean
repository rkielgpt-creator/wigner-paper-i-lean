module
public import WignerOpposingTubeAngularMorseDot
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public section

/-! Joint parameter inverse, including its actual smoothness and
uniqueness on the monotone chart. This is the block-triangular
Jacobian argument required to differentiate the angular Morse
change of variables in U,W and the other fixed band parameters. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Filter Set
open scoped ContDiff Topology

section Triangular

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def tubeTriangularLinear (D:E×ℝ→L[ℝ]ℝ) : E×ℝ→L[ℝ](E×ℝ) :=
  (ContinuousLinearMap.fst ℝ E ℝ).prod D

theorem tubeTriangularLinear_apply (D:E×ℝ→L[ℝ]ℝ) (x:E×ℝ) :
    tubeTriangularLinear D x=(x.1,D x) := rfl

theorem tubeTriangularLinear_decomp (D:E×ℝ→L[ℝ]ℝ) (x:E×ℝ) :
    D x=D (x.1,0)+x.2*D (0,1) := by
  have he:x=(x.1,0)+x.2 • ((0,1):E×ℝ) := by
    ext <;> simp
  conv_lhs=>rw [he]
  rw [map_add,map_smul,smul_eq_mul]

theorem tubeTriangularLinear_bijective (D:E×ℝ→L[ℝ]ℝ)
    (hD:D (0,1)≠0) : Function.Bijective (tubeTriangularLinear D) := by
  constructor
  · intro x y h
    have h1:x.1=y.1:=by
      have hh:=congrArg (fun p:E×ℝ=>p.1) h
      exact hh
    have h2:D x=D y:=by
      have hh:=congrArg (fun p:E×ℝ=>p.2) h
      exact hh
    rw [tubeTriangularLinear_decomp D x,tubeTriangularLinear_decomp D y,h1] at h2
    have h3:x.2*D (0,1)=y.2*D (0,1):=add_left_cancel h2
    exact Prod.ext h1 (mul_right_cancel₀ hD h3)
  · intro y
    let x:E×ℝ:=(y.1,(y.2-D (y.1,0))/D (0,1))
    refine ⟨x,?_⟩
    rw [tubeTriangularLinear_apply,tubeTriangularLinear_decomp]
    apply Prod.ext
    · rfl
    · change D (y.1,0)+(y.2-D (y.1,0))/D (0,1)*D (0,1)=y.2
      rw [div_mul_cancel₀ _ hD]
      ring

def tubeTriangularEquiv (D:E×ℝ→L[ℝ]ℝ) (hD:D (0,1)≠0) :
    (E×ℝ)≃L[ℝ](E×ℝ) :=
  ContinuousLinearEquiv.ofBijective (tubeTriangularLinear D)
    (LinearMap.ker_eq_bot.mpr (tubeTriangularLinear_bijective D hD).1)
    (LinearMap.range_eq_top.mpr (tubeTriangularLinear_bijective D hD).2)

theorem tubeTriangularEquiv_coe (D:E×ℝ→L[ℝ]ℝ) (hD:D (0,1)≠0) :
    (tubeTriangularEquiv D hD:(E×ℝ)→L[ℝ](E×ℝ))=tubeTriangularLinear D :=
  ContinuousLinearEquiv.coe_ofBijective _ _ _

def tubeTriangular (v:E×ℝ→ℝ) (x:E×ℝ):E×ℝ:=(x.1,v x)

theorem tubeTriangular_derivative_second {v:E×ℝ→ℝ} {x:E×ℝ}
    (hv:DifferentiableAt ℝ v x) :
    (fderiv ℝ v x) (0,1)=deriv (fun t=>v (x.1,t)) x.2 := by
  have h:HasFDerivAt (fun t=>v (x.1,t))
      ((fderiv ℝ v x).comp (ContinuousLinearMap.inr ℝ E ℝ)) x.2 :=
    hv.hasFDerivAt.comp x.2 (hasFDerivAt_prodMk_right x.1 x.2)
  have hd:=h.hasDerivAt.deriv
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply] using hd.symm

theorem tubeTriangular_localInverse {v:E×ℝ→ℝ} {x:E×ℝ}
    (hv:ContDiffAt ℝ ∞ v x) (hd:deriv (fun t=>v (x.1,t)) x.2≠0) :
    ∃ G:E×ℝ→E×ℝ,
      ContDiffAt ℝ ∞ G (tubeTriangular v x) ∧
      G (tubeTriangular v x)=x ∧
      (∀ᶠ y in 𝓝 x,G (tubeTriangular v y)=y) ∧
      (∀ᶠ y in 𝓝 (tubeTriangular v x),tubeTriangular v (G y)=y) ∧
      (∀ᶠ y in 𝓝 (tubeTriangular v x),(G y).1=y.1) := by
  let D:=fderiv ℝ v x
  have hvd:DifferentiableAt ℝ v x:=hv.differentiableAt (by simp)
  have hD:D (0,1)≠0:=by rw [tubeTriangular_derivative_second hvd];exact hd
  let T:=tubeTriangularEquiv D hD
  have hF:ContDiffAt ℝ ∞ (tubeTriangular v) x :=
    contDiffAt_fst.prodMk hv
  have hF':HasFDerivAt (tubeTriangular v) (T:(E×ℝ)→L[ℝ](E×ℝ)) x := by
    unfold T
    rw [tubeTriangularEquiv_coe]
    exact hasFDerivAt_fst.prodMk hvd.hasFDerivAt
  have hn:(∞:WithTop ℕ∞)≠0:=by simp
  let G:=hF.localInverse hF' hn
  have hG:=hF.to_localInverse hF' hn
  have hGx:=hF.localInverse_apply_image hF' hn
  have hStrict:=hF.hasStrictFDerivAt hF' hn
  have hleft:∀ᶠ y in 𝓝 x,G (tubeTriangular v y)=y:=hStrict.eventually_left_inverse
  have hright:∀ᶠ y in 𝓝 (tubeTriangular v x),tubeTriangular v (G y)=y:=
    hStrict.eventually_right_inverse
  refine ⟨G,hG,hGx,hleft,hright,?_⟩
  exact hright.mono fun y he=>by
    have hh:=congrArg (fun p:E×ℝ=>p.1) he
    exact hh

/-- Local inverses agree on the actual image of the monotone
rectangular chart. The globally selected inverse has genuine
joint smoothness on its open image. -/
theorem tubeTriangular_globalInverse (v:E×ℝ→ℝ) {D:Set E} {I:Set ℝ}
    (hD:IsOpen D) (hI:IsOpen I)
    (hsmooth:∀ x∈D×ˢ I,ContDiffAt ℝ ∞ v x)
    (hderiv:∀ x∈D×ˢ I,deriv (fun t=>v (x.1,t)) x.2≠0)
    (hmono:∀ p∈D,StrictMonoOn (fun t=>v (p,t)) I) :
    let R:=tubeTriangular v '' (D×ˢ I)
    ∃ G:E×ℝ→E×ℝ,IsOpen R ∧
      (∀ x∈D×ˢ I,G (tubeTriangular v x)=x) ∧
      (∀ y∈R,G y∈D×ˢ I ∧ tubeTriangular v (G y)=y) ∧
      (∀ y∈R,(G y).1=y.1) ∧
      ContDiffOn ℝ ∞ G R := by
  classical
  intro R
  let S:=D×ˢ I
  have hs:IsOpen S:=hD.prod hI
  have hInj:InjOn (tubeTriangular v) S := by
    intro x hx y hy h
    have h1:x.1=y.1:=by
      have hh:=congrArg (fun p:E×ℝ=>p.1) h
      exact hh
    have h2:v x=v y:=by
      have hh:=congrArg (fun p:E×ℝ=>p.2) h
      exact hh
    have h3:(fun t=>v (x.1,t)) x.2=(fun t=>v (x.1,t)) y.2 := by
      calc
        v (x.1,x.2)=v x:=rfl
        _=v y:=h2
        _=v (x.1,y.2):=congrArg v (Prod.ext h1.symm rfl)
    exact Prod.ext h1 ((hmono x.1 hx.1).injOn hx.2 hy.2 h3)
  let G:=fun y:E×ℝ=>if h:y∈R then Classical.choose h else (0,0)
  have hG (y:E×ℝ) (hy:y∈R):G y∈S ∧ tubeTriangular v (G y)=y := by
    rw [show G y=Classical.choose hy by unfold G;rw [dif_pos hy]]
    exact Classical.choose_spec hy
  have hlocal (y:E×ℝ) (hy:y∈R):
      ∃ K:E×ℝ→E×ℝ,ContDiffAt ℝ ∞ K y ∧
        (∀ᶠ z in 𝓝 y,K z∈S ∧ tubeTriangular v (K z)=z) := by
    rcases hy with ⟨x,hx,rfl⟩
    obtain ⟨K,hK,hKx,_,hKr,_⟩:=tubeTriangular_localInverse (hsmooth x hx) (hderiv x hx)
    refine ⟨K,hK,?_⟩
    have hmem:∀ᶠ z in 𝓝 (tubeTriangular v x),K z∈S :=
      hK.continuousAt (by rw [hKx]; exact hs.mem_nhds hx)
    filter_upwards [hmem,hKr] with z hz hzr
    exact ⟨hz,hzr⟩
  have hR:IsOpen R := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨K,hK,hKr⟩:=hlocal y hy
    exact hKr.mono (fun z hz=>⟨K z,hz.1,hz.2⟩)
  refine ⟨G,hR,?_,hG,?_,?_⟩
  · intro x hx
    have hm:tubeTriangular v x∈R:=⟨x,hx,rfl⟩
    exact hInj (hG _ hm).1 hx (hG _ hm).2
  · intro y hy
    have hh:=congrArg (fun p:E×ℝ=>p.1) (hG y hy).2
    exact hh
  · intro y hy
    obtain ⟨K,hK,hKr⟩:=hlocal y hy
    have hEq:G=ᶠ[𝓝 y] K := by
      filter_upwards [hKr] with z hz
      have hm:z∈R:=⟨K z,hz.1,hz.2⟩
      exact hInj (hG z hm).1 hz.1 ((hG z hm).2.trans hz.2.symm)
    exact (hK.congr_of_eventuallyEq hEq).contDiffWithinAt

end Triangular

/-- The actual derived angular chart, with smooth parameter
functions A(p), c(p) and a fixed dyadic sign σ, fits the generic
triangular inverse theorem. -/
theorem tubeAngularMorse_joint_inverse {E:Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A c:E→ℝ} {p:E} {u r σ:ℝ}
    (hA:ContDiffAt ℝ ∞ A p) (hc:ContDiffAt ℝ ∞ c p)
    (hAn:A p≠0) (hσ:σ=1∨σ= -1)
    (hcrit:tubeAngularPhaseD (A p) r (c p)=0)
    (hcurv:3*|A p|/4≤σ*tubeAngularPhaseDD (A p) (c p))
    (hu:|u|<1/4) :
    let V:=fun x:E×ℝ=>tubeAngularMorse (A x.1) (c x.1) σ x.2
    ∃ G:E×ℝ→E×ℝ,
      ContDiffAt ℝ ∞ G (tubeTriangular V (p,u)) ∧
      G (tubeTriangular V (p,u))=(p,u) ∧
      (∀ᶠ y in 𝓝 (p,u),G (tubeTriangular V y)=y) ∧
      (∀ᶠ y in 𝓝 (tubeTriangular V (p,u)),tubeTriangular V (G y)=y) ∧
      (∀ᶠ y in 𝓝 (tubeTriangular V (p,u)),(G y).1=y.1) := by
  intro V
  have hA' := hA.comp (p,u) (contDiffAt_fst : ContDiffAt ℝ ∞ (Prod.fst : E×ℝ→E) (p,u))
  have hc' := hc.comp (p,u) (contDiffAt_fst : ContDiffAt ℝ ∞ (Prod.fst : E×ℝ→E) (p,u))
  let P:E×ℝ→(ℝ×ℝ)×ℝ:=fun x=>((A x.1,c x.1),x.2)
  have hP:ContDiffAt ℝ ∞ P (p,u) := (hA'.prodMk hc').prodMk contDiffAt_snd
  have hd:ContDiffAt ℝ ∞ ((fun y:(ℝ×ℝ)×ℝ=>tubeAngularQuadraticWeight y.1.1 y.1.2 y.2)∘P) (p,u) :=
    tubeAngularQuadraticWeight_smooth.contDiffAt.comp (p,u) hP
  have hQ:ContDiffAt ℝ ∞
      (fun x:E×ℝ=>σ*tubeAngularQuadraticWeight (A x.1) (c x.1) x.2) (p,u) :=
    ContDiffAt.const_smul σ hd
  have hPos:0<σ*tubeAngularQuadraticWeight (A p) (c p) u :=
    (div_pos (abs_pos.mpr hAn) (by norm_num : (0:ℝ)<2)).trans_le
      (tubeAngularQuadraticWeight_signed_bounds hσ hcurv hu.le).1
  have hV:ContDiffAt ℝ ∞ V (p,u) := by
    unfold V tubeAngularMorse
    exact contDiffAt_snd.mul (hQ.sqrt hPos.ne')
  have hder:deriv (fun t=>V (p,t)) u≠0 := by
    have h:=tubeAngularMorse_deriv_lower hAn hσ hcrit hcurv hu
    change Real.sqrt |A p|/2≤deriv (fun t=>V (p,t)) u at h
    exact ((div_pos (Real.sqrt_pos.2 (abs_pos.mpr hAn)) (by norm_num : (0:ℝ)<2)).trans_le h).ne'
  exact tubeTriangular_localInverse hV hder

#print axioms tubeTriangularLinear_bijective
#print axioms tubeTriangular_localInverse
#print axioms tubeTriangular_globalInverse
#print axioms tubeAngularMorse_joint_inverse
end Wigner.Opposing.Tube
