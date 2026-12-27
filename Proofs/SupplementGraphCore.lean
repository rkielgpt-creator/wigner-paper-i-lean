module
public import SupplementGraphPacket

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

theorem ode_zero {f : ℝ → ℂ} (hd : 0 < d) (hf : Differentiable ℝ f)
    (he : ∀ t : ℝ, (d:ℂ) * f t + 2*t*deriv f t = 0) : f 1 = 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let g (t : ℝ) := (t:ℂ)^(n+1) * f t ^ 2
  have hg (t : ℝ) : HasDerivAt g 0 t := by
    have h := ((hasDerivAt_id' t).ofReal_comp.pow (n+1)).fun_mul ((hf t).hasDerivAt.pow 2)
    convert h using 1
    have hh := he t
    simp only [Pi.pow_apply,Nat.cast_succ,Nat.add_sub_cancel,
      mul_one,ofReal_one] at hh ⊢
    rw [pow_succ _ n]
    linear_combination -(t:ℂ)^n * f t * hh
  have eq := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
    (fun t => (hg t).deriv) 1 0
  simpa [g] using eq

theorem xPacket_ray (z : Fin d → ℂ) (t : ℝ) :
    xPacket (fun i => (t:ℂ) * z i) =
      bargmann d ((d:ℂ) • ray z t + (2*t:ℂ) • deriv (ray z) t) := by
  have h := ((ray_diff z) (1*t)).hasDerivAt.scomp 1 ((hasDerivAt_id' (1:ℝ)).mul_const t)
  have he : ray z ∘ (fun u : ℝ => u*t) = ray (fun i => (t:ℂ) * z i) := by
    ext u
    simp [ray,mul_assoc]
  change HasDerivAt (ray z ∘ (fun u : ℝ => u*t)) _ _ at h
  rw [he, one_mul] at h
  unfold xPacket
  erw [h.deriv,←smul_smul,Complex.coe_smul]
  rfl

theorem xPacket_dense (hd : 0 < d) :
    Dense (Submodule.span ℂ (Set.range (@xPacket d)) : Set (FockH d)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro v hv
  let L := (innerSL ℂ v).comp (bargmann d).toContinuousLinearMap
  have hL : L = 0 := by
    apply ContinuousLinearMap.ext_on (packet_span_dense d)
    rintro _ ⟨z,rfl⟩
    change L (packetLp z) = 0
    suffices L (ray z 1) = 0 by simpa [ray]
    have hf (t : ℝ) := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (ray_diff z t).hasDerivAt
    apply ode_zero (f := L ∘ ray z) hd (fun t => (hf t).differentiableAt)
    intro t
    have hx := (Submodule.mem_orthogonal' _ _).mp hv _
      (Submodule.subset_span (Set.mem_range_self (f := @xPacket d) (fun i => (t:ℂ)*z i)))
    rw [xPacket_ray] at hx
    change L _ = 0 at hx
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hx
    change _ + _ * deriv (L.restrictScalars ℝ ∘ ray z) t = _
    rw [(hf t).deriv]
    exact hx
  have hh := DFunLike.congr_fun hL (synth d v)
  change ⟪v,(synth d).symm (synth d v)⟫ = 0 at hh
  rwa [(synth d).symm_apply_apply,inner_self_eq_zero] at hh

#print axioms xPacket_dense
end Flandrin.Graph
