import Ericksen.FiniteSliceDerivative
namespace Ericksen.Variable
noncomputable section
open Set Filter Topology Metric MeasureTheory Asymptotics Ericksen.Local Ericksen.OneTwist Ericksen.Plane
open Ericksen.Frame
open scoped ContDiff NNReal
/-- A smooth one-form germ admits a smooth, compactly supported extension
that agrees as a covector field on a neighborhood, including its derivatives. -/
theorem finite_form_cutoff {a : LeafForm} {z : V} (n : ℕ) (h : ContDiffAt ℝ n a z) :
    ∃ b : LeafForm,ContDiff ℝ n b ∧ HasCompactSupport b ∧ b =ᶠ[𝓝 z] a := by
  have sm := h.eventually (by simp)
  obtain ⟨r,hr,sub⟩:=Metric.mem_nhds_iff.mp sm
  let cut : ContDiffBump z:=⟨r/4,r/2,by positivity,by linarith⟩
  let b:=fun x=>cut x • a x
  refine ⟨b,contDiff_iff_contDiffAt.mpr ?_,cut.hasCompactSupport.smul_right,?_⟩
  · intro y;by_cases h : y∈ball z r
    · exact cut.contDiffAt.smul (sub h)
    · have away : y∉tsupport (cut : V → ℝ) := by
        rw [cut.tsupport_eq];exact fun k=>h ((closedBall_subset_ball (by dsimp [cut];linarith : cut.rOut<r)) k)
      apply (contDiffAt_const (c:=(0:V →L[ℝ] ℝ))).congr_of_eventuallyEq
      filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp away] with x hx
      change cut x • a x=0;rw [show cut x=0 from hx,zero_smul]
  filter_upwards [cut.eventuallyEq_one] with x hx
  change cut x • a x=a x;rw [show cut x=1 from hx,one_smul]
/-- Agreement of the integrands on a neighborhood gives agreement of their
centered slice integrals on a neighborhood of the same mark. -/
theorem slice_potential_local {z : V} {b d : C(V,V →L[ℝ] ℝ)} (eq : (b : LeafForm) =ᶠ[𝓝 z] d) :
    leafSlicePotential b z =ᶠ[𝓝 z] leafSlicePotential d z := by
  obtain ⟨r,hr,sub⟩:=Metric.mem_nhds_iff.mp eq
  filter_upwards [ball_mem_nhds z hr] with y hy
  have same : b.comp (leafRay z y)=d.comp (leafRay z y) := by
    ext1 t; exact sub (leaf_ray_mem_ball hr hy t)
  simp only [leafSlicePotential,same]

/-- The parametric primitive is smooth at the marked point under pointwise
infinite-order regularity there. A separate cutoff at each finite order avoids
assuming a single neighborhood on which the original form is smooth to all orders. -/
theorem marked_horizontal_primitive {a : LeafForm} {z : V} (sm : ContDiffAt ℝ ∞ a z)
    (closed : ∀ᶠ y in 𝓝 z,∀ v w : V,v 0=0 → w 0=0 → leafExterior a y v w=0) :
    ∃ P : V → ℝ, ContDiffAt ℝ ∞ P z ∧
      ∀ᶠ y in 𝓝 z,∀ v : V,v 0=0 → fderiv ℝ P y v=a y v := by
  obtain ⟨b,sb,cpt,agree⟩:=finite_form_cutoff 2 (sm.of_le (by decide))
  let B : C(V,V →L[ℝ] ℝ):=⟨b,sb.continuous⟩
  refine ⟨leafSlicePotential B z,contDiffAt_infty.mpr ?_,?_⟩
  · intro n
    obtain ⟨d,sd,compact,matchd⟩:=finite_form_cutoff (n+2) (contDiffAt_infty.mp sm (n+2))
    let D : C(V,V →L[ℝ] ℝ):=⟨d,sd.continuous⟩
    have eq := slice_potential_local (b:=B) (d:=D) (agree.trans matchd.symm)
    have rays : ContDiff ℝ n (leafRay z) := contDiff_const.add (leafRayLinear.contDiff.comp (contDiff_id.sub contDiff_const))
    have post : ContDiff ℝ n (D.comp : Arc V → Arc (V →L[ℝ] ℝ)) :=
      Ericksen.Repeated.finite_path_substitution n d (sd.of_le (by exact_mod_cast Nat.le_add_right n 2))
    have smooth : ContDiff ℝ n (leafSlicePotential D z) :=
      ((leafPathMean (E:=V →L[ℝ] ℝ)).contDiff.comp (post.comp rays)).clm_apply (leafHorizontal.contDiff.comp (contDiff_id.sub contDiff_const))
    exact smooth.contDiffAt.congr_of_eventuallyEq eq
  · obtain ⟨r,pr,sub⟩:=Metric.mem_nhds_iff.mp ((eventually_eventually_nhds.mpr agree).and closed)
    filter_upwards [ball_mem_nhds z pr] with y hy
    intro v hv
    rw [finite_slice_tangent B sb pr hy (fun x hx S T hS hT => by
      change fderiv ℝ b x S T-fderiv ℝ b x T S=0
      have ee : b =ᶠ[𝓝 x] a := (sub hx).1
      rw [ee.fderiv_eq (𝕜:=ℝ)]
      exact (sub hx).2 S T hS hT) v hv]
    exact congrArg (fun L : V →L[ℝ] ℝ => L v) ((sub hy).1.self_of_nhds)
end
end Ericksen.Variable
