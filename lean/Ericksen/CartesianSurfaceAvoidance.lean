import Ericksen.PuncturedCoveringMap

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local MeasureTheory

/-- A differentiable two-parameter surface in Cartesian three-space
has zero three-dimensional volume. The parameter set can be arbitrary. -/
theorem parametric_surface_null (S : Set (ℝ×ℝ)) (f : ℝ×ℝ→V) (df : DifferentiableOn ℝ f S) :
    volume (f '' S)=0 := by
  let plane := LinearMap.ker (LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3=>ℝ) 2)
  have strict : plane≠⊤:=by
    intro h
    have mem : (fun _ : Fin 3=>(1:ℝ))∈plane:=h ▸ Submodule.mem_top
    exact one_ne_zero (show (1:ℝ)=0 from mem)
  let π:=fun x : V=>(x 0,x 1)
  have smooth : Differentiable ℝ π:=(differentiable_apply 0).prodMk (differentiable_apply 1)
  let B:=(plane : Set V) ∩ π ⁻¹' S
  have zero : volume B=0:=measure_mono_null inter_subset_left (Measure.addHaar_submodule volume plane strict)
  have small:=addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (df.comp smooth.differentiableOn (show MapsTo π B S from fun _ hx=>hx.2)) zero
  apply measure_mono_null _ small
  rintro y ⟨z,hz,rfl⟩
  exact ⟨![z.1,z.2,0],⟨show (0:ℝ)=0 from rfl,hz⟩,rfl⟩

/-- A two-parameter deformation can be translated by a weighted fixed
vector to miss a prescribed Cartesian point. The weight is nonzero
on the free parameters and the forbidden vector is a differentiable
function there. The exceptional choices have volume zero. -/
theorem weighted_surface_avoidance (S : Set (ℝ×ℝ)) (b : ℝ×ℝ→V) (w : ℝ×ℝ→ℝ) (p : V)
    (db : DifferentiableOn ℝ b S) (dw : DifferentiableOn ℝ w S) (nz : ∀ z∈S,w z≠0) :
    ∀ᵐ v : V ∂volume,∀ z∈S,b z+w z • v≠p := by
  let bad:=fun z=> (w z)⁻¹ • (p-b z)
  have dr : DifferentiableOn ℝ bad S:=(dw.inv nz).smul ((differentiableOn_const p).sub db)
  have null:=parametric_surface_null S bad dr
  have outside : ∀ᵐ v : V ∂volume,v∉bad '' S:=compl_mem_ae_iff.mpr null
  filter_upwards [outside] with v outside
  intro z hz hit
  apply outside
  refine ⟨z,hz,?_⟩
  have eq : p-b z=w z • v:=by rw [←hit,add_sub_cancel_left]
  simp [bad,eq,smul_smul,nz z hz]

end
end Ericksen.Plane.Dilation
