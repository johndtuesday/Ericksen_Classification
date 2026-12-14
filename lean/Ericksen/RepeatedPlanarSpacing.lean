import Ericksen.RepeatedPlanarLeaf
import Ericksen.PolarTensorKinematics

namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Plane.Dilation
noncomputable section

/-- Twice differentiating the equation of a moving plane on a normal path
gives the affine constraint on its normal acceleration. -/
theorem plane_spacing_affine_constraint {n v acc x : ℝ → V} {c dc L : ℝ → ℝ} {ddc p t : ℝ}
    (jets : ∀ᶠ u in 𝓝 t, HasDerivAt n (v u) u ∧ HasDerivAt x (L u • n u) u ∧ HasDerivAt c (dc u) u)
    (dv : HasDerivAt v (acc t) t) (dc' : HasDerivAt dc ddc t) (dL : HasDerivAt L (p*L t) t)
    (unit : ∀ᶠ u in 𝓝 t, dot (n u) (n u)=1)
    (plane : ∀ᶠ u in 𝓝 t, dot (n u) (x u)=c u) :
    dot (acc t-p • v t) (x t)=ddc-p*dc t := by
  have first : ∀ᶠ u in 𝓝 t, dot (v u) (x u)+L u=dc u := by
    filter_upwards [jets, unit, plane.eventually_nhds] with u ⟨dn,dx,dc₁⟩ same eq
    have a:=((polar_dot_rate dn dx).congr_of_eventuallyEq (eq.mono fun _ h=>h.symm)).unique dc₁
    change dot (v u) (x u)+dotProduct (n u) (L u • n u)=dc u at a
    simpa [dotProduct_smul, show dotProduct (n u) (n u)=1 from same] using a
  obtain ⟨dn,dx,_⟩:=jets.self_of_nhds
  have orth:=((polar_dot_rate dn dn).congr_of_eventuallyEq (show
    (fun _ : ℝ => (1 : ℝ)) =ᶠ[𝓝 t] (fun u=>dot (n u) (n u)) from unit.mono fun _ h=>h.symm)).unique (hasDerivAt_const t 1)
  change dotProduct (v t) (n t)+dotProduct (n t) (v t)=0 at orth
  rw [dotProduct_comm (n t)] at orth
  have vz : dotProduct (v t) (n t)=0 := by linarith
  have second:=(((polar_dot_rate dv dx).add dL).congr_of_eventuallyEq (first.mono fun _ h=>h.symm)).unique dc'
  change dot (acc t) (x t)+dotProduct (v t) (L t • n t)+p*L t=ddc at second
  rw [dotProduct_smul,vz] at second
  simp only [smul_zero, add_zero] at second
  change dotProduct (acc t-p • v t) (x t)=_
  rw [sub_dotProduct, smul_dotProduct]
  change dot (acc t) (x t)-p*dot (v t) (x t)=_
  linear_combination second-p*(first.self_of_nhds)

/-- An interval of planar leaves with normal paths through an open piece
of each plane and the scalar lapse law has one constant Cartesian direction. -/
theorem planar_chart_has_fixed_axis {n v acc x₀ : ℝ → V} {P c dc ddc : ℝ → ℝ}
    {I : Set ℝ} {a : ℝ} (interval : OrdConnected I) (op : IsOpen I) (mark : a ∈ I)
    (rp : ContinuousOn P I) (ra : ContinuousOn acc I)
    (unit : ∀ t ∈ I,dot (n t) (n t)=1)
    (jets : ∀ t ∈ I,HasDerivAt n (v t) t ∧ HasDerivAt v (acc t) t ∧
      HasDerivAt c (dc t) t ∧ HasDerivAt dc (ddc t) t)
    (paths : ∀ t ∈ I,∀ᶠ y in 𝓝 (x₀ t),dot (n t) y=dot (n t) (x₀ t) →
      ∃ (x : ℝ → V) (L : ℝ → ℝ), x t=y ∧ HasDerivAt L (P t*L t) t ∧
      ∀ᶠ u in 𝓝 t, HasDerivAt x (L u • n u) u ∧ dot (n u) (x u)=c u) :
    ∃ e : V,dot e e=1 ∧ ∀ t ∈ I,dot e (n t)=0 := by
  apply planar_leaf_axis_of_affine_law (x := x₀) (c := fun t=>ddc t-P t*dc t) interval mark rp ra unit
    (fun t ht => ⟨(jets t ht).1,(jets t ht).2.1⟩)
  intro t ht
  filter_upwards [paths t ht] with y curve eql
  obtain ⟨x,L,rfl,dL,path⟩:=curve eql
  exact plane_spacing_affine_constraint (by
    filter_upwards [op.mem_nhds ht,path] with u hu h
    exact ⟨(jets u hu).1,h.1,(jets u hu).2.2.1⟩) (jets t ht).2.1 (jets t ht).2.2.2 dL
    (Filter.mem_of_superset (op.mem_nhds ht) unit) (path.mono fun _ h=>h.2)

end
end Ericksen.Repeated
