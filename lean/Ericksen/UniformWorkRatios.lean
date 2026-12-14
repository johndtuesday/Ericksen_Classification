import Ericksen.ProjectiveWorkCharges
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame
noncomputable section

/-- A common positive lower bound holds on the entire normalized closure
if no charge of the initial work vanishes. It is uniform in both real
parameters and in the choice of speed coordinate. -/
theorem work_ray_uniform_lower {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (γ : ℝ)
    (x : Vec 6 × V) (law : ∀ p,workPlaneLaw d γ (workParameterPlane pos inj γ x) p)
    (positive : ∀ p i,0<(workParameterPlane pos inj γ x p).2 i)
    (charges : ∀ i,netWorkCharges (netWorkLambda d) x.1 i≠0) :
    ∃ ε : ℝ,0<ε ∧ ∀ z∈closure (range (fun p=>workRayPoint (workParameterPlane pos inj γ x p))),∀ i,ε≤z.2 i := by
  let S:=workParameterPlane pos inj γ x
  let K:=closure (range (fun p=>workRayPoint (S p)))
  have comp : IsCompact K:=work_plane_ray_closure_compact pos inj γ x positive
  have ne : K.Nonempty:=⟨_,subset_closure (mem_range_self (0:ℝ×ℝ))⟩
  have strict (z : Vec 6 × V) (hz : z∈K) (i : Fin 3) : 0<z.2 i := by
    apply lt_of_le_of_ne ((work_boundary_simplex S positive hz).2 i)
    intro h
    obtain ⟨j,hj⟩:=boundary_requires_zero_charge pos inj γ x law positive hz ⟨i,h.symm⟩
    exact charges j hj
  have each (i : Fin 3) : ∃ a : ℝ,0<a ∧ ∀ z∈K,a≤z.2 i := by
    have ct : Continuous (fun z : Vec 6 × V=>z.2 i):=(continuous_apply i).comp continuous_snd
    obtain ⟨z,hz,least⟩:=comp.exists_isMinOn ne ct.continuousOn
    exact ⟨z.2 i,strict z hz i,fun w hw=>least hw⟩
  choose a ha low using each
  obtain ⟨i,_,least⟩:=Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  exact ⟨a i,ha i,fun z hz k=>(least k (Finset.mem_univ k)).trans (low k z hz)⟩

/-- A uniform lower bound on normalized positive coordinates bounds
every pairwise speed ratio below and above, with reciprocal constants. -/
theorem normalized_speed_ratio {ε : ℝ} (he : 0<ε) (x : Vec 6 × V) (pos : ∀ i,0<x.2 i)
    (low : ∀ i,ε≤(workRayPoint x).2 i) (i j : Fin 3) :
    ε≤x.2 i/x.2 j ∧ x.2 i/x.2 j≤ε⁻¹ := by
  let b:=(workRayPoint x).2
  have bounds:= (work_ray_simplex x pos).2
  have sumpos:=Finset.sum_pos (s:=Finset.univ) (fun k _=>pos k) Finset.univ_nonempty
  have ratio : b i/b j=x.2 i/x.2 j := by
    change ((∑ i,x.2 i)⁻¹*x.2 i)/((∑ i,x.2 i)⁻¹*x.2 j)=_
    field_simp [sumpos.ne',(pos j).ne']
  rw [← ratio]
  constructor
  · apply (le_div_iff₀ (bounds j).1).mpr
    exact (mul_le_of_le_one_right he.le (bounds j).2).trans (low i)
  · apply (div_le_iff₀ (bounds j).1).mpr
    apply (bounds i).2.trans
    simpa [he.ne'] using mul_le_mul_of_nonneg_left (low j) (inv_pos.mpr he).le

/-- The same ε works for all three normalized speeds and all nine
ordered speed ratios throughout the entire physical or analytic plane
under the two flow equations, positivity, and three nonzero charges. -/
theorem work_plane_uniform_ratios {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (γ : ℝ)
    (x : Vec 6 × V) (law : ∀ p,workPlaneLaw d γ (workParameterPlane pos inj γ x) p)
    (positive : ∀ p i,0<(workParameterPlane pos inj γ x p).2 i)
    (charges : ∀ i,netWorkCharges (netWorkLambda d) x.1 i≠0) :
    let S:=workParameterPlane pos inj γ x
    ∃ ε : ℝ,0<ε ∧ ∀ p i,ε≤(workRayPoint (S p)).2 i ∧ ∀ j,ε≤(S p).2 i/(S p).2 j ∧ (S p).2 i/(S p).2 j≤ε⁻¹ := by
  obtain ⟨ε,he,low⟩:=work_ray_uniform_lower pos inj γ x law positive charges
  have point (p : ℝ × ℝ) := low _ (subset_closure (mem_range_self p))
  exact ⟨ε,he,fun p i=>⟨point p i,normalized_speed_ratio he _ (positive p) (point p) i⟩⟩
end
end Ericksen.OneTwist
