import Ericksen.WorkAxisForks
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame
noncomputable section

/-- A unit-sum ray with a zero coordinate lies on one of the three axes
or has exactly one zero coordinate. No assumed ordering of the ray
coordinates is needed. -/
theorem simplex_boundary_support (v : V) (one : (∑ i,v i)=1) (boundary : ∃ i,v i=0) :
    (∃ l,v=basisVector l) ∨
    (v 0=0 ∧ v 1≠0 ∧ v 2≠0) ∨ (v 1=0 ∧ v 0≠0 ∧ v 2≠0) ∨ (v 2=0 ∧ v 0≠0 ∧ v 1≠0) := by
  rw [Fin.sum_univ_three] at one
  by_cases a : v 0=0
  · by_cases b : v 1=0
    · left;refine ⟨2,?_⟩;ext i;fin_cases i <;> simp_all [basisVector]
    by_cases c : v 2=0
    · left;refine ⟨1,?_⟩;ext i;fin_cases i <;> simp_all [basisVector]
    exact Or.inr (Or.inl ⟨a,b,c⟩)
  by_cases b : v 1=0
  · by_cases c : v 2=0
    · left;refine ⟨0,?_⟩;ext i;fin_cases i <;> simp_all [basisVector]
    exact Or.inr (Or.inr (Or.inl ⟨b,a,c⟩))
  obtain ⟨i,hi⟩:=boundary
  fin_cases i
  · exact (a hi).elim
  · exact (b hi).elim
  · exact Or.inr (Or.inr (Or.inr ⟨hi,a,b⟩))

/-- The full boundary test in §F.3.4. Every unit-sum boundary ray in the
joint closure of a positive global solution forces an incoming fork at
that same limiting work, including all three coordinate axes. -/
theorem projective_work_boundary_test {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (γ : ℝ) (S : ℝ × ℝ → Vec 6 × V) (law : ∀ p,workPlaneLaw d γ S p)
    (positive : ∀ p i,0<(S p).2 i) {z : Vec 6 × V} (limit : z∈closure (range (fun p=>workRayPoint (S p))))
    (boundary : ∃ i,z.2 i=0) : incomingWorkFork z.1 := by
  obtain ⟨one,_⟩:=work_boundary_simplex S positive limit
  rcases simplex_boundary_support z.2 one boundary with ⟨l,axis⟩|face
  · apply work_axis_incoming_fork pos inj γ z.1 l
    intro r
    exact Eventually.of_forall fun t i=>by
      rw [← axis]
      exact work_boundary_flow_nonnegative pos inj γ S law positive limit r t i
  · have openFaces:=work_boundary_open_faces γ z.1 z.2 (work_boundary_zero_velocity pos inj γ S law positive limit)
    rcases face with h|h|h
    · exact Or.inl (openFaces.1 h.1 h.2.1 h.2.2)
    · exact Or.inr (Or.inl (openFaces.2.1 h.1 h.2.1 h.2.2))
    · exact Or.inr (Or.inr (openFaces.2.2 h.1 h.2.1 h.2.2))

/-- The fork conclusion of the boundary test for the physical plane
constructed from a differentiable common similarity in the normalized net. -/
theorem physical_projective_boundary_test {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y)
    (initial : ∀ i,0<netSpeed L X i F.base.coords) {z : Vec 6 × V}
    (limit : z∈closure (range (fun p=>workRayPoint (workParameterPlane pos inj γ (physicalWorkLift L X F.base.coords) p))))
    (boundary : ∃ i,z.2 i=0) : incomingWorkFork z.1 :=
  projective_work_boundary_test pos inj γ _ (physical_work_plane_continuation pos inj net law).2
    (physical_work_plane_positive pos inj net law initial) limit boundary
end
end Ericksen.OneTwist
