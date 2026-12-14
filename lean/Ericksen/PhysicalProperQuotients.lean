import Ericksen.ProperCoverImmersion
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- A proper development carries one global similarity field with a unique
center. Its orbit quotient on the two-clock plane is a C² immersion into
the unit sphere about that center, constant on each full vertical line. -/
def hasProperCoverQuotient (G : V → V) : Prop :=
  ∃ (g : Generator (-1)) (q : V),(outwardGenerator g).field q=0 ∧
    (∀ x,(outwardGenerator g).field x=0 → x=q) ∧ (∀ z,G z≠q) ∧
    (∀ z,fderiv ℝ G z (basisVector 2)=g.field (G z)) ∧
    (∀ z,unitOrbitFoot (outwardGenerator g) q (G z)=properCoverQuotient G g q (z 0,z 1)) ∧
    ∀ p,ContDiffAt ℝ 2 (properCoverQuotient G g q) p ∧
      coneRadius q (properCoverQuotient G g q p)=1 ∧ Function.Injective (fderiv ℝ (properCoverQuotient G g q) p)

/-- One nondegenerate analytic development with a minus-one vertical
generator has the global sphere quotient with the required marked center. -/
theorem proper_cover_quotient_exists {G : V → V} (an : ∀ z,AnalyticAt ℝ G z) (g : Generator (-1))
    (field : ∀ z,fderiv ℝ G z (basisVector 2)=g.field (G z))
    (imm : ∀ z,Function.Injective (fderiv ℝ G z)) : hasProperCoverQuotient G := by
  obtain ⟨q,c,uniq,_⟩:=(outwardGenerator g).unique_center one_ne_zero
  have away (z) : G z≠q := by
    intro eq
    have h:=cover_similarity_nonvanishing g G z (imm z) (field z)
    rw [←eq,outward_generator_field,neg_eq_zero] at c
    exact h c
  obtain ⟨factor,reg⟩:=proper_cover_quotient_factor an g field q c away
  exact ⟨g,q,c,uniq,away,field,factor,fun p=>⟨(reg p).1,(reg p).2,
    proper_cover_quotient_immersion an g field q c away imm p⟩⟩

/-- For a normalized physical net at rate γ=1, both actual placement germs
have global analytic developments, both induce the specified ruler, and
both give immersions of the parameter plane into their centered unit spheres. -/
theorem physical_proper_cover_quotients {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    {X : V → V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X 1 y)
    (initial : ∀ i,0<netSpeed L X i F.base.coords) :
    let o:=F.base.coords
    let C:=materialCoverMap o (X o) (fun i=>netAxisRate L X 1 i o)
    let S:=workParameterPlane pos inj 1 (physicalWorkLift L X o)
    ∃ A B : V → V,A =ᶠ[𝓝 0] (placed F ∘ C) ∧ B =ᶠ[𝓝 0] (placed J ∘ C) ∧
      hasProperCoverQuotient A ∧ hasProperCoverQuotient B ∧
      ∀ z,AnalyticAt ℝ A z ∧ AnalyticAt ℝ B z ∧ ∀ u v,
        Tilt.derivativeMetric A z u v=principalCoverMetric S 1 (fun _=>1) z u v ∧
        Tilt.derivativeMetric B z u v=principalCoverMetric S 1 (fun i=>(d i)⁻¹) z u v := by
  obtain ⟨A,B,ea,eb,h⟩:=physical_global_developments pos inj net law initial
  have aa:=fun z=>(h z).1
  have ab:=fun z=>(h z).2.1
  obtain ⟨r,s,gens⟩:=physical_cover_generators inj net law A B aa ab ea eb
  have p:=physical_work_plane_positive pos inj net law initial
  exact ⟨A,B,ea,eb,proper_cover_quotient_exists aa r (fun z=>(gens z).1) (fun z=>
      (cover_development_derivative_bijective p 1 (fun _=>zero_lt_one) A z (fun u v=>((h z).2.2 u v).1)).1),
    proper_cover_quotient_exists ab s (fun z=>(gens z).2) (fun z=>
      (cover_development_derivative_bijective p 1 (fun i=>inv_pos.mpr (pos i)) B z (fun u v=>((h z).2.2 u v).2)).1),h⟩
end
end Ericksen.OneTwist
