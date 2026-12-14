import Ericksen.PolarSelectedDyadDerivative

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- Uniform physical first derivatives in all three Cartesian directions,
with one constant across the nine entries of the same material projector. -/
def PoleCartesianProjectorBound {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    (e : ℝ) (i : Fin 3) (t K : ℝ) : Prop :=
  ∀ z : poleSide e,poleSideRadius z≤t → let y:=poleUnitLabel z.val
    ∀ a b : Fin 3,let T:=fun x=>materialProjectorStress d (placed (g.frame y).chart) i x a b
      DifferentiableAt ℝ T (tubeLogPosition y) ∧ ∀ j : Fin 3,|partialD j T (tubeLogPosition y)|≤K

/-- The same isolated projector has one unscaled gradient bound at all
unit-shell marks of a positive subcap, uniformly in the unrestricted longitude. -/
theorem pole_cartesian_projector_bound {d c q U spinRate S e s δ B i} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g) (E : PoleVerifiedPhaseBounds g e)
    (L : PoleIsolatedLabel g e i s δ B) :
    ∃ t : ℝ,0<t ∧ t≤s ∧ ∃ K : ℝ,0≤K ∧ PoleCartesianProjectorBound g e i t K := by
  obtain ⟨t,pt,ts,jets⟩:=pole_selected_dyad_line_jets pos inj g H E L
  have horizontal (a b : Fin 3) :=pole_uniform_value_constant (jets a b).rates
  choose X pX dx using horizontal
  have axial (a b : Fin 3):=pole_tube_longitudinal_projector_bound pos inj g H (1/2) 1 (by norm_num) (by norm_num) i a b
  choose Z pZ dz using axial
  let M:=fun a b=>X a b+Z a b
  have pm (a b) : 0≤M a b:=add_nonneg (pX ..) (pZ ..)
  let K:=∑ a,∑ b,M a b
  have mx (a b) : M a b≤K:=by
    exact (Finset.single_le_sum (f:=fun k=>M a k) (fun k _=>pm a k) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f:=fun k=>∑ l,M k l) (fun k _=>Finset.sum_nonneg fun l _=>pm k l) (Finset.mem_univ a))
  refine ⟨t,pt,ts,K,(pm 0 0).trans (mx 0 0),?_⟩
  intro z small y a b T
  have thin:=small.trans (ts.trans L.small)
  let r:=poleSideRadius z
  have rad : r∈Ioc (0:ℝ) 1:=pole_test_radii (e:=e) (s:=t) (⟨z,small⟩,0)
  have long:=dz a b r z.val.val.2 (Real.cos z.val.val.1) rad.1 (le_min rad.2 thin)
    ⟨pole_half_cap_height z.val thin,Real.abs_cos_le_one _⟩
  have reg : DifferentiableAt ℝ T (tubeLogPosition y):=long.1
  have hor (j : Fin 2) : |partialD j.castSucc T (tubeLogPosition y)|≤X a b:=by
    let site : PoleTestSite e t:=(⟨z,small⟩,j)
    have rate:=dx a b site
    change |1*deriv (T ∘ poleTestLine site) 0|≤_ at rate
    rwa [one_mul,(pole_test_line_derivative site T reg).deriv] at rate
  refine ⟨reg,fun j=>?_⟩
  apply le_trans _ (mx a b)
  fin_cases j
  · exact (hor 0).trans (le_add_of_nonneg_right (pZ a b))
  · exact (hor 1).trans (le_add_of_nonneg_right (pZ a b))
  · exact long.2.trans (le_add_of_nonneg_left (pX a b))

/-- In particular both physical transverse partial derivatives satisfy
the archived bound for that same label and the same positive cap. -/
theorem pole_developed_transverse_projector {d c q U spinRate S e s δ B i} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g) (E : PoleVerifiedPhaseBounds g e)
    (L : PoleIsolatedLabel g e i s δ B) :
    ∃ t : ℝ,0<t ∧ t≤s ∧ ∃ K : ℝ,0≤K ∧ ∀ z : poleSide e,poleSideRadius z≤t →
      let y:=poleUnitLabel z.val
      ∀ a b : Fin 3,let T:=fun x=>materialProjectorStress d (placed (g.frame y).chart) i x a b
        DifferentiableAt ℝ T (tubeLogPosition y) ∧ ∀ j : Fin 2,|partialD j.castSucc T (tubeLogPosition y)|≤K := by
  obtain ⟨t,pt,ts,K,pK,h⟩:=pole_cartesian_projector_bound pos inj g H E L
  exact ⟨t,pt,ts,K,pK,fun z small a b=>⟨(h z small a b).1,fun j=>(h z small a b).2 j.castSucc⟩⟩

end
end Ericksen.Plane.Dilation
