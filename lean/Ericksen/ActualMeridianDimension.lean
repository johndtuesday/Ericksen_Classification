import Ericksen.CoherentRotationCylinders

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix MvPolynomial Local Phase Frame Cartesian Compatibility

/-- The two coordinate blocks of one twenty-entry physical reading. -/
def meridianBlocks (x : AugmentedIndex → ℝ) : Vec 17 × V :=
  (fun i => x (.inl i),fun i => x (.inr i))

/-- Every actual state admits a physical unit-radius realization at the same
signed readings, source and target squared spins, and both force slopes. -/
theorem actual_unit_mark {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) :
    ∃ w : FixedRotationMark d G H k l,w.radius=1 ∧
      w.frame.state=(meridianBlocks x).1 ∧ chartMeridianVelocity w.frame w.spatial w.frame.point=(meridianBlocks x).2 ∧
      fixedMarkState w=x := by
  obtain ⟨w,eq,one,_⟩ := actual_limit_realized pos inj (z:=fun _ => x) (fun _ => mem) tendsto_const_nhds
  have dil : dilation 1 w.frame.state=w.frame.state := by ext i; simp [dilation]
  refine ⟨w,one,?_,?_,eq⟩
  · ext i; simpa [fixedMarkState,normMark,one,dil,meridianBlocks] using congrFun eq (.inl i)
  · ext i; simpa [fixedMarkState,normMark,one,meridianBlocks] using congrFun eq (.inr i)

/-- For the specified actual reading, either the same mark is cylindrical,
or its physical unit-radius representative is on the rank-two Killing chart.
The spin and speed levels are both recovered in that chart. -/
theorem actual_rank_or_cylinder {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) (slope : k≠0 ∨ l≠0) :
    let p := meridianBlocks x
    cylinderWitnessMark d G H k l x ∨
      ((∃ f : BasedFrame d,f.state=p.1 ∧ p.2≠0 ∧ LinearMap.ker (killingColumns d p.1)=Submodule.span ℝ {p.2}
        ∧ squareSum p.2=G) ∧ angularRateSq p.1 p.2=G) := by
  intro p
  obtain ⟨w,one,state,vel,eq⟩ := actual_unit_mark pos inj mem
  have expansion := chart_velocity_material_value w.frame w.material w.spatial 1 one_pos pos inj w.matched
  rw [vel] at expansion
  have rad := w.measured
  rw [one,one_pow,one_mul] at rad
  have nz : G≠0 := w.material_norm ▸ fun e => w.material_nonzero (dotProduct_self_eq_zero.mp e)
  have speed := (measured_ruler_readback _ (radius_ruler_mark w.frame one_pos pos inj).2.1.2.2.1 _ _ expansion).2.symm.trans rad
  have u : p.2≠0 := by intro e; change squareSum p.2=G at speed; rw [e] at speed; exact nz (by simpa [squareSum] using speed.symm)
  by_cases cyl : Nonempty (MarkedCylinder w.frame.chart)
  · exact Or.inl ⟨w.frame,w.material,w.spatial,w.radius,w.positive,w.material_nonzero,w.spatial_nonzero,
      w.material_norm,w.spatial_norm,w.material_pure,w.spatial_pure,w.matched,w.measured,w.forward,w.reverse,eq.symm,cyl⟩
  · have ker := physical_meridian_killing_kernel w.frame w.material w.spatial p.2 1 one_pos pos inj w.matched expansion
    have dil : dilation 1 w.frame.state=w.frame.state := by ext i; simp [dilation]
    simp only [div_one,dil] at ker
    have off : w.material.field w.frame.chart.base.coords≠0 := by
      intro h; change dotProduct _ _=G at rad; rw [h,zero_dotProduct] at rad; exact nz rad.symm
    have rank := rank_two_without_cylinder w.frame pos inj w.material w.spatial w.material_nonzero w.spatial_nonzero
      w.material_pure w.spatial_pure off w.matched (by simpa only [w.forward,w.reverse] using slope) cyl p.2 u ker
    exact Or.inr ⟨⟨_,state,u,state ▸ rank.1,speed⟩,
      state ▸ (physical_angular_rate w.frame pos inj w.material w.spatial _ w.matched expansion).trans w.material_norm⟩

/-- Any nonempty set of actual prescribed-data readings has a cylinder or
complex dimension at most two under the compatible-state dimension bound.
No coherent family or choice of common Cartesian axes is assumed. -/
theorem actual_set_dimension_alternative {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} (slope : k≠0 ∨ l≠0) (K : Set (AugmentedIndex → ℝ)) (nonempty : K.Nonempty)
    (actual : K⊆actualLocus d G H k l) (bound : DimensionBound d) :
    (∃ x∈K,cylinderWitnessMark d G H k l x) ∨
      ringKrullDim (AugmentedRing ⧸ vanishingIdeal (complexImage K))≤2 := by
  by_cases yes : ∃ x∈K,cylinderWitnessMark d G H k l x
  · exact Or.inl yes
  right
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨w,_,_,_,_⟩ := actual_unit_mark pos inj (actual hx)
  have nz : G≠0 := w.material_norm ▸ fun e => w.material_nonzero (dotProduct_self_eq_zero.mp e)
  have data (x) (hx : x∈K) := (actual_rank_or_cylinder pos inj (actual hx) slope).resolve_left (fun h => yes ⟨x,hx,h⟩)
  have same : realAugmentedPoint '' (meridianBlocks '' K)=K := by
    rw [image_image]
    have eq : realAugmentedPoint ∘ meridianBlocks=id := by funext x i; cases i <;> rfl
    change (realAugmentedPoint ∘ meridianBlocks) '' K=K
    rw [eq,image_id]
  rw [←same,complex_image_real_augmented]
  exact physical_rank_locus_dimension d pos inj _ G nz (by rintro _ ⟨v,hv,rfl⟩; exact (data v hv).1)
    (by rintro _ ⟨v,hv,rfl⟩; exact (data v hv).2) (rank_two_projection_dimension d _ (Complex.ofReal_ne_zero.mpr nz) bound)

end
end Ericksen.Plane.CylinderModes
