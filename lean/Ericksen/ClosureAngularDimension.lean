import Ericksen.PhysicalAugmentedDimension

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix MvPolynomial Local Phase Frame Cartesian

/-- A cylinder at the specified normalized point, with the same two
angular matrices, velocity components and longitudinal pressure slopes. -/
def realizedAngularCylinder (d : V) (s t : Generator 0) (k l : ℝ) (z : Vec 17 × V) : Prop :=
  ∃ (f : BasedFrame d) (a b : Generator 0),f.state=z.1 ∧ f.point=0 ∧ f.chart.base.coords=0 ∧
    a.rotation=s.rotation ∧ b.rotation=t.rotation ∧ dot a.spin a.translation=0 ∧ dot b.spin b.translation=0 ∧
    a.field 0≠0 ∧ b.field 0≠0 ∧ a.field 0=(∑ i,z.2 i • (radiusRulers f 1 0).2.2.1 i) ∧
    (∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (a.field x)=b.field (placed f.chart x)) ∧
    forceSlope (placed f.chart) a f.chart.base.coords=k ∧ forceSlope (inverseCoord f.chart) b f.point=l ∧
    Nonempty (MarkedCylinder f.chart)

/-- For the positive-radius family of physical matched pure rotations
with a nonzero longitudinal pressure slope, the normalized closure contains
a realized marked cylinder or has complex Zariski dimension at most two.
The dimension of the concrete rank-two pre-level set is an explicit input. -/
theorem closure_cylinder_or_dimension_two (d : V) (g : P → BasedFrame d) (u : P → V)
    (s t : Generator 0) (k l : ℝ) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (ns : s.spin≠0) (nt : t.spin≠0) (ps : dot s.spin s.translation=0) (pt : dot t.spin t.translation=0)
    (slope : k≠0 ∨ l≠0)
    (input : ∀ y : P,0<y 0 → let f:=g y
      (∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x)) ∧
      s.field f.chart.base.coords=(∑ i,u y i • (radiusRulers f (y 0) 0).2.2.1 i) ∧
      squareSum (u y)=(y 0)^2*dot s.spin s.spin ∧
      forceSlope (placed f.chart) s f.chart.base.coords=k ∧ forceSlope (inverseCoord f.chart) t f.point=l)
    (kernel : ∀ y : P,0<y 0 → let z:=rotationReading (fun q=>(g q).state) u y
      motionColumns d z.1 (Fin.snoc z.2 0)=0)
    (bound : ringKrullDim (AugmentedRing ⧸ vanishingIdeal (rankTwoPrelevel d (dot s.spin s.spin : ℂ)))≤3) :
    let K:=closure (rotationReading (fun y=>(g y).state) u '' {y | 0<y 0})
    (∃ z∈K,realizedAngularCylinder d s t k l z) ∨
      ringKrullDim (AugmentedRing ⧸ vanishingIdeal (augmentedPoint '' K))≤2 := by
  let K:=closure (rotationReading (fun y=>(g y).state) u '' {y | 0<y 0})
  let G:=dot s.spin s.spin
  have nz : G≠0 := fun e=>ns (dotProduct_self_eq_zero.mp e)
  have root : (Real.sqrt G)^2=G := Real.sq_sqrt (Finset.sum_nonneg fun i _=>mul_self_nonneg (s.spin i))
  have level : K⊆rotationLevel d (Real.sqrt G) := by
    apply closure_minimal _ (rotationLevel_closed ..)
    rintro _ ⟨y,hy,rfl⟩
    change 0<y 0 at hy
    obtain ⟨U,b,_,_,sys⟩:=(g y).system pos inj
    refine ⟨scaledStates_dilate (sys.state_mem_scaled b) hy,?_,kernel y hy⟩
    rw [root]
    change (∑ i,(u y i/y 0)^2)=G
    simp_rw [div_pow,←Finset.sum_div]
    change squareSum (u y)/(y 0)^2=G
    rw [(input y hy).2.2.1]; field_simp [hy.ne',G]
  by_cases cyl : ∃ z∈K,realizedAngularCylinder d s t k l z
  · exact Or.inl cyl
  right
  apply physical_rank_locus_dimension d pos inj K G nz _ _ bound
  · intro z hz
    have h:=level hz
    obtain ⟨f,a,b,state,point,base,as',bt,pa,pb,va,vb,coef,push,ka,lb,alt⟩:=
      realized_cylinder_or_rank_two d g u s t k l pos inj ns nt ps pt slope input hz h.2.2
    rcases alt with yes|rank
    · exact (cyl ⟨z,hz,f,a,b,state,point,base,as',bt,pa,pb,va,vb,coef,push,ka,lb,yes⟩).elim
    · exact ⟨f,state,fun e=>va (by simpa [e] using coef),rank.1,h.2.1.trans root⟩
  · intro z hz
    exact closure_physical_angular_rate g u s t pos inj (fun y hy=>⟨(input y hy).1,(input y hy).2.1⟩) hz

end
end Ericksen.Plane
