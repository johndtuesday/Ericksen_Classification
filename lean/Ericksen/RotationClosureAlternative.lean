import Ericksen.AngularRateLevel

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian

/-- The dichotomy at a prescribed normalized closure point uses the same
limiting physical chart for realization, the pressure readings and the
cylinder. Membership of its normalized velocity in B's kernel is explicit. -/
theorem realized_cylinder_or_rank_two (d : V) (g : P → BasedFrame d) (u : P → V) (s t : Generator 0) (k l : ℝ)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (ns : s.spin≠0) (nt : t.spin≠0)
    (ps : dot s.spin s.translation=0) (pt : dot t.spin t.translation=0) (nz : k≠0 ∨ l≠0)
    (input : ∀ y : P,0<y 0 → let f:=g y
      (∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x)) ∧
      s.field f.chart.base.coords=(∑ i,u y i • (radiusRulers f (y 0) 0).2.2.1 i) ∧
      squareSum (u y)=(y 0)^2*dot s.spin s.spin ∧
      forceSlope (placed f.chart) s f.chart.base.coords=k ∧ forceSlope (inverseCoord f.chart) t f.point=l)
    {z : Vec 17 × V} (closurePoint : z∈closure (rotationReading (fun y=>(g y).state) u '' {y|0<y 0}))
    (kernel : motionColumns d z.1 (Fin.snoc z.2 0)=0) :
    ∃ (f : BasedFrame d) (a b : Generator 0),f.state=z.1 ∧ f.point=0 ∧ f.chart.base.coords=0 ∧
      a.rotation=s.rotation ∧ b.rotation=t.rotation ∧ dot a.spin a.translation=0 ∧ dot b.spin b.translation=0 ∧
      a.field 0≠0 ∧ b.field 0≠0 ∧ a.field 0=(∑ i,z.2 i • (radiusRulers f 1 0).2.2.1 i) ∧
      (∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (a.field x)=b.field (placed f.chart x)) ∧
      forceSlope (placed f.chart) a f.chart.base.coords=k ∧ forceSlope (inverseCoord f.chart) b f.point=l ∧
      (Nonempty (MarkedCylinder f.chart) ∨ (LinearMap.ker (killingColumns d z.1)=Submodule.span ℝ {z.2} ∧
        Module.finrank ℝ (LinearMap.range (killingColumns d z.1))=2)) := by
  obtain ⟨f,a,b,point,base,state,ra,rb,pa,pb,va,vb,coeff,push,fa,fb⟩:=
    matched_rotation_closure d g u s t k l pos inj ns nt ps pt input z closurePoint
  refine ⟨f,a,b,state,point,base,ra,rb,pa,pb,va,vb,coeff,push,fa,fb,?_⟩
  by_cases cyl : Nonempty (MarkedCylinder f.chart)
  · exact Or.inl cyl
  · right
    have nonzero : z.2≠0 := by intro zero; apply va; simpa [zero] using coeff
    rw [←state] at kernel ⊢
    exact rank_two_without_cylinder f pos inj a b (by simpa only [Generator.spin,ra] using ns)
      (by simpa only [Generator.spin,rb] using nt) pa pb (by simpa only [base] using va) push
      (by simpa only [fa,fb] using nz) cyl z.2 nonzero kernel

end
end Ericksen.Plane
