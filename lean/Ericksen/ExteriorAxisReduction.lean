import Ericksen.ExteriorSignedDescent

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility AmbientGerm

/-- The outstanding order-zero lifting assertion for a particular based inverse
section. A single signed matrix field must locally agree with the axes of the
same physical representatives as the inverse. There are no state jets in the input. -/
def SignedAxisLift {d r} (g : BasedFrame d) (s t : Generator 0) {q}
    (m : PhysicalMeridian t q g.point) (base : r<m.radius)
    (S : C(Domain r,AmbientGerm (meridianMark m (r:=r)))) : Prop :=
  ∃ A : Domain r → Mat,
    (A=ᶠ[𝓝 (meridianBase m base)] fun u=>g.axes (meridianMark m u)) ∧
    ∀ u,∃ h : BasedFrame d,h.point=meridianMark m u ∧ forwardMatch h s t ∧
      forceSlope (placed h.chart) s h.chart.base.coords=forceSlope (placed g.chart) s g.chart.base.coords ∧
      forceSlope (inverseCoord h.chart) t h.point=forceSlope (inverseCoord g.chart) t g.point ∧
      S u∈graph (inverseCoord h.chart) univ ∧ (A=ᶠ[𝓝 u] fun v=>h.axes (meridianMark m v))

/-- The signed-axis lifting assertion is sufficient for the paper's original
ambient-label, seventeen-component state conclusion, with the given slopes. -/
theorem coherent_state_of_axis_lift {d} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (g : BasedFrame d) (s t : Generator 0) {q : V}
    (spin : t.spin≠0) (axis : t.rotation (t.field q)=0) (push : forwardMatch g s t)
    (m : PhysicalMeridian t q g.point) {r : ℝ} (hr : 0≤r) (base : r<m.radius)
    (orient : ∀ S : C(Domain r,AmbientGerm (meridianMark m (r:=r))),
      S (meridianBase m base)=sheet (inverseCoord g.chart) (meridianBase m base) →
      (∀ u,(S u).base=u) → (∀ u,PhysicallyRepresented g s t m (S u)) → SignedAxisLift g s t m base S) :
    ∃ T : P → Vec 17,
      T=ᶠ[𝓝 (![m.radius,0] : P)] (fun u=>chartMeridianState g (m.atCoord (u 0) (u 1))) ∧
      ∀ u : P,r<u 0 → ∃ h : BasedFrame d,h.point=m.atCoord (u 0) (u 1) ∧ forwardMatch h s t ∧
        forceSlope (placed h.chart) s h.chart.base.coords=forceSlope (placed g.chart) s g.chart.base.coords ∧
        forceSlope (inverseCoord h.chart) t h.point=forceSlope (inverseCoord g.chart) t g.point ∧
        T=ᶠ[𝓝 u] (fun v=>chartMeridianState h (m.atCoord (v 0) (v 1))) := by
  obtain ⟨S,first,sec_,reps,_⟩:=physical_inverse_section iso pos inj g s t spin axis push m hr base
  obtain ⟨A,initial,local_⟩:=orient S first sec_ reps
  choose h pt match_ forw back inv sign using local_
  obtain ⟨f,agrees⟩:=state_descent_of_axes (meridianMark_continuous m r) inj S sec_ A h pt inv sign
  obtain ⟨T,ext_⟩:=exterior_extend_germs f
  let b:=meridianBase m base
  have an : AnalyticAt ℝ (inverseCoord g.chart) (meridianMark m b):=by
    rw [meridianMark_base]; exact inverse_analytic_at_mark iso pos inj g
  have mem : S b∈graph (inverseCoord g.chart) univ:= first ▸ (sheet_graph _ an _ univ).mpr ⟨mem_univ _,EventuallyEq.rfl⟩
  refine ⟨T,ext_ b _ (agrees b g (meridianMark_base m base).symm mem initial),?_⟩
  intro u hu
  let v : Domain r:=⟨u,hu⟩
  exact ⟨h v,pt v,match_ v,forw v,back v,ext_ v _ (agrees v (h v) (pt v) (inv v) (sign v))⟩

end
end Ericksen.Plane.ScrewExterior
