import Ericksen.MaterialPlacementBalls
import Ericksen.CenteredBallGluing

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- A particular physical frame represents a mark of a coherent periodic
material reading, with the same bracket and the same local reciprocal. -/
def materialCircleMember {d} (c : MaterialCircleBand) (f : BasedFrame d) : Prop :=
  ∃ (a : MaterialCircleReadings d c) (t : ℝ) (C : ℝ → V),MaterialCircleMark c f C ∧
    a.bracket t=‖brackets f.state‖ ∧
    (fun u=>a.reciprocal (t+u)) =ᶠ[𝓝 0] materialSphereReading c f C

/-- A single material radius, chosen before any closed curve or marked
frame, gives an actual analytic forward placement with unit Jacobian. -/
theorem material_circle_balls {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (c : MaterialCircleBand) :
    ∃ r>0,∀ f : BasedFrame d,materialCircleMember c f → Nonempty (MaterialPlacementBall f r) := by
  obtain ⟨M,pm,cap⟩:=material_closed_circle_bound pos inj c
  obtain ⟨r,pr,ext⟩:=material_uniform_placement_ball pos inj pm.le
  refine ⟨r,pr,?_⟩;rintro f ⟨a,t,C,h,b,eq⟩
  exact ext f (b ▸ (cap a t).le)

/-- On an open material collar with a continuous center selection at distance
less than the uniform radius, the actual center germs glue to one analytic
forward map. It preserves volume and matches both generators everywhere,
and agrees with the old field on the germ of every fixed center. -/
theorem material_circle_collar {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (c : MaterialCircleBand) :
    ∃ r>0,∀ (C U : Set V) (f : C → BasedFrame d) (old : V → V),
    (∀ a,(f a).chart.base.coords=a.val ∧ materialCircleMember c (f a) ∧ placed (f a).chart =ᶠ[𝓝 a.val] old) →
    IsOpen U → ∀ π : V → V,ContinuousOn π U → MapsTo π U C → (∀ y∈U,y∈ball (π y) r) →
    ∃ F : V → V,AnalyticOnNhd ℝ F U ∧ (∀ y∈U,π y=y → F =ᶠ[𝓝 y] old) ∧
      ∀ y∈U,(jac F y).det=1 ∧ fderiv ℝ F y (c.material.field y)=c.spatial.field (F y) ∧
        ∃ (g : BasedFrame d) (P : MaterialPlacementBall g r),materialCircleMember c g ∧
          y∈ball g.chart.base.coords r ∧ F =ᶠ[𝓝 y] P.forward := by
  classical
  obtain ⟨r,pr,ext⟩:=material_circle_balls pos inj c
  refine ⟨r,pr,?_⟩;intro C U f old seed op π cont maps tube
  let P (a : C):=(ext (f a) (seed a).2.1).some
  let pieces (a : V):=if h : a∈C then (P ⟨a,h⟩).forward else old
  have atCenter (a : C) : pieces a=(P a).forward:=dif_pos a.property
  have reg a (ha : a∈C) : AnalyticOnNhd ℝ (pieces a) (ball a r):=by
    let z : C:=⟨a,ha⟩;change AnalyticOnNhd ℝ (pieces z.val) (ball z.val r)
    rw [atCenter,←(seed z).1];exact (P z).analytic
  have roots a (ha : a∈C) : pieces a =ᶠ[𝓝 a] old:=by
    let z : C:=⟨a,ha⟩;rw [atCenter z];exact ((seed z).1 ▸ (P z).agrees).trans (seed z).2.2
  obtain ⟨an,localEq,agree⟩:=glue_centered_balls pr pieces old reg roots op π cont maps tube
  refine ⟨_,an,agree,?_⟩;intro y hy
  let z : C:=⟨π y,maps hy⟩
  have germ:=localEq y hy
  rw [show pieces (π y)=(P z).forward from atCenter z] at germ
  have mem : y∈ball (f z).chart.base.coords r:=by rw [(seed z).1];exact tube y hy
  obtain ⟨_,_,_,mk,_,_⟩:=(seed z).2.1
  have J:=germ.fderiv_eq (𝕜:=ℝ)
  constructor
  · rw [show jac (fun x=>pieces (π x) x) y=jac (P z).forward y from congrArg (fun L : V →L[ℝ] V=>fun i j=>L (basisVector j) i) J]
    exact (P z).volume y mem
  · refine ⟨?_,f z,P z,(seed z).2.1,mem,germ⟩
    rw [J,show pieces (π y) y=(P z).forward y from germ.self_of_nhds];exact material_ball_match (P z) pr _ _ mk.matched y mem

end
end Ericksen.Plane.Dilation
