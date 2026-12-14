import Ericksen.MatchedPoleBalls
import Ericksen.UniformOffAxisMarks

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior AmbientGerm

/-- Interior labels on a fixed meridian approach either selected material
pole within any strictly positive angular tolerance. -/
theorem pole_has_close_label {e δ : ℝ} (pole : e=0 ∨ e=Real.pi) (pd : 0<δ) :
    ∃ b : shellStrip,|b.val.1-e|<δ := by
  let a:=min (Real.pi/2) (δ/2)
  have pa : 0<a:=lt_min (by positivity) (half_pos pd)
  have ap : a<Real.pi:=(min_le_left ..).trans_lt (half_lt_self Real.pi_pos)
  have ad : a<δ:=(min_le_right ..).trans_lt (half_lt_self pd)
  rcases pole with rfl|rfl
  · exact ⟨⟨(a,0),⟨pa,ap⟩,mem_univ _⟩,by simpa [abs_of_pos pa] using ad⟩
  · refine ⟨⟨(Real.pi-a,0),⟨sub_pos.mpr ap,sub_lt_self _ pa⟩,mem_univ _⟩,?_⟩
    change |Real.pi-a-Real.pi|<δ;simpa [abs_of_pos pa] using ad

/-- A sufficiently close representative with a forward ball wider than
twice the bound for distance to the pole reaches the pole and identifies every germ on the
lifted cap. The identity includes transverse Cartesian derivatives. -/
theorem forward_ball_removes_pole {d} (c : MaterialCircleBand) (U : Mat) (ort : U.transpose*U=1)
    {r e δ w : ℝ} (hr : 0<r) (pole : e=0 ∨ e=Real.pi) (pd : 0<δ) (wide : 2*r*δ≤w)
    (S : C(shellStrip,AmbientGerm (id : V → V))) (base : ∀ z,(S z).base=materialShellMark c.sourceCenter U r z)
    (b : shellStrip) (close : |b.val.1-e|<δ) (f : BasedFrame d) (mark : f.chart.base.coords=materialShellMark c.sourceCenter U r b)
    (rep : S b∈graph (placed f.chart) univ) (F : V → V) (an : AnalyticOnNhd ℝ F (ball f.chart.base.coords w))
    (agree : F =ᶠ[𝓝 f.chart.base.coords] placed f.chart)
    (phys : ∀ x∈ball f.chart.base.coords w,∃ h : BasedFrame d,h.chart.base.coords=x ∧ placed h.chart=F ∧
      materialSlopePair h c.material c.spatial=(c.forwardSlope,c.inverseSlope) ∧
      ∀ᶠ y in 𝓝 x,fderiv ℝ F y (c.material.field y)=c.spatial.field (F y)) :
    polarCapExtends d c U r e S := by
  let x:=materialShellMark c.sourceCenter U r
  let o:=shellPoint c.sourceCenter U r e 0
  have short (z : shellStrip) (near : |z.val.1-e|<δ) : dist (x z) o<r*δ:=
    (shell_pole_distance c.sourceCenter U ort hr pole _ _).trans_lt (mul_lt_mul_of_pos_left near hr)
  have fromBase : dist o f.chart.base.coords<r*δ:=by rw [mark,dist_comm];exact short b close
  have oIn : o∈ball f.chart.base.coords w := mem_ball.mpr (by nlinarith only [wide,fromBase,mul_pos hr pd])
  have inside (z : shellStrip) (near : |z.val.1-e|<δ) : x z∈ball f.chart.base.coords w := mem_ball.mpr
    ((dist_triangle _ o _).trans_lt (by nlinarith only [wide,short z near,fromBase]))
  obtain ⟨h,bh,fw,sl,law⟩:=phys o oIn
  have ag : F =ᶠ[𝓝 (id ((S b).base))] placed f.chart := by change F =ᶠ[𝓝 (S b).base] _;rw [base,←mark];exact agree
  have cap:=full_germ_on_polar_cap c.sourceCenter U r e δ S base F (fun z hz=>an _ (inside z hz)) b close
    ⟨mem_univ _,rep.2.trans ag.germ_eq.symm⟩
  exact ⟨h,δ,pd,bh,sl,by rw [bh,fw];exact law,fw ▸ cap⟩

/-- An off-axis opposite trace gives a physical chart through the material
pole with the original force slopes and every germ on a single lifted cap.
This implication only needs orthogonality of the material ruler. -/
theorem off_axis_opposite_trace_removes_pole {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (c : MaterialCircleBand) (p : V) (U : Mat) {r e : ℝ} (T : V) (center : c.spatial.field p=0)
    (ort : U.transpose*U=1) (hr : 0<r) (pole : e=0 ∨ e=Real.pi) (off : c.spatial.rotation T≠0)
    (S : C(shellStrip,AmbientGerm (id : V → V))) (G : shellStrip → V)
    (phys : ∀ z,(S z).base=materialShellMark c.sourceCenter U r z ∧ materialRealizedGerm d c (S z))
    (read : ∀ z (F : V → V),S z∈graph F univ → G =ᶠ[𝓝 z] F ∘ materialShellMark c.sourceCenter U r)
    (err : ∃ C≥0,∀ z : shellStrip,dist (corotatingDirection c.spatial p (G z)) T≤C*|z.val.1-e|) :
    polarCapExtends d c U r e S := by
  obtain ⟨A,cp,away,member⟩:=physical_shell_image_compact pos c.material c.spatial c.sourceCenter p c.source_zero center U ort hr
  obtain ⟨η,pη,K,ck,offK,band⟩:=compact_band_at_opposite_trace c.spatial p T off A cp away
  let rev : MaterialCircleBand :=
    { material:=c.spatial,spatial:=c.material,sourceCenter:=p,source_zero:=center,band:=K,compact_band:=ck
      off_axis:=offK,accelerationBound:=0,forwardSlope:=c.inverseSlope,inverseSlope:=c.forwardSlope }
  obtain ⟨M,pM,bound⟩:=uniform_off_axis_physical_marks (fun i=>inv_pos.mpr (pos i)) (fun _ _ v=>inj (inv_injective v)) rev
  obtain ⟨w,pw,balls⟩:=reciprocal_bracket_forward_balls pos inj c pM.le
  obtain ⟨C,pc,distLe⟩:=err
  let δ:=min (w/(2*r)) (η/(C+1))
  have pd : 0<δ:=lt_min (div_pos pw (by positivity)) (div_pos pη (by positivity))
  obtain ⟨b,close⟩:=pole_has_close_label pole pd
  obtain ⟨f,m,image,sl,law,rep⟩:=polar_section_representative c U r S G phys read b
  obtain ⟨g,ch,base,_,_,swap,push⟩:=reciprocal_physical_seed pos inj f c.material c.spatial law
  have inK : g.chart.base.coords-p∈K := by
    rw [base];apply band f.point (member b f m law.self_of_nhds)
    rw [image];apply (distLe b).trans
    have small:=(le_div_iff₀ (by positivity : 0<C+1)).mp (close.le.trans (min_le_right ..))
    nlinarith only [small,abs_nonneg (b.val.1-e)]
  have inf := bound g inK (swap.trans (congrArg Prod.swap sl)) push
  obtain ⟨F,an,ag,actual⟩:=balls f g ch inf.le sl law
  have wide : 2*r*δ≤w:=by rw [mul_comm];exact (le_div_iff₀ (by positivity)).mp (min_le_left ..)
  exact forward_ball_removes_pole c U ort hr pole pd wide S (fun z=>(phys z).1) b close f m rep F an ag actual

/-- A nonremovable physical pole with a controlled quotient trace must have
that trace on the opposite rotation axis. -/
theorem nonremovable_trace_on_axis {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (c : MaterialCircleBand) (p : V) (U : Mat) {r e : ℝ} (T : V) (center : c.spatial.field p=0)
    (ort : U.transpose*U=1) (hr : 0<r) (pole : e=0 ∨ e=Real.pi)
    (S : C(shellStrip,AmbientGerm (id : V → V))) (G : shellStrip → V)
    (phys : ∀ z,(S z).base=materialShellMark c.sourceCenter U r z ∧ materialRealizedGerm d c (S z))
    (read : ∀ z (F : V → V),S z∈graph F univ → G =ᶠ[𝓝 z] F ∘ materialShellMark c.sourceCenter U r)
    (err : ∃ C≥0,∀ z : shellStrip,dist (corotatingDirection c.spatial p (G z)) T≤C*|z.val.1-e|)
    (blocked : ¬polarCapExtends d c U r e S) : c.spatial.rotation T=0 :=
  by_contra fun off=>blocked (off_axis_opposite_trace_removes_pole pos inj c p U T center ort hr pole off S G phys read err)

end
end Ericksen.Plane.Dilation
