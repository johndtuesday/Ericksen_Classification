import Ericksen.SphereChartTransition
import Ericksen.VelocityChartIndex

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Set Filter Topology Matrix Phase Frame Cartesian Compatibility

/-- At the angular center the actual velocity is continuous whenever the
physical field is C¹ at the equatorial mark. -/
theorem angular_velocity_regular_center (A : V → V) (Q : Mat) (reg : ContDiffAt ℝ 1 A (angularMark Q 0)) :
    ContinuousAt (angularVelocity Q A) 0 := by
  let w:=angularLabel 0
  have lab : ContDiff ℝ 1 angularLabel:=Complex.equivRealProdCLM.contDiff.add contDiff_const
  have va:=reg.comp w ((regular_shell_mark_smooth 0 Q).of_le (show (1:WithTop ℕ∞)≤2 by decide)).contDiffAt
  have row (i : Fin 3) : ContDiffAt ℝ 1 (shellUnitRow Q i) w := ((regular_shell_frame_smooth Q i).of_le (by decide)).contDiffAt
  have si : ContDiff ℝ 1 (fun z : ℝ×ℝ=>Real.sin z.1):=Real.contDiff_sin.comp contDiff_fst
  have J : ContDiffAt ℝ 1 (angularQuotientFlux A 0 Q 0) w:=
    (si.contDiffAt.mul (sphere_pairing_regular (row 1) va)).prodMk
      ((sphere_pairing_regular (row 2) va).sub ((contDiffAt_const.mul si.contDiffAt).mul (sphere_pairing_regular (row 0) va)))
  have sn : Real.sin w.1≠0:=by simp [w,angularLabel]
  have scaled : ContinuousAt (fun t=>(Real.sin t.1)⁻¹ • angularQuotientFlux A 0 Q 0 t) (angularLabel 0):=((si.contDiffAt.inv sn).smul J).continuousAt
  exact Complex.equivRealProdCLM.symm.continuousAt.comp (scaled.comp (f:=angularLabel) (lab.continuous.continuousAt (x:=0)))

/-- Smoothness at a physical mark gives regularity of its actual
stereographic velocity on a neighborhood in the parameter plane. -/
theorem disk_velocity_regular_at (A : V → V) (U : Mat) (s : Bool) (z : ℂ)
    (reg : ContDiffAt ℝ 1 A (U.mulVec (stereoMark s z))) :
    ContDiffAt ℝ 1 (stereoVelocity s (sphereFieldInRuler U A)) z := by
  let B:=sphereFieldInRuler U A
  let u:=fun w=>poleTurn s (B (stereoMark s w))
  have mb : ContDiff ℝ 1 (fun w=>U.mulVec (stereoMark s w)):=(Cartesian.linear U).contDiff.comp (stereo_mark_smooth s)
  have cu : ContDiffAt ℝ 1 u z:=(stereo_turn_smooth s).contDiffAt.comp z
    ((Cartesian.linear U.transpose).contDiff.contDiffAt.comp z (reg.comp z mb.contDiffAt))
  have row (i : Fin 3): ContDiffAt ℝ 1 (fun w=>u w i) z:=(contDiff_apply ℝ ℝ i).contDiffAt.comp z cu
  have den : ContDiff ℝ 1 stereoDen:=contDiff_const.add (Complex.reCLM.contDiff.pow 2) |>.add (Complex.imCLM.contDiff.pow 2)
  exact (den.contDiffAt.div_const 2).smul ((Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp z
    ((row 0).prodMk (row 1))).sub (contDiffAt_id.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z (row 2))))

/-- At each physical zero the manuscript's angular velocity index equals
its actual stereographic velocity index in every admissible hemisphere. -/
theorem angular_stereo_index_at_zero : localSphereChartIndexTransport := by
  intro A x Q U s k sx ax reg tan oq _ mark ou _ side idx
  have base : angularMark Q 0=x:=by simpa [angularMark,angularLabel] using mark
  let φ:=angularToStereo Q U s
  have atx : φ 0=stereoCoord s (U.transpose.mulVec x):=congrArg (sphereDiskRead U s) base
  have sh : 0<stereoHeight s (U.transpose.mulVec (angularMark Q 0)):=base.symm ▸ side
  obtain ⟨smooth,inj⟩:=angular_stereo_nonsingular Q U s oq ou sh
  have zero : angularVelocity Q A 0=0:=by
    have h : A (regularShellMark 0 Q (angularLabel 0))=0:=by change A (angularMark Q 0)=0;rw [base,ax]
    simp [angularVelocity,angularQuotientFlux,h,dot]
  have back : U.mulVec (stereoMark s (φ 0))=x:=atx ▸ (rotated_stereo_inverses U ou s).2 x sx side.le
  have g:=disk_velocity_regular_at A U s (φ 0) (back.symm ▸ reg)
  have index:=planar_velocity_index_transport (angularVelocity Q A) (stereoVelocity s (sphereFieldInRuler U A))
    φ k smooth inj zero (angular_velocity_regular_center A Q (base.symm ▸ reg)) (angular_velocity_local_index idx)
    ((g.eventually (by decide)).mono (fun _ h=>h.continuousAt)) (angular_stereo_velocity_germ Q U s A oq ou sh (base.symm ▸ tan))
  change planarLocalIndex _ (stereoCoord s (U.transpose.mulVec x)) k
  rwa [←atx]

/-- Poincaré–Hopf with the indices measured in the paper's actual angular
rulers. A finite exact zero enumeration and the local index readings suffice. -/
theorem angular_sphere_index_sum : spherePoincareHopf :=
  sphere_index_of_local_chart_transport angular_stereo_index_at_zero

/-- Under the regular-sphere analytic, unit, pressure and co-rotation
hypotheses, nonpositive slope at the zeros forces helicity to vanish
everywhere on the unit sphere. All topological inputs are proved. -/
theorem regular_sphere_helicity_zero (e : V → V) (Y : Generator 1) (center : Y.field 0=0)
    (an : ∀ x,dot x x=1 → AnalyticAt ℝ e x)
    (unit : ∀ x,dot x x=1 → (fun y=>dot (e y) (e y)) =ᶠ[𝓝 x] fun _=>1)
    (bal : ∀ x,dot x x=1 → ∃ p,pressureBalances (Tilt.tensor e e) p x)
    (move : ∀ x,dot x x=1 → Tilt.dir Y.field e =ᶠ[𝓝 x] fun y=>Y.rotation (e y))
    (nonpos : ∀ x,dot x x=1 → directorSphereField Y e x=0 →
      dot (divergence (Tilt.tensor e e) x) (Y.field x)≤0) :
    ∀ x,dot x x=1 → directorHelicity e x=0 :=
  regular_sphere_helicity_of_index_formula angular_sphere_index_sum e Y center an unit bal move nonpos

end
end Ericksen.Plane.Dilation
