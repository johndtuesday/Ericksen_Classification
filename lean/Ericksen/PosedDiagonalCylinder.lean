import Ericksen.MatchedRotationPoses

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix OrbitPair Meridian

/-- A diagonal cylindrical profile in independent source and target poses
gives a marked cylinder on the original chart. The target pose absorbs
both the angle offset and the additive height, while preserving zero shear. -/
theorem marked_posed_diagonal {c : Chart} (s t : SourcePose) {o : V} {a κ b θ h : ℝ}
    (ha : 0<a) (vol : a^2*κ*b=1) (ho : 0<o 0) (mark : s.act (F3.source o)=c.base.coords)
    (row : posedPlacement s t (placed c) ∘ F3.source =ᶠ[𝓝 o]
      fun z => cyl (a*z 0) (κ*z 1+θ) (b*z 2+h)) :
    ∃ m : MarkedCylinder c,m.A=a ∧ m.M=κ ∧ m.K=0 ∧ m.E=b ∧ m.R=1 := by
  let g : Motion := ⟨s.Q,s.unit,s.shift⟩
  let u : Motion := ⟨t.Q*F3.rotation θ,by
    simp only [transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc t.Q.transpose,t.unit,one_mul,F3.rotation_transpose_mul],
    t.act ![0,0,h]⟩
  have translate (r φ z : ℝ) : u.act (cyl r φ z)=t.act (cyl r (φ+θ) (z+h)) := by
    have localRow : (F3.rotation θ).mulVec (cyl r φ z)+![0,0,h]=cyl r (φ+θ) (z+h) := by
      ext i; fin_cases i <;> simp [F3.rotation,cyl,mulVec,dotProduct,Fin.sum_univ_three,Real.cos_add,Real.sin_add] <;> ring
    simp only [u,Motion.act,SourcePose.act,←mulVec_mulVec,←localRow,mulVec_add,add_assoc]
  refine ⟨{A:=a,M:=κ,K:=0,E:=b,R:=1,positive:=ha,radius:=one_pos,volume:=vol,g:=g,h:=u,o:=o,
           regular:=ho,mark:=mark,row:=?_},rfl,rfl,rfl,rfl,rfl⟩
  filter_upwards [row] with z eq
  have back := congrArg t.act eq
  change t.act (t.back (placed c (s.act (F3.source z))))=_ at back
  simpa only [t.act_back,zero_mul,add_zero,translate] using back

/-- Global analytic quotient coordinates agreeing in a physical pose
turn vanishing of the original forward pressure into a zero-shear cylinder,
with the physical angular ratio and an identified squared stretch. -/
theorem zero_pressure_posed_diagonal {d : V} {m : RotationMark d} (b : RotationPoses m)
    {R Z ψ : P → ℝ} (aR : AnalyticOnNhd ℝ R {y | 0<y 0}) (aZ : AnalyticOnNhd ℝ Z {y | 0<y 0})
    (aψ : AnalyticOnNhd ℝ ψ {y | 0<y 0}) (pr : 0<R ![b.radius,0])
    (agree : placed b.frame.chart ∘ F3.source =ᶠ[𝓝 (meridianEmbedding ![b.radius,0])]
      quotientPlacement R Z ψ (b.v/b.w) b.v)
    (zero : forceSlope (placed m.frame.chart) m.source m.frame.chart.base.coords=0) :
    ∃ (c : MarkedCylinder m.frame.chart) (i : Fin 3),
      c.K=0 ∧ c.M=b.v/b.w ∧ c.R=1 ∧ (c.M*c.A)^2=d i := by
  let p : P := ![b.radius,0]
  let o := meridianEmbedding p
  have mark : F3.source o=b.frame.chart.base.coords := (source_meridian_section p).trans b.base.symm
  have ppos : 0<o 0 := b.off
  have hp : 0<R (radiusHeight o) := by rwa [radius_height_meridian]
  obtain ⟨i,a,e,h,θ,ha,vol,idx,rad,height,phase,_⟩ := zero_forward_slope_diagonal b.frame ppos mark
    b.sourceRate.ne' b.targetRate.ne' hp aR aZ aψ agree (b.pressure.trans zero)
  have profile : posedPlacement b.source b.target (placed m.frame.chart) ∘ F3.source =ᶠ[𝓝 o]
      fun z => cyl (a*z 0) ((b.v/b.w)*z 1+b.v*θ) (e*z 2+h) := by
    rw [←b.placement]
    filter_upwards [agree,(continuousAt_apply (x:=o) (i:=(0:Fin 3))).eventually (lt_mem_nhds ppos)] with z eq hz
    change placed b.frame.chart (F3.source z)=_ at eq
    change placed b.frame.chart (F3.source z)=_
    rw [eq]; unfold quotientPlacement
    have mem : (![z 0,z 2]:P)∈{y : P | 0<y 0} := hz
    rw [rad mem,height mem,phase mem]; rfl
  obtain ⟨c,A,M,K,_,U⟩ := marked_posed_diagonal b.source b.target ha vol ppos
    ((congrArg b.source.act (source_meridian_section p)).trans b.original) profile
  exact ⟨c,i,K,M,U,by rwa [M,A]⟩

end
end Ericksen.Plane.CylinderModes
