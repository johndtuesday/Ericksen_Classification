import Ericksen.AdaptedSurfaceEquations
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
noncomputable section

/-- The measurable mixed second form entry of the current level. -/
def directorShear (G A D : V → ℝ) (y : V) : ℝ :=
  (pd 1 A y+pd 0 D y-2*D y*pd 0 G y/G y)/2

/-- The measurable eta principal entry of the current level. -/
def directorBend (G A D : V → ℝ) (y : V) : ℝ :=
  pd 1 D y/G y-pd 2 G y+A y*pd 0 G y-D y*pd 1 G y/(G y)^2

/-- The unit cofactor normal in coordinate order with a fixed positive
within-level area multiplier. -/
def coordinateLevelNormal (X : V → V) (G : V → ℝ) (a : ℝ) (y : V) : V :=
  (a*G y)⁻¹ • crossProduct (pd 0 X y) (pd 1 X y)

/-- Both measured Euclidean developments, restricted to a fixed invariant
level, supply both complete immersion hypotheses. The reference scale is
obtained with u held fixed, including its factor in the mixed curvature. -/
theorem physical_surface_forms {X Y : V → V} {G A D : V → ℝ} {z : V} {q : ℝ → ℝ}
    (sx : ContDiffAt ℝ 2 X z) (sy : ContDiffAt ℝ 2 Y z)
    (sg : ContDiffAt ℝ 1 G z) (sa : ContDiffAt ℝ 1 A z) (sd : ContDiffAt ℝ 1 D z)
    (pu : 0<z 2) (pg : 0<G z)
    (cx : adaptedLeafGram X G A D (fun _=>1) (fun _=>1) z)
    (cy : adaptedLeafGram Y G A D (fun s=>s^2) (fun s=>s⁻¹) z)
    (vol : ∀ᶠ y in 𝓝 z,(jac X y).det=1 ∧ (jac Y y).det=1 ∧ pd 0 A y=q (y 2)) :
    let u:=z 2;let r:=Real.sqrt u
    let τ:=directorShear G A D;let ℓ:=directorBend G A D
    scaledLeafForms X (coordinateLevelNormal X G 1) G (fun y=>q u*G y) τ ℓ 1 1 z ∧
    scaledLeafForms Y (coordinateLevelNormal Y G (u*r⁻¹)) G (fun y=>r*G y*(q u-u⁻¹))
      (fun y=>τ y/u+(u^3-1)/(2*u)*pd 1 A y) (fun y=>r*(ℓ y+G y/(2*u))) u r⁻¹ z := by
  intro u r τ ℓ
  have pr : 0<r := Real.sqrt_pos.mpr pu
  have sq : r^2=u := Real.sq_sqrt pu.le
  have ur : u*r⁻¹=r := by rw [←sq,pow_two,mul_assoc,mul_inv_cancel₀ pr.ne',mul_one]
  have length (g : ℝ) : (r⁻¹*g)^2=u⁻¹*g^2 := by rw [mul_pow,inv_pow,sq]
  have mixed (g b : ℝ) : u*r⁻¹*g*b=u*(g/r)*b := by ring
  have regs:= (sx.eventually (by decide)).and ((sy.eventually (by decide)).and
    ((sg.eventually (by decide)).and ((sa.eventually (by decide)).and (sd.eventually (by decide)))))
  have good:=((eventually_eventually_nhds.mpr cx).and (eventually_eventually_nhds.mpr cy)).and
    (regs.and (vol.and (sg.continuousAt.eventually (Ioi_mem_nhds pg))))
  constructor
  · have normeq : coordinateLevelNormal X G 1=coordinateLevelNormal X G (1*1) := by rw [one_mul]
    rw [normeq];apply level_forms_of_bending (A:=A) (D:=D) (L:=1) (M:=1) zero_lt_one zero_lt_one
    filter_upwards [good] with y ⟨⟨ax,ay⟩,⟨dx,dy,dg,da,dd⟩,⟨vx,vy,qa⟩,gy⟩
    intro level
    obtain ⟨xx,xy,yy,_,_,_⟩:=both_measured_shapes dx dy (dg.differentiableAt (by decide)) (da.differentiableAt (by decide)) (dd.differentiableAt (by decide)) gy (level.symm ▸ pu) ax ay
    obtain ⟨s,t,tt,sz,tz⟩:=ax.self_of_nhds
    change dot (pd 0 X y) (pd 0 X y)=1 at s
    simp only [one_mul,one_pow] at s t tt sz tz ⊢
    exact ⟨gy,vx,s,t,tt,sz,tz,by simpa only [qa,level] using xx,xy,yy⟩
  · apply level_forms_of_bending (A:=A) (D:=D) pu (inv_pos.mpr pr)
    filter_upwards [good] with y ⟨⟨ax,ay⟩,⟨dx,dy,dg,da,dd⟩,⟨vx,vy,qa⟩,gy⟩
    intro level
    change y 2=u at level
    obtain ⟨_,_,_,xx,xy,yy⟩:=both_measured_shapes dx dy (dg.differentiableAt (by decide)) (da.differentiableAt (by decide)) (dd.differentiableAt (by decide)) gy (level.symm ▸ pu) ax ay
    obtain ⟨s,t,tt,sz,tz⟩:=ay.self_of_nhds
    dsimp only at xx xy yy s t tt sz tz ⊢
    rw [level] at s tt sz tz;rw [qa,level] at xx;rw [level] at xy yy
    refine ⟨gy,vy,s,t,(by rw [length];exact tt),sz,?_,?_,?_,?_⟩
    · rw [inv_pow,sq];exact tz
    · rw [ur];exact xx
    · rw [mixed,ur];exact xy
    · rw [ur,show r⁻¹*G y=G y/r by ring];exact yy
end
end Ericksen.Variable
