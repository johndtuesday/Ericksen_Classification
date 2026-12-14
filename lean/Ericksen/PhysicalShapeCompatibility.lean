import Ericksen.PhysicalSurfaceRows
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
noncomputable section

/-- Quotient rule for differentiability of two scalar readings on a
three-dimensional material chart at a nonzero denominator. -/
theorem chart_ratio_differentiable {a b : V → ℝ} {x : V} (da : DifferentiableAt ℝ a x)
    (db : DifferentiableAt ℝ b x) (nz : b x≠0) : DifferentiableAt ℝ (fun y=>a y/b y) x := by
  simpa only [div_eq_mul_inv] using da.mul (db.inv nz)

private theorem scaleDiv {a : V → ℝ} {x : V} (da : DifferentiableAt ℝ a x) (b : ℝ) :
    DifferentiableAt ℝ (fun y=>a y/b) x := by
  simpa only [div_eq_mul_inv] using da.mul_const b⁻¹

/-- The six original Gauss and Codazzi measurements in Cartesian partial
derivatives, with the two reference-coordinate scale factors restored. -/
def pairedCartesianRows (u q : ℝ) (G α τ ℓ : V → ℝ) (z : V) : Prop :=
  let r:=Real.sqrt u
  let H:=fun y=>r*(ℓ y+G y/(2*u))
  let P:=fun y=>r*G y*(q-u⁻¹)
  let B:=fun y=>τ y/u+(u^3-1)/(2*u)*α y
  G z*pd 0 τ z+2*pd 0 G z*τ z=q*pd 1 G z ∧
    G z*pd 0 ℓ z=pd 1 τ z+pd 0 G z*(q*G z-ℓ z) ∧
    G z*pd 0 B z+2*pd 0 G z*B z=(u^2*q-u)*pd 1 G z ∧
    G z*pd 0 H z=u*r*pd 1 B z+pd 0 G z*(P z-H z) ∧
    (q*G z*ℓ z-(τ z)^2)*G z= -pd 0 (pd 0 G) z ∧
    (P z*H z-(B z)^2)*(u^2*G z)= -pd 0 (pd 0 G) z

/-- Deduce the six uneliminated surface equations directly from the two
volume-preserving developments with their measured Gram data, and the first
shift rate. The fixed-level rescaling acts on both maps and their derivatives. -/
theorem developed_shape_compatibility {X Y : V → V} {G A D : V → ℝ} {z : V} {q : ℝ → ℝ}
    (sx : ContDiffAt ℝ 3 X z) (sy : ContDiffAt ℝ 3 Y z)
    (sg : ContDiffAt ℝ 2 G z) (sa : ContDiffAt ℝ 2 A z) (sd : ContDiffAt ℝ 2 D z)
    (pu : 0<z 2) (pg : 0<G z)
    (cx : adaptedLeafGram X G A D (fun _=>1) (fun _=>1) z)
    (cy : adaptedLeafGram Y G A D (fun s=>s^2) (fun s=>s⁻¹) z)
    (vol : ∀ᶠ y in 𝓝 z,(jac X y).det=1 ∧ (jac Y y).det=1 ∧ pd 0 A y=q (y 2)) :
    pairedCartesianRows (z 2) (q (z 2)) G (pd 1 A) (directorShear G A D) (directorBend G A D) z := by
  let u:=z 2;let r:=Real.sqrt u;let k:=q u
  let τ:=directorShear G A D;let ℓ:=directorBend G A D
  obtain ⟨x,y⟩:=physical_surface_forms (sx.of_le (by decide)) (sy.of_le (by decide)) (sg.of_le (by decide))
    (sa.of_le (by decide)) (sd.of_le (by decide)) pu pg cx cy vol
  have dg:=sg.differentiableAt (by decide);have da:=sa.differentiableAt (by decide);have dd:=sd.differentiableAt (by decide)
  have pg' := fun i=>(normal_pd_regular (k:=1) sg i).differentiableAt (by decide)
  have pa := fun i=>(normal_pd_regular (k:=1) sa i).differentiableAt (by decide)
  have pd' := fun i=>(normal_pd_regular (k:=1) sd i).differentiableAt (by decide)
  have dprod : DifferentiableAt ℝ (fun t=>2*D t*pd 0 G t/G t) z := chart_ratio_differentiable ((dd.const_mul (2:ℝ)).mul (pg' 0)) dg pg.ne'
  have dt : DifferentiableAt ℝ τ z := scaleDiv (((pa 1).add (pd' 0)).sub dprod) 2
  have dlast := chart_ratio_differentiable (dd.mul (pg' 1)) (dg.pow 2) (pow_ne_zero 2 pg.ne')
  have dl : DifferentiableAt ℝ ℓ z := (((chart_ratio_differentiable (pd' 1) dg pg.ne').sub (pg' 2)).add (da.mul (pg' 0))).sub dlast
  have pr : 0<r:=Real.sqrt_pos.mpr pu
  have sq : r^2=u := Real.sq_sqrt pu.le
  have dN {F : V → V} (sF : ContDiffAt ℝ 3 F z) (a : ℝ) (ha : a≠0) :
      DifferentiableAt ℝ (coordinateLevelNormal F G a) z := by
    have jet (i j : Fin 3) : DifferentiableAt ℝ (fun y=>pd i F y j) z :=
      (ContinuousLinearMap.proj j : V →L[ℝ] ℝ).differentiableAt.comp z ((normal_pd_regular (k:=2) sF i).differentiableAt (by decide))
    have cross : DifferentiableAt ℝ (fun y=>crossProduct (pd 0 F y) (pd 1 F y)) z := by
      apply differentiableAt_pi.mpr; intro i;fin_cases i
      exact ((jet 0 1).mul (jet 1 2)).sub ((jet 0 2).mul (jet 1 1))
      exact ((jet 0 2).mul (jet 1 0)).sub ((jet 0 0).mul (jet 1 2))
      exact ((jet 0 0).mul (jet 1 1)).sub ((jet 0 1).mul (jet 1 0))
    exact ((dg.const_mul a).inv (mul_ne_zero ha pg.ne')).smul cross
  have d1:=dg.const_mul k
  have d2:=((dg.const_mul r).mul_const (k-u⁻¹))
  obtain ⟨x1,x2,x3⟩:=scaled_leaf_compatibility sx (dN sx 1 one_ne_zero) sg d1 dt dl pg one_ne_zero one_ne_zero x
  obtain ⟨y1,y2,y3⟩:=scaled_leaf_compatibility sy (dN sy (u*r⁻¹) (mul_ne_zero pu.ne' (inv_ne_zero pr.ne'))) sg
    d2 ((scaleDiv dt u).add ((pa 1).const_mul ((u^3-1)/(2*u)))) ((dl.add (scaleDiv dg (2*u))).const_mul r) pg pu.ne' (inv_ne_zero pr.ne') y
  have dx : pd 1 (fun t=>k*G t) z=k*pd 1 G z := by
    unfold pd;rw [(dg.hasFDerivAt.const_mul k).fderiv];simp
  have dy : pd 1 (fun t=>r*G t*(k-u⁻¹)) z=(k-u⁻¹)*(r*pd 1 G z) := by
    unfold pd;rw [((dg.hasFDerivAt.const_mul r).mul_const (k-u⁻¹)).fderiv];simp
  change _=1/1*pd 1 (fun t=>k*G t) z at x1
  change _=u/r⁻¹*pd 1 (fun t=>r*G t*(k-u⁻¹)) z at y1
  rw [dx] at x1;rw [dy] at y1
  have coeff : u/r⁻¹*((k-u⁻¹)*(r*pd 1 G z))=(u^2*k-u)*pd 1 G z := by
    rw [div_inv_eq_mul];linear_combination (norm := field_simp [pu.ne'] <;> ring) u*(k-u⁻¹)*pd 1 G z*sq
  rw [coeff] at y1
  exact ⟨by simpa using x1,by simpa using x2,y1,by simpa [div_inv_eq_mul] using y2,by simpa using x3,y3⟩
end
end Ericksen.Variable
