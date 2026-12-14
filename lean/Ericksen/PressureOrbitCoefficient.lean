import Ericksen.PressureMeasuredSlopes

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Compatibility Matrix

/-- A scalar multiple of a radial jet multiplies its three coefficients. -/
theorem pressure_jet_scale (L : ℝ) {f : ℝ → ℝ} {a b c : ℝ} (j : PressureRadialJet f a b c) :
    PressureRadialJet (fun r => L*f r) (L*a) (L*b) (L*c) := by
  simpa only [zero_mul,zero_add] using pressure_jet_mul (pressure_jet_const L) j

/-- The physical orbit-radius eikonal fixes the quadratic axial correction
in terms of the angular diagonal correction and the first angular shear. -/
theorem pressure_orbit_eikonal {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {o : AugmentedIndex → ℝ} {F : D → AugmentedIndex → ℝ} {v : ℝ → D} {I : Set ℝ}
    (s : CapturedPressureStrip d G H k l o F v I) {w : ℝ} (hw : w∈I)
    {m β h δ W V X Y T Z : ℝ} (pb : 0<β)
    (j : PressureGramJet (fun r => cylindricalMatrix d G (F (r • v w))) m β h δ W V X Y T Z) :
    β*Z+4*δ*Y-V^2=0 := by
  let C := fun r : ℝ => cylindricalMatrix d G (F (r • v w))
  let B := stateStrain d G 1 1
  have sym (r) (i t : Fin 3) : C r t i=C r i t := congrArg (fun M : Mat => M i t) (j.symmetric r)
  have ag : AnalyticAt ℝ B o := scalar_poly_analytic _ _
  obtain ⟨_,rz⟩ := j.rz; obtain ⟨_,tz⟩ := j.tz
  have x := pressure_jet_add (pressure_jet_scale 2 j.tt) (pressure_radial_lie_jet s hw ag j.tt)
  have y := pressure_axial_lie_jet s hw ag
  have N := pressure_jet_sub (pressure_jet_mul j.tt j.zz) (pressure_jet_mul tz tz)
  have P := pressure_jet_scale 2 (pressure_jet_sub (pressure_jet_mul j.rt tz) (pressure_jet_mul rz j.tt))
  have Q := pressure_jet_sub (pressure_jet_mul j.rr j.tt) (pressure_jet_mul j.rt j.rt)
  have left := pressure_jet_scale G (pressure_jet_add (pressure_jet_add
    (pressure_jet_mul (pressure_jet_mul N x) x) (pressure_jet_mul (pressure_jet_mul P x) y))
    (pressure_jet_mul (pressure_jet_mul Q y) y))
  let L := 4*H*(∏ i,d i)
  have right := pressure_jet_scale L j.tt
  have eq := pressure_jet_unique left right (by
    filter_upwards [s.actual w hw] with r mem
    let u := speedCovector d G (F (r • v w))
    change G*((C r 1 1*C r 2 2-C r 1 2*C r 1 2)*u 0*u 0+
      2*(C r 0 1*C r 1 2-C r 0 2*C r 1 1)*u 0*u 2+
      (C r 0 0*C r 1 1-C r 0 1*C r 0 1)*u 2*u 2)=L*C r 1 1
    have e := state_eikonal_scalar pos inj mem
    change G*((C r 1 1*C r 2 2-C r 1 2*C r 2 1)*u 0*u 0+
      ((C r 0 1*C r 1 2-C r 0 2*C r 1 1)+(C r 1 0*C r 2 1-C r 1 1*C r 2 0))*u 0*u 2+
      (C r 0 0*C r 1 1-C r 0 1*C r 1 0)*u 2*u 2)=_ at e
    rw [sym r 1 2,sym r 0 1,sym r 0 2] at e
    linear_combination e)
  obtain ⟨_,realized⟩ := (s.actual w hw).exists
  obtain ⟨_,src,_,_,_,ns,_,sg,_⟩ := realized
  have pg : 0<G := sg ▸ lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (src.spin i)))
    (fun h => ns (dotProduct_self_eq_zero.mp h.symm))
  have scale : L=4*G*β^2*δ := by
    apply mul_left_cancel₀ pb.ne' (b:=L) (c:=4*G*β^2*δ)
    linear_combination -eq.1
  have second := eq.2.2
  rw [scale] at second
  exact (mul_eq_zero.mp (show (4*G*β^2)*(β*Z+4*δ*Y-V^2)=0 by linear_combination second)).resolve_left (by positivity)

end
end Ericksen.Plane.CylinderModes
