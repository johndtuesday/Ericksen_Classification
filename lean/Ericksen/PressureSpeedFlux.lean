import Ericksen.PressureBalanceElimination

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Compatibility Matrix

/-- Radial and axial components of the cofactor-weighted squared-speed covector.
The angular covector component vanishes. -/
def pressureSpeedFlux (d : V) (G : ℝ) (i : Fin 3) (x : AugmentedIndex → ℝ) :=
  ((cylindricalMatrix d G x).adjugate.mulVec (speedCovector d G x)) i

/-- The cofactor flux components are analytic scalar readings of the normalized state. -/
theorem pressure_speed_flux_analytic (d : V) (G : ℝ) (i : Fin 3) (o : AugmentedIndex → ℝ) :
    AnalyticAt ℝ (pressureSpeedFlux d G i) o := by
  have a (j k : Fin 3) : AnalyticAt ℝ (meridianStress d G true j k) o := meridian_stress_analytic ..
  let B := stateStrain d G 1 1
  have b : AnalyticAt ℝ B o := scalar_poly_analytic _ _
  have x := ((analyticAt_const (v:=(2:ℝ))).mul b).add (lieReading_analytic b (state_field_analytic d G 0 o))
  have z := lieReading_analytic b (state_field_analytic d G 1 o)
  change AnalyticAt ℝ (fun t => ∑ k,meridianStress d G true i k t*speedCovector d G t k) o
  simp only [Fin.sum_univ_three,speedCovector,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    Matrix.cons_val_two,mul_zero,add_zero]
  exact ((a i 0).mul x).add ((a i 2).mul z)

/-- Squared-speed divergence in the normalized cylindrical variables, with
the factor G suppressed. The radial Jacobian and the speed gradient each
supply one radial weight. -/
def normalizedSpeedDivergence (d : V) (G : ℝ) (x : AugmentedIndex → ℝ) :=
  2*pressureSpeedFlux d G 0 x+lieReading (pressureSpeedFlux d G 0) (stateField d G 0) x+
    lieReading (pressureSpeedFlux d G 2) (stateField d G 1) x

/-- Exact geometric input for the final volume coefficient. The target
rotation has squared-speed Laplacian 4H and the pullback determinant is the
product of the three squared stretches. -/
def ActualMeridianSpeedDivergence : Prop :=
  ∀ {d : V},(∀ i,0<d i) → Function.Injective d → ∀ {G H k l : ℝ} {x},
    x∈actualLocus d G H k l → G*normalizedSpeedDivergence d G x=4*H*(∏ i,d i)

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    {d : V} {G H k l : ℝ} {o : AugmentedIndex → ℝ} {F : D → AugmentedIndex → ℝ} {v : ℝ → D} {I : Set ℝ}

/-- The radial cofactor flux has a measured quadratic coefficient and the
axial cofactor flux has a measured linear coefficient. -/
theorem pressure_speed_flux_jets (s : CapturedPressureStrip d G H k l o F v I) {w : ℝ} (hw : w∈I)
    {m β h δ W V X Y T Z : ℝ}
    (j : PressureGramJet (fun r => cylindricalMatrix d G (F (r • v w))) m β h δ W V X Y T Z) :
    PressureRadialJet (pressureRay F (v w) (pressureSpeedFlux d G 0)) (2*β^2*δ) 0
      (6*β*δ*Y+2*β^2*Z-2*β*V^2) ∧
    ∃ q,PressureRadialJet (pressureRay F (v w) (pressureSpeedFlux d G 2)) 0 (2*β*(h*V-β*W)) q := by
  let C := fun r : ℝ => cylindricalMatrix d G (F (r • v w))
  let B := stateStrain d G 1 1
  have ag : AnalyticAt ℝ B o := scalar_poly_analytic _ _
  obtain ⟨R,rz⟩ := j.rz; obtain ⟨S,tz⟩ := j.tz
  have sym (r) (i t : Fin 3) : C r t i=C r i t := congrArg (fun M : Mat => M i t) (j.symmetric r)
  have x := pressure_jet_add (pressure_jet_scale 2 j.tt) (pressure_radial_lie_jet s hw ag j.tt)
  have y := pressure_axial_lie_jet s hw ag
  have N := pressure_jet_sub (pressure_jet_mul j.tt j.zz) (pressure_jet_mul tz tz)
  have P := pressure_jet_sub (pressure_jet_mul j.rt tz) (pressure_jet_mul rz j.tt)
  have Q := pressure_jet_sub (pressure_jet_mul j.rr j.tt) (pressure_jet_mul j.rt j.rt)
  constructor
  · convert pressure_jet_add (pressure_jet_mul N x) (pressure_jet_mul P y) using 1
    · funext r
      let u := speedCovector d G (F (r • v w))
      change ((C r).adjugate.mulVec u) 0=(C r 1 1*C r 2 2-C r 1 2*C r 1 2)*u 0+
        (C r 0 1*C r 1 2-C r 0 2*C r 1 1)*u 2
      simp [adjugate_fin_three,mulVec,dotProduct,Fin.sum_univ_three,show u 1=0 from rfl,sym r 1 2]
    all_goals ring
  · let L := fderiv ℝ (B ∘ F) 0 (deriv v w)
    refine ⟨2*β*(h*S-β*R)+(m*β-h^2)*L,?_⟩
    convert pressure_jet_add (pressure_jet_mul P x) (pressure_jet_mul Q y) using 1
    · funext r
      let u := speedCovector d G (F (r • v w))
      change ((C r).adjugate.mulVec u) 2=(C r 0 1*C r 1 2-C r 0 2*C r 1 1)*u 0+
        (C r 0 0*C r 1 1-C r 0 1*C r 0 1)*u 2
      simp [adjugate_fin_three,mulVec,dotProduct,Fin.sum_univ_three,show u 1=0 from rfl,sym r 1 2,sym r 0 1,sym r 0 2]
      ring_nf
      simp
    all_goals dsimp only [L]; ring

/-- The quadratic part of the squared-speed divergence evaluates the axial
flux differential on the real axial velocity of the amplitude. -/
theorem pressure_divergence_coefficient (law : ActualMeridianSpeedDivergence) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (s : CapturedPressureStrip d G H k l o F v I) {w : ℝ} (hw : w∈I)
    {m β h δ W V X Y T Z : ℝ}
    (j : PressureGramJet (fun r => cylindricalMatrix d G (F (r • v w))) m β h δ W V X Y T Z) :
    4*(6*β*δ*Y+2*β^2*Z-2*β*V^2)+fderiv ℝ ((pressureSpeedFlux d G 2) ∘ F) 0 (deriv v w)=0 := by
  have jr := (pressure_speed_flux_jets s hw j).1
  have dr := pressure_radial_lie_jet s hw (pressure_speed_flux_analytic ..) jr
  have dz := pressure_axial_lie_jet s hw (pressure_speed_flux_analytic d G 2 o)
  have coeff := pressure_jet_scale G (pressure_jet_add (pressure_jet_add (pressure_jet_scale 2 jr) dr) dz)
  have eq := pressure_jet_unique coeff (pressure_jet_const (4*H*(∏ i,d i))) (by
    filter_upwards [s.actual w hw] with r mem; exact law pos inj mem)
  obtain ⟨_,_,src,_,_,_,ns,_,sg,_⟩ := (s.actual w hw).exists
  have pg : 0<G := sg ▸ lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (src.spin i)))
    (fun h => ns (dotProduct_self_eq_zero.mp h.symm))
  apply (mul_eq_zero.mp (show G*_=0 by linear_combination eq.2.2)).resolve_left pg.ne'

end
end Ericksen.Plane.CylinderModes
