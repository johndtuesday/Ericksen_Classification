import Ericksen.PolarDirectorOrbitTransport
import Ericksen.PolarAxialJetTransport
namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Components of the common similarity velocity in the frozen scaled basis.
The coefficients are linear functions on the physical Cartesian chart. -/
def poleOrbitCoeff (ω r : ℝ) (j : Fin 3) : V →L[ℝ] ℝ :=
  let X : Fin 3 → V →L[ℝ] ℝ := fun a => ContinuousLinearMap.proj a
  ![r⁻¹ • (X 0 - ω • X 1),r⁻¹ • (X 1 + ω • X 0),X 2] j

/-- The coefficient at longitude θ contains no shrinking radius in its denominator
after evaluation at the cylindrical mark. -/
theorem pole_orbit_coeff_mark {r : ℝ} (pr : 0<r) (ω θ z : ℝ) (j : Fin 3) :
    poleOrbitCoeff ω r j (cyl r θ z) =
      ![Real.cos θ-ω*Real.sin θ,Real.sin θ+ω*Real.cos θ,z] j := by
  fin_cases j <;> simp [poleOrbitCoeff,cyl] <;> field_simp [pr.ne'] <;> ring

/-- The coefficient values and all their frozen first derivatives are bounded
by 1+|ω| on the physical unit shell, uniformly for either signed height. -/
theorem pole_orbit_coeff_bounds {r z : ℝ} (pr : 0<r) (hz : |z|≤1) (ω θ : ℝ) :
    (∀ j, |poleOrbitCoeff ω r j (cyl r θ z)|≤1+|ω|) ∧
    ∀ a j, |poleJetD r a (poleOrbitCoeff ω r j) (cyl r θ z)|≤1+|ω| := by
  have trig {a b : ℝ} (ha : |a|≤1) (hb : |b|≤1) : |a|+|ω*b|≤1+|ω| := by
    rw [abs_mul]; exact add_le_add ha (mul_le_of_le_one_right (abs_nonneg _) hb)
  constructor
  · intro j; rw [pole_orbit_coeff_mark pr]
    fin_cases j
    · exact (abs_sub ..).trans (trig (Real.abs_cos_le_one _) (Real.abs_sin_le_one _))
    · exact (abs_add ..).trans (trig (Real.abs_sin_le_one _) (Real.abs_cos_le_one _))
    · exact hz.trans (by linarith [abs_nonneg ω])
  · intro a j
    rw [poleJetD,partialD,(poleOrbitCoeff ω r j).hasFDerivAt.fderiv]
    fin_cases j <;> fin_cases a <;> simp [poleOrbitCoeff,poleStep,basisVector,pr.ne',mul_inv_cancel_left₀,←mul_assoc] <;>
      positivity

/-- The scalar director component equation in the frozen basis on the actual
chart germ. A family of components closed under the spin can use any indexing. -/
theorem pole_component_orbit_law {I : Type*} {d c q U ω S} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U ω S) (H : PoleMatchedDevelopment g) (y : V) (i : Fin 3)
    {r : ℝ} (pr : 0<r) (ix : I → Fin 3) (next : I → I) (s : I → ℝ)
    (spin : ∀ t (v : V), ![-ω*v 1,ω*v 0,0] (ix t) = s t*v (ix (next t))) (t : I) :
    let f := g.frame y
    (fun z => ∑ j,poleOrbitCoeff ω r j z * poleJetD r j (fun w => poleDirector f i w (ix t)) z)
      =ᶠ[𝓝 f.chart.base.coords] fun z => s t * poleDirector f i z (ix (next t)) := by
  intro f
  let Y := polarRulerGenerator c.material U
  have cen := H.source ▸ c.source_zero
  have cy : Y.field 0=0 := by rw [pole_posed_velocity _ _ H.ort H.det _ H.spin cen]; ext a;fin_cases a <;> simp
  have law := developed_frame_match g H.source H.target H.ort H.det H.spin H.physical y
  have orbit := pole_signed_orbit_germ pos inj f Y c.spatial 0 q cy H.target law i
  filter_upwards [orbit,(pole_director_two pos inj f i).eventually (by decide)] with z eq reg
  let D := poleDirector f i
  have comp := Tilt.dir_comp (fun _ => Y.field z) _ (reg.differentiableAt (by decide)) (ix t)
  let L := fderiv ℝ (fun w => D w (ix t)) z
  have read : L (Y.field z) = s t * D z (ix (next t)) := by
    change fderiv ℝ D z (Y.field z) (ix t) = L (Y.field z) at comp
    rw [←comp,eq,pole_posed_director_spin H.ort H.det H.spin cen,spin]
  have expand := congrArg L (basis_sum (Y.field z))
  simp only [map_sum,map_smul,smul_eq_mul] at expand
  rw [←read,←expand]
  apply Finset.sum_congr rfl; intro j _
  change poleOrbitCoeff ω r j z*(poleStep r j*L (basisVector j))=Y.field z j*L (basisVector j)
  rw [←mul_assoc,pole_posed_velocity _ _ H.ort H.det _ H.spin cen]
  congr 1;fin_cases j <;> simp [poleStep,poleOrbitCoeff,pr.ne',mul_comm,mul_left_comm]
  field_simp [pr.ne']

end
end Ericksen.Plane.Dilation
