import Ericksen.TransportedMaterialLines
import Ericksen.PolarTubeRadius

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Transverse readings remain uniformly small after a finite source spin fixing the
axis. The factor three allows for the coordinate sup norm on test vectors. -/
theorem transported_transverse_reading (Y : Generator 1) (n a b : V) (axis : Y.rotation n=0)
    (t σ E : ℝ) (unit : |σ|=1) (line : b=σ • linearPart (sphereRotation 0 Y.spin) t a)
    (est : ∀ v : V,dot n v=0 → ‖v‖≤1 → |dot a v|≤E)
    (w : V) (perp : dot n w=0) (size : ‖w‖≤1) : |dot b w|≤3*E := by
  let g:=sphereRotation 0 Y.spin
  let v:=linearPart g (-t) w
  have rev : linearPart g t v=w:=by change linearPart g t (linearPart g (-t) w)=w;rw [←rotation_add,add_neg_cancel,rotation_zero]
  have read : dot (linearPart g t a) w=dot a v:=by rw [←rev,dot_preserved]
  have perpV : dot n v=0:=by
    rw [←dot_preserved g t n v,rev,spin_kernel_fixed Y n axis t,perp]
  have sizeV : ‖v‖≤3:=(rotation_sup_bound g (-t) w).trans (by linarith)
  have small:=est ((1/3:ℝ) • v) (by change dotProduct n (_ • v)=0;rw [dotProduct_smul,show dotProduct n v=0 from perpV,smul_zero])
    (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/3)];linarith)
  change |dotProduct a (_ • v)|≤E at small
  rw [dotProduct_smul,smul_eq_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/3)] at small
  change |dotProduct b w|≤3*E
  rw [line,smul_dotProduct,smul_eq_mul,abs_mul,unit,one_mul,show dotProduct (linearPart g t a) w=dot a v from read]
  change |dotProduct a v|≤3*E
  linarith

/-- Actual charts on bounded finite similarity orbits of the developed unit shell
satisfy both polar stress estimates in cylindrical radius, uniformly in the longitude,
representative, bounded flow time and all norm-bounded transverse directions. -/
theorem transported_polar_tube_projector :
∀ (d : V), (∀ j,0<d j) → Function.Injective d → ∀ (c : MaterialCircleBand) (q : V),
    c.sourceCenter=0 → c.spatial.field q=0 → ∀ (U : Mat) (ort : U.transpose*U=1),U.det=1 →
    ∀ (ω e : ℝ),0<ω → c.material.spin=ω • U.mulVec (basisVector 2) → (e=0 ∨ e=Real.pi) →
    ∀ (S : C(shellStrip,AmbientGerm (id : V→V))) (G : shellStrip→V) (N : ℕ) (i : Fin 3) (K η T : ℝ),
      1≤N → 0<η → 0≤T →
      (∀ z,(S z).base=materialShellMark c.sourceCenter U 1 z ∧ materialRealizedGerm d c (S z)) →
      polarSpectralRates d c U 1 e S G N i K η →
      ∃ L>0,∃ δ>0,∀ (z : shellStrip) (f : BasedFrame d) (t : ℝ), |t|≤T →
        f.chart.base.coords=materialShellMark c.sourceCenter U 1 z → S z∈graph (placed f.chart) univ →
        |z.val.1-e|<δ →
        let x:=properRay c.material 0 f.chart.base.coords t
        let u:=Real.exp t*Real.sin z.val.1
        let n:=(angularSphereMap U ort (e,0)).val
        ∃ h : BasedFrame d,h.chart.base.coords=x ∧
          placed h.chart =ᶠ[𝓝 x] (fun y=>properRay c.spatial q (placed f.chart (properRay c.material 0 y (-t))) t) ∧
          (let a:=materialColumns h h.point i
           let P:=vecMulVec a a
           ∀ v w : V,dot n v=0 → dot n w=0 → ‖v‖≤1 → ‖w‖≤1 →
             |dot v (P.mulVec w)|≤L*u^(2*(N:ℝ)⁻¹) ∧ |dot n (P.mulVec w)|≤L*u^((N:ℝ)⁻¹)) := by
  intro d pos inj c q src _ U ort det ω e _ spin pole S G N i K η T pN pη _ _ rate
  let n:=(angularSphereMap U ort (e,0)).val
  have axis:=aligned_sphere_pole_axial c.material U ort det ω spin pole
  obtain ⟨M,pM,est⟩:=polar_transverse_readings pos inj c src U ort pole axis S G pN rate
  let α:=(N:ℝ)⁻¹
  let C:=Real.pi/2*Real.exp T
  let A:=3*M*C^α
  have pC : 0<C:=by dsimp [C];positivity
  have pA : 0<A:=mul_pos (mul_pos (by norm_num) pM) (Real.rpow_pos_of_pos pC _)
  refine ⟨max (A*A) (3*A),lt_of_lt_of_le (mul_pos pA pA) (le_max_left ..),min η 1,lt_min pη zero_lt_one,?_⟩
  intro z f t time mark rep small x u _
  obtain ⟨h,mk,eq⟩:=finite_similarity_chart f pos inj c.material c.spatial 0 q t
  have law:=finite_similarity_derivative f h c.material c.spatial 0 q t mk (Filter.EventuallyEq.of_eq eq)
  obtain ⟨σ,unit,line⟩:=rotated_material_line f h pos inj _ _ t law i
  have sn : 0<Real.sin z.val.1:=Real.sin_pos_of_pos_of_lt_pi z.property.1.1 z.property.1.2
  have pu : 0<u:=mul_pos (Real.exp_pos _) sn
  have cmp : |z.val.1-e|≤C*u:=tube_angle_le_radius e z.val.1 t T pole z.property.1 (small.le.trans (min_le_right ..)) time
  have power : |z.val.1-e|^α≤C^α*u^α:=by
    rw [←Real.mul_rpow pC.le pu.le]
    apply Real.rpow_le_rpow (abs_nonneg _) cmp
    exact inv_nonneg.mpr (Nat.cast_nonneg N)
  have read (w : V) (hw : dot n w=0) (pw : ‖w‖≤1) : |dot (materialColumns h h.point i) w|≤A*u^α:=by
    have bound:=transported_transverse_reading c.material n _ _ axis t σ _ unit line (est z f mark rep small.le) w hw pw
    exact bound.trans (by dsimp only [A];nlinarith only [mul_le_mul_of_nonneg_left power (show 0≤3*M by positivity)])
  refine ⟨h,mk,Filter.EventuallyEq.of_eq eq,?_⟩
  exact tube_rank_one_powers (materialColumns h h.point i) n (by simpa [dot] using (marked_director_grams h pos inj).1 i i)
    (angularSphereMap U ort (e,0)).property pA pu read

end
end Ericksen.Plane.Dilation
