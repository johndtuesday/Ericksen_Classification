import Ericksen.SignedRulerAxis
import Ericksen.NormalizedAffineFields

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian

/-- In the actual material ruler the computed spin is the Cartesian spin
read in that ruler, with its orientation sign. -/
theorem physical_principal_spin_components {d : V} (f : BasedFrame d) (pos : ∀ i, 0 < d i)
    (inj : Function.Injective d) (s t : Generator 0) (u : V)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords, fderiv ℝ (placed f.chart) x (s.field x) = t.field (placed f.chart x))
    (vel : s.field f.chart.base.coords = ∑ i,u i • (radiusRulers f 1 0).2.2.1 i) :
    let A := (radiusRulers f 1 0).2.2.1
    principalSpinVector f.state u = fun i => signedRulerVolume A * dotProduct s.spin (A i) := by
  let A := (radiusRulers f 1 0).2.2.1
  have unit : gram A (fun _ => 1) := (radius_ruler_mark f zero_lt_one pos inj).2.1.2.2.1
  have ent (j k : Fin 3) : principalSpinEntry f.state u j k = dotProduct (crossProduct s.spin (A j)) (A k) := by
    simpa only [principalSpinEntry,div_one,show dilation 1 f.state = f.state by ext i; simp [dilation],
      s.rotation_eq_cross] using physical_spin_entries f pos inj s t u zero_lt_one push vel j k
  simpa only [principalSpinVector,ent] using signed_ruler_axial_entries A unit s.spin

/-- Orthogonality to the measured rotation and the physical squared spin
are both preserved in component coordinates, with either ruler orientation. -/
theorem physical_principal_spin_metric {d : V} (f : BasedFrame d) (pos : ∀ i, 0 < d i)
    (inj : Function.Injective d) (s t : Generator 0) (u : V) (pure : dot s.spin s.translation = 0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords, fderiv ℝ (placed f.chart) x (s.field x) = t.field (placed f.chart x))
    (vel : s.field f.chart.base.coords = ∑ i,u i • (radiusRulers f 1 0).2.2.1 i) :
    dotProduct (principalSpinVector f.state u) u = 0 ∧
    dotProduct (principalSpinVector f.state u) (principalSpinVector f.state u) = dot s.spin s.spin := by
  let A := (radiusRulers f 1 0).2.2.1
  let σ := signedRulerVolume A
  have unit : gram A (fun _ => 1) := (radius_ruler_mark f zero_lt_one pos inj).2.1.2.2.1
  have coeff := physical_principal_spin_components f pos inj s t u push vel
  have orth : dotProduct s.spin (s.field f.chart.base.coords) = 0 := by
    simp [Generator.field,s.rotation_eq_cross,show dotProduct s.spin s.translation = 0 from pure]
  have projected : ∑ i,u i * dotProduct s.spin (A i) = 0 := by
    rw [vel] at orth
    simpa only [Fin.sum_univ_three,dotProduct_add,dotProduct_smul,smul_eq_mul] using orth
  constructor
  · rw [coeff]
    change ∑ i,σ * dotProduct s.spin (A i) * u i = 0
    calc
      _ = σ * ∑ i,u i * dotProduct s.spin (A i) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ = 0 := by rw [projected,mul_zero]
  · rw [coeff]
    change ∑ i,(σ * dotProduct s.spin (A i)) * (σ * dotProduct s.spin (A i)) = _
    calc
      _ = σ^2 * ∑ i,(dotProduct s.spin (A i))^2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ = _ := by rw [unit_ruler_square_sum A unit,signed_ruler_volume_sq A unit,one_mul]; rfl

/-- A unit vector perpendicular to the measured velocity is outside its
linear span, including when the velocity vanishes. -/
theorem orthogonal_unit_outside_span (c u : V) (orth : dotProduct c u = 0) (unit : dotProduct c c = 1) :
    c ∉ Submodule.span ℝ {u} := by
  intro h
  obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp h
  have zero : dotProduct c c = 0 := by
    calc _ = dotProduct c (a • u) := congrArg (dotProduct c) eq.symm
         _ = 0 := by rw [dotProduct_smul,orth,smul_zero]
  exact zero_ne_one (zero.symm.trans unit)


/-- The concrete axial coefficients are unit and perpendicular to the
measured rotation at every actual normalized closure point. -/
theorem closure_axial_unit_orthogonal (d : V) (g : P → BasedFrame d) (u : P → V)
    (s t : Generator 0) (k l : ℝ) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (ns : s.spin≠0) (nt : t.spin≠0) (ps : dot s.spin s.translation=0) (pt : dot t.spin t.translation=0)
    (input : ∀ y : P,0<y 0 → let f:=g y
      (∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x)) ∧
      s.field f.chart.base.coords=(∑ i,u y i • (radiusRulers f (y 0) 0).2.2.1 i) ∧
      squareSum (u y)=(y 0)^2*dot s.spin s.spin ∧
      forceSlope (placed f.chart) s f.chart.base.coords=k ∧ forceSlope (inverseCoord f.chart) t f.point=l)
    {z : Vec 17 × V} (hz : z ∈ closure (rotationReading (fun y => (g y).state) u '' {y | 0 < y 0})) :
    let c := (Real.sqrt (dot s.spin s.spin))⁻¹ • principalSpinVector z.1 z.2
    dotProduct c z.2 = 0 ∧ dotProduct c c = 1 := by
  obtain ⟨f,a,b,point,base,state,ra,rb,pa,pb,va,vb,coef,push,ka,lb⟩ :=
    matched_rotation_closure d g u s t k l pos inj ns nt ps pt input z hz
  have eq : a.spin = s.spin := by simp only [Generator.spin,ra]
  have vp : a.field f.chart.base.coords = ∑ i,z.2 i • (radiusRulers f 1 0).2.2.1 i := base ▸ coef
  obtain ⟨orth,norm⟩ := physical_principal_spin_metric f pos inj a b z.2 pa push vp
  rw [state] at orth norm
  rw [eq] at norm
  have positive : 0 < dot s.spin s.spin := lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (s.spin i)))
    (fun h => ns (dotProduct_self_eq_zero.mp h.symm))
  have sq := Real.sq_sqrt positive.le
  have nz := (Real.sqrt_pos.mpr positive).ne'
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,orth,mul_zero,norm,true_and]
  field_simp

end
end Ericksen.Plane
