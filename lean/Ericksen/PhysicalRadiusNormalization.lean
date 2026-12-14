import Ericksen.ScaledMeridianFrame

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Matrix Meridian

/-- Recover local linear radius and height in the original units from
linear agreement of the simultaneously rescaled meridian. -/
theorem unscale_meridian_germ {s a b : ℝ} (hs : s≠0) (G : P → P) (p : P)
    (agreement : ∀ᶠ q in 𝓝 (s⁻¹ • p),dilationConjugate s G q=![a*q 0,b*q 1]) :
    ∀ᶠ q in 𝓝 p,G q=![a*q 0,b*q 1] := by
  have lim : ContinuousAt (fun y : P => s⁻¹ • y) p := (continuous_const.smul continuous_id).continuousAt
  filter_upwards [lim.eventually agreement] with q h
  change s⁻¹ • G (s • s⁻¹ • q)=_ at h
  rw [smul_inv_smul₀ hs] at h
  have eq := congrArg (s • ·) h
  dsimp only at eq; rw [smul_inv_smul₀ hs] at eq
  rw [eq]; ext i; fin_cases i <;> simp [Pi.smul_apply,smul_eq_mul] <;> field_simp

/-- Every positive cylindrical radius has a unit-meridian representative
at an interior latitude. Both signs of the axial coordinate are allowed. -/
theorem positive_meridian_ray {p : P} (hp : 0<p 0) :
    ∃ s : ℝ,0<s ∧ ∃ u ∈ Ioo (-1:ℝ) 1,s⁻¹ • p=unitMeridian u := by
  have nz : p≠0 := fun eq => hp.ne' (congrFun eq 0)
  obtain ⟨s,hs,u,hu,eq⟩ := unit_meridian_ray hp.le nz
  have pr : 0<s*Real.sqrt (1-u^2) := by simpa only [eq,unitMeridian,Pi.smul_apply,smul_eq_mul,cons_val_zero] using hp
  have h1 : 0<1-u^2 := Real.sqrt_pos.mp (pos_of_mul_pos_right pr hs.le)
  refine ⟨s,hs,u,⟨lt_of_le_of_ne hu.1 (fun z => by rw [←z] at h1; norm_num at h1),
    lt_of_le_of_ne hu.2 (fun z => by rw [z] at h1; norm_num at h1)⟩,?_⟩
  rw [eq,inv_smul_smul₀ hs.ne']

/-- Normalize an arbitrary positive-radius mark to the unit angular
section while retaining its physical spectrum, placement and drift. -/
theorem physical_unit_meridian_normalization {d : V} {G : P → P} {k : ℝ} {p : P}
    (hp : 0<p 0) (m : RealizedMeridianMark d G k p) :
    ∃ s : ℝ,0<s ∧ ∃ u ∈ Ioo (-1:ℝ) 1,s⁻¹ • p=unitMeridian u ∧
      ∃ n : RealizedMeridianMark d (dilationConjugate s G) k (unitMeridian u),
        n.drift=m.drift ∧ placed n.frame.chart=dilationConjugate s (placed m.frame.chart) := by
  obtain ⟨s,hs,u,hu,eq⟩ := positive_meridian_ray hp
  obtain ⟨n,dr,row⟩ := simultaneous_meridian_rescaling m s hs
  refine ⟨s,hs,u,hu,eq,?_⟩
  rw [←eq]; exact ⟨n,dr,row⟩

/-- If the two angular scalar continuations at a normalized mark have
a positive norm floor and unit absolute pole values, their calibrated
scales hold on the original unscaled two-dimensional neighborhood. -/
theorem arbitrary_radius_scalar_calibration {d : V} {G : P → P} {k s u : ℝ} {p : P}
    (hs : 0<s) (hu : u∈Ioo (-1:ℝ) 1) (eq : s⁻¹ • p=unitMeridian u)
    (n : RealizedMeridianMark d (dilationConjugate s G) k (unitMeridian u)) (hk : 0<k)
    (N y : ℝ → ℝ) (ng : N =ᶠ[𝓝 u] meridianNormProfile (dilationConjugate s G))
    (yg : y =ᶠ[𝓝 u] meridianLatitude (dilationConjugate s G))
    (an : AnalyticOnNhd ℝ N (Ioo (-1:ℝ) 1)) (ay : AnalyticOnNhd ℝ y (Ioo (-1:ℝ) 1))
    (bounds : ∃ l M : ℝ,0<l ∧ ∀ t ∈ Ioo (-1:ℝ) 1,l≤N t ∧ |N t|≤M)
    (ct : ContinuousOn y (Icc (-1:ℝ) 1)) (south : |y (-1)|=1) (north : |y 1|=1) :
    ∃ α : ℝ,0<α ∧ ∀ᶠ q in 𝓝 p,G q=![Real.sqrt α*q 0,q 1/(k*α)] := by
  obtain ⟨α,ha,h⟩ := scalar_arc_calibrates_meridian hu hk n N y ng yg an ay bounds ct south north
  rw [←eq] at h
  refine ⟨α,ha,?_⟩
  have sc := unscale_meridian_germ (a:=Real.sqrt α) (b:=1/(k*α)) hs.ne' G p (by simpa [div_eq_mul_inv,mul_comm] using h)
  simpa [div_eq_mul_inv,mul_comm] using sc

end
end Ericksen.Plane
