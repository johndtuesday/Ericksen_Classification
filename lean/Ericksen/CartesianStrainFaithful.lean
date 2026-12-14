import Ericksen.MaterialStateJetRecovery

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- The fixed material Cartesian strain jet of the normalized twenty-slot state. -/
def readCartesianState (d : V) (G : ℝ) (x : AugmentedIndex → ℝ) : StrainThree :=
  cartesianStrainJet d (materialInitial G x)

/-- The actual reading extends analytically to the ambient state coordinates. -/
theorem read_cartesian_analytic (d : V) (G : ℝ) (x : AugmentedIndex → ℝ) :
    AnalyticAt ℝ (readCartesianState d G) x :=
  (cartesian_strain_analytic _ _).comp (material_initial_analytic _ _)

/-- On every actual normalized mark, a strictly positive sign choice
recovers all twenty state coordinates from the Cartesian third jet. -/
theorem cartesian_mark_recovery {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) (v : RulerColumns)
    (hemi : ∀ i,0<dotProduct ((directionMatrix G x).transpose i) (v i)) :
    decodeCartesianState d G v (readCartesianState d G x)=x := by
  funext n; cases n with
  | inr i =>
    change Real.sqrt G * recoverColumn d (fixedStrain d (materialInitial G x)) i (v i) 1=_
    rw [fixed_strain_initial]; exact recovered_velocity pos inj mem i (v i) (hemi i)
  | inl n =>
    obtain ⟨f,s,t,r,hr,ss,_,hg,_,pure,_,push,rad,_,_,rfl⟩ := mem
    subst G
    let D := physicalDirections f s r
    let M := inMaterialRuler D ∘ radiusRulers f r
    have mark : M 0=materialInitial (dot s.spin s.spin) (normMark f t r) := physical_material_initial f s t hr pos inj push
    have ort := physical_directions_gram f s hr ss pure pos inj rad
    have eq := recover_seventeen inj (actual_director_law f hr pos inj D ort) (dot s.spin s.spin) v
      (by change ∀ i,0<dotProduct ((M 0).2 i) (v i); rw [mark]; exact hemi) n
    change decodeCartesianState _ _ _ (cartesianStrainJet d (M 0)) _=(M 0).1 n at eq
    rw [mark] at eq; exact eq

/-- The same three marked sign anchors give an analytic left inverse on a
neighborhood within the actual fixed-data set, including at singular marks. -/
theorem cartesian_recovery_germ {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {p} (mem : p∈actualLocus d G H k l) :
    let v := (directionMatrix G p).transpose
    AnalyticAt ℝ (decodeCartesianState d G v) (readCartesianState d G p) ∧
      decodeCartesianState d G v ∘ readCartesianState d G =ᶠ[𝓝[actualLocus d G H k l] p] id := by
  intro v
  constructor
  · apply cartesian_decoder_analytic; intro i
    change 0<dotProduct (v i) ((ScrewExterior.principalProjector d (fixedStrain d (materialInitial G p)) i).mulVec (v i))
    rw [fixed_strain_initial,(local_spectral_sign pos inj mem i).1]; norm_num
  · have signs : ∀ᶠ x in 𝓝 p,∀ i,0<dotProduct ((directionMatrix G x).transpose i) (v i) :=
      Filter.eventually_all.mpr fun i => (local_spectral_sign pos inj mem i).2
    filter_upwards [self_mem_nhdsWithin,signs.filter_mono nhdsWithin_le_nhds] with x hx h
    exact cartesian_mark_recovery pos inj hx v h

/-- At an actual physical mark, differentiating the third-jet decoder recovers
each vector of the full analytic-ideal tangent, including nonintegrable directions. -/
theorem cartesian_tangent_left_inverse {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {p} (mem : p∈actualLocus d G H k l) {u} (hu : u∈idealTangent (actualLocus d G H k l) p) :
    fderiv ℝ (decodeCartesianState d G (directionMatrix G p).transpose) (readCartesianState d G p)
      (fderiv ℝ (readCartesianState d G) p u)=u := by
  have h := cartesian_recovery_germ pos inj mem
  exact recovery_differential hu _ _ (read_cartesian_analytic _ _ _) h.1 h.2

/-- The third-order Cartesian relative-strain differential separates the whole
ideal tangent at a physical mark for fixed positive simple spectrum, spins and slopes. -/
theorem cartesian_tangent_injective {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {p} (mem : p∈actualLocus d G H k l) :
    Set.InjOn (fderiv ℝ (readCartesianState d G) p) (idealTangent (actualLocus d G H k l) p : Set _) := by
  have h := cartesian_recovery_germ pos inj mem
  exact reconstruction_injective _ _ (read_cartesian_analytic _ _ _) h.1 h.2

end
end Ericksen.Plane.CylinderModes
