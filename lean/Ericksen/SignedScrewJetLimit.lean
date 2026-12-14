import Ericksen.PitchedPhysicalJetWords

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility
local notation "E₂₂" => (AugmentedIndex ⊕ Fin 2 → ℝ)

/-- On a positive anchor hemisphere the pitched decoder is continuous
jointly in the normalized pitch and the based third jet, including at zero pitch. -/
theorem screw_core_decoder_continuous (d : V) (G : ℝ) (v : RulerColumns) (p : ℝ) (J : StrainThree)
    (ok : anchorPositive d v J.1.1.1) :
    ContinuousAt (fun a : ℝ×StrainThree=>decodeScrewCore d G v a.1 a.2) (p,J) := by
  have old := (cartesian_decoder_analytic d G v J ok).continuousAt.comp
    (continuous_snd.continuousAt (x:=(p,J)))
  apply continuousAt_pi.mpr
  intro i
  cases i with
  | inl i => exact (continuous_apply (.inl i)).continuousAt.comp old
  | inr i =>
    have cov : ContinuousAt (fun a : ℝ×StrainThree=>a.2.1.1.1) (p,J) := by fun_prop
    have col := (recover_column_analytic d i (v i) J.1.1.1 (ok i)).continuousAt.tendsto.comp cov.tendsto
    have cls : ContinuousAt (fun a : ℝ×StrainThree=>recoverColumn d a.2.1.1.1 i (v i)) (p,J) := col
    exact ((continuous_apply (.inr i)).continuousAt.comp old).add (continuousAt_fst.mul ((continuous_apply 2).continuousAt.comp cls))

/-- On the constructed material band, a hemisphere reading of its third
jet and its measured pitch recover the actual twenty core entries pointwise. -/
theorem based_core_from_cartesian_jet {d : V} {f : BasedFrame d} {s t : Generator 0} {c : V}
    {m : PhysicalMeridian s c f.chart.base.coords} {z : ℝ → ℝ → E₂₂} (band : basedScrewBand f s t m z)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (ss : s.spin≠0) (axis : s.rotation (s.field c)=0)
    {r : ℝ} (pr : 0<r) (j : ℝ) (v : RulerColumns) :
    let G := dot s.spin s.spin
    let x := z j r
    (∀ i,0<dotProduct ((screwDirectorReading G 1 x).transpose i) (v i)) →
    decodeScrewCore d G v (screwSignedPitch s/r) (screwCartesianJet d G 1 x)=fun i=>x (.inl i) := by
  intro G x hemi
  obtain ⟨h,pt,motion,_,_,eq⟩ := band.2 (![r,j]:P) pr
  have val : x=screwStateMark h s t r := eq.self_of_nhds.trans (measured_screw_germ_mark h s t _)
  have rad : orbitRadiusSq s c h.chart.base.coords=r^2 := pt ▸ (m.coordinate_readings pr j).2
  have rec := screw_cartesian_core_recovery h pos inj s t ss motion axis pr rad v
  rw [physical_material_orientation h pos inj pr] at rec
  exact val ▸ rec (val ▸ hemi)

/-- A single common signed third-jet limit on the based material band
gives uniform convergence of its entire twenty-entry core and both pitches.
Membership of the decoded limit in the actual locus is a separate conclusion
to establish when applying the cylinder theorem. -/
theorem based_state_limit_from_signed_jet {d : V} {f : BasedFrame d} {s t : Generator 0} {c : V}
    {m : PhysicalMeridian s c f.chart.base.coords} {z : ℝ → ℝ → E₂₂} (band : basedScrewBand f s t m z)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (ss : s.spin≠0) (axis : s.rotation (s.field c)=0)
    (v : RulerColumns) (J : StrainThree) (ok : anchorPositive d v J.1.1.1)
    (hemi : ∀ᶠ r in atTop,∀ j i,0<dotProduct ((screwDirectorReading (dot s.spin s.spin) 1 (z j r)).transpose i) (v i))
    (jets : uniformRadialLimit univ (fun j r=>screwCartesianJet d (dot s.spin s.spin) 1 (z j r)) J) :
    uniformRadialLimit univ z (Sum.elim (decodeScrewCore d (dot s.spin s.spin) v 0 J) (fun _=>0)) := by
  let G := dot s.spin s.spin
  have pitch : Tendsto (fun r : ℝ=>screwSignedPitch s/r) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜:=ℝ)) (a:=screwSignedPitch s)
  apply (based_limit_iff_core_entries band _).mpr
  intro i W hW
  have ct := (continuous_apply i).continuousAt.comp (screw_core_decoder_continuous d G v 0 J ok)
  have pre := ct.preimage_mem_nhds hW
  rw [nhds_prod_eq] at pre
  obtain ⟨U,hU,V',hV,sub⟩ := Filter.mem_prod_iff.mp pre
  filter_upwards [pitch.eventually_mem hU,jets V' hV,hemi,eventually_gt_atTop (0:ℝ)] with r h₁ h₂ sign pr
  intro j hj
  have val := sub (Set.mk_mem_prod h₁ (h₂ j hj))
  change decodeScrewCore d G v (screwSignedPitch s/r) (screwCartesianJet d G 1 (z j r)) i∈W at val
  rw [based_core_from_cartesian_jet band pos inj ss axis pr j v (sign j)] at val
  exact val

end
end Ericksen.Plane.CylinderModes
