import Ericksen.PressureSpeedFlux

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Compatibility Matrix

/-- A germwise equality of two linear readings of a differentiable amplitude
also identifies their evaluations on its axial derivative. -/
theorem pressure_linear_reading_rate {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {v : ℝ → D} {w : ℝ} (dv : DifferentiableAt ℝ v w) (L M : D →L[ℝ] ℝ)
    (eq : ∀ᶠ t in 𝓝 w,L (v t)=M (v t)) : L (deriv v w)=M (deriv v w) :=
  (L.hasFDerivAt.comp_hasDerivAt w dv.hasDerivAt).unique
    ((M.hasFDerivAt.comp_hasDerivAt w dv.hasDerivAt).congr_of_eventuallyEq eq)

/-- The single normalized squared-speed divergence identity supplies volume,
Schur, trace and both longitudinal laws under exactly the archived measured
meridian hypotheses. The axial rates are derivatives of the measured readings. -/
theorem measured_pressure_from_divergence (law : ActualMeridianSpeedDivergence) : InwardMeasuredPressureJets := by
  intro d pos inj G H k l α β δ p o slope block mix zf z j r₀ pr seed lim rad ax C A U v η au um tan ep av rep
  let F := chartParam C ∘ U
  let T := inwardModePair C β δ p
  let E := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp T
  let b := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp T
  let I := Ioo (-η) η
  have all := inward_seed_realization pos inj pr seed rad ax
  have mem := (actual_locus_closed pos inj G H k l).mem_of_tendsto lim
    (show ∀ᶠ r in 𝓝[>] (0:ℝ),z j r∈actualLocus d G H k l by
      filter_upwards [self_mem_nhdsWithin] with r hr; exact all r hr j)
  have rf := actual_axial_zero_radial pos inj mem slope zf
  have diag (i : Fin 3) : 0<mixedStrainBlock (α+β*p^2) β (β*p) δ i i :=
    block ▸ physical_strain_diagonal_pos pos inj mem i
  have pb : 0<β := diag 1; have pd : 0<δ := diag 2
  have am : AnalyticAt ℝ F 0 := (chart_param_jet C).1.comp_of_eq au um
  have fm : F 0=o := by change chartParam C (U 0)=o; rw [um]; exact tangent_chart_origin C
  have s : CapturedPressureStrip d G H k l o F v I := measured_pressure_strip isOpen_Ioo am fm av all rad ax rep
  have gram := measured_pressure_gram_jet pos inj mem block mix rf zf C au um tan s
  let L := fderiv ℝ ((pressureSpeedFlux d G 2) ∘ F) 0
  have reading (t : ℝ) (ht : t∈I) : L (v t)=(-2*β^2*δ)*E (v t) := by
    obtain ⟨X,Y,S,Z,g⟩ := gram (v t)
    obtain ⟨_,flux⟩ := (pressure_speed_flux_jets s ht g).2
    obtain ⟨_,canonical⟩ := pressure_ray_jet s (v t) (pressure_speed_flux_analytic d G 2 o)
    have eq := (pressure_jet_unique canonical flux (Eventually.of_forall fun _ => rfl)).2.1
    change L (v t)=2*β*(β*p*(β*b (v t))-β*(δ*E (v t)+p*β*b (v t))) at eq
    linear_combination eq
  intro _ _ _ t ht
  let u := v t; let u' := deriv v t
  have dv := (av t ht).differentiableAt
  have rate : L u'=(-2*β^2*δ)*E u' := pressure_linear_reading_rate dv L ((-2*β^2*δ) • E)
    (by filter_upwards [isOpen_Ioo.mem_nhds ht] with q hq; exact reading q hq)
  obtain ⟨X,Y,S,Z,g⟩ := gram u
  obtain ⟨_,_,_,_,g'⟩ := gram u'
  obtain ⟨poly,tr⟩ := pressure_pencil_constraints g (fun μ => ⟨_,pressure_fixed_pencil pos inj s ht μ⟩)
  have orbit := pressure_orbit_eikonal pos inj s ht pb g
  change β*Z+4*δ*Y-(β*b u)^2=0 at orbit
  obtain ⟨forward,back⟩ := pressure_both_stress_slopes pos inj s ht g g'
  have coeff := pressure_divergence_coefficient law pos inj s ht g
  change 4*(6*β*δ*Y+2*β^2*Z-2*β*(β*b u)^2)+L u'=0 at coeff
  have height : β*E u'+4*Y=0 := by
    apply (mul_eq_zero.mp (show (2*β*δ)*(β*E u'+4*Y)=0 by linear_combination -coeff+8*β*orbit+rate)).resolve_left (by positivity)
  have e' : deriv (fun q => (T (v q)).1) t=E u' := (E.hasFDerivAt.comp_hasDerivAt t dv.hasDerivAt).deriv
  have b' : deriv (fun q => (T (v q)).2) t=b u' := (b.hasFDerivAt.comp_hasDerivAt t dv.hasDerivAt).deriv
  change ∃ K J,InwardPressureJet (α/δ) (β/δ) p (E u) (b u) K J (deriv (fun q => (T (v q)).1) t) (deriv (fun q => (T (v q)).2) t)
  rw [e',b']
  exact pressure_from_height_balance pb.ne' pd.ne' poly tr orbit forward back height

end
end Ericksen.Plane.CylinderModes
