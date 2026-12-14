import Ericksen.ConvergentScrewBandRigidity

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility

/-- An all-height limit of a finite tuple is equivalent to the individual
uniform limits. A single radius works for every entry and every axial label. -/
theorem uniform_band_limit_iff_entries {ι : Type*} [Fintype ι] {z : ℝ → ℝ → ι → ℝ} {o : ι → ℝ} :
    uniformRadialLimit univ z o ↔ ∀ i,uniformRadialLimit univ (fun j r=>z j r i) (o i) := by
  constructor
  · intro lim i W hw
    exact lim _ ((continuous_apply i).continuousAt.preimage_mem_nhds hw)
  · intro each W hw
    obtain ⟨ε,pe,sub⟩ := Metric.mem_nhds_iff.mp hw
    have good := Filter.eventually_all.mpr (fun i=>each i _ (Metric.ball_mem_nhds (o i) pe))
    filter_upwards [good] with r hr
    intro j hj
    exact sub ((dist_pi_lt_iff pe).mpr fun i=>hr i j hj)

/-- For a based physical screw band the two pitch entries already converge
uniformly to zero. All remaining convergence tests concern the twenty core slots. -/
theorem based_limit_iff_core_entries {d : V} {f : BasedFrame d} {s t : Generator 0} {c : V}
    {m : PhysicalMeridian s c f.chart.base.coords} {z} (band : basedScrewBand f s t m z)
    (v : AugmentedIndex → ℝ) :
    uniformRadialLimit univ z (Sum.elim v (fun _=>0)) ↔
    ∀ i,uniformRadialLimit univ (fun j r=>z j r (.inl i)) (v i) := by
  rw [uniform_band_limit_iff_entries]
  constructor
  · exact fun lim i=>lim (.inl i)
  · intro core i
    cases i with
    | inl i => exact core i
    | inr i =>
      intro W hW
      have tend : Tendsto (fun r : ℝ=>screwPitchPair s t i/r) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜:=ℝ)) (a:=screwPitchPair s t i)
      filter_upwards [tend.eventually_mem hW,eventually_gt_atTop (0:ℝ)] with r hr pr
      intro j _
      rwa [based_screw_band_pitches band pr j i]

/-- An actual screw mark at zero normalized pitches projects to an
actual pure-rotation mark with the same radii, slopes and both spin magnitudes. -/
theorem zero_pitch_actual_core {d : V} {G H k l : ℝ} {v : AugmentedIndex → ℝ}
    (mem : Sum.elim v (fun _ : Fin 2=>0)∈screwLocus d G H k l) :
    v∈actualLocus d G H k l := by
  obtain ⟨f,s,t,c,r,pr,ss,ts,sg,tg,axis,rad,motion,fs,bs,eq⟩ := mem
  have p (i : Fin 2) : screwPitchPair s t i=0 := by
    have e := congrFun eq (.inr i)
    exact (div_eq_zero_iff.mp (show screwPitchPair s t i/r=0 from e.symm)).resolve_right pr.ne'
  have pure (a : Generator 0) (z : screwSignedPitch a=0) (nz : a.spin≠0) : dot a.spin a.translation=0 := by
    have nonzero : dot a.spin a.spin≠0 := fun h=>nz (dotProduct_self_eq_zero.mp h)
    exact (div_eq_zero_iff.mp z).resolve_right (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne
      (Finset.sum_nonneg fun _ _=>mul_self_nonneg _) (Ne.symm nonzero)))
  have ps := pure s (p 0) ss
  have pt := pure t (p 1) ts
  refine ⟨f,s,t,r,pr,ss,ts,sg,tg,ps,pt,motion,?_,fs,bs,?_⟩
  · have id := axis_speed_profile s ss axis f.chart.base.coords
    rw [rad] at id
    unfold pitchSquare at id
    simpa [ps,sg,mul_comm] using id
  · exact funext fun i=>congrFun eq (.inl i)

/-- The zero-pitch slice of the enlarged actual locus is exactly the
original actual pure-rotation locus, with the same fixed data. -/
theorem actual_zero_pitch_iff {d : V} {G H k l : ℝ} (v : AugmentedIndex → ℝ) :
    Sum.elim v (fun _ : Fin 2=>0)∈screwLocus d G H k l ↔ v∈actualLocus d G H k l := by
  refine ⟨zero_pitch_actual_core,?_⟩
  rintro ⟨f,s,t,r,pr,ss,ts,sg,tg,ps,pt,motion,rad,fs,bs,eq⟩
  obtain ⟨c,axis,_,profile⟩ := angular_speed_profile s ss
  have Gne : G≠0 := sg ▸ fun h=>ss (dotProduct_self_eq_zero.mp h)
  have atMark := profile f.chart.base.coords
  rw [rad,sg] at atMark
  have radius : orbitRadiusSq s c f.chart.base.coords=r^2 := by
    simpa [pitchSquare,ps,mul_comm,Gne] using atMark.symm
  refine ⟨f,s,t,c,r,pr,ss,ts,sg,tg,axis,radius,motion,fs,bs,?_⟩
  funext i; cases i with
  | inl i => exact congrFun eq i
  | inr i => fin_cases i <;> simp [screwStateMark,screwPitchPair,screwSignedPitch,ps,pt]

end
end Ericksen.Plane.CylinderModes
