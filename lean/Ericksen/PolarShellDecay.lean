import Ericksen.PolarSpiralAxialPhase
import Ericksen.MarkedUnitSpiralTangent

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- A classified spiral subsequence forces the actual unit-shell connection
to tend to zero on a subsequence of the same original labels. This uses only
strain convergence and field matching, before the finite balance estimates. -/
theorem pole_spiral_phase_decay {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (sc : c.sourceCenter=0) (cd : c.spatial.field q=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : c.material.spin=ω • U.mulVec (basisVector 2))
    (phys : ∀ z,(S z).base=materialShellMark c.sourceCenter U 1 z ∧ materialRealizedGerm d c (S z))
    {e : ℝ} (pole : e=0 ∨ e=Real.pi) (z : ℕ→shellStrip)
    (near : Tendsto (fun n=>(z n).val.1) atTop (𝓝 e)) {h} (spiral : UnitPoleSpiral g h z) :
    ∃ σ : ℕ→ℕ,StrictMono σ ∧ Tendsto (fun n=>poleShellReading g (z (σ n))) atTop (𝓝 0) := by
  obtain ⟨σ,θ,k,a,L,r,T,u,v,F,C,ms,_,ct,wind,_,an,_,_,_,_,conv,ag,_,metrics,_⟩:=spiral
  let mark:=fun n=>(![0,θ n,0]:V)
  let o : V:=![0,a,0]
  let rn:=fun n=>Real.sin (z (σ n)).val.1
  let ht:=fun n=>Real.cos (z (σ n)).val.1
  let Z:=fun n=>poleUnitLabel (z (σ n))
  let A:=fun n=>inverseStrain (placed (g.frame (Z n)).chart) (tubeLogPosition (Z n))
  have move : Tendsto mark atTop (𝓝 o):=by
    apply tendsto_pi_nhds.mpr;intro i;fin_cases i
    · exact tendsto_const_nhds
    · exact ct
    · exact tendsto_const_nhds
  have inside : Tendsto mark atTop (𝓝[closedBall o 1] o):=by rwa [nhdsWithin_eq_nhds.mpr (closedBall_mem_nhds _ zero_lt_one)]
  have cv : TendstoUniformlyOn (fun n=>poleZoomStrain g (rn n) (ht n) (k n)) L atTop (closedBall o 1):=
    conv _ (isCompact_closedBall ..) []
  have lim : Tendsto A atTop (𝓝 (L o)):=by
    have ev:=cv.tendsto_comp (an o trivial).continuousAt.continuousWithinAt inside
    apply ev.congr;intro n
    change inverseStrain (placed (g.frame (poleZoomLabel (rn n) (ht n) (k n) (mark n))).chart) _=_
    rw [show poleZoomLabel (rn n) (ht n) (k n) (mark n)=Z n from pole_zoom_unit_label _ _ _ (wind n)]
  obtain ⟨_,_,_,_,hm⟩:=metrics
  have vol : Matrix.det (L o : Mat)=1:=(hm o).1
  have inverse : ContinuousAt (Inv.inv : Mat→Mat) (L o):=by
    apply continuousAt_matrix_inv;rw [vol,Ring.inverse_eq_inv'];exact continuousAt_inv₀ one_ne_zero
  have invlim : Tendsto (fun n=>(A n)⁻¹) atTop (𝓝 ((L o : Mat)⁻¹)):=inverse.tendsto.comp lim
  let Y:=polarRulerGenerator c.material U
  let b:=Real.cos e
  let V₀ : V:=b • basisVector 2
  have vel : Tendsto (fun n=>Y.field (tubeLogPosition (Z n))) atTop (𝓝 V₀):=
    (pole_unit_velocity_limit c.material U ort det ω spin (sc ▸ c.source_zero) pole z near).comp ms.tendsto_atTop
  have nz : C.E≠0:=by intro eq;have v:=C.volume;rw [eq,mul_zero] at v;norm_num at v
  have ax:=pole_inverse_axial_eigen (L o : Mat) (pow_ne_zero 2 nz) vol (pole_spiral_axial_eigen C L an o F.marked ag o)
  have b2 : b^2=1:=by rcases pole with rfl|rfl <;> simp [b]
  have sq : dot V₀ V₀=1:=by simpa [V₀,dot,basisVector,Fin.sum_univ_three,pow_two] using b2
  have sq' : dot V₀ (Matrix.mulVec ((L o : Mat)⁻¹) V₀)=(C.E^2)⁻¹:=by
    change dot V₀ (Matrix.mulVec _ (b • basisVector 2))=_
    rw [mulVec_smul,ax,smul_comm b]
    change dotProduct V₀ (_ • V₀)=_
    rw [dotProduct_smul,show dotProduct V₀ V₀=1 from sq];simp
  have bnd:=pole_gram_phase_tendsto invlim vel (sq ▸ one_ne_zero) (sq' ▸ inv_ne_zero (pow_ne_zero 2 nz))
  rw [show poleGramPhase (L o : Mat)⁻¹ V₀=0 from pole_gram_phase_axial _ _ _ ax] at bnd
  have form : Tendsto (fun n=>poleDevelopedCartesian g (Z n)) atTop (𝓝 0):=
    bnd.congr (fun n=>(pole_developed_gram_phase g sc cd ort det spin phys (Z n)).symm)
  have length : Continuous polePlaneAmplitude:=by unfold polePlaneAmplitude;fun_prop
  refine ⟨σ,ms,?_⟩
  simpa only [poleShellReading,show polePlaneAmplitude 0=0 by simp [polePlaneAmplitude]] using length.continuousAt.tendsto.comp form

/-- Uniform smallness at one pole, stated directly for the physical supremum
over all lifted labels with positive cylindrical radius at most s. -/
def PoleShellDecay {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S) (e : ℝ) : Prop :=
  ∀ η : ℝ,0<η → ∃ s>0,∀ t∈Ioc (0:ℝ) s,poleEnvelope (@poleSideRadius e) (@poleSideReading _ _ _ _ _ _ g e) t≤η

/-- Subsequence decay for every sequence approaching the pole gives a
uniform vanishing envelope across the entire unbounded angular cover. -/
theorem pole_uniform_shell_decay {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (e : ℝ) (pole : e=0 ∨ e=Real.pi)
    (decays : ∀ z : ℕ→shellStrip,Tendsto (fun n=>(z n).val.1) atTop (𝓝 e) →
      ∃ σ : ℕ→ℕ,StrictMono σ ∧ Tendsto (fun n=>poleShellReading g (z (σ n))) atTop (𝓝 0)) :
    PoleShellDecay g e := by
  intro η pe
  have cap : ∃ s>0,∀ w : poleSide e,poleSideRadius w≤s → poleSideReading g w≤η:=by
    by_contra! bad
    choose z small large using fun n=>bad (poleDyadic n) (pow_pos (by norm_num : 0<(1/2:ℝ)) n)
    have rad : Tendsto (fun n=>poleSideRadius (z n)) atTop (𝓝 0):=squeeze_zero
      (fun n=>(Real.sin_pos_of_pos_of_lt_pi (z n).val.property.1.1 (z n).val.property.1.2).le) small
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num))
    obtain ⟨σ,_,lim⟩:=decays (fun n=>(z n).val) (pole_side_toward pole z rad)
    obtain ⟨n,h⟩:=(lim.eventually (Iio_mem_nhds pe)).exists
    exact (not_lt_of_ge (large (σ n)).le) h
  obtain ⟨s,ps,allz⟩:=cap
  refine ⟨s,ps,fun t ht=>csSup_le ⟨0,mem_insert ..⟩ ?_⟩
  rintro a (rfl|⟨z,hz,rfl⟩)
  · exact pe.le
  · exact allz z (hz.2.trans ht.2)

end
end Ericksen.Plane.Dilation
