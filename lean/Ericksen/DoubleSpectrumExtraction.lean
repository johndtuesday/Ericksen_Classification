import Ericksen.DoubleRootForceCoordinate
import Ericksen.AxialFrameReduction

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Both double-spectrum alternatives at an arbitrary marked current
point. If the normal is repeated, the measured simple director gives B.6.
If the normal is simple, the double tangent plane gives B.2 and B.3. -/
theorem extract_double_normal_spectrum {c : Chart} {z : V} (hz : z∈c.target) {j : Fin 2}
    (profile : physicalForceProfileGerm c j z) (stratum : ∀ᶠ y in 𝓝 z,
      (spatialB c y).det=1 ∧ strainDiscriminant (tracePair (spatialB c y) 0) (tracePair (spatialB c y) 1)=0 ∧
      ∃ i,tracePair (spatialB c y) i≠3) :
    regularVariableSpectralPatch (c.rebase (inverseCoord c z) (c.inverseMapsTo z hz)) := by
  let m:=fun y=>repeatedRootReading (tracePair (spatialB c y))
  obtain ⟨sm,reg,n,p,q,sn,law,alt⟩:=double_root_force_coordinate hz profile stratum
  let c':=c.rebase (inverseCoord c z) (c.inverseMapsTo z hz)
  have at0 : placed c' c'.base.coords=z := congrArg Current.coords (c.rightInv z hz)
  change regularVariableSpectralPatch c'
  unfold regularVariableSpectralPatch
  rw [at0]
  rcases alt with repeated|single
  · right
    refine ⟨m,n,p,hz,sm,sn,reg,?_⟩
    filter_upwards [law,repeated] with y h eq
    have tan := repeated_vector_tangent h.2.2.1.symm h.2.2.2.1 ((congrArg (fun T : Mat=>T.mulVec (invariantGradient m y)) h.2.2.2.2.1).symm.trans eq)
    exact ⟨h.1,h.2.1,h.2.2.2.1,tan,h.2.2.2.2.1,h.2.2.2.2.2.1⟩
  left
  let d : Fin 3→ℝ→ℝ:=![fun t=>t⁻¹^2,id,id]
  obtain ⟨P,sp,obs⟩:=double_tangent_projectors sn (law.mono fun _ h=>⟨h.2.2.2.1,h.2.2.2.2.1⟩)
  have sd (i : Fin 3) : ContDiffAt ℝ ∞ (d i) (m z) := by
    fin_cases i
    · exact (contDiffAt_id.inv law.self_of_nhds.1.ne').pow 2
    · exact contDiffAt_id
    · exact contDiffAt_id
  have sep (i : Fin 3) (hi : i≠0) : d i (m z)≠d 0 (m z) := by
    fin_cases i <;> first | contradiction | exact law.self_of_nhds.2.2.1
  have frames : ∀ᶠ y in 𝓝 z,∃ Q : Mat,Q.transpose*Q=1 ∧
      BlockStress.conjugate Q (spatialB c y)=diagonal (fun i=>d i (m y)) ∧ ∀ i,P i y=axialTensor 0 1 (Q i) := by
    filter_upwards [obs] with y ⟨Q,o,h,f⟩
    refine ⟨Q,o,h.trans (congrArg diagonal ?_),f⟩; ext i; fin_cases i <;> rfl
  obtain ⟨patch,ruler⟩:=assemble_simple_physical_spectrum (c:=c) (u:=m) (d:=d) hz sm reg sd sp sep frames
    ((stratum.and (single.and law)).mono fun _ h=>⟨h.1.1,h.2.1,h.2.2.2.2.2.2.2⟩)
  exact ⟨m,d,P,p,q,patch,ruler,Or.inr (Filter.Eventually.of_forall fun _=>rfl)⟩

end
end Ericksen.Variable
