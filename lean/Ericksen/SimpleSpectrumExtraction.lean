import Ericksen.VariableLagrangeProjectors
import Ericksen.TangentialRootProfiles
import Ericksen.SimplePhysicalSpectralAssembly

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Injectivity of a finite list of continuous real profile readings is
stable on a neighborhood of any simple-spectrum mark. -/
theorem spectral_gaps_persist {d : ℝ→V} {u : V→ℝ} {z : V} (cu : ContinuousAt u z)
    (cd : ∀ i,ContinuousAt (fun t=>d t i) (u z)) (inj : Function.Injective (d (u z))) :
    ∀ᶠ y in 𝓝 z, Function.Injective (d (u y)) := by
  have each (i k : Fin 3) : ∀ᶠ y in 𝓝 z, d (u y) i = d (u y) k → i=k := by
    by_cases h : i=k
    · exact Filter.Eventually.of_forall fun _ _=>h
    have nz := (((cd i).sub (cd k)).comp cu).eventually_ne (sub_ne_zero.mpr (inj.ne h))
    exact nz.mono fun _ e eq=>False.elim (e (sub_eq_zero.mpr eq))
  exact (Filter.eventually_all.mpr fun i=>Filter.eventually_all.mpr (each i)).mono fun _ e _ _=>e _ _

/-- On the simple-spectrum stratum the original regular six-test data
give both of the physical spectral hypotheses of Appendix B at the chosen
current point. No smooth eigenvectors or projector forces are assumed. -/
theorem extract_distinct_normal_spectrum {c : Chart} {z : V} (hz : z∈c.target) {j : Fin 2}
    (profile : physicalForceProfileGerm c j z) (vol : ∀ᶠ y in 𝓝 z,(spatialB c y).det=1)
    (disc : strainDiscriminant (tracePair (spatialB c z) 0) (tracePair (spatialB c z) 1)≠0) :
    let u:=fun y=>tracePair (spatialB c y) j
    ∃ (d : Fin 3→ℝ→ℝ) (P : Fin 3→V→Mat) (p q : ℝ→ℝ),
      simpleNormalSpectralBalance u d P p q z ∧ spectralInverseRuler c u d P z ∧
      ∀ᶠ y in 𝓝 z,Function.Injective (fun i=>d i (u y)) := by
  intro u
  obtain ⟨reg,H,D,p,q,sh,sd,_,_,_,law⟩:=profile
  have su : ContDiffAt ℝ ∞ u z := (contDiffAt_pi.mp (tracePair_smooth c z hz)) j
  let d:=normalFirstSpectrum (H 0) D
  obtain ⟨frames,h⟩:=normal_first_spectral_data hz su (sh 0) sd reg (vol.and (law.mono fun _ e=>⟨e.1 0,e.2.1⟩))
  obtain ⟨smooth,inj⟩:=h disc
  have simple:=spectral_gaps_persist su.continuousAt (fun i=>(smooth i).continuousAt) inj
  let P:=fun i y=>Spectrum.projector c (d (u y)) i y
  have obs:= (frames.and simple).mono fun y ⟨⟨Q,o,h⟩,ni⟩ =>
    show ∃ Q : Mat,Q.transpose*Q=1 ∧ BlockStress.conjugate Q (spatialB c y)=diagonal (d (u y)) ∧
      ∀ i,P i y=axialTensor 0 1 (Q i) from ⟨Q,o,h,fun i=>variable_projector_measured ni o h i⟩
  obtain ⟨patch,metric⟩ := assemble_simple_physical_spectrum (d:=fun i t=>d t i) hz su reg smooth
    (variable_projector_entries hz su d smooth inj) (fun _ hi=>inj.ne hi) obs (vol.and (law.mono fun _ e=>e.2))
  exact ⟨_,P,p,q,patch,metric,simple⟩

end
end Ericksen.Variable
