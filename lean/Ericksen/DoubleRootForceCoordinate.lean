import Ericksen.MeasuredDoubleDirector

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The repeated principal value is itself a regular coordinate on the
variable double-spectrum stratum. The two physical forces reparametrize
in that coordinate and its gradient lies either in the repeated plane
throughout the germ or in the simple line throughout the germ. -/
theorem double_root_force_coordinate {c : Chart} {z : V} (hz : z∈c.target) {j : Fin 2}
    (profile : physicalForceProfileGerm c j z) (stratum : ∀ᶠ y in 𝓝 z,
      (spatialB c y).det=1 ∧ strainDiscriminant (tracePair (spatialB c y) 0) (tracePair (spatialB c y) 1)=0 ∧
      ∃ i,tracePair (spatialB c y) i≠3) :
    let m:=fun y=>repeatedRootReading (tracePair (spatialB c y))
    ContDiffAt ℝ ∞ m z ∧ invariantGradient m z≠0 ∧
    ∃ (n : V→V) (p q : ℝ→ℝ),ContDiffAt ℝ ∞ n z ∧
      (∀ᶠ y in 𝓝 z,0<m y ∧ m y≠1 ∧ m y≠(m y)⁻¹^2 ∧ dot (n y) (n y)=1 ∧
        spatialB c y=axialTensor (m y) ((m y)⁻¹^2-m y) (n y) ∧
        divergence (spatialB c) y=p (m y) • invariantGradient m y ∧
        divergence (fun x=>(spatialB c x).adjugate) y=q (m y) • invariantGradient m y) ∧
      ((∀ᶠ y in 𝓝 z,(spatialB c y).mulVec (invariantGradient m y)=m y • invariantGradient m y) ∨
       (∀ᶠ y in 𝓝 z,(spatialB c y).mulVec (invariantGradient m y)=(m y)⁻¹^2 • invariantGradient m y)) := by
  intro m
  let u:=fun y=>tracePair (spatialB c y) j
  let J:=doubleInvariantReading j
  obtain ⟨reg,_,D,f,g,_,sd,_,_,_,law⟩:=profile
  change ContDiffAt ℝ ∞ D (u z) at sd
  have data := (Filter.Eventually.and (p:=fun y=>y∈c.target) (c.openTarget.mem_nhds hz) stratum).mono
    fun y h=>physical_double_root_readings h.1 h.2.1 h.2.2.1 h.2.2.2
  have sm : ContDiffAt ℝ ∞ m z := double_root_germ_smooth (tracePair_smooth c z hz) data.self_of_nhds.2.2.2.1
  have su : ContDiffAt ℝ ∞ u z := (contDiffAt_pi.mp (tracePair_smooth c z hz)) j
  have pos : 0<m z := data.self_of_nhds.1
  have se : ContDiffAt ℝ ∞ (fun y=>(m y)⁻¹^2) z := (sm.inv pos.ne').pow 2
  have uj : ∀ᶠ y in 𝓝 z,u y=J (m y) := data.mono fun _ h=>h.2.2.2.2.1 j
  have grad := gradient_of_profile_germ sm (double_invariant_smooth j pos.ne') uj
  have gu : ContinuousAt (invariantGradient u) z := (contDiffAt_pi.mpr (fun i=>pd_smooth su i)).continuousAt
  have scale : ∀ᶠ y in 𝓝 z, deriv J (m y)≠0 := (grad.and (gu.eventually_ne reg)).mono
    fun _ h he=>h.2 (by rw [h.1,he,zero_smul])
  have nm : invariantGradient m z≠0 := fun zero=>reg (by rw [grad.self_of_nhds,zero,smul_zero])
  obtain ⟨n,sn,unit⟩:=measured_double_director hz sm pos data.self_of_nhds.2.2.1 (data.mono fun _ h=>h.2.2.2.2.2)
  let p:=fun t=>f (J t)*deriv J t
  let q:=fun t=>g (J t)*deriv J t
  refine ⟨sm,nm,n,p,q,sn,?_,?_⟩
  · filter_upwards [data,unit,law,grad,uj] with y d n' h gr eq
    refine ⟨d.1,d.2.1,d.2.2.1,n'.1,n'.2,?_,?_⟩
    · rw [h.2.2.1,gr,smul_smul]
      exact congrArg (fun a : ℝ => (a * deriv J (m y)) • invariantGradient m y) (congrArg f eq)
    · rw [h.2.2.2,gr,smul_smul]
      exact congrArg (fun a : ℝ => (a * deriv J (m y)) • invariantGradient m y) (congrArg g eq)
  have cases' : ∀ᶠ y in 𝓝 z, D (u y)=m y ∨ D (u y)=(m y)⁻¹^2 := by
    filter_upwards [data,law,gu.eventually_ne reg] with y obs h ny
    obtain ⟨Q,ort,diag⟩:=obs.2.2.2.2.2
    obtain ⟨i,e⟩:=eigenvalue_in_principal_frame ort diag ny h.2.1
    fin_cases i <;> first | exact Or.inl e.symm | exact Or.inr e.symm
  have eig : ∀ᶠ y in 𝓝 z, (spatialB c y).mulVec (invariantGradient m y)=D (u y) • invariantGradient m y := by
    filter_upwards [law,grad,scale] with y h gr ne
    have e:=h.2.1
    change (spatialB c y).mulVec (invariantGradient u y)=D (u y) • invariantGradient u y at e
    rw [gr,mulVec_smul,smul_comm (D (u y))] at e
    ext i;exact mul_left_cancel₀ ne (congrFun e i)
  rcases separated_normal_choice (sd.continuousAt.comp su.continuousAt) sm.continuousAt se.continuousAt
    data.self_of_nhds.2.2.1 cases' with re|si
  · exact Or.inl ((eig.and re).mono fun _ h=>h.2 ▸ h.1)
  · exact Or.inr ((eig.and si).mono fun _ h=>h.2 ▸ h.1)

end
end Ericksen.Variable
