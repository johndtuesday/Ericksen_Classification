import Ericksen.ClockLeafSpacing
import Ericksen.PairedDoubleLeaves
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase
  Ericksen.Plane Ericksen.Plane.CylinderModes Ericksen.OneTwist
open scoped ContDiff
noncomputable section

/-- A based normal chart onto an open physical neighborhood for a double
stretch. The director represents the measured simple-line projector, its
pressure balances, the two leaf axes are repeated eigenvectors, and all
three normal-spacing equations hold for the same chart and lapse. -/
def doubleSpacingGerm (A : V→Mat) (m s : ℝ) (x : V) : Prop :=
  ∃ (n : V→V) (p u L : V→ℝ) (e : PartialHomeomorph V V),
    ContDiffAt ℝ 3 n x ∧ pressureBalances (fun y=>simpleLineProjector m s (A y)) p x ∧
    (∀ᶠ y in 𝓝 x,simpleLineProjector m s (A y)=vecMulVec (n y) (n y)) ∧
    ContDiffAt ℝ 4 u x ∧ e 0=x ∧ (0:V)∈e.source ∧ x∈e.target ∧
    ContDiffAt ℝ 3 e 0 ∧ ContDiffAt ℝ 3 e.symm x ∧ ContDiffAt ℝ 3 L 0 ∧
    normalChart e (n ∘ e) L 0 ∧ ∀ᶠ y in 𝓝 (0:V),Function.Injective (fderiv ℝ e y) ∧
      u (e y)=u x+y 0 ∧ p (e y)+Real.log (L y)=0 ∧
      (∀ i : Fin 3,i≠0 → (A (e y)).mulVec (pd i e y)=m • pd i e y) ∧
      clockSpacingAt e (n ∘ e) L y

/-- A flat uniaxial development with distinct positive squared lengths
and the measured projector pressure supplies a normal spacing germ. -/
theorem double_spacing_from_development {A : V→Mat} {D : V→V} {z : V} {m s a b : ℝ} {p : V→ℝ}
    (ds : m≠s) (pa : 0<a) (pb : 0<b) (ab : a≠b) (reg : ContDiffAt ℝ 3 D z)
    (sm : ∀ i j,ContDiffAt ℝ 3 (fun y=>A y i j) z)
    (spec : ∀ᶠ y in 𝓝 z,∃ U : Mat,U.transpose*U=1 ∧ A y=BlockStress.conjugate U (diagonal ![m,m,s]))
    (metric : ∀ᶠ y in 𝓝 z,pullMetric D y=a • (1:Mat)+(b-a) • simpleLineProjector m s (A y))
    (bal : pressureBalances (fun y=>simpleLineProjector m s (A y)) p z) : doubleSpacingGerm A m s z := by
  obtain ⟨n,sn,line⟩:=double_spectrum_director ds sm spec
  have bn:=pressure_of_stress_germ (line.mono fun _ h=>h.2.symm) bal
  have met:=(metric.and line).mono fun y ⟨g,h⟩=>g.trans (by rw [h.2])
  obtain ⟨pos,distinct,sf,scaled⟩:=normalize_double_gram pa pb ab reg met
  obtain ⟨u,X,L,base,su,sx,sl,chart,laws⟩:=clock_leaf_spacing pos distinct sn sf ((line.mono fun _ h=>h.1).and scaled) bn
  obtain ⟨e,eq,src,tgt,inv⟩:=clock_chart_inverse sx laws.self_of_nhds.1
  have lim : Tendsto X (𝓝 0) (𝓝 z) := by simpa only [base] using sx.continuousAt.tendsto
  refine ⟨n,p,u,L,e,sn,bal,line.mono (fun _ h=>h.2),su,?_,src,base ▸ tgt,?_,base ▸ inv,sl,?_,?_⟩
  · change (e : V→V) 0=z;rw [eq,base]
  · rwa [eq]
  · rwa [eq]
  · rw [eq]
    filter_upwards [laws,chart,lim.eventually line] with y h c l
    refine ⟨h.1,h.2.1,h.2.2.1,?_,h.2.2.2⟩
    intro i hi
    apply (projector_kernel_iff m s ds _ _).mp
    rw [l.2,line_dyad_action,show dot (n (X y)) (pd i X y)=0 from c.2.2.2 i hi,zero_smul]

/-- Normal spacing on the original spatial chart, from the positive double
spectrum and universal incompressible equilibrium. -/
theorem physical_current_double_spacing (c : Chart) (inc : incompressible c) {m s : ℝ}
    (pm : 0<m) (ps : 0<s) (ds : m≠s)
    (spec : ∀ᶠ y in 𝓝 (placed c c.base.coords),∃ U : Mat,U.transpose*U=1 ∧
      spatialB c y=BlockStress.conjugate U (diagonal ![m,m,s])) :
    doubleSpacingGerm (spatialB c) m s (placed c c.base.coords) := by
  have hy:=c.mapsTo _ c.hasBase
  have reg : ContDiffAt ℝ ∞ (inverseCoord c) (placed c c.base.coords):=c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)
  have met:=inverse_gram_strain_germ c inc.1
  obtain ⟨p,pb⟩:=(paired_simple_line_pressures c inc m s).1
  apply double_spacing_from_development ds (mul_pos pm ps) (sq_pos_of_pos pm) _ (reg.of_le (by decide))
    (current_strain_regular c hy) spec _ pb
  · intro h;apply ds
    apply mul_left_cancel₀ pm.ne'
    nlinarith only [h]
  · filter_upwards [spec,met] with y ⟨U,orth,e⟩ h
    exact h.trans (adjugate_double_strain ds orth e)

/-- Normal spacing in the material Cartesian development
from its positive double-spectrum Gram and the original physical predicate. -/
theorem physical_material_double_spacing (c : Chart) (inc : incompressible c) {m s : ℝ}
    (pm : 0<m) (ps : 0<s) (ds : m≠s)
    (spec : ∀ᶠ y in 𝓝 c.base.coords,∃ U : Mat,U.transpose*U=1 ∧
      pullMetric (placed c) y=BlockStress.conjugate U (diagonal ![m,m,s])) :
    doubleSpacingGerm (pullMetric (placed c)) m s c.base.coords := by
  have reg : ContDiffAt ℝ ∞ (placed c) c.base.coords:=c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)
  obtain ⟨p,pb⟩:=(paired_simple_line_pressures c inc m s).2
  exact double_spacing_from_development ds pm ps ds (reg.of_le (by decide))
    (fun i j=>(material_gram_smooth c c.hasBase i j).of_le (by decide)) spec
    (Filter.Eventually.of_forall fun y=>reconstruct_line_strain m s ds _) pb

/-- Both physical developments admit based C³ normal coordinate charts
satisfying equation (C.2), from a single spatial spectral germ and the original
universal incompressibility predicate. Each development chooses its own chart. -/
theorem physical_paired_double_spacing (c : Chart) (inc : incompressible c) {m s : ℝ}
    (pm : 0 < m) (ps : 0 < s) (ds : m ≠ s)
    (spec : ∀ᶠ y in 𝓝 (placed c c.base.coords), ∃ Q : Mat, Q.transpose * Q = 1 ∧
      spatialB c y = BlockStress.conjugate Q (diagonal ![m,m,s])) :
    doubleSpacingGerm (spatialB c) m s (placed c c.base.coords) ∧
    doubleSpacingGerm (pullMetric (placed c)) m s c.base.coords := by
  have pos : ∀ i : Fin 3, 0 < (![m,m,s] : V) i := by
    intro i; fin_cases i <;> first | exact pm | exact ps
  exact ⟨physical_current_double_spacing c inc pm ps ds spec,
    physical_material_double_spacing c inc pm ps ds (material_spectrum_of_current c _ pos spec)⟩

end
end Ericksen.Repeated
