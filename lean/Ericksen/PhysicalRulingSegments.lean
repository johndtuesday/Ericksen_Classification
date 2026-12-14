import Ericksen.RulingCompatibleChart
import Ericksen.NonplanarProjectorTest
import Ericksen.RulingFrameTransport
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase
  Ericksen.Plane Ericksen.Plane.CylinderModes Ericksen.OneTwist Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The curved-leaf conclusion through signed straight segments in the
original Cartesian variables. Both the full measured strain and all three
oriented principal directions are constant on each segment. -/
def doubleRulingGerm (A : V→Mat) (m s : ℝ) (x : V) : Prop :=
  ∃ (e : Fin 3→V→V) (k u p : V→ℝ),(∀ i,ContDiffAt ℝ 2 (e i) x) ∧ ContDiffAt ℝ 2 k x ∧ ContDiffAt ℝ 4 u x ∧
    pressureBalances (fun y=>simpleLineProjector m s (A y)) p x ∧
    (∀ᶠ y in 𝓝 x,gram (fun i=>e i y) (fun _=>1) ∧ k y≠0 ∧
      simpleLineProjector m s (A y)=vecMulVec (e 2 y) (e 2 y) ∧ HasFDerivAt u (pressureLeafForm (e 2) p y) y ∧
      (∀ i : Fin 3,i≠2 → (A y).mulVec (e i y)=m • e i y) ∧
      (∀ i,Tilt.dir (e 0) (e i) y=0) ∧ Tilt.dir (e 1) (e 2) y=k y • e 1 y ∧
      Tilt.dir (e 1) (e 0) y=dot (Tilt.dir (e 1) (e 0) y) (e 1 y) • e 1 y ∧
      along (e 0) k y= -dot (Tilt.dir (e 1) (e 0) y) (e 1 y)*k y) ∧
    normalRulingChart (e 2) p x ∧ ∀ᶠ z in 𝓝 ((0:ℝ),x),let q:=z.2+z.1 • e 0 z.2
      (∀ i,e i q=e i z.2) ∧ u q=u z.2 ∧ A q=A z.2

/-- On the rank-one locus the measured spatial or material strain yields
a C² principal frame and straight signed segments through every nearby
point, using only the uniaxial development and physical projector pressure. -/
theorem double_rulings_from_development {A : V→Mat} {D : V→V} {z : V} {m s a b : ℝ} {p : V→ℝ}
    (ds : m≠s) (pa : 0<a) (pb : 0<b) (ab : a≠b) (reg : ContDiffAt ℝ 3 D z)
    (sm : ∀ i j,ContDiffAt ℝ 3 (fun y=>A y i j) z)
    (spec : ∀ᶠ y in 𝓝 z,∃ U : Mat,U.transpose*U=1 ∧ A y=BlockStress.conjugate U (diagonal ![m,m,s]))
    (metric : ∀ᶠ y in 𝓝 z,pullMetric D y=a • (1:Mat)+(b-a) • simpleLineProjector m s (A y))
    (bal : pressureBalances (fun y=>simpleLineProjector m s (A y)) p z)
    (active : nonplanarProjector A m s z) : doubleRulingGerm A m s z := by
  obtain ⟨n,sn,line⟩:=double_spectrum_director ds sm spec
  have bn:=pressure_of_stress_germ (line.mono fun _ h=>h.2.symm) bal
  have met:=(metric.and line).mono fun y ⟨g,h⟩=>g.trans (by rw [h.2])
  obtain ⟨pos,distinct,sf,scaled⟩:=normalize_double_gram pa pb ab reg met
  have g:=(line.mono fun _ h=>h.1).and scaled
  have data:=uniaxial_principal_shape_data pos distinct sn sf g bn
  obtain ⟨e,k,en,se,sk,sh⟩:=regular_rank_one_principal_frame n z sn data ((nonplanar_projector_iff ds (sn.differentiableAt (by decide)) line).mp active)
  obtain ⟨u,su,_,label⟩:=regular_normal_flow_data pos distinct sn sf g bn
  rw [←en] at line sh label
  have lab : ∀ᶠ y in 𝓝 z,DifferentiableAt ℝ u y ∧ fderiv ℝ u y (e 0 y)=0 := by
    filter_upwards [sh,label] with y h a
    refine ⟨a.1.differentiableAt,?_⟩
    rw [a.1.fderiv,pressureLeafForm,axisForm_apply]
    change dotProduct (_ • _) _=0
    rw [smul_dotProduct,show dotProduct (e 2 y) (e 0 y)=0 from h.1 2 0,smul_zero]
  obtain ⟨rates,segments⟩:=ruling_principal_segments se sk sh lab
  have chart:=uniaxial_ruling_chart pos distinct sn sf g bn
  refine ⟨e,k,u,p,se,sk,su,bal,?_,by rwa [en],?_⟩
  · filter_upwards [sh,label,line,rates] with y h u l a
    refine ⟨h.1,h.2.1,l.2,u.1,?_,a.1,h.2.2.2,a.2.1,a.2.2⟩
    intro i hi
    apply (projector_kernel_iff m s ds _ _).mp
    rw [l.2,line_dyad_action,show dot (e 2 y) (e i y)=0 by simpa [Ne.symm hi] using h.1 2 i,zero_smul]
  · let X (v : ℝ×V):=v.2+v.1 • e 0 v.2
    have cont : ContinuousAt X (0,z):=continuousAt_snd.add (continuousAt_fst.smul ((se 0).continuousAt.comp continuousAt_snd))
    have lim : Tendsto X (𝓝 (0,z)) (𝓝 z):=by simpa [X] using cont.tendsto
    filter_upwards [segments,lim.eventually line,continuous_snd.continuousAt.tendsto.eventually line] with v a q y
    refine ⟨a.1,a.2,?_⟩
    change A (X v)=A v.2
    calc
      A (X v)=_ := reconstruct_line_strain m s ds _
      _=A v.2 := by conv_rhs => rw [reconstruct_line_strain m s ds (A v.2)]
                    rw [q.2,y.2,show e 2 (X v)=e 2 v.2 from a.1 2]

/-- Straight rank-one leaf segments on the original spatial chart, from the positive double
spectrum and universal incompressible equilibrium. -/
theorem physical_current_double_rulings (c : Chart) (inc : incompressible c) {m s : ℝ}
    (pm : 0<m) (ps : 0<s) (ds : m≠s)
    (spec : ∀ᶠ y in 𝓝 (placed c c.base.coords),∃ U : Mat,U.transpose*U=1 ∧
      spatialB c y=BlockStress.conjugate U (diagonal ![m,m,s])) :
    nonplanarProjector (spatialB c) m s (placed c c.base.coords) → doubleRulingGerm (spatialB c) m s (placed c c.base.coords) := by
  intro active
  have hy:=c.mapsTo _ c.hasBase
  have reg : ContDiffAt ℝ ∞ (inverseCoord c) (placed c c.base.coords):=c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)
  have met:=inverse_gram_strain_germ c inc.1
  obtain ⟨p,pb⟩:=(paired_simple_line_pressures c inc m s).1
  apply double_rulings_from_development ds (mul_pos pm ps) (sq_pos_of_pos pm) _ (reg.of_le (by decide))
    (current_strain_regular c hy) spec _ pb active
  · intro h;apply ds
    apply mul_left_cancel₀ pm.ne'
    nlinarith only [h]
  · filter_upwards [spec,met] with y ⟨U,orth,e⟩ h
    exact h.trans (adjugate_double_strain ds orth e)

/-- Straight rank-one leaf segments in the material Cartesian development
from its positive double-spectrum Gram and the original physical predicate. -/
theorem physical_material_double_rulings (c : Chart) (inc : incompressible c) {m s : ℝ}
    (pm : 0<m) (ps : 0<s) (ds : m≠s)
    (spec : ∀ᶠ y in 𝓝 c.base.coords,∃ U : Mat,U.transpose*U=1 ∧
      pullMetric (placed c) y=BlockStress.conjugate U (diagonal ![m,m,s])) :
    nonplanarProjector (pullMetric (placed c)) m s c.base.coords → doubleRulingGerm (pullMetric (placed c)) m s c.base.coords := by
  intro active
  have reg : ContDiffAt ℝ ∞ (placed c) c.base.coords:=c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)
  obtain ⟨p,pb⟩:=(paired_simple_line_pressures c inc m s).2
  exact double_rulings_from_development ds pm ps ds (reg.of_le (by decide))
    (fun i j=>(material_gram_smooth c c.hasBase i j).of_le (by decide)) spec
    (Filter.Eventually.of_forall fun y=>reconstruct_line_strain m s ds _) pb active

/-- From one positive spatial double spectrum and universal incompressible
equilibrium each development has straight leaf rulings wherever its own
physical projector test detects nonzero tangential shape. -/
theorem physical_paired_double_rulings (c : Chart) (inc : incompressible c) {m s : ℝ}
    (pm : 0 < m) (ps : 0 < s) (ds : m ≠ s)
    (spec : ∀ᶠ y in 𝓝 (placed c c.base.coords), ∃ Q : Mat, Q.transpose * Q = 1 ∧
      spatialB c y = BlockStress.conjugate Q (diagonal ![m,m,s])) :
    (nonplanarProjector (spatialB c) m s (placed c c.base.coords) → doubleRulingGerm (spatialB c) m s (placed c c.base.coords)) ∧
    (nonplanarProjector (pullMetric (placed c)) m s c.base.coords → doubleRulingGerm (pullMetric (placed c)) m s c.base.coords) := by
  have pos : ∀ i : Fin 3, 0 < (![m,m,s] : V) i := by
    intro i; fin_cases i <;> first | exact pm | exact ps
  exact ⟨physical_current_double_rulings c inc pm ps ds spec,
    physical_material_double_rulings c inc pm ps ds (material_spectrum_of_current c _ pos spec)⟩

end
end Ericksen.Repeated
