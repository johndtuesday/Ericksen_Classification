import Ericksen.IntegratedPrincipalCoframe
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
  Ericksen.Plane.Dilation Ericksen.Plane.CylinderModes Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- Metric with squared Lamé lengths and specified constant weights in
the ordered principal coordinates. -/
def netMetric (L : Fin 3 → V → ℝ) (w : V) (y S T : V) : ℝ :=
  ∑ i,w i*Real.exp (2*L i y)*S i*T i

/-- Physical net data on one common coordinate neighborhood. The first
development maps to space, and the second follows it by the actual inverse
placement. The frame columns have their original labels and signs. -/
def physicalPrincipalNet {d : V} (f : BasedFrame d) (F J : Chart) (L : Fin 3 → V → ℝ) : Prop :=
  placed F F.base.coords=f.point ∧ J.base.coords=F.base.coords ∧ placed J=inverseCoord f.chart ∘ placed F ∧
    ∀ᶠ y in 𝓝 F.base.coords,(∀ i,ContDiffAt ℝ ∞ (L i) y) ∧ (∑ i,L i y)=0 ∧
      (∀ i,pd i (placed F) y=Real.exp (L i y) • principalColumn f.axes i (placed F y)) ∧
      ∀ S T,Tilt.derivativeMetric (placed F) y S T=netMetric L (fun _=>1) y S T ∧
        Tilt.derivativeMetric (placed J) y S T=netMetric L (fun i=>(d i)⁻¹) y S T

/-- Undoing each exponential pressure factor recovers every component of
the chart differential in the original orthonormal eigenbasis. -/
theorem principal_net_reading {A : V → Mat} {F : Chart} {p : Fin 3 → V → ℝ} {y : V}
    (read : ∀ i S,leafPull (placed F) (pressureLeafForm (principalColumn A i) (p i)) y S=S i) (i : Fin 3) (S : V) :
    (A (placed F y)).transpose.mulVec (fderiv ℝ (placed F) y S) i=Real.exp (-p i (placed F y))*S i := by
  have h:=read i S
  change axisForm (Real.exp _ • _) _=_ at h
  rw [axisForm_apply] at h
  change dotProduct (_ • _) _=_ at h
  rw [smul_dotProduct,smul_eq_mul] at h
  rw [←h,Real.exp_neg,inv_mul_cancel_left₀ (Real.exp_ne_zero _)]
  simp [mulVec,dotProduct,principalColumn_apply]

/-- An orthonormal coframe reading fixes the whole tangent column, with
positive speed exp(−pᵢ), in the specified eigenvector direction. -/
theorem principal_net_column {A : V → Mat} {F : Chart} {p : Fin 3 → V → ℝ} {y : V}
    (ort : (A (placed F y)).transpose*A (placed F y)=1)
    (read : ∀ i S,leafPull (placed F) (pressureLeafForm (principalColumn A i) (p i)) y S=S i) (i : Fin 3) :
    pd i (placed F) y=Real.exp (-p i (placed F y)) • principalColumn A i (placed F y) := by
  let U:=A (placed F y)
  let h:=Real.exp (-p i (placed F y))
  have coords : U.transpose.mulVec (pd i (placed F) y)=h • basisVector i := by
    ext j
    rw [show U.transpose.mulVec (pd i (placed F) y) j=_ from principal_net_reading read j (basisVector i)]
    by_cases e : i=j
    · subst j;rfl
    · simp [basisVector,e,Ne.symm e,Pi.smul_apply]
  have eq:=congrArg U.mulVec coords
  rw [mulVec_mulVec,mul_eq_one_comm.mp ort,one_mulVec,mulVec_smul] at eq
  exact eq.trans (congrArg (fun v=>h • v) (show U.mulVec (basisVector i)=principalColumn A i (placed F y) by
    ext j;simp [mulVec,dotProduct,basisVector,U,principalColumn_apply]))

/-- Arbitrary weighted inner products can be recovered from the three
coordinate covectors on the same chart. -/
theorem principal_net_metric {A : V → Mat} {F : Chart} {p : Fin 3 → V → ℝ} {y : V}
    (read : ∀ i S,leafPull (placed F) (pressureLeafForm (principalColumn A i) (p i)) y S=S i) (w S T : V) :
    leafPrincipalMetric (A (placed F y)) w (fderiv ℝ (placed F) y S) (fderiv ℝ (placed F) y T)=
      netMetric (fun i t=> -p i (placed F t)) w y S T := by
  apply Finset.sum_congr rfl
  intro i _
  rw [principal_net_reading read,principal_net_reading read,two_mul,Real.exp_add]
  ring

/-- Section F.1.1. Vanishing twists in an incompressible fixed positive
simple-spectrum germ produce the actual two normalized orthogonal metrics.
The oriented chart and all three Lamé lengths are constructed. -/
theorem physical_normalized_net {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (zero : ∀ᶠ t in 𝓝 f.point,∀ i,principalTwist f.axes i t=0) :
    ∃ F J L,physicalPrincipalNet f F J L := by
  obtain ⟨p,sum,_,reg⟩:=physical_closed_principal_coframe f inj zero
  obtain ⟨F,mark,rows⟩:=integrated_principal_coframe
    (reg.mono fun _ h i=>(h i).2.1) (reg.mono fun _ h i=>(h i).2.2)
    (pressure_leaf_orientation f.axes p f.point f.frame.self_of_nhds.1)
  obtain ⟨J,base,comp⟩:=compose_leaf_charts (reciprocalChart f.chart) F mark
  have lim : Tendsto (placed F) (𝓝 F.base.coords) (𝓝 f.point):=mark ▸
    (F.smooth.contDiffAt (F.openSource.mem_nhds F.hasBase)).continuousAt.tendsto
  refine ⟨F,J,fun i t=> -p i (placed F t),mark,base,comp,?_⟩
  filter_upwards [rows,lim.eventually reg,lim.eventually f.frame,F.openSource.mem_nhds F.hasBase,
    lim.eventually (measured_leaf_rulers f pos),lim.eventually (f.chart.openTarget.mem_nhds (f.chart.mapsTo _ f.chart.hasBase))]
    with y read sy fr mem met target
  have sf : ContDiffAt ℝ ∞ (placed F) y := F.smooth.contDiffAt (F.openSource.mem_nhds mem)
  refine ⟨fun i=>((sy i).1.comp y sf).neg,by simp only [Finset.sum_neg_distrib,sum,neg_zero],
    principal_net_column fr.2.1 read,fun S T=>?_⟩
  have m:=met (fderiv ℝ (placed F) y S) (fderiv ℝ (placed F) y T)
  refine ⟨m.1.trans (principal_net_metric read _ S T),?_⟩
  have di : DifferentiableAt ℝ (inverseCoord f.chart) (placed F y) := (f.chart.smoothInverse.contDiffAt (f.chart.openTarget.mem_nhds target)).differentiableAt (show 1 ≤ (∞ : WithTop ℕ∞) by decide)
  change dot (fderiv ℝ (placed J) y S) (fderiv ℝ (placed J) y T)=_
  rw [comp,show placed (reciprocalChart f.chart)=inverseCoord f.chart from rfl,fderiv_comp y di (sf.differentiableAt (by decide))]
  exact m.2.trans (principal_net_metric read _ S T)

/-- The actual Lamé lengths are positive and their local volume factor is
exactly one; the length logarithms have the pressure normalization. -/
theorem net_unit_volume {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (net : physicalPrincipalNet f F J L) :
    ∀ᶠ y in 𝓝 F.base.coords,(∀ i,0<Real.exp (L i y)) ∧ (∏ i,Real.exp (L i y))=1 := by
  filter_upwards [net.2.2.2] with y h
  refine ⟨fun i=>Real.exp_pos _,?_⟩
  rw [←Real.exp_sum,h.2.1,Real.exp_zero]

/-- The dimension bound is used only to supply triple zero. The original
physical coordinates and both developments then follow at that spectrum. -/
theorem physical_normalized_net_of_bound {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (bound : DimensionBound d) : ∃ F J L,physicalPrincipalNet f F J L :=
  physical_normalized_net f pos inj (physical_all_twists_zero f pos inj bound)
end
end Ericksen.OneTwist
