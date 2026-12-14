import Ericksen.ProperSpiralPhase
import Ericksen.ProperCommonTime

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior
open scoped ContDiff

/-- Relative orbit one-form of the two actual proper velocities on the
finite developed spiral sections. -/
def properDiskPhase {d box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
    {c : Chart} (m : MarkedCylinder c) (Y D : Generator 1) (n : ℕ) (z : P) :=
  let S:=sourceOrbitSlice Q m n
  let T:=targetOrbitSlice Q m n
  properConnection D (D.field T.origin) T.scale T.position z-
    properConnection Y (Y.field S.origin) S.scale S.position z

/-- Difference of finite target and source curvature coefficients. Each
is computed with the actual affine derivative I + Ω in its own ruler. -/
def properDiskCurlCoeff {d box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
    {c : Chart} (m : MarkedCylinder c) (Y D : Generator 1) (n : ℕ) (z : P) :=
  let S:=sourceOrbitSlice Q m n
  let T:=targetOrbitSlice Q m n
  properSectionCoeff D (D.field T.origin) T.scale T.position z-
    properSectionCoeff Y (Y.field S.origin) S.scale S.position z

/-- One positive-radius disk for vanishing of the unnormalized relative
phase, exact curl and uniform jets of its O(ε) source on one common tail. -/
def properDiskPhaseControl {d box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
    {c : Chart} (m : AlignedCylinder c Q.u Q.v) (Y D : Generator 1) : Prop :=
  let b:=properDiskPhase Q m.toMarkedCylinder Y D
  let A:=properDiskCurlCoeff Q m.toMarkedCylinder Y D
  ∃ R : ℝ,0<R ∧ (∀ z∈ball m.label R,Tendsto (fun n=>b n z) atTop (𝓝 0)) ∧
    ∃ N : ℕ,(∀ n z,z∈ball m.label R → curl (phaseJac (b (n+N)) z)=(g (Q.index (n+N))).scale*A (n+N) z) ∧
      ∀ k,UniformJets k (ball m.label R) (fun n=>b (n+N)) ∧ UniformJets k (ball m.label R) (fun n=>A (n+N))

private theorem curl_sub {C G : P → P} {x : P} (dc : DifferentiableAt ℝ C x) (dg : DifferentiableAt ℝ G x) :
    curl (phaseJac (fun z=>C z-G z) x)=curl (phaseJac C x)-curl (phaseJac G x) := by
  simp only [curl,phaseJac,partial₂,Pi.sub_apply,fderiv_sub (differentiableAt_pi.mp dc _) (differentiableAt_pi.mp dg _),ContinuousLinearMap.sub_apply];ring

/-- The analytic tangent produced by the proper blow-up supplies disk
control from its two actual marked velocity limits, without postulating
a limiting phase, a speed floor or any curvature bounds. -/
theorem proper_tangent_phase_control {d box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (nz : ∀ n,brackets (g n).state≠0)
    (a : TranslationChartAt d (rayEndpoint box.flow Q.base) box.domain Q.u Q.v 0)
    (m : AlignedCylinder a.frame.chart Q.u Q.v) (Y D : Generator 1)
    (small : Tendsto (fun n=>(g (Q.index n)).scale) atTop (𝓝 0))
    (cu : Tendsto (fun n=>Y.field (inverseCoord (g (Q.index n)).chart (g (Q.index n)).point)) atTop (𝓝 Q.u))
    (cv : Tendsto (fun n=>D.field (g (Q.index n)).point) atTop (𝓝 Q.v)) :
    properDiskPhaseControl Q m Y D := by
  obtain ⟨disk⟩:=slice_disk_exists Q pos inj nz a m.toMarkedCylinder
  let S:=sourceOrbitSlice Q m.toMarkedCylinder;let T:=targetOrbitSlice Q m.toMarkedCylinder
  let ε:=fun n=>(g (Q.index n)).scale
  let C:=fun n=>properConnection D (D.field (T n).origin) (ε n) (T n).position
  let G:=fun n=>properConnection Y (Y.field (S n).origin) (ε n) (S n).position
  obtain ⟨sg,Ns,cs,js⟩:=proper_spiral_section_estimates Y _ ε (fun n=>(S n).position)
    m.g m.R m.σ 1 0 m.label disk.radius Q.u m.material Q.material_nonzero cu small
    (fun k=>(disk.jets k).1) (fun z hz=>disk.material.tendsto_at (ball_subset_closedBall hz))
  obtain ⟨sc,Nt,ct,jt⟩:=proper_spiral_section_estimates D _ ε (fun n=>(T n).position)
    m.h (m.A*m.R) (m.E*m.σ) m.M m.K m.label disk.radius Q.v m.spatial Q.spatial_nonzero cv small
    (fun k=>(disk.jets k).2) (fun z hz=>disk.spatial.tendsto_at (ball_subset_closedBall hz))
  let N:=Ns+Nt
  refine ⟨disk.radius,disk.positive,fun z hz=>?_,N,?_,?_⟩
  · simpa only [sub_zero] using (sc z hz).sub (sg z hz)
  · intro n z hz
    have gc:=((js 1).1.regular (n+Nt) z hz).differentiableAt le_rfl
    have cc:=((jt 1).1.regular (n+Ns) z hz).differentiableAt le_rfl
    have gEq : n+Nt+Ns=n+N:=by dsimp [N];omega
    have cEq : n+Ns+Nt=n+N:=by dsimp [N];omega
    rw [gEq] at gc;rw [cEq] at cc
    change curl (phaseJac (fun z=>C (n+N) z-G (n+N) z) z)=_
    erw [curl_sub cc gc,ct (n+N) (by dsimp [N];omega) z hz,cs (n+N) (by dsimp [N];omega) z hz]
    exact (mul_sub ..).symm
  · intro k
    have jg:=(js k).1.reindex (fun n=>n+Nt);have jc:=(jt k).1.reindex (fun n=>n+Ns)
    have ag:=(js k).2.reindex (fun n=>n+Nt);have ac:=(jt k).2.reindex (fun n=>n+Ns)
    have subG (n : ℕ) : n+Nt+Ns=n+N:=by dsimp [N];omega
    have subC (n : ℕ) : n+Ns+Nt=n+N:=by dsimp [N];omega
    constructor
    · simpa only [subG,subC] using jc.sub isOpen_ball jg
    · simpa only [subG,subC] using ac.sub isOpen_ball ag

/-- With a fixed positive simple spectrum, diverging normalized brackets
and a compact off-axis material band of physical marks, the matched proper
generators produce a genuine spiral with the checked phase and curl bounds. -/
theorem physical_proper_phase_control {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∃ box : RulerBox d, ∀ (g : ℕ → BasedFrame d) (Y D : Generator 1) (q : V) (B : Set V),
    Y.field q=0 → IsCompact B → (∀ z∈B,Y.rotation z≠0) →
    (∀ n,(g n).chart.base.coords-q∈B) → (∀ n,brackets (g n).state≠0) →
    Tendsto (fun n=>‖brackets (g n).state‖) atTop atTop →
    (∀ n,∀ᶠ x in 𝓝 (g n).chart.base.coords,
      fderiv ℝ (placed (g n).chart) x (Y.field x)=D.field (placed (g n).chart x)) →
    ∃ φ : ℕ → ℕ,StrictMono φ ∧ ∃ (u v : V)
      (Q : AnalyticTranslationTangent box (g ∘ φ) (KillingData.generator (0,u)) (KillingData.generator (0,v)))
      (a : TranslationChartAt d (rayEndpoint box.flow Q.base) box.domain Q.u Q.v 0)
      (m : AlignedCylinder a.frame.chart Q.u Q.v),Y.rotation Q.u≠0 ∧ properDiskPhaseControl Q m Y D := by
  obtain ⟨box,h⟩:=proper_band_spiral pos inj
  refine ⟨box,?_⟩;intro g Y D q B cen cp off band nz high push
  obtain ⟨φ,mono,u,v,spin,cu,cv,Q,qu,qv,charts⟩:=h g Y D q B cen cp off band nz high push
  obtain ⟨a,⟨m⟩⟩:=charts 0 (mem_ball_self box.flow.time_pos)
  have base (f : BasedFrame d) : inverseCoord f.chart f.point=f.chart.base.coords:=
    congrArg Material.coords (f.chart.leftInv _ f.chart.hasBase)
  refine ⟨φ,mono,u,v,Q,a,m,qu.symm ▸ spin,proper_tangent_phase_control Q pos inj (fun n=>nz _) a m Y D
    (tendsto_inv_atTop_zero.comp (high.comp (mono.comp Q.increasing).tendsto_atTop)) ?_ ?_⟩
  · simpa only [base,qu,Function.comp_apply] using cu.comp Q.increasing.tendsto_atTop
  · simpa only [qv,Function.comp_apply] using cv.comp Q.increasing.tendsto_atTop

end
end Ericksen.Plane.Dilation
