import Ericksen.OrthogonalNetFrame
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
  Ericksen.Plane.Dilation Ericksen.Plane.CylinderModes Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The Euclidean inner products of the three developed coordinate unit
directions are exactly the prescribed constant diagonal weights. -/
theorem net_developed_gram {F : V → V} {L : Fin 3 → V → ℝ} {w : V} {y : V}
    (reg : DifferentiableAt ℝ F y) (metric : ∀ S T,Tilt.derivativeMetric F y S T=netMetric L w y S T) :
    gram (fun i a=>velocity (netFrameField L) (fun b t=>F t b) i a y) w := by
  have row (i a : Fin 3) : velocity (netFrameField L) (fun b t=>F t b) i a y=(fderiv ℝ F y (netFrameField L i y)) a :=
    DFunLike.congr_fun (hasFDerivAt_pi'.mp reg.hasFDerivAt a).fderiv _
  intro i j
  simp_rw [row]
  change Tilt.derivativeMetric F y (netFrameField L i y) (netFrameField L j y)=_
  rw [metric]
  by_cases e : i=j
  · subst j
    simp [netMetric,netFrameField,basisVector,Pi.smul_apply]
    rw [mul_assoc (w i),←Real.exp_add,show 2*L i y+ -L i y=L i y by ring, mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  · simp [netMetric,netFrameField,basisVector,Pi.smul_apply,e,Ne.symm e]

/-- Pointwise curvature rows expressed directly in the six bends and
their eighteen physical unit-direction derivatives. The index order is
that of the two Euclidean developments' common frame. -/
def netCurvature (w : V) (B : Vec 6) (D : Fin 3 → Vec 6) (i j k l : Fin 3) : ℝ :=
  let x:=netBracketSlots B
  gamma w (netBracketSlots (D i)) j k l-gamma w (netBracketSlots (D j)) i k l+
    ∑ m,(gamma w x j k m*gamma w x i m l-gamma w x i k m*gamma w x j m l-coeff x i j m*gamma w x m k l)

/-- Every component of a Euclidean development's curvature vanishes on
the orthogonal net, with the derivatives of its six measured bends. -/
theorem net_developed_flatness {F : V → V} {L : Fin 3 → V → ℝ} {w z : V} (nz : ∀ i,w i≠0)
    (data : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ F y ∧ (∀ i,ContDiffAt ℝ ∞ (L i) y) ∧
      ∀ S T,Tilt.derivativeMetric F y S T=netMetric L w y S T) :
    ∀ᶠ y in 𝓝 z,∀ i j k l,netCurvature w (netBends L y) (fun a b=>netD L a (fun t=>netBends L t b) y) i j k l=0 := by
  obtain ⟨U,sub,op,mem⟩:=mem_nhds_iff.mp data
  let e:=netFrameField L
  let x:=fun y=>netBracketSlots (netBends L y)
  have smooth (y) (hy : y∈U) (i : Fin 3) : ContDiffAt ℝ ∞ (e i) y :=
    ((sub hy).2.1 i).neg.exp.smul contDiffAt_const
  have br (y) (hy : y∈U) (i j : Fin 3) : bracket (e i) (e j) y=∑ k,coeff (x y) i j k • e k y :=
    net_bracket_expansion (sub hy).2.1 i j
  let dev:=of_development op e x (fun b t=>F t b) w nz smooth
    (fun y hy b=>contDiffAt_pi.mp (sub hy).1 b) br
    (fun y hy=>net_developed_gram ((sub hy).1.differentiableAt (by decide)) (sub hy).2.2)
  filter_upwards [op.mem_nhds mem] with y hy
  have sx (k : Fin 9) : DifferentiableAt ℝ (fun t=>x t k) y := by
    have h (a : Fin 6) := (net_bends_smooth (sub hy).2.1 a).differentiableAt (by decide)
    fin_cases k
    exact h 4
    exact h 5
    exact differentiableAt_const _
    exact (h 2).neg
    exact differentiableAt_const _
    exact (h 3).neg
    exact differentiableAt_const _
    exact h 0
    exact h 1
  have jets (a : Fin 3) : (fun k=>jet e x y (idx a k))=
      netBracketSlots (fun b=>netD L a (fun t=>netBends L t b) y) := by
    funext k;rw [jet_idx]
    fin_cases k <;> first | rfl | simp [x,netBracketSlots,along,netD,e,fderiv_neg]
  intro i j k l
  simpa only [curvature,netCurvature,jets,x] using curvature_zero op e x w dev hy sx
    (fun a=>(smooth y hy a).differentiableAt (by decide)) i j k l (br y hy i j)

/-- Both full curvature tensors vanish on one physical normalized chart.
The second set of rows uses the reciprocal weights of the inverse placement. -/
theorem physical_net_flatness {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (net : physicalPrincipalNet f F J L) :
    ∀ᶠ y in 𝓝 F.base.coords,∀ i j k l,
    let row:=fun w=>netCurvature w (netBends L y) (fun a b=>netD L a (fun t=>netBends L t b) y) i j k l
    row (fun _=>1)=0 ∧ row (fun i=>(d i)⁻¹)=0 := by
  have sf : ∀ᶠ y in 𝓝 F.base.coords,ContDiffAt ℝ ∞ (placed F) y:=
    (show ∀ᶠ y in 𝓝 F.base.coords,y∈F.source from F.openSource.mem_nhds F.hasBase).mono fun y hy=>F.smooth.contDiffAt (F.openSource.mem_nhds hy)
  have sj : ∀ᶠ y in 𝓝 J.base.coords,ContDiffAt ℝ ∞ (placed J) y:=
    (show ∀ᶠ y in 𝓝 J.base.coords,y∈J.source from J.openSource.mem_nhds J.hasBase).mono fun y hy=>J.smooth.contDiffAt (J.openSource.mem_nhds hy)
  rw [net.2.1] at sj
  have first:=net_developed_flatness (fun _=>one_ne_zero) ((sf.and net.2.2.2).mono
    fun y ⟨s,h⟩=>⟨s,h.1,fun S T=>(h.2.2.2 S T).1⟩)
  have second:=net_developed_flatness (fun i=>inv_ne_zero (pos i).ne') ((sj.and net.2.2.2).mono
    fun y ⟨s,h⟩=>⟨s,h.1,fun S T=>(h.2.2.2 S T).2⟩)
  exact (first.and second).mono fun y ⟨a,b⟩ i j k l=>⟨a i j k l,b i j k l⟩
end
end Ericksen.OneTwist
