import Ericksen.NormalKernelTransport
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- The actual vector in the Euclidean development with the specified
fixed components in the two leaf-coordinate directions. -/
def rulingLeafVector (X : V→V) (v : ℝ×ℝ) (y : V) : V := v.1 • pd 1 X y+v.2 • pd 2 X y

/-- The derivative of the normal with frozen leaf components is the ambient
tangent represented by the coordinate mixed shape applied to those components. -/
theorem ruling_shape_vector {X N : V→V} {L : V→ℝ} {y : V} (dn : DifferentiableAt ℝ N y)
    (chart : normalChart X N L y) (inj : Function.Injective (fderiv ℝ X y)) (v : ℝ×ℝ) :
    rulingLeafVector N v y=rulingLeafVector X (rulingShapeMap X N y v) y := by
  unfold rulingLeafVector
  rw [(shape_column_expansion dn chart inj 1).2,(shape_column_expansion dn chart inj 2).2]
  change _=(shapeColumn X N 1 y 1*v.1+shapeColumn X N 2 y 1*v.2) • pd 1 X y+
     (shapeColumn X N 1 y 2*v.1+shapeColumn X N 2 y 2*v.2) • pd 2 X y
  funext i;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring

/-- Normal evolution of a transported tangent vector in an arbitrary
leaf-coordinate basis. For a shape-kernel vector only the normal term survives. -/
theorem ruling_vector_normal_rate {X N : V→V} {L : V→ℝ} {y : V}
    (sx : ContDiffAt ℝ 2 X y) (dn : DifferentiableAt ℝ N y) (dl : DifferentiableAt ℝ L y)
    (chart : normalChart X N L y) (v : ℝ×ℝ) :
    pd 0 (rulingLeafVector X v) y=
      (v.1*pd 1 L y+v.2*pd 2 L y) • N y+L y • rulingLeafVector N v y := by
  have d (i : Fin 3):=(normal_pd_regular (k:=1) sx i).differentiableAt (by decide)
  have eq : pd 0 (rulingLeafVector X v) y=v.1 • pd 0 (pd 1 X) y+v.2 • pd 0 (pd 2 X) y := by
    unfold pd rulingLeafVector
    rw [(( (d 1).hasFDerivAt.const_smul v.1).add ((d 2).hasFDerivAt.const_smul v.2)).fderiv];rfl
  rw [eq,normal_mixed_velocity sx dn dl chart,normal_mixed_velocity sx dn dl chart]
  funext i;simp only [rulingLeafVector,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring

/-- At each point a frozen shape-kernel vector has zero normal derivative
of its squared Euclidean length. No choice of orthogonal leaf coordinates is required. -/
theorem ruling_length_rate_zero {X N : V→V} {L : V→ℝ} {y : V}
    (sx : ContDiffAt ℝ 2 X y) (dn : DifferentiableAt ℝ N y) (dl : DifferentiableAt ℝ L y)
    (chart : normalChart X N L y) (inj : Function.Injective (fderiv ℝ X y)) {v : ℝ×ℝ}
    (ker : rulingShapeMap X N y v=0) :
    DifferentiableAt ℝ (fun z=>dot (rulingLeafVector X v z) (rulingLeafVector X v z)) y ∧
      pd 0 (fun z=>dot (rulingLeafVector X v z) (rulingLeafVector X v z)) y=0 := by
  let J:=rulingLeafVector X v
  have d (i : Fin 3):=(normal_pd_regular (k:=1) sx i).differentiableAt (by decide)
  have dj : DifferentiableAt ℝ J y:=((d 1).const_smul v.1).add ((d 2).const_smul v.2)
  have van:=ruling_shape_vector dn chart inj v
  rw [ker] at van
  have vz : rulingLeafVector N v y=0:=by simpa [rulingLeafVector] using van
  have rate:=ruling_vector_normal_rate sx dn dl chart v
  rw [vz,smul_zero,add_zero] at rate
  have orth : dotProduct (N y) (J y)=0 := by
    change dotProduct _ (_+_)=_
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,show dotProduct (N y) (pd 1 X y)=0 from chart.self_of_nhds.2.2.2 1 (by decide),
      show dotProduct (N y) (pd 2 X y)=0 from chart.self_of_nhds.2.2.2 2 (by decide)];simp
  refine ⟨DifferentiableAt.sum (fun i _=>(differentiableAt_pi.mp dj i).mul (differentiableAt_pi.mp dj i)),?_⟩
  rw [normal_pd_dot dj dj,rate];change dotProduct (_ • _) (J y)+dotProduct (J y) (_ • _)=0
  rw [smul_dotProduct,dotProduct_smul,dotProduct_comm (J y) (N y),orth];simp

/-- The mixed shape has exactly the same kernel on nearby normal slices;
every vector in that common coordinate kernel keeps its squared physical
length. Both assertions hold uniformly for all leaf components and seeds. -/
theorem spacing_preserves_kernel_and_length {X N : V→V} {L : V→ℝ} {x : V}
    (sx : ContDiffAt ℝ 2 X x) (sn : ContDiffAt ℝ 2 N x) (sl : ContDiffAt ℝ 1 L x)
    (chart : normalChart X N L x) (rank : ∀ᶠ y in 𝓝 x,Function.Injective (fderiv ℝ X y))
    (law : ∀ᶠ y in 𝓝 x,clockSpacingAt X N L y) :
    ∀ᶠ z in 𝓝 ((0:ℝ),x),∀ v : ℝ×ℝ,let y:=normalStep z.1 z.2
      (rulingShapeMap X N z.2 v=0 ↔ rulingShapeMap X N y v=0) ∧
      (rulingShapeMap X N z.2 v=0 → dot (rulingLeafVector X v y) (rulingLeafVector X v y)=
        dot (rulingLeafVector X v z.2) (rulingLeafVector X v z.2)) := by
  have ker:=spacing_preserves_kernel sx sn sl.continuousAt rank.self_of_nhds law
  let Q (v : ℝ×ℝ) (y : V):=dot (rulingLeafVector X v y) (rulingLeafVector X v y)
  have ct : Continuous (fun z : ℝ×V=>normalStep z.1 z.2):=continuous_snd.add (continuous_fst.smul continuous_const)
  have lim : Tendsto (fun z : ℝ×V=>normalStep z.1 z.2) (𝓝 (0,x)) (𝓝 x):=by simpa [normalStep] using ct.tendsto (0,x)
  have h:=ruling_transport_family (H:=fun t y v=>Q v (normalStep t y)-Q v y) (P:=fun y v=>rulingShapeMap X N y v=0) (x:=x) (C:=0)
  have length := h (by
    filter_upwards [ker,lim.eventually (sx.eventually (by decide)),lim.eventually (sn.eventually (by decide)),lim.eventually (sl.eventually (by decide)),
      lim.eventually (eventually_eventually_nhds.mpr chart),lim.eventually rank] with z K rx rn rl ch inj
    intro v hv
    obtain ⟨d,zero⟩:=ruling_length_rate_zero rx (rn.differentiableAt (by decide)) (rl.differentiableAt (by decide)) ch inj ((K v).mp hv)
    have deriv:=normal_step_derivative z.2 z.1 d
    rw [zero] at deriv
    exact ⟨_,deriv.sub_const _,by simp⟩)
  filter_upwards [ker,length] with z K eq
  intro v
  exact ⟨K v,fun hv=>sub_eq_zero.mp (eq v hv (by simp [normalStep]))⟩

end
end Ericksen.Repeated
