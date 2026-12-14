import Ericksen.TwoCommonSimilarities
import Ericksen.PhysicalWordRotation
import Ericksen.MeridianWordRecurrence

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility ScrewExterior
local notation "E₂₂" => (AugmentedIndex ⊕ Fin 2 → ℝ)

set_option maxHeartbeats 1200000 in
/-- The full three-component covector comes from the actual spatial acceleration
of the target rotation. No variation of physical germs is required. -/
theorem screw_physical_speed_covector {d : V} (f : BasedFrame d) (s t : Generator 0) {r : ℝ}
    (hr : 0<r) (ss : s.spin≠0) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (push : forwardMatch f s t) :
    let G := dot s.spin s.spin
    let D : Mat := physicalDirections f s r
    let A := placedRows f D
    (G*r) • speedCovector d G (normMark f t r) = (-2:ℝ) • A.mulVec (t.rotation (t.field f.point)) := by
  intro G D A
  let x := normMark f t r
  let y : P := ![r,0]
  let X := sourceMeridianSlice f s y
  let C := stateStrain d G 1 1
  let L := fderiv ℝ (placed f.chart) f.chart.base.coords
  obtain ⟨g,u,gy,agree,reb⟩ := local_meridian_chart_family f s t y
  let Ξ := realAugmentedPoint ∘ rotationReading (fun q=>(g q).state) u
  have val : u y=chartMeridianVelocity f t f.point := by simpa [placed_meridian_slice_mark] using agree.2.self_of_nhds
  have mark : Ξ y=x := by dsimp [Ξ,x,realAugmentedPoint,rotationReading,normMark]; rw [gy,val]; rfl
  have jets := chart_agreement_meridian_jets g u s t y hr pos inj (gy ▸ agree) (gy ▸ push)
    (by rw [gy,val]; exact chart_velocity_material_value f s t r hr pos inj push)
  have diff : DifferentiableAt ℝ Ξ y := jets.1.differentiableAt (by decide)
  have fields (b) : fderiv ℝ Ξ y (meridianInputField b y)=stateField d G b (Ξ y) := jets.2 b
  have pyr : ∀ᶠ q : P in 𝓝 y,0<q 0 := (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hr
  have src : Tendsto X (𝓝 y) (𝓝 f.chart.base.coords) := source_meridian_slice_mark f s y ▸
    (source_meridian_slice_smooth f s y).continuous.continuousAt.tendsto
  have eq : (fun q => G*(q 0)^2*C (Ξ q)) =ᶠ[𝓝 y] speedSq t ∘ placed f.chart ∘ X := by
    filter_upwards [pyr,reb,agree.2,src.eventually (eventually_eventually_nhds.mpr push)] with q pq rb vel mov
    obtain ⟨_,chart,axes⟩ := rb
    have pt : (g q).point=placedMeridianSlice f s y q := by unfold BasedFrame.point;rw [chart];rfl
    have pm : forwardMatch (g q) s t := by unfold forwardMatch;rw [chart]; exact mov
    have vq : u q=chartMeridianVelocity (g q) t (g q).point := by rw [pt];simpa [Function.comp_apply,chartMeridianVelocity,axes] using vel
    have state : Ξ q=normMark (g q) t (q 0) := by dsimp [Ξ,realAugmentedPoint,rotationReading,normMark]; rw [vq]
    rw [state,physical_speed_reading (g q) s t pq ss pos inj pm,pt];rfl
  have dc : DifferentiableAt ℝ C (Ξ y) := (scalar_poly_analytic _ _).differentiableAt
  have dx := (source_meridian_slice_smooth f s y).differentiable
    (by norm_num : 1≤(2:WithTop ℕ∞)) y
  have df : DifferentiableAt ℝ (placed f.chart) (X y) := by
    rw [show X y=f.chart.base.coords from source_meridian_slice_mark ..]
    exact (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).differentiableAt (by simp)
  have dt : DifferentiableAt ℝ (speedSq t) (placed f.chart (X y)) := by
    have rel : DifferentiableAt ℝ t.field (placed f.chart (X y)) := by
      change DifferentiableAt ℝ (fun z : V => (0:ℝ) • z+t.rotation z+t.translation) _; simp
    exact DifferentiableAt.sum (u:=Finset.univ) fun i _ => (differentiableAt_pi.mp rel i).mul (differentiableAt_pi.mp rel i)
  have calcDir (b : Fin 2) :
      G*r*(2*(if b=0 then C x else 0)+lieReading C (stateField d G b) x)=
        -2*dot (A (meridianAxis b)) (t.rotation (t.field f.point)) := by
    let v := meridianInputField b y
    let pr := (ContinuousLinearMap.proj 0 : P →L[ℝ] ℝ)
    have av : pr v=(if b=0 then r else 0) := by fin_cases b <;> simp [pr,v,meridianInputField,y,Pi.basisFun_apply]
    have col : fderiv ℝ X y v=r • D (meridianAxis b) := by
      change fderiv ℝ X y (r • chartBasis b)=_
      rw [map_smul,source_meridian_slice_derivative]
      fin_cases b <;> rfl
    have dh := DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) v
    have left := ((pr.hasFDerivAt.mul pr.hasFDerivAt).const_mul G).mul (dc.hasFDerivAt.comp y diff.hasFDerivAt)
    rw [show fderiv ℝ (fun q => G*(q 0)^2*C (Ξ q)) y=_ from (by simpa only [pow_two] using left.fderiv),
      fderiv_comp (f:=placed f.chart ∘ X) (g:=speedSq t) y dt (df.comp _ dx),fderiv_comp (f:=X) (g:=placed f.chart) y df dx] at dh
    simp only [ContinuousLinearMap.comp_apply,col,source_meridian_slice_mark,map_smul,squared_speed_differential,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] at dh
    simp only [Function.comp_apply, show X y=f.chart.base.coords from source_meridian_slice_mark ..] at dh
    change G*(r*r)*(fderiv ℝ C (Ξ y) (fderiv ℝ Ξ y v))+
      C (Ξ y)*(G*(r*pr v+r*pr v))=r*(2*dot (t.field f.point) (t.rotation (A (meridianAxis b)))) at dh
    rw [fields b,mark,av] at dh
    have sk := t.skew (t.field f.point) (A (meridianAxis b))
    have flip : dot (t.field f.point) (t.rotation (A (meridianAxis b))) =
      -dot (A (meridianAxis b)) (t.rotation (t.field f.point)) := by
      rw [show dot (A (meridianAxis b)) (t.rotation (t.field f.point))=dot (t.rotation (t.field f.point)) (A (meridianAxis b)) from dotProduct_comm ..]
      linarith
    rw [flip] at dh
    unfold lieReading
    apply mul_left_cancel₀ (a:=r) hr.ne'
    change G*(r*r)*fderiv ℝ C x (stateField d G b x) + C x*(G*(r*_+r*_))=_ at dh
    split_ifs at dh ⊢ <;> linear_combination dh
  have sg : 0<G := lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _) (fun e=>ss (dotProduct_self_eq_zero.mp e.symm))
  have angular : (Real.sqrt G*r) • D 1=s.field f.chart.base.coords := spin_times_angular f s hr.ne' ss
  have im : (Real.sqrt G*r) • A 1=t.field f.point := by rw [show A 1=L (D 1) from rfl,←map_smul,angular]; exact push.self_of_nhds
  have sk := t.skew (t.field f.point) (t.field f.point)
  have orth : dotProduct (t.field f.point) (t.rotation (t.field f.point))=0 := by
    rw [show dot (t.rotation (t.field f.point)) (t.field f.point)=dot (t.field f.point) (t.rotation (t.field f.point)) from dotProduct_comm ..] at sk
    change dot (t.field f.point) (t.rotation (t.field f.point))=0; linarith
  have sg : 0<G := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (s.spin i))
    (fun e => ss (dotProduct_self_eq_zero.mp e.symm))
  have perp : dotProduct (A 1) (t.rotation (t.field f.point))=0 := by
    have q := congrArg (fun v => dotProduct v (t.rotation (t.field f.point))) im
    change dotProduct ((Real.sqrt G*r) • A 1) (t.rotation (t.field f.point))=dotProduct (t.field f.point) (t.rotation (t.field f.point)) at q
    rw [orth,smul_dotProduct,smul_eq_mul] at q
    exact (mul_eq_zero.mp q).resolve_left (mul_ne_zero (Real.sqrt_pos.mpr sg).ne' hr.ne')
  funext i
  fin_cases i
  · exact calcDir 0
  · change G*r*0= -2*dotProduct (A 1) _; rw [perp]; ring
  · simpa [speedCovector,x,C,meridianAxis] using calcDir 1

/-- Squared centripetal acceleration with the signed axial speed retained. -/
theorem screw_acceleration_norm (t : Generator 0) (ns : t.spin≠0) (y : V) :
    dotProduct (t.rotation (t.field y)) (t.rotation (t.field y))=
    dot t.spin t.spin*(speedSq t y-(screwSignedPitch t)^2) := by
  have pos : 0<dot t.spin t.spin := lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _) (fun e=>ns (dotProduct_self_eq_zero.mp e.symm))
  have eq : dotProduct t.spin (t.field y)=dot t.spin t.translation := by change dotProduct t.spin (t.field y)=dotProduct t.spin t.translation; simp [Generator.field,t.rotation_eq_cross,dotProduct_add,dot_self_cross]
  rw [t.rotation_eq_cross,cross_dot_cross,dotProduct_comm (t.field y) t.spin,eq,(screw_signed_pitch_data t ns).1]
  change dot t.spin t.spin*speedSq t y-dot t.spin t.translation*dot t.spin t.translation=dot t.spin t.spin*(speedSq t y-(dot t.spin t.translation)^2/dot t.spin t.spin)
  field_simp [pos.ne']; ring
end
end Ericksen.Plane.CylinderModes
