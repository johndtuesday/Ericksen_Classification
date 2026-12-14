import Ericksen.OrbitPressureJets
import Ericksen.CylinderSpectralVariation

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- Rows of the placement gradient applied to the three physical material ruler vectors. -/
def placedRows {d : V} (f : BasedFrame d) (D : Mat) : Mat :=
  fun a => fderiv ℝ (placed f.chart) f.chart.base.coords (D a)

/-- Its row Gram is the normalized cylindrical strain on an actual mark. -/
theorem placed_rows_gram {d : V} (f : BasedFrame d) (s t : Generator 0) {r : ℝ}
    (hr : 0<r) (pos : ∀ i,0<d i) (inj : Function.Injective d) (push : forwardMatch f s t) :
    let A := placedRows f (physicalDirections f s r)
    cylindricalMatrix d (dot s.spin s.spin) (normMark f t r)=A*A.transpose := by
  intro A; ext i j
  exact physical_strain_reading f s t hr pos inj push i j

/-- Source-normalized angular strain times G r² is the true squared target
orbit speed at the same physical point. -/
theorem physical_speed_reading {d : V} (f : BasedFrame d) (s t : Generator 0) {r : ℝ}
    (hr : 0<r) (ns : s.spin≠0) (pos : ∀ i,0<d i) (inj : Function.Injective d) (push : forwardMatch f s t) :
    dot s.spin s.spin*r^2*stateStrain d (dot s.spin s.spin) 1 1 (normMark f t r)=speedSq t f.point := by
  let ω := Real.sqrt (dot s.spin s.spin)
  let D : Mat := physicalDirections f s r
  let L := fderiv ℝ (placed f.chart) f.chart.base.coords
  have nn : 0≤dot s.spin s.spin := Finset.sum_nonneg fun i _ => mul_self_nonneg (s.spin i)
  have h : (ω*r) • L (D 1)=t.field f.point := by
    rw [←map_smul,spin_times_angular f s hr.ne' ns]; exact push.self_of_nhds
  rw [physical_strain_reading f s t hr pos inj push]
  change _=dotProduct _ _
  rw [←h,smul_dotProduct,dotProduct_smul]
  change dot s.spin s.spin*r^2*dotProduct (L (D 1)) (L (D 1))=_
  simp only [smul_eq_mul]; linear_combination -r^2*dotProduct (L (D 1)) (L (D 1))*Real.sq_sqrt nn

/-- Corrected first derivative of the angular strain, including differentiation
of the r² weight in the source orbit speed. -/
def speedCovector (d : V) (G : ℝ) (x : AugmentedIndex → ℝ) : V :=
  let b := stateStrain d G 1 1
  ![2*b x+lieReading b (stateField d G 0) x,0,lieReading b (stateField d G 1) x]

/-- On a physical meridian the squared target speed agrees as a germ with
G times radius squared times the fixed-ruler angular Gram entry. -/
theorem slice_speed_germ {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P) (hy : 0<y 0)
    (ns : s.spin≠0) (pure : dot s.spin s.translation=0) (push : forwardMatch f s t) :
    let G := dot s.spin s.spin
    let D := physicalDirections f s (y 0)
    let X := sourceMeridianSlice f s y
    (fun q => G*(q 0)^2*sourceGram f D (X q) 1 1) =ᶠ[𝓝 y] speedSq t ∘ placed f.chart ∘ X := by
  intro G D X
  have sg : 0<G := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (s.spin i))
    (fun e => ns (dotProduct_self_eq_zero.mp e.symm))
  have near : Tendsto X (𝓝 y) (𝓝 f.chart.base.coords) := source_meridian_slice_mark f s y ▸
    (source_meridian_slice_smooth f s y).continuous.continuousAt.tendsto
  filter_upwards [near.eventually push] with q matchQ
  let L := fderiv ℝ (placed f.chart) (X q)
  have vel : (Real.sqrt G*q 0) • D 1=s.field (X q) := by
    rw [slice_pure_velocity f s y q hy.ne' sg.ne' pure,←spin_times_angular f s hy.ne' ns,smul_smul]
    congr 1; dsimp [G]; field_simp [hy.ne']; ring
  have img : (Real.sqrt G*q 0) • L (D 1)=t.field (placed f.chart (X q)) := by rw [←map_smul,vel]; exact matchQ
  change G*(q 0)^2*dotProduct (L (D 1)) (L (D 1))=dotProduct (t.field (placed f.chart (X q))) (t.field (placed f.chart (X q)))
  rw [←img,smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul]; linear_combination -(q 0)^2*dotProduct (L (D 1)) (L (D 1))*Real.sq_sqrt sg.le

/-- The full three-component covector comes from the actual spatial acceleration
of the target rotation. No variation of physical germs is required. -/
theorem physical_speed_covector {d : V} (f : BasedFrame d) (s t : Generator 0) {r : ℝ}
    (hr : 0<r) (ss : s.spin≠0) (pure : dot s.spin s.translation=0) (pos : ∀ i,0<d i)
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
  obtain ⟨Ξ,mark,diff,fields,gram⟩ := fixed_meridian_patch f s t y hr pos inj ss pure push
  have eq : (fun q => G*(q 0)^2*C (Ξ q)) =ᶠ[𝓝 y] speedSq t ∘ placed f.chart ∘ X := by
    filter_upwards [gram,slice_speed_germ f s t y hr ss pure push] with q h eq
    exact (congrArg (G*(q 0)^2* ·) (h 1 1)).trans eq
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
  have angular := spin_times_angular f s hr.ne' ss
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

end
end Ericksen.Plane.CylinderModes
