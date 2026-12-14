import Ericksen.PhysicalMeridianJet

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility

/-- The signed cross-product transformation in an orthonormal ruler.
The same factor applies to all components. -/
theorem ruler_cross_coordinates (A : Mat) (unit : gram A (fun _ => 1)) (p q : V) :
    crossProduct (A.mulVec p) (A.mulVec q) = signedRulerVolume A • A.mulVec (crossProduct p q) := by
  have ort : A * A.transpose = 1 := by
    ext i j; simpa only [mul_apply,transpose_apply,one_apply] using unit i j
  have volume : signedRulerVolume A = A.det := by
    rw [signedRulerVolume,triple_product_eq_det]
    apply congrArg Matrix.det
    ext i j; fin_cases i <;> rfl
  have eq (v : V) := OrbitPair.triple_volume A (A.transpose.mulVec v) p q
  simp only [mulVec_mulVec,ort,one_mulVec,dot] at eq
  ext i
  have hi := eq (basisVector i)
  simpa [volume,basisVector,dotProduct,mulVec,smul_eq_mul] using hi

/-- Fixed Cartesian directions of the material meridian at radius r.
The radial direction uses centripetal acceleration. The axial coordinate
is oriented by the signed principal ruler. -/
def sourceMeridianDirection (s : Generator 0) (x : V) (r σ : ℝ) (b : Fin 2) : V :=
  let G := dot s.spin s.spin
  if b = 0 then (-G⁻¹) • s.rotation (r⁻¹ • s.field x)
  else σ • (Real.sqrt G)⁻¹ • s.spin

/-- The explicit radial and signed axial components are the readings of the
actual Cartesian directions, for either orientation of the unit ruler. -/
theorem physical_meridian_components {d : V} (f : BasedFrame d) (s t : Generator 0) (u : V)
    (r : ℝ) (pr : 0 < r) (pos : ∀ i,0 < d i) (inj : Function.Injective d)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x))
    (vel : s.field f.chart.base.coords=∑ i,u i • (radiusRulers f r 0).2.2.1 i) (b : Fin 2) :
    let A : Mat := (radiusRulers f r 0).2.2.1
    let G := dot s.spin s.spin
    let z := (dilation r f.state,fun i => u i / r)
    A.mulVec (sourceMeridianDirection s f.chart.base.coords r (signedRulerVolume A) b) =
      meridianComponents G (Real.sqrt G) b z := by
  intro A G z
  have unit : gram A (fun _ => 1) := (radius_ruler_mark f pr pos inj).2.1.2.2.1
  have ax : principalSpinVector z.1 z.2 = signedRulerVolume A • A.mulVec s.spin := by
    have ent (j k : Fin 3) : principalSpinEntry z.1 z.2 j k = dotProduct (crossProduct s.spin (A j)) (A k) := by
      simpa only [principalSpinEntry,z,s.rotation_eq_cross] using physical_spin_entries f pos inj s t u pr push vel j k
    have signed := signed_ruler_axial_entries A unit s.spin
    simp only [principalSpinVector,ent]
    convert signed using 1
    funext i; simp [mulVec,dotProduct_comm]
  have speed : A.mulVec (s.field f.chart.base.coords) = u := by
    rw [vel]; ext k
    change dotProduct (A k) (∑ i,u i • A i)=u k
    rw [dotProduct_comm]
    simpa only [dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_one] using dot_combination unit u k
  have normSpeed : A.mulVec (r⁻¹ • s.field f.chart.base.coords) = z.2 := by
    rw [mulVec_smul,speed]; ext i; exact (inv_mul_eq_div _ _)
  have radial := ruler_cross_coordinates A unit s.spin (r⁻¹ • s.field f.chart.base.coords)
  fin_cases b
  · change A.mulVec ((-G⁻¹) • s.rotation (r⁻¹ • s.field f.chart.base.coords)) =
      (-G⁻¹) • crossProduct (principalSpinVector z.1 z.2) z.2
    rw [ax,←normSpeed,s.rotation_eq_cross,mulVec_smul,show crossProduct (signedRulerVolume A • A.mulVec s.spin) = signedRulerVolume A • crossProduct (A.mulVec s.spin) from map_smul ..,LinearMap.smul_apply,radial]
    have sg : signedRulerVolume A * signedRulerVolume A = 1 := by simpa only [pow_two] using signed_ruler_volume_sq A unit
    rw [smul_smul (signedRulerVolume A),sg,one_smul]
  · simp [sourceMeridianDirection,meridianComponents,ax,mulVec_smul,smul_smul,mul_comm,G]

/-- Affine slice of the material Cartesian space based at the actual mark.
Its two columns are fixed there and its parameters are signed distances. -/
def sourceMeridianSlice {d : V} (f : BasedFrame d) (s : Generator 0) (y : P) (q : P) : V :=
  let A := (radiusRulers f (y 0) 0).2.2.1
  f.chart.base.coords + ∑ b,(q b - y b) • sourceMeridianDirection s f.chart.base.coords (y 0) (signedRulerVolume A) b

theorem source_meridian_slice_mark {d : V} (f : BasedFrame d) (s : Generator 0) (y : P) :
    sourceMeridianSlice f s y y = f.chart.base.coords := by simp [sourceMeridianSlice]

theorem source_meridian_slice_smooth {d : V} (f : BasedFrame d) (s : Generator 0) (y : P) :
    ContDiff ℝ 2 (sourceMeridianSlice f s y) := by
  apply contDiff_const.add
  exact ContDiff.sum fun b _ => (((ContinuousLinearMap.proj b : P →L[ℝ] ℝ).contDiff).sub contDiff_const).smul contDiff_const

theorem source_meridian_slice_derivative {d : V} (f : BasedFrame d) (s : Generator 0) (y : P) (b : Fin 2) :
    fderiv ℝ (sourceMeridianSlice f s y) y (chartBasis b) =
      sourceMeridianDirection s f.chart.base.coords (y 0) (signedRulerVolume (radiusRulers f (y 0) 0).2.2.1) b := by
  let v := sourceMeridianDirection s f.chart.base.coords (y 0) (signedRulerVolume (radiusRulers f (y 0) 0).2.2.1)
  have der := (HasFDerivAt.sum (u:=Finset.univ) fun j _ =>
    (((ContinuousLinearMap.proj j : P →L[ℝ] ℝ).hasFDerivAt (x:=y)).sub_const (y j)).smul_const (v j)).const_add f.chart.base.coords
  change fderiv ℝ (fun x : P => f.chart.base.coords + ∑ j,(x j-y j) • v j) y (chartBasis b) = v b
  calc
    _ = (∑ j,(ContinuousLinearMap.proj j : P →L[ℝ] ℝ).smulRight (v j)) (chartBasis b) := DFunLike.congr_fun der.fderiv _
    _ = _ := by fin_cases b <;> simp [ContinuousLinearMap.sum_apply,chartBasis,Pi.basisFun_apply,Pi.single_apply]

end
end Ericksen.Plane
