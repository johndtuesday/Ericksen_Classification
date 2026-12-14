import Ericksen.StereoTangentDisks

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Set Filter Topology

/-- The displayed chart velocity is the true derivative of the stereographic
coordinate on the Cartesian line through the marked point. The vector need
not be tangent for this ambient derivative formula. -/
theorem stereo_coordinate_line_derivative (s : Bool) (A : V → V) (z : ℂ) :
    let x:=stereoMark s z
    HasDerivAt (fun t : ℝ=>stereoCoord s (x+t • A x)) (stereoVelocity s A z) 0 := by
  intro x
  let a:=A x
  let u:=poleTurn s a
  let h : ℂ:=⟨u 0,u 1⟩
  let d:=stereoDen z
  let q : ℂ:=2/(d:ℂ)
  have pd : 0<d:=by dsimp [d,stereoDen];positivity
  have dn : (d:ℂ)≠0:=Complex.ofReal_ne_zero.mpr pd.ne'
  have qn : q≠0:=div_ne_zero (by norm_num) dn
  have point (t : ℝ) : stereoCoord s (x+t • a)=(q*z+(t:ℂ)*h)/(q+(t:ℂ)*(u 2:ℂ)) := by
    have turn : poleTurn s (x+t • a)=
        ![2*z.re/d,2*z.im/d,(2-d)/d]+t • u := by
      cases s <;> ext i <;> fin_cases i <;> simp [x,stereoMark,poleTurn,d,u,add_comm]
    rw [stereoCoord,turn]
    apply congrArg₂ (· / ·)
    · have qr : q=((2/d:ℝ):ℂ):=by simp [q]
      rw [qr];apply Complex.ext <;> simp [h,Complex.mul_re,Complex.mul_im] <;> ring
    · push_cast
      simp [q]
      field_simp [dn];ring
  have realD : HasDerivAt (fun t : ℝ=>(t:ℂ)) 1 0:=Complex.ofRealCLM.hasDerivAt
  have num := (realD.mul_const h).const_add (q*z)
  have den := (realD.mul_const (u 2:ℂ)).const_add q
  change HasDerivAt (fun t : ℝ=>stereoCoord s (x+t • a)) (stereoVelocity s A z) 0
  simp_rw [point]
  convert num.div den (by simpa only [Complex.ofRealCLM_apply,Complex.ofReal_zero,zero_mul,add_zero] using qn) using 1
  change (d/2:ℝ) • (h-z*(u 2:ℂ))=_
  simp [Complex.real_smul,q]
  field_simp [dn];ring

/-- The coordinate is a left inverse of the inverse stereographic mark. -/
theorem stereo_coordinate_mark (s : Bool) (z : ℂ) : stereoCoord s (stereoMark s z)=z := by
  have d : stereoDen z≠0:=by unfold stereoDen;positivity
  have turn : poleTurn s (stereoMark s z)=
      ![2*z.re/stereoDen z,2*z.im/stereoDen z,(2-stereoDen z)/stereoDen z] := by
    cases s <;> ext i <;> fin_cases i <;> simp [stereoMark,poleTurn]
  rw [stereoCoord,turn]
  have den : (1:ℂ)+↑((2-stereoDen z)/stereoDen z)=2/(stereoDen z:ℂ):= by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr d]
  change (⟨_,_⟩:ℂ)/(1+↑((2-stereoDen z)/stereoDen z))=z
  rw [den,div_eq_iff (div_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr d)),
    ←Complex.ofReal_ofNat,←Complex.ofReal_div]
  apply Complex.ext <;> simp <;> ring

end
end Ericksen.Plane.Dilation
