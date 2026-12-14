import Ericksen.SphereIndexLocalization

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Set Filter Topology Matrix

/-- Signed height in the coordinates of a chosen hemisphere. -/
def stereoHeight (s : Bool) (x : V) : ℝ := poleTurn s x 2

private theorem twice (s : Bool) (v : V) : poleTurn s (poleTurn s v)=v := by
  cases s <;> ext i <;> fin_cases i <;> simp [poleTurn]

/-- Signed height is positive exactly in the open stereographic unit disk
and is zero on its rim. -/
theorem stereo_height_sign (s : Bool) (z : ℂ) :
    (0<stereoHeight s (stereoMark s z) ↔ ‖z‖<1) ∧
    (stereoHeight s (stereoMark s z)=0 ↔ ‖z‖=1) := by
  have d : 0<stereoDen z:=by unfold stereoDen;positivity
  have sq : stereoDen z=1+‖z‖^2:=by rw [Complex.sq_norm,Complex.normSq_apply];unfold stereoDen;ring
  have h : stereoHeight s (stereoMark s z)=(2-stereoDen z)/stereoDen z:=by
    simp [stereoHeight,stereoMark,twice]
  rw [h,div_pos_iff_of_pos_right d,div_eq_zero_iff,or_iff_left d.ne',sq]
  constructor
  · rw [←sq_lt_one_iff₀ (norm_nonneg z)];constructor <;> intro h <;> linarith
  · constructor
    · intro h;nlinarith only [h,norm_nonneg z]
    · intro h;rw [h];norm_num

/-- Every physical unit point with nonnegative signed height is recovered
by its stereographic coordinate. This includes the pole and the equator. -/
theorem stereo_mark_coordinate (s : Bool) (x : V) (unit : dot x x=1) (side : 0≤stereoHeight s x) :
    stereoMark s (stereoCoord s x)=x := by
  let u:=poleTurn s x
  let z:=stereoCoord s x
  have hu : u 0^2+u 1^2+u 2^2=1 := by
    cases s <;> simpa [u,poleTurn,dot,Fin.sum_univ_three,pow_two] using unit
  have pos : 0<1+u 2:=by change 0≤u 2 at side;linarith
  have coords : z.re=u 0/(1+u 2) ∧ z.im=u 1/(1+u 2) := by
    have h : z=(⟨u 0,u 1⟩:ℂ)/((1+u 2:ℝ):ℂ):=by simp [z,stereoCoord,u]
    rw [h];simp only [Complex.div_ofReal_re,Complex.div_ofReal_im, and_self]
  have den : stereoDen z=2/(1+u 2) := by
    rw [stereoDen,coords.1,coords.2]
    field_simp [pos.ne'];nlinarith only [hu]
  have read : ![2*z.re/stereoDen z,2*z.im/stereoDen z,(2-stereoDen z)/stereoDen z]=u := by
    ext j;fin_cases j <;> simp [den,coords.1,coords.2] <;> field_simp [pos.ne'] <;> ring
  change poleTurn s _=x
  rw [read];exact twice s x

/-- Unit points in the open hemisphere have coordinates strictly inside
the disk. Together the inverse identities give a bijection there. -/
theorem stereo_coord_interior (s : Bool) (x : V) (unit : dot x x=1) (side : 0<stereoHeight s x) :
    ‖stereoCoord s x‖<1 :=
  (stereo_height_sign s _).1.mp ((stereo_mark_coordinate s x unit side.le).symm ▸ side)

end
end Ericksen.Plane.Dilation
