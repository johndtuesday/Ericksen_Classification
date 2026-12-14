import Ericksen.PoleSpectralAlgebra
import Ericksen.NullPencilJets
namespace Ericksen.OneTwist
open Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- Principal unit-component reading of a Cartesian basis vector, evaluated
using the actual inverse of the centered chart. -/
def poleInverseRow (L : Fin 3 → V → ℝ) (K : PartialHomeomorph V V) (m : Fin 3) (z : V) (k : Fin 2) :=
  netLapse L m (K.symm z)*nullInverseColumn K k.succ z m

/-- The signed clock-normalized components of the physical lapse gradient. -/
def poleLapseComponent (L : Fin 3 → V → ℝ) (n k : Fin 3) (e : ℝ) (h : ℝ → ℝ) (y : V) :=
  netLapseForm L n k y/(e*h (y n))

/-- Solve the two moving-chart differential rows with their signed norm.
This inversion does not divide by either individual gradient component. -/
theorem pole_solve_spatial_rows {s t e h g A B u v x z : ℝ} (ne : e≠0) (nh : h≠0)
    (norm : s*A^2+t*B^2=e*h^2) (first : x*h=A*u+B*v) (second : z*(g*h)= -t*B*u+s*A*v) :
    u=s*(A/(e*h))*x-g*(B/(e*h))*z ∧ v=t*(B/(e*h))*x+g*(A/(e*h))*z := by
  constructor <;> apply mul_right_cancel₀ nh <;> field_simp [ne,nh]
  · linear_combination -u*norm-s*A*first+B*second
  · linear_combination -v*norm-t*B*first-A*second

/-- On the developed neighborhood the two actual inverse coframe rows are
given by the normalized lapse components. They are signed orthogonal with
squared lengths equal to the original principal gaps. -/
theorem pole_measured_inverse_rows {t p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V}
    (chart : centeredPoleChart L t X n i j p e f g h T K) :
    ∀ᶠ z in 𝓝 (K p),
      let a:=poleInverseRow L K i z
      let b:=poleInverseRow L K j z
      let u:=poleLapseComponent L n i e h (K.symm z)
      let v:=poleLapseComponent L n j e h (K.symm z)
      a= ![t i*u,-g*v] ∧ b= ![t j*v,g*u] ∧
      e*a 0^2+f*a 1^2=t i ∧ e*b 0^2+f*b 1^2=t j ∧ e*a 0*b 0+f*a 1*b 1=0 := by
  have inverse:=centered_pole_inverse_tangents chart
  obtain ⟨_,src,_,back,se,_,pg,prod,_,_,time,rows⟩:=chart
  have lim : Tendsto K.symm (𝓝 (K p)) (𝓝 p) := by simpa only [K.left_inv src] using back.continuousAt.tendsto
  have ne : e≠0 := by intro h;rw [h] at se;norm_num at se
  filter_upwards [inverse,lim.eventually (rows.and (((continuous_apply n).continuousAt (x:=p)).tendsto.eventually time))] with z inv data
  intro a b u v
  let y:=K.symm z
  have norm : t i*netLapseForm L n i y^2+t j*netLapseForm L n j y^2=e*h (y n)^2 := data.1.2.1
  have nh : h (y n)≠0:=data.2.1.ne'
  have solve (k : Fin 2) :
      a k=t i*u*(basisVector k.succ 1)-g*v*(basisVector k.succ 2) ∧
      b k=t j*v*(basisVector k.succ 1)+g*u*(basisVector k.succ 2) := by
    let w:=nullInverseColumn K k.succ z
    obtain ⟨vn,hit⟩:=inv.2 (basisVector k.succ) (by simp [basisVector,Ne.symm (Fin.succ_ne_zero k)])
    have row:=(data.1.2.2.2.2 w vn).1
    change fderiv ℝ (K : V → V) (K.symm z) w=basisVector k.succ at hit
    rw [hit] at row
    have rx:=congrFun row 1
    have rz:=congrFun row 2
    exact pole_solve_spatial_rows ne nh norm ((eq_div_iff nh).mp rx) ((eq_div_iff (mul_ne_zero pg.ne' nh)).mp rz)
  have ar : a= ![t i*u,-g*v] := by
    funext k
    have pair := (solve k).1
    fin_cases k <;> simpa [basisVector] using pair
  have br : b= ![t j*v,g*u] := by
    funext k
    have pair := (solve k).2
    fin_cases k <;> simpa [basisVector] using pair
  refine ⟨ar,br,?_⟩
  rw [ar,br]
  apply pole_inverse_gram se prod
  dsimp only [u,v,poleLapseComponent]
  rw [div_pow,div_pow,mul_pow,se,one_mul]
  field_simp [nh]
  exact norm

end
end Ericksen.OneTwist
