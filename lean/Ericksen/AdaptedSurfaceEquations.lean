import Ericksen.RescaledLeafCompatibility
import Ericksen.DirectorLevelNormals
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
noncomputable section

/-- The unit normal determined by the cofactor of two coordinate tangents
equals the normalized transverse residual. This uses the actual signed volume
and the two tangent lengths, including a non-unit first tangent. -/
theorem normal_from_gram_volume {S T Z : V} {a b : ℝ} (pa : 0<a) (pb : 0<b)
    (ss : dot S S=a^2) (st : dot S T=0) (tt : dot T T=b^2)
    (det : dot (crossProduct S T) Z=1) :
    let n:=(a*b)⁻¹ • crossProduct S T
    dot S n=0 ∧ dot T n=0 ∧ dot n n=1 ∧
    (a*b) • (Z-(dot S Z/a^2) • S-(dot T Z/b^2) • T)=n := by
  intro n
  let W:=crossProduct S T
  have ort (v h : V) : dot v (crossProduct v h)=0 ∧ dot h (crossProduct v h)=0 := by
    constructor <;> simp [dot,Fin.sum_univ_three,cross_apply] <;> ring
  have sw : dot S W=0 := (ort S T).1
  have tw : dot T W=0 := (ort S T).2
  have ww : dot W W=(a*b)^2 := by
    calc
      _=dot S S*dot T T-dot S T^2 := by simp [W,dot,cross_apply,Fin.sum_univ_three];ring
      _=_ := by rw [ss,tt,st];ring
  have swap (v h : V) : dot v h=dot h v := by simp only [dot,mul_comm]
  let E : Fin 3→V:=![S,T,W]
  let d : V:=![a^2,b^2,(a*b)^2]
  have gram : gram E d := by
    intro i j;change dot (E i) (E j)=_;fin_cases i <;> fin_cases j <;>
      simp [E,d,ss,tt,ww,st,sw,tw,swap T S,swap W S,swap W T]
  have un : ∀ i,d i≠0 := by intro i;fin_cases i <;> simp [d,pa.ne',pb.ne']
  have de := ruler_expansion d E gram un Z
  have dt : dot Z W=1 := (swap Z W).trans det
  have ds (i : Fin 3) : rulerCoords d E Z i=dot (E i) Z/d i := by simp [rulerCoords,dot,mul_comm]
  simp only [Fin.sum_univ_three,ds,E,d,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    show dot W Z=1 from det,one_div] at de
  change (dot S Z/a^2) • S+(dot T Z/b^2) • T+(dot W Z/(a*b)^2) • W=Z at de
  rw [show dot W Z=1 from det,one_div] at de
  have s1 (r : ℝ) (v h : V) : dot (r • v) h=r*dot v h := smul_dotProduct ..
  have s2 (r : ℝ) (v h : V) : dot v (r • h)=r*dot v h := dotProduct_smul ..
  refine ⟨by change dot S ((a*b)⁻¹ • W)=_;rw [s2,sw,mul_zero],
    by change dot T ((a*b)⁻¹ • W)=_;rw [s2,tw,mul_zero],?_,?_⟩
  · change dot ((a*b)⁻¹ • W) ((a*b)⁻¹ • W)=_;rw [s1,s2,ww];field_simp [pa.ne',pb.ne'] <;> ring
  · have sub : Z-(dot S Z/a^2) • S-(dot T Z/b^2) • T=((a*b)^2)⁻¹ • W := by
      linear_combination (norm:=abel) -de
    rw [sub,smul_smul];change _=(a*b)⁻¹ • W
    congr 1;field_simp [pa.ne',pb.ne'] <;> ring

/-- On a fixed level the measured Gram entries, unit determinant, and
three Hessian contractions give the complete scaled immersion data. -/
theorem level_forms_of_bending {X : V → V} {G A D p b h : V → ℝ} {z : V} {L M : ℝ}
    (pl : 0<L) (pm : 0<M)
    (data : ∀ᶠ y in 𝓝 z,y 2=z 2 → let S:=pd 0 X y; let T:=pd 1 X y; let Z:=pd 2 X y
      let B:=adaptedBending X y (G y) (A y) (D y) (L*M*G y)
      0<G y ∧ (jac X y).det=1 ∧ dot S S=L^2 ∧ dot S T=0 ∧ dot T T=(M*G y)^2 ∧
      dot S Z=L^2*A y ∧ dot T Z=M^2*D y ∧ B 0 0=L^2*p y ∧ B 0 1=L*M*G y*b y ∧ B 1 1=(M*G y)^2*h y) :
    scaledLeafForms X (fun y=>(L*M*G y)⁻¹ • crossProduct (pd 0 X y) (pd 1 X y)) G p b h L M z := by
  filter_upwards [data] with y d
  intro level;obtain ⟨pg,vol,ss,st,tt,sz,tz,xx,xy,yy⟩:=d level
  have triple : dot (crossProduct (pd 0 X y) (pd 1 X y)) (pd 2 X y)=1 := by
    rw [←vol];simp [dot,cross_apply,jac,pd,Fin.sum_univ_three,Matrix.det_fin_three];ring
  obtain ⟨sn,tn,nn,n⟩:=normal_from_gram_volume pl (mul_pos pm pg) ss st tt triple
  rw [←mul_assoc] at sn tn nn n
  rw [sz,tz,show L^2*A y/L^2=A y by field_simp [pl.ne'],show M^2*D y/(M*G y)^2=D y/(G y)^2 by field_simp [pm.ne',pg.ne'] <;> ring] at n
  exact ⟨ss,st,tt,sn,tn,nn,n ▸ xx,n ▸ xy,n ▸ yy⟩

end
end Ericksen.Variable
