import Ericksen.VariableSurfaceComparison
open Set Filter Topology
namespace Ericksen.Variable
open Ericksen.Local Ericksen.Local.Cartesian
noncomputable section

/-- Factor a nonzero real symmetric rank-one shape matrix without choosing
a principal direction continuously between invariant levels. -/
theorem rank_one_shape_factors {p b h : ℝ} (vol : p*h=b^2) (ne : p≠0 ∨ h<0) :
    ∃ A B κ : ℝ,A^2+B^2=1 ∧ κ≠0 ∧ p=κ*A^2 ∧ b=κ*A*B ∧ h=κ*B^2 := by
  by_cases z : p=0
  · have zz : b=0:=by rw [z] at vol;nlinarith [sq_nonneg b]
    exact ⟨0,1,h,by norm_num,((ne.resolve_left (not_not.mpr z))).ne,by simp [z],by simp [zz],by simp⟩
  · let R:=Real.sqrt (p^2+b^2)
    have pos : 0<p^2+b^2:=by nlinarith [sq_pos_of_ne_zero z,sq_nonneg b]
    have nz : R≠0:=(Real.sqrt_pos.mpr pos).ne'
    have sq : R^2=p^2+b^2:=Real.sq_sqrt pos.le
    have rate : p+h≠0:=by
      intro e
      exact pos.ne' (by linear_combination p*e-vol)
    refine ⟨p/R,b/R,p+h,?_,rate,?_,?_,?_⟩ <;> field_simp [nz]
    · linear_combination -sq
    · linear_combination p*sq-p*vol
    · linear_combination b*sq-b*vol
    · linear_combination h*sq+p*vol

private theorem rect_constant {U T : Set ℝ} (ou : IsOpen U) (cu : IsPreconnected U)
    (ot : IsOpen T) (ct : IsPreconnected T) {f : ℝ→ℝ→V}
    (d : ∀ s∈U,∀ t∈T,HasDerivAt (fun k=>f k t) 0 s ∧ HasDerivAt (f s) 0 t)
    {s t v w : ℝ} (hs : s∈U) (ht : t∈T) (hv : v∈U) (hw : w∈T) : f s t=f v w := by
  apply Eq.trans (b:=f v t)
  · exact ou.is_const_of_deriv_eq_zero cu (fun k hk=>(d k hk t ht).1.differentiableAt.differentiableWithinAt) (fun k hk=>(d k hk t ht).1.deriv) hs hv
  · exact ot.is_const_of_deriv_eq_zero ct (fun k hk=>(d v hv k hk).2.differentiableAt.differentiableWithinAt) (fun k hk=>(d v hv k hk).2.deriv) ht hw

/-- The Cartesian position columns and Euclidean frame derivatives on a
constant-metric level. The entries p, b, h are the orthonormal shape readings.
The second coordinate has length G. -/
def cylinderFrameReadings (U T : Set ℝ) (G p b h : ℝ) (X e f n : ℝ→ℝ→V) : Prop :=
  ∀ s∈U,∀ t∈T,
    let E:=e s t;let F:=f s t;let N:=n s t
    dot E E=1 ∧ dot F F=1 ∧ dot E F=0 ∧ dot N N=1 ∧ dot E N=0 ∧ dot F N=0 ∧
    HasDerivAt (fun k=>X k t) E s ∧ HasDerivAt (X s) (G • F) t ∧
    HasDerivAt (fun k=>e k t) (p • N) s ∧ HasDerivAt (e s) ((G*b) • N) t ∧
    HasDerivAt (fun k=>f k t) (b • N) s ∧ HasDerivAt (f s) ((G*h) • N) t ∧
    HasDerivAt (fun k=>n k t) ((-p) • E-b • F) s ∧ HasDerivAt (n s) ((-G*b) • E-(G*h) • F) t

/-- A measured rank-one leaf and all its regular parallel offsets lie on
circular cylinders with one fixed Cartesian axis. The displayed affine axial
coordinate applies to the entire rectangle, for every signed normal offset. -/
theorem measured_cylinder_axis {U T : Set ℝ} (ou : IsOpen U) (cu : IsPreconnected U)
    (ot : IsOpen T) (ct : IsPreconnected T) {G p b h : ℝ} {X e f n : ℝ→ℝ→V}
    (vol : p*h=b^2) (ne : p≠0 ∨ h<0) (frame : cylinderFrameReadings U T G p b h X e f n)
    {s t : ℝ} (hs : s∈U) (ht : t∈T) :
    ∃ (Z C : V) (A B κ : ℝ),dot Z Z=1 ∧ κ≠0 ∧ A^2+B^2=1 ∧
      ∀ v∈U,∀ w∈T,dot Z (n v w)=0 ∧ dot (n v w) (n v w)=1 ∧ ∀ ρ : ℝ,
        X v w+ρ • n v w=C+(-B*(v-s)+G*A*(w-t)) • Z+(ρ-κ⁻¹) • n v w := by
  obtain ⟨A,B,κ,unit,nz,rfl,rfl,rfl⟩:=rank_one_shape_factors vol ne
  let axis:=fun v w=>(-B) • e v w+A • f v w
  let Z:=axis s t
  have fixed {v w} (hv : v∈U) (hw : w∈T) : axis v w=Z:=by
    apply rect_constant ou cu ot ct _ hv hw hs ht
    intro i hi j hj
    obtain ⟨_,_,_,_,_,_,_,_,ex,ey,fx,fy,_,_⟩:=frame i hi j hj
    constructor
    · apply ((ex.const_smul (-B)).add (fx.const_smul A)).congr_deriv
      ext k;simp [Pi.smul_apply];ring
    · apply ((ey.const_smul (-B)).add (fy.const_smul A)).congr_deriv
      ext k;simp [Pi.smul_apply];ring
  let C:=X s t+κ⁻¹ • n s t
  let mid:=fun v w=>X v w+κ⁻¹ • n v w-(-B*v+G*A*w) • Z
  have midfix {v w} (hv : v∈U) (hw : w∈T) : mid v w=mid s t:=by
    apply rect_constant ou cu ot ct _ hv hw hs ht
    intro i hi j hj
    obtain ⟨_,_,_,_,_,_,xx,xy,_,_,_,_,nx,ny⟩:=frame i hi j hj
    have xjet : HasDerivAt (fun k : ℝ=>-B*k+G*A*j) (-B) i:=by simpa using (((hasDerivAt_id i).const_mul (-B)).add_const (G*A*j))
    have yjet : HasDerivAt (fun k : ℝ=>-B*i+G*A*k) (G*A) j:=by simpa using (((hasDerivAt_id j).const_mul (G*A)).const_add (-B*i))
    constructor
    · apply (((xx.add (nx.const_smul κ⁻¹)).sub (xjet.smul_const Z))).congr_deriv
      rw [←fixed hi hj];ext k;simp [axis,Pi.smul_apply];field_simp [nz];linear_combination -κ*e i j k*unit
    · apply (((xy.add (ny.const_smul κ⁻¹)).sub (yjet.smul_const Z))).congr_deriv
      rw [←fixed hi hj];ext k;simp [axis,Pi.smul_apply];field_simp [nz];linear_combination -G*κ*f i j k*unit
  obtain ⟨ee,ff,ef,_,_,_,_⟩:=frame s hs t ht
  have sym : dot (f s t) (e s t)=0:=by simpa [dot,mul_comm] using ef
  have unitZ : dot Z Z=1:=by
    change dot ((-B) • e s t+A • f s t) ((-B) • e s t+A • f s t)=1
    simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,add_mul] at *
    simp only [Fin.sum_univ_three] at *
    linear_combination B^2*ee+A^2*ff-A*B*ef-A*B*sym+unit
  refine ⟨Z,C,A,B,κ,unitZ,nz,unit,fun v hv w hw=>?_⟩
  obtain ⟨_,_,_,nn,en,fn',_⟩:=frame v hv w hw
  refine ⟨?_,nn,fun ρ=>?_⟩
  · rw [←fixed hv hw];simp only [axis,dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three] at *
    linear_combination -B*en+A*fn'
  · have freeze:=midfix hv hw
    ext k;have eq:=congrFun freeze k
    simp only [mid,C,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at eq ⊢
    linear_combination eq

end
end Ericksen.Variable
