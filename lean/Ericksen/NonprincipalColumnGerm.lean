import Ericksen.BorderedMetric
import Ericksen.CenteredRotationFlow

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- A nonprincipal column admits two coordinates with nonzero minor.
The zero direction is automatically excluded for a matrix column. -/
theorem nonprincipal_column_minor (M : Mat) (u : V)
    (np : ¬ ∃ a : ℝ,M.mulVec u=a • u) :
    ∃ i j : Fin 3,u i*(M.mulVec u) j≠u j*(M.mulVec u) i := by
  by_contra! allzero
  apply np
  by_cases z : u=0
  · exact ⟨0,by simp [z]⟩
  obtain ⟨i,hi⟩ : ∃ i,u i≠0:=by
    by_contra! h;exact z (funext h)
  refine ⟨(M.mulVec u) i/u i,?_⟩
  ext j
  change (M.mulVec u) j=(M.mulVec u) i/u i*u j
  field_simp [hi]; linarith only [allzero i j]

/-- Nonprincipality at one point persists on an open neighborhood for a
continuous matrix and a continuous direction, even if other directions vanish. -/
theorem nonprincipal_column_open {T : V → Mat} {Y : V → V} {x : V}
    (ct : ContinuousAt T x) (cy : ContinuousAt Y x)
    (np : ¬ ∃ a : ℝ,(T x).mulVec (Y x)=a • Y x) :
    ∀ᶠ y in 𝓝 x,¬ ∃ a : ℝ,(T y).mulVec (Y y)=a • Y y := by
  obtain ⟨i,j,m⟩:=nonprincipal_column_minor _ _ np
  let b:=fun y=>(T y).mulVec (Y y)
  have cb (k : Fin 3) : ContinuousAt (fun y=>b y k) x:=by
    have c (l : Fin 3):= (continuousAt_pi.mp (continuousAt_pi.mp ct k) l).mul (continuousAt_pi.mp cy l)
    simpa only [b,mulVec,dotProduct,Fin.sum_univ_three] using ((c 0).add (c 1)).add (c 2)
  have near:=(((continuousAt_pi.mp cy i).mul (cb j)).sub ((continuousAt_pi.mp cy j).mul (cb i))).eventually_ne (sub_ne_zero.mpr m)
  filter_upwards [near] with y h
  rintro ⟨a,e⟩
  apply h;apply sub_eq_zero.mpr;change Y y i*((T y).mulVec (Y y)) j=Y y j*((T y).mulVec (Y y)) i
  rw [e];simp only [Pi.smul_apply,smul_eq_mul];ring

/-- A continuous one-parameter germ of symmetric tensors is constant when
its nonprincipal column, trace pair and determinant are all fixed. This
includes the zero value of the signed horizontal off-diagonal entry. -/
theorem nonprincipal_arc_constant (C : ℝ → Mat) (u : V) (ct : ContinuousAt C 0)
    (np : ¬∃ a : ℝ,(C 0).mulVec u=a • u)
    (data : ∀ᶠ t in 𝓝 (0:ℝ),(C t).transpose=C t ∧
      (C t).mulVec u=(C 0).mulVec u ∧ tracePair (C t)=tracePair (C 0) ∧ (C t).det=(C 0).det) :
    C =ᶠ[𝓝 0] fun _=>C 0 := by
  let w:=(C 0).mulVec u
  have nu : u≠0:=by rintro rfl;exact np ⟨0,by simp⟩
  have nn : dotProduct u u≠0:=dotProduct_self_eq_zero.not.mpr nu
  let k:=dotProduct w u/dotProduct u u
  let h:=w-k • u
  have split : w=h+k • u:=by simp [h]
  have nh : h≠0:=fun z=>np ⟨k,sub_eq_zero.mp z⟩
  have ort : dot h u=0:=by
    change dotProduct (w-k • u) u=0
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul];dsimp only [k];field_simp
  let family:=fun y : V=>C (y 0)
  have tm : Tendsto (fun y : V=>y 0) (𝓝 0) (𝓝 (0:ℝ)):=(continuous_apply 0).continuousAt.tendsto
  have cfamily : ContinuousAt family 0:=ct.tendsto.comp tm
  have ff:=fixed_nonprincipal_column (C:=family) (x:=(0:V)) nu nh ort cfamily
    ((tm.eventually data).mono fun y hy=>⟨hy.1,hy.2.1.trans split,hy.2.2⟩)
  have line : Tendsto (fun t : ℝ=>t • basisVector 0) (𝓝 0) (𝓝 (0:V)):=by
    simpa using (continuousAt_id.smul (continuousAt_const (y:=basisVector 0))).tendsto (x:=(0:ℝ))
  filter_upwards [line.eventually ff] with t ht
  simpa [family,basisVector] using ht

end
end Ericksen.Plane.Dilation
