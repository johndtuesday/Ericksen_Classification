import Ericksen.InvariantRankProfiles

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The mixed Cartesian derivative of a centered quadratic stress entry
only uses the two invariant differentials and the value of the tensor.
Terms involving derivatives of that tensor vanish exactly at the center. -/
theorem centered_entry_second_reading {u v b:V→ℝ} {z:V} (su:ContDiffAt ℝ ∞ u z)
    (sv:ContDiffAt ℝ ∞ v z) (sb:ContDiffAt ℝ ∞ b z) (uz:u z=0) (vz:v z=0) (i j:Fin 3) :
    pd i (pd j (fun x=>u x*v x*b x)) z=(pd i u z*pd j v z+pd j u z*pd i v z)*b z := by
  have d {f:V→ℝ} (s:ContDiffAt ℝ ∞ f z):∀ᶠ x in 𝓝 z,DifferentiableAt ℝ f x:=
    ((s.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide)).mono fun _ h=>h.differentiableAt (by decide)
  have first:pd j (fun x=>u x*v x*b x) =ᶠ[𝓝 z] (fun x=>(pd j u x*v x+u x*pd j v x)*b x+u x*v x*pd j b x):=by
    filter_upwards [d su,d sv,d sb] with x du dv db
    have der:=((du.hasFDerivAt.mul dv.hasFDerivAt).mul db.hasFDerivAt).fderiv
    unfold pd;rw [der];simp;ring
  rw [pd_congr first i]
  have du:= (su.differentiableAt (by simp)).hasFDerivAt
  have dv:= (sv.differentiableAt (by simp)).hasFDerivAt
  have db:= (sb.differentiableAt (by simp)).hasFDerivAt
  have pu:= ((pd_smooth su j).differentiableAt (by simp)).hasFDerivAt
  have pv:= ((pd_smooth sv j).differentiableAt (by simp)).hasFDerivAt
  have pb:= ((pd_smooth sb j).differentiableAt (by simp)).hasFDerivAt
  have der:=((((pu.mul dv).add (du.mul pv)).mul db).add ((du.mul dv).mul pb)).fderiv
  unfold pd at *;rw [der];simp [uz,vz];ring

/-- The Cartesian derivative of a row divergence at a centered product
of two scalar fields, evaluated directly in physical coordinates. -/
theorem centered_divergence_reading {u v:V→ℝ} {B:V→Mat} {z:V} (su:ContDiffAt ℝ ∞ u z)
    (sv:ContDiffAt ℝ ∞ v z) (sb:∀ i j,ContDiffAt ℝ ∞ (fun x=>B x i j) z)
    (uz:u z=0) (vz:v z=0) (i k:Fin 3) :
    pd k (fun y=>divergence (fun x=>(u x*v x) • B x) y i) z =
      pd k u z*(B z).mulVec (invariantGradient v z) i+
      pd k v z*(B z).mulVec (invariantGradient u z) i := by
  let f (j:Fin 3) (x:V):=u x*v x*B x i j
  have sm (j:Fin 3):ContDiffAt ℝ ∞ (pd j (f j)) z:=pd_smooth ((su.mul sv).mul (sb i j)) j
  change fderiv ℝ (fun y=>∑ j,pd j (f j) y) z (basisVector k)=_
  rw [fderiv_sum (fun j _=>(sm j).differentiableAt (by simp)),ContinuousLinearMap.sum_apply]
  change (∑ j,pd k (pd j (f j)) z)=_
  simp only [f,centered_entry_second_reading su sv (sb i _) uz vz]
  simp [invariantGradient,mulVec,dotProduct,Fin.sum_univ_three];ring
end
end Ericksen.Variable
