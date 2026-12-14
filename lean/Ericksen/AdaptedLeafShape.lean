import Ericksen.VariableSurfaceComparison
import Ericksen.NormalChartCalculus

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Repeated
noncomputable section

/-- Five entries of the Gram matrix of the actual Euclidean development.
The two positive metric weights depend only on the third coordinate.
The sixth entry is unnecessary for the Hessian contraction. -/
def adaptedLeafGram (X : V→V) (G A D : V→ℝ) (l m : ℝ→ℝ) (z : V) : Prop :=
  ∀ᶠ y in 𝓝 z,metricEntry X 0 0 y=l (y 2) ∧ metricEntry X 0 1 y=0 ∧
    metricEntry X 1 1 y=m (y 2)*G y^2 ∧ metricEntry X 0 2 y=l (y 2)*A y ∧
    metricEntry X 1 2 y=m (y 2)*D y

/-- Contracting the actual Cartesian Hessian of the immersion with the
normal written in the adapted tangent basis. The signed factor is the normal
normalization supplied by the selected ruler. -/
def adaptedBending (X : V→V) (z : V) (G A D ν : ℝ) (i j : Fin 3) : ℝ :=
  dot (pd i (pd j X) z) (ν • (pd 2 X z-A • pd 0 X z-(D/G^2) • pd 1 X z))

/-- The three normal Hessian contractions in B.10 from measured Gram entries
on a neighborhood, including the derivatives of both transverse metric weights. -/
theorem adapted_bending_from_gram {X : V→V} {G A D : V→ℝ} {l m : ℝ→ℝ} {z : V}
    (sx : ContDiffAt ℝ 2 X z) (sg : DifferentiableAt ℝ G z) (sa : DifferentiableAt ℝ A z)
    (sd : DifferentiableAt ℝ D z) (sl : DifferentiableAt ℝ l (z 2)) (sm : DifferentiableAt ℝ m (z 2))
    (pg : 0<G z) (measure : adaptedLeafGram X G A D l m z) (ν : ℝ) :
    let L:=l (z 2);let M:=m (z 2);let B:=adaptedBending X z (G z) (A z) (D z) ν
    2*B 0 0=ν*(2*L*pd 0 A z-deriv l (z 2)) ∧
    2*B 0 1=ν*(M*pd 0 D z+L*pd 1 A z-2*M*D z*pd 0 G z/G z) ∧
    2*B 1 1=ν*(2*M*pd 1 D z-deriv m (z 2)*G z^2-2*M*G z*pd 2 G z+
      2*A z*M*G z*pd 0 G z-2*M*D z*pd 1 G z/G z) := by
  dsimp only
  have proj:= (ContinuousLinearMap.proj (2:Fin 3) : V→L[ℝ]ℝ).hasFDerivAt (x:=z)
  have coord {f : ℝ→ℝ} (d : DifferentiableAt ℝ f (z 2)) (i : Fin 3) :
      pd i (fun y : V=>f (y 2)) z=(if i=2 then deriv f (z 2) else 0):=by
    change fderiv ℝ (f ∘ (ContinuousLinearMap.proj (2:Fin 3) : V→L[ℝ]ℝ)) z (basisVector i)=_
    rw [fderiv_comp z d proj.differentiableAt,ContinuousLinearMap.comp_apply,proj.fderiv]
    by_cases h : i=2
    · subst i;simp [basisVector,deriv_fderiv]
    · simp [basisVector,h,Ne.symm h]
  have times {f g : V→ℝ} (df : DifferentiableAt ℝ f z) (dg : DifferentiableAt ℝ g z) (i : Fin 3) :
      pd i (fun y=>f y*g y) z=pd i f z*g z+f z*pd i g z:=by
    simp [pd,fderiv_mul df dg];ring
  have sym (i j k : Fin 3) : pd k (metricEntry X i j) z=pd k (metricEntry X j i) z:=by
    apply pd_congr;exact Filter.Eventually.of_forall fun y=>show dot (pd i X y) (pd j X y)=dot (pd j X y) (pd i X y) from by simp only [dot,mul_comm]
  have Ladd : DifferentiableAt ℝ (fun y : V=>l (y 2)) z:=sl.comp z proj.differentiableAt
  have Madd : DifferentiableAt ℝ (fun y : V=>m (y 2)) z:=sm.comp z proj.differentiableAt
  have j00 (k : Fin 3) : pd k (metricEntry X 0 0) z=if k=2 then deriv l (z 2) else 0:=by
    have eq : metricEntry X 0 0 =ᶠ[𝓝 z] fun y=>l (y 2):=measure.mono fun _ v=>by simpa only [pow_two] using v.1
    rw [pd_congr eq];exact coord sl k
  have j01 (k : Fin 3) : pd k (metricEntry X 0 1) z=0:=by
    have eq : metricEntry X 0 1 =ᶠ[𝓝 z] fun y=>0:=measure.mono fun _ v=>by simpa only [pow_two] using v.2.1
    rw [pd_congr eq];simp [pd]
  have j02 (k : Fin 3) : pd k (metricEntry X 0 2) z=(if k=2 then deriv l (z 2) else 0)*A z+l (z 2)*pd k A z:=by
    have eq : metricEntry X 0 2 =ᶠ[𝓝 z] fun y=>l (y 2)*A y:=measure.mono fun _ v=>by simpa only [pow_two] using v.2.2.2.1
    rw [pd_congr eq];rw [times Ladd sa,coord sl]
  have j11 (k : Fin 3) : pd k (metricEntry X 1 1) z=(if k=2 then deriv m (z 2) else 0)*(G z*G z)+m (z 2)*(pd k G z*G z+G z*pd k G z):=by
    have eq : metricEntry X 1 1 =ᶠ[𝓝 z] fun y=>m (y 2)*(G y*G y):=measure.mono fun _ v=>by simpa only [pow_two] using v.2.2.1
    rw [pd_congr eq];rw [times Madd (sg.mul sg),coord sm,times sg sg]
  have j12 (k : Fin 3) : pd k (metricEntry X 1 2) z=(if k=2 then deriv m (z 2) else 0)*D z+m (z 2)*pd k D z:=by
    have eq : metricEntry X 1 2 =ᶠ[𝓝 z] fun y=>m (y 2)*D y:=measure.mono fun _ v=>by simpa only [pow_two] using v.2.2.2.2
    rw [pd_congr eq];rw [times Madd sd,coord sm]

  have contract (i j : Fin 3) : 2*adaptedBending X z (G z) (A z) (D z) ν i j =
      ν*((pd i (metricEntry X j 2) z+pd j (metricEntry X i 2) z-pd 2 (metricEntry X i j) z)
      -A z*(pd i (metricEntry X j 0) z+pd j (metricEntry X i 0) z-pd 0 (metricEntry X i j) z)
      -D z/G z^2*(pd i (metricEntry X j 1) z+pd j (metricEntry X i 1) z-pd 1 (metricEntry X i j) z)):=by
    rw [←normal_first_kind sx,←normal_first_kind sx,←normal_first_kind sx]
    unfold adaptedBending dot
    simp only [Fin.sum_univ_three,Pi.smul_apply,Pi.sub_apply,smul_eq_mul];ring
  have z2 : (0:Fin 3)≠2:=by decide
  have o2 : (1:Fin 3)≠2:=by decide
  constructor
  · rw [contract];simp only [j00,j01,j02,z2,o2,if_false,if_true];ring
  constructor
  · rw [contract,sym 1 0 0];simp only [j00,j01,j11,j02,j12,z2,o2,if_false,if_true];field_simp [pg.ne'];ring
  · rw [contract,sym 1 0 1];simp only [j00,j01,j11,j02,j12,z2,o2,if_false,if_true];field_simp [pg.ne'];ring

end
end Ericksen.Variable
