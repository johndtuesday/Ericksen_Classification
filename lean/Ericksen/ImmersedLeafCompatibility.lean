import Ericksen.MeasuredVariableShapes

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Repeated
noncomputable section

/-- First and second fundamental forms measured on an actual Euclidean map
in orthogonal semi-geodesic coordinates. N is its chosen unit normal. -/
def immersedLeafForms (X N : V→V) (G p b h : V→ℝ) (z : V) : Prop :=
  ∀ᶠ y in 𝓝 z,
    let S:=pd 0 X y;let T:=pd 1 X y;let n:=N y
    dot S S=1 ∧ dot S T=0 ∧ dot T T=G y^2 ∧ dot S n=0 ∧ dot T n=0 ∧ dot n n=1 ∧
    dot (pd 0 (pd 0 X) y) n=p y ∧ dot (pd 0 (pd 1 X) y) n=G y*b y ∧
    dot (pd 1 (pd 1 X) y) n=G y^2*h y

private theorem metric_weight_product {f g : V→ℝ} {z : V} (a : DifferentiableAt ℝ f z) (b : DifferentiableAt ℝ g z) (i : Fin 3) :
    pd i (fun y=>f y*g y) z=pd i f z*g z+f z*pd i g z:=by simp [pd,fderiv_mul a b];ring

/-- Cartesian Gauss and both Codazzi equations for an immersed level.
Only the measured first and second forms, Euclidean differentiability,
and positivity of the second coordinate length enter the hypotheses. -/
theorem immersed_leaf_compatibility {X N : V→V} {G p b h : V→ℝ} {z : V}
    (sX : ContDiffAt ℝ 3 X z) (sN : DifferentiableAt ℝ N z) (sG : ContDiffAt ℝ 2 G z)
    (sp : DifferentiableAt ℝ p z) (sb : DifferentiableAt ℝ b z) (sh : DifferentiableAt ℝ h z)
    (pg : 0<G z) (data : immersedLeafForms X N G p b h z) :
    G z*pd 0 b z+2*pd 0 G z*b z=pd 1 p z ∧
    G z*pd 0 h z=pd 1 b z+pd 0 G z*(p z-h z) ∧
    (p z*h z-b z^2)*G z= -pd 0 (pd 0 G) z := by
  let S:=pd 0 X;let T:=pd 1 X
  let A:=pd 0 S;let B:=pd 0 T;let C:=pd 1 T
  have sx (j : Fin 3) : ContDiffAt ℝ 2 (pd j X) z:=normal_pd_regular sX j
  have dx (i j : Fin 3) : DifferentiableAt ℝ (pd i (pd j X)) z:=(normal_pd_regular (k:=1) (sx j) i).differentiableAt (by decide)
  have dg:=sG.differentiableAt (by decide : (1:WithTop ℕ∞)≤2)
  have comm : pd 1 S =ᶠ[𝓝 z] B:=(sX.eventually (by decide)).mono fun y hy=>normal_pd_commute (hy.of_le (by decide)) 1 0
  have swap (v w : V) : dot v w=dot w v:=by simp only [dot,mul_comm]
  have jets {y : V} (sy : ContDiffAt ℝ 3 X y) (sg : DifferentiableAt ℝ G y) (d : immersedLeafForms X N G p b h y) :
      dot (A y) (S y)=0 ∧ dot (A y) (T y)=0 ∧ dot (B y) (S y)=0 ∧
      dot (B y) (T y)=G y*pd 0 G y ∧ dot (C y) (S y)= -G y*pd 0 G y ∧ dot (C y) (T y)=G y*pd 1 G y:=by
    have j₀ (i : Fin 3) : pd i (metricEntry X 0 0) y=0:=(pd_congr (g:=fun _=>1) (d.mono fun _ h=>h.1) i).trans (by simp [pd])
    have j₁ (i : Fin 3) : pd i (metricEntry X 1 1) y=2*G y*pd i G y:=by
      rw [pd_congr (g:=fun z=>G z*G z) (d.mono fun _ h=>by simpa only [pow_two] using h.2.2.1) i,metric_weight_product sg sg];ring
    have j₂ (i : Fin 3) : pd i (metricEntry X 0 1) y=0:=(pd_congr (g:=fun _=>0) (d.mono fun _ h=>h.2.1) i).trans (by simp [pd])
    have j₃ (i : Fin 3) : pd i (metricEntry X 1 0) y=0:=(pd_congr (g:=fun _=>0) (d.mono fun z h=>(swap _ _).trans h.2.1) i).trans (by simp [pd])
    have eq:=normal_first_kind (sy.of_le (by decide : (2:WithTop ℕ∞)≤3))
    dsimp [A,B,C,S,T]
    repeat' apply And.intro
    · have e:=eq 0 0 0;simp only [j₀,j₁,j₂,j₃] at e;linarith
    · have e:=eq 0 0 1;simp only [j₀,j₁,j₂,j₃] at e;linarith
    · have e:=eq 0 1 0;simp only [j₀,j₁,j₂,j₃] at e;linarith
    · have e:=eq 0 1 1;simp only [j₀,j₁,j₂,j₃] at e;linarith
    · have e:=eq 1 1 0;simp only [j₀,j₁,j₂,j₃] at e;linarith
    · have e:=eq 1 1 1;simp only [j₀,j₁,j₂,j₃] at e;linarith

  have nearby : ∀ᶠ y in 𝓝 z,dot (A y) (T y)=0 ∧ dot (B y) (T y)=G y*pd 0 G y:=by
    filter_upwards [sX.eventually (by decide),sG.eventually (by decide),data.eventually_nhds] with y x g d
    have j:=jets x (g.differentiableAt (by decide)) d
    exact ⟨j.2.1,j.2.2.2.1⟩
  obtain ⟨aS,aT,bS,bT,cS,cT⟩:=jets sX dg data
  obtain ⟨ss,st,tt,sn,tn,nn,an,bn,cn⟩:=data.self_of_nhds
  try dsimp only at ss st tt sn tn nn an bn cn
  have frame : gram ![S z,T z,N z] (![1,G z^2,1] : V):=by
    intro i j;fin_cases i <;> fin_cases j <;>
      first | exact ss | exact st | exact tt | exact sn | exact tn | exact nn |
              exact (swap _ _).trans st | exact (swap _ _).trans sn | exact (swap _ _).trans tn
  have nz (i : Fin 3) : (![1,G z^2,1] : V) i≠0:=by fin_cases i <;> simp [pg.ne']
  have expand (v w : V) : dot v w=dot v (S z)*dot (S z) w+dot v (T z)/G z^2*dot (T z) w+dot v (N z)*dot (N z) w:=by
    have e:=ruler_expansion _ _ frame nz v
    conv_lhs => arg 1;rw [←e]
    change dotProduct _ _=_
    simp only [Fin.sum_univ_three,add_dotProduct,smul_dotProduct,smul_eq_mul,rulerCoords,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_one,dot,dotProduct,Pi.add_apply,Pi.smul_apply];field_simp [pg.ne'];ring
  have normal (i : Fin 3) : dot (N z) (pd i N z)=0:=by
    have eq:=pd_congr (g:=fun _=>1) (data.mono fun _ j=>j.2.2.2.2.2.1) i
    rw [normal_pd_dot sN sN,swap (pd i N z)] at eq
    rw [show pd i (fun _ : V=>(1:ℝ)) z=0 from by simp [pd]] at eq;linarith
  have perp (i j : Fin 3) (e : (fun y=>dot (pd j X y) (N y)) =ᶠ[𝓝 z] fun _=>0) :
      dot (pd j X z) (pd i N z)= -dot (pd i (pd j X) z) (N z):=by
    have eq:=pd_congr e i
    rw [normal_pd_dot ((sx j).differentiableAt (by decide)) sN] at eq
    have zero : pd i (fun _ : V=>(0:ℝ)) z=0:=by simp [pd]
    rw [zero] at eq;linarith
  have s0:=perp 0 0 (data.mono fun _ j=>j.2.2.2.1)
  have s1:=perp 1 0 (data.mono fun _ j=>j.2.2.2.1)
  have t0:=perp 0 1 (data.mono fun _ j=>j.2.2.2.2.1)
  have t1:=perp 1 1 (data.mono fun _ j=>j.2.2.2.2.1)
  change dot (S z) (pd 0 N z)= -dot (A z) (N z) at s0
  change dot (T z) (pd 0 N z)= -dot (B z) (N z) at t0
  change dot (T z) (pd 1 N z)= -dot (C z) (N z) at t1
  have compat (W Z : V→V) (sw : ContDiffAt ℝ 2 W z) (dz : DifferentiableAt ℝ Z z) :
      pd 0 (fun y=>dot (pd 1 W y) (Z y)) z-pd 1 (fun y=>dot (pd 0 W y) (Z y)) z=
        dot (pd 1 W z) (pd 0 Z z)-dot (pd 0 W z) (pd 1 Z z):=by
    rw [normal_pd_dot ((normal_pd_regular (k:=1) sw 1).differentiableAt (by decide)) dz,
      normal_pd_dot ((normal_pd_regular (k:=1) sw 0).differentiableAt (by decide)) dz,normal_pd_commute sw 0 1];ring
  have replace (Z : V→V) : (fun y=>dot (pd 1 S y) (Z y)) =ᶠ[𝓝 z] fun y=>dot (B y) (Z y):=
    comm.mono fun y eq=>congrArg (dot · (Z y)) eq
  have one:=compat S N (sx 0) sN
  have two:=compat T N (sx 1) sN
  have ga:=compat S T (sx 0) ((sx 1).differentiableAt (by decide))
  rw [pd_congr ((replace N).trans (data.mono fun _ j=>j.2.2.2.2.2.2.2.1)) 0,
    pd_congr (g:=p) (data.mono fun _ j=>j.2.2.2.2.2.2.1) 1,comm.self_of_nhds] at one
  rw [pd_congr (g:=fun y=>G y^2*h y) (data.mono fun _ j=>j.2.2.2.2.2.2.2.2) 0,
    pd_congr (g:=fun y=>G y*b y) (data.mono fun _ j=>j.2.2.2.2.2.2.2.1) 1] at two
  rw [pd_congr ((replace T).trans (nearby.mono fun _ j=>j.2)) 0,pd_congr (g:=fun _=>0) (nearby.mono fun _ j=>j.1) 1,comm.self_of_nhds] at ga
  change _=dot (B z) (pd 0 N z)-dot (A z) (pd 1 N z) at one
  change _=dot (C z) (pd 0 N z)-dot (B z) (pd 1 N z) at two
  change _=dot (B z) (B z)-dot (A z) (C z) at ga
  rw [expand (B z),expand (A z),aS,aT,bS,bT,bn,an,normal,normal,t0,bn] at one
  rw [expand (C z),expand (B z),cS,cT,bS,bT,bn,cn,normal,normal,s0,t0,t1,an,bn,cn] at two
  rw [expand (B z),expand (A z),aS,aT,bS,bT,bn,an,swap (T z) (B z),bT,swap (N z) (B z),bn,swap (N z) (C z),cn] at ga
  have gg : pd 0 (fun y=>G y^2) z=2*G z*pd 0 G z:=by simp only [pow_two,metric_weight_product dg dg];ring
  rw [metric_weight_product dg sb] at one
  rw [metric_weight_product (dg.pow 2) sh,gg,metric_weight_product dg sb] at two
  rw [metric_weight_product dg ((normal_pd_regular (k:=1) sG 0).differentiableAt (by decide))] at ga
  have z0 : pd 1 (fun _ : V=>(0:ℝ)) z=0:=by simp [pd]
  rw [z0] at ga
  refine ⟨?_,?_,?_⟩
  · linear_combination (norm := field_simp [pg.ne'] <;> ring) one
  · linear_combination (norm := field_simp [pg.ne'] <;> ring) two/G z
  · linear_combination (norm := field_simp [pg.ne'] <;> ring) ga/G z

end
end Ericksen.Variable
