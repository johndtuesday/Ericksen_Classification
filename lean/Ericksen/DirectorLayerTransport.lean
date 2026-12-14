import Ericksen.PhysicalDirectorHelices
import Ericksen.PressureCylindricalDivergence
import Ericksen.MaterialRulerGerm
namespace Ericksen.Variable
open Set Filter Topology Metric Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
open scoped ContDiff
noncomputable section

/-- On a Euclidean parallel foliation, a divergence-free unit tangent
director with normal acceleration has normal derivative in every tangent
direction. The third term in the Cartesian trace uses straightness of
the normal field. -/
theorem tangent_director_parallel {m n : V → V} {x : V} {q : ℝ}
    (dm : DifferentiableAt ℝ m x) (dn : DifferentiableAt ℝ n x)
    (meas : ∀ᶠ y in 𝓝 x,dot (m y) (m y)=1 ∧ dot (m y) (n y)=0)
    (unit : dot (n x) (n x)=1) (normal : fderiv ℝ n x (n x)=0)
    (div : (jac m x).trace=0) (acc : fderiv ℝ m x (m x)=q • n x) :
    ∀ v : V,dot v (n x)=0 → ∃ a : ℝ,fderiv ℝ m x v=a • n x := by
  let M:=m x;let N:=n x;let T:=crossProduct N M
  let E : Mat:=![M,T,N]
  have mm : dot M M=1:=meas.self_of_nhds.1
  have mn : dot M N=0:=meas.self_of_nhds.2
  obtain ⟨mt,nt,tt,_⟩:=director_frame_metric (m:=M) (g:=N) mm mn
  have sw (a b : V) : dot a b=dot b a:=dotProduct_comm ..
  have ort : gram E (fun _=>1):=by
    intro i j;fin_cases i <;> fin_cases j <;>
      first | exact mm | exact mn | exact mt | exact tt.trans unit | exact unit | exact nt |
        exact (sw _ _).trans mt | exact (sw _ _).trans mn | exact (sw _ _).trans nt
  let J:=fderiv ℝ m x
  have j (v : V) : dot (J v) M=0:=by
    have eq : (fun y=>dot (m y) (m y)) =ᶠ[𝓝 x] fun _=>(1:ℝ):=meas.mono fun _ h=>h.1
    have k:=DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) v;rw [fderiv_const] at k;change _=0 at k
    have d:=Ericksen.Tilt.dot_derivative (fun _=>v) m m dm dm
    change fderiv ℝ _ x v=dot (J v) M+dot M (J v) at d
    rw [sw M (J v)] at d;linarith
  have jN : dot (J N) N=0:=by
    have eq : (fun y=>dot (m y) (n y)) =ᶠ[𝓝 x] fun _=>(0:ℝ):=meas.mono fun _ h=>h.2
    have k:=DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) N;rw [fderiv_const] at k;change _=0 at k
    have d:=Ericksen.Tilt.dot_derivative (fun _=>N) m n dm dn
    change fderiv ℝ _ x N=dot (J N) N+dot M (fderiv ℝ n x (n x)) at d
    rw [normal,show dot M 0=0 from dotProduct_zero _ ,add_zero] at d;exact d.symm.trans k
  have trace:=CylinderModes.pressure_divergence_in_ruler dm E (mul_eq_one_comm.mp ((CylinderModes.gram_unit_matrix E).mp ort))
  change (chartJac m x).trace=_ at trace
  rw [chartJac_eq dm,div,Fin.sum_univ_three] at trace
  change 0=dot M (J M)+dot T (J T)+dot N (J N) at trace
  rw [sw M (J M),sw T (J T),sw N (J N),j,jN,zero_add,add_zero] at trace
  have jt:=ruling_frame_expansion ort (J T)
  change J T=dot (J T) M • M+dot (J T) T • T+dot (J T) N • N at jt
  simp only [j,←trace,zero_smul,zero_add] at jt
  intro v vN
  have dec:=ruling_frame_expansion ort v
  change v=dot v M • M+dot v T • T+dot v N • N at dec
  rw [vN,zero_smul,add_zero] at dec
  refine ⟨dot v M*q+dot v T*dot (J T) N,?_⟩
  change J v=_;conv_lhs => rw [dec,map_add,map_smul,map_smul]
  conv_lhs => rw [show J M=q • N from acc,jt,smul_smul,smul_smul]
  rw [add_smul]

/-- Two vanishing horizontal derivatives in an open coordinate chart
give a common one-variable restriction for the scalar reading. -/
theorem zero_horizontal_profile {F : V → ℝ} {z : V}
    (data : ∀ᶠ y in 𝓝 z,DifferentiableAt ℝ F y ∧ pd 0 F y=0 ∧ pd 1 F y=0) :
    ∀ᶠ y in 𝓝 z,F y=F ![z 0,z 1,y 2] := by
  apply horizontal_reading_section
  filter_upwards [eventually_eventually_nhds.mpr data] with y near
  obtain ⟨r,pr,sub⟩:=Metric.mem_nhds_iff.mp near
  refine ⟨r,pr,?_⟩
  intro a ha b hb
  let f:=fun s t : ℝ=>F ![s,t,y 2]
  have zero (s t : ℝ) (hs : s∈ball (y 0) r) (ht : t∈ball (y 1) r) :
      HasDerivAt (fun v=>f v t) 0 s ∧ HasDerivAt (f s) 0 t:=by
    have mem : (![s,t,y 2] : V)∈ball y r:=by
      apply (dist_pi_lt_iff pr).mpr;intro i;fin_cases i
      exact hs
      exact ht
      simpa using pr
    obtain ⟨d,one,two⟩:=sub mem
    have h:=fixed_level_partials (s:=s) (t:=t) (u:=y 2) d
    exact ⟨h.1.congr_deriv one,h.2.congr_deriv two⟩
  have b0 : y 0∈ball (y 0) r:=mem_ball_self pr
  have b1 : y 1∈ball (y 1) r:=mem_ball_self pr
  have pt : (![y 0,y 1,y 2] : V)=y:=by ext i;fin_cases i <;> rfl
  calc
    f a b=f (y 0) b:=isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun v hv=>(zero v b hv hb).1.differentiableAt.differentiableWithinAt) (fun v hv=>(zero v b hv hb).1.deriv) ha b0
    _=f (y 0) (y 1):=isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun v hv=>(zero _ v b0 hv).2.differentiableAt.differentiableWithinAt) (fun v hv=>(zero _ v b0 hv).2.deriv) hb b1
    _=F y:=congrArg F pt

/-- Any physical scalar whose differential vanishes on regular invariant
tangents is one function of the invariant on an ambient neighborhood. -/
theorem physical_tangent_profile {c : Chart} {u F : V → ℝ} {m : V → V} {p : ℝ → ℝ} {z : V}
    (patch : repeatedDirectorPatch c u m p z)
    (flat : ∀ᶠ x in 𝓝 z,DifferentiableAt ℝ F x ∧ ∀ v : V,dot v (invariantGradient u x)=0 → fderiv ℝ F x v=0) :
    ∃ f : ℝ → ℝ,∀ᶠ x in 𝓝 z,F x=f (u x) := by
  obtain ⟨X,hb,mark,sx,si,_,_,_,_,_,_,_,flow⟩:=physical_level_developments patch
  let b : V:=![0,0,u z]
  have lim : Tendsto X (𝓝 b) (𝓝 z):=mark ▸ sx.continuousAt.tendsto
  have data : ∀ᶠ y in 𝓝 b,DifferentiableAt ℝ (F ∘ X) y ∧ pd 0 (F ∘ X) y=0 ∧ pd 1 (F ∘ X) y=0:=by
    filter_upwards [lim.eventually flat,lim.eventually patch.2.2.2.2,flow,
      (sx.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide)] with y h ph f dx
    have d:=dx.differentiableAt (by decide)
    have rate (i : Fin 3) : pd i (F ∘ X) y=fderiv ℝ F (X y) (pd i (X : V → V) y):=by
      unfold pd;rw [fderiv_comp y h.1 d];rfl
    refine ⟨h.1.comp y d,(rate 0).trans (h.2 _ (f.2.1 ▸ ph.2.2.2.1)),?_⟩
    rw [rate,f.2.2.1];apply h.2;change dotProduct _ _=0;rw [dotProduct_comm,dot_self_cross]
  have fact:=zero_horizontal_profile data
  have back : X.symm z=b:=by simpa only [mark] using X.left_inv hb
  have backlim : Tendsto X.symm (𝓝 z) (𝓝 b):=back ▸ si.continuousAt.tendsto
  refine ⟨fun s=>(F ∘ X) ![0,0,s],?_⟩
  filter_upwards [backlim.eventually fact,backlim.eventually flow,X.open_target.mem_nhds (mark ▸ X.map_source hb)] with x eq f hx
  have label : u x=(X.symm x) 2:=by simpa only [X.right_inv hx] using f.1
  rw [label];simpa only [Function.comp_apply,X.right_inv hx] using eq
end
end Ericksen.Variable
