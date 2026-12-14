import Ericksen.LeafCylinderFrame
namespace Ericksen.Variable
open Set Filter Topology Metric Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
noncomputable section

/-- A single measured level of a Cartesian surface chart with constant
rank-one shape is part of a circular cylinder. The same axis and center
line serve every signed offset, including the collapsed offset. -/
theorem cylinder_of_constant_forms {X N : V → V} {z : V} {G p b h : ℝ}
    (sx : ContDiffAt ℝ 2 X z) (sn : ContDiffAt ℝ 1 N z) (pg : 0<G)
    (rank : p*h=b^2) (active : p≠0 ∨ h<0)
    (forms : scaledLeafForms X N (fun _=>G) (fun _=>p) (fun _=>b) (fun _=>h) 1 1 z) :
    ∃ (Z C : V) (A B κ : ℝ),dot Z Z=1 ∧ κ≠0 ∧ A^2+B^2=1 ∧ ∀ᶠ y in 𝓝 z,y 2=z 2 →
      dot Z (N y)=0 ∧ dot (N y) (N y)=1 ∧ ∀ ρ : ℝ,X y+ρ • N y=
        C+(-B*(y 0-z 0)+G*A*(y 1-z 1)) • Z+(ρ-κ⁻¹) • N y := by
  have set:= (sx.eventually (by decide)).and ((sn.eventually (by decide)).and (eventually_eventually_nhds.mpr forms))
  obtain ⟨r,pr,sub⟩:=Metric.mem_nhds_iff.mp set
  let L:=fun a t : ℝ=>(![a,t,z 2] : V)
  let e:=fun a t=>pd 0 X (L a t)
  let f:=fun a t=>G⁻¹ • pd 1 X (L a t)
  let unit:=fun a t=>N (L a t)
  have frame : cylinderFrameReadings (ball (z 0) r) (ball (z 1) r) G p b h
      (fun a t=>X (L a t)) e f unit := by
    intro a ha t ht
    let y:=L a t
    have mem : y∈ball z r:=by
      apply (dist_pi_lt_iff pr).mpr;intro i;fin_cases i
      exact ha
      exact ht
      simpa [y,L] using pr
    obtain ⟨dx,dn,g⟩:=sub mem
    have eq : y 2=z 2:=rfl
    have germ : scaledLeafForms X N (fun _=>G) (fun _=>p) (fun _=>b) (fun _=>h) 1 1 y:=g
    obtain ⟨xx,ty,xy,yy,nx,ny⟩:=constant_level_frame_jets pg dx (dn.differentiableAt (by decide)) germ
    obtain ⟨ss,st,tt,se,te,nn,_,_,_⟩:=g.self_of_nhds eq
    simp only [one_pow,one_mul] at ss tt
    have d {F : V → V} (df : DifferentiableAt ℝ F y):=fixed_level_partials (s:=a) (t:=t) (u:=z 2) df
    have pos:=d (dx.differentiableAt (by decide))
    have E:=d ((normal_pd_regular (k:=1) dx 0).differentiableAt (by decide))
    have F:=d ((normal_pd_regular (k:=1) dx 1).differentiableAt (by decide))
    have n:=d (dn.differentiableAt (by decide))
    have fS:=F.1.const_smul G⁻¹;have fT:=F.2.const_smul G⁻¹
    have d1 : G⁻¹*(G*b)=b:=by field_simp [pg.ne']
    have d2 : G⁻¹*(G^2*h)=G*h:=by field_simp [pg.ne'] <;> ring
    have cf : G • f a t=pd 1 X y :=by simp [f,y,smul_smul,pg.ne']
    refine ⟨ss,?_,?_,nn,se,?_,pos.1,cf.symm ▸ pos.2,xx ▸ E.1,ty ▸ E.2,?_,?_,?_,?_⟩
    · change dotProduct (_ • _) (_ • _)=_;rw [smul_dotProduct,dotProduct_smul]
      change G⁻¹*(G⁻¹*dot _ _)=_;rw [tt];field_simp [pg.ne'] <;> ring
    · change dotProduct _ (_ • _)=_;rw [dotProduct_smul];change _*dot _ _=_;rw [st,mul_zero]
    · change dotProduct (_ • _) _=_;rw [smul_dotProduct];change _*dot _ _=_;rw [te,mul_zero]
    · apply fS.congr_deriv;change G⁻¹ • pd 0 (pd 1 X) y=b • N y;rw [xy,smul_smul,d1]
    · apply fT.congr_deriv;change G⁻¹ • pd 1 (pd 1 X) y=(G*h) • N y;rw [yy,smul_smul,d2]
    · apply n.1.congr_deriv;change pd 0 N y=_;simpa only [e,f,y,smul_smul,div_eq_mul_inv] using nx
    · apply n.2.congr_deriv;change pd 1 N y=_;simpa only [e,f,y,smul_smul,show G*h*G⁻¹=h by field_simp [pg.ne']] using ny
  obtain ⟨Z,C,A,B,k,zz,nk,ab,axis⟩:=measured_cylinder_axis isOpen_ball (convex_ball _ _).isPreconnected
    isOpen_ball (convex_ball _ _).isPreconnected rank active frame (mem_ball_self pr) (mem_ball_self pr)
  refine ⟨Z,C,A,B,k,zz,nk,ab,?_⟩
  filter_upwards [ball_mem_nhds z pr] with y hy
  intro level
  have c:=(dist_pi_lt_iff pr).mp hy
  have pt : L (y 0) (y 1)=y:=by ext i;fin_cases i <;> first | rfl | exact level.symm
  simpa only [unit,pt] using axis (y 0) (c 0) (y 1) (c 1)
end
end Ericksen.Variable
