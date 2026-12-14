import Ericksen.RulingShapeAlgebra
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
open private Ericksen.Plane.unit_square from Ericksen.MeridianLimits
noncomputable section

/-- Differentiating constant Euclidean length makes every derivative of a
unit normal tangent, including derivatives in the transverse direction. -/
theorem ruling_normal_tangent {n : V→V} {x : V} (d : DifferentiableAt ℝ n x)
    (unit : ∀ᶠ y in 𝓝 x,dot (n y) (n y)=1) (v : V) : dot (fderiv ℝ n x v) (n x)=0 := by
  have h:=Ericksen.Tilt.dot_derivative (fun _=>v) n n d d
  change (fun y=>dot (n y) (n y)) =ᶠ[𝓝 x] fun _=>1 at unit
  unfold along Ericksen.Tilt.dir at h
  rw [unit.fderiv_eq] at h
  simp only [fderiv_const,ContinuousLinearMap.zero_apply] at h
  rw [show dot (n x) (fderiv ℝ n x v)=dot (fderiv ℝ n x v) (n x) from dotProduct_comm ..] at h
  change (0:ℝ)=_ at h
  linarith

/-- The normalized image of one tangential test of the shape fixes the
curved principal direction locally. Its cross product with the normal gives
a C² choice of unit null direction. No continuous null witness is assumed. -/
theorem regular_rank_one_principal_frame (n : V→V) (x : V) (sn : ContDiffAt ℝ 3 n x)
    (data : ∀ᶠ y in 𝓝 x,dot (n y) (n y)=1 ∧
      (∀ v w : V,dot v (n y)=0 → dot w (n y)=0 → dot (fderiv ℝ n y v) w=dot v (fderiv ℝ n y w)) ∧
      ∃ v : V,dot v v=1 ∧ dot v (n y)=0 ∧ fderiv ℝ n y v=0)
    (active : ∃ w : V,dot w (n x)=0 ∧ fderiv ℝ n x w≠0) :
    ∃ (e : Fin 3→V→V) (k : V→ℝ),e 2=n ∧ (∀ i,ContDiffAt ℝ 2 (e i) x) ∧ ContDiffAt ℝ 2 k x ∧
      ∀ᶠ y in 𝓝 x,gram (fun i=>e i y) (fun _=>1) ∧ k y≠0 ∧
        Ericksen.Tilt.dir (e 0) n y=0 ∧ Ericksen.Tilt.dir (e 1) n y=k y • e 1 y := by
  obtain ⟨w,wn,nonzero⟩:=active
  let H (y : V):=w-dot w (n y) • n y
  let B (y : V):=fderiv ℝ n y (H y)
  let T (y : V):=unitDirection (B y)
  let D (y : V):=crossProduct (n y) (T y)
  let e : Fin 3→V→V:=![D,T,n]
  let k (y : V):=dot (fderiv ℝ n y (T y)) (T y)
  have reg:=sn.of_le (by decide : (2:WithTop ℕ∞)≤3)
  have hs : ContDiffAt ℝ 2 H x := contDiffAt_const.sub ((ContDiffAt.sum (fun i _=>contDiffAt_const.mul (contDiffAt_pi.mp reg i))).smul reg)
  have bs : ContDiffAt ℝ 2 B x := (sn.fderiv_right (m:=2) (by decide)).clm_apply hs
  have bn : B x≠0 := by simpa only [B,H,wn,zero_smul,sub_zero] using nonzero
  have square : ContDiffAt ℝ 2 (fun y=>dot (B y) (B y)) x :=
    ContDiffAt.sum fun i _=>(contDiffAt_pi.mp bs i).mul (contDiffAt_pi.mp bs i)
  have pos : 0<dot (B x) (B x) := lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _)
    (fun h=>bn (dotProduct_self_eq_zero.mp h.symm))
  have ts : ContDiffAt ℝ 2 T x := ((square.sqrt pos.ne').inv (Real.sqrt_pos.mpr pos).ne').smul bs
  have ds : ContDiffAt ℝ 2 D x := by
    apply contDiffAt_pi.mpr;intro i
    fin_cases i <;> exact ((contDiffAt_pi.mp reg _).mul (contDiffAt_pi.mp ts _)).sub ((contDiffAt_pi.mp reg _).mul (contDiffAt_pi.mp ts _))
  have ks : ContDiffAt ℝ 2 k x := by
    have a:=(sn.fderiv_right (m:=2) (by decide)).clm_apply ts
    exact ContDiffAt.sum fun i _=>(contDiffAt_pi.mp a i).mul (contDiffAt_pi.mp ts i)
  refine ⟨e,k,rfl,?_,ks,?_⟩
  · intro i;fin_cases i
    exact ds
    exact ts
    exact reg
  filter_upwards [data,eventually_eventually_nhds.mpr data,sn.eventually (by decide),bs.continuousAt.eventually_ne bn] with y h germ sm nz
  have tang:=ruling_normal_tangent (sm.differentiableAt (by decide)) (germ.mono fun _ a=>a.1)
  have tt : dotProduct (T y) (T y)=1 := Ericksen.Plane.unit_square _ nz
  have tn : dotProduct (T y) (n y)=0 := by
    change dotProduct (_ • B y) (n y)=0
    rw [smul_dotProduct,show dotProduct (B y) (n y)=0 from tang _,smul_zero]
  have nt:= (dotProduct_comm (n y) (T y)).trans tn
  have nn : dotProduct (n y) (n y)=1:=h.1
  have nd : dotProduct (n y) (D y)=0:=dot_self_cross ..
  have td : dotProduct (T y) (D y)=0:=dot_cross_self ..
  have dd : dotProduct (D y) (D y)=1 := by change dotProduct (crossProduct _ _) (crossProduct _ _)=_;rw [cross_dot_cross,nn,tt,tn];ring
  have gramE : gram (fun i=>e i y) (fun _=>1) := by
    intro i j
    change dotProduct ((![D,T,n] : Fin 3→V→V) i y) ((![D,T,n] : Fin 3→V→V) j y)=_
    fin_cases i <;> fin_cases j <;> simp [dd,tt,nn,nt,tn,nd,td,dotProduct_comm (D y) (n y),dotProduct_comm (D y) (T y)]
  have ht : dot (H y) (n y)=0 := by change dotProduct (_-_) _=0;rw [sub_dotProduct,smul_dotProduct,nn];simp [dot,dotProduct]
  have a:=ruling_principal_lines gramE (fderiv ℝ n y) tang h.2.1 h.2.2 ht nz (show e 1 y=_ • fderiv ℝ n y (H y) from rfl)
  exact ⟨gramE,a.2.2,a.1,a.2.1⟩

end
end Ericksen.Repeated
