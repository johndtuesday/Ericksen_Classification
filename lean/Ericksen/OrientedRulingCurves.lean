import Ericksen.RulingFrameTransport
import Ericksen.RulingKernelLength
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Compatibility Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- In a rank-one orthonormal principal frame, every unit tangent with
zero normal derivative is one of the two oriented null directions. -/
theorem ruling_unit_kernel_sign {e : Fin 3→V} {A : V→L[ℝ]V} {v : V} {k : ℝ}
    (g : gram e (fun _=>1)) (nz : k≠0) (nul : A (e 0)=0) (curv : A (e 1)=k • e 1)
    (vv : dot v v=1) (vn : dot v (e 2)=0) (av : A v=0) :
    v=dot v (e 0) • e 0 ∧ (dot v (e 0))^2=1 := by
  have de : v=dot v (e 0) • e 0+dot v (e 1) • e 1:=by simpa only [vn,zero_smul,add_zero] using ruling_frame_expansion g v
  have nn : e 1≠0 := by intro h;have a:=g 1 1;simp [h] at a
  have h:=congrArg A de
  rw [av,map_add,map_smul,map_smul,nul,curv,smul_zero,zero_add,smul_smul] at h
  have zero:=((mul_eq_zero.mp ((smul_eq_zero.mp h.symm).resolve_right nn)).resolve_right nz)
  rw [zero,zero_smul,add_zero] at de
  refine ⟨de,?_⟩
  calc
    (dot v (e 0))^2=dotProduct (dot v (e 0) • e 0) (dot v (e 0) • e 0) := by
      rw [smul_dotProduct,dotProduct_smul,show dotProduct (e 0) (e 0)=1 from g 0 0];simp [smul_eq_mul,pow_two]
    _=1 := by rw [←de];exact vv

/-- A continuous choice of orientation for a unit line is locally fixed on
the full parameter space, with no sign fixed in advance. -/
theorem ruling_orientation_germ {Z : Type*} [TopologicalSpace Z] {x : Z} {a : Z→ℝ}
    (ct : ContinuousAt a x) (sign : ∀ᶠ z in 𝓝 x,a z^2=1) :
    ∀ᶠ z in 𝓝 x,a z=a x := by
  have h:=sign.self_of_nhds
  have ne : a x ≠ -a x := by intro e;nlinarith
  filter_upwards [sign,ct.eventually_ne ne] with z eq diff
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp (eq.trans h.symm)) with hz|hz
  · exact hz
  · exact (diff hz).elim

/-- A jointly continuous unit-velocity family of curves tangent to the null
line on a rank-one patch consists of affine Euclidean segments in arclength.
Only first time derivatives of the curves are required. -/
theorem ruling_affine_curve_family {Y : Type*} [TopologicalSpace Y] {x : Y} {q J : ℝ×Y→V}
    {e : Fin 3→V→V} {k : V→ℝ} (cq : ContinuousAt q (0,x)) (cj : ContinuousAt J (0,x))
    (se : ContDiffAt ℝ 1 (e 0) (q (0,x)))
    (frame : ∀ᶠ y in 𝓝 (q (0,x)),gram (fun i=>e i y) (fun _=>1) ∧ k y≠0 ∧
      Ericksen.Tilt.dir (e 0) (e 2) y=0 ∧ Ericksen.Tilt.dir (e 1) (e 2) y=k y • e 1 y ∧ Ericksen.Tilt.dir (e 0) (e 0) y=0)
    (curves : ∀ᶠ z in 𝓝 ((0:ℝ),x),HasDerivAt (fun t=>q (t,z.2)) (J z) z.1 ∧
      dot (J z) (J z)=1 ∧ dot (J z) (e 2 (q z))=0 ∧ fderiv ℝ (e 2) (q z) (J z)=0) :
    ∀ᶠ z in 𝓝 ((0:ℝ),x),J z=J (0,z.2) ∧ q z=q (0,z.2)+z.1 • J (0,z.2) := by
  let a (z : ℝ×Y):=dot (J z) (e 0 (q z))
  have ce:=se.continuousAt.comp cq
  have ca : ContinuousAt a (0,x):=by
    have term (i : Fin 3):=(continuousAt_pi.mp cj i).mul (continuousAt_pi.mp ce i)
    simpa only [a,dot,Fin.sum_univ_three] using ((term 0).add (term 1)).add (term 2)
  have data:=((cq.tendsto.eventually frame).and curves).mono fun z ⟨h,c⟩=>
    ruling_unit_kernel_sign h.1 h.2.1 h.2.2.1 h.2.2.2.1 c.2.1 c.2.2.1 c.2.2.2
  have ori:=ruling_orientation_germ ca (data.mono fun _ d=>d.2)
  have vel : ∀ᶠ z in 𝓝 ((0:ℝ),x),J z=a (0,x) • e 0 (q z) := (data.and ori).mono fun z h=>h.2 ▸ h.1.1
  have flat:=ruling_transport_constant (H:=fun t y=>e 0 (q (t,y))) (x:=x) (by
    filter_upwards [cq.tendsto.eventually (se.eventually (by decide)),cq.tendsto.eventually frame,curves,vel] with z s f c eq
    have d:=(s.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt z.1 c.1
    rw [eq,map_smul,show fderiv ℝ (e 0) (q z) (e 0 (q z))=0 from f.2.2.2.2,smul_zero] at d
    exact d)
  have base : Tendsto (fun z : ℝ×Y=>((0:ℝ),z.2)) (𝓝 (0,x)) (𝓝 (0,x)):=continuous_const.continuousAt.prodMk_nhds continuous_snd.continuousAt
  have same : ∀ᶠ z in 𝓝 ((0:ℝ),x), J z=J (0,z.2) := by
    filter_upwards [vel,base.eventually vel,flat] with z h hb e
    rw [h,hb,e]
  have affine:=ruling_transport_constant (H:=fun t y=>q (t,y)-t • J (0,y)) (x:=x) (by
    filter_upwards [same,curves] with z h c
    have d:=c.1.sub ((hasDerivAt_id z.1).smul_const (J (0,z.2)))
    simpa only [id_eq,one_smul,h,sub_self] using d)
  filter_upwards [same,affine] with z h law
  exact ⟨h,sub_eq_iff_eq_add.mp (by simpa using law)⟩

end
end Ericksen.Repeated
