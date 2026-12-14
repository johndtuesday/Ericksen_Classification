import Ericksen.UniaxialPrincipalShape
import Ericksen.StraightLeafSegments
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Compatibility Ericksen.Tilt
open scoped ContDiff
noncomputable section

/-- In the rank-one principal frame the whole triad is parallel along its
null direction. The derivative of the null direction along the curved
tangent has just its measured scalar component b. -/
theorem ruling_frame_rates {e : Fin 3→V→V} {k : V→ℝ} {x : V}
    (sn : ContDiffAt ℝ 2 (e 2) x) (d : ∀ i,DifferentiableAt ℝ (e i) x)
    (dk : DifferentiableAt ℝ k x) (nz : k x≠0) (gr : ∀ᶠ y in 𝓝 x,gram (fun i=>e i y) (fun _=>1))
    (shape : ∀ᶠ y in 𝓝 x,dir (e 0) (e 2) y=0 ∧ dir (e 1) (e 2) y=k y • e 1 y) :
    (∀ i,dir (e 0) (e i) x=0) ∧ dir (e 1) (e 0) x=dot (dir (e 1) (e 0) x) (e 1 x) • e 1 x ∧
    along (e 0) k x= -dot (dir (e 1) (e 0) x) (e 1 x)*k x := by
  obtain ⟨acc,law⟩:=ruling_geodesic_curvature sn d dk nz gr shape
  obtain ⟨dn,tn⟩:=shape.self_of_nhds
  let c (a i j : Fin 3):=dot (dir (e a) (e i) x) (e j x)
  have skew (a i j : Fin 3) : c a i j+c a j i=0 := ruling_frame_skew d gr _ _ _
  have diag (a i : Fin 3) : c a i i=0 := by linarith only [skew a i i]
  have dd (i : Fin 3) : c 0 0 i=0 := by change dotProduct _ _=_;rw [acc,zero_dotProduct]
  have nn (i : Fin 3) : c 0 2 i=0 := by change dotProduct _ _=_;rw [dn,zero_dotProduct]
  have tn0 : c 1 2 0=0 := by change dotProduct _ _=_;rw [tn,smul_dotProduct,show dotProduct (e 1 x) (e 0 x)=0 from gr.self_of_nhds 1 0,smul_zero]
  have z (a i : Fin 3) := ruling_frame_expansion gr.self_of_nhds (dir (e a) (e i) x)
  have t0 : c 0 1 0=0 := by linarith only [skew 0 1 0,dd 1]
  have t2 : c 0 1 2=0 := by linarith only [skew 0 1 2,nn 1]
  have d2 : c 1 0 2=0 := by linarith only [skew 1 0 2,tn0]
  change ∀ a i,dir (e a) (e i) x=c a i 0 • e 0 x+c a i 1 • e 1 x+c a i 2 • e 2 x at z
  refine ⟨?_,by simpa only [diag,d2,zero_smul,zero_add,add_zero] using z 1 0,law⟩
  intro i;fin_cases i
  · exact acc
  · simpa only [t0,t2,diag,zero_smul,zero_add,add_zero] using z 0 1
  · exact dn

/-- The based C² principal frame produces a straight Euclidean segment of
uniform local extent from every nearby point. Its three directors and the
given leaf label are constant on each segment. -/
theorem ruling_principal_segments {e : Fin 3→V→V} {k u : V→ℝ} {x : V}
    (se : ∀ i,ContDiffAt ℝ 2 (e i) x) (sk : ContDiffAt ℝ 2 k x)
    (h : ∀ᶠ y in 𝓝 x,gram (fun i=>e i y) (fun _=>1) ∧ k y≠0 ∧ dir (e 0) (e 2) y=0 ∧ dir (e 1) (e 2) y=k y • e 1 y)
    (lab : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ u y ∧ fderiv ℝ u y (e 0 y)=0) :
    (∀ᶠ y in 𝓝 x,(∀ i,dir (e 0) (e i) y=0) ∧
      dir (e 1) (e 0) y=dot (dir (e 1) (e 0) y) (e 1 y) • e 1 y ∧
      along (e 0) k y= -dot (dir (e 1) (e 0) y) (e 1 y)*k y) ∧
    ∀ᶠ z in 𝓝 ((0:ℝ),x),(∀ i,e i (z.2+z.1 • e 0 z.2)=e i z.2) ∧ u (z.2+z.1 • e 0 z.2)=u z.2 := by
  have ss:=Filter.eventually_all.mpr (fun i=>(se i).eventually (by decide))
  have rates := (ss.and ((sk.eventually (by decide)).and (eventually_eventually_nhds.mpr h))).mono (fun y a=>
    ruling_frame_rates (a.1 2) (fun i=>(a.1 i).differentiableAt (by decide)) (a.2.1.differentiableAt (by decide))
      a.2.2.self_of_nhds.2.1 (a.2.2.mono fun _ v=>v.1) (a.2.2.mono fun _ v=>v.2.2))
  have sd:=(se 0).of_le (by decide : (1:WithTop ℕ∞)≤2)
  have acc:=rates.mono fun _ a=>a.1 0
  refine ⟨rates,(Filter.eventually_all.mpr (fun i=>?_)).and (ruling_segment_first_integral sd acc lab)⟩
  exact ruling_segment_first_integral sd acc ((ss.and rates).mono fun _ a=>⟨(a.1 i).differentiableAt (by decide),a.2.1 i⟩)

end
end Ericksen.Repeated
