import Ericksen.ConeSphereConnection
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- A planar developing map and the measured bracket determine all four
tangent connection readings when the developed normal is constant. -/
theorem parallel_plane_connection {P : V→V} {e : Fin 3→V→V} {X Y : V→V} {q : V} {a b : ℝ}
    (sP : ContDiffAt ℝ 2 P q) (se : ∀ i,ContDiffAt ℝ 2 (e i) q) (dx : DifferentiableAt ℝ X q) (dy : DifferentiableAt ℝ Y q)
    (gr : ∀ᶠ z in 𝓝 q,gram (fun i=>e i z) (fun _=>1))
    (flat : ∀ᶠ z in 𝓝 q,fderiv ℝ (e 0) z=0)
    (rad : ∀ᶠ z in 𝓝 q,Tilt.dir X P z=e 1 z ∧ Tilt.dir Y P z=e 2 z)
    (br : bracket X Y q=a • X q-b • Y q) :
    Tilt.dir X (e 2) q=a • e 1 q ∧ Tilt.dir Y (e 1) q=b • e 2 q ∧
    Tilt.dir X (e 1) q= -a • e 2 q ∧ Tilt.dir Y (e 2) q= -b • e 1 q := by
  have d i:=(se i).differentiableAt (by decide : (1:WithTop ℕ∞)≤2)
  have skew:=ruling_frame_skew d gr
  have g (i j : Fin 3) : dot (e i q) (e j q)=if i=j then 1 else 0:=gr.self_of_nhds i j
  have h:=Dilation.sphere_vector_commutator X Y P q sP dx dy
  have eq (Z : V→V) {f h : V→V} (r : f=ᶠ[𝓝 q]h) : Tilt.dir Z f q=Tilt.dir Z h q:=DFunLike.congr_fun r.fderiv_eq _
  rw [eq X (rad.mono fun _ z=>z.2),eq Y (rad.mono fun _ z=>z.1),br,map_sub,map_smul,map_smul] at h
  change _=a • Tilt.dir X P q-b • Tilt.dir Y P q at h
  rw [rad.self_of_nhds.1,rad.self_of_nhds.2] at h
  have proj (i : Fin 3) : dot (Tilt.dir X (e 2) q) (e i q)-dot (Tilt.dir Y (e 1) q) (e i q)=a*dot (e 1 q) (e i q)-b*dot (e 2 q) (e i q):=by
    have z:=congrArg (fun w=>dotProduct w (e i q)) h
    simpa only [sub_dotProduct,smul_dotProduct,smul_eq_mul] using z
  have unit (Z : V→V) (i : Fin 3) : dot (Tilt.dir Z (e i) q) (e i q)=0:=by linarith only [skew Z i i]
  have x0 (Z : V→V) (i : Fin 3) : dot (Tilt.dir Z (e i) q) (e 0 q)=0:=by
    have z:=skew Z i 0
    have zero : Tilt.dir Z (e 0) q=0:=by simp [Tilt.dir,flat.self_of_nhds]
    simpa [zero,dot] using z
  have a1 : dot (Tilt.dir X (e 2) q) (e 1 q)=a:=by simpa [unit,g] using proj 1
  have b2 : dot (Tilt.dir Y (e 1) q) (e 2 q)=b:=by simpa [unit,g] using proj 2
  have a2 : dot (Tilt.dir X (e 1) q) (e 2 q)= -a:=by linarith only [skew X 1 2,a1]
  have b1 : dot (Tilt.dir Y (e 2) q) (e 1 q)= -b:=by linarith only [skew Y 2 1,b2]
  have de:=ruling_frame_expansion gr.self_of_nhds
  refine ⟨?_,?_,?_,?_⟩
  · simpa [x0,unit,a1] using de (Tilt.dir X (e 2) q)
  · simpa [x0,unit,b2] using de (Tilt.dir Y (e 1) q)
  · simpa [x0,unit,a2,neg_smul] using de (Tilt.dir X (e 1) q)
  · simpa [x0,unit,b1,neg_smul] using de (Tilt.dir Y (e 2) q)

/-- Zero curvature of a developed plane with constant normal, measured by
commuting derivatives of the developed tangents in the parameter fields. -/
theorem parallel_plane_gauss {P : V→V} {e : Fin 3→V→V} {X Y : V→V} {a b : V→ℝ} {q : V}
    (sP : ContDiffAt ℝ 2 P q) (se : ∀ i,ContDiffAt ℝ 2 (e i) q) (sx : ContDiffAt ℝ 1 X q) (sy : ContDiffAt ℝ 1 Y q)
    (da : DifferentiableAt ℝ a q)
    (gr : ∀ᶠ z in 𝓝 q,gram (fun i=>e i z) (fun _=>1))
    (flat : ∀ᶠ z in 𝓝 q,fderiv ℝ (e 0) z=0)
    (rad : ∀ᶠ z in 𝓝 q,Tilt.dir X P z=e 1 z ∧ Tilt.dir Y P z=e 2 z)
    (br : ∀ᶠ z in 𝓝 q,bracket X Y z=a z • X z-b z • Y z) :
    0= -(along X b q+(b q)^2)-(along Y a q+(a q)^2) := by
  have rows := by
    filter_upwards [Filter.eventually_all.mpr (fun i=>(se i).eventually (by decide)),sx.eventually (by decide),sy.eventually (by decide),gr.eventually_nhds,rad.eventually_nhds,br,flat.eventually_nhds,sP.eventually (by decide)] with z s u v g r h f sp
    exact parallel_plane_connection sp s (u.differentiableAt (by decide)) (v.differentiableAt (by decide)) g f r h
  have pair (z : V) (g : gram (fun i=>e i z) (fun _=>1)) (i j : Fin 3) : dotProduct (e i z) (e j z)=if i=j then 1 else 0:=g i j
  have vals : ∀ᶠ z in 𝓝 q,dot (Tilt.dir Y (e 1) z) (e 2 z)=b z ∧ dot (Tilt.dir X (e 1) z) (e 2 z)= -a z:=by
    filter_upwards [gr,rows] with z g h
    rw [h.2.1,h.2.2.1];change dotProduct _ _=_ ∧ dotProduct _ _=_
    simp [smul_dotProduct,sub_dotProduct,neg_dotProduct,pair z g]
  have dJ:=((se 1).fderiv_right (m:=1) (by decide)).differentiableAt le_rfl
  have dx:=sx.differentiableAt (by decide);have dy:=sy.differentiableAt (by decide);have dn:=(se 2).differentiableAt (by decide)
  have eqX:=Tilt.dot_derivative X (Tilt.dir Y (e 1)) (e 2) (dJ.clm_apply dy) dn
  have eqY:=Tilt.dot_derivative Y (Tilt.dir X (e 1)) (e 2) (dJ.clm_apply dx) dn
  have cx:=Filter.EventuallyEq.fderiv_eq (𝕜:=ℝ) (show (fun z=>dot (Tilt.dir Y (e 1) z) (e 2 z)) =ᶠ[𝓝 q] b from vals.mono fun _ h=>h.1)
  have cy:=Filter.EventuallyEq.fderiv_eq (𝕜:=ℝ) (show (fun z=>dot (Tilt.dir X (e 1) z) (e 2 z)) =ᶠ[𝓝 q] (fun z=> -a z) from vals.mono fun _ h=>h.2)
  have xval : along X b q=_:= (DFunLike.congr_fun cx (X q)).symm.trans eqX
  have yval : -along Y a q=dot (Tilt.dir Y (Tilt.dir X (e 1)) q) (e 2 q)+dot (Tilt.dir X (e 1) q) (Tilt.dir Y (e 2) q):=by
    rw [da.hasFDerivAt.neg.fderiv] at cy
    exact (DFunLike.congr_fun cy (Y q)).symm.trans eqY
  have comm:=Dilation.sphere_vector_commutator X Y (e 1) q (se 1) dx dy
  rw [br.self_of_nhds,map_sub,map_smul,map_smul] at comm
  have proj:=congrArg (fun w=>dotProduct w (e 2 q)) comm
  change dotProduct (_-_) _=dotProduct (_-_) _ at proj
  rw [sub_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct] at proj
  change dot (Tilt.dir X (Tilt.dir Y (e 1)) q) (e 2 q)-dot (Tilt.dir Y (Tilt.dir X (e 1)) q) (e 2 q)=a q*dot (Tilt.dir X (e 1) q) (e 2 q)-b q*dot (Tilt.dir Y (e 1) q) (e 2 q) at proj
  rw [vals.self_of_nhds.1,vals.self_of_nhds.2] at proj
  have h:=Filter.Eventually.self_of_nhds rows
  have cross : dot (Tilt.dir Y (e 1) q) (Tilt.dir X (e 2) q)-dot (Tilt.dir X (e 1) q) (Tilt.dir Y (e 2) q)= 0:=by
    rw [h.1,h.2.1,h.2.2.1,h.2.2.2];change dotProduct _ _-dotProduct _ _=_
    simp [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,neg_dotProduct,dotProduct_neg,pair q gr.self_of_nhds]
  linarith only [proj,cross,xval,yval]

end
end Ericksen.Repeated
