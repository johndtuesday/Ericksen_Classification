import Ericksen.PlaneMetricJets

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian
open scoped ContDiff

private theorem orthogonal_dot (e : Fin 3 → V) (d : V) (frame : gram e d) (unit : ∀ i,d i≠0) (v w : V) :
    dot v w=∑ i,dot v (e i)*dot w (e i)/d i := by
  conv_lhs => arg 1; rw [←ruler_expansion d e frame unit v]
  change dotProduct (∑ i,rulerCoords d e v i • e i) w=_
  have one (i : Fin 3) : dotProduct (rulerCoords d e v i • e i) w=dot v (e i)*dot w (e i)/d i := by
    rw [smul_dotProduct,dotProduct_comm (e i)]
    change (dot v (e i)/d i)*dot w (e i)=_
    ring
  simp only [Fin.sum_univ_three,add_dotProduct,one]

private theorem twice_pd_congr {f g : V → ℝ} {z : V} (eq : f =ᶠ[𝓝 z] g) (i j : Fin 3) :
    pd i (pd j f) z=pd i (pd j g) z :=
  pd_congr ((eventually_eventually_nhds.mpr eq).mono fun _ h => pd_congr h j) i

/-- Cartesian proof of zero Gaussian curvature for an orthogonal plane block of constant area. The axial direction can be any regular third coordinate whose metric cross-entries vanish. -/
theorem area_plane_flatness (F : V → V) (z : V) (A B : V → ℝ) (C k : ℝ)
    (s : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ F y)
    (da : DifferentiableAt ℝ A z) (db : DifferentiableAt ℝ B z)
    (a : A z≠0) (b : B z≠0) (c : C≠0)
    (metric : ∀ᶠ y in 𝓝 z,pullMetric F y=Matrix.diagonal (![A y,B y,C] : V))
    (area : (fun y => A y*B y) =ᶠ[𝓝 z] fun _ => k)
    (za : pd 2 A z=0) (zb : pd 2 B z=0) :
    pd 0 (pd 0 B) z+pd 1 (pd 1 A) z=0 := by
  let g (i j : Fin 3) (y : V) := (Matrix.diagonal (![A y,B y,C] : V)) i j
  have agree (i j : Fin 3) : metricEntry F i j =ᶠ[𝓝 z] g i j := by
    filter_upwards [s,metric] with x sx mx
    rw [metric_entry_eq (sx.differentiableAt (by simp)),mx]
  let X:=pd 0 F z; let Y:=pd 1 F z; let Z:=pd 2 F z
  let U:=pd 0 (pd 0 F) z; let V₁:=pd 0 (pd 1 F) z; let W:=pd 1 (pd 1 F) z
  have fk (i j l : Fin 3) := metric_first_kind s.self_of_nhds i j l
  have kind (i j l : Fin 3) : 2*dot (pd i (pd j F) z) (pd l F z)=
      pd i (g j l) z+pd j (g i l) z-pd l (g i j) z := by
    rw [fk,pd_congr (agree j l),pd_congr (agree i l),pd_congr (agree i j)]
  have dz (i : Fin 3) : pd i (fun _ : V => (0:ℝ)) z=0 := by simp [pd]
  have hU : dot U X=pd 0 A z/2 ∧ dot U Y= -(pd 1 A z)/2 ∧ dot U Z=0 := by
    have h:=kind 0 0 0; have j:=kind 0 0 1; have l:=kind 0 0 2
    simp [g,Matrix.diagonal,dz,za,zb] at h j l
    dsimp only [U,X,Y,Z]; exact ⟨by linarith,by linarith,by linarith⟩
  have hV : dot V₁ X=pd 1 A z/2 ∧ dot V₁ Y=pd 0 B z/2 ∧ dot V₁ Z=0 := by
    have h:=kind 0 1 0; have j:=kind 0 1 1; have l:=kind 0 1 2
    simp [g,Matrix.diagonal,dz,za,zb] at h j l
    dsimp only [V₁,X,Y,Z]; exact ⟨by linarith,by linarith,by linarith⟩
  have hW : dot W X= -(pd 0 B z)/2 ∧ dot W Y=pd 1 B z/2 ∧ dot W Z=0 := by
    have h:=kind 1 1 0; have j:=kind 1 1 1; have l:=kind 1 1 2
    simp [g,Matrix.diagonal,dz,za,zb] at h j l
    dsimp only [W,X,Y,Z]; exact ⟨by linarith,by linarith,by linarith⟩
  have frame : gram (fun i => pd i F z) (![A z,B z,C] : V) := by
    intro i j; exact (agree i j).self_of_nhds
  have unit (i : Fin 3) : (![A z,B z,C] : V) i≠0 := by fin_cases i; exact a; exact b; exact c
  have read (v w : V) : dot v w=dot v X*dot w X/A z+dot v Y*dot w Y/B z+dot v Z*dot w Z/C := by
    simpa only [Fin.sum_univ_three] using orthogonal_dot _ _ frame unit v w
  have constant (i : Fin 3) : B z*pd i A z+A z*pd i B z=0 := by
    have d:=pd_congr area i; simpa [pd,fderiv_mul da db,add_comm] using d
  have cancel : dot V₁ V₁=dot U W := by
    rw [read V₁ V₁,read U W,hU.1,hU.2.1,hU.2.2,hV.1,hV.2.1,hV.2.2,hW.1,hW.2.1,hW.2.2]
    field_simp [a,b,c]
    linear_combination 4*(pd 0 B z)*(constant 0)+4*(pd 1 A z)*(constant 1)
  have curv:=plane_metric_second s
  change _=2*(dot V₁ V₁-dot U W) at curv
  rw [cancel,sub_self,mul_zero,twice_pd_congr (agree 1 1),twice_pd_congr (agree 0 0),twice_pd_congr (agree 0 1)] at curv
  have zero : pd 1 (fun _ : V => (0:ℝ))=fun _ => 0 := by funext x; simp [pd]
  simpa [g,Matrix.diagonal,zero,dz] using curv

end
end Ericksen.Plane
