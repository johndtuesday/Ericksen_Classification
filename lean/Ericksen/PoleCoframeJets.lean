import Ericksen.PoleCoframeAlgebra
namespace Ericksen.OneTwist
open Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- Product rule for a signed two-term bilinear reading. -/
theorem pole_bilinear_jet {A B C D : V → ℝ} {z : V} (a : DifferentiableAt ℝ A z) (b : DifferentiableAt ℝ B z)
    (c : DifferentiableAt ℝ C z) (d : DifferentiableAt ℝ D z) (u v : ℝ) (k : Fin 3) :
    pd k (fun x=>u*A x*B x+v*C x*D x) z=
      u*(pd k A z*B z+A z*pd k B z)+v*(pd k C z*D z+C z*pd k D z) := by
  have eq : (fun x=>u*A x*B x+v*C x*D x)=(fun x=>(A x*B x)*u+(C x*D x)*v) := by funext x;ring
  rw [eq,null_constant_linear_jet (a.mul b) (c.mul d),(null_partial_rules a b k).2.2,(null_partial_rules c d k).2.2];ring

/-- Differentiating a constant signed Gram matrix determines the full
first spatial jet of each of its two rows, up to one scalar per direction. -/
theorem pole_coframe_turn {a b : V → Fin 2 → ℝ} {e f s t : ℝ} {z : V}
    (reg : ∀ k,DifferentiableAt ℝ (fun x=>a x k) z ∧ DifferentiableAt ℝ (fun x=>b x k) z)
    (gram : ∀ᶠ x in 𝓝 z,poleDot e f (a x) (a x)=s ∧ poleDot e f (b x) (b x)=t ∧ poleDot e f (a x) (b x)=0)
    (basis : poleWedge (a z) (b z)≠0) (ns : s≠0) (nt : t≠0) (k : Fin 3) :
    ∃ w : ℝ,(∀ m,pd k (fun x=>a x m) z=w*b z m) ∧ ∀ m,pd k (fun x=>b x m) z= -(t/s)*w*a z m := by
  let jet (r : V → Fin 2 → ℝ) (m : Fin 2):=pd k (fun x=>r x m) z
  have stationary (r v : V → Fin 2 → ℝ) (R : ∀ l,DifferentiableAt ℝ (fun x=>r x l) z)
      (S : ∀ l,DifferentiableAt ℝ (fun x=>v x l) z) (c : ℝ) (eq : ∀ᶠ x in 𝓝 z,poleDot e f (r x) (v x)=c) :
      poleDot e f (jet r) (v z)+poleDot e f (jet v) (r z)=0 := by
    have h:=pd_congr (g:=fun _=>c) eq k
    simp only [poleDot] at h ⊢
    rw [pole_bilinear_jet (R 0) (S 0) (R 1) (S 1)] at h
    have zero : pd k (fun _ : V=>c) z=0 := by simp [pd]
    rw [zero] at h;dsimp only [jet];linear_combination h
  have ra:=fun l=>(reg l).1
  have rb:=fun l=>(reg l).2
  obtain ⟨aa,bb,ab⟩:=gram.self_of_nhds
  apply pole_orthogonal_row_derivative basis ns nt aa bb ab
  · linarith only [stationary a a ra ra s (gram.mono fun _ h=>h.1)]
  · linarith only [stationary b b rb rb t (gram.mono fun _ h=>h.2.1)]
  · exact stationary a b ra rb 0 (gram.mono fun _ h=>h.2.2)

/-- A column of any constant-coefficient principal dyad has a first
Cartesian curl determined by the two physical structure coefficients. -/
theorem pole_dyad_column_jet {a b : V → Fin 2 → ℝ} {e f s t A B D : ℝ} {z : V}
    (reg : ∀ k,DifferentiableAt ℝ (fun x=>a x k) z ∧ DifferentiableAt ℝ (fun x=>b x k) z)
    (gram : ∀ᶠ x in 𝓝 z,poleDot e f (a x) (a x)=s ∧ poleDot e f (b x) (b x)=t ∧ poleDot e f (a x) (b x)=0)
    (basis : poleWedge (a z) (b z)≠0) (ns : s≠0) (nt : t≠0)
    (ca : pd 1 (fun x=>a x 1) z-pd 2 (fun x=>a x 0) z= -A*D)
    (cb : pd 1 (fun x=>b x 1) z-pd 2 (fun x=>b x 0) z=B*D) (u v : ℝ) (k : Fin 2) :
    let M:=fun (m l : Fin 2) x=>poleDyad (a x) (b x) u v m l
    pd 1 (M 1 k) z-pd 2 (M 0 k) z= -(u+(-(t/s))*v)*D*(A*a z k+(s/t)*B*b z k) := by
  intro M
  choose w ha hb using fun l : Fin 2=>pole_coframe_turn reg gram basis ns nt l.succ
  let da:=fun (l m : Fin 2)=>pd l.succ (fun x=>a x m) z
  let db:=fun (l m : Fin 2)=>pd l.succ (fun x=>b x m) z
  have scale : (-(t/s))*(s/t)= -1 := by field_simp [ns,nt];ring
  have h:=pole_dyad_curl_algebra (a:=a z) (b:=b z) (da:=da) (db:=db) (A:=A) (B:=B) (D:=D) (u:=u) (v:=v) scale ha hb ca cb k
  dsimp only [M,poleDyad]
  rw [pole_bilinear_jet (reg 1).1 (reg k).1 (reg 1).2 (reg k).2,
      pole_bilinear_jet (reg 0).1 (reg k).1 (reg 0).2 (reg k).2]
  exact h

end
end Ericksen.OneTwist
