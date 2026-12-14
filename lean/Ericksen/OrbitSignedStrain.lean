import Ericksen.CommutingLevelRotation

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- A continuous real reading whose square is locally fixed keeps its signed
value on a neighborhood, including when that value is zero. -/
theorem signed_square_germ {E : Type*} [TopologicalSpace E] {h : E → ℝ} {o : E}
    (c : ContinuousAt h o) (sq : ∀ᶠ t in 𝓝 o,h t^2=h o^2) :
    h =ᶠ[𝓝 o] fun _=>h o := by
  by_cases z : h o=0
  · filter_upwards [sq] with t ht
    rw [z] at ht ⊢;nlinarith [sq_nonneg (h t)]
  · have sep := c.eventually_ne (show h o≠ -h o by intro e;apply z;linarith)
    filter_upwards [sq,sep] with t ht hn
    exact (mul_eq_zero.mp (show (h t-h o)*(h t+h o)=0 by nlinarith)).elim
      sub_eq_zero.mp (fun e=>(hn (eq_neg_of_add_eq_zero_left e)).elim)

/-- The three spectral invariants of a symmetric tridiagonal strain in
a radial-adapted frame. Neither mixed entry is divided out. -/
theorem radial_block_invariants (M : Mat) (sym : M.transpose=M) (zero : M 2 0=0) :
    let u:=M 0 0;let v:=M 1 0;let a:=M 1 1;let h:=M 2 1;let c:=M 2 2
    M.trace=u+a+c ∧ M.adjugate.trace=u*(a+c)+a*c-h^2-v^2 ∧ M.det=u*(a*c-h^2)-v^2*c := by
  dsimp only
  have s (i j : Fin 3) : M i j=M j i:=congrFun (congrFun sym j) i
  refine ⟨?_,?_,?_⟩ <;> simp [Matrix.trace,Fin.sum_univ_three,adjugate_fin_three,det_fin_three,s 0 1,s 0 2,s 1 2,zero] <;> ring

/-- Two adapted isospectral strains with the same radial reading and nonzero
radial mixed magnitude have the same diagonal and the same squared shear.
The second mixed entry may vanish. -/
theorem radial_block_fiber (M B : Mat) (sm : M.transpose=M) (sb : B.transpose=B)
    (zm : M 2 0=0) (zb : B 2 0=0) (u : M 0 0=B 0 0) (v : M 1 0^2=B 1 0^2)
    (nz : B 1 0≠0) (tr : M.trace=B.trace) (ad : M.adjugate.trace=B.adjugate.trace)
    (dt : M.det=B.det) : M 1 1=B 1 1 ∧ M 2 2=B 2 2 ∧ M 2 1^2=B 2 1^2 := by
  obtain ⟨mt,ma,md⟩:=radial_block_invariants M sm zm
  obtain ⟨bt,ba,bd⟩:=radial_block_invariants B sb zb
  rw [mt,bt,u] at tr
  have sum : M 1 1+M 2 2=B 1 1+B 2 2:=by linarith
  rw [ma,ba,u,v,sum] at ad
  have minor : M 1 1*M 2 2-M 2 1^2=B 1 1*B 2 2-B 2 1^2:=by linarith
  rw [md,bd,u,minor,v] at dt
  have c : M 2 2=B 2 2:=mul_left_cancel₀ (pow_ne_zero 2 nz) (show B 1 0^2*M 2 2=B 1 0^2*B 2 2 by linarith)
  have a : M 1 1=B 1 1:=by linarith
  rw [a,c] at minor
  exact ⟨a,c,by linarith⟩

/-- Along a continuous adapted strain family the complete signed matrix
is locally fixed by the spectral and radial readings at a noncritical point. -/
theorem orbit_strain_germ {E : Type*} [TopologicalSpace E] (G : E → Mat) (o : E)
    (c : ContinuousAt G o) (nz : G o 1 0≠0)
    (law : ∀ᶠ t in 𝓝 o,(G t).transpose=G t ∧ G t 2 0=0 ∧ G t 0 0=G o 0 0 ∧
      G t 1 0^2=G o 1 0^2 ∧ (G t).trace=(G o).trace ∧ (G t).adjugate.trace=(G o).adjugate.trace ∧ (G t).det=(G o).det) :
    G =ᶠ[𝓝 o] fun _=>G o := by
  have fixed:=law.self_of_nhds
  have ent (i j : Fin 3) : ContinuousAt (fun t=>G t i j) o:=
    continuousAt_pi.mp (continuousAt_pi.mp c i) j
  have block:=law.mono fun t ⟨s,z,u,v,tr,ad,dt⟩=>radial_block_fiber (G t) (G o) s fixed.1 z fixed.2.1 u v nz tr ad dt
  filter_upwards [law,block,signed_square_germ (ent 1 0) (law.mono fun _ h=>h.2.2.2.1),
    signed_square_germ (ent 2 1) (block.mono fun _ h=>h.2.2)] with t H D v h
  have s (i j : Fin 3) : G t i j=G t j i:=congrFun (congrFun H.1 j) i
  have b (i j : Fin 3) : G o i j=G o j i:=congrFun (congrFun fixed.1 j) i
  have z:=H.2.1.trans fixed.2.1.symm
  ext i j;fin_cases i <;> fin_cases j
  · exact H.2.2.1
  · exact (s 0 1).trans (v.trans (b 1 0))
  · exact (s 0 2).trans (z.trans (b 2 0))
  · exact v
  · exact D.1
  · exact (s 1 2).trans (h.trans (b 2 1))
  · exact z
  · exact h
  · exact D.2.1
end
end Ericksen.Plane.Dilation
