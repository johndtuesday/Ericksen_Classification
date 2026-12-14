import Ericksen.UmbilicDirectorObstruction
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Plane.Dilation Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- Resolve a vector in three orthonormal geometric frame columns. -/
theorem surface_frame_resolve {A B N : V} (frame : gram ![A,B,N] (fun _=>1)) (v : V) :
    v=dot v A • A+dot v B • B+dot v N • N := by
  simpa [rulerCoords,dot,Fin.sum_univ_three] using (ruler_expansion _ _ frame (by simp) v).symm

/-- Differentiated orthonormality is skew on every pair of frame
indices, for arbitrary Cartesian differentiation direction. -/
theorem surface_frame_skew {E : Fin 3 → V → V} {x : V} (reg : ∀ i,DifferentiableAt ℝ (E i) x)
    (unit : ∀ᶠ y in 𝓝 x,gram (fun i=>E i y) (fun _=>1)) (v : V) (i j : Fin 3) :
    dot (fderiv ℝ (E i) x v) (E j x)+dot (E i x) (fderiv ℝ (E j) x v)=0 := by
  have e : (fun y=>dot (E i y) (E j y)) =ᶠ[𝓝 x] fun _=>(if i=j then 1 else 0 : ℝ):=unit.mono fun _ h=>h i j
  have d:=Ericksen.Tilt.dot_derivative (fun _=>v) (E i) (E j) (reg i) (reg j)
  change fderiv ℝ (fun y=>dot (E i y) (E j y)) x v=_ at d
  rw [e.fderiv_eq,fderiv_const] at d;exact d.symm

/-- The Codazzi calculation from A.1 for distinct principal curvatures
constant along the opposite principal direction. Both mixed derivatives
of the actual tangent fields vanish at the mark. -/
theorem principal_mixed_derivatives {A B N : V → V} {k l : V → ℝ} {z : V}
    (a : DifferentiableAt ℝ A z) (b : DifferentiableAt ℝ B z) (n : ContDiffAt ℝ 2 N z)
    (dk : DifferentiableAt ℝ k z) (dl : DifferentiableAt ℝ l z) (dist : k z≠l z)
    (kt : fderiv ℝ k z (B z)=0) (lt : fderiv ℝ l z (A z)=0)
    (law : ∀ᶠ x in 𝓝 z,gram ![A x,B x,N x] (fun _=>1) ∧
      fderiv ℝ N x (A x)=k x • A x ∧ fderiv ℝ N x (B x)=l x • B x) :
    fderiv ℝ B z (A z)=0 ∧ fderiv ℝ A z (B z)=0 := by
  let E : Fin 3 → V → V:=![A,B,N]
  have de (i):DifferentiableAt ℝ (E i) z:=by fin_cases i;exact a;exact b;exact n.differentiableAt (by decide)
  have un : ∀ᶠ x in 𝓝 z,gram (fun i=>E i x) (fun _=>1):=law.mono fun x h=>by
    have eq : (fun i=>E i x)=![A x,B x,N x]:=by funext i;fin_cases i <;> rfl
    rw [eq];exact h.1
  have f:=law.self_of_nhds
  have ab : dot (A z) (B z)=0:=f.1 0 1
  have ba : dot (B z) (A z)=0:=f.1 1 0
  let s:=dot (fderiv ℝ B z (A z)) (A z)
  let t:=dot (fderiv ℝ A z (B z)) (B z)
  have reduce (v : V) (i : Fin 3) : dot (fderiv ℝ (E i) z v) (E i z)=0:=by
    have h:=surface_frame_skew de un v i i
    rw [show dot (E i z) (fderiv ℝ (E i) z v)=dot (fderiv ℝ (E i) z v) (E i z) from dotProduct_comm ..] at h
    linarith
  have rowB : fderiv ℝ B z (A z)=s • A z:=by
    have sk:=surface_frame_skew de un (A z) 1 2
    change dot (fderiv ℝ B z (A z)) (N z)+dot (B z) (fderiv ℝ N z (A z))=0 at sk
    rw [f.2.1] at sk
    change _+dotProduct _ (_ • _)=0 at sk;rw [dotProduct_smul] at sk
    change _+k z*dot (B z) (A z)=0 at sk;rw [ba,mul_zero,add_zero] at sk
    simpa only [s,show dot (fderiv ℝ B z (A z)) (B z)=0 from reduce (A z) 1,sk,zero_smul,add_zero] using surface_frame_resolve f.1 (fderiv ℝ B z (A z))
  have rowA : fderiv ℝ A z (B z)=t • B z:=by
    have sk:=surface_frame_skew de un (B z) 0 2
    change dot (fderiv ℝ A z (B z)) (N z)+dot (A z) (fderiv ℝ N z (B z))=0 at sk
    rw [f.2.2] at sk
    change _+dotProduct _ (_ • _)=0 at sk;rw [dotProduct_smul] at sk
    change _+l z*dot (A z) (B z)=0 at sk;rw [ab,mul_zero,add_zero] at sk
    simpa only [t,show dot (fderiv ℝ A z (B z)) (A z)=0 from reduce (B z) 0,sk,zero_smul,zero_add,add_zero] using surface_frame_resolve f.1 (fderiv ℝ A z (B z))
  have eA : Ericksen.Tilt.dir A N =ᶠ[𝓝 z] fun x=>k x • A x:=law.mono fun _ h=>h.2.1
  have eB : Ericksen.Tilt.dir B N =ᶠ[𝓝 z] fun x=>l x • B x:=law.mono fun _ h=>h.2.2
  have comm:=sphere_vector_commutator A B N z n a b
  change fderiv ℝ (Ericksen.Tilt.dir B N) z (A z)-fderiv ℝ (Ericksen.Tilt.dir A N) z (B z)=fderiv ℝ N z (fderiv ℝ B z (A z)-fderiv ℝ A z (B z)) at comm
  rw [eA.fderiv_eq,eB.fderiv_eq,(dl.hasFDerivAt.smul b.hasFDerivAt).fderiv,(dk.hasFDerivAt.smul a.hasFDerivAt).fderiv] at comm
  change l z • fderiv ℝ B z (A z)+(fderiv ℝ l z (A z)) • B z-(k z • fderiv ℝ A z (B z)+(fderiv ℝ k z (B z)) • A z)=_ at comm
  rw [lt,kt,zero_smul,zero_smul,add_zero,add_zero,rowA,rowB,map_sub,map_smul,map_smul,f.2.1,f.2.2] at comm
  have test (v : V) := congrArg (dotProduct v) comm
  have ev (v : V) : l z*s*dot v (A z)-k z*t*dot v (B z)=s*k z*dot v (A z)-t*l z*dot v (B z):=by
    simpa only [dot,smul_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul,mul_assoc] using test v
  have aa : dot (A z) (A z)=1:=f.1 0 0
  have bb : dot (B z) (B z)=1:=f.1 1 1
  have vs:=ev (A z);have vt:=ev (B z)
  rw [aa,ab] at vs;rw [ba,bb] at vt
  have sz : s=0:=(mul_eq_zero.mp (show (k z-l z)*s=0 by linarith only [vs])).resolve_left (sub_ne_zero.mpr dist)
  have tz : t=0:=(mul_eq_zero.mp (show (k z-l z)*t=0 by linarith only [vt])).resolve_left (sub_ne_zero.mpr dist)
  exact ⟨by rw [rowB,sz,zero_smul],by rw [rowA,tz,zero_smul]⟩
end
end Ericksen.Variable
