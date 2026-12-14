import Ericksen.PrincipalFrameCodazzi
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Plane.Dilation Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- With a vanishing mixed derivative, the acceleration of a principal
unit direction equals minus its normal-derivative eigenvalue times the normal. -/
theorem principal_diagonal_derivative {A B N : V → V} {z : V} {k : ℝ}
    (a : DifferentiableAt ℝ A z) (b : DifferentiableAt ℝ B z) (n : DifferentiableAt ℝ N z)
    (gramLaw : ∀ᶠ x in 𝓝 z,gram ![A x,B x,N x] (fun _=>1))
    (mix : fderiv ℝ B z (A z)=0) (shape : fderiv ℝ N z (A z)=k • A z) :
    fderiv ℝ A z (A z)=(-k) • N z := by
  let E : Fin 3 → V → V:=![A,B,N]
  have de (i):DifferentiableAt ℝ (E i) z:=by fin_cases i;exact a;exact b;exact n
  have un : ∀ᶠ x in 𝓝 z,gram (fun i=>E i x) (fun _=>1):=gramLaw.mono fun x h=>by
    have eq : (fun i=>E i x)=![A x,B x,N x]:=by funext i;fin_cases i <;> rfl
    rw [eq];exact h
  have sk:=surface_frame_skew de un (A z)
  let v:=fderiv ℝ A z (A z)
  have aa : dot (A z) (A z)=1:=gramLaw.self_of_nhds 0 0
  have p : dot v (A z)=0:=by
    have e:=sk 0 0;change dot v (A z)+dot (A z) v=0 at e
    rw [show dot (A z) v=dot v (A z) from dotProduct_comm ..] at e;linarith
  have q : dot v (B z)=0:=by
    have e:=sk 0 1;change dot v (B z)+dot (A z) (fderiv ℝ B z (A z))=0 at e
    rw [mix] at e;simpa [dot] using e
  have r : dot v (N z)= -k:=by
    have e:=sk 0 2;change dot v (N z)+dot (A z) (fderiv ℝ N z (A z))=0 at e
    rw [shape] at e;change _+dotProduct _ (_ • _)=0 at e;rw [dotProduct_smul] at e
    change _+k*dot (A z) (A z)=0 at e;rw [aa] at e;linarith
  simpa only [p,q,r,zero_smul,zero_add] using surface_frame_resolve gramLaw.self_of_nhds v

/-- The Gauss conclusion of A.1 for simple principal curvatures constant
in the tangential directions. At least one principal curvature is zero. -/
theorem principal_curvature_product_zero {A B N : V → V} {k l : V → ℝ} {z : V}
    (sa : ContDiffAt ℝ 2 A z) (sb : ContDiffAt ℝ 2 B z) (sn : ContDiffAt ℝ 2 N z)
    (sk : ContDiffAt ℝ 2 k z) (sl : ContDiffAt ℝ 2 l z)
    (law : ∀ᶠ x in 𝓝 z,gram ![A x,B x,N x] (fun _=>1) ∧ fderiv ℝ N x (A x)=k x • A x ∧
      fderiv ℝ N x (B x)=l x • B x ∧ k x≠l x ∧ fderiv ℝ k x (B x)=0 ∧ fderiv ℝ l x (A x)=0) :
    k z*l z=0 := by
  have jets : ∀ᶠ x in 𝓝 z,fderiv ℝ B x (A x)=0 ∧ fderiv ℝ A x (B x)=0 ∧ fderiv ℝ A x (A x)=(-k x) • N x:=by
    filter_upwards [eventually_eventually_nhds.mpr law,sa.eventually (by decide),sb.eventually (by decide),
      sn.eventually (by decide),sk.eventually (by decide),sl.eventually (by decide)] with x h da db dn dk dl
    have hx:=h.self_of_nhds
    have m:=principal_mixed_derivatives (da.differentiableAt (by decide)) (db.differentiableAt (by decide)) dn
      (dk.differentiableAt (by decide)) (dl.differentiableAt (by decide)) hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2 (h.mono fun _ e=>⟨e.1,e.2.1,e.2.2.1⟩)
    exact ⟨m.1,m.2,principal_diagonal_derivative (da.differentiableAt (by decide)) (db.differentiableAt (by decide)) (dn.differentiableAt (by decide))
      (h.mono fun _ e=>e.1) m.1 hx.2.1⟩
  have ea : Ericksen.Tilt.dir A A =ᶠ[𝓝 z] fun x=>(-k x) • N x:=jets.mono fun _ h=>h.2.2
  have eb : Ericksen.Tilt.dir B A =ᶠ[𝓝 z] fun _=>0:=jets.mono fun _ h=>h.2.1
  have h:=law.self_of_nhds
  have eq:=sphere_vector_commutator B A A z sa (sb.differentiableAt (by decide)) (sa.differentiableAt (by decide))
  have br : bracket B A z=0:=by change fderiv ℝ A z (B z)-fderiv ℝ B z (A z)=0;rw [jets.self_of_nhds.1,jets.self_of_nhds.2.1,sub_self]
  rw [br,map_zero] at eq
  change fderiv ℝ (Ericksen.Tilt.dir A A) z (B z)-fderiv ℝ (Ericksen.Tilt.dir B A) z (A z)=0 at eq
  rw [ea.fderiv_eq,eb.fderiv_eq,fderiv_const,((sk.differentiableAt (by decide)).neg.hasFDerivAt.smul (sn.differentiableAt (by decide)).hasFDerivAt).fderiv] at eq
  change (-k z) • fderiv ℝ N z (B z)+fderiv ℝ (fun x=> -k x) z (B z) • N z-0=0 at eq
  rw [fderiv_neg,ContinuousLinearMap.neg_apply,h.2.2.2.2.1,neg_zero,zero_smul,add_zero,sub_zero,h.2.2.1,smul_smul] at eq
  have nz : B z≠0:=by intro e;have bb : dot (B z) (B z)=1:=h.1 1 1;rw [e] at bb;simp [dot] at bb
  simpa only [neg_mul,neg_eq_zero] using (smul_eq_zero.mp eq).resolve_right nz
end
end Ericksen.Variable
