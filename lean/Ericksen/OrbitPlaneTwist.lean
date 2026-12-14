import Ericksen.MirrorTwists
import Ericksen.OrbitPushforward

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Frame Compatibility Cartesian Matrix
noncomputable section

private theorem column_inner {A : V → Mat} {x : V} (orth : (A x).transpose*A x=1) (i j : Fin 3) :
    dot (principalColumn A i x) (principalColumn A j x)=(1:Mat) i j := by
  simpa [dot,principalColumn_apply,mul_apply] using congrArg (fun M : Mat => M i j) orth

/-- A nonzero Euclidean Killing field tangent to the orthogonal plane of
a transported principal column on a neighborhood forces the corresponding
Frobenius coefficient to vanish at the mark. -/
theorem twist_zero_of_tangent_killing {A : V → Mat} {x : V} (Y : Generator 0) (i : Fin 3)
    (orth : ∀ᶠ z in 𝓝 x,(A z).transpose*A z=1)
    (sm : ∀ j,DifferentiableAt ℝ (principalColumn A j) x) (nz : Y.field x≠0)
    (transport : fderiv ℝ (principalColumn A i) x (Y.field x)=Y.rotation (principalColumn A i x))
    (tangent : (fun z => dot (principalColumn A i z) (Y.field z)) =ᶠ[𝓝 x] fun _ => 0) :
    principalTwist A i x=0 := by
  let e := principalColumn A
  let j := Spectrum.nextIndex i
  let k := Spectrum.lastIndex i
  let v := Y.field x
  let D := fderiv ℝ (e i) x
  let B := fun u w : V => dot (D u) w-dot (D w) u
  have deriv {a b : V → V} (da : DifferentiableAt ℝ a x) (db : DifferentiableAt ℝ b x)
      {c : ℝ} (flat : (fun z => dot (a z) (b z)) =ᶠ[𝓝 x] fun _ => c) (u : V) :
      dot (fderiv ℝ a x u) (b x)+dot (a x) (fderiv ℝ b x u)=0 := by
    have h := Tilt.dot_derivative (fun _ => u) a b da db
    change fderiv ℝ _ x u=_ at h
    simpa [flat.fderiv_eq] using h.symm
  have dy : HasFDerivAt Y.field Y.rotation x := by
    simpa [Generator.field] using (Y.rotation.hasFDerivAt (x:=x)).add_const Y.translation
  have kernel (u : V) : B v u=0 := by
    have h := deriv (sm i) dy.differentiableAt tangent u
    rw [dy.fderiv] at h
    change dot (fderiv ℝ (principalColumn A i) x (Y.field x)) u-dot (D u) v=0
    rw [transport]
    linear_combination Y.skew (e i x) u-h
  have metric (a b : Fin 3) : (fun z => dot (e a z) (e b z)) =ᶠ[𝓝 x] fun _ => (1:Mat) a b :=
    orth.mono fun _ h => column_inner h a b
  have fj := deriv (sm i) (sm j) (metric i j) (e k x)
  have fk := deriv (sm i) (sm k) (metric i k) (e j x)
  have twist : principalTwist A i x= -B (e j x) (e k x) := by
    change dotProduct (e i x) (_-_) = _
    rw [dotProduct_sub]; change dot (e i x) _-dot (e i x) _= -(dot (D _) _-dot (D _) _)
    linear_combination fk-fj
  let coeff := (A x).transpose.mulVec v
  have ci : coeff i=0 := by
    change (∑ a, A x a i*v a)=0
    simpa [dot,principalColumn_apply,v] using tangent.self_of_nhds
  have expansion : v=coeff j • e j x+coeff k • e k x := by
    have eq : (A x).mulVec coeff=v := by
      rw [show coeff=(A x).transpose.mulVec v from rfl,mulVec_mulVec,mul_eq_one_comm.mp orth.self_of_nhds,one_mulVec]
    rw [←eq]
    ext n; change _=coeff j*principalColumn A j x n+coeff k*principalColumn A k x n
    simp only [principalColumn_apply,mulVec,dotProduct,Fin.sum_univ_three]
    fin_cases i <;> dsimp [j,k,Spectrum.nextIndex,Spectrum.lastIndex] at * <;> rw [ci] <;> ring
  have lin (u : V) : B v u=coeff j*B (e j x) u+coeff k*B (e k x) u := by
    conv_lhs => rw [expansion]
    simp [B,map_add,map_smul,dot,Fin.sum_univ_three,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have eqj := (lin (e j x)).symm.trans (kernel _)
  have eqk := (lin (e k x)).symm.trans (kernel _)
  have self (u : V) : B u u=0 := sub_self _
  have skew (u w : V) : B u w= -B w u := by dsimp [B]; ring
  rw [self,mul_zero,zero_add,skew (e k x) (e j x),mul_neg,neg_eq_zero] at eqj
  rw [self,mul_zero,add_zero] at eqk
  rw [twist,neg_eq_zero]
  rcases mul_eq_zero.mp eqj with z₁ | done
  · rcases mul_eq_zero.mp eqk with z₂ | done
    · exact False.elim (nz (by simpa [z₁,z₂] using expansion))
    · exact done
  · exact done

end
end Ericksen.Plane.Meridian
