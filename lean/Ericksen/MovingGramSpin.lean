import Ericksen.RotationClosureAlternative

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility

/-- The derivatives of a frame of constant Gram matrix have skew pairings
in each direction, even when the frame is given only as a germ. -/
theorem gram_direction_skew (E : Fin 3 → V → V) (w : V) (x v : V)
    (reg : ∀ j,DifferentiableAt ℝ (E j) x)
    (metric : ∀ᶠ z in 𝓝 x,gram (fun j=>E j z) w) (j k : Fin 3) :
    dot (fderiv ℝ (E j) x v) (E k x)+dot (E j x) (fderiv ℝ (E k) x v)=0 := by
  let e (i a : Fin 3) := fun z => E i z a
  have diff (i a) : DifferentiableAt ℝ (e i a) x := differentiableAt_pi.mp (reg i) a
  have constant : (fun z=>∑ a,e j a z*e k a z) =ᶠ[𝓝 x] fun _=>if j=k then w j else 0 :=
    metric.mono fun z g=>g j k
  have deriv:=dot_derivative (e j) (e k) (fun _=>v) x (diff j) (diff k)
  simp only [along,constant.fderiv_eq,fderiv_const,ContinuousLinearMap.zero_apply,Finset.sum_add_distrib] at deriv
  simpa only [dot,fderiv_pi (diff j),fderiv_pi (diff k),ContinuousLinearMap.pi_apply,e] using deriv.symm

/-- Two skew discrepancies related by the inverse Jacobian vanish because
the unit and simple-spectrum Gram forms have no common infinitesimal isotropy. -/
theorem paired_column_error_zero (d : V) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D : V →L[ℝ] V) (E A Z : Fin 3 → V) (col : ∀ i,D (E i)=A i)
    (gr : gram E d) (unit : gram A (fun _=>1))
    (sp : ∀ i j,dot (Z i) (E j)+dot (E i) (Z j)=0)
    (mt : ∀ i j,dot (D (Z i)) (A j)+dot (A i) (D (Z j))=0) : ∀ i,Z i=0 := by
  let a i := rulerCoords d E (Z i)
  have ex (i) : ∑ j,a i j • E j=Z i := ruler_expansion d E gr (fun j=>(pos j).ne') _
  have mx (i) : ∑ j,a i j • A j=D (Z i) := by rw [←ex,map_sum]; simp only [map_smul,col]
  have entry (F : Fin 3 → V) (w : V) (g : gram F w) (i j : Fin 3) :
      dot (∑ k,a i k • F k) (F j)=a i j*w j := by
    simpa only [dot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using dot_combination g (a i) j
  have zero (i j) : a i j=0 := by
    have h:=sp i j
    have m:=mt i j
    rw [show dot (E i) (Z j)=dot (Z j) (E i) from dotProduct_comm _ _,←ex i,←ex j,entry E d gr,entry E d gr] at h
    rw [show dot (A i) (D (Z j))=dot (D (Z j)) (A i) from dotProduct_comm _ _,←mx i,←mx j,
      entry A _ unit,entry A _ unit] at m
    simp only [mul_one] at m
    by_cases eq : i=j
    · subst j; linarith
    · apply (mul_eq_zero.mp (show a i j*(d j-d i)=0 by linear_combination h-d i*m)).resolve_right
      exact sub_ne_zero.mpr (fun e=>eq (inj e.symm))
  intro i
  rw [←ex]; simp [zero]

/-- Differentiation of a matched rigid motion along the physical velocity
carries each of the two signed frame columns with its own ambient rotation. -/
theorem matched_moving_columns (ψ : V → V) (x : V) (reg : ContDiffAt ℝ 2 ψ x)
    (t s : Generator 0) (matchField : ∀ᶠ z in 𝓝 x,fderiv ℝ ψ z (t.field z)=s.field (ψ z))
    (d : V) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (E A : Fin 3 → V → V) (re : ∀ j,DifferentiableAt ℝ (E j) x)
    (ra : ∀ j,DifferentiableAt ℝ (A j) x)
    (metric : ∀ᶠ z in 𝓝 x,gram (fun i=>E i z) d ∧ gram (fun i=>A i z) (fun _=>1))
    (col : ∀ i,A i =ᶠ[𝓝 x] fun z=>fderiv ℝ ψ z (E i z)) :
    ∀ i,fderiv ℝ (E i) x (t.field x)=t.rotation (E i x) ∧
      fderiv ℝ (A i) x (t.field x)=s.rotation (A i x) := by
  let D:=fderiv ℝ ψ x
  let Z i:=fderiv ℝ (E i) x (t.field x)-t.rotation (E i x)
  have val (i) : D (E i x)=A i x := (col i).self_of_nhds.symm
  have jac:=(reg.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  have law : ∀ᶠ z in 𝓝 x,fderiv ℝ ψ z (t.data.field z)=s.data.field (ψ z) := by
    simpa only [Generator.data_field] using matchField
  have errors (i) : D (Z i)=fderiv ℝ (A i) x (t.field x)-s.rotation (A i x) := by
    have eq:=matched_killing_jet reg t.data s.data law (E i x)
    simp only [Generator.data_field] at eq
    change fderiv ℝ (fderiv ℝ ψ) x (E i x) (t.field x)+D (crossProduct t.spin (E i x))=
      crossProduct s.spin (D (E i x)) at eq
    rw [reg.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) (E i x) (t.field x),
      ←t.rotation_eq_cross,←s.rotation_eq_cross,val] at eq
    have diff:=(jac.hasFDerivAt.clm_apply (re i).hasFDerivAt).congr_of_eventuallyEq (col i)
    have acted:=DFunLike.congr_fun diff.fderiv (t.field x)
    change fderiv ℝ (A i) x (t.field x)=D (fderiv ℝ (E i) x (t.field x))+
      fderiv ℝ (fderiv ℝ ψ) x (t.field x) (E i x) at acted
    dsimp only [Z]; rw [map_sub,acted,←eq]; abel
  have skew (F : Fin 3 → V → V) (w : V) (rot : Generator 0) (dr : ∀ j,DifferentiableAt ℝ (F j) x)
      (g : ∀ᶠ z in 𝓝 x,gram (fun i=>F i z) w) (i j : Fin 3) :
      dot (fderiv ℝ (F i) x (t.field x)-rot.rotation (F i x)) (F j x)+
      dot (F i x) (fderiv ℝ (F j) x (t.field x)-rot.rotation (F j x))=0 := by
    have a:=gram_direction_skew F w x (t.field x) dr g i j
    have b:=rot.skew (F i x) (F j x)
    change dotProduct _ _ + dotProduct _ _ = 0 at a b ⊢
    rw [sub_dotProduct,dotProduct_sub]; linarith
  have z:=paired_column_error_zero d pos inj D (fun i=>E i x) (fun i=>A i x) Z val
    metric.self_of_nhds.1 metric.self_of_nhds.2
    (skew E d t re (metric.mono fun _ h=>h.1))
    (fun i j=>by rw [errors,errors]; exact skew A _ s ra (metric.mono fun _ h=>h.2) i j)
  intro i
  exact ⟨sub_eq_zero.mp (z i),sub_eq_zero.mp (by rw [←errors,z,map_zero])⟩

end
end Ericksen.Plane
