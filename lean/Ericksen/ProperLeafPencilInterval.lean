import Ericksen.ProperLeafPencil
import Ericksen.ProperLeafCurvature
namespace Ericksen.OneTwist
open Set Filter Topology
noncomputable section

/-- A physical pencil with distinct fixed real eigenvalues supplies a single
differentiable signed gap on the whole pivot interval. It gives the measured
spectral entries used in (N9), also for an indefinite leaf. -/
theorem proper_leaf_recover_gap {a z α ex ez σ δ : ℝ} {F P R U : ℝ → ℝ}
    (sx : ex^2=1) (sz : ez^2=1) (distinct : 0<σ^2-4*δ)
    (df : ∀ x∈Ioo a z,DifferentiableAt ℝ F x ∧ DifferentiableAt ℝ R x)
    (pivot : ∀ x∈Ioo a z, -x*F x≠0)
    (trace : ∀ x∈Ioo a z,ex*P x+ez*U x=σ)
    (det : ∀ x∈Ioo a z,ex*ez*(P x*U x-(R x)^2)=δ)
    (comm : ∀ x∈Ioo a z,(ex*(α+x^2*F x)-ez*F x)*R x= -x*F x*(ex*P x-ez*U x)) :
    ∃ m : ℝ,∃ D : ℝ → ℝ,0<m ∧ ∀ x∈Ioo a z,
      let T:=properLeafTrace α ex ez F x
      (DifferentiableAt ℝ D x ∧ D x≠0) ∧ D x^2=T^2-4*(ex*ez)*α*F x ∧
      P x=σ/2*ex+m/D x*(α+x^2*F x-T/2*ex) ∧
      R x=m/D x*(-x*F x) ∧ U x=σ/2*ez+m/D x*(F x-T/2*ez) := by
  let m:=Real.sqrt (σ^2-4*δ)
  have mp : 0<m := Real.sqrt_pos.mpr distinct
  have m2 : m^2=σ^2-4*δ := Real.sq_sqrt distinct.le
  let l:=fun x=>R x/(-x*F x)
  refine ⟨m,fun x=>m/l x,mp,?_⟩
  intro x hx T
  let t:=ex*(α+x^2*F x)+ez*F x
  have et : t=T := by
    change ex*(α+x^2*F x)+ez*F x=ex*(α+(x^2+ex*ez)*F x)
    linear_combination -ez*F x*sx
  obtain ⟨hP,hR,hU⟩:=proper_leaf_commuting_pencil sx sz (pivot x hx) (trace x hx) (comm x hx)
  have g:=proper_leaf_pencil_gap sx sz (det x hx) hP hR hU
  change l x^2*(t^2-4*ex*ez*((α+x^2*F x)*F x-(-x*F x)^2))=σ^2-4*δ at g
  rw [(proper_leaf_shape_contractions α x (F x) 0).1,et] at g
  have ln : l x≠0 := by intro dead;rw [dead] at g;linarith
  have ld : DifferentiableAt ℝ l x :=
    (df x hx).2.div (differentiableAt_id.neg.mul (df x hx).1) (pivot x hx)
  have coeff : m/(m/l x)=l x := by field_simp [mp.ne',ln]
  refine ⟨⟨(differentiableAt_const m).div ld ln,div_ne_zero mp.ne' ln⟩,?_,?_,?_,?_⟩
  · rw [div_pow,m2,←g];field_simp [ln];ring
  · change P x=σ/2*ex+m/(m/l x)*(α+x^2*F x-T/2*ex)
    rw [coeff,←et];exact hP
  · change R x=m/(m/l x)*(-x*F x)
    rw [coeff];exact hR
  · change U x=σ/2*ez+m/(m/l x)*(F x-T/2*ez)
    rw [coeff,←et];exact hU

/-- Fixed-time homogeneous leaf obstruction from the actual linearized
Cartesian curvature, two fixed spectral readings, commutation, and the scalar
balance. The signed gap, (N8), (N9), and profile constants are conclusions
of the argument. The interval is a nonzero off-diagonal pivot of fixed sign. -/
theorem proper_homogeneous_pencil_impossible {a z α ex ez s k σ δ : ℝ} {g F P R U : ℝ → ℝ}
    (width : a<z) (sx : ex^2=1) (sz : ez^2=1) (sign : s=1 ∨ s= -1)
    (pos : ∀ x∈Ioo a z,0<s*(x^2+ex*ez)) (ha : α≠0) (pivot : ∀ x∈Ioo a z,-x*F x≠0)
    (reg : ∀ x∈Ioo a z,HasDerivAt g (F x) x ∧ DifferentiableAt ℝ F x)
    (balance : ∀ x∈Ioo a z,(x^2+ex*ez)*F x-x*g x=k)
    (smooth : ∀ x∈Ioo a z,∀ f∈({P,R,U} : Set (ℝ → ℝ)),DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x)
    (distinct : 0<σ^2-4*δ) (trace : ∀ x∈Ioo a z,ex*P x+ez*U x=σ)
    (det : ∀ x∈Ioo a z,ex*ez*(P x*U x-(R x)^2)=δ)
    (comm : ∀ x∈Ioo a z,(ex*(α+x^2*F x)-ez*F x)*R x= -x*F x*(ex*P x-ez*U x))
    (curvature : ∀ x∈Ioo a z,properLeafCurvature P R U x=α*F x) : False := by
  obtain ⟨m,D,_,gap⟩:=proper_leaf_recover_gap sx sz distinct
    (fun x hx=>⟨(reg x hx).2,(smooth x hx R (by simp)).1⟩) pivot trace det comm
  obtain ⟨x,hx⟩:=nonempty_Ioo.mpr width
  let Q:=fun t=>deriv P t+2*t*deriv R t+t^2*deriv U t
  apply proper_leaf_n8_n9_impossible (D:=D) (Q:=Q) (m:=m) width sx sz sign pos
    ⟨x,hx,mul_ne_zero ha (right_ne_zero_of_mul (pivot x hx))⟩ (fun t h=>(reg t h).1) balance
    (fun t h=>(gap t h).1) (fun t h=>(gap t h).2.1)
  · intro t ht
    have near : ∀ᶠ y in 𝓝 t,DifferentiableAt ℝ P y ∧ DifferentiableAt ℝ R y ∧ DifferentiableAt ℝ U y := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
      exact ⟨(smooth y hy P (by simp)).1,(smooth y hy R (by simp)).1,(smooth y hy U (by simp)).1⟩
    convert proper_leaf_curvature_contraction near (smooth t ht P (by simp)).2 (smooth t ht R (by simp)).2
      (smooth t ht U (by simp)).2 (curvature t ht) using 1
    ring
  · intro t ht
    apply proper_leaf_spectral_contraction (c:=σ/2) (reg t ht).2 (gap t ht).1.1 (gap t ht).1.2
    filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
    exact (gap y hy).2.2
end
end Ericksen.OneTwist
