import AppendixJ.CurveRate

namespace Ericksen.AppendixJ
open Matrix Module
variable {K X : Type*} [Field K] [Algebra ℂ K] {D : CurveOrders K X}
variable {L : CurveLines D} {F : CurveFrame K} {p v μ f : Fin 3 → K}

/-- A shortcut to the first pressure descent. If f(v) were nonzero,
its weight-one transport would force the vertical rate to be one. -/
theorem pressure_kills_kernel (lift : VerticalTriple F p 1) (kill : VerticalTriple F v 0)
    (trans : ∀ i, frameDerivative F i v = μ i • v) (rate : CenterRate (p ⬝ᵥ μ))
    (closed : ClosedRow F f) : v ⬝ᵥ f = 0 := by
  have h := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun i _ => congrArg (fun t => p i * t) (pressure_on_kernel closed kill trans i))
  simp only [mul_add,← mul_assoc,Finset.sum_add_distrib,← Finset.sum_mul,lift.base,lift.scale,
    zero_add,one_mul] at h
  apply (mul_eq_zero.mp (show (p ⬝ᵥ μ-1)*(v ⬝ᵥ f) = 0 from ?_)).resolve_left rate.angular
  rw [sub_mul,one_mul,sub_eq_zero]
  exact h.symm

theorem pressure_kills_euler (R : CurveResidues L F p v)
    (charts : MovingCharts L F v) (lift : VerticalTriple F p 1) (kill : VerticalTriple F v 0)
    (closed : ClosedRow F f) (ann : v ⬝ᵥ f = 0)
    (reg : ∀ x i, L.scaleFrame x * f i ∈ D.regular x) : p ⬝ᵥ f = 0 := by
  have ker := chart_kernel_basis charts kill
  obtain ⟨r,h⟩ := R.constants _ (vertical_value_constant ker lift closed ann)
  have trivial : FrameDegree D (fun _ => 1) L.places 0 :=
    ⟨fun _ => one_ne_zero,fun x _ => order_one D x,by simp [order_one]⟩
  have sum := basic_residue_sum R charts lift kill h ann trivial (by
    intro x i
    simpa [logRow] using reg x i)
  have degree : ∑ x ∈ L.places, (D.ord x (L.scaleFrame x) : ℂ) = L.l := by
    exact_mod_cast L.scale.degree
  simp only [order_one,Int.cast_zero,zero_sub,Finset.sum_neg_distrib,
    ← Finset.mul_sum,degree,neg_eq_zero] at sum
  have nz : (L.l : ℂ) ≠ 0 := by exact_mod_cast L.positive.ne'
  rw [h,(mul_eq_zero.mp sum).resolve_right nz,map_zero]

/-- A closed regular pressure kills the entire two-plane of vertical
triples, including any changed lift. No pressure potential is required. -/
theorem pressure_vertical_zero (R : CurveResidues L F p v) (charts : MovingCharts L F v)
    (sp : RegularSpatial L F) (jac : FrameJacobi F)
    (lift : VerticalTriple F p 1) (kill : VerticalTriple F v 0)
    (closed : ClosedRow F f) (reg : ∀ x i, L.scaleFrame x * f i ∈ D.regular x)
    {z : Fin 3 → K} {a : K} (hz : VerticalTriple F z a) : z ⬝ᵥ f = 0 := by
  have ker := chart_kernel_basis charts kill
  obtain ⟨μ,t⟩ := kernel_transport ker
  have rate := transport_nonresonance R charts sp jac lift kill t
  have u := pressure_kills_kernel lift kill t rate closed
  have w := pressure_kills_euler R charts lift kill closed u reg
  have eq : VerticalTriple F (z-a • p) 0 := by
    constructor
    · intro g
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,mul_assoc,Finset.sum_sub_distrib,
        ← Finset.mul_sum,hz.base,lift.base,mul_zero,sub_zero]
    · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,mul_assoc,Finset.sum_sub_distrib,
        ← Finset.mul_sum,hz.scale,lift.scale,mul_one,sub_self]
  obtain ⟨t,ht⟩ := ker.2.2 _ eq
  rw [sub_eq_iff_eq_add.mp ht,add_dotProduct,smul_dotProduct,smul_dotProduct,u,w,
    smul_zero,smul_zero,zero_add]

/-- Any finite family of such pressures has rank at most one. -/
theorem curve_pressure_rank {ι : Type*} [Fintype ι] (B : Matrix ι (Fin 3) K)
    (R : CurveResidues L F p v) (charts : MovingCharts L F v)
    (sp : RegularSpatial L F) (jac : FrameJacobi F)
    (lift : VerticalTriple F p 1) (kill : VerticalTriple F v 0)
    (closed : ∀ j, ClosedRow F (B j))
    (reg : ∀ j x i, L.scaleFrame x * B j i ∈ D.regular x) : B.rank ≤ 1 := by
  let W := LinearMap.ker B.mulVecLin
  have mem (z : Fin 3 → K) (a) (h : VerticalTriple F z a) : z ∈ W := by
    apply LinearMap.mem_ker.mpr
    funext j
    change B j ⬝ᵥ z = 0
    rw [dotProduct_comm]
    exact pressure_vertical_zero R charts sp jac lift kill (closed j) (reg j) h
  let w : W := ⟨v,mem v 0 kill⟩
  have nw : w ≠ 0 := fun h => (chart_kernel_basis charts kill).1 (congrArg Subtype.val h)
  haveI : Nontrivial W := ⟨w,0,nw⟩
  have pos : 0 < finrank K W := finrank_pos
  have d := B.mulVecLin.finrank_range_add_finrank_ker
  change B.rank + finrank K W = _ at d
  simp only [Module.finrank_pi,Fintype.card_fin] at d
  by_contra! large
  have one : finrank K W = 1 := by omega
  obtain ⟨t,ht⟩ := (finrank_eq_one_iff_of_nonzero' (K := K) w nw).mp one ⟨p,mem p 1 lift⟩
  have q : t • v = p := congrArg Subtype.val ht
  have e : p ⬝ᵥ F.h = 1 := lift.scale
  rw [← q,smul_dotProduct,show v ⬝ᵥ F.h = 0 from kill.scale,smul_zero] at e
  exact zero_ne_one e

end Ericksen.AppendixJ
