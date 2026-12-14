import Ericksen.SecondDirectionCylinder

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Matrix

/-- The three zero-dilation columns B(S), as a real linear map. -/
def killingColumns (d : V) (S : Vec 17) : V →ₗ[ℝ] Vec 17 where
  toFun v:=motionColumns d S (Fin.snoc v 0)
  map_add' v w:=by
    ext j; simp only [motionColumns,Fin.snoc_castSucc,show (3:Fin 4)=Fin.last 3 from rfl,Fin.snoc_last,zero_mul,add_zero,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a v:=by
    ext j; simp only [motionColumns,Fin.snoc_castSucc,show (3:Fin 4)=Fin.last 3 from rfl,Fin.snoc_last,zero_mul,add_zero,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc,RingHom.id_apply]

/-- In the absence of a marked cylinder, any prescribed nonzero measured
kernel vector generates the entire zero-rate kernel, and B(S) has rank two. -/
theorem rank_two_without_cylinder {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (ns : s.spin≠0) (nt : t.spin≠0)
    (ps : dot s.spin s.translation=0) (pt : dot t.spin t.translation=0) (off : s.field f.chart.base.coords≠0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x))
    (slope : forceSlope (placed f.chart) s f.chart.base.coords≠0 ∨ forceSlope (inverseCoord f.chart) t f.point≠0)
    (none : ¬ Nonempty (MarkedCylinder f.chart)) (u : V) (nonzero : u≠0)
    (ker : motionColumns d f.state (Fin.snoc u 0)=0) :
    LinearMap.ker (killingColumns d f.state)=Submodule.span ℝ {u} ∧
    Module.finrank ℝ (LinearMap.range (killingColumns d f.state))=2 := by
  let B:=killingColumns d f.state
  have line : LinearMap.ker B=Submodule.span ℝ {u} := by
    apply le_antisymm
    · intro w hw
      by_contra outside
      exact none (cylinder_of_second_kernel f pos inj s t ns nt ps pt off push slope
        ⟨u,w,nonzero,fun a eq=>outside (eq ▸ (Submodule.span ℝ {u}).smul_mem a (Submodule.subset_span (Set.mem_singleton u))),ker,hw⟩).1
    · apply Submodule.span_le.mpr; intro w eq; simpa only [Set.mem_singleton_iff.mp eq] using ker
  have rank:=B.finrank_range_add_finrank_ker
  rw [line,finrank_span_singleton nonzero] at rank
  have total : Module.finrank ℝ V=3 := by simp [V]
  exact ⟨line,by change Module.finrank ℝ (LinearMap.range B)=2; omega⟩

/-- Over any field, including the complex numbers, a rank-two map on three
coordinates has at most two kernel vectors at a specified nonzero quadratic
level. This uses the bilinear square sum, with no complex conjugation. -/
theorem rank_two_speed_fiber {K : Type*} [Field K] (B : (Fin 3 → K) →ₗ[K] (Fin 17 → K))
    (rank : Module.finrank K (LinearMap.range B)=2) {u w : Fin 3 → K}
    (ku : B u=0) (kw : B w=0) {G : K} (nonzero : G≠0)
    (su : ∑ i,(u i)^2=G) (sw : ∑ i,(w i)^2=G) : w=u ∨ w= -u := by
  have nz : u≠0 := by intro eq; rw [eq] at su; simp at su; exact nonzero su.symm
  have hu : Submodule.span K {u}≤LinearMap.ker B := by
    apply Submodule.span_le.mpr; rintro x (rfl : x=u); exact ku
  have dim := B.finrank_range_add_finrank_ker
  rw [rank] at dim
  have space : Module.finrank K (Fin 3 → K)=3 := by simp
  have same : Submodule.span K {u}=LinearMap.ker B := Submodule.eq_of_le_of_finrank_eq hu (by rw [finrank_span_singleton nz]; omega)
  have mem : w∈Submodule.span K {u} := same ▸ kw
  obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp mem
  subst w
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,←Finset.mul_sum,su] at sw
  have sq : a^2=1 := mul_right_cancel₀ nonzero (sw.trans (one_mul G).symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show a^2=(1:K)^2 by simpa using sq) with pos|neg
  · left; rw [pos,one_smul]
  · right; rw [neg,neg_one_smul]

end
end Ericksen.Plane
