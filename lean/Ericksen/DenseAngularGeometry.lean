import Ericksen.PhysicalRadiusNormalization

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Matrix Meridian

/-- Actual squared norm, azimuthal stretch and signed latitude at one
physical unit-meridian mark. The lower norm bound and the radius bound
use only the fixed spatial trace and angular rate. -/
theorem physical_unit_arc_bounds {d : V} {G : P → P} {k t : ℝ} (ht : t∈Ioo (-1:ℝ) 1)
    (m : RealizedMeridianMark d G k (unitMeridian t)) :
    let T := (diagonal d).trace
    let N := meridianNormProfile G t
    let y := meridianLatitude G t
    0<N ∧ 1≤T^2*N ∧ N≤T ∧ k^2*N*(1-y^2)≤T*(1-t^2) := by
  intro T N y
  have w : 0<1-t^2 := by nlinarith only [mul_pos (sub_pos.mpr ht.2) (show 0<1+t by linarith only [ht.1])]
  have hr : 0<unitMeridian t 0 := Real.sqrt_pos.mpr w
  obtain ⟨pr,_,ang,dist⟩ := realized_meridian_distortion hr m
  have h := dist (unitMeridian t); dsimp only at h
  rw [(realized_meridian_euler m).2] at h
  have sq : (unitMeridian t 0)^2=1-t^2 := Real.sq_sqrt w.le
  have len : (unitMeridian t 0)^2+(unitMeridian t 1)^2=1 := by rw [sq]; change 1-t^2+t^2=1; ring
  rw [len,mul_one] at h
  have pn : 0<N := add_pos_of_pos_of_nonneg (sq_pos_of_pos pr) (sq_nonneg _)
  have lat : N*(1-y^2)=(G (unitMeridian t) 0)^2 := by
    dsimp only [y,meridianLatitude]; change N*(1-(_/Real.sqrt N)^2)=_
    rw [div_pow,Real.sq_sqrt pn.le]; field_simp [pn.ne']; dsimp [N,meridianNormProfile]; ring
  refine ⟨pn,h.2,h.1,?_⟩
  rw [mul_assoc,lat]
  rw [div_pow] at ang
  have a := (div_le_iff₀ (sq_pos_of_pos hr)).mp ang
  rw [sq] at a
  linear_combination a

/-- Pointwise physical norm bounds on a synchronised dense set of
interior angular labels give upper and positive lower bounds on the
entire open arc for a continuous scalar norm. -/
theorem dense_physical_norm_floor {d : V} {k : ℝ} {N : ℝ → ℝ} {S : Set ℝ}
    (dense : Ioo (-1:ℝ) 1 ⊆ closure S) (inside : S ⊆ Ioo (-1:ℝ) 1)
    (cont : ContinuousOn N (Ioo (-1:ℝ) 1))
    (physical : ∀ t ∈ S,∃ G : P → P,Nonempty (RealizedMeridianMark d G k (unitMeridian t)) ∧ N t=meridianNormProfile G t) :
    ∃ l M : ℝ,0<l ∧ ∀ t ∈ Ioo (-1:ℝ) 1,l≤N t ∧ |N t|≤M := by
  let T := (diagonal d).trace
  have sample : S.Nonempty := by
    by_contra! empty
    have h := dense (show (0:ℝ)∈Ioo (-1:ℝ) 1 by constructor <;> norm_num)
    rw [empty,closure_empty] at h; exact h
  have facts (t : ℝ) (ht : t∈S) : 0<N t ∧ 1≤T^2*N t ∧ N t≤T := by
    obtain ⟨G,⟨m⟩,same⟩ := physical t ht
    obtain ⟨pn,lo,hi,_⟩ := physical_unit_arc_bounds (inside ht) m
    rw [same]; exact ⟨pn,lo,hi⟩
  obtain ⟨z,hz⟩ := sample
  have posT := (facts z hz).1.trans_le (facts z hz).2.2
  let l := 1/T^2
  have lo : ∀ t ∈ S,l≤N t := fun t ht => (div_le_iff₀ (sq_pos_of_pos posT)).mpr (by simpa only [mul_comm] using (facts t ht).2.1)
  have high : ∀ t ∈ S,N t≤T := fun t ht => (facts t ht).2.2
  have hl : 0<l := one_div_pos.mpr (sq_pos_of_pos posT)
  refine ⟨l,T,hl,?_⟩
  intro t ht
  have lower := ContinuousWithinAt.closure_le (dense ht) continuousWithinAt_const ((cont t ht).mono inside) lo
  have upper := ContinuousWithinAt.closure_le (dense ht) ((cont t ht).mono inside) continuousWithinAt_const high
  exact ⟨lower,by rw [abs_of_pos (hl.trans_le lower)]; exact upper⟩

end
end Ericksen.Plane
