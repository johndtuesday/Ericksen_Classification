import Ericksen.UnitSectionCoordinates

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Unit dyadic radii in the physical ruler. -/
def poleDyadic (n : ℕ) : ℝ := (1/2:ℝ)^n

/-- A positive argument at most one lies between two adjacent dyadic radii. -/
theorem pole_dyadic_bracket {u : ℝ} (pu : 0<u) (hu : u≤1) :
    ∃ n : ℕ,u≤poleDyadic n ∧ poleDyadic n<2*u := by
  obtain ⟨n,h,j⟩:=exists_nat_pow_near_of_lt_one pu hu (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
  refine ⟨n,j,?_⟩;rw [pow_succ] at h;unfold poleDyadic;linarith

/-- Unbounded linear growth ratios of a monotone envelope are already detected at dyadic radii. -/
theorem pole_dyadic_unbounded (M : ℝ→ℝ) (mono : MonotoneOn M (Ioc 0 1))
    (unb : ∀ C : ℝ,∃ u∈Ioc (0:ℝ) 1,C*u<M u) :
    ∀ C : ℝ,∃ n,M (poleDyadic n)/poleDyadic n>C := by
  intro C
  let B:=max 1 C
  obtain ⟨u,pu,hi⟩:=unb (2*B)
  obtain ⟨n,cover,twice⟩:=pole_dyadic_bracket pu.1 pu.2
  have pos : 0<poleDyadic n:=pow_pos (by norm_num) _
  have bound:=mono pu (show poleDyadic n∈Ioc (0:ℝ) 1 from ⟨pos,pow_le_one₀ (by norm_num) (by norm_num)⟩) cover
  have grow:=mul_le_mul_of_nonneg_left twice.le (show 0≤B from (zero_le_one.trans (le_max_left ..)))
  refine ⟨n,(lt_div_iff₀ pos).mpr ?_⟩
  calc
    C*poleDyadic n ≤ B*poleDyadic n:=mul_le_mul_of_nonneg_right (le_max_right ..) pos.le
    _ ≤ 2*B*u:=by linarith
    _ < _:=hi.trans_le bound

/-- Unbounded sequence values admit strictly increasing record indices above
every prescribed level. The preceding value is bounded at each selected index. -/
theorem pole_strict_records (a : ℕ→ℝ) (unb : ∀ b : ℝ,∃ n,b<a n) :
    ∃ j : ℕ→ℕ,StrictMono j ∧ Tendsto (a ∘ j) atTop atTop ∧
      ∀ n,0<j n ∧ ∀ k,j n>k → a k<a (j n) := by
  classical
  let B (n : ℕ):=max (n:ℝ) (∑ k∈Finset.range (n+1),|a k|)
  let j (n : ℕ):=Nat.find (unb (B n))
  have gt (n) : B n<a (j n):=Nat.find_spec (unb (B n))
  have pre {k n : ℕ} (h : k≤n) : a k≤B n:=by
    apply (le_abs_self _).trans
    apply le_trans _ (le_max_right ..)
    exact Finset.single_le_sum (fun i _=>abs_nonneg (a i)) (Finset.mem_range.mpr (by omega : k<n+1))
  have lt (n) : n<j n:=by by_contra! h;exact (not_le_of_gt (gt n)) (pre h)
  have recd (n k) (hk : k<j n) : a k<a (j n):=
    (le_of_not_gt (Nat.find_min (unb (B n)) hk)).trans_lt (gt n)
  obtain ⟨σ,ms,mj⟩:=strictMono_subseq_of_id_le (fun n=>(lt n).le)
  have growth : Tendsto (fun n=>a (j n)) atTop atTop:=tendsto_atTop_mono (fun n=>(le_max_left ..).trans (gt n).le) tendsto_natCast_atTop_atTop
  exact ⟨j ∘ σ,mj,growth.comp ms.tendsto_atTop,fun n=>⟨Nat.zero_lt_of_lt (lt _),recd _⟩⟩

/-- Under failure of the linear estimate, strictly decreasing dyadic scales tend
to zero with unbounded ratio, while doubling their radius at most doubles the envelope. -/
theorem pole_dyadic_record_scales (M : ℝ→ℝ) (mono : MonotoneOn M (Ioc 0 1))
    (unb : ∀ C : ℝ,∃ u∈Ioc (0:ℝ) 1,C*u<M u) :
    ∃ j : ℕ→ℕ,StrictMono j ∧ Tendsto (fun n=>poleDyadic (j n)) atTop (𝓝 0) ∧
      Tendsto (fun n=>M (poleDyadic (j n))/poleDyadic (j n)) atTop atTop ∧
      ∀ n,0<poleDyadic (j n) ∧ 2*poleDyadic (j n)≤1 ∧ M (2*poleDyadic (j n))≤2*M (poleDyadic (j n)) := by
  let a:=fun n=>M (poleDyadic n)/poleDyadic n
  obtain ⟨j,monoJ,grow,recJ⟩:=pole_strict_records a (pole_dyadic_unbounded M mono unb)
  refine ⟨j,monoJ,(tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)).comp monoJ.tendsto_atTop,grow,?_⟩
  intro n
  obtain ⟨i,hi⟩:=Nat.exists_eq_succ_of_ne_zero (recJ n).1.ne'
  have prev:=((recJ n).2 i (by omega)).le
  have pos : 0<poleDyadic i:=pow_pos (by norm_num) _
  have twice : 2*poleDyadic (j n)=poleDyadic i:=by rw [hi,poleDyadic,pow_succ,poleDyadic];ring
  have pj : 0<poleDyadic (j n):=pow_pos (by norm_num) _
  refine ⟨pj,twice ▸ pow_le_one₀ (by norm_num) (by norm_num),?_⟩
  have h:=(div_le_div_iff₀ pos pj).mp prev
  rw [←twice] at h
  exact (le_of_mul_le_mul_right (by linarith only [h] : M (2*poleDyadic (j n))*poleDyadic (j n)≤2*M (poleDyadic (j n))*poleDyadic (j n)) pj)

end
end Ericksen.Plane.Dilation
