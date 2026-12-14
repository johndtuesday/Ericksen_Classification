import AppendixJ.PoleSpace

set_option maxHeartbeats 1600000
namespace Ericksen.AppendixJ
variable {Y K : Type} [Field K] [Algebra ℂ K] {O : Y → Subring K}
  (U : ∀ y, ResidueCoordinate (O y)) (S : Finset Y) (h : K)

/-- At a pole of h, multiplying a by h-c and increasing the power
of h in the denominator preserves the required leading principal part. -/
theorem correction_regular {R : Subring K} (W : ResidueCoordinate R)
    (h d : K) (pole : h ∉ R) (reg : d ∈ R) (c : ℂ) (m : ℕ) :
    let b := (1 - algebraMap ℂ K c / h)^m * d
    b ∈ R ∧ h * (b-d) ∈ R := by
  have nz : h ≠ 0 := fun e => pole (e.symm ▸ R.zero_mem)
  have r : 1 - algebraMap ℂ K c / h ∈ R := by
    rw [div_eq_mul_inv]
    exact R.sub_mem R.one_mem (R.mul_mem (W.scalar _) (W.pole_inverse pole).mem)
  refine ⟨R.mul_mem (R.pow_mem r _) reg,?_⟩
  induction m with
  | zero => simp [R.zero_mem]
  | succ m ih =>
    rw [pow_succ',mul_assoc]
    have eq (a : K) : h * ((1 - algebraMap ℂ K c / h)*a-d) =
        h*(a-d) - algebraMap ℂ K c*a := by
      rw [sub_mul,one_mul,sub_right_comm,mul_sub,← mul_assoc h (_ / h),mul_div_cancel₀ _ nz]
    rw [eq]
    exact R.sub_mem ih (R.mul_mem (W.scalar _) (R.mul_mem (R.pow_mem r _) reg))

variable (inside : ∀ y ∈ S, h ∉ O y) (away : ∀ y ∉ S, h ∈ O y) (nz : h ≠ 0)
include U inside away nz

/-- Clear the extra poles of an approximant one at a time, keeping its
leading part at all marked places. -/
theorem remove_outside_poles (a : K) (reg : ∀ y ∈ S, a ∈ O y) (T : Finset Y) :
    ∃ (n : ℕ) (b : K), (∀ y ∈ S, b ∈ O y ∧ h*(b-a) ∈ O y) ∧
      ∀ y ∉ S, (y ∈ T ∨ a ∈ O y) → h^n*b ∈ O y := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨0,a,fun y hy => ⟨reg y hy,by simp [(O y).zero_mem]⟩,fun y _ p => by simpa using p⟩
  | insert z T _ ih =>
    obtain ⟨n,d,hd,good⟩ := ih
    by_cases hz : z ∈ S
    · exact ⟨n,d,hd,fun y hy p => good y hy
        (p.imp_left fun m => (Finset.mem_insert.mp m).resolve_left (fun e => hy (e.symm ▸ hz)))⟩
    let c := (U z).val ⟨h,away z hz⟩
    let v := h - algebraMap ℂ K c
    have ev : (U z).AtValue v 0 := by
      have e : (U z).AtValue h c := ⟨_,rfl⟩
      simpa [v] using e.sub ((U z).at_const c)
    obtain ⟨m,kill⟩ := (U z).absorb ev (h^n*d)
    let b := (1 - algebraMap ℂ K c / h)^m * d
    refine ⟨n+m,b,fun y hy => ?_,fun y hy p => ?_⟩
    · obtain ⟨r,w⟩ := correction_regular (U y) h d (inside y hy) (hd y hy).1 c m
      refine ⟨r,?_⟩
      rw [show h*(b-a) = h*(b-d) + h*(d-a) by ring]
      exact (O y).add_mem w (hd y hy).2
    · have eq : h^(n+m)*b = v^m * (h^n*d) := by
        unfold b v
        rw [pow_add,show 1 - algebraMap ℂ K c / h = (h-algebraMap ℂ K c)/h by
          rw [sub_div,div_self nz],div_pow]
        have np := pow_ne_zero m nz
        field_simp
        ring
      rw [eq]
      by_cases e : y = z
      · subst y; exact kill m le_rfl
      · exact (O y).mul_mem ((O y).pow_mem ((O y).sub_mem (away y hy) ((U y).scalar c)) _)
          (good y hy (p.imp_left fun m => (Finset.mem_insert.mp m).resolve_left e))

theorem match_principal_band (poles : ∀ a : K, {y | a ∉ O y}.Finite)
    (approx : ∀ v : ↥S → K, ∃ a : K, ∀ i : ↥S, v i - a ∈ O i.val)
    (x : (i : ↥S) → (U i.val).space) :
    ∃ (n : ℕ) (b : K), (∀ y ∉ S, h^n * b ∈ O y) ∧
      ∀ i : ↥S, b ∈ O i.val ∧ h * ((x i : K) - b) ∈ O i.val := by
  classical
  obtain ⟨a,e⟩ := approx (fun i => h * (x i : K))
  have reg (y) (hy : y ∈ S) : a/h ∈ O y := by
    let i : ↥S := ⟨y,hy⟩
    have eq : a/h = (x i : K) - (h*(x i : K)-a) * h⁻¹ := by field_simp; ring
    rw [eq]
    exact (O y).sub_mem (x i).property
      ((O y).mul_mem (e i) ((U y).pole_inverse (inside y hy)).mem)
  obtain ⟨n,b,hb,r⟩ := remove_outside_poles U S h inside away nz (a/h) reg (poles (a/h)).toFinset
  refine ⟨n,b,fun y hy => r y hy (by simp; tauto),fun i => ⟨(hb _ i.property).1,?_⟩⟩
  have eq : h*((x i : K)-b) = (h*(x i : K)-a) - h*(b-a/h) := by field_simp; ring
  rw [eq]
  exact (O i.val).sub_mem (e i) (hb _ i.property).2

end Ericksen.AppendixJ
