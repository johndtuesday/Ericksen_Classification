import AppendixJ.SweepFiltration

namespace Ericksen.AppendixJ.Sweep
open MvPolynomial Section Filter Topology
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

variable {a : ℂ} {f g : ℂ → ℂ} {K : Ideal P} {x y : ℂ → P}

/-- A polynomial expression in the current angle. -/
def Extends (a : ℂ) (f : ℂ → ℂ) :=
  ∃ p : P, ∀ t, freeze t p = C (f (a+t))

theorem constant (a b : ℂ) : Extends a (fun _ => b) :=
  ⟨C b,fun t => freeze_C t b⟩

theorem parameter (a : ℂ) : Extends a (fun b => b) :=
  ⟨C a+X 0,fun t => by simp [freeze_X,freeze_C]⟩

theorem Extends.add (h : Extends a f) (k : Extends a g) :
    Extends a (fun b => f b + g b) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  exact ⟨x+y,fun t => by rw [map_add,hx,hy,map_add]⟩

theorem Extends.sub (h : Extends a f) (k : Extends a g) :
    Extends a (fun b => f b - g b) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  exact ⟨x-y,fun t => by rw [map_sub,hx,hy,map_sub]⟩

theorem Extends.mul (h : Extends a f) (k : Extends a g) :
    Extends a (fun b => f b * g b) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  exact ⟨x*y,fun t => by rw [map_mul,hx,hy,map_mul]⟩

theorem Extends.neg (h : Extends a f) : Extends a (fun b => -f b) := by
  obtain ⟨x,hx⟩ := h
  exact ⟨-x,fun t => by rw [map_neg,hx,map_neg]⟩

theorem Extends.pow (h : Extends a f) (n : ℕ) : Extends a (fun b => (f b)^n) := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x^n,fun t => by rw [map_pow,hx,map_pow]⟩

/-- The polynomial representing the denominator has a nonzero value at
the centre. The identity is required on a neighbourhood of the centre. -/
def Admissible (a : ℂ) (f : ℂ → ℂ) :=
  ∃ d n : P, constantCoeff d ≠ 0 ∧
    ∀ᶠ t in 𝓝 (0:ℂ), freeze t n = freeze t d * C (f (a+t))

theorem admissible_const (a c : ℂ) : Admissible a (fun _ => c) :=
  ⟨1,C c,by simp,Eventually.of_forall fun t => by simp [freeze_C]⟩

theorem fraction (h : Extends a f) (k : Extends a g) (ct : Continuous g) (nz : g a ≠ 0) :
    Admissible a (fun b => f b / g b) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  refine ⟨y,x,?_,?_⟩
  · rwa [← lower y,hy,add_zero,constantCoeff_C]
  have at0 : ContinuousAt (fun t => g (a+t)) 0 := by fun_prop
  filter_upwards [at0.eventually_ne (show g (a+0) ≠ 0 by simpa)] with t ht
  rw [hx,hy,← map_mul,mul_div_cancel₀ _ ht]

/-- The entire moving row comes from the ideal after multiplication by
a unit at the centre. This property is stable under row operations. -/
def Lift (K : Ideal P) (x : ℂ → P) : Prop :=
  ∃ d p : P, constantCoeff d ≠ 0 ∧ p ∈ K ∧
    ∀ᶠ t in 𝓝 (0:ℂ), freeze t p = freeze t d * x t

theorem lift_mem {p : P} (h : p ∈ K) : Lift K (fun t => freeze t p) :=
  ⟨1,p,by simp,h,Eventually.of_forall fun t => by simp⟩

theorem Lift.add (h : Lift K x) (k : Lift K y) : Lift K (fun t => x t + y t) := by
  obtain ⟨d,p,nd,hp,ep⟩ := h
  obtain ⟨e,q,ne,hq,eq⟩ := k
  refine ⟨d*e,e*p+d*q,by rw [map_mul]; exact mul_ne_zero nd ne,
    K.add_mem (K.mul_mem_left _ hp) (K.mul_mem_left _ hq),?_⟩
  filter_upwards [ep,eq] with t ht hu
  rw [map_add,map_mul,map_mul,map_mul,ht,hu]
  ring

theorem Lift.sub (h : Lift K x) (k : Lift K y) : Lift K (fun t => x t - y t) := by
  obtain ⟨d,p,nd,hp,ep⟩ := h
  obtain ⟨e,q,ne,hq,eq⟩ := k
  refine ⟨d*e,e*p-d*q,by rw [map_mul]; exact mul_ne_zero nd ne,
    K.sub_mem (K.mul_mem_left _ hp) (K.mul_mem_left _ hq),?_⟩
  filter_upwards [ep,eq] with t ht hu
  rw [map_sub,map_mul,map_mul,map_mul,ht,hu]
  ring

theorem Lift.scale (h : Lift K x) (k : Admissible a f) :
    Lift K (fun t => C (f (a+t)) * x t) := by
  obtain ⟨d,p,nd,hp,ep⟩ := h
  obtain ⟨e,q,ne,eq⟩ := k
  refine ⟨d*e,q*p,by rw [map_mul]; exact mul_ne_zero nd ne,K.mul_mem_left _ hp,?_⟩
  filter_upwards [ep,eq] with t ht hu
  rw [map_mul,map_mul,ht,hu]
  ring

theorem sum_lift {ι : Type} (s : Finset ι) (f : ι → ℂ → P)
    (h : ∀ i, Lift K (f i)) : Lift K (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty,map_zero] using (lift_mem (K.zero_mem))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

/-- Passing to the central fibre recovers the leading normal form
with an error in the maximal ideal times the indicated normal power. -/
theorem Lift.central {d : ℕ} (h : Lift K x)
    (high : ∀ᶠ t in 𝓝 (0:ℂ), x t ∈ vars 17 ^ d) :
    x 0 ∈ K ⊔ vars 17 * normalIdeal ^ d := by
  obtain ⟨e,p,n,hp,r⟩ := h
  have order : p ∈ normalIdeal ^ d := by
    apply of_fibres
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [r,high] with t eq ht
    rw [eq]
    exact Ideal.mul_mem_left _ _ ht
  have g := to_normal high.self_of_nhds
  have z := r.self_of_nhds
  have eq : freeze 0 (freeze 0 e) * freeze 0 (x 0) = freeze 0 p := by
    rw [← map_mul,← z,fixed]
  rw [fixed] at eq
  have k := peel order hp eq.symm (by rwa [lower]) g
  have coeff : constantCoeff (freeze 0 e) ≠ 0 := by rwa [lower]
  have nz : freeze 0 e ≠ 0 := fun he => coeff (by rw [he,map_zero])
  rw [mul_left_cancel₀ nz (eq.trans z)] at k
  exact k

end
end Ericksen.AppendixJ.Sweep
