import AppendixJ.PlusIdeal
import AppendixJ.PlusCompatible

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Pivot Sweep Filter Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

def source (s u : ℝ) := Jet.firstList (Jet.ascending s u)
def ambient (s u : ℝ) (a : ℂ) := sectionIdeal a (source s u)
def F (s u : ℝ) (a : ℂ) (i : Fin 214) := bind₁ cut (raw s u a i)

variable {s u : ℝ} {a : ℂ} {f g : ℂ → P}

theorem cut_error (s u : ℝ) (a : ℂ) (i : Fin 214) :
    F s u a i - raw s u a i ∈ cuts := by
  have near (j : Fin 17) : cut j - X j ∈ cuts := by
    rw [cut]
    split_ifs with e
    · rw [zero_sub,Ideal.neg_mem_iff]
      apply Ideal.subset_span
      rcases e with rfl|rfl|rfl <;> simp
    · simp
  have q := polynomial_readings_congr cuts cut X near (raw s u a i)
  rw [aeval_eq_bind₁,aeval_X_left,AlgHom.id_apply] at q
  exact q

theorem fixed_row (s u : ℝ) (a : ℂ) (i : Fin 214) : F s u a i ∈ shortSystem s u a := by
  have e := (cuts_le s u a) (cut_error s u a i)
  simpa only [sub_add_cancel] using (shortSystem s u a).add_mem e (raw_mem s u a i)

/-- Polynomial rows in the moving section. Lift keeps the whole
longitudinal germ, whereas Family allows specialization of the jet. -/
structure Row (s u : ℝ) (a : ℂ) (f : ℂ → P) : Prop where
  family : Family a f
  lift : Lift (ambient s u a) (fun t => f (a+t))
  member : f a ∈ shortSystem s u a
  fixed : ∀ t, bind₁ cut (f t) = f t

theorem basic (s u : ℝ) (a : ℂ) (i : Fin 214) : Row s u a (fun t => F s u t i) :=
  ⟨(raw_family s u a i).linear (bind₁ cut).toLinearMap,
   lift_row (ambient_row a (source s u) i),fixed_row s u a i,fun _ => again _⟩

theorem Row.sub (h : Row s u a f) (k : Row s u a g) : Row s u a (fun t => f t - g t) :=
  ⟨h.family.sub k.family,h.lift.sub k.lift,Ideal.sub_mem _ h.member k.member,fun t => by rw [map_sub,h.fixed,k.fixed]⟩

theorem Row.scale {b : ℂ → ℂ} (h : Row s u a f) (e : Extends a b)
    (v : ContinuousAt b a) : Row s u a (fun t => C (b t) * f t) := by
  have d : Admissible a b := by
    obtain ⟨p,hp⟩ := e
    exact ⟨1,p,by simp,Eventually.of_forall fun t => by simp [hp]⟩
  exact ⟨(Family.scalar v).mul h.family,h.lift.scale d,Ideal.mul_mem_left _ _ h.member,
    fun t => by rw [map_mul,bind₁_C_right,h.fixed]⟩

theorem Row.limit (h : Row s u a f) (c : Domain s u a) {d : ℕ}
    (ord : ∀ t, Chart s u t → f t ∈ vars 17 ^ d) :
    f a ∈ vars 17 ^ d ∧ f a ∈ ambient s u a ⊔ vars 17 * transverse ^ d := by
  have n := c.near.mono ord
  have base := h.family.ideal _ n
  refine ⟨base,?_⟩
  have near : ∀ᶠ t in 𝓝 a, f t ∈ vars 17 ^ d := by
    rw [eventually_nhdsWithin_iff] at n
    filter_upwards [n] with t ht
    by_cases e : t = a
    · exact e.symm ▸ base
    exact ht e
  have lim : Tendsto (fun t : ℂ => a+t) (𝓝 0) (𝓝 a) := by
    simpa using (show ContinuousAt (fun t : ℂ => a+t) 0 by fun_prop).tendsto
  simpa only [transverse_eq,add_zero] using h.lift.central (lim.eventually near)

theorem Row.pullback (h : Row s u a f) (c : Domain s u a) :
    Family a (fun t => bind₁ (tangent s u t) (f t)) :=
  Family.bind (x := fun t => tangent s u t) c.tangent_family h.family

end
end Ericksen.AppendixJ.Plus
