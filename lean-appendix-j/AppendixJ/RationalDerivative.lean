import AppendixJ.NormalizedField

set_option maxHeartbeats 1500000
namespace Ericksen.AppendixJ
open MvPolynomial
variable {K : Type*} [Field K] [Algebra ℂ K]
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {φ : P →ₐ[ℂ] K}

/-- Every function in the field can be written as a quotient of readings. -/
def PolynomialFractions (φ : P →ₐ[ℂ] K) : Prop :=
  ∀ a : K, ∃ n d : P, φ d ≠ 0 ∧ a * φ d = φ n

/-- A differential at a field-valued point, compatible with its relations. -/
structure PointDifferential (φ : P →ₐ[ℂ] K) where
  D : P → K
  add : ∀ f g, D (f+g) = D f + D g
  mul : ∀ f g, D (f*g) = φ f * D g + φ g * D f
  scalar : ∀ c, D (C c) = 0
  vanishes : ∀ f, φ f = 0 → D f = 0

variable (L : PointDifferential φ) {a b a' b' : K}

/-- The differentiated identity for a quotient n/d. Keeping the
denominator in the equation makes independence of presentation explicit. -/
def PointDifferential.Slope (a b : K) : Prop :=
  ∃ n d : P, φ d ≠ 0 ∧ a * φ d = φ n ∧ b * φ d + a * L.D d = L.D n

theorem PointDifferential.polynomial (f : P) : L.Slope (φ f) (L.D f) := by
  have h : L.D 1 = 0 := by simpa using L.scalar 1
  exact ⟨f,1,by simp,by simp,by simp [h]⟩

theorem PointDifferential.exists_slope (gen : PolynomialFractions φ) (a : K) : ∃ b, L.Slope a b := by
  obtain ⟨n,d,hd,e⟩ := gen a
  exact ⟨(L.D n - a * L.D d) / φ d,n,d,hd,e,by rw [div_mul_cancel₀ _ hd,sub_add_cancel]⟩

theorem PointDifferential.difference (f g : P) : L.D (f-g) = L.D f - L.D g := by
  rw [eq_sub_iff_add_eq,← L.add,sub_add_cancel]

theorem PointDifferential.unique (h : L.Slope a b) (k : L.Slope a b') : b = b' := by
  obtain ⟨m,s,ms,em,dm⟩ := h
  obtain ⟨n,t,nt,en,dn⟩ := k
  have z : φ (m*t-n*s) = 0 := by rw [map_sub,map_mul,map_mul,← em,← en]; ring
  have dz := L.vanishes _ z
  rw [L.difference,L.mul,L.mul,← em,← en,← dm,← dn] at dz
  apply mul_right_cancel₀ (mul_ne_zero ms nt)
  linear_combination dz

theorem PointDifferential.sum (h : L.Slope a b) (k : L.Slope a' b') : L.Slope (a+a') (b+b') := by
  obtain ⟨m,s,ms,em,dm⟩ := h
  obtain ⟨n,t,nt,en,dn⟩ := k
  refine ⟨m*t+n*s,s*t,by rw [map_mul]; exact mul_ne_zero ms nt,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,← em,← en]
    ring
  · rw [L.add,L.mul,L.mul,L.mul,map_mul,← em,← en,← dm,← dn]
    ring

theorem PointDifferential.product (h : L.Slope a b) (k : L.Slope a' b') :
    L.Slope (a*a') (a*b'+a'*b) := by
  obtain ⟨m,s,ms,em,dm⟩ := h
  obtain ⟨n,t,nt,en,dn⟩ := k
  refine ⟨m*n,s*t,by rw [map_mul]; exact mul_ne_zero ms nt,?_,?_⟩
  · rw [map_mul,map_mul,← em,← en]
    ring
  · rw [L.mul,L.mul,map_mul,← em,← en,← dm,← dn]
    ring

theorem PointDifferential.constant (c : ℂ) : L.Slope (algebraMap ℂ K c) 0 := by
  have h := L.polynomial (C c)
  rwa [L.scalar,show φ (C c) = _ from φ.commutes c] at h

/-- The quotient rule defines a genuine derivation on the whole field. -/
theorem PointDifferential.extend (gen : PolynomialFractions φ) :
    ∃ δ : Derivation ℂ K K, ∀ f : P, δ (φ f) = L.D f := by
  choose d hd using L.exists_slope gen
  let F : K →ₗ[ℂ] K :=
    { toFun := d
      map_add' := fun a b => L.unique (hd _) (L.sum (hd a) (hd b))
      map_smul' := by
        intro c a
        have eq := L.unique (hd _) (L.product (L.constant c) (hd a))
        simpa [Algebra.smul_def] using eq }
  have prod (a b : K) : F (a*b) = a • F b + b • F a :=
    L.unique (hd _) (L.product (hd a) (hd b))
  exact ⟨Derivation.mk' F prod,fun f => L.unique (hd _) (L.polynomial f)⟩

end Ericksen.AppendixJ
