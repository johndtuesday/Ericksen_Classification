import Ericksen.CylinderTangentWeights
import Mathlib.Tactic.Module

namespace Ericksen.Plane.CylinderModes
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "EndR" => E →L[ℝ] E

/-- The decomposition certified for the physical radial linearization. Empty weight spaces are allowed. -/
def radialSplit (A : EndR) : Prop :=
  ∀ u, ∃ x y z, u=x+y+z ∧ A x=(-2:ℝ) • x ∧ A y=(-1:ℝ) • y ∧ A z=z

/-- A scaled product of two shifted linear operators. -/
def radialFilter (A : EndR) (s a b : ℝ) : EndR :=
  s • ((A-a • ContinuousLinearMap.id ℝ E).comp (A-b • ContinuousLinearMap.id ℝ E))

def fastPart (A : EndR) := radialFilter A (1/3) (-1) 1
def slowPart (A : EndR) := radialFilter A (-1/2) (-2) 1
def growingPart (A : EndR) := radialFilter A (1/6) (-2) (-1)

theorem radialFilter_eigen (A : EndR) (s a b k : ℝ) {v : E} (h : A v=k • v) :
    radialFilter A s a b v=(s*(k-a)*(k-b)) • v := by
  simp only [radialFilter, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, map_sub, map_smul, h]
  module

theorem radial_parts_on_split (A : EndR) {x y z : E} (hx : A x=(-2:ℝ) • x)
    (hy : A y=(-1:ℝ) • y) (hz : A z=z) :
    fastPart A (x+y+z)=x ∧ slowPart A (x+y+z)=y ∧ growingPart A (x+y+z)=z := by
  have hz' : A z=(1:ℝ) • z := by simpa
  norm_num [fastPart, slowPart, growingPart, map_add, radialFilter_eigen _ _ _ _ _ hx,
    radialFilter_eigen _ _ _ _ _ hy, radialFilter_eigen _ _ _ _ _ hz']

theorem radial_parts_resolve (A : EndR) (split : radialSplit A) (u : E) :
    u=fastPart A u+slowPart A u+growingPart A u ∧ A (fastPart A u)=(-2:ℝ) • fastPart A u ∧
    A (slowPart A u)=(-1:ℝ) • slowPart A u ∧ A (growingPart A u)=growingPart A u := by
  obtain ⟨x,y,z,rfl,hx,hy,hz⟩ := split u
  obtain ⟨f,s,g⟩ := radial_parts_on_split A hx hy hz
  rw [f,s,g]; exact ⟨rfl,hx,hy,hz⟩

/-- At a spectral value Lean's zero inverse deletes the resonant component. -/
def radialResolvent (A : EndR) (k : ℝ) : EndR :=
  (k+2)⁻¹ • fastPart A+(k+1)⁻¹ • slowPart A+(k-1)⁻¹ • growingPart A

theorem radial_resolvent_solves (A : EndR) (split : radialSplit A) {k : ℝ}
    (f : k+2≠0) (s : k+1≠0) (g : k-1≠0) (u : E) :
    k • radialResolvent A k u-A (radialResolvent A k u)=u := by
  obtain ⟨eq,hf,hs,hg⟩ := radial_parts_resolve A split u
  conv_rhs => rw [eq]
  simp only [radialResolvent, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    map_add, map_smul, hf, hs, hg]
  calc
    _ = ((k+2)*(k+2)⁻¹) • fastPart A u + ((k+1)*(k+1)⁻¹) • slowPart A u +
        ((k-1)*(k-1)⁻¹) • growingPart A u := by module
    _ = _ := by simp [f,s,g]

theorem radial_resolvent_fast (A : EndR) (split : radialSplit A) (u : E) :
    (-2:ℝ) • radialResolvent A (-2) u-A (radialResolvent A (-2) u)=u-fastPart A u := by
  obtain ⟨eq,hf,hs,hg⟩ := radial_parts_resolve A split u
  conv_rhs => lhs; rw [eq]
  norm_num [radialResolvent, map_add,hs,hg] <;> module

theorem radial_resolvent_eigen (A : EndR) (k : ℝ) {u : E} (h : A u=k • u) {j : ℝ}
    (f : j+2≠0) (s : j+1≠0) (g : j-1≠0) (hk : k=(-2:ℝ) ∨ k=(-1:ℝ) ∨ k=1) :
    radialResolvent A j (j • u-A u)=u := by
  rcases hk with rfl | rfl | rfl <;>
    simp only [h, ← sub_smul, map_smul, radialResolvent, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, fastPart, slowPart, growingPart, radialFilter_eigen _ _ _ _ _ h] <;>
    norm_num <;> simp_all [smul_smul]

theorem radial_resolvent_unique (A : EndR) (split : radialSplit A) {k : ℝ}
    (f : k+2≠0) (s : k+1≠0) (g : k-1≠0) (u v : E) :
    k • v-A v=u ↔ v=radialResolvent A k u := by
  constructor
  · rintro rfl
    obtain ⟨x,y,z,rfl,hx,hy,hz⟩ := split v
    have hz' : A z=(1:ℝ) • z := by simpa
    rw [show k • (x+y+z)-A (x+y+z)=(k • x-A x)+(k • y-A y)+(k • z-A z) by
      simp only [smul_add,map_add]; abel, map_add,map_add,
      radial_resolvent_eigen A _ hx f s g (Or.inl rfl),radial_resolvent_eigen A _ hy f s g (Or.inr (Or.inl rfl)),
      radial_resolvent_eigen A _ hz' f s g (Or.inr (Or.inr rfl))]
  · rintro rfl; exact radial_resolvent_solves A split f s g u

theorem stable_higher_coefficient (A : EndR) (split : radialSplit A) (m n : ℕ)
    (degree : 3≤m+n) (u : E) : ∃! v : E, (-(m:ℝ)-2*n) • v-A v=u := by
  have bound : 3≤(m:ℝ)+n := by exact_mod_cast degree
  have hn : 0≤(n:ℝ) := Nat.cast_nonneg n
  have h := radial_resolvent_unique A split (k:=-(m:ℝ)-2*n) (by linarith) (by linarith) (by linarith) u
  exact ⟨_,(h _).2 rfl,fun v hv => (h v).1 hv⟩

theorem unstable_higher_coefficient (A : EndR) (split : radialSplit A) (n : ℕ)
    (degree : 2≤n) (u : E) : ∃! v : E, (n:ℝ) • v-A v=u := by
  have bound : 2≤(n:ℝ) := by exact_mod_cast degree
  have h := radial_resolvent_unique A split (k:=(n:ℝ)) (by linarith) (by linarith) (by linarith) u
  exact ⟨_,(h _).2 rfl,fun v hv => (h v).1 hv⟩
end
end Ericksen.Plane.CylinderModes
