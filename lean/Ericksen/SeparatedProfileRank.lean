import Ericksen.PhysicalShearAffines
import Mathlib.LinearAlgebra.Dimension.Constructions
namespace Ericksen.OneTwist
open Set Module
noncomputable section

/-- The two samples of (w,w²) are independent precisely when two
nonzero sampled values are distinct. -/
theorem shear_sample_determinant {u v : ℝ} (hu : u≠0) (hv : v≠0) (ne : v≠u) :
    u*v^2-v*u^2≠0 := by
  rw [show u*v^2-v*u^2=u*v*(v-u) by ring]
  exact mul_ne_zero (mul_ne_zero hu hv) (sub_ne_zero.mpr ne)

/-- Solving the separated Gauss equation at two transverse values gives
quadratic expressions in z for the shear square and curvature reading. -/
theorem two_sample_gauss_profiles {I J : Type*} {X z H : I → ℝ} {Y w G : J → ℝ}
    {a b c d : ℝ} (na : a≠0) (nc : c≠0) {j k : J}
    (wj : w j≠0) (wk : w k≠0) (diff : w k≠w j)
    (eq : ∀ x y,a*X x*w y+b*z x*Y y+c*H x*(w y)^2+d*(z x)^2*G y=0) :
    ∃ m n u v : ℝ,∀ x,H x=m*z x+n*(z x)^2 ∧ X x=u*z x+v*(z x)^2 := by
  let D:=w j*(w k)^2-w k*(w j)^2
  have nz : D≠0:=shear_sample_determinant wj wk diff
  refine ⟨b*(w k*Y j-w j*Y k)/(c*D),d*(w k*G j-w j*G k)/(c*D),
    b*(w j^2*Y k-w k^2*Y j)/(a*D),d*(w j^2*G k-w k^2*G j)/(a*D),fun x=>⟨?_,?_⟩⟩
  · linear_combination (norm := (field_simp [nc,nz];dsimp only [D];ring)) (w j*eq x k-w k*eq x j)/(c*D)
  · linear_combination (norm := (field_simp [na,nz];dsimp only [D];ring)) (w k^2*eq x j-w j^2*eq x k)/(a*D)

/-- With two independent samples of each signed root the full four
quadratic identities follow on the product. -/
theorem paired_gauss_profiles {I J : Type*} {X z H : I → ℝ} {Y w G : J → ℝ} {a b c d : ℝ}
    (na : a≠0) (nb : b≠0) (nc : c≠0) (nd : d≠0) {i k : I} {j l : J}
    (zi : z i≠0) (zk : z k≠0) (zd : z k≠z i) (wj : w j≠0) (wl : w l≠0) (wd : w l≠w j)
    (eq : ∀ x y,a*X x*w y+b*z x*Y y+c*H x*(w y)^2+d*(z x)^2*G y=0) :
    (∃ m n u v : ℝ,∀ x,H x=m*z x+n*(z x)^2 ∧ X x=u*z x+v*(z x)^2) ∧
    (∃ r s α β : ℝ,∀ y,G y=r*w y+s*(w y)^2 ∧ Y y=α*w y+β*(w y)^2) := by
  refine ⟨two_sample_gauss_profiles na nc wj wl wd eq,two_sample_gauss_profiles (b:=a) (d:=c) (Y:=X) (G:=H) nb nd zi zk zd (fun y x=>?_)⟩
  linear_combination eq x y

/-- The span of any injective linear image of the trace (z,z²) has
dimension two once it contains samples at two distinct nonzero values. -/
theorem quadratic_trace_rank {I E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : (ℝ × ℝ) →ₗ[ℝ] E) (inj : Function.Injective L) (z : I → ℝ) {i k : I}
    (zi : z i≠0) (zk : z k≠0) (zd : z k≠z i) :
    finrank ℝ (Submodule.span ℝ (Set.range (fun x=>L (z x,(z x)^2))))=2 := by
  let S:=Submodule.span ℝ (Set.range (fun x=>L (z x,(z x)^2)))
  have mem (x : I) : L (z x,(z x)^2)∈S:=Submodule.subset_span ⟨x,rfl⟩
  have same : S=LinearMap.range L := by
    apply le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨x,rfl⟩;exact ⟨_,rfl⟩))
    rintro _ ⟨⟨x,y⟩,rfl⟩
    let D:=z i*(z k)^2-z k*(z i)^2
    have dn : D≠0:=shear_sample_determinant zi zk zd
    let a:=(x*(z k)^2-y*z k)/D
    let b:=(y*z i-x*(z i)^2)/D
    have rep : (x,y)=a • (z i,(z i)^2)+b • (z k,(z k)^2) := by
      ext <;> dsimp [a,b] <;> field_simp [dn] <;> dsimp only [D] <;> ring
    rw [rep,map_add,map_smul,map_smul]
    exact S.add_mem (S.smul_mem a (mem i)) (S.smul_mem b (mem k))
  change finrank ℝ S=2
  rw [same,LinearMap.finrank_range_of_inj inj]
  simp

/-- Embedding (z,z²) as either ordered row of the four-dimensional
Gauss pairing. The original pair can be recovered by projection. -/
def shearProfileEmbedding (m n u v : ℝ) (first : Bool) : (ℝ × ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun t:=if first then ![u*t.1+v*t.2,t.1,m*t.1+n*t.2,t.2] else ![t.1,u*t.1+v*t.2,t.2,m*t.1+n*t.2]
  map_add' p q:=by cases first <;> ext j <;> fin_cases j <;> simp <;> ring
  map_smul' c p:=by cases first <;> ext j <;> fin_cases j <;> simp <;> ring

/-- The four-vector embeddings preserve both coordinates for every
choice of quadratic coefficients, including zero coefficients. -/
theorem shear_profile_embedding_injective (m n u v : ℝ) (first : Bool) :
    Function.Injective (shearProfileEmbedding m n u v first) := by
  intro p q h
  cases first
  · exact Prod.ext (congrFun h 0) (congrFun h 2)
  · exact Prod.ext (congrFun h 1) (congrFun h 3)
end
end Ericksen.OneTwist
