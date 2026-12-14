import AppendixJ.RaySubstitution
import AppendixJ.RayCylinder

namespace Ericksen.AppendixJ

theorem cylinder_nonvertex (m : Fin 3) {a b : ℂ} (nz : a ≠ 0 ∨ b ≠ 0) :
    cylinderState m a b ≠ 0 ∧ cylinderRates m a b ≠ 0 := by
  constructor
  · intro z
    obtain ⟨p,q⟩ := cylinder_parameters m a b
    rw [z] at p q
    exact nz.elim (fun h => h p.symm) (fun h => h q.symm)
  · intro z
    have i := congrFun z 0
    have j := congrFun z 1
    have k := congrFun z 2
    fin_cases m <;> simp [cylinderRates] at i j k <;> simp_all

theorem ray_matrix_rank {x : Fin 17 → ℂ} {k : Fin 3 → ℂ} (nx : x ≠ 0) (nk : k ≠ 0) :
    (rayMatrix x k).rank = 1 ∧ jetEuler x ∈ LinearMap.range (rayMatrix x k).mulVecLin := by
  let F := rayMatrix x k
  obtain ⟨j,hj⟩ : ∃ j, k j ≠ 0 := by
    by_contra! zero
    exact nk (funext zero)
  have lift : jetEuler x ∈ LinearMap.range F.mulVecLin := by
    refine ⟨(k j)⁻¹ • Pi.single j 1,?_⟩
    rw [map_smul,Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
    change (k j)⁻¹ • (k j • jetEuler x) = _
    rw [inv_smul_smul₀ hj]
  let W := LinearMap.range F.mulVecLin
  let e : W := ⟨jetEuler x,lift⟩
  have ne : e ≠ 0 := fun eq => jet_euler_nonzero nx (congrArg Subtype.val eq)
  refine ⟨(finrank_eq_one_iff_of_nonzero' (K := ℂ) e ne).mpr ?_,lift⟩
  rintro ⟨_,v,rfl⟩
  refine ⟨∑ j, k j*v j,Subtype.ext ?_⟩
  change (∑ j, k j*v j) • jetEuler x = F.mulVecLin v
  funext i
  simp [F,rayMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring

/-- The exact set of pairs of readings and rates solving the local
stationary system. No assertion about the existence of an ambient
component or the integration of given derivations is used. -/
theorem stationary_cylinder_iff {s u : ℂ} (spec : SimpleRuler s 1 u)
    (x : Fin 17 → ℂ) (k : Fin 3 → ℂ) :
    (x ≠ 0 ∧ SelectedDerivatives x (rayMatrix x k) ∧ StationarySystem s u x k) ↔
    ∃ m a b, (a ≠ 0 ∨ b ≠ 0) ∧ x = cylinderState m a b ∧ k = cylinderRates m a b := by
  constructor
  · rintro ⟨nx,sel,h⟩
    exact stationary_system_cylinder spec nx sel (ray_matrix_col x k) h
  rintro ⟨m,a,b,nz,rfl,rfl⟩
  obtain ⟨nx,nk⟩ := cylinder_nonvertex m nz
  have rows := cylinder_spatial_coframe m a b spec.a spec.c
  have rate := cylinder_annihilation m a b
  exact ⟨nx,rows.selected,nk,rate,stationary_kernel_ideal _ _ rate,
    stationary_jacobi rows _ (ray_matrix_col _ _) rate,
    stationary_force_character rows _ (ray_matrix_col _ _),
    cylinder_flat m a b one_ne_zero one_ne_zero one_ne_zero,
    cylinder_flat m a b spec.a spec.b spec.c⟩

/-- The labeled axis and both affine readings are unique away from
the vertex, even at the unmixed endpoints. -/
theorem cylinder_unique {m n : Fin 3} {a b c d : ℂ} (nz : a ≠ 0 ∨ b ≠ 0)
    (eq : cylinderState m a b = cylinderState n c d) : m = n ∧ a = c ∧ b = d := by
  have hn : m = n := by
    by_contra h
    obtain ⟨p,q⟩ := cylinder_axes_separate m n h a b c d eq
    exact nz.elim (fun f => f p) (fun f => f q)
  subst n
  have hp : (a,b) = (c,d) := cylinder_parameters_injective m eq
  exact ⟨rfl,congrArg Prod.fst hp,congrArg Prod.snd hp⟩

end Ericksen.AppendixJ
