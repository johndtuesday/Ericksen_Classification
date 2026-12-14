import Ericksen.RotationKernelRank

namespace Ericksen.Plane
noncomputable section
open Set Local Phase Frame

/-- Squared magnitude of the candidate material angular velocity. Half the
sum of squares of the entries of a skew matrix is its axial vector's squared length. -/
def angularRateSq (S : Vec 17) (u : V) : ℝ :=
  (∑ j : Fin 3, ∑ k : Fin 3, (∑ i : Fin 3, u i * connectionForm (fun _=>1) i j k (brackets S))^2)/2

/-- At fixed components the squared connection reading has weight two
under the actual dilation of all seventeen state slots. -/
theorem angular_rate_scale (S : Vec 17) (u : V) (r : ℝ) :
    angularRateSq (dilation r S) u=r^2*angularRateSq S u := by
  have scale : brackets (dilation r S)=r • brackets S := by
    ext i; simp [brackets,dilation,weight,into17,into15]
  simp only [angularRateSq,scale,map_smul,smul_eq_mul]
  simp_rw [show ∀ i j k : Fin 3,u i * (r*connectionForm (fun _=>1) i j k (brackets S))=
    r*(u i*connectionForm (fun _=>1) i j k (brackets S)) from fun _ _ _=>by ring,←Finset.mul_sum,mul_pow]
  simp_rw [←Finset.mul_sum]; ring

/-- A nonzero angular level cannot contain the entire positive dilation
orbit. Dilation by two already leaves the level. -/
theorem angular_level_nonconstant {S : Vec 17} {u : V} {G : ℝ} (nz : G≠0)
    (read : angularRateSq S u=G) : angularRateSq (dilation 2 S) u≠G := by
  rw [angular_rate_scale,read]; intro eq; apply nz; linarith

end
end Ericksen.Plane
