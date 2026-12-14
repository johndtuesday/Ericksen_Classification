import AppendixJ.SectionSquare

namespace Ericksen.AppendixJ
open MvPolynomial Module
set_option maxHeartbeats 1300000
variable {K : Type} [Field K] [Algebra ℂ K] {m : ℕ}
  {Z : Ideal (MvPolynomial (Fin 17) ℂ)} (G : GenericSlice K Z)
  (V : Submodule ℂ K)

/-- Sections of the chosen two systems, inside the function field. -/
noncomputable def twistSpace (n j : ℕ) := gradeImage G n * V ^ j

theorem twistSpace_finite (fin : V.FG) (n j : ℕ) :
    FiniteDimensional ℂ (twistSpace G V n j) :=
  Module.Finite.iff_fg.mpr ((gradeImage_finite G n).mul (fin.pow j))

noncomputable def twistSize (N n j : ℕ) : ℤ := finrank ℂ (twistSpace G V (N+n) j)

variable {G} (π : FiniteBracketMap G m)
include π

theorem twist_square (dim : 2 ≤ m) (fin : V.FG) {d : K} (hd : d ∈ V) (nd : d ≠ 0)
    (N n j : ℕ) : (n/2+1)^2 ≤ finrank ℂ (twistSpace G V (N+n) j) := by
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  have ne : a ≠ b := by simp [a,b]
  let t := sectionRatios G π.f
  have ind : AlgebraicIndependent ℂ t :=
    by
      have eq : t = π.E.val ∘ π.t := funext fun i => (π.ratio i).symm
      rw [eq]
      exact π.independent.map' (f := π.E.val) π.E.val.injective
  let l := n/2+1
  let c := d^j * G.φ (π.f 0)^n
  have nc : c ≠ 0 := mul_ne_zero (pow_ne_zero _ nd) (pow_ne_zero _ (π.nz 0))
  let S := twistSpace G V (N+n) j
  letI : FiniteDimensional ℂ S := twistSpace_finite G V fin _ _
  have mem (p : Fin l × Fin l) : c * (t a ^ p.1.val * t b ^ p.2.val) ∈ S := by
    have h : p.1.val+p.2.val ≤ n := by unfold l at p; omega
    have prod := gradeImage_raise G (show n ≤ N+n by omega)
      (π.ratio_square_mem a b n _ _ h)
    unfold c
    rw [mul_assoc,mul_comm (d^j)]
    exact Submodule.mul_mem_mul prod (V.pow_mem_pow hd j)
  let u : Fin l × Fin l → S := fun p => ⟨_,mem p⟩
  have h : LinearIndependent ℂ u :=
    LinearIndependent.of_comp S.subtype (independent_square ind ne l nc)
  simpa only [Fintype.card_prod,Fintype.card_fin,pow_two,l] using h.fintype_card_le_finrank

theorem twist_no_grid (dim : 2 ≤ m) (fin : V.FG) {d : K} (hd : d ∈ V) (nd : d ≠ 0)
    (N : ℕ) (bound : GridBound (twistSize G V N)) : False := by
  apply (bound.scale 4 (by decide)).no_quadratic
  intro n j
  have h := twist_square V π dim fin hd nd N n j
  have w : n^2 ≤ 4 * finrank ℂ (twistSpace G V (N+n) j) := by
    have e : n ≤ 2*(n/2+1) := by omega
    nlinarith [Nat.pow_le_pow_left e 2]
  unfold twistSize
  exact_mod_cast w

end Ericksen.AppendixJ
