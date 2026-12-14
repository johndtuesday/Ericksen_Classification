import Ericksen.MarkedPolarLinearRate

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- In an orthonormal material ruler each Cartesian entry has magnitude at most one. -/
theorem pole_ruler_entry_le_one {A : Mat} (ort : gram A (fun _=>1)) (i k : Fin 3) : |A i k|≤1 := by
  have row:=ort i i
  have h : ‖A i‖≤1:=norm_le_of_squareSum_one (by simpa [squareSum,pow_two] using row)
  exact (show |A i k|≤‖A i‖ from by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (A i) k).trans h

/-- Some signed principal velocity component detects at least a third of
the absolute axial velocity, independently of the signs of the ruler rows. -/
theorem pole_velocity_large_reading {A : Mat} (ort : gram A (fun _=>1)) (v : V) :
    ∃ i : Fin 3,|v 2|≤3*|dotProduct v (A i)| := by
  let b:=fun i=>dotProduct v (A i)
  obtain ⟨i,_,mx⟩:=Finset.exists_max_image Finset.univ (fun j=>|b j|) Finset.univ_nonempty
  have ex : ∑ j,b j • A j=v:=by simpa [b,dotProduct,rulerCoords] using ruler_expansion (fun _=>1) A ort (by simp) v
  refine ⟨i,?_⟩
  calc
    |v 2| = |∑ j,b j*A j 2|:=by conv_lhs => rw [←ex];simp [Finset.sum_apply]
    _ ≤ ∑ j,|b j*A j 2|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 3,|b i|:=Finset.sum_le_sum fun j _=>by rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) (pole_ruler_entry_le_one ort j 2)).trans (mx j (Finset.mem_univ _))
    _ = _:=by simp [b]

/-- The squared horizontal tilt of a selected row equals the sum of the
other rows' squared axial entries. This is invariant under director signs. -/
theorem pole_ruler_tilt_identity {A : Mat} (ort : gram A (fun _=>1)) (i : Fin 3) :
    (A i 0)^2+(A i 1)^2=∑ j∈Finset.univ.erase i,(A j 2)^2 := by
  have row : (A i 0)^2+(A i 1)^2+(A i 2)^2=1:=by simpa [Fin.sum_univ_three,pow_two] using ort i i
  have tt:=mul_eq_one_comm.mp ((gram_unit_matrix A).mp ort)
  have col : ∑ j,(A j 2)^2=1:=by simpa [Matrix.mul_apply,pow_two] using congrArg (fun M : Mat=>M 2 2) tt
  have sum:=Finset.sum_erase_add (Finset.univ : Finset (Fin 3)) (fun j=>(A j 2)^2) (Finset.mem_univ i)
  dsimp only at sum
  rw [col] at sum
  linarith only [row,sum]

/-- If the two other axial director components cost at most t, the selected
projector has quadratic transverse block and axial diagonal error, and a
linear mixed block. One estimate works for both orientations of the line. -/
theorem pole_ruler_projector_blocks {A : Mat} (ort : gram A (fun _=>1)) (i : Fin 3)
    {t : ℝ} (pt : 0≤t) (others : ∀ j,j≠i → |A j 2|≤t) :
    (∀ a b : Fin 2,|A i a.castSucc*A i b.castSucc|≤2*t^2) ∧
    |A i 2*A i 2-1|≤2*t^2 ∧ (∀ a : Fin 2,|A i a.castSucc*A i 2|≤2*t) := by
  have tilt:=pole_ruler_tilt_identity ort i
  have cap : (A i 0)^2+(A i 1)^2≤2*t^2:=by
    rw [tilt]
    calc
      _ ≤ ∑ _j∈Finset.univ.erase i,t^2:=Finset.sum_le_sum fun j hj=>by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (others j (Finset.ne_of_mem_erase hj)) 2
      _ = _:=by simp
  have one (j : Fin 2) : (A i j.castSucc)^2≤2*t^2:=by fin_cases j <;> dsimp <;> nlinarith only [cap,sq_nonneg (A i 0),sq_nonneg (A i 1)]
  have row : (A i 0)^2+(A i 1)^2+(A i 2)^2=1:=by simpa [Fin.sum_univ_three,pow_two] using ort i i
  refine ⟨fun a b=>?_,?_,fun a=>?_⟩
  · rw [abs_mul];nlinarith only [one a,one b,sq_nonneg (|A i a.castSucc|-|A i b.castSucc|),sq_abs (A i a.castSucc),sq_abs (A i b.castSucc)]
  · rw [abs_of_nonpos (by nlinarith only [row,sq_nonneg (A i 0),sq_nonneg (A i 1)])];nlinarith only [cap,row]
  · rw [abs_mul];apply (mul_le_of_le_one_right (abs_nonneg _) (pole_ruler_entry_le_one ort i 2)).trans
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤2*t)).mp
    rw [sq_abs];nlinarith only [one a,sq_nonneg t]

end
end Ericksen.Plane.Dilation
