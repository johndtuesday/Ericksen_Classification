import Ericksen.DevelopedOrbitHessians

namespace Ericksen.OneTwist
open Filter Set Topology Ericksen.Phase Ericksen.Local Matrix
noncomputable section

/-- Horizontal length on an arbitrary cylindrical section. The lift's angular
component is unrestricted; its invariant axial reading is dz−(τ/ω)dθ. -/
theorem screw_section_projection {ω τ r : ℝ} (ho : ω≠0) (hr : 0<r) (dr dθ dz : ℝ) :
    dr^2+r^2*dθ^2+dz^2-(r^2*dθ*ω+dz*τ)^2/(ω^2*r^2+τ^2) =
    dr^2+screwTransverse ω τ r*(dz-τ/ω*dθ)^2 := by
  have eq:=screw_horizontal_length (τ:=τ) ho hr dr (dz-τ/ω*dθ) (dθ/ω)
  have ang : ω*(dθ/ω)=dθ := by field_simp
  have ht : dz-τ/ω*dθ+τ*(dθ/ω)=dz := by ring
  simpa only [ang,ht] using eq

/-- The full first fundamental form measured on the section and generator
columns in Euclidean cylindrical coordinates. The domain labels are t,x,y. -/
def screwSectionGram (r θ h : P → ℝ) (ω τ : ℝ) (p : P) : Mat :=
  let J : Mat := !![partial₂ 0 r p,partial₂ 1 r p,0;
    r p*partial₂ 0 θ p,r p*partial₂ 1 θ p,r p*ω;
    partial₂ 0 h p,partial₂ 1 h p,τ]
  J.transpose*J

/-- Full metric entries for an adapted section with squared horizontal
lengths E,F, vertical length b, and shift Q. -/
def leafSectionGram (E F b Q : ℝ) : Mat :=
  !![E+b^2*Q^2,0,b^2*Q;0,F,0;b^2*Q,0,b^2]

/-- Reading the normalized signed volume from the full Gram equality retains
its square; the cylindrical section may use either orientation. -/
theorem screw_section_volume {r θ h : P → ℝ} {ω τ E F b Q : ℝ} {p : P}
    (gram : screwSectionGram r θ h ω τ p = leafSectionGram E F b Q) :
    (r p*(partial₂ 0 r p*(partial₂ 1 θ p*τ-ω*partial₂ 1 h p)-
      partial₂ 1 r p*(partial₂ 0 θ p*τ-ω*partial₂ 0 h p)))^2 = E*F*b^2 := by
  have det:=congrArg Matrix.det gram
  simp only [screwSectionGram,Matrix.det_mul,Matrix.det_transpose] at det
  simp [leafSectionGram,Matrix.det_fin_three] at det
  linear_combination det

/-- The horizontal and mixed entries of the measured full Gram form supply
the quotient metric and vertical length, including the shift cross-terms. -/
theorem screw_section_readings {r θ h : P → ℝ} {ω τ E F b Q : ℝ} {p : P}
    (gram : screwSectionGram r θ h ω τ p = leafSectionGram E F b Q) :
    let G (i j : Fin 2) := partial₂ i r p*partial₂ j r p+
      r p^2*partial₂ i θ p*partial₂ j θ p+partial₂ i h p*partial₂ j h p
    let work (i : Fin 2) := ω*r p^2*partial₂ i θ p+τ*partial₂ i h p
    G 0 0=E+b^2*Q^2 ∧ G 1 1=F ∧ G 0 1=0 ∧ work 0=b^2*Q ∧ work 1=0 ∧ ω^2*r p^2+τ^2=b^2 := by
  dsimp only
  have e (i j : Fin 3) := congrArg (fun m : Mat => m i j) gram
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · convert e 0 0 using 1 <;> simp [screwSectionGram,leafSectionGram,Matrix.mul_apply,Fin.sum_univ_three] <;> ring
  · convert e 1 1 using 1 <;> simp [screwSectionGram,leafSectionGram,Matrix.mul_apply,Fin.sum_univ_three] <;> ring
  · convert e 0 1 using 1 <;> simp [screwSectionGram,leafSectionGram,Matrix.mul_apply,Fin.sum_univ_three] <;> ring
  · convert e 0 2 using 1 <;> simp [screwSectionGram,leafSectionGram,Matrix.mul_apply,Fin.sum_univ_three] <;> ring
  · convert e 1 2 using 1 <;> simp [screwSectionGram,leafSectionGram,Matrix.mul_apply,Fin.sum_univ_three] <;> ring
  · convert e 2 2 using 1 <;> simp [screwSectionGram,leafSectionGram,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

/-- Projection by the vertical generator in bilinear form. -/
theorem screw_section_pair {ω τ r : ℝ} (ho : ω≠0) (hr : 0<r) (a b c A B C : ℝ) :
    (a*A+r^2*b*B+c*C) - (ω*r^2*b+τ*c)*(ω*r^2*B+τ*C)/(ω^2*r^2+τ^2) =
      a*A+screwTransverse ω τ r*(c-τ/ω*b)*(C-τ/ω*B) := by
  have pos : 0<ω^2*r^2+τ^2 := add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero ho) (by positivity)) (sq_nonneg _)
  unfold screwTransverse;field_simp [ho,pos.ne'];ring

/-- The measured full metric on a transverse surface supplies all three
Gram equations in invariant labels r and η = h − (τ/ω)θ. -/
theorem screw_section_horizontal_gram {r θ h : P → ℝ} {ω τ E F b Q : ℝ} {p : P}
    (ho : ω≠0) (hr : 0<r p) (dθ : DifferentiableAt ℝ θ p) (dh : DifferentiableAt ℝ h p)
    (gram : screwSectionGram r θ h ω τ p = leafSectionGram E F b Q) :
    let η := fun x => h x-(τ/ω)*θ x
    orbitGram r η (screwTransverse ω τ) 0 0 p=E ∧ orbitGram r η (screwTransverse ω τ) 1 1 p=F ∧
    orbitGram r η (screwTransverse ω τ) 0 1 p=0 := by
  intro η
  have dy (i) : partial₂ i η p=partial₂ i h p-τ/ω*partial₂ i θ p := by
    unfold partial₂;rw [(dh.hasFDerivAt.sub (dθ.hasFDerivAt.const_mul (τ/ω))).fderiv];rfl
  have entry (i j : Fin 2) := screw_section_pair (τ:=τ) ho hr (partial₂ i r p) (partial₂ i θ p)
    (partial₂ i h p) (partial₂ j r p) (partial₂ j θ p) (partial₂ j h p)
  obtain ⟨tt,xx,tx,work,off,length⟩ := screw_section_readings gram
  dsimp only at tt xx tx work off
  dsimp only [orbitGram];simp only [dy]
  have t:=entry 0 0;have x:=entry 1 1;have m:=entry 0 1
  rw [tt,work,length] at t;rw [xx,off,length] at x;rw [tx,work,off,length] at m
  have nz : b≠0 := by
    have pos : 0<ω^2*r p^2+τ^2 := add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero ho) (by positivity)) (sq_nonneg _)
    rw [length] at pos;exact pow_ne_zero_iff (by decide : 2≠0) |>.mp pos.ne'
  exact ⟨by rw [←t];field_simp [nz];ring,by simpa using x.symm,by simpa using m.symm⟩

end
end Ericksen.OneTwist
