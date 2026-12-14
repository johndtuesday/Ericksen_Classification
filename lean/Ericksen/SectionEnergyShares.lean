import Ericksen.PhysicalProperQuotients
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Plane.CylinderModes Ericksen.Plane.Dilation Ericksen.Phase.KillingFlow
open scoped ContDiff
noncomputable section

/-- The three principal squared speeds as measured in one ruler on ℓ=0. -/
def sectionEnergyWeights (S : ℝ × ℝ → Vec 6 × V) (w : V) (p : ℝ × ℝ) (i : Fin 3) :=
  w i*(S p).2 i^2

/-- Positive speeds with uniformly bounded ratios give a single positive
lower bound on each weighted share of total energy. Only the lower ratios
are needed, since all ordered pairs are tested. -/
theorem uniform_section_energy_shares (S : ℝ × ℝ → Vec 6 × V) (w : V)
    (pos : ∀ p i,0<(S p).2 i) (weights : ∀ i,0<w i) {ε : ℝ} (he : 0<ε)
    (ratio : ∀ p i j,ε≤(S p).2 i/(S p).2 j) :
    ∃ δ : ℝ,0<δ ∧ ∀ p i,δ*(∑ j,sectionEnergyWeights S w p j)≤sectionEnergyWeights S w p i := by
  obtain ⟨m,_,least⟩:=Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  let W:=∑ j,w j
  have hw : 0<W:=Finset.sum_pos (fun j _=>weights j) Finset.univ_nonempty
  refine ⟨w m*ε^2/W,div_pos (mul_pos (weights _) (sq_pos_of_pos he)) hw,?_⟩
  intro p i
  have pair (j) : ε^2*(S p).2 j^2≤(S p).2 i^2 := by
    have h:=(le_div_iff₀ (pos p j)).mp (ratio p i j)
    simpa only [mul_pow] using pow_le_pow_left₀ (mul_pos he (pos p j)).le h 2
  have each (j) : w m*ε^2*sectionEnergyWeights S w p j≤sectionEnergyWeights S w p i*w j := by
    have h:=mul_le_mul_of_nonneg_left (pair j) (weights m).le
    have h':=mul_le_mul_of_nonneg_right (least i (Finset.mem_univ _)) (sq_nonneg ((S p).2 i))
    have hh:=mul_le_mul_of_nonneg_right (h.trans (by simpa only [mul_assoc] using h')) (weights j).le
    dsimp [sectionEnergyWeights];linear_combination hh
  have total:=Finset.sum_le_sum (fun j (_ : j∈Finset.univ)=>each j)
  rw [← Finset.mul_sum,←Finset.mul_sum] at total
  rw [div_mul_eq_mul_div,(div_le_iff₀ hw)]
  exact total

/-- On the section the vertical clock has energy equal to the sum of the
three weights. -/
theorem section_vertical_energy (S : ℝ × ℝ → Vec 6 × V) (w : V) (p : ℝ × ℝ) :
    principalCoverMetric S 1 w (coverPlaneSlice p) (basisVector 2) (basisVector 2)=
      ∑ i,sectionEnergyWeights S w p i := by
  apply Finset.sum_congr rfl
  intro i _;fin_cases i <;> simp [coverPlaneSlice,basisVector,principalCoverRead,principalCoverSpeed,sectionEnergyWeights]

/-- Gram energy of a horizontal displacement after adding any multiple of
the vertical clock. The third square retains the vertical coefficient. -/
theorem section_shift_energy (S : ℝ × ℝ → Vec 6 × V) (w : V) (p h : ℝ × ℝ) (a : ℝ) :
    let v:=coverPlaneSlice h+a • basisVector 2
    let b:=sectionEnergyWeights S w p
    principalCoverMetric S 1 w (coverPlaneSlice p) v v =
      b 0*(h.1+a)^2+b 1*(h.2+a)^2+b 2*a^2 := by
  dsimp only
  unfold principalCoverMetric
  simp only [map_add,map_smul]
  simp [principalCoverMetric,Fin.sum_univ_three,coverPlaneSlice,principalCoverRead,principalCoverSpeed,basisVector,sectionEnergyWeights]
  ring

/-- Uniform transversality to the vertical. This lower bound holds for
every subtracted orbit displacement, including the measured log-radius choice. -/
theorem section_residual_lower (b : V) {δ : ℝ} (hd : 0≤δ) (pos : ∀ i,0≤b i)
    (share : ∀ i,δ*(∑ j,b j)≤b i) (h : ℝ × ℝ) (a : ℝ) :
    δ*(∑ j,b j)*(h.1^2+h.2^2)≤4*(b 0*(h.1+a)^2+b 1*(h.2+a)^2+b 2*a^2) := by
  let t:=δ*∑ j,b j
  have hn : 0≤t:=mul_nonneg hd (Finset.sum_nonneg fun j _=>pos j)
  have raw : h.1^2+h.2^2≤4*((h.1+a)^2+(h.2+a)^2+a^2) := by
    nlinarith [sq_nonneg (h.1+2*a),sq_nonneg (h.2+2*a),sq_nonneg (h.1+a),sq_nonneg (h.2+a)]
  have h0:=mul_le_mul_of_nonneg_right (share 0) (sq_nonneg (h.1+a))
  have h1:=mul_le_mul_of_nonneg_right (share 1) (sq_nonneg (h.2+a))
  have h2:=mul_le_mul_of_nonneg_right (share 2) (sq_nonneg a)
  calc
    _ ≤ t*(4*((h.1+a)^2+(h.2+a)^2+a^2)) := mul_le_mul_of_nonneg_left raw hn
    _ ≤ _ := by dsimp only [t];linear_combination 4*h0+4*h1+4*h2

end
end Ericksen.OneTwist
