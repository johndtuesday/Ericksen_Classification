import Ericksen.SectionEnergyShares
import Ericksen.ProperNetExclusion

namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane
noncomputable section

/-- Squared speeds divided by the squared length of the vertical Killing field. -/
def killingShares (S : ℝ × ℝ → Vec 6 × V) (w : V) (p : ℝ × ℝ) (i : Fin 3) :=
  sectionEnergyWeights S w p i / ∑ j,sectionEnergyWeights S w p j

/-- Bilinear form on the two parameter directions of the normalized orbit quotient. -/
def killingSectionGram (s : V) (u v : ℝ × ℝ) :=
  s 0*u.1*v.1+s 1*u.2*v.2-(s 0*u.1+s 1*u.2)*(s 0*v.1+s 1*v.2)

/-- A positive ruler and positive speeds give three positive shares summing to one. -/
theorem killing_shares_simplex (S : ℝ × ℝ → Vec 6 × V) (w : V) (p : ℝ × ℝ)
    (positive : ∀ i,0<(S p).2 i) (weights : ∀ i,0<w i) :
    (∀ i,0<killingShares S w p i) ∧ ∑ i,killingShares S w p i=1 := by
  have b (i) : 0<sectionEnergyWeights S w p i:=mul_pos (weights i) (sq_pos_of_pos (positive i))
  have t:=Finset.sum_pos (fun i (_ : i∈Finset.univ)=>b i) Finset.univ_nonempty
  exact ⟨fun i=>div_pos (b i) t,by simp only [killingShares,← Finset.sum_div,div_self t.ne']⟩

/-- One positive lower share bound holds at every parameter point when all
ordered speed ratios have a uniform positive lower bound. -/
theorem killing_shares_uniform (S : ℝ × ℝ → Vec 6 × V) (w : V)
    (positive : ∀ p i,0<(S p).2 i) (weights : ∀ i,0<w i) {ε : ℝ} (he : 0<ε)
    (ratio : ∀ p i j,ε≤(S p).2 i/(S p).2 j) :
    ∃ δ>0,∀ p i,δ≤killingShares S w p i := by
  obtain ⟨δ,hd,h⟩:=uniform_section_energy_shares S w positive weights he ratio
  exact ⟨δ,hd,fun p i=>(le_div_iff₀ (Finset.sum_pos (fun j _=>mul_pos (weights j) (sq_pos_of_pos (positive p j))) Finset.univ_nonempty)).2 (h p i)⟩

/-- The energy of a displacement is the sum of three squared differences
with positive pair weights. The last two terms control both plane coordinates. -/
theorem killing_section_variance (s : V) (sum : ∑ i,s i=1) (v : ℝ × ℝ) :
    killingSectionGram s v v=s 0*s 1*(v.1-v.2)^2+s 0*s 2*v.1^2+s 1*s 2*v.2^2 := by
  simp only [Fin.sum_univ_three] at sum
  unfold killingSectionGram
  linear_combination -(s 0*v.1^2+s 1*v.2^2)*sum

/-- Quantitative uniform quadratic-form comparison. The upper coefficient
is one, and a lower share bound δ gives lower coefficient δ². -/
theorem killing_section_bounds (s : V) {δ : ℝ} (hd : 0≤δ) (share : ∀ i,δ≤s i)
    (sum : ∑ i,s i=1) (v : ℝ × ℝ) :
    δ^2*(v.1^2+v.2^2)≤killingSectionGram s v v ∧ killingSectionGram s v v≤v.1^2+v.2^2 := by
  have pos (i) := hd.trans (share i)
  have leone (i) : s i≤1:=sum ▸ Finset.single_le_sum (f:=s) (fun j _=>pos j) (Finset.mem_univ i)
  constructor
  · rw [killing_section_variance s sum]
    have lower (i) : δ^2≤s i*s 2:=by simpa [pow_two] using mul_le_mul (share i) (share 2) hd (pos i)
    nlinarith only [mul_le_mul_of_nonneg_right (lower 0) (sq_nonneg v.1),
      mul_le_mul_of_nonneg_right (lower 1) (sq_nonneg v.2),mul_nonneg (mul_nonneg (pos 0) (pos 1)) (sq_nonneg (v.1-v.2))]
  · unfold killingSectionGram
    nlinarith only [mul_le_mul_of_nonneg_right (leone 0) (sq_nonneg v.1),
      mul_le_mul_of_nonneg_right (leone 1) (sq_nonneg v.2),sq_nonneg (s 0*v.1+s 1*v.2)]

/-- Determinant of the displayed two-dimensional orbit metric, in exactly
the parameter coordinates. Thus the area density is the square root of the product of shares. -/
theorem killing_section_determinant (s : V) (sum : ∑ i,s i=1) :
    killingSectionGram s (1,0) (1,0)*killingSectionGram s (0,1) (0,1)-
      killingSectionGram s (1,0) (0,1)^2=s 0*s 1*s 2 := by
  simp only [Fin.sum_univ_three] at sum
  simp only [killingSectionGram,mul_one,mul_zero,add_zero,zero_add]
  linear_combination -(s 0*s 1)*sum
end
end Ericksen.OneTwist
