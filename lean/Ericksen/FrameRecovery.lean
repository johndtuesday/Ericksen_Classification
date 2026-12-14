import Ericksen.FramePivots

namespace Ericksen.Frame
noncomputable section

-- Each component equality below reduces definitionally to the sparse maps in
-- FramePivots. Field arithmetic then verifies it for the indicated real spectrum.
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

/-- Recover the 27 first readings, with six kernel coordinates. -/
theorem first_recovery (d : Vec 3) (s : Spectrum d) (v : Vec 27) :
    firstSolve d (firstRows d v) (fun j => v (qSlot j)) = v := by
  funext k
  have ra : ratio d + 1 = (d 0-d 2)/(d 1-d 2) := by
    rw [ratio,div_add_one s.gap12]
    ring
  obtain ⟨h0,h1,h2,h01,h02,h12⟩ := s
  fin_cases k <;>
    dsimp [firstSolve,firstRows,aRight,aRow,nRow,row,qSlot,smul_eq_mul] <;>
    simp only [ra, ratio, div_eq_mul_inv, mul_inv_rev, inv_inv, neg_mul, add_zero, one_mul] <;>
    (try field_simp [h0,h1,h2,h01,h02,h12]) <;> ring

/-- Reconstruct all eighteen E readings from T E and the two free readings. -/
theorem second_recovery (ρ : ℝ) (hn : ρ ≠ 0) (hg : ρ+1 ≠ 0) (v : Vec 18) :
    secondSolve ρ (secondRows ρ v) (fun j => v (tSlot j)) = v := by
  funext k
  fin_cases k
  · change ((-1) * ((0) - ((1) * (v 0) + (0))) + (0)) + (0) = v 0
    field_simp [hn,hg]
  · change ((-1) * (((1) * (v 12) + ((-ρ/2) * (v 16) + (0))) - ((1) * (v 1) + (0))) + (0)) + ((1) * (v 12) + ((-ρ/2) * (v 16) + (0))) = v 1
    field_simp [hn,hg]
  · change ((-(ρ + 1)/(2*ρ)) * (((-2*ρ) * (v 7) + (0)) - ((2*ρ/(ρ + 1)) * (v 2) + (0))) + ((-1/2) * (((2*(ρ + 1)) * (v 7) + (0)) - (0)) + (0))) + (0) = v 2
    field_simp [hn,hg]
    ring
  · change ((-1) * ((0) - ((1) * (v 3) + (0))) + (0)) + (0) = v 3
    field_simp [hn,hg]
  · change ((2/ρ) * ((0) - ((-ρ/2) * (v 4) + (0))) + (0)) + (0) = v 4
    field_simp [hn,hg]
    ring
  · change ((-1) * (((-ρ/2) * (v 16) + (0)) - ((1) * (v 5) + (0))) + (0)) + ((-ρ/2) * (v 16) + (0)) = v 5
    field_simp [hn,hg]
  · change ((1) * (((1) * (v 6) + ((-ρ/2) * (v 10) + (0))) - (0)) + ((-1) * (((-ρ/2) * (v 10) + (0)) - (0)) + (0))) + (0) = v 6
    field_simp [hn,hg]
  · change ((1/(2*(ρ + 1))) * (((2*(ρ + 1)) * (v 7) + (0)) - (0)) + (0)) + (0) = v 7
    field_simp [hn,hg]
  · change ((-1) * (((-1) * (v 8) + (0)) - ((-1) * (v 1) + ((1) * (v 5) + (0)))) + ((-1) * (((1) * (v 12) + ((-ρ/2) * (v 16) + (0))) - ((1) * (v 1) + (0))) + ((1) * (((-ρ/2) * (v 16) + (0)) - ((1) * (v 5) + (0))) + (0)))) + ((1) * (v 12) + (0)) = v 8
    field_simp [hn,hg]
    ring
  · change ((1) * (((1) * (v 8) + ((1) * (v 9) + (0))) - ((1) * (v 1) + (0))) + ((1) * (((-1) * (v 8) + (0)) - ((-1) * (v 1) + ((1) * (v 5) + (0)))) + ((-1) * (((-ρ/2) * (v 16) + (0)) - ((1) * (v 5) + (0))) + (0)))) + ((-ρ/2) * (v 16) + (0)) = v 9
    field_simp [hn,hg]
    ring
  · change ((-2/ρ) * (((-ρ/2) * (v 10) + (0)) - (0)) + (0)) + (0) = v 10
    field_simp [hn,hg]
    ring
  · change ((-1) * ((0) - ((1) * (v 11) + (0))) + (0)) + (0) = v 11
    field_simp [hn,hg]
  · change (0) + ((1) * (v 12) + (0)) = v 12
    field_simp [hn,hg]
  · change ((-1/(2*ρ)) * (((-2*ρ) * (v 13) + (0)) - (0)) + (0)) + (0) = v 13
    field_simp [hn,hg]
  · change ((-1) * (((-1) * (v 14) + (0)) - (0)) + (0)) + (0) = v 14
    field_simp [hn,hg]
  · change ((1) * (((1) * (v 14) + ((1) * (v 15) + (0))) - (0)) + ((1) * (((-1) * (v 14) + (0)) - (0)) + (0))) + (0) = v 15
    field_simp [hn,hg]
  · change (0) + ((1) * (v 16) + (0)) = v 16
    field_simp [hn,hg]
  · change ((-1/(2*ρ)) * (((-2*ρ) * (v 13) + (0)) - (0)) + ((1) * (((-1) * (v 13) + ((1) * (v 17) + (0))) - (0)) + (0))) + (0) = v 17
    field_simp [hn,hg]

/-- The 54-row reconstruction is a left inverse to the actual 99-row operator. -/
theorem third_recovery (ρ : ℝ) (hn : ρ ≠ 0) (hg : ρ+1 ≠ 0) (v : Vec 54) :
    thirdSolve ρ (thirdRows ρ v) = v := by
  funext k
  fin_cases k
  · change (-1) * ((0) - ((1) * (v 0) + (0))) + (0) = v 0
    field_simp [hn,hg]
  · change (-1) * (((1) * (v 8) + ((1) * (v 9) + (0))) - ((1) * (v 1) + (0))) + ((-(ρ + 1)/(2*ρ)) * (((-2*ρ) * (v 25) + (0)) - ((2*ρ/(ρ + 1)) * (v 20) + (0))) + ((-1/2) * (((2*(ρ + 1)) * (v 25) + (0)) - (0)) + ((-1) * ((0) - ((1) * (v 21) + (0))) + ((1) * (v 8 - v 20) + ((1) * (v 9 - v 21) + (0)))))) = v 1
    field_simp [hn,hg]
    ring
  · change (-(ρ + 1)/(2*ρ)) * (((-2*ρ) * (v 7) + (0)) - ((2*ρ/(ρ + 1)) * (v 2) + (0))) + ((-1/2) * (((2*(ρ + 1)) * (v 7) + (0)) - (0)) + (0)) = v 2
    field_simp [hn,hg]
    ring
  · change (-1) * ((0) - ((1) * (v 3) + (0))) + (0) = v 3
    field_simp [hn,hg]
  · change (2/ρ) * ((0) - ((-ρ/2) * (v 4) + (0))) + (0) = v 4
    field_simp [hn,hg]
    ring
  · change (-1) * (((1) * (v 8) + ((1) * (v 9) + (0))) - ((1) * (v 1) + (0))) + ((-1) * (((-1) * (v 8) + (0)) - ((-1) * (v 1) + ((1) * (v 5) + (0)))) + ((-1) * ((0) - ((1) * (v 21) + (0))) + ((1) * (v 9 - v 21) + (0)))) = v 5
    field_simp [hn,hg]
    ring
  · change (1) * (((1) * (v 6) + ((-ρ/2) * (v 10) + (0))) - (0)) + ((-1) * (((-ρ/2) * (v 10) + (0)) - (0)) + (0)) = v 6
    field_simp [hn,hg]
  · change (1/(2*(ρ + 1))) * (((2*(ρ + 1)) * (v 7) + (0)) - (0)) + (0) = v 7
    field_simp [hn,hg]
  · change (-(ρ + 1)/(2*ρ)) * (((-2*ρ) * (v 25) + (0)) - ((2*ρ/(ρ + 1)) * (v 20) + (0))) + ((-1/2) * (((2*(ρ + 1)) * (v 25) + (0)) - (0)) + ((1) * (v 8 - v 20) + (0))) = v 8
    field_simp [hn,hg]
    ring
  · change (-1) * ((0) - ((1) * (v 21) + (0))) + ((1) * (v 9 - v 21) + (0)) = v 9
    field_simp [hn,hg]
  · change (-2/ρ) * (((-ρ/2) * (v 10) + (0)) - (0)) + (0) = v 10
    field_simp [hn,hg]
    ring
  · change (-1) * ((0) - ((1) * (v 11) + (0))) + (0) = v 11
    field_simp [hn,hg]
  · change (1) * (((-1) * (v 8) + (0)) - ((-1) * (v 1) + ((1) * (v 5) + (0)))) + ((1) * (((1) * (v 12) + ((-ρ/2) * (v 16) + (0))) - ((1) * (v 1) + (0))) + ((-1) * (((-ρ/2) * (v 16) + (0)) - ((1) * (v 5) + (0))) + ((-(ρ + 1)/(2*ρ)) * (((-2*ρ) * (v 25) + (0)) - ((2*ρ/(ρ + 1)) * (v 20) + (0))) + ((-1/2) * (((2*(ρ + 1)) * (v 25) + (0)) - (0)) + ((1) * (v 8 - v 20) + (0)))))) = v 12
    field_simp [hn,hg]
    ring
  · change (-1/(2*ρ)) * (((-2*ρ) * (v 13) + (0)) - (0)) + (0) = v 13
    field_simp [hn,hg]
  · change (-1) * (((-1) * (v 14) + (0)) - (0)) + (0) = v 14
    field_simp [hn,hg]
  · change (1) * (((1) * (v 14) + ((1) * (v 15) + (0))) - (0)) + ((1) * (((-1) * (v 14) + (0)) - (0)) + (0)) = v 15
    field_simp [hn,hg]
  · change (2/ρ) * (((1) * (v 8) + ((1) * (v 9) + (0))) - ((1) * (v 1) + (0))) + ((2/ρ) * (((-1) * (v 8) + (0)) - ((-1) * (v 1) + ((1) * (v 5) + (0)))) + ((-2/ρ) * (((-ρ/2) * (v 16) + (0)) - ((1) * (v 5) + (0))) + ((2/ρ) * ((0) - ((1) * (v 21) + (0))) + ((-2/ρ) * (v 9 - v 21) + (0))))) = v 16
    field_simp [hn,hg]
    ring
  · change (-1/(2*ρ)) * (((-2*ρ) * (v 13) + (0)) - (0)) + ((1) * (((-1) * (v 13) + ((1) * (v 17) + (0))) - (0)) + (0)) = v 17
    field_simp [hn,hg]
  · change (-1) * ((0) - ((1) * (v 18) + (0))) + (0) = v 18
    field_simp [hn,hg]
  · change (1/(2*(ρ + 1))) * (((2*(ρ + 1)) * (v 7) + (0)) - (0)) + ((-1) * (v 7 - v 19) + (0)) = v 19
    field_simp [hn,hg]
  · change (-(ρ + 1)/(2*ρ)) * (((-2*ρ) * (v 25) + (0)) - ((2*ρ/(ρ + 1)) * (v 20) + (0))) + ((-1/2) * (((2*(ρ + 1)) * (v 25) + (0)) - (0)) + (0)) = v 20
    field_simp [hn,hg]
    ring
  · change (-1) * ((0) - ((1) * (v 21) + (0))) + (0) = v 21
    field_simp [hn,hg]
  · change (2/ρ) * ((0) - ((-ρ/2) * (v 22) + (0))) + (0) = v 22
    field_simp [hn,hg]
    ring
  · change (-1) * ((0) - ((1) * (v 11) + (0))) + ((-1) * (v 11 - v 23) + (0)) = v 23
    field_simp [hn,hg]
  · change (1) * (((1) * (v 24) + ((-ρ/2) * (v 28) + (0))) - (0)) + ((-1) * (((-ρ/2) * (v 28) + (0)) - (0)) + (0)) = v 24
    field_simp [hn,hg]
  · change (1/(2*(ρ + 1))) * (((2*(ρ + 1)) * (v 25) + (0)) - (0)) + (0) = v 25
    field_simp [hn,hg]
  · change (1/(2*(ρ + 1))) * (((2*(ρ + 1)) * (v 7) + (0)) - (0)) + ((1) * ((0) - ((1) * (v 11) + (0))) + ((-1) * (((-1) * (v 26) + (0)) - ((-1) * (v 19) + ((1) * (v 23) + (0)))) + ((-1) * (v 7 - v 19) + ((1) * (v 11 - v 23) + (0))))) = v 26
    field_simp [hn,hg]
    ring
  · change (-1) * ((0) - ((1) * (v 11) + (0))) + ((1) * (((1) * (v 26) + ((1) * (v 27) + (0))) - ((1) * (v 19) + (0))) + ((1) * (((-1) * (v 26) + (0)) - ((-1) * (v 19) + ((1) * (v 23) + (0)))) + ((-1) * (v 11 - v 23) + (0)))) = v 27
    field_simp [hn,hg]
    ring
  · change (-2/ρ) * (((-ρ/2) * (v 28) + (0)) - (0)) + (0) = v 28
    field_simp [hn,hg]
    ring
  · change (-1) * ((0) - ((1) * (v 29) + (0))) + (0) = v 29
    field_simp [hn,hg]
  · change (1/(2*(ρ + 1))) * (((2*(ρ + 1)) * (v 7) + (0)) - (0)) + ((1) * ((0) - ((1) * (v 11) + (0))) + ((1) * (((1) * (v 30) + ((-ρ/2) * (v 34) + (0))) - ((1) * (v 19) + (0))) + ((-1) * (((-ρ/2) * (v 34) + (0)) - ((1) * (v 23) + (0))) + ((-1) * (v 7 - v 19) + ((1) * (v 11 - v 23) + (0)))))) = v 30
    field_simp [hn,hg]
    ring
  · change (-1/(2*ρ)) * (((-2*ρ) * (v 31) + (0)) - (0)) + (0) = v 31
    field_simp [hn,hg]
  · change (-1) * (((-1) * (v 32) + (0)) - (0)) + (0) = v 32
    field_simp [hn,hg]
  · change (1) * (((1) * (v 32) + ((1) * (v 33) + (0))) - (0)) + ((1) * (((-1) * (v 32) + (0)) - (0)) + (0)) = v 33
    field_simp [hn,hg]
  · change (2/ρ) * ((0) - ((1) * (v 11) + (0))) + ((-2/ρ) * (((-ρ/2) * (v 34) + (0)) - ((1) * (v 23) + (0))) + ((2/ρ) * (v 11 - v 23) + (0))) = v 34
    field_simp [hn,hg]
    ring
  · change (-1/(2*ρ)) * (((-2*ρ) * (v 31) + (0)) - (0)) + ((1) * (((-1) * (v 31) + ((1) * (v 35) + (0))) - (0)) + (0)) = v 35
    field_simp [hn,hg]
  · change (-1) * ((0) - ((1) * (v 36) + (0))) + (0) = v 36
    field_simp [hn,hg]
  · change (-1/(2*ρ)) * (((-2*ρ) * (v 13) + (0)) - (0)) + ((-1) * (v 13 - v 37) + (0)) = v 37
    field_simp [hn,hg]
  · change (-(ρ + 1)/(2*ρ)) * (((-2*ρ) * (v 43) + (0)) - ((2*ρ/(ρ + 1)) * (v 38) + (0))) + ((-1/2) * (((2*(ρ + 1)) * (v 43) + (0)) - (0)) + (0)) = v 38
    field_simp [hn,hg]
    ring
  · change (-1) * ((0) - ((1) * (v 39) + (0))) + (0) = v 39
    field_simp [hn,hg]
  · change (2/ρ) * ((0) - ((-ρ/2) * (v 40) + (0))) + (0) = v 40
    field_simp [hn,hg]
    ring
  · change (-1/(2*ρ)) * (((-2*ρ) * (v 13) + (0)) - (0)) + ((1) * (((-1) * (v 13) + ((1) * (v 17) + (0))) - (0)) + ((-1) * (v 17 - v 41) + (0))) = v 41
    field_simp [hn,hg]
  · change (1) * (((1) * (v 42) + ((-ρ/2) * (v 46) + (0))) - (0)) + ((-1) * (((-ρ/2) * (v 46) + (0)) - (0)) + (0)) = v 42
    field_simp [hn,hg]
  · change (1/(2*(ρ + 1))) * (((2*(ρ + 1)) * (v 43) + (0)) - (0)) + (0) = v 43
    field_simp [hn,hg]
  · change (-1) * (((-1) * (v 13) + ((1) * (v 17) + (0))) - (0)) + ((-1) * (((-1) * (v 44) + (0)) - ((-1) * (v 37) + ((1) * (v 41) + (0)))) + ((-1) * (v 13 - v 37) + ((1) * (v 17 - v 41) + (0)))) = v 44
    field_simp [hn,hg]
    ring
  · change (-1/(2*ρ)) * (((-2*ρ) * (v 13) + (0)) - (0)) + ((1) * (((-1) * (v 13) + ((1) * (v 17) + (0))) - (0)) + ((1) * (((1) * (v 44) + ((1) * (v 45) + (0))) - ((1) * (v 37) + (0))) + ((1) * (((-1) * (v 44) + (0)) - ((-1) * (v 37) + ((1) * (v 41) + (0)))) + ((-1) * (v 17 - v 41) + (0))))) = v 45
    field_simp [hn,hg]
    ring
  · change (-2/ρ) * (((-ρ/2) * (v 46) + (0)) - (0)) + (0) = v 46
    field_simp [hn,hg]
    ring
  · change (-1) * ((0) - ((1) * (v 47) + (0))) + (0) = v 47
    field_simp [hn,hg]
  · change (-1) * (((-1) * (v 13) + ((1) * (v 17) + (0))) - (0)) + ((1) * (((1) * (v 48) + ((-ρ/2) * (v 52) + (0))) - ((1) * (v 37) + (0))) + ((-1) * (((-ρ/2) * (v 52) + (0)) - ((1) * (v 41) + (0))) + ((-1) * (v 13 - v 37) + ((1) * (v 17 - v 41) + (0))))) = v 48
    field_simp [hn,hg]
    ring
  · change (-1/(2*ρ)) * (((-2*ρ) * (v 49) + (0)) - (0)) + (0) = v 49
    field_simp [hn,hg]
  · change (-1) * (((-1) * (v 50) + (0)) - (0)) + (0) = v 50
    field_simp [hn,hg]
  · change (1) * (((1) * (v 50) + ((1) * (v 51) + (0))) - (0)) + ((1) * (((-1) * (v 50) + (0)) - (0)) + (0)) = v 51
    field_simp [hn,hg]
  · change (ρ⁻¹^2) * (((-2*ρ) * (v 13) + (0)) - (0)) + ((-2/ρ) * (((-1) * (v 13) + ((1) * (v 17) + (0))) - (0)) + ((-2/ρ) * (((-ρ/2) * (v 52) + (0)) - ((1) * (v 41) + (0))) + ((2/ρ) * (v 17 - v 41) + (0)))) = v 52
    field_simp [hn,hg]
    ring
  · change (-1/(2*ρ)) * (((-2*ρ) * (v 49) + (0)) - (0)) + ((1) * (((-1) * (v 49) + ((1) * (v 53) + (0))) - (0)) + (0)) = v 53
    field_simp [hn,hg]

/-- The homogeneous second-stage columns lie in the kernel of T. -/
theorem second_kernel (ρ : ℝ) (v : Vec 2) :
    secondRows ρ (fun j => row (zRow ρ j) v) = 0 := by
  funext k
  fin_cases k
  · change ((1) * (0) + ((-ρ/2) * (0) + (0))) - (0) = 0
    field_simp
  · change (0) - ((1) * (0) + (0)) = 0
    field_simp
  · change ((-2*ρ) * (0) + (0)) - ((2*ρ/(ρ + 1)) * (0) + (0)) = 0
    field_simp
  · change ((1) * ((1) * (v 0) + (0)) + ((1) * ((-ρ/2) * (v 1) + (0)) + (0))) - ((1) * ((1) * (v 0) + ((-ρ/2) * (v 1) + (0))) + (0)) = 0
    field_simp
  · change ((2*(ρ + 1)) * (0) + (0)) - (0) = 0
    field_simp
  · change (0) - ((-ρ/2) * (0) + (0)) = 0
    field_simp
  · change (0) - ((-2/(ρ + 1)) * (0) + (0)) = 0
    field_simp
  · change ((-1) * ((1) * (v 0) + (0)) + (0)) - ((-1) * ((1) * (v 0) + ((-ρ/2) * (v 1) + (0))) + ((1) * ((-ρ/2) * (v 1) + (0)) + (0))) = 0
    field_simp
  · change ((-ρ/2) * (0) + (0)) - (0) = 0
    field_simp
  · change ((1) * ((1) * (v 0) + (0)) + ((-ρ/2) * ((1) * (v 1) + (0)) + (0))) - ((1) * ((1) * (v 0) + ((-ρ/2) * (v 1) + (0))) + (0)) = 0
    field_simp
  · change (0) - ((1) * (0) + (0)) = 0
    field_simp
  · change ((-2*ρ) * (0) + (0)) - (0) = 0
    field_simp
  · change ((1) * (0) + ((1) * (0) + (0))) - (0) = 0
    field_simp
  · change ((2*(ρ + 1)) * (0) + (0)) - ((-ρ - 1) * (0) + (0)) = 0
    field_simp
  · change (0) - ((1) * (0) + (0)) = 0
    field_simp
  · change (0) - ((1) * (0) + (0)) = 0
    field_simp
  · change ((-1) * (0) + (0)) - (0) = 0
    field_simp
  · change ((-ρ/2) * ((1) * (v 1) + (0)) + (0)) - ((1) * ((-ρ/2) * (v 1) + (0)) + (0)) = 0
    field_simp
    ring
  · change (0) - ((1) * (0) + (0)) = 0
    field_simp
  · change ((1) * ((1) * (v 0) + (0)) + (0)) - ((1) * ((1) * (v 0) + (0)) + (0)) = 0
    field_simp
  · change ((2*ρ/(ρ + 1)) * (0) + (0)) - (0) = 0
    field_simp
  · change ((1) * (0) + (0)) - (0) = 0
    field_simp
  · change (0) - ((-ρ - 1) * (0) + (0)) = 0
    field_simp
  · change ((-ρ/2) * ((1) * (v 1) + (0)) + (0)) - ((1) * ((-ρ/2) * (v 1) + (0)) + (0)) = 0
    field_simp
    ring
  · change ((-2/(ρ + 1)) * (0) + (0)) - ((1) * (0) + (0)) = 0
    field_simp
  · change ((-1) * (0) + ((1) * (0) + (0))) - (0) = 0
    field_simp
  · change (0) - ((1) * (0) + (0)) = 0
    field_simp

end
end Ericksen.Frame
