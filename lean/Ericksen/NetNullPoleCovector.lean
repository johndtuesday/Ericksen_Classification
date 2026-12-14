import Ericksen.NetNonnullPoleChart
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- A signed null direction that pairs nontrivially with a given nonzero
null lapse covector. The sign matters; the other direction can pair to zero. -/
theorem net_null_direction {p q A B : ℝ} (hp : p≠0) (ha : A≠0)
    (null : p*A^2+q*B^2=0) : ∃ s : ℝ,s≠0 ∧ p= -q*s^2 ∧ p*A+q*s*B≠0 := by
  have hb : B≠0 := by
    rintro rfl; exact (mul_ne_zero hp (pow_ne_zero 2 ha)) (by linear_combination null)
  refine ⟨-B/A,div_ne_zero (neg_ne_zero.mpr hb) ha,?_,?_⟩
  · field_simp [ha]; linear_combination null
  · have eq : p*A+q*(-B/A)*B=2*p*A := by field_simp [ha]; linear_combination -null
    rw [eq]; exact mul_ne_zero (mul_ne_zero (by norm_num) hp) ha

/-- Contraction of the lapse covector with a fixed null covector in the
horizontal physical frame. It is the sole denominator in the null chart. -/
def netNullPairing (L : Fin 3 → V → ℝ) (t : V) (n i j : Fin 3) (s : ℝ) (y : V) : ℝ :=
  t i*netLapseForm L n i y+t j*s*netLapseForm L n j y

/-- The two derivatives of the null pairing, obtained from parallel transport
of the actual lapse differential. These formulas do not require division by its norm. -/
theorem net_null_pairing_rates {L : Fin 3 → V → ℝ} {t : V} {n i j : Fin 3} {y : V} {s : ℝ}
    (ij : i≠j) (ni : n≠i) (nj : n≠j) (nz : ∀ m,m≠n → t m≠0)
    (hs : s≠0) (null : t i= -t j*s^2) (reg : ∀ m,ContDiffAt ℝ ∞ (L m) y)
    (h : netPoleHessianZero L t n i j y) :
    let N:=netNullPairing L t n i j s
    netD L i N y= -s⁻¹*netD L j (L i) y*N y ∧ netD L j N y= -s*netD L i (L j) y*N y := by
  intro N
  obtain ⟨ii,ij'⟩ := net_pole_parallel_rates ij ni nj nz (h 0 0) (h 0 1)
  obtain ⟨jj,ji⟩ := net_pole_parallel_rates ij.symm nj ni nz (h 1 1) (h 1 0)
  have rate (u : Fin 3) : netD L u N y =
      t i*netD L u (netLapseForm L n i) y + t j*s*netD L u (netLapseForm L n j) y := by
    have di := (net_lapse_form_smooth reg n i).differentiableAt (by decide)
    have dj := (net_lapse_form_smooth reg n j).differentiableAt (by decide)
    exact DFunLike.congr_fun ((di.hasFDerivAt.const_mul (t i)).add (dj.hasFDerivAt.const_mul (t j*s))).fderiv _
  rw [rate,rate,ii,ij',jj,ji]; dsimp only [N,netNullPairing]
  constructor <;> field_simp [nz i ni.symm,nz j nj.symm,hs] <;> rw [null] <;> ring

/-- Coordinate derivative of a weighted Lamé length divided by the null
pairing. The derivative includes the denominator and the moving coordinate length. -/
theorem net_pole_quotient_rate {L : Fin 3 → V → ℝ} {y : V} {N : V → ℝ} (u v : Fin 3) (c : ℝ)
    (reg : DifferentiableAt ℝ (L v) y) (dn : DifferentiableAt ℝ N y) (hn : N y≠0) :
    pd u (fun z=>c*(netLapse L v z*(N z)⁻¹)) y =
      c*netLapse L u y*netLapse L v y*((N y)⁻¹*netD L u (L v) y-(N y^2)⁻¹*netD L u N y) := by
  have dinv := (hasDerivAt_inv hn).comp_hasFDerivAt y dn.hasFDerivAt
  have dh : DifferentiableAt ℝ (netLapse L v) y := reg.exp
  have prod := ((dh.hasFDerivAt.mul dinv).const_mul c)
  simp only [Function.comp_def] at prod
  rw [net_pd_from_frame L u]; change _*fderiv ℝ _ y (netFrameField L u y)=_
  rw [prod.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  change _*(c*(netLapse L v y*(-(N y^2)⁻¹*netD L u N y)+(N y)⁻¹*netD L u (netLapse L v) y))=_
  rw [net_lapse_first u v reg]; ring

/-- The normalized complementary null covector is closed wherever its pairing
denominator is nonzero. It integrates even at a null value of dL. -/
theorem net_null_companion_closed {L : Fin 3 → V → ℝ} {t : V} {n i j : Fin 3} {y : V} {s : ℝ}
    (ij : i≠j) (ni : n≠i) (nj : n≠j) (nz : ∀ m,m≠n → t m≠0)
    (hs : s≠0) (null : t i= -t j*s^2) (reg : ∀ m,ContDiffAt ℝ ∞ (L m) y)
    (h : netPoleHessianZero L t n i j y) (hn : netNullPairing L t n i j s y≠0) :
    let N:=netNullPairing L t n i j s
    pd i (fun z=>t i*(netLapse L j z*(N z)⁻¹)) y =
      pd j (fun z=>(-t j*s)*(netLapse L i z*(N z)⁻¹)) y := by
  intro N
  have dn : DifferentiableAt ℝ N y := ((net_lapse_form_smooth reg n i).differentiableAt (by decide) |>.const_mul (t i)).add
    ((net_lapse_form_smooth reg n j).differentiableAt (by decide) |>.const_mul (t j*s))
  obtain ⟨p,q⟩ := net_null_pairing_rates ij ni nj nz hs null reg h
  rw [net_pole_quotient_rate i j _ ((reg j).differentiableAt (by decide)) dn hn,
      net_pole_quotient_rate j i _ ((reg i).differentiableAt (by decide)) dn hn,p,q]
  change _=_
  have nzN : N y≠0 := hn
  change _ * _ * _ * ((N y)⁻¹*_-(N y^2)⁻¹*(-s⁻¹*_*N y)) =
    _ * _ * _ * ((N y)⁻¹*_-(N y^2)⁻¹*(-s*_*N y))
  field_simp [nzN,hs]; rw [null]; ring
end
end Ericksen.OneTwist
