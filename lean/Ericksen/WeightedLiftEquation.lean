import Ericksen.WeightedRadialLift

namespace Ericksen.Plane.RadialLift
open Set Filter Topology Local Phase
noncomputable section

/-- The symmetric lift acts on the radial/height plane by the quotient matrix
and on transverse tangents by the rr entry. -/
def coefficientAction (A : Fin 2 → Fin 2 → ℝ) (n : X) (v : Space) : Space :=
  (fun i => A 0 0 * v.1 i + A 0 1 * v.2 * n i,
   A 1 0 * (∑ i, n i * v.1 i) + A 1 1 * v.2)

def pairing (v w : Space) := (∑ i, v.1 i * w.1 i) + v.2 * w.2

private theorem split_form (A : Fin 2 → Fin 2 → ℝ) (n : X) (v w : Space) :
    pairing v (coefficientAction A n w) =
    A 0 0 * (∑ i, v.1 i * w.1 i) + A 0 1 * w.2 * (∑ i, n i * v.1 i) +
    v.2 * (A 1 0 * (∑ i, n i * w.1 i) + A 1 1 * w.2) := by
  simp only [pairing,coefficientAction,Fin.sum_univ_four]
  ring

theorem coefficient_symmetric (A : Fin 2 → Fin 2 → ℝ) (hs : A 1 0 = A 0 1)
    (n : X) (v w : Space) :
    pairing v (coefficientAction A n w) = pairing w (coefficientAction A n v) := by
  simp only [split_form,hs,Fin.sum_univ_four]
  ring

/-- The quotient coercivity constant is retained in all five directions, for
any unit radial vector. No division by radius enters this estimate. -/
theorem coefficient_coercive (A : Fin 2 → Fin 2 → ℝ) (lo : ℝ)
    (lower : ∀ u : P, lo * (∑ i, u i ^ 2) ≤ ∑ i, ∑ j, u i * A i j * u j)
    (n : X) (unit : ∑ i, n i ^ 2 = 1) (v : Space) :
    lo * pairing v v ≤ pairing v (coefficientAction A n v) := by
  let s := ∑ i, n i * v.1 i
  let q := ∑ i, v.1 i ^ 2
  have cs : s^2 ≤ q := by
    simpa [s,q,unit] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ n v.1
  have rr := lower ![1,0]
  have rz := lower ![s,v.2]
  simp [Fin.sum_univ_two] at rr rz
  have tangent := mul_le_mul_of_nonneg_right rr (sub_nonneg.mpr cs)
  rw [split_form]
  have qq : (∑ i,v.1 i * v.1 i) = q := by simp [q,pow_two]
  simp only [pairing,qq]
  change lo * (q + v.2 * v.2) ≤ A 0 0 * q + A 0 1 * v.2 * s + v.2 * (A 1 0 * s + A 1 1 * v.2)
  linarith

/-- If all four quotient entries are bounded by H, the five-dimensional form
has the upper quadratic bound 2H. -/
theorem coefficient_upper (A : Fin 2 → Fin 2 → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (bound : ∀ i j, |A i j| ≤ H) (n : X) (unit : ∑ i, n i ^ 2 = 1) (v : Space) :
    pairing v (coefficientAction A n v) ≤ (2*H) * pairing v v := by
  let s := ∑ i, n i * v.1 i
  let q := ∑ i, v.1 i ^ 2
  have cs : s^2 ≤ q := by
    simpa [s,q,unit] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ n v.1
  have qq : (∑ i,v.1 i * v.1 i) = q := by simp [q,pow_two]
  have hq : 0 ≤ q := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have cross (a : ℝ) (ha : |a| ≤ H) : a*(v.2*s) ≤ H*((v.2^2+q)/2) := by
    have ab : |v.2*s| ≤ (v.2^2+q)/2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (v.2-s),sq_nonneg (v.2+s)]
    calc
      _ ≤ |a*(v.2*s)| := le_abs_self _
      _ = |a| * |v.2*s| := abs_mul .. 
      _ ≤ _ := mul_le_mul ha ab (abs_nonneg _) hH
  have rr := mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) (bound 0 0)) hq
  have zz := mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) (bound 1 1)) (sq_nonneg v.2)
  rw [split_form]
  simp only [pairing,qq]
  change A 0 0 * q + A 0 1 * v.2 * s + v.2 * (A 1 0 * s + A 1 1 * v.2) ≤ _
  linarith [cross _ (bound 0 1),cross _ (bound 1 0)]

def scalarLift (ψ : P → ℝ) (p : Space) := ψ ![radius p.1,p.2]

def cartesianGradient (u : Space → ℝ) (p : Space) : Space :=
  (fun i => deriv (fun t : ℝ => u (p.1+t • basisVector i,p.2)) 0,
   deriv (fun t : ℝ => u (p.1,p.2+t)) 0)

/-- The coordinate derivatives of the radial scalar lift give its actual
Euclidean gradient off the axis. -/
theorem scalar_gradient (ψ : P → ℝ) (x : X) (z : ℝ) (hr : 0 < radius x)
    (dψ : DifferentiableAt ℝ ψ ![radius x,z]) :
    cartesianGradient (scalarLift ψ) (x,z) =
      ((fun i => direction x i * fderiv ℝ ψ ![radius x,z] (basisVector 0)),
                fderiv ℝ ψ ![radius x,z] (basisVector 1)) := by
  apply Prod.ext
  · funext i
    let line : ℝ → P := fun t => ![radius (x+t • basisVector i),z]
    have d : HasDerivAt line (direction x i • basisVector 0) 0 := by
      apply hasDerivAt_pi.mpr
      intro j
      fin_cases j <;> simp [line,basisVector] <;> first | exact radius_partial x hr i | exact hasDerivAt_const _ _
    have h : DifferentiableAt ℝ ψ (line 0) := by simpa [line] using dψ
    change deriv (ψ ∘ line) 0 = _
    rw [(h.hasFDerivAt.comp_hasDerivAt 0 d).deriv]
    simp [line]
  · have d : HasDerivAt (fun t : ℝ => (![radius x,z+t] : P)) (basisVector 1) 0 := by
      apply hasDerivAt_pi.mpr
      intro j
      fin_cases j <;> simp [basisVector] <;> first | exact hasDerivAt_const _ _ | exact (hasDerivAt_id _).const_add _
    have h : DifferentiableAt ℝ ψ ![radius x,z+0] := by simpa using dψ
    change deriv (ψ ∘ fun t : ℝ => ![radius x,z+t]) 0 = _
    simpa using (h.hasFDerivAt.comp_hasDerivAt 0 d).deriv

/-- Components of the quotient flux, using the same first derivative and
coordinate sum as in the stated H.6.2 obligation. -/
def quotientFlux (A : P → Fin 2 → Fin 2 → ℝ) (ψ : P → ℝ) (i : Fin 2) (y : P) :=
  ∑ j, A y i j * fderiv ℝ ψ y (basisVector j)

theorem constitutive_flux (A : P → Fin 2 → Fin 2 → ℝ) (ψ : P → ℝ) (x : X) (z : ℝ)
    (hr : 0 < radius x) (dψ : DifferentiableAt ℝ ψ ![radius x,z]) :
    coefficientAction (A ![radius x,z]) (direction x) (cartesianGradient (scalarLift ψ) (x,z)) =
      flux (quotientFlux A ψ 0) (quotientFlux A ψ 1) (x,z) := by
  rw [scalar_gradient ψ x z hr dψ]
  apply Prod.ext
  · funext i
    simp [coefficientAction,flux,quotientFlux,Fin.sum_univ_two]
    ring
  · simp only [coefficientAction,flux,quotientFlux,Fin.sum_univ_two]
    simp_rw [← mul_assoc,← sq,← Finset.sum_mul,direction_unit x hr,one_mul]

/-- The weighted quotient divergence is exactly r³ times the ordinary
five-dimensional divergence of the lifted quotient flux off the axis. -/
theorem weighted_divergence_identity (F : Fin 2 → P → ℝ) (x : X) (z : ℝ)
    (hr : 0 < radius x) (df : ∀ i, DifferentiableAt ℝ (F i) ![radius x,z]) :
    (∑ i : Fin 2, fderiv ℝ (fun y : P => (y 0)^3 * F i y) ![radius x,z] (basisVector i)) =
      (radius x)^3 * cartesianDiv (flux (F 0) (F 1)) x z := by
  let y : P := ![radius x,z]
  let R : P → ℝ := fun p => p 0
  have dR := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) y).differentiableAt
  have d3 : DifferentiableAt ℝ (fun p : P => (p 0)^3) y := dR.pow 3
  have cube (i : Fin 2) : fderiv ℝ (fun p : P => (p 0)^3) y (basisVector i) =
      3 * (radius x)^2 * basisVector i 0 := by
    have d := ((hasDerivAt_id' (y 0)).pow 3).comp_hasFDerivAt y (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) y)
    change fderiv ℝ ((fun t : ℝ => t^3) ∘ R) y (basisVector i) = _
    rw [d.fderiv]
    simp [R,y]
  have each (i : Fin 2) :
      fderiv ℝ (fun p : P => (p 0)^3 * F i p) y (basisVector i) =
      y 0^3 * fderiv ℝ (F i) y (basisVector i) +
      F i y * (3 * (radius x)^2 * basisVector i 0) := by
    rw [fderiv_mul d3 (df i)]
    simp [cube]
  rw [flux_divergence _ _ _ _ hr (df 0) (df 1),Fin.sum_univ_two]
  change fderiv ℝ _ y _ + fderiv ℝ _ y _ = _
  rw [each,each]
  simp [basisVector,y]
  field_simp [hr.ne']
  ring

def constitutiveField (A : P → Fin 2 → Fin 2 → ℝ) (ψ : P → ℝ) (p : Space) : Space :=
  coefficientAction (A ![radius p.1,p.2]) (direction p.1) (cartesianGradient (scalarLift ψ) p)

/-- Exact off-axis equation for the constitutive field of the actual lifted
phase. Only local smoothness and the pointwise quotient equation are used. -/
theorem off_axis_equilibrium (A : P → Fin 2 → Fin 2 → ℝ) (ψ : P → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun y => A y i j) {y | 0 < y 0})
    (hψ : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) (x : X) (z : ℝ) (hr : 0 < radius x)
    (eqn : (∑ i : Fin 2, fderiv ℝ (fun y : P => (y 0)^3 *
      ∑ j, A y i j * fderiv ℝ ψ y (basisVector j)) ![radius x,z] (basisVector i)) = 0) :
    cartesianDiv (constitutiveField A ψ) x z = 0 := by
  let y : P := ![radius x,z]
  let F := quotientFlux A ψ
  have op : IsOpen {p : P | 0 < p 0} := isOpen_lt continuous_const (continuous_apply _)
  have dy : {p : P | 0 < p 0} ∈ 𝓝 y := op.mem_nhds hr
  have dψ := hψ.contDiffAt dy
  have df (i : Fin 2) : DifferentiableAt ℝ (F i) y := by
    apply DifferentiableAt.sum
    intro j _
    exact ((ha i j).contDiffAt dy |>.differentiableAt le_rfl).mul
      (((dψ.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl)
  have ident := weighted_divergence_identity F x z hr df
  have zero : cartesianDiv (flux (F 0) (F 1)) x z = 0 :=
    (mul_eq_zero.mp (ident.symm.trans eqn)).resolve_left (pow_ne_zero _ hr.ne')
  have same (w : X) (t : ℝ) (hw : 0 < radius w) : constitutiveField A ψ (w,t) =
      flux (F 0) (F 1) (w,t) :=
    constitutive_flux A ψ w t hw ((hψ.contDiffAt (op.mem_nhds hw)).differentiableAt (by norm_num))
  have each (i : Fin 4) :
      deriv (fun t : ℝ => (constitutiveField A ψ (x+t • basisVector i,z)).1 i) 0 =
      deriv (fun t : ℝ => (flux (F 0) (F 1) (x+t • basisVector i,z)).1 i) 0 := by
    apply Filter.EventuallyEq.deriv_eq
    have near := (continuousAt_const.eventually_lt (radius_partial x hr i).continuousAt (by simpa using hr))
    filter_upwards [near] with t ht
    rw [same _ _ ht]
  have axial : (fun t : ℝ => (constitutiveField A ψ (x,z+t)).2) =
      fun t : ℝ => (flux (F 0) (F 1) (x,z+t)).2 := by funext t; rw [same _ _ hr]
  simpa only [cartesianDiv,each,axial] using zero

private theorem radial_pairing (n : X) (h : ∑ i, n i ^ 2 = 1) (a b : ℝ) :
    pairing ((fun i => n i*a),b) ((fun i => n i*a),b) = a^2+b^2 := by
  unfold pairing
  simp only
  have eq (i : Fin 4) : (n i*a)*(n i*a) = n i^2*a^2 := by ring
  simp_rw [eq, ← Finset.sum_mul, h,one_mul,pow_two]

/-- The lifted gradient has exactly the squared Euclidean length of the
original two-component gradient at every positive radius. -/
theorem lifted_gradient_square (ψ : P → ℝ) (x : X) (z : ℝ) (hr : 0 < radius x)
    (dψ : DifferentiableAt ℝ ψ ![radius x,z]) :
    let v := cartesianGradient (scalarLift ψ) (x,z)
    pairing v v = ∑ i : Fin 2, (fderiv ℝ ψ ![radius x,z] (basisVector i))^2 := by
  dsimp only
  rw [scalar_gradient ψ x z hr dψ, radial_pairing _ (direction_unit x hr), Fin.sum_univ_two]

/-- Bounded quotient entries give the flux estimate needed for a shrinking
cutoff tube. The right side is uniform in the radial direction and height. -/
theorem lifted_flux_square_bound (A : P → Fin 2 → Fin 2 → ℝ) (ψ : P → ℝ)
    (x : X) (z : ℝ) (hr : 0 < radius x) (dψ : DifferentiableAt ℝ ψ ![radius x,z])
    {H C : ℝ} (hH : 0 ≤ H) (bound : ∀ i j, |A ![radius x,z] i j| ≤ H)
    (grad : halfPlaneGradientBound ψ C) :
    let J := constitutiveField A ψ (x,z)
    pairing J J ≤ 4*H^2*(C/radius x)^2 := by
  let y : P := ![radius x,z]
  let g : P := fun i => fderiv ℝ ψ y (basisVector i)
  let F := quotientFlux A ψ
  have bg : ∑ i, g i ^ 2 ≤ (C/radius x)^2 := grad y hr
  have row (i : Fin 2) : (F i y)^2 ≤ (2*H^2)*(C/radius x)^2 := by
    have sq (j) : (A y i j)^2 ≤ H^2 := by
      simpa using (sq_le_sq₀ (abs_nonneg _) hH).mpr (bound i j)
    have coeff : ∑ j, (A y i j)^2 ≤ 2*H^2 := by rw [Fin.sum_univ_two]; linarith [sq 0,sq 1]
    apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A y i) g).trans
    exact mul_le_mul coeff bg (Finset.sum_nonneg (fun j _ => sq_nonneg _)) (by positivity)
  dsimp only
  unfold constitutiveField
  rw [constitutive_flux _ _ _ _ hr dψ]
  change pairing ((fun i => F 0 y * direction x i), F 1 y)
    ((fun i => F 0 y * direction x i), F 1 y) ≤ _
  simp_rw [mul_comm (F 0 y),radial_pairing _ (direction_unit x hr)]
  linarith [row 0,row 1]

end
end Ericksen.Plane.RadialLift
