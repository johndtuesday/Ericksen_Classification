import Ericksen.CylinderModeConverse
import Ericksen.CylinderQuotientRecovery

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix Local

/-- Five tensor readings on a first variation in the physical cylindrical ruler.
The third entry is the angular-axial Gram variation at a mixed cylinder. -/
def tensorVariation (α β d p : ℝ) (f g η : Field) (r z : ℝ) : Modes :=
  let S := transverse α β d p f g η
  ![S.tt r z,r*dz S.tt r z,β*r*dz η r z,S.rz r z,r*dr S.rz r z]

/-- The measured θz component really is the first variation of the physical
Gram entry. Its zeroth order axial phase entry vanishes. -/
theorem angular_axial_jet {p A F J U Q V D : ℝ} {x u y h v k l : ℝ → ℝ}
    (jet : BlockJet p A F J U Q V D x u y h v k l) (β : ℝ) :
    HasDerivAt (fun t => β*h t*v t) (β*Q) 0 := by
  convert (jet.hh.jet.const_mul β).mul jet.vv.jet using 1
  simp [jet.hh.at_zero,jet.vv.at_zero]

/-- The two coefficients of r⁻¹ and r in the mixed radial-axial strain variation. -/
def mixedCoefficients (α β d p K : ℝ) (m : Modes) : ℝ × ℝ :=
  ((α+β*p*K)*m 1+d*m 3,d*m 4+β*p*m 2)

/-- The measured five-component response throughout the rectangle, with both target
origins eliminated. -/
def profileResponse (α β d p K : ℝ) (m : Modes) (r z : ℝ) : Modes :=
  let c := mixedCoefficients α β d p K m
  ![2*β*(m 0+m 1*z)/r^2,2*β*m 1/r,β*(K*m 1/r+m 2*r),c.1/r+c.2*r,-c.1/r+c.2*r]

/-- Differentiating the physical strain profiles gives the five tensor entries
and their radial responses, for every represented perturbation. -/
theorem represented_tensor_response {b : Box} {α β d p : ℝ} (ang : β≠0) (mix : p≠0)
    {f g η : Field} {m : Modes} (rep : Represents b (phaseFactor α β p) f g η m)
    {r z : ℝ} (hr : r∈b.R) (hz : z∈b.Z) :
    tensorVariation α β d p f g η r z=profileResponse α β d p (phaseFactor α β p) m r z := by
  obtain ⟨c,h,hf,hg,he⟩ := rep
  let K := phaseFactor α β p
  let G := fun s => h+heightMode m s
  have phase : Agrees b η (fun r z => K*(m 0+m 1*z)/r^2+(c+m 2*z)) := by
    intro s hs t ht; rw [he s hs t ht]; dsimp [angleMode,K]; ring
  obtain ⟨_,tt,_,rz⟩ := stress_profiles b ang mix f g η G hf hg phase
  let a := (mixedCoefficients α β d p K m).1
  let v := (mixedCoefficients α β d p K m).2
  let S := transverse α β d p f g η
  have shear : Agrees b S.rz (fun s _ => a/s+v*s) := by
    intro s hs t ht; have nr := (b.positive s hs).ne'
    have dg : deriv G s=m 3/s+m 4*s := (height_mode_jet m h nr).deriv
    rw [rz s hs t ht]; dsimp only; rw [dg]
    dsimp [a,v,mixedCoefficients,K]; ring
  have nr := (b.positive r hr).ne'
  have jl := ((hasDerivAt_id' z).const_mul (m 1)).const_add (m 0)
  have ja := (((jl.const_mul K).div_const (r^2)).add (((hasDerivAt_id' z).const_mul (m 2)).const_add c))
  have jrz := ((hasDerivAt_const r a).div (hasDerivAt_id' r) nr).add ((hasDerivAt_id' r).const_mul v)
  funext i; fin_cases i
  · exact tt r hr z hz
  · change r*dz S.tt r z=_
    rw [agrees_dz tt r hr z hz]
    change r*deriv _ z=2*β*m 1/r
    rw [((jl.const_mul (2*β)).div_const (r^2)).deriv]
    field_simp [nr]; ring
  · change β*r*dz η r z=_
    rw [agrees_dz phase r hr z hz]
    change β*r*deriv _ z=β*(K*m 1/r+m 2*r)
    rw [ja.deriv]; field_simp [nr]; ring
  · exact shear r hr z hz
  · change r*dr S.rz r z= -a/r+v*r
    rw [agrees_dr shear r hr z hz]
    change r*deriv _ r=_; rw [jrz.deriv]; field_simp [nr]; ring

/-- Measure a mode at unit radius and zero based height. -/
def encode (α β d p K : ℝ) (m : Modes) : Modes := profileResponse α β d p K m 1 0

/-- Explicit linear inverse from the five cylindrical tensor readings to the
five physical coefficients. Only β and d occur as denominators. -/
def decode (α β d p K : ℝ) : Modes →ₗ[ℝ] Modes where
  toFun o :=
    let v := o 1/(2*β)
    let w := o 2/β-K*v
    ![o 0/(2*β),v,w,((o 3-o 4)/2-(α+β*p*K)*v)/d,((o 3+o 4)/2-β*p*w)/d]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by funext i; fin_cases i <;> simp <;> ring

/-- Recover the original mode coefficients from the based tensor measurements. -/
theorem decode_encode {α β d p K : ℝ} (ang : β≠0) (ax : d≠0) (m : Modes) :
    decode α β d p K (encode α β d p K m)=m := by
  funext i; fin_cases i <;> simp [decode,encode,profileResponse,mixedCoefficients] <;>
    field_simp [ang,ax] <;> ring

/-- Every five-tuple of measured variations has one decoded five-mode candidate. -/
theorem encode_decode {α β d p K : ℝ} (ang : β≠0) (ax : d≠0) (o : Modes) :
    encode α β d p K (decode α β d p K o)=o := by
  funext i; fin_cases i <;> simp [decode,encode,profileResponse,mixedCoefficients] <;>
    field_simp [ang,ax] <;> ring

/-- The radial generator in measured tensor coordinates. In particular the
radial derivative of the mixed value is already the fifth observation. -/
def responseGenerator (K : ℝ) (o : Modes) : Modes :=
  ![-2*o 0,-o 1,o 2-K*o 1,o 4,o 3]

/-- Conjugating the tensor response generator gives the five radial weights. -/
theorem decode_generator (α β d p K : ℝ) (o : Modes) (i : Fin 5) :
    decode α β d p K (responseGenerator K o) i=weight i*decode α β d p K o i := by
  fin_cases i <;> simp [decode,responseGenerator,weight] <;> ring_nf

/-- A positive change of radial unit acts on the measured profiles by precisely
the finite physical dilation of the five coefficients. -/
theorem response_dilation (α β d p K : ℝ) (m : Modes) {ρ : ℝ} (pr : 0<ρ) :
    profileResponse α β d p K m ρ 0=encode α β d p K (scaleModes ρ m) := by
  funext i; fin_cases i <;> simp [profileResponse,encode,mixedCoefficients,scaleModes] <;>
    field_simp [pr.ne'] <;> first | trivial | ring
  simp

end
end Ericksen.Plane.CylinderModes
