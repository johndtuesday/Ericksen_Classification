import Ericksen.RegularSphereDirectorFrame
import Ericksen.SignedRulerAxis

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Set Filter Topology Matrix Phase Frame Cartesian Compatibility
open private Ericksen.Plane.Meridian.column_inner from Ericksen.OrbitPlaneTwist

/-- The antisymmetric derivative pairing is the curl paired with the
oriented area vector, using the repository's Cartesian Jacobian convention. -/
theorem director_curl_area {e : V → V} {x : V} (reg : DifferentiableAt ℝ e x) (u v : V) :
    dot (fderiv ℝ e x u) v-dot (fderiv ℝ e x v) u=dot (crossProduct u v) (directorCurl e x) := by
  have read (w : V) : fderiv ℝ e x w=(chartJac e x).mulVec w:=by rw [chartJac_eq reg,mat_action]
  rw [read,read];simp [directorCurl,axialCurl,dot,mulVec,dotProduct,Fin.sum_univ_three,cross_apply];ring

/-- The principal Frobenius coefficient equals minus the signed frame
volume times the Cartesian director helicity. The sign is retained for
both orientations of the orthonormal frame. -/
theorem principal_twist_helicity {A : V → Mat} {x : V}
    (orth : ∀ᶠ y in 𝓝 x,(A y).transpose*A y=1)
    (reg : ∀ i,DifferentiableAt ℝ (principalColumn A i) x) (i : Fin 3) :
    principalTwist A i x= -(signedRulerVolume (fun a=>principalColumn A a x)*directorHelicity (principalColumn A i) x) := by
  let e:=principalColumn A
  let D:=fun a=>e a x
  let j:=Spectrum.nextIndex i
  let k:=Spectrum.lastIndex i
  have metric (a b : Fin 3) : (fun y=>dot (e a y) (e b y)) =ᶠ[𝓝 x] fun _=>(1:Mat) a b:=
    orth.mono fun _ h=>Ericksen.Plane.Meridian.column_inner h a b
  have pair (a b c : Fin 3) : dot (fderiv ℝ (e a) x (D c)) (D b)+dot (D a) (fderiv ℝ (e b) x (D c))=0:=by
    have h:=Tilt.dot_derivative (fun _=>D c) (e a) (e b) (reg a) (reg b)
    change fderiv ℝ _ x (D c)=_ at h
    simpa [(metric a b).fderiv_eq] using h.symm
  have gramD : gram D (fun _=>1):=by
    intro a b
    simpa only [one_apply] using (metric a b).self_of_nhds
  have cross : crossProduct (D j) (D k)=signedRulerVolume D • D i:=by
    obtain ⟨a,b,c⟩:=unit_ruler_cross_axes D gramD
    fin_cases i <;> first | exact a | exact b | exact c
  have area:=director_curl_area (reg i) (D j) (D k)
  rw [cross] at area
  change _=dotProduct (_ • _) _ at area
  rw [smul_dotProduct] at area
  change _=signedRulerVolume D*directorHelicity (e i) x at area
  change dotProduct (D i) (_-_) = _
  rw [dotProduct_sub]
  change dot (D i) (fderiv ℝ (e k) x (D j))-dot (D i) (fderiv ℝ (e j) x (D k))= -(_*_)
  linear_combination pair i k j-pair i j k-area

/-- In a signed analytic frame on the regular sphere one fixed principal
Frobenius coefficient vanishes everywhere. The pressure and co-rotation
assumptions are per label and require only local pressure primitives. -/
theorem regular_sphere_principal_twist_zero (A : V → Mat) (Y : Generator 1) (center : Y.field 0=0)
    (an : ∀ i x,dot x x=1 → AnalyticAt ℝ (principalColumn A i) x)
    (orth : ∀ x,dot x x=1 → ∀ᶠ y in 𝓝 x,(A y).transpose*A y=1)
    (bal : ∀ i x,dot x x=1 → ∃ p,pressureBalances (Tilt.tensor (principalColumn A i) (principalColumn A i)) p x)
    (move : ∀ i x,dot x x=1 → Tilt.dir Y.field (principalColumn A i) =ᶠ[𝓝 x] fun y=>Y.rotation (principalColumn A i y)) :
    ∃ i : Fin 3,∀ x,dot x x=1 → principalTwist A i x=0 := by
  have frame (x : V) (hx : dot x x=1) : ∀ᶠ y in 𝓝 x,let B : Mat:=fun i=>principalColumn A i y; B.transpose*B=1:=by
    filter_upwards [orth x hx] with y h
    have rows : (fun i=>principalColumn A i y)=(A y).transpose:=by ext i j;exact principalColumn_apply A i j y
    simp only [rows,transpose_transpose,mul_eq_one_comm.mp h]
  obtain ⟨i,van⟩:=regular_sphere_frame_untwisted_label _ Y center an frame bal move
  exact ⟨i,fun x hx=>by rw [principal_twist_helicity (orth x hx) (fun a=>(an a x hx).differentiableAt) i,(van x hx).2,mul_zero,neg_zero]⟩

end
end Ericksen.Plane.Dilation
