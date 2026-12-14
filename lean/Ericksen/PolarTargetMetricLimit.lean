import Ericksen.PolarDevelopedImageSection
import Ericksen.PolarSpiralAxialPhase

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Continuity of a Euclidean pairing with a varying finite matrix and two
varying vectors, in the coordinate topology used for the tracked strain. -/
theorem pole_matrix_pair_limit {A : ℕ→Mat} {v w : ℕ→V} {M : Mat} {u b : V}
    (mat : Tendsto A atTop (𝓝 M)) (a : Tendsto v atTop (𝓝 u)) (c : Tendsto w atTop (𝓝 b)) :
    Tendsto (fun n=>dot (v n) ((A n).mulVec (w n))) atTop (𝓝 (dot u (M.mulVec b))) := by
  have mv (i : Fin 3) : Tendsto (fun n=>∑ j,A n i j*w n j) atTop (𝓝 (∑ j,M i j*b j)):=
    tendsto_finset_sum _ fun j _=>(tendsto_pi_nhds.mp (tendsto_pi_nhds.mp mat i) j).mul (tendsto_pi_nhds.mp c j)
  exact tendsto_finset_sum _ fun i _=>(tendsto_pi_nhds.mp a i).mul (mv i)

/-- For a fixed log-polar point the source velocities converge to the axial
translation throughout both ends as the physical scale goes to zero. -/
theorem pole_source_velocity_tendsto (Y : Generator 1) (U : Mat) (ort : U.transpose*U=1) (det : U.det=1)
    (ω : ℝ) (spin : Y.spin=ω • U.mulVec (basisVector 2)) (cen : Y.field 0=0)
    (δ h : ℕ→ℝ) {H : ℝ} (small : Tendsto δ atTop (𝓝 0)) (height : Tendsto h atTop (𝓝 H)) (x : P) :
    Tendsto (fun n=>(properOrbitReading (polarRulerGenerator Y U) (poleSourceSection (δ n) (h n)) x).velocity x) atTop
      (𝓝 (H • basisVector 2)) := by
  simp_rw [pole_source_velocity Y U ort det ω spin cen]
  apply tendsto_pi_nhds.mpr;intro i;fin_cases i
  · simpa [basisVector] using (small.mul_const (Real.exp (x 0))).mul_const (Real.cos (x 1)-ω*Real.sin (x 1))
  · simpa [basisVector] using (small.mul_const (Real.exp (x 0))).mul_const (Real.sin (x 1)+ω*Real.cos (x 1))
  · simpa [basisVector] using height

/-- The squared target speed, signed density and quotient metric of the
actual image section converge at a specified lifted point. The axial
eigenline makes the horizontal projection correction tend to zero. -/
theorem pole_target_metric_limit {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (sc : c.sourceCenter=0) (cd : c.spatial.field q=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : c.material.spin=ω • U.mulVec (basisVector 2))
    (phys : ∀ z,(S z).base=materialShellMark c.sourceCenter U 1 z ∧ materialRealizedGerm d c (S z))
    (δ h : ℕ→ℝ) (k : ℕ→ℤ) {H : ℝ} (nz : H≠0) (pd : ∀ n,0<δ n)
    (small : Tendsto δ atTop (𝓝 0)) (height : Tendsto h atTop (𝓝 H)) (x : P) (M : Mat) {κ : ℝ}
    (pk : 0<κ) (sym : M.transpose=M) (ax : M.mulVec (basisVector 2)=κ • basisVector 2)
    (cv : Tendsto (fun n=>Inv.inv (α:=Mat) (poleZoomStrain g (δ n) (h n) (k n) (sliceMap x))) atTop (𝓝 M)) :
    let t:=fun n=>properOrbitReading c.spatial (poleTargetSectionAt g (δ n) (h n) (k n) x) x
    let N:=poleHorizontalMetric polePhysicalPose M (sliceMap x)
    Tendsto (fun n=>(t n).speed x) atTop (𝓝 (H^2*κ)) ∧
    Tendsto (fun n=>(t n).density x) atTop (𝓝 (Real.exp (2*x 0)*H)) ∧
    Tendsto (fun n=>(t n).metric x) atTop (𝓝 (![N 0 0,N 0 1,N 1 1]:Sym)) := by
  intro t N
  let Y:=polarRulerGenerator c.material U
  let v:=fun n=>(properOrbitReading Y (poleSourceSection (δ n) (h n)) x).velocity x
  let b:=fun i=>(properOrbitReading Y (poleSourceSection 1 0) x).tangent i x
  let B:=fun n=>Inv.inv (α:=Mat) (poleZoomStrain g (δ n) (h n) (k n) (sliceMap x))
  let V₀ : V:=H • basisVector 2
  have lim : Tendsto v atTop (𝓝 V₀):=pole_source_velocity_tendsto c.material U ort det ω spin (sc ▸ c.source_zero) δ h small height x
  have facts (n) :=pole_target_point_readings g sc cd ort det spin phys (pd n) (h n) (k n) x
  have A : M.mulVec V₀=κ • V₀:=by rw [show V₀=H • basisVector 2 from rfl,mulVec_smul,ax,smul_comm]
  have square : dot V₀ (M.mulVec V₀)=H^2*κ:=by rw [A];simp [V₀,dot,basisVector,Fin.sum_univ_three];ring
  have W : Tendsto (fun n=>(t n).speed x) atTop (𝓝 (H^2*κ)):=by
    rw [←square];exact (pole_matrix_pair_limit cv lim lim).congr (fun n=>(facts n).2.1.symm)
  refine ⟨W,?_,?_⟩
  · have den:=height.mul_const ((Real.exp (x 0))^2)
    rw [show Real.exp (2*x 0)*H=H*(Real.exp (x 0))^2 by rw [two_mul,Real.exp_add,pow_two,mul_comm]]
    exact den.congr fun n=>(facts n).1.symm
  · have tang (i : Fin 2) : b i 2=0:=by
      rcases pole_source_tangents Y 1 0 x with ⟨t0,t1⟩
      fin_cases i
      · exact (congrFun t0 2).trans (by simp [tubeRadialUnit,cyl])
      · exact (congrFun t1 2).trans (by simp [tubeAngularUnit])
    have mixed (i : Fin 2) : Tendsto (fun n=>(t n).mixed i x) atTop (𝓝 0):=by
      have zero : dot V₀ (M.mulVec (b i))=0:=by
        change dotProduct V₀ (M.mulVec _)=_
        rw [dotProduct_mulVec,←mulVec_transpose,sym,A]
        simp [V₀,basisVector,dotProduct,tang]
      rw [←zero]
      exact (pole_matrix_pair_limit cv lim (tendsto_const_nhds (x:=b i))).congr (fun n=>((facts n).2.2.1 i).symm)
    have ent (i j : Fin 2) : Tendsto (fun n=>(t n).gramEntry i j x) atTop (𝓝 (N i j)):=by
      have gram :=pole_matrix_pair_limit cv (tendsto_const_nhds (x:=b i)) (tendsto_const_nhds (x:=b j))
      have cap : Tendsto (fun n=>dot ((t n).tangent i x) ((t n).tangent j x)) atTop (𝓝 (N i j)):=by
        rw [show N i j=dot (b i) (M.mulVec (b j)) from (pole_source_log_pair M Y 1 0 x i j).symm]
        exact gram.congr (fun n=>((facts n).2.2.2 i j).symm)
      simpa [OrbitSection.gramEntry] using cap.sub (((mixed i).mul (mixed j)).div W (mul_ne_zero (pow_ne_zero 2 nz) pk.ne'))
    apply tendsto_pi_nhds.mpr;intro i;fin_cases i
    · exact ent 0 0
    · exact ent 0 1
    · exact ent 1 1

end
end Ericksen.Plane.Dilation
