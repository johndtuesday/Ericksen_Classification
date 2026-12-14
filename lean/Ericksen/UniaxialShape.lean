import Ericksen.UniaxialLevelFunction
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Compatibility Ericksen.Phase
  Ericksen.Plane Ericksen.Plane.Dilation
noncomputable section

/-- Euclidean readings of the actual derivative of the last adapted director
are the Koszul coefficients of the orthonormal frame. -/
theorem uniaxial_shape_readings {e : Fin 3 → V → V} {z : V}
    (s : ∀ i,ContDiffAt ℝ 3 (e i) z) (gr : ∀ᶠ y in 𝓝 z,gram (fun i=>e i y) (fun _=>1)) :
    let b:=measured e (fun _=>1)
    ∀ᶠ y in 𝓝 z,∀ i j,dot (fderiv ℝ (e 2) y (e i y)) (e j y)=gamma (fun _=>1) (b y) i 2 j := by
  intro b
  have ss : ∀ᶠ y in 𝓝 z,∀ i,ContDiffAt ℝ 3 (e i) y := Filter.eventually_all.mpr fun i=>(s i).eventually (by decide)
  obtain ⟨U,sub,op,mark⟩:=mem_nhds_iff.mp (ss.and gr)
  have idv (i a : Fin 3) : velocity e (fun k u=>u k) i a=fun y=>e i y a := by
    funext y;exact DFunLike.congr_fun ((ContinuousLinearMap.proj a : V →L[ℝ] ℝ).hasFDerivAt (x:=y)).fderiv _
  let d:=finiteDevelopment op e b (fun i y=>y i) (fun _=>1) (fun _=>one_ne_zero)
    (fun y hy i=>((sub hy).1 i).of_le (by decide)) (fun _ _ i=>(ContinuousLinearMap.proj i : V →L[ℝ] ℝ).contDiff.contDiffAt)
    (fun y hy=>measured_brackets e _ (fun _=>one_ne_zero) y (sub hy).2)
    (fun y hy=>by simpa only [idv] using (sub hy).2)
  filter_upwards [op.mem_nhds mark] with y hy
  intro i j
  have coord (a : Fin 3) : (fderiv ℝ (e 2) y (e i y)) a=∑ k,gamma (fun _=>1) (b y) i 2 k*e k y a := by
    have conn:=d.connection y hy i 2 a
    change along (e i) (velocity e (fun k u=>u k) 2 a) y=∑ k,gamma _ (b y) i 2 k*velocity e (fun k u=>u k) k a y at conn
    rw [idv] at conn
    simp only [idv] at conn
    have der:=((ContinuousLinearMap.proj a : V →L[ℝ] ℝ).hasFDerivAt.comp y (((sub hy).1 2).differentiableAt (by decide)).hasFDerivAt).fderiv
    exact (DFunLike.congr_fun der (e i y)).symm.trans conn
  change ∑ a,(fderiv ℝ (e 2) y (e i y) a)*(e j y a)=_
  simp only [coord,dot_combination (sub hy).2,mul_one]

/-- In an actual orthonormal tangent pair the horizontal derivative of the
unit normal has zero determinant. These four entries are Cartesian directional
derivatives, with no separately assumed shape or Gauss equation. -/
theorem uniaxial_shape_determinant {e : Fin 3 → V → V} {F : V → V} {p : V → ℝ} {z : V} {q : ℝ}
    (pos : 0<q) (distinct : q≠1) (se : ∀ i,ContDiffAt ℝ 3 (e i) z) (sf : ContDiffAt ℝ 3 F z)
    (gr : ∀ᶠ y in 𝓝 z,gram (fun i=>e i y) (fun _=>1))
    (metric : ∀ᶠ y in 𝓝 z,pullMetric F y=1+(q-1) • vecMulVec (e 2 y) (e 2 y))
    (bal : pressureBalances (fun y=>vecMulVec (e 2 y) (e 2 y)) p z) :
    ∀ᶠ y in 𝓝 z,let S:=fun (i j : Fin 3)=>dot (fderiv ℝ (e 2) y (e i y)) (e j y)
      S 0 0*S 1 1-S 0 1*S 1 0=0 ∧ S 0 1=S 1 0 ∧ S 0 2=0 ∧ S 1 2=0 := by
  filter_upwards [uniaxial_frame_exclusion pos distinct se sf gr metric bal,uniaxial_shape_readings se gr] with y ex sh
  dsimp only
  simp only [sh]
  let b:=measured e (fun _=>1) y
  change b 2=0 ∧ 4*b 3*b 7=(b 4+b 6)^2 at ex
  change gamma (fun _=>1) b 0 2 0*gamma (fun _=>1) b 1 2 1-gamma (fun _=>1) b 0 2 1*gamma (fun _=>1) b 1 2 0=0 ∧
    gamma (fun _=>1) b 0 2 1=gamma (fun _=>1) b 1 2 0 ∧ gamma (fun _=>1) b 0 2 2=0 ∧ gamma (fun _=>1) b 1 2 2=0

  simp only [show gamma (fun _=>1) b 0 2 0=b 3 by simp [gamma,coeff,smul_eq_mul] <;> ring!,
    show gamma (fun _=>1) b 1 2 1=b 7 by simp [gamma,coeff,smul_eq_mul] <;> ring!,
    show gamma (fun _=>1) b 0 2 1=(b 4+b 6-b 2)/2 by simp [gamma,coeff,smul_eq_mul] <;> ring!,
    show gamma (fun _=>1) b 1 2 0=(b 6+b 4+b 2)/2 by simp [gamma,coeff,smul_eq_mul] <;> ring!,
    show gamma (fun _=>1) b 0 2 2=0 by simp [gamma,coeff,smul_eq_mul] <;> ring!,
    show gamma (fun _=>1) b 1 2 2=0 by simp [gamma,coeff,smul_eq_mul] <;> ring!,ex.1]
  constructor
  · nlinarith only [ex.2]
  · exact ⟨by ring,by trivial,by trivial⟩
end
end Ericksen.Repeated
