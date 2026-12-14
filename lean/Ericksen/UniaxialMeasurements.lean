import Ericksen.UniaxialDevelopment
import Ericksen.UniaxialLocalFrame
import Ericksen.UniaxialCurvatureRows
import Ericksen.FrameProjector

namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame
  Ericksen.Compatibility Ericksen.Phase Ericksen.Plane
open private Ericksen.Frame.div_tensor Ericksen.Frame.divergence_trace from Ericksen.FrameProjector
open scoped ContDiff
noncomputable section

private lemma id_velocity (e : Fin 3 → V → V) (i a : Fin 3) :
    velocity e (fun b y=>y b) i a=fun y=>e i y a := by
  funext y; exact DFunLike.congr_fun ((ContinuousLinearMap.proj a : V →L[ℝ] ℝ).hasFDerivAt (x:=y)).fderiv _

/-- Directional readings of the pressure of the last unit director. The first
two read its acceleration, and the last reads its divergence. -/
theorem normal_projector_readings {e : Fin 3 → V → V} {z : V} {b : Vec 9} {p : V → ℝ}
    (gr : gram (fun i=>e i z) (fun _=>1)) (de : DifferentiableAt ℝ (e 2) z)
    (conn : ∀ i j a,along (e i) (fun y=>e j y a) z=∑ m,gamma (fun _=>1) b i j m*e m z a)
    (bal : pressureBalances (fun y=>vecMulVec (e 2 y) (e 2 y)) p z) :
    ∀ j, along (e j) p z=(![b 5,b 8,b 3+b 7] : V) j := by
  have tr:=Ericksen.Frame.divergence_trace e z (fun _=>1) (fun _=>one_ne_zero) gr
    (fun m k=>gamma (fun _=>1) b k 2 m) 2 de (fun j a=>conn j 2 a)
  have te : (fun y=>vecMulVec (e 2 y) (e 2 y))=Frame.tensor e (fun _=>1) 2 := by
    funext y a d; simp [Frame.tensor,vecMulVec]
  intro j
  have acc : ∑ a,along (e 2) (fun y=>e 2 y a) z*e j z a=gamma (fun _=>1) b 2 2 j := by
    simp only [conn,dot_combination gr,mul_one]
  rw [along,(pressure_reads_force bal).self_of_nhds.2,te]
  change ∑ a,divergence _ z a*e j z a=_
  simp only [Ericksen.Frame.div_tensor _ _ _ _ de,div_one,tr,add_mul,Finset.sum_add_distrib,acc]
  have scale : ∀ c : ℝ,(∑ a,e 2 z a*c*e j z a)=c*(if (2:Fin 3)=j then 1 else 0) := by
    intro c;rw [←gr 2 j,Finset.mul_sum];apply Finset.sum_congr rfl;intro a _;ring
  rw [scale]
  fin_cases j <;> simp +decide [Matrix.trace,Matrix.diag,gamma,coeff,idx,finProdFinEquiv,Fin.sum_univ_three,smul_eq_mul] <;> ring!

/-- In an orthonormal frame ending in the simple director, the actual
development of the uniaxial metric has constant squared lengths (1,1,q). -/
theorem uniaxial_gram {e : Fin 3 → V → V} {F : V → V} {q : ℝ} {z : V}
    (reg : DifferentiableAt ℝ F z) (gr : gram (fun i=>e i z) (fun _=>1))
    (metric : pullMetric F z=1+(q-1) • vecMulVec (e 2 z) (e 2 z)) :
    gram (fun i a=>velocity e (fun b y=>F y b) i a z) ![1,1,q] := by
  have row (i a : Fin 3) : velocity e (fun b y=>F y b) i a z=(fderiv ℝ F z (e i z)) a :=
    DFunLike.congr_fun (hasFDerivAt_pi'.mp reg.hasFDerivAt a).fderiv _
  have fv (u : V) : fderiv ℝ F z u=(chartJac F z).mulVec u := by rw [chartJac_eq reg,mat_action]
  have dy (u : V) : (vecMulVec (e 2 z) (e 2 z)).mulVec u=dotProduct (e 2 z) u • e 2 z := by
    funext a;change (∑ k,e 2 z a*e 2 z k*u k)=_ ;simp only [Pi.smul_apply,smul_eq_mul,dotProduct,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro k _;ring
  intro i j
  simp_rw [row]
  change dotProduct (fderiv ℝ F z (e i z)) (fderiv ℝ F z (e j z))=_
  rw [fv,fv,dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,←pullMetric,metric,add_mulVec,
    one_mulVec,smul_mulVec_assoc,dy,add_dotProduct,smul_dotProduct,smul_dotProduct]
  change dotProduct (e i z) (e j z)+(q-1)*(dotProduct (e 2 z) (e i z)*dotProduct (e 2 z) (e j z))=_
  rw [show dotProduct (e i z) (e j z)=_ from gr i j,
    show dotProduct (e 2 z) (e i z)=_ from gr 2 i,show dotProduct (e 2 z) (e j z)=_ from gr 2 j]
  fin_cases i <;> fin_cases j <;> simp +decide <;> ring

/-- From the physical development and the projector pressure, both curvature
tensors vanish and the same potential has the three measured derivatives on a neighborhood. -/
theorem uniaxial_physical_rows {e : Fin 3 → V → V} {F : V → V} {q : ℝ} {z : V} {p : V → ℝ}
    (nz : q≠0) (se : ∀ i,ContDiffAt ℝ 3 (e i) z) (sf : ContDiffAt ℝ 3 F z)
    (gr : ∀ᶠ y in 𝓝 z,gram (fun i=>e i y) (fun _=>1))
    (metric : ∀ᶠ y in 𝓝 z,pullMetric F y=1+(q-1) • vecMulVec (e 2 y) (e 2 y))
    (bal : pressureBalances (fun y=>vecMulVec (e 2 y) (e 2 y)) p z) :
    let b:=measured e (fun _=>1)
    ∀ᶠ y in 𝓝 z,uniaxialFlat q (b y) (jet e b y) ∧ ∀ j,along (e j) p y=(![b y 5,b y 8,b y 3+b y 7] : V) j := by
  intro b
  have ss : ∀ᶠ y in 𝓝 z,∀ i,ContDiffAt ℝ 3 (e i) y :=
    Filter.eventually_all.mpr fun i=>(se i).eventually (by decide)
  obtain ⟨U,sub,op,mark⟩:=mem_nhds_iff.mp (ss.and ((sf.eventually (by decide)).and (gr.and metric)))
  have br (y) (hy : y∈U) := measured_brackets e (fun _=>1) (fun _=>one_ne_zero) y (sub hy).2.2.1
  have es (y) (hy : y∈U) (i) := ((sub hy).1 i).of_le (show (2 : WithTop ℕ∞)≤3 by decide)
  let d:=finiteDevelopment op e b (fun i y=>y i) (fun _=>1) (fun _=>one_ne_zero) es
    (fun _ _ i=>(ContinuousLinearMap.proj i : V →L[ℝ] ℝ).contDiff.contDiffAt) br
    (fun y hy=>by simpa only [id_velocity] using (sub hy).2.2.1)
  have wt (i : Fin 3) : (![1,1,q] : V) i≠0 := by fin_cases i <;> first | exact one_ne_zero | exact nz
  let h:=finiteDevelopment op e b (fun i y=>F y i) ![1,1,q] wt es
    (fun y hy i=>contDiffAt_pi.mp (sub hy).2.1 i) br
    (fun y hy=>uniaxial_gram ((sub hy).2.1.differentiableAt (by decide)) (sub hy).2.2.1 (sub hy).2.2.2)
  filter_upwards [op.mem_nhds mark,eventually_eventually_nhds.mpr bal] with y hy byp
  have db (k) := (measured_brackets_C2 (sub hy).1 k).differentiableAt (by decide)
  have de (i) := (es y hy i).differentiableAt (by decide)
  constructor
  · intro i j k l
    exact ⟨curvature_zero op e b _ d hy db de i j k l (br y hy i j),
      curvature_zero op e b _ h hy db de i j k l (br y hy i j)⟩
  · apply normal_projector_readings (sub hy).2.2.1 (de 2) _ byp
    intro i j a;have eq:=d.connection y hy i j a
    change along (e i) (velocity e (fun k u=>u k) j a) y=
      ∑ m,gamma _ (b y) i j m*velocity e (fun k u=>u k) m a y at eq
    simpa only [id_velocity] using eq
end
end Ericksen.Repeated
