import Ericksen.FlatPhysicalCover
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Phase
open scoped ContDiff
noncomputable section

/-- Position and three Cartesian derivative columns of a local placement. -/
def developingJet (D : V → V) (x : V) : V × (Fin 3 → V) := (D x,fun j=>pd j D x)

/-- A Christoffel coefficient with one index raised by the inverse diagonal metric. -/
def developingGamma (g : Fin 3 → Fin 3 → V → ℝ) (i j k : Fin 3) (x : V) :=
  (pd i (g j k) x+pd j (g i k) x-pd k (g i j) x)/(2*g k k x)

/-- On a genuine orthogonal Euclidean development, the coordinate acceleration
is the specified Christoffel combination of the measured velocity columns. -/
theorem developing_second_derivative {g : Fin 3 → Fin 3 → V → ℝ} {D : V → V} {x : V}
    (sm : ContDiffAt ℝ ∞ D x) (nz : ∀ i,g i i x≠0) (diag : ∀ i j,i≠j → g i j x=0)
    (eq : ∀ᶠ y in 𝓝 x,∀ i j,metricEntry D i j y=g i j y) (i j : Fin 3) :
    pd i (pd j D) x=∑ k,developingGamma g i j k x • pd k D x := by
  let U:=fun k=>pd k D x
  have gr : gram U (fun k=>g k k x) := by
    intro a b
    change metricEntry D a b x=_
    rw [eq.self_of_nhds];by_cases h : a=b <;> simp [h,diag]
  have id (a b c : Fin 3) := pd_congr (eq.mono fun _ h=>h a b) c
  have co (k : Fin 3) : rulerCoords (fun k=>g k k x) U (pd i (pd j D) x) k=developingGamma g i j k x := by
    have e:=metric_first_kind sm i j k
    rw [id j k i,id i k j,id i j k] at e
    unfold developingGamma
    rw [← e]
    change dot (pd i (pd j D) x) (pd k D x)/g k k x=_
    ring
  have exp:=ruler_expansion _ U gr nz (pd i (pd j D) x)
  simpa only [co] using exp.symm

/-- Select column i as the position derivative in an augmented jet. -/
def jetPositionStep (i : Fin 3) : (V × (Fin 3 → V)) →L[ℝ] (V × (Fin 3 → V)) :=
  LinearMap.toContinuousLinearMap {
    toFun:=fun e=>(e.2 i,0)
    map_add':=by intro a b;exact Prod.ext rfl (zero_add _).symm
    map_smul':=by intro c a;exact Prod.ext rfl (smul_zero _).symm }

/-- Add column k to the derivative of column j; other columns receive zero. -/
def jetColumnStep (j k : Fin 3) : (V × (Fin 3 → V)) →L[ℝ] (V × (Fin 3 → V)) :=
  LinearMap.toContinuousLinearMap {
    toFun:=fun e=>(0,fun a=>if a=j then e.2 k else 0)
    map_add':=by intro a b;apply Prod.ext (zero_add _).symm;funext l;by_cases h : l=j <;> simp [h]
    map_smul':=by intro c a;apply Prod.ext (smul_zero _).symm;funext l;by_cases h : l=j <;> simp [h] }

/-- Linear differential system for position and frame along a displacement v. -/
def developingSystem (g : Fin 3 → Fin 3 → V → ℝ) (p : V × V) :
    (V × (Fin 3 → V)) →L[ℝ] (V × (Fin 3 → V)) :=
  (∑ i : Fin 3, (p.2 i) • jetPositionStep i) +
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,(p.2 i*developingGamma g i j k p.1) • jetColumnStep j k

/-- Joint analyticity of the transport coefficients in the base point and
direction for an everywhere analytic, nondegenerate diagonal ruler. -/
theorem developing_system_analytic {g : Fin 3 → Fin 3 → V → ℝ}
    (an : ∀ a b x,AnalyticAt ℝ (g a b) x) (nz : ∀ i x,g i i x≠0) (p : V × V) :
    AnalyticAt ℝ (developingSystem g) p := by
  have der (i a b : Fin 3) : AnalyticAt ℝ (pd i (g a b)) p.1 :=
    ((ContinuousLinearMap.apply ℝ ℝ (basisVector i)).analyticAt _).comp (an a b p.1).fderiv
  have gamma (i j k) : AnalyticAt ℝ (developingGamma g i j k) p.1 :=
    (((der i j k).add (der j i k)).sub (der k i j)).div (analyticAt_const.mul (an k k p.1))
      (mul_ne_zero (by norm_num) (nz _ _))
  have v (i : Fin 3) : AnalyticAt ℝ (fun p : V × V=>p.2 i) p := ((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).analyticAt p.2).comp (f:=Prod.snd) analyticAt_snd
  exact (Finset.univ.analyticAt_sum fun i _=>(v i).smul analyticAt_const).add
    (Finset.univ.analyticAt_sum fun i _=>Finset.univ.analyticAt_sum fun j _=>Finset.univ.analyticAt_sum fun k _=>
      ((v i).mul ((gamma i j k).comp (f:=Prod.fst) analyticAt_fst)).smul analyticAt_const)
end
end Ericksen.OneTwist
