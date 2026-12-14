import Ericksen.NetLeafQuadraticTrace
namespace Ericksen.OneTwist
open Set Filter Topology Polynomial Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- Clearing the second reciprocal derivative by differentiating w h = 1
twice in the actual coordinate direction. -/
theorem net_reciprocal_second_identity {w h : V → ℝ} {x : V} (i : Fin 3)
    (sw : ContDiffAt ℝ ∞ w x) (sh : ContDiffAt ℝ ∞ h x) (recip : ∀ᶠ y in 𝓝 x,w y*h y=1) :
    2*(pd i w x)^2-w x*pd i (pd i w) x=pd i (pd i h) x*(w x)^3 := by
  have mulRow {f g : V → ℝ} {y : V} (df : DifferentiableAt ℝ f y) (dg : DifferentiableAt ℝ g y) :
      pd i (fun z=>f z*g z) y=f y*pd i g y+g y*pd i f y :=
    DFunLike.congr_fun (df.hasFDerivAt.mul dg.hasFDerivAt).fderiv _
  have row : ∀ᶠ y in 𝓝 x,w y*pd i h y+h y*pd i w y=0 := by
    filter_upwards [(sw.of_le (by simp : (1:WithTop ℕ∞)≤∞)).eventually (by decide),(sh.of_le (by simp : (1:WithTop ℕ∞)≤∞)).eventually (by decide),recip.eventually_nhds] with y wf hf eq
    have d:=pd_congr (show (fun z=>w z*h z)=ᶠ[𝓝 y] fun _=>1 from eq) i
    rw [mulRow (wf.differentiableAt le_rfl) (hf.differentiableAt le_rfl)] at d
    simpa [pd] using d
  have dx :=pd_congr (show (fun y=>w y*pd i h y+h y*pd i w y)=ᶠ[𝓝 x] fun _=>0 from row) i
  have dw:=(pd_smooth sw i).differentiableAt (by decide)
  have dh:=(pd_smooth sh i).differentiableAt (by decide)
  have fw:=sw.differentiableAt (by decide)
  have fh:=sh.differentiableAt (by decide)
  have sec : w x*pd i (pd i h) x+pd i h x*pd i w x+
      (h x*pd i (pd i w) x+pd i w x*pd i h x)=0 := by
    change fderiv ℝ (fun y=>w y*pd i h y+h y*pd i w y) x (basisVector i)=pd i (fun _=>0) x at dx
    rw [((fw.hasFDerivAt.mul dh.hasFDerivAt).add (fh.hasFDerivAt.mul dw.hasFDerivAt)).fderiv] at dx
    simpa [pd] using dx
  linear_combination -(w x)^2*sec + 2*w x*pd i w x*row.self_of_nhds +
    (w x*pd i (pd i w) x-2*(pd i w x)^2)*recip.self_of_nhds

/-- Commuting two horizontal derivatives past one transverse derivative
holds as a germ and therefore can itself be differentiated. -/
theorem net_leaf_mixed_jet {w : V → ℝ} {p : V} (i j : Fin 3) (sm : ∀ᶠ x in 𝓝 p,ContDiffAt ℝ ∞ w x) :
    pd i (pd i (pd j w)) =ᶠ[𝓝 p] pd j (pd i (pd i w)) := by
  filter_upwards [sm.eventually_nhds] with x sx
  have inner : pd i (pd j w) =ᶠ[𝓝 x] pd j (pd i w) := sx.mono fun _ ht=>pd_commute ht i j
  exact (pd_congr inner i).trans (pd_commute (pd_smooth sx.self_of_nhds i) i j)

/-- A quadratic profile cannot satisfy the reciprocal identity with a
nonzero cubic coefficient and transverse readings of degree at most two. -/
theorem net_leaf_degree_contradiction (W G H : ℝ[X]) {c : ℝ} (nz : c≠0)
    (quad : W.natDegree=2) (dg : G.natDegree≤2) (dh : H.natDegree≤2)
    (law : ∀ᶠ t in 𝓝 (0:ℝ),2*(G.eval t)^2-W.eval t*H.eval t=c*(W.eval t)^3) : False := by
  have identity : C 2*G^2-W*H=C c*W^3 := by
    apply eq_of_infinite_eval_eq
    apply infinite_of_mem_nhds (0:ℝ)
    filter_upwards [law] with t ht
    simpa using ht
  have upper := natDegree_sub_le (C (2:ℝ)*G^2) (W*H)
  have g := natDegree_C_mul_le (2:ℝ) (G^2)
  have h := natDegree_mul_le (p:=W) (q:=H)
  rw [identity,natDegree_C_mul nz,natDegree_pow,quad] at upper
  rw [natDegree_pow] at g
  omega
end
end Ericksen.OneTwist
