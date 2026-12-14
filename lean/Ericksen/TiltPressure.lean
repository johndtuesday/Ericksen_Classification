import Ericksen.TiltMetric
namespace Ericksen.Tilt
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Compatibility Cartesian
open scoped ContDiff

private theorem dot_diff (X Y : V → V) {x : V} (dx : DifferentiableAt ℝ X x) (dy : DifferentiableAt ℝ Y x) :
    DifferentiableAt ℝ (fun y => dot (X y) (Y y)) x := DifferentiableAt.sum fun i _ =>
  (differentiableAt_pi.mp dx i).mul (differentiableAt_pi.mp dy i)

def kinetic (W : V → V) (y : V) := dot (W y) (W y)/2

/-- Cartesian divergence of a gradient dyad is a gradient when the
Laplacian is constant. The symmetry used here is that of the actual Hessian. -/
theorem gradient_dyad_force (W : V → V) (φ : V → ℝ) (P : ℝ) {x : V}
    (reg : ContDiffAt ℝ 2 φ x) (dW : DifferentiableAt ℝ W x)
    (grad : ∀ᶠ z in 𝓝 x,∀ v : V, fderiv ℝ φ z v=dot (W z) v)
    (lap : vectorDiv W x=P) (v : V) :
    dot (divergence (tensor W W) x) v=fderiv ℝ (fun z => kinetic W z+P*φ z) x v := by
  let V₀ := fun _ : V => v
  let U₀ := fun _ : V => W x
  have e (w : V) : along (fun _ => w) φ =ᶠ[𝓝 x] (fun z => dot (W z) w) := grad.mono fun _ h => h w
  have com := commutes_on_scalar U₀ V₀ φ x reg (differentiableAt_const _) (differentiableAt_const _)
  rw [along_eq (e v),along_eq (e (W x))] at com
  have pair (X : V → V) (w : V) : along X (fun z => dot (W z) w) x=dot (dir X W x) w := by
    have eq := dot_derivative X W (fun _ => w) dW (differentiableAt_const _)
    simpa [dir,dot] using eq
  rw [pair,pair] at com; simp [U₀,V₀,bracket] at com
  have de : DifferentiableAt ℝ (kinetic W) x := by simpa only [kinetic,div_eq_mul_inv] using (dot_diff W W dW dW).mul_const (2:ℝ)⁻¹
  have df := reg.differentiableAt (by norm_num)
  have en := dot_derivative V₀ W W dW dW
  have eq : dot (W x) (dir V₀ W x)=dot (dir V₀ W x) (W x) := dotProduct_comm _ _
  rw [eq] at en
  rw [tensor_force W W dW dW,lap,fderiv_add de ((differentiableAt_const P).mul df),fderiv_const_mul df]
  change dotProduct (dir W W x+P • W x) v= fderiv ℝ (fun z => dot (W z) (W z)/2) x v+P*fderiv ℝ φ x v
  rw [add_dotProduct,smul_dotProduct,grad.self_of_nhds v]
  simp only [div_eq_mul_inv,fderiv_mul_const (dot_diff W W dW dW),ContinuousLinearMap.smul_apply,smul_eq_mul]
  change dot (dir U₀ W x) v+P*dot (W x) v=(2:ℝ)⁻¹*along V₀ (fun z => dot (W z) (W z)) x+P*dot (W x) v
  rw [en]; linarith

def reducedPressure (p φ : V → ℝ) (W : V → V) (P k : ℝ) (z : V) := p z-k*(kinetic W z+P*φ z)

theorem remove_gradient_dyad (H C : V → Mat) (p φ : V → ℝ) (W : V → V) (P k : ℝ) (o : V)
    (bal : pressureBalances C p o) (shape : C =ᶠ[𝓝 o] fun z => H z+k • tensor W W z)
    (reg : ∀ᶠ z in 𝓝 o, ContDiffAt ℝ 2 φ z ∧ DifferentiableAt ℝ W z ∧
      (∀ i j,DifferentiableAt ℝ (fun y => H y i j) z))
    (grad : ∀ᶠ z in 𝓝 o,∀ v : V,fderiv ℝ φ z v=dot (W z) v)
    (lap : ∀ᶠ z in 𝓝 o,vectorDiv W z=P) : pressureBalances H (reducedPressure p φ W P k) o := by
  filter_upwards [bal,eventually_eventually_nhds.mpr shape,reg,eventually_eventually_nhds.mpr grad,lap] with x bp eq r g l
  have df := r.1.differentiableAt (by norm_num)
  have dw := r.2.1
  have dk : DifferentiableAt ℝ (fun z => kinetic W z+P*φ z) x :=
    by simpa only [kinetic,div_eq_mul_inv] using ((dot_diff W W dw dw).mul_const (2:ℝ)⁻¹).add ((differentiableAt_const P).mul df)
  have de := (differentiableAt_const k).mul dk
  refine ⟨bp.1.sub de,?_⟩
  intro i
  have hforce : divergence C x i=divergence H x i+k*divergence (tensor W W) x i := by
    change (∑ j,partialD j (fun z => C z i j) x)=_
    change _=(∑ j,partialD j (fun z => H z i j) x)+k*∑ j,partialD j (fun z => tensor W W z i j) x
    rw [Finset.mul_sum,← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _
    have ee : (fun z => C z i j) =ᶠ[𝓝 x] fun z => H z i j+k*tensor W W z i j :=
      eq.mono fun z e => congrFun (congrFun e i) j
    have dt : DifferentiableAt ℝ (fun z => tensor W W z i j) x := (differentiableAt_pi.mp dw i).mul (differentiableAt_pi.mp dw j)
    simp only [partialD,ee.fderiv_eq,fderiv_add (r.2.2 i j) ((differentiableAt_const k).mul dt),fderiv_const_mul dt,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  have force := gradient_dyad_force W φ P r.1 dw g l (basisVector i)
  simp [dot,basisVector] at force
  unfold reducedPressure
  rw [fderiv_sub bp.1 de,fderiv_const_mul dk,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,← bp.2 i,← force,hforce]; ring

end
end Ericksen.Tilt
