import Ericksen.MirrorTwists
import Ericksen.TwistEquilibrium
import Ericksen.MarkedCylinderGerm

namespace Ericksen.Plane
open Set Filter Topology Local Cartesian Matrix Phase
noncomputable section

/-- Differentiate the two rigid actions on a placement germ, keeping both
Cartesian frames in the resulting physical Jacobian identity. -/
theorem jac_of_motion_germ (c : Chart) (g h : Motion) {x : V} (hx : x∈c.source)
    (fix : g.act x=x) (law : placed c ∘ g.act =ᶠ[𝓝 x] h.act ∘ placed c) :
    ∀ᶠ t in 𝓝 x, jac (placed c) (g.act t)=h.Q*jac (placed c) t*g.Q.transpose := by
  have mapped : ∀ᶠ t in 𝓝 x,g.act t∈c.source :=
    (g.act_deriv x).continuousAt.eventually (c.openSource.mem_nhds (by rwa [fix]))
  filter_upwards [c.openSource.mem_nhds hx,mapped,law.eventuallyEq_nhds] with t ht hg germ
  have sm (p : V) (hp : p∈c.source) : DifferentiableAt ℝ (placed c) p :=
    (c.smooth.contDiffAt (c.openSource.mem_nhds hp)).differentiableAt (by simp)
  have eq : jac (placed c ∘ g.act) t = jac (h.act ∘ placed c) t := by
    ext i j; exact congrArg (fun L : V →L[ℝ] V => L (basisVector j) i) germ.fderiv_eq
  rw [jac_comp _ _ _ (sm _ hg) (g.act_deriv _).differentiableAt,
    jac_comp _ _ _ (h.act_deriv _).differentiableAt (sm _ ht),g.jac_act,h.jac_act] at eq
  rw [←eq,Matrix.mul_assoc,mul_eq_one_comm.mp g.orthogonal,mul_one]

/-- The material right Gram transforms under the material member of a paired symmetry. -/
theorem material_strain_of_motion_germ (c : Chart) (g h : Motion) {x : V} (hx : x∈c.source)
    (fix : g.act x=x) (law : placed c ∘ g.act =ᶠ[𝓝 x] h.act ∘ placed c) :
    ∀ᶠ z in 𝓝 x, Meridian.placementGram (placed c) (g.act z)=
      BlockStress.conjugate g.Q (Meridian.placementGram (placed c) z) := by
  filter_upwards [jac_of_motion_germ c g h hx fix law] with z grad
  simp only [Meridian.placementGram,grad,BlockStress.conjugate,transpose_mul,transpose_transpose,
    Matrix.mul_assoc,← Matrix.mul_assoc h.Q.transpose h.Q,h.orthogonal,one_mul]

/-- Paired Euclidean symmetries of the placement germ induce the target
symmetry of the physical left strain. The material motion fixes the mark. -/
theorem strain_of_motion_germ (c : Chart) (g h : Motion) {x : V} (hx : x∈c.source)
    (fix : g.act x=x) (law : placed c ∘ g.act =ᶠ[𝓝 x] h.act ∘ placed c) :
    ∀ᶠ y in 𝓝 (placed c x), spatialB c (h.act y)=BlockStress.conjugate h.Q (spatialB c y) := by
  have nh : map (placed c) (𝓝 x)=𝓝 (placed c x) := F3.place_map_nhds c hx
  rw [←nh,eventually_map]
  have mapped : ∀ᶠ t in 𝓝 x,g.act t∈c.source :=
    (g.act_deriv x).continuousAt.eventually (c.openSource.mem_nhds (by rwa [fix]))
  filter_upwards [c.openSource.mem_nhds hx,mapped,law,jac_of_motion_germ c g h hx fix law] with t ht hg pair grad
  have strain (p) (hp : p∈c.source) : spatialB c (placed c p)=jac (placed c) p*(jac (placed c) p).transpose := by
    unfold spatialB
    change (let J := gradient c.place (c.inverse (c.place ⟨p⟩)).coords; J*J.transpose)=_
    rw [c.leftInv _ hp]; rfl
  change spatialB c (h.act (placed c t))=_
  change placed c (g.act t)=h.act (placed c t) at pair
  rw [←pair,strain _ hg,strain _ ht,grad,BlockStress.gram_right _ _ g.orthogonal,BlockStress.gram_left]

/-- Reflection in a horizontal plane in the coordinate system of a fixed
Euclidean motion. The input height is in that coordinate system. -/
def heightFlip : Mat := diagonal (![1,1,-1] : V)

private theorem flip_unit : heightFlip.transpose*heightFlip=1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [heightFlip,mul_apply,Fin.sum_univ_three,Matrix.diagonal,one_apply]

def heightMirror (h : Motion) (z : ℝ) : Motion where
  Q := BlockStress.conjugate h.Q heightFlip
  orthogonal := by
    simp only [BlockStress.conjugate,transpose_mul,transpose_transpose,Matrix.mul_assoc,
      ← Matrix.mul_assoc h.Q.transpose h.Q,h.orthogonal,one_mul,
      ← Matrix.mul_assoc heightFlip.transpose heightFlip,flip_unit,mul_eq_one_comm.mp h.orthogonal]
  offset := h.act ![0,0,2*z] - (BlockStress.conjugate h.Q heightFlip).mulVec h.offset

theorem heightMirror_reverses (h : Motion) (z : ℝ) : (heightMirror h z).Q.det= -1 := by
  have d : heightFlip.det= -1 := by norm_num [heightFlip,det_diagonal,Fin.prod_univ_three,Matrix.cons_val_two]
  simp only [heightMirror,BlockStress.conjugate,det_mul,det_transpose,d]
  linarith only [BlockStress.det_square h.Q h.orthogonal]

theorem heightMirror_act (h : Motion) (z : ℝ) (p : V) :
    (heightMirror h z).act (h.act p)=h.act ![p 0,p 1,2*z-p 2] := by
  let D := BlockStress.conjugate h.Q heightFlip
  have comp : D*h.Q=h.Q*heightFlip := by
    simp only [D,BlockStress.conjugate,Matrix.mul_assoc,h.orthogonal,mul_one]
  have row : heightFlip.mulVec p+![0,0,2*z] = (![p 0,p 1,2*z-p 2] : V) := by
    funext i; fin_cases i <;> simp [heightFlip,mulVec,dotProduct,Fin.sum_univ_three,Matrix.diagonal]
    ring
  change D.mulVec (h.Q.mulVec p + h.offset)+(h.act ![0,0,2*z]-D.mulVec h.offset)=_
  rw [mulVec_add,mulVec_mulVec,comp,←mulVec_mulVec,←row]
  simp only [Motion.act,mulVec_add]; abel

/-- Reflection in the material plane through the marked height is carried
to reflection at the corresponding target height by the actual F5 germ. -/
theorem f5_paired_height_mirrors {c : Chart} (g h : Motion) {q : V} (hr : 0<q 0)
    (a m k b R₀ : ℝ) (agree : placed c ∘ (g.act ∘ F3.source) =ᶠ[𝓝 q] h.act ∘ F5.current a m k b R₀) :
    let G := heightMirror g (q 2)
    let H := heightMirror h (b*q 2)
    let x := g.act (F3.source q)
    G.act x=x ∧ H.act (placed c x)=placed c x ∧ placed c ∘ G.act =ᶠ[𝓝 x] H.act ∘ placed c := by
  let reflect := fun p : V => (![p 0,p 1,2*q 2-p 2] : V)
  have fix : reflect q=q := by
    funext i; fin_cases i <;> simp [reflect]
    ring
  have ct : Continuous reflect := by
    apply continuous_pi; intro i; fin_cases i <;> dsimp [reflect] <;> fun_prop
  have tend : Tendsto reflect (𝓝 q) (𝓝 q) := by simpa only [fix] using (ct.continuousAt (x:=q)).tendsto
  let G := heightMirror g (q 2)
  let H := heightMirror h (b*q 2)
  let X := g.act ∘ F3.source
  let Y := h.act ∘ F5.current a m k b R₀
  have mat (p) : G.act (X p)=X (reflect p) := heightMirror_act _ _ _
  have spa (p) : H.act (Y p)=Y (reflect p) := by
    rw [show H.act (Y p)=(heightMirror h (b*q 2)).act (h.act (F5.current a m k b R₀ p)) from rfl,heightMirror_act]
    apply congrArg h.act
    funext i; fin_cases i <;> simp [F5.current,F5.angle,cyl,reflect]
    ring
  have fac : placed c (X q)=Y q := agree.self_of_nhds
  change G.act (X q)=X q ∧ H.act (placed c (X q))=placed c (X q) ∧ _ =ᶠ[𝓝 (X q)] _
  refine ⟨(mat q).trans (congrArg X fix),by rw [fac,spa,fix],?_⟩
  have src : map X (𝓝 q)=𝓝 (X q) := by
    change map (g.act ∘ F3.source) (𝓝 q)=𝓝 (g.act (F3.source q))
    rw [←Filter.map_map,F3.source_map_nhds q hr,g.map_act]
  rw [←src]
  change ∀ᶠ p in 𝓝 q, placed c (G.act (X p))=H.act (placed c (X p))
  filter_upwards [agree,tend.eventually agree] with p e er
  change placed c (X p)=Y p at e
  exact (congrArg (placed c) (mat p)).trans (er.trans ((spa p).symm.trans (congrArg H.act e.symm)))
end
end Ericksen.Plane
