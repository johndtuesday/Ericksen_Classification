import Ericksen.PhysicalTiltKilling
import Mathlib.Analysis.Calculus.Deriv.AffineMap

namespace Ericksen.Tilt
noncomputable section
open Set Filter Topology Local Compatibility Cartesian Frame

/-- Integrate the diagonal Killing equation along the segment. The derivative of
the field need only exist at each point. -/
theorem killing_chord {S : Set V} (conv : Convex ℝ S) (K : V → V)
    (reg : ∀ z ∈ S, DifferentiableAt ℝ K z ∧ rate (fderiv ℝ K z) 0)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    dot (K y - K x) (y-x) = 0 := by
  let line := AffineMap.lineMap (k := ℝ) x y
  let d := y-x
  let F := fun t : ℝ => dot (K (line t)) d
  have dF (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F 0 t := by
    have hz := reg (line t) (conv.mapsTo_lineMap hx hy ht)
    have h : HasDerivAt (fun s => K (line s)) (fderiv ℝ K (line t) d) t :=
      hz.1.hasFDerivAt.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
    have h' (i : Fin 3) := ((ContinuousLinearMap.proj (R := ℝ) i : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h).mul_const (d i)
    have hd := HasDerivAt.sum (u := Finset.univ) (fun i _ => h' i)
    have skew := hz.2 d d
    rw [show dot d (fderiv ℝ K (line t) d) = dot (fderiv ℝ K (line t) d) d from dotProduct_comm _ _] at skew
    have val : dot (fderiv ℝ K (line t) d) d = 0 := by linarith
    exact val ▸ (show HasDerivAt F (dot (fderiv ℝ K (line t) d) d) t from hd)
  have same := constant_of_has_deriv_right_zero (f := F)
    (fun t ht => (dF t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dF t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt)
    1 (show (1:ℝ) ∈ Icc 0 1 by simp)
  simpa [F,line,d,dot,sub_mul,Finset.sum_sub_distrib,sub_eq_zero] using same

/-- Differentiating the two-endpoint chord identity at its fixed endpoint
identifies the affine map with the actual derivative at the marked point. -/
theorem killing_affine_on_ball (K : V → V) {o : V} {r : ℝ} (hr : 0<r)
    (reg : ∀ z ∈ Metric.ball o r, DifferentiableAt ℝ K z ∧ rate (fderiv ℝ K z) 0)
    {y : V} (hy : y ∈ Metric.ball o r) :
    K y = K o + fderiv ℝ K o (y-o) := by
  have ho : o ∈ Metric.ball o r := Metric.mem_ball_self hr
  have dK := (reg o ho).1
  have chord : (fun x => dot (K y-K x) (y-x)) =ᶠ[𝓝 o] fun _ => 0 :=
    Filter.mem_of_superset (Metric.ball_mem_nhds o hr) fun _ hx => killing_chord (convex_ball o r) K reg hx hy
  funext i
  let u : V := basisVector i
  have prod := dot_derivative (fun _ => u) (fun x => K y-K x) (fun x => y-x)
    ((differentiableAt_const _).sub dK) ((differentiableAt_const _).sub differentiableAt_id)
  change fderiv ℝ (fun x => dot (K y-K x) (y-x)) o u = _ at prod
  rw [chord.fderiv_eq] at prod
  have skew := (reg o ho).2 u (y-o)
  have left : dir (fun _ => u) (fun x => K y-K x) o = -fderiv ℝ K o u := by
    change fderiv ℝ (fun x => K y-K x) o u=_
    rw [(dK.hasFDerivAt.const_sub (K y)).fderiv]; rfl
  have right : dir (fun _ => u) (fun x => y-x) o = -u := by
    change fderiv ℝ (fun x => y-x) o u=_
    rw [show fderiv ℝ (fun x : V => y-x) o = -ContinuousLinearMap.id ℝ V from ((hasFDerivAt_id o).const_sub y).fderiv]; rfl
  rw [left,right] at prod
  simp only [fderiv_const,ContinuousLinearMap.zero_apply] at prod
  change (0:ℝ) = dotProduct (-fderiv ℝ K o u) (y-o)+dotProduct (K y-K o) (-u) at prod
  rw [neg_dotProduct,dotProduct_neg] at prod
  change dotProduct (fderiv ℝ K o u) (y-o)+dotProduct u (fderiv ℝ K o (y-o))=_ at skew
  have eq : dotProduct (K y-K o) u=dotProduct u (fderiv ℝ K o (y-o)) := by linarith
  change K y i=K o i+fderiv ℝ K o (y-o) i
  have eq' : K y i-K o i=fderiv ℝ K o (y-o) i := by simpa only [u,basisVector,dotProduct,Pi.sub_apply,Pi.single_apply,ite_mul,mul_ite,zero_mul,mul_zero,one_mul,mul_one,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,if_true] using eq
  linarith

/-- A differentiable Euclidean Killing germ has a single affine skew generator. -/
theorem generator_of_differentiable_killing (K : V → V) (o : V)
    (reg : ∀ᶠ z in 𝓝 o, DifferentiableAt ℝ K z ∧ rate (fderiv ℝ K z) 0) :
    ∃ g : Generator 0, K =ᶠ[𝓝 o] g.field ∧ g.rotation = fderiv ℝ K o := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp reg
  let A := fderiv ℝ K o
  let g : Generator 0 := ⟨K o-A o,A,by simpa [rate] using reg.self_of_nhds.2⟩
  refine ⟨g,Filter.mem_of_superset (Metric.ball_mem_nhds o hr) (fun y hy => ?_),rfl⟩
  change K y = g.field y
  rw [killing_affine_on_ball K hr (fun _ h => hb h) hy]
  change K o + A (y-o) = (0:ℝ) • y + A y + (K o-A o)
  rw [map_sub,zero_smul,zero_add]; abel

/-- Commutation with the marked axial translation forces the spin vector of
the actual second generator to be parallel to that axis. -/
theorem axial_killing_generator (K : V → V) (o : V)
    (reg : ∀ᶠ z in 𝓝 o, DifferentiableAt ℝ K z ∧ rate (fderiv ℝ K z) 0)
    (comm : bracket axial K o=0) :
    ∃ g : Generator 0, K =ᶠ[𝓝 o] g.field ∧ g.rotation (basisVector 2)=0 ∧
      g.spin = (g.spin 2) • basisVector 2 := by
  obtain ⟨g,hg,hA⟩ := generator_of_differentiable_killing K o reg
  have ax : g.rotation (basisVector 2) = 0 := by
    change fderiv ℝ K o (basisVector 2)-fderiv ℝ (fun _ : V => (basisVector 2 : V)) o (K o)=0 at comm
    simpa [hA] using comm
  refine ⟨g,hg,ax,?_⟩
  rw [g.rotation_eq_cross] at ax
  have a := congrFun ax 0
  have b := congrFun ax 1
  funext i; fin_cases i <;> simp [crossProduct,basisVector] at a b ⊢ <;> simp_all

end
end Ericksen.Tilt
