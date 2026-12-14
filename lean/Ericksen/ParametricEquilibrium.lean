import Ericksen.BlockStress
import Ericksen.LocalExtension
import Ericksen.ListedAffine

namespace Ericksen.Local
noncomputable section
open Set Filter Topology Matrix Cartesian

/-- Recover the physical Cartesian gradient from an invertible source development
and a factorization of the derivative of the current development. -/
theorem gradient_of_developments (c : Chart) (g h : Motion) (X Y : V → V) (q : V)
    (J : Mat) (hx : g.act (X q) ∈ c.source) (dx : DifferentiableAt ℝ X q)
    (dy : DifferentiableAt ℝ Y q) (unit : IsUnit (jac X q)) (chain : J * jac X q = jac Y q)
    (agree : (fun t => (c.place ⟨g.act (X t)⟩).coords) =ᶠ[𝓝 q] h.act ∘ Y) :
    gradient c.place (g.act (X q)) = h.Q * J * g.Q.transpose := by
  let f := fun x : V => (c.place ⟨x⟩).coords
  have df := ((c.smooth _ hx).contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
  have dg := (g.act_deriv (X q)).differentiableAt
  have eq : jac (f ∘ (g.act ∘ X)) q = jac (h.act ∘ Y) q := by
    ext i j
    exact congrArg (fun L : V →L[ℝ] V => L (basisVector j) i) agree.fderiv_eq
  rw [jac_comp f _ q df (dg.comp q dx), jac_comp g.act X q dg dx,
    jac_comp h.act Y q (h.act_deriv _).differentiableAt dy, g.jac_act, h.jac_act, ← chain,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc] at eq
  have e := unit.mul_left_inj.mp eq
  change jac f _ = _
  rw [← e, Matrix.mul_assoc, mul_eq_one_comm.mpr g.orthogonal, mul_one]
  rfl

/-- Transfer regular-chart sufficiency to the original listing, even when the
base point is only in the closure of the regular image. -/
theorem incompressible_of_listed_regular (f : Family)
    (src : ∀ q, f.regular q → map f.source (𝓝 q) = 𝓝 (f.source q))
    (regular : ∀ (c : Chart) (g h : Motion) (q : V), c.base.coords = g.act (f.source q) →
      f.regular q → (fun t => (c.place ⟨g.act (f.source t)⟩).coords) =ᶠ[𝓝 q] h.act ∘ f.current →
      incompressible c) (c : Chart) (w : listedFamily c f) : incompressible c := by
  obtain ⟨g,h,N,T,hN,hbase,hsource,_,hT,_,hreg,_,hsub,hdense,agree⟩ := w
  apply incompressible_of_denseRegularEquilibrium
  refine ⟨N,(g.act ∘ f.source) '' T,hN,hbase,hsource,?_,hsub,hdense,?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨q,hq,rfl⟩
    change (g.act ∘ f.source) '' T ∈ 𝓝 (g.act (f.source q))
    rw [← g.map_act, ← src q (hreg q hq), Filter.map_map]
    exact image_mem_map (hT.mem_nhds hq)
  · rintro x ⟨q,hq,rfl⟩ hsrc
    apply regular (c.rebase _ hsrc) g h q rfl (hreg q hq)
    exact Filter.mem_of_superset (hT.mem_nhds hq) (fun t ht => agree t ht)

namespace BlockStress
/-- The local pressure and row derivatives required to move a model tensor
through a fixed orthogonal current frame. -/
def HasPressure (T : V → Mat) (x : V) : Prop :=
  (∀ᶠ y in 𝓝 x, ∀ a, DifferentiableAt ℝ (fun t => T t a) y) ∧
  ∃ p : V → ℝ, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ p y ∧
    ∀ i, divergence T y i = fderiv ℝ p y (basisVector i)

/-- A parameter-dependent orthogonal frame expresses the actual strain in block
form. Representing each induced stress by a Cartesian model with local pressure
gives equilibrium in the original chart and its two fixed rigid frames. -/
theorem framed_equilibrium (c : Chart) (g h : Motion) (X Y : V → V)
    (q : V) (base : c.base.coords = g.act (X q))
    (agree : (fun t => (c.place ⟨g.act (X t)⟩).coords) =ᶠ[𝓝 q] h.act ∘ Y)
    (srcMap : map X (𝓝 q) = 𝓝 (X q))
    (J : V → Mat) (U : V → Mat) (u : V → ℝ) (B : ℝ → Block)
    (geom : ∀ᶠ t in 𝓝 q, DifferentiableAt ℝ X t ∧ DifferentiableAt ℝ Y t ∧
      IsUnit (jac X t) ∧ J t * jac X t = jac Y t ∧ (J t).det = 1 ∧
      (U t).transpose * U t = 1 ∧
      J t * (J t).transpose = conjugate (U t) (B (u (Y t))).mat)
    (uc : ContinuousAt u (Y q)) (smooth : ∀ᶠ s in 𝓝 (u (Y q)), SmoothBlockAt B s)
    (model : (ℝ → Block) → V → Mat)
    (rep : ∀ W : Pair → ℝ, let v := fun s => (B s).stress W
      ∀ᶠ t in 𝓝 q, conjugate (U t) (v (u (Y t))).mat = model v (Y t))
    (pressure : ∀ W : Pair → ℝ, let v := fun s => (B s).stress W
      (∀ᶠ s in 𝓝 (u (Y q)), SmoothBlockAt v s) → HasPressure (model v) (Y q)) :
    incompressible c := by
  let f := fun x : V => (c.place ⟨x⟩).coords
  let y₀ := (c.place c.base).coords
  have bx : g.act (X q) ∈ c.source := base ▸ c.hasBase
  have ybase : h.act (Y q) = y₀ := agree.eq_of_nhds.symm.trans (congrArg f base.symm)
  have xbase : h.undo y₀ = Y q := by rw [← ybase, h.undo_act]
  have src : map (g.act ∘ X) (𝓝 q) = 𝓝 (g.act (X q)) := by
    rw [← Filter.map_map, srcMap, g.map_act]
  have tgt : map (h.act ∘ Y) (𝓝 q) = 𝓝 y₀ := calc
    _ = map (f ∘ (g.act ∘ X)) (𝓝 q) := map_congr agree.symm
    _ = map f (map (g.act ∘ X) (𝓝 q)) := map_map.symm
    _ = _ := by rw [src, F3.place_map_nhds _ bx, ← base]
  have hs : ∀ᶠ t in 𝓝 q, g.act (X t) ∈ c.source :=
    eventually_map.mp (show ∀ᶠ x in map (g.act ∘ X) (𝓝 q), x ∈ c.source by
      rw [src]; exact c.openSource.mem_nhds bx)
  have physical : ∀ᶠ t in 𝓝 q, jacobian c ⟨g.act (X t)⟩ = h.Q.det*g.Q.det ∧
      spatialB c (h.act (Y t)) = conjugate h.Q (conjugate (U t) (B (u (Y t))).mat) := by
    filter_upwards [geom,hs,eventually_eventually_nhds.mpr agree] with t ht hx ha
    obtain ⟨dx,dy,unit,chain,det,_,gram⟩ := ht
    have grad := gradient_of_developments c g h X Y t (J t) hx dx dy unit chain ha
    have im : c.place ⟨g.act (X t)⟩ = ⟨h.act (Y t)⟩ := congrArg Current.mk (Filter.EventuallyEq.eq_of_nhds ha)
    constructor
    · simp only [jacobian,grad,det_mul,det,det_transpose,mul_one]
    · unfold spatialB
      rw [← im,c.leftInv _ hx,grad,gram_right _ _ g.orthogonal,gram_left,gram]
  have sign : h.Q.det*g.Q.det = 1 := by
    have pos : 0 < h.Q.det*g.Q.det := (mem_of_mem_nhds physical).1 ▸ c.oriented _ bx
    have sq : (h.Q.det*g.Q.det)^2 = 1 := calc
      _ = (h.Q.det*h.Q.det)*(g.Q.det*g.Q.det) := by ring
      _ = 1 := by rw [det_square _ h.orthogonal,det_square _ g.orthogonal,one_mul]
    nlinarith
  constructor
  · apply near_of_eventually c.openSource c.hasBase
    rw [base,← src,eventually_map]
    exact physical.mono fun _ ht => ht.1.trans sign
  intro Ω W hΩ hmem hW
  have trace : ∀ᶠ y in 𝓝 y₀, tracePair (spatialB c y) = (B (u (h.undo y))).pair := by
    rw [← tgt,eventually_map]
    filter_upwards [physical,geom] with t ht hg
    simp only [Function.comp_apply,ht.2,pair_conj _ _ h.orthogonal,pair_conj _ _ hg.2.2.2.2.2.1,pair_mat,h.undo_act]
  have dom : (B (u (Y q))).pair ∈ Ω := by
    change tracePair (spatialB c y₀) ∈ Ω at hmem
    rwa [mem_of_mem_nhds trace,xbase] at hmem
  have here : SmoothBlockAt B (u (Y q)) := mem_of_mem_nhds (s := {s | SmoothBlockAt B s}) smooth
  have domNear := (pair_diff here).continuousAt (hΩ.mem_nhds dom)
  let v := fun s => (B s).stress W
  have ds : ∀ᶠ s in 𝓝 (u (Y q)), SmoothBlockAt v s := by
    filter_upwards [domNear,smooth] with s hs hd
    exact stress_diff hd (hW.contDiffAt (hΩ.mem_nhds hs))
  have tensor : elastic c W =ᶠ[𝓝 y₀] h.pushStress (model v) := by
    change ∀ᶠ y in 𝓝 y₀, _
    rw [← tgt,eventually_map]
    filter_upwards [physical,geom,rep W] with t ht hg hm
    simp only [Function.comp_apply,Motion.pushStress,h.undo_act,stress_conj c W h hg.2.2.2.2.2.1 ht.2]
    exact congrArg (conjugate h.Q) hm
  obtain ⟨rows,p,hp⟩ := pressure W ds
  have moved := pressure_pushStress h (model v) (elastic c W) (Y q) (ybase.symm ▸ tensor) rows p hp
  rw [ybase] at moved
  have tend : Tendsto (u ∘ h.undo) (𝓝 y₀) (𝓝 (u (Y q))) :=
    uc.tendsto.comp ((xbase ▸ (h.undo_deriv y₀).continuousAt.tendsto) : Tendsto h.undo _ _)
  refine ⟨p ∘ h.undo,near_of_eventually c.openTarget (c.mapsTo _ c.hasBase) ?_⟩
  filter_upwards [moved,trace,tend domNear] with y hy he hd
  exact ⟨he.symm ▸ hd,hy⟩

/-- Reduce a regular parametric development with orthonormal block strain to
a Cartesian pressure calculation for its smooth one-variable stress profiles. -/
theorem development_equilibrium (c : Chart) (g h : Motion) (X Y : V → V)
    (q : V) (base : c.base.coords = g.act (X q))
    (agree : (fun t => (c.place ⟨g.act (X t)⟩).coords) =ᶠ[𝓝 q] h.act ∘ Y)
    (srcMap : map X (𝓝 q) = 𝓝 (X q))
    (J : V → Mat) (θ : V → ℝ) (u : V → ℝ) (B : ℝ → Block)
    (geom : ∀ᶠ t in 𝓝 q, DifferentiableAt ℝ X t ∧ DifferentiableAt ℝ Y t ∧
      IsUnit (jac X t) ∧ J t * jac X t = jac Y t ∧ (J t).det = 1 ∧
      J t * (J t).transpose = rotated (θ t) (B (u (Y t))).mat)
    (uc : ContinuousAt u (Y q)) (smooth : ∀ᶠ s in 𝓝 (u (Y q)), SmoothBlockAt B s)
    (model : (ℝ → Block) → V → Mat)
    (rep : ∀ v, ∀ᶠ t in 𝓝 q, rotated (θ t) (v (u (Y t))).mat = model v (Y t))
    (pressure : ∀ v, (∀ᶠ s in 𝓝 (u (Y q)), SmoothBlockAt v s) → HasPressure (model v) (Y q)) :
    incompressible c := by
  apply framed_equilibrium c g h X Y q base agree srcMap J (fun t => F3.rotation (θ t)) u B
    (model := model)
  · filter_upwards [geom] with t ht
    exact ⟨ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.1,ht.2.2.2.2.1,F3.rotation_transpose_mul _,ht.2.2.2.2.2⟩
  · exact uc
  · exact smooth
  · exact fun W => rep (fun s => (B s).stress W)
  · exact fun W => pressure (fun s => (B s).stress W)

end BlockStress
end
end Ericksen.Local
