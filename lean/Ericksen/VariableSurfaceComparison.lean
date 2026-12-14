import Ericksen.PairedLeafRigidity

namespace Ericksen.Variable
open Set Filter Topology
noncomputable section

/-- The uneliminated Gauss and Codazzi measurements of both B.10 shape
matrices on one level. The second tangent frame uses the rescaled coordinates
u ξ and η/√u. Every derivative is taken along the fixed level. -/
def twoLeafMeasurements (U T : Set ℝ) (u q : ℝ) (g a b h : ℝ→ℝ→ℝ) : Prop :=
  let root:=Real.sqrt u
  let m:=fun s t=>b s t/u+(u^3-1)/(2*u)*a s t
  let n:=fun s t=>root*(h s t+g s t/(2*u))
  let p:=fun s t=>root*g s t*(q-u⁻¹)
  ∀ s∈U,∀ t∈T,
    let G:=g s t;let τ:=b s t;let ℓ:=h s t
    0<G ∧ (∀ f∈[g,a,b,h,leafXi g],DifferentiableAt ℝ (fun v=>f v t) s) ∧
    (∀ f∈[g,a,b],DifferentiableAt ℝ (f s) t) ∧ leafXi a s t=0 ∧
    G*leafXi b s t+2*leafXi g s t*τ=q*leafEta g s t ∧
    G*leafXi h s t=leafEta b s t+leafXi g s t*(q*G-ℓ) ∧
    G*leafXi m s t+2*leafXi g s t*m s t=(u^2*q-u)*leafEta g s t ∧
    G*leafXi n s t=u*root*leafEta m s t+leafXi g s t*(p s t-n s t) ∧
    (q*G*ℓ-τ^2)*G= -leafXi (leafXi g) s t ∧
    (p s t*n s t-(m s t)^2)*(u^2*G)= -leafXi (leafXi g) s t

/-- Subtracting the original two pairs of surface measurements gives the
paired Gauss and Codazzi equations on every point of the rectangle. -/
theorem compare_leaf_measurements {U T : Set ℝ} {u q : ℝ} (pu : 0<u)
    {g a b h : ℝ→ℝ→ℝ} (measure : twoLeafMeasurements U T u q g a b h) :
    pairedLeafEquations U T u q g a b h := by
  intro s hs t ht
  obtain ⟨pg,dx,dy,ax,c₁,c₂,r₁,r₂,g₁,g₂⟩:=measure s hs t ht
  dsimp only at r₁ r₂ g₂ ⊢
  have mx : leafXi (fun s t=>b s t/u+(u^3-1)/(2*u)*a s t) s t=leafXi b s t/u:=by
    unfold leafXi
    rw [deriv_add ((dx b (by simp)).div_const _) ((dx a (by simp)).const_mul _),deriv_div_const,deriv_const_mul _ (dx a (by simp)),show deriv (fun v=>a v t) s=0 from ax];ring
  have my : leafEta (fun s t=>b s t/u+(u^3-1)/(2*u)*a s t) s t=leafEta b s t/u+(u^3-1)/(2*u)*leafEta a s t:=by
    unfold leafEta
    rw [deriv_add ((dy b (by simp)).div_const _) ((dy a (by simp)).const_mul _),deriv_div_const,deriv_const_mul _ (dy a (by simp))]
  have nx : leafXi (fun s t=>Real.sqrt u*(h s t+g s t/(2*u))) s t=Real.sqrt u*(leafXi h s t+leafXi g s t/(2*u)):=by
    unfold leafXi
    rw [deriv_const_mul _ ((dx h (by simp)).add ((dx g (by simp)).div_const _)),deriv_add (dx h (by simp)) ((dx g (by simp)).div_const _),deriv_div_const]
  rw [mx] at r₁;rw [nx,my] at r₂
  refine ⟨pg,dx,dy,ax,?_,?_,c₁,c₂,g₁,?_⟩
  · linear_combination (norm := field_simp [pu.ne'] <;> ring) c₁-u*r₁
  · apply mul_left_cancel₀ (Real.sqrt_pos.mpr pu).ne'
    linear_combination (norm := field_simp [pu.ne'] <;> ring) u/2*r₂-u/2*Real.sqrt u*c₂
  · apply mul_right_cancel₀ pg.ne'
    have root:=Real.sq_sqrt pu.le
    linear_combination (norm := field_simp [pu.ne'] <;> ring_nf <;> simp only [root] <;> ring) g₂-g₁

/-- B.11–B.15 in one implication from both original surface systems.
The marked shape has rank one and is constant over the level rectangle. -/
theorem measured_leaf_rank_one {U T : Set ℝ} (ou : IsOpen U) (cu : IsPreconnected U)
    (ot : IsOpen T) (ct : IsPreconnected T) {u q : ℝ} (pu : 0<u) (one : u^3-1≠0)
    {g a b h : ℝ→ℝ→ℝ} (measure : twoLeafMeasurements U T u q g a b h) {s t : ℝ} (hs : s∈U) (ht : t∈T) :
    q*g s t*h s t=b s t^2 ∧ (q*g s t≠0 ∨ h s t<0) ∧
    ∀ v∈U,∀ w∈T,g v w=g s t ∧ a v w=a s t ∧ b v w=b s t ∧ h v w=h s t := by
  have eq:=compare_leaf_measurements pu measure
  obtain ⟨vol,active,horiz⟩:=paired_leaf_shape ou cu ot ct pu one eq hs ht
  refine ⟨vol,active,fun v hv w hw=>?_⟩
  obtain ⟨gg,aa⟩:=paired_leaf_constant ou cu ot ct pu one eq hv hs hw ht
  exact ⟨gg,aa,horiz v hv w hw⟩

end
end Ericksen.Variable
