import Ericksen.ShearProfileSigns
namespace Ericksen.OneTwist
open Filter Topology Set Ericksen.Local Ericksen.Plane
noncomputable section

/-- Constancy across a translated coordinate square gives a neighborhood
statement on the single physical leaf through its center. -/
theorem square_slice_germ {u : V → ℝ} {s : V} {r k : ℝ} (hr : 0<r)
    (sq : ∀ x∈Ioo (-r) r,∀ y∈Ioo (-r) r,u (leafRectangleMap s (x,y))=k) :
    ∀ᶠ t in 𝓝 s,t 0=s 0 → u t=u s := by
  have hz : 0∈Ioo (-r) r:=⟨neg_lt_zero.mpr hr,hr⟩
  have axis (i : Fin 3) : ∀ᶠ t in 𝓝 s,t i-s i∈Ioo (-r) r := by
    have ct : ContinuousAt (fun t : V=>t i-s i) s:=(continuousAt_apply (x:=s) (i:=i)).sub continuousAt_const
    exact ct (isOpen_Ioo.mem_nhds (by simpa only [sub_self] using hz))
  filter_upwards [axis 1,axis 2] with t hx hy
  intro h
  have eq : leafRectangleMap s (t 1-s 1,t 2-s 2)=t:=by
    ext i;fin_cases i <;> simp [leafRectangleMap,basisVector,h]
  have zero : leafRectangleMap s (0,0)=s:=by simp [leafRectangleMap]
  exact (eq ▸ sq _ hx _ hy).trans (zero ▸ sq 0 hz 0 hz).symm

/-- In the B/B case the two squared-ruler relations force the product
of the fourth powers of the lengths to be constant, even when the two
separate lengths vary from point to point. -/
theorem double_square_product {A B p q e h n l : ℝ} (pn : p≠0) (qn : q≠0)
    (fx : (p*A)^2=n*(e*q)^2) (gy : (q*B)^2=l*(h*p)^2) :
    A^2*B^2=n*l*e^2*h^2 := by
  have eq:=congrArg₂ (·*·) fx gy
  linear_combination (norm := (field_simp [pn,qn];ring)) eq/(p^2*q^2)

/-- The B/B profile pair forces the physical lapse to be constant on
the leaf through the center. The argument uses the Codazzi traces and
the actual volume relation log A + log B = −u. -/
theorem double_quadratic_constant_lapse {F J : Chart} {u v P Q : V → ℝ} {d₁ d₂ d₃ : ℝ} {U : Set V} {s : V} {r a₀ a₁ b₀ b₁ : ℝ}
    (square : PhysicalGaussSquare F J u v P Q d₁ d₂ d₃ U s r a₀ a₁ b₀ b₁)
    {n l : ℝ}
    (fx : ∀ x∈Ioo (-r) r,(xShearRoot s (crossWeight (fun t=> -u t-v t) P 2) x)^2=n*(signedShiftX s P Q x)^2)
    (gy : ∀ y∈Ioo (-r) r,(yShearRoot s (crossWeight v Q 1) y)^2=l*(signedShiftY s P Q (d₃-d₁) (d₃-d₂) y)^2) :
    ∀ᶠ t in 𝓝 s,t 0=s 0 → Real.exp (u t)=Real.exp (u s) := by
  let a:=fun t=> -u t-v t
  let μ:=fun x y=>leafRectangleMap s (x,y)
  let e:=shearOrientation (pd 2 P s)/2
  let h:=shearOrientation (pd 1 Q s)*(d₃-d₁)/(2*(d₃-d₂))
  have tr:=square_shear_traces square.radius (fun x hx y hy=>(square.onSquare x hx y hy).2.2.1)
  have flat : ∀ x∈Ioo (-r) r,∀ y∈Ioo (-r) r,Real.exp (-4*u (μ x y))=n*l*e^2*h^2 := by
    intro x hx y hy
    obtain ⟨tf,tg,tq,tp⟩:=tr x hx y hy
    have data:=square.onSquare x hx y hy
    have pn:=(signed_shear_root data.2.2.2.1).1.ne'
    have qn:=(signed_shear_root data.2.2.2.2.1).1.ne'
    have frow:=fx x hx
    have grow:=gy y hy
    dsimp only [xShearRoot,signedShiftX] at frow
    dsimp only [yShearRoot,signedShiftY] at grow
    rw [←tf,←tq,show shearRoot (crossWeight a P 2 (μ x y))=_ from (shear_root_ruler _ _).1] at frow
    rw [←tg,←tp,show shearRoot (crossWeight v Q 1 (μ x y))=_ from (shear_root_ruler _ _).1] at grow
    have prod:=double_square_product pn qn frow grow
    calc
      Real.exp (-4*u (μ x y))=Real.exp (2*a (μ x y))^2*Real.exp (2*v (μ x y))^2 := by
        simp only [pow_two,←Real.exp_add];congr 1;dsimp only [a];ring
      _=_:=prod
  apply (square_slice_germ (u:=fun t=>Real.exp (-4*u t)) square.radius flat).mono
  intro t same mark
  exact congrArg Real.exp (by have e:=Real.exp_injective (same mark);linarith)
end
end Ericksen.OneTwist
