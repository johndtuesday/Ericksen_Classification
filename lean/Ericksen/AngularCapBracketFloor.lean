import Ericksen.MarkedAngularObstruction

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix
open scoped unitInterval
local notation "𝕊" => {x : V // dot x x=1}
variable {E : Type*} [TopologicalSpace E]

/-- A local physical section of radius four times the angular distance of one label
reaches the pole and identifies the full lifted collar. -/
theorem angular_ball_fills_cap (p : E → 𝕊) (loc : IsLocalHomeomorph p) (sep : IsSeparatedMap p)
    (U : Mat) (ort : U.transpose*U=1) (S : C(shellStrip,E)) (track : ∀ z,p (S z)=angularSphereMap U ort z.val)
    {e : ℝ} (pole : e=0 ∨ e=Real.pi) (b : shellStrip) (P : 𝕊 → E)
    (ct : ContinuousOn P (ball (p (S b)) (4*|b.val.1-e|))) (seed : P (p (S b))=S b)
    (right : ∀ x∈ball (p (S b)) (4*|b.val.1-e|),p (P x)=x) : angularCapSection p U ort e S := by
  let s:=|b.val.1-e|
  have ps : 0<s:=abs_pos.mpr (sub_ne_zero.mpr (by rcases pole with rfl|rfl;exact b.property.1.1.ne';exact b.property.1.2.ne))
  let o:=angularSphereMap U ort (e,0)
  let A (z : shellStrip):=angularSphereMap U ort z.val
  have cA : Continuous A:=(angularSphereMap U ort).continuous.comp continuous_subtype_val
  have near (z : shellStrip) : dist (A z) o≤|z.val.1-e|:=by
    change dist (shellPoint 0 U 1 z.val.1 z.val.2) (shellPoint 0 U 1 e 0)≤_
    simpa using shell_pole_distance 0 U ort zero_lt_one pole z.val.1 z.val.2
  have back : dist o (p (S b))≤s:=by rw [track,dist_comm];exact near b
  have sub : ball o (2*s)⊆ball (p (S b)) (4*s):=by
    intro x hx;have h:=dist_triangle x o (p (S b));change dist x o<2*s at hx;change dist x _<4*s;linarith
  refine ⟨2*s,2*s,P,by positivity,by positivity,ct.mono sub,fun x hx=>right x (sub hx),?_⟩
  intro z hz
  have hb : |b.val.1-e|<2*s:=by change s<2*s;linarith
  have inside (w : shellStrip) (h : |w.val.1-e|<2*s) : A w∈ball o (2*s):=(near w).trans_lt h
  let path (t : I):=shellSegment b t z
  have c : Continuous path:=(shell_segment_continuous b).comp (continuous_id.prodMk continuous_const)
  have at0 : path 0=b:=by apply Subtype.ext;simp [path,shellSegment]
  have at1 : path 1=z:=by apply Subtype.ext;simp [path,shellSegment]
  have dom (t : I) :=sub (inside _ (shell_segment_in_cap b z t hb hz))
  have cont : Continuous (fun t=>P (A (path t))) :=ct.comp_continuous (cA.comp c) dom
  have eq:=sep.eq_of_comp_eq loc.isLocallyInjective (S.continuous.comp c) cont
    (funext fun t=>(track _).trans (right _ (dom t)).symm) 0 (by
      change S (path 0)=P (A (path 0));rw [at0,←show p (S b)=A b from track b,seed])
  have last:=congrFun eq 1
  change S (path 1)=P (A (path 1)) at last
  exact ⟨inside z hz,at1 ▸ last⟩

/-- A nonremovable cap forces inverse-distance bracket growth in both rulers for every
lifted longitude. The same positive lower constant depends only on the spectrum. -/
theorem blocked_angular_brackets {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∃ k>0,∀ (D Y : Generator 1) (U : Mat) (ort : U.transpose*U=1)
      (S : C(shellStrip,realizedSphereInverses d D Y)),(∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val) →
      ∀ e : ℝ,(e=0 ∨ e=Real.pi) → ¬angularCapSection (inverseSphereProjection d D Y) U ort e S →
      ∀ (z : shellStrip) (f : BasedFrame d),realizesSphereInverse D Y (S z).val f →
        k < |z.val.1-e| *‖brackets f.state‖ ∧ ∀ g : BasedFrame (fun i=>(d i)⁻¹),g.chart=reciprocalChart f.chart →
          k < |z.val.1-e| *‖brackets g.state‖ := by
  obtain ⟨v,pv,forward⟩:=scaled_physical_cap_sections pos inj
  obtain ⟨w,pw,reverse⟩:=reciprocal_sphere_cap pos inj
  refine ⟨min v w/4,by positivity,?_⟩
  intro D Y U ort S track e pole blocked z f rep
  obtain ⟨loc,sep⟩:=inverse_sphere_local_projection pos inj D Y
  let s:=|z.val.1-e|
  have ps : 0<s:=abs_pos.mpr (sub_ne_zero.mpr (by rcases pole with rfl|rfl;exact z.property.1.1.ne';exact z.property.1.2.ne))
  have floor (B R : ℝ) (pr : 0<R) (caps : ∀ a : ℝ,0<a → a*B≤1 →
      ∃ P : 𝕊 → realizedSphereInverses d D Y,ContinuousOn P (ball (S z).val.base (a*R)) ∧ P (S z).val.base=S z ∧
      ∀ x∈ball (S z).val.base (a*R),inverseSphereProjection d D Y (P x)=x) : R/4<s*B := by
    by_contra! small
    have budget : (4*s/R)*B≤1:=by rw [div_mul_eq_mul_div,div_le_one pr];linarith
    obtain ⟨P,ct,seed,right⟩:=caps (4*s/R) (by positivity) budget
    rw [div_mul_cancel₀ _ pr.ne'] at ct right
    exact blocked (angular_ball_fills_cap _ loc sep U ort S track pole z P ct seed right)
  exact ⟨lt_of_le_of_lt (by gcongr;exact min_le_left ..) (floor _ _ pv (forward D Y (S z) f rep)),
    fun g ch=>lt_of_le_of_lt (by gcongr;exact min_le_right ..) (floor _ _ pw (reverse D Y (S z) f rep g ch))⟩
end
end Ericksen.Plane.Dilation
