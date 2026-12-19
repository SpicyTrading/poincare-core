/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Algebra.Module.ULift
import PoincareCore.Part449
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qd" => EuclideanSpace
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => MeasurableSpace
local notation:max "Qg" => IsManifold
local notation:max "Qh" => IsCompact
local notation:max "Qi" => BorelSpace
local notation:max "Qj" => ConnectedSpace
local notation:max "Qk" => NormedAddCommGroup
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
open Proofs.lT
variable {n m : ℕ} {M : Type*} [Qa M] [CompactSpace M] [T2Space M]
  [Qe (Qd ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
theorem ugP
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (time : ℝ)
    (agM : ℝ → P.charts.Point)
    (aTx : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 agM)
    (hp1 : Function.Periodic agM c9)
    (bku : aKM P agM time) (q1 : Q.circle.Point)
    {e : Q.charts.Point → E}
    (he : ContMDiff (𝓡 ((n + 1) + 1)) (𝓡 m) ∞ e) (hei : IsClosedEmbedding e)
    (yA : q6.aKE (n := (n + 1) + 1) e)
    {axK : E →L[ℝ] aW}
    (bb9 : ∀ q, axK (e q) = aSK q.1.2)
    {c0 : ℝ → Q.charts.Point} {H0 H1 : ℝ ≃o ℝ} {degree : ℝ}
    (A : ah9 (n := (n + 1) + 1) e axK
      c0 (anB Q q1 ∘ agM) H0 H1 (c9 / circumference) degree)
    (hA : ContinuousOn A.annulus.map S) (hc0 : Continuous (e ∘ c0))
    (hp0 : Function.Periodic c0 c9)
    (hH0 : ∀ y, H0 (y + c9) = H0 y + degree)
    (hH1 : ∀ y, H1 (y + c9) = H1 y + degree)
    (hquot : ∀ y, P.circle.quotient (H1 y) = (agM y).2)
    (hdegree : lO ((c9 / circumference) * degree) = lO 0)
    (g : RiemannianMetric ((n + 1) + 1) Q.charts.Point) (LC : aO g)
    (B : Q.charts.Point → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : Continuous B) {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound)
    (hsymm : ∀ q v w, B q v w = B q w v) (hpos : ∀ q v, 0 ≤ B q v v)
    {C : ℝ} (hC : 0 ≤ C)
    (atg : ∀ (q : Q.charts.Point) (v : E),
      v ∈ range (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q) → ‖v‖ ^ 2 ≤ C * B q v v)
    (hdiag : ∀ (q : Q.charts.Point) (v : TangentSpace (𝓡 ((n + 1) + 1)) q),
      B q (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v)
        (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v) = g.inner q v v)
    {modulus : ℝ} (hmod : 0 < modulus)
    (ai4 : ∀ s : ℝ, 0 < s →
      ∀ W : ah9 (n := (n + 1) + 1) e axK
          c0 (anB Q q1 ∘ agM) H0 H1 (c9 / circumference) degree,
        A.annulus.anI B modulus ≤ W.annulus.anI B s)
    {x0 : ℝ} (hx0 : x0 ∈ Ioo (0 : ℝ) c9) :
    let dQ := aOu (g8 x0 0)
      (Real.sqrt modulus) (Real.sqrt_pos.mpr hmod).ne'
    let Psi := a4b ∘ dQ
    ∃ r : ℝ, 0 < r ∧ ∃ U : aW → Q.charts.Point,
      ContMDiffOn (𝓡 2) (𝓡 ((n + 1) + 1)) 1 U
        (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}) ∧
      EqOn U (A.annulus.map ∘ Psi) (ball (0 : aW) r ∩ {z | 0 < z 1}) ∧
      ∀ z ∈ closedBall (0 : aW) r, z 1 = 0 →
        U z = anB Q q1
          (agM (A.aBB (x0 + Real.sqrt modulus * z 0))) := by
  obtain ⟨W, hmap, agN, -, -, dPQ⟩ :=
    A.ug1 hH0 hH1 B modulus ai4
  have hW : ContinuousOn W.annulus.map S := by
    rw [hmap]
    apply hA.comp a4b.continuous.continuousOn
    intro p hp
    change p ∈ a4b ⁻¹' S
    rwa [k7N]
  obtain ⟨r, hr, U, hU, heq, htrace⟩ :=
    ovu P Q time agM aTx
      hp1 bku q1 he hei yA bb9 W hW hc0 hp0 hH1 hH0 hquot hdegree
      g LC B hB hb hsymm hpos hC atg hdiag hmod dPQ hx0
  refine ⟨r, hr, U, hU, ?_, ?_⟩
  · simpa only [hmap, Function.comp_assoc] using heq
  · simpa only [agN] using htrace
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem ju7 :
    bqA =ᵐ[volume] pJ := by
  have hsub : bqA ⊆ pJ := by
    intro p hp
    exact ⟨hp.2.1, hp.2.2.le, hp.1.1.le, hp.1.2.le⟩
  have hinterior : ay3 ⊆ bqA := by
    intro p hp
    simp only [ay3, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      Set.mem_Ioo] at hp
    exact ⟨hp 1 trivial, (hp 0 trivial).1.le, (hp 0 trivial).2⟩
  filter_upwards [cfM] with p hp
  exact propext ⟨fun h => hsub h, fun h => hinterior (hp.mp h)⟩
variable {n : ℕ} {M : Type*} [Qa M] [T2Space M]
  [Qe (Qd ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
omit [Qa M] [T2Space M] in
theorem ull (f : Plane → M) (r : ℝ) :
    Function.Periodic (fun x => f (afM (r, x / c9))) c9 := by
  have hp : c9 ≠ 0 := by unfold c9; positivity
  intro x
  have hx : (x + c9) / c9 = x / c9 + 1 := by
    rw [add_div, div_self hp]
  change f (afM (r, (x + c9) / c9)) = _
  rw [hx]
  simpa only [Prod.mk_add_mk, add_zero] using
    congrArg f (d6s (r, x / c9))
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology
namespace PoincareMT
structure dam
    {J : Type*} {alpha beta : J → ℝ → d6} {A B : J → ℝ}
    {U : Set d6} (C : cHK alpha beta A B U)
    (corner : Bool → J) (sigma : ℝ → d6) (T : ℝ) where
  reversed : Bool
  chain : bWG (fun t => sigma (if reversed then T - t else t))
    (C.radius (corner (if reversed then true else false)))
    (T - C.radius (corner (if reversed then false else true))) U
  dAG : ∀ i, (C.carrier (corner false) ∪ C.carrier (corner true)) ∩
      (chain.rE i).carrier =
    (if chain.cut i.castSucc = C.radius (corner (if reversed then true else false))
      then (chain.rE i).akV else ∅) ∪
      (if chain.cut i.succ = T - C.radius (corner (if reversed then false else true))
        then (chain.rE i).ajW else ∅)
  covered : ∀ p ∈ Icc (0 : ℝ) T,
    ∃ W : Set d6, IsOpen W ∧ sigma p ∈ W ∧
      W ∩ closure U ⊆ (C.carrier (corner false) ∪ C.carrier (corner true)) ∪
        ⋃ i, (chain.rE i).carrier
namespace dam
variable {J : Type*} {alpha beta : J → ℝ → d6} {A B : J → ℝ}
  {U : Set d6} {C : cHK alpha beta A B U}
  {corner : Bool → J} {sigma : ℝ → d6} {T : ℝ}
  (D : dam C corner sigma T)
abbrev bands : Set d6 := ⋃ i, (D.chain.rE i).carrier
theorem h9l : IsClosed D.bands :=
  isClosed_iUnion_of_finite (fun i => (D.chain.rE i).aoL)
theorem lcI : D.bands ⊆ closure U := iUnion_subset D.chain.occupied
end dam
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set InnerProductGeometry
open scoped ComplexConjugate
namespace PoincareMT
theorem uD6
    {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hangle : angle x y ∈ Ioo (0 : ℝ) Real.pi) :
    ∃ E : ℂ ≃ₗᵢ[ℝ] ℂ, E x = (‖x‖ : ℂ) ∧
      E y = (‖y‖ : ℂ) * (Complex.cos (angle x y : ℂ) +
        Complex.sin (angle x y : ℂ) * Complex.I) := by
  let R := rotation (Circle.exp (-Complex.arg x))
  have hRx : R x = (‖x‖ : ℂ) := by
    dsimp only [R]
    rw [rotation_apply, Circle.coe_exp, Complex.ofReal_neg, neg_mul]
    calc
      Complex.exp (-((Complex.arg x : ℂ) * Complex.I)) * x =
          Complex.exp (-((Complex.arg x : ℂ) * Complex.I)) *
            ((‖x‖ : ℂ) * Complex.exp ((Complex.arg x : ℂ) * Complex.I)) :=
        congrArg (fun z => Complex.exp (-((Complex.arg x : ℂ) * Complex.I)) * z)
          (Complex.norm_mul_exp_arg_mul_I x).symm
      _ = (‖x‖ : ℂ) * (Complex.exp (-((Complex.arg x : ℂ) * Complex.I)) *
          Complex.exp ((Complex.arg x : ℂ) * Complex.I)) := by ring
      _ = (‖x‖ : ℂ) := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hRy : R y ≠ 0 := by
    intro h
    apply hy
    apply R.injective
    simpa only [map_zero] using h
  have harg : angle x y = |Complex.arg (R y)| := by
    calc
      angle x y = angle (R x) (R y) := (R.toLinearIsometry.angle_map x y).symm
      _ = angle (1 : ℂ) (R y) := by
        rw [hRx]
        simpa only [Complex.real_smul, mul_one] using
          angle_smul_left_of_pos (1 : ℂ) (R y) (norm_pos_iff.mpr hx)
      _ = |Complex.arg (R y)| := Complex.angle_one_left hRy
  by_cases hnonneg : 0 ≤ Complex.arg (R y)
  · refine ⟨R, hRx, ?_⟩
    rw [harg, abs_of_nonneg hnonneg]
    simpa only [R.norm_map] using (Complex.norm_mul_cos_add_sin_mul_I (R y)).symm
  · let E := R.trans Complex.conjLIE
    have hEx : E x = (‖x‖ : ℂ) := by
      change conj (R x) = (‖x‖ : ℂ)
      rw [hRx, Complex.conj_ofReal]
    have uD7 : Complex.arg (R y) ≠ Real.pi := by
      intro h
      rw [h, abs_of_pos Real.pi_pos] at harg
      exact hangle.2.ne harg
    have uD8 : Complex.arg (E y) = angle x y := by
      change Complex.arg (conj (R y)) = angle x y
      rw [Complex.arg_conj, if_neg uD7, harg, abs_of_neg (lt_of_not_ge hnonneg)]
    refine ⟨E, hEx, ?_⟩
    simpa only [E.norm_map, uD8] using (Complex.norm_mul_cos_add_sin_mul_I (E y)).symm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology
open PoincareMT.Topology.Surface
namespace PoincareMT
abbrev ffh
    {gamma : Bool → ℝ → d6} {T r b : Bool → ℝ}
    {U : Set d6}
    (E : ∀ e : Bool, bWG (gamma e)
      (if e then b e else r e) (if e then T e - r e else b e) U)
    (P : daz gamma T b U) : Set d6 :=
  ⋃ e, (⋃ i, ((E e).rE i).carrier) ∪ (P.rE e).carrier
structure eNN
    {gamma : Bool → ℝ → d6} {sigma : ℝ → d6}
    {T : Bool → ℝ} {S : ℝ} {U : Set d6}
    (C : bFA gamma sigma T S U) (b : Bool → ℝ) where
  aJb : ∀ e, b e ∈ Ioo (0 : ℝ) (T e)
  chain : ∀ e : Bool, bWG (gamma e)
    (if e then b e else C.radius e) (if e then T e - C.radius e else b e) U
  patch : daz gamma T b U
  uGT : ∀ e : Bool,
    (chain e).direction (if e then T e - C.radius e else C.radius e) =
      C.cap e (true, C.positive e) (0, C.radius e) -
        C.cap e (true, C.positive e) (C.radius e, 0)
  uGU : ∀ e : Bool, ∀ z ∈ Icc (0 : ℝ) 1,
    gamma e (if e then T e - C.radius e else C.radius e) +
      z • (chain e).direction (if e then T e - C.radius e else C.radius e) ∈ C.carrier e
  ldK : ∀ e i, Disjoint (C.carrier (!e)) ((chain e).rE i).carrier
  dAG : ∀ (e : Bool) i, C.carrier e ∩ ((chain e).rE i).carrier =
    if e then
      (if (chain e).cut i.succ = T e - C.radius e then ((chain e).rE i).ajW else ∅)
    else (if (chain e).cut i.castSucc = C.radius e then ((chain e).rE i).akV else ∅)
  ldL : ∀ (e : Bool) i, (patch.rE e).carrier ∩ ((chain e).rE i).carrier =
    if e then (if (chain e).cut i.castSucc = b e then ((chain e).rE i).akV else ∅)
    else (if (chain e).cut i.succ = b e then ((chain e).rE i).ajW else ∅)
  oFd : ∀ e i, Disjoint (patch.rE (!e)).carrier ((chain e).rE i).carrier
  oFe : ∀ e : Bool,
    (if e then (patch.rE e).ajW else (patch.rE e).akV) =
      segment ℝ (gamma e (b e)) (gamma e (b e) + (chain e).length • (chain e).direction (b e))
  ldM : ∀ e f, Disjoint (C.carrier e) (patch.rE f).carrier
  ldN : ∀ i j,
    Disjoint ((chain false).rE i).carrier ((chain true).rE j).carrier
  oFf : Disjoint (sigma '' Icc 0 S) (ffh chain patch)
  covered : ∀ e, ∀ p ∈ Icc (0 : ℝ) (T e),
    ∃ W : Set d6, IsOpen W ∧ gamma e p ∈ W ∧
      W ∩ closure U ⊆ (C.carrier false ∪ C.carrier true) ∪
        ffh chain patch
namespace eNN
variable {gamma : Bool → ℝ → d6} {sigma : ℝ → d6}
  {T b : Bool → ℝ} {S : ℝ} {U : Set d6}
  {C : bFA gamma sigma T S U}
  (J : eNN C b)
theorem h9l : IsClosed (ffh J.chain J.patch) := by
  apply isClosed_iUnion_of_finite
  intro e
  exact (isClosed_iUnion_of_finite fun i => ((J.chain e).rE i).aoL).union
    (J.patch.rE e).aoL
theorem occupied : (C.carrier false ∪ C.carrier true) ∪
    ffh J.chain J.patch ⊆ closure U := by
  apply union_subset (union_subset (C.occupied false) (C.occupied true))
  apply iUnion_subset
  intro e
  exact union_subset (iUnion_subset fun i => (J.chain e).occupied i) (J.patch.occupied e)
end eNN
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology
open Poincare.Topology.Plane.anf PoincareMT.Topology.Surface
namespace PoincareMT
theorem uNU
    {A : Set d6} (hA : IsPreconnected A)
    (p q : d6) (hsub : A ⊆ segment ℝ p q) : Convex ℝ A := by
  by_cases hpq : p = q
  · subst q
    rw [segment_same] at hsub
    exact (show A.Subsingleton from fun x hx y hy =>
      (mem_singleton_iff.mp (hsub hx)).trans (mem_singleton_iff.mp (hsub hy)).symm).convex
  let param : d6 → ℝ := fun x => inner ℝ (q - p) (x - p) / ‖q - p‖ ^ 2
  have hne : ‖q - p‖ ^ 2 ≠ 0 := pow_ne_zero _
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hpq)))
  have yQ (t : ℝ) : param (AffineMap.lineMap p q t) = t := by
    dsimp only [param]
    rw [AffineMap.lineMap_apply_module]
    have hvec : (1 - t) • p + t • q - p = t • (q - p) := by module
    rw [hvec, inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_div_cancel_right₀ t hne
  have hleft (x : d6) (hx : x ∈ A) :
      AffineMap.lineMap p q (param x) = x := by
    have aPP := hsub hx
    rw [segment_eq_image_lineMap] at aPP
    obtain ⟨t, _, rfl⟩ := aPP
    rw [yQ]
  have afe : Continuous param := by
    dsimp only [param]
    fun_prop
  have heq : (AffineMap.lineMap p q) '' (param '' A) = A := by
    rw [image_image]
    apply Subset.antisymm
    · rintro x ⟨z, hz, rfl⟩
      simpa only [Function.comp_apply, hleft z hz] using hz
    · intro x hx
      exact ⟨x, hx, hleft x hx⟩
  rw [← heq]
  exact (hA.image param afe.continuousOn).convex.affine_image _
private theorem uNV
    (b : AffineBasis (Fin 3) ℝ Plane) (i : Fin 3) :
    affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1)) ⊆ {x | b.coord i x = 0} := by
  rw [affineSegment_eq_segment, segment_eq_image_lineMap]
  rintro x ⟨t, _, rfl⟩
  rw [mem_ofPred_eq, AffineMap.apply_lineMap]
  have h0 : i ≠ i.succAbove 0 := Ne.symm (Fin.succAbove_ne i 0)
  have h1 : i ≠ i.succAbove 1 := Ne.symm (Fin.succAbove_ne i 1)
  simp only [b.coord_apply_ne h0, b.coord_apply_ne h1, AffineMap.lineMap_same_apply]
theorem uMu
    (F G : Qb Plane d6)
    (b c d : AffineBasis (Fin 3) ℝ Plane)
    (hsource : convexHull ℝ (range b) ⊆ F.source)
    (aGe : convexHull ℝ (range c) ⊆ convexHull ℝ (range b))
    (abZ : convexHull ℝ (range d) ⊆ G.source)
    (i j : Fin 3) (p q u v : d6)
    (aQu : F '' affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1)) ⊆ segment ℝ p q)
    (ahd : G '' affineSegment ℝ (d (j.succAbove 0)) (d (j.succAbove 1)) = segment ℝ u v)
    (hleft : (F '' convexHull ℝ (range c)) ∩ (G '' convexHull ℝ (range d)) ⊆
      F '' affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1)))
    (hright : (F '' convexHull ℝ (range c)) ∩ (G '' convexHull ℝ (range d)) ⊆
      G '' affineSegment ℝ (d (j.succAbove 0)) (d (j.succAbove 1))) :
    aqX F G c d := by
  let E := affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1))
  let A := F '' (convexHull ℝ (range c) ∩ E)
  have hE : E ⊆ convexHull ℝ (range b) := by
    dsimp only [E]
    rw [affineSegment_eq_segment]
    exact segment_subset_convexHull (mem_range_self _) (mem_range_self _)
  have jyc : E ⊆ F.source := hE.trans hsource
  have hcin : convexHull ℝ (range c) ⊆ F.source := aGe.trans hsource
  have uNW : Convex ℝ A := by
    apply uNU ?_ p q
      ((image_mono inter_subset_right).trans aQu)
    apply ((convex_convexHull ℝ _).inter ?_).isPreconnected.image F
      (F.continuousOn.mono (inter_subset_left.trans hcin))
    rw [affineSegment_eq_segment]
    exact convex_segment _ _
  have heq : (F '' convexHull ℝ (range c)) ∩ (G '' convexHull ℝ (range d)) =
      A ∩ segment ℝ u v := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨z, hz, hzx⟩ := hx.1
      obtain ⟨w, hw, hwx⟩ := hleft hx
      have hzw : z = w := F.injOn (hcin hz) (jyc hw) (hzx.trans hwx.symm)
      exact ⟨⟨z, ⟨hz, hzw.symm ▸ hw⟩, hzx⟩, ahd ▸ hright hx⟩
    · rintro x ⟨⟨z, hz, rfl⟩, oHS⟩
      refine ⟨mem_image_of_mem _ hz.1, ?_⟩
      rw [← ahd] at oHS
      apply image_mono ?_ oHS
      rw [affineSegment_eq_segment]
      exact segment_subset_convexHull (mem_range_self _) (mem_range_self _)
  have kH : ∀ k : Fin 3, 0 ≤ b.coord i (c k) := by
    intro k
    have h := aGe (subset_convexHull ℝ _ (mem_range_self k))
    rw [b.convexHull_eq_nonneg_coord] at h
    exact h i
  obtain ⟨k, hk⟩ := lfO c (b.coord i) (b.surjective_coord i)
    (Or.inl kH)
  apply aqX.jxS F G c d hcin abZ
    ?_ k j ?_ hright
  · rw [heq]
    exact (uNW.inter (convex_segment _ _)).isPreconnected
  · intro x hx
    obtain ⟨z, hz, hzx⟩ := hx.1
    obtain ⟨w, hw, hwx⟩ := hleft hx
    have hzw : z = w := F.injOn (hcin hz) (jyc hw) (hzx.trans hwx.symm)
    exact ⟨z, hk ⟨hz, uNV b i (hzw.symm ▸ hw)⟩, hzx⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
open aeO
namespace PoincareMT
theorem uKH
    (gamma : Bool → ℝ → d6) (sigma : ℝ → d6)
    (T r b : Bool → ℝ) {S delta : ℝ}
    (hg : ∀ e, ContDiff ℝ ∞ (gamma e)) (hs : Continuous sigma)
    (hT : ∀ e, 0 < T e) (hS : 0 < S) (hdelta : 0 < delta)
    (hr : ∀ e, 0 < r e) (aSD : ∀ e, r e ≤ min (T e) S / 3)
    (hb : ∀ e, b e ∈ Ioo (0 : ℝ) (T e))
    (o8 : ∀ e : Bool, (if e then b e else r e) < if e then T e - r e else b e)
    (hinj : ∀ e, InjOn (gamma e) (Icc 0 (T e)))
    (l7 : ∀ e, ∀ t ∈ Ioo (0 : ℝ) (T e), deriv (gamma e) t ≠ 0)
    (hjoin : gamma false (T false) = gamma true 0)
    (hab : ∀ x ∈ Icc 0 (T false), ∀ y ∈ Icc 0 (T true),
      gamma false x = gamma true y → x = T false ∧ y = 0)
    (has : ∀ x ∈ Icc 0 (T false), ∀ y ∈ Icc 0 S,
      gamma false x = sigma y → x = 0 ∧ y = 0)
    (hbs : ∀ x ∈ Icc 0 (T true), ∀ y ∈ Icc 0 S,
      gamma true x = sigma y → x = T true ∧ y = S)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V)
    (cW : frontier U = gamma false '' Icc 0 (T false) ∪
      gamma true '' Icc 0 (T true) ∪ sigma '' Icc 0 S)
    (hfV : frontier V = frontier U)
    (acX : ∀ e, ∀ t ∈ Ioo (0 : ℝ) (T e), ∀ᶠ z in 𝓝[>] (0 : ℝ),
      gamma e t + z • ajJ (deriv (gamma e) t) ∈ U)
    (H : Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
    (F : Bool → Bool × Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
    (positive : Bool → Bool)
    (hcap : ∀ e i,
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e} ⊆ (F e i).source ∧
      ContDiffOn ℝ ∞ (F e i) (F e i).source ∧
      ContDiffOn ℝ ∞ (F e i).symm (F e i).target ∧
      (∀ s ∈ Icc (0 : ℝ) (r e), F e i (s, 0) = H e (aey 0 i (s, 0))) ∧
      (∀ s ∈ Icc (0 : ℝ) (r e), F e i (0, s) = H e (aey 0 i (0, s))) ∧
      (∀ t : ℝ, F e i ((1 - t) * r e, t * r e) =
        (1 - t) • F e i (r e, 0) + t • F e i (0, r e)) ∧
      F e i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e} ⊆
        H e '' ((H e).source ∩ (aey 0 i) ''
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (mJ : ∀ (e : Bool) (s : ℝ), H e (s, 0) = gamma e (if e then T e - s else s))
    (htip : ∀ e, (r e, (0 : ℝ)) ∈ (H e).source)
    (L : Bool → (ℝ × ℝ) ≃L[ℝ] d6) (f : Bool → ℝ → ℝ)
    (a0 a1 ua wa ub wb ra rb : Bool → ℝ) (ha01 : ∀ e, a0 e < a1 e)
    (P : ∀ e, ajc
      (m8.trans (L e)).toHomeomorph.toOpenPartialHomeomorph
      (f e) (a0 e) (a1 e) (ua e) (wa e) (ub e) (wb e) (ra e) (rb e))
    (hbase : ∀ e : Bool,
      L e (if e then a1 e else a0 e, f e (if e then a1 e else a0 e)) = gamma e (b e))
    (azZ : ∀ e : Bool, ∃ speed : ℝ, 0 < speed ∧
      deriv (gamma e) (b e) = speed • L e (1, deriv (f e) (if e then a1 e else a0 e)))
    (adx : ∀ e : Bool, 0 < inner ℝ (ajJ (deriv (gamma e) (b e)))
      (if e then L e (ub e, wb e) else L e (ua e, wa e)))
    (jG : ∀ e : Bool,
      (P e).akz = if e then gamma e '' Icc 0 (b e) else gamma e '' Icc (b e) (T e))
    (hopen : ∀ e, (P e).carrier \ (P e).akz ⊆ U) :
    let C (e : Bool) := ⋃ i,
      ⋃ (_ : if positive e then i = (true, true) else i ≠ (true, true)),
        F e i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e}
    (∀ e, C e ⊆ closure U) →
    (∀ e, (P e).carrier ⊆ (C false ∪ C true ∪ sigma '' Icc 0 S)ᶜ) →
    (∀ e : Bool, C e ∩ frontier U ⊆
      (fun s => gamma e (if e then T e - s else s)) '' Icc 0 (r e) ∪
        (fun s => sigma (if e then S - s else s)) '' Icc 0 (r e)) →
    (∀ e : Bool, ∃ W : Set d6, IsOpen W ∧
      gamma e (if e then T e else 0) ∈ W ∧ W ∩ closure U ⊆ C e) →
    ∃ E : ∀ e : Bool, bWG (gamma e)
        (if e then b e else r e) (if e then T e - r e else b e) U,
      (∀ e : Bool,
        (E e).length ≤ 1 ∧ (E e).length * (if e then rb e else ra e) < delta ∧
        (E e).direction (if e then T e - r e else r e) =
          F e (true, positive e) (0, r e) - F e (true, positive e) (r e, 0) ∧
        (E e).direction (b e) = (if e then rb e else ra e) •
          (if e then L e (ub e, wb e) else L e (ua e, wa e)) ∧
        (∀ z ∈ Icc (0 : ℝ) 1, gamma e (if e then T e - r e else r e) +
          z • (E e).direction (if e then T e - r e else r e) ∈ C e) ∧
        (∀ z ∈ Icc (0 : ℝ) 1, gamma e (b e) + z • (E e).direction (b e) ∈
          (P e).carrier ∪ (P (!e)).carrier) ∧
        (∀ i, ((E e).rE i).carrier ⊆ (C (!e))ᶜ) ∧
        (∀ i, (C e ∪ ((P e).carrier ∪ (P (!e)).carrier)) ∩ ((E e).rE i).carrier =
          (if (E e).cut i.castSucc = (if e then b e else r e)
            then ((E e).rE i).akV else ∅) ∪
          (if (E e).cut i.succ = (if e then T e - r e else b e)
            then ((E e).rE i).ajW else ∅)) ∧
        ∀ p ∈ (if e then Ioc (b e) (T e) else Ico 0 (b e)),
          ∃ W : Set d6, IsOpen W ∧ gamma e p ∈ W ∧
            W ∩ closure U ⊆ C e ∪ ⋃ i, ((E e).rE i).carrier) ∧
      (∀ i j, Disjoint ((E false).rE i).carrier ((E true).rE j).carrier) ∧
      IsOpen ((⋃ i, ((E false).rE i).carrier) ∪ (⋃ i, ((E true).rE i).carrier))ᶜ ∧
      sigma '' Icc 0 S ⊆
        ((⋃ i, ((E false).rE i).carrier) ∪ (⋃ i, ((E true).rE i).carrier))ᶜ := by
  classical
  intro C aBf bWL bao aij
  have hrT (e : Bool) : r e < T e := by
    have := (aSD e).trans
      (div_le_div_of_nonneg_right (min_le_left (T e) S) (by norm_num : (0 : ℝ) ≤ 3))
    linarith [hT e]
  have hrS (e : Bool) : r e < S := by
    have := (aSD e).trans
      (div_le_div_of_nonneg_right (min_le_right (T e) S) (by norm_num : (0 : ℝ) ≤ 3))
    linarith
  have hCC (e : Bool) : IsCompact (C e) := by
    apply isCompact_iUnion
    intro i
    apply isCompact_iUnion
    intro _
    exact d6Y (F e i) (hcap e i).1
  have cQX : C false ∩ frontier U ⊆
      gamma false '' Icc 0 (r false) ∪ sigma '' Icc 0 (r false) := bao false
  have cQY : C true ∩ frontier U ⊆
      (fun s => gamma true (T true - s)) '' Icc 0 (r true) ∪
      (fun s => sigma (S - s)) '' Icc 0 (r true) := bao true
  obtain ⟨cHy, czM, _, _⟩ := oGw hs
    (hT false) (hT true) hS (aSD false) (aSD true) hjoin hab has hbs
    cW (hCC false) (hCC true) cQX cQY
  have fLL (e : Bool) : Disjoint (C e) (gamma (!e) '' Icc 0 (T (!e))) := by
    cases e
    · exact cHy
    · exact czM
  have ctc (e : Bool) : C e ⊆ C false ∪ C true := by
    cases e
    · exact subset_union_left
    · exact subset_union_right
  have hCP (e : Bool) : Disjoint (C e) ((P false).carrier ∪ (P true).carrier) := by
    apply disjoint_left.mpr
    rintro p hpC (hp | hp)
    · exact bWL false hp (Or.inl (ctc e hpC))
    · exact bWL true hp (Or.inl (ctc e hpC))
  have arA (e : Bool) : frontier U = gamma e '' Icc 0 (T e) ∪
      (gamma (!e) '' Icc 0 (T (!e)) ∪ sigma '' Icc 0 S) := by
    cases e
    · change frontier U = gamma false '' Icc 0 (T false) ∪
        (gamma true '' Icc 0 (T true) ∪ sigma '' Icc 0 S)
      exact cW.trans (union_assoc _ _ _)
    · change frontier U = gamma true '' Icc 0 (T true) ∪
        (gamma false '' Icc 0 (T false) ∪ sigma '' Icc 0 S)
      rw [cW]
      ac_rfl
  have kO (e : Bool) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) (T e)) :
      gamma e t ∉ gamma (!e) '' Icc 0 (T (!e)) ∪ sigma '' Icc 0 S := by
    cases e
    · rintro (⟨y, hy, he⟩ | ⟨y, hy, he⟩)
      · exact ht.2.ne (hab t (Ioo_subset_Icc_self ht) y hy he.symm).1
      · exact ht.1.ne' (has t (Ioo_subset_Icc_self ht) y hy he.symm).1
    · rintro (⟨x, hx, he⟩ | ⟨y, hy, he⟩)
      · exact ht.1.ne' (hab x hx t (Ioo_subset_Icc_self ht) he).2
      · exact ht.2.ne (hbs t (Ioo_subset_Icc_self ht) y hy he.symm).1
  have iJ (e : Bool) :
      (fun s => sigma (if e then S - s else s)) '' Icc 0 (r e) ⊆ sigma '' Icc 0 S := by
    rintro p ⟨s, hs, rfl⟩
    refine ⟨if e then S - s else s, ?_, rfl⟩
    cases e
    · exact ⟨hs.1, hs.2.trans (hrS false).le⟩
    · change S - s ∈ Icc (0 : ℝ) S
      constructor <;> linarith [hs.1, hs.2, hrS true]
  have kS (e : Bool) : C e ∩ frontier U ⊆
      (fun s => gamma e (if e then T e - s else s)) '' Icc 0 (r e) ∪
        (gamma (!e) '' Icc 0 (T (!e)) ∪ sigma '' Icc 0 S) := by
    intro p hp
    rcases bao e hp with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (iJ e h))
  exact uKI gamma T r b hg hr hrT hb o8 hinj
    l7 (isCompact_Icc.image hs) kO hU hV hUV arA hfV acX
    H F positive hcap mJ htip L f a0 a1 ua wa ub wb ra rb ha01 P
    hbase azZ adx jG hopen hdelta aBf hCP fLL kS aij
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Manifold Matrix
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
open Poincare.Topology.Plane.anf aeO
namespace PoincareMT
theorem uLE
    {alpha beta : ℝ → d6} (ha : ContDiff ℝ ∞ alpha)
    (hb : ContDiff ℝ ∞ beta) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (bfC : ∀ t ∈ Ioo (0 : ℝ) A, deriv alpha t ≠ 0)
    (bi5 : ∀ t ∈ Ioo (0 : ℝ) B, deriv beta t ≠ 0)
    (hinter : (alpha '' Icc 0 A) ∩ (beta '' Icc 0 B) ⊆ {alpha 0, alpha A})
    (hbase : beta 0 = alpha 0) (j6 : beta B = alpha A)
    (bAl : LinearIndependent ℝ
      (![deriv alpha 0, deriv beta 0] : Fin 2 → d6))
    (bAk : LinearIndependent ℝ
      (![-deriv alpha A, -deriv beta B] : Fin 2 → d6))
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B)
    (hfV : frontier V = frontier U) (hcompact : IsCompact (closure U)) :
    ∃ (H : Bool → OpenPartialHomeomorph (ℝ × ℝ) d6) (r : Bool → ℝ)
      (F : Bool → Bool × Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
      (W : Bool → Set d6) (positive : Bool → Bool),
      let C (e : Bool) (i : Bool × Bool) :=
        F e i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e}
      let D (e : Bool) := ⋃ i,
        ⋃ (_ : if positive e then i = (true, true) else i ≠ (true, true)), C e i
      (∀ e : Bool,
        0 < r e ∧ r e ≤ min A B / 3 ∧ (0 : ℝ × ℝ) ∈ (H e).source ∧
        H e 0 = alpha (if e then A else 0) ∧
        ContDiffOn ℝ ∞ (H e) (H e).source ∧ ContDiffOn ℝ ∞ (H e).symm (H e).target ∧
        (∀ s : ℝ, H e (s, 0) = alpha (if e then A - s else s)) ∧
        (∀ s : ℝ, H e (0, s) = beta (if e then B - s else s)) ∧
        (∀ i : Bool × Bool, ∀ s ∈ Icc (0 : ℝ) (r e),
          aey 0 i (s, 0) ∈ (H e).source ∧
          aey 0 i (0, s) ∈ (H e).source) ∧
        (∀ q ∈ (H e).source, H e q ∈ frontier U ↔
          (q.1 = 0 ∧ 0 ≤ q.2) ∨ (0 ≤ q.1 ∧ q.2 = 0)) ∧
        (∀ q ∈ (H e).source, H e q ∈ closure U ↔
          if positive e then 0 ≤ q.1 ∧ 0 ≤ q.2 else q.1 ≤ 0 ∨ q.2 ≤ 0) ∧
        (∀ i,
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e} ⊆ (F e i).source ∧
          (F e i).target ⊆ (H e).target ∧
          ContDiffOn ℝ ∞ (F e i) (F e i).source ∧
          ContDiffOn ℝ ∞ (F e i).symm (F e i).target ∧
          (∀ s ∈ Icc (0 : ℝ) (r e), F e i (s, 0) = H e (aey 0 i (s, 0))) ∧
          (∀ s ∈ Icc (0 : ℝ) (r e), F e i (0, s) = H e (aey 0 i (0, s))) ∧
          (∀ t : ℝ, F e i ((1 - t) * r e, t * r e) =
            (1 - t) • F e i (r e, 0) + t • F e i (0, r e)) ∧
          C e i ⊆ H e '' ((H e).source ∩ (aey 0 i) ''
            {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}) ∧
          C e i ∩ H e '' ((H e).source ∩ {q : ℝ × ℝ | q.1 = 0 ∨ q.2 = 0}) =
            H e '' ((aey 0 i) ''
              ((Icc (0 : ℝ) (r e) ×ˢ {0}) ∪ ({0} ×ˢ Icc (0 : ℝ) (r e))))) ∧
        IsOpen (W e) ∧ alpha (if e then A else 0) ∈ W e ∧
        IsCompact (D e) ∧ D e ⊆ closure U ∧ W e ∩ closure U ⊆ D e ∧
        D e ∩ frontier U =
          (fun s => alpha (if e then A - s else s)) '' Icc 0 (r e) ∪
          (fun s => beta (if e then B - s else s)) '' Icc 0 (r e)) ∧
      Disjoint (D false) (D true) ∧
    ∃ ctd : Bool,
      let g0 : ℝ → d6 := fun t => alpha (if ctd then A - t else t)
      let r0 (e : Bool) := r (if ctd then !e else e)
      ∃ (d0 : ℝ → d6) (n0 : ℕ) (c0 : Fin (n0 + 1) → ℝ)
        (L0 : Fin n0 → d6 ≃L[ℝ] (ℝ × ℝ))
        (G0 : Fin n0 → OpenPartialHomeomorph ℝ ℝ) (f0 : Fin n0 → ℝ → ℝ) (a0C : ℝ),
        0 < n0 ∧ StrictMono c0 ∧ c0 0 = r0 false ∧ c0 (Fin.last n0) = A - r0 true ∧ 0 < a0C ∧
        ∃ B0 : ∀ i : Fin n0,
          ajc
            (m8.trans (L0 i).symm).toHomeomorph.toOpenPartialHomeomorph
            (f0 i) (G0 i (c0 i.castSucc)) (G0 i (c0 i.succ))
            (L0 i (d0 (c0 i.castSucc))).1 (L0 i (d0 (c0 i.castSucc))).2
            (L0 i (d0 (c0 i.succ))).1 (L0 i (d0 (c0 i.succ))).2 a0C a0C,
          (∀ i, (B0 i).akz = g0 '' Icc (c0 i.castSucc) (c0 i.succ) ∧
            (B0 i).akV = segment ℝ (g0 (c0 i.castSucc))
              (g0 (c0 i.castSucc) + a0C • d0 (c0 i.castSucc)) ∧
            (B0 i).ajW = segment ℝ (g0 (c0 i.succ))
              (g0 (c0 i.succ) + a0C • d0 (c0 i.succ)) ∧
            (B0 i).carrier ⊆ closure U ∧ (B0 i).carrier \ (B0 i).akz ⊆ U) ∧
          (∀ i j : Fin n0, i.succ < j.castSucc → Disjoint (B0 i).carrier (B0 j).carrier) ∧
          (∀ i j : Fin n0, i.succ = j.castSucc →
            (B0 i).carrier ∩ (B0 j).carrier = segment ℝ (g0 (c0 i.succ))
              (g0 (c0 i.succ) + a0C • d0 (c0 i.succ))) ∧
          (∀ i, (D false ∪ D true) ∩ (B0 i).carrier =
            (if c0 i.castSucc = r0 false then (B0 i).akV else ∅) ∪
              (if c0 i.succ = A - r0 true then (B0 i).ajW else ∅)) ∧
          (∀ p ∈ Icc (0 : ℝ) A, ∃ W : Set d6,
            IsOpen W ∧ g0 p ∈ W ∧
              W ∩ closure U ⊆ (D false ∪ D true) ∪ ⋃ i, (B0 i).carrier) ∧
    ∃ c0n : Bool,
      let g1 : ℝ → d6 := fun t => beta (if c0n then B - t else t)
      let r1 (e : Bool) := r (if c0n then !e else e)
      ∃ (d1 : ℝ → d6) (n1 : ℕ) (c1 : Fin (n1 + 1) → ℝ)
        (L1 : Fin n1 → d6 ≃L[ℝ] (ℝ × ℝ))
        (G1 : Fin n1 → OpenPartialHomeomorph ℝ ℝ) (f1 : Fin n1 → ℝ → ℝ) (bPa : ℝ),
        0 < n1 ∧ StrictMono c1 ∧ c1 0 = r1 false ∧ c1 (Fin.last n1) = B - r1 true ∧ 0 < bPa ∧
        ∃ B1 : ∀ i : Fin n1,
          ajc
            (m8.trans (L1 i).symm).toHomeomorph.toOpenPartialHomeomorph
            (f1 i) (G1 i (c1 i.castSucc)) (G1 i (c1 i.succ))
            (L1 i (d1 (c1 i.castSucc))).1 (L1 i (d1 (c1 i.castSucc))).2
            (L1 i (d1 (c1 i.succ))).1 (L1 i (d1 (c1 i.succ))).2 bPa bPa,
          (∀ i, (B1 i).akz = g1 '' Icc (c1 i.castSucc) (c1 i.succ) ∧
            (B1 i).akV = segment ℝ (g1 (c1 i.castSucc))
              (g1 (c1 i.castSucc) + bPa • d1 (c1 i.castSucc)) ∧
            (B1 i).ajW = segment ℝ (g1 (c1 i.succ))
              (g1 (c1 i.succ) + bPa • d1 (c1 i.succ)) ∧
            (B1 i).carrier ⊆ closure U ∧ (B1 i).carrier \ (B1 i).akz ⊆ U) ∧
          (∀ i j : Fin n1, i.succ < j.castSucc → Disjoint (B1 i).carrier (B1 j).carrier) ∧
          (∀ i j : Fin n1, i.succ = j.castSucc →
            (B1 i).carrier ∩ (B1 j).carrier = segment ℝ (g1 (c1 i.succ))
              (g1 (c1 i.succ) + bPa • d1 (c1 i.succ))) ∧
          (∀ i, (D false ∪ D true) ∩ (B1 i).carrier =
            (if c1 i.castSucc = r1 false then (B1 i).akV else ∅) ∪
              (if c1 i.succ = B - r1 true then (B1 i).ajW else ∅)) ∧
          (∀ p ∈ Icc (0 : ℝ) B, ∃ W : Set d6,
            IsOpen W ∧ g1 p ∈ W ∧
              W ∩ closure U ⊆ (D false ∪ D true) ∪ ⋃ i, (B1 i).carrier)
          ∧ (∀ i j, Disjoint (B0 i).carrier (B1 j).carrier) ∧
          let R := ((D false ∪ D true) ∪ ⋃ i, (B0 i).carrier) ∪ ⋃ i, (B1 i).carrier
          ∃ core : vE,
            core.tobzA.support = closure (U \ R) ∧
            closure U = R ∪ core.tobzA.support ∧
            ∀ p ∈ closure U ∩ frontier U, ∃ Q : Set d6,
              IsOpen Q ∧ p ∈ Q ∧ Q ∩ closure U ⊆ R := by
  classical
  obtain ⟨H, r, F, W, positive, z4, hCC,
    ctd, d0, n0, c0, L0, G0, f0, a0C, hn0, hc0, b5c, d7j, ceA,
    B0, hB0, cHy, fLX, csc, cQL,
    c0n, d1, n1, c1, L1, G1, f1, bPa, hn1, hc1, gv4, gv5, dQh,
    B1, hB1, czM, hadj1, cj8, dQn, mD⟩ :=
    uLF ha hb hA hB hai hbi bfC bi5 hinter
      hbase j6 bAl bAk hU hV hdisj hfU hfV
  let D (e : Bool) := ⋃ i,
    ⋃ (_ : if positive e then i = (true, true) else i ≠ (true, true)),
      F e i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e}
  let R := ((D false ∪ D true) ∪ ⋃ i, (B0 i).carrier) ∪ ⋃ i, (B1 i).carrier
  let g0 : ℝ → d6 := fun t => alpha (if ctd then A - t else t)
  let g1 : ℝ → d6 := fun t => beta (if c0n then B - t else t)
  have hr (e : Bool) := (z4 e).1
  have aSD (e : Bool) := (z4 e).2.1
  have dAU (e : Bool) := (z4 e).2.2.2.2.2.2.1
  have d7k (e : Bool) := (z4 e).2.2.2.2.2.2.2.1
  have bhc (e : Bool) := (z4 e).2.2.2.2.2.2.2.2.2.2.2.1
  have a1D (e : Bool) := (z4 e).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsub (e : Bool) := (z4 e).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrA (e : Bool) : r e ≤ A := by
    have hb := (aSD e).trans
      (div_le_div_of_nonneg_right (min_le_left A B) (by norm_num : (0 : ℝ) ≤ 3))
    linarith
  have hrB (e : Bool) : r e ≤ B := by
    have hb := (aSD e).trans
      (div_le_div_of_nonneg_right (min_le_right A B) (by norm_num : (0 : ℝ) ≤ 3))
    linarith
  have b0T : g0 '' Icc 0 A = alpha '' Icc 0 A := by
    cases ctd
    · rfl
    · change (alpha ∘ fun t => A - t) '' Icc 0 A = _
      rw [image_comp, image_const_sub_Icc]
      simp only [sub_self, sub_zero]
  have dm4 : g1 '' Icc 0 B = beta '' Icc 0 B := by
    cases c0n
    · rfl
    · change (beta ∘ fun t => B - t) '' Icc 0 B = _
      rw [image_comp, image_const_sub_Icc]
      simp only [sub_self, sub_zero]
  have eNO (k : Fin (n0 + 1)) : c0 k ∈ Icc (0 : ℝ) A := by
    have hl := hc0.monotone (Fin.zero_le k)
    have hu := hc0.monotone (Fin.le_last k)
    rw [b5c] at hl
    rw [d7j] at hu
    exact ⟨(hr _).le.trans hl, hu.trans (sub_le_self A (hr _).le)⟩
  have gvG (k : Fin (n1 + 1)) : c1 k ∈ Icc (0 : ℝ) B := by
    have hl := hc1.monotone (Fin.zero_le k)
    have hu := hc1.monotone (Fin.le_last k)
    rw [gv4] at hl
    rw [gv5] at hu
    exact ⟨(hr _).le.trans hl, hu.trans (sub_le_self B (hr _).le)⟩
  have cAd (i : Fin n0) : (B0 i).akz ⊆ frontier U := by
    have him : g0 '' Icc 0 A ⊆ frontier U := by
      rw [b0T, hfU]
      exact subset_union_left
    rw [(hB0 i).1]
    exact (image_mono (Icc_subset_Icc (eNO i.castSucc).1 (eNO i.succ).2)).trans him
  have cQR (i : Fin n1) : (B1 i).akz ⊆ frontier U := by
    have him : g1 '' Icc 0 B ⊆ frontier U := by
      rw [dm4, hfU]
      exact subset_union_right
    rw [(hB1 i).1]
    exact (image_mono (Icc_subset_Icc (gvG i.castSucc).1 (gvG i.succ).2)).trans him
  have hlocal : ∀ p ∈ closure U ∩ frontier U, ∃ Q : Set d6,
      IsOpen Q ∧ p ∈ Q ∧ Q ∩ closure U ⊆ R := by
    intro p hp
    rw [hfU, ← b0T, ← dm4] at hp
    rcases hp.2 with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · obtain ⟨Q, hQ, hpQ, hcover⟩ := cQL t ht
      exact ⟨Q, hQ, hpQ, hcover.trans subset_union_left⟩
    · obtain ⟨Q, hQ, hpQ, hcover⟩ := dQn t ht
      exact ⟨Q, hQ, hpQ, hcover.trans
        (union_subset (fun _ hz => Or.inl (Or.inl hz)) (fun _ hz => Or.inr hz))⟩
  have u7 {T r : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T)
      (e : Bool) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (if e then T - t * r else t * r) ∈ Icc (0 : ℝ) T := by
    have ht' : t * r ∈ Icc (0 : ℝ) T :=
      ⟨mul_nonneg ht.1 hr, (mul_le_of_le_one_left hr ht.2).trans hrT⟩
    cases e
    · exact ht'
    · change T - t * r ∈ Icc (0 : ℝ) T
      constructor <;> linarith [ht'.1, ht'.2]
  have aQm (e : Bool) :
      (fun t : ℝ => H e (0, t * r e)) '' Icc 0 1 ∪
        (fun t : ℝ => H e (t * r e, 0)) '' Icc 0 1 ⊆ frontier U := by
    rintro z (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · dsimp only
      rw [d7k, hfU]
      exact Or.inr ⟨_, u7 (hr e).le (hrB e) e t ht, rfl⟩
    · dsimp only
      rw [dAU, hfU]
      exact Or.inl ⟨_, u7 (hr e).le (hrA e) e t ht, rfl⟩
  have lfQ (e : Bool) := lcN
    (hr e) (H e) (F e) (positive e)
      (fun i => (bhc e i).1) (fun i => (bhc e i).2.2.1)
      (fun i => (bhc e i).2.2.2.1) (fun i => (bhc e i).2.2.2.2.1)
      (fun i => (bhc e i).2.2.2.2.2.1)
      (fun i => (bhc e i).2.2.2.2.2.2.1)
      (fun i => (bhc e i).2.2.2.2.2.2.2.1) (aQm e)
  let pieces : Bool ⊕ (Fin n0 ⊕ Fin n1) → Set d6
    | .inl e => D e
    | .inr (.inl i) => (B0 i).carrier
    | .inr (.inr i) => (B1 i).carrier
  have aiE : (⋃ i, pieces i) = R := by
    ext p
    simp only [pieces, R, mem_iUnion, Sum.exists, Bool.exists_bool, mem_union]
    tauto
  have hclosed : ∀ i, IsClosed (pieces i) := by
    rintro (e | (i | i))
    · exact (a1D e).isClosed
    · exact (B0 i).aoL
    · exact (B1 i).aoL
  have hsub' : ∀ i, pieces i ⊆ closure U := by
    rintro (e | (i | i))
    · exact hsub e
    · exact (hB0 i).2.2.2.1
    · exact (hB1 i).2.2.2.1
  have lfR : ∀ i,
      ∃ lines : List (d6 →ᵃ[ℝ] ℝ),
        (∀ l ∈ lines, Function.Surjective l) ∧
          frontier (pieces i) \ frontier U ⊆ ⋃ l ∈ lines, {z | l z = 0} := by
    rintro (e | (i | i))
    · obtain ⟨_, _, lines, aRR, cW⟩ := lfQ e
      exact ⟨lines, aRR, fun z hz => (cW hz.1).resolve_left hz.2⟩
    · obtain ⟨lines, aRR, cW⟩ := iaw (L0 i).symm (B0 i)
      exact ⟨lines, aRR, fun z hz =>
        (cW hz.1).resolve_left (fun h => hz.2 (cAd i h))⟩
    · obtain ⟨lines, aRR, cW⟩ := iaw (L1 i).symm (B1 i)
      exact ⟨lines, aRR, fun z hz =>
        (cW hz.1).resolve_left (fun h => hz.2 (cQR i h))⟩
  obtain ⟨lines, aRR, lfS⟩ := Poincare.Topology.Plane.gvZ
    (fun i => frontier (pieces i) \ frontier U) lfR
  have cW : ∀ i, frontier (pieces i) ⊆ frontier U ∪
      (chartAt d6 (0 : d6)) ⁻¹'
        (⋃ l ∈ lines, {z | l z = 0}) := by
    intro i z hz
    by_cases htrace : z ∈ frontier U
    · exact Or.inl htrace
    · right
      simpa using lfS (mem_iUnion.mpr ⟨i, hz, htrace⟩)
  obtain ⟨core, lP, _, _, _, dlS, _, _⟩ :=
    iaA (0 : d6)
      hU hcompact (by intro z _; simp) pieces hclosed hsub' (Subset.refl (frontier U))
      lines aRR cW (by simpa only [aiE] using hlocal)
  have cte : core.tobzA.support = closure (U \ R) := by
    simpa only [aiE, chartAt_self_eq, OpenPartialHomeomorph.refl_apply, image_id] using lP
  have lfT : closure U = R ∪ core.tobzA.support := by
    simpa [aiE] using dlS
  exact ⟨H, r, F, W, positive, z4, hCC,
    ctd, d0, n0, c0, L0, G0, f0, a0C, hn0, hc0, b5c, d7j, ceA,
    B0, hB0, cHy, fLX, csc, cQL,
    c0n, d1, n1, c1, L1, G1, f1, bPa, hn1, hc1, gv4, gv5, dQh,
    B1, hB1, czM, hadj1, cj8, dQn, mD, core, cte, lfT, hlocal⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff
universe u
namespace PoincareMT
def tP8
    {M : Type u} [Qa M] [Qe lQ M]
    [Qg (𝓡 3) ∞ M] {a zeta : ℝ}
    (P : bLt M a a) (axi : 0 < zeta) : k13 M P zeta where
  family := fun _ => P.family
  ok2 := P.family.continuous.comp continuous_snd
  null := fun _ => P.cQd
  k14 := fun _ => ContinuousMap.Homotopic.refl P.family
  k15 := fun _ => by simpa only [sub_self, abs_zero] using axi
  jrI := fun _ => Or.inr (by
    rw [ok3]
    exact le_add_of_nonneg_right axi.le)
theorem tP9
    (ag7 : aVC.{u}) (aoN : aLi.{u})
    (M : Type u) [Qa M] [Qe lQ M]
    [Qg (𝓡 3) ∞ M] {a b : ℝ} (P : bLt M a b)
    (H : jrJ M P) : Nonempty (jrK M P H) := by
  classical
  let : T2Space M := P.hausdorff
  let : SecondCountableTopology M := P.eK6
  refine ⟨{ deformation := ?_ }⟩
  intro zeta axi
  rcases lt_or_eq_of_le P.cPM with hab | hab
  · obtain ⟨N, _, hN⟩ := H.m64.approximation P.family P.cQd zeta axi
    obtain ⟨Q⟩ := hN N le_rfl
    obtain ⟨circumference, h, _, terminal⟩ :=
      tQa ag7 aoN P.compact H.m64
        Q.family Q.estimates hab axi
    exact ⟨tQb (P := P)
      (Q.family.solutions circumference h) terminal⟩
  · subst b
    exact ⟨tP8 P axi⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qa M]
  [Qe (Qd ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qf M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qj M]
  {K : oz 3 M} {t epsilon C : ℝ}
def dcm.wch
    (T : dcm K t epsilon C) :
    cgx (K.flow.metric t) where
  carrier := T.carrier
  as9 := T.as9.cap
  azi := T.azi.cap
  iG := T.iG
  fSl := T.fSl
  fSm := T.fSm
  iG_subset := T.iG_subset
  aCZ_union := T.aCZ_union
  fSn := T.fSn
  connected := T.connected
  compact := T.compact
  eu1 := T.eu1
  eR2 := T.eR2
theorem wci :
    ∃ l8 : ℝ, 0 < l8 ∧
      ∀ {M : Type u} [Qa M]
        [Qe (Qd ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qf M] [Qi M] [T2Space M] [T3Space M]
        [SecondCountableTopology M] [Qj M]
        (K : oz 3 M) {t epsilon C : ℝ}
        (_T : dcm K t epsilon C),
        epsilon ≤ l8 → bTx K t →
        Nonempty (aDp .bFK (univ : Set M)) ∨
          Nonempty (aDp .boG (univ : Set M)) := by
  obtain ⟨l8, hε₀, _, lZ⟩ :=
    nJ.wcj.{u}
  refine ⟨l8, hε₀, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K t epsilon C T hε mo
  let A := T.wch
  have oL : A.carrier = univ := T.aCZ_univ
  obtain ⟨kind, ⟨model⟩⟩ := lZ A
    (T.as9.aPS.trans T.azi.aPS.symm)
    (T.as9.aPS.trans T.iG_epsilon.symm)
    (T.as9.aPS.trans_le hε)
    ⟨Classical.choice inferInstance,
      oL.trans (PreconnectedSpace.connectedComponent_eq_univ _).symm⟩
  rw [oL] at model
  let : CompactSpace M := ⟨T.aCZ_univ ▸ T.compact⟩
  cases kind with
  | bFK => exact Or.inl ⟨model⟩
  | boG => exact Or.inr ⟨model⟩
  | cmQ =>
      exact (model.pdC
        (K.flow.metric t) (K.flow.connection t) (K.complete t T.agF)
        mo rfl).elim
theorem aXn.jKN
    (P : aXn.{u})
    (K : oz 3 M) (hcompact : Qh (univ : Set M))
    (aLq : ¬ aWx K) :
    Nonempty (aDp .bFK (univ : Set M)) ∨
      Nonempty (aDp .boG (univ : Set M)) := by
  obtain ⟨bL6, hA, inW⟩ := P.wcg
  obtain ⟨byq, hT, cuB⟩ := wci.{u}
  obtain ⟨_, _, hcases⟩ := inW (min bL6 byq)
    (lt_min hA hT) (min_le_left _ _)
  rcases hcases K hcompact aLq with htop | ⟨p, b, hb, A, _, ⟨T⟩⟩
  · exact htop
  · exact cuB A.target T (min_le_right _ _)
      (A.target.gC7
        P.dDf hcompact 0 le_rfl)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.a0P
theorem pcT :
    ∃ atS : ℝ, 0 < atS ∧ atS ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qe (Qd ℝ (Fin 3)) M]
        [Qg (𝓡 3) ∞ M] [Qf M] [Qi M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qj M]
        (K : oz 3 M) {epsilon C : ℝ}
        (as9 azi : nJ (K.flow.metric 0)),
        Qh (univ : Set M) →
        as9.epsilon = epsilon → azi.epsilon = epsilon →
        as9.aan ≤ C → azi.aan ≤ C → epsilon ≤ atS →
        Disjoint as9.vQ azi.carrier →
        Disjoint azi.vQ as9.carrier →
        (∀ x : M, x ∉ as9.core → x ∉ azi.core →
          ∃ N : amh K 0 epsilon, N.center = x) →
        ∃ S : dcm K 0 epsilon C,
          S.as9.cap.core = as9.core ∧ S.azi.cap.core = azi.core ∧
          (∀ x : M, x ∉ S.as9.cap.core → x ∉ S.azi.cap.core →
            ∃ N : amh K 0 epsilon, N.center = x) := by
  obtain ⟨aLZ, h₁, cQ, hchain⟩ :=
    wdK.{u}
  obtain ⟨a9d, h₂, -, oL⟩ := wdJ.{u}
  obtain ⟨btK, h₃, -, ajU⟩ :=
    aaz.pd7.{u}
  obtain ⟨eap, h₄, -, adq⟩ :=
    wdE.{u}
  obtain ⟨eaq, h₅, -, cuC⟩ :=
    nJ.wdL.{u}
  obtain ⟨ear, h₆, -, wdM⟩ :=
    nJ.pd4.{u}
  let atS := min aLZ
    (min a9d (min btK (min eap (min eaq ear))))
  have ab8 : 0 < atS :=
    lt_min h₁ (lt_min h₂ (lt_min h₃ (lt_min h₄ (lt_min h₅ h₆))))
  have im5 : atS ≤ 1 / 200 :=
    (min_le_left _ _).trans (cQ.trans (by norm_num))
  refine ⟨atS, ab8, im5, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K epsilon C as9 azi hcompact he₁ he₂ hC₁ hC₂
    he hCD hDC awx
  classical
  have hepsilon : epsilon ≤ aLZ ∧ epsilon ≤ a9d ∧
      epsilon ≤ btK ∧ epsilon ≤ eap ∧ epsilon ≤ eaq ∧
      epsilon ≤ ear := by
    simpa only [atS, le_min_iff] using he
  obtain ⟨hε₁, hε₂, hε₃, hε₄, hε₅, hε₆⟩ := hepsilon
  let H : avV (K.flow.metric 0) := {
    epsilon := epsilon
    epsilon_pos := he₁ ▸ as9.epsilon_pos
    bIU := atS
    cgC := ab8
    ca8 := im5
    aBZ := he
    aan := C
    axN := as9.axN.trans_le hC₁
    X := univ
    bho := isConnected_univ
    vP := range (fun N : amh K 0 epsilon => N.adU)
    caps := {as9, azi}
    cAT := by
      intro x _
      by_cases hx₁ : x ∈ as9.core
      · exact Or.inr ⟨as9, mem_insert _ _, hx₁⟩
      by_cases hx₂ : x ∈ azi.core
      · exact Or.inr ⟨azi, mem_insert_of_mem _ (mem_singleton _), hx₂⟩
      obtain ⟨N, hN⟩ := awx x hx₁ hx₂
      exact Or.inl ⟨N.adU, mem_range_self N, N.bhz.trans hN⟩
    aR8 := by
      rintro N ⟨E, rfl⟩
      exact E.aZU
    aPS := by
      intro D hD
      rcases mem_insert_iff.mp hD with rfl | hD
      · exact he₁
      · exact mem_singleton_iff.mp hD ▸ he₂
    bFU := by
      intro D hD
      rcases mem_insert_iff.mp hD with rfl | hD
      · exact hC₁
      · exact mem_singleton_iff.mp hD ▸ hC₂ }
  obtain ⟨T, b, hT, hshape, -, cW, bPu, in3⟩ :=
    hchain H hε₁ rfl as9 azi (mem_insert _ _)
      (mem_insert_of_mem _ (mem_singleton _)) Subset.rfl hDC hcompact
  letI : CompactSpace M := isCompact_univ_iff.mp hcompact
  have nZ : ((as9.carrier ∪ (T.aeA : Set M)) \ azi.carrier).Nonempty := by
    obtain ⟨x, hx⟩ := as9.aA1
    exact ⟨x, Or.inl (as9.aWy hx),
      fun h => disjoint_left.mp hCD (as9.aUF hx) h⟩
  have kL := oL azi (he₂.trans_le hε₂)
    (as9.carrier ∪ (T.aeA : Set M)) (as9.rO.union T.aeA.isOpen)
    isClosed_frontier.isCompact cW nZ
  obtain ⟨iG, pd8, -, o7⟩ := ajU T (he₁.trans_le hε₃) 0 b hshape ∅
    (empty_subset _)
  rw [← o7] at kL cW bPu in3
  have j6 : as9.j9.carrier ⊆ iG.carrier := by
    rw [o7]
    intro x hx
    exact mem_iUnion.mpr ⟨⟨0, hT.bJc⟩, hT.bPP.symm ▸ hx⟩
  have wdN : as9.carrier ∩ iG.carrier = as9.j9.carrier := by
    apply Subset.antisymm
    · rintro x ⟨hxC, hxT⟩
      rcases as9.b1R ▸ hxC with aj8 | arW
      · exact (disjoint_left.mp bPu aj8 hxT).elim
      · exact arW
    · exact fun _ hx => ⟨as9.aoh hx, j6 hx⟩
  have wdO : ae2 (as9.carrier ∩ iG.carrier) :=
    wdN.symm ▸ as9.j9.fSy
  have hnonempty : (frontier (as9.carrier ∪ iG.carrier)).Nonempty := by
    by_contra hn
    rcases frontier_eq_empty_iff.mp (not_nonempty_iff_eq_empty.mp hn) with hempty | evh
    · obtain ⟨x, hx⟩ := as9.aA1
      have hxU : x ∈ as9.carrier ∪ iG.carrier := Or.inl (as9.aWy hx)
      exact (hempty ▸ hxU : x ∈ (∅ : Set M))
    · obtain ⟨x, hx⟩ := azi.aA1
      have hxU : x ∈ as9.carrier ∪ iG.carrier := evh.symm ▸ mem_univ x
      exact hxU.elim
        (fun h => disjoint_left.mp hDC (azi.aUF hx) h)
        (fun h => disjoint_left.mp in3 (azi.aUF hx) h)
  have in4 : Qh (as9.carrier ∪ iG.carrier ∪ azi.carrier) :=
    kL.symm ▸ hcompact
  have kS : (frontier (as9.carrier ∪ iG.carrier) ∩ azi.carrier).Nonempty := by
    obtain ⟨x, hx⟩ := hnonempty
    exact ⟨x, hx, cW hx⟩
  obtain ⟨wdP⟩ := adq as9 azi (he₂.trans_le hε₄)
    ⟨iG.carrier, iG.rO⟩ iG.cylinder j6 bPu hCD in4 kS
  obtain ⟨side, wdQ, wdR⟩ := cuC as9 azi (he₁.trans_le hε₅)
    iG.carrier iG.cylinder j6 bPu iG.rO hnonempty in4
  have wdS := wdM as9 azi (he₂.trans_le hε₆)
    iG.rO j6 hCD in4
  have wdT : ∃ s ∈ Ioo 0 as9.epsilon⁻¹,
      as9.j9.region s as9.epsilon⁻¹ ⊆ iG.carrier := by
    have hr := inv_pos.mpr as9.epsilon_pos
    exact ⟨as9.epsilon⁻¹ / 2, by constructor <;> linarith,
      (as9.j9.bW9 _ _).trans j6⟩
  let first : baL as9 iG side :=
    ⟨wdO, wdQ, wdT⟩
  let second : baL azi iG (!side) :=
    ⟨wdP, wdR, wdS⟩
  have wdU : ∀ x ∈ iG.carrier,
      ∃ N : amh K 0 epsilon, N.center = x := by
    intro x hx
    exact awx x
      (fun h => disjoint_left.mp bPu (as9.aUF h) hx)
      (fun h => disjoint_left.mp in3 (azi.aUF h) hx)
  have gCM (dTp : auu (K.flow.metric 0) ∅)
      (dTq : dTp.carrier = iG.carrier) (he' : dTp.epsilon = epsilon)
      (wdV : baL as9 dTp false)
      (wdW : baL azi dTp true) :
      ∃ S : dcm K 0 epsilon C,
        S.as9.cap.core = as9.core ∧ S.azi.cap.core = azi.core ∧
        (∀ x : M, x ∉ S.as9.cap.core → x ∉ S.azi.cap.core →
          ∃ N : amh K 0 epsilon, N.center = x) := by
    have b4q : as9.carrier ∪ dTp.carrier ∪ azi.carrier = univ := by
      rw [dTq]
      exact kL
    let A : cgx (K.flow.metric 0) := {
      carrier := univ
      as9 := as9
      azi := azi
      iG := dTp
      fSl := subset_univ _
      fSm := subset_univ _
      iG_subset := subset_univ _
      aCZ_union := b4q.symm
      fSn := hCD.mono_right azi.a3e
      connected := isConnected_univ
      compact := hcompact
      eu1 := wdV
      eR2 := wdW }
    exact ⟨wcC K le_rfl A he₁ he₂ he' hC₁ hC₂
      (fun x hx => wdU x (dTq ▸ hx)) rfl, rfl, rfl, awx⟩
  cases side
  · exact gCM iG rfl (pd8.trans he₁) first second
  · exact gCM iG.in5 rfl (pd8.trans he₁)
      first.in5 second.in5
end PoincareMT.a0P
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.aFB.Positive
theorem paJ
    (P : a6Q.{u}) (lP : imT.{u}) :
    ∃ atS : ℝ, 0 < atS ∧ atS ≤ 1 / 200 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ atS →
        ∃ D R C : ℝ, 1 < D ∧ 4 * D ≤ R ∧ 0 < C ∧
          ∀ {M : Type u} [Qa M]
            [Qe (Qd ℝ (Fin 3)) M]
            [Qg (𝓡 3) ∞ M] [Qf M] [Qi M]
            [T2Space M] [T3Space M] [SecondCountableTopology M] [Qj M]
            (K : oz 3 M),
            ¬ Qh (univ : Set M) → bTx K 0 →
            ∃ (S : RiemannianMetric.aHG (K.flow.metric 0))
              (G : a9e K S epsilon D R),
              S.center ∈ interior (G.inside \ G.b9.adU.carrier) ∧ paK G C := by
  obtain ⟨fSz, imU, bgX⟩ := lP
  obtain ⟨gCL, af6, cQ, hbounds⟩ := v7w P
  let atS := min fSz (min buV gCL)
  have ab8 : 0 < atS :=
    lt_min imU (lt_min jJ8 af6)
  have v7x : atS ≤ fSz := min_le_left _ _
  have v7y : atS ≤ buV :=
    (min_le_right _ _).trans (min_le_left _ _)
  have paL : atS ≤ gCL :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨atS, ab8, paL.trans cQ, ?_⟩
  intro epsilon hepsilon hest
  obtain ⟨D, D₁, hD, _, cg1⟩ := bgX epsilon hepsilon (hest.trans v7x)
  obtain ⟨R, hDR, aMn⟩ := v7z P hepsilon (hest.trans v7y) hD
  obtain ⟨C, hC, hbound⟩ := hbounds R (by linarith)
  refine ⟨D, R, C, hD, hDR, hC, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K amp mo
  let : NoncompactSpace M := ⟨amp⟩
  obtain ⟨S⟩ := RiemannianMetric.jf9
    (K.flow.metric 0) (K.flow.connection 0) (K.complete 0 le_rfl) mo
  have H := cg1 K amp mo S
  obtain ⟨G⟩ := aMn K S H
  exact ⟨S, G, G.v7A (zero_lt_one.trans hD) H.jJ9,
    hbound K S G amp (hest.trans paL)⟩
end PoincareMT.aFB.Positive
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aFB.Positive.a9e
variable {M : Type u} [Qa M]
  [Qe (Qd ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qf M] [Qi M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qj M]
  {K : oz 3 M}
  {S : RiemannianMetric.aHG (K.flow.metric 0)} {epsilon D R : ℝ}
  (G : a9e K S epsilon D R)
theorem v8k (Q : d9 (K.flow.metric 0))
    (aaW : Q.lK = G.b9.adU.lK)
    (ju : ∀ y ∈ Q.carrier,
      y ∈ closure G.inside ↔ (Q.dD y).2 ≤ 0)
    {b : ℝ} (hb : 0 < b) (hbQ : b < Q.epsilon⁻¹) :
    ∃ F : Diffeomorph (𝓡 3) (𝓡 3) M M ∞,
      (∀ x, x ∉ Q.carrier → F x = x) ∧
      (∀ x ∈ Q.carrier,
        x ∈ F '' closure G.inside ↔ (Q.dD x).2 ≤ b) ∧
      F '' G.b9.adU.lK =
        range (fun q : aZ => Q.cO (q, b)) := by
  have hL : 0 < Q.epsilon⁻¹ := inv_pos.mpr Q.epsilon_pos
  obtain ⟨rho, F, jD, nT, hlocal, fSI⟩ :=
    Q.pbs ⟨neg_neg_of_pos hL, hL⟩
      ⟨by linarith, hbQ⟩ hb
  have hmem (x : M) : F x ∈ Q.carrier ↔ x ∈ Q.carrier :=
    F.jKn subset_rfl nT x
  have hclosed (x : M) (hx : x ∈ Q.carrier) :
      x ∈ F '' closure G.inside ↔ (Q.dD x).2 ≤ b := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyQ : y ∈ Q.carrier := (hmem y).mp hx
      have hy0 := (ju y hyQ).mp hy
      have hFy : F y ∈ F '' {x | x ∈ Q.carrier ∧ (Q.dD x).2 ≤ 0} :=
        ⟨y, ⟨hyQ, hy0⟩, rfl⟩
      exact (fSI ▸ hFy).2
    · intro hxb
      have aIa : x ∈ F '' {y | y ∈ Q.carrier ∧ (Q.dD y).2 ≤ 0} :=
        fSI.symm ▸ ⟨hx, hxb⟩
      obtain ⟨y, hy, rfl⟩ := aIa
      exact ⟨y, (ju y hy.1).mpr hy.2, rfl⟩
  refine ⟨F, nT, hclosed, ?_⟩
  rw [← aaW, ← Q.bkT]
  ext x
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    refine ⟨q, ?_⟩
    symm
    simpa only [sub_zero, zero_add] using
      hlocal (q, 0) ⟨mem_univ _, neg_neg_of_pos hL, hL⟩ (by simpa using jD)
  · rintro ⟨q, rfl⟩
    refine ⟨Q.cO (q, 0), mem_range_self q, ?_⟩
    simpa only [sub_zero, zero_add] using
      hlocal (q, 0) ⟨mem_univ _, neg_neg_of_pos hL, hL⟩ (by simpa using jD)
theorem pbq (Q : d9 (K.flow.metric 0))
    (aaW : Q.lK = G.b9.adU.lK)
    (ju : ∀ y ∈ Q.carrier,
      y ∈ closure G.inside ↔ (Q.dD y).2 ≤ 0)
    {b : ℝ} (hb : 0 < b) (hbQ : b < Q.epsilon⁻¹) :
    ∃ F : Diffeomorph (𝓡 3) (𝓡 3) M M ∞,
      F '' G.inside = G.inside ∪ Q.region (-Q.epsilon⁻¹) b ∧
      closure G.inside ⊆ F '' G.inside ∧
      frontier (F '' G.inside) =
        range (fun q : aZ => Q.cO (q, b)) := by
  obtain ⟨F, nT, hclosed, v8l⟩ := G.v8k Q aaW ju hb hbQ
  have cW : frontier (F '' G.inside) =
      range (fun q : aZ => Q.cO (q, b)) := by
    have h := F.toHomeomorph.image_frontier G.inside
    change F '' frontier G.inside = frontier (F '' G.inside) at h
    rw [G.dDi] at h
    exact h.symm.trans v8l
  have hcl : closure (F '' G.inside) = F '' closure G.inside :=
    (F.toHomeomorph.image_closure G.inside).symm
  have hopen : IsOpen (F '' G.inside) := F.toHomeomorph.isOpenMap _ G.cl3
  have fq (x : M) (hx : x ∈ Q.carrier) :
      x ∈ frontier (F '' G.inside) ↔ (Q.dD x).2 = b := by
    rw [cW]
    constructor
    · rintro ⟨q, rfl⟩
      have hdom : (q, b) ∈ Q.acG :=
        ⟨mem_univ _, by linarith [inv_pos.mpr Q.epsilon_pos], hbQ⟩
      rw [Q.aib hdom]
    · intro heq
      refine ⟨(Q.dD x).1, ?_⟩
      rw [← heq]
      exact Q.aif hx
  have lU (x : M) (hx : x ∈ Q.carrier) :
      x ∈ F '' G.inside ↔ (Q.dD x).2 < b := by
    constructor
    · intro hi
      have hle := (hclosed x hx).mp (hcl ▸ subset_closure hi)
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hf := (fq x hx).mpr heq
      exact (hopen.frontier_eq ▸ hf).2 hi
    · intro hlt
      have hc : x ∈ closure (F '' G.inside) := hcl.symm ▸ (hclosed x hx).mpr hlt.le
      by_contra hn
      have hf : x ∈ frontier (F '' G.inside) := hopen.frontier_eq.symm ▸ ⟨hc, hn⟩
      exact hlt.ne ((fq x hx).mp hf)
  have himage : F '' G.inside = G.inside ∪ Q.region (-Q.epsilon⁻¹) b := by
    ext x
    by_cases hx : x ∈ Q.carrier
    · constructor
      · intro hi
        exact Or.inr ⟨hx, (Q.aa3 x hx).2.1, (lU x hx).mp hi⟩
      · intro hi
        apply (lU x hx).mpr
        rcases hi with hi | hi
        · exact ((ju x hx).mp (subset_closure hi)).trans_lt hb
        · exact hi.2.2
    · constructor
      · rintro ⟨y, hy, heq⟩
        have hyx : y = x := F.injective (heq.trans (nT x hx).symm)
        exact Or.inl (hyx ▸ hy)
      · rintro (hi | hi)
        · exact ⟨x, hi, nT x hx⟩
        · exact (hx hi.1).elim
  refine ⟨F, himage, ?_, cW⟩
  intro x hx
  by_cases hi : x ∈ G.inside
  · exact himage.symm ▸ Or.inl hi
  · have jKo : x ∈ G.b9.adU.lK :=
      G.dDi ▸ (G.cl3.frontier_eq.symm ▸ ⟨hx, hi⟩)
    have hxQ := Q.abQ (aaW.symm ▸ jKo)
    apply (lU x hxQ).mpr
    rw [((Q.aDr x).mp (aaW.symm ▸ jKo)).2]
    exact hb
theorem v8i (Q : d9 (K.flow.metric 0))
    (aaW : Q.lK = G.b9.adU.lK)
    (ju : ∀ y ∈ Q.carrier,
      y ∈ closure G.inside ↔ (Q.dD y).2 ≤ 0)
    {b : ℝ} (hb : 0 < b) (hbQ : b < Q.epsilon⁻¹) (p : akp) :
    Nonempty (aRl .euclidean p
      (G.inside ∪ Q.region (-Q.epsilon⁻¹) b)) := by
  obtain ⟨F, hF, _, _⟩ := G.pbq Q aaW ju hb hbQ
  exact hF ▸ G.v8m F p
end PoincareMT.aFB.Positive.a9e
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
theorem aqf.fOR
    {epsilon C A D₀ D : ℝ}
    {E : amR.{u} epsilon C A D₀ D}
    {S : a70 E} (T : aqf S) :
    (T.aeb : Set _) ⊆ S.eQa := by
  intro x hx
  change x ∈ T.iG.carrier at hx
  rw [T.aCZ] at hx
  change x ∈ ⋃ i : {i // i ∈ T.chain.shape.active}, (T.chain.b9 i.1).carrier at hx
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
  obtain ⟨N, hN, aap⟩ := T.chain.selected i.1 i.2
  rw [T.source_eq] at hN
  exact ⟨N, hN, aap.2.2.2.1 ▸ hxi⟩
theorem vjO :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ {epsilon C A D₀ D : ℝ} (E : amR.{u} epsilon C A D₀ D)
        (S : a70 E),
        0 < E.flow.scalar ⟨E.time, E.basepoint⟩ → epsilon ≤ l8 →
        ∀ (T : aqf S) (K : nJ (E.flow.metric E.time)),
          K.epsilon = epsilon → K.aan ≤ C →
          ∀ x ∈ (T.aeb : Set _), x ∈ K.vQ →
            ((T.aeb : Set _) ∩ K.aa4).Nonempty ∧
              Disjoint K.vQ (S.path '' Icc (0 : ℝ) 1) := by
  obtain ⟨l8, hpos, cQ, avZ⟩ :=
    vpe.{u}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon C A D₀ D E S hQ hε T K hepsilon hKC x hxT aj8
  have hxK : x ∈ K.carrier := by
    rw [K.al8] at aj8
    exact aj8.1
  obtain ⟨_, _, _, kO⟩ := avZ E S hQ hε K hepsilon hKC x
    (T.fOR hxT) hxK
  have jC8 : S.path S.lower ∈ (T.aeb : Set _) :=
    T.cmc (left_mem_Icc.mpr S.lower_lt_upper.le)
  have vpf : S.path S.lower ∉ K.vQ := by
    intro nW
    apply disjoint_left.mp kO nW
    exact ⟨S.lower, ⟨S.cRH.le, (S.lower_lt_upper.trans S.cRI).le⟩, rfl⟩
  have hT : IsPreconnected T.iG.carrier := by
    apply isPreconnected_iff_preconnectedSpace.mpr
    exact T.preconnected
  obtain ⟨z, hzT, avH⟩ :=
    hT.fOp hxT aj8 jC8 vpf
  refine ⟨⟨z, hzT, ?_⟩, kO⟩
  simpa only [K.aFw] using avH
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
def aAj (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (k : ℕ) :
    RiemannianMetric 3 (T k).aeb :=
  ag0 (H.aBk k) (T k).aeb
def bCP (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (k : ℕ) :
    aO (H.aAj T k) :=
  Classical.choice (ctC (H.aAj T k))
def aGj (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (k : ℕ) : (T k).aeb :=
  ⟨(H.segment k).path (H.segment k).lower,
    (T k).cmc (left_mem_Icc.mpr (H.segment k).lower_lt_upper.le)⟩
def etG (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (k : ℕ) : (T k).aeb :=
  ⟨(H.segment k).path (H.segment k).upper,
    (T k).cmc (right_mem_Icc.mpr (H.segment k).lower_lt_upper.le)⟩
theorem etH (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (k : ℕ) (x : (T k).aeb) :
    (H.bCP T k).aF x =
      (H.bCQ k).aF (x : _) :=
  c1a (H.aBk k)
    (T k).aeb (H.bCP T k) (H.bCQ k) x
theorem ePX (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (k : ℕ) (x y : (T k).aeb) :
    (H.aAj T k).edist x y ≠ ⊤ := by
  let : PreconnectedSpace (T k).aeb := (T k).preconnected
  exact (H.aAj T k).edist_ne_top x y
theorem vjY (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (k : ℕ) :
    H.aGj T k ∈ baB (H.aAj T k)
      ((4 * max C 2)⁻¹ * epsilon⁻¹ / 8) := by
  obtain ⟨N, _, hepsilon, hcenter, hNV⟩ := (T k).vjL
  have h := H.vjZ k N hepsilon hcenter
    (T k).aeb hNV
  have hp : (⟨N.center,
      hNV (N.abQ N.aay)⟩ : (T k).aeb) =
      H.aGj T k := Subtype.ext hcenter
  simpa only [hp, aAj] using h
theorem vj0 (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (k : ℕ) :
    (H.aAj T k).edist (H.aGj T k) (H.etG T k) <
      ENNReal.ofReal (A + 2 * bhq epsilon C) := by
  rw [aAj, a2Z]
  have abf := (H.segment k).byp.mono
    (Icc_subset_Icc (H.segment k).cRH.le (H.segment k).cRI.le)
  exact (bIS (H.aBk k)
    (H.segment k).lower_lt_upper.le abf (T k).cmc).trans_lt
      (H.oTO k)
theorem oTT (H : adv E)
    (T : ∀ k, aqf (H.segment k)) :
    Tendsto (fun k => (H.bCP T k).aF (H.etG T k))
      atTop atTop := by
  simpa only [etH, etG] using H.lpF
end adv
theorem vj1 :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)} (H : adv E)
        (T : ∀ k, aqf (H.segment k)), epsilon ≤ l8 →
        let r₀ := (4 * max C 2)⁻¹ * epsilon⁻¹ / 8
        0 < r₀ ∧ ∀ k (x : (T k).aeb),
          x ∈ (H.aAj T k).ball (H.aGj T k) r₀ →
            (H.bCP T k).aF x ≤ 32 * (max C 2) ^ 2 := by
  obtain ⟨l8, hpos, cQ, h⟩ := vj2.{u}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon C A E H T hbound
  obtain ⟨hr, z5⟩ := h H hbound
  refine ⟨hr, ?_⟩
  intro k x hx
  obtain ⟨N, _, hcenter, _, _, hscalar⟩ := z5 k
  rw [H.etH]
  apply hscalar x
  apply subset_closure
  change (H.aBk k).edist N.center (x : _) < _
  rw [hcenter]
  have hle := RiemannianMetric.bqQ (H.aBk k)
    ((T k).aeb : Set _) ((H.aGj T k : (T k).aeb) : _) (x : _)
  rw [← a2Z] at hle
  exact hle.trans_lt hx
end PoincareMT.nF
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
open PoincareMT.d9
theorem voL :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧
      ∀ {epsilon C A D₀ D : ℝ}
        {E : amR.{u} epsilon C A D₀ D}
        (S : a70 E),
        0 < E.flow.scalar ⟨E.time, E.basepoint⟩ → epsilon ≤ l8 →
        ∀ T : aqf S,
        ∀ i : ℤ, i ∈ T.chain.shape.active →
        ∀ x : (E.flow.slice E.time).carrier,
          x ∈ (T.chain.b9 i).carrier →
          ∃ v ∈ Icc (0 : ℝ) 1,
            S.path v ∈ (T.chain.b9 i).carrier ∧
            ((T.chain.b9 i).dD (S.path v)).2 =
              ((T.chain.b9 i).dD x).2 ∧
            ∃ c ∈ Ioo (0 : ℝ) 1, ∃ d ∈ Ioo (0 : ℝ) 1,
              v ∈ Icc c d ∧
              MapsTo S.path (Icc c d) (T.chain.b9 i).carrier ∧
              MapsTo S.path (Icc (min v ((T.list.node i).1))
                (max v ((T.list.node i).1))) (T.chain.b9 i).carrier ∧
            adk (E.flow.metric E.time)
              (T.chain.b9 i).carrier x (S.path v) ≤
              ENNReal.ofReal ((T.chain.b9 i).scale *
                Real.sqrt (1 + epsilon) * Real.sqrt 2 * (Real.pi + 1)) := by
  obtain ⟨aLY, aja, a2H, wD⟩ :=
    etF.{u}
  obtain ⟨cIl, hEpos, dbq, j6⟩ :=
    jDj.{u}
  refine ⟨min (1 / 1000 : ℝ) (min aLY cIl),
    lt_min (by norm_num) (lt_min aja hEpos),
    min_le_left _ _, ?_⟩
  intro epsilon C A D₀ D E S hQ cQ T i hi x hx
  have bXb : epsilon ≤ (1 / 1000 : ℝ) :=
    cQ.trans (min_le_left _ _)
  have cz0 : epsilon ≤ aLY :=
    cQ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have eKH : epsilon ≤ cIl :=
    cQ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hiL : i ∈ T.list.active := by
    rw [T.fOP] at hi
    change 0 ≤ i ∧ i ≤ (T.list.nodes.length : ℤ) - 1 at hi ⊢
    exact hi
  have oVx : T.chain.b9 i = (T.list.node i).2 := by
    rw [T.ePW]
    exact T.list.etE i
  obtain ⟨N, hN, atG, hcenter⟩ := T.list.gyX hiL
  have oVy : (T.chain.b9 i).carrier ⊆ N.carrier := by
    rw [oVx]
    rcases atG with atG | atG
    · intro y hy
      simpa only [atG] using hy
    · intro y hy
      simpa only [atG, bkQ] using hy
  have vpp : (T.chain.b9 i).carrier ⊆ S.aGk.carrier := by
    have hU := (wD E S hQ cz0).2.1
    exact fun y hy => hU ⟨N, hN, oVy hy⟩
  have lrc : (T.chain.b9 i).carrier ⊆ S.eQa := by
    intro y hy
    exact ⟨N, hN, oVy hy⟩
  have hε : (T.chain.b9 i).epsilon ≤ (1 / 1000 : ℝ) := by
    rw [T.chain.aaX i hi]
    exact bXb
  have htime := T.list.dRB hiL
  have ht0 : (0 : ℝ) < (T.list.node i).1 :=
    S.cRH.trans_le htime.1
  have ht1 : (T.list.node i).1 < 1 :=
    htime.2.trans_lt S.cRI
  have bdS : S.path (T.list.node i).1 = (T.chain.b9 i).center := by
    rw [oVx]
    exact T.list.fhp hiL
  have vpq : S.path 0 ∉ (T.chain.b9 i).carrier := by
    intro hmem
    exact (j6 E S hQ eKH).1 (lrc hmem)
  have vpr : S.path 1 ∉ (T.chain.b9 i).carrier := by
    intro hmem
    exact (j6 E S hQ eKH).2 (lrc hmem)
  obtain ⟨c, hc, d, hd, v, hv, oVz, hlocal, oW, hdist⟩ :=
    vps (T.chain.b9 i) hε vpp
      ht0 ht1 S.byp S.aGk.cmc
      S.aGk.minimizing bdS vpq vpr hx
  refine ⟨v, ⟨?_, ?_⟩, oVz hv, oW, ?_⟩
  · exact (lt_of_lt_of_le hc.1 hv.1).le
  · exact (le_trans hv.2 hd.2.le)
  · refine ⟨c, ⟨hc.1, hc.2.trans ht1⟩, d, ⟨ht0.trans hd.1, hd.2⟩, ?_⟩
    refine ⟨hv, oVz, hlocal, ?_⟩
    simpa only [T.chain.aaX i hi] using hdist
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem xqG
    (P : alX.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants) (hp : S.avL p)
    {T K D : ℝ} (hT : 0 ≤ T) (hK : 0 < K) (hD : 0 ≤ D) :
    ∃ Q0 : ℝ, 0 < Q0 ∧ 64 * (T + 1) ≤ Q0 ∧
      ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
        ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          O.H ≤ wO (p.i + 1) →
        ∀ _prior : apF p F O,
          ayj F → ai7 F →
          aJk p F O nO cutoff →
          (∀ s ∈ abg O ∩ aOG p,
            F.parameters.delta s ≤ cutoff) →
        ∀ {base Q : ℝ}, base ∈ Ico (wO p.i) O.H → Q0 ≤ Q →
          nO⁻¹ ^ 2 ≤ Q →
          apl F (abg O ∩ Iio base) nO →
        ∀ (C : l5.{u}) {U : Set C.carrier} (_hU : IsOpen U)
          {a : ℝ} (ha : a ∈ Ico (-T) 0),
        ∀ E : rJ F C base Q (Icc a 0) U,
          (∀ s (hs : s ∈ Icc a 0), ∀ x ∈ U,
            (F.connection (base + s / Q)).aF (E.forward s hs x) ≤ K * Q) →
          let bottom : a ∈ Icc a 0 := ⟨le_rfl, ha.2.le⟩
          let zero : (0 : ℝ) ∈ Icc a 0 := ⟨ha.2.le, le_rfl⟩
          let t := base + a / Q
          ∀ (aAm : t ∈ F.lG), ∀ [Nonempty (F.slice t).carrier],
          ∀ (i : Fin (F.event t aAm).w6) (contact : C.carrier),
            contact ∈ U → E.forward a bottom contact ∈ ((F.event t aAm).caps i).carrier →
            (∀ x ∈ U, (F.metric t).edist (E.forward a bottom contact)
              (E.forward a bottom x) ≤ ENNReal.ofReal (D / Real.sqrt Q)) →
            ∀ y ∈ U,
              (F.connection (base + 0 / Q)).aF (E.forward 0 zero y) = Q →
              ajR F (base + 0 / Q) (E.forward 0 zero y)
                F.parameters.epsilon F.parameters.C := by
  obtain ⟨azj, aIQ, aI8, a4a, exd, er0, b0t, radii⟩ :=
    xRo P.towI S p hp hT hK hD
  have hR : 0 < aI8 := by linarith [S.n5.s9.radius_pos]
  obtain ⟨Ac, exf, Qc, _hAc, _hRAc, exg, fXV, hQc, compact⟩ :=
    xEH P S B p hp
      (exd.trans er0) (by positivity : 0 < 2 * aI8)
  obtain ⟨A, cTo, iwI, hRA, _hA, cSW, _hetaIHalf, factory⟩ := radii Ac
  let eta := min cTo exf
  have jh : 0 < eta := lt_min cSW exg
  have auU : eta ≤ 1 / 1000 := (min_le_right _ _).trans fXV
  refine ⟨max (64 * (T + 1)) Qc, hQc.trans_le (le_max_right _ _), le_max_left _ _, ?_⟩
  intro nO aqL akr
  obtain ⟨cCh, dE1, iwJ, included⟩ :=
    factory eta jh (min_le_left _ _) nO aqL akr
  obtain ⟨dqn, cOy, _hdeltaCLast, transfer⟩ :=
    compact A iwI.le eta jh (min_le_right _ _) nO aqL akr
  refine ⟨min cCh dqn, lt_min dE1 cOy,
    (min_le_left _ _).trans iwJ, ?_⟩
  intro F O hH prior aGd ab5 next overlap base Q hBase aAE
    aN1 auz C U hU a ha E etI
  dsimp only
  intro aAm hn i contact kS hcap azo y hy jg
  obtain ⟨hd, iwK, closed, initial, comparison, fnm, captured,
    _included, top⟩ := included F O hH prior aGd ab5
      (next.bwg (min_le_left _ _))
      (fun s hs => (overlap s hs).trans (min_le_left _ _)) hBase
      ((le_max_left _ _).trans aAE) auz C hU ha E etI
      aAm i contact kS hcap azo
  let t := base + a / Q
  let d := (base - t) / (F.parameters.h t) ^ 2
  have hzero : (0 : ℝ) ∈ Icc 0 d := ⟨le_rfl, hd.le⟩
  have htop : d ∈ Icc 0 d := ⟨hd.le, le_rfl⟩
  let zero : (0 : ℝ) ∈ Icc a 0 := ⟨ha.2.le, le_rfl⟩
  obtain ⟨z, _hz, hzy, eU9⟩ := iwE
    hR hRA.le jh auU closed initial comparison hzero
      (fnm hzero) (captured y hy)
  have z5 : F.n5 = S.n5 := by
    rw [prior.alW, hp.ayk]
    exact S.brb
  have hzR : S.n5.metric.edist 0 z ≤ ENNReal.ofReal (2 * aI8) := by
    simpa only [z5] using eU9
  have hh : 0 < F.parameters.h t :=
    F.parameters.h_pos t (F.ao7 (F.aiI aAm))
  have lB : t + d / ((F.parameters.h t)⁻¹ ^ 2) = base := by
    rw [dTP]
    dsimp only [d]
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hh).ne']
    ring
  have hpoint : (⟨t + d / ((F.parameters.h t)⁻¹ ^ 2),
      closed.forward d htop (initial.chart z)⟩ : Σ s, (F.slice s).carrier) =
        ⟨base + 0 / Q, E.forward 0 zero y⟩ := by
    apply Sigma.ext (lB.trans (by simp))
    rw [hzy]
    exact top htop zero y hy
  let cCt (w : Σ s, (F.slice s).carrier) : Prop :=
    w.1 ∈ Ico (wO p.i) O.H →
    Qc ≤ (F.connection w.1).aF w.2 →
    nO⁻¹ ^ 2 ≤ (F.connection w.1).aF w.2 →
    apl F (abg O ∩ Iio w.1) nO →
    ajR F w.1 w.2 S.setup.epsilon S.setup.C
  have adh : cCt ⟨t + d / ((F.parameters.h t)⁻¹ ^ 2),
      closed.forward d htop (initial.chart z)⟩ :=
    transfer F O hH prior aGd ab5 (next.bwg (min_le_right _ _))
      (fun s hs => (overlap s hs).trans (min_le_right _ _)) t aAm i (Icc 0 d)
      closed initial comparison hzero (fnm hzero) hh d htop
      ⟨hd.le, iwK.le⟩ (Subset.refl _) z hzR
  have eVa : cCt ⟨base + 0 / Q, E.forward 0 zero y⟩ :=
    (congrArg cCt hpoint).mp adh
  have dUM : ajR F (base + 0 / Q) (E.forward 0 zero y)
      S.setup.epsilon S.setup.C := by
    apply eVa
    · simpa only [zero_div, add_zero] using hBase
    · simpa only [jg] using (le_max_right (64 * (T + 1)) Qc).trans aAE
    · simpa only [jg] using aN1
    · simpa only [zero_div, add_zero] using auz
  have oQ : F.parameters.epsilon = S.setup.epsilon := by rw [prior.aaX, hp.ayk]
  have hC : F.parameters.C = S.setup.C := by rw [prior.C_eq, hp.ayk]
  simpa only [oQ, hC] using dUM
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Topology ENNReal
universe u
namespace PoincareMT.je
theorem xqR
    (F : ℕ → kW.{u}) (W : ∀ n, al9 (F n))
    (H : ∀ n, apc (W n)) (base : ℕ → ℝ)
    (ht : ∀ n, base n ∈ (H n).generalized.interval)
    (x : ∀ n, ((H n).generalized.slice (base n)).carrier)
    (al4 : ∀ n, 0 < ((F n).connection (base n)).aF
      ((H n).history.forward (base n) (ht n) (x n)))
    (alf : Tendsto (fun n => ((F n).connection (base n)).aF
      ((H n).history.forward (base n) (ht n) (x n))) atTop atTop)
    (duration : ℕ → ℝ) (ddv : ∀ m, 0 < duration m)
    (sigma : ℕ → ℕ) (oO : StrictMono sigma) (K : ℝ) :
    let V := aDa F W H base ht x al4 alf
    (∀ (rho : ℕ → ℕ) (jD : StrictMono rho) (m : ℕ),
      (∀ a : ℝ, 0 < a → ∀ᶠ k in atTop,
        ∀ z ∈ ((F (rho k)).metric (base (rho k))).ball
            ((H (rho k)).history.forward (base (rho k)) (ht (rho k)) (x (rho k)))
            (a / Real.sqrt (V.scale (rho k))),
          ((F (rho k)).connection (base (rho k))).aF z ≤
            (2 * ((m : ℝ) + 1)) * V.scale (rho k)) →
      cu5 (bJA V rho jD)
        (duration m / 2)) →
    (∀ a : ℝ, 0 < a → ∀ᶠ k in atTop,
      ∀ z ∈ ((F (sigma k)).metric (base (sigma k))).ball
          ((H (sigma k)).history.forward (base (sigma k)) (ht (sigma k)) (x (sigma k)))
          (a / Real.sqrt (V.scale (sigma k))),
        ((F (sigma k)).connection (base (sigma k))).aF z ≤
          (2 * K) * V.scale (sigma k)) →
    ∃ delta : ℝ, 0 < delta ∧
      cu5 (bJA V sigma oO) delta := by
  intro V budget ceiling
  obtain ⟨m, hm⟩ := exists_nat_ge K
  refine ⟨duration m / 2, half_pos (ddv m), budget sigma oO m ?_⟩
  intro a ha
  filter_upwards [ceiling a ha] with k hk
  intro z hz
  exact (hk z hz).trans (mul_le_mul_of_nonneg_right
    (by linarith : 2 * K ≤ 2 * ((m : ℝ) + 1)) (V.aez (sigma k)).le)
theorem xqS
    (P : alX.{u}) (V : aew.{u})
    {delta : ℝ} (hdelta : 0 < delta) (abC : cu5 V delta)
    (hcompact : bT0 V)
    (z9 : ∃ rho v : ℝ, 0 < rho ∧ 0 < v ∧ ∀ᶠ k in atTop,
      ENNReal.ofReal (v / (Real.sqrt (V.scale k)) ^ 3) ≤
        m7 ((V.flow k).metric (V.base k).1) (V.aj2 k rho)) :
    ∃ (sigma : ℕ → ℕ) (oO : StrictMono sigma),
      let D := bJA V sigma oO
      fmS D ∧
        ddw D (cTm D) ∧
        (∀ (rho : ℕ → ℕ) (jD : StrictMono rho) (pFV : ℝ≥0∞),
          ddw (bJA D rho jD) pFV →
          pFV ≤ cTm D) ∧
        Nonempty (ab9 D
          (acV (cTm D))) := by
  obtain ⟨sigma, oO, hdec⟩ := xqT V
  let D := bJA V sigma oO
  have lWv : cu5 D delta :=
    pFW abC oO
  have bBP : bT0 D :=
    xqU hcompact oO
  have eS6 : ∃ rho v : ℝ, 0 < rho ∧ 0 < v ∧ ∀ᶠ k in atTop,
      ENNReal.ofReal (v / (Real.sqrt (D.scale k)) ^ 3) ≤
        m7 ((D.flow k).metric (D.base k).1) (D.aj2 k rho) := by
    obtain ⟨rho, v, jD, hv, hc⟩ := z9
    exact ⟨rho, v, jD, hv, oO.tendsto_atTop.eventually hc⟩
  have controls := xqV D hdelta lWv bBP eS6
  exact ⟨sigma, oO, hdec, controls,
    fun _ jD _ C => xqW hdec jD C,
    P.lVk D (cTm D) controls⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aaz
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem pWp :
    ∀ {M : Type u} [Qa M]
        [Qe (Qd ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qf M] [Qi M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ 1 / 200 → (∀ i ∈ C.shape.active, (C.b9 i).IsSeparating) →
        ∃ D : Diffeomorph CylModel (𝓡 3) e8 C.aeA ∞,
        ∃ j ∈ C.shape.active, ∃ c ∈ Ioo (-ε⁻¹) ε⁻¹,
          range (fun q : aZ => (D (q, 0) : M)) =
            range (fun q : aZ => (C.b9 j).cO (q, c)) := by
  intro M _ _ _ _ _ _ _ g ε C hε hsep
  have hεpos : 0 < ε := by
    obtain ⟨i, hi⟩ := C.aBj
    exact C.aaX i hi ▸ (C.b9 i).epsilon_pos
  have hzero : (0 : ℝ) ∈ Ioo (-ε⁻¹) ε⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr hεpos), inv_pos.mpr hεpos⟩
  cases hshape : C.shape with
  | finite a b => simpa only [hshape] using ycg C hε a b hshape
  | forward a =>
    obtain ⟨D, r, hr, hlocal, _⟩ := pWq C hε hsep a hshape
    refine ⟨D, a, by change a ≤ a; exact le_rfl, 0, hzero, ?_⟩
    congr 1
    funext q
    exact hlocal (q, 0) (by simpa only [abs_zero] using hr)
  | backward b =>
    obtain ⟨D, r, hr, hlocal, _⟩ := pWr C hε b hshape
    refine ⟨D, b, by change b ≤ b; exact le_rfl, 0, hzero, ?_⟩
    congr 1
    funext q
    simpa only [neg_zero] using hlocal (q, 0) (by simpa only [abs_zero] using hr)
  | aD7 =>
    obtain ⟨D, asP⟩ := ych C hε hsep hshape 0
    exact ⟨D, 0, by trivial, 0, hzero,
      asP.trans (C.b9 0).bkT.symm⟩
end PoincareMT.aaz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aEd
private theorem gIV
    {M : Type*} [Qa M] [LocallyConnectedSpace M]
    {S : Set M} (hS : IsClosed S) {p : M} (hp : p ∈ Sᶜ) :
    frontier (connectedComponentIn Sᶜ p) ⊆ S := by
  intro x hx
  by_contra hxS
  have hmem : (⟨x, hxS⟩ : ↥(Sᶜ)) ∈ connectedComponent (⟨p, hp⟩ : ↥(Sᶜ)) := by
    rw [← (isClosed_connectedComponent (x := (⟨p, hp⟩ : ↥(Sᶜ)))).closure_eq]
    apply closure_subtype.mpr
    rw [← connectedComponentIn_eq_image hp]
    exact hx.1
  have hxC : x ∈ connectedComponentIn Sᶜ p := by
    rw [connectedComponentIn_eq_image hp]
    exact ⟨⟨x, hxS⟩, hmem, rfl⟩
  exact hx.2 ((hS.isOpen_compl.connectedComponentIn).interior_eq.symm ▸ hxC)
end PoincareMT.aEd
namespace PoincareMT.d9
variable {M : Type u} [Qa M]
  [Qe (Qd ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qf M] [Qi M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem pO2 (N : d9 g) (hN : N.IsSeparating)
    {p q : M} (hp : p ∈ N.region (-N.epsilon⁻¹) 0)
    (hq : q ∈ N.region 0 N.epsilon⁻¹) :
    let A := connectedComponentIn N.lKᶜ p
    let B := connectedComponentIn N.lKᶜ q
    IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧ Disjoint A B ∧
      N.region (-N.epsilon⁻¹) 0 ⊆ A ∧ N.region 0 N.epsilon⁻¹ ⊆ B ∧
      frontier (closure A) = N.lK ∧ frontier (closure B) = N.lK ∧
      (interior (closure A)).Nonempty ∧ (interior (closure B)).Nonempty := by
  dsimp only
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  let A := connectedComponentIn N.lKᶜ p
  let B := connectedComponentIn N.lKᶜ q
  have jWj : N.region (-N.epsilon⁻¹) 0 ⊆ N.lKᶜ := by
    intro x hx hxS
    exact disjoint_left.mp (N.ca3 _ _ (Or.inl le_rfl)) hxS hx
  have jWk : N.region 0 N.epsilon⁻¹ ⊆ N.lKᶜ := by
    intro x hx hxS
    exact disjoint_left.mp (N.ca3 _ _ (Or.inr le_rfl)) hxS hx
  have hi := inv_pos.mpr N.epsilon_pos
  have hneg : N.region (-N.epsilon⁻¹) 0 ⊆ A :=
    (N.aXh le_rfl hi.le (neg_lt_zero.mpr hi)).isPreconnected.subset_connectedComponentIn
      hp jWj
  have hpos : N.region 0 N.epsilon⁻¹ ⊆ B :=
    (N.aXh (neg_nonpos.mpr hi.le) le_rfl hi).isPreconnected.subset_connectedComponentIn
      hq jWk
  have hpA : p ∈ A := mem_connectedComponentIn (jWj hp)
  have hqB : q ∈ B := mem_connectedComponentIn (jWk hq)
  have hAo : IsOpen A := N.cl2.isOpen_compl.connectedComponentIn
  have hBo : IsOpen B := N.cl2.isOpen_compl.connectedComponentIn
  have hAc : IsConnected A := isConnected_connectedComponentIn_iff.mpr (jWj hp)
  have hBc : IsConnected B := isConnected_connectedComponentIn_iff.mpr (jWk hq)
  have hAC : A ⊆ connectedComponent N.center := by
    rw [connectedComponent_eq (N.bhJ hp.1)]
    exact hAc.isPreconnected.subset_connectedComponent hpA
  have hAB : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hxA hxB
    have heq : A = B := (connectedComponentIn_eq hxA).trans (connectedComponentIn_eq hxB).symm
    apply N.fnR hN hAc.isPreconnected hAC
      (disjoint_left.mpr fun y hy => connectedComponentIn_subset _ _ hy)
    exact ⟨⟨p, hpA, hp⟩, ⟨q, heq.symm ▸ hqB, hq⟩⟩
  have l4b : N.lK ⊆ closure (N.region (-N.epsilon⁻¹) 0) := by
    rw [← N.fkp, ← N.gDr]
    rintro x ⟨y, rfl⟩
    exact Poincare.Topology.gx0 hi N.coordinate y
  have aAO : N.lK ⊆ closure (N.region 0 N.epsilon⁻¹) := by
    rw [← N.fkp, ← N.gDs]
    rintro x ⟨y, rfl⟩
    exact Poincare.Topology.gx1 hi N.coordinate y
  have hSA : N.lK ⊆ closure A := l4b.trans (closure_mono hneg)
  have hSB : N.lK ⊆ closure B := aAO.trans (closure_mono hpos)
  have cW {C D : Set M} {r : M} (hC : C = connectedComponentIn N.lKᶜ r)
      (hr : r ∈ N.lKᶜ) (hDo : IsOpen D) (hCD : Disjoint C D)
      (hSC : N.lK ⊆ closure C) (hSD : N.lK ⊆ closure D) :
      frontier (closure C) = N.lK := by
    apply Subset.antisymm
    · apply frontier_closure_subset.trans
      rw [hC]
      exact aEd.gIV N.cl2 hr
    · intro x hx
      rw [frontier_eq_closure_inter_closure, closure_closure]
      refine ⟨hSC hx, closure_mono ?_ (hSD hx)⟩
      exact (hCD.closure_left hDo).symm.subset_compl_right
  refine ⟨hAo, hBo, hAc, hBc, hAB, hneg, hpos,
    cW rfl (jWj hp) hBo hAB hSA hSB,
    cW rfl (jWk hq) hAo hAB.symm hSB hSA, ?_, ?_⟩
  · exact ⟨p, hAo.subset_interior_iff.mpr subset_closure hpA⟩
  · exact ⟨q, hBo.subset_interior_iff.mpr subset_closure hqB⟩
end PoincareMT.d9
namespace PoincareMT.apt
end PoincareMT.apt
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nJ
theorem x0g :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qe (Qd ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qf M] [Qi M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {X : Set M},
        ∀ (C : nJ g) (iG : auu g X),
          C.epsilon ≤ ε₀ → iG.epsilon ≤ ε₀ → ¬ C.carrier ⊆ iG.carrier := by
  obtain ⟨ε₁, hε₁, cQ, sO⟩ :=
    d9.pSd.{u}
  obtain ⟨ε₂, hε₂, _, aeF⟩ :=
    d9.l4v.{u}
  obtain ⟨ε₃, hε₃, _, hchain⟩ :=
    aaz.pRF.{u}
  obtain ⟨ε₄, hε₄, _, aAc⟩ :=
    aaz.xZK.{u}
  refine ⟨min ε₁ (min ε₂ (min ε₃ ε₄)), lt_min hε₁ (lt_min hε₂ (lt_min hε₃ hε₄)),
    (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g X C iG hC ajU hsub
  have hCs : C.epsilon ≤ ε₁ ∧ C.epsilon ≤ ε₂ ∧ C.epsilon ≤ ε₃ ∧ C.epsilon ≤ ε₄ := by
    simpa only [le_min_iff] using hC
  have hTs : iG.epsilon ≤ ε₁ ∧ iG.epsilon ≤ ε₂ ∧
      iG.epsilon ≤ ε₃ ∧ iG.epsilon ≤ ε₄ := by
    simpa only [le_min_iff] using ajU
  let B := iG.chain
  have hBU : (B.aeA : Set M) = iG.carrier := iG.aCZ_chain_union.symm
  have ach (i : ℤ) (hi : i ∈ B.shape.active) : (B.b9 i).carrier ⊆ B.aeA :=
    fun _ hx => mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩
  have hcap : C.carrier ⊆ (B.aeA : Set M) := hsub.trans hBU.symm.subset
  have hcenter : C.tZ.center ∈ (B.aeA : Set M) :=
    hcap (C.aEz
      (C.tZ.abQ C.tZ.aay))
  obtain ⟨⟨i, hi⟩, hci⟩ := mem_iUnion.mp hcenter
  have hiε := B.aaX i hi
  let a := ((B.b9 i).dD C.tZ.center).2
  have ha : a ∈ Ioo (-(B.b9 i).epsilon⁻¹) (B.b9 i).epsilon⁻¹ :=
    ((B.b9 i).aa3 C.tZ.center hci).2
  have aRG : ∀ q : aZ,
      (B.b9 i).cO (q, a) ∈ C.tZ.carrier :=
    sO (B.b9 i) C.tZ (hiε.trans_le hTs.1)
      (C.aA0.trans_le (hCs.1.trans cQ)) hci
  obtain ⟨e, L, _, hLU, a4o, ddS, heS⟩ :=
    aeF C.tZ (B.b9 i)
      (C.aA0.trans_le hCs.2.1) (hiε.trans_le hTs.2.1) ha aRG
  have ec4 : L ⊆ (B.aeA : Set M) :=
    hLU.trans (union_subset (C.aEz.trans hcap) (ach i hi))
  have heU : e '' (B.aeA : Set M) = B.aeA :=
    aEd.fn5 e
      (fun x hx => a4o x (fun h => hx (ec4 h)))
  have izm : (B.b9 i).IsSeparating :=
    ((B.b9 i).dqT C.tZ e ddS heS).mpr
      C.gI4
  have izn : ∀ j ∈ B.shape.active, (B.b9 j).IsSeparating := by
    intro j hj
    obtain ⟨f, _, _, _, _, _, hfS⟩ := hchain B hTs.2.2.1 i hi j hj
    have hfcomp : f '' connectedComponent (B.b9 i).center =
        connectedComponent (B.b9 j).center := by
      have himage := f.image_connectedComponentIn (s := univ)
        (x := (B.b9 i).center) (mem_univ _)
      simp only [image_univ, f.surjective.range_eq, connectedComponentIn_univ] at himage
      apply himage.trans
      apply Eq.symm
      apply connectedComponent_eq
      apply (B.b9 j).bhJ
      apply (B.b9 j).abQ
      rw [← hfS]
      exact mem_image_of_mem f (B.b9 i).aay
    exact ((B.b9 i).dqT (B.b9 j) f hfcomp hfS).mp
      izm
  have lP : e.symm '' C.vQ ⊆ (B.aeA : Set M) := by
    have yQ : e.symm '' (B.aeA : Set M) = B.aeA := by
      exact (congrArg (fun S => e.symm '' S) heU).symm.trans (e.symm_image_image _)
    rw [← yQ]
    exact image_mono (C.a3e.trans hcap)
  have cW : frontier (e.symm '' C.vQ) = (B.b9 i).lK := by
    rw [← e.symm.image_frontier, C.aFw,
      C.ar5, ← heS]
    exact e.symm_image_image _
  have hint : (interior (e.symm '' C.vQ)).Nonempty := by
    rw [← e.symm.image_interior, ← C.ar6]
    exact C.aA1.image e.symm
  exact aAc B hTs.2.2.2 izn i hi _ lP cW hint
    (C.aCB.image e.symm.continuous)
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem lPq
    {n : ℕ} {M : Type u} [Qa M]
    [Qe (Qd ℝ (Fin n)) M]
    [Qg (𝓡 n) ∞ M] [Qf M] [Qi M]
    [T2Space M] [T3Space M] [SecondCountableTopology M] [Qj M]
    (K : oz n M) : agf K := by
  obtain ⟨D⟩ := jQb n aXQ
    eT5 (cIH n)
  have hzero : (0 : ℝ) ∈ Set.Iic 0 := show (0 : ℝ) ≤ 0 from le_rfl
  have ko (R : ℝ) : Set.Icc (0 - R) 0 ⊆ Set.Iic 0 :=
    fun _ ht => ht.2
  have acn (R : ℝ) :
      azg K.flow (Set.Icc (0 - R) 0) := by
    obtain ⟨C, hC, hbound⟩ := (D.structural M K).pvG 0 le_rfl
    exact ⟨fun t ht => K.complete t ht.2,
      C, hC.le, fun t ht x => hbound t ht.2 x⟩
  refine {
    structural := ⟨D⟩
    cY1 := eT5
    dEa := ?_
    wWv := ?_
    bmG := ?_
    cAZ := ?_
  }
  · intro T' T _ _ H
    exact flA H
  · intro R hR
    exact jP9 K.flow 0 R hzero hR
      (ko R) (acn R)
  · intro R hR
    exact pvH K.flow 0 R hzero hR
      (ko R) (acn R)
  · intro R hR
    exact wWw K.flow 0 R hzero hR
      (ko R) (acn R)
theorem pvI (n : ℕ) :
    lPs.{u} n := by
  apply wWx n
  intro M _ _ _ _ _ _ _ _ _ K
  exact lPq K
theorem gF2
    {N : Type u} [Qa N]
    [Qe (Qd ℝ (Fin 2)) N]
    [Qg (𝓡 2) ∞ N] [Qf N] [Qi N]
    [T2Space N] [T3Space N] [SecondCountableTopology N] [Qj N] :
    fl3 (M := N) := by
  refine ⟨?_, ?_⟩
  · intro T' T _ _ H
    exact flA H
  · intro K S
    exact (pvI 2).limits N K S
theorem pvD :
    byO.{u} := by
  refine {
    dpJ := wWn
    curvature := aXQ
    cY1 := eT5
    dEa := ?_
    m18 := pvI 3
    jQc := ?_
  }
  · intro n T' T _ _ H
    exact flA H
  · apply wWo
    intro N _ _ _ _ _ _ _ _ _
    exact gF2 (N := N)
theorem wWs
    {M : Type u} [Qa M]
    [Qe (Qd ℝ (Fin 3)) M]
    [Qg (𝓡 3) ∞ M] [Qf M] [Qi M]
    [T2Space M] [T3Space M] [SecondCountableTopology M] [Qj M] :
    lPt (M := M) :=
  pvC pvD
end PoincareMT
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.agj
theorem lRc
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀) {s t : ℝ}
    (hs : 0 < s) (hst : s < t) (ht : t < 1) (x : cZ) :
    (E.flow.connection s).aF x * s ≤
      (E.flow.connection t).aF x * t := by
  have hsub : Ioo (0 : ℝ) 1 ⊆ Ico 0 E.flow.base.lifetime := by
    intro u hu
    exact ⟨hu.1.le, E.aNY.symm ▸ hu.2⟩
  let F := Poincare.Geometry.bY.ad8.asr E.flow.base.flow hsub
    ordConnected_Ioo ⟨1 / 3, by norm_num, 2 / 3, by norm_num, by norm_num⟩
  have hcomplete (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : mC (F.metric u) :=
    E.complete u (hsub hu)
  have yZ (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) (y : cZ) :
      (F.connection u).aaO y :=
    (F.connection u).jQW
      (P.acO 3 cZ _ _) y (E.bk5 u (hsub hu) y)
  have hbounded (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ y : cZ,
        (F.connection u).bEA K y := by
    obtain ⟨K, hK, hb⟩ := E.flow.base.bf1 u hu.1.le (hsub hu).2
    refine ⟨K, hK, fun y => ?_⟩
    exact (F.connection u).w3h y
      ((le_abs_self _).trans (hb u ⟨hu.1.le, le_rfl⟩ y))
  have h := (lGO P).phk
    3 cZ 0 1 s t hs hst ht F hcomplete yZ hbounded
    (fun _ => x) contMDiffOn_const x x rfl rfl
  have zQ : b1W F (fun _ => x) s t = 0 := by
    unfold b1W
    simp only [mfderiv_const, zero_apply, map_zero,
      intervalIntegral.integral_zero]
  change (F.connection s).aF x * s ≤ (F.connection t).aF x * t
  simpa only [zQ, zero_div, neg_zero, Real.exp_zero, mul_one, sub_zero] using h
theorem w3i
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀) :
    ∃ b : ℝ, 0 < b ∧ ∀ t ∈ Ico 0 E.flow.base.lifetime, ∀ x : cZ,
      b ≤ (E.flow.connection t).aF x := by
  obtain ⟨δ, B, hδ, aqE, hB, aBW⟩ := E.w3j P
  refine ⟨δ * B, mul_pos hδ hB, ?_⟩
  intro t ht x
  have ht1 : t < 1 := E.aNY ▸ ht.2
  by_cases htd : t ≤ δ
  · have h := aBW t ⟨ht.1, htd⟩ x
    have hδ1 : δ ≤ 1 := by linarith
    exact (mul_le_of_le_one_left hB.le hδ1).trans h
  · have hdt : δ < t := lt_of_not_ge htd
    have h := E.lRc P hδ hdt ht1 x
    have hb := aBW δ ⟨hδ.le, le_rfl⟩ x
    have hpos : 0 < (E.flow.connection t).aF x := by
      have hleft : 0 < (E.flow.connection δ).aF x * δ :=
        mul_pos (hB.trans_le hb) hδ
      exact pos_of_mul_pos_left (hleft.trans_le h) (hδ.trans hdt).le
    calc
      δ * B ≤ (E.flow.connection δ).aF x * δ := by nlinarith
      _ ≤ (E.flow.connection t).aF x * t := h
      _ ≤ (E.flow.connection t).aF x := mul_le_of_le_one_right hpos.le ht1.le
end PoincareMT.agj
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem ztG
    (hF : M25.moD.{u})
    (hII : M25.qmY.{u})
    (hI : M25.qmZ.{u}) :
    Nonempty aKf.{u} := by
  classical
  obtain ⟨ε19, ztH, ztI, iGA⟩ :=
    axp.jDV.{u}
  obtain ⟨ε20, ztJ, _, ztK⟩ :=
    axp.ztL.{u}
  obtain ⟨qm2, ztM, _, ae0⟩ :=
    axp.ztN.{u}
  obtain ⟨qm3, ztO, _, abD⟩ := ztP hF
  obtain ⟨qm4, ztQ, _, ztR⟩ :=
    avV.ztS.{u}
  obtain ⟨εII, ztT, _, ztU⟩ := hII
  obtain ⟨qm6, ztV, _, lP⟩ :=
    avV.qm7.{u}
  obtain ⟨εI, dkz, _, hI⟩ :=
    hI
  let ε0 : ℝ :=
    min ε19 (min ε20 (min qm2 (min qm3 (min qm4 (min εII (min qm6 εI))))))
  have h19 : ε0 ≤ ε19 := min_le_left _ _
  have h20 : ε0 ≤ ε20 := min_le_of_right_le (min_le_left _ _)
  have cxW : ε0 ≤ qm2 :=
    min_le_of_right_le (min_le_of_right_le (min_le_left _ _))
  have ztW : ε0 ≤ qm3 :=
    min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))
  have ztX : ε0 ≤ qm4 :=
    min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
      (min_le_of_right_le (min_le_left _ _))))
  have ztY : ε0 ≤ εII :=
    min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
      (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))))
  have ztZ : ε0 ≤ qm6 :=
    min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
      (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
        (min_le_left _ _))))))
  have hIb : ε0 ≤ εI :=
    min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
      (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
        (min_le_right _ _))))))
  have zt0 : 0 < ε0 :=
    lt_min ztH (lt_min ztJ (lt_min ztM (lt_min ztO
      (lt_min ztQ (lt_min ztT (lt_min ztV dkz))))))
  have qm9 : ∀ {M : Type u} [Qa M]
      [Qe (Qd ℝ (Fin 3)) M]
      [Qg (𝓡 3) ∞ M] [Qf M] [Qi M]
      [T2Space M] [T3Space M],
      ∀ g : RiemannianMetric 3 M,
        ∀ H : avV g, H.epsilon ≤ ε0 →
          Nonempty (cIv g H) := by
    intro M _ _ _ _ _ _ _ g H he
    by_cases aqD : ∃ x ∈ H.X, ∃ C ∈ H.caps, x ∈ C.core
    ·
      obtain ⟨x, hx, hcap⟩ := aqD
      rcases lP H (he.trans ztZ) x hx hcap with hD | hfinite
      · exact hD
      · exact hI H (he.trans hIb) x hx hfinite
    ·
      have akf : ∀ x ∈ H.X, ∃ N ∈ H.vP, N.center = x := by
        intro x hx
        rcases H.cAT x hx with ⟨N, hN, hNx⟩ | ⟨C, hC, hxC⟩
        · exact ⟨N, hN, hNx⟩
        · exact absurd ⟨x, hx, C, hC, hxC⟩ aqD
      by_cases hsep : ∀ N ∈ H.vP, N.center ∈ H.X → N.IsSeparating
      · exact ztR H (he.trans ztX) akf hsep
      · obtain ⟨N, hN⟩ := not_forall.mp hsep
        obtain ⟨hN, hN'⟩ := Classical.not_imp.mp hN
        obtain ⟨hNx, igf⟩ := Classical.not_imp.mp hN'
        exact ztU H (he.trans ztY) akf
          ⟨N, hN, hNx, N.vct.resolve_left igf⟩
  refine ⟨{
    l8 := ε0
    dn2 := zt0
    b2j := h19.trans ztI
    a19 := ?_
    a20 := ?_
    a21 := ?_
    a25 := ?_ }⟩
  ·
    intro M _ _ _ _ _ _ _ g H he hsep
    exact iGA H (he.trans h19) hsep
  ·
    intro M _ _ _ _ _ _ _ g H he oL
    rcases ae0 H (he.trans cxW) oL with hsep | hnon
    · exact ztK H (he.trans h20) hsep oL
    · obtain ⟨F, moE, hFε⟩ := abD H (he.trans ztW) oL hnon
      exact ⟨moF.fibration F moE hFε hnon⟩
  ·
    intro M _ _ _ _ _ _ _ g H he
    exact qm9 g H he
  ·
    intro M _ _ _ _ _ _ _ g H he oL
    exact (Classical.choice (qm9 g H he)).zt2 oL
theorem gF0 : Nonempty aKf := by
  exact ztG
    M25.zt3
    M25.zt4
    (M25.zt5
      M25.abJ.qna M25.abJ.qnb)
end PoincareMT
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.aqN
open aht.aAr
local notation "P2" => (ℝ × ℝ)
theorem abwj
    {a b w : ℝ} (ha : -(1 / 2 : ℝ) < a) (hab : a < b) (hb : b < 3 / 2)
    (hw : 0 < w) (biW : w ≤ 1 / 2)
    {g : P2 → P2} (hg : fF g (Icc (-w) w ×ˢ Icc a b))
    (hi : InjOn g (Icc (-w) w ×ˢ Icc a b))
    (hmap : MapsTo g (Icc (-w) w ×ˢ Icc a b)
      (Ioo (-(1 / 2 : ℝ)) (3 / 2) ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)))
    (hcenter : ∀ t ∈ Icc a b, g (0, t) = (t, 0))
    (hzero : ∀ p ∈ Icc (-w) w ×ˢ Icc a b, (g p).2 = 0 ↔ p.1 = 0) :
    ∃ (o : Bool) (H : Bool → aPo ≃ₜ aPo),
      (∀ side, (H side).f8) ∧
      (∀ side (p : aPo), (p : P2) ∈ frontier aPo → H side p = p) ∧
      ∀ side p (hp : p ∈ Icc a b ×ˢ Icc 0 (w / 2)),
        (H side ⟨p, by
          exact ⟨⟨ha.le.trans hp.1.1, hp.1.2.trans hb.le⟩,
            hp.2.1, by linarith [hp.2.2]⟩⟩ : P2) =
          eD0 side (g (sign o * (sign side * p.2), p.1)) := by
  classical
  obtain ⟨o, hpos, hneg⟩ := abwi hw hab hg hi hcenter hzero
  have c7f (side : Bool) :
      ∃ H : aPo ≃ₜ aPo, H.f8 ∧
        (∀ p (hp : p ∈ Icc a b ×ˢ Icc 0 (w / 2)),
          (H ⟨p, by
            exact ⟨⟨ha.le.trans hp.1.1, hp.1.2.trans hb.le⟩,
              hp.2.1, by linarith [hp.2.2]⟩⟩ : P2) =
            eD0 side (g (sign o * (sign side * p.2), p.1))) ∧
        ∀ p : aPo, (p : P2) ∈ frontier aPo → H p = p := by
    let A := (duQ o).comp (e3U side)
    have czs (p : P2) : A p = (sign o * (sign side * p.2), p.1) := rfl
    have hAi : Function.Injective A := by
      intro p q hpq
      cases o <;> cases side <;> simpa [A, sign, Prod.ext_iff, and_comm] using hpq
    have anc : MapsTo A (Icc a b ×ˢ Icc 0 (w / 2)) (Icc (-w) w ×ˢ Icc a b) := by
      intro p hp
      refine ⟨?_, hp.1⟩
      cases o <;> cases side <;> simp only [czs, sign, Bool.false_eq_true, if_false,
        if_true, one_mul, neg_one_mul, neg_neg, mem_Icc]
      all_goals constructor <;> linarith [hp.2.1, hp.2.2]
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
      (aa2 hab).prod (aa2 (half_pos hw))
    have b23 : fF A (Icc a b ×ˢ Icc 0 (w / 2)) :=
      ⟨K, hK, hKs, K.wY A⟩
    let G := eD0 side ∘ g ∘ A
    have hG : fF G (Icc a b ×ˢ Icc 0 (w / 2)) :=
      (hg.comp b23 anc).postcomp (eD0 side)
    have hout : Function.Injective (eD0 side) := by
      intro p q hpq
      cases side <;> simpa [sign, Prod.ext_iff] using hpq
    have hGi : InjOn G (Icc a b ×ˢ Icc 0 (w / 2)) :=
      fun p hp q hq heq => hAi (hi (anc hp) (anc hq) (hout heq))
    apply abwk ha hab hb (half_pos hw) (by linarith) hG hGi
    · intro p hp
      have hm := hmap (anc hp)
      refine ⟨hm.1, ?_, ?_⟩
      · by_cases hz : p.2 = 0
        · have hgz : (g (A p)).2 = 0 := (hzero _ (anc hp)).mpr (by simp [czs, hz])
          change 0 ≤ sign side * (g (A p)).2
          rw [hgz, mul_zero]
        · have hp0 : 0 < p.2 := lt_of_le_of_ne hp.2.1 (Ne.symm hz)
          cases o <;> cases side
          · have hh := hpos (p.2, p.1) ⟨⟨hp0, by linarith [hp.2.2]⟩, hp.1⟩
            simpa [G, A, sign] using hh.le
          · have hh := hneg (-p.2, p.1) ⟨⟨by linarith [hp.2.2], by linarith⟩, hp.1⟩
            simpa [G, A, sign] using (neg_nonneg.mpr hh.le)
          · have hh := hneg (-p.2, p.1) ⟨⟨by linarith [hp.2.2], by linarith⟩, hp.1⟩
            simpa [G, A, sign] using (neg_nonneg.mpr hh.le)
          · have hh := hpos (p.2, p.1) ⟨⟨hp0, by linarith [hp.2.2]⟩, hp.1⟩
            simpa [G, A, sign] using hh.le
      · cases side
        · simpa [G, sign] using hm.2.2
        · simpa [G, sign] using (neg_lt_neg hm.2.1)
    · intro t ht
      simp only [G, Function.comp_apply, czs, mul_zero, hcenter t ht,
        m1c]
    · intro p hp
      have hh := hzero (A p) (anc hp)
      cases o <;> cases side <;> simpa [G, czs, sign] using hh
  choose H hH hvalue nT using c7f
  exact ⟨o, H, hH, nT, hvalue⟩
end PoincareMT.aY.dO.Annuli.aqN
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set CategoryTheory Limits
namespace PoincareMT.aY
universe u v
theorem aazO
    {E X : Type u} [Qa E] [Qa X]
    {κ : Type v} [Finite κ] {A : κ → Type*} [∀ i, Qa (A i)]
    {K : Set E} {R Q : Set X} (g : E → X) (hg : ContinuousOn g K)
    (hgR : MapsTo g K R) (F : X → E) (hF : Continuous F) (hFK : MapsTo F R K)
    (hFg : ∀ y ∈ K, F (g y) = y) (hgF : ∀ y ∈ R, g (F y) = y)
    (O S : κ → Set X) (W : ∀ i, (A i × unitInterval) ≃ₜ closure (O i))
    (hQ : Q = R \ ⋃ i,O i) (hcQ : IsClosed Q)
    (hCR : ∀ i,closure (O i) ⊆ R)
    (hdis : Pairwise fun i j => Disjoint (closure (O i)) (closure (O j)))
    (hO : ∀ i z,(W i z : X) ∈ O i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (hS : ∀ i z,(W i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2)
    (hSC : ∀ i,S i ⊆ closure (O i))
    (p : E) (x : X) (hx : x ∈ Q)
    (hxp : F x ∈ connectedComponentIn (K \ g ⁻¹' ⋃ i,S i) p)
    (M : ModuleCat.{u} (ZMod 2)) [Nontrivial M]
    (i₀ : M ⟶ (TopCat.toSSet.obj (TopCat.of
      (connectedComponentIn (K \ g ⁻¹' ⋃ i,S i) p))).homology M 1)
    (r₀ : (TopCat.toSSet.obj (TopCat.of
      (connectedComponentIn (K \ g ⁻¹' ⋃ i,S i) p))).homology M 1 ⟶ M)
    (hi₀ : i₀ ≫ r₀ = 𝟙 M) :
    ∃ (i : M ⟶ (TopCat.toSSet.obj (TopCat.of (connectedComponentIn Q x))).homology M 1)
      (r : (TopCat.toSSet.obj (TopCat.of (connectedComponentIn Q x))).homology M 1 ⟶ M),
      i ≫ r = 𝟙 M ∧ ¬ IsZero ((TopCat.toSSet.obj
        (TopCat.of (connectedComponentIn Q x))).homology M 1) := by
  have hmaps : MapsTo g (K \ g ⁻¹' ⋃ i,S i) (R \ ⋃ i,S i) :=
    fun y hy => ⟨hgR hy.1,hy.2⟩
  have aazP : MapsTo F (R \ ⋃ i,S i) (K \ g ⁻¹' ⋃ i,S i) := by
    intro y hy
    exact ⟨hFK hy.1,by simpa only [mem_preimage,hgF y hy.1] using hy.2⟩
  let T : (K \ g ⁻¹' ⋃ i,S i : Set E) ≃ₜ (R \ ⋃ i,S i : Set X) :=
    { toFun := fun y => ⟨g y,hmaps y.property⟩
      invFun := fun y => ⟨F y,aazP y.property⟩
      left_inv := fun y => Subtype.ext (hFg y y.property.1)
      right_inv := fun y => Subtype.ext (hgF y y.property.1)
      continuous_toFun := (hg.mono sdiff_subset).domRestrict.subtype_mk _
      continuous_invFun := (hF.comp continuous_subtype_val).subtype_mk _ }
  have hp := connectedComponentIn_nonempty_iff.mp ⟨F x,hxp⟩
  let p' : (K \ g ⁻¹' ⋃ i,S i : Set E) := ⟨p,hp⟩
  obtain ⟨i₁,r₁,hi₁⟩ := qQU T p' i₀ r₀ hi₀
  obtain ⟨q,_,hcomp,e,_⟩ := aazQ R Q O S W hQ hcQ
    hCR hdis hO hS hSC (T p')
  obtain ⟨i₂,r₂,hi₂⟩ := a2b.aazR M e 1 i₁ r₁ hi₁
  have ezh : x ∈ connectedComponentIn (R \ ⋃ i,S i) (T p' : X) := by
    have hm := (hg.mono sdiff_subset).mapsTo_connectedComponentIn hp hxp
    have hc := connectedComponentIn_mono (g p) (mapsTo_iff_image_subset.mp hmaps) hm
    change x ∈ connectedComponentIn (R \ ⋃ i,S i) (g p)
    simpa only [hgF x (hQ.subset hx).1] using hc
  have heq : connectedComponentIn Q q = connectedComponentIn Q x :=
    connectedComponentIn_eq (hcomp.symm.subset ⟨ezh,hx⟩)
  have akj : ∃ (i : M ⟶ (TopCat.toSSet.obj (TopCat.of (connectedComponentIn Q x))).homology M 1)
      (r : (TopCat.toSSet.obj (TopCat.of (connectedComponentIn Q x))).homology M 1 ⟶ M),
      i ≫ r = 𝟙 M := by
    rw [← heq]
    exact ⟨i₂,r₂,hi₂⟩
  obtain ⟨i,r,hir⟩ := akj
  refine ⟨i,r,hir,?_⟩
  intro hzero
  have hi : i = 0 := hzero.eq_of_tgt i 0
  have hid : 𝟙 M = 0 := hir.symm.trans (by rw [hi,zero_comp])
  have : Subsingleton M := ModuleCat.isZero_iff_subsingleton.mp ((IsZero.iff_id_eq_zero M).mpr hid)
  exact false_of_nontrivial_of_subsingleton M
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
open scoped Topology
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
theorem aaAy
    {E ι : Type*} [Qa E] {A B : ι → Set E}
    (H : ∀i,(A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (L : C((⋃i,B i) × I,(⋃i,B i)))
    (hL : ∀i (y : B i) t,(L (⟨y,mem_iUnion.mpr ⟨i,y.property⟩⟩,t) : E) =
      aU0 (H i) y t)
    (J : (⋃i,B i) ≃ₜ (⋃i,B i))
    (hJ : ∀i (y : B i),(J ⟨y,mem_iUnion.mpr ⟨i,y.property⟩⟩ : E) = beA (H i) y)
    (hfree : ∀i (y : B i),
      (((H i).symm y : E × ℝ).2 = 0 ∨ ((H i).symm y : E × ℝ).2 = 1) →
      (J ⟨y,mem_iUnion.mpr ⟨i,y.property⟩⟩ : E) ≠ y)
    (x : (⋃i,B i : Set E)) :
    ∃ (s : C(connectedComponentIn (⋃i,B i) x,
        connectedComponentIn ((⋃i,B i) \ ⋃i,as0 (H i)) (L (x,bYN) : E)))
      (i : C(connectedComponentIn ((⋃i,B i) \ ⋃i,as0 (H i)) (L (x,bYN) : E),
        connectedComponentIn (⋃i,B i) x)),
      (∀y,(s y : E) = L (⟨y,connectedComponentIn_subset _ _ y.property⟩,bYN)) ∧
      (∀y,(i y : E) = y) ∧ (i.comp s).Homotopic (ContinuousMap.id _) := by
  let F : C(I × (⋃i,B i : Set E),(⋃i,B i)) :=
    ⟨fun z => L (z.2,⟨(z.1 : ℝ)/2,by constructor <;> linarith [z.1.property.1,z.1.property.2]⟩),by fun_prop⟩
  have hF0 (y) : F (0,y) = y := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp y.property
    apply Subtype.ext
    have hh := hL i ⟨y,hi⟩ 0
    have hEq : (F (0,y) : E) =
        (L (⟨y,mem_iUnion.mpr ⟨i,hi⟩⟩,0) : E) := by
      unfold F
      apply congrArg (fun z : (⋃i,B i) × I => (L z : E))
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        norm_num
    exact hEq.trans (hh.trans (by simp only [mIf]))
  have hF1 (y) : (F (1,y) : E) ∈ (⋃i,B i) \ ⋃i,as0 (H i) := by
    refine ⟨(F (1,y)).property,?_⟩
    have nT : J (F (1,y)) = F (1,y) := by
      obtain ⟨i,hi⟩ := mem_iUnion.mp y.property
      have hv : (F (1,y) : E) = bYO (H i) ⟨y,hi⟩ :=
        (hL i ⟨y,hi⟩ bYN).trans
          (congrArg Subtype.val (qQ5 (H i) ⟨y,hi⟩))
      have he : F (1,y) = ⟨bYO (H i) ⟨y,hi⟩,
          mem_iUnion.mpr ⟨i,(bYO (H i) ⟨y,hi⟩).property⟩⟩ := Subtype.ext hv
      apply Subtype.ext
      rw [he,hJ,aaAz]
    intro hm
    obtain ⟨i,⟨⟨a,b⟩,hab⟩⟩ := mem_iUnion.mp hm
    have ht : (((H i).symm (aEG (H i) a b) : E × ℝ).2 = 0 ∨
        ((H i).symm (aEG (H i) a b) : E × ℝ).2 = 1) := by
      cases b <;> simp [aEG]
    have he : F (1,y) = ⟨aEG (H i) a b,
        mem_iUnion.mpr ⟨i,(aEG (H i) a b).property⟩⟩ := Subtype.ext hab.symm
    have hj : (J ⟨aEG (H i) a b,
        mem_iUnion.mpr ⟨i,(aEG (H i) a b).property⟩⟩ : E) =
        aEG (H i) a b := by
      calc
        (J ⟨aEG (H i) a b,_⟩ : E) = (J (F (1,y)) : E) := by
          rw [he]
        _ = F (1,y) := congrArg Subtype.val nT
        _ = aEG (H i) a b := congrArg Subtype.val he
    exact hfree i (aEG (H i) a b) ht hj
  exact aaAA _ _ sdiff_subset F hF0 hF1 x
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Metric Geometry CategoryTheory Limits
universe u v
namespace PoincareMT.aY.aeQ
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem aaVZ
    {X E ι ν η : Type*} [Qa X] [T2Space X] [Finite ν] [Finite η]
    [Qk E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qb X V3} {R aXC : Set X}
    (K : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (F : X → E)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hFg : ∀ x ∈ K.space, F (g x) = x)
    (hQ : Qh aXC) (hPL : j3 e aXC)
    (hno : ank e F aXC)
    (S : ν → Set X) (sS : ∀ i, oG e (S i))
    (aP4 : Pairwise fun i j => Disjoint (S i) (S j))
    (cW : frontier aXC = frontier R ∪ ⋃ i, S i)
    {A B : η → Set E} {V : Set E}
    (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i) (hH : ∀ i, (H i).f8)
    (L : C((⋃ i, B i) × I, (⋃ i, B i)))
    (hL : ∀ i (x : B i) (t : I), (L (⟨x, mem_iUnion.mpr ⟨i, x.property⟩⟩, t) : E) =
      aU0 (H i) x t)
    (hpair : ∀ i j (x : E) (hi : x ∈ B i) (hj : x ∈ B j),
      cc4 (H i) ⟨x, hi⟩ = cc4 (H j) ⟨x, hj⟩)
    (τ : (⋃ i, as0 (H i)) ≃ₜ (⋃ i, as0 (H i)))
    (hτ : Function.Involutive τ)
    (bzf : ∀ i (x : A i) (b : Bool),
      (τ (a8m H i x b) : E) = aEG (H i) x (!b))
    (T : (⋃ i, B i) ≃ₜ V) (hT : T.f8)
    (p : (⋃ i, as0 (H i) : Set E))
    (P : sphere (0 : V3) 1 ≃ₜ connectedComponentIn (⋃ i, as0 (H i)) (p : E))
    (hP : P.f8)
    (hNK : connectedComponentIn V (T (ciS H p) : E) ⊆ K.space)
    (bYT : MapsTo g (connectedComponentIn V (T (ciS H p) : E))
      (interior R))
    {x : X} (hx : x ∈ aXC)
    (aor : connectedComponentIn aXC x ⊆
      g '' connectedComponentIn V (T (ciS H p) : E)) :
    τ p ∈ connectedComponent p := by
  by_contra hp
  obtain ⟨U, hU, _⟩ := aaV0
    H hH L hL hpair τ hτ bzf T hT p hp
  exact aaVL K g hg hgi F hF hFg
    hQ hPL hno S sS aP4 cW hNK bYT P hP U hU hx aor
theorem aaV1
    {X : Type v} {E : Type u} {ι ν η : Type*} [Qa X] [T2Space X] [Finite ν] [Finite η]
    [Qk E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qb X V3} {R aXC : Set X}
    (K : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (F : X → E)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hFg : ∀ x ∈ K.space, F (g x) = x)
    (hQ : Qh aXC) (hPL : j3 e aXC)
    (hno : ank e F aXC)
    (S : ν → Set X) (sS : ∀ i, oG e (S i))
    (aP4 : Pairwise fun i j => Disjoint (S i) (S j))
    (cW : frontier aXC = frontier R ∪ ⋃ i, S i)
    {A B : η → Set E} {V : Set E}
    (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i) (hH : ∀ i, (H i).f8)
    (L : C((⋃ i, B i) × I, (⋃ i, B i)))
    (hL : ∀ i (x : B i) (t : I), (L (⟨x, mem_iUnion.mpr ⟨i, x.property⟩⟩, t) : E) =
      aU0 (H i) x t)
    (hpair : ∀ i j (x : E) (hi : x ∈ B i) (hj : x ∈ B j),
      cc4 (H i) ⟨x, hi⟩ = cc4 (H j) ⟨x, hj⟩)
    (τ : (⋃ i, as0 (H i)) ≃ₜ (⋃ i, as0 (H i)))
    (hτ : Function.Involutive τ)
    (bzf : ∀ i (x : A i) (b : Bool),
      (τ (a8m H i x b) : E) = aEG (H i) x (!b))
    (W : bUN.Model τ hτ ≃ₜ (⋃ i, B i))
    (hW : ∀ p, W (bUN.aCm τ hτ p) =
      ciS H p)
    (T : (⋃ i, B i) ≃ₜ V) (hT : T.f8)
    (p : (⋃ i, as0 (H i) : Set E))
    (P : sphere (0 : V3) 1 ≃ₜ connectedComponentIn (⋃ i, as0 (H i)) (p : E))
    (hP : P.f8)
    (hNK : connectedComponentIn V (T (ciS H p) : E) ⊆ K.space)
    (bYT : MapsTo g (connectedComponentIn V (T (ciS H p) : E))
      (interior R))
    {x : X} (hx : x ∈ aXC)
    (aor : connectedComponentIn aXC x ⊆
      g '' connectedComponentIn V (T (ciS H p) : E))
    (bD7 : ModuleCat.{u} (ZMod 2)) [Nontrivial bD7] :
    ∃ (i : bD7 ⟶ (TopCat.toSSet.obj
        (TopCat.of (connectedComponentIn (⋃ i, B i) (p : E)))).homology bD7 1)
      (r : (TopCat.toSSet.obj
        (TopCat.of (connectedComponentIn (⋃ i, B i) (p : E)))).homology bD7 1 ⟶ bD7),
      i ≫ r = 𝟙 bD7 ∧ ¬ IsZero ((TopCat.toSSet.obj
        (TopCat.of (connectedComponentIn (⋃ i, B i) (p : E)))).homology bD7 1) := by
  have hp := aaVZ K g hg hgi F hF hFg hQ hPL hno
    S sS aP4 cW H hH L hL hpair τ hτ bzf T hT p P hP hNK bYT hx aor
  have hfree : ∀ q, τ q ≠ q := by
    intro q
    obtain ⟨i, ⟨⟨a, b⟩, hq⟩⟩ := mem_iUnion.mp q.property
    have hq' : q = a8m H i a b := Subtype.ext hq.symm
    intro heq
    have hv := congrArg Subtype.val heq
    rw [hq', bzf] at hv
    exact qYW (H i) a b (Subtype.ext hv)
  obtain ⟨i,r,hir⟩ := aaV2
    H hH τ hτ W hW hfree p hp bD7
  refine ⟨i,r,hir,?_⟩
  intro hzero
  have hi : i = 0 := hzero.eq_of_tgt i 0
  have hid : 𝟙 bD7 = 0 := hir.symm.trans (by rw [hi, zero_comp])
  have : Subsingleton bD7 := ModuleCat.isZero_iff_subsingleton.mp
    ((IsZero.iff_id_eq_zero bD7).mpr hid)
  exact false_of_nontrivial_of_subsingleton bD7
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
set_option maxHeartbeats 800000 in
theorem aaU7
    {E X : Type*} [Qk E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
    (D : ∀ s : K.acf 3, axw K g S s.1)
    (G : ∀ s k, Square ≃ₜ (D s).carrier k)
    (hW : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k false) ↔ (y : ℝ × ℝ).2 = 0)
    (hZ : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k true) ↔ (y : ℝ × ℝ).2 = 1)
    (hL : ∀ s k b y, (G s k y : E) ∈ (D s).side k b ↔ (y : ℝ × ℝ).1 = if b then 1 else 0)
    (axC : ∀ s k b t, (G s k (ag3 b t) : E) =
      AffineMap.lineMap (G s k (ag3 b 0) : E) (G s k (ag3 b 1) : E) (t : ℝ))
    (F : bgl K g S)
    (bad : Set (ConnectedComponents (K.space \ g ⁻¹' S : Set E)))
    (hbad : ∀ (s : K.acf 3)
      (y : (convexHull ℝ (s.1 : Set E) \ ⋃ i, (D s).arc i : Set E)),
      ConnectedComponents.mk y ∈ (D s).exceptional →
      ConnectedComponents.mk
        (⟨y,(D s).egx s.2.1 hgi y.property⟩ :
          (K.space \ g ⁻¹' S : Set E)) ∈ bad)
    (i₀ i₁ : ∀ j : auL K g S D F.asI F.ball, F.bG4 j.1.1)
    (hne : ∀ j, i₀ j ≠ i₁ j)
    (hcap : ∀ j, F.cut j.1.1 (i₀ j) ⊆ F.boundary j.1.1 j.1.2 ∧
      F.cut j.1.1 (i₁ j) ⊆ F.boundary j.1.1 j.1.2)
    (H : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ F.ball j.1.1 j.1.2)
    (hH : ∀ j, (H j).f8)
    (hzero : ∀ j y, (H j y : E) ∈ F.cut j.1.1 (i₀ j) ↔ (y : E × ℝ).2 = 0)
    (hone : ∀ j y, (H j y : E) ∈ F.cut j.1.1 (i₁ j) ↔ (y : E × ℝ).2 = 1)
    (flip : ∀ j : auL K g S D F.asI F.ball,
      avy (fun f : ax2 K j.1.1.1 => D f.1) (F.ball j.1.1 j.1.2) → Bool)
    (oA : ∀ j (z : avy (fun f : ax2 K j.1.1.1 => D f.1)
      (F.ball j.1.1 j.1.2)) (u t : I),
      ((H j).symm ⟨G z.1.1.1 z.1.2
        ⟨(u,afQ (flip j z) t),u.property,(afQ (flip j z) t).property⟩,
        z.2 (G _ _ _).property⟩ : E × ℝ) =
        ((G z.1.1.1 z.1.2
          ⟨(u,afQ (flip j z) 0),u.property,(afQ (flip j z) 0).property⟩ : E),(t : ℝ)))
    (Q : Set E) (hQ : Qh Q) (hQS : Disjoint Q (g ⁻¹' S)) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (kF : δ < 1/2), δ ≤ 1/4 ∧
    ∃ C : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ aJS (H j) δ,
      (∀ j, (C j).f8) ∧
      (∀ j x, (C j x : E) = H j (dtR (F.cut j.1.1 (i₀ j)) δ hδ kF x)) ∧
      Disjoint (⋃ j, aJS (H j) δ) (g ⁻¹' S) ∧
      (∀ j, Q ∩ F.ball j.1.1 j.1.2 ⊆ aJS (H j) δ) ∧
      (∀ (x : (K.space \ g ⁻¹' S : Set E)), ConnectedComponents.mk x ∉ bad →
        Qh (⋃ j : bKg D F (x : E), aJS (H j.1) δ) ∧
        IsConnected (⋃ j : bKg D F (x : E), aJS (H j.1) δ) ∧
        (⋃ j : bKg D F (x : E), aJS (H j.1) δ) ⊆
          connectedComponentIn (K.space \ g ⁻¹' S) (x : E) ∧
        connectedComponentIn (K.space \ g ⁻¹' S) (x : E) ∩ Q ⊆
          (⋃ j : bKg D F (x : E), aJS (H j.1) δ) ∧
        ∀ z ∈ (⋃ j : bKg D F (x : E), aJS (H j.1) δ),
          connectedComponentIn (⋃ j, aJS (H j) δ) z =
            ⋃ j : bKg D F (x : E), aJS (H j.1) δ) ∧
    ∃ J : (⋃ j, aJS (H j) δ) ≃ₜ (⋃ j, aJS (H j) δ),
      J.f8 ∧ Function.Involutive J ∧
      (∀ j (x : aJS (H j) δ),
        (J ⟨x,mem_iUnion.mpr ⟨j,x.property⟩⟩ : E) = beA (C j) x) ∧
      ∀ j (x : aJS (H j) δ),
        (((C j).symm x : E × ℝ).2 = 0 ∨ ((C j).symm x : E × ℝ).2 = 1) →
        (J ⟨x,mem_iUnion.mpr ⟨j,x.property⟩⟩ : E) ≠ x := by
  classical
  obtain ⟨δ,hδ,kF,cQ,aby⟩ := aaU8
    K hK g hgi D F i₀ i₁ H hzero hone Q hQ hQS
  obtain ⟨C,hC,hCv,kO,J,hJ,hinv,hJv,hfree⟩ := aaU9
    K hK g hgi D G hW hZ hL axC F i₀ i₁ hne hcap H hH hzero hone flip oA δ hδ kF
  choose C₀ hC₀ kgp using fun j => qYA (H j) (hH j)
  have cAU : Disjoint (⋃ j, akL (H j)) (g ⁻¹' S) :=
    kO.mono_left (iUnion_mono (fun j => mNc (H j) cQ))
  refine ⟨δ,hδ,kF,cQ,C,hC,hCv,kO,?_,?_,J,hJ,hinv,hJv,hfree⟩
  · intro j y hy
    exact ⟨hy.2,aby j ⟨y,hy.2⟩ hy.1⟩
  · intro x hx
    have nT := (aaVa K hK g hgi hpure D G
      hW hZ hL axC F bad hbad i₀ H flip oA C₀ cAU x hx).2.1
    exact aaVb K hK g hgi hpure D F bad hbad i₀ H C₀
      δ cQ C kO Q aby x hx nT
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
open scoped Topology
universe w
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
set_option maxHeartbeats 700000 in
theorem qYi
    {E X : Type*} [Qk E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} (D : ∀ s : K.acf 3, axw K g S s.1)
    (G : ∀ s k, Square ≃ₜ (D s).carrier k)
    (hW : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k false) ↔ (y : ℝ × ℝ).2 = 0)
    (hZ : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k true) ↔ (y : ℝ × ℝ).2 = 1)
    (hL : ∀ s k b y, (G s k y : E) ∈ (D s).side k b ↔ (y : ℝ × ℝ).1 = if b then 1 else 0)
    (axC : ∀ s k b t, (G s k (ag3 b t) : E) =
      AffineMap.lineMap (G s k (ag3 b 0) : E) (G s k (ag3 b 1) : E) (t : ℝ))
    (F : bgl K g S)
    (i₀ i₁ : ∀ j : auL K g S D F.asI F.ball, F.bG4 j.1.1)
    (hne : ∀ j, i₀ j ≠ i₁ j)
    (hcap : ∀ j, F.cut j.1.1 (i₀ j) ⊆ F.boundary j.1.1 j.1.2 ∧
      F.cut j.1.1 (i₁ j) ⊆ F.boundary j.1.1 j.1.2)
    (H : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ F.ball j.1.1 j.1.2)
    (hzero : ∀ j y, (H j y : E) ∈ F.cut j.1.1 (i₀ j) ↔ (y : E × ℝ).2 = 0)
    (hone : ∀ j y, (H j y : E) ∈ F.cut j.1.1 (i₁ j) ↔ (y : E × ℝ).2 = 1)
    (flip : ∀ j : auL K g S D F.asI F.ball,
      avy (fun f : ax2 K j.1.1.1 => D f.1) (F.ball j.1.1 j.1.2) → Bool)
    (oA : ∀ j (z : avy (fun f : ax2 K j.1.1.1 => D f.1)
      (F.ball j.1.1 j.1.2)) (u t : I),
      ((H j).symm ⟨G z.1.1.1 z.1.2
        ⟨(u,afQ (flip j z) t),u.property,(afQ (flip j z) t).property⟩,
        z.2 (G _ _ _).property⟩ : E × ℝ) =
        ((G z.1.1.1 z.1.2
          ⟨(u,afQ (flip j z) 0),u.property,(afQ (flip j z) 0).property⟩ : E),(t : ℝ)))
    (C : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ akL (H j))
    (hCv : ∀ j x, (C j x : E) = H j (a56 (F.cut j.1.1 (i₀ j)) x))
    (r : E → E) (hr : ContinuousOn r (⋃j,akL (H j)))
    (hrv : ∀j y, r (C j y) = H j y) :
    ∃ W : ((⋃j,akL (H j)) \ ⋃j,as0 (C j) : Set E) ≃ₜ
        ((⋃j : auL K g S D F.asI F.ball,F.ball j.1.1 j.1.2) \ g ⁻¹' S : Set E),
      (∀x, (W x : E) = r x) ∧
      (∀j (y : F.ball j.1.1 j.1.2) (hy : g y ∉ S),
        (W.symm ⟨y,mem_iUnion.mpr ⟨j,y.property⟩,hy⟩ : E) = C j ((H j).symm y)) ∧
      (∀ (γ : ℝ → E) (ε : ℝ), 0 < ε → ContinuousOn γ (Ioo 0 ε) →
        ContinuousAt γ 0 → g (γ 0) ∈ S →
        (∀ t ∈ Ioo 0 ε, γ t ∈
          (⋃ j : auL K g S D F.asI F.ball,F.ball j.1.1 j.1.2) \ g ⁻¹' S) →
        ∃ (x : (⋃ j,as0 (C j))) (η : ℝ → (⋃ j,akL (H j))),
          r x = γ 0 ∧ Filter.Tendsto η (𝓝[>] 0) (𝓝 (ciS C x)) ∧
          ∀ t ∈ Ioo 0 ε, (η t : E) ∉ ⋃ j,as0 (C j) ∧ r (η t) = γ t) ∧
      (∀ {L : Type w} [Qa L] [LocallyPathConnectedSpace L]
        (φ : C(L × ℝ,E)) (ε : ℝ), 0 < ε → (∀ a, g (φ (a,0)) ∈ S) →
        (∀ a t, t ∈ Ioo 0 ε → φ (a,t) ∈
          (⋃ j : auL K g S D F.asI F.ball,F.ball j.1.1 j.1.2) \ g ⁻¹' S) →
        ∃ (σ : C(L,(⋃ j,as0 (C j)))) (η : L × ℝ → (⋃ j,akL (H j))),
          (∀ a, r (σ a) = φ (a,0)) ∧
          (∀ a, Filter.Tendsto η (𝓝 a ×ˢ 𝓝[>] 0) (𝓝 (ciS C (σ a)))) ∧
          ∀ a t, t ∈ Ioo 0 ε → (η (a,t) : E) ∉ ⋃ j,as0 (C j) ∧
            r (η (a,t)) = φ (a,t)) ∧
      ∃ Γ : C((⋃ j,as0 (C j)) × I,K.space),
        (∀ p, (Γ (p,0) : E) = r p) ∧ (∀ p, g (Γ (p,0)) ∈ S) ∧
        (∀ p (t : I), 0 < (t : ℝ) → (t : ℝ) < 1 → g (Γ (p,t)) ∉ S) ∧
        (∀ {L : Type w} [Qa L] {O K' : Set K.space}
          (W' : (L × I) ≃ₜ K'), IsOpen O → O ⊆ K' →
          (∀ z, g ((W' z : K.space) : E) ∈ S ↔ (z.2 : ℝ) = 1/2) →
          ∀ p : (⋃ j,as0 (C j)), Γ (p,0) ∈ O →
            ∃ (V : Set (⋃ j,as0 (C j))) (ε : ℝ) (positive : Bool),
            IsOpen V ∧ p ∈ V ∧ 0 < ε ∧ ε ≤ 1/2 ∧
            (∀ q ∈ V, ∀ t : I, (t : ℝ) < ε → Γ (q,t) ∈ O) ∧
            ∀ q ∈ V, ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < ε →
              ∀ z : L × I, (W' z : K.space) = Γ (q,t) →
                if positive then 1/2 < (z.2 : ℝ) else (z.2 : ℝ) < 1/2) ∧
        ∀ p : (⋃ j,as0 (C j) : Set E),
            ∃ Θ : C(connectedComponentIn (⋃ j,as0 (C j)) (p : E) × I,
                (⋃ j,akL (H j))),
              (∀ q, (Θ (q,0) : E) = q) ∧
              ∀ q (t : I), 0 < (t : ℝ) → (t : ℝ) < 1 →
                (Θ (q,t) : E) ∉ ⋃ j,as0 (C j) ∧
                r (Θ (q,t)) ∈ connectedComponentIn (K.space \ g ⁻¹' S) (p : E) := by
  classical
  let : Finite (K.acf 4) := K.bwK hK 4
  let (t : K.acf 4) : Finite (F.asI t) := F.dIw t
  let : Finite (auL K g S D F.asI F.ball) := by
    unfold auL
    infer_instance
  have adJ j y : (H j y : E) ∈ g ⁻¹' S ↔
      (y : E × ℝ).2 = 0 ∨ (y : E × ℝ).2 = 1 := by
    have kS := F.mM2 hK hgi D j (i₀ j) (i₁ j)
      (hne j) (hcap j).1 (hcap j).2
    have hm : (H j y : E) ∈ F.ball j.1.1 j.1.2 ∩ g ⁻¹' S ↔
        (H j y : E) ∈ F.cut j.1.1 (i₀ j) ∪ F.cut j.1.1 (i₁ j) := by rw [kS]
    simpa only [mem_inter_iff,(H j y).property,true_and,mem_union,hzero,hone] using hm
  have lP : ∃ W : ((⋃j,akL (H j)) \ ⋃j,as0 (C j) : Set E) ≃ₜ
      ((⋃j : auL K g S D F.asI F.ball,F.ball j.1.1 j.1.2) \ g ⁻¹' S : Set E),
      (∀x, (W x : E) = r x) ∧
      ∀j (y : F.ball j.1.1 j.1.2) (hy : g y ∉ S),
        (W.symm ⟨y,mem_iUnion.mpr ⟨j,y.property⟩,hy⟩ : E) = C j ((H j).symm y) :=
    aaVf
      (fun j => F.cut j.1.1 (i₀ j)) (fun j => F.ball j.1.1 j.1.2) (fun j => akL (H j))
      (g ⁻¹' S) (fun j => (F.dgN j.1.1 (i₀ j)).isCompact) H C adJ r hr hrv
      (aaUV K g hgi D G hW hZ hL axC F i₀ H flip oA C hCv r hrv)
  obtain ⟨W,dVL,aaVA⟩ := lP
  have kO : Disjoint (⋃ j,akL (H j)) (g ⁻¹' S) := by
    apply disjoint_left.mpr
    intro x hx hS
    obtain ⟨j,y,rfl⟩ := mem_iUnion.mp hx
    have he := (adJ j (a56 _ y)).mp hS
    have hb := iQc ⟨(y : E × ℝ).2,y.property.2⟩
    change (bKb _ : ℝ) = 0 ∨ (bKb _ : ℝ) = 1 at he
    rcases he with he | he
    · linarith [hb.1]
    · linarith [hb.2]
  obtain ⟨Γ,hΓ,bsF,hΓS,qYL⟩ := aaVB H C
    (fun j => (F.dgN j.1.1 (i₀ j)).isCompact)
    (mM6 K g hgi D G hW hZ hL axC F i₀ H
      flip oA C hCv kO) adJ r hr hrv
  have aaVC (z : (⋃ j,as0 (C j)) × I) : Γ z ∈ K.space := by
    obtain ⟨j,⟨⟨a,b⟩,hp⟩⟩ := mem_iUnion.mp z.1.property
    have hpoint : z.1 = a8m C j a b := Subtype.ext hp.symm
    rw [show z = (z.1,z.2) from rfl,hpoint,hΓ]
    exact K.convexHull_subset_space j.1.1.2.1
      (F.b3h j.1.1 j.1.2 (H j _).property)
  let Γ' : C((⋃ j,as0 (C j)) × I,K.space) :=
    ⟨fun z => ⟨Γ z,aaVC z⟩,Γ.continuous.subtype_mk _⟩
  refine ⟨W,dVL,aaVA,?_,?_,Γ',bsF,hΓS,qYL,?_,?_⟩
  · intro γ ε hε hγ hγ0 hγS az2
    exact aaVD H C
      (fun j => (F.dgN j.1.1 (i₀ j)).isCompact) r hr hrv W dVL
      hε hγ hγ0 hγS az2
  · intro L _ _ φ ε hε hzero az2
    exact aaVE H C
      (fun j => (F.dgN j.1.1 (i₀ j)).isCompact) r hr hrv W dVL
      φ hε hzero az2
  · intro L _ O K' W' hO hOK hcenter p hp
    exact qYM
      (S := {x : K.space | g x ∈ S}) W' hO hOK hcenter Γ' qYL p hp
  · intro p
    obtain ⟨y₀,_,Θ,aaVF,hmid,qYN⟩ := aaU5 H C
      (fun j => (F.dgN j.1.1 (i₀ j)).isCompact)
      (mM6 K g hgi D G hW hZ hL axC F i₀ H
        flip oA C hCv kO) adJ r hr hrv p
    have hsub : ((⋃ j : auL K g S D F.asI F.ball,
        F.ball j.1.1 j.1.2) \ g ⁻¹' S : Set E) ⊆ K.space \ g ⁻¹' S := by
      rintro x ⟨hx,hs⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact ⟨K.convexHull_subset_space j.1.1.2.1
        (F.b3h j.1.1 j.1.2 hj),hs⟩
    have aIF : (⋃ j,akL (H j)) ⊆ K.space \ g ⁻¹' S := by
      intro z hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      exact hsub ⟨mem_iUnion.mpr ⟨j,bul (H j) hj⟩,
        fun hs => disjoint_left.mp kO hz hs⟩
    obtain ⟨j,⟨⟨a,b⟩,hp⟩⟩ := mem_iUnion.mp p.property
    have hp' : p = a8m C j a b := Subtype.ext hp.symm
    let mid : (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) :=
      ⟨(a,(1/2 : ℝ)),a.property,by norm_num⟩
    have aaVG : a56 _ mid = mid := by
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · norm_num [a56,bKb,mid]
    have aaVH : y₀ = C j mid := by
      rw [hmid j a b hp',hCv,aaVG]
    let γ : I → E := fun t => C j ⟨(a,t),a.property,t.property⟩
    have hγ : Continuous γ := continuous_subtype_val.comp ((C j).continuous.comp
      ((continuous_const.prodMk continuous_subtype_val).subtype_mk _))
    have hbase : (p : E) ∈ range γ := by
      rw [hp']
      exact ⟨⟨if b then 1 else 0,by cases b <;> norm_num⟩,rfl⟩
    have hy₀ : y₀ ∈ connectedComponentIn (K.space \ g ⁻¹' S) (p : E) := by
      apply (isPreconnected_range hγ).subset_connectedComponentIn hbase
        (by rintro z ⟨t,rfl⟩; exact aIF (mem_iUnion.mpr ⟨j,(C j _).property⟩))
      exact ⟨⟨1/2,by norm_num⟩,aaVH.symm⟩
    refine ⟨Θ,aaVF,?_⟩
    intro q t ht ht1
    exact ⟨(qYN q t ht ht1).1,
      (connectedComponentIn_eq hy₀).symm.subset
        (connectedComponentIn_mono y₀ hsub (qYN q t ht ht1).2)⟩
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.aeQ
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem aaUQ
    {E X A ι κ η : Type*} [Qk E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Qa X] [T2Space X]
    [Qa A] [LocallyPathConnectedSpace A] [Finite κ] [Finite η]
    {e : ι → Qb X V3} {R : Set X} {K₀ : Set E}
    (g : E → X) (hg : ContinuousOn g K₀) (hgR : MapsTo g K₀ R)
    (F : X → E) (hFc : Continuous F) (hFK : MapsTo F R K₀)
    (hFg : ∀ x ∈ K₀, F (g x) = x) (hgF : ∀ x ∈ R, g (F x) = x)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    {Ac Bc Tc : η → Set E}
    (Hc : ∀ j, (Ac j ×ˢ I : Set (E × ℝ)) ≃ₜ Bc j)
    (C : ∀ j, (Ac j ×ˢ I : Set (E × ℝ)) ≃ₜ Tc j)
    (hC : ∀ j, (C j).f8) (hBK : (⋃ j,Bc j) ⊆ K₀)
    (r : E → E) (hr : fF r (⋃ j,Tc j))
    (hrv : ∀ j x, r (C j x) = Hc j x)
    (hcap : ∀ j x, g (Hc j x) ∈ ⋃ i,S i ↔
      (x : E × ℝ).2 = 0 ∨ (x : E × ℝ).2 = 1)
    (gTb : ((⋃ j,Tc j) \ ⋃ j,as0 (C j) : Set E) ≃ₜ
      ((⋃ j,Bc j) \ g ⁻¹' ⋃ i,S i : Set E))
    (fut : ∀ x, (gTb x : E) = r x)
    (O K : κ → Set X) (W : ∀ i, (A × unitInterval) ≃ₜ K i)
    (hO : ∀ i, IsOpen (O i)) (hOK : ∀ i, O i ⊆ K i)
    (hOR : ∀ i, O i ⊆ R) (hSO : ∀ i, S i ⊆ O i)
    (hcenter : ∀ i z, (W i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2)
    (p : (⋃ j,as0 (C j) : Set E))
    (hcover : connectedComponentIn (K₀ \ g ⁻¹' ⋃ i,S i) (p : E) ⊆
      (⋃ j,Bc j) \ g ⁻¹' ⋃ i,S i)
    (Γ : C(connectedComponentIn (⋃ j,as0 (C j)) (p : E) × I,(⋃ j,Tc j)))
    (bsF : ∀ q, (Γ (q,0) : E) = q)
    (iQd : ∀ q (t : I), 0 < (t : ℝ) → (t : ℝ) < 1 →
      (Γ (q,t) : E) ∉ ⋃ j,as0 (C j) ∧
      r (Γ (q,t)) ∈ connectedComponentIn (K₀ \ g ⁻¹' ⋃ i,S i) (p : E)) :
    ∃ i, ∃ Q : sphere (0 : V3) 1 ≃ₜ connectedComponentIn (⋃ j,as0 (C j)) (p : E),
      Q.f8 ∧ Q.symm.f8 ∧ ∀ z, r (Q z) = F ((sS i).parametrization z) := by
  let U := (⋃ j,Tc j : Set E)
  let Ends := (⋃ j,as0 (C j) : Set E)
  let V := ((⋃ j,Bc j) \ g ⁻¹' ⋃ i,S i : Set E)
  let D : Set U := {x | (x : E) ∉ Ends}
  have hVK : V ⊆ K₀ := fun _ hx => hBK hx.1
  have aLk : MapsTo r U (⋃ j,Bc j) := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    have hval := hrv j ((C j).symm ⟨x,hj⟩)
    rw [(C j).apply_symm_apply] at hval
    exact mem_iUnion.mpr ⟨j,hval ▸ (Hc j ((C j).symm ⟨x,hj⟩)).property⟩
  let f : U → X := fun x => g (r x)
  have hf : Continuous f :=
    (hg.comp hr.continuousOn (fun _ hx => hBK (aLk hx))).domRestrict
  have hsource : (Subtype.val : U → E) '' D = U \ Ends := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩; exact ⟨y.property,hy⟩
    · rintro ⟨hx,hq⟩; exact ⟨⟨x,hx⟩,hq,rfl⟩
  let source : D ≃ₜ (U \ Ends : Set E) :=
    (Topology.IsEmbedding.subtypeVal.homeomorphImage D).trans (Homeomorph.setCongr hsource)
  have hFV (x : g '' V) : F x ∈ V := by
    obtain ⟨y,hy,hyx⟩ := x.property
    rw [← hyx,hFg y (hVK hy)]
    exact hy
  let J : V ≃ₜ g '' V := {
    toFun := fun x => ⟨g x,mem_image_of_mem g x.property⟩
    invFun := fun x => ⟨F x,hFV x⟩
    left_inv := fun x => Subtype.ext (hFg x (hVK x.property))
    right_inv := fun x => Subtype.ext (by
      change g (F x) = x
      obtain ⟨y,hy,hyx⟩ := x.property
      rw [← hyx,hFg y (hVK hy)])
    continuous_toFun := (hg.mono hVK).domRestrict.subtype_mk _
    continuous_invFun := (hFc.comp continuous_subtype_val).subtype_mk _ }
  let H : D ≃ₜ g '' V := source.trans (gTb.trans J)
  have hH (x : D) : f x = H x := congrArg g (fut (source x)).symm
  let q₀ : connectedComponentIn Ends (p : E) := ⟨p,mem_connectedComponentIn p.property⟩
  have hp : (p : E) ∈ K₀ \ g ⁻¹' ⋃ i,S i :=
    connectedComponentIn_nonempty_iff.mp
      ⟨r (Γ (q₀,⟨1/2,by norm_num⟩)),(iQd q₀ ⟨1/2,by norm_num⟩
        (by norm_num) (by norm_num)).2⟩
  have qZf : MapsTo g (K₀ \ g ⁻¹' ⋃ i,S i) (R \ ⋃ i,S i) :=
    fun _ hx => ⟨hgR hx.1,hx.2⟩
  have aaWZ : MapsTo F (R \ ⋃ i,S i) (K₀ \ g ⁻¹' ⋃ i,S i) := by
    intro x hx
    refine ⟨hFK hx.1,?_⟩
    change g (F x) ∉ ⋃ i,S i
    rw [hgF x hx.1]
    exact hx.2
  have mby : MapsTo g (connectedComponentIn (K₀ \ g ⁻¹' ⋃ i,S i) (p : E))
      (connectedComponentIn (R \ ⋃ i,S i) (g p)) := by
    intro x hx
    exact connectedComponentIn_mono (g p) (image_subset_iff.mpr qZf)
      ((hg.mono sdiff_subset).mapsTo_connectedComponentIn hp hx)
  have fb1 : MapsTo F (connectedComponentIn (R \ ⋃ i,S i) (g p))
      (connectedComponentIn (K₀ \ g ⁻¹' ⋃ i,S i) (p : E)) := by
    intro x hx
    have hmem : F x ∈ connectedComponentIn (K₀ \ g ⁻¹' ⋃ i,S i) (F (g p)) :=
      connectedComponentIn_mono (F (g p)) (image_subset_iff.mpr aaWZ)
      (hFc.continuousOn.mapsTo_connectedComponentIn (qZf hp) hx)
    rwa [hFg p hp.1] at hmem
  have aaW0 : connectedComponentIn (R \ ⋃ i,S i) (g p) ⊆ g '' V := by
    intro x hx
    exact ⟨F x,hcover (fb1 hx),hgF x (connectedComponentIn_subset _ _ hx).1⟩
  have hFi : InjOn F (⋃ i,S i) := by
    have hSR : (⋃ i,S i) ⊆ R := iUnion_subset (fun i => (hSO i).trans (hOR i))
    intro x hx y hy hxy
    exact (hgF x (hSR hx)).symm.trans ((congrArg g hxy).trans (hgF y (hSR hy)))
  apply aaVt S sS hdis Hc C hC r hr hrv f hf
    (by intro j x; change g (r (C j x)) ∈ _ ↔ _; rw [hrv]; exact hcap j x)
    H hH O K W hO hOK hOR hSO hcenter (g p) aaW0 p Γ bsF
    (fun q t ht ht1 => ⟨(iQd q t ht ht1).1,mby (iQd q t ht ht1).2⟩)
    F hF hFi (fun x => (hFg (r x) (hBK (aLk x.property))).symm)
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Ann" => m9 8 1
local notation "Q0" => afz.trans ahg
def c5Z {ι : Type*}
    (e : ι → Qb X0 V3) (R : Set X0) (phi : C(H0, H0)) : Prop :=
  ∃ (P : ℝ → X0) (k : C(unitInterval, X0)),
    e5 e P (Icc (0 : ℝ) 1) ∧
    (∀ t : unitInterval, P t = k t) ∧ Topology.IsEmbedding k ∧
    range k ⊆ R ∧ (∀ t, k t ∈ frontier R ↔ t = 0 ∨ t = 1) ∧
    (∀ t, k t ∈ interior R ↔ t ≠ 0 ∧ t ≠ 1) ∧
    Nonempty (((q5 phi).comp k).HomotopyRel
      (ContinuousMap.const unitInterval (q5 phi (k 0)))
      ({0, 1} : Set unitInterval))
theorem c5Z.rrP
    {ι : Type*} {e : ι → Qb X0 V3} {R : Set X0}
    {phi psi : C(H0, H0)}
    (G : (q5 phi).HomotopyRel (q5 psi) (interior R)ᶜ)
    (failure : c5Z e R psi) :
    c5Z e R phi := by
  obtain ⟨P, k, hPL, hPk, hk, hkR, bbt, bFi, ⟨F⟩⟩ := failure
  let H : ((q5 phi).comp k).HomotopyRel
      ((q5 psi).comp k) ({0, 1} : Set unitInterval) := {
    toFun := fun z => G (z.1, k z.2)
    continuous_toFun := G.continuous.comp (continuous_fst.prodMk (k.continuous.comp continuous_snd))
    map_zero_left := fun t => G.apply_zero (k t)
    map_one_left := fun t => G.apply_one (k t)
    prop' := by
      intro s t ht
      exact G.eq_fst s ((bbt t).mpr ht).2 }
  have heq : q5 psi (k 0) = q5 phi (k 0) :=
    (G.fst_eq_snd ((bbt 0).mpr (Or.inl rfl)).2).symm
  refine ⟨P, k, hPL, hPk, hk, hkR, bbt, bFi, ?_⟩
  exact ⟨(H.trans F).cast rfl (congrArg (ContinuousMap.const unitInterval) heq)⟩
theorem ab4O
    {ι : Type*} {e : ι → Qb X0 V3} {R : Set X0}
    (phi : C(H0, H0)) (hR : IsClosed R)
    (j : ℝ × ℝ → X0) (hj : Topology.IsEmbedding (fun z : Ann => j z))
    (hjR : j '' Ann ⊆ R) (c : C(Ann, unitInterval × C0))
    (awT : dKk e R j phi c)
    (delta : ℝ) (theta : C0)
    (oA : ∀ z : Ann, q5 phi (j z) =
      bw4 delta delta theta (c z)) :
    c5Z e R phi := by
  let z : Ann := dO.ab3 false 0
  let xi := (c z).2
  obtain ⟨n, arc, param, hi, hPL, u7, i0I, _, oL, _, hmark⟩ := awT xi
  obtain ⟨i, _, _⟩ := mem_iUnion.mp (oL.symm.subset (show (c z).2 = xi from rfl))
  let k : C(unitInterval, X0) := ⟨fun t => j (arc i t), hj.continuous.comp (arc i).continuous⟩
  have zW (t : unitInterval) : (c (arc i t)).2 = xi :=
    oL.subset (mem_iUnion.mpr ⟨i, t, rfl⟩)
  have hconstant (t : unitInterval) : q5 phi (k t) =
      (Q0).symm ((xi, theta), (delta : C0)) := by
    change q5 phi (j (arc i t)) = _
    rw [oA]
    simp only [bw4, ContinuousMap.coe_mk, sub_self,
      zero_mul, zero_add, zW]
  have hkR : range k ⊆ R := by
    rintro _ ⟨t, rfl⟩
    exact hjR ⟨arc i t, (arc i t).property, rfl⟩
  have bbt (t : unitInterval) : k t ∈ frontier R ↔ t = 0 ∨ t = 1 := hmark i t
  have bFi (t : unitInterval) : k t ∈ interior R ↔ t ≠ 0 ∧ t ≠ 1 := by
    have hm := hkR ⟨t, rfl⟩
    have hf : k t ∈ frontier R ↔ k t ∉ interior R := by
      rw [hR.frontier_eq]
      exact and_iff_right hm
    rw [← not_or, ← bbt, hf, not_not]
  have heq : (q5 phi).comp k =
      ContinuousMap.const unitInterval (q5 phi (k 0)) := by
    apply ContinuousMap.ext
    intro t
    exact (hconstant t).trans (hconstant 0).symm
  exact ⟨j ∘ param i, k, i0I i, fun t => congrArg j (u7 i t),
    hj.comp (hi i), hkR, bbt, bFi,
    ⟨(ContinuousMap.HomotopyRel.refl ((q5 phi).comp k) _).cast rfl heq⟩⟩
def i0L {ι κ : Type*}
    (e : ι → Qb X0 V3) (d : κ → Qb X0 V3)
    (R : Set X0) (phi : C(H0, H0)) (u v alpha beta a b : ℝ) : Prop :=
  ∃ (n : Bool → ℕ) (j : (Σ s : Bool, Fin (n s)) → V2 → X0),
    (∀ s : Bool, (⋃ i : Fin (n s), j ⟨s, i⟩ '' Disk) =
      R ∩ aau phi ⁻¹' {((if s then v else u : ℝ) : C0)}) ∧
    Pairwise (fun i k => Disjoint (j i '' Disk) (j k '' Disk)) ∧
    (∀ i, e5 e (j i) Disk ∧
      Topology.IsEmbedding (fun z : Disk => j i z) ∧ MapsTo (j i) Disk R ∧
      (∀ z : Disk, j i z ∈ frontier R ↔ (z : V2) ∈ Rim) ∧
      Qh (j i '' Disk) ∧ IsPathConnected (j i '' Disk) ∧
      ∀ x ∈ j i '' Disk, connectedComponentIn
        (R ∩ aau phi ⁻¹' {((if i.1 then v else u : ℝ) : C0)}) x =
          j i '' Disk) ∧
    rrL e d R phi j
      (fun i => ((if i.1 then v else u : ℝ) : C0)) alpha beta a b
def d0p {ι κ : Type*}
    (e : ι → Qb X0 V3) (d : κ → Qb X0 V3)
    (phi : C(H0, H0)) (R : Set X0) (alpha beta : ℝ) : Prop :=
  ∃ a ∈ Ioo (p / 4) (p / 3), ∃ b ∈ Ioo (2 * p / 3) (3 * p / 4),
    (∀ theta ∈ ({a, b} : Set ℝ), bEk e R phi (theta : C0)) ∧
    ∃ (oF eta : C(H0, H0)) (A : Set X0)
      (n : Bool → ℕ) (j : (Σ s : Bool, Fin (n s)) → ℝ × ℝ → X0)
      (aeY awi : (Σ s : Bool, Fin (n s)) → ℝ)
      (f : (Σ s : Bool, Fin (n s)) → C(Ann, unitInterval × C0)),
      aa8 e d (acD (Fin 0) (Fin 3) L0 oF) ∧
      Nonempty (phi.HomotopyRel oF B0) ∧ Nonempty ((ContinuousMap.id H0).HomotopyRel oF B0) ∧
      Nonempty ((q5 phi).HomotopyRel (q5 oF) (interior R)ᶜ) ∧
      aa8 e d (acD (Fin 0) (Fin 3) L0 eta) ∧
      Nonempty (oF.HomotopyRel eta B0) ∧ Nonempty (phi.HomotopyRel eta B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel eta B0) ∧
      Nonempty ((q5 oF).HomotopyRel (q5 eta) (interior R)ᶜ) ∧
      Qh A ∧ A ⊆ interior R ∧
      (∀ x ∉ A, q5 eta x = q5 oF x) ∧
      rG eta = rG oF ∧
      wM eta = wM oF ∧
      R ⊆ rG oF ⁻¹' AddCircle.nV p alpha beta ∧
      frontier R ⊆ rG oF ⁻¹' {(alpha : C0), (beta : C0)} ∧
      b3M e R oF a b ∧
      (∀ s : Bool, alo e (R ∩ wM oF ⁻¹'
        AddCircle.nV p (if s then b else a) (if s then a + p else b))) ∧
      (∀ s : Bool,
        let N := R ∩ wM oF ⁻¹'
          AddCircle.nV p (if s then b else a) (if s then a + p else b)
        ∀ x : N, Function.Injective
          (FundamentalGroup.map (ContinuousMap.inclusion (inter_subset_left : N ⊆ R)) x)) ∧
      (∀ theta : C0, (frontier R ∩ wM oF ⁻¹' {theta}).Nonempty) ∧
      (∀ s : Bool, (⋃ i : Fin (n s), j ⟨s, i⟩ '' Ann) =
        R ∩ wM oF ⁻¹' {((if s then b else a : ℝ) : C0)}) ∧
      Pairwise (fun i k => Disjoint (j i '' Ann) (j k '' Ann)) ∧
      (∀ i, e5 e (j i) Ann ∧
        Topology.IsEmbedding (fun z : Ann => j i z) ∧
        (∀ z : Ann, depth 8 (z : ℝ × ℝ) = -1 ∨ depth 8 (z : ℝ × ℝ) = 1 ↔
          j i z ∈ frontier R) ∧
        aeY i ∈ ({alpha, beta} : Set ℝ) ∧ awi i ∈ ({alpha, beta} : Set ℝ) ∧
        aeY i ≠ awi i ∧ IsCoveringMap (f i) ∧
        (∀ z : Ann, q5 oF (j i z) =
          bw4 (aeY i) (awi i)
            ((if i.1 then b else a : ℝ) : C0) (f i z)) ∧
        dKk e R (j i) oF (f i)) ∧
      (∀ s : Bool, EqOn (q5 eta) (q5 oF)
        (frontier (R ∩ wM oF ⁻¹'
          AddCircle.nV p (if s then b else a) (if s then a + p else b)))) ∧
      ∀ s : Bool,
        let N := R ∩ wM oF ⁻¹'
          AddCircle.nV p (if s then b else a) (if s then a + p else b)
        ∃ u ∈ Ioo (p / 4) (p / 3), ∃ v ∈ Ioo (2 * p / 3) (3 * p / 4),
          (∀ t ∈ ({u, v} : Set ℝ), bVg e N oF (t : C0)) ∧
          cFd e N eta u v ∧
          kpW e d oF N eta u v ∧
          (∀ i0M : Bool,
            let T := N ∩ aau eta ⁻¹'
              AddCircle.nV p (if i0M then v else u) (if i0M then u + p else v)
            ∀ x : T, Subsingleton (FundamentalGroup T x)) ∧
          i0L e d N eta u v alpha beta
            (if s then b else a) (if s then a + p else b)
theorem ab2p
    {E ι κ : Type*} [Qa E] [Zero E]
    (e : ι → Qb X0 V3) (d : κ → Qb X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F0 : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} (hI : alo e R)
    {cut alpha beta : ℝ}
    (ha : cut < alpha) (hab : alpha < beta) (hb : beta < cut + p)
    (hR : R ⊆ rG phi ⁻¹' AddCircle.nV p alpha beta)
    (bex : frontier R ⊆ rG phi ⁻¹' {(alpha : C0), (beta : C0)})
    (a2j : ∀ x : R, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(R, X0)) x))
    {K : Set E} (hK : Qh K) (hne : K.Nonempty) {r : ℝ} (hr : 0 < r)
    (c : E × ℝ → X0)
    (hc : ContinuousOn c (K ×ˢ Icc (-r) r))
    (hi : Topology.IsEmbedding (fun z : (K ×ˢ Icc (-r) r : Set (E × ℝ)) => c z))
    (ho : IsOpen (c '' (K ×ˢ Ioo (-r) r)))
    (hzero : c '' (K ×ˢ ({0} : Set ℝ)) = frontier R)
    (kH : ∀ z ∈ K ×ˢ Icc (-r) r, c z ∈ R ↔ 0 ≤ z.2)
    (g : C(K, C0 × C0)) (hg : IsCoveringMap g)
    (ad7 : ∀ x : K, ∀ t ∈ Icc (-r) r,
      (Q0 (q5 phi (c (x, t)))).1 = g x) :
    d0p e d phi R alpha beta ∨
      c5Z e R phi := by
  classical
  let : Fact (0 < p) := ⟨by norm_num⟩
  obtain ⟨a, ha', b, hb', hreg, oF, n, j, alb, ⟨gYm⟩, ⟨dKi⟩, ⟨e44⟩,
      e45, geometry, ahw, hinj, fq, acg, hdis, aDX⟩ :=
    ab4P e d hd phi jw F0 hI
      ha hab hb hR bex a2j hK hne hr c hc hi ho hzero kH g hg ad7
  choose aeY hd0 awi hd1 f hf hvalue awT using fun i => (aDX i).2.2.2
  have hjR (i : Σ s : Bool, Fin (n s)) : j i '' Ann ⊆ R := by
    have hsub := subset_iUnion (fun k : Fin (n i.1) => j ⟨i.1, k⟩ '' Ann) i.2
    rw [acg] at hsub
    exact hsub.trans inter_subset_left
  by_cases b0H : ∃ i, aeY i = awi i
  · obtain ⟨i, b0H⟩ := b0H
    right
    apply c5Z.rrP e44
    exact ab4O oF hI.1.closed
      (j i) (aDX i).2.1 (hjR i) (f i) (awT i) (aeY i)
      ((if i.1 then b else a : ℝ) : C0) (fun z => by
        simpa only [← b0H] using hvalue i z)
  have gdm : ∀ i, aeY i ≠ awi i := fun i h => b0H ⟨i, h⟩
  have ha0 : 0 < a := by linarith [ha'.1]
  have hab0 : a < b := by linarith [ha'.2, hb'.1]
  have hb0 : b < p := by linarith [hb'.2]
  have nai : frontier R ⊆ rG oF ⁻¹' {(alpha : C0), (beta : C0)} := by
    intro x hx
    rw [mem_preimage, ← bw3, ← e44.fst_eq_snd hx.2,
      bw3]
    exact bex hx
  have hlocal := ab3R e d hd
    oF alb dKi hI.1 a2j ha0 hab0 hb0 geometry ahw hinj (fq a) n j acg
    (fun i => ⟨aeY i, awi i, f i, hf i, hvalue i⟩) ha hb e45
  obtain ⟨eta, A, hA, hAR, nT, jh, ⟨buz⟩, ⟨bh8⟩, ⟨d0q⟩,
      fO, kJ, terminal⟩ :=
    ab3z oF dKi
      ha0 hab0 hb0 geometry hlocal
  let N := fun s : Bool => R ∩ wM oF ⁻¹'
    AddCircle.nV p (if s then b else a) (if s then a + p else b)
  choose u hu v hv rrQ yP hreal using terminal
  have hN (s : Bool) : j3 e (N s) := (geometry.aHW s).1
  have duO (s : Bool) :
      EqOn (q5 eta) (q5 oF) (frontier (N s)) := by
    obtain ⟨bb7, _, _, _, _, _, _, _, _, _, ⟨ab4Q⟩, _, heq⟩ := hreal s
    intro x hx
    exact (heq ((hN s).closed.frontier_subset hx)).trans (ab4Q.fst_eq_snd hx.2).symm
  have kpZ (s : Bool) : ∀ x : N s, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(N s, X0)) x) := by
    let incl := ContinuousMap.inclusion (inter_subset_left : N s ⊆ R)
    let ambient : C(R, X0) := ⟨Subtype.val, continuous_subtype_val⟩
    intro x
    change Function.Injective (FundamentalGroup.map (ambient.comp incl) x)
    rw [FundamentalGroup.map_comp]
    exact (a2j (incl x)).comp (hinj s x)
  have naj (s : Bool) : (if s then (a + b) / 2 else 0) < (if s then b else a) := by
    cases s <;> dsimp <;> linarith
  have ab4R (s : Bool) : (if s then b else a) < (if s then a + p else b) := by
    cases s <;> dsimp <;> linarith
  have nak (s : Bool) : (if s then a + p else b) < (if s then (a + b) / 2 else 0) + p := by
    cases s <;> dsimp <;> linarith
  have kp0 (s : Bool) :
      N s ⊆ rG eta ⁻¹' AddCircle.nV p alpha beta := by
    rw [fO]
    exact inter_subset_left.trans e45
  have kp1 (s : Bool) : N s ⊆ wM eta ⁻¹'
      AddCircle.nV p (if s then b else a) (if s then a + p else b) := by
    rw [kJ]
    exact inter_subset_right
  have bUb (s : Bool) :
      ∀ t : Bool,
        let T := N s ∩ aau eta ⁻¹'
          AddCircle.nV p (if t then v s else u s) (if t then u s + p else v s)
        ∀ x : T, Subsingleton (FundamentalGroup T x) :=
    (hreal s).ab3J (hN s) (kpZ s)
      (by linarith [(hu s).1]) (by linarith [(hu s).2, (hv s).1])
      (by linarith [(hv s).2]) (rrQ s) ha hb (naj s) (nak s)
      (inter_subset_left.trans e45) inter_subset_right
  have alO (s : Bool) (x : X0) (hx : x ∈ frontier (N s)) :
      rG eta x ∈ ({(alpha : C0), (beta : C0)} : Set C0) ∨
      wM eta x ∈
        ({((if s then b else a : ℝ) : C0), ((if s then a + p else b : ℝ) : C0)} : Set C0) := by
    have hq1 : rG eta x = rG oF x :=
      congrArg (fun y => (Q0 y).2) (duO s hx)
    have hq2 : wM eta x = wM oF x :=
      congrArg (fun y => (Q0 y).1.2) (duO s hx)
    rw [hq1, hq2]
    exact geometry.rrR nai s x hx
  have oL : (⋃ i : Σ s : Bool, Fin (n s), j i '' Ann) =
      (R ∩ wM oF ⁻¹' {(a : C0)}) ∪
        (R ∩ wM oF ⁻¹' {(b : C0)}) := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨s, i⟩, hi⟩ := mem_iUnion.mp hx
      have hs := (acg s).subset (mem_iUnion.mpr ⟨i, hi⟩)
      cases s
      · exact Or.inl hs
      · exact Or.inr hs
    · rintro (hx | hx)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp ((acg false).symm.subset hx)
        exact mem_iUnion.mpr ⟨⟨false, i⟩, hi⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp ((acg true).symm.subset hx)
        exact mem_iUnion.mpr ⟨⟨true, i⟩, hi⟩
  have csR (s : Bool) :
      i0L e d (N s) eta (u s) (v s) alpha beta
        (if s then b else a) (if s then a + p else b) ∨
      c5Z e R eta := by
    have huv : ((u s) : C0) ≠ ((v s) : C0) := by
      intro heq
      have heq' := (AddCircle.coe_eq_coe_iff_of_mem_Ico
        (show u s ∈ Ico (0 : ℝ) (0 + p) by constructor <;> linarith [(hu s).1, (hu s).2])
        (show v s ∈ Ico (0 : ℝ) (0 + p) by constructor <;> linarith [(hv s).1, (hv s).2])).mp heq
      linarith [(hu s).2, (hv s).1]
    obtain ⟨m, disk, ab4S, ab4T, ab4U, good | bad⟩ :=
      (yP s).ab4H hd jh bh8 (hN s) huv ha hab hb
        (naj s) (ab4R s) (nak s) (kp0 s) (kp1 s) (alO s)
    · exact Or.inl ⟨m, disk, ab4S, ab4T, ab4U, good⟩
    · obtain ⟨i, hi⟩ := bad
      obtain ⟨P, k, hPL, hPk, hk, hkR, bbt, bFi, F, _⟩ :=
        ab4A oF eta hI.1 (hN s).closed
          inter_subset_left j (by rw [oL]; exact (geometry.aHW s).2.1)
          hdis (fun i => (aDX i).2.1) aeY awi
          (fun i => ((if i.1 then b else a : ℝ) : C0)) f hf hvalue awT
          (duO s) ha hab hb (naj s) (nak s) hd0 hd1 gdm nai
          (disk i) ((if i.1 then v s else u s : ℝ) : C0) hi
      exact Or.inr ⟨P, k, hPL, hPk, hk, hkR, bbt, bFi, ⟨F⟩⟩
  by_cases adX : ∀ s : Bool,
      i0L e d (N s) eta (u s) (v s) alpha beta
        (if s then b else a) (if s then a + p else b)
  · left
    refine ⟨a, ha', b, hb', hreg, oF, eta, A, n, j, aeY, awi, f,
      alb, ⟨gYm⟩, ⟨dKi⟩, ⟨e44⟩, jh, ⟨buz⟩, ⟨gYm.trans buz⟩, ⟨bh8⟩,
      ⟨d0q⟩, hA, hAR, nT, fO, kJ, e45, nai,
      geometry, ahw, hinj, fq, acg, hdis, ?_, duO, ?_⟩
    · intro i
      exact ⟨(aDX i).1, (aDX i).2.1, (aDX i).2.2.1,
        hd0 i, hd1 i, gdm i, hf i, hvalue i, awT i⟩
    · intro s
      exact ⟨u s, hu s, v s, hv s, rrQ s, yP s, hreal s, bUb s, adX s⟩
  · push Not at adX
    obtain ⟨s, hs⟩ := adX
    exact Or.inr (((csR s).resolve_left hs).rrP (e44.trans d0q))
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "Src" => aef.source
local notation "First" => Set.ofPred (fun x : P2 => depth 8 x = -1)
local notation "Last" => Set.ofPred (fun x : P2 => depth 8 x = 1)
theorem acvb
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qb X V3} {R W : Set X} (F : Bool → Set X)
    (hR : Qh R) (he : j3 e R) (hF : ∀ b, F b ⊆ frontier R)
    (aRc : IsOpen ((Subtype.val : frontier R → X) ⁻¹' F true))
    (bt9 : Disjoint (F false) (F true)) {f g : P2 → X}
    (hf : e5 e f Ann) (hg : e5 e g Ann)
    (hfi : InjOn f Ann) (hgi : InjOn g Ann) (hfR : MapsTo f Ann R) (hgR : MapsTo g Ann R)
    (hfp : ∀ x ∈ Ann, f x ∈ frontier R ↔ x ∈ frontier Ann)
    (hgp : ∀ x ∈ Ann, g x ∈ frontier R ↔ x ∈ frontier Ann)
    (aZ8 : ∀ x ∈ Ann, f x ∈ F false ↔ depth 8 x = -1)
    (a5U : ∀ x ∈ Ann, g x ∈ F false ↔ depth 8 x = -1)
    (bRR : MapsTo f (Ann ∩ Last) (F true)) (cFj : MapsTo g (Ann ∩ Last) (F true))
    (p : X) (hpoint : ((f '' Ann) ∩ (g '' Ann)) ∩ F false = {p})
    (fq : ∀ x ∈ Ann ∩ frontier Ann, f x ∈ g '' Ann →
      ∃ B : aes e (g '' Ann) (f '' Ann) (f x) true,
        (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) ∧
        ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier R ↔ (B.coordinates z).1.2 = 0)
    (hinterior : ∀ x ∈ Ann \ frontier Ann, f x ∈ g '' Ann →
      Nonempty (aes e (g '' Ann) (f '' Ann) (f x) false))
    (hW : IsOpen W) (hCW : f '' Ann ∩ g '' Ann ⊆ W) :
    ∃ k : P2 → X, e5 e k Ann ∧ IsEmbedding (fun x : Ann ↦ k x) ∧
      MapsTo k Ann R ∧ EqOn k f (Ann ∩ First) ∧ MapsTo k (Ann ∩ Last) (F true) ∧
      (∀ x ∈ Ann, k x ∈ frontier R ↔ x ∈ frontier Ann) ∧
      (∀ x ∈ Ann, k x ∈ F false ↔ depth 8 x = -1) ∧
      ((k '' Ann) ∩ (g '' Ann)) ∩ F false = {p} ∧
      Ann ∩ k ⁻¹' (g '' Ann) ⊆ Ann ∩ f ⁻¹' (g '' Ann) ∧
      EqOn k f (Ann ∩ k ⁻¹' (g '' Ann)) ∧
      (∀ x ∈ Ann ∩ frontier Ann, k x ∈ g '' Ann →
        ∃ B : aes e (g '' Ann) (k '' Ann) (k x) true,
          (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) ∧
          ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier R ↔ (B.coordinates z).1.2 = 0) ∧
      (∀ x ∈ Ann \ frontier Ann, k x ∈ g '' Ann →
        Nonempty (aes e (g '' Ann) (k '' Ann) (k x) false)) ∧
      c8 ℝ (Ann ∩ g ⁻¹' (k '' Ann))
        ((Ann ∩ g ⁻¹' (k '' Ann)) ∩ frontier Ann) ∧
      ∃ V : af0 e R W Ann Ann
          (Ann ∩ g ⁻¹' (k '' Ann)) (Ann ∩ k ⁻¹' (g '' Ann)) g k,
        V.map ((0, 0), 0) = p ∧ V.map ((0, 0), 1) ∈ F true ∧
        (∀ t ∈ Icc (0 : ℝ) 1, V.map ((0, 0), t) ∈ F false ↔ t = 0) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, V.map ((0, 0), t) ∈ F true ↔ t = 1) ∧
        (∀ q ∈ Src, depth 8 (V.first q) = -1 ↔ q.1 = 0) ∧
        (∀ q ∈ Src, depth 8 (V.first q) = 1 ↔ q.1 = 1) ∧
        (∀ q ∈ Src, depth 8 (V.second q) = -1 ↔ q.1 = 0) ∧
        (∀ q ∈ Src, depth 8 (V.second q) = 1 ↔ q.1 = 1) ∧
        ∃ H : unitInterval ≃ₜ (Ann ∩ g ⁻¹' (k '' Ann) : Set P2),
          H.f8 ∧ H.symm.f8 ∧ g (H 0) = p ∧ g (H 1) ∈ F true ∧
          (∀ t : unitInterval, g (H t) ∈ frontier R ↔ t = 0 ∨ t = 1) ∧
          (∀ t : unitInterval, g (H t) ∈ F false ↔ t = 0) ∧
          Nat.card (ConnectedComponents (Ann ∩ g ⁻¹' (k '' Ann) : Set P2)) = 1 := by
  obtain ⟨k, hk, hki, hkR, eAn, ger, hkp, dij, dKs, cwq, cpk,
    hkb, bFi, ⟨U⟩, hball, H, hH, hHi, h0, h1, cW, hmark, hcount⟩ :=
    acvc F hR he hF aRc bt9
      hf hg hfi hgi hfR hgR hfp hgp aZ8 a5U bRR cFj p hpoint fq hinterior hW hCW
  have hlast : (((k '' Ann) ∩ (g '' Ann)) ∩ F true).Nonempty :=
    ⟨g (H 1), ⟨(H 1).property.2, H 1, (H 1).property.1, rfl⟩, h1⟩
  obtain ⟨V, hv0, hv1, kf8, acvd, eqV, dh2, i2u, eqW⟩ :=
    U.acve F hF bt9 hkp hgp dij a5U cFj p dKs hlast
  exact ⟨k, hk, hki, hkR, eAn, ger, hkp, dij, dKs, cwq, cpk,
    hkb, bFi, hball, V, hv0, hv1, kf8, acvd, eqV, dh2, i2u, eqW,
    H, hH, hHi, h0, h1, cW, hmark, hcount⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bsa
open aht aht.aAr aqN aef
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
theorem acob
    {X ι E₀ E₁ : Type*} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {e : ι → OpenPartialHomeomorph X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁)
    (hR : IsCompact R) (hI : alo e R) (hconn : IsPreconnected R)
    {r w : ℝ} (hw : 0 < w) (hr1 : r < 1)
    {j : Bool → V2 → X}
    (P : ∀ b, uY e (R \ U.map '' akT r) (j b))
    (F : Bool → V2 × ℝ → X) (ρ : Bool → ℝ)
    (hρ : ∀ b, 0 < ρ b) (hρr : ∀ b, ρ b < r) (hwρ : ∀ b, w/ρ b ≤ 1)
    (hmark : ∀ b, ∀ z ∈ Rim, ∀ s ∈ J,
      (P b).map (z,s) = F b (z,(w/ρ b)*s))
    (amI : ∀ side b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F side (aCo b t,s) = aIW U r (ρ side) 0 1 side b (s,t))
    (ahi : ∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
      F side (z,s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t)
    (hdis : Disjoint ((P false).map '' (Disk ×ˢ J)) ((P true).map '' (Disk ×ˢ J)))
    (hopen : ∀ b, ∀ v : ℝ, 0 < v → v ≤ 1 →
      IsOpen ((Subtype.val : ↥(R \ U.map '' akT r) → X) ⁻¹'
        ((P b).map '' (Disk ×ˢ Ioo (-v) v))))
    {g₀ : E₀ → X} {g₁ : E₁ → X} {c₀ q₀ : Set E₀} {c₁ q₁ : Set E₁}
    (hc₀ : c8 P2 c₀ q₀) (hc₁ : c8 P2 c₁ q₁)
    (hg₀ : e5 e g₀ c₀) (hg₁ : e5 e g₁ c₁)
    (hi₀ : InjOn g₀ c₀) (hi₁ : InjOn g₁ c₁)
    (cL5 : (⋃ i, aOc U (P false) (P true) r w i '' (I ×ˢ {0})) = g₀ '' q₀)
    (c59 : (⋃ i, aOc U (P false) (P true) r w i '' (I ×ˢ {1})) = g₁ '' q₁)
    (aWG : ((⋃ i : Bool × Bool, U.map '' panel r (w/2) i) ∪
      ((P false).agy ∪ (P true).agy)) ∩ (g₀ '' c₀) = g₀ '' q₀)
    (a4L : ((⋃ i : Bool × Bool, U.map '' panel r (w/2) i) ∪
      ((P false).agy ∪ (P true).agy)) ∩ (g₁ '' c₁) = g₁ '' q₁)
    (eCB : Disjoint (g₀ '' c₀) (g₁ '' c₁))
    (e5r : g₀ '' c₀ ⊆ frontier R \
      (U.map '' akT r ∪ (P false).acw ∪ (P true).acw))
    (e5s : g₁ '' c₁ ⊆ frontier R \
      (U.map '' akT r ∪ (P false).acw ∪ (P true).acw)) :
    let B := ((⋃ i : Bool × Bool, U.map '' panel r (w/2) i) ∪
      ((P false).agy ∪ (P true).agy)) ∪ ((g₀ '' c₀) ∪ (g₁ '' c₁))
    ∃ Q₁ : uY e (P false).vY (j true),
      Q₁.map = (P true).map ∧
      Q₁.vY = R \ (U.map '' akT r ∪ (P false).acw ∪ (P true).acw) ∧
      IsCompact Q₁.vY ∧ alo e Q₁.vY ∧
      frontier Q₁.vY = B ∧ Nonempty (adW e Q₁.vY B) := by
  dsimp only
  have hr : 0 < r := (hρ false).trans (hρr false)
  have hQ := aht.af0.dKq U hR hI.1 hr hr1.le
  have hIQ := aht.af0.aclb U hR hI hr hr1
  have aEU : IsOpen ((Subtype.val : ↥(R \ U.map '' akT r) → X) ⁻¹'
      (P false).acw) := hopen false (1/2) (by norm_num) (by norm_num)
  obtain ⟨Q₁,hmap,he₀,rzm,he₁,neu,nev,bkR,ctT,gYW,a8F,hne⟩ :=
    rxh (P false) (P true) hQ hIQ.1 aEU hdis (hopen true)
  have hI₀ := (P false).ryb hQ rzm hIQ
  have hI₁ := Q₁.ryb rzm neu hI₀
  have dRt : Q₁.acw = (P true).acw := by
    unfold uY.acw
    rw [hmap]
  have krN : Q₁.agy = (P true).agy := by
    unfold uY.agy
    rw [hmap]
  have iL6 : Disjoint (P false).wR (P true).wR := by
    simpa only [uY.wR,hmap] using nev
  obtain ⟨sph⟩ := acoH U hR hI.1 hw hr1.le
    P F ρ hρ hρr hwρ hmark amI ahi iL6 hc₀ hc₁ hg₀ hg₁ hi₀ hi₁
    cL5 c59 aWG a4L eCB
  obtain ⟨cW,o7⟩ := acoJ U hR hI.1 hw hr1.le
    P F ρ hρ hρr hwρ hmark amI ahi Q₁ hmap nev aEU bkR
  have b24 : ((⋃ i : Bool × Bool, U.map '' panel r (w/2) i) ∪
      ((P false).agy ∪ (P true).agy)) ∪ ((g₀ '' c₀) ∪ (g₁ '' c₁)) ⊆
      frontier Q₁.vY := by
    rw [cW]
    exact union_subset subset_union_right
      ((union_subset e5r e5s).trans subset_union_left)
  obtain ⟨x,hx⟩ := sph.isConnected.nonempty
  obtain ⟨_,_,_,_,hSP,_,gYf,_,hball,_⟩ :=
    acoE neu hI₁ b24 sph x hx
  have bIB : x ∈ Q₁.vY := hI₁.1.closed.frontier_subset (b24 hx)
  have ayS : U.map '' arn r \ ((P false).acw ∪ Q₁.acw) ⊆
      connectedComponentIn Q₁.vY x := by
    rw [dRt,i2k U hR hI.1 hw hr1.le P F ρ hρ hρr
      hwρ hmark amI ahi]
    exact (subset_union_left.trans subset_union_left).trans hSP
  have j6 : (P false).agy ∪ Q₁.agy ⊆ connectedComponentIn Q₁.vY x := by
    rw [krN]
    exact (subset_union_right.trans subset_union_left).trans hSP
  have oL := aclY U hR hI.1 hconn hr hr1.le
    (P false) Q₁ nev aEU bkR he₁ bIB ayS j6
  rw [oL] at gYf hball
  exact ⟨Q₁,hmap,o7,neu,hI₁,gYf,hball⟩
end PoincareMT.aY.dO.Annuli.bsa
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
open aht.aAr
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "E" => (V2 × ℝ)
theorem rex
    (H : (Bool × Bool) → aPo ≃ₜ aPo)
    (hH : ∀ i, (H i).f8)
    (nT : ∀ i (p : aPo), (p : P2) ∈ frontier aPo → H i p = p) :
    ∃ G : bzo ≃ₜ bzo, G.f8 ∧
      (∀ i (p : aPo),
        (G ⟨bNF i p, e3V ▸
          mem_iUnion.mpr ⟨i,mem_image_of_mem (bNF i) p.property⟩⟩ : E) =
          bNF i (H i p)) ∧
      ∀ x : bzo, (x : E).2 = 0 ∨ (x : E).2 = -(1/2 : ℝ) ∨ (x : E).2 = 1/2 →
        G x = x := by
  classical
  choose C hC aMK using acjy
  let D (i : Bool × Bool) : dvx i ≃ₜ dvx i :=
    (C i).symm.trans ((H i).trans (C i))
  have hD (i : Bool × Bool) : (D i).f8 :=
    (hC i).symm.trans ((hH i).trans (hC i))
  have bvi (i : Bool × Bool) (p : aPo) :
      (D i (C i p) : E) = bNF i (H i p) := by
    simp only [D,Homeomorph.trans_apply,Homeomorph.symm_apply_apply,aMK]
  have hfix (i j : Bool × Bool) (hij : i ≠ j) (x : dvx i)
      (hxj : (x : E) ∈ dvx j) : D i x = x := by
    let p := (C i).symm x
    have hv : bNF i p = (x : E) := by
      rw [← aMK, (C i).apply_symm_apply]
    obtain ⟨q,hq,abR⟩ := hxj
    have ah0 := acjz hij p.property hq (hv.trans abR.symm)
    have hHp := nT i p ah0
    apply Subtype.ext
    change (C i (H i p) : E) = (x : E)
    rw [hHp,aMK]
    exact hv
  have adq (i j : Bool × Bool) (x : dvx i) :
      (x : E) ∈ dvx j ↔ (D i x : E) ∈ dvx j := by
    by_cases hij : i=j
    · subst j
      exact iff_of_true x.property (D i x).property
    constructor
    · intro hx
      rw [hfix i j hij x hx]
      exact hx
    · intro hx
      have h := (D i).injective (hfix i j hij (D i x) hx)
      simpa only [h] using hx
  have hagree (i j : Bool × Bool) (x : E) (hi : x ∈ dvx i)
      (hj : x ∈ dvx j) : (D i ⟨x,hi⟩ : E) = D j ⟨x,hj⟩ := by
    by_cases hij : i=j
    · subst j; rfl
    rw [hfix i j hij ⟨x,hi⟩ hj,hfix j i (Ne.symm hij) ⟨x,hj⟩ hi]
  obtain ⟨G,hG,axV⟩ :=
    Homeomorph.cwF dvx dvx D hD adq hagree
  let G' : bzo ≃ₜ bzo :=
    (Homeomorph.setCongr e3V.symm).trans
      (G.trans (Homeomorph.setCongr e3V))
  have hG' : G'.f8 := hG.setCongr e3V e3V
  have aas (i : Bool × Bool) (p : aPo) :
      (G' ⟨bNF i p, e3V ▸
        mem_iUnion.mpr ⟨i,mem_image_of_mem (bNF i) p.property⟩⟩ : E) =
          bNF i (H i p) := by
    have h := axV i (C i p)
    rw [bvi] at h
    convert h using 1
    apply congrArg (fun x ↦ (G x : E))
    exact Subtype.ext (aMK i p).symm
  refine ⟨G',hG',aas,?_⟩
  intro x hx
  have cRE : (x : E) ∈ ⋃ i, dvx i := e3V.symm ▸ x.property
  obtain ⟨i,p,hp,hpv⟩ := mem_iUnion.mp cRE
  have cwt : p.2=0 ∨ p.2=1/2 := by
    have hv := congrArg Prod.snd hpv
    change sign i.2 * p.2 = (x : E).2 at hv
    cases ha : i.2 <;> simp only [ha,sign,Bool.false_eq_true,if_false,if_true,
      one_mul,neg_one_mul] at hv
    all_goals rcases hx with hx | hx | hx
    all_goals first | exact Or.inl (by linarith) | exact Or.inr (by linarith [hp.2.1])
  have ah0 : p ∈ frontier aPo := by
    rw [aPo,cji (by norm_num) (by norm_num)]
    rcases cwt with hz | hz
    · exact Or.inl (Or.inl ⟨hp.1,hz⟩)
    · exact Or.inl (Or.inr ⟨hp.1,hz⟩)
  have hv := aas i ⟨p,hp⟩
  rw [nT i ⟨p,hp⟩ ah0] at hv
  apply Subtype.ext
  convert hv.trans hpv using 1
  apply congrArg (fun y ↦ (G' y : E))
  exact Subtype.ext hpv.symm
end PoincareMT.aY.dO.Annuli.aqN
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
open aht.aAr
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem fyA.acjK
    {X ι : Type*} [Qa X]
    {e : ι → Qb X V3} {Q : Set X} {j : V2 → X}
    {P : uY e Q j} {F : P2 → X} {b : Bool}
    (L : fyA P F (a2l b)) :
    ∃ (orientation : Bool) (v : ℝ), 0 < v ∧ v < 1/2 ∧ v ≤ L.width ∧
      ∃ H : Bool → aPo ≃ₜ aPo,
        (∀ a, (H a).f8) ∧
        (∀ a (p : aPo), (p : P2) ∈ frontier aPo → H a p=p) ∧
        (∀ (a : Bool) (p : aPo), (p : P2) ∈ cxt v →
          P.map (aEg b (H a p : P2).1,sign a * (H a p : P2).2) =
            F (sign orientation * (sign a*(p : P2).2),(p : P2).1)) := by
  classical
  obtain ⟨w,g,hw,hwL,hg,hi,hmap,hcenter,aar,hzero⟩ := L.acjL
  obtain ⟨o,hG,hGi,hGc,hGz,hGp,hGn⟩ :=
    acjG hw hg hi hcenter hzero
  have a6r : MapsTo (g ∘ duQ o) (parameter w)
      (Ioo (-(1/2 : ℝ)) (3/2) ×ˢ Ioo (-(1/2 : ℝ)) (1/2)) :=
    fun _ hp => hmap ((i12 o).mpr hp)
  have hws : w ≤ 1/2 := hwL.trans L.small
  choose H hH hvalue afW amm using fun a =>
    acjH hw hws hG hGi a6r hGc hGz hGp hGn a
  refine ⟨o,w/2,half_pos hw,by linarith,by linarith,H,hH,afW,?_⟩
  intro a p hp
  have acjM : (sign o*(sign a*(p : P2).2),(p : P2).1) ∈ parameter w := by
    refine ⟨?_,hp.1⟩
    cases o <;> cases a <;> simp only [sign,Bool.false_eq_true,if_false,if_true,
      one_mul,neg_one_mul,neg_neg,mem_Icc]
    all_goals constructor <;> linarith [hp.2.1,hp.2.2]
  have hv := hvalue a ⟨p,hp⟩
  have jU :
      (aEg b (H a p : P2).1,sign a * (H a p : P2).2) =
      (aEg b (g (sign o*(sign a*(p : P2).2),(p : P2).1)).1,
        (g (sign o*(sign a*(p : P2).2),(p : P2).1)).2) := by
    rw [hv]
    cases a <;> simp [sign]
  exact (congrArg P.map jU).trans (aar _ acjM)
end PoincareMT.aY.dO.Annuli.aqN
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bgt
open aht aht.aAr aqN aef
open bsa
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Rim" => sphere (0 : V2) 1
variable {X ι : Type*} [Qa X] [T2Space X]
  {e : ι → Qb X V3} {R W Q : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X} {j : Bool → V2 → X}
theorem acmD
    (U : af0 e R W S T C D f₀ f₁)
    {r w : ℝ} (hw : 0 < w) (hwr : w / 2 < r)
    (P : ∀ b, uY e (R \ U.map '' akT r) (j b))
    (HN : ((⋃ k, range (a4Z U P r k)) × I) ≃ₜ
      (⋃ k, range (a0g U P r k)))
    (hvalue : ∀ k x t, (HN (⟨a4Z U P r k x,
      mem_iUnion.mpr ⟨k,mem_range_self x⟩⟩,t) : X) =
        a0g U P r k (x,t))
    (b : V2 × ℝ → X)
    (p8 : ∀ i (s : ℝ), s ∈ Icc (i.val : ℝ) (i.val + 1) →
      ∀ t ∈ I,
        b (afP.av8
          ((s : ℝ) : AddCircle (4 * (2 : ℝ))),t) =
          aOc U (P false) (P true) r w i (s - i.val,t)) :
    ∃ rmap : (Rim : Set V2) → (⋃ k, range (a4Z U P r k)),
      (∀ z t, (HN (rmap z,t) : X) = b (z.1,t.1)) ∧
      (∀ x t, (HN (x,t) : X) ∈
        range (fun p : (Rim : Set V2) × I => b (p.1.1,p.2.1)) ↔
          ∃ z, rmap z = x) := by
  have jU (z : (Rim : Set V2)) :
      ∃ p : Fin 8 × I, ∃ hp :
          aOc U (P false) (P true) r w p.1 (p.2,0) ∈
            ⋃ k, range (a4Z U P r k),
        ∀ t : I, (HN (⟨aOc U (P false) (P true) r w p.1
          (p.2,0),hp⟩,t) : X) = b (z.1,t.1) := by
    letI : Fact (0 < 4 * (2 : ℝ)) := ⟨by norm_num⟩
    obtain ⟨θ,hθ⟩ := afP.av8.surjective
      ⟨z.1,z.2⟩
    let s := AddCircle.equivIco (4 * (2 : ℝ)) 0 θ
    have hs : (s : ℝ) ∈ Icc (0 : ℝ) 8 := by
      exact ⟨s.property.1,by
        have j4 := s.property.2.le
        norm_num only [show (4 : ℝ) * 2 = 8 by norm_num] at j4 ⊢
        exact j4⟩
    have hsθ : ((s : ℝ) : AddCircle (4 * (2 : ℝ))) = θ :=
      AddCircle.coe_equivIco
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cFi.gd3.symm.subset
      (show ((s : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 8 ×ˢ I from
        ⟨hs,by norm_num⟩))
    let x : I := ⟨(s : ℝ) - i.val,⟨by linarith [hi.1.1],by linarith [hi.1.2]⟩⟩
    obtain ⟨hp,bGc⟩ := acmE U P hw hwr HN hvalue i
      (x := (x : ℝ)) x.property
    refine ⟨(i,x),hp,?_⟩
    intro t
    change (HN (⟨aOc U (P false) (P true) r w i
      ((x : ℝ),0),hp⟩,t) : X) = b (z.1,t.1)
    calc
      (HN (⟨aOc U (P false) (P true) r w i
          ((x : ℝ),0),hp⟩,t) : X) =
          aOc U (P false) (P true) r w i ((x : ℝ),t.1) := bGc t
      _ = b (z.1,t.1) := by
        have hh := p8 i (s : ℝ) hi.1 t t.property
        rw [hsθ,hθ] at hh
        exact hh.symm
  choose c hc using jU
  choose b7N ccw using hc
  let rmap : (Rim : Set V2) → (⋃ k, range (a4Z U P r k)) :=
    fun z => ⟨aOc U (P false) (P true) r w (c z).1
      ((c z).2,0),b7N z⟩
  refine ⟨rmap,?_,?_⟩
  · intro z t
    exact ccw z t
  · intro x t
    constructor
    · rintro ⟨p,hp⟩
      have hEq : (HN (x,t) : X) = (HN (rmap p.1,p.2) : X) := by
        calc
          (HN (x,t) : X) = b (p.1.1,p.2.1) := hp.symm
          _ = (HN (rmap p.1,p.2) : X) := (ccw p.1 p.2).symm
      have hsub : (x,t) = (rmap p.1,p.2) := HN.injective (Subtype.ext hEq)
      exact ⟨p.1,(congrArg Prod.fst hsub).symm⟩
    · rintro ⟨z,hzx⟩
      subst x
      exact ⟨(z,t),(ccw z t).symm⟩
end PoincareMT.aY.dO.Annuli.bgt
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bgt
open aht aht.aAr aqN aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
def b3R
    {X ι : Type*} [Qa X]
    {e : ι → Qb X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁) (r : ℝ)
    {j : Bool → V2 → X}
    (P : ∀ b, uY e (R \ U.map '' akT r) (j b)) (t : ℝ) : Set X :=
  (U.map '' ((Ioo (-r) r ×ˢ Ioo (-r) r) ×ˢ {t})) ∪
    ⋃ b : Bool, a40 (P b) '' ((I ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) ×ˢ {t})
end PoincareMT.aY.dO.Annuli.bgt
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bgt
open aht aht.aAr aqN aef bsa
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qa X] [T2Space X]
  {e : ι → Qb X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X}
omit [T2Space X] in
theorem ned
    (U : af0 e R W S T C D f₀ f₁)
    {Q : Set X} {j : Bool → V2 → X}
    (P : ∀ b, uY e Q (j b)) (r : ℝ) (t : I) :
    (⋃ i, range (fun z => a0g U P r i (z,t))) =
      U.map '' (bbB r ×ˢ {(t : ℝ)}) ∪
        ⋃ b : Bool, a40 (P b) '' (bRo ×ˢ {(t : ℝ)}) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,z,rfl⟩ := mem_iUnion.mp hx
    cases i with
    | none => exact Or.inl ⟨(z,t),⟨z.property,rfl⟩,rfl⟩
    | some b => exact Or.inr (mem_iUnion.mpr ⟨b,⟨(z,t),⟨z.property,rfl⟩,rfl⟩⟩)
  · rintro (hx | hx)
    · obtain ⟨⟨z,s⟩,⟨hz,hs⟩,rfl⟩ := hx
      have hst : s = t := hs
      subst s
      exact mem_iUnion.mpr ⟨none,⟨⟨z,hz⟩,rfl⟩⟩
    · obtain ⟨b,⟨⟨z,s⟩,⟨hz,hs⟩,rfl⟩⟩ := mem_iUnion.mp hx
      have hst : s = t := hs
      subst s
      exact mem_iUnion.mpr ⟨some b,⟨⟨z,hz⟩,rfl⟩⟩
theorem acm0
    (U : af0 e R W S T C D f₀ f₁)
    {r w : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {j : Bool → V2 → X}
    (P : ∀ b, uY e (R \ U.map '' akT r) (j b))
    (F : Bool → V2 × ℝ → X) (ρ : Bool → ℝ)
    (hmark : ∀ b, ∀ z ∈ Rim, ∀ s ∈ J,
      (P b).map (z,s) = F b (z,(w/ρ b)*s))
    (amI : ∀ side b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F side (aCo b t,s) = aIW U r (ρ side) 0 1 side b (s,t))
    (t : I) : IsPreconnected (⋃ i, range (fun z => a0g U P r i (z,t))) := by
  rw [ned]
  let A := U.map '' (bbB r ×ˢ {(t : ℝ)})
  let B := fun b => a40 (P b) '' (bRo ×ˢ {(t : ℝ)})
  have hA : IsPreconnected A :=
    (((convex_Icc (-r) r).prod (convex_Icc (-r) r)).isPreconnected.prod
      isPreconnected_singleton).image U.map
        (U.pl.continuousOn.mono (fun z hz => bHl hr1 ⟨hz.1,hz.2 ▸ t.property⟩))
  have hB (b : Bool) : IsPreconnected (B b) :=
    (((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-(1/2 : ℝ)) (1/2))).isPreconnected.prod
      isPreconnected_singleton).image (a40 (P b))
        ((cW2 (P b)).1.continuousOn.mono (fun z hz => ⟨hz.1,hz.2 ▸ t.property⟩))
  have kS (b : Bool) : ∃ x ∈ A, x ∈ B b := by
    let z : P2 × ℝ := ((r,if b then -r else r),t)
    refine ⟨U.map z,⟨z,⟨⟨⟨by linarith,le_rfl⟩,?_⟩,rfl⟩,rfl⟩,?_⟩
    · cases b <;> dsimp [z] <;> constructor <;> linarith
    · refine ⟨((1,0),t),⟨⟨by norm_num,by norm_num⟩,rfl⟩,?_⟩
      have harm := i2i (P b) false 0 t
      simp only [Bool.false_eq_true,if_false] at harm
      rw [harm,hmark b _ (e5l false t.property) 0 (by norm_num)]
      simp only [mul_zero]
      rw [amI b false t t.property 0 (by norm_num)]
      cases b <;> simp [aIW,cM5,a2n,
        bEl,bpI,sign,z]
  obtain ⟨x,hxA,hxB⟩ := kS false
  obtain ⟨y,hyA,hyB⟩ := kS true
  have h := (hA.union x hxA hxB (hB false)).union y (Or.inl hyA) hyB (hB true)
  have acm1 : (⋃ b, B b) = B false ∪ B true := by
    ext x
    simp only [mem_iUnion,Bool.exists_bool,mem_union]
  change IsPreconnected (A ∪ ⋃ b, B b)
  rw [acm1,← union_assoc]
  exact h
variable (U : af0 e R W S T C D f₀ f₁)
  (hR : Qh R) (he : j3 e R)
  {r w : ℝ} (hw : 0 < w) (hr1 : r ≤ 1)
  {j : Bool → V2 → X}
  (P : ∀ b, uY e (R \ U.map '' akT r) (j b))
  (F : Bool → V2 × ℝ → X) (ρ : Bool → ℝ)
  (hρ : ∀ b, 0 < ρ b) (hρr : ∀ b, ρ b < r) (hwρ : ∀ b, w/ρ b ≤ 1)
  (hmark : ∀ b, ∀ z ∈ Rim, ∀ s ∈ J, (P b).map (z,s) = F b (z,(w/ρ b)*s))
  (amI : ∀ side b : Bool, ∀ t ∈ I, ∀ s ∈ J,
    F side (aCo b t,s) = aIW U r (ρ side) 0 1 side b (s,t))
  (ahi : ∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
    F side (z,s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t)
include hR he hw hr1 F ρ hρ hρr hwρ hmark amI ahi
theorem gd4
    (t : I) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) :
    (⋃ i, range (fun z => a0g U P r i (z,t))) ⊆
      connectedComponentIn (frontier R) (U.map ((0,0),t)) := by
  have hr := (hρ false).trans (hρr false)
  apply (acm0 U hr hr1 P F ρ hmark amI t).subset_connectedComponentIn
  · exact mem_iUnion.mpr ⟨none,⟨⟨(0,0),⟨⟨by linarith,hr.le⟩,⟨by linarith,hr.le⟩⟩⟩,rfl⟩⟩
  · rintro x hx
    obtain ⟨i,z,rfl⟩ := mem_iUnion.mp hx
    exact (krO U hR he hw hr1 P F ρ hρ hρr hwρ
      hmark amI ahi i z.property t.property).mpr ht
theorem acm2
    (hwr : w/2 < r) (i : Fin 8) {x t : ℝ} (hx : x ∈ I) (ht : t ∈ I) :
    aOc U (P false) (P true) r w i (x,t) ∈ frontier R ↔ t = 0 ∨ t = 1 := by
  obtain ⟨k,q,hq,hv⟩ := i2j U P hw hwr i hx
  rw [hv]
  exact krO U hR he hw hr1 P F ρ hρ hρr hwρ
    hmark amI ahi k hq ht
theorem ryL
    (hwr : w/2 < r) (t : ℝ) (ht : t = 0 ∨ t = 1) :
    (⋃ i, aOc U (P false) (P true) r w i '' (I ×ˢ {t})) ⊆
      connectedComponentIn (frontier R) (U.map ((0,0),t)) := by
  have htI : t ∈ I := by rcases ht with rfl | rfl <;> norm_num
  apply Subset.trans ?_ (gd4 U hR he hw hr1
    P F ρ hρ hρr hwρ hmark amI ahi ⟨t,htI⟩ ht)
  intro y hy
  obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hy
  have hzt : z.2 = t := hz.2
  obtain ⟨k,q,hq,hv⟩ := i2j U P hw hwr i hz.1
  refine mem_iUnion.mpr ⟨k,⟨⟨q,hq⟩,?_⟩⟩
  change bgv U P k (q,t) = aOc U (P false) (P true) r w i (z.1,z.2)
  rw [hzt]
  exact (hv t).symm
theorem acm3
    (hwr : w/2 < r)
    (aDj : connectedComponentIn (frontier R) (U.map ((0,0),0)) ≠
      connectedComponentIn (frontier R) (U.map ((0,0),1)))
    (t : ℝ) (ht : t = 0 ∨ t = 1) :
    (⋃ i, aOc U (P false) (P true) r w i '' (I ×ˢ I)) ∩
      connectedComponentIn (frontier R) (U.map ((0,0),t)) =
        ⋃ i, aOc U (P false) (P true) r w i '' (I ×ˢ {t}) := by
  have bBh := ryL U hR he hw hr1 P F ρ hρ hρr hwρ
    hmark amI ahi hwr
  apply Subset.antisymm
  · rintro y ⟨hy,hyt⟩
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hy
    have cW := connectedComponentIn_subset (frontier R) (U.map ((0,0),t)) hyt
    have f07 := (acm2 U hR he hw hr1 P F ρ hρ hρr hwρ
      hmark amI ahi hwr i hz.1 hz.2).mp cW
    have hzs := bBh z.2 f07 (mem_iUnion.mpr ⟨i,⟨z,⟨hz.1,rfl⟩,rfl⟩⟩)
    have heq := (connectedComponentIn_eq hzs).trans (connectedComponentIn_eq hyt).symm
    have hzt : z.2 = t := by
      rcases f07 with hs | hs <;> rcases ht with ht | ht
      · exact hs.trans ht.symm
      · exact False.elim (aDj (by simpa only [hs,ht] using heq))
      · exact False.elim (aDj (by simpa only [hs,ht] using heq.symm))
      · exact hs.trans ht.symm
    exact mem_iUnion.mpr ⟨i,⟨z,⟨hz.1,hzt⟩,rfl⟩⟩
  · intro y hy
    refine ⟨?_,bBh t ht hy⟩
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hy
    refine mem_iUnion.mpr ⟨i,⟨z,⟨hz.1,?_⟩,rfl⟩⟩
    have hzt : z.2 = t := hz.2
    rw [hzt]
    rcases ht with rfl | rfl <;> norm_num
theorem ryF
    (hwr : w/2 < r)
    (aDj : connectedComponentIn (frontier R) (U.map ((0,0),0)) ≠
      connectedComponentIn (frontier R) (U.map ((0,0),1)))
    (t : ℝ) (ht : t = 0 ∨ t = 1) :
    ((⋃ i : Bool × Bool, U.map '' panel r (w/2) i) ∪
      ((P false).agy ∪ (P true).agy)) ∩
      connectedComponentIn (frontier R) (U.map ((0,0),t)) =
        ⋃ i, aOc U (P false) (P true) r w i '' (I ×ˢ {t}) := by
  rw [← krK U (P false) (P true) hR he hw hwr hr1]
  exact acm3 U hR he hw hr1 P F ρ hρ hρr hwρ
    hmark amI ahi hwr aDj t ht
end PoincareMT.aY.dO.Annuli.bgt
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bgt
open aht aht.aAr aqN aef
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qa X] [T2Space X]
  {e : ι → Qb X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X}
omit [T2Space X] in
theorem ryZ
    {Q : Set X} {j : V2 → X} (P : uY e Q j)
    {t : ℝ} (ht : t ∈ I) : ContinuousOn (fun p : P2 => a40 P (p, t)) (I ×ˢ J) := by
  apply P.polyhedral.continuousOn.comp
    (f := fun p : P2 => (aBM.bBz (p.1, t), p.2))
  · exact (((aBM.i1V.continuousOn).comp
      (continuous_fst.prodMk continuous_const).continuousOn
      (fun p hp => ⟨hp.1, ht⟩)).prodMk continuous_snd.continuousOn)
  · intro p hp
    refine ⟨(aBM.toRectangle_mem_iff _).mp ?_, hp.2⟩
    rw [aBM.toRectangle_fromRectangle]
    exact ⟨hp.1, ht⟩
theorem ry1
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qh R) (he : j3 e R)
    {r a : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1)
    {j : V2 → X} (P : uY e (R \ U.map '' akT r) j)
    (F : V2 × ℝ → X)
    (hmark : ∀ z ∈ Rim, ∀ s ∈ J, P.map (z, s) = F (z, a * s))
    (ahi : ∀ z ∈ Rim, ∀ s ∈ J,
      F (z, s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t)
    {p : P2} (hp : p ∈ I ×ˢ J) {t : ℝ} (ht : t ∈ I) :
    a40 P (p, t) ∈ U.map '' aS6 r ↔
      ∃ b : Bool, p.1 = if b then 0 else 1 := by
  have hzD : aBM.bBz (p.1, t) ∈ Disk :=
    (aBM.toRectangle_mem_iff _).mp
      (by rw [aBM.toRectangle_fromRectangle]; exact ⟨hp.1, ht⟩)
  have has : a * p.2 ∈ J := by constructor <;> nlinarith [hp.2.1, hp.2.2]
  constructor
  · intro hmem
    have hout : a40 P (p, t) ∈ R \ U.map '' akT r := P.inside ⟨hzD, hp.2⟩
    have ayS := (aht.af0.ejZ U hr hr1).subset
      ⟨hmem, hout.2⟩
    have cW : a40 P (p, t) ∈ frontier (R \ U.map '' akT r) := by
      rw [aht.af0.dvz U hR he hr hr1]
      exact Or.inr ayS
    have hz : aBM.bBz (p.1, t) ∈ Rim :=
      (P.proper _ ⟨hzD, hp.2⟩).mp cW
    have hF : F (aBM.bBz (p.1, t), a * p.2) ∈
        U.map '' arn r := by
      rw [← hmark _ hz _ hp.2]
      exact ayS
    obtain ⟨b, u, hu, hzu⟩ := (ahi _ hz _ has).mp hF
    refine ⟨b, ?_⟩
    have hx := congrFun hzu 0
    cases b <;> simp [aBM.bBz, aCo, sign] at hx ⊢ <;> linarith
  · rintro ⟨b, hb⟩
    have ayS : P.map (aCo b t, p.2) ∈ U.map '' arn r := by
      rw [hmark _ (e5l b ht) _ hp.2]
      exact (ahi _ (e5l b ht) _ has).mpr ⟨b, t, ht, rfl⟩
    have hv : a40 P (p, t) = P.map (aCo b t, p.2) := by
      rw [show p = (if b then 0 else 1, p.2) from Prod.ext hb rfl]
      exact i2i P b p.2 t
    rw [hv]
    exact image_mono (b3Q r) ayS
theorem acnA
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qh R) (he : j3 e R)
    {r ρ w : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (hr1 : r ≤ 1)
    (hw : 0 < w) (hwρ : w / ρ ≤ 1)
    {j : V2 → X} (P : uY e (R \ U.map '' akT r) j)
    (F : V2 × ℝ → X) (side : Bool)
    (hmark : ∀ z ∈ Rim, ∀ s ∈ J, P.map (z, s) = F (z, (w / ρ) * s))
    (amI : ∀ b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F (aCo b t, s) = aIW U r ρ 0 1 side b (s, t))
    (ahi : ∀ z ∈ Rim, ∀ s ∈ J,
      F (z, s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t)
    {p : P2} (hp : p ∈ I ×ˢ J) {t : ℝ} (ht : t ∈ I) :
    a40 P (p, t) ∈ frontier R ↔ t = 0 ∨ t = 1 := by
  have hr := hρ.trans hρr
  have ha : 0 < w / ρ := div_pos hw hρ
  have has : (w / ρ) * p.2 ∈ J := by constructor <;> nlinarith [hp.2.1, hp.2.2]
  have harm (b : Bool) (hb : p.1 = if b then 0 else 1) :
      a40 P (p, t) ∈ frontier R ↔ t = 0 ∨ t = 1 := by
    rw [show p = (if b then 0 else 1, p.2) from Prod.ext hb rfl, i2i,
      hmark _ (e5l b ht) _ hp.2, amI b t ht _ has]
    exact (krj U hR he hρ hρr hr1
      (Or.inl ⟨rfl, rfl⟩) side b).2.2.2.2.2 _ ⟨has, ht⟩
  have hout : a40 P (p, t) ∈ R \ U.map '' akT r :=
    P.inside ⟨(aBM.toRectangle_mem_iff _).mp
      (by change aBM.toRectangle (aBM.bBz (p.1, t)) ∈ _
          rw [aBM.toRectangle_fromRectangle]
          exact ⟨hp.1, ht⟩), hp.2⟩
  constructor
  · intro hf
    have hfQ : a40 P (p, t) ∈ frontier (R \ U.map '' akT r) := by
      rw [aht.af0.dvz U hR he hr hr1]
      exact Or.inl ⟨hf, hout.2⟩
    have afm := ((ej1 P hp.2).2.2.2.2 (p.1, t) ⟨hp.1, ht⟩).mp hfQ
    rw [frontier_prod_eq, isClosed_Icc.closure_eq, frontier_Icc zero_le_one] at afm
    rcases afm with ⟨_, rP⟩ | ⟨rP, _⟩
    · simpa only [mem_insert_iff, mem_singleton_iff] using rP
    · rcases rP with hx | hx
      · exact (harm true hx).mp hf
      · exact (harm false hx).mp hf
  · intro htend
    have afm : (p.1, t) ∈ frontier (I ×ˢ I : Set P2) := by
      rw [frontier_prod_eq, isClosed_Icc.closure_eq, frontier_Icc zero_le_one]
      exact Or.inl ⟨hp.1, by simpa only [mem_insert_iff, mem_singleton_iff] using htend⟩
    have hfQ := ((ej1 P hp.2).2.2.2.2 (p.1, t) ⟨hp.1, ht⟩).mpr afm
    rw [aht.af0.dvz U hR he hr hr1] at hfQ
    rcases hfQ with hold | ayS
    · exact hold.1
    · obtain ⟨b, hb⟩ := (ry1 U hR he hr hr1 ha hwρ
        P F hmark ahi hp ht).mp (image_mono (b3Q r) ayS)
      exact (harm b hb).mpr htend
end PoincareMT.aY.dO.Annuli.bgt
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bRq
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Disk" => closedBall (0 : P2) 1
local notation "Rim" => sphere (0 : P2) 1
theorem acnU
    {X : Type} [Qa X] [T2Space X]
    {B : Set X} (H : (Disk ×ˢ I : Set (P2 × ℝ)) ≃ₜ B)
    {k : P2 × ℝ → X} {a₀ : P2 × ℝ → X}
    (hkv : ∀ p : (Disk ×ˢ I : Set (P2 × ℝ)), k p = (H p : X))
    (aT9 : EqOn k a₀ (Rim ×ˢ I)) :
    ∃ HB : ((Disk : Set P2) × I) ≃ₜ B,
      ∃ a : (Rim : Set P2) × I → X,
        ∃ q : (Rim : Set P2) → (Disk : Set P2),
          Function.Injective a ∧
          (∀ z t, (HB (q z, t) : X) = a (z, t)) ∧
          (∀ y t, (HB (y, t) : X) ∈ range a ↔ ∃ z, q z = y) ∧
          (∀ z t, a (z, t) = a₀ (z.1, t.1)) ∧
          (∀ z t, (HB (z, t) : X) = k (z.1, t.1)) := by
  obtain ⟨HB, hHB⟩ := cqa.acnV H
  let q : (Rim : Set P2) → (Disk : Set P2) := fun z =>
    ⟨z.1, sphere_subset_closedBall z.2⟩
  let a : (Rim : Set P2) × I → X := fun p => HB (q p.1, p.2)
  have hbase (z : (Rim : Set P2)) (t : I) :
      (HB (q z, t) : X) = k (z.1, t.1) := by
    rw [hHB]
    rw [← hkv]
    rfl
  have ha : Function.Injective a := by
    intro p p' hpp'
    have nel : HB (q p.1, p.2) = HB (q p'.1, p'.2) :=
      Subtype.ext hpp'
    have hp : (q p.1, p.2) = (q p'.1, p'.2) := HB.injective nel
    have anH := congrArg (fun z : (Disk : Set P2) × I =>
      ((z.1 : P2), (z.2 : ℝ))) hp
    have fO : p.1 = p'.1 := Subtype.ext (congrArg Prod.fst anH)
    exact Prod.ext fO (Subtype.ext (congrArg Prod.snd anH))
  have u7 : ∀ z t, (HB (q z, t) : X) = a (z, t) := by
    intro z t
    rfl
  have kH : ∀ y t, (HB (y, t) : X) ∈ range a ↔ ∃ z, q z = y := by
    intro y t
    constructor
    · rintro ⟨p, hp⟩
      change (HB (q p.1, p.2) : X) = (HB (y, t) : X) at hp
      have nel : HB (q p.1, p.2) = HB (y, t) := Subtype.ext hp
      have aYT : (q p.1, p.2) = (y, t) := HB.injective nel
      exact ⟨p.1, congrArg Prod.fst aYT⟩
    · rintro ⟨z, hzy⟩
      subst y
      exact ⟨(z, t), rfl⟩
  refine ⟨HB, a, q, ha, u7, kH, ?_, ?_⟩
  · intro z t
    change (HB (q z, t) : X) = a₀ (z.1, t.1)
    rw [hbase]
    exact aT9 ⟨z.2, t.2⟩
  · intro z t
    rw [hHB, ← hkv]
    rfl
end PoincareMT.aY.dO.Annuli.bRq
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
  (x : azS F T hT) (t : Ico (F.event T hT).kQ T)
theorem kaZ
    (Q : l5.{u}) (S : a4J Q)
    (e : OpenPartialHomeomorph (F.slice t.val).carrier Q.carrier)
    (he : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source)
    (hi : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    (hsource : (F.event T hT).abr t ''
      closure (connectedComponentIn (F.event T hT).acuᶜ x.val) ⊆ e.source) :
    let A := av7 (aN6 F T hT P)
      (azT F T hT P x)
    Nonempty (a4J A) ∧
      Nonempty (aAG (fun _ : Fin 1 => A) A) := by
  let d : PartialDiffeomorph (𝓡 3) (𝓡 3) (F.slice t.val).carrier Q.carrier ∞ := {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := he
    contMDiffOn_invFun := hi }
  let c := ((F.event T hT).abr t).toPartialDiffeomorph.trans d
  apply qH8 F T hT P x Q S
    c.toOpenPartialHomeomorph c.contMDiffOn_toFun c.contMDiffOn_invFun
  intro y hy
  exact ⟨mem_univ _, hsource ⟨y, hy, rfl⟩⟩
theorem qHk
    {U : Set (F.slice t.val).carrier}
    (C : aDp .boG U)
    (hsource : (F.event T hT).abr t ''
      closure (connectedComponentIn (F.event T hT).acuᶜ x.val) ⊆ U) :
    let A := av7 (aN6 F T hT P)
      (azT F T hT P x)
    Nonempty (a4J A) ∧
      Nonempty (aAG (fun _ : Fin 1 => A) A) := by
  obtain ⟨y, hU⟩ := C.component
  have C' : aDp .boG (connectedComponent y) := hU ▸ C
  let Q := av7 (F.slice t.val) y
  let S := qG7 (F.slice t.val) y C'
  let d := bM7 (bYu (eA0 (F.slice t.val) y))
    (bDL (F.slice t.val) y).isOpen isOpen_univ
  apply kaZ F T hT P x t Q S
    d.toOpenPartialHomeomorph d.contMDiffOn_toFun d.contMDiffOn_invFun
  exact hsource.trans hU.subset
theorem aabV
    (C : amn (F.metric t.val) F.parameters.epsilon)
    (hsource : (F.event T hT).abr t ''
      closure (connectedComponentIn (F.event T hT).acuᶜ x.val) ⊆ C.carrier) :
    let A := av7 (aN6 F T hT P)
      (azT F T hT P x)
    Nonempty (a4J A) ∧
      Nonempty (aAG (fun _ : Fin 1 => A) A) := by
  let Q := av7 (F.slice t.val) C.basepoint
  let S := qGi (F.slice t.val) C C.basepoint C.arX
  let d := bM7
    (bYu (eA0 (F.slice t.val) C.basepoint))
    (bDL (F.slice t.val) C.basepoint).isOpen isOpen_univ
  apply kaZ F T hT P x t Q S
    d.toOpenPartialHomeomorph d.contMDiffOn_toFun d.contMDiffOn_invFun
  exact hsource.trans C.arX.subset
theorem aabU
    (C : aBD (F.metric t.val) (F.connection t.val) F.parameters.C)
    (hsource : (F.event T hT).abr t ''
      closure (connectedComponentIn (F.event T hT).acuᶜ x.val) ⊆ C.carrier) :
    let A := av7 (aN6 F T hT P)
      (azT F T hT P x)
    Nonempty (a4J A) ∧
      Nonempty (aAG (fun _ : Fin 1 => A) A) := by
  rcases C.topology with hs | hp
  · exact qHj F T hT P x t
      (Classical.choice hs) hsource
  · exact qHk F T hT P x t
      (Classical.choice hp) hsource
end PoincareMT.M38
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
attribute [local instance] mzp qEF
@[instance_reducible]
noncomputable def aaey :
    MulAction (DihedralGroup 0) dW1.{u}.carrier where
  smul g p := ULift.up (g • p.down)
  one_smul p := by
    apply ULift.ext
    exact one_smul _ p.down
  mul_smul g h p := by
    apply ULift.ext
    exact mul_smul g h p.down
attribute [local instance] aaey
theorem aaez
    {Q : l5.{u}} (q : e8 → Q.carrier)
    (h : IsQuotientCoveringMap q (DihedralGroup 0)) :
    IsQuotientCoveringMap (fun p : dW1.{u}.carrier => q p.down) (DihedralGroup 0) := by
  refine {
    toIsQuotientMap := h.toIsQuotientMap.comp
      (Homeomorph.ulift : dW1.{u}.carrier ≃ₜ e8).isQuotientMap
    continuous_const_smul := ?_
    apply_eq_iff_mem_orbit := ?_
    disjoint := ?_ }
  · intro g
    change Continuous (fun p : dW1.{u}.carrier => ULift.up (g • p.down))
    exact continuous_uliftUp.comp ((h.continuous_const_smul g).comp continuous_uliftDown)
  · intro x y
    rw [h.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨g, ?_⟩
      apply ULift.ext
      exact hg
    · rintro ⟨g, hg⟩
      exact ⟨g, congrArg (fun p : dW1.{u}.carrier => p.down) hg⟩
  · intro p
    obtain ⟨U, hU, hsep⟩ := h.disjoint p.down
    refine ⟨ULift.down ⁻¹' U, continuous_uliftDown.continuousAt.preimage_mem_nhds hU, ?_⟩
    intro g hg
    apply hsep g
    obtain ⟨x, ⟨y, hy, rfl⟩, hx⟩ := hg
    change g • y.down ∈ U at hx
    exact ⟨g • y.down, ⟨y.down, hy, rfl⟩, hx⟩
theorem aad1
    (Q : l5.{u}) (C : bhy Q.carrier)
    (c : Qb e8 Q.carrier)
    (hc : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c c.source)
    (hci : ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ c.symm c.target)
    {δ : ℝ} (hδ : 0 < δ) (hsource : univ ×ˢ Ioo (-δ) δ ⊆ c.source) :
    (∃ B : ahm Q,
      frontier B.closedBall = range (fun z : aZ => c (z, 0))) ∨
    (∃ q : e8 → Q.carrier,
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ q ∧
      Function.Surjective q ∧
      (∀ x y, q x = q y ↔
        ∃ n : ℤ, x = cUK n y ∨ x = bYs n y) ∧
      ∃ η : ℝ, 0 < η ∧ η < δ ∧
        ∃ D : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
            e8 e8 ∞,
          ∀ p, |p.2| < η → q (D p) = c p) := by
  obtain ⟨q, hq, hsurj, _, hfibers, hcover, _⟩ := aaeb Q C
  let q' : dW1.{u}.carrier → Q.carrier := fun p => q p.down
  have hq' : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ q' := fun p =>
    (gPB.symm.isLocalDiffeomorph p).comp (𝓡 3) Q.carrier (hq p.down)
  rcases qEQ gPB q' hq'
      (aaez q hcover) c hc hci hδ hsource
      with aAc | ⟨η, hη, hηδ, D, hD⟩
  · exact Or.inl aAc
  · exact Or.inr ⟨q, hq, hsurj, hfibers, η, hη, hηδ,
      D.trans gPB.symm, hD⟩
end PoincareMT.M38
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
theorem aad0
    (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
    (x : azS F T hT) (Q : l5.{u})
    (C : bhy Q.carrier)
    (e : Qb (F.slice (F.event T hT).kQ).carrier Q.carrier)
    (he : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source)
    (hi : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    (hsource : closure (connectedComponentIn (F.event T hT).acuᶜ x.val) ⊆ e.source)
    (R : mAM F T hT P x Q)
    (hR : R.region = e '' connectedComponentIn (F.event T hT).acuᶜ x.val)
    (aAc : ∀ i, ∃ B : ahm Q,
      frontier B.closedBall = range (R.sphere i)) :
    ∃ n : ℕ, ∃ D : Fin n → l5.{u},
      (∀ j, Qh (univ : Set (D j).carrier)) ∧
      (∀ j, IsConnected (univ : Set (D j).carrier)) ∧
      (∀ j, Nonempty (aYj (D j)) ∨ Nonempty (a4J (D j))) ∧
      Nonempty (aAG D
        (av7 (aN6 F T hT P)
          (azT F T hT P x))) := by
  rcases aabW F T hT P x Q C.connected.isPreconnected R aAc
      with ⟨s, hRs, hs, hsi⟩ | hd
  · have hclosure : e '' closure
        (connectedComponentIn (F.event T hT).acuᶜ x.val) = closure R.region := by
      rw [hR]
      exact gP3 e
        (f46 F T hT x.val) hsource
    obtain ⟨oD, eZO⟩ := iLb F T hT P x
      (e.trans s) (hs.comp (he.mono inter_subset_left) inter_subset_right)
      (hi.comp (hsi.mono inter_subset_left) inter_subset_right)
      (fun y hy => ⟨hsource hy, hRs (hclosure ▸ mem_image_of_mem e hy)⟩)
    exact ⟨1, fun _ => _, fun _ => (Classical.choice oD).compact,
      fun _ => (Classical.choice oD).connected, fun _ => Or.inr oD, eZO⟩
  · obtain ⟨d⟩ := hd
    obtain ⟨S⟩ := qIb Q C
    refine ⟨2, ![aTR, aTR], ?_, ?_, ?_,
      eZC S d⟩
    · intro j
      fin_cases j <;> exact eBc.compact
    · intro j
      fin_cases j <;> exact eBc.connected
    · intro j
      fin_cases j <;> exact Or.inr ⟨eBc⟩
end PoincareMT.M38
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
theorem aacT
    (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
    (x : azS F T hT) (Q : l5.{u})
    [CompactSpace Q.carrier] (B : aYj Q)
    (e : OpenPartialHomeomorph (F.slice (F.event T hT).kQ).carrier Q.carrier)
    (he : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source)
    (hi : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    (hsource : closure (connectedComponentIn (F.event T hT).acuᶜ x.val) ⊆
      e.source) :
    let A := av7 (aN6 F T hT P)
      (azT F T hT P x)
    (Nonempty (aYj A) ∨ Nonempty (a4J A)) ∧
      Nonempty (aAG (fun _ : Fin 1 => A) A) := by
  classical
  obtain ⟨R, hR⟩ := kaL F T hT P x Q e he hi hsource
  have hclosure : e '' closure
      (connectedComponentIn (F.event T hT).acuᶜ x.val) = closure R.region := by
    rw [hR]
    exact gP3 e
      (f46 F T hT x.val) hsource
  have j0p (s : OpenPartialHomeomorph Q.carrier aqG.{u}.carrier)
      (hs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ s s.source)
      (hsi : ContMDiffOn (𝓡 3) (𝓡 3) ∞ s.symm s.target)
      (hRs : closure R.region ⊆ s.source) :
      let A := av7 (aN6 F T hT P)
        (azT F T hT P x)
      Nonempty (a4J A) ∧
        Nonempty (aAG (fun _ : Fin 1 => A) A) := by
    apply iLb F T hT P x (e.trans s)
      (hs.comp (he.mono inter_subset_left) inter_subset_right)
      (hi.comp (hsi.mono inter_subset_left) inter_subset_right)
    intro y hy
    exact ⟨hsource hy, hRs (hclosure ▸ mem_image_of_mem e hy)⟩
  by_cases aAc : ∀ i, ∃ D : ahm Q,
      frontier D.closedBall = range (R.sphere i)
  · choose D hD using aAc
    have hQ : IsPreconnected (univ : Set Q.carrier) := by
      let : ConnectedSpace aZ := isConnected_iff_connectedSpace.mp
        (isConnected_sphere (E := cZ)
          (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ zero_le_one)
      obtain ⟨d, _⟩ := mA5 Q B
      let q := dsK Q B.projection B.a12
      have hq := gPO Q B.projection B.a12
      have hsurj : Function.Surjective (q ∘ d) :=
        (a03.dGF B.projection).comp d.surjective
      simpa only [image_univ, hsurj.range_eq] using
        isPreconnected_univ.image (q ∘ d) (hq.contMDiff.comp d.contMDiff).continuous.continuousOn
    have hsep (i j) (hij : i ≠ j) :
        Disjoint (frontier (D i).closedBall) (frontier (D j).closedBall) := by
      rw [hD, hD]
      exact R.bTw i j hij
    have afW : frontier R.region = ⋃ i, frontier (D i).closedBall := by
      simpa only [hD] using R.frontier_eq
    rcases mAN hQ R.gPZ R.connected
        D hsep afW with ⟨i, iK7⟩ | ⟨hdisjoint, hcompl⟩
    · let pole : aqG.{u}.carrier := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
      let s := bM7 (coI (D i) pole)
        (c4i (D i)) (c4i (bBj pole))
      obtain ⟨oD, eZO⟩ := j0p s.toOpenPartialHomeomorph
        s.contMDiffOn_toFun s.contMDiffOn_invFun
        (iK7.trans (cwb (D i)))
      exact ⟨Or.inr oD, eZO⟩
    · have hzero (i) : R.collar i '' (univ ×ˢ ({0} : Set ℝ)) = frontier (D i).closedBall := by
        rw [hD]
        ext y
        constructor
        · rintro ⟨⟨z, s⟩, ⟨_, hs⟩, rfl⟩
          have hs0 : s = 0 := hs
          subst s
          exact ⟨z, (R.cUP i z).symm⟩
        · rintro ⟨z, rfl⟩
          exact ⟨(z, 0), by simp, R.cUP i z⟩
      obtain ⟨D', r, hr, _, hsep', hRD, hmatch⟩ := kam
        D hdisjoint hcompl R.collar R.b7j R.b7k
        R.width R.anr R.f49 hzero R.do5
      obtain ⟨d, _, _⟩ := kak F T hT P x Q R.identify
        D' hsep' hRD (fun i => R.collar i) r R.width (fun i => (hr i).1) R.anr
        hmatch R.iK8
      exact ⟨Or.inl ⟨aabw B d.symm⟩,
        ⟨(fsb _).toAssembly⟩⟩
  · obtain ⟨i, mA6⟩ := not_forall.mp aAc
    have hn : ¬ ∃ D : ahm Q,
        frontier D.closedBall = range (fun z : aZ => R.collar i (z, 0)) := by
      simpa only [R.cUP] using mA6
    obtain ⟨η, hη, aacU, D, hD⟩ :=
      (aacV Q B (R.collar i)
        (R.b7j i) (R.b7k i) (R.anr i)
        (R.f49 i)).resolve_left hn
    let shift : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
        e8 e8 ∞ := {
      toFun := fun p => (p.1, p.2 - η / 2)
      invFun := fun p => (p.1, p.2 + η / 2)
      left_inv := fun p => Prod.ext rfl (sub_add_cancel _ _)
      right_inv := fun p => Prod.ext rfl (add_sub_cancel_right _ _)
      contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_snd.sub contMDiff_const)
      contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_snd.add contMDiff_const) }
    have kO : Disjoint (closure R.region) (range (fun z : aZ =>
        dsK Q B.projection B.a12 ((shift.trans D) (z, 0)))) := by
      apply disjoint_left.mpr
      rintro y hy ⟨z, rfl⟩
      change dsK Q B.projection B.a12
        (D (z, 0 - η / 2)) ∈ closure R.region at hy
      rw [hD _ (by rw [abs_lt]; constructor <;> linarith)] at hy
      exact R.dSZ i z (0 - η / 2) (by linarith) (by linarith) hy
    obtain ⟨s, hRs, hs, hsi⟩ := aacW Q B
      (shift.trans D) R.connected.closure kO
    obtain ⟨oD, eZO⟩ := j0p s hs hsi hRs
    exact ⟨Or.inr oD, eZO⟩
end PoincareMT.M38
end
