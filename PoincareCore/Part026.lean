/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright 2026 The DifferentialGeometry contributors
Copyright 2026 Scott Armstrong and Julia Kempe -/
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.Field.Periodic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import PoincareCore.Part022
import PoincareCore.Part023
import PoincareCore.Part025
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => HasCompactSupport
local notation:max "Qc" => ContDiff
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => Continuous
local notation:max "Qf" => ContDiffOn
local notation:max "Qg" => TendstoUniformlyOn
local notation:max "Qh" => TopologicalSpace
local notation:max "Qi" => BoundedContinuousFunction
local notation:max "Qj" => IsCompact
local notation:max "Qk" => NormedSpace
local notation:max "Ql" => ContinuousOn
local notation:max "Qm" => AddCircle
local notation:max "Qn" => HasDerivAt
local notation:max "Qo" => MDifferentiableAt
local notation:max "Qp" => ContMDiffAt
local notation:max "Qq" => CompleteSpace
local notation:max "Qr" => TangentSpace
local notation:max "Qs" => ChartedSpace
local notation:max "Qt" => Measurable
local notation:max "Qu" => IsManifold
local notation:max "Qv" => MeasurableSet
local notation:max "Qw" => LipschitzWith
local notation:max "Qx" => HasFDerivAt
local notation:max "Qy" => ContMDiff
local notation:max "Qz" => ContDiffAt
local notation:max "Ja" => StrictMono
local notation:max "Jb" => HasDerivWithinAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
section
open Set
open scoped unitInterval
namespace ContinuousMap
variable {X Y : Type*} [Qh X] [Qh Y]
def bRn (p : C(X, Y)) (U : Set Y) (hp : ∀ x, p x ∈ U) : C(X, U) :=
  ⟨fun x => ⟨p x, hp x⟩, p.continuous.subtype_mk hp⟩
@[simp] theorem afLk (p : C(X, Y)) (U : Set Y)
    (hp : ∀ x, p x ∈ U) (x : X) : (p.bRn U hp x).1 = p x := rfl
end ContinuousMap
namespace VanKampen
variable {X : Type*} [Qh X] (U V : Set X)
    (hUV : IsSimplyConnected (U ∩ V)) (b : U) (hb : b.1 ∈ V)
def dvr : C((U ∩ V : Set X), U) :=
  ⟨fun x => ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk (fun x => x.2.1)⟩
noncomputable def dLS (x : U) (hx : Joined b x) :
    Path.Homotopic.Quotient b x := by
  classical
  let : SimplyConnectedSpace (U ∩ V : Set X) := hUV
  exact if hV : x.1 ∈ V then
    Path.Homotopic.Quotient.mk
      ((PathConnectedSpace.somePath (⟨b.1, b.2, hb⟩ : (U ∩ V : Set X)) ⟨x.1, x.2, hV⟩).map
        (dvr U V).continuous)
  else Path.Homotopic.Quotient.mk hx.somePath
set_option backward.isDefEq.respectTransparency false in
theorem sng (p : C(unitInterval, U))
    (hp : ∀ t, (p t).1 ∈ V) :
    Path.Homotopic.Quotient.cp8 b (dLS U V hUV b hb) p = 1 := by
  classical
  let : SimplyConnectedSpace (U ∩ V : Set X) := hUV
  let bW : (U ∩ V : Set X) := ⟨b.1, b.2, hb⟩
  let pW : C(unitInterval, (U ∩ V : Set X)) :=
    ⟨fun t => ⟨(p t).1, (p t).2, hp t⟩, (continuous_subtype_val.comp p.continuous).subtype_mk _⟩
  let a := PathConnectedSpace.somePath bW (pW 0)
  let c := PathConnectedSpace.somePath bW (pW 1)
  have ha : Joined b (p 0) := ⟨a.map (dvr U V).continuous⟩
  have hc : Joined b (p 1) := ⟨c.map (dvr U V).continuous⟩
  rw [Path.Homotopic.Quotient.cp8,
    Path.Homotopic.Quotient.dKn b _ _ ha hc]
  have fwt : dLS U V hUV b hb (p 0) ha =
      Path.Homotopic.Quotient.mk (a.map (dvr U V).continuous) := by
    simp only [dLS, dif_pos (hp 0)]
    rfl
  have gf1 : dLS U V hUV b hb (p 1) hc =
      Path.Homotopic.Quotient.mk (c.map (dvr U V).continuous) := by
    simp only [dLS, dif_pos (hp 1)]
    rfl
  rw [fwt, gf1]
  apply MulOpposite.unop_injective
  change (Path.Homotopic.Quotient.mk (a.map (dvr U V).continuous)).trans
      ((Path.Homotopic.Quotient.mk p.toPath).trans
        (Path.Homotopic.Quotient.mk (c.map (dvr U V).continuous)).symm) =
    Path.Homotopic.Quotient.refl b
  have abf : pW.toPath.map (dvr U V).continuous = p.toPath := by ext t; rfl
  have h := (SimplyConnectedSpace.paths_homotopic
    (a.trans (pW.toPath.trans c.symm)) (Path.refl bW)).map (dvr U V)
  have alR := Path.Homotopic.Quotient.eq.mpr h
  have hconst : (Path.refl bW).map (dvr U V).continuous = Path.refl b := by
    ext t
    rfl
  simp only [Path.map_trans, ← Path.map_symm, abf, hconst] at alR
  exact alR
def cover : Bool → Set X
  | false => U
  | true => V
noncomputable def gkp (p : C(unitInterval, X)) : (FundamentalGroup U b)ᵐᵒᵖ := by
  classical
  exact if hp : ∀ t, p t ∈ U then
    Path.Homotopic.Quotient.cp8 b (dLS U V hUV b hb)
      (p.bRn U hp)
  else 1
theorem gkq (p : C(unitInterval, X)) (hp : ∀ t, p t ∈ U) :
    gkp U V hUV b hb p =
      Path.Homotopic.Quotient.cp8 b (dLS U V hUV b hb)
        (p.bRn U hp) := by
  simp only [gkp, dif_pos hp]
theorem dwS (p : C(unitInterval, X)) (hp : ∀ t, p t ∈ V) :
    gkp U V hUV b hb p = 1 := by
  classical
  by_cases hpU : ∀ t, p t ∈ U
  · rw [gkq U V hUV b hb p hpU]
    exact sng U V hUV b hb _ hp
  · simp only [gkp, dif_neg hpU]
set_option backward.isDefEq.respectTransparency false in
noncomputable def d2m : buB (cover U V) (FundamentalGroup U b)ᵐᵒᵖ where
  value := gkp U V hUV b hb
  map_const x := by
    classical
    by_cases hx : x ∈ U
    · rw [gkq U V hUV b hb _ (fun _ => hx)]
      exact Path.Homotopic.Quotient.nb6 b _ ⟨x, hx⟩
    · simp [gkp, hx]
  square H i hH := by
    cases i with
    | false =>
      have hU : ∀ z, H z ∈ U := hH
      rw [gkq U V hUV b hb _ (fun t => hU (t, 0)),
        gkq U V hUV b hb _ (fun t => hU (1, t)),
        gkq U V hUV b hb _ (fun t => hU (0, t)),
        gkq U V hUV b hb _ (fun t => hU (t, 1))]
      exact Path.Homotopic.Quotient.nb7 b
        (dLS U V hUV b hb) (H.bRn U hU)
    | true =>
      have hV : ∀ z, H z ∈ V := hH
      rw [dwS U V hUV b hb _ (fun t => hV (t, 0)),
        dwS U V hUV b hb _ (fun t => hV (1, t)),
        dwS U V hUV b hb _ (fun t => hV (0, t)),
        dwS U V hUV b hb _ (fun t => hV (t, 1))]
end VanKampen
end
section
open Set
open scoped unitInterval
universe u
namespace aBw
variable {X : Type u} [Qh X] [b8G X] {x₀ : X}
theorem aePs [PathConnectedSpace X] (a : aBw x₀) (r : Path a a) :
    r.Homotopic (Path.refl a) := by
  rcases a with ⟨x, alpha⟩
  let a : aBw x₀ := ⟨x, alpha⟩
  let p : Path x x := r.map (i7I x₀)
  let g : I → aBw x₀ := fun t => append a (e77 p t)
  have hg : Qe g := (continuous_append a).comp (e77 p).continuous
  have r8 : endpoint ∘ r = endpoint ∘ g := by
    funext t
    change (r t).endpoint = (e77 p t).endpoint
    rw [aePc]
    rfl
  have hzero : r 0 = g 0 := by
    change r 0 = append a (e77 p 0)
    rw [(e77 p).source, aePe, r.source]
  have he := congrFun ((kEb x₀).eq_of_comp_eq
    r.continuous hg r8 0 hzero) 1
  change r 1 = append a (e77 p 1) at he
  rw [r.target, Path.target] at he
  have hc : alpha = alpha.trans (.mk p) := eq_of_heq (aBw.mk.inj he).2
  have hp : Path.Homotopic.Quotient.mk p = .refl x := by
    have hh := congrArg (Path.Homotopic.Quotient.trans alpha.symm) hc
    rw [← Path.Homotopic.Quotient.trans_assoc] at hh
    simpa using hh.symm
  apply Path.Homotopic.Quotient.eq.mp
  apply (kEb x₀).injective_path_homotopic_map _ _
  exact hp
instance simplyConnectedSpace [PathConnectedSpace X] (x₀ : X) :
    SimplyConnectedSpace (aBw x₀) :=
  simply_connected_iff_loops_nullhomotopic.mpr
    ⟨inferInstance, fun a r => aePs a r⟩
noncomputable def a0O (q : Path.Homotopic.Quotient x₀ x₀) :
    aBw x₀ ≃ₜ aBw x₀ where
  toFun := append ⟨x₀, q⟩
  invFun := append ⟨x₀, q.symm⟩
  left_inv a := by
    refine ext ?_ ?_
    · rfl
    change HEq (q.symm.trans (q.trans a.cjV)) a.cjV
    exact heq_of_eq (by rw [← Path.Homotopic.Quotient.trans_assoc]; simp)
  right_inv a := by
    refine ext ?_ ?_
    · rfl
    change HEq (q.trans (q.symm.trans a.cjV)) a.cjV
    exact heq_of_eq (by rw [← Path.Homotopic.Quotient.trans_assoc]; simp)
  continuous_toFun := continuous_append _
  continuous_invFun := continuous_append _
@[simp] theorem afK2 (q : Path.Homotopic.Quotient x₀ x₀)
    (a : aBw x₀) : (a0O q a).endpoint = a.endpoint := rfl
theorem aeMU (a b : aBw x₀) (h : a.endpoint = b.endpoint) :
    ∃ q : Path.Homotopic.Quotient x₀ x₀, a0O q a = b := by
  rcases a with ⟨x, alpha⟩
  rcases b with ⟨y, beta⟩
  change x = y at h
  subst y
  refine ⟨beta.trans alpha.symm, ext rfl ?_⟩
  change HEq ((beta.trans alpha.symm).trans alpha) beta
  exact heq_of_eq (by simp)
end aBw
end
section
open Topology
open scoped Topology unitInterval
noncomputable section
namespace PoincareMT.aGf
variable (q : aGf) {X : Type*} [Qh X] {x : X}
theorem isQuotientMap : IsQuotientMap q.map :=
  IsQuotientMap.of_surjective_continuous q.surjective q.map.continuous
theorem sjS (g : GenLoop (Fin 2) X x) :
    Function.FactorsThrough g.val q.map := by
  intro v w h
  rcases (q.dQZ v w).mp h with rfl | ⟨hv, hw⟩
  · rfl
  · exact (g.property v hv).trans (g.property w hw).symm
def descend (g : GenLoop (Fin 2) X x) : C(abk, X) :=
  q.isQuotientMap.lift g.val (q.sjS g)
theorem dwE (g : GenLoop (Fin 2) X x) (z : Fin 2 → I) :
    q.descend g (q.map z) = g z :=
  ContinuousMap.congr_fun (q.isQuotientMap.lift_comp g.val (q.sjS g)) z
theorem sjD (g : GenLoop (Fin 2) X x) : q.descend g q.pole = x := by
  have hzero : (fun _ : Fin 2 => (0 : I)) ∈ Cube.boundary (Fin 2) := ⟨0, Or.inl rfl⟩
  exact (congrArg (q.descend g) (q.cf7 _ hzero).symm).trans
    ((q.dwE g _).trans (g.property _ hzero))
end PoincareMT.aGf
end
end
section
noncomputable section
open CategoryTheory
open scoped BigOperators Simplicial
universe u v
namespace Poincare.Topology
def cxR (X : Type u) [Qh X] :
    zY X ⟶ zY X := by
  classical
  let R (n : Nat) (s : C(anC n, X)) :=
    bgy n n s
      (a2r (a3G n) (n + 1)
        (Finsupp.single (bxf n) 1))
  let F (n : Nat) : (zY X).X n ⟶ (zY X).X n :=
    letI : MulAction Int ((zY X).X n) :=
      ((zY X).X n).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (zY X).X n) Int
        (fun s : C(anC n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (zY X).X n) (R n s))).comp
        (aCU X n).toLinearMap)
  have hF (n : Nat) (s : C(anC n, X)) (a : ULift.{u} Int) :
      F n (ako s a) = a.down • R n s := by
    let : MulAction Int ((zY X).X n) :=
      ((zY X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (zY X).X n) Int
      (fun t : C(anC n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (zY X).X n) (R n t)))
      (aCU X n (ako s a)) = _
    rw [b7J, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((zY X).X n).isModule a.down _
  have n8 (n : Nat) (s : C(anC (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (bN2 n i)) =
        bgy (n + 1) n s
          (a2r (a3G (n + 1)) (n + 1)
            (Finsupp.single (bxf (n + 1) ∘ i.succAbove) 1)) := by
    let w := bxf (n + 1) ∘ i.succAbove
    have hw : a6f w = bN2 n i := by
      simpa only [w, jc3, ContinuousMap.id_comp] using
        (nJQ (bxf (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → anC n) :
        a6f w (a3G n k v) =
          a3G (n + 1) k (a6f w ∘ v) :=
      nJP w v
    have agu : a6f w ∘ bxf n = w := by
      funext j
      exact kEM w j
    dsimp only [R]
    rw [← hw, nJX,
      nJW (a3G n)
        (a3G (n + 1)) (a6f w) hb,
      emk, agu]
  have hunit (n : Nat) (s : C(anC (n + 1), X)) :
      (zY X).d (n + 1) n
          (F (n + 1) (ako s (ULift.up 1))) =
        F n ((zY X).d (n + 1) n
          (ako s (ULift.up 1))) := by
    let ev : (akY.{u} ⟶ (zY X).X n) →+
        (zY X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hd := congrArg ev (dLM s)
    rw [map_sum] at hd
    change (zY X).d (n + 1) n
      (ako s (ULift.up 1)) = _ at hd
    rw [hF, one_smul, hd, map_sum]
    dsimp only [R]
    rw [sly, nJV,
      emj, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_zsmul]
    have hFi : F n (ev (ako (s.comp (bN2 n i)))) =
        R n (s.comp (bN2 n i)) := by
      change F n (ako (s.comp (bN2 n i)) (ULift.up 1)) = _
      exact (hF n _ (ULift.up 1)).trans (one_zsmul _)
    exact congrArg (fun c : (zY X).X n => ((-1 : Int) ^ i.val) • c)
      ((n8 n s i).symm.trans hFi.symm)
  refine { f := F, comm' := ?_ }
  intro i j hij
  change j + 1 = i at hij
  subst i
  apply SSet.chainComplex_hom_ext
  intro x
  obtain ⟨s, rfl⟩ :=
    ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋j + 1⦌)).symm.surjective x
  change ako s ≫ (F (j + 1) ≫ (zY X).d (j + 1) j) =
    ako s ≫ ((zY X).d (j + 1) j ≫ F j)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (zY X).d (j + 1) j (F (j + 1) (ako s a)) =
    F j ((zY X).d (j + 1) j (ako s a))
  rw [ha]
  simp only [map_zsmul]
  exact congrArg (fun c : (zY X).X j => a.down • c) (hunit j s)
def fB1 (X : Type u) [Qh X] :
    Homotopy (𝟙 (zY X)) (cxR X) := by
  classical
  let R (n : Nat) (s : C(anC n, X)) :=
    bgy n (n + 1) s
      (bRH (a3G n) (n + 1)
        (Finsupp.single (bxf n) 1))
  let T (n : Nat) : (zY X).X n ⟶ (zY X).X (n + 1) :=
    letI : MulAction Int ((zY X).X (n + 1)) :=
      ((zY X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (zY X).X (n + 1)) Int
        (fun s : C(anC n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (zY X).X (n + 1)) (R n s))).comp
        (aCU X n).toLinearMap)
  let P (i j : Nat) : (zY X).X i ⟶ (zY X).X j :=
    if h : i + 1 = j then T i ≫ eqToHom (congrArg (fun k => (zY X).X k) h)
    else 0
  have hT (n : Nat) (s : C(anC n, X)) (a : ULift.{u} Int) :
      T n (ako s a) = a.down • R n s := by
    let : MulAction Int ((zY X).X (n + 1)) :=
      ((zY X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (zY X).X (n + 1)) Int
      (fun t : C(anC n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (zY X).X (n + 1)) (R n t)))
      (aCU X n (ako s a)) = _
    rw [b7J, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((zY X).X (n + 1)).isModule a.down _
  have hS (n : Nat) (s : C(anC n, X)) :
      (cxR X).f n (ako s (ULift.up 1)) =
        bgy n n s
          (a2r (a3G n) (n + 1)
            (Finsupp.single (bxf n) 1)) := by
    let Q (t : C(anC n, X)) :=
      bgy n n t
        (a2r (a3G n) (n + 1)
          (Finsupp.single (bxf n) 1))
    let : MulAction Int ((zY X).X n) :=
      ((zY X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (zY X).X n) Int
      (fun t : C(anC n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (zY X).X n) (Q t)))
      (aCU X n (ako s (ULift.up 1))) = Q s
    rw [b7J, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((zY X).X n).isModule 1 _).trans (one_zsmul _)
  have n8 (n : Nat) (s : C(anC (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (bN2 n i)) =
        bgy (n + 1) (n + 1) s
          (bRH (a3G (n + 1)) (n + 1)
            (Finsupp.single (bxf (n + 1) ∘ i.succAbove) 1)) := by
    let w := bxf (n + 1) ∘ i.succAbove
    have hw : a6f w = bN2 n i := by
      simpa only [w, jc3, ContinuousMap.id_comp] using
        (nJQ (bxf (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → anC n) :
        a6f w (a3G n k v) =
          a3G (n + 1) k (a6f w ∘ v) :=
      nJP w v
    have agu : a6f w ∘ bxf n = w := by
      funext j
      exact kEM w j
    dsimp only [R]
    rw [← hw, nJX,
      aeSK (a3G n)
        (a3G (n + 1)) (a6f w) hb,
      emk, agu]
  have hunit (n : Nat) (s : C(anC n, X)) :
      ako s (ULift.up 1) =
        (dNext n P + prevD n P + (cxR X).f n)
          (ako s (ULift.up 1)) := by
    cases n with
    | zero =>
        have hzero : T 0 (ako s (ULift.up 1)) = 0 := by
          rw [hT]
          dsimp only [R]
          rw [aeSI _ (slp 0),
            LinearMap.zero_apply, map_zero]
          exact one_zsmul _
        rw [dNext_eq_zero P 0 (by simp),
          prevD_eq P (show (ComplexShape.down Nat).Rel 1 0 from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change ako s (ULift.up 1) =
          0 + (zY X).d 1 0 (T 0 (ako s (ULift.up 1))) +
            (cxR X).f 0 (ako s (ULift.up 1))
        rw [hzero, map_zero, zero_add, zero_add, hS]
        rw [slw _ (slp 0)]
        simp only [LinearMap.id_apply, eGI,
          one_smul, jc3, ContinuousMap.comp_id]
    | succ n =>
        let ev : (akY.{u} ⟶ (zY X).X n) →+
            (zY X).X n :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have hd := congrArg ev (dLM s)
        rw [map_sum] at hd
        change (zY X).d (n + 1) n
          (ako s (ULift.up 1)) = _ at hd
        have htd : T n ((zY X).d (n + 1) n
            (ako s (ULift.up 1))) =
          bgy (n + 1) (n + 1) s
            (bRH (a3G (n + 1)) (n + 1)
              (aRF (anC (n + 1)) (n + 1)
                (Finsupp.single (bxf (n + 1)) 1))) := by
          rw [hd, map_sum, emj, map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [map_zsmul]
          have hTi : T n (ev (ako (s.comp (bN2 n i)))) =
              R n (s.comp (bN2 n i)) := by
            change T n
              (ako (s.comp (bN2 n i)) (ULift.up 1)) = _
            exact (hT n _ (ULift.up 1)).trans (one_zsmul _)
          exact congrArg (fun c : (zY X).X (n + 1) =>
            ((-1 : Int) ^ i.val) • c) (hTi.trans (n8 n s i))
        have hpr := congrArg (bgy (n + 1) (n + 1) s)
          (aeSJ (a3G (n + 1))
            (n + 1) (Finsupp.single (bxf (n + 1)) 1))
        rw [map_add, map_sub, eGI, one_smul,
          jc3, ContinuousMap.comp_id] at hpr
        rw [dNext_eq P (show (ComplexShape.down Nat).Rel (n + 1) n from rfl),
          prevD_eq P (show (ComplexShape.down Nat).Rel (n + 2) (n + 1) from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change ako s (ULift.up 1) =
          T n ((zY X).d (n + 1) n (ako s (ULift.up 1))) +
            (zY X).d (n + 2) (n + 1)
              (T (n + 1) (ako s (ULift.up 1))) +
            (cxR X).f (n + 1)
              (ako s (ULift.up 1))
        rw [htd, hT, one_smul, hS]
        dsimp only [R]
        rw [sly]
        calc
          _ = _ := sub_eq_iff_eq_add.mp hpr.symm
          _ = _ := by abel
  refine { hom := P, zero := ?_, comm := ?_ }
  · intro i j hij
    exact dif_neg hij
  · intro n
    apply SSet.chainComplex_hom_ext
    intro x
    obtain ⟨s, rfl⟩ :=
      ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm.surjective x
    change ako s ≫ 𝟙 ((zY X).X n) =
      ako s ≫
        (dNext n P + prevD n P + (cxR X).f n)
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
      apply ULift.ext
      simp
    change ako s a =
      (dNext n P + prevD n P + (cxR X).f n)
        (ako s a)
    rw [ha]
    simp only [map_zsmul]
    exact congrArg (fun c : (zY X).X n => a.down • c) (hunit n s)
def jc4 (X : Type u) [Qh X] (k : Nat) :
    zY X ⟶ zY X :=
  let S : CategoryTheory.End (zY X) :=
    CategoryTheory.End.of (cxR X)
  CategoryTheory.End.asHom (S ^ k)
def kEO (X : Type u) [Qh X]
    (k : Nat) : Homotopy (𝟙 (zY X)) (jc4 X k) := by
  classical
  let S : CategoryTheory.End (zY X) :=
    CategoryTheory.End.of (cxR X)
  let T := fB1 X
  let P (k i j : Nat) :=
    ∑ r ∈ Finset.range k, (CategoryTheory.End.asHom (S ^ r)).f i ≫ T.hom i j
  have hstep (r i : Nat) :
      (CategoryTheory.End.asHom (S ^ r)).f i =
        dNext i (fun a b => (CategoryTheory.End.asHom (S ^ r)).f a ≫ T.hom a b) +
        prevD i (fun a b => (CategoryTheory.End.asHom (S ^ r)).f a ≫ T.hom a b) +
        (CategoryTheory.End.asHom (S ^ (r + 1))).f i := by
    have h := (T.compLeft (CategoryTheory.End.asHom (S ^ r))).comm i
    dsimp only [Homotopy.compLeft] at h
    simpa only [Category.comp_id, pow_succ',
      CategoryTheory.End.mul_def, S, CategoryTheory.End.of, CategoryTheory.End.asHom] using h
  have hc (r i : Nat) : 𝟙 ((zY X).X i) =
      dNext i (P r) + prevD i (P r) + (CategoryTheory.End.asHom (S ^ r)).f i := by
    induction r with
    | zero =>
        have hP : P 0 = 0 := by
          funext a b
          exact Finset.sum_range_zero _
        rw [hP, map_zero, map_zero, zero_add, zero_add]
        rfl
    | succ r ih =>
        have hP : P (r + 1) = P r +
            (fun a b => (CategoryTheory.End.asHom (S ^ r)).f a ≫ T.hom a b) := by
          funext a b
          exact Finset.sum_range_succ _ r
        rw [hP, map_add, map_add]
        calc
          _ = _ := ih
          _ = _ := by rw [hstep r i]; abel
  refine { hom := P k, zero := ?_, comm := hc k }
  intro i j hij
  dsimp only [P]
  apply Finset.sum_eq_zero
  intro r _
  rw [T.zero i j hij, CategoryTheory.Limits.comp_zero]
variable {X Y : Type u} [Qh X] [Qh Y] {I : Type v}
theorem slz (U : I → Set X) (n : Nat)
    (c : (zY X).X n) (hc : c ∈ awu U n) :
    (cxR X).f n c ∈ awu U n := by
  have hle : awu U n ≤
      (awu U n).comap ((cxR X).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    change (cxR X).f n
      (ako s.val (ULift.up 1)) ∈ awu U n
    have hS : (cxR X).f n
        (ako s.val (ULift.up 1)) =
      bgy n n s.val
        (a2r (a3G n) (n + 1)
          (Finsupp.single (bxf n) 1)) := by
      let Q (t : C(anC n, X)) :=
        bgy n n t
          (a2r (a3G n) (n + 1)
            (Finsupp.single (bxf n) 1))
      let : MulAction Int ((zY X).X n) :=
        ((zY X).X n).isModule.toDistribMulAction.toMulAction
      change (Finsupp.lsum (N := (zY X).X n) Int
        (fun t : C(anC n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (zY X).X n) (Q t)))
        (aCU X n (ako s.val (ULift.up 1))) = Q s.val
      rw [b7J, Finsupp.lsum_single,
        LinearMap.smulRight_apply]
      exact (int_smul_eq_zsmul ((zY X).X n).isModule 1 _).trans (one_zsmul _)
    rw [hS]
    exact slA U n n s.val s.property _
  exact hle hc
theorem aeSL (U : I → Set X) (k i j : Nat)
    (c : (zY X).X i) (hc : c ∈ awu U i) :
    (kEO X k).hom i j c ∈ awu U j := by
  let S : CategoryTheory.End (zY X) :=
    CategoryTheory.End.of (cxR X)
  have hpow (r n : Nat) (c : (zY X).X n)
      (hc : c ∈ awu U n) :
      (CategoryTheory.End.asHom (S ^ r)).f n c ∈ awu U n := by
    induction r with
    | zero => simpa using hc
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact slz U n _ ih
  have hT (a b : Nat) (c : (zY X).X a)
      (hc : c ∈ awu U a) :
      (fB1 X).hom a b c ∈ awu U b := by
    by_cases hab : a + 1 = b
    · subst b
      have hle : awu U a ≤ (awu U (a + 1)).comap
          ((fB1 X).hom a (a + 1)).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (fB1 X).hom a (a + 1)
          (ako s.val (ULift.up 1)) ∈ awu U (a + 1)
        have hgen : (fB1 X).hom a (a + 1)
            (ako s.val (ULift.up 1)) =
          bgy a (a + 1) s.val
            (bRH (a3G a) (a + 1)
              (Finsupp.single (bxf a) 1)) := by
          let Q (t : C(anC a, X)) :=
            bgy a (a + 1) t
              (bRH (a3G a) (a + 1)
                (Finsupp.single (bxf a) 1))
          let : MulAction Int ((zY X).X (a + 1)) :=
            ((zY X).X (a + 1)).isModule.toDistribMulAction.toMulAction
          simp only [fB1, dif_pos rfl, eqToHom_refl]
          change (Finsupp.lsum (N := (zY X).X (a + 1)) Int
            (fun t : C(anC a, X) =>
              (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
                (M := (zY X).X (a + 1)) (Q t)))
            (aCU X a (ako s.val (ULift.up 1))) = Q s.val
          rw [b7J, Finsupp.lsum_single,
            LinearMap.smulRight_apply]
          exact (int_smul_eq_zsmul ((zY X).X (a + 1)).isModule 1 _).trans (one_zsmul _)
        rw [hgen]
        exact slA U a (a + 1) s.val s.property _
      exact hle hc
    · rw [(fB1 X).zero a b hab]
      exact (awu U b).zero_mem
  change ((∑ r ∈ Finset.range k,
    (CategoryTheory.End.asHom (S ^ r)).f i ≫ (fB1 X).hom i j).hom) c ∈ _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro r _
  exact hT i j _ (hpow r i c hc)
theorem nJT (U : I → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = Set.univ)
    (n : Nat) (c : (zY X).X n) :
    ∃ k : Nat, (jc4 X k).f n c ∈ awu U n := by
  let S : CategoryTheory.End (zY X) :=
    CategoryTheory.End.of (cxR X)
  have hS (m : Nat) (s : C(anC m, X)) :
      (cxR X).f m (ako s (ULift.up 1)) =
        bgy m m s
          (a2r (a3G m) (m + 1)
            (Finsupp.single (bxf m) 1)) := by
    let Q (t : C(anC m, X)) :=
      bgy m m t
        (a2r (a3G m) (m + 1)
          (Finsupp.single (bxf m) 1))
    let : MulAction Int ((zY X).X m) :=
      ((zY X).X m).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (zY X).X m) Int
      (fun t : C(anC m, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (zY X).X m) (Q t)))
      (aCU X m (ako s (ULift.up 1))) = Q s
    rw [b7J, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((zY X).X m).isModule 1 _).trans (one_zsmul _)
  have hreal (d m : Nat) (s : C(anC d, X))
      (b : bKG (anC d) (m + 1)) :
      (cxR X).f m (bgy d m s b) =
        bgy d m s
          (a2r (a3G d) (m + 1) b) := by
    have he : ((cxR X).f m).hom.comp
          (bgy d m s) =
        (bgy d m s).comp
          (a2r (a3G d) (m + 1)) := by
      apply Finsupp.lhom_ext'
      intro w
      apply LinearMap.ext_ring
      change (cxR X).f m
          (bgy d m s (Finsupp.single w 1)) =
        bgy d m s
          (a2r (a3G d) (m + 1)
            (Finsupp.single w 1))
      have hb (k : Nat) (v : Fin (k + 1) → anC m) :
          a6f w (a3G m k v) =
            a3G d k (a6f w ∘ v) :=
        nJP w v
      have agu : a6f w ∘ bxf m = w := by
        funext i
        exact kEM w i
      rw [eGI, one_smul, hS,
        nJX,
        nJW (a3G m)
          (a3G d) (a6f w) hb,
        emk, agu]
    exact LinearMap.congr_fun he b
  have hiter (r d m : Nat) (s : C(anC d, X))
      (b : bKG (anC d) (m + 1)) :
      (CategoryTheory.End.asHom (S ^ r)).f m (bgy d m s b) =
        bgy d m s
          ((a2r (a3G d) (m + 1) ^ r) b) := by
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        change (cxR X).f m
            ((CategoryTheory.End.asHom (S ^ r)).f m (bgy d m s b)) = _
        rw [ih, hreal, pow_succ', Module.End.mul_apply]
  have hpow (r m : Nat) (b : (zY X).X m)
      (hb : b ∈ awu U m) :
      (CategoryTheory.End.asHom (S ^ r)).f m b ∈ awu U m := by
    induction r with
    | zero => simpa using hb
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact slz U m _ ih
  have hgen (s : C(anC n, X)) :
      ∃ r : Nat, (CategoryTheory.End.asHom (S ^ r)).f n
        (ako s (ULift.up 1)) ∈ awu U n := by
    cases n with
    | zero =>
        have hx : s (bxf 0 0) ∈ ⋃ i, U i := by
          rw [hcover]
          exact Set.mem_univ _
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        have hs : d2a U s := by
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          simpa only [Subsingleton.elim z (bxf 0 0)] using hi
        refine ⟨0, ?_⟩
        change ako s (ULift.up 1) ∈ awu U 0
        exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    | succ m =>
        let V : I → Set (anC (m + 1)) := fun i => s ⁻¹' U i
        have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage s.continuous
        have hVc : Set.univ ⊆ ⋃ i, V i := by
          intro z _
          have hz : s z ∈ ⋃ i, U i := by rw [hcover]; exact Set.mem_univ _
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
          exact Set.mem_iUnion.mpr ⟨i, hi⟩
        obtain ⟨δ, hδ, hball⟩ :=
          lebesgue_number_lemma_of_metric (s := Set.univ) isCompact_univ hV hVc
        let q : Real := ((m + 1 : Nat) : Real) / (((m + 1 : Nat) : Real) + 1)
        have hq0 : 0 ≤ q := by dsimp only [q]; positivity
        have hq1 : q < 1 := by
          dsimp only [q]
          rw [div_lt_one (by positivity)]
          exact lt_add_one _
        have hlim : ∀ᶠ r in Filter.atTop, q ^ r < δ :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).eventually (gt_mem_nhds hδ)
        obtain ⟨r, hr⟩ := hlim.exists
        let b := (a2r (a3G (m + 1))
          (m + 2) ^ r) (Finsupp.single (bxf (m + 1)) 1)
        have aeu (i j : Fin (m + 2)) :
            dist (bxf (m + 1) i)
              (bxf (m + 1) j) ≤ 1 := by
          exact (Metric.dist_le_diam_of_mem
            (isCompact_stdSimplex Real (Fin (m + 2))).isBounded
            (bxf (m + 1) i).property
            (bxf (m + 1) j).property).trans diam_stdSimplex_le
        have cQ (w : Fin (m + 2) → anC (m + 1)) (hw : w ∈ b.support) :
            d2a U (s.comp (a6f w)) := by
          have aIG : ∀ i j, dist (w i) (w j) ≤ q ^ r := by
            simpa only [q, mul_one] using
              aeSz r (bxf (m + 1))
                1 zero_le_one aeu w hw
          obtain ⟨i, hi⟩ := hball (w 0) (Set.mem_univ _)
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          apply hi
          change dist (a6f w z) (w 0) < δ
          have hd := aeSw w (q ^ r) (pow_nonneg hq0 r)
            aIG z (bxf (m + 1) 0)
          rw [kEM] at hd
          exact hd.trans_lt hr
        have hbase : bgy (m + 1) (m + 1) s
            (Finsupp.single (bxf (m + 1)) 1) =
              ako s (ULift.up 1) := by
          rw [eGI, one_smul,
            jc3, ContinuousMap.comp_id]
        refine ⟨r, ?_⟩
        rw [← hbase, hiter]
        change bgy (m + 1) (m + 1) s b ∈ awu U (m + 1)
        rw [← Finsupp.sum_single b]
        change bgy (m + 1) (m + 1) s
          (∑ w ∈ b.support, Finsupp.single w (b w)) ∈ awu U (m + 1)
        rw [map_sum]
        apply Submodule.sum_mem
        intro w hw
        rw [eGI]
        apply (awu U (m + 1)).toAddSubgroup.zsmul_mem
        exact Submodule.subset_span ⟨⟨_, cQ w hw⟩, rfl⟩
  choose count hcount using hgen
  let k := (aCU X n c).support.sup count
  refine ⟨k, ?_⟩
  change (CategoryTheory.End.asHom (S ^ k)).f n c ∈ awu U n
  rw [cFP n c, map_sum]
  apply Submodule.sum_mem
  intro s hs
  let a := aCU X n c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (CategoryTheory.End.asHom (S ^ k)).f n (ako s a) ∈ _
  rw [ha]
  simp only [map_zsmul]
  apply (awu U n).toAddSubgroup.zsmul_mem
  have hle : count s ≤ k := Finset.le_sup hs
  have hk : k = (k - count s) + count s := (Nat.sub_add_cancel hle).symm
  rw [hk, pow_add, CategoryTheory.End.mul_def]
  exact hpow (k - count s) n _ (hcount s)
end Poincare.Topology
end
end
section
open CategoryTheory
open scoped BigOperators
universe u
namespace Poincare.Topology
noncomputable section
variable {X : Type u} [Qh X]
private def djo {m n : Nat} (f : Fin (m + 1) -> Fin (n + 1)) :
    C(anC m, anC n) :=
  ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩
private theorem nKw {l m n : Nat}
    (f : Fin (m + 1) -> Fin (n + 1)) (g : Fin (l + 1) -> Fin (m + 1)) :
    (djo f).comp (djo g) = djo (f ∘ g) := by
  apply ContinuousMap.ext
  intro z
  exact stdSimplex.map_comp_apply g f z
private theorem front_eq (p q : Nat) : cFT p q =
    djo (Fin.castLE (Nat.le_add_left (q + 1) p)) := rfl
private theorem back_eq (p q : Nat) : dwR p q =
    djo (fun i =>
      Fin.cast (congrArg Nat.succ (Nat.add_comm q p)) (Fin.natAdd q i)) := rfl
private theorem gkj (n : Nat) (i : Fin (n + 2)) : bN2 n i =
    djo i.succAbove := rfl
private def nKx {n : Nat} (a b : Fin (n + 1)) :
    C(anC 1, anC n) := djo ![a, b]
private theorem smc {n : Nat} (f : Fin 2 -> Fin (n + 1)) :
    djo f = nKx (f 0) (f 1) := by
  apply congrArg djo
  funext i
  fin_cases i <;> rfl
private def smd {n : Nat} (a : Fin (n + 1)) :
    C(anC 0, anC n) := djo ![a]
private theorem aeTS {n : Nat} (f : Fin 1 -> Fin (n + 1)) :
    djo f = smd (f 0) := by
  apply congrArg djo
  funext i
  fin_cases i
  rfl
private def nKy {n : Nat} (a b c : Fin (n + 1)) :
    C(anC 2, anC n) := djo ![a, b, c]
private theorem sme {n : Nat} (f : Fin 3 -> Fin (n + 1)) :
    djo f = nKy (f 0) (f 1) (f 2) := by
  apply congrArg djo
  funext i
  fin_cases i <;> rfl
private theorem e8n {n : Nat} (s : C(anC (n + 1), X)) :
    (zY X).d (n + 1) n (ako s (ULift.up 1)) =
      ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
        (ako (s.comp (bN2 n i)) (ULift.up 1)) := by
  let ev : (akY.{u} ⟶ (zY X).X n) →+
      (zY X).X n :=
    { toFun := fun f => f.hom (ULift.up 1)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h := congrArg ev (dLM s)
  simpa [map_sum, map_zsmul, ev] using! h
private theorem cXS {A B : ModuleCat.{u} Int} (f : A ⟶ B) (a : Int) (z : A) :
    f (a • z) = a • f z := map_zsmul f.hom.toAddMonoidHom a z
theorem cqD (p q : Nat) (a : Int) (c : (zY X).X (p + q))
    (phi : (aWQ X).X q) :
    aMR p q (a • c) phi = a • (aMR p q c phi) := by
  have h := map_zsmul (aMR (X := X) p q).toAddMonoidHom a c
  exact congrArg (fun f : (aWQ X).X q →ₗ[Int] (zY X).X p =>
    f phi) h
private def bRI (q : Nat) (phi : (aWQ X).X q) :
    (zY X).X q →+ Int :=
  (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toAddEquiv.toAddMonoidHom.comp
    (show (zY X).X q ⟶ akY from phi).hom.toAddMonoidHom
private theorem e8o (p q : Nat)
    (s : C(anC (p + q), X)) (phi : (aWQ X).X q) :
    aMR p q (ako s (ULift.up 1)) phi =
      bRI q phi (ako (s.comp (cFT p q))
        (ULift.up 1)) •
          (ako (s.comp (dwR p q)) (ULift.up 1)) := by
  simpa only [bRI, AddMonoidHom.comp_apply] using! gkk p q s phi
private theorem nKz (q : Nat) (phi : (aWQ X).X q)
    (c : (zY X).X (q + 1)) :
    bRI (q + 1) ((aWQ X).d q (q + 1) phi) c =
      bRI q phi ((zY X).d (q + 1) q c) := rfl
private theorem aeTT {A : Type*} [AddCommGroup A] (a b c : Int) (u v w : A) :
    a • (u + (-v + w)) =
      (b + (-c + a)) • u -
        (b • u + (-(c • u) + (a • v + -(a • w)))) := by
  simp only [zsmul_add, zsmul_neg, add_zsmul, neg_zsmul]
  abel
private theorem aeTU (s : C(anC 3, X))
    (phi : (aWQ X).X 1) :
    (zY X).d 2 1
        (aMR 2 1 (ako s (ULift.up 1)) phi) =
      aMR 1 2 (ako s (ULift.up 1))
          ((aWQ X).d 1 2 phi) -
        aMR 1 1 ((zY X).d 3 2
          (ako s (ULift.up 1))) phi := by
  rw [e8o, e8o, e8n]
  simp only [cXS, map_sum, LinearMap.sum_apply, nKz]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    pow_zero, pow_succ, mul_neg, mul_one, add_zero, one_smul]
  rw [e8n (s.comp (dwR 2 1)),
    e8n (s.comp (cFT 1 2))]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    pow_zero, pow_succ, mul_neg, mul_one, add_zero, neg_neg,
    one_smul, map_add, cqD 1 1, e8o 1 1]
  simp only [front_eq, back_eq, gkj, ContinuousMap.comp_assoc, nKw,
    neg_one_zsmul, map_neg]
  simp only [smc]
  let e (a b : Fin 4) : (zY X).X 1 :=
    ako (s.comp (nKx a b)) (ULift.up 1)
  change (bRI 1 phi (e 0 1)) • (e 2 3 + (-e 1 3 + e 1 2)) =
    (bRI 1 phi (e 1 2) + (-bRI 1 phi (e 0 2) +
      bRI 1 phi (e 0 1))) • e 2 3 -
    (bRI 1 phi (e 1 2) • e 2 3 +
      (-(bRI 1 phi (e 0 2) • e 2 3) +
        (bRI 1 phi (e 0 1) • e 1 3 +
          -(bRI 1 phi (e 0 1) • e 1 2))))
  exact aeTT _ _ _ _ _ _
private theorem aeTV {A : Type*} [AddCommGroup A]
    (a b c : Int) (u v w z : A) :
    a • (u + (-v + (w + -z))) =
      (b + (-c + a)) • u -
        (b • u + (-(c • u) + (a • v + (-(a • w) + a • z)))) := by
  simp only [zsmul_add, zsmul_neg, add_zsmul, neg_zsmul]
  abel
private theorem aeTW (s : C(anC 4, X))
    (phi : (aWQ X).X 1) :
    (zY X).d 3 2
        (aMR 3 1 (ako s (ULift.up 1)) phi) =
      aMR 2 2 (ako s (ULift.up 1))
          ((aWQ X).d 1 2 phi) -
        aMR 2 1 ((zY X).d 4 3
          (ako s (ULift.up 1))) phi := by
  rw [e8o, e8o, e8n]
  simp only [cXS, map_sum, LinearMap.sum_apply, nKz]
  rw [e8n (s.comp (dwR 3 1)),
    e8n (s.comp (cFT 2 2))]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    pow_zero, pow_succ, mul_neg, mul_one, add_zero, neg_neg,
    one_smul, neg_one_zsmul, map_add, map_neg,
    cqD 2 1, e8o 2 1]
  simp only [front_eq, back_eq, gkj, ContinuousMap.comp_assoc, nKw]
  simp only [smc, sme]
  let e (a b : Fin 5) : (zY X).X 1 :=
    ako (s.comp (nKx a b)) (ULift.up 1)
  let t (a b c : Fin 5) : (zY X).X 2 :=
    ako (s.comp (nKy a b c)) (ULift.up 1)
  change (bRI 1 phi (e 0 1)) • (t 2 3 4 + (-t 1 3 4 + (t 1 2 4 + -t 1 2 3))) =
    (bRI 1 phi (e 1 2) + (-bRI 1 phi (e 0 2) +
      bRI 1 phi (e 0 1))) • t 2 3 4 -
    (bRI 1 phi (e 1 2) • t 2 3 4 +
      (-(bRI 1 phi (e 0 2) • t 2 3 4) +
        (bRI 1 phi (e 0 1) • t 1 3 4 +
          (-(bRI 1 phi (e 0 1) • t 1 2 4) +
            bRI 1 phi (e 0 1) • t 1 2 3))))
  exact aeTV _ _ _ _ _ _ _
private theorem aeTX {A : Type*} [AddCommGroup A]
    (a b : Int) (u v w z : A) :
    a • (u + (-v + (w + -z))) =
      (b • u + (-(a • v) + (a • w + -(a • z)))) - (b + -a) • u := by
  simp only [zsmul_add, zsmul_neg, add_zsmul, neg_zsmul]
  abel
private theorem aeTY (s : C(anC 3, X))
    (phi : (aWQ X).X 0) :
    (zY X).d 3 2
        (aMR 3 0 (ako s (ULift.up 1)) phi) =
      aMR 2 0 ((zY X).d 3 2
          (ako s (ULift.up 1))) phi -
        aMR 2 1 (ako s (ULift.up 1))
          ((aWQ X).d 0 1 phi) := by
  rw [e8o, e8n, e8o]
  simp only [cXS, map_sum, LinearMap.sum_apply, nKz]
  rw [e8n (s.comp (dwR 3 0)),
    e8n (s.comp (cFT 2 1))]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    pow_zero, pow_succ, mul_neg, mul_one, add_zero, neg_neg,
    one_smul, neg_one_zsmul, map_add, map_neg,
    cqD 2 0, e8o 2 0]
  simp only [front_eq, back_eq, gkj, ContinuousMap.comp_assoc, nKw]
  simp only [aeTS, sme]
  let v (a : Fin 4) : (zY X).X 0 :=
    ako (s.comp (smd a)) (ULift.up 1)
  let t (a b c : Fin 4) : (zY X).X 2 :=
    ako (s.comp (nKy a b c)) (ULift.up 1)
  change bRI 0 phi (v 0) • (t 1 2 3 + (-t 0 2 3 + (t 0 1 3 + -t 0 1 2))) =
    (bRI 0 phi (v 1) • t 1 2 3 +
      (-(bRI 0 phi (v 0) • t 0 2 3) +
        (bRI 0 phi (v 0) • t 0 1 3 + -(bRI 0 phi (v 0) • t 0 1 2)))) -
    (bRI 0 phi (v 1) + -bRI 0 phi (v 0)) • t 1 2 3
  exact aeTX _ _ _ _ _ _
theorem sl5 (c : (zY X).X 3)
    (phi : (aWQ X).X 1) :
    (zY X).d 2 1 (aMR 2 1 c phi) =
      aMR 1 2 c ((aWQ X).d 1 2 phi) -
        aMR 1 1 ((zY X).d 3 2 c) phi := by
  classical
  rw [cFP 3 c]
  simp only [map_sum, LinearMap.sum_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  let a := aCU X 3 c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  have hg : ako s a =
      a.down • (ako s (ULift.up 1)) := by
    conv_lhs => rw [ha, cXS]
  change (zY X).d 2 1 (aMR 2 1 (ako s a) phi) =
    aMR 1 2 (ako s a) ((aWQ X).d 1 2 phi) -
      aMR 1 1 ((zY X).d 3 2 (ako s a)) phi
  rw [hg, cqD, cXS, aeTU,
    cqD, cXS, cqD, zsmul_sub]
theorem aeTv (c : (zY X).X 4)
    (phi : (aWQ X).X 1) :
    (zY X).d 3 2 (aMR 3 1 c phi) =
      aMR 2 2 c ((aWQ X).d 1 2 phi) -
        aMR 2 1 ((zY X).d 4 3 c) phi := by
  classical
  rw [cFP 4 c]
  simp only [map_sum, LinearMap.sum_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  let a := aCU X 4 c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  have hg : ako s a =
      a.down • (ako s (ULift.up 1)) := by
    conv_lhs => rw [ha, cXS]
  change (zY X).d 3 2 (aMR 3 1 (ako s a) phi) =
    aMR 2 2 (ako s a) ((aWQ X).d 1 2 phi) -
      aMR 2 1 ((zY X).d 4 3 (ako s a)) phi
  rw [hg, cqD, cXS, aeTW,
    cqD, cXS, cqD, zsmul_sub]
theorem aeTt (c : (zY X).X 3)
    (phi : (aWQ X).X 0) :
    (zY X).d 3 2 (aMR 3 0 c phi) =
      aMR 2 0 ((zY X).d 3 2 c) phi -
        aMR 2 1 c ((aWQ X).d 0 1 phi) := by
  classical
  rw [cFP 3 c]
  simp only [map_sum, LinearMap.sum_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  let a := aCU X 3 c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  have hg : ako s a =
      a.down • (ako s (ULift.up 1)) := by
    conv_lhs => rw [ha, cXS]
  change (zY X).d 3 2 (aMR 3 0 (ako s a) phi) =
    aMR 2 0 ((zY X).d 3 2 (ako s a)) phi -
      aMR 2 1 (ako s a) ((aWQ X).d 0 1 phi)
  rw [hg, cqD, cXS, aeTY,
    cXS, cqD, cqD, zsmul_sub]
end
end Poincare.Topology
end
section
open Set
open scoped ContDiff
namespace Poincare
noncomputable def bSn (δ : ℝ) (hδ : 0 < δ) :
    (n : ℕ) → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ
  | 0, _ => fun _ => 1
  | n + 1, f =>
    let d := deriv (bsJ δ hδ) (f 0 - bH7 δ hδ n (Fin.tail f))
    Fin.cases ((1 - d) / 2)
      (fun i => ((1 + d) / 2) * bSn δ hδ n (Fin.tail f) i)
theorem kTO (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (f : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : 0 ≤ bSn δ hδ n f i := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih =>
    have hd := abs_le.mp (n9I δ hδ
      (f 0 - bH7 δ hδ n (Fin.tail f)))
    refine Fin.cases (by dsimp [bSn]; linarith) (fun i => ?_) i
    exact mul_nonneg (by linarith) (ih (Fin.tail f) i)
theorem kTP (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (f : Fin (n + 1) → ℝ) : ∑ i, bSn δ hδ n f i = 1 := by
  induction n with
  | zero => simp [bSn]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [bSn, Fin.cases_zero, Fin.cases_succ]
    rw [← Finset.mul_sum, ih]
    ring
end Poincare
end
section
open Set Filter
open scoped ContDiff Topology Manifold
namespace Poincare.Analysis.Calculus
theorem zoy
    {d : ℕ} {V K : Set (Qa ℝ (Fin d))}
    (hV : IsOpen V) (hK : Qj K) (hKV : K ⊆ V)
    {f : ℕ → Qa ℝ (Fin d) → Qa ℝ (Fin d)}
    (hlocal : ∀ x ∈ V, ∃ W : Set (Qa ℝ (Fin d)),
      IsOpen W ∧ x ∈ W ∧ ∀ᶠ k in atTop, Qf ℝ ∞ (f k) W)
    (nQ : ∀ m C, Qj C → C ⊆ V → Qg
      (fun k => iteratedFDeriv ℝ m (f k)) (iteratedFDeriv ℝ m id) atTop C) :
    ∃ W S : Set (Qa ℝ (Fin d)),
      IsOpen W ∧ K ⊆ W ∧ W ⊆ V ∧ Qj S ∧ S ⊆ V ∧
      ∃ a : ℕ → Qa ℝ (Fin d) ≃ₜ Qa ℝ (Fin d),
        (∀ᶠ k in atTop, Qc ℝ ∞ (a k) ∧ Qc ℝ ∞ (a k).symm ∧
          EqOn (a k) (f k) W ∧ (∀ x, x ∉ S → a k x = x) ∧
          (∀ x, f k x = x → a k x = x) ∧
          ∀ U : Set (Qa ℝ (Fin d)), S ⊆ U → (a k) '' U = U) ∧
        ∀ m C, Qj C → Qg
          (fun k => iteratedFDeriv ℝ m (a k)) (iteratedFDeriv ℝ m id) atTop C := by
  obtain ⟨K', hK', hKK', cuz⟩ := exists_compact_between hK hV hKV
  obtain ⟨C, hC, hCc, kD6, hCV⟩ := exists_compact_closed_between hK' hV cuz
  obtain ⟨χ, awy, bsI, _⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ, Qa ℝ (Fin d))) hK'.isClosed kD6 (n := ⊤)
  have hχ : Qc ℝ ∞ (χ : Qa ℝ (Fin d) → ℝ) := χ.contMDiff.contDiff
  have hsupport : tsupport (χ : Qa ℝ (Fin d) → ℝ) ⊆ C := by
    apply closure_minimal _ hCc
    intro x hx
    by_contra hxc
    exact hx (bsI x hxc)
  have hχc : Qb (χ : Qa ℝ (Fin d) → ℝ) :=
    hC.of_isClosed_subset isClosed_closure hsupport
  have hχV := hsupport.trans hCV
  have hzero (B : Set (Qa ℝ (Fin d))) (hB : Qj B) (hBV : B ⊆ V) :
      Qg f id atTop B := by
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
      (ContinuousMultilinearMap.uniformContinuous_eval_const
        (0 : Fin 0 → Qa ℝ (Fin d))).comp_tendstoUniformlyOn (nQ 0 B hB hBV)
  have hone : Qg (fun k => fderiv ℝ (f k))
      (fun _ => ContinuousLinearMap.id ℝ (Qa ℝ (Fin d)))
      atTop (tsupport (χ : Qa ℝ (Fin d) → ℝ)) := by
    have hid (q : Qa ℝ (Fin d) → Qa ℝ (Fin d)) :
        (fun x => continuousMultilinearCurryFin1 ℝ (Qa ℝ (Fin d))
          (Qa ℝ (Fin d)) (iteratedFDeriv ℝ 1 q x)) = fderiv ℝ q := by
      funext x
      apply ContinuousLinearMap.ext
      intro v
      simp [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
    have hid' : fderiv ℝ (id : Qa ℝ (Fin d) → Qa ℝ (Fin d)) =
        fun _ => ContinuousLinearMap.id ℝ (Qa ℝ (Fin d)) := by
      funext x
      exact fderiv_id
    simpa only [Function.comp_def, hid, hid'] using
      (continuousMultilinearCurryFin1 ℝ (Qa ℝ (Fin d))
        (Qa ℝ (Fin d))).isometry.uniformContinuous.comp_tendstoUniformlyOn
        (nQ 1 _ hχc.isCompact hχV)
  have dUj := aeLB hχ hχc
    (gjA hχc.isCompact hχV hlocal)
    (hzero _ hχc.isCompact hχV) hone
  obtain ⟨a, ha⟩ := dUj.choice
  refine ⟨interior K', tsupport (χ : Qa ℝ (Fin d) → ℝ),
    isOpen_interior, hKK', interior_subset.trans cuz, hχc.isCompact, hχV, a, ?_, ?_⟩
  · filter_upwards [ha] with k hk
    refine ⟨hk.2.1, hk.2.2.1, ?_, hk.2.2.2.2, ?_, ?_⟩
    · intro x hx
      exact hk.2.2.2.1 x (awy.self_of_nhdsSet x (interior_subset hx))
    · intro x hx
      simp only [hk.1 x, hx, sub_self, smul_zero, add_zero]
    · intro U hSU
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_contra hy
        have hxy := (a k).injective (hk.2.2.2.2 (a k x) (fun h => hy (hSU h)))
        exact hy (hxy.symm ▸ hx)
      · intro hy
        refine ⟨(a k).symm y, ?_, (a k).apply_symm_apply y⟩
        by_contra hx
        have hey := hk.2.2.2.2 ((a k).symm y) (fun h => hx (hSU h))
        rw [(a k).apply_symm_apply] at hey
        exact hx (hey ▸ hy)
  · intro m B hB
    have hpoint : ∀ x ∈ V, Tendsto (fun k => f k x) atTop (𝓝 x) := by
      intro x hx
      exact (hzero {x} isCompact_singleton (singleton_subset_iff.mpr hx)).tendsto_at
        (mem_singleton x)
    have hconv := qkp hpoint hlocal
      (eaI hV contDiff_id.contDiffOn nQ)
      hχ hχc hχV m hB
    apply hconv.congr
    filter_upwards [ha] with k hk x _
    exact congrArg (fun q => iteratedFDeriv ℝ m q x) (funext hk.1).symm
end Poincare.Analysis.Calculus
end
section
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Analysis.Calculus
theorem baA
    {E F : Type*} [Qd E] [Qk ℝ E]
    [Qd F] [Qk ℝ F]
    {V : Set E} (hV : IsOpen V) {f g : E → F} (heq : EqOn f g V) (m : ℕ) :
    EqOn (iteratedFDeriv ℝ m f) (iteratedFDeriv ℝ m g) V := by
  intro x hx
  have iJ : f =ᶠ[𝓝 x] g := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact heq hy
  exact (iJ.iteratedFDeriv ℝ m).self_of_nhds
variable {d : ℕ} {F : Type*} [Qd F] [Qk ℝ F]
    {U : Set (Qa ℝ (Fin d))}
    {f : ℕ → Qa ℝ (Fin d) → F}
    {F₀ : Qa ℝ (Fin d) → F}
theorem pbK
    (hU : IsOpen U)
    (hlocal : ∀ x ∈ U, ∃ V : Set (Qa ℝ (Fin d)),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∀ m K, Qj K → K ⊆ V →
        Qg (fun k => iteratedFDeriv ℝ m (f k))
          (iteratedFDeriv ℝ m F₀) atTop K)
    (m : ℕ) {K : Set (Qa ℝ (Fin d))}
    (hK : Qj K) (hKU : K ⊆ U) :
    Qg (fun k => iteratedFDeriv ℝ m (f k))
      (iteratedFDeriv ℝ m F₀) atTop K := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp ?_ K hKU hK
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro x hx
  obtain ⟨V, hV, hxV, _, nQ⟩ := hlocal x hx
  obtain ⟨C, ⟨hCn, hC⟩, hCV⟩ :=
    (compact_basis_nhds x).mem_iff.mp (hV.mem_nhds hxV)
  exact ⟨C, nhdsWithin_le_nhds hCn, nQ m C hC hCV⟩
theorem jMF
    (hU : IsOpen U)
    (hlocal : ∀ x ∈ U, ∃ V : Set (Qa ℝ (Fin d)),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∃ g : ℕ → Qa ℝ (Fin d) → F,
        ∃ G : Qa ℝ (Fin d) → F,
          (∀ᶠ k in atTop, EqOn (f k) (g k) V) ∧ EqOn F₀ G V ∧
          ∀ m K, Qj K → K ⊆ V →
            Qg (fun k => iteratedFDeriv ℝ m (g k))
              (iteratedFDeriv ℝ m G) atTop K)
    (m : ℕ) {K : Set (Qa ℝ (Fin d))}
    (hK : Qj K) (hKU : K ⊆ U) :
    Qg (fun k => iteratedFDeriv ℝ m (f k))
      (iteratedFDeriv ℝ m F₀) atTop K := by
  apply pbK hU ?_ m hK hKU
  intro x hx
  obtain ⟨V, hV, hxV, hVU, g, G, heq, abE, nQ⟩ := hlocal x hx
  refine ⟨V, hV, hxV, hVU, ?_⟩
  intro l C hC hCV
  apply ((nQ l C hC hCV).congr ?_).congr_right
    ((baA hV abE.symm l).mono hCV)
  exact heq.mono fun _ hk => (baA hV hk.symm l).mono hCV
end Poincare.Analysis.Calculus
end
section
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Analysis.Calculus
theorem b6v
    {E F : Type*} [Qd E] [Qk ℝ E]
    [Qd F] [Qk ℝ F]
    {U K : Set E} {f : ℕ → E → F} (hK : Qj K) (hKU : K ⊆ U)
    (hlocal : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧
      ∀ᶠ k in atTop, Qf ℝ ∞ (f k) V) :
    ∀ᶠ k in atTop, ∀ x ∈ K, Qz ℝ ∞ (f k) x := by
  refine hK.induction_on (p := fun S => ∀ᶠ k in atTop,
    ∀ x ∈ S, Qz ℝ ∞ (f k) x) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall (by simp)
  · intro S T hST hT
    exact hT.mono fun _ hk x hx => hk x (hST hx)
  · intro S T hS hT
    filter_upwards [hS, hT] with k hkS hkT x hx
    exact hx.elim (hkS x) (hkT x)
  · intro x hx
    obtain ⟨V, hV, hxV, bhe⟩ := hlocal x (hKU hx)
    exact ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV),
      bhe.mono fun _ hk _ hy => hk.contDiffAt (hV.mem_nhds hy)⟩
private theorem kD4
    {d : ℕ} {F : Type*} [Qd F] [Qk ℝ F]
    {U : Set (Qa ℝ (Fin d))} (hU : IsOpen U)
    {f : ℕ → Qa ℝ (Fin d) → F} {f₀ : Qa ℝ (Fin d) → F}
    (nQ : ∀ K, Qj K → K ⊆ U → Qg
      (fun k => iteratedFDeriv ℝ 0 (f k)) (iteratedFDeriv ℝ 0 f₀) atTop K) :
    TendstoLocallyUniformlyOn f f₀ atTop U := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr
  intro K hKU hK
  simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
    (ContinuousMultilinearMap.uniformContinuous_eval_const (0 : Fin 0 →
      Qa ℝ (Fin d))).comp_tendstoUniformlyOn (nQ K hK hKU)
theorem sja
    {d : ℕ} {F : Type*} [Qd F] [Qk ℝ F]
    [FiniteDimensional ℝ F]
    {U V : Set (Qa ℝ (Fin d))} (hU : IsOpen U) (hV : IsOpen V)
    {f : ℕ → Qa ℝ (Fin d) → F}
    {g : ℕ → Qa ℝ (Fin d) → Qa ℝ (Fin d)}
    {f₀ : Qa ℝ (Fin d) → F}
    {g₀ : Qa ℝ (Fin d) → Qa ℝ (Fin d)}
    (hf₀ : Qf ℝ ∞ f₀ U) (hg₀ : Qf ℝ ∞ g₀ V)
    (hgU : MapsTo g₀ V U)
    (bmT : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qf ℝ ∞ (f k) W)
    (bMm : ∀ x ∈ V, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qf ℝ ∞ (g k) W)
    (aO6 : ∀ m K, Qj K → K ⊆ U → Qg
      (fun k => iteratedFDeriv ℝ m (f k)) (iteratedFDeriv ℝ m f₀) atTop K)
    (bq4 : ∀ m K, Qj K → K ⊆ V → Qg
      (fun k => iteratedFDeriv ℝ m (g k)) (iteratedFDeriv ℝ m g₀) atTop K) :
    (∀ x ∈ V, ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
      ∀ᶠ k in atTop, Qf ℝ ∞ (f k ∘ g k) W) ∧
      ∀ m K, Qj K → K ⊆ V → Qg
        (fun k => iteratedFDeriv ℝ m (f k ∘ g k))
        (iteratedFDeriv ℝ m (f₀ ∘ g₀)) atTop K := by
  have dL2 := kD4 hU (aO6 0)
  have eMG := kD4 hV (bq4 0)
  have hgc (K : Set (Qa ℝ (Fin d))) (hK : Qj K) (hKV : K ⊆ V) :
      Qg g g₀ atTop K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp (eMG.mono hKV)
  have hfb := eaI hU hf₀ aO6
  have hgb := eaI hV hg₀ bq4
  have hlocal : ∀ x ∈ V, ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
      ∀ᶠ k in atTop, Qf ℝ ∞ (f k ∘ g k) W := by
    intro x hx
    obtain ⟨K, hK, hxK, hKV⟩ := exists_compact_between isCompact_singleton hV
      (singleton_subset_iff.mpr hx)
    obtain ⟨T, hT, hTU, hmap⟩ := evL hK hU
      (hg₀.continuousOn.mono hKV) (hgU.mono_left hKV) (hgc K hK hKV)
    refine ⟨interior K, isOpen_interior, hxK (mem_singleton x), interior_subset.trans hKV, ?_⟩
    filter_upwards [hmap,
      b6v hT hTU bmT,
      b6v hK hKV bMm]
      with k a29 hkf hkg y hy
    exact ((hkf _ (a29 (interior_subset hy))).comp y
      (hkg y (interior_subset hy))).contDiffWithinAt
  refine ⟨hlocal, fun m K hK hKV => ?_⟩
  have hbound : ax4 V (fun k => f k ∘ g k) := by
    intro C hC hCV l
    obtain ⟨T, hT, hTU, hmap⟩ := evL hC hU
      (hg₀.continuousOn.mono hCV) (hgU.mono_left hCV) (hgc C hC hCV)
    obtain ⟨A, _, hA⟩ := hfb.bp8 hT hTU l
    obtain ⟨B, _, hB⟩ := hgb.bp8 hC hCV l
    refine ⟨l.factorial * A * (max B 1) ^ l, ?_⟩
    filter_upwards [hmap, hA, hB,
      b6v hT hTU bmT,
      b6v hC hCV bMm]
      with k a29 hkA hkB hkf hkg x hx
    apply cyN (hkg x hx) (hkf _ (a29 hx)) l
      (fun r hr => hkA r hr _ (a29 hx))
    intro r hr hrl
    exact (hkB r hrl x hx).trans ((le_max_left _ _).trans
      (le_self_pow₀ (le_max_right B 1) (Nat.ne_of_gt hr)))
  have hpoint (x : Qa ℝ (Fin d)) (hx : x ∈ V) :
      Tendsto (fun k => (f k ∘ g k) x) atTop (𝓝 ((f₀ ∘ g₀) x)) :=
    dL2.tendsto_comp (hf₀.continuousOn _ (hgU hx)) (hgU hx)
      (tendsto_nhdsWithin_iff.mpr ⟨eMG.tendsto_at hx,
        (eMG.tendsto_at hx).eventually (hU.mem_nhds (hgU hx))⟩)
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    ((gK8
      hpoint hlocal hbound m).mono hKV)
theorem dj5
    {E F : Type*} [Qd E] [Qk ℝ E]
    [Qd F] [Qk ℝ F]
    {f : ℕ → E → F} {f₀ : E → F} {K : Set E} (m : ℕ)
    (nQ : Qg (fun k => iteratedFDeriv ℝ (m + 1) (f k))
      (iteratedFDeriv ℝ (m + 1) f₀) atTop K) :
    Qg (fun k => iteratedFDeriv ℝ m (fderiv ℝ (f k)))
      (iteratedFDeriv ℝ m (fderiv ℝ f₀)) atTop K := by
  have heq (q : E → F) : (fun x => continuousMultilinearCurryRightEquiv' ℝ m E F
      (iteratedFDeriv ℝ (m + 1) q x)) = iteratedFDeriv ℝ m (fderiv ℝ q) := by
    funext x
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply]
  simpa only [Function.comp_def, heq] using
    (continuousMultilinearCurryRightEquiv' ℝ m E F).isometry.uniformContinuous.comp_tendstoUniformlyOn nQ
private theorem lnP
    {E F G H : Type*} [Qd E] [Qk ℝ E]
    [Qd F] [Qk ℝ F]
    [Qd G] [Qk ℝ G]
    [Qd H] [Qk ℝ H]
    (B : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G} {x : E}
    (hf : Qz ℝ ∞ f x) (hg : Qz ℝ ∞ g x) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y => B (f y) (g y)) x‖ ≤
      ‖B‖ * ∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) *
        ‖iteratedFDeriv ℝ l f x‖ * ‖iteratedFDeriv ℝ (m - l) g x‖ := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := (m : ℕ∞ω)) (by exact_mod_cast le_top) (by simp)
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn (m := (m : ℕ∞ω)) (by exact_mod_cast le_top) (by simp)
  obtain ⟨v, hv, hvo, hxv⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear
    (hfs.mono (fun _ hy => (hv hy).1)) (hgt.mono (fun _ hy => (hv hy).2))
    hvo.uniqueDiffOn hxv (le_refl (m : ℕ∞ω))
  simpa only [iteratedFDerivWithin_of_isOpen _ hvo hxv] using h
theorem nIB
    {d : ℕ} {F G H : Type*}
    [Qd F] [Qk ℝ F]
    [Qd G] [Qk ℝ G]
    [Qd H] [Qk ℝ H] [FiniteDimensional ℝ H]
    {U : Set (Qa ℝ (Fin d))} (hU : IsOpen U)
    (B : F →L[ℝ] G →L[ℝ] H)
    {f : ℕ → Qa ℝ (Fin d) → F} {f₀ : Qa ℝ (Fin d) → F}
    {g : ℕ → Qa ℝ (Fin d) → G} {g₀ : Qa ℝ (Fin d) → G}
    (hf₀ : Qf ℝ ∞ f₀ U) (hg₀ : Qf ℝ ∞ g₀ U)
    (bmT : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qf ℝ ∞ (f k) W)
    (bMm : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qf ℝ ∞ (g k) W)
    (aO6 : ∀ m K, Qj K → K ⊆ U → Qg
      (fun k => iteratedFDeriv ℝ m (f k)) (iteratedFDeriv ℝ m f₀) atTop K)
    (bq4 : ∀ m K, Qj K → K ⊆ U → Qg
      (fun k => iteratedFDeriv ℝ m (g k)) (iteratedFDeriv ℝ m g₀) atTop K) :
    (∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∀ᶠ k in atTop, Qf ℝ ∞ (fun y => B (f k y) (g k y)) W) ∧
      ∀ m K, Qj K → K ⊆ U → Qg
        (fun k => iteratedFDeriv ℝ m (fun y => B (f k y) (g k y)))
        (iteratedFDeriv ℝ m (fun y => B (f₀ y) (g₀ y))) atTop K := by
  have hlocal : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∀ᶠ k in atTop, Qf ℝ ∞ (fun y => B (f k y) (g k y)) W := by
    intro x hx
    obtain ⟨V, hV, hxV, hf⟩ := bmT x hx
    obtain ⟨W, hW, hxW, hg⟩ := bMm x hx
    refine ⟨U ∩ V ∩ W, (hU.inter hV).inter hW, ⟨⟨hx, hxV⟩, hxW⟩,
      fun _ hy => hy.1.1, ?_⟩
    filter_upwards [hf, hg] with k hkf hkg
    exact B.isBoundedBilinearMap.contDiff.comp₂_contDiffOn
      (hkf.mono fun _ hy => hy.1.2) (hkg.mono fun _ hy => hy.2)
  refine ⟨hlocal, fun m K hK hKU => ?_⟩
  have hfb := eaI hU hf₀ aO6
  have hgb := eaI hU hg₀ bq4
  have hbound : ax4 U (fun k y => B (f k y) (g k y)) := by
    intro C hC hCU l
    obtain ⟨A, hA0, hA⟩ := hfb.bp8 hC hCU l
    obtain ⟨D, hD0, hD⟩ := hgb.bp8 hC hCU l
    refine ⟨‖B‖ * ∑ r ∈ Finset.range (l + 1), (l.choose r : ℝ) * A * D, ?_⟩
    filter_upwards [hA, hD,
      b6v hC hCU bmT,
      b6v hC hCU bMm]
      with k hkA hkD hkf hkg x hx
    refine (lnP B (hkf x hx) (hkg x hx) l).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg B)
    apply Finset.sum_le_sum
    intro r hr
    have hrl := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hkA r hrl x hx) (by positivity))
      (hkD (l - r) (Nat.sub_le _ _) x hx) (norm_nonneg _) (by positivity)
  have dMJ := kD4 hU (aO6 0)
  have ksq := kD4 hU (bq4 0)
  have hpoint (x : Qa ℝ (Fin d)) (hx : x ∈ U) :
      Tendsto (fun k => B (f k x) (g k x)) atTop (𝓝 (B (f₀ x) (g₀ x))) :=
    (B.isBoundedBilinearMap.continuous.tendsto (f₀ x, g₀ x)).comp
      ((dMJ.tendsto_at hx).prodMk_nhds (ksq.tendsto_at hx))
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    ((gK8
      hpoint hlocal hbound m).mono hKU)
theorem jME
    {d : ℕ} {U V : Set (Qa ℝ (Fin d))}
    (hU : IsOpen U) (hV : IsOpen V)
    {B : ℕ → Qa ℝ (Fin d) → Qa ℝ (Fin d) →L[ℝ]
      Qa ℝ (Fin d) →L[ℝ] ℝ}
    {B₀ : Qa ℝ (Fin d) → Qa ℝ (Fin d) →L[ℝ]
      Qa ℝ (Fin d) →L[ℝ] ℝ}
    {a : ℕ → Qa ℝ (Fin d) → Qa ℝ (Fin d)}
    {a₀ : Qa ℝ (Fin d) → Qa ℝ (Fin d)}
    (hB₀ : Qf ℝ ∞ B₀ U) (ha₀ : Qf ℝ ∞ a₀ V)
    (haU : MapsTo a₀ V U)
    (bfK : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qf ℝ ∞ (B k) W)
    (cC4 : ∀ x ∈ V, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qf ℝ ∞ (a k) W)
    (bfW : ∀ m K, Qj K → K ⊆ U → Qg
      (fun k => iteratedFDeriv ℝ m (B k)) (iteratedFDeriv ℝ m B₀) atTop K)
    (bDe : ∀ m K, Qj K → K ⊆ V → Qg
      (fun k => iteratedFDeriv ℝ m (a k)) (iteratedFDeriv ℝ m a₀) atTop K) :
    (∀ x ∈ V, ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧ ∀ᶠ k in atTop,
      Qf ℝ ∞ (fun y => (B k (a k y)).bilinearComp
        (fderiv ℝ (a k) y) (fderiv ℝ (a k) y)) W) ∧
      ∀ m K, Qj K → K ⊆ V → Qg
        (fun k => iteratedFDeriv ℝ m (fun y => (B k (a k y)).bilinearComp
          (fderiv ℝ (a k) y) (fderiv ℝ (a k) y)))
        (iteratedFDeriv ℝ m (fun y => (B₀ (a₀ y)).bilinearComp
          (fderiv ℝ a₀ y) (fderiv ℝ a₀ y))) atTop K := by
  let E := Qa ℝ (Fin d)
  let T := E →L[ℝ] E →L[ℝ] ℝ
  let : Qd T := inferInstance
  let : Qk ℝ T := inferInstance
  let : Qd (E →L[ℝ] E) := inferInstance
  let : Qk ℝ (E →L[ℝ] E) := inferInstance
  let flip : T →L[ℝ] T :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let op : T →L[ℝ] (E →L[ℝ] E) →L[ℝ] T :=
    (ContinuousLinearMap.compL ℝ (E →L[ℝ] E) T T flip).comp
      (ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ))
  have hop (b : T) (A : E →L[ℝ] E) : op b A = (b.comp A).flip := rfl
  obtain ⟨c3u, dUs⟩ := sja hU hV hB₀ ha₀ haU
    bfK cC4 bfW bDe
  have hC₀ : Qf ℝ ∞ (B₀ ∘ a₀) V := hB₀.comp ha₀ haU
  have hd₀ : Qf ℝ ∞ (fderiv ℝ a₀) V :=
    ha₀.fderiv_of_isOpen hV (by simp)
  have czL : ∀ x ∈ V, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qf ℝ ∞ (fderiv ℝ (a k)) W := by
    intro x hx
    obtain ⟨W, hW, hxW, hks⟩ := cC4 x hx
    exact ⟨W, hW, hxW, hks.mono fun k hk => hk.fderiv_of_isOpen hW (by simp)⟩
  have cTa : ∀ m K, Qj K → K ⊆ V → Qg
      (fun k => iteratedFDeriv ℝ m (fderiv ℝ (a k)))
      (iteratedFDeriv ℝ m (fderiv ℝ a₀)) atTop K :=
    fun m K hK hKV => dj5 m (bDe (m + 1) K hK hKV)
  obtain ⟨eWO, dEz⟩ := nIB hV op hC₀ hd₀
    (fun x hx => let ⟨W, hW, hxW, _, hks⟩ := c3u x hx; ⟨W, hW, hxW, hks⟩)
    czL dUs cTa
  have cIQ : Qf ℝ ∞ (fun y => op (B₀ (a₀ y)) (fderiv ℝ a₀ y)) V :=
    op.isBoundedBilinearMap.contDiff.comp₂_contDiffOn hC₀ hd₀
  have kJ := nIB hV op cIQ hd₀
    (fun x hx => let ⟨W, hW, hxW, _, hks⟩ := eWO x hx; ⟨W, hW, hxW, hks⟩)
    czL dEz cTa
  simpa only [hop, Function.comp_apply, ContinuousLinearMap.bilinearComp] using kJ
end Poincare.Analysis.Calculus
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace
  RealInnerProductSpace
namespace Poincare.Analysis.Sobolev
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
theorem goU
    {K Ω' : Set E} (hK : Qj K) (hΩ' : IsOpen Ω') (i95 : K ⊆ Ω') :
    ∃ η : E → ℝ,
      Qc ℝ (⊤ : ℕ∞) η ∧
      Qb η ∧
      Set.range η ⊆ Set.Icc (0 : ℝ) 1 ∧
      (∀ x ∈ K, η x = 1) ∧
      tsupport η ⊆ Ω' := by
  obtain ⟨δ, hδ_pos, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ' i95
  rcases exists_contMDiff_support_eq_eq_one_iff
      (I := modelWithCornersSelf ℝ E) (s := Metric.thickening δ K) (t := K)
      isOpen_thickening hK.isClosed (self_subset_thickening hδ_pos K) with
    ⟨η, bBH, blX, dLi, e7o⟩
  refine ⟨η, contMDiff_iff_contDiff.mp bBH, ?_, blX, ?_, ?_⟩
  · apply HasCompactSupport.intro' (K := Metric.cthickening δ K)
    · exact hK.cthickening (r := δ)
    · simpa using (isClosed_cthickening : IsClosed (Metric.cthickening δ K))
    · intro x hx
      have hxt : x ∉ tsupport η := by
        intro hxt
        have eF9 : x ∈ closure (Metric.thickening δ K) := by
          rw [tsupport, dLi] at hxt
          exact hxt
        exact hx ((Metric.closure_thickening_subset_cthickening δ K) eF9)
      exact image_eq_zero_of_notMem_tsupport hxt
  · intro x hx
    exact (e7o x).1 hx
  · rw [tsupport, dLi]
    exact (Metric.closure_thickening_subset_cthickening δ K).trans hδΩ
omit [NeZero d] in
private lemma aeoo (Ω'' : Set E) :
    Qc ℝ (⊤ : ℕ∞) (0 : E → ℝ) ∧
      Qb (0 : E → ℝ) ∧
      tsupport (0 : E → ℝ) ⊆ Ω'' := by
  refine ⟨contDiff_const, HasCompactSupport.zero, ?_⟩
  have h_supp : Function.support (0 : E → ℝ) = ∅ := by
    ext x; simp
  rw [tsupport, h_supp, closure_empty]
  exact empty_subset _
omit [NeZero d] in
private lemma aeop
    {Ω'' : Set E}
    {φ ψ : E → ℝ}
    (hφ : Qc ℝ (⊤ : ℕ∞) φ ∧ Qb φ ∧ tsupport φ ⊆ Ω'')
    (hψ : Qc ℝ (⊤ : ℕ∞) ψ ∧ Qb ψ ∧ tsupport ψ ⊆ Ω'') :
    Qc ℝ (⊤ : ℕ∞) (φ + ψ) ∧
      Qb (φ + ψ) ∧
      tsupport (φ + ψ) ⊆ Ω'' := by
  refine ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1, ?_⟩
  refine subset_trans (tsupport_add (f := φ) (g := ψ)) ?_
  exact union_subset hφ.2.2 hψ.2.2
omit [NeZero d] in
private lemma aeoq
    {Ω'' : Set E}
    (c : ℝ) {φ : E → ℝ}
    (hφ : Qc ℝ (⊤ : ℕ∞) φ ∧ Qb φ ∧ tsupport φ ⊆ Ω'') :
    Qc ℝ (⊤ : ℕ∞) (c • φ) ∧
      Qb (c • φ) ∧
      tsupport (c • φ) ⊆ Ω'' := by
  refine ⟨contDiff_const.smul hφ.1, hφ.2.1.smul_left, ?_⟩
  refine subset_trans ?_ hφ.2.2
  have hsubset : Function.support (c • φ) ⊆ Function.support φ := by
    intro x hx
    rw [Function.mem_support] at hx ⊢
    intro hφx
    apply hx
    change c • φ x = 0
    rw [hφx]; simp
  exact closure_mono hsubset
def cdT (Ω'' : Set E) : Submodule ℝ (E → ℝ) where
  carrier := {φ | Qc ℝ (⊤ : ℕ∞) φ ∧ Qb φ ∧
    tsupport φ ⊆ Ω''}
  add_mem' := fun hφ hψ => aeop (Ω'' := Ω'') hφ hψ
  zero_mem' := aeoo (Ω'' := Ω'')
  smul_mem' := fun c _ hφ => aeoq (Ω'' := Ω'') c hφ
omit [NeZero d] in
@[simp] lemma afH0 {Ω'' : Set E} {φ : E → ℝ} :
    φ ∈ (cdT (d := d) Ω'') ↔
      Qc ℝ (⊤ : ℕ∞) φ ∧ Qb φ ∧ tsupport φ ⊆ Ω'' :=
  Iff.rfl
omit [NeZero d] in
lemma cFI
    {Ω'' : Set E}
    {φ : E → ℝ} (hφ : Qc ℝ (⊤ : ℕ∞) φ) (aBu : Qb φ) :
    MemLp φ 2 ((volume : Measure E).restrict Ω'') :=
  (hφ.continuous.memLp_of_hasCompactSupport aBu).restrict _
def cFJ (Ω'' : Set E) :
    cdT (d := d) Ω'' →ₗ[ℝ]
      Lp ℝ 2 ((volume : Measure E).restrict Ω'') where
  toFun φ :=
    (cFI (d := d) (Ω'' := Ω'') φ.2.1 φ.2.2.1).toLp φ.1
  map_add' φ ψ := by
    refine Lp.ext ?_
    have h1 : ⇑((cFI (d := d)
        (Ω'' := Ω'') (φ + ψ).2.1 (φ + ψ).2.2.1).toLp ((φ + ψ).1)) =ᵐ[
          (volume : Measure E).restrict Ω''] (φ + ψ).1 :=
      MemLp.coeFn_toLp _
    have h2 : ⇑((cFI (d := d)
        (Ω'' := Ω'') φ.2.1 φ.2.2.1).toLp φ.1 +
        (cFI (d := d)
          (Ω'' := Ω'') ψ.2.1 ψ.2.2.1).toLp ψ.1) =ᵐ[
          (volume : Measure E).restrict Ω'']
          ⇑((cFI (d := d)
              (Ω'' := Ω'') φ.2.1 φ.2.2.1).toLp φ.1) +
            ⇑((cFI (d := d)
              (Ω'' := Ω'') ψ.2.1 ψ.2.2.1).toLp ψ.1) :=
      Lp.coeFn_add _ _
    have h3 : ⇑((cFI (d := d)
        (Ω'' := Ω'') φ.2.1 φ.2.2.1).toLp φ.1) =ᵐ[
          (volume : Measure E).restrict Ω''] φ.1 :=
      MemLp.coeFn_toLp _
    have h4 : ⇑((cFI (d := d)
        (Ω'' := Ω'') ψ.2.1 ψ.2.2.1).toLp ψ.1) =ᵐ[
          (volume : Measure E).restrict Ω''] ψ.1 :=
      MemLp.coeFn_toLp _
    have aeor : ((φ + ψ :
        (cdT (d := d) Ω'')).1 : E → ℝ) =
        φ.1 + ψ.1 := rfl
    refine h1.trans ?_
    refine (h2.trans ?_).symm
    rw [aeor]
    filter_upwards [h3, h4] with x hx3 hx4
    simp only [Pi.add_apply]
    rw [hx3, hx4]
  map_smul' c φ := by
    refine Lp.ext ?_
    have h1 : ⇑((cFI (d := d)
        (Ω'' := Ω'') (c • φ).2.1 (c • φ).2.2.1).toLp
          ((c • φ).1)) =ᵐ[(volume : Measure E).restrict Ω''] (c • φ).1 :=
      MemLp.coeFn_toLp _
    have h2 : ⇑(c • (cFI (d := d)
        (Ω'' := Ω'') φ.2.1 φ.2.2.1).toLp φ.1)
        =ᵐ[(volume : Measure E).restrict Ω'']
          c • ⇑((cFI (d := d)
            (Ω'' := Ω'') φ.2.1 φ.2.2.1).toLp φ.1) :=
      Lp.coeFn_smul c _
    have h3 : ⇑((cFI (d := d)
        (Ω'' := Ω'') φ.2.1 φ.2.2.1).toLp φ.1) =ᵐ[
          (volume : Measure E).restrict Ω''] φ.1 :=
      MemLp.coeFn_toLp _
    have aeos : ((c • φ :
        (cdT (d := d) Ω'')).1 : E → ℝ) =
        c • φ.1 := rfl
    refine h1.trans ?_
    rw [aeos]
    have aeot :
        (RingHom.id ℝ) c • (cFI (d := d)
            (Ω'' := Ω'') φ.2.1 φ.2.2.1).toLp φ.1
          = c • (cFI (d := d)
            (Ω'' := Ω'') φ.2.1 φ.2.2.1).toLp φ.1 := rfl
    rw [show ⇑((RingHom.id ℝ) c •
        (cFI (d := d)
          (Ω'' := Ω'') φ.2.1 φ.2.2.1).toLp φ.1) =
        ⇑(c • (cFI (d := d)
          (Ω'' := Ω'') φ.2.1 φ.2.2.1).toLp φ.1) from by
      rw [aeot]]
    filter_upwards [h2, h3] with x hx2 hx3
    rw [hx2, Pi.smul_apply, Pi.smul_apply, hx3]
omit [NeZero d] in
@[simp] lemma sdS
    (Ω'' : Set E) (φ : cdT (d := d) Ω'') :
    cFJ (d := d) Ω'' φ =
      (cFI (d := d)
        (Ω'' := Ω'') φ.2.1 φ.2.2.1).toLp φ.1 := rfl
omit [NeZero d] in
lemma sdT
    {Ω'' : Set E} (cqr : IsOpen Ω'')
    (cqs : Qj (closure Ω'')) :
    DenseRange (cFJ (d := d) Ω'') := by
  classical
  have dwl : Qv Ω'' := cqr.measurableSet
  have : IsFiniteMeasure ((volume : Measure E).restrict Ω'') := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact lt_of_le_of_lt (measure_mono subset_closure)
      cqs.measure_lt_top
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  set ε' : ℝ := ε / 4 with jbj
  have hε' : 0 < ε' := by rw [jbj]; linarith
  obtain ⟨g₀, aeou, kCQ, aeov⟩ :=
    MeasureTheory.MemLp.exist_eLpNorm_sub_le
      (μ := (volume : Measure E).restrict Ω'')
      (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (Lp.memLp f) hε'
  obtain ⟨B, hB⟩ :=
    kCQ.continuous.bounded_above_of_compact_support aeou
  set Bp : ℝ := max B 0 + 1 with sdU
  have nEJ : 0 < Bp := by
    rw [sdU]; have := le_max_right B 0; linarith
  have nEK : 0 ≤ Bp := nEJ.le
  set δ : ℝ := (ε' / Bp) ^ 2 with hδ_def
  have hδ_pos : 0 < δ := by
    rw [hδ_def]
    have : 0 < ε' / Bp := div_pos hε' nEJ
    positivity
  have aeow : 0 < ENNReal.ofReal δ := by
    rwa [ENNReal.ofReal_pos]
  have aeox :
      ∃ K : Set E, Qj K ∧ K ⊆ Ω'' ∧
        ((volume : Measure E).restrict Ω'') (Ω'' \ K) ≤ ENNReal.ofReal δ := by
    have sdV : ((volume : Measure E).restrict Ω'') Ω'' < ⊤ := by
      rw [Measure.restrict_apply dwl, Set.inter_self]
      exact lt_of_le_of_lt (measure_mono subset_closure)
        cqs.measure_lt_top
    have h_inner :=
      MeasurableSet.exists_isCompact_lt_add
        (μ := (volume : Measure E).restrict Ω'')
        dwl sdV.ne aeow.ne'
    obtain ⟨K, dLv, hK_compact, aeoy⟩ := h_inner
    refine ⟨K, hK_compact, dLv, ?_⟩
    have hK_meas : Qv K := hK_compact.isClosed.measurableSet
    have aeoz : Qv (Ω'' \ K) := dwl.diff hK_meas
    have h_disj : Disjoint K (Ω'' \ K) := disjoint_sdiff_self_right
    have h_union : Ω'' = K ∪ (Ω'' \ K) := (Set.union_sdiff_cancel dLv).symm
    have aeoA :
        ((volume : Measure E).restrict Ω'') Ω'' =
          ((volume : Measure E).restrict Ω'') K +
            ((volume : Measure E).restrict Ω'') (Ω'' \ K) := by
      have h := MeasureTheory.measure_union (μ := (volume : Measure E).restrict Ω'')
        h_disj aeoz
      rw [← h_union] at h
      exact h
    have hK_le : ((volume : Measure E).restrict Ω'') K ≠ ⊤ :=
      ne_top_of_le_ne_top sdV.ne (measure_mono dLv)
    have sdW :
        ((volume : Measure E).restrict Ω'') Ω'' <
          ((volume : Measure E).restrict Ω'') K + ENNReal.ofReal δ := aeoy
    rw [aeoA] at sdW
    have h_eq : ((volume : Measure E).restrict Ω'') K +
            ((volume : Measure E).restrict Ω'') (Ω'' \ K) <
          ((volume : Measure E).restrict Ω'') K + ENNReal.ofReal δ :=
      sdW
    exact (ENNReal.add_lt_add_iff_left hK_le).mp h_eq |>.le
  obtain ⟨K, hK_compact, dLv, aeoB⟩ := aeox
  obtain ⟨η, bBH, kBZ, blX, aeoC, aeoD⟩ :=
    goU
      (d := d) (K := K) (Ω' := Ω'') hK_compact cqr dLv
  set g : E → ℝ := fun x => η x * g₀ x with hg_def
  have buL : Qc ℝ (⊤ : ℕ∞) g := bBH.mul kCQ
  have jbk : Qb g := kBZ.mul_right
  have jbl : tsupport g ⊆ Ω'' := by
    refine subset_trans ?_ aeoD
    have aeoE : Function.support g ⊆ Function.support η := by
      intro x hx
      rw [Function.mem_support] at hx ⊢
      intro hηx
      apply hx
      change η x * g₀ x = 0
      rw [hηx]; ring
    exact closure_mono aeoE
  have nEL : ∀ᵐ x ∂((volume : Measure E).restrict Ω''),
      ‖(g : E → ℝ) x - g₀ x‖ ≤ Bp *
        (Ω'' \ K).indicator (fun _ => (1 : ℝ)) x := by
    rw [ae_restrict_iff' dwl]
    refine Filter.Eventually.of_forall ?_
    intro x hx
    by_cases hxK : x ∈ K
    · have hηx : η x = 1 := aeoC x hxK
      have aeoF : g x = g₀ x := by
        change η x * g₀ x = g₀ x; rw [hηx]; ring
      rw [show (g : E → ℝ) x - g₀ x = g₀ x - g₀ x from by
          show g x - g₀ x = g₀ x - g₀ x; rw [aeoF]]
      rw [sub_self, norm_zero]
      have aeoG : x ∉ Ω'' \ K := fun ⟨_, cdc⟩ => cdc hxK
      rw [Set.indicator_of_notMem aeoG]
      simp
    · have cXI : (g : E → ℝ) x - g₀ x = (η x - 1) * g₀ x := by
        change η x * g₀ x - g₀ x = (η x - 1) * g₀ x; ring
      rw [cXI, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have aeoH : |g₀ x| ≤ max B 0 :=
        (le_trans (hB x) (le_max_left _ _))
      have aeoI : η x ∈ Set.Icc (0 : ℝ) 1 := blX ⟨x, rfl⟩
      have jax : |η x - 1| ≤ 1 := by
        rcases aeoI with ⟨h1, h2⟩
        have aeoJ : η x - 1 ≤ 0 := by linarith
        have afH1 : -(1 : ℝ) ≤ η x - 1 := by linarith
        rw [abs_of_nonpos aeoJ]
        linarith
      have aeoK : x ∈ Ω'' \ K := ⟨hx, hxK⟩
      rw [Set.indicator_of_mem aeoK]
      have afH2 : 0 ≤ max B 0 := le_max_right _ _
      have aeoL : 0 ≤ |g₀ x| := abs_nonneg _
      calc |η x - 1| * |g₀ x|
          ≤ 1 * (max B 0) := by
            refine mul_le_mul jax aeoH aeoL (by linarith)
        _ = max B 0 := by ring
        _ ≤ Bp * 1 := by rw [sdU]; linarith
  have aeoM : Qv (Ω'' \ K) :=
    dwl.diff hK_compact.isClosed.measurableSet
  have aeoN :
      eLpNorm ((g : E → ℝ) - g₀) 2 ((volume : Measure E).restrict Ω'') ≤
        ENNReal.ofReal Bp *
          (((volume : Measure E).restrict Ω'') (Ω'' \ K)) ^ ((1 : ℝ) / 2) := by
    have aeoO :
        eLpNorm ((Ω'' \ K).indicator (fun _ : E => Bp)) 2
          ((volume : Measure E).restrict Ω'') =
        ENNReal.ofReal Bp *
          (((volume : Measure E).restrict Ω'') (Ω'' \ K)) ^ ((1 : ℝ) / 2) := by
      have hp_ne_zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num
      have hp_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
      rw [eLpNorm_indicator_const aeoM hp_ne_zero hp_ne_top]
      have aeoP : ((2 : ℝ≥0∞) : ℝ≥0∞).toReal = 2 := by simp
      rw [aeoP]
      rw [Real.enorm_eq_ofReal nEK]
    refine le_trans ?_ (le_of_eq aeoO)
    refine eLpNorm_mono_ae ?_
    refine nEL.mono ?_
    intro x hx
    have aeoQ : ((g : E → ℝ) - g₀) x = g x - g₀ x := rfl
    rw [aeoQ]
    by_cases hxd : x ∈ Ω'' \ K
    · rw [Set.indicator_of_mem hxd] at hx
      rw [Set.indicator_of_mem hxd]
      rw [Real.norm_eq_abs] at *
      rw [show ‖(Bp : ℝ)‖ = |Bp| from rfl, abs_of_nonneg nEK]
      linarith
    · rw [Set.indicator_of_notMem hxd] at hx
      rw [Set.indicator_of_notMem hxd]
      have aeoR : Bp * 0 = (0 : ℝ) := by ring
      rw [aeoR] at hx
      have aeoS : 0 ≤ ‖g x - g₀ x‖ := norm_nonneg _
      have cXF : ‖g x - g₀ x‖ = 0 :=
        le_antisymm hx aeoS
      rw [cXF]
      simp
  refine ⟨cFJ (d := d) Ω''
    ⟨g, buL, jbk, jbl⟩, ?_, ?_⟩
  · exact ⟨⟨g, buL, jbk, jbl⟩, rfl⟩
  · rw [dist_comm, Lp.dist_def]
    have aeoT : ⇑(cFJ (d := d) Ω''
        ⟨g, buL, jbk, jbl⟩) =ᵐ[
          (volume : Measure E).restrict Ω''] g := by
      simp only [sdS]
      exact MemLp.coeFn_toLp _
    have nEM :
        eLpNorm (⇑(cFJ (d := d) Ω''
            ⟨g, buL, jbk, jbl⟩) - ⇑f) 2
          ((volume : Measure E).restrict Ω'') =
        eLpNorm ((g : E → ℝ) - ⇑f) 2 ((volume : Measure E).restrict Ω'') := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [aeoT] with x hx
      change (⇑(cFJ (d := d) Ω''
          ⟨g, buL, jbk, jbl⟩)) x - (⇑f) x =
        g x - (⇑f) x
      rw [hx]
    rw [nEM]
    have aeoU :
        eLpNorm ((g : E → ℝ) - ⇑f) 2 ((volume : Measure E).restrict Ω'') ≤
          eLpNorm ((g : E → ℝ) - g₀) 2 ((volume : Measure E).restrict Ω'') +
            eLpNorm ((g₀ : E → ℝ) - ⇑f) 2 ((volume : Measure E).restrict Ω'') := by
      have h_split : (g : E → ℝ) - ⇑f =
          ((g : E → ℝ) - g₀) + (g₀ - ⇑f) := by
        ext x
        change g x - (⇑f) x = (g x - g₀ x) + (g₀ x - (⇑f) x)
        ring
      rw [h_split]
      have aeoV : AEStronglyMeasurable ((g : E → ℝ) - g₀)
          ((volume : Measure E).restrict Ω'') :=
        (buL.continuous.sub kCQ.continuous).aestronglyMeasurable
      have aeoW : AEStronglyMeasurable ((g₀ : E → ℝ) - ⇑f)
          ((volume : Measure E).restrict Ω'') := by
        refine kCQ.continuous.aestronglyMeasurable.sub ?_
        exact (Lp.aestronglyMeasurable f)
      exact eLpNorm_add_le aeoV aeoW (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have scV :
        (((volume : Measure E).restrict Ω'') (Ω'' \ K)) ^ ((1 : ℝ) / 2) ≤
          (ENNReal.ofReal δ) ^ ((1 : ℝ) / 2) := by
      refine ENNReal.rpow_le_rpow aeoB (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have aeoX :
        eLpNorm ((g : E → ℝ) - g₀) 2 ((volume : Measure E).restrict Ω'') ≤
          ENNReal.ofReal ε' := by
      refine le_trans aeoN ?_
      calc ENNReal.ofReal Bp *
            (((volume : Measure E).restrict Ω'') (Ω'' \ K)) ^ ((1 : ℝ) / 2) ≤
          ENNReal.ofReal Bp *
            (ENNReal.ofReal δ) ^ ((1 : ℝ) / 2) := by gcongr
        _ = ENNReal.ofReal (Bp * δ ^ ((1 : ℝ) / 2)) := by
              rw [show (ENNReal.ofReal δ) ^ ((1 : ℝ) / 2) =
                  ENNReal.ofReal (δ ^ ((1 : ℝ) / 2)) from
                ENNReal.ofReal_rpow_of_pos hδ_pos]
              rw [← ENNReal.ofReal_mul nEK]
        _ ≤ ENNReal.ofReal ε' := by
              refine ENNReal.ofReal_le_ofReal ?_
              have aeoY : δ ^ ((1 : ℝ) / 2) = ε' / Bp := by
                rw [hδ_def]
                rw [show ((ε' / Bp) ^ 2 : ℝ) = (ε' / Bp) ^ (2 : ℕ) from rfl]
                rw [← Real.rpow_natCast (ε' / Bp) 2]
                have h_pos : 0 < ε' / Bp := div_pos hε' nEJ
                rw [← Real.rpow_mul h_pos.le]
                rw [show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) = 1 from by norm_num]
                rw [Real.rpow_one]
              rw [aeoY]
              rw [show Bp * (ε' / Bp) = ε' from by
                  field_simp]
    have aeoZ :
        eLpNorm ((g₀ : E → ℝ) - ⇑f) 2 ((volume : Measure E).restrict Ω'') ≤
          ENNReal.ofReal ε' := by
      have aJ9 : eLpNorm ((fun x => g₀ x - (⇑f) x)) 2
          ((volume : Measure E).restrict Ω'') =
        eLpNorm ((fun x => (⇑f) x - g₀ x)) 2
          ((volume : Measure E).restrict Ω'') := by
        rw [show (fun x => g₀ x - (⇑f) x) = -(fun x => (⇑f) x - g₀ x) from by
          ext x; simp]
        exact eLpNorm_neg _ _ _
      have aeo0 : ((g₀ : E → ℝ) - ⇑f) = fun x => g₀ x - (⇑f) x := rfl
      rw [aeo0, aJ9]
      have h_eq : (fun x => (⇑f) x - g₀ x) = (⇑f - g₀ : E → ℝ) := rfl
      rw [h_eq]
      exact aeov
    have nDq :
        eLpNorm ((g : E → ℝ) - ⇑f) 2 ((volume : Measure E).restrict Ω'') ≤
          ENNReal.ofReal ε' + ENNReal.ofReal ε' := by
      refine le_trans aeoU ?_
      exact add_le_add aeoX aeoZ
    have sdX :
        eLpNorm ((g : E → ℝ) - ⇑f) 2 ((volume : Measure E).restrict Ω'') ≤
          ENNReal.ofReal (ε / 2) := by
      refine le_trans nDq ?_
      rw [← ENNReal.ofReal_add hε'.le hε'.le]
      have : ε' + ε' = ε / 2 := by rw [jbj]; ring
      rw [this]
    have afH3 :
        eLpNorm ((g : E → ℝ) - ⇑f) 2 ((volume : Measure E).restrict Ω'') < ⊤ :=
      lt_of_le_of_lt sdX ENNReal.ofReal_lt_top
    have sdY : (eLpNorm ((g : E → ℝ) - ⇑f) 2
          ((volume : Measure E).restrict Ω'')).toReal ≤ ε / 2 := by
      have := ENNReal.toReal_mono (a := eLpNorm
          ((g : E → ℝ) - ⇑f) 2 ((volume : Measure E).restrict Ω''))
        (b := ENNReal.ofReal (ε / 2))
        (ENNReal.ofReal_ne_top : ENNReal.ofReal (ε / 2) ≠ ⊤) sdX
      have hε2 : 0 ≤ ε / 2 := by linarith
      rw [ENNReal.toReal_ofReal hε2] at this
      exact this
    linarith
end Poincare.Analysis.Sobolev
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace
namespace Poincare.Analysis.Sobolev.Weak
def bEH {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : Qa ℝ (Fin d)) : Qa ℝ (Fin d) :=
  WithLp.toLp 2 (A.mulVec v.ofLp)
@[simp] theorem i9Y {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : Qa ℝ (Fin d)) : (bEH A v).ofLp = A.mulVec v.ofLp := rfl
end Poincare.Analysis.Sobolev.Weak
namespace Poincare.Analysis.Sobolev.aOi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
structure apg
    (d : ℕ) [NeZero d] (Ω : Set (Qa ℝ (Fin d))) where
  a : Qa ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ
  c : Qa ℝ (Fin d) → ℝ
  symm : ∀ x i j, a x i j = a x j i
  bxB : ∀ i j, Qc ℝ (⊤ : ℕ∞) (fun x : Qa ℝ (Fin d) => a x i j)
  d3A : Qc ℝ (⊤ : ℕ∞) c
  lam : ℝ
  jht : ℝ
  cOD : 0 < lam
  kLh : lam ≤ jht
  coercive : ∀ x ∈ Ω, ∀ ξ : Qa ℝ (Fin d),
    lam * ‖ξ‖ ^ 2 ≤ ⟪ξ, Poincare.Analysis.Sobolev.Weak.bEH (a x) ξ⟫_ℝ
namespace apg
theorem i94 {Ω : Set E} (B : apg d Ω) (i j : Fin d) :
    Qc ℝ (⊤ : ℕ∞) (fun x : E => B.a x i j) :=
  B.bxB i j
theorem cYn {Ω : Set E} (B : apg d Ω) (i j : Fin d) :
    Qe (fun x : E => B.a x i j) :=
  (B.bxB i j).continuous
theorem saC {Ω : Set E} (B : apg d Ω) :
    Qe B.c :=
  B.d3A.continuous
theorem kBO {Ω : Set E} (B : apg d Ω) :
    0 ≤ B.lam := B.cOD.le
omit [NeZero d] in
theorem bzR
    {K Ω' : Set E} (hK : Qj K) (hΩ' : IsOpen Ω') (i95 : K ⊆ Ω') :
    ∃ η : E → ℝ,
      Qc ℝ (⊤ : ℕ∞) η ∧
      Qb η ∧
      Set.range η ⊆ Set.Icc (0 : ℝ) 1 ∧
      (∀ x ∈ K, η x = 1) ∧
      tsupport η ⊆ Ω' := by
  obtain ⟨δ, hδ_pos, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ' i95
  rcases exists_contMDiff_support_eq_eq_one_iff
      (I := modelWithCornersSelf ℝ E) (s := Metric.thickening δ K) (t := K)
      isOpen_thickening hK.isClosed (self_subset_thickening hδ_pos K) with
    ⟨η, bBH, blX, dLi, e7o⟩
  refine ⟨η, contMDiff_iff_contDiff.mp bBH, ?_, blX, ?_, ?_⟩
  · apply HasCompactSupport.intro' (K := Metric.cthickening δ K)
    · exact hK.cthickening (r := δ)
    · simpa using (isClosed_cthickening : IsClosed (Metric.cthickening δ K))
    · intro x hx
      have hxt : x ∉ tsupport η := by
        intro hxt
        have eF9 : x ∈ closure (Metric.thickening δ K) := by
          rw [tsupport, dLi] at hxt
          exact hxt
        exact hx ((Metric.closure_thickening_subset_cthickening δ K) eF9)
      exact image_eq_zero_of_notMem_tsupport hxt
  · intro x hx
    exact (e7o x).1 hx
  · rw [tsupport, dLi]
    exact (Metric.closure_thickening_subset_cthickening δ K).trans hδΩ
omit [NeZero d] in
theorem jhJ
    {K Ω' : Set E} (hK : Qj K) (hΩ' : IsOpen Ω') (i95 : K ⊆ Ω') :
    ∃ η : E → ℝ,
      Qc ℝ (⊤ : ℕ∞) η ∧
      Qb η ∧
      Set.range η ⊆ Set.Icc (0 : ℝ) 1 ∧
      (∀ x ∈ K, η x = 1) ∧
      tsupport η ⊆ Ω' ∧
      ∃ N : ℝ, 0 ≤ N ∧ ∀ x : E, ‖fderiv ℝ η x‖ ≤ N := by
  obtain ⟨η, saD, aLB, blX, gir, ad62⟩ :=
    bzR hK hΩ' i95
  refine ⟨η, saD, aLB, blX, gir, ad62, ?_⟩
  have nAR : Qe (fderiv ℝ η) :=
    saD.continuous_fderiv (by simp)
  have i96 : Qe (fun x : E => ‖fderiv ℝ η x‖) := nAR.norm
  have ad63 : Qb (fderiv ℝ η) := aLB.fderiv ℝ
  have ad64 : Qb (fun x : E => ‖fderiv ℝ η x‖) := by
    apply ad63.comp_left
    simp
  obtain ⟨N₀, hN₀⟩ := i96.bddAbove_range_of_hasCompactSupport ad64
  refine ⟨max N₀ 0, le_max_right _ _, fun x => ?_⟩
  have h_le : ‖fderiv ℝ η x‖ ≤ N₀ := hN₀ ⟨x, rfl⟩
  exact h_le.trans (le_max_left _ _)
theorem gio {Ω : Set E} (B : apg d Ω)
    {K : Set E} (hK : Qj K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i j : Fin d, ∀ x ∈ K, |B.a x i j| ≤ M := by
  classical
  have di4 : ∀ ij : Fin d × Fin d, ∃ Mij : ℝ, 0 ≤ Mij ∧
      ∀ x ∈ K, |B.a x ij.1 ij.2| ≤ Mij := by
    intro ij
    rcases hK.bddAbove_image (B.cYn ij.1 ij.2 |>.abs.continuousOn) with ⟨Mij, nAS⟩
    refine ⟨max Mij 0, le_max_right _ _, fun x hx => ?_⟩
    have h := nAS (mem_image_of_mem _ hx)
    exact h.trans (le_max_left _ _)
  let elx : Fin d × Fin d → ℝ := fun ij => Classical.choose (di4 ij)
  have i97 : ∀ ij, 0 ≤ elx ij := fun ij => (Classical.choose_spec (di4 ij)).1
  have nAT : ∀ ij : Fin d × Fin d, ∀ x ∈ K,
      |B.a x ij.1 ij.2| ≤ elx ij := fun ij => (Classical.choose_spec (di4 ij)).2
  let M : ℝ := ∑ ij : Fin d × Fin d, elx ij
  have aRD : 0 ≤ M := Finset.sum_nonneg (fun ij _ => i97 ij)
  refine ⟨M, aRD, fun i j x hx => ?_⟩
  have af9 : elx (i, j) ≤ M := by
    refine Finset.single_le_sum (f := elx) (s := Finset.univ) ?_ (Finset.mem_univ (i, j))
    intro ij _
    exact i97 ij
  exact (nAT (i, j) x hx).trans af9
theorem fAS {Ω : Set E} (B : apg d Ω)
    {K : Set E} (hK : Qj K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, |B.c x| ≤ M := by
  rcases hK.bddAbove_image (B.saC.abs.continuousOn) with ⟨M, hM⟩
  refine ⟨max M 0, le_max_right _ _, fun x hx => ?_⟩
  have h := hM (mem_image_of_mem _ hx)
  exact h.trans (le_max_left _ _)
theorem dLh {Ω : Set E} (B : apg d Ω)
    (k : Fin d) {K : Set E} (hK : Qj K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i j : Fin d, ∀ x ∈ K,
      |(fderiv ℝ (fun x : E => B.a x i j) x) (EuclideanSpace.single k 1)| ≤ M := by
  classical
  have di4 : ∀ ij : Fin d × Fin d, ∃ Mij : ℝ, 0 ≤ Mij ∧
      ∀ x ∈ K, |(fderiv ℝ (fun y : E => B.a y ij.1 ij.2) x)
        (EuclideanSpace.single k 1)| ≤ Mij := by
    intro ij
    have hcont : Qe
        (fun x : E => (fderiv ℝ (fun y : E => B.a y ij.1 ij.2) x)
          (EuclideanSpace.single k 1)) :=
      ((B.i94 ij.1 ij.2).continuous_fderiv (by simp)).clm_apply continuous_const
    rcases hK.bddAbove_image hcont.abs.continuousOn with ⟨Mij, nAS⟩
    refine ⟨max Mij 0, le_max_right _ _, fun x hx => ?_⟩
    have h := nAS (mem_image_of_mem _ hx)
    exact h.trans (le_max_left _ _)
  let elx : Fin d × Fin d → ℝ := fun ij => Classical.choose (di4 ij)
  have i97 : ∀ ij, 0 ≤ elx ij := fun ij => (Classical.choose_spec (di4 ij)).1
  have nAT : ∀ ij : Fin d × Fin d, ∀ x ∈ K,
      |(fderiv ℝ (fun y : E => B.a y ij.1 ij.2) x) (EuclideanSpace.single k 1)| ≤
        elx ij :=
    fun ij => (Classical.choose_spec (di4 ij)).2
  let M : ℝ := ∑ ij : Fin d × Fin d, elx ij
  have aRD : 0 ≤ M := Finset.sum_nonneg (fun ij _ => i97 ij)
  refine ⟨M, aRD, fun i j x hx => ?_⟩
  have af9 : elx (i, j) ≤ M := by
    refine Finset.single_le_sum (f := elx) (s := Finset.univ) ?_ (Finset.mem_univ (i, j))
    intro ij _
    exact i97 ij
  exact (nAT (i, j) x hx).trans af9
def aT5 {Ω : Set E} (B : apg d Ω)
    (u v : E → ℝ) (x : E) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d,
    B.a x i j *
      ((fderiv ℝ u x) (EuclideanSpace.single i 1)) *
      ((fderiv ℝ v x) (EuclideanSpace.single j 1))
theorem ad65 {Ω : Set E} (B : apg d Ω)
    (u v : E → ℝ) (x : E) :
    B.aT5 u v x = B.aT5 v u x := by
  classical
  unfold aT5
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [B.symm x j i]
  ring
theorem fAU {Ω : Set E}
    (B : apg d Ω) {u v : E → ℝ}
    (hu : Qc ℝ 1 u) (hv : Qc ℝ 1 v) :
    Qe (B.aT5 u v) := by
  classical
  unfold aT5
  refine continuous_finsetSum _ ?_
  intro i _
  refine continuous_finsetSum _ ?_
  intro j _
  refine ((B.cYn i j).mul ?_).mul ?_
  · exact (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  · exact (hv.continuous_fderiv (by simp)).clm_apply continuous_const
def fAV (u : E → ℝ) (x : E) : E :=
  WithLp.toLp 2 (fun i : Fin d => (fderiv ℝ u x) (EuclideanSpace.single i 1))
theorem ad66 {Ω : Set E}
    (B : apg d Ω) (u : E → ℝ) (x : E) :
    B.aT5 u u x =
      ⟪fAV u x, Poincare.Analysis.Sobolev.Weak.bEH (B.a x) (fAV u x)⟫_ℝ := by
  classical
  set ξ : E := fAV u x with hξ
  set V : Fin d → ℝ := fun i => (fderiv ℝ u x) (EuclideanSpace.single i 1) with hV
  have h_inner :
      ⟪ξ, Poincare.Analysis.Sobolev.Weak.bEH (B.a x) ξ⟫_ℝ =
        (fun j => (B.a x).mulVec V j) ⬝ᵥ V := by
    have saE : ξ.ofLp = V := by simp [hξ, hV, fAV]
    have ad67 : (Poincare.Analysis.Sobolev.Weak.bEH (B.a x) ξ).ofLp = (B.a x).mulVec V := by
      rw [Poincare.Analysis.Sobolev.Weak.i9Y, saE]
    change (Poincare.Analysis.Sobolev.Weak.bEH (B.a x) ξ).ofLp ⬝ᵥ star ξ.ofLp =
      (fun j => (B.a x).mulVec V j) ⬝ᵥ V
    rw [ad67, saE]
    change (B.a x).mulVec V ⬝ᵥ (star V) = (B.a x).mulVec V ⬝ᵥ V
    rfl
  rw [h_inner]
  unfold aT5
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  change ∑ i, B.a x i j * V i * V j = (B.a x).mulVec V j * V j
  rw [show ((B.a x).mulVec V) j = ∑ i, B.a x j i * V i from rfl]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [B.symm x i j]
theorem kBP {Ω : Set E}
    (B : apg d Ω) (u : E → ℝ)
    {x : E} (hx : x ∈ Ω) :
    B.lam * ‖fAV u x‖ ^ 2 ≤
      B.aT5 u u x := by
  rw [ad66]
  exact B.coercive x hx (fAV u x)
omit [NeZero d] in
theorem saF (u : E → ℝ) (x : E) :
    ‖fAV u x‖ ^ 2 =
      ∑ i : Fin d, ((fderiv ℝ u x) (EuclideanSpace.single i 1)) ^ 2 := by
  unfold fAV
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl ?_
  intro i _
  change ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs]
end apg
end Poincare.Analysis.Sobolev.aOi
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open Poincare.Analysis.Sobolev
open scoped ENNReal NNReal Convolution Pointwise BigOperators
namespace Poincare.Analysis.Sobolev.gnx
variable {d : ℕ} [NeZero d]
local notation "EuclN" => EuclideanSpace ℝ (Fin d)
noncomputable def bpM
    (k : Fin d) (h : ℝ) (η u : EuclN → ℝ) : EuclN → ℝ :=
  translate k (-h) (fun x => (η x)^2 * oI k h u x)
omit [NeZero d] in
@[simp] lemma afGD
    (k : Fin d) (h : ℝ) (η u : EuclN → ℝ) (x : EuclN) :
    bpM k h η u x =
      (η (x + (-h) • EuclideanSpace.single k 1))^2 *
        oI k h u (x + (-h) • EuclideanSpace.single k 1) := rfl
omit [NeZero d] in
private lemma ad90 (k : Fin d) (h : ℝ) {φ : EuclN → ℝ}
    (hφ : Qc ℝ (⊤ : ℕ∞) φ) : Qc ℝ (⊤ : ℕ∞) (translate k h φ) := by
  unfold translate
  have ad91 : Qc ℝ (⊤ : ℕ∞)
      (fun y : EuclN => y + h • EuclideanSpace.single k 1) :=
    contDiff_id.add contDiff_const
  exact hφ.comp ad91
omit [NeZero d] in
private lemma ad92 (k : Fin d) (h : ℝ) {φ : EuclN → ℝ}
    (aBu : Qb φ) :
    Qb (translate k h φ) := by
  let sa7 : EuclN ≃ₜ EuclN :=
    Homeomorph.addRight (h • EuclideanSpace.single k 1)
  have h_eq : (translate k h φ) = φ ∘ sa7 := by
    funext x; rfl
  rw [h_eq]
  exact aBu.comp_homeomorph sa7
omit [NeZero d] in
private lemma ad93 (k j : Fin d) (h : ℝ) {φ : EuclN → ℝ}
    (hφ : Qc ℝ (⊤ : ℕ∞) φ) (x : EuclN) :
    (fderiv ℝ (translate k h φ) x) (EuclideanSpace.single j 1) =
      (fderiv ℝ φ (x + h • EuclideanSpace.single k 1))
        (EuclideanSpace.single j 1) := by
  have c6B : Differentiable ℝ φ := hφ.differentiable (by simp)
  have nBB : Qx φ
      (fderiv ℝ φ (x + h • EuclideanSpace.single k 1))
      (x + h • EuclideanSpace.single k 1) :=
    (c6B (x + h • EuclideanSpace.single k 1)).hasFDerivAt
  have ad94 : Qx
      (fun z : EuclN => z + h • EuclideanSpace.single k 1)
      (ContinuousLinearMap.id ℝ EuclN) x :=
    (hasFDerivAt_id x).add_const _
  have ad95 : Qx
      (fun z : EuclN => φ (z + h • EuclideanSpace.single k 1))
      (fderiv ℝ φ (x + h • EuclideanSpace.single k 1)) x := by
    have hcomp := nBB.comp x ad94
    have heq :
        ((fderiv ℝ φ (x + h • EuclideanSpace.single k 1)).comp
            (ContinuousLinearMap.id ℝ EuclN)) =
          fderiv ℝ φ (x + h • EuclideanSpace.single k 1) := by
      ext z; rfl
    rw [heq] at hcomp
    exact hcomp
  have nBC : Qx (translate k h φ)
      (fderiv ℝ φ (x + h • EuclideanSpace.single k 1)) x := ad95
  rw [nBC.fderiv]
omit [NeZero d] in
private lemma kBU (φ : EuclN → ℝ) :
    tsupport φ ⊆ (Set.univ : Set EuclN) := fun _ _ => trivial
omit [NeZero d] in
theorem ozR
    (k j : Fin d) (h : ℝ) {f g : EuclN → ℝ}
    (hwp : Poincare.Analysis.Sobolev.Weak.aaK (d := d) j g f Set.univ) :
    Poincare.Analysis.Sobolev.Weak.aaK (d := d) j
      (translate k (-h) g) (translate k (-h) f) Set.univ := by
  intro φ aBv aBu _hφ_sub
  set ψ : EuclN → ℝ := translate k h φ with ad96
  have bsg : Qc ℝ (⊤ : ℕ∞) ψ :=
    ad90 (d := d) k h aBv
  have ad97 : Qb ψ :=
    ad92 (d := d) k h aBu
  have kBV :=
    hwp ψ bsg ad97 (kBU ψ)
  rw [setIntegral_univ, setIntegral_univ] at kBV
  rw [setIntegral_univ, setIntegral_univ]
  have ad98 :
      ∫ x, f x * (fderiv ℝ ψ x) (EuclideanSpace.single j 1)
          ∂(volume : Measure EuclN) =
        ∫ z, translate k (-h) f z *
          (fderiv ℝ φ z) (EuclideanSpace.single j 1)
          ∂(volume : Measure EuclN) := by
    have h_int_eq :=
      integral_add_right_eq_self (μ := (volume : Measure EuclN))
        (f := fun x : EuclN =>
          f x * (fderiv ℝ ψ x) (EuclideanSpace.single j 1))
        ((-h) • EuclideanSpace.single k 1)
    rw [← h_int_eq]
    refine integral_congr_ae ?_
    filter_upwards with z
    have ad99 : translate k (-h) f z =
        f (z + (-h) • EuclideanSpace.single k 1) := rfl
    rw [ad99]
    have aeaa : ψ = translate k h φ := rfl
    rw [aeaa]
    have h_apply :
        (fderiv ℝ (translate k h φ) (z + (-h) • EuclideanSpace.single k 1))
            (EuclideanSpace.single j 1) =
          (fderiv ℝ φ
            ((z + (-h) • EuclideanSpace.single k 1) +
              h • EuclideanSpace.single k 1))
            (EuclideanSpace.single j 1) :=
      ad93 (d := d) k j h aBv
        (z + (-h) • EuclideanSpace.single k 1)
    rw [h_apply]
    have aeab :
        (z + (-h) • EuclideanSpace.single k 1) +
            h • EuclideanSpace.single k 1 = z := by
      rw [add_assoc, ← add_smul]
      simp
    rw [aeab]
  have aeac :
      ∫ x, g x * ψ x ∂(volume : Measure EuclN) =
        ∫ z, translate k (-h) g z * φ z ∂(volume : Measure EuclN) := by
    have h_int_eq :=
      integral_add_right_eq_self (μ := (volume : Measure EuclN))
        (f := fun x : EuclN => g x * ψ x)
        ((-h) • EuclideanSpace.single k 1)
    rw [← h_int_eq]
    refine integral_congr_ae ?_
    filter_upwards with z
    have aead : translate k (-h) g z =
        g (z + (-h) • EuclideanSpace.single k 1) := rfl
    rw [aead]
    have aeae : ψ (z + (-h) • EuclideanSpace.single k 1) = φ z := by
      change φ ((z + (-h) • EuclideanSpace.single k 1) +
            h • EuclideanSpace.single k 1) = φ z
      have : (z + (-h) • EuclideanSpace.single k 1) +
            h • EuclideanSpace.single k 1 = z := by
        rw [add_assoc, ← add_smul]
        simp
      rw [this]
    rw [aeae]
  rw [ad98] at kBV
  rw [aeac] at kBV
  exact kBV
omit [NeZero d] in
theorem aeaf
    (j : Fin d) {f₁ f₂ g₁ g₂ : EuclN → ℝ}
    (aeag :
      LocallyIntegrable f₁ ((volume : Measure EuclN).restrict Set.univ))
    (aeah :
      LocallyIntegrable f₂ ((volume : Measure EuclN).restrict Set.univ))
    (aeai :
      LocallyIntegrable g₁ ((volume : Measure EuclN).restrict Set.univ))
    (aeaj :
      LocallyIntegrable g₂ ((volume : Measure EuclN).restrict Set.univ))
    (h1 : Poincare.Analysis.Sobolev.Weak.aaK (d := d) j g₁ f₁ Set.univ)
    (h2 : Poincare.Analysis.Sobolev.Weak.aaK (d := d) j g₂ f₂ Set.univ) :
    Poincare.Analysis.Sobolev.Weak.aaK (d := d) j
      (g₁ + g₂) (f₁ + f₂) Set.univ := by
  intro φ aBv aBu _hφ_sub
  have afGE :
      LocallyIntegrable
        (fun x => (fderiv ℝ φ x) (EuclideanSpace.single j 1))
        ((volume : Measure EuclN).restrict Set.univ) := by
    have h_cont : Qe (fun x : EuclN =>
        (fderiv ℝ φ x) (EuclideanSpace.single j 1)) :=
      (aBv.continuous_fderiv (by simp)).clm_apply continuous_const
    rw [Measure.restrict_univ]
    exact h_cont.locallyIntegrable
  have afGF :
      LocallyIntegrable φ ((volume : Measure EuclN).restrict Set.univ) := by
    rw [Measure.restrict_univ]
    exact aBv.continuous.locallyIntegrable
  have heq1 := h1 φ aBv aBu (kBU φ)
  have heq2 := h2 φ aBv aBu (kBU φ)
  rw [setIntegral_univ, setIntegral_univ] at heq1 heq2
  rw [setIntegral_univ, setIntegral_univ]
  have aeak : Integrable
      (fun x => f₁ x * (fderiv ℝ φ x) (EuclideanSpace.single j 1))
      (volume : Measure EuclN) := by
    have h := (aeag.integrable_smul_right_of_hasCompactSupport
      (hg := (aBv.continuous_fderiv (by simp)).clm_apply
        continuous_const)
      (h'g := aBu.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)))
    simpa [Measure.restrict_univ, smul_eq_mul] using h
  have aeal : Integrable
      (fun x => f₂ x * (fderiv ℝ φ x) (EuclideanSpace.single j 1))
      (volume : Measure EuclN) := by
    have h := (aeah.integrable_smul_right_of_hasCompactSupport
      (hg := (aBv.continuous_fderiv (by simp)).clm_apply
        continuous_const)
      (h'g := aBu.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)))
    simpa [Measure.restrict_univ, smul_eq_mul] using h
  have aeam : Integrable
      (fun x => g₁ x * φ x) (volume : Measure EuclN) := by
    have h := aeai.integrable_smul_right_of_hasCompactSupport
      (hg := aBv.continuous) (h'g := aBu)
    simpa [Measure.restrict_univ, smul_eq_mul] using h
  have aean : Integrable
      (fun x => g₂ x * φ x) (volume : Measure EuclN) := by
    have h := aeaj.integrable_smul_right_of_hasCompactSupport
      (hg := aBv.continuous) (h'g := aBu)
    simpa [Measure.restrict_univ, smul_eq_mul] using h
  have aeao :
      ∫ x, (f₁ + f₂) x * (fderiv ℝ φ x) (EuclideanSpace.single j 1) =
        (∫ x, f₁ x * (fderiv ℝ φ x) (EuclideanSpace.single j 1)) +
          ∫ x, f₂ x * (fderiv ℝ φ x) (EuclideanSpace.single j 1) := by
    have h_eq : (fun x => (f₁ + f₂) x *
        (fderiv ℝ φ x) (EuclideanSpace.single j 1)) =
      fun x => f₁ x * (fderiv ℝ φ x) (EuclideanSpace.single j 1) +
        f₂ x * (fderiv ℝ φ x) (EuclideanSpace.single j 1) := by
      ext x
      change (f₁ x + f₂ x) *
          (fderiv ℝ φ x) (EuclideanSpace.single j 1) =
        f₁ x * (fderiv ℝ φ x) (EuclideanSpace.single j 1) +
          f₂ x * (fderiv ℝ φ x) (EuclideanSpace.single j 1)
      ring
    rw [h_eq, integral_add aeak aeal]
  rw [aeao]
  have aeap :
      ∫ x, (g₁ + g₂) x * φ x =
        (∫ x, g₁ x * φ x) + ∫ x, g₂ x * φ x := by
    have h_eq : (fun x => (g₁ + g₂) x * φ x) =
      fun x => g₁ x * φ x + g₂ x * φ x := by
      ext x
      change (g₁ x + g₂ x) * φ x = g₁ x * φ x + g₂ x * φ x
      ring
    rw [h_eq, integral_add aeam aean]
  rw [aeap, neg_add]
  linarith
omit [NeZero d] in
theorem sa8
    (j : Fin d) (c : ℝ) {f g : EuclN → ℝ}
    (kBW :
      LocallyIntegrable f ((volume : Measure EuclN).restrict Set.univ))
    (aeaq :
      LocallyIntegrable g ((volume : Measure EuclN).restrict Set.univ))
    (h1 : Poincare.Analysis.Sobolev.Weak.aaK (d := d) j g f Set.univ) :
    Poincare.Analysis.Sobolev.Weak.aaK (d := d) j
      (fun x => c * g x) (fun x => c * f x) Set.univ := by
  intro φ aBv aBu _hφ_sub
  have heq := h1 φ aBv aBu (kBU φ)
  rw [setIntegral_univ, setIntegral_univ] at heq
  rw [setIntegral_univ, setIntegral_univ]
  have aear : Integrable
      (fun x => f x * (fderiv ℝ φ x) (EuclideanSpace.single j 1))
      (volume : Measure EuclN) := by
    have h := (kBW.integrable_smul_right_of_hasCompactSupport
      (hg := (aBv.continuous_fderiv (by simp)).clm_apply
        continuous_const)
      (h'g := aBu.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)))
    simpa [Measure.restrict_univ, smul_eq_mul] using h
  have aeas : Integrable
      (fun x => g x * φ x) (volume : Measure EuclN) := by
    have h := aeaq.integrable_smul_right_of_hasCompactSupport
      (hg := aBv.continuous) (h'g := aBu)
    simpa [Measure.restrict_univ, smul_eq_mul] using h
  let _ := aear
  let _ := aeas
  have aeat :
      ∫ x, (c * f x) * (fderiv ℝ φ x) (EuclideanSpace.single j 1) =
        c * ∫ x, f x * (fderiv ℝ φ x) (EuclideanSpace.single j 1) := by
    have h_eq : (fun x => (c * f x) *
        (fderiv ℝ φ x) (EuclideanSpace.single j 1)) =
      fun x => c * (f x * (fderiv ℝ φ x) (EuclideanSpace.single j 1)) := by
      ext x; ring
    rw [h_eq, integral_const_mul]
  rw [aeat]
  have aeau :
      ∫ x, (c * g x) * φ x = c * ∫ x, g x * φ x := by
    have h_eq : (fun x => (c * g x) * φ x) =
      fun x => c * (g x * φ x) := by ext x; ring
    rw [h_eq, integral_const_mul]
  rw [aeau]
  have : c * (∫ x, f x * (fderiv ℝ φ x) (EuclideanSpace.single j 1)) =
      c * (-(∫ x, g x * φ x)) := by rw [heq]
  rw [this, mul_neg]
omit [NeZero d] in
private lemma kBX
    (k : Fin d) (h : ℝ) {u : EuclN → ℝ}
    (c6C :
      LocallyIntegrable u ((volume : Measure EuclN).restrict Set.univ)) :
    LocallyIntegrable (translate k h u)
      ((volume : Measure EuclN).restrict Set.univ) := by
  rw [Measure.restrict_univ] at c6C ⊢
  have hMP : MeasurePreserving
      (fun x : EuclN => x + h • EuclideanSpace.single k 1) volume volume :=
    measurePreserving_add_right volume _
  let τ : EuclN ≃ₜ EuclN :=
    Homeomorph.addRight (h • EuclideanSpace.single k 1)
  have sa9 : ⇑τ = fun x : EuclN => x + h • EuclideanSpace.single k 1 := rfl
  have nBD : MeasurableEmbedding τ := τ.measurableEmbedding
  have nBE : MeasurePreserving τ volume volume := by
    rw [show (τ : EuclN → EuclN) = fun x => x + h • EuclideanSpace.single k 1
      from rfl]
    exact hMP
  intro x
  obtain ⟨V, nBF, hf_int⟩ := c6C (τ x)
  refine ⟨τ ⁻¹' V, ?_, ?_⟩
  · exact τ.continuous.continuousAt.preimage_mem_nhds nBF
  · have h_eq : translate k h u = u ∘ (τ : EuclN → EuclN) := rfl
    rw [h_eq]
    exact (nBE.integrableOn_comp_preimage nBD (f := u) (s := V)).mpr hf_int
omit [NeZero d] in
theorem jiG
    (k j : Fin d) (h : ℝ) {u g_j : EuclN → ℝ}
    (c6C :
      LocallyIntegrable u ((volume : Measure EuclN).restrict Set.univ))
    (eGd :
      LocallyIntegrable g_j ((volume : Measure EuclN).restrict Set.univ))
    (hwp : Poincare.Analysis.Sobolev.Weak.aaK (d := d) j g_j u Set.univ) :
    Poincare.Analysis.Sobolev.Weak.aaK (d := d) j
      (oI k h g_j) (oI k h u) Set.univ := by
  by_cases hh : h = 0
  · subst hh
    simp only [dkv]
    intro φ _ _ _
    rw [setIntegral_univ, setIntegral_univ]
    simp
  · have aeav : oI k h u =
        fun x => h⁻¹ * (translate k h u x) + (-h⁻¹) * u x := by
      funext x
      rw [a3Y (d := d) k hh u x]
      have nBG : translate k h u x =
          u (x + h • EuclideanSpace.single k 1) := rfl
      rw [nBG]
      field_simp
      ring
    have aeaw : oI k h g_j =
        fun x => h⁻¹ * (translate k h g_j x) + (-h⁻¹) * g_j x := by
      funext x
      rw [a3Y (d := d) k hh g_j x]
      have nBG : translate k h g_j x =
          g_j (x + h • EuclideanSpace.single k 1) := rfl
      rw [nBG]
      field_simp
      ring
    rw [aeav, aeaw]
    have giJ :
        Poincare.Analysis.Sobolev.Weak.aaK (d := d) j
          (translate k h g_j) (translate k h u) Set.univ := by
      have sba : -(-h) = h := neg_neg h
      have aeax : translate k h u = translate k (-(-h)) u := by rw [sba]
      have h_eq_g : translate k h g_j = translate k (-(-h)) g_j := by rw [sba]
      rw [aeax, h_eq_g]
      exact ozR (d := d) k j (-h) hwp
    have sbb :
        LocallyIntegrable (translate k h u)
          ((volume : Measure EuclN).restrict Set.univ) :=
      kBX (d := d) k h c6C
    have sbc :
        LocallyIntegrable (translate k h g_j)
          ((volume : Measure EuclN).restrict Set.univ) :=
      kBX (d := d) k h eGd
    have aeay :
        Poincare.Analysis.Sobolev.Weak.aaK (d := d) j
          (fun x => h⁻¹ * translate k h g_j x)
          (fun x => h⁻¹ * translate k h u x) Set.univ :=
      sa8 (d := d) j h⁻¹
        sbb sbc giJ
    have aeaz :
        Poincare.Analysis.Sobolev.Weak.aaK (d := d) j
          (fun x => (-h⁻¹) * g_j x)
          (fun x => (-h⁻¹) * u x) Set.univ :=
      sa8 (d := d) j (-h⁻¹)
        c6C eGd hwp
    have aeaA :
        LocallyIntegrable (fun x : EuclN => h⁻¹ * translate k h u x)
          ((volume : Measure EuclN).restrict Set.univ) := by
      have h_eq : (fun x : EuclN => h⁻¹ * translate k h u x) =
          h⁻¹ • translate k h u := by
        funext x; rw [Pi.smul_apply, smul_eq_mul]
      rw [h_eq]
      exact sbb.smul h⁻¹
    have aeaB :
        LocallyIntegrable (fun x : EuclN => h⁻¹ * translate k h g_j x)
          ((volume : Measure EuclN).restrict Set.univ) := by
      have h_eq : (fun x : EuclN => h⁻¹ * translate k h g_j x) =
          h⁻¹ • translate k h g_j := by
        funext x; rw [Pi.smul_apply, smul_eq_mul]
      rw [h_eq]
      exact sbc.smul h⁻¹
    have aeaC :
        LocallyIntegrable (fun x : EuclN => (-h⁻¹) * u x)
          ((volume : Measure EuclN).restrict Set.univ) := by
      have h_eq : (fun x : EuclN => (-h⁻¹) * u x) =
          (-h⁻¹) • u := by
        funext x; rw [Pi.smul_apply, smul_eq_mul]
      rw [h_eq]
      exact c6C.smul (-h⁻¹)
    have aeaD :
        LocallyIntegrable (fun x : EuclN => (-h⁻¹) * g_j x)
          ((volume : Measure EuclN).restrict Set.univ) := by
      have h_eq : (fun x : EuclN => (-h⁻¹) * g_j x) =
          (-h⁻¹) • g_j := by
        funext x; rw [Pi.smul_apply, smul_eq_mul]
      rw [h_eq]
      exact eGd.smul (-h⁻¹)
    have h_add :=
      aeaf (d := d) j
        aeaA aeaC
        aeaB aeaD
        aeay aeaz
    exact h_add
omit [NeZero d] in
theorem sbe
    (k j : Fin d) (h : ℝ) {η u g_j : EuclN → ℝ}
    (hη : Qc ℝ (⊤ : ℕ∞) η)
    (c6C :
      LocallyIntegrable u ((volume : Measure EuclN).restrict Set.univ))
    (eGd :
      LocallyIntegrable g_j ((volume : Measure EuclN).restrict Set.univ))
    (hwp : Poincare.Analysis.Sobolev.Weak.aaK (d := d) j g_j u Set.univ) :
    Poincare.Analysis.Sobolev.Weak.aaK (d := d) j
      (fun y => (η y)^2 * oI k h g_j y +
        ((fderiv ℝ (fun z => (η z)^2) y) (EuclideanSpace.single j 1)) *
          oI k h u y)
      (fun y => (η y)^2 * oI k h u y) Set.univ := by
  have aeaE :
      Poincare.Analysis.Sobolev.Weak.aaK (d := d) j
        (oI k h g_j) (oI k h u) Set.univ :=
    jiG (d := d) k j h c6C eGd hwp
  have kBY :
      LocallyIntegrable (oI k h u)
        ((volume : Measure EuclN).restrict Set.univ) := by
    by_cases hh : h = 0
    · subst hh; rw [dkv]
      rw [Measure.restrict_univ]
      exact locallyIntegrable_const _
    · have h_eq : oI k h u =
          fun x => h⁻¹ * (translate k h u x) + (-h⁻¹) * u x := by
        funext x
        rw [a3Y (d := d) k hh u x]
        change (u (x + h • EuclideanSpace.single k 1) - u x) / h =
          h⁻¹ * u (x + h • EuclideanSpace.single k 1) + (-h⁻¹) * u x
        field_simp; ring
      rw [h_eq]
      have nBH :
          LocallyIntegrable (translate k h u)
            ((volume : Measure EuclN).restrict Set.univ) :=
        kBX (d := d) k h c6C
      have nBI :
          LocallyIntegrable (fun x : EuclN => h⁻¹ * translate k h u x)
            ((volume : Measure EuclN).restrict Set.univ) := by
        have cXD : (fun x : EuclN => h⁻¹ * translate k h u x) =
            h⁻¹ • translate k h u := by
          funext x; rw [Pi.smul_apply, smul_eq_mul]
        rw [cXD]
        exact nBH.smul h⁻¹
      have nBJ :
          LocallyIntegrable (fun x : EuclN => (-h⁻¹) * u x)
            ((volume : Measure EuclN).restrict Set.univ) := by
        have cXD : (fun x : EuclN => (-h⁻¹) * u x) = (-h⁻¹) • u := by
          funext x; rw [Pi.smul_apply, smul_eq_mul]
        rw [cXD]
        exact c6C.smul (-h⁻¹)
      exact nBI.add nBJ
  have nBK :
      LocallyIntegrable (oI k h g_j)
        ((volume : Measure EuclN).restrict Set.univ) := by
    by_cases hh : h = 0
    · subst hh; rw [dkv]
      rw [Measure.restrict_univ]
      exact locallyIntegrable_const _
    · have h_eq : oI k h g_j =
          fun x => h⁻¹ * (translate k h g_j x) + (-h⁻¹) * g_j x := by
        funext x
        rw [a3Y (d := d) k hh g_j x]
        change (g_j (x + h • EuclideanSpace.single k 1) - g_j x) / h =
          h⁻¹ * g_j (x + h • EuclideanSpace.single k 1) + (-h⁻¹) * g_j x
        field_simp; ring
      rw [h_eq]
      have nBH :
          LocallyIntegrable (translate k h g_j)
            ((volume : Measure EuclN).restrict Set.univ) :=
        kBX (d := d) k h eGd
      have nBI :
          LocallyIntegrable (fun x : EuclN => h⁻¹ * translate k h g_j x)
            ((volume : Measure EuclN).restrict Set.univ) := by
        have cXD : (fun x : EuclN => h⁻¹ * translate k h g_j x) =
            h⁻¹ • translate k h g_j := by
          funext x; rw [Pi.smul_apply, smul_eq_mul]
        rw [cXD]
        exact nBH.smul h⁻¹
      have nBJ :
          LocallyIntegrable (fun x : EuclN => (-h⁻¹) * g_j x)
            ((volume : Measure EuclN).restrict Set.univ) := by
        have cXD : (fun x : EuclN => (-h⁻¹) * g_j x) = (-h⁻¹) • g_j := by
          funext x; rw [Pi.smul_apply, smul_eq_mul]
        rw [cXD]
        exact eGd.smul (-h⁻¹)
      exact nBI.add nBJ
  have aeaF : Qc ℝ (⊤ : ℕ∞) (fun y : EuclN => (η y)^2) :=
    hη.pow 2
  exact Poincare.Analysis.Sobolev.Weak.aaK.bVZ (Ω := Set.univ) isOpen_univ
    aeaE aeaF kBY nBK
end Poincare.Analysis.Sobolev.gnx
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal NNReal
namespace Poincare
namespace Analysis
namespace Sobolev
namespace dM4
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem g3O
    {α : ℝ} (hα : -(d : ℝ) < α) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x : E => ‖x‖ ^ α) (Metric.ball (0 : E) R) volume := by
  let g : ℝ → ℝ := fun r => if r < R then r ^ α else 0
  have hag :
      (fun x : E => ‖x‖ ^ α) =ᵐ[volume.restrict (Metric.ball (0 : E) R)] (g ∘ (‖·‖)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    simp only [Function.comp_apply, g, Metric.mem_ball, dist_zero_right] at hx ⊢
    rw [if_pos hx]
  rw [IntegrableOn, integrable_congr hag]
  suffices h : Integrable (fun x : E => g ‖x‖) volume from h.integrableOn
  have nDc : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hfin : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  have h1d : IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ E - 1) • g y) (Set.Ioi 0) := by
    rw [hfin]
    set h_ind : ℝ → ℝ := (Set.Ioo (0 : ℝ) R).indicator (fun y => y ^ ((d : ℝ) - 1 + α))
    have heq : Set.EqOn (fun y : ℝ => y ^ (d - 1) • g y) h_ind (Set.Ioi 0) := by
      intro r hr
      simp only [Set.mem_Ioi] at hr
      simp only [g, smul_eq_mul, h_ind, Set.indicator, Set.mem_Ioo]
      by_cases h1 : r < R
      · have h_in : 0 < r ∧ r < R := ⟨hr, h1⟩
        simp only [if_pos h1, if_pos h_in]
        rw [← Real.rpow_natCast r (d - 1), ← Real.rpow_add hr,
          Nat.cast_sub nDc]
        push_cast
        ring_nf
      · simp only [if_neg h1, mul_zero]
        have nDd : ¬ (0 < r ∧ r < R) := fun ⟨_, h2⟩ => h1 h2
        simp only [if_neg nDd]
    have aehi : -1 < (d : ℝ) - 1 + α := by linarith
    have nDe : IntegrableOn h_ind (Set.Ioi 0) := by
      apply Integrable.integrableOn
      refine (integrable_indicator_iff measurableSet_Ioo).mpr ?_
      have nDf : IntegrableOn (fun y : ℝ => y ^ ((d : ℝ) - 1 + α)) (Set.Ioo 0 R) volume :=
        (intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr aehi
      exact nDf
    exact nDe.congr_fun heq.symm measurableSet_Ioi
  exact (MeasureTheory.integrable_fun_norm_addHaar (μ := volume) (f := g)).mpr h1d
private theorem aehj
    {α : ℝ} (hα : -(d : ℝ) < α) {R : ℝ} (hR : 0 < R) :
    ∫ x in Metric.ball (0 : E) R, ‖x‖ ^ α ∂volume =
      (d : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal *
        R ^ ((d : ℝ) + α) / ((d : ℝ) + α) := by
  let f : ℝ → ℝ := fun r => if 0 < r ∧ r < R then r ^ α else 0
  have nDc : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hfin : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hα_pos : (0 : ℝ) < (d : ℝ) + α := by linarith
  have hconv : ∫ x in Metric.ball (0 : E) R, ‖x‖ ^ α ∂volume = ∫ x : E, f (‖x‖) ∂volume := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae ?_
    have aehk : (volume : Measure E) {(0 : E)} = 0 := measure_singleton _
    have hae : ∀ᵐ x ∂(volume : Measure E), x ≠ (0 : E) :=
      compl_mem_ae_iff.mpr aehk
    filter_upwards [hae] with x hx
    simp only [f, indicator, Metric.mem_ball, dist_zero_right]
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    simp only [and_iff_right hpos]
  have hrad : ∫ x : E, f (‖x‖) ∂volume =
      ↑(Module.finrank ℝ E) • (volume : Measure E).real (Metric.ball 0 1) •
        ∫ y in Set.Ioi (0 : ℝ), y ^ (Module.finrank ℝ E - 1) • f y :=
    MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure E)) f
  have h1d : ∫ y in Set.Ioi (0 : ℝ), y ^ (Module.finrank ℝ E - 1) • f y =
      R ^ ((d : ℝ) + α) / ((d : ℝ) + α) := by
    rw [hfin]
    have hsupp : ∀ y ∈ Set.Ioi (0 : ℝ), y ^ (d - 1) • f y =
        Set.indicator (Set.Ioo 0 R) (fun y => y ^ ((d : ℝ) - 1 + α)) y := by
      intro y hy
      have nDg : 0 < y := hy
      by_cases hlt : y < R
      · have h_in : 0 < y ∧ y < R := ⟨nDg, hlt⟩
        have aehl : y ∈ Set.Ioo 0 R := h_in
        rw [Set.indicator_of_mem aehl]
        have nDh : f y = y ^ α := by simp [f, h_in]
        rw [show (y ^ (d - 1) • f y) = y ^ (d - 1) * y ^ α from by
          rw [nDh]; rfl]
        rw [← Real.rpow_natCast y (d - 1), Nat.cast_sub nDc,
          ← Real.rpow_add nDg]
        push_cast
        ring_nf
      · have aehm : y ∉ Set.Ioo 0 R := fun ⟨_, h2⟩ => hlt h2
        rw [Set.indicator_of_notMem aehm]
        have nDh : f y = 0 := by
          simp only [f]
          have nDd : ¬ (0 < y ∧ y < R) := fun ⟨_, h2⟩ => hlt h2
          rw [if_neg nDd]
        rw [nDh]
        simp
    rw [setIntegral_congr_fun measurableSet_Ioi hsupp]
    rw [setIntegral_indicator measurableSet_Ioo]
    rw [show Set.Ioi (0 : ℝ) ∩ Set.Ioo 0 R = Set.Ioo 0 R from
      Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self]
    have aehn : -1 < (d : ℝ) - 1 + α := by linarith
    have aeho : ((d : ℝ) - 1 + α) + 1 = (d : ℝ) + α := by ring
    have nDf : ∫ y in Set.Ioo 0 R, y ^ ((d : ℝ) - 1 + α) ∂volume =
        ∫ y in (0 : ℝ)..R, y ^ ((d : ℝ) - 1 + α) := by
      rw [intervalIntegral.integral_of_le hR.le]
      exact (integral_Ioc_eq_integral_Ioo).symm
    rw [nDf]
    rw [integral_rpow (Or.inl aehn)]
    rw [aeho]
    rw [show (0 : ℝ) ^ ((d : ℝ) + α) = 0 from
      Real.zero_rpow hα_pos.ne']
    ring
  rw [hconv, hrad, h1d, hfin]
  simp only [Measure.real, nsmul_eq_mul, smul_eq_mul]
  ring
private theorem aehp
    {α : ℝ} (hα : -(d : ℝ) < α) {R : ℝ} (hR : 0 < R) (x : E) :
    ∫ y in Metric.ball x R, ‖x - y‖ ^ α ∂volume =
      (d : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal *
        R ^ ((d : ℝ) + α) / ((d : ℝ) + α) := by
  have hmp := measurePreserving_add_right (volume : Measure E) x
  have hemb := (MeasurableEquiv.addRight x : E ≃ᵐ E).measurableEmbedding
  have hpre : ((· + x) ⁻¹' Metric.ball x R) = Metric.ball (0 : E) R := by
    ext z; simp [Metric.mem_ball]
  rw [← hmp.setIntegral_preimage_emb hemb, hpre]
  rw [show (fun z => ‖x - (z + x)‖ ^ α) = (fun z => ‖z‖ ^ α) from by
    funext z; congr 1
    rw [show x - (z + x) = -z from by abel]
    simp]
  exact aehj hα hR
omit [NeZero d] in
private lemma scE {f : E → ℝ} {x₀ : E} {R : ℝ} :
    ∫ y in Metric.ball x₀ R, f y ∂volume =
      ∫ z in Metric.ball (0 : E) R, f (x₀ + z) ∂volume := by
  have hmp := measurePreserving_add_left (volume : Measure E) x₀
  have hemb := (MeasurableEquiv.addLeft x₀).measurableEmbedding
  have h_image : (x₀ + ·) '' Metric.ball (0 : E) R = Metric.ball x₀ R := by
    simp
  have key := hmp.setIntegral_image_emb hemb f (Metric.ball (0 : E) R)
  rw [h_image] at key
  rw [← key]
private lemma aehq {f : E → ℝ} {x₀ : E} {R : ℝ} :
    ⨍ y in Metric.ball x₀ R, f y ∂volume =
      ⨍ z in Metric.ball (0 : E) R, f (x₀ + z) ∂volume := by
  by_cases hR : 0 ≤ R
  · have aehr : (volume : Measure E) (Metric.ball x₀ R) =
        (volume : Measure E) (Metric.ball (0 : E) R) := by
      rw [Measure.addHaar_ball (volume : Measure E) x₀ hR,
        Measure.addHaar_ball (volume : Measure E) (0 : E) hR]
    simp only [average_eq, measureReal_def]
    rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
    rw [aehr]
    congr 1
    exact scE
  · have scF : R < 0 := lt_of_not_ge hR
    have aehs : Metric.ball x₀ R = ∅ :=
      Metric.ball_eq_empty.mpr scF.le
    have aeht : Metric.ball (0 : E) R = ∅ :=
      Metric.ball_eq_empty.mpr scF.le
    rw [aehs, aeht]
    simp [average]
theorem scG
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    {u : E → ℝ} (hu : Qc ℝ (⊤ : ℕ∞) u)
    {x : E} (hx : x ∈ Metric.ball x₀ R) :
    ‖u x - ⨍ y in Metric.ball x₀ R, u y ∂volume‖ ≤
      (2 : ℝ) ^ d / ((d : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal) *
        ∫ y in Metric.ball x₀ R, ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume := by
  set v : E → ℝ := fun z => u (x₀ + z) with eFu
  have hv : Qc ℝ (⊤ : ℕ∞) v := hu.comp (contDiff_const.add contDiff_id)
  have hx_t : x - x₀ ∈ Metric.ball (0 : E) R := by
    rw [Metric.mem_ball, dist_zero_right]
    have := hx
    rw [Metric.mem_ball, dist_eq_norm] at this
    exact this
  have hkey :=
    Poincare.Analysis.Sobolev.Weak.aehu (d := d) hR (u := v) hv (x - x₀) hx_t
  have aehv : v (x - x₀) = u x := by simp [v]
  rw [aehv] at hkey
  have nDi : ⨍ z in Metric.ball (0 : E) R, v z ∂volume =
      ⨍ y in Metric.ball x₀ R, u y ∂volume := by
    rw [show (fun z => v z) = (fun z => u (x₀ + z)) from rfl]
    exact (aehq (f := u) (x₀ := x₀) (R := R)).symm
  rw [nDi] at hkey
  have aehw : ∀ z : E, fderiv ℝ v z = fderiv ℝ u (x₀ + z) := by
    intro z
    have aehx : Qc ℝ (⊤ : ℕ∞) (fun w : E => x₀ + w) :=
      contDiff_const.add contDiff_id
    have aehy : DifferentiableAt ℝ (fun w : E => x₀ + w) z :=
      (aehx.contDiffAt).differentiableAt (by simp)
    have nDj : DifferentiableAt ℝ u (x₀ + z) :=
      (hu.contDiffAt).differentiableAt (by simp)
    have aehz : fderiv ℝ (fun w : E => x₀ + w) z = ContinuousLinearMap.id ℝ E := by
      have h1 : fderiv ℝ (fun w : E => x₀ + w) z =
          fderiv ℝ (fun w : E => x₀) z + fderiv ℝ (fun w : E => w) z := by
        exact fderiv_add (differentiable_const _).differentiableAt
          differentiable_id.differentiableAt
      rw [h1]
      simp
    rw [eFu]
    rw [show (fun z => u (x₀ + z)) = u ∘ (fun z => x₀ + z) from rfl]
    rw [fderiv_comp z nDj aehy]
    rw [aehz]
    rfl
  have lx8 :
      ∫ y in Metric.ball (0 : E) R,
        ‖fderiv ℝ v y‖ * ‖(x - x₀) - y‖ ^ (1 - (d : ℝ)) ∂volume =
      ∫ y' in Metric.ball x₀ R,
        ‖fderiv ℝ u y'‖ * ‖x - y'‖ ^ (1 - (d : ℝ)) ∂volume := by
    rw [scE (f := fun y' => ‖fderiv ℝ u y'‖ * ‖x - y'‖ ^ (1 - (d : ℝ)))
      (x₀ := x₀) (R := R)]
    refine setIntegral_congr_fun (μ := (volume : Measure E)) measurableSet_ball ?_
    intro y _
    change ‖fderiv ℝ v y‖ * ‖x - x₀ - y‖ ^ (1 - (d : ℝ)) =
      ‖fderiv ℝ u (x₀ + y)‖ * ‖x - (x₀ + y)‖ ^ (1 - (d : ℝ))
    rw [aehw y]
    congr 2
    rw [show x - x₀ - y = x - (x₀ + y) from by abel]
  rw [lx8] at hkey
  exact hkey
theorem aehA
    {α : ℝ} (hα : -(d : ℝ) < α) {z x : E} {R : ℝ} (hR : 0 < R) :
    ∫ y in Metric.ball z R, ‖x - y‖ ^ α ∂volume ≤
      (d : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal *
        (R + dist x z) ^ ((d : ℝ) + α) / ((d : ℝ) + α) := by
  set R' : ℝ := R + dist x z with scH
  have jaW : 0 < R' := by
    have := dist_nonneg (x := x) (y := z)
    linarith
  have hsub : Metric.ball z R ⊆ Metric.ball x R' := by
    intro y hy
    rw [Metric.mem_ball] at hy ⊢
    calc dist y x ≤ dist y z + dist z x := dist_triangle y z x
      _ < R + dist z x := by linarith
      _ = R + dist x z := by rw [dist_comm]
  have afHB : (0 : ℝ) < (d : ℝ) + α := by linarith
  have elL :
      IntegrableOn (fun y : E => ‖x - y‖ ^ α) (Metric.ball x R') volume := by
    have hmp := measurePreserving_add_right (volume : Measure E) x
    have hemb := (MeasurableEquiv.addRight x : E ≃ᵐ E).measurableEmbedding
    have hpre : ((· + x) ⁻¹' Metric.ball x R') = Metric.ball (0 : E) R' := by
      ext z; simp [Metric.mem_ball]
    have h_eq : ∀ w : E, ‖x - (w + x)‖ ^ α = ‖w‖ ^ α := by
      intro w
      congr 1
      rw [show x - (w + x) = -w from by abel]
      rw [norm_neg]
    have elM :
        IntegrableOn (fun w : E => ‖x - (w + x)‖ ^ α) (Metric.ball (0 : E) R') volume := by
      refine (g3O (d := d) hα jaW).congr (ae_of_all _ ?_)
      intro w
      exact (h_eq w).symm
    have ddZ : (fun y => ‖x - y‖ ^ α) ∘ (· + x) =
        fun w : E => ‖x - (w + x)‖ ^ α := by funext; rfl
    have := (hmp.integrableOn_comp_preimage (β := E) (e := (· + x))
      (f := fun y : E => ‖x - y‖ ^ α) (s := Metric.ball x R') hemb).mp
    apply this
    rw [ddZ, hpre]
    exact elM
  have hnonneg : ∀ y : E, 0 ≤ ‖x - y‖ ^ α := fun y => Real.rpow_nonneg (norm_nonneg _) _
  calc ∫ y in Metric.ball z R, ‖x - y‖ ^ α ∂volume
      ≤ ∫ y in Metric.ball x R', ‖x - y‖ ^ α ∂volume := by
        apply setIntegral_mono_set elL
        · exact ae_of_all _ hnonneg
        · exact hsub.eventuallyLE
    _ = (d : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal *
          R' ^ ((d : ℝ) + α) / ((d : ℝ) + α) :=
        aehp (d := d) hα jaW x
lemma nDk (α : ℝ) (x : E) :
    AEStronglyMeasurable (fun y : E => ‖x - y‖ ^ α) (volume : Measure E) := by
  have aehB : Ql (fun y : E => ‖x - y‖ ^ α) ({x} : Set E)ᶜ := by
    refine ContinuousOn.rpow_const ?_ ?_
    · exact (continuous_const.sub continuous_id').norm.continuousOn
    · intro y hy
      left
      apply norm_ne_zero_iff.mpr
      apply sub_ne_zero.mpr
      intro h
      exact hy (h ▸ rfl)
  have h_open : IsOpen (({x} : Set E)ᶜ) := isClosed_singleton.isOpen_compl
  have aehC : Qv (({x} : Set E)ᶜ) := (measurableSet_singleton x).compl
  have aehD : (volume : Measure E) {x} = 0 := measure_singleton _
  have aehE : AEStronglyMeasurable (fun y : E => ‖x - y‖ ^ α)
      (volume.restrict (({x} : Set E)ᶜ)) :=
    aehB.aestronglyMeasurable aehC
  rw [show (volume : Measure E) = volume.restrict (({x} : Set E)ᶜ) from by
    rw [Measure.restrict_eq_self_of_ae_mem]
    filter_upwards [(compl_mem_ae_iff.mpr aehD : ({x} : Set E)ᶜ ∈ ae (volume : Measure E))]
      with y hy
    exact hy]
  exact aehE
theorem scI
    {p : ℝ} (hp : (d : ℝ) < p) {z : E} {R : ℝ} (hR : 0 < R) (x : E) :
    MemLp (fun y : E => ‖x - y‖ ^ (1 - (d : ℝ)))
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Metric.ball z R)) := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have dLo : (1 : ℝ) ≤ d :=
    by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  have hp_pos : 0 < p := lt_trans hd_pos hp
  have hp_one : 1 < p := by linarith
  have cNB : 0 < p - 1 := by linarith
  set q : ℝ := p / (p - 1) with eGi
  have hq_pos : 0 < q := div_pos hp_pos cNB
  have scJ : 1 ≤ q := by
    rw [eGi]
    have afHC : p - 1 ≤ p := by linarith
    rw [le_div_iff₀ cNB]
    linarith
  set α : ℝ := (1 - (d : ℝ)) * q with cXK
  have g3P : -(d : ℝ) < α := by
    have cFG : -(d : ℝ) * (p - 1) < (1 - (d : ℝ)) * p := by nlinarith [hp]
    have dLm : -(d : ℝ) = -(d : ℝ) * (p - 1) / (p - 1) :=
      (mul_div_cancel_right₀ _ cNB.ne').symm
    rw [dLm]
    rw [show α = (1 - (d : ℝ)) * p / (p - 1) from by simp [cXK, eGi]; ring]
    exact (div_lt_div_iff_of_pos_right cNB).mpr cFG
  have cXE : AEStronglyMeasurable (fun y : E => ‖x - y‖ ^ (1 - (d : ℝ)))
      (volume.restrict (Metric.ball z R)) :=
    (nDk (1 - (d : ℝ)) x).restrict
  have aehF : IntegrableOn (fun y : E => ‖x - y‖ ^ α) (Metric.ball z R) volume := by
    have hsub : Metric.ball z R ⊆ Metric.ball x (R + dist x z) := by
      intro y hy
      rw [Metric.mem_ball] at hy ⊢
      calc dist y x ≤ dist y z + dist z x := dist_triangle y z x
        _ < R + dist z x := by linarith
        _ = R + dist x z := by rw [dist_comm]
    have e7B : 0 < R + dist x z := by have := dist_nonneg (x := x) (y := z); linarith
    have elL :
        IntegrableOn (fun y : E => ‖y‖ ^ α) (Metric.ball (0 : E) (R + dist x z)) volume :=
      g3O (d := d) g3P e7B
    have e7C : IntegrableOn (fun y : E => ‖x - y‖ ^ α) (Metric.ball x (R + dist x z))
      volume := by
      have hmp := measurePreserving_add_right (volume : Measure E) x
      have hemb := (MeasurableEquiv.addRight x : E ≃ᵐ E).measurableEmbedding
      have hpre : ((· + x) ⁻¹' Metric.ball x (R + dist x z)) =
          Metric.ball (0 : E) (R + dist x z) := by
        ext z; simp [Metric.mem_ball]
      have h_eq : ∀ w : E, ‖x - (w + x)‖ ^ α = ‖w‖ ^ α := by
        intro w
        congr 1
        rw [show x - (w + x) = -w from by abel]
        rw [norm_neg]
      have elM :
          IntegrableOn (fun w : E => ‖x - (w + x)‖ ^ α) (Metric.ball (0 : E) (R + dist x z))
            volume := by
        refine elL.congr (ae_of_all _ ?_)
        intro w
        exact (h_eq w).symm
      have := (hmp.integrableOn_comp_preimage (β := E) (e := (· + x))
        (f := fun y : E => ‖x - y‖ ^ α) (s := Metric.ball x (R + dist x z)) hemb).mp
      apply this
      have ddZ : (fun y => ‖x - y‖ ^ α) ∘ (· + x) =
          fun w : E => ‖x - (w + x)‖ ^ α := by funext; rfl
      rw [ddZ, hpre]
      exact elM
    exact e7C.mono_set hsub
  have aehG :
      ∫⁻ y in Metric.ball z R, ‖‖x - y‖ ^ (1 - (d : ℝ))‖ₑ ^ q ∂volume ≠ ⊤ := by
    have nDl :
        ∫⁻ y in Metric.ball z R, ‖‖x - y‖ ^ (1 - (d : ℝ))‖ₑ ^ q ∂volume =
        ∫⁻ y in Metric.ball z R, ENNReal.ofReal (‖x - y‖ ^ α) ∂volume := by
      refine lintegral_congr_ae ?_
      filter_upwards with y
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq_pos.le]
      congr 1
      rw [← Real.rpow_mul (norm_nonneg _)]
    rw [nDl]
    rw [← ofReal_integral_eq_lintegral_ofReal aehF (ae_of_all _ fun y =>
      Real.rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_ne_top
  refine ⟨cXE, ?_⟩
  have aehH : ENNReal.ofReal q ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero]
    exact not_le.mpr hq_pos
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal aehH ENNReal.ofReal_ne_top]
  rw [ENNReal.toReal_ofReal hq_pos.le]
  refine ENNReal.rpow_lt_top_of_nonneg ?_ ?_
  · positivity
  exact aehG
end dM4
end Sobolev
end Analysis
end Poincare
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Poincare
namespace Analysis
namespace Sobolev
namespace Euclidean
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
def afg (p : ℝ≥0∞) (i : Fin d) (u : E → ℝ) (Ω : Set E) : E → ℝ := by
  classical
  exact
    if h : Poincare.Analysis.Sobolev.Weak.awB p u Ω then
      fun x => (Poincare.Analysis.Sobolev.Weak.awB.h8E h).ak8 x i
    else 0
theorem aXW
    {p : ℝ≥0∞} {Ω : Set E} {u : E → ℝ}
    (h : Poincare.Analysis.Sobolev.Weak.awB p u Ω) (i : Fin d) :
    MemLp (afg p i u Ω) p (volume.restrict Ω) := by
  classical
  unfold afg
  simp only [dif_pos h]
  exact (Poincare.Analysis.Sobolev.Weak.awB.h8E h).aJC i
theorem aMo
    {p : ℝ≥0∞} {Ω : Set E} {u : E → ℝ}
    (h : Poincare.Analysis.Sobolev.Weak.awB p u Ω) (i : Fin d) :
    Poincare.Analysis.Sobolev.Weak.aaK i (afg p i u Ω) u Ω := by
  classical
  unfold afg
  simp only [dif_pos h]
  exact (Poincare.Analysis.Sobolev.Weak.awB.h8E h).aWg i
theorem nEk
    {p : ℝ≥0∞} {Ω : Set E} {u : E → ℝ}
    (h : ¬ Poincare.Analysis.Sobolev.Weak.awB p u Ω) (i : Fin d) :
    afg p i u Ω = 0 := by
  classical
  unfold afg
  simp only [dif_neg h]
def ac4 : ℕ → ℝ≥0∞ → (E → ℝ) → Set E → Prop
  | 0,     p, u, Ω => MemLp u p (volume.restrict Ω)
  | k + 1, p, u, Ω =>
      Poincare.Analysis.Sobolev.Weak.awB p u Ω ∧ ∀ i : Fin d, ac4 k p (afg p i u Ω) Ω
@[simp] lemma elE (p : ℝ≥0∞) (u : E → ℝ) (Ω : Set E) :
    ac4 (d := d) 0 p u Ω ↔ MemLp u p (volume.restrict Ω) := Iff.rfl
@[simp] lemma dwp (k : ℕ) (p : ℝ≥0∞) (u : E → ℝ) (Ω : Set E) :
    ac4 (d := d) (k + 1) p u Ω ↔
      Poincare.Analysis.Sobolev.Weak.awB p u Ω ∧
        ∀ i : Fin d, ac4 (d := d) k p (afg p i u Ω) Ω := Iff.rfl
theorem ac4.kTy
    {p : ℝ≥0∞} {u : E → ℝ} {Ω : Set E} :
    ac4 (d := d) 0 p u Ω ↔ MemLp u p (volume.restrict Ω) := Iff.rfl
theorem ac4.cOY
    {p : ℝ≥0∞} {u : E → ℝ} {Ω : Set E} :
    ac4 (d := d) 1 p u Ω ↔ Poincare.Analysis.Sobolev.Weak.awB p u Ω := by
  unfold ac4
  refine ⟨fun h => h.1, fun h => ⟨h, fun i => ?_⟩⟩
  exact aXW h i
theorem ac4.memLp
    {k : ℕ} {p : ℝ≥0∞} {u : E → ℝ} {Ω : Set E}
    (h : ac4 (d := d) k p u Ω) :
    MemLp u p (volume.restrict Ω) := by
  cases k with
  | zero => exact h
  | succ k =>
      rw [dwp] at h
      exact h.1.1
theorem ac4.aDZ
    {k : ℕ} {p : ℝ≥0∞} {u : E → ℝ} {Ω : Set E}
    (h : ac4 (d := d) (k + 1) p u Ω) :
    Poincare.Analysis.Sobolev.Weak.awB p u Ω := by
  rw [dwp] at h
  exact h.1
theorem ac4.bO8
    {k : ℕ} {p : ℝ≥0∞} {u : E → ℝ} {Ω : Set E}
    (h : ac4 (d := d) (k + 1) p u Ω) (i : Fin d) :
    ac4 (d := d) k p (afg p i u Ω) Ω := by
  rw [dwp] at h
  exact h.2 i
theorem ac4.le_succ
    {k : ℕ} {p : ℝ≥0∞} {u : E → ℝ} {Ω : Set E}
    (h : ac4 (d := d) (k + 1) p u Ω) :
    ac4 (d := d) k p u Ω := by
  induction k generalizing u with
  | zero =>
      rw [elE]
      exact h.memLp
  | succ k ih =>
      rw [dwp] at h ⊢
      refine ⟨h.1, fun i => ?_⟩
      exact ih (h.2 i)
theorem ac4.le_of_le
    {k k' : ℕ} {p : ℝ≥0∞} {u : E → ℝ} {Ω : Set E}
    (hk : k ≤ k') (h : ac4 (d := d) k' p u Ω) :
    ac4 (d := d) k p u Ω := by
  induction k', hk using Nat.le_induction with
  | base => exact h
  | succ k' _hk ih => exact ih h.le_succ
def aNp (p : ℝ≥0∞) :
    ∀ (j : ℕ), (Fin j → Fin d) → (E → ℝ) → Set E → (E → ℝ)
  | 0,     _, u, _ => u
  | j + 1, α, u, Ω =>
      aNp p j (fun i : Fin j => α i.succ)
        (afg p (α 0) u Ω) Ω
@[simp] lemma dmB
    (p : ℝ≥0∞) (α : Fin 0 → Fin d) (u : E → ℝ) (Ω : Set E) :
    aNp (d := d) p 0 α u Ω = u := rfl
lemma cQx
    (p : ℝ≥0∞) (j : ℕ) (α : Fin (j + 1) → Fin d)
    (u : E → ℝ) (Ω : Set E) :
    aNp (d := d) p (j + 1) α u Ω =
      aNp p j (fun i : Fin j => α i.succ)
        (afg p (α 0) u Ω) Ω := rfl
theorem nEl
    {j : ℕ} {p : ℝ≥0∞} {u : E → ℝ} {Ω : Set E}
    (h : ac4 (d := d) j p u Ω) (α : Fin j → Fin d) :
    MemLp (aNp (d := d) p j α u Ω) p (volume.restrict Ω) := by
  induction j generalizing u with
  | zero =>
      simpa [dmB] using h
  | succ j ih =>
      rw [cQx]
      exact ih (h.bO8 (α 0)) (fun i : Fin j => α i.succ)
theorem jwz
    {Ω : Set E} (hΩ : IsOpen Ω)
    (i : Fin d) {g u v : E → ℝ}
    (huv : u =ᵐ[volume.restrict Ω] v)
    (h : Poincare.Analysis.Sobolev.Weak.aaK i g u Ω) :
    Poincare.Analysis.Sobolev.Weak.aaK i g v Ω := by
  let _ := hΩ
  intro φ aBv aBu buH
  have h_ae :
      (fun x : E => v x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
        =ᵐ[volume.restrict Ω]
      (fun x : E => u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) := by
    filter_upwards [huv.symm] with x hx
    simp [hx]
  rw [integral_congr_ae h_ae]
  exact h φ aBv aBu buH
theorem h8H
    {p : ℝ≥0∞} {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ} (huv : u =ᵐ[volume.restrict Ω] v) :
    Poincare.Analysis.Sobolev.Weak.awB p u Ω ↔ Poincare.Analysis.Sobolev.Weak.awB p v Ω := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine ⟨?_, ?_⟩
    · exact (memLp_congr_ae huv).mp h.1
    · intro i
      obtain ⟨g, hg_memLp, cXG⟩ := h.2 i
      exact ⟨g, hg_memLp, jwz hΩ i huv cXG⟩
  · refine ⟨?_, ?_⟩
    · exact (memLp_congr_ae huv.symm).mp h.1
    · intro i
      obtain ⟨g, hg_memLp, cXG⟩ := h.2 i
      exact ⟨g, hg_memLp, jwz hΩ i huv.symm cXG⟩
theorem gu8
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ} (huv : u =ᵐ[volume.restrict Ω] v)
    (i : Fin d) :
    afg p i u Ω =ᵐ[volume.restrict Ω] afg p i v Ω := by
  classical
  by_cases hu : Poincare.Analysis.Sobolev.Weak.awB p u Ω
  · have hv : Poincare.Analysis.Sobolev.Weak.awB p v Ω := (h8H hΩ huv).mp hu
    have hPu := aMo hu i
    have hPv := aMo hv i
    have aemc : Poincare.Analysis.Sobolev.Weak.aaK i (afg p i v Ω) u Ω :=
      jwz hΩ i huv.symm hPv
    have hLpu : LocallyIntegrable (afg p i u Ω) (volume.restrict Ω) :=
      (aXW hu i).locallyIntegrable hp
    have hLpv : LocallyIntegrable (afg p i v Ω) (volume.restrict Ω) :=
      (aXW hv i).locallyIntegrable hp
    exact Poincare.Analysis.Sobolev.Weak.aaK.ae_eq hΩ hPu aemc hLpu hLpv
  · have hv : ¬ Poincare.Analysis.Sobolev.Weak.awB p v Ω := fun hv => hu ((h8H hΩ huv).mpr hv)
    rw [nEk hu, nEk hv]
theorem bu0
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ} (huv : u =ᵐ[volume.restrict Ω] v) :
    ac4 (d := d) k p u Ω ↔ ac4 (d := d) k p v Ω := by
  induction k generalizing u v with
  | zero =>
      simp only [elE]
      exact memLp_congr_ae huv
  | succ k ih =>
      simp only [dwp]
      refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
      · exact (h8H hΩ huv).mp h.1
      · intro i
        have hae := gu8 (d := d) hp hΩ huv i
        exact (ih hae).mp (h.2 i)
      · exact (h8H hΩ huv).mpr h.1
      · intro i
        have hae := gu8 (d := d) hp hΩ huv.symm i
        exact (ih hae).mp (h.2 i)
theorem sbt
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (aemf : u =ᵐ[volume.restrict Ω] (fun _ => 0))
    (i : Fin d) :
    afg p i u Ω =ᵐ[volume.restrict Ω] (fun _ : E => (0 : ℝ)) := by
  classical
  by_cases hW : Poincare.Analysis.Sobolev.Weak.awB p u Ω
  · have aemg : Poincare.Analysis.Sobolev.Weak.aaK i (fun _ : E => (0 : ℝ)) u Ω := by
      intro φ hφ aBu buH
      have aemh :
          (fun x : E => u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
            =ᵐ[volume.restrict Ω]
          (fun x : E => 0 * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) := by
        filter_upwards [aemf] with x hx
        simp [hx]
      have aemi :
          ∫ x in Ω, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 := by
        rw [integral_congr_ae aemh]
        simp
      rw [aemi]
      simp
    have ibC : Poincare.Analysis.Sobolev.Weak.aaK i
        (afg p i u Ω) u Ω :=
      aMo hW i
    have hLp1 : LocallyIntegrable (afg p i u Ω)
        (volume.restrict Ω) :=
      (aXW hW i).locallyIntegrable hp
    have hLp2 : LocallyIntegrable (fun _ : E => (0 : ℝ)) (volume.restrict Ω) :=
      locallyIntegrable_const 0
    exact Poincare.Analysis.Sobolev.Weak.aaK.ae_eq hΩ ibC aemg hLp1 hLp2
  · rw [nEk hW]
    exact Filter.Eventually.of_forall (fun _ => rfl)
theorem nEm
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω) :
    ac4 (d := d) k p (fun _ : E => (0 : ℝ)) Ω := by
  classical
  induction k with
  | zero =>
      rw [elE]
      exact MemLp.zero
  | succ k ih =>
      rw [dwp]
      refine ⟨?_, ?_⟩
      · refine ⟨MemLp.zero, ?_⟩
        intro i
        refine ⟨fun _ => (0 : ℝ), MemLp.zero, ?_⟩
        intro φ hφ aBu buH
        simp
      · intro i
        have hae : afg p i (fun _ : E => (0 : ℝ)) Ω
            =ᵐ[volume.restrict Ω] (fun _ : E => (0 : ℝ)) :=
          sbt (d := d) hp hΩ
            (Filter.Eventually.of_forall (fun _ => rfl)) i
        exact (bu0 (d := d) hp hΩ hae).mpr ih
theorem awB.add
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E}
    {u v : E → ℝ}
    (hu : Poincare.Analysis.Sobolev.Weak.awB p u Ω) (hv : Poincare.Analysis.Sobolev.Weak.awB p v Ω) :
    Poincare.Analysis.Sobolev.Weak.awB p (fun x => u x + v x) Ω := by
  refine ⟨?_, ?_⟩
  · exact hu.1.add hv.1
  · intro i
    obtain ⟨gu, sdn, aeml⟩ := hu.2 i
    obtain ⟨gv, sdo, aemm⟩ := hv.2 i
    refine ⟨fun x => gu x + gv x, sdn.add sdo, ?_⟩
    intro φ aBv aBu buH
    have nEn := aeml φ aBv aBu buH
    have giB := aemm φ aBv aBu buH
    have hu_int : Integrable
        (fun x => u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
        (volume.restrict Ω) := by
      have a8w : LocallyIntegrable u (volume.restrict Ω) :=
        hu.1.locallyIntegrable hp
      have b8C :
          Qe (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
        (aBv.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
          continuous_const
      have c6G : Qb
          (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
        aBu.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
      simpa [smul_eq_mul] using
        a8w.integrable_smul_right_of_hasCompactSupport b8C c6G
    have hv_int : Integrable
        (fun x => v x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
        (volume.restrict Ω) := by
      have fBc : LocallyIntegrable v (volume.restrict Ω) :=
        hv.1.locallyIntegrable hp
      have b8C :
          Qe (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
        (aBv.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
          continuous_const
      have c6G : Qb
          (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
        aBu.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
      simpa [smul_eq_mul] using
        fBc.integrable_smul_right_of_hasCompactSupport b8C c6G
    have g3W : Integrable (fun x => gu x * φ x) (volume.restrict Ω) := by
      have giW : LocallyIntegrable gu (volume.restrict Ω) :=
        sdn.locallyIntegrable hp
      simpa [smul_eq_mul] using
        giW.integrable_smul_right_of_hasCompactSupport aBv.continuous aBu
    have jbb : Integrable (fun x => gv x * φ x) (volume.restrict Ω) := by
      have jbc : LocallyIntegrable gv (volume.restrict Ω) :=
        sdo.locallyIntegrable hp
      simpa [smul_eq_mul] using
        jbc.integrable_smul_right_of_hasCompactSupport aBv.continuous aBu
    calc
      ∫ x in Ω, (u x + v x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
          = ∫ x in Ω,
              u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) +
              v x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
            congr 1; funext x; ring
      _ = (∫ x in Ω, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) +
            ∫ x in Ω, v x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) :=
            integral_add hu_int hv_int
      _ = (- ∫ x in Ω, gu x * φ x) + (- ∫ x in Ω, gv x * φ x) := by
            rw [nEn, giB]
      _ = - ((∫ x in Ω, gu x * φ x) + (∫ x in Ω, gv x * φ x)) := by ring
      _ = - ∫ x in Ω, gu x * φ x + gv x * φ x := by
            rw [integral_add g3W jbb]
      _ = - ∫ x in Ω, (gu x + gv x) * φ x := by
            congr 1; congr 1; funext x; ring
theorem sdp
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ} (hu : Poincare.Analysis.Sobolev.Weak.awB p u Ω) (hv : Poincare.Analysis.Sobolev.Weak.awB p v Ω)
    (i : Fin d) :
    afg p i (fun x => u x + v x) Ω
      =ᵐ[volume.restrict Ω]
      (fun x => afg p i u Ω x + afg p i v Ω x) := by
  classical
  have huv : Poincare.Analysis.Sobolev.Weak.awB p (fun x => u x + v x) Ω :=
    awB.add hp hu hv
  have nEo : Poincare.Analysis.Sobolev.Weak.aaK i
      (afg p i (fun x => u x + v x) Ω) (fun x => u x + v x) Ω :=
    aMo huv i
  have nEp : Poincare.Analysis.Sobolev.Weak.aaK i
      (fun x => afg p i u Ω x + afg p i v Ω x)
      (fun x => u x + v x) Ω := by
    intro φ aBv aBu buH
    have nEn := aMo hu i φ aBv aBu buH
    have giB := aMo hv i φ aBv aBu buH
    have hu_int : Integrable
        (fun x => u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
        (volume.restrict Ω) := by
      have a8w : LocallyIntegrable u (volume.restrict Ω) :=
        hu.1.locallyIntegrable hp
      have b8C :
          Qe (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
        (aBv.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
          continuous_const
      have c6G : Qb
          (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
        aBu.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
      simpa [smul_eq_mul] using
        a8w.integrable_smul_right_of_hasCompactSupport b8C c6G
    have hv_int : Integrable
        (fun x => v x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
        (volume.restrict Ω) := by
      have fBc : LocallyIntegrable v (volume.restrict Ω) :=
        hv.1.locallyIntegrable hp
      have b8C :
          Qe (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
        (aBv.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
          continuous_const
      have c6G : Qb
          (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
        aBu.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
      simpa [smul_eq_mul] using
        fBc.integrable_smul_right_of_hasCompactSupport b8C c6G
    have g3W : Integrable (fun x => afg p i u Ω x * φ x)
        (volume.restrict Ω) := by
      have giW : LocallyIntegrable (afg p i u Ω) (volume.restrict Ω) :=
        (aXW hu i).locallyIntegrable hp
      simpa [smul_eq_mul] using
        giW.integrable_smul_right_of_hasCompactSupport aBv.continuous aBu
    have jbb : Integrable (fun x => afg p i v Ω x * φ x)
        (volume.restrict Ω) := by
      have jbc : LocallyIntegrable (afg p i v Ω) (volume.restrict Ω) :=
        (aXW hv i).locallyIntegrable hp
      simpa [smul_eq_mul] using
        jbc.integrable_smul_right_of_hasCompactSupport aBv.continuous aBu
    calc
      ∫ x in Ω, (u x + v x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
          = ∫ x in Ω,
              u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) +
              v x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
            congr 1; funext x; ring
      _ = (∫ x in Ω, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) +
            ∫ x in Ω, v x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) :=
            integral_add hu_int hv_int
      _ = (- ∫ x in Ω, afg p i u Ω x * φ x) +
            (- ∫ x in Ω, afg p i v Ω x * φ x) := by
            rw [nEn, giB]
      _ = - ((∫ x in Ω, afg p i u Ω x * φ x) +
              (∫ x in Ω, afg p i v Ω x * φ x)) := by ring
      _ = - ∫ x in Ω,
              afg p i u Ω x * φ x +
              afg p i v Ω x * φ x := by
            rw [integral_add g3W jbb]
      _ = - ∫ x in Ω,
              (afg p i u Ω x + afg p i v Ω x) * φ x := by
            congr 1; congr 1; funext x; ring
  have nEq : LocallyIntegrable (afg p i (fun x => u x + v x) Ω)
      (volume.restrict Ω) :=
    (aXW huv i).locallyIntegrable hp
  have nEr : LocallyIntegrable
      (fun x => afg p i u Ω x + afg p i v Ω x)
      (volume.restrict Ω) :=
    ((aXW hu i).add
      (aXW hv i)).locallyIntegrable hp
  exact Poincare.Analysis.Sobolev.Weak.aaK.ae_eq hΩ nEo nEp
    nEq nEr
theorem ac4.add
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ}
    (hu : ac4 (d := d) k p u Ω) (hv : ac4 (d := d) k p v Ω) :
    ac4 (d := d) k p (fun x => u x + v x) Ω := by
  induction k generalizing u v with
  | zero =>
      rw [elE] at hu hv ⊢
      exact hu.add hv
  | succ k ih =>
      rw [dwp] at hu hv ⊢
      refine ⟨awB.add hp hu.1 hv.1, ?_⟩
      intro i
      have hae := sdp (d := d) hp hΩ hu.1 hv.1 i
      have cti : ac4 (d := d) k p
          (fun x => afg p i u Ω x + afg p i v Ω x) Ω :=
        ih (hu.2 i) (hv.2 i)
      exact (bu0 (d := d) hp hΩ hae).mpr cti
theorem awB.const_smul
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E}
    {u : E → ℝ} (hu : Poincare.Analysis.Sobolev.Weak.awB p u Ω) (c : ℝ) :
    Poincare.Analysis.Sobolev.Weak.awB p (fun x => c * u x) Ω := by
  refine ⟨?_, ?_⟩
  · exact hu.1.const_mul c
  · intro i
    obtain ⟨g, hg_memLp, cXG⟩ := hu.2 i
    refine ⟨fun x => c * g x, hg_memLp.const_mul c, ?_⟩
    intro φ aBv aBu buH
    have h := cXG φ aBv aBu buH
    have hg_int : Integrable (fun x => g x * φ x) (volume.restrict Ω) := by
      have di7 : LocallyIntegrable g (volume.restrict Ω) :=
        hg_memLp.locallyIntegrable hp
      simpa [smul_eq_mul] using
        di7.integrable_smul_right_of_hasCompactSupport aBv.continuous aBu
    have hu_int : Integrable
        (fun x => u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
        (volume.restrict Ω) := by
      have a8w : LocallyIntegrable u (volume.restrict Ω) :=
        hu.1.locallyIntegrable hp
      have b8C :
          Qe (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
        (aBv.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
          continuous_const
      have c6G : Qb
          (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
        aBu.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
      simpa [smul_eq_mul] using
        a8w.integrable_smul_right_of_hasCompactSupport b8C c6G
    calc
      ∫ x in Ω, c * u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
          = ∫ x in Ω, c * (u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) := by
            congr 1; funext x; ring
      _ = c * ∫ x in Ω, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
            rw [integral_const_mul]
      _ = c * (- ∫ x in Ω, g x * φ x) := by rw [h]
      _ = - (c * ∫ x in Ω, g x * φ x) := by ring
      _ = - ∫ x in Ω, c * (g x * φ x) := by rw [integral_const_mul]
      _ = - ∫ x in Ω, c * g x * φ x := by
            congr 1; congr 1; funext x; ring
theorem sdq
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : Poincare.Analysis.Sobolev.Weak.awB p u Ω) (c : ℝ) (i : Fin d) :
    afg p i (fun x => c * u x) Ω
      =ᵐ[volume.restrict Ω] (fun x => c * afg p i u Ω x) := by
  classical
  have hcu : Poincare.Analysis.Sobolev.Weak.awB p (fun x => c * u x) Ω :=
    awB.const_smul hp hu c
  have nEo : Poincare.Analysis.Sobolev.Weak.aaK i
      (afg p i (fun x => c * u x) Ω) (fun x => c * u x) Ω :=
    aMo hcu i
  have nEp : Poincare.Analysis.Sobolev.Weak.aaK i
      (fun x => c * afg p i u Ω x) (fun x => c * u x) Ω := by
    intro φ aBv aBu buH
    have hu_eq := aMo hu i φ aBv aBu buH
    have hg_int : Integrable (fun x => afg p i u Ω x * φ x)
        (volume.restrict Ω) := by
      have di7 : LocallyIntegrable (afg p i u Ω) (volume.restrict Ω) :=
        (aXW hu i).locallyIntegrable hp
      simpa [smul_eq_mul] using
        di7.integrable_smul_right_of_hasCompactSupport aBv.continuous aBu
    have hu_int : Integrable
        (fun x => u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
        (volume.restrict Ω) := by
      have a8w : LocallyIntegrable u (volume.restrict Ω) :=
        hu.1.locallyIntegrable hp
      have b8C :
          Qe (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
        (aBv.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
          continuous_const
      have c6G : Qb
          (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
        aBu.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
      simpa [smul_eq_mul] using
        a8w.integrable_smul_right_of_hasCompactSupport b8C c6G
    calc
      ∫ x in Ω, c * u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
          = ∫ x in Ω, c * (u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) := by
            congr 1; funext x; ring
      _ = c * ∫ x in Ω, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
            rw [integral_const_mul]
      _ = c * (- ∫ x in Ω, afg p i u Ω x * φ x) := by rw [hu_eq]
      _ = - (c * ∫ x in Ω, afg p i u Ω x * φ x) := by ring
      _ = - ∫ x in Ω, c * (afg p i u Ω x * φ x) := by
            rw [integral_const_mul]
      _ = - ∫ x in Ω, c * afg p i u Ω x * φ x := by
            congr 1; congr 1; funext x; ring
  have nEq : LocallyIntegrable (afg p i (fun x => c * u x) Ω)
      (volume.restrict Ω) :=
    (aXW hcu i).locallyIntegrable hp
  have nEr : LocallyIntegrable (fun x => c * afg p i u Ω x)
      (volume.restrict Ω) :=
    ((aXW hu i).const_mul c).locallyIntegrable hp
  exact Poincare.Analysis.Sobolev.Weak.aaK.ae_eq hΩ nEo nEp
    nEq nEr
theorem ac4.const_smul
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : ac4 (d := d) k p u Ω) (c : ℝ) :
    ac4 (d := d) k p (fun x => c * u x) Ω := by
  induction k generalizing u with
  | zero =>
      rw [elE] at hu ⊢
      exact hu.const_mul c
  | succ k ih =>
      rw [dwp] at hu ⊢
      refine ⟨awB.const_smul hp hu.1 c, ?_⟩
      intro i
      have hae := sdq (d := d) hp hΩ hu.1 c i
      have aemn : ac4 (d := d) k p
          (fun x => c * afg p i u Ω x) Ω :=
        ih (hu.2 i)
      exact (bu0 (d := d) hp hΩ hae).mpr aemn
theorem ac4.neg
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : ac4 (d := d) k p u Ω) :
    ac4 (d := d) k p (fun x => - u x) Ω := by
  have h := ac4.const_smul (d := d) hp hΩ hu (-1)
  have hEq : (fun x => (-1 : ℝ) * u x) = (fun x => -u x) := by
    funext x; ring
  rw [hEq] at h
  exact h
theorem ac4.sub
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ}
    (hu : ac4 (d := d) k p u Ω) (hv : ac4 (d := d) k p v Ω) :
    ac4 (d := d) k p (fun x => u x - v x) Ω := by
  have hneg := ac4.neg (d := d) hp hΩ hv
  have h := ac4.add (d := d) hp hΩ hu hneg
  have hEq : (fun x => u x + -v x) = (fun x => u x - v x) := by
    funext x; ring
  rw [hEq] at h
  exact h
def avz (k : ℕ) (p : ℝ≥0∞) (u : E → ℝ) (Ω : Set E) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (k + 1),
    ∑ α : Fin j → Fin d,
      eLpNorm (aNp (d := d) p j α u Ω) p (volume.restrict Ω)
theorem aeh0
    (k : ℕ) (p : ℝ≥0∞) (u : E → ℝ) (Ω : Set E) :
    avz (d := d) k p u Ω =
      ∑ j ∈ Finset.range (k + 1),
        ∑ α : Fin j → Fin d,
          eLpNorm (aNp (d := d) p j α u Ω) p (volume.restrict Ω) := rfl
theorem kCu
    (p : ℝ≥0∞) (u : E → ℝ) (Ω : Set E) :
    avz (d := d) 0 p u Ω = eLpNorm u p (volume.restrict Ω) := by
  classical
  unfold avz
  rw [Finset.sum_range_one]
  have nCS : ∀ α : Fin 0 → Fin d, α = (fun i : Fin 0 => i.elim0) := fun α => by
    funext i; exact i.elim0
  have : Unique (Fin 0 → Fin d) :=
    { default := fun i : Fin 0 => i.elim0
      uniq := fun α => (nCS α).symm ▸ rfl }
  rw [Fintype.sum_unique
        (f := fun α : Fin 0 → Fin d =>
          eLpNorm (aNp (d := d) p 0 α u Ω) p (volume.restrict Ω))]
  simp [dmB]
theorem g9V
    {k : ℕ} {p : ℝ≥0∞} {u : E → ℝ} {Ω : Set E}
    (h : ac4 (d := d) k p u Ω) :
    avz (d := d) k p u Ω < (⊤ : ℝ≥0∞) := by
  classical
  unfold avz
  refine ENNReal.sum_lt_top.mpr ?_
  intro j hj
  refine ENNReal.sum_lt_top.mpr ?_
  intro α _
  have hj_le : j ≤ k := by
    rw [Finset.mem_range] at hj
    omega
  have fA2 : ac4 (d := d) j p u Ω := ac4.le_of_le hj_le h
  have aemo := nEl (d := d) (p := p) fA2 α
  exact aemo.eLpNorm_lt_top
theorem jaC
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    (j : ℕ) (α : Fin j → Fin d) {u v : E → ℝ}
    (huv : u =ᵐ[volume.restrict Ω] v) :
    aNp (d := d) p j α u Ω
      =ᵐ[volume.restrict Ω] aNp (d := d) p j α v Ω := by
  induction j generalizing u v with
  | zero =>
      simpa [dmB] using huv
  | succ j ih =>
      rw [cQx, cQx]
      have jbe : afg p (α 0) u Ω
          =ᵐ[volume.restrict Ω] afg p (α 0) v Ω :=
        gu8 (d := d) hp hΩ huv (α 0)
      exact ih (fun i : Fin j => α i.succ) jbe
theorem nC1
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ} (huv : u =ᵐ[volume.restrict Ω] v) :
    avz (d := d) k p u Ω = avz (d := d) k p v Ω := by
  classical
  unfold avz
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro α _
  have nB9 : aNp (d := d) p j α u Ω
      =ᵐ[volume.restrict Ω] aNp (d := d) p j α v Ω :=
    jaC (d := d) hp hΩ j α huv
  exact eLpNorm_congr_ae nB9
theorem sbI
    {j : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    (α : Fin j → Fin d) {u v : E → ℝ}
    (hu : ac4 (d := d) j p u Ω) (hv : ac4 (d := d) j p v Ω) :
    aNp (d := d) p j α (fun x => u x + v x) Ω
      =ᵐ[volume.restrict Ω]
      (fun x => aNp (d := d) p j α u Ω x +
        aNp (d := d) p j α v Ω x) := by
  induction j generalizing u v with
  | zero =>
      simp only [dmB]
      exact Filter.EventuallyEq.rfl
  | succ j ih =>
      rw [cQx, cQx, cQx]
      have jbe : afg p (α 0) (fun x => u x + v x) Ω
          =ᵐ[volume.restrict Ω]
          (fun x => afg p (α 0) u Ω x +
            afg p (α 0) v Ω x) :=
        sdp (d := d) hp hΩ hu.aDZ hv.aDZ (α 0)
      have giL : aNp (d := d) p j (fun i : Fin j => α i.succ)
            (afg p (α 0) (fun x => u x + v x) Ω) Ω
          =ᵐ[volume.restrict Ω]
          aNp (d := d) p j (fun i : Fin j => α i.succ)
            (fun x => afg p (α 0) u Ω x +
              afg p (α 0) v Ω x) Ω :=
        jaC (d := d) hp hΩ j (fun i : Fin j => α i.succ)
          jbe
      have nEs : ac4 (d := d) j p (afg p (α 0) u Ω) Ω :=
        hu.bO8 (α 0)
      have h_vW : ac4 (d := d) j p (afg p (α 0) v Ω) Ω :=
        hv.bO8 (α 0)
      have aemq := ih (α := fun i : Fin j => α i.succ) nEs h_vW
      exact giL.trans aemq
theorem sbJ
    {j : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    (α : Fin j → Fin d) {u : E → ℝ}
    (hu : ac4 (d := d) j p u Ω) (c : ℝ) :
    aNp (d := d) p j α (fun x => c * u x) Ω
      =ᵐ[volume.restrict Ω]
      (fun x => c * aNp (d := d) p j α u Ω x) := by
  induction j generalizing u with
  | zero =>
      simp only [dmB]
      exact Filter.EventuallyEq.rfl
  | succ j ih =>
      rw [cQx, cQx]
      have jbe : afg p (α 0) (fun x => c * u x) Ω
          =ᵐ[volume.restrict Ω]
          (fun x => c * afg p (α 0) u Ω x) :=
        sdq (d := d) hp hΩ hu.aDZ c (α 0)
      have giL :
          aNp (d := d) p j (fun i : Fin j => α i.succ)
              (afg p (α 0) (fun x => c * u x) Ω) Ω
          =ᵐ[volume.restrict Ω]
          aNp (d := d) p j (fun i : Fin j => α i.succ)
              (fun x => c * afg p (α 0) u Ω x) Ω :=
        jaC (d := d) hp hΩ j (fun i : Fin j => α i.succ)
          jbe
      have nEs : ac4 (d := d) j p (afg p (α 0) u Ω) Ω :=
        hu.bO8 (α 0)
      have aemr := ih (α := fun i : Fin j => α i.succ) nEs
      exact giL.trans aemr
theorem sb8
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ}
    (hu : ac4 (d := d) k p u Ω) (hv : ac4 (d := d) k p v Ω) :
    avz (d := d) k p (fun x => u x + v x) Ω ≤
      avz (d := d) k p u Ω + avz (d := d) k p v Ω := by
  classical
  unfold avz
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro j hj
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro α _
  have hj_le : j ≤ k := by
    rw [Finset.mem_range] at hj; omega
  have fA2 : ac4 (d := d) j p u Ω := ac4.le_of_le hj_le hu
  have sdr : ac4 (d := d) j p v Ω := ac4.le_of_le hj_le hv
  have aems :=
    sbI (d := d) hp hΩ α fA2 sdr
  rw [eLpNorm_congr_ae aems]
  have aemt := nEl (d := d) (p := p) fA2 α
  have aemu := nEl (d := d) (p := p) sdr α
  have adp :
      eLpNorm (fun x => aNp (d := d) p j α u Ω x +
        aNp (d := d) p j α v Ω x)
          p (volume.restrict Ω)
      ≤ eLpNorm (aNp (d := d) p j α u Ω) p (volume.restrict Ω) +
          eLpNorm (aNp (d := d) p j α v Ω) p (volume.restrict Ω) := by
    have h := eLpNorm_add_le (μ := volume.restrict Ω) (p := p)
      aemt.aestronglyMeasurable aemu.aestronglyMeasurable hp
    have hEq : (aNp (d := d) p j α u Ω +
        aNp (d := d) p j α v Ω) =
        fun x => aNp (d := d) p j α u Ω x +
          aNp (d := d) p j α v Ω x := by
      funext x
      simp [Pi.add_apply]
    rw [hEq] at h
    exact h
  exact adp
theorem sb9
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ}
    (hu : ac4 (d := d) k p u Ω) (c : ℝ) :
    avz (d := d) k p (fun x => c * u x) Ω =
      ‖c‖ₑ * avz (d := d) k p u Ω := by
  classical
  unfold avz
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro α _
  have hj_le : j ≤ k := by
    rw [Finset.mem_range] at hj; omega
  have fA2 : ac4 (d := d) j p u Ω := ac4.le_of_le hj_le hu
  have aemv :=
    sbJ (d := d) hp hΩ α fA2 c
  rw [eLpNorm_congr_ae aemv]
  have heq : (fun x => c * aNp (d := d) p j α u Ω x) =
      (c : ℝ) • aNp (d := d) p j α u Ω := by
    funext x
    simp [Pi.smul_apply, smul_eq_mul]
  rw [heq]
  rw [eLpNorm_const_smul]
theorem awB.mono_set
    {p : ℝ≥0∞} {Ω Ω' : Set E}
    (hΩ' : IsOpen Ω') (elT : Ω' ⊆ Ω)
    {u : E → ℝ} (hu : Poincare.Analysis.Sobolev.Weak.awB p u Ω) :
    Poincare.Analysis.Sobolev.Weak.awB p u Ω' := by
  refine ⟨?_, ?_⟩
  · exact hu.1.mono_measure (Measure.restrict_mono_set volume elT)
  · intro i
    obtain ⟨g, hg_memLp, cXG⟩ := hu.2 i
    refine ⟨g, ?_, ?_⟩
    · exact hg_memLp.mono_measure (Measure.restrict_mono_set volume elT)
    · exact Poincare.Analysis.Sobolev.Weak.aaK.restrict hΩ' elT cXG
theorem fKR
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω Ω' : Set E}
    (hΩ' : IsOpen Ω') (elT : Ω' ⊆ Ω)
    {u : E → ℝ} (hu : Poincare.Analysis.Sobolev.Weak.awB p u Ω) (i : Fin d) :
    afg p i u Ω
      =ᵐ[volume.restrict Ω'] afg p i u Ω' := by
  classical
  have sds : Poincare.Analysis.Sobolev.Weak.awB p u Ω' := awB.mono_set hΩ' elT hu
  have hP_Ω := aMo hu i
  have aemx := aMo sds i
  have aemy : Poincare.Analysis.Sobolev.Weak.aaK i
      (afg p i u Ω) u Ω' :=
    Poincare.Analysis.Sobolev.Weak.aaK.restrict hΩ' elT hP_Ω
  have aemz : LocallyIntegrable (afg p i u Ω)
      (volume.restrict Ω') := by
    have hmem : MeasureTheory.MemLp (afg p i u Ω) p
        (volume.restrict Ω) :=
      aXW hu i
    have hmem' : MeasureTheory.MemLp (afg p i u Ω) p
        (volume.restrict Ω') :=
      hmem.mono_measure (Measure.restrict_mono_set volume elT)
    exact hmem'.locallyIntegrable hp
  have aemA : LocallyIntegrable (afg p i u Ω')
      (volume.restrict Ω') :=
    (aXW sds i).locallyIntegrable hp
  exact Poincare.Analysis.Sobolev.Weak.aaK.ae_eq hΩ' aemy aemx
    aemz aemA
theorem ac4.mono_set
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω Ω' : Set E}
    (hΩ' : IsOpen Ω') (elT : Ω' ⊆ Ω)
    {u : E → ℝ} (hu : ac4 (d := d) k p u Ω) :
    ac4 (d := d) k p u Ω' := by
  induction k generalizing u with
  | zero =>
      rw [elE] at hu ⊢
      exact hu.mono_measure (Measure.restrict_mono_set volume elT)
  | succ k ih =>
      rw [dwp] at hu ⊢
      refine ⟨awB.mono_set hΩ' elT hu.1, ?_⟩
      intro i
      have aemB : ac4 (d := d) k p (afg p i u Ω) Ω' :=
        ih (hu.2 i)
      have hae := fKR (d := d) hp hΩ' elT hu.1 i
      exact (bu0 (d := d) hp hΩ' hae).mp aemB
theorem kCq
    {k k' : ℕ} (hk : k ≤ k') {p : ℝ≥0∞} (u : E → ℝ) (Ω : Set E) :
    avz (d := d) k p u Ω ≤ avz (d := d) k' p u Ω := by
  classical
  unfold avz
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  · intro j _ _
    exact bot_le
end Euclidean
end Sobolev
end Analysis
end Poincare
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
open Poincare.Analysis.Sobolev.Weak
namespace Poincare.Analysis.Elliptic
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
theorem saq
    {O : Set E} (hO : IsOpen O) {F : Fin d → E → ℝ} {f v : E → ℝ}
    {q : Fin d → E → ℝ}
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict O))
    (hf : MemLp f 2 (volume.restrict O))
    (heq : ∀ φ : E → ℝ, Qc ℝ (⊤ : ℕ∞) φ → Qb φ →
      tsupport φ ⊆ O →
      (∫ x in O, ∑ i, F i x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        ∫ x in O, f x * φ x)
    (hv : aLR 2 v O)
    (hq : ∀ i, MemLp (q i) 2 (volume.restrict O))
    (hwq : ∀ i, aaK i (q i) v O) :
    (∫ x in O, ∑ i, F i x * q i x) = ∫ x in O, f x * v x := by
  rcases hv with ⟨hv, w, φ, hφ, hφc, hφO, hD6, nAM⟩
  have hqeq (i : Fin d) : (fun x => w.ak8 x i) =ᵐ[volume.restrict O] q i :=
    (w.aWg i).ae_eq hO (hwq i)
      ((w.aJC i).locallyIntegrable (by norm_num))
      ((hq i).locallyIntegrable (by norm_num))
  have bgL (n : ℕ) : MemLp (φ n) 2 (volume.restrict O) :=
    ((hφ n).continuous.memLp_of_hasCompactSupport (hφc n)).restrict O
  have eIr (n : ℕ) (i : Fin d) :
      MemLp (fun x => fderiv ℝ (φ n) x (EuclideanSpace.single i 1))
        2 (volume.restrict O) := by
    have hdφ := ((hφ n).fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply
      (contDiff_const (c := EuclideanSpace.single i (1 : ℝ)))
    exact (hdφ.continuous.memLp_of_hasCompactSupport
      ((hφc n).fderiv_apply (𝕜 := ℝ) _)).restrict O
  have hlim (i : Fin d) : Tendsto
      (fun n => ∫ x in O, F i x * fderiv ℝ (φ n) x (EuclideanSpace.single i 1))
      atTop (𝓝 (∫ x in O, F i x * q i x)) := by
    have ht := kBK (hF i)
      (w.aJC i) (fun n => eIr n i) (nAM i)
    have he : (∫ x in O, F i x * w.ak8 x i) = ∫ x in O, F i x * q i x := by
      apply integral_congr_ae
      filter_upwards [hqeq i] with x hx
      rw [hx]
    rwa [he] at ht
  have hleft : Tendsto
      (fun n => ∫ x in O, ∑ i, F i x * fderiv ℝ (φ n) x (EuclideanSpace.single i 1))
      atTop (𝓝 (∫ x in O, ∑ i, F i x * q i x)) := by
    have eYe : (∫ x in O, ∑ i, F i x * q i x) =
        ∑ i, ∫ x in O, F i x * q i x := by
      simpa using integral_finsetSum Finset.univ
        (fun i _ => (hF i).integrable_mul (hq i))
    rw [eYe]
    convert tendsto_finsetSum Finset.univ (fun i _ => hlim i) using 1
    ext n
    simpa using integral_finsetSum Finset.univ
      (fun i _ => (hF i).integrable_mul (eIr n i))
  have hright := kBK hf hv.1 bgL hD6
  exact tendsto_nhds_unique hleft (by
    simpa only [heq _ (hφ _) (hφc _) (hφO _)] using hright)
theorem ad6f
    {O : Set E} (hO : IsOpen O) {F : Fin d → E → ℝ} {f v : E → ℝ}
    {q : Fin d → E → ℝ}
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict O))
    (hf : MemLp f 2 (volume.restrict O))
    (heq : ∀ φ : E → ℝ, Qc ℝ (⊤ : ℕ∞) φ → Qb φ →
      tsupport φ ⊆ O →
      (∫ x in O, ∑ i, F i x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        ∫ x in O, f x * φ x)
    (hv : MemLp v 2 (volume.restrict O))
    (hq : ∀ i, MemLp (q i) 2 (volume.restrict O))
    (hwq : ∀ i, aaK i (q i) v O)
    (hvc : Qb v) (hvO : tsupport v ⊆ O) :
    (∫ x in O, ∑ i, F i x * q i x) = ∫ x in O, f x * v x := by
  have hv1 : awB 2 v O := ⟨hv, fun i => ⟨q i, hq i, hwq i⟩⟩
  have hv0 : aLR 2 v O := by
    simpa using ji5 hO
      (p := (2 : ℝ)) (by norm_num) (by simpa using hv1) hvc hvO
  exact saq hO hF hf heq hv0 hq hwq
end Poincare.Analysis.Elliptic
end
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ContDiff
namespace Poincare.Analysis.bkf
private noncomputable def e7V (m : ℕ) (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ z, z ^ m * f (p.2 + p.1 * z) ∂gaussianReal 0 1
private theorem jcB (m : ℕ) :
    Integrable (fun z : ℝ ↦ |z| ^ m) (gaussianReal 0 1) := by
  by_cases hm : m = 0
  · simp [hm]
  · simpa only [id_eq, Real.norm_eq_abs] using
      (memLp_id_gaussianReal (μ := 0) (v := 1) m).integrable_norm_pow (by positivity)
private theorem sjo {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : Qw L f) (m : ℕ) (p : ℝ × ℝ) :
    Integrable (fun z ↦ z ^ m * f (p.2 + p.1 * z)) (gaussianReal 0 1) := by
  apply (((jcB m).mul_const |f p.2|).add
    ((jcB (m + 1)).const_mul ((L : ℝ) * |p.1|))).mono'
      (continuous_id.pow m |>.mul (hf.continuous.comp (by fun_prop))).aestronglyMeasurable
  filter_upwards [] with z
  have h := hf.dist_le_mul (p.2 + p.1 * z) p.2
  simp only [Real.dist_eq, add_sub_cancel_left, abs_mul] at h
  have htri := abs_add_le (f p.2) (f (p.2 + p.1 * z) - f p.2)
  simp only [add_sub_cancel] at htri
  simp only [Pi.add_apply, Real.norm_eq_abs, Pi.mul_apply, Pi.pow_apply,
    Function.comp_apply, id_eq, abs_mul, abs_pow]
  calc
    _ ≤ |z| ^ m * (|f p.2| + (L : ℝ) * (|p.1| * |z|)) :=
      mul_le_mul_of_nonneg_left (htri.trans (add_le_add_right h _)) (by positivity)
    _ = _ := by rw [pow_succ]; ring
private theorem kD7 {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : Qw L f) (m : ℕ) (p : ℝ × ℝ) :
    Integrable (fun z ↦ z ^ m * deriv f (p.2 + p.1 * z)) (gaussianReal 0 1) := by
  apply ((jcB m).mul_const (L : ℝ)).mono'
    ((measurable_id.pow_const m).mul ((measurable_deriv f).comp (by fun_prop))).aestronglyMeasurable
  filter_upwards [] with z
  simp only [Real.norm_eq_abs, Pi.mul_apply, Function.comp_apply, id_eq, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (norm_deriv_le_of_lipschitz hf) (by positivity)
private theorem sjp {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : Qw L f) (hdf : Differentiable ℝ f) (m : ℕ) (p : ℝ × ℝ) :
    Qx (e7V m f)
      (e7V (m + 1) (deriv f) p • ContinuousLinearMap.fst ℝ ℝ ℝ +
        e7V m (deriv f) p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  let F' (q : ℝ × ℝ) (z : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
    (z ^ (m + 1) * deriv f (q.2 + q.1 * z)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (z ^ m * deriv f (q.2 + q.1 * z)) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hi (q : ℝ × ℝ) : Integrable (F' q) (gaussianReal 0 1) := by
    exact ((kD7 hf (m + 1) q).smul_const
      (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
        ((kD7 hf m q).smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := gaussianReal 0 1) (s := Set.univ)
    (F := fun q z ↦ z ^ m * f (q.2 + q.1 * z)) (F' := F') (x₀ := p)
    (bound := fun z : ℝ ↦ |z| ^ (m + 1) * (L : ℝ) + |z| ^ m * (L : ℝ))
    univ_mem ?_ (sjo hf m p) (hi p).aestronglyMeasurable
    ?_ ?_ ?_
  · convert! h using 1
    simp only [F', integral_add
      ((kD7 hf (m + 1) p).smul_const _)
      ((kD7 hf m p).smul_const _), integral_smul_const,
      e7V]
  · exact Eventually.of_forall fun q ↦ (sjo hf m q).aestronglyMeasurable
  · filter_upwards [] with z
    intro q _
    dsimp only [F']
    apply (norm_add_le _ _).trans
    simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow,
      ContinuousLinearMap.norm_fst, ContinuousLinearMap.norm_snd, mul_one]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (norm_deriv_le_of_lipschitz hf) (by positivity))
      (mul_le_mul_of_nonneg_left (norm_deriv_le_of_lipschitz hf) (by positivity))
  · exact ((jcB (m + 1)).mul_const _).add
      ((jcB m).mul_const _)
  · filter_upwards [] with z
    intro q _
    have hd := (hdf _).hasDerivAt.comp_hasFDerivAt q
      ((hasFDerivAt_snd (𝕜 := ℝ)).add ((hasFDerivAt_fst (𝕜 := ℝ)).mul_const z))
    convert! hd.const_mul (z ^ m) using 1
    apply ContinuousLinearMap.ext
    intro v
    change z ^ (m + 1) * deriv f (q.2 + q.1 * z) * v.1 +
        z ^ m * deriv f (q.2 + q.1 * z) * v.2 =
      z ^ m * (deriv f (q.2 + q.1 * z) * (v.2 + z * v.1))
    rw [pow_succ]
    ring
private theorem aeMl (m : ℕ) (f : ℝ → ℝ)
    (hD : ∀ k : ℕ, Differentiable ℝ (deriv^[k] f))
    (hL : ∀ k : ℕ, ∃ C : ℝ≥0, Qw C (deriv^[k] f)) :
    Qc ℝ ∞ (e7V m f) := by
  have hn (n : ℕ) : ∀ (m : ℕ) (f : ℝ → ℝ),
      (∀ k : ℕ, Differentiable ℝ (deriv^[k] f)) →
      (∀ k : ℕ, ∃ C : ℝ≥0, Qw C (deriv^[k] f)) →
      Qc ℝ n (e7V m f) := by
    induction n with
    | zero =>
      intro m f hD hL
      obtain ⟨C, hC⟩ := hL 0
      apply contDiff_zero.mpr
      exact Differentiable.continuous
        (fun p ↦ (sjp hC (hD 0) m p).differentiableAt)
    | succ n ih =>
      intro m f hD hL
      obtain ⟨C, hC⟩ := hL 0
      have hD' : ∀ k : ℕ, Differentiable ℝ (deriv^[k] (deriv f)) := by
        intro k
        simpa only [Function.iterate_succ_apply] using hD (k + 1)
      have hL' : ∀ k : ℕ, ∃ C : ℝ≥0, Qw C (deriv^[k] (deriv f)) := by
        intro k
        simpa only [Function.iterate_succ_apply] using hL (k + 1)
      rw [Nat.cast_add, Nat.cast_one]
      apply contDiff_succ_iff_hasFDerivAt.mpr
      refine ⟨fun p ↦ e7V (m + 1) (deriv f) p • ContinuousLinearMap.fst ℝ ℝ ℝ +
        e7V m (deriv f) p • ContinuousLinearMap.snd ℝ ℝ ℝ, ?_, ?_⟩
      · exact ((ih (m + 1) (deriv f) hD' hL').smul contDiff_const).add
          ((ih m (deriv f) hD' hL').smul contDiff_const)
      · exact sjp hC (hD 0) m
  exact contDiff_infty.mpr fun n ↦ hn n m f hD hL
theorem th0 {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : Qw L f) (hdf : Differentiable ℝ f) :
    Qf ℝ ∞ (fun p : ℝ × ℝ ↦ aYH f p.1 p.2)
      {p : ℝ × ℝ | 0 < p.1} := by
  intro p hp
  have hp0 : 0 < p.1 := hp
  have hh : 0 < p.1 / 2 := by positivity
  have hg : Qc ℝ ∞ (e7V 0 (aYH f (p.1 / 2))) := by
    apply aeMl
    · intro k
      exact ((kSy hf hdf hh).iterate_deriv k).differentiable (by simp)
    · exact fun k ↦ aeMc k hf hdf hh
  have u7 : Qz ℝ ∞
      (fun q : ℝ × ℝ ↦ (Real.sqrt (2 * (q.1 - p.1 / 2)), q.2)) p := by
    apply ContDiffAt.prodMk
    · apply ContDiffAt.sqrt
      · fun_prop
      · nlinarith
    · fun_prop
  have hc := hg.contDiffAt.comp p u7
  apply ContDiffAt.contDiffWithinAt
  apply hc.congr_of_eventuallyEq
  have he : ∀ᶠ q : ℝ × ℝ in 𝓝 p, p.1 / 2 < q.1 :=
    (continuous_fst.tendsto p).eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [he] with q hq
  change aYH f q.1 q.2 =
    ∫ z, z ^ 0 * aYH f (p.1 / 2)
      (q.2 + Real.sqrt (2 * (q.1 - p.1 / 2)) * z) ∂gaussianReal 0 1
  simp only [pow_zero, one_mul]
  change aYH f q.1 q.2 =
    aYH (aYH f (p.1 / 2)) (q.1 - p.1 / 2) q.2
  rw [nII hf (by linarith) hh.le, sub_add_cancel]
end Poincare.Analysis.bkf
end
section
set_option autoImplicit true
noncomputable section
open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal
namespace Poincare.ODE.aOT
variable {E : Type*} [Qd E] [Qk ℝ E] [Qq E]
section jcq
variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}
theorem aeF4
    (hΦ : bZm f t₀ x₀ r tmin tmax Φ)
    (bl0 : Qf ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hsub : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax)
    (aEJ : ∀ τ ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f τ) (Φ ⟨x₀, τ⟩)‖ ≤ M)
    (hr : 0 < r)
    {t : ℝ} (ht : t ∈ Ioo (t₀ - T) (t₀ + T)) :
    Qx Φ
      (((cFM (f := f) (α := fun s => Φ ⟨x₀, s⟩) (t₀ := t₀)
            hT hM hMT
            ((hΦ.fBl bl0 x₀
              (Metric.mem_closedBall_self (le_of_lt (by exact_mod_cast hr)))).mono hsub)
            aEJ (Ioo_subset_Icc_self ht))).coprod
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (f t (Φ ⟨x₀, t⟩))))
      (x₀, t) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have fBy : x₀ ∈ closedBall x₀ r := Metric.mem_closedBall_self (le_of_lt hr')
  set arH :=
    (hΦ.fBl bl0 x₀ fBy).mono hsub with aeHz
  have eGr : t ∈ Icc (t₀ - T) (t₀ + T) := Ioo_subset_Icc_self ht
  set dwD := cFM (f := f) (α := fun s => Φ ⟨x₀, s⟩) (t₀ := t₀)
    hT hM hMT arH aEJ eGr with aeHA
  have aeHB :=
    aeHC hΦ bl0 hT hM hMT hsub aEJ hr eGr
  set aeHD : ℝ →L[ℝ] E :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (f t (Φ ⟨x₀, t⟩)) with aeHE
  set sib : (E × ℝ) →L[ℝ] E := dwD.coprod aeHD with aeHF
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set c2 : ℝ := c / 2 with aeHG
  have kDQ : 0 < c2 := by positivity
  have aeHH : ContinuousAt (uncurry f) (t, Φ ⟨x₀, t⟩) :=
    bl0.continuousOn.continuousAt (IsOpen.mem_nhds isOpen_univ (mem_univ _))
  rcases Metric.continuousAt_iff.mp aeHH c2 kDQ with ⟨η_f, afKp, hη_f⟩
  have sic : ContinuousWithinAt Φ
      (closedBall x₀ r ×ˢ Icc tmin tmax) (x₀, t) := by
    apply hΦ.continuousOn
    exact ⟨fBy, hsub eGr⟩
  rw [Metric.continuousWithinAt_iff] at sic
  set e7T : ℝ := η_f / 2 with afKq
  have sie : 0 < e7T := by positivity
  have aeHJ : e7T < η_f := by linarith
  rcases sic e7T sie with ⟨ρ₀, aeHK, aeHL⟩
  set bHr : ℝ := min ((t - (t₀ - T)) / 2) (((t₀ + T) - t) / 2) with afKr
  have kDR : 0 < bHr := by
    refine lt_min ?_ ?_
    · have h : 0 < t - (t₀ - T) := by linarith [ht.1]
      linarith
    · have h : 0 < (t₀ + T) - t := by linarith [ht.2]
      linarith
  have aeHM : t₀ - T ≤ t - bHr := by
    have h1 : bHr ≤ (t - (t₀ - T)) / 2 := min_le_left _ _
    linarith
  have aeHN : t + bHr ≤ t₀ + T := by
    have h1 : bHr ≤ ((t₀ + T) - t) / 2 := min_le_right _ _
    linarith
  have sif := (hasFDerivAt_iff_isLittleO_nhds_zero.mp aeHB)
  rw [Asymptotics.isLittleO_iff] at sif
  have aeHO := sif kDQ
  rcases Filter.eventually_iff_exists_mem.mp aeHO with ⟨aeHP, aeHQ, aeHR⟩
  rcases Metric.mem_nhds_iff.mp aeHQ with ⟨ρ_s, aeHS, aeHT⟩
  set ρ : ℝ := min (min ((r : ℝ)) ρ_s) (min (min bHr ρ₀) e7T) with seG
  have giT : 0 < ρ := by
    refine lt_min (lt_min hr' aeHS) (lt_min (lt_min kDR aeHK) sie)
  refine Filter.eventually_iff_exists_mem.mpr
    ⟨Metric.ball (0 : E × ℝ) ρ, Metric.ball_mem_nhds _ giT, fun p hp => ?_⟩
  rw [mem_ball_zero_iff] at hp
  rcases p with ⟨δ, s⟩
  have nH1 : ‖(δ, s)‖ < ρ := hp
  rw [Prod.norm_def] at nH1
  have nH2 : ‖δ‖ < ρ := lt_of_le_of_lt (le_max_left _ _) nH1
  have aeHU : ‖s‖ < ρ := lt_of_le_of_lt (le_max_right _ _) nH1
  have hs_abs : |s| < ρ := aeHU
  have aeHV : ‖δ‖ < (r : ℝ) :=
    lt_of_lt_of_le nH2 (le_trans (min_le_left _ _) (min_le_left _ _))
  have aeHW : ‖δ‖ < ρ_s :=
    lt_of_lt_of_le nH2 (le_trans (min_le_left _ _) (min_le_right _ _))
  have kDS : |s| < bHr :=
    lt_of_lt_of_le hs_abs (le_trans (min_le_right _ _) (le_trans (min_le_left _ _)
      (min_le_left _ _)))
  have aeHX : ‖δ‖ < ρ₀ :=
    lt_of_lt_of_le nH2 (le_trans (min_le_right _ _) (le_trans (min_le_left _ _)
      (min_le_right _ _)))
  have aeHY : |s| < ρ₀ :=
    lt_of_lt_of_le hs_abs (le_trans (min_le_right _ _) (le_trans (min_le_left _ _)
      (min_le_right _ _)))
  have aeHZ : |s| < e7T :=
    lt_of_lt_of_le hs_abs (le_trans (min_le_right _ _) (min_le_right _ _))
  have kCk : x₀ + δ ∈ closedBall x₀ r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact le_of_lt aeHV
  have aeH0 : Icc (t - bHr) (t + bHr) ⊆ Icc (t₀ - T) (t₀ + T) := by
    intro u hu
    exact ⟨aeHM.trans hu.1, hu.2.trans aeHN⟩
  have nH3 : Icc (t - bHr) (t + bHr) ⊆ Icc tmin tmax := aeH0.trans hsub
  have afKs : t + s ∈ Icc (t - bHr) (t + bHr) := by
    refine ⟨?_, ?_⟩
    · have hs_ge : -(|s|) ≤ s := neg_abs_le _
      linarith [kDS]
    · have hs_le : s ≤ |s| := le_abs_self _
      linarith [kDS]
  have afKt : t ∈ Icc (t - bHr) (t + bHr) := by
    refine ⟨?_, ?_⟩ <;> linarith [kDR]
  set α : ℝ → E := fun u => Φ ⟨x₀ + δ, u⟩ with cXK
  have aeH1 : ∀ u ∈ Icc (t - bHr) (t + bHr),
      Jb α (f u (α u)) (Icc (t - bHr) (t + bHr)) u := by
    intro u hu
    have aeH2 : u ∈ Icc tmin tmax := nH3 hu
    exact (hΦ.hasDerivWithinAt (x₀ + δ) kCk u aeH2).mono nH3
  set v₀ : E := f t (Φ ⟨x₀, t⟩) with aeDu
  set g : ℝ → E := fun u => α u - (u - t) • v₀ with hg_def
  have jb7 : ∀ u ∈ Icc (t - bHr) (t + bHr),
      Jb g (f u (α u) - v₀) (Icc (t - bHr) (t + bHr)) u := by
    intro u hu
    have aeH3 :
        Jb (fun u : ℝ => (u - t) • v₀) v₀
          (Icc (t - bHr) (t + bHr)) u := by
      have h_lin : Jb (fun u : ℝ => u - t) (1 : ℝ)
          (Icc (t - bHr) (t + bHr)) u := by
        have hid : Qn (fun u : ℝ => u - t) ((1 : ℝ) - 0) u :=
          (hasDerivAt_id' u).sub (hasDerivAt_const u t)
        rw [sub_zero] at hid
        exact hid.hasDerivWithinAt
      have hsmul := h_lin.smul_const v₀
      simpa using hsmul
    exact (aeH1 u hu).sub aeH3
  set cqz : ℝ := min t (t + s) with aeH4
  set cjT : ℝ := max t (t + s) with aeH5
  have aeH6 : cqz ≤ t := min_le_left _ _
  have aeH7 : t ≤ cjT := le_max_left _ _
  have afKu : cqz ≤ t + s := min_le_right _ _
  have afKv : t + s ≤ cjT := le_max_right _ _
  have aeH8 : cqz ≤ cjT := aeH6.trans aeH7
  have aeH9 : t - bHr ≤ cqz := by
    rw [aeH4, le_min_iff]
    refine ⟨by linarith [kDR], ?_⟩
    have hs_ge : -(|s|) ≤ s := neg_abs_le _
    linarith [kDS]
  have aeIa : cjT ≤ t + bHr := by
    rw [aeH5, max_le_iff]
    refine ⟨by linarith [kDR], ?_⟩
    have hs_le : s ≤ |s| := le_abs_self _
    linarith [kDS]
  have gjs : Icc cqz cjT ⊆ Icc (t - bHr) (t + bHr) := by
    intro u hu
    exact ⟨aeH9.trans hu.1, hu.2.trans aeIa⟩
  have sii : ∀ u ∈ Icc cqz cjT, |u - t| ≤ |s| := by
    intro u hu
    rcases le_or_gt 0 s with e7q | jcr
    · have hlo : cqz = t := min_eq_left (by linarith)
      have hhi : cjT = t + s := max_eq_right (by linarith)
      rw [hlo, hhi] at hu
      have h1 : t ≤ u := hu.1
      have h2 : u ≤ t + s := hu.2
      have h3 : 0 ≤ u - t := by linarith
      have h4 : u - t ≤ s := by linarith
      rw [abs_of_nonneg h3]
      have nH4 : |s| = s := abs_of_nonneg e7q
      rw [nH4]; exact h4
    · have hlo : cqz = t + s := min_eq_right (by linarith)
      have hhi : cjT = t := max_eq_left (by linarith)
      rw [hlo, hhi] at hu
      have h1 : t + s ≤ u := hu.1
      have h2 : u ≤ t := hu.2
      have h3 : u - t ≤ 0 := by linarith
      have h4 : -(u - t) ≤ -s := by linarith
      rw [abs_of_nonpos h3]
      have nH4 : |s| = -s := abs_of_neg jcr
      rw [nH4]; exact h4
  have aeIb : ∀ u ∈ Icc cqz cjT,
      dist ((x₀ + δ, u) : E × ℝ) (x₀, t) < ρ₀ := by
    intro u hu
    rw [Prod.dist_eq]
    have h1 : dist (x₀ + δ) x₀ = ‖δ‖ := by
      rw [dist_eq_norm, add_sub_cancel_left]
    have h2 : dist u t = |u - t| := Real.dist_eq u t
    rw [h1, h2]
    have h3 : ‖δ‖ < ρ₀ := aeHX
    have h4 : |u - t| < ρ₀ := lt_of_le_of_lt (sii u hu) aeHY
    exact max_lt h3 h4
  have aeIc : ∀ u ∈ Icc cqz cjT,
      dist (α u) (Φ ⟨x₀, t⟩) < e7T := by
    intro u hu
    have aeId : (x₀ + δ, u) ∈ closedBall x₀ r ×ˢ Icc tmin tmax := by
      refine ⟨kCk, ?_⟩
      exact nH3 (gjs hu)
    exact aeHL aeId (aeIb u hu)
  have aeIe : ∀ u ∈ Icc cqz cjT,
      dist ((u, α u) : ℝ × E) (t, Φ ⟨x₀, t⟩) < η_f := by
    intro u hu
    rw [Prod.dist_eq]
    have h1 : dist u t = |u - t| := Real.dist_eq u t
    rw [h1]
    have jdI : |u - t| < e7T := by
      have h_le : |u - t| ≤ |s| := sii u hu
      exact lt_of_le_of_lt h_le aeHZ
    have h2 : dist (α u) (Φ ⟨x₀, t⟩) < e7T := aeIc u hu
    have h3 : max (|u - t|) (dist (α u) (Φ ⟨x₀, t⟩)) < e7T := max_lt jdI h2
    exact lt_trans h3 aeHJ
  have aeIf : ∀ u ∈ Icc cqz cjT, ‖f u (α u) - v₀‖ ≤ c2 := by
    intro u hu
    have hd := aeIe u hu
    have h := hη_f hd
    rw [dist_eq_norm] at h
    change ‖f u (α u) - v₀‖ ≤ c2
    exact le_of_lt h
  have aeIg : ∀ u ∈ Icc cqz cjT,
      Jb g (f u (α u) - v₀) (Icc cqz cjT) u := fun u hu =>
    (jb7 u (gjs hu)).mono gjs
  have aeIh : ∀ u ∈ Ico cqz cjT, ‖f u (α u) - v₀‖ ≤ c2 := fun u hu =>
    aeIf u ⟨hu.1, le_of_lt hu.2⟩
  have jb1 :=
    norm_image_sub_le_of_norm_deriv_le_segment' (f := g)
      (f' := fun u => f u (α u) - v₀) (C := c2) (a := cqz) (b := cjT)
      aeIg aeIh cjT (right_mem_Icc.mpr aeH8)
  have afKw : cjT - cqz = |s| := by
    rcases le_or_gt 0 s with e7q | jcr
    · have hlo : cqz = t := min_eq_left (by linarith)
      have hhi : cjT = t + s := max_eq_right (by linarith)
      rw [hlo, hhi]
      rw [abs_of_nonneg e7q]; ring
    · have hlo : cqz = t + s := min_eq_right (by linarith)
      have hhi : cjT = t := max_eq_left (by linarith)
      rw [hlo, hhi]
      rw [abs_of_neg jcr]; ring
  have aeIi : ‖α (t + s) - α t - s • v₀‖ ≤ c2 * |s| := by
    rcases le_or_gt 0 s with e7q | jcr
    · have hlo : cqz = t := min_eq_left (by linarith)
      have hhi : cjT = t + s := max_eq_right (by linarith)
      have gjw : ‖g (t + s) - g t‖ ≤ c2 * (t + s - t) := by
        have := jb1
        rw [hlo, hhi] at this
        exact this
      have cXI : g (t + s) - g t = α (t + s) - α t - s • v₀ := by
        change (α (t + s) - (t + s - t) • v₀) - (α t - (t - t) • v₀)
            = α (t + s) - α t - s • v₀
        have h1 : t + s - t = s := by ring
        have h2 : t - t = (0 : ℝ) := by ring
        rw [h1, h2]; simp; abel
      rw [cXI] at gjw
      have hs_eq : t + s - t = s := by ring
      rw [hs_eq] at gjw
      rw [abs_of_nonneg e7q]; exact gjw
    · have hlo : cqz = t + s := min_eq_right (by linarith)
      have hhi : cjT = t := max_eq_left (by linarith)
      have gjw : ‖g t - g (t + s)‖ ≤ c2 * (t - (t + s)) := by
        have := jb1
        rw [hlo, hhi] at this
        exact this
      have cXI : g t - g (t + s) = -(α (t + s) - α t - s • v₀) := by
        change (α t - (t - t) • v₀) - (α (t + s) - (t + s - t) • v₀)
            = -(α (t + s) - α t - s • v₀)
        have h1 : t - t = (0 : ℝ) := by ring
        have h2 : t + s - t = s := by ring
        rw [h1, h2]
        simp
        abel
      rw [cXI, norm_neg] at gjw
      have hs_eq : t - (t + s) = -s := by ring
      rw [hs_eq] at gjw
      rw [abs_of_neg jcr]; exact gjw
  have aeIj : ‖Φ ⟨x₀ + δ, t⟩ - Φ ⟨x₀, t⟩ - dwD δ‖ ≤ c2 * ‖δ‖ := by
    have aeIk : δ ∈ aeHP :=
      aeHT (by rw [mem_ball_zero_iff]; exact aeHW)
    have h := aeHR δ aeIk
    exact h
  have aeIl :
      ‖Φ ⟨x₀ + δ, t + s⟩ - Φ ⟨x₀, t⟩ - dwD δ - s • v₀‖
        ≤ c2 * ‖δ‖ + c2 * |s| := by
    have h_decomp :
        Φ ⟨x₀ + δ, t + s⟩ - Φ ⟨x₀, t⟩ - dwD δ - s • v₀
          = (α (t + s) - α t - s • v₀) + (Φ ⟨x₀ + δ, t⟩ - Φ ⟨x₀, t⟩ - dwD δ) := by
      change Φ ⟨x₀ + δ, t + s⟩ - Φ ⟨x₀, t⟩ - dwD δ - s • v₀
          = (Φ ⟨x₀ + δ, t + s⟩ - Φ ⟨x₀ + δ, t⟩ - s • v₀)
            + (Φ ⟨x₀ + δ, t⟩ - Φ ⟨x₀, t⟩ - dwD δ)
      abel
    rw [h_decomp]
    have hnorm := norm_add_le (α (t + s) - α t - s • v₀)
      (Φ ⟨x₀ + δ, t⟩ - Φ ⟨x₀, t⟩ - dwD δ)
    have elB : c2 * |s| + c2 * ‖δ‖ ≤ c2 * ‖δ‖ + c2 * |s| := by linarith
    linarith [hnorm, aeIi, aeIj]
  have sij : ‖(δ, s)‖ = max ‖δ‖ |s| := by
    rw [Prod.norm_def]
    rfl
  have aeIm : ‖δ‖ ≤ ‖(δ, s)‖ := by rw [sij]; exact le_max_left _ _
  have aeIn : |s| ≤ ‖(δ, s)‖ := by rw [sij]; exact le_max_right _ _
  have h_final : c2 * ‖δ‖ + c2 * |s| ≤ c * ‖(δ, s)‖ := by
    have hsum : c2 * ‖δ‖ + c2 * |s| ≤ c2 * ‖(δ, s)‖ + c2 * ‖(δ, s)‖ := by
      have h1 : c2 * ‖δ‖ ≤ c2 * ‖(δ, s)‖ :=
        mul_le_mul_of_nonneg_left aeIm (le_of_lt kDQ)
      have h2 : c2 * |s| ≤ c2 * ‖(δ, s)‖ :=
        mul_le_mul_of_nonneg_left aeIn (le_of_lt kDQ)
      linarith
    have hkey : c2 * ‖(δ, s)‖ + c2 * ‖(δ, s)‖ = c * ‖(δ, s)‖ := by
      rw [aeHG]; ring
    linarith
  have aeIo : sib (δ, s) = dwD δ + s • v₀ := by
    rw [aeHF, aeHE]
    simp [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply]
  have aeIp :
      Φ ((x₀, t) + (δ, s)) - Φ (x₀, t) - sib (δ, s)
        = Φ ⟨x₀ + δ, t + s⟩ - Φ ⟨x₀, t⟩ - dwD δ - s • v₀ := by
    rw [aeIo]
    change Φ ⟨x₀ + δ, t + s⟩ - Φ ⟨x₀, t⟩ - (dwD δ + s • v₀) = _
    abel
  rw [aeIp]
  exact le_trans aeIl h_final
end jcq
end Poincare.ODE.aOT
end
end
section
set_option autoImplicit true
noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace Poincare.acI.Interior
variable {ι F : Type*} [Fintype ι] [DecidableEq ι]
  [Qd F] [Qk ℝ F]
def a8R
    (a : Qa ℝ ι →L[ℝ] Qa ℝ ι) : Matrix ι ι ℝ :=
  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm a
@[simp]
theorem toEuclideanCLM_coefficientMatrix
    (a : Qa ℝ ι →L[ℝ] Qa ℝ ι) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (a8R a) = a :=
  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).apply_symm_apply a
@[simp]
theorem kSC
    (a : Qa ℝ ι →L[ℝ] Qa ℝ ι) (i j : ι) :
    a8R a i j =
      inner ℝ (EuclideanSpace.basisFun ι ℝ i) (a (EuclideanSpace.basisFun ι ℝ j)) := by
  exact LinearMap.toMatrixOrthonormal_apply_apply
    (EuclideanSpace.basisFun ι ℝ) a.toLinearMap i j
theorem adVg
    (a : Qa ℝ ι →L[ℝ] Qa ℝ ι)
    (ha : ∀ v w, inner ℝ (a v) w = inner ℝ v (a w)) :
    (a8R a).IsHermitian := by
  apply Matrix.isSymmetric_toEuclideanLin_iff.mp
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    toEuclideanCLM_coefficientMatrix]
  exact ha
theorem kSH
    (a : Qa ℝ ι →L[ℝ] Qa ℝ ι)
    (ha : ∀ v w, inner ℝ (a v) w = inner ℝ v (a w))
    {lam : ℝ} (aq3 : 0 < lam)
    (hell : ∀ v, lam * ‖v‖ ^ 2 ≤ inner ℝ v (a v)) :
    (a8R a).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (adVg a ha)
  intro x hx
  let v : Qa ℝ ι := WithLp.toLp 2 x
  have hv : v ≠ 0 := by simpa [v] using hx
  have hpos : 0 < inner ℝ v (a v) :=
    (mul_pos aq3 (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hell v)
  rw [← toEuclideanCLM_coefficientMatrix a, Matrix.inner_toEuclideanCLM] at hpos
  simpa [v] using hpos
theorem jmC
    (a : Qa ℝ ι →L[ℝ] Qa ℝ ι)
    (D : Qa ℝ ι →L[ℝ] Qa ℝ ι →L[ℝ] F) :
    Kernel.a0t (a8R a) D =
      ∑ i : ι, ∑ j : ι,
        inner ℝ (EuclideanSpace.basisFun ι ℝ i)
          (a (EuclideanSpace.basisFun ι ℝ j)) •
        D (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j) := by
  simp [Kernel.a0t]
@[simp]
theorem adVh
    (a b : Qa ℝ ι →L[ℝ] Qa ℝ ι) :
    a8R (a - b) = a8R a - a8R b :=
  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm.map_sub a b
theorem adUq
    {a : Qa ℝ ι → Qa ℝ ι →L[ℝ] Qa ℝ ι}
    {D : Qa ℝ ι →L[ℝ] Qa ℝ ι →L[ℝ] F}
    {H M α : ℝ} (hH : 0 ≤ H) {x y : Qa ℝ ι}
    (ha : ‖a y - a x‖ ≤ H * ‖y - x‖ ^ α) (hD : ‖D‖ ≤ M) :
    ‖Kernel.a0t (a8R (a y) - a8R (a x)) D‖ ≤
      ((Fintype.card ι : ℝ) ^ 2 * H * M) * ‖y - x‖ ^ α := by
  rw [← adVh, jmC]
  exact adUs hH ha hD
theorem n7Y
    (a : Qa ℝ ι →L[ℝ] Qa ℝ ι)
    (ha : ∀ v w, inner ℝ (a v) w = inner ℝ v (a w))
    {lam upper : ℝ} (aq3 : 0 < lam) (j4 : 0 ≤ upper)
    (hell : ∀ v, lam * ‖v‖ ^ 2 ≤ inner ℝ v (a v))
    (hbound : ∀ v, inner ℝ v (a v) ≤ upper * ‖v‖ ^ 2) :
    ‖a‖ ≤ upper := by
  let A := a8R a
  have hA : A.PosDef := kSH a ha aq3 hell
  let L := Kernel.bHo A hA
  have hL (v : Qa ℝ ι) : ‖L v‖ ≤ Real.sqrt upper * ‖v‖ := by
    apply Kernel.r6A A hA j4
    simpa only [A, toEuclideanCLM_coefficientMatrix] using hbound
  have hLL (v : Qa ℝ ι) : L (L v) = a v := by
    simpa only [A, toEuclideanCLM_coefficientMatrix] using Kernel.nyH A hA v
  apply a.opNorm_le_bound j4
  intro v
  calc
    ‖a v‖ = ‖L (L v)‖ := congrArg norm (hLL v).symm
    _ ≤ Real.sqrt upper * ‖L v‖ := hL _
    _ ≤ Real.sqrt upper * (Real.sqrt upper * ‖v‖) :=
      mul_le_mul_of_nonneg_left (hL v) (Real.sqrt_nonneg _)
    _ = upper * ‖v‖ := by rw [← mul_assoc, Real.mul_self_sqrt j4]
end Poincare.acI.Interior
end
end
section
open MeasureTheory Set
open scoped NNReal
namespace Poincare.acI.Interior.Kernel
variable {V F : Type*}
  [Qd V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
  [Qd F] [Qk ℝ F] [Qq F]
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [Nontrivial V] [Qq F] in
theorem adVT
    {α : ℝ≥0} {K t : ℝ} (ht : 0 < t) {f : V → F}
    (hf : ∀ y, ‖f y‖ ≤ K * ‖y‖ ^ (α : ℝ)) (v w y : V) :
    ‖aYF t v w y • f y‖ ≤ ‖v‖ * ‖w‖ * K * dwa α t y := by
  calc
    ‖aYF t v w y • f y‖ = ‖aYF t v w y‖ * ‖f y‖ := norm_smul _ _
    _ ≤ ‖aYF t v w y‖ * (K * ‖y‖ ^ (α : ℝ)) :=
      mul_le_mul_of_nonneg_left (hf y) (norm_nonneg _)
    _ = K * (‖aYF t v w y‖ * ‖y‖ ^ (α : ℝ)) := by ring
    _ ≤ K * (‖v‖ * ‖w‖ * dwa α t y) := by
      by_cases hK : 0 ≤ K
      · exact mul_le_mul_of_nonneg_left (r6S α ht v w y) hK
      · have atw : K * ‖y‖ ^ (α : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hK)
            (Real.rpow_nonneg (norm_nonneg _) _)
        have hy : ‖y‖ ^ (α : ℝ) = 0 := by
          have := (norm_nonneg (f y)).trans (hf y)
          nlinarith
        rw [r6T α ht, hy]
        simp
    _ = ‖v‖ * ‖w‖ * K * dwa α t y := by ring
omit [Qq F] in
theorem adVU
    {α : ℝ≥0} (hα : α ≤ 1) {K t : ℝ} (ht : 0 < t) {f : V → F}
    (hf : ∀ y, ‖f y‖ ≤ K * ‖y‖ ^ (α : ℝ)) (v w : V) :
    ‖∫ y, aYF t v w y • f y‖ ≤
      ‖v‖ * ‖w‖ * K * d1w α t * dLe (V := V) α := by
  calc
    ‖∫ y, aYF t v w y • f y‖ ≤
        ∫ y, (‖v‖ * ‖w‖ * K) * dwa α t y :=
      norm_integral_le_of_norm_le ((r6U hα ht).const_mul _)
        (Filter.Eventually.of_forall (adVT ht hf v w))
    _ = ‖v‖ * ‖w‖ * K * d1w α t * dLe (V := V) α := by
      rw [integral_const_mul, r6V α ht, r6W α ht]
      ring
end Poincare.acI.Interior.Kernel
end
section
set_option autoImplicit true
noncomputable section
open Asymptotics Filter Matrix MeasureTheory Real Set
open scoped NNReal RealInnerProductSpace Topology
namespace Poincare.acI.Interior.Kernel
variable {V F : Type*}
  [Qd V] [InnerProductSpace Real V] [FiniteDimensional Real V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
  [Qd F] [Qk Real F] [Qq F]
omit [Qq F] in
theorem kAI (t : Real)
    (u : Qi V F) (x : V) :
    Integrable (fun z : V ↦ auo z • u (x - afG t • z)) := by
  refine ((eFJ (V := V)).norm.mul_const ‖u‖).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold auo afG
    fun_prop
  · filter_upwards with z
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) (norm_nonneg _)
omit [Qq F] in
theorem n07
    (t : Real) (u v : Qi V F) (x : V) :
    aGC t (u + v) x = aGC t u x + aGC t v x := by
  unfold aGC
  rw [← integral_add (kAI t u x)
    (kAI t v x)]
  apply integral_congr_ae
  filter_upwards with z
  change auo z • (u (x - afG t • z) +
    v (x - afG t • z)) = _
  rw [smul_add]
omit [Qq F] in
theorem jkk
    (t : Real) (u v : Qi V F) (x : V) :
    aGC t (u - v) x = aGC t u x - aGC t v x := by
  unfold aGC
  rw [← integral_sub (kAI t u x)
    (kAI t v x)]
  apply integral_congr_ae
  filter_upwards with z
  change auo z • (u (x - afG t • z) -
    v (x - afG t • z)) = _
  rw [smul_sub]
omit [Nontrivial V] [Qq F] in
theorem r6F
    (t c : Real) (u : Qi V F) (x : V) :
    aGC t (c • u) x = c • aGC t u x := by
  unfold aGC
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with z
  change auo z • (c • u (x - afG t • z)) =
    c • (auo z • u (x - afG t • z))
  exact smul_comm _ _ _
omit [Nontrivial V] [Qq F] in
@[simp]
theorem adVi
    (t : Real) (x : V) :
    aGC t (0 : Qi V F) x = 0 := by
  have h := r6F t 0
    (0 : Qi V F) x
  simpa only [zero_smul] using h
omit [Qq F] in
theorem hkZ
    {A : Type*} {l : Filter A} {q : A → Real} {q₀ : Real}
    {u : A → Qi V F}
    {u₀ : Qi V F}
    (hq : Tendsto q l (nhds q₀)) (hu : Tendsto u l (nhds u₀)) (x : V) :
    Tendsto (fun a ↦ aGC (q a) (u a) x) l
      (nhds (aGC q₀ u₀ x)) := by
  have hdiff : Tendsto (fun a ↦ u a - u₀) l (nhds 0) := by
    simpa only [sub_self] using hu.sub
      (tendsto_const_nhds : Tendsto (fun _ : A ↦ u₀) l (nhds u₀))
  have hnorm : Tendsto (fun a ↦ ‖u a - u₀‖) l (nhds 0) := by
    simpa only [norm_zero] using hdiff.norm
  have adVj : Tendsto
      (fun a ↦ ‖aGC (q a) (u a - u₀) x‖) l (nhds 0) := by
    exact squeeze_zero' (Eventually.of_forall fun a ↦ norm_nonneg _)
      (Eventually.of_forall fun a ↦ nyF _ _ _) hnorm
  have adVk : Tendsto
      (fun a ↦ aGC (q a) (u a - u₀) x) l (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr adVj
  have nT : Tendsto (fun a ↦ aGC (q a) u₀ x) l
      (nhds (aGC q₀ u₀ x)) :=
    (r6G u₀ x).tendsto q₀ |>.comp hq
  convert adVk.add nT using 1
  · funext a
    rw [← n07]
    congr 2
    abel
  · simp only [zero_add]
omit [Qq F] in
theorem adVl
    {t s : Real} (hst : s < t)
    (u dtU : Real → Qi V F)
    (du : Real → Qi V (V →L[Real] F))
    (d2u : Real →
      Qi V (V →L[Real] V →L[Real] F))
    (hC8 : Qn u (dtU s) s)
    (hu : ∀ x, Qx (u s : V → F) (du s x) x)
    (hdu : ∀ x, Qx
      (du s : V → V →L[Real] F) (d2u s x) x)
    (x : V) :
    Qn (fun r ↦ aGC (t - r) (u r) x)
      (aGC (t - s) (dtU s) x -
        aGC (t - s) (c6w (d2u s)) x) s := by
  let q : Real → Real := fun r ↦ t - r
  let R : Real → Qi V F := fun r ↦
    u r - u s - (r - s) • dtU s
  let D : Real → F := fun r ↦
    aGC (q r) (dtU s) x - aGC (q s) (dtU s) x
  have hq : Qn q (-1) s := by
    have z8 := (hasDerivAt_const s t).sub (hasDerivAt_id s)
    refine (z8.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
    · rfl
    · ring
  have htime : Qn
      (fun r ↦ aGC (q r) (u s) x)
      (-aGC (q s) (c6w (d2u s)) x) s := by
    have mo : Qn
        (fun z ↦ aGC z (u s) x)
        (aGC (q s) (c6w (d2u s)) x) (q s) := by
      have z8 := adVm (sub_pos.mpr hst)
        (u s) (du s) (d2u s) hu hdu x
      have heq : (fun z ↦ aGC z (u s) x) =ᶠ[nhds (q s)]
          fun z ↦ eln z (u s) x := by
        filter_upwards [Ioi_mem_nhds (sub_pos.mpr hst)] with z hz
        exact (ghW hz (u s) x).symm
      have dOc := z8.congr_of_eventuallyEq heq
      exact dOc.congr_deriv
        (ghW (sub_pos.mpr hst) (c6w (d2u s)) x)
    have z8 := mo.scomp s hq
    refine (z8.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
    · rfl
    · simp only [neg_one_smul]
  have hR : R =o[nhds s] fun r ↦ r - s := by
    simpa only [R] using hC8.isLittleO
  have adVn : (fun r ↦ aGC (q r) (R r) x) =o[nhds s]
      fun r ↦ r - s := by
    apply (IsBigO.of_bound' (Eventually.of_forall fun r ↦
      nyF (q r) (R r) x)).trans_isLittleO hR
  have ck4 : Tendsto D (nhds s) (nhds 0) := by
    have adVo : Tendsto q (nhds s) (nhds (q s)) := hq.continuousAt
    have alz := (r6G (dtU s) x).tendsto (q s) |>.comp adVo
    convert alz.sub_const (aGC (q s) (dtU s) x) using 1
    · rfl
    · simp only [sub_self]
  have hDo : D =o[nhds s] fun _ ↦ (1 : Real) :=
    (isLittleO_one_iff Real).mpr ck4
  have mD : (fun r ↦ (r - s) • D r) =o[nhds s]
      fun r ↦ r - s := by
    simpa only [smul_eq_mul, mul_one] using
      (isBigO_refl (fun r ↦ r - s) (nhds s)).smul_isLittleO hDo
  apply HasDerivAt.of_isLittleO
  have hsum := htime.isLittleO.add (adVn.add mD)
  apply hsum.congr'
  · apply Eventually.of_forall
    intro r
    have adVp : aGC (q r) (R r) x =
        aGC (q r) (u r) x - aGC (q r) (u s) x -
          (r - s) • aGC (q r) (dtU s) x := by
      dsimp only [R]
      rw [jkk, jkk, r6F]
    change
      aGC (q r) (u s) x - aGC (q s) (u s) x -
          (r - s) • (-aGC (q s) (c6w (d2u s)) x) +
        (aGC (q r) (R r) x + (r - s) • D r) =
      aGC (t - r) (u r) x - aGC (t - s) (u s) x -
        (r - s) • (aGC (t - s) (dtU s) x -
          aGC (t - s) (c6w (d2u s)) x)
    rw [adVp]
    dsimp only [D, q]
    simp only [smul_sub, smul_neg]
    abel
  · exact Eventually.of_forall fun _ ↦ rfl
theorem adUS
    {t : Real} (ht : 0 < t)
    (u dtU : Real → Qi V F)
    (du : Real → Qi V (V →L[Real] F))
    (d2u : Real →
      Qi V (V →L[Real] V →L[Real] F))
    (hC8 : ∀ s ∈ Ioo (0 : Real) t, Qn u (dtU s) s)
    (hu : ∀ s ∈ Ioo (0 : Real) t, ∀ x,
      Qx (u s : V → F) (du s x) x)
    (hdu : ∀ s ∈ Ioo (0 : Real) t, ∀ x,
      Qx (du s : V → V →L[Real] F) (d2u s x) x)
    (r6H : Qe u) (hu0 : u 0 = 0)
    (x : V)
    (hint : IntervalIntegrable
      (fun s ↦ aGC (t - s) (dtU s - c6w (d2u s)) x)
      volume 0 t) :
    bu9 t (fun s ↦ dtU s - c6w (d2u s)) x = u t x := by
  let source : Real → Qi V F :=
    fun s ↦ dtU s - c6w (d2u s)
  let w : Real → F := fun s ↦ aGC (t - s) (u s) x
  have ipC : ∀ s ∈ Ioo (0 : Real) t,
      Qn w (aGC (t - s) (source s) x) s := by
    intro s hs
    have h := adVl hs.2 u dtU du d2u
      (hC8 s hs) (hu s hs) (hdu s hs) x
    simpa only [w, source, jkk] using h
  have hleft : Tendsto w (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hq : Tendsto (fun s : Real ↦ t - s) (nhdsWithin 0 (Ioi 0))
        (nhds t) := by
      have hc : ContinuousAt (fun s : Real ↦ t - s) 0 :=
        continuousAt_const.sub continuousAt_id
      simpa only [sub_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have huT : Tendsto u (nhdsWithin 0 (Ioi 0)) (nhds (u 0)) :=
      r6H.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h := hkZ hq huT x
    simpa only [w, hu0, adVi] using h
  have hright : Tendsto w (nhdsWithin t (Iio t)) (nhds (u t x)) := by
    have hq : Tendsto (fun s : Real ↦ t - s) (nhdsWithin t (Iio t))
        (nhds 0) := by
      have hc : ContinuousAt (fun s : Real ↦ t - s) t :=
        continuousAt_const.sub continuousAt_id
      simpa only [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have huT : Tendsto u (nhdsWithin t (Iio t)) (nhds (u t)) :=
      r6H.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h := hkZ hq huT x
    simpa only [w, adVq] using h
  have d4X := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    ht ipC (by simpa only [source] using hint) hleft hright
  unfold bu9
  rw [show (∫ s : Real in 0..t, eln (t - s) (source s) x) =
      ∫ s : Real in 0..t, aGC (t - s) (source s) x by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ s ∂(volume : Measure Real), s ≠ t := by
      simp [ae_iff, measure_singleton]
    filter_upwards [hne] with s hst
    intro hs
    rw [uIoc_of_le ht.le] at hs
    exact ghW (sub_pos.mpr (lt_of_le_of_ne hs.2 hst))
      (source s) x]
  simpa only [source, sub_zero] using d4X
end Poincare.acI.Interior.Kernel
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Real Set Filter
open scoped NNReal RealInnerProductSpace Topology
namespace Poincare.acI.Interior.Kernel
open Poincare.acI.Interior
end Poincare.acI.Interior.Kernel
end
end
section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
noncomputable section
universe u
namespace PoincareMT.aw8
variable {n : ℕ} {M : Type u} [Qh M]
  [Qs (Qa ℝ (Fin n)) M] [Qu (𝓡 n) ∞ M]
local notation "ModelE" => EuclideanSpace ℝ (Fin n)
def dC9 (p : M) (V : akQ (n := n) (M := M)) (x : M) : ModelE :=
  mfderiv (𝓡 n) 𝓘(ℝ, ModelE) (chartAt ModelE p) x (V x)
def af5 (p : M) (V : akQ (n := n) (M := M)) (z : ModelE) : ModelE :=
  dC9 p V ((chartAt ModelE p).symm z)
theorem o8b (p : M) (V : akQ (n := n) (M := M)) :
    ContMDiffOn (𝓡 n) 𝓘(ℝ, ModelE) ∞ (dC9 p V)
      (chartAt ModelE p).source := by
  let e : OpenPartialHomeomorph M ModelE := chartAt ModelE p
  have he : ContMDiffOn (𝓡 n) 𝓘(ℝ, ModelE) ∞ e e.source :=
    contMDiffOn_chart (I := 𝓡 n) (x := p)
  have aks := he.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    e.open_source.uniqueMDiffOn
  have hsec := aks.comp V.contMDiff.contMDiffOn (fun x hx => hx)
  have r8 := (contMDiff_snd_tangentBundle_modelSpace ModelE 𝓘(ℝ, ModelE)).comp_contMDiffOn hsec
  change ContMDiffOn (𝓡 n) 𝓘(ℝ, ModelE) ∞
    (fun x => mfderivWithin (𝓡 n) 𝓘(ℝ, ModelE) e e.source x (V x)) e.source at r8
  apply r8.congr
  intro x hx
  change mfderiv (𝓡 n) 𝓘(ℝ, ModelE) e x (V x) =
    mfderivWithin (𝓡 n) 𝓘(ℝ, ModelE) e e.source x (V x)
  rw [mfderivWithin_of_isOpen e.open_source hx]
theorem i9p (p : M) (V : akQ (n := n) (M := M)) :
    Qf ℝ ∞ (af5 p V) (chartAt ModelE p).target := by
  have hcomp := (o8b p V).comp
    (contMDiffOn_chart_symm (I := 𝓡 n) (x := p)) (chartAt ModelE p).symm.mapsTo
  exact hcomp.contDiffOn
theorem dSG (p : M) (V : akQ (n := n) (M := M))
    (i : Fin n) : Qf ℝ ∞ (fun z => af5 p V z i) (chartAt ModelE p).target :=
  (contDiffOn_piLp 2).mp (i9p p V) i
theorem euL (p : M) {f : M → ℝ}
    (hf : Qy (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    Qf ℝ ∞ (f ∘ (chartAt ModelE p).symm) (chartAt ModelE p).target :=
  (hf.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓡 n) (x := p))).contDiffOn
theorem jIv (p : M) (V : akQ (n := n) (M := M))
    {f : M → ℝ} (hf : Qy (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {z : ModelE} (hz : z ∈ (chartAt ModelE p).target) :
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f ((chartAt ModelE p).symm z)
        (V ((chartAt ModelE p).symm z)) =
      ∑ i, af5 p V z i *
        fderiv ℝ (f ∘ (chartAt ModelE p).symm) z ((PiLp.basisFun 2 ℝ (Fin n)) i) := by
  let e : OpenPartialHomeomorph M ModelE := chartAt ModelE p
  have he : e.MDifferentiable (𝓡 n) 𝓘(ℝ, ModelE) :=
    mdifferentiable_chart (I := 𝓡 n) p
  have hinv := he.symm_comp_deriv (e.map_target hz)
  rw [e.right_inv hz] at hinv
  have dlI : mfderiv 𝓘(ℝ, ModelE) (𝓡 n) e.symm z (af5 p V z) =
      V (e.symm z) := by
    have h := congrArg (fun L => L (V (e.symm z))) hinv
    change mfderiv 𝓘(ℝ, ModelE) (𝓡 n) e.symm z
      (mfderiv (𝓡 n) 𝓘(ℝ, ModelE) e (e.symm z) (V (e.symm z))) = V (e.symm z) at h
    exact h
  have dSJ : fderiv ℝ (f ∘ e.symm) z (af5 p V z) =
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (e.symm z) (V (e.symm z)) := by
    have hchain := mfderiv_comp_apply z
      ((hf (e.symm z)).mdifferentiableAt (by simp))
      (he.mdifferentiableAt_symm hz) (af5 p V z)
    rw [mfderiv_eq_fderiv] at hchain
    exact hchain.trans (congrArg (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (e.symm z)) dlI)
  have hsum : (∑ i, af5 p V z i • (PiLp.basisFun 2 ℝ (Fin n)) i) =
      af5 p V z := by
    simpa only [PiLp.basisFun_repr] using
      (PiLp.basisFun 2 ℝ (Fin n)).sum_repr (af5 p V z)
  calc
    _ = fderiv ℝ (f ∘ e.symm) z (af5 p V z) := dSJ.symm
    _ = fderiv ℝ (f ∘ e.symm) z
        (∑ i, af5 p V z i • (PiLp.basisFun 2 ℝ (Fin n)) i) :=
      congrArg (fderiv ℝ (f ∘ e.symm) z) hsum.symm
    _ = _ := by
      simp only [map_sum, map_smul, smul_eq_mul]
      rfl
end PoincareMT.aw8
end
end
section
set_option maxHeartbeats 1600000
open MeasureTheory Set Filter
open scoped Topology ENNReal SchwartzMap ContDiff
noncomputable section
namespace PoincareMT.bIl
variable {n : ℕ}
local notation "ModelE" => EuclideanSpace ℝ (Fin n)
def nze (μ : Measure ModelE) (η : 𝓢(ModelE, ℝ)) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ ⊤ 2 2
    ((η.toBoundedContinuousFunction.memLp_top (μ := μ)).toLp η.toBoundedContinuousFunction)
theorem r7z (μ : Measure ModelE) (η : 𝓢(ModelE, ℝ))
    (f : Lp ℝ 2 μ) : nze μ η f =ᵐ[μ] fun x => η x * f x := by
  let ηLp : Lp ℝ ⊤ μ :=
    (η.toBoundedContinuousFunction.memLp_top (μ := μ)).toLp η.toBoundedContinuousFunction
  have hηLp : ηLp =ᵐ[μ] η := (η.toBoundedContinuousFunction.memLp_top (μ := μ)).coeFn_toLp
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) ηLp f, hηLp]
    with x hmul hη
  change (ContinuousLinearMap.mul ℝ ℝ).holder 2 ηLp f x = _
  rw [hmul, hη]
  rfl
theorem adXA (μ : Measure ModelE) (η : 𝓢(ModelE, ℝ))
    {f : ModelE → ℝ} (hf : MemLp f 2 μ) :
    nze μ η (hf.toLp f) =ᵐ[μ] fun x => η x * f x := by
  filter_upwards [r7z μ η (hf.toLp f), hf.coeFn_toLp]
    with x hmul aeh
  rw [hmul, aeh]
variable {iota : Type*} [Fintype iota]
theorem adXB {U : Set ModelE} (hU : IsOpen U)
    (a : iota → ModelE → ℝ) (ha : ∀ i, Qf ℝ ∞ (a i) U) (v : iota → ModelE)
    (f : ℕ → ModelE → ℝ) (hf : ∀ j, Qf ℝ ∞ (f j) U)
    (hfLp : ∀ j, MemLp (f j) 2 (volume.restrict U))
    (dLf : ∀ j, MemLp (fun x => ∑ i, a i x * fderiv ℝ (f j) x (v i))
      2 (volume.restrict U))
    (w : Lp ℝ 2 (volume.restrict U))
    (b5s : Tendsto (fun j => (hfLp j).toLp (f j)) atTop (𝓝 0))
    (i9g : Tendsto (fun j => (dLf j).toLp
      (fun x => ∑ i, a i x * fderiv ℝ (f j) x (v i))) atTop (𝓝 w)) : w = 0 := by
  apply Lp.ext
  apply (r7m hU ?_).trans (Lp.coeFn_zero ℝ 2 (volume.restrict U)).symm
  intro η hη hηU
  let b : iota → 𝓢(ModelE, ℝ) := fun i => cbw η hη hU hηU (a i) (ha i)
  let mult : Lp ℝ 2 (volume.restrict U) →L[ℝ] Lp ℝ 2 (volume.restrict U) :=
    nze (volume.restrict U) η
  let V : ℕ → Lp ℝ 2 (volume.restrict U) := fun j =>
    mult ((dLf j).toLp (fun x => ∑ i, a i x * fderiv ℝ (f j) x (v i)))
  have oA (j : ℕ) (x : ModelE) :
      (∑ i, b i x * fderiv ℝ (f j) x (v i)) =
        η x * (∑ i, a i x * fderiv ℝ (f j) x (v i)) := by
    change (∑ i, (η x * a i x) * fderiv ℝ (f j) x (v i)) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hV (j : ℕ) : V j =ᵐ[volume.restrict U]
      (fun x => ∑ i, b i x * fderiv ℝ (f j) x (v i)) :=
    (adXA (volume.restrict U) η (dLf j)).trans
      (Eventually.of_forall (fun x => (oA j x).symm))
  have kAT (j : ℕ) : MemLp (fun x => ∑ i, b i x * fderiv ℝ (f j) x (v i))
      2 (volume.restrict U) := MemLp.ae_eq (hV j) (Lp.memLp (V j))
  have hVeq (j : ℕ) : V j =
      (kAT j).toLp (fun x => ∑ i, b i x * fderiv ℝ (f j) x (v i)) := by
    apply Lp.ext
    exact (hV j).trans (kAT j).coeFn_toLp.symm
  have adXC : Tendsto (fun j => (kAT j).toLp
      (fun x => ∑ i, b i x * fderiv ℝ (f j) x (v i))) atTop (𝓝 (mult w)) := by
    have eox : Tendsto V atTop (𝓝 (mult w)) := by
      simpa only [V, Function.comp_def] using (mult.continuous.tendsto w).comp i9g
    exact eox.congr' (Eventually.of_forall hVeq)
  have hzero : mult w = 0 :=
    adWX b v hU f hf hfLp kAT (mult w) b5s adXC
  have hprod : (fun x => η x * w x) =ᵐ[volume.restrict U] 0 := by
    have hcoe := r7z (volume.restrict U) η w
    change mult w =ᵐ[volume.restrict U] (fun x => η x * w x) at hcoe
    rw [hzero] at hcoe
    exact hcoe.symm.trans (Lp.coeFn_zero ℝ 2 (volume.restrict U))
  filter_upwards [(ae_restrict_iff' hU.measurableSet).mp hprod] with x jL3
  by_cases hx : x ∈ U
  · exact jL3 hx
  · have cGc : η x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hηU h))
    simp [cGc]
end PoincareMT.bIl
end
end
section
set_option maxHeartbeats 1400000
open MeasureTheory Set Filter LineDeriv
open scoped Topology SchwartzMap LineDeriv ContDiff
noncomputable section
namespace PoincareMT.bIl
variable {n : ℕ} {iota : Type*} [Fintype iota]
local notation "E" => EuclideanSpace ℝ (Fin n)
def fAG (a : iota → E → ℝ) (v : iota → E) (f : E → ℝ) (x : E) : ℝ :=
  ∑ i, a i x * fderiv ℝ f x (v i)
def kAS (ρ : E → ℝ) (a : iota → E → ℝ) (v : iota → E) (x : E) : ℝ :=
  (ρ x)⁻¹ * ∑ i, fderiv ℝ (fun y => ρ y * a i y) x (v i)
def gh1 (ρ : E → ℝ) (a : iota → E → ℝ) (v : iota → E)
    (η : E → ℝ) (x : E) : ℝ :=
  -(ρ x)⁻¹ * ∑ i, fderiv ℝ (fun y => η y * (ρ y * a i y)) x (v i)
theorem adWY {U : Set E} (hU : IsOpen U)
    {ρ : E → ℝ} (hρ : Qf ℝ ∞ ρ U) (aLe : ∀ x ∈ U, 0 < ρ x)
    {a : iota → E → ℝ} (ha : ∀ i, Qf ℝ ∞ (a i) U) (v : iota → E) :
    Qf ℝ ∞ (kAS ρ a v) U :=
  (hρ.inv (fun x hx => (aLe x hx).ne')).mul
    (ContDiffOn.sum (fun i _ =>
      (((hρ.mul (ha i)).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)))
theorem adWZ {U : Set E} (hU : IsOpen U)
    {ρ : E → ℝ} (hρ : Qf ℝ ∞ ρ U) (aLe : ∀ x ∈ U, 0 < ρ x)
    {a : iota → E → ℝ} (ha : ∀ i, Qf ℝ ∞ (a i) U) (v : iota → E)
    {η : E → ℝ} (hη : Qf ℝ ∞ η U) {x : E} (hx : x ∈ U) :
    gh1 ρ a v η x =
      -fAG a v η x - kAS ρ a v x * η x := by
  classical
  have adW0 := (hη.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hdiff (i : iota) := ((hρ.mul (ha i)).contDiffAt (hU.mem_nhds hx)).differentiableAt
    (by simp)
  have hsum : (∑ i, fderiv ℝ (fun y => η y * (ρ y * a i y)) x (v i)) =
      η x * (∑ i, fderiv ℝ (fun y => ρ y * a i y) x (v i)) +
        ρ x * (∑ i, a i x * fderiv ℝ η x (v i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [fderiv_fun_mul adW0 (hdiff i)]
    change η x * fderiv ℝ (fun y => ρ y * a i y) x (v i) +
        (ρ x * a i x) * fderiv ℝ η x (v i) = _
    ring
  unfold gh1 fAG kAS
  rw [hsum]
  field_simp [(aLe x hx).ne']
  ring
theorem adW1 (η : 𝓢(E, ℝ)) (hη : Qb η)
    {U : Set E} (hU : IsOpen U) (hηU : tsupport η ⊆ U)
    {ρ : E → ℝ} (hρ : Qf ℝ ∞ ρ U) (aLe : ∀ x ∈ U, 0 < ρ x)
    {a : iota → E → ℝ} (ha : ∀ i, Qf ℝ ∞ (a i) U) (v : iota → E)
    {f : E → ℝ} (hf : Qf ℝ ∞ f U) :
    (∫ x, ρ x * fAG a v f x * η x) =
      ∫ x, ρ x * f x * gh1 ρ a v η x := by
  classical
  let θ : iota → 𝓢(E, ℝ) := fun i =>
    cbw η hη hU hηU (fun x => ρ x * a i x) (hρ.mul (ha i))
  have hθ (i : iota) : Qb (θ i) := hη.mul_right
  have adW2 (i : iota) : tsupport (θ i) ⊆ tsupport η := tsupport_mul_subset_left
  have hθU (i : iota) : tsupport (θ i) ⊆ U := (adW2 i).trans hηU
  have fek (i : iota) : Integrable (fun x => fderiv ℝ f x (v i) * θ i x) volume :=
    i9i (θ i) (hθ i) hU (hθU i)
      ((hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)
  have gua (i : iota) : Integrable (fun x => f x * fderiv ℝ (θ i) x (v i)) volume :=
    i9i (∂_{v i} (θ i))
      (r7o (θ i) (hθ i) (v i)) hU
      ((SchwartzMap.tsupport_lineDerivOp_subset (v i) (θ i)).trans (hθU i)) hf
  have hpair (i : iota) :
      (∫ x, fderiv ℝ f x (v i) * θ i x) = -(∫ x, f x * fderiv ℝ (θ i) x (v i)) := by
    have h := adW3 (θ i) (hθ i) hU (hθU i) hf (v i)
    linarith
  have hleft (x : E) : ρ x * fAG a v f x * η x =
      ∑ i, fderiv ℝ f x (v i) * θ i x := by
    unfold fAG
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    change ρ x * (a i x * fderiv ℝ f x (v i)) * η x =
      fderiv ℝ f x (v i) * (η x * (ρ x * a i x))
    ring
  have hright (x : E) : ρ x * f x * gh1 ρ a v η x =
      -(∑ i, f x * fderiv ℝ (θ i) x (v i)) := by
    change ρ x * f x * (-(ρ x)⁻¹ * ∑ i, fderiv ℝ (θ i) x (v i)) = _
    rw [← Finset.mul_sum]
    by_cases hx : x ∈ U
    · field_simp [(aLe x hx).ne']
    · have hsum : (∑ i, fderiv ℝ (θ i) x (v i)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [fderiv_of_notMem_tsupport ℝ (fun hxt => hx (hθU i hxt)), ContinuousLinearMap.zero_apply]
      rw [hsum]
      ring
  calc
    _ = ∫ x, ∑ i, fderiv ℝ f x (v i) * θ i x :=
      integral_congr_ae (Eventually.of_forall hleft)
    _ = -(∫ x, ∑ i, f x * fderiv ℝ (θ i) x (v i)) := by
      rw [integral_finsetSum Finset.univ (fun i _ => fek i),
        integral_finsetSum Finset.univ (fun i _ => gua i), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun i _ => hpair i)
    _ = _ := by
      rw [← integral_neg]
      exact integral_congr_ae (Eventually.of_forall (fun x => (hright x).symm))
end PoincareMT.bIl
end
end
section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators Topology Matrix.Norms.Elementwise
noncomputable section
universe u
namespace PoincareMT.anS
variable {n : ℕ} {M : Type u} [Qh M]
  [Qs (Qa ℝ (Fin n)) M] [Qu (𝓡 n) ∞ M]
private def i9r :
    (Fin n → Fin n → ℝ) ≃L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
def c1J (A : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  i9r.symm ((i9r A)⁻¹)
@[simp] theorem v24 (A : Fin n → Fin n → ℝ)
    (i j : Fin n) : c1J A i j = (Matrix.of A)⁻¹ i j := rfl
theorem lA8 (A : Fin n → Fin n → ℝ)
    (hdet : (Matrix.of A).det ≠ 0) :
    Qz ℝ 1 c1J A := by
  have hinv := adY1 (i9r A) hdet
  exact i9r.symm.contDiff.contDiffAt.comp A
    (hinv.comp A i9r.contDiff.contDiffAt)
private theorem r7W {ι : Type*}
    (f : ι → M → ℝ) {x : M}
    (hf : ∀ a, Qo (𝓡 n) 𝓘(ℝ, ℝ) (f a) x)
    (s : Finset ι) :
    Qo (𝓡 n) 𝓘(ℝ, ℝ) (fun y => ∑ a ∈ s, f a y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using mdifferentiableAt_const (c := (0 : ℝ))
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih
private theorem fCn {ι : Type*}
    (f : ι → M → ℝ) {x : M}
    (hf : ∀ a, Qo (𝓡 n) 𝓘(ℝ, ℝ) (f a) x)
    (s : Finset ι) (v : Qr (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun y => ∑ a ∈ s, f a y) x v =
      ∑ a ∈ s, mvfderiv (𝓡 n) (f a) x v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvfderiv_const]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [mvfderiv_fun_add (hf a) (r7W f hf s),
        ContinuousLinearMap.add_apply, ih]
theorem lBa
    (G : M → Matrix (Fin n) (Fin n) ℝ) {x : M}
    (hG : Qp (𝓡 n) 𝓘(ℝ, Fin n → Fin n → ℝ) 1
      (fun y a b => G y a b) x)
    (hdet : (G x).det ≠ 0) (v : Qr (𝓡 n) x) (i j : Fin n) :
    mvfderiv (𝓡 n) (fun y => (G y)⁻¹ i j) x v =
      -∑ a, ∑ b, (G x)⁻¹ i a *
        mvfderiv (𝓡 n) (fun y => G y a b) x v * (G x)⁻¹ b j := by
  classical
  have hI : Qp (𝓡 n) 𝓘(ℝ, Fin n → Fin n → ℝ) 1
      (fun y => c1J (fun a b => G y a b)) x := by
    have hc : Qp 𝓘(ℝ, Fin n → Fin n → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) 1
        c1J (fun a b => G x a b) :=
      (lA8 (fun a b => G x a b) hdet).contMDiffAt
    exact hc.comp (f := fun y a b => G y a b) x hG
  have hGe (a b : Fin n) :
      Qo (𝓡 n) 𝓘(ℝ, ℝ) (fun y => G y a b) x :=
    (contMDiffAt_pi_space.mp (contMDiffAt_pi_space.mp hG a) b).mdifferentiableAt
      (by simp)
  have hIe (a b : Fin n) :
      Qo (𝓡 n) 𝓘(ℝ, ℝ) (fun y => (G y)⁻¹ a b) x :=
    (contMDiffAt_pi_space.mp (contMDiffAt_pi_space.mp hI a) b).mdifferentiableAt
      (by simp)
  have adY2 : ContinuousAt (fun y => (G y).det) x :=
    (continuous_id.matrix_det).continuousAt.comp hG.continuousAt
  let P : Matrix (Fin n) (Fin n) ℝ :=
    fun a b => mvfderiv (𝓡 n) (fun y => G y a b) x v
  let Q : Matrix (Fin n) (Fin n) ℝ :=
    fun a b => mvfderiv (𝓡 n) (fun y => (G y)⁻¹ a b) x v
  have hder (a b : Fin n) :
      (∑ c, ((G x)⁻¹ a c * P c b + G x c b * Q a c)) = 0 := by
    have ae3 : (fun y => ∑ c, (G y)⁻¹ a c * G y c b) =ᶠ[𝓝 x]
        (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ) a b) := by
      filter_upwards [adY2.eventually_ne hdet] with y hy
      change ((G y)⁻¹ * G y) a b = _
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hy)]
    have heq :
        mvfderiv (𝓡 n) (fun y => ∑ c, (G y)⁻¹ a c * G y c b) x =
          mvfderiv (𝓡 n) (fun _ : M =>
            (1 : Matrix (Fin n) (Fin n) ℝ) a b) x := by
      simp only [mvfderiv]
      rw [ae3.mfderiv_eq, ae3.eq_of_nhds]
    have hd := congrArg (fun L => L v) heq
    rw [mvfderiv_const, ContinuousLinearMap.zero_apply,
      fCn (fun c y => (G y)⁻¹ a c * G y c b)
        (fun c => (hIe a c).mul (hGe c b)) Finset.univ v] at hd
    simpa only [mvfderiv_fun_mul (hIe _ _) (hGe _ _),
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, P, Q] using hd
  have hprod : Q * G x + (G x)⁻¹ * P = 0 := by
    ext a b
    change (∑ c, Q a c * G x c b) +
      (∑ c, (G x)⁻¹ a c * P c b) = 0
    calc
      _ = ∑ c, ((G x)⁻¹ a c * P c b + G x c b * Q a c) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro c _
        ring
      _ = 0 := hder a b
  have dCK : Q = -((G x)⁻¹ * P * (G x)⁻¹) := by
    have hm : Q * G x * (G x)⁻¹ + (G x)⁻¹ * P * (G x)⁻¹ = 0 := by
      simpa only [add_mul, zero_mul] using
        congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A * (G x)⁻¹) hprod
    rw [mul_assoc Q (G x) ((G x)⁻¹),
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), mul_one] at hm
    exact eq_neg_of_add_eq_zero_left hm
  change Q i j = -∑ a, ∑ b, (G x)⁻¹ i a * P a b * (G x)⁻¹ b j
  rw [dCK]
  simp only [Matrix.neg_apply, Matrix.mul_apply, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
theorem gBV
    (g : RiemannianMetric n M)
    (F : Fin n → (y : M) → Qr (𝓡 n) y) {x : M}
    (hF : ∀ a, Qp (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (F a)) x) :
    Qp (𝓡 n) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞
      (fun y i j => (aq6 g F y).value i j) x := by
  letI : Bundle.RiemannianBundle (Qr (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply contMDiffAt_pi_space.mpr
  intro i
  apply contMDiffAt_pi_space.mpr
  intro j
  exact (hF i).inner_bundle (hF j)
theorem jIZ
    (g : RiemannianMetric n M)
    (F : Fin n → (y : M) → Qr (𝓡 n) y) {x : M}
    (hF : ∀ a, Qp (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (F a)) x)
    (a i j : Fin n) :
    Qp (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => (aq6 g F y).first a i j) x := by
  letI : Bundle.RiemannianBundle (Qr (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Qu (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  have hpair := (hF i).inner_bundle (hF j)
  have hd := ContMDiffAt.clm_apply_of_inCoordinates
    (b₁ := id) (b₂ := fun y => g.inner y (F i y) (F j y))
    (hpair.mfderiv_const (m := ∞) (n := ∞) (by simp)) (hF a) hpair
  have hs := (Bundle.contMDiffAt_totalSpace.mp hd).2
  convert hs using 1
  funext y
  simp only [trivializationAt_model_space_apply]
  rfl
theorem jI2
    (g : RiemannianMetric n M)
    (F : Fin n → (y : M) → Qr (𝓡 n) y) {x : M}
    (hF : ∀ a, Qp (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (F a)) x)
    (hdet : (aq6 g F x).value.det ≠ 0)
    (a k i j : Fin n) :
    mvfderiv (𝓡 n) (fun y => bI8 (aq6 g F y) k i j)
        x (F a x) =
      cBl (aq6 g F x) a k i j := by
  have hG : Qp (𝓡 n) 𝓘(ℝ, Fin n → Fin n → ℝ) 1
      (fun y i j => (aq6 g F y).value i j) x :=
    (gBV g F hF).of_le (by simp)
  have hI : Qp (𝓡 n) 𝓘(ℝ, Fin n → Fin n → ℝ) 1
      (fun y => c1J (fun r s => (aq6 g F y).value r s)) x := by
    have hc : Qp 𝓘(ℝ, Fin n → Fin n → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) 1
        c1J (fun r s => (aq6 g F x).value r s) :=
      (lA8 _ hdet).contMDiffAt
    exact hc.comp (f := fun y r s => (aq6 g F y).value r s) x hG
  have hIe (r s : Fin n) : Qo (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y => (aq6 g F y).value⁻¹ r s) x :=
    (contMDiffAt_pi_space.mp (contMDiffAt_pi_space.mp hI r) s).mdifferentiableAt
      (by simp)
  have fO (r s t : Fin n) : Qo (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y => (aq6 g F y).first r s t) x :=
    (jIZ g F hF r s t).mdifferentiableAt (by simp)
  let B : Fin n → M → ℝ := fun l y =>
    (aq6 g F y).first i l j +
      (aq6 g F y).first j l i - (aq6 g F y).first l i j
  have hB (l : Fin n) : Qo (𝓡 n) 𝓘(ℝ, ℝ) (B l) x :=
    ((fO i l j).add (fO j l i)).sub (fO l i j)
  have adY3 (l : Fin n) : mvfderiv (𝓡 n) (B l) x (F a x) =
      (aq6 g F x).second a i l j +
        (aq6 g F x).second a j l i -
        (aq6 g F x).second a l i j := by
    change mvfderiv (𝓡 n)
      ((fun y => (aq6 g F y).first i l j) +
        (fun y => (aq6 g F y).first j l i) -
        (fun y => (aq6 g F y).first l i j)) x (F a x) = _
    rw [mvfderiv_sub ((fO i l j).add (fO j l i)) (fO l i j),
      ContinuousLinearMap.sub_apply,
      mvfderiv_add (fO i l j) (fO j l i), ContinuousLinearMap.add_apply]
    rfl
  have hterm (l : Fin n) : Qo (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y => (aq6 g F y).value⁻¹ k l * B l y) x :=
    (hIe k l).mul (hB l)
  have adY4 (l : Fin n) :
      mvfderiv (𝓡 n) (fun y => (aq6 g F y).value⁻¹ k l)
          x (F a x) = doY (aq6 g F x) a k l := by
    exact lBa (fun y => (aq6 g F y).value)
      hG hdet (F a x) k l
  change mvfderiv (𝓡 n)
      (fun y => (1 / 2 : ℝ) *
        ∑ l, (aq6 g F y).value⁻¹ k l * B l y) x (F a x) = _
  rw [mvfderiv_fun_mul mdifferentiableAt_const
    (r7W _ hterm Finset.univ)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, mvfderiv_const, ContinuousLinearMap.zero_apply, mul_zero, add_zero]
  rw [fCn _ hterm Finset.univ (F a x)]
  unfold cBl
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [mvfderiv_fun_mul (hIe k l) (hB l)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, adY4, adY3]
  dsimp only [B]
  ring
end PoincareMT.anS
end
end
section
set_option autoImplicit true
open MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section
namespace Poincare.Analysis.acI.aq7.Canonical
variable {n : ℕ}
local instance : (volume : Measure (l9 n)).IsAddHaarMeasure := by
  change ((volume : Measure (Euclid n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance
private theorem d1I {χ g : l9 n → ℝ}
    (hχ : Qe χ) (hχc : Qb χ) (hg : Qe g) :
    Integrable (fun z => χ z * g z) :=
  (hχ.mul hg).integrable_of_hasCompactSupport hχc.mul_right
private theorem r9y {p g : l9 n → ℝ}
    (hp : Qc ℝ ∞ p) (hpc : Qb p)
    (hg : Qc ℝ ∞ g) (v : l9 n) :
    (∫ z, p z * fderiv ℝ g z v) = -(∫ z, fderiv ℝ p z v * g z) := by
  have hdp : Qc ℝ ∞ (fun z => fderiv ℝ p z v) :=
    (hp.fderiv_right (m := ∞) (n := ∞) (by simp)).clm_apply contDiff_const
  have hdg : Qc ℝ ∞ (fun z => fderiv ℝ g z v) :=
    (hg.fderiv_right (m := ∞) (n := ∞) (by simp)).clm_apply contDiff_const
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (d1I hdp.continuous (hpc.fderiv_apply ℝ v) hg.continuous)
    (d1I hp.continuous hpc hdg.continuous)
    (d1I hp.continuous hpc hg.continuous)
    (fun z _ => hp.differentiable (by simp) z)
    (fun z _ => hg.differentiable (by simp) z)
private theorem r9z {χ u : l9 n → ℝ}
    (hχ : Qc ℝ ∞ χ) (hu : Qc ℝ ∞ u) (z v : l9 n) :
    fderiv ℝ (fun y => χ y ^ 2 * u y) z v =
      χ z ^ 2 * fderiv ℝ u z v + 2 * χ z * u z * fderiv ℝ χ z v := by
  have hdχ := hχ.differentiable (by simp) z
  have hdu := hu.differentiable (by simp) z
  simp only [pow_two]
  erw [fderiv_fun_mul (hdχ.mul hdχ) hdu, fderiv_fun_mul hdχ hdχ]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Pi.mul_apply]
  ring
private theorem ad3u {χ u : l9 n → ℝ}
    (hχ : Qc ℝ ∞ χ) (hχc : Qb χ) (hu : Qc ℝ ∞ u) :
    (∫ z, χ z ^ 2 * u z * ait u z) =
      -(∫ z, χ z * ait χ z * u z ^ 2) := by
  have hp : Qc ℝ ∞ (fun z => χ z ^ 2 * u z) := (hχ.pow 2).mul hu
  have hpc : Qb (fun z => χ z ^ 2 * u z) := by
    simp only [pow_two]
    change Qb (χ * χ * u)
    exact (hχc.mul_right (f' := χ)).mul_right (f' := u)
  have hT : Integrable (fun z => χ z ^ 2 * u z * ait u z) := by
    convert d1I hχ.continuous hχc
      ((hχ.continuous.mul hu.continuous).mul (dwj hu).continuous) using 1
    funext z; simp only [Pi.mul_apply]; ring
  have hC : Integrable (fun z => χ z * ait χ z * u z ^ 2) := by
    convert d1I hχ.continuous hχc
      ((dwj hχ).continuous.mul (hu.continuous.pow 2)) using 1
    funext z; simp only [Pi.mul_apply, Pi.pow_apply]; ring
  have aqI := r9y hp hpc hu (0, 1)
  have hexpand : (fun z => fderiv ℝ (fun y => χ y ^ 2 * u y) z (0, 1) * u z) =
      fun z => χ z ^ 2 * u z * ait u z +
        2 * (χ z * ait χ z * u z ^ 2) := by
    funext z
    rw [r9z hχ hu]
    simp only [ait]
    ring
  rw [hexpand, integral_add hT (hC.const_mul 2), integral_const_mul] at aqI
  change (∫ z, χ z ^ 2 * u z * ait u z) = _ at aqI
  linarith
private theorem r9A
    {χ u : l9 n → ℝ} {Q : Fin n → l9 n → ℝ}
    (hχ : Qc ℝ ∞ χ) (hχc : Qb χ) (hu : Qc ℝ ∞ u)
    (hQ : ∀ i, Qc ℝ ∞ (Q i)) :
    (∫ z, χ z ^ 2 * u z * ∑ i, wW i (Q i) z) =
      -(∫ z, ∑ i, χ z ^ 2 * Q i z * wW i u z) -
        2 * (∫ z, ∑ i, χ z * u z * Q i z * wW i χ z) := by
  have hp : Qc ℝ ∞ (fun z => χ z ^ 2 * u z) := (hχ.pow 2).mul hu
  have hpc : Qb (fun z => χ z ^ 2 * u z) := by
    simp only [pow_two]
    change Qb (χ * χ * u)
    exact (hχc.mul_right (f' := χ)).mul_right (f' := u)
  have hL (i : Fin n) : Integrable (fun z => χ z ^ 2 * u z * wW i (Q i) z) :=
    d1I hp.continuous hpc (aVa (hQ i) i).continuous
  have hR (i : Fin n) : Integrable (fun z => χ z ^ 2 * Q i z * wW i u z) := by
    convert d1I hχ.continuous hχc
      ((hχ.continuous.mul (hQ i).continuous).mul (aVa hu i).continuous) using 1
    funext z; simp only [Pi.mul_apply]; ring
  have hC (i : Fin n) : Integrable (fun z => χ z * u z * Q i z * wW i χ z) := by
    convert d1I hχ.continuous hχc
      ((hu.continuous.mul (hQ i).continuous).mul (aVa hχ i).continuous) using 1
    funext z; simp only [Pi.mul_apply]; ring
  have he (i : Fin n) :
      (∫ z, χ z ^ 2 * u z * wW i (Q i) z) =
        -(∫ z, χ z ^ 2 * Q i z * wW i u z) -
          2 * (∫ z, χ z * u z * Q i z * wW i χ z) := by
    have h := r9y hp hpc (hQ i) (ajA i)
    have he : (fun z => fderiv ℝ (fun y => χ y ^ 2 * u y) z (ajA i) * Q i z) =
        fun z => χ z ^ 2 * Q i z * wW i u z +
          2 * (χ z * u z * Q i z * wW i χ z) := by
      funext z
      rw [r9z hχ hu]
      simp only [wW]
      ring
    rw [he, integral_add (hR i) ((hC i).const_mul 2), integral_const_mul] at h
    change (∫ z, χ z ^ 2 * u z * wW i (Q i) z) = _ at h
    linarith
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hL i),
    integral_finsetSum _ (fun i _ => hR i), integral_finsetSum _ (fun i _ => hC i)]
  simp only [he, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
theorem ad3v
    {a : Fin n → Fin n → l9 n → ℝ}
    {F : Fin n → l9 n → ℝ} {u f χ : l9 n → ℝ}
    (ha : ∀ i j, Qc ℝ ∞ (a i j)) (hF : ∀ i, Qc ℝ ∞ (F i))
    (hu : Qc ℝ ∞ u) (hf : Qc ℝ ∞ f)
    (hχ : Qc ℝ ∞ χ) (hχc : Qb χ)
    (heq : ∀ z ∈ tsupport χ, ait u z -
      ∑ i, wW i (fun y => ∑ j, a i j y * wW j u y) z =
      f z + ∑ i, wW i (F i) z) :
    (∫ z, ∑ i, ∑ j, χ z ^ 2 * a i j z * wW i u z * wW j u z) =
      (∫ z, χ z ^ 2 * f z * u z) + (∫ z, χ z * ait χ z * u z ^ 2) -
        (∫ z, ∑ i, χ z ^ 2 * F i z * wW i u z) -
        2 * (∫ z, ∑ i, χ z * u z * F i z * wW i χ z) -
        2 * (∫ z, ∑ i, ∑ j,
          χ z * u z * wW i χ z * a i j z * wW j u z) := by
  let Q : Fin n → l9 n → ℝ := fun i z => ∑ j, a i j z * wW j u z
  have hQ (i : Fin n) : Qc ℝ ∞ (Q i) :=
    ContDiff.sum (fun j _ => (ha i j).mul (aVa hu j))
  have hp : Qc ℝ ∞ (fun z => χ z ^ 2 * u z) := (hχ.pow 2).mul hu
  have hpc : Qb (fun z => χ z ^ 2 * u z) := by
    simp only [pow_two]
    change Qb (χ * χ * u)
    exact (hχc.mul_right (f' := χ)).mul_right (f' := u)
  have hT : Integrable (fun z => χ z ^ 2 * u z * ait u z) :=
    d1I hp.continuous hpc (dwj hu).continuous
  have hDQ : Integrable (fun z => χ z ^ 2 * u z * ∑ i, wW i (Q i) z) :=
    d1I hp.continuous hpc
      (continuous_finsetSum _ (fun i _ => (aVa (hQ i) i).continuous))
  have hDF : Integrable (fun z => χ z ^ 2 * u z * ∑ i, wW i (F i) z) :=
    d1I hp.continuous hpc
      (continuous_finsetSum _ (fun i _ => (aVa (hF i) i).continuous))
  have hS : Integrable (fun z => χ z ^ 2 * u z * f z) :=
    d1I hp.continuous hpc hf.continuous
  have r9B :
      (∫ z, χ z ^ 2 * u z * ait u z -
        χ z ^ 2 * u z * ∑ i, wW i (Q i) z) =
      ∫ z, χ z ^ 2 * u z * f z +
        χ z ^ 2 * u z * ∑ i, wW i (F i) z := by
    apply integral_congr_ae
    filter_upwards [] with z
    by_cases hz : z ∈ tsupport χ
    · have h := congrArg (χ z ^ 2 * u z * ·) (heq z hz)
      dsimp only [Q]
      nlinarith [h]
    · simp only [image_eq_zero_of_notMem_tsupport hz, zero_pow (by decide : 2 ≠ 0),
        zero_mul, sub_zero, add_zero]
  rw [integral_sub hT hDQ, integral_add hS hDF,
    ad3u hχ hχc hu,
    r9A hχ hχc hu hQ,
    r9A hχ hχc hu hF] at r9B
  have hE : (fun z => ∑ i, χ z ^ 2 * Q i z * wW i u z) =
      (fun z => ∑ i, ∑ j,
        χ z ^ 2 * a i j z * wW i u z * wW j u z) := by
    funext z
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Q, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hC : (fun z => ∑ i, χ z * u z * Q i z * wW i χ z) =
      (fun z => ∑ i, ∑ j,
        χ z * u z * wW i χ z * a i j z * wW j u z) := by
    funext z
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Q, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hsource : (fun z => χ z ^ 2 * u z * f z) =
      (fun z => χ z ^ 2 * f z * u z) := by funext z; ring
  rw [hE, hC, hsource] at r9B
  linarith
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
set_option autoImplicit true
open MeasureTheory Set
open scoped Topology Convolution ContDiff NNReal
open Poincare.Analysis.Convolution
noncomputable section
namespace Poincare.Analysis.acI.aq7.Canonical
variable {n : ℕ}
local instance : (volume : Measure (l9 n)).IsAddHaarMeasure := by
  change ((volume : Measure (Euclid n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance
theorem ad5c
    {q u ρ : l9 n → ℝ} {r : ℝ} (hr : 0 < r) (v x : l9 n)
    (hD : Integrable
      (fun y => fderiv ℝ (aqB ρ r) (x - y) v * u y))
    (hDq : Integrable
      (fun y => fderiv ℝ (aqB ρ r) (x - y) v * (q y * u y)))
    (hKq : Integrable
      (fun y => aqB ρ r (x - y) * (fderiv ℝ q y v * u y))) :
    q x * asz (fun y => fderiv ℝ (aqB ρ r) y v) u x -
        asz (fun y => fderiv ℝ (aqB ρ r) y v)
          (fun y => q y * u y) x +
        asz (aqB ρ r)
          (fun y => fderiv ℝ q y v * u y) x =
      ∫ y, (fderiv ℝ (aqB ρ r) (x - y) v *
          (q x - q y) + aqB ρ r (x - y) * fderiv ℝ q y v) * u y := by
  have hsum : Integrable
      (fun y => (fderiv ℝ (aqB ρ r) (x - y) v *
          (q x - q y) + aqB ρ r (x - y) * fderiv ℝ q y v) * u y) := by
    have h0 := ((hD.const_mul (q x)).sub hDq).add hKq
    apply h0.congr
    filter_upwards [] with y
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  simp only [asz]
  rw [← integral_const_mul, ← integral_sub (hD.const_mul (q x)) hDq, ← integral_add]
  · exact integral_congr_ae (Filter.Eventually.of_forall (fun y => by ring))
  · exact ((hD.const_mul (q x)).sub hDq)
  · exact hKq
theorem ad4c
    {q u ρ : l9 n → ℝ} {L : ℝ≥0} {r : ℝ}
    (hq : Qw L q) (cfr : Qc ℝ 1 q) (hr : 0 < r)
    (v x : l9 n)
    (hD : Integrable
      (fun y => fderiv ℝ (aqB ρ r) (x - y) v * u y))
    (hDq : Integrable
      (fun y => fderiv ℝ (aqB ρ r) (x - y) v * (q y * u y)))
    (hKq : Integrable
      (fun y => aqB ρ r (x - y) * (fderiv ℝ q y v * u y)))
    (arJ : Integrable
      (fun y => ((L : ℝ) * (‖x - y‖ *
          |fderiv ℝ (aqB ρ r) (x - y) v|) +
        (L : ℝ) * ‖v‖ * |aqB ρ r (x - y)|) * |u y|)) :
    |q x * asz (fun y => fderiv ℝ (aqB ρ r) y v) u x -
        asz (fun y => fderiv ℝ (aqB ρ r) y v)
          (fun y => q y * u y) x +
        asz (aqB ρ r)
          (fun y => fderiv ℝ q y v * u y) x| ≤
      ∫ y, ((L : ℝ) * (‖x - y‖ *
          |fderiv ℝ (aqB ρ r) (x - y) v|) +
        (L : ℝ) * ‖v‖ * |aqB ρ r (x - y)|) * |u y| := by
  rw [ad5c hr v x hD hDq hKq]
  have hleft : Integrable
      (fun y => (fderiv ℝ (aqB ρ r) (x - y) v *
          (q x - q y) + aqB ρ r (x - y) * fderiv ℝ q y v) * u y) := by
    have h0 := ((hD.const_mul (q x)).sub hDq).add hKq
    apply h0.congr
    filter_upwards [] with y
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  calc
    |∫ y, (fderiv ℝ (aqB ρ r) (x - y) v *
        (q x - q y) + aqB ρ r (x - y) * fderiv ℝ q y v) * u y| ≤
        ∫ y, |(fderiv ℝ (aqB ρ r) (x - y) v *
          (q x - q y) + aqB ρ r (x - y) * fderiv ℝ q y v) * u y| := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (f := fun y =>
          (fderiv ℝ (aqB ρ r) (x - y) v *
            (q x - q y) + aqB ρ r (x - y) * fderiv ℝ q y v) * u y))
    _ ≤ ∫ y, ((L : ℝ) * (‖x - y‖ *
          |fderiv ℝ (aqB ρ r) (x - y) v|) +
        (L : ℝ) * ‖v‖ * |aqB ρ r (x - y)|) * |u y| := by
      apply integral_mono_ae hleft.norm arJ
      filter_upwards [] with y
      have hqd : |q x - q y| ≤ (L : ℝ) * ‖x - y‖ := by
        simpa only [dist_eq_norm, Real.norm_eq_abs] using hq.dist_le_mul x y
      have hqv : |fderiv ℝ q y v| ≤ (L : ℝ) * ‖v‖ := by
        simpa only [Real.norm_eq_abs] using ((fderiv ℝ q y).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hq)
            (norm_nonneg v))
      simp only [norm_mul, Real.norm_eq_abs]
      calc
        |(fderiv ℝ (aqB ρ r) (x - y) v * (q x - q y) +
            aqB ρ r (x - y) * fderiv ℝ q y v)| * |u y| ≤
            (|fderiv ℝ (aqB ρ r) (x - y) v * (q x - q y)| +
              |aqB ρ r (x - y) * fderiv ℝ q y v|) * |u y| :=
          mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)
        _ ≤ (|fderiv ℝ (aqB ρ r) (x - y) v| *
              ((L : ℝ) * ‖x - y‖) + |aqB ρ r (x - y)| *
                ((L : ℝ) * ‖v‖)) * |u y| := by
          apply mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (abs_nonneg _)
          · rw [abs_mul]
            exact mul_le_mul_of_nonneg_left hqd (abs_nonneg _)
          · rw [abs_mul]
            exact mul_le_mul_of_nonneg_left hqv (abs_nonneg _)
        _ = ((L : ℝ) * (‖x - y‖ *
            |fderiv ℝ (aqB ρ r) (x - y) v|) +
          (L : ℝ) * ‖v‖ * |aqB ρ r (x - y)|) * |u y| := by ring
end Poincare.Analysis.acI.aq7.Canonical
namespace Poincare.Analysis.acI.aq7.Canonical
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
set_option autoImplicit true
open Set MeasureTheory
open scoped ContDiff
namespace Poincare.Analysis.acI.aq7.Canonical
theorem ad4u
    {n : ℕ} {U : Set (l9 n)} (_hU : IsOpen U)
    {u g h k : l9 n → ℝ} (v w : l9 n)
    (_hu : LocallyIntegrableOn u U volume)
    (_hg : LocallyIntegrableOn g U volume)
    (_hh : LocallyIntegrableOn h U volume)
    (_hk : LocallyIntegrableOn k U volume)
    (g3x : ∀ ψ : l9 n → ℝ, Qc ℝ ∞ ψ →
      Qb ψ → tsupport ψ ⊆ U →
      (∫ y in U, ψ y * g y) = -(∫ y in U, fderiv ℝ ψ y v * u y))
    (ad4J : ∀ ψ : l9 n → ℝ, Qc ℝ ∞ ψ →
      Qb ψ → tsupport ψ ⊆ U →
      (∫ y in U, ψ y * h y) = -(∫ y in U, fderiv ℝ ψ y w * u y))
    (ad4K : ∀ ψ : l9 n → ℝ, Qc ℝ ∞ ψ →
      Qb ψ → tsupport ψ ⊆ U →
      (∫ y in U, ψ y * k y) = -(∫ y in U, fderiv ℝ ψ y w * g y))
    {φ : l9 n → ℝ} (hφ : Qc ℝ ∞ φ)
    (hφc : Qb φ) (hφU : tsupport φ ⊆ U) :
    (∫ y in U, φ y * k y) = -(∫ y in U, fderiv ℝ φ y v * h y) := by
  have hDv : Qc ℝ ∞ (fun y => fderiv ℝ φ y v) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hDw : Qc ℝ ∞ (fun y => fderiv ℝ φ y w) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have h1 := ad4K φ hφ hφc hφU
  have h2 := g3x (fun y => fderiv ℝ φ y w) hDw (hφc.fderiv_apply ℝ w)
    ((tsupport_fderiv_apply_subset ℝ w).trans hφU)
  have h3 := ad4J (fun y => fderiv ℝ φ y v) hDv (hφc.fderiv_apply ℝ v)
    ((tsupport_fderiv_apply_subset ℝ v).trans hφU)
  have hcomm (y) : fderiv ℝ (fun z => fderiv ℝ φ z w) y v =
      fderiv ℝ (fun z => fderiv ℝ φ z v) y w := by
    exact gik φ hφ v w y
  simp_rw [hcomm] at h2
  linarith only [h1, h2, h3]
end Poincare.Analysis.acI.aq7.Canonical
end
section
set_option autoImplicit true
open Set Filter MeasureTheory
open scoped ContDiff Topology
noncomputable section
namespace Poincare.Analysis.acI.aq7.Canonical
variable {n : ℕ} {U : Set (l9 n)}
private def D (v : l9 n) (f : l9 n → ℝ) : l9 n → ℝ :=
  fun y => fderiv ℝ f y v
private structure Test (U : Set (l9 n)) (f : l9 n → ℝ) : Prop where
  smooth : Qc ℝ ∞ f
  compact : Qb f
  subset : tsupport f ⊆ U
private theorem ad4X {f : l9 n → ℝ} (hf : Qc ℝ ∞ f) (v : l9 n) :
    ContDiff ℝ ∞ (D v f) := (hf.fderiv_right (by simp)).clm_apply contDiff_const
private theorem i9W (hU : IsOpen U) {f : l9 n → ℝ}
    (hf : Qf ℝ ∞ f U) (v : l9 n) :
    ContDiffOn ℝ ∞ (D v f) U := (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
private theorem Test.deriv {f : l9 n → ℝ} (hf : Test U f) (v : l9 n) :
    Test U (D v f) :=
  ⟨ad4X hf.smooth v, hf.compact.fderiv_apply ℝ v,
    (tsupport_fderiv_apply_subset ℝ v).trans hf.subset⟩
private theorem kBn (hU : IsOpen U) {f : l9 n → ℝ}
    (hf : Qf ℝ ∞ f U) (hs : tsupport f ⊆ U) : Qc ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ tsupport f
  · exact (hf y (hs hy)).contDiffAt (hU.mem_nhds (hs hy))
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hy)
private theorem Test.mul (hU : IsOpen U) {q f : l9 n → ℝ}
    (hq : Qf ℝ ∞ q U) (hf : Test U f) : Test U (fun y => q y * f y) := by
  have hs : tsupport (fun y => q y * f y) ⊆ U := tsupport_mul_subset_right.trans hf.subset
  exact ⟨kBn hU (hq.mul hf.smooth.contDiffOn) hs, hf.compact.mul_left, hs⟩
private theorem Test.add {f g : l9 n → ℝ} (hf : Test U f) (hg : Test U g) :
    Test U (fun y => f y + g y) := by
  refine ⟨hf.smooth.add hg.smooth, hf.compact.add hg.compact, ?_⟩
  apply (closure_minimal ?_ ((isClosed_tsupport f).union (isClosed_tsupport g))).trans
    (union_subset hf.subset hg.subset)
  intro y hy
  by_contra hn
  simp only [mem_union, not_or] at hn
  exact hy (by change f y + g y = 0; rw [image_eq_zero_of_notMem_tsupport hn.1,
    image_eq_zero_of_notMem_tsupport hn.2]; ring)
private theorem Test.neg {f : l9 n → ℝ} (hf : Test U f) :
    Test U (fun y => -f y) := by
  refine ⟨hf.smooth.neg, hf.compact.neg, ?_⟩
  change tsupport (-f) ⊆ U
  simpa only [tsupport_neg] using hf.subset
private theorem Test.sub {f g : l9 n → ℝ} (hf : Test U f) (hg : Test U g) :
    Test U (fun y => f y - g y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg
private theorem Test.sum {ι : Type*} (s : Finset ι) {f : ι → l9 n → ℝ}
    (hf : ∀ i ∈ s, Test U (f i)) : Test U (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (show Test U (fun _ : l9 n => (0 : ℝ)) from
      ⟨contDiff_const, HasCompactSupport.zero, by simp⟩)
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self _ _)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
private theorem Test.integrable_mul {f ψ : l9 n → ℝ}
    (hψ : Test U ψ) (hf : LocallyIntegrableOn f U volume) :
    Integrable (fun y => f y * ψ y) := by
  apply (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_right f ψ).trans (subset_tsupport ψ))).mp
  exact (hf.integrableOn_compact_subset hψ.subset hψ.compact).mul_continuousOn
    hψ.smooth.continuous.continuousOn hψ.compact
private theorem Test.r9X {f ψ : l9 n → ℝ} (hψ : Test U ψ) :
    (∫ y in U, f y * ψ y) = ∫ y, f y * ψ y := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hψ.subset h)), mul_zero]
private theorem ad4Y {f : l9 n → ℝ} (v : l9 n) :
    D v (fun y => -f y) = fun y => -D v f y := by
  funext y
  change fderiv ℝ (-f) y v = -fderiv ℝ f y v
  rw [fderiv_neg]
  rfl
private theorem kBD {f g : l9 n → ℝ} (hf : Qc ℝ ∞ f)
    (hg : Qc ℝ ∞ g) (v : l9 n) :
    D v (fun y => f y + g y) = fun y => D v f y + D v g y := by
  funext y
  simp only [D, fderiv_fun_add (hf.differentiable (by simp) y)
    (hg.differentiable (by simp) y), add_apply]
private theorem r9Y {f g : l9 n → ℝ} (hf : Qc ℝ ∞ f)
    (hg : Qc ℝ ∞ g) (v : l9 n) :
    D v (fun y => f y - g y) = fun y => D v f y - D v g y := by
  funext y
  simp only [D, fderiv_fun_sub (hf.differentiable (by simp) y)
    (hg.differentiable (by simp) y), sub_apply]
private theorem nAx {ι : Type*} (s : Finset ι) {f : ι → l9 n → ℝ}
    (hf : ∀ i ∈ s, Qc ℝ ∞ (f i)) (v : l9 n) :
    D v (fun y => ∑ i ∈ s, f i y) = fun y => ∑ i ∈ s, D v (f i) y := by
  funext y
  simp only [D, fderiv_fun_sum (fun i hi => (hf i hi).differentiable (by simp) y),
    sum_apply]
private theorem kBE {f : l9 n → ℝ} (hf : Qc ℝ ∞ f)
    (v w : l9 n) : D v (D w f) = D w (D v f) := by
  funext y
  exact gik f hf v w y
private theorem nAy (hU : IsOpen U) {q f : l9 n → ℝ}
    (hq : Qf ℝ ∞ q U) (hf : Test U f) (v : l9 n) :
    D v (fun y => q y * f y) = fun y => D v q y * f y + q y * D v f y := by
  funext y
  by_cases hy : y ∈ U
  · dsimp only [D]
    rw [fderiv_fun_mul (((hq y hy).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
      (hf.smooth.differentiable (by simp) y)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  · have hz : f y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hf.subset h))
    have hd : D v f y = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hy ((hf.deriv v).subset h))
    have hp : D v (fun y => q y * f y) y = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hy (((hf.mul hU hq).deriv v).subset h))
    simp only [hz, hd, hp, mul_zero, add_zero]
private theorem Test.adjoint (hU : IsOpen U) {C : Coefficients n}
    (hC : C.bv3 U) {φ : l9 n → ℝ} (hφ : Test U φ) :
    Test U (C.adjoint φ) := by
  exact (((hφ.deriv (0, 1)).neg.sub
    (Test.sum Finset.univ (fun i _ => Test.sum Finset.univ (fun j _ =>
      (((hφ.mul hU (hC.1 i j)).deriv (ajA i)).deriv (ajA j)))))).sub
    (Test.sum Finset.univ (fun i _ => (hφ.mul hU (hC.2.1 i)).deriv (ajA i)))).add
    (hφ.mul hU hC.2.2)
private theorem ad4Z (hU : IsOpen U) {C : Coefficients n}
    (hC : C.bv3 U) {φ : l9 n → ℝ} (hφ : Test U φ) (v : l9 n) :
    D v (C.adjoint φ) = fun y => C.adjoint (D v φ) y -
      (∑ i, ∑ j, wW j (wW i
        (fun x => D v (C.principal i j) x * φ x)) y) -
      (∑ i, wW i (fun x => D v (C.drift i) x * φ x) y) +
      D v C.zeroth y * φ y := by
  let A := fun i j y => C.principal i j y * φ y
  let B := fun i y => C.drift i y * φ y
  let Z := fun y => C.zeroth y * φ y
  let A0 := fun i j y => C.principal i j y * D v φ y
  let A1 := fun i j y => D v (C.principal i j) y * φ y
  let B0 := fun i y => C.drift i y * D v φ y
  let B1 := fun i y => D v (C.drift i) y * φ y
  have hA (i j) : Test U (A i j) := hφ.mul hU (hC.1 i j)
  have hB (i) : Test U (B i) := hφ.mul hU (hC.2.1 i)
  have hZ : Test U Z := hφ.mul hU hC.2.2
  have hA0 (i j) : Test U (A0 i j) := (hφ.deriv v).mul hU (hC.1 i j)
  have hA1 (i j) : Test U (A1 i j) := hφ.mul hU (i9W hU (hC.1 i j) v)
  have hB0 (i) : Test U (B0 i) := (hφ.deriv v).mul hU (hC.2.1 i)
  have hB1 (i) : Test U (B1 i) := hφ.mul hU (i9W hU (hC.2.1 i) v)
  have hDA (i j) : D v (D (ajA j) (D (ajA i) (A i j))) =
      fun y => D (ajA j) (D (ajA i) (A0 i j)) y +
        D (ajA j) (D (ajA i) (A1 i j)) y := by
    rw [kBE ((hA i j).deriv (ajA i)).smooth v (ajA j),
      kBE (hA i j).smooth v (ajA i)]
    have he : D v (A i j) = fun y => A1 i j y + A0 i j y :=
      nAy hU (hC.1 i j) hφ v
    rw [he, kBD (hA1 i j).smooth (hA0 i j).smooth (ajA i),
      kBD ((hA1 i j).deriv (ajA i)).smooth
        ((hA0 i j).deriv (ajA i)).smooth (ajA j)]
    funext y
    ring
  have hDB (i) : D v (D (ajA i) (B i)) =
      fun y => D (ajA i) (B0 i) y + D (ajA i) (B1 i) y := by
    rw [kBE (hB i).smooth v (ajA i)]
    have he : D v (B i) = fun y => B1 i y + B0 i y :=
      nAy hU (hC.2.1 i) hφ v
    rw [he, kBD (hB1 i).smooth (hB0 i).smooth (ajA i)]
    funext y
    ring
  have hDZ : D v Z = fun y => C.zeroth y * D v φ y + D v C.zeroth y * φ y := by
    rw [show D v Z = fun y => D v C.zeroth y * φ y + C.zeroth y * D v φ y from
      nAy hU hC.2.2 hφ v]
    funext y
    ring
  let SA := fun y => ∑ i, ∑ j, D (ajA j) (D (ajA i) (A i j)) y
  let SB := fun y => ∑ i, D (ajA i) (B i) y
  have hSA : Test U SA := Test.sum Finset.univ (fun i _ => Test.sum Finset.univ
    (fun j _ => ((hA i j).deriv (ajA i)).deriv (ajA j)))
  have hSB : Test U SB := Test.sum Finset.univ (fun i _ => (hB i).deriv (ajA i))
  have he : C.adjoint φ = fun y => -D (0, 1) φ y - SA y - SB y + Z y := rfl
  rw [he, kBD ((((hφ.deriv (0, 1)).neg.sub hSA).sub hSB).smooth) hZ.smooth v,
    r9Y (((hφ.deriv (0, 1)).neg.sub hSA).smooth) hSB.smooth v,
    r9Y (hφ.deriv (0, 1)).neg.smooth hSA.smooth v,
    ad4Y, kBE hφ.smooth v (0, 1), hDZ]
  have hDSA : D v SA = fun y =>
      (∑ i, ∑ j, D (ajA j) (D (ajA i) (A0 i j)) y) +
      (∑ i, ∑ j, D (ajA j) (D (ajA i) (A1 i j)) y) := by
    rw [show D v SA = fun y => ∑ i, D v
      (fun x => ∑ j, D (ajA j) (D (ajA i) (A i j)) x) y from
      nAx Finset.univ (fun i _ => (Test.sum Finset.univ
        (fun j _ => ((hA i j).deriv (ajA i)).deriv (ajA j))).smooth) v]
    simp_rw [nAx Finset.univ (fun j _ =>
      (((hA _ j).deriv (ajA _)).deriv (ajA j)).smooth) v, hDA]
    funext y
    simp only [Finset.sum_add_distrib]
  have hDSB : D v SB = fun y => (∑ i, D (ajA i) (B0 i) y) +
      (∑ i, D (ajA i) (B1 i) y) := by
    rw [show D v SB = fun y => ∑ i, D v (D (ajA i) (B i)) y from
      nAx Finset.univ (fun i _ => ((hB i).deriv (ajA i)).smooth) v]
    simp_rw [hDB]
    funext y
    simp only [Finset.sum_add_distrib]
  rw [hDSA, hDSB]
  funext y
  unfold Coefficients.adjoint A0 A1 B0 B1 D ait wW
  ring
private def pair (f ψ : l9 n → ℝ) : ℝ := ∫ y, f y * ψ y
private theorem pair_add {f ψ θ : l9 n → ℝ}
    (hf : LocallyIntegrableOn f U volume) (hψ : Test U ψ) (hθ : Test U θ) :
    pair f (fun y => ψ y + θ y) = pair f ψ + pair f θ := by
  simp only [pair, mul_add]
  exact integral_add (hψ.integrable_mul hf) (hθ.integrable_mul hf)
private theorem r9Z {f ψ θ : l9 n → ℝ}
    (hf : LocallyIntegrableOn f U volume) (hψ : Test U ψ) (hθ : Test U θ) :
    pair f (fun y => ψ y - θ y) = pair f ψ - pair f θ := by
  simp only [pair, mul_sub]
  exact integral_sub (hψ.integrable_mul hf) (hθ.integrable_mul hf)
private theorem nAz {ι : Type*} (s : Finset ι)
    {f : l9 n → ℝ} {ψ : ι → l9 n → ℝ}
    (hf : LocallyIntegrableOn f U volume) (hψ : ∀ i ∈ s, Test U (ψ i)) :
    pair f (fun y => ∑ i ∈ s, ψ i y) = ∑ i ∈ s, pair f (ψ i) := by
  simp only [pair, Finset.mul_sum]
  exact integral_finsetSum s (fun i hi => (hψ i hi).integrable_mul hf)
private theorem i9X {f g : l9 n → ℝ} (v : l9 n)
    (aaj : ∀ ψ : l9 n → ℝ, Qc ℝ ∞ ψ → Qb ψ →
      tsupport ψ ⊆ U → (∫ y in U, ψ y * g y) = -(∫ y in U, D v ψ y * f y))
    {ψ : l9 n → ℝ} (hψ : Test U ψ) : pair g ψ = -pair f (D v ψ) := by
  have hh := aaj ψ hψ.smooth hψ.compact hψ.subset
  simp only [mul_comm] at hh
  rw [hψ.r9X, (hψ.deriv v).r9X] at hh
  exact hh
theorem ad4G
    {n : ℕ} {U : Set (l9 n)} (hU : IsOpen U)
    {C : Coefficients n} (hC : C.bv3 U)
    {u w f f_v : l9 n → ℝ}
    (hu : LocallyIntegrableOn u U volume)
    (hf : LocallyIntegrableOn f U volume)
    (hf_v : LocallyIntegrableOn f_v U volume)
    (heq : ∀ ψ : l9 n → ℝ, Qc ℝ ∞ ψ → Qb ψ →
      tsupport ψ ⊆ U → (∫ y, u y * C.adjoint ψ y) = ∫ y, ψ y * f y)
    {g : Fin n → l9 n → ℝ}
    {H : Fin n → Fin n → l9 n → ℝ} (v : l9 n)
    (hg : ∀ i, LocallyIntegrableOn (g i) U volume)
    (hH : ∀ i j, LocallyIntegrableOn (H i j) U volume)
    (hw : LocallyIntegrableOn w U volume)
    (g3x : ∀ i (ψ : l9 n → ℝ), Qc ℝ ∞ ψ →
      Qb ψ → tsupport ψ ⊆ U →
      (∫ y in U, ψ y * g i y) = -(∫ y in U, wW i ψ y * u y))
    (nAu : ∀ i j (ψ : l9 n → ℝ), Qc ℝ ∞ ψ →
      Qb ψ → tsupport ψ ⊆ U →
      (∫ y in U, ψ y * H i j y) = -(∫ y in U, wW i ψ y * g j y))
    (ad43 : ∀ ψ : l9 n → ℝ, Qc ℝ ∞ ψ →
      Qb ψ → tsupport ψ ⊆ U →
      (∫ y in U, ψ y * w y) = -(∫ y in U, fderiv ℝ ψ y v * u y))
    (ad44 : ∀ ψ : l9 n → ℝ, Qc ℝ ∞ ψ →
      Qb ψ → tsupport ψ ⊆ U →
      (∫ y in U, ψ y * f_v y) = -(∫ y in U, fderiv ℝ ψ y v * f y))
    {φ : l9 n → ℝ} (hφ : Qc ℝ ∞ φ)
    (hφc : Qb φ) (hφU : tsupport φ ⊆ U) :
    (∫ y, w y * C.adjoint φ y) =
      ∫ y, φ y * (f_v y +
        (∑ i, ∑ j, fderiv ℝ (C.principal i j) y v * H i j y) -
        (∑ i, fderiv ℝ (C.drift i) y v * g i y) - fderiv ℝ C.zeroth y v * u y) := by
  have Tφ : Test U φ := ⟨hφ, hφc, hφU⟩
  let A := fun i j y => D v (C.principal i j) y * φ y
  let B := fun i y => D v (C.drift i) y * φ y
  let Z := fun y => D v C.zeroth y * φ y
  have TA (i j) : Test U (A i j) := Tφ.mul hU (i9W hU (hC.1 i j) v)
  have TB (i) : Test U (B i) := Tφ.mul hU (i9W hU (hC.2.1 i) v)
  have TZ : Test U Z := Tφ.mul hU (i9W hU hC.2.2 v)
  let SA := fun y => ∑ i, ∑ j, D (ajA j) (D (ajA i) (A i j)) y
  let SB := fun y => ∑ i, D (ajA i) (B i) y
  have TSA : Test U SA := Test.sum Finset.univ (fun i _ => Test.sum Finset.univ
    (fun j _ => ((TA i j).deriv (ajA i)).deriv (ajA j)))
  have TSB : Test U SB := Test.sum Finset.univ (fun i _ => (TB i).deriv (ajA i))
  have nAB : Test U (C.adjoint (D v φ)) := (Tφ.deriv v).adjoint hU hC
  have hcancel : pair u (C.adjoint (D v φ)) = pair f (D v φ) := by
    simpa only [pair, mul_comm] using
      heq (D v φ) (Tφ.deriv v).smooth (Tφ.deriv v).compact (Tφ.deriv v).subset
  have hfderiv := i9X v ad44 Tφ
  have gGr := i9X v ad43 (Tφ.adjoint hU hC)
  have hexpand : pair u (D v (C.adjoint φ)) =
      pair u (C.adjoint (D v φ)) - pair u SA - pair u SB + pair u Z := by
    rw [ad4Z hU hC Tφ v]
    exact (pair_add hu ((nAB.sub TSA).sub TSB) TZ).trans
      (by rw [r9Z hu (nAB.sub TSA) TSB, r9Z hu nAB TSA])
  have ad45 (i j) : pair u (D (ajA j) (D (ajA i) (A i j))) =
      pair (H i j) (A i j) := by
    have h1 := i9X (ajA j) (g3x j) ((TA i j).deriv (ajA i))
    have h2 := i9X (ajA i) (nAu i j) (TA i j)
    linarith only [h1, h2]
  have ad46 (i) : pair u (D (ajA i) (B i)) = -pair (g i) (B i) := by
    have h1 := i9X (ajA i) (g3x i) (TB i)
    linarith only [h1]
  have hSA : pair u SA = ∑ i, ∑ j, pair (H i j) (A i j) := by
    rw [show pair u SA = ∑ i, pair u (fun y =>
      ∑ j, D (ajA j) (D (ajA i) (A i j)) y) from
      nAz Finset.univ hu (fun i _ => Test.sum Finset.univ
        (fun j _ => ((TA i j).deriv (ajA i)).deriv (ajA j)))]
    simp_rw [nAz Finset.univ hu (fun j _ =>
      ((TA _ j).deriv (ajA _)).deriv (ajA j)), ad45]
  have hSB : pair u SB = -(∑ i, pair (g i) (B i)) := by
    rw [show pair u SB = ∑ i, pair u (D (ajA i) (B i)) from
      nAz Finset.univ hu (fun i _ => (TB i).deriv (ajA i))]
    simp only [ad46, Finset.sum_neg_distrib]
  rw [hexpand, hcancel, hSA, hSB] at gGr
  have hHA (i j) : Integrable (fun y => H i j y * A i j y) := (TA i j).integrable_mul (hH i j)
  have hgB (i) : Integrable (fun y => g i y * B i y) := (TB i).integrable_mul (hg i)
  have huZ : Integrable (fun y => u y * Z y) := TZ.integrable_mul hu
  have f62 : Integrable (fun y => ∑ i, ∑ j, H i j y * A i j y) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hHA i j))
  have nAC : Integrable (fun y => ∑ i, g i y * B i y) :=
    integrable_finsetSum _ (fun i _ => hgB i)
  have hpoint (y) : φ y * ((∑ i, ∑ j, fderiv ℝ (C.principal i j) y v * H i j y) -
      (∑ i, fderiv ℝ (C.drift i) y v * g i y) - fderiv ℝ C.zeroth y v * u y) =
      (∑ i, ∑ j, H i j y * A i j y) - (∑ i, g i y * B i y) - u y * Z y := by
    simp only [A, B, Z, D, mul_sub, Finset.mul_sum]
    congr 1
    · congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      · apply Finset.sum_congr rfl
        intro i hi
        ring
    · ring
  have hright : (∫ y, φ y * ((∑ i, ∑ j, fderiv ℝ (C.principal i j) y v * H i j y) -
        (∑ i, fderiv ℝ (C.drift i) y v * g i y) - fderiv ℝ C.zeroth y v * u y)) =
      (∑ i, ∑ j, pair (H i j) (A i j)) - (∑ i, pair (g i) (B i)) - pair u Z := by
    calc
      _ = ∫ y, (∑ i, ∑ j, H i j y * A i j y) - (∑ i, g i y * B i y) - u y * Z y := by
        apply integral_congr_ae
        filter_upwards [] with y
        exact hpoint y
      _ = _ := by
        have h1 := integral_sub (f62.sub nAC) huZ
        have h2 := integral_sub f62 nAC
        simp only [Pi.sub_apply] at h1 h2
        rw [h1, h2,
          integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hHA i j)),
          integral_finsetSum _ (fun i _ => hgB i)]
        simp_rw [integral_finsetSum _ (fun j _ => hHA _ j)]
        rfl
  have ad47 : Integrable (fun y => φ y *
      ((∑ i, ∑ j, fderiv ℝ (C.principal i j) y v * H i j y) -
        (∑ i, fderiv ℝ (C.drift i) y v * g i y) - fderiv ℝ C.zeroth y v * u y)) :=
    ((f62.sub nAC).sub huZ).congr (Filter.Eventually.of_forall fun y => (hpoint y).symm)
  have kL : (∫ y, φ y * (f_v y +
      (∑ i, ∑ j, fderiv ℝ (C.principal i j) y v * H i j y) -
        (∑ i, fderiv ℝ (C.drift i) y v * g i y) - fderiv ℝ C.zeroth y v * u y)) =
      pair f_v φ + ∫ y, φ y *
      ((∑ i, ∑ j, fderiv ℝ (C.principal i j) y v * H i j y) -
        (∑ i, fderiv ℝ (C.drift i) y v * g i y) - fderiv ℝ C.zeroth y v * u y) := by
    calc
      _ = ∫ y, f_v y * φ y + φ y *
          ((∑ i, ∑ j, fderiv ℝ (C.principal i j) y v * H i j y) -
            (∑ i, fderiv ℝ (C.drift i) y v * g i y) - fderiv ℝ C.zeroth y v * u y) := by
        apply integral_congr_ae
        filter_upwards [] with y
        ring
      _ = _ := integral_add (Tφ.integrable_mul hf_v) ad47
  rw [kL, hright]
  change pair w (C.adjoint φ) = _
  linarith only [gGr, hfderiv]
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
set_option autoImplicit true
open Set MeasureTheory
open scoped ContDiff
namespace Poincare.Analysis.acI.aq7.Canonical
theorem r9N
    {n : ℕ} {U : Set (l9 n)} (hU : IsOpen U)
    {q u w : l9 n → ℝ} (hq : Qc ℝ ∞ q) (v : l9 n)
    (hu : LocallyIntegrableOn u U volume)
    (hw : LocallyIntegrableOn w U volume)
    (aaj : ∀ ψ : l9 n → ℝ, Qc ℝ ∞ ψ →
      Qb ψ → tsupport ψ ⊆ U →
      (∫ y in U, ψ y * w y) = -(∫ y in U, fderiv ℝ ψ y v * u y)) :
    LocallyIntegrableOn (fun y => q y * u y) U volume ∧
    LocallyIntegrableOn (fun y => fderiv ℝ q y v * u y + q y * w y) U volume ∧
    ∀ φ : l9 n → ℝ, Qc ℝ ∞ φ → Qb φ → tsupport φ ⊆ U →
      (∫ y in U, φ y * (fderiv ℝ q y v * u y + q y * w y)) =
        -(∫ y in U, fderiv ℝ φ y v * (q y * u y)) := by
  have hDq : Qc ℝ ∞ (fun y => fderiv ℝ q y v) :=
    (hq.fderiv_right (by simp)).clm_apply contDiff_const
  have hqu : LocallyIntegrableOn (fun y => q y * u y) U volume :=
    hu.continuousOn_mul hq.continuous.continuousOn hU.isLocallyClosed
  have hqw : LocallyIntegrableOn (fun y => q y * w y) U volume :=
    hw.continuousOn_mul hq.continuous.continuousOn hU.isLocallyClosed
  have nAD : LocallyIntegrableOn (fun y => fderiv ℝ q y v * u y) U volume :=
    hu.continuousOn_mul hDq.continuous.continuousOn hU.isLocallyClosed
  refine ⟨hqu, nAD.add hqw, ?_⟩
  intro φ hφ hφc hφU
  have cNx {a ψ : l9 n → ℝ} (ha : LocallyIntegrableOn a U volume)
      (hψ : Qc ℝ ∞ ψ) (hψc : Qb ψ) (hψU : tsupport ψ ⊆ U) :
      Integrable (fun y => ψ y * a y) (volume.restrict U) := by
    have hi : Integrable (fun y => ψ y * a y) := by
      apply (integrableOn_iff_integrable_of_support_subset
        ((Function.support_mul_subset_left ψ a).trans (subset_tsupport ψ))).mp
      exact (ha.integrableOn_compact_subset hψU hψc).continuousOn_mul
        hψ.continuous.continuousOn hψc
    exact hi.integrableOn
  have hDφ : Qc ℝ ∞ (fun y => fderiv ℝ φ y v) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have af3 := aaj (fun y => q y * φ y) (hq.mul hφ) hφc.mul_left
    (tsupport_mul_subset_right.trans hφU)
  have hder (y : l9 n) :
      fderiv ℝ (fun z => q z * φ z) y v = fderiv ℝ q y v * φ y + q y * fderiv ℝ φ y v := by
    rw [fderiv_fun_mul (hq.differentiable (by simp) y) (hφ.differentiable (by simp) y)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have hsplit : (∫ y in U, fderiv ℝ (fun z => q z * φ z) y v * u y) =
      (∫ y in U, φ y * (fderiv ℝ q y v * u y)) +
        ∫ y in U, fderiv ℝ φ y v * (q y * u y) := by
    calc
      _ = ∫ y in U, φ y * (fderiv ℝ q y v * u y) +
          fderiv ℝ φ y v * (q y * u y) := by
        apply integral_congr_ae
        filter_upwards [] with y
        rw [hder]
        ring
      _ = _ := integral_add (cNx nAD hφ hφc hφU)
        (cNx hqu hDφ (hφc.fderiv_apply ℝ v)
          ((tsupport_fderiv_apply_subset ℝ v).trans hφU))
  have hleft : (∫ y in U, (q y * φ y) * w y) = ∫ y in U, φ y * (q y * w y) := by
    apply integral_congr_ae
    filter_upwards [] with y
    ring
  rw [hleft, hsplit] at af3
  simp only [mul_add]
  rw [integral_add (cNx nAD hφ hφc hφU) (cNx hqw hφ hφc hφU)]
  linarith only [af3]
end Poincare.Analysis.acI.aq7.Canonical
end
section
set_option autoImplicit true
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ContDiff Topology Convolution
noncomputable section
namespace Poincare.Analysis.acI.aq7.Canonical
variable {n : ℕ} {U V K : Set (l9 n)}
local instance : (volume : Measure (l9 n)).IsAddHaarMeasure := by
  change ((volume : Measure (Euclid n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance
private theorem r9o (η f : l9 n → ℝ) :
    asz η f = f ⋆[lsmul ℝ ℝ, volume] η := by
  funext z
  simp only [asz, convolution_def, lsmul_apply, smul_eq_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  exact mul_comm _ _
theorem g3t {η f : l9 n → ℝ}
    (hf : LocallyIntegrable f volume) (hη : Qc ℝ ∞ η)
    (hηc : Qb η) : Qc ℝ ∞ (asz η f) := by
  rw [r9o]
  exact hηc.contDiff_convolution_right (lsmul ℝ ℝ) hf hη
theorem kBp {η f : l9 n → ℝ}
    (hf : LocallyIntegrable f volume) (hη : Qc ℝ ∞ η)
    (hηc : Qb η) (z v : l9 n) :
    fderiv ℝ (asz η f) z v =
      asz (fun y => fderiv ℝ η y v) f z := by
  rw [r9o,
    (hηc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hf (hη.of_le (by simp)) z).fderiv]
  rw [convolution_precompR_apply _ hf (hηc.fderiv ℝ)
    (hη.continuous_fderiv (by simp))]
  simp only [convolution_def, lsmul_apply, smul_eq_mul, asz]
  apply integral_congr_ae
  filter_upwards [] with y
  exact mul_comm _ _
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
set_option autoImplicit true
open MeasureTheory Set
open scoped ContDiff Topology
noncomputable section
namespace Poincare.Analysis.acI.aq7.Canonical
variable {n : ℕ}
local instance : (volume : Measure (l9 n)).IsAddHaarMeasure := by
  change ((volume : Measure (Euclid n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance
private theorem nz2
    {v : l9 n → ℝ} (hv : Qc ℝ ∞ v)
    (hvc : Qb v) (i j k l : Fin n) :
    Integrable (fun z => akD i j v z * akD k l v z) volume := by
  apply (dwh hv i j).continuous.mul
    (dwh hv k l).continuous |>.integrable_of_hasCompactSupport
  exact (fAM i j hvc).mul_right
private theorem ad2U
    {v : l9 n → ℝ} (hv : Qc ℝ ∞ v)
    (hvc : Qb v) :
    (∫ z, (∑ k, akD k k v z) ^ 2) =
      ∫ z, ∑ i, ∑ j, (akD i j v z) ^ 2 := by
  have hdiag (i j : Fin n) := r9p hv hvc i i j
  have hprod (i j : Fin n) :
      Integrable (fun z => akD i i v z * akD j j v z) volume :=
    nz2 hv hvc i i j j
  have hsq :
      Integrable (fun z => (∑ k, akD k k v z) ^ 2) volume := by
    have aEM : (fun z => (∑ k, akD k k v z) ^ 2) =
        (fun z => ∑ k, ∑ l, akD k k v z * akD l l v z) := by
      funext z
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
    rw [aEM]
    apply integrable_finsetSum
    intro k hk
    apply integrable_finsetSum
    intro l hl
    exact hprod k l
  have aEM : (fun z => (∑ k, akD k k v z) ^ 2) =
      (fun z => ∑ k, ∑ l, akD k k v z * akD l l v z) := by
    funext z
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
  have ad2V (k : Fin n) :
      (∫ z, ∑ l, akD k k v z * akD l l v z) =
        ∑ l, ∫ z, akD k k v z * akD l l v z := by
    rw [integral_finsetSum Finset.univ]
    intro l hl
    exact hprod k l
  have ad2W (i : Fin n) :
      (∫ z, ∑ j, (akD i j v z) ^ 2) =
        ∑ j, ∫ z, (akD i j v z) ^ 2 := by
    rw [integral_finsetSum Finset.univ]
    intro j hj
    exact i9K hv hvc i j
  have ad2X (i : Fin n) :
      Integrable (fun z => ∑ j, (akD i j v z) ^ 2) volume := by
    apply integrable_finsetSum
    intro j hj
    exact i9K hv hvc i j
  calc
    (∫ z, (∑ k, akD k k v z) ^ 2) =
        ∫ z, ∑ k, ∑ l, akD k k v z * akD l l v z := by
      rw [aEM]
    _ = ∑ k, ∑ l, ∫ z, akD k k v z * akD l l v z := by
      rw [integral_finsetSum Finset.univ]
      · simp_rw [ad2V]
      · intro k hk
        apply integrable_finsetSum
        intro l hl
        exact hprod k l
    _ = ∑ k, ∑ l, ∫ z, akD k l v z * akD k l v z := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro l hl
      rw [hdiag k l]
    _ = ∫ z, ∑ i, ∑ j, (akD i j v z) ^ 2 := by
      rw [integral_finsetSum Finset.univ]
      · simp_rw [ad2W]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        simp only [pow_two]
      · intro i hi
        exact ad2X i
private theorem cGg
    {v : l9 n → ℝ} (hvc : Qb v) :
    Qb (fun z => ∑ k, akD k k v z) := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => exact HasCompactSupport.zero
  | @insert k s hks ih =>
      simp only [Finset.sum_insert hks]
      exact (fAM k k hvc).add ih
private theorem kBq
    {v : l9 n → ℝ} (hv : Qc ℝ ∞ v) :
    Qc ℝ ∞ (fun z => ∑ k, akD k k v z) :=
  ContDiff.sum (fun k _ => dwh hv k k)
private theorem ad2Y
    {v : l9 n → ℝ} (hv : Qc ℝ ∞ v)
    (hvc : Qb v) :
    Integrable (fun z => (∑ k, akD k k v z) ^ 2) volume := by
  have h := (kBq hv).continuous.mul (kBq hv).continuous
  have hi := h.integrable_of_hasCompactSupport (μ := (volume : Measure (l9 n)))
    (cGg hvc).mul_left
  convert hi using 1
  ext z
  simp only [pow_two, Pi.mul_apply]
private theorem ad2Z
    {A : Fin n → Fin n → ℝ} {v : l9 n → ℝ}
    (hv : Qc ℝ ∞ v) (hvc : Qb v) :
    Integrable (fun z => a43 A v z * (∑ k, akD k k v z)) volume := by
  have h := (g3u (A := A) hv).continuous.mul
    (kBq hv).continuous
  exact h.integrable_of_hasCompactSupport
    (nz3 hvc).mul_right
private theorem ad20
    {A : Fin n → Fin n → ℝ} {κ : ℝ} {v : l9 n → ℝ}
    (hv : Qc ℝ ∞ v) (hvc : Qb v) :
    Integrable (fun z =>
      (a43 A v z - κ * (∑ k, akD k k v z)) ^ 2) volume := by
  have hp : Qc ℝ ∞ (fun z => a43 A v z -
      κ * (∑ k, akD k k v z)) :=
    (g3u (A := A) hv).sub
      (contDiff_const.mul (kBq hv))
  have hs : Qb (fun z => a43 A v z -
      κ * (∑ k, akD k k v z)) := by
    exact (nz3 hvc).sub
      (cGg hvc).mul_left
  have hi := hp.continuous.mul hp.continuous |>.integrable_of_hasCompactSupport
    (μ := (volume : Measure (l9 n))) hs.mul_left
  convert hi using 1
  ext z
  simp only [pow_two, Pi.mul_apply]
theorem ad21
    {A : Fin n → Fin n → ℝ} {κ : ℝ} {v : l9 n → ℝ}
    (hv : Qc ℝ ∞ v) (hvc : Qb v) (_hκ : 0 ≤ κ)
    (aZT : ∀ ξ : Euclid n, κ * ‖ξ‖ ^ 2 ≤
      ∑ i, ∑ j, A i j * ξ i * ξ j) :
    κ * (∫ z, ∑ i, ∑ j, (akD i j v z) ^ 2) ≤
      ∫ z, a43 A v z * (∑ k, akD k k v z) := by
  have hleft : Integrable
      (fun z => κ * (∑ i, ∑ j, (akD i j v z) ^ 2)) volume := by
    have hi : Integrable (fun z => ∑ i, ∑ j, (akD i j v z) ^ 2) volume := by
      apply integrable_finsetSum
      intro i hi
      apply integrable_finsetSum
      intro j hj
      exact i9K hv hvc i j
    exact hi.const_mul κ
  have hterm (k i j : Fin n) :
      Integrable (fun z => A i j * akD i k v z * akD j k v z) volume := by
    have hi := nz2 hv hvc i k j k
    have hc := hi.const_mul (A i j)
    exact hc.congr (Filter.Eventually.of_forall (fun z => by ring))
  have hright : Integrable
      (fun z => ∑ k, ∑ i, ∑ j,
        A i j * akD i k v z * akD j k v z) volume := by
    apply integrable_finsetSum
    intro k hk
    apply integrable_finsetSum
    intro i hi
    apply integrable_finsetSum
    intro j hj
    exact hterm k i j
  have hpoint : ∀ z,
      κ * (∑ i, ∑ j, (akD i j v z) ^ 2) ≤
        ∑ k, ∑ i, ∑ j,
          A i j * akD i k v z * akD j k v z := by
    intro z
    have hcol (k : Fin n) :
        κ * (∑ i, (akD i k v z) ^ 2) ≤
          ∑ i, ∑ j, A i j * akD i k v z * akD j k v z := by
      have h := aZT (WithLp.toLp 2 (fun i => akD i k v z))
      simpa only [EuclideanSpace.real_norm_sq_eq, PiLp.toLp_apply] using h
    have hsymm :
        κ * (∑ i, ∑ j, (akD i j v z) ^ 2) =
          ∑ k, κ * (∑ i, (akD i k v z) ^ 2) := by
      rw [Finset.sum_comm, Finset.mul_sum]
    rw [hsymm]
    exact Finset.sum_le_sum (fun k hk => hcol k)
  have hmono := integral_mono_ae hleft hright
    (Filter.Eventually.of_forall hpoint)
  have ad22 :
      (∫ z, ∑ k, ∑ i, ∑ j,
        A i j * akD i k v z * akD j k v z) =
      ∫ z, a43 A v z * (∑ k, akD k k v z) := by
    have a4A :
        (∫ z, ∑ k, ∑ i, ∑ j,
          A i j * akD i k v z * akD j k v z) =
        ∑ k, ∑ i, ∑ j,
          A i j * (∫ z, akD i k v z * akD j k v z) := by
      have hinner (k : Fin n) :
          (∫ z, ∑ i, ∑ j,
            A i j * akD i k v z * akD j k v z) =
          ∑ i, ∑ j,
            A i j * (∫ z, akD i k v z * akD j k v z) := by
        have kJw (i : Fin n) :
          (∫ z, ∑ j, A i j * akD i k v z * akD j k v z) =
              ∑ j, A i j * (∫ z, akD i k v z * akD j k v z) := by
          convert (integral_finsetSum Finset.univ (fun j hj => hterm k i j)) using 1
          apply Finset.sum_congr rfl
          intro j hj
          rw [← integral_const_mul]
          congr 1
          funext z
          ring
        rw [integral_finsetSum Finset.univ]
        · simp_rw [kJw]
        · intro i hi
          apply integrable_finsetSum
          intro j hj
          exact hterm k i j
      rw [integral_finsetSum Finset.univ]
      · simp_rw [hinner]
      · intro k hk
        apply integrable_finsetSum
        intro i hi
        apply integrable_finsetSum
        intro j hj
        exact hterm k i j
    calc
      _ = ∑ k, ∑ i, ∑ j,
          A i j * (∫ z, akD i k v z * akD j k v z) := a4A
      _ = ∑ k, ∑ i, ∑ j,
          A i j * (∫ z, akD i j v z * akD k k v z) := by
        apply Finset.sum_congr rfl
        intro k hk
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        rw [r9p hv hvc i j k]
      _ = ∫ z, a43 A v z * (∑ k, akD k k v z) := by
        have h5E :
            (fun z => a43 A v z * (∑ k, akD k k v z)) =
              (fun z => ∑ i, ∑ j, ∑ k,
                A i j * akD i j v z * akD k k v z) := by
          funext z
          simp only [a43]
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mul_sum]
        rw [h5E]
        have nz4 (i j k : Fin n) :
            Integrable (fun z => A i j * akD i j v z * akD k k v z) volume := by
          have hi := (nz2 hv hvc i j k k).const_mul (A i j)
          convert hi using 1
          ext z
          ring
        have ad23 (i j : Fin n) :
            (∫ z, ∑ k, A i j * akD i j v z * akD k k v z) =
              ∑ k, A i j * (∫ z, akD i j v z * akD k k v z) := by
          convert (integral_finsetSum Finset.univ (fun k hk => nz4 i j k)) using 1
          apply Finset.sum_congr rfl
          intro k hk
          rw [← integral_const_mul]
          congr 1
          funext z
          ring
        have ad24 (i : Fin n) :
            (∫ z, ∑ j, ∑ k,
              A i j * akD i j v z * akD k k v z) =
              ∑ j, ∑ k, A i j * (∫ z, akD i j v z * akD k k v z) := by
          have ad25 (j : Fin n) := ad23 i j
          have kO1 (j : Fin n) :
              Integrable (fun z => ∑ k,
                A i j * akD i j v z * akD k k v z) volume := by
            apply integrable_finsetSum
            intro k hk
            exact nz4 i j k
          convert (integral_finsetSum Finset.univ
            (fun j hj => kO1 j)) using 1
          simp_rw [ad25]
        have dmg (i : Fin n) :
            Integrable (fun z => ∑ j, ∑ k,
              A i j * akD i j v z * akD k k v z) volume := by
          apply integrable_finsetSum
          intro j hj
          apply integrable_finsetSum
          intro k hk
          exact nz4 i j k
        have hout := integral_finsetSum Finset.univ (fun i hi => dmg i)
        have hfinal :
            (∫ z, ∑ i, ∑ j, ∑ k,
              A i j * akD i j v z * akD k k v z) =
              ∑ i, ∑ j, ∑ k,
                A i j * (∫ z, akD i j v z * akD k k v z) := by
          calc
            _ = ∑ i, ∫ z, ∑ j, ∑ k,
                A i j * akD i j v z * akD k k v z := hout
            _ = ∑ i, ∑ j, ∑ k,
                A i j * (∫ z, akD i j v z * akD k k v z) := by
              apply Finset.sum_congr rfl
              intro i hi
              exact ad24 i
        calc
          _ = ∑ i, ∑ k, ∑ j,
              A i j * (∫ z, akD i j v z * akD k k v z) := by
            rw [Finset.sum_comm]
          _ = ∑ i, ∑ j, ∑ k,
              A i j * (∫ z, akD i j v z * akD k k v z) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.sum_comm]
          _ = _ := hfinal.symm
  rw [ad22] at hmono
  simpa only [integral_const_mul] using hmono
theorem ad26
    {A : Fin n → Fin n → ℝ} {κ : ℝ} {v : l9 n → ℝ}
    (hv : Qc ℝ ∞ v) (hvc : Qb v) (hκ : 0 ≤ κ)
    (aZT : ∀ ξ : Euclid n, κ * ‖ξ‖ ^ 2 ≤
      ∑ i, ∑ j, A i j * ξ i * ξ j) :
    κ ^ 2 * (∫ z, ∑ i, ∑ j, (akD i j v z) ^ 2) ≤
      ∫ z, (a43 A v z) ^ 2 := by
  have bOR := nz5 (A := A) hv hvc
  have d22 := ad2Y hv hvc
  have mD := ad2Z (A := A) hv hvc
  have hdiff := ad20 (A := A) (κ := κ) hv hvc
  have kdk := mD.const_mul (2 * κ)
  have hD2 := d22.const_mul (κ ^ 2)
  have hsub : Integrable (fun z => (a43 A v z) ^ 2 -
      (2 * κ) * (a43 A v z * (∑ k, akD k k v z))) volume := by
    have hi := bOR.sub kdk
    exact hi.congr (Filter.Eventually.of_forall (fun z => by rfl))
  have hexpand :
      (∫ z, (a43 A v z - κ * (∑ k, akD k k v z)) ^ 2) =
        (∫ z, (a43 A v z) ^ 2) -
          2 * κ * (∫ z, a43 A v z * (∑ k, akD k k v z)) +
          κ ^ 2 * (∫ z, (∑ k, akD k k v z) ^ 2) := by
    have hpoint :
        (fun z => (a43 A v z - κ * (∑ k, akD k k v z)) ^ 2) =
          (fun z => (a43 A v z) ^ 2 -
            (2 * κ) * (a43 A v z * (∑ k, akD k k v z)) +
            κ ^ 2 * (∑ k, akD k k v z) ^ 2) := by
      funext z
      ring
    rw [hpoint]
    rw [integral_add hsub hD2,
      integral_sub bOR kdk, integral_const_mul, integral_const_mul]
  have hnonneg :
      0 ≤ (∫ z, (a43 A v z - κ * (∑ k, akD k k v z)) ^ 2) := by
    apply integral_nonneg
    intro z
    exact sq_nonneg _
  have afGa := ad21 hv hvc hκ aZT
  have hdiag := ad2U hv hvc
  rw [hexpand, hdiag] at hnonneg
  nlinarith
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
set_option autoImplicit true
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology ContDiff
set_option maxHeartbeats 1000000
noncomputable section
namespace Poincare.Analysis.acI.aq7.Interior
open Poincare.Analysis.acI.aq7
open Poincare.Analysis.acI.aq7.Canonical
variable {n : ℕ} {U : Set (l9 n)}
local instance : Measure.IsAddHaarMeasure (volume : Measure (l9 n)) := by
  change ((volume : Measure (Euclid n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance
theorem kBt
    (hU : IsOpen U) {C : Coefficients n} (hC : C.bv3 U)
    {u : l9 n → ℝ} (hu : Ql u U)
    (hw : cg6 C u U) {z : l9 n} (hz : z ∈ U) :
    ∃ (V : Set (l9 n)) (C' : Coefficients n) (u' : l9 n → ℝ),
      IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧
      C'.bv3 (Set.univ : Set (l9 n)) ∧
      (∀ i j, Qb (C'.principal i j)) ∧
      (∀ i, Qb (C'.drift i)) ∧
      Qb C'.zeroth ∧ Qe u' ∧ Qb u' ∧
      (∀ i j, EqOn (C'.principal i j) (C.principal i j) V) ∧
      (∀ i, EqOn (C'.drift i) (C.drift i) V) ∧
      EqOn C'.zeroth C.zeroth V ∧ EqOn u' u V ∧
      cg6 C' u' V := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
  let χ : ContDiffBump z :=
    { rIn := δ / 4
      rOut := δ / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let V : Set (l9 n) := ball z χ.rIn
  have hV : IsOpen V := isOpen_ball
  have hzV : z ∈ V := mem_ball_self χ.rIn_pos
  have hVU : V ⊆ U := by
    intro y hy
    apply hδU
    exact lt_trans hy (by change δ / 4 < δ; linarith)
  have hχU : tsupport χ ⊆ U := by
    rw [χ.tsupport_eq]
    intro y hy
    apply hδU
    exact lt_of_le_of_lt (mem_closedBall.mp hy) (by
      change δ / 2 < δ
      linarith)
  let ext (q : l9 n → ℝ) : l9 n → ℝ := fun y => χ y * q y
  have nAd {q : l9 n → ℝ} (hq : Qf ℝ ∞ q U) :
      Qc ℝ ∞ (ext q) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport (ext q)
    · have hyU : y ∈ U := hχU (tsupport_mul_subset_left hy)
      exact χ.contDiff.contDiffAt.mul ((hq y hyU).contDiffAt (hU.mem_nhds hyU))
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hy)
  have r9D {q : l9 n → ℝ} (hq : Ql q U) :
      Qe (ext q) := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ tsupport (ext q)
    · have hyU : y ∈ U := hχU (tsupport_mul_subset_left hy)
      exact χ.continuous.continuousAt.mul (hq.continuousAt (hU.mem_nhds hyU))
    · exact continuousAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hy)
  have fAO {q : l9 n → ℝ} : EqOn (ext q) q V := by
    intro y hy
    simp only [ext, χ.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
  have ext_support {q : l9 n → ℝ} : Qb (ext q) :=
    χ.hasCompactSupport.mul_right
  let C' : Coefficients n :=
    { principal := fun i j => ext (C.principal i j)
      drift := fun i => ext (C.drift i)
      zeroth := ext C.zeroth }
  let u' := ext u
  have ad3H : C'.bv3 (Set.univ : Set (l9 n)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      exact nAd (hC.1 i j) |>.contDiffOn
    · intro i
      exact nAd (hC.2.1 i) |>.contDiffOn
    · exact nAd hC.2.2 |>.contDiffOn
  have ad3I : cg6 C' u' V := by
    have hzero {g : l9 n → ℝ} {y : l9 n} (hy : y ∉ tsupport g)
        (v : l9 n) : fderiv ℝ g y v = 0 := by
      have he : g =ᶠ[𝓝 y] (fun _ : l9 n => (0 : ℝ)) :=
        notMem_tsupport_iff_eventuallyEq.mp hy
      have he' : fderiv ℝ g y =
          fderiv ℝ (fun _ : l9 n => (0 : ℝ)) y := he.fderiv_eq
      have iaR : fderiv ℝ (fun _ : l9 n => (0 : ℝ)) y = 0 := by
        exact fderiv_const_apply (𝕜 := ℝ) (E := l9 n) (F := ℝ)
          (x := y) (0 : ℝ)
      rw [iaR] at he'
      exact congrArg (fun A : l9 n →L[ℝ] ℝ => A v) he'
    have r9E {K : Coefficients n} {φ : l9 n → ℝ}
        {y : l9 n} (hy : y ∉ tsupport φ) : K.adjoint φ y = 0 := by
      simp only [Coefficients.adjoint]
      have hφ : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
      have ht : ait φ y = 0 := hzero (g := φ) hy (0, 1)
      have hs (i : Fin n) : wW i φ y = 0 := hzero (g := φ) hy _
      have hss (i j : Fin n) :
          wW j (wW i (fun x => K.principal i j x * φ x)) y = 0 := by
        apply hzero
        intro h
        apply hy
        exact (tsupport_fderiv_apply_subset ℝ (ajA i)).trans
          (tsupport_mul_subset_right) h
      have hsd (i : Fin n) :
          wW i (fun x => K.drift i x * φ x) y = 0 := by
        have hmul : tsupport (fun x => K.drift i x * φ x) ⊆ tsupport φ :=
          tsupport_mul_subset_right
        exact hzero (g := fun x => K.drift i x * φ x) (fun h => hy (hmul h)) _
      simp only [hφ, ht, hs, hss, hsd, Finset.sum_const_zero, zero_add,
        sub_zero, zero_sub, mul_zero]
      ring
    have hfeq {a b : l9 n → ℝ} (hab : EqOn a b V) (y : l9 n)
        (hy : y ∈ V) (v : l9 n) : fderiv ℝ a y v = fderiv ℝ b y v := by
      exact congrArg (fun A : l9 n →L[ℝ] ℝ => A v)
        (hab.eventuallyEq_of_mem (hV.mem_nhds hy)).fderiv_eq
    have ad3J {φ : l9 n → ℝ} {y : l9 n} (hy : y ∈ V) :
        C'.adjoint φ y = C.adjoint φ y := by
      have hP (i j : Fin n) :
          EqOn (fun x => C'.principal i j x * φ x)
            (fun x => C.principal i j x * φ x) V := by
        intro x hx
        change C'.principal i j x * φ x = C.principal i j x * φ x
        rw [show C'.principal i j x = C.principal i j x from fAO hx]
      have hD (i : Fin n) :
          EqOn (fun x => C'.drift i x * φ x)
            (fun x => C.drift i x * φ x) V := by
        intro x hx
        change C'.drift i x * φ x = C.drift i x * φ x
        rw [show C'.drift i x = C.drift i x from fAO hx]
      have hp (i j : Fin n) :
          wW j (wW i (fun x => C'.principal i j x * φ x)) y =
            wW j (wW i (fun x => C.principal i j x * φ x)) y :=
        hfeq (fun x hx => hfeq (hP i j) x hx (ajA i)) y hy
          (ajA j)
      have hd' (i : Fin n) :
          wW i (fun x => C'.drift i x * φ x) y =
            wW i (fun x => C.drift i x * φ x) y :=
        hfeq (hD i) y hy (ajA i)
      have ioB :
          (∑ i, ∑ j, wW j (wW i
            (fun x => C'.principal i j x * φ x)) y) =
            ∑ i, ∑ j, wW j (wW i
              (fun x => C.principal i j x * φ x)) y := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        exact hp i j
      have dPq :
          (∑ i, wW i (fun x => C'.drift i x * φ x) y) =
            ∑ i, wW i (fun x => C.drift i x * φ x) y := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hd' i
      simp only [Coefficients.adjoint]
      rw [ioB, dPq, show C'.zeroth y = C.zeroth y from fAO hy]
    have ad3K : Qe u' := r9D hu
    refine ⟨ad3K.continuousOn.locallyIntegrableOn hV.measurableSet, ?_⟩
    intro φ hφ hφc hφV
    have hφU : tsupport φ ⊆ U := hφV.trans hVU
    have fNz := hw.2 φ hφ hφc hφU
    rw [← fNz]
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : y ∈ V
    · change ext u y * C'.adjoint φ y = u y * C.adjoint φ y
      rw [fAO hy, ad3J hy]
    · rw [r9E (K := C') (φ := φ) (fun h => hy (hφV h)),
        r9E (K := C) (φ := φ) (fun h => hy (hφV h))]
      simp only [mul_zero]
  refine ⟨V, C', u', hV, hzV, hVU, ad3H, ?_, ?_, ?_,
    r9D hu, ext_support, ?_, ?_, ?_, fAO, ad3I⟩
  · intro i j
    exact ext_support
  · intro i
    exact ext_support
  · exact ext_support
  · intro i j
    exact fAO
  · intro i
    exact fAO
  · exact fAO
end Poincare.Analysis.acI.aq7.Interior
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise
namespace Poincare.Analysis.Sobolev
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem aeuf
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {pr : ℝ} (d1Z : 1 ≤ pr)
    {g : α → ℝ≥0∞} (hg : AEMeasurable g ν) :
    (∫⁻ s, g s ∂ν) ^ pr ≤ ∫⁻ s, (g s) ^ pr ∂ν := by
  classical
  by_cases se0 : pr = 1
  · simp [se0]
  have c6I : 0 < pr := lt_of_lt_of_le zero_lt_one d1Z
  have aeug : 1 < pr := lt_of_le_of_ne d1Z (Ne.symm se0)
  set q : ℝ := Real.conjExponent pr with eGi
  have hHC : pr.HolderConjugate q :=
    Real.HolderConjugate.conjExponent aeug
  have aeuh : AEMeasurable (fun _ : α => (1 : ℝ≥0∞)) ν := aemeasurable_const
  have d3z :
      (∫⁻ s, g s * 1 ∂ν) ≤
        (∫⁻ s, (g s) ^ pr ∂ν) ^ (1 / pr) *
          (∫⁻ s, (1 : ℝ≥0∞) ^ q ∂ν) ^ (1 / q) := by
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := ν) hHC hg aeuh
    simpa using this
  have aeui : ∫⁻ s, (1 : ℝ≥0∞) ^ q ∂ν = 1 := by simp
  have aeuj : (∫⁻ s, g s * 1 ∂ν) = ∫⁻ s, g s ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards with s using mul_one _
  rw [aeuj] at d3z
  rw [aeui, ENNReal.one_rpow, mul_one] at d3z
  have hpow :
      (∫⁻ s, g s ∂ν) ^ pr ≤ ((∫⁻ s, (g s) ^ pr ∂ν) ^ (1 / pr)) ^ pr :=
    ENNReal.rpow_le_rpow d3z c6I.le
  refine hpow.trans ?_
  rw [← ENNReal.rpow_mul, show (1 / pr) * pr = 1 by field_simp, ENNReal.rpow_one]
omit [NeZero d] in
private lemma aeuk
    {η u : E → ℝ}
    (bKA : Qe η) (beN : Qb η)
    (elY : ∫ s, η s ∂(volume : Measure E) = 1)
    (a8w : LocallyIntegrable u volume) (x : E) :
    (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - u x =
      ∫ s, η s • (u (x - s) - u x) ∂(volume : Measure E) := by
  have gi5 : Integrable η volume :=
    bKA.integrable_of_hasCompactSupport beN
  have hCe : ConvolutionExistsAt η u x (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    beN.convolutionExists_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) bKA a8w x
  have nFt :
      Integrable (fun s : E => η s • u (x - s)) volume := by
    refine hCe.congr ?_
    filter_upwards with s using by simp [ContinuousLinearMap.lsmul_apply]
  have nFu :
      Integrable (fun s : E => η s • u x) volume := gi5.smul_const (u x)
  have h1 :
      (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x =
        ∫ s, η s • u (x - s) ∂volume := by
    simp [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply]
  have h2 : (∫ s, η s • u x ∂volume) = u x := by
    rw [show ∫ s, η s • u x ∂volume = (∫ s, η s ∂volume) • u x from
      integral_smul_const _ _]
    rw [elY, one_smul]
  have gi6 :
      ∫ s, η s • (u (x - s) - u x) ∂volume =
        (∫ s, η s • u (x - s) ∂volume) - ∫ s, η s • u x ∂volume := by
    rw [← integral_sub nFt nFu]
    congr 1; funext s; rw [smul_sub]
  rw [h1, gi6, h2]
omit [NeZero d] in
private lemma aeul
    {η u : E → ℝ}
    (bKA : Qe η) (beN : Qb η)
    (a8w : LocallyIntegrable u volume) (x : E) :
    Integrable (fun s : E => η s • (u (x - s) - u x)) volume := by
  have gi5 : Integrable η volume :=
    bKA.integrable_of_hasCompactSupport beN
  have hCe : ConvolutionExistsAt η u x (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    beN.convolutionExists_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) bKA a8w x
  have nFt :
      Integrable (fun s : E => η s • u (x - s)) volume := by
    refine hCe.congr ?_
    filter_upwards with s using by simp [ContinuousLinearMap.lsmul_apply]
  have nFu :
      Integrable (fun s : E => η s • u x) volume := gi5.smul_const (u x)
  have heq :
      (fun s : E => η s • (u (x - s) - u x)) =
        (fun s : E => η s • u (x - s)) - (fun s : E => η s • u x) := by
    funext s; rw [smul_sub]; rfl
  rw [heq]
  exact nFt.sub nFu
omit [NeZero d] in
private lemma aeum
    {η : E → ℝ} (d10 : ∀ y, 0 ≤ η y) (s : E) (r : ℝ) :
    ‖η s • r‖ = η s * ‖r‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (d10 s)]
omit [NeZero d] in
private lemma aeun
    {η u : E → ℝ}
    (bKA : Qe η) (beN : Qb η)
    (d10 : ∀ y, 0 ≤ η y)
    (elY : ∫ s, η s ∂(volume : Measure E) = 1)
    (a8w : LocallyIntegrable u volume) (x : E) :
    (‖(η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - u x‖ₑ : ℝ≥0∞) ≤
      ∫⁻ s, ENNReal.ofReal (η s) * (‖u (x - s) - u x‖ₑ : ℝ≥0∞) ∂volume := by
  classical
  have hf_eq :=
    aeuk bKA beN elY a8w x
  have aeuo :
      Integrable (fun s : E => η s • (u (x - s) - u x)) volume :=
    aeul bKA beN a8w x
  rw [hf_eq]
  have aeup :
      ‖∫ s, η s • (u (x - s) - u x) ∂volume‖ ≤
        ∫ s, ‖η s • (u (x - s) - u x)‖ ∂volume :=
    norm_integral_le_integral_norm _
  have aeuq :
      ENNReal.ofReal (∫ s, ‖η s • (u (x - s) - u x)‖ ∂volume) =
        ∫⁻ s, ENNReal.ofReal (η s) * (‖u (x - s) - u x‖ₑ : ℝ≥0∞) ∂volume := by
    rw [ofReal_integral_eq_lintegral_ofReal aeuo.norm
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
    refine lintegral_congr_ae ?_
    filter_upwards with s
    rw [aeum d10 s,
      ENNReal.ofReal_mul (d10 s)]
    congr 1
    rw [ofReal_norm]
  have aeur :
      (‖∫ s, η s • (u (x - s) - u x) ∂volume‖ₑ : ℝ≥0∞) ≤
        ENNReal.ofReal (∫ s, ‖η s • (u (x - s) - u x)‖ ∂volume) := by
    rw [Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (?_ : |∫ s, η s • (u (x - s) - u x) ∂volume| ≤
      ‖∫ s, η s • (u (x - s) - u x) ∂volume‖).trans aeup
    rw [Real.norm_eq_abs]
  exact aeur.trans (le_of_eq aeuq)
omit [NeZero d] in
theorem aeus
    {pr : ℝ} (d1Z : 1 ≤ pr)
    {η : E → ℝ}
    (bKA : Qe η) (beN : Qb η)
    (d10 : ∀ y, 0 ≤ η y)
    (elY : ∫ s, η s ∂(volume : Measure E) = 1)
    {u : E → ℝ}
    (hu_meas : Qt u)
    (a8w : LocallyIntegrable u volume) :
    ∫⁻ x, (‖(η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - u x‖ₑ : ℝ≥0∞) ^
        pr ∂volume ≤
      ∫⁻ s, ENNReal.ofReal (η s) *
        (∫⁻ x, (‖u (x - s) - u x‖ₑ : ℝ≥0∞) ^ pr ∂volume) ∂volume := by
  classical
  have c6I : 0 < pr := lt_of_lt_of_le zero_lt_one d1Z
  set ρ : E → ℝ≥0∞ := fun y => ENNReal.ofReal (η y) with seG
  set ν : Measure E := volume.withDensity ρ with gi2
  have gi5 : Integrable η volume :=
    bKA.integrable_of_hasCompactSupport beN
  have dLt : Qt ρ := bKA.measurable.ennreal_ofReal
  have dLu : ∀ᵐ y ∂volume, ρ y < ∞ := by
    filter_upwards with y; simp [ρ]
  have sda : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [gi2, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal gi5
      (Filter.Eventually.of_forall d10), elY]
    simp
  have aeut : ∀ x : E,
      (‖(η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - u x‖ₑ : ℝ≥0∞) ≤
        ∫⁻ s, ρ s * (‖u (x - s) - u x‖ₑ : ℝ≥0∞) ∂volume :=
    fun x =>
      aeun (d := d) bKA beN d10
        elY a8w x
  have aeuu : ∀ x : E,
      (‖(η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - u x‖ₑ : ℝ≥0∞) ^ pr ≤
        (∫⁻ s, ρ s * (‖u (x - s) - u x‖ₑ : ℝ≥0∞) ∂volume) ^ pr := fun x =>
    ENNReal.rpow_le_rpow (aeut x) c6I.le
  have hG_meas : ∀ x : E,
      AEMeasurable (fun s : E => (‖u (x - s) - u x‖ₑ : ℝ≥0∞)) ν := by
    intro x
    have h1 : Qt (fun s : E => u (x - s) - u x) :=
      (hu_meas.comp (measurable_id.const_sub x)).sub measurable_const
    exact h1.enorm.aemeasurable
  have aeuv : ∀ x : E,
      ∫⁻ s, ρ s * (‖u (x - s) - u x‖ₑ : ℝ≥0∞) ∂volume =
        ∫⁻ s, (‖u (x - s) - u x‖ₑ : ℝ≥0∞) ∂ν := by
    intro x
    rw [gi2]
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable volume dLt dLu]
    rfl
  have nFh : ∀ x : E,
      (∫⁻ s, (‖u (x - s) - u x‖ₑ : ℝ≥0∞) ∂ν) ^ pr ≤
        ∫⁻ s, ((‖u (x - s) - u x‖ₑ : ℝ≥0∞) ^ pr) ∂ν :=
    fun x =>
      aeuf (ν := ν) d1Z (hG_meas x)
  have aeuw : ∀ x : E,
      ∫⁻ s, ((‖u (x - s) - u x‖ₑ : ℝ≥0∞) ^ pr) ∂ν =
        ∫⁻ s, ρ s * ((‖u (x - s) - u x‖ₑ : ℝ≥0∞) ^ pr) ∂volume := by
    intro x
    rw [gi2]
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable volume dLt dLu]
    rfl
  have aeux : ∀ x : E,
      (‖(η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - u x‖ₑ : ℝ≥0∞) ^ pr ≤
        ∫⁻ s, ρ s * ((‖u (x - s) - u x‖ₑ : ℝ≥0∞) ^ pr) ∂volume := by
    intro x
    refine (aeuu x).trans ?_
    rw [aeuv x]
    refine (nFh x).trans ?_
    rw [aeuw x]
  have aeuy : ∫⁻ x, (‖(η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - u x‖ₑ : ℝ≥0∞) ^
        pr ∂volume ≤
      ∫⁻ x, ∫⁻ s, ρ s * ((‖u (x - s) - u x‖ₑ : ℝ≥0∞) ^ pr) ∂volume ∂volume := by
    refine lintegral_mono_ae ?_
    filter_upwards with x using aeux x
  refine aeuy.trans ?_
  have nFm :
      Qt (Function.uncurry fun (x : E) (s : E) =>
        ρ s * ((‖u (x - s) - u x‖ₑ : ℝ≥0∞) ^ pr)) := by
    have h_sub : Qt (fun p : E × E => p.1 - p.2) :=
      measurable_fst.sub measurable_snd
    have aeuz : Qt (fun p : E × E => u (p.1 - p.2)) :=
      hu_meas.comp h_sub
    have aeuA : Qt (fun p : E × E => u p.1) :=
      hu_meas.comp measurable_fst
    have h_diff : Qt (fun p : E × E => u (p.1 - p.2) - u p.1) :=
      aeuz.sub aeuA
    have h_e : Qt (fun p : E × E => (‖u (p.1 - p.2) - u p.1‖ₑ : ℝ≥0∞)) :=
      h_diff.enorm
    have aeuB : Qt
        (fun p : E × E => ((‖u (p.1 - p.2) - u p.1‖ₑ : ℝ≥0∞) ^ pr)) :=
      h_e.pow_const pr
    have aeuC : Qt (fun p : E × E => ρ p.2) :=
      dLt.comp measurable_snd
    exact aeuC.mul aeuB
  have aeuD :
      ∫⁻ x, ∫⁻ s, ρ s * ((‖u (x - s) - u x‖ₑ : ℝ≥0∞) ^ pr) ∂volume ∂volume =
        ∫⁻ s, ∫⁻ x, ρ s * ((‖u (x - s) - u x‖ₑ : ℝ≥0∞) ^ pr) ∂volume ∂volume :=
    lintegral_lintegral_swap nFm.aemeasurable
  rw [aeuD]
  refine lintegral_mono_ae ?_
  filter_upwards with s
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
omit [NeZero d] in
theorem sbG
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {η : E → ℝ}
    (bKA : Qe η) (beN : Qb η)
    (d10 : ∀ y, 0 ≤ η y)
    (elY : ∫ s, η s ∂(volume : Measure E) = 1)
    {u : E → ℝ}
    (hu_meas : Qt u)
    (a8w : LocallyIntegrable u volume)
    {T : ℝ≥0∞}
    (sbH : ∀ᵐ s ∂(volume : Measure E),
      η s ≠ 0 → eLpNorm (fun x => u (x - s) - u x) p volume ≤ T) :
    eLpNorm
      (fun x => (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - u x)
      p volume ≤ T := by
  classical
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0] at hp_one
    exact absurd hp_one (by norm_num : ¬ (1 : ℝ≥0∞) ≤ 0)
  set pr : ℝ := p.toReal with nFn
  have c6I : 0 < pr := ENNReal.toReal_pos hp_ne hp_top
  have d1Z : 1 ≤ pr := by
    have := ENNReal.toReal_mono hp_top hp_one
    simpa using this
  have hp_eq : p = ENNReal.ofReal pr := by
    rw [nFn]
    exact (ENNReal.ofReal_toReal hp_top).symm
  have jbv : ENNReal.ofReal pr ≠ 0 :=
    (ENNReal.ofReal_pos.mpr c6I).ne'
  have jbw : ENNReal.ofReal pr ≠ ∞ := ENNReal.ofReal_ne_top
  have jbx : (ENNReal.ofReal pr).toReal = pr :=
    ENNReal.toReal_ofReal c6I.le
  have kCX : 0 ≤ 1 / pr := by positivity
  have jaA :
      eLpNorm (fun x =>
          (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - u x)
        p volume =
        (∫⁻ x, (‖(η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - u x‖ₑ : ℝ≥0∞)
            ^ pr ∂volume) ^ (1 / pr) := by
    rw [hp_eq, eLpNorm_eq_lintegral_rpow_enorm_toReal jbv jbw]
    simp [jbx]
  rw [jaA]
  have lP := aeus d1Z
      bKA beN d10 elY hu_meas a8w
  have aeuE : ∀ᵐ s ∂(volume : Measure E),
      η s ≠ 0 →
        ∫⁻ x, (‖u (x - s) - u x‖ₑ : ℝ≥0∞) ^ pr ∂volume ≤ T ^ pr := by
    filter_upwards [sbH] with s hT_s aeuG
    have h := hT_s aeuG
    have h_eq :
        eLpNorm (fun x => u (x - s) - u x) p volume =
          (∫⁻ x, (‖u (x - s) - u x‖ₑ : ℝ≥0∞) ^ pr ∂volume) ^ (1 / pr) := by
      rw [hp_eq, eLpNorm_eq_lintegral_rpow_enorm_toReal jbv jbw]
      simp [jbx]
    rw [h_eq] at h
    have aD3 : ((∫⁻ x, (‖u (x - s) - u x‖ₑ : ℝ≥0∞) ^ pr ∂volume) ^ (1 / pr)) ^ pr ≤
        T ^ pr :=
      ENNReal.rpow_le_rpow h c6I.le
    rw [← ENNReal.rpow_mul] at aD3
    rw [show (1 / pr) * pr = 1 by field_simp, ENNReal.rpow_one] at aD3
    exact aD3
  have hOuter :
      ∫⁻ s, ENNReal.ofReal (η s) *
        (∫⁻ x, (‖u (x - s) - u x‖ₑ : ℝ≥0∞) ^ pr ∂volume) ∂volume ≤
        T ^ pr * ∫⁻ s, ENNReal.ofReal (η s) ∂volume := by
    have h1 :
        ∫⁻ s, ENNReal.ofReal (η s) *
          (∫⁻ x, (‖u (x - s) - u x‖ₑ : ℝ≥0∞) ^ pr ∂volume) ∂volume ≤
          ∫⁻ s, ENNReal.ofReal (η s) * (T ^ pr) ∂volume := by
      refine lintegral_mono_ae ?_
      filter_upwards [aeuE] with s aeuH
      by_cases hηs : η s = 0
      · simp [hηs]
      · have h := aeuH hηs
        gcongr
    have hpull :
        ∫⁻ s, ENNReal.ofReal (η s) * (T ^ pr) ∂volume =
          T ^ pr * ∫⁻ s, ENNReal.ofReal (η s) ∂volume := by
      rw [lintegral_mul_const'']
      · ring
      · exact bKA.measurable.ennreal_ofReal.aemeasurable
    exact h1.trans (le_of_eq hpull)
  have aeuI : ∫⁻ s, ENNReal.ofReal (η s) ∂volume = 1 := by
    have gi5 : Integrable η volume :=
      bKA.integrable_of_hasCompactSupport beN
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal gi5
      (Filter.Eventually.of_forall d10)]
    rw [elY]
    simp
  rw [aeuI, mul_one] at hOuter
  have jbf :
      ∫⁻ x, (‖(η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - u x‖ₑ : ℝ≥0∞) ^ pr
        ∂volume ≤ T ^ pr :=
    lP.trans hOuter
  have aD3 :
      (∫⁻ x, (‖(η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - u x‖ₑ : ℝ≥0∞) ^ pr
        ∂volume) ^ (1 / pr) ≤ (T ^ pr) ^ (1 / pr) :=
    ENNReal.rpow_le_rpow jbf kCX
  refine aD3.trans ?_
  rw [← ENNReal.rpow_mul]
  rw [show pr * (1 / pr) = 1 by field_simp, ENNReal.rpow_one]
omit [NeZero d] in
private lemma aeuJ
    {K : Set E} (hK_compact : Qj K) :
    (volume : Measure E) K < ∞ :=
  hK_compact.measure_lt_top
omit [NeZero d] in
private lemma aeuK
    {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    {K : Set E} (hK_compact : Qj K)
    {u : E → ℝ} (elQ : MemLp u p volume)
    (bnR : ∀ x, x ∉ K → u x = 0) :
    Integrable u volume := by
  classical
  have hK_meas : Qv K := hK_compact.isClosed.measurableSet
  have aeuL : volume K ≠ ∞ := hK_compact.measure_lt_top.ne
  have aeuM : MemLp u 1 volume :=
    elQ.mono_exponent_of_measure_support_ne_top bnR aeuL hp_one
  exact (memLp_one_iff_integrable.mp aeuM)
omit [NeZero d] in
private lemma aeuN
    {ε : ℝ} (_hε : 0 ≤ ε)
    {K : Set E} {u η : E → ℝ}
    (bnR : ∀ x, x ∉ K → u x = 0)
    (aLB : Function.support η ⊆ Metric.closedBall (0 : E) ε) (x : E)
    (hx : x ∉ Metric.cthickening ε K) :
    (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x = 0 := by
  classical
  rw [convolution_def]
  have aeuO : ∀ t : E, (ContinuousLinearMap.lsmul ℝ ℝ) (u t) (η (x - t)) = 0 := by
    intro t
    by_cases hut : u t = 0
    · simp [hut]
    by_cases se1 : η (x - t) = 0
    · simp [se1]
    exfalso
    have ht_K : t ∈ K := by
      by_contra h
      exact hut (bnR t h)
    have aeuQ : (x - t) ∈ Function.support η := Function.mem_support.mpr se1
    have h_ht : (x - t) ∈ Metric.closedBall (0 : E) ε := aLB aeuQ
    have h_dist : dist x t ≤ ε := by
      have hmem : (x - t) ∈ Metric.closedBall (0 : E) ε := h_ht
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      rwa [dist_eq_norm]
    have aeuS : x ∈ Metric.cthickening ε K :=
      Metric.mem_cthickening_of_dist_le x t ε K ht_K h_dist
    exact hx aeuS
  simp [aeuO]
omit [NeZero d] in
private lemma aeuT
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {K : Set E} (hK_compact : Qj K)
    {g : ℕ → E → ℝ}
    (_hg_cont : ∀ n, Qe (g n))
    (hg_supp : ∀ n, ∀ x, x ∉ K → g n x = 0)
    (se2 : ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ l ≥ J, ∀ x ∈ K,
      dist (g j x) (g l x) < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j ≥ J, ∀ l ≥ J,
      eLpNorm (fun x => g j x - g l x) p volume ≤ ENNReal.ofReal ε := by
  classical
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0] at hp_one
    exact absurd hp_one (by norm_num : ¬ (1 : ℝ≥0∞) ≤ 0)
  have hK_meas : Qv K := hK_compact.isClosed.measurableSet
  have kC0 : (volume : Measure E) K < ∞ := hK_compact.measure_lt_top
  set vK : ℝ≥0∞ := (volume : Measure E) K with se3
  have aeuU : 0 < p.toReal := ENNReal.toReal_pos hp_ne hp_top
  have aeuV : 0 ≤ p.toReal⁻¹ := inv_nonneg.mpr aeuU.le
  set M : ℝ≥0∞ := vK ^ (p.toReal⁻¹) with hM_def
  have se4 : M < ∞ := ENNReal.rpow_lt_top_of_nonneg aeuV kC0.ne
  have g3T : ∀ j l, ∀ η : ℝ, 0 < η →
      (∀ x, ‖g j x - g l x‖ ≤ η) →
        eLpNorm (fun x => g j x - g l x) p volume ≤ M * ENNReal.ofReal η := by
    intro j l η hη aq1
    have aeuW : ∀ x, x ∉ K → g j x - g l x = 0 := by
      intro x hx
      rw [hg_supp j x hx, hg_supp l x hx, sub_zero]
    have dwm : (fun x => g j x - g l x) =
        K.indicator (fun x => g j x - g l x) := by
      funext x
      by_cases hx : x ∈ K
      · simp [hx]
      · simp [hx, aeuW x hx]
    rw [dwm, eLpNorm_indicator_eq_eLpNorm_restrict hK_meas]
    have aeuX : ∀ᵐ x ∂(volume.restrict K), ‖g j x - g l x‖ ≤ η :=
      Filter.Eventually.of_forall aq1
    have h_le := eLpNorm_le_of_ae_bound (μ := volume.restrict K) (p := p) aeuX
    have h_univ : (volume.restrict K) Set.univ = vK := by
      rw [se3, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    rw [h_univ] at h_le
    exact h_le
  intro ε hε
  by_cases g34 : M = 0
  · rcases se2 1 (by norm_num) with ⟨J, hJ⟩
    refine ⟨J, fun j hj l hl => ?_⟩
    have aq1 : ∀ x, ‖g j x - g l x‖ ≤ 1 := by
      intro x
      by_cases hx : x ∈ K
      · have hd := hJ j hj l hl x hx
        rw [Real.dist_eq] at hd
        rw [Real.norm_eq_abs]
        exact hd.le
      · rw [hg_supp j x hx, hg_supp l x hx, sub_zero, norm_zero]
        norm_num
    have h := g3T j l 1 (by norm_num) aq1
    rw [g34, zero_mul] at h
    exact h.trans bot_le
  · have hM_pos : 0 < M := pos_iff_ne_zero.mpr g34
    have aeuY : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
    set ε_e : ℝ≥0∞ := ENNReal.ofReal ε / M with aeuZ
    have aeu0 : 0 < ε_e := ENNReal.div_pos aeuY.ne' se4.ne
    have se5 : ε_e < ∞ :=
      ENNReal.div_lt_top ENNReal.ofReal_ne_top g34
    set jbz : ℝ := ε_e.toReal with aeu1
    have nFw : 0 < jbz := ENNReal.toReal_pos aeu0.ne' se5.ne
    have aeu2 : M * ENNReal.ofReal jbz = ENNReal.ofReal ε := by
      rw [aeu1, ENNReal.ofReal_toReal se5.ne]
      rw [aeuZ, ENNReal.mul_div_cancel g34 se4.ne]
    rcases se2 jbz nFw with ⟨J, hJ⟩
    refine ⟨J, fun j hj l hl => ?_⟩
    have aq1 : ∀ x, ‖g j x - g l x‖ ≤ jbz := by
      intro x
      by_cases hx : x ∈ K
      · have hd := hJ j hj l hl x hx
        rw [Real.dist_eq] at hd
        rw [Real.norm_eq_abs]
        exact hd.le
      · rw [hg_supp j x hx, hg_supp l x hx, sub_zero, norm_zero]
        exact nFw.le
    have h := g3T j l jbz nFw aq1
    rw [aeu2] at h
    exact h
omit [NeZero d] in
theorem aetg
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {K : Set E} (hK_compact : Qj K)
    {u : ℕ → E → ℝ}
    (hu_mem : ∀ n, MeasureTheory.MemLp (u n) p volume)
    (bnR : ∀ n, ∀ x, x ∉ K → u n x = 0)
    {R : ℝ}
    (hu_bdd : ∀ n, eLpNorm (u n) p volume ≤ ENNReal.ofReal R)
    (aeu3 :
      ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ h : E,
        ‖h‖ < δ →
        eLpNorm (fun x => u n (x - h) - u n x) p volume ≤ ENNReal.ofReal ε) :
    ∃ (φ : ℕ → ℕ), Ja φ ∧
      ∃ (u_lim : E → ℝ),
        MeasureTheory.MemLp u_lim p volume ∧
        Filter.Tendsto
          (fun k => eLpNorm (fun x => u (φ k) x - u_lim x) p volume)
          Filter.atTop (𝓝 0) := by
  classical
  set K' : Set E := Metric.cthickening 1 K with afIE
  have hK_meas : Qv K := hK_compact.isClosed.measurableSet
  have jba : Qj K' := hK_compact.cthickening
  have afIF : Qv K' := jba.isClosed.measurableSet
  have kC0 : (volume : Measure E) K < ∞ :=
    aeuJ (d := d) hK_compact
  have aeu4 : (volume : Measure E) K ≠ ∞ := kC0.ne
  set vFn : ℕ → E → ℝ := fun n =>
    K.indicator ((hu_mem n).aestronglyMeasurable.mk (u n)) with afIG
  have g35 : ∀ n, Qt (vFn n) := by
    intro n
    refine Measurable.indicator ?_ hK_meas
    exact (hu_mem n).aestronglyMeasurable.measurable_mk
  have elD : ∀ n, ∀ x, x ∉ K → vFn n x = 0 := by
    intro n x hx
    simp [vFn, hx]
  have kC1 : ∀ n, vFn n =ᵐ[volume] u n := by
    intro n
    have h1 : (hu_mem n).aestronglyMeasurable.mk (u n) =ᵐ[volume] u n :=
      ((hu_mem n).aestronglyMeasurable.ae_eq_mk).symm
    have h3 : (K.indicator (u n) : E → ℝ) = u n := by
      funext x
      by_cases hxK : x ∈ K
      · simp [hxK]
      · rw [Set.indicator_of_notMem hxK, bnR n x hxK]
    have h2 : vFn n =ᵐ[volume] K.indicator (u n) := by
      simp only [vFn]
      filter_upwards [h1] with x hx
      simp only [Set.indicator]
      split_ifs with _
      · exact hx
      · rfl
    calc vFn n =ᵐ[volume] K.indicator (u n) := h2
      _ = u n := h3
  have se6 : ∀ n, eLpNorm (vFn n) p volume = eLpNorm (u n) p volume := fun n =>
    eLpNorm_congr_ae (kC1 n)
  have aeu5 : ∀ n, eLpNorm (vFn n) p volume ≤ ENNReal.ofReal R := fun n =>
    (se6 n).symm ▸ hu_bdd n
  have se7 : ∀ n, MemLp (vFn n) p volume := fun n =>
    ⟨(g35 n).aestronglyMeasurable, by
      rw [se6 n]; exact (hu_mem n).2⟩
  have aeu6 : ∀ n h,
      (fun x => vFn n (x - h)) =ᵐ[volume] (fun x => u n (x - h)) := by
    intro n h
    have hMP : MeasurePreserving (fun x : E => x - h) volume volume := by
      have aeu7 : MeasurePreserving (fun x : E => x + (-h)) volume volume :=
        measurePreserving_add_right volume (-h)
      have hEq : (fun x : E => x - h) = (fun x : E => x + (-h)) := by
        funext x; rw [sub_eq_add_neg]
      rw [hEq]
      exact aeu7
    have := hMP.quasiMeasurePreserving.ae_eq_comp (kC1 n)
    exact this
  have aeu8 : ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ h : E,
      ‖h‖ < δ →
      eLpNorm (fun x => vFn n (x - h) - vFn n x) p volume ≤ ENNReal.ofReal ε := by
    intro ε hε
    rcases aeu3 ε hε with ⟨δ, hδ_pos, nFx⟩
    refine ⟨δ, hδ_pos, fun n h hh => ?_⟩
    have hEq : (fun x => vFn n (x - h) - vFn n x) =ᵐ[volume]
        (fun x => u n (x - h) - u n x) := by
      have h1 := aeu6 n h
      have h2 := kC1 n
      filter_upwards [h1, h2] with x hx1 hx2
      rw [hx1, hx2]
    rw [eLpNorm_congr_ae hEq]
    exact nFx n h hh
  have hv_int : ∀ n, Integrable (vFn n) volume := fun n =>
    aeuK (d := d) hp_one hK_compact (se7 n) (elD n)
  have fBc : ∀ n, LocallyIntegrable (vFn n) volume := fun n =>
    (hv_int n).locallyIntegrable
  set εFn : ℕ → ℝ := fun k => (1 : ℝ) / ((k : ℝ) + 1) with g3Z
  have hε_pos : ∀ k, 0 < εFn k := fun k => by
    rw [g3Z]
    apply div_pos one_pos
    positivity
  have aeu9 : ∀ k, εFn k ≤ 1 := fun k => by
    have fBa : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    rw [g3Z, div_le_one hpos]
    exact h1
  have dwr : Filter.Tendsto εFn Filter.atTop (𝓝 0) := by
    rw [g3Z]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  set ηFn : ℕ → E → ℝ := fun k => azq (d := d) (hε_pos k) with afIH
  have bBH : ∀ k, Qc ℝ (⊤ : ℕ∞) (ηFn k) := fun k =>
    crc (hε_pos k)
  have bKA : ∀ k, Qe (ηFn k) := fun k => (bBH k).continuous
  have beN : ∀ k, Qb (ηFn k) := fun k =>
    bOg (hε_pos k)
  have d10 : ∀ k, ∀ y, 0 ≤ (ηFn k) y := fun k y =>
    gmP (hε_pos k) y
  have elY : ∀ k, ∫ s, (ηFn k) s ∂(volume : Measure E) = 1 := fun k =>
    jvf (hε_pos k)
  have se8 : ∀ k,
      Function.support (ηFn k) ⊆ Metric.closedBall (0 : E) (εFn k) := fun k =>
    kB4 (hε_pos k)
  have aeva : ∀ k,
      Function.support (ηFn k) ⊆ Metric.closedBall (0 : E) 1 := by
    intro k
    refine (se8 k).trans ?_
    exact Metric.closedBall_subset_closedBall (aeu9 k)
  set blY : ℕ → ℕ → E → ℝ := fun k n =>
    ((ηFn k) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (vFn n)) with afII
  have g36 : ∀ k n, Qe (blY k n) := fun k n => by
    refine HasCompactSupport.continuous_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (beN k) ?_ (fBc n)
    exact bKA k
  have nFy : ∀ k n,
      blY k n = (vFn n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (ηFn k) := by
    intro k n
    funext x
    change (ηFn k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] vFn n) x =
      (vFn n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ηFn k) x
    rw [convolution_def, convolution_def]
    have giJ :
        ∫ t : E, (ContinuousLinearMap.lsmul ℝ ℝ) (ηFn k t) (vFn n (x - t)) ∂volume =
        ∫ t : E, (ContinuousLinearMap.lsmul ℝ ℝ) (ηFn k (x - t)) (vFn n (x - (x - t))) ∂volume := by
      let f : E → ℝ := fun s =>
        (ContinuousLinearMap.lsmul ℝ ℝ) (ηFn k s) (vFn n (x - s))
      have h := integral_sub_left_eq_self f (volume : Measure E) x
      simpa [f] using h.symm
    rw [giJ]
    have aevb :
        (fun t : E =>
          (ContinuousLinearMap.lsmul ℝ ℝ) (ηFn k (x - t)) (vFn n (x - (x - t)))) =
        (fun t : E => (ContinuousLinearMap.lsmul ℝ ℝ) (vFn n t) (ηFn k (x - t))) := by
      funext t
      rw [sub_sub_cancel]
      simp [ContinuousLinearMap.lsmul_apply, mul_comm]
    rw [aevb]
  have aevc : ∀ k n, ∀ x, x ∉ K' → (blY k n) x = 0 := by
    intro k n x hx
    rw [nFy k n]
    refine aeuN (d := d) (zero_le_one) (elD n)
      (aeva k) x hx
  have aevd : ∀ ε : ℝ, 0 < ε → ∃ K0 : ℕ, ∀ k ≥ K0, ∀ n,
      eLpNorm (fun x => (blY k n) x - vFn n x) p volume ≤
        ENNReal.ofReal ε := by
    intro ε hε
    rcases aeu8 ε hε with ⟨δ, hδ_pos, nFx⟩
    rw [Metric.tendsto_atTop] at dwr
    rcases dwr δ hδ_pos with ⟨K0, hK0⟩
    refine ⟨K0, fun k hk n => ?_⟩
    have aeve : εFn k < δ := by
      have hd := hK0 k hk
      rw [Real.dist_eq, sub_zero] at hd
      have habs : εFn k = |εFn k| := (abs_of_pos (hε_pos k)).symm
      rw [habs]
      exact hd
    refine sbG
      hp_one hp_top (bKA k) (beN k) (d10 k) (elY k)
      (g35 n) (fBc n) ?_
    filter_upwards with s hs
    have nCq : s ∈ Function.support (ηFn k) := Function.mem_support.mpr hs
    have kCe : s ∈ Metric.closedBall (0 : E) (εFn k) :=
      se8 k nCq
    have aevf : ‖s‖ ≤ εFn k := by
      rw [Metric.mem_closedBall, dist_zero_right] at kCe
      exact kCe
    have aevg : ‖s‖ < δ := lt_of_le_of_lt aevf aeve
    exact nFx n s aevg
  have aevh : ∀ k, ∃ M_k : ℝ, 0 ≤ M_k ∧ ∀ y, ‖ηFn k y‖ ≤ M_k :=
    fun k => seX (bKA k) (beN k)
  have aevi : ∀ k, ∃ L_k : ℝ, 0 ≤ L_k ∧ ∀ x y, ‖ηFn k x - ηFn k y‖ ≤ L_k * ‖x - y‖ :=
    fun k => sew
      ((bBH k).of_le (by norm_cast)) (beN k)
  set vK : ℝ≥0∞ := (volume : Measure E) K with se3
  have se9 : ∀ n,
      ∫ t, ‖vFn n t‖ ∂(volume : Measure E) ≤
        (ENNReal.ofReal R * vK ^ ((1 : ℝ) - p.toReal⁻¹)).toReal := by
    intro n
    have hp_ne : p ≠ 0 := by
      intro h0
      rw [h0] at hp_one
      exact absurd hp_one (by norm_num : ¬ (1 : ℝ≥0∞) ≤ 0)
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne hp_top
    have dwm : (fun x => ‖vFn n x‖) = K.indicator (fun x => ‖vFn n x‖) := by
      funext x
      by_cases hxK : x ∈ K
      · simp [hxK]
      · rw [Set.indicator_of_notMem hxK, elD n x hxK, norm_zero]
    have aevj :
        eLpNorm (vFn n) 1 volume = eLpNorm (vFn n) 1 (volume.restrict K) := by
      have h_ind_eq : (vFn n) = K.indicator (vFn n) := by
        funext x
        by_cases hxK : x ∈ K
        · simp [hxK]
        · rw [Set.indicator_of_notMem hxK, elD n x hxK]
      conv_lhs => rw [h_ind_eq]
      exact MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict (μ := volume)
        (s := K) (p := 1) (f := vFn n) hK_meas
    have aevk :
        eLpNorm (vFn n) p volume = eLpNorm (vFn n) p (volume.restrict K) := by
      have h_ind_eq : (vFn n) = K.indicator (vFn n) := by
        funext x
        by_cases hxK : x ∈ K
        · simp [hxK]
        · rw [Set.indicator_of_notMem hxK, elD n x hxK]
      conv_lhs => rw [h_ind_eq]
      exact MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict (μ := volume)
        (s := K) (p := p) (f := vFn n) hK_meas
    have : IsFiniteMeasure (volume.restrict K) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact kC0
    have ja5 := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (p := 1) (q := p) (μ := volume.restrict K) hp_one
      (g35 n).aestronglyMeasurable
    have nCc : (volume.restrict K) Set.univ = vK := by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    rw [nCc] at ja5
    rw [← aevj, ← aevk] at ja5
    have d1M : eLpNorm (vFn n) 1 volume ≤ ENNReal.ofReal R *
        vK ^ ((1 : ℝ) - p.toReal⁻¹) := by
      refine ja5.trans ?_
      have h1 : eLpNorm (vFn n) p volume ≤ ENNReal.ofReal R := aeu5 n
      have h2 : (1 : ℝ≥0∞).toReal = 1 := ENNReal.toReal_one
      have h3 : (1 : ℝ) / 1 = 1 := by norm_num
      have h4 : (1 : ℝ) / 1 - 1 / p.toReal = 1 - p.toReal⁻¹ := by
        rw [h3, one_div]
      rw [h2, h4]
      exact mul_le_mul' h1 le_rfl
    have aevl : eLpNorm (vFn n) 1 volume = ∫⁻ t, ‖vFn n t‖ₑ ∂volume := by
      have := eLpNorm_one_eq_lintegral_enorm (μ := volume) (f := vFn n)
      exact this
    rw [aevl] at d1M
    have h_int_eq :
        ∫ t, ‖vFn n t‖ ∂(volume : Measure E) =
          (∫⁻ t, ‖vFn n t‖ₑ ∂(volume : Measure E)).toReal := by
      rw [MeasureTheory.integral_norm_eq_lintegral_enorm (g35 n).aestronglyMeasurable]
    rw [h_int_eq]
    refine ENNReal.toReal_mono ?_ d1M
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    refine ENNReal.rpow_ne_top_of_nonneg ?_ aeu4
    have bO3 : p.toReal⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]
      right
      have : (1 : ℝ) ≤ p.toReal := by
        have := ENNReal.toReal_mono hp_top hp_one
        simpa using this
      exact this
    linarith
  set jbA : ℝ := (ENNReal.ofReal R * vK ^ ((1 : ℝ) - p.toReal⁻¹)).toReal with afIJ
  have sfa : 0 ≤ jbA := ENNReal.toReal_nonneg
  have aevm : ∀ k, ∃ C_k : ℝ, 0 < C_k ∧
      ∀ n, ∀ x, |blY k n x| ≤ C_k := by
    intro k
    rcases aevh k with ⟨M_k, sfb, hM_k⟩
    refine ⟨M_k * jbA + 1, by linarith [mul_nonneg sfb sfa], ?_⟩
    intro n x
    rw [show blY k n = vFn n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ηFn k from
      nFy k n]
    have aq1 := aetN (d := d)
      (hv_int n) (bKA k).aestronglyMeasurable hM_k x
    have afIK := aq1.trans (mul_le_mul_of_nonneg_left (se9 n) sfb)
    have aevo : ‖(vFn n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ηFn k) x‖ =
        |(vFn n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ηFn k) x| := Real.norm_eq_abs _
    rw [← aevo]
    linarith
  have aevp : ∀ k, ∃ L_k : ℝ, ∃ nFA : 0 ≤ L_k,
      ∀ n, Qw ⟨L_k, nFA⟩ (blY k n) := by
    intro k
    rcases aevi k with ⟨kC2, sfc, aevq⟩
    refine ⟨kC2 * jbA, mul_nonneg sfc sfa, ?_⟩
    intro n
    have aevr := nFy k n
    rw [aevr]
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h := aetO (d := d) (hv_int n) (bKA k)
      (beN k) aevq x y
    have afIL : kC2 * (∫ t, ‖vFn n t‖ ∂volume) ≤ kC2 * jbA :=
      mul_le_mul_of_nonneg_left (se9 n) sfc
    have hh :
        ‖(vFn n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ηFn k) x -
          (vFn n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ηFn k) y‖ ≤
        (kC2 * jbA) * ‖x - y‖ := by
      refine h.trans ?_
      gcongr
    rw [dist_eq_norm, dist_eq_norm]
    exact hh
  have eGo : ∀ (k : ℕ) (σ : ℕ → ℕ) (_hσ : Ja σ),
      ∃ τ : ℕ → ℕ, Ja τ ∧ ∃ v_k : E → ℝ,
        Qe v_k ∧
        Qg (fun j => blY k (σ (τ j))) v_k atTop K' := by
    intro k σ _hσ
    rcases aevm k with ⟨C_k, aevs, aevt⟩
    rcases aevp k with ⟨L_k, nFA, aevu⟩
    rcases aetS (d := d)
      jba (f := fun j => blY k (σ j))
      (fun j => g36 k (σ j)) aevs
      (fun j x => aevt (σ j) x) nFA (fun j => aevu (σ j)) with
      ⟨τ, jbB, v_k, nFB, nFC⟩
    exact ⟨τ, jbB, v_k, nFB, nFC⟩
  let sfd := { σ : ℕ → ℕ // Ja σ }
  let bzD : ℕ → sfd := fun k => Nat.rec
    (motive := fun _ => sfd)
    ⟨id, strictMono_id⟩
    (fun sfe prev =>
      ⟨prev.val ∘ Classical.choose (eGo (sfe + 1) prev.val prev.property),
        StrictMono.comp prev.property
          (Classical.choose_spec (eGo (sfe + 1) prev.val prev.property)).1⟩)
    k
  let aS9 : ℕ → ℕ := fun j => (bzD j).val j
  have aevv : Ja aS9 := by
    intro a b hab
    have hStep : ∀ k, aS9 k < aS9 (k + 1) := by
      intro k
      have aevw : (bzD (k + 1)).val =
          (bzD k).val ∘
            Classical.choose (eGo (k + 1) (bzD k).val (bzD k).property) := rfl
      have jbB :=
        (Classical.choose_spec (eGo (k + 1) (bzD k).val (bzD k).property)).1
      have h1 : aS9 (k + 1) = (bzD k).val
          (Classical.choose (eGo (k + 1) (bzD k).val (bzD k).property) (k + 1)) := by
        change (bzD (k + 1)).val (k + 1) = _
        rw [aevw]; rfl
      have h2 : aS9 k = (bzD k).val k := rfl
      rw [h1, h2]
      apply (bzD k).property
      have hge := jbB.id_le
      have nBC : (id (k + 1) : ℕ) ≤
        Classical.choose (eGo (k + 1) (bzD k).val (bzD k).property) (k + 1) :=
        hge (k + 1)
      simp only [id_eq] at nBC
      omega
    exact (strictMono_nat_of_lt_succ hStep) hab
  have hTail : ∀ k, ∀ m ≥ k, ∃ τ : ℕ → ℕ, Ja τ ∧
      (bzD m).val = (bzD k).val ∘ τ := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base =>
      exact ⟨id, strictMono_id, by simp⟩
    | succ m hkm IH =>
      rcases IH with ⟨τ', aevx, aevy⟩
      let nFD := Classical.choose (eGo (m + 1) (bzD m).val (bzD m).property)
      have aevz : Ja nFD :=
        (Classical.choose_spec (eGo (m + 1) (bzD m).val (bzD m).property)).1
      have aevA : (bzD (m + 1)).val = (bzD m).val ∘ nFD := rfl
      refine ⟨τ' ∘ nFD, aevx.comp aevz, ?_⟩
      rw [aevA, aevy]
      ext n
      simp [Function.comp]
  have aevB : ∀ k, ∃ elZ : E → ℝ, Qe elZ ∧
      Qg (fun j => blY (k + 1) ((bzD (k + 1)).val j)) elZ atTop K' := by
    intro k
    let sff := Classical.choose (eGo (k + 1) (bzD k).val (bzD k).property)
    have aevC :=
      Classical.choose_spec (eGo (k + 1) (bzD k).val (bzD k).property)
    obtain ⟨_, v_k, nFB, nFC⟩ := aevC
    have h_eq : (bzD (k + 1)).val = (bzD k).val ∘ sff := rfl
    refine ⟨v_k, nFB, ?_⟩
    rw [show (fun j => blY (k + 1) ((bzD (k + 1)).val j)) =
      (fun j => blY (k + 1) ((bzD k).val (sff j))) from by
        funext j; rw [h_eq]; rfl]
    exact nFC
  have aevD : ∀ k, ∃ elZ : E → ℝ, Qe elZ ∧
      ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ x ∈ K',
        dist (elZ x) (blY (k + 1) (aS9 j) x) < ε := by
    intro k
    rcases aevB k with ⟨elZ, aevE, kC3⟩
    refine ⟨elZ, aevE, ?_⟩
    intro ε hε
    rw [Metric.tendstoUniformlyOn_iff] at kC3
    have sfh := kC3 ε hε
    rw [Filter.eventually_atTop] at sfh
    rcases sfh with ⟨J0, hJ0⟩
    refine ⟨max (k + 1) J0, fun j hj x hxK' => ?_⟩
    have hjk : k + 1 ≤ j := le_of_max_le_left hj
    have hjJ0 : J0 ≤ j := le_of_max_le_right hj
    rcases hTail (k + 1) j hjk with ⟨τ, jbB, sa9⟩
    have aevG : aS9 j = (bzD (k + 1)).val (τ j) := by
      change (bzD j).val j = _
      rw [sa9]; rfl
    rw [aevG]
    have fcf : J0 ≤ τ j := le_trans hjJ0 (jbB.id_le j)
    exact hJ0 (τ j) fcf x hxK'
  have aevH : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j ≥ J, ∀ l ≥ J, ∀ x ∈ K',
      dist (blY (k + 1) (aS9 j) x) (blY (k + 1) (aS9 l) x) < ε := by
    intro k ε hε
    rcases aevD k with ⟨elZ, _, kC3⟩
    rcases kC3 (ε / 2) (by linarith) with ⟨J, hJ⟩
    refine ⟨J, fun j hj l hl x hxK' => ?_⟩
    have hjJ := hJ j hj x hxK'
    have hlJ := hJ l hl x hxK'
    have hTri := dist_triangle (blY (k + 1) (aS9 j) x) (elZ x)
      (blY (k + 1) (aS9 l) x)
    have h2 : dist (blY (k + 1) (aS9 j) x) (elZ x) < ε / 2 := by
      rw [dist_comm]
      exact hjJ
    have h3 : dist (elZ x) (blY (k + 1) (aS9 l) x) < ε / 2 := hlJ
    linarith
  have aevI : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j ≥ J, ∀ l ≥ J,
      eLpNorm (fun x => blY (k + 1) (aS9 j) x - blY (k + 1) (aS9 l) x) p volume ≤
        ENNReal.ofReal ε := by
    intro k ε hε
    have aevJ :=
      aeuT (d := d) hp_one hp_top
        jba (g := fun j => blY (k + 1) (aS9 j))
        (fun j => g36 (k + 1) (aS9 j))
        (fun j x hx => aevc (k + 1) (aS9 j) x hx)
        (aevH k)
    exact aevJ ε hε
  have aevK : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j ≥ J, ∀ l ≥ J,
      eLpNorm (fun x => vFn (aS9 j) x - vFn (aS9 l) x) p volume ≤
        ENNReal.ofReal ε := by
    intro ε hε
    set ε' : ℝ := ε / 3 with jbj
    have cxG : 0 < ε' := by rw [jbj]; linarith
    rcases aevd ε' cxG with ⟨K0, hK0⟩
    rcases aevI K0 ε' cxG with ⟨J, hJ⟩
    refine ⟨J, fun j hj l hl => ?_⟩
    have hT1 : eLpNorm (fun x => vFn (aS9 j) x - blY (K0 + 1) (aS9 j) x) p volume ≤
        ENNReal.ofReal ε' := by
      rw [show (fun x => vFn (aS9 j) x - blY (K0 + 1) (aS9 j) x) =
        -(fun x => blY (K0 + 1) (aS9 j) x - vFn (aS9 j) x) from by
          funext x; simp [neg_sub]]
      rw [eLpNorm_neg]
      exact hK0 (K0 + 1) (Nat.le_succ K0) (aS9 j)
    have hT2 : eLpNorm
        (fun x => blY (K0 + 1) (aS9 j) x - blY (K0 + 1) (aS9 l) x) p volume ≤
        ENNReal.ofReal ε' := hJ j hj l hl
    have hT3 : eLpNorm (fun x => blY (K0 + 1) (aS9 l) x - vFn (aS9 l) x) p volume ≤
        ENNReal.ofReal ε' := hK0 (K0 + 1) (Nat.le_succ K0) (aS9 l)
    have aevL : AEStronglyMeasurable
        (fun x => vFn (aS9 j) x - blY (K0 + 1) (aS9 j) x) volume :=
      ((g35 (aS9 j)).sub (g36 (K0 + 1) (aS9 j)).measurable).aestronglyMeasurable
    have sfi : AEStronglyMeasurable
        (fun x => blY (K0 + 1) (aS9 j) x - blY (K0 + 1) (aS9 l) x) volume :=
      ((g36 (K0 + 1) (aS9 j)).sub
        (g36 (K0 + 1) (aS9 l))).measurable.aestronglyMeasurable
    have sfj : AEStronglyMeasurable
        (fun x => blY (K0 + 1) (aS9 l) x - vFn (aS9 l) x) volume :=
      ((g36 (K0 + 1) (aS9 l)).measurable.sub (g35 (aS9 l))).aestronglyMeasurable
    have aevM : (fun x => vFn (aS9 j) x - vFn (aS9 l) x) =
        (fun x => vFn (aS9 j) x - blY (K0 + 1) (aS9 j) x) +
          ((fun x => blY (K0 + 1) (aS9 j) x - blY (K0 + 1) (aS9 l) x) +
            (fun x => blY (K0 + 1) (aS9 l) x - vFn (aS9 l) x)) := by
      funext x
      change _ = (vFn (aS9 j) x - blY (K0 + 1) (aS9 j) x) +
        ((blY (K0 + 1) (aS9 j) x - blY (K0 + 1) (aS9 l) x) +
          (blY (K0 + 1) (aS9 l) x - vFn (aS9 l) x))
      ring
    rw [aevM]
    have bpN := eLpNorm_add_le aevL (sfi.add sfj) hp_one
    have bVs := eLpNorm_add_le sfi sfj hp_one
    have aevN : ENNReal.ofReal ε = ENNReal.ofReal ε' +
      (ENNReal.ofReal ε' + ENNReal.ofReal ε') := by
      rw [jbj]
      rw [← ENNReal.ofReal_add cxG.le cxG.le, ← ENNReal.ofReal_add cxG.le
        (add_nonneg cxG.le cxG.le)]
      congr 1
      ring
    rw [aevN]
    refine bpN.trans ?_
    refine add_le_add hT1 (bVs.trans ?_)
    exact add_le_add hT2 hT3
  have sfk : ∀ N : ℕ, ∃ J : ℕ, ∀ j ≥ J, ∀ l ≥ J,
      eLpNorm (fun x => vFn (aS9 j) x - vFn (aS9 l) x) p volume <
        ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ (N + 1)) := by
    intro N
    have nCv : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ (N + 1) :=
      div_pos one_pos (by positivity)
    rcases aevK ((1 : ℝ) / (2 : ℝ) ^ (N + 2)) (by positivity) with ⟨J, hJ⟩
    refine ⟨J, fun j hj l hl => ?_⟩
    have h := hJ j hj l hl
    refine h.trans_lt ?_
    refine ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr ?_
    have h2 : (1 : ℝ) / (2 : ℝ) ^ (N + 2) < (1 : ℝ) / (2 : ℝ) ^ (N + 1) := by
      apply div_lt_div_of_pos_left one_pos (by positivity)
      apply pow_lt_pow_right₀ one_lt_two
      omega
    exact h2
  let JFn : ℕ → ℕ := fun N => Classical.choose (sfk N)
  have aevO : ∀ N : ℕ, ∀ j ≥ JFn N, ∀ l ≥ JFn N,
      eLpNorm (fun x => vFn (aS9 j) x - vFn (aS9 l) x) p volume <
        ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ (N + 1)) := fun N =>
    Classical.choose_spec (sfk N)
  let ψ : ℕ → ℕ := fun N => Nat.rec
    (motive := fun _ => ℕ)
    (JFn 0)
    (fun aevP aevQ => max (JFn (aevP + 1)) (aevQ + 1))
    N
  have sfl : ∀ N, ψ N ≥ JFn N := by
    intro N
    induction N with
    | zero => exact le_refl _
    | succ N _ =>
      change max (JFn (N + 1)) _ ≥ JFn (N + 1)
      exact le_max_left _ _
  have hψ_mono : Ja ψ := by
    refine strictMono_nat_of_lt_succ fun N => ?_
    change ψ N < max (JFn (N + 1)) (ψ N + 1)
    have : ψ N + 1 > ψ N := by omega
    exact lt_of_lt_of_le this (le_max_right _ _)
  let dLw : ℕ → ℕ := aS9 ∘ ψ
  have aevR : Ja dLw := aevv.comp hψ_mono
  have aevS : ∀ N j m, N ≤ j → N ≤ m →
      eLpNorm (fun x => vFn (dLw j) x - vFn (dLw m) x) p volume <
        ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ (N + 1)) := by
    intro N j m hNj hNm
    have hψj : ψ j ≥ JFn N := le_trans (sfl N) (hψ_mono.le_iff_le.mpr hNj)
    have hψm : ψ m ≥ JFn N := le_trans (sfl N) (hψ_mono.le_iff_le.mpr hNm)
    exact aevO N (ψ j) hψj (ψ m) hψm
  have aevU : ∀ k, MemLp (vFn (dLw k)) p volume := fun k =>
    se7 (dLw k)
  set Bbnd : ℕ → ℝ≥0∞ := fun N => ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ (N + 1))
    with aevW
  have aevX : ∑' i, Bbnd i ≠ ∞ := by
    rw [aevW]
    have aevY : Summable (fun i : ℕ => (1 : ℝ) / (2 : ℝ) ^ (i + 1)) := by
      have h1 : Summable (fun i : ℕ => (1 : ℝ) * ((1 / 2 : ℝ) ^ (i + 1))) := by
        have aevZ : Summable (fun i : ℕ => ((1 / 2 : ℝ)) ^ i) :=
          summable_geometric_of_abs_lt_one (by simp; norm_num)
        have aev0 : Summable (fun i : ℕ => ((1 / 2 : ℝ)) ^ (i + 1)) := by
          have : (fun i : ℕ => ((1 / 2 : ℝ)) ^ (i + 1)) =
              (fun i : ℕ => ((1 / 2 : ℝ)) ^ i) ∘ (· + 1) := by
            funext i; simp
          rw [this]
          exact (summable_nat_add_iff 1).mpr aevZ
        exact aev0.mul_left 1
      have h_eq : (fun i : ℕ => (1 : ℝ) / (2 : ℝ) ^ (i + 1)) =
          (fun i : ℕ => (1 : ℝ) * ((1 / 2 : ℝ) ^ (i + 1))) := by
        funext i
        rw [one_mul]
        rw [show ((1 / 2 : ℝ) ^ (i + 1)) = (1 : ℝ) ^ (i + 1) / (2 : ℝ) ^ (i + 1) from by
          rw [div_pow]]
        rw [one_pow]
      rw [h_eq]
      exact h1
    have h_pos : ∀ i : ℕ, 0 ≤ (1 : ℝ) / (2 : ℝ) ^ (i + 1) := fun i => by positivity
    rw [show (fun N => ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ (N + 1))) =
      (fun N => ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ (N + 1))) from rfl]
    have aev1 :
        (∑' i, ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ (i + 1))) =
          ENNReal.ofReal (∑' i, (1 : ℝ) / (2 : ℝ) ^ (i + 1)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg h_pos aevY]
    rw [aev1]
    exact ENNReal.ofReal_ne_top
  rcases MeasureTheory.Lp.cauchy_complete_eLpNorm hp_one aevU aevX aevS with
    ⟨gi7, aev2, aev3⟩
  refine ⟨dLw, aevR, gi7, aev2, ?_⟩
  have aev4 : ∀ n, (fun x => u (dLw n) x - gi7 x) =ᵐ[volume]
      (fun x => vFn (dLw n) x - gi7 x) := by
    intro n
    have h := kC1 (dLw n)
    filter_upwards [h] with x hx
    rw [hx]
  have aev5 : ∀ n,
      eLpNorm (fun x => u (dLw n) x - gi7 x) p volume =
        eLpNorm (fun x => vFn (dLw n) x - gi7 x) p volume := fun n =>
    eLpNorm_congr_ae (aev4 n)
  rw [show (fun k => eLpNorm (fun x => u (dLw k) x - gi7 x) p volume) =
    (fun k => eLpNorm (fun x => vFn (dLw k) x - gi7 x) p volume) from
      funext aev5]
  exact aev3
end Poincare.Analysis.Sobolev
end
end
section
noncomputable section
namespace Poincare.Alexandrov
theorem kH7 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    aLG a b (a + b) = Real.pi := by
  have hden : Real.sinh a * Real.sinh b ≠ 0 :=
    mul_ne_zero (Real.sinh_pos_iff.mpr ha).ne' (Real.sinh_pos_iff.mpr hb).ne'
  rw [aLG, Real.cosh_add]
  have hquot :
      (Real.cosh a * Real.cosh b -
        (Real.cosh a * Real.cosh b + Real.sinh a * Real.sinh b)) /
        (Real.sinh a * Real.sinh b) = -1 := by
    apply (div_eq_iff hden).mpr
    ring
  rw [hquot, Real.arccos_neg_one]
theorem kH3 {a : ℝ} (ha : 0 < a) :
    aLG a a 0 = 0 := by
  have hs : Real.sinh a * Real.sinh a ≠ 0 :=
    mul_ne_zero (Real.sinh_pos_iff.mpr ha).ne' (Real.sinh_pos_iff.mpr ha).ne'
  have hnum : Real.cosh a * Real.cosh a - 1 = Real.sinh a * Real.sinh a := by
    nlinarith only [Real.cosh_sq_sub_sinh_sq a]
  rw [aLG, Real.cosh_zero, hnum, div_self hs, Real.arccos_one]
theorem bsn.sAT
    {X : Type*} [MetricSpace X] (hX : bsn X) {p y z q : X}
    (hpy : p ≠ y) (hyz : 0 < dist y z) (hyq : 0 < dist y q)
    (aAb : dist z q = dist y z + dist y q) :
    aLG (dist y p) (dist y z) (dist p z) +
      aLG (dist y p) (dist y q) (dist p q) ≤ Real.pi := by
  by_cases hpz : p = z
  · subst p
    rw [dist_self, kH3 hyz, aAb,
      kH7 hyz hyq, zero_add]
  by_cases hpq : p = q
  · subst p
    rw [dist_self, kH3 hyq, add_zero, dist_comm q z, aAb,
      add_comm (dist y z) (dist y q), kH7 hyq hyz]
  have hyz' : y ≠ z := dist_pos.mp hyz
  have sAU : y ≠ q := dist_pos.mp hyq
  have hzq : z ≠ q := by
    intro heq
    rw [heq, dist_self] at aAb
    linarith
  let v : Fin 4 → X := ![y, p, z, q]
  have hv : Function.Injective v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [v, Ne.symm hpy, Ne.symm hpz, Ne.symm hpq, Ne.symm hyz',
        Ne.symm sAU, Ne.symm hzq]
  have aCV := hX v hv
  simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at aCV
  rw [aAb, kH7 hyz hyq] at aCV
  linarith only [aCV]
theorem bsn.sAV
    {X : Type*} [MetricSpace X] (hX : bsn X) {p y z q : X}
    (hpy : p ≠ y) (hyz : 0 < dist y z) (hyq : 0 < dist y q)
    (aAb : dist z q = dist y z + dist y q) :
    aLG (dist y p) (dist y z) (dist p z) ≤
      Real.pi - aLG (dist y p) (dist y q) (dist p q) := by
  linarith only [hX.sAT hpy hyz hyq aAb]
end Poincare.Alexandrov
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open Poincare.GromovHausdorff
namespace Poincare.Alexandrov
universe u
theorem sz9
    {θ β : ℝ} (hθ : 0 < θ) (hθβ : θ < β) (glp : β < Real.pi) :
    ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ {X : ℕ → aIy.{u}}
        {Y : aIy.{u}}
        (S : beS
          (fun j => (X j).toaxe) Y.toaxe)
        {u : ∀ j, (X j).carrier} {u0 : Y.carrier}, S.bj2 u u0 →
        ∀ {R ρ σ : ℝ}, 0 < R → R < R₀ → ρ + R < σ →
        Qj (Metric.closedBall Y.base σ) →
        (∀ᶠ j in atTop, dist (X j).base (u j) ≤ ρ) →
        ∀ {k : ℕ} (x : ∀ j, Fin k → (X j).carrier),
          (∀ j i, dist (u j) (x j i) = R) →
          ∀ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) →
          (∀ᶠ j in atTop, t j ≠ 0) →
          (∀ᶠ j in atTop, ∀ i l : Fin k, i ≠ l →
            β ≤ aLG (t j * dist (u j) (x j i))
              (t j * dist (u j) (x j l)) (t j * dist (x j i) (x j l))) →
          ∃ q : Fin k → Y.carrier, (∀ i, dist u0 (q i) = R) ∧
            ∀ i l : Fin k, i ≠ l →
              θ < aLG (dist u0 (q i)) (dist u0 (q l))
                (dist (q i) (q l)) := by
  obtain ⟨R₀, hR₀, cQ⟩ :=
    sAa hθ hθβ glp
  refine ⟨R₀, hR₀, ?_⟩
  intro X Y S u u0 hu R ρ σ hR d2T aMU hcompact cOh k x hx t ht htne hangle
  obtain ⟨η, hη, cel⟩ := Filter.extraction_of_frequently_atTop cOh.frequently
  let Sη := S.comp η hη.tendsto_atTop
  have hbound (j : ℕ) (i : Fin k) :
      dist (X (η j)).base (x (η j) i) ≤ ρ + R := by
    calc
      dist (X (η j)).base (x (η j) i) ≤
          dist (X (η j)).base (u (η j)) + dist (u (η j)) (x (η j) i) :=
        dist_triangle _ _ _
      _ = dist (X (η j)).base (u (η j)) + R := by rw [hx]
      _ ≤ ρ + R := add_le_add (cel j) le_rfl
  obtain ⟨q, _, φ, hφ, hq⟩ :=
    sAb Sη aMU hcompact (fun j => x (η j)) hbound
  let S' := Sη.comp φ hφ.tendsto_atTop
  have hu' : S'.bj2 (fun j => u (η (φ j))) u0 :=
    (hu.comp η hη.tendsto_atTop).comp φ hφ.tendsto_atTop
  have aV7 : Tendsto (fun j => η (φ j)) atTop atTop :=
    hη.tendsto_atTop.comp hφ.tendsto_atTop
  have kH1 (i : Fin k) : Tendsto
      (fun j => dist (u (η (φ j))) (x (η (φ j)) i)) atTop (𝓝 R) := by
    simpa only [hx] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => R) atTop (𝓝 R))
  have hrad (i : Fin k) : dist u0 (q i) = R :=
    tendsto_nhds_unique (S'.dMl hu' (hq i)) (kH1 i)
  refine ⟨q, hrad, ?_⟩
  intro i l hil
  have hdist := S'.dMl (hq i) (hq l)
  have abK := nPk
    (ht.comp aV7) (aV7.eventually htne)
    (kH1 i) (kH1 l) hdist hR hR
  have kH2 : β ≤ Real.arccos ((2 * R ^ 2 - dist (q i) (q l) ^ 2) / (2 * R ^ 2)) := by
    have hbound : β ≤ Real.arccos
        ((R ^ 2 + R ^ 2 - dist (q i) (q l) ^ 2) / (2 * R * R)) := by
      apply ge_of_tendsto abK
      filter_upwards [aV7.eventually hangle] with j hj
      exact hj i l hil
    convert hbound using 1
    congr 1
    ring
  rw [hrad i, hrad l]
  apply cQ R (dist (q i) (q l)) hR d2T dist_nonneg ?_ kH2
  calc
    dist (q i) (q l) ≤ dist (q i) u0 + dist u0 (q l) := dist_triangle _ _ _
    _ = 2 * R := by rw [dist_comm (q i), hrad i, hrad l]; ring
end Poincare.Alexandrov
end
end
section
noncomputable section
open Set Filter Topology
open Poincare.GromovHausdorff
namespace Poincare.Alexandrov
theorem szT
    {X : ℕ → aIy} {Y : aIy}
    (hX : ∀ j, bsn (X j).carrier) (h : cOf X Y) :
    bsn Y.carrier := by
  obtain ⟨f, hf⟩ := nPf h
  intro q hq
  exact szQ hX hq (fun a b => hf (q a) (q b))
theorem szU
    {X : ℕ → axe} {Y : axe}
    (hX : ∀ j, bsn (X j).carrier)
    (h : aVe X Y) :
    bsn Y.carrier := by
  intro q hq
  let r : ℝ := 1 + ∑ i : Fin 4, dist (q i) Y.base
  have hsum : 0 ≤ ∑ i : Fin 4, dist (q i) Y.base :=
    Finset.sum_nonneg (fun _ _ => dist_nonneg)
  have hr : 0 < r := by dsimp [r]; linarith
  have hqr (i : Fin 4) : q i ∈ Metric.ball Y.base r := by
    rw [Metric.mem_ball]
    have hi := Finset.single_le_sum (fun (j : Fin 4) _ =>
      show 0 ≤ dist (q j) Y.base from dist_nonneg) (Finset.mem_univ i)
    dsimp [r]
    linarith
  obtain ⟨δ, _, hpos, hconv⟩ := h r hr
  have ahJ (j : ℕ) : bsn (asB (X j) (r + δ j) (hpos j)).carrier :=
    (hX j).kH0 (f := Subtype.val) (Isometry.of_dist_eq (fun _ _ => rfl))
  have abE := szT ahJ hconv
  let q' : Fin 4 → (asB Y r hr).carrier := fun i => ⟨q i, hqr i⟩
  have hq' : Function.Injective q' := fun a b hab => hq (congrArg Subtype.val hab)
  exact abE q' hq'
end Poincare.Alexandrov
end
end
section
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace PoincareMT.h8h
variable {N : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin N)
theorem k4z {R : ℝ} (hR : 0 < R)
    (X : aW → E)
    (hXc : Ql X (closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}))
    (hX : Qf ℝ 1 X (ball (0 : aW) R ∩ {z | 0 < z 1}))
    (D : aW → aW →L[ℝ] E)
    (hD : Ql D (closedBall 0 (R / 2) ∩ {z | 0 ≤ z 1}))
    (b90 : EqOn D (fderiv ℝ X) (ball 0 (R / 2) ∩ {z | 0 < z 1})) :
    Qf ℝ 1 X (closedBall 0 (R / 4) ∩ {z | 0 ≤ z 1}) := by
  let U := ball (0 : aW) (R / 2) ∩ {z | 0 < z 1}
  let S := closedBall (0 : aW) (R / 2) ∩ {z | 0 ≤ z 1}
  let K := closedBall (0 : aW) (R / 4) ∩ {z | 0 ≤ z 1}
  have hUS : U ⊆ S := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z 1 from hz.2).le⟩
  have hKS : K ⊆ S := fun z hz =>
    ⟨closedBall_subset_closedBall (by linarith) hz.1, hz.2⟩
  have h5S : S ⊆ closedBall (0 : aW) R ∩ {z | 0 ≤ z 1} :=
    fun z hz => ⟨closedBall_subset_closedBall (by linarith) hz.1, hz.2⟩
  have k4A : U ⊆ ball (0 : aW) R ∩ {z | 0 < z 1} :=
    fun z hz => ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
  have hUopen : IsOpen U := isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous)
  have dzT : Convex ℝ U := (convex_ball _ _).inter
    (convex_halfSpace_gt (show IsLinearMap ℝ (fun z : aW => z 1) from
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩) 0)
  have hclosure : closure U ⊆ S := closure_minimal hUS
    (isClosed_closedBall.inter (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous))
  have k4B : K ⊆ closure U := by
    let pr : aW →L[ℝ] ℝ := EuclideanSpace.proj 1
    have hsurj : Function.Surjective pr := by
      intro t
      refine ⟨t • EuclideanSpace.basisFun (Fin 2) ℝ 1, ?_⟩
      change (t • EuclideanSpace.basisFun (Fin 2) ℝ 1) 1 = t
      simp [EuclideanSpace.single]
    have kF : closure {z : aW | 0 < z 1} = {z | 0 ≤ z 1} := by
      change closure (pr ⁻¹' Ioi 0) = pr ⁻¹' Ici 0
      rw [pr.closure_preimage hsurj, closure_Ioi]
    intro z hz
    apply isOpen_ball.inter_closure
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      have hh := mem_closedBall_zero_iff.mp hz.1
      linarith
    · rw [kF]
      exact hz.2
  have hder (x : aW) (hx : x ∈ K) : HasFDerivWithinAt X (D x) K x := by
    have abE : Tendsto (fderiv ℝ X) (𝓝[U] x) (𝓝 (D x)) := by
      apply ((hD x (hKS hx)).mono_left (nhdsWithin_mono _ hUS)).congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact b90 hz
    have hh := hasFDerivWithinAt_closure_of_tendsto_fderiv
      (hX.differentiableOn_one.mono k4A) dzT hUopen
      (fun y hy => (hXc y (h5S (hclosure hy))).mono (hUS.trans h5S)) abE
    exact hh.mono k4B
  change Qf ℝ ((0 : ℕ∞ω) + 1) X K
  rw [contDiffOn_succ_iff_hasFDerivWithinAt (by norm_num : (0 : ℕ∞ω) ≠ ∞)]
  intro x hx
  refine ⟨K, ?_, ?_, D, hder, contDiffOn_zero.mpr (hD.mono hKS)⟩
  · rw [insert_eq_of_mem hx]
    exact self_mem_nhdsWithin
  · intro h
    norm_num at h
end PoincareMT.h8h
end
end
section
set_option autoImplicit true
namespace PoincareMT.M08
export PoincareMT.aaE.aun (jvU)
end PoincareMT.M08
end
section
noncomputable section
open Set
open scoped Topology ENNReal NNReal
namespace PoincareMT
theorem oEx
    {X : Type*} [PseudoEMetricSpace X] (γ : ℝ → X) {L : ℝ} (hL : 0 ≤ L) :
    eVariationOn (fun t => γ (L * t)) (Icc 0 1) = eVariationOn γ (Icc 0 L) := by
  have hmono : MonotoneOn (fun t : ℝ => L * t) (Icc 0 1) :=
    fun _ _ _ _ h => mul_le_mul_of_nonneg_left h hL
  have himage : (fun t : ℝ => L * t) '' Icc 0 1 = Icc 0 L := by
    simpa using (continuous_const.mul continuous_id).continuousOn.image_Icc_of_monotoneOn
      (by norm_num : (0 : ℝ) ≤ 1) hmono
  change eVariationOn (γ ∘ fun t => L * t) (Icc 0 1) = _
  rw [eVariationOn.comp_eq_of_monotoneOn γ _ hmono, himage]
theorem uE5
    {X : Type*} [MetricSpace X] {K : Set X} {γ : ℝ → X} {L : ℝ}
    (hL : 0 ≤ L) (hc : Ql γ (Icc 0 L))
    (hunit : HasUnitSpeedOn γ (Icc 0 L)) (abP : MapsTo γ (Icc 0 L) K)
    (hmin : ∀ τ : ℝ → X, Ql τ (Icc 0 1) →
      τ 0 = γ 0 → τ 1 = γ L → MapsTo τ (Icc 0 1) K →
      ENNReal.ofReal L ≤ eVariationOn τ (Icc 0 1)) : InjOn γ (Icc 0 L) := by
  classical
  intro a ha b hb heq
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha heq.symm (le_of_not_ge hab)).symm
  by_contra hne
  have hab' : a < b := lt_of_le_of_ne hab hne
  let σ : ℝ → X := (Icc a b).piecewise (fun _ => γ a) γ
  have hleft : EqOn σ γ (Icc 0 a) := by
    intro t ht
    by_cases h : t ∈ Icc a b
    · have hta : t = a := le_antisymm ht.2 h.1
      simp [σ, hta, hab]
    · simp [σ, h]
  have agG : EqOn σ (fun _ => γ a) (Icc a b) := by
    intro t ht
    simp [σ, ht]
  have hright : EqOn σ γ (Icc b L) := by
    intro t ht
    by_cases h : t ∈ Icc a b
    · have htb : t = b := le_antisymm h.2 ht.1
      simp [σ, htb, hab, heq]
    · simp [σ, h]
  have hσc : Ql σ (Icc 0 L) := by
    apply ContinuousOn.piecewise _ continuousOn_const (hc.mono inter_subset_left)
    intro t ht
    have ht' := ht.2
    rw [frontier_Icc hab, mem_insert_iff, mem_singleton_iff] at ht'
    rcases ht' with rfl | rfl
    · rfl
    · exact heq
  have lc4 : MapsTo σ (Icc 0 L) K := by
    intro t ht
    by_cases h : t ∈ Icc a b
    · simpa [σ, h] using abP ha
    · simpa [σ, h] using abP ht
  have hva : eVariationOn σ (Icc 0 a) = ENNReal.ofReal a := by
    rw [eVariationOn.eq_of_eqOn hleft]
    have h := hunit (show (0 : ℝ) ∈ Icc 0 L from ⟨le_rfl, hL⟩) ha
    have hi : Icc 0 L ∩ Icc 0 a = Icc 0 a :=
      inter_eq_right.mpr (Icc_subset_Icc le_rfl ha.2)
    simpa only [hi, NNReal.coe_one, one_mul, sub_zero] using h
  have fCj : eVariationOn σ (Icc a b) = 0 := by
    rw [eVariationOn.eq_of_eqOn agG]
    apply eVariationOn.constant_on
    rintro _ ⟨s, _, rfl⟩ _ ⟨t, _, rfl⟩
    rfl
  have hvb : eVariationOn σ (Icc b L) = ENNReal.ofReal (L - b) := by
    rw [eVariationOn.eq_of_eqOn hright]
    have h := hunit hb (show L ∈ Icc 0 L from ⟨hL, le_rfl⟩)
    have hi : Icc 0 L ∩ Icc b L = Icc b L :=
      inter_eq_right.mpr (Icc_subset_Icc hb.1 le_rfl)
    simpa only [hi, NNReal.coe_one, one_mul] using h
  have uE6 : eVariationOn σ (Icc 0 b) = ENNReal.ofReal a := by
    have h := eVariationOn.Icc_add_Icc σ (s := univ) ha.1 hab (mem_univ a)
    simpa only [univ_inter, hva, fCj, add_zero] using h.symm
  have hvσ : eVariationOn σ (Icc 0 L) = ENNReal.ofReal (a + (L - b)) := by
    have h := eVariationOn.Icc_add_Icc σ (s := univ) hb.1 hb.2 (mem_univ b)
    rw [univ_inter, univ_inter, univ_inter, uE6, hvb,
      ← ENNReal.ofReal_add ha.1 (sub_nonneg.mpr hb.2)] at h
    exact h.symm
  have jg : MapsTo (fun t : ℝ => L * t) (Icc 0 1) (Icc 0 L) := by
    intro t ht
    exact ⟨mul_nonneg hL ht.1, by simpa using mul_le_mul_of_nonneg_left ht.2 hL⟩
  have hmin' := hmin (fun t => σ (L * t))
    (hσc.comp (continuous_const.mul continuous_id).continuousOn jg)
    (by simpa only [mul_zero] using hleft ⟨le_rfl, ha.1⟩)
    (by simpa only [mul_one] using hright ⟨hb.2, le_rfl⟩)
    (lc4.comp jg)
  rw [oEx σ hL, hvσ] at hmin'
  have hreal := (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg ha.1 (sub_nonneg.mpr hb.2))).mp hmin'
  linarith
theorem uE7
    {X : Type*} [MetricSpace X] {K : Set X} (hK : Qj K)
    {z y : X} {σ : ℝ → X}
    (hc : Ql σ (Icc 0 1)) (h0 : σ 0 = z) (h1 : σ 1 = y)
    (abP : MapsTo σ (Icc 0 1) K)
    (hv : BoundedVariationOn σ (Icc 0 1)) :
    ∃ (η : ℝ → X) (L : ℝ), 0 ≤ L ∧ η 0 = z ∧ η L = y ∧
      MapsTo η (Icc 0 L) K ∧ HasUnitSpeedOn η (Icc 0 L) ∧
      LipschitzOnWith 1 η (Icc 0 L) ∧ InjOn η (Icc 0 L) ∧
      (∀ τ : ℝ → X, Ql τ (Icc 0 1) → τ 0 = z → τ 1 = y →
        MapsTo τ (Icc 0 1) K → ENNReal.ofReal L ≤ eVariationOn τ (Icc 0 1)) := by
  obtain ⟨η, L, hL, hη0, hη1, jxe, fLj, fLk, _, bRU⟩ :=
    uE8 hK hc h0 h1 abP hv
  refine ⟨η, L, hL, hη0, hη1, jxe, fLj, fLk, ?_, bRU⟩
  apply uE5 hL
    fLk.continuousOn fLj jxe
  simpa only [hη0, hη1] using bRU
end PoincareMT
end
end
section
set_option warningAsError true
open Set
open scoped ContDiff
namespace PoincareMT.M64.aES
local notation "S" => Set.prod (univ : Set ℝ) (Icc (0 : ℝ) 1)
theorem uyp
    {Z : Type*} [MetricSpace Z] {f : ℝ × ℝ → Z}
    (hf : Ql f S) {period : ℝ} (p8 : 0 < period)
    (hp : ∀ s ∈ Icc (0 : ℝ) 1, Function.Periodic (fun x => f (x, s)) period)
    {s0 : ℝ} (hs0 : s0 ∈ Icc (0 : ℝ) 1)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ s ∈ Icc (0 : ℝ) 1, |s - s0| < delta →
      ∀ x, dist (f (x, s)) (f (x, s0)) < epsilon := by
  have hK : Qj (Icc (0 : ℝ) period ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hcont := hf.mono (show Icc (0 : ℝ) period ×ˢ Icc (0 : ℝ) 1 ⊆ S from
    fun _ hp => ⟨mem_univ _, hp.2⟩)
  obtain ⟨delta, hdelta, iJ⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hcont) epsilon hepsilon
  refine ⟨delta, hdelta, ?_⟩
  intro s hs hdist x
  have uyq : Function.Periodic
      (fun y => dist (f (y, s)) (f (y, s0))) period := by
    intro y
    exact congrArg₂ dist (hp s hs y) (hp s0 hs0 y)
  obtain ⟨y, hy, hxy⟩ := uyq.exists_mem_Ico₀ p8 x
  rw [hxy]
  have oCb : y ∈ Icc (0 : ℝ) period := ⟨hy.1, hy.2.le⟩
  apply iJ (y, s) ⟨oCb, hs⟩ (y, s0) ⟨oCb, hs0⟩
  simpa only [Prod.dist_eq, dist_self, Real.dist_eq,
    max_eq_right (abs_nonneg (s - s0))] using hdist
variable {W : Type*} [Qd W] [Qk ℝ W]
theorem uyr {f : ℝ × ℝ → W}
    (hf : Qf ℝ 2 f S) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {period : ℝ} (hp : Function.Periodic (fun x => f (x, s)) period) :
    Function.Periodic (fun x => laP f (x, s)) period := by
  have hc := uw2 hf hs
  have hc1 : Qc ℝ 1 (deriv (fun x => f (x, s))) := hc.deriv' (n := 1)
  have hp1 := hp.a2J (hc.differentiable (by norm_num))
  have hp2 := hp1.a2J (hc1.differentiable (by norm_num))
  intro x
  simp only [laP, hp x, hp1 x, hp2 x]
theorem uys {f : ℝ × ℝ → W}
    (hf : Qf ℝ 2 f S) {period : ℝ} (p8 : 0 < period)
    (hp : ∀ s ∈ Icc (0 : ℝ) 1, Function.Periodic (fun x => f (x, s)) period)
    {s0 : ℝ} (hs0 : s0 ∈ Icc (0 : ℝ) 1)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ s ∈ Icc (0 : ℝ) 1, |s - s0| < delta → ∀ x,
      ‖f (x, s) - f (x, s0)‖ < epsilon ∧
      ‖deriv (fun y => f (y, s)) x - deriv (fun y => f (y, s0)) x‖ < epsilon ∧
      ‖deriv (deriv (fun y => f (y, s))) x -
        deriv (deriv (fun y => f (y, s0))) x‖ < epsilon := by
  obtain ⟨delta, hdelta, iJ⟩ := uyp
    (uw4 hf) p8
    (fun s hs => uyr hf hs (hp s hs)) hs0 hepsilon
  refine ⟨delta, hdelta, ?_⟩
  intro s hs hdist x
  have h := iJ s hs hdist x
  rw [dist_eq_norm] at h
  change max ‖f (x, s) - f (x, s0)‖
    (max ‖deriv (fun y => f (y, s)) x - deriv (fun y => f (y, s0)) x‖
      ‖deriv (deriv (fun y => f (y, s))) x -
        deriv (deriv (fun y => f (y, s0))) x‖) < epsilon at h
  exact ⟨(max_lt_iff.mp h).1, (max_lt_iff.mp (max_lt_iff.mp h).2).1,
    (max_lt_iff.mp (max_lt_iff.mp h).2).2⟩
end PoincareMT.M64.aES
end
section
noncomputable section
open MeasureTheory FourierTransform Filter LineDeriv
open scoped Topology SchwartzMap ContDiff ComplexConjugate LineDeriv
namespace Complex
def aKc : ℕ → 𝓢(ℂ, ℂ) → ℝ
  | 0, h => ‖h.toLp 2 volume‖
  | m + 1, h => aKc m h +
      aKc m (∂_{(1 : ℂ)} h) +
      aKc m (∂_{I} h)
private theorem eMx (m : ℕ) (h : 𝓢(ℂ, ℂ)) :
    0 ≤ aKc m h := by
  induction m generalizing h with
  | zero => exact norm_nonneg _
  | succ m ih => exact add_nonneg (add_nonneg (ih _) (ih _)) (ih _)
private theorem ort (m : ℕ) (h : 𝓢(ℂ, ℂ)) :
    aKc m h ≤ aKc (m + 1) h := by
  dsimp only [aKc]
  linarith [eMx m (∂_{(1 : ℂ)} h), eMx m (∂_{I} h)]
theorem t6I {m n : ℕ} (hmn : m ≤ n) (h : 𝓢(ℂ, ℂ)) :
    aKc m h ≤ aKc n h :=
  (monotone_nat_of_le_succ fun j => ort j h) hmn
theorem orm (m : ℕ) (h : 𝓢(ℂ, ℂ)) (i : Fin 2) :
    aKc m (∂_{orthonormalBasisOneI i} h) ≤
      aKc (m + 1) h := by
  rw [coe_orthonormalBasisOneI]
  fin_cases i
  · change aKc m (∂_{(1 : ℂ)} h) ≤ _
    change _ ≤ aKc m h + aKc m (∂_{(1 : ℂ)} h) +
      aKc m (∂_{I} h)
    linarith [eMx m h, eMx m (∂_{I} h)]
  · change aKc m (∂_{I} h) ≤ _
    change _ ≤ aKc m h + aKc m (∂_{(1 : ℂ)} h) +
      aKc m (∂_{I} h)
    linarith [eMx m h, eMx m (∂_{(1 : ℂ)} h)]
private theorem oru (m : ℕ) (f g : 𝓢(ℂ, ℂ)) :
    aKc m (f + g) ≤
      aKc m f + aKc m g := by
  induction m generalizing f g with
  | zero =>
      change ‖(SchwartzMap.toLpCLM ℂ ℂ 2 volume) (f + g)‖ ≤ _
      rw [map_add]
      exact norm_add_le _ _
  | succ m ih =>
      simp only [aKc, lineDerivOp_add]
      linarith [ih f g, ih (∂_{(1 : ℂ)} f) (∂_{(1 : ℂ)} g),
        ih (∂_{I} f) (∂_{I} g)]
private theorem k5L (m : ℕ) (μ h : 𝓢(ℂ, ℂ))
    (hμ : Qb (μ : ℂ → ℂ))
    (hμ1 : Qb ((∂_{(1 : ℂ)} μ : 𝓢(ℂ, ℂ)) : ℂ → ℂ))
    (hμI : Qb ((∂_{I} μ : 𝓢(ℂ, ℂ)) : ℂ → ℂ)) :
    aKc (m + 1) (cZM μ hμ h) ≤
      aKc m (cZM μ hμ h) +
      (aKc m (cZM μ hμ (∂_{(1 : ℂ)} h)) +
        aKc m (cZM (∂_{(1 : ℂ)} μ) hμ1 h)) +
      (aKc m (cZM μ hμ (∂_{I} h)) +
        aKc m (cZM (∂_{I} μ) hμI h)) := by
  simp only [aKc, t6m]
  exact _root_.add_le_add (_root_.add_le_add le_rfl (oru m _ _))
    (oru m _ _)
private theorem jtT (m : ℕ) (μ : 𝓢(ℂ, ℂ))
    (hμ : Qb (μ : ℂ → ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : 𝓢(ℂ, ℂ),
      aKc m (cZM μ hμ h) ≤
        C * aKc m h := by
  induction m generalizing μ with
  | zero =>
      refine ⟨SchwartzMap.seminorm ℝ 0 0 μ, apply_nonneg _ _, fun h => ?_⟩
      exact k5F μ hμ (μ.norm_le_seminorm ℝ) h
  | succ m ih =>
      have hμ1 : Qb ((∂_{(1 : ℂ)} μ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) :=
        hμ.fderiv_apply (𝕜 := ℝ) 1
      have hμI : Qb ((∂_{I} μ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) :=
        hμ.fderiv_apply (𝕜 := ℝ) I
      obtain ⟨C, hC, hbound⟩ := ih μ hμ
      obtain ⟨C1, hC1, bIo⟩ := ih (∂_{(1 : ℂ)} μ) hμ1
      obtain ⟨CI, hCI, dNt⟩ := ih (∂_{I} μ) hμI
      refine ⟨C + C1 + CI, by positivity, fun h => ?_⟩
      have ad7 := k5L m μ h hμ hμ1 hμI
      have nW := ort m h
      have tW : aKc (m + 1) h =
          aKc m h + aKc m (∂_{(1 : ℂ)} h) +
            aKc m (∂_{I} h) := rfl
      nlinarith [hbound h, hbound (∂_{(1 : ℂ)} h), hbound (∂_{I} h),
        bIo h, dNt h]
theorem t60 (m : ℕ) (μ : 𝓢(ℂ, ℂ))
    (hμ : Qb (μ : ℂ → ℂ)) {k : ℝ} (hbound : ∀ z, ‖μ z‖ ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : 𝓢(ℂ, ℂ),
      aKc (m + 1) (cZM μ hμ h) ≤
        k * aKc (m + 1) h + C * aKc m h := by
  have hμ1 : Qb ((∂_{(1 : ℂ)} μ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) :=
    hμ.fderiv_apply (𝕜 := ℝ) 1
  have hμI : Qb ((∂_{I} μ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) :=
    hμ.fderiv_apply (𝕜 := ℝ) I
  induction m with
  | zero =>
      obtain ⟨C1, hC1, bIo⟩ := jtT 0 (∂_{(1 : ℂ)} μ) hμ1
      obtain ⟨CI, hCI, dNt⟩ := jtT 0 (∂_{I} μ) hμI
      refine ⟨C1 + CI, add_nonneg hC1 hCI, fun h => ?_⟩
      have ad7 := k5L 0 μ h hμ hμ1 hμI
      have tW : aKc 1 h =
          aKc 0 h + aKc 0 (∂_{(1 : ℂ)} h) +
            aKc 0 (∂_{I} h) := rfl
      have aCM (f : 𝓢(ℂ, ℂ)) :
          aKc 0 (cZM μ hμ f) ≤
            k * aKc 0 f :=
        k5F μ hμ hbound f
      nlinarith [congrArg (fun x : ℝ => k * x) tW,
        aCM h, aCM (∂_{(1 : ℂ)} h), aCM (∂_{I} h),
        bIo h, dNt h]
  | succ m ih =>
      obtain ⟨C, hC, aCM⟩ := ih
      obtain ⟨C1, hC1, bIo⟩ :=
        jtT (m + 1) (∂_{(1 : ℂ)} μ) hμ1
      obtain ⟨CI, hCI, dNt⟩ :=
        jtT (m + 1) (∂_{I} μ) hμI
      refine ⟨C + C1 + CI, by positivity, fun h => ?_⟩
      have ad7 := k5L (m + 1) μ h hμ hμ1 hμI
      have tW : aKc (m + 1 + 1) h =
          aKc (m + 1) h +
            aKc (m + 1) (∂_{(1 : ℂ)} h) +
            aKc (m + 1) (∂_{I} h) := rfl
      have nW : aKc (m + 1) h =
          aKc m h + aKc m (∂_{(1 : ℂ)} h) +
            aKc m (∂_{I} h) := rfl
      nlinarith [congrArg (fun x : ℝ => k * x) tW,
        congrArg (fun x : ℝ => C * x) nW,
        aCM h, aCM (∂_{(1 : ℂ)} h), aCM (∂_{I} h),
        bIo h, dNt h]
def bCv (μ : 𝓢(ℂ, ℂ)) (hμ : Qb (μ : ℂ → ℂ))
    (a : 𝓢(ℂ, ℂ)) : ℕ → 𝓢(ℂ, ℂ)
  | 0 => a
  | n + 1 => cZM μ hμ (bCv μ hμ a n)
theorem t61
    (μ : 𝓢(ℂ, ℂ)) (hμ : Qb (μ : ℂ → ℂ))
    {k : ℝ} (hk : k < 1) (hbound : ∀ z, ‖μ z‖ ≤ k) (a : 𝓢(ℂ, ℂ)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ m : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ,
      aKc m (bCv μ hμ a n) ≤ A * r ^ n := by
  have hk0 : 0 ≤ k := (norm_nonneg (μ 0)).trans (hbound 0)
  let r := (k + 1) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hkr : k < r := by dsimp [r]; linarith
  refine ⟨r, hr0, hr1, fun m => ?_⟩
  induction m with
  | zero =>
      refine ⟨aKc 0 a, eMx 0 a, fun n => ?_⟩
      induction n with
      | zero => simp [bCv]
      | succ n ih =>
          calc
            _ ≤ k * aKc 0 (bCv μ hμ a n) :=
              k5F μ hμ hbound _
            _ ≤ k * (aKc 0 a * r ^ n) :=
              mul_le_mul_of_nonneg_left ih hk0
            _ ≤ r * (aKc 0 a * r ^ n) :=
              mul_le_mul_of_nonneg_right hkr.le
                (mul_nonneg (eMx 0 a) (pow_nonneg hr0.le _))
            _ = _ := by rw [pow_succ]; ring
  | succ m ih =>
      obtain ⟨A, hA, aUl⟩ := ih
      obtain ⟨C, hC, aCM⟩ := t60 m μ hμ hbound
      let B := max (aKc (m + 1) a) (C * A / (r - k))
      have hB0 : 0 ≤ B := (eMx (m + 1) a).trans (le_max_left _ _)
      have t62 : aKc (m + 1) a ≤ B := le_max_left _ _
      have hBC : C * A ≤ B * (r - k) :=
        (div_le_iff₀ (sub_pos.mpr hkr)).mp (le_max_right _ _)
      have hcoef : k * B + C * A ≤ B * r := by nlinarith
      refine ⟨B, hB0, fun n => ?_⟩
      induction n with
      | zero => simpa [bCv] using t62
      | succ n ihn =>
          calc
            _ ≤ k * aKc (m + 1) (bCv μ hμ a n) +
                C * aKc m (bCv μ hμ a n) :=
              aCM _
            _ ≤ k * (B * r ^ n) + C * (A * r ^ n) :=
              _root_.add_le_add (mul_le_mul_of_nonneg_left ihn hk0)
                (mul_le_mul_of_nonneg_left (aUl n) hC)
            _ = (k * B + C * A) * r ^ n := by ring
            _ ≤ (B * r) * r ^ n := mul_le_mul_of_nonneg_right hcoef (pow_nonneg hr0.le _)
            _ = _ := by rw [pow_succ]; ring
end Complex
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Metric Complex
open scoped Topology ContDiff intervalIntegral
namespace PoincareMT.amO
variable {E : Type*} [Qd E] [Qk ℂ E]
theorem tVw (f : ℂ → E) (R : ℝ) :
    (∫ w in ball (0 : ℂ) R, f w) =
      ∫ p in Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 • f (circleMap 0 p.1 p.2) := by
  let T := Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi
  let U := Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
  have hp (p : ℝ × ℝ) : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
    simp [circleMap, Complex.exp_mul_I]
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm]
  change (∫ p in U, p.1 • (ball (0 : ℂ) R).indicator f (Complex.polarCoord.symm p)) = _
  have heq : ∀ p ∈ U,
      p.1 • (ball (0 : ℂ) R).indicator f (Complex.polarCoord.symm p) =
        T.indicator (fun q : ℝ × ℝ => q.1 • f (circleMap 0 q.1 q.2)) p := by
    intro p hpU
    have hp0 : 0 < p.1 := hpU.1
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [norm_polarCoord_symm, abs_of_pos hp0]
    have hb : Complex.polarCoord.symm p ∈ ball (0 : ℂ) R ↔ p.1 < R := by
      rw [mem_ball_zero_iff, hn]
    have hT : p ∈ T ↔ p.1 < R :=
      ⟨fun h => h.1.2, fun h => ⟨⟨hp0, h⟩, hpU.2⟩⟩
    by_cases hr : p.1 < R
    · rw [indicator_of_mem (hb.mpr hr), indicator_of_mem (hT.mpr hr), hp]
    · rw [indicator_of_notMem (fun h => hr (hb.mp h)),
        indicator_of_notMem (fun h => hr (hT.mp h)), smul_zero]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) heq,
    setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  change (∫ p in U ∩ T, p.1 • f (circleMap 0 p.1 p.2)) =
    ∫ p in T, p.1 • f (circleMap 0 p.1 p.2)
  rw [inter_eq_right.mpr (show T ⊆ U from fun _ hpT => ⟨hpT.1.1, hpT.2⟩)]
theorem tVq [Qq E] {ψ : ℂ → E}
    (hψ : Qc ℝ 1 ψ) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun w : ℂ => w⁻¹ • ahO ψ w) (ball (0 : ℂ) R) ∧
      (∫ w in ball (0 : ℂ) R, w⁻¹ • ahO ψ w) =
        (2 : ℂ)⁻¹ • ((∫ θ in (-Real.pi)..Real.pi, ψ (circleMap 0 R θ)) -
          (2 * Real.pi) • ψ 0) := by
  have hi : IntegrableOn (fun w : ℂ => w⁻¹ • ahO ψ w) (closedBall (0 : ℂ) R) :=
    IntegrableOn.smul_continuousOn
      (fdJ.integrableOn_isCompact (isCompact_closedBall _ _))
      (eL5 hψ).continuousOn (isCompact_closedBall _ _)
  refine ⟨hi.mono_set ball_subset_closedBall, ?_⟩
  let T := Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi
  let K := Icc (0 : ℝ) R ×ˢ Icc (-Real.pi) Real.pi
  let P : ℝ × ℝ → E := fun p =>
    fderiv ℝ ψ (circleMap 0 p.1 p.2) (circleMap 0 1 p.2)
  let Q : ℝ × ℝ → E := fun p =>
    I • fderiv ℝ ψ (circleMap 0 p.1 p.2) (I * circleMap 0 1 p.2)
  have hPC : Qe P := jsp hψ (continuous_circleMap 0 1)
  have hQC : Qe Q :=
    (jsp hψ ((continuous_circleMap 0 1).const_mul I)).const_smul I
  have hPI : IntegrableOn P K :=
    hPC.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hQI : IntegrableOn Q K :=
    hQC.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hTK : T ⊆ K := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have afm (H : ℝ × ℝ → E) (hH : IntegrableOn H K) :
      (∫ p in T, H p) = ∫ r in (0 : ℝ)..R, ∫ θ in (-Real.pi)..Real.pi, H (r, θ) := by
    calc
      _ = ∫ p in K, H p :=
        setIntegral_congr_set (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc)
      _ = ∫ r in Icc (0 : ℝ) R, ∫ θ in Icc (-Real.pi) Real.pi, H (r, θ) :=
        setIntegral_prod H hH
      _ = _ := by
        simp only [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hπ,
          setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
  have tVx : IntegrableOn (Function.uncurry fun r θ : ℝ => P (r, θ))
      (uIoc (0 : ℝ) R ×ˢ uIoc (-Real.pi) Real.pi) := by
    change IntegrableOn P (uIoc (0 : ℝ) R ×ˢ uIoc (-Real.pi) Real.pi)
    rw [uIoc_of_le hR.le, uIoc_of_le hπ]
    exact hPI.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have bLk : (∫ p in T, P p) =
      (∫ θ in (-Real.pi)..Real.pi, ψ (circleMap 0 R θ)) - (2 * Real.pi) • ψ 0 := by
    rw [afm P hPI, intervalIntegral_intervalIntegral_swap tVx]
    calc
      _ = ∫ θ in (-Real.pi)..Real.pi, ψ (circleMap 0 R θ) - ψ 0 := by
        apply intervalIntegral.integral_congr
        intro θ _
        exact tVn hψ R θ
      _ = _ := by
        have hc : IntervalIntegrable (fun θ => ψ (circleMap 0 R θ)) volume
            (-Real.pi) Real.pi :=
          (hψ.continuous.comp (continuous_circleMap 0 R)).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub
          hc intervalIntegrable_const, intervalIntegral.integral_const]
        congr 2
        ring
  have bCh : (∫ p in T, Q p) = 0 := by
    rw [afm Q hQI, intervalIntegral.integral_of_le hR.le]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact tVo hψ hr.1
  calc
    _ = (2 : ℂ)⁻¹ • ∫ p in T, P p + Q p := by
      rw [tVw, ← integral_smul]
      apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
      intro p hpT
      exact tVi (fderiv ℝ ψ (circleMap 0 p.1 p.2)) hpT.1.1 p.2
    _ = _ := by
      rw [integral_add (hPI.mono_set hTK) (hQI.mono_set hTK), bLk, bCh, add_zero]
end PoincareMT.amO
end
section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology
namespace PoincareMT.amO
variable {E : Type*} [Qd E]
theorem gsU {h : ℂ → E} {R B : ℝ}
    (hh : AEStronglyMeasurable h volume)
    (hs : Function.support h ⊆ closedBall (0 : ℂ) R)
    (hb : ∀ w, ‖h w‖ ≤ B) : Integrable h := by
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  have hc : IntegrableOn (fun _ : ℂ => B) (closedBall (0 : ℂ) R) :=
    integrableOn_const (isCompact_closedBall (0 : ℂ) R).measure_lt_top.ne
  apply hc.mono' hh.restrict
  exact ae_of_all _ hb
variable [Qk ℂ E]
def c9C (δ : ℝ) (h : ℂ → E) (z : ℂ) : E :=
  (Real.pi : ℂ)⁻¹ • ∫ w : ℂ, bxY δ (z - w) • h w
theorem tUR {h : ℂ → E} {δ R B : ℝ}
    (hδ : 0 < δ) (hh : AEStronglyMeasurable h volume)
    (hs : Function.support h ⊆ closedBall (0 : ℂ) R)
    (hb : ∀ w, ‖h w‖ ≤ B) (z : ℂ) :
    Integrable (fun w : ℂ => bxY δ (z - w) • h w) := by
  have hm : AEStronglyMeasurable
      (fun w : ℂ => bxY δ (z - w) • h w) volume :=
    ((gsV hδ).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hh
  apply ((gsU hh hs hb).norm.const_mul δ⁻¹).mono' hm
  filter_upwards with w
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (h4X hδ (z - w))
    (norm_nonneg _)
theorem tUS [Qq E]
    {h : ℂ → E} {δ R B : ℝ} (hδ : 0 < δ)
    (hh : AEStronglyMeasurable h volume)
    (hs : Function.support h ⊆ closedBall (0 : ℂ) R)
    (hb : ∀ w, ‖h w‖ ≤ B) : Qe (c9C δ h) := by
  have aNB := gsV hδ
  have hdom := ((gsU hh hs hb).norm.const_mul δ⁻¹)
  have hi : Qe (fun z : ℂ => ∫ w : ℂ, bxY δ (z - w) • h w) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply continuousAt_of_dominated (bound := fun w => δ⁻¹ * ‖h w‖)
    · exact Eventually.of_forall fun t =>
        (aNB.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hh
    · filter_upwards with t
      filter_upwards with w
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (h4X hδ (t - w))
        (norm_nonneg _)
    · exact hdom
    · exact ae_of_all _ fun w =>
        (show Continuous (fun t : ℂ => bxY δ (t - w) • h w) from
          (aNB.comp (continuous_id.sub continuous_const)).smul continuous_const).continuousAt
  exact hi.const_smul (Real.pi : ℂ)⁻¹
end PoincareMT.amO
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace PoincareMT.avb
theorem k4z {R : ℝ} (hR : 0 < R)
    (X : aW → lQ)
    (hXc : Ql X (closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}))
    (hX : Qf ℝ 1 X (ball (0 : aW) R ∩ {z | 0 < z 1}))
    (D : aW → aW →L[ℝ] lQ)
    (hD : Ql D (closedBall 0 (R / 2) ∩ {z | 0 ≤ z 1}))
    (b90 : EqOn D (fderiv ℝ X) (ball 0 (R / 2) ∩ {z | 0 < z 1})) :
    Qf ℝ 1 X (closedBall 0 (R / 4) ∩ {z | 0 ≤ z 1}) := by
  let U := ball (0 : aW) (R / 2) ∩ {z | 0 < z 1}
  let S := closedBall (0 : aW) (R / 2) ∩ {z | 0 ≤ z 1}
  let K := closedBall (0 : aW) (R / 4) ∩ {z | 0 ≤ z 1}
  have hUS : U ⊆ S := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z 1 from hz.2).le⟩
  have hKS : K ⊆ S := fun z hz =>
    ⟨closedBall_subset_closedBall (by linarith) hz.1, hz.2⟩
  have h5S : S ⊆ closedBall (0 : aW) R ∩ {z | 0 ≤ z 1} :=
    fun z hz => ⟨closedBall_subset_closedBall (by linarith) hz.1, hz.2⟩
  have k4A : U ⊆ ball (0 : aW) R ∩ {z | 0 < z 1} :=
    fun z hz => ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
  have hUopen : IsOpen U := isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous)
  have dzT : Convex ℝ U := (convex_ball _ _).inter
    (convex_halfSpace_gt (show IsLinearMap ℝ (fun z : aW => z 1) from
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩) 0)
  have hclosure : closure U ⊆ S := closure_minimal hUS
    (isClosed_closedBall.inter (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous))
  have k4B : K ⊆ closure U := by
    let pr : aW →L[ℝ] ℝ := EuclideanSpace.proj 1
    have hsurj : Function.Surjective pr := by
      intro t
      refine ⟨t • EuclideanSpace.basisFun (Fin 2) ℝ 1, ?_⟩
      change (t • EuclideanSpace.basisFun (Fin 2) ℝ 1) 1 = t
      simp [EuclideanSpace.single]
    have kF : closure {z : aW | 0 < z 1} = {z | 0 ≤ z 1} := by
      change closure (pr ⁻¹' Ioi 0) = pr ⁻¹' Ici 0
      rw [pr.closure_preimage hsurj, closure_Ioi]
    intro z hz
    apply isOpen_ball.inter_closure
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      have hh := mem_closedBall_zero_iff.mp hz.1
      linarith
    · rw [kF]
      exact hz.2
  have hder (x : aW) (hx : x ∈ K) : HasFDerivWithinAt X (D x) K x := by
    have abE : Tendsto (fderiv ℝ X) (𝓝[U] x) (𝓝 (D x)) := by
      apply ((hD x (hKS hx)).mono_left (nhdsWithin_mono _ hUS)).congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact b90 hz
    have hh := hasFDerivWithinAt_closure_of_tendsto_fderiv
      (hX.differentiableOn_one.mono k4A) dzT hUopen
      (fun y hy => (hXc y (h5S (hclosure hy))).mono (hUS.trans h5S)) abE
    exact hh.mono k4B
  change Qf ℝ ((0 : ℕ∞ω) + 1) X K
  rw [contDiffOn_succ_iff_hasFDerivWithinAt (by norm_num : (0 : ℕ∞ω) ≠ ∞)]
  intro x hx
  refine ⟨K, ?_, ?_, D, hder, contDiffOn_zero.mpr (hD.mono hKS)⟩
  · rw [insert_eq_of_mem hx]
    exact self_mem_nhdsWithin
  · intro h
    norm_num at h
end PoincareMT.avb
end
end
section
open Set Filter Metric
open scoped Topology ContDiff Manifold
universe u
namespace PoincareMT
variable {M : Type u} [Qh M]
  [Qs (Qa ℝ (Fin 3)) M] [Qu (𝓡 3) ∞ M] {N : ℕ}
theorem tX5 (e : M → Qa ℝ (Fin N))
    (he : Qy (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e) (p : M) :
    ∃ (L : Qa ℝ (Fin N) →L[ℝ] Qa ℝ (Fin 3))
      (P : Qa ℝ (Fin 3) → M) (ρ δ K : ℝ),
      0 < ρ ∧ 0 < δ ∧ 0 < K ∧ P 0 = p ∧
      ContMDiffOn (𝓡 3) (𝓡 3) 1 P (ball 0 (2 * ρ)) ∧
      (∀ y ∈ closedBall (0 : Qa ℝ (Fin 3)) ρ,
        ‖fderiv ℝ (e ∘ P) y‖ ≤ K) ∧
      ∀ q : M, dist (e q) (e p) < δ →
        ‖L (e q - e p)‖ < ρ / 4 ∧ P (L (e q - e p)) = q := by
  obtain ⟨L, P, hP0, hP, hinv⟩ := jsK e he hinj p
  have hP1 : ContMDiffAt (𝓡 3) (𝓡 3) 1 P 0 := hP.of_le (by simp)
  obtain ⟨W, hW, tX6⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).mp hP1
  have heP : Qz ℝ ∞ (e ∘ P) 0 :=
    contMDiffAt_iff_contDiffAt.mp (he.contMDiffAt.comp 0 hP)
  let K := ‖fderiv ℝ (e ∘ P) 0‖ + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  have hKn : ∀ᶠ y in 𝓝 (0 : Qa ℝ (Fin 3)),
      ‖fderiv ℝ (e ∘ P) y‖ < K :=
    ((heP.fderiv_right (m := 0) (by simp)).continuousAt.norm).eventually
      (Iio_mem_nhds (by dsimp only [K]; linarith))
  obtain ⟨η, hη, hηW⟩ := Metric.mem_nhds_iff.mp (inter_mem hW hKn)
  let ρ := η / 3
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have b5o : ContMDiffOn (𝓡 3) (𝓡 3) 1 P (ball 0 (2 * ρ)) :=
    tX6.mono (fun y hy => (hηW (by
      apply ball_subset_ball (show 2 * ρ ≤ η by dsimp only [ρ]; linarith) hy)).1)
  have bfd (y : Qa ℝ (Fin 3)) (hy : y ∈ closedBall 0 ρ) :
      ‖fderiv ℝ (e ∘ P) y‖ ≤ K :=
    (hηW ((closedBall_subset_ball (by dsimp only [ρ]; linarith)) hy)).2.le
  have hinv' : ∀ᶠ z in 𝓝 (e p), ∀ q : M, e q = z → P (L (e q - e p)) = q := by
    rw [hemb.isInducing.nhds_eq_comap p, Filter.eventually_comap] at hinv
    exact hinv
  have dPs : ∀ᶠ z in 𝓝 (e p), ‖L (z - e p)‖ < ρ / 4 := by
    have hc : Qe (fun z => ‖L (z - e p)‖) :=
      (L.continuous.comp (continuous_id.sub continuous_const)).norm
    have cQ : ‖L (e p - e p)‖ < ρ / 4 := by
      simpa only [sub_self, map_zero, norm_zero] using (show 0 < ρ / 4 by positivity)
    exact hc.continuousAt.eventually (Iio_mem_nhds cQ)
  obtain ⟨δ, hδ, k3T⟩ := Metric.mem_nhds_iff.mp (inter_mem hinv' dPs)
  refine ⟨L, P, ρ, δ, K, hρ, hδ, hK, hP0, b5o, bfd, ?_⟩
  intro q hq
  have h := k3T (show e q ∈ ball (e p) δ from hq)
  exact ⟨h.2, h.1 q rfl⟩
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qh M]
  [Qs (Qa ℝ (Fin 3)) M] [Qu (𝓡 3) ∞ M] {N : ℕ}
private theorem oop (p : M) {x : Qa ℝ (Fin 3)}
    (hx : x ∈ (extChartAt (𝓡 3) p).target) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) p).symm x) := by
  have hleft := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hx
  have hright := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hx
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hleft hright
  have hi := ContinuousLinearMap.IsInvertible.of_inverse hright hleft
  exact hi.bijective
theorem tYi (g : RiemannianMetric 3 M)
    (e : M → Qa ℝ (Fin N)) (psi : Qa ℝ (Fin 3) → M)
    (x : Qa ℝ (Fin 3))
    (he : Qo (𝓡 3) (𝓡 N) e (psi x))
    (aad : Qo (𝓡 3) (𝓡 3) psi x)
    (hinj : Function.Injective (mfderiv (𝓡 3) (𝓡 N) e (psi x)))
    (hbij : Function.Bijective (mfderiv (𝓡 3) (𝓡 3) psi x)) :
    aTv g e (psi x) =
      aqW.jsO (fderiv ℝ (e ∘ psi) x) (g.c7 psi x) := by
  let : Bundle.RiemannianBundle (Qr (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (Qr (𝓡 3) (psi x)) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin 3))
      (Qr (𝓡 3) : M → Type _) (psi x)
  have : Qq (Qr (𝓡 3) (psi x)) := FiniteDimensional.complete ℝ _
  let A : Qr (𝓡 3) (psi x) →L[ℝ] Qa ℝ (Fin N) :=
    mfderiv (𝓡 3) (𝓡 N) e (psi x)
  let D : Qa ℝ (Fin 3) →L[ℝ] Qr (𝓡 3) (psi x) :=
    mfderiv (𝓡 3) (𝓡 3) psi x
  let J : Qa ℝ (Fin 3) ≃L[ℝ] Qr (𝓡 3) (psi x) :=
    (LinearEquiv.ofBijective D.toLinearMap hbij).toContinuousLinearEquiv
  have hdf : fderiv ℝ (e ∘ psi) x = A.comp (J : Qa ℝ (Fin 3) →L[ℝ] _) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp x he aad
  have d7 : g.c7 psi x =
      ContinuousLinearMap.bilinearComp (innerSL ℝ)
        (J : Qa ℝ (Fin 3) →L[ℝ] Qr (𝓡 3) (psi x))
        (J : Qa ℝ (Fin 3) →L[ℝ] Qr (𝓡 3) (psi x)) := by
    ext v w
    rfl
  change aqW.eMc A = _
  rw [hdf, d7]
  exact aqW.tXy A hinj J
theorem tYj (g : RiemannianMetric 3 M)
    (e : M → Qa ℝ (Fin N)) (he : Qy (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p)) (p : M) :
    Qf ℝ ∞ (fun x => aTv g e ((extChartAt (𝓡 3) p).symm x))
      (extChartAt (𝓡 3) p).target := by
  let psi := (extChartAt (𝓡 3) p).symm
  have aad (x) (hx : x ∈ (extChartAt (𝓡 3) p).target) :
      Qp (𝓡 3) (𝓡 3) ∞ psi x :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 3) p).mem_nhds hx)
  intro x hx
  have hcomp : Qz ℝ ∞ (e ∘ psi) x :=
    contMDiffAt_iff_contDiffAt.mp (he.contMDiffAt.comp x (aad x hx))
  have hA : ContDiffAt ℝ ∞ (fderiv ℝ (e ∘ psi)) x := hcomp.fderiv_right (by simp)
  have hG := g.aii (aad x hx)
  have hAi : Function.Injective (fderiv ℝ (e ∘ psi) x) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp x (he.contMDiffAt.mdifferentiableAt (by simp))
      ((aad x hx).mdifferentiableAt (by simp))]
    exact (hinj _).comp (oop p hx).injective
  have apV := aqW.tXA hA hG hAi
  have aap : (fun y => aTv g e (psi y)) =ᶠ[𝓝 x]
      (fun y => aqW.jsO (fderiv ℝ (e ∘ psi) y)
        (g.c7 psi y)) := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 3) p).mem_nhds hx] with y hy
    exact tYi g e psi y
      (he.contMDiffAt.mdifferentiableAt (by simp)) ((aad y hy).mdifferentiableAt (by simp))
      (hinj _) (oop p hy)
  exact (apV.congr_of_eventuallyEq aap).contDiffWithinAt
theorem jsP (g : RiemannianMetric 3 M)
    (e : M → Qa ℝ (Fin N)) (he : Qy (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p)) :
    Qy (𝓡 3) 𝓘(ℝ, Qa ℝ (Fin N) →L[ℝ]
      Qa ℝ (Fin N) →L[ℝ] ℝ) ∞ (aTv g e) := by
  intro p
  have hx : extChartAt (𝓡 3) p p ∈ (extChartAt (𝓡 3) p).target :=
    (extChartAt (𝓡 3) p).map_source (mem_extChartAt_source p)
  have hc := (tYj g e he hinj p).contDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 3) p).mem_nhds hx)
  have aap : aTv g e =ᶠ[𝓝 p]
      (fun q => aTv g e ((extChartAt (𝓡 3) p).symm (extChartAt (𝓡 3) p q))) := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓡 3) p).mem_nhds
      (mem_extChartAt_source (I := 𝓡 3) p)] with q hq
    rw [(extChartAt (𝓡 3) p).left_inv hq]
  exact (hc.contMDiffAt.comp p contMDiffAt_extChartAt).congr_of_eventuallyEq aap
end PoincareMT
end
section
open Set
open scoped ContDiff RealInnerProductSpace
namespace PoincareMT.u9
variable {E Z : Type*} [Qd E] [InnerProductSpace ℝ E]
  [Qq E] [Qh Z]
theorem tKZ
    {r : ℝ → E} (hr : Qc ℝ ∞ r) {m M B rho eps : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hB : 0 ≤ B) (jD : 0 < rho) (oQ : 0 < eps)
    (jG : ∀ s, m ≤ ‖deriv r s‖) (j4 : ∀ s, ‖deriv r s‖ ≤ M)
    (kJ : ∀ s, ‖deriv (deriv r) s‖ ≤ B)
    (cQ : 2 * B * (eps + M * rho) ≤ m ^ 2)
    (aby : 4 * eps * M ≤ m ^ 2 * rho)
    {eta : ℝ} (jh : 0 ≤ eta) (adx : 2 * M * (eta + B * rho) ≤ m ^ 2)
    {P : ℝ} (hP : 0 < P) (b5d : Function.Periodic r P)
    {q : Z → ℝ → E} (hq : Qe (fun p : Z × ℝ => q p.1 p.2))
    (hq₁ : Qe (fun p : Z × ℝ => deriv (q p.1) p.2))
    (h0E : ∀ z, Qc ℝ 2 (q z))
    (b9K : ∀ z, Function.Periodic (q z) P)
    (lZ : ∀ z x, ‖q z x - r x‖ < eps)
    (fO : ∀ z x, ‖deriv (q z) x - deriv r x‖ ≤ eta) :
    ∃ phi : Z → (ℝ ≃o ℝ),
      (∀ z,
        (∀ x, phi z x = bFd r rho eps (x, q z x)) ∧
        Qc ℝ 2 (phi z : ℝ → ℝ) ∧ Qc ℝ 2 ((phi z).symm : ℝ → ℝ) ∧
        (∀ x, |phi z x - x| < rho) ∧ (∀ x, 0 < deriv (phi z) x) ∧
        (∀ y, Qn (phi z).symm ((deriv (phi z) ((phi z).symm y))⁻¹) y ∧
          0 < deriv (phi z).symm y) ∧
        (∀ x, phi z (x + P) = phi z x + P) ∧
        (∀ y, (phi z).symm (y + P) = (phi z).symm y + P) ∧
        let U : ℝ → E := fun y => q z ((phi z).symm y) - r y
        Qc ℝ 2 U ∧ Function.Periodic U P ∧
        (∀ y, ⟪U y, deriv r y⟫ = 0) ∧ ∀ x, q z x = r (phi z x) + U (phi z x)) ∧
      Qe (fun p : Z × ℝ => phi p.1 p.2) ∧
      Qe (fun p : Z × ℝ => (phi p.1).symm p.2) ∧
      Qe (fun p : Z × ℝ => deriv (phi p.1) p.2) ∧
      Qe (fun p : Z × ℝ => deriv (phi p.1).symm p.2) ∧
      Qe (fun p : Z × ℝ => q p.1 ((phi p.1).symm p.2) - r p.2) ∧
      Qe (fun p : Z × ℝ =>
        deriv (fun y => q p.1 ((phi p.1).symm y) - r y) p.2) := by
  classical
  have ag1 (z : Z) := tKS hr hm hM hB jD oQ
    jG j4 kJ cQ aby (h0E z) jh adx
      (lZ z) (fO z) hP b5d (b9K z)
  choose phi z4 using ag1
  have aeG (z : Z) (x : ℝ) :
      phi z x = bFd r rho eps (x, q z x) := (z4 z).1 x
  have hpos (z : Z) (x : ℝ) : 0 < deriv (phi z) x := (z4 z).2.2.2.2.1 x
  have hinv (z : Z) (y : ℝ) :
      Qn (phi z).symm ((deriv (phi z) ((phi z).symm y))⁻¹) y ∧
        0 < deriv (phi z).symm y := (z4 z).2.2.2.2.2.1 y
  have hr₁ : Qc ℝ ∞ (deriv r) := (contDiff_infty_iff_deriv.mp hr).2
  have hr₂ : Qc ℝ ∞ (deriv (deriv r)) := (contDiff_infty_iff_deriv.mp hr₁).2
  have aaV : Qe (fun p : Z × ℝ => phi p.1 p.2) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hpi := (gr3 hr hm hM hB jD oQ
      jG j4 kJ cQ aby (p.2, q p.1 p.2) (lZ p.1 p.2)).1
    have hpair : Qe (fun p : Z × ℝ => (p.2, q p.1 p.2)) :=
      continuous_snd.prodMk hq
    simpa only [aeG, Function.comp_def] using hpi.continuousAt.comp
      (f := fun p : Z × ℝ => (p.2, q p.1 p.2)) hpair.continuousAt
  have aMq : Qe (fun p : Z × ℝ => (phi p.1).symm p.2) :=
    oiW phi
      (fun x => aaV.comp (continuous_id.prodMk continuous_const))
  let D : Z × ℝ → ℝ := fun p => ‖deriv r (phi p.1 p.2)‖ ^ 2 -
    ⟪q p.1 p.2 - r (phi p.1 p.2), deriv (deriv r) (phi p.1 p.2)⟫
  have hD : Qe D :=
    ((hr₁.continuous.comp aaV).norm.pow 2).sub
      ((hq.sub (hr.continuous.comp aaV)).inner (hr₂.continuous.comp aaV))
  have aNG (p : Z × ℝ) : 0 < D p := by
    have hw : |phi p.1 p.2 - p.2| < rho := (z4 p.1).2.2.2.1 p.2
    have ko : phi p.1 p.2 ∈ Icc (p.2 - rho) (p.2 + rho) :=
      ⟨by linarith [(abs_lt.mp hw).1], by linarith [(abs_lt.mp hw).2]⟩
    exact lt_of_lt_of_le (by positivity)
      (h0w hr hm hM hB jD oQ jG j4
        kJ cQ (lZ p.1 p.2) ko)
  have hderiv (z : Z) (x : ℝ) : deriv (phi z) x =
      ⟪deriv (q z) x, deriv r (phi z x)⟫ / D (z, x) := by
    have hd := (oiH hr hm hM hB jD oQ
      jG j4 kJ cQ aby (h0E z) jh adx
        (lZ z) (fO z) x).1
    have heq : (phi z : ℝ → ℝ) = fun y => bFd r rho eps (y, q z y) :=
      funext (aeG z)
    simpa only [D, heq] using hd.deriv
  have oiX : Qe (fun p : Z × ℝ => deriv (phi p.1) p.2) := by
    have hquot := (hq₁.inner (hr₁.continuous.comp aaV)).div hD (fun p => (aNG p).ne')
    exact hquot.congr (fun p => (hderiv p.1 p.2).symm)
  have oiY : Qe (fun p : Z × ℝ => deriv (phi p.1).symm p.2) := by
    have bOQ : Qe (fun p : Z × ℝ =>
        (deriv (phi p.1) ((phi p.1).symm p.2))⁻¹) :=
      (oiX.comp (continuous_fst.prodMk aMq)).inv₀
        (fun p => (hpos p.1 ((phi p.1).symm p.2)).ne')
    exact bOQ.congr (fun p => (hinv p.1 p.2).1.deriv.symm)
  have hU : Qe (fun p : Z × ℝ => q p.1 ((phi p.1).symm p.2) - r p.2) :=
    (hq.comp (continuous_fst.prodMk aMq)).sub (hr.continuous.comp continuous_snd)
  have hU₁ : Qe (fun p : Z × ℝ =>
      deriv (fun y => q p.1 ((phi p.1).symm y) - r y) p.2) := by
    have oA (z : Z) (y : ℝ) :
        deriv (fun x => q z ((phi z).symm x) - r x) y =
          deriv (phi z).symm y • deriv (q z) ((phi z).symm y) - deriv r y := by
      have hi := ((z4 z).2.2.1.differentiable (by norm_num) y).hasDerivAt
      have hq' := ((h0E z).differentiable (by norm_num) ((phi z).symm y)).hasDerivAt
      exact ((hq'.scomp (𝕜 := ℝ) y hi).sub (hr.differentiable (by simp) y).hasDerivAt).deriv
    exact ((oiY.smul (hq₁.comp (continuous_fst.prodMk aMq))).sub
      (hr₁.continuous.comp continuous_snd)).congr (fun p => (oA p.1 p.2).symm)
  exact ⟨phi, z4, aaV, aMq, oiX, oiY, hU, hU₁⟩
end PoincareMT.u9
end
section
open AddCircle MeasureTheory
open scoped ENNReal
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)]
theorem oja (w u : lp (fun _ : ℤ => ℂ) 2) (n : ℤ) :
    fourierCoeff (b9U (L := L) w u) n = w n * u n := by
  classical
  let A : C(Qm L, ℂ) →L[ℂ] ℂ :=
    (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n).comp
      (fourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousMap.toLp 2 haarAddCircle ℂ))
  have hA (f : C(Qm L, ℂ)) : A f = fourierCoeff f n := by
    change fourierBasis.repr (ContinuousMap.toLp 2 haarAddCircle ℂ f) n = _
    rw [fourierBasis_repr,
      fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp (p := 2) haarAddCircle (𝕜 := ℂ) f)]
  have d5y (m : ℤ) : A ((w m * u m) • fourier m) =
      if m = n then w n * u n else 0 := by
    rw [map_smul, hA, fourierCoeff_fourier]
    by_cases hm : m = n
    · subst m
      simp
    · simp [hm, Ne.symm hm]
  have hs := A.hasSum (dlU (L := L) w u)
  simp_rw [d5y, hA] at hs
  exact hs.unique (hasSum_ite_eq n (w n * u n))
theorem c9e :
    Function.Injective (aAw (L := L) 0 0 (by omega)) := by
  intro u v huv
  apply lp.ext
  funext n
  have h := congrArg (fun f : C(Qm L, ℂ) => fourierCoeff f n) huv
  change fourierCoeff (b9U _ u) n = fourierCoeff (b9U _ v) n at h
  rw [oja, oja] at h
  have hw : aXX L 0 0 n ≠ 0 := by
    have hr : (Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by positivity :
        0 < 1 + (2 * Real.pi * (n : ℝ) / L) ^ 2))
    simpa only [aXX, pow_zero, zero_add, pow_one] using one_div_ne_zero hr
  exact mul_left_cancel₀ hw h
theorem tMf (u : lp (fun _ : ℤ => ℂ) 2) (g : C(Qm L, ℂ))
    (hu : ∀ x : ℝ, Qn
      (fun y : ℝ => aAw (L := L) 0 0 (by omega) u (y : AddCircle L))
      (g (x : Qm L)) x) :
    ‖u‖ ^ 2 = (∫ x : AddCircle L, ‖aAw (L := L) 0 0 (by omega) u x‖ ^ 2
      ∂haarAddCircle) + ∫ x : Qm L, ‖g x‖ ^ 2 ∂haarAddCircle := by
  have heq : bxS (aAw (L := L) 0 0 (by omega) u) g hu = u :=
    c9e                                 (dO2 _ g hu)
  have h := gsc (aAw (L := L) 0 0 (by omega) u) g hu
  rw [heq] at h
  exact h
end PoincareMT.u9
end
section
open AddCircle MeasureTheory
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)]
noncomputable def grR :
    lp (fun _ : ℤ => ℂ) 2 →L[ℂ] Lp ℂ 2 (@haarAddCircle L _) :=
  fourierBasis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (czt (L := L) 1 (by omega))
noncomputable def k0y :
    (Lp ℂ 2 (@haarAddCircle L _) × Lp ℂ 2 (@haarAddCircle L _)) →L[ℂ]
      lp (fun _ : ℤ => ℂ) 2 :=
  ((czt (L := L) 0 (by omega)).comp
    fourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap).comp
      (ContinuousLinearMap.fst ℂ _ _) -
  ((czt (L := L) 1 (by omega)).comp
    fourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap).comp
      (ContinuousLinearMap.snd ℂ _ _)
theorem k0t :
    (∀ f g : Lp ℂ 2 (@haarAddCircle L _),
      ‖k0y (L := L) (f, g)‖ ≤ ‖f‖ + ‖g‖) ∧
    ∀ (f g : C(Qm L, ℂ))
      (hf : ∀ x : ℝ, Qn (fun y : ℝ => f (y : Qm L)) (g (x : Qm L)) x),
      grR (bxS f g hf) =
        ContinuousMap.toLp 2 haarAddCircle ℂ g ∧
      k0y
        (ContinuousMap.toLp 2 haarAddCircle ℂ f, ContinuousMap.toLp 2 haarAddCircle ℂ g) =
        bxS f g hf := by
  constructor
  · intro f g
    change ‖czt (L := L) 0 (by omega) (fourierBasis.repr f) -
      czt (L := L) 1 (by omega) (fourierBasis.repr g)‖ ≤ _
    apply (norm_sub_le _ _).trans
    have hf := (jp9 (L := L) 0 (by omega) (fourierBasis.repr f)).1
    have hg := (jp9 (L := L) 1 (by omega) (fourierBasis.repr g)).1
    simpa only [LinearIsometryEquiv.norm_map] using add_le_add hf hg
  · intro f g hf
    have hr (n : ℤ) :
        (Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    constructor
    · apply fourierBasis.repr.injective
      change fourierBasis.repr (fourierBasis.repr.symm
        (czt (L := L) 1 (by omega) (bxS f g hf))) = _
      rw [LinearIsometryEquiv.apply_symm_apply]
      apply lp.ext
      funext n
      change aXX L 0 1 n *
        ((Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) : ℂ) * fourierCoeff f n) = _
      rw [fourierBasis_repr, fourierCoeff_toLp, hY6 f g hf]
      simp only [aXX, pow_one, zero_add]
      rw [← mul_assoc, div_mul_cancel₀ _ (hr n)]
    · apply lp.ext
      funext n
      change aXX L 0 0 n *
          fourierBasis.repr (ContinuousMap.toLp 2 haarAddCircle ℂ f) n -
        aXX L 0 1 n *
          fourierBasis.repr (ContinuousMap.toLp 2 haarAddCircle ℂ g) n =
        (Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) : ℂ) * fourierCoeff f n
      rw [fourierBasis_repr, fourierBasis_repr, fourierCoeff_toLp, fourierCoeff_toLp,
        hY6 f g hf]
      let omega : ℝ := 2 * Real.pi * (n : ℝ) / L
      let rho : ℝ := Real.sqrt (1 + omega ^ 2)
      have hs : (rho : ℂ) ^ 2 = 1 + (omega : ℂ) ^ 2 := by
        exact_mod_cast (Real.sq_sqrt (by positivity : 0 ≤ 1 + omega ^ 2))
      have hc : (rho : ℂ) ≠ 0 := hr n
      have xg : 1 / (rho : ℂ) -
          (Complex.I * (omega : ℂ) / (rho : ℂ)) * (Complex.I * (omega : ℂ)) = rho := by
        rw [div_mul_eq_mul_div, ← sub_div, div_eq_iff hc]
        calc
          1 - Complex.I * (omega : ℂ) * (Complex.I * (omega : ℂ)) =
              1 + (omega : ℂ) ^ 2 := by
            rw [← pow_two, mul_pow, Complex.I_sq]
            ring
          _ = (rho : ℂ) * rho := by simpa only [pow_two] using hs.symm
      simp only [aXX, pow_zero, pow_one, zero_add]
      change (1 / (rho : ℂ)) * fourierCoeff f n -
        (Complex.I * (omega : ℂ) / (rho : ℂ)) *
          (Complex.I * (omega : ℂ) * fourierCoeff f n) = (rho : ℂ) * fourierCoeff f n
      rw [← mul_assoc, ← sub_mul, xg]
end PoincareMT.u9
end
section
open AddCircle MeasureTheory
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)]
theorem tMm (f f1 g g1 : C(Qm L, ℂ))
    (hf : ∀ x : ℝ, Qn (fun y : ℝ => f (y : Qm L)) (f1 (x : Qm L)) x)
    (hg : ∀ x : ℝ, Qn (fun y : ℝ => g (y : Qm L)) (g1 (x : Qm L)) x) :
    ∃ hfg : ∀ x : ℝ, Qn (fun y : ℝ => (f * g) (y : Qm L))
      ((f1 * g + f * g1) (x : Qm L)) x,
      ‖bxS (f * g) (f1 * g + f * g1) hfg‖ ≤
        2 * (‖f‖ * ‖bxS g g1 hg‖ +
          ‖g‖ * ‖bxS f f1 hf‖) := by
  have hfg : ∀ x : ℝ, Qn (fun y : ℝ => (f * g) (y : Qm L))
      ((f1 * g + f * g1) (x : Qm L)) x := by
    intro x
    simpa only [ContinuousMap.mul_apply, ContinuousMap.add_apply] using (hf x).fun_mul (hg x)
  refine ⟨hfg, ?_⟩
  have hi (h : C(Qm L, ℂ)) : Integrable (fun x => ‖h x‖ ^ 2) haarAddCircle :=
    (h.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hn (h : C(Qm L, ℂ)) : 0 ≤ ∫ x : Qm L, ‖h x‖ ^ 2 ∂haarAddCircle :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hmul (a b : C(Qm L, ℂ)) :
      (∫ x : Qm L, ‖(a * b) x‖ ^ 2 ∂haarAddCircle) ≤
        ‖a‖ ^ 2 * ∫ x : Qm L, ‖b x‖ ^ 2 ∂haarAddCircle := by
    rw [← integral_const_mul]
    apply integral_mono (hi (a * b)) ((hi b).const_mul _)
    intro x
    simp only [ContinuousMap.mul_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (a.norm_coe_le_norm x) 2) (sq_nonneg _)
  have hadd (a b : C(Qm L, ℂ)) :
      (∫ x : Qm L, ‖(a + b) x‖ ^ 2 ∂haarAddCircle) ≤
        2 * (∫ x : Qm L, ‖a x‖ ^ 2 ∂haarAddCircle) +
          2 * ∫ x : Qm L, ‖b x‖ ^ 2 ∂haarAddCircle := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi a).const_mul 2) ((hi b).const_mul 2)]
    apply integral_mono (hi (a + b)) (((hi a).const_mul 2).add ((hi b).const_mul 2))
    intro x
    have htri : ‖a x + b x‖ ^ 2 ≤ (‖a x‖ + ‖b x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    change ‖a x + b x‖ ^ 2 ≤ 2 * ‖a x‖ ^ 2 + 2 * ‖b x‖ ^ 2
    nlinarith [sq_nonneg (‖a x‖ - ‖b x‖)]
  have h0 := hmul f g
  have h1 := hmul g f1
  rw [mul_comm g f1] at h1
  have h2 := hmul f g1
  have h3 := hadd (f1 * g) (f * g1)
  have he := gsc (f * g) (f1 * g + f * g1) hfg
  have hef := gsc f f1 hf
  have heg := gsc g g1 hg
  have hs : ‖bxS (f * g) (f1 * g + f * g1) hfg‖ ^ 2 ≤
      2 * (‖f‖ * ‖bxS g g1 hg‖) ^ 2 +
        2 * (‖g‖ * ‖bxS f f1 hf‖) ^ 2 := by
    rw [he, mul_pow, mul_pow, hef, heg]
    nlinarith [mul_nonneg (sq_nonneg ‖f‖) (hn g),
      mul_nonneg (sq_nonneg ‖g‖) (hn f)]
  have ha : 0 ≤ ‖f‖ * ‖bxS g g1 hg‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hb : 0 ≤ ‖g‖ * ‖bxS f f1 hf‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [mul_nonneg ha hb, norm_nonneg (bxS (f * g) (f1 * g + f * g1) hfg)]
end PoincareMT.u9
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff Topology
namespace Poincare.Geometry.Manifold.aEk
variable {m k : ℕ} {E : Type*} [Qd E] [Qk ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = m + k)]
  {M : Type*} [Qh M] [Qs E M] [Qu 𝓘(ℝ, E) ∞ M]
  {f : M → Fin k → ℝ}
  (hf : Qy 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) ∞ f) (c : Fin k → ℝ)
  (hreg : ∀ x : M, f x = c → Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) f x))
theorem g6f :
    let := d2s (m := m) hf c hreg
    Qy (𝓡 m) 𝓘(ℝ, E) ∞ ((↑) : (f ⁻¹' {c} : Set M) → M) := by
  let := d2s (m := m) hf c hreg
  change Qy (𝓡 m) 𝓘(ℝ, E) ∞ ((↑) : (f ⁻¹' {c} : Set M) → M)
  intro z
  let e := c65 (m := m) hf z (hreg z z.2)
  let y := extChartAt (𝓡 m) z z
  have hy : y ∈ (djx (m := m) hf c hreg z).target :=
    (djx (m := m) hf c hreg z).map_source (nMm hf c hreg z)
  have hp : Qp (𝓡 m)
      𝓘(ℝ, (Fin k → ℝ) × Qa ℝ (Fin m)) ∞ (fun v => (c, v)) y :=
    (contDiff_const.prodMk contDiff_id).contDiffAt.contMDiffAt
  have hi := (nMn hf z (hreg z z.2)).contMDiffAt
    (e.open_target.mem_nhds hy)
  have hev : ((↑) : (f ⁻¹' {c} : Set M) → M) ∘ (extChartAt (𝓡 m) z).symm
      =ᶠ[𝓝 y] fun v => e.symm (c, v) := by
    filter_upwards [(djx (m := m) hf c hreg z).open_target.mem_nhds hy] with v hv
    exact jeg hf c hreg z hv
  rw [contMDiffAt_iff_source]
  exact ((hi.comp y hp).congr_of_eventuallyEq hev).contMDiffWithinAt
theorem nMo (z : (f ⁻¹' {c} : Set M)) :
    let := d2s (m := m) hf c hreg
    Injective (mfderiv (𝓡 m) 𝓘(ℝ, E) ((↑) : (f ⁻¹' {c} : Set M) → M) z) := by
  let := d2s (m := m) hf c hreg
  let : Qu (𝓡 m) ∞ (f ⁻¹' {c} : Set M) := nMp (m := m) hf c hreg
  change Injective (mfderiv (𝓡 m) 𝓘(ℝ, E) ((↑) : (f ⁻¹' {c} : Set M) → M) z)
  let e := c65 (m := m) hf z (hreg z z.2)
  have he := (kGe hf z (hreg z z.2)).contMDiffAt
    (e.open_source.mem_nhds (kGf hf z (hreg z z.2)))
  have hp : Qp 𝓘(ℝ, E) (𝓡 m) ∞ (fun x => (e x).2) (z : M) :=
    contDiff_snd.contDiffAt.contMDiffAt.comp (z : M) he
  have hv := (g6f (m := m) hf c hreg z).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp z (hp.mdifferentiableAt (by simp)) hv
  have heq : (fun x => (e x).2) ∘ ((↑) : (f ⁻¹' {c} : Set M) → M) =
      extChartAt (𝓡 m) z := rfl
  rw [heq, mfderiv_extChartAt_self] at hcomp
  intro u v huv
  have h := congrArg (mfderiv 𝓘(ℝ, E) (𝓡 m) (fun x => (e x).2) (z : M)) huv
  change (mfderiv 𝓘(ℝ, E) (𝓡 m) (fun x => (e x).2) (z : M) ∘L
      mfderiv (𝓡 m) 𝓘(ℝ, E) ((↑) : (f ⁻¹' {c} : Set M) → M) z) u =
    (mfderiv 𝓘(ℝ, E) (𝓡 m) (fun x => (e x).2) (z : M) ∘L
      mfderiv (𝓡 m) 𝓘(ℝ, E) ((↑) : (f ⁻¹' {c} : Set M) → M) z) v at h
  rwa [← hcomp] at h
theorem sqk (z : (f ⁻¹' {c} : Set M)) :
    let := d2s (m := m) hf c hreg
    (mfderiv (𝓡 m) 𝓘(ℝ, E) ((↑) : (f ⁻¹' {c} : Set M) → M) z :
      Qa ℝ (Fin m) →L[ℝ] E).range =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) f (z : M) : E →L[ℝ] (Fin k → ℝ)).ker := by
  let := d2s (m := m) hf c hreg
  let A : Qa ℝ (Fin m) →L[ℝ] E :=
    mfderiv (𝓡 m) 𝓘(ℝ, E) ((↑) : (f ⁻¹' {c} : Set M) → M) z
  let L : E →L[ℝ] (Fin k → ℝ) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) f (z : M)
  change A.range = L.ker
  have hA : Injective A := nMo hf c hreg z
  have hchain := mfderiv_comp z ((hf (z : M)).mdifferentiableAt (by simp))
    ((g6f (m := m) hf c hreg z).mdifferentiableAt (by simp))
  have hc : f ∘ ((↑) : (f ⁻¹' {c} : Set M) → M) = fun _ => c := funext fun y => y.2
  rw [hc, mfderiv_const] at hchain
  have hLA : L.comp A = 0 := hchain.symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro v ⟨u, rfl⟩
    change L (A u) = 0
    exact DFunLike.congr_fun hLA u
  · have hdim := (L : E →ₗ[ℝ] (Fin k → ℝ)).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (hreg z z.2), finrank_top, Module.finrank_pi,
      Fintype.card_fin, Fact.out (p := Module.finrank ℝ E = m + k)] at hdim
    rw [LinearMap.finrank_range_of_inj hA, finrank_euclideanSpace_fin]
    omega
end Poincare.Geometry.Manifold.aEk
end
end
section
set_option autoImplicit true
open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
namespace Poincare.Geometry.Manifold.ahV
variable {E : Type*} [Qd E] [Qk ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [Qh H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [Qh M]
  [Qs H M] [Qu I ∞ M] [I.Boundaryless]
  {E' : Type*} [Qd E'] [Qk ℝ E']
  {H' : Type*} [Qh H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [Qh N] [Qs H' N]
  {f : M → ℝ} (hf : Qy I 𝓘(ℝ, ℝ) ∞ f)
  (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)] (c : ℝ)
  (hreg : ∀ x : M, f x = c → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0)
theorem snD (F : N → (f ⁻¹' {c} : Set M)) (x : N) :
    letI := cj0 hf n c hreg
    Qp J (𝓡 n) ∞ F x ↔
      Qp J I ∞ (fun y => (F y : M)) x := by
  letI := cj0 hf n c hreg
  constructor
  · intro hF
    exact (kFe hf n c hreg (F x)).comp x hF
  · intro hF
    rw [contMDiffAt_iff_target]
    refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hF.continuousAt, ?_⟩
    let y : M := (F x : M)
    let hdf : mfderiv I 𝓘(ℝ, ℝ) f y ≠ 0 := hreg y (F x).2
    have lC : Qp J 𝓘(ℝ, E) ∞
        (fun z => extChartAt I y (F z : M)) x :=
      contMDiffAt_extChartAt.comp x hF
    have hG : Qz ℝ ∞ (aAs hf y hdf) (extChartAt I y y) :=
      (kFf hf y hdf).contDiffAt
        ((aAs hf y hdf).open_source.mem_nhds
          (g5O hf y hdf))
    have hcomp := hG.contMDiffAt.comp x lC
    have hsub : Qp J 𝓘(ℝ, E) ∞
        (fun z => aAs hf y hdf (extChartAt I y (F z : M)) -
          extChartAt I y y) x :=
      (contDiff_id.sub (contDiff_const (c := extChartAt I y y))).contDiffAt.contMDiffAt.comp x hcomp
    have r8 := (c60 (I := I) n hdf).contDiff.contDiffAt.contMDiffAt.comp x hsub
    convert! r8 using 1
theorem cxU (U : Opens M)
    (c61 : ∀ x ∈ U, mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0)
    (F : N → akZ f U c) (x : N) :
    letI := ahu hf U c61 n c
    Qp J (𝓡 n) ∞ F x ↔
      Qp J I ∞ (aai f U c ∘ F) x := by
  letI := ahu hf U c61 n c
  have h := snD (J := J)
    (hf.comp contMDiff_subtype_val) n c
    (fun y _ => fCa hf U c61 y) F x
  exact h.trans (ContMDiffAt.subtypeVal_comp_iff U
    (fun y => (F y : U)) x).symm
end Poincare.Geometry.Manifold.ahV
end
section
set_option autoImplicit true
open MeasureTheory Set Function
open scoped ContDiff Manifold Topology
namespace Poincare.Manifold
open Poincare.Analysis
theorem sqB
    {E : Type*} [Qd E] [Qk ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [Qh M]
    [Qs E M] [Qu 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {f : M → ℝ} (hf : Qy 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) :
    volume (f '' {x | ¬ Function.Surjective
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x)}) = 0 := by
  apply sqA ?_ hf
  intro V g hV hg
  apply measure_mono_null _ (sqC hV hg)
  rintro y ⟨x, ⟨hx, aqb⟩, rfl⟩
  refine ⟨x, ⟨hx, ?_⟩, rfl⟩
  by_contra hn
  apply aqb
  apply LinearMap.surjective (f := (fderiv ℝ g x).toLinearMap)
  intro hz
  apply hn
  ext v
  exact congrArg (fun L => L v) hz
theorem sps
    {E : Type*} [Qd E] [Qk ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [Qh M]
    [Qs E M] [Qu 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {f : M → ℝ} (hf : Qy 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    {I : Set ℝ} (hI : IsOpen I) (hIn : I.Nonempty) :
    ∃ c ∈ I, ∀ x, f x = c → Function.Surjective
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x) := by
  exact sqw hf
    (sqB hf) hI hIn
end Poincare.Manifold
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff
namespace PoincareMT.bcx
local notation "I₃" => 𝓘(ℝ, bjC)
private theorem yH7
    {M : Type*} [Qh M] [Qs bjC M]
    [Qu I₃ 1 M] {O : Set M} (hO : IsOpen O) {p : M} (hp : p ∈ O) :
    ∃ (e : OpenPartialHomeomorph M bjC) (r : ℝ),
      0 < r ∧ e.source ⊆ O ∧ p ∈ e.source ∧ e p = 0 ∧
      closedBall (0 : bjC) r ⊆ e.target ∧
      MDifferentiableOn I₃ I₃ e e.source ∧ MDifferentiableOn I₃ I₃ e.symm e.target := by
  let c := chartAt bjC p
  let q := c p
  let e := (c.restrOpen O hO).transHomeomorph (Homeomorph.addRight (-q))
  have heO : e.source ⊆ O := fun _ hx => hx.2
  have hpe : p ∈ e.source := ⟨mem_chart_source bjC p, hp⟩
  have as4 : e p = 0 := by change c p + -q = 0; exact add_neg_cancel q
  have hz : (0 : bjC) ∈ e.target := as4 ▸ e.map_source hpe
  obtain ⟨r, hr, aQe⟩ := Metric.isOpen_iff.mp e.open_target 0 hz
  refine ⟨e, r / 2, half_pos hr, heO, hpe, as4, ?_, ?_, ?_⟩
  · exact fun x hx => aQe ((closedBall_subset_ball (half_lt_self hr)) hx)
  · intro x hx
    have hc : Qo I₃ I₃ c x :=
      (contMDiffOn_chart (I := I₃) (n := 1) (x := p)).mdifferentiableOn one_ne_zero
        x hx.1 |>.mdifferentiableAt (c.open_source.mem_nhds hx.1)
    exact (hc.add mdifferentiableAt_const).mdifferentiableWithinAt
  · intro x hx
    have hxt : x - -q ∈ c.target := hx.1
    have hc : Qo I₃ I₃ c.symm (x - -q) :=
      (contMDiffOn_chart_symm (I := I₃) (n := 1) (x := p)).mdifferentiableOn one_ne_zero
        _ hxt |>.mdifferentiableAt (c.open_target.mem_nhds hxt)
    exact (hc.comp x (mdifferentiableAt_id.sub mdifferentiableAt_const)).mdifferentiableWithinAt
theorem yH8
    {M : Type*} [MetricSpace M] [Qs bjC M]
    [Qu I₃ 1 M] {K O : Set M}
    (hK : Qj K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ d : ℝ, 0 < d ∧
      ∀ (f : M → ℝ), MDifferentiableOn I₃ 𝓘(ℝ, ℝ) f O →
        (∀ x ∈ O, mfderiv I₃ 𝓘(ℝ, ℝ) f x ≠ 0) →
      ∀ (Y : Type*) [Qh Y] [CompactSpace Y] [ConnectedSpace Y],
      ∀ (U : Set M), IsOpen U → ∀ (s : ℝ) (hs : 0 < s),
      ∀ c : (Y × Ioo (-s) s) ≃ₜ U,
        (∀ y : Y, (c (y, ⟨0, neg_lt_zero.mpr hs, hs⟩) : M) ∈ K) →
      ∀ a : ℝ, (∀ y : Y, f (c (y, ⟨0, neg_lt_zero.mpr hs, hs⟩)) = a) →
        ∃ y z : Y, d ≤ dist (c (y, ⟨0, neg_lt_zero.mpr hs, hs⟩) : M)
          (c (z, ⟨0, neg_lt_zero.mpr hs, hs⟩) : M) := by
  classical
  have abp (p : K) := yH7 hO (hKO p.property)
  choose e r hr heO hpe as4 hball he hei using abp
  let V : K → Set M := fun p => (e p).source ∩ (e p) ⁻¹' ball 0 (r p)
  have hV (p : K) : IsOpen (V p) :=
    (e p).continuousOn.isOpen_inter_preimage (e p).open_source isOpen_ball
  have hcover : K ⊆ ⋃ p : K, V p := by
    intro x hx
    apply mem_iUnion.mpr
    refine ⟨⟨x, hx⟩, hpe ⟨x, hx⟩, ?_⟩
    change (e ⟨x, hx⟩) x ∈ ball 0 (r ⟨x, hx⟩)
    rw [as4]
    exact mem_ball_self (hr _)
  obtain ⟨d, hd, yH9⟩ := lebesgue_number_lemma_of_metric hK hV hcover
  refine ⟨d, hd, ?_⟩
  intro f hf hreg Y _ _ _ U hU s hs c hcenter a oW
  by_contra! cQ
  let y₀ : Y := Classical.choice inferInstance
  let x₀ : M := c (y₀, ⟨0, neg_lt_zero.mpr hs, hs⟩)
  obtain ⟨p, hp⟩ := yH9 x₀ (hcenter y₀)
  have hloc (y : Y) : (c (y, ⟨0, neg_lt_zero.mpr hs, hs⟩) : M) ∈ V p := by
    apply hp
    exact cQ y y₀
  obtain ⟨x, hx, _, aqb⟩ :=
    yIa
      (e p) hU hs (hr p) c (fun y => (hloc y).1) (fun y => (hloc y).2)
      (hball p) (hf.mono (heO p)) (he p) (hei p) oW
  exact hreg x (heO p hx) aqb
end PoincareMT.bcx
end
end
section
open Set
namespace PoincareMT.bfX
private theorem p3f {a b : ℝ} (hab : a ≤ b)
    {f c d : ℝ → ℝ} (hf : Ql f (Icc a b))
    (hc : Ql c (Icc a b))
    (hd : ∀ t ∈ Ioo a b, Qn f (d t) t)
    (hineq : ∀ t ∈ Ioo a b, f t < 0 → c t * f t ≤ d t)
    (oC : 0 ≤ f a) : ∀ t ∈ Icc a b, 0 ≤ f t := by
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc
  let C := c u + 1
  let g : ℝ → ℝ := fun t => Real.exp (-C * t) * f t
  have hgc : Ql g (Icc a b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hf
  have hga : 0 ≤ g a := mul_nonneg (Real.exp_pos _).le oC
  have hg := Poincare.jZK hab hgc hga (by
    intro t ht hneg
    have hft : f t < 0 := by
      by_contra hn
      exact (not_lt_of_ge (mul_nonneg (Real.exp_pos _).le (le_of_not_gt hn))) hneg
    have hct : c t - C < 0 := by
      have : c t ≤ c u := hmax (Ioo_subset_Icc_self ht)
      dsimp [C]
      linarith
    have hpos : 0 < d t - C * f t := by
      have := mul_pos_of_neg_of_neg hct hft
      nlinarith [hineq t ht hft]
    refine ⟨Real.exp (-C * t) * (d t - C * f t), ?_,
      mul_pos (Real.exp_pos _) hpos⟩
    convert! ((((hasDerivAt_id t).const_mul (-C)).exp).mul (hd t ht)) using 1
    simp only [id_eq]
    ring)
  intro t ht
  exact (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).mp (hg t ht)
theorem yy3 {a b : ℝ} (hab : a ≤ b) {lam mu nu : ℝ → ℝ}
    (aq3 : Ql lam (Icc a b))
    (hmu : Ql mu (Icc a b))
    (hnu : Ql nu (Icc a b))
    (dVz : ∀ t ∈ Ioo a b,
      Qn lam (2 * (lam t ^ 2 + mu t * nu t)) t)
    (dVA : ∀ t ∈ Ioo a b,
      Qn mu (2 * (mu t ^ 2 + lam t * nu t)) t)
    (drl : ∀ t ∈ Ioo a b,
      Qn nu (2 * (nu t ^ 2 + lam t * mu t)) t)
    (horder : mu a ≤ lam a ∧ nu a ≤ mu a) (oC : 0 ≤ nu a) :
    ∀ t ∈ Icc a b, 0 ≤ nu t := by
  have hord := Poincare.aPh.jZL hab aq3 hmu hnu
    dVz dVA drl horder
  apply p3f hab hnu
    (continuousOn_const.mul aq3.abs) drl (c := fun t => 2 * |lam t|) ?_ oC
  intro t ht hneg
  have ho := hord t (Ioo_subset_Icc_self ht)
  have hp : |lam t| * nu t ≤ lam t * mu t := by
    by_cases dM3 : 0 ≤ lam t
    · rw [abs_of_nonneg dM3]
      exact mul_le_mul_of_nonneg_left ho.2 dM3
    · have dM3 := le_of_not_ge dM3
      have eQh : mu t ≤ 0 := ho.1.trans dM3
      exact (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) hneg.le).trans
        (mul_nonneg_of_nonpos_of_nonpos dM3 eQh)
  nlinarith [sq_nonneg (nu t)]
theorem yy4 {a b c : ℝ} (hab : a ≤ b) (hc : 1 ≤ c)
    {lam mu nu : ℝ → ℝ}
    (aq3 : Ql lam (Icc a b))
    (hmu : Ql mu (Icc a b))
    (hnu : Ql nu (Icc a b))
    (dVz : ∀ t ∈ Ioo a b,
      Qn lam (2 * (lam t ^ 2 + mu t * nu t)) t)
    (dVA : ∀ t ∈ Ioo a b,
      Qn mu (2 * (mu t ^ 2 + lam t * nu t)) t)
    (drl : ∀ t ∈ Ioo a b,
      Qn nu (2 * (nu t ^ 2 + lam t * mu t)) t)
    (horder : mu a ≤ lam a ∧ nu a ≤ mu a)
    (hnonneg : 0 ≤ nu a) (ab5 : lam a ≤ c * nu a) :
    ∀ t ∈ Icc a b,
      0 ≤ nu t ∧ nu t ≤ mu t ∧ mu t ≤ lam t ∧ lam t ≤ c * nu t := by
  have hord := Poincare.aPh.jZL hab aq3 hmu hnu
    dVz dVA drl horder
  have hpos := yy3 hab aq3 hmu hnu dVz dVA drl horder hnonneg
  have hratio := p3f hab
    ((continuousOn_const.mul hnu).sub aq3)
    (continuousOn_const.mul ((aq3.add (continuousOn_const.mul hnu)).sub
      (continuousOn_const.mul hmu)))
    (f := fun t => c * nu t - lam t)
    (c := fun t => 2 * (lam t + c * nu t - c * mu t))
    (d := fun t => c * (2 * (nu t ^ 2 + lam t * mu t)) -
      2 * (lam t ^ 2 + mu t * nu t))
    (fun t ht => ((drl t ht).const_mul c).sub (dVz t ht)) (by
      intro t ht _
      have hn := hpos t (Ioo_subset_Icc_self ht)
      have ho := (hord t (Ioo_subset_Icc_self ht)).2
      have xg : 0 ≤ (c + 1) * mu t - c * nu t := by
        nlinarith [mul_nonneg (show 0 ≤ c + 1 by linarith) (sub_nonneg.mpr ho)]
      have hp : 0 ≤ 2 * (c - 1) * nu t * ((c + 1) * mu t - c * nu t) := by
        positivity
      nlinarith)
    (sub_nonneg.mpr ab5)
  intro t ht
  exact ⟨hpos t ht, (hord t ht).2, (hord t ht).1, sub_nonneg.mp (hratio t ht)⟩
end PoincareMT.bfX
end
section
set_option autoImplicit true
namespace PoincareMT.adN
export Poincare.Analysis.Calculus
  (gp3 qko fTP gK8 qkp mnu)
end PoincareMT.adN
end
section
set_option autoImplicit true
namespace PoincareMT
alias oVS := g78
end PoincareMT
end
section
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH (cON)
end PoincareMT.M04
end
