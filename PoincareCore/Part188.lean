/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Order.Preorder.Finite
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import PoincareCore.Part182
import PoincareCore.Part183
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => MeasurableSpace
local notation:max "Qg" => ContMDiffOn
local notation:max "Qh" => ContDiffAt
local notation:max "Qi" => IsCompact
local notation:max "Qj" => ConnectedSpace
local notation:max "Qk" => BorelSpace
local notation:max "Ql" => NormedAddCommGroup
local notation:max "Qm" => ContinuousOn
local notation:max "Qn" => ContMDiff
local notation:max "Qo" => IsLocalDiffeomorph
local notation:max "Qp" => TendstoUniformlyOn
local notation:max "Qq" => Continuous
local notation:max "Qr" => NormedSpace
local notation:max "Qs" => MDifferentiableAt
local notation:max "Qt" => Diffeomorph
local notation:max "Qu" => PreconnectedSpace
local notation:max "Qv" => ProperSpace
local notation:max "Qw" => IsCoveringMap
local notation:max "Qx" => MetricSpace
local notation:max "Qy" => LocallyCompactSpace
local notation:max "Qz" => IsContinuousRiemannianBundle
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open CategoryTheory HomologicalComplex
universe u
namespace PoincareMT.Proofs.M59
open M02.Topology
variable {J : Type u} [PartialOrder J] [Fintype J]
  {E : Type u} [Qb E]
  (p : C(E, (aJm J).space)) (hp : Qw p)
include hp in
theorem aeQs (s : Finset J) :
    QuasiIso (SSet.chainComplexMap (cXN p s)
      akY.{u}) := by
  classical
  refine s.strongInductionOn ?_
  intro s ih
  by_cases hs : s = ∅
  · subst s
    exact aeQt p
  obtain ⟨v, hv, hmin⟩ := Finset.exists_minimal (Finset.nonempty_iff_ne_empty.mpr hs)
  have aFM : ∀ j ∈ s, j ≤ v → j = v := by
    intro j hj hjv
    exact le_antisymm hjv (hmin hj hjv)
  have hl : s.filter (v < ·) ⊂ s := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro h
    have hv' : v ∈ s.filter (v < ·) := h.symm ▸ hv
    exact (lt_irrefl v) (Finset.mem_filter.mp hv').2
  exact aePH p s v aFM
    (ih _ (Finset.erase_ssubset hv))
    (aePU p hp (s.filter (v ≤ ·)) v
      (Finset.mem_filter.mpr ⟨hv, le_rfl⟩)
      (fun _ hj => (Finset.mem_filter.mp hj).2))
    (ih _ hl)
theorem aeQu :
    eGD p (cVi J) (Finset.univ : Finset J) = ⊤ := by
  ext n z
  change (∀ i, z.val.1.obj i ∈ Finset.univ) ↔ True
  simp only [Finset.mem_univ, implies_true]
omit hp in
set_option backward.isDefEq.respectTransparency false in
theorem qRb (hp : Qw p) :
    QuasiIso (SSet.chainComplexMap
      (dH7 p (nerve J) (cVi J))
        akY.{u}) := by
  let D := eGD p (cVi J) (Finset.univ : Finset J)
  let W := emf p (Finset.univ : Finset J)
  have hW (x : E) : x ∈ W := by
    change p x ∈ bpO (Finset.univ : Finset J)
    rw [aeQr]
    exact Set.mem_univ _
  let e : W ≃ₜ E := {
    toFun := Subtype.val
    invFun := fun x => ⟨x, hW x⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := continuous_subtype_val
    continuous_invFun := continuous_id.subtype_mk hW }
  let : IsIso D.ι := by
    dsimp only [D]
    rw [aeQu p]
    change IsIso (SSet.Subcomplex.topIso _).hom
    infer_instance
  let := aeQs p hp (Finset.univ : Finset J)
  let := kEs e
  let T := (SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).obj akY
  have h : QuasiIso (T.map (D.ι ≫
      dH7 p (nerve J) (cVi J))) := by
    rw [← aeQv p (Finset.univ : Finset J),
      Functor.map_comp]
    infer_instance
  rw [Functor.map_comp] at h
  exact (quasiIso_iff_comp_left _ _).mp h
end PoincareMT.Proofs.M59
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Topology unitInterval
noncomputable section
namespace PoincareMT.Proofs.M59
open PoincareMT.Proofs.M02
variable {S X : Type*} [Qb S] [Qb X]
def jcJ {x y : X} (r : Path x y) :
    Path (ContinuousMap.const S x) (ContinuousMap.const S y) :=
  r.map ContinuousMap.continuous_const'
def nI1 [Qy S]
    {N : Type*} [Finite N] {x y : X} {r : Path x y}
    {a : GenLoop N C(S, X) (ContinuousMap.const S x)}
    {b : GenLoop N C(S, X) (ContinuousMap.const S y)}
    (H : GenLoop.aYv (jcJ r) a b) :
    GenLoop N C(S, C(I, X)) (ContinuousMap.const S r.toContinuousMap) :=
  ⟨⟨fun v => ⟨fun z => ⟨fun t => H.toHomotopy (t, v) z,
      (H.toHomotopy.continuous.comp (continuous_id.prodMk continuous_const)).eval
        continuous_const⟩, by
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun w : S × I => H.toHomotopy (w.2, v) w.1)
      exact (H.toHomotopy.continuous.comp (continuous_snd.prodMk continuous_const)).eval
        continuous_fst⟩, by
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun w : ((I^N) × S) × I => H.toHomotopy (w.2, w.1.1) w.1.2)
    exact (H.toHomotopy.continuous.comp
      (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).eval
        (continuous_snd.comp continuous_fst)⟩, by
    intro v hv
    ext z t
    exact congrArg (fun f : C(S, X) => f z) (H.bHs t ⟨v, hv⟩)⟩
theorem aeOF [Qy S]
    {N : Type*} [Finite N] {x y : X} {r : Path x y}
    {a : GenLoop N C(S, X) (ContinuousMap.const S x)}
    {b : GenLoop N C(S, X) (ContinuousMap.const S y)}
    (H : GenLoop.aYv (jcJ r) a b) :
    a2q (cFO S (cNO 0))
      (djf S (cNO 0) r.source) (nI1 H) = a := by
  ext v z
  exact congrArg (fun f : C(S, X) => f z) (H.toHomotopy.apply_zero v)
theorem aeOG [Qy S]
    {N : Type*} [Finite N] {x y : X} {r : Path x y}
    {a : GenLoop N C(S, X) (ContinuousMap.const S x)}
    {b : GenLoop N C(S, X) (ContinuousMap.const S y)}
    (H : GenLoop.aYv (jcJ r) a b) :
    a2q (cFO S (cNO 1))
      (djf S (cNO 1) r.target) (nI1 H) = b := by
  ext v z
  exact congrArg (fun f : C(S, X) => f z) (H.toHomotopy.apply_one v)
def aeOH
    {N : Type*} [Finite N] {x y : X} (r : Path x y)
    (a : GenLoop N C(I, X) r.toContinuousMap) :
    GenLoop.aYv r
      (a2q (cNO 0) r.source a)
      (a2q (cNO 1) r.target a) where
  toFun v := a v.2 v.1
  continuous_toFun := (a.val.continuous.comp continuous_snd).eval continuous_fst
  map_zero_left _ := rfl
  map_one_left _ := rfl
  bHs t v := congrArg (fun f : C(I, X) => f t) (GenLoop.boundary a v v.2)
theorem aeOI (n : Nat) {x y : X} (r : Path x y)
    (a : HomotopyGroup.Pi n C(I, X) r.toContinuousMap) :
    (dLI X n).map r
      (beL (Fin n) (cNO 0) r.source a) =
      beL (Fin n) (cNO 1) r.target a := by
  refine Quotient.inductionOn a fun a => ?_
  exact Quotient.sound (GenLoop.e7Z
    (aeOH r a))
namespace b38
theorem aeOk
    [T2Space S] [Qy S]
    (q : b38 (Fin 1) S) (n : Nat) [Nonempty (Fin n)]
    {x y : X} (g5b : Subsingleton (HomotopyGroup.Pi n X x))
    (jcL : Subsingleton (HomotopyGroup.Pi n X y)) (r : Path x y)
    {a : GenLoop (Fin n) C(S, X) (ContinuousMap.const S x)}
    {b : GenLoop (Fin n) C(S, X) (ContinuousMap.const S y)}
    (H : GenLoop.aYv (jcJ r) a b) :
    (dLI X (n + 1)).map r (q.g4B n x g5b ⟦a⟧) =
      q.g4B n y jcL ⟦b⟧ := by
  have hp : Subsingleton (HomotopyGroup.Pi n X (r 0)) := by
    simpa only [r.source] using g5b
  let sj5 := aeOJ r.toContinuousMap hp
  let A := nI1 H
  have h0 := q.nIX n sj5 g5b
    (cNO 0) r.source (⟦A⟧ : HomotopyGroup.Pi n C(S, C(I, X)) _)
  have h1 := q.nIX n sj5 jcL
    (cNO 1) r.target (⟦A⟧ : HomotopyGroup.Pi n C(S, C(I, X)) _)
  have hA0 : beL (Fin n) (cFO S (cNO 0))
      (djf S (cNO 0) r.source) ⟦A⟧ = ⟦a⟧ :=
    congrArg Quotient.mk'' (aeOF H)
  have hA1 : beL (Fin n) (cFO S (cNO 1))
      (djf S (cNO 1) r.target) ⟦A⟧ = ⟦b⟧ :=
    congrArg Quotient.mk'' (aeOG H)
  rw [hA0] at h0
  rw [hA1] at h1
  rw [h0, h1]
  exact aeOI (n + 1) r _
end b38
end PoincareMT.Proofs.M59
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology unitInterval
noncomputable section
universe u v
namespace PoincareMT
open Proofs.M02 Proofs.M59
section aeND
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M] [T2Space M]
def g4x (hcompact : Qi (univ : Set M))
    (n : Nat) [Nonempty (Fin n)] (x : M) :
    HomotopyGroup.Pi n (yW (M := M)) (aky x) ≃*
      HomotopyGroup.Pi n C(q9, M) (ContinuousMap.const q9 x) := by
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 3) M
  let : Qx M := TopologicalSpace.metrizableSpaceMetric M
  exact aeMM hcompact n x
end aeND
def jcE {X : Type u} [Qb X] (x : X) :
    HomotopyGroup.Pi 2 (GenLoop (Fin 1) X x) GenLoop.const ≃* HomotopyGroup.Pi 3 X x :=
  (HomotopyGroup.nIU x).trans
    (HomotopyGroup.reindex x (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3))
theorem aeNE
    {X : Type u} {Y : Type v} [Qb X] [Qb Y]
    {x : X} {y : Y} (f : C(X, Y)) (h : f x = y)
    (a : HomotopyGroup.Pi 2 (GenLoop (Fin 1) X x) GenLoop.const) :
    jcE y
      (beL (Fin 2) (e7X (Fin 1) f h)
        (fBH (Fin 1) f h) a) =
      beL (Fin 3) f h (jcE x a) := by
  refine Quotient.inductionOn a fun a => ?_
  change (⟦GenLoop.congr y finSumFinEquiv (GenLoop.genLoopGenLoopEquiv y
    (a2q (e7X (Fin 1) f h) (fBH (Fin 1) f h) a))⟧ :
    HomotopyGroup.Pi 3 Y y) =
      ⟦a2q f h (GenLoop.congr x finSumFinEquiv (GenLoop.genLoopGenLoopEquiv x a))⟧
  rw [sjP, sjQ]
section Comparison
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M] [T2Space M]
def kEd (hcompact : Qi (univ : Set M)) (x : M)
    (hpi : Subsingleton (HomotopyGroup.Pi 2 M x)) :
    HomotopyGroup.Pi 2 (yW (M := M)) (aky x) ≃*
      HomotopyGroup.Pi 3 M x :=
  (g4x hcompact 2 x).trans
    ((gjD.g4A x hpi).symm.trans (jcE x))
variable {N : Type u} [Qb N]
  [Qd lQ N] [Qe (𝓡 3) ∞ N] [T2Space N]
theorem aeNF
    (jcF : Qi (univ : Set M)) (jcG : Qi (univ : Set N))
    (n : Nat) [Nonempty (Fin n)] {x : M} {y : N}
    (f : C(M, N)) (h : f x = y) (L : bto f)
    (a : HomotopyGroup.Pi n (yW (M := M)) (aky x)) :
    g4x jcG n y
      (aBg L.map (L.caT h) a) =
    beL (Fin n) (cFO q9 f) (djf q9 f h)
      (g4x jcF n x a) := by
  refine Quotient.inductionOn a fun a => ?_
  change (⟦a2q Proofs.lT.ceG rfl (fNk L.map (L.caT h) a)⟧ :
    HomotopyGroup.Pi n C(q9, N) (ContinuousMap.const q9 y)) =
    ⟦a2q (cFO q9 f) (djf q9 f h)
      (a2q Proofs.lT.ceG rfl a)⟧
  apply congrArg
    (fun b => (⟦b⟧ : HomotopyGroup.Pi n C(q9, N) (ContinuousMap.const q9 y)))
  ext w z
  exact kEk L (a w) z
theorem aeNG
    (jcF : Qi (univ : Set M)) (jcG : Qi (univ : Set N))
    (x : M) (y : N)
    (d0a : Subsingleton (HomotopyGroup.Pi 2 M x))
    (dvg : Subsingleton (HomotopyGroup.Pi 2 N y))
    (f : C(M, N)) (h : f x = y) (L : bto f)
    (a : HomotopyGroup.Pi 2 (yW (M := M)) (aky x)) :
    kEd jcG y dvg
      (aBg (n := 2) L.map (L.caT h) a) =
      aBg (n := 3) f h (kEd jcF x d0a a) := by
  let VM := g4x jcF 2 x
  let VN := g4x jcG 2 y
  let DM := gjD.g4A x d0a
  let DN := gjD.g4A y dvg
  let B := beL (Fin 2) (e7X (Fin 1) f h) (fBH (Fin 1) f h)
  let F := beL (Fin 2) (cFO q9 f)
    (djf q9 f h)
  let b := DM.symm (VM a)
  have hb : DM b = VM a := DM.apply_symm_apply (VM a)
  have hD (c) : DN (B c) = F (DM c) :=
    sjR gjD f h c
  have hV : VN (aBg L.map (L.caT h) a) = F (VM a) :=
    aeNF jcF jcG 2 f h L a
  have hn : DN.symm (VN (aBg L.map (L.caT h) a)) = B b := by
    apply DN.injective
    rw [DN.apply_symm_apply, hD, hb]
    exact hV
  change jcE y (DN.symm (VN (aBg L.map (L.caT h) a))) =
    aBg (n := 3) f h (jcE x b)
  rw [hn]
  exact aeNE f h b
end Comparison
def aeNH : nIP.{u} where
  comparison compact _connected x fNg := kEd compact x fNg
  naturality dQY _connectedM dBq _connectedN x y dBr dnh f _smooth based L a :=
    aeNG dQY dBq x y dBr dnh f based L a
def aeMV
    (hfree : kEh.{u} jcD) : aPQ.{u} :=
  aeM6 aeNH hfree
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Topology unitInterval
namespace Path
theorem aeOl
    {X : Type*} [Qb X] {x y : X}
    (h : Subsingleton (FundamentalGroup X x)) (p q : Path x y) : p.Homotopic q := by
  apply Homotopic.Quotient.eq.mp
  let P : Homotopic.Quotient x y := Homotopic.Quotient.mk p
  let Q : Homotopic.Quotient x y := Homotopic.Quotient.mk q
  have aM0 : P.trans Q.symm = Homotopic.Quotient.refl x := h.elim _ _
  have heq := congrArg (fun r : Homotopic.Quotient x x => r.trans Q) aM0
  simpa only [Homotopic.Quotient.trans_assoc, Homotopic.Quotient.symm_trans,
    Homotopic.Quotient.trans_refl, Homotopic.Quotient.refl_trans] using heq
end Path
namespace PoincareMT.Proofs.M59.b38
variable {S E : Type*} [Qb S] [T2Space S] [Qy S]
  [Qb E] [SimplyConnectedSpace E]
  (q : b38 (Fin 1) S)
include q
theorem aeOm (c : E)
    (hpi : Subsingleton (HomotopyGroup.Pi 2 E c)) :
    Subsingleton (FundamentalGroup C(S, E) (ContinuousMap.const S c)) := by
  let aeOn : Subsingleton (HomotopyGroup.Pi 1 E c) :=
    HomotopyGroup.pi1MulEquivFundamentalGroup.injective.subsingleton
  let : Subsingleton (HomotopyGroup.Pi 2 E c) := hpi
  let : Subsingleton (HomotopyGroup.Pi 1 C(S, E) (ContinuousMap.const S c)) :=
    (q.g4B 1 c aeOn).injective.subsingleton
  exact HomotopyGroup.pi1MulEquivFundamentalGroup.surjective.subsingleton
theorem aeOo {c c' : E}
    (hpi : Subsingleton (HomotopyGroup.Pi 2 E c))
    (L : Path (ContinuousMap.const S c) (ContinuousMap.const S c')) (r : Path c c') :
    L.Homotopic (r.map ContinuousMap.continuous_const') :=
  Path.aeOl
    (q.aeOm c hpi) L _
theorem aeOi {N : Type*} [Finite N]
    {c c' : E} (hpi : Subsingleton (HomotopyGroup.Pi 2 E c))
    {A : GenLoop N C(S, E) (ContinuousMap.const S c)}
    {B : GenLoop N C(S, E) (ContinuousMap.const S c')}
    {L : Path (ContinuousMap.const S c) (ContinuousMap.const S c')}
    (H : GenLoop.aYv L A B) (r : Path c c') :
    Nonempty (GenLoop.aYv (r.map ContinuousMap.continuous_const') A B) :=
  H.nIY (q.aeOo hpi L r)
end PoincareMT.Proofs.M59.b38
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric.Alexandrov
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qj M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem sAx
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g)
    (hsec : ∀ x (u v : Qc (𝓡 n) x), -1 ≤ D.oH x u v)
    (p : M) {σ : ℝ → M} {b q : ℝ} (hb : 0 < b)
    (hσ : g.og σ (Icc 0 b))
    (oM : ∀ t ∈ Icc 0 b,
      g.cV (σ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) σ t 1) = 1)
    (hmin : ∀ s ∈ Icc 0 b, ∀ t ∈ Icc 0 b,
      g.edist (σ s) (σ t) = ENNReal.ofReal |s - t|)
    {u : ℝ → ℝ} (ayF : u 0 = Real.cosh (g.edist p (σ 0)).toReal)
    (j4 : ∀ᶠ t in 𝓝 0, Real.cosh (g.edist p (σ t)).toReal ≤ u t)
    (hu : HasDerivAt u q 0) :
    Real.cosh (g.edist p (σ b)).toReal ≤
      Real.cosh (g.edist p (σ 0)).toReal * Real.cosh b + q * Real.sinh b := by
  have sAy : Qm σ (Icc 0 b) := fun t ht =>
    (Conjugate.Realization.aVh hσ ht).continuousAt.continuousWithinAt
  have hcont : Qm (fun t => Real.cosh (g.edist p (σ t)).toReal) (Icc 0 b) :=
    Real.continuous_cosh.comp_continuousOn
      ((g.aSv p).comp_continuousOn sAy)
  apply Poincare.Alexandrov.szX
    hb hcont ayF j4 hu
  intro t ht ε hε
  have aTf : t ∈ Icc 0 b := ⟨ht.1.le, ht.2.le⟩
  by_cases hpx : p = σ t
  · refine ⟨fun s => Real.cosh (s - t), by fun_prop, ?_, ?_, ?_⟩
    · rw [hpx, hmin t aTf t aTf]
      simp
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      rw [hpx, hmin t aTf s ⟨hs.1.le, hs.2.le⟩,
        ENNReal.toReal_ofReal (abs_nonneg _), abs_sub_comm t s, Real.cosh_abs]
    · have fO : deriv (fun s => Real.cosh (s - t)) =
          (fun s => Real.sinh (s - t)) := by
        funext s
        simpa using (((hasDerivAt_id s).sub_const t).cosh).deriv
      have kJ : deriv (deriv (fun s => Real.cosh (s - t))) t = 1 := by
        rw [fO]
        simpa using (((hasDerivAt_id t).sub_const t).sinh).deriv
      rw [kJ, hpx, hmin t aTf t aTf]
      simpa using hε.le
  · obtain ⟨v, hv, ayF, arJ, hbound⟩ :=
      sAz g D hcomplete hsec p hσ aTf hpx hε
    have hs : g.inner (σ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) σ t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) σ t 1) = 1 :=
      Real.sqrt_eq_one.mp (oM t aTf)
    exact ⟨v, hv, ayF, arJ, by simpa only [hs, mul_one] using hbound⟩
theorem nPm
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g)
    (hsec : ∀ x (u v : Qc (𝓡 n) x), -1 ≤ D.oH x u v)
    {γ σ : ℝ → M} {p : M} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hγ : g.og γ (Icc 0 a)) (hσ : g.og σ (Icc 0 b))
    (hγ0 : γ 0 = p) (hσ0 : σ 0 = p)
    (emW : ∀ t ∈ Icc 0 b,
      g.cV (σ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) σ t 1) = 1)
    (bgH : ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 a,
      g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|)
    (d2W : ∀ s ∈ Icc 0 b, ∀ t ∈ Icc 0 b,
      g.edist (σ s) (σ t) = ENNReal.ofReal |s - t|) :
    Real.cosh (g.edist (γ a) (σ b)).toReal ≤
      Real.cosh a * Real.cosh b - Real.sinh a * Real.sinh b *
        g.inner p (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) σ 0 1) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let η : ℝ → M := fun t => γ (-a * t + a)
  have hη0 : η 0 = γ a := by simp [η]
  have hη1 : η 1 = p := by simp [η, hγ0]
  have u7 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : -a * t + a ∈ Icc 0 a :=
    ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
  have hη : g.og η (Icc 0 1) :=
    fun t ht => hγ.bip (-a) a t (u7 ht)
  have hdist : g.edist (η 0) (η 1) = ENNReal.ofReal a := by
    change g.edist (γ (-a * 0 + a)) (γ (-a * 1 + a)) = _
    norm_num only [mul_zero, zero_add, mul_one, neg_add_cancel]
    rw [bgH a ⟨ha.le, le_rfl⟩ 0 ⟨le_rfl, ha.le⟩, sub_zero, abs_of_pos ha]
  have hneq : η 0 ≠ η 1 := by
    intro h
    have hself : g.edist (η 0) (η 1) = 0 := by
      rw [h]
      exact Manifold.riemannianEDist_self
    have := ENNReal.ofReal_pos.mpr ha
    rw [← hdist, hself] at this
    exact lt_irrefl _ this
  have bRU : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (η s) (η t) = ENNReal.ofReal |s - t| * g.edist (η 0) (η 1) := by
    intro s hs t ht
    change g.edist (γ (-a * s + a)) (γ (-a * t + a)) = _
    rw [bgH _ (u7 hs) _ (u7 ht), hdist,
      ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    rw [show -a * s + a - (-a * t + a) = -a * (s - t) by ring,
      abs_mul, abs_neg, abs_of_pos ha]
    ring
  have g5W := Conjugate.Realization.aVh hσ
    (show (0 : ℝ) ∈ Icc 0 b from ⟨le_rfl, hb.le⟩)
  obtain ⟨u, ayF, j4, hu⟩ :=
    g.sAA D hcomplete hη hneq bRU
      g5W (hσ0.trans hη1.symm)
  have g7o : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) η 1 1 =
      (-a) • mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1 := by
    have hf : HasDerivAt (fun t : ℝ => -a * t + a) (-a) 1 := by
      convert! ((hasDerivAt_id (1 : ℝ)).const_mul (-a)).add_const a using 1
      simp
    have hγd := (Conjugate.Realization.aVh hγ
      (show (0 : ℝ) ∈ Icc 0 a from ⟨le_rfl, ha.le⟩)).mdifferentiableAt (by simp)
    have hc := glq (by simpa using hγd) hf
    have hv := congrArg (fun t : ℝ =>
      (show EuclideanSpace ℝ (Fin n) from mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1))
      (show -a * 1 + a = 0 by ring)
    exact hc.trans (congrArg (fun z : Qa ℝ (Fin n) => (-a) • z) hv)
  let q := g.inner p (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) σ 0 1)
  have g7p : HasDerivAt u (-Real.sinh a * q) 0 := by
    have hcoef : Real.sinh (g.edist (η 0) (η 1)).toReal /
          (g.edist (η 0) (η 1)).toReal *
          g.inner (η 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) η 1 1)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) σ 0 1) = -Real.sinh a * q := by
      rw [hdist, ENNReal.toReal_ofReal ha.le, g7o, map_smul, smul_apply, smul_eq_mul]
      have hi := congrArg (fun x : M => g.inner x
        (show EuclideanSpace ℝ (Fin n) from mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1)
        (show EuclideanSpace ℝ (Fin n) from mfderiv 𝓘(ℝ, ℝ) (𝓡 n) σ 0 1)) hη1
      rw [hi]
      dsimp [q]
      field_simp [ha.ne']
    exact hcoef ▸ hu
  have hzero : Real.cosh (g.edist (γ a) (σ 0)).toReal = Real.cosh a := by
    rw [hσ0, ← hγ0, bgH a ⟨ha.le, le_rfl⟩ 0 ⟨le_rfl, ha.le⟩,
      sub_zero, abs_of_pos ha, ENNReal.toReal_ofReal ha.le]
  have h := sAx g D hcomplete hsec (γ a) hb hσ
    emW d2W (by simpa only [hη0] using ayF)
    (by simpa only [hη0] using j4) g7p
  rw [hzero] at h
  dsimp [q] at h
  nlinarith
end PoincareMT.RiemannianMetric.Alexandrov
end
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qf M] [Qk M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem cx5
    (g : RiemannianMetric n M) (hcomplete : mC g)
    {h : M → ℝ} (hh : Qq h) (p : M) (r : ℝ) :
    IntegrableOn h (g.ball p r) g.e6 := by
  exact (hh.continuousOn.integrableOn_compact
    (g.aEl hcomplete p r)).mono_set
      (fun _ hx => (show g.edist p _ < ENNReal.ofReal r from hx).le)
variable [Qu M]
theorem kGW
    (g : RiemannianMetric n M) (p : M) (hn : 1 ≤ n)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hcomplete : mC g) (D : aO g)
    (hsec : ∀ x (v w : Qc (𝓡 n) x), -1 ≤ D.oH x v w) :
    ∃ S : Finset M, S.Nonempty ∧ (S : Set M) ⊆ g.ball p 1 ∧
      S.card ≤ ⌈akE n 1 3 / akE n 1 (r / 2)⌉₊ ∧
      g.ball p 1 ⊆ ⋃ q ∈ S, g.ball q r := by
  let : Qx M := g.toMetricSpace
  let : Qv M := g.a0j hcomplete
  let : SecondCountableTopology M := g.secondCountableTopology
  have hcompact : Qi (closure (g.ball p (5 * 1))) := by
    rw [← g.toMetricSpace_ball]
    exact (isCompact_closedBall p (5 * 1)).of_isClosed_subset
      isClosed_closure Metric.closure_ball_subset_closedBall
  obtain ⟨S, hS, hcard, _, hcover⟩ :=
    g.gkV p hn zero_lt_one hr hr1 (by norm_num : (0 : ℝ) ≤ 1)
      hcompact D (fun x _ v =>
        D.e8A x 1 (hsec x) v)
  have hp : p ∈ g.ball p 1 := by
    rw [← g.toMetricSpace_ball]
    exact Metric.mem_ball_self zero_lt_one
  obtain ⟨q, hq, _⟩ := mem_iUnion₂.mp (hcover hp)
  refine ⟨S, ⟨q, hq⟩, hS, ?_, hcover⟩
  simpa only [mul_one] using hcard
theorem srY
    (g : RiemannianMetric n M) (p : M) (hn : 1 ≤ n)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hcomplete : mC g) (D : aO g)
    (hsec : ∀ x (v w : Qc (𝓡 n) x), -1 ≤ D.oH x v w)
    {h : M → ℝ} (hh : Qq h) (hhn : ∀ x, 0 ≤ h x) :
    ∃ q ∈ g.ball p 1,
      (∫ x in g.ball p 1, h x ∂g.e6) ≤
        (⌈akE n 1 3 / akE n 1 (r / 2)⌉₊ : ℝ) *
          ∫ x in g.ball q r, h x ∂g.e6 := by
  classical
  let : Qx M := g.toMetricSpace
  have hm (q : M) (s : ℝ) : MeasurableSet (g.ball q s) := by
    rw [← g.toMetricSpace_ball]
    exact Metric.isOpen_ball.measurableSet
  obtain ⟨S, hSne, hS, hcard, hcover⟩ :=
    g.kGW p hn hr hr1 hcomplete D hsec
  have hsum := Poincare.apI.fCG
    (hm p 1) S (fun q => g.ball q r)
    (fun q _ => hm q r) hhn (g.cx5 hcomplete hh p 1)
    (fun q _ => g.cx5 hcomplete hh q r) hcover
  obtain ⟨q, hq, hmax⟩ :=
    S.exists_max_image (fun q => ∫ x in g.ball q r, h x ∂g.e6) hSne
  refine ⟨q, hS hq, hsum.trans ?_⟩
  calc
    (∑ y ∈ S, ∫ x in g.ball y r, h x ∂g.e6) ≤
        ∑ _y ∈ S, ∫ x in g.ball q r, h x ∂g.e6 :=
      Finset.sum_le_sum fun y hy => hmax y hy
    _ = (S.card : ℝ) * ∫ x in g.ball q r, h x ∂g.e6 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
      (integral_nonneg hhn)
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set Filter Topology
open Poincare.GromovHausdorff
namespace Poincare.apI
private theorem sue
    {X : ℕ → axe.{0}} {Y : axe.{0}}
    [∀ j, Qv (X j).carrier] [Qv Y.carrier]
    (hconv : aVe X Y)
    {b c c' : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (hcc' : c' < c)
    (ha : Tendsto (fun j => aoR c b (X j).base) atTop (𝓝 0)) :
    ∀ y : Y.carrier, 0 < dist Y.base y → dist Y.base y < b →
      aNs c' Y.base y := by
  let L := 2 * b + 1
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨δ, hδ, hpos, hball⟩ := hconv L hL
  let S := fCM
    (fun j => asB (X j) (L + δ j) (hpos j)) (asB Y L hL) hball
  have hbase : S.bj2
      (fun j => (asB (X j) (L + δ j) (hpos j)).base)
      (asB Y L hL).base := by
    unfold beS.bj2
    have heq : (fun j => dist
        (S.left j (asB (X j) (L + δ j) (hpos j)).base)
        (S.right j (asB Y L hL).base)) = fun _ => (0 : ℝ) := by
      funext j
      exact dist_eq_zero.mpr (S.dL5 j)
    rw [heq]
    exact tendsto_const_nhds
  exact nM5
    hL δ hδ hpos S _ _ hbase hc hcc'
    (by change dist Y.base Y.base + b < L; simp only [dist_self, zero_add]; dsimp [L]; linarith) ha
theorem suh
    {X : ℕ → axe.{0}} {Y : axe.{0}}
    [∀ j, Qv (X j).carrier] [Qv Y.carrier]
    (emK : ∀ j, ∀ x y : (X j).carrier,
      ∃ γ : ℝ → (X j).carrier, γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist (γ s) (γ t) = |s - t| * dist x y)
    (cj7 : ∀ x y : Y.carrier, ∃ γ : ℝ → Y.carrier,
      γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist (γ s) (γ t) = |s - t| * dist x y)
    {R : ℝ} (hR : 0 ≤ R) (E : ∀ j, Set (X j).carrier)
    (hE : ∀ j x, x ∈ E j → dist (X j).base x ≤ R)
    {s t : ℕ → ℝ} (hs : ∀ j, R < s j) (ht : ∀ j, R < t j)
    (bZz : Tendsto s atTop atTop) (ced : Tendsto t atTop atTop)
    (Q : ∀ j, bpS
      (asB (X j) (s j) (lt_of_le_of_lt hR (hs j)))
      (asB Y (t j) (lt_of_le_of_lt hR (ht j))))
    (hQ : Tendsto (fun j => bnZ (Q j)) atTop (𝓝 0))
    (K : Set Y.carrier) (hK : Qi K)
    (hKR : K ⊆ Metric.closedBall Y.base R)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (yI : ∀ j (x : E j), ∃ z : K,
      dist ((Q j).left ⟨x.val, Metric.mem_ball'.mpr ((hE j x.val x.property).trans_lt (hs j))⟩)
        ((Q j).right ⟨z.val, Metric.mem_ball'.mpr
          ((Metric.mem_closedBall'.mp (hKR z.property)).trans_lt (ht j))⟩) < ε j)
    (y₀ : K) (v u : ∀ j, E j)
    (href : ∀ j,
      dist ((Q j).left ⟨(v j).val, Metric.mem_ball'.mpr
          ((hE j (v j).val (v j).property).trans_lt (hs j))⟩)
        ((Q j).right ⟨y₀.val, Metric.mem_ball'.mpr
          ((Metric.mem_closedBall'.mp (hKR y₀.property)).trans_lt (ht j))⟩) < ε j)
    {κ ρ b cap c c' : ℝ} (hκ : 0 < κ) (_hρ : 0 < ρ) (hb : 0 < b)
    (hρb : ρ < κ * b / 2) (bBN : b ≤ cap)
    (iJ : ∀ j, dist (v j).val (u j).val ≤ ρ)
    (hc : 0 ≤ c) (hcc' : c' < c) (B : Y.carrier → ℝ)
    (hmax : ∀ p : Y.carrier, ∀ a : ℝ, 0 ≤ a → 2 * a ≤ cap →
      (∀ y : Y.carrier, 0 < dist p y → dist p y < 2 * a →
        aNs c' p y) → a ≤ B p)
    (cj4 : ∀ y ∈ K, y ≠ y₀.val → κ * B y ≤ dist y y₀.val)
    (ha : Tendsto (fun j => aoR c b (u j).val) atTop (𝓝 0)) :
    Tendsto (fun j => dist (v j).val (u j).val) atTop (𝓝 0) := by
  classical
  let e (j : ℕ) (x : E j) :
      (asB (X j) (s j) (lt_of_le_of_lt hR (hs j))).carrier :=
    ⟨x.val, Metric.mem_ball'.mpr ((hE j x.val x.property).trans_lt (hs j))⟩
  let k (j : ℕ) (z : K) :
      (asB Y (t j) (lt_of_le_of_lt hR (ht j))).carrier :=
    ⟨z.val, Metric.mem_ball'.mpr
      ((Metric.mem_closedBall'.mp (hKR z.property)).trans_lt (ht j))⟩
  choose z hz using fun j => yI j (u j)
  have mD (j : ℕ) : dist ((Q j).left (e j (u j))) ((Q j).right (k j (z j))) < ε j :=
    hz j
  apply Metric.tendsto_nhds.mpr
  intro η hη
  by_contra hnot
  have cF2 : ¬ ∀ᶠ j in atTop, dist (v j).val (u j).val < η := by
    intro ae3
    apply hnot
    filter_upwards [ae3] with j hj
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hj
  obtain ⟨φ, hφ, hbad⟩ := Filter.extraction_of_frequently_atTop
    (Filter.not_eventually.mp cF2)
  obtain ⟨z₀, hz₀, ψ, hψ, g6G⟩ :=
    hK.isSeqCompact (fun j => (z (φ j)).property)
  let θ := fun j => φ (ψ j)
  have hθ : Tendsto θ atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  let zK : K := ⟨z₀, hz₀⟩
  have fCP : Tendsto (fun j => dist (z (θ j)).val z₀) atTop (𝓝 0) := by
    simpa only [Function.comp_def, dist_self, θ] using g6G.dist (tendsto_const_nhds (x := z₀))
  have nNC : Tendsto
      (fun j => dist ((Q (θ j)).left (e (θ j) (u (θ j))))
        ((Q (θ j)).right (k (θ j) zK))) atTop (𝓝 0) := by
    apply squeeze_zero (g := fun j => ε (θ j) + dist (z (θ j)).val z₀) (fun _ => dist_nonneg)
    · intro j
      have htri := dist_triangle
        ((Q (θ j)).left (e (θ j) (u (θ j))))
        ((Q (θ j)).right (k (θ j) (z (θ j))))
        ((Q (θ j)).right (k (θ j) zK))
      have hiso := (Q (θ j)).beU.dist_eq
        (k (θ j) (z (θ j))) (k (θ j) zK)
      change dist ((Q (θ j)).right (k (θ j) (z (θ j))))
        ((Q (θ j)).right (k (θ j) zK)) = dist (z (θ j)).val z₀ at hiso
      rw [hiso] at htri
      exact htri.trans (add_le_add (mD (θ j)).le le_rfl)
    · simpa only [Function.comp_def, add_zero] using (hε.comp hθ).add fCP
  have sui : Tendsto
      (fun j => dist ((Q (θ j)).left (e (θ j) (v (θ j))))
        ((Q (θ j)).right (k (θ j) y₀))) atTop (𝓝 0) := by
    exact squeeze_zero (fun _ => dist_nonneg) (fun j => (href (θ j)).le) (hε.comp hθ)
  have nND : Tendsto (fun j => dist (v (θ j)).val (u (θ j)).val)
      atTop (𝓝 (dist y₀.val z₀)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero (g := fun j =>
      dist ((Q (θ j)).left (e (θ j) (v (θ j)))) ((Q (θ j)).right (k (θ j) y₀)) +
      dist ((Q (θ j)).left (e (θ j) (u (θ j)))) ((Q (θ j)).right (k (θ j) zK)))
      (fun _ => dist_nonneg)
    · intro j
      have h := dist_dist_dist_le
        ((Q (θ j)).left (e (θ j) (v (θ j))))
        ((Q (θ j)).left (e (θ j) (u (θ j))))
        ((Q (θ j)).right (k (θ j) y₀))
        ((Q (θ j)).right (k (θ j) zK))
      have hleft := (Q (θ j)).bgE.dist_eq
        (e (θ j) (v (θ j))) (e (θ j) (u (θ j)))
      have hright := (Q (θ j)).beU.dist_eq (k (θ j) y₀) (k (θ j) zK)
      change dist ((Q (θ j)).left (e (θ j) (v (θ j))))
        ((Q (θ j)).left (e (θ j) (u (θ j)))) =
          dist (v (θ j)).val (u (θ j)).val at hleft
      change dist ((Q (θ j)).right (k (θ j) y₀))
        ((Q (θ j)).right (k (θ j) zK)) = dist y₀.val z₀ at hright
      rwa [hleft, hright] at h
    · simpa only [add_zero] using sui.add nNC
  have suj : dist y₀.val z₀ ≤ ρ :=
    le_of_tendsto nND (Eventually.of_forall (fun j => iJ (θ j)))
  have hconv := jeH
    (fun j => emK (θ j)) cj7
    (fun j => lt_of_le_of_lt hR (hs (θ j)))
    (fun j => lt_of_le_of_lt hR (ht (θ j)))
    (bZz.comp hθ) (ced.comp hθ)
    (fun j => Q (θ j)) (hQ.comp hθ)
    (fun j => e (θ j) (u (θ j))) (fun j => k (θ j) zK) z₀
    (Eventually.of_forall (fun _ => rfl)) nNC
  let : ∀ j, Qv ((X (θ j)).bsk (e (θ j) (u (θ j))).val).carrier :=
    fun j => show ProperSpace (X (θ j)).carrier from inferInstance
  let : Qv (Y.bsk z₀).carrier :=
    show ProperSpace Y.carrier from inferInstance
  have aLC : ∀ y : Y.carrier, 0 < dist z₀ y → dist z₀ y < b →
      aNs c' z₀ y :=
    sue hconv hb hc hcc' (ha.comp hθ)
  have kF : b / 2 ≤ B z₀ := by
    apply hmax z₀ (b / 2) (by positivity) (by linarith)
    intro y hy hyb
    exact aLC y hy (by linarith)
  have heq : z₀ = y₀.val := by
    by_contra hne
    have hs' := cj4 z₀ hz₀ hne
    rw [dist_comm] at hs'
    have jg := mul_le_mul_of_nonneg_left kF hκ.le
    linarith only [jg, hs', suj, hρb, _hρ]
  have hzero : Tendsto (fun j => dist (v (θ j)).val (u (θ j)).val) atTop (𝓝 0) := by
    simpa only [heq, dist_self] using nND
  have g6H : η ≤ (0 : ℝ) :=
    ge_of_tendsto hzero (Eventually.of_forall (fun j => le_of_not_gt (hbad (ψ j))))
  exact (not_le_of_gt hη) g6H
end Poincare.apI
end
end
section
noncomputable section
open Set MeasureTheory
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qf M] [Qk M] [T3Space M]
  [Qd (Qa ℝ (Fin (n + 1))) M]
  [Qe (𝓡 (n + 1)) ∞ M]
  (g : RiemannianMetric (n + 1) M)
  {f : M → ℝ} (hf : Qn (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
theorem suO
    {a b : ℝ} (hab : a ≤ b) (hcompact : Qi (f ⁻¹' Icc a b))
    (hreg : ∀ x ∈ f ⁻¹' Icc a b,
      mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0) :
    (∫ t in a..b, g.aTd hf t) =
      ∫ x in f ⁻¹' Icc a b, g.cV x (g.gradient f x) ∂g.e6 := by
  let U := g.ahS hf
  have hKU : f ⁻¹' Icc a b ⊆ U :=
    fun x hx => (g.cx4 hf x).mpr (hreg x hx)
  have heq := g.kG4 hf U (g.atu hf)
    hcompact hKU (g.cqP hf).continuousOn
  rw [heq, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have hinner : (∫ z,
      g.cV (aai f U t z) (g.gradient f (aai f U t z)) /
        g.cV (aai f U t z) (g.gradient f (aai f U t z))
      ∂g.awL hf U (g.atu hf) t) =
      ∫ _ : akZ f U t, (1 : ℝ)
        ∂g.awL hf U (g.atu hf) t := by
    apply integral_congr_ae
    filter_upwards [] with z
    exact div_self (ne_of_gt z.1.2)
  calc
    g.aTd hf t = ∫ _ : akZ f U t, (1 : ℝ)
        ∂g.awL hf U (g.atu hf) t := by
      simp only [integral_const, aTd, U, smul_eq_mul, mul_one]
    _ = _ := hinner.symm
theorem suI [Qu M]
    (D : aO g) (hcomplete : mC g)
    (hsec : ∀ x (v w : Qc (𝓡 (n + 1)) x),
      -1 ≤ D.oH x v w)
    {I : Set ℝ} (kZ : IsProperMap (I.restrictPreimage f))
    (hreg : ∀ x, f x ∈ I → mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0)
    {a b L R : ℝ} (hab : a ≤ b) (abC : Icc a b ⊆ I)
    (hL : 0 ≤ L) (hR : 0 < R) (p : M)
    (oM : ∀ x ∈ f ⁻¹' Icc a b, g.cV x (g.gradient f x) ≤ L)
    (hball : f ⁻¹' Icc a b ⊆ g.ball p R) :
    (∫ t in a..b, g.aTd hf t) ≤ L * akE (n + 1) 1 R := by
  have hcompact := Poincare.bRN.dxc kZ abC
  rw [g.suO hf hab hcompact
    (fun x hx => hreg x (abC hx))]
  have hi := (g.cqP hf).continuousOn.integrableOn_compact hcompact
    (μ := g.e6)
  have hiL : IntegrableOn (fun _ : M => L) (f ⁻¹' Icc a b) g.e6 :=
    continuousOn_const.integrableOn_compact hcompact
  have al5 := setIntegral_mono_on hi hiL
    (isClosed_Icc.preimage hf.continuous).measurableSet oM
  rw [setIntegral_const, smul_eq_mul] at al5
  have hvol := measureReal_mono hball (g.cF4 hcomplete p R).ne
  have oq := g.gkG
    p (Nat.succ_pos n) hcomplete D hsec hR
  calc
    (∫ x in f ⁻¹' Icc a b, g.cV x (g.gradient f x) ∂g.e6) ≤
        g.e6.real (f ⁻¹' Icc a b) * L := al5
    _ ≤ g.e6.real (g.ball p R) * L := mul_le_mul_of_nonneg_right hvol hL
    _ ≤ L * akE (n + 1) 1 R := by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right oq hL
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Function TopologicalSpace MeasureTheory
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Topology Bundle
def PoincareMT.RiemannianMetric.eHo
    (m k : ℕ) (H η : ℝ) : ℝ :=
  let l := min (1 / 4 : ℝ) (η / 4)
  (⌈(12 / l) ^ (m + k) * Real.exp (6 * ((m + k : ℕ) : ℝ))⌉₊ : ℝ) *
    (2 * ((k : ℝ) + 1) / l) ^ k * max 1 (axf (m + k)) *
      4 ^ (m + k) * Real.exp (((m + k : ℕ) : ℝ) * (H + 4))
theorem PoincareMT.RiemannianMetric.swy
    (m k : ℕ) (H : ℝ) {η : ℝ} (hη : 0 < η) :
    0 < eHo m k H η := by
  have hl : 0 < min (1 / 4 : ℝ) (η / 4) := lt_min (by norm_num) (by positivity)
  have hN : 0 < ⌈(12 / min (1 / 4 : ℝ) (η / 4)) ^ (m + k) *
      Real.exp (6 * ((m + k : ℕ) : ℝ))⌉₊ :=
    Nat.ceil_pos.mpr (by positivity)
  unfold eHo
  positivity
namespace PoincareMT.RiemannianMetric
private theorem swz
    {n : ℕ} {M : Type*} [Qb M] [T3Space M]
    [Qf M] [Qk M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g) (hc : mC g)
    (hsec : ∀ x (v w : Qc (𝓡 n) x), -1 ≤ D.oH x v w)
    (p : M) {r l : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hl : 0 < l) (hl1 : l ≤ 1 / 4) :
    ∃ S : Finset M,
      S.card ≤ ⌈(12 / l) ^ n * Real.exp (6 * (n : ℝ))⌉₊ ∧
      ∀ x, g.edist p x < ENNReal.ofReal (2 * r) →
        ∃ z ∈ S, g.edist z x < ENNReal.ofReal (l * r) := by
  classical
  let U := Poincare.atD (Qa ℝ (Fin n)) p
  let gU := g.aFF p
  let pU : U := ⟨p, mem_connectedComponent⟩
  have hmem (x : M) (hx : g.edist p x < ENNReal.ofReal (2 * r)) : x ∈ U :=
    jew isClosed_connectedComponent g pU.2
      (hx.trans (ENNReal.ofReal_lt_top))
  have hed (x y : U) : gU.edist x y = g.edist x y :=
    dw7 isClosed_connectedComponent g gU (fun _ _ _ => rfl) x y
  by_cases hn : n = 0
  · subst n
    let : Subsingleton U := Poincare.g5N U
    refine ⟨{p}, by simp, ?_⟩
    intro x hx
    have he : x = p := congrArg Subtype.val (Subsingleton.elim (⟨x, hmem x hx⟩ : U) pU)
    refine ⟨p, by simp, ?_⟩
    subst x
    simp only [edist, Manifold.riemannianEDist_self]
    exact ENNReal.ofReal_pos.mpr (mul_pos hl hr)
  · have hnpos : 1 ≤ n := by omega
    have hcU := g.jex hc p
    let : Qx U := gU.toMetricSpace
    let : Qv U := gU.a0j hcU
    let : SecondCountableTopology U := gU.secondCountableTopology
    have hcompact : Qi (closure (gU.ball pU (5 * (2 * r)))) := by
      rw [← gU.toMetricSpace_ball]
      exact (isCompact_closedBall pU (5 * (2 * r))).of_isClosed_subset
        isClosed_closure Metric.closure_ball_subset_closedBall
    have fCA (x : U) (v w : Qc (𝓡 n) x) :
        -1 ≤ gU.abj.oH x v w := by
      rw [gkH]
      exact hsec _ _ _
    obtain ⟨S, _, hcard, _, hcover⟩ := gU.gkV
      pU hnpos (show 0 < 2 * r by positivity) (mul_pos hl hr)
      (show l * r ≤ 2 * r by nlinarith) zero_le_one hcompact gU.abj
      (fun x _ v => by
        simpa only [mul_one] using
          gU.abj.e8A
            x 1 (fCA x) v)
    have hratio : akE n 1 (3 * (2 * r)) / akE n 1 (l * r / 2) ≤
        (12 / l) ^ n * Real.exp (6 * (n : ℝ)) := by
      have hb := nOc hnpos zero_le_one
        (show 0 < l * r / 2 by positivity) (show 0 ≤ 3 * (2 * r) by positivity)
      simp only [Real.sqrt_one, one_mul] at hb
      rw [show 3 * (2 * r) / (l * r / 2) = 12 / l by field_simp; ring] at hb
      refine hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      have hd : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
      have h1 := mul_le_mul_of_nonneg_right hd (show 0 ≤ 6 * r by positivity)
      have h2 := mul_le_mul_of_nonneg_left hr1 (show 0 ≤ 6 * (n : ℝ) by positivity)
      nlinarith only [h1, h2]
    refine ⟨S.image Subtype.val,
      (Finset.card_image_le).trans (hcard.trans (Nat.ceil_mono hratio)), ?_⟩
    intro x hx
    let xU : U := ⟨x, hmem x hx⟩
    have hxU : xU ∈ gU.ball pU (2 * r) := by
      change gU.edist pU xU < ENNReal.ofReal (2 * r)
      rw [hed]
      exact hx
    obtain ⟨z, hz, hzx⟩ := mem_iUnion₂.mp (hcover hxU)
    refine ⟨z, Finset.mem_image.mpr ⟨z, hz, rfl⟩, ?_⟩
    change gU.edist z xU < ENNReal.ofReal (l * r) at hzx
    simpa only [hed] using hzx
end PoincareMT.RiemannianMetric
namespace PoincareMT.RiemannianMetric
private theorem swA {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) :
    akE n 1 (4 * r) ≤
      axf n * 4 ^ n * Real.exp (4 * (n : ℝ)) * r ^ n := by
  have h := jeP (n := n) (κ := 1)
    zero_le_one (by positivity : 0 ≤ 4 * r)
  rw [c7h hn] at h
  simp only [Real.sqrt_one, one_mul] at h
  have hnr : ((n - 1 : ℕ) : ℝ) * (4 * r) ≤ 4 * (n : ℝ) := by
    have hdim : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    have h1 := mul_le_mul_of_nonneg_right hdim (show 0 ≤ 4 * r by positivity)
    have h2 := mul_le_mul_of_nonneg_left hr1 (show 0 ≤ 4 * (n : ℝ) by positivity)
    nlinarith only [h1, h2]
  calc
    _ ≤ axf n * (4 * r) ^ n *
        Real.exp (((n - 1 : ℕ) : ℝ) * (4 * r)) := h
    _ ≤ axf n * (4 * r) ^ n * Real.exp (4 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hnr)
        (by positivity [bzK n])
    _ = _ := by rw [mul_pow]; ring
private theorem swB
    {n : ℕ} {M : Type*} [Qb M] [T3Space M]
    [Qf M] [Qk M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g)
    (hsec : ∀ x (v w : Qc (𝓡 n) x), -1 ≤ D.oH x v w)
    (p : M) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    g.e6.real (g.ball p (4 * r)) ≤
      max 1 (axf n) * 4 ^ n * Real.exp (4 * (n : ℝ)) * r ^ n := by
  let U := Poincare.atD (Qa ℝ (Fin n)) p
  let gU := g.aFF p
  let pU : U := ⟨p, mem_connectedComponent⟩
  have hvol : gU.e6.real (gU.ball pU (4 * r)) =
      g.e6.real (g.ball p (4 * r)) :=
    congrArg ENNReal.toReal
      (kHo isClosed_connectedComponent g gU
        (fun _ _ _ => rfl) pU (4 * r))
  rw [← hvol]
  by_cases hn : n = 0
  · subst n
    let : Subsingleton U := Poincare.g5N U
    have hball : gU.ball pU (4 * r) = {pU} := by
      ext x
      have hx : x = pU := Subsingleton.elim _ _
      simp only [hx, ball, Set.mem_ofPred_eq, Set.mem_singleton_iff, edist,
        Manifold.riemannianEDist_self, iff_true]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    have af9 : gU.e6 {pU} = 1 := by
      unfold e6
      simp only [Measure.euclideanHausdorffMeasure_zero, Measure.hausdorffMeasure_zero_singleton]
    rw [hball]
    simp only [Measure.real, af9, ENNReal.toReal_one, Nat.cast_zero, mul_zero,
      Real.exp_zero, pow_zero, mul_one]
    exact le_max_left _ _
  · have hnpos : 1 ≤ n := by omega
    have fCA (x : U) (v w : Qc (𝓡 n) x) :
        -1 ≤ gU.abj.oH x v w := by
      rw [gkH]
      exact hsec _ _ _
    have hb := gU.gkG
      pU hnpos (g.jex hc p) gU.abj fCA
      (show 0 < 4 * r by positivity)
    refine hb.trans ((swA hnpos hr hr1).trans ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        (Real.exp_pos _).le)
      (pow_nonneg hr.le _)
end PoincareMT.RiemannianMetric
namespace PoincareMT.RiemannianMetric
private theorem swC
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) {X : Type*} (e : X → M)
    {a : ℝ} (ha : 0 ≤ a) (S : Finset M)
    (hcover : ∀ x, ∃ z ∈ S, g.edist z (e x) < ENNReal.ofReal a) :
    ∃ T : Finset X, T.card ≤ S.card ∧
      ∀ x, ∃ z ∈ T, g.edist (e z) (e x) < ENNReal.ofReal (2 * a) := by
  classical
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let A := S.filter (fun z => ∃ x, g.edist z (e x) < ENNReal.ofReal a)
  have hex (z : A) : ∃ x, g.edist z (e x) < ENNReal.ofReal a :=
    (Finset.mem_filter.mp z.2).2
  choose q hq using hex
  refine ⟨Finset.univ.image q, (Finset.card_image_le).trans ?_, ?_⟩
  · simpa using (Finset.card_filter_le (s := S)
      (p := fun z => ∃ x, g.edist z (e x) < ENNReal.ofReal a))
  · intro x
    obtain ⟨z, hz, hzx⟩ := hcover x
    let zA : A := ⟨z, Finset.mem_filter.mpr ⟨hz, x, hzx⟩⟩
    refine ⟨q zA, Finset.mem_image.mpr ⟨zA, Finset.mem_univ _, rfl⟩, ?_⟩
    have hqz : g.edist (e (q zA)) z < ENNReal.ofReal a := by
      simpa only [edist, Manifold.riemannianEDist_comm] using hq zA
    rw [show 2 * a = a + a by ring, ENNReal.ofReal_add ha ha]
    exact lt_of_le_of_lt Manifold.riemannianEDist_triangle (ENNReal.add_lt_add hqz hzx)
end PoincareMT.RiemannianMetric
theorem PoincareMT.RiemannianMetric.nOd
    {m k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + k))) M]
    [IsManifold (𝓡 (m + k)) ∞ M]
    (g : PoincareMT.RiemannianMetric (m + k) M)
    (D : PoincareMT.aO g) (hc : PoincareMT.mC g)
    (hsec : ∀ x (v w : TangentSpace (𝓡 (m + k)) x), -1 ≤ D.oH x v w)
    (f : Fin k → M → ℝ)
    (w : ∀ x : M, Fin k → TangentSpace (𝓡 (m + k)) x)
    (hf : ∀ i, ContMDiff (𝓡 (m + k)) 𝓘(ℝ, ℝ) ∞ (f i))
    (U : Opens M) {δ H η r : ℝ} (hδ : 0 ≤ δ)
    (cQ : δ ≤ 1 / (8 * ((k : ℝ) + 1))) (bRP : 0 ≤ H)
    (hunit : ∀ x ∈ U, ∀ i, g.cV x (g.gradient (f i) x) ≤ 1 ∧
      g.cV x (w x i) ≤ 1)
    (atY : ∀ x ∈ U, ∀ i,
      g.inner x (g.gradient (f i) x) (w x i) ≤ -1 + 2 * δ)
    (mD : ∀ x ∈ U, ∀ i j, i ≠ j →
      |g.inner x (g.gradient (f i) x) (g.gradient (f j) x)| ≤ δ)
    (aJw : ∀ x ∈ U, ∀ i j, i ≠ j →
      g.inner x (g.gradient (f i) x) (g.gradient (f j) x) ≤ 0)
    (hH : ∀ x ∈ U, ∀ i v, D.k8 (f i) x v v ≤ (H / r) * g.inner x v v)
    (p : M) (hr : 0 < r) (hr1 : r ≤ 1) (hη : 0 < η) :
    let F := fun y i => f i y
    let hF : ContMDiff (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) ∞ F :=
      contMDiff_pi_space.mpr hf
    ∃ hreg : ∀ x ∈ U, Surjective
        (mfderiv (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) F x),
      ∀ c : Fin k → ℝ,
        (∀ x ∈ U, F x = c → g.edist p x < ENNReal.ofReal (2 * r)) →
        (∀ x ∈ U, F x = c → ∀ y,
          g.edist x y ≤ ENNReal.ofReal (η * r) → y ∈ U) →
        letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + k))) = m + k) :=
          ⟨finrank_euclideanSpace_fin⟩
        letI := ajb (m := m) hF U hreg c
        letI := akU (m := m) hF U hreg c
        let gL := g.aoz hF U hreg c
        IsCompact (Set.univ : Set (afj F U c)) ∧
          gL.e6.real Set.univ ≤
            PoincareMT.RiemannianMetric.eHo m k H η * r ^ m := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m + k)) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let F := fun y i => f i y
  let hF : ContMDiff (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) ∞ F :=
    contMDiff_pi_space.mpr hf
  have hb := Poincare.apI.g6R k hδ cQ
  let hreg := g.kHh f hf U w hδ hb.1 hb.2
    (fun x hx i => (hunit x hx i).2) atY mD
  refine ⟨hreg, ?_⟩
  intro c hbounded adr
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + k))) = m + k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m) hF U hreg c
  let := akU (m := m) hF U hreg c
  let gL := g.aoz hF U hreg c
  let incl := abe F U c
  let l : ℝ := min (1 / 4) (η / 4)
  have hl : 0 < l := lt_min (by norm_num) (by positivity)
  have hl1 : l ≤ 1 / 4 := min_le_left _ _
  have hlη : 3 * l ≤ η := by
    have h := min_le_right (1 / 4 : ℝ) (η / 4)
    dsimp only [l]
    linarith
  have aMU : 3 * l * r ≤ η * r := mul_le_mul_of_nonneg_right hlη hr.le
  have gkR : 2 * l * r ≤ η * r := by nlinarith
  obtain ⟨A, c7n, je7⟩ := PoincareMT.RiemannianMetric.swz
    g D hc hsec p hr hr1 hl hl1
  obtain ⟨T, nOe, bdn⟩ := PoincareMT.RiemannianMetric.swC
    g incl (show 0 ≤ l * r by positivity) A
    (fun x => je7 (incl x) (hbounded _ x.1.2 x.2))
  let E (z : afj F U c) : Set (afj F U c) :=
    {x | g.edist (incl z) (incl x) ≤ ENNReal.ofReal (2 * l * r)}
  have hcompact (z : afj F U c) : IsCompact (E z) := by
    apply (b8O F U c).isCompact_iff.mpr
    have he : incl '' E z =
        {y | g.edist (incl z) y ≤ ENNReal.ofReal (2 * l * r)} ∩ F ⁻¹' {c} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hx, x.2⟩
      · rintro ⟨hy, hfy⟩
        have hyU := adr _ z.1.2 z.2 y
          (hy.trans (ENNReal.ofReal_le_ofReal gkR))
        exact ⟨⟨⟨y, hyU⟩, hfy⟩, hy, rfl⟩
    change IsCompact (incl '' E z)
    rw [he]
    exact (g.aEl hc (incl z) (2 * l * r)).inter_right
      (isClosed_singleton.preimage hF.continuous)
  have hcover : (Set.univ : Set (afj F U c)) = ⋃ z ∈ T, E z := by
    ext x
    simp only [Set.mem_univ, true_iff]
    obtain ⟨z, hz, hzx⟩ := bdn x
    exact mem_iUnion₂.mpr ⟨z, hz, by
      change g.edist (incl z) (incl x) ≤ ENNReal.ofReal (2 * l * r)
      simpa only [mul_assoc] using hzx.le⟩
  refine ⟨by rw [hcover]; exact T.isCompact_biUnion (fun z _ => hcompact z), ?_⟩
  let B : ℝ := (2 * ((k : ℝ) + 1) / l) ^ k *
    max 1 (PoincareMT.RiemannianMetric.axf (m + k)) *
      4 ^ (m + k) * Real.exp (((m + k : ℕ) : ℝ) * (H + 4))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hlocal (z : afj F U c) : gL.e6.real (E z) ≤ B * r ^ m := by
    have c7m : ∀ y, g.edist (incl z) y ≤ ENNReal.ofReal (3 * (2 * l * r) / 2) →
        y ∈ U := by
      intro y hy
      apply adr _ z.1.2 z.2 y
      exact hy.trans (ENNReal.ofReal_le_ofReal (by nlinarith : 3 * (2 * l * r) / 2 ≤ η * r))
    obtain ⟨a2v, hb⟩ := g.svp
      D hc f w hf U hδ cQ (div_nonneg bRP hr.le)
      hunit atY mD aJw hH (incl z)
      (show 0 < 2 * l * r by positivity) c7m
    have hv := hb c
    change gL.e6.real (E z) ≤
      (4 * ((k : ℝ) + 1) / (2 * l * r)) ^ k *
        Real.exp (2 * ((m + k : ℕ) : ℝ) * (H / r) * (2 * l * r)) *
        g.e6.real {y | g.edist (incl z) y ≤
          ENNReal.ofReal (3 * (2 * l * r) / 2)} at hv
    have bpR : g.e6.real {y | g.edist (incl z) y ≤
        ENNReal.ofReal (3 * (2 * l * r) / 2)} ≤
        max 1 (PoincareMT.RiemannianMetric.axf (m + k)) *
          4 ^ (m + k) * Real.exp (4 * ((m + k : ℕ) : ℝ)) * r ^ (m + k) := by
      refine (ENNReal.toReal_mono (g.cF4 hc p (4 * r)).ne
        (measure_mono ?_)).trans
          (PoincareMT.RiemannianMetric.swB g D hc hsec p hr hr1)
      intro y hy
      have hz := hbounded _ z.1.2 z.2
      have hy' : g.edist (incl z) y < ENNReal.ofReal (2 * r) :=
        hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
          (by nlinarith : 3 * (2 * l * r) / 2 < 2 * r))
      change g.edist p y < ENNReal.ofReal (4 * r)
      rw [show 4 * r = 2 * r + 2 * r by ring,
        ENNReal.ofReal_add (by positivity) (by positivity)]
      exact lt_of_le_of_lt Manifold.riemannianEDist_triangle (ENNReal.add_lt_add hz hy')
    have heq : 2 * ((m + k : ℕ) : ℝ) * (H / r) * (2 * l * r) =
        4 * ((m + k : ℕ) : ℝ) * H * l := by field_simp; ring
    have hexp : Real.exp (2 * ((m + k : ℕ) : ℝ) * (H / r) * (2 * l * r)) ≤
        Real.exp (((m + k : ℕ) : ℝ) * H) := by
      apply Real.exp_le_exp.mpr
      rw [heq]
      have hx := mul_le_mul_of_nonneg_left hl1
        (show 0 ≤ 4 * ((m + k : ℕ) : ℝ) * H by positivity)
      nlinarith only [hx]
    have hprod := mul_le_mul
      (mul_le_mul_of_nonneg_left hexp
        (show 0 ≤ (4 * ((k : ℝ) + 1) / (2 * l * r)) ^ k by positivity))
      bpR ENNReal.toReal_nonneg (by positivity)
    refine hv.trans (hprod.trans_eq ?_)
    dsimp only [B]
    rw [show 4 * ((k : ℝ) + 1) / (2 * l * r) =
      (2 * ((k : ℝ) + 1) / l) / r by field_simp; ring]
    rw [show ((m + k : ℕ) : ℝ) * (H + 4) =
      ((m + k : ℕ) : ℝ) * H + 4 * ((m + k : ℕ) : ℝ) by ring,
      Real.exp_add, div_pow, pow_add]
    field_simp
    ring
  have hsum := measureReal_biUnion_finset_le (μ := gL.e6) T E
  rw [← hcover] at hsum
  refine hsum.trans ((Finset.sum_le_sum (fun z _ => hlocal z)).trans ?_)
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hcard : (T.card : ℝ) ≤
      (⌈(12 / l) ^ (m + k) * Real.exp (6 * ((m + k : ℕ) : ℝ))⌉₊ : ℝ) :=
    by exact_mod_cast nOe.trans c7n
  refine (mul_le_mul_of_nonneg_right hcard (mul_nonneg hB (pow_nonneg hr.le m))).trans_eq ?_
  dsimp only [PoincareMT.RiemannianMetric.eHo, B, l]
  ring
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.agK
open aO.Dirichlet
open Poincare.Analysis.Sobolev
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
private abbrev acT : Set Plane := {x | 0 < x 0}
private theorem ulC {x : Plane} (hx : x 0 = 0) : x ∈ closure acT := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let y : Plane := x + (ε / 2) • EuclideanSpace.single (0 : Fin 2) 1
  refine ⟨y, ?_, ?_⟩
  · change 0 < (x + (ε / 2) • EuclideanSpace.single (0 : Fin 2) 1 : Plane) 0
    simpa [hx] using half_pos hε
  · change dist x (x + (ε / 2) • EuclideanSpace.single (0 : Fin 2) 1) < ε
    rw [dist_self_add_right, norm_smul]
    simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    linarith
theorem ulD
    {u v : Plane → ℝ} (huc : HasCompactSupport u)
    (hu0 : Weak.aLR 2 u acT) (hv : ContDiff ℝ ∞ v)
    (hvc : HasCompactSupport v) (huv : u =ᵐ[volume.restrict acT] v)
    {x : Plane} (hx : x 0 = 0) : v x = 0 := by
  have hH : IsOpen acT := aPG.ayw
  have hv3 : Euclidean.ac4 3 2 v acT :=
    (Euclidean.enY isOpen_univ hv hvc (subset_univ _)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) 3).mono_set (by norm_num) hH (subset_univ _)
  have hu3 : Euclidean.ac4 3 2 u acT :=
    (Euclidean.bu0 (by norm_num) hH huv).mpr hv3
  obtain ⟨F, hF, hFu, hzero⟩ := dyO.jna huc hu0 hu3
  have heq : EqOn v F acT := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hH hv.continuous.continuousOn hF.continuousOn
    filter_upwards [huv, ae_restrict_of_ae hFu, ae_restrict_mem hH.measurableSet]
      with y hyv hyF hy
    rw [indicator_of_mem (show y ∈ acT from hy)] at hyF
    exact hyv.symm.trans hyF
  have k8u := heq.closure hv.continuous hF (ulC hx)
  exact k8u.trans (hzero x hx.le)
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem owy (w : aeI D aaP)
    {V : Plane → ℝ} (hV : Qn (𝓡 2) 𝓘(ℝ, ℝ) ∞ V)
    (hwV : (toL2 D aaP w : Plane → ℝ) =ᵐ[g.e6.restrict aaP] V)
    {a : Plane} (ha : ‖a‖ = 1 ∨ ‖a‖ = 2) : V a = 0 := by
  obtain ⟨e, hae, he, hei, hzero, hflat⟩ := uln ha
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 2) a).mem_iff.mp
    (e.open_target.mem_nhds hae)
  let U := azX e (fun y => b y * toL2 D aaP w y)
  let Q := azX e (fun y => b y * V y)
  have hUc : HasCompactSupport U := dN8 e
    b.hasCompactSupport.mul_right (tsupport_mul_subset_left.trans hb)
  have hQc : HasCompactSupport Q := dN8 e
    b.hasCompactSupport.mul_right (tsupport_mul_subset_left.trans hb)
  have hQs : ContDiff ℝ ∞ Q := eo5 e he (b.contMDiff.mul hV)
    b.hasCompactSupport.mul_right (tsupport_mul_subset_left.trans hb)
  have hU0 : Weak.aLR 2 U acT :=
    Boundary.fGM e he hei b b.contMDiff b.hasCompactSupport hb hflat w
  let K := e.symm '' tsupport (b : Plane → ℝ)
  have hK : Qi K := b.hasCompactSupport.isCompact.image_of_continuousOn
    (e.symm.continuousOn.mono hb)
  have hKs : K ⊆ e.source := by
    rintro z ⟨y, hy, rfl⟩
    exact e.map_target (hb hy)
  have ahv : aaP.indicator (toL2 D aaP w : Plane → ℝ)
      =ᵐ[g.e6] aaP.indicator V := by
    filter_upwards [(ae_restrict_iff' a5t.measurableSet).mp hwV] with y hy
    by_cases hya : y ∈ aaP
    · simp only [indicator_of_mem hya, hy hya]
    · simp only [indicator_of_notMem hya]
  have hcomp := (ae_restrict_iff' hK.measurableSet).mp
    (g.e9T e he hei hK hKs ahv)
  have hUQ : U =ᵐ[volume.restrict acT] Q := by
    filter_upwards [ae_restrict_of_ae hcomp,
      ae_restrict_mem
        (show IsOpen acT from aPG.ayw).measurableSet]
      with z hz hzH
    by_cases hzs : z ∈ e.source
    · simp only [U, Q, b9z e _ hzs]
      by_cases hzb : b (e z) = 0
      · simp only [hzb, zero_mul]
      · have hzK : z ∈ K :=
          ⟨e z, subset_tsupport (b : Plane → ℝ) hzb, e.left_inv hzs⟩
        have hza := (hflat z hzs).mpr hzH
        have h := hz hzK
        simp only [indicator_of_mem hza] at h
        rw [h]
    · simp only [U, Q, azX, indicator_of_notMem hzs]
  have hQzero := ulD hUc hU0 hQs hQc hUQ hzero
  change azX e (fun y => b y * V y) (e.symm a) = 0 at hQzero
  rw [b9z e _ (e.map_target hae), e.right_inv hae, b.eq_one, one_mul] at hQzero
  exact hQzero
end PoincareMT.agK
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem k70 (g : RiemannianMetric 2 Plane) (p : Plane) :
    ∃ (e : OpenPartialHomeomorph Plane Plane) (a : Plane) (lambda : Plane → ℝ),
      a ∈ e.source ∧ e a = p ∧
      Qg (𝓡 2) (𝓡 2) ∞ e e.source ∧
      Qg (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
      ContDiffOn ℝ ∞ lambda e.source ∧
      (∀ x ∈ e.source, 0 < lambda x) ∧
      ∀ x ∈ e.source, ∀ v w : Plane,
        g.c7 e x v w = lambda x * inner ℝ v w := by
  obtain ⟨f, r, h, Dh, hr, hf0, hf, hfi, d7, ai3⟩ :=
    ujh g p
  have hzero : (0 : Plane) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  obtain ⟨c, hc0, dMU, bK1, hcs, fao⟩ :=
    q6.nUO f Metric.isOpen_ball hf hfi hzero
  obtain ⟨d, hd0, enW, hds, hdis, g7e⟩ :=
    q6.nUP h Dh Metric.isOpen_ball
      ((convex_ball (0 : Plane) r).starConvex hzero) hzero (fun x hx => ai3 x hx 0)
  let e : OpenPartialHomeomorph Plane Plane := d.symm.trans c
  let P : Plane → ℝ := fun x => q6.dkl h Dh x 0
  let lambda : Plane → ℝ := fun x => (P (d.symm x))⁻¹
  have he0 : d 0 ∈ e.source := by
    refine ⟨d.map_source hd0, ?_⟩
    change d.symm (d 0) ∈ c.source
    rwa [d.left_inv hd0]
  have hP : ContDiff ℝ ∞ P := by
    apply (show Plane →L[ℝ] ℝ from EuclideanSpace.proj 0).contDiff.comp
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact Dh.fDI
      (show Plane →L[ℝ] ℝ from EuclideanSpace.proj 0).contDiff.contDiffAt
  have hPpos (x : Plane) : 0 < P x := q6.jh0 h Dh x
  refine ⟨e, d 0, lambda, he0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change c (d.symm (d 0)) = p
    rw [d.left_inv hd0, bK1 hc0, hf0]
  · change ContMDiffOn (𝓡 2) (𝓡 2) ∞ (c ∘ d.symm) e.source
    exact hcs.comp ((contMDiffOn_iff_contDiffOn.mpr hdis).mono (fun _ hx => hx.1))
      (fun _ hx => hx.2)
  · change ContMDiffOn (𝓡 2) (𝓡 2) ∞ (d ∘ c.symm) e.target
    exact (contMDiff_iff_contDiff.mpr hds).comp_contMDiffOn
      (fao.mono (fun _ hx => hx.1))
  · intro x hx
    apply ContDiffAt.contDiffWithinAt
    exact (hP.contDiffAt.comp x (hdis.contDiffAt (d.open_target.mem_nhds hx.1))).inv
      (hPpos (d.symm x)).ne'
  · intro x _
    exact inv_pos.mpr (hPpos (d.symm x))
  · intro x hx v w
    have hz := enW (d.map_target hx.1)
    have hfd := (hf.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
    have hdi := (hdis.contDiffAt (d.open_target.mem_nhds hx.1)).differentiableAt (by simp)
    have heq : f ∘ d.symm =ᶠ[𝓝 x] (e : Plane → Plane) := by
      filter_upwards [e.open_source.mem_nhds hx] with y hy
      exact (bK1 hy.2).symm
    rw [← g.c7r hfd hdi heq v w,
      ← d7 (d.symm x) hz]
    change h.inner (d.symm x) (fderiv ℝ d.symm x v) (fderiv ℝ d.symm x w) = _
    obtain ⟨hInv, aMg⟩ := g7e (d.symm x) (d.map_target hx.1)
    rw [aMg]
    obtain ⟨L, hL⟩ := hInv
    have hdL : HasFDerivAt d (L : Plane →L[ℝ] Plane) (d.symm x) := by
      rw [hL]
      exact (hds.differentiable (by simp) _).hasFDerivAt
    rw [(d.hasFDerivAt_symm hx.1 hdL).fderiv, ← hL]
    simp only [ContinuousLinearEquiv.coe_coe, L.apply_symm_apply]
    rfl
end PoincareMT.agK
end
end
section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT
private theorem eM3 {X V W : Type*} [Qf X]
    [Ql V] [Qr ℝ V] [Ql W] [Qr ℝ W]
    {mu : Measure X} {A : X → V →L[ℝ] W} {v : X → V}
    (hA : AEStronglyMeasurable A mu) (hv : AEStronglyMeasurable v mu) :
    AEStronglyMeasurable (fun x => A x (v x)) mu :=
  (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hA.prodMk hv)
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local instance ae00 :
    Ql (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance ae01 :
    Qr ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance ae02 :
    Ql (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance ae03 :
    Qr ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
set_option maxHeartbeats 1600000 in
theorem um5
    (g : RiemannianMetric n M) (b : M)
    (u phi V D : aW → E) (hu : Continuous u) (jw : Continuous phi) (hD : Continuous D)
    (a : aW) (R : ℝ) (hV : MemLp V 2 (volume.restrict (ball a R)))
    {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 n) b).target)
    {delta : ℝ} (hdelta : 0 < delta)
    (hrange : ∀ t : ℝ, |t| < delta → ∀ p ∈ closedBall a R, u p + t • phi p ∈ K) :
    let G := g.c7 (extChartAt (𝓡 n) b).symm
    let J := fun (t : ℝ) (p : aW) =>
      G (u p + t • phi p) (V p + t • D p) (V p + t • D p)
    let rate := fun p => fderiv ℝ G (u p) (phi p) (V p) (V p) +
      G (u p) (D p) (V p) + G (u p) (V p) (D p)
    IntegrableOn rate (ball a R) ∧
      HasDerivAt (fun t : ℝ => ∫ p in ball a R, J t p) (∫ p in ball a R, rate p) 0 := by
  let mu := volume.restrict (ball a R)
  let G := g.c7 (extChartAt (𝓡 n) b).symm
  let U := fun (t : ℝ) (p : aW) => u p + t • phi p
  let W := fun (t : ℝ) (p : aW) => V p + t • D p
  let J := fun (t : ℝ) (p : aW) => G (U t p) (W t p) (W t p)
  let dJ := fun (t : ℝ) (p : aW) =>
    fderiv ℝ G (U t p) (phi p) (W t p) (W t p) +
      G (U t p) (D p) (W t p) + G (U t p) (W t p) (D p)
  let A := fun p : aW => 1 + ‖V p‖
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hGB : ContinuousOn G K := (g.apf b).continuousOn.mono hKt
  have hGD : ContinuousOn (fderiv ℝ G) K :=
    ((g.apf b).continuousOn_fderiv_of_isOpen
      (isOpen_extChartAt_target b) (by simp)).mono hKt
  obtain ⟨C0, hC0⟩ := hK.bddAbove_image
    ((continuous_norm.comp_continuousOn hGB).add (continuous_norm.comp_continuousOn hGD))
  let C := max C0 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcoeff (y : E) (hy : y ∈ K) : ‖G y‖ ≤ C ∧ ‖fderiv ℝ G y‖ ≤ C := by
    have hh := (hC0 (mem_image_of_mem _ hy)).trans (le_max_left C0 1)
    exact ⟨le_trans (le_add_of_nonneg_right (norm_nonneg _)) hh,
      le_trans (le_add_of_nonneg_left (norm_nonneg _)) hh⟩
  obtain ⟨P0, hP0⟩ := (isCompact_closedBall a R).bddAbove_image
    (jw.norm.add hD.norm).continuousOn
  let P := max P0 1
  have hP : 0 < P := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have af3 (p : aW) (hp : p ∈ closedBall a R) : ‖phi p‖ ≤ P ∧ ‖D p‖ ≤ P := by
    have hh := (hP0 (mem_image_of_mem _ hp)).trans (le_max_left P0 1)
    exact ⟨le_trans (le_add_of_nonneg_right (norm_nonneg _)) hh,
      le_trans (le_add_of_nonneg_left (norm_nonneg _)) hh⟩
  have hA : MemLp A 2 mu := (memLp_const (1 : ℝ)).add hV.norm
  have hA2 : Integrable (fun p => A p ^ 2) mu := by
    simpa only [pow_two] using memLp_one_iff_integrable.mp (hA.mul' hA)
  let bound := fun p => (3 * C * P * (1 + P) ^ 2) * A p ^ 2
  have dNt : Integrable bound mu := hA2.const_mul _
  have hzero : |(0 : ℝ)| < delta := by simpa using hdelta
  have hU (t : ℝ) : Continuous (U t) := hu.add (jw.const_smul t)
  have hW (t : ℝ) : AEStronglyMeasurable (W t) mu :=
    hV.aestronglyMeasurable.add (hD.const_smul t).aestronglyMeasurable
  have hGm (t : ℝ) (ht : |t| < delta) :
      AEStronglyMeasurable (fun p => G (U t p)) mu ∧
        AEStronglyMeasurable (fun p => fderiv ℝ G (U t p)) mu := by
    have hmap : MapsTo (U t) (ball a R) K := fun p hp => hrange t ht p (ball_subset_closedBall hp)
    exact ⟨(hGB.comp (hU t).continuousOn hmap).aestronglyMeasurable measurableSet_ball,
      (hGD.comp (hU t).continuousOn hmap).aestronglyMeasurable measurableSet_ball⟩
  have hJm (t : ℝ) (ht : |t| < delta) : AEStronglyMeasurable (J t) mu :=
    eM3 (eM3 (hGm t ht).1 (hW t)) (hW t)
  have um6 : AEStronglyMeasurable (dJ 0) mu :=
    ((eM3 (eM3
      (eM3 (hGm 0 hzero).2 jw.aestronglyMeasurable) (hW 0)) (hW 0)).add
        (eM3 (eM3
          (hGm 0 hzero).1 hD.aestronglyMeasurable) (hW 0))).add
      (eM3 (eM3
        (hGm 0 hzero).1 (hW 0)) hD.aestronglyMeasurable)
  have hJ0 : Integrable (J 0) mu := by
    apply (hA2.const_mul C).mono' (hJm 0 hzero)
    filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
    have hc := (hcoeff (U 0 p) (hrange 0 hzero p (ball_subset_closedBall hp))).1
    simp only [U, zero_smul, add_zero] at hc
    change ‖G (U 0 p) (W 0 p) (W 0 p)‖ ≤ C * A p ^ 2
    simp only [U, W, zero_smul, add_zero]
    calc
      _ ≤ ‖G (u p)‖ * ‖V p‖ * ‖V p‖ := (G (u p)).le_opNorm₂ _ _
      _ ≤ C * A p * A p := by gcongr <;> first | exact hc | exact le_add_of_nonneg_left zero_le_one
      _ = _ := by ring
  have hdiff : ∀ᵐ p ∂mu, ∀ t ∈ ball (0 : ℝ) (min delta 1),
      HasDerivAt (fun s => J s p) (dJ t p) t := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with p hp t ht
    have ht' : |t| < delta := lt_of_lt_of_le
      (by simpa only [mem_ball, Real.dist_eq, sub_zero] using ht) (min_le_left _ _)
    have htarget := hKt (hrange t ht' p (ball_subset_closedBall hp))
    have hu' : HasDerivAt (fun s : ℝ => U s p) (phi p) t := by
      simpa [U] using ((hasDerivAt_id t).smul_const (phi p)).const_add (u p)
    have hw' : HasDerivAt (fun s : ℝ => W s p) (D p) t := by
      simpa [W] using ((hasDerivAt_id t).smul_const (D p)).const_add (V p)
    have hg := ((g.apf b).contDiffAt
      ((isOpen_extChartAt_target b).mem_nhds htarget)).differentiableAt (by simp)
    have hh := ((hg.hasFDerivAt.comp_hasDerivAt (l := G)
      (f := fun s : ℝ => U s p) t hu').clm_apply hw').clm_apply hw'
    simpa only [J, dJ, Function.comp_apply, add_apply] using hh
  have hbound : ∀ᵐ p ∂mu, ∀ t ∈ ball (0 : ℝ) (min delta 1), ‖dJ t p‖ ≤ bound p := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with p hp t ht
    have ht0 : |t| < min delta 1 := by simpa only [mem_ball, Real.dist_eq, sub_zero] using ht
    have ht' := lt_of_lt_of_le ht0 (min_le_left _ _)
    have ht1 : |t| ≤ 1 := (lt_of_lt_of_le ht0 (min_le_right _ _)).le
    have hc := hcoeff (U t p) (hrange t ht' p (ball_subset_closedBall hp))
    have htp := af3 p (ball_subset_closedBall hp)
    have hA1 : 1 ≤ A p := le_add_of_nonneg_right (norm_nonneg _)
    have hv : ‖W t p‖ ≤ (1 + P) * A p := by
      have h0 := norm_add_le (V p) (t • D p)
      rw [norm_smul, Real.norm_eq_abs] at h0
      have h1 := mul_le_mul ht1 htp.2 (norm_nonneg _) zero_le_one
      dsimp only [W, A]
      nlinarith [norm_nonneg (V p), hP]
    have hm : ‖fderiv ℝ G (U t p) (phi p) (W t p) (W t p)‖ ≤
        C * P * ((1 + P) * A p) ^ 2 := by
      calc
        _ ≤ ‖fderiv ℝ G (U t p) (phi p)‖ * ‖W t p‖ * ‖W t p‖ :=
          (fderiv ℝ G (U t p) (phi p)).le_opNorm₂ _ _
        _ ≤ (‖fderiv ℝ G (U t p)‖ * ‖phi p‖) * ‖W t p‖ * ‖W t p‖ := by
          gcongr
          exact (fderiv ℝ G (U t p)).le_opNorm _
        _ ≤ C * P * ((1 + P) * A p) * ((1 + P) * A p) := by
          gcongr <;> first | exact hc.2 | exact htp.1
        _ = _ := by ring
    have hl : ‖G (U t p) (D p) (W t p)‖ ≤ C * P * ((1 + P) * A p) := by
      exact ((G (U t p)).le_opNorm₂ _ _).trans (by gcongr <;> first | exact hc.1 | exact htp.2)
    have hr : ‖G (U t p) (W t p) (D p)‖ ≤ C * P * ((1 + P) * A p) := by
      have h := ((G (U t p)).le_opNorm₂ (W t p) (D p)).trans
        (show ‖G (U t p)‖ * ‖W t p‖ * ‖D p‖ ≤ C * ((1 + P) * A p) * P from by
          gcongr <;> first | exact hc.1 | exact hv | exact htp.2)
      exact h.trans_eq (by ring)
    have ha : 1 ≤ (1 + P) * A p := by nlinarith
    have hsq : (1 + P) * A p ≤ ((1 + P) * A p) ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ C * P by positivity)
    have hsum := (norm_add_le
      (fderiv ℝ G (U t p) (phi p) (W t p) (W t p) + G (U t p) (D p) (W t p))
      (G (U t p) (W t p) (D p))).trans
        (add_le_add (norm_add_le _ _) le_rfl)
    dsimp only [dJ, bound]
    nlinarith
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds (0 : ℝ) (lt_min hdelta zero_lt_one))
    (Filter.mem_of_superset (ball_mem_nhds (0 : ℝ) hdelta)
      (fun t ht => hJm t (by simpa only [mem_ball, Real.dist_eq, sub_zero] using ht)))
    hJ0 um6 hbound dNt hdiff
  simpa only [J, dJ, U, W, zero_smul, add_zero, IntegrableOn, mu] using hh
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
theorem od2
    {M : Type u} [Qb M] [T2Space M]
    [Qd lQ M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (hcompact : Qi (univ : Set M))
    {Lambda epsilon : ℝ} (aA9 : 0 ≤ Lambda) (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ ad9 agM : yW (M := M),
      a9Q ad9 → a9Q agM →
      (∀ z : q9, g.edist (agM z) (ad9 z) < ENNReal.ofReal delta) →
      ayZ g agM + ayZ g ad9 ≤ Lambda →
      |als g agM - als g ad9| < epsilon := by
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  let : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact lQ M
  have hh : 0 < epsilon / 2 := half_pos hepsilon
  obtain ⟨delta, hdelta, ad6⟩ :=
    nRl g hcompact aA9 hh
  refine ⟨delta, hdelta, ?_⟩
  intro ad9 agM tCX tCY lZ uj
  obtain ⟨D0, hD0, tCZ⟩ :=
    jgE g ad9 tCX (epsilon / 2) hh
  obtain ⟨D1, hD1, tC0⟩ :=
    jgE g agM tCY (epsilon / 2) hh
  obtain ⟨E1, _, hE1⟩ := ad6 ad9 agM lZ uj D0 hD0
  have ano (z : q9) :
      g.edist (ad9 z) (agM z) < ENNReal.ofReal delta := by
    let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have hsymm : g.edist (ad9 z) (agM z) = g.edist (agM z) (ad9 z) :=
      Manifold.riemannianEDist_comm
    rw [hsymm]
    exact lZ z
  obtain ⟨E0, _, hE0⟩ := ad6 agM ad9 ano
    (by simpa only [add_comm] using uj) D1 hD1
  have j4 := dMF g agM E1
  have jG := dMF g ad9 E0
  rw [abs_lt]
  constructor <;> linarith only [j4, jG, tCZ, tC0, hE0, hE1]
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology NNReal
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space dVF
theorem yEo
    {n : ℕ} (C : d5.{0} n) {a b c d : ℝ}
    (F : ℕ → anZ n a b C) (H : ℕ → anZ n c d C)
    (G : adL ⟨fun _ ↦ C, F⟩)
    (L : adL ⟨fun _ ↦ C, H⟩)
    (aBC : a < 0 ∧ 0 < b) (aET : c < 0 ∧ 0 < d)
    (azO : G.f9.aio (G.m4.w9 0))
    (aHw : L.f9.aio (L.m4.w9 0))
    (hsource : ∀ k r, (F (G.subsequence k)).awj 0 r =
      (H (L.subsequence k)).awj 0 r)
    (d7 : ∀ k,
      (F (G.subsequence k)).w9 0 = (H (L.subsequence k)).w9 0) :
    letI := (L.m4.w9 0).toMetricSpace
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ f : G.f9.carrier → L.f9.carrier,
      Continuous f ∧ ∀ K : Set G.f9.carrier, IsCompact K →
        TendstoUniformlyOn (fun k x ↦ ((L.embedding (σ k)).inverse
          (0, ((G.embedding (σ k)).toFun (0, x)).2)).2) f atTop K := by
  let := (L.m4.w9 0).toMetricSpace
  let := (G.m4.w9 0).toMetricSpace
  let Q (i : ℕ) := closure (G.exhaustion i)
  have hQ (i : ℕ) : IsCompact (Q i) := G.aWt i
  have hbound (i : ℕ) : ∃ r : ℝ, 0 < r ∧ Q i ⊆ G.m4.awj 0 r := by
    obtain ⟨r, hr⟩ := (hQ i).isBounded.subset_ball G.m4.base
    have hbase : G.m4.base ∈ Q i := subset_closure (G.a1H i)
    have hrpos : 0 < r := by simpa only [Metric.mem_ball, dist_self] using hr hbase
    refine ⟨r, hrpos, ?_⟩
    change Q i ⊆ (G.m4.w9 0).ball G.m4.base r
    rw [← (G.m4.w9 0).toMetricSpace_ball]
    exact hr
  choose r hr hQr using hbound
  obtain ⟨σ, hσ, f, hf, hconv⟩ := yEh C F H G L
    aBC aET azO aHw hsource d7 Q hQ r hr hQr
  refine ⟨σ, hσ, ?_⟩
  apply yEq _ Q _ _ f hf hconv
  · intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, G.exhaustion i by
      rw [G.aR6]
      exact mem_univ x)
    exact ⟨i, Filter.mem_of_superset ((G.ae9 i).mem_nhds hi) subset_closure⟩
  · intro K hK
    obtain ⟨i, hi⟩ := G.aoZ hK
    exact ⟨i, hi.trans subset_closure⟩
end PoincareMT.adL
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qf M] [Qk M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qj M]
  {K : oz n M} {S : afq K}
theorem yCD
    (G : ahf S) (P : agf K) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ l : G.limit.carrier.carrier × ℝ → ℝ,
      Qm l (univ ×ˢ Ioi (0 : ℝ)) ∧
      TendstoLocallyUniformlyOn (fun k z => G.aA5 (σ k) z.1 z.2)
        l atTop (univ ×ˢ Ioi (0 : ℝ)) := by
  obtain ⟨b, d, hd⟩ := G.limit.carrier.yCE
  obtain ⟨σ, hσ, f, hf, hlim⟩ := G.yCF P
    (fun i => (d i).center) (fun i => (d i).coordinate) (fun i => (d i).radius)
    (fun i => (d i).lower) (fun i => (d i).upper) (fun i => (d i).radius_pos)
    (fun i => ((d i).afN ⟨le_rfl, (d i).lower_lt_upper.le⟩).1)
    (fun i => (d i).lower_lt_upper.le) (fun i => (d i).eWK)
  obtain ⟨l, hl, hconv⟩ :=
    G.limit.carrier.yCG
      b d hd (fun k z => G.aA5 (σ k) z.1 z.2) f hf hlim
  exact ⟨σ, hσ, l, hl, hconv⟩
end PoincareMT.ahf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Manifold ContDiff Topology NNReal
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qf M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qj M]
  {K : oz n M} {S : afq K}
theorem gK3 (G : ahf S)
    (k : ℕ) (q : G.limit.carrier.carrier)
    (hk : a9r k ∈ 𝓝 (-1 : ℝ)) (τ : ℝ) :
    (fun x => aat K.flow 0 S.reference (G.aBJ k q x)
      (S.scale (G.subsequence k) * τ)) =
    (fun x => G.aA5 k
      ((chartAt (Qa ℝ (Fin n)) q).symm x) τ) := by
  funext x
  rw [G.eWH k q hk]
  rfl
theorem iCl
    (G : ahf S) (P : agf K)
    (q : G.limit.carrier.carrier) {a : Qa ℝ (Fin n)} {r τ : ℝ}
    (hr : 0 < r) (hτ : 0 < τ)
    (lC : Metric.closedBall a (2 * r) ⊆ (chartAt (Qa ℝ (Fin n)) q).target) :
    ∃ L : ℝ≥0, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
      LipschitzOnWith L (fun x => G.aA5 k
        ((chartAt (Qa ℝ (Fin n)) q).symm x) τ) (Metric.ball a r) ∧
      Metric.closedBall a r ⊆ (G.aBJ k q).source ∧
      (∀ x ∈ Metric.ball a r,
        |(S.rescaling (G.subsequence k)).fpo
          S.reference τ (G.aBJ k q) x| ≤ C) ∧
      (∀ i x, x ∈ Metric.ball a r →
        |(S.rescaling (G.subsequence k)).eWI
          S.reference τ (G.aBJ k q) i x| ≤ C) := by
  have cQ : Metric.closedBall a r ⊆ (chartAt (Qa ℝ (Fin n)) q).target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans lC
  obtain ⟨L, B, hB, zO⟩ := G.eWF
    P q hr hτ (le_refl τ) lC
  obtain ⟨D, hD, hbounds⟩ := G.jZX
    q (isCompact_closedBall a r) cQ hτ
  let C := ((B + (n : ℝ) / 2) / τ) * D + (n : ℝ) * D * L
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨L, C, hC, ?_⟩
  filter_upwards [zO, hbounds, G.eWG
    q (isCompact_closedBall a r) cQ,
    bq5 (by norm_num : (-1 : ℝ) < 0)]
    with k p4o hkB yBm hk₀
  have hlip : LipschitzOnWith L (fun x => G.aA5 k
      ((chartAt (Qa ℝ (Fin n)) q).symm x) τ) (Metric.ball a r) := by
    simpa only [mul_one, Function.comp_def] using p4o.1.comp
      (LipschitzWith.prodMk_right τ).lipschitzOnWith
      (fun x hx => ⟨Metric.ball_subset_closedBall hx, le_rfl, le_rfl⟩)
  have hfun := G.gK3 k q hk₀ τ
  have h6A : LipschitzOnWith L (fun x => aat K.flow 0 S.reference
      (G.aBJ k q x) (S.scale (G.subsequence k) * τ)) (Metric.ball a r) :=
    hfun ▸ hlip
  refine ⟨hlip, yBm, ?_, ?_⟩
  · intro x hx
    have hval := p4o.2 (x, τ) ⟨Metric.ball_subset_closedBall hx, le_rfl, le_rfl⟩
    rw [← congrFun hfun x] at hval
    have h := (S.rescaling (G.subsequence k)).yBj
      S.reference hτ (G.aBJ k q) hval.1 hval.2
      (hkB x (Metric.ball_subset_closedBall hx)).1
    exact h.trans (le_add_of_nonneg_right (by positivity))
  · intro i x hx
    have h := (S.rescaling (G.subsequence k)).yBi
      S.reference τ (G.aBJ k q) Metric.isOpen_ball h6A hD
      (fun y hy => (hkB y (Metric.ball_subset_closedBall hy)).2) hx i
    exact h.trans (le_add_of_nonneg_left (by positivity))
end PoincareMT.ahf
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.agf
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qf M] [Qk M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qj M] {K : oz n M}
theorem yCT
    (P : agf K) (p : M)
    {τ L B scale c : ℝ} {γ : ℝ → M} {I : Set ℝ}
    (hτ : 0 < τ) (hI : IsOpen I) (hsub : Icc 0 L ⊆ I)
    (ow : (K.flow.metric (0 - τ)).og γ I)
    (hL : 0 ≤ L) (hc : 0 < c)
    (oM : ∀ s ∈ Icc 0 L, (K.flow.metric (0 - τ)).cV (γ s)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) = c)
    (hmin : (K.flow.metric (0 - τ)).edist (γ 0) (γ L) = ENNReal.ofReal (L * c))
    (jg : 0 < scale)
    (hleft : aat K.flow 0 p (γ 0) τ ≤ B)
    (hright : aat K.flow 0 p (γ L) τ ≤ B) :
    (∫ s in (0 : ℝ)..L, (K.flow.connection (0 - τ)).e4 (γ s)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) / c) ≤
      2 * (n : ℝ) * scale + 24 * B / (τ * scale) +
        576 / (τ ^ 2 * scale ^ 3) := by
  let g := K.flow.metric (0 - τ)
  have hB : 0 ≤ B := (P.cTU p (γ 0) τ hτ).le.trans hleft
  have hγ : Qg 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I := fun s hs =>
    (Conjugate.Realization.aVh ow hs).contMDiffWithinAt
  have hdist (a b : ℝ) (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) (hab : a ≤ b) :
      (g.edist (γ a) (γ b)).toReal ≤ (b - a) * c := by
    apply (g.toReal_edist_le_integral_speed hab hI
      (fun s hs => hsub ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩) hγ).trans_eq
    calc
      _ = ∫ _s in a..b, c := intervalIntegral.integral_congr (fun s hs =>
        oM s ⟨ha.1.trans (uIcc_of_le hab ▸ hs).1, (uIcc_of_le hab ▸ hs).2.trans hb.2⟩)
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]
  have hsq (s : ℝ) (hs : s ∈ Icc 0 L) : g.inner (γ s)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) = c ^ 2 := by
    have h := congrArg (fun a : ℝ => a ^ 2) (oM s hs)
    dsimp only [RiemannianMetric.cV] at h
    rw [Real.sq_sqrt] at h
    · exact h
    · by_cases hv : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1 = 0
      · simp [hv]
      · exact (g.pos _ _ hv).le
  have awc (x : M) (s : ℝ) (r : ℝ) (hs : s ∈ Icc 0 L)
      (hx : aat K.flow 0 p x τ ≤ B)
      (hd : (g.edist x (γ s)).toReal ≤ r) :
      (K.flow.connection (0 - τ)).e4 (γ s)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) ≤
        (6 * B / τ + (72 / τ ^ 2) * r ^ 2) * c ^ 2 := by
    have h := P.yCK p x (γ s) hτ
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
    change _ ≤ _ * g.inner _ _ _ at h
    rw [hsq s hs] at h
    apply h.trans
    have hd2 := sq_le_sq₀ ENNReal.toReal_nonneg (ENNReal.toReal_nonneg.trans hd) |>.mpr hd
    have hval := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 6 / τ)
    have hrad := mul_le_mul_of_nonneg_left hd2 (by positivity : 0 ≤ 72 / τ ^ 2)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg c)
    convert! add_le_add hval hrad using 1 <;> ring
  have h := (K.flow.connection (0 - τ)).woH
    hI hsub ow hL hc oM hmin (A := 6 * B / τ) (B := 72 / τ ^ 2)
    (by positivity) (by positivity) jg
    (fun s hs => awc (γ 0) s (s * c) hs hleft (by
      simpa only [sub_zero] using hdist 0 s ⟨le_rfl, hL⟩ hs hs.1))
    (fun s hs => awc (γ L) s ((L - s) * c) hs hright (by
      let := g.toMetricSpace
      change dist (γ L) (γ s) ≤ _
      rw [dist_comm]
      exact hdist s L hs ⟨hL, le_rfl⟩ hs.2))
  convert! h using 1
  ring
end PoincareMT.agf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem yCh
    (D : aO g)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M)
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    (hOc : IsCompact (closure O)) (hOs : closure O ⊆ e.source)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0}
    (hu : LipschitzOnWith L u (closure O)) (τ : ℝ)
    (hHJ : ∀ᵐ x ∂volume.restrict O,
      2 * v x + fderiv ℝ u x ((g.c7 e x).inverse (fderiv ℝ u x)) -
        D.aF (e x) + u x / τ = 0)
    (aaj : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ O → (∀ x, 0 ≤ ψ x) →
      (∫ x in O, (ψ x *
        (-fderiv ℝ u x ((g.c7 e x).inverse (fderiv ℝ u x)) +
          D.aF (e x) + (u x - (n : ℝ)) / τ) -
        2 * fderiv ℝ ψ x ((g.c7 e x).inverse (fderiv ℝ u x))) *
        g.zR e x) ≤ 0)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφO : tsupport φ ⊆ O) (hφ0 : ∀ x, 0 ≤ φ x) :
    let B := fun x => g.zR e x * Real.exp (-u x) *
      ((-v x + D.aF (e x) - (n : ℝ) / (2 * τ)) * φ x -
        fderiv ℝ φ x ((g.c7 e x).inverse (fderiv ℝ u x)))
    IntegrableOn B O ∧ (∫ x in O, B x) ≤ 0 := by
  obtain ⟨hi, hw⟩ := D.yCm
    e he hei hO hOc hOs hu τ aaj hφ hφc hφO hφ0
  have heq : (fun x => g.zR e x * Real.exp (-u x) *
      (φ x * (fderiv ℝ u x ((g.c7 e x).inverse (fderiv ℝ u x)) +
        D.aF (e x) + (u x - (n : ℝ)) / τ) / 2 -
        fderiv ℝ φ x ((g.c7 e x).inverse (fderiv ℝ u x))))
      =ᵐ[volume.restrict O]
      (fun x => g.zR e x * Real.exp (-u x) *
        ((-v x + D.aF (e x) - (n : ℝ) / (2 * τ)) * φ x -
          fderiv ℝ φ x ((g.c7 e x).inverse (fderiv ℝ u x)))) := by
    filter_upwards [hHJ] with x hx
    congr 2
    linear_combination (φ x / 2) * hx
  exact ⟨hi.congr heq, (integral_congr_ae heq) ▸ hw⟩
end PoincareMT.aO
end
end
section
open Set Metric
open scoped Topology Manifold ContDiff ENNReal
namespace PoincareMT.RiemannianMetric
open Poincare.Riemannian.ayY
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qj M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem p6n
    (g : RiemannianMetric n M) (hc : mC g)
    {C : Set M} (hC : IsClosed C) {x : M} (hx : x ∈ C) {r : ℝ} :
    (∀ y ∈ frontier C, r ≤ (g.edist x y).toReal) ↔
      (∀ y ∉ C, r ≤ (g.edist x y).toReal) := by
  constructor
  · intro cW
    by_cases hr : r ≤ 0
    · exact fun y _ => hr.trans ENNReal.toReal_nonneg
    have aga : x ∈ interior C := by
      by_contra hnot
      have h := cW x ⟨hC.closure_eq.symm ▸ hx, hnot⟩
      have hself : g.edist x x = 0 := by
        let : Qx M := g.toMetricSpace
        exact edist_self x
      rw [hself, ENNReal.toReal_zero] at h
      exact hr h
    exact fun y hy => g.to1 hc aga cW
      (fun aB5 => hy (interior_subset aB5))
  · intro hcompl y hy
    have hclosed : IsClosed {z | r ≤ (g.edist x z).toReal} :=
      isClosed_le continuous_const (g.aSv x)
    have hsub : Cᶜ ⊆ {z | r ≤ (g.edist x z).toReal} := hcompl
    have yHR : y ∈ closure Cᶜ := by
      rw [closure_compl]
      exact hy.2
    exact (closure_minimal hsub hclosed) yHR
end PoincareMT.RiemannianMetric
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.d9
theorem yIt
    {α W : ℝ} (hα : 0 < α) (hW : 0 ≤ W) :
    ∃ ε₀ > 0, ε₀ ≤ 1 / 4 ∧
      ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [T3Space M]
        [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        {g : RiemannianMetric 3 M} (hc : mC g) (N : d9 g),
        N.epsilon ≤ ε₀ → ∀ {x p : M}, x ∈ N.carrier →
        |(N.dD x).2| ≤ W →
        p ∉ N.cO '' (univ ×ˢ Icc (-N.epsilon⁻¹ / 2) (N.epsilon⁻¹ / 2)) →
        ∃ (L : ℝ) (γ : ℝ → M), 0 < L ∧ γ 0 = x ∧ γ L = p ∧
          g.og γ (Icc 0 L) ∧
          (∀ t ∈ Icc 0 L,
            g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) = 1) ∧
          (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
            g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) ∧
          ∃ T ∈ Ioc 0 L, N.scale / (100 * N.epsilon) < T ∧
            MapsTo γ (Icc 0 T) N.carrier ∧
            ∃ σ : ℝ, |σ| = 1 ∧
              σ * (N.dD (γ 0)).2 <
                σ * (N.dD (γ T)).2 ∧
              ∀ t ∈ Icc 0 T,
                let a : TangentSpace (𝓡 3) (γ t) := N.scale⁻¹ •
                  mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
                    N.cO (N.dD (γ t)) (0, 1)
                g.cV (γ t)
                  (σ • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1 - a) < α := by
  obtain ⟨ε₁, hε₁, aIm⟩ := pfX.{u} hα
  let ε₀ := min ε₁ (1 / (4 * (W + 1)))
  have bx1 : 0 < W + 1 := by linarith
  have aiw : 1 / (4 * (W + 1)) ≤ (1 / 4 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * (W + 1))).mpr
    nlinarith
  refine ⟨ε₀, lt_min hε₁ (by positivity), (min_le_right _ _).trans aiw, ?_⟩
  intro M _ _ _ _ _ _ _ _ g hc N hN x p hx mJ hp
  have aYS := N.epsilon_pos
  have afoG := N.iO
  have hεW : N.epsilon * (W + 1) ≤ 1 / 4 := by
    have hb := (le_div_iff₀ (by positivity : 0 < 4 * (W + 1))).mp
      (hN.trans (min_le_right _ _))
    nlinarith
  have hi : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have yIx : W < N.epsilon⁻¹ / 4 := by
    rw [inv_eq_one_div, div_div]
    apply (lt_div_iff₀ (by positivity : 0 < N.epsilon * 4)).mpr
    nlinarith [N.epsilon_pos]
  have fPK : x ∈ N.cO ''
      (univ ×ˢ Icc (-N.epsilon⁻¹ / 2) (N.epsilon⁻¹ / 2)) := by
    apply (N.bPx (by linarith) (by linarith)).mpr
    exact ⟨hx, by linarith [(abs_le.mp mJ).1], by linarith [(abs_le.mp mJ).2]⟩
  have hxp : x ≠ p := by
    intro heq
    exact hp (heq ▸ fPK)
  letI := g.toMetricSpace
  let L := (g.edist x p).toReal
  have hL : 0 < L := dist_pos.mpr hxp
  obtain ⟨γ, h0, dqS, hγ, oM, hmin⟩ :=
    g.cGa hc x p hL
  have hstart : γ 0 ∈ N.region (-N.epsilon⁻¹ / 2) (N.epsilon⁻¹ / 2) := by
    rw [h0]
    exact ⟨hx, by linarith [(abs_le.mp mJ).1], by linarith [(abs_le.mp mJ).2]⟩
  obtain ⟨T, hT, o7, yIy, _⟩ :=
    N.dCd hL.le (by linarith) (by linarith)
      hγ.contMDiffOn.continuousOn hstart (by simpa only [L, dqS] using hp)
  have hsub : Icc 0 T ⊆ Icc 0 L := fun _ ht => ⟨ht.1, ht.2.trans hT.2⟩
  have bqV : |(N.dD (γ T)).2| = N.epsilon⁻¹ / 2 := by
    rcases yIy with he | he
    · rw [he, abs_of_neg (by linarith)]
      ring
    · rw [he, abs_of_pos (by positivity)]
  have atN : N.scale / (100 * N.epsilon) < T := by
    have hroot : 1 / 2 ≤ Real.sqrt (1 - N.epsilon) := by
      have hs := Real.sq_sqrt (show 0 ≤ 1 - N.epsilon by linarith [N.aiJ])
      nlinarith [Real.sqrt_nonneg (1 - N.epsilon), N.aiJ]
    have xg : 0 < N.scale * Real.sqrt (1 - N.epsilon) := by
      exact mul_pos N.iO (Real.sqrt_pos.mpr (by linarith [N.aiJ]))
    have aWY := N.iok hT.1.le
      (fun t ht => hγ t (hsub ht)) o7 (fun t ht => oM t (hsub ht))
    have abK := (le_inv_mul_iff₀ xg).mp aWY
    have adp := abs_sub_abs_le_abs_sub
      (N.dD (γ T)).2 (N.dD (γ 0)).2
    rw [bqV, h0] at adp
    have hdiff : 1 / (4 * N.epsilon) ≤
        |(N.dD (γ T)).2 - (N.dD (γ 0)).2| := by
      rw [h0]
      have hid : 1 / (4 * N.epsilon) = N.epsilon⁻¹ / 4 := by ring
      rw [hid]
      linarith
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hroot N.iO.le) hdiff
      (by positivity) (by positivity : 0 ≤ N.scale * Real.sqrt (1 - N.epsilon))
    have heq : (N.scale * (1 / 2)) * (1 / (4 * N.epsilon)) =
        N.scale / (8 * N.epsilon) := by ring
    rw [heq] at hm
    have jG : N.scale / (8 * N.epsilon) ≤ T := hm.trans abK
    exact (div_lt_div_of_pos_left N.iO (by positivity)
      (by nlinarith [N.epsilon_pos])).trans_le jG
  have cHh : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      s ≤ t → ENNReal.ofReal (t - s) ≤ adk g N.carrier (γ s) (γ t) := by
    intro s hs t ht hst
    have hd := g.bqQ N.carrier (γ s) (γ t)
    rw [hmin s (hsub hs) t (hsub ht), abs_sub_comm s t,
      abs_of_nonneg (sub_nonneg.mpr hst)] at hd
    exact hd
  have hsign : ∃ σ : ℝ, |σ| = 1 ∧
      σ * (N.dD (γ 0)).2 < σ * (N.dD (γ T)).2 := by
    rcases (abs_eq (by positivity : (0 : ℝ) ≤ N.epsilon⁻¹ / 2)).mp bqV with he | he
    · refine ⟨1, by norm_num, ?_⟩
      simp only [one_mul, h0, he]
      linarith [(abs_le.mp mJ).2]
    · refine ⟨-1, by norm_num, ?_⟩
      simp only [neg_one_mul, h0, he]
      linarith [(abs_le.mp mJ).1]
  obtain ⟨σ, hσ, aAg⟩ := hsign
  refine ⟨L, γ, hL, h0, dqS, hγ, oM, hmin,
    T, hT, atN, o7, σ, hσ, aAg, ?_⟩
  exact aIm N (hN.trans (min_le_left _ _)) atN
    (fun t ht => hγ t (hsub ht)) (fun t ht => o7 ht)
    (fun t ht => oM t (hsub ht)) cHh hσ aAg
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem nS4 (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qn (𝓡 2) (𝓡 n) ∞ f)
    (a8G : gmw g f) : ceB g f := by
  exact yxE g f hf
    (yxF g f hf a8G)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Bundle
namespace PoincareMT.M30
open RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qf M] [Qk M] [T3Space M] [SecondCountableTopology M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem p8m
    (g : RiemannianMetric n M) (p : M) (hn : 1 ≤ n) {R K r : ℝ}
    (hR : 0 < R) (hK : 0 ≤ K) (hcompact : Qi (closure (g.ball p R)))
    (D : aO g)
    (m5 : ∀ x ∈ g.ball p R, ∀ v : Qc (𝓡 n) x,
      -(((n : ℝ) - 1) * K) * g.inner x v v ≤ D.e4 x v v)
    (hr : 0 < r) (hrR : r < R) :
    g.e6 (g.ball p r) ≤ ENNReal.ofReal (akE n K r) := by
  obtain ⟨hmono, hlim⟩ :=
    g.gkQ p hn hR hK hcompact D m5
  have hratio : g.e6 (g.ball p r) / ENNReal.ofReal (akE n K r) ≤ 1 := by
    apply ge_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs
    exact hmono ⟨hs.1, hs.2.trans hrR⟩ ⟨hr, hrR⟩ hs.2.le
  have hpos := bl1 hn hK hr
  have hvol := mul_le_mul' hratio (le_refl (ENNReal.ofReal (akE n K r)))
  rw [ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne'
    ENNReal.ofReal_ne_top, one_mul] at hvol
  exact hvol
theorem yNy
    (g : RiemannianMetric n M) (D : aO g) (p : M)
    {a rho v K delta : ℝ} (hn : 1 ≤ n) (ha : 0 < a) (jD : 0 < rho)
    (hv : 0 < v) (hK : 0 ≤ K)
    (hcompact : Qi (closure (g.ball p (3 * a + 2 * rho))))
    (kq : ∀ x ∈ g.ball p (3 * a + 2 * rho), D.iQ x ≤ K)
    (hbase : ENNReal.ofReal v ≤ g.e6 (g.ball p rho))
    (hdelta : 0 < delta) (l3q : delta ≤ a + rho) :
    0 < cza n K (a + rho) v delta ∧
      ∀ q ∈ g.ball p a,
        ENNReal.ofReal (cza n K (a + rho) v delta) ≤
          g.e6 (g.ball q delta) ∧
        g.e6 (g.ball q delta) ≤ ENNReal.ofReal (akE n K delta) := by
  let L := a + rho
  have hL : 0 < L := add_pos ha jD
  refine ⟨jnC hn hK hL hv hdelta, ?_⟩
  intro q hq
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hqp : g.edist q p < ENNReal.ofReal a := by
    have hcomm : g.edist q p = g.edist p q := Manifold.riemannianEDist_comm
    rw [hcomm]
    exact hq
  have yNz : g.ball p rho ⊆ g.ball q L := by
    intro x hx
    change g.edist q x < ENNReal.ofReal L
    calc
      g.edist q x ≤ g.edist q p + g.edist p x := Manifold.riemannianEDist_triangle
      _ < ENNReal.ofReal a + ENNReal.ofReal rho := ENNReal.add_lt_add hqp hx
      _ = ENNReal.ofReal L := (ENNReal.ofReal_add ha.le jD.le).symm
  have o9 : g.ball q (2 * L) ⊆ g.ball p (3 * a + 2 * rho) := by
    intro x hx
    change g.edist p x < ENNReal.ofReal (3 * a + 2 * rho)
    calc
      g.edist p x ≤ g.edist p q + g.edist q x := Manifold.riemannianEDist_triangle
      _ < ENNReal.ofReal a + ENNReal.ofReal (2 * L) := ENNReal.add_lt_add hq hx
      _ = ENNReal.ofReal (a + 2 * L) :=
        (ENNReal.ofReal_add ha.le (by positivity)).symm
      _ = ENNReal.ofReal (3 * a + 2 * rho) := by congr 1; dsimp [L]; ring
  have jA8 : Qi (closure (g.ball q (2 * L))) :=
    hcompact.of_isClosed_subset isClosed_closure (closure_mono o9)
  have p8n : ∀ x ∈ g.ball q (2 * L), D.iQ x ≤ K :=
    fun x hx => kq x (o9 hx)
  have yNA : ENNReal.ofReal v ≤ g.e6 (g.ball q L) :=
    hbase.trans (measure_mono yNz)
  refine ⟨(g.gqm D q
    hn hK hL hv jA8 p8n yNA hdelta l3q).2, ?_⟩
  apply p8m g q hn (by positivity : 0 < 2 * L)
    hK jA8 D ?_ hdelta (by dsimp [L] at *; linarith)
  exact fun x hx w => D.hJ5
    x (p8n x hx) w
end PoincareMT.M30
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M30
theorem yNU
    {n : ℕ} {M : Type u} [Qb M] [T3Space M]
    [Qj M] [NoncompactSpace M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (hcomplete : mC g)
    (p : M) (L : ℝ) :
    ∃ d : ℝ, max 1 (2 * L) < d ∧ ∃ y z : M,
      (g.edist p y).toReal = d ∧
      (g.edist y z).toReal = d ∧
      (g.edist p z).toReal = 2 * d := by
  let : Qx M := g.toMetricSpace
  have hdist (x y : M) : dist x y = (g.edist x y).toReal := rfl
  let : Qv M := g.e9s hcomplete hdist
  obtain ⟨ray, acX, hbase, _himage⟩ :=
    Poincare.Riemannian.ayY.jf8 (K := (univ : Set M))
      isClosed_univ (noncompact_univ M) (p := p) (by
        intro q _
        obtain ⟨curve, h0, h1, hmin, _hgeo⟩ :=
          g.glN hcomplete hdist p q
        exact ⟨curve, h0, h1, hmin, fun _ _ => mem_univ _⟩)
  let d := max 1 (2 * L) + 1
  have hd : 0 < d := by dsimp only [d]; linarith [le_max_left 1 (2 * L)]
  have h2d : 0 < 2 * d := mul_pos (by norm_num) hd
  refine ⟨d, lt_add_one _, ray d, ray (2 * d), ?_, ?_, ?_⟩
  · rw [← hdist, ← hbase, acX (show 0 ≤ (0 : ℝ) from le_rfl) hd.le,
      zero_sub, abs_neg, abs_of_pos hd]
  · rw [← hdist, acX hd.le h2d.le, show d - 2 * d = -d by ring,
      abs_neg, abs_of_pos hd]
  · rw [← hdist, ← hbase, acX (show 0 ≤ (0 : ℝ) from le_rfl) h2d.le,
      zero_sub, abs_neg, abs_of_pos h2d]
end PoincareMT.M30
end
section
open Set Manifold PoincareMT.bY.Splitting
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT.M30
theorem yS2
    {n : ℕ} {N : Type u} {M : Type v}
    [Qb N] [Qb M]
    [Qd (Qa ℝ (Fin n)) N]
    [Qd (Qa ℝ (Fin n)) M]
    [Qe (𝓡 n) ∞ N] [Qe (𝓡 n) ∞ M]
    (hC : kD.{u}) {a b : ℝ} (hab : a < b)
    (F : bY n N (Icc a b))
    (hsec : ∀ t ∈ Icc a b, (F.connection t).ahW)
    (hdim : ∀ y : N, at3 (F.connection b) y = 1)
    {gM : RiemannianMetric n M} (DM : aO gM)
    {f : N → M} (hf : Qo (𝓡 n) (𝓡 n) ∞ f)
    (d7 : ∀ y : N, ∀ v1 v2 : Qc (𝓡 n) y,
      (F.metric b).inner y v1 v2 = gM.inner (f y)
        (mfderiv (𝓡 n) (𝓡 n) f y v1) (mfderiv (𝓡 n) (𝓡 n) f y v2))
    (x : N) (v : Qc (𝓡 n) (f x))
    (hunit : gM.inner (f x) v v = 1)
    (aag : ∀ w : Qc (𝓡 n) (f x), DM.e4 (f x) v w = 0) :
    ∃ (W : Set M) (Z : (y : M) → Qc (𝓡 n) y),
      IsOpen W ∧ f x ∈ W ∧
      Qg (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Z) W ∧ Z (f x) = v ∧
      ∀ y ∈ W, gM.inner y (Z y) (Z y) = 1 ∧
        (∀ w : Qc (𝓡 n) y, DM.e4 y (Z y) w = 0) ∧
        ∀ w : Qc (𝓡 n) y, DM.connection Z y w = 0 := by
  let L := mfderiv (𝓡 n) (𝓡 n) f x
  have hL : L.IsInvertible :=
    ⟨(hf x).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  let vN := L.inverse v
  have hvN : L vN = v := hL.self_apply_inverse v
  have yS3 : (F.metric b).inner x vN vN = 1 := by
    calc
      (F.metric b).inner x vN vN = gM.inner (f x) (L vN) (L vN) := d7 x vN vN
      _ = 1 := by rw [hvN]; exact hunit
  have yS4 : ∀ w : Qc (𝓡 n) x, (F.connection b).e4 x vN w = 0 := by
    intro w
    calc
      (F.connection b).e4 x vN w = DM.e4 (f x) (L vN) (L w) :=
        (F.connection b).bgB DM isOpen_univ hf.contMDiff.contMDiffOn
          (fun y _ v1 v2 => d7 y v1 v2) (mem_univ x) vN w
      _ = 0 := by rw [hvN]; exact aag _
  let pN : auR (F.connection b) := ⟨⟨x, vN⟩, yS3, yS4⟩
  obtain ⟨U, V, hU, hx, hV, hVx, hn⟩ :=
    lDK hC hab F hsec hdim pN
  obtain ⟨W, Z, hW, hfx, hZ, yS5, apj⟩ :=
    ySX
      (F.connection b) DM hf d7 hU hx V hV hn
  refine ⟨W, Z, hW, hfx, hZ, ?_, apj⟩
  exact yS5.trans ((congrArg L hVx).trans hvN)
end PoincareMT.M30
end
section
open Set Filter VectorField PoincareMT.bY.Splitting
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M30
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
noncomputable def f1g (D : aO g)
    (hc : IsCoveringMap (am7 D)) :
    letI := azN D hc
    letI := aEW D hc
    (p : auR D) → TangentSpace (𝓡 n) p := by
  letI := azN D hc
  letI := aEW D hc
  exact fun p =>
    (mfderiv (𝓡 n) (𝓡 n) (am7 D) p).inverse p.1.snd
theorem p99 (D : aO g)
    (hc : IsCoveringMap (am7 D)) (p : auR D) :
    letI := azN D hc
    letI := aEW D hc
    mfderiv (𝓡 n) (𝓡 n) (am7 D) p
      (f1g D hc p) = p.1.snd := by
  let := azN D hc
  let := aEW D hc
  have hinv : (mfderiv (𝓡 n) (𝓡 n) (am7 D) p).IsInvertible :=
    ⟨(bAQ D hc).mfderivToContinuousLinearEquiv
      (by simp) p, rfl⟩
  exact hinv.self_apply_inverse _
theorem ySu
    (D : aO g) (hc : IsCoveringMap (am7 D))
    (hdim : ∀ x : M, at3 D x = 1)
    (hlocal : ∀ p : auR D,
      ∃ (U : Set M) (V : (y : M) → TangentSpace (𝓡 n) y),
        IsOpen U ∧ p.1.proj ∈ U ∧
        ContMDiffOn (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) U ∧
        V p.1.proj = p.1.snd ∧
        ∀ y ∈ U, g.inner y (V y) (V y) = 1 ∧
          (∀ w, D.e4 y (V y) w = 0) ∧
          ∀ w, D.connection V y w = 0) :
    letI := azN D hc
    letI := aEW D hc
    let g' := b6W D hc
    let X := f1g D hc
    ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% X) ∧
      (∀ p, g'.inner p (X p) (X p) = 1) ∧
      ∀ p, ∀ w : TangentSpace (𝓡 n) p, g'.abj.connection X p w = 0 := by
  let := azN D hc
  let := aEW D hc
  let g' := b6W D hc
  let X := f1g D hc
  let proj := am7 D
  have hπ := bAQ D hc
  have hinv (p : auR D) : (mfderiv (𝓡 n) (𝓡 n) proj p).IsInvertible :=
    ⟨hπ.mfderivToContinuousLinearEquiv (by simp) p, rfl⟩
  have d7 (p : auR D) (a b : TangentSpace (𝓡 n) p) :
      g'.inner p a b = g.inner (proj p)
        (mfderiv (𝓡 n) (𝓡 n) proj p a) (mfderiv (𝓡 n) (𝓡 n) proj p b) := rfl
  have apj (p : auR D) :
      ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% X) p ∧
        ∀ w : TangentSpace (𝓡 n) p, g'.abj.connection X p w = 0 := by
    obtain ⟨U, V, hU, hp, hV, hVp, hn⟩ := hlocal p
    have hVs := hV.contMDiffAt (hU.mem_nhds hp)
    have hs : ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
        (T% (mpullback (𝓡 n) (𝓡 n) proj V)) p :=
      hVs.mpullback_vectorField_preimage (f := proj) (hπ.contMDiff p) (hinv p) (by simp)
    have acP : X =ᶠ[𝓝 p] mpullback (𝓡 n) (𝓡 n) proj V := by
      filter_upwards [jKI D hU V hV
        (fun y _ => hdim y) (fun y hy => (hn y hy).1)
        (fun y hy => (hn y hy).2.1) p hp hVp] with q hq
      change (mfderiv (𝓡 n) (𝓡 n) proj q).inverse q.1.snd =
        (mfderiv (𝓡 n) (𝓡 n) proj q).inverse (V (proj q))
      rw [hq]
      rfl
    have hsm : ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% X) p := by
      apply hs.congr_of_eventuallyEq
      filter_upwards [acP] with q hq
      exact congrArg (fun v : TangentSpace (𝓡 n) q =>
        (⟨q, v⟩ : TangentBundle (𝓡 n) (auR D))) hq
    refine ⟨hsm, ?_⟩
    intro w
    have hd := g'.abj.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hsm.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
      (show (univ : Set (auR D)) ∈ 𝓝 p from Filter.univ_mem) acP
    rw [congrArg (fun L => L w) hd,
      g'.abj.bZP D (hπ.contMDiff p)
        (Eventually.of_forall hinv) (Eventually.of_forall d7)
        (hVs.mdifferentiableAt (by simp)) w]
    exact (congrArg ((mfderiv (𝓡 n) (𝓡 n) proj p).inverse)
      ((hn _ hp).2.2 (mfderiv (𝓡 n) (𝓡 n) proj p w))).trans (map_zero _)
  refine ⟨fun p => (apj p).1, ?_, fun p => (apj p).2⟩
  intro p
  rw [d7, p99 D hc p]
  exact p.2.1
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Function Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Topology
namespace PoincareMT.jKH
private instance : Qj aZ := by
  apply isConnected_iff_connectedSpace.mp
  apply isConnected_sphere _ _ (by norm_num)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num
variable {M : Type*} [Qb M] (q : aZ × ℝ → M)
theorem wbw
    (hsplit : ∀ d : (aZ × ℝ) ≃ₜ (aZ × ℝ), q ∘ d = q →
      ∃ (L : Qa ℝ (Fin 3) ≃ₗᵢ[ℝ] Qa ℝ (Fin 3)) (s c : ℝ),
        (s = 1 ∨ s = -1) ∧ ∀ z, d z = (av0 L z.1, s * z.2 + c))
    (p8 : ∀ (L : Qa ℝ (Fin 3) ≃ₗᵢ[ℝ] Qa ℝ (Fin 3))
      (c : ℝ), (∀ z, q (av0 L z.1, z.2 + c) = q z) → c = 0) :
    ∃ a : ℝ, ∀ d : (aZ × ℝ) ≃ₜ (aZ × ℝ), q ∘ d = q →
      ∃ (L : Qa ℝ (Fin 3) ≃ₗᵢ[ℝ] Qa ℝ (Fin 3)) (s : ℝ),
        (s = 1 ∨ s = -1) ∧ ∀ z, d z = (av0 L z.1, s * (z.2 - a) + a) := by
  classical
  by_cases href : ∃ (d : (aZ × ℝ) ≃ₜ (aZ × ℝ))
      (L : Qa ℝ (Fin 3) ≃ₗᵢ[ℝ] Qa ℝ (Fin 3)) (c : ℝ),
      q ∘ d = q ∧ ∀ z, d z = (av0 L z.1, -z.2 + c)
  · obtain ⟨d, L, c, hd, zF⟩ := href
    refine ⟨c / 2, fun e he => ?_⟩
    obtain ⟨A, s, b, hs, fSS⟩ := hsplit e he
    refine ⟨A, s, hs, fun z => ?_⟩
    rcases hs with rfl | rfl
    · have hb : b = 0 := p8 A b (fun w => by
        simpa only [comp_apply, fSS, one_mul] using congrFun he w)
      rw [fSS, hb]
      congr 1
      ring
    · have hb : c - b = 0 := p8 (L * A) (c - b) (fun w => by
        have hh := (congrFun hd (e w)).trans (congrFun he w)
        simp only [comp_apply, fSS, zF, neg_one_mul] at hh
        have hm : (av0 (L * A) w.1, w.2 + (c - b)) =
            (av0 L (av0 A w.1), -(-w.2 + b) + c) :=
          Prod.ext (Subtype.ext rfl) (by ring)
        rw [hm]
        exact hh)
      rw [fSS]
      congr 1
      linarith
  · refine ⟨0, fun d hd => ?_⟩
    obtain ⟨L, s, c, hs, zF⟩ := hsplit d hd
    rcases hs with rfl | rfl
    · have hc : c = 0 := p8 L c (fun z => by
        simpa only [comp_apply, zF, one_mul] using congrFun hd z)
      exact ⟨L, 1, Or.inl rfl, fun z => by simpa [hc] using zF z⟩
    · exact (href ⟨d, L, c, hd, fun z => by simpa only [neg_one_mul] using zF z⟩).elim
theorem wbx (hc : Qw q) (a : ℝ)
    (L : bY.Splitting.dDr (fun x => q (x, a)))
    (hL : L ≠ 1) (v : Qa ℝ (Fin 3)) (hv : ‖v‖ = 1) : L.val v ≠ v := by
  intro hfix
  let x : aZ := ⟨v, by simpa only [Metric.mem_sphere, dist_zero_right] using hv⟩
  have heq : (fun y : aZ => (av0 L.val y, a)) =
      (fun y : aZ => (y, a)) :=
    hc.eq_of_comp_eq ((av0 L.val).continuous.prodMk continuous_const)
      (continuous_id.prodMk continuous_const) (funext L.property) x
      (Prod.ext (Subtype.ext hfix) rfl)
  apply hL
  apply Subtype.ext
  apply bY.Splitting.pcN
  funext y
  exact (congrArg Prod.fst (congrFun heq y)).trans (Subtype.ext rfl)
theorem pcL (hc : Qw q) (a : ℝ)
    (d : (aZ × ℝ) ≃ₜ (aZ × ℝ)) (hd : q ∘ d = q)
    (hne : d ≠ Homeomorph.refl _)
    (L : Qa ℝ (Fin 3) ≃ₗᵢ[ℝ] Qa ℝ (Fin 3)) (s : ℝ)
    (zF : ∀ z, d z = (av0 L z.1, s * (z.2 - a) + a)) :
    L = LinearIsometryEquiv.neg ℝ := by
  let H := bY.Splitting.dDr (fun x => q (x, a))
  have hmem : L ∈ H := by
    intro x
    simpa only [comp_apply, zF, sub_self, mul_zero, zero_add] using congrFun hd (x, a)
  let l : H := ⟨L, hmem⟩
  have hl : l ≠ 1 := by
    intro h
    have hL : L = 1 := congrArg Subtype.val h
    let x : aZ := ⟨EuclideanSpace.single 0 1, by simp [aZ, ajl]⟩
    apply hne
    apply Homeomorph.ext
    exact congrFun (hc.eq_of_comp_eq d.continuous continuous_id hd (x, a) (by
      change d (x, a) = (x, a)
      rw [zF, hL]
      exact Prod.ext (Subtype.ext rfl) (by ring)))
  exact bY.Splitting.pcO H
    (wbx q hc a) l hl
end PoincareMT.jKH
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open scoped Manifold ContDiff Bundle ENNReal Topology
open Poincare.Geometry.Riemannian.akh
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qf M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qj M]
theorem pcj
    (K : oz 3 M) (aeV : aWx K) :
    Nonempty (o9I K) := by
  classical
  let : CompactSpace M := bfX.jKu
    (K.flow.connection 0) (K.complete 0 le_rfl) (aeV 0 le_rfl)
  obtain ⟨c, hc, hsec⟩ := iny (aeV 0 le_rfl)
  let g := ac3 (K.flow.metric 0) c hc
  let D := asA (K.flow.metric 0) (K.flow.connection 0) c hc
  have hg : ∀ x (v w : Qc (𝓡 3) x),
      g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 ≠ 0 →
      g.abj.oH x v w = 1 := by
    intro x v w acN
    have e81 : (K.flow.metric 0).inner x v v * (K.flow.metric 0).inner x w w -
        ((K.flow.metric 0).inner x v w) ^ 2 ≠ 0 := by
      intro h
      apply acN
      dsimp only [g]
      simp only [a0l]
      calc
        _ = c ^ 2 * ((K.flow.metric 0).inner x v v * (K.flow.metric 0).inner x w w -
          ((K.flow.metric 0).inner x v w) ^ 2) := by ring
        _ = 0 := by rw [h, mul_zero]
    have heq : g.abj.oH x v w =
        D.oH x v w := by
      simp only [aO.oH, g.abj.bHY D]
      rfl
    rw [heq, cN6,
      (K.flow.connection 0).cOk x c (hsec x) v w e81,
      inv_mul_cancel₀ hc.ne']
  obtain ⟨q, c8b, bTD, cg2, eaj⟩ := g7E g hg
  let : Finite (b80 q) := jfJ q cg2
  let Γ := ULift.{u} (b80 q)
  let : Fintype Γ := Fintype.ofFinite Γ
  let gs := fun t => (K.flow.metric t).atF q cg2
  refine ⟨{
    group := Γ
    imt := inferInstance
    imu := inferInstance
    representation := fun a => dxj a.down.val
    v55 := kIl
    v56 := fun a b => nPO a.down.val b.down.val
    lCp := fun a => kIm a.down.val
    lCq := fun a => kIn q cg2 a.down
    action := fun a x => a.down • x
    lCr := fun a x => kIo q a.down x
    v57 := fun x => one_smul (b80 q) x
    v58 := fun a b x => mul_smul a.down b.down x
    imv := ?_
    cSo := fun a => jfL q a.down
    cover := q
    a5J := bTD
    aY4 := cg2
    bTA := ?_
    metric := gs
    connection := fun t => (gs t).abj
    round := ?_
    v59 := ?_
    bTz := fun _ _ _ _ _ => rfl
  }⟩
  · intro a x ha
    apply ULift.ext
    exact g7D q cg2 a.down x ha
  · intro x y
    rw [jfK g q cg2 eaj]
    exact ⟨fun ⟨a, ha⟩ => ⟨ULift.up a, ha⟩, fun ⟨a, ha⟩ => ⟨a.down, ha⟩⟩
  · intro t ht
    obtain ⟨r, hr, kq⟩ := iny (aeV t ht)
    refine ⟨r, hr, fun x v w hv hw hvw => ?_⟩
    rw [(gs t).abj.cyk
      (K.flow.connection t) isOpen_univ c8b.contMDiffOn
      (fun _ _ _ _ => rfl) (Set.mem_univ x)]
    exact kq (q x) _ _ hv hw hvw
  · intro t _ a x v w
    have hcomp : q ∘ (fun y => a.down • y) = q :=
      funext (g7C q a.down)
    have hderiv := mfderiv_comp x (c8b.mdifferentiable (by simp)).mdifferentiableAt
      ((jfL q a.down).mdifferentiable (by simp)).mdifferentiableAt
    rw [hcomp] at hderiv
    change (K.flow.metric t).inner (q (a.down • x))
      ((mfderiv (𝓡 3) (𝓡 3) q (a.down • x))
        (mfderiv (𝓡 3) (𝓡 3) (fun y => a.down • y) x v))
      ((mfderiv (𝓡 3) (𝓡 3) q (a.down • x))
        (mfderiv (𝓡 3) (𝓡 3) (fun y => a.down • y) x w)) = _
    have hv := DFunLike.congr_fun hderiv v
    have hw := DFunLike.congr_fun hderiv w
    change mfderiv (𝓡 3) (𝓡 3) q x v =
      mfderiv (𝓡 3) (𝓡 3) q (a.down • x)
        (mfderiv (𝓡 3) (𝓡 3) (fun y => a.down • y) x v) at hv
    change mfderiv (𝓡 3) (𝓡 3) q x w =
      mfderiv (𝓡 3) (𝓡 3) q (a.down • x)
        (mfderiv (𝓡 3) (𝓡 3) (fun y => a.down • y) x w) at hw
    rw [← hv, ← hw]
    erw [g7C q a.down x]
    rfl
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.oz
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9 bY.bsl bY.bZx
  bY.bZy
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qk M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qj M]
  (K : oz 3 M) (p : M) {kappa : ℝ}
  (aaS : 0 < kappa) (aUG : aBl K.flow kappa)
  (aiA : (K.flow.connection 0).aF p = 1)
def toSmallBased : awl kappa :=
  cBs.eu9 K p kappa aaS aUG aiA
@[simp] theorem toSmallBased_flow :
    (K.toSmallBased p aaS aUG aiA).flow.flow = K.flow.shrink := rfl
@[simp] theorem toSmallBased_base :
    (K.toSmallBased p aaS aUG aiA).base = equivShrink M p := rfl
theorem toSmallBased_isCompact (hcompact : Qi (univ : Set M)) :
    Qi (univ : Set
      (K.toSmallBased p aaS aUG aiA).carrier.carrier) := by
  simpa only [image_univ, EquivLike.range_eq_univ] using
    hcompact.image (Poincare.Topology.SecondCountable.bBI M).continuous
theorem toSmallBased_noEmbeddedTrivialNormalProjectivePlane
    (hno : aRm K) :
    aRm
      (K.toSmallBased p aaS aUG aiA).flow := by
  rintro ⟨f, hf⟩
  exact hno ⟨(Poincare.Topology.SecondCountable.bBI M).symm ∘ f,
    (Poincare.Topology.SecondCountable.bBI M).symm.isOpenEmbedding.comp hf⟩
theorem wc6 {epsilon C : ℝ}
    (hcap : ∃ A : nJ
        ((K.toSmallBased p aaS aUG aiA).flow.flow.metric 0),
      A.epsilon = epsilon ∧ A.aan ≤ C ∧
        (K.toSmallBased p aaS aUG aiA).base ∈ A.core) :
    ∃ A : nJ (K.flow.metric 0),
      A.epsilon = epsilon ∧ A.aan ≤ C ∧ p ∈ A.core := by
  obtain ⟨A, hepsilon, hconstant, hp⟩ := hcap
  exact ⟨K.flow.fS5 0 A, hepsilon, hconstant, hp⟩
theorem inw {t epsilon : ℝ}
    (ach : ∃ A : amh
        (K.toSmallBased p aaS aUG aiA).flow t epsilon,
      A.center = (K.toSmallBased p aaS aUG aiA).base) :
    ∃ A : amh K t epsilon, A.center = p := by
  obtain ⟨A, hcenter⟩ := ach
  refine ⟨A.fS3 (K := K)
    (Poincare.Manifold.buK (𝓡 3) M) rfl, ?_⟩
  change (equivShrink M).symm A.center = p
  simpa only [toSmallBased_base, Equiv.symm_apply_apply] using
    congrArg (equivShrink M).symm hcenter
end PoincareMT.oz
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Topology
namespace Poincare.Riemannian.ayY
variable {M : Type*} [Qx M]
theorem a3Q.wag
    {ray : ℝ → M} (acX : a3Q ray)
    {scale : ℕ → ℝ} (jg : ∀ k, 0 < scale k)
    (alQ : Tendsto (fun k => scale k * (k : ℝ)) atTop atTop)
    (s t : ℝ) :
    ∀ᶠ k in atTop,
      scale k * dist (ray ((k : ℝ) + s / scale k))
        (ray ((k : ℝ) + t / scale k)) = |s - t| := by
  have u7 (k : ℕ) (a : ℝ) (ha : |a| ≤ scale k * (k : ℝ)) :
      0 ≤ (k : ℝ) + a / scale k := by
    have hdiv : -(k : ℝ) ≤ a / scale k := (le_div_iff₀ (jg k)).mpr (by
      nlinarith [neg_abs_le a])
    linarith
  filter_upwards [(tendsto_atTop.mp alQ) (max |s| |t|)] with k hk
  rw [acX (u7 k s ((le_max_left _ _).trans hk))
    (u7 k t ((le_max_right _ _).trans hk))]
  rw [show (k : ℝ) + s / scale k - ((k : ℝ) + t / scale k) =
      (s - t) / scale k by ring, abs_div, abs_of_pos (jg k)]
  field_simp [(jg k).ne']
end Poincare.Riemannian.ayY
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aFB.Positive
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M]
noncomputable def paN {g : RiemannianMetric 3 M}
    (N : d9 g) {epsilon : ℝ} (hle : N.epsilon ≤ epsilon)
    (kF : epsilon < 1 / 2) : d9 g := by
  have hpow : N.scale⁻¹ ^ 2 = N.connection.aF N.center := by
    rw [N.aye, neg_div, Real.rpow_neg N.aiy.le,
      inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul N.aiy.le]
    norm_num
  have lZ := jKb N.epsilon_pos hle (by norm_num : (0 : ℝ) < 1)
    N.aj0.close
  rw [hpow] at lZ
  exact N.dkL g N.connection hle kF N.aiy lZ
@[simp] theorem ae4U {g : RiemannianMetric 3 M}
    (N : d9 g) {epsilon : ℝ} (hle : N.epsilon ≤ epsilon)
    (kF : epsilon < 1 / 2) : (paN N hle kF).center = N.center := rfl
variable [Qf M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qj M]
noncomputable def jKc {K : oz 3 M} {t delta epsilon : ℝ}
    (N : amh K t delta) (hle : delta ≤ epsilon) (kF : epsilon < 1 / 2) :
    amh K t epsilon where
  agF := N.agF
  center := N.center
  duration := N.duration
  cRJ := N.cRJ
  d92 := N.d92
  adU := paN N.adU (N.aZU.trans_le hle) kF
  bhz := N.bhz
  aZU := rfl
  bPO := N.bPO
  aj0 := aEd.imW
    (N.aZU ▸ N.adU.epsilon_pos) hle
    (fun _ hu => hu.2.trans_lt (by norm_num)) N.aj0
@[simp] theorem ae4V {K : oz 3 M}
    {t delta epsilon : ℝ} (N : amh K t delta)
    (hle : delta ≤ epsilon) (kF : epsilon < 1 / 2) :
    (jKc N hle kF).center = N.center := rfl
end PoincareMT.aFB.Positive
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators
universe u
namespace PoincareMT
private theorem waA
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g) (j : ℕ) :
    D.aaC (k := 2) (fun y a => g.inner y (a 0) (a 1)) (j + 1) =
      fun _ _ => 0 := by
  induction j with
  | zero =>
    funext x a
    have ha : a = ![a 0, a 1, a 2] := by ext i; fin_cases i <;> rfl
    rw [ha]
    exact D.hk9 x (a 0) (a 1) (a 2)
  | succ j ih =>
    rw [aO.aaC, ih]
    funext x a
    simp [aO.j7, mvfderiv_const]
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qf M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qj M]
theorem waB
    (K : oz 3 M) {t epsilon : ℝ} (ht : t ≤ 0)
    (hepsilon : 0 < epsilon) (aeV : cSt (K.flow.connection t)) :
    Nonempty (gCy K t epsilon) := by
  let : CompactSpace M := bfX.jKu
    (K.flow.connection t) (K.complete t ht) aeV
  obtain ⟨c, hc, hsec⟩ := iny aeV
  let g := ac3 (K.flow.metric t) c hc
  let D := asA (K.flow.metric t) (K.flow.connection t) c hc
  have d7 : fSo (K.flow.metric t) c
      (Diffeomorph.refl (𝓡 3) M ∞) = fun y a => g.inner y (a 0) (a 1) := by
    funext y a
    simp [fSo, g, a0l]
  refine ⟨{
    agF := ht
    epsilon_pos := hepsilon
    compact := isCompact_univ
    reference := M
    imx := inferInstance
    imy := inferInstance
    imA := inferInstance
    lCm := isCompact_univ
    o9Q := inferInstance
    dS2 := g
    fjN := D
    o9R := ?_
    scale := c
    iO := hc
    identification := Diffeomorph.refl (𝓡 3) M ∞
    comparison := ?_
  }⟩
  · intro y a b ha hb hab
    have acN : (K.flow.metric t).inner y a a * (K.flow.metric t).inner y b b -
        ((K.flow.metric t).inner y a b) ^ 2 ≠ 0 := by
      intro h
      have hs : g.inner y a a * g.inner y b b - (g.inner y a b) ^ 2 = 0 := by
        dsimp only [g]
        simp only [a0l]
        calc
          _ = c ^ 2 * ((K.flow.metric t).inner y a a * (K.flow.metric t).inner y b b -
            ((K.flow.metric t).inner y a b) ^ 2) := by ring
          _ = 0 := by rw [h, mul_zero]
      rw [ha, hb, hab] at hs
      norm_num at hs
    rw [cN6,
      (K.flow.connection t).cOk y c (hsec y) a b acN,
      inv_mul_cancel₀ hc.ne']
  · refine ⟨0, sq_pos_of_pos hepsilon, fun y => ?_⟩
    rw [d7]
    simp [waA, RiemannianMetric.acp]
theorem pci
    (K : oz 3 M) (aeV : aWx K)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (C t : ℝ) (ht : t ≤ 0) (x : M) :
    c1U K t x epsilon C := by
  obtain ⟨N⟩ := waB K ht hepsilon (aeV t ht)
  exact .round N
end PoincareMT
end
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qu M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem wiH
    (g : RiemannianMetric n M) (hc : mC g) {f : M → ℝ}
    (zO : ∀ x y, |f x - f y| ≤ (g.edist x y).toReal)
    {x : M} (hf : Qs (𝓡 n) 𝓘(ℝ, ℝ) f x)
    {y : M} (hxy : (g.edist x y).toReal = 1) (hfy : f y = f x - 1) :
    ∃ v : Qc (𝓡 n) x,
      g.cV x v = 1 ∧ mvfderiv (𝓡 n) f x v = -1 := by
  obtain ⟨γ, hγ0, hγ1, hγ, oM, hmin⟩ :=
    g.cGa hc x y
      (by rw [hxy]; norm_num)
  rw [hxy] at hγ1 hγ oM hmin
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have atI (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f (γ t) = f x - t := by
    have h0 := zO (γ 0) (γ t)
    have h1 := zO (γ t) (γ 1)
    rw [hmin 0 hzero t ht, ENNReal.toReal_ofReal (abs_nonneg _),
      zero_sub, abs_neg, abs_of_nonneg ht.1, hγ0] at h0
    rw [hmin t ht 1 hone, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub, hγ1, hfy] at h1
    linarith [(abs_le.mp h0).2, (abs_le.mp h1).2]
  subst x
  have hγd := (hγ.contMDiffAt hzero).mdifferentiableAt one_ne_zero
  let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1
  refine ⟨v, oM 0 hzero, ?_⟩
  have hd := (hf.hasMFDerivAt.comp 0 hγd.hasMFDerivAt).hasFDerivAt.hasDerivAt
  change HasDerivAt (fun t => f (γ t)) (mvfderiv (𝓡 n) f (γ 0) v) 0 at hd
  have hlin : HasDerivAt (fun t : ℝ => f (γ 0) - t) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub (f (γ 0))
  have dm7 : HasDerivWithinAt (fun t => f (γ t)) (-1) (Icc (0 : ℝ) 1) 0 :=
    hlin.hasDerivWithinAt.congr atI (by simp)
  exact (hd.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one 0 hzero)).symm.trans
      (dm7.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 hzero))
end PoincareMT.RiemannianMetric
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qu M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem wiI
    (D : aO g) (hc : mC g) {f : M → ℝ}
    (zO : ∀ x y, |f x - f y| ≤ (g.edist x y).toReal)
    {x : M} (hf : Qs (𝓡 n) 𝓘(ℝ, ℝ) f x)
    {y : M} (hxy : (g.edist x y).toReal = 1) (hfy : f y = f x - 1) :
    g.cV x (D.gradient f x) = 1 := by
  apply le_antisymm
  · exact D.g8v (C := 1)
      (by norm_num) (by simpa only [one_mul] using zO) hf
  · obtain ⟨v, hv, hfv⟩ :=
      g.wiH hc zO hf hxy hfy
    simpa only [hfv, abs_neg, abs_one, hv, mul_one] using
      D.b4x f x v
omit [T3Space M] [Qu M] in
theorem wiJ
    (D : aO g) {f : M → ℝ}
    (zO : ∀ x y, |f x - f y| ≤ (g.edist x y).toReal)
    {x : M} (hf : Qs (𝓡 n) 𝓘(ℝ, ℝ) f x)
    {v : Qc (𝓡 n) x} (hv : g.cV x v = 1)
    (hfv : mvfderiv (𝓡 n) f x v = -1) : v = -D.gradient f x := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have j4 := D.g8v (C := 1)
    (by norm_num) (by simpa only [one_mul] using zO) hf
  have jG : 1 ≤ g.cV x (D.gradient f x) := by
    simpa only [hfv, abs_neg, abs_one, hv, mul_one] using
      D.b4x f x v
  have hnorm : ‖D.gradient f x‖ = 1 := le_antisymm j4 jG
  have aB7 : ‖v‖ = 1 := hv
  have hinner : inner ℝ v (D.gradient f x) = -1 := by
    rw [real_inner_comm]
    exact (D.aha f x v).trans hfv
  have hzero : ‖v + D.gradient f x‖ ^ 2 = 0 := by
    rw [norm_add_sq_real, aB7, hnorm, hinner]
    norm_num
  exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
omit [T3Space M] [Qu M] in
theorem wiK
    (D : aO g) {f : M → ℝ}
    (zO : ∀ x y, |f x - f y| ≤ (g.edist x y).toReal)
    {γ : ℝ → M} {L : ℝ} (hL : 0 < L)
    (hγ : g.og γ (Icc 0 L))
    (oM : ∀ t ∈ Icc 0 L,
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1)
    (atI : ∀ t ∈ Icc 0 L, f (γ t) = f (γ 0) - t)
    {t : ℝ} (ht : t ∈ Icc 0 L)
    (hf : Qs (𝓡 n) 𝓘(ℝ, ℝ) f (γ t)) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1 = -D.gradient f (γ t) := by
  apply D.wiJ zO hf (oM t ht)
  have hγd := (hγ.contMDiffAt ht).mdifferentiableAt one_ne_zero
  have hd := (hf.hasMFDerivAt.comp t hγd.hasMFDerivAt).hasFDerivAt.hasDerivAt
  change HasDerivAt (fun s => f (γ s))
    (mvfderiv (𝓡 n) f (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)) t at hd
  have hlin : HasDerivAt (fun s : ℝ => f (γ 0) - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (f (γ 0))
  have dm7 : HasDerivWithinAt (fun s => f (γ s)) (-1) (Icc (0 : ℝ) L) t :=
    hlin.hasDerivWithinAt.congr atI (atI t ht)
  exact (hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hL t ht)).symm.trans
    (dm7.derivWithin (uniqueDiffOn_Icc hL t ht))
end PoincareMT.aO
namespace PoincareMT.RiemannianMetric
open Poincare.Riemannian.ayY
variable {n : ℕ} {M : Type*} [Qx M] [T3Space M]
  [Qj M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem wiL
    (g : RiemannianMetric n M) (hc : mC g)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    {ray : ℝ → M} (acX : a3Q ray) (x : M) {L : ℝ} (hL : 0 < L) :
    ∃ γ : ℝ → M, γ 0 = x ∧ g.og γ (Icc 0 L) ∧
      (∀ t ∈ Icc 0 L,
        g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1) ∧
      (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
        g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) ∧
      ∀ t ∈ Icc 0 L, _root_.Poincare.Riemannian.ayY.aiH ray (γ t) = _root_.Poincare.Riemannian.ayY.aiH ray x - t := by
  let : Qv M := g.e9s hc hdist
  obtain ⟨cGf, e9p, eng, atI⟩ :=
    kI1 (g.g7V hc hdist) acX x
  have hxL : (g.edist x (cGf L)).toReal = L := by
    rw [← hdist, ← eng]
    simpa only [zero_sub, abs_neg, abs_of_nonneg hL.le] using
      e9p (s := 0) le_rfl hL.le
  obtain ⟨γ, hγ0, hγL, hγ, oM, hmin⟩ :=
    g.cGa hc x (cGf L)
      (by rwa [hxL])
  rw [hxL] at hγL hγ oM hmin
  refine ⟨γ, hγ0, hγ, oM, hmin, ?_⟩
  intro t ht
  have hzero : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have j6 : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have h0 := (dxm acX).dist_le_mul (γ 0) (γ t)
  have h1 := (dxm acX).dist_le_mul (γ t) (γ L)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, hdist] at h0 h1
  rw [hmin 0 hzero t ht, ENNReal.toReal_ofReal (abs_nonneg _),
    zero_sub, abs_neg, abs_of_nonneg ht.1, hγ0] at h0
  rw [hmin t ht L j6, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub, hγL, atI L hL.le] at h1
  linarith [(abs_le.mp h0).2, (abs_le.mp h1).2]
theorem wiM
    (g : RiemannianMetric n M) (D : aO g) (hc : mC g)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    {ray : ℝ → M} (acX : a3Q ray) {x : M}
    (hf : Qs (𝓡 n) 𝓘(ℝ, ℝ) (_root_.Poincare.Riemannian.ayY.aiH ray) x)
    {L : ℝ} (hL : 0 < L) :
    ∃ γ : ℝ → M, γ 0 = x ∧ g.og γ (Icc 0 L) ∧
      (∀ t ∈ Icc 0 L,
        g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1) ∧
      (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
        g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) ∧
      (∀ t ∈ Icc 0 L, _root_.Poincare.Riemannian.ayY.aiH ray (γ t) = _root_.Poincare.Riemannian.ayY.aiH ray x - t) ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1 = -D.gradient (_root_.Poincare.Riemannian.ayY.aiH ray) (γ 0) := by
  obtain ⟨γ, hγ0, hγ, oM, hmin, atI⟩ :=
    g.wiL hc hdist acX x hL
  refine ⟨γ, hγ0, hγ, oM, hmin, atI, ?_⟩
  have zO (p q : M) :
      |_root_.Poincare.Riemannian.ayY.aiH ray p - _root_.Poincare.Riemannian.ayY.aiH ray q| ≤ (g.edist p q).toReal := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, hdist] using
      (dxm acX).dist_le_mul p q
  apply D.wiK zO hL hγ oM
    (by simpa only [hγ0] using atI) ⟨le_rfl, hL.le⟩
  simpa only [hγ0] using hf
theorem whE
    (g : RiemannianMetric n M) (D : aO g) (hc : mC g)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    {ray : ℝ → M} (acX : a3Q ray) {x : M}
    (hf : Qs (𝓡 n) 𝓘(ℝ, ℝ) (_root_.Poincare.Riemannian.ayY.aiH ray) x)
    {K : Set M} (hK : Qi K) (T : ℝ) :
    ∃ (L : ℝ) (γ : ℝ → M), 0 < L ∧ T < L ∧ γ 0 = x ∧ γ L ∉ K ∧
      g.og γ (Icc 0 L) ∧
      (∀ t ∈ Icc 0 L,
        g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1) ∧
      (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
        g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) ∧
      (∀ t ∈ Icc 0 L, _root_.Poincare.Riemannian.ayY.aiH ray (γ t) = _root_.Poincare.Riemannian.ayY.aiH ray x - t) ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1 = -D.gradient (_root_.Poincare.Riemannian.ayY.aiH ray) (γ 0) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall x
  let L := max (max R T) 0 + 1
  have hL : 0 < L := by dsimp [L]; linarith [le_max_right (max R T) 0]
  have hRL : R < L := by
    dsimp [L]
    linarith [(le_max_left R T).trans (le_max_left (max R T) 0)]
  have hTL : T < L := by
    dsimp [L]
    linarith [(le_max_right R T).trans (le_max_left (max R T) 0)]
  obtain ⟨γ, hγ0, hγ, oM, hmin, atI, oC⟩ :=
    g.wiM D hc hdist acX hf hL
  refine ⟨L, γ, hL, hTL, hγ0, ?_, hγ, oM, hmin, atI, oC⟩
  intro hmem
  have wiN : dist (γ L) x = L := by
    rw [dist_comm, ← hγ0, hdist, hmin 0 ⟨le_rfl, hL.le⟩ L ⟨hL.le, le_rfl⟩,
      ENNReal.toReal_ofReal (abs_nonneg _), zero_sub, abs_neg, abs_of_pos hL]
  have hbound := hR hmem
  rw [Metric.mem_closedBall, wiN] at hbound
  exact (not_lt_of_ge hbound) hRL
theorem wiO
    (g : RiemannianMetric n M) (hc : mC g)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    {ray : ℝ → M} (acX : a3Q ray) (x : M) :
    ∃ y : M, (g.edist x y).toReal = 1 ∧ _root_.Poincare.Riemannian.ayY.aiH ray y = _root_.Poincare.Riemannian.ayY.aiH ray x - 1 := by
  let : Qv M := g.e9s hc hdist
  obtain ⟨cGf, e9p, eng, atI⟩ :=
    kI1 (g.g7V hc hdist) acX x
  refine ⟨cGf 1, ?_, atI 1 zero_le_one⟩
  rw [← hdist, ← eng]
  simpa using e9p (s := 0) le_rfl (t := 1) zero_le_one
theorem wiP
    (g : RiemannianMetric n M) (D : aO g) (hc : mC g)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    {ray : ℝ → M} (acX : a3Q ray) {x : M}
    (hf : Qs (𝓡 n) 𝓘(ℝ, ℝ) (_root_.Poincare.Riemannian.ayY.aiH ray) x) :
    g.cV x (D.gradient (_root_.Poincare.Riemannian.ayY.aiH ray) x) = 1 := by
  obtain ⟨y, hxy, hfy⟩ := g.wiO hc hdist acX x
  apply D.wiI hc (f := _root_.Poincare.Riemannian.ayY.aiH ray) _ hf hxy hfy
  intro x y
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, hdist] using
    (dxm acX).dist_le_mul x y
theorem wiQ
    [Qf M] [Qk M]
    (g : RiemannianMetric n M) (D : aO g) (hc : mC g)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    {ray : ℝ → M} (acX : a3Q ray) :
    ∀ᵐ x ∂g.e6,
      g.cV x (D.gradient (_root_.Poincare.Riemannian.ayY.aiH ray) x) = 1 := by
  have zO (x y : M) :
      |_root_.Poincare.Riemannian.ayY.aiH ray x - _root_.Poincare.Riemannian.ayY.aiH ray y| ≤ (g.edist x y).toReal := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, hdist] using
      (dxm acX).dist_le_mul x y
  filter_upwards [g.kVu zO] with x hx
  exact g.wiP D hc hdist acX hx
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.axa
theorem zlO
    {n : ℕ} {T' T : ℝ}
    (H : axa n T' T)
    {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ᶠ k in atTop,
      ∃ S : Finset (H.sequence.carrier k).carrier,
        (↑S : Set (H.sequence.carrier k).carrier) ⊆ (H.sequence.flow k).azx A ∧
        S.card ≤ N ∧
        (H.sequence.flow k).azx A ⊆
          ⋃ x ∈ S, (H.sequence.carrier k).bXB
            ((H.sequence.flow k).w9 0) x δ := by
  classical
  by_cases hn : n = 0
  · subst n
    refine ⟨1, Eventually.of_forall fun k => ?_⟩
    let C := H.sequence.carrier k
    let F := H.sequence.flow k
    let : Qb C.carrier := C.topologicalSpace
    let : Qd (Qa ℝ (Fin 0)) C.carrier := C.chartedSpace
    let : Qe (𝓡 0) ∞ C.carrier := C.isManifold
    let : Subsingleton C.carrier := C.subsingleton_zero
    refine ⟨{F.base}, ?_, by simp, ?_⟩
    · intro x hx
      have brx : x = F.base := by simpa only [Finset.mem_coe, Finset.mem_singleton] using hx
      subst x
      change (F.w9 0).edist F.base F.base < ENNReal.ofReal A
      simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_self] using
        ENNReal.ofReal_pos.mpr hA
    · intro x _
      refine mem_iUnion₂.mpr ⟨F.base, by simp, ?_⟩
      have hx : x = F.base := Subsingleton.elim _ _
      subst x
      change (F.w9 0).edist F.base F.base < ENNReal.ofReal δ
      simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_self] using
        ENNReal.ofReal_pos.mpr hδ
  by_cases hδA : δ ≤ A
  · obtain ⟨K, hK, kq⟩ := H.j4k (5 * A) (by positivity)
    refine ⟨⌈RiemannianMetric.akE n K (3 * A) /
      RiemannianMetric.akE n K (δ / 2)⌉₊, ?_⟩
    filter_upwards [kq, H.dpo (5 * A) (by positivity)] with k hk hcompact
    let C := H.sequence.carrier k
    let F := H.sequence.flow k
    let : Qb C.carrier := C.topologicalSpace
    let : Qf C.carrier := C.measurableSpace
    let : Qk C.carrier := C.borelSpace
    let : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
    let : Qe (𝓡 n) ∞ C.carrier := C.isManifold
    let : T3Space C.carrier := C.t3Space
    let : T2Space C.carrier := C.t2Space
    let : SecondCountableTopology C.carrier := C.abd
    have m5 : ∀ x ∈ (F.w9 0).ball F.base (5 * A),
        ∀ v : Qc (𝓡 n) x,
          -(((n : ℝ) - 1) * K) * (F.w9 0).inner x v v ≤
            (F.flow.connection 0).e4 x v v := by
      intro x hx v
      have hsec := fun u w =>
        ((F.flow.connection 0).dMz x u w).trans
          (hk 0 H.aTF x hx)
      simpa only [anZ.w9, neg_mul] using
        (F.flow.connection 0).eHL
          x K hsec v
    obtain ⟨S, hS, hcard, _, hcover⟩ :=
      (F.w9 0).gkV F.base (by omega)
        hA hδ hδA hK hcompact (F.flow.connection 0) m5
    exact ⟨S, hS, hcard, hcover⟩
  · refine ⟨1, Eventually.of_forall fun k => ?_⟩
    let C := H.sequence.carrier k
    let F := H.sequence.flow k
    let : Qb C.carrier := C.topologicalSpace
    let : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
    let : Qe (𝓡 n) ∞ C.carrier := C.isManifold
    refine ⟨{F.base}, ?_, by simp, ?_⟩
    · intro x hx
      have brx : x = F.base := by simpa only [Finset.mem_coe, Finset.mem_singleton] using hx
      subst x
      change (F.w9 0).edist F.base F.base < ENNReal.ofReal A
      simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_self] using
        ENNReal.ofReal_pos.mpr hA
    · intro x hx
      refine mem_iUnion₂.mpr ⟨F.base, by simp, ?_⟩
      exact hx.trans_le (ENNReal.ofReal_le_ofReal (le_of_lt (lt_of_not_ge hδA)))
end PoincareMT.axa
end
end
section
set_option backward.isDefEq.respectTransparency true
universe u
namespace PoincareMT
theorem aXQ : kD.{u} := by
  exact {
    acO := @aO.bRZ
    dA4 := @aO.aXU
    azp := @bY.bAa
    ay4 := @bY.dQG
    bSP := @bY.ffD
    e4_evolution := @bY.ibn
    bfE := @jyD
    gwj := @uRo
    aj0 := @bY.oI5
    uRp := @bY.uRq
    e4_preservation := @bY.uRs
    ibo := @bY.oI6
    clO := @bY.oI7
    oI8 := @bY.uRt }
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
theorem oNd
    (B : aGH.{u})
    {M N : Type u} [Qb M] [Qb N]
    [SimplyConnectedSpace M] [SimplyConnectedSpace N]
    (f : C(M, N)) (he : ∃ e : ContinuousMap.HomotopyEquiv M N, e.toFun = f)
    (x : M) (y : N) (hpi : Subsingleton (HomotopyGroup.Pi 2 M x)) :
    Subsingleton (HomotopyGroup.Pi 2 N y) := by
  have hf := (au6.Topology.oNe
    1 f (rfl : f x = f x) he).2
  let p : Path (f x) y := PathConnectedSpace.somePath _ _
  have hp := (jz2 (B.transport 2) p).2
  refine ⟨fun a b => ?_⟩
  obtain ⟨a', rfl⟩ := hp a
  obtain ⟨b', rfl⟩ := hp b
  obtain ⟨a'', rfl⟩ := hf a'
  obtain ⟨b'', rfl⟩ := hf b'
  rw [hpi.elim a'' b'']
theorem u3s
    (B : aGH.{u})
    {M N : Type u}
    [Qb M] [Qd lQ M] [Qe (𝓡 3) ∞ M]
    [Qb N] [Qd lQ N] [Qe (𝓡 3) ∞ N]
    (f : C(M, N)) (L : bto f) (x : M) {z : N}
    (hbase : f x = z) (y : N) (p : Path z y)
    (alpha : HomotopyGroup.Pi 2 (yW (M := M)) (aky x)) :
    bIH B x y f alpha
      (bfF.map (B.transport 2) (gw7 p).loop
        (aBg L.map (L.caT hbase) alpha)) := by
  subst z
  exact ⟨L, p, gw7 p, rfl⟩
theorem oNf
    {g₀ : k5} {D : ayb.{u} g₀}
    {t : ℝ} {ht : t ∈ D.flow.lG}
    [Nonempty (D.flow.slice t).carrier]
    (S : aPQ.{u}) (B : aGH.{u})
    (I : d7N D t ht)
    (O : gw9 I)
    (x : a5A S I.parent) :
    ∃ y : a5A S I.child,
      ∀ (f : C(I.parent.carrier.carrier, I.child.carrier.carrier))
        (_hsmooth : Qn (𝓡 3) (𝓡 3) ∞ f)
        (hbase : f I.parent.basepoint = O.comparison.da0),
        (∀ alpha, aBg (n := 3) f hbase alpha =
          aBg O.comparison.map O.comparison.based alpha) →
        bIH B I.parent.basepoint I.child.basepoint f x.alpha y.alpha := by
  let := I.gxa
  let := I.fNj
  let z := O.comparison.da0
  let oNg := oNd B O.comparison.map
    O.lkk I.parent.basepoint z x.aRI
  let oNh := oNd B O.comparison.map
    O.lkk I.parent.basepoint I.child.basepoint x.aRI
  let CM := S.core I.parent.compact I.parent.connected I.parent.basepoint x.aRI
  let CZ := S.core I.child.compact I.child.connected z oNg
  let CY := S.core I.child.compact I.child.connected I.child.basepoint oNh
  let a : HomotopyGroup.Pi 2 (yW (M := I.child.carrier.carrier))
      (aky z) :=
    CZ.boE.symm
      (aBg O.comparison.map O.comparison.based
        (CM.boE x.alpha))
  let p : Path z I.child.basepoint := PathConnectedSpace.somePath _ _
  let beta := bfF.map (B.transport 2)
    (gw7 p).loop a
  have ha : a ≠ 1 := by
    intro ha
    have heq : aBg O.comparison.map O.comparison.based
        (CM.boE x.alpha) = 1 := by
      have h := congrArg CZ.boE ha
      simpa only [a, MulEquiv.apply_symm_apply, map_one] using h
    apply x.nonzero
    apply O.lkl.1
    rw [heq]
    have hmap : aBg (n := 3) O.comparison.map O.comparison.based
        (1 : HomotopyGroup.Pi 3 I.parent.carrier.carrier I.parent.basepoint) = 1 := by
      apply congrArg Quotient.mk'
      apply GenLoop.ext
      intro w
      exact O.comparison.based
    exact hmap.symm
  have aam : beta ≠ 1 :=
    oMM (B.transport 2) (gw7 p).loop ha
  have hnonzero : CY.boE beta ≠ 1 := by
    intro h
    apply aam
    apply CY.boE.injective
    exact h.trans CY.boE.map_one.symm
  refine ⟨⟨oNh, beta, hnonzero⟩, ?_⟩
  intro f hsmooth hbase hmap
  obtain ⟨L⟩ := S.postcomposition f hsmooth
  have heq : aBg (n := 2) L.map (L.caT hbase) x.alpha = a := by
    apply CZ.boE.injective
    rw [S.naturality I.parent.compact I.parent.connected I.child.compact
      I.child.connected I.parent.basepoint z x.aRI oNg f hsmooth hbase L]
    exact (hmap _).trans (CZ.boE.apply_symm_apply _).symm
  have aeF := u3s B f L
    I.parent.basepoint hbase I.child.basepoint p x.alpha
  rw [heq] at aeF
  exact aeF
noncomputable def oNi
    {g₀ : k5} {D : ayb.{u} g₀}
    {t : ℝ} {ht : t ∈ D.flow.lG}
    [Nonempty (D.flow.slice t).carrier]
    (S : aPQ.{u}) (B : aGH.{u})
    (I : d7N D t ht)
    (O : gw9 I)
    (x : a5A S I.parent) : a5A S I.child :=
  (oNf S B I O x).choose
theorem u3t
    {g₀ : k5} {D : ayb.{u} g₀}
    {t : ℝ} {ht : t ∈ D.flow.lG}
    [Nonempty (D.flow.slice t).carrier]
    (S : aPQ.{u}) (B : aGH.{u})
    (I : d7N D t ht)
    (O : gw9 I)
    (x : a5A S I.parent)
    (f : C(I.parent.carrier.carrier, I.child.carrier.carrier))
    (hsmooth : Qn (𝓡 3) (𝓡 3) ∞ f)
    (hbase : f I.parent.basepoint = O.comparison.da0)
    (hmap : ∀ alpha, aBg (n := 3) f hbase alpha =
      aBg O.comparison.map O.comparison.based alpha) :
    bIH B I.parent.basepoint I.child.basepoint f x.alpha
      (oNi S B I O x).alpha :=
  (oNf S B I O x).choose_spec f hsmooth hbase hmap
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle Topology unitInterval
universe u
namespace PoincareMT
variable {g₀ : k5} {D : ayb.{u} g₀}
  {W : aFb D.flow} {T : ℝ}
  {P : aMw D.flow T W}
  {K : aO9 D} {C : aRf D K}
  (H : aUv D W P K C)
  (S : aPQ.{u}) (B : aGH.{u})
noncomputable def eOH
    (a b : Set.Icc (0 : ℝ) T) (hab : a ≤ b)
    (hJ : Disjoint D.flow.lG (Set.Ioc a.1 b.1))
    (x : a5A S (P.component a)) : a5A S (P.component b) :=
  if heq : a = b then heq ▸ x else
    eOG H S B a b
      (lt_of_le_of_ne hab (fun h => heq (Subtype.ext h))) hJ x
theorem lkj
    (a : Set.Icc (0 : ℝ) T)
    (hJ : Disjoint D.flow.lG (Set.Ioc a.1 a.1))
    (x : a5A S (P.component a)) :
    eOH H S B a a le_rfl hJ x = x := by
  simp [eOH]
theorem jAo
    (a b : Set.Icc (0 : ℝ) T) (hab : a.1 < b.1)
    (hJ : Disjoint D.flow.lG (Set.Ioc a.1 b.1))
    (x : a5A S (P.component a)) :
    eOH H S B a b hab.le hJ x =
      eOG H S B a b hab hJ x := by
  simp [eOH, ne_of_lt (show a < b from hab)]
theorem u3p
    (a b c : Set.Icc (0 : ℝ) T) (hab : a.1 < b.1) (hbc : b.1 < c.1)
    (b5V : Disjoint D.flow.lG (Set.Ioc a.1 b.1))
    (d7L : Disjoint D.flow.lG (Set.Ioc b.1 c.1))
    (cHw : Disjoint D.flow.lG (Set.Ioc a.1 c.1))
    (x : a5A S (P.component a)) :
    eOG H S B b c hbc d7L
        (eOG H S B a b hab b5V x) =
      eOG H S B a c (hab.trans hbc) cHw x := by
  let y := eOG H S B a b hab b5V x
  let z := eOG H S B b c hbc d7L y
  have adx := jAc B
    (jAp H S B a b hab b5V x)
    (jAp H S B b c hbc d7L y)
  have hmap : (bAt (P.bhi b c hbc d7L)).comp
      (bAt (P.bhi a b hab b5V)) =
      bAt (P.bhi a c (hab.trans hbc) cHw) := by
    ext p
    exact u2H P a b c hab hbc b5V d7L cHw p
  rw [hmap] at adx
  apply a5A.ext
  exact oM6 S B (P.bhi a c (hab.trans hbc) cHw).contMDiff
    (S.core (P.component a).compact (P.component a).connected
      (P.component a).basepoint x.aRI)
    (S.core (P.component c).compact (P.component c).connected
      (P.component c).basepoint z.aRI) adx
    (jAp H S B a c (hab.trans hbc) cHw x)
theorem u3q
    (a b c : Set.Icc (0 : ℝ) T) (hab : a ≤ b) (hbc : b ≤ c)
    (b5V : Disjoint D.flow.lG (Set.Ioc a.1 b.1))
    (d7L : Disjoint D.flow.lG (Set.Ioc b.1 c.1))
    (cHw : Disjoint D.flow.lG (Set.Ioc a.1 c.1))
    (x : a5A S (P.component a)) :
    eOH H S B b c hbc d7L
        (eOH H S B a b hab b5V x) =
      eOH H S B a c (hab.trans hbc) cHw x := by
  by_cases heq : a = b
  · subst b
    rw [lkj]
  by_cases heq' : b = c
  · subst c
    rw [lkj]
  have hab' : a.1 < b.1 := lt_of_le_of_ne hab (fun h => heq (Subtype.ext h))
  have hbc' : b.1 < c.1 := lt_of_le_of_ne hbc (fun h => heq' (Subtype.ext h))
  rw [jAo H S B a b hab',
    jAo H S B b c hbc',
    jAo H S B a c (hab'.trans hbc')]
  exact u3p H S B a b c hab' hbc' b5V d7L cHw x
theorem u3r
    {events : Finset (Set.Icc (0 : ℝ) T)}
    (bi8 : ∀ t : Set.Icc (0 : ℝ) T, t ∈ events ↔ t.1 ∈ D.flow.lG)
    {a b : Set.Icc (0 : ℝ) T} (h : cH6 events a b) :
    Disjoint D.flow.lG (Set.Ioc a.1 b.1) := by
  apply Set.disjoint_left.mpr
  intro t ht htab
  let ti : Set.Icc (0 : ℝ) T :=
    ⟨t, a.2.1.trans htab.1.le, htab.2.trans b.2.2⟩
  exact Set.disjoint_left.mp h.2 ((bi8 ti).mpr ht) htab
noncomputable def icT
    {events : Finset (Set.Icc (0 : ℝ) T)}
    (bi8 : ∀ t : Set.Icc (0 : ℝ) T, t ∈ events ↔ t.1 ∈ D.flow.lG)
    (a b : Set.Icc (0 : ℝ) T) (h : cH6 events a b) :
    a5A S (P.component a) → a5A S (P.component b) :=
  eOH H S B a b h.1 (u3r bi8 h)
theorem u3g
    {events : Finset (Set.Icc (0 : ℝ) T)}
    (bi8 : ∀ t : Set.Icc (0 : ℝ) T, t ∈ events ↔ t.1 ∈ D.flow.lG)
    (a : Set.Icc (0 : ℝ) T) (h : cH6 events a a)
    (x : a5A S (P.component a)) :
    icT H S B bi8 a a h x = x :=
  lkj H S B a _ x
theorem u3h
    {events : Finset (Set.Icc (0 : ℝ) T)}
    (bi8 : ∀ t : Set.Icc (0 : ℝ) T, t ∈ events ↔ t.1 ∈ D.flow.lG)
    (a b c : Set.Icc (0 : ℝ) T)
    (hab : cH6 events a b) (hbc : cH6 events b c)
    (x : a5A S (P.component a)) :
    icT H S B bi8 b c hbc
        (icT H S B bi8 a b hab x) =
      icT H S B bi8 a c (hab.trans hbc) x :=
  u3q H S B a b c hab.1 hbc.1 _ _ _ x
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
theorem u2v
    {g₀ : k5} (D : ayb.{u} g₀)
    {W : aFb D.flow} {T : ℝ}
    (P : aMw D.flow T W)
    (S : aPQ.{u}) (B : aGH.{u})
    (ag7 : b5R.{u} S.quotient)
    (slice : ∀ s, b05 S.quotient (P.component s))
    (aEL : ∀ s, (slice s).a8A = D.flow.metric s.1)
    (alR : ∀ (a b : Set.Icc (0 : ℝ) T) (hab : a.1 < b.1)
      (hJ : Disjoint D.flow.lG (Set.Ioc a.1 b.1)),
      bIH B (P.component a).basepoint (P.component b).basepoint
        (bAt (P.bhi a b hab hJ))
        (slice a).alpha (slice b).alpha)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hJ : Disjoint D.flow.lG (Set.Ioc a b))
    (s : Set.Icc a b) :
    bdN S.quotient
      (slice ⟨s.1, ha.trans s.2.1, s.2.2.trans hb⟩).metric
      (P.component ⟨s.1, ha.trans s.2.1, s.2.2.trans hb⟩).basepoint
      (slice ⟨s.1, ha.trans s.2.1, s.2.2.trans hb⟩).alpha =
        bhh (lkb
          (P.component ⟨a, ha, hab.le.trans hb⟩)
          (slice ⟨a, ha, hab.le.trans hb⟩) hab
          (fgb D P ha hab hb hJ)) s := by
  let aI : Set.Icc (0 : ℝ) T := ⟨a, ha, hab.le.trans hb⟩
  let sI : Set.Icc (0 : ℝ) T := ⟨s.1, ha.trans s.2.1, s.2.2.trans hb⟩
  let F := fgb D P ha hab hb hJ
  have d7 (t : Set.Icc (0 : ℝ) T) (x v w) :
      (D.flow.metric t.1).inner ((P.component t).inclusion x)
        (mfderiv (𝓡 3) (𝓡 3) (P.component t).inclusion x v)
        (mfderiv (𝓡 3) (𝓡 3) (P.component t).inclusion x w) =
      (slice t).metric.inner x v w := by
    rw [← aEL t]
    exact (slice t).amg x v w
  have hfree := (ag7.esq (F.metric s.1) (P.component aI).compact
    (P.component aI).connected (P.component aI).basepoint
    (slice aI).aRI (slice aI).alpha).jzZ
    (slice aI).family (slice aI).cQd (slice aI).represents
  change bdN S.quotient (slice sI).metric (P.component sI).basepoint
    (slice sI).alpha = b04 (F.metric s.1) (slice aI).family
  rw [← hfree]
  by_cases has : a < s.1
  · have hJs : Disjoint D.flow.lG (Set.Ioc a s.1) :=
      hJ.mono_right (show Set.Ioc a s.1 ⊆ Set.Ioc a b from
        fun _ hu => ⟨hu.1, hu.2.trans s.2.2⟩)
    exact oM3 S B ag7 (F.metric s.1) (slice sI).metric
      (P.component aI).compact (P.component sI).compact
      (P.component aI).connected (P.component sI).connected
      (P.component aI).basepoint (P.component sI).basepoint
      (slice aI).aRI (slice sI).aRI
      (P.bhi aI sI has hJs)
      (u2w D P ha hab hb hJ s has hJs
        (slice sI).metric (d7 sI))
      (slice aI).alpha (slice sI).alpha (alR aI sI has hJs)
  · have hsa : s.1 = a := le_antisymm (le_of_not_gt has) s.2.1
    have hsI : sI = aI := Subtype.ext hsa
    rw [hsI, hsa]
    apply oM3 S B ag7 (F.metric a) (slice aI).metric
      (P.component aI).compact (P.component aI).compact
      (P.component aI).connected (P.component aI).connected
      (P.component aI).basepoint (P.component aI).basepoint
      (slice aI).aRI (slice aI).aRI
      (Diffeomorph.refl (𝓡 3) (P.component aI).carrier.carrier ∞)
      _ (slice aI).alpha (slice aI).alpha
      (lkc B (P.component aI).basepoint (slice aI).alpha)
    intro x v w
    change (F.metric a).inner x v w = (slice aI).metric.inner x
      (mfderiv (𝓡 3) (𝓡 3) id x v) (mfderiv (𝓡 3) (𝓡 3) id x w)
    rw [mfderiv_id]
    exact u2x D P ha hab hb hJ (slice aI).metric
      (d7 aI) x v w
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {g₀ : k5} {D : ayb.{u} g₀}
  {W : aFb D.flow} {T : ℝ}
  {P : aMw D.flow T W}
noncomputable def b06
    (S : aPQ.{u})
    (initial : bWU S (P.component (a7T P)) (D.flow.metric 0))
    (datum : ∀ s, a5A S (P.component s))
    (s : Set.Icc (0 : ℝ) T) : b05 S.quotient (P.component s) := by
  classical
  exact if hs : s = a7T P then
    hs.symm ▸ jAl S (P.component (a7T P))
      (D.flow.metric 0) initial
  else jAm S (P.component s) (D.flow.metric s.1)
    (datum s).aRI (datum s).alpha (datum s).nonzero
@[simp] theorem lj9
    (S : aPQ.{u})
    (initial : bWU S (P.component (a7T P)) (D.flow.metric 0))
    (datum : ∀ s, a5A S (P.component s)) :
    b06 S initial datum (a7T P) =
      jAl S (P.component (a7T P)) (D.flow.metric 0) initial := by
  simp [b06]
theorem u3b
    (S : aPQ.{u})
    (initial : bWU S (P.component (a7T P)) (D.flow.metric 0))
    (datum : ∀ s, a5A S (P.component s))
    (oC : (datum (a7T P)).alpha = initial.alpha)
    (s : Set.Icc (0 : ℝ) T) :
    (b06 S initial datum s).alpha = (datum s).alpha := by
  classical
  by_cases hs : s = a7T P
  · subst s
    simpa [jAl, fNh] using oC.symm
  · simp [b06, hs, jAm, fNh]
theorem lj8
    (S : aPQ.{u})
    (initial : bWU S (P.component (a7T P)) (D.flow.metric 0))
    (datum : ∀ s, a5A S (P.component s))
    (s : Set.Icc (0 : ℝ) T) :
    (b06 S initial datum s).a8A = D.flow.metric s.1 := by
  classical
  by_cases hs : s = a7T P
  · subst s
    rw [lj9]
    rfl
  · simp [b06, hs, jAm, fNh]
theorem u2b
    (S : aPQ.{u})
    (initial : bWU S (P.component (a7T P)) (D.flow.metric 0))
    (datum : ∀ s, a5A S (P.component s))
    (s : Set.Icc (0 : ℝ) T) :
    (b06 S initial datum s).cH2 =
      (S.core (P.component s).compact (P.component s).connected
        (P.component s).basepoint (b06 S initial datum s).aRI).boE := by
  classical
  by_cases hs : s = a7T P
  · subst s
    simp [jAl, fNh]
  · simp [b06, hs, jAm, fNh]
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.Generalized.asS
theorem oN7
    (jo : kD.{u}) (n : ℕ)
    (j5 : aaM.{u} n)
    (acC : avd.{u} n)
    (bPo : cAx.{u} n) :
    fNu.{u} n := by
  by_cases hn : n = 0
  · subst n
    exact u60
  have hnpos : 0 < (n : ℝ) / 2 :=
    div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) (by norm_num)
  obtain ⟨oB, aQs, dQ9, j4⟩ :=
    u5h jo n j5 acC
  intro auO l₀ V gxx hl₀ hV
  have jG : 0 < fNL n auO l₀ V :=
    u61 gxx hV
  have hf : ContinuousAt (fun e : ℝ => 3 * Real.rpow e ((n : ℝ) / 2)) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 _ (Or.inr hnpos.le))
  have hf0 : 3 * Real.rpow (0 : ℝ) ((n : ℝ) / 2) <
      fNL n auO l₀ V := by
    simpa only [Real.rpow_eq_pow, Real.zero_rpow (ne_of_gt hnpos), mul_zero] using jG
  have hN : ∀ᶠ e : ℝ in 𝓝 0,
      3 * Real.rpow e ((n : ℝ) / 2) < fNL n auO l₀ V :=
    hf (Iio_mem_nhds hf0)
  obtain ⟨delta, hdelta, hball⟩ := Metric.mem_nhds_iff.mp hN
  let epsilon := min oB (delta / 2)
  have hepsilon : 0 < epsilon := lt_min aQs (half_pos hdelta)
  have bIr : epsilon ≤ oB := min_le_left _ _
  have bWZ : epsilon < delta := (min_le_right _ _).trans_lt (half_lt_self hdelta)
  have cQ : 3 * Real.rpow epsilon ((n : ℝ) / 2) <
      fNL n auO l₀ V := hball (by
        simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hepsilon]
          using bWZ)
  refine ⟨{
    jAG := gxx
    jAH := hl₀
    jAI := hV
    kappa := epsilon ^ n
    aqS := pow_pos hepsilon n
    estimate := ?_
  }⟩
  intro X _ time I G T x E r K C _ _ _ _ _ B D
  have kB : 0 < epsilon * r ^ 2 := mul_pos hepsilon (sq_pos_of_pos B.radius_pos)
  have htime : epsilon * r ^ 2 ≤ D.caU := by
    apply le_trans _ D.fNv
    have he : epsilon ≤ 1 := (bIr.trans dQ9).trans (by norm_num)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he (sq_nonneg r)
  obtain ⟨H, hWH, A, llg⟩ := u62 bPo D hl₀.le hV
    (epsilon * r ^ 2) kB htime
  obtain ⟨L⟩ := bPo.conclusion X time I G
  obtain ⟨S⟩ := L.llh
  by_contra h
  have z9 : m7 (G.slices T).abN
      ((G.slices T).abN.ball x r) ≤ ENNReal.ofReal (epsilon ^ n * r ^ n) :=
    (lt_of_not_ge h).le
  have hbound := j4 X time I G T x r K C B D.dBv
    E epsilon hepsilon bIr H S A D.W D.W_open.measurableSet hWH z9
  exact (not_le_of_gt cQ) (llg.trans hbound)
end PoincareMT.Generalized.asS
end
section
set_option backward.isDefEq.respectTransparency true
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.RiemannianMetric
theorem oON
    {n : ℕ} (hn : 1 ≤ n) {K r : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r) :
    axf n * r ^ n ≤ akE n K r := by
  have aDT (t : ℝ) (ht : 0 ≤ t) : t ≤ aI6 K t := by
    by_cases hzero : K = 0
    · simp only [hzero, fb9, le_refl]
    · have hroot : 0 < Real.sqrt K := Real.sqrt_pos.mpr (lt_of_le_of_ne hK (Ne.symm hzero))
      rw [aI6, if_neg hzero, le_div_iff₀ hroot]
      simpa only [mul_comm] using
        Real.self_le_sinh_iff.mpr (mul_nonneg hroot.le ht)
  rw [← c7h hn r]
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (Nat.cast_nonneg n) (cF1 n))
  exact intervalIntegral.integral_mono_on hr
    (d2D n 0 0 r) (d2D n K 0 r)
    (fun t ht => by
      simpa only [fb9] using
        pow_le_pow_left₀ ht.1 (aDT t ht.1) (n - 1))
end PoincareMT.RiemannianMetric
namespace PoincareMT.Generalized.asS
theorem u6p
    {n : ℕ} {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [T3Space M] [SecondCountableTopology M] [Qf M] [Qk M]
    [CompactSpace M] (g : RiemannianMetric n M) (D : aO g) (p : M)
    {K omega r : ℝ} (hn : 1 ≤ n) (hK : 0 ≤ K) (a5f : 0 < omega)
    (kq : ∀ q, D.iQ q ≤ K)
    (z9 : ENNReal.ofReal omega ≤ m7 g (g.ball p 1))
    (hr : 0 < r) (hr1 : r ≤ 1) :
    ENNReal.ofReal (((RiemannianMetric.axf n /
      RiemannianMetric.akE n K 1) * omega) * r ^ n) ≤
        m7 g (g.ball p r) := by
  rw [auP] at z9 ⊢
  have hbound := (g.gqm D p
    hn hK (by norm_num : (0 : ℝ) < 1) a5f isClosed_closure.isCompact
    (fun q _ => kq q) z9 hr hr1).2
  apply le_trans (ENNReal.ofReal_le_ofReal _) hbound
  have oq := RiemannianMetric.oON hn hK hr.le
  have hden := RiemannianMetric.bl1 hn hK (by norm_num : (0 : ℝ) < 1)
  calc
    _ = (RiemannianMetric.axf n * r ^ n /
        RiemannianMetric.akE n K 1) * omega := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right oq hden.le) a5f.le
end PoincareMT.Generalized.asS
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace Poincare.air.Splitting
private theorem wxh
    {a b c A B D C : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hC : 0 ≤ C) (adp : c ≤ a + b)
    (hA : a ≤ A ∧ A ≤ a + C) (hB : b ≤ B ∧ B ≤ b + C)
    (hcD : c ≤ D) (jMH : D ≤ A + B) :
    0 ≤ (A ^ 2 + B ^ 2 - D ^ 2) / (2 * A * B) + 1 ∧
      (A ^ 2 + B ^ 2 - D ^ 2) / (2 * A * B) + 1 ≤
        (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) + 1 +
          2 * C / a + 2 * C / b + (2 * C ^ 2 / a) / b := by
  have hAp : 0 < A := ha.trans_le hA.1
  have hBp : 0 < B := hb.trans_le hB.1
  have hD : 0 ≤ D := hc.trans hcD
  have hden : 0 < 2 * a * b := by positivity
  have jMI : 0 < 2 * A * B := by positivity
  have wxi : 2 * a * b ≤ 2 * A * B := by
    nlinarith [mul_le_mul hA.1 hB.1 hb.le hAp.le]
  have hold : 0 ≤ (a + b) ^ 2 - c ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ hc adp 2)
  have hnew : 0 ≤ (A + B) ^ 2 - D ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ hD jMH 2)
  have hnum : (A + B) ^ 2 - D ^ 2 ≤
      (a + b) ^ 2 - c ^ 2 + 4 * C * (a + b) + 4 * C ^ 2 := by
    have hsum : A + B ≤ a + b + 2 * C := by linarith [hA.2, hB.2]
    have ocb := pow_le_pow_left₀ (by positivity : 0 ≤ A + B) hsum 2
    have hc2 := pow_le_pow_left₀ hc hcD 2
    nlinarith
  have wxj : 0 ≤ (a + b) ^ 2 - c ^ 2 + 4 * C * (a + b) + 4 * C ^ 2 := by
    positivity
  have aro (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
      (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) + 1 =
        ((a + b) ^ 2 - c ^ 2) / (2 * a * b) := by
    field_simp
    ring
  rw [aro A B D hAp.ne' hBp.ne']
  refine ⟨div_nonneg hnew jMI.le, ?_⟩
  calc
    _ ≤ ((a + b) ^ 2 - c ^ 2 + 4 * C * (a + b) + 4 * C ^ 2) / (2 * A * B) :=
      div_le_div_of_nonneg_right hnum jMI.le
    _ ≤ ((a + b) ^ 2 - c ^ 2 + 4 * C * (a + b) + 4 * C ^ 2) / (2 * a * b) :=
      div_le_div_of_nonneg_left wxj hden wxi
    _ = _ := by field_simp; ring
theorem pls
    {a b c A B D : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 ≤ c i)
    (adp : ∀ i, c i ≤ a i + b i)
    (dps : Tendsto a atTop atTop) (dpt : Tendsto b atTop atTop)
    (hcos : Tendsto (fun i => (a i ^ 2 + b i ^ 2 - c i ^ 2) / (2 * a i * b i))
      atTop (𝓝 (-1)))
    (hA : ∀ i, a i ≤ A i ∧ A i ≤ a i + C)
    (hB : ∀ i, b i ≤ B i ∧ B i ≤ b i + C)
    (hD : ∀ i, c i ≤ D i) (jMH : ∀ i, D i ≤ A i + B i) :
    Tendsto (fun i => (A i ^ 2 + B i ^ 2 - D i ^ 2) / (2 * A i * B i))
      atTop (𝓝 (-1)) := by
  have hzero : Tendsto
      (fun i => (a i ^ 2 + b i ^ 2 - c i ^ 2) / (2 * a i * b i) + 1) atTop (𝓝 0) := by
    simpa only [neg_add_cancel] using hcos.add_const 1
  have he1 : Tendsto (fun i => 2 * C / a i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop dps
  have he2 : Tendsto (fun i => 2 * C / b i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop dpt
  have he3 : Tendsto (fun i => (2 * C ^ 2 / a i) / b i) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop dps).div_atTop dpt
  have hu : Tendsto (fun i =>
      (a i ^ 2 + b i ^ 2 - c i ^ 2) / (2 * a i * b i) + 1 +
        2 * C / a i + 2 * C / b i + (2 * C ^ 2 / a i) / b i) atTop (𝓝 0) := by
    simpa only [add_zero] using ((hzero.add he1).add he2).add he3
  have hbound (i : ℕ) := wxh (ha i) (hb i) (hc i) hC
    (adp i) (hA i) (hB i) (hD i) (jMH i)
  have hnew : Tendsto
      (fun i => (A i ^ 2 + B i ^ 2 - D i ^ 2) / (2 * A i * B i) + 1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun i => (hbound i).1) (fun i => (hbound i).2)
  simpa only [add_sub_cancel_right, zero_sub] using hnew.sub_const 1
end Poincare.air.Splitting
universe u
namespace PoincareMT.bY
private theorem toReal_edist_le_of_ricci_nonneg
    {n : ℕ} {M : Type u} [Qb M] [T3Space M] [Qu M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {J : Set ℝ} (F : bY n M J) {a b : ℝ}
    (hab : a ≤ b) (hJ : Icc a b ⊆ interior J)
    (m5 : ∀ t ∈ Icc a b, ∀ x : M, ∀ v : Qc (𝓡 n) x,
      0 ≤ (F.connection t).e4 x v v) (p x : M) :
    ((F.metric b).edist p x).toReal ≤ ((F.metric a).edist p x).toReal := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro r hr
  have hx : x ∈ (F.metric a).ball p r :=
    (ENNReal.lt_ofReal_iff_toReal_lt ((F.metric a).edist_ne_top p x)).mpr hr
  have hx' := F.c2c hJ p r
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab (fun t ht y _ v => m5 t ht y v) hx
  exact ((ENNReal.lt_ofReal_iff_toReal_lt ((F.metric b).edist_ne_top p x)).mp hx').le
private theorem plt
    {n : ℕ} {M : Type u} [Qb M] [T3Space M] [Qu M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (q x y : M) :
    (g.edist x y).toReal ≤ (g.edist q x).toReal + (g.edist q y).toReal := by
  let := g.toMetricSpace
  change dist x y ≤ dist q x + dist q y
  simpa only [dist_comm x q] using dist_triangle x q y
theorem wxk
    {m : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) ∞ M]
    (hm : 0 < m)
    (J : ℕ → Set ℝ) (F : ∀ i, bY (m + 1) M (J i))
    {δ Λ scale : ℝ} (hδ : 0 < δ) (hΛ : 0 ≤ Λ) (jg : 0 < scale)
    (hJ : ∀ i, Icc (-δ) 0 ⊆ interior (J i))
    (hcomplete : ∀ i t, t ∈ Icc (-δ) 0 → mC ((F i).metric t))
    (m5 : ∀ i t, t ∈ Icc (-δ) 0 → ∀ x : M, ∀ v : TangentSpace (𝓡 (m + 1)) x,
      0 ≤ ((F i).connection t).e4 x v v)
    (q : ℕ → M) (r L : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    (aby : ∀ i, 4 * Real.exp (Λ * δ) * r i ≤ L i)
    (j4 : ∀ i t, t ∈ Icc (-δ) 0 → ∀ z ∈ ((F i).metric 0).ball (q i) (L i),
      ∀ v : TangentSpace (𝓡 (m + 1)) z,
        ((F i).connection t).e4 z v v ≤ Λ * ((F i).metric t).inner z v v)
    (minus plus : ℕ → ℝ → M) (a b : ℕ → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (cqO : ∀ i, minus i 0 = q i) (cx8 : ∀ i, plus i 0 = q i)
    (aec : ∀ i, ∀ s ∈ Icc (0 : ℝ) (a i), ∀ t ∈ Icc (0 : ℝ) (a i),
      (((F i).metric 0).edist (minus i s) (minus i t)).toReal = |s - t|)
    (aeB : ∀ i, ∀ s ∈ Icc (0 : ℝ) (b i), ∀ t ∈ Icc (0 : ℝ) (b i),
      (((F i).metric 0).edist (plus i s) (plus i t)).toReal = |s - t|)
    (hx : ∀ i, minus i (a i) ∈ ((F i).metric 0).ball (q i) (r i))
    (hy : ∀ i, plus i (b i) ∈ ((F i).metric 0).ball (q i) (r i))
    (dps : Tendsto a atTop atTop) (dpt : Tendsto b atTop atTop)
    (hcos : Tendsto (fun i =>
      (a i ^ 2 + b i ^ 2 -
        (((F i).metric 0).edist (minus i (a i)) (plus i (b i))).toReal ^ 2) /
          (2 * a i * b i)) atTop (𝓝 (-1))) :
    let A := fun i => (((F i).metric (-δ)).edist (q i) (minus i (a i))).toReal
    let B := fun i => (((F i).metric (-δ)).edist (q i) (plus i (b i))).toReal
    let error := (4 * (((m + 1 : ℕ) : ℝ)) * scale + 8 * Λ / scale) * δ
    (∀ i, 0 < A i ∧ 0 < B i ∧ a i ≤ A i ∧ A i ≤ a i + error ∧
      b i ≤ B i ∧ B i ≤ b i + error) ∧
    Tendsto A atTop atTop ∧ Tendsto B atTop atTop ∧
    Tendsto (fun i =>
      (A i ^ 2 + B i ^ 2 -
        (((F i).metric (-δ)).edist (minus i (a i)) (plus i (b i))).toReal ^ 2) /
          (2 * A i * B i)) atTop (𝓝 (-1)) ∧
    ∃ cJn cJo : ℕ → ℝ → M,
      (∀ i, cJn i 0 = q i ∧ cJn i (A i) = minus i (a i) ∧
        cJo i 0 = q i ∧ cJo i (B i) = plus i (b i)) ∧
      (∀ i, ∀ s ∈ Icc (0 : ℝ) (A i), ∀ t ∈ Icc (0 : ℝ) (A i),
        (((F i).metric (-δ)).edist (cJn i s) (cJn i t)).toReal = |s - t|) ∧
      (∀ i, ∀ s ∈ Icc (0 : ℝ) (B i), ∀ t ∈ Icc (0 : ℝ) (B i),
        (((F i).metric (-δ)).edist (cJo i s) (cJo i t)).toReal = |s - t|) := by
  let A := fun i => (((F i).metric (-δ)).edist (q i) (minus i (a i))).toReal
  let B := fun i => (((F i).metric (-δ)).edist (q i) (plus i (b i))).toReal
  let error := (4 * (((m + 1 : ℕ) : ℝ)) * scale + 8 * Λ / scale) * δ
  have yJ : 0 ≤ error := by dsimp [error]; positivity
  have fTU (i : ℕ) : (((F i).metric 0).edist (q i) (minus i (a i))).toReal = a i := by
    rw [← cqO i, aec i 0 ⟨le_rfl, (ha i).le⟩ (a i) ⟨(ha i).le, le_rfl⟩,
      zero_sub, abs_neg, abs_of_pos (ha i)]
  have eS5 (i : ℕ) : (((F i).metric 0).edist (q i) (plus i (b i))).toReal = b i := by
    rw [← cx8 i, aeB i 0 ⟨le_rfl, (hb i).le⟩ (b i) ⟨(hb i).le, le_rfl⟩,
      zero_sub, abs_neg, abs_of_pos (hb i)]
  have dpv (i : ℕ) (x y : M) :
      (((F i).metric 0).edist x y).toReal ≤ (((F i).metric (-δ)).edist x y).toReal :=
    (F i).toReal_edist_le_of_ricci_nonneg (neg_nonpos.mpr hδ.le) (hJ i) (m5 i) x y
  have hadd (i : ℕ) (x y : M)
      (hx' : x ∈ ((F i).metric 0).ball (q i) (r i))
      (hy' : y ∈ ((F i).metric 0).ball (q i) (r i)) :
      (((F i).metric (-δ)).edist x y).toReal ≤
        (((F i).metric 0).edist x y).toReal + error := by
    simpa only [sub_neg_eq_add, zero_add] using
      (F i).toReal_edist_le_add_of_ricci_upper_on_terminal_ball_intrinsic hm
        (neg_nonpos.mpr hδ.le) (hJ i) (hcomplete i) (m5 i) hΛ jg (hr i)
        (by simpa only [sub_neg_eq_add, zero_add] using aby i)
        (q i) (j4 i) x y hx' hy'
  have aV6 (i : ℕ) : q i ∈ ((F i).metric 0).ball (q i) (r i) := by
    simpa only [RiemannianMetric.ball, mem_ofPred_eq, RiemannianMetric.edist,
      Manifold.riemannianEDist_self] using ENNReal.ofReal_pos.mpr (hr i)
  have hA (i : ℕ) : a i ≤ A i ∧ A i ≤ a i + error := by
    constructor
    · simpa only [fTU] using dpv i (q i) (minus i (a i))
    · simpa only [fTU] using hadd i (q i) (minus i (a i)) (aV6 i) (hx i)
  have hB (i : ℕ) : b i ≤ B i ∧ B i ≤ b i + error := by
    constructor
    · simpa only [eS5] using dpv i (q i) (plus i (b i))
    · simpa only [eS5] using hadd i (q i) (plus i (b i)) (aV6 i) (hy i)
  have hAp (i : ℕ) : 0 < A i := (ha i).trans_le (hA i).1
  have hBp (i : ℕ) : 0 < B i := (hb i).trans_le (hB i).1
  have adp (i : ℕ) :
      (((F i).metric 0).edist (minus i (a i)) (plus i (b i))).toReal ≤ a i + b i := by
    simpa only [fTU, eS5] using
      plt ((F i).metric 0) (q i) (minus i (a i)) (plus i (b i))
  have lI9 := Poincare.air.Splitting.pls
    yJ ha hb (fun _ => ENNReal.toReal_nonneg) adp dps dpt hcos hA hB
    (fun i => dpv i (minus i (a i)) (plus i (b i)))
    (fun i => plt ((F i).metric (-δ)) (q i)
      (minus i (a i)) (plus i (b i)))
  choose cJn hm0 ipu cuH using fun i =>
    ((F i).metric (-δ)).fTH
      (hcomplete i (-δ) ⟨le_rfl, neg_nonpos.mpr hδ.le⟩) (q i) (minus i (a i)) (hAp i)
  choose cJo hp0 dDT hpmin using fun i =>
    ((F i).metric (-δ)).fTH
      (hcomplete i (-δ) ⟨le_rfl, neg_nonpos.mpr hδ.le⟩) (q i) (plus i (b i)) (hBp i)
  exact ⟨(fun i => ⟨hAp i, hBp i, (hA i).1, (hA i).2, hB i⟩),
    tendsto_atTop_mono (fun i => (hA i).1) dps,
    tendsto_atTop_mono (fun i => (hB i).1) dpt, lI9,
    cJn, cJo, (fun i => ⟨hm0 i, ipu i, hp0 i, dDT i⟩), cuH, hpmin⟩
theorem ww8
    {m : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) ∞ M]
    (hC : ai0.{u}) (hm : 0 < m)
    (J : ℕ → Set ℝ) (F : ∀ i, bY (m + 1) M (J i))
    {δ Λ scale : ℝ} (hδ : 0 < δ) (hΛ : 0 ≤ Λ) (jg : 0 < scale)
    (hJ : ∀ i, Icc (-δ) 0 ⊆ interior (J i))
    (hcomplete : ∀ i t, t ∈ Icc (-δ) 0 → mC ((F i).metric t))
    (m5 : ∀ i t, t ∈ Icc (-δ) 0 → ∀ x : M, ∀ v : TangentSpace (𝓡 (m + 1)) x,
      0 ≤ ((F i).connection t).e4 x v v)
    (q : ℕ → M) (r L : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    (aby : ∀ i, 4 * Real.exp (Λ * δ) * r i ≤ L i)
    (j4 : ∀ i t, t ∈ Icc (-δ) 0 → ∀ z ∈ ((F i).metric 0).ball (q i) (L i),
      ∀ v : TangentSpace (𝓡 (m + 1)) z,
        ((F i).connection t).e4 z v v ≤ Λ * ((F i).metric t).inner z v v)
    (minus plus : ℕ → ℝ → M) (a b : ℕ → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (cqO : ∀ i, minus i 0 = q i) (cx8 : ∀ i, plus i 0 = q i)
    (aec : ∀ i, ∀ s ∈ Icc (0 : ℝ) (a i), ∀ t ∈ Icc (0 : ℝ) (a i),
      (((F i).metric 0).edist (minus i s) (minus i t)).toReal = |s - t|)
    (aeB : ∀ i, ∀ s ∈ Icc (0 : ℝ) (b i), ∀ t ∈ Icc (0 : ℝ) (b i),
      (((F i).metric 0).edist (plus i s) (plus i t)).toReal = |s - t|)
    (hx : ∀ i, minus i (a i) ∈ ((F i).metric 0).ball (q i) (r i))
    (hy : ∀ i, plus i (b i) ∈ ((F i).metric 0).ball (q i) (r i))
    (dps : Tendsto a atTop atTop) (dpt : Tendsto b atTop atTop)
    (hcos : Tendsto (fun i =>
      (a i ^ 2 + b i ^ 2 -
        (((F i).metric 0).edist (minus i (a i)) (plus i (b i))).toReal ^ 2) /
          (2 * a i * b i)) atTop (𝓝 (-1))) :
    let A := fun i => (((F i).metric (-δ)).edist (q i) (minus i (a i))).toReal
    let B := fun i => (((F i).metric (-δ)).edist (q i) (plus i (b i))).toReal
    let error := (4 * (((m + 1 : ℕ) : ℝ)) * scale + 8 * Λ / scale) * δ
    (∀ i, 0 < A i ∧ 0 < B i ∧ a i ≤ A i ∧ A i ≤ a i + error ∧
      b i ≤ B i ∧ B i ≤ b i + error) ∧
    Tendsto A atTop atTop ∧ Tendsto B atTop atTop ∧
    Tendsto (fun i =>
      (A i ^ 2 + B i ^ 2 -
        (((F i).metric (-δ)).edist (minus i (a i)) (plus i (b i))).toReal ^ 2) /
          (2 * A i * B i)) atTop (𝓝 (-1)) ∧
    ∃ cJn cJo : ℕ → ℝ → M,
      (∀ i, cJn i 0 = q i ∧ cJn i (A i) = minus i (a i) ∧
        cJo i 0 = q i ∧ cJo i (B i) = plus i (b i)) ∧
      (∀ i, ∀ s ∈ Icc (0 : ℝ) (A i), ∀ t ∈ Icc (0 : ℝ) (A i),
        (((F i).metric (-δ)).edist (cJn i s) (cJn i t)).toReal = |s - t|) ∧
      (∀ i, ∀ s ∈ Icc (0 : ℝ) (B i), ∀ t ∈ Icc (0 : ℝ) (B i),
        (((F i).metric (-δ)).edist (cJo i s) (cJo i t)).toReal = |s - t|) := by
  exact wxk hm J F hδ hΛ jg
    hJ hcomplete m5 q r L hr aby j4 minus plus a b ha hb cqO cx8
    aec aeB hx hy dps dpt hcos
end PoincareMT.bY
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.bY
private theorem wop
    {f : ℝ → ℝ} {a b C R : ℝ} (hC : 0 ≤ C)
    (hf : Qm f (Icc a b)) (o8 : f b + C * (b - a) < R)
    (hsupport : ∀ t ∈ Ioc a b, f t < R →
      ∃ (ρ : ℝ → ℝ) (d : ℝ), ρ t = f t ∧
        (∀ s ∈ Icc a t, f s ≤ ρ s) ∧ HasDerivAt ρ d t ∧ -C ≤ d) :
    ∀ s ∈ Icc a b, f s ≤ f b + C * (b - s) := by
  intro s hs
  have apU (c : ℝ) (hc : C < c) (hcap : f b + c * (b - a) < R) :
      f s ≤ f b + c * (b - s) := by
    by_contra hnot
    have hlt := lt_of_not_ge hnot
    let F : ℝ → ℝ := fun t => f t + c * t
    have hcont : Qm F (Icc s b) :=
      (hf.mono (Icc_subset_Icc_left hs.1)).add
        (continuousOn_const.mul continuousOn_id)
    obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr hs.2) hcont
    have htb := hmin (show b ∈ Icc s b from ⟨hs.2, le_rfl⟩)
    change f t + c * t ≤ f b + c * b at htb
    have hst : s < t := lt_of_le_of_ne ht.1 (by
      intro heq
      subst t
      nlinarith)
    have hft : f t < R := by
      have hca := mul_le_mul_of_nonneg_left (hs.1.trans ht.1) (hC.trans hc.le)
      nlinarith
    obtain ⟨ρ, d, heq, j4, hd, hdC⟩ :=
      hsupport t ⟨hs.1.trans_lt hst, ht.2⟩ hft
    have hlocal : IsLocalMinOn (fun r => ρ r + c * r) (Icc s t) t := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have jnq := hmin (show r ∈ Icc s b from ⟨hr.1, hr.2.trans ht.2⟩)
      have hρr := j4 r ⟨hs.1.trans hr.1, hr.2⟩
      change f t + c * t ≤ f r + c * r at jnq
      rw [heq]
      linarith
    have hcone : s - t ∈ posTangentConeAt (Icc s t) t :=
      sub_mem_posTangentConeAt_of_segment_subset
        ((convex_Icc s t).segment_subset ⟨hst.le, le_rfl⟩ ⟨le_rfl, hst.le⟩)
    have hder := hlocal.hasFDerivWithinAt_nonneg
      (hd.add ((hasDerivAt_id t).const_mul c)).hasDerivWithinAt.hasFDerivWithinAt hcone
    change (s - t) * (d + c * 1) ≥ 0 at hder
    nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr hst)
      (show 0 < d + c by linarith)]
  have hlim : Tendsto (fun c : ℝ => f b + c * (b - s)) (𝓝[>] C)
      (𝓝 (f b + C * (b - s))) :=
    (by fun_prop : Continuous (fun c : ℝ => f b + c * (b - s))).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  apply ge_of_tendsto hlim
  have iJ : ∀ᶠ c : ℝ in 𝓝 C, f b + c * (b - a) < R :=
    (by fun_prop : Continuous (fun c : ℝ => f b + c * (b - a))).continuousAt.eventually_lt_const o8
  filter_upwards [self_mem_nhdsWithin, iJ.filter_mono nhdsWithin_le_nhds] with c hc hcap
  exact apU c hc hcap
theorem jLR
    {m : ℕ} {M : Type u} [Qb M] [T3Space M]
    [Qd (Qa ℝ (Fin (m + 1))) M]
    [Qe (𝓡 (m + 1)) ∞ M] {J : Set ℝ}
    (hC : ai0.{u}) (F : bY (m + 1) M J)
    {a b r r₀ Λ scale : ℝ} (hm : 0 < m) (hab : a ≤ b)
    (hJ : Icc a b ⊆ interior J)
    (hcomplete : ∀ t ∈ Icc a b, mC (F.metric t))
    (m5 : ∀ t ∈ Icc a b, ∀ x : M, ∀ v : Qc (𝓡 (m + 1)) x,
      0 ≤ (F.connection t).e4 x v v)
    (p : M) (hΛ : 0 ≤ Λ) (jg : 0 < scale) (hr₀ : 0 ≤ r₀)
    (j4 : ∀ t ∈ Icc a b, ∀ x ∈ (F.metric t).ball p r,
      ∀ v : Qc (𝓡 (m + 1)) x,
        (F.connection t).e4 x v v ≤ Λ * (F.metric t).inner x v v)
    (o8 : r₀ + (4 * ((m + 1 : ℕ) : ℝ) * scale + 8 * Λ / scale) * (b - a) < r) :
    ∀ s ∈ Icc a b, ∀ x : M, (F.metric b).edist p x ≤ ENNReal.ofReal r₀ →
      ((F.metric s).edist p x).toReal ≤
        r₀ + (4 * ((m + 1 : ℕ) : ℝ) * scale + 8 * Λ / scale) * (b - s) ∧
      x ∈ (F.metric s).ball p r := by
  let C := 4 * ((m + 1 : ℕ) : ℝ) * scale + 8 * Λ / scale
  have bdI : 0 ≤ C := by dsimp only [C]; positivity
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  intro s hs x hx
  have hxb : (F.metric b).edist p x ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx
  have hfinite (t : ℝ) (ht : t ∈ Icc a b) : (F.metric t).edist p x ≠ ⊤ :=
    lG6 hC F hab hJ (hcomplete b hb)
      m5 p x hxb ht
  have yP : ((F.metric b).edist p x).toReal ≤ r₀ := by
    simpa only [ENNReal.toReal_ofReal hr₀] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
  have hr : 0 < r := lt_of_le_of_lt
    (add_nonneg hr₀ (mul_nonneg bdI (sub_nonneg.mpr hab))) o8
  have hbound : ((F.metric s).edist p x).toReal ≤
      ((F.metric b).edist p x).toReal + C * (b - s) := by
    by_cases hpx : p = x
    · subst x
      have hself (t : ℝ) : (F.metric t).edist p p = 0 := by
        let : Bundle.RiemannianBundle (Qc (𝓡 (m + 1)) : M → Type _) :=
          ⟨(F.metric t).toRiemannianMetric⟩
        simp only [RiemannianMetric.edist, Manifold.riemannianEDist_self]
      simp only [hself, ENNReal.toReal_zero, zero_add]
      exact mul_nonneg bdI (sub_nonneg.mpr hs.2)
    apply wop (R := r) bdI
      (f := fun t => ((F.metric t).edist p x).toReal) ?_ ?_ ?_ s hs
    · intro t ht
      exact (pie hC F hJ
        (hcomplete b hb) m5 p (p := (t, x)) ht (hfinite a ha)).comp
          (f := fun q : ℝ => (q, x))
          (continuousWithinAt_id.prodMk continuousWithinAt_const)
          (fun q hq => ⟨hq, mem_univ _⟩)
    · dsimp only [C] at ⊢
      linarith
    · intro t ht hdist
      have ht' : t ∈ Icc a b := Ioc_subset_Icc_self ht
      have apn : x ∈ (F.metric t).ball p r := by
        change (F.metric t).edist p x < ENNReal.ofReal r
        rw [← ENNReal.ofReal_toReal (hfinite t ht')]
        exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hdist
      obtain ⟨U, ρ, _, hxU, _, heq, arJ, _, _, hd, jG⟩ :=
        F.pif (hJ ht') hm
          (hcomplete t ht') (m5 t ht') hΛ jg p x apn hpx (j4 t ht')
      exact ⟨fun q => ρ q x, _, heq, fun q _ => arJ q x hxU, hd.hasDerivAt, jG⟩
  have aWT : ((F.metric s).edist p x).toReal ≤ r₀ + C * (b - s) := by
    linarith
  refine ⟨aWT, ?_⟩
  have hrad : r₀ + C * (b - s) < r := by
    have h := mul_le_mul_of_nonneg_left (sub_le_sub_left hs.1 b) bdI
    change r₀ + C * (b - a) < r at o8
    linarith
  change (F.metric s).edist p x < ENNReal.ofReal r
  rw [← ENNReal.ofReal_toReal (hfinite s hs)]
  exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (aWT.trans_lt hrad)
end PoincareMT.bY
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.bY
variable {m : ℕ} {M : Type u} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin (m + 1))) M]
  [Qe (𝓡 (m + 1)) ∞ M] {J : Set ℝ}
theorem wnU
    (F : bY (m + 1) M J)
    {t r Λ scale δ d₀ A B C : ℝ} (ht : t ∈ interior J) (hm : 0 < m)
    (hcomplete : mC (F.metric t))
    (m5 : ∀ y : M, ∀ v : Qc (𝓡 (m + 1)) y,
      0 ≤ (F.connection t).e4 y v v)
    (hΛ : 0 ≤ Λ) (jg : 0 < scale) (p x : M)
    (hx : x ∈ (F.metric t).ball p r) (hpx : p ≠ x)
    (hfinite : (F.metric t).edist p x ≠ ⊤)
    (j4 : ∀ y ∈ (F.metric t).ball p r, ∀ v : Qc (𝓡 (m + 1)) y,
      (F.connection t).e4 y v v ≤ Λ * (F.metric t).inner y v v)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hanti : Antitone χ) (hδ : 0 < δ)
    (hflat : ∀ z, z ≤ 1 → χ z = 1) (hd₀ : 0 ≤ d₀)
    (hA : ∀ z, deriv χ z ^ 2 ≤ A * χ z)
    (hB : ∀ z, -B ≤ deriv (deriv χ) z) (hC : ∀ z, -C ≤ deriv χ z)
    (hpos : 0 < χ ((((F.metric t).edist p x).toReal - d₀) / δ)) :
    ∃ (U : Set M) (φ : ℝ → M → ℝ), IsOpen U ∧ x ∈ U ∧
      Qg (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ (φ t) U ∧
      φ t x = χ ((((F.metric t).edist p x).toReal - d₀) / δ) ∧
      (∀ s : ℝ, ∀ y ∈ U, φ s y ≤ χ ((((F.metric s).edist p y).toReal - d₀) / δ)) ∧
      DifferentiableAt ℝ (fun s => φ s x) t ∧
      deriv (fun s => φ s x) t - (F.connection t).laplacian (φ t) x +
        2 * (F.metric t).inner x ((F.connection t).gradient (φ t) x)
          ((F.connection t).gradient (φ t) x) / φ t x ≤
        C * (4 * ((m + 1 : ℕ) : ℝ) * scale + 8 * Λ / scale) / δ +
          (B + 2 * A + 2 * (m : ℝ) * C) / δ ^ 2 := by
  obtain ⟨U, ρ, hU, hxU, hρ, heq, hle, hg, hl, htime, a0p⟩ :=
    F.pif ht hm hcomplete m5 hΛ jg
      p x hx hpx j4
  have hd : 0 < ((F.metric t).edist p x).toReal := by
    let : Bundle.RiemannianBundle (Qc (𝓡 (m + 1)) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 (m + 1)) M
    exact ENNReal.toReal_pos (edist_pos.mpr hpx).ne' hfinite
  let φ : ℝ → M → ℝ := fun s y => χ ((ρ s y - d₀) / δ)
  have evv : DifferentiableAt ℝ (fun s => φ s x) t :=
    (hχ.differentiable (by simp) _).comp t ((htime.sub_const d₀).div_const δ)
  refine ⟨U, φ, hU, hxU,
    hχ.contMDiff.comp_contMDiffOn ((hρ.sub contMDiffOn_const).div_const δ),
    by simp only [φ, heq], ?_, evv, ?_⟩
  · intro s y hy
    exact hanti (div_le_div_of_nonneg_right (sub_le_sub_right (hle s y hy) d₀) hδ.le)
  · exact (F.connection t).wot hU hxU hρ htime
      hχ hanti hflat hδ hd₀ (by positivity) hA hB hC
      (by simpa only [heq] using hd) hg (by simpa only [heq] using hl) a0p
      (by simpa only [heq] using hpos)
end PoincareMT.bY
end
end
section
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.jH7
open aw8 byw cgR aUD
  bI6 c1I fRv
  ik8 amv
universe u
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [CompactSpace M] [SecondCountableTopology M] [Qf M] [Qk M]
  {g0 : RiemannianMetric n M} (d : Data g0)
  (L : aXl d.charts)
local notation "StateD" => State d.awV
def o8Y (k : ℕ) :
    aMF (M := M) (iota := Fin d.ai1) k →L[ℝ]
      C(M, Coefficients (Fin d.ai1)) := by
  let e : (d.agP → ℝ) →L[ℝ] Coefficients (Fin d.ai1) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : d.agP => ℝ)).symm.toContinuousLinearMap
  let v3j : (aTB (Fin d.ai1) k → C(M, ℝ)) →L[ℝ] C(M, ℝ) :=
    ContinuousLinearMap.proj (aui ([] : List (Fin d.ai1)) (by simp))
  let v3k (ab : d.agP) :
      aMF (M := M) (iota := Fin d.ai1) k →L[ℝ]
        (aTB (Fin d.ai1) k → C(M, ℝ)) :=
    ContinuousLinearMap.proj ab
  exact (e.compLeftContinuous ℝ M).comp
      ((dca (M := M) (A := d.agP)).comp
        (ContinuousLinearMap.pi (fun ab => v3j.comp (v3k ab))))
theorem v3l (k : ℕ)
    (Q : aMF (M := M) (iota := Fin d.ai1) k)
    (x : M) (ab : d.agP) :
    o8Y d k Q x ab = Q ab (aui [] (by simp)) x := by
  change dca
    (fun cd : d.agP => Q cd (aui ([] : List (Fin d.ai1)) (by simp))) x ab = _
  exact jIK _ x ab
def eRW (r p : ℕ) (hpr : 2 * p ≤ r)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ))) :
    StateD →L[ℝ] C(M, Coefficients (Fin d.ai1)) :=
  (o8Y d (r + 1)).comp (b1N d L r p hpr hp)
theorem v3m (r p : ℕ) (hpr : 2 * p ≤ r)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ))) (z : StateD) (x : M) (ab : d.agP) :
    eRW d L r p hpr hp z x ab =
      b1N d L r p hpr hp z ab (aui [] (by simp)) x :=
  v3l                                      d (r + 1) _ x ab
theorem v3n (r p : ℕ) (hpr : 2 * p ≤ r)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
    (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qc (𝓡 n) x), h x v w = h x w v) (x : M) :
    eRW d L r p hpr hp (d.aqv (2 * r + 1) h hsymm) x =
      probes d.fields h x := by
  ext ab
  rw [v3m]
  exact lBN d L r p hpr hp h hsymm ab [] (by simp) x
def cIZ (r p : ℕ) (hpr : 2 * p ≤ r)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ))) : ℝ :=
  1 / (4 * (‖eRW d L r p hpr hp‖ + 1))
theorem v2t (r p : ℕ) (hpr : 2 * p ≤ r)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ))) : 0 < cIZ d L r p hpr hp := by
  unfold cIZ
  positivity
theorem v3o (r p : ℕ) (hpr : 2 * p ≤ r)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ))) (z : StateD)
    (hz : ‖z‖ ≤ cIZ d L r p hpr hp) (x : M) :
    ‖eRW d L r p hpr hp z x‖ ≤ 1 / 4 := by
  have hden : 0 < 4 * (‖eRW d L r p hpr hp‖ + 1) := by positivity
  have cQ := (le_div_iff₀ hden).mp hz
  have hbound := ((eRW d L r p hpr hp z).norm_coe_le_norm x).trans
    ((eRW d L r p hpr hp).le_opNorm z)
  nlinarith [norm_nonneg z]
private theorem o8Z (x : M) (v : Qc (𝓡 n) x) :
    0 ≤ g0.inner x v v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (g0.pos x v hv).le
theorem o80 (r p : ℕ) (hpr : 2 * p ≤ r)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
    (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qc (𝓡 n) x), h x v w = h x w v)
    (cQ : ‖d.aqv (2 * r + 1) h hsymm‖ ≤
      cIZ d L r p hpr hp) (x : M) (v : Qc (𝓡 n) x) :
    |h x v v| ≤ (1 / 4 : ℝ) * g0.inner x v v := by
  let z := d.aqv (2 * r + 1) h hsymm
  calc
    |h x v v| = |c1N g0 d.fields x (eRW d L r p hpr hp z x) v v| := by
      rw [v3n, ilp g0 d.fields d.bXm]
    _ ≤ ‖eRW d L r p hpr hp z x‖ * g0.inner x v v :=
      v3p g0 d.fields d.bXm x _ v
    _ ≤ (1 / 4 : ℝ) * g0.inner x v v :=
      mul_le_mul_of_nonneg_right (v3o d L r p hpr hp z cQ x)
        (o8Z x v)
def jJa (r p : ℕ) (hpr : 2 * p ≤ r)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
    (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qc (𝓡 n) x), h x v w = h x w v)
    (cQ : ‖d.aqv (2 * r + 1) h hsymm‖ ≤
      cIZ d L r p hpr hp) : dDc g0 where
  tensor := h
  symm := hsymm
  small := fun x v => (o80 d L r p hpr hp h hsymm cQ x v).trans
    (mul_le_mul_of_nonneg_right (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
      (o8Z x v))
  smooth := h.contMDiff
theorem o81 (r p : ℕ) (hpr : 2 * p ≤ r)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
    (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qc (𝓡 n) x), h x v w = h x w v)
    (cQ : ‖d.aqv (2 * r + 1) h hsymm‖ ≤
      cIZ d L r p hpr hp) (x : M) (v w : Qc (𝓡 n) x) :
    (jJa d L r p hpr hp h hsymm cQ).metric.inner x v w =
      g0.inner x v w + h x v w := rfl
theorem v3q (r p : ℕ) (hpr : 2 * p ≤ r)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
    (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qc (𝓡 n) x), h x v w = h x w v)
    (cQ : ‖d.aqv (2 * r + 1) h hsymm‖ ≤
      cIZ d L r p hpr hp) (x : M) (v : Qc (𝓡 n) x) :
    (3 / 4 : ℝ) * g0.inner x v v ≤
      (jJa d L r p hpr hp h hsymm cQ).metric.inner x v v := by
  have hneg := neg_le_of_abs_le (o80 d L r p hpr hp h hsymm cQ x v)
  rw [o81]
  linarith
theorem vVG (r p : ℕ) (hpr : 2 * p ≤ r)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ))) {rho : ℝ} (jD : 0 < rho)
    (mo : rho ≤ cIZ d L r p hpr hp) (z : StateD)
    (hz : ‖aea d.ale z‖ < rho) :
    ∃ h : ℕ → alv (n := n) (M := M),
      ∃ hs : ∀ j (x : M) (v w : Qc (𝓡 n) x), h j x v w = h j x w v,
      ∃ g : ℕ → RiemannianMetric n M,
        Tendsto (fun j => d.aqv (2 * r + 2) (h j) (hs j)) atTop (𝓝 z) ∧
        (∀ j, ‖d.aqv (2 * r + 1) (h j) (hs j)‖ < rho) ∧
        (∀ j (x : M) (v w : Qc (𝓡 n) x),
          (g j).inner x v w = g0.inner x v w + h j x v w) ∧
        ∀ j (x : M) (v : Qc (𝓡 n) x),
          (3 / 4 : ℝ) * g0.inner x v v ≤ (g j).inner x v v := by
  obtain ⟨h, hs, hlim⟩ := fRp d L (r + 1) z
  have tW : Tendsto (fun j => d.aqv (2 * r + 2) (h j) (hs j))
      atTop (𝓝 z) := by simpa only [Nat.mul_add, Nat.mul_one] using hlim
  have hJ (j : ℕ) : aea d.ale
      (d.aqv (2 * r + 2) (h j) (hs j)) =
        d.aqv (2 * r + 1) (h j) (hs j) := by
    simpa only [Nat.add_assoc] using
      ili d (2 * r + 1) (h j) (hs j)
  have htrace : Tendsto (fun j => d.aqv (2 * r + 1) (h j) (hs j))
      atTop (𝓝 (aea d.ale z)) := by
    simpa only [Function.comp_def, hJ] using
      ((aea d.ale).continuous.tendsto z).comp tW
  have ae3 : ∀ᶠ j in atTop,
      ‖d.aqv (2 * r + 1) (h j) (hs j)‖ < rho :=
    htrace.norm (Iio_mem_nhds hz)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ae3
  have cQ (j : ℕ) : ‖d.aqv (2 * r + 1) (h (j + N)) (hs (j + N))‖ < rho :=
    hN (j + N) (by omega)
  let g (j : ℕ) : RiemannianMetric n M :=
    (jJa d L r p hpr hp (h (j + N)) (hs (j + N))
      ((cQ j).le.trans mo)).metric
  refine ⟨fun j => h (j + N), fun j => hs (j + N), g,
    tW.comp (tendsto_add_atTop_nat N), cQ, ?_, ?_⟩
  · intro j x v w
    exact o81 d L r p hpr hp _ _ _ x v w
  · intro j x v
    exact v3q d L r p hpr hp _ _ _ x v
end PoincareMT.jH7
end
end
section
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lAj
open amv cfq gry
  c88 dO1
section Forcing
variable {iota : Type*} [Countable iota] {T : ℝ}
  (lambda : iota → NNReal)
  (A : C(State iota, State iota →L[ℝ] State iota)) (b : C(State iota, State iota))
def ilk (hT : 0 ≤ T) (F : aiB iota T) : aiB iota T :=
  eLr hT (ContinuousLinearMap.id ℝ (State iota →L[ℝ] State iota))
      (A.comp (c89 hT lambda F)) (awD hT lambda F) +
    bIg hT (b.comp (c89 hT lambda F))
theorem o58 (hT : 0 ≤ T) (F : aiB iota T) :
    ilk lambda A b hT F =ᵐ[aeL T] fun t =>
      A (aea lambda (awD hT lambda F t))
          (awD hT lambda F t) +
        b (aea lambda (awD hT lambda F t)) := by
  let ev := ContinuousLinearMap.id ℝ (State iota →L[ℝ] State iota)
  let P := A.comp (c89 hT lambda F)
  let Q := b.comp (c89 hT lambda F)
  let H := awD hT lambda F
  filter_upwards [jpO hT ev P H, fH4 hT Q,
    Lp.coeFn_add (product hT ev P H) (bIg hT Q),
    grP hT lambda F, ae_restrict_mem measurableSet_Ioc]
      with t ad7 jG hadd htrace ht
  have hmem : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
  change (product hT ev P H + bIg hT Q) t = _
  rw [hadd, Pi.add_apply, ad7 hmem, jG hmem]
  change A (bSt hT lambda F ⟨t, hmem⟩) (H t) +
    b (bSt hT lambda F ⟨t, hmem⟩) = _
  rw [← htrace hmem]
theorem o57 (hT : 0 ≤ T) (hT1 : T ≤ 1)
    {rho : ℝ} (jD : 0 < rho) (C C0 : NNReal)
    (aPp : cI4 lambda rho C C0
      (fun x => A (aea lambda x) x + b (aea lambda x)))
    (F : aiB iota T)
    (hF : ‖F‖ ≤ (dSL lambda jD
      (fun x => A (aea lambda x) x + b (aea lambda x))
      C C0 aPp).boR) :
    ilk lambda A b hT F =
      (dSL lambda jD
        (fun x => A (aea lambda x) x + b (aea lambda x))
        C C0 aPp).a8U hT F := by
  apply Lp.ext
  filter_upwards [o58 lambda A b hT F,
    (dSL lambda jD
      (fun x => A (aea lambda x) x + b (aea lambda x))
      C C0 aPp).d5z hT F,
    vXR hT hT1 lambda jD
      (fun x => A (aea lambda x) x + b (aea lambda x))
      C C0 aPp F hF] with t z8 boc aix
  exact z8.trans (aix.symm.trans boc.symm)
end Forcing
section v4T
open aw8 byw c1L
  bI6 fRv aUD
universe u
end v4T
end PoincareMT.lAj
end
end
section
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators ENNReal
namespace PoincareMT.lz9
open aw8 byw cgR aUD
  bI6 c1I fRl
  eRw gBo
  h1G bg2 amv
variable {n : ℕ} {M P : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Ql P] [Qr ℝ P]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "I" => 𝓡 n
theorem vUW {U : Set P}
    (dQ : P → Qt I I M M ∞)
    (aaV : Qg (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => dQ q.1 q.2) (U ×ˢ univ))
    (hInv : Qg (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => (dQ q.1).symm q.2) (U ×ˢ univ))
    (V : akQ (n := n) (M := M)) :
    Qg (𝓘(ℝ, P).prod I) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (fun q : P × M => (⟨q.2, cgS (dQ q.1) V q.2⟩ : TangentBundle I M))
      (U ×ˢ univ) := by
  have h := (lAa dQ aaV V).comp
    (contMDiffOn_fst.prodMk hInv) (fun q hq => ⟨hq.1, mem_univ _⟩)
  apply h.congr
  intro q _
  have heq := gBp (dQ q.1) V ((dQ q.1).symm q.2)
  rw [(dQ q.1).apply_symm_apply] at heq
  simp only [Function.comp_def, heq]
  exact Bundle.TotalSpace.ext ((dQ q.1).apply_symm_apply q.2).symm HEq.rfl
variable [T2Space M] [CompactSpace M] {g0 : RiemannianMetric n M} (d : Data g0)
theorem o5O {U : Set P}
    (dQ : P → Qt I I M M ∞)
    (aaV : Qg (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => dQ q.1 q.2) (U ×ˢ univ))
    (hInv : Qg (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => (dQ q.1).symm q.2) (U ×ˢ univ))
    (i a : Fin d.ai1) :
    Qg (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : P × M => db2 d (dQ q.1) i a q.2) (U ×ˢ univ) := by
  have hsnd : Qn (𝓘(ℝ, P).prod (𝓡 n)) (𝓡 n) ∞
      (Prod.snd : P × M → M) := contMDiff_snd
  have hg := (g0.contMDiff.comp hsnd).contMDiffOn (s := U ×ˢ univ)
  have hF := ((d.fields a).contMDiff.comp hsnd).contMDiffOn (s := U ×ˢ univ)
  have hG := vUW dQ aaV hInv (d.fields i)
  have hpair := ContMDiffOn.clm_bundle_apply₂
    (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := Qc I) (E₂ := Qc I) (E₃ := fun _ : M => ℝ)
    (b := Prod.snd) (ψ := fun q : P × M => g0.inner q.2) hg hF hG
  intro q hq
  exact (Bundle.contMDiffWithinAt_totalSpace.mp (hpair q hq)).2
structure cR7 (U : Set P) where
  toFun : P × M → ℝ
  cgU : ∀ p, Qn I 𝓘(ℝ, ℝ) ∞ (fun x => toFun (p, x))
  aoa : Qg (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞ toFun (U ×ˢ univ)
def o5P {U : Set P}
    (c e : cR7 (n := n) (M := M) U) : cR7 (n := n) (M := M) U where
  toFun q := c.toFun q * e.toFun q
  cgU p := (c.cgU p).mul (e.cgU p)
  aoa := c.aoa.mul e.aoa
def vUX {U : Set P} (i : Fin d.ai1)
    (c : cR7 (n := n) (M := M) U) : cR7 (n := n) (M := M) U where
  toFun q := ae1 (d.fields i) (fun x => c.toFun (q.1, x)) q.2
  cgU p := bPK (c.cgU p) (d.fields i)
  aoa := o5Q c.toFun c.aoa (d.fields i)
structure db5 (U : Set P) where
  coefficient : cR7 (n := n) (M := M) U
  word : List (Fin d.ai1)
def o5R {U : Set P} (p : P) (t : db5 d U) :
    baP (n := n) (M := M) (iota := Fin d.ai1) :=
  ⟨fun x => t.coefficient.toFun (p, x), t.coefficient.cgU p, t.word⟩
def c1K {U : Set P} (p : P) (ts : List (db5 d U)) :
    List (baP (n := n) (M := M) (iota := Fin d.ai1)) :=
  ts.map (o5R d p)
def lAb {U : Set P} (c : cR7 (n := n) (M := M) U)
    (ts : List (db5 d U)) : List (db5 d U) :=
  ts.map (fun t => ⟨o5P c t.coefficient, t.word⟩)
def jH3 {U : Set P} (i : Fin d.ai1)
    (ts : List (db5 d U)) : List (db5 d U) :=
  ts.flatMap (fun t => [⟨vUX d i t.coefficient, t.word⟩,
    ⟨t.coefficient, i :: t.word⟩])
def lAc {U : Set P}
    (c : Fin d.ai1 → Fin d.ai1 → cR7 (n := n) (M := M) U)
    (i : Fin d.ai1) (ts : List (db5 d U)) :
    List (db5 d U) :=
  Finset.univ.toList.flatMap (fun a => lAb d (c i a) (jH3 d a ts))
theorem vUY {U : Set P} (p : P)
    (c : cR7 (n := n) (M := M) U) (ts : List (db5 d U)) :
    c1K d p (lAb d c ts) =
      fi7 (fun x => c.toFun (p, x)) (c.cgU p) (c1K d p ts) := by
  simp only [c1K, lAb, fi7, List.map_map]
  rfl
theorem vUZ {U : Set P} (p : P) (i : Fin d.ai1)
    (ts : List (db5 d U)) :
    c1K d p (jH3 d i ts) =
      cR8 d.fields i (c1K d p ts) := by
  simp only [c1K, jH3, cR8,
    List.map_flatMap, List.flatMap_map, List.map_cons, List.map_nil]
  rfl
theorem vU0 {U : Set P} (p : P)
    (c : Fin d.ai1 → Fin d.ai1 → cR7 (n := n) (M := M) U)
    (i : Fin d.ai1) (ts : List (db5 d U)) :
    c1K d p (lAc d c i ts) =
      fRt d.fields (fun j a x => (c j a).toFun (p, x))
        (fun j a => (c j a).cgU p) i (c1K d p ts) := by
  simp only [c1K, lAc, fRt, List.map_flatMap]
  congr 1
  funext a
  exact (vUY d p (c i a) (jH3 d a ts)).trans
    (congrArg (fi7 (fun x => (c i a).toFun (p, x)) ((c i a).cgU p))
      (vUZ d p a ts))
def gBt {U : Set P}
    (c : Fin d.ai1 → Fin d.ai1 → cR7 (n := n) (M := M) U)
    (seed : cR7 (n := n) (M := M) U) :
    List (Fin d.ai1) → List (db5 d U)
  | [] => [⟨seed, []⟩]
  | i :: w => lAc d c i (gBt c seed w)
theorem o5S {U : Set P} (p : P)
    (c : Fin d.ai1 → Fin d.ai1 → cR7 (n := n) (M := M) U)
    (seed : cR7 (n := n) (M := M) U) (w : List (Fin d.ai1)) :
    c1K d p (gBt d c seed w) =
      d9D d.fields (fun j a x => (c j a).toFun (p, x))
        (fun j a => (c j a).cgU p)
        (fun x => seed.toFun (p, x)) (seed.cgU p) w := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [gBt, vU0, ih, d9D]
theorem vU1 {U : Set P}
    (c : Fin d.ai1 → Fin d.ai1 → cR7 (n := n) (M := M) U)
    (seed : cR7 (n := n) (M := M) U) (w : List (Fin d.ai1)) :
    ∀ t ∈ gBt d c seed w, t.word.length ≤ w.length := by
  intro t ht
  have hm : o5R d (0 : P) t ∈ c1K d (0 : P) (gBt d c seed w) :=
    List.mem_map.mpr ⟨t, ht, rfl⟩
  rw [o5S] at hm
  exact ik9 d.fields (fun j a x => (c j a).toFun (0, x))
    (fun j a => (c j a).cgU 0)
    (fun x => seed.toFun (0, x)) (seed.cgU 0) w _ hm
def lAd {U : Set P} (dQ : P → Qt I I M M ∞)
    (aaV : Qg (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => dQ q.1 q.2) (U ×ˢ univ))
    (hInv : Qg (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => (dQ q.1).symm q.2) (U ×ˢ univ))
    (i a : Fin d.ai1) : cR7 (n := n) (M := M) U where
  toFun q := db2 d (dQ q.1) i a q.2
  cgU p := gBq d (dQ p) i a
  aoa := o5O d dQ aaV hInv i a
def o5T {U : Set P} (dQ : P → Qt I I M M ∞)
    (aaV : Qg (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => dQ q.1 q.2) (U ×ˢ univ))
    (hInv : Qg (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => (dQ q.1).symm q.2) (U ×ˢ univ))
    (ab cd : d.agP) (w : List (Fin d.ai1)) : List (db5 d U) :=
  gBt d (lAd d dQ aaV hInv)
    (o5P (lAd d dQ aaV hInv ab.1 cd.1)
      (lAd d dQ aaV hInv ab.2 cd.2)) w
theorem vU2 {U : Set P} (dQ : P → Qt I I M M ∞)
    (aaV : Qg (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => dQ q.1 q.2) (U ×ˢ univ))
    (hInv : Qg (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => (dQ q.1).symm q.2) (U ×ˢ univ))
    (ab cd : d.agP) (w : List (Fin d.ai1)) (p : P) :
    c1K d p (o5T d dQ aaV hInv ab cd w) =
      eRx d (dQ p) ab cd w :=
  o5S d p _ _ w
theorem lAe {U : Set P} (p : P) (ts : List (db5 d U))
    {k : ℕ} (horder : ∀ t ∈ ts, t.word.length ≤ k) :
    ∀ t ∈ c1K d p ts, t.word.length ≤ k := by
  intro t ht
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
  exact horder q hq
variable [Qf M] [Qk M]
theorem vU3 {U : Set P} (hU : IsOpen U)
    (c : cR7 (n := n) (M := M) U) :
    Qm (fun p => bs1 d.charts.measure
      (fun x => c.toFun (p, x)) (c.cgU p)) U := by
  have hc := ContinuousMap.continuousOn_mkD_of_uncurry
    (fun p x => c.toFun (p, x)) 0 c.aoa.continuousOn
  have heq (p : P) : ContinuousMap.mkD (fun x => c.toFun (p, x)) 0 =
      (⟨fun x => c.toFun (p, x), (c.cgU p).continuous⟩ : C(M, ℝ)) :=
    ContinuousMap.mkD_of_continuous (c.cgU p).continuous
  have hs : Qm (fun p =>
      (⟨fun x => c.toFun (p, x), (c.cgU p).continuous⟩ : C(M, ℝ))) U := by
    simpa only [heq] using hc
  exact ((ContinuousLinearMap.mul ℝ ℝ).holderL d.charts.measure (⊤ : ENNReal) 2 2).continuous.comp_continuousOn
    ((ContinuousMap.toLp (⊤ : ENNReal) d.charts.measure ℝ).continuous.comp_continuousOn hs)
theorem vU4 {U : Set P} (hU : IsOpen U)
    (ts : List (db5 d U)) {k : ℕ}
    (horder : ∀ t ∈ ts, t.word.length ≤ k) :
    Qm (fun p => bPM d.charts.measure (c1K d p ts)
      (lAe d p ts horder)) U := by
  induction ts with
  | nil => exact continuousOn_const
  | cons t ts ih =>
    change ContinuousOn (fun p =>
      (bs1 d.charts.measure (fun x => t.coefficient.toFun (p, x))
        (t.coefficient.cgU p)).comp
          (ContinuousLinearMap.proj (aui t.word (horder t List.mem_cons_self))) +
      bPM d.charts.measure (c1K d p ts)
        (lAe d p ts (fun s hs => horder s (List.mem_cons_of_mem t hs)))) U
    exact ((vU3 d hU t.coefficient).clm_comp continuousOn_const).add
      (ih (fun s hs => horder s (List.mem_cons_of_mem t hs)))
theorem vU5 {U : Set P} (hU : IsOpen U)
    (dQ : P → Qt I I M M ∞)
    (aaV : Qg (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => dQ q.1 q.2) (U ×ˢ univ))
    (hInv : Qg (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => (dQ q.1).symm q.2) (U ×ˢ univ))
    (k : ℕ) (ab cd : d.agP) (w : List (Fin d.ai1)) (hw : w.length ≤ k) :
    Qm (fun p => bPM d.charts.measure (eRx d (dQ p) ab cd w)
      (fun t ht => (jH1 d (dQ p) ab cd w t ht).trans hw)) U := by
  let ts := o5T d dQ aaV hInv ab cd w
  have ho : ∀ t ∈ ts, t.word.length ≤ k :=
    fun t ht => (vU1 d _ _ w t ht).trans hw
  have hc := vU4 d hU ts ho
  have heq (p : P) : bPM d.charts.measure (c1K d p ts) (lAe d p ts ho) =
      bPM d.charts.measure (eRx d (dQ p) ab cd w)
        (fun t ht => (jH1 d (dQ p) ab cd w t ht).trans hw) := by
    congr 1
    exact vU2 d dQ aaV hInv ab cd w p
  simpa only [heq] using hc
theorem o5U {U : Set P} (hU : IsOpen U)
    (dQ : P → Qt I I M M ∞)
    (aaV : Qg (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => dQ q.1 q.2) (U ×ˢ univ))
    (hInv : Qg (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => (dQ q.1).symm q.2) (U ×ˢ univ))
    (k : ℕ) (ab : d.agP) (w : List (Fin d.ai1)) (hw : w.length ≤ k) :
    Qm (fun p => cIY d (dQ p) k ab w hw) U := by
  apply continuousOn_finsetSum
  intro cd _
  exact (vU5 d hU dQ aaV hInv k ab cd w hw).clm_comp
    continuousOn_const
section vU6
variable {U N : Set P} (hU : IsOpen U) (hNU : N ⊆ U)
  (dQ : P → Qt (𝓡 n) (𝓡 n) M M ∞)
  (aaV : Qg (𝓘(ℝ, P).prod (𝓡 n)) (𝓡 n) ∞
    (fun q : P × M => dQ q.1 q.2) (U ×ˢ univ))
  (hInv : Qg (𝓘(ℝ, P).prod (𝓡 n)) (𝓡 n) ∞
    (fun q : P × M => (dQ q.1).symm q.2) (U ×ˢ univ))
  {C : ℝ≥0∞} (hC : C ≠ ⊤)
  (hdom : ∀ p ∈ N, d.charts.measure.map (dQ p) ≤ C • d.charts.measure)
include hU hNU aaV hInv
theorem vU7 (k : ℕ) :
    Qq (fun q : N × bPL d k =>
      fi5 d (dQ q.1) hC (hdom q.1 q.1.property) k q.2) := by
  have acg : Qq (fun q : N × M => dQ q.1 q.2) :=
    aaV.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun q => ⟨hNU q.1.property, mem_univ _⟩)
  have hscalar : Qq (fun q : N × Lp ℝ 2 d.charts.measure =>
      b98 (dQ q.1) (dQ q.1).continuous.measurable.aemeasurable
        hC (hdom q.1 q.1.property) q.2) :=
    vUJ d (fun p : N => dQ p) hC
      (fun p => hdom p p.property) acg
  simp only [fi5, ContinuousLinearMap.coe_pi', ContinuousLinearMap.comp_apply]
  apply continuous_pi
  intro ab
  apply continuous_pi
  intro w
  have hw : (List.ofFn w.2).length ≤ k := by
    simpa only [List.length_ofFn] using Nat.le_of_lt_succ w.1.isLt
  have aeP : Qq (fun p : N =>
      cIY d (dQ p) k ab (List.ofFn w.2) hw) :=
    (o5U d hU dQ aaV hInv k ab (List.ofFn w.2) hw).comp_continuous
      continuous_subtype_val (fun p => hNU p.property)
  have anc : Qq (fun q : N × bPL d k =>
      (q.1, cIY d (dQ q.1) k ab (List.ofFn w.2) hw q.2)) :=
    continuous_fst.prodMk ((aeP.comp continuous_fst).clm_apply continuous_snd)
  simpa only [Function.comp_def] using hscalar.comp anc
theorem lAf (L : aXl d.charts) (r : ℕ) :
    Qq (fun q : N × State d.awV =>
      aTA d (dQ q.1) hC (hdom q.1 q.1.property) L r q.2) := by
  have h := vU7 d hU hNU dQ aaV hInv hC hdom (2 * r)
  have anc : Qq (fun q : N × State d.awV =>
      (q.1, d9E d L (2 * r) (2 * r) le_rfl q.2)) :=
    continuous_fst.prodMk
      ((d9E d L (2 * r) (2 * r) le_rfl).continuous.comp continuous_snd)
  have aWX := h.comp anc
  simpa only [aTA, ContinuousLinearMap.comp_apply, Function.comp_def] using
    (b6m d r).continuous.comp aWX
end vU6
theorem vU8 (dQ : Qt I I M M ∞)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hdom : d.charts.measure.map dQ ≤ C • d.charts.measure)
    (k : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (aeP : ∀ (ab : d.agP) (w : aTB (Fin d.ai1) k),
      ‖cIY d dQ k ab (List.ofFn w.2)
        (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ w.1.isLt)‖ ≤ B) :
    ‖fi5 d dQ hC hdom k‖ ≤ C.toReal ^ (1 / (2 : ℝ≥0∞)).toReal * B := by
  let K := C.toReal ^ (1 / (2 : ℝ≥0∞)).toReal
  have hK : 0 ≤ K := Real.rpow_nonneg ENNReal.toReal_nonneg _
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK hB)
  intro Q
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hK hB) (norm_nonneg Q))).mpr
  intro ab
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hK hB) (norm_nonneg Q))).mpr
  intro w
  have hw : (List.ofFn w.2).length ≤ k := by
    simpa only [List.length_ofFn] using Nat.le_of_lt_succ w.1.isLt
  change ‖b98 dQ dQ.continuous.measurable.aemeasurable hC hdom
    (cIY d dQ k ab (List.ofFn w.2) hw Q)‖ ≤ _
  calc
    _ ≤ K * ‖cIY d dQ k ab (List.ofFn w.2) hw Q‖ :=
      k4x dQ dQ.continuous.measurable.aemeasurable hC hdom _
    _ ≤ K * (B * ‖Q‖) := mul_le_mul_of_nonneg_left
      (((cIY d dQ k ab (List.ofFn w.2) hw).le_opNorm Q).trans
        (mul_le_mul_of_nonneg_right (aeP ab w) (norm_nonneg Q))) hK
    _ = _ := by rw [mul_assoc]
theorem o5V (L : aXl d.charts)
    (dQ : Qt I I M M ∞) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hdom : d.charts.measure.map dQ ≤ C • d.charts.measure) (r : ℕ)
    {B : ℝ} (hB : 0 ≤ B)
    (aeP : ∀ (ab : d.agP) (w : aTB (Fin d.ai1) (2 * r)),
      ‖cIY d dQ (2 * r) ab (List.ofFn w.2)
        (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ w.1.isLt)‖ ≤ B) :
    ‖aTA d dQ hC hdom L r‖ ≤
      ‖b6m d r‖ * ((C.toReal ^ (1 / (2 : ℝ≥0∞)).toReal * B) *
        ‖d9E d L (2 * r) (2 * r) le_rfl‖) := by
  apply ((b6m d r).opNorm_comp_le _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact ((fi5 d dQ hC hdom (2 * r)).opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_right (vU8 d dQ hC hdom (2 * r) hB aeP)
      (norm_nonneg _))
theorem o5W {U : Set P} (hU : IsOpen U) (hzero : (0 : P) ∈ U)
    (dQ : P → Qt I I M M ∞)
    (aaV : Qg (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => dQ q.1 q.2) (U ×ˢ univ))
    (hInv : Qg (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => (dQ q.1).symm q.2) (U ×ˢ univ)) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ p in 𝓝 (0 : P),
      ∀ (ab : d.agP) (w : aTB (Fin d.ai1) k),
        ‖cIY d (dQ p) k ab (List.ofFn w.2)
          (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ w.1.isLt)‖ ≤ B := by
  classical
  let b (ab : d.agP) (w : aTB (Fin d.ai1) k) :=
    ‖cIY d (dQ 0) k ab (List.ofFn w.2)
      (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ w.1.isLt)‖ + 1
  let B : ℝ := ∑ ab : d.agP, ∑ w : aTB (Fin d.ai1) k, b ab w
  have hb (ab : d.agP) (w : aTB (Fin d.ai1) k) : 0 ≤ b ab w := by
    dsimp [b]
    positivity
  have hbB (ab : d.agP) (w : aTB (Fin d.ai1) k) : b ab w ≤ B :=
    (Finset.single_le_sum (fun v _ => hb ab v) (Finset.mem_univ w)).trans
      (Finset.single_le_sum (fun cd _ => Finset.sum_nonneg (fun v _ => hb cd v))
        (Finset.mem_univ ab))
  refine ⟨B, Finset.sum_nonneg (fun ab _ => Finset.sum_nonneg (fun w _ => hb ab w)), ?_⟩
  apply Filter.eventually_all.mpr
  intro ab
  apply Filter.eventually_all.mpr
  intro w
  have hw : (List.ofFn w.2).length ≤ k := by
    simpa only [List.length_ofFn] using Nat.le_of_lt_succ w.1.isLt
  have hc := (o5U d hU dQ aaV hInv k ab
    (List.ofFn w.2) hw).continuousAt (hU.mem_nhds hzero)
  have hlt : ‖cIY d (dQ 0) k ab (List.ofFn w.2) hw‖ < b ab w := by
    dsimp [b]
    linarith
  filter_upwards [hc.norm (Iio_mem_nhds hlt)] with p hp
  exact hp.le.trans (hbB ab w)
theorem vU9 (L : aXl d.charts)
    {U : Set P} (hU : IsOpen U) (hzero : (0 : P) ∈ U)
    (dQ : P → Qt I I M M ∞) (aro : dQ 0 = Diffeomorph.refl I M ∞)
    (aaV : Qg (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => dQ q.1 q.2) (U ×ˢ univ))
    (hInv : Qg (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => (dQ q.1).symm q.2) (U ×ˢ univ)) (r : ℕ) :
    ∃ C : ℝ≥0∞, ∃ hC : C ≠ ⊤, ∃ V : Set P,
      IsOpen V ∧ (0 : P) ∈ V ∧ V ⊆ U ∧
      ∃ hdom : ∀ p ∈ V, d.charts.measure.map (dQ p) ≤ C • d.charts.measure,
        Qq (fun q : V × State d.awV =>
          aTA d (dQ q.1) hC (hdom q.1 q.1.property) L r q.2) ∧
        ∃ K : ℝ, 0 ≤ K ∧ ∀ p : V,
          ‖aTA d (dQ p) hC (hdom p p.property) L r‖ ≤ K := by
  obtain ⟨C, hC, N, hN, vVa⟩ := vUH d L dQ aro
    (fun x => hInv.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hzero, mem_univ x⟩))
  obtain ⟨B, hB, hbound⟩ := o5W d hU hzero dQ aaV hInv (2 * r)
  have ae3 : {p | p ∈ U ∧ p ∈ N ∧
      ∀ (ab : d.agP) (w : aTB (Fin d.ai1) (2 * r)),
        ‖cIY d (dQ p) (2 * r) ab (List.ofFn w.2)
          (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ w.1.isLt)‖ ≤ B} ∈ 𝓝 0 :=
    Filter.inter_mem (hU.mem_nhds hzero) (Filter.inter_mem hN hbound)
  obtain ⟨V, asj, hVo, h0V⟩ := mem_nhds_iff.mp ae3
  have hVU : V ⊆ U := fun p hp => (asj hp).1
  have hdom : ∀ p ∈ V, d.charts.measure.map (dQ p) ≤ C • d.charts.measure :=
    fun p hp => vVa p (asj hp).2.1
  refine ⟨C, hC, V, hVo, h0V, hVU, hdom,
    lAf d hU hVU dQ aaV hInv hC hdom L r,
    ‖b6m d r‖ * ((C.toReal ^ (1 / (2 : ℝ≥0∞)).toReal * B) *
      ‖d9E d L (2 * r) (2 * r) le_rfl‖), ?_, ?_⟩
  · exact mul_nonneg (norm_nonneg _)
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) hB) (norm_nonneg _))
  · intro p
    exact o5V d L (dQ p) hC (hdom p p.property) r hB
      (asj p.property).2.2
theorem o5X (L : aXl d.charts)
    (dQ : P → Qt I I M M ∞) {C : ℝ≥0∞} (hC : C ≠ ⊤) {V : Set P}
    (hdom : ∀ p ∈ V, d.charts.measure.map (dQ p) ≤ C • d.charts.measure) (r : ℕ)
    (awx : Qq (fun q : V × State d.awV =>
      aTA d (dQ q.1) hC (hdom q.1 q.1.property) L r q.2))
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ p : V, ‖aTA d (dQ p) hC (hdom p p.property) L r‖ ≤ K)
    (μ : Measure ℝ) :
    Qq (fun q : V × Lp (State d.awV) 2 μ =>
      (aTA d (dQ q.1) hC (hdom q.1 q.1.property) L r).compLpL 2 μ q.2) := by
  let A (p : V) := aTA d (dQ p) hC (hdom p p.property) L r
  apply continuous_prod_of_continuous_lipschitzWith' _ (⟨K, hK⟩ : NNReal)
  · intro p
    exact ContinuousLinearMap.lipschitzWith_of_opNorm_le (K := (⟨K, hK⟩ : NNReal))
      ((ContinuousLinearMap.norm_compLpL_le (A p)).trans (hbound p))
  · intro F
    apply continuous_iff_continuousAt.mpr
    intro p0
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    let f (p : V) (t : ℝ) : ℝ := ‖A p (F t) - A p0 (F t)‖ ^ 2
    let b (t : ℝ) : ℝ := (K + K) ^ 2 * ‖F t‖ ^ 2
    have hmeas (p : V) : AEStronglyMeasurable (f p) μ :=
      (((A p).continuous.comp_aestronglyMeasurable (Lp.memLp F).aestronglyMeasurable).sub
        ((A p0).continuous.comp_aestronglyMeasurable (Lp.memLp F).aestronglyMeasurable)).norm.pow 2
    have hb : Integrable b μ :=
      ((Lp.memLp F).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul _
    have vVb (p : V) (t : ℝ) : ‖f p t‖ ≤ b t := by
      have hn : ‖A p (F t) - A p0 (F t)‖ ≤ (K + K) * ‖F t‖ := by
        calc
          _ ≤ ‖A p (F t)‖ + ‖A p0 (F t)‖ := norm_sub_le _ _
          _ ≤ K * ‖F t‖ + K * ‖F t‖ := add_le_add
            (((A p).le_opNorm (F t)).trans
              (mul_le_mul_of_nonneg_right (hbound p) (norm_nonneg _)))
            (((A p0).le_opNorm (F t)).trans
              (mul_le_mul_of_nonneg_right (hbound p0) (norm_nonneg _)))
          _ = _ := (add_mul _ _ _).symm
      change ‖‖A p (F t) - A p0 (F t)‖ ^ 2‖ ≤ _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa only [b, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hn 2
    have hlim (t : ℝ) : Tendsto (fun p => f p t) (𝓝 p0) (𝓝 (0 : ℝ)) := by
      have hc := awx.comp (continuous_id.prodMk (continuous_const (y := F t)))
      simpa only [Function.comp_def, id_eq, A, f, sub_self, norm_zero,
        zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
        ((hc.tendsto  p0).sub_const (A p0 (F t))).norm.pow 2
    have hint : Tendsto (fun p => ∫ t, f p t ∂μ) (𝓝 p0) (𝓝 (0 : ℝ)) := by
      simpa only [integral_zero] using
        tendsto_integral_filter_of_dominated_convergence (μ := μ) b
          (Eventually.of_forall hmeas)
          (Eventually.of_forall (fun p => Eventually.of_forall (vVb p))) hb
          (Eventually.of_forall hlim)
    have hid (p : V) : ‖(A p).compLpL 2 μ F - (A p0).compLpL 2 μ F‖ ^ 2 =
        ∫ t, f p t ∂μ := by
      rw [fc1]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub ((A p).compLpL 2 μ F) ((A p0).compLpL 2 μ F),
        (A p).coeFn_compLpL F, (A p0).coeFn_compLpL F] with t ht hp hp0
      simp only [ht, Pi.sub_apply, hp, hp0, f]
    have hsq : Tendsto (fun p => ‖(A p).compLpL 2 μ F - (A p0).compLpL 2 μ F‖ ^ 2)
        (𝓝 p0) (𝓝 (0 : ℝ)) := by simpa only [hid] using hint
    have hn := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hn
end PoincareMT.lz9
end
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
namespace PoincareMT.aaE.aun
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
noncomputable def axb {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (α : ℝ → M) (s : ℝ) : ℝ :=
  2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (α s) +
    (1 / 2 : ℝ) * (F.metric (T - s ^ 2)).inner (α s)
      (jV (n := n) α s) (jV (n := n) α s)
noncomputable def chR {J : Set ℝ} (F : bY n M J)
    (T tau : ℝ) (α : ℝ → M) : ℝ :=
  ∫ s in 0..Real.sqrt tau, axb F T α s
theorem qg6 {J : Set ℝ} {F : bY n M J}
    {T tau : ℝ} (p : adA F T 0 tau)
    {s : ℝ} (hs : s ∈ Ioo 0 (Real.sqrt tau)) :
    axb F T (fun r => p.curve (r ^ 2)) s =
      aBX F T p.curve (s ^ 2) * (2 * s) := by
  have htime : s ^ 2 ∈ Ioo 0 tau :=
    ⟨sq_pos_of_pos hs.1, (Real.lt_sqrt hs.1.le).mp hs.2⟩
  have hreg := (p.regular _ htime).contMDiffAt (isOpen_Ioo.mem_nhds htime)
  have abx := edJ (hreg.mdifferentiableAt one_ne_zero)
  unfold axb aBX
  rw [Real.sqrt_sq hs.1.le, abx]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring
theorem fpj {J : Set ℝ} {F : bY n M J}
    {T tau : ℝ} (p : adA F T 0 tau) :
    IntervalIntegrable (axb F T (fun r => p.curve (r ^ 2)))
      volume 0 (Real.sqrt tau) ∧
    chR F T tau (fun r => p.curve (r ^ 2)) =
      ag4 F T 0 tau p.curve := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ => r ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have hn : ∀ s ∈ uIoo 0 (Real.sqrt tau), 0 ≤ 2 * s := by
    intro s hs
    rw [uIoo_of_le (Real.sqrt_nonneg tau)] at hs
    exact mul_nonneg (by norm_num) hs.1.le
  have ht : IntervalIntegrable
      (fun s => aBX F T p.curve (s ^ 2) * (2 * s))
      volume 0 (Real.sqrt tau) := by
    apply (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
      (f := fun s : ℝ => s ^ 2) (f' := fun s => 2 * s)
      (g := aBX F T p.curve)
      (continuous_id.pow 2).continuousOn (fun s _ => hd s) hn).mpr
    simpa only [zero_pow two_ne_zero, Real.sq_sqrt p.ordered.le] using p.a1G
  refine ⟨?_, ?_⟩
  · apply ht.congr_uIoo
    intro s hs
    rw [uIoo_of_le (Real.sqrt_nonneg tau)] at hs
    exact (qg6 p hs).symm
  · have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := fun s : ℝ => s ^ 2) (f' := fun s => 2 * s)
      (g := aBX F T p.curve)
      (continuous_id.pow 2).continuousOn (fun s _ => hd s) hn
    calc
      _ = ∫ s in 0..Real.sqrt tau,
          aBX F T p.curve (s ^ 2) * (2 * s) :=
        intervalIntegral.integral_congr_Ioo_of_le (Real.sqrt_nonneg tau)
          (fun _ hs => qg6 p hs)
      _ = _ := by
        simpa only [Function.comp_def, zero_pow two_ne_zero,
          Real.sq_sqrt p.ordered.le, ag4] using hsub
end PoincareMT.aaE.aun
end
section
open Set
namespace PoincareMT.aaE.aun
theorem eQU {X E : Type*} [Qb X]
    [Ql E] [Qr ℝ E] [FiniteDimensional ℝ E]
    {K : Set X} (hK : Qi K) (B : X → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : Qm B K)
    (hpos : ∀ x ∈ K, ∀ v : E, v ≠ 0 → 0 < B x v v) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v : E, c * ‖v‖ ^ 2 ≤ B x v v := by
  have hcont : Qm (fun z : X × E ↦ B z.1 z.2 z.2)
      (K ×ˢ Metric.sphere (0 : E) 1) :=
    ((hB.comp continuous_fst.continuousOn (fun z hz ↦ hz.1)).clm_apply
      continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
  obtain ⟨c, hc, hmin⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).exists_forall_le'
    hcont (fun z hz ↦ hpos z.1 hz.1 z.2 (by
      intro hv
      simpa [hv] using hz.2))
  refine ⟨c, hc, ?_⟩
  intro x hx v
  by_cases hv : v = 0
  · simp [hv]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let w : E := ‖v‖⁻¹ • v
  have hw : w ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm]
    simp [w, norm_smul, hn]
  have h := mul_le_mul_of_nonneg_left (hmin (x, w) ⟨hx, hw⟩) (sq_nonneg ‖v‖)
  calc
    c * ‖v‖ ^ 2 = ‖v‖ ^ 2 * c := mul_comm _ _
    _ ≤ ‖v‖ ^ 2 * B x w w := h
    _ = B x v v := by
      simp only [w, map_smul, smul_apply, smul_eq_mul]
      field_simp
end PoincareMT.aaE.aun
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aaE.aun
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
noncomputable def bBb (g : RiemannianMetric n M) (x y : M) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
  (trivializationAt
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (fun z : M ↦ Qc (𝓡 n) z →L[ℝ] Qc (𝓡 n) z →L[ℝ] ℝ) x
    (Bundle.TotalSpace.mk' _ y (g.inner y))).2
theorem cCW (g : RiemannianMetric n M) {x y : M}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (v w : Qa ℝ (Fin n)) :
    bBb g x y v w = g.inner y
      ((trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x).symmL ℝ y v)
      ((trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x).symmL ℝ y w) := by
  have hb : y ∈
      (trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x).baseSet := hy
  unfold bBb
  rw [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ hb hb (Set.mem_univ y)]
  simp only [Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_coe, id_eq,
    Bundle.Trivialization.symmL_apply _ hb]
theorem eug (g : RiemannianMetric n M) {x y : M}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (v : Qa ℝ (Fin n)) (hv : v ≠ 0) :
    0 < bBb g x y v v := by
  rw [cCW g hy]
  apply g.pos
  intro hz
  apply hv
  have h := Bundle.Trivialization.continuousLinearMapAt_symmL (R := ℝ)
    (trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x) hy v
  rw [hz, map_zero] at h
  exact h.symm
theorem mjj (g : RiemannianMetric n M) (x : M) :
    Qm (bBb g x) (chartAt (Qa ℝ (Fin n)) x).source := by
  let e := trivializationAt
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (fun z : M ↦ Qc (𝓡 n) z →L[ℝ] Qc (𝓡 n) z →L[ℝ] ℝ) x
  apply continuous_snd.comp_continuousOn (e.continuousOn.comp
    g.contMDiff.continuous.continuousOn ?_)
  intro y hy
  have hb : y ∈ e.baseSet := by
    change y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source ∩
      ((chartAt (Qa ℝ (Fin n)) x).source ∩ univ)
    exact ⟨hy, hy, mem_univ y⟩
  exact (Bundle.Trivialization.mem_source e).mpr hb
theorem mjk {J : Set ℝ} (F : bY n M J) (x : M) :
    Qm (fun z : ℝ × M ↦ bBb (F.metric z.1) x z.2)
      (J ×ˢ (chartAt (Qa ℝ (Fin n)) x).source) := by
  let e := trivializationAt
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (fun z : M ↦ Qc (𝓡 n) z →L[ℝ] Qc (𝓡 n) z →L[ℝ] ℝ) x
  apply continuous_snd.comp_continuousOn (e.continuousOn.comp
    (F.smooth.continuousOn.mono (prod_mono Subset.rfl (subset_univ _))) ?_)
  intro z hz
  have hb : z.2 ∈ e.baseSet := by
    change z.2 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source ∩
      ((chartAt (Qa ℝ (Fin n)) x).source ∩ univ)
    exact ⟨hz.2, hz.2, mem_univ _⟩
  exact (Bundle.Trivialization.mem_source e).mpr hb
noncomputable def a4H {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (x : M) (z : ℝ × M) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • bBb (F.metric (T - z.1 ^ 2)) x z.2
theorem cT4 {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (x : M) {a b : ℝ} {K : Set M}
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J)
    (hsrc : K ⊆ (chartAt (Qa ℝ (Fin n)) x).source) :
    Qm (a4H F T x) (Icc a b ×ˢ K) := by
  let φ : ℝ × M → ℝ × M := fun z ↦ (T - z.1 ^ 2, z.2)
  have hφ : Qm φ (Icc a b ×ˢ K) := by
    exact ((continuous_const.sub (continuous_fst.pow 2)).prodMk continuous_snd).continuousOn
  have eXq : MapsTo φ (Icc a b ×ˢ K)
      (J ×ˢ (chartAt (Qa ℝ (Fin n)) x).source) := by
    intro z hz
    exact ⟨htime z.1 hz.1, hsrc hz.2⟩
  have hc := (mjk F x).comp hφ eXq
  exact (continuousOn_const : Qm (fun _ : ℝ × M ↦ (1 / 2 : ℝ))
      (Icc a b ×ˢ K)).smul hc
theorem miU {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (x : M) (s : ℝ) {y : M}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (v : Qa ℝ (Fin n)) : 0 ≤ a4H F T x (s, y) v v := by
  change 0 ≤ (1 / 2 : ℝ) * bBb (F.metric (T - s ^ 2)) x y v v
  apply mul_nonneg (by norm_num)
  by_cases hv : v = 0
  · simp [hv]
  · exact (eug _ hy v hv).le
theorem dGf {α : ℝ → M} {x : M} {s : ℝ}
    (hs : α s ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (hα : Qs (𝓘(ℝ, ℝ)) (𝓡 n) α s) :
    deriv ((extChartAt (𝓡 n) x) ∘ α) s =
      (trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x).continuousLinearMapAt
        ℝ (α s) (jV (n := n) α s) := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hs]
  have h := mfderiv_comp_apply s (mdifferentiableAt_extChartAt hs) hα 1
  rw [mfderiv_eq_fderiv] at h
  change (fderiv ℝ ((extChartAt (𝓡 n) x) ∘ α) s) 1 = _ at h
  exact h
theorem f1z (g : RiemannianMetric n M) {α : ℝ → M} {x : M} {s : ℝ}
    (hs : α s ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (hα : Qs (𝓘(ℝ, ℝ)) (𝓡 n) α s) :
    bBb g x (α s) (deriv ((extChartAt (𝓡 n) x) ∘ α) s)
      (deriv ((extChartAt (𝓡 n) x) ∘ α) s) = apu g α s := by
  rw [cCW g hs, dGf hs hα,
    Bundle.Trivialization.symmL_continuousLinearMapAt _ hs]
  rfl
open MeasureTheory Filter
open scoped intervalIntegral
theorem iD4 (g : RiemannianMetric n M) (x : M)
    {K : Set M} (hK : Qi K)
    (hsrc : K ⊆ (chartAt (Qa ℝ (Fin n)) x).source) :
    ∃ c : ℝ, 0 < c ∧ ∀ {a b C : ℝ} (_hab : a ≤ b) (α : ℝ → M),
      Qg (𝓘(ℝ, ℝ)) (𝓡 n) 1 α (Ioo a b) → MapsTo α (Icc a b) K →
      IntervalIntegrable (apu g α) volume a b →
      (∫ s in a..b, apu g α s) ≤ C →
      ∃ hLp : MemLp (deriv ((extChartAt (𝓡 n) x) ∘ α)) 2 (volume.restrict (Icc a b)),
        ‖hLp.toLp (deriv ((extChartAt (𝓡 n) x) ∘ α))‖ ≤ Real.sqrt (c⁻¹ * C) := by
  obtain ⟨c, hc, atg⟩ := eQU hK (bBb g x)
    ((mjj g x).mono hsrc)
    (fun y hy v hv ↦ eug g (hsrc hy) v hv)
  refine ⟨c, hc, ?_⟩
  intro a b C hab α hα hαK hE hbound
  let d := deriv ((extChartAt (𝓡 n) x) ∘ α)
  have hd : AEStronglyMeasurable d (volume.restrict (Icc a b)) :=
    aestronglyMeasurable_deriv _ _
  have hq : IntegrableOn (apu g α) (Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hE
  have hpoint : ∀ᵐ s ∂volume.restrict (Icc a b),
      ‖d s‖ ^ 2 ≤ c⁻¹ * apu g α s := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hm := ((hα s hs).contMDiffAt (isOpen_Ioo.mem_nhds hs)).mdifferentiableAt
      (by norm_num)
    have hb := atg (α s) (hαK (Ioo_subset_Icc_self hs)) (d s)
    rw [f1z g (hsrc (hαK (Ioo_subset_Icc_self hs))) hm] at hb
    calc
      ‖d s‖ ^ 2 = c⁻¹ * (c * ‖d s‖ ^ 2) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      _ ≤ c⁻¹ * apu g α s := mul_le_mul_of_nonneg_left hb (inv_pos.mpr hc).le
  have hd2 : Integrable (fun s ↦ ‖d s‖ ^ 2) (volume.restrict (Icc a b)) := by
    apply (hq.const_mul c⁻¹).mono' (hd.norm.pow 2)
    filter_upwards [hpoint] with s hs
    change |‖d s‖ ^ 2| ≤ c⁻¹ * apu g α s
    simpa only [abs_of_nonneg (sq_nonneg ‖d s‖)] using hs
  have hLp : MemLp d 2 (volume.restrict (Icc a b)) :=
    (memLp_two_iff_integrable_sq_norm hd).mpr hd2
  refine ⟨hLp, Real.le_sqrt_of_sq_le ?_⟩
  have hnorm : ‖hLp.toLp d‖ ^ 2 = ∫ s in Icc a b, ‖d s‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hLp.coeFn_toLp] with s hs
    rw [hs, real_inner_self_eq_norm_sq]
  rw [hnorm]
  calc
    _ ≤ ∫ s in Icc a b, c⁻¹ * apu g α s :=
      integral_mono_ae hd2 (hq.const_mul c⁻¹) hpoint
    _ = c⁻¹ * ∫ s in a..b, apu g α s := by
      rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hab]
    _ ≤ c⁻¹ * C := mul_le_mul_of_nonneg_left hbound (inv_pos.mpr hc).le
end PoincareMT.aaE.aun
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.oz
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  [Qf M] [Qk M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qj M]
theorem fqd (K : oz 2 M) :
    Qn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M =>
        2 * z.1 ^ 2 * (K.flow.connection (0 - z.1 ^ 2)).aF z.2) := by
  intro z
  let B : ℝ := |z.1| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have htime : -(B ^ 2 + 1) < 0 := by nlinarith [sq_nonneg B]
  let F := Poincare.Geometry.bY.ad8.asr K.flow
    (show Icc (-(B ^ 2 + 1)) 0 ⊆ Iic 0 from fun _ ht => ht.2) ordConnected_Icc
    ⟨-(B ^ 2 + 1), ⟨le_rfl, htime.le⟩, 0, ⟨htime.le, le_rfl⟩, htime.ne⟩
  have u7 : Qn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun w : ℝ × M => (0 - w.1 ^ 2, w.2)) :=
    (contMDiff_const.sub (contMDiff_fst.pow 2)).prodMk contMDiff_snd
  have hscalar : Qg (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      (fun w : ℝ × M => (K.flow.connection (0 - w.1 ^ 2)).aF w.2)
      (Ioo (-B) B ×ˢ univ) := by
    change ContMDiffOn _ _ ∞
      ((fun w : ℝ × M => (F.connection w.1).aF w.2) ∘
        fun w : ℝ × M => (0 - w.1 ^ 2, w.2)) _
    apply (F.j3t htime).comp u7.contMDiffOn
    intro w hw
    have hsq : w.1 ^ 2 < B ^ 2 := by
      simpa only [sq_abs] using
        (sq_lt_sq₀ (abs_nonneg w.1) hB.le).mpr (abs_lt.mpr hw.1)
    exact ⟨⟨by nlinarith, by nlinarith [sq_nonneg w.1]⟩, mem_univ _⟩
  have hz : z ∈ Ioo (-B) B ×ˢ (univ : Set M) :=
    ⟨abs_lt.mp (show |z.1| < B by dsimp [B]; linarith), mem_univ _⟩
  have hs := (hscalar z hz).contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz)
  exact (contMDiffAt_const.mul (contMDiffAt_fst.pow 2)).mul hs
end PoincareMT.oz
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qf M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qj M]
theorem zc9
    {S : akq 3 M} {G : apL S}
    (C : cig G) :
    jJH (eR1.edK C) := by
  obtain ⟨certificate⟩ := zdr C
  exact ⟨⟨.qhD certificate, trivial⟩⟩
end PoincareMT
end
section
noncomputable section
open Set Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
variable {C : Type*} [Qb C]
  [Qd (Qa ℝ (Fin 2)) C] [Qe (𝓡 2) ∞ C]
  [T2Space C] [T3Space C] [Qj C] [CompactSpace C]
theorem gCG
    (g : RiemannianMetric 2 C) (D : aO g)
    (aeV : aC7 g D) (p : C) :
    0 < D.aF p ∧
      ∃ q : aZ → C,
        Qn (𝓡 2) (𝓡 2) ∞ q ∧ Function.Surjective q ∧
        Qo (𝓡 2) (𝓡 2) ∞ q ∧
        (∀ (x : aZ) (v w : Qc (𝓡 2) x),
          D.aF p * g.inner (q x)
            (mfderiv (𝓡 2) (𝓡 2) q x v) (mfderiv (𝓡 2) (𝓡 2) q x w) =
              2 * (ady 2).inner x v w) ∧
        (Function.Injective q ∨ ∀ x y, q x = q y ↔ y = x ∨ y = -x) := by
  obtain ⟨R, hR, hscalar⟩ :=
    (bXu D).mp aeV
  have hc : 0 < R / 2 := by positivity
  let h := ac3 g (R / 2) hc
  let Dh := asA g D (R / 2) hc
  have hsec (x : C) (v w : Qc (𝓡 2) x)
      (acN : h.inner x v v * h.inner x w w - (h.inner x v w) ^ 2 ≠ 0) :
      h.abj.oH x v w = 1 := by
    have hg : g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 ≠ 0 := by
      intro hz
      apply acN
      change (R / 2 * g.inner x v v) * (R / 2 * g.inner x w w) -
        (R / 2 * g.inner x v w) ^ 2 = 0
      calc
        _ = (R / 2) ^ 2 * (g.inner x v v * g.inner x w w -
          (g.inner x v w) ^ 2) := by ring
        _ = 0 := by rw [hz, mul_zero]
    have heq : h.abj.oH x v w =
        Dh.oH x v w := by
      simp only [aO.oH,
        h.abj.bHY Dh]
      rfl
    rw [heq]
    change (asA g D (R / 2) hc).oH x v w = _
    rw [cN6, D.e8Q x v w hg,
      hscalar]
    field_simp
  obtain ⟨q, hq, hsurj, hlocal, d7⟩ :=
    bY.Splitting.qiY h hsec
  refine ⟨by rw [hscalar]; exact hR, q, hq, hsurj, hlocal, ?_,
    bY.Splitting.mmW h q hlocal d7⟩
  intro x v w
  have hm := d7 x v w
  change R / 2 * g.inner (q x) (mfderiv (𝓡 2) (𝓡 2) q x v)
    (mfderiv (𝓡 2) (𝓡 2) q x w) = (ady 2).inner x v w at hm
  rw [hscalar]
  linarith
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem p6I
    (g : RiemannianMetric 2 C) (G : RiemannianMetric 3 M)
    (D : aO g) (DG : aO G)
    (aeV : aC7 g D)
    (e : (C × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ M)
    (d7 : ∀ (z : C × ℝ) (v w : Qc ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
      G.inner (e z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
          g.inner z.1 v.1 w.1 + v.2 * w.2)
    (p : M) :
    0 < DG.aF p ∧
      ((∃ (Φ : e8 ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ M)
          (q : aZ), Φ (q, 0) = p ∧
          (fun z v w => DG.aF p * oP G Φ z v w) =
            ada 0) ∨
        ∃ q : aZ → C,
          Qn (𝓡 2) (𝓡 2) ∞ q ∧ Function.Surjective q ∧
          Qo (𝓡 2) (𝓡 2) ∞ q ∧
          (∀ (x : aZ) (v w : Qc (𝓡 2) x),
            DG.aF p * g.inner (q x)
              (mfderiv (𝓡 2) (𝓡 2) q x v) (mfderiv (𝓡 2) (𝓡 2) q x w) =
                2 * (ady 2).inner x v w) ∧
          ∀ x y, q x = q y ↔ y = x ∨ y = -x) := by
  have heq : DG.aF p = D.aF (e.symm p).1 := by
    simpa only [e.apply_symm_apply] using
      g.d34 G D DG e d7 (e.symm p)
  obtain ⟨hpos, q, hq, hsurj, hlocal, aiA, eSm⟩ :=
    gCG g D aeV (e.symm p).1
  have hR : 0 < DG.aF p := heq.symm ▸ hpos
  have hnorm (x : aZ) (v w : Qc (𝓡 2) x) :
      DG.aF p * g.inner (q x)
        (mfderiv (𝓡 2) (𝓡 2) q x v) (mfderiv (𝓡 2) (𝓡 2) q x w) =
          2 * (ady 2).inner x v w := by
    rw [heq]
    exact aiA x v w
  refine ⟨hR, ?_⟩
  rcases eSm with hinj | zgP
  · let a := hlocal.diffeomorphOfBijective ⟨hinj, hsurj⟩
    obtain ⟨Φ, x, _, _, hcenter, bEK⟩ :=
      pgh G g e d7 hR a hnorm p
    exact Or.inl ⟨Φ, x, hcenter, bEK⟩
  · exact Or.inr ⟨q, hq, hsurj, hlocal, hnorm, zgP⟩
end PoincareMT
end
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.bY.Splitting
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M] [Qj M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
omit [T3Space M] in
theorem ivd (D : aO g)
    (hc : IsCoveringMap (am7 D))
    (hcard : ∀ x, Nat.card (am7 D ⁻¹' {x}) = 2)
    (p : auR D) :
    letI := azN D hc
    let C := Poincare.atD (EuclideanSpace ℝ (Fin n)) p
    Function.Surjective (fun q : C => am7 D q.1) := by
  let := azN D hc
  let C := Poincare.atD (EuclideanSpace ℝ (Fin n)) p
  have hopen : IsOpen (am7 D '' (C : Set (auR D))) :=
    hc.isOpenMap _ C.isOpen
  have hclosed : IsClosed (am7 D '' (C : Set (auR D))) :=
    (j34 D hc hcard).isClosedMap _ isClosed_connectedComponent
  have heq : am7 D '' (C : Set (auR D)) = univ :=
    (show IsClopen _ from ⟨hclosed, hopen⟩).eq_univ
      ⟨am7 D p, p, mem_connectedComponent, rfl⟩
  dsimp only
  intro x
  have hx : x ∈ am7 D '' (C : Set (auR D)) := by
    rw [heq]
    trivial
  obtain ⟨q, hq, he⟩ := hx
  exact ⟨⟨q, hq⟩, he⟩
omit [T3Space M] [Qj M] in
theorem fj5 (D : aO g)
    (hc : IsCoveringMap (am7 D)) (p : auR D) :
    letI := azN D hc
    letI := aEW D hc
    let C := Poincare.atD (EuclideanSpace ℝ (Fin n)) p
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞
      (fun q : C => am7 D q.1) := by
  let := azN D hc
  let := aEW D hc
  let C := Poincare.atD (EuclideanSpace ℝ (Fin n)) p
  dsimp only
  intro q
  exact (Poincare.auM (𝓡 n) C q).comp
    (𝓡 n) M (bAQ D hc q.1)
omit [T3Space M] in
theorem zht (D : aO g)
    (hc : IsCoveringMap (am7 D))
    (hcard : ∀ x, Nat.card (am7 D ⁻¹' {x}) = 2)
    (p : auR D) :
    letI := azN D hc
    let C := Poincare.atD (EuclideanSpace ℝ (Fin n)) p
    ∀ x : M, Nat.card ((fun q : C => am7 D q.1) ⁻¹' {x}) = 1 ∨
      Nat.card ((fun q : C => am7 D q.1) ⁻¹' {x}) = 2 := by
  let := azN D hc
  let C := Poincare.atD (EuclideanSpace ℝ (Fin n)) p
  dsimp only
  intro x
  let A := (fun q : C => am7 D q.1) ⁻¹' {x}
  let B := am7 D ⁻¹' {x}
  let i : A → B := fun q => ⟨q.1.1, q.2⟩
  have hi : Function.Injective i := by
    intro a b hab
    have hab' : a.1.1 = b.1.1 := congrArg (fun z : B => z.1) hab
    exact Subtype.ext (Subtype.ext hab')
  let : Finite B := Nat.finite_of_card_ne_zero (by rw [hcard x]; decide)
  let : Finite A := Finite.of_injective i hi
  obtain ⟨q, hq⟩ := ivd D hc hcard p x
  let : Nonempty A := ⟨⟨q, hq⟩⟩
  have hpos : 0 < Nat.card A := Nat.card_pos
  have hle : Nat.card A ≤ 2 := (Nat.card_le_card_of_injective i hi).trans_eq (hcard x)
  change Nat.card A = 1 ∨ Nat.card A = 2
  omega
omit [T3Space M] [Qj M] in
theorem zhu (D : aO g)
    (hc : IsCoveringMap (am7 D))
    (hcard : ∀ x, Nat.card (am7 D ⁻¹' {x}) = 2)
    (p : auR D) :
    letI := azN D hc
    let C := Poincare.atD (EuclideanSpace ℝ (Fin n)) p
    IsProperMap (fun q : C => am7 D q.1) := by
  let := azN D hc
  exact (j34 D hc hcard).comp
    isClosed_connectedComponent.isProperMap_subtypeVal
theorem pcx (D : aO g)
    (hc : IsCoveringMap (am7 D))
    (hcard : ∀ x, Nat.card (am7 D ⁻¹' {x}) = 2)
    (p : auR D) :
    letI := azN D hc
    let C := Poincare.atD (EuclideanSpace ℝ (Fin n)) p
    IsCoveringMap (fun q : C => am7 D q.1) := by
  let := azN D hc
  let := aEW D hc
  let := cuA D hc
  let C := Poincare.atD (EuclideanSpace ℝ (Fin n)) p
  have hf := fj5 D hc p
  have hfin (x : M) : ((fun q : C => am7 D q.1) ⁻¹' {x}).Finite := by
    have hnum := zht D hc hcard p x
    change Nat.card ((fun q : C => am7 D q.1) ⁻¹' {x}) = 1 ∨
      Nat.card ((fun q : C => am7 D q.1) ⁻¹' {x}) = 2 at hnum
    let : Finite ((fun q : C => am7 D q.1) ⁻¹' {x}) :=
      Nat.finite_of_card_ne_zero (by omega)
    exact Set.toFinite _
  have hcov := (zhu D hc hcard p).isClosedMap
    |>.isCoveringMapOn_of_isLocalHomeomorphOn (s := univ)
      (fun x _ => hfin x) (fun q _ => hf.isLocalHomeomorph q)
  exact fun x => hcov x (mem_univ x)
end PoincareMT.bY.Splitting
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.bY.Splitting
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} (F : bY n M J)
  (hc : Qw (am7 (F.connection 0)))
def bDb :
    letI := azN (F.connection 0) hc
    letI := aEW (F.connection 0) hc
    bY n (auR (F.connection 0)) J := by
  let := azN (F.connection 0) hc
  let := aEW (F.connection 0) hc
  exact F.caM (am7 (F.connection 0))
    (bAQ (F.connection 0) hc)
    (fun t => ((F.metric t).atF
      (am7 (F.connection 0))
      (bAQ (F.connection 0) hc)).abj)
@[simp] theorem pcm (t : ℝ)
    (p : auR (F.connection 0)) :
    letI := azN (F.connection 0) hc
    letI := aEW (F.connection 0) hc
    ∀ v w : TangentSpace (𝓡 n) p,
      ((bDb F hc).metric t).inner p v w =
        (F.metric t).inner (am7 (F.connection 0) p)
          (mfderiv (𝓡 n) (𝓡 n) (am7 (F.connection 0)) p v)
          (mfderiv (𝓡 n) (𝓡 n) (am7 (F.connection 0)) p w) := by
  let := azN (F.connection 0) hc
  let := aEW (F.connection 0) hc
  intro v w
  rfl
@[simp] theorem aftB :
    letI := azN (F.connection 0) hc
    letI := aEW (F.connection 0) hc
    (bDb F hc).metric 0 = b6W (F.connection 0) hc := rfl
@[simp] theorem aftC :
    letI := azN (F.connection 0) hc
    letI := aEW (F.connection 0) hc
    (bDb F hc).connection 0 =
      (b6W (F.connection 0) hc).abj := rfl
theorem zhr [T3Space M]
    (hcard : ∀ x, Nat.card (am7 (F.connection 0) ⁻¹' {x}) = 2)
    (t : ℝ) (hcomplete : mC (F.metric t)) :
    letI := azN (F.connection 0) hc
    letI := aEW (F.connection 0) hc
    letI := cuA (F.connection 0) hc
    mC ((bDb F hc).metric t) := by
  let := azN (F.connection 0) hc
  let := aEW (F.connection 0) hc
  let := cuA (F.connection 0) hc
  exact qi8 ((bDb F hc).metric t)
    (F.metric t) (bAQ (F.connection 0) hc).contMDiff
    (j34 (F.connection 0) hc hcard)
    (fun _ _ _ => rfl) hcomplete
theorem lDL (t : ℝ)
    (p : auR (F.connection 0)) :
    letI := azN (F.connection 0) hc
    letI := aEW (F.connection 0) hc
    ∀ v w : TangentSpace (𝓡 n) p,
      ((bDb F hc).connection t).e4 p v w =
        (F.connection t).e4 (am7 (F.connection 0) p)
          (mfderiv (𝓡 n) (𝓡 n) (am7 (F.connection 0)) p v)
          (mfderiv (𝓡 n) (𝓡 n) (am7 (F.connection 0)) p w) := by
  let := azN (F.connection 0) hc
  let := aEW (F.connection 0) hc
  intro v w
  exact ((bDb F hc).connection t).bgB
    (F.connection t) isOpen_univ
    (bAQ (F.connection 0) hc).contMDiff.contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ p) v w
@[simp] theorem waV (t : ℝ)
    (p : auR (F.connection 0)) :
    letI := azN (F.connection 0) hc
    letI := aEW (F.connection 0) hc
    at3 ((bDb F hc).connection t) p =
      at3 (F.connection t) (am7 (F.connection 0) p) := by
  let := azN (F.connection 0) hc
  let := aEW (F.connection 0) hc
  let proj := am7 (F.connection 0)
  let L := ((bAQ (F.connection 0) hc).mfderivToContinuousLinearEquiv
    (by simp) p).toLinearEquiv
  have hker : bcv (F.connection t) (proj p) =
      (bcv ((bDb F hc).connection t) p).map L.toLinearMap := by
    ext v
    rw [Submodule.mem_map_equiv, a9b, a9b]
    constructor
    · intro hv w
      rw [lDL]
      change (F.connection t).e4 (proj p) (L (L.symm v)) (L w) = 0
      rw [L.apply_symm_apply]
      exact hv _
    · intro hv w
      obtain ⟨z, rfl⟩ := L.surjective w
      have hz := hv z
      rw [lDL] at hz
      change (F.connection t).e4 (proj p) (L (L.symm v)) (L z) = 0 at hz
      simpa only [L.apply_symm_apply] using hz
  unfold at3
  rw [hker, LinearEquiv.finrank_map_eq]
@[simp] theorem mm0 (t : ℝ)
    (p : auR (F.connection 0)) :
    letI := azN (F.connection 0) hc
    letI := aEW (F.connection 0) hc
    ((bDb F hc).connection t).aF p =
      (F.connection t).aF (am7 (F.connection 0) p) := by
  let := azN (F.connection 0) hc
  let := aEW (F.connection 0) hc
  exact ((bDb F hc).connection t).av9
    (F.connection t) isOpen_univ
    (bAQ (F.connection 0) hc).contMDiff.contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ p)
@[simp] theorem qi9 (t : ℝ)
    (p : auR (F.connection 0)) :
    letI := azN (F.connection 0) hc
    letI := aEW (F.connection 0) hc
    ((bDb F hc).connection t).iQ p =
      (F.connection t).iQ (am7 (F.connection 0) p) := by
  let := azN (F.connection 0) hc
  let := aEW (F.connection 0) hc
  exact ((bDb F hc).connection t).bj7
    (F.connection t) isOpen_univ
    (bAQ (F.connection 0) hc).contMDiff.contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ p)
theorem lDO (t : ℝ)
    (p : auR (F.connection 0)) :
    letI := azN (F.connection 0) hc
    letI := aEW (F.connection 0) hc
    ((bDb F hc).connection t).aaO p ↔
      (F.connection t).aaO
        (am7 (F.connection 0) p) := by
  let := azN (F.connection 0) hc
  let := aEW (F.connection 0) hc
  exact ((bDb F hc).connection t).bOd
    (F.connection t) isOpen_univ
    (bAQ (F.connection 0) hc).contMDiff.contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ p)
theorem zhs (t : ℝ) :
    letI := azN (F.connection 0) hc
    letI := aEW (F.connection 0) hc
    ∀ (p : auR (F.connection 0)) (v w : TangentSpace (𝓡 n) p),
      ((bDb F hc).metric t).inner (bGC (F.connection 0) p)
        (mfderiv (𝓡 n) (𝓡 n) (bGC (F.connection 0)) p v)
        (mfderiv (𝓡 n) (𝓡 n) (bGC (F.connection 0)) p w) =
      ((bDb F hc).metric t).inner p v w := by
  let := azN (F.connection 0) hc
  let := aEW (F.connection 0) hc
  intro p v w
  let proj := am7 (F.connection 0)
  let r := bGC (F.connection 0)
  have hp := (bAQ (F.connection 0) hc).mdifferentiable
    (by simp)
  have hr := (mmZ (F.connection 0) hc).mdifferentiable (by simp)
  have hd : (mfderiv (𝓡 n) (𝓡 n) proj (r p)).comp (mfderiv (𝓡 n) (𝓡 n) r p) =
      mfderiv (𝓡 n) (𝓡 n) proj p := (mfderiv_comp p (hp _) (hr p)).symm
  change (F.metric t).inner (proj p)
      (mfderiv (𝓡 n) (𝓡 n) proj (r p) (mfderiv (𝓡 n) (𝓡 n) r p v))
      (mfderiv (𝓡 n) (𝓡 n) proj (r p) (mfderiv (𝓡 n) (𝓡 n) r p w)) = _
  rw [← ContinuousLinearMap.comp_apply, hd, ← ContinuousLinearMap.comp_apply, hd]
  rfl
end PoincareMT.bY.Splitting
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
variable {n : ℕ} {M N : Type*} [Qb M] [Qb N]
  [Qd (Qa ℝ (Fin n)) M]
  [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ N]
omit [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ N] in
private theorem zih {F : M → N}
    (hF : Qo (𝓡 n) (𝓡 n) ∞ F)
    {γ : ℝ → N} {Γ : ℝ → M} (hΓ : Qq Γ)
    (hlift : F ∘ Γ = γ) (hγ : Qn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ) :
    Qn 𝓘(ℝ, ℝ) (𝓡 n) 1 Γ := by
  intro t
  let ht := hF (Γ t)
  have hs := (ht.localInverse_contMDiffAt.of_le (by simp)).comp t
    (show ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) 1 (F ∘ Γ) t from hlift ▸ hγ t)
  apply hs.congr_of_eventuallyEq
  filter_upwards [hΓ.continuousAt.preimage_mem_nhds
    (ht.localInverse.open_target.mem_nhds ht.localInverse_mem_target)] with s hs
  exact (ht.localInverse_left_inv hs).symm
theorem RiemannianMetric.p2Z
    (g : RiemannianMetric n M) (h : RiemannianMetric n N) {F : M → N}
    (hF : Qo (𝓡 n) (𝓡 n) ∞ F) (hc : Qw F)
    (hinner : ∀ (x : M) (v w : Qc (𝓡 n) x),
      g.inner x v w = h.inner (F x)
        (mfderiv (𝓡 n) (𝓡 n) F x v) (mfderiv (𝓡 n) (𝓡 n) F x w))
    (p : M) (r : ℝ) : F '' g.ball p r = h.ball (F p) r := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (g.cN9 h hF.contMDiff hinner p x).trans_lt hx
  · intro q hq
    let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let : Bundle.RiemannianBundle (Qc (𝓡 n) : N → Type _) :=
      ⟨h.toRiemannianMetric⟩
    obtain ⟨γ, h0, h1, hγ, hlen, _⟩ :=
      Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hq zero_lt_one
    obtain ⟨Γ, ⟨hΓ0, mm2⟩, _⟩ :=
      hc.existsUnique_continuousMap_lifts ⟨γ, hγ.continuous⟩ 0 p h0.symm
    have jCZ := zih hF Γ.continuous mm2 hγ
    have hdist : g.edist p (Γ 1) ≤ g.pathELength Γ 0 1 :=
      Manifold.riemannianEDist_le_pathELength jCZ.contMDiffOn hΓ0 rfl zero_le_one
    have heq : g.pathELength Γ 0 1 = h.pathELength γ 0 1 := by
      rw [g.nYi h hF.contMDiff hinner Γ jCZ,
        mm2]
      rfl
    refine ⟨Γ 1, hdist.trans_lt (heq.trans_lt hlen), ?_⟩
    exact (congrFun mm2 1).trans h1
variable [T3Space M] [T3Space N] [Qf M] [Qk M]
  [Qf N] [Qk N]
theorem jKS
    (g : RiemannianMetric n M) (h : RiemannianMetric n N) {F : M → N}
    (hF : Qn (𝓡 n) (𝓡 n) ∞ F)
    (hinner : ∀ (x : M) (v w : Qc (𝓡 n) x),
      g.inner x v w = h.inner (F x)
        (mfderiv (𝓡 n) (𝓡 n) F x v) (mfderiv (𝓡 n) (𝓡 n) F x w))
    (s : Set M) : m7 h (F '' s) ≤ m7 g s := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qz (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let : Qz (Qa ℝ (Fin n))
      (Qc (𝓡 n) : N → Type _) :=
    ⟨⟨h.inner, h.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace N := EMetricSpace.ofRiemannianMetric (𝓡 n) N
  have zO : LipschitzWith 1 F := by
    intro x y
    change h.edist (F x) (F y) ≤ (1 : ℝ≥0∞) * g.edist x y
    simpa only [one_mul] using g.cN9 h hF hinner x y
  have aE4 : Measure.hausdorffMeasure (n : ℝ) (F '' s) ≤
      Measure.hausdorffMeasure (n : ℝ) s := by
    simpa using zO.hausdorffMeasure_image_le (show 0 ≤ (n : ℝ) by positivity) s
  exact mul_le_mul' le_rfl aE4
theorem a9p.mbZ
    {g : RiemannianMetric n M} {h : RiemannianMetric n N}
    (D : aO g) (D' : aO h) {F : M → N}
    (hF : Qo (𝓡 n) (𝓡 n) ∞ F) (hc : Qw F)
    (hinner : ∀ (x : M) (v w : Qc (𝓡 n) x),
      g.inner x v w = h.inner (F x)
        (mfderiv (𝓡 n) (𝓡 n) F x v) (mfderiv (𝓡 n) (𝓡 n) F x w))
    {κ : ℝ} (hκ : a9p h D' κ) :
    a9p g D κ := by
  refine ⟨hκ.1, fun p r hr hbound => ?_⟩
  have hball := g.p2Z h hF hc hinner p r
  have hbase : ∀ q ∈ h.ball (F p) r, |D'.iQ q| ≤ r⁻¹ ^ 2 := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := hball.symm ▸ hq
    rw [← D.bj7 D' isOpen_univ
      hF.contMDiff.contMDiffOn (fun x _ => hinner x) (mem_univ x)]
    exact hbound x hx
  have hvol := jKS
    g h hF.contMDiff hinner (g.ball p r)
  rw [hball] at hvol
  exact (hκ.2 (F p) r hr hbase).trans hvol
theorem a9p.aFF
    {g : RiemannianMetric n M} (D : aO g)
    {κ : ℝ} (hκ : a9p g D κ) (p : M) :
    a9p (g.aFF p)
      (g.aFF p).abj κ := by
  let C := Poincare.atD (Qa ℝ (Fin n)) p
  let gC := g.aFF p
  let DC := gC.abj
  let incl : C → M := Subtype.val
  have hi := Poincare.auM (𝓡 n) C
  have hinner (x : C) (v w : Qc (𝓡 n) x) :
      gC.inner x v w = g.inner (incl x)
        (mfderiv (𝓡 n) (𝓡 n) incl x v) (mfderiv (𝓡 n) (𝓡 n) incl x w) := rfl
  refine ⟨hκ.1, fun x r hr hbound => ?_⟩
  have hball := g.jje isClosed_connectedComponent gC hinner x r
  have hbase : ∀ y ∈ g.ball (incl x) r, |D.iQ y| ≤ r⁻¹ ^ 2 := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hball.symm ▸ hy
    rw [← DC.bj7 D isOpen_univ
      hi.contMDiff.contMDiffOn (fun z _ => hinner z) (mem_univ z)]
    exact hbound z hz
  have hvol := jKS
    gC g hi.contMDiff hinner (gC.ball x r)
  rw [hball] at hvol
  exact (hκ.2 (incl x) r hr hbase).trans hvol
namespace bY.Splitting
end bY.Splitting
end PoincareMT
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bY.Splitting
theorem gM3
    {M : Type u} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hC : kD.{u}) (F : bY 3 M (Iic 0))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    (aBm : ∃ p, (F.connection 0).iQ p ≠ 0)
    (hcomplete : mC (F.metric 0))
    (f : M → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ y, ∀ v w, (F.connection 0).e4 y v w +
      (F.connection 0).k8 f y v w = (1 / 2 : ℝ) * (F.metric 0).inner y v w)
    (x : M) (v w : TangentSpace (𝓡 3) x)
    (hv : (F.metric 0).inner x v v = 1)
    (hw : (F.metric 0).inner x w w = 1)
    (hvw : (F.metric 0).inner x v w = 0)
    (hzero : (F.connection 0).jW x v w v w = 0) :
    ∃ hc : IsCoveringMap (am7 (F.connection 0)),
      (∀ y : M, Nat.card (am7 (F.connection 0) ⁻¹' {y}) = 2) ∧
      letI := azN (F.connection 0) hc
      letI := aEW (F.connection 0) hc
      letI := cuA (F.connection 0) hc
      let g' := b6W (F.connection 0) hc
      let r := bYc (F.connection 0) f
      mC g' ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ r ∧
        RiemannianMetric.aJ6 g'.abj r ∧
        RiemannianMetric.aIC g'.abj r ∧
        ∀ p, r (bGC (F.connection 0) p) = -r p := by
  have hdim := F.qi5 hC yZ aBm
    x v w hv hw hvw hzero
  let G := Poincare.Geometry.bY.ad8.asr F
    (show Icc (-1 : ℝ) 0 ⊆ Iic (0 : ℝ) from fun _ hs => hs.2) ordConnected_Icc
    ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩
  have hsec : ∀ s ∈ Icc (-1 : ℝ) 0, (G.connection s).ahW := by
    intro s hs q a b
    exact (F.connection s).aLF
      q (yZ s hs.2 q) a b
  have hsmooth := (F.connection 0).j3G hf adR
  let hc := jKJ hC
    (by norm_num : (-1 : ℝ) < 0) G hsec hdim
  have hcard := pcp hC
    (by norm_num : (-1 : ℝ) < 0) G hsec hdim
  refine ⟨hc, hcard, ?_⟩
  let := azN (F.connection 0) hc
  let := aEW (F.connection 0) hc
  let := cuA (F.connection 0) hc
  obtain ⟨hr, hu, hz⟩ := zh2 hC
    (by norm_num : (-1 : ℝ) < 0) G hsec hdim f hsmooth adR
  exact ⟨lWn (F.connection 0) hc hcard hcomplete,
    hr, hu, hz, zh3 (F.connection 0) f⟩
end PoincareMT.bY.Splitting
end
end
section
noncomputable section
open Set Matrix Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle
namespace PoincareMT.bY.Splitting
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
theorem pcG
    (g : RiemannianMetric 2 M) (q : ajl 2 → M)
    (hq : Qo (𝓡 2) (𝓡 2) ∞ q) (hsurj : Function.Surjective q)
    (d7 : ∀ x u v, g.inner (q x)
      (mfderiv (𝓡 2) (𝓡 2) q x u) (mfderiv (𝓡 2) (𝓡 2) q x v) =
        (ady 2).inner x u v)
    (σ : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M)
    (hσ : ∀ x u v, g.inner (σ x)
      (mfderiv (𝓡 2) (𝓡 2) σ x u) (mfderiv (𝓡 2) (𝓡 2) σ x v) =
        g.inner x u v) :
    ∃ L : Qa ℝ (Fin 3) ≃ₗᵢ[ℝ] Qa ℝ (Fin 3),
      ∀ x, q (av0 L x) = σ (q x) := by
  let x : ajl 2 := ⟨EuclideanSpace.single 0 1, by simp [ajl]⟩
  obtain ⟨y, hy⟩ := hsurj (σ (q x))
  let Lx := hq.mfderivToContinuousLinearEquiv (by simp) x
  let Ly := hq.mfderivToContinuousLinearEquiv (by simp) y
  let Lσ := σ.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) (q x)
  let A : Qc (𝓡 2) x ≃L[ℝ] Qc (𝓡 2) y :=
    (Lx.trans Lσ).trans Ly.symm
  have hA (u v : Qc (𝓡 2) x) :
      (ady 2).inner y (A u) (A v) =
        (ady 2).inner x u v := by
    rw [← d7 y (A u) (A v)]
    change g.inner (q y) (Ly (Ly.symm (Lσ (Lx u))))
      (Ly (Ly.symm (Lσ (Lx v)))) = _
    rw [Ly.apply_symm_apply, Ly.apply_symm_apply, hy]
    exact (hσ (q x) (Lx u) (Lx v)).trans (d7 x u v)
  obtain ⟨L, hpos, hder⟩ := jfH x y A hA
  refine ⟨L, ?_⟩
  have hleft : Qn (𝓡 2) (𝓡 2) ∞ (q ∘ av0 L) :=
    hq.contMDiff.comp (av0 L).contMDiff
  have hright : Qn (𝓡 2) (𝓡 2) ∞ (σ ∘ q) :=
    σ.contMDiff.comp hq.contMDiff
  have ziE (z : ajl 2) (u v : Qc (𝓡 2) z) :
      (ady 2).inner z u v = g.inner ((q ∘ av0 L) z)
        (mfderiv (𝓡 2) (𝓡 2) (q ∘ av0 L) z u)
        (mfderiv (𝓡 2) (𝓡 2) (q ∘ av0 L) z v) := by
    rw [mfderiv_comp z (hq.mdifferentiable (by simp) _)
      ((av0 L).contMDiffAt.mdifferentiableAt (by simp))]
    exact (fDf L z u v).symm.trans (d7 _ _ _).symm
  have ziF (z : ajl 2) (u v : Qc (𝓡 2) z) :
      (ady 2).inner z u v = g.inner ((σ ∘ q) z)
        (mfderiv (𝓡 2) (𝓡 2) (σ ∘ q) z u)
        (mfderiv (𝓡 2) (𝓡 2) (σ ∘ q) z v) := by
    rw [mfderiv_comp z (σ.contMDiffAt.mdifferentiableAt (by simp))
      (hq.mdifferentiable (by simp) _)]
    exact (d7 z u v).symm.trans (hσ _ _ _).symm
  have hderiv : mfderiv (𝓡 2) (𝓡 2) (q ∘ av0 L) x =
      mfderiv (𝓡 2) (𝓡 2) (σ ∘ q) x := by
    rw [mfderiv_comp x (hq.mdifferentiable (by simp) _)
      ((av0 L).contMDiffAt.mdifferentiableAt (by simp)),
      mfderiv_comp x (σ.contMDiffAt.mdifferentiableAt (by simp))
        (hq.mdifferentiable (by simp) _)]
    ext v
    change mfderiv (𝓡 2) (𝓡 2) q (av0 L x)
      (mfderiv (𝓡 2) (𝓡 2) (av0 L) x v) = _
    rw [hder]
    erw [hpos]
    change Ly (Ly.symm (Lσ (Lx v))) = Lσ (Lx v)
    exact Ly.apply_symm_apply _
  have heq := PoincareMT.akh.jfI
    (ady 2) g isOpen_univ isPreconnected_univ
    hleft.contMDiffOn hright.contMDiffOn
    (fun z _ u v => ziE z u v)
    (fun z _ u v => ziF z u v) (mem_univ x)
    (by simpa only [Function.comp_apply, hpos] using hy) hderiv
  exact fun z => heq (mem_univ z)
theorem ziG
    (L : Qa ℝ (Fin 3) ≃ₗᵢ[ℝ] Qa ℝ (Fin 3)) :
    ∃ v : Qa ℝ (Fin 3), ‖v‖ = 1 ∧ (L v = v ∨ L v = -v) := by
  let A := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearEquiv.toLinearMap
  have hA : A * A.transpose = 1 := by
    exact (Matrix.mem_orthogonalGroup_iff _ _).mp
      (L.toMatrix_mem_unitaryGroup (EuclideanSpace.basisFun (Fin 3) ℝ)
        (EuclideanSpace.basisFun (Fin 3) ℝ))
  have bdo (v : Qa ℝ (Fin 3)) :
      A *ᵥ WithLp.ofLp v = WithLp.ofLp (L v) := by
    have h := LinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearEquiv.toLinearMap v
    have azW (w : Qa ℝ (Fin 3)) :
        ⇑((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.repr w) = WithLp.ofLp w := by
      funext i
      rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [azW v, azW (L.toLinearEquiv.toLinearMap v)] at h
    exact h
  have hdet : (A - A.transpose).det = 0 := by
    have hneg : (A - A.transpose).det = -(A - A.transpose).det := by
      calc
        _ = (A - A.transpose).transpose.det := (Matrix.det_transpose _).symm
        _ = -(A - A.transpose).det := by
          simp only [Matrix.transpose_sub, Matrix.transpose_transpose]
          rw [show A.transpose - A = -(A - A.transpose) by abel, Matrix.det_neg]
          norm_num
    linarith
  obtain ⟨w, hw, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have heq : A *ᵥ w = A.transpose *ᵥ w := by
    simpa only [Matrix.sub_mulVec, sub_eq_zero] using hzero
  let v : Qa ℝ (Fin 3) := WithLp.toLp 2 w
  have hv : v ≠ 0 := by
    intro hz
    exact hw (congrArg WithLp.ofLp hz)
  have hsq : L (L v) = v := by
    apply WithLp.ofLp_injective
    rw [← bdo, ← bdo]
    change A *ᵥ (A *ᵥ w) = w
    rw [heq, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  have hex : ∃ u : Qa ℝ (Fin 3), u ≠ 0 ∧ (L u = u ∨ L u = -u) := by
    by_cases aeB : L v + v = 0
    · exact ⟨v, hv, Or.inr (eq_neg_of_add_eq_zero_left aeB)⟩
    · refine ⟨L v + v, aeB, Or.inl ?_⟩
      rw [L.map_add, hsq, add_comm]
  obtain ⟨u, hu, hLu⟩ := hex
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  refine ⟨‖u‖⁻¹ • u, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
      inv_mul_cancel₀ hn]
  · rcases hLu with hfix | hneg
    · exact Or.inl (by rw [L.map_smul, hfix])
    · exact Or.inr (by rw [L.map_smul, hneg, smul_neg])
theorem ziH
    (g : RiemannianMetric 2 M) (q : ajl 2 → M)
    (hq : Qo (𝓡 2) (𝓡 2) ∞ q) (hsurj : Function.Surjective q)
    (d7 : ∀ x u v, g.inner (q x)
      (mfderiv (𝓡 2) (𝓡 2) q x u) (mfderiv (𝓡 2) (𝓡 2) q x v) =
        (ady 2).inner x u v)
    (hanti : ∀ x, q (-x) = q x)
    (σ : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M)
    (hσ : ∀ x u v, g.inner (σ x)
      (mfderiv (𝓡 2) (𝓡 2) σ x u) (mfderiv (𝓡 2) (𝓡 2) σ x v) =
        g.inner x u v) :
    ∃ x, σ x = x := by
  obtain ⟨L, hL⟩ := pcG g q hq hsurj d7 σ hσ
  obtain ⟨v, hn, hfix | hneg⟩ := ziG L
  · let x : ajl 2 := ⟨v, by simpa only [Metric.mem_sphere, dist_zero_right] using hn⟩
    refine ⟨q x, ?_⟩
    rw [← hL x]
    exact congrArg q (Subtype.ext hfix)
  · let x : ajl 2 := ⟨v, by simpa only [Metric.mem_sphere, dist_zero_right] using hn⟩
    refine ⟨q x, ?_⟩
    rw [← hL x]
    exact (congrArg q (show av0 L x = -x from Subtype.ext hneg)).trans (hanti x)
theorem ziC
    (g : RiemannianMetric 2 M) (q : ajl 2 → M)
    (hq : Qo (𝓡 2) (𝓡 2) ∞ q) (hsurj : Function.Surjective q)
    (d7 : ∀ x u v, g.inner (q x)
      (mfderiv (𝓡 2) (𝓡 2) q x u) (mfderiv (𝓡 2) (𝓡 2) q x v) =
        (ady 2).inner x u v)
    (σ : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M)
    (hσ : ∀ x u v, g.inner (σ x)
      (mfderiv (𝓡 2) (𝓡 2) σ x u) (mfderiv (𝓡 2) (𝓡 2) σ x v) =
        g.inner x u v)
    (hfree : ∀ x, σ x ≠ x) : Function.Injective q := by
  rcases mmW g q hq d7 with hinj | hpair
  · exact hinj
  · have hanti (x : ajl 2) : q (-x) = q x :=
      ((hpair x (-x)).mpr (Or.inr rfl)).symm
    obtain ⟨x, hx⟩ := ziH
      g q hq hsurj d7 hanti σ hσ
    exact (hfree x hx).elim
end PoincareMT.bY.Splitting
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
structure dq5 (F : kW.{u}) (T : ℝ) where
  afN : Icc 0 T ⊆ F.vO
  point : ∀ s : Icc (0 : ℝ) T, (F.slice s.1).carrier
  regular : ∀ (a b : ℝ) (hab : a < b) (hJ : Icc a b ⊆ F.vO)
    (hfree : Disjoint F.lG (Ioc a b))
    (s t : Icc (0 : ℝ) T) (hs : s.1 ∈ Icc a b) (ht : t.1 ∈ Icc a b),
    ConnectedComponents.mk
        (((F.am3 a b hab hJ hfree).identify ⟨s.1, hs⟩).symm (point s)) =
      ConnectedComponents.mk
        (((F.am3 a b hab hJ hfree).identify ⟨t.1, ht⟩).symm (point t))
  inherited : ∀ (s : Icc (0 : ℝ) T) (hs : s.1 ∈ F.lG)
    (hpost : Nonempty (F.slice s.1).carrier), letI := hpost
    ∃ x : (F.slice (F.event s.1 hs).kQ).carrier,
      x ∈ connectedComponent
        (point ⟨(F.event s.1 hs).kQ,
          (F.event s.1 hs).ayz,
          (F.event s.1 hs).ag9.le.trans s.2.2⟩) ∧
      x ∈ interior (F.event s.1 hs).acu ∧
      (F.event s.1 hs).abT.map x ∈ connectedComponent (point s)
theorem pUH (F : kW.{u})
    {a b c d : ℝ} (hab : a < b) (hJ : Icc a b ⊆ F.vO)
    (hfree : Disjoint F.lG (Ioc a b))
    (hcd : c < d) (hK : Icc c d ⊆ F.vO)
    (aGM : Disjoint F.lG (Ioc c d))
    (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hs' : s ∈ Icc c d) (ht' : t ∈ Icc c d)
    (x : (F.slice c).carrier) :
    ((F.am3 a b hab hJ hfree).identify ⟨s, hs⟩).symm
        ((F.am3 c d hcd hK aGM).identify ⟨s, hs'⟩ x) =
      ((F.am3 a b hab hJ hfree).identify ⟨t, ht⟩).symm
        ((F.am3 c d hcd hK aGM).identify ⟨t, ht'⟩ x) := by
  have h := F.clT a b c d hab hJ hfree hcd hK aGM
    s t hs ht hs' ht' ((F.am3 c d hcd hK aGM).identify ⟨s, hs'⟩ x)
  simp only [az4.transport, Diffeomorph.symm_apply_apply] at h
  have hinv := congrArg ((F.am3 a b hab hJ hfree).identify ⟨t, ht⟩).symm h
  simpa only [Diffeomorph.symm_apply_apply] using hinv
theorem pUy (F : kW.{u})
    {T : ℝ} (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier]
    {a b : ℝ} (hab : a < b) (hJ : Icc a b ⊆ F.vO)
    (hfree : Disjoint F.lG (Ioc a b))
    (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hs' : s ∈ Ico (F.event T hT).kQ T)
    (ht' : t ∈ Ico (F.event T hT).kQ T)
    (x : (F.slice (F.event T hT).kQ).carrier) :
    ((F.am3 a b hab hJ hfree).identify ⟨s, hs⟩).symm
        ((F.event T hT).abr ⟨s, hs'⟩ x) =
      ((F.am3 a b hab hJ hfree).identify ⟨t, ht⟩).symm
        ((F.event T hT).abr ⟨t, ht'⟩ x) := by
  have h := F.cH5 T hT a b hab hJ hfree s t hs ht hs' ht' x
  have hinv := congrArg ((F.am3 a b hab hJ hfree).identify ⟨t, ht⟩).symm h
  simpa only [az4.transport, Diffeomorph.symm_apply_apply] using hinv
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open Proofs.je
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
private theorem lZu {lambda c e s : ℝ} (aaY : 0 < lambda) :
    (s - c) / lambda ∈ Ioo (-e) e ↔ s ∈ Ioo (c - lambda * e) (c + lambda * e) := by
  rw [mem_Ioo, mem_Ioo, lt_div_iff₀ aaY, div_lt_iff₀ aaY]
  constructor
  · intro h
    constructor <;> nlinarith [h.1, h.2]
  · intro h
    constructor <;> nlinarith [h.1, h.2]
noncomputable def lZv (N : d9 g)
    {epsilon lambda c : ℝ} (aaY : 0 < lambda)
    (hdomain : ∀ s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹,
      lambda * s + c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    axX epsilon ≃ₜ N.region (c - lambda * epsilon⁻¹) (c + lambda * epsilon⁻¹) := by
  let inc : axX epsilon → axX N.epsilon := fun z =>
    (z.1, ⟨lambda * z.2 + c, hdomain z.2 z.2.property⟩)
  have hinc : Qq inc := continuous_fst.prodMk
    ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).add
      continuous_const |>.subtype_mk _)
  have hleft (z : axX epsilon) :
      btW lambda c (N.dD (N.coordinate (inc z))) =
        (z.1, (z.2 : ℝ)) := by
    rw [N.dD_left]
    exact iv4 aaY.ne' c (z.1, z.2)
  have hmap (z : axX epsilon) :
      (N.coordinate (inc z) : M) ∈
        N.region (c - lambda * epsilon⁻¹) (c + lambda * epsilon⁻¹) := by
    refine ⟨(N.coordinate (inc z)).property, ?_⟩
    rw [N.dD_left]
    change lambda * (z.2 : ℝ) + c ∈ Ioo _ _
    apply (lZu aaY).mp
    simpa only [add_sub_cancel_right, mul_div_cancel_left₀ _ aaY.ne'] using z.2.property
  have xD5 (x : N.region (c - lambda * epsilon⁻¹) (c + lambda * epsilon⁻¹)) :
      (btW lambda c (N.dD x)).2 ∈
        Ioo (-epsilon⁻¹) epsilon⁻¹ :=
    (lZu aaY).mpr x.property.2
  have dcX : Qq
      (fun x : N.region (c - lambda * epsilon⁻¹) (c + lambda * epsilon⁻¹) =>
        btW lambda c (N.dD (x : M))) :=
    (gHM lambda c).continuous.comp
      (N.afX.continuousOn.comp_continuous
        continuous_subtype_val (fun x => x.property.1))
  refine {
    toFun := fun z => ⟨N.coordinate (inc z), hmap z⟩
    invFun := fun x => ((btW lambda c (N.dD x)).1,
      ⟨(btW lambda c (N.dD x)).2, xD5 x⟩)
    left_inv := ?_
    right_inv := ?_
    continuous_toFun :=
      (continuous_subtype_val.comp (N.coordinate.continuous.comp hinc)).subtype_mk _
    continuous_invFun := dcX.fst.prodMk (dcX.snd.subtype_mk _)
  }
  · intro z
    apply Prod.ext
    · exact congrArg (fun y : e8 => y.1) (hleft z)
    · exact Subtype.ext (congrArg (fun y : e8 => y.2) (hleft z))
  · intro x
    apply Subtype.ext
    rw [N.cO_eq]
    change N.cO (ayO lambda c
      (btW lambda c (N.dD x))) = x
    rw [lXV aaY.ne']
    have h := congrArg (fun y : N.carrier => (y : M))
      (N.dD_right x x.property.1)
    rw [N.cO_eq] at h
    exact h
theorem pKw (N : d9 g)
    {epsilon lambda c : ℝ} (aaY : 0 < lambda)
    (hdomain : ∀ s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹,
      lambda * s + c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (z : axX epsilon) :
    (lZv N aaY hdomain z : M) =
      N.cO (ayO lambda c (z.1, (z.2 : ℝ))) :=
  N.cO_eq _
theorem xD6 (N : d9 g)
    {epsilon lambda c : ℝ} (aaY : 0 < lambda)
    (hdomain : ∀ s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹,
      lambda * s + c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (z : axX epsilon) :
    btW lambda c
        (N.dD (lZv N aaY hdomain z)) =
      (z.1, (z.2 : ℝ)) := by
  rw [pKw,
    N.cnq (hdomain z.2 z.2.property)]
  exact iv4 aaY.ne' c _
theorem xD7 (N : d9 g)
    {epsilon lambda c : ℝ} (aaY : 0 < lambda) {x : M}
    (hx : x ∈ N.region (c - lambda * epsilon⁻¹) (c + lambda * epsilon⁻¹)) :
    btW lambda c (N.dD x) ∈
      univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ :=
  ⟨mem_univ _, (lZu aaY).mpr hx.2⟩
theorem xD8 (N : d9 g)
    {epsilon lambda c : ℝ}
    (hdomain : ∀ s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹,
      lambda * s + c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    Qg ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (N.cO ∘ ayO lambda c)
      (univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹) := by
  apply N.acz.comp (eUV lambda c).contMDiffOn
  exact fun z hz => ⟨mem_univ _, hdomain z.2 hz.2⟩
theorem xD9 (N : d9 g)
    (epsilon lambda c : ℝ) :
    Qg (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (btW lambda c ∘ N.dD)
      (N.region (c - lambda * epsilon⁻¹) (c + lambda * epsilon⁻¹)) :=
  (gHM lambda c).comp_contMDiffOn
    (N.afX.mono (fun _ hx => hx.1))
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Topology
namespace PoincareMT.Proofs.je
theorem xur {kappa a b q : ℝ}
    (aaS : 0 ≤ kappa) (ha : 0 < a) (_hq : 0 < q) (hq1 : q < 1) :
    ∃ Lambda : ℝ, 1 < Lambda ∧ ∀ R ∈ Icc a b,
      q * Lambda ^ 6 < RiemannianMetric.akE 3 kappa (R / Lambda ^ 2) /
        RiemannianMetric.akE 3 kappa R := by
  let V := RiemannianMetric.akE 3 kappa
  have hV : Qq V := RiemannianMetric.jnN 3 kappa
  have iJ : ∀ᶠ Lambda : ℝ in 𝓝 1, ∀ R ∈ Icc a b,
      q * Lambda ^ 6 < V (R / Lambda ^ 2) / V R := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro R hR
    have bB7 : 0 < V R :=
      RiemannianMetric.bl1 (by norm_num : 1 ≤ 3) aaS (ha.trans_le hR.1)
    have cZc : ContinuousAt (fun p : ℝ × ℝ => p.2 / p.1 ^ 2) (1, R) :=
      continuousAt_snd.div (continuousAt_fst.pow 2) (by norm_num)
    have hratio : ContinuousAt (fun p : ℝ × ℝ => V (p.2 / p.1 ^ 2) / V p.2) (1, R) :=
      (hV.continuousAt.comp cZc).div
        (hV.continuousAt.comp continuousAt_snd) bB7.ne'
    have hleft : ContinuousAt (fun p : ℝ × ℝ => q * p.1 ^ 6) (1, R) :=
      continuousAt_const.mul (continuousAt_fst.pow 6)
    exact hleft.eventually_lt hratio (by
      change q * (1 : ℝ) ^ 6 < V (R / (1 : ℝ) ^ 2) / V R
      simpa only [one_pow, mul_one, div_one, div_self bB7.ne'] using hq1)
  have hright : ∀ᶠ Lambda : ℝ in 𝓝[>] 1,
      1 < Lambda ∧ ∀ R ∈ Icc a b, q * Lambda ^ 6 < V (R / Lambda ^ 2) / V R :=
    Filter.Eventually.and
      (self_mem_nhdsWithin : ∀ᶠ Lambda : ℝ in 𝓝[>] 1, Lambda ∈ Ioi 1)
      (iJ.filter_mono nhdsWithin_le_nhds)
  exact hright.exists
end PoincareMT.Proofs.je
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g h : RiemannianMetric 3 M}
theorem xv5 (N : d9 g)
    {lambda c : ℝ} (aaY : lambda ∈ Ioo (0 : ℝ) 1)
    (hc : |c| < (1 - lambda) * N.epsilon⁻¹) {z : e8}
    (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    (N.cO ∘ ayO lambda c) z ∈
      eUW N lambda c := by
  let z' : axX N.epsilon := (z.1, ⟨z.2, hz⟩)
  have heq := lXG N aaY hc z'
  change (fXx N aaY hc z' : M) =
    (N.cO ∘ ayO lambda c) z at heq
  rw [← heq]
  exact (fXx N aaY hc z').property
theorem xv6 (N : d9 g)
    (lambda c : ℝ) (x : M) (hx : x ∈ N.carrier)
    (ju : (N.dD x).2 = c) :
    x ∈ (N.cO ∘ ayO lambda c) ''
      (univ ×ˢ ({0} : Set ℝ)) := by
  refine ⟨((N.dD x).1, 0), ⟨mem_univ _, mem_singleton 0⟩, ?_⟩
  have h := congrArg (fun y : N.carrier => (y : M))
    (N.dD_right x hx)
  rw [N.cO_eq] at h
  simpa only [Function.comp_apply, ayO, mul_zero, zero_add,
    ← ju, Prod.mk.eta] using h
theorem pHI (N : d9 g)
    {lambda c : ℝ} (aaY : lambda ∈ Ioo (0 : ℝ) 1)
    (hc : |c| < (1 - lambda) * N.epsilon⁻¹)
    (x : M) (hx : x ∈ N.carrier) (ju : (N.dD x).2 = c)
    (D : aO h) (hR : 0 < D.aF x)
    (lZ : acF N.epsilon 0 (fun z v w =>
      D.aF x * oP h
        (N.cO ∘ ayO lambda c) z v w)) :
    ∃ N' : d9 h, N'.epsilon = N.epsilon ∧ N'.center = x ∧
      N'.carrier = eUW N lambda c ∧
      N'.cO = N.cO ∘ ayO lambda c ∧
      N'.dD = btW lambda c ∘ N.dD ∧
      N'.lK = (N.cO ∘ ayO lambda c) ''
        (univ ×ˢ ({0} : Set ℝ)) ∧
      N'.connection = D ∧ HEq N'.coordinate (fXx N aaY hc) := by
  have jg : (D.aF x ^ (-1 / 2 : ℝ))⁻¹ ^ 2 =
      D.aF x := by
    rw [inv_pow, ← Real.rpow_mul_natCast hR.le (-1 / 2) 2]
    norm_num [Real.rpow_neg_one]
  let N' : d9 h := {
    epsilon := N.epsilon
    epsilon_pos := N.epsilon_pos
    aiJ := N.aiJ
    scale := D.aF x ^ (-1 / 2 : ℝ)
    iO := Real.rpow_pos_of_pos hR _
    center := x
    connection := D
    aiy := hR
    aye := rfl
    carrier := eUW N lambda c
    rO := xv7 N lambda c
    coordinate := fXx N aaY hc
    cO := N.cO ∘ ayO lambda c
    cO_eq := lXG N aaY hc
    acz := xv8 N aaY hc
    dD := btW lambda c ∘ N.dD
    aa3 := fun _ hx => hx.2
    dD_left := xv9 N aaY hc
    dD_right := fun y hy =>
      (fXx N aaY hc).apply_symm_apply ⟨y, hy⟩
    afX := xwa N lambda c
    lK := (N.cO ∘ ayO lambda c) ''
      (univ ×ˢ ({0} : Set ℝ))
    amF := rfl
    aay := xv6 N lambda c x hx ju
    abQ := by
      rintro _ ⟨z, hz, rfl⟩
      apply xv5 N aaY hc
      have hz0 : z.2 = 0 := hz.2
      rw [hz0]
      exact ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
    aj0 := ⟨by simpa only [jg] using lZ⟩ }
  exact ⟨N', rfl, rfl, rfl, rfl, rfl, rfl, rfl, HEq.rfl⟩
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
open nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V" => n6
theorem jTI
    {M : Type u} [Qb M] [Qd E₃ M]
    [Qe (𝓡 3) ∞ M] (g : RiemannianMetric 3 M)
    (coordinate : e8 → M) (lambda c : ℝ)
    (q : aZ) (y : V) (i l : Fin 3) :
    vh
        (awJ lambda c (oP g coordinate))
        (chartAt E₂ q) y i l =
      aNf lambda i * aNf lambda l *
        vh (oP g coordinate)
          (chartAt E₂ q) (aCj lambda c y) i l := by
  let G : e8 → V →L[ℝ] V →L[ℝ] ℝ := fun z =>
    let G0 : E₃ →L[ℝ] E₃ →L[ℝ] ℝ := g.inner (coordinate z)
    let D : V →L[ℝ] E₃ := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z
    G0.bilinearComp D D
  exact ew6 lambda c G q y i l
private theorem pHN {lambda : ℝ}
    (aaY : lambda ∈ Icc 0 1) (i l : Fin 3) :
    |aNf lambda i * aNf lambda l| ≤ 1 := by
  have hw (k : Fin 3) : |aNf lambda k| ≤ 1 := by
    unfold aNf
    split_ifs
    · simpa only [abs_of_nonneg aaY.1] using aaY.2
    · norm_num
  rw [abs_mul]
  exact (mul_le_mul (hw i) (hw l) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
theorem lXJ
    {lambda : ℝ} (aaY : lambda ∈ Icc 0 1) (w : ℝ) (hw : |w| ≤ 1)
    (f : V → ℝ) (x : V) (j : ℕ)
    (hf : Qh ℝ ∞ f (aCj lambda 0 x)) :
    ‖iteratedFDeriv ℝ j (fun y => w * f (aCj lambda 0 y)) x‖ ≤
      ‖iteratedFDeriv ℝ j f (aCj lambda 0 x)‖ := by
  let L := bDr lambda
  have heq : aCj lambda 0 = L := by
    funext y
    ext <;> simp [L, bDr, aCj]
  have hfL : ContDiffAt ℝ ∞ f (L x) := by rwa [heq] at hf
  have hcomp : Qh ℝ ∞ (f ∘ L) x := hfL.comp x L.contDiff.contDiffAt
  have nQ := L.fVg
    (hfL.of_le (by exact_mod_cast le_top) : Qh ℝ (j : ℕ∞ω) f (L x))
  rw [heq]
  change ‖iteratedFDeriv ℝ j (fun y => w • (f ∘ L) y) x‖ ≤
    ‖iteratedFDeriv ℝ j f (L x)‖
  rw [iteratedFDeriv_const_smul_apply' (hcomp.of_le (by exact_mod_cast le_top)), norm_smul]
  calc
    _ ≤ 1 * ‖iteratedFDeriv ℝ j (f ∘ L) x‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg _)
    _ ≤ ‖iteratedFDeriv ℝ j f (L x)‖ * ‖L‖ ^ j := by simpa only [one_mul] using nQ
    _ ≤ ‖iteratedFDeriv ℝ j f (L x)‖ * 1 := mul_le_mul_of_nonneg_left
      (pow_le_one₀ (norm_nonneg _) (pHO aaY)) (norm_nonneg _)
    _ = _ := mul_one _
variable {M : Type u} [Qb M] [Qd E₃ M]
  [Qe (𝓡 3) ∞ M]
private theorem pHP {epsilon lambda R z : ℝ}
    (aaY : 0 ≤ lambda) (hleft : lambda * epsilon⁻¹ ≤ R)
    (hz : z ∈ Icc (-epsilon⁻¹) epsilon⁻¹) : lambda * z ∈ Icc (-R) R := by
  apply abs_le.mp
  rw [abs_mul, abs_of_nonneg aaY]
  exact (mul_le_mul_of_nonneg_left (abs_le.mpr hz) aaY).trans hleft
private theorem jTJ
    {g0 : RiemannianMetric 3 M} (N : d9 g0) (g : RiemannianMetric 3 M)
    (q : aZ) (i l : Fin 3) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    Qh ℝ ∞ (fun y => vh
      (oP g N.cO) (chartAt E₂ q) y i l) (0, s) := by
  apply (b2g
    g N.acz q i l).contDiffAt
  apply ((chartAt E₂ q).open_target.prod isOpen_Ioo).mem_nhds
  exact ⟨by rw [bfL]; trivial, hs⟩
theorem lXK
    {g0 : RiemannianMetric 3 M} (N : d9 g0) (g : RiemannianMetric 3 M)
    (lambda c : ℝ) (q : aZ) (z : ℝ) (i l : Fin 3)
    (hz : lambda * z + c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    Qh ℝ ∞ (fun y => vh
      (awJ lambda c (oP g N.cO))
      (chartAt E₂ q) y i l) (0, z) := by
  have hf := jTJ N g q i l hz
  have jU : ContDiff ℝ ∞ (aCj lambda c) :=
    contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).add contDiff_const)
  have hcomp := hf.comp (0, z) jU.contDiffAt
  have heq : (fun y => vh
      (awJ lambda c (oP g N.cO))
      (chartAt E₂ q) y i l) = fun y => aNf lambda i * aNf lambda l *
        vh (oP g N.cO)
          (chartAt E₂ q) (aCj lambda c y) i l := by
    funext y
    exact jTI g N.cO lambda c q y i l
  rw [heq]
  exact contDiffAt_const.mul hcomp
theorem xwt
    {a b : ℝ} (hab : a < b) (F : bY 3 M (Icc a b))
    {g0 : RiemannianMetric 3 M} (N : d9 g0)
    {lambda : ℝ} (aaY : lambda ∈ Icc 0 1)
    {R : ℝ} (hleft : lambda * N.epsilon⁻¹ ≤ R) (hR : R < N.epsilon⁻¹) (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t ∈ Icc a b, ∀ q : aZ,
      ∀ z ∈ Icc (-N.epsilon⁻¹) N.epsilon⁻¹, ∀ j ≤ m, ∀ i l : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y => vh
          (awJ lambda 0 (oP (F.metric t) N.cO))
          (chartAt E₂ q) y i l) (0, z)‖ ≤ B := by
  obtain ⟨B, hB, hbound⟩ := lXL hab F N hR m
  refine ⟨B, hB, ?_⟩
  intro t ht q z hz j hj i l
  have tO := pHP aaY.1 hleft hz
  have hopen : lambda * z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨(neg_lt_neg hR).trans_le tO.1, tO.2.trans_lt hR⟩
  let f : V → ℝ := fun y => vh
    (oP (F.metric t) N.cO) (chartAt E₂ q) y i l
  have hf : Qh ℝ ∞ f (aCj lambda 0 (0, z)) := by
    simpa only [aCj, add_zero] using
      jTJ N (F.metric t) q i l hopen
  have h := lXJ aaY
    (aNf lambda i * aNf lambda l)
    (pHN aaY i l) f (0, z) j hf
  have heq : (fun y => vh
      (awJ lambda 0 (oP (F.metric t) N.cO))
      (chartAt E₂ q) y i l) = fun y => aNf lambda i * aNf lambda l *
        f (aCj lambda 0 y) := by
    funext y
    exact jTI (F.metric t) N.cO lambda 0 q y i l
  rw [heq]
  exact h.trans (by
    simpa only [f, aCj, add_zero] using hbound t ht q _ tO j hj i l)
theorem xwu [T3Space M]
    {a b : ℝ} (hab : a < b) (F : bY 3 M (Icc a b))
    {g0 : RiemannianMetric 3 M} (N : d9 g0)
    {lambda : ℝ} (aaY : lambda ∈ Icc 0 1)
    {R : ℝ} (hleft : lambda * N.epsilon⁻¹ ≤ R) (hR : R < N.epsilon⁻¹)
    (m : ℕ) (hm : m ≤ Nat.floor N.epsilon⁻¹) {rho : ℝ} (jD : 0 < rho) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      |s - t| < delta → ∀ q : aZ,
        ∀ z ∈ Icc (-N.epsilon⁻¹) N.epsilon⁻¹, ∀ j ≤ m, ∀ i l : Fin 3,
          ‖iteratedFDeriv ℝ j (fun y =>
            vh
                (awJ lambda 0
                  (oP (F.metric s) N.cO)) (chartAt E₂ q) y i l -
              vh
                (awJ lambda 0
                  (oP (F.metric t) N.cO)) (chartAt E₂ q) y i l)
            (0, z)‖ < rho := by
  obtain ⟨delta, hdelta, hmod⟩ := pHQ hab F N hR m hm jD
  refine ⟨delta, hdelta, ?_⟩
  intro s hs t ht hst q z hz j hj i l
  have tO := pHP aaY.1 hleft hz
  have hopen : lambda * z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨(neg_lt_neg hR).trans_le tO.1, tO.2.trans_lt hR⟩
  let f : V → ℝ := fun y =>
    vh (oP (F.metric s) N.cO)
        (chartAt E₂ q) y i l -
      vh (oP (F.metric t) N.cO)
        (chartAt E₂ q) y i l
  have hf : Qh ℝ ∞ f (aCj lambda 0 (0, z)) := by
    simpa only [aCj, add_zero] using
      (jTJ N (F.metric s) q i l hopen).sub
        (jTJ N (F.metric t) q i l hopen)
  have h := lXJ aaY
    (aNf lambda i * aNf lambda l)
    (pHN aaY i l) f (0, z) j hf
  have heq : (fun y => vh
      (awJ lambda 0 (oP (F.metric s) N.cO))
        (chartAt E₂ q) y i l -
      vh
        (awJ lambda 0 (oP (F.metric t) N.cO))
        (chartAt E₂ q) y i l) = fun y => aNf lambda i * aNf lambda l *
          f (aCj lambda 0 y) := by
    funext y
    rw [jTI, jTI]
    simp only [f, mul_sub]
  rw [heq]
  exact h.trans_lt (by
    simpa only [f, aCj, add_zero] using hmod s hs t ht hst q _ tO j hj i l)
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
open nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V" => n6
theorem xxm
    {M : Type u} [Qb M] [Qd E₃ M]
    [Qe (𝓡 3) ∞ M]
    {a b : ℝ} (hab : a < b) (F : bY 3 M (Icc a b))
    {g0 : RiemannianMetric 3 M} (N : d9 g0)
    {lambda : ℝ} (aaY : lambda ∈ Icc 0 1)
    {R : ℝ} (hleft : lambda * N.epsilon⁻¹ < R) (hR : R < N.epsilon⁻¹)
    (m : ℕ) {rho : ℝ} (jD : 0 < rho) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ c : ℝ, |c| < delta →
      |c| < R - lambda * N.epsilon⁻¹ ∧
      ∀ t ∈ Icc a b, ∀ q : aZ,
        ∀ z ∈ Icc (-N.epsilon⁻¹) N.epsilon⁻¹, ∀ j ≤ m, ∀ i l : Fin 3,
          ‖iteratedFDeriv ℝ j (fun y =>
            vh
                (awJ lambda c
                  (oP (F.metric t) N.cO)) (chartAt E₂ q) y i l -
              vh
                (awJ lambda 0
                  (oP (F.metric t) N.cO)) (chartAt E₂ q) y i l)
            (0, z)‖ < rho := by
  obtain ⟨B, hB, hbound⟩ := xw9 hab F N hR m
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hden : 0 < B + 1 := by linarith
  let delta := min (R - lambda * N.epsilon⁻¹) (rho / (B + 1))
  have hdelta : 0 < delta := lt_min (sub_pos.mpr hleft) (div_pos jD hden)
  refine ⟨delta, hdelta, ?_⟩
  intro c hc
  have adr : |c| < R - lambda * N.epsilon⁻¹ := hc.trans_le (min_le_left _ _)
  have cQ : B * |c| < rho := by
    have h := (lt_div_iff₀ hden).mp (hc.trans_le (min_le_right _ _))
    nlinarith only [h, abs_nonneg c]
  refine ⟨adr, ?_⟩
  intro t ht q z hz j hj i l
  have pIm : |lambda * z| ≤ lambda * N.epsilon⁻¹ := by
    rw [abs_mul, abs_of_nonneg aaY.1]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr hz) aaY.1
  have hzero : lambda * z ∈ Icc (-R) R := abs_le.mp (pIm.trans hleft.le)
  have cxY : |lambda * z + c| < R := by
    calc
      _ ≤ |lambda * z| + |c| := abs_add_le _ _
      _ < lambda * N.epsilon⁻¹ + (R - lambda * N.epsilon⁻¹) :=
        add_lt_add_of_le_of_lt pIm adr
      _ = R := by ring
  have hshift : lambda * z + c ∈ Icc (-R) R := abs_le.mp cxY.le
  let f : V → ℝ := fun y =>
    vh (oP (F.metric t) N.cO)
      (chartAt E₂ q) y i l
  have hf (s : ℝ) (hs : s ∈ Icc (-R) R) : Qh ℝ ∞ f (0, s) := by
    apply (b2g
      (F.metric t) N.acz q i l).contDiffAt
    apply ((chartAt E₂ q).open_target.prod isOpen_Ioo).mem_nhds
    exact ⟨by rw [bfL]; trivial,
      (neg_lt_neg hR).trans_le hs.1, hs.2.trans_lt hR⟩
  have hfc : Qh ℝ ∞ f (aCj lambda c (0, z)) := hf _ hshift
  have hf0 : Qh ℝ ∞ f (aCj lambda 0 (0, z)) := by
    simpa only [aCj, add_zero] using hf _ hzero
  have hdiff : ‖iteratedFDeriv ℝ j f (aCj lambda c (0, z)) -
      iteratedFDeriv ℝ j f (aCj lambda 0 (0, z))‖ ≤ B * |c| := by
    simpa only [f, aCj, add_zero, add_sub_cancel_left] using
      hbound t ht q _ hshift _ hzero j hj i l
  let A : V → ℝ := fun y => f (aCj lambda c y) -
    f (aCj lambda 0 y)
  have dEK : ‖iteratedFDeriv ℝ j A (0, z)‖ ≤ B * |c| := by
    apply (xxa lambda c f (0, z) j hfc hf0).trans
    calc
      _ ≤ (B * |c|) * 1 := mul_le_mul hdiff
        (pow_le_one₀ (norm_nonneg _) (pHO aaY))
        (pow_nonneg (norm_nonneg _) _) (mul_nonneg hB0 (abs_nonneg c))
      _ = _ := mul_one _
  have jU (d : ℝ) : ContDiff ℝ ∞ (aCj lambda d) :=
    contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).add contDiff_const)
  have hA : Qh ℝ ∞ A (0, z) :=
    (hfc.comp (0, z) (jU c).contDiffAt).sub
      (hf0.comp (0, z) (jU 0).contDiffAt)
  let w := aNf lambda i * aNf lambda l
  have hw (k : Fin 3) : |aNf lambda k| ≤ 1 := by
    unfold aNf
    split_ifs
    · simpa only [abs_of_nonneg aaY.1] using aaY.2
    · norm_num
  have hw1 : |w| ≤ 1 := by
    dsimp only [w]
    rw [abs_mul]
    exact (mul_le_mul (hw i) (hw l) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  let G : e8 → V →L[ℝ] V →L[ℝ] ℝ := fun z =>
    let G0 : E₃ →L[ℝ] E₃ →L[ℝ] ℝ := (F.metric t).inner (N.cO z)
    let D : V →L[ℝ] E₃ := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z
    G0.bilinearComp D D
  have hcoeff (d : ℝ) (y : V) : vh
      (awJ lambda d (oP (F.metric t) N.cO))
      (chartAt E₂ q) y i l = w * f (aCj lambda d y) :=
    ew6 lambda d G q y i l
  have heq : (fun y => vh
        (awJ lambda c (oP (F.metric t) N.cO))
          (chartAt E₂ q) y i l -
      vh
        (awJ lambda 0 (oP (F.metric t) N.cO))
          (chartAt E₂ q) y i l) = fun y => w • A y := by
    funext y
    rw [hcoeff, hcoeff]
    simp only [A, smul_eq_mul, mul_sub]
  rw [heq, iteratedFDeriv_const_smul_apply' (hA.of_le (by exact_mod_cast le_top)), norm_smul]
  calc
    _ ≤ 1 * ‖iteratedFDeriv ℝ j A (0, z)‖ := mul_le_mul_of_nonneg_right hw1 (norm_nonneg _)
    _ ≤ B * |c| := by simpa only [one_mul] using dEK
    _ < rho := cQ
end PoincareMT.Proofs.je
end
section
open Set
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.je
theorem xOg
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [Qf M] [Qk M] [T2Space M] [T3Space M] [Qj M]
    {g : RiemannianMetric 3 M} (N : d9 g)
    (hcomplete : mC g) (hsec : N.connection.ahW)
    (hepsilon : N.epsilon ≤ 1 / 100)
    {gamma sigma : ℝ → M} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (kN : g.og gamma (Icc 0 a))
    (oO : g.og sigma (Icc 0 b))
    (axj : gamma 0 = N.center) (bb1 : sigma 0 = N.center)
    (jVf : ∀ s ∈ Icc 0 a,
      g.cV (gamma s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) gamma s 1) = 1)
    (jVg : ∀ s ∈ Icc 0 b,
      g.cV (sigma s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) sigma s 1) = 1)
    (jVh : ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 a,
      g.edist (gamma s) (gamma t) = ENNReal.ofReal |s - t|)
    (jVi : ∀ s ∈ Icc 0 b, ∀ t ∈ Icc 0 b,
      g.edist (sigma s) (sigma t) = ENNReal.ofReal |s - t|)
    (fYC : gamma a ∉ N.cO ''
      (univ ×ˢ Icc (-N.epsilon⁻¹ / 2) (N.epsilon⁻¹ / 2)))
    (fYD : sigma b ∉ N.cO ''
      (univ ×ˢ Icc (-N.epsilon⁻¹ / 2) (N.epsilon⁻¹ / 2)))
    (aMf : a ^ 2 + b ^ 2 ≤ (g.edist (gamma a) (sigma b)).toReal ^ 2) :
    ∃ s ∈ Ioc 0 a, ∃ t ∈ Ioc 0 b,
      25 * N.scale ≤ s ∧ 25 * N.scale ≤ t ∧
      MapsTo gamma (Icc 0 s) N.carrier ∧ MapsTo sigma (Icc 0 t) N.carrier ∧
      |(N.dD (gamma s)).2| = N.epsilon⁻¹ / 2 ∧
      |(N.dD (sigma t)).2| = N.epsilon⁻¹ / 2 ∧
      (N.dD (gamma s)).2 * (N.dD (sigma t)).2 < 0 := by
  have jg := N.iO
  have hcenter := N.abQ N.aay
  have cg5 := ((N.aDr N.center).mp N.aay).2
  have aiw : N.epsilon ≤ 1 / 4 := by linarith
  obtain ⟨s, hs, fnJ, l19, _⟩ :=
    N.gDt ha.le aiw kN.contMDiffOn.continuousOn
      (axj.symm ▸ hcenter) (by rw [axj, cg5]; norm_num) fYC
  obtain ⟨t, ht, ix7, fOU, _⟩ :=
    N.gDt hb.le aiw oO.contMDiffOn.continuousOn
      (bb1.symm ▸ hcenter) (by rw [bb1, cg5]; norm_num) fYD
  have agR := hs.1
  have htpos := ht.1
  have csd : Icc 0 s ⊆ Icc 0 a := fun _ hr => ⟨hr.1, hr.2.trans hs.2⟩
  have hsubT : Icc 0 t ⊆ Icc 0 b := fun _ hr => ⟨hr.1, hr.2.trans ht.2⟩
  have ca2 := pN6 N hepsilon hs.1.le
    (fun r hr => kN r (csd hr)) fnJ
    (fun r hr => jVf r (csd hr)) axj l19
  have a0p := pN6 N hepsilon ht.1.le
    (fun r hr => oO r (hsubT hr)) ix7
    (fun r hr => jVg r (hsubT hr)) bb1 fOU
  have acM := g.oaa N.connection hcomplete hsec ha hb
    kN oO axj bb1 jVf jVg jVh jVi
    s ⟨hs.1.le, hs.2⟩ t ⟨ht.1.le, ht.2⟩
  have b8K : (a ^ 2 + b ^ 2 - (g.edist (gamma a) (sigma b)).toReal ^ 2) /
      (2 * a * b) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr aMf) (by positivity)
  have hterm := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 2 * s * t by positivity) b8K
  have hsum : s ^ 2 + t ^ 2 ≤ (g.edist (gamma s) (sigma t)).toReal ^ 2 := by
    linarith
  have ix8 : (N.dD (gamma s)).2 ≠
      (N.dD (sigma t)).2 := by
    intro heq
    have tO := pN7 N
      (fnJ ⟨hs.1.le, le_rfl⟩) (ix7 ⟨ht.1.le, le_rfl⟩) heq
    have aek := (sq_le_sq₀ (show 0 ≤ 25 * N.scale by positivity) hs.1.le).mpr ca2
    have afgB := (sq_le_sq₀ (show 0 ≤ 25 * N.scale by positivity) ht.1.le).mpr a0p
    have afgC := (sq_le_sq₀ ENNReal.toReal_nonneg
      (show 0 ≤ 20 * N.scale by positivity)).mpr tO
    nlinarith [sq_pos_of_pos N.iO]
  refine ⟨s, hs, t, ht, ca2, a0p, fnJ, ix7, l19, fOU, ?_⟩
  rcases abs_eq_abs.mp (l19.trans fOU.symm) with heq | heq
  · exact False.elim (ix8 heq)
  · have hnonzero : (N.dD (sigma t)).2 ≠ 0 := by
      intro hzero
      rw [hzero, abs_zero] at fOU
      have hpos : 0 < N.epsilon⁻¹ / 2 := div_pos (inv_pos.mpr N.epsilon_pos) two_pos
      linarith
    rw [heq]
    nlinarith [sq_pos_of_ne_zero hnonzero]
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
namespace PoincareMT.je
theorem xLc (C threshold : ℝ) {nO : ℝ}
    (aqL : 0 < nO) :
    ∃ r0 : ℝ, 0 < r0 ∧ r0 ≤ nO ∧ 128 ≤ r0⁻¹ ^ 2 ∧
      threshold ≤ r0⁻¹ ^ 2 ∧ nO⁻¹ ^ 2 ≤ r0⁻¹ ^ 2 ∧
      (C / 6) * nO⁻¹ ^ 2 ≤ r0⁻¹ ^ 2 ∧ r0 ^ 2 ≤ 1 / 128 := by
  let Q := max 128 (max threshold (max (nO⁻¹ ^ 2) ((C / 6) * nO⁻¹ ^ 2)))
  have cJ1 : (128 : ℝ) ≤ Q := le_max_left _ _
  have hQ : 0 < Q := lt_of_lt_of_le (by norm_num) cJ1
  have ap3 : threshold ≤ Q := (le_max_left _ _).trans (le_max_right _ _)
  have hrQ : nO⁻¹ ^ 2 ≤ Q :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCQ : (C / 6) * nO⁻¹ ^ 2 ≤ Q :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let r0 := (Real.sqrt Q)⁻¹
  have hr0 : 0 < r0 := inv_pos.mpr (Real.sqrt_pos.mpr hQ)
  have hinv : r0⁻¹ ^ 2 = Q := by
    simp only [r0, inv_inv, Real.sq_sqrt hQ.le]
  have hle : r0 ≤ nO := by
    have hi : nO⁻¹ ≤ r0⁻¹ := by
      rw [← hinv] at hrQ
      nlinarith only [hrQ, inv_pos.mpr aqL, inv_pos.mpr hr0]
    exact (inv_le_inv₀ aqL hr0).mp hi
  have aek : r0 ^ 2 = 1 / Q := by
    rw [← hinv]
    field_simp
  refine ⟨r0, hr0, hle, hinv ▸ cJ1, hinv ▸ ap3,
    hinv ▸ hrQ, hinv ▸ hCQ, ?_⟩
  rw [aek]
  exact one_div_le_one_div_of_le (by norm_num) cJ1
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
variable {M : Type u} [Qb M] [T3Space M] [SecondCountableTopology M]
  [Qf M] [Qk M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem pME
    (g : RiemannianMetric 3 M) (D : aO g) (q : M)
    {R s k : ℝ} (hR : 0 < R) (hs : 0 < s) (hsR : s ≤ R)
    (hcompact : Qi (closure (g.ball q R)))
    (m5 : ∀ x ∈ g.ball q R, ∀ v : Qc (𝓡 3) x, 0 ≤ D.e4 x v v)
    (z9 : ENNReal.ofReal (k * R ^ 3) ≤ m7 g (g.ball q R)) :
    ENNReal.ofReal (k * s ^ 3) ≤ m7 g (g.ball q s) := by
  rw [M15.auP] at z9 ⊢
  have acM := wI.lXj g q
    (by norm_num : 1 ≤ (3 : ℕ)) (by norm_num : (0 : ℝ) ≤ 0) hs hsR hcompact D
    (fun x hx v => by simpa only [mul_zero, neg_zero, zero_mul] using m5 x hx v)
  have oq : (RiemannianMetric.akE 3 0 s /
      RiemannianMetric.akE 3 0 R) * (k * R ^ 3) = k * s ^ 3 := by
    rw [RiemannianMetric.c7h (by norm_num : 1 ≤ (3 : ℕ)),
      RiemannianMetric.c7h (by norm_num : 1 ≤ (3 : ℕ))]
    field_simp [(RiemannianMetric.bzK 3).ne', hR.ne']
  have gph := RiemannianMetric.bl1
    (by norm_num : 1 ≤ (3 : ℕ)) (by norm_num : (0 : ℝ) ≤ 0) hR
  have d8c := RiemannianMetric.bl1
    (by norm_num : 1 ≤ (3 : ℕ)) (by norm_num : (0 : ℝ) ≤ 0) hs
  rw [← oq, ENNReal.ofReal_mul (div_nonneg d8c.le gph.le),
    ENNReal.ofReal_div_of_pos gph]
  exact (mul_le_mul_right z9 _).trans acM
end PoincareMT.Proofs.je
end
section
open Set Filter VectorField
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.je
open bY.Splitting
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
noncomputable def iu7
    (D : aO g) (hc : IsCoveringMap (am7 D)) :
    letI := azN D hc
    (p : auR D) → TangentSpace (𝓡 n) p := by
  letI := azN D hc
  exact fun p => (mfderiv (𝓡 n) (𝓡 n) (am7 D) p).inverse p.val.snd
theorem xpw
    (D : aO g) (hc : IsCoveringMap (am7 D))
    (hrank : ∀ y, at3 D y = 1)
    (c2M : ∀ p : auR D,
      ∃ (U : Set M) (V : (y : M) → TangentSpace (𝓡 n) y),
        IsOpen U ∧ p.val.proj ∈ U ∧
        ContMDiffOn (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) U ∧ V p.val.proj = p.val.snd ∧
        ∀ y ∈ U, g.inner y (V y) (V y) = 1 ∧
          (∀ w, D.e4 y (V y) w = 0) ∧ ∀ w, D.connection V y w = 0) :
    letI := azN D hc
    letI := aEW D hc
    let g' := b6W D hc
    let W := iu7 D hc
    ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% W) ∧
      ∀ p, g'.inner p (W p) (W p) = 1 ∧
        ∀ v, g'.abj.connection W p v = 0 := by
  let := azN D hc
  let := aEW D hc
  let g' := b6W D hc
  let D' := g'.abj
  let proj := am7 D
  let W := iu7 D hc
  have r8 := bAQ D hc
  have hinv (p : auR D) : (mfderiv (𝓡 n) (𝓡 n) proj p).IsInvertible :=
    ⟨r8.mfderivToContinuousLinearEquiv (by simp) p, rfl⟩
  have d7 (p : auR D) (v w : TangentSpace (𝓡 n) p) :
      g'.inner p v w = g.inner (proj p)
        (mfderiv (𝓡 n) (𝓡 n) proj p v) (mfderiv (𝓡 n) (𝓡 n) proj p w) := rfl
  have hlocal (p : auR D) :
      ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% W) p ∧
      g'.inner p (W p) (W p) = 1 ∧ ∀ v, D'.connection W p v = 0 := by
    obtain ⟨U, V, hU, hp, hV, hVp, hn⟩ := c2M p
    have heq : W =ᶠ[𝓝 p] mpullback (𝓡 n) (𝓡 n) proj V := by
      filter_upwards [jKI D hU V hV
        (fun y _ => hrank y) (fun y hy => (hn y hy).1)
        (fun y hy => (hn y hy).2.1) p hp hVp] with q hq
      change (mfderiv (𝓡 n) (𝓡 n) proj q).inverse q.val.snd =
        (mfderiv (𝓡 n) (𝓡 n) proj q).inverse (V (proj q))
      rw [hq]
      rfl
    have hVs : ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) (proj p) :=
      hV.contMDiffAt (hU.mem_nhds hp)
    have hWs : ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
        (T% (mpullback (𝓡 n) (𝓡 n) proj V)) p :=
      hVs.mpullback_vectorField_preimage (m := ∞) (n := ∞) (f := proj) (x₀ := p)
        (show ContMDiffAt (𝓡 n) (𝓡 n) ∞ proj p from r8.contMDiff p)
        (hinv p) (by simp)
    have gmL : (T% W) =ᶠ[𝓝 p] (T% (mpullback (𝓡 n) (𝓡 n) proj V)) := by
      filter_upwards [heq] with q hq
      exact congrArg (fun v => (⟨q, v⟩ : TangentBundle (𝓡 n) (auR D))) hq
    refine ⟨hWs.congr_of_eventuallyEq gmL, ?_, ?_⟩
    · change g.inner (proj p)
        ((mfderiv (𝓡 n) (𝓡 n) proj p)
          ((mfderiv (𝓡 n) (𝓡 n) proj p).inverse p.val.snd))
        ((mfderiv (𝓡 n) (𝓡 n) proj p)
          ((mfderiv (𝓡 n) (𝓡 n) proj p).inverse p.val.snd)) = 1
      rw [(hinv p).self_apply_inverse]
      exact p.property.1
    · intro v
      have hconn := D'.bZP D (r8.contMDiff p)
        (Eventually.of_forall hinv) (Eventually.of_forall d7)
        (hVs.mdifferentiableAt (by simp)) v
      have hz : D.connection V (am7 D p)
          (mfderiv (𝓡 n) (𝓡 n) (am7 D) p v) = 0 :=
        (hn _ hp).2.2 _
      rw [hz, map_zero] at hconn
      have aap := D'.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        ((hWs.congr_of_eventuallyEq gmL).mdifferentiableAt (by simp))
        (hWs.mdifferentiableAt (by simp)) Filter.univ_mem heq
      exact (congrArg (fun A => A v) aap).trans hconn
  exact ⟨fun p => (hlocal p).1, fun p => (hlocal p).2⟩
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.je
open bY.Splitting
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem xoN
    (D : aO g) (hrank : ∀ y, at3 D y = 1)
    (c2M : ∀ x : M,
      ∃ (U : Set M) (V : (y : M) → Qc (𝓡 3) y),
        IsOpen U ∧ x ∈ U ∧
        Qg (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞ (T% V) U ∧
        ∀ y ∈ U, g.inner y (V y) (V y) = 1 ∧ ∀ w, D.e4 y (V y) w = 0) :
    Nonempty (eSl D) := by
  have heven (x : M) : IsEvenlyCovered (am7 D) x fmQ := by
    obtain ⟨U, V, hU, hx, hV, aag⟩ := c2M x
    exact ⟨inferInstance, U, hx, hU,
      hU.preimage (fW5 D),
      lWb D V hV (fun y _ => hrank y)
        (fun y hy => (aag y hy).1) (fun y hy => (aag y hy).2), fun _ => rfl⟩
  have hcover : Qw (am7 D) :=
    fun x => (heven x).to_isEvenlyCovered_preimage
  have hcard (x : M) : Nat.card (am7 D ⁻¹' {x}) = 2 := by
    rw [← Nat.card_congr (heven x).fiberHomeomorph.toEquiv]
    exact Set.ncard_pair (by norm_num : (1 : ℝ) ≠ -1)
  exact ⟨{
    covering := hcover
    fSN := hcard
    a0O := pcq D
    eai := gC3 D
    a0O_projection := fun p => pcr D p
    a0O_free := jKK D
  }⟩
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.alE.bnc
variable {F : kW.{u}} (W : al9 F)
  (L : ∀ t, t ∈ F.lG → t ∈ W.interval →
    a6O 3 (F.slice t).carrier)
def data : apc W where
  generalized := generalized W L
  aPg := rfl
  history := realization W L
  b2n := b2n W
  aBH t _ := aBH W t
  dqx t _ := dqx W t
  ewU t _ := ewU W t
  b4V t _ := b4V W t
  l6M := l6M W
  ecm _C _origin _scale _J _U hJ hU htime e :=
    (realization W L).ecm W rfl e hJ htime (b2n W) hU
  cJP _C _origin _scale _J _U hU htime e anG :=
    cJP W L e htime anG hU
end PoincareMT.alE.bnc
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aC8
variable {F : kW.{u}} (E : aC8 F)
def yeD (t : ℝ) (ht : t ∈ F.vO) {epsilon : ℝ}
    (N : bfY F t epsilon) : bfY E.extended t epsilon := by
  let e := (E.identify t ht).symm
  have H : aI5 (E.extended.metric t) (F.metric t) e 1 :=
    Homothety.b4U _ _ _ 1 (by norm_num) (E.fkW t ht)
  let K := N.b9.boV (E.fkW t ht) H (E.extended.connection t)
  let d := E.c2r N.cylinder
  let c := d.dU8 e
  have jU (z : e8)
      (hz : z.2 ∈ Ioo (-N.b9.epsilon⁻¹) N.b9.epsilon⁻¹) :
      N.b9.cO z ∈ N.b9.carrier := by
    have h := N.b9.cO_eq (z.1, ⟨z.2, hz⟩)
    exact h ▸ (N.b9.coordinate (z.1, ⟨z.2, hz⟩)).property
  have yP : ∀ h x, x ∈ K.carrier → HEq (c.forward 0 h x) x := by
    intro h x hx
    have hz := E.ipK (N.cylinder.afN ⟨0, h, rfl⟩) ht
      (by simp) (N.dpx h (e x) hx)
    change HEq (c.forward 0 h x) ((E.identify t ht) (e x)) at hz
    simpa only [e, Diffeomorph.apply_symm_apply] using hz
  have mK : aiP epsilon (Ioc (-1 : ℝ) 0)
      (azP c K.cO) := by
    apply aiP.congr
      (B' := azP N.cylinder N.b9.cO) ?_
      N.aj0
    intro s hs z hz v w
    have hz : z.2 ∈ Ioo (-N.b9.epsilon⁻¹) N.b9.epsilon⁻¹ := by
      simpa only [N.aaX] using hz
    have hmem : e (K.cO z) ∈ N.b9.carrier := by
      change e (e.symm (N.b9.cO z)) ∈ N.b9.carrier
      rw [e.apply_symm_apply]
      exact jU z hz
    have hdiff := (K.acz.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz⟩)).mdifferentiableAt
      (by simp)
    have hcomp : e ∘ K.cO = N.b9.cO := by
      funext z
      exact e.apply_symm_apply _
    have hd : (mfderiv (𝓡 3) (𝓡 3) e (K.cO z)).comp
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) K.cO z) =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.b9.cO z := by
      rw [← mfderiv_comp z (e.contMDiff.mdifferentiable (by simp) _) hdiff, hcomp]
    have hv (v : aiK z) :
        mfderiv (𝓡 3) (𝓡 3) e (K.cO z)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) K.cO z v) =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.b9.cO z v :=
      congrArg (fun A => A v) hd
    simp only [azP, dif_pos hs]
    rw [d.iy5 e N.b9.rO s hs
      (K.cO z) hmem, hv v, hv w]
    change d.abL s hs (e (e.symm (N.b9.cO z))) _ _ = _
    rw [e.apply_symm_apply]
    exact E.eaX N.cylinder N.b9.rO s hs
      (N.b9.cO z) (jU z hz) _ _
  exact ⟨K, N.aaX, rfl, c, yP, mK⟩
theorem jXT (t : ℝ) (ht : t ∈ F.vO)
    (x : (F.slice t).carrier) (epsilon C : ℝ)
    (h : ajR F t x epsilon C) :
    ajR E.extended t (E.identify t ht x) epsilon C := by
  let e := (E.identify t ht).symm
  have he : ame (E.extended.metric t) (F.metric t) e 1 :=
    E.fkW t ht
  have H : aI5 (E.extended.metric t) (F.metric t) e 1 :=
    Homothety.b4U _ _ _ 1 (by norm_num) he
  cases h with
  | b9 N hcenter =>
    refine .b9 (E.yeD t ht N) ?_
    exact congrArg (E.identify t ht) hcenter
  | cap N hepsilon hconstant _ lP =>
    refine .cap (N.boV he H (E.extended.connection t)) hepsilon hconstant rfl ?_
    change (E.identify t ht).symm (E.identify t ht x) ∈ N.core
    simpa only [Diffeomorph.symm_apply_apply] using lP
  | component N hmem =>
    refine .component (N.boV he H (E.extended.connection t)) ?_
    change (E.identify t ht).symm (E.identify t ht x) ∈ N.carrier
    simpa only [Diffeomorph.symm_apply_apply] using hmem
  | round N hmem =>
    refine .round (N.boV he) ?_
    change (E.identify t ht).symm (E.identify t ht x) ∈ N.carrier
    simpa only [Diffeomorph.symm_apply_apply] using hmem
end PoincareMT.aC8
end
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.alE.Terminal.Gluing
variable {ι : Type u} [Countable ι] {S : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {K : agd}
  {g₀ : k5} (I : ι → aPV K g)
  (R : ∀ i, aCQ g₀ (I i)) (U : Opens S.carrier) (hU : Nonempty U)
  (hd : Pairwise (fun i j => Disjoint ((I i).aAn : Set S.carrier)
    ((I j).aAn : Set S.carrier)))
  (hc : ∀ i, Disjoint (U : Set S.carrier) (I i).b9.lK)
def foJ : Set (vY I R U hU hd hc).carrier :=
  (⋃ i, interior (bQi I R U hU hd hc i).carrier)ᶜ
theorem ygg :
    foJ I R U hU hd hc ∪ ⋃ i, (bQi I R U hU hd hc i).carrier = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases hx : x ∈ foJ I R U hU hd hc
  · exact Or.inl hx
  · have hi : x ∈ ⋃ i, interior (bQi I R U hU hd hc i).carrier :=
      not_not.mp hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hi
    exact Or.inr (mem_iUnion.mpr ⟨i, interior_subset hi⟩)
theorem pXZ (i : ι) :
    foJ I R U hU hd hc ∩ (bQi I R U hU hd hc i).carrier =
      frontier (bQi I R U hU hd hc i).carrier := by
  rw [frontier, (bQi I R U hU hd hc i).cBG.isClosed.closure_eq]
  ext x
  constructor
  · rintro ⟨hx, hxi⟩
    exact ⟨hxi, fun h => hx (mem_iUnion.mpr ⟨i, h⟩)⟩
  · rintro ⟨hxi, hnot⟩
    refine ⟨?_, hxi⟩
    intro hx
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
    by_cases hij : i = j
    · exact hnot (hij ▸ hxj)
    · exact Set.disjoint_left.mp (pX0 I R U hU hd hc hij)
        hxi (interior_subset hxj)
theorem pXX (i : ι) :
    foJ I R U hU hd hc ∩ (bQi I R U hU hd hc i).carrier =
      blo I R U hU hd hc i '' ((R i).collapse '' (I i).b9.lK) := by
  rw [pXZ, l8K]
theorem yge (i : ι) :
    Disjoint (interior (foJ I R U hU hd hc)) (bQi I R U hU hd hc i).carrier := by
  rw [← ygh]
  apply Disjoint.closure_right _ isOpen_interior
  apply Set.disjoint_left.mpr
  intro x hx hi
  exact interior_subset hx (mem_iUnion.mpr ⟨i, hi⟩)
end PoincareMT.alE.Terminal.Gluing
end
end
section
noncomputable section
open Set TopologicalSpace Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.alE.Terminal.Gluing
variable {ι : Type u} [Countable ι] {S : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {K : agd}
  {g₀ : k5} (I : ι → aPV K g)
  (R : ∀ i, aCQ g₀ (I i)) (U : Opens S.carrier) (hU : Nonempty U)
  (hd : Pairwise (fun i j => Disjoint ((I i).aAn : Set S.carrier)
    ((I j).aAn : Set S.carrier)))
  (hc : ∀ i, Disjoint (U : Set S.carrier) (I i).b9.lK)
def iAQ : Set (vY I R U hU hd hc).carrier :=
  range (fun i => blo I R U hU hd hc i (R i).tip)
theorem yfL [Finite ι] : (iAQ I R U hU hd hc).Finite := finite_range _
theorem yfO (x : U) :
    b2w I R U hU hd hc x ∉ iAQ I R U hU hd hc := by
  rintro ⟨i, hi⟩
  have hx := (jX1 I R U hU hd hc i x).mp ⟨(R i).tip, hi⟩
  have he : (R i).collapse x.val = (R i).tip :=
    (dra I R U hU hd hc i).injective
      ((eWe I R U hU hd hc i x hx).symm.trans hi.symm)
  exact (R i).iAP hx he
theorem pXP (i : ι) (x : (R i).output.carrier) :
    blo I R U hU hd hc i x ∈ iAQ I R U hU hd hc ↔ x = (R i).tip := by
  constructor
  · rintro ⟨j, hj⟩
    by_cases hij : i = j
    · subst j
      exact ((dra I R U hU hd hc i).injective hj).symm
    · exact False.elim (Set.disjoint_left.mp (jX2 I R U hU hd hc hij)
        ⟨x, rfl⟩ ⟨(R j).tip, hj⟩)
  · rintro rfl
    exact mem_range_self i
theorem yfI :
    (⋃ j, range (jX8 I R U hU hd hc j)) = (iAQ I R U hU hd hc)ᶜ := by
  ext q
  constructor
  · intro hq
    obtain ⟨j, x, rfl⟩ := mem_iUnion.mp hq
    cases j with
    | none => exact yfO I R U hU hd hc x
    | some i =>
      intro hx
      exact x.property ((pXP I R U hU hd hc i x.val).mp hx)
  · intro hq
    rcases jXZ I R U hU hd hc q with ⟨x, rfl⟩ | ⟨i, x, rfl⟩
    · exact mem_iUnion.mpr ⟨none, x, rfl⟩
    · have hx : x ≠ (R i).tip := fun he =>
        hq ((pXP I R U hU hd hc i x).mpr he)
      exact mem_iUnion.mpr ⟨some i, ⟨x, hx⟩, rfl⟩
end PoincareMT.alE.Terminal.Gluing
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.bPT
variable (F : kW.{u}) {a : ℝ} (ha : a ∈ F.vO)
    [IsEmpty (F.slice a).carrier]
theorem admissible (m13 : avd.{u} 3)
    (h : ayj F) : ayj (flow F ha) := by
  constructor
  · intro T hT hNew i
    change T ∈ F.lG at hT
    let : Nonempty (F.slice T).carrier := by
      simpa only [flow, slice, bo2 F ha T hT T le_rfl] using hNew
    rcases h.eTe T hT i with ⟨N⟩
    exact ⟨wB6 F ha T hT i N⟩
  · intro T hT hNew t hstart x hx
    change T ∈ F.lG at hT
    let : Nonempty (F.slice T).carrier := by
      simpa only [flow, slice, bo2 F ha T hT T le_rfl] using hNew
    let E := F.event T hT
    let c := aIO.identify F.slice (fun s => min s a) E.kQ
      (bo2 F ha T hT _ E.ag9.le)
    have hnot : c.symm x ∉ interior E.acu := by
      intro ajL
      apply hx
      have himage := E.lJU
        (fun s => min s a) (bo2 F ha T hT)
      change x ∈ interior (E.bF9 (fun s => min s a)
        (bo2 F ha T hT)).acu
      rw [← himage]
      change x ∈ interior (c.toHomeomorph '' E.acu)
      rw [← c.toHomeomorph.image_interior]
      exact ⟨c.symm x, ajL, c.apply_symm_apply x⟩
    have aR4 : t.1 ∈ F.vO :=
      F.aJc.out F.zero_mem (F.aiI hT)
        ⟨E.ayz.trans t.2.1, t.2.2.le⟩
    have hold := (extension F ha).dpF m13 t.1 aR4
      (E.abr t (c.symm x)) F.parameters.epsilon F.parameters.C
      (h.eTf T hT t hstart (c.symm x) hnot)
    have hmap : (extension F ha).identify t.1 aR4 (E.abr t (c.symm x)) =
        ((flow F ha).event T hT).abr t x := by
      change identify F ha t.1 aR4 _ = _
      rw [fUb F ha _ _ (t.2.2.le.trans (F.eTm ha hT))]
      change aIO.identify F.slice (fun s => min s a) t.1
        (bo2 F ha T hT _ t.2.2.le) (E.abr t (c.symm x)) =
          (E.bF9 (fun s => min s a) (bo2 F ha T hT)).abr t x
      have hm := E.fUa
        (fun s => min s a) (bo2 F ha T hT) t (c.symm x)
      simpa only [c, Diffeomorph.apply_symm_apply] using hm.symm
    rw [hmap] at hold
    exact hold
  · intro T hT hNew t hstart x
    change T ∈ F.lG at hT
    let : IsEmpty (F.slice T).carrier := by
      simpa only [flow, slice, bo2 F ha T hT T le_rfl] using hNew
    let E := F.aPe T hT
    let c := aIO.identify F.slice (fun s => min s a) E.kQ
      (bo2 F ha T hT _ E.ag9.le)
    have aR4 : t.1 ∈ F.vO :=
      F.aJc.out F.zero_mem (F.aiI hT)
        ⟨E.ayz.trans t.2.1, t.2.2.le⟩
    have hold := (extension F ha).dpF m13 t.1 aR4
      (E.abr t (c.symm x)) F.parameters.epsilon F.parameters.C
      (h.fT3 T hT t hstart (c.symm x))
    have hmap : (extension F ha).identify t.1 aR4 (E.abr t (c.symm x)) =
        ((flow F ha).aPe T hT).abr t x := by
      change identify F ha t.1 aR4 _ = _
      rw [fUb F ha _ _ (t.2.2.le.trans (F.eTm ha hT))]
      change aIO.identify F.slice (fun s => min s a) t.1
        (bo2 F ha T hT _ t.2.2.le) (E.abr t (c.symm x)) =
          (E.bF9 (fun s => min s a) (bo2 F ha T hT)).abr t x
      have hm := E.fUa
        (fun s => min s a) (bo2 F ha T hT) t (c.symm x)
      simpa only [c, Diffeomorph.apply_symm_apply] using hm.symm
    rw [hmap] at hold
    exact hold
end PoincareMT.bPT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.aC8
variable {F : kW.{u}} (E : aC8 F)
theorem lJZ (m13 : avd.{u} 3)
    {J : Set ℝ} {r : ℝ} (hJ : J ⊆ F.vO)
    (h : apl F J r) : apl E.extended J r := by
  intro t ht _ x hx
  let f := E.identify t (hJ ht)
  obtain ⟨y, rfl⟩ := f.surjective x
  have H := E.ctA m13 t (hJ ht)
  have hy : r⁻¹ ^ 2 ≤ (F.connection t).aF y := by
    rw [H.c18 (F.connection t) (E.extended.connection t)]
    exact hx
  change ajR E.extended t (E.identify t (hJ ht) y)
    E.extended.parameters.epsilon E.extended.parameters.C
  simpa only [E.a1T] using
    E.dpF m13 t (hJ ht) y _ _ (h t ht (hJ ht) y hy)
theorem lJ0 (m13 : avd.{u} 3)
    {J : Set ℝ} {kappa : ℝ} (hJ : J ⊆ F.vO)
    (h : cBJ F J kappa) : cBJ E.extended J kappa := by
  intro t ht _ x mo r hr byH d yP acn
  let f := E.identify t (hJ ht)
  obtain ⟨x, rfl⟩ := f.surjective x
  have H : aI5 (F.metric t) (E.extended.metric t) f 1 :=
    E.ctA m13 t (hJ ht)
  have htime : ∀ s ∈ Icc (-r ^ 2) 0, t + s / 1 ∈ F.vO := by
    intro s hs
    have hn := E.extended.ao7 (d.afN ⟨s, hs, rfl⟩)
    exact F.aJc.out F.zero_mem (hJ ht)
      ⟨hn, by simpa only [div_one, add_le_iff_nonpos_right] using hs.2⟩
  have hball : (F.metric t).ball x r ⊆ f ⁻¹' (E.extended.metric t).ball (f x) r :=
    (H.evf x r).subset
  let c := ((E.fZ7 d htime).dU8 f).restrictSource hball
  have hc : ∀ h y, y ∈ (F.metric t).ball x r → HEq (c.forward 0 h y) y := by
    intro h y hy
    have hz := E.yr6 (htime 0 h) (hJ ht) (by simp)
      (yP h (f y) (hball hy))
    change HEq (c.forward 0 h y) (f.symm (f y)) at hz
    simpa only [f.symm_apply_apply] using hz
  have hbound : ∀ s hs y, y ∈ (F.metric t).ball x r →
      (F.connection (t + s / 1)).iQ (c.forward s hs y) ≤ r⁻¹ ^ 2 := by
    intro s hs y hy
    let e := E.identify (t + s / 1) (htime s hs)
    have hc := (E.ctA m13 (t + s / 1) (htime s hs)).bEU
      (F.connection (t + s / 1)) (E.extended.connection (t + s / 1))
      (e.symm (d.forward s hs (f y)))
    have hc' : (E.extended.connection (t + s / 1)).iQ
        (d.forward s hs (f y)) =
        (F.connection (t + s / 1)).iQ (c.forward s hs y) := by
      change (E.extended.connection (t + s / 1)).iQ
        (d.forward s hs (f y)) =
        (F.connection (t + s / 1)).iQ (e.symm (d.forward s hs (f y)))
      simpa only [e, Diffeomorph.apply_symm_apply, div_one] using hc
    rw [← hc']
    exact acn s hs (f y) (hball hy)
  have hr' : r ≤ F.parameters.epsilon := by
    simpa only [E.a1T] using byH
  have hv := h t ht (hJ ht) x
    (fun hp => mo (E.yr7 m13 t (hJ ht) x hp))
    r hr hr' c hc hbound
  rw [H.evf x r, H.gDc] at hv
  exact hv
end PoincareMT.aC8
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.Proofs.wI
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qf M] [Qk M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M} (N : d9 g)
theorem yku (q r : aZ) :
    g.edist (N.cO (q, 0)) (N.cO (r, 0)) ≤
      ENNReal.ofReal (N.scale * Real.sqrt (1 + N.epsilon)) *
        b6X.edist q r := by
  have hzero : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  have jU (q : aZ) :
      ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ N.cO (q, 0) :=
    N.acz.contMDiffAt
      (N.aJf.mem_nhds ⟨mem_univ q, hzero⟩)
  let F : aZ → M := fun q => N.cO (q, 0)
  have hF : Qn (𝓡 2) (𝓡 3) 1 F := by
    intro q
    exact ((jU q).comp q
      (contMDiffAt_id.prodMk contMDiffAt_const)).of_le (by simp)
  have hderiv (q : aZ) (v : Qc (𝓡 2) q) :
      mfderiv (𝓡 2) (𝓡 3) F q v =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (q, 0) (v, 0) := by
    dsimp only [TangentSpace] at v ⊢
    change mfderiv (𝓡 2) (𝓡 3)
      (N.cO ∘ fun q : aZ => (q, (0 : ℝ))) q v = _
    have h := mfderiv_comp_apply q ((jU q).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const) v
    simp only [id_eq, mfderiv_prod_left] at h
    exact h
  let C := N.scale * Real.sqrt (1 + N.epsilon)
  have aeB : 0 ≤ 1 + N.epsilon := by linarith [N.epsilon_pos]
  have hC : 0 < C := mul_pos N.iO
    (Real.sqrt_pos.mpr (by linarith [N.epsilon_pos]))
  have cSy : C ^ 2 = (1 + N.epsilon) * N.scale ^ 2 := by
    dsimp [C]
    rw [mul_pow, Real.sq_sqrt aeB]
    ring
  have hbound (q : aZ) (v : Qc (𝓡 2) q) :
      g.inner (F q) (mfderiv (𝓡 2) (𝓡 3) F q v)
        (mfderiv (𝓡 2) (𝓡 3) F q v) ≤
        C ^ 2 * b6X.inner q v v := by
    have h := (N.bAA (z := (q, 0)) hzero (v, 0)).2
    rw [hderiv, cSy]
    simpa only [b6X, a0l, oP,
      ada,
      Poincare.Geometry.Riemannian.akh.buU,
      RiemannianMetric.a8E, sub_zero, mul_one, zero_mul,
      add_zero, mul_assoc] using h
  exact b6X.bSm g hF hC hbound q r
noncomputable def iA8 (q : aZ) (a : ℝ) :
    Set e8 :=
  b6X.ball q a ×ˢ Ioo (-a) a
omit [Qf M] [Qk M] [T2Space M] [T3Space M] in
theorem lW8 (q : aZ) {a : ℝ}
    (ha : a ≤ 1) : iA8 q a ⊆ N.acG := by
  have hinv : 1 < N.epsilon⁻¹ := by
    rw [inv_eq_one_div]
    apply (lt_div_iff₀ N.epsilon_pos).mpr
    linarith [N.aiJ]
  intro z hz
  exact ⟨mem_univ _, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
theorem ykv (q : aZ)
    (hq : N.cO (q, 0) = N.center) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) :
    N.cO '' iA8 q a ⊆ g.ball N.center (4 * N.scale * a) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hzero : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  have hroot : Real.sqrt (1 + N.epsilon) < 2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 + N.epsilon by linarith [N.epsilon_pos]),
      Real.sqrt_nonneg (1 + N.epsilon), N.aiJ]
  let C := N.scale * Real.sqrt (1 + N.epsilon)
  have hC : 0 ≤ C := mul_nonneg N.iO.le (Real.sqrt_nonneg _)
  rintro x ⟨⟨r, z⟩, hz, rfl⟩
  have hdom := lW8 N q ha1 hz
  have aaW := (yku N q r).trans
    (mul_le_mul' (le_refl (ENNReal.ofReal C)) hz.1.le)
  rw [← ENNReal.ofReal_mul hC] at aaW
  have mJ := N.dCf r hzero hdom.2
  simp only [sub_zero] at mJ
  have habs : |z| ≤ a := (abs_lt.mpr hz.2).le
  have aEv := mJ.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left habs hC))
  change g.edist N.center (N.cO (r, z)) < ENNReal.ofReal _
  rw [← hq]
  calc
    _ ≤ g.edist (N.cO (q, 0)) (N.cO (r, 0)) +
        g.edist (N.cO (r, 0)) (N.cO (r, z)) :=
      Manifold.riemannianEDist_triangle
    _ ≤ ENNReal.ofReal (C * a) + ENNReal.ofReal (C * a) := add_le_add aaW aEv
    _ = ENNReal.ofReal (2 * C * a) := by
      rw [← ENNReal.ofReal_add (mul_nonneg hC ha.le) (mul_nonneg hC ha.le)]
      congr 1
      ring
    _ < ENNReal.ofReal (4 * N.scale * a) := by
      apply (ENNReal.ofReal_lt_ofReal_iff
        (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) N.iO) ha)).mpr
      have h := mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left hroot N.iO) ha
      dsimp [C]
      nlinarith
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.wI
theorem gHb (P : aBn.{u})
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} {D : aO g} {t : ℝ} {U : Set M}
    (ab5 : dpS D t U) {x : M} (hx : x ∈ U) :
    D.iQ x ≤ 13 * max (D.aF x) (Real.exp 4) := by
  obtain ⟨k1, k2, k3, h12, h23, asM, hscalar, hnorm⟩ :=
    D.eHK (P.m04.acO 3 M g D) x
  have hlog : 0 < max (-k3) 0 →
      2 * max (-k3) 0 * (Real.log (max (-k3) 0) + Real.log (1 + t) - 3) ≤
        D.aF x := by
    intro hX
    have hX' : 0 < D.agn x := by
      simpa only [aO.agn, asM] using hX
    simpa only [aO.agn, asM] using ab5.2.2 x hx hX'
  exact Poincare.jOH ab5.1 h12 h23 hscalar hnorm le_rfl hlog
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M13
export PoincareMT.aDq.aXs (dFd)
end PoincareMT.M13
namespace PoincareMT.Proofs.wI
theorem dUS.pLY
    {X : Type u} [Qb X] {time : X → ℝ} {I : mO}
    {G : wN 3 X time I} {T start : ℝ} {x : G.Point}
    {bnb : blj G T start x}
    (M : dUS G T start x bnb) (hstart : start < T) :
    ∃ y : G.Point, ∃ path : zH G T 0 (T - start) x y,
      ajV path ∧
      ag5 G path ≤ 3 * Real.sqrt (T - start) ∧
      MapsTo path.curve (Icc 0 (T - start)) bnb.cage := by
  obtain ⟨y, hy, itC, afT, _⟩ := M.pYW start ⟨le_rfl, hstart⟩
  have abf : ∃ path : zH G T 0 (T - start) x y,
      ajV path := by
    rw [← itC]
    exact M.minimizing y hy
  obtain ⟨path, hmin⟩ := abf
  have tO : ag5 G path ≤ 3 * Real.sqrt (T - start) := by
    rw [k6.dol path hmin]
    exact afT
  exact ⟨y, path, hmin, tO, bnb.fYd _ (sub_pos.mpr hstart)
    le_rfl y path (tO.trans_lt bnb.gKc)⟩
theorem ylR (P : aBn.{u})
    {K : agd} {p : afC K}
    {F : kW.{u}} {O : adG F}
    (old : apF p F O)
    {window : al9 F} (R : cnN window)
    {t : ℝ} (cnO : t ∈ abg O)
    (ht : t ∈ R.history.generalized.interval)
    (y : (R.history.generalized.slice t).carrier) :
    -6 ≤ afA R.geometry.toacL.wC
      (⟨t, y⟩ : R.history.generalized.point) := by
  have hp := old.amQ t cnO (O.adn cnO)
  have aBR : 0 ≤ t := hp.1
  have hden : 0 < 1 + 4 * t := by positivity
  have hfloor : -6 ≤ -6 / (1 + 4 * t) := (le_div_iff₀ hden).mpr (by nlinarith)
  change -6 ≤ afA R.geometry.wC
    (⟨t, y⟩ : R.history.generalized.point)
  rw [M13.dFd R.geometry P.m13 t y,
    ← R.history.aBH t ht y]
  exact hfloor.trans (hp.2.1 _ (mem_univ _))
theorem l9w (P : aBn.{u})
    {K : agd} {p : afC K}
    {F : kW.{u}} {O : adG F}
    (old : apF p F O)
    {window : al9 F} (R : cnN window)
    {T S : ℝ} {x y : R.geometry.toacL.Point}
    (path : zH R.geometry.toacL T 0 S x y)
    (hT : T ∈ abg O) (hS : S ≤ T)
    (ko : Icc (T - S) T ⊆ R.history.generalized.interval) :
    ∀ s ∈ Icc 0 S,
      -6 ≤ afA R.geometry.toacL.wC (path.curve s) := by
  intro s hs
  have lB : (path.curve s).1 = T - s := path.ay6 s hs
  have cnO : (path.curve s).1 ∈ abg O := by
    change 0 ≤ (path.curve s).1 ∧ (path.curve s).1 < O.H
    change 0 ≤ T ∧ T < O.H at hT
    rw [lB]
    constructor <;> linarith [hs.1, hs.2]
  have ht : (path.curve s).1 ∈ R.history.generalized.interval := by
    apply ko
    rw [lB]
    constructor <;> linarith [hs.1, hs.2]
  exact ylR P old R cnO ht (path.curve s).2
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.M13
export PoincareMT.aDq.aXs (gKa)
end PoincareMT.M13
namespace PoincareMT.Proofs.wI
theorem ymh (P : aBn.{u})
    {F : kW.{u}} {window : al9 F}
    (R : cnN window) {t : ℝ}
    (ht : t ∈ R.history.generalized.interval)
    {A : Set (F.slice t).carrier} (hA : IsOpen A) (hcompact : Qi (closure A))
    (l7 : closure A ⊆ aUP F t) :
    ∃ B : Set (R.geometry.toacL.slices t).Point,
      IsOpen B ∧ Qi (closure B) ∧
      (R.history.history.forward t ht ∘ (R.geometry.ag2 t).identification.symm)
        '' B = A ∧
      (R.history.history.forward t ht ∘ (R.geometry.ag2 t).identification.symm)
        '' closure B = closure A ∧
      m7 (R.geometry.toacL.slices t).abN B =
        m7 (F.metric t) A := by
  let identify := (R.geometry.ag2 t).identification
  let f := R.history.history.forward t ht ∘ identify.symm
  have hf : Topology.IsOpenEmbedding f :=
    (R.history.history.az5 t ht).comp identify.symm.toHomeomorph.isOpenEmbedding
  have hrange : range f = aUP F t := by
    rw [← R.history.b2n t ht]
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨identify.symm q, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨identify z, by simp only [f, Function.comp_apply, Diffeomorph.symm_apply_apply]⟩
  have l9J : closure A ⊆ range f := hrange ▸ l7
  let B := f ⁻¹' A
  have himage : f '' B = A := image_preimage_eq_of_subset (subset_closure.trans l9J)
  have hclosure : closure B = f ⁻¹' closure A := by
    rw [hf.isEmbedding.closure_eq_preimage_closure_image, himage]
  have hBcompact : Qi (closure B) := by
    rw [hclosure]
    exact hf.isEmbedding.isInducing.isCompact_preimage' hcompact l9J
  refine ⟨B, hA.preimage hf.continuous, hBcompact, himage, ?_, ?_⟩
  · rw [hclosure]
    exact image_preimage_eq_of_subset l9J
  · have dEZ : identify '' (identify.symm '' B) = B := by
      ext q
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        simpa only [Diffeomorph.apply_symm_apply] using hz
      · intro hq
        exact ⟨identify.symm q, mem_image_of_mem _ hq, identify.apply_symm_apply q⟩
    have aar : R.history.history.forward t ht '' (identify.symm '' B) = A := by
      rw [← image_comp]
      exact himage
    change m7 (R.geometry.realization.slices t).abN B = _
    rw [← dEZ, M13.gKa R.geometry P.m13 t,
      ← R.history.b4V t ht, aar]
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
namespace PoincareMT.Proofs.wI
noncomputable def cTP (B r : ℝ) : ℝ := r ^ 2 / (64 * B)
noncomputable def a60 (B r : ℝ) : ℝ := r ^ 2 / (2048 * B)
noncomputable def bJB (B r : ℝ) : ℝ := r / (256 * B)
theorem ymN {B r : ℝ} (hB : 1 ≤ B) (hr : 0 < r) :
    0 < cTP B r := by
  unfold cTP
  positivity
theorem fYp {B r : ℝ} (hB : 1 ≤ B) (hr : 0 < r) :
    0 < a60 B r := by
  unfold a60
  positivity
theorem jUL {B r : ℝ} (hB : 1 ≤ B) (hr : 0 < r) :
    0 < bJB B r := by
  unfold bJB
  positivity
theorem ixo {B r : ℝ} (hB : 1 ≤ B) (hr : 0 < r) :
    a60 B r < cTP B r := by
  have hd := ymN hB hr
  have heq : a60 B r = cTP B r / 32 := by
    unfold a60 cTP
    ring
  rw [heq]
  linarith
theorem l0F {B r : ℝ} (hB : 1 ≤ B) (_hr : 0 < r) :
    cTP B r ≤ r ^ 2 := by
  unfold cTP
  apply (div_le_iff₀ (by positivity : 0 < 64 * B)).mpr
  nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hB)]
theorem l9N {B r : ℝ}
    (hB : 1 ≤ B) (hr : 0 < r) :
    2 * bJB B r < r / (8 * B) := by
  have am1 : 0 < B := zero_lt_one.trans_le hB
  unfold bJB
  field_simp
  nlinarith
theorem ymp {B r : ℝ} (hB : 1 ≤ B) (hr : 0 < r) :
    bJB B r ≤ r := by
  unfold bJB
  apply (div_le_iff₀ (by positivity : 0 < 256 * B)).mpr
  nlinarith
theorem pZO {B r : ℝ} (hB : 1 ≤ B) (hr : 0 < r) :
    bJB B r ^ 2 ≤ a60 B r / 32 := by
  have am1 : 0 < B := zero_lt_one.trans_le hB
  unfold bJB a60
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 32)).mpr
  apply (le_div_iff₀ (by positivity : 0 < 2048 * B)).mpr
  field_simp
  nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hB)]
theorem ymq {B r : ℝ} (hB : 1 ≤ B) (hr : 0 < r) :
    bJB B r ^ 2 ≤ cTP B r := by
  have h := pZO hB hr
  have hp := fYp hB hr
  have hd := ixo hB hr
  linarith
theorem pZN {B r : ℝ} (hB : 1 ≤ B) (hr : 0 < r) :
    6 * (52 * r⁻¹ ^ 2) * a60 B r ≤ 1 / 2 := by
  have am1 : 0 < B := zero_lt_one.trans_le hB
  have heq : 6 * (52 * r⁻¹ ^ 2) * a60 B r = 39 / (256 * B) := by
    unfold a60
    field_simp [hr.ne', am1.ne']
    ring
  rw [heq]
  apply (div_le_iff₀ (by positivity : 0 < 256 * B)).mpr
  linarith
theorem ymr {B r : ℝ} (hB : 1 ≤ B) (hr : 0 < r) :
    52 * r⁻¹ ^ 2 ≤ (bJB B r)⁻¹ ^ 2 := by
  have b9g : 1 ≤ B ^ 2 := one_le_pow₀ hB
  have hi : 0 ≤ r⁻¹ ^ 2 := (sq_pos_of_pos (inv_pos.mpr hr)).le
  have hmul := mul_le_mul_of_nonneg_right b9g hi
  have hinv : (bJB B r)⁻¹ = 256 * B * r⁻¹ := by
    simp [bJB, div_eq_mul_inv]
  rw [hinv, mul_pow, mul_pow]
  nlinarith only [hi, hmul]
theorem ymx {B r : ℝ} (hB : 1 ≤ B) (hr : 0 < r) :
    4 * r⁻¹ ^ 2 * a60 B r ≤ 1 / 512 := by
  have am1 : 0 < B := zero_lt_one.trans_le hB
  have heq : 4 * r⁻¹ ^ 2 * a60 B r = 1 / (512 * B) := by
    unfold a60
    field_simp [hr.ne', am1.ne']
    ring
  rw [heq]
  apply (div_le_iff₀ (by positivity : 0 < 512 * B)).mpr
  linarith
end PoincareMT.Proofs.wI
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open Filter
open scoped ContDiff Topology
namespace PoincareMT.M45
open aaI rH
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
def p0J {n : ℕ} (J : afh n) :
    E n →L[ℝ] E n →L[ℝ] E n :=
  let flipL :=
    (ContinuousLinearMap.flipₗᵢ ℝ (E n) (E n) ℝ).toLinearIsometry.toContinuousLinearMap
  (ContinuousLinearMap.compL ℝ (E n) (E n →L[ℝ] ℝ) (E n) J.1.inverse).comp
    ((2⁻¹ : ℝ) • (J.2.1 + (flipL.comp J.2.1).flip - flipL.comp J.2.1.flip))
theorem p0K {n : ℕ} {J : afh n}
    (hJ : J.1.IsInvertible) : Qh ℝ ∞ (@p0J n) J := by
  have hi : Qh ℝ ∞ (fun K : afh n => K.1.inverse) J :=
    hJ.contDiffAt_map_inverse.comp J contDiffAt_fst
  have hf : ContDiff ℝ ∞ (fun A : E n →L[ℝ] E n →L[ℝ] ℝ => A.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ (E n) (E n) ℝ).contDiff
  have hf' : ContDiff ℝ ∞
      (fun A : E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] ℝ => A.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ (E n) (E n) (E n →L[ℝ] ℝ)).contDiff
  unfold p0J
  fun_prop
namespace a9m
variable {ι : Type*} {n : ℕ} {A : ι → E n → aaT n}
  {x : ι → E n} {A0 : E n → aaT n} {x0 : E n} {l : Filter ι}
theorem aax (h : a9m A x A0 x0 l)
    (hs : ∀ i, Qh ℝ ∞ (A i) (x i)) (hs0 : Qh ℝ ∞ A0 x0) :
    a9m (fun i => aaI.aax (A i)) x
      (aaI.aax A0) x0 l := by
  have hd := fun i => (hs i).fderiv_right (m := ∞) (by simp)
  have hd0 := hs0.fderiv_right (m := ∞) (by simp)
  exact h.prodMk (h.fderiv.prodMk h.fderiv.fderiv hd
    (fun i => (hd i).fderiv_right (m := ∞) (by simp)) hd0
    (hd0.fderiv_right (m := ∞) (by simp))) hs
    (fun i => (hd i).prodMk ((hd i).fderiv_right (m := ∞) (by simp))) hs0
    (hd0.prodMk (hd0.fderiv_right (m := ∞) (by simp)))
theorem e4 (h : a9m A x A0 x0 l)
    (hs : ∀ i, Qh ℝ ∞ (A i) (x i)) (hs0 : Qh ℝ ∞ A0 x0)
    (hi : ∀ i, (A i (x i)).IsInvertible) (hi0 : (A0 x0).IsInvertible) :
    a9m (fun i => bGa ∘ aaI.aax (A i)) x
      (bGa ∘ aaI.aax A0) x0 l :=
  (h.aax hs hs0).jYW (fun i => c2A (hs i))
    (fun i => fUH (hi i)) (c2A hs0)
    (fUH hi0)
theorem bgU (h : a9m A x A0 x0 l)
    (hs : ∀ i, Qh ℝ ∞ (A i) (x i)) (hs0 : Qh ℝ ∞ A0 x0)
    (hi : ∀ i, (A i (x i)).IsInvertible) (hi0 : (A0 x0).IsInvertible) :
    a9m (fun i => abq.aaZ (A i)) x
      (abq.aaZ A0) x0 l :=
  (h.aax hs hs0).jYW (fun i => c2A (hs i))
    (fun i => p0K (hi i)) (c2A hs0)
    (p0K hi0)
end a9m
end PoincareMT.M45
end
end
section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.M45
open aaI rH
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
theorem yqd {n : ℕ}
    {A C : E n → aaT n} {phi : E n → E n}
    {U V : Set (E n)} (hU : IsOpen U) (hV : IsOpen V)
    {x : E n} (hx : x ∈ U) (kMg : phi x ∈ V)
    (hA : ContDiffOn ℝ ∞ A U) (hC : ContDiffOn ℝ ∞ C V)
    (hAs : ∀ y ∈ U, ∀ v w, A y v w = A y w v)
    (hAp : ∀ y ∈ U, ∀ v, v ≠ 0 → 0 < A y v v)
    (hCs : ∀ y ∈ V, ∀ v w, C y v w = C y w v)
    (hCp : ∀ y ∈ V, ∀ v, v ≠ 0 → 0 < C y v v)
    (jw : Qh ℝ ∞ phi x)
    (hinv : ∀ᶠ y in 𝓝 x, (fderiv ℝ phi y).IsInvertible)
    {r : ℝ} (hr : 0 < r)
    (d7 : A =ᶠ[𝓝 x] (fun y => r • (C (phi y)).bilinearComp
      (fderiv ℝ phi y) (fderiv ℝ phi y))) :
    bGa (aax A x) =
      (bGa (aax C (phi x))).bilinearComp
        (fderiv ℝ phi x) (fderiv ℝ phi x) := by
  obtain ⟨gA, DA, UA, hUA, hxA, _, hIh⟩ :=
    RiemannianMetric.aIZ hU hx A hA hAs hAp
  obtain ⟨gC, DC, UC, hUC, hxC, _, juc⟩ :=
    RiemannianMetric.aIZ hV kMg C hC hCs hCp
  have hgA : gA.jd =ᶠ[𝓝 x] A :=
    eventually_of_mem (hUA.mem_nhds hxA) hIh
  have hgC : gC.jd =ᶠ[𝓝 (phi x)] C :=
    eventually_of_mem (hUC.mem_nhds hxC) juc
  let gR := aEY gC r hr
  let DR := byK gC DC r hr
  have hm : ∀ᶠ y in 𝓝 x, ∀ v w : E n, gA.inner y v w =
      gR.inner (phi y) (mfderiv (𝓡 n) (𝓡 n) phi y v)
        (mfderiv (𝓡 n) (𝓡 n) phi y w) := by
    filter_upwards [hgA, hgC.comp_tendsto jw.continuousAt, d7] with y hAy hCy hmy v w
    change gC.jd (phi y) = C (phi y) at hCy
    change gA.jd y v w =
      r * gC.jd (phi y)
        (mfderiv (𝓡 n) (𝓡 n) phi y v) (mfderiv (𝓡 n) (𝓡 n) phi y w)
    rw [hAy, hmy, hCy]
    simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.bilinearComp_apply,
      mfderiv_eq_fderiv]
    rfl
  have hi : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) phi y).IsInvertible := by
    simpa only [mfderiv_eq_fderiv] using hinv
  have abK (v w : E n) : DR.e4 (phi x) v w = DC.e4 (phi x) v w := by
    have h := M13.cGE gC gR (Diffeomorph.refl (𝓡 n) (E n) ∞)
      r hr (c2z hr) DC DR (phi x) v w
    simpa only [Diffeomorph.coe_refl, mfderiv_id, ContinuousLinearMap.id_apply, id_eq] using h
  rw [← dnM hgA,
    ← dnM hgC,
    iqH DA, iqH DC]
  ext v w
  change DA.e4 x v w = DC.e4 (phi x) (fderiv ℝ phi x v) (fderiv ℝ phi x w)
  have h := DA.ewE DR jw.contMDiffAt hi hm v w
  rw [abK] at h
  convert h using 1
  rw [mfderiv_eq_fderiv]
  rfl
end PoincareMT.M45
end
section
set_option maxSynthPendingDepth 16
open scoped ContDiff Topology BigOperators
namespace PoincareMT.M45
open rH aaI
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
noncomputable local instance afmp (n : ℕ) :
    Ql (aaT n) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afmq (n : ℕ) :
    Qr ℝ (aaT n) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afmr (n : ℕ) :
    Ql (afh n) := Prod.normedAddCommGroup
noncomputable local instance afms (n : ℕ) :
    Qr ℝ (afh n) := Prod.normedSpace
set_option maxHeartbeats 800000 in
theorem yoZ {n : ℕ}
    (B : E n → aaT n) (x : E n) (hB : Qh ℝ ∞ B x)
    (hinv : (B x).IsInvertible) (c : ℝ)
    (hscalar : aFc ∘ aax B = fun _ => c) :
    eTC (a6Y B x) = 0 := by
  have hJ := c2A hB
  have hS := ctD (J := aax B x) hinv
  have fO (i : Fin n) : fUI (a6Y B x) i = 0 := by
    have h := congrArg (fun L : E n →L[ℝ] ℝ =>
      L (EuclideanSpace.basisFun (Fin n) ℝ i))
      (fderiv_comp x (hS.differentiableAt (by simp)) (hJ.differentiableAt (by simp)))
    rw [hscalar] at h
    simpa only [fderiv_const_apply, zero_apply, ContinuousLinearMap.comp_apply,
      fUI, a6Y] using h.symm
  have kJ (i j : Fin n) : iqI (a6Y B x) i j = 0 := by
    have h := po2 hJ hS
      (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)
    rw [hscalar] at h
    have hconst : fderiv ℝ (fun _ : E n => c) = fun _ => 0 :=
      funext fun y => fderiv_const_apply (x := y) c
    rw [hconst] at h
    simpa only [fderiv_const_apply, zero_apply, iqI, a6Y]
      using h.symm
  change (∑ i, ∑ j,
    EuclideanSpace.proj j ((B x).inverse (EuclideanSpace.proj i)) *
      iqI (a6Y B x) i j) -
    (∑ i, EuclideanSpace.proj i
      (fUJ (a6Y B x).1) *
      fUI (a6Y B x) i) = 0
  simp only [fO, kJ, mul_zero, Finset.sum_const_zero, sub_self]
end PoincareMT.M45
end
section
set_option maxSynthPendingDepth 12
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.adY
open PoincareMT.aaI
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem xfX :
    ∃ delta : ℝ, 0 < delta ∧ ∃ K : ℝ, 1 ≤ K ∧
      ∀ (g : RiemannianMetric 3 E₃) (D : aO g) (e : ℝ),
        0 ≤ e → e ≤ delta → ‖aax g.jd 0 - b19‖ ≤ e →
        (1 / 2 ≤ g.inner 0 (D.gradient ahr 0)
            (D.gradient ahr 0) ∧
          g.inner 0 (D.gradient ahr 0)
            (D.gradient ahr 0) ≤ 2) ∧
        (∀ v w : E₃, |D.k8 ahr 0 v w| ≤
          K * e * g.cV 0 v * g.cV 0 w) ∧
        |D.laplacian ahr 0| ≤ K * e ∧
        1 / 2 ≤ D.aF 0 ∧
        (∀ v w : E₃, aO.afl g 0 v w →
          -K * e ≤ D.oH 0 v w) ∧
        (∀ v w : E₃, aO.afl g 0 v w →
          ahr v ^ 2 + ahr w ^ 2 ≤ 1 / 2 →
          1 / 8 ≤ D.oH 0 v w) := by
  obtain ⟨r, hr, L, hL, hb⟩ := xfY
    b19 xfZ
  let delta := min (r / 2) (min (1 / 4)
    (min (1 / (2 * (1944 * L + 76))) (1 / (8 * (324 * L + 12)))))
  have akF : 0 < delta := by dsimp [delta]; positivity
  have hdr : delta ≤ r / 2 := min_le_left _ _
  have hdq : delta ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hds : delta ≤ 1 / (2 * (1944 * L + 76)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdp : delta ≤ 1 / (8 * (324 * L + 12)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨delta, akF, max 18 (324 * L), (by norm_num : (1 : ℝ) ≤ 18).trans
    (le_max_left _ _), ?_⟩
  intro g D e he bWZ hj
  have heq : e ≤ 1 / 4 := bWZ.trans hdq
  have hes : e ≤ 1 / 2 := by linarith only [heq]
  have iJ : ‖aax g.jd 0 - b19‖ < r :=
    hj.trans_lt ((bWZ.trans hdr).trans_lt (by linarith only [hr]))
  obtain ⟨hc, _⟩ := hb _ iJ
  have hA : ‖g.jd 0 - asv 0‖ ≤ e :=
    (norm_fst_le (aax g.jd 0 - b19)).trans hj
  have fO : ‖fderiv ℝ g.jd 0‖ ≤ e := by
    have h := (norm_fst_le
      (aax g.jd 0 - b19).2).trans
        ((norm_snd_le (aax g.jd 0 - b19)).trans hj)
    simpa only [aax, b19, Prod.snd_sub, Prod.fst_sub,
      gEQ, sub_zero] using h
  have hT (a : Fin 4 → Fin 3) :
      |D.jW 0 (EuclideanSpace.basisFun (Fin 3) ℝ (a 0))
          (EuclideanSpace.basisFun (Fin 3) ℝ (a 1))
          (EuclideanSpace.basisFun (Fin 3) ℝ (a 2))
          (EuclideanSpace.basisFun (Fin 3) ℝ (a 3)) -
        dUu (fun j => EuclideanSpace.basisFun (Fin 3) ℝ (a j))| ≤ L * e := by
    have h := (hc (a 0) (a 1) (a 2) (a 3)).trans
      (mul_le_mul_of_nonneg_left hj hL.le)
    rw [dBT D, xf2] at h
    exact h
  have hG := pBy g D he hes hA
  have hS := xfi g D he hes (mul_nonneg hL.le he) hA hT
  have hH := xfv g D hes hA fO
  have bgJ : |D.laplacian ahr 0| ≤ 18 * e := by
    let : Bundle.RiemannianBundle (Qc (𝓡 3) : E₃ → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let b := g.orthonormalBasis 0
    have hdim : Module.finrank ℝ (Qc (𝓡 3) (0 : E₃)) = 3 := by
      change Module.finrank ℝ E₃ = 3
      simp
    have hn (i) : g.cV 0 (b i) = 1 := by
      have hi : g.inner 0 (b i) (b i) = 1 := b.inner_eq_one i
      rw [RiemannianMetric.cV, hi, Real.sqrt_one]
    change |∑ i, D.k8 ahr 0 (b i) (b i)| ≤ 18 * e
    calc
      _ ≤ ∑ i, |D.k8 ahr 0 (b i) (b i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (Module.finrank ℝ (Qc (𝓡 3) (0 : E₃))), 6 * e := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [hn, mul_one] using hH (b i) (b i)
      _ = _ := by simp [hdim]; ring
  have xf3 : (1944 * L + 76) * e ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (1944 * L + 76))).mp (bWZ.trans hds)
    nlinarith only [h]
  have xf4 : (324 * L + 12) * e ≤ 1 / 8 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8 * (324 * L + 12))).mp (bWZ.trans hdp)
    nlinarith only [h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hlo, hhi⟩ := abs_le.mp hG
    constructor <;> linarith only [hlo, hhi, heq]
  · intro v w
    apply (hH v w).trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (6 : ℝ) ≤ 18).trans (le_max_left _ _)) he
  · exact bgJ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he)
  · have hlo := (abs_le.mp hS).1
    nlinarith only [hlo, xf3]
  · intro v w hvw
    have h := (lTQ g D he hes (mul_nonneg hL.le he)
      hA hT v w hvw).1
    have hK := mul_le_mul_of_nonneg_right (le_max_right 18 (324 * L)) he
    nlinarith only [h, hK]
  · intro v w hvw aIm
    have h := (abs_le.mp (lTQ g D he hes
      (mul_nonneg hL.le he) hA hT v w hvw).2).1
    nlinarith only [h, aIm, xf4]
end PoincareMT.adY
end
section
set_option maxSynthPendingDepth 12
open scoped ContDiff BigOperators
namespace PoincareMT.adY
open PoincareMT.aaI
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem jR5 {F : E₃ → aaT 3} {x : E₃} {B : ℝ} :
    ‖aax F x‖ ≤ B ↔
      ∀ k : ℕ, k ≤ 2 → ‖iteratedFDeriv ℝ k F x‖ ≤ B := by
  simp only [aax, Prod.norm_def, max_le_iff]
  constructor
  · rintro ⟨h0, h1, h2⟩ k hk
    interval_cases k
    · simpa only [norm_iteratedFDeriv_zero] using h0
    · simpa only [norm_iteratedFDeriv_one] using h1
    · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
      exact h2
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa only [norm_iteratedFDeriv_zero] using h 0 (by omega)
    · simpa only [norm_iteratedFDeriv_one] using h 1 (by omega)
    · have h2 := h 2 (by omega)
      rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h2
theorem pBD
    {f : E₃ → ℝ} {G : E₃ → aaT 3} {x : E₃}
    (hf : Qh ℝ ∞ f x) (hG : Qh ℝ ∞ G x)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (aO6 : ∀ k : ℕ, k ≤ 2 → ‖iteratedFDeriv ℝ k f x‖ ≤ A)
    (xf7 : ‖aax G x‖ ≤ B) :
    ‖aax (fun p => f p • G p) x‖ ≤ 4 * A * B := by
  apply jR5.mpr
  intro k hk
  have hGj := jR5.mp xf7
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) G x‖ :=
      Poincare.Analysis.Calculus.dDl hf hG k
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A * B := by
      apply Finset.sum_le_sum
      intro i hi
      have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (aO6 i (hik.trans hk)) (Nat.cast_nonneg _))
        (hGj (k - i) ((Nat.sub_le _ _).trans hk)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hA)
    _ ≤ 4 * A * B := by
      interval_cases k <;> norm_num [Finset.sum_range_succ] <;>
        nlinarith only [mul_nonneg hA hB]
theorem jOm (c : ℝ) {G : E₃ → aaT 3} {x : E₃}
    (hG : Qh ℝ ∞ G x) :
    aax (fun p => c • G p) x = c • aax G x := by
  have fO : fderiv ℝ (fun p => c • G p) =ᶠ[nhds x] fun p => c • fderiv ℝ G p := by
    filter_upwards [(hG.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)]
      with p hp
    exact fderiv_const_smul (hp.differentiableAt (by simp)) c
  apply Prod.ext
  · rfl
  apply Prod.ext
  · exact fderiv_const_smul (hG.differentiableAt (by simp)) c
  change fderiv ℝ (fderiv ℝ (fun p => c • G p)) x = c • fderiv ℝ (fderiv ℝ G) x
  rw [fO.fderiv_eq]
  exact fderiv_const_smul
    ((hG.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)) c
end PoincareMT.adY
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
theorem xVi
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) {A T a : ℝ}
    (hA : 0 < A) (haJ : a ∈ J) (ha : a ∈ Icc (-T) 0) :
    ∃ K : Set G.limit.carrier.carrier, Qi K ∧
      ∀ᶠ k in atTop, ∃ hak : a ∈ Icc (-G.exhaustion.time k) 0,
        K ⊆ G.exhaustion.space k ∧ ∀ B eta : ℝ,
        ∀ old : aJN S (G.subsequence k) (A + 1) T B eta,
        ∀ y ∈ closure (S.aj2 (G.subsequence k) A), ∃ z ∈ K,
          old.embedding.aaF a ha y = (G.embedding k).aaF a hak z := by
  let g := G.limit.flow.metric 0
  let K : Set G.limit.carrier.carrier :=
    {z | g.edist G.limit.base z ≤ ENNReal.ofReal (2 * (A + 1) + 1)}
  have hK : Qi K := g.aEl
    (G.limit.complete 0 G.limit.zero_mem) G.limit.base (2 * (A + 1) + 1)
  obtain ⟨j, hj⟩ := dFt G hK
  have htime : ∀ᶠ k in atTop, a ∈ Icc (-G.exhaustion.time k) 0 :=
    (G.exhaustion.bJr {a} isCompact_singleton
      (singleton_subset_iff.mpr haJ)).mono fun _ hk => hk (mem_singleton a)
  refine ⟨K, hK, ?_⟩
  filter_upwards [l22 G
    (show 0 < A + 1 by linarith) (by norm_num : (1 : ℝ) < 2),
    eventually_ge_atTop j, htime] with k yQ hjk hak
  have bn8 : K ⊆ G.exhaustion.space k :=
    hj.trans (G.exhaustion.avu hjk)
  refine ⟨hak, bn8, ?_⟩
  intro B eta old y hy
  let ecW := (S.flow (G.subsequence k)).metric (S.base (G.subsequence k)).1
  let : Bundle.RiemannianBundle
      (Qc (𝓡 3) : ((S.flow (G.subsequence k)).slice
        (S.base (G.subsequence k)).1).carrier → Type _) := ⟨ecW.toRiemannianMetric⟩
  let : Qz (Qa ℝ (Fin 3))
      (Qc (𝓡 3) : ((S.flow (G.subsequence k)).slice
        (S.base (G.subsequence k)).1).carrier → Type _) :=
    ⟨⟨ecW.inner, ecW.toContinuousRiemannianMetric.continuous,
      fun _ _ _ => rfl⟩⟩
  let : EMetricSpace ((S.flow (G.subsequence k)).slice
      (S.base (G.subsequence k)).1).carrier := EMetricSpace.ofRiemannianMetric (𝓡 3) _
  have yT : 0 < Real.sqrt (S.scale (G.subsequence k)) :=
    Real.sqrt_pos.mpr (S.aez (G.subsequence k))
  have hclosure : closure (S.aj2 (G.subsequence k) A) ⊆
      {x | ecW.edist (S.base (G.subsequence k)).2 x ≤
        ENNReal.ofReal (A / Real.sqrt (S.scale (G.subsequence k)))} := by
    apply closure_minimal
    · intro x hx
      exact (show ecW.edist (S.base (G.subsequence k)).2 x <
        ENNReal.ofReal (A / Real.sqrt (S.scale (G.subsequence k))) from hx).le
    · exact isClosed_le (continuous_const.edist continuous_id) continuous_const
  have hyW : y ∈ S.aj2 (G.subsequence k) (A + 1) :=
    (hclosure hy).trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (div_pos (show 0 < A + 1 by linarith) yT)).mpr
      ((div_lt_div_iff_of_pos_right yT).mpr (by linarith)))
  obtain ⟨fnV, kS3⟩ := yQ y hyW
  let z := (aYe G k).symm y
  have hzK : z ∈ K :=
    (show g.edist G.limit.base z < ENNReal.ofReal (2 * (A + 1)) from kS3).le.trans
      (ENNReal.ofReal_le_ofReal (by linarith))
  have exM : (0 : ℝ) ∈ Icc (-T) 0 := ⟨ha.1.trans ha.2, le_rfl⟩
  have cCB : (0 : ℝ) ∈ Icc (-G.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩
  have hzero : old.embedding.aaF 0 exM y =
      (G.embedding k).aaF 0 cCB z := by
    rw [old.aL2 exM y hyW, l3g]
    rw [(aYe G k).right_inv fnV]
  exact ⟨z, hzK, jVZ old.embedding (G.embedding k)
    ordConnected_Icc ordConnected_Icc hyW (bn8 hzK) exM cCB hzero a ha hak⟩
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
open Poincare.Geometry.Riemannian.akh
universe u
namespace PoincareMT.M32
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
  normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local instance : Ql
    (n6 →L[ℝ] n6 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qr ℝ
    (n6 →L[ℝ] n6 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable def jV2 (a b : Fin 3) :
    (n6 →L[ℝ] n6 →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (oK b)).comp
    (ContinuousLinearMap.apply ℝ (n6 →L[ℝ] ℝ)
      (oK a))
private theorem xWB (a b : Fin 3) :
    ‖jV2 a b‖ ≤ 1 := by
  have hb (i : Fin 3) : ‖oK i‖ = 1 := by
    fin_cases i <;> simp [oK, Prod.norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro B
  simpa only [jV2, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, hb, mul_one, one_mul] using
      B.le_opNorm₂ (oK a) (oK b)
set_option backward.isDefEq.respectTransparency false in
set_option maxSynthPendingDepth 12 in
private theorem xWC
    {E F H : Type*} [Ql E] [Qr ℝ E]
    [Ql F] [Qr ℝ F]
    [Ql H] [Qr ℝ H]
    {f : E → F} {B : F → F →L[ℝ] F →L[ℝ] H} {x : E}
    (hf : Qh ℝ ∞ f x) (hB : Qh ℝ ∞ B (f x)) :
    Qh ℝ ∞ (fun y => (B (f y)).bilinearComp
      (fderiv ℝ f y) (fderiv ℝ f y)) x := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have h₁ := (hB.comp x hf).clm_comp hd
  let A := (ContinuousLinearMap.flipₗᵢ ℝ E F H).toContinuousLinearEquiv.toContinuousLinearMap
  let D := (ContinuousLinearMap.flipₗᵢ ℝ E E H).toContinuousLinearEquiv.toContinuousLinearMap
  have h₂ := A.contDiff.contDiffAt.comp x h₁
  have h₃ := h₂.clm_comp hd
  exact D.contDiff.contDiffAt.comp x h₃
private theorem xWD
    {J : Set ℝ} {L : akC.{u} J} {F : uO.{u}}
    {origin scale : ℝ} {I : Set ℝ} {U : Set L.rS.carrier}
    (e : abI F L.rS origin scale I U) (hU : IsOpen U)
    (dQ : e8 → L.rS.carrier)
    (aaV : Qn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ dQ)
    {s : ℝ} (hs : s ∈ I) (q : aZ) (p : n6)
    (hp : dQ ((chartAt E₂ q).symm p.1, p.2) ∈ U) (a b : Fin 3) :
    Qh ℝ ∞ (fun y => vh
      (avJ e dQ s) (chartAt E₂ q) y a b) p := by
  let g := F.metric (origin + s / scale)
  let ψ := (e.forward s hs) ∘ dQ
  let θ := fun y : n6 => ((chartAt E₂ q).symm y.1, y.2)
  have hψ (z : e8) (hz : dQ z ∈ U) :
      ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ ψ z :=
    ((e.aa6 s hs).contMDiffAt (hU.mem_nhds hz)).comp z (aaV z)
  have hmap : ContMDiffAt 𝓘(ℝ, n6) (𝓡 3) ∞ (ψ ∘ θ) p :=
    (hψ (θ p) hp).comp p (byl q p)
  have hreg : Qh ℝ ∞ (fun y => scale * g.aiY (ψ ∘ θ) y
      (oK a) (oK b)) p :=
    contDiffAt_const.mul (((g.b4O hmap).clm_apply
      (contDiffAt_const (c := oK a))).clm_apply
        (contDiffAt_const (c := oK b)))
  apply hreg.congr_of_eventuallyEq
  have iJ := (aaV.continuous.comp
    (byl q).continuous).continuousAt.tendsto.eventually
    (hU.mem_nhds hp)
  filter_upwards [iJ] with y hy
  have heq := dRk g q ψ y
    ((hψ (θ y) hy).mdifferentiableAt (by simp)) a b
  have yI := ((e.aa6 s hs).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt
    (by simp)
  have hchain := mfderiv_comp (θ y) yI ((aaV (θ y)).mdifferentiableAt (by simp))
  have hcoef : vh (avJ e dQ s)
      (chartAt E₂ q) y a b =
      scale * vh (oP g ψ) (chartAt E₂ q) y a b := by
    simp only [vh, avJ, dif_pos hs,
      oP, abI.abL]
    rw [hchain]
    rfl
  rw [hcoef, heq]
  rfl
private theorem xWE
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) (hJI : Icc (-1 : ℝ) 0 ⊆ J)
    (dQ : e8 → G.limit.rS.carrier)
    (aaV : Qn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ dQ)
    (z₀ : e8) (R : ℝ) (m : ℕ) (rho : ℝ) (jD : 0 < rho) :
    ∃ V : Set e8, V ∈ 𝓝 z₀ ∧
      ∀ᶠ k : ℕ in atTop, ∀ z ∈ V, z.2 ∈ Icc (-R) R →
        ∀ s ∈ Icc (-1 : ℝ) 0, ∀ r ≤ m, ∀ a b : Fin 3,
          ‖iteratedFDeriv ℝ r (fun y =>
            vh (avJ (G.embedding k) dQ s)
              (chartAt E₂ z.1) y a b -
            vh (oP (G.limit.flow.metric s) dQ)
              (chartAt E₂ z.1) y a b) (0, z.2)‖ < rho := by
  classical
  let : Ql (E₃ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : Qr ℝ (E₃ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let : Ql (E₃ →L[ℝ] E₃ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : Qr ℝ (E₃ →L[ℝ] E₃ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let a : G.limit.rS.carrier := dQ z₀
  let c := extChartAt (𝓡 3) a
  obtain ⟨H, hH, haH, hHt⟩ := exists_compact_subset
    (isOpen_extChartAt_target (I := 𝓡 3) a) (mem_extChartAt_target (I := 𝓡 3) a)
  obtain ⟨D, hD, fVe⟩ := xWF dQ aaV
    a z₀.1 z₀.2 R (m + 1) (mem_extChartAt_source a)
  choose C hC hbound using fun r : Fin (m + 1) =>
    dEs
      (E := n6) (F := E₃) (G := ℝ) r hD
  let C₀ : ℝ := ∑ r : Fin (m + 1), C r
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg (fun r _ => hC r)
  let eta := rho / (C₀ + 1)
  have jh : 0 < eta := div_pos jD (by linarith)
  have cQ : C₀ * eta < rho := by
    have jg : (C₀ + 1) * eta = rho := by
      dsimp [eta]
      field_simp
    nlinarith
  have lC : ∀ᶠ z in 𝓝 z₀, dQ z ∈ c.source :=
    aaV.continuous.continuousAt.tendsto.eventually
      ((isOpen_extChartAt_source a).mem_nhds (mem_extChartAt_source a))
  have irB : ∀ᶠ z in 𝓝 z₀, c (dQ z) ∈ H :=
    ((continuousAt_extChartAt a).comp aaV.continuous.continuousAt).tendsto.eventually
      (mem_interior_iff_mem_nhds.mp haH)
  let V : Set e8 := {z | dQ z ∈ c.source ∧ c (dQ z) ∈ H ∧
    (z.2 ∈ Icc (-R) R → ∀ r ≤ m + 1,
      ‖iteratedFDeriv ℝ r (fun y : n6 =>
        c (dQ ((chartAt E₂ z.1).symm y.1, y.2))) (0, z.2)‖ ≤ D)}
  have hV : V ∈ 𝓝 z₀ := by
    filter_upwards [lC, irB, fVe] with z hz₁ hz₂ hz₃
    exact ⟨hz₁, hz₂, hz₃⟩
  have hcompact : Qi (c.symm '' H) :=
    hH.image_of_continuousOn ((continuousOn_extChartAt_symm a).mono hHt)
  obtain ⟨j₀, hj₀⟩ := dFt G hcompact
  have hdom : Icc (-1 : ℝ) 0 ×ˢ H ⊆ {z | z ∈ aXr G.limit a ∧
      c.symm z.2 ∈ G.exhaustion.space j₀} := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    exact ⟨⟨hJI hs, hHt hy⟩, hj₀ ⟨y, hy, rfl⟩⟩
  obtain ⟨k₀, _, hk₀⟩ := xWA G a j₀ m
    (Icc (-1 : ℝ) 0 ×ˢ H) (isCompact_Icc.prod hH) hdom eta jh
  refine ⟨V, hV, ?_⟩
  filter_upwards [eventually_ge_atTop k₀] with k hk z hz hzR s hs r hr i l
  rcases hz with ⟨eRd, hzH, irC⟩
  let φ : n6 → G.limit.rS.carrier := fun y =>
    dQ ((chartAt E₂ z.1).symm y.1, y.2)
  let f : n6 → E₃ := c ∘ φ
  let x : n6 := (0, z.2)
  let T : E₃ → E₃ →L[ℝ] E₃ →L[ℝ] ℝ := fun y =>
    ∑ v : Fin 3, ∑ w : Fin 3,
      (azQ (G.embedding k) a v w (s, y) -
        d5.ahT G.limit.carrier a
          (fun t x v w => (G.limit.flow.metric t).inner x v w) v w (s, y)) •
        (innerSL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ v)).smulRight
          (innerSL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ w))
  have hφx : φ x = dQ z := by simp only [φ, x, a9O]
  have hfx : f x = c (dQ z) := congrArg c hφx
  have hzK : (s, c (dQ z)) ∈ Icc (-1 : ℝ) 0 ×ˢ H := ⟨hs, hzH⟩
  have hsource := (hk₀ k hk).1 hzK
  have hφ : ContMDiffAt 𝓘(ℝ, n6) (𝓡 3) ∞ φ x :=
    (aaV _).comp x (byl z.1 x)
  have flN : φ x ∈ c.source := by rw [hφx]; exact eRd
  have hf : Qh ℝ ∞ f x := contMDiffAt_iff_contDiffAt.mp
    (((contMDiffOn_extChartAt (I := 𝓡 3) (x := a) (n := ∞)).contMDiffAt
      (by simpa only [extChartAt_source] using
        (isOpen_extChartAt_source a).mem_nhds flN)).comp x hφ)
  have hT : Qh ℝ ∞ T (f x) := by
    rw [hfx]
    exact ((hk₀ k hk).2 _ hzK).1
  have cnu (j : ℕ) (hj : j ≤ r) : ‖iteratedFDeriv ℝ j T (f x)‖ ≤ eta := by
    rw [hfx]
    exact (((hk₀ k hk).2 _ hzK).2 j (hj.trans hr)).le
  let r' : Fin (m + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
  have bEK := hbound r' f T x hf hT
    (fun j hj => irC hzR j (hj.trans (Nat.add_le_add_right hr 1))) eta jh.le cnu
  let P := fun y => (T (f y)).bilinearComp (fderiv ℝ f y) (fderiv ℝ f y)
  have hP : Qh ℝ ∞ P x := xWC hf hT
  have heq : (fun y => vh
      (avJ (G.embedding k) dQ s) (chartAt E₂ z.1) y i l -
      vh (oP (G.limit.flow.metric s) dQ)
        (chartAt E₂ z.1) y i l) =ᶠ[𝓝 x] (jV2 i l) ∘ P := by
    have iJ := hφ.continuousAt.tendsto.eventually
      ((isOpen_extChartAt_source a).mem_nhds flN)
    filter_upwards [iJ] with y hy
    exact xWG (G.embedding k) dQ z.1 a hsource.1 y
      ((aaV _).mdifferentiableAt (by simp)) hy i l
  rw [(heq.iteratedFDeriv ℝ r).self_of_nhds]
  have hpost := (jV2 i l).norm_iteratedFDeriv_comp_left
    hP (by exact_mod_cast le_top : (r : ℕ∞ω) ≤ ∞)
  calc
    _ ≤ ‖iteratedFDeriv ℝ r P x‖ := hpost.trans
      ((mul_le_mul_of_nonneg_right (xWB i l)
        (norm_nonneg _)).trans_eq (one_mul _))
    _ ≤ C r' * eta := bEK
    _ ≤ C₀ * eta := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ r')) jh.le
    _ < rho := cQ
theorem xWH
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) (hJI : Icc (-1 : ℝ) 0 ⊆ J)
    (dQ : e8 → G.limit.rS.carrier)
    (aaV : Qn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ dQ)
    (R : ℝ) (m : ℕ) (rho : ℝ) (jD : 0 < rho) :
    ∀ᶠ k : ℕ in atTop,
      Icc (-1 : ℝ) 0 ⊆ Icc (-G.exhaustion.time k) 0 ∧
      dQ '' (univ ×ˢ Icc (-R) R) ⊆ G.exhaustion.space k ∧
      (∀ s ∈ Icc (-1 : ℝ) 0, ∀ q : aZ, ∀ p : n6,
        p.2 ∈ Icc (-R) R → ∀ a b : Fin 3,
          Qh ℝ ∞ (fun y => vh
            (avJ (G.embedding k) dQ s) (chartAt E₂ q) y a b) p) ∧
      ∀ z : e8, z.2 ∈ Icc (-R) R →
        ∀ s ∈ Icc (-1 : ℝ) 0, ∀ r ≤ m, ∀ a b : Fin 3,
          ‖iteratedFDeriv ℝ r (fun y : n6 =>
            vh (avJ (G.embedding k) dQ s)
              (chartAt E₂ z.1) y a b -
            vh (oP (G.limit.flow.metric s) dQ)
              (chartAt E₂ z.1) y a b) (0, z.2)‖ < rho := by
  classical
  let K : Set e8 := univ ×ˢ Icc (-R) R
  have hK : Qi K := isCompact_univ.prod isCompact_Icc
  obtain ⟨j₀, hj₀⟩ := dFt G (hK.image aaV.continuous)
  choose V hV hbound using fun z : e8 =>
    xWE G hJI dQ aaV z R m rho jD
  obtain ⟨cover, _, hcover⟩ := hK.elim_nhds_subcover V (fun z _ => hV z)
  filter_upwards [G.exhaustion.bJr (Icc (-1 : ℝ) 0) isCompact_Icc hJI,
    eventually_ge_atTop j₀, cover.eventually_all.mpr (fun z _ => hbound z)] with k htime hk lTz
  have oD : dQ '' K ⊆ G.exhaustion.space k :=
    fun y hy => G.exhaustion.avu hk (hj₀ hy)
  refine ⟨htime, oD, ?_, ?_⟩
  · intro s hs q p hp a b
    exact xWD (G.embedding k) (G.exhaustion.ak0 k)
      dQ aaV (htime hs) q p (oD ⟨_, ⟨mem_univ _, hp⟩, rfl⟩) a b
  · intro z hz
    have hzK : z ∈ K := ⟨mem_univ _, hz⟩
    obtain ⟨q, hq, hzq⟩ : ∃ q ∈ cover, z ∈ V q := by
      simpa only [mem_iUnion, exists_prop] using hcover hzK
    exact lTz q hq z hzq hz
end PoincareMT.M32
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
theorem jVH
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) {r C : ℝ} (_hr : 0 < r) (hC : 1 < C) :
    ∀ᶠ k in atTop,
      (G.limit.flow.metric 0).ball G.limit.base r ⊆
        (aYe G k).source ∧
      aYe G k '' (G.limit.flow.metric 0).ball G.limit.base r ⊆
        S.aj2 (G.subsequence k) (C * r) := by
  let g := G.limit.flow.metric 0
  let : Qj G.limit.carrier.carrier := G.limit.connectedSpace
  let : Qx G.limit.carrier.carrier := g.toMetricSpace
  let : Qv G.limit.carrier.carrier :=
    g.a0j (G.limit.complete 0 G.limit.zero_mem)
  let K := Metric.closedBall G.limit.base (r + 1)
  have hcompact : Qi K := isCompact_closedBall _ _
  have hball : g.ball G.limit.base r ⊆ K := by
    rw [← g.toMetricSpace_ball]
    exact Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith))
  obtain ⟨j, hj⟩ := dFt G hcompact
  filter_upwards [pPt G hcompact hC,
    eventually_ge_atTop j] with k hk hjk
  let e := aYe G k
  have hsource : K ⊆ e.source := by
    intro x hx
    change x ∈ (aYe G k).source
    rw [eVB]
    exact G.exhaustion.avu hjk (hj hx)
  have hsmooth : ∀ x ∈ e.source, ContMDiffAt (𝓡 3) (𝓡 3) 1 e x := by
    intro x hx
    have h := l3e G k
    rw [← eVB] at h
    exact ((h x hx).contMDiffAt (e.open_source.mem_nhds hx)).of_le (by simp)
  refine ⟨hball.trans hsource, ?_⟩
  have himage := g.evj
    (exF G k) e G.limit.base (zero_lt_one.trans hC)
    (hball.trans hsource) hsmooth (fun x hx v => (hk x (hball hx) v).1)
  rintro y ⟨x, hx, rfl⟩
  have hm : e x ∈ (exF G k).ball (e G.limit.base) (C * r) :=
    himage (mem_image_of_mem e hx)
  have hbase : e G.limit.base = (S.base (G.subsequence k)).2 :=
    l3f G k
  rw [hbase, pPN] at hm
  exact hm
end PoincareMT.M32
end
section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v w
namespace PoincareMT.M32
open aaI aaI.Bootstrap
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
theorem pPv
    {n r : ℕ} {I : Type*} {l : Filter I} {K : Set (E n)}
    {B : I → E n → aaT n} {C : E n → aaT n}
    (hB : ∀ᶠ i in l, ∀ x ∈ K, Qh ℝ ∞ (B i) x)
    (hC : ∀ x ∈ K, Qh ℝ ∞ C x)
    (hentry : ∀ a b : Fin n, Qp
      (fun i x => iteratedFDeriv ℝ r (fun y => B i y
        (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) x)
      (fun x => iteratedFDeriv ℝ r (fun y => C y
        (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) x) l K) :
    Qp (fun i => iteratedFDeriv ℝ r (B i)) (iteratedFDeriv ℝ r C) l K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro epsilon hepsilon
  let delta := epsilon / ((n : ℝ) * n + 1)
  have hdelta : 0 < delta := div_pos hepsilon (by positivity)
  have hall : ∀ᶠ i in l, ∀ a b : Fin n, ∀ x ∈ K,
      dist (iteratedFDeriv ℝ r (fun y => C y
        (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) x)
        (iteratedFDeriv ℝ r (fun y => B i y
          (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) x)
          < delta :=
    eventually_all.mpr fun a => eventually_all.mpr fun b =>
      Metric.tendstoUniformlyOn_iff.mp (hentry a b) delta hdelta
  filter_upwards [hB, hall] with i hi dbG x hx
  have hr : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  rw [dist_eq_norm, ← iteratedFDeriv_sub_apply ((hC x hx).of_le hr) ((hi x hx).of_le hr)]
  apply lt_of_le_of_lt (es5
    (EuclideanSpace.basisFun (Fin n) ℝ) ((hC x hx).sub (hi x hx)) r (C := delta) ?_) ?_
  · intro a b
    have hCa : Qh ℝ ∞ (fun y => C y
        (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b)) x :=
      ((hC x hx).clm_apply contDiffAt_const).clm_apply contDiffAt_const
    have hBa : Qh ℝ ∞ (fun y => B i y
        (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b)) x :=
      ((hi x hx).clm_apply contDiffAt_const).clm_apply contDiffAt_const
    change ‖iteratedFDeriv ℝ r ((fun y => C y
      (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) -
        (fun y => B i y (EuclideanSpace.basisFun (Fin n) ℝ a)
          (EuclideanSpace.basisFun (Fin n) ℝ b))) x‖ ≤ delta
    rw [iteratedFDeriv_sub_apply (hCa.of_le hr) (hBa.of_le hr)]
    simpa only [dist_eq_norm] using (dbG a b x hx).le
  · have hden : ((n : ℝ) * n + 1) * delta = epsilon := by
      dsimp only [delta]
      exact mul_div_cancel₀ epsilon (ne_of_gt (by positivity : 0 < (n : ℝ) * n + 1))
    nlinarith
theorem pPw
    {n : ℕ} {I : Type*} {l : Filter I} {K : Set (E n)}
    {B : I → E n → aaT n} {C : E n → aaT n}
    (qO : ∀ r : ℕ, r ≤ 2 → Qp
      (fun i => iteratedFDeriv ℝ r (B i)) (iteratedFDeriv ℝ r C) l K) :
    Qp (fun i => aax (B i)) (aax C) l K := by
  have hfinite : Qp
      (fun i x => ah6 2 (fun p : ℝ × E n => B i p.2) (0, x))
      (fun x => ah6 2 (fun p : ℝ × E n => C p.2) (0, x)) l K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro epsilon hepsilon
    have hall := eventually_all.mpr fun r : Fin 3 =>
      Metric.tendstoUniformlyOn_iff.mp (qO r (by omega)) epsilon hepsilon
    filter_upwards [hall] with i hi x hx
    exact (dist_pi_lt_iff hepsilon).mpr fun r => hi r x hx
  have h := (aEy n).uniformContinuous.comp_tendstoUniformlyOn hfinite
  simpa only [Function.comp_def, aRi] using h
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem xSI
    {n : ℕ} {I : Type w} {l : Filter I}
    {M : I → Type u} {X : Type v}
    [∀ i, Qb (M i)] [Qb X]
    [∀ i, Qd (E n) (M i)] [Qd (E n) X]
    [∀ i, Qe (𝓡 n) ∞ (M i)] [Qe (𝓡 n) ∞ X]
    (gk : ∀ i, RiemannianMetric n (M i)) (Dk : ∀ i, aO (gk i))
    (phi : ∀ i, E n → M i) (g : RiemannianMetric n X) (D : aO g)
    (psi : E n → X) {K U : Set (E n)} (hK : Qi K)
    (hU : IsOpen U) (hKU : K ⊆ U) (aad : Qg (𝓡 n) (𝓡 n) ∞ psi U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) psi y).IsInvertible)
    (jw : ∀ᶠ i in l, ∃ V : Set (E n), IsOpen V ∧ K ⊆ V ∧
      Qg (𝓡 n) (𝓡 n) ∞ (phi i) V ∧
      ∀ y ∈ V, (mfderiv (𝓡 n) (𝓡 n) (phi i) y).IsInvertible)
    (qO : ∀ r : ℕ, r ≤ 2 → ∀ a b : Fin n, Qp
      (fun i x => iteratedFDeriv ℝ r (fun y => (gk i).c7 (phi i) y
        (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) x)
      (fun x => iteratedFDeriv ℝ r (fun y => g.c7 psi y
        (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) x) l K)
    (u v : E n) :
    Qp
      (fun i x => (Dk i).e4 (phi i x)
        (mfderiv (𝓡 n) (𝓡 n) (phi i) x u) (mfderiv (𝓡 n) (𝓡 n) (phi i) x v))
      (fun x => D.e4 (psi x)
        (mfderiv (𝓡 n) (𝓡 n) psi x u) (mfderiv (𝓡 n) (𝓡 n) psi x v)) l K := by
  let B := fun i => (gk i).c7 (phi i)
  let C := g.c7 psi
  have hB : ∀ᶠ i in l, ∀ x ∈ K, Qh ℝ ∞ (B i) x := by
    filter_upwards [jw] with i hi x hx
    obtain ⟨V, hV, hKV, hs, _⟩ := hi
    exact (gk i).aii (hs.contMDiffAt (hV.mem_nhds (hKV hx)))
  have hC (x : E n) (hx : x ∈ K) : Qh ℝ ∞ C x :=
    g.aii (aad.contMDiffAt (hU.mem_nhds (hKU hx)))
  have htwo : Qp (fun i => aax (B i)) (aax C) l K :=
    pPw fun r hr =>
      pPv hB hC (qO r hr)
  have hcont : Qm (aax C) K := by
    intro x hx
    have fO := (hC x hx).fderiv_right (m := ∞) (by simp)
    have kJ := fO.fderiv_right (m := ∞) (by simp)
    exact ((hC x hx).continuousAt.prodMk
      (fO.continuousAt.prodMk kJ.continuousAt)).continuousWithinAt
  have asQ : Qp
      (fun i x => byo (aax (B i) x) u v)
      (fun x => byo (aax C x) u v) l K := by
    apply pPx
      (g := fun J => byo J u v) (hK.image_of_continuousOn hcont) ?_ htwo
    rintro J ⟨x, hx, rfl⟩
    exact (etz
      (g.aVi (hinv x (hKU hx)).injective) u v).continuousAt
  have hlim := asQ.congr_right (g := fun x => D.e4 (psi x)
      (mfderiv (𝓡 n) (𝓡 n) psi x u) (mfderiv (𝓡 n) (𝓡 n) psi x v))
    (fun x hx => fhV D hU aad hinv (hKU hx) u v)
  apply hlim.congr
  filter_upwards [jw] with i hi x hx
  obtain ⟨V, hV, hKV, hs, hi⟩ := hi
  exact fhV (Dk i) hV hs hi (hKV hx) u v
end PoincareMT.M32
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.nJ
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qk M] [T3Space M] [SecondCountableTopology M]
  {g : RiemannianMetric 3 M}
theorem x4U (N : nJ g)
    {C K R s : ℝ} (hC : N.aan ≤ C) (hK : 0 ≤ K)
    (kq : ∀ z ∈ N.carrier, N.connection.iQ z ≤ K)
    {y : M} (hy : y ∈ N.core) (hrR : N.ajj y < R)
    (hcompact : Qi (closure (g.ball y R))) (hsubset : g.ball y R ⊆ N.carrier)
    (hs : 0 < s) (hsr : s ≤ N.ajj y) :
    ENNReal.ofReal (RiemannianMetric.akE 3 K s /
      RiemannianMetric.akE 3 K (N.ajj y)) *
      ENNReal.ofReal (C⁻¹ * N.ajj y ^ 3) ≤ m7 g (g.ball y s) := by
  have hr := N.aOC y hy
  have hCpos := N.axN.trans_le hC
  obtain ⟨b, hb, z9⟩ := N.bkV
  have hCb : C⁻¹ ≤ b :=
    ((inv_le_inv₀ hCpos N.axN).mpr hC).trans hb.le
  have hvol : ENNReal.ofReal (C⁻¹ * N.ajj y ^ 3) ≤
      g.e6 (g.ball y (N.ajj y)) := by
    rw [← Generalized.asS.auP]
    exact (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCb (pow_pos hr 3).le)).trans (z9 y hy)
  have m5 : ∀ z ∈ g.ball y R, ∀ v : Qc (𝓡 3) z,
      -(((3 : ℝ) - 1) * K) * g.inner z v v ≤ N.connection.e4 z v v :=
    fun z hz v => N.connection.hJ5
      z (kq z (hsubset hz)) v
  have acM := g.gqh y (by norm_num)
    (hr.trans hrR) hK hcompact N.connection m5 hs hsr hrR
  rw [Generalized.asS.auP,
    ENNReal.ofReal_div_of_pos (RiemannianMetric.bl1 (by norm_num) hK hr)]
  exact (mul_le_mul_right hvol _).trans acM
end PoincareMT.nJ
end
section
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 8
open Set Filter Manifold
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qf M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x1i
    (H : zX F T M) (g9 : kD.{u})
    {q : M} (hq : q ∈ H.reference.anV) :
    ∃ s r : ℝ, H.reference.kQ < s ∧ s < T ∧ 0 < r ∧
      let c := extChartAt (𝓡 3) q
      Metric.closedBall (c q) r ⊆ c.target ∧
      c.symm '' Metric.closedBall (c q) r ⊆ H.reference.anV ∧
      ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico s T,
        ∀ z ∈ Metric.closedBall (c q) r,
          ‖iteratedFDeriv ℝ m ((H.reference.flow.metric t).c7 c.symm) z‖ ≤ B := by
  obtain ⟨s, r, a, b, hs, hsT, hr, ha, hb, htarget, hreg, hell, kq⟩ :=
    H.pSB g9 hq
  let c := extChartAt (𝓡 3) q
  have hdom : (fun z : ℝ => z + s) '' Ioo (H.reference.kQ - s) (T - s) ⊆
      Ico H.reference.kQ T := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hzero : (0 : ℝ) ∈ Ioo (H.reference.kQ - s) (T - s) :=
    ⟨by linarith, by linarith⟩
  have hmid : (T - s) / 2 ∈ Ioo (H.reference.kQ - s) (T - s) :=
    ⟨by linarith, by linarith⟩
  let G := H.reference.flow.translate s hdom ordConnected_Ioo
    ⟨0, hzero, (T - s) / 2, hmid, by linarith⟩
  have htime : Ico (0 : ℝ) (T - s) ⊆ Ioo (H.reference.kQ - s) (T - s) := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have hshift {t : ℝ} (ht : t ∈ Ico 0 (T - s)) : t + s ∈ Ico s T :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hbounds := aho.pSC G isOpen_Ioo
    (sub_pos.mpr hsT) htime (isOpen_extChartAt_target q)
    (contMDiffOn_extChartAt_symm q)
    (fun _ hz => Poincare.Manifold.VectorField.b4g hz)
    (isCompact_closedBall (c q) r) htarget ha hb
    (fun t ht z hz v => hell (t + s) (hshift ht) z hz v)
    (fun k => by
      obtain ⟨K, _, hK⟩ := kq k
      exact ⟨K, fun t ht z hz => hK (t + s) (hshift ht) z hz⟩)
  refine ⟨s, r, hs, hsT, hr, htarget, hreg, ?_⟩
  intro m
  obtain ⟨B, hB, hbound⟩ := hbounds m
  refine ⟨B, hB, ?_⟩
  intro t ht z hz
  have h := hbound (t - s) ⟨by linarith [ht.1], by linarith [ht.2]⟩ z hz
  change ‖iteratedFDeriv ℝ m
    ((H.reference.flow.metric (t - s + s)).c7 c.symm) z‖ ≤ B at h
  simpa only [sub_add_cancel] using h
end PoincareMT.zX
end
section
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aho
open aaI aaI.Bootstrap
theorem x1d
    {n : ℕ} {ι : Type*} {l : Filter ι}
    {B : ι → Qa ℝ (Fin n) → aaT n}
    {BT : Qa ℝ (Fin n) → aaT n}
    (x : Qa ℝ (Fin n))
    (qO : ∀ r : ℕ, r ≤ 2 →
      Tendsto (fun i => iteratedFDeriv ℝ r (B i) x) l
        (𝓝 (iteratedFDeriv ℝ r BT x))) :
    Tendsto (fun i => aax (B i) x) l (𝓝 (aax BT x)) := by
  have hpi : Tendsto
      (fun i => ah6 2 (fun p : ℝ × Qa ℝ (Fin n) => B i p.2) (0, x)) l
      (𝓝 (ah6 2 (fun p : ℝ × Qa ℝ (Fin n) => BT p.2) (0, x))) :=
    tendsto_pi_nhds.mpr (fun r => qO r (by omega))
  have h := ((aEy n).continuous.tendsto _).comp hpi
  simpa only [Function.comp_def, aRi] using h
theorem x1e
    {n : ℕ} {M X ι : Type*} {l : Filter ι}
    [Qb M] [Qb X]
    [Qd (Qa ℝ (Fin n)) M]
    [Qd (Qa ℝ (Fin n)) X]
    [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ X]
    (aa1 : ι → RiemannianMetric n M) (aiq : ∀ i, aO (aa1 i))
    (g : RiemannianMetric n X) (D : aO g)
    (qM : M) (qX : X) (p u v : Qa ℝ (Fin n))
    (hpM : p ∈ (extChartAt (𝓡 n) qM).target)
    (hpX : p ∈ (extChartAt (𝓡 n) qX).target)
    (qO : ∀ r : ℕ, r ≤ 2 →
      Tendsto (fun i => iteratedFDeriv ℝ r
        ((aa1 i).c7 (extChartAt (𝓡 n) qM).symm) p) l
        (𝓝 (iteratedFDeriv ℝ r
          (g.c7 (extChartAt (𝓡 n) qX).symm) p))) :
    Tendsto (fun i => (aiq i).e4 ((extChartAt (𝓡 n) qM).symm p)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) qM).symm p u)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) qM).symm p v)) l
      (𝓝 (D.e4 ((extChartAt (𝓡 n) qX).symm p)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) qX).symm p u)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) qX).symm p v))) := by
  have hiM (z) (hz : z ∈ (extChartAt (𝓡 n) qM).target) :=
    Poincare.Manifold.VectorField.b4g (I := 𝓡 n) hz
  have hiX (z) (hz : z ∈ (extChartAt (𝓡 n) qX).target) :=
    Poincare.Manifold.VectorField.b4g (I := 𝓡 n) hz
  have hJ : (aax (g.c7 (extChartAt (𝓡 n) qX).symm) p).1.IsInvertible :=
    g.aVi (hiX p hpX).injective
  have h := (etz hJ u v).continuousAt.tendsto.comp
    (x1d p qO)
  rw [fhV D (isOpen_extChartAt_target qX)
    (contMDiffOn_extChartAt_symm qX) hiX hpX] at h
  exact h.congr (fun i => fhV (aiq i)
    (isOpen_extChartAt_target qM) (contMDiffOn_extChartAt_symm qM) hiM hpM u v)
end PoincareMT.aho
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.brj
variable {g0 : k5} (A : brj g0)
noncomputable def is5 (k : ℕ) : bY 3 (gGb g0 k) (Ioo 0 A.time) := by
  have hne : (Ioo 0 A.time).Nontrivial := by
    refine ⟨A.time / 3, ⟨?_, ?_⟩, 2 * A.time / 3, ⟨?_, ?_⟩, ?_⟩ <;>
      linarith [A.af7]
  exact Poincare.Geometry.bY.ad8.asr (A.flow k)
    Ioo_subset_Icc_self ordConnected_Ioo hne
theorem lQE (k m : ℕ) {x : cZ}
    (hx : x ∈ bGe g0 k) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ s ∈ Ioo 0 A.time,
      ‖deriv (fun u => iteratedFDeriv ℝ m (A.coefficients k u) x) s‖ ≤
        C * (1 + ‖iteratedFDeriv ℝ m (A.coefficients k s) x‖))
    {t : ℝ} (ht : t ∈ Icc 0 A.time) :
    ‖iteratedFDeriv ℝ m (A.coefficients k t) x‖ ≤
      max ‖iteratedFDeriv ℝ m (A.coefficients k 0) x‖ 1 * Real.exp (2 * C * t) := by
  apply jPp
    (f := fun u : ℝ => iteratedFDeriv ℝ m (A.coefficients k u) x)
    (T := A.time) (C := C)
  · exact A.is9 k m (x := x) hx
  · intro s hs
    exact A.itd k m (x := x) hx (t := s) hs
  · exact hC
  · exact hb
  · exact ht
set_option backward.isDefEq.respectTransparency false in
theorem is8 (P : kD.{0})
    {K : Set cZ} (hK : Qi K) (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j ≤ m, ∀ k t, t ∈ Icc 0 A.time →
      ∀ x ∈ K, x ∈ bGe g0 k →
        ‖iteratedFDeriv ℝ j (A.coefficients k t) x‖ ≤ B := by
  obtain ⟨a, b, ha, hb, hcoeff⟩ := A.is7 P hK
  induction m with
  | zero =>
      refine ⟨max b 1, le_max_right _ _, ?_⟩
      intro j hj k t ht x hx hsource
      have cQ3 : j = 0 := by omega
      subst j
      rw [norm_iteratedFDeriv_zero]
      exact (A.lQB k t x hb
        (fun v => (hcoeff k t ht x hx hsource v).2)).trans (le_max_left _ _)
  | succ q ih =>
      obtain ⟨B, hB, jG⟩ := ih
      obtain ⟨C, hC, aoC⟩ := aaI.c0V
        3 q A.apC (fun d => (A.bound_pos d).le) ha hb B hB
      have oC : ∃ Z : ℝ, ∀ x ∈ K,
          ‖iteratedFDeriv ℝ (q + 1) g0.metric.jd x‖ ≤ Z :=
        hK.exists_bound_of_continuousOn
          (f := iteratedFDeriv ℝ (q + 1) g0.metric.jd)
          (fun x _ => ((g0.metric.afL x).continuousAt_iteratedFDeriv
            (by exact_mod_cast le_top)).continuousWithinAt)
      obtain ⟨Z, hZ⟩ := oC
      let E := max Z 1 * Real.exp (2 * C * A.time)
      refine ⟨max B E, hB.trans (le_max_left _ _), ?_⟩
      intro j hj k t ht x hx hsource
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · have hbound (s : ℝ) (hs : s ∈ Ioo 0 A.time) :
            ‖deriv (fun u => iteratedFDeriv ℝ (q + 1) (A.coefficients k u) x) s‖ ≤
              C * (1 + ‖iteratedFDeriv ℝ (q + 1) (A.coefficients k s) x‖) := by
          exact aoC (A.is5 k) isOpen_Ioo (dUg g0 k)
            (is6 g0 k)
            (fun _ hy => jQv g0 k hy) hs hsource
            (fun v => (hcoeff k s (Ioo_subset_Icc_self hs) x hx hsource v).1)
            (fun v => (hcoeff k s (Ioo_subset_Icc_self hs) x hx hsource v).2)
            (fun d _ => A.fV0 d k s (Ioo_subset_Icc_self hs) _)
            (fun d hd hdq =>
              (jG d hdq k s (Ioo_subset_Icc_self hs) x hx hsource).trans
                (le_self_pow₀ hB (by omega)))
        have hgr := A.lQE k (q + 1) hsource hC hbound ht
        rw [A.fV1 k (q + 1) hsource] at hgr
        apply hgr.trans ((le_trans ?_ (le_max_right B E)))
        apply mul_le_mul (max_le_max (hZ x hx) le_rfl)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
          (Real.exp_pos _).le (by positivity)
      · exact (jG j (by omega) k t ht x hx hsource).trans (le_max_left _ _)
end PoincareMT.nD.brj
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
set_option backward.isDefEq.respectTransparency false in
theorem jQr (P : kD.{0})
    {g0 : k5} (E0 : aHV g0)
    (F : ao0 g0) {S B : ℝ} (hS : 0 < S)
    (hSF : S ≤ F.lifetime) (hB : 0 < B)
    (kL : ∀ t ∈ Ico 0 S, ∀ x : cZ,
      (F.flow.connection t).iQ x ≤ B)
    {K : Set cZ} (hK : Qi K) (m : ℕ) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ j ≤ m, ∀ {U : Set cZ}, IsOpen U →
      ∀ {e : cZ → cZ}, Qg (𝓡 3) (𝓡 3) ∞ e U →
      (∀ x ∈ U, (mfderiv (𝓡 3) (𝓡 3) e x).IsInvertible) →
      (∀ x ∈ U, ∀ u v : Qc (𝓡 3) x, g0.metric.inner x u v =
        g0.metric.inner (e x) (mfderiv (𝓡 3) (𝓡 3) e x u)
          (mfderiv (𝓡 3) (𝓡 3) e x v)) →
      ∀ t ∈ Ico 0 S, ∀ x ∈ K, x ∈ U →
        ‖iteratedFDeriv ℝ j ((F.flow.metric t).c7 e) x‖ ≤ G := by
  classical
  obtain ⟨a, b, ha, hb, hell⟩ := fVW P F hSF hB.le kL hK
  choose C hC ikT using fun k => pwI P E0 F
    hS hSF hB kL k
  induction m with
  | zero =>
      refine ⟨max b 1, le_max_right _ _, ?_⟩
      intro j hj U _hU e _he _hinv d7 t ht x hx hxU
      have cQ3 : j = 0 := by omega
      subst j
      rw [norm_iteratedFDeriv_zero]
      apply le_trans ?_ (le_max_left b 1)
      apply atf.cyO _ hb
      · intro u v
        exact (F.flow.metric t).symm _ _ _
      · intro v
        have hn : 0 ≤ (F.flow.metric t).c7 e x v v := by
          let w := mfderiv (𝓡 3) (𝓡 3) e x v
          change 0 ≤ (F.flow.metric t).inner (e x) w w
          by_cases hw : w = 0
          · simp [hw]
          · exact ((F.flow.metric t).pos _ _ hw).le
        rw [abs_of_nonneg hn]
        exact (hell t ht x hx e (d7 x hxU) v).2
  | succ q ih =>
      obtain ⟨A, hA, aeH⟩ := ih
      obtain ⟨D, hD, aoC⟩ := aaI.c0V
        3 q C (fun k => (hC k).le) ha hb A hA
      obtain ⟨Z, hZ⟩ := hK.exists_bound_of_continuousOn
        (f := iteratedFDeriv ℝ (q + 1) g0.metric.jd)
        (fun x _ => ((g0.metric.afL x).continuousAt_iteratedFDeriv
          (by exact_mod_cast le_top)).continuousWithinAt)
      let G := max Z 1 * Real.exp (2 * D * S)
      refine ⟨max A G, hA.trans (le_max_left _ _), ?_⟩
      intro j hj U hU e he hinv d7 t ht x hx hxU
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · let c := fun t => (F.flow.metric t).c7 e
        have hcoeff := F.flow.smooth.eTW hU he
        have aox : ContDiffOn ℝ ∞
            (fun p : ℝ × cZ => iteratedFDeriv ℝ (q + 1) (c p.1) p.2)
            (Ico 0 F.lifetime ×ˢ U) :=
          hcoeff.c2C hU (q + 1)
        have hsub : Ioo 0 S ⊆ Ico 0 F.lifetime :=
          fun _ hs => ⟨hs.1.le, hs.2.trans_le hSF⟩
        have hne : (Ioo 0 S).Nontrivial := by
          refine ⟨S / 3, ⟨?_, ?_⟩, 2 * S / 3, ⟨?_, ?_⟩, ?_⟩ <;> linarith
        let H := Poincare.Geometry.bY.ad8.asr F.flow hsub ordConnected_Ioo hne
        have hbound (s : ℝ) (hs : s ∈ Ioo 0 S) :
            ‖deriv (fun u => iteratedFDeriv ℝ (q + 1) (c u) x) s‖ ≤
              D * (1 + ‖iteratedFDeriv ℝ (q + 1) (c s) x‖) := by
          exact aoC H isOpen_Ioo hU he hinv hs hxU
            (fun v => (hell s ⟨hs.1.le, hs.2⟩ x hx e (d7 x hxU) v).1)
            (fun v => (hell s ⟨hs.1.le, hs.2⟩ x hx e (d7 x hxU) v).2)
            (fun k _ => ikT k s ⟨hs.1.le, hs.2⟩ (e x))
            (fun k hk hkq => (aeH k hkq hU he hinv d7 s ⟨hs.1.le, hs.2⟩ x hx hxU).trans
              (le_self_pow₀ hA (by omega)))
        let T := (t + S) / 2
        have htT : t ≤ T := by dsimp [T]; linarith [ht.2]
        have hTS : T < S := by dsimp [T]; linarith [ht.2]
        have hc : Qm (fun u => iteratedFDeriv ℝ (q + 1) (c u) x) (Icc 0 T) := by
          apply aox.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          exact fun _ hu => ⟨⟨hu.1, (hu.2.trans_lt hTS).trans_le hSF⟩, hxU⟩
        have hd (s : ℝ) (hs : s ∈ Ioo 0 T) :
            DifferentiableAt ℝ (fun u => iteratedFDeriv ℝ (q + 1) (c u) x) s := by
          have hreg := aox.mono (prod_mono hsub (Subset.refl U))
          have hat := hreg.contDiffAt (x := (s, x))
            ((isOpen_Ioo.prod hU).mem_nhds ⟨⟨hs.1, hs.2.trans hTS⟩, hxU⟩)
          exact (hat.comp s (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
        have hgr := jPp hc hd hD
          (fun s hs => hbound s ⟨hs.1, hs.2.trans hTS⟩) ⟨ht.1, htT⟩
        have hzero : c 0 =ᶠ[𝓝 x] g0.metric.jd := by
          filter_upwards [hU.mem_nhds hxU] with y hy
          dsimp only [c]
          rw [F.aPW]
          ext u v
          exact (d7 y hy u v).symm
        rw [(hzero.iteratedFDeriv (𝕜 := ℝ) (q + 1)).eq_of_nhds] at hgr
        apply hgr.trans (le_trans ?_ (le_max_right A G))
        exact mul_le_mul (max_le_max (hZ x hx) le_rfl)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le (by positivity)))
          (Real.exp_pos _).le (by positivity)
      · exact (aeH j (by omega) hU he hinv d7 t ht x hx hxU).trans (le_max_left _ _)
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.brk
open aaI aaI.Bootstrap
variable {aEB : RiemannianMetric 3 cZ} {aCD : ℕ → Type}
  [∀ k, Qb (aCD k)] [∀ k, Qd cZ (aCD k)]
  [∀ k, Qe (𝓡 3) ∞ (aCD k)] (A : brk aEB aCD)
theorem ebO (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × cZ => A.coefficients k p.1 p.2)
      (Ioo 0 A.time ×ˢ A.source k) :=
  (A.is4 k).mono (prod_mono Ioo_subset_Icc_self (Subset.refl _))
theorem dp4 (k : ℕ) (t : ℝ) {x : cZ}
    (hx : x ∈ A.source k) :
    ah6 2 (fun p : ℝ × cZ => A.coefficients k p.1 p.2) (t, x) ∈
      boI 3 := by
  change ((aEy 3 (ah6 2
    (fun p : ℝ × cZ => A.coefficients k p.1 p.2) (t, x))).1).IsInvertible
  rw [aRi]
  exact ((A.flow k).metric t).aVi
    (A.is3 k _ hx).injective
theorem ebM (k : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 A.time)
    {x : cZ} (hx : x ∈ A.source k) :
    deriv (fun s => A.coefficients k s x) t =
      a0J 3
        (ah6 2 (fun p : ℝ × cZ => A.coefficients k p.1 p.2) (t, x)) := by
  rw [a0J, Function.comp_apply, aRi]
  exact dRe (A.is5 k)
    isOpen_Ioo (A.dEA k) (A.a4n k)
    (fun _ hy => A.is3 k _ hy) ht hx
set_option synthInstance.maxHeartbeats 400000 in
theorem fVY (P : kD.{0})
    {K : Set cZ} (hK : Qi K) (m : ℕ) :
    ∃ L : Set (Jet cZ (aaT 3) (2 + m)),
      Qi L ∧ L ⊆ (aR2 2 m) ⁻¹' boI 3 ∧
      ∀ k t, t ∈ Icc 0 A.time → ∀ x ∈ K, x ∈ A.source k →
        ah6 (2 + m)
          (fun p : ℝ × cZ => A.coefficients k p.1 p.2) (t, x) ∈ L := by
  obtain ⟨a, _b, ha, _hb, hcoeff⟩ := A.is7 P hK
  obtain ⟨B, hB, hbound⟩ := A.is8 P hK (2 + m)
  obtain ⟨L, hL, hLU, agg⟩ := da7 3 m ha B
  refine ⟨L, hL, hLU, ?_⟩
  intro k t ht x hx hsource
  apply agg
  · apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hB)).mpr
    intro j
    exact hbound j (by omega) k t ht x hx hsource
  · exact fun v => (hcoeff k t ht x hx hsource v).1
set_option synthInstance.maxHeartbeats 400000 in
theorem lQg (P : kD.{0})
    {K : Set cZ} (hK : Qi K) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k t, t ∈ Ioo 0 A.time →
      ∀ x ∈ K, x ∈ A.source k →
        ‖deriv (fun s => iteratedFDeriv ℝ m (A.coefficients k s) x) t‖ ≤ C := by
  obtain ⟨L, hL, hLU, hrange⟩ := A.fVY P hK m
  let Q := operator 2 (a0J 3) m
  have hQ := eTB (bAv 3)
    (bIO 3) m
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn (f := Q)
    (hQ.continuousOn.mono hLU)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro k t ht x hx hsource
  have heq := gFG (bAv 3)
    (bIO 3) (A.ebO k)
    isOpen_Ioo (A.dEA k)
    (fun z hz => A.dp4 k z.1 hz.2)
    (fun z hz => A.ebM k hz.1 hz.2) m (z := (t, x)) ⟨ht, hsource⟩
  rw [heq]
  exact (hC _ (hrange k t (Ioo_subset_Icc_self ht) x hx hsource)).trans (le_max_left _ _)
theorem lQh (P : kD.{0})
    {K : Set cZ} (hK : Qi K) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k t, t ∈ Icc 0 A.time →
      ∀ x ∈ K, x ∈ A.source k →
        ‖iteratedFDeriv ℝ m (A.coefficients k t) x -
          iteratedFDeriv ℝ m aEB.jd x‖ ≤ C * t := by
  obtain ⟨C, hC, hbound⟩ := A.lQg P hK m
  refine ⟨C, hC, ?_⟩
  intro k t ht x hx hsource
  rw [← A.fV1 k m hsource]
  have h : ‖iteratedFDeriv ℝ m (A.coefficients k t) x -
      iteratedFDeriv ℝ m (A.coefficients k 0) x‖ ≤ C * |t - 0| := by
    apply lPO
      (f := fun s => iteratedFDeriv ℝ m (A.coefficients k s) x) A.af7 hC
    · exact A.is9 k m hsource
    · intro s hs
      exact A.itd k m hsource hs
    · exact fun s hs => hbound k s hs x hx hsource
    · exact ⟨le_rfl, A.af7.le⟩
    · exact ht
  simpa only [sub_zero, abs_of_nonneg ht.1] using h
end PoincareMT.nD.brk
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
set_option backward.isDefEq.respectTransparency false in
theorem w09 (P : kD.{0})
    {g0 : k5} (E0 : aHV g0)
    (F : ao0 g0) {S B : ℝ} (hS : 0 < S)
    (hSF : S ≤ F.lifetime) (hB : 0 < B)
    (kL : ∀ t ∈ Ico 0 S, ∀ x : cZ,
      (F.flow.connection t).iQ x ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 S, ∀ z : amy, 3 ≤ z.2 →
      |(F.flow.connection t).laplacian (ax0 g0.s9)
        (g0.s9.coordinate z)| ≤ C := by
  let e := g0.s9
  have hK := lOZ e
  obtain ⟨a, b, ha, _hb, hell⟩ := fVW P F
    hSF hB.le kL hK
  obtain ⟨G, _hG, d7⟩ := w06 P E0 F
    hS hSF hB kL hK
  have hf : ContDiff ℝ ∞ (ax0 e) :=
    contMDiff_iff_contDiff.mp (dpU e)
  have fO := hf.fderiv_right (m := ∞) (by simp)
  have kJ := fO.fderiv_right (m := ∞) (by simp)
  obtain ⟨B1, hB1⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ (ax0 e))
    fO.continuous.continuousOn
  obtain ⟨B2, hB2⟩ := hK.exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ (ax0 e))) kJ.continuous.continuousOn
  let C := 3 * ((B2 + B1 * ((3 / (2 * a)) * G)) / a)
  refine ⟨max C 0, le_max_right _ _, fun t ht z hz => ?_⟩
  obtain ⟨x, hx, hxeq⟩ := lO3 e z
  have hxU := lO0 e hx
  let f := amH e (z.2 - 4)
  have hmap := lO1 e hz
  have hi := fun y hy => pu3 e hz (x := y) hy
  have zF := fun y hy u v => jP0 e hz (x := y) hy u v
  have acP : (fun y => ax0 e (f y) - (z.2 - 4)) =ᶠ[𝓝 x]
      ax0 e := by
    filter_upwards [(aj6 e).mem_nhds hxU] with y hy
    exact lO2 e hz hy
  have jQD : ‖fderiv ℝ (fun y => ax0 e (f y) - (z.2 - 4)) x‖ ≤ B1 := by
    rw [acP.fderiv_eq]
    exact hB1 x hx
  have w1a :
      ‖fderiv ℝ (fderiv ℝ (fun y => ax0 e (f y) - (z.2 - 4))) x‖ ≤ B2 := by
    rw [acP.fderiv.fderiv_eq]
    exact hB2 x hx
  have h := (F.flow.connection t).wT1
    (aj6 e) hmap hi hxU (dpU e (f x)) (z.2 - 4)
    ha (fun v => (hell t ht x hx f (zF x hxU) v).1) jQD w1a
    (d7 (aj6 e) hmap hi zF t ht x hx hxU)
  change |(F.flow.connection t).laplacian (ax0 e) (f x)| ≤ C at h
  dsimp only [f] at h
  rw [hxeq] at h
  exact h.trans (le_max_left _ _)
theorem prG (P : kD.{0})
    {g0 : k5} (E0 : aHV g0)
    (F : ao0 g0) {T : ℝ} (hT : 0 ≤ T) (hTF : T < F.lifetime) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x : cZ,
      |(F.flow.connection t).laplacian (ax0 g0.s9) x| ≤ C := by
  let S := (T + F.lifetime) / 2
  have hS : 0 < S := by dsimp [S]; linarith [F.ayl]
  have hTS : T < S := by dsimp [S]; linarith
  have hSF : S < F.lifetime := by dsimp [S]; linarith
  obtain ⟨K, _hK, kL⟩ := F.bf1 S hS.le hSF
  obtain ⟨C1, hC1, j6⟩ := w09 P E0 F hS hSF.le
    (lt_of_lt_of_le zero_lt_one (le_max_right K 1))
    (fun s hs x => ((le_abs_self _).trans (kL s ⟨hs.1, hs.2.le⟩ x)).trans
      (le_max_left _ _))
  let e := g0.s9
  have hc := (M04.lhS F.flow isOpen_univ
    (dpU e).contMDiffOn).mono
    (show Icc 0 T ×ˢ dUh e 3 ⊆ Ico 0 F.lifetime ×ˢ univ
      from fun _ hp => ⟨⟨hp.1.1, hp.1.2.trans_lt hTF⟩, mem_univ _⟩)
  have hcompact := (isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (jP2 e (by norm_num : (0 : ℝ) ≤ 3))
  obtain ⟨C0, hC0⟩ := hcompact.exists_bound_of_continuousOn hc
  refine ⟨max C0 C1, hC1.trans (le_max_right _ _), fun t ht x => ?_⟩
  by_cases hx : x ∈ dUh e 3
  · exact (hC0 (t, x) ⟨ht, hx⟩).trans (le_max_left _ _)
  · have htail : x ∈ e.coordinate '' (univ ×ˢ Ioi (3 : ℝ)) := not_not.mp hx
    obtain ⟨z, hz, rfl⟩ := htail
    exact (j6 t ⟨ht.1, ht.2.trans_lt hTS⟩ z hz.2.le).trans (le_max_right _ _)
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.ab9
variable {S : aew.{u}} {J : Set ℝ}
  (C : ab9 S J)
local instance : Qb C.limit.carrier.carrier := C.limit.carrier.topologicalSpace
local instance : Qd (Qa ℝ (Fin 3)) C.limit.carrier.carrier :=
  C.limit.carrier.chartedSpace
local instance : Qe (𝓡 3) ∞ C.limit.carrier.carrier := C.limit.carrier.isManifold
local instance : Qf C.limit.carrier.carrier := C.limit.carrier.measurableSpace
local instance : Qk C.limit.carrier.carrier := C.limit.carrier.borelSpace
local instance : T3Space C.limit.carrier.carrier := C.limit.carrier.t3Space
theorem wNH
    (hzero : aEt (C.limit.flow.metric 0) C.limit.base = 0)
    (hBG : ∀ᶠ k : ℕ in atTop, flB
      ((S.flow (C.subsequence k)).metric (S.base (C.subsequence k)).1)
        (S.base (C.subsequence k)).2)
    {D v : ℝ} (hD : 0 < D) (hv : 0 < v) :
    ∀ᶠ k : ℕ in atTop,
      m7 ((S.flow (C.subsequence k)).metric (S.base (C.subsequence k)).1)
        (((S.flow (C.subsequence k)).metric (S.base (C.subsequence k)).1).ball
          (S.base (C.subsequence k)).2 D) < ENNReal.ofReal v := by
  have jh : 0 < v / (64 * D ^ 3) := div_pos hv (mul_pos (by norm_num) (pow_pos hD 3))
  have hinf : sInf (range (cS7 (C.limit.flow.metric 0) C.limit.base)) <
      ENNReal.ofReal (v / (64 * D ^ 3)) := by
    change aEt (C.limit.flow.metric 0) C.limit.base < _
    rw [hzero]
    exact ENNReal.ofReal_pos.mpr jh
  obtain ⟨w, ⟨rho, rfl⟩, jD⟩ := sInf_lt_iff.mp hinf
  let a : ℝ := rho / 2
  have ha : 0 < a := div_pos rho.2 two_pos
  have aEM : (⟨2 * a, mul_pos two_pos ha⟩ : gFM) = rho := by
    apply Subtype.ext
    dsimp [a]
    ring
  have hdiv : Tendsto (fun k => S.scale (C.subsequence k)) atTop atTop :=
    S.bts.comp C.ahP.tendsto_atTop
  filter_upwards [hBG, C.wR4 a ha,
    hdiv.eventually_gt_atTop ((a / D) ^ 2)] with k hbg hratio jg
  rw [aEM] at hratio
  have hq : 0 < Real.sqrt (S.scale (C.subsequence k)) :=
    Real.sqrt_pos.mpr (S.aez (C.subsequence k))
  have hr : 0 < a / Real.sqrt (S.scale (C.subsequence k)) := div_pos ha hq
  have hrD : a / Real.sqrt (S.scale (C.subsequence k)) < D := by
    apply (div_lt_iff₀ hq).mpr
    simpa only [mul_comm] using (div_lt_iff₀ hD).mp
      ((Real.lt_sqrt (div_nonneg ha.le hD.le)).mpr jg)
  have h64 : 64 * cS7 (C.limit.flow.metric 0) C.limit.base rho <
      ENNReal.ofReal (v / D ^ 3) := by
    have hmul := ENNReal.mul_lt_mul_left (a := 64) (by norm_num) (by norm_num) jD
    have heq : ENNReal.ofReal (v / (64 * D ^ 3)) * 64 =
        ENNReal.ofReal (v / D ^ 3) := by
      rw [← ENNReal.ofReal_ofNat (n := 64), ← ENNReal.ofReal_mul jh.le]
      congr 1
      field_simp
    calc
      _ = cS7 (C.limit.flow.metric 0) C.limit.base rho * 64 := mul_comm _ _
      _ < ENNReal.ofReal (v / (64 * D ^ 3)) * 64 := hmul
      _ = _ := heq
  have hnorm : cS7
      ((S.flow (C.subsequence k)).metric (S.base (C.subsequence k)).1)
      (S.base (C.subsequence k)).2 ⟨D, hD⟩ < ENNReal.ofReal (v / D ^ 3) :=
    (hbg (show (⟨a / Real.sqrt (S.scale (C.subsequence k)), hr⟩ : gFM) ≤
      ⟨D, hD⟩ from hrD.le)).trans_lt (hratio.trans_lt h64)
  have hd0 : ENNReal.ofReal D ^ 3 ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hD).ne'
  have dTF : ENNReal.ofReal D ^ 3 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have z9 := (ENNReal.div_lt_iff (Or.inl hd0) (Or.inl dTF)).mp hnorm
  have hcancel : ENNReal.ofReal (v / D ^ 3) * ENNReal.ofReal D ^ 3 =
      ENNReal.ofReal v := by
    rw [ENNReal.ofReal_div_of_pos (pow_pos hD 3), ENNReal.ofReal_pow hD.le,
      ENNReal.div_mul_cancel hd0 dTF]
  exact z9.trans_eq hcancel
end PoincareMT.ab9
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
theorem pun
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [Qf M] [Qk M] [T3Space M]
    [SecondCountableTopology M] [Qj M]
    (g : RiemannianMetric n M) (D : aO g) (hn : 1 ≤ n)
    (hcomplete : mC g)
    (m5 : ∀ x, ∀ v : Qc (𝓡 n) x, 0 ≤ D.e4 x v v)
    (y : M) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ s)
    {A : ℝ≥0∞}
    (jG : A * ENNReal.ofReal s ^ n ≤ m7 g (g.ball y s)) :
    A * ENNReal.ofReal r ^ n ≤ m7 g (g.ball y r) := by
  have hs0 : ENNReal.ofReal s ^ n ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hs).ne'
  have hst : ENNReal.ofReal s ^ n ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hr0 : ENNReal.ofReal r ^ n ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne'
  have hrt : ENNReal.ofReal r ^ n ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hmono := nD.pt4 g D y hn
    (mul_pos two_pos hs)
    (Proofs.M09.bri g hcomplete y (2 * s))
    (fun x _ v => m5 x v)
  have hratio : m7 g (g.ball y s) / ENNReal.ofReal s ^ n ≤
      m7 g (g.ball y r) / ENNReal.ofReal r ^ n :=
    hmono ⟨hr, by linarith⟩ ⟨hs, by linarith⟩ hrs
  have abo : A ≤ m7 g (g.ball y s) / ENNReal.ofReal s ^ n :=
    (ENNReal.le_div_iff_mul_le (Or.inl hs0) (Or.inl hst)).mpr jG
  exact (ENNReal.le_div_iff_mul_le (Or.inl hr0) (Or.inl hrt)).mp (abo.trans hratio)
end PoincareMT.RiemannianMetric
namespace PoincareMT.nJ
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qk M] [T3Space M]
  [SecondCountableTopology M] [Qj M]
  {g : RiemannianMetric 3 M} (N : nJ g)
theorem wSJ
    (hcomplete : mC g)
    (m5 : ∀ x, ∀ v : Qc (𝓡 3) x, 0 ≤ N.connection.e4 x v v)
    {C : ℝ} (hC : N.aan ≤ C) {y : M} (hy : y ∈ N.core)
    {r : ℝ} (hr : 0 < r) (hrr : r ≤ N.ajj y) :
    ENNReal.ofReal (C⁻¹ * r ^ 3) ≤ m7 g (g.ball y r) := by
  have hCpos : 0 < C := N.axN.trans_le hC
  have hr0 : 0 < N.ajj y := N.aOC y hy
  obtain ⟨b, hb, hvol⟩ := N.bkV
  have hbc : C⁻¹ ≤ b :=
    ((inv_le_inv₀ hCpos N.axN).mpr hC).trans hb.le
  have hbase : ENNReal.ofReal (C⁻¹) * ENNReal.ofReal (N.ajj y) ^ 3 ≤
      m7 g (g.ball y (N.ajj y)) := by
    rw [← ENNReal.ofReal_pow hr0.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hCpos.le)]
    exact (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hbc (by positivity))).trans (hvol y hy)
  have cQ : ENNReal.ofReal (C⁻¹) * ENNReal.ofReal r ^ 3 ≤
      m7 g (g.ball y r) :=
    g.pun N.connection
      (by norm_num) hcomplete m5 y hr hr0 hrr hbase
  rwa [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hCpos.le)] at cQ
theorem wSK
    (hcomplete : mC g)
    (m5 : ∀ x, ∀ v : Qc (𝓡 3) x, 0 ≤ N.connection.e4 x v v)
    {o : M} (ho : o ∈ N.carrier) (hnormal : N.connection.aF o = 1)
    {C : ℝ} (hC : N.aan ≤ C) (hC1 : 1 ≤ C) {y : M} (hy : y ∈ N.core) :
    ENNReal.ofReal (C⁻¹ * ((100 * C)⁻¹) ^ 3) ≤
      m7 g (g.ball y ((100 * C)⁻¹)) := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  have hh : 0 < (100 * C)⁻¹ := by positivity
  have hhC : (100 * C)⁻¹ ≤ C⁻¹ :=
    (inv_le_inv₀ (by positivity) hCpos).mpr (by linarith)
  exact N.wSJ hcomplete m5 hC hy hh
    (hhC.trans (N.pum ho hnormal hC hC1 hy).1)
end PoincareMT.nJ
end
