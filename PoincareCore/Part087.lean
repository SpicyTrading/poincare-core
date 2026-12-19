/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.LocalAtTarget
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Algebra.ContinuousAffineEquiv
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.InnerProductSpace.Calculus
import PoincareCore.Part080
import PoincareCore.Part078
import PoincareCore.Part082
import PoincareCore.Part079
import PoincareCore.Part081
import PoincareCore.Part083
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => NormedSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => OpenPartialHomeomorph
local notation:max "Qe" => DecidableEq
local notation:max "Qf" => EuclideanSpace
local notation:max "Qg" => Diffeomorph
local notation:max "Qh" => PreAbstractSimplicialComplex
local notation:max "Qi" => Continuous
local notation:max "Qj" => IsCompact
local notation:max "Qk" => AddCircle
local notation:max "Ql" => LinearIndependent
local notation:max "Qm" => ContDiffOn
local notation:max "Qn" => ContMDiffOn
local notation:max "Qo" => IsSimplyConnected
local notation:max "Qp" => AffineIndependent
local notation:max "Qq" => ContDiff
local notation:max "Qr" => StrictMono
local notation:max "Qs" => FundamentalGroup
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u v w
open PoincareMT.Homothety
namespace PoincareMT.aNR
noncomputable def mos
    {n : ℕ} {X : Type u} [Qc X]
    {time : X → ℝ} {I K : mO}
    {S : ald n X time I} {T : ayA K}
    {C : Type v} {C' : Type w} [Qc C] [Qc C']
    (e : a7V S T C) (f : C' ≃ₜ C) :
    a7V S T C' where
  adn := e.adn
  tol9 p := e.tol9 (p.1, f p.2)
  embedding := e.embedding.comp ((Homeomorph.refl T.Point).prodCongr f).isEmbedding
  asE p := e.asE (p.1, f p.2)
  bAu x := e.bAu (f x)
  bqJ t x := e.bqJ t (f x)
theorem qmI
    {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ} {I : mO}
    {S : ald n X time I}
    {D : ∀ t, aFQ S t} {T : a83}
    {t : ℝ} {p : (D t).Point} {r : ℝ} {K : mO}
    {e f : eew S D T t p r K}
    (h : e.embedding = f.embedding) : e = f := by
  cases e
  cases f
  cases h
  rfl
variable {n : ℕ} {X : Type u} [Qc X]
  {A : apE n X} {R : GeneralizedFlowCarrierConclusion A}
  {Q : ℝ} {hQ : 0 < Q} {a : ℝ}
noncomputable def c3G (P : bJN R Q hQ a)
    (t : ℝ) (p : (R.slices t).Point) (r : ℝ) :
    ((R.slices t).abN.ball p r) ≃ₜ
      ((P.realization.slices (afw Q a t)).abN.ball
        (P.ag2 t p) (Real.sqrt Q * r)) := by
  apply (P.ag2 t).toHomeomorph.subtype
  intro x
  have himage := homothety_ball_image (R.slices t).abN
    (P.realization.slices (afw Q a t)).abN
    (P.ag2 t) Q hQ (P.ijE t) p r
  change x ∈ (R.slices t).abN.ball p r ↔
    P.ag2 t x ∈ _
  rw [← himage]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    exact (P.ag2 t).injective hyx ▸ hy
theorem ztb (P : bJN R Q hQ a)
    (t : ℝ) (p : (R.slices t).Point) (r : ℝ)
    (x : (R.slices t).abN.ball p r) :
    (c3G P t p r x).val = P.ag2 t x.val := rfl
theorem ztc (P : bJN R Q hQ a)
    (t : ℝ) (p : (R.slices t).Point) (r : ℝ)
    (x : (P.realization.slices (afw Q a t)).abN.ball
      (P.ag2 t p) (Real.sqrt Q * r)) :
    ((c3G P t p r).symm x).val =
      (P.ag2 t).symm x.val := rfl
theorem mot (P : bJN R Q hQ a)
    (t : ℝ) (p : (R.slices t).Point) (r : ℝ)
    (x : (R.slices t).abN.ball p r) :
    (c3G P t p r x).val.val = x.val.val :=
  P.b1d t x.val
theorem ztd (P : bJN R Q hQ a)
    (t : ℝ) (p : (R.slices t).Point) (r : ℝ)
    (x : (P.realization.slices (afw Q a t)).abN.ball
      (P.ag2 t p) (Real.sqrt Q * r)) :
    ((c3G P t p r).symm x).val.val = x.val.val := by
  have h := mot P t p r ((c3G P t p r).symm x)
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm
end PoincareMT.aNR
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u v
open PoincareMT.Homothety
namespace PoincareMT.aNR
variable {n : ℕ} {X : Type u} [Qc X]
  {A : apE n X} {R : GeneralizedFlowCarrierConclusion A}
  {Q : ℝ} {hQ : 0 < Q} {a : ℝ}
  {P : bJN R Q hQ a}
theorem zth (D : cvL.{u, v} P)
    (K : mO)
    (e : bwn R.e9 (R.oZ.interval K)) :
    (D.cUh K e).IsMaximal R.oZ ↔ e.IsMaximal R.oZ := by
  constructor
  · intro H L f h hf
    apply eX3 (Q := Q) (hQ := hQ) (a := a)
    apply H (alD Q hQ a L) (D.cUh L f)
      (cRX Q hQ a K L h)
    intro s
    exact (qmJ D L K h f e (fun t ↦ (hf t).symm) s).symm
  · intro H L
    obtain ⟨L, rfl⟩ := drO Q hQ a L
    intro f h hf
    let h₀ : K.domain ⊆ L.domain := eX3 h
    have hf₀ : ∀ t : (R.oZ.interval K).Point,
        ((D.cUh L).symm f).curve (aGP _ _ h₀ t) =
          e.curve t := by
      intro t
      rw [D.qmd, qmK]
      have hval := hf (P.bQr.diffeomorph K t)
      rw [D.iGt, Diffeomorph.symm_apply_apply] at hval
      exact hval
    exact cRX Q hQ a L K
      (H L ((D.cUh L).symm f) h₀ hf₀)
theorem zti (D : cvL.{u, v} P)
    (C : Type v) [Qc C] (K : mO)
    (e : a7V R.e9 (R.oZ.interval K) C) :
    (D.b7i C K e).IsMaximal R.oZ ↔ e.IsMaximal R.oZ := by
  constructor
  · intro H L f h hf
    apply eX3 (Q := Q) (hQ := hQ) (a := a)
    apply H (alD Q hQ a L) (D.b7i C L f)
      (cRX Q hQ a K L h)
    intro s x
    exact (qmL D C L K h f e (fun t y ↦ (hf t y).symm) s x).symm
  · intro H L
    obtain ⟨L, rfl⟩ := drO Q hQ a L
    intro f h hf
    let h₀ : K.domain ⊆ L.domain := eX3 h
    have hf₀ : ∀ (t : (R.oZ.interval K).Point) (x : C),
        ((D.b7i C L).symm f).tol9
            (aGP _ _ h₀ t, x) = e.tol9 (t, x) := by
      intro t x
      rw [D.j4S, qmK]
      have hval := hf (P.bQr.diffeomorph K t) x
      rw [D.eex, Diffeomorph.symm_apply_apply] at hval
      exact hval
    exact cRX Q hQ a L K
      (H L ((D.b7i C L).symm f) h₀ hf₀)
end PoincareMT.aNR
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u
open PoincareMT.Homothety
namespace PoincareMT.aNR
variable {n : ℕ} {X : Type u} [Qc X]
  {A : apE n X} {R : GeneralizedFlowCarrierConclusion A}
  {Q : ℝ} {hQ : 0 < Q} {a : ℝ}
theorem qmU
    (bGD : ∀ D' : arj
      (aYh R Q hQ a).realization.e9
      (aYh R Q hQ a).realization.slices, dnn D')
    (D : arj R.e9 R.slices)
    (D' : arj (aYh R Q hQ a).realization.e9
      (aYh R Q hQ a).realization.slices)
    (U : Set R.e9.Point) (hU : IsOpen U)
    (V : as6 R.e9) (hV : aBV R.e9 V U)
    (p : R.e9.Point) (hp : p ∈ U) (v : R.e9.Horizontal p) :
    aUw D' (deR (aYh R Q hQ a) V)
      p ((aYh R Q hQ a).horizontal p v) =
        (aYh R Q hQ a).horizontal p (aUw D V p v) := by
  let P := aYh R Q hQ a
  let D₀ : arj P.realization.e9 P.realization.slices :=
    eul D Q hQ a
  have atG := (bGD D').qlU D₀ U hU (deR P V)
    ((j40 V U).2 hV) p hp
  rw [atG]
  exact lw9 D Q hQ a V p v
theorem ztx
    (bGD : ∀ D' : arj
      (aYh R Q hQ a).realization.e9
      (aYh R Q hQ a).realization.slices, dnn D')
    (D : arj R.e9 R.slices)
    (D' : arj (aYh R Q hQ a).realization.e9
      (aYh R Q hQ a).realization.slices)
    (U : Set R.e9.Point) (hU : IsOpen U)
    (V : as6 R.e9) (hV : aBV R.e9 V U)
    (p : R.e9.Point) (hp : p ∈ U) (Z : TangentSpace (gI n) p) :
    aYW D'
      (deR (aYh R Q hQ a) V) p Z =
        (aYh R Q hQ a).horizontal p (aYW D V p Z) := by
  let P := aYh R Q hQ a
  have xg (c : ℝ) : (Q * c) * (1 / Q) = c := by field_simp [hQ.ne']
  have htime := P.qmk p Z
  dsimp only at htime
  unfold aYW
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply]
  erw [P.clW,
    qmU bGD D D' U hU V hV p hp,
    j41, htime]
  simp only [map_add, map_smul, smul_smul, xg]
  rfl
end PoincareMT.aNR
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u
open PoincareMT.Homothety
namespace PoincareMT.aNR
variable {n : ℕ} {X : Type u} [Qc X]
  {A : apE n X} {R : GeneralizedFlowCarrierConclusion A}
  {Q : ℝ} {hQ : 0 < Q} {a : ℝ}
theorem ztC
    (U : Set R.e9.Point) (hU : IsOpen U)
    (V W : as6 R.e9)
    (hV : aBV R.e9 V U)
    (hW : aBV R.e9 W U)
    (p : R.e9.Point) (hp : p ∈ U) :
    b6g (aYh R Q hQ a).realization.e9
      (deR (aYh R Q hQ a) V)
      (deR (aYh R Q hQ a) W) p =
        b6g R.e9 V W p := by
  let : ChartedSpace (ModelProd (EuclideanHalfSpace 1) (Qf ℝ (Fin n)))
      R.e9.Point := R.e9.chartedSpace
  let : IsManifold (gI n) ∞ R.e9.Point := R.e9.isManifold
  let P := aYh R Q hQ a
  have hpair := zty V W p
    ((hV.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
    ((hW.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
  have d7 : (fun q : R.e9.Point ↦ P.realization.e9.q8.inner q
      (deR P V q) (deR P W q)) =
      (fun q ↦ Q * R.e9.q8.inner q (V q) (W q)) := by
    funext q
    exact P.ahN q (V q) (W q)
  unfold b6g
  rw [d7, j41, j41]
  change mvfderiv (gI n)
      (fun q : R.e9.Point ↦ Q * R.e9.q8.inner q (V q) (W q)) p
      ((1 / Q : ℝ) • R.e9.ajt p) -
    P.realization.e9.q8.inner p
      ((1 / Q : ℝ) • P.horizontal p (bqL R.e9 V p))
      (P.horizontal p (W p)) -
    P.realization.e9.q8.inner p (P.horizontal p (V p))
      ((1 / Q : ℝ) • P.horizontal p (bqL R.e9 W p)) = _
  rw [mvfderiv_fun_mul mdifferentiableAt_const hpair]
  simp only [mvfderiv_const, smul_zero, add_zero, map_smul, smul_apply, smul_eq_mul,
    P.ahN]
  field_simp [hQ.ne']
theorem ztv
    (D : arj R.e9 R.slices)
    (D' : arj (aYh R Q hQ a).realization.e9
      (aYh R Q hQ a).realization.slices)
    (hD : dnn D) (hD' : dnn D')
    (p : R.e9.Point) (v w : R.e9.Horizontal p) :
    byf (aYh R Q hQ a).realization.e9 p
      ((aYh R Q hQ a).horizontal p v)
      ((aYh R Q hQ a).horizontal p w) =
        byf R.e9 p v w := by
  let P := aYh R Q hQ a
  let V : as6 R.e9 := FiberBundle.extend (Qf ℝ (Fin n)) v
  let W : as6 R.e9 := FiberBundle.extend (Qf ℝ (Fin n)) w
  obtain ⟨U, hUp, hV⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞)
    (gI n) (Qf ℝ (Fin n)) v
  obtain ⟨U', lxj, hW⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞)
    (gI n) (Qf ℝ (Fin n)) w
  obtain ⟨O, hOU, hO, hp⟩ := mem_nhds_iff.mp (Filter.inter_mem hUp lxj)
  have hVO : aBV R.e9 V O :=
    hV.mono (fun _ hx ↦ (hOU hx).1)
  have hWO : aBV R.e9 W O :=
    hW.mono (fun _ hx ↦ (hOU hx).2)
  calc
    _ = byf P.realization.e9 p
        (P.horizontal p (V p)) (P.horizontal p (W p)) := by
      simp only [P, V, W, FiberBundle.extend_apply_self]
    _ = b6g P.realization.e9
        (deR P V) (deR P W) p :=
      hD'.ijI O hO _ _
        ((j40 V O).2 hVO)
        ((j40 W O).2 hWO) p hp
    _ = b6g R.e9 V W p :=
      ztC O hO V W hVO hWO p hp
    _ = byf R.e9 p (V p) (W p) :=
      (hD.ijI O hO V W hVO hWO p hp).symm
    _ = _ := by simp only [V, W, FiberBundle.extend_apply_self]
end PoincareMT.aNR
end
section
noncomputable section
open CategoryTheory HomologicalComplex
open Poincare.Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Topology.a41
variable {M : Type u} [Qc M]
  [ChartedSpace (Qf ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  (S : dFB (M := M))
theorem ac6c
    (L : Set M) (x : Set.range S.sphere) (hx : x.val ∉ L) :
    ¬ Even (a9o ((Subtype.val : Set.range S.sphere → M) ⁻¹' L) 2
      (gfK S)) := by
  let B := (Subtype.val : Set.range S.sphere → M) ⁻¹' L
  have hB : B ⊆ ({x}ᶜ : Set (Set.range S.sphere)) := by
    intro y hy hxy
    have heq : y = x := hxy
    subst y
    exact hx hy
  have hπ : a9o B 2 ≫
      homologyMap (aAK hB) 2 =
        a9o ({x}ᶜ : Set (Set.range S.sphere)) 2 := by
    simpa only [homologyMap_comp] using congrArg (fun q => homologyMap q 2)
      (bnO hB)
  intro h
  have he := Even.map (homologyMap (aAK hB) 2).hom.toAddMonoidHom h
  change Even ((a9o B 2 ≫
    homologyMap (aAK hB) 2) (gfK S)) at he
  rw [hπ] at he
  exact ac6b S x he
theorem ac6d
    {A L : Set M} (hSA : Set.range S.sphere ⊆ A) (hLA : L ⊆ A)
    (x : Set.range S.sphere) (hx : x.val ∉ L)
    (a : a2o (Set.range S.sphere) 3)
    (ha : cxw (Set.range S.sphere) 2 a = gfK S)
    (hj : IsIso (homologyMap (aqg (ContinuousMap.inclusion hSA)
      (A := (Subtype.val : Set.range S.sphere → M) ⁻¹' L)
      (B := (Subtype.val : A → M) ⁻¹' L) (fun _ hz => hz)) 2)) :
    ¬ Even (cNf A L hLA 2
      (homologyMap (aAK hSA) 3 a)) := by
  let J := homologyMap (aqg (ContinuousMap.inclusion hSA)
    (A := (Subtype.val : Set.range S.sphere → M) ⁻¹' L)
    (B := (Subtype.val : A → M) ⁻¹' L) (fun _ hz => hz)) 2
  let : IsIso J := hj
  have heq := congrArg (fun q => q a) (ac6e hSA hLA 2)
  change cNf A L hLA 2
      (homologyMap (aAK hSA) 3 a) =
    J (a9o ((Subtype.val : Set.range S.sphere → M) ⁻¹' L) 2
      (cxw (Set.range S.sphere) 2 a)) at heq
  rw [ha] at heq
  rw [heq]
  intro h
  exact ac6c S L x hx
    ((asIso J).toLinearEquiv.toAddEquiv.ekB _ |>.mp h)
end PoincareMT.Topology.a41
end
end
section
noncomputable section
open CategoryTheory HomologicalComplex Topology
open Poincare.Topology
universe u
namespace PoincareMT.Topology.a41
theorem rOB
    {X Y : Type u} [Qc X] [Qc Y] [T1Space Y]
    (f : C(X, Y)) (hf : IsOpenEmbedding f) {A : Set X} {B : Set Y}
    (hfA : Set.MapsTo f A B) (x : X)
    (hA : A ⊆ ({x}ᶜ : Set X)) (hB : B ⊆ ({f x}ᶜ : Set Y))
    (n : Nat) (a : a2o A n) :
    Even (homologyMap (aAK hB) n
      (homologyMap (aqg f hfA) n a)) ↔
        Even (homologyMap (aAK hA) n a) := by
  have hpoint : ∀ z : X, z ∈ ({x}ᶜ : Set X) ↔ f z ∈ ({f x}ᶜ : Set Y) := by
    intro z
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, hf.injective.eq_iff]
  let hp : Set.MapsTo f ({x}ᶜ : Set X) ({f x}ᶜ : Set Y) :=
    fun z hz => (hpoint z).mp hz
  let F := homologyMap (aqg f hp) n
  let : IsIso F := i5b f hf hpoint
    isClosed_singleton (Set.singleton_subset_iff.mpr (Set.mem_range_self x))
      Set.Subset.rfl n
  have hnat : homologyMap (aqg f hfA) n ≫
      homologyMap (aAK hB) n =
      homologyMap (aAK hA) n ≫ F := by
    simpa only [homologyMap_comp] using congrArg (fun g => homologyMap g n)
      (ac6w f hfA hp hA hB)
  have heq := congrArg (fun g => g a) hnat
  change Even ((homologyMap (aqg f hfA) n ≫
    homologyMap (aAK hB) n) a) ↔ _
  rw [heq]
  exact (asIso F).toLinearEquiv.toAddEquiv.ekB _
end PoincareMT.Topology.a41
end
end
section
noncomputable section
open CategoryTheory HomologicalComplex
open Poincare.Topology
open scoped unitInterval
universe u
namespace PoincareMT.Topology.a41
theorem ac5Z
    {X Y : Type u} [Qc X] [Qc Y]
    (f : C(X, Y)) (g : C(Y, X)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g B A)
    (HX : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id X))
    (HY : ContinuousMap.Homotopy (f.comp g) (ContinuousMap.id Y))
    (hHX : ∀ t : unitInterval, Set.MapsTo (fun x => HX (t, x)) A A)
    (hHY : ∀ t : unitInterval, Set.MapsTo (fun y => HY (t, y)) B B) (n : Nat) :
    IsIso (homologyMap (aqg f hf) n) := by
  have hid {Z : Type u} [Qc Z] (D : Set Z) :
      aqg (ContinuousMap.id Z) (A := D) (B := D)
        (fun _ hx => hx) = 𝟙 (ahz D) := by
    apply (cancel_epi (agk D)).mp
    exact (bjA _ _).trans (by
      change aju.map (𝟙 (TopCat.of Z)) ≫ agk D =
        agk D ≫ 𝟙 _
      rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])
  obtain ⟨TX⟩ := fzA HX (hg.comp hf) (fun _ hx => hx) hHX
  obtain ⟨TY⟩ := fzA HY (hf.comp hg) (fun _ hy => hy) hHY
  let e : a2o A n ≅ a2o B n :=
    { hom := homologyMap (aqg f hf) n
      inv := homologyMap (aqg g hg) n
      hom_inv_id := by
        rw [← homologyMap_comp, diD]
        exact (TX.homologyMap_eq n).trans (by rw [hid, homologyMap_id])
      inv_hom_id := by
        rw [← homologyMap_comp, diD]
        exact (TY.homologyMap_eq n).trans (by rw [hid, homologyMap_id]) }
  exact e.isIso_hom
end PoincareMT.Topology.a41
end
end
section
noncomputable section
open CategoryTheory HomologicalComplex Topology
open Poincare.Topology
universe u
namespace PoincareMT.Topology.a41
variable {X Y : Type u} [Qc X] [Qc Y]
theorem nmQ
    (f : C(X, Y)) (hf : IsOpenEmbedding f) {A B : Set X} {A' B' K : Set Y}
    (hA : ∀ x, x ∈ A ↔ f x ∈ A') (hB : ∀ x, x ∈ B ↔ f x ∈ B')
    (hK : IsClosed K) (hKr : K ⊆ Set.range f) (hKB : Kᶜ ⊆ B') (n : Nat) :
    IsIso (homologyMap (aqg
      ((f.restrictPreimage A').comp (ContinuousMap.inclusion (fun x hx => (hA x).mp hx)))
      (A := (Subtype.val : A → X) ⁻¹' B)
      (B := (Subtype.val : A' → Y) ⁻¹' B') (fun x hx => (hB x.val).mp hx)) n) := by
  let fA := (f.restrictPreimage A').comp
    (ContinuousMap.inclusion (fun x hx => (hA x).mp hx))
  have hfA : IsOpenEmbedding fA := by
    have heq : A = f ⁻¹' A' := Set.ext hA
    subst A
    exact hf.restrictPreimage A'
  have hrel : ∀ x : A, x ∈ (Subtype.val : A → X) ⁻¹' B ↔
      fA x ∈ (Subtype.val : A' → Y) ⁻¹' B' := fun x => hB x.val
  have hrange : (Subtype.val : A' → Y) ⁻¹' K ⊆ Set.range fA := by
    intro y hy
    obtain ⟨x, hx⟩ := hKr hy
    have hxA : x ∈ A := (hA x).mpr (hx ▸ y.property)
    exact ⟨⟨x, hxA⟩, Subtype.ext hx⟩
  exact i5b fA hfA hrel
    (hK.preimage continuous_subtype_val) hrange (fun _ hx => hKB hx) n
theorem rOC
    (f : C(X, Y)) (hf : IsOpenEmbedding f) {A B : Set X} {A' B' K : Set Y}
    (hBA : B ⊆ A) (g0M : B' ⊆ A')
    (hA : ∀ x, x ∈ A ↔ f x ∈ A') (hB : ∀ x, x ∈ B ↔ f x ∈ B')
    (hK : IsClosed K) (hKr : K ⊆ Set.range f) (hKB : Kᶜ ⊆ B')
    (n : Nat) (a : a2o A (n + 1)) :
    Even (cNf A' B' g0M n
      (homologyMap (aqg f (fun x hx => (hA x).mp hx)) (n + 1) a)) ↔
        Even (cNf A B hBA n a) := by
  let F := homologyMap (aqg
    ((f.restrictPreimage A').comp (ContinuousMap.inclusion (fun x hx => (hA x).mp hx)))
    (A := (Subtype.val : A → X) ⁻¹' B)
    (B := (Subtype.val : A' → Y) ⁻¹' B') (fun x hx => (hB x.val).mp hx)) n
  let : IsIso F := nmQ
    f hf hA hB hK hKr hKB n
  have hnat : cNf A B hBA n ≫ F =
      homologyMap (aqg f (fun x hx => (hA x).mp hx)) (n + 1) ≫
        cNf A' B' g0M n :=
    ac6D f hBA g0M
      (fun x hx => (hA x).mp hx) (fun x hx => (hB x).mp hx) n
  have heq := congrArg (fun g => g a) hnat
  change Even ((homologyMap (aqg f (fun x hx => (hA x).mp hx)) (n + 1) ≫
    cNf A' B' g0M n) a) ↔ _
  rw [← heq]
  exact (asIso F).toLinearEquiv.toAddEquiv.ekB _
end PoincareMT.Topology.a41
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.bhy
variable {M : Type*} [Qc M]
  [ChartedSpace (Qf ℝ (Fin 3)) M]
  (D : bhy M)
def c6s : Set M := D.collar '' (univ ×ˢ Ioo (-1 : ℝ) 1)
theorem ns7 (a b : ℝ) (hab : a < b)
    (ha : -1 ≤ a) (hb : b ≤ 1) :
    Qo (D.collar '' (univ ×ˢ Ioo a b)) := by
  let S : Set e8 := univ ×ˢ Ioo a b
  have hsub : S ⊆ univ ×ˢ Ioo (-1 : ℝ) 1 := by
    rintro z ⟨_, hz⟩
    exact ⟨mem_univ _, lt_of_le_of_lt ha hz.1, lt_of_lt_of_le hz.2 hb⟩
  have hval : IsLocalHomeomorph (Subtype.val : S → e8) :=
    (isOpen_univ.prod isOpen_Ioo).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hlocal : IsLocalHomeomorph (fun z : S => D.collar z) := by
    apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    exact D.dSY.isLocalHomeomorphOn.comp
      hval.isLocalHomeomorphOn (fun z _ => hsub z.property)
  have hinj : Function.Injective (fun z : S => D.collar z) := by
    intro z w h
    exact Subtype.ext (D.dck (hsub z.property) (hsub w.property) h)
  have he := hlocal.isOpenEmbedding_of_injective hinj
  let : SimplyConnectedSpace S := eah.myp a b hab
  have h := (he.isEmbedding.isSimplyConnected_image (s := univ)).mpr
    (Homeomorph.Set.univ S).toHomotopyEquiv.simplyConnectedSpace
  have himage : (fun z : S => D.collar z) '' univ = D.collar '' S := by
    ext y
    simp only [mem_image, mem_univ, true_and, Subtype.exists, exists_prop]
  exact himage ▸ h
theorem adrV :
    D.ayh ∩ D.c6s = D.collar '' (univ ×ˢ Ioo (-1 : ℝ) 0) := by
  ext y
  constructor
  · rintro ⟨hy, z, hz, rfl⟩
    refine ⟨z, ⟨mem_univ _, hz.2.1, ?_⟩, rfl⟩
    rcases lt_trichotomy z.2 0 with hn | he | hp
    · exact hn
    · exfalso
      have hs : D.collar z ∈ D.sphere :=
        D.c1S ▸ mem_image_of_mem D.collar ⟨mem_univ _, he⟩
      exact Set.disjoint_left.mp D.bTw hs (Or.inl hy)
    · exact (Set.disjoint_left.mp D.disjoint hy
        (D.do5 (mem_image_of_mem D.collar ⟨mem_univ _, hp, hz.2.2⟩))).elim
  · rintro ⟨z, hz, rfl⟩
    exact ⟨D.dSZ (mem_image_of_mem D.collar hz),
      mem_image_of_mem D.collar ⟨mem_univ _, hz.2.1, hz.2.2.trans (by norm_num)⟩⟩
theorem adrW :
    D.aGn ∩ D.c6s = D.collar '' (univ ×ˢ Ioo (0 : ℝ) 1) := by
  ext y
  constructor
  · rintro ⟨hy, z, hz, rfl⟩
    refine ⟨z, ⟨mem_univ _, ?_, hz.2.2⟩, rfl⟩
    rcases lt_trichotomy z.2 0 with hn | he | hp
    · exact (Set.disjoint_left.mp D.disjoint
        (D.dSZ (mem_image_of_mem D.collar ⟨mem_univ _, hz.2.1, hn⟩)) hy).elim
    · exfalso
      have hs : D.collar z ∈ D.sphere :=
        D.c1S ▸ mem_image_of_mem D.collar ⟨mem_univ _, he⟩
      exact Set.disjoint_left.mp D.bTw hs (Or.inr hy)
    · exact hp
  · rintro ⟨z, hz, rfl⟩
    exact ⟨D.do5 (mem_image_of_mem D.collar hz),
      mem_image_of_mem D.collar ⟨mem_univ _, (by norm_num : (-1 : ℝ) < 0).trans hz.2.1,
        hz.2.2⟩⟩
theorem kyr : Qo D.c6s :=
  D.ns7 (-1) 1 (by norm_num) le_rfl le_rfl
theorem adrQ :
    Qo (D.ayh ∩ D.c6s) := by
  rw [D.adrV]
  exact D.ns7 (-1) 0 (by norm_num) le_rfl (by norm_num)
theorem adrR :
    Qo (D.aGn ∩ D.c6s) := by
  rw [D.adrW]
  exact D.ns7 0 1 (by norm_num) (by norm_num) le_rfl
theorem adrU :
    (D.ayh ∪ D.c6s) ∪ (D.aGn ∪ D.c6s) = univ := by
  apply eq_univ_of_forall
  intro x
  have hx : x ∈ D.ayh ∪ D.aGn ∪ D.sphere := D.cover ▸ mem_univ x
  rcases hx with (h | h) | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)
  · obtain ⟨z, hz, rfl⟩ := D.c1S.symm ▸ h
    exact Or.inl (Or.inr (mem_image_of_mem D.collar
      ⟨mem_univ _, by simpa only [mem_singleton_iff.mp hz.2] using
        (show          (0 : ℝ) ∈ Ioo (-1) 1 by norm_num)⟩))
theorem adrP :
    (D.ayh ∪ D.c6s) ∩ (D.aGn ∪ D.c6s) =
      D.c6s := by
  ext x
  constructor
  · rintro ⟨h | h, k | k⟩
    · exact (Set.disjoint_left.mp D.disjoint h k).elim
    · exact k
    · exact h
    · exact h
  · exact fun h => ⟨Or.inr h, Or.inr h⟩
end PoincareMT.bhy
end
end
section
open Poincare.Manifold.kG.Plane
open Set Function
open scoped ContDiff
namespace PoincareMT.M25.abJ
variable {n : ℕ}
theorem aq8.admx {E F : Type*}
    [Qa E] [Qb ℝ E]
    [Qa F] [Qb ℝ F]
    {p : Polygon E (n + 2)} (hp : aq8 p)
    (A : E →ᵃ[ℝ] F) (hA : Injective A) :
    aq8 (⟨fun k => A (p k)⟩ : Polygon F (n + 2)) := by
  let q : Polygon F (n + 2) := ⟨fun k => A (p k)⟩
  refine ⟨hA.comp hp.aTP, ?_⟩
  intro i j hij x hx
  have hxi : x ∈ A '' segment ℝ (p i.castSucc) (p i.succ) := by
    rw [image_segment]
    simpa only [aCK, q] using hx.1
  have hxj : x ∈ A '' segment ℝ (p j.castSucc) (p j.succ) := by
    rw [image_segment]
    simpa only [aCK, q] using hx.2
  obtain ⟨y, hy, hyx⟩ := hxi
  obtain ⟨z, hz, hzx⟩ := hxj
  have hyz : y = z := hA (hyx.trans hzx.symm)
  subst z
  have rP := hp.bt3 i j hij
    (show y ∈ p.edgeSet ℝ i.castSucc ∩ p.edgeSet ℝ j.castSucc by
      simpa only [aCK, mem_inter_iff] using And.intro hy hz)
  constructor
  · rcases rP.1 with h | h
    · exact Or.inl (hyx.symm.trans (congrArg A h))
    · exact Or.inr (hyx.symm.trans (congrArg A h))
  · rcases rP.2 with h | h
    · exact Or.inl (hyx.symm.trans (congrArg A h))
    · exact Or.inr (hyx.symm.trans (congrArg A h))
theorem admy {E F : Type*}
    [Qa E] [Qb ℝ E]
    [Qa F] [Qb ℝ F]
    (A : E →ᵃ[ℝ] F) (ρ : ℝ → ℝ) (P : ℤ → E) (u : ℝ) :
    A (aFU ρ P u) =
      aFU ρ (fun j => A (P j)) u := by
  have oA (x y z : E) (a d : ℝ) :
      A (x + a • (x - y) + d • (z - x)) =
        A x + a • (A x - A y) + d • (A z - A x) := by
    rw [congrFun A.decomp (x + a • (x - y) + d • (z - x)),
      congrFun A.decomp x, congrFun A.decomp y, congrFun A.decomp z]
    simp only [Pi.add_apply, map_add, map_smul, map_sub]
    module
  exact oA _ _ _ _ _
noncomputable def d1b (a h : ℝ) (p : Polygon (ℝ × ℝ) (n + 2)) :
    Polygon (ℝ × ℝ) (n + 2) :=
  ⟨fun k => h⁻¹ • (p k - (a, 0))⟩
noncomputable def nrT (ρ : ℝ → ℝ) (a h : ℝ)
    (p : Polygon (ℝ × ℝ) (n + 2)) (u : ℝ) : ℝ × ℝ :=
  (a, 0) + h • cdO ρ (d1b a h p) ((u - a) / h)
private noncomputable def rUJ (a h : ℝ) : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) where
  toFun := fun x => h⁻¹ • (x - (a, 0))
  linear := h⁻¹ • LinearMap.id
  map_vadd' := by intro p v; dsimp; module
theorem admz {a h : ℝ} (hh : 0 < h)
    (p : Polygon (ℝ × ℝ) (n + 2))
    (hp : aq8 p) (h0 : p 0 = (a, 0))
    (hN : p (Fin.last (n + 1)) = (a + h * (n + 1 : ℕ), 0))
    (aa9 : ∀ k, k ≠ 0 → k ≠ Fin.last (n + 1) →
      a < (p k).1 ∧ (p k).1 < a + h * (n + 1 : ℕ)) :
    aq8 (d1b a h p) ∧
      d1b a h p 0 = (0, 0) ∧
      d1b a h p (Fin.last (n + 1)) = (((n + 1 : ℕ) : ℝ), 0) ∧
      ∀ k, k ≠ 0 → k ≠ Fin.last (n + 1) →
        0 < (d1b a h p k).1 ∧
          (d1b a h p k).1 < (n + 1 : ℕ) := by
  have hA : Injective (rUJ a h) := by
    intro x y hxy
    exact sub_left_injective
      (smul_right_injective (ℝ × ℝ) (inv_ne_zero hh.ne') hxy)
  refine ⟨hp.admx (rUJ a h) hA, ?_, ?_, ?_⟩
  · change h⁻¹ • (p 0 - (a, 0)) = (0, 0)
    rw [h0, sub_self, smul_zero]
    rfl
  · change h⁻¹ • (p (Fin.last (n + 1)) - (a, 0)) = _
    rw [hN]
    ext <;> dsimp <;> field_simp <;> ring
  · intro k hk0 hkN
    obtain ⟨hlo, hhi⟩ := aa9 k hk0 hkN
    change 0 < h⁻¹ * ((p k).1 - a) ∧ h⁻¹ * ((p k).1 - a) < (n + 1 : ℕ)
    refine ⟨mul_pos (inv_pos.mpr hh) (sub_pos.mpr hlo), ?_⟩
    calc
      h⁻¹ * ((p k).1 - a) < h⁻¹ * ((a + h * (n + 1 : ℕ)) - a) :=
        mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hh)
      _ = (n + 1 : ℕ) := by field_simp; ring
theorem adlk {a h R : ℝ} (hh : 0 < h)
    (C : ℝ → ℝ × ℝ) (p : Polygon (ℝ × ℝ) (n + 2))
    (ha : a ≤ -R) (hb : R ≤ a + h * (n + 1 : ℕ))
    (htail : ∀ x, R ≤ |x| → C x = (x, 0))
    (bE4 : ∀ k, p k = C (a + h * (k.val : ℝ)))
    (ρ : ℝ → ℝ) (u : ℝ) :
    nrT ρ a h p u =
      aFU ρ (fun i : ℤ => C (a + h * i)) ((u - a) / h) := by
  let A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
    { toFun := fun x => (a, 0) + h • x
      linear := h • LinearMap.id
      map_vadd' := by intro x v; dsimp; module }
  have hfinite (k : Fin (n + 2)) :
      A (bid (d1b a h p) (k.val : ℤ)) =
        C (a + h * (k.val : ℝ)) := by
    rw [g1q]
    change (a, 0) + h • (h⁻¹ • (p k - (a, 0))) = _
    rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul, add_sub_cancel, bE4]
  have agu (i : ℤ) :
      A (bid (d1b a h p) i) = C (a + h * i) := by
    by_cases hi : 0 ≤ i ∧ i ≤ (n + 1 : ℕ)
    · let k : Fin (n + 2) := ⟨i.toNat, (Int.toNat_lt hi.1).mpr (by omega)⟩
      have hk : (k.val : ℤ) = i := Int.toNat_of_nonneg hi.1
      rw [← hk]
      simpa only [Int.cast_natCast] using hfinite k
    · have hR : R ≤ |a + h * (i : ℝ)| := by
        by_cases hi0 : i < 0
        · have hi0' : (i : ℝ) < 0 := by exact_mod_cast hi0
          exact (show R ≤ -(a + h * (i : ℝ)) by nlinarith).trans (neg_le_abs _)
        · have hiN : (n + 1 : ℕ) < i := by omega
          have rUK : ((n + 1 : ℕ) : ℝ) < i := by exact_mod_cast hiN
          exact (show R ≤ a + h * (i : ℝ) by nlinarith).trans (le_abs_self _)
      rw [htail _ hR]
      change (a, 0) + h • bid (d1b a h p) i = _
      rw [show bid (d1b a h p) i = ((i : ℝ), 0) from if_neg hi]
      ext <;> simp
  change A (aFU ρ (bid (d1b a h p))
    ((u - a) / h)) = _
  rw [admy]
  exact congrArg (fun P : ℤ → ℝ × ℝ => aFU ρ P ((u - a) / h)) (funext agu)
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qa E] [Qb ℝ E] {n : ℕ}
  {p : Polygon E (n + 2)}
theorem aq8.rVf
    (hp : aq8 p) (k : Fin (n + 2))
    (hk0 : k ≠ 0) (hkl : k ≠ Fin.last (n + 1))
    (hnot : ¬ bde p k) :
    Ql ℝ
      ![p ((finRotate (n + 2)).symm k) - p k, p (finRotate (n + 2) k) - p k] := by
  obtain ⟨i, j, hik, hjk, hip, hjs, hij⟩ := b8o k hk0 hkl
  have hpk : (finRotate (n + 2)).symm k ≠ k := by
    rw [← hip, ← hik]
    intro h
    have hv := congrArg Fin.val h
    change i.val = i.val + 1 at hv
    omega
  have hsk : finRotate (n + 2) k ≠ k := by
    rw [← hjs, ← hjk]
    intro h
    have hv := congrArg Fin.val h
    change j.val + 1 = j.val at hv
    omega
  have hps : (finRotate (n + 2)).symm k ≠ finRotate (n + 2) k := by
    intro h
    rw [← hip, ← hjs] at h
    have hv := congrArg Fin.val h
    have hk := congrArg Fin.val (hik.trans hjk.symm)
    change i.val = j.val + 1 at hv
    change i.val + 1 = j.val at hk
    omega
  have hinter : segment ℝ (p k) (p ((finRotate (n + 2)).symm k)) ∩
      segment ℝ (p k) (p (finRotate (n + 2) k)) ⊆ {p k} := by
    rintro x ⟨hx, hy⟩
    have hxi : x ∈ p.edgeSet ℝ i.castSucc := by
      rw [aCK, hip, hik, segment_symm]
      exact hx
    have hxj : x ∈ p.edgeSet ℝ j.castSucc := by
      rw [aCK, hjk, hjs]
      exact hy
    have hh := hp.bt3 i j hij ⟨hxi, hxj⟩
    rw [hip, hik, hjk, hjs] at hh
    rcases hh.1 with aeH | hk
    · rcases hh.2 with hk | hnext
      · exact hk
      · exact (hps (hp.aTP (aeH.symm.trans hnext))).elim
    · exact hk
  have adoA := gND
    (fun h => hpk (hp.aTP h))
    (fun h => hsk (hp.aTP h)) hinter
  by_contra hli
  have a7r := (sameRay_or_sameRay_neg_iff_not_linearIndependent.mpr hli).resolve_left adoA
  have hmem : p k ∈ segment ℝ (p ((finRotate (n + 2)).symm k))
      (p (finRotate (n + 2) k)) := by
    apply mem_segment_iff_sameRay.mpr
    simpa only [neg_sub] using sameRay_neg_swap.mpr a7r
  have hT : aBo p k ⊆
      segment ℝ (p ((finRotate (n + 2)).symm k)) (p (finRotate (n + 2) k)) := by
    apply convexHull_min
    · rintro x (rfl | rfl | rfl)
      · exact hmem
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
    · exact convex_segment (𝕜 := ℝ) _ _
  apply hnot
  refine ⟨hk0, hkl, subset_antisymm ?_
    (e6A p k hk0 hkl)⟩
  intro x hx
  rw [(gOk hmem).1]
  exact hT hx.1
theorem adoB
    (p : Polygon E (n + 2)) (k : Fin (n + 2))
    (hk0 : k ≠ 0) (hkl : k ≠ Fin.last (n + 1)) (X : E →ₗ[ℝ] ℝ)
    (hLR : X (p 0) < X (p (Fin.last (n + 1))))
    (hX : ∀ i, i ≠ 0 → i ≠ Fin.last (n + 1) →
      X (p 0) < X (p i) ∧ X (p i) < X (p (Fin.last (n + 1))))
    (j : Fin (n + 2)) (_hjk : j ≠ k) (hjp : j ≠ (finRotate (n + 2)).symm k)
    (hjs : j ≠ finRotate (n + 2) k) (hjT : p j ∈ aBo p k) :
    j ≠ 0 ∧ j ≠ Fin.last (n + 1) := by
  have hleft (i : Fin (n + 2)) (hi : i ≠ 0) : X (p 0) < X (p i) := by
    by_cases hil : i = Fin.last (n + 1)
    · simpa only [hil] using hLR
    · exact (hX i hi hil).1
  have hright (i : Fin (n + 2)) (hi : i ≠ Fin.last (n + 1)) :
      X (p i) < X (p (Fin.last (n + 1))) := by
    by_cases hi0 : i = 0
    · simpa only [hi0] using hLR
    · exact (hX i hi0 hi).2
  constructor
  · intro hj0
    have hp0 : (finRotate (n + 2)).symm k ≠ 0 := fun h => hjp (hj0.trans h.symm)
    have hs0 : finRotate (n + 2) k ≠ 0 := fun h => hjs (hj0.trans h.symm)
    have hT : aBo p k ⊆ {x | X (p 0) < X x} := by
      apply convexHull_min
      · rintro x (rfl | rfl | rfl)
        · exact hleft k hk0
        · exact hleft _ hp0
        · exact hleft _ hs0
      · exact convex_halfSpace_gt (X.isLinearMap_of_compatibleSMul ℝ) _
    have hh := hT hjT
    change X (p 0) < X (p j) at hh
    rw [hj0] at hh
    exact (lt_irrefl _ hh)
  · intro hjl
    have hpl : (finRotate (n + 2)).symm k ≠ Fin.last (n + 1) :=
      fun h => hjp (hjl.trans h.symm)
    have hsl : finRotate (n + 2) k ≠ Fin.last (n + 1) :=
      fun h => hjs (hjl.trans h.symm)
    have hT : aBo p k ⊆ {x | X x < X (p (Fin.last (n + 1)))} := by
      apply convexHull_min
      · rintro x (rfl | rfl | rfl)
        · exact hright k hkl
        · exact hright _ hpl
        · exact hright _ hsl
      · exact convex_halfSpace_lt (X.isLinearMap_of_compatibleSMul ℝ) _
    have hh := hT hjT
    change X (p j) < X (p (Fin.last (n + 1))) at hh
    rw [hjl] at hh
    exact (lt_irrefl _ hh)
theorem aq8.adox
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    (hp : aq8 p) (k : Fin (n + 2))
    (hk0 : k ≠ 0) (hkl : k ≠ Fin.last (n + 1))
    (hnot : ¬ bde p k) (X : E →ₗ[ℝ] ℝ)
    (hLR : X (p 0) < X (p (Fin.last (n + 1))))
    (hX : ∀ i, i ≠ 0 → i ≠ Fin.last (n + 1) →
      X (p 0) < X (p i) ∧ X (p i) < X (p (Fin.last (n + 1)))) :
    ∃ (f : E ≃ᴬ[ℝ] (ℝ × ℝ)) (j : Fin (n + 2)),
      f (p k) = (0, 0) ∧ f (p ((finRotate (n + 2)).symm k)) = (1, 0) ∧
      f (p (finRotate (n + 2) k)) = (0, 1) ∧ j ≠ 0 ∧ j ≠ Fin.last (n + 1) ∧
      j ≠ k ∧ j ≠ (finRotate (n + 2)).symm k ∧ j ≠ finRotate (n + 2) k ∧
      f (p j) ∈ aFX ∧ 0 < (f (p j)).1 ∧ 0 < (f (p j)).2 ∧
      (∀ l, l ≠ k → l ≠ (finRotate (n + 2)).symm k →
        l ≠ finRotate (n + 2) k → f (p l) ∈ aFX →
          (f (p j)).1 + (f (p j)).2 ≤ (f (p l)).1 + (f (p l)).2) ∧
      Disjoint (openSegment ℝ (p k) (p j)) (aul p) := by
  obtain ⟨f, hfk, hfp, hfs⟩ := msH hdim
    (hp.rVf k hk0 hkl hnot)
  obtain ⟨j, hjk, hjp, hjs, hjT, hjx, hjy, hmin, cdN⟩ :=
    hp.adoC k hk0 hkl f hfk hfp hfs hnot
  have hnorm : f '' aBo p k = aFX := by
    have him := f.toAffineEquiv.toAffineMap.image_convexHull
      {p k, p ((finRotate (n + 2)).symm k), p (finRotate (n + 2) k)}
    change f '' aBo p k =
      convexHull ℝ (f '' {p k, p ((finRotate (n + 2)).symm k),
        p (finRotate (n + 2) k)}) at him
    rw [him, image_insert_eq, image_insert_eq, image_singleton, hfk, hfp, hfs,
      ← f3y]
  have nsv : p j ∈ aBo p k := by
    obtain ⟨x, hx, heq⟩ := hnorm.symm ▸ hjT
    exact f.injective heq ▸ hx
  have hint := adoB
    p k hk0 hkl X hLR hX j hjk hjp hjs nsv
  exact ⟨f, j, hfk, hfp, hfs, hint.1, hint.2, hjk, hjp, hjs, hjT, hjx, hjy, hmin, cdN⟩
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set
open scoped ContDiff
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qa E] [Qb ℝ E] {n : ℕ}
noncomputable def bZh (q : Polygon E (n + 2)) (i : Fin (n + 1))
    (t : ℝ) : Polygon E (n + 3) :=
  ⟨Fin.insertNth i.castSucc.succ (AffineMap.lineMap (q i.castSucc) (q i.succ) t) q.vertices⟩
private theorem g1z (i : Fin (n + 1)) :
    i.castSucc.succ ≠ (0 : Fin (n + 3)) ∧
      i.castSucc.succ ≠ Fin.last (n + 2) := by
  constructor <;> intro h
  · have hh := congrArg Fin.val h
    simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_zero] at hh
    omega
  · have hh := congrArg Fin.val h
    simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at hh
    omega
theorem d1a (q : Polygon E (n + 2)) (i : Fin (n + 1)) (t : ℝ) :
    let k := i.castSucc.succ
    let p := bZh q i t
    p k = AffineMap.lineMap (q i.castSucc) (q i.succ) t ∧
      (∀ j : Fin (n + 2), p (k.succAbove j) = q j) ∧ p 0 = q 0 ∧
      p (Fin.last (n + 2)) = q (Fin.last (n + 1)) ∧ bKw p k = q := by
  dsimp only
  have aap : bZh q i t i.castSucc.succ =
      AffineMap.lineMap (q i.castSucc) (q i.succ) t := by
    exact Fin.insertNth_apply_same (α := fun _ => E) i.castSucc.succ _ q.vertices
  have hret (j : Fin (n + 2)) :
      bZh q i t (i.castSucc.succ.succAbove j) = q j :=
    Fin.insertNth_apply_succAbove (α := fun _ => E) i.castSucc.succ _ q.vertices j
  refine ⟨aap, hret, ?_, ?_, ?_⟩
  · simpa only [Fin.succAbove_ne_zero_zero (g1z i).1] using hret 0
  · simpa only [Fin.succAbove_ne_last_last (g1z i).2] using
      hret (Fin.last (n + 1))
  · exact congrArg Polygon.mk (funext hret)
theorem rUR (p : Polygon E (n + 3))
    (i : Fin (n + 1)) (t : ℝ)
    (ht : p i.castSucc.succ =
      AffineMap.lineMap (p (i.castSucc.succ.succAbove i.castSucc))
        (p (i.castSucc.succ.succAbove i.succ)) t) :
    bZh (bKw p i.castSucc.succ) i t = p := by
  exact congrArg Polygon.mk (Fin.insertNth_eq_iff.mpr ⟨ht.symm, rfl⟩)
private theorem g1A (i : Fin (n + 1)) (j : Fin (n + 2)) :
    (i.castSucc.succ.succAbove j).val =
      if j.val < i.val + 1 then j.val else j.val + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> rfl
private theorem rVu (i : Fin (n + 1)) :
    i.castSucc.succ.succAbove i.castSucc = i.castSucc.castSucc ∧
      i.castSucc.succ.succAbove i.succ = i.succ.succ ∧
      i.succ.castSucc = i.castSucc.succ ∧
      i.castSucc.succ.succAbove i.castSucc = (finRotate (n + 3)).symm i.castSucc.succ ∧
      i.castSucc.succ.succAbove i.succ = finRotate (n + 3) i.castSucc.succ := by
  have hleft : i.castSucc.succ.succAbove i.castSucc = i.castSucc.castSucc := by
    apply Fin.ext
    simp only [g1A, Fin.val_castSucc, Nat.lt_add_one, if_pos]
  have hright : i.castSucc.succ.succAbove i.succ = i.succ.succ := by
    apply Fin.ext
    simp only [g1A, Fin.val_succ, lt_self_iff_false, if_false]
  have hmid : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
  refine ⟨hleft, hright, hmid, ?_, ?_⟩
  · rw [hleft]
    apply (finRotate (n + 3)).injective
    rw [Equiv.apply_symm_apply]
    exact finRotate_of_lt i.castSucc.isLt
  · rw [hright, ← hmid]
    exact (finRotate_of_lt i.succ.isLt).symm
theorem adnb (q : Polygon E (n + 2)) (i : Fin (n + 1))
    (t : ℝ) (ht : t ∈ Icc 0 1) :
    aul (bZh q i t) = aul q := by
  obtain ⟨aap, hret, _, _, ftz⟩ := d1a q i t
  obtain ⟨_, _, _, hpred, hsucc⟩ := rVu i
  have aQu : bZh q i t i.castSucc.succ ∈
      segment ℝ (bZh q i t ((finRotate (n + 3)).symm i.castSucc.succ))
        (bZh q i t (finRotate (n + 3) i.castSucc.succ)) := by
    rw [aap, ← hpred, ← hsucc, hret, hret]
    exact lineMap_mem_segment ℝ _ _ ht
  have hh := rUW (bZh q i t)
    i.castSucc.succ (g1z i).1 (g1z i).2 aQu
  rw [ftz] at hh
  exact hh.symm
private theorem ado2 (i : Fin (n + 1)) (a : Fin (n + 2))
    (ha0 : a ≠ i.castSucc) (ha1 : a ≠ i.succ) :
    ∃ j : Fin (n + 1), j ≠ i ∧
      i.castSucc.succ.succAbove j.castSucc = a.castSucc ∧
      i.castSucc.succ.succAbove j.succ = a.succ := by
  have cGU : a.val ≠ i.val := fun h => ha0 (Fin.ext h)
  have hne1 : a.val ≠ i.val + 1 := fun h => ha1 (Fin.ext h)
  by_cases ha : a.val < i.val
  · let j : Fin (n + 1) := ⟨a.val, by omega⟩
    refine ⟨j, fun h => cGU (congrArg Fin.val h), ?_, ?_⟩
    · apply Fin.ext
      simp only [g1A, Fin.val_castSucc]
      change (if a.val < i.val + 1 then a.val else a.val + 1) = a.val
      rw [if_pos (by omega)]
    · apply Fin.ext
      simp only [g1A, Fin.val_succ]
      change (if a.val + 1 < i.val + 1 then a.val + 1 else a.val + 1 + 1) = a.val + 1
      rw [if_pos (by omega)]
  · let j : Fin (n + 1) := ⟨a.val - 1, by omega⟩
    refine ⟨j, ?_, ?_, ?_⟩
    · intro h
      have hv := congrArg Fin.val h
      change a.val - 1 = i.val at hv
      omega
    · apply Fin.ext
      simp only [g1A, Fin.val_castSucc]
      change (if a.val - 1 < i.val + 1 then a.val - 1 else a.val - 1 + 1) = a.val
      rw [if_neg (by omega)]
      omega
    · apply Fin.ext
      simp only [g1A, Fin.val_succ]
      change (if a.val - 1 + 1 < i.val + 1 then a.val - 1 + 1 else
        a.val - 1 + 1 + 1) = a.val + 1
      rw [if_neg (by omega)]
      omega
theorem aq8.adm9 {q : Polygon E (n + 2)}
    (hq : aq8 q) (i : Fin (n + 1)) (t : ℝ) (ht : t ∈ Ioo 0 1) :
    aq8 (bZh q i t) := by
  let p := bZh q i t
  let a := q i.castSucc
  let b := q i.succ
  let x := AffineMap.lineMap a b t
  obtain ⟨aap, hret, _, _, _⟩ := d1a q i t
  obtain ⟨iVb, hidx1, nsI, _, _⟩ := rVu i
  have hab : a ≠ b := hq.kyc i
  have hx : x ∈ openSegment ℝ a b := lineMap_mem_openSegment ℝ _ _ ht
  have aPP : x ∈ segment ℝ a b := openSegment_subset_segment ℝ a b hx
  have hxa : x ≠ a := fun h => hab (left_mem_openSegment_iff.mp (h ▸ hx))
  have hxb : x ≠ b := fun h => hab (right_mem_openSegment_iff.mp (h ▸ hx))
  have hxq (j : Fin (n + 2)) : x ≠ q j := by
    intro hh
    have he : q j ∈ q.edgeSet ℝ i.castSucc := by
      rw [aCK, ← hh]
      exact aPP
    rcases (hq.aVV j i).mp he with hj | hj
    · exact hxa (hh.trans (congrArg q.vertices hj))
    · exact hxb (hh.trans (congrArg q.vertices hj))
  have bMK : Function.Injective p := by
    intro j l hh
    rcases Fin.eq_self_or_eq_succAbove i.castSucc.succ j with rfl | ⟨j, rfl⟩
    · rcases Fin.eq_self_or_eq_succAbove i.castSucc.succ l with rfl | ⟨l, rfl⟩
      · rfl
      · exact (hxq l (by simpa only [p, aap, hret] using hh)).elim
    · rcases Fin.eq_self_or_eq_succAbove i.castSucc.succ l with rfl | ⟨l, rfl⟩
      · exact (hxq j (by simpa only [p, aap, hret] using hh.symm)).elim
      · apply congrArg i.castSucc.succ.succAbove
        apply hq.aTP
        simpa only [p, hret] using hh
  have hpa : p i.castSucc.castSucc = a := by rw [← iVb]; exact hret i.castSucc
  have hpb : p i.succ.succ = b := by rw [← hidx1]; exact hret i.succ
  have hpk : p i.castSucc.succ = x := aap
  have hpl : p.edgeSet ℝ i.castSucc.castSucc = segment ℝ a x := by
    rw [aCK, hpa, hpk]
  have hpr : p.edgeSet ℝ i.succ.castSucc = segment ℝ x b := by
    rw [aCK, nsI, hpk, hpb]
  have aqU (j : Fin (n + 2)) (hj0 : j ≠ i.castSucc) (hj1 : j ≠ i.succ) :
      ∃ l : Fin (n + 1), l ≠ i ∧ p j.castSucc = q l.castSucc ∧ p j.succ = q l.succ := by
    obtain ⟨l, hli, hl0, hl1⟩ := ado2 i j hj0 hj1
    refine ⟨l, hli, ?_, ?_⟩
    · rw [← hl0]; exact hret l.castSucc
    · rw [← hl1]; exact hret l.succ
  let L : ℝ →ᵃ[ℝ] E := AffineMap.lineMap a b
  have hL0 : L 0 = a := AffineMap.lineMap_apply_zero _ _
  have hL1 : L 1 = b := AffineMap.lineMap_apply_one _ _
  have c3W : Function.Injective L := AffineMap.lineMap_injective ℝ hab
  have hleft : segment ℝ a x = L '' Icc 0 t := by
    rw [← segment_eq_Icc ht.1.le, image_segment, hL0]
  have hright : segment ℝ x b = L '' Icc t 1 := by
    rw [← segment_eq_Icc ht.2.le, image_segment, hL1]
  have hbn : b ∉ segment ℝ a x := by
    rw [hleft]
    rintro ⟨s, hs, heq⟩
    have hs1 := c3W (heq.trans hL1.symm)
    exact (not_le_of_gt ht.2) (hs1 ▸ hs.2)
  have han : a ∉ segment ℝ x b := by
    rw [hright]
    rintro ⟨s, hs, heq⟩
    have hs0 := c3W (heq.trans hL0.symm)
    exact (not_le_of_gt ht.1) (hs0 ▸ hs.1)
  have lhc : segment ℝ a x ⊆ segment ℝ a b :=
    (convex_segment (𝕜 := ℝ) a b).segment_subset (left_mem_segment ℝ a b) aPP
  have lhd : segment ℝ x b ⊆ segment ℝ a b :=
    (convex_segment (𝕜 := ℝ) a b).segment_subset aPP (right_mem_segment ℝ a b)
  have rVv (j : Fin (n + 2)) (hj0 : j ≠ i.castSucc) (hj1 : j ≠ i.succ) :
      p.edgeSet ℝ i.castSucc.castSucc ∩ p.edgeSet ℝ j.castSucc ⊆
        {p i.castSucc.castSucc, p i.castSucc.succ} ∩ {p j.castSucc, p j.succ} := by
    obtain ⟨l, hli, hl0, hl1⟩ := aqU j hj0 hj1
    rw [hpl, aCK, hpa, hpk, hl0, hl1]
    rintro z ⟨hz, hzl⟩
    have hh := hq.bt3 i l hli.symm
      ⟨(aCK q i).symm ▸ lhc hz,
        (aCK q l).symm ▸ hzl⟩
    have he : z = a ∨ z = b := hh.1
    have hza : z = a := he.resolve_right (fun heq => hbn (heq ▸ hz))
    exact ⟨Or.inl hza, hh.2⟩
  have rVw (j : Fin (n + 2)) (hj0 : j ≠ i.castSucc) (hj1 : j ≠ i.succ) :
      p.edgeSet ℝ i.succ.castSucc ∩ p.edgeSet ℝ j.castSucc ⊆
        {p i.succ.castSucc, p i.succ.succ} ∩ {p j.castSucc, p j.succ} := by
    obtain ⟨l, hli, hl0, hl1⟩ := aqU j hj0 hj1
    rw [hpr, aCK, nsI, hpk, hpb, hl0, hl1]
    rintro z ⟨hz, hzl⟩
    have hh := hq.bt3 i l hli.symm
      ⟨(aCK q i).symm ▸ lhd hz,
        (aCK q l).symm ▸ hzl⟩
    have he : z = a ∨ z = b := hh.1
    have hzb : z = b := he.resolve_left (fun heq => han (heq ▸ hz))
    exact ⟨Or.inr hzb, hh.2⟩
  have hsplit : p.edgeSet ℝ i.castSucc.castSucc ∩ p.edgeSet ℝ i.succ.castSucc ⊆
      {p i.castSucc.castSucc, p i.castSucc.succ} ∩ {p i.succ.castSucc, p i.succ.succ} := by
    rw [hpl, hpr, hpa, hpk, nsI, hpk, hpb, segment_symm ℝ a x]
    rw [(gOk aPP).2]
    intro z hz
    exact ⟨Or.inr hz, Or.inl hz⟩
  refine ⟨bMK, ?_⟩
  intro j l hjl
  by_cases hj0 : j = i.castSucc
  · subst j
    by_cases hl1 : l = i.succ
    · subst l; exact hsplit
    · exact rVv l hjl.symm hl1
  · by_cases hj1 : j = i.succ
    · subst j
      by_cases hl0 : l = i.castSucc
      · subst l
        intro z hz
        have hh := hsplit ⟨hz.2, hz.1⟩
        exact ⟨hh.2, hh.1⟩
      · exact rVw l hl0 hjl.symm
    · by_cases hl0 : l = i.castSucc
      · subst l
        intro z hz
        have hh := rVv j hj0 hj1 ⟨hz.2, hz.1⟩
        exact ⟨hh.2, hh.1⟩
      · by_cases hl1 : l = i.succ
        · subst l
          intro z hz
          have hh := rVw j hj0 hj1 ⟨hz.2, hz.1⟩
          exact ⟨hh.2, hh.1⟩
        · obtain ⟨a', _, ha0, ha1⟩ := aqU j hj0 hj1
          obtain ⟨b', _, hb0, hb1⟩ := aqU l hl0 hl1
          have hab' : a' ≠ b' := by
            intro heq
            apply hjl
            apply Fin.castSucc_injective (n + 2)
            apply bMK
            rw [ha0, hb0, heq]
          rw [aCK, aCK, ha0, ha1, hb0, hb1,
            ← aCK q a', ← aCK q b']
          exact hq.bt3 a' b' hab'
theorem adm8 {W : Type*}
    [Qa W] [Qb ℝ W] {s : ℕ∞ω}
    {q : W → Polygon E (n + 2)} {t : W → ℝ} (i : Fin (n + 1)) (j : Fin (n + 3))
    (hq : ∀ a, Qq ℝ s (fun z => q z a)) (ht : Qq ℝ s t) :
    Qq ℝ s (fun z => bZh (q z) i (t z) j) := by
  rcases Fin.eq_self_or_eq_succAbove i.castSucc.succ j with rfl | ⟨a, rfl⟩
  · have heq (z : W) := (d1a (q z) i (t z)).1
    simp_rw [heq, AffineMap.lineMap_apply_module]
    exact ((contDiff_const.sub ht).smul (hq i.castSucc)).add (ht.smul (hq i.succ))
  · have heq (z : W) := (d1a (q z) i (t z)).2.1 a
    simp_rw [heq]
    exact hq a
theorem adna (q : Polygon E (n + 2))
    (i : Fin (n + 1)) (t : ℝ) (ht : t ∈ Ioo 0 1) (X : E →ₗ[ℝ] ℝ)
    (hLR : X (q 0) < X (q (Fin.last (n + 1))))
    (hX : ∀ j, j ≠ 0 → j ≠ Fin.last (n + 1) →
      X (q 0) < X (q j) ∧ X (q j) < X (q (Fin.last (n + 1)))) :
    ∀ h, h ≠ 0 → h ≠ Fin.last (n + 2) →
      X (bZh q i t 0) < X (bZh q i t h) ∧
      X (bZh q i t h) < X (bZh q i t (Fin.last (n + 2))) := by
  obtain ⟨aap, hret, hzero, hlast, _⟩ := d1a q i t
  have rVx : i.castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last i
  have rVy : i.succ ≠ 0 := Fin.succ_ne_zero i
  have ha : X (q 0) ≤ X (q i.castSucc) ∧ X (q i.castSucc) < X (q (Fin.last (n + 1))) := by
    by_cases h : i.castSucc = 0
    · rw [h]
      exact ⟨le_rfl, hLR⟩
    · exact ⟨(hX _ h rVx).1.le, (hX _ h rVx).2⟩
  have hb : X (q 0) < X (q i.succ) ∧ X (q i.succ) ≤ X (q (Fin.last (n + 1))) := by
    by_cases h : i.succ = Fin.last (n + 1)
    · rw [h]
      exact ⟨hLR, le_rfl⟩
    · exact ⟨(hX _ rVy h).1, (hX _ rVy h).2.le⟩
  intro h hh0 hhl
  rw [hzero, hlast]
  rcases Fin.eq_self_or_eq_succAbove i.castSucc.succ h with rfl | ⟨a, rfl⟩
  · rw [aap, AffineMap.lineMap_apply_module, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
    have ht' : 0 < 1 - t := sub_pos.mpr ht.2
    constructor
    · nlinarith [mul_nonneg ht'.le (sub_nonneg.mpr ha.1),
        mul_pos ht.1 (sub_pos.mpr hb.1)]
    · nlinarith [mul_pos ht' (sub_pos.mpr ha.2),
        mul_nonneg ht.1.le (sub_nonneg.mpr hb.2)]
  · rw [hret]
    apply hX
    · intro h
      apply hh0
      rw [h, Fin.succAbove_ne_zero_zero (g1z i).1]
    · intro h
      apply hhl
      rw [h, Fin.succAbove_ne_last_last (g1z i).2]
end PoincareMT.M25.abJ
end
section
set_option autoImplicit true
open Poincare.Manifold.kG.Plane
local macro "hr.crosscut_intersects_continuous_of_cyclic_order" : term =>
  `($(Lean.mkIdent `PoincareMT.M25.abJ.amq.crosscut_intersects_continuous_of_cyclic_order) $(Lean.mkIdent `hr))
set_option autoImplicit false
open Set
namespace PoincareMT.M25.abJ
private theorem i7r (b : Fin 2) : b = 0 ∨ b = 1 := by
  have hb : b.val = 0 ∨ b.val = 1 := by omega
  exact hb.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
private theorem adpE {m : ℕ} (heven : Even m) (aCV : 4 ≤ m)
    (σ : Fin m ≃ Fin m) :
    ∃ h : ℕ, 2 ≤ h ∧ ∃ ι : Fin h × Fin 2 ≃ Fin m,
      (∀ a b, (σ.symm (ι (a, b))).val = b.val + 2 * a.val) ∧
      ∃ M : Fin m → Fin m, Function.Involutive M ∧ (∀ i, M i ≠ i) ∧
        (∀ a b, M (ι (a, b)) = ι (a, Equiv.swap 0 1 b)) ∧
        (∀ i j, j ≠ i → j ≠ M i → (ι.symm i).1 ≠ (ι.symm j).1) := by
  obtain ⟨h, hh⟩ := heven
  have hm : m = h * 2 := by omega
  clear hh
  subst m
  let ι : Fin h × Fin 2 ≃ Fin (h * 2) := finProdFinEquiv.trans σ
  let S : Fin h × Fin 2 ≃ Fin h × Fin 2 :=
    Equiv.prodCongr (Equiv.refl (Fin h)) (Equiv.swap 0 1)
  let M : Fin (h * 2) → Fin (h * 2) := fun i => ι (S (ι.symm i))
  have jU (a : Fin h) (b : Fin 2) :
      (σ.symm (ι (a, b))).val = b.val + 2 * a.val := by
    change (σ.symm (σ (finProdFinEquiv (a, b)))).val = _
    rw [σ.symm_apply_apply]
    rfl
  have hS (x : Fin h × Fin 2) : S (S x) = x := by
    obtain ⟨a, b⟩ := x
    change (a, Equiv.swap 0 1 (Equiv.swap 0 1 b)) = (a, b)
    rw [Equiv.swap_apply_self]
  have hM : Function.Involutive M := by
    intro i
    dsimp only [M]
    rw [ι.symm_apply_apply, hS, ι.apply_symm_apply]
  have avi (a : Fin h) (b : Fin 2) : M (ι (a, b)) = ι (a, Equiv.swap 0 1 b) := by
    dsimp only [M]
    rw [ι.symm_apply_apply]
    rfl
  have hne (i : Fin (h * 2)) : M i ≠ i := by
    intro heq
    have heq' : S (ι.symm i) = ι.symm i :=
      ι.injective (heq.trans (ι.apply_symm_apply i).symm)
    have hb := congrArg Prod.snd heq'
    change Equiv.swap 0 1 (ι.symm i).2 = (ι.symm i).2 at hb
    rcases i7r (ι.symm i).2 with h0 | h1
    · rw [h0, Equiv.swap_apply_left] at hb
      have := congrArg Fin.val hb
      omega
    · rw [h1, Equiv.swap_apply_right] at hb
      have := congrArg Fin.val hb
      omega
  refine ⟨h, by omega, ι, jU, M, hM, hne, avi, ?_⟩
  intro i j hji hjM heq
  obtain ⟨⟨a, b⟩, rfl⟩ := ι.surjective i
  obtain ⟨⟨a', b'⟩, rfl⟩ := ι.surjective j
  simp only [ι.symm_apply_apply] at heq
  change a = a' at heq
  subst a'
  rcases i7r b with rfl | rfl <;> rcases i7r b' with rfl | rfl
  · exact hji rfl
  · exact hjM (by simpa only [Equiv.swap_apply_left] using (avi a 0).symm)
  · exact hjM (by simpa only [Equiv.swap_apply_right] using (avi a 1).symm)
  · exact hji rfl
private theorem rVE {h m : ℕ} (σ : Fin m ≃ Fin m)
    (ι : Fin h × Fin 2 ≃ Fin m)
    (jU : ∀ a b, (σ.symm (ι (a, b))).val = b.val + 2 * a.val)
    (M : Fin m → Fin m)
    (avi : ∀ a b, M (ι (a, b)) = ι (a, Equiv.swap 0 1 b)) (i : Fin m) :
    min (σ.symm i).val (σ.symm (M i)).val = 2 * (ι.symm i).1.val ∧
      max (σ.symm i).val (σ.symm (M i)).val = 2 * (ι.symm i).1.val + 1 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := ι.surjective i
  rw [avi]
  simp only [ι.symm_apply_apply]
  rcases i7r b with rfl | rfl
  · simp only [Equiv.swap_apply_left, jU, Fin.val_zero, Fin.val_one, zero_add]
    omega
  · simp only [Equiv.swap_apply_right, jU, Fin.val_zero, Fin.val_one, zero_add]
    omega
private theorem adpF {h m : ℕ} (σ : Fin m ≃ Fin m)
    (ι : Fin h × Fin 2 ≃ Fin m)
    (jU : ∀ a b, (σ.symm (ι (a, b))).val = b.val + 2 * a.val)
    (M : Fin m → Fin m)
    (avi : ∀ a b, M (ι (a, b)) = ι (a, Equiv.swap 0 1 b))
    (i j : Fin m) (hne : (ι.symm i).1 ≠ (ι.symm j).1) :
    max (σ.symm i).val (σ.symm (M i)).val <
        min (σ.symm j).val (σ.symm (M j)).val ∨
      max (σ.symm j).val (σ.symm (M j)).val <
        min (σ.symm i).val (σ.symm (M i)).val := by
  obtain ⟨lJb, adpG⟩ := rVE σ ι jU M avi i
  obtain ⟨fTV, mxL⟩ := rVE σ ι jU M avi j
  rw [lJb, adpG, fTV, mxL]
  have e3G : (ι.symm i).1.val ≠ (ι.symm j).1.val := fun heq => hne (Fin.ext heq)
  omega
variable {E : Type*} [Qa E] [Qb ℝ E]
private theorem adpH {n m h : ℕ} (p : Polygon E (n + 2))
    (c : Fin m ↪ Fin (n + 2)) (σ : Fin m ≃ Fin m)
    (hσ : Qr (fun j => (c (σ j)).val)) (ι : Fin h × Fin 2 ≃ Fin m)
    (jU : ∀ a b, (σ.symm (ι (a, b))).val = b.val + 2 * a.val)
    (M : Fin m → Fin m)
    (avi : ∀ a b, M (ι (a, b)) = ι (a, Equiv.swap 0 1 b))
    (S : Set E)
    (o8 : ∀ j : Fin (m + 1), ¬ Even j.val →
      anj p '' aEI c σ j ⊆ S) (i : Fin m) :
    anj p '' Ioo
      (min ((c i).val : ℝ) ((c (M i)).val : ℝ))
      (max ((c i).val : ℝ) ((c (M i)).val : ℝ)) ⊆ S := by
  have hpair (a : Fin h) : anj p ''
      Ioo ((c (ι (a, 0))).val : ℝ) ((c (ι (a, 1))).val : ℝ) ⊆ S := by
    let lo := σ.symm (ι (a, 0))
    let hi := σ.symm (ι (a, 1))
    have hlo : lo.val = 2 * a.val := by
      simpa only [lo, Fin.val_zero, zero_add] using jU a 0
    have hhi : hi.val = 1 + 2 * a.val := by simpa only [hi, Fin.val_one] using jU a 1
    have hpos : 0 < hi.val := by omega
    have hpred : (⟨hi.val - 1, by omega⟩ : Fin m) = lo := by
      apply Fin.ext
      change hi.val - 1 = lo.val
      omega
    have hset : aEI c σ hi.castSucc =
        Ioo ((c (ι (a, 0))).val : ℝ) ((c (ι (a, 1))).val : ℝ) := by
      simp only [aEI, Fin.val_castSucc, dif_pos hpos, dif_pos hi.isLt]
      rw [hpred]
      simp only [lo, hi, σ.apply_symm_apply, Ioi_inter_Iio]
    rw [← hset]
    apply o8
    rw [Fin.val_castSucc, hhi, Nat.even_iff]
    omega
  obtain ⟨⟨a, b⟩, rfl⟩ := ι.surjective i
  have hlt : (c (ι (a, 0))).val < (c (ι (a, 1))).val := by
    simpa only [σ.apply_symm_apply] using hσ (show
      σ.symm (ι (a, 0)) < σ.symm (ι (a, 1)) from by
      simp only [Fin.lt_def, jU, Fin.val_zero, Fin.val_one]
      omega)
  have hle : ((c (ι (a, 0))).val : ℝ) ≤ ((c (ι (a, 1))).val : ℝ) := by
    exact_mod_cast hlt.le
  rcases i7r b with rfl | rfl
  · simpa only [avi, Equiv.swap_apply_left, min_eq_left hle, max_eq_right hle] using
      hpair a
  · simpa only [avi, Equiv.swap_apply_right, min_eq_right hle, max_eq_left hle] using
      hpair a
private theorem adpI {n k : ℕ} (p : Polygon E (n + 2))
    (q : Polygon E (k + 2)) (a b : Fin (n + 2))
    (hk : k + 1 = Nat.dist a.val b.val)
    (u7 : ∀ t ∈ Icc (0 : ℝ) (k + 1 : ℕ), anj q t =
      anj p (if a < b then (a.val : ℝ) + t else (a.val : ℝ) - t))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    anj q (((k + 1 : ℕ) : ℝ) * t) =
      anj p (AffineMap.lineMap (a.val : ℝ) (b.val : ℝ) t) := by
  have hk0 : (0 : ℝ) ≤ (k + 1 : ℕ) := Nat.cast_nonneg _
  rw [u7 _ ⟨mul_nonneg hk0 ht.1, (mul_le_mul_of_nonneg_left ht.2 hk0).trans_eq
    (mul_one _)⟩]
  congr 1
  rw [AffineMap.lineMap_apply_ring]
  by_cases hab : a < b
  · rw [if_pos hab]
    have hnat : a.val + (k + 1) = b.val := by
      rw [Nat.dist_eq_sub_of_le hab.le] at hk
      omega
    have hreal : (a.val : ℝ) + (k + 1 : ℕ) = b.val := by exact_mod_cast hnat
    rw [← hreal]
    ring
  · rw [if_neg hab]
    have hnat : b.val + (k + 1) = a.val := by
      rw [Nat.dist_eq_sub_of_le_right (le_of_not_gt hab)] at hk
      omega
    have hreal : (b.val : ℝ) + (k + 1 : ℕ) = a.val := by exact_mod_cast hnat
    rw [← hreal]
    ring
variable [FiniteDimensional ℝ E]
theorem aq8.adpb {n m : ℕ}
    {p : Polygon E (n + 2)} {r : Polygon E m}
    (hp : aq8 p) (hr : amq r)
    (hdim : Module.finrank ℝ E = 2) (c : Fin m ↪ Fin (n + 2))
    (hc : ∀ i, r i = p (c i))
    (hint : ∀ i, c i ≠ 0 ∧ c i ≠ Fin.last (n + 1))
    (kS : r.boundary ℝ ∩ aul p = range r)
    (fO : p 0 ∈ aHy r)
    (hlast : p (Fin.last (n + 1)) ∈ aHy r)
    (mD : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∃ W A B : Set E,
      IsOpen W ∧ r i ∈ W ∧ IsPreconnected A ∧ IsPreconnected B ∧
      A ∪ B = W \ r.boundary ℝ ∧
      (∀ u ∈ Ioo 0 ε, AffineMap.lineMap (r i)
        (p ((finRotate (n + 2)).symm (c i))) u ∈ A) ∧
      (∀ u ∈ Ioo 0 ε, AffineMap.lineMap (r i)
        (p (finRotate (n + 2) (c i))) u ∈ B)) :
    ∃ M : Fin m → Fin m,
      let T := fun i => anj p '' Icc
        (min ((c i).val : ℝ) ((c (M i)).val : ℝ))
        (max ((c i).val : ℝ) ((c (M i)).val : ℝ))
      let S := fun i => anj p '' Ioo
        (min ((c i).val : ℝ) ((c (M i)).val : ℝ))
        (max ((c i).val : ℝ) ((c (M i)).val : ℝ))
      let γ := fun (i : Fin m) (t : ℝ) => anj p
        (AffineMap.lineMap ((c i).val : ℝ) ((c (M i)).val : ℝ) t)
      fzS M ∧ Even m ∧ 4 ≤ m ∧
      (∀ i, S i ⊆ awZ r ∧ T i ∩ r.boundary ℝ = {r i, r (M i)}) ∧
      (∀ i, ∃ k : ℕ, ∃ q : Polygon E (k + 2),
        k + 1 = Nat.dist (c i).val (c (M i)).val ∧ aq8 q ∧
        q 0 = r i ∧ q (Fin.last (k + 1)) = r (M i) ∧
        (∀ j : Fin (k + 2), q j = anj p
          (if c i < c (M i) then ((c i).val : ℝ) + j.val else ((c i).val : ℝ) - j.val)) ∧
        aul q = T i ∧
        aul q \ {r i, r (M i)} = S i ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          anj q (((k + 1 : ℕ) : ℝ) * t) = γ i t)) ∧
      (∀ i j, j ≠ i → j ≠ M i → Disjoint (T i) (T j)) ∧
      (∀ i, T (M i) = T i ∧ S (M i) = S i) ∧
      (∀ i t, γ (M i) t = γ i (1 - t)) := by
  classical
  obtain ⟨σ, hσ, heven, aCV, _, _, _, o8, _, _, _⟩ :=
    hp.adoa hr hdim c hc hint kS fO hlast mD
  obtain ⟨h, _, ι, jU, M, hM, hne, avi, nsN⟩ :=
    adpE heven aCV σ
  let T := fun i => anj p '' Icc
    (min ((c i).val : ℝ) ((c (M i)).val : ℝ))
    (max ((c i).val : ℝ) ((c (M i)).val : ℝ))
  let S := fun i => anj p '' Ioo
    (min ((c i).val : ℝ) ((c (M i)).val : ℝ))
    (max ((c i).val : ℝ) ((c (M i)).val : ℝ))
  let γ := fun (i : Fin m) (t : ℝ) => anj p
    (AffineMap.lineMap ((c i).val : ℝ) ((c (M i)).val : ℝ) t)
  have hopen (i : Fin m) : S i ⊆ awZ r :=
    adpH p c σ hσ ι jU M avi (awZ r)
      (fun j hj => (o8 j).2.2.2.2.2 hj) i
  have hci (i : Fin m) : c i ≠ c (M i) := fun hh => hne i (c.injective hh).symm
  have hq (i : Fin m) : ∃ k : ℕ, ∃ q : Polygon E (k + 2),
      k + 1 = Nat.dist (c i).val (c (M i)).val ∧ aq8 q ∧
      q 0 = r i ∧ q (Fin.last (k + 1)) = r (M i) ∧
      (∀ j : Fin (k + 2), q j = anj p
        (if c i < c (M i) then ((c i).val : ℝ) + j.val else ((c i).val : ℝ) - j.val)) ∧
      aul q = T i ∧ aul q \ {r i, r (M i)} = S i ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        anj q (((k + 1 : ℕ) : ℝ) * t) = γ i t) := by
    obtain ⟨k, q, hk, hs, hq0, hq1, hv, ht, hB, hS⟩ :=
      hp.nso (c i) (c (M i)) (hci i)
    refine ⟨k, q, hk, hs, hq0.trans (hc i).symm, hq1.trans (hc (M i)).symm,
      hv, hB, ?_, ?_⟩
    · simpa only [← hc i, ← hc (M i)] using hS
    · exact fun t ht' => adpI p q (c i) (c (M i)) hk ht t ht'
  have bcq (i : Fin m) : T i ∩ r.boundary ℝ = {r i, r (M i)} := by
    obtain ⟨k, q, _, _, _, _, _, hB, hS, _⟩ := hq i
    apply Set.Subset.antisymm
    · intro x hx
      by_contra hn
      have hxS : x ∈ S i := hS ▸ ⟨hB.symm ▸ hx.1, hn⟩
      exact (hopen i hxS).1 hx.2
    · rintro x (rfl | rfl)
      · refine ⟨⟨(c i).val, ⟨min_le_left _ _, le_max_left _ _⟩, ?_⟩,
          cDn r i⟩
        exact (bsb p (c i)).trans (hc i).symm
      · refine ⟨⟨(c (M i)).val, ⟨min_le_right _ _, le_max_right _ _⟩, ?_⟩,
          cDn r (M i)⟩
        exact (bsb p (c (M i))).trans (hc (M i)).symm
  have hindex (i : Fin (n + 2)) : (i.val : ℝ) ∈ Icc (0 : ℝ) (n + 1 : ℕ) :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast (show i.val ≤ n + 1 from by omega)⟩
  have hdom (i : Fin m) {t : ℝ}
      (ht : t ∈ Icc (min ((c i).val : ℝ) ((c (M i)).val : ℝ))
        (max ((c i).val : ℝ) ((c (M i)).val : ℝ))) :
      t ∈ Icc (0 : ℝ) (n + 1 : ℕ) :=
    ⟨(le_min (hindex (c i)).1 (hindex (c (M i))).1).trans ht.1,
      ht.2.trans (max_le (hindex (c i)).2 (hindex (c (M i))).2)⟩
  have horder (i j : Fin m)
      (hs : max (σ.symm i).val (σ.symm (M i)).val <
        min (σ.symm j).val (σ.symm (M j)).val) :
      max ((c i).val : ℝ) ((c (M i)).val : ℝ) <
        min ((c j).val : ℝ) ((c (M j)).val : ℝ) := by
    have hlt (a b : Fin m) (hab : (σ.symm a).val < (σ.symm b).val) :
        ((c a).val : ℝ) < ((c b).val : ℝ) := by
      exact_mod_cast (show (c a).val < (c b).val from by
        simpa only [σ.apply_symm_apply] using hσ hab)
    exact max_lt_iff.mpr ⟨lt_min (hlt i j (by omega)) (hlt i (M j) (by omega)),
      lt_min (hlt (M i) j (by omega)) (hlt (M i) (M j) (by omega))⟩
  have hdis (i j : Fin m) (hji : j ≠ i) (hjM : j ≠ M i) : Disjoint (T i) (T j) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    have huv := hp.dGH (hdom i hu) (hdom j hv) hvu.symm
    subst v
    rcases adpF σ ι jU M avi i j (nsN i j hji hjM) with hs | hs
    · have ho := horder i j hs
      exact (not_lt_of_ge (hv.1.trans hu.2)) ho
    · have ho := horder j i hs
      exact (not_lt_of_ge (hu.1.trans hv.2)) ho
  have aak (i : Fin m) : γ i '' Ioo (0 : ℝ) 1 ⊆ S i := by
    rintro x ⟨t, ht, rfl⟩
    refine ⟨AffineMap.lineMap ((c i).val : ℝ) ((c (M i)).val : ℝ) t, ?_, rfl⟩
    have hv : (c i).val ≠ (c (M i)).val := fun hh => hci i (Fin.ext hh)
    have hrne : ((c i).val : ℝ) ≠ ((c (M i)).val : ℝ) := by exact_mod_cast hv
    rcases lt_or_gt_of_ne hrne with hab | hba
    · simp only [min_eq_left hab.le, max_eq_right hab.le, mem_Ioo,
        AffineMap.lineMap_apply_ring]
      constructor <;> nlinarith [mul_pos (sub_pos.mpr hab) ht.1,
        mul_pos (sub_pos.mpr hab) (sub_pos.mpr ht.2)]
    · simp only [min_eq_right hba.le, max_eq_left hba.le, mem_Ioo,
        AffineMap.lineMap_apply_ring]
      constructor <;> nlinarith [mul_pos (sub_pos.mpr hba) ht.1,
        mul_pos (sub_pos.mpr hba) (sub_pos.mpr ht.2)]
  have hΓ : Qi (anj p) :=
    (f2H (p := fun _ : Unit => p)
      (fun _ => continuous_const)).comp
      ((continuous_const : Qi (fun _ : ℝ => ())).prodMk continuous_id)
  have hnon : fzS M := by
    refine ⟨hM, hne, ?_⟩
    intro a b hab e6C nsO
    obtain ⟨k, q, _, hs, hq0, hq1, _, hB, hS, _⟩ := hq a
    have hdist (x : Fin m) (hx : a ≤ x) :
        atr a x = x.val - a.val := Fin.sub_val_of_le hx
    have hf0 : γ b 0 = r b := by
      simp only [γ, AffineMap.lineMap_apply_zero, bsb, ← hc b]
    have hf1 : γ b 1 = r (M b) := by
      simp only [γ, AffineMap.lineMap_apply_one, bsb, ← hc (M b)]
    obtain ⟨t, ht, hx⟩ := hr.crosscut_intersects_continuous_of_cyclic_order hs hdim
      a (M a) b (M b) hq0 hq1 (hS.symm ▸ hopen a) (γ b)
      (hΓ.comp AffineMap.lineMap_continuous).continuousOn hf0 hf1
      ((aak b).trans (hopen b))
      (by rw [hdist b hab.le]; omega)
      (by rw [hdist b hab.le, hdist (M a) (hab.trans e6C).le]; omega)
      (by rw [hdist (M a) (hab.trans e6C).le,
        hdist (M b) ((hab.trans e6C).trans nsO).le]; omega)
    have hxA : γ b t ∈ T a := hB ▸ hx.1
    have hxB : γ b t ∈ T b := by
      obtain ⟨u, hu, heq⟩ := aak b ⟨t, ht, rfl⟩
      exact ⟨u, ⟨hu.1.le, hu.2.le⟩, heq⟩
    exact Set.disjoint_left.mp (hdis a b (ne_of_gt hab) (ne_of_lt e6C)) hxA hxB
  refine ⟨M, hnon, heven, aCV, fun i => ⟨hopen i, bcq i⟩, hq, hdis, ?_, ?_⟩
  · intro i
    simp only [hM i, min_comm, max_comm, and_self]
  · intro i t
    simp only [hM i, AffineMap.lineMap_apply_one_sub]
end PoincareMT.M25.abJ
end
section
set_option autoImplicit true
open Poincare.Manifold.kG.Plane
local macro "hr.opposite_local_rays_regions" : term =>
  `($(Lean.mkIdent `PoincareMT.M25.abJ.amq.opposite_local_rays_regions) $(Lean.mkIdent `hr))
set_option autoImplicit false
open Set
namespace PoincareMT.M25.abJ
private theorem nsx {n m : ℕ}
    (c : Fin m ↪ Fin (n + 2)) :
    ∃ σ : Fin m ≃ Fin m, Qr (fun j => (c (σ j)).val) := by
  classical
  let U : Finset (Fin (n + 2)) := Finset.univ.image c
  have hcard : U.card = m := by
    simp only [U, Finset.card_image_of_injective _ c.injective,
      Finset.card_univ, Fintype.card_fin]
  let f : Fin m → U := fun i => ⟨c i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      exact c.injective (congrArg Subtype.val hij)
    · intro x
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.property
      exact ⟨i, Subtype.ext hi⟩
  let e : Fin m ≃ U := Equiv.ofBijective f hf
  let σ := (U.orderIsoOfFin hcard).toEquiv.trans e.symm
  have heq (j : Fin m) : c (σ j) = U.orderEmbOfFin hcard j := by
    change (e (e.symm (U.orderIsoOfFin hcard j))).val = _
    rw [e.apply_symm_apply]
    rfl
  refine ⟨σ, ?_⟩
  intro i j hij
  change (c (σ i)).val < (c (σ j)).val
  rw [heq, heq]
  exact (U.orderEmbOfFin hcard).strictMono hij
private theorem kye {n m : ℕ} (hm : 0 < m)
    (c : Fin m ↪ Fin (n + 2)) (σ : Fin m ≃ Fin m)
    (hσ : Qr (fun j => (c (σ j)).val))
    (hint : ∀ i, 0 < (c i).val ∧ (c i).val < n + 1) :
    (∀ j : Fin (m + 1), (aEI c σ j).Nonempty ∧
      IsPreconnected (aEI c σ j) ∧
      aEI c σ j ⊆ Icc (0 : ℝ) (n + 1 : ℕ) ∧
      ∀ t ∈ aEI c σ j, ∀ i : Fin m, t ≠ ((c i).val : ℝ)) ∧
    (0 : ℝ) ∈ aEI c σ 0 ∧
    ((n + 1 : ℕ) : ℝ) ∈ aEI c σ (Fin.last m) ∧
    (∀ j : Fin m, ∀ u ∈ Ioo (0 : ℝ) 1,
      (c (σ j)).val - u ∈ aEI c σ j.castSucc ∧
      (c (σ j)).val + u ∈ aEI c σ j.succ) := by
  let T : Fin m → ℝ := fun j => (c (σ j)).val
  have hT (j : Fin m) : 0 < T j ∧ T j < (n + 1 : ℕ) := by
    dsimp only [T]
    exact_mod_cast hint (σ j)
  have ccm : Qr T := by
    intro i j hij
    dsimp only [T]
    exact_mod_cast hσ hij
  have hstep {i j : Fin m} (hij : i < j) : T i + 1 ≤ T j := by
    dsimp only [T]
    exact_mod_cast (show (c (σ i)).val + 1 ≤ (c (σ j)).val from hσ hij)
  have fO : (0 : ℝ) ∈ aEI c σ 0 := by
    simpa [aEI, hm, T] using (hT ⟨0, hm⟩).1
  have hlast : ((n + 1 : ℕ) : ℝ) ∈ aEI c σ (Fin.last m) := by
    simpa only [aEI, Fin.val_last, dif_pos hm, lt_self_iff_false,
      dite_false, mem_inter_iff, mem_Ioi, mem_Iic, le_refl, and_true] using
      (hT ⟨m - 1, by omega⟩).2
  have bE4 (j : Fin m) (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
      T j - u ∈ aEI c σ j.castSucc ∧
      T j + u ∈ aEI c σ j.succ := by
    constructor
    · simp only [aEI, Fin.val_castSucc, dif_pos j.isLt]
      change T j - u ∈ (if hj : 0 < j.val then
        Ioi (T ⟨j.val - 1, by omega⟩) else Ici 0) ∩ Iio (T j)
      refine ⟨?_, by change T j - u < T j; linarith [hu.1]⟩
      by_cases hj : 0 < j.val
      · rw [dif_pos hj]
        have := hstep (i := ⟨j.val - 1, by omega⟩) (j := j)
          (by change j.val - 1 < j.val; omega)
        change T ⟨j.val - 1, by omega⟩ < T j - u
        linarith [hu.2]
      · rw [dif_neg hj]
        have hjT : (1 : ℝ) ≤ T j := by
          dsimp only [T]
          exact_mod_cast (hint (σ j)).1
        change 0 ≤ T j - u
        linarith [hu.2]
    · change T j + u ∈ Ioi (T j) ∩ (if hj : j.val + 1 < m then
        Iio (T ⟨j.val + 1, hj⟩) else Iic (n + 1 : ℕ))
      refine ⟨by change T j < T j + u; linarith [hu.1], ?_⟩
      by_cases hj : j.val + 1 < m
      · rw [dif_pos hj]
        have := hstep (i := j) (j := ⟨j.val + 1, hj⟩)
          (by change j.val < j.val + 1; omega)
        change T j + u < T ⟨j.val + 1, hj⟩
        linarith [hu.2]
      · rw [dif_neg hj]
        have hjT : T j + 1 ≤ (n + 1 : ℕ) := by
          dsimp only [T]
          exact_mod_cast (show (c (σ j)).val + 1 ≤ n + 1 from (hint (σ j)).2)
        change T j + u ≤ (n + 1 : ℕ)
        linarith [hu.2]
  refine ⟨?_, fO, hlast, bE4⟩
  intro j
  have hne : (aEI c σ j).Nonempty := by
    by_cases hj0 : j.val = 0
    · have heq : j = 0 := Fin.ext hj0
      exact ⟨0, heq.symm ▸ fO⟩
    · by_cases hjm : j.val = m
      · have heq : j = Fin.last m := Fin.ext hjm
        exact ⟨(n + 1 : ℕ), heq.symm ▸ hlast⟩
      · have hj : j.val < m := by omega
        have hjpos : 0 < j.val := by omega
        let a : Fin m := ⟨j.val - 1, by omega⟩
        let b : Fin m := ⟨j.val, hj⟩
        have hab : T a < T b := ccm (by change j.val - 1 < j.val; omega)
        refine ⟨(T a + T b) / 2, ?_⟩
        simp only [aEI, dif_pos hjpos, dif_pos hj, mem_inter_iff,
          mem_Ioi, mem_Iio]
        change T a < (T a + T b) / 2 ∧ (T a + T b) / 2 < T b
        constructor <;> linarith
  have hpre : IsPreconnected (aEI c σ j) := by
    unfold aEI
    split_ifs
    · exact isPreconnected_Ioo
    · exact isPreconnected_Ioc
    · exact isPreconnected_Ico
    · exact isPreconnected_Icc
  have hbound : aEI c σ j ⊆ Icc (0 : ℝ) (n + 1 : ℕ) := by
    intro x hx
    unfold aEI at hx
    constructor
    · by_cases hj : 0 < j.val
      · rw [dif_pos hj] at hx
        exact (hT _).1.le.trans hx.1.le
      · rw [dif_neg hj] at hx
        exact hx.1
    · by_cases hj : j.val < m
      · rw [dif_pos hj] at hx
        exact hx.2.le.trans (hT _).2.le
      · rw [dif_neg hj] at hx
        exact hx.2
  refine ⟨hne, hpre, hbound, ?_⟩
  intro x hx i hxi
  have dac : x = T (σ.symm i) := by simpa only [T, Equiv.apply_symm_apply] using hxi
  unfold aEI at hx
  by_cases hi : (σ.symm i).val < j.val
  · have hj : 0 < j.val := by omega
    rw [dif_pos hj] at hx
    have hle : T (σ.symm i) ≤ T ⟨j.val - 1, by omega⟩ :=
      ccm.monotone                              (by change (σ.symm i).val ≤ j.val - 1; omega)
    exact (not_lt_of_ge hle) (dac ▸ hx.1)
  · have hj : j.val < m := by have := (σ.symm i).isLt; omega
    rw [dif_pos hj] at hx
    have hle : T ⟨j.val, hj⟩ ≤ T (σ.symm i) :=
      ccm.monotone (by change j.val ≤ (σ.symm i).val; omega)
    exact (not_lt_of_ge hle) (dac ▸ hx.2)
variable {E : Type*} [Qa E] [Qb ℝ E]
private theorem i7k {n : ℕ} (p : Polygon E (n + 2))
    (k : Fin (n + 2)) (hk0 : k ≠ 0) (hkl : k ≠ Fin.last (n + 1))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    anj p ((k.val : ℝ) - u) =
        AffineMap.lineMap (p k) (p ((finRotate (n + 2)).symm k)) u ∧
    anj p ((k.val : ℝ) + u) =
        AffineMap.lineMap (p k) (p (finRotate (n + 2) k)) u := by
  obtain ⟨i, j, hik, hjk, hip, hjs, _⟩ := b8o k hk0 hkl
  have u6 (a : Fin (n + 1)) {t : ℝ}
      (ht : t ∈ Icc (a.val : ℝ) ((a.val : ℝ) + 1)) :
      anj p t = AffineMap.lineMap (p a.castSucc) (p a.succ)
        (t - a.val) := by
    have ha : aFV (n + 2) (a.val : ℤ) = a.castSucc :=
      cKO a.castSucc
    have hnext : finRotate (n + 2) a.castSucc = a.succ := finRotate_of_lt a.isLt
    simpa only [ha, Int.cast_natCast, Polygon.edgePath, hnext] using
      drT p (a.val : ℤ) (by simpa only [Int.cast_natCast] using ht)
  have hi : (k.val : ℝ) = (i.val : ℝ) + 1 := by
    have hv := congrArg Fin.val hik
    simp only [Fin.val_succ] at hv
    exact_mod_cast hv.symm
  have hj : (k.val : ℝ) = (j.val : ℝ) := by
    exact_mod_cast (congrArg Fin.val hjk).symm
  constructor
  · rw [u6 i (by rw [hi]; constructor <;> linarith [hu.1, hu.2]), hik, hip]
    rw [show (k.val : ℝ) - u - i.val = 1 - u by rw [hi]; ring,
      AffineMap.lineMap_apply_one_sub]
  · rw [u6 j (by rw [hj]; constructor <;> linarith [hu.1, hu.2]), hjk, hjs]
    congr 1
    rw [hj]
    ring
private theorem adoi {n m : ℕ}
    (c : Fin m ↪ Fin (n + 2)) (τ : Fin m ≃ Fin m)
    (hτ : Qr (fun j => (c (τ j)).val))
    (a b : Fin m) (hab : (c a).val + 1 = (c b).val) :
    (τ.symm a).val + 1 = (τ.symm b).val := by
  have hlt : τ.symm a < τ.symm b := by
    by_contra hn
    have hh := hτ.monotone (le_of_not_gt hn)
    simp only [τ.apply_symm_apply] at hh
    omega
  by_contra hn
  let j : Fin m := ⟨(τ.symm a).val + 1, by have := (τ.symm b).isLt; omega⟩
  have hleft := hτ (show τ.symm a < j from by change _ < (τ.symm a).val + 1; omega)
  have hright := hτ (show j < τ.symm b from by change (τ.symm a).val + 1 < _; omega)
  simp only [τ.apply_symm_apply] at hleft hright
  omega
private theorem adoj {n : ℕ} (p : Polygon E (n + 2))
    (j : Fin (n + 1)) :
    anj p '' Icc (j.val : ℝ) ((j.val : ℝ) + 1) =
      segment ℝ (p j.castSucc) (p j.succ) := by
  have hj : aFV (n + 2) (j.val : ℤ) = j.castSucc :=
    cKO j.castSucc
  have hnext : finRotate (n + 2) j.castSucc = j.succ := finRotate_of_lt j.isLt
  have heq (t : ℝ) (ht : t ∈ Icc (j.val : ℝ) ((j.val : ℝ) + 1)) :
      anj p t =
        AffineMap.lineMap (p j.castSucc) (p j.succ) (t - j.val) := by
    simpa only [hj, Int.cast_natCast, Polygon.edgePath, hnext] using
      drT p (j.val : ℤ)
        (by simpa only [Int.cast_natCast] using ht)
  rw [segment_eq_image_lineMap]
  apply Set.Subset.antisymm
  · rintro x ⟨t, ht, rfl⟩
    exact ⟨t - j.val, ⟨by linarith [ht.1], by linarith [ht.2]⟩, (heq t ht).symm⟩
  · rintro x ⟨t, ht, rfl⟩
    refine ⟨j.val + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [heq _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    congr 1
    ring
private theorem adok {n m : ℕ}
    (c : Fin m ↪ Fin (n + 2)) (τ : Fin m ≃ Fin m)
    (hτ : Qr (fun j => (c (τ j)).val)) (j : Fin m)
    (w : Fin (n + 2)) (hw : w ∉ range c) :
    (w.val + 1 = (c (τ j)).val →
      (w.val : ℝ) ∈ aEI c τ j.castSucc) ∧
    ((c (τ j)).val + 1 = w.val →
      (w.val : ℝ) ∈ aEI c τ j.succ) := by
  have hne (i : Fin m) : (c (τ i)).val ≠ w.val := fun hh => hw ⟨τ i, Fin.ext hh⟩
  constructor
  · intro hstep
    simp only [aEI, Fin.val_castSucc, dif_pos j.isLt]
    refine ⟨?_, by change (w.val : ℝ) < (c (τ j)).val; exact_mod_cast (by omega)⟩
    by_cases hj : 0 < j.val
    · rw [dif_pos hj]
      have hlt := hτ (show (⟨j.val - 1, by omega⟩ : Fin m) < j from by
        change j.val - 1 < j.val; omega)
      dsimp only at hlt
      have hn := hne ⟨j.val - 1, by omega⟩
      change ((c (τ ⟨j.val - 1, by omega⟩)).val : ℝ) < w.val
      exact_mod_cast (show (c (τ ⟨j.val - 1, by omega⟩)).val < w.val from by omega)
    · rw [dif_neg hj]
      change (0 : ℝ) ≤ w.val
      exact Nat.cast_nonneg _
  · intro hstep
    change (w.val : ℝ) ∈ Ioi ((c (τ j)).val : ℝ) ∩
      (if hj : j.val + 1 < m then Iio ((c (τ ⟨j.val + 1, hj⟩)).val : ℝ)
        else Iic (n + 1 : ℕ))
    refine ⟨by change ((c (τ j)).val : ℝ) < w.val; exact_mod_cast (by omega), ?_⟩
    by_cases hj : j.val + 1 < m
    · rw [dif_pos hj]
      have hlt := hτ (show j < (⟨j.val + 1, hj⟩ : Fin m) from by
        change j.val < j.val + 1; omega)
      dsimp only at hlt
      have hn := hne ⟨j.val + 1, hj⟩
      change (w.val : ℝ) < (c (τ ⟨j.val + 1, hj⟩)).val
      exact_mod_cast (show w.val < (c (τ ⟨j.val + 1, hj⟩)).val from by omega)
    · rw [dif_neg hj]
      change (w.val : ℝ) ≤ (n + 1 : ℕ)
      exact_mod_cast (show w.val ≤ n + 1 from by omega)
variable [FiniteDimensional ℝ E]
private theorem adol {n m : ℕ}
    {p : Polygon E (n + 2)} {r : Polygon E m}
    (hp : aq8 p) (hr : amq r)
    (hdim : Module.finrank ℝ E = 2) (c : Fin m ↪ Fin (n + 2))
    (hc : ∀ i, r i = p (c i)) (hint : ∀ i, 0 < (c i).val ∧ (c i).val < n + 1)
    (a b : Fin m) (hab : (c a).val + 1 = (c b).val)
    (kS : r.boundary ℝ ∩ aul p = range r ∪
      anj p '' Icc ((c a).val : ℝ) ((c b).val : ℝ))
    (fO : p 0 ∈ aHy r) (hlast : p (Fin.last (n + 1)) ∈ aHy r) :
    ∃ τ : Fin m ≃ Fin m, Qr (fun j => (c (τ j)).val) ∧
      (τ.symm a).val + 1 = (τ.symm b).val ∧
      anj p '' aEI c τ (τ.symm b).castSucc ⊆
        r.boundary ℝ ∧
      (∀ j : Fin (m + 1), j.val ≠ (τ.symm b).val →
        (anj p '' aEI c τ j ⊆ awZ r) ∨
        (anj p '' aEI c τ j ⊆ aHy r)) ∧
      anj p '' aEI c τ 0 ⊆ aHy r ∧
      anj p '' aEI c τ (Fin.last m) ⊆ aHy r := by
  have hm : 0 < m := by have := a.isLt; omega
  have hindex (i : Fin (n + 2)) : (i.val : ℝ) ∈ Icc (0 : ℝ) (n + 1 : ℕ) :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast (show i.val ≤ n + 1 from by omega)⟩
  have hdom {t : ℝ} (ht : t ∈ Icc ((c a).val : ℝ) ((c b).val : ℝ)) :
      t ∈ Icc (0 : ℝ) (n + 1 : ℕ) :=
    ⟨(hindex (c a)).1.trans ht.1, ht.2.trans (hindex (c b)).2⟩
  have avE (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (n + 1 : ℕ)) :
      anj p t ∈ r.boundary ℝ ↔
        (∃ i : Fin m, t = ((c i).val : ℝ)) ∨ t ∈ Icc ((c a).val : ℝ) ((c b).val : ℝ) := by
    constructor
    · intro hx
      have hg : anj p t ∈ aul p :=
        ggM p ▸ ⟨t, ht, rfl⟩
      rcases (show anj p t ∈ range r ∪
          anj p '' Icc ((c a).val : ℝ) ((c b).val : ℝ) from
        kS ▸ ⟨hx, hg⟩) with ⟨i, hi⟩ | ⟨s, hs, hst⟩
      · exact Or.inl ⟨i, hp.dGH ht (hindex (c i))
          (hi.symm.trans ((hc i).trans (bsb p (c i)).symm))⟩
      · exact Or.inr ((hp.dGH (hdom hs) ht hst) ▸ hs)
    · rintro (⟨i, rfl⟩ | hx)
      · rw [bsb, ← hc i]
        exact cDn r i
      · exact (show anj p t ∈ r.boundary ℝ ∩ aul p from
          kS.symm ▸ Or.inr ⟨t, hx, rfl⟩).1
  obtain ⟨τ, hτ⟩ := nsx c
  have hrank := adoi c τ hτ a b hab
  obtain ⟨hg, hg0, hgm, _⟩ := kye hm c τ hτ hint
  have hbpos : 0 < (τ.symm b).val := by omega
  have hpred : (⟨(τ.symm b).val - 1, by have := (τ.symm b).isLt; omega⟩ : Fin m) =
      τ.symm a := by apply Fin.ext; change (τ.symm b).val - 1 = _; omega
  have aLO : aEI c τ (τ.symm b).castSucc =
      Ioo ((c a).val : ℝ) ((c b).val : ℝ) := by
    simp only [aEI, Fin.val_castSucc, dif_pos hbpos,
      dif_pos (τ.symm b).isLt, hpred, τ.apply_symm_apply, Ioi_inter_Iio]
  have i7l : anj p ''
      aEI c τ (τ.symm b).castSucc ⊆ r.boundary ℝ := by
    rw [aLO]
    rintro _ ⟨t, ht, rfl⟩
    exact (avE t (hdom ⟨ht.1.le, ht.2.le⟩)).mpr (Or.inr ⟨ht.1.le, ht.2.le⟩)
  have hΓ : Qi (anj p) :=
    (f2H (p := fun _ : Unit => p)
      (fun _ => continuous_const)).comp
      ((continuous_const : Qi (fun _ : ℝ => ())).prodMk continuous_id)
  obtain ⟨hI, hO, _, _, hdis, hcover, _⟩ := hr.cK2 hdim
  have agN (j : Fin (m + 1)) (hj : j.val ≠ (τ.symm b).val) :
      (anj p '' aEI c τ j ⊆ awZ r) ∨
      (anj p '' aEI c τ j ⊆ aHy r) := by
    apply ((hg j).2.1.image _ hΓ.continuousOn).subset_or_subset hI hO hdis
    rw [hcover]
    rintro _ ⟨t, ht, rfl⟩ htC
    rcases (avE t ((hg j).2.2.1 ht)).mp htC with ⟨i, hi⟩ | hi
    · exact (hg j).2.2.2 t ht i hi
    · by_cases hja : j.val ≤ (τ.symm a).val
      · have hjm : j.val < m := by have := (τ.symm a).isLt; omega
        have hle : ((c (τ ⟨j.val, hjm⟩)).val : ℝ) ≤ ((c a).val : ℝ) := by
          exact_mod_cast (show (c (τ ⟨j.val, hjm⟩)).val ≤ (c a).val from by
            simpa only [τ.apply_symm_apply] using hτ.monotone
              (show (⟨j.val, hjm⟩ : Fin m) ≤ τ.symm a from hja))
        simp only [aEI, dif_pos hjm] at ht
        exact (not_lt_of_ge (hle.trans hi.1)) ht.2
      · have hjpos : 0 < j.val := by omega
        have hle : ((c b).val : ℝ) ≤ ((c (τ ⟨j.val - 1, by omega⟩)).val : ℝ) := by
          exact_mod_cast (show (c b).val ≤ (c (τ ⟨j.val - 1, by omega⟩)).val from by
            simpa only [τ.apply_symm_apply] using hτ.monotone
              (show τ.symm b ≤ ⟨j.val - 1, by omega⟩ from by change _ ≤ j.val - 1; omega))
        simp only [aEI, dif_pos hjpos] at ht
        exact (not_lt_of_ge (hi.2.trans hle)) ht.1
  refine ⟨τ, hτ, hrank, i7l, agN, ?_, ?_⟩
  · rcases agN 0 (by simpa only [Fin.val_zero] using Nat.ne_of_lt hbpos) with h | h
    · have hx := h ⟨0, hg0, rfl⟩
      rw [show (0 : ℝ) = ((0 : Fin (n + 2)).val : ℝ) by simp,
        bsb] at hx
      exact (Set.disjoint_left.mp hdis hx fO).elim
    · exact h
  · have ksv : (Fin.last m).val ≠ (τ.symm b).val := ne_of_gt (τ.symm b).isLt
    rcases agN (Fin.last m) ksv with h | h
    · have hx := h ⟨(n + 1 : ℕ), hgm, rfl⟩
      rw [show ((n + 1 : ℕ) : ℝ) = ((Fin.last (n + 1)).val : ℝ) by rfl,
        bsb] at hx
      exact (Set.disjoint_left.mp hdis hx hlast).elim
    · exact h
set_option maxHeartbeats 800000 in
theorem aq8.adom {n k : ℕ}
    {p : Polygon E (n + 2)} (hp : aq8 p)
    (hdim : Module.finrank ℝ E = 2) (hk : 2 ≤ k)
    (c : Fin (k + 1) ↪ Fin (n + 2))
    (hint : ∀ i, c i ≠ 0 ∧ c i ≠ Fin.last (n + 1))
    (hadj : c (Fin.last k) = (finRotate (n + 2)).symm (c 0) ∨
      c (Fin.last k) = finRotate (n + 2) (c 0))
    (diy : (if c (Fin.last k) = (finRotate (n + 2)).symm (c 0)
      then finRotate (n + 2) (c 0) else (finRotate (n + 2)).symm (c 0)) ∉ range c) :
    let r : Polygon E (k + 1) := ⟨fun i => p (c i)⟩
    let u := c 0
    let v := c (Fin.last k)
    let w := if v = (finRotate (n + 2)).symm u then finRotate (n + 2) u
      else (finRotate (n + 2)).symm u
    let z := if v = (finRotate (n + 2)).symm u then (finRotate (n + 2)).symm v
      else finRotate (n + 2) v
    let I := awZ r
    let O := aHy r
    let U := AffineMap.lineMap (p u) (p w) (1 / 2 : ℝ) ∈ I
    let V := AffineMap.lineMap (p v) (p z) (1 / 2 : ℝ) ∈ I
    amq r →
    r.boundary ℝ ∩ aul p = range r ∪ segment ℝ (p v) (p u) →
    p 0 ∈ O → p (Fin.last (n + 1)) ∈ O →
    (∀ i : Fin (k + 1), i ≠ 0 → i ≠ Fin.last k →
      ∃ ε : ℝ, 0 < ε ∧ ∃ W A B : Set E,
        IsOpen W ∧ r i ∈ W ∧ IsPreconnected A ∧ IsPreconnected B ∧
        A ∪ B = W \ r.boundary ℝ ∧
        (∀ t ∈ Ioo 0 ε, AffineMap.lineMap (r i)
          (p ((finRotate (n + 2)).symm (c i))) t ∈ A) ∧
        (∀ t ∈ Ioo 0 ε, AffineMap.lineMap (r i)
          (p (finRotate (n + 2) (c i))) t ∈ B)) →
    ∃ τ : Fin (k + 1) ≃ Fin (k + 1), ∃ B : Finset (Fin k),
      let J := fun j : Fin k => Ioo ((c (τ j.castSucc)).val : ℝ) ((c (τ j.succ)).val : ℝ)
      let K := fun j : Fin k => Icc ((c (τ j.castSucc)).val : ℝ) ((c (τ j.succ)).val : ℝ)
      Qr (fun j => (c (τ j)).val) ∧
      (∀ j, j ∈ B ↔ anj p '' J j ⊆ I) ∧
      (∀ i : Fin (k + 1),
        ((i = 0 ∧ U) ∨ (i = Fin.last k ∧ V) ∨ (i ≠ 0 ∧ i ≠ Fin.last k)) ↔
          ∃ j : Fin k, j ∈ B ∧ (τ j.castSucc = i ∨ τ j.succ = i)) ∧
      (∀ i : Fin (k + 1), ∀ a ∈ B, ∀ b ∈ B,
        (τ a.castSucc = i ∨ τ a.succ = i) →
        (τ b.castSucc = i ∨ τ b.succ = i) → a = b) ∧
      (∀ j ∈ B, (anj p '' K j) ∩ r.boundary ℝ =
        {r (τ j.castSucc), r (τ j.succ)}) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        (AffineMap.lineMap (p u) (p w) t ∈ I ↔ U) ∧
        (AffineMap.lineMap (p u) (p w) t ∈ O ↔ ¬ U) ∧
        (AffineMap.lineMap (p v) (p z) t ∈ I ↔ V) ∧
        (AffineMap.lineMap (p v) (p z) t ∈ O ↔ ¬ V)) ∧
      (¬ U → p w ∈ O) ∧
      (∀ j ∈ B, (τ j.castSucc = 0 ∨ τ j.succ = 0) →
        p w ∈ anj p '' J j) := by
  classical
  dsimp only
  intro hr kS fO hlast mD
  let r : Polygon E (k + 1) := ⟨fun i => p (c i)⟩
  let u := c 0
  let v := c (Fin.last k)
  let w := if v = (finRotate (n + 2)).symm u then finRotate (n + 2) u
    else (finRotate (n + 2)).symm u
  let z := if v = (finRotate (n + 2)).symm u then (finRotate (n + 2)).symm v
    else finRotate (n + 2) v
  let a : Fin (k + 1) := if v = (finRotate (n + 2)).symm u then Fin.last k else 0
  let b : Fin (k + 1) := if v = (finRotate (n + 2)).symm u then 0 else Fin.last k
  have g1v (i : Fin (k + 1)) : 0 < (c i).val ∧ (c i).val < n + 1 :=
    ⟨Nat.pos_of_ne_zero (fun h => (hint i).1 (Fin.ext h)),
      Fin.lt_last_iff_ne_last.mpr (hint i).2⟩
  have bUS (i : Fin (k + 1)) :
      ((finRotate (n + 2)).symm (c i)).val + 1 = (c i).val ∧
      (c i).val + 1 = (finRotate (n + 2) (c i)).val := by
    obtain ⟨a, b, hai, hbi, hap, hbs, _⟩ :=
      b8o (c i) (hint i).1 (hint i).2
    constructor
    · rw [← hap, ← hai]
      rfl
    · rw [← hbs, ← hbi]
      rfl
  have hab : (c a).val + 1 = (c b).val := by
    by_cases h : v = (finRotate (n + 2)).symm u
    · simp only [a, b, if_pos h]
      change v.val + 1 = u.val
      rw [h]
      exact (bUS 0).1
    · have hv : v = finRotate (n + 2) u := hadj.resolve_left h
      simp only [a, b, if_neg h]
      change u.val + 1 = v.val
      rw [hv]
      exact (bUS 0).2
  let e : Fin (n + 1) := ⟨(c a).val, by have := (g1v b).2; omega⟩
  have he0 : e.castSucc = c a := Fin.ext rfl
  have he1 : e.succ = c b := Fin.ext hab
  have aLO : segment ℝ (p v) (p u) = anj p ''
      Icc ((c a).val : ℝ) ((c b).val : ℝ) := by
    have hv : ((c b).val : ℝ) = (e.val : ℝ) + 1 := by exact_mod_cast hab.symm
    rw [hv, show ((c a).val : ℝ) = (e.val : ℝ) by rfl, adoj, he0, he1]
    by_cases h : v = (finRotate (n + 2)).symm u
    · simp only [a, b, if_pos h]
      rfl
    · simp only [a, b, if_neg h]
      exact segment_symm ℝ _ _
  have bcj : r.boundary ℝ ∩ aul p = range r ∪
      anj p '' Icc ((c a).val : ℝ) ((c b).val : ℝ) := by
    rw [← aLO]
    exact kS
  obtain ⟨τ, hτ, hrank, i7l, agN, adon, adoo⟩ :=
    adol hp hr hdim c (fun _ => rfl) g1v a b hab bcj fO hlast
  obtain ⟨hg, _, _, nsA⟩ := kye (by omega) c τ hτ g1v
  let g := fun j : Fin (k + 2) => anj p '' aEI c τ j
  let inside := fun j => g j ⊆ awZ r
  let outside := fun j => g j ⊆ aHy r
  let U := AffineMap.lineMap (p u) (p w) (1 / 2 : ℝ) ∈ awZ r
  let V := AffineMap.lineMap (p v) (p z) (1 / 2 : ℝ) ∈ awZ r
  let fu := if v = (finRotate (n + 2)).symm u then (τ.symm 0).succ else (τ.symm 0).castSucc
  let fv := if v = (finRotate (n + 2)).symm u
    then (τ.symm (Fin.last k)).castSucc else (τ.symm (Fin.last k)).succ
  have hdis := (hr.cK2 hdim).2.2.2.2.1
  have b0i (j : Fin (k + 2)) : ¬ (inside j ∧ outside j) := by
    rintro ⟨hi, ho⟩
    obtain ⟨t, ht⟩ := (hg j).1
    exact Set.disjoint_left.mp hdis (hi ⟨t, ht, rfl⟩) (ho ⟨t, ht, rfl⟩)
  have kyh : ¬ inside (τ.symm b).castSucc := by
    intro hi
    obtain ⟨t, ht⟩ := (hg (τ.symm b).castSucc).1
    exact (hi ⟨t, ht, rfl⟩).1 (i7l ⟨t, ht, rfl⟩)
  have i7m (j : Fin (k + 2)) {x : E} (hx : x ∈ g j)
      (hxI : x ∈ awZ r) : inside j := by
    by_cases hj : j.val = (τ.symm b).val
    · have heq : j = (τ.symm b).castSucc := Fin.ext hj
      exact (hxI.1 (i7l (heq ▸ hx))).elim
    · rcases agN j hj with hi | ho
      · exact hi
      · exact (Set.disjoint_left.mp hdis hxI (ho hx)).elim
  have rU9 (j : Fin (k + 2)) {x : E} (hx : x ∈ g j)
      (xQ : x ∈ aHy r) : outside j := by
    by_cases hj : j.val = (τ.symm b).val
    · have heq : j = (τ.symm b).castSucc := Fin.ext hj
      exact (xQ.1 (i7l (heq ▸ hx))).elim
    · rcases agN j hj with hi | ho
      · exact (Set.disjoint_left.mp hdis (hi hx) xQ).elim
      · exact ho
  have hfree : fu.val ≠ (τ.symm b).val ∧ fv.val ≠ (τ.symm b).val := by
    by_cases h : v = (finRotate (n + 2)).symm u
    · simp only [a, b, if_pos h] at hrank
      simp only [fu, fv, b, if_pos h, Fin.val_succ, Fin.val_castSucc]
      omega
    · simp only [a, b, if_neg h] at hrank
      simp only [fu, fv, b, if_neg h, Fin.val_succ, Fin.val_castSucc]
      omega
  have kyi (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      AffineMap.lineMap (p u) (p w) t ∈ g fu := by
    have hs := nsA (τ.symm 0) t ht
    simp only [τ.apply_symm_apply] at hs
    have heq := i7k p u (hint 0).1 (hint 0).2 ⟨ht.1.le, ht.2.le⟩
    by_cases h : v = (finRotate (n + 2)).symm u
    · exact ⟨u.val + t, by simpa only [fu, if_pos h] using hs.2,
        by simpa only [w, if_pos h] using heq.2⟩
    · exact ⟨u.val - t, by simpa only [fu, if_neg h] using hs.1,
        by simpa only [w, if_neg h] using heq.1⟩
  have kyj (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      AffineMap.lineMap (p v) (p z) t ∈ g fv := by
    have hs := nsA (τ.symm (Fin.last k)) t ht
    simp only [τ.apply_symm_apply] at hs
    have heq := i7k p v
      (hint (Fin.last k)).1 (hint (Fin.last k)).2 ⟨ht.1.le, ht.2.le⟩
    by_cases h : v = (finRotate (n + 2)).symm u
    · exact ⟨v.val - t, by simpa only [fv, if_pos h] using hs.1,
        by simpa only [z, if_pos h] using heq.1⟩
    · exact ⟨v.val + t, by simpa only [fv, if_neg h] using hs.2,
        by simpa only [z, if_neg h] using heq.2⟩
  have hU : inside fu ↔ U :=
    ⟨fun h => h (kyi (1 / 2) (by constructor <;> norm_num)),
      fun h => i7m fu (kyi (1 / 2) (by constructor <;> norm_num)) h⟩
  have hV : inside fv ↔ V :=
    ⟨fun h => h (kyj (1 / 2) (by constructor <;> norm_num)),
      fun h => i7m fv (kyj (1 / 2) (by constructor <;> norm_num)) h⟩
  have bAh (j : Fin (k + 2)) (A : Prop) (hj : j.val ≠ (τ.symm b).val)
      (hA : inside j ↔ A) {x : E} (hx : x ∈ g j) :
      (x ∈ awZ r ↔ A) ∧ (x ∈ aHy r ↔ ¬ A) := by
    refine ⟨⟨fun h => hA.mp (i7m j hx h), fun h => hA.mpr h hx⟩, ?_⟩
    refine ⟨fun xQ h => Set.disjoint_left.mp hdis (hA.mpr h hx) xQ, ?_⟩
    intro hn
    exact ((agN j hj).resolve_left (fun hi => hn (hA.mp hi))) hx
  have rVa :
      ((τ.symm 0).castSucc = (τ.symm b).castSucc ∧ (τ.symm 0).succ = fu) ∨
      ((τ.symm 0).succ = (τ.symm b).castSucc ∧ (τ.symm 0).castSucc = fu) := by
    by_cases h : v = (finRotate (n + 2)).symm u
    · exact Or.inl ⟨by simp only [b, if_pos h], by simp only [fu, if_pos h]⟩
    · refine Or.inr ⟨?_, by simp only [fu, if_neg h]⟩
      apply Fin.ext
      simpa only [a, b, if_neg h, Fin.val_succ, Fin.val_castSucc] using hrank
  have adop :
      ((τ.symm (Fin.last k)).castSucc = (τ.symm b).castSucc ∧
        (τ.symm (Fin.last k)).succ = fv) ∨
      ((τ.symm (Fin.last k)).succ = (τ.symm b).castSucc ∧
        (τ.symm (Fin.last k)).castSucc = fv) := by
    by_cases h : v = (finRotate (n + 2)).symm u
    · refine Or.inr ⟨?_, by simp only [fv, if_pos h]⟩
      apply Fin.ext
      simpa only [a, b, if_pos h, Fin.val_succ, Fin.val_castSucc] using hrank
    · exact Or.inl ⟨by simp only [b, if_neg h], by simp only [fv, if_neg h]⟩
  have ao4 (i : Fin (k + 1)) (f : Fin (k + 2)) (P : Prop)
      (hP : inside f ↔ P)
      (hw : ((τ.symm i).castSucc = (τ.symm b).castSucc ∧ (τ.symm i).succ = f) ∨
        ((τ.symm i).succ = (τ.symm b).castSucc ∧ (τ.symm i).castSucc = f)) :
      ((inside (τ.symm i).castSucc ∨ inside (τ.symm i).succ) ↔ P) ∧
      ¬ (inside (τ.symm i).castSucc ∧ inside (τ.symm i).succ) := by
    rcases hw with ⟨hl, hr⟩ | ⟨hr, hl⟩
    · rw [hl, hr]
      simpa only [kyh, false_or, false_and, not_false_eq_true, and_true] using hP
    · rw [hl, hr]
      simpa only [kyh, or_false, and_false, not_false_eq_true, and_true] using hP
  let Active := fun i : Fin (k + 1) =>
    (i = 0 ∧ U) ∨ (i = Fin.last k ∧ V) ∨ (i ≠ 0 ∧ i ≠ Fin.last k)
  have rVb : (0 : Fin (k + 1)) ≠ Fin.last k := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at this
    omega
  have hinc (i : Fin (k + 1)) :
      ((inside (τ.symm i).castSucc ∨ inside (τ.symm i).succ) ↔ Active i) ∧
      ¬ (inside (τ.symm i).castSucc ∧ inside (τ.symm i).succ) := by
    by_cases hi0 : i = 0
    · subst i
      simpa only [Active, ne_eq, eq_self_iff_true, true_and, rVb, false_and,
        not_true_eq_false, false_or, or_false] using ao4 0 fu U hU rVa
    by_cases hil : i = Fin.last k
    · subst i
      simpa only [Active, ne_eq, eq_self_iff_true, rVb.symm, false_and, true_and,
        not_true_eq_false, and_false, false_or, or_false] using
          ao4 (Fin.last k) fv V hV adop
    obtain ⟨ε, hε, W, A, D, hW, hiW, hA, hD, hlocal, hleft, hright⟩ :=
      mD i hi0 hil
    have aMn := hr.opposite_local_rays_regions hdim (r i)
      (p ((finRotate (n + 2)).symm (c i))) (p (finRotate (n + 2) (c i)))
      ε W A D (cDn r i) hε hW hiW hA hD hlocal hleft hright
    let s := min ε 1 / 2
    have hs0 : 0 < s := div_pos (lt_min hε zero_lt_one) (by norm_num)
    have hsε : s < ε := by dsimp only [s] at hs0 ⊢; linarith [min_le_left ε (1 : ℝ)]
    have hs1 : s < 1 := by dsimp only [s] at hs0 ⊢; linarith [min_le_right ε (1 : ℝ)]
    have hs := nsA (τ.symm i) s ⟨hs0, hs1⟩
    simp only [τ.apply_symm_apply] at hs
    have ae5 := i7k p (c i) (hint i).1 (hint i).2
      ⟨hs0.le, hs1.le⟩
    have hL : AffineMap.lineMap (r i) (p ((finRotate (n + 2)).symm (c i))) s ∈
        g (τ.symm i).castSucc := ⟨(c i).val - s, hs.1, ae5.1⟩
    have hR : AffineMap.lineMap (r i) (p (finRotate (n + 2) (c i))) s ∈
        g (τ.symm i).succ := ⟨(c i).val + s, hs.2, ae5.2⟩
    have ae0 : (inside (τ.symm i).castSucc ∧ outside (τ.symm i).succ) ∨
        (outside (τ.symm i).castSucc ∧ inside (τ.symm i).succ) := by
      rcases aMn with ⟨hI, hO⟩ | ⟨hO, hI⟩
      · exact Or.inl ⟨i7m _ hL (hI s ⟨hs0, hsε⟩), rU9 _ hR (hO s ⟨hs0, hsε⟩)⟩
      · exact Or.inr ⟨rU9 _ hL (hO s ⟨hs0, hsε⟩), i7m _ hR (hI s ⟨hs0, hsε⟩)⟩
    have aaD : Active i := Or.inr (Or.inr ⟨hi0, hil⟩)
    rcases ae0 with ⟨hI, hO⟩ | ⟨hO, hI⟩
    · exact ⟨⟨fun _ => aaD, fun _ => Or.inl hI⟩,
        fun h => b0i _ ⟨h.2, hO⟩⟩
    · exact ⟨⟨fun _ => aaD, fun _ => Or.inr hI⟩,
        fun h => b0i _ ⟨h.1, hO⟩⟩
  have hmid (j : Fin k) : aEI c τ j.succ.castSucc =
      Ioo ((c (τ j.castSucc)).val : ℝ) ((c (τ j.succ)).val : ℝ) := by
    simp only [aEI, Fin.val_castSucc, Fin.val_succ,
      Nat.zero_lt_succ, dif_pos, Nat.add_sub_cancel]
    rw [dif_pos (show j.val + 1 < k + 1 from Nat.add_lt_add_right j.isLt 1)]
    rfl
  let B : Finset (Fin k) := Finset.univ.filter (fun j => inside j.succ.castSucc)
  have hB (j : Fin k) : j ∈ B ↔ inside j.succ.castSucc := by simp only [B,
    Finset.mem_filter, Finset.mem_univ, true_and]
  have o9 : ¬ inside 0 ∧ ¬ inside (Fin.last (k + 1)) :=
    ⟨fun h => b0i _ ⟨h, adon⟩, fun h => b0i _ ⟨h, adoo⟩⟩
  have j6 (i : Fin (k + 1)) (j : Fin k)
      (hji : τ j.castSucc = i ∨ τ j.succ = i) :
      j.succ.castSucc = (τ.symm i).succ ∨ j.succ.castSucc = (τ.symm i).castSucc := by
    rcases hji with rfl | rfl
    · exact Or.inl (by simp only [τ.symm_apply_apply]; rfl)
    · exact Or.inr (by simp only [τ.symm_apply_apply])
  have hcover (i : Fin (k + 1)) :
      Active i ↔ ∃ j : Fin k, j ∈ B ∧ (τ j.castSucc = i ∨ τ j.succ = i) := by
    constructor
    · intro hi
      rcases (hinc i).1.mpr hi with hl | hr
      · have hpos : 0 < (τ.symm i).val := by
          by_contra hn
          have heq : (τ.symm i).castSucc = 0 := Fin.ext
            (by change (τ.symm i).val = 0; omega)
          exact o9.1 (heq ▸ hl)
        let j : Fin k := ⟨(τ.symm i).val - 1, by have := (τ.symm i).isLt; omega⟩
        have heq : j.succ = τ.symm i := by apply Fin.ext; change _ - 1 + 1 = _; omega
        refine ⟨j, (hB j).mpr ?_, Or.inr ?_⟩
        · simpa only [heq] using hl
        · rw [heq, τ.apply_symm_apply]
      · have hlt : (τ.symm i).val < k := by
          by_contra hn
          have heq : (τ.symm i).succ = Fin.last (k + 1) := by
            apply Fin.ext
            change (τ.symm i).val + 1 = k + 1
            have := (τ.symm i).isLt
            omega
          exact o9.2 (heq ▸ hr)
        let j : Fin k := ⟨(τ.symm i).val, hlt⟩
        have heq : j.castSucc = τ.symm i := Fin.ext rfl
        refine ⟨j, (hB j).mpr ?_, Or.inl ?_⟩
        · have hj : j.succ.castSucc = (τ.symm i).succ := Fin.ext rfl
          exact hj.symm ▸ hr
        · rw [heq, τ.apply_symm_apply]
    · rintro ⟨j, hj, he⟩
      rcases j6 i j he with h | h
      · exact (hinc i).1.mp (Or.inr (h ▸ (hB j).mp hj))
      · exact (hinc i).1.mp (Or.inl (h ▸ (hB j).mp hj))
  have hunique (i : Fin (k + 1)) (j : Fin k) (hj : j ∈ B) (l : Fin k)
      (hl : l ∈ B) (hji : τ j.castSucc = i ∨ τ j.succ = i)
      (hli : τ l.castSucc = i ∨ τ l.succ = i) : j = l := by
    have hjI := (hB j).mp hj
    have hlI := (hB l).mp hl
    rcases j6 i j hji with he | he <;> rcases j6 i l hli with hf | hf
    · apply Fin.ext; have hv := congrArg Fin.val (he.trans hf.symm); simpa using hv
    · exact ((hinc i).2 ⟨hf ▸ hlI, he ▸ hjI⟩).elim
    · exact ((hinc i).2 ⟨he ▸ hjI, hf ▸ hlI⟩).elim
    · apply Fin.ext; have hv := congrArg Fin.val (he.trans hf.symm); simpa using hv
  have hclosed (j : Fin k) (hj : j ∈ B) :
      (anj p '' Icc ((c (τ j.castSucc)).val : ℝ)
        ((c (τ j.succ)).val : ℝ)) ∩ r.boundary ℝ =
        {r (τ j.castSucc), r (τ j.succ)} := by
    ext x
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hxC⟩
      by_cases hl : t = ((c (τ j.castSucc)).val : ℝ)
      · rw [hl, bsb]; exact Or.inl rfl
      by_cases hr : t = ((c (τ j.succ)).val : ℝ)
      · rw [hr, bsb]; exact Or.inr rfl
      have htJ : t ∈ aEI c τ j.succ.castSucc := by
        rw [hmid]; exact ⟨lt_of_le_of_ne ht.1 (Ne.symm hl), lt_of_le_of_ne ht.2 hr⟩
      exact (((hB j).mp hj ⟨t, htJ, rfl⟩).1 hxC).elim
    · have hle : ((c (τ j.castSucc)).val : ℝ) ≤ ((c (τ j.succ)).val : ℝ) := by
        exact_mod_cast (hτ (show j.castSucc < j.succ from by change j.val < j.val + 1; omega)).le
      rintro (rfl | rfl)
      · exact ⟨⟨_, ⟨le_rfl, hle⟩, bsb p _⟩,
          cDn r _⟩
      · exact ⟨⟨_, ⟨hle, le_rfl⟩, bsb p _⟩,
          cDn r _⟩
  have hwg : p w ∈ g fu := by
    have hw := adok c τ hτ (τ.symm 0) w diy
    simp only [τ.apply_symm_apply] at hw
    refine ⟨w.val, ?_, bsb p w⟩
    by_cases h : v = (finRotate (n + 2)).symm u
    · simpa only [fu, if_pos h] using hw.2
        (by simpa only [w, if_pos h] using (bUS 0).2)
    · simpa only [fu, if_neg h] using hw.1
        (by simpa only [w, if_neg h] using (bUS 0).1)
  refine ⟨τ, B, hτ, ?_, hcover, hunique, hclosed, ?_, ?_, ?_⟩
  · intro j
    simpa only [inside, g, hmid] using hB j
  · intro t ht
    exact ⟨(bAh fu U hfree.1 hU (kyi t ht)).1,
      (bAh fu U hfree.1 hU (kyi t ht)).2,
      (bAh fv V hfree.2 hV (kyj t ht)).1,
      (bAh fv V hfree.2 hV (kyj t ht)).2⟩
  · intro hU'
    exact (bAh fu U hfree.1 hU hwg).2.mpr hU'
  · intro j hj he
    have hjI := (hB j).mp hj
    have heq : j.succ.castSucc = fu := by
      rcases j6 0 j he with he | he <;>
        rcases rVa with ⟨hs, hf⟩ | ⟨hs, hf⟩
      · exact he.trans hf
      · exact (kyh ((he.trans hs) ▸ hjI)).elim
      · exact (kyh ((he.trans hs) ▸ hjI)).elim
      · exact he.trans hf
    change p w ∈ anj p '' _
    rw [← hmid, heq]
    exact hwg
end PoincareMT.M25.abJ
end
section
open Set Metric Filter
open scoped ContDiff Topology
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qa E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
theorem adqk {U : Set E} (hU : IsOpen U)
    (hSU : sphere (0 : E) 1 ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ {x : E | |‖x‖ - 1| < ε} ⊆ U := by
  obtain ⟨d, hd, hsub⟩ := (isCompact_sphere (0 : E) 1).exists_thickening_subset_open hU hSU
  refine ⟨min d 1 / 2, by positivity, ?_, ?_⟩
  · have := min_le_right d (1 : ℝ)
    linarith
  · intro x hx
    change |‖x‖ - 1| < min d 1 / 2 at hx
    have hεd : min d 1 / 2 < d := by
      have := min_le_left d (1 : ℝ)
      linarith
    have hε1 : min d 1 / 2 < 1 := by
      have := min_le_right d (1 : ℝ)
      linarith
    have hx0 : x ≠ 0 := by
      intro hz
      simp only [hz, norm_zero, zero_sub, abs_neg, abs_one] at hx
      linarith
    apply hsub
    apply mem_thickening_iff.mpr
    refine ⟨NormedSpace.normalize x,
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hx0), ?_⟩
    have hdist : dist x (NormedSpace.normalize x) = |‖x‖ - 1| := by
      calc
        dist x (NormedSpace.normalize x) =
            ‖(‖x‖ - 1) • NormedSpace.normalize x‖ := by
          rw [dist_eq_norm, sub_smul, one_smul, NormedSpace.norm_smul_normalize]
        _ = |‖x‖ - 1| := by
          rw [norm_smul, Real.norm_eq_abs, NormedSpace.norm_normalize hx0, mul_one]
    rw [hdist]
    exact hx.trans hεd
theorem adql (B : cxA E E) (f : E → E)
    (hmatch : ∀ᶠ x in 𝓝ˢ (sphere (0 : E) 1), B.chart x = f x) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ball 0 (1 + ε) ⊆ B.chart.source ∧
      ∀ x : E, |‖x‖ - 1| < ε → B.chart x = f x := by
  obtain ⟨U, hU, hSU, hUf⟩ := eventually_nhdsSet_iff_exists.mp hmatch
  obtain ⟨d, hd, hd1, sW⟩ := adqk hU hSU
  obtain ⟨r, hr, hrs⟩ := B.rVT
  let ε := min d (r - 1) / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεd : ε < d := by
    have := min_le_left d (r - 1)
    dsimp [ε]
    linarith
  have hεr : ε < r - 1 := by
    have := min_le_right d (r - 1)
    dsimp [ε]
    linarith
  refine ⟨ε, hε, hεd.trans hd1, ?_, fun x hx => hUf x (sW (hx.trans hεd))⟩
  exact (ball_subset_ball (by linarith : 1 + ε ≤ r)).trans hrs
theorem adqm (B : cxA E E)
    (R : Qd E E)
    (hRs : R.source = {x | 0 < ‖x‖ ∧ ‖x‖ < 2})
    (hR : Qm ℝ ∞ R R.source) (hRi : Qm ℝ ∞ R.symm R.target)
    (hmatch : ∀ᶠ x in 𝓝ˢ (sphere (0 : E) 1), B.chart x = R x)
    (hout : ∀ x ∈ R.source, 1 < ‖x‖ → R x ∉ B.cdP) :
    ∃ J : Qd E E,
      J.source = ball 0 2 ∧ Qm ℝ ∞ J J.source ∧
      Qm ℝ ∞ J.symm J.target ∧
      J '' ball 0 2 = B.inside ∪ R '' {x : E | 1 ≤ ‖x‖ ∧ ‖x‖ < 2} ∧
      ∀ x : E, 1 ≤ ‖x‖ → ‖x‖ < 2 → J x = R x := by
  obtain ⟨ε, hε, hε1, bBJ, hagree⟩ := adql B R hmatch
  let U : Set E := ball 0 (1 + ε)
  let V : Set E := {x | 1 - ε < ‖x‖ ∧ ‖x‖ < 2}
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hVR : V ⊆ R.source := by
    intro x hx
    rw [hRs]
    exact ⟨by linarith [hx.1], hx.2⟩
  let e := B.chart.restrOpen U isOpen_ball
  let f := R.restrOpen V hV
  have hes : e.source = U := inter_eq_right.mpr bBJ
  have hfs : f.source = V := inter_eq_right.mpr hVR
  have heq : EqOn e f (e.source ∩ f.source) := by
    intro x hx
    apply hagree
    have hxU : ‖x‖ < 1 + ε := mem_ball_zero_iff.mp (show x ∈ U from hes ▸ hx.1)
    have hxV : 1 - ε < ‖x‖ := (hfs ▸ hx.2).1
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have mD (x : E) (hx : x ∈ e.source) (y : E) (hy : y ∈ f.source)
      (hxy : e x = f y) : x = y := by
    have hxU : ‖x‖ < 1 + ε := mem_ball_zero_iff.mp (show x ∈ U from hes ▸ hx)
    have hyV : y ∈ V := hfs ▸ hy
    by_cases hy1 : ‖y‖ ≤ 1
    · have hye : y ∈ e.source := by
        rw [hes]
        exact mem_ball_zero_iff.mpr (by linarith)
      apply e.injOn hx hye
      exact hxy.trans (heq ⟨hye, hy⟩).symm
    · have lE2 : 1 < ‖y‖ := lt_of_not_ge hy1
      by_cases hx1 : ‖x‖ ≤ 1
      · exact (hout y (hVR hyV) lE2
          ⟨x, mem_closedBall_zero_iff.mpr hx1, hxy⟩).elim
      · have rNq : 1 < ‖x‖ := lt_of_not_ge hx1
        have hxV : x ∈ V := ⟨by linarith, by linarith⟩
        apply R.injOn (hVR hxV) (hVR hyV)
        exact (hagree x (abs_lt.mpr ⟨by linarith, by linarith⟩)).symm.trans hxy
  have hi : EqOn e.symm f.symm (e.target ∩ f.target) := by
    intro y hy
    exact mD _ (e.map_target hy.1) _ (f.map_target hy.2)
      ((e.right_inv hy.1).trans (f.right_inv hy.2).symm)
  let J := e6D e f heq hi
  have hsource : J.source = ball 0 2 := by
    rw [adqn, hes, hfs]
    ext x
    change (x ∈ U ∨ x ∈ V) ↔ x ∈ ball (0 : E) 2
    simp only [U, V, mem_ball_zero_iff, mem_ofPred_eq]
    constructor
    · rintro (hx | hx)
      · linarith
      · exact hx.2
    · intro hx
      by_cases hxU : ‖x‖ < 1 + ε
      · exact Or.inl hxU
      · exact Or.inr ⟨by linarith [le_of_not_gt hxU], hx⟩
  have he : Qm ℝ ∞ e e.source := B.smooth.mono inter_subset_left
  have hei : Qm ℝ ∞ e.symm e.target := B.ce9.mono inter_subset_left
  have hf : Qm ℝ ∞ f f.source := hR.mono inter_subset_left
  have hfi : Qm ℝ ∞ f.symm f.target := hRi.mono inter_subset_left
  have rVU (x : E) (hx : ‖x‖ < 1) : J x = B.chart x :=
    rVV e f heq hi
      (hes.symm ▸ mem_ball_zero_iff.mpr (by linarith : ‖x‖ < 1 + ε))
  have eig (x : E) (hx : 1 ≤ ‖x‖) (hx2 : ‖x‖ < 2) : J x = R x :=
    rVW e f heq hi (hfs.symm ▸ ⟨by linarith, hx2⟩)
  refine ⟨J, hsource, adqo e f heq hi he hf,
    adqp e f heq hi hei hfi, ?_, eig⟩
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    have hx2 : ‖x‖ < 2 := mem_ball_zero_iff.mp hx
    by_cases hx1 : ‖x‖ < 1
    · left
      rw [rVU x hx1]
      exact ⟨x, mem_ball_zero_iff.mpr hx1, rfl⟩
    · right
      rw [eig x (le_of_not_gt hx1) hx2]
      exact ⟨x, ⟨le_of_not_gt hx1, hx2⟩, rfl⟩
  · rintro y (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
      exact ⟨x, mem_ball_zero_iff.mpr (by linarith), rVU x hx1⟩
    · exact ⟨x, mem_ball_zero_iff.mpr hx.2, eig x hx.1 hx.2⟩
end PoincareMT.M25.abJ
end
section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
def rXe : Prop :=
  ∀ (M : Type u) [Qc M] [T2Space M]
    [SecondCountableTopology M]
    [ChartedSpace (Qf ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M],
    eKF M → dnf (M := M)
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Topology
namespace Poincare.Manifold.kG.ahp
private abbrev E2 := Qf Real (Fin 2)
theorem qpi {M : Type*} [Qc M]
    {h : M → Real} {c : Real} {U : Set M}
    (F : Fin 2 → Qd (Real × Real) M)
    (a b a₀ b₀ : Fin 2 → Real)
    (hchain : ∀ i, a i < a₀ i ∧ a₀ i < b₀ i ∧ b₀ i < b i)
    (hsource : ∀ i, Icc (a i) (b i) ×ˢ ({0} : Set Real) ⊆ (F i).source)
    (ju : ∀ i z, z ∈ (F i).source → h (F i z) = c + z.2)
    (hdisjoint : Pairwise (fun i j => Disjoint (F i).target (F j).target))
    (hcover : (⋃ i, F i '' (Icc (a₀ i) (b₀ i) ×ˢ ({0} : Set Real))) =
      (h ⁻¹' {c}) \ U)
    (i : Fin 2) {s : Real} (hs : s ∈ Icc (a i) (b i)) :
    F i (s, 0) ∉ U ↔ s ∈ Icc (a₀ i) (b₀ i) := by
  have cQ (j : Fin 2) : Icc (a₀ j) (b₀ j) ⊆ Icc (a j) (b j) :=
    fun _ ht => ⟨(hchain j).1.le.trans ht.1, ht.2.trans (hchain j).2.2.le⟩
  have hsi : (s, 0) ∈ (F i).source := hsource i ⟨hs, rfl⟩
  constructor
  · intro hout
    have cyg : h (F i (s, 0)) = c := by simpa using ju i (s, 0) hsi
    obtain ⟨j, ⟨u, t⟩, ⟨hu, ht⟩, he⟩ := mem_iUnion.mp (hcover.superset ⟨cyg, hout⟩)
    have ht0 : t = 0 := ht
    subst t
    have hsj : (u, 0) ∈ (F j).source := hsource j ⟨cQ j hu, rfl⟩
    have hji : j = i := by
      by_contra hn
      exact disjoint_left.mp (hdisjoint hn) ((F j).map_source hsj)
        (he ▸ (F i).map_source hsi)
    subst j
    have hus : u = s := congrArg Prod.fst ((F i).injOn hsj hsi he)
    exact hus ▸ hu
  · intro hmid
    exact (hcover.subset (mem_iUnion_of_mem i ⟨(s, 0), ⟨hmid, rfl⟩, rfl⟩)).2
theorem zLQ {M : Type*} [Qc M]
    {h : M → Real} {c r : Real}
    (e : Qd E2 M) (hr : 0 < r)
    (hrs : agC r ⊆ e.source)
    (zF : ∀ x ∈ e.source, h (e x) = c - x 0 ^ 2 + x 1 ^ 2)
    (F : Fin 2 → Qd (Real × Real) M)
    (a b a₀ b₀ : Fin 2 → Real)
    (hchain : ∀ i, a i < a₀ i ∧ a₀ i < b₀ i ∧ b₀ i < b i)
    (hsource : ∀ i, Icc (a i) (b i) ×ˢ ({0} : Set Real) ⊆ (F i).source)
    (ju : ∀ i z, z ∈ (F i).source → h (F i z) = c + z.2)
    (hdisjoint : Pairwise (fun i j => Disjoint (F i).target (F j).target))
    (hcover : (⋃ i, F i '' (Icc (a₀ i) (b₀ i) ×ˢ ({0} : Set Real))) =
      (h ⁻¹' {c}) \ e '' aiU r)
    (rP : ∀ i, range (fun j : Fin 2 × Fin 2 => e (contact r j)) ∩
      (F i '' (Icc (a₀ i) (b₀ i) ×ˢ ({0} : Set Real))) =
        {F i (a₀ i, 0), F i (b₀ i, 0)}) (i : Fin 2) :
    F i (a i, 0) ∈ e '' aiU r ∧
    F i (b i, 0) ∈ e '' aiU r ∧
    F i ((a₀ i + b₀ i) / 2, 0) ∉ e '' agC r := by
  classical
  have hc := hchain i
  have hab : a i < b i := hc.1.trans (hc.2.1.trans hc.2.2)
  have hiff {s : Real} (hs : s ∈ Icc (a i) (b i)) :=
    qpi F a b a₀ b₀ hchain hsource ju hdisjoint hcover i hs
  refine ⟨?_, ?_, ?_⟩
  · by_contra hn
    exact (not_le.mpr hc.1) ((hiff ⟨le_rfl, hab.le⟩).mp hn).1
  · by_contra hn
    exact (not_le.mpr hc.2.2) ((hiff ⟨hab.le, le_rfl⟩).mp hn).2
  · let m := (a₀ i + b₀ i) / 2
    have ham : a₀ i < m := by dsimp [m]; linarith
    have hmb : m < b₀ i := by dsimp [m]; linarith
    have hmi : m ∈ Icc (a i) (b i) := ⟨hc.1.le.trans ham.le, hmb.le.trans hc.2.2.le⟩
    have hm0 : (m, 0) ∈ (F i).source := hsource i ⟨hmi, rfl⟩
    have dfj := (hiff hmi).mpr ⟨ham.le, hmb.le⟩
    rintro ⟨x, hx, he⟩
    have cyg : h (F i (m, 0)) = c := by simpa using ju i (m, 0) hm0
    have hzero : x 0 ^ 2 = x 1 ^ 2 := by
      rw [← he, zF x (hrs hx)] at cyg
      linarith
    have hxo : x ∉ aiU r := fun hxo => dfj ⟨x, hxo, he⟩
    obtain ⟨j, rfl⟩ := (iG1 hr).subset ⟨⟨hx, hxo⟩, hzero⟩
    have j6 : F i (m, 0) ∈ ({F i (a₀ i, 0), F i (b₀ i, 0)} : Set M) :=
      (rP i).subset ⟨⟨j, he⟩, (m, 0), ⟨⟨ham.le, hmb.le⟩, rfl⟩, rfl⟩
    have ha0 : (a₀ i, 0) ∈ (F i).source :=
      hsource i ⟨⟨hc.1.le, hc.2.1.le.trans hc.2.2.le⟩, rfl⟩
    have hb0 : (b₀ i, 0) ∈ (F i).source :=
      hsource i ⟨⟨hc.1.le.trans hc.2.1.le, hc.2.2.le⟩, rfl⟩
    rcases mem_insert_iff.mp j6 with heq | heq
    · have hh := congrArg Prod.fst ((F i).injOn hm0 ha0 heq)
      exact ham.ne' hh
    · have hh := congrArg Prod.fst ((F i).injOn hm0 hb0 (mem_singleton_iff.mp heq))
      exact hmb.ne hh
end Poincare.Manifold.kG.ahp
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qa E] [Qb ℝ E] {n : ℕ}
theorem fqK (P : ℤ → E) (i : ℤ) {t : ℝ}
    (ht : t ∈ Icc (i : ℝ) ((i : ℝ) + 1)) :
    aFU abs P t = P i + (t - i) • (P (i + 1) - P i) := by
  let j : ℤ := ⌊t + 1 / 2⌋
  have cku : (j : ℝ) ≤ t + 1 / 2 := Int.floor_le _
  have cGq : t + 1 / 2 < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have hji : i ≤ j := by
    have h : (i : ℝ) - 1 < j := by linarith [ht.1]
    have h' : i - 1 < j := by exact_mod_cast h
    omega
  have hij : j ≤ i + 1 := by
    have h : (j : ℝ) < i + 2 := by linarith [ht.2]
    have h' : j < i + 2 := by exact_mod_cast h
    omega
  change aIp abs (P j) (P j - P (j - 1)) (P (j + 1) - P j) (t - j) = _
  rcases (show j = i ∨ j = i + 1 by omega) with rfl | hj
  · rw [aIp, abs_of_nonneg (by linarith [ht.1])]
    module
  · rw [hj, aIp, Int.cast_add, Int.cast_one,
      abs_of_nonpos (by linarith [ht.2])]
    simp only [add_sub_cancel_right]
    module
theorem zvA {ρ : ℝ → ℝ} {δ : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hδ : 0 ≤ δ) (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ) (t : ℝ) :
    dist (aQK ρ N t) (aQK abs N t) ≤ δ / 4 := by
  let i : ℤ := ⌊t + 1 / 2⌋
  let u := bQt N i - bQt N (i - 1)
  let v := bQt N (i + 1) - bQt N i
  have hu : 1 / 2 ≤ u ∧ u ≤ 1 := by
    simpa only [u, sub_add_cancel] using mpd hN (i - 1)
  have hv : 1 / 2 ≤ v ∧ v ≤ 1 := mpd hN i
  have huv : |v - u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
  have hf : 0 ≤ (ρ (t - i) - |t - i|) / 2 := by linarith [(hbound (t - i)).1]
  have hf' : (ρ (t - i) - |t - i|) / 2 ≤ δ / 2 := by linarith [(hbound (t - i)).2]
  have heq : aQK ρ N t - aQK abs N t =
      ((ρ (t - i) - |t - i|) / 2) * (v - u) := by
    simp only [aQK, aFU, aIp, smul_eq_mul, u, v, i]
    ring
  rw [Real.dist_eq, heq, abs_mul, abs_of_nonneg hf]
  calc
    _ ≤ (δ / 2) * (1 / 2) := mul_le_mul hf' huv (abs_nonneg _) (by linarith)
    _ = δ / 4 := by ring
theorem zvB {N : ℕ} [NeZero N] (p : Polygon E N)
    {ρ : ℝ → ℝ} {δ B : ℝ} (hδ : 0 < δ) (aqE : δ < 1 / 2)
    (htail : ∀ s, δ ≤ |s| → ρ s = |s|)
    (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ)
    (hρ : Differentiable ℝ ρ) (hder : ∀ s, |deriv ρ s| ≤ 1)
    (hB : ∀ i, ‖p i‖ ≤ B) (t : ℝ) :
    ‖deriv (aL6 ρ p) t‖ ≤ 2 * B := by
  let i : ℤ := ⌊t + 1 / 2⌋
  let P : ℤ → E := fun j => p (aFV N j)
  have c3J : (i : ℝ) ≤ t + 1 / 2 := Int.floor_le _
  have f2I : t + 1 / 2 < (i : ℝ) + 1 := Int.lt_floor_add_one _
  have ht : t ∈ Ioo ((i : ℝ) - 1 + δ) ((i : ℝ) + 1 - δ) := by
    constructor <;> linarith
  change ‖deriv (aFU ρ P) t‖ ≤ _
  rw [qog _ hδ aqE htail hbound hρ i ht,
    (ezr _ _ _ (hρ (t - i))).deriv]
  have hl : 0 ≤ (1 - deriv ρ (t - i)) / 2 := by linarith [(abs_le.mp (hder (t - i))).2]
  have hr : 0 ≤ (1 + deriv ρ (t - i)) / 2 := by linarith [(abs_le.mp (hder (t - i))).1]
  have hleft : ‖P i - P (i - 1)‖ ≤ 2 * B :=
    (norm_sub_le _ _).trans (by linarith [hB (aFV N i), hB (aFV N (i - 1))])
  have hright : ‖P (i + 1) - P i‖ ≤ 2 * B :=
    (norm_sub_le _ _).trans (by linarith [hB (aFV N (i + 1)), hB (aFV N i)])
  calc
    _ ≤ ‖((1 - deriv ρ (t - i)) / 2) • (P i - P (i - 1))‖ +
        ‖((1 + deriv ρ (t - i)) / 2) • (P (i + 1) - P i)‖ := norm_add_le _ _
    _ = (1 - deriv ρ (t - i)) / 2 * ‖P i - P (i - 1)‖ +
        (1 + deriv ρ (t - i)) / 2 * ‖P (i + 1) - P i‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl, abs_of_nonneg hr]
    _ ≤ (1 - deriv ρ (t - i)) / 2 * (2 * B) +
        (1 + deriv ρ (t - i)) / 2 * (2 * B) :=
      add_le_add (mul_le_mul_of_nonneg_left hleft hl) (mul_le_mul_of_nonneg_left hright hr)
    _ = 2 * B := by ring
theorem mpe {N : ℕ} [NeZero N] (p : Polygon E N)
    (i : Fin N) {t : ℝ} (ht : t ∈ Icc (i : ℝ) ((i : ℝ) + 1)) :
    anj p t = p i + (t - i) • (p (finRotate N i) - p i) := by
  rw [drT p (i : ℤ) (by exact_mod_cast ht), cKO]
  simp only [Int.cast_natCast, Polygon.edgePath, AffineMap.lineMap_apply_module']
  module
theorem zvC (p : Polygon E (n + 4))
    (hmid : p (Fin.last (n + 3)) =
      midpoint ℝ (p (Fin.last (n + 2)).castSucc) (p 0)) {t : ℝ}
    (ht : t ∈ Icc 0 ((n + 4 : ℕ) : ℝ)) :
    anj (cvN p (Fin.last (n + 3)))
      (aQK abs (n + 4) t) = anj p t := by
  let i : ℤ := min ⌊t⌋ (n + 3)
  have hfloor : 0 ≤ ⌊t⌋ := Int.floor_nonneg.mpr ht.1
  have hi : 0 ≤ i := le_min hfloor (by omega)
  have hin : i ≤ n + 3 := min_le_right _ _
  have hit : (i : ℝ) ≤ t := (Int.cast_le.mpr (min_le_left _ _)).trans (Int.floor_le _)
  have hti : t ≤ (i : ℝ) + 1 := by
    by_cases h : ⌊t⌋ ≤ n + 3
    · dsimp [i]
      rw [min_eq_left h]
      exact (Int.lt_floor_add_one t).le
    · have heq : i = n + 3 := min_eq_right (by omega)
      rw [heq]
      push_cast
      have := ht.2
      push_cast at this
      linarith
  have eeA : t ∈ Icc (i : ℝ) ((i : ℝ) + 1) := ⟨hit, hti⟩
  have hc := fqK (bQt (n + 4)) i eeA
  change aQK abs (n + 4) t = _ at hc
  by_cases hret : i < n + 2
  · have hcl : aQK abs (n + 4) t = t := by
      rw [hc, dGJ hi (by omega),
        dGJ (by omega) (by omega)]
      simp only [Int.cast_add, Int.cast_one, smul_eq_mul]
      ring
    rw [hcl, drT _ i eeA,
      drT _ i eeA]
    simp only [Polygon.edgePath, AffineMap.lineMap_apply_module', ← eYc]
    rw [iGR p hi (by omega),
      iGR p (by omega) (by omega)]
  · have hq (s : ℝ) (hs : s ∈ Icc ((n : ℝ) + 2) ((n : ℝ) + 3)) :
        anj (cvN p (Fin.last (n + 3))) s =
          p (Fin.last (n + 2)).castSucc + (s - ((n : ℝ) + 2)) •
            (p 0 - p (Fin.last (n + 2)).castSucc) := by
      rw [mpe _ (Fin.last (n + 2)) (by
        simp only [Fin.val_last, Nat.cast_add, Nat.cast_ofNat]
        constructor <;> linarith [hs.1, hs.2]), finRotate_last]
      simp only [iGS, Fin.castSucc_zero, Fin.val_last,
        Nat.cast_add, Nat.cast_ofNat]
    rcases (show i = n + 2 ∨ i = n + 3 by omega) with hi2 | hi3
    · have hcl : aQK abs (n + 4) t = (n : ℝ) + 2 +
          (t - ((n : ℝ) + 2)) / 2 := by
        rw [hc, hi2, dGJ (by omega) (by omega)]
        rw [show (n : ℤ) + 2 + 1 = (n + 4 : ℕ) - 1 by omega,
          iGT (by omega)]
        simp only [Int.cast_add, Int.cast_natCast, Int.cast_ofNat, Nat.cast_add,
          Nat.cast_ofNat, smul_eq_mul]
        ring
      have hct : aQK abs (n + 4) t ∈ Icc ((n : ℝ) + 2) ((n : ℝ) + 3) := by
        rw [hcl]
        rw [hi2] at hit hti
        push_cast at hit hti
        constructor <;> linarith
      rw [hq _ hct, mpe _ (Fin.last (n + 2)).castSucc (by
        simpa only [hi2, Fin.val_castSucc, Fin.val_last, Nat.cast_add,
          Nat.cast_ofNat, Int.cast_add, Int.cast_natCast, Int.cast_ofNat] using eeA)]
      have cHf : finRotate (n + 4) (Fin.last (n + 2)).castSucc = Fin.last (n + 3) := by
        exact finRotate_of_lt (by omega)
      rw [cHf, hcl, hmid, midpoint_eq_smul_add, invOf_eq_inv]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_ofNat]
      module
    · have hcl : aQK abs (n + 4) t = (n : ℝ) + 5 / 2 +
          (t - ((n : ℝ) + 3)) / 2 := by
        rw [hc, hi3]
        rw [show (n : ℤ) + 3 = (n + 4 : ℕ) - 1 by omega,
          iGT (by omega), sub_add_cancel]
        have hz : bQt (n + 4) 0 = 0 := by
          simpa only [Int.cast_zero] using
            dGJ (N := n + 4) (j := 0) (by omega) (by omega)
        have mpf : bQt (n + 4) ((n + 4 : ℕ) : ℤ) = ((n + 4 : ℕ) : ℝ) - 1 := by
          simpa only [zero_add, hz] using j5o (show 0 < n + 4 by omega) 0
        rw [mpf]
        simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_ofNat, Nat.cast_add,
          Nat.cast_ofNat, smul_eq_mul]
        ring
      have hct : aQK abs (n + 4) t ∈ Icc ((n : ℝ) + 2) ((n : ℝ) + 3) := by
        rw [hcl]
        rw [hi3] at hit hti
        push_cast at hit hti
        constructor <;> linarith
      rw [hq _ hct, mpe _ (Fin.last (n + 3)) (by
        simpa only [hi3, Fin.val_last, Nat.cast_add, Nat.cast_ofNat,
          Int.cast_add, Int.cast_natCast, Int.cast_ofNat] using eeA), finRotate_last,
        hcl, hmid, midpoint_eq_smul_add, invOf_eq_inv]
      simp only [Fin.val_last, Nat.cast_add, Nat.cast_ofNat]
      module
theorem mpg {N : ℕ} [NeZero N] (p : Polygon E N)
    {ρ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (aqE : δ < 1 / 2)
    (htail : ∀ s, δ ≤ |s| → ρ s = |s|)
    (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ) (hρ : Qq ℝ ∞ ρ) :
    Qq ℝ ∞ (aL6 ρ p) := by
  have hP (i : Fin N) : Qq ℝ ∞ (fun _ : ℝ => p i) := contDiff_const
  have hs : Qq ℝ ∞ (fun x : ℝ × ℝ => aL6 ρ p x.2) :=
    qnJ (p := fun _ : ℝ => p) hδ aqE htail hbound hρ hP
  have hc := hs.comp (show ContDiff ℝ ∞ (fun t : ℝ => ((0 : ℝ), t)) from
    contDiff_const.prodMk contDiff_id)
  convert hc using 1
  rfl
theorem zvD (p : Polygon E (n + 4))
    (hmid : p (Fin.last (n + 3)) =
      midpoint ℝ (p (Fin.last (n + 2)).castSucc) (p 0))
    {ρ : ℝ → ℝ} {δ B : ℝ} (hδ : 0 < δ) (aqE : δ < 1 / 2)
    (htail : ∀ s, δ ≤ |s| → ρ s = |s|)
    (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ)
    (hρ : Qq ℝ ∞ ρ) (hder : ∀ s, |deriv ρ s| ≤ 1)
    (hB : ∀ i, ‖p i‖ ≤ B) {t : ℝ} (ht : t ∈ Icc 0 ((n + 4 : ℕ) : ℝ)) :
    dist (aL6 ρ (cvN p (Fin.last (n + 3)))
      (aQK ρ (n + 4) t)) (anj p t) ≤ 3 * δ * B := by
  let q := cvN p (Fin.last (n + 3))
  have hB0 : 0 ≤ B := (norm_nonneg (p 0)).trans (hB 0)
  have hBq (i : Fin (n + 3)) : ‖q i‖ ≤ B := by
    dsimp [q]
    rw [iGS]
    exact hB i.castSucc
  have hs := mpg q hδ aqE htail hbound hρ
  have aJy : dist (aL6 ρ q (aQK ρ (n + 4) t))
      (aL6 ρ q (aQK abs (n + 4) t)) ≤
        2 * B * dist (aQK ρ (n + 4) t) (aQK abs (n + 4) t) := by
    rw [dist_eq_norm, dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_deriv_le
      (fun s _ => hs.differentiable (by simp) s)
      (fun s _ => zvB q hδ aqE htail hbound
        (hρ.differentiable (by simp)) hder hBq s)
      convex_univ (mem_univ _) (mem_univ _)
  have qoh : dist (aL6 ρ q (aQK ρ (n + 4) t))
      (aL6 ρ q (aQK abs (n + 4) t)) ≤ 2 * B * (δ / 4) :=
    aJy.trans (mul_le_mul_of_nonneg_left
      (zvA (by omega) hδ.le hbound t) (by positivity))
  have zL := mo0 q hδ aqE htail hbound hBq
    (aQK abs (n + 4) t)
  have hlin := zvC p hmid ht
  change anj q (aQK abs (n + 4) t) = _ at hlin
  rw [hlin] at zL
  have htri := dist_triangle
    (aL6 ρ q (aQK ρ (n + 4) t))
    (aL6 ρ q (aQK abs (n + 4) t)) (anj p t)
  change dist (aL6 ρ q (aQK ρ (n + 4) t)) _ ≤ _
  nlinarith [mul_nonneg hδ.le hB0]
end Poincare.Manifold.kG.Plane
end
section
namespace AbstractSimplicialComplex
variable {ι : Type*} [Fintype ι] [Qe ι] (A : AbstractSimplicialComplex ι)
noncomputable def gbM {u v : ι} (w : A.pZ.Walk u v) :
    Path (A.toPreAbstractSimplicialComplex.cWh u (A.singleton_mem u))
      (A.toPreAbstractSimplicialComplex.cWh v (A.singleton_mem v)) :=
  w.bpC (fun u => A.toPreAbstractSimplicialComplex.cWh u
    (A.singleton_mem u)) (fun h => A.gbL h)
theorem abDO
    (c : A.toPreAbstractSimplicialComplex.aAa)
    {u v : ι} (w : A.pZ.Walk u v) (b : ZMod 2) :
    ∃ L : Path
      ((c.bundle.localTriv u).toOpenPartialHomeomorph.symm
        (A.toPreAbstractSimplicialComplex.cWh u (A.singleton_mem u), b))
      ((c.bundle.localTriv v).toOpenPartialHomeomorph.symm
        (A.toPreAbstractSimplicialComplex.cWh v (A.singleton_mem v),
          b + c.dZL w)),
      ∀ t, c.bundle.proj (L t) = A.gbM w t := by
  induction w generalizing b with
  | nil =>
    refine ⟨(Path.refl _).cast rfl (by simp [PreAbstractSimplicialComplex.aAa.dZL]), ?_⟩
    intro t
    rfl
  | cons h w ih =>
    obtain ⟨P, hP⟩ := A.abDP c h b
    obtain ⟨Q, hQ⟩ := ih (b + c.value _ _)
    refine ⟨(P.trans Q).cast rfl (by
      simp only [PreAbstractSimplicialComplex.aAa.dZL, add_assoc]), ?_⟩
    intro t
    change c.bundle.proj ((P.trans Q) t) =
      ((A.gbL h).trans (A.gbM w)) t
    simp only [Path.trans_apply]
    split_ifs
    · exact hP _
    · exact hQ _
end AbstractSimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
theorem dZA
    {E : Type*} [Qa E] [Qb ℝ E]
    {K A B : SimplicialComplex ℝ E} (hAK : A ≤ K) (hBK : B ≤ K)
    (hfinite : (A.space ∩ B.space).Finite) {x : E}
    (hxA : x ∈ A.space) (hxB : x ∈ B.space) :
    x ∈ A.vertices ∧ x ∈ B.vertices := by
  classical
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hxA
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hxB
  have hxu : x ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
    simpa only [Finset.coe_inter] using
      K.inter_subset_convexHull (hAK hs) (hBK ht) ⟨hxs, hxt⟩
  have hne : (s ∩ t).Nonempty :=
    Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hxu⟩)
  have huA : s ∩ t ∈ A.faces := A.down_closed hs Finset.inter_subset_left hne
  have huB : s ∩ t ∈ B.faces := B.down_closed ht Finset.inter_subset_right hne
  have cQ : MapsTo id (convexHull ℝ ((s ∩ t : Finset E) : Set E))
      (A.space ∩ B.space) :=
    fun _ hy => ⟨A.convexHull_subset_space huA hy, B.convexHull_subset_space huB hy⟩
  have heq : s ∩ t = {x} := by
    apply Finset.eq_singleton_iff_nonempty_unique_mem.mpr
    refine ⟨hne, ?_⟩
    intro y hy
    exact (convex_convexHull ℝ ((s ∩ t : Finset E) : Set E)).isPreconnected.constant_of_mapsTo
      hfinite.isDiscrete continuousOn_id cQ (subset_convexHull ℝ _ hy) hxu
  constructor
  · change {x} ∈ A.faces
    rwa [heq] at huA
  · change {x} ∈ B.faces
    rwa [heq] at huB
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E] [Qe E]
  {K : SimplicialComplex ℝ E} {f : E → ℝ}
theorem n9.abuw (hf : K.n9 f)
    (p : E) (r : ℝ) (ab8 : K.jZ p = K) (hp : r < f p)
    (aeu : ∀ v ∈ K.vertices, r ≤ f v) :
    K.space ∩ {x | f x = r} ⊆ (K.link p).space := by
  have hneg : K.n9 (fun x => -f x) :=
    hf.postcomp (-ContinuousAffineMap.id ℝ ℝ)
  have ceK := hneg.m0L (-r) (by
    intro s hs
    apply Or.inl
    intro v hv
    exact neg_le_neg (aeu v (K.down_closed hs (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v))))
  have hsub : K.ayT {x | -r ≤ -f x} ≤ K.link p := by
    intro s hs
    have hcone : s ∈ (K.jZ p).faces := ab8.symm ▸ hs.1
    refine ⟨hs.1, ?_, hcone.2⟩
    intro hps
    have h := hs.2 p hps
    change -r ≤ -f p at h
    linarith
  rintro x ⟨hx, hfx⟩
  apply zV hsub
  rw [ceK]
  exact ⟨hx, by change -r ≤ -f x; rw [hfx]⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
theorem abx0
    {E X Y : Type*} [Qa E] [Qb ℝ E]
    [Qc X] [Qc Y]
    (K : SimplicialComplex ℝ E) {C : Set X} (H : C ≃ₜ K.space)
    (g : E → C) (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {S : Set E} (hSK : S ⊆ K.space) (x : K.space)
    {V : Set K.space} (hV : IsOpen V) (hxV : x ∈ V)
    (hVS : Subtype.val '' V ⊆ S) (hxC : (g x : X) ∈ interior C)
    (B : Qd X Y)
    (hsource : MapsTo (fun z => (g z : X)) S B.source) :
    InjOn (fun z => B (g z)) S ∧
      (∃ O : Set X, IsOpen O ∧ (g x : X) ∈ O ∧
        O ⊆ interior C ∩ B.source ∧
        O ⊆ (fun z => (g z : X)) '' S) ∧
      B (g x) ∈ interior ((fun z => B (g z)) '' S) := by
  have hxS : (x : E) ∈ S := hVS ⟨x, hxV, rfl⟩
  have hHgx : H (g x) = x := by
    have h : g x = H.symm x := Subtype.ext (hg x)
    rw [h, H.apply_symm_apply]
  obtain ⟨U, hU, hUV⟩ := isOpen_induced_iff.mp (hV.preimage H.continuous)
  have hxU : (g x : X) ∈ U := by
    have h : g x ∈ H ⁻¹' V := by
      change H (g x) ∈ V
      rw [hHgx]
      exact hxV
    rw [← hUV] at h
    exact h
  let O := U ∩ (interior C ∩ B.source)
  have hO : IsOpen O := hU.inter (isOpen_interior.inter B.open_source)
  have xQ : (g x : X) ∈ O := ⟨hxU, hxC, hsource hxS⟩
  have hOS : O ⊆ (fun z => (g z : X)) '' S := by
    intro y hy
    let yC : C := ⟨y, interior_subset hy.2.1⟩
    have hyV : H yC ∈ V := by
      change yC ∈ H ⁻¹' V
      rw [← hUV]
      exact hy.1
    refine ⟨H yC, hVS ⟨H yC, hyV, rfl⟩, ?_⟩
    exact (hg (H yC)).trans (congrArg Subtype.val (H.symm_apply_apply yC))
  refine ⟨?_, ⟨O, hO, xQ, fun _ hy => hy.2, hOS⟩, ?_⟩
  · intro z hz w hw hzw
    have hgw : (g z : X) = (g w : X) := B.injOn (hsource hz) (hsource hw) hzw
    have hinv : H.symm ⟨z, hSK hz⟩ = H.symm ⟨w, hSK hw⟩ :=
      Subtype.ext ((hg ⟨z, hSK hz⟩).symm.trans (hgw.trans (hg ⟨w, hSK hw⟩)))
    exact congrArg Subtype.val (H.symm.injective hinv)
  · have himage : B '' O ⊆ (fun z => B (g z)) '' S := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hzy⟩ := hOS hy
      exact ⟨z, hz, congrArg B hzy⟩
    exact interior_maximal himage
      (B.isOpen_image_of_subset_source hO (fun _ hy => hy.2.2))
      (mem_image_of_mem B xQ)
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
theorem m1S
    {E : Type*} [Qa E] [Qb ℝ E] [Qe E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → ℝ} (hf : K.n9 f) (A : Set E)
    (hzero : ∀ v ∈ K.vertices, v ∉ A → f v = 0)
    (x : K.space) (hx : f x ≠ 0) :
    ∃ p ∈ K.vertices, p ∈ A ∧
      ∃ V : Set K.space, IsOpen V ∧ x ∈ V ∧
        Subtype.val '' V ⊆ (K.jZ p).space := by
  classical
  obtain ⟨s, hs, hxs, _, V, hV, hxV, hVS⟩ :=
    K.gSk hK x
  have aeG : ∃ p ∈ s, p ∈ A := by
    by_contra h
    simp only [not_exists, not_and] at h
    obtain ⟨a, ha⟩ := hf s hs
    have am4 : (s : Set E) ⊆ a ⁻¹' {0} := by
      intro p hp
      change a p = 0
      rw [← ha (subset_convexHull ℝ _ hp)]
      exact hzero p (K.down_closed hs (Finset.singleton_subset_iff.mpr hp)
        (Finset.singleton_nonempty p)) (h p hp)
    have hax : a x = 0 := convexHull_min am4
      ((convex_singleton (0 : ℝ)).affine_preimage a.toAffineMap) hxs
    exact hx ((ha hxs).trans hax)
  obtain ⟨p, hps, hpA⟩ := aeG
  have ab8 : K.ags s ≤ K.jZ p := by
    intro t ht
    refine ⟨ht.1, K.down_closed ht.2 ?_ (Finset.insert_nonempty p t)⟩
    exact Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union.mpr (Or.inl hps), Finset.subset_union_right⟩
  exact ⟨p, K.down_closed hs (Finset.singleton_subset_iff.mpr hps)
    (Finset.singleton_nonempty p), hpA, V, hV, hxV,
    hVS.trans (zV ab8)⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qe E]
  [Qa F] [Qb ℝ F] [Qe F]
  {K : SimplicialComplex ℝ E} {f : E → F}
noncomputable def n9.q3P
    (hf : K.n9 f) (hinj : InjOn f K.space)
    (hK : K.faces.Finite) {s : Finset E} (hs : s ∈ K.faces) :
    (K.aaQ s).space ≃ₜ ((hf.afc hinj).aaQ (s.image f)).space := by
  let hfL : (K.aaQ s).n9 f := fun t ht => hf t ht.1
  have hle : K.aaQ s ≤ K := fun _ ht => ht.1
  let bjP : InjOn f (K.aaQ s).space := hinj.mono (zV hle)
  exact (hfL.homeomorphImage (cwM hK s) bjP).trans
    (Homeomorph.setCongr (hf.gVo hinj hs).1.symm)
end Geometry.SimplicialComplex
end
section
open PreAbstractSimplicialComplex.afK
namespace AbstractSimplicialComplex
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Qe ι]
  (K : AbstractSimplicialComplex ι) (A : AbstractSimplicialComplex κ)
local notation "KA" => K.toPreAbstractSimplicialComplex
local notation "AA" => A.toPreAbstractSimplicialComplex
theorem abf2 (k : ℕ)
    (hconn : K.pZ.Connected)
    (hrank : Module.finrank (ZMod 2) (LinearMap.ker (ak5 KA)) ≤
      Module.finrank (ZMod 2) (LinearMap.range (apR KA)) + k)
    (htop : Module.finrank (ZMod 2) (LinearMap.ker (ak5 AA).dualMap) =
      Module.finrank (ZMod 2) (LinearMap.ker (apR AA)))
    (hbound : Module.finrank (ZMod 2) (LinearMap.ker (ak5 AA).dualMap) +
        Nat.card (bgo KA) ≤
      Module.finrank (ZMod 2) (LinearMap.ker (ak5 KA).dualMap) + 1)
    (hcount : 2 * Nat.card ι + 2 * Nat.card (Triangle KA) + Nat.card (Edge AA) =
      2 * Nat.card (Edge KA) + 2 * Nat.card (bgo KA) +
        Nat.card κ + Nat.card (Triangle AA)) :
    Module.finrank (ZMod 2) (LinearMap.ker (ak5 AA)) ≤
      Module.finrank (ZMod 2) (LinearMap.range (apR AA)) + 2 * k := by
  classical
  have hK0 := (apR KA).finrank_range_add_finrank_ker
  rw [K.f9e hconn, Module.finrank_pi] at hK0
  have hK1 := (ak5 KA).finrank_range_add_finrank_ker
  have hK2 := (ak5 KA).dualMap.finrank_range_add_finrank_ker
  have hA0 := (apR AA).finrank_range_add_finrank_ker
  have hA1 := (ak5 AA).finrank_range_add_finrank_ker
  have hA2 := (ak5 AA).dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range,
    Subspace.dual_finrank_eq, Module.finrank_pi] at hK2 hA2
  rw [Module.finrank_pi] at hK1 hA0 hA1
  rw [htop] at hA2 hbound
  simp only [Nat.card_eq_fintype_card] at hcount hbound
  omega
end AbstractSimplicialComplex
namespace Submodule
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
abbrev Subquotient (S T : Submodule F V) := S ⧸ T.comap S.subtype
theorem abf3 [FiniteDimensional F V]
    (S T : Submodule F V) (hTS : T ≤ S) (k : ℕ)
    (hrank : Module.finrank F S ≤ Module.finrank F T + k) :
    Module.finrank F (Subquotient S T) ≤ k := by
  have hdim := (comapSubtypeEquivOfLe hTS).finrank_eq
  have hquot := (T.comap S.subtype).finrank_quotient_add_finrank
  rw [hdim] at hquot
  change Module.finrank F (S ⧸ T.comap S.subtype) ≤ k
  omega
end Submodule
namespace PreAbstractSimplicialComplex.afK
variable {ι : Type*} [Fintype ι] (A : Qh ι)
theorem q7E (k : ℕ)
    (hrank : Module.finrank (ZMod 2) (LinearMap.ker (ak5 A)) ≤
      Module.finrank (ZMod 2) (LinearMap.range (apR A)) + k) :
    Module.finrank (ZMod 2) (LinearMap.ker (apR A).dualMap) ≤
      Module.finrank (ZMod 2) (LinearMap.range (ak5 A).dualMap) + k := by
  classical
  have h0 := (apR A).dualMap.finrank_range_add_finrank_ker
  have h1 := (ak5 A).finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range,
    Subspace.dual_finrank_eq, Module.finrank_pi] at h0
  rw [Module.finrank_pi] at h1
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range]
  omega
theorem abf4 (k : ℕ)
    (hrank : Module.finrank (ZMod 2) (LinearMap.ker (ak5 A)) ≤
      Module.finrank (ZMod 2) (LinearMap.range (apR A)) + k) :
    Module.finrank (ZMod 2)
      (Submodule.Subquotient (LinearMap.ker (apR A).dualMap)
        (LinearMap.range (ak5 A).dualMap)) ≤ k := by
  classical
  have hle : LinearMap.range (ak5 A).dualMap ≤
      LinearMap.ker (apR A).dualMap := by
    rintro z ⟨b, rfl⟩
    apply LinearMap.ext
    intro v
    change b (ak5 A (apR A v)) = 0
    rw [dgW, map_zero]
  exact Submodule.abf3 _ _ hle k
    (q7E A k hrank)
end PreAbstractSimplicialComplex.afK
end
section
open scoped BigOperators
namespace PreAbstractSimplicialComplex.afK
theorem gTS {κ : Type*} [Fintype κ] [Qe κ]
    (c : Module.Dual (ZMod 2) (κ → ZMod 2)) (f : κ → ZMod 2) :
    c f = ∑ q : κ, f q * c (Pi.single q 1) := by
  calc
    c f = c (∑ q : κ, Pi.single q (f q)) :=
      congrArg c (Finset.univ_sum_single f).symm
    _ = ∑ q : κ, c (Pi.single q (f q)) := by rw [map_sum]
    _ = ∑ q : κ, f q * c (Pi.single q 1) := by
      apply Finset.sum_congr rfl
      intro q _
      have af9 : Pi.single q (f q) = f q • Pi.single q (1 : ZMod 2) := by
        rw [← Pi.single_smul']
        simp only [smul_eq_mul, mul_one]
      rw [af9, map_smul, smul_eq_mul]
variable {ι : Type*} [Fintype ι] (A : Qh ι)
open Classical in
theorem abhA (t : Triangle A) (q : bgo A) :
    cMk A (Pi.single t 1) q = if t.val ⊆ q.val then 1 else 0 := by
  rw [mQd, Finset.sum_pi_single']
  simp only [f8E, Finset.mem_filter, Finset.mem_univ, true_and]
open Classical in
theorem aa26
    (c : Module.Dual (ZMod 2) (bgo A → ZMod 2)) (t : Triangle A) :
    (cMk A).dualMap c (Pi.single t 1) =
      ∑ q ∈ cED A t, c (Pi.single q 1) := by
  classical
  change c (cMk A (Pi.single t 1)) = _
  rw [gTS]
  simp_rw [abhA]
  rw [cED, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  by_cases htq : t.val ⊆ q.val <;> simp only [htq, ite_true, ite_false, one_mul, zero_mul]
open Classical in
theorem aa27
    (c : Module.Dual (ZMod 2) (bgo A → ZMod 2)) (r : ZMod 2)
    (h : ∀ q : bgo A, c (Pi.single q 1) = r) :
    c = r • eCP A := by
  apply LinearMap.ext
  intro f
  change c f = r * eCP A f
  rw [gTS, q8K, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [h q, mul_comm]
open Classical in
theorem q1s (B : Triangle A → Prop) (t : Triangle A) :
    eCQ A B (Pi.single t 1) = if B t then 1 else 0 := by
  rw [kkj, Finset.sum_pi_single']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
end PreAbstractSimplicialComplex.afK
end
section
open Set PreAbstractSimplicialComplex.afK
namespace PreAbstractSimplicialComplex.afK
variable {ι : Type*}
def dt4 (A : Qh ι) : SimpleGraph (bgo A) where
  Adj q r := q ≠ r ∧ ∃ t : Triangle A, t.val ⊆ q.val ∧ t.val ⊆ r.val
  symm := ⟨by
    rintro q r ⟨hqr, t, htq, htr⟩
    exact ⟨Ne.symm hqr, t, htr, htq⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
end PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [Qe E] (K : SimplicialComplex ℝ E)
theorem aa3d
    (hpure : ∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 4)
    (hconn : K.lJ.pZ.Preconnected)
    (abz : ∀ s ∈ K.faces, s.card < 3 →
      (K.aaQ s).lJ.pZ.Preconnected) :
    (dt4 K.toPreAbstractSimplicialComplex).Preconnected := by
  intro q r
  let G := dt4 K.toPreAbstractSimplicialComplex
  have heq : G.Reachable q q = G.Reachable q r := by
    apply K.aa3e (fun u => G.Reachable q u) hpure hconn abz
    intro t ht htc u v htu htv
    by_cases huv : u = v
    · rw [huv]
    · have hadj : G.Adj u v := ⟨huv, ⟨t, ht, htc⟩, htu, htv⟩
      exact propext ⟨fun h => h.trans hadj.reachable,
        fun h => h.trans hadj.reachable.symm⟩
  exact heq ▸ SimpleGraph.Reachable.refl q
theorem aa3f
    (hpure : ∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 4)
    (hconn : K.lJ.pZ.Connected)
    (abz : ∀ s ∈ K.faces, s.card < 3 →
      (K.aaQ s).lJ.pZ.Preconnected) :
    (dt4 K.toPreAbstractSimplicialComplex).Connected := by
  obtain ⟨v⟩ := hconn.nonempty
  obtain ⟨t, ht, _, htc⟩ := hpure _ v.property
  let : Nonempty (bgo K.toPreAbstractSimplicialComplex) := ⟨⟨t, ht, htc⟩⟩
  exact ⟨K.aa3d hpure hconn.preconnected abz⟩
variable [FiniteDimensional ℝ E]
theorem aa15
    (hK : K.faces.Finite)
    (hpure : ∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 4)
    (hconn : IsConnected K.space)
    (abz : ∀ s ∈ K.faces, s.card < 3 → IsConnected (K.aaQ s).space) :
    (dt4 K.toPreAbstractSimplicialComplex).Connected := by
  apply K.aa3f hpure
    (K.bns hK hconn)
  intro s hs hsc
  exact ((K.aaQ s).bns
    (cwM hK s) (abz s hs hsc)).preconnected
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem fF.q1t
    {f : ℝ → E} (hf : fF f (Icc (0 : ℝ) 1))
    (P : Finset E) (hP : (P : Set E) ⊆ f '' Icc (0 : ℝ) 1) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧
      K.space = f '' Icc (0 : ℝ) 1 ∧
      (∀ s ∈ K.faces, s.card ≤ 2) ∧ (P : Set E) ⊆ K.vertices := by
  classical
  obtain ⟨L, hL, hLI, hfL⟩ := hf
  have hdim (s : Finset ℝ) (hs : s ∈ L.faces) : s.card ≤ 2 := by
    have h := (L.indep hs).card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa only [Fintype.card_coe, Module.finrank_self, Nat.reduceAdd] using h
  obtain ⟨J, hJ, hJs, q7⟩ := hfL.a9z hL
  have himage : J.space = f '' Icc (0 : ℝ) 1 := hJs.trans (congrArg (f '' ·) hLI)
  have e1N (s : Finset E) (hs : s ∈ J.faces) : s.card ≤ 2 := by
    obtain ⟨t, ht, _, hcard⟩ := q7 s hs
    exact hcard.trans (hdim t ht)
  obtain ⟨K, hK, hKJ, hPK⟩ := J.e1E hJ P
    (fun x hx => himage.symm ▸ hP hx)
  refine ⟨K, hK, hKJ.aaN.trans himage, ?_, hPK⟩
  intro s hs
  obtain ⟨t, ht, hst⟩ := hKJ.bDU s hs
  have hspan : (s : Set E) ⊆ affineSpan ℝ (t : Set E) :=
    (subset_convexHull ℝ _).trans (hst.trans (convexHull_subset_affineSpan _))
  exact ((K.indep hs).card_le_card_of_subset_affineSpan hspan).trans (e1N t ht)
end Geometry
end
section
open Set unitInterval
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
structure aCl (C P : Set E) (ε : ℝ) where
  map : I → E ≃ₜ E
  continuous_map : Qi (fun p : I × E => map p.1 p.2)
  continuous_symm : Qi (fun p : I × E => (map p.1).symm p.2)
  zero : ∀ x, map 0 x = x
  outside : ∀ t x, x ∉ interior C → map t x = x
  a4Q : ∀ t x, x ∈ P → map t x = x
  carrier : ∀ t, map t '' C = C
  bno : ∀ t, ∃ e : C ≃ₜ C, e.f8 ∧ ∀ x : C, (e x : E) = map t x
  small : ∀ t x, dist (map t x) x < ε
namespace aCl
noncomputable def refl (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    (P : Set E) {ε : ℝ} (hε : 0 < ε) : aCl J.space P ε where
  map _ := Homeomorph.refl E
  continuous_map := continuous_snd
  continuous_symm := continuous_snd
  zero _ := rfl
  outside _ _ _ := rfl
  a4Q _ _ _ := rfl
  carrier _ := by simp
  bno _ := by
    refine ⟨Homeomorph.refl J.space, ?_, fun _ => rfl⟩
    exact ⟨id, ⟨J, hJ, rfl, J.wY (ContinuousAffineMap.id ℝ E)⟩,
      fun _ => rfl⟩
  small _ x := by
    change dist x x < ε
    simpa only [dist_self] using hε
noncomputable def trans [FiniteDimensional ℝ E]
    {C P : Set E} {ε δ : ℝ}
    (F : aCl C P ε) (G : aCl C P δ) :
    aCl C P (ε + δ) where
  map t := (F.map t).trans (G.map t)
  continuous_map := G.continuous_map.comp
    (continuous_fst.prodMk F.continuous_map)
  continuous_symm := F.continuous_symm.comp
    (continuous_fst.prodMk G.continuous_symm)
  zero x := by
    change G.map 0 (F.map 0 x) = x
    rw [F.zero, G.zero]
  outside t x hx := by
    change G.map t (F.map t x) = x
    rw [F.outside t x hx, G.outside t x hx]
  a4Q t x hx := by
    change G.map t (F.map t x) = x
    rw [F.a4Q t x hx, G.a4Q t x hx]
  carrier t := by
    change (G.map t ∘ F.map t) '' C = C
    calc
      (G.map t ∘ F.map t) '' C = G.map t '' (F.map t '' C) :=
        (image_image (G.map t) (F.map t) C).symm
      _ = C := by rw [F.carrier, G.carrier]
  bno t := by
    obtain ⟨e, he, hval⟩ := F.bno t
    obtain ⟨d, hd, aSG⟩ := G.bno t
    refine ⟨e.trans d, he.trans hd, ?_⟩
    intro x
    change (d (e x) : E) = G.map t (F.map t x)
    rw [aSG, hval]
  small t x := by
    change dist (G.map t (F.map t x)) x < ε + δ
    calc
      dist (G.map t (F.map t x)) x ≤
          dist (G.map t (F.map t x)) (F.map t x) + dist (F.map t x) x :=
        dist_triangle _ _ _
      _ < δ + ε := add_lt_add (G.small t (F.map t x)) (F.small t x)
      _ = ε + δ := add_comm _ _
end aCl
end Geometry
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
  {J Q : SimplicialComplex ℝ E} {f g : E → E}
theorem n9.f96
    (hf : J.n9 f) (hinj : InjOn f J.space)
    (hQJ : Q ≤ J) (hfix : EqOn f id Q.space) :
    Q ≤ hf.afc hinj := by
  classical
  intro s hs
  change s ∈ (hf.afc hinj).faces
  rw [hf.aq0 hinj]
  refine ⟨s, hQJ hs, ?_⟩
  calc
    s.image f = s.image id := by
      apply Finset.image_congr
      intro x hx
      exact hfix (Q.subset_space hs hx)
    _ = s := Finset.image_id
theorem n9.q8C
    (hf : J.n9 f) (hinj : InjOn f J.space)
    (hg : (hf.afc hinj).n9 g) :
    J.n9 (g ∘ f) := by
  classical
  apply hf.f98 hg
  intro s hs
  refine ⟨s.image f, ?_, ?_⟩
  · rw [hf.aq0 hinj]
    exact mem_image_of_mem _ hs
  · rw [Finset.coe_image]
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [Qe E] (K : SimplicialComplex ℝ E)
theorem aa1N
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4) (p : E) :
    ∀ s ∈ (K.aaQ {p}).faces,
      ∃ t ∈ (K.aaQ {p}).faces, s ⊆ t ∧ t.card = 3 := by
  intro s hs
  obtain ⟨t, ht, hst, htc⟩ := hpure _ hs.2.2
  have hpt : p ∈ t := hst (Finset.mem_union_left _ (Finset.mem_singleton_self p))
  have hcard : (t.erase p).card = 3 := by
    rw [Finset.card_erase_of_mem hpt, htc]
  have hne : (t.erase p).Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨t.erase p, ⟨K.down_closed ht (Finset.erase_subset _ _) hne,
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _), ?_⟩, ?_, hcard⟩
  · simpa only [Finset.singleton_union, Finset.insert_erase hpt] using ht
  · intro v hv
    exact Finset.mem_erase.mpr
      ⟨fun hvp => Finset.disjoint_singleton_left.mp hs.2.1 (hvp ▸ hv),
        hst (Finset.mem_union_right _ hv)⟩
theorem aa1M
    {p : E} {e : Finset E} (he : e ∈ (K.aaQ {p}).faces) (hec : e.card = 2) :
    {t : Finset E | t ∈ (K.aaQ {p}).faces ∧ t.card = 3 ∧ e ⊆ t}.ncard =
      (K.aaQ (insert p e)).vertices.ncard := by
  have hcount := (K.aaQ {p}).a7d e
  rw [K.khs _ _ he.2.1, Finset.singleton_union] at hcount
  simpa only [hec, Nat.reduceAdd] using hcount.symm
theorem aa1P
    (A : SimplicialComplex ℝ E) {p : E} (hp : p ∉ A.vertices) (e : Finset E) :
    insert p e ∉ A.faces := by
  intro h
  exact hp (A.down_closed h (Finset.singleton_subset_iff.mpr
    (Finset.mem_insert_self p e)) (Finset.singleton_nonempty p))
theorem aa1O
    (A : SimplicialComplex ℝ E) (hAK : A ≤ K)
    (hpure : ∀ s ∈ A.faces, ∃ t ∈ A.faces, s ⊆ t ∧ t.card = 3)
    {p : E} (hp : p ∈ A.vertices) :
    ∃ e ∈ (K.aaQ {p}).faces, e.card = 2 ∧ insert p e ∈ A.faces := by
  obtain ⟨t, ht, hpt, htc⟩ := hpure {p} hp
  have hpmem : p ∈ t := hpt (Finset.mem_singleton_self p)
  have hec : (t.erase p).card = 2 := by
    rw [Finset.card_erase_of_mem hpmem, htc]
  have hne : (t.erase p).Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨t.erase p, ⟨K.down_closed (hAK ht) (Finset.erase_subset _ _) hne,
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _), ?_⟩, hec, ?_⟩
  · simpa only [Finset.singleton_union, Finset.insert_erase hpmem] using hAK ht
  · simpa only [Finset.insert_erase hpmem] using ht
end Geometry.SimplicialComplex
end
section
open Set Metric
namespace PoincareMT.aY.dO
theorem aa0I
    {E : Type*} [Qa E] [Qb ℝ E]
    {R U V : Set E} (hR : IsClosed R) (hcR : Convex ℝ R)
    (hiR : (interior R).Nonempty) (hU : IsOpen U) (hUR : U ⊆ R)
    (hV : IsOpen V) {q : R} (hqV : (q : E) ∈ V)
    (hq : (q : E) ∈ closure U)
    (cW : frontier U ∩ V ⊆ frontier R) :
    q ∈ interior (Subtype.val ⁻¹' closure U : Set R) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV q hqV
  have hUI : U ⊆ interior R := interior_maximal hUR hU
  have hconn : IsPreconnected (ball (q : E) r ∩ interior R) :=
    ((convex_ball (q : E) r).inter hcR.interior).isPreconnected
  have hdis : Disjoint (frontier U) (ball (q : E) r ∩ interior R) := by
    apply Set.disjoint_left.mpr
    intro x hx hxN
    exact (cW ⟨hx, hball hxN.1⟩).2 hxN.2
  have nZ : ((ball (q : E) r ∩ interior R) ∩ U).Nonempty := by
    obtain ⟨x, hxN, hxU⟩ := mem_closure_iff.mp hq _ isOpen_ball (mem_ball_self hr)
    exact ⟨x, ⟨hxN, hUI hxU⟩, hxU⟩
  have hsub : ball (q : E) r ∩ interior R ⊆ U :=
    hconn.aTT hU hdis nZ
  have hdense : closure (interior R) = R := by
    rw [hcR.closure_interior_eq_closure_of_nonempty_interior hiR, hR.closure_eq]
  have hclosed : ball (q : E) r ∩ R ⊆ closure U := by
    intro x hx
    apply closure_mono hsub
    apply _root_.mem_closure_iff.mpr
    intro W hW hxW
    have hxI : x ∈ closure (interior R) := hdense.symm.subset hx.2
    obtain ⟨y, hy, hyI⟩ := mem_closure_iff.mp hxI _ (hW.inter isOpen_ball) ⟨hxW, hx.1⟩
    exact ⟨y, hy.1, hy.2, hyI⟩
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset
    ((isOpen_ball.preimage continuous_subtype_val).mem_nhds (mem_ball_self hr))
  intro x hx
  exact hclosed ⟨hx, x.property⟩
end PoincareMT.aY.dO
end
section
open Set
namespace Geometry.SimplicialComplex
theorem abgU
    {E : Type*} [Qa E] [Qb ℝ E]
    (K A : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hAK : A ≤ K)
    {n : ℕ} (f : Fin n → Finset E) (q7 : range f = K.faces)
    (aeP : ∀ i j, f j ⊂ f i → j < i)
    (zW : ∀ i j, j < i → f i ∈ A.faces → f j ∈ A.faces) :
    ∃ P : ℕ → SimplicialComplex ℝ E,
      (∀ k, (P k).faces.Finite ∧ P k ≤ K ∧
        (P k).faces = {σ | ∃ i : Fin n, i.val < k ∧ f i = σ} ∧
        (P k).space = ⋃ i : Fin n, ⋃ (_ : i.val < k), convexHull ℝ (f i : Set E)) ∧
      (P 0).space = ∅ ∧ (P n).space = K.space ∧
      ∀ i : Fin n,
        (P (i.val + 1)).space = (P i.val).space ∪ convexHull ℝ (f i : Set E) ∧
        (f i ∈ A.faces → P i.val ≤ A) ∧
        (f i ∉ A.faces → A ≤ P i.val) := by
  have n8 (i : Fin n) : f i ∈ K.faces := q7.subset ⟨i, rfl⟩
  let P (k : ℕ) : SimplicialComplex ℝ E :=
    { faces := {σ | σ ∈ K.faces ∧ ∃ i : Fin n, i.val < k ∧ f i = σ}
      indep := fun hσ => K.indep hσ.1
      isRelLowerSet_faces := by
        intro σ hσ
        refine ⟨K.nonempty_of_mem_faces hσ.1, ?_⟩
        intro τ hτσ hτ
        have hτK : τ ∈ K.faces := K.down_closed hσ.1 hτσ hτ
        refine ⟨hτK, ?_⟩
        obtain ⟨i, hi, rfl⟩ := hσ.2
        by_cases heq : τ = f i
        · exact ⟨i, hi, heq.symm⟩
        · obtain ⟨j, rfl⟩ := q7.symm.subset hτK
          have hji : j < i := aeP i j
            (Finset.ssubset_iff_subset_ne.mpr ⟨hτσ, heq⟩)
          exact ⟨j, lt_trans hji hi, rfl⟩
      inter_subset_convexHull := fun hσ hτ => K.inter_subset_convexHull hσ.1 hτ.1 }
  have hPK (k : ℕ) : P k ≤ K := fun _ hσ => hσ.1
  have hPf (k : ℕ) : (P k).faces = {σ | ∃ i : Fin n, i.val < k ∧ f i = σ} := by
    ext σ
    constructor
    · exact fun hσ => hσ.2
    · rintro ⟨i, hi, rfl⟩
      exact ⟨n8 i, i, hi, rfl⟩
  have hPs (k : ℕ) :
      (P k).space = ⋃ i : Fin n, ⋃ (_ : i.val < k), convexHull ℝ (f i : Set E) := by
    ext x
    constructor
    · intro hx
      obtain ⟨σ, hσ, hxσ⟩ := mem_space_iff.mp hx
      obtain ⟨i, hi, rfl⟩ := hσ.2
      exact mem_iUnion₂.mpr ⟨i, hi, hxσ⟩
    · intro hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      exact mem_space_iff.mpr ⟨f i, ⟨n8 i, i, hi, rfl⟩, hxi⟩
  refine ⟨P, fun k => ⟨hK.subset (hPK k), hPK k, hPf k, hPs k⟩, ?_, ?_, ?_⟩
  · simp only [hPs, Nat.not_lt_zero, iUnion_of_empty, iUnion_empty]
  · apply le_antisymm (zV (hPK n))
    intro x hx
    obtain ⟨σ, hσ, hxσ⟩ := mem_space_iff.mp hx
    obtain ⟨i, rfl⟩ := q7.symm.subset hσ
    exact mem_space_iff.mpr ⟨f i, ⟨n8 i, i, i.isLt, rfl⟩, hxσ⟩
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · rw [hPs, hPs]
      ext x
      constructor
      · intro hx
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
        by_cases hji : j.val < i.val
        · exact Or.inl (mem_iUnion₂.mpr ⟨j, hji, hxj⟩)
        · have hji' : j = i := Fin.ext (by omega)
          exact Or.inr (hji' ▸ hxj)
      · rintro (hx | hx)
        · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
          exact mem_iUnion₂.mpr ⟨j, by omega, hxj⟩
        · exact mem_iUnion₂.mpr ⟨i, Nat.lt_succ_self _, hx⟩
    · intro hiA σ hσ
      obtain ⟨j, hj, rfl⟩ := hσ.2
      exact zW i j hj hiA
    · intro hiA σ hσ
      obtain ⟨j, rfl⟩ := q7.symm.subset (hAK hσ)
      refine ⟨n8 j, j, ?_, rfl⟩
      by_contra hj
      rcases lt_or_eq_of_le (le_of_not_gt hj) with hij | hij
      · exact hiA (zW j i hij hσ)
      · exact hiA ((congrArg f (Fin.ext hij)).symm ▸ hσ)
end Geometry.SimplicialComplex
end
section
open Set
open PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
variable {G : Type*} [Qa G] [Qb ℝ G]
theorem abgQ
    (K : SimplicialComplex ℝ G) [Fintype K.vertices]
    (t : Triangle K.lJ.toPreAbstractSimplicialComplex) :
    (cED K.lJ.toPreAbstractSimplicialComplex t).card =
      {q : Finset G | q ∈ K.faces ∧ q.card = 4 ∧
        t.val.map (Function.Embedding.subtype _) ⊆ q}.ncard := by
  classical
  let : Qe K.vertices := Classical.decEq K.vertices
  let A := K.lJ.toPreAbstractSimplicialComplex
  let emb : K.vertices ↪ G := Function.Embedding.subtype _
  rw [← ncard_coe_finset (cED A t)]
  apply ncard_congr (fun q _ => q.val.map emb)
  · intro q hq
    have hsub : t.val ⊆ q.val := (Finset.mem_filter.mp hq).2
    refine ⟨q.property.1, ?_, Finset.map_subset_map.mpr hsub⟩
    simpa only [Finset.card_map] using q.property.2
  · intro q r _ _ hqr
    exact Subtype.ext (Finset.map_injective emb hqr)
  · rintro q ⟨hq, hqc, htq⟩
    have hv (x : G) (hx : x ∈ q) : x ∈ K.vertices :=
      K.down_closed hq (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x)
    let b : Finset K.vertices := q.subtype (fun x => x ∈ K.vertices)
    have hbq : b.map emb = q := Finset.subtype_map_of_mem hv
    have hb : b ∈ A.faces := by
      change b.map emb ∈ K.faces
      rw [hbq]
      exact hq
    have hbc : b.card = 4 := by
      calc
        b.card = (b.map emb).card := by rw [Finset.card_map]
        _ = 4 := by rw [hbq]; exact hqc
    have htb : t.val ⊆ b := Finset.map_subset_map.mp (hbq.symm ▸ htq)
    refine ⟨⟨b, hb, hbc⟩, ?_, hbq⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htb⟩
end Geometry.SimplicialComplex
end
section
open Set bnj
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] (K : SimplicialComplex ℝ E) [Fintype K.vertices]
def kkl (i : K.vertices) : Set K.space :=
  K.buq.symm ⁻¹'
    K.lJ.toPreAbstractSimplicialComplex.bEf i
theorem abgv (i : K.vertices) :
    IsOpen (K.kkl i) :=
  (K.lJ.toPreAbstractSimplicialComplex.gUD i).preimage
    K.buq.symm.continuous
theorem abgw (x : K.space) :
    ∃ i, x ∈ K.kkl i :=
  K.lJ.toPreAbstractSimplicialComplex.f9d
    (K.buq.symm x)
theorem abgx {x : K.space} {t : Finset E}
    (ht : t ∈ K.faces) (hxt : x.val ∈ convexHull ℝ (t : Set E))
    {i : K.vertices} (hi : x ∈ K.kkl i) : i.val ∈ t := by
  classical
  let A := K.lJ.toPreAbstractSimplicialComplex
  let s := K.dZh.symm ⟨t, ht⟩
  have hmap : s.val.map (Function.Embedding.subtype _) = t :=
    congrArg (fun q : K.faces => q.val) (K.dZh.apply_symm_apply ⟨t, ht⟩)
  have hset : (s.val.map (Function.Embedding.subtype _) : Set E) =
      Subtype.val '' (s.val : Set K.vertices) :=
    Finset.coe_map (Function.Embedding.subtype _) s.val
  have hx : x.val ∈ bQ8 ((↑) : K.vertices → E) '' aSo s.val := by
    rw [dY3, ← hset, hmap]
    exact hxt
  obtain ⟨q, hq, hqx⟩ := hx
  let r : A.asf := ⟨q, A.efV s.property hq⟩
  have hrx : K.buq r = x := Subtype.ext hqx
  have aae : K.buq.symm x = r := by
    rw [← hrx, Homeomorph.symm_apply_apply]
  have hpos : 0 < (K.buq.symm x).val i := hi
  rw [aae] at hpos
  have his : i ∈ s.val :=
    A.fvy (q := r) hq hpos
  rw [← hmap]
  exact Finset.mem_map.mpr ⟨i, his, rfl⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
  [FiniteDimensional ℝ F] [Qe E] [Qe F]
  {K : SimplicialComplex ℝ E} {f : E → F}
theorem n9.fsz (hf : K.n9 f)
    (hinj : InjOn f K.space) (hK : K.faces.Finite)
    (aS4 : ∀ r ∈ K.faces, Ql ℝ ((↑) : r → E))
    (bc9 : InjOn (NormedSpace.normalize : E → E) K.space)
    (a51 : ∀ r ∈ (hf.afc hinj).faces, Ql ℝ ((↑) : r → F))
    (bGU : InjOn (NormedSpace.normalize : F → F) (hf.afc hinj).space) :
    ∃ g : E → F, ∃ e : (K.aNl aS4 bc9).space ≃ₜ
        ((hf.afc hinj).aNl a51 bGU).space,
      (K.aNl aS4 bc9).n9 g ∧ g 0 = 0 ∧
        EqOn g f K.space ∧ ∀ x, (e x : F) = g x := by
  classical
  let L := hf.afc hinj
  have cla : (0 : E) ∉ K.space := by
    intro h
    obtain ⟨r, hr, h0⟩ := mem_space_iff.mp h
    exact (aS4 r hr).b8f h0
  have ac17 : (0 : F) ∉ L.space := by
    intro h
    obtain ⟨r, hr, h0⟩ := mem_space_iff.mp h
    exact (a51 r hr).b8f h0
  let g := Function.invFunOn f K.space
  have hleft : LeftInvOn g f K.space := hinj.leftInvOn_invFunOn
  let v : E → F := fun x => if x = 0 then 0 else f x
  let w : F → E := fun y => if y = 0 then 0 else g y
  have hv (x : E) (hx : x ∈ K.space) : v x = f x := by
    dsimp only [v]
    rw [if_neg (fun h : x = 0 => cla (h ▸ hx))]
  have hw (y : F) (hy : y ∈ L.space) : w y = g y := by
    dsimp only [w]
    rw [if_neg (fun h : y = 0 => ac17 (h ▸ hy))]
  have hfv (x : E) (hx : x ∈ K.space) : f x ∈ L.space := by
    rw [hf.akX]
    exact mem_image_of_mem f hx
  have iXU : ∀ r ∈ K.faces, ∃ t ∈ L.faces, v '' (r : Set E) ⊆ (t : Set F) := by
    intro r hr
    refine ⟨r.image f, ?_, ?_⟩
    · rw [hf.aq0]
      exact mem_image_of_mem _ hr
    · rintro _ ⟨x, hx, rfl⟩
      rw [hv x (K.subset_space hr hx)]
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have iXV : ∀ t ∈ L.faces, ∃ r ∈ K.faces, w '' (t : Set F) ⊆ (r : Set E) := by
    intro t ht
    rw [hf.aq0] at ht
    obtain ⟨r, hr, rfl⟩ := ht
    refine ⟨r, hr, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [hw _ (hfv x (K.subset_space hr hx)), hleft (K.subset_space hr hx)]
    exact hx
  have hvw : LeftInvOn w v K.vertices := by
    intro x hx
    have hxK := vertices_subset_space hx
    rw [hv x hxK, hw _ (hfv x hxK), hleft hxK]
  have hwv : RightInvOn w v L.vertices := by
    intro y hy
    have hyL := vertices_subset_space hy
    have caD : y ∈ f '' K.space := (hf.akX hinj) ▸ hyL
    obtain ⟨x, hx, rfl⟩ := caD
    rw [hw _ hyL, hleft hx, hv x hx]
  obtain ⟨F, G, e, hF, _, hFv, _, he, _⟩ := K.rFx L
    hK aS4 bc9 a51 bGU v w (by simp [v]) (by simp [w]) iXU iXV hvw hwv
  have kfe : K.n9 F := fun r hr => hF r (dhh aS4 bc9 hr)
  have heq : EqOn F f K.space := kfe.c5b hf fun x hx =>
    (hFv (dhh aS4 bc9 hx)).trans (hv x (vertices_subset_space hx))
  refine ⟨F, e, hF, ?_, heq, he⟩
  exact (hFv (dJm aS4 bc9)).trans (by simp [v])
theorem n9.rMY (hf : K.n9 f)
    (hinj : InjOn f K.space) (hK : K.faces.Finite)
    (aS4 : ∀ r ∈ K.faces, Ql ℝ ((↑) : r → E))
    (bc9 : InjOn (NormedSpace.normalize : E → E) K.space)
    (a51 : ∀ r ∈ (hf.afc hinj).faces, Ql ℝ ((↑) : r → F))
    (bGU : InjOn (NormedSpace.normalize : F → F) (hf.afc hinj).space) :
    ∃ e : (K.aNl aS4 bc9).space ≃ₜ
        ((hf.afc hinj).aNl a51 bGU).space,
      e.f8 ∧ ∀ x : K.space,
        (e ⟨x, zV (dhh aS4 bc9) x.property⟩ : F) = f x := by
  obtain ⟨g, e, hg, _, hbase, he⟩ :=
    hf.fsz hinj hK aS4 bc9 a51 bGU
  refine ⟨e, ⟨g, hg.afb (cU2 hK aS4 bc9), he⟩, ?_⟩
  intro x
  exact (he ⟨x, zV (dhh aS4 bc9) x.property⟩).trans
    (hbase x.property)
end Geometry.SimplicialComplex
end
section
open Set Geometry Topology
namespace OpenPartialHomeomorph
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
  [FiniteDimensional ℝ F]
theorem ftI (e : Qd E F)
    (he : k7 e e.source) :
    k7 e.symm e.target := by
  intro y hy
  have hx := e.map_target hy
  obtain ⟨K, hK, hxK, hKU, hf⟩ := he (e.symm y) hx
  have hinj : InjOn e K.space := e.injOn.mono hKU
  refine ⟨hf.afc hinj, hf.apx hinj hK, ?_, ?_,
    hf.iYx hinj (e.leftInvOn.mono hKU)⟩
  · rw [hf.akX, mem_interior_iff_mem_nhds]
    simpa only [e.right_inv hy] using
      e.image_mem_nhds hx (mem_interior_iff_mem_nhds.mp hxK)
  · rw [hf.akX]
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hKU hx)
end OpenPartialHomeomorph
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem amL (e : Qd E E) :
    e ∈ jz E ↔ k7 e e.source := by
  rw [aTW]
  exact ⟨And.left, fun he => ⟨he, e.ftI he⟩⟩
end Geometry
end
section
open Set
namespace Polygon
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [Qa F] [Qb ℝ F] {n : ℕ}
theorem dZp (P : Polygon E n) (e : E ≃L[ℝ] F) :
    (P.aUZ e.toLinearEquiv.toAffineEquiv.toAffineMap).inside = e '' P.inside := by
  exact P.rMS e.toContinuousAffineEquiv
theorem c5E (P : Polygon E n) (e : E ≃L[ℝ] F) :
    closure (P.aUZ e.toLinearEquiv.toAffineEquiv.toAffineMap).inside =
      e '' closure P.inside := by
  exact P.ac1b e.toContinuousAffineEquiv
end Polygon
end
section
open Set Geometry
open scoped NNReal BigOperators
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [Qa F] [Qb ℝ F]
theorem n9.kuW
    {K : SimplicialComplex ℝ E} {f : E → F}
    (hf : K.n9 f) (hK : K.faces.Finite) :
    ∃ L : ℝ≥0, ∀ s : Set E, s ⊆ K.space → Convex ℝ s → LipschitzOnWith L f s := by
  classical
  let := hK.fintype
  choose a ha using fun s : K.faces => hf s.val s.property
  let L : ℝ≥0 := ∑ s : K.faces, ‖(a s).contLinear‖₊
  refine ⟨L, fun s hs hcv => hcv.niT
    ((hf.continuousOn hK).mono hs) (fun r : K.faces => convexHull ℝ (r.val : Set E))
    (fun r => r.val.finite_toSet.isClosed_convexHull ℝ) ?_ ?_⟩
  · intro x hx
    obtain ⟨r, hr, hxr⟩ := mem_space_iff.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨r, hr⟩, hxr⟩
  · intro r
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [ha r hx.2, ha r hy.2, dist_eq_norm, dist_eq_norm]
    have heq : (a r).contLinear (x - y) = a r x - a r y :=
      (a r).contLinear_map_vsub x y
    rw [← heq]
    have hL : ‖(a r).contLinear‖ ≤ (L : ℝ) := by
      have hsum : ‖(a r).contLinear‖₊ ≤ L :=
        Finset.single_le_sum (f := fun i : K.faces => ‖(a i).contLinear‖₊)
          (fun _ _ => bot_le) (Finset.mem_univ r)
      exact_mod_cast hsum
    exact ((a r).contLinear.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
end Geometry.SimplicialComplex
namespace Geometry
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [Qa F] [Qb ℝ F]
theorem fF.kuW
    {f : E → F} {S : Set E} (hf : fF f S) :
    ∃ L : ℝ≥0, ∀ s : Set E, s ⊆ S → Convex ℝ s → LipschitzOnWith L f s := by
  obtain ⟨K, hK, rfl, q7⟩ := hf
  exact q7.kuW hK
theorem fF.aaQ8
    {f : E × ℝ → F} {B : Set E} {α β : ℝ}
    (hf : fF f (B ×ˢ Icc α β)) :
    ∃ L : ℝ≥0, ∀ x ∈ B, LipschitzOnWith L (fun t => f (x, t)) (Icc α β) := by
  obtain ⟨L, hL⟩ := hf.kuW
  refine ⟨L, fun x hx => LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_⟩
  have hsubset : ({x} ×ˢ Icc α β : Set (E × ℝ)) ⊆ B ×ˢ Icc α β :=
    prod_mono (singleton_subset_iff.mpr hx) subset_rfl
  have h := (hL ({x} ×ˢ Icc α β) hsubset
    ((convex_singleton x).prod (convex_Icc α β))).dist_le_mul
      (x, u) ⟨mem_singleton x, hu⟩ (x, v) ⟨mem_singleton x, hv⟩
  simpa only [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg : 0 ≤ dist u v)] using h
end Geometry
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [Qe E] (K : SimplicialComplex ℝ E) [Fintype K.faces]
theorem ac3z {s : Finset E} (hs : s ∈ K.faces)
    (f : Finset E) :
    f ∈ ((K.m6 s).link (s.centroid ℝ id)).faces ↔
      ∃ a : Finset (K.aaQ s).faces, a.Nonempty ∧
        (∀ i ∈ a, ∀ j ∈ a, i ≤ j ∨ j ≤ i) ∧
        f = a.image (fun u => (s ∪ u.val).centroid ℝ id) := by
  classical
  let d : (K.aaQ s).faces → E := fun u => (s ∪ u.val).centroid ℝ id
  constructor
  · intro hf
    obtain ⟨b, hb, hchain, hfb⟩ :=
      (K.dhs f).mp hf.1.1
    have hall (i : K.faces) (hi : i ∈ b) : s ⊆ i.val := by
      obtain ⟨t, ht, hst, hti⟩ := hf.1.2 _
        (hfb.symm ▸ Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      have he' : (⟨t, ht⟩ : K.faces) = i := K.aGt hti
      have he : t = i.val := congrArg Subtype.val he'
      exact he ▸ hst
    have bM5 (i : K.faces) (hi : i ∈ b) : i.val \ s ∈ (K.aaQ s).faces := by
      have hnot : i.val ≠ s := by
        intro h
        apply hf.2.1
        rw [hfb]
        exact Finset.mem_image.mpr ⟨i, hi, congrArg (fun t => t.centroid ℝ id) h⟩
      have hne : (i.val \ s).Nonempty := Finset.sdiff_nonempty.mpr
        (fun h => hnot (Finset.Subset.antisymm h (hall i hi)))
      refine ⟨K.down_closed i.property Finset.sdiff_subset hne,
        Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx), ?_⟩
      simpa only [Finset.union_sdiff_of_subset (hall i hi)] using i.property
    let er : b → (K.aaQ s).faces := fun i => ⟨i.val.val \ s, bM5 i.val i.property⟩
    have hcenter (i : b) : d (er i) = i.val.val.centroid ℝ id := by
      dsimp only [d, er]
      rw [Finset.union_sdiff_of_subset (hall i.val i.property)]
    refine ⟨b.attach.image er, hb.attach.image er, ?_, ?_⟩
    · intro i hi j hj
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hj
      rcases hchain u.val u.property v.val v.property with h | h
      · exact Or.inl (Finset.sdiff_subset_sdiff h Subset.rfl)
      · exact Or.inr (Finset.sdiff_subset_sdiff h Subset.rfl)
    · change f = (b.attach.image er).image d
      rw [hfb]
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hx
        refine Finset.mem_image.mpr ⟨er ⟨i, hi⟩,
          Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
        exact (hcenter ⟨i, hi⟩).trans hix
      · intro hx
        obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_image.mpr ⟨i.val, i.property, (hcenter i).symm.trans hjx⟩
  · rintro ⟨a, ha, hchain, rfl⟩
    let ins : (K.aaQ s).faces → K.faces := fun u => ⟨s ∪ u.val, u.property.2.2⟩
    have hins (i j : (K.aaQ s).faces) (hij : i ≤ j) : ins i ≤ ins j :=
      Finset.union_subset_union Subset.rfl hij
    have q7 (b : Finset K.faces) (hb : b.Nonempty)
        (hbc : ∀ i ∈ b, ∀ j ∈ b, i ≤ j ∨ j ≤ i)
        (hbs : ∀ i ∈ b, s ⊆ i.val) :
        b.image (fun i => i.val.centroid ℝ id) ∈ (K.m6 s).faces := by
      refine ⟨(K.dhs _).mpr ⟨b, hb, hbc, rfl⟩, ?_⟩
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨i.val, i.property, hbs i hi, rfl⟩
    have hbase : a.image d ∈ (K.m6 s).faces := by
      have hb := q7 (a.image ins) (ha.image ins) (by
        intro i hi j hj
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
        exact (hchain u hu v hv).imp (hins u v) (hins v u)) (by
        intro i hi
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.subset_union_left)
      simpa only [Finset.image_image, Function.comp_def, ins, d] using hb
    have hjoin : insert (s.centroid ℝ id) (a.image d) ∈
        (K.m6 s).faces := by
      have hb := q7 (insert ⟨s, hs⟩ (a.image ins)) (Finset.insert_nonempty _ _) (by
        intro i hi j hj
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rcases Finset.mem_insert.mp hj with rfl | hj
          · exact Or.inl le_rfl
          · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hj
            exact Or.inl Finset.subset_union_left
        · rcases Finset.mem_insert.mp hj with rfl | hj
          · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
            exact Or.inr Finset.subset_union_left
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
            exact (hchain u hu v hv).imp (hins u v) (hins v u)) (by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact Subset.rfl
        · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
          exact Finset.subset_union_left)
      simpa only [Finset.image_insert, Finset.image_image, Function.comp_def, ins, d] using hb
    refine ⟨hbase, ?_, hjoin⟩
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    have he' : ins i = ⟨s, hs⟩ := K.aGt hi
    have he : s ∪ i.val = s := congrArg Subtype.val he'
    obtain ⟨x, hx⟩ := (K.aaQ s).nonempty_of_mem_faces i.property
    exact Finset.disjoint_left.mp i.property.2.1
      (he ▸ Finset.mem_union_right s hx) hx
variable [FiniteDimensional ℝ E]
theorem kgL {s : Finset E} (hs : s ∈ K.faces) :
    ∃ (f : E → E)
      (e : (K.aaQ s).space ≃ₜ
        ((K.m6 s).link (s.centroid ℝ id)).space),
      e.f8 ∧
      (∀ t ∈ (K.aaQ s).faces,
        f (t.centroid ℝ id) = (s ∪ t).centroid ℝ id) ∧
      ∀ x, (e x : E) = f x := by
  classical
  let L := K.aaQ s
  let : Fintype L.faces := (cwM (Set.toFinite K.faces) s).fintype
  let M := L.aaB
  let N := (K.m6 s).link (s.centroid ℝ id)
  let p : L.faces → E := fun u => u.val.centroid ℝ id
  let q : L.faces → E := fun u => (s ∪ u.val).centroid ℝ id
  have hp : Function.Injective p := L.aGt
  have hq : Function.Injective q := by
    intro i j hij
    have he' : (⟨s ∪ i.val, i.property.2.2⟩ : K.faces) =
        ⟨s ∪ j.val, j.property.2.2⟩ := K.aGt hij
    have he : s ∪ i.val = s ∪ j.val := congrArg Subtype.val he'
    apply Subtype.ext
    have hdiff := congrArg (fun t : Finset E => t \ s) he
    simpa only [Finset.union_sdiff_cancel_left i.property.2.1,
      Finset.union_sdiff_cancel_left j.property.2.1] using hdiff
  let v : E → E := Function.extend p q (fun _ => 0)
  let w : E → E := Function.extend q p (fun _ => 0)
  have hv (i : L.faces) : v (p i) = q i := hp.extend_apply q _ i
  have hw (i : L.faces) : w (q i) = p i := hq.extend_apply p _ i
  have hM (f : Finset E) : f ∈ M.faces ↔
      ∃ a : Finset L.faces, a.Nonempty ∧
        (∀ i ∈ a, ∀ j ∈ a, i ≤ j ∨ j ≤ i) ∧ f = a.image p :=
    L.dhs f
  have hN (f : Finset E) : f ∈ N.faces ↔
      ∃ a : Finset L.faces, a.Nonempty ∧
        (∀ i ∈ a, ∀ j ∈ a, i ≤ j ∨ j ≤ i) ∧ f = a.image q :=
    K.ac3z hs f
  have hMv : M.vertices = range p := by
    ext x
    rw [L.cEE]
    exact ⟨fun ⟨t, ht, htx⟩ => ⟨⟨t, ht⟩, htx⟩,
      fun ⟨t, htx⟩ => ⟨t.val, t.property, htx⟩⟩
  have hNv : N.vertices = range q := by
    ext x
    change {x} ∈ N.faces ↔ _
    rw [hN]
    constructor
    · rintro ⟨a, ha, _, heq⟩
      obtain ⟨i, hi⟩ := ha
      exact ⟨i, Finset.mem_singleton.mp (heq.symm ▸ Finset.mem_image.mpr ⟨i, hi, rfl⟩)⟩
    · rintro ⟨i, rfl⟩
      refine ⟨{i}, Finset.singleton_nonempty i, ?_, by simp⟩
      intro j hj k hk
      have hj' := Finset.mem_singleton.mp hj
      have hk' := Finset.mem_singleton.mp hk
      exact Or.inl (hj'.trans hk'.symm).le
  obtain ⟨f, _, H, hf, _, hfv, _, hH, _⟩ :=
    M.gWJ N L.buk v w (by
      intro t ht
      obtain ⟨a, ha, hchain, rfl⟩ := (hM t).mp ht
      refine ⟨a.image q, (hN _).mpr ⟨a, ha, hchain, rfl⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨i, hi, (hv i).symm⟩) (by
      intro t ht
      obtain ⟨a, ha, hchain, rfl⟩ := (hN t).mp ht
      refine ⟨a.image p, (hM _).mpr ⟨a, ha, hchain, rfl⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨i, hi, (hw i).symm⟩) (by
      intro x hx
      obtain ⟨i, rfl⟩ := hMv.subset hx
      rw [hv, hw]) (by
      intro x hx
      obtain ⟨i, rfl⟩ := hNv.subset hx
      rw [hw, hv])
  have oD : M.space = L.space := L.azA.aaN
  let e := (Homeomorph.setCongr oD.symm).trans H
  have heval (x : L.space) : (e x : E) = f x := hH ⟨x, oD.symm ▸ x.property⟩
  refine ⟨f, e, ⟨f, ⟨M, L.buk, oD, hf⟩, heval⟩, ?_, heval⟩
  intro t ht
  exact (hfv (hMv.symm.subset (mem_range_self (⟨t, ht⟩ : L.faces)))).trans (hv ⟨t, ht⟩)
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry
variable {ι : Type*}
def bwR (j : ι ⊕ ι) : (ι → ℝ) →ₗ[ℝ] ℝ :=
  match j with
  | .inl i => LinearMap.proj i
  | .inr i => -LinearMap.proj i
def rNG (j : Option (ι ⊕ ι)) : (ι → ℝ) →ᵃ[ℝ] ℝ :=
  match j with
  | none => AffineMap.const ℝ (ι → ℝ) 1
  | some i => (bwR i).toAffineMap
variable [Fintype ι]
theorem rNH (x : ι → ℝ) {r : ℝ}
    (h : ∀ j, rNG j x ≤ r) : ‖x‖ ≤ r := by
  have hr : 1 ≤ r := h none
  apply (pi_norm_le_iff_of_nonneg (by linarith)).mpr
  intro i
  rw [Real.norm_eq_abs]
  have hp : x i ≤ r := h (some (.inl i))
  have hn : -x i ≤ r := h (some (.inr i))
  exact abs_le.mpr ⟨by linarith, hp⟩
theorem eg8 (j : ι ⊕ ι) (x : ι → ℝ) :
    bwR j x ≤ ‖x‖ := by
  cases j with
  | inl i =>
    exact (le_abs_self (x i)).trans
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i)
  | inr i =>
    exact (neg_le_abs (x i)).trans
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i)
namespace SimplicialComplex
theorem rhx (K : SimplicialComplex ℝ (ι → ℝ))
    (hK : LocallyFinite (fun s : K.faces => convexHull ℝ (s.val : Set (ι → ℝ)))) :
    ∃ D : SimplicialComplex ℝ (ι → ℝ),
      LocallyFinite (fun s : D.faces => convexHull ℝ (s.val : Set (ι → ℝ))) ∧
      D.aqi K ∧ ∀ s ∈ D.faces,
        (∀ x ∈ convexHull ℝ (s : Set (ι → ℝ)), ‖x‖ ≤ 1) ∨
        ∃ L : (ι → ℝ) →ₗ[ℝ] ℝ,
          ∀ x ∈ convexHull ℝ (s : Set (ι → ℝ)), 1 ≤ L x ∧ ‖x‖ = L x := by
  classical
  have hN (s : Finset (ι → ℝ)) (hs : s ∈ K.faces) :
      s.card ≤ Module.finrank ℝ (ι → ℝ) + 1 := by
    have h := (K.indep hs).card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa only [Fintype.card_coe] using h
  obtain ⟨D, hD, hDK, _, hmax⟩ :=
    K.ac29 hK hN (@rNG ι)
  refine ⟨D, hD, hDK, fun s hs => ?_⟩
  obtain ⟨j, hj⟩ := hmax s hs
  cases j with
  | none =>
    left
    intro x hx
    exact rNH x (hj x hx)
  | some i =>
    right
    refine ⟨bwR i, fun x hx => ?_⟩
    exact ⟨hj x hx none,
      le_antisymm (rNH x (hj x hx))
        (eg8 i x)⟩
end SimplicialComplex
end Geometry
end
section
open Set
open scoped BigOperators
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
  (c : K.faces → E)
  (hc : ∀ s : K.faces, ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
    (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c s)
theorem gfG [Qe E]
    (a : Finset K.faces) :
    a.image c ∈ (K.aK3 c hc).faces ↔
      a.Nonempty ∧ ∀ i ∈ a, ∀ j ∈ a, i ≤ j ∨ j ≤ i := by
  classical
  rw [K.bwX c hc]
  constructor
  · rintro ⟨b, hb, hchain, hab⟩
    have h := Finset.image_injective (K.du0 c hc) hab
    exact h.symm ▸ ⟨hb, hchain⟩
  · rintro ⟨ha, hchain⟩
    exact ⟨a, ha, hchain, rfl⟩
theorem e4d :
    (K.aK3 c hc).vertices = range c := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨a, _, _, ha⟩ := (K.bwX c hc {x}).mp hx
    have hxa : x ∈ a.image c := ha ▸ Finset.mem_singleton_self x
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hxa
    exact ⟨s, hs⟩
  · rintro ⟨s, rfl⟩
    have hs := (K.gfG c hc {s}).mpr
      ⟨Finset.singleton_nonempty _, by
        intro i hi j hj
        have hi' := Finset.mem_singleton.mp hi
        have hj' := Finset.mem_singleton.mp hj
        subst i
        subst j
        exact Or.inl le_rfl⟩
    change {c s} ∈ (K.aK3 c hc).faces
    simpa only [Finset.image_singleton] using hs
theorem ac3t [Qe E]
    {s t : K.faces} (hst : s < t) :
    {b : Finset E | b ∈ (K.aK3 c hc).faces ∧
        b.card = 3 ∧ {c s, c t} ⊆ b}.ncard =
      {u : K.faces | u ≠ s ∧ u ≠ t ∧
        (u ≤ s ∨ s ≤ u) ∧ (u ≤ t ∨ t ≤ u)}.ncard := by
  classical
  let J := K.aK3 c hc
  let C : Set K.faces := {u | u ≠ s ∧ u ≠ t ∧
    (u ≤ s ∨ s ≤ u) ∧ (u ≤ t ∨ t ≤ u)}
  have bbZ := K.du0 c hc
  have ac3M : c s ≠ c t := fun h => hst.ne (bbZ h)
  have himage (u : K.faces) : ({s, t, u} : Finset K.faces).image c =
      ({c s, c t} : Finset E) ∪ {c u} := by
    ext z
    simp only [Finset.image_insert, Finset.image_singleton,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    tauto
  have ace : (J.aaQ {c s, c t}).vertices = c '' C := by
    ext x
    constructor
    · intro hx
      have hxJ : x ∈ J.vertices := hx.1
      obtain ⟨u, rfl⟩ := (K.e4d c hc).subset hxJ
      have hnot : c u ∉ ({c s, c t} : Finset E) :=
        Finset.disjoint_singleton_right.mp hx.2.1
      have hus : u ≠ s := by
        intro h
        subst u
        exact hnot (Finset.mem_insert_self _ _)
      have hut : u ≠ t := by
        intro h
        subst u
        exact hnot (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have n8 : ({s, t, u} : Finset K.faces).image c ∈ J.faces := by
        rw [himage]
        exact hx.2.2
      have hchain := (K.gfG c hc _).mp n8 |>.2
      exact ⟨u, ⟨hus, hut, hchain u (by simp) s (by simp),
        hchain u (by simp) t (by simp)⟩, rfl⟩
    · rintro ⟨u, ⟨hus, hut, hsu, htu⟩, rfl⟩
      refine ⟨?_, Finset.disjoint_singleton_right.mpr ?_, ?_⟩
      · exact (K.e4d c hc).superset ⟨u, rfl⟩
      · intro h
        rcases Finset.mem_insert.mp h with h | h
        · exact hus (bbZ h)
        · exact hut (bbZ (Finset.mem_singleton.mp h))
      · have n8 : ({s, t, u} : Finset K.faces).image c ∈ J.faces := by
          apply (K.gfG c hc _).mpr
          refine ⟨Finset.insert_nonempty _ _, ?_⟩
          intro i hi j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
          rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
          · exact Or.inl le_rfl
          · exact Or.inl hst.le
          · exact hsu.symm
          · exact Or.inr hst.le
          · exact Or.inl le_rfl
          · exact htu.symm
          · exact hsu
          · exact htu
          · exact Or.inl le_rfl
        rwa [himage] at n8
  have hcount := J.a7d {c s, c t}
  rw [Finset.card_pair ac3M] at hcount
  rw [← hcount, ace, ncard_image_of_injective _ bbZ]
end Geometry.SimplicialComplex
end
section
open Set Filter Geometry
open scoped Topology
theorem gcM {p : ℝ} (hp : 0 < p) (a : ℝ)
    {U : Set ℝ} (hU : IsOpen U)
    (hne : ∀ x ∈ U, (x : Qk p) ≠ (a : Qk p)) :
    k7 (toIcoMod hp a) U := by
  intro x hx
  have hdiv := eventuallyEq_toIcoDiv_nhds hp a (x := x)
    (AddCommGroup.not_modEq_iff_ne_mod_zmultiples.mpr (hne x hx))
  obtain ⟨W, hWsub, hW, hxW⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hx) hdiv)
  obtain ⟨K, hK, hxK, hKW⟩ :=
    SimplicialComplex.a3s
      isCompact_singleton hW (singleton_subset_iff.mpr hxW)
  let b : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.id ℝ ℝ -
    ContinuousAffineMap.const ℝ ℝ (toIcoDiv hp a x • p)
  refine ⟨K, hK, hxK (mem_singleton x), fun y hy => (hWsub (hKW hy)).1, ?_⟩
  apply (K.wY b).congr
  intro y hy
  change y - toIcoDiv hp a x • p = y - toIcoDiv hp a y • p
  rw [(hWsub (hKW hy)).2]
namespace AddCircle
variable (p : ℝ) [Fact (0 < p)]
theorem kvO (a b : ℝ) :
    k7
      ((openPartialHomeomorphCoe p a).trans (openPartialHomeomorphCoe p b).symm)
      ((openPartialHomeomorphCoe p a).trans (openPartialHomeomorphCoe p b).symm).source := by
  let e := (openPartialHomeomorphCoe p a).trans (openPartialHomeomorphCoe p b).symm
  change k7 (toIcoMod (Fact.out : 0 < p) b) e.source
  apply gcM _ _ e.open_source
  intro x hx
  exact hx.2
theorem gfD (a b : ℝ) :
    (openPartialHomeomorphCoe p a).trans (openPartialHomeomorphCoe p b).symm ∈
      jz ℝ :=
  ⟨kvO p a b,
    kvO p b a⟩
theorem rjU (r : ℝ) (hr : r < p / 2) :
    ∃ e : Qd (Qk p) ℝ,
      e.source = {((-p / 2 : ℝ) : Qk p)}ᶜ ∧
      e.target = Ioo (-p / 2) (p / 2) ∧
      (∀ x ∈ Icc (-r) r, (x : Qk p) ∈ e.source ∧ e x = x) ∧
      ∀ a : ℝ, (openPartialHomeomorphCoe p a).trans e ∈ jz ℝ := by
  let e := (openPartialHomeomorphCoe p (-p / 2)).symm
  refine ⟨e, rfl, ?_, ?_, fun a =>
    gfD p a (-p / 2)⟩
  · change Ioo (-p / 2) (-p / 2 + p) = Ioo (-p / 2) (p / 2)
    congr 1
    ring
  · intro x hx
    have ax7 : x ∈ (openPartialHomeomorphCoe p (-p / 2)).source := by
      change -p / 2 < x ∧ x < -p / 2 + p
      constructor <;> linarith [hx.1, hx.2]
    exact ⟨(openPartialHomeomorphCoe p (-p / 2)).mapsTo ax7,
      (openPartialHomeomorphCoe p (-p / 2)).left_inv ax7⟩
end AddCircle
end
section
open Set Geometry
namespace OpenPartialHomeomorph
theorem iNQ
    {M E F ι : Type*} [Qc M]
    [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qb ℝ F]
    (e : ι → Qd M E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {f : M → F}
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (A : Qd M E)
    (hA : ∀ i, (e i).symm.trans A ∈ jz E) :
    k7 (f ∘ A.symm) A.target := by
  apply k7.locality
  intro x hx
  obtain ⟨i, hi⟩ := hcover (A.symm x)
  let T := A.symm.trans (e i)
  have hT : T ∈ jz E := by
    simpa only [T, trans_symm_eq_symm_trans_symm, symm_symm] using
      (jz E).symm (hA i)
  have hcomp : k7 ((f ∘ (e i).symm) ∘ T) T.source :=
    ((hf i).comp ((aTW E T).mp hT).1).mono
      T.open_source (fun y hy => ⟨hy, (e i).mapsTo hy.2⟩)
  have hlocal : k7 (f ∘ A.symm) T.source := by
    apply hcomp.congr
    intro y hy
    change f ((e i).symm ((e i) (A.symm y))) = f (A.symm y)
    have hyi : A.symm y ∈ (e i).source := hy.2
    exact congrArg f ((e i).left_inv hyi)
  exact ⟨T.source, ⟨hx, hi⟩,
    hlocal.mono (A.open_target.inter T.open_source) inter_subset_right⟩
end OpenPartialHomeomorph
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F G : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
  [FiniteDimensional ℝ F] [Qa G] [Qb ℝ G]
  [Qe E] [Qe F]
  {K : SimplicialComplex ℝ E} {f : E → F}
theorem n9.abS8
    (hf : K.n9 f) (hinj : InjOn f K.space)
    {s : Finset E} (hs : s ∈ K.faces) {h : E → G}
    (hh : (K.ags s).n9 h)
    (ac0D : InjOn h (K.ags s).space) :
    ∃ k : F → G,
      ((hf.afc hinj).ags (s.image f)).n9 k ∧
      InjOn k ((hf.afc hinj).ags (s.image f)).space ∧
      k '' ((hf.afc hinj).ags (s.image f)).space =
        h '' (K.ags s).space := by
  classical
  let g := Function.invFunOn f K.space
  have hleft : LeftInvOn g f K.space := hinj.leftInvOn_invFunOn
  have hsub : (K.ags s).space ⊆ K.space :=
    zV (K.geg s)
  have hg : ((hf.afc hinj).ags (s.image f)).n9 g :=
    fun t ht => hf.f70 hinj t ht.1
  have oD := hf.rHt hinj hs
  refine ⟨h ∘ g, hg.f98 hh ?_, ?_, ?_⟩
  · intro t ht
    rw [hf.rHw hinj hs] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    refine ⟨u, hu, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    rw [Finset.coe_image] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    rw [hleft (K.subset_space hu.1 hx)]
    exact hx
  · intro y hy z hz hyz
    rw [oD] at hy hz
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨w, hw, rfl⟩ := hz
    have he : h x = h w := by
      simpa only [Function.comp_apply, hleft (hsub hx), hleft (hsub hw)] using hyz
    exact congrArg f (ac0D hx hw he)
  · rw [oD, image_image]
    apply EqOn.image_eq
    intro x hx
    simp only [Function.comp_apply, hleft (hsub hx)]
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry
variable {E F G : Type*} [Qa E] [Qb ℝ E]
  [Qa F] [Qb ℝ F]
  [Qa G] [Qb ℝ G] {f : E → F} {s : Set E}
theorem fF.postcomp (hf : fF f s)
    (a : F →ᴬ[ℝ] G) : fF (a ∘ f) s := by
  obtain ⟨K, hK, rfl, q7⟩ := hf
  exact ⟨K, hK, rfl, q7.postcomp a⟩
theorem fF.b72 [FiniteDimensional ℝ E]
    (hf : fF f s) (a : G ≃ᴬ[ℝ] E) :
    fF (f ∘ a) (a.symm '' s) := by
  obtain ⟨K, hK, rfl, q7⟩ := hf
  have hA := K.wY a.symm.toContinuousAffineMap
  let L := hA.afc a.symm.injective.injOn
  have hL : L.space = a.symm '' K.space := hA.akX _
  have ha : fF a (a.symm '' K.space) :=
    ⟨L, hA.apx _ hK, hL, L.wY a.toContinuousAffineMap⟩
  exact q7.afb hK |>.comp ha (by
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx)
end Geometry
namespace Homeomorph
theorem f8.f7n {E F E' F' : Type*}
    [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qb ℝ F]
    [Qa E'] [Qb ℝ E']
    [Qa F'] [Qb ℝ F']
    {s : Set E} {t : Set F} {e : s ≃ₜ t} (he : e.f8)
    (a : E ≃ᴬ[ℝ] E') (b : F ≃ᴬ[ℝ] F') :
    ((a.toHomeomorph.image s).symm.trans (e.trans (b.toHomeomorph.image t))).f8 := by
  obtain ⟨f, hf, he⟩ := he
  refine ⟨b ∘ (f ∘ a.symm), (hf.b72 a.symm).postcomp b.toContinuousAffineMap, ?_⟩
  intro x
  change b (e ((a.toHomeomorph.image s).symm x)) = b (f (a.symm x))
  rw [he]
  rfl
end Homeomorph
end
section
namespace ContinuousLinearMap
abbrev gcH {E F : Type*} [Qa E] [Qb ℝ E]
    [Qa F] [Qb ℝ F] (J : F →L[ℝ] E) :=
  {Q : E →L[ℝ] F // Function.RightInverse J Q}
variable {E F : Type*} [Qa E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
  [FiniteDimensional ℝ F]
noncomputable def kvV (J : F →L[ℝ] E) (hJ : Function.Injective J) :
    J.gcH ≃ₜ J.range.e5Z := by
  let e := (LinearEquiv.ofInjective J.toLinearMap hJ).toContinuousLinearEquiv
  refine ((ContinuousLinearEquiv.refl ℝ E).arrowCongr e).toHomeomorph.subtype ?_
  intro Q
  change Function.RightInverse J Q ↔ ∀ u : J.range, e (Q u) = u
  constructor
  · intro h u
    obtain ⟨u, z, rfl⟩ := u
    change e (Q (J z)) = e z
    rw [h z]
  · intro h z
    apply e.injective
    exact h (e z)
omit [FiniteDimensional ℝ E] in
theorem ac0B (J : F →L[ℝ] E) (hJ : Function.Injective J)
    (Q : J.gcH) :
    ((J.kvV hJ) Q).val.ker = Q.val.ker := by
  let e := (LinearEquiv.ofInjective J.toLinearMap hJ).toContinuousLinearEquiv
  ext x
  change e (Q.val x) = 0 ↔ Q.val x = 0
  exact e.map_eq_zero_iff
noncomputable def geU (J : F →L[ℝ] E)
    (hJ : Function.Injective J) :
    J.range.d0V ≃ₜ J.gcH :=
  J.range.acZ9.trans (J.kvV hJ).symm
theorem niy (J : F →L[ℝ] E) (hJ : Function.Injective J)
    (K : J.range.d0V) :
    ((J.geU hJ) K).val.ker = K.val.subspace := by
  rw [← J.ac0B hJ]
  have he : (J.kvV hJ) ((J.geU hJ) K) =
      J.range.dKF K :=
    (J.kvV hJ).apply_symm_apply _
  rw [he]
  exact J.range.kvR K
end ContinuousLinearMap
namespace AbstractSimplicialComplex
end AbstractSimplicialComplex
end
section
open Set
namespace Submodule
variable {E : Type*} [Qa E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
noncomputable def niw (L T : Submodule ℝ E) (hLT : L ≤ T) :
    (L × ↥((L.comap T.subtype)ᗮ)) ≃L[ℝ] T :=
  (((comapSubtypeEquivOfLe hLT).symm.toContinuousLinearEquiv.prodCongr
    (ContinuousLinearEquiv.refl ℝ ↥((L.comap T.subtype)ᗮ))).trans
      (ContinuousLinearEquiv.prodComm ℝ _ _)).trans
        (L.comap T.subtype).dKE.symm
theorem ac0k (L T : Submodule ℝ E) (hLT : L ≤ T)
    (x : L) : ((L.niw T hLT (x, 0) : T) : E) = x := by
  change ((0 : T) + ((comapSubtypeEquivOfLe hLT).symm x : T) : E) = x
  change (0 : E) + (x : E) = x
  exact zero_add _
noncomputable def ktX (T : Submodule ℝ E) (p : E) : T →ᴬ[ℝ] E :=
  ((AffineIsometryEquiv.vaddConst ℝ p).toAffineIsometry.comp
    T.subtypeₗᵢ.toAffineIsometry).toContinuousAffineMap
omit [FiniteDimensional ℝ E] in
theorem ac0l (T : Submodule ℝ E) (p : E) (x : T) :
    T.ktX p x = (x : E) + p := rfl
omit [FiniteDimensional ℝ E] in
theorem acHD (T : Submodule ℝ E) (p : E) :
    (T.ktX p).contLinear = T.subtypeL := by
  ext x
  rfl
theorem acHE (A : AffineSubspace ℝ E)
    (T : Submodule ℝ E) (hAT : A.direction ≤ T) (p : A) (x : A.direction) :
    T.ktX p (A.direction.niw T hAT (x, 0)) =
      A.f6K p x := by
  rw [ac0l, ac0k,
    AffineSubspace.ac0m]
end Submodule
end
section
universe w z v
open Set Topology
namespace Geometry
theorem fF.q0y
    {U V : Type*} [Qa U] [Qb ℝ U]
    [Qa V] [Qb ℝ V]
    {F : U → V} {D : Set U} (hF : fF F D) (hD : D.Nonempty) :
    ∃ S : Set D, S.Finite ∧
      ∀ (X : Type z) [Qc X] (q : X → V), IsLocallyInjective q →
        ∀ (E : Type w) [Qc E] [T2Space E] [ConnectedSpace E]
          (p : E → X), IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) →
          ∀ (Y : Type v) [Qc Y] (j : C(Y, E)), Function.Injective j →
            ∀ (f : C(D, X)), (∀ u, q (f u) = F u) →
            ∀ (g : C(D, Y)), (∀ u, p (j (g u)) = f u) →
            ∀ (r : C(X, X)), (ContinuousMap.id X).HomotopyRel r (range f) →
              (∀ x, r x ∈ range f) →
              IsLocallyInjective (q ∘ p ∘ j) ∧
                (f '' S).ncard < (g '' S).ncard ∧ (g '' S).ncard ≤ S.ncard ∧
                  S.ncard - (g '' S).ncard < S.ncard - (f '' S).ncard := by
  obtain ⟨S, hS, hcount⟩ := hF.ac5q hD
  refine ⟨S, hS, ?_⟩
  intro X instX q hq E instE idz mOW p hp htwo Y afCa j hj
    f hqf g hpg r H hr
  have j69 : IsLocallyInjective (j : Y → E) :=
    fun y => ⟨univ, isOpen_univ, mem_univ y, hj.injOn⟩
  have hlocal : IsLocallyInjective (q ∘ p ∘ j) :=
    (hq.comp hp.isLocalHomeomorph.isLocallyInjective hp.continuous).comp
      j69 j.continuous
  have himage : ((j.comp g) '' S).ncard = (g '' S).ncard := by
    change ((fun u => j (g u)) '' S).ncard = (g '' S).ncard
    rw [← image_image]
    exact ncard_image_of_injective _ hj
  have hstrict := hcount X q hq E p hp htwo f hqf (j.comp g) hpg r H hr
  rw [himage] at hstrict
  exact ⟨hlocal, hstrict⟩
end Geometry
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
  [FiniteDimensional ℝ F]
theorem ac5l (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) (Q : E →L[ℝ] F) (hinj : InjOn Q K.space)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces,
      s ⊆ t ∧ t.card = Module.finrank ℝ F + 1)
    {x : E} (hx : x ∈ K.space)
    (hpair : ∀ s ∈ K.faces, s.card = Module.finrank ℝ F →
      x ∈ convexHull ℝ (s : Set E) → K.d0U (Module.finrank ℝ F) s) :
    Q x ∈ interior (Q '' K.space) := by
  classical
  let L := K.i4V Q hinj
  have q7 : L.faces = (fun s : Finset E => s.image Q) '' K.faces :=
    K.g0y Q hinj
  have oD : L.space = Q '' K.space := K.rMe Q hinj
  have hcard : ∀ s ∈ K.faces, (s.image Q).card = s.card := fun s hs =>
    Finset.card_image_of_injOn (hinj.mono (K.subset_space hs))
  have nmL : InjOn (fun s : Finset E => s.image Q) K.faces := by
    intro s hs t ht he
    apply Finset.coe_injective
    apply (hinj.image_eq_image_iff (K.subset_space hs) (K.subset_space ht)).mp
    simpa only [Finset.coe_image] using congrArg (fun r : Finset F => (r : Set F)) he
  have ac5m : L.faces.Finite := by
    rw [q7]
    exact hfinite.image _
  have dhi : ∀ s ∈ L.faces, ∃ t ∈ L.faces,
      s ⊆ t ∧ t.card = Module.finrank ℝ F + 1 := by
    intro s hs
    rw [q7] at hs
    obtain ⟨v, hv, rfl⟩ := hs
    obtain ⟨w, hw, hvw, dgL⟩ := hpure v hv
    refine ⟨w.image Q, q7 ▸ mem_image_of_mem _ hw, Finset.image_subset_image hvw, ?_⟩
    rw [hcard w hw]
    exact dgL
  have hxL : Q x ∈ L.space := oD ▸ mem_image_of_mem Q hx
  have akj := L.rN6 ac5m dhi hxL
  rw [oD] at akj
  apply akj
  intro s hs ac5n hxs
  rw [q7] at hs
  obtain ⟨v, hv, rfl⟩ := hs
  have hvcard : v.card = Module.finrank ℝ F := by
    rwa [hcard v hv] at ac5n
  have hxv : x ∈ convexHull ℝ (v : Set E) := by
    rw [Finset.coe_image] at hxs
    have himage : Q '' convexHull ℝ (v : Set E) = convexHull ℝ (Q '' (v : Set E)) := by
      simpa only [LinearMap.coe_toAffineMap, ContinuousLinearMap.coe_coe] using
        Q.toLinearMap.toAffineMap.image_convexHull (v : Set E)
    rw [← himage] at hxs
    obtain ⟨y, hyv, hyx⟩ := hxs
    have he := hinj (K.convexHull_subset_space hv hyv) hx hyx
    exact he ▸ hyv
  obtain ⟨t, ht, u, hu, hvt, hvu, htcard, hucard, htu⟩ := hpair v hv hvcard hxv
  refine ⟨t.image Q, q7 ▸ mem_image_of_mem _ ht,
    u.image Q, q7 ▸ mem_image_of_mem _ hu,
    Finset.image_subset_image hvt, Finset.image_subset_image hvu, ?_, ?_, ?_⟩
  · rw [hcard t ht]
    exact htcard
  · rw [hcard u hu]
    exact hucard
  · exact fun he => htu (nmL ht hu he)
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.aIv
variable {E : Type*} [Qa E] [Qb ℝ E]
def bwY (W : aIv E) : Prop :=
  ∀ x ∈ W.carrier,
    x ∈ closure ((W.carrier ∩ {y | W.height y = W.height x}) \ {x}) →
    x ∈ closure (W.carrier ∩ {y | W.height y < W.height x}) ∧
      x ∈ closure (W.carrier ∩ {y | W.height x < W.height y})
theorem bwY.bX7 {W : aIv E}
    (hW : W.bwY) (c : ℝ) :
    (W.bX7 c).bwY := by
  simpa only [bwY, njL, koJ,
    sub_left_inj, sub_lt_sub_iff_right] using hW
theorem abEw (W : aIv E)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hWK : W.carrier = K.space) (hA : InjOn W.height K.vertices) :
    W.bwY := by
  intro x _ hacc
  have acPj : x ∈ closure ((K.space ∩ {y | W.height y = W.height x}) \ {x}) := by
    simpa only [hWK] using hacc
  simpa only [hWK] using
    K.acPk hK W.height hA acPj
end Geometry.aIv
end
section
open Set
namespace Homeomorph
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem acJx
    {S s s' T : Set E} (A : E →ᵃ[ℝ] ℝ) {t β : ℝ}
    (hs' : IsClosed s') (hunion : s ∪ s' = S)
    (j8 : s ∩ s' ⊆ {x | A x = 0}) (ht : 0 < t)
    (yP : ∀ a b : ℝ, t < a → b ≤ β →
      ∃ G : (s ∩ {x | A x ∈ Icc a b} : Set E) ≃ₜ
          (T ∩ {x | A x ∈ Icc a b} : Set E),
        G.f8 ∧ ∀ x, A (G x) = A x)
    (hsource : ∀ x ∈ S, A x ∈ Ioo (0 : ℝ) β →
      x ∈ closure (S ∩ {y | A y < A x}) ∧
        x ∈ closure (S ∩ {y | A x < A y})) :
    ∀ x ∈ T, A x ∈ Ioo t β →
      x ∈ closure (T ∩ {y | A y < A x}) ∧
        x ∈ closure (T ∩ {y | A x < A y}) := by
  intro x hx hxA
  obtain ⟨a, hta, hac⟩ := exists_between hxA.1
  obtain ⟨b, hcb, hbβ⟩ := exists_between hxA.2
  obtain ⟨G, _, hGA⟩ := yP a b hta hbβ.le
  let Z := s' ∩ {y | A y ∈ Icc a b}
  have hZ : IsClosed Z := hs'.inter (isClosed_Icc.preimage A.continuous_of_finiteDimensional)
  have hcover : ((s ∩ {y | A y ∈ Icc a b}) ∩ {y | A y ∈ Icc a b}) ∪ Z =
      S ∩ {y | A y ∈ Icc a b} := by
    ext y
    constructor
    · rintro (⟨⟨hys, hyA⟩, _⟩ | ⟨hys', hyA⟩)
      · exact ⟨hunion.subset (Or.inl hys), hyA⟩
      · exact ⟨hunion.subset (Or.inr hys'), hyA⟩
    · intro hy
      rcases hunion.symm.subset hy.1 with hys | hys'
      · exact Or.inl ⟨⟨hys, hy.2⟩, hy.2⟩
      · exact Or.inr ⟨hys', hy.2⟩
  let y := G.symm ⟨x, ⟨hx, ⟨hac.le, hcb.le⟩⟩⟩
  have hGy : (G y : E) = x := congrArg Subtype.val (G.apply_symm_apply _)
  have hyA : A y = A x := (hGA y).symm.trans (congrArg A hGy)
  have hypos : 0 < A y := hyA.symm ▸ ht.trans hxA.1
  have hyZ : (y : E) ∉ Z := fun hy => hypos.ne' (j8 ⟨y.property.1, hy.1⟩)
  obtain ⟨hlo, hhi⟩ := hsource y (hunion.subset (Or.inl y.property.1))
    ⟨hypos, hyA.symm ▸ hxA.2⟩
  have ajv := G.ni4 A A
    A.continuous_of_finiteDimensional hGA hZ hcover y hyZ
      (hyA.symm ▸ hac) (hyA.symm ▸ hcb) hlo hhi
  rw [hGy] at ajv
  exact ⟨closure_mono (inter_subset_inter_left _ inter_subset_left) ajv.1,
    closure_mono (inter_subset_inter_left _ inter_subset_left) ajv.2⟩
end Homeomorph
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
  {K : SimplicialComplex ℝ E} {f : E → F}
theorem n9.koK (hf : K.n9 f)
    (hinj : InjOn f K.space) {n : ℕ}
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = n) :
    ∀ s ∈ (hf.afc hinj).faces,
      ∃ t ∈ (hf.afc hinj).faces, s ⊆ t ∧ t.card = n := by
  classical
  intro s hs
  rw [hf.aq0 hinj] at hs
  obtain ⟨u, hu, rfl⟩ := hs
  obtain ⟨t, ht, hut, hcard⟩ := hpure u hu
  refine ⟨t.image f, (hf.aNm hinj (K.subset_space ht)).mpr ht,
    Finset.image_subset_image hut, ?_⟩
  exact (Finset.card_image_iff.mpr (hinj.mono (K.subset_space ht))).trans hcard
variable [Qe E] [Qe F]
theorem n9.abS7 (hf : K.n9 f)
    (hinj : InjOn f K.space) (hfinite : K.faces.Finite) {s : Finset E} (hs : s ∈ K.faces)
    (hconn : IsConnected (K.aaQ s).space) :
    IsConnected ((hf.afc hinj).aaQ (s.image f)).space := by
  rw [(hf.gVo hinj hs).1]
  have acMH : (K.aaQ s).n9 f := fun t ht => hf t ht.1
  exact hconn.image f (acMH.continuousOn (cwM hfinite s))
theorem n9.bYK (hf : K.n9 f)
    (hinj : InjOn f K.space) {s : Finset E} (hs : s ∈ K.faces) :
    ((hf.afc hinj).aaQ (s.image f)).vertices.ncard =
      (K.aaQ s).vertices.ncard := by
  rw [(hf.gVo hinj hs).2]
  exact (hinj.mono ((K.cwm s).trans
    (sdiff_subset.trans K.vertices_subset_space))).ncard_image
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
theorem kqx (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {ι : Type*} [Finite ι]
    (J : ι → SimplicialComplex ℝ E) (hJ : ∀ i, (J i).faces.Finite)
    {f : E → F} (hf : ∀ i, (J i).n9 f)
    (hcover : K.space ⊆ ⋃ i, (J i).space) : fF f K.space := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : ∀ i, Fintype (J i).faces := fun i => (hJ i).fintype
  let T : (Σ i, (J i).faces) → Finset E := fun p => p.2.val
  let N := hK.toFinset.sup Finset.card
  have hN (r : Finset E) (hr : r ∈ K.faces) : r.card ≤ N + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hr)).trans (Nat.le_succ N)
  have hT (p : Σ i, (J i).faces) : Qp ℝ ((↑) : T p → E) :=
    (J p.1).indep p.2.property
  have hcov (x : E) (hx : x ∈ K.space) : ∃ p, x ∈ convexHull ℝ (T p : Set E) := by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨r, hr, hxr⟩ := SimplicialComplex.mem_space_iff.mp hxi
    exact ⟨⟨i, r, hr⟩, hxr⟩
  obtain ⟨R, hR, hRK, _, href⟩ :=
    K.i1t hK hN T hT hcov
  refine ⟨R, hR, hRK.aaN, ?_⟩
  intro r hr
  obtain ⟨p, hp⟩ := href r hr
  obtain ⟨a, ha⟩ := hf p.1 p.2.val p.2.property
  exact ⟨a, ha.mono hp⟩
theorem fF.union {f : E → F} {s u : Set E}
    (hs : fF f s) (hu : fF f u)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (oD : K.space = s ∪ u) :
    fF f (s ∪ u) := by
  obtain ⟨S, hS, rfl, hfS⟩ := hs
  obtain ⟨U, hU, rfl, hfU⟩ := hu
  let J : Bool → SimplicialComplex ℝ E := fun b => if b then S else U
  have hJ (b : Bool) : (J b).faces.Finite := by cases b <;> assumption
  have hfJ (b : Bool) : (J b).n9 f := by cases b <;> assumption
  have hcover : K.space ⊆ ⋃ b, (J b).space := by
    intro x hx
    rw [oD] at hx
    rcases hx with hx | hx
    · exact mem_iUnion.mpr ⟨true, hx⟩
    · exact mem_iUnion.mpr ⟨false, hx⟩
  rw [← oD]
  exact kqx K hK J hJ hfJ hcover
end Geometry
namespace Homeomorph
theorem kgI {E F : Type*}
    [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qb ℝ F]
    {s u : Set E} {t v : Set F} (e : s ≃ₜ t) (d : u ≃ₜ v)
    (he : e.f8) (hd : d.f8)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (oD : K.space = s ∪ u)
    (adq : ∀ x : s, (x : E) ∈ u ↔ (e x : F) ∈ v)
    (hagree : ∀ (x : E) (hxs : x ∈ s) (hxu : x ∈ u),
      (e ⟨x, hxs⟩ : F) = (d ⟨x, hxu⟩ : F)) :
    ∃ H : (s ∪ u : Set E) ≃ₜ (t ∪ v : Set F), H.f8 ∧
      (∀ x : s, (H ⟨x, Or.inl x.property⟩ : F) = e x) ∧
      (∀ x : u, (H ⟨x, Or.inr x.property⟩ : F) = d x) := by
  classical
  obtain ⟨f, hf, hef⟩ := he
  obtain ⟨g, hg, hdg⟩ := hd
  obtain ⟨H, hHs, hHu⟩ := ftN hf.isCompact hg.isCompact e d adq hagree
  let h : E → F := fun x => if hx : x ∈ s ∪ u then H ⟨x, hx⟩ else 0
  have hh (x : (s ∪ u : Set E)) : h x = (H x : F) := by
    dsimp only [h]
    rw [dif_pos x.property]
  have hfs : EqOn f h s := by
    intro x hx
    exact (hef ⟨x, hx⟩).symm.trans ((hHs ⟨x, hx⟩).symm.trans (hh ⟨x, Or.inl hx⟩).symm)
  have hgu : EqOn g h u := by
    intro x hx
    exact (hdg ⟨x, hx⟩).symm.trans ((hHu ⟨x, hx⟩).symm.trans (hh ⟨x, Or.inr hx⟩).symm)
  exact ⟨H, ⟨h, (hf.congr hfs).union (hg.congr hgu) K hK oD,
    fun x => (hh x).symm⟩, hHs, hHu⟩
end Homeomorph
end
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [Qa F] [Qb ℝ F]
  {s s' b : Set E} {t t' c : Set F} {e : s ≃ₜ t}
theorem f8.setCongr (he : e.f8) (hs : s = s') (ht : t = t') :
    ((Homeomorph.setCongr hs.symm).trans (e.trans (Homeomorph.setCongr ht))).f8 := by
  obtain ⟨f, hf, he⟩ := he
  exact ⟨f, hs ▸ hf, fun x => he ⟨x, hs.symm ▸ x.property⟩⟩
theorem f8.aqz [FiniteDimensional ℝ E]
    (he : e.f8) (hb : b ⊆ s) (hc : c ⊆ t)
    (hmem : ∀ x : s, (x : E) ∈ b ↔ (e x : F) ∈ c)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (oD : J.space = b) :
    (e.aqz hb hc hmem).f8 := by
  obtain ⟨f, hf, he⟩ := he
  refine ⟨f, ?_, fun x => he ⟨x, hb x.property⟩⟩
  rw [← oD]
  exact hf.restrict J hJ (oD.subset.trans hb)
end Homeomorph
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E F ι V : Type*} [Qa E] [Qb ℝ E]
  [Qa F] [Qb ℝ F] [Finite ι]
  [Qe E] [Qe F]
theorem gQZ (a b : ι → E) (hne : ∀ i, a i ≠ b i)
    (hinter : ∀ i j, segment ℝ (a i) (b i) ∩ segment ℝ (a j) (b j) ⊆
      convexHull ℝ (({a i, b i} : Set E) ∩ {a j, b j})) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧
      (∀ s : Finset E, s ∈ K.faces ↔ s.Nonempty ∧ ∃ i, s ⊆ {a i, b i}) ∧
      K.space = ⋃ i, segment ℝ (a i) (b i) := by
  classical
  let e : ι → Finset E := fun i => {a i, b i}
  have hind : ∀ s ∈ range e, Qp ℝ ((↑) : s → E) := by
    rintro _ ⟨i, rfl⟩
    change Qp ℝ ((↑) : ↥(e i : Set E) → E)
    rw [show (e i : Set E) = {a i, b i} by simp only [e, Finset.coe_pair]]
    have h := (affineIndependent_of_ne ℝ (hne i)).range
    rw [Matrix.range_cons_cons_empty] at h
    exact h
  have ad5 : ∀ s ∈ range e, ∀ t ∈ range e,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ t) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    simpa only [e, Finset.coe_pair, convexHull_pair] using hinter i j
  refine ⟨dYo (range e) hind ad5,
    gcD (finite_range e) hind ad5, ?_, ?_⟩
  · intro s
    change (s.Nonempty ∧ ∃ t ∈ range e, s ⊆ t) ↔ _
    constructor
    · rintro ⟨hs, _, ⟨i, rfl⟩, hsi⟩
      exact ⟨hs, i, hsi⟩
    · rintro ⟨hs, i, hsi⟩
      exact ⟨hs, e i, mem_range_self i, hsi⟩
  · rw [gXB, biUnion_range]
    simp only [e, Finset.coe_pair, convexHull_pair]
omit [Finite ι] in
private theorem rHp (K : SimplicialComplex ℝ E)
    (a b : ι → V) (p : V → E)
    (hcover : ∀ v, ∃ i, v = a i ∨ v = b i)
    (q7 : ∀ s : Finset E, s ∈ K.faces ↔
      s.Nonempty ∧ ∃ i, s ⊆ {p (a i), p (b i)}) : K.vertices = range p := by
  classical
  ext x
  change ({x} : Finset E) ∈ K.faces ↔ _
  rw [q7]
  simp only [Finset.singleton_nonempty, true_and, Finset.singleton_subset_iff,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl | rfl⟩ <;> exact mem_range_self _
  · rintro ⟨v, rfl⟩
    obtain ⟨i, rfl | rfl⟩ := hcover v
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr rfl⟩
omit [Finite ι] in
private theorem rHq (K : SimplicialComplex ℝ E)
    (L : SimplicialComplex ℝ F) (a b : ι → V) (p : V → E) (q : V → F)
    (hK : ∀ s : Finset E, s ∈ K.faces ↔
      s.Nonempty ∧ ∃ i, s ⊆ {p (a i), p (b i)})
    (hL : ∀ s : Finset F, s ∈ L.faces ↔
      s.Nonempty ∧ ∃ i, s ⊆ {q (a i), q (b i)})
    (v : E → F) (hv : ∀ x, v (p x) = q x) :
    ∀ s ∈ K.faces, ∃ t ∈ L.faces, v '' (s : Set E) ⊆ (t : Set F) := by
  classical
  intro s hs
  obtain ⟨_, i, hsi⟩ := (hK s).mp hs
  refine ⟨{q (a i), q (b i)}, (hL _).mpr
    ⟨Finset.insert_nonempty _ _, i, Finset.Subset.refl _⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rcases Finset.mem_insert.mp (hsi hx) with rfl | hx
  · rw [hv]
    exact Finset.mem_insert_self _ _
  · rw [Finset.mem_singleton.mp hx, hv]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Nonempty V]
omit [Qe E] [Qe F] in
theorem rbo (a b : ι → V)
    (hne : ∀ i, a i ≠ b i) (hcover : ∀ v, ∃ i, v = a i ∨ v = b i)
    (p : V → E) (q : V → F) (hp : Function.Injective p) (hq : Function.Injective q)
    (acLY : ∀ i j, segment ℝ (p (a i)) (p (b i)) ∩
      segment ℝ (p (a j)) (p (b j)) ⊆
        convexHull ℝ (({p (a i), p (b i)} : Set E) ∩ {p (a j), p (b j)}))
    (jmf : ∀ i j, segment ℝ (q (a i)) (q (b i)) ∩
      segment ℝ (q (a j)) (q (b j)) ⊆
        convexHull ℝ (({q (a i), q (b i)} : Set F) ∩ {q (a j), q (b j)})) :
    ∃ (f : E → F)
      (e : (⋃ i, segment ℝ (p (a i)) (p (b i))) ≃ₜ
        (⋃ i, segment ℝ (q (a i)) (q (b i)))),
      e.f8 ∧ (∀ v, f (p v) = q v) ∧
        ∀ x, (e x : F) = f x := by
  classical
  obtain ⟨K, hK, e3o, hKs⟩ := gQZ
    (p ∘ a) (p ∘ b) (fun i => hp.ne (hne i)) acLY
  obtain ⟨L, _, iSj, hLs⟩ := gQZ
    (q ∘ a) (q ∘ b) (fun i => hq.ne (hne i)) jmf
  have hKv := rHp K a b p hcover e3o
  have hLv := rHp L a b q hcover iSj
  let v : E → F := fun x => q (Function.invFun p x)
  let w : F → E := fun y => p (Function.invFun q y)
  have hv (x : V) : v (p x) = q x := congrArg q (Function.leftInverse_invFun hp x)
  have hw (x : V) : w (q x) = p x := congrArg p (Function.leftInverse_invFun hq x)
  obtain ⟨f, _, H, hf, _, hfv, _, hH, _⟩ :=
    K.gWJ L hK v w
      (rHq K L a b p q e3o iSj v hv)
      (rHq L K a b q p iSj e3o w hw)
      (by
        intro x hx
        obtain ⟨u, rfl⟩ := hKv.subset hx
        rw [hv, hw])
      (by
        intro y hy
        obtain ⟨u, rfl⟩ := hLv.subset hy
        rw [hw, hv])
  let e := (Homeomorph.setCongr hKs.symm).trans
    (H.trans (Homeomorph.setCongr hLs))
  have heval (x) : (e x : F) = f x := hH ⟨x, hKs.symm ▸ x.property⟩
  refine ⟨f, e, ⟨f, ⟨K, hK, hKs, hf⟩, heval⟩, ?_, heval⟩
  intro u
  exact (hfv (hKv.symm.subset (mem_range_self u))).trans (hv u)
end Geometry.SimplicialComplex
end
section
open Set bnj unitInterval
open scoped BigOperators
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
open scoped Classical in
theorem acN8
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hLK : L ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ L.vertices) → s ∈ L.faces) :
    ∃ w : E → ℝ, K.n9 w ∧
      (∀ v ∈ K.vertices, w v = if v ∈ L.vertices then 1 else 0) ∧
      (∀ x ∈ L.space, w x = 1) ∧
      ∀ c : ℝ, 0 < c → c < 1 →
        let N : Set E := {x | x ∈ K.space ∧ c ≤ w x}
        Qj N ∧ L.space ⊆ N ∧
          ∃ U : Set K.space, IsOpen U ∧
            (∀ x : K.space, (x : E) ∈ L.space → x ∈ U) ∧ Subtype.val '' U ⊆ N ∧
            ∃ H : C(I × N, E), (∀ z, H z ∈ N) ∧
              (∀ x : N, H (0, x) = (x : E)) ∧
              (∀ x : N, H (1, x) ∈ L.space) ∧
              (∀ (t : I) (x : N), (x : E) ∈ L.space → H (t, x) = (x : E)) ∧
              (∀ (B : SimplicialComplex ℝ E), B ≤ K →
                ∀ (t : I) (x : N), (x : E) ∈ B.space → H (t, x) ∈ B.space) ∧
              ∀ (t : I) (x : N), w (H (t, x)) =
                (1 - (t : ℝ)) * w x + (t : ℝ) := by
  classical
  let : Fintype K.vertices := (K.asy hK).fintype
  let A := K.lJ.toPreAbstractSimplicialComplex
  let s := Finset.univ.filter (fun v : K.vertices => (v : E) ∈ L.vertices)
  let beta := bQ8 ((↑) : K.vertices → E)
  let m : (K.vertices → ℝ) →L[ℝ] ℝ := ∑ i ∈ s, ContinuousLinearMap.proj i
  have hm (q : K.vertices → ℝ) : m q = ∑ i ∈ s, q i := by simp [m]
  obtain ⟨f, hf, hleft⟩ := K.rIq
  have hfK (x : E) (hx : x ∈ K.space) : f x ∈ A.asf ∧ beta (f x) = x := by
    have hx' : x ∈ beta '' A.asf := K.nkd.symm ▸ hx
    obtain ⟨q, hq, hqx⟩ := hx'
    have hfx : f x = q := by rw [← hqx]; exact hleft hq
    exact ⟨hfx.symm ▸ hq, by rw [hfx]; exact hqx⟩
  let D : Set (K.vertices → ℝ) := A.asf ∩ aSo s
  have hD : beta '' D = L.space :=
    (K.acN9 L.vertices).trans
      (congrArg SimplicialComplex.space (acOa hLK kL))
  have hfL (x : E) (hx : x ∈ L.space) : f x ∈ D := by
    obtain ⟨q, hq, hqx⟩ := hD.symm ▸ hx
    have hfx : f x = q := by rw [← hqx]; exact hleft hq.1
    exact hfx.symm ▸ hq
  let w : E → ℝ := m ∘ f
  have hw : K.n9 w := hf.postcomp m.toContinuousAffineMap
  have hwL (x : E) (hx : x ∈ L.space) : w x = 1 :=
    (hm (f x)).trans (gfm (hfL x hx).2)
  have hfv (v : K.vertices) : f (v : E) = Pi.single v 1 := by
    have af9 : Pi.single v (1 : ℝ) ∈ A.asf := by
      apply A.efV (K.lJ.singleton_mem v)
      refine ⟨single_mem_stdSimplex ℝ v, ?_⟩
      intro i hi
      simp only [Finset.mem_singleton] at hi
      simp [Ne.symm hi]
    simpa only [km8] using hleft af9
  refine ⟨w, hw, ?_, hwL, ?_⟩
  · intro v hv
    change m (f v) = _
    rw [hfv ⟨v, hv⟩, hm]
    simp [s, Pi.single_apply]
  · intro c hc hc1
    let N : Set E := {x | x ∈ K.space ∧ c ≤ w x}
    let B : Set (K.vertices → ℝ) :=
      {q | q ∈ A.asf ∧ c ≤ ∑ i ∈ s, q i}
    obtain ⟨hB, _, _, _, _, _, T, hTB, hT0, hT1, bUC, acOb, acOc⟩ :=
      A.acOd s hc hc1
    have rIr (q : B) : beta q ∈ N := by
      refine ⟨?_, ?_⟩
      · rw [← K.nkd]
        exact mem_image_of_mem beta q.property.1
      · change c ≤ m (f (beta q))
        rw [hleft q.property.1, hm]
        exact q.property.2
    have hfB (x : N) : f x ∈ B := by
      refine ⟨(hfK x x.property.1).1, ?_⟩
      rw [← hm]
      exact x.property.2
    have himage : beta '' B = N := by
      apply Subset.antisymm
      · rintro _ ⟨q, hq, rfl⟩
        exact rIr ⟨q, hq⟩
      · intro x hx
        exact ⟨f x, hfB ⟨x, hx⟩, (hfK x hx.1).2⟩
    have hN : Qj N := himage ▸ hB.image beta.continuous
    have hLN : L.space ⊆ N := fun x hx =>
      ⟨zV hLK hx, by rw [hwL x hx]; exact hc1.le⟩
    let U : Set K.space := {x | c < w x}
    have hwc : Qi (fun x : K.space => w x) :=
      (hw.continuousOn hK).comp_continuous continuous_subtype_val (fun x => x.property)
    have hU : IsOpen U := isOpen_lt continuous_const hwc
    have hLU (x : K.space) (hx : (x : E) ∈ L.space) : x ∈ U := by
      change c < w x
      rw [hwL x hx]
      exact hc1
    have hUN : Subtype.val '' U ⊆ N := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x.property, hx.le⟩
    let j : N → B := fun x => ⟨f x, hfB x⟩
    have hj : Qi j :=
      ((hf.continuousOn hK).comp_continuous continuous_subtype_val
        (fun x : N => x.property.1)).subtype_mk _
    let H : C(I × N, E) :=
      ⟨fun z => beta (T (z.1, j z.2)), beta.continuous.comp
        (T.continuous.comp (continuous_fst.prodMk (hj.comp continuous_snd)))⟩
    refine ⟨hN, hLN, U, hU, hLU, hUN, H, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z
      exact rIr ⟨T (z.1, j z.2), hTB (z.1, j z.2)⟩
    · intro x
      change beta (T (0, j x)) = x
      rw [hT0]
      exact (hfK x x.property.1).2
    · intro x
      rw [← hD]
      exact mem_image_of_mem beta (hT1 (j x))
    · intro t x hx
      change beta (T (t, j x)) = x
      rw [bUC t (j x) (hfL x hx)]
      exact (hfK x x.property.1).2
    · intro R hRK t x hx
      obtain ⟨r, hr, hxr⟩ := mem_space_iff.mp hx
      have hrK : r ∈ K.faces := hRK hr
      rw [K.gUE] at hrK
      obtain ⟨u, hu, hur⟩ := hrK
      have hxu : (x : E) ∈ beta '' aSo u := by
        change (x : E) ∈ bQ8 ((↑) : K.vertices → E) '' aSo u
        rw [dY3, ← hur]
        exact hxr
      obtain ⟨q, hqu, hqx⟩ := hxu
      have hfq : f x = q := by
        rw [← hqx]
        exact hleft (A.efV hu hqu)
      apply R.convexHull_subset_space hr
      rw [hur, ← dY3 ((↑) : K.vertices → E) u]
      refine ⟨T (t, j x), acOb t (j x) u ?_, rfl⟩
      change f x ∈ aSo u
      rw [hfq]
      exact hqu
    · intro t x
      change m (f (beta (T (t, j x)))) = (1 - (t : ℝ)) * m (f x) + (t : ℝ)
      rw [hleft (hTB (t, j x)).1, hm, acOc, hm]
end Geometry.SimplicialComplex
end
section
open Set Metric
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
theorem mLc
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → F} (hf : ContinuousOn f K.space) {S : Set E}
    (hSK : S ⊆ K.space) (hfS : fF f S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : E → F) (R : SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.aqi K ∧ R.n9 g ∧
      EqOn g f R.vertices ∧ EqOn g f S ∧
      ∀ x ∈ K.space, ‖g x - f x‖ < ε := by
  classical
  have huc := (K.adC hK).uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδ, hδf⟩ := (Metric.uniformContinuousOn_iff.mp huc) (ε / 2) (half_pos hε)
  let N := hK.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  obtain ⟨L, hL, hLK, hLN, hLd⟩ :=
    K.gRL hK hN (half_pos hδ)
  obtain ⟨J, hJ, hJS, hfJ⟩ := hfS
  let : Fintype J.faces := hJ.fintype
  choose H hH using fun t : J.faces =>
    t.val.cLO (J.indep t.property)
  let ccW := Finset.univ.biUnion H
  obtain ⟨R, hR, hRL, _, hRH⟩ :=
    L.bNi hL hLN ccW
  have hRK : R.aqi K := hRL.trans hLK
  have hRd (s : Finset E) (hs : s ∈ R.faces) :
      diam (convexHull ℝ (s : Set E)) ≤ δ / 2 := by
    obtain ⟨t, ht, hst⟩ := hRL.bDU s hs
    exact (diam_mono hst (t.finite_toSet.isCompact_convexHull ℝ).isBounded).trans
      (hLd t ht)
  obtain ⟨g, hg, hgv⟩ := R.cMj f
  have am4 (s : Finset E) (hs : s ∈ R.faces) : (s : Set E) ⊆ R.vertices := by
    rw [vertices_eq]
    exact subset_biUnion_of_mem hs
  refine ⟨g, R, hR, hRK, hg, hgv, ?_, ?_⟩
  · intro x hx
    have hxR : x ∈ R.space := hRK.aaN.symm ▸ hSK hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp (hJS.symm ▸ hx)
    let i : J.faces := ⟨t, ht⟩
    have hHi : ∀ A ∈ H i, R.aTV A := fun A hA =>
      hRH A (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hA⟩)
    have hxH : ∀ A ∈ H i, A x ≤ 0 := by
      change x ∈ {y | ∀ A ∈ H i, A y ≤ 0}
      rw [← hH i]
      exact hxt
    obtain ⟨s, hs, hxs, hsH⟩ := R.eD8 (H i) hHi hxR hxH
    have hst : (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
      intro v hv
      rw [hH i]
      exact hsH v hv
    obtain ⟨a, ha⟩ := hg s hs
    obtain ⟨b, hb⟩ := hfJ t ht
    have hab : EqOn a.toAffineMap b.toAffineMap (s : Set E) := by
      intro v hv
      exact (ha (subset_convexHull ℝ _ hv)).symm.trans
        ((hgv (am4 s hs hv)).trans (hb (hst hv)))
    have ajL : x ∈ convexHull ℝ (t : Set E) :=
      convexHull_min hst (convex_convexHull ℝ _) hxs
    exact (ha hxs).trans
      ((AffineMap.eqOn_affineSpan hab (convexHull_subset_affineSpan _ hxs)).trans
        (hb ajL).symm)
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp (hRK.aaN.symm ▸ hx)
    apply lt_of_le_of_lt (hg.rGh hs hxs (f x) ?_)
      (half_lt_self hε)
    intro v hv
    have hvR := am4 s hs hv
    have hvK : v ∈ K.space := hRK.aaN ▸ R.vertices_subset_space hvR
    have hdist : dist v x < δ :=
      ((dist_le_diam_of_mem (s.finite_toSet.isCompact_convexHull ℝ).isBounded
        (subset_convexHull ℝ _ hv) hxs).trans (hRd s hs)).trans_lt (half_lt_self hδ)
    rw [hgv hvR]
    exact (show ‖f v - f x‖ < ε / 2 from
      by simpa only [dist_eq_norm] using hδf v hvK x hx hdist).le
theorem acL2
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → F} (hf : ContinuousOn f K.space) {S : Set E}
    (hSK : S ⊆ K.space) (hfS : fF f S)
    {W : Set F} (hW : IsOpen W) (hfW : MapsTo f K.space W) :
    ∃ g : E → F, fF g K.space ∧ EqOn g f S ∧
      ∀ x ∈ K.space, segment ℝ (f x) (g x) ⊆ W := by
  have himage : Qj (f '' K.space) :=
    (K.adC hK).image_of_continuousOn hf
  have hsub : f '' K.space ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    exact hfW hx
  obtain ⟨ρ, hρ, hρW⟩ := himage.exists_thickening_subset_open hW hsub
  obtain ⟨g, R, hR, hRK, hg, _, hgS, zL⟩ :=
    K.mLc hK hf hSK hfS hρ
  refine ⟨g, ⟨R, hR, hRK.aaN, hg⟩, hgS, ?_⟩
  intro x hx
  have ahG : segment ℝ (f x) (g x) ⊆ ball (f x) ρ :=
    (convex_ball (f x) ρ).segment_subset (mem_ball_self hρ)
      (by simpa only [mem_ball, dist_eq_norm] using zL x hx)
  intro y hy
  exact hρW (mem_thickening_iff.mpr ⟨f x, mem_image_of_mem f hx, ahG hy⟩)
end Geometry.SimplicialComplex
end
section
open Set Geometry
open scoped NNReal
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem fF.rhD
    {f : E → E} {C : Set E} (hf : fF f C) (hcv : Convex ℝ C)
    (hzero : ∀ x ∈ frontier C, f x = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| ≤ ε →
      ∃ H : E ≃ₜ E, (∀ x ∈ C, H x = x + t • f x) ∧
        (∀ x, x ∉ interior C → H x = x) ∧ H '' C = C ∧
        ∃ e : C ≃ₜ C, e.f8 ∧ ∀ x : C, (e x : E) = H x := by
  classical
  have e05 := hf
  obtain ⟨K, hK, hKC, q7⟩ := e05
  have hCc : IsClosed C := by
    rw [← hKC]
    exact (K.adC hK).isClosed
  obtain ⟨L, hL⟩ := hf.exists_lipschitzOnWith hcv
  have hu := hL.rFU hCc hzero
  let ε : ℝ := ((L : ℝ) + 1)⁻¹ / 2
  have hpos : 0 < (L : ℝ) + 1 := by positivity
  have hε : 0 < ε := div_pos (inv_pos.mpr hpos) (by norm_num)
  have heq : ε * ((L : ℝ) + 1) = 1 / 2 := by
    dsimp [ε]
    field_simp
  have hεL : ε * (L : ℝ) < 1 := by nlinarith
  refine ⟨ε, hε, fun t ht => ?_⟩
  have cQ : ‖t‖₊ * L < 1 := by
    apply NNReal.coe_lt_coe.mp
    simp only [NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_one]
    exact (mul_le_mul_of_nonneg_right ht L.coe_nonneg).trans_lt hεL
  have jg : LipschitzWith (‖t‖₊ * L) (fun x => t • C.indicator f x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, ← smul_sub, norm_smul, NNReal.coe_mul, coe_nnnorm, dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (hu.norm_sub_le x y) (norm_nonneg t)).trans_eq
      (mul_assoc _ _ _).symm
  obtain ⟨H, hH⟩ := jg.iY9 cQ
  have oA (x : E) (hx : x ∈ C) : H x = x + t • f x := by
    rw [hH, indicator_of_mem hx]
  have hfix (x : E) (hx : x ∉ interior C) : H x = x := by
    have hz : C.indicator f x = 0 := by
      by_cases hxC : x ∈ C
      · rw [indicator_of_mem hxC]
        exact hzero x ⟨subset_closure hxC, hx⟩
      · exact indicator_of_notMem hxC f
    rw [hH, hz, smul_zero, add_zero]
  have hmem (x : E) : H x ∈ C ↔ x ∈ C := by
    constructor
    · intro hx
      by_contra hn
      rw [hfix x (fun hi => hn (interior_subset hi))] at hx
      exact hn hx
    · intro hx
      by_contra hn
      have he : H x = x := H.injective (hfix (H x) (fun hi => hn (interior_subset hi)))
      exact hn (he.symm ▸ hx)
  have himage : H '' C = C := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hmem y).mpr hy
    · intro hx
      refine ⟨H.symm x, (hmem (H.symm x)).mp ?_, H.apply_symm_apply x⟩
      rwa [H.apply_symm_apply]
  let e : C ≃ₜ C := (H.image C).trans (Homeomorph.setCongr himage)
  refine ⟨H, oA, hfix, himage, e, ?_, fun _ => rfl⟩
  refine ⟨fun x => x + t • f x, ⟨K, hK, hKC, ?_⟩, fun x => oA x x.property⟩
  intro s hs
  obtain ⟨a, ha⟩ := q7 s hs
  refine ⟨ContinuousAffineMap.id ℝ E + t • a, ?_⟩
  intro x hx
  change x + t • f x = x + t • a x
  rw [ha hx]
end Geometry
end
section
open Set Geometry
namespace Geometry
variable {E : Type*} [Qa E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
abbrev c5T (d : ℕ) (S : Set E) :=
  {K : aLx E // Module.finrank ℝ K.subspace + d = Module.finrank ℝ E ∧
    K.subspace.aHD S}
noncomputable def rFm (d : ℕ) (S : Set E)
    (U : Submodule ℝ E) (hU : Module.finrank ℝ U = d)
    (hdisjoint : ∀ K : Submodule ℝ E, K.aHD S → Disjoint U K) :
    c5T d S ≃ₜ U.ktY S where
  toFun K := ⟨⟨K.val, (Submodule.isCompl_iff_disjoint U K.val.subspace (by
    have hdim := K.property.1
    omega)).mpr (hdisjoint _ K.property.2)⟩, K.property.2⟩
  invFun K := ⟨K.val.val, ⟨by
    have hdim := Submodule.finrank_add_eq_of_isCompl K.val.property
    omega, K.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk (fun _ => _) |>.subtype_mk (fun _ => _)
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun _ => _)
end Geometry
namespace AbstractSimplicialComplex
end AbstractSimplicialComplex
end
section
open Set
namespace Geometry.aIv
variable {E : Type*} [Qa E] [Qb ℝ E]
def cxf (W : aIv E) : Prop :=
  ∃ C : Set ℝ, C.Finite ∧
    ∀ x ∈ W.carrier, W.height x ∉ C →
      x ∈ closure (W.carrier ∩ {y | W.height y < W.height x}) ∧
        x ∈ closure (W.carrier ∩ {y | W.height x < W.height y})
theorem cxf.bX7 {W : aIv E}
    (hW : W.cxf) (c : ℝ) :
    (W.bX7 c).cxf := by
  obtain ⟨C, hC, ajv⟩ := hW
  refine ⟨(fun d : ℝ => d + c) ⁻¹' C, ?_, ?_⟩
  · exact hC.preimage (fun _ _ _ _ h => add_right_cancel h)
  · intro x hx hxC
    have ajL : W.height x ∉ C := by
      simpa only [mem_preimage, koJ, sub_add_cancel] using hxC
    simpa only [njL, koJ, sub_lt_sub_iff_right] using
      ajv x hx ajL
end Geometry.aIv
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qe E]
theorem acQ9 (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite)
    (hlin : ∀ s ∈ K.faces, Ql ℝ ((↑) : s → E))
    (hrad : InjOn (NormedSpace.normalize : E → E) K.space)
    (φ : E → ℝ) (hφ : K.n9 φ) (B C : E →ₗ[ℝ] ℝ)
    (hC : K.aTV C.toAffineMap)
    (hneg : ∀ x ∈ K.vertices, φ x < 0 ↔ B x < 0)
    (hpos : ∀ x ∈ K.vertices, 0 < φ x ↔ 0 < B x) :
    ∃ (r : E → ℝ) (hr : ∀ x ∈ K.vertices, 0 < r x) (f : E → E)
      (e : K.space ≃ₜ (K.cxv hlin hrad r hr).space),
      K.n9 f ∧
      (∀ x : K.space, (e x : E) = f x) ∧
      EqOn f (fun x => r x • x) K.vertices ∧ e.f8 ∧
      (∀ x : K.space, B (e x) = φ x) ∧
      (∀ x : K.space, C (e x) = 0 ↔ C x = 0) ∧
      ∀ x, r x = if B x = 0 then 1 else φ x / B x := by
  classical
  let r : E → ℝ := fun x => if B x = 0 then 1 else φ x / B x
  have hzero (x : E) (hx : x ∈ K.vertices) (hBx : B x = 0) : φ x = 0 := by
    rcases lt_trichotomy (φ x) 0 with hn | he | hp
    · have h := (hneg x hx).mp hn
      rw [hBx] at h
      exact (lt_irrefl _ h).elim
    · exact he
    · have h := (hpos x hx).mp hp
      rw [hBx] at h
      exact (lt_irrefl _ h).elim
  have hr (x : E) (hx : x ∈ K.vertices) : 0 < r x := by
    dsimp only [r]
    split_ifs with hBx
    · exact zero_lt_one
    · rcases lt_or_gt_of_ne hBx with hn | hp
      · exact div_pos_of_neg_of_neg ((hneg x hx).mpr hn) hn
      · exact div_pos ((hpos x hx).mpr hp) hp
  have acRn (x : E) (hx : x ∈ K.vertices) : B (r x • x) = φ x := by
    rw [map_smul, smul_eq_mul]
    by_cases hBx : B x = 0
    · rw [hBx, mul_zero, hzero x hx hBx]
    · dsimp only [r]
      rw [if_neg hBx, div_mul_cancel₀ _ hBx]
  obtain ⟨f, _, e, hf, _, hfv, hef, _⟩ :=
    K.geW hK hlin hrad r hr
  let Bc := B.toContinuousLinearMap.toContinuousAffineMap
  have ju : EqOn (B ∘ f) φ K.space := by
    apply (hf.postcomp Bc).c5b hφ
    intro x hx
    change B (f x) = φ x
    rw [hfv hx]
    exact acRn x hx
  have adH := hf.kuC r hr hfv C hC
  refine ⟨r, hr, f, e, hf, hef, hfv, ⟨f, hf.afb hK, hef⟩,
    ?_, ?_, fun _ => rfl⟩
  · intro x
    rw [hef]
    exact ju x.property
  · intro x
    rw [hef]
    exact adH x x.property
end Geometry.SimplicialComplex
end
section
open Set Metric
namespace Geometry
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
theorem fF.rF0
    {f : E → F} {S T U : Set E} (hf : fF f S)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hSK : S ⊆ K.space)
    (hT : Qj T) (hfzero : ∀ x ∈ S, x ∉ T → f x = 0)
    (hU : IsOpen U) (hTU : T ⊆ U) :
    ∃ (g : E → F) (R : SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.space = K.space ∧ R.n9 g ∧
      EqOn g (S.indicator f) R.vertices ∧ EqOn g f S ∧
      (∀ x, x ∉ U → g x = 0) ∧ (∀ x, x ∉ K.space → g x = 0) := by
  classical
  obtain ⟨J, hJ, hJS, hfJ⟩ := hf
  obtain ⟨δ, hδ, hδU⟩ := hT.exists_cthickening_subset_open hU hTU
  let N := hK.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  obtain ⟨L, hL, hLK, hLN, hLd⟩ := K.gRL hK hN hδ
  let : Fintype J.faces := hJ.fintype
  choose H hH using fun t : J.faces =>
    t.val.cLO (J.indep t.property)
  let ccW := Finset.univ.biUnion H
  obtain ⟨R, hR, hRL, _, hRH⟩ :=
    L.bNi hL hLN ccW
  have hRK : R.space = K.space := hRL.aaN.trans hLK.aaN
  have hRd (s : Finset E) (hs : s ∈ R.faces) :
      diam (convexHull ℝ (s : Set E)) ≤ δ := by
    obtain ⟨t, ht, hst⟩ := hRL.bDU s hs
    exact (diam_mono hst (t.finite_toSet.isCompact_convexHull ℝ).isBounded).trans
      (hLd t ht)
  obtain ⟨g, hg, hgv⟩ := R.cMj (S.indicator f)
  let G : E → F := K.space.indicator g
  have hG (x : E) (hx : x ∈ R.space) : G x = g x :=
    indicator_of_mem (hRK ▸ hx) g
  have am4 (s : Finset E) (hs : s ∈ R.faces) : (s : Set E) ⊆ R.vertices := by
    rw [SimplicialComplex.vertices_eq]
    exact subset_biUnion_of_mem hs
  refine ⟨G, R, hR, hRK, hg.congr (fun x hx => (hG x hx).symm), ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact (hG v (R.vertices_subset_space hv)).trans (hgv hv)
  · intro x hx
    have hxR : x ∈ R.space := hRK.symm ▸ hSK hx
    rw [hG x hxR]
    obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.mp (hJS.symm ▸ hx)
    let i : J.faces := ⟨t, ht⟩
    have hHi : ∀ A ∈ H i, R.aTV A := fun A hA =>
      hRH A (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hA⟩)
    have hxH : ∀ A ∈ H i, A x ≤ 0 := by
      change x ∈ {y | ∀ A ∈ H i, A y ≤ 0}
      rw [← hH i]
      exact hxt
    obtain ⟨s, hs, hxs, hsH⟩ := R.eD8 (H i) hHi hxR hxH
    have hst : (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
      intro v hv
      rw [hH i]
      exact hsH v hv
    have hsS : (s : Set E) ⊆ S :=
      hst.trans (fun _ hy => hJS ▸ J.convexHull_subset_space ht hy)
    obtain ⟨a, ha⟩ := hg s hs
    obtain ⟨b, hb⟩ := hfJ t ht
    have hab : EqOn a.toAffineMap b.toAffineMap (s : Set E) := by
      intro v hv
      exact (ha (subset_convexHull ℝ _ hv)).symm.trans
        ((hgv (am4 s hs hv)).trans
          ((indicator_of_mem (hsS hv) f).trans (hb (hst hv))))
    have ajL : x ∈ convexHull ℝ (t : Set E) :=
      convexHull_min hst (convex_convexHull ℝ _) hxs
    exact (ha hxs).trans
      ((AffineMap.eqOn_affineSpan hab (convexHull_subset_affineSpan _ hxs)).trans
        (hb ajL).symm)
  · intro x hxU
    by_cases hxK : x ∈ K.space
    · have hxR : x ∈ R.space := hRK.symm ▸ hxK
      rw [hG x hxR]
      obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hxR
      have hzero : g '' (s : Set E) ⊆ {0} := by
        rintro _ ⟨v, hv, rfl⟩
        have hvT : v ∉ T := by
          intro hvT
          have hdist : dist x v ≤ δ :=
            (dist_le_diam_of_mem (s.finite_toSet.isCompact_convexHull ℝ).isBounded
              hxs (subset_convexHull ℝ _ hv)).trans (hRd s hs)
          exact hxU (hδU (mem_cthickening_of_dist_le x v δ T hvT hdist))
        change g v = 0
        rw [hgv (am4 s hs hv)]
        by_cases hvS : v ∈ S
        · rw [indicator_of_mem hvS, hfzero v hvS hvT]
        · exact indicator_of_notMem hvS f
      simpa only [convexHull_singleton, mem_singleton_iff] using
        hg.e3n hs hzero hxs
    · exact indicator_of_notMem hxK g
  · intro x hx
    exact indicator_of_notMem hx g
theorem fF.iZn
    {f : E → F} {S T U : Set E} (hf : fF f S)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hSK : S ⊆ K.space)
    (hT : Qj T) (hfzero : ∀ x ∈ S, x ∉ T → f x = 0)
    (hU : IsOpen U) (hTU : T ⊆ U) :
    ∃ g : E → F, fF g K.space ∧ EqOn g f S ∧
      (∀ x, x ∉ U → g x = 0) ∧ (∀ x, x ∉ K.space → g x = 0) := by
  obtain ⟨g, R, hR, hRK, hg, _, heq, aO7, cla⟩ :=
    hf.rF0 K hK hSK hT hfzero hU hTU
  exact ⟨g, ⟨R, hR, hRK, hg⟩, heq, aO7, cla⟩
theorem fF.ds8
    {f : E → F} {S U : Set E} (hf : fF f S)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hSK : S ⊆ K.space)
    (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ g : E → F, fF g K.space ∧ EqOn g f S ∧
      (∀ x, x ∉ U → g x = 0) ∧ (∀ x, x ∉ K.space → g x = 0) :=
  hf.iZn K hK hSK hf.isCompact
    (fun _ hx hn => False.elim (hn hx)) hU hSU
end Geometry
end
section
open Set
namespace Polygon
theorem iPa {m n : ℕ}
    (P : Polygon (ℝ × ℝ) (m + 3)) (Q : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.vH) (amM : Function.Injective P)
    (hQ : Q.vH) (aOO : Function.Injective Q)
    (hdisj : Disjoint (P.boundary ℝ) (Q.boundary ℝ)) :
    Q.boundary ℝ ⊆ P.inside ∨ Q.boundary ℝ ⊆ P.outside := by
  apply (Q.cvZ hQ aOO).isPreconnected.subset_or_subset
    (P.aP6 hP amM) (P.c4H hP amM) P.bjK
  rw [← P.cwy]
  intro x hx hxb
  exact Set.disjoint_left.mp hdisj hxb hx
theorem ef8 {m n : ℕ}
    (P : Polygon (ℝ × ℝ) (m + 3)) (Q : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.vH) (amM : Function.Injective P)
    (hQ : Q.vH) (aOO : Function.Injective Q)
    (fq : Q.boundary ℝ ⊆ P.inside) : closure Q.inside ⊆ P.inside := by
  rw [closure_eq_self_union_frontier, Q.aDc hQ aOO]
  exact union_subset
    (P.iN2 Q hP amM hQ aOO
      (fq.trans subset_closure)) fq
end Polygon
end
section
open Set Filter AffineMap
open scoped Topology
namespace Polygon
variable {E : Type*} [Qa E] [Qb ℝ E] {n : ℕ}
theorem acUj
    (P : Polygon E (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) (t : Fin (n + 3) → ℝ)
    (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1) (i : Fin (n + 3)) :
    ∀ᶠ x in 𝓝 (P.atc t i),
      (x ∈ P.boundary ℝ ↔ x ∈ P.edgeSet ℝ i) ∧
      (x ∈ P.aT2 t i ↔
        x ∈ lineMap (P i) (P (finRotate (n + 3) i)) '' Icc (t i) 1) ∧
      (x ∈ P.aT2 t ((finRotate (n + 3)).symm i) ↔
        x ∈ lineMap (P i) (P (finRotate (n + 3) i)) '' Icc 0 (t i)) := by
  have hqi : P.atc t i ∈ P.edgeSet ℝ i :=
    P.rjb t ⟨(ht i).1.le, (ht i).2.le⟩
  have hqv := P.kuV hP hinj t (ht i)
  have hnext : finRotate (n + 3) i ≠ i := fun h =>
    P.c6i hinj i (congrArg P h.symm)
  have aeH : (finRotate (n + 3)).symm i ≠ i := by
    intro h
    apply hnext
    simpa only [Equiv.apply_symm_apply] using
      (congrArg (finRotate (n + 3)) h).symm
  have cMD : P.atc t i ∉ P.edgeSet ℝ (finRotate (n + 3) i) := fun h =>
    hnext (P.dKD hP hinj hqv h hqi)
  have acUk : P.atc t i ∉ P.edgeSet ℝ ((finRotate (n + 3)).symm i) := fun h =>
    aeH (P.dKD hP hinj hqv h hqi)
  filter_upwards [P.kvg hP hinj hqv hqi,
    (P.kvh (finRotate (n + 3) i)).isOpen_compl.mem_nhds cMD,
    (P.kvh ((finRotate (n + 3)).symm i)).isOpen_compl.mem_nhds acUk]
    with x fq aPb eSx
  refine ⟨fq, ?_, ?_⟩
  · constructor
    · rintro (hx | ⟨u, hu, hux⟩)
      · exact hx
      · exact False.elim (aPb ⟨u, ⟨hu.1, hu.2.trans (ht _).2.le⟩, hux⟩)
    · exact Or.inl
  · simp only [aT2, Equiv.apply_symm_apply, mem_union]
    constructor
    · rintro (⟨u, hu, hux⟩ | hx)
      · apply False.elim
        apply eSx
        refine ⟨u, ⟨(ht _).1.le.trans hu.1, hu.2⟩, ?_⟩
        simpa only [Equiv.apply_symm_apply] using hux
      · exact hx
    · exact Or.inr
end Polygon
end
section
open Set
namespace Polygon
theorem rKj {E : Type*} {m n : ℕ}
    (u : Fin (m + 1) → E) (v : Fin (n + 1) → E) :
    range (Fin.snoc u (v 0) : Fin ((m + 1) + 1) → E) ⊆ range (Fin.append u v) ∧
      range (Fin.snoc v (u 0) : Fin ((n + 1) + 1) → E) ⊆ range (Fin.append u v) := by
  have hu : range u ⊆ range (Fin.append u v) := by
    rintro x ⟨i, rfl⟩
    exact ⟨i.castAdd (n + 1), Fin.append_left u v i⟩
  have hv : range v ⊆ range (Fin.append u v) := by
    rintro x ⟨i, rfl⟩
    exact ⟨Fin.natAdd (m + 1) i, Fin.append_right u v i⟩
  rw [Fin.range_snoc, Fin.range_snoc]
  exact ⟨insert_subset (hv (mem_range_self 0)) hu,
    insert_subset (hu (mem_range_self 0)) hv⟩
theorem acPx {E : Type*} [Qa E] [Qb ℝ E]
    {N : ℕ} (P : Polygon E (N + 4)) (hP : P.vH)
    (hinj : Function.Injective P) (a b : Fin (N + 4))
    (hab : a ≠ b) (hba : b ≠ finRotate (N + 4) a)
    (hab' : a ≠ finRotate (N + 4) b) :
    ∃ (m n : ℕ) (u : Fin (m + 2) → E) (v : Fin (n + 2) → E),
      m + 3 < N + 4 ∧ n + 3 < N + 4 ∧
      Function.Injective (Fin.append u v) ∧ (mk (Fin.append u v)).vH ∧
      (mk (Fin.append u v)).boundary ℝ = P.boundary ℝ ∧
      (mk (Fin.append u v)).inside = P.inside ∧
      range (Fin.append u v) = range P ∧ u 0 = P a ∧ v 0 = P b := by
  obtain ⟨m, n, e, hm, hn, he, ha, hb⟩ := Fin.rHo a b hab hba hab'
  let u : Fin (m + 2) → E := fun i => P (e (i.castAdd (n + 2)))
  let v : Fin (n + 2) → E := fun i => P (e (Fin.natAdd (m + 2) i))
  have hfun : Fin.append u v = P ∘ e := by
    funext i
    induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right] <;> rfl
  have am5 : mk (Fin.append u v) = P.reindex e := congrArg mk hfun
  refine ⟨m, n, u, v, hm, hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfun]
    exact hinj.comp e.injective
  · rw [am5]
    exact P.nk6 hP e he
  · rw [am5]
    exact P.nk7 e he
  · rw [am5]
    exact P.nk8 e he
  · rw [hfun]
    exact e.surjective.range_comp P
  · exact congrArg P ha
  · exact congrArg P hb
end Polygon
end
section
open Set
namespace Polygon
theorem q7Q {E F : Type*}
    [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F] {n : ℕ}
    (P : Polygon E (n + 3)) (Q : Polygon F (n + 3))
    (hP : P.vH) (hQ : Q.vH)
    (amM : Function.Injective P) (aOO : Function.Injective Q) :
    ∃ e : P.boundary ℝ ≃ₜ Q.boundary ℝ, e.f8 ∧
      ∀ (i : Fin (n + 3)) (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1)
        (hx : AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) t ∈ P.boundary ℝ),
        (e ⟨AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) t, hx⟩ : F) =
          AffineMap.lineMap (Q i) (Q (finRotate (n + 3) i)) t := by
  obtain ⟨f, _, H, hf, _, hfv, _, hH, _⟩ :=
    P.rKN Q hP hQ amM aOO
  let e := ((Homeomorph.setCongr (P.a69 hP).symm).trans H).trans
    (Homeomorph.setCongr (Q.a69 hQ))
  have he (x : P.boundary ℝ) : (e x : F) = f x := hH _
  refine ⟨e, ⟨f, ⟨P.aSn hP, P.bew hP,
    P.a69 hP, hf⟩, he⟩, ?_⟩
  intro i t ht hx
  obtain ⟨a, ha⟩ := hf _ (P.nlb hP i)
  have hp : a (P i) = Q i :=
    (ha (subset_convexHull ℝ _ (by simp [aq4]))).symm.trans (hfv i)
  have hq : a (P (finRotate (n + 3) i)) = Q (finRotate (n + 3) i) :=
    (ha (subset_convexHull ℝ _ (by simp [aq4]))).symm.trans (hfv _)
  rw [he, ha, a.apply_lineMap, hp, hq]
  rw [← P.brM]
  exact ⟨t, ht, rfl⟩
end Polygon
end
section
open Set
namespace Polygon
variable {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
  (hP : P.vH) (hinj : Function.Injective P) (hnv : P.cjG)
include hP hinj hnv
theorem kvw {q : ℝ × ℝ} (hq : q ∈ (P.boundary ℝ)ᶜ) :
    q ∈ P.inside ↔ P.aV3 q ≠ 0 := by
  have hz := P.acUp hP hinj hnv hq
  simpa only [inside, mem_ofPred_eq, hq, true_and, not_not] using (not_congr hz).symm
theorem nlq {q : ℝ × ℝ} (hq : q ∈ P.inside) :
    P.aV3 q = 1 ∨ P.aV3 q = -1 := by
  have hne := (P.kvw hP hinj hnv hq.1).mp hq
  have ae5 := P.acUq hP hinj hnv hq.1
  omega
end Polygon
end
section
open Set
namespace Polygon
theorem acVj {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (P : Polygon E n) (L : E →ᵃ[ℝ] ℝ) {c : ℝ}
    (hL : ∀ i, L (P i) ≤ c) : ∀ q ∈ P.boundary ℝ, L q ≤ c := by
  intro q hq
  obtain ⟨i, hi⟩ := mem_iUnion.mp hq
  have himg := mem_image_of_mem L hi
  rw [edgeSet, affineSegment_eq_segment, image_segment, segment_eq_uIcc] at himg
  exact himg.2.trans (max_le (hL i) (hL (finRotate n i)))
theorem acUJ {n : ℕ} (P : Polygon (ℝ × ℝ) n)
    (L : (ℝ × ℝ) →ₗ[ℝ] ℝ) (hL : ∀ i, L (P i) ≤ 0)
    (hdir : 0 < L (-1, -1)) (t : ℝ) (ht : 0 < t) : (-t, -t) ∈ P.outside := by
  let S : Set (ℝ × ℝ) := (fun s : ℝ => (-s, -s)) '' Ioi 0
  have hconn : IsPreconnected S :=
    isPreconnected_Ioi.image _ (continuous_neg.prodMk continuous_neg).continuousOn
  have hsub : S ⊆ (P.boundary ℝ)ᶜ := by
    rintro _ ⟨s, hs, rfl⟩ fq
    have hb := P.acVj L.toAffineMap hL _ fq
    have hvec : ((-s, -s) : ℝ × ℝ) = s • ((-1 : ℝ), (-1 : ℝ)) := by
      ext <;> simp [smul_eq_mul]
    change L (-s, -s) ≤ 0 at hb
    rw [hvec, map_smul, smul_eq_mul] at hb
    exact (not_le_of_gt (mul_pos hs hdir)) hb
  have aFo : ¬ Bornology.IsBounded S := by
    intro hbounded
    obtain ⟨R, hR⟩ := hbounded.exists_norm_le
    let s := max R 0 + 1
    have hs : 0 < s := by dsimp [s]; linarith [le_max_right R 0]
    have hbound := hR (-s, -s) ⟨s, hs, rfl⟩
    have hnorm : ‖((-s, -s) : ℝ × ℝ)‖ = s := by
      simp [Prod.norm_def, Real.norm_eq_abs, abs_of_pos hs]
    rw [hnorm] at hbound
    dsimp [s] at hbound
    linarith [le_max_left R 0]
  exact P.rKx hconn hsub aFo ⟨t, ht, rfl⟩
end Polygon
end
section
open Set
namespace Polygon
theorem bRu {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : Polygon E 3) (hP : P.vH) (hinj : Function.Injective P) :
    Qp ℝ P := by
  obtain ⟨_, i, _, _, hind⟩ := P.rKC hP hinj
  have hfun : P.vertices = ![P 0, P 1, P 2] := List.ofFn_inj.mp rfl
  rw [hfun]
  fin_cases i
  · simpa [show (-1 : Fin 3) = 2 by decide] using hind.comm_left.comm_right
  · simpa using hind
  · simpa using hind.comm_right.comm_left
theorem dgk (P : Polygon (ℝ × ℝ) 3)
    (hind : Qp ℝ P) : frontier (convexHull ℝ (range P)) = P.boundary ℝ := by
  let b : AffineBasis (Fin 3) ℝ (ℝ × ℝ) := ⟨P, hind,
    hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Module.finrank_prod])⟩
  have hi : intrinsicInterior ℝ (convexHull ℝ (range P)) =
      interior (convexHull ℝ (range P)) :=
    Subset.antisymm (fun _ hx => b.eBW hx)
      interior_subset_intrinsicInterior
  have hf : intrinsicFrontier ℝ (convexHull ℝ (range P)) =
      frontier (convexHull ℝ (range P)) := by
    rw [← closure_sdiff_intrinsicInterior, hi, frontier]
  rw [← hf, bnj.rLn P hind]
  have himage (i : Fin 3) : P '' {j | j ≠ i} = (P.aq4 (finRotate 3 i) : Set (ℝ × ℝ)) := by
    fin_cases i <;> ext x <;> simp [aq4, Fin.exists_fin_succ, eq_comm]
    tauto
  simp only [himage, ← P.brM]
  exact (finRotate 3).surjective.iUnion_comp _
theorem rJi (P : Polygon (ℝ × ℝ) 3)
    (hP : P.vH) (hinj : Function.Injective P) :
    closure P.inside = convexHull ℝ (range P) := by
  have hind := P.bRu hP hinj
  let b : AffineBasis (Fin 3) ℝ (ℝ × ℝ) := ⟨P, hind,
    hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Module.finrank_prod])⟩
  apply P.rKK hP hinj
    ((finite_range P).isCompact_convexHull ℝ) (convex_convexHull ℝ _)
  · exact ⟨_, b.centroid_mem_interior_convexHull⟩
  · exact P.dgk hind
end Polygon
end
section
open Set Geometry
namespace Polygon
structure e5U {n : ℕ} (P : Polygon (ℝ × ℝ) n)
    (K : SimplicialComplex ℝ (ℝ × ℝ)) : Prop where
  e0D : K.faces.Finite
  aaN : K.space = closure P.inside
  c4S : K.vertices ⊆ range P
  edge_mem : ∀ i, P.aq4 i ∈ K.faces
  pure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3
theorem e5U.acVu {m n : ℕ} {P : Polygon (ℝ × ℝ) n}
    {K : SimplicialComplex ℝ (ℝ × ℝ)} (e : Fin m ≃ Fin n)
    (he : ∀ i, e (finRotate m i) = finRotate n (e i))
    (h : (P.reindex e).e5U K) : P.e5U K := by
  refine ⟨h.e0D, ?_, ?_, ?_, h.pure⟩
  · rw [h.aaN, P.nk8 e he]
  · intro x hx
    obtain ⟨i, rfl⟩ := h.c4S hx
    exact mem_range_self (e i)
  · intro i
    have hi := h.edge_mem (e.symm i)
    rwa [P.rK1 e he, e.apply_symm_apply] at hi
end Polygon
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E] [Qe E]
theorem qPS (K : SimplicialComplex ℝ E)
    (q : E) (v : (K.link q).vertices) :
    ((K.link q).lJ.pZ.neighborSet v).ncard =
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ ({q, (v : E)} : Finset E) ⊆ t}.ncard := by
  have hqv : q ≠ (v : E) := fun h => v.property.2.1 (Finset.mem_singleton.mpr h)
  have hdisj : Disjoint ({q} : Finset E) {v.val} := by
    simpa only [Finset.disjoint_singleton_left, Finset.mem_singleton] using hqv
  rw [(K.link q).cpl v]
  have ace : (K.link q).aaQ {v.val} = K.aaQ {q, v.val} := by
    calc
      _ = (K.aaQ {q}).aaQ {v.val} :=
        congrArg (fun J : SimplicialComplex ℝ E => J.aaQ {v.val})
          (K.aYo q).symm
      _ = K.aaQ {q, v.val} := by
        simpa only [Finset.singleton_union] using K.khs _ _ hdisj
  rw [ace, K.a7d, Finset.card_pair hqv]
theorem iRq (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (q : E) (hconn : (K.link q).lJ.pZ.Connected) :
    ∃ (n : ℕ) (P : Polygon E (n + 3)), Function.Injective P ∧
      P.vH ∧ P.boundary ℝ = (K.link q).space := by
  have krR : ∀ s ∈ (K.link q).faces,
      ∃ t ∈ (K.link q).faces, t.card = 2 ∧ s ⊆ t := by
    intro s hs
    obtain ⟨t, ht, htc, hst⟩ := hpure (insert q s) hs.2.2
    have hqt : q ∈ t := hst (Finset.mem_insert_self q s)
    have hcard : (t.erase q).card = 2 := by
      rw [Finset.card_erase_of_mem hqt, htc]
    have hne : (t.erase q).Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨t.erase q, ⟨K.down_closed ht (Finset.erase_subset _ _) hne,
      Finset.notMem_erase _ _, ?_⟩, hcard, ?_⟩
    · simpa only [Finset.insert_erase hqt] using ht
    · intro v hv
      exact Finset.mem_erase.mpr
        ⟨fun hvq => hs.2.1 (hvq ▸ hv), hst (Finset.mem_insert_of_mem hv)⟩
  apply (K.link q).iNZ (bGT hK q) krR hconn
  intro v
  rw [K.qPS]
  have hqv : q ≠ (v : E) := fun h => v.property.2.1 (Finset.mem_singleton.mpr h)
  exact k9 {q, v.val} v.property.2.2 (Finset.card_pair hqv)
end Geometry.SimplicialComplex
end
section
open Set
namespace Polygon
theorem acV4 {m n : ℕ}
    (P : Polygon (ℝ × ℝ) (m + 3)) (Q : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.vH) (amM : Function.Injective P)
    (hQ : Q.vH) (aOO : Function.Injective Q) (q : ℝ × ℝ)
    (hinter : P.boundary ℝ ∩ Q.boundary ℝ ⊆ {q}) :
    Q.boundary ℝ \ {q} ⊆ P.inside ∨ Q.boundary ℝ \ {q} ⊆ P.outside := by
  apply (Q.rJj hQ aOO q).isPreconnected.subset_or_subset
    (P.aP6 hP amM) (P.c4H hP amM) P.bjK
  rw [← P.cwy]
  rintro x ⟨hxQ, hxq⟩ hxP
  exact hxq (hinter ⟨hxP, hxQ⟩)
theorem acQj {m n : ℕ}
    (P : Polygon (ℝ × ℝ) (m + 3)) (Q : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.vH) (amM : Function.Injective P)
    (hQ : Q.vH) (aOO : Function.Injective Q) (q : ℝ × ℝ)
    (hinter : P.boundary ℝ ∩ Q.boundary ℝ ⊆ {q}) :
    Q.inside ⊆ P.inside ∨ Disjoint P.inside (Q.boundary ℝ) := by
  rcases P.acV4 Q hP amM hQ aOO q hinter with hi | ho
  · have fq : Q.boundary ℝ ⊆ closure P.inside := by
      rw [← Q.rKG hQ aOO q]
      exact closure_mono hi
    exact Or.inl (P.iN2 Q hP amM hQ aOO fq)
  · have fq : Q.boundary ℝ ⊆ closure P.outside := by
      rw [← Q.rKG hQ aOO q]
      exact closure_mono ho
    exact Or.inr ((P.bjK.closure_right
      (P.aP6 hP amM)).mono_right fq)
end Polygon
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem acWR
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hLK : L ≤ K) :
    ∃ (N : SimplicialComplex ℝ E) (r : E → E) (U : Set E),
      N.faces.Finite ∧ N.space ⊆ K.space ∧ IsOpen U ∧ L.space ⊆ U ∧
      U ∩ K.space ⊆ N.space ∧ N.n9 r ∧
      MapsTo r N.space L.space ∧ EqOn r id L.space := by
  classical
  let : Fintype K.faces := hK.fintype
  let : Fintype L.faces := hL.fintype
  let K' := K.aaB
  let L' := L.aaB
  let : Fintype K'.faces := K.buk.fintype
  let : Fintype L'.faces := L.buk.fintype
  have kdI : L' ≤ K' := L.c44 hLK
  have kL : ∀ s ∈ K'.faces, (∀ v ∈ s, v ∈ L'.vertices) → s ∈ L'.faces :=
    fun _ hs hv => K.kjX hLK hs hv
  obtain ⟨r, hr, hmap, hfix⟩ := K'.acWS kdI kL
  obtain ⟨U, hU, hLU, hUN⟩ := K'.f5U kdI
  let N := K'.ai9 L'
  have rLC : K'.space = K.space := K.azA.aaN
  have nlK : L'.space = L.space := L.azA.aaN
  refine ⟨N, r, U, K'.kiK L', ?_, hU, ?_, ?_, hr, ?_, ?_⟩
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    have hx' : x ∈ K'.aaB.space :=
      K'.aaB.convexHull_subset_space
        (K'.bJ4 L' hs) hxs
    rwa [K'.azA.aaN, rLC] at hx'
  · rwa [nlK] at hLU
  · rwa [rLC] at hUN
  · rwa [nlK] at hmap
  · rwa [nlK] at hfix
theorem eCd
    (K J : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hJ : J.faces.Finite)
    (hJK : J.space ⊆ K.space) :
    ∃ R L : SimplicialComplex ℝ E, R.faces.Finite ∧ R.aqi K ∧
      L ≤ R ∧ L.space = J.space := by
  classical
  let : Fintype J.faces := hJ.fintype
  choose H hH using fun t : J.faces =>
    t.val.cLO (J.indep t.property)
  let ccW := Finset.univ.biUnion H
  let n := hK.toFinset.sup Finset.card
  have hn (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ n + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ n)
  obtain ⟨R, hR, hRK, _, hRH⟩ :=
    K.bNi hK hn ccW
  let L : SimplicialComplex ℝ E :=
    { faces := {s | s ∈ R.faces ∧ convexHull ℝ (s : Set E) ⊆ J.space}
      indep := fun hs => R.indep hs.1
      isRelLowerSet_faces := by
        intro s hs
        refine ⟨R.nonempty_of_mem_faces hs.1, ?_⟩
        intro t hts ht
        exact ⟨R.down_closed hs.1 hts ht, (convexHull_mono hts).trans hs.2⟩
      inter_subset_convexHull := fun hs ht => R.inter_subset_convexHull hs.1 ht.1 }
  refine ⟨R, L, hR, hRK, fun _ hs => hs.1, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact hs.2 hxs
  · intro hx
    have hxR : x ∈ R.space := hRK.aaN.symm ▸ hJK hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    let i : J.faces := ⟨t, ht⟩
    have hHi : ∀ A ∈ H i, R.aTV A := fun A hA =>
      hRH A (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hA⟩)
    have hxH : ∀ A ∈ H i, A x ≤ 0 := by
      change x ∈ {y | ∀ A ∈ H i, A y ≤ 0}
      rw [← hH i]
      exact hxt
    obtain ⟨s, hs, hxs, hsH⟩ := R.eD8 (H i) hHi hxR hxH
    have hst : (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
      intro v hv
      rw [hH i]
      exact hsH v hv
    have hsJ : convexHull ℝ (s : Set E) ⊆ J.space :=
      (convexHull_min hst (convex_convexHull ℝ _)).trans (J.convexHull_subset_space ht)
    exact mem_space_iff.mpr ⟨s, ⟨hs, hsJ⟩, hxs⟩
theorem niJ
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) {W : Set E}
    (hW : IsOpen W) (hJW : J.space ⊆ W) :
    ∃ (N : SimplicialComplex ℝ E) (r : E → E),
      N.faces.Finite ∧ J.space ⊆ interior N.space ∧ N.space ⊆ W ∧
      N.n9 r ∧ MapsTo r N.space J.space ∧ EqOn r id J.space := by
  obtain ⟨K, hK, hJK, hKW⟩ := a3s
    (J.adC hJ) hW hJW
  obtain ⟨R, L, hR, hRK, hLR, hLJ⟩ :=
    K.eCd J hK hJ (hJK.trans interior_subset)
  have hL : L.faces.Finite := hR.subset hLR
  obtain ⟨N, r, U, hN, hNR, hU, hLU, hUN, hr, hmap, hfix⟩ :=
    R.acWR L hR hL hLR
  refine ⟨N, r, hN, ?_, hNR.trans (hRK.aaN.subset.trans hKW), hr, ?_, ?_⟩
  · have lU : U ∩ interior R.space ⊆ N.space :=
      fun _ hx => hUN ⟨hx.1, interior_subset hx.2⟩
    intro x hx
    apply interior_maximal lU (hU.inter isOpen_interior)
    refine ⟨hLU (hLJ.symm ▸ hx), ?_⟩
    rw [hRK.aaN]
    exact hJK hx
  · rwa [hLJ] at hmap
  · rwa [hLJ] at hfix
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem acWL (K R : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (hR : R.faces.Finite) (A : E →ᵃ[ℝ] ℝ)
    {d : Set E} (q : E)
    (kH : d ∩ closure (K.space ∩ {x | A x < 0}) ⊆ {q})
    (hres : d ∩ R.space ⊆ {q})
    (hcover : (K.space ∩ {x | A x = 0}) \ d ⊆ R.space) :
    ∃ Q : SimplicialComplex ℝ E, Q.faces.Finite ∧
      Q.space = closure (K.space ∩ {x | A x < 0}) ∪ R.space ∧
      d ∩ Q.space ⊆ {q} ∧ K.space ∩ {x | A x < 0} ⊆ Q.space ∧
      (K.space ∩ {x | A x = 0}) \ d ⊆ Q.space := by
  obtain ⟨N, hN, e03⟩ := K.acWM hK A
  obtain ⟨Q, hQ, b0x⟩ := N.a8k R hN hR
  rw [e03] at b0x
  refine ⟨Q, hQ, b0x, ?_, ?_, ?_⟩
  · rintro x ⟨hxd, hxQ⟩
    rw [b0x] at hxQ
    rcases hxQ with hxN | hxR
    · exact kH ⟨hxd, hxN⟩
    · exact hres ⟨hxd, hxR⟩
  · intro x hx
    rw [b0x]
    exact Or.inl (subset_closure hx)
  · intro x hx
    rw [b0x]
    exact Or.inr (hcover hx)
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem k7.pi
    {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, Qa (F i)] [∀ i, Qb ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] {f : ∀ i, E → F i} {U : Set E}
    (hU : IsOpen U) (hf : ∀ i, k7 (f i) U) :
    k7 (fun x i => f i x) U := by
  classical
  intro x hx
  choose K hK hxK hKU hfK using fun i => hf i x hx
  let V : Set E := U ∩ ⋂ i, interior (K i).space
  have hV : IsOpen V := hU.inter (isOpen_iInter_of_finite fun _ => isOpen_interior)
  have hxV : x ∈ V := ⟨hx, mem_iInter.mpr hxK⟩
  obtain ⟨L, hL, hxL, hLV⟩ :=
    SimplicialComplex.a3s
      isCompact_singleton hV (singleton_subset_iff.mpr hxV)
  have hfi (i : ι) : fF (f i) L.space :=
    (hfK i).afb (hK i) |>.restrict L hL
      (fun _ hy => interior_subset (mem_iInter.mp (hLV hy).2 i))
  obtain ⟨R, hR, hRL, hfR⟩ := fF.f6J L hL hfi
  refine ⟨R, hR, ?_, ?_, hfR⟩
  · rw [hRL]
    exact hxL (mem_singleton x)
  · rw [hRL]
    exact fun _ hy => (hLV hy).1
end Geometry
end
section
open Set Metric
namespace Set
variable {E : Type*} [Qa E] [Qb ℝ E]
private theorem rOj {U : Set E} (hU : IsOpen U)
    {x : E} (hx : x ∈ U) (v : E) : ∃ t : ℝ, 0 < t ∧ t • v + x ∈ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  let t := ε / (‖v‖ + 1)
  have hden : 0 < ‖v‖ + 1 := by positivity
  have ht : 0 < t := div_pos hε hden
  have hmul : t * (‖v‖ + 1) = ε := div_mul_cancel₀ ε (ne_of_gt hden)
  refine ⟨t, ht, hball ?_⟩
  change dist (t • v + x) x < ε
  rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  nlinarith
theorem IsOpen.dHS [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) (hbounded : Bornology.IsBounded U)
    (A : E →ᵃ[ℝ] ℝ) (v : E) (hv : 0 < A.linear v) {a : ℝ}
    (cW : ∀ x ∈ frontier U, A x ≤ a) : ∀ x ∈ closure U, A x ≤ a := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hbounded.isCompact_closure.exists_isMaxOn ⟨x, hx⟩
    A.continuous_of_finiteDimensional.continuousOn
  have auv : y ∈ frontier U := by
    refine ⟨hy, ?_⟩
    intro aB5
    obtain ⟨t, ht, htU⟩ := rOj hU
      (interior_subset aB5) v
    have hle := hmax (subset_closure htU)
    have ju : A (t • v + y) = t * A.linear v + A y := by
      simpa only [vadd_eq_add, map_smul, smul_eq_mul] using A.map_vadd y (t • v)
    change A (t • v + y) ≤ A y at hle
    rw [ju] at hle
    linarith [mul_pos ht hv]
  exact (hmax hx).trans (cW y auv)
theorem IsOpen.ac4H [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) (hbounded : Bornology.IsBounded U)
    (A : E →ᵃ[ℝ] ℝ) (v : E) (hv : 0 < A.linear v) {a : ℝ}
    (cW : frontier U ⊆ {x | A x = a}) : U = ∅ := by
  have j4 := hU.dHS hbounded A v hv
    (fun x hx => le_of_eq (cW hx))
  have hneg : 0 < (-A).linear (-v) := by simpa using hv
  have jG := hU.dHS hbounded (-A) (-v) hneg
    (a := -a) (fun x hx => by
      change -A x ≤ -a
      rw [cW hx])
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have a7N : A x = a := by
    have h₁ := j4 x (subset_closure hx)
    have h₂ := jG x (subset_closure hx)
    change -A x ≤ -a at h₂
    linarith
  obtain ⟨t, ht, htU⟩ := rOj hU hx v
  have hle := j4 (t • v + x) (subset_closure htU)
  have ju : A (t • v + x) = t * A.linear v + A x := by
    simpa only [vadd_eq_add, map_smul, smul_eq_mul] using A.map_vadd x (t • v)
  rw [ju, a7N] at hle
  linarith [mul_pos ht hv]
end Set
end
section
open Set
namespace IsClosed
variable {X : Type*} [Qc X]
theorem kdL {D U L R : Set X} (hD : IsClosed D)
    (hreg : closure (interior D) = D) {p : X} (hp : p ∈ frontier D)
    (hU : IsOpen U) (hpU : p ∈ U)
    (hL : IsPreconnected L) (hR : IsPreconnected R)
    (hcover : U \ frontier D = L ∪ R) :
    (L ⊆ interior D ∧ R ⊆ Dᶜ) ∨ (R ⊆ interior D ∧ L ⊆ Dᶜ) := by
  have hLR : L ∪ R ⊆ (frontier D)ᶜ := by
    rw [← hcover]
    exact fun _ hx => hx.2
  have rOe {T : Set X} (hT : IsPreconnected T)
      (gYx : T ⊆ (frontier D)ᶜ) (nZ : (T ∩ interior D).Nonempty) :
      T ⊆ interior D := by
    apply hT.aTT isOpen_interior ?_ nZ
    exact Set.disjoint_left.mpr
      (fun _ hx hy => gYx hy (frontier_interior_subset hx))
  have rOf {T : Set X} (hT : IsPreconnected T)
      (gYx : T ⊆ (frontier D)ᶜ) (nZ : (T ∩ Dᶜ).Nonempty) : T ⊆ Dᶜ := by
    apply hT.aTT hD.isOpen_compl ?_ nZ
    rw [frontier_compl]
    exact Set.disjoint_left.mpr (fun _ hx hy => gYx hy hx)
  have hpD : p ∈ D := hD.closure_eq ▸ hp.1
  have hpI : p ∈ closure (interior D) := hreg.symm ▸ hpD
  have hpO : p ∈ closure Dᶜ := by
    rw [closure_compl]
    exact hp.2
  obtain ⟨x, hxU, hxI⟩ := mem_closure_iff.mp hpI U hU hpU
  obtain ⟨y, hyU, hyO⟩ := mem_closure_iff.mp hpO U hU hpU
  have m02 : x ∈ L ∪ R := hcover.subset ⟨hxU, fun h => h.2 hxI⟩
  have g0f : y ∈ L ∪ R :=
    hcover.subset ⟨hyU, fun h => hyO (hD.closure_eq ▸ h.1)⟩
  rcases m02 with hxL | hxR
  · have hLI := rOe hL (subset_union_left.trans hLR) ⟨x, hxL, hxI⟩
    have hyR : y ∈ R := g0f.resolve_left
      (fun hyL => hyO (interior_subset (hLI hyL)))
    exact Or.inl ⟨hLI, rOf hR (subset_union_right.trans hLR) ⟨y, hyR, hyO⟩⟩
  · have hRI := rOe hR (subset_union_right.trans hLR) ⟨x, hxR, hxI⟩
    have hyL : y ∈ L := g0f.resolve_right
      (fun hyR => hyO (interior_subset (hRI hyR)))
    exact Or.inr ⟨hRI, rOf hL (subset_union_left.trans hLR) ⟨y, hyL, hyO⟩⟩
theorem rOg {D L R : Set X} (hD : IsClosed D)
    (hL : L ⊆ interior D) (hR : R ⊆ Dᶜ)
    (lW : closure R ∩ frontier D ⊆ closure L) :
    D ∩ (closure L ∪ closure R) = closure L := by
  have dXg : closure L ⊆ D := closure_minimal (hL.trans interior_subset) hD
  have cU6 : closure R ⊆ (interior D)ᶜ := by
    simpa only [closure_compl] using closure_mono hR
  apply Subset.antisymm
  · rintro x ⟨hxD, hxL | hxR⟩
    · exact hxL
    · exact lW ⟨hxR, subset_closure hxD, cU6 hxR⟩
  · intro x hx
    exact ⟨dXg hx, Or.inl hx⟩
end IsClosed
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem acKR
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {A : Set E} (hA : Qj A) (hAK : A ⊆ K.space)
    {O : Set K.space} (hO : IsOpen O)
    (hAO : ∀ x : K.space, (x : E) ∈ A → x ∈ O) :
    ∃ (R : SimplicialComplex ℝ E) (P : Set E),
      R.faces.Finite ∧ R.aqi K ∧ Qj P ∧ A ⊆ P ∧
      P ⊆ Subtype.val '' O ∧
      ∀ s ∈ R.faces, (convexHull ℝ (s : Set E) ∩ A).Nonempty →
        convexHull ℝ (s : Set E) ⊆ P := by
  classical
  let U : Bool → Set K.space := fun b => if b then O else Subtype.val ⁻¹' Aᶜ
  have hU (b : Bool) : IsOpen (U b) := by
    cases b
    · exact hA.isClosed.isOpen_compl.preimage continuous_subtype_val
    · exact hO
  have hcover (x : K.space) : ∃ b, x ∈ U b := by
    by_cases hx : (x : E) ∈ A
    · exact ⟨true, hAO x hx⟩
    · exact ⟨false, hx⟩
  obtain ⟨R, hR, hRK, ac6⟩ := K.fv8 hK U hU hcover
  have n8 (s : Finset E) (hs : s ∈ R.faces)
      (nZ : (convexHull ℝ (s : Set E) ∩ A).Nonempty) :
      convexHull ℝ (s : Set E) ⊆ Subtype.val '' O := by
    obtain ⟨x, hxs, hxA⟩ := nZ
    obtain ⟨p, hps⟩ := R.nonempty_of_mem_faces hs
    have hp : {p} ∈ R.faces :=
      R.down_closed hs (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
    have hpss : {p} ⊆ s := Finset.singleton_subset_iff.mpr hps
    have bb5 : s ∈ (R.ags {p}).faces :=
      ⟨hs, by simpa only [Finset.union_eq_right.mpr hpss] using hs⟩
    have ab8 : convexHull ℝ (s : Set E) ⊆ (R.ags {p}).space :=
      (R.ags {p}).convexHull_subset_space bb5
    obtain ⟨b, hb⟩ := ac6 p hp
    have nlE : b = true := by
      cases b
      · exact False.elim ((hb ⟨x, hAK hxA⟩ (ab8 hxs)) hxA)
      · rfl
    intro y hys
    have hyK : y ∈ K.space := hRK.aaN ▸ R.convexHull_subset_space hs hys
    refine ⟨⟨y, hyK⟩, ?_, rfl⟩
    simpa only [nlE, U, if_true] using hb ⟨y, hyK⟩ (ab8 hys)
  let F : Set (Finset E) :=
    {s | s ∈ R.faces ∧ (convexHull ℝ (s : Set E) ∩ A).Nonempty}
  have hF : F.Finite := hR.subset (fun _ hs => hs.1)
  let P : Set E := ⋃ s ∈ F, convexHull ℝ (s : Set E)
  refine ⟨R, P, hR, hRK, hF.isCompact_biUnion
    (fun s _ => s.finite_toSet.isCompact_convexHull ℝ), ?_, ?_, ?_⟩
  · intro x hx
    have hxR : x ∈ R.space := hRK.aaN.symm ▸ hAK hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hxR
    exact mem_iUnion₂.mpr ⟨s, ⟨hs, x, hxs, hx⟩, hxs⟩
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
    exact n8 s hs.1 hs.2 hxs
  · intro s hs nZ x hx
    exact mem_iUnion₂.mpr ⟨s, ⟨hs, nZ⟩, hx⟩
end Geometry.SimplicialComplex
end
section
open Set Topology
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [Qa F] [Qb ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem rL3 {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} {v : E → F}
    (hv : ∀ s ∈ K.faces, ∃ t ∈ L.faces, v '' (s : Set E) ⊆ (t : Set F)) :
    MapsTo v K.vertices L.vertices := by
  intro x hx
  obtain ⟨t, ht, hst⟩ := hv {x} hx
  exact L.down_closed ht
    (Finset.singleton_subset_iff.mpr (hst ⟨x, by simp, rfl⟩)) (Finset.singleton_nonempty _)
theorem acYi (K : SimplicialComplex ℝ E)
    (L : SimplicialComplex ℝ F) (v : E → F) (w : F → E)
    (hv : ∀ s ∈ K.faces, ∃ t ∈ L.faces, v '' (s : Set E) ⊆ (t : Set F))
    (hw : ∀ t ∈ L.faces, ∃ s ∈ K.faces, w '' (t : Set F) ⊆ (s : Set E))
    (hleft : LeftInvOn w v K.vertices) (hright : RightInvOn w v L.vertices) :
    ∃ (f : E → F) (g : F → E), K.n9 f ∧ L.n9 g ∧
      EqOn f v K.vertices ∧ EqOn g w L.vertices ∧
      MapsTo f K.space L.space ∧ MapsTo g L.space K.space ∧
      LeftInvOn g f K.space ∧ RightInvOn g f L.space := by
  obtain ⟨f, hf, hfv⟩ := K.cMj v
  obtain ⟨g, hg, hgw⟩ := L.cMj w
  have gfA : ∀ s ∈ K.faces, ∃ t ∈ L.faces, f '' (s : Set E) ⊆ (t : Set F) := by
    intro s hs
    obtain ⟨t, ht, hst⟩ := hv s hs
    have hvS : (s : Set E) ⊆ K.vertices := by
      rw [vertices_eq]
      exact subset_biUnion_of_mem hs
    exact ⟨t, ht, ((hfv.mono hvS).image_eq).subset.trans hst⟩
  have gfB : ∀ t ∈ L.faces, ∃ s ∈ K.faces, g '' (t : Set F) ⊆ (s : Set E) := by
    intro t ht
    obtain ⟨s, hs, hts⟩ := hw t ht
    have hwT : (t : Set F) ⊆ L.vertices := by
      rw [vertices_eq]
      exact subset_biUnion_of_mem ht
    exact ⟨s, hs, ((hgw.mono hwT).image_eq).subset.trans hts⟩
  refine ⟨f, g, hf, hg, hfv, hgw, hf.iXW gfA, hg.iXW gfB,
    ?_, ?_⟩
  · apply (hf.f98 hg gfA).c5b
      (K.wY (ContinuousAffineMap.id ℝ E))
    intro x hx
    change g (f x) = x
    rw [hgw (rL3 gfA hx), hfv hx]
    exact hleft hx
  · apply (hg.f98 hf gfB).c5b
      (L.wY (ContinuousAffineMap.id ℝ F))
    intro y hy
    change f (g y) = y
    rw [hfv (rL3 gfB hy), hgw hy]
    exact hright hy
theorem acM3 (K : SimplicialComplex ℝ E)
    (L : SimplicialComplex ℝ F) (hKopen : IsOpen K.space) (iA4 : IsOpen L.space)
    (hK : ∀ x ∈ K.space, ∃ U ∈ 𝓝 x,
      {s : K.faces | (convexHull ℝ (s.val : Set E) ∩ U).Nonempty}.Finite)
    (hL : ∀ y ∈ L.space, ∃ V ∈ 𝓝 y,
      {t : L.faces | (convexHull ℝ (t.val : Set F) ∩ V).Nonempty}.Finite)
    (v : E → F) (w : F → E)
    (hv : ∀ s ∈ K.faces, ∃ t ∈ L.faces, v '' (s : Set E) ⊆ (t : Set F))
    (hw : ∀ t ∈ L.faces, ∃ s ∈ K.faces, w '' (t : Set F) ⊆ (s : Set E))
    (hleft : LeftInvOn w v K.vertices) (hright : RightInvOn w v L.vertices) :
    ∃ (f : E → F) (g : F → E) (e : K.space ≃ₜ L.space),
      K.n9 f ∧ L.n9 g ∧
      EqOn f v K.vertices ∧ EqOn g w L.vertices ∧
      k7 f K.space ∧ k7 g L.space ∧
      (∀ x : K.space, (e x : F) = f x) ∧
      (∀ y : L.space, (e.symm y : E) = g y) := by
  obtain ⟨f, g, hf, hg, hfv, hgw, aEP, aQG, hgf, hfg⟩ :=
    K.acYi L v w hv hw hleft hright
  have asx : k7 f K.space := by
    rw [← hKopen.interior_eq]
    exact hf.nlJ fun x hx => hK x (interior_subset hx)
  have abw : k7 g L.space := by
    rw [← iA4.interior_eq]
    exact hg.nlJ fun y hy => hL y (interior_subset hy)
  let e : K.space ≃ₜ L.space :=
    { toEquiv :=
        { toFun := fun x => ⟨f x, aEP x.property⟩
          invFun := fun y => ⟨g y, aQG y.property⟩
          left_inv := fun x => Subtype.ext (hgf x.property)
          right_inv := fun y => Subtype.ext (hfg y.property) }
      continuous_toFun := asx.continuousOn.domRestrict.subtype_mk _
      continuous_invFun := abw.continuousOn.domRestrict.subtype_mk _ }
  exact ⟨f, g, e, hf, hg, hfv, hgw, asx, abw, fun _ => rfl, fun _ => rfl⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
  [AddCommGroup E] [Module 𝕜 E]
theorem acYc (K : SimplicialComplex 𝕜 E)
    (hbound : ∀ u ∈ K.faces, u.card ≤ 3)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {u : Finset E | u ∈ K.faces ∧ u.card = 3 ∧ e ⊆ u}.ncard = 2)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hst : s ⊂ t) :
    {u : Finset E | u ∈ K.faces ∧ u ≠ s ∧ u ≠ t ∧
      (u ⊆ s ∨ s ⊆ u) ∧ (u ⊆ t ∨ t ⊆ u)}.ncard = 2 := by
  classical
  have afBZ := (K.nonempty_of_mem_faces hs).card_pos
  have hstc := Finset.card_lt_card hst
  have afB1 := hbound t ht
  have hneq (u v : Finset E) (h : u ≠ v) (hc : u ⊆ v ∨ v ⊆ u) :
      u.card ≠ v.card := by
    intro heq
    rcases hc with huv | hvu
    · exact h (Finset.eq_of_subset_of_card_le huv heq.symm.le)
    · exact h (Finset.eq_of_subset_of_card_le hvu heq.le).symm
  have e3H : (s.card = 1 ∧ t.card = 2) ∨
      (s.card = 1 ∧ t.card = 3) ∨ (s.card = 2 ∧ t.card = 3) := by omega
  rcases e3H with ⟨hsc, htc⟩ | ⟨hsc, htc⟩ | ⟨hsc, htc⟩
  · have heq : {u : Finset E | u ∈ K.faces ∧ u ≠ s ∧ u ≠ t ∧
        (u ⊆ s ∨ s ⊆ u) ∧ (u ⊆ t ∨ t ⊆ u)} =
        {u : Finset E | u ∈ K.faces ∧ u.card = 3 ∧ t ⊆ u} := by
      ext u
      constructor
      · rintro ⟨hu, hus, hut, hsu, htu⟩
        have hpos := (K.nonempty_of_mem_faces hu).card_pos
        have hle := hbound u hu
        have hns := hneq u s hus hsu
        have hnt := hneq u t hut htu
        have huc : u.card = 3 := by omega
        refine ⟨hu, huc, ?_⟩
        rcases htu with h | h
        · have hh := Finset.card_le_card h
          omega
        · exact h
      · rintro ⟨hu, huc, htu⟩
        refine ⟨hu, ?_, ?_, Or.inr (hst.subset.trans htu), Or.inr htu⟩
        · intro h
          have hh := congrArg Finset.card h
          omega
        · intro h
          have hh := congrArg Finset.card h
          omega
    rw [heq]
    exact k9 t ht htc
  · have heq : {u : Finset E | u ∈ K.faces ∧ u ≠ s ∧ u ≠ t ∧
        (u ⊆ s ∨ s ⊆ u) ∧ (u ⊆ t ∨ t ⊆ u)} =
        ((t.powersetCard 2).filter (s ⊆ ·) : Set (Finset E)) := by
      ext u
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hu, hus, hut, hsu, htu⟩
        have hpos := (K.nonempty_of_mem_faces hu).card_pos
        have hle := hbound u hu
        have hns := hneq u s hus hsu
        have hnt := hneq u t hut htu
        have huc : u.card = 2 := by omega
        have hut' : u ⊆ t := by
          rcases htu with h | h
          · exact h
          · have hh := Finset.card_le_card h
            omega
        have fIf : s ⊆ u := by
          rcases hsu with h | h
          · have hh := Finset.card_le_card h
            omega
          · exact h
        exact ⟨⟨hut', huc⟩, fIf⟩
      · rintro ⟨⟨hut, huc⟩, hsu⟩
        refine ⟨K.down_closed ht hut (Finset.card_pos.mp (by omega)),
          ?_, ?_, Or.inr hsu, Or.inl hut⟩
        · intro h
          have hh := congrArg Finset.card h
          omega
        · intro h
          have hh := congrArg Finset.card h
          omega
    rw [heq, ncard_coe_finset,
      Finset.card_filter_powersetCard_subset s t 2 hst.subset (by omega), hsc, htc]
    decide
  · have heq : {u : Finset E | u ∈ K.faces ∧ u ≠ s ∧ u ≠ t ∧
        (u ⊆ s ∨ s ⊆ u) ∧ (u ⊆ t ∨ t ⊆ u)} =
        (s.powersetCard 1 : Set (Finset E)) := by
      ext u
      simp only [Finset.mem_coe, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hu, hus, hut, hsu, htu⟩
        have hpos := (K.nonempty_of_mem_faces hu).card_pos
        have hle := hbound u hu
        have hns := hneq u s hus hsu
        have hnt := hneq u t hut htu
        have huc : u.card = 1 := by omega
        refine ⟨?_, huc⟩
        rcases hsu with h | h
        · exact h
        · have hh := Finset.card_le_card h
          omega
      · rintro ⟨hus, huc⟩
        refine ⟨K.down_closed hs hus (Finset.card_pos.mp (by omega)),
          ?_, ?_, Or.inl hus, Or.inl (hus.trans hst.subset)⟩
        · intro h
          have hh := congrArg Finset.card h
          omega
        · intro h
          have hh := congrArg Finset.card h
          omega
    rw [heq, ncard_coe_finset, Finset.card_powersetCard, hsc]
    decide
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace OpenPartialHomeomorph
variable {M E G ι : Type*} [Qc M] [T2Space M]
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
  [Qa G] [Qb ℝ G] [FiniteDimensional ℝ G]
theorem mY1
    (e : ι → Qd M E) (F : M → G) (hF : Qi F)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    (akw : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    {A U : Set M} (hA : Qj A) (hU : IsOpen U) (hAU : A ⊆ U)
    (hinj : InjOn F U) :
    ∃ (C : Set M) (K : SimplicialComplex ℝ G) (H : C ≃ₜ K.space),
      Qj C ∧ A ⊆ interior C ∧ C ⊆ U ∧ K.faces.Finite ∧
      K.space = F '' C ∧ ∀ x : C, (H x : G) = F x := by
  classical
  have hchoose (x : A) : ∃ (i : ι) (L : SimplicialComplex ℝ E),
      (x : M) ∈ (e i).source ∧ L.faces.Finite ∧
      e i x ∈ interior L.space ∧ L.space ⊆ (e i).target ∧
      MapsTo (e i).symm L.space U ∧ L.n9 (F ∘ (e i).symm) := by
    obtain ⟨i, hxi⟩ := hcover x
    obtain ⟨J, hJ, hxJ, _, hFJ⟩ := akw i (e i x) ((e i).mapsTo hxi)
    let V : Set E := (e i).target ∩ (e i).symm ⁻¹' U
    have hV : IsOpen V :=
      (e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hU
    have hxV : e i x ∈ V := by
      refine ⟨(e i).mapsTo hxi, ?_⟩
      change (e i).symm (e i x) ∈ U
      rw [(e i).left_inv hxi]
      exact hAU x.property
    obtain ⟨L, hL, hxL, hLV, hFL⟩ :=
      hFJ.e3k hJ (isCompact_singleton (x := e i x)) hV
        (singleton_subset_iff.mpr ⟨hxJ, hxV⟩)
    exact ⟨i, L, hxi, hL, hxL (mem_singleton _),
      fun y hy => (hLV hy).2.1, fun y hy => (hLV hy).2.2, hFL⟩
  choose c L hc hL hxL hLt hLU hFL using hchoose
  have ejQ (x : A) : InjOn (F ∘ (e (c x)).symm) (L x).space := by
    intro y hy z hz hyz
    exact (e (c x)).symm.injOn (hLt x hy) (hLt x hz)
      (hinj (hLU x hy) (hLU x hz) hyz)
  let J : A → SimplicialComplex ℝ G := fun x => (hFL x).afc (ejQ x)
  have hJ (x : A) : (J x).faces.Finite :=
    (hFL x).apx (ejQ x) (hL x)
  have hJs (x : A) : (J x).space = (F ∘ (e (c x)).symm) '' (L x).space :=
    (hFL x).akX (ejQ x)
  let D : A → Set M := fun x => (e (c x)).symm '' (L x).space
  have hD (x : A) : Qj (D x) :=
    ((L x).adC (hL x)).image_of_continuousOn
      ((e (c x)).symm.continuousOn.mono (hLt x))
  have hDU (x : A) : D x ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact hLU x hy
  let B : A → Set M := fun x =>
    (e (c x)).source ∩ (e (c x)) ⁻¹' interior (L x).space
  have hB (x : A) : IsOpen (B x) :=
    (e (c x)).continuousOn.isOpen_inter_preimage (e (c x)).open_source isOpen_interior
  have hxB (x : A) : (x : M) ∈ B x := ⟨hc x, hxL x⟩
  have hBD (x : A) : B x ⊆ D x := by
    intro y hy
    exact ⟨e (c x) y, interior_subset hy.2, (e (c x)).left_inv hy.1⟩
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover B hB
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxB ⟨x, hx⟩⟩)
  let C : Set M := ⋃ x : s, D x
  have hC : Qj C := isCompact_iUnion (fun x : s => hD x)
  have hCU : C ⊆ U := by
    intro x hx
    obtain ⟨a, hxa⟩ := mem_iUnion.mp hx
    exact hDU a hxa
  have hAC : A ⊆ interior C := by
    intro x hx
    obtain ⟨a, has, hxa⟩ := mem_iUnion₂.mp (hs hx)
    have hBaC : B a ⊆ C := fun y hy => mem_iUnion.mpr ⟨⟨a, has⟩, hBD a hy⟩
    exact interior_maximal hBaC (hB a) hxa
  obtain ⟨K, hK, hKs, _⟩ := SimplicialComplex.bcW
    (fun x : s => J x) (fun x => hJ x)
  have hKC : K.space = F '' C := by
    rw [hKs]
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx⟩ := mem_iUnion.mp hz
      rw [hJs x] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨(e (c x)).symm y,
        mem_iUnion.mpr ⟨x, ⟨y, hy, rfl⟩⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, ha⟩ := mem_iUnion.mp hx
      obtain ⟨y, hy, hyx⟩ := ha
      apply mem_iUnion.mpr
      refine ⟨a, ?_⟩
      rw [hJs a]
      exact ⟨y, hy, congrArg F hyx⟩
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let H0 : C ≃ₜ F '' C := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn F C (hinj.mono hCU))
    ((hF.continuousOn : ContinuousOn F C).domRestrict.subtype_mk _)
  let H := H0.trans (Homeomorph.setCongr hKC.symm)
  exact ⟨C, K, H, hC, hAC, hCU, hK, hKC, fun _ => rfl⟩
end OpenPartialHomeomorph
end
section
open Set Module
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem aazs
    (hdim : finrank ℝ E = 3) {s t : Finset E}
    (hs : s.Nonempty) (ht : t.Nonempty) (hsc : s.card ≤ 3) (htc : t.card ≤ 3)
    (hspan : affineSpan ℝ ((s : Set E) ∪ (t : Set E)) = ⊤)
    (nZ : (convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E)).Nonempty) :
    finrank ℝ (affineSpan ℝ (s : Set E) ⊓ affineSpan ℝ (t : Set E)).direction ≤ 1 := by
  obtain ⟨x, hxs, hxt⟩ := nZ
  have hjoin : affineSpan ℝ (s : Set E) ⊔ affineSpan ℝ (t : Set E) = ⊤ := by
    rw [← AffineSubspace.span_union]
    exact hspan
  have hrank := (affineSpan ℝ (s : Set E)).f5w
    (affineSpan ℝ (t : Set E)) (convexHull_subset_affineSpan (s := (s : Set E)) hxs)
      (convexHull_subset_affineSpan (s := (t : Set E)) hxt) hjoin
  have ca2 := cUY hs (d := 2) hsc
  have a0p := cUY ht (d := 2) htc
  omega
namespace SimplicialComplex
theorem qQH
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hdim : finrank ℝ E = 3) (hcard : ∀ s ∈ K.faces, s.card ≤ 3)
    {t : Finset E} (ht : t.Nonempty) (htc : t.card ≤ 3) {Z : Set E}
    (Q : Finset (AffineSubspace ℝ E))
    (hQ : ∀ A ∈ Q, finrank ℝ A.direction ≤ 1)
    (auI : ∀ x ∈ Z ∩ convexHull ℝ (t : Set E), ∃ A ∈ Q, x ∈ A)
    (arx : ∀ s ∈ K.faces,
      convexHull ℝ (s : Set E) ⊆ Z ∨
        affineSpan ℝ ((s : Set E) ∪ (t : Set E)) = ⊤ ∨
          Disjoint (intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
            (convexHull ℝ (t : Set E))) :
    ∃ L : Finset (AffineSubspace ℝ E),
      (∀ A ∈ L, finrank ℝ A.direction ≤ 1) ∧
      ∀ x ∈ K.space ∩ convexHull ℝ (t : Set E), ∃ A ∈ L, x ∈ A := by
  classical
  let T := hK.toFinset.filter fun s : Finset E =>
    affineSpan ℝ ((s : Set E) ∪ (t : Set E)) = ⊤ ∧
      (convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E)).Nonempty
  let I (s : Finset E) := affineSpan ℝ (s : Set E) ⊓ affineSpan ℝ (t : Set E)
  refine ⟨Q ∪ T.image I, ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_union.mp hA with hAQ | hAT
    · exact hQ A hAQ
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hAT
      obtain ⟨hsK, hspan, nZ⟩ := Finset.mem_filter.mp hs
      have gRP : s ∈ K.faces := hK.mem_toFinset.mp hsK
      exact aazs hdim (K.nonempty_of_mem_faces gRP)
        ht (hcard s gRP) htc hspan nZ
  · rintro x ⟨hxK, hxt⟩
    obtain ⟨s, hs, hxs⟩ := K.aYl hK hxK
    rcases arx s hs with hz | hspan | hdisj
    · obtain ⟨A, hAQ, hxA⟩ := auI x ⟨hz (intrinsicInterior_subset hxs), hxt⟩
      exact ⟨A, Finset.mem_union_left _ hAQ, hxA⟩
    · refine ⟨I s, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, ?_, rfl⟩), ?_⟩
      · exact Finset.mem_filter.mpr ⟨hK.mem_toFinset.mpr hs, hspan,
          x, intrinsicInterior_subset hxs, hxt⟩
      · exact ⟨convexHull_subset_affineSpan (s := (s : Set E)) (intrinsicInterior_subset hxs),
          convexHull_subset_affineSpan (s := (t : Set E)) hxt⟩
    · exact (disjoint_left.mp hdisj hxs hxt).elim
theorem aazt
    (K J : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hdim : finrank ℝ E = 3) (hcard : ∀ s ∈ K.faces, s.card ≤ 3)
    {t : Finset E} (ht : t.Nonempty) (htc : t.card ≤ 3) {Z : Set E}
    (Q : Finset (AffineSubspace ℝ E))
    (hQ : ∀ A ∈ Q, finrank ℝ A.direction ≤ 1)
    (auI : ∀ x ∈ Z ∩ convexHull ℝ (t : Set E), ∃ A ∈ Q, x ∈ A)
    (arx : ∀ s ∈ K.faces,
      convexHull ℝ (s : Set E) ⊆ Z ∨
        affineSpan ℝ ((s : Set E) ∪ (t : Set E)) = ⊤ ∨
          Disjoint (intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
            (convexHull ℝ (t : Set E)))
    (hJ : J.space ⊆ K.space ∩ convexHull ℝ (t : Set E)) :
    ∀ s ∈ J.faces, s.card ≤ 2 := by
  obtain ⟨L, hL, hcover⟩ := K.qQH hK hdim hcard
    ht htc Q hQ auI arx
  exact fun s hs => J.cLB L hL
    (fun x hx => hcover x (hJ hx)) hs
theorem aao5
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hdim : finrank ℝ E = 3) (hcard : ∀ s ∈ K.faces, s.card ≤ 3)
    {t : Finset E} (ht : t.Nonempty) (htc : t.card ≤ 3) {Z : Set E}
    (Q : Finset (AffineSubspace ℝ E))
    (hQ : ∀ A ∈ Q, finrank ℝ A.direction ≤ 1)
    (auI : ∀ x ∈ Z ∩ convexHull ℝ (t : Set E), ∃ A ∈ Q, x ∈ A)
    (arx : ∀ s ∈ K.faces,
      convexHull ℝ (s : Set E) ⊆ Z ∨
        affineSpan ℝ ((s : Set E) ∪ (t : Set E)) = ⊤ ∨
          Disjoint (intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
            (convexHull ℝ (t : Set E))) :
    ∃ J : SimplicialComplex ℝ E, J.faces.Finite ∧
      J.space = K.space ∩ convexHull ℝ (t : Set E) ∧
      ∀ s ∈ J.faces, s.card ≤ 2 := by
  obtain ⟨T, hT, hTs, _⟩ := mHh
    (fun _ : Unit => t)
  have b0B : T.space = convexHull ℝ (t : Set E) := by
    simpa only [iUnion_const] using hTs
  obtain ⟨J, hJ, hJs⟩ := K.a2f T hK hT
  rw [b0B] at hJs
  exact ⟨J, hJ, hJs, K.aazt J hK hdim
    hcard ht htc Q hQ auI arx hJs.subset⟩
end SimplicialComplex
end Geometry
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  {K L : SimplicialComplex ℝ E} [Fintype K.faces] [Finite L.faces]
local notation "I" => Icc (0 : ℝ) 1
theorem aaqF (hLK : L ≤ K)
    (C : (L.space ×ˢ I : Set (E × ℝ)) ≃ₜ (K.ai9 L).space)
    (hzero : ∀ (x : E) (hx : x ∈ L.space),
      (C ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩⟩ : E) = x)
    {U : Set K.space} (hU : IsOpen U)
    (hLU : (Subtype.val : K.space → E) ⁻¹' L.space ⊆ U) :
    ∃ f : L.space × I → K.space,
      (∀ z, (f z : E) = C ⟨((z.1 : E), (z.2 : ℝ)), ⟨z.1.property, z.2.property⟩⟩) ∧
      Topology.IsEmbedding f ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      (∀ (x : L.space) (t : I), (t : ℝ) ≤ δ → f (x, t) ∈ U) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ δ →
        IsOpen (f '' {z : L.space × I | (z.2 : ℝ) < ε}) := by
  have hNK : (K.ai9 L).space ⊆ K.space :=
    (zV (K.bJ4 L)).trans
      K.azA.aaN.subset
  let e := (Homeomorph.Set.prod L.space I).symm
  let f : L.space × I → K.space := Set.inclusion hNK ∘ C ∘ e
  have hf : Topology.IsEmbedding f :=
    (Topology.IsEmbedding.inclusion hNK).comp (C.isEmbedding.comp e.isEmbedding)
  obtain ⟨O, hO, hLO, hON⟩ := K.f5U hLK
  let W : Set K.space := (Subtype.val : K.space → E) ⁻¹' O ∩ U
  have hW : IsOpen W := (hO.preimage continuous_subtype_val).inter hU
  have hbase (x : L.space) : f (x, ⟨0, le_rfl, zero_le_one⟩) ∈ W := by
    have heq : (f (x, ⟨0, le_rfl, zero_le_one⟩) : E) = x := hzero x x.property
    have hL : (f (x, ⟨0, le_rfl, zero_le_one⟩) : E) ∈ L.space := heq.symm ▸ x.property
    exact ⟨hLO hL, hLU hL⟩
  have b7D : W ⊆ range f := by
    intro y hy
    have hyN := hON ⟨hy.1, y.property⟩
    obtain ⟨x, hx⟩ := C.surjective ⟨y, hyN⟩
    refine ⟨e.symm x, ?_⟩
    change Set.inclusion hNK (C (e (e.symm x))) = y
    rw [e.apply_symm_apply, hx]
  let : CompactSpace L.space :=
    isCompact_iff_compactSpace.mp (L.adC (Set.toFinite L.faces))
  obtain ⟨δ, hδ, aqC, aa9, hopen⟩ :=
    hf.aaqt hW hbase b7D
  exact ⟨f, fun _ => rfl, hf, δ, hδ, aqC,
    fun x t ht => (aa9 x t ht).2, hopen⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  {K N : SimplicialComplex ℝ E} [Fintype K.faces] [Finite N.faces]
local notation "J" => Icc (-1 : ℝ) 1
theorem aaqj (hNK : N ≤ K)
    (C : (N.space ×ˢ J : Set (E × ℝ)) ≃ₜ (K.ai9 N).space)
    (hzero : ∀ (x : E) (hx : x ∈ N.space),
      (C ⟨(x, 0), ⟨hx, by norm_num⟩⟩ : E) = x)
    {U : Set K.space} (hU : IsOpen U)
    (hNU : (Subtype.val : K.space → E) ⁻¹' N.space ⊆ U) :
    ∃ f : N.space × J → K.space,
      (∀ z, (f z : E) = C ⟨((z.1 : E), (z.2 : ℝ)), ⟨z.1.property, z.2.property⟩⟩) ∧
      Topology.IsEmbedding f ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      (∀ (x : N.space) (t : J), |(t : ℝ)| ≤ δ → f (x, t) ∈ U) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ δ →
        IsOpen (f '' {z : N.space × J | |(z.2 : ℝ)| < ε}) := by
  have hDK : (K.ai9 N).space ⊆ K.space :=
    (zV (K.bJ4 N)).trans
      K.azA.aaN.subset
  let e := (Homeomorph.Set.prod N.space J).symm
  let f : N.space × J → K.space := Set.inclusion hDK ∘ C ∘ e
  have hf : Topology.IsEmbedding f :=
    (Topology.IsEmbedding.inclusion hDK).comp (C.isEmbedding.comp e.isEmbedding)
  obtain ⟨O, hO, hNO, hOD⟩ := K.f5U hNK
  let W : Set K.space := (Subtype.val : K.space → E) ⁻¹' O ∩ U
  have hW : IsOpen W := (hO.preimage continuous_subtype_val).inter hU
  have hbase (x : N.space) : f (x, ⟨0, by norm_num⟩) ∈ W := by
    have heq : (f (x, ⟨0, by norm_num⟩) : E) = x := hzero x x.property
    have hN : (f (x, ⟨0, by norm_num⟩) : E) ∈ N.space := heq.symm ▸ x.property
    exact ⟨hNO hN, hNU hN⟩
  have b7D : W ⊆ range f := by
    intro y hy
    have hyD := hOD ⟨hy.1, y.property⟩
    obtain ⟨x, hx⟩ := C.surjective ⟨y, hyD⟩
    refine ⟨e.symm x, ?_⟩
    change Set.inclusion hDK (C (e (e.symm x))) = y
    rw [e.apply_symm_apply, hx]
  let : CompactSpace N.space :=
    isCompact_iff_compactSpace.mp (N.adC (Set.toFinite N.faces))
  obtain ⟨δ, hδ, aqC, aa9, hopen⟩ :=
    hf.aaqq hW hbase b7D
  exact ⟨f, fun _ => rfl, hf, δ, hδ, aqC,
    fun x t ht => (aa9 x t ht).2, hopen⟩
end Geometry.SimplicialComplex
end
section
open CategoryTheory
open scoped Simplicial BigOperators
namespace PoincareMT.aY.a2b
private theorem aaAM :
    stdSimplexHomeomorphUnitInterval.symm 0 = stdSimplex.vertex (S := ℝ) (0 : Fin 2) :=
  stdSimplexHomeomorphUnitInterval.symm_apply_eq.mpr stdSimplexHomeomorphUnitInterval_zero.symm
private theorem aaAN :
    stdSimplexHomeomorphUnitInterval.symm 1 = stdSimplex.vertex (S := ℝ) (1 : Fin 2) :=
  stdSimplexHomeomorphUnitInterval.symm_apply_eq.mpr stdSimplexHomeomorphUnitInterval_one.symm
noncomputable def cVh {X : Type*} [Qc X]
    (f : C(stdSimplex ℝ (Fin 2), X)) :
    Path (f (stdSimplex.vertex 0)) (f (stdSimplex.vertex 1)) where
  toFun t := f (stdSimplexHomeomorphUnitInterval.symm t)
  continuous_toFun := f.continuous.comp stdSimplexHomeomorphUnitInterval.symm.continuous
  source' := congrArg f aaAM
  target' := congrArg f aaAN
end PoincareMT.aY.a2b
namespace PreAbstractSimplicialComplex.aAa
open PoincareMT.aY.a2b
variable {ι : Type*} [Fintype ι] {A : Qh ι}
noncomputable def dH6 (c : A.aAa)
    (s : (TopCat.toSSet.obj (TopCat.of A.asf)) _⦋1⦌) : ZMod 2 :=
  c.bpy (cVh ((TopCat.of A.asf).toSSetObjEquiv _ s))
theorem mH1 (c : A.aAa)
    {x y : A.asf} (p : Path x y) :
    c.dH6 (e1b (X := TopCat.of A.asf) p) = c.bpy p := by
  let L := c.isCoveringMap.liftPath p.toContinuousMap (c.cVg x 0) p.source
  let LP : Path (c.cVg x 0) (L 1) :=
    ⟨L, c.isCoveringMap.liftPath_zero p.toContinuousMap (c.cVg x 0) p.source, rfl⟩
  let f := (TopCat.of A.asf).toSSetObjEquiv _
    (e1b (X := TopCat.of A.asf) p)
  have hL (t) : c.bundle.proj (LP t) = cVh f t := by
    change c.bundle.proj (L t) =
      p (stdSimplexHomeomorphUnitInterval (stdSimplexHomeomorphUnitInterval.symm t))
    rw [Homeomorph.apply_symm_apply]
    exact congr_fun (c.isCoveringMap.liftPath_lifts p.toContinuousMap
      (c.cVg x 0) p.source) t
  have h := c.dXV (cVh f) LP hL
  change c.bpy (cVh f) = c.bpy p
  change c.bpy (cVh f) = c.bpy p - 0 at h
  exact h.trans (sub_zero _)
theorem mH2 (c : A.aAa)
    (s : (TopCat.toSSet.obj (TopCat.of A.asf)) _⦋2⦌) :
    (∑ j : Fin 3, ((-1 : ℤ) ^ j.val) •
      c.dH6 ((TopCat.toSSet.obj (TopCat.of A.asf)).δ j s)) = 0 := by
  let X := TopCat.of A.asf
  let f : C(stdSimplex ℝ (Fin 3), A.asf) := X.toSSetObjEquiv _ s
  let v : Fin 3 → stdSimplex ℝ (Fin 3) := stdSimplex.vertex
  let : ContractibleSpace (stdSimplex ℝ (Fin 3)) :=
    (convex_stdSimplex ℝ (Fin 3)).contractibleSpace ⟨v 0, (v 0).property⟩
  let : LocallyPathConnectedSpace (stdSimplex ℝ (Fin 3)) :=
    (convex_stdSimplex ℝ (Fin 3)).locallyPathConnectedSpace
  obtain ⟨F, ⟨_, hF⟩, _⟩ := c.isCoveringMap.existsUnique_continuousMap_lifts
    f (v 0) (c.cVg (f (v 0)) 0) rfl
  let face (j : Fin 3) : C(stdSimplex ℝ (Fin 2), stdSimplex ℝ (Fin 3)) :=
    ⟨stdSimplex.map j.succAbove, stdSimplex.continuous_map j.succAbove⟩
  have u6 (j : Fin 3) : c.dH6 ((TopCat.toSSet.obj X).δ j s) =
      c.cEh (F (v (j.succAbove 1))) -
        c.cEh (F (v (j.succAbove 0))) := by
    have hf : X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).δ j s) = f.comp (face j) := by
      ext z
      rw [TopCat.toSSetObjEquiv_δ_apply]
      rfl
    change c.bpy (cVh (X.toSSetObjEquiv (Opposite.op ⦋1⦌)
      ((TopCat.toSSet.obj X).δ j s))) = _
    rw [hf]
    have hlift (t : unitInterval) :
        c.bundle.proj (cVh (F.comp (face j)) t) =
          cVh (f.comp (face j)) t :=
      congr_fun hF (face j (stdSimplexHomeomorphUnitInterval.symm t))
    have h := c.dXV (cVh (f.comp (face j)))
      (cVh (F.comp (face j))) hlift
    simpa only [ContinuousMap.comp_apply, face, ContinuousMap.coe_mk,
      stdSimplex.map_vertex] using h
  change (∑ j : Fin 3, ((-1 : ℤ) ^ j.val) •
    c.dH6 ((TopCat.toSSet.obj X).δ j s)) = 0
  simp only [u6, Fin.sum_univ_succ]
  norm_num [Fin.succAbove, show (1 : Fin 3) < 2 by decide,
    show (0 : Fin 3) < 2 by decide]
end PreAbstractSimplicialComplex.aAa
end
section
open Set
namespace PoincareMT.aY
variable {X A : Type*} [Qc X] [Qc A]
def dXs {C : Set X} (W : (A × unitInterval) ≃ₜ C) : Set X :=
  (fun z => (W z : X)) '' {z | (1 / 4 : ℝ) ≤ z.2 ∧ (z.2 : ℝ) ≤ 3 / 4}
theorem aalP {C : Set X} (W : (A × unitInterval) ≃ₜ C) :
    dXs W ⊆ C := by
  rintro x ⟨z, _, rfl⟩
  exact (W z).property
theorem aalQ {C : Set X} (W : (A × unitInterval) ≃ₜ C)
    (z : A × unitInterval) :
    (W z : X) ∈ dXs W ↔ (1 / 4 : ℝ) ≤ z.2 ∧ (z.2 : ℝ) ≤ 3 / 4 := by
  constructor
  · rintro ⟨w, hw, he⟩
    have h : w = z := W.injective (Subtype.ext he)
    exact h ▸ hw
  · exact fun hz => ⟨z, hz, rfl⟩
theorem aalR [CompactSpace A] {C : Set X}
    (W : (A × unitInterval) ≃ₜ C) : Qj (dXs W) := by
  have hc : IsClosed {z : A × unitInterval |
      (1 / 4 : ℝ) ≤ z.2 ∧ (z.2 : ℝ) ≤ 3 / 4} :=
    isClosed_Icc.preimage (continuous_subtype_val.comp continuous_snd)
  exact hc.isCompact.image (continuous_subtype_val.comp W.continuous)
theorem qLB {C O : Set X} (W : (A × unitInterval) ≃ₜ C)
    (hO : ∀ z, (W z : X) ∈ O ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) :
    dXs W ⊆ O := by
  rintro x ⟨z, hz, rfl⟩
  exact (hO z).mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
variable {κ : Type*} [Finite κ] {A : κ → Type*} [∀ i, Qc (A i)]
  {C : κ → Set X}
def b21 (R : Set X) (W : ∀ i, (A i × unitInterval) ≃ₜ C i) : Set R :=
  (Subtype.val : R → X) ⁻¹' (⋃ i, dXs (W i))ᶜ
def dfW (R : Set X) (O : κ → Set X) : Set R :=
  (Subtype.val : R → X) ⁻¹' ⋃ i, O i
theorem aalS [T2Space X] [∀ i, CompactSpace (A i)]
    (R : Set X) (O : κ → Set X) (W : ∀ i, (A i × unitInterval) ≃ₜ C i)
    (ho : ∀ i, IsOpen (O i))
    (hO : ∀ i z, (W i z : X) ∈ O i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) :
    IsOpen (b21 R W) ∧ IsOpen (dfW R O) ∧
      b21 R W ∪ dfW R O = univ := by
  have hc : IsClosed (⋃ i, dXs (W i)) :=
    isClosed_iUnion_of_finite fun i => (aalR (W i)).isClosed
  refine ⟨hc.isOpen_compl.preimage continuous_subtype_val,
    (isOpen_iUnion ho).preimage continuous_subtype_val, ?_⟩
  apply eq_univ_of_forall
  intro x
  by_cases hx : (x : X) ∈ ⋃ i, dXs (W i)
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact Or.inr (mem_iUnion.mpr ⟨i, qLB (W i) (hO i) hi⟩)
  · exact Or.inl hx
omit [Finite κ] in
theorem aalT
    (R : Set X) (O : κ → Set X) (W : ∀ i, (A i × unitInterval) ≃ₜ C i)
    (hO : ∀ i z, (W i z : X) ∈ O i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (x : R) (hx : (x : X) ∉ ⋃ i, O i) : x ∈ b21 R W := by
  intro hm
  obtain ⟨i, hi⟩ := mem_iUnion.mp hm
  exact hx (mem_iUnion.mpr ⟨i, qLB (W i) (hO i) hi⟩)
omit [Finite κ] in
theorem kbN
    (R : Set X) (W : ∀ i, (A i × unitInterval) ≃ₜ C i)
    (hCR : ∀ i, C i ⊆ R) (hdis : Pairwise fun i j => Disjoint (C i) (C j))
    (i : κ) (z : A i × unitInterval) :
    (⟨W i z, hCR i (W i z).property⟩ : R) ∈ b21 R W ↔
      (z.2 : ℝ) < 1 / 4 ∨ (3 / 4 : ℝ) < z.2 := by
  have hm : (W i z : X) ∈ ⋃ j, dXs (W j) ↔
      (W i z : X) ∈ dXs (W i) := by
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      by_cases hij : i = j
      · exact hij ▸ hj
      · exact False.elim (disjoint_left.mp (hdis hij) (W i z).property
          (aalP (W j) hj))
    · exact fun hx => mem_iUnion.mpr ⟨i, hx⟩
  change (¬ (W i z : X) ∈ ⋃ j, dXs (W j)) ↔ _
  rw [hm, aalQ]
  simp only [not_and_or, not_le]
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY.a2b
variable {X V I : Type*} [Qc X]
  [Fintype V] [Fintype I] [Qe V] [Qe I]
theorem aan9 {S : Type*} [Qc S]
    {C : Set X} (B : Bool → Set X) (H : ∀ b, S ≃ₜ B b)
    (W : (S × unitInterval) ≃ₜ C)
    (hW : ∀ x, (W (x, 0) : X) = H false x ∧ (W (x, 1) : X) = H true x)
    (b : Bool) (x : C) :
    (x : X) ∈ B b ↔ (W.symm x).2 = if b then 1 else 0 := by
  have hval (s : S) : (W (s, if b then 1 else 0) : X) = H b s := by
    cases b
    · exact (hW s).1
    · exact (hW s).2
  constructor
  · intro hx
    let s := (H b).symm ⟨x, hx⟩
    have he : W (s, if b then 1 else 0) = x := by
      apply Subtype.ext
      rw [hval]
      exact congrArg Subtype.val ((H b).apply_symm_apply ⟨x, hx⟩)
    have hz := congrArg (fun z => (W.symm z).2) he
    simpa only [W.symm_apply_apply] using hz.symm
  · intro ht
    have he : ((W.symm x).1, if b then 1 else 0) = W.symm x := by
      apply Prod.ext
      · rfl
      · exact ht.symm
    have hx : (x : X) = H b (W.symm x).1 := by
      rw [← hval, he, W.apply_symm_apply]
    rw [hx]
    exact (H b (W.symm x).1).property
theorem aaoa
    (R : Set X) (D : V → Set X) (C : I → Set X)
    (B : I → Bool → Set X) (ends : I → Bool → V)
    (S : I → Type*) [∀ i, Qc (S i)]
    (W : ∀ i, (S i × unitInterval) ≃ₜ C i)
    (hD : ∀ v, IsClosed (D v)) (hC : ∀ i, IsClosed (C i))
    (hDD : Pairwise fun v w => Disjoint (D v) (D w))
    (hCC : Pairwise fun i j => Disjoint (C i) (C j))
    (hcover : (⋃ v, D v) ∪ (⋃ i, C i) = R)
    (hinc : ∀ i v, C i ∩ D v = ⋃ b ∈ {b | ends i b = v}, B i b)
    (bza : ∀ i b (x : C i), (x : X) ∈ B i b ↔
      ((W i).symm x).2 = if b then 1 else 0) :
    ∃ q : C(R, carrier ends),
      (∀ v (x : R), (x : X) ∈ D v → (q x : Ambient V I) = vertex v) ∧
      (∀ i (x : R) (hi : (x : X) ∈ C i),
        q x = edgePath ends i (((W i).symm ⟨x, hi⟩).2)) := by
  classical
  let pieces : V ⊕ I → Set R := fun j =>
    match j with
    | .inl v => {x | (x : X) ∈ D v}
    | .inr i => {x | (x : X) ∈ C i}
  let F : ∀ j, C(pieces j, carrier ends) := fun j =>
    match j with
    | .inl v => ContinuousMap.const _ ⟨vertex v, fsA ends v⟩
    | .inr i =>
      ⟨fun x => edgePath ends i (((W i).symm ⟨x.val, x.property⟩).2),
        (edgePath ends i).continuous.comp (continuous_snd.comp
          ((W i).symm.continuous.comp
            ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)))⟩
  have mD (i : I) (v : V) (x : R) (hi : (x : X) ∈ C i)
      (hv : (x : X) ∈ D v) :
      edgePath ends i (((W i).symm ⟨x, hi⟩).2) =
        (⟨vertex v, fsA ends v⟩ : carrier ends) := by
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp ((hinc i v).subset ⟨hi, hv⟩)
    change ends i b = v at hb
    have ht := (bza i b ⟨x, hi⟩).mp hxb
    apply Subtype.ext
    cases b
    · simp only [Bool.false_eq_true, if_false, ht, aanD, hb]
    · simp only [if_true, ht, aanE, hb]
  have hF : ∀ j k (x : R) (hj : x ∈ pieces j) (hk : x ∈ pieces k),
      F j ⟨x, hj⟩ = F k ⟨x, hk⟩ := by
    intro j k x hj hk
    cases j with
    | inl v =>
      cases k with
      | inl w =>
        by_cases hvw : v = w
        · subst w; rfl
        · exact False.elim (Set.disjoint_left.mp (hDD hvw) hj hk)
      | inr i => exact (mD i v x hk hj).symm
    | inr i =>
      cases k with
      | inl v => exact mD i v x hj hk
      | inr j =>
        by_cases hij : i = j
        · subst j; rfl
        · exact False.elim (Set.disjoint_left.mp (hCC hij) hj hk)
  have aiE : ⋃ j, pieces j = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    have hx := hcover.symm.subset x.property
    rcases hx with hx | hx
    · obtain ⟨v, hv⟩ := mem_iUnion.mp hx
      exact ⟨Sum.inl v, hv⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨Sum.inr i, hi⟩
  let q := Set.liftCover pieces (fun j => F j) hF aiE
  have hval (j : V ⊕ I) (x : pieces j) : q x = F j x := Set.liftCover_coe x
  have hq : Qi q := by
    apply (locallyFinite_of_finite pieces).continuous aiE
    · intro j
      cases j with
      | inl v => exact (hD v).preimage continuous_subtype_val
      | inr i => exact (hC i).preimage continuous_subtype_val
    · intro j
      rw [continuousOn_iff_continuous_domRestrict]
      have he : (pieces j).domRestrict q = F j := funext (hval j)
      rw [he]
      exact (F j).continuous
  refine ⟨⟨q, hq⟩, ?_, ?_⟩
  · intro v x hx
    exact congrArg Subtype.val (hval (Sum.inl v) ⟨x, hx⟩)
  · intro i x hx
    exact hval (Sum.inr i) ⟨x, hx⟩
end PoincareMT.aY.a2b
end
section
open Set bnj
namespace PoincareMT.aY.a2b
private theorem aak1 {J : Type*} [Fintype J] [Qe J]
    (s t : Finset J) :
    aSo s ∩ aSo t = aSo (s ∩ t) := by
  ext x
  constructor
  · rintro ⟨⟨hx, hs⟩, _, ht⟩
    refine ⟨hx, fun j hj => ?_⟩
    by_cases hjs : j ∈ s
    · exact ht j (fun hjt => hj (Finset.mem_inter.mpr ⟨hjs, hjt⟩))
    · exact hs j hjs
  · rintro ⟨hx, h⟩
    exact ⟨⟨hx, fun j hj => h j (fun hh => hj (Finset.mem_inter.mp hh).1)⟩,
      hx, fun j hj => h j (fun hh => hj (Finset.mem_inter.mp hh).2)⟩
private theorem aak2 {J : Type*} [Fintype J] [Qe J] (a : J) :
    aSo {a} = {Pi.single a (1 : ℝ)} := by
  rw [f5x]
  simp
private theorem aak3 {J : Type*} [Fintype J] [Qe J]
    (a : J) (s : Finset J) : Pi.single a (1 : ℝ) ∈ aSo s ↔ a ∈ s := by
  constructor
  · intro h
    by_contra ha
    simpa using h.2 a ha
  · intro ha
    rw [f5x]
    exact subset_convexHull ℝ _ (mem_image_of_mem _ ha)
def cwg {J : Type*} [Fintype J] [Qe J]
    (s : Finset J) (j : J) (x : aSo s) : unitInterval :=
  ⟨x.val j, x.property.1.1 j, by
    have h := Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) => x.property.1.1 k)
      (Finset.mem_univ j)
    exact h.trans_eq x.property.1.2⟩
private theorem aak4 {J : Type*} [Fintype J] [Qe J]
    (s : Finset J) (j : J) : Qi (cwg s j) :=
  ((continuous_apply j).comp continuous_subtype_val).subtype_mk _
def kbI {J L : Type*} [Fintype J] [Qe J]
    (a b : L → J) : Set (J → ℝ) :=
  Set.range (fun j : J => Pi.single j (1 : ℝ)) ∪ ⋃ l, aSo {a l, b l}
theorem aak5
    {J L Y : Type*} [Fintype J] [Fintype L] [Qe J]
    [Qc Y]
    (a b : L → J) (hne : ∀ l, a l ≠ b l)
    (aqI : Function.Injective (fun l => ({a l, b l} : Finset J)))
    (f : J → Y) (p : ∀ l, Path (f (a l)) (f (b l))) :
    ∃ F : C(kbI a b, Y),
      (∀ j (x : kbI a b),
        (x : J → ℝ) = Pi.single j 1 → F x = f j) ∧
      (∀ l (x : kbI a b) (hx : (x : J → ℝ) ∈ aSo {a l, b l}),
        F x = p l (cwg {a l, b l} (b l) ⟨x, hx⟩)) := by
  classical
  let R := Set.range (fun j : J => Pi.single j (1 : ℝ)) ∪
    ⋃ l, aSo {a l, b l}
  let pieces : J ⊕ L → Set R := fun j => match j with
    | .inl j => {x | (x : J → ℝ) = Pi.single j 1}
    | .inr l => {x | (x : J → ℝ) ∈ aSo {a l, b l}}
  let H : ∀ j, C(pieces j, Y) := fun j => match j with
    | .inl j => ContinuousMap.const _ (f j)
    | .inr l => ⟨fun x => p l (cwg _ (b l) ⟨x.val, x.property⟩),
        (p l).continuous.comp ((aak4 _ _).comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))⟩
  have j6 (l : L) (j : J) (x : pieces (.inr l))
      (hx : (x.val : J → ℝ) = Pi.single j 1) : H (.inr l) x = f j := by
    have hj := (aak3 j {a l, b l}).mp (hx ▸ x.property)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    change p l (cwg _ (b l) ⟨x.val, x.property⟩) = f j
    rcases hj with rfl | rfl
    · have ht : cwg {a l, b l} (b l) ⟨x.val, x.property⟩ = 0 := by
        apply Subtype.ext
        simp [cwg, hx, Pi.single_eq_of_ne (hne l).symm]
      rw [ht, (p l).source]
    · have ht : cwg {a l, b l} (b l) ⟨x.val, x.property⟩ = 1 := by
        apply Subtype.ext
        simp [cwg, hx]
      rw [ht, (p l).target]
  have hH : ∀ j k (x : R) (hj : x ∈ pieces j) (hk : x ∈ pieces k),
      H j ⟨x, hj⟩ = H k ⟨x, hk⟩ := by
    intro j k x hj hk
    cases j with
    | inl j =>
      cases k with
      | inl k =>
        have he : j = k := by
          have hi := (Pi.linearIndependent_single_one J ℝ).injective
          exact hi (hj.symm.trans hk)
        subst k; rfl
      | inr l => exact (j6 l j ⟨x, hk⟩ hj).symm
    | inr l =>
      cases k with
      | inl j => exact j6 l j ⟨x, hj⟩ hk
      | inr m =>
        by_cases hlm : l = m
        · subst m; rfl
        have hneq := aqI.ne hlm
        let s : Finset J := {a l, b l} ∩ {a m, b m}
        have hcard : s.card < 2 := by
          have hs : s ⊂ {a l, b l} := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩
            intro he
            have hsub : ({a l, b l} : Finset J) ⊆ {a m, b m} :=
              he ▸ (show s ⊆ {a m, b m} from Finset.inter_subset_right)
            exact hneq (Finset.eq_of_subset_of_card_le hsub (by simp [hne]))
          simpa [hne l] using Finset.card_lt_card hs
        have hx : (x : J → ℝ) ∈ aSo s :=
          (aak1 {a l, b l} {a m, b m}).subset ⟨hj, hk⟩
        have hsne : s.Nonempty := by
          by_contra hs
          have he := Finset.not_nonempty_iff_eq_empty.mp hs
          rw [he, f5x] at hx
          simp at hx
        have hc : s.card = 1 := by
          have := Finset.card_pos.mpr hsne
          omega
        obtain ⟨j, hsj⟩ := Finset.card_eq_one.mp hc
        have he : (x : J → ℝ) = Pi.single j 1 := by
          simpa only [hsj, aak2, mem_singleton_iff] using hx
        exact (j6 l j ⟨x, hj⟩ he).trans (j6 m j ⟨x, hk⟩ he).symm
  have hcover : ⋃ j, pieces j = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    rcases x.property with ⟨j, hj⟩ | hx
    · exact ⟨.inl j, hj.symm⟩
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hx
      exact ⟨.inr l, hl⟩
  let F := Set.liftCover pieces (fun j => H j) hH hcover
  have hval (j : J ⊕ L) (x : pieces j) : F x = H j x := Set.liftCover_coe x
  have hF : Qi F := by
    apply (locallyFinite_of_finite pieces).continuous hcover
    · intro j
      cases j with
      | inl j => exact isClosed_eq continuous_subtype_val continuous_const
      | inr l => exact (qLh _).preimage continuous_subtype_val
    · intro j
      rw [continuousOn_iff_continuous_domRestrict]
      have he : (pieces j).domRestrict F = H j := funext (hval j)
      rw [he]
      exact (H j).continuous
  exact ⟨⟨F, hF⟩, fun j x hx => hval (.inl j) ⟨x, hx⟩,
    fun l x hx => hval (.inr l) ⟨x, hx⟩⟩
variable {V I : Type*} [Fintype V] [Fintype I] [Qe V] [Qe I]
def eZ3 (ends : I → Bool → V) : I × Option Bool → Coordinate V I
  | (i, none) => Sum.inr (i, false)
  | (i, some b) => Sum.inl (ends i b)
def eZ4 : I × Option Bool → Coordinate V I
  | (i, none) => Sum.inr (i, true)
  | (i, some b) => Sum.inr (i, b)
omit [Fintype V] [Fintype I] [Qe V] [Qe I] in
theorem aak6 (ends : I → Bool → V) (l : I × Option Bool) :
    eZ3 ends l ≠ eZ4 l := by
  rcases l with ⟨i, _ | b⟩ <;> simp [eZ3, eZ4]
omit [Fintype V] [Fintype I] in
theorem aak7 (ends : I → Bool → V) :
    Function.Injective (fun l =>
      ({eZ3 ends l, eZ4 l} : Finset (Coordinate V I))) := by
  rintro ⟨i, _ | a⟩ ⟨j, _ | b⟩ h
  all_goals
    have hs := congrArg (fun s : Finset (Coordinate V I) => (s : Set (Coordinate V I))) h
    simp only [Finset.coe_pair, Set.pair_eq_pair_iff, eZ3, eZ4,
      Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, Bool.false_eq_true,
      Sum.inl_ne_inr, Sum.inr_ne_inl, and_false, false_and, and_true,
      or_false] at hs <;> simp_all
theorem qLi (ends : I → Bool → V) :
    kbI (eZ3 ends) (eZ4 (V := V)) =
      carrier ends := by
  ext x
  constructor
  · rintro (⟨j, rfl⟩ | hx)
    · cases j with
      | inl v => exact fsA ends v
      | inr ib => exact eZ5 ends ib.1 (mCQ ends ib.1 ib.2)
    · obtain ⟨⟨i, _ | b⟩, hx⟩ := mem_iUnion.mp hx
      · exact eZ5 ends i (Or.inl (Or.inr hx))
      · cases b
        · exact eZ5 ends i (Or.inl (Or.inl hx))
        · exact eZ5 ends i (Or.inr hx)
  · rintro (⟨v, rfl⟩ | hx)
    · exact Or.inl ⟨Sum.inl v, rfl⟩
    · obtain ⟨i, (hi | hi) | hi⟩ := mem_iUnion.mp hx
      · exact Or.inr (mem_iUnion.mpr ⟨(i, some false), hi⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨(i, none), hi⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨(i, some true), hi⟩)
theorem mCR {Y : Type*} [Qc Y]
    (ends : I → Bool → V) (a : V → Y) (u : I → Bool → Y)
    (arms : ∀ i b, Path (a (ends i b)) (u i b))
    (cores : ∀ i, Path (u i false) (u i true)) :
    ∃ F : C(carrier ends, Y),
      (∀ v (x : carrier ends), (x : Ambient V I) = vertex v → F x = a v) ∧
      (∀ i b (x : carrier ends) (hx : (x : Ambient V I) ∈ arm ends i b),
        F x = arms i b (cwg (J := Coordinate V I)
          {Sum.inl (ends i b), Sum.inr (i, b)}
          (Sum.inr (i, b)) ⟨(x : Ambient V I), hx⟩)) ∧
      (∀ i (x : carrier ends) (hx : (x : Ambient V I) ∈ bridge i),
        F x = cores i (cwg (J := Coordinate V I) {Sum.inr (i, false), Sum.inr (i, true)}
          (Sum.inr (i, true)) ⟨(x : Ambient V I), hx⟩)) := by
  let f : Coordinate V I → Y
    | .inl v => a v
    | .inr (i, b) => u i b
  let paths : ∀ l, Path (f (eZ3 ends l)) (f (eZ4 l))
    | (i, none) => cores i
    | (i, some b) => arms i b
  obtain ⟨G, hGv, hGe⟩ := aak5 (eZ3 ends)
    eZ4 (aak6 ends) (aak7 ends) f paths
  let e := Homeomorph.setCongr (qLi ends).symm
  refine ⟨G.comp ⟨e, e.continuous⟩, ?_, ?_, ?_⟩
  · intro v x hx
    exact hGv (.inl v) (e x) hx
  · intro i b x hx
    exact hGe (i, some b) (e x) hx
  · intro i x hx
    exact hGe (i, none) (e x) hx
end PoincareMT.aY.a2b
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
theorem mGE
    (K : SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)
    (A : E →ᴬ[ℝ] F) :
    ∃ T : SimplicialComplex ℝ F, T.faces.Finite ∧
      T.space = convexHull ℝ (A '' (s : Set E)) := by
  classical
  let R := K.bD0 {⟨s, hs⟩}
  have hR : R.faces.Finite := K.egU _
  have hsR : s ∈ R.faces := (K.dYi _ _).mpr
    ⟨K.nonempty_of_mem_faces hs, ⟨s, hs⟩, by simp, Finset.Subset.rfl⟩
  have hRs : R.space = convexHull ℝ (s : Set E) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
      obtain ⟨_, u, hu, htu⟩ := (K.dYi _ _).mp ht
      have hus : u = ⟨s, hs⟩ := by simpa only [Finset.mem_singleton] using hu
      have hts : t ⊆ s := by simpa only [hus] using htu
      exact convexHull_mono (Finset.coe_subset.mpr hts) hxt
    · exact R.convexHull_subset_space hsR
  obtain ⟨T, hT, hTs, _⟩ := (R.wY A).a9z hR
  exact ⟨T, hT, hTs.trans ((congrArg (fun U : Set E => A '' U) hRs).trans
    (A.toAffineMap.image_convexHull _))⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E] [Qe E]
    (G H : SimplicialComplex ℝ E)
theorem aaMz
    (hG : G.faces.Finite) (hHG : H ≤ G)
    (hdegree : ∀ v : H.vertices,
      (H.lJ.pZ.neighborSet v).ncard =
        (G.lJ.pZ.neighborSet ⟨v.val, hHG v.property⟩).ncard)
    (D : H.lJ.pZ.ConnectedComponent) :
    ∃ D₀ : G.lJ.pZ.ConnectedComponent,
      Subtype.val '' D.supp = Subtype.val '' D₀.supp ∧
      D.toSimpleGraph.akK (fun v => (v.val : E)) =
        D₀.toSimpleGraph.akK (fun v => (v.val : E)) := by
  obtain ⟨D₀, hsupp, _⟩ := G.qUX H hG hHG hdegree D
  have bUS := G.qUW H hG hHG
  have hadj (v w : H.vertices) : H.lJ.pZ.Adj v w ↔
      G.lJ.pZ.Adj ⟨v.val, hHG v.property⟩
        ⟨w.val, hHG w.property⟩ := by
    constructor
    · intro h
      obtain ⟨z, hz, heq⟩ := (bUS v (hdegree v)).subset ⟨w, h, rfl⟩
      have heq' : z = ⟨w.val, hHG w.property⟩ := Subtype.ext heq
      exact heq' ▸ hz
    · intro h
      obtain ⟨z, hz, heq⟩ := (bUS v (hdegree v)).symm.subset
        ⟨⟨w.val, hHG w.property⟩, h, rfl⟩
      have heq' : z = w := Subtype.ext heq
      exact heq' ▸ hz
  have hmem (v : H.vertices) (hv : v ∈ D.supp) :
      (⟨v.val, hHG v.property⟩ : G.vertices) ∈ D₀.supp := by
    obtain ⟨w, hw, heq⟩ := hsupp.subset ⟨v, hv, rfl⟩
    have heq' : w = ⟨v.val, hHG v.property⟩ := Subtype.ext heq
    exact heq' ▸ hw
  refine ⟨D₀, hsupp, ?_⟩
  ext x
  constructor
  · rintro ⟨v, w, hvw, hx⟩
    exact ⟨⟨⟨v.val.val, hHG v.val.property⟩, hmem v.val v.property⟩,
      ⟨⟨w.val.val, hHG w.val.property⟩, hmem w.val w.property⟩,
      (hadj v.val w.val).mp hvw, hx⟩
  · rintro ⟨v, w, hvw, hx⟩
    obtain ⟨v', hv', cYi⟩ := hsupp.symm.subset ⟨v.val, v.property, rfl⟩
    obtain ⟨w', hw', gtt⟩ := hsupp.symm.subset ⟨w.val, w.property, rfl⟩
    have hvG : (⟨v'.val, hHG v'.property⟩ : G.vertices) = v.val := Subtype.ext cYi
    have hwG : (⟨w'.val, hHG w'.property⟩ : G.vertices) = w.val := Subtype.ext gtt
    refine ⟨⟨v', hv'⟩, ⟨w', hw'⟩, (hadj v' w').mpr ?_, ?_⟩
    · rw [hvG, hwG]
      exact hvw
    · change x ∈ segment ℝ v'.val w'.val
      simpa only [cYi, gtt] using hx
theorem aauq
    (hG : G.faces.Finite) (hHG : H ≤ G)
    (hdegree : ∀ v : H.vertices,
      (H.lJ.pZ.neighborSet v).ncard =
        (G.lJ.pZ.neighborSet ⟨v.val, hHG v.property⟩).ncard)
    (R : Set E)
    (h : ∀ C : G.lJ.pZ.ConnectedComponent,
      (C.toSimpleGraph.akK (fun v => (v.val : E)) ∩ R).Nonempty) :
    ∀ D : H.lJ.pZ.ConnectedComponent,
      (D.toSimpleGraph.akK (fun v => (v.val : E)) ∩ R).Nonempty := by
  intro D
  obtain ⟨D₀, _, heq⟩ :=
    G.aaMz H hG hHG hdegree D
  rw [heq]
  exact h D₀
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
theorem aaO6
    {E : Type*} [Qa E] [Qb ℝ E] [Qe E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (v : K.vertices)
    (q : Qd K.space ℝ)
    (hv : (⟨v, K.vertices_subset_space v.property⟩ : K.space) ∈ q.source) :
    (K.lJ.pZ.neighborSet v).ncard ≤ 2 := by
  classical
  let G := K.lJ.pZ
  let N := G.neighborSet v
  let : Finite K.vertices := (K.asy hK).to_subtype
  let : Fintype N := Fintype.ofFinite N
  have u6 (w : N) : ({(v : E), (w.val : E)} : Finset E) ∈ K.faces := by
    have h := w.property.2
    change ({v, w.val} : Finset K.vertices).map (Function.Embedding.subtype _) ∈ K.faces at h
    simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype] using h
  have hvw (w : N) : (v : E) ≠ (w.val : E) := fun h => w.property.1 (Subtype.ext h)
  let clock : ℝ → Icc (0 : ℝ) 1 := projIcc 0 1 (by norm_num)
  let f : N → ℝ → K.space := fun w t =>
    ⟨AffineMap.lineMap (v : E) (w.val : E) (clock t : ℝ),
      K.convexHull_subset_space (u6 w) (by
        simpa only [Finset.coe_pair, convexHull_pair] using
          lineMap_mem_segment ℝ (v : E) (w.val : E) (clock t).property)⟩
  let p : K.space := ⟨v, K.vertices_subset_space v.property⟩
  have aeh (w : N) {t : ℝ} (ht : t ∈ Icc 0 1) :
      (f w t : E) = AffineMap.lineMap (v : E) (w.val : E) t := by
    dsimp only [f, clock]
    rw [projIcc_of_mem (show (0 : ℝ) ≤ 1 by norm_num) ht]
  have bHC (w : N) (t : ℝ) (ht : t ∈ Ioc 0 1) : f w t ≠ p := by
    intro h
    have heq := congrArg Subtype.val h
    rw [aeh w ⟨ht.1.le,ht.2⟩] at heq
    exact (AffineMap.lineMap_eq_left_iff.mp heq).elim (hvw w) (ne_of_gt ht.1)
  have hcard := PoincareMT.aY.aaO7 f p
    (fun w => ((AffineMap.lineMap_continuous.comp
      (continuous_subtype_val.comp continuous_projIcc)).subtype_mk _).continuousOn)
    (fun w => Subtype.ext (by rw [aeh w (by simp), AffineMap.lineMap_apply_zero]))
    bHC (by
      intro a b hab
      apply disjoint_left.mpr
      rintro y ⟨s, hs, hsy⟩ ⟨t, ht, hty⟩
      have afyL : (a.val : E) ≠ (b.val : E) := fun h => hab (Subtype.ext (Subtype.ext h))
      have q7 : (({(v : E), (a.val : E)} : Finset E) : Set E) ∩
          (({(v : E), (b.val : E)} : Finset E) : Set E) = {(v : E)} := by
        ext x
        simp only [Finset.coe_pair, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
        aesop
      have hya : (y : E) ∈ convexHull ℝ (({(v : E), (a.val : E)} : Finset E) : Set E) := by
        rw [← hsy, aeh a ⟨hs.1.le, hs.2⟩]
        simpa only [Finset.coe_pair, convexHull_pair] using
          lineMap_mem_segment ℝ (v : E) (a.val : E) ⟨hs.1.le, hs.2⟩
      have hyb : (y : E) ∈ convexHull ℝ (({(v : E), (b.val : E)} : Finset E) : Set E) := by
        rw [← hty, aeh b ⟨ht.1.le, ht.2⟩]
        simpa only [Finset.coe_pair, convexHull_pair] using
          lineMap_mem_segment ℝ (v : E) (b.val : E) ⟨ht.1.le, ht.2⟩
      have hyv := K.inter_subset_convexHull (u6 a) (u6 b) ⟨hya, hyb⟩
      rw [q7, convexHull_singleton] at hyv
      exact bHC a s hs (hsy.trans (Subtype.ext hyv))) q hv
  change N.ncard ≤ 2
  simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using hcard
theorem aaNq
    {E : Type*} [Qa E] [Qb ℝ E] [Qe E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (H : K.space ≃ₜ Circle) (v : K.vertices) :
    (K.lJ.pZ.neighborSet v).ncard ≤ 2 := by
  let : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let p : K.space := ⟨v, K.vertices_subset_space v.property⟩
  let e : K.space ≃ₜ Qk (1 : ℝ) := H.trans (AddCircle.homeomorphCircle one_ne_zero).symm
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (e p)
  let Q := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (a - 1 / 2)
  have haQ : a ∈ Q.source := by
    change a - 1 / 2 < a ∧ a < a - 1 / 2 + 1
    constructor <;> linarith
  apply K.aaO6 hK v (e.transOpenPartialHomeomorph Q.symm)
  change e p ∈ Q.target
  rw [← ha]
  exact Q.map_source haQ
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaGx
    {X : Type*} [Qc X] [T2Space X]
    {S N T V : Set X} (hS : IsClosed S) (hN : IsClosed N) (hT : IsClosed T)
    (Q : Qd X V3) (hTQ : T ⊆ Q.source)
    (G : SimplicialComplex ℝ V3) (hG : G.faces.Finite)
    (hGs : G.space = Q '' (S ∩ T))
    (hV : IsOpen V) (hNV : N ∩ T ⊆ V)
    (hagree : ∀ x ∈ V, x ∈ N ↔ x ∈ S) :
    ∃ (H : SimplicialComplex ℝ V3) (hHG : H ≤ G), H.faces.Finite ∧
      H.space = Q '' (N ∩ T) ∧
      ∀ v : H.vertices,
        (H.lJ.pZ.neighborSet v).ncard =
          (G.lJ.pZ.neighborSet ⟨v.val,hHG v.property⟩).ncard := by
  classical
  have hsub : N ∩ T ⊆ S ∩ T := fun x hx => ⟨(hagree x (hNV hx)).mp hx.1,hx.2⟩
  have hrest : IsClosed ((S ∩ T) \ N) := by
    have heq : (S ∩ T) \ N = (S ∩ T) \ V := by
      ext x
      constructor
      · intro hx
        exact ⟨hx.1,fun hv => hx.2 ((hagree x hv).mpr hx.1.1)⟩
      · intro hx
        exact ⟨hx.1,fun hn => hx.2 (hNV ⟨hn,hx.1.2⟩)⟩
    rw [heq]
    exact (hS.inter hT).sdiff hV
  have hGT : G.space ⊆ Q.target := by
    rw [hGs]
    rintro _ ⟨x,hx,rfl⟩
    exact Q.map_source (hTQ hx.2)
  have a5u : Q.symm '' G.space = S ∩ T := by
    rw [hGs]
    exact Q.symm_image_image_of_subset_source (inter_subset_right.trans hTQ)
  have hcover : Q.symm '' G.space ⊆ N ∪ ((S ∩ T) \ N) := by
    rw [a5u]
    intro x hx
    by_cases hn : x ∈ N
    · exact Or.inl hn
    · exact Or.inr ⟨hx,hn⟩
  obtain ⟨H,hHG,hH,hHs,_,hdegree⟩ := G.mIT
    hG Q.symm (Q.symm.continuousOn.mono hGT) hN hrest
      (disjoint_left.mpr (fun _ hn hx => hx.2 hn)) hcover
  refine ⟨H,hHG,hH,?_,hdegree⟩
  rw [hHs,hGs]
  ext z
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hn⟩
    have hn' : x ∈ N := by simpa only [mem_preimage,Q.left_inv (hTQ hx.2)] using hn
    exact ⟨x,⟨hn',hx.2⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hsub hx,rfl⟩,by
      simpa only [mem_preimage,Q.left_inv (hTQ hx.2)] using hx.1⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace OpenPartialHomeomorph
theorem rnC
    {M E ι : Type*} [Qc M]
    [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    (e : ι → Qd M E)
    (p : ℝ) [Fact (0 < p)] (q : M → Qk p)
    {a b theta d : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (lX : theta = a ∨ theta = b) (hd : (d : Qk p) = (theta : Qk p))
    (ell : E →ᴬ[ℝ] ℝ) (v : E) (H : Qd M E)
    (hv : ell.contLinear v = 1) {x : M} (hx : x ∈ H.source)
    (hzero : ell (H x) = 0)
    (hH : ∀ i, (e i).symm.trans H ∈ jz E)
    (hq : ∀ y ∈ H.source, q y = ((ell (H y) + d : ℝ) : Qk p)) :
    ∃ (eMA : E →ᴬ[ℝ] ℝ) (v' : E) (G : Qd M E),
      eMA.contLinear v' = 1 ∧ x ∈ G.source ∧ eMA (G x) = 0 ∧
      (∀ i, (e i).symm.trans G ∈ jz E) ∧
      ∀ y ∈ G.source,
        y ∈ q ⁻¹' AddCircle.nV p a b ↔ 0 ≤ eMA (G y) := by
  let m := min a (min (p - b) (b - a))
  let eta := m / 2
  have hm : 0 < m := lt_min ha (lt_min (sub_pos.mpr hb) (sub_pos.mpr hab))
  have jh : 0 < eta := half_pos hm
  have dEX : eta < m := half_lt_self hm
  have hea : eta < a := dEX.trans_le (min_le_left _ _)
  have heb : eta < p - b :=
    dEX.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have rny : eta < b - a :=
    dEX.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let W : Set E := ell ⁻¹' Ioo (-eta) eta
  have hW : IsOpen W := isOpen_Ioo.preimage ell.continuous
  let I := OpenPartialHomeomorph.ofSet W hW
  let G := H.trans I
  have hxG : x ∈ G.source := by
    refine ⟨hx, ?_⟩
    change ell (H x) ∈ Ioo (-eta) eta
    rw [hzero]
    exact ⟨neg_neg_of_pos jh, jh⟩
  have hI : I ∈ jz E :=
    ⟨adV (ContinuousAffineMap.id ℝ E) hW,
      adV (ContinuousAffineMap.id ℝ E) hW⟩
  have hG (i : ι) : (e i).symm.trans G ∈ jz E := by
    simpa only [G, OpenPartialHomeomorph.trans_assoc] using
      (jz E).trans (hH i) hI
  have hqG (y : M) (hy : y ∈ G.source) :
      q y = ((ell (G y) + theta : ℝ) : Qk p) := by
    change q y = ((ell (H y) + theta : ℝ) : Qk p)
    rw [hq y hy.1, AddCircle.coe_add, hd, ← AddCircle.coe_add]
  have hrep (y : M) (hy : y ∈ G.source) :
      ell (G y) + theta ∈ Ico (0 : ℝ) p := by
    have hyW : ell (G y) ∈ Ioo (-eta) eta := hy.2
    rcases lX with rfl | rfl
    · constructor <;> linarith [hyW.1, hyW.2]
    · constructor <;> linarith [hyW.1, hyW.2]
  rcases lX with rfl | rfl
  · refine ⟨ell, v, G, hv, hxG, hzero, hG, ?_⟩
    intro y hy
    change q y ∈ AddCircle.nV p theta b ↔ 0 ≤ ell (G y)
    rw [hqG y hy, AddCircle.dve p ha.le hb (hrep y hy)]
    have hyW : ell (G y) ∈ Ioo (-eta) eta := hy.2
    constructor
    · intro h
      linarith [h.1]
    · intro h
      exact ⟨by linarith, by linarith [hyW.2]⟩
  · refine ⟨-ell, -v, G, ?_, hxG, ?_, hG, ?_⟩
    · change -(ell.contLinear (-v)) = 1
      rw [map_neg, neg_neg, hv]
    · change -ell (H x) = 0
      rw [hzero, neg_zero]
    · intro y hy
      change q y ∈ AddCircle.nV p a theta ↔ 0 ≤ -ell (G y)
      rw [hqG y hy, AddCircle.dve p ha.le hb (hrep y hy)]
      have hyW : ell (G y) ∈ Ioo (-eta) eta := hy.2
      constructor
      · intro h
        linarith [h.2]
      · intro h
        exact ⟨by linarith [hyW.1], by linarith⟩
end OpenPartialHomeomorph
end
section
open Set Geometry
namespace PoincareMT.aY.acr
theorem m7W
    {X E ι : Type*} [Qc X]
    [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    (e : ι → Qd X E) (T : Qd X E)
    (hT : ∀ i, (e i).symm.trans T ∈ jz E)
    {U : Set X} (hU : IsOpen U) :
    ∃ G : Qd X E,
      G.source = T.source ∩ U ∧ (∀ x, G x = T x) ∧
      ∀ i, (e i).symm.trans G ∈ jz E := by
  let W := T.target ∩ T.symm ⁻¹' U
  have hW : IsOpen W :=
    T.symm.continuousOn.isOpen_inter_preimage T.open_target hU
  let I := OpenPartialHomeomorph.ofSet W hW
  let G := T.trans I
  have hI : I ∈ jz E :=
    ⟨adV (ContinuousAffineMap.id ℝ E) hW,
      adV (ContinuousAffineMap.id ℝ E) hW⟩
  refine ⟨G, ?_, fun _ => rfl, ?_⟩
  · ext x
    change (x ∈ T.source ∧ T x ∈ T.target ∧ T.symm (T x) ∈ U) ↔
      x ∈ T.source ∧ x ∈ U
    constructor
    · rintro ⟨hx, _, hxu⟩
      exact ⟨hx, by simpa only [T.left_inv hx] using hxu⟩
    · rintro ⟨hx, hxu⟩
      exact ⟨hx, T.mapsTo hx, by simpa only [T.left_inv hx] using hxu⟩
  · intro i
    simpa only [G, OpenPartialHomeomorph.trans_assoc] using
      (jz E).trans (hT i) hI
end PoincareMT.aY.acr
end
section
open Set
namespace PreAbstractSimplicialComplex.aAa
variable {ι : Type*} [Fintype ι] {A : Qh ι}
noncomputable def cxl (c : A.aAa)
    {x y : A.asf} (p : Path.Homotopic.Quotient x y) : ZMod 2 :=
  Quotient.lift c.bpy (fun _ _ h => c.aaAc h) p
@[simp] theorem ro1 (c : A.aAa)
    {x y : A.asf} (p : Path x y) :
    c.cxl (Path.Homotopic.Quotient.mk p) = c.bpy p := rfl
@[simp] theorem ro2 (c : A.aAa) (x : A.asf) :
    c.cxl (Path.Homotopic.Quotient.refl x) = 0 := c.aaAb x
theorem kpt (c : A.aAa)
    {x y z : A.asf} (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) :
    c.cxl (p.trans q) = c.cxl p + c.cxl q := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    induction q using Path.Homotopic.Quotient.ind with
    | mk q => exact c.mHX p q
noncomputable def kps (c : A.aAa) (x : A.asf) :
    Qs A.asf x →* Multiplicative (ZMod 2) where
  toFun p := Multiplicative.ofAdd (c.cxl p)
  map_one' := congrArg Multiplicative.ofAdd (c.ro2 x)
  map_mul' p q := by
    change c.cxl (q.trans p) = c.cxl p + c.cxl q
    rw [c.kpt, add_comm]
theorem abYm (c : A.aAa)
    {x y : A.asf} (p : Path x y) (i : ι)
    (hp : ∀ t, p t ∈ A.bEf i) :
    c.bpy p = c.value i (c.bundle.indexAt y) - c.value i (c.bundle.indexAt x) := by
  have hx : x ∈ A.bEf i := by simpa using hp 0
  have hy : y ∈ A.bEf i := by simpa using hp 1
  let P : Path (⟨x, hx⟩ : A.bEf i) ⟨y, hy⟩ :=
    ⟨⟨fun t => ⟨p t, hp t⟩, p.continuous.subtype_mk _⟩,
      Subtype.ext p.source, Subtype.ext p.target⟩
  have h := c.dXV p (P.map (c.sheet i 0).continuous) (fun _ => rfl)
  change c.bpy p = (0 + c.value i (c.bundle.indexAt y)) -
    (0 + c.value i (c.bundle.indexAt x)) at h
  simpa only [zero_add] using h
end PreAbstractSimplicialComplex.aAa
namespace PreAbstractSimplicialComplex.afK
variable {ι : Type*} [Fintype ι] (A : Qh ι)
omit [Fintype ι] in
theorem ro3 (z w : Edge A → ZMod 2) (i j : ι) :
    b3u A (z + w) i j = b3u A z i j + b3u A w i j := by
  classical
  unfold b3u
  split_ifs <;> simp
theorem ro4
    (z w : LinearMap.ker (ak5 A))
    {x y : A.asf} (p : Path.Homotopic.Quotient x y) :
    (ci9 A (z + w) (z + w).property).cxl p =
      (ci9 A z z.property).cxl p +
        (ci9 A w w.property).cxl p := by
  refine Path.kpu A.bEf
    A.gUD (Set.iUnion_eq_univ_iff.mpr A.f9d)
    (fun {_ _} q =>
      (ci9 A (z + w) (z + w).property).cxl q =
        (ci9 A z z.property).cxl q +
          (ci9 A w w.property).cxl q) ?_ ?_ ?_ p
  · intro a
    simp
  · intro a b c p q hp hq
    simp only [aAa.kpt, hp, hq]
    abel
  · intro a b p i hp
    simp only [aAa.ro1,
      aAa.abYm _ p i hp]
    change b3u A ((z : Edge A → ZMod 2) + w) i _ -
        b3u A ((z : Edge A → ZMod 2) + w) i _ =
      (b3u A z i _ - b3u A z i _) +
        (b3u A w i _ - b3u A w i _)
    rw [ro3, ro3]
    dsimp only [aAa.bundle]
    abel
noncomputable def m8Y
    {x y : A.asf} (p : Path.Homotopic.Quotient x y) :
    LinearMap.ker (ak5 A) →ₗ[ZMod 2] ZMod 2 where
  toFun z := (ci9 A z z.property).cxl p
  map_add' z w := ro4 A z w p
  map_smul' a z := by
    have hzero : (ci9 A 0 (LinearMap.map_zero _)).cxl p = 0 := by
      have h := ro4 A 0 0 p
      simpa only [Submodule.coe_zero, zero_add, CharTwo.add_self_eq_zero] using h
    have ha : a = 0 ∨ a = 1 := by
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases ha with rfl | rfl
    · simpa only [zero_smul, RingHom.id_apply, Submodule.coe_zero] using hzero
    · simp only [one_smul, RingHom.id_apply]
end PreAbstractSimplicialComplex.afK
end
section
open Set
namespace Geometry.SimplicialComplex
theorem abZ0
    {E X Y : Type*} [Qa E] [Qb ℝ E]
    [Qc X] [Qc Y] [T1Space Y]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {S : Set X} (HB : K.space ≃ₜ S) (q : C(X, Y))
    {D : Set Y} (hD : D.Finite) (hS : S = q ⁻¹' D)
    (b : E → X) (hb : ∀ x : K.space, b x = (HB x : X))
    {v : Y} (hv : v ∈ D) :
    ∃ (J : SimplicialComplex ℝ E) (H : J.space ≃ₜ (q ⁻¹' {v} : Set X)),
      J.faces.Finite ∧ J ≤ K ∧
      J.space = K.space ∩ (fun x => q (b x)) ⁻¹' {v} ∧
      (∀ x : J.space, (H x : X) = b x) ∧
      IsClopen {x : K.space | q (b x) = v} := by
  classical
  let label : E → Y := fun x => q (b x)
  have csB : Qi (fun x : K.space => b x) :=
    (continuous_subtype_val.comp HB.continuous).congr (fun x => (hb x).symm)
  have agN : ContinuousOn label K.space :=
    continuousOn_iff_continuous_domRestrict.mpr (q.continuous.comp csB)
  have ae0 : MapsTo label K.space D := by
    intro x hx
    change q (b x) ∈ D
    rw [hb ⟨x, hx⟩]
    exact hS.subset (HB ⟨x, hx⟩).property
  let J := K.ayT {x | label x = v}
  have hJ : J.faces.Finite := K.bUR _ hK
  have hJL : J ≤ K := K.ciX _
  have hJs : J.space = K.space ∩ label ⁻¹' {v} :=
    K.i0d agN hD ae0 v
  have hJK : J.space ⊆ K.space := SimplicialComplex.zV hJL
  let i : J.space → K.space := Set.inclusion hJK
  have hi : Topology.IsEmbedding i := Topology.IsEmbedding.inclusion hJK
  let t : J.space → X := fun x => (HB (i x) : X)
  have ht : Topology.IsEmbedding t :=
    Topology.IsEmbedding.subtypeVal.comp (HB.isEmbedding.comp hi)
  have rpK (x : J.space) : t x ∈ q ⁻¹' {v} := by
    change q (HB (i x)) = v
    rw [← hb (i x)]
    exact (hJs.subset x.property).2
  let f : J.space → (q ⁻¹' {v} : Set X) := fun x => ⟨t x, rpK x⟩
  have hf : Topology.IsEmbedding f := ht.codRestrict _ rpK
  have hsurj : Function.Surjective f := by
    intro y
    have hyS : (y : X) ∈ S := by
      rw [hS]
      change q (y : X) ∈ D
      rw [show q (y : X) = v from y.property]
      exact hv
    let x : K.space := HB.symm ⟨y, hyS⟩
    have hHx : HB x = ⟨y, hyS⟩ := HB.apply_symm_apply ⟨y, hyS⟩
    have hxb : b x = (y : X) :=
      (hb x).trans (congrArg (Subtype.val : S → X) hHx)
    have hxJ : (x : E) ∈ J.space := by
      apply hJs.symm.subset
      refine ⟨x.property, ?_⟩
      change q (b x) = v
      rw [hxb]
      exact y.property
    refine ⟨⟨x, hxJ⟩, ?_⟩
    apply Subtype.ext
    change (HB (i ⟨x, hxJ⟩) : X) = (y : X)
    have hix : i ⟨x, hxJ⟩ = x := Subtype.ext rfl
    rw [hix]
    exact congrArg (Subtype.val : S → X) hHx
  let H : J.space ≃ₜ (q ⁻¹' {v} : Set X) := hf.toHomeomorphOfSurjective hsurj
  refine ⟨J, H, hJ, hJL, hJs, ?_, K.abZ1 agN hD ae0 v⟩
  intro x
  change t x = b x
  exact (hb (i x)).symm
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY.bh9
theorem acsL
    {D X κ : Type*} [Qa D] [Qb ℝ D]
    [Qc X] [Finite κ]
    (K : SimplicialComplex ℝ D) (hK : K.faces.Finite)
    {g : D → X} (hg : ContinuousOn g K.space)
    (A U : κ → Set X) (hA : ∀ i, IsClosed (A i))
    (hU : ∀ i, IsOpen (U i)) (hAU : ∀ i, A i ⊆ U i)
    (hdis : Pairwise (fun i j => Disjoint (U i) (U j))) :
    ∃ J : SimplicialComplex ℝ D, J.faces.Finite ∧ J.aqi K ∧
      ∀ i s, s ∈ J.faces → (g '' convexHull ℝ (s : Set D) ∩ A i).Nonempty →
        ∀ t ∈ J.faces, s ⊆ t → MapsTo g (convexHull ℝ (t : Set D)) (U i) := by
  classical
  let W : Option κ → Set K.space
    | none => (fun x => g x) ⁻¹' (⋃ i, A i)ᶜ
    | some i => (fun x => g x) ⁻¹' U i
  have hW : ∀ i, IsOpen (W i) := by
    intro i
    cases i with
    | none => exact (isClosed_iUnion_of_finite hA).isOpen_compl.preimage hg.domRestrict
    | some i => exact (hU i).preimage hg.domRestrict
  have hcover : ∀ x : K.space, ∃ i, x ∈ W i := by
    intro x
    by_cases hx : g x ∈ ⋃ i, A i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨some i, hAU i hi⟩
    · exact ⟨none, hx⟩
  obtain ⟨J, hJ, hJK, ac6⟩ := K.fv8 hK W hW hcover
  refine ⟨J, hJ, hJK, ?_⟩
  intro i s hs nZ
  obtain ⟨y, ⟨x, hxs, rfl⟩, hxA⟩ := nZ
  obtain ⟨p, hp⟩ := J.nonempty_of_mem_faces hs
  have aEF (t : Finset D) (ht : t ∈ J.faces) (hst : s ⊆ t) :
      convexHull ℝ (t : Set D) ⊆ (J.ags {p}).space := by
    apply (J.ags {p}).convexHull_subset_space
    refine ⟨ht, ?_⟩
    simpa only [Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr (hst hp))] using ht
  obtain ⟨j, hj⟩ := ac6 p (J.ala hs hp)
  have hxK : x ∈ K.space := hJK.aaN.subset (J.convexHull_subset_space hs hxs)
  have hxW := hj ⟨x, hxK⟩ (aEF s hs (Subset.refl _) hxs)
  cases j with
  | none => exact False.elim (hxW (mem_iUnion.mpr ⟨i, hxA⟩))
  | some j =>
    have hji : j = i := by
      by_contra hn
      exact disjoint_left.mp (hdis hn) hxW (hAU i hxA)
    subst j
    intro t ht hst z hz
    have hzK : z ∈ K.space := hJK.aaN.subset (J.convexHull_subset_space ht hz)
    exact hj ⟨z, hzK⟩ (aEF t ht hst hz)
end PoincareMT.aY.bh9
end
section
open Set Geometry
namespace PoincareMT.aY
structure aes
    {X ι : Type*} [Qc X]
    (e : ι → Qd X (Fin 3 → ℝ))
    (S T : Set X) (y : X) (boundary : Bool) where
  chart : Qd X (Fin 3 → ℝ)
  coordinates : Qd (Fin 3 → ℝ) ((ℝ × ℝ) × ℝ)
  compatible : ∀ i, (e i).symm.trans chart ∈ jz (Fin 3 → ℝ)
  a3y : y ∈ chart.source
  bnt : chart y ∈ coordinates.source
  center_zero : coordinates (chart y) = 0
  ayI : coordinates.source ⊆ chart.target
  bwO : k7 coordinates coordinates.source
  bQR : k7 coordinates.symm coordinates.target
  bnu : ∀ z ∈ coordinates.source, chart.symm z ∈ S ↔
    (coordinates z).2 = 0 ∧ (boundary = true → 0 ≤ (coordinates z).1.2)
  bpz : ∀ z ∈ coordinates.source, chart.symm z ∈ T ↔
    (coordinates z).1.1 = 0 ∧ (boundary = true → 0 ≤ (coordinates z).1.2)
def aes.mKk
    {X ι : Type*} [Qc X]
    {e : ι → Qd X (Fin 3 → ℝ)} {S T : Set X} {y : X}
    (B : Qd X (Fin 3 → ℝ))
    (H : Qd (Fin 3 → ℝ) ((ℝ × ℝ) × ℝ))
    (hB : ∀ i, (e i).symm.trans B ∈ jz (Fin 3 → ℝ))
    (hyB : y ∈ B.source) (hyH : B y ∈ H.source) (hzero : H (B y) = 0)
    (hsource : H.source ⊆ B.target)
    (hPL : k7 H H.source)
    (hInv : k7 H.symm H.target)
    (hS : ∀ z ∈ H.source, B.symm z ∈ S ↔ (H z).2 = 0)
    (hT : ∀ z ∈ H.source, B.symm z ∈ T ↔ (H z).1.1 = 0) :
    aes e S T y false where
  chart := B
  coordinates := H
  compatible := hB
  a3y := hyB
  bnt := hyH
  center_zero := hzero
  ayI := hsource
  bwO := hPL
  bQR := hInv
  bnu := by simpa using hS
  bpz := by simpa using hT
end PoincareMT.aY
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem m1A
    (K : SimplicialComplex ℝ E) [Fintype K.faces] {s : Finset E} {x : E}
    (hx : x ∈ (K.m6 s).space) :
    ∃ t ∈ K.faces, s ⊆ t ∧ x ∈ convexHull ℝ (t : Set E) := by
  classical
  obtain ⟨f, hf, hxf⟩ := mem_space_iff.mp hx
  obtain ⟨a, ha, hchain, hfa⟩ := (K.dhs f).mp hf.1
  obtain ⟨m, hm, hmax⟩ := Finset.exists_maximal ha
  have him (i : K.faces) (hi : i ∈ a) : i.val ⊆ m.val := by
    rcases hchain i hi m hm with h | h
    · exact h
    · exact hmax hi h
  have aWL : m.val.centroid ℝ id ∈ f :=
    hfa.symm ▸ Finset.mem_image.mpr ⟨m, hm, rfl⟩
  obtain ⟨u, hu, hsu, hum⟩ := hf.2 _ aWL
  have m4c : (⟨u, hu⟩ : K.faces) = m := K.aGt hum
  have hum' : u = m.val := congrArg Subtype.val m4c
  refine ⟨m.val, m.property, hum' ▸ hsu, ?_⟩
  apply convexHull_min _ (convex_convexHull ℝ _) hxf
  intro y hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hfa ▸ hy)
  exact convexHull_mono (him i hi)
    (i.val.centroid_mem_convexHull (K.nonempty_of_mem_faces i.property))
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem fsQ
    (K : SimplicialComplex ℝ E) (hint : interior K.space = ∅)
    {s : Finset E} (hs : s ∈ K.faces) : s.card ≤ Module.finrank ℝ E := by
  have hle : s.card ≤ Module.finrank ℝ E + 1 := by
    simpa only [Fintype.card_coe] using
      (K.indep hs).card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  by_contra hnot
  have hcard : s.card = Module.finrank ℝ E + 1 := by omega
  let b := (K.indep hs).bY5 hcard
  have hnonempty : (interior (convexHull ℝ (s : Set E))).Nonempty := by
    apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
    simpa [b] using b.tot
  obtain ⟨x, hx⟩ := hnonempty
  exact Set.notMem_empty x (hint ▸ interior_mono (K.convexHull_subset_space hs) hx)
theorem n9.mPP
    {F : Type*} [Qa F] [Qb ℝ F]
    [FiniteDimensional ℝ F] {K : SimplicialComplex ℝ E} {f : E → F}
    (hf : K.n9 f) (hi : InjOn f K.space)
    (hint : interior (f '' K.space) = ∅)
    {s : Finset E} (hs : s ∈ K.faces) : s.card ≤ Module.finrank ℝ F := by
  classical
  let L := hf.afc hi
  have hsL : s.image f ∈ L.faces :=
    (hf.aNm hi (K.subset_space hs)).mpr hs
  have fdv : interior L.space = ∅ := by
    rw [hf.akX]
    exact hint
  have hcard := L.fsQ fdv hsL
  have himage : (s.image f).card = s.card :=
    Finset.card_image_iff.mpr (hi.mono (K.subset_space hs))
  simpa only [himage] using hcard
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY.ash
variable {E : Type*} [Qa E] [Qb ℝ E]
  (K : SimplicialComplex ℝ E)
abbrev Triangle := {s : Finset E // s ∈ K.faces ∧ s.card = 3}
end PoincareMT.aY.ash
end
section
open Set
namespace Poincare.Topology
theorem IsCompact.acbx
    {E : Type*} [Qa E] [Qb ℝ E] [Nontrivial E]
    {K V : Set E} (hK : Qj K) (hne : (interior K).Nonempty)
    (hV : V.Finite) (hdim : 1 < Module.rank ℝ E) :
    ∃ x ∈ frontier K, x ∉ V := by
  classical
  by_contra h
  have cW : frontier K ⊆ V := by
    intro x hx
    by_contra hxV
    exact h ⟨x, hx, hxV⟩
  obtain ⟨x, hx⟩ := hne
  have acbK : (interior K).Infinite :=
    infinite_of_mem_nhds x (isOpen_interior.mem_nhds hx)
  obtain ⟨y, hy, hyV⟩ := Set.not_subset.mp
    (show ¬ interior K ⊆ V from fun hsub => acbK (hV.subset hsub))
  have hconn : IsConnected Vᶜ := hV.countable.isConnected_compl_of_one_lt_rank hdim
  have hdis : Disjoint (frontier (interior K)) Vᶜ :=
    Set.disjoint_left.mpr (fun _ hx hy => hy (cW (frontier_interior_subset hx)))
  have hsub : Vᶜ ⊆ interior K := hconn.isPreconnected.aTT
    isOpen_interior hdis ⟨y, hyV, hy⟩
  have hcover : K ∪ V = univ := by
    apply Set.eq_univ_of_forall
    intro z
    by_cases hz : z ∈ V
    · exact Or.inr hz
    · exact Or.inl (interior_subset (hsub hz))
  exact NoncompactSpace.noncompact_univ (hcover ▸ hK.union hV.isCompact)
end Poincare.Topology
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M38
noncomputable def aaia {A B C D : l5.{u}}
    (S : a66 A B C)
    (e : Qg (𝓡 3) (𝓡 3) C.carrier D.carrier ∞) :
    a66 A B D where
  aP1 := S.aP1
  aYi := S.aYi
  ayh := e '' S.ayh
  aGn := e '' S.aGn
  bC6 := e.toHomeomorph.isOpenMap _ S.bC6
  bAM := e.toHomeomorph.isOpenMap _ S.bAM
  bet := cDF S.bet (mBq e S.ayh)
  bbe := cDF S.bbe (mBq e S.aGn)
  b2H := (Set.disjoint_image_iff e.injective).mpr S.b2H
  bMX := S.bMX
  collar := e ∘ S.collar
  bYe := S.bYe ∘ e.symm
  b7j := e.contMDiff.comp_contMDiffOn S.b7j
  b7k := S.b7k.comp e.symm.contMDiff.contMDiffOn (by
    rintro q ⟨z, hz, rfl⟩
    change e.symm (e (S.collar z)) ∈ S.collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)
    rw [e.symm_apply_apply]
    exact Set.mem_image_of_mem S.collar hz)
  cC8 := by
    intro z hz
    change S.bYe (e.symm (e (S.collar z))) = z
    rw [e.symm_apply_apply]
    exact S.cC8 hz
  drP := by
    rintro q ⟨z, hz, rfl⟩
    change e (S.collar (S.bYe (e.symm (e (S.collar z))))) = e (S.collar z)
    rw [e.symm_apply_apply, S.drP (Set.mem_image_of_mem _ hz)]
  bMk := by
    rw [Set.image_comp]
    exact e.toHomeomorph.isOpenMap _ S.bMk
  cKM := fun z s hs => congrArg e (S.cKM z s hs)
  deS := fun z s hs => congrArg e (S.deS z s hs)
  b2I := by
    rw [Set.image_comp, ← Set.image_union]
    exact (Set.disjoint_image_iff e.injective).mpr S.b2I
  cover := by
    rw [Set.image_comp, ← Set.image_union, ← Set.image_union, S.cover]
    exact Set.image_univ_of_surjective e.surjective
theorem aaib {A B C : l5.{u}}
    (h : bhQ A B)
    (e : Qg (𝓡 3) (𝓡 3) B.carrier C.carrier ∞) :
    bhQ A C := by
  obtain ⟨D, E, hU, ⟨S⟩⟩ := h
  exact ⟨D, E, hU, ⟨aaia S e⟩⟩
theorem eZC {n : ℕ} {pieces : Fin n → l5.{u}}
    {A B : l5.{u}}
    (S : aAG pieces A)
    (e : Qg (𝓡 3) (𝓡 3) A.carrier B.carrier ∞) :
    Nonempty (aAG pieces B) := by
  obtain ⟨I, U, h⟩ := S
  rcases h.cases_tail with he | ⟨C, hprefix, hlast⟩
  · subst A
    exact ⟨⟨B, qIO U e, Relation.ReflTransGen.refl⟩⟩
  · exact ⟨⟨I, U, hprefix.tail (aaib hlast e)⟩⟩
noncomputable def aadv {A A' B : l5.{u}}
    (C : a8b A B)
    (e : Qg (𝓡 3) (𝓡 3) A.carrier A'.carrier ∞) :
    a8b A' B where
  a4D := C.a4D
  piece := C.piece
  dQu := C.dQu
  dGD := C.dGD
  kind := C.kind
  bA8 := C.bA8
  awG := C.awG
  c3e := C.c3e
  ede := C.ede
  fqy := C.fqy
  bundles := C.bundles
  fqz := C.fqz
  reconstruction := Classical.choice (eZC C.reconstruction e)
end PoincareMT.M38
end
section
open Set Topology Filter
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {A : l5.{u}}
def gQo (B C : ahm A) : Set cZ :=
  Metric.ball 0 2 ∩ B.map ⁻¹' (C.map '' Metric.ball 0 2)
noncomputable def b7x (B C : ahm A) :
    cZ → cZ := C.inverse ∘ B.map
theorem f5n (B C : ahm A) :
    IsOpen (gQo B C) :=
  B.agA.continuousOn.isOpen_inter_preimage Metric.isOpen_ball (c4i C)
theorem gQp (B C : ahm A) :
    Qm ℝ ∞ (b7x B C) (gQo B C) := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact C.yF.comp (B.agA.mono Set.inter_subset_left) (fun _ hx => hx.2)
theorem qJy (B C : ahm A)
    {x : cZ} (hx : x ∈ gQo B C) :
    b7x C B (b7x B C x) = x := by
  change B.inverse (C.map (C.inverse (B.map x))) = x
  rw [C.z7 hx.2, B.tA hx.1]
theorem f5o (B C : ahm A)
    (hcenter : B.map 0 = C.map 0) :
    (0 : cZ) ∈ gQo B C := by
  refine ⟨by simp, ?_⟩
  change B.map 0 ∈ C.map '' Metric.ball 0 2
  rw [hcenter]
  exact Set.mem_image_of_mem C.map (by simp)
theorem mBN (B C : ahm A)
    (hcenter : B.map 0 = C.map 0) : b7x B C 0 = 0 := by
  change C.inverse (B.map 0) = 0
  rw [hcenter, C.tA (by simp)]
theorem mBO (B C : ahm A)
    (hcenter : B.map 0 = C.map 0) :
    (fderiv ℝ (b7x C B) 0).comp
        (fderiv ℝ (b7x B C) 0) =
      ContinuousLinearMap.id ℝ cZ := by
  have hf := ((gQp B C).contDiffAt
    ((f5n B C).mem_nhds
      (f5o B C hcenter))).differentiableAt (by simp)
  have hg := ((gQp C B).contDiffAt
    ((f5n C B).mem_nhds
      (f5o C B hcenter.symm))).differentiableAt (by simp)
  have hg' : HasFDerivAt (b7x C B)
      (fderiv ℝ (b7x C B) 0) (b7x B C 0) := by
    rw [mBN B C hcenter]
    exact hg.hasFDerivAt
  have heq : b7x C B ∘ b7x B C =ᶠ[𝓝 0] id := by
    filter_upwards [(f5n B C).mem_nhds
      (f5o B C hcenter)] with x hx
    exact qJy B C hx
  exact (hg'.comp 0 hf.hasFDerivAt).unique
    ((hasFDerivAt_id (𝕜 := ℝ) 0).congr_of_eventuallyEq heq)
noncomputable def f5p (B C : ahm A)
    (hcenter : B.map 0 = C.map 0) : cZ ≃L[ℝ] cZ :=
  ContinuousLinearEquiv.equivOfInverse' (fderiv ℝ (b7x B C) 0)
    (fderiv ℝ (b7x C B) 0)
    (mBO C B hcenter.symm)
    (mBO B C hcenter)
theorem aagl (B C : ahm A)
    (hcenter : B.map 0 = C.map 0) :
    (f5p B C hcenter : cZ →L[ℝ] cZ) =
      fderiv ℝ (b7x B C) 0 := rfl
theorem aagm (B C : ahm A)
    (hcenter : B.map 0 = C.map 0) :
    fderiv ℝ (fun x => f5p B C hcenter
      (b7x C B x)) 0 = ContinuousLinearMap.id ℝ cZ := by
  have hg := ((gQp C B).contDiffAt
    ((f5n C B).mem_nhds
      (f5o C B hcenter.symm))).differentiableAt (by simp)
  have hd := (f5p B C hcenter).hasFDerivAt.comp 0 hg.hasFDerivAt
  calc
    _ = (f5p B C hcenter :
        cZ →L[ℝ] cZ).comp
        (fderiv ℝ (b7x C B) 0) := hd.fderiv
    _ = ContinuousLinearMap.id ℝ cZ := by
      rw [aagl]
      exact mBO C B hcenter.symm
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (e : Qg (𝓡 3) (𝓡 3) cZ cZ ∞)
  (o9 : ∀ x : cZ, 3 / 2 ≤ ‖x‖ → e x = x)
include o9
theorem mBJ (x : cZ) (hx : 3 / 2 ≤ ‖x‖) :
    e.symm x = x := by
  apply e.injective
  change e (e.symm x) = e x
  rw [e.apply_symm_apply, o9 x hx]
theorem qJq :
    Set.MapsTo e (Metric.ball 0 2) (Metric.ball 0 2) := by
  intro x hx
  have hxnorm : ‖x‖ < 2 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  change dist (e x) 0 < 2
  rw [dist_zero_right]
  by_contra! hbound
  have hfix : e (e x) = e x := o9 (e x) (by linarith)
  have heq : e x = x := e.injective hfix
  rw [heq] at hbound
  exact (not_le_of_gt hxnorm) hbound
variable {A : l5.{u}} (B : ahm A)
theorem qJr :
    Function.LeftInverse (cDO B e.symm) (cDO B e) := by
  intro x
  by_cases hx : x ∈ B.map '' Metric.ball 0 2
  · have hm := qJq e o9 (cUV B hx)
    rw [dHw B e hx,
      dHw B e.symm (Set.mem_image_of_mem B.map hm),
      B.tA hm, e.symm_apply_apply, B.z7 hx]
  · rw [eBh B e hx,
      eBh B e.symm hx]
theorem aaf6 :
    Function.LeftInverse (cDO B e) (cDO B e.symm) := by
  exact qJr e.symm (mBJ e o9) B
theorem qJs :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (cDO B e) := by
  apply contMDiffOn_univ.mp
  exact mBK B e (S := Metric.ball 0 2) Metric.isOpen_ball
    e.contDiff.contDiffOn (qJq e o9) o9 Set.univ
    (fun _ _ hx => cUV B hx)
noncomputable def fsf :
    Qg (𝓡 3) (𝓡 3) A.carrier A.carrier ∞ where
  toFun := cDO B e
  invFun := cDO B e.symm
  left_inv := qJr e o9 B
  right_inv := aaf6 e o9 B
  contMDiff_toFun := qJs e o9 B
  contMDiff_invFun := qJs e.symm
    (mBJ e o9) B
theorem aaf7 (x : A.carrier) :
    fsf e o9 B x = cDO B e x := rfl
theorem qJt {x : cZ}
    (hx : x ∈ Metric.ball 0 2) :
    fsf e o9 B (B.map x) = B.map (e x) := by
  rw [aaf7,
    dHw B e (Set.mem_image_of_mem B.map hx), B.tA hx]
theorem qHx {x : A.carrier}
    (hx : x ∉ B.map '' Metric.closedBall 0 (3 / 2)) :
    fsf e o9 B x = x :=
  mBL B e o9 hx
theorem aaf8 {x : A.carrier}
    (hx : x ∉ B.map '' Metric.closedBall 0 (3 / 2)) :
    (fsf e o9 B).symm x = x :=
  mBL B e.symm
    (mBJ e o9) hx
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
theorem mBP {x : cZ}
    (hx : 1 < ‖x‖) (j4 : ‖x‖ < 2) : cUR x ∈ Metric.ball 0 2 := by
  rw [Metric.mem_ball, dist_zero_right, qIT hx]
  calc
    aFY ‖x‖ < aFY 2 :=
      aFY.strictMono j4
    _ = 2 := mBr 2 (by norm_num)
theorem mBQ {x : cZ}
    (hx : 0 < ‖x‖) (j4 : ‖x‖ < 2) : dHB x ∈ Metric.ball 0 2 := by
  rw [Metric.mem_ball, dist_zero_right, qIU hx]
  calc
    aFY.symm ‖x‖ < aFY.symm 2 :=
      aFY.symm.strictMono j4
    _ = 2 := qIQ 2 (by norm_num)
variable {A : l5.{u}} (B : ahm A)
theorem mBR {x : A.carrier}
    (hx : x ∈ B.closedBallᶜ) (hu : x ∈ B.map '' Metric.ball 0 2) :
    1 < ‖B.inverse x‖ ∧ ‖B.inverse x‖ < 2 := by
  constructor
  · exact lt_of_not_ge (fun h => hx ((gQk B hu).mpr h))
  · simpa only [Metric.mem_ball, dist_zero_right] using cUV B hu
theorem mBS {x : A.carrier}
    (hx : x ∈ ({B.map 0} : Set A.carrier)ᶜ) (hu : x ∈ B.map '' Metric.ball 0 2) :
    0 < ‖B.inverse x‖ ∧ ‖B.inverse x‖ < 2 := by
  constructor
  · apply norm_pos_iff.mpr
    intro hzero
    apply hx
    change x = B.map 0
    rw [← B.z7 hu, hzero]
  · simpa only [Metric.mem_ball, dist_zero_right] using cUV B hu
noncomputable def cUU : A.carrier → A.carrier :=
  cDO B cUR
noncomputable def c4j : A.carrier → A.carrier :=
  cDO B dHB
theorem qHR {z : cZ} (hz : z ∈ Metric.ball 0 2) :
    cUU B (B.map z) = B.map (cUR z) := by
  rw [cUU, dHw B _ (Set.mem_image_of_mem _ hz),
    B.tA hz]
theorem aagy {z : cZ} (hz : z ∈ Metric.ball 0 2) :
    c4j B (B.map z) = B.map (dHB z) := by
  rw [c4j, dHw B _ (Set.mem_image_of_mem _ hz),
    B.tA hz]
theorem qJA :
    Set.MapsTo (cUU B) B.closedBallᶜ ({B.map 0} : Set A.carrier)ᶜ := by
  intro x hx
  by_cases hu : x ∈ B.map '' Metric.ball 0 2
  · obtain ⟨hpos, j4⟩ := mBR B hx hu
    have hc := mBP hpos j4
    rw [cUU, dHw B _ hu]
    intro heq
    have jU := congrArg B.inverse (show B.map (cUR (B.inverse x)) =
      B.map 0 from heq)
    rw [B.tA hc, B.tA (by simp)] at jU
    have hn : 0 < ‖cUR (B.inverse x)‖ := by
      rw [qIT hpos]
      exact (fsh _).mpr hpos
    simp only [jU, norm_zero, lt_self_iff_false] at hn
  · rw [cUU, eBh B _ hu]
    intro heq
    exact hx (heq ▸ aagz B)
theorem qJB :
    Set.MapsTo (c4j B) ({B.map 0} : Set A.carrier)ᶜ B.closedBallᶜ := by
  intro x hx
  by_cases hu : x ∈ B.map '' Metric.ball 0 2
  · obtain ⟨hpos, j4⟩ := mBS B hx hu
    have he := mBQ hpos j4
    rw [c4j, dHw B _ hu]
    intro hclosed
    have hn := (gQk B (Set.mem_image_of_mem _ he)).mp hclosed
    rw [B.tA he, qIU hpos] at hn
    exact (not_le_of_gt (mBs hpos)) hn
  · rw [c4j, eBh B _ hu]
    exact fun hclosed => hu (cwb B hclosed)
theorem qJC :
    Set.LeftInvOn (c4j B) (cUU B) B.closedBallᶜ := by
  intro x hx
  by_cases hu : x ∈ B.map '' Metric.ball 0 2
  · obtain ⟨hpos, j4⟩ := mBR B hx hu
    calc
      c4j B (cUU B x) =
          c4j B (B.map (cUR (B.inverse x))) :=
        congrArg (c4j B) (dHw B _ hu)
      _ = B.map (dHB (cUR (B.inverse x))) :=
        aagy B (mBP hpos j4)
      _ = B.map (B.inverse x) := congrArg B.map (aae2 hpos)
      _ = x := B.z7 hu
  · rw [cUU, eBh B _ hu,
      c4j, eBh B _ hu]
theorem qJD :
    Set.LeftInvOn (cUU B) (c4j B)
      ({B.map 0} : Set A.carrier)ᶜ := by
  intro x hx
  by_cases hu : x ∈ B.map '' Metric.ball 0 2
  · obtain ⟨hpos, j4⟩ := mBS B hx hu
    calc
      cUU B (c4j B x) =
          cUU B (B.map (dHB (B.inverse x))) :=
        congrArg (cUU B) (dHw B _ hu)
      _ = B.map (cUR (dHB (B.inverse x))) :=
        qHR B (mBQ hpos j4)
      _ = B.map (B.inverse x) := congrArg B.map (aae3 hpos)
      _ = x := B.z7 hu
  · rw [c4j, eBh B _ hu,
      cUU, eBh B _ hu]
theorem aagA :
    Qn (𝓡 3) (𝓡 3) ∞ (cUU B) B.closedBallᶜ := by
  apply mBK B cUR
    (S := {z | 1 < ‖z‖ ∧ ‖z‖ < 2})
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
    (aae4.mono (fun _ h => h.1))
    (fun _ h => mBP h.1 h.2)
    (fun _ h => aae6 h)
  exact fun _ hx hu => mBR B hx hu
theorem aagB :
    Qn (𝓡 3) (𝓡 3) ∞ (c4j B) ({B.map 0} : Set A.carrier)ᶜ := by
  apply mBK B dHB
    (S := {z | 0 < ‖z‖ ∧ ‖z‖ < 2})
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
    (aae5.mono (fun _ h => h.1))
    (fun _ h => mBQ h.1 h.2)
    (fun _ h => aae7 h)
  exact fun _ hx hu => mBS B hx hu
noncomputable def aade :
    ak4 A A B.closedBallᶜ ({B.map 0} : Set A.carrier)ᶜ where
  map := cUU B
  inverse := c4j B
  aoi := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact qJA B hx
    · intro y hy
      exact ⟨c4j B y, qJB B hy,
        qJD B hy⟩
  axZ := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact qJB B hx
    · intro y hy
      exact ⟨cUU B y, qJA B hy,
        qJC B hy⟩
  tA := qJC B
  z7 := qJD B
  agA := aagA B
  yF := aagB B
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
noncomputable def dXd {A D : l5.{u}}
    (B : ahm A)
    (e : Qg (𝓡 3) (𝓡 3) A.carrier D.carrier ∞) : ahm D where
  map := e ∘ B.map
  inverse := B.inverse ∘ e.symm
  agA := e.contMDiff.comp_contMDiffOn B.agA
  yF := B.yF.comp e.symm.contMDiff.contMDiffOn (by
    rintro y ⟨x, hx, rfl⟩
    change e.symm (e (B.map x)) ∈ B.map '' Metric.ball 0 2
    rw [e.symm_apply_apply]
    exact Set.mem_image_of_mem B.map hx)
  tA := by
    intro x hx
    change B.inverse (e.symm (e (B.map x))) = x
    rw [e.symm_apply_apply, B.tA hx]
  z7 := by
    rintro y ⟨x, hx, rfl⟩
    change e (B.map (B.inverse (e.symm (e (B.map x))))) = e (B.map x)
    rw [e.symm_apply_apply, B.tA hx]
  open_embedding := e.toHomeomorph.isOpenEmbedding.comp B.open_embedding
theorem iLf {A D : l5.{u}}
    (B : ahm A)
    (e : Qg (𝓡 3) (𝓡 3) A.carrier D.carrier ∞) (s : Set cZ) :
    (dXd B e).map '' s = e '' (B.map '' s) := by
  change (e ∘ B.map) '' s = e '' (B.map '' s)
  exact Set.image_comp _ _ _
theorem qHM {A D : l5.{u}}
    (B : ahm A)
    (e : Qg (𝓡 3) (𝓡 3) A.carrier D.carrier ∞) :
    (dXd B e).closedBall = e '' B.closedBall :=
  iLf B e _
theorem ka8 {A : l5.{u}}
    (B : ahm A) (r : ℝ) (hr : r ≤ 2) :
    IsOpen (B.map '' Metric.ball 0 r) := by
  have cQ : Metric.ball (0 : cZ) r ⊆ Metric.ball 0 2 :=
    Metric.ball_subset_ball hr
  have h := B.open_embedding.isOpenMap
    (Subtype.val ⁻¹' Metric.ball 0 r)
    (Metric.isOpen_ball.preimage continuous_subtype_val)
  have heq : (fun z : Metric.ball (0 : cZ) 2 => B.map z.val) ''
      (Subtype.val ⁻¹' Metric.ball 0 r) = B.map '' Metric.ball 0 r := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.val, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, cQ hz⟩, hz, rfl⟩
  rwa [heq] at h
end PoincareMT.M38
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M38
attribute [local instance] bvX.az6
  bvX.aEV bvX.aKT
noncomputable def iKw (S : l5.{u})
    (x : S.carrier) {kind : bay}
    (C : bvX kind (connectedComponent x)) :
    Qg (𝓡 3) (𝓡 3) (av7 S x).carrier C.model ∞ := by
  let forward : C.model → (av7 S x).carrier :=
    fun y => ⟨C.forward y, C.cBp y⟩
  refine {
    toEquiv := {
      toFun := fun y => C.inverse y.1
      invFun := forward
      left_inv := ?_
      right_inv := C.z7 }
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }
  · intro y
    apply Subtype.ext
    exact C.tA y.1 y.property
  · apply contMDiffOn_univ.mp
    exact C.yF.comp
      (contMDiff_subtype_val (U := bDL S x)).contMDiffOn
      (fun y _ => y.property)
  · apply (ContMDiff.subtypeVal_comp_iff (bDL S x) forward).mp
    exact C.aa6
noncomputable def z7Y
    {Q : Type*} [Qc Q]
    [ChartedSpace (Qf ℝ (Fin 3)) Q]
    {S : l5.{u}}
    (C : bMj Q)
    (d : Qg (𝓡 3) (𝓡 3) S.carrier Q ∞) :
    bMj S.carrier where
  cover := d.symm ∘ C.cover
  surjective := d.symm.surjective.comp C.surjective
  fibers := fun x y => by
    change d.symm (C.cover x) = d.symm (C.cover y) ↔ _
    exact d.symm.injective.eq_iff.trans (C.fibers x y)
  aHq := fun x =>
    (C.aHq x).comp (𝓡 3) S.carrier (d.symm.isLocalDiffeomorph (C.cover x))
end PoincareMT.M38
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M38
theorem mzD (S : l5.{u})
    (hS : Qj (Set.univ : Set S.carrier)) :
    ∃ n : ℕ, ∃ representative : Fin n → S.carrier,
      ∃ D : aAF (fun i => av7 S (representative i)) S,
        ∀ i, D.region i = connectedComponent (representative i) := by
  classical
  let : Finite (ConnectedComponents S.carrier) := dsM S hS
  let : Fintype (ConnectedComponents S.carrier) := Fintype.ofFinite _
  let e := Fintype.equivFin (ConnectedComponents S.carrier)
  choose representative fDP using
    (ConnectedComponents.surjective_coe :
      Function.Surjective (ConnectedComponents.mk : S.carrier → ConnectedComponents S.carrier))
  let r : Fin (Fintype.card (ConnectedComponents S.carrier)) → S.carrier :=
    fun i => representative (e.symm i)
  have hr (i) : ConnectedComponents.mk (r i) = e.symm i := fDP (e.symm i)
  have hcover : (⋃ i, connectedComponent (r i)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    refine Set.mem_iUnion.mpr ⟨e (ConnectedComponents.mk x), ?_⟩
    have alR : ConnectedComponents.mk (r (e (ConnectedComponents.mk x))) =
        ConnectedComponents.mk x := by
      rw [hr, e.symm_apply_apply]
    rw [ConnectedComponents.coe_eq_coe.mp alR]
    exact mem_connectedComponent
  have hdisjoint : ∀ i j, i ≠ j →
      Disjoint (connectedComponent (r i)) (connectedComponent (r j)) := by
    intro i j hij
    apply connectedComponent_disjoint
    intro h
    have alR := ConnectedComponents.coe_eq_coe.mpr h
    rw [hr, hr] at alR
    exact hij (e.symm.injective alR)
  let D : aAF (fun i => av7 S (r i)) S :=
    { region := fun i => connectedComponent (r i)
      aKS := fun i => (bDL S (r i)).isOpen
      by2 := fun _ => isClosed_connectedComponent
      identify := fun i => eA0 S (r i)
      pairwise_disjoint := hdisjoint
      cover := hcover }
  exact ⟨_, r, D, fun _ => rfl⟩
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {A B : l5.{u}} {U : Set A.carrier} {V : Set B.carrier}
noncomputable def z7i (E : ak4 A B U V) :
    U ≃ₜ V where
  toFun x := ⟨E.map x.val, E.aoi.subset ⟨x.val, x.property, rfl⟩⟩
  invFun y := ⟨E.inverse y.val, E.axZ.subset ⟨y.val, y.property, rfl⟩⟩
  left_inv x := Subtype.ext (E.tA x.property)
  right_inv y := Subtype.ext (E.z7 y.property)
  continuous_toFun := E.agA.continuousOn.domRestrict.subtype_mk _
  continuous_invFun := E.yF.continuousOn.domRestrict.subtype_mk _
theorem iKp (C : ae2 V) {z : e8}
    (hz : z ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) : C.coordinate z ∈ V := by
  have h := (C.homeomorph (z.1, ⟨z.2, hz.2⟩)).property
  rwa [C.aLn] at h
noncomputable def qED (E : ak4 A B U V)
    (C : ae2 V) : ae2 U where
  homeomorph := C.homeomorph.trans (z7i E).symm
  coordinate := E.inverse ∘ C.coordinate
  aLn z := congrArg E.inverse (C.aLn z)
  av5 := E.yF.comp C.av5
    (fun _ hz => iKp C hz)
  inverse := C.inverse ∘ E.map
  auh x hx := C.auh _ (E.aoi.subset ⟨x, hx, rfl⟩)
  tA := by
    intro z hz
    change C.inverse (E.map (E.inverse (C.coordinate z))) = z
    rw [E.z7 (iKp C hz), C.tA hz]
  z7 := by
    intro x hx
    change E.inverse (C.coordinate (C.inverse (E.map x))) = x
    rw [C.z7 (E.aoi.subset ⟨x, hx, rfl⟩), E.tA hx]
  yF := C.yF.comp E.agA
    (fun x hx => E.aoi.subset ⟨x, hx, rfl⟩)
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
private instance cDL :
    Fact (Module.finrank ℝ cZ = 2 + 1) := ⟨by simp [cZ]⟩
noncomputable def ccN (p : e8) : aVW :=
  ⟨Real.exp p.2 • p.1.val, by
    apply norm_pos_iff.mp
    simpa [norm_smul] using Real.exp_pos p.2⟩
theorem aajv (p : e8) :
    ‖(ccN p).val‖ = Real.exp p.2 := by
  simp [ccN, norm_smul]
theorem fsv (p : e8) :
    a3p (ccN p) = p.2 := by
  rw [a3p, aajv, Real.log_exp]
theorem kbw (p : e8) :
    aAq (ccN p).val = p.1 :=
  efF p.1 (Real.exp_pos p.2)
theorem iLO (x : aVW) :
    ccN (aAq x.val, a3p x) = x := by
  apply Subtype.ext
  change Real.exp (Real.log ‖x.val‖) • (aAq x.val).val = x.val
  rw [Real.exp_log (norm_pos_iff.mpr x.property)]
  exact cLi x.val
theorem qKM :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ ccN := by
  apply (ContMDiff.subtypeVal_comp_iff aVW _).mp
  exact (Real.contDiff_exp.contMDiff.comp contMDiff_snd).smul
    (contMDiff_coe_sphere.comp contMDiff_fst)
variable (phi : Qg (𝓡 2) (𝓡 2) aZ aZ ∞)
attribute [local instance] eBj fsq
local notation "mq" => (Quotient.mk (cDR phi) :
  aVW → aSY phi)
noncomputable def bGS : aSY phi → auS :=
  Quotient.lift (fun x => coC (a3p x)) (by
    intro x y hxy
    obtain ⟨n, hn⟩ := (f5v phi x y).mp (Quotient.sound hxy)
    rw [← hn, dHx]
    exact (kaj _ _).mpr ⟨n, by ring⟩)
theorem iLR (x : aVW) :
    bGS phi (mq x) = coC (a3p x) := rfl
theorem qKI : Qi (bGS phi) :=
  (dsU phi).isQuotientMap.continuous_iff.mpr
    (qFx.continuous.comp f5c.continuous)
theorem mCp :
    ContMDiff (𝓡 3) (𝓡 1) ∞ (bGS phi) := by
  intro p
  let s := (bBk phi).localInverseAt
    (dsV phi p)
  have hp : p ∈ s.source := by
    rw [← gQs phi p]
    exact (bBk phi).apply_self_mem_localInverseAt_source
  have hs := kbx phi p
  have hlog := f5c.contMDiffAt.comp p hs
  have hc := qFx.contMDiffAt.comp p hlog
  apply hc.congr_of_eventuallyEq
  filter_upwards [s.open_source.mem_nhds hp] with q hq
  have heq : mq (s q) = q :=
    (bBk phi).apply_localInverseAt_of_mem hq
  change bGS phi q = coC (a3p (s q))
  exact (congrArg (bGS phi) heq).symm
theorem aajn : Function.Surjective (bGS phi) := by
  intro b
  obtain ⟨s, hs⟩ := z8M b
  let z := aAq (0 : cZ)
  refine ⟨mq (ccN (z, s)), ?_⟩
  rw [iLR, fsv]
  exact hs
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
def bYu {A B : l5.{u}}
    {U : Set A.carrier} {V : Set B.carrier}
    (e : ak4 A B U V) : ak4 B A V U where
  map := e.inverse
  inverse := e.map
  aoi := e.axZ
  axZ := e.aoi
  tA := e.z7
  z7 := e.tA
  agA := e.yF
  yF := e.agA
noncomputable def kay {A B : l5.{u}}
    (U : TopologicalSpace.Opens A.carrier) (V : TopologicalSpace.Opens B.carrier)
    (e : U ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ V) (x : U) :
    ak4 A B U V := by
  let d : ak4 (bcU A U) (bcU B V) Set.univ Set.univ := {
    map := e
    inverse := e.symm
    aoi := Set.image_univ_of_surjective e.surjective
    axZ := Set.image_univ_of_surjective e.symm.surjective
    tA := fun y _ => e.symm_apply_apply y
    z7 := fun y _ => e.apply_symm_apply y
    agA := e.contMDiff.contMDiffOn
    yF := e.symm.contMDiff.contMDiffOn }
  exact cDF (bYu (c4e A U x))
    (cDF d (c4e B V (e x)))
theorem aahR {A B : l5.{u}}
    (U : TopologicalSpace.Opens A.carrier) (V : TopologicalSpace.Opens B.carrier)
    (e : U ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ V) (x : U) (y : A.carrier) (hy : y ∈ U) :
    (kay U V e x).map y = (e ⟨y, hy⟩).val := by
  change (e ((c4e A U x).inverse y)).val = (e ⟨y, hy⟩).val
  apply congrArg (fun z : U => (e z).val)
  apply Subtype.ext
  exact (c4e A U x).z7 hy
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
theorem aagw {A : l5.{u}}
    (C : ahm A) (p : A.carrier)
    (hpC : p ∈ C.map '' Metric.ball 0 2)
    {O : Set A.carrier} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ t : ℝ, 0 < t ∧ ∃ D : ahm A,
      (∀ z, D.map z = C.map (C.inverse p + t • z)) ∧
      (∀ y, D.inverse y = t⁻¹ • (C.inverse y - C.inverse p)) ∧
      D.map 0 = p ∧ D.map '' Metric.ball 0 2 ⊆ O := by
  let a : cZ := C.inverse p
  have hV : IsOpen (Metric.ball (0 : cZ) 2 ∩ C.map ⁻¹' O) :=
    C.agA.continuousOn.isOpen_inter_preimage Metric.isOpen_ball hO
  have haV : a ∈ Metric.ball (0 : cZ) 2 ∩ C.map ⁻¹' O :=
    ⟨cUV C hpC, by
      change C.map (C.inverse p) ∈ O
      rwa [C.z7 hpC]⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds haV)
  let t : ℝ := r / 4
  have ht : 0 < t := by dsimp only [t]; positivity
  let L : cZ → cZ := fun z => a + t • z
  let R : cZ → cZ := fun z => t⁻¹ • (z - a)
  have hL : ContMDiff (𝓡 3) (𝓡 3) ∞ L :=
    contMDiff_iff_contDiff.mpr (contDiff_const.add (contDiff_id.const_smul t))
  have hR : ContMDiff (𝓡 3) (𝓡 3) ∞ R :=
    contMDiff_iff_contDiff.mpr ((contDiff_id.sub contDiff_const).const_smul t⁻¹)
  have hLV {z : cZ} (hz : z ∈ Metric.ball 0 2) :
      L z ∈ Metric.ball (0 : cZ) 2 ∩ C.map ⁻¹' O := by
    apply hball
    have hz' : ‖z‖ < 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    change dist (a + t • z) a < r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact (mul_lt_mul_of_pos_left hz' ht).trans (by dsimp only [t]; linarith)
  let f : cZ → A.carrier := C.map ∘ L
  let g : A.carrier → cZ := R ∘ C.inverse
  have hf : Qn (𝓡 3) (𝓡 3) ∞ f (Metric.ball 0 2) :=
    C.agA.comp hL.contMDiffOn (fun _ hz => (hLV hz).1)
  have hsource : f '' Metric.ball 0 2 ⊆ C.map '' Metric.ball 0 2 := by
    rintro _ ⟨z, hz, rfl⟩
    exact Set.mem_image_of_mem C.map (hLV hz).1
  have hg : Qn (𝓡 3) (𝓡 3) ∞ g (f '' Metric.ball 0 2) :=
    hR.comp_contMDiffOn (C.yF.mono hsource)
  have hleft : Set.LeftInvOn g f (Metric.ball 0 2) := by
    intro z hz
    change t⁻¹ • (C.inverse (C.map (L z)) - a) = z
    rw [C.tA (hLV hz).1]
    change t⁻¹ • (a + t • z - a) = z
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  let D : ahm A := {
    map := f
    inverse := g
    agA := hf
    yF := hg
    tA := hleft
    z7 := by
      rintro _ ⟨z, hz, rfl⟩
      exact congrArg f (hleft hz)
    open_embedding := dW2 Metric.isOpen_ball hf hg hleft }
  refine ⟨t, ht, D, (fun _ => rfl), (fun _ => rfl), ?_, ?_⟩
  · change C.map (C.inverse p + t • 0) = p
    simpa only [smul_zero, add_zero] using C.z7 hpC
  · rintro _ ⟨z, hz, rfl⟩
    exact (hLV hz).2
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {A : l5.{u}}
  (c : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e8 A.carrier ∞)
  {ε a : ℝ} (ha : 0 < a) (haε : a ≤ ε)
  (hc : c.source = Set.univ ×ˢ Set.Ioo (-ε) ε)
noncomputable def gPP :
    PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e8 A.carrier ∞ where
  toFun := b7w c a
  invFun := iKL c a
  source := Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1
  target := b7w c a '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)
  map_source' := fun z hz => ⟨z, hz, rfl⟩
  map_target' := by
    rintro x ⟨z, hz, rfl⟩
    rw [kaq c ha haε hc hz]
    exact hz
  left_inv' := fun _ hz => kaq c ha haε hc hz
  right_inv' := fun _ hx => qFN c ha haε hc hx
  open_source := isOpen_univ.prod isOpen_Ioo
  open_target := qFQ c ha haε hc
  contMDiffOn_toFun := qFO c ha haε hc
  contMDiffOn_invFun := qFP c ha haε hc
@[simp] theorem afw3 :
    (gPP c ha haε hc).source = Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 := rfl
@[simp] theorem afw4 :
    (gPP c ha haε hc).target =
      b7w c a '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) := rfl
@[simp] theorem afw5 (z : e8) :
    gPP c ha haε hc z = c (z.1, a * z.2) := rfl
@[simp] theorem afw6 (x : A.carrier) :
    (gPP c ha haε hc).symm x =
      ((c.symm x).1, (c.symm x).2 / a) := rfl
theorem z9E :
    gPP c ha haε hc '' (Set.univ ×ˢ ({0} : Set ℝ)) =
      c '' (Set.univ ×ˢ ({0} : Set ℝ)) := mAh c (a := a)
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {A B C : l5.{u}}
  (D₀ : ahm A) (D₁ : ahm B)
  {U V : Set C.carrier} (hU : IsOpen U) (hV : IsOpen V)
  (E₀ : ak4 A C D₀.closedBallᶜ U)
  (E₁ : ak4 B C D₁.closedBallᶜ V)
  (hUV : Disjoint U V)
  (phi : Qg (𝓡 2) (𝓡 2) aZ aZ ∞)
  (c : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e8 C.carrier ∞)
  {ε : ℝ} (hc : c.source = Set.univ ×ˢ Set.Ioo (-ε) ε)
  (hneg : ∀ z : aZ, ∀ s ∈ Set.Ioo (-ε) 0,
    c (z, s) = E₀.map (D₀.map ((1 - s) • z.val)))
  (hpos : ∀ z : aZ, ∀ s ∈ Set.Ioo (0 : ℝ) ε,
    c (z, s) = E₁.map (D₁.map ((1 + s) • (phi z).val)))
  (agO : Disjoint (c '' (Set.univ ×ˢ ({0} : Set ℝ))) (U ∪ V))
  (hcover : U ∪ V ∪ (c '' (Set.univ ×ˢ ({0} : Set ℝ))) = Set.univ)
noncomputable def z9D {a : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (haε : a ≤ ε) : a66 A B C := by
  refine {
    aP1 := coE ha ha1 D₀
    aYi := coE ha ha1 D₁
    ayh := U
    aGn := V
    bC6 := hU
    bAM := hV
    bet := {
      map := E₀.map
      inverse := E₀.inverse
      aoi := by rw [dW9]; exact E₀.aoi
      axZ := by rw [dW9]; exact E₀.axZ
      tA := by rw [dW9]; exact E₀.tA
      z7 := E₀.z7
      agA := by rw [dW9]; exact E₀.agA
      yF := E₀.yF }
    bbe := {
      map := E₁.map
      inverse := E₁.inverse
      aoi := by rw [dW9]; exact E₁.aoi
      axZ := by rw [dW9]; exact E₁.axZ
      tA := by rw [dW9]; exact E₁.tA
      z7 := E₁.z7
      agA := by rw [dW9]; exact E₁.agA
      yF := E₁.yF }
    b2H := hUV
    bMX := phi
    collar := b7w c a
    bYe := iKL c a
    b7j := qFO c ha haε hc
    b7k := qFP c ha haε hc
    cC8 := kaq c ha haε hc
    drP := qFN c ha haε hc
    bMk := qFQ c ha haε hc
    cKM := ?_
    deS := ?_
    b2I := by rw [mAh]; exact agO
    cover := by rw [mAh]; exact hcover }
  · intro z s hs
    change c (z, a * s) = E₀.map
      ((coE ha ha1 D₀).map ((1 - s) • z.val))
    rw [qFR ha ha1 D₀ z hs]
    apply hneg
    refine ⟨?_, mul_neg_of_pos_of_neg ha hs.2⟩
    have h := mul_lt_mul_of_pos_left hs.1 ha
    nlinarith
  · intro z s hs
    change c (z, a * s) = E₁.map
      ((coE ha ha1 D₁).map ((1 + s) • (phi z).val))
    rw [iKM ha ha1 D₁ (phi z) hs]
    apply hpos
    refine ⟨mul_pos ha hs.1, ?_⟩
    have h := mul_lt_mul_of_pos_left hs.2 ha
    nlinarith
include hU hV E₀ E₁ hUV phi c hc hneg hpos agO hcover in
theorem qFS (hε : 0 < ε) :
    Nonempty (a66 A B C) := by
  let a : ℝ := min (ε / 2) (1 / 8)
  have ha : 0 < a := by dsimp only [a]; positivity
  have ha1 : a < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have haε : a ≤ ε := (min_le_left _ _).trans (by linarith)
  exact ⟨z9D D₀ D₁ hU hV E₀ E₁ hUV phi c hc
    hneg hpos agO hcover ha ha1 haε⟩
end PoincareMT.M38
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M38
attribute [local instance] dcw.bXs
  dcw.fj9 dcw.fka
noncomputable def qG5 (Q : dcw.{u})
    {S : l5.{u}}
    (d : Qg (𝓡 3) (𝓡 3) S.carrier Q.carrier ∞) : aYj S where
  projection := Q.projection ∘ d
  cSw := Q.cSw.comp d.continuous
  dGF := Q.dGF.comp d.surjective
  a12 := Q.a12.comp d.contMDiff
  dTl := by
    intro b
    obtain ⟨U, hU, hb, f, g, himage, hleft, hright, hf, hg, hp⟩ :=
      Q.dTl b
    refine ⟨U, hU, hb, f ∘ d, d.symm ∘ g, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (f ∘ d) '' (d ⁻¹' (Q.projection ⁻¹' U)) = _
      rw [Set.image_comp]
      have hd : d '' (d ⁻¹' (Q.projection ⁻¹' U)) = Q.projection ⁻¹' U :=
        Set.image_preimage_eq _ d.surjective
      exact (congrArg (fun V => f '' V) hd).trans himage
    · intro x hx
      change d.symm (g (f (d x))) = x
      rw [hleft hx, d.symm_apply_apply]
    · intro x hx
      change f (d (d.symm (g x))) = x
      rw [d.apply_symm_apply, hright hx]
    · exact hf.comp d.contMDiff.contMDiffOn (fun _ hx => hx)
    · exact d.symm.contMDiff.comp_contMDiffOn hg
    · intro x hx
      exact hp (d x) hx
noncomputable def aac9 (S : l5.{u})
    {g : RiemannianMetric 3 S.carrier} {X : Set S.carrier}
    (Q : bW5 g X) (x : S.carrier)
    (o7 : Q.carrier = connectedComponent x) :
    Qg (𝓡 3) (𝓡 3) (av7 S x).carrier Q.model.carrier ∞ := by
  let inverse : Q.model.carrier → (av7 S x).carrier := fun y =>
    ⟨Q.inverse y, o7.subset (by
      rw [Q.inverse_eq y]
      exact (Q.homeomorph.symm y).property)⟩
  refine {
    toEquiv := {
      toFun := fun y => Q.forward y.1
      invFun := inverse
      left_inv := ?_
      right_inv := ?_ }
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }
  · intro y
    apply Subtype.ext
    change Q.inverse (Q.forward y.1) = y.1
    have hy : y.1 ∈ Q.carrier := o7.symm.subset y.property
    calc
      Q.inverse (Q.forward y.1) = Q.inverse (Q.homeomorph ⟨y.1, hy⟩) :=
        congrArg Q.inverse (Q.ew2 ⟨y.1, hy⟩)
      _ = (Q.homeomorph.symm (Q.homeomorph ⟨y.1, hy⟩)).1 := Q.inverse_eq _
      _ = y.1 := congrArg Subtype.val (Q.homeomorph.symm_apply_apply ⟨y.1, hy⟩)
  · intro y
    change Q.forward (Q.inverse y) = y
    exact (congrArg Q.forward (Q.inverse_eq y)).trans
      ((Q.ew2 (Q.homeomorph.symm y)).trans (Q.homeomorph.apply_symm_apply y))
  · apply contMDiffOn_univ.mp
    exact Q.aa6.comp
      (contMDiff_subtype_val (U := bDL S x)).contMDiffOn
      (fun y _ => o7.symm.subset y.property)
  · apply (ContMDiff.subtypeVal_comp_iff (bDL S x) inverse).mp
    exact Q.yF
noncomputable def qHW (S : l5.{u})
    {g : RiemannianMetric 3 S.carrier} {X : Set S.carrier}
    (Q : bW5 g X) (x : S.carrier)
    (o7 : Q.carrier = connectedComponent x) :
    aYj (av7 S x) :=
  qG5 Q.model (aac9 S Q x o7)
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.M38
theorem aaiv (z : Qf ℝ (Fin 3)) :
    HasFDerivAt (fun y : Qf ℝ (Fin 3) => 16 / (‖y‖ ^ 2 + 4) ^ 2)
      ((-64 / (‖z‖ ^ 2 + 4) ^ 3) • innerSL ℝ z) z := by
  have hd : ‖z‖ ^ 2 + 4 ≠ (0 : ℝ) := by positivity
  have hq := (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hi := (hasFDerivAt_inv (pow_ne_zero 2 hd)).comp z ((hq.add_const 4).pow 2)
  convert! hi.const_mul (16 : ℝ) using 1
  ext u
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp
  <;> ring
theorem mCa (a : vG)
    (z u v w : Qf ℝ (Fin 3)) :
    fderiv ℝ (fun y => (eBd a).inner y v w) z u =
      (-64 / (‖z‖ ^ 2 + 4) ^ 3) * inner ℝ z u * inner ℝ v w := by
  simp_rw [ka7]
  rw [((aaiv z).mul_const (inner ℝ v w)).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
    innerSL_apply_apply, smul_eq_mul]
  ring
noncomputable def iLI (z u v : Qf ℝ (Fin 3)) :
    Qf ℝ (Fin 3) :=
  (-2 / (‖z‖ ^ 2 + 4)) •
    (inner ℝ u z • v + inner ℝ v z • u - inner ℝ u v • z)
theorem aaiw (a : vG)
    (D : aO (eBd a))
    (z u v : Qf ℝ (Fin 3)) :
    D.aeZ u v z = iLI z u v := by
  apply ext_inner_right ℝ
  intro w
  have hd : ‖z‖ ^ 2 + 4 ≠ (0 : ℝ) := by positivity
  have hc := D.bZK z u v w
  rw [ka7, mCa,
    mCa, mCa] at hc
  change 2 * (16 / (‖z‖ ^ 2 + 4) ^ 2 * inner ℝ (D.aeZ u v z) w) = _
    at hc
  simp only [iLI, inner_sub_left, inner_add_left, real_inner_smul_left]
  rw [real_inner_comm z u, real_inner_comm z v]
  rw [real_inner_comm u w] at hc
  field_simp at hc ⊢
  nlinarith
theorem qKo (u v : Qf ℝ (Fin 3)) :
    HasFDerivAt (fun z => iLI z u v)
      ((-1 / 2 : ℝ) • ((innerSL ℝ u).smulRight v + (innerSL ℝ v).smulRight u -
        (inner ℝ u v) • ContinuousLinearMap.id ℝ (Qf ℝ (Fin 3)))) 0 := by
  have hq := (hasStrictFDerivAt_norm_sq (0 : Qf ℝ (Fin 3))).hasFDerivAt
  have hd : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2 + 4 ≠ (0 : ℝ) := by norm_num
  have hi := ((hasFDerivAt_inv hd).comp 0 (hq.add_const 4)).const_mul (-2 : ℝ)
  have hlin := (((innerSL ℝ u).hasFDerivAt.smul_const v).add
    ((innerSL ℝ v).hasFDerivAt.smul_const u)).sub
      ((hasFDerivAt_id (0 : Qf ℝ (Fin 3))).const_smul (inner ℝ u v))
  convert! hi.smul hlin using 1
  ext w
  simp
  ring
theorem aaeZ (a : vG)
    (D : aO (eBd a))
    (u v w : Qf ℝ (Fin 3)) :
    D.curvature 0 u v w = inner ℝ v w • u - inner ℝ u w • v := by
  have he (b c : Qf ℝ (Fin 3)) :
      D.aeZ b c = fun z => iLI z b c :=
    funext (fun z => aaiw a D z b c)
  rw [D.bZJ]
  simp_rw [he]
  rw [(qKo v w).fderiv,
    (qKo u w).fderiv]
  change @Eq (Qf ℝ (Fin 3)) _ _
  ext i
  simp only [iLI, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
    zero_add, inner_zero_right, zero_smul, smul_zero, add_zero, sub_zero,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, Pi.smul_apply, Pi.add_apply,
    Pi.sub_apply, smul_eq_mul, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul]
  rw [real_inner_comm u v, real_inner_comm u w, real_inner_comm v w]
  ring
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {n : ℕ} {pieces : Fin n → l5.{u}}
  {A B : l5.{u}}
noncomputable def gPI (U : aAF pieces A)
    (x : A.carrier) : Fin n :=
  Classical.choose (Set.mem_iUnion.mp (U.cover.symm ▸ Set.mem_univ x))
theorem mzF (U : aAF pieces A) (x : A.carrier) :
    x ∈ U.region (gPI U x) :=
  Classical.choose_spec (Set.mem_iUnion.mp (U.cover.symm ▸ Set.mem_univ x))
theorem z7Z (U : aAF pieces A)
    {x : A.carrier} {i : Fin n} (hx : x ∈ U.region i) : gPI U x = i := by
  by_contra hne
  exact Set.disjoint_left.mp (U.pairwise_disjoint _ i hne) (mzF U x) hx
noncomputable def eA2 (U : aAF pieces A)
    (V : aAF pieces B) (x : A.carrier) : B.carrier :=
  (V.identify (gPI U x)).map
    ((U.identify (gPI U x)).inverse x)
theorem kae (U : aAF pieces A)
    (V : aAF pieces B) {x : A.carrier} {i : Fin n}
    (hx : x ∈ U.region i) :
    eA2 U V x = (V.identify i).map ((U.identify i).inverse x) := by
  dsimp only [eA2]
  rw [z7Z U hx]
theorem z70 (U : aAF pieces A)
    (V : aAF pieces B) {x : A.carrier} {i : Fin n}
    (hx : x ∈ U.region i) : eA2 U V x ∈ V.region i := by
  rw [kae U V hx]
  exact (V.identify i).aoi.subset (Set.mem_image_of_mem _ (Set.mem_univ _))
theorem qE1 (U : aAF pieces A)
    (V : aAF pieces B) :
    Function.LeftInverse (eA2 V U) (eA2 U V) := by
  intro x
  let i := gPI U x
  have hx : x ∈ U.region i := mzF U x
  have hy : eA2 U V x ∈ V.region i := z70 U V hx
  rw [kae V U hy, kae U V hx,
    (V.identify i).tA (Set.mem_univ _), (U.identify i).z7 hx]
theorem qE2 (U : aAF pieces A)
    (V : aAF pieces B) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (eA2 U V) := by
  intro x
  let i := gPI U x
  have hx : x ∈ U.region i := mzF U x
  have hlocal : Qn (𝓡 3) (𝓡 3) ∞
      (fun y => (V.identify i).map ((U.identify i).inverse y)) (U.region i) :=
    (V.identify i).agA.comp (U.identify i).yF
      (fun _ _ => Set.mem_univ _)
  have hmap : Qn (𝓡 3) (𝓡 3) ∞ (eA2 U V) (U.region i) :=
    hlocal.congr (fun _ hy => kae U V hy)
  exact hmap.contMDiffAt ((U.aKS i).mem_nhds hx)
noncomputable def z71
    (U : aAF pieces A) (V : aAF pieces B) :
    Qg (𝓡 3) (𝓡 3) A.carrier B.carrier ∞ where
  toEquiv := {
    toFun := eA2 U V
    invFun := eA2 V U
    left_inv := qE1 U V
    right_inv := qE1 V U }
  contMDiff_toFun := qE2 U V
  contMDiff_invFun := qE2 V U
end PoincareMT.M38
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (hcount : (F.event T hT).w6 = 0)
include hcount
theorem qEV : IsClopen (F.event T hT).acu := by
  let : IsEmpty (Fin (F.event T hT).w6) := by
    rw [hcount]
    infer_instance
  apply isClopen_iff_frontier_eq_empty.mpr
  simpa using (F.event T hT).bm0
theorem iKu : (F.event T hT).at5 = Set.univ := by
  let : IsEmpty (Fin (F.event T hT).w6) := by
    rw [hcount]
    infer_instance
  simpa using (F.event T hT).b13
theorem gPF
    {x : (F.slice (F.event T hT).kQ).carrier}
    (hx : x ∈ (F.event T hT).acu) :
    connectedComponent x ⊆ (F.event T hT).acu :=
  (qEV F T hT hcount).connectedComponent_subset hx
theorem kac
    {x : (F.slice (F.event T hT).kQ).carrier}
    (hx : x ∈ (F.event T hT).acu) :
    (F.event T hT).abT.map '' connectedComponent x =
      connectedComponent ((F.event T hT).abT.map x) := by
  have hsubset := gPF F T hT hcount hx
  have hpost (y : (F.slice T).carrier) : y ∈ (F.event T hT).at5 := by
    rw [iKu F T hT hcount]
    exact Set.mem_univ y
  have yQ : Qi (F.event T hT).abT.inverse := by
    apply continuousOn_univ.mp
    rw [← iKu F T hT hcount]
    exact (F.event T hT).abT.yF.continuousOn
  have wL : (F.event T hT).abT.inverse ''
      connectedComponent ((F.event T hT).abT.map x) ⊆ connectedComponent x := by
    apply (isConnected_connectedComponent.image
      (F.event T hT).abT.inverse yQ.continuousOn).subset_connectedComponent
    exact ⟨(F.event T hT).abT.map x, mem_connectedComponent,
      (F.event T hT).abT.tA hx⟩
  apply Set.Subset.antisymm
  · apply (isConnected_connectedComponent.image (F.event T hT).abT.map
      ((F.event T hT).abT.agA.continuousOn.mono hsubset)).subset_connectedComponent
    exact Set.mem_image_of_mem _ mem_connectedComponent
  · intro y hy
    exact ⟨(F.event T hT).abT.inverse y,
      wL (Set.mem_image_of_mem _ hy), (F.event T hT).abT.z7 (hpost y)⟩
noncomputable def z7L
    (x : (F.slice (F.event T hT).kQ).carrier)
    (hx : x ∈ (F.event T hT).acu) :
    ak4 (F.slice (F.event T hT).kQ) (F.slice T)
      (connectedComponent x) (connectedComponent ((F.event T hT).abT.map x)) where
  map := (F.event T hT).abT.map
  inverse := (F.event T hT).abT.inverse
  aoi := kac F T hT hcount hx
  axZ := by
    rw [← kac F T hT hcount hx]
    exact (F.event T hT).abT.tA.image_image'
      (gPF F T hT hcount hx)
  tA := (F.event T hT).abT.tA.mono
    (gPF F T hT hcount hx)
  z7 := by
    intro y _
    apply (F.event T hT).abT.z7
    rw [iKu F T hT hcount]
    exact Set.mem_univ y
  agA := (F.event T hT).abT.agA.mono
    (gPF F T hT hcount hx)
  yF := (F.event T hT).abT.yF.mono (by
    intro y _
    rw [iKu F T hT hcount]
    exact Set.mem_univ y)
noncomputable def z7M
    (x : (F.slice (F.event T hT).kQ).carrier)
    (hx : x ∈ (F.event T hT).acu) :
    ak4 (av7 (F.slice (F.event T hT).kQ) x)
      (F.slice T) Set.univ (connectedComponent ((F.event T hT).abT.map x)) :=
  cDF (eA0 (F.slice (F.event T hT).kQ) x)
    (z7L F T hT hcount x hx)
end PoincareMT.M38
end
section
open Set
universe u
namespace PoincareMT.a66
variable {A B C : l5.{u}} (S : a66 A B C)
def dWW (a b : ℝ) : Set C.carrier := S.collar '' (univ ×ˢ Ioo a b)
theorem qCP (a b : ℝ) (hab : a < b)
    (ha : -1 ≤ a) (hb : b ≤ 1) : Qo (S.dWW a b) := by
  have hsub : (univ ×ˢ Ioo a b : Set e8) ⊆ univ ×ˢ Ioo (-1 : ℝ) 1 :=
    fun _ hz => ⟨hz.1, lt_of_le_of_lt ha hz.2.1, lt_of_lt_of_le hz.2.2 hb⟩
  let e : (univ ×ˢ Ioo a b : Set e8) ≃ₜ S.dWW a b :=
    Homeomorph.gPr S.collar S.bYe _ _
      (S.b7j.continuousOn.mono hsub)
      (S.b7k.continuousOn.mono (image_mono hsub))
      (fun _ hz => mem_image_of_mem _ hz)
      (by rintro _ ⟨z, hz, rfl⟩; simpa only [S.cC8 (hsub hz)] using hz)
      (fun _ hz => S.cC8 (hsub hz))
      (fun _ hy => S.drP (image_mono hsub hy))
  let : SimplyConnectedSpace (univ ×ˢ Ioo a b : Set e8) :=
    eah.myp a b hab
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace
theorem j9n (z : aZ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 0) :
    S.collar (z, s) ∈ S.ayh := by
  rw [S.cKM z s hs]
  apply S.bet.aoi.subset
  exact mem_image_of_mem _ (S.aP1.dWX z (by
    constructor <;> linarith [hs.1, hs.2]))
theorem j9o (z : aZ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    S.collar (z, s) ∈ S.aGn := by
  rw [S.deS z s hs]
  apply S.bbe.aoi.subset
  exact mem_image_of_mem _ (S.aYi.dWX (S.bMX z) (by
    constructor <;> linarith [hs.1, hs.2]))
theorem myq (z : aZ) :
    S.collar (z, 0) ∉ S.ayh ∪ S.aGn := by
  exact fun h => Set.disjoint_left.mp S.b2I
    (mem_image_of_mem S.collar ⟨mem_univ z, mem_singleton 0⟩) h
theorem qCO : S.ayh ∪ (S.aGn ∪ S.dWW (-1) 1) = univ := by
  apply eq_univ_of_forall
  intro x
  have hx : x ∈ S.ayh ∪ S.aGn ∪
      S.collar '' (univ ×ˢ ({0} : Set ℝ)) := S.cover.symm ▸ mem_univ x
  rcases hx with (h | h) | ⟨⟨z, s⟩, hs, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · have hs0 : s = 0 := hs.2
    subst s
    exact Or.inr (Or.inr (mem_image_of_mem _ ⟨mem_univ z, by constructor <;> norm_num⟩))
theorem z3U :
    S.ayh ∩ (S.aGn ∪ S.dWW (-1) 1) = S.dWW (-1) 0 := by
  ext x
  constructor
  · rintro ⟨hx, hy | ⟨⟨z, s⟩, hs, rfl⟩⟩
    · exact False.elim (Set.disjoint_left.mp S.b2H hx hy)
    · have hs0 : s < 0 := by
        rcases lt_trichotomy s 0 with h | h | h
        · exact h
        · subst s; exact False.elim (S.myq z (Or.inl hx))
        · exact False.elim (Set.disjoint_left.mp S.b2H hx
            (S.j9o z ⟨h, hs.2.2⟩))
      exact mem_image_of_mem _ ⟨mem_univ z, hs.2.1, hs0⟩
  · rintro ⟨⟨z, s⟩, hs, rfl⟩
    exact ⟨S.j9n z hs.2, Or.inr (mem_image_of_mem _
      ⟨mem_univ z, hs.2.1, lt_trans hs.2.2 zero_lt_one⟩)⟩
theorem z3W : S.aGn ∪ (S.ayh ∪ S.dWW (-1) 1) = univ := by
  rw [← union_assoc, union_comm S.aGn S.ayh, union_assoc, S.qCO]
theorem z3X :
    S.aGn ∩ (S.ayh ∪ S.dWW (-1) 1) = S.dWW 0 1 := by
  ext x
  constructor
  · rintro ⟨hx, hy | ⟨⟨z, s⟩, hs, rfl⟩⟩
    · exact False.elim (Set.disjoint_left.mp S.b2H hy hx)
    · have hs0 : 0 < s := by
        rcases lt_trichotomy s 0 with h | h | h
        · exact False.elim (Set.disjoint_left.mp S.b2H
            (S.j9n z ⟨hs.2.1, h⟩) hx)
        · subst s; exact False.elim (S.myq z (Or.inr hx))
        · exact h
      exact mem_image_of_mem _ ⟨mem_univ z, hs0, hs.2.2⟩
  · rintro ⟨⟨z, s⟩, hs, rfl⟩
    exact ⟨S.j9o z hs.2, Or.inr (mem_image_of_mem _
      ⟨mem_univ z, lt_trans (by norm_num : (-1 : ℝ) < 0) hs.2.1, hs.2.2⟩)⟩
end PoincareMT.a66
end
section
open Set Metric
universe u
namespace PoincareMT.ahm
variable {A : l5.{u}} (B : ahm A)
noncomputable def qCT (x : (B.closedBallᶜ : Set A.carrier)) :
    Qs (B.closedBallᶜ : Set A.carrier) x ≃* Qs A.carrier x.1 :=
  VanKampen.z34 B.closedBallᶜ B.eAT x
    B.efy.isOpen_compl B.myr B.z30
    B.z32 B.z31
theorem z3S (x : A.carrier) :
    ∃ y : (B.closedBallᶜ : Set A.carrier),
      Nonempty (Qs (B.closedBallᶜ : Set A.carrier) y ≃*
        Qs A.carrier x) := by
  classical
  by_cases hx : x ∈ B.closedBallᶜ
  · exact ⟨⟨x, hx⟩, ⟨B.qCT ⟨x, hx⟩⟩⟩
  · have hxB : x ∈ B.closedBall := not_not.mp hx
    obtain ⟨v, hv, rfl⟩ := hxB
    let : SimplyConnectedSpace aZ := eah.qCQ
    let z : aZ := Classical.choice inferInstance
    have hr : (3 / 2 : ℝ) ∈ Ioo (1 : ℝ) 2 := by constructor <;> norm_num
    have hw : B.map ((3 / 2 : ℝ) • z.1) ∈ B.closedBallᶜ := B.dWX z hr
    have hv2 : v ∈ ball (0 : cZ) 2 := closedBall_subset_ball (by norm_num) hv
    have hw2 : (3 / 2 : ℝ) • z.1 ∈ ball (0 : cZ) 2 := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
        mem_sphere_zero_iff_norm.mp z.2, mul_one]
      norm_num
    let : ContractibleSpace (ball (0 : cZ) 2) :=
      (convex_ball (0 : cZ) 2).contractibleSpace ⟨v, hv2⟩
    let p := (PathConnectedSpace.somePath (⟨(3 / 2 : ℝ) • z.1, hw2⟩ : ball _ 2)
      ⟨v, hv2⟩).map B.agA.continuousOn.domRestrict
    exact ⟨⟨B.map ((3 / 2 : ℝ) • z.1), hw⟩,
      ⟨(B.qCT _).trans (FundamentalGroup.fundamentalGroupMulEquivOfPath p)⟩⟩
end PoincareMT.ahm
end
section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
theorem bhQ.z4I
    {A A' B : l5.{u}}
    (h : bhQ A B)
    (d : Qg (𝓡 3) (𝓡 3) A'.carrier A.carrier ∞) :
    bhQ A' B := by
  rcases h with ⟨P, Q, ⟨D⟩, hS⟩
  exact ⟨P, Q, ⟨D.cUj d.symm⟩, hS⟩
theorem bhQ.z4J
    {A A' B C : l5.{u}}
    (cZj : bhQ A B)
    (f15 : Relation.ReflTransGen bhQ B C)
    (d : Qg (𝓡 3) (𝓡 3) A'.carrier A.carrier ∞) :
    Relation.ReflTransGen bhQ A' C :=
  f15.head (cZj.z4I d)
theorem aAG.z4K
    {n : ℕ} {pieces : Fin n → l5.{u}}
    {A A' C : l5.{u}}
    (S : aAG pieces A')
    (d : Qg (𝓡 3) (𝓡 3) A'.carrier A.carrier ∞)
    (h : Relation.ReflTransGen bhQ A C) :
    Nonempty (aAG pieces C) := by
  rcases h.cases_head with heq | ⟨B, cZj, f15⟩
  · subst C
    exact ⟨S.cUj d⟩
  · exact ⟨{
      initial := S.initial
      disjoint_union := S.disjoint_union
      operations := S.operations.trans
        (cZj.z4J f15 d) }⟩
noncomputable def aAG.z4H
    {n : ℕ} {pieces : Fin n → l5.{u}}
    {A A' C : l5.{u}}
    (S : aAG pieces A')
    (d : Qg (𝓡 3) (𝓡 3) A'.carrier A.carrier ∞)
    (h : Relation.ReflTransGen bhQ A C) :
    aAG pieces C :=
  Classical.choice (S.z4K d h)
end PoincareMT
end
section
open Set Metric
open scoped Manifold ContDiff
namespace PoincareMT.M74
noncomputable def ccK (x : cZ) : cZ :=
  (2 / (Real.sqrt (1 + ‖x‖ ^ 2) + 1)) • x
noncomputable def c4c (y : cZ) : cZ :=
  (4 / (4 - ‖y‖ ^ 2)) • y
theorem myE : Qq ℝ ∞ ccK := by
  have hs : Qq ℝ ∞ (fun x : cZ => Real.sqrt (1 + ‖x‖ ^ 2)) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (by intro x; positivity)
  exact (contDiff_const.div (hs.add contDiff_const) (by intro x; positivity)).smul contDiff_id
theorem myH :
    Qm ℝ ∞ c4c (ball (0 : cZ) 2) := by
  intro y hy
  have hd : 0 < 4 - ‖y‖ ^ 2 := by
    nlinarith [norm_nonneg y, mem_ball_zero_iff.mp hy]
  exact ((contDiffAt_const.div
    (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt) hd.ne').smul
      contDiffAt_id).contDiffWithinAt
theorem qEr (x : cZ) :
    ‖ccK x‖ = (2 / (Real.sqrt (1 + ‖x‖ ^ 2) + 1)) * ‖x‖ := by
  rw [ccK, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
theorem my7 (x : cZ) :
    ccK x ∈ ball (0 : cZ) 2 := by
  rw [mem_ball_zero_iff, qEr]
  have hlt : ‖x‖ < Real.sqrt (1 + ‖x‖ ^ 2) :=
    (Real.lt_sqrt (norm_nonneg x)).mpr (by linarith)
  have hd : 0 < Real.sqrt (1 + ‖x‖ ^ 2) + 1 := by positivity
  rw [div_mul_eq_mul_div, div_lt_iff₀ hd]
  linarith
@[simp] theorem qD6 : ccK 0 = 0 := by simp [ccK]
@[simp] theorem z6t : c4c 0 = 0 := by
  simp [c4c]
private theorem z7b (x : cZ) :
    4 - ‖ccK x‖ ^ 2 = 8 / (Real.sqrt (1 + ‖x‖ ^ 2) + 1) := by
  rw [qEr]
  have hd : Real.sqrt (1 + ‖x‖ ^ 2) + 1 ≠ 0 := by positivity
  have hs := Real.sq_sqrt (show 0 ≤ 1 + ‖x‖ ^ 2 by positivity)
  field_simp
  nlinarith
theorem j9U (x : cZ) :
    c4c (ccK x) = x := by
  rw [c4c, z7b, ccK, smul_smul]
  have hd : Real.sqrt (1 + ‖x‖ ^ 2) + 1 ≠ 0 := by positivity
  have hc : 4 / (8 / (Real.sqrt (1 + ‖x‖ ^ 2) + 1)) *
      (2 / (Real.sqrt (1 + ‖x‖ ^ 2) + 1)) = 1 := by
    field_simp
    norm_num
  rw [hc, one_smul]
theorem my6 {y : cZ} (hy : y ∈ ball (0 : cZ) 2) :
    ccK (c4c y) = y := by
  have hd : 0 < 4 - ‖y‖ ^ 2 := by
    nlinarith [norm_nonneg y, mem_ball_zero_iff.mp hy]
  have hn : ‖c4c y‖ = (4 / (4 - ‖y‖ ^ 2)) * ‖y‖ := by
    rw [c4c, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hs : Real.sqrt (1 + ‖c4c y‖ ^ 2) =
      (4 + ‖y‖ ^ 2) / (4 - ‖y‖ ^ 2) := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), hn]
    field_simp
    ring
  rw [ccK, hs, c4c, smul_smul]
  have hc : 2 / ((4 + ‖y‖ ^ 2) / (4 - ‖y‖ ^ 2) + 1) *
      (4 / (4 - ‖y‖ ^ 2)) = 1 := by field_simp; ring
  rw [hc, one_smul]
noncomputable def j94 :
    Qd cZ cZ where
  toFun := ccK
  invFun := c4c
  source := univ
  target := ball 0 2
  map_source' x _ := my7 x
  map_target' _ _ := mem_univ _
  left_inv' x _ := j9U x
  right_inv' _ hy := my6 hy
  open_source := isOpen_univ
  open_target := isOpen_ball
  continuousOn_toFun := myE.continuous.continuousOn
  continuousOn_invFun := myH.continuousOn
@[simp] theorem afwS : j94.source = univ := rfl
@[simp] theorem afwT :
    j94.target = ball (0 : cZ) 2 := rfl
@[simp] theorem afwU (x : cZ) :
    j94 x = ccK x := rfl
@[simp] theorem afwV (x : cZ) :
    j94.symm x = c4c x := rfl
end PoincareMT.M74
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ak4
variable {A C : l5.{u}} {U : Set A.carrier} {V : Set C.carrier}
  (e : ak4 A C U V) (hU : IsOpen U)
  (E : Qg (𝓡 3) (𝓡 3) (⟨U, hU⟩ : TopologicalSpace.Opens A.carrier)
    cZ ∞)
noncomputable def f4G (x : C.carrier) : cZ :=
  E ((⟨U, hU⟩ : TopologicalSpace.Opens A.carrier).liftMap (E.symm 0) e.inverse x)
noncomputable def gPw (z : cZ) : C.carrier :=
  e.map (E.symm z).val
theorem qDB (a : (⟨U, hU⟩ : TopologicalSpace.Opens A.carrier)) :
    e.f4G hU E (e.map a.val) = E a := by
  unfold f4G
  apply congrArg E
  apply Subtype.ext
  have hi : e.inverse (e.map a.val) ∈ U := by
    rw [e.tA a.property]
    exact a.property
  rw [TopologicalSpace.Opens.cDA _ _ _ hi, e.tA a.property]
theorem z5z {x : C.carrier} (hx : x ∈ V) :
    e.gPw hU E (e.f4G hU E x) = x := by
  unfold gPw f4G
  rw [E.symm_apply_apply, TopologicalSpace.Opens.cDA _ _ _
    (e.axZ.subset (mem_image_of_mem _ hx))]
  exact e.z7 hx
theorem z5A (z : cZ) :
    e.f4G hU E (e.gPw hU E z) = z := by
  rw [gPw, e.qDB hU E, E.apply_symm_apply]
theorem myL :
    Qn (𝓡 3) (𝓡 3) ∞ (e.f4G hU E) V :=
  E.contMDiff.comp_contMDiffOn
    ((⟨U, hU⟩ : TopologicalSpace.Opens A.carrier).j9z (E.symm 0)
      e.yF (fun _ hx => e.axZ.subset (mem_image_of_mem _ hx)))
theorem myM :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (e.gPw hU E) := by
  intro z
  exact (e.agA.contMDiffAt (hU.mem_nhds (E.symm z).property)).comp z
    (contMDiff_subtype_val.contMDiffAt.comp z E.symm.contMDiffAt)
noncomputable def f4H (hV : IsOpen V) :
    Qd C.carrier cZ where
  toFun := e.f4G hU E
  invFun := e.gPw hU E
  source := V
  target := univ
  map_source' _ _ := mem_univ _
  map_target' z _ := e.aoi.subset (mem_image_of_mem _ (E.symm z).property)
  left_inv' _ hx := e.z5z hU E hx
  right_inv' z _ := e.z5A hU E z
  open_source := hV
  open_target := isOpen_univ
  continuousOn_toFun := (e.myL hU E).continuousOn
  continuousOn_invFun := (e.myM hU E).continuous.continuousOn
@[simp] theorem afwA (hV : IsOpen V) :
    (e.f4H hU E hV).source = V := rfl
@[simp] theorem afwB (hV : IsOpen V) :
    (e.f4H hU E hV).target = univ := rfl
theorem qDC (hV : IsOpen V)
    (a : (⟨U, hU⟩ : TopologicalSpace.Opens A.carrier)) :
    e.f4H hU E hV (e.map a.val) = E a :=
  e.qDB hU E a
end PoincareMT.ak4
end
section
open Set Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ahm
variable {A : l5.{u}} (B : ahm A)
  (d : Qg (𝓡 3) (𝓡 3) A.carrier aBi ∞)
noncomputable def aDb : Qd A.carrier cZ :=
  d.toHomeomorph.toOpenPartialHomeomorph.trans
    (chartAt cZ (-(d (B.map 0))))
private theorem z58 (p : aBi) :
    (chartAt cZ (-p)).source = {p}ᶜ := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  change (stereographic' 3 (- -p)).source = {p}ᶜ
  simp
private theorem bVK (p : aBi) :
    (chartAt cZ (-p)).target = univ := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  change (stereographic' 3 (- -p)).target = univ
  simp
@[simp] theorem dWY : (B.aDb d).source = {B.map 0}ᶜ := by
  ext x
  simp [aDb, z58]
@[simp] theorem afwG : (B.aDb d).target = univ := by
  simp [aDb, bVK]
theorem qDn :
    Qn (𝓡 3) (𝓡 3) ∞ (B.aDb d) (B.aDb d).source := by
  apply contMDiffOn_chart.comp d.contMDiff.contMDiffOn
  intro x hx
  exact hx.2
theorem myz :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (B.aDb d).symm := by
  apply contMDiffOn_univ.mp
  change Qn (𝓡 3) (𝓡 3) ∞
    (d.symm ∘ (chartAt cZ (-(d (B.map 0)))).symm) univ
  apply d.symm.contMDiff.comp_contMDiffOn
  rw [← bVK (d (B.map 0))]
  exact contMDiffOn_chart_symm
theorem gPt :
    B.closedBallᶜ ⊆ (B.aDb d).source := by
  rw [B.dWY d]
  intro x hx hxp
  have hcenter : B.map 0 ∈ B.closedBall := mem_image_of_mem _ (by simp)
  exact hx (mem_singleton_iff.mp hxp ▸ hcenter)
theorem eAV {x : cZ}
    (hx : x ∈ ball 0 2) : B.map x ∈ (B.aDb d).source ↔ x ≠ 0 := by
  rw [B.dWY d]
  simp only [mem_compl_iff, mem_singleton_iff]
  exact not_congr ⟨fun h => B.tA.injOn hx (by simp) h, congrArg B.map⟩
theorem qDt {r : ℝ} (hr : r ≤ 2) :
    IsOpen (B.map '' ball (0 : cZ) r) := by
  have himage : (fun x : ball (0 : cZ) 2 => B.map x.1) ''
      (Subtype.val ⁻¹' ball (0 : cZ) r) =
      B.map '' ball (0 : cZ) r := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_image_of_mem _ hx
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, ball_subset_ball hr hx⟩, hx, rfl⟩
  rw [← himage]
  exact B.open_embedding.isOpenMap _ (isOpen_ball.preimage continuous_subtype_val)
theorem qDV {r : ℝ} (hr : 0 < r) :
    (B.map '' ball (0 : cZ) r)ᶜ ⊆ (B.aDb d).source := by
  rw [B.dWY d]
  intro x hx hxp
  have hcenter : B.map 0 ∈ B.map '' ball (0 : cZ) r :=
    mem_image_of_mem _ (mem_ball_self hr)
  exact hx (mem_singleton_iff.mp hxp ▸ hcenter)
theorem z59 {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) :
    Qj ((B.aDb d) '' (B.map '' ball (0 : cZ) r)ᶜ) := by
  let : CompactSpace A.carrier := d.toHomeomorph.symm.compactSpace
  exact (B.qDt hr2).isClosed_compl.isCompact.image_of_continuousOn
    ((B.aDb d).continuousOn.mono
      (B.qDV d hr))
theorem z6a (r : ℝ) :
    ((B.aDb d) '' (B.map '' ball (0 : cZ) r)ᶜ)ᶜ ⊆
      (B.aDb d) '' ((B.map '' ball (0 : cZ) r) \ {B.map 0}) := by
  intro y hy
  have hyt : y ∈ (B.aDb d).target := by simp
  have hxs := (B.aDb d).map_target hyt
  have hxy := (B.aDb d).right_inv hyt
  have apn : (B.aDb d).symm y ∈ B.map '' ball (0 : cZ) r := by
    by_contra hx
    exact hy ⟨(B.aDb d).symm y, hx, hxy⟩
  exact ⟨(B.aDb d).symm y,
    ⟨apn, by simpa only [B.dWY d, mem_compl_iff] using hxs⟩, hxy⟩
theorem qDM {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) :
    ¬Bornology.IsBounded ((B.aDb d) ''
      ((B.map '' ball (0 : cZ) r) \ {B.map 0})) := by
  intro hbounded
  apply NormedSpace.unbounded_univ ℝ cZ
  apply ((B.z59 d hr hr2).isBounded.union hbounded).subset
  intro y _
  by_cases hy : y ∈ (B.aDb d) '' (B.map '' ball (0 : cZ) r)ᶜ
  · exact Or.inl hy
  · exact Or.inr (B.z6a d r hy)
end PoincareMT.ahm
end
