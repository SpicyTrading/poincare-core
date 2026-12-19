/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Covering.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import PoincareCore.Part179
import PoincareCore.Part180
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => Diffeomorph
local notation:max "Qg" => MeasurableSpace
local notation:max "Qh" => IsCompact
local notation:max "Qi" => ConnectedSpace
local notation:max "Qj" => ContMDiffOn
local notation:max "Qk" => ContMDiff
local notation:max "Ql" => BorelSpace
local notation:max "Qm" => ContDiff
local notation:max "Qn" => ContinuousOn
local notation:max "Qo" => IntervalIntegrable
local notation:max "Qp" => IsLocalDiffeomorph
local notation:max "Qq" => IsContinuousRiemannianBundle
local notation:max "Qr" => DifferentiableAt
local notation:max "Qs" => IsCoveringMap
local notation:max "Qt" => ContMDiffAt
local notation:max "Qu" => Continuous
local notation:max "Qv" => MeasurableSet
local notation:max "Qw" => NormedAddCommGroup
local notation:max "Qx" => OpenPartialHomeomorph
local notation:max "Qy" => HasDerivAt
local notation:max "Qz" => ContDiffAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open CategoryTheory HomologicalComplex
open scoped Simplicial unitInterval
universe u
namespace PoincareMT.Proofs.M59
open M02.Topology
variable {E X : Type u} [Qb E] [Qb X]
  (p : C(E, X)) (hp : Qs p) (H : C(I × X, X))
  (hzero : ∀ x, H (0, x) = x) (x₀ : X) (hone : ∀ x, H (1, x) = x₀)
  (nT : ∀ t, H (t, x₀) = x₀)
include nT in
set_option backward.isDefEq.respectTransparency false in
theorem aePS :
    QuasiIso (SSet.chainComplexMap (TopCat.toSSet.map
      (TopCat.ofHom (g5d p hp H hzero x₀ hone)))
        akY.{u}) := by
  let equiv := (aePT p hp H hzero {x₀} hone
    (fun x hx t => by
      have hx' : x = x₀ := hx
      subst x
      exact nT t)).symm
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso (cjH equiv n).hom
  infer_instance
variable {J : Type u} [PartialOrder J] [Fintype J]
set_option backward.isDefEq.respectTransparency false in
theorem aePU
    (p : C(E, (aJm J).space)) (hp : Qs p)
    (s : Finset J) (v : J) (hv : v ∈ s) (hmin : ∀ j ∈ s, v ≤ j) :
    QuasiIso (SSet.chainComplexMap (cXN p s)
      akY.{u}) := by
  let p' := nI9 p s
  have hp' : Qs p' := hp.restrictPreimage (bpO s)
  let H := skh s v hv hmin
  let x₀ := gj1 s v hv
  let F := p' ⁻¹' {x₀}
  let : DiscreteTopology F := (hp' x₀).discreteTopology_fiber
  let e := aePV p' hp' H.toContinuousMap
    H.map_zero_left x₀ H.map_one_left
  have hret : QuasiIso (SSet.chainComplexMap
      (TopCat.toSSet.map (TopCat.ofHom (nJa e)))
        akY.{u}) :=
    aePS p' hp' H.toContinuousMap
      H.map_zero_left x₀ H.map_one_left
      (aePW s v hv hmin)
  let := aePX s v hv hmin p'
    (nJb s) e (fun _ => rfl) hret
  let T := (SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).obj akY
  have h := aePY p s
  change QuasiIso (T.map (cXN p s))
  rw [← h, Functor.map_comp]
  infer_instance
end PoincareMT.Proofs.M59
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Topology unitInterval
noncomputable section
namespace PoincareMT.Proofs.M59
open PoincareMT.Proofs.M02
def kEr {X : Type*} [Qb X]
    (n : Nat) [Nonempty (Fin n)] (x : X) :
    HomotopyGroup.Pi n (GenLoop (Fin 1) X x) GenLoop.const ≃*
      HomotopyGroup.Pi (n + 1) X x :=
  (HomotopyGroup.nIU x).trans
    (HomotopyGroup.reindex x (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)))
theorem aePt
    {X Y : Type*} [Qb X] [Qb Y]
    (n : Nat) [Nonempty (Fin n)] {x : X} {y : Y} (f : C(X, Y)) (h : f x = y)
    (a : HomotopyGroup.Pi n (GenLoop (Fin 1) X x) GenLoop.const) :
    kEr n y
      (beL (Fin n) (e7X (Fin 1) f h)
        (fBH (Fin 1) f h) a) =
      beL (Fin (n + 1)) f h (kEr n x a) := by
  refine Quotient.inductionOn a fun a => ?_
  change (⟦GenLoop.congr y finSumFinEquiv (GenLoop.genLoopGenLoopEquiv y
    (a2q (e7X (Fin 1) f h) (fBH (Fin 1) f h) a))⟧ :
    HomotopyGroup.Pi (n + 1) Y y) =
      ⟦a2q f h (GenLoop.congr x finSumFinEquiv (GenLoop.genLoopGenLoopEquiv x a))⟧
  rw [sjP, sjQ]
namespace b38
variable {S : Type*} [Qb S] [T2Space S] [LocallyCompactSpace S]
  (q : b38 (Fin 1) S)
def g4B {X : Type*} [Qb X]
    (n : Nat) [Nonempty (Fin n)] (x : X)
    (hpi : Subsingleton (HomotopyGroup.Pi n X x)) :
    HomotopyGroup.Pi n C(S, X) (ContinuousMap.const S x) ≃*
      HomotopyGroup.Pi (n + 1) X x :=
  (q.g4A x hpi).symm.trans (kEr n x)
theorem nIX
    {X Y : Type*} [Qb X] [Qb Y]
    (n : Nat) [Nonempty (Fin n)] {x : X} {y : Y}
    (g5b : Subsingleton (HomotopyGroup.Pi n X x))
    (jcL : Subsingleton (HomotopyGroup.Pi n Y y))
    (f : C(X, Y)) (h : f x = y)
    (a : HomotopyGroup.Pi n C(S, X) (ContinuousMap.const S x)) :
    q.g4B n y jcL
      (beL (Fin n) (cFO S f) (djf S f h) a) =
      beL (Fin (n + 1)) f h (q.g4B n x g5b a) := by
  let DX := q.g4A x g5b
  let DY := q.g4A y jcL
  let b := DX.symm a
  let B := beL (Fin n) (e7X (Fin 1) f h)
    (fBH (Fin 1) f h)
  have hD : DY (B b) = beL (Fin n) (cFO S f)
      (djf S f h) a := by
    change beL (Fin n) q.eGB q.eGC (B b) = _
    rw [sjR]
    change beL (Fin n) (cFO S f) _ (DX (DX.symm a)) = _
    rw [DX.apply_symm_apply]
  change kEr n y (DY.symm _) = _
  rw [← hD, DY.symm_apply_apply]
  exact aePt n f h b
end b38
end PoincareMT.Proofs.M59
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open CategoryTheory Limits HomologicalComplex
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.M59
open M02.Topology
variable (P02 : bLV.{u})
  {E : Type u} [Qb E]
  [Qd (Qa ℝ (Fin 3)) E]
  [Qe (𝓡 3) ∞ E] [T2Space E] [SecondCountableTopology E]
  [CompactSpace E] [SimplyConnectedSpace E]
  {X : Type u} [Qb X] [T2Space X]
  (p : C(E, X)) (hp : Qs p)
  (J : Type u) [PartialOrder J] [Finite J]
  (χ : nerve J ⟶ TopCat.toSSet.obj (TopCat.of X))
include P02 hp
set_option backward.isDefEq.respectTransparency false in
theorem aeNS
    (mK : QuasiIso (SSet.chainComplexMap
      (dH7 p (nerve J) χ) akY.{u}))
    (d : C(E, E)) (hd : p.comp d = p) :
    dri d = LinearMap.id := by
  classical
  let := Fintype.ofFinite J
  by_cases hid : d = ContinuousMap.id E
  · subst d
    change (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 3).obj
      akY).map (𝟙 (TopCat.of E))).hom = _
    exact congrArg (fun f : dq6 E ⟶ dq6 E => f.hom)
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 3).obj
        akY).map_id (TopCat.of E))
  let D := co8 p (nerve J) χ
  let F := SSet.normalizedChainComplexMap (kEm p (nerve J) χ d hd)
    akY
  let c := jcI (dH7 p (nerve J) χ)
  let hfinite (n : ℕ) := aeNT p hp J χ n
  let hfree (n : ℕ) := aeNU D n
  let afKX (n : ℕ) := aeNV D n
  let : QuasiIso c := (aeNW _).mpr mK
  let e (n : ℕ) := asIso (homologyMap c n)
  have enA : F ≫ c = c ≫ aju.map (TopCat.ofHom d) :=
    aeNX _ _ _ d
      (aeNY p (nerve J) χ d hd)
  have he (n : ℕ) : homologyMap F n ≫ (e n).hom =
      (e n).hom ≫ homologyMap (aju.map (TopCat.ofHom d)) n := by
    simpa only [homologyMap_comp, e, asIso_hom] using
      congrArg (fun f => homologyMap f n) enA
  let N := max 3 (Fintype.card J)
  have htop : (D.normalizedChainComplex akY).d (N + 1) N = 0 := by
    have hz := aeNZ p hp J χ (N + 1)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _))
    exact hz.eq_of_src _ _
  apply aeN0 P02 d
    (D.normalizedChainComplex akY) F e he N (Nat.le_max_left _ _) htop
  exact aeN1 p (nerve J) χ d hd
    (hp.aeN2 d (congrArg DFunLike.coe hd) hid) N
theorem aeNJ
    (mK : QuasiIso (SSet.chainComplexMap
      (dH7 p (nerve J) χ) akY.{u}))
    (d : C(E, E)) (hd : p.comp d = p) (x : E) (q : Path x (d x))
    (a : HomotopyGroup.Pi 3 E x) :
    aBg (n := 3) d rfl a =
      (dLI E 3).map q a :=
  aeN3 P02 d x q
    (aeNS P02 p hp J χ
      mK d hd) a
end PoincareMT.Proofs.M59
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Topology unitInterval
universe u
namespace PoincareMT
structure nIP where
  comparison : ∀ {M : Type u} [Qb M]
    [Qd lQ M] [Qe (𝓡 3) ∞ M]
    [T2Space M] [SecondCountableTopology M]
    (_compact : Qh (Set.univ : Set M))
    (_connected : IsConnected (Set.univ : Set M))
    (x : M) (_piTwo : Subsingleton (HomotopyGroup.Pi 2 M x)),
      HomotopyGroup.Pi 2 (yW (M := M)) (aky x) ≃*
        HomotopyGroup.Pi 3 M x
  naturality : ∀ {M N : Type u}
    [Qb M] [Qd lQ M] [Qe (𝓡 3) ∞ M]
    [T2Space M] [SecondCountableTopology M]
    [Qb N] [Qd lQ N] [Qe (𝓡 3) ∞ N]
    [T2Space N] [SecondCountableTopology N]
    (dQY : Qh (Set.univ : Set M)) (esD : IsConnected (Set.univ : Set M))
    (dBq : Qh (Set.univ : Set N)) (d7J : IsConnected (Set.univ : Set N))
    (x : M) (y : N)
    (dBr : Subsingleton (HomotopyGroup.Pi 2 M x))
    (dnh : Subsingleton (HomotopyGroup.Pi 2 N y))
    (f : C(M, N)) (_smooth : Qk (𝓡 3) (𝓡 3) ∞ f) (based : f x = y)
    (L : bto f)
    (alpha : HomotopyGroup.Pi 2 (yW (M := M)) (aky x)),
      comparison dBq d7J y dnh
        (aBg (n := 2) L.map (L.caT based) alpha) =
      aBg (n := 3) f based (comparison dQY esD x dBr alpha)
def kEh (q : aGf) : Prop :=
  ∀ {M : Type u} [Qb M]
    [Qd lQ M] [Qe (𝓡 3) ∞ M]
    [T2Space M] [SecondCountableTopology M]
    (_compact : Qh (Set.univ : Set M))
    (_connected : IsConnected (Set.univ : Set M))
    (x : M) (_piTwo : Subsingleton (HomotopyGroup.Pi 2 M x))
    (Gamma Delta : beX (M := M)),
      bvG q x Gamma → bvG q x Delta →
      (boF Gamma).Homotopic (boF Delta) →
        bCF Gamma = bCF Delta
noncomputable def aeM1
    (q : aGf) (C : nIP.{u}) (hfree : kEh.{u} q)
    {M : Type u} [Qb M]
    [Qd lQ M] [Qe (𝓡 3) ∞ M]
    [T2Space M] [SecondCountableTopology M]
    (hcompact : Qh (Set.univ : Set M)) (hconnected : IsConnected (Set.univ : Set M))
    (x : M) (hpi : Subsingleton (HomotopyGroup.Pi 2 M x)) : dQX q x where
  boE := C.comparison hcompact hconnected x hpi
  u1c := aeM2 hcompact hconnected x
  gw5 := aeMx q x
  oMF := aeM3 hcompact hconnected q x
  icK Gamma Delta ahj aOs :=
    ⟨hfree hcompact hconnected x hpi Gamma Delta ahj aOs,
      fun h => ⟨(sjK q x Gamma Delta ahj aOs h).choose⟩⟩
  u1d Gamma Delta ahj aOs h :=
    aeM4 q x Gamma Delta ahj aOs
      (hfree hcompact hconnected x hpi Gamma Delta ahj aOs h)
  u1e := aeMZ gjD.pole x
  u1f := aeM5 gjD.pole x hpi
noncomputable def aeM6
    (C : nIP.{u}) (hfree : kEh.{u} jcD) :
    aPQ.{u} where
  quotient := jcD
  core := aeM1 jcD C hfree
  postcomposition f hf := ⟨aeM7 f hf⟩
  oMH := aeM8
  naturality := C.naturality
  u1g := aeM9
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qi M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem sAA
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) {γ σ : ℝ → M}
    (hγ : g.og γ (Icc 0 1)) (hneq : γ 0 ≠ γ 1)
    (hmin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist (γ 0) (γ 1))
    (hσ : Qt 𝓘(ℝ, ℝ) (𝓡 n) ∞ σ 0) (hσ0 : σ 0 = γ 1) :
    ∃ u : ℝ → ℝ, u 0 = Real.cosh (g.edist (γ 0) (σ 0)).toReal ∧
      (∀ᶠ s in 𝓝 0, Real.cosh (g.edist (γ 0) (σ s)).toReal ≤ u s) ∧
      Qy u
        (Real.sinh (g.edist (γ 0) (γ 1)).toReal / (g.edist (γ 0) (γ 1)).toReal *
          g.inner (γ 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 1 1)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) σ 0 1)) 0 := by
  obtain ⟨v, ayF, j4, hv⟩ :=
    g.kH4 D hcomplete hγ hneq hmin hσ hσ0
  let d : ℝ := (g.edist (γ 0) (γ 1)).toReal
  have hd : 0 < d := by
    let := g.toMetricSpace
    exact dist_pos.mpr hneq
  have hv0 : v 0 = d ^ 2 := by simpa only [hσ0] using ayF
  have yT : Real.sqrt (v 0) = d := by rw [hv0, Real.sqrt_sq hd.le]
  refine ⟨fun s => Real.cosh (Real.sqrt (v s)), ?_, ?_, ?_⟩
  · dsimp only
    rw [ayF, Real.sqrt_sq ENNReal.toReal_nonneg]
  · filter_upwards [j4] with s hs
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.le_sqrt ENNReal.toReal_nonneg (le_trans (sq_nonneg _) hs)).mpr hs
  · have hs := hv.sqrt (by rw [hv0]; exact pow_ne_zero 2 (ne_of_gt hd))
    have hc := hs.cosh
    rw [yT] at hc
    convert! hc using 1
    dsimp [d] at *
    field_simp
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter Topology
open Poincare.GromovHausdorff
universe u
namespace Poincare.apI
theorem ssE
    {X : ℕ → axe.{u}} {Y : axe.{u}}
    [∀ j, ProperSpace (X j).carrier] [ProperSpace Y.carrier]
    {κ L ρ b cap c c' : ℝ} (hκ : 0 < κ)
    (hL : 0 < L) (hρ : 0 < ρ) (hρb : ρ < κ * b / 2)
    (bBN : b ≤ cap) (aMU : ρ + b < L)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) (hpos : ∀ j, 0 < L + δ j)
    (S : beS
      (fun j => (asB (X j) (L + δ j) (hpos j)).toaxe)
      (asB Y L hL).toaxe)
    (u : ∀ j, (asB (X j) (L + δ j) (hpos j)).carrier)
    (u0 : (asB Y L hL).carrier) (hu : S.bj2 u u0)
    (hbound : ∀ j, dist (X j).base (u j).val ≤ ρ)
    (hc : 0 ≤ c) (hcc' : c' < c) (B : Y.carrier → ℝ)
    (hmax : ∀ p : Y.carrier, ∀ a : ℝ, 0 ≤ a → 2 * a ≤ cap →
      (∀ y : Y.carrier, 0 < dist p y → dist p y < 2 * a →
        aNs c' p y) → a ≤ B p)
    (cj4 : ∀ y : Y.carrier, y ≠ Y.base → κ * B y ≤ dist y Y.base)
    (ha : Tendsto (fun j => aoR c b (u j).val) atTop (𝓝 0)) :
    u0.val = Y.base := by
  have hb : 0 < b := pos_of_mul_pos_right (by linarith only [hρ, hρb] : 0 < κ * b) hκ.le
  have nM4 : dist Y.base u0.val ≤ ρ :=
    le_of_tendsto (S.e8G u u0 hu) (Eventually.of_forall hbound)
  have aLC := nM5
    hL δ hδ hpos S u u0 hu hc hcc'
    (show dist Y.base u0.val + b < L by linarith only [nM4, aMU]) ha
  have kF : b / 2 ≤ B u0.val := by
    apply hmax u0.val (b / 2) (by linarith only [hb])
      (by linarith only [bBN])
    intro y hy hyb
    exact aLC y hy (by linarith only [hyb])
  by_contra hne
  have nM6 := cj4 u0.val hne
  rw [dist_comm] at nM6
  have abK := mul_le_mul_of_nonneg_left kF hκ.le
  linarith only [abK, nM6, nM4, hρb]
theorem ssF
    {X : ℕ → axe.{u}} {Y : axe.{u}}
    [∀ j, ProperSpace (X j).carrier] [ProperSpace Y.carrier]
    {κ L ρ b cap c c' : ℝ} (hκ : 0 < κ)
    (hL : 0 < L) (hρ : 0 < ρ) (hρb : ρ < κ * b / 2)
    (bBN : b ≤ cap) (aMU : ρ + b < L)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) (hpos : ∀ j, 0 < L + δ j)
    (S : beS
      (fun j => (asB (X j) (L + δ j) (hpos j)).toaxe)
      (asB Y L hL).toaxe)
    (u : ∀ j, (asB (X j) (L + δ j) (hpos j)).carrier)
    (hbound : ∀ j, dist (X j).base (u j).val ≤ ρ)
    (hc : 0 ≤ c) (hcc' : c' < c) (B : Y.carrier → ℝ)
    (hmax : ∀ p : Y.carrier, ∀ a : ℝ, 0 ≤ a → 2 * a ≤ cap →
      (∀ y : Y.carrier, 0 < dist p y → dist p y < 2 * a →
        aNs c' p y) → a ≤ B p)
    (cj4 : ∀ y : Y.carrier, y ≠ Y.base → κ * B y ≤ dist y Y.base)
    (ha : Tendsto (fun j => aoR c b (u j).val) atTop (𝓝 0)) :
    Tendsto (fun j => dist (X j).base (u j).val) atTop (𝓝 0) := by
  have hb : 0 < b := pos_of_mul_pos_right (by linarith only [hρ, hρb] : 0 < κ * b) hκ.le
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra hnot
  have cF2 : ¬ ∀ᶠ j in atTop, dist (X j).base (u j).val < ε := by
    intro ae3
    apply hnot
    filter_upwards [ae3] with j hj
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hj
  obtain ⟨φ, hφ, e8H⟩ := Filter.extraction_of_frequently_atTop
    (Filter.not_eventually.mp cF2)
  let C : aIy.{u} := asB Y L hL
  let σ := (ρ + L) / 2
  have hρL : ρ < L := by linarith only [hb, aMU]
  have hρσ : ρ < σ := by dsimp [σ]; linarith only [hρL]
  have hσL : σ < L := by dsimp [σ]; linarith only [hρL]
  have hcompact : Qh (Metric.closedBall C.base σ) :=
    g6s Y hL C.base
      (by change dist Y.base Y.base + σ < L; simpa only [dist_self, zero_add] using hσL)
  let Sφ := S.comp φ hφ.tendsto_atTop
  obtain ⟨_, _, u0, _, ψ, hψ, hu0⟩ :=
    e8I Sφ hρσ hcompact
      (fun j => u (φ j)) (fun j => hbound (φ j))
  let S' := Sφ.comp ψ hψ.tendsto_atTop
  have aV7 : Tendsto (fun j => φ (ψ j)) atTop atTop :=
    hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have heq : u0.val = Y.base :=
    ssE
      hκ hL hρ hρb bBN aMU (fun j => δ (φ (ψ j))) (hδ.comp aV7)
      (fun j => hpos (φ (ψ j))) S' (fun j => u (φ (ψ j))) u0 hu0
      (fun j => hbound (φ (ψ j))) hc hcc' B hmax cj4 (ha.comp aV7)
  have hrad : Tendsto (fun j => dist (X (φ (ψ j))).base (u (φ (ψ j))).val)
      atTop (𝓝 0) := by
    have h := S'.e8G (fun j => u (φ (ψ j))) u0 hu0
    change Tendsto (fun j => dist (X (φ (ψ j))).base (u (φ (ψ j))).val)
      atTop (𝓝 (dist Y.base u0.val)) at h
    simpa only [heq, dist_self] using h
  have hεle : ε ≤ (0 : ℝ) := ge_of_tendsto hrad
    (Eventually.of_forall (fun j => le_of_not_gt (e8H (ψ j))))
  exact (not_le_of_gt hε) hεle
end Poincare.apI
end
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
theorem nM3 (n : ℕ) {κ r R : ℝ}
    (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hrR : r ≤ R) :
    akE n κ r ≤ akE n κ R := by
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (Nat.cast_nonneg n) (cF1 n))
  apply intervalIntegral.integral_mono_interval le_rfl hr hrR _
    (d2D n κ 0 R)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact pow_nonneg (d2E hκ ht.1.le) _
variable {n : ℕ} {M : Type*} [Qb M]
  [Qg M] [Ql M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [PreconnectedSpace M]
theorem ssD
    (g : RiemannianMetric n M) (p : M) (hn : 1 ≤ n)
    {κ : ℝ} (hκ : 0 ≤ κ) (hcomplete : mC g) (D : aO g)
    (m5 : ∀ x (v : Qc (𝓡 n) x),
      -(((n : ℝ) - 1) * κ) * g.inner x v v ≤ D.e4 x v v)
    {r : ℝ} (hr : 0 < r) :
    g.e6.real (g.ball p r) ≤ akE n κ r := by
  let : MetricSpace M := g.toMetricSpace
  let : ProperSpace M := g.a0j hcomplete
  let : SecondCountableTopology M := g.secondCountableTopology
  have hcompact : Qh (closure (g.ball p (r + 1))) := by
    rw [← g.toMetricSpace_ball]
    exact (isCompact_closedBall p (r + 1)).of_isClosed_subset
      isClosed_closure Metric.closure_ball_subset_closedBall
  obtain ⟨hmono, hlim⟩ := g.gkQ p hn
    (show 0 < r + 1 by linarith) hκ hcompact D (fun x _ => m5 x)
  have hratio : g.e6 (g.ball p r) / ENNReal.ofReal (akE n κ r) ≤ 1 := by
    apply ge_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs
    exact hmono ⟨hs.1, by linarith [hs.2]⟩ ⟨hr, by linarith⟩ hs.2.le
  have hpos := bl1 hn hκ hr
  have hvol := mul_le_mul' hratio (le_refl (ENNReal.ofReal (akE n κ r)))
  rw [ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne'
    ENNReal.ofReal_ne_top, one_mul] at hvol
  simpa only [Measure.real, ENNReal.toReal_ofReal hpos.le] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
theorem gkG
    (g : RiemannianMetric n M) (p : M) (hn : 1 ≤ n)
    (hcomplete : mC g) (D : aO g)
    (hsec : ∀ x (v w : Qc (𝓡 n) x), -1 ≤ D.oH x v w)
    {r : ℝ} (hr : 0 < r) :
    g.e6.real (g.ball p r) ≤ akE n 1 r := by
  exact g.ssD p hn (by norm_num)
    hcomplete D
    (fun x v => D.e8A
      x 1 (hsec x) v) hr
end PoincareMT.RiemannianMetric
end
section
open Set MeasureTheory PoincareMT
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology
universe u
theorem PoincareMT.aO.syj
    (m : ℕ) (hm : 1 ≤ m) {ℓ V H C L : ℝ}
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hV : 0 ≤ V) (hH : 0 ≤ H)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (N : ℕ) :
    ∃ α B : ℝ, 0 < α ∧ 0 < B ∧
      (∀ r : ℝ, 0 < r → ∀ t ∈ Icc (3 * (ℓ * r) / 64) (15 * (ℓ * r) / 128),
        2 * H / r ≤ α / t) ∧
      ∀ (M : Type u) [TopologicalSpace M]
        [MeasurableSpace M] [BorelSpace M] [T3Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin (m + 2))) M]
        [IsManifold (𝓡 (m + 2)) ∞ M]
        (g : RiemannianMetric (m + 2) M) (D : aO g)
        (f : M → ℝ) (hf : ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, ℝ) ∞ f)
        (r : ℝ), 0 < r →
        let a := 3 * (ℓ * r) / 64
        let b := 5 * (ℓ * r) / 64
        let I := Ioo (0 : ℝ) (ℓ * r / 8)
        IsProperMap (I.restrictPreimage f) →
        (∀ x, f x ∈ I → mfderiv (𝓡 (m + 2)) 𝓘(ℝ, ℝ) f x ≠ 0) →
        ∀ K : M → ℝ, ContinuousOn K (g.ahS hf) →
        (∀ x ∈ f ⁻¹' Icc a (3 * b / 2), 0 ≤ K x) →
        (∀ x ∈ f ⁻¹' Icc a (3 * b / 2),
          ∀ v w : TangentSpace (𝓡 (m + 2)) x, -K x ≤ D.oH x v w) →
        (∀ t ∈ Icc a (3 * b / 2), g.aTd hf t ≤ V * r ^ (m + 1)) →
        (∀ x ∈ f ⁻¹' Icc a (3 * b / 2), ∀ v : TangentSpace (𝓡 (m + 2)) x,
          D.k8 f x v v ≤ (H / r) * g.inner x v v) →
        (∀ x ∈ f ⁻¹' Icc a (3 * b / 2),
          1 / 2 ≤ g.cV x (g.gradient f x) ∧
            g.cV x (g.gradient f x) ≤ 1) →
        let U := g.ahS hf
        letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2) :=
          ⟨finrank_euclideanSpace_fin⟩
        let (t : ℝ) := ahu hf U (g.atu hf) (m + 1) t
        letI (t : ℝ) := alx hf U (g.atu hf) (m + 1) t
        (∀ t ∈ Icc a (3 * b / 2),
          Nat.card (ConnectedComponents (akZ f U t)) ≤ N) →
        (∀ t ∈ Icc a (3 * b / 2), ∀ p : akZ f U t,
          let gL := RiemannianMetric.arI hf U (g.atu hf) t g
          (∫ z, max 0 ((gL.aFF p).abj.aF z)
            ∂(gL.aFF p).e6) ≤
          C * ((L * r) ^ (m - 1) + ∫ z, D.bVD f K (α / t)
            (aai f U t z) ∂(gL.aFF p).e6)) →
        (∫ x in f ⁻¹' Icc a b, max 0 (D.aF x) ∂g.e6) ≤
          B * (r ^ m + ∫ x in f ⁻¹' Icc a (3 * b / 2), K x ∂g.e6) := by
  obtain ⟨α, hα, syk, nOI⟩ :=
    Poincare.apI.sx8 (m + 1) hℓ hℓ1 hV hH
  let Q := α * C + ((m + 2 : ℕ) : ℝ) ^ 2
  let P := α * C * (((m + 1 : ℕ) : ℝ) * (1 + α) * α ^ 3 + α ^ 2) +
    ((m + 1 : ℕ) : ℝ) * (α ^ 2 + α ^ 3)
  let T := 3 * α * C * (N : ℝ) * L ^ (m - 1) + 2 * P + 4 * α
  let B := 1 + 2 * Q + T
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  refine ⟨α, B, hα, by dsimp [B]; positivity,
    fun r hr t ht => (nOI r hr t ht).2, ?_⟩
  intro M _ _ _ _ _ _ g D f hf r hr
  dsimp only
  let a := 3 * (ℓ * r) / 64
  let b := 5 * (ℓ * r) / 64
  let I := Ioo (0 : ℝ) (ℓ * r / 8)
  intro kZ hreg K hKc hK hsec aeW agQ oM
  let U := g.ahS hf
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2) :=
    ⟨finrank_euclideanSpace_fin⟩
  let (t : ℝ) := ahu hf U (g.atu hf) (m + 1) t
  let (t : ℝ) := alx hf U (g.atu hf) (m + 1) t
  intro hcount hind
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by dsimp [a, b]; nlinarith [mul_pos hℓ hr]
  have abC : Icc a (3 * b / 2) ⊆ I := by
    intro t ht
    change 0 < t ∧ t < ℓ * r / 8
    dsimp [a, b] at ht
    constructor <;> nlinarith [mul_pos hℓ hr, ht.1, ht.2]
  have apA (t : ℝ) (ht : t ∈ Icc a (3 * b / 2)) :
      V * r ^ (m + 1) ≤ α * t ^ (m + 1) ∧ 2 * H / r ≤ α / t := by
    apply nOI r hr t
    constructor
    · exact ht.1
    · dsimp [a, b] at ht
      linarith [ht.2]
  have g66 (t : ℝ) (ht : t ∈ Icc a (3 * b / 2)) (x : M) (hfx : f x = t)
      (v : TangentSpace (𝓡 (m + 2)) x) :
      D.k8 f x v v / Real.sqrt (D.aiZ f x) ≤
        (α / t) * g.inner x v v := by
    have hx : x ∈ f ⁻¹' Icc a (3 * b / 2) := by simpa only [mem_preimage, hfx] using ht
    have hs : 1 / 2 ≤ Real.sqrt (D.aiZ f x) := (oM x hx).1
    have agR : 0 < Real.sqrt (D.aiZ f x) := lt_of_lt_of_le (by norm_num) hs
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m + 2)) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have hinner : 0 ≤ g.inner x v v := by
      change 0 ≤ inner ℝ v v
      exact real_inner_self_nonneg
    have aq1 : (H / r) * g.inner x v v ≤
        ((2 * H / r) * g.inner x v v) * Real.sqrt (D.aiZ f x) := by
      have hh := mul_le_mul_of_nonneg_left hs
        (by positivity : 0 ≤ (2 * H / r) * g.inner x v v)
      calc
        _ = (2 * H / r * g.inner x v v) * (1 / 2) := by ring
        _ ≤ _ := hh
    calc
      _ ≤ ((H / r) * g.inner x v v) / Real.sqrt (D.aiZ f x) :=
        div_le_div_of_nonneg_right (agQ x hx v) agR.le
      _ ≤ (2 * H / r) * g.inner x v v := (div_le_iff₀ agR).mpr aq1
      _ ≤ _ := mul_le_mul_of_nonneg_right (apA t ht).2 hinner
  have hbound := D.sxh
    hf isOpen_Ioo kZ hreg ha hab (by omega) hα hC
    (pow_nonneg (mul_nonneg hL hr.le) _) N abC hKc hK hsec
    (fun t ht => (aeW t ht).trans (apA t ht).1)
    (fun t ht x hfx v _ => g66 t ht x hfx v)
    (fun x hx => ⟨syk.trans (oM x hx).1, (oM x hx).2⟩)
    hcount hind
  have hbr : 3 * b / 2 ≤ r := by
    have hh := mul_le_mul_of_nonneg_right hℓ1 hr.le
    dsimp [b]
    nlinarith
  have zL := Poincare.apI.sx9
    hm hα.le hC hL hP (by dsimp [b]; positivity) hbr N
  let J := ∫ x in f ⁻¹' Icc a (3 * b / 2), K x ∂g.e6
  have hJ : 0 ≤ J := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem ((isClosed_Icc.preimage hf.continuous).measurableSet)] with x hx
    exact hK x hx
  have ckh : 0 ≤ r ^ m := pow_nonneg hr.le m
  change _ ≤ B * (r ^ m + J)
  change _ ≤ 2 * Q * J + 3 * α * C * ((N : ℝ) * (L * r) ^ (m - 1)) * b +
    2 * P * (3 * b / 2) ^ m + 4 * α * b ^ m at hbound
  change _ ≤ T * r ^ m at zL
  calc
    _ ≤ 2 * Q * J + T * r ^ m := by linarith only [hbound, zL]
    _ ≤ B * (r ^ m + J) := by
      dsimp [B]
      nlinarith [mul_nonneg hT hJ, mul_nonneg hQ ckh]
end
section
noncomputable section
open Set Function
open scoped Manifold ContDiff InnerProductSpace
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
def a2T (x : Plane) : ℝ := (‖x‖ ^ 2 - 1) * (4 - ‖x‖ ^ 2)
theorem eq8 :
    Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ a2T := by
  apply contMDiff_iff_contDiff.mpr
  exact ((contDiff_norm_sq ℝ).sub contDiff_const).mul
    (contDiff_const.sub (contDiff_norm_sq ℝ))
theorem csL (x : Plane) :
    0 < a2T x ↔ x ∈ aaP := by
  have hn := norm_nonneg x
  change 0 < (‖x‖ ^ 2 - 1) * (4 - ‖x‖ ^ 2) ↔ 1 < ‖x‖ ∧ ‖x‖ < 2
  constructor
  · intro h
    rcases mul_pos_iff.mp h with h | h <;> constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    apply mul_pos <;> nlinarith
theorem owp {a : Plane} (ha : ‖a‖ = 1 ∨ ‖a‖ = 2) :
    Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) a2T a) := by
  suffices hs : Surjective (fderiv ℝ a2T a) by
    simpa only [mfderiv_eq_fderiv, TangentSpace] using hs
  have hd := ((hasStrictFDerivAt_norm_sq a).hasFDerivAt.sub_const 1).mul
    ((hasFDerivAt_const (4 : ℝ) a).sub (hasStrictFDerivAt_norm_sq a).hasFDerivAt)
  have heq : fderiv ℝ a2T a a =
      (5 - 2 * ‖a‖ ^ 2) * (2 * ‖a‖ ^ 2) := by
    have h := congrArg (fun L : Plane →L[ℝ] ℝ => L a) hd.fderiv
    change fderiv ℝ a2T a a = _ at h
    rw [h]
    simp only [add_apply, smul_apply, sub_apply, zero_apply, smul_eq_mul,
      innerSL_apply_apply, real_inner_self_eq_norm_sq, Pi.sub_apply]
    ring
  have hn : fderiv ℝ a2T a a ≠ 0 := by
    rw [heq]
    rcases ha with ha | ha <;> norm_num [ha]
  intro y
  refine ⟨(y / fderiv ℝ a2T a a) • a, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn]
theorem uln {a : Plane}
    (ha : ‖a‖ = 1 ∨ ‖a‖ = 2) :
    ∃ e : Qx Plane Plane,
      a ∈ e.target ∧
      Qj (𝓡 2) (𝓡 2) ∞ e e.source ∧
      Qj (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
      (e.symm a) 0 = 0 ∧
      ∀ z ∈ e.source, e z ∈ aaP ↔ 0 < z 0 := by
  obtain ⟨φ, haφ, hφ, hφi, fO, -⟩ :=
    Poincare.Manifold.kFY
      (n := 1) (by simp : Module.finrank ℝ Plane = 1 + 1)
      eq8 a 0 (owp ha)
  refine ⟨φ.symm, haφ, hφi, hφ, ?_, ?_⟩
  · change φ a 0 = 0
    rw [fO a haφ, sub_zero]
    rcases ha with ha | ha <;> norm_num [a2T, ha]
  · intro z hz
    have h := fO (φ.symm z) (φ.map_target hz)
    rw [φ.right_inv hz, sub_zero] at h
    rw [← csL, ← h]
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
theorem uli (g : RiemannianMetric 2 Plane) (p : Plane) :
    ∃ (e : Qx Plane Plane) (R : ℝ)
      (G : RiemannianMetric 2 Plane) (_DG : aO G),
      0 < R ∧ Metric.ball 0 R ⊆ e.source ∧ e 0 = p ∧
      Qj (𝓡 2) (𝓡 2) ∞ e e.source ∧
      Qj (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
      (∀ x ∈ Metric.ball 0 R, G.jd x = g.c7 e x) ∧
      (∀ x ∈ Metric.ball 0 R, ∀ v : Plane,
        (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ G.jd x v v ∧
          G.jd x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2) ∧
      ∀ x w : Plane, G.jd x x w = inner ℝ x w := by
  obtain ⟨e, he0, hep, he, hei, afr, hB0, -⟩ :=
    g.jjD p
  let B₀ : Plane →L[ℝ] Plane →L[ℝ] ℝ := innerSL ℝ
  have hBc := (g.aii
    (he.contMDiffAt (e.open_source.mem_nhds he0))).continuousAt
  have iJ : ∀ᶠ x in 𝓝 (0 : Plane), ‖g.c7 e x - B₀‖ < 1 / 2 := by
    have h := hBc.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2))
    simpa only [Metric.mem_ball, dist_eq_norm, hB0, B₀] using h
  obtain ⟨s, hs, cQ⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.open_source.mem_nhds he0) iJ)
  have hsub : Metric.ball (0 : Plane) s ⊆ e.source := fun x hx => (cQ hx).1
  have hB : ContDiffOn ℝ ∞ (g.c7 e) (Metric.ball 0 s) :=
    fun x hx => (g.aii
      (he.contMDiffAt (e.open_source.mem_nhds (hsub hx)))).contDiffWithinAt
  have hbound (x : Plane) (hx : x ∈ Metric.ball 0 s) (v : Plane) :
      (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ g.c7 e x v v ∧
        g.c7 e x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2 := by
    have hn := (g.c7 e x - B₀).le_opNorm₂ v v
    change |g.c7 e x v v - inner ℝ v v| ≤
      ‖g.c7 e x - B₀‖ * ‖v‖ * ‖v‖ at hn
    rw [real_inner_self_eq_norm_sq] at hn
    have zL : |g.c7 e x v v - ‖v‖ ^ 2| ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 :=
      hn.trans (by
        calc
          _ = ‖g.c7 e x - B₀‖ * ‖v‖ ^ 2 := by ring
          _ ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (cQ hx).2.le (sq_nonneg _))
    constructor <;> nlinarith [abs_le.mp zL, sq_nonneg ‖v‖]
  obtain ⟨G, DG, heq, ahv⟩ := abq.fa2
    (by positivity : 0 < s / 2) (by linarith : s / 2 < 3 * s / 4)
    (by linarith : 3 * s / 4 < s) (g.c7 e) hB
    (fun _ _ v w => g.symm _ _ _)
    (fun x hx v hv => (mul_pos (by norm_num : (0 : ℝ) < 1 / 4)
      (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hbound x hx v).1)
    (fun x hx w => afr x (hsub hx) w)
  have kF : Metric.ball (0 : Plane) (s / 2) ⊆ Metric.ball 0 s :=
    Metric.ball_subset_ball (by linarith)
  refine ⟨e, s / 2, G, DG, by positivity, kF.trans hsub, hep, he, hei,
    fun x hx => heq x (Metric.ball_subset_closedBall hx), ?_, ahv⟩
  intro x hx v
  rw [heq x (Metric.ball_subset_closedBall hx)]
  exact hbound x (kF hx) v
theorem ujh (g : RiemannianMetric 2 Plane) (p : Plane) :
    ∃ (e : Plane → Plane) (r : ℝ) (h : RiemannianMetric 2 Plane) (Dh : aO h),
      0 < r ∧ e 0 = p ∧ Qj (𝓡 2) (𝓡 2) ∞ e (Metric.ball 0 r) ∧
      (∀ x ∈ Metric.ball 0 r, (mfderiv (𝓡 2) (𝓡 2) e x).IsInvertible) ∧
      (∀ x ∈ Metric.ball 0 r, h.jd x = g.c7 e x) ∧
      ∀ x ∈ Metric.ball 0 r, ∀ i : Fin 2,
        Dh.laplacian (fun y : Plane => y i) x = 0 := by
  obtain ⟨e, R, G, DG, hR, hsource, hep, he, -, d7, hell, afr⟩ :=
    uli g p
  obtain ⟨K, hK, kq⟩ := DG.n2r
    (isCompact_closedBall (0 : Plane) R)
  obtain ⟨r, C, H, hr, -, -, dAv⟩ :=
    RiemannianMetric.nZV (by norm_num : 2 ≤ 2) hR hK.le
  obtain ⟨F, hmap⟩ := dAv G DG hell afr
    (fun x hx => kq x (Metric.ball_subset_closedBall hx))
  let E : Plane → Plane := e ∘ F.e
  have hEs : Qj (𝓡 2) (𝓡 2) ∞ E (Metric.ball 0 (2 * r)) :=
    he.comp F.he (fun x hx => hsource (hmap hx))
  have oxd (x : Plane) (hx : x ∈ Metric.ball 0 (2 * r)) :
      F.h.jd x = g.c7 E x := by
    ext v w
    rw [F.bEK x hx]
    have h7t := he.contMDiffAt (e.open_source.mem_nhds (hsource (hmap hx)))
    have ulj := h7t.mdifferentiableAt (by simp)
    have ulk := (contMDiffOn_iff_contDiffOn.mp F.he).contDiffAt
      (Metric.isOpen_ball.mem_nhds hx) |>.differentiableAt (by simp)
    rw [← g.c7r ulj ulk
      (Filter.EventuallyEq.rfl : (e : Plane → Plane) ∘ F.e =ᶠ[𝓝 x] E) v w]
    change G.inner (F.e x) (mfderiv (𝓡 2) (𝓡 2) F.e x v)
      (mfderiv (𝓡 2) (𝓡 2) F.e x w) = _
    rw [mfderiv_eq_fderiv]
    change G.jd (F.e x) (fderiv ℝ F.e x v) (fderiv ℝ F.e x w) = _
    rw [d7 _ (hmap hx)]
  refine ⟨E, 2 * r, F.h, F.D', by positivity, ?_, hEs, ?_, oxd, F.c7H⟩
  · change e (F.e 0) = p
    rw [F.he0, hep]
  · intro x hx
    apply g.jjY
    intro v hv
    rw [← oxd x hx]
    exact F.h.pos x v hv
end PoincareMT.agK
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Topology
namespace PoincareMT.adL
theorem yEq
    {X Y : Type*} [Qb X] [UniformSpace Y] [T2Space Y]
    (g : ℕ → X → Y) (Q : ℕ → Set X)
    (hcover : ∀ x, ∃ i, Q i ∈ 𝓝 x)
    (aV7 : ∀ K : Set X, Qh K → ∃ i, K ⊆ Q i)
    (f : ∀ i, Q i → Y) (hf : ∀ i, Qu (f i))
    (hconv : ∀ i, TendstoUniformly (fun k (x : Q i) ↦ g k x.val) (f i) atTop) :
    ∃ F : X → Y, Qu F ∧
      ∀ K : Set X, Qh K → TendstoUniformlyOn g F atTop K := by
  classical
  choose j hj using hcover
  let F (x : X) := f (j x) ⟨x, mem_of_mem_nhds (hj x)⟩
  have heq (i : ℕ) (x : Q i) : F x.val = f i x :=
    tendsto_nhds_unique ((hconv (j x.val)).tendsto_at
      ⟨x.val, mem_of_mem_nhds (hj x.val)⟩) ((hconv i).tendsto_at x)
  refine ⟨F, ?_, ?_⟩
  · apply continuous_of_cover_nhds (fun x ↦ ⟨j x, hj x⟩)
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    have hres : (Q i).domRestrict F = f i := funext (heq i)
    rw [hres]
    exact hf i
  · intro K hK
    obtain ⟨i, hi⟩ := aV7 K hK
    apply TendstoUniformlyOn.mono (s := Q i) _ hi
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    have hres : F ∘ (Subtype.val : Q i → X) = f i := funext (heq i)
    rw [hres]
    exact hconv i
end PoincareMT.adL
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology NNReal
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qg M] [Ql M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M]
  {K : oz n M} {S : afq K}
theorem yCF
    (G : ahf S) (P : agf K)
    (q : ℕ → G.limit.carrier.carrier) (a : ℕ → Qa ℝ (Fin n))
    (r α β : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hα : ∀ i, 0 < α i)
    (hαβ : ∀ i, α i ≤ β i)
    (lC : ∀ i, Metric.closedBall (a i) (2 * r i) ⊆
      (chartAt (Qa ℝ (Fin n)) (q i)).target) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ f : ∀ i, (Metric.closedBall (a i) (r i) ×ˢ Icc (α i) (β i)) → ℝ,
        (∀ i, Qu (f i)) ∧ ∀ i,
          TendstoUniformly
            (fun k z => G.aA5 (σ k)
              ((chartAt (Qa ℝ (Fin n)) (q i)).symm z.val.1) z.val.2)
            (f i) atTop := by
  let X (i : ℕ) := Metric.closedBall (a i) (r i) ×ˢ Icc (α i) (β i)
  let (i : ℕ) : CompactSpace (X i) := isCompact_iff_compactSpace.mp
    ((isCompact_closedBall (a i) (r i)).prod isCompact_Icc)
  choose D C hC adX using fun i =>
    G.eWF P (q i)
      (hr i) (hα i) (hαβ i) (lC i)
  apply adL.p4S
    (fun i k (z : X i) => G.aA5 k
      ((chartAt (Qa ℝ (Fin n)) (q i)).symm z.val.1) z.val.2)
    D (0 : ℝ) (fun i => Icc 0 (C i)) (fun _ => isCompact_Icc)
  intro i
  filter_upwards [adX i] with k hk
  exact ⟨fun x y => hk.1 x.property y.property, fun z => hk.2 z.val z.property⟩
end PoincareMT.ahf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff NNReal
universe u
namespace PoincareMT.aUH
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qg M] [Ql M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M]
  {K : oz n M} {s : ℝ} (R : aUH K s)
theorem p4a (p : M) (τ : ℝ)
    (e : Qx (Qa ℝ (Fin n)) M)
    (x : Qa ℝ (Fin n)) (i : Fin n) :
    R.eWI p τ e i x =
      -(∑ j, aO.Dirichlet.as3 (R.flow.metric (-τ)) e x i j *
        fderiv ℝ (fun y => aat K.flow 0 p (e y) (s * τ)) x
          (EuclideanSpace.single j 1)) := by
  have h := aO.Dirichlet.cYh
    (g := R.flow.metric (-τ)) e x
    (fderiv ℝ (fun y => aat K.flow 0 p (e y) (s * τ)) x)
    (EuclideanSpace.proj i)
  simp only [PiLp.proj_apply, PiLp.single_apply, mul_ite, mul_one, mul_zero] at h
  simp_rw [Finset.sum_ite_irrel] at h
  simp only [Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  unfold eWI
  rw [neg_mul, ← h]
theorem yBi
    (p : M) (τ : ℝ) (e : Qx (Qa ℝ (Fin n)) M)
    {O : Set (Qa ℝ (Fin n))} (hO : IsOpen O) {L : ℝ≥0}
    (hlip : LipschitzOnWith L
      (fun y => aat K.flow 0 p (e y) (s * τ)) O)
    {C : ℝ} (hC : 0 ≤ C)
    (hcoeff : ∀ x ∈ O, ∀ i j, |aO.Dirichlet.as3
      (R.flow.metric (-τ)) e x i j| ≤ C)
    {x : Qa ℝ (Fin n)} (hx : x ∈ O) (i : Fin n) :
    |R.eWI p τ e i x| ≤ (n : ℝ) * C * L := by
  rw [R.p4a, abs_neg]
  calc
    _ ≤ ∑ j, |aO.Dirichlet.as3 (R.flow.metric (-τ)) e x i j *
        fderiv ℝ (fun y => aat K.flow 0 p (e y) (s * τ)) x
          (EuclideanSpace.single j 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, C * (L : ℝ) := by
      apply Finset.sum_le_sum
      intro l _
      rw [abs_mul]
      exact mul_le_mul (hcoeff x hx i l)
        (Poincare.Analysis.Elliptic.fpp hO hlip hx l)
        (abs_nonneg _) hC
    _ = _ := by simp [mul_assoc]
theorem yBj
    (p : M) {τ : ℝ} (hτ : 0 < τ)
    (e : Qx (Qa ℝ (Fin n)) M)
    {x : Qa ℝ (Fin n)} {B C : ℝ}
    (hl0 : 0 ≤ aat K.flow 0 p (e x) (s * τ))
    (hlB : aat K.flow 0 p (e x) (s * τ) ≤ B)
    (hρ : |(R.flow.metric (-τ)).zR e x| ≤ C) :
    |R.fpo p τ e x| ≤ ((B + (n : ℝ) / 2) / τ) * C := by
  unfold fpo
  rw [abs_mul, abs_of_nonneg (div_nonneg (by positivity) hτ.le)]
  exact mul_le_mul (div_le_div_of_nonneg_right (add_le_add hlB le_rfl) hτ.le)
    hρ (abs_nonneg _) (div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) hτ.le)
end PoincareMT.aUH
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aUH
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qg M] [Ql M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M]
  {K : oz n M} {s : ℝ} (R : aUH K s)
theorem mcY
    (P : agf K) (p : M) {τ : ℝ} (hτ : 0 < τ)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M)
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target) :
    let g := R.flow.metric (-τ)
    let l := fun x => aat K.flow 0 p (e x) (s * τ)
    ∀ᵐ x, x ∈ e.source →
      2 * deriv (fun a => aat K.flow 0 p (e x) (s * a)) τ +
        fderiv ℝ l x ((g.c7 e x).inverse (fderiv ℝ l x)) -
        (R.flow.connection (-τ)).aF (e x) + l x / τ = 0 := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  filter_upwards [P.mcY p (mul_pos R.ai5 hτ)
    e he hei] with x hx f0H
  have hh := hx f0H
  have hscalar := R.dDt (-τ) (neg_neg_of_pos hτ) (e x)
  rw [show s * -τ = 0 - s * τ by ring] at hscalar
  rw [hscalar, R.jZZ hτ (hD.mfderiv_injective f0H),
    deriv_comp_mul_left]
  simp only [map_smul, smul_eq_mul]
  field_simp [R.ai5.ne', hτ.ne'] at hh ⊢
  nlinarith [hh]
theorem mcW
    (P : agf K) (p : M) {τ : ℝ} (hτ : 0 < τ)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M)
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O) (hOs : O ⊆ e.source)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφO : tsupport φ ⊆ O) (hφ0 : ∀ x, 0 ≤ φ x) :
    let g := R.flow.metric (-τ)
    let l := fun x => aat K.flow 0 p (e x) (s * τ)
    let B := fun x => (φ x *
      (-fderiv ℝ l x ((g.c7 e x).inverse (fderiv ℝ l x)) +
        (R.flow.connection (-τ)).aF (e x) + (l x - (n : ℝ)) / τ) -
      2 * fderiv ℝ φ x ((g.c7 e x).inverse (fderiv ℝ l x))) *
      g.zR e x
    IntegrableOn B O ∧ (∫ x in O, B x) ≤ 0 := by
  let g := R.flow.metric (-τ)
  let l := fun x => aat K.flow 0 p (e x) (s * τ)
  let B := fun x => (φ x *
    (-fderiv ℝ l x (((K.flow.metric (0 - s * τ)).c7 e x).inverse
        (fderiv ℝ l x)) +
      (K.flow.connection (0 - s * τ)).aF (e x) +
        (l x - (n : ℝ)) / (s * τ)) -
    2 * fderiv ℝ φ x (((K.flow.metric (0 - s * τ)).c7 e x).inverse
      (fderiv ℝ l x))) * (K.flow.metric (0 - s * τ)).zR e x
  let c := Real.sqrt ((1 / s) ^ n) * s
  have hc : 0 ≤ c := mul_nonneg (Real.sqrt_nonneg _) R.ai5.le
  obtain ⟨hi, hw⟩ := P.mcW
    p (mul_pos R.ai5 hτ) e he hei hO hOs hφ hφc hφO hφ0
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have heq : (fun x => c * B x) =ᵐ[volume.restrict O]
      (fun x => (φ x *
        (-fderiv ℝ l x ((g.c7 e x).inverse (fderiv ℝ l x)) +
          (R.flow.connection (-τ)).aF (e x) + (l x - (n : ℝ)) / τ) -
        2 * fderiv ℝ φ x ((g.c7 e x).inverse (fderiv ℝ l x))) *
          g.zR e x) := by
    filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
    dsimp only [g, B, c]
    have hscalar := R.dDt (-τ) (neg_neg_of_pos hτ) (e x)
    rw [show s * -τ = 0 - s * τ by ring] at hscalar
    rw [R.mcX hτ, hscalar,
      R.jZZ hτ (hD.mfderiv_injective (hOs hx))]
    simp only [map_smul, smul_eq_mul]
    field_simp [R.ai5.ne', hτ.ne']
  refine ⟨(hi.const_mul c).congr heq, ?_⟩
  dsimp only [g, l] at heq
  change (∫ x in O, _) ≤ 0
  rw [← integral_congr_ae heq, integral_const_mul]
  exact mul_nonpos_of_nonneg_of_nonpos hc hw
end PoincareMT.aUH
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.agf
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qg M] [Ql M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M] {K : oz n M}
theorem yCH
    (P : agf K) (p x y : M) {τ : ℝ} (hτ : 0 < τ) :
    aat K.flow 0 p y τ ≤ 2 * aat K.flow 0 p x τ +
      24 * ((K.flow.metric (0 - τ)).edist x y).toReal ^ 2 / τ := by
  apply (P.yCI p x y hτ).trans
  have hl := Real.sq_sqrt (P.cTU p x τ hτ).le
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 3 / τ)
  have h := sq_nonneg (Real.sqrt (aat K.flow 0 p x τ) -
    (2 * Real.sqrt (3 / τ)) * ((K.flow.metric (0 - τ)).edist x y).toReal)
  simp only [div_eq_mul_inv] at *
  nlinarith [congrArg (fun a : ℝ => a * ((K.flow.metric (0 - τ)).edist x y).toReal ^ 2) hs]
theorem yCJ
    (P : agf K) (p x y : M) {τ : ℝ} (hτ : 0 < τ) :
    (K.flow.connection (0 - τ)).aF y ≤
      6 * aat K.flow 0 p x τ / τ +
        72 * ((K.flow.metric (0 - τ)).edist x y).toReal ^ 2 / τ ^ 2 := by
  apply (P.iCk p y τ hτ).trans
  have h := mul_le_mul_of_nonneg_left
    (P.yCH p x y hτ)
    (by positivity : 0 ≤ 3 / τ)
  convert! h using 1 <;> ring
theorem yCK
    (P : agf K) (p x y : M) {τ : ℝ} (hτ : 0 < τ)
    (v : Qc (𝓡 n) y) :
    (K.flow.connection (0 - τ)).e4 y v v ≤
      (6 * aat K.flow 0 p x τ / τ +
        72 * ((K.flow.metric (0 - τ)).edist x y).toReal ^ 2 / τ ^ 2) *
          (K.flow.metric (0 - τ)).inner y v v := by
  have m5 := (K.flow.connection (0 - τ)).aH9
    (K.flow.connection (0 - τ)).bRZ y
    (K.au2 (0 - τ) (by linarith) y) v
  apply m5.2.trans
  apply mul_le_mul_of_nonneg_right (P.yCJ p x y hτ)
  by_cases hv : v = 0
  · simp [hv]
  · exact ((K.flow.metric (0 - τ)).pos y v hv).le
end PoincareMT.agf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.agf
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qg M] [Ql M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M] {K : oz n M}
theorem yCM
    {R : ℝ} {p : M} (G : alj K.flow 0 R p)
    {Z : Qc (𝓡 n) p} {τ : ℝ}
    (hreg : (Z, τ) ∈ G.toapa.ahS)
    (v : Qc (𝓡 n) (G.gamma Z τ)) :
    mvfderiv (𝓡 n) (fun x => aat K.flow 0 p x τ) (G.gamma Z τ) v =
      (K.flow.metric (0 - τ)).inner (G.gamma Z τ) (jV (G.gamma Z) τ) v := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨(K.flow.metric 0).toRiemannianMetric⟩
  have hτ := hreg.1.choose
  have hR := hreg.1.choose_spec.choose
  have hdomain : univ ×ˢ Ioo 0 R ∈ 𝓝 (Z, τ) :=
    (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hτ, hR⟩
  have hγ := (G.bwt.contMDiffAt hdomain).comp Z
    (contMDiffAt_id.prodMk contMDiffAt_const)
  change ContMDiffAt 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ (fun V => G.gamma V τ) Z at hγ
  have afT := (G.cSo.contDiffAt hdomain).comp Z
    (contDiffAt_id.prodMk contDiffAt_const)
  change ContDiffAt ℝ ∞ (fun V => G.toapa.action V τ) Z at afT
  have hs : (Z, τ) ∈ G.aJi.source := G.cuh.symm ▸ hreg
  have ht : (G.gamma Z τ, τ) ∈ G.aJi.target :=
    G.cgM (Z, τ) ▸ G.aJi.map_source hs
  have hl := iCg (G.cBc _ ht)
  have heq : (fun V => aat K.flow 0 p (G.gamma V τ) τ) =ᶠ[𝓝 Z]
      (fun V => (2 * Real.sqrt τ)⁻¹ * G.toapa.action V τ) := by
    have hn := (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (G.aJi.open_source.mem_nhds hs)
    filter_upwards [hn] with V hV
    rw [G.mc4 (G.cuh ▸ hV)]
    ring
  obtain ⟨W, hW⟩ := hreg.2.surjective v
  have hchain := congrArg (fun A => A W)
    (mvfderiv_comp Z (hl.mdifferentiableAt (by simp))
      (hγ.mdifferentiableAt (by simp)))
  simp only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    NormedSpace.fromTangentSpace] at hchain
  change fderiv ℝ (fun V => aat K.flow 0 p (G.gamma V τ) τ) Z W =
    mvfderiv (𝓡 n) (fun x => aat K.flow 0 p x τ) (G.gamma Z τ)
      (G.toapa.aGm Z τ W) at hchain
  have hd := congrArg (fun A => A W) (heq.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_const_mul (afT.differentiableAt (by simp))] at hd
  simp only [smul_apply, smul_eq_mul] at hd
  rw [G.iCt Z τ hτ hR W] at hd
  have yT : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  have hc : (2 * Real.sqrt τ)⁻¹ * (2 * Real.sqrt τ *
      (K.flow.metric (0 - τ)).inner (G.gamma Z τ) (jV (G.gamma Z) τ)
        (G.toapa.aGm Z τ W)) =
      (K.flow.metric (0 - τ)).inner (G.gamma Z τ) (jV (G.gamma Z) τ) v := by
    rw [hW]
    field_simp
  rw [hc] at hd
  rw [← hd, hchain]
  rw [hW]
theorem yCN (P : agf K)
    {R : ℝ} {p : M} (G : alj K.flow 0 R p)
    {Z : Qc (𝓡 n) p} {τ : ℝ}
    (hreg : (Z, τ) ∈ G.toapa.ahS) :
    (K.flow.metric (0 - τ)).cV (G.gamma Z τ) (jV (G.gamma Z) τ) ≤
      Real.sqrt (3 * aat K.flow 0 p (G.gamma Z τ) τ / τ) := by
  have hs : (Z, τ) ∈ G.aJi.source := G.cuh.symm ▸ hreg
  have ht : (G.gamma Z τ, τ) ∈ G.aJi.target :=
    G.cgM (Z, τ) ▸ G.aJi.map_source hs
  have h := P.p3P (G.cBc _ ht)
    (jV (G.gamma Z) τ)
  rw [yCM G hreg] at h
  have hi : 0 ≤ (K.flow.metric (0 - τ)).inner (G.gamma Z τ)
      (jV (G.gamma Z) τ) (jV (G.gamma Z) τ) := by
    by_cases hv : jV (n := n) (G.gamma Z) τ = 0
    · simp [hv]
    · exact ((K.flow.metric (0 - τ)).pos _ _ hv).le
  rw [abs_of_nonneg hi] at h
  have hsq := Real.sq_sqrt hi
  change ((K.flow.metric (0 - τ)).cV (G.gamma Z τ)
    (jV (G.gamma Z) τ)) ^ 2 = _ at hsq
  have hn : 0 ≤ (K.flow.metric (0 - τ)).cV (G.gamma Z τ)
      (jV (G.gamma Z) τ) := Real.sqrt_nonneg _
  have hb := Real.sqrt_nonneg (3 * aat K.flow 0 p (G.gamma Z τ) τ / τ)
  nlinarith
theorem yCO (P : agf K)
    {R : ℝ} {p : M} (G : alj K.flow 0 R p)
    {Z : Qc (𝓡 n) p} {τ s : ℝ}
    (hreg : (Z, τ) ∈ G.toapa.ahS)
    (hs : 0 < s) (hsτ : s ≤ τ) :
    ((K.flow.metric (0 - s)).cV (G.gamma Z s) (jV (G.gamma Z) s)) ^ 2 ≤
      3 * (aat K.flow 0 p (G.gamma Z τ) τ * Real.sqrt τ) /
        (s * Real.sqrt s) := by
  have a2v := G.fpq Z τ hreg s hs hsτ
  have h := P.yCN G a2v
  have hl := P.cTU p (G.gamma Z s) s hs
  have hsq := Real.sq_sqrt (by positivity :
    0 ≤ 3 * aat K.flow 0 p (G.gamma Z s) s / s)
  have hn : 0 ≤ (K.flow.metric (0 - s)).cV (G.gamma Z s)
      (jV (G.gamma Z) s) := Real.sqrt_nonneg _
  have hbound : ((K.flow.metric (0 - s)).cV (G.gamma Z s)
      (jV (G.gamma Z) s)) ^ 2 ≤
      3 * aat K.flow 0 p (G.gamma Z s) s / s := by
    nlinarith [Real.sqrt_nonneg (3 * aat K.flow 0 p (G.gamma Z s) s / s)]
  apply hbound.trans
  have hv := P.p4U G hreg hs hsτ
  apply (div_le_div_iff₀ hs (mul_pos hs (Real.sqrt_pos.mpr hs))).mpr
  nlinarith [mul_le_mul_of_nonneg_left hv hs.le]
end PoincareMT.agf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace PoincareMT.aO
open Dirichlet
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem yCm
    (D : aO g)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M)
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    (hOc : IsCompact (closure O)) (hOs : closure O ⊆ e.source)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0}
    (hu : LipschitzOnWith L u (closure O)) (τ : ℝ)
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
      (φ x * (fderiv ℝ u x ((g.c7 e x).inverse (fderiv ℝ u x)) +
        D.aF (e x) + (u x - (n : ℝ)) / τ) / 2 -
        fderiv ℝ φ x ((g.c7 e x).inverse (fderiv ℝ u x)))
    IntegrableOn B O ∧ (∫ x in O, B x) ≤ 0 := by
  let F := fun (i : Fin n) x => -(∑ j, as3 g e x i j *
    fderiv ℝ u x (EuclideanSpace.single j 1))
  let f := fun x => (fderiv ℝ u x ((g.c7 e x).inverse (fderiv ℝ u x)) -
    D.aF (e x) - (u x - (n : ℝ)) / τ) * g.zR e x / 2
  obtain ⟨hF, hf⟩ := D.yCn e he hei hO hOc hOs hu τ
  have aqc (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
      (∑ i, F i x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) =
        -g.zR e x *
          fderiv ℝ ψ x ((g.c7 e x).inverse (fderiv ℝ u x)) := by
    dsimp only [F]
    simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    rw [cYh]
  have aj7 : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ O → (∀ x, 0 ≤ ψ x) →
      (∫ x in O, ∑ i, F i x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) ≤
        ∫ x in O, f x * ψ x := by
    intro ψ hψ hψc hψO hψ0
    have hψ2 : MemLp ψ 2 (volume.restrict O) :=
      (hψ.continuous.memLp_of_hasCompactSupport hψc).restrict O
    have hdψ (i : Fin n) : MemLp
        (fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1)) 2 (volume.restrict O) := by
      have hc : Continuous (fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1)) :=
        (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
      exact (hc.memLp_of_hasCompactSupport (hψc.fderiv_apply ℝ _)).restrict O
    have hleft : IntegrableOn
        (fun x => ∑ i, F i x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) O :=
      integrable_finsetSum Finset.univ (fun i _ => (hF i).integrable_mul (hdψ i))
    have hright : IntegrableOn (fun x => f x * ψ x) O := hf.integrable_mul hψ2
    have heq : (fun x => (ψ x *
        (-fderiv ℝ u x ((g.c7 e x).inverse (fderiv ℝ u x)) +
          D.aF (e x) + (u x - (n : ℝ)) / τ) -
        2 * fderiv ℝ ψ x ((g.c7 e x).inverse (fderiv ℝ u x))) *
        g.zR e x) =
        (fun x => 2 * ((∑ i, F i x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) -
          f x * ψ x)) := by
      funext x
      rw [aqc]
      dsimp only [f]
      ring
    have h := aaj ψ hψ hψc hψO hψ0
    rw [heq, integral_const_mul, integral_sub hleft hright] at h
    linarith
  obtain ⟨hi, hw⟩ := Poincare.Analysis.Elliptic.yCo
    hO hOc hu hF hf aj7 hφ hφc hφO hφ0
  have heq : (fun x => Real.exp (-u x) *
      ((∑ i, F i x * fderiv ℝ φ x (EuclideanSpace.single i 1)) -
        φ x * ((∑ i, F i x * fderiv ℝ u x (EuclideanSpace.single i 1)) + f x))) =
      (fun x => g.zR e x * Real.exp (-u x) *
        (φ x * (fderiv ℝ u x ((g.c7 e x).inverse (fderiv ℝ u x)) +
          D.aF (e x) + (u x - (n : ℝ)) / τ) / 2 -
          fderiv ℝ φ x ((g.c7 e x).inverse (fderiv ℝ u x)))) := by
    funext x
    rw [aqc, aqc]
    dsimp only [f]
    ring
  rw [heq] at hi hw
  exact ⟨hi, hw⟩
end PoincareMT.aO
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology NNReal ENNReal
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qg M] [Ql M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M]
  {K : oz n M} {S : afq K}
theorem yBx
    (G : ahf S) (P : agf K)
    (q : G.limit.carrier.carrier) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsCompact A) (lC : A ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) q).target)
    {τ : ℝ} (hτ : 0 < τ) :
    let e := (chartAt (EuclideanSpace ℝ (Fin n)) q).symm
    let f := fun k x => G.aA5 k (e x) τ
    ∀ᶠ k in atTop, ∀ᵐ x ∂volume, x ∈ A →
      fderiv ℝ (f k) x
          ((((S.rescaling (G.subsequence k)).flow.metric (-τ)).c7
            (G.aBJ k q) x).inverse (fderiv ℝ (f k) x)) ≤
        3 * f k x / τ := by
  filter_upwards [G.eWG q hA lC,
    bq5 (by norm_num : (-1 : ℝ) < 0)] with k hk hbase
  obtain ⟨he, hei⟩ := G.drm k q
  have hf : (fun x => aat K.flow 0 S.reference
      (G.aBJ k q x) (S.scale (G.subsequence k) * τ)) =
      (fun x => G.aA5 k
        ((chartAt (EuclideanSpace ℝ (Fin n)) q).symm x) τ) := by
    funext x
    rw [G.eWH k q hbase]
    rfl
  have h := (S.rescaling (G.subsequence k)).mcZ
    P S.reference hτ (G.aBJ k q) he hei
  dsimp only at h ⊢
  rw [hf] at h
  filter_upwards [h] with x hx hxs
  have hval : aat K.flow 0 S.reference (G.aBJ k q x)
      (S.scale (G.subsequence k) * τ) = G.aA5 k
        ((chartAt (EuclideanSpace ℝ (Fin n)) q).symm x) τ := congrFun hf x
  simpa only [hval] using hx (hk hxs)
theorem yBy
    (G : ahf S) (P : agf K)
    (q : G.limit.carrier.carrier) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsCompact A) (lC : A ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) q).target)
    {τ : ℝ} (hτ : 0 < τ) :
    let e := (chartAt (EuclideanSpace ℝ (Fin n)) q).symm
    let f := fun k x => G.aA5 k (e x) τ
    let ρ := fun k x =>
      ((S.rescaling (G.subsequence k)).flow.metric (-τ)).zR
        (G.aBJ k q) x
    ∀ᶠ k in atTop, ∀ᵐ x ∂volume, x ∈ A →
      ρ k x * fderiv ℝ (f k) x
          ((((S.rescaling (G.subsequence k)).flow.metric (-τ)).c7
            (G.aBJ k q) x).inverse (fderiv ℝ (f k) x)) ≤
        ρ k x * (3 * f k x / τ) := by
  filter_upwards [G.yBx P q hA lC hτ]
    with k hk
  filter_upwards [hk] with x hx hxs
  exact mul_le_mul_of_nonneg_left (hx hxs) (Real.sqrt_nonneg _)
end PoincareMT.ahf
end
end
section
open MeasureTheory
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem yxl
    (D : aO g) (hD : D.adt)
    (S : aO auC) (f : aZ → M)
    (hf : Qk (𝓡 2) (𝓡 3) ∞ f) (hc : bEF g f)
    (ai3 : ceB g f) (z : aW)
    (hz : 0 < bpe g f (aeJ z)) :
    2 - 2 * dea D f (aeJ z) ≤
      S.laplacian (fun p => Real.log (bpe g f p))
        (aeJ z) := by
  have hσ : 0 < 16 / (‖z‖ ^ 2 + 4) ^ 2 := by positivity
  have ha : 0 < a3S g f z := by
    rw [f0w g f (hf.of_le (by simp)) hc]
    exact mul_pos hz hσ
  have adH := yxm D hD f hf hc ai3 z ha
  have aeV := yxn S g f hf hc z hz
  apply (mul_le_mul_iff_right₀ hσ).mp
  nlinarith
theorem yxo
    (D : aO g) (hD : D.adt)
    (S : aO auC) (f : aZ → M)
    (hf : Qk (𝓡 2) (𝓡 3) ∞ f) (hc : bEF g f)
    (ai3 : ceB g f) :
    ∀ p, 0 < bpe g f p →
      M04.aOX auC (bpe g f) p /
        bpe g f p + 2 * bpe g f p -
        2 * bpe g f p * dea D f p ≤
          S.laplacian (bpe g f) p := by
  have hq := fpf g f hf hc
  apply yxp S hq
    (p2O D hD f hf hc).continuous
  intro p hp hpos
  have hsource : p ∈ arU.source := by simpa [arU] using hp
  have apA : aeJ (arU p) = p :=
    arU.left_inv hsource
  have hlog := yxl D hD S f hf hc ai3
    (arU p) (by simpa only [apA] using hpos)
  rw [apA] at hlog
  have hchain := q6.nVi S hq 0 p (by simpa only [add_zero] using hpos)
  simp only [add_zero] at hchain
  rw [hchain] at hlog
  have hdiv : 2 - 2 * dea D f p +
      M04.aOX auC (bpe g f) p /
        (bpe g f p) ^ 2 ≤
      S.laplacian (bpe g f) p / bpe g f p := by
    linarith
  have hmul := (le_div_iff₀ hpos).mp hdiv
  convert! hmul using 1
  field_simp
  ring
theorem yxq
    (D : aO g) (hD : D.adt)
    (S : aO auC) (f : aZ → M)
    (hf : eHZ g f) (ai3 : ceB g f)
    (ρ : ℝ) (hρ : ∀ p, ρ ≤ D.aF (f p)) :
    4 * Real.pi + (ρ / 2) * aGY g f ≤
      ∫ z : aW, bKW D f z := by
  exact yxr D hD S f hf
    (yxo D hD S f hf.smooth hf.dmb ai3)
    ρ hρ
end PoincareMT
end
section
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff BigOperators
universe u
namespace PoincareMT
open abq ah8 aRH
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem yxE
    (g : RiemannianMetric n M) (f : aZ → M)
    (hf : ContMDiff (𝓡 2) (𝓡 n) ∞ f)
    (af3 : ∀ (b : M) (V : aW → EuclideanSpace ℝ (Fin n)),
      ContDiff ℝ ∞ V → HasCompactSupport V →
      tsupport V ⊆ (f ∘ aeJ) ⁻¹' (extChartAt (𝓡 n) b).source →
      let u := (extChartAt (𝓡 n) b) ∘ (f ∘ aeJ)
      let B := g.c7 (extChartAt (𝓡 n) b).symm
      ∫ z, ∑ i : Fin 2, B (u z)
        (aco (aaZ B) u V (EuclideanSpace.basisFun (Fin 2) ℝ i) z)
        (fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ i)) = 0) :
    ceB g f := by
  intro b z hz
  let φ := f ∘ aeJ
  let c := extChartAt (𝓡 n) b
  let O := φ ⁻¹' c.source
  let u := c ∘ φ
  let B := g.c7 c.symm
  let Γ := aaZ B
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let τ : aW → EuclideanSpace ℝ (Fin n) := fun x =>
    ∑ i : Fin 2, aco Γ u (fun y => fderiv ℝ u y (e i)) (e i) x
  have hφ : ContMDiff (𝓡 2) (𝓡 n) ∞ φ := hf.comp bds
  have hO : IsOpen O := hφ.continuous.isOpen_preimage _ (isOpen_extChartAt_source b)
  have hu : ContDiffOn ℝ ∞ u O := by
    intro x hx
    have hx' : φ x ∈ (extChartAt (𝓡 n) b).source := hx
    have hc : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c (φ x) :=
      contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hx')
    exact (contMDiffAt_iff_contDiffAt.mp (hc.comp x hφ.contMDiffAt)).contDiffWithinAt
  have htarget (x : aW) (hx : x ∈ O) : u x ∈ c.target := c.map_source hx
  have hB (x : aW) (hx : x ∈ O) : ContDiffAt ℝ ∞ B (u x) :=
    (g.apf b).contDiffAt
      ((isOpen_extChartAt_target b).mem_nhds (htarget x hx))
  have hΓ (x : aW) (hx : x ∈ O) : ContDiffAt ℝ ∞ Γ (u x) :=
    aOg (hB x hx)
      (g.aDh b (htarget x hx))
  have lV (x : aW) (hx : x ∈ O) : cOJ B Γ (u x) :=
    cYl g b (htarget x hx)
  have hτ : ContDiffOn ℝ ∞ τ O := by
    apply ContDiffOn.sum
    intro i _ x hx
    have hup := hu.contDiffAt (hO.mem_nhds hx)
    exact (dxL (hΓ x hx) hup
      ((hup.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const) (e i)).contDiffWithinAt
  have hpair (w : EuclideanSpace ℝ (Fin n)) :
      EqOn (fun x => B (u x) w (τ x)) (fun _ => 0) O := by
    apply q6.jhw
      (μ := (volume : Measure aW)) hO
    · intro x hx
      exact ((((hB x hx).comp x (hu.contDiffAt (hO.mem_nhds hx))).clm_apply
        contDiffAt_const).clm_apply
          (hτ.contDiffAt (hO.mem_nhds hx))).continuousAt.continuousWithinAt
    · intro ψ hψ hψc hψO
      let V : aW → EuclideanSpace ℝ (Fin n) := fun x => ψ x • w
      have hV : ContDiff ℝ ∞ V := hψ.smul contDiff_const
      have hVc : HasCompactSupport V := hψc.smul_right
      have hVO : tsupport V ⊆ O := (tsupport_smul_subset_left ψ (fun _ => w)).trans hψO
      have hi := q6.kMj (μ := volume) e
        hO hu hV.contDiffOn hB hΓ lV hVc hVO
      have ht := af3 b V hV hVc hVO
      change (∫ x, ∑ i : Fin 2, B (u x) (aco Γ u V (e i) x)
        (fderiv ℝ u x (e i))) = 0 at ht
      have hz' : (∫ x, B (u x) (V x) (τ x)) = 0 := by
        have hi' := hi.2.2
        change _ = -(∫ x, B (u x) (V x) (τ x)) at hi'
        linarith [hi']
      simpa only [V, map_smul, smul_apply, smul_eq_mul] using hz'
  have hzero : τ z = 0 := by
    apply (g.aDh b (htarget z hz)).injective
    ext w
    simp only [map_zero, zero_apply]
    change B (u z) (τ z) w = 0
    have hs : B (u z) (τ z) w = B (u z) w (τ z) := g.symm _ _ _
    rw [hs]
    exact hpair w hz
  simpa only [τ, Fin.sum_univ_two] using hzero
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option synthInstance.maxHeartbeats 800000
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology NNReal Manifold ContDiff
universe u
namespace PoincareMT.M30
open adN
theorem yLM
    {n : ℕ} (U : ℕ → Set (EuclideanSpace ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    {M : ℕ → Type u} [∀ k, MetricSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)]
    (e : ∀ k i, Piece U i → M k)
    (L : ℕ → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (hsmooth : letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k i))
    (hb : ∀ i j (x : Piece U i) (y : Piece U j),
      ∃ C : ℝ, ∀ k, dist (e k i x) (e k j y) ≤ C)
    {i₀ : ℕ} (p : Piece U i₀)
    (hcover : ∀ R : ℝ, 0 < R → ∃ s : Finset ℕ,
      ∃ K : ∀ i, Set (Piece U i), (∀ i ∈ s, IsCompact (K i)) ∧
        ∀ᶠ k in atTop, ball (e k i₀ p) R ⊆ ⋃ i ∈ s, e k i '' K i)
    (g : ∀ k, RiemannianMetric n (M k))
    (hdist : ∀ k (x y : M k), edist x y = (g k).edist x y)
    (qO : ∀ i, ax4 (U i)
      (fun k => (g k).c7 (aeT U hU (e k i))))
    (aBS : ∀ i K, IsCompact K → K ⊆ U i →
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v,
        a * ‖v‖ ^ 2 ≤
          (g k).c7 (aeT U hU (e k i)) x v v) :
    ∃ G : bep g (fun k => e k i₀ p) 1,
      G.f9.aio G.adP ∧
        ∀ R : ℝ, 0 < R → ∃ l : ℕ, ∀ᶠ k in atTop,
          (g (G.subsequence k)).ball (e (G.subsequence k) i₀ p) R ⊆
            G.embedding k '' G.exhaustion l := by
  let : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, IsManifold (𝓡 n) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let : ∀ i, LocallyCompactSpace (Piece U i) := fun i => (hU i).locallyCompactSpace
  have hsource (i k : ℕ) : ContDiffOn ℝ ∞
      ((g k).c7 (aeT U hU (e k i))) (U i) := by
    intro x hx
    exact ((g k).aii
      ((caY U hU (hsmooth k i).contMDiff).contMDiffAt
        ((hU i).mem_nhds hx))).contDiffWithinAt
  obtain ⟨sigma, oO, B, aHj, bfJ⟩ := llP hU
    (fun i k => (g k).c7 (aeT U hU (e k i)))
    hsource qO
  obtain ⟨tau, kB, D, hD⟩ := fNU (fun k => e (sigma k)) L
    (fun k => he (sigma k)) (fun i j x y => by
      obtain ⟨C, hC⟩ := hb i j x y
      exact ⟨C, fun k => hC (sigma k)⟩)
  let rho := sigma ∘ tau
  have jD : StrictMono rho := oO.comp kB
  have dnw : ∀ i, ax4 (U i)
      (fun k => (g (rho k)).c7
        (aeT U hU (e (rho k) i))) := by
    intro i K hK hKU m
    obtain ⟨C, hC⟩ := qO i K hK hKU m
    exact ⟨C, jD.tendsto_atTop.eventually hC⟩
  have fpE : ∀ i K, IsCompact K → K ⊆ U i →
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v,
        a * ‖v‖ ^ 2 ≤ (g (rho k)).c7
          (aeT U hU (e (rho k) i)) x v v := by
    intro i K hK hKU
    obtain ⟨a, ha, hbound⟩ := aBS i K hK hKU
    exact ⟨a, ha, jD.tendsto_atTop.eventually hbound⟩
  have hbound := ePb U hU
    (fun i j x y => (hD i j).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y)))
    L (fun k => he (rho k)) c hc (fun k => jG (rho k)) (fun k => hopen (rho k))
    (fun k => hconn (rho k)) (fun k => hsmooth (rho k)) (fun k => g (rho k))
    dnw fpE
  have asK : ∀ R : ℝ, 0 < R → ∃ s : Finset ℕ,
      ∃ K : ∀ i, Set (Piece U i), (∀ i ∈ s, IsCompact (K i)) ∧
        ∀ᶠ k in atTop, ball (e (rho k) i₀ p) R ⊆ ⋃ i ∈ s, e (rho k) i '' K i := by
    intro R hR
    obtain ⟨s, K, hK, htail⟩ := hcover R hR
    exact ⟨s, K, hK, jD.tendsto_atTop.eventually htail⟩
  obtain ⟨G, hcomplete, aR7⟩ := yLJ
    U hU hD L (fun k => he (rho k)) c hc (fun k => jG (rho k))
    (fun k => hopen (rho k)) (fun k => hconn (rho k)) (fun k => hsmooth (rho k))
    hbound p asK (fun k => g (rho k)) (fun k => hdist (rho k)) B aHj
    (fun i m K hK hKU V hV => kB.tendsto_atTop.eventually (bfJ i m K hK hKU V hV))
    (by
      intro i x hx
      obtain ⟨a, ha, hbound⟩ := fpE i {x} isCompact_singleton
        (singleton_subset_iff.mpr hx)
      exact ⟨a, ha, hbound.mono fun _ hk => hk x (mem_singleton x)⟩)
  exact ⟨G.reindex jD, hcomplete, aR7⟩
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
theorem ySP
    (hC : kD.{u}) {S : aew.{u}}
    {epsilon aQJ kappa r₀ mu : ℝ}
    (H : bf6 S epsilon aQJ kappa r₀ mu)
    (phi : ℕ → ℕ) (jw : StrictMono phi)
    (C : d5.{v} 3) (g : RiemannianMetric 3 C.carrier)
    (D : aO g)
    (e : ∀ k, C.carrier → ((S.flow (phi k)).slice (S.base (phi k)).1).carrier)
    (w7 : ∀ A : ℝ, 0 < A → ∃ K : Set C.carrier, Qh K ∧
      ∀ᶠ k : ℕ in atTop, S.aj2 (phi k) A ⊆ e k '' K)
    (hscalar : ∀ K : Set C.carrier, Qh K → TendstoUniformlyOn
      (fun k x => (S.flow (phi k)).scalar ⟨(S.base (phi k)).1, e k x⟩ /
        S.scale (phi k)) D.aF atTop K)
    {B : ℝ} (hbound : ∀ x : C.carrier, D.aF x ≤ B) :
    Nonempty (eWV
      (bGt S phi jw) kappa r₀) := by
  apply yRU hC
    (gLz H phi jw)
    (D := max 4 (B + 1)) (le_max_left _ _)
  intro A hA
  obtain ⟨K, hK, hcover⟩ := w7 A hA
  have lZ := Metric.tendstoUniformlyOn_iff.mp (hscalar K hK) 1 zero_lt_one
  filter_upwards [hcover, lZ] with k bqR ySQ
  intro x hx
  obtain ⟨y, hy, rfl⟩ := bqR hx
  have yJ : |D.aF y -
      (S.flow (phi k)).scalar ⟨(S.base (phi k)).1, e k y⟩ / S.scale (phi k)| < 1 := by
    simpa only [Real.dist_eq] using ySQ y hy
  have aiA :
      (S.flow (phi k)).scalar ⟨(S.base (phi k)).1, e k y⟩ / S.scale (phi k) ≤ B + 1 := by
    have := (abs_lt.mp yJ).1
    linarith [hbound y]
  exact (div_le_iff₀ (S.aez (phi k))).mp
    (aiA.trans (le_max_right _ _))
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
theorem ySR
    {S : aew.{u}} {k : ℕ} {A T B eta kappa r₀ rho : ℝ}
    (E : aJN S k A T B eta)
    (hnon : chx (S.flow k) (S.base k) kappa r₀)
    (jD : 0 < rho) (hA : rho ≤ A) (hT : rho ^ 2 ≤ T)
    (hB : B * rho ^ 2 ≤ 1) (aix : rho / Real.sqrt (S.scale k) ≤ r₀) :
    ENNReal.ofReal (kappa * (rho / Real.sqrt (S.scale k)) ^ 3) ≤
      m7 ((S.flow k).metric (S.base k).1) (S.aj2 k rho) := by
  let Q := S.scale k
  let r := rho / Real.sqrt Q
  have hQ : 0 < Q := S.aez k
  have yT : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hr : 0 < r := div_pos jD yT
  have hQr : Q * r ^ 2 = rho ^ 2 := by
    dsimp only [r]
    rw [div_pow, Real.sq_sqrt hQ.le, mul_div_cancel₀ _ hQ.ne']
  have lB : Icc (-r ^ 2) 0 ⊆ (fun s : ℝ => Q * s) ⁻¹' Icc (-T) 0 := by
    intro s hs
    constructor
    · have h := mul_le_mul_of_nonneg_left hs.1 hQ.le
      nlinarith [hQr]
    · exact mul_nonpos_of_nonneg_of_nonpos hQ.le hs.2
  have oD : S.aj2 k rho ⊆ S.aj2 k A := by
    intro x hx
    change ((S.flow k).metric (S.base k).1).edist (S.base k).2 x <
      ENNReal.ofReal (rho / Real.sqrt Q) at hx
    exact hx.trans_le (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right hA yT.le))
  let ep := Cylinder.mfX E.embedding lB
  let j1h : abI (S.flow k) ((S.flow k).slice (S.base k).1)
      (S.base k).1 1 (Ioc (-r ^ 2) 0) (S.aj2 k rho) :=
    Cylinder.restrict ep Ioc_subset_Icc_self oD
  have aAW (s : ℝ) (hs : s ∈ Ioc (-r ^ 2) 0)
      (x : ((S.flow k).slice (S.base k).1).carrier) :
      j1h.aaF s hs x =
        E.embedding.aaF (Q * s) (lB (Ioc_subset_Icc_self hs)) x :=
    Cylinder.mfY E.embedding lB s (Ioc_subset_Icc_self hs) x
  have ahM : Ioc ((S.base k).1 - r ^ 2) (S.base k).1 ⊆ (S.flow k).interval := by
    intro t ht
    have hs : t - (S.base k).1 ∈ Icc (-r ^ 2) 0 := by
      constructor <;> linarith [ht.1, ht.2]
    have h := ((S.flow k).aXf _).mp
      ⟨ep.forward (t - (S.base k).1) hs (S.base k).2⟩
    have heq : (S.base k).1 + (t - (S.base k).1) / 1 = t := by ring
    rwa [heq] at h
  have hzero (h₀ : (0 : ℝ) ∈ Ioc (-r ^ 2) 0)
      (x : ((S.flow k).slice (S.base k).1).carrier) (hx : x ∈ S.aj2 k rho) :
      j1h.aaF 0 h₀ x = (⟨(S.base k).1, x⟩ : (S.flow k).point) := by
    rw [aAW]
    simpa only [mul_zero] using
      E.aL2 (show (0 : ℝ) ∈ Icc (-T) 0 from
        ⟨by nlinarith [sq_nonneg rho], le_rfl⟩) x (oD hx)
  have jg : B * Q ≤ r⁻¹ ^ 2 := by
    rw [inv_pow, inv_eq_one_div]
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    calc
      B * Q * r ^ 2 = B * (Q * r ^ 2) := by ring
      _ = B * rho ^ 2 := by rw [hQr]
      _ ≤ 1 := hB
  have acn (s : ℝ) (hs : s ∈ Ioc (-r ^ 2) 0)
      (x : ((S.flow k).slice (S.base k).1).carrier) (hx : x ∈ S.aj2 k rho) :
      |(S.flow k).aPX (j1h.aaF s hs x)| ≤ r⁻¹ ^ 2 := by
    rw [aAW]
    exact (E.apC (Q * s) _ x (oD hx)).trans jg
  exact hnon r hr aix ahM j1h hzero acn
theorem gLB
    (hC : kD.{u}) {S : aew.{u}}
    {epsilon aQJ kappa r₀ mu : ℝ}
    (H : bf6 S epsilon aQJ kappa r₀ mu)
    (hbound : bDu S) :
    ∃ rho v : ℝ, 0 < rho ∧ 0 < v ∧ ∀ᶠ k : ℕ in atTop,
      ENNReal.ofReal (v / (Real.sqrt (S.scale k)) ^ 3) ≤
        m7 ((S.flow k).metric (S.base k).1) (S.aj2 k rho) := by
  obtain ⟨T, hT, B, _hB, aAA⟩ :=
    mg1 hC H hbound 1 zero_lt_one
  let K := max B 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  let d := min 1 (min (Real.sqrt T) (Real.sqrt K)⁻¹)
  let rho := d / 2
  let v := kappa * rho ^ 3
  have hd : 0 < d := lt_min zero_lt_one
    (lt_min (Real.sqrt_pos.mpr hT) (inv_pos.mpr (Real.sqrt_pos.mpr hK)))
  have jD : 0 < rho := half_pos hd
  have dnH : rho ≤ d := by dsimp only [rho]; linarith
  have bK3 : rho ≤ 1 := dnH.trans (min_le_left _ _)
  have ySS : rho ≤ Real.sqrt T :=
    dnH.trans ((min_le_right _ _).trans (min_le_left _ _))
  have bS6 : rho ≤ (Real.sqrt K)⁻¹ :=
    dnH.trans ((min_le_right _ _).trans (min_le_right _ _))
  have htime : rho ^ 2 ≤ T := by
    calc
      rho ^ 2 ≤ (Real.sqrt T) ^ 2 := pow_le_pow_left₀ jD.le ySS 2
      _ = T := Real.sq_sqrt hT.le
  have kq : B * rho ^ 2 ≤ 1 := by
    calc
      B * rho ^ 2 ≤ K * rho ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left B 1) (sq_nonneg rho)
      _ ≤ K * ((Real.sqrt K)⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ jD.le bS6 2) hK.le
      _ = 1 := by rw [inv_pow, Real.sq_sqrt hK.le, mul_inv_cancel₀ hK.ne']
  refine ⟨rho, v, jD, mul_pos H.aqS (pow_pos jD 3), ?_⟩
  filter_upwards [aAA 1 zero_lt_one, H.asd_at_zero 1 zero_lt_one,
    S.bts.eventually_ge_atTop ((rho / r₀) ^ 2)] with k hE hnon abo
  obtain ⟨E⟩ := hE
  have yT : 0 < Real.sqrt (S.scale k) := Real.sqrt_pos.mpr (S.aez k)
  have aix : rho / Real.sqrt (S.scale k) ≤ r₀ := by
    apply (div_le_iff₀ yT).mpr
    have h := (div_le_iff₀ H.radius_pos).mp (Real.le_sqrt_of_sq_le abo)
    simpa only [aew.scale, mul_comm] using h
  have hbase : (S.base k).2 ∈ S.aj2 k 1 := by
    change ((S.flow k).metric (S.base k).1).edist (S.base k).2 (S.base k).2 <
      ENNReal.ofReal (1 / Real.sqrt (S.scale k))
    simp only [RiemannianMetric.edist, Manifold.riemannianEDist_self]
    exact ENNReal.ofReal_pos.mpr (div_pos zero_lt_one yT)
  have hv := ySR E (hnon (S.base k).2 hbase)
    jD bK3 htime kq aix
  simpa only [v, div_pow, mul_div_assoc] using hv
theorem mgD
    {S : aew.{u}} {k : ℕ} {rho v : ℝ}
    (hv : ENNReal.ofReal (v / (Real.sqrt (S.scale k)) ^ 3) ≤
      m7 ((S.flow k).metric (S.base k).1) (S.aj2 k rho)) :
    ENNReal.ofReal v ≤ m7
      (M13.ado ((S.flow k).metric (S.base k).1)
        (S.scale k) (S.aez k))
      (RiemannianMetric.ball
        (M13.ado ((S.flow k).metric (S.base k).1)
          (S.scale k) (S.aez k)) (S.base k).2 rho) := by
  rw [c3A]
  have hQ : 0 < S.scale k := S.aez k
  have yT : 0 < Real.sqrt (S.scale k) := Real.sqrt_pos.mpr hQ
  have xg : Real.rpow (S.scale k) ((3 : ℝ) / 2) =
      Real.sqrt (S.scale k) ^ 3 := by
    rw [Real.rpow_eq_pow, Real.rpow_div_two_eq_sqrt (3 : ℝ) hQ.le]
    norm_num
  have z9 := M13.homothety_volume_image ((S.flow k).metric (S.base k).1)
    (M13.ado ((S.flow k).metric (S.base k).1)
      (S.scale k) (S.aez k))
    (Diffeomorph.refl (𝓡 3) ((S.flow k).slice (S.base k).1).carrier ∞)
    (S.scale k) (S.aez k)
    (M13.aNS ((S.flow k).metric (S.base k).1)
      (S.scale k) (S.aez k)) (S.aj2 k rho)
  simp only [Diffeomorph.coe_refl, image_id, Nat.cast_ofNat] at z9
  rw [xg] at z9
  rw [z9]
  have heq : ENNReal.ofReal v = ENNReal.ofReal (Real.sqrt (S.scale k) ^ 3) *
      ENNReal.ofReal (v / Real.sqrt (S.scale k) ^ 3) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg yT.le 3),
      mul_div_cancel₀ _ (pow_ne_zero 3 yT.ne')]
  rw [heq]
  exact mul_le_mul_right hv _
theorem ySM
    (hC : kD.{u}) {S : aew.{u}}
    {epsilon aQJ kappa r₀ mu : ℝ}
    (H : bf6 S epsilon aQJ kappa r₀ mu)
    (hbound : bDu S) :
    ∃ rho v : ℝ, 0 < rho ∧ 0 < v ∧ ∀ᶠ k : ℕ in atTop,
      ENNReal.ofReal v ≤ m7
        (M13.ado ((S.flow k).metric (S.base k).1)
          (S.scale k) (S.aez k))
        (RiemannianMetric.ball
          (M13.ado ((S.flow k).metric (S.base k).1)
            (S.scale k) (S.aez k)) (S.base k).2 rho) := by
  obtain ⟨rho, v, jD, hv, z9⟩ :=
    gLB hC H hbound
  refine ⟨rho, v, jD, hv, ?_⟩
  filter_upwards [z9] with k hk
  exact mgD hk
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.bY
attribute [local instance] aK7 aK8 aK9
  bsl bZx bZy
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [T3Space M] [SecondCountableTopology M] [Qg M] [Ql M]
  {J : Set ℝ}
omit [Qg M] [Ql M] in
theorem gCX (F : bY 3 M J) (t : ℝ) :
    ame (F.metric t) (F.shrink.metric t)
      (Poincare.Manifold.buK (𝓡 3) M) 1 := by
  let e := Poincare.Manifold.buK (𝓡 3) M
  have hid : e.symm ∘ e = id := by funext x; exact e.symm_apply_apply x
  intro x v w
  change (F.a5z e.symm |>.metric t).inner (e x)
    (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w) = _
  rw [eOe]
  have hi := mfderiv_comp x (e.symm.mdifferentiable (by simp) (e x))
    (e.mdifferentiable (by simp) x)
  rw [hid, mfderiv_id] at hi
  have hv := congrArg (fun L => L v) hi
  have hw := congrArg (fun L => L w) hi
  change v = mfderiv (𝓡 3) (𝓡 3) e.symm (e x)
    (mfderiv (𝓡 3) (𝓡 3) e x v) at hv
  change w = mfderiv (𝓡 3) (𝓡 3) e.symm (e x)
    (mfderiv (𝓡 3) (𝓡 3) e x w) at hw
  rw [← hv, ← hw, e.symm_apply_apply, one_mul]
noncomputable def fS5 (F : bY 3 M J) (t : ℝ)
    (A : nJ (F.shrink.metric t)) : nJ (F.metric t) :=
  A.eas (F.gCX t) (F.connection t)
@[simp] theorem ae59 (F : bY 3 M J) (t : ℝ)
    (A : nJ (F.shrink.metric t)) :
    (F.fS5 t A).epsilon = A.epsilon := rfl
@[simp] theorem ae6a (F : bY 3 M J) (t : ℝ)
    (A : nJ (F.shrink.metric t)) :
    (F.fS5 t A).aan = A.aan := rfl
@[simp] theorem ae6b (F : bY 3 M J) (t : ℝ)
    (A : nJ (F.shrink.metric t)) :
    (F.fS5 t A).carrier = equivShrink M ⁻¹' A.carrier := rfl
@[simp] theorem ae6c (F : bY 3 M J) (t : ℝ)
    (A : nJ (F.shrink.metric t)) :
    (F.fS5 t A).core = equivShrink M ⁻¹' A.core := rfl
@[simp] theorem ae6d (F : bY 3 M J) (t : ℝ)
    (A : nJ (F.shrink.metric t)) :
    (F.fS5 t A).connection = F.connection t := rfl
end PoincareMT.bY
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe v u
namespace PoincareMT
attribute [local instance] bY.aMS bY.aTa
  oz.cbE oz.dDq
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qg M] [Ql M] [T3Space M]
namespace bY
omit [Qg M] [Ql M] [T3Space M] in
theorem lDE {J : Set ℝ} (F : bY 3 M J) (t : ℝ) :
    ame (F.metric t) (F.ulift.metric t)
      (Poincare.Manifold.bdh (𝓡 3) M :
        Qf (𝓡 3) (𝓡 3) (ULift.{v} M) M ∞).symm 1 := by
  let e : Qf (𝓡 3) (𝓡 3) M (ULift.{v} M) ∞ :=
    (Poincare.Manifold.bdh (𝓡 3) M).symm
  have hid : e.symm ∘ e = id := by funext x; exact e.symm_apply_apply x
  intro x a b
  change (F.a5z e.symm |>.metric t).inner (e x)
    (mfderiv (𝓡 3) (𝓡 3) e x a) (mfderiv (𝓡 3) (𝓡 3) e x b) = _
  rw [eOe]
  have hi := mfderiv_comp x (e.symm.mdifferentiable (by simp) (e x))
    (e.mdifferentiable (by simp) x)
  rw [hid, mfderiv_id] at hi
  have ha := congrArg (fun L => L a) hi
  have hb := congrArg (fun L => L b) hi
  change a = mfderiv (𝓡 3) (𝓡 3) e.symm (e x)
    (mfderiv (𝓡 3) (𝓡 3) e x a) at ha
  change b = mfderiv (𝓡 3) (𝓡 3) e.symm (e x)
    (mfderiv (𝓡 3) (𝓡 3) e x b) at hb
  rw [← ha, ← hb, e.symm_apply_apply, one_mul]
noncomputable def inZ {J : Set ℝ} (F : bY 3 M J) (t : ℝ)
    (A : nJ ((F.ulift : bY 3 (ULift.{v} M) J).metric t)) :
    nJ (F.metric t) :=
  A.eas (F.lDE t) (F.connection t)
@[simp] theorem ae6e {J : Set ℝ} (F : bY 3 M J) (t : ℝ)
    (A : nJ ((F.ulift : bY 3 (ULift.{v} M) J).metric t)) :
    (F.inZ t A).epsilon = A.epsilon := rfl
@[simp] theorem ae6f {J : Set ℝ} (F : bY 3 M J) (t : ℝ)
    (A : nJ ((F.ulift : bY 3 (ULift.{v} M) J).metric t)) :
    (F.inZ t A).aan = A.aan := rfl
@[simp] theorem ae6g {J : Set ℝ} (F : bY 3 M J) (t : ℝ)
    (A : nJ ((F.ulift : bY 3 (ULift.{v} M) J).metric t)) :
    (F.inZ t A).core = ULift.up ⁻¹' A.core := rfl
end bY
namespace oz
variable [T2Space M] [SecondCountableTopology M] [Qi M]
variable (K : oz 3 M)
noncomputable def inJ {t epsilon : ℝ}
    (N : amh (K.ulift : oz 3 (ULift.{v} M)) t epsilon) :
    amh K t epsilon :=
  N.eSs (Poincare.Manifold.bdh (𝓡 3) M).symm
    (fun s _ => K.flow.lDE s)
@[simp] theorem ae6h {t epsilon : ℝ}
    (N : amh (K.ulift : oz 3 (ULift.{v} M)) t epsilon) :
    (K.inJ N).center = N.center.down := rfl
theorem lEf
    (hno : aRm K) :
    aRm
      (K.ulift : oz 3 (ULift.{v} M)) := by
  rintro ⟨f, hf⟩
  exact hno ⟨Homeomorph.ulift ∘ f, Homeomorph.ulift.isOpenEmbedding.comp hf⟩
end oz
end PoincareMT
end
section
noncomputable section
open scoped Manifold ContDiff Bundle ENNReal Topology
open Poincare.Geometry.Riemannian.akh
universe u
namespace PoincareMT
private theorem pdF
    {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (c : ℝ) (hc : 0 < c) (x : M)
    (v w : Qc (𝓡 3) x)
    (acN : (ac3 g c hc).inner x v v *
      (ac3 g c hc).inner x w w -
      ((ac3 g c hc).inner x v w) ^ 2 ≠ 0) :
    g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 ≠ 0 := by
  intro h
  apply acN
  simp only [a0l]
  calc
    _ = c ^ 2 * (g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2) := by ring
    _ = 0 := by rw [h, mul_zero]
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qg M] [Ql M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qi M]
omit [Qg M] [Ql M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M] in
theorem iny
    {g : RiemannianMetric 3 M} {D : aO g} (aeV : cSt D) :
    aC7 g D := by
  obtain ⟨c, hc, kq⟩ := aeV
  refine ⟨c, hc, fun x v w hv hw hvw => ?_⟩
  simp [aO.oH, kq, hv, hw, hvw]
theorem wcz
    (K : oz 3 M) (hcompact : Qh (Set.univ : Set M))
    (aeV : aC7 (K.flow.metric 0)
      (K.flow.connection 0)) :
    Nonempty (o9L K) := by
  classical
  let : CompactSpace M := ⟨hcompact⟩
  obtain ⟨c, hc, hsec⟩ := aeV
  let g := ac3 (K.flow.metric 0) c hc
  let D := asA (K.flow.metric 0) (K.flow.connection 0) c hc
  have hg : ∀ x (v w : Qc (𝓡 3) x),
      g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 ≠ 0 →
      g.abj.oH x v w = 1 := by
    intro x v w acN
    have heq : g.abj.oH x v w =
        D.oH x v w := by
      simp only [aO.oH, g.abj.bHY D]
      rfl
    rw [heq, cN6,
      (K.flow.connection 0).cOk x c (hsec x) v w
        (pdF _ c hc x v w acN),
      inv_mul_cancel₀ hc.ne']
  obtain ⟨q, c8b, bTD, cg2, eaj⟩ := g7E g hg
  let : Finite (b80 q) := jfJ q cg2
  let Γ := ULift.{u} (b80 q)
  let : Fintype Γ := Fintype.ofFinite Γ
  let gs := ac3 (ady 3) c⁻¹ (inv_pos.mpr hc)
  let Ds := asA (ady 3)
    (ady 3).abj c⁻¹ (inv_pos.mpr hc)
  have wcA : aC7 gs Ds := by
    refine ⟨c, hc, fun x v w hv hw hvw => ?_⟩
    have acN : gs.inner x v v * gs.inner x w w - (gs.inner x v w) ^ 2 ≠ 0 := by
      rw [hv, hw, hvw]
      norm_num
    rw [cN6,
      emZ x v w
        (pdF _ c⁻¹ (inv_pos.mpr hc) x v w acN),
      inv_inv, mul_one]
  refine ⟨{
    aQD := M
    bAN := inferInstance
    bF1 := inferInstance
    bTy := inferInstance
    jJL := gs
    o9M := Ds
    v5W := wcA
    cgZ := K.flow.metric 0
    dDe := K.flow.connection 0
    gCw := Diffeomorph.refl (𝓡 3) M ∞
    group := Γ
    imt := inferInstance
    imu := inferInstance
    action := fun a x => a.down • x
    lCf := fun x => one_smul (b80 q) x
    lCg := fun a b x => mul_smul a.down b.down x
    imv := ?_
    cSo := fun a => jfL q a.down
    lCh := fun a x y => nPQ q a.down x y
    v5X := fun a => ⟨dxj a.down.val,
      kIn q cg2 a.down,
      fun x => kIo q a.down x⟩
    quotient_map := q
    eR3 := bTD
    do7 := c8b
    lCi := ?_
    imw := ?_
    lCj := ?_
  }⟩
  · intro a x ha
    apply ULift.ext
    exact g7D q cg2 a.down x ha
  · intro x v w
    change _ = c⁻¹ * (ady 3).inner x v w
    rw [← eaj x v w, a0l, ← mul_assoc, inv_mul_cancel₀ hc.ne',
      one_mul]
  · intro x v w
    simp only [Diffeomorph.coe_refl, id_eq, mfderiv_id, ContinuousLinearMap.id_apply]
  · intro x y
    change q x = q y ↔ ∃ a : Γ, a.down • x = y
    rw [jfK g q cg2 eaj]
    exact ⟨fun ⟨a, ha⟩ => ⟨ULift.up a, ha⟩, fun ⟨a, ha⟩ => ⟨a.down, ha⟩⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
namespace PoincareMT.aFB.Positive
theorem jKb {epsilon delta u : ℝ} {B : abl}
    (he : 0 < epsilon) (hed : epsilon ≤ delta) (hu : u < 1)
    (hB : acF epsilon u B) : acF delta u B := by
  obtain ⟨hsmooth, bound, hbound, nQ⟩ := hB
  refine ⟨?_, bound, hbound.trans_le (pow_le_pow_left₀ he.le hed 2), ?_⟩
  · intro q a b
    exact (hsmooth q a b).mono
      (Set.prod_mono subset_rfl (aEd.bC8 he hed))
  · intro z hz
    exact (aEd.dDj hu B z
      (Nat.floor_mono ((inv_le_inv₀ (he.trans_le hed) he).2 hed))).trans
      (nQ z (aEd.bC8 he hed hz))
end PoincareMT.aFB.Positive
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.d9
private theorem wi1
    {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (U : Set M) (x y : M) :
    adk g U x y = adk g U y x := by
  suffices h : ∀ x y, adk g U y x ≤ adk g U x y from
    le_antisymm (h y x) (h x y)
  intro x y
  apply le_sInf
  rintro l ⟨γ, hγ, hγ0, hγ1, hγU, rfl⟩
  let r : ℝ → ℝ := fun t => 1 - t
  have hr : MapsTo r (Icc 0 1) (Icc 0 1) := by
    intro t ht
    exact ⟨by dsimp [r]; linarith [ht.2], by dsimp [r]; linarith [ht.1]⟩
  have hrC : Qk 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 r := by
    rw [contMDiff_iff_contDiff]
    fun_prop
  have hrev : Qj 𝓘(ℝ, ℝ) (𝓡 3) 1 (γ ∘ r) (Icc 0 1) :=
    hγ.comp hrC.contMDiffOn hr
  have uj : g.pathELength (γ ∘ r) 0 1 = g.pathELength γ 0 1 := by
    let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    change Manifold.pathELength (𝓡 3) (γ ∘ r) 0 1 =
      Manifold.pathELength (𝓡 3) γ 0 1
    have hanti : AntitoneOn r (Icc 0 1) := fun _ _ _ _ hab => sub_le_sub_left hab 1
    have hd : DifferentiableOn ℝ r (Icc 0 1) := by
      exact (show Differentiable ℝ r by fun_prop).differentiableOn
    simpa only [r, sub_self, sub_zero] using
      Manifold.pathELength_comp_of_antitoneOn (I := 𝓡 3) (M := M) (γ := γ)
        (f := r) zero_le_one hanti hd (by
          simpa only [r, sub_self, sub_zero] using hγ.mdifferentiableOn one_ne_zero)
  apply (sInf_le ?_).trans_eq uj
  exact ⟨γ ∘ r, hrev, by simpa [r] using hγ1, by simpa [r] using hγ0,
    image_subset_iff.mpr (fun t ht => hγU ⟨r t, hr ht, rfl⟩), rfl⟩
private theorem wi2
    {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {γ : ℝ → M} {L t : ℝ}
    (hγ : Qt 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (L - t)) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => γ (L - s)) t 1 =
      -mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (L - t) 1 := by
  have hr : Qy (fun s : ℝ => L - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub L
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (γ ∘ fun s => L - s) t 1 = _
  rw [mfderiv_comp_apply t (hγ.mdifferentiableAt (by simp))
    hr.differentiableAt.mdifferentiableAt]
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => L - s) t 1 = -1 := by
    have hd' : fderiv ℝ (fun s : ℝ => L - s) t 1 = -1 := by
      rw [fderiv_eq_smul_deriv, one_smul, hr.deriv]
    erw [mfderiv_eq_fderiv, hd']
  rw [hd]
  exact (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (L - t)).map_neg 1
theorem pfX {α : ℝ} (hα : 0 < α) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {M : Type u} [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
        [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
        (N : d9 g),
        N.epsilon ≤ ε₀ → ∀ {γ : ℝ → M} {L : ℝ},
        N.scale / (100 * N.epsilon) < L →
        g.og γ (Icc 0 L) →
        (∀ t ∈ Icc 0 L, γ t ∈ N.carrier) →
        (∀ t ∈ Icc 0 L,
          g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) = 1) →
        (∀ a ∈ Icc (0 : ℝ) L, ∀ b ∈ Icc (0 : ℝ) L,
          a ≤ b → ENNReal.ofReal (b - a) ≤
            adk g N.carrier (γ a) (γ b)) →
        ∀ {σ : ℝ}, |σ| = 1 →
        σ * (N.dD (γ 0)).2 < σ * (N.dD (γ L)).2 →
        ∀ t ∈ Icc 0 L,
        let a : TangentSpace (𝓡 3) (γ t) := N.scale⁻¹ •
          mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
            N.cO (N.dD (γ t)) (0, 1)
        g.cV (γ t) (σ • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1 - a) < α := by
  obtain ⟨ε₀, hε₀, aIm⟩ := wi3.{u} hα
  refine ⟨ε₀, hε₀, ?_⟩
  intro M _ _ _ _ _ _ _ g N hN γ L hL hγ o7 hunit ahG σ hσ aAg t ht
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hσ with rfl | rfl
  · simpa only [one_mul, one_smul] using
      aIm N hN hL hγ o7 hunit ahG (by simpa using aAg) t ht
  · let η : ℝ → M := fun s => γ (L - s)
    have hrev (s : ℝ) (hs : s ∈ Icc 0 L) : L - s ∈ Icc 0 L :=
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hη : g.og η (Icc 0 L) := by
      intro s hs
      have hmem : (-1 : ℝ) * s + L ∈ Icc 0 L := by
        convert hrev s hs using 1
        ring
      simpa only [neg_one_mul, neg_add_eq_sub] using hγ.bip (-1) L s hmem
    have wi4 : ∀ s ∈ Icc 0 L, η s ∈ N.carrier :=
      fun s hs => o7 (L - s) (hrev s hs)
    have hd (s : ℝ) (hs : s ∈ Icc 0 L) :
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) η s 1 =
          -mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (L - s) 1 :=
      wi2 (hγ.contMDiffAt (hrev s hs))
    have fLj : ∀ s ∈ Icc 0 L,
        g.cV (η s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) η s 1) = 1 := by
      intro s hs
      rw [hd s hs]
      simpa only [RiemannianMetric.cV, map_neg, neg_apply, neg_neg] using
        hunit (L - s) (hrev s hs)
    have wi5 : ∀ a ∈ Icc (0 : ℝ) L, ∀ b ∈ Icc (0 : ℝ) L,
        a ≤ b → ENNReal.ofReal (b - a) ≤ adk g N.carrier (η a) (η b) := by
      intro a ha b hb hab
      have h := ahG (L - b) (hrev b hb) (L - a) (hrev a ha) (by linarith)
      rw [wi1] at h
      have heq : L - a - (L - b) = b - a := by ring
      simpa only [η, heq] using h
    have wi6 : (N.dD (η 0)).2 < (N.dD (η L)).2 := by
      dsimp only [η]
      simp only [sub_zero, sub_self]
      simpa only [neg_one_mul, neg_lt_neg_iff] using aAg
    have h := aIm N hN hL hη wi4 fLj wi5 wi6
      (L - t) (hrev t ht)
    dsimp only at h ⊢
    rw [hd (L - t) (hrev t ht)] at h
    have heq : L - (L - t) = t := by ring
    dsimp only [η] at h
    rw [heq] at h
    simpa only [neg_one_smul] using h
end PoincareMT.d9
end
end
section
set_option maxSynthPendingDepth 8
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.aaI
private theorem zoF
    {E : Type*} [Qw E] [NormedSpace ℝ E]
    {f : ℝ → E} {l r σ : ℝ} (hσ : σ ∈ Icc l r)
    (hf : ∀ t ∈ Icc l r, Qr ℝ f t)
    {C K D : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (oC : ‖f σ‖ ≤ D)
    (hbound : ∀ t ∈ Icc l r, ‖deriv f t‖ ≤ C + K * ‖f t‖)
    {t : ℝ} (ht : t ∈ Icc l r) :
    ‖f t‖ ≤ max D 1 * Real.exp ((C + K) * |t - σ|) := by
  let g : ℝ → E := fun s => f (s + σ)
  have hmem {s : ℝ} (hs : s ∈ Icc (l - σ) (r - σ)) : s + σ ∈ Icc l r := by
    constructor <;> linarith [hs.1, hs.2]
  have hg {s : ℝ} (hs : s ∈ Icc (l - σ) (r - σ)) :
      Qy g (deriv f (s + σ)) s := by
    simpa only [g, Function.comp_def, id_eq, one_smul] using
      (hf _ (hmem hs)).hasDerivAt.scomp s ((hasDerivAt_id s).add_const σ)
  have h := fgB (convex_Icc (l - σ) (r - σ))
    (show (0 : ℝ) ∈ Icc (l - σ) (r - σ) by constructor <;> linarith [hσ.1, hσ.2])
    (fun s hs => (hg hs).differentiableAt) hC hK
    (show ‖g 0‖ ≤ D by simpa [g] using oC)
    (fun s hs => (hg hs).deriv ▸ hbound _ (hmem hs))
    (show t - σ ∈ Icc (l - σ) (r - σ) by constructor <;> linarith [ht.1, ht.2])
  simpa [g] using h
theorem jL0
    (n d : ℕ) (K Z : ℕ → ℝ) (hK : ∀ j, 0 ≤ K j)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {M : Type*} [Qb M] [T2Space M]
        [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
        {J : Set ℝ} (F : bY n M J), IsOpen J →
        ∀ {U : Set (Qa ℝ (Fin n))}, IsOpen U →
        ∀ {e : Qa ℝ (Fin n) → M}, Qj (𝓡 n) (𝓡 n) ∞ e U →
        (∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible) →
        ∀ {l r σ : ℝ}, Icc l r ⊆ J → r - l ≤ 1 → σ ∈ Icc l r →
        ∀ {x : Qa ℝ (Fin n)}, x ∈ U →
        (∀ t ∈ Icc l r, ∀ v,
          a * ‖v‖ ^ 2 ≤ (F.metric t).c7 e x v v ∧
          (F.metric t).c7 e x v v ≤ b * ‖v‖ ^ 2) →
        (∀ j ≤ d, ∀ t ∈ Icc l r,
          (F.connection t).aah j (e x) ≤ K j) →
        (∀ j ≤ d, ‖iteratedFDeriv ℝ j ((F.metric σ).c7 e) x‖ ≤ Z j) →
        ∀ j ≤ d,
          (∀ t ∈ Icc l r,
            ‖iteratedFDeriv ℝ j ((F.metric t).c7 e) x‖ ≤ B) ∧
          (∀ s ∈ Icc l r, ∀ t ∈ Icc l r,
            ‖iteratedFDeriv ℝ j ((F.metric t).c7 e) x -
              iteratedFDeriv ℝ j ((F.metric s).c7 e) x‖ ≤ B * |t - s|) := by
  induction d with
  | zero =>
      let C := 2 * (n : ℝ) ^ 3 * K 0 * b
      have hC : 0 ≤ C := by have := hK 0; dsimp [C]; positivity
      refine ⟨max b C, le_max_of_le_left hb, ?_⟩
      intro M _ _ _ _ J F hJ U hU e he hi l r σ hsub hlen hσ x hx hell kq oC j hj
      have hj0 : j = 0 := by omega
      subst j
      have hnorm (t : ℝ) (ht : t ∈ Icc l r) :
          ‖(F.metric t).c7 e x‖ ≤ b := by
        apply atf.cyO _ hb
        · exact fun u v => (F.metric t).symm _ _ _
        · intro v
          have hn : 0 ≤ (F.metric t).c7 e x v v :=
            (mul_nonneg ha.le (sq_nonneg ‖v‖)).trans (hell t ht v).1
          rw [abs_of_nonneg hn]
          exact (hell t ht v).2
      refine ⟨fun t ht => ?_, ?_⟩
      · simpa only [norm_iteratedFDeriv_zero] using (hnorm t ht).trans (le_max_left b C)
      · intro s hs t ht
        have hd (u : ℝ) (hu : u ∈ Icc l r) :=
          F.gFc hJ hU he (hsub hu) hx
        have aq1 (u : ℝ) (hu : u ∈ Icc l r) :
            ‖deriv (fun v => (F.metric v).c7 e x) u‖ ≤ C := by
          apply F.pqL hJ hU he (hsub hu) hx hb (hK 0)
            (fun v => (hell u hu v).2)
          simpa only [aO.aXU] using kq 0 le_rfl u hu
        have h := (convex_Icc l r).norm_image_sub_le_of_norm_deriv_le hd aq1 hs ht
        simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
          LinearIsometryEquiv.norm_map, Real.norm_eq_abs] using
          h.trans (mul_le_mul_of_nonneg_right (le_max_right b C) (abs_nonneg (t - s)))
  | succ q ih =>
      obtain ⟨B, hB, aeH⟩ := ih
      let D := max B 1
      have hD : 1 ≤ D := le_max_right _ _
      obtain ⟨C, hC, aoC⟩ := c0V n q K hK ha hb D hD
      let E := max (Z (q + 1)) 1 * Real.exp (C + C)
      have hE : 0 ≤ E := by dsimp [E]; positivity
      let L := C * (1 + E)
      have hL : 0 ≤ L := by dsimp [L]; positivity
      refine ⟨max B (max E L), le_max_of_le_left hB, ?_⟩
      intro M _ _ _ _ J F hJ U hU e he hi l r σ hsub hlen hσ x hx hell kq oC j hj
      have hp := aeH F hJ hU he hi hsub hlen hσ hx hell
        (fun k hk => kq k (by omega)) (fun k hk => oC k (by omega))
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · have hd (t : ℝ) (ht : t ∈ Icc l r) : Qr ℝ
            (fun s => iteratedFDeriv ℝ (q + 1) ((F.metric s).c7 e) x) t := by
          have hs := cl0 (F.cux hJ hU he) hJ hU (q + 1)
          exact ((hs.contDiffAt (x := (t, x)) ((hJ.prod hU).mem_nhds ⟨hsub ht, hx⟩)).comp t
            (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
        have ay2 (t : ℝ) (ht : t ∈ Icc l r) :
            ‖deriv (fun s => iteratedFDeriv ℝ (q + 1) ((F.metric s).c7 e) x) t‖ ≤
              C * (1 + ‖iteratedFDeriv ℝ (q + 1) ((F.metric t).c7 e) x‖) := by
          apply aoC F hJ hU he hi (hsub ht) hx
            (fun v => (hell t ht v).1) (fun v => (hell t ht v).2)
            (fun k hk => kq k hk t ht)
          intro k hk hkq
          exact ((hp k hkq).1 t ht).trans ((le_max_left B 1).trans
            (by simpa only [pow_one] using pow_le_pow_right₀ hD hk))
        have hnorm (t : ℝ) (ht : t ∈ Icc l r) :
            ‖iteratedFDeriv ℝ (q + 1) ((F.metric t).c7 e) x‖ ≤ E := by
          have h := zoF hσ hd hC hC (oC (q + 1) le_rfl)
            (fun s hs => by simpa only [mul_add, mul_one] using ay2 s hs) ht
          apply h.trans
          apply mul_le_mul_of_nonneg_left _ (le_trans (by norm_num) (le_max_right _ _))
          apply Real.exp_le_exp.mpr
          have habs : |t - σ| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hσ.1, hσ.2]
          nlinarith
        have aq1 (t : ℝ) (ht : t ∈ Icc l r) :
            ‖deriv (fun s => iteratedFDeriv ℝ (q + 1) ((F.metric s).c7 e) x) t‖ ≤ L :=
          (ay2 t ht).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hnorm t ht)) hC)
        refine ⟨fun t ht => (hnorm t ht).trans ((le_max_left E L).trans (le_max_right B _)), ?_⟩
        intro s hs t ht
        have h := (convex_Icc l r).norm_image_sub_le_of_norm_deriv_le hd aq1 hs ht
        simpa only [Real.norm_eq_abs] using h.trans (mul_le_mul_of_nonneg_right
          ((le_max_right E L).trans (le_max_right B _)) (norm_nonneg (t - s)))
      · obtain ⟨hn, hl⟩ := hp j (by omega)
        exact ⟨fun t ht => (hn t ht).trans (le_max_left B _),
          fun s hs t ht => (hl s hs t ht).trans
            (mul_le_mul_of_nonneg_right (le_max_left B _) (abs_nonneg (t - s)))⟩
end PoincareMT.aaI
end
section
noncomputable section
set_option maxSynthPendingDepth 12
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aaI
open Bootstrap
def aEy (n : ℕ) :
    Jet (Qa ℝ (Fin n)) (aaT n) 2 →L[ℝ] afh n :=
  let E := Qa ℝ (Fin n)
  let V := aaT n
  ((continuousMultilinearCurryFin0 ℝ E V).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj 0)).prod
      (((continuousMultilinearCurryFin1 ℝ E V).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.proj 1)).prod
        (((continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] V)).toContinuousLinearEquiv.toContinuousLinearMap.comp
          (continuousMultilinearCurryRightEquiv' ℝ 1 E V).toContinuousLinearEquiv.toContinuousLinearMap).comp
            (ContinuousLinearMap.proj 2)))
theorem aRi {n : ℕ}
    (f : ℝ × Qa ℝ (Fin n) → aaT n)
    (z : ℝ × Qa ℝ (Fin n)) :
    aEy n (ah6 2 f z) = aax (fun x => f (z.1, x)) z.2 := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · ext u v w
      simp only [aEy, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        ContinuousLinearEquiv.coe_coe, continuousMultilinearCurryFin1_apply, aax]
      change iteratedFDeriv ℝ 1 (fun x => f (z.1, x)) z.2 (Fin.snoc 0 u) v w = _
      rw [iteratedFDeriv_one_apply]
      simp
    · ext u v w y
      simp [aEy, aax]
      change iteratedFDeriv ℝ 2 (fun x => f (z.1, x)) z.2 ![u, v] w y = _
      rw [iteratedFDeriv_two_apply]
      rfl
def a0J (n : ℕ) := a5C n ∘ aEy n
def boI (n : ℕ) : Set (Jet (Qa ℝ (Fin n)) (aaT n) 2) :=
  (aEy n) ⁻¹' {J : afh n | J.1.IsInvertible}
theorem bAv (n : ℕ) : IsOpen (boI n) :=
  (ebl n).preimage (aEy n).continuous
theorem bIO (n : ℕ) :
    ContDiffOn ℝ ∞ (a0J n) (boI n) :=
  (pry n).comp (aEy n).contDiff.contDiffOn (fun _ h => h)
theorem zmA {E V : Type*} [Qw E] [NormedSpace ℝ E]
    [Qw V] [NormedSpace ℝ V] (n r : ℕ) (a : Jet E V (n + r)) :
    aR2 n r a 0 = a 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
      change aR2 n r (truncate (n + r) a) 0 = a 0
      rw [ih]
      rfl
theorem da7 (n r : ℕ) {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ∃ K : Set (Jet (Qa ℝ (Fin n)) (aaT n) (2 + r)),
      Qh K ∧ K ⊆ (aR2 2 r) ⁻¹' boI n ∧
      ∀ J, ‖J‖ ≤ B →
        (∀ v, a * ‖v‖ ^ 2 ≤
          (continuousMultilinearCurryFin0 ℝ (Qa ℝ (Fin n))
            (aaT n) (J 0)) v v) → J ∈ K := by
  let E := Qa ℝ (Fin n)
  let V := aaT n
  have hfd (j : ℕ) : FiniteDimensional ℝ (E [×j]→L[ℝ] V) := by
    induction j with
    | zero =>
        exact FiniteDimensional.of_injective (continuousMultilinearCurryFin0 ℝ E V).toLinearMap
          (continuousMultilinearCurryFin0 ℝ E V).injective
    | succ j ih =>
        let := ih
        exact FiniteDimensional.of_injective
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) V).toLinearMap
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) V).injective
  let : ∀ j : Fin (2 + r + 1), FiniteDimensional ℝ (E [×(j : ℕ)]→L[ℝ] V) :=
    fun j => hfd j
  let : ProperSpace (Jet E V (2 + r)) := FiniteDimensional.proper ℝ _
  let ev : Jet E V (2 + r) →L[ℝ] V :=
    (continuousMultilinearCurryFin0 ℝ E V).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj 0)
  let K := {J : Jet E V (2 + r) | ‖J‖ ≤ B ∧ ∀ v, a * ‖v‖ ^ 2 ≤ ev J v v}
  have hclosed : IsClosed K := by
    apply (isClosed_le continuous_norm continuous_const).inter
    change IsClosed {J : Jet E V (2 + r) | ∀ v, a * ‖v‖ ^ 2 ≤ ev J v v}
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro v
    exact isClosed_le continuous_const
      ((ev.continuous.clm_apply continuous_const).clm_apply continuous_const)
  have hcompact : Qh K :=
    (Metric.isCompact_iff_isClosed_bounded).mpr ⟨hclosed,
      isBounded_iff_forall_norm_le.mpr ⟨B, fun _ h => h.1⟩⟩
  refine ⟨K, hcompact, ?_, fun J hnorm hell => ⟨hnorm, hell⟩⟩
  intro J hJ
  change ((aEy n (aR2 2 r J)).1).IsInvertible
  apply aF4.bu6 ha
  intro v
  change a * ‖v‖ ^ 2 ≤ (continuousMultilinearCurryFin0 ℝ E V
    (aR2 2 r J 0)) v v
  rw [zmA]
  exact hJ.2 v
end PoincareMT.aaI
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle BigOperators
open Set
universe u
namespace PoincareMT
private theorem oKq
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 0)) M]
    [Qe (𝓡 0) ∞ M]
    (g : RiemannianMetric 0 M) (D : aO g) (m : ℕ) (x : M) :
    D.aah m x = 0 := by
  have hdim : Module.finrank ℝ (Qc (𝓡 0) x) = 0 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 0
    simp
  letI : IsEmpty (Fin (4 + m) → Fin (Module.finrank ℝ (Qc (𝓡 0) x))) :=
    ⟨fun a => Fin.elim0 (Fin.cast hdim (a 0))⟩
  simp [aO.aah, RiemannianMetric.acp]
private theorem uU6 (n : ℕ) (K α r : ℝ)
    (hK : 0 < K) (hα : 0 < α) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : Type u) [Qb N]
        [Qd (Qa ℝ (Fin n)) N] [Qe (𝓡 n) ∞ N]
        [T2Space N] [SecondCountableTopology N],
      ∀ (T : ℝ), 0 < T → T ≤ α / K →
      ∀ (F : bY n N (Set.Icc 0 T)) (p : N),
        Qh (closure ((F.metric 0).ball p r)) →
        (∀ t ∈ Set.Icc 0 T, ∀ x ∈ (F.metric 0).ball p r,
          (F.connection t).iQ x ≤ K) →
        ∀ t ∈ Set.Ioc 0 T, ∀ x ∈ (F.metric 0).ball p (r / 2),
          (F.connection t).aah 0 x ≤ C / t ^ ((0 : ℝ) / 2) := by
  refine ⟨K + 1, by linarith, ?_⟩
  intro N _ _ _ _ _ T hT hTK F p hcompact hRm t ht x hx
  have lii : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
  have esc : x ∈ (F.metric 0).ball p r := by
    exact (aaH.dA9 (F.metric 0) p hr)
      (subset_closure hx)
  have kq := hRm t lii x esc
  have hden : t ^ ((0 : ℝ) / 2) = 1 := by simp
  rw [hden, div_one, aO.aXU]
  linarith
private theorem uU7 (n l : ℕ) (K α r : ℝ)
    (hK : 0 < K) (hα : 0 < α) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : Type u) [Qb N]
        [Qd (Qa ℝ (Fin n)) N] [Qe (𝓡 n) ∞ N]
        [T2Space N] [SecondCountableTopology N],
      ∀ (T : ℝ), 0 < T → T ≤ α / K →
      ∀ (F : bY n N (Set.Icc 0 T)) (p : N),
        Qh (closure ((F.metric 0).ball p r)) →
        (∀ t ∈ Set.Icc 0 T, ∀ x : N, (F.connection t).iQ x ≤ K) →
        (∀ j ≤ l, ∀ x : N, (F.connection 0).aah j x ≤ K) →
        ∀ t ∈ Set.Icc 0 T, (0 < t ∨ 0 ≤ l) →
        ∀ x ∈ (F.metric 0).ball p (r / 2),
          (F.connection t).aah 0 x ≤
            C / t ^ (((0 - l : ℕ) : ℝ) / 2) := by
  refine ⟨K + 1, by linarith, ?_⟩
  intro N _ _ _ _ _ T hT hTK F p hcompact hRm oC t ht ajQ x hx
  have kq := hRm t ht x
  have hden : t ^ (((0 - l : ℕ) : ℝ) / 2) = 1 := by simp
  rw [hden, div_one, aO.aXU]
  linarith
private theorem uU8
    {theta s A B : ℝ} {e : ℕ}
    (lX : 0 < theta) (hs : theta / 2 ≤ s) (hB : 0 ≤ B)
    (aeH : B ≤ A / s ^ ((e : ℝ) / 2)) :
    (Real.sqrt theta) ^ e * B ≤ (Real.sqrt 2) ^ e * A := by
  have agR : 0 < s := (half_pos lX).trans_le hs
  have yT : Real.sqrt theta ≤ Real.sqrt 2 * Real.sqrt s := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith only [hs])
  have hpow :
      (Real.sqrt theta) ^ e ≤ (Real.sqrt 2) ^ e * (Real.sqrt s) ^ e := by
    simpa only [mul_pow] using
      pow_le_pow_left₀ (Real.sqrt_nonneg theta) yT e
  have hden : 0 < (Real.sqrt s) ^ e := pow_pos (Real.sqrt_pos.mpr agR) e
  have b4o : B * (Real.sqrt s) ^ e ≤ A := by
    apply (le_div_iff₀ hden).mp
    simpa only [Real.rpow_div_two_eq_sqrt _ agR.le, Real.rpow_natCast] using aeH
  calc
    (Real.sqrt theta) ^ e * B ≤ ((Real.sqrt 2) ^ e * (Real.sqrt s) ^ e) * B :=
      mul_le_mul_of_nonneg_right hpow hB
    _ = (Real.sqrt 2) ^ e * (B * (Real.sqrt s) ^ e) := by ring
    _ ≤ (Real.sqrt 2) ^ e * A :=
      mul_le_mul_of_nonneg_left b4o (pow_nonneg (Real.sqrt_nonneg 2) e)
set_option maxHeartbeats 2000000 in
private theorem oKr (n k l : ℕ) (K alpha r : ℝ)
    (hK : 0 < K) (aal : 0 < alpha) (hr : 0 < r) (hk : k ≠ 0) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (N : Type u) [Qb N]
        [Qd (Qa ℝ (Fin n)) N]
        [Qe (𝓡 n) ∞ N] [T2Space N] [SecondCountableTopology N],
      ∀ (T : ℝ), 0 < T → T ≤ alpha / K →
      ∀ (F : bY n N (Icc 0 T)) (p : N),
        Qh (closure ((F.metric 0).ball p r)) →
        (∀ t ∈ Icc 0 T, ∀ x ∈ (F.metric 0).ball p r,
          (F.connection t).iQ x ≤ K) →
        (∀ j ≤ l, ∀ x ∈ (F.metric 0).ball p r,
          (F.connection 0).aah j x ≤ K) →
        ∀ t ∈ Icc 0 T, (0 < t ∨ k ≤ l) →
        ∀ x ∈ (F.metric 0).ball p (r / 2),
          (F.connection t).aah k x ≤
            A / t ^ (((k - l : ℕ) : ℝ) / 2) := by
  classical
  let delta : ℝ := r / (2 * (k : ℝ))
  let R : ℕ → ℝ := fun j => r - (j : ℝ) * delta
  let Theta : ℝ := alpha / K
  have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hdelta : 0 < delta := div_pos hr (mul_pos (by norm_num) hkpos)
  have aed : (k : ℝ) * delta = r / 2 := by
    dsimp only [delta]
    field_simp [hkpos.ne']
  have aFu : R 0 = r := by simp only [R, Nat.cast_zero, zero_mul, sub_zero]
  have uU9 : R k = r / 2 := by
    dsimp only [R]
    rw [aed]
    ring
  have jy6 (m : ℕ) : R (m + 1) + delta = R m := by
    dsimp only [R]
    rw [Nat.cast_add, Nat.cast_one]
    ring
  have oKs {i j : ℕ} (hij : i ≤ j) : R j ≤ R i := by
    have hc : (i : ℝ) ≤ j := by exact_mod_cast hij
    dsimp only [R]
    linarith only [mul_le_mul_of_nonneg_right hc hdelta.le]
  have aby (m : ℕ) : R (m + 1) + delta ≤ r := by
    rw [jy6 m]
    simpa only [aFu] using oKs (Nat.zero_le m)
  obtain ⟨L, G, hL, hG, aix⟩ :=
    aaH.lik n K alpha delta hK hdelta
  have apj (m : ℕ) :
      ∀ (N : Type u) [Qb N]
        [Qd (Qa ℝ (Fin n)) N]
        [Qe (𝓡 n) ∞ N] [T2Space N],
      ∀ (T : ℝ), 0 < T → T ≤ alpha / K →
      ∀ (F : bY n N (Icc 0 T)) (p : N),
        Qh (closure ((F.metric 0).ball p r)) →
        (∀ t ∈ Icc 0 T, ∀ y ∈ (F.metric 0).ball p r,
          (F.connection t).iQ y ≤ K) →
        ∀ x ∈ (F.metric 0).ball p (R (m + 1)),
        ∃ C : Set N, Qh C ∧
          (∀ i ≤ m, C ⊆ (F.metric 0).ball p (R i)) ∧
          x ∈ C ∧ ∃ eta : ℝ → N → ℝ,
          Qn (Function.uncurry eta) (Icc 0 T ×ˢ C) ∧
          (∀ t ∈ Icc 0 T, ∀ y ∈ C, 0 ≤ eta t y) ∧
          (∀ t ∈ Icc 0 T, ∀ y ∈ C, eta t y ≤ 1) ∧
          (∀ t ∈ Icc 0 T, ∀ y ∈ C \ interior C, eta t y = 0) ∧
          (∀ t ∈ Icc 0 T, eta t x = 1) ∧
          aaH.ffM F.metric F.connection T C eta L G := by
    intro N _ _ _ _ T hT hTK F p hcompact hRm x hx
    obtain ⟨Rc, uVa, ae1G, hC, bqH, an1⟩ :=
      aaH.uVb F hK hr hdelta
        hT.le hTK p x hcompact hRm hx (aby m)
    let C : Set N := {y | (F.metric 0).edist x y ≤ ENNReal.ofReal Rc}
    have fMv : ∀ i ≤ m, C ⊆ (F.metric 0).ball p (R i) := by
      intro i him y hy
      have hrad : R (m + 1) + 3 * delta / 4 ≤ R i := by
        calc
          R (m + 1) + 3 * delta / 4 ≤ R m := by
            linarith only [jy6 m, hdelta]
          _ ≤ R i := oKs him
      have azk := bqH hy
      change (F.metric 0).edist p y <
        ENNReal.ofReal (R (m + 1) + 3 * delta / 4) at azk
      change (F.metric 0).edist p y < ENNReal.ofReal (R i)
      exact azk.trans_le (ENNReal.ofReal_le_ofReal hrad)
    have daO : C ⊆ (F.metric 0).ball p r := by
      simpa only [aFu] using fMv 0 (Nat.zero_le m)
    have uVc : ∀ t ∈ Icc 0 T, ∀ y ∈ C,
        (F.connection t).iQ y ≤ K := by
      intro t ht y hy
      exact hRm t ht y (daO hy)
    have ana : ∀ t ∈ Icc 0 T,
        closure ((F.metric t).ball x (aaH.ffN n alpha delta)) ⊆ C := by
      simpa only [aaH.ffN] using an1
    obtain ⟨hxC, eta, jh, aqQ, a0o, fq, hcenter, hsupport⟩ :=
      aix N T hT.le hTK F x C hC ana uVc
    exact ⟨C, hC, fMv, hxC, eta, jh, aqQ, a0o, fq, hcenter, hsupport⟩
  let P : ℕ → ℝ → Prop := fun j A =>
    ∀ (N : Type u) [Qb N]
      [Qd (Qa ℝ (Fin n)) N]
      [Qe (𝓡 n) ∞ N] [T2Space N] [SecondCountableTopology N],
    ∀ (T : ℝ), 0 < T → T ≤ alpha / K →
    ∀ (F : bY n N (Icc 0 T)) (p : N),
      Qh (closure ((F.metric 0).ball p r)) →
      (∀ t ∈ Icc 0 T, ∀ x ∈ (F.metric 0).ball p r,
        (F.connection t).iQ x ≤ K) →
      (∀ i ≤ l, ∀ x ∈ (F.metric 0).ball p r,
        (F.connection 0).aah i x ≤ K) →
      ∀ t ∈ Icc 0 T, (0 < t ∨ j ≤ l) →
      ∀ x ∈ (F.metric 0).ball p (R j),
        (F.connection t).aah j x ≤
          A / t ^ (((j - l : ℕ) : ℝ) / 2)
  have hInd : ∀ j, j ≤ k → ∃ A : ℝ, 0 < A ∧ P j A := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hjk
      cases j with
      | zero =>
        refine ⟨K + 1, by linarith, ?_⟩
        intro N _ _ _ _ _ T hT hTK F p hcompact hRm oC t ht ajQ x hx
        have esc : x ∈ (F.metric 0).ball p r := by simpa only [aFu] using hx
        have kq := hRm t ht x esc
        rw [Nat.zero_sub, Nat.cast_zero, zero_div, Real.rpow_zero,
          div_one, aO.aXU]
        linarith only [kq]
      | succ m =>
        have aeH (i : Fin (m + 1)) : ∃ A : ℝ, 0 < A ∧ P (i : ℕ) A :=
          ih (i : ℕ) i.isLt (by omega)
        choose A hA bFk using aeH
        let H : ℝ := 1 + ∑ i : Fin (m + 1), (Real.sqrt 2) ^ ((i : ℕ) - l) * A i
        have hterm (i : Fin (m + 1)) : 0 ≤ (Real.sqrt 2) ^ ((i : ℕ) - l) * A i :=
          mul_nonneg (pow_nonneg (Real.sqrt_nonneg 2) _) (hA i).le
        have cZD : 0 ≤ ∑ i : Fin (m + 1), (Real.sqrt 2) ^ ((i : ℕ) - l) * A i :=
          Finset.sum_nonneg (fun i _ => hterm i)
        have a8C : 0 < H := by dsimp only [H]; linarith only [cZD]
        have hHi (i : Fin (m + 1)) : (Real.sqrt 2) ^ ((i : ℕ) - l) * A i ≤ H := by
          have hi : (Real.sqrt 2) ^ ((i : ℕ) - l) * A i ≤
              ∑ j : Fin (m + 1), (Real.sqrt 2) ^ ((j : ℕ) - l) * A j :=
            Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ i)
          dsimp only [H]
          linarith only [hi]
        by_cases nW : m + 1 ≤ l
        · let U : ℝ := max ((9 * H ^ 2 + 1) * K ^ 2)
            (aaH.dQL (aaH.dBa H)
              (aaH.dBb n m (max 1 Theta) H) L G (1 + Theta))
          refine ⟨1 + Real.sqrt U, by positivity, ?_⟩
          intro N _ _ _ _ _ T hT hTK F p hcompact hRm oC t ht ajQ x hx
          obtain ⟨C, hC, fMv, hxC, eta, jh, aqQ, a0o,
              fq, hcenter, hsupport⟩ :=
            apj m N T hT hTK F p hcompact hRm x hx
          have daO : C ⊆ (F.metric 0).ball p r := by
            simpa only [aFu] using fMv 0 (Nat.zero_le m)
          have hbound : ∀ i ≤ m, ∀ s ∈ Icc 0 T, ∀ y ∈ C,
              (F.connection s).aah i y ≤ H := by
            intro i him s hs y hy
            let ii : Fin (m + 1) := ⟨i, Nat.lt_succ_of_le him⟩
            have hil : i ≤ l := by omega
            have hp := bFk ii N T hT hTK F p hcompact hRm oC s hs
              (Or.inr hil) y (fMv i him hy)
            have hp' : (F.connection s).aah i y ≤ A ii := by
              simpa only [ii, Nat.sub_eq_zero_of_le hil, Nat.cast_zero,
                zero_div, Real.rpow_zero, div_one] using hp
            have hAi : A ii ≤ H := by
              simpa only [ii, Nat.sub_eq_zero_of_le hil, pow_zero, one_mul] using hHi ii
            exact hp'.trans hAi
          have uVd : ∀ y ∈ C,
              (F.connection 0).aah (m + 1) y ≤ K := by
            intro y hy
            exact oC (m + 1) nW y (daO hy)
          have akj := aaH.uVe F hC m
            (Θ := Theta) hT hTK a8C.le hK.le hL hG eta
            jh aqQ a0o fq hsupport hbound uVd ht hxC (hcenter t ht)
          simpa only [U, Nat.sub_eq_zero_of_le nW, Nat.cast_zero,
            zero_div, Real.rpow_zero, div_one] using akj
        · have hlm : l ≤ m := by omega
          let U : ℝ := aaH.dQL (aaH.dBa H)
            (aaH.dBb n m (aaH.c0A l Theta) H)
            (Theta * L) (Theta * G) (1 / 2)
          refine ⟨1 + Real.sqrt (2 * U), by positivity, ?_⟩
          intro N _ _ _ _ _ T hT hTK F p hcompact hRm oC theta ht ajQ x hx
          have lX : 0 < theta := ajQ.resolve_right nW
          obtain ⟨C, hC, fMv, hxC, eta, jh, aqQ, a0o,
              fq, hcenter, hsupport⟩ :=
            apj m N T hT hTK F p hcompact hRm x hx
          have hbound : ∀ i ≤ m, ∀ s ∈ Icc (theta / 2) theta, ∀ y ∈ C,
              (Real.sqrt theta) ^ (i - l) *
                (F.connection s).aah i y ≤ H := by
            intro i him s hs y hy
            let ii : Fin (m + 1) := ⟨i, Nat.lt_succ_of_le him⟩
            have agR : 0 < s := (half_pos lX).trans_le hs.1
            have hsT : s ∈ Icc 0 T := ⟨agR.le, hs.2.trans ht.2⟩
            have hp := bFk ii N T hT hTK F p hcompact hRm oC s hsT
              (Or.inl agR) y (fMv i him hy)
            have hN : 0 ≤ (F.connection s).aah i y := Real.sqrt_nonneg _
            exact (uU8 lX hs.1 hN hp).trans (hHi ii)
          have akj := aaH.uVf F hC hlm
            (Θ := Theta) lX ht.2 (ht.2.trans hTK) a8C.le hL hG eta
            jh aqQ a0o fq hsupport hbound hxC (hcenter theta ht)
          simpa only [U] using akj
  simpa only [P, uU9] using hInd k le_rfl
theorem jyD (n k : ℕ) (K α r : ℝ)
    (hK : 0 < K) (hα : 0 < α) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : Type u) [Qb N]
        [Qd (Qa ℝ (Fin n)) N] [Qe (𝓡 n) ∞ N]
        [T2Space N] [SecondCountableTopology N],
      ∀ (T : ℝ), 0 < T → T ≤ α / K →
      ∀ (F : bY n N (Set.Icc 0 T)) (p : N),
        Qh (closure ((F.metric 0).ball p r)) →
        (∀ t ∈ Set.Icc 0 T, ∀ x ∈ (F.metric 0).ball p r,
          (F.connection t).iQ x ≤ K) →
        ∀ t ∈ Set.Ioc 0 T, ∀ x ∈ (F.metric 0).ball p (r / 2),
          (F.connection t).aah k x ≤ C / t ^ ((k : ℝ) / 2) := by
  by_cases hn : n = 0
  · subst n
    refine ⟨1, by norm_num, ?_⟩
    intro N _ _ _ _ _ T hT hTK F p hcompact hRm t ht x hx
    rw [oKq (F.metric t) (F.connection t) k x]
    exact (div_nonneg (by norm_num)
      (Real.rpow_nonneg ht.1.le ((k : ℝ) / 2)))
  by_cases hk : k = 0
  · subst k
    simpa using uU6 n K α r hK hα hr
  obtain ⟨A, hA, lP⟩ := oKr n k 0 K α r hK hα hr hk
  refine ⟨A, hA, ?_⟩
  intro N _ _ _ _ _ T hT hTK F p hcompact hRm t ht x hx
  have oC : ∀ j ≤ (0 : ℕ), ∀ y ∈ (F.metric 0).ball p r,
      (F.connection 0).aah j y ≤ K := by
    intro j hj y hy
    have hj0 : j = 0 := by omega
    subst j
    rw [aO.aXU]
    exact hRm 0 ⟨le_rfl, hT.le⟩ y hy
  simpa only [Nat.sub_zero] using
    lP N T hT hTK F p hcompact hRm oC t ⟨ht.1.le, ht.2⟩ (Or.inl ht.1) x hx
theorem uRo (n k l : ℕ) (K α r : ℝ)
    (hK : 0 < K) (hα : 0 < α) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : Type u) [Qb N]
        [Qd (Qa ℝ (Fin n)) N] [Qe (𝓡 n) ∞ N]
        [T2Space N] [SecondCountableTopology N],
      ∀ (T : ℝ), 0 < T → T ≤ α / K →
      ∀ (F : bY n N (Set.Icc 0 T)) (p : N),
        Qh (closure ((F.metric 0).ball p r)) →
        (∀ t ∈ Set.Icc 0 T, ∀ x : N, (F.connection t).iQ x ≤ K) →
        (∀ j ≤ l, ∀ x : N, (F.connection 0).aah j x ≤ K) →
        ∀ t ∈ Set.Icc 0 T, (0 < t ∨ k ≤ l) →
        ∀ x ∈ (F.metric 0).ball p (r / 2),
          (F.connection t).aah k x ≤ C / t ^ (((k - l : ℕ) : ℝ) / 2) := by
  by_cases hn : n = 0
  · subst n
    refine ⟨1, by norm_num, ?_⟩
    intro N _ _ _ _ _ T hT hTK F p hcompact hRm oC t ht ajQ x hx
    rw [oKq (F.metric t) (F.connection t) k x]
    exact (div_nonneg (by norm_num)
      (Real.rpow_nonneg ht.1 (((k - l : ℕ) : ℝ) / 2)))
  by_cases hk : k = 0
  · subst k
    exact uU7 n l K α r hK hα hr
  obtain ⟨A, hA, lP⟩ := oKr n k l K α r hK hα hr hk
  refine ⟨A, hA, ?_⟩
  intro N _ _ _ _ _ T hT hTK F p hcompact hRm oC t ht ajQ x hx
  exact lP N T hT hTK F p hcompact
    (fun s hs y _ => hRm s hs y) (fun j hj y _ => oC j hj y) t ht ajQ x hx
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle Topology unitInterval
universe u
namespace PoincareMT
structure a5A (S : aPQ.{u})
    {A : l5.{u}} (C : aAY A) where
  aRI : Subsingleton (HomotopyGroup.Pi 2 C.carrier.carrier C.basepoint)
  alpha : HomotopyGroup.Pi 2 (yW (M := C.carrier.carrier))
    (aky C.basepoint)
  nonzero : (S.core C.compact C.connected C.basepoint aRI).boE
    alpha ≠ 1
@[ext] theorem a5A.ext
    {S : aPQ.{u}}
    {A : l5.{u}} {C : aAY A}
    {a b : a5A S C} (h : a.alpha = b.alpha) : a = b := by
  cases a
  cases b
  cases h
  rfl
def bWU.toClassDatum
    {S : aPQ.{u}} {A : l5.{u}}
    {C : aAY A} {g : RiemannianMetric 3 A.carrier}
    (initial : bWU S C g) : a5A S C :=
  ⟨initial.aRI, initial.alpha, initial.nonzero⟩
theorem oNm
    {g₀ : k5} {D : ayb.{u} g₀}
    {W : aFb D.flow} {T : ℝ}
    {P : aMw D.flow T W}
    {K : aO9 D} {C : aRf D K}
    (H : aUv D W P K C)
    (S : aPQ.{u}) (B : aGH.{u})
    (a b : Set.Icc (0 : ℝ) T) (hab : a.1 < b.1)
    (hJ : Disjoint D.flow.lG (Set.Ioc a.1 b.1))
    (x : a5A S (P.component a)) :
    ∃ y : a5A S (P.component b),
      bIH B (P.component a).basepoint (P.component b).basepoint
        (bAt (P.bhi a b hab hJ))
        x.alpha y.alpha := by
  obtain ⟨p⟩ := H.oNn a b hab hJ
  obtain ⟨hpi, alpha, hnonzero, aeF⟩ := u2A
    S B (P.component a).compact (P.component a).connected
    (P.component b).compact (P.component b).connected
    (P.component a).basepoint (P.component b).basepoint
    (P.bhi a b hab hJ) p (gw7 p)
    x.aRI x.alpha x.nonzero
  exact ⟨⟨hpi, alpha, hnonzero⟩, aeF⟩
noncomputable def eOG
    {g₀ : k5} {D : ayb.{u} g₀}
    {W : aFb D.flow} {T : ℝ}
    {P : aMw D.flow T W}
    {K : aO9 D} {C : aRf D K}
    (H : aUv D W P K C)
    (S : aPQ.{u}) (B : aGH.{u})
    (a b : Set.Icc (0 : ℝ) T) (hab : a.1 < b.1)
    (hJ : Disjoint D.flow.lG (Set.Ioc a.1 b.1))
    (x : a5A S (P.component a)) : a5A S (P.component b) :=
  (oNm H S B a b hab hJ x).choose
theorem jAp
    {g₀ : k5} {D : ayb.{u} g₀}
    {W : aFb D.flow} {T : ℝ}
    {P : aMw D.flow T W}
    {K : aO9 D} {C : aRf D K}
    (H : aUv D W P K C)
    (S : aPQ.{u}) (B : aGH.{u})
    (a b : Set.Icc (0 : ℝ) T) (hab : a.1 < b.1)
    (hJ : Disjoint D.flow.lG (Set.Ioc a.1 b.1))
    (x : a5A S (P.component a)) :
    bIH B (P.component a).basepoint (P.component b).basepoint
      (bAt (P.bhi a b hab hJ))
      x.alpha (eOG H S B a b hab hJ x).alpha :=
  (oNm H S B a b hab hJ x).choose_spec
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
theorem u2y
    {F : kW.{u}} {a b : ℝ}
    (slab : az4 F.slice F.metric a b)
    (x : (F.slice a).carrier) (v w : Qc (𝓡 3) x) :
    (slab.flow.metric a).inner x v w = (F.metric a).inner x v w := by
  have hid : slab.identify ⟨a, le_rfl, slab.ordered.le⟩ =
      Diffeomorph.refl (𝓡 3) (F.slice a).carrier ∞ := by
    ext z
    exact slab.bqI z
  have h := slab.amg ⟨a, le_rfl, slab.ordered.le⟩ x v w
  rw [hid] at h
  simpa only [Diffeomorph.coe_refl, id_eq, mfderiv_id,
    ContinuousLinearMap.id_apply] using h.symm
theorem u2x
    {g₀ : k5} (D : ayb.{u} g₀)
    {W : aFb D.flow} {T : ℝ}
    (P : aMw D.flow T W)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hJ : Disjoint D.flow.lG (Set.Ioc a b))
    (g : RiemannianMetric 3 (P.component ⟨a, ha, hab.le.trans hb⟩).carrier.carrier)
    (d7 : ∀ x v w, (D.flow.metric a).inner
      ((P.component ⟨a, ha, hab.le.trans hb⟩).inclusion x)
      (mfderiv (𝓡 3) (𝓡 3) (P.component ⟨a, ha, hab.le.trans hb⟩).inclusion x v)
      (mfderiv (𝓡 3) (𝓡 3) (P.component ⟨a, ha, hab.le.trans hb⟩).inclusion x w) =
        g.inner x v w)
    (x : (P.component ⟨a, ha, hab.le.trans hb⟩).carrier.carrier)
    (v w : Qc (𝓡 3) x) :
    ((fgb D P ha hab hb hJ).metric a).inner x v w = g.inner x v w := by
  rw [oMT D P ha hab hb hJ ⟨a, le_rfl, hab.le⟩]
  rw [u2y]
  exact d7 x v w
theorem u2w
    {g₀ : k5} (D : ayb.{u} g₀)
    {W : aFb D.flow} {T : ℝ}
    (P : aMw D.flow T W)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hJ : Disjoint D.flow.lG (Set.Ioc a b))
    (s : Set.Icc a b) (has : a < s.1)
    (hJs : Disjoint D.flow.lG (Set.Ioc a s.1))
    (g : RiemannianMetric 3
      (P.component ⟨s.1, ha.trans s.2.1, s.2.2.trans hb⟩).carrier.carrier)
    (d7 : ∀ y v w, (D.flow.metric s.1).inner
      ((P.component ⟨s.1, ha.trans s.2.1, s.2.2.trans hb⟩).inclusion y)
      (mfderiv (𝓡 3) (𝓡 3)
        (P.component ⟨s.1, ha.trans s.2.1, s.2.2.trans hb⟩).inclusion y v)
      (mfderiv (𝓡 3) (𝓡 3)
        (P.component ⟨s.1, ha.trans s.2.1, s.2.2.trans hb⟩).inclusion y w) =
          g.inner y v w)
    (x : (P.component ⟨a, ha, hab.le.trans hb⟩).carrier.carrier)
    (v w : TangentSpace (𝓡 3) x) :
    let e := P.bhi ⟨a, ha, hab.le.trans hb⟩
      ⟨s.1, ha.trans s.2.1, s.2.2.trans hb⟩ has hJs
    ((fgb D P ha hab hb hJ).metric s.1).inner x v w =
      g.inner (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w) := by
  let aI : Set.Icc (0 : ℝ) T := ⟨a, ha, hab.le.trans hb⟩
  let bI : Set.Icc (0 : ℝ) T := ⟨b, ha.trans hab.le, hb⟩
  let sI : Set.Icc (0 : ℝ) T := ⟨s.1, ha.trans s.2.1, s.2.2.trans hb⟩
  let C₀ := P.component aI
  let Cs := P.component sI
  let slab := D.flow.am3 a b hab
    (fun _u hu => P.afN ⟨ha.trans hu.1, hu.2.trans hb⟩) hJ
  let e := P.bhi aI sI has hJs
  have hid : (slab.identify ⟨a, le_rfl, hab.le⟩ :
      (D.flow.slice a).carrier → (D.flow.slice a).carrier) = id :=
    funext slab.bqI
  have hsymm (z : (D.flow.slice a).carrier) :
      (slab.identify ⟨a, le_rfl, hab.le⟩).symm z = z := by
    have h := (slab.identify ⟨a, le_rfl, hab.le⟩).apply_symm_apply z
    rwa [hid, id_eq] at h
  have hmap : Cs.inclusion ∘ e = (slab.identify s) ∘ C₀.inclusion := by
    funext z
    have h := lkd P aI bI hab hJ aI sI has hJs
      ⟨le_rfl, hab.le⟩ s.2 z
    change Cs.inclusion (e z) = slab.identify s
      ((slab.identify ⟨a, le_rfl, hab.le⟩).symm (C₀.inclusion z)) at h
    rw [hsymm] at h
    exact h
  have hderiv := congrArg (fun f : C₀.carrier.carrier → (D.flow.slice s.1).carrier =>
      (D.flow.metric s.1).inner (f x)
        (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w)) hmap
  rw [mfderiv_comp x (Cs.aBh.mdifferentiable (by simp) (e x))
      (e.contMDiff.mdifferentiable (by simp) x),
    mfderiv_comp x ((slab.identify s).contMDiff.mdifferentiable (by simp) (C₀.inclusion x))
      (C₀.aBh.mdifferentiable (by simp) x)] at hderiv
  change (D.flow.metric s.1).inner (Cs.inclusion (e x))
      (mfderiv (𝓡 3) (𝓡 3) Cs.inclusion (e x) (mfderiv (𝓡 3) (𝓡 3) e x v))
      (mfderiv (𝓡 3) (𝓡 3) Cs.inclusion (e x) (mfderiv (𝓡 3) (𝓡 3) e x w)) =
    (D.flow.metric s.1).inner (slab.identify s (C₀.inclusion x))
      (mfderiv (𝓡 3) (𝓡 3) (slab.identify s) (C₀.inclusion x)
        (mfderiv (𝓡 3) (𝓡 3) C₀.inclusion x v))
      (mfderiv (𝓡 3) (𝓡 3) (slab.identify s) (C₀.inclusion x)
        (mfderiv (𝓡 3) (𝓡 3) C₀.inclusion x w)) at hderiv
  rw [d7, slab.amg] at hderiv
  exact hderiv.symm
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M N : Type u}
  [Qb M] [Qd lQ M] [Qe (𝓡 3) ∞ M]
  [T2Space M] [SecondCountableTopology M]
  [Qb N] [Qd lQ N] [Qe (𝓡 3) ∞ N]
  [T2Space N] [SecondCountableTopology N]
theorem oM1
    (S : aPQ.{u}) (B : aGH.{u})
    (W : b5R.{u} S.quotient)
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (hM : Qh (Set.univ : Set M)) (hN : Qh (Set.univ : Set N))
    (hcM : IsConnected (Set.univ : Set M)) (hcN : IsConnected (Set.univ : Set N))
    (x : M) (y : N)
    (hpM : Subsingleton (HomotopyGroup.Pi 2 M x))
    (hpN : Subsingleton (HomotopyGroup.Pi 2 N y))
    (f : C(M, N)) (hf : Qk (𝓡 3) (𝓡 3) ∞ f)
    (hbound : ∀ a b, h.edist (f a) (f b) ≤ g.edist a b)
    (alpha : HomotopyGroup.Pi 2 (yW (M := M)) (aky x))
    (beta : HomotopyGroup.Pi 2 (yW (M := N)) (aky y))
    (alR : bIH B x y f alpha beta) :
    bdN S.quotient h y beta ≤ bdN S.quotient g x alpha := by
  obtain ⟨L, p, lp, heq⟩ := alR
  have hpre := W.esq g hM hcM x hpM alpha
  have hpost := W.esq h hN hcN y hpN beta
  have aag : ∀ F : C(abk, yW (M := M)),
      a0w F → a0w (L.map.comp F) := by
    intro F hF c
    exact oM2 f L (F c) (hF c)
  apply u1F hpre.nonnegative
  intro eta jh
  refine oMS S.quotient g h x y alpha beta f L
    hpre hpost (W.family g hM)
    (fun F hF => W.ff5 h hN _ (aag F hF)) aag
    (fun F hF hrep => ?_) eta jh ?_
  · refine ⟨L.map.comp F, aag F hF, ?_, ContinuousMap.Homotopic.refl _⟩
    rw [← heq]
    exact jAb S B f hf L x y
      (S.core hN hcN y hpN) alpha lp.loop F hrep
  · intro F hF gamma D
    obtain ⟨E, hE⟩ := u2u g h f hf L
      (L := 1) zero_le_one (fun a b => by simpa using hbound a b) gamma D
    refine ⟨E, hE.trans ?_⟩
    have hfac : (1 : ℝ) ≤ (1 + eta) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right (by simpa using hfac) D.bKV
theorem oM3
    (S : aPQ.{u}) (B : aGH.{u})
    (W : b5R.{u} S.quotient)
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (hM : Qh (Set.univ : Set M)) (hN : Qh (Set.univ : Set N))
    (hcM : IsConnected (Set.univ : Set M)) (hcN : IsConnected (Set.univ : Set N))
    (x : M) (y : N)
    (hpM : Subsingleton (HomotopyGroup.Pi 2 M x))
    (hpN : Subsingleton (HomotopyGroup.Pi 2 N y))
    (e : Qf (𝓡 3) (𝓡 3) M N ∞)
    (hinner : ∀ (z : M) (v w : Qc (𝓡 3) z),
      g.inner z v w = h.inner (e z)
        (mfderiv (𝓡 3) (𝓡 3) e z v) (mfderiv (𝓡 3) (𝓡 3) e z w))
    (alpha : HomotopyGroup.Pi 2 (yW (M := M)) (aky x))
    (beta : HomotopyGroup.Pi 2 (yW (M := N)) (aky y))
    (alR : bIH B x y (e.toHomeomorph : C(M, N)) alpha beta) :
    bdN S.quotient h y beta = bdN S.quotient g x alpha := by
  have hd := g.cN0 h e hinner
  apply le_antisymm
  · exact oM1 S B W g h hM hN hcM hcN x y hpM hpN
      (e.toHomeomorph : C(M, N)) e.contMDiff (fun a b => (hd a b).ge) alpha beta alR
  · apply oM1 S B W h g hN hM hcN hcM y x hpN hpM
      (e.symm.toHomeomorph : C(N, M)) e.symm.contMDiff
      (fun a b => ?_) beta alpha
      (oM4 S B e (S.core hM hcM x hpM) alR)
    simpa using (hd (e.symm a) (e.symm b)).le
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.Generalized.asS
theorem u5h
    (jo : kD.{u}) (n : ℕ)
    (j5 : aaM.{u} n)
    (acC : avd.{u} n) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 2 ∧
      ∀ (X : Type u) [Qb X] (time : X → ℝ)
        (I : mO) (G : wN n X time I)
        (T : ℝ) (x : (G.slices T).Point) (r : ℝ) (K : mO)
        (C : Type u) [Qb C]
        [Qd (Qa ℝ (Fin n)) C] [Qe (𝓡 n) ∞ C]
        [T2Space C] [SecondCountableTopology C]
        (_B : byh G T x r K C),
        Qh (closure ((G.slices T).abN.ball x r)) →
        ∀ (E : acB G T x.val) (epsilon : ℝ),
          0 < epsilon → epsilon ≤ oB →
          ∀ (H : alT G T (epsilon * r ^ 2) x.val E)
            (_S : esO G)
            (A : bFL G T (epsilon * r ^ 2) x.val E H)
            (W : Set (G.Horizontal x.val)),
            Qv W → W ⊆ H.carrier →
            m7 (G.slices T).abN
              ((G.slices T).abN.ball x r) ≤
              ENNReal.ofReal (epsilon ^ n * r ^ n) →
            bvK A W ≤
              3 * Real.rpow epsilon ((n : ℝ) / 2) := by
  obtain ⟨es, hes, u5i, cQ⟩ :=
    u5j jo n j5 acC
  obtain ⟨el, hel, abo⟩ := u5k.{u} n
  refine ⟨min es el, lt_min hes hel, (min_le_left _ _).trans u5i, ?_⟩
  intro X _ time I G T x r K C _ _ _ _ _ B hcompact E epsilon hepsilon bIr
    H S A W hW hWH hball
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  have zQ : Measurable (fun Z => G.e9.q8.inner x.val Z Z) := by
    have hcont : Qu (fun Z => G.e9.q8.inner x.val Z Z) := by
      fun_prop
    exact hcont.measurable
  let W1 := W ∩ {Z | G.e9.q8.inner x.val Z Z ≤ 1 / (64 * epsilon)}
  let W2 := W \ W1
  have hW1 : Qv W1 := hW.inter (measurableSet_le zQ measurable_const)
  have hW2 : Qv W2 := hW.diff hW1
  have oOf : W1 ⊆ H.carrier := fun _ hZ => hWH hZ.1
  have oOg : W2 ⊆ H.carrier := fun _ hZ => hWH hZ.1
  have j8 : (1 / (8 * Real.sqrt epsilon)) ^ 2 = 1 / (64 * epsilon) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hepsilon.le]
    norm_num
  have aEn := cQ X time I G T x r K C B hcompact E epsilon hepsilon
    (bIr.trans (min_le_left _ _)) H S A W1 hW1 oOf
    (fun Z hZ => Real.sqrt_le_iff.mpr ⟨by positivity, by rw [j8]; exact hZ.2⟩) hball
  have e8M := abo epsilon hepsilon (bIr.trans (min_le_right _ _))
    S A hW2 oOg (fun Z hZ => by
      have hnot : ¬ G.e9.q8.inner x.val Z Z ≤ 1 / (64 * epsilon) :=
        fun h => hZ.2 ⟨hZ.1, h⟩
      exact (lt_of_not_ge hnot).le)
  have hdisjoint : Disjoint W1 W2 := disjoint_left.mpr fun _ hZ1 hZ2 => hZ2.2 hZ1
  have aqU : W1 ∪ W2 = W := by
    ext Z
    simp only [W1, W2, mem_union, mem_inter_iff, mem_ofPred_eq, mem_sdiff]
    tauto
  have hadd := ((S.jAJ T (epsilon * r ^ 2) x.val E H A).2
    W1 W2 oOf oOg hW1 hW2 hdisjoint).2.2.2.2
  rw [aqU] at hadd
  rw [hadd]
  linarith
end PoincareMT.Generalized.asS
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace Poincare.air
private theorem wx3
    {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : Qn f (Icc a b))
    (hsupport : ∀ t ∈ Ico a b, ∃ u : ℝ → ℝ,
      u t = f t ∧ (∀ s, f s ≤ u s) ∧ Qr ℝ u t ∧ deriv u t ≤ C) :
    f b ≤ f a + C * (b - a) := by
  have hbar (t : ℝ) : Qy (fun s => f a + C * (s - a)) C t := by
    convert! (((hasDerivAt_id t).sub_const a).const_mul C).const_add (f a) using 1
    simp
  apply image_le_of_liminf_slope_right_le_deriv_boundary hf
    (by simp : f a ≤ f a + C * (a - a))
    (fun t _ => (hbar t).continuousAt.continuousWithinAt)
    (fun t _ => (hbar t).hasDerivWithinAt) ?_ ⟨hab, le_rfl⟩
  intro t ht r hr
  obtain ⟨u, heq, j4, hu, hder⟩ := hsupport t ht
  have hu' : HasDerivWithinAt u (deriv u t) (Ici t) t := hu.hasDerivAt.hasDerivWithinAt
  have hfreq := hu'.liminf_right_slope_le (hder.trans_lt hr)
  apply (hfreq.and_eventually self_mem_nhdsWithin).mono
  intro s hs
  have hts : 0 < s - t := sub_pos.mpr hs.2
  have hsl : slope f t s ≤ slope u t s := by
    rw [slope_def_field, slope_def_field, heq]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (j4 s) _) hts.le
  exact hsl.trans_lt hs.1
theorem plE
    {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : Qn f (Icc a b))
    (hsupport : ∀ t ∈ Ioc a b, ∃ u : ℝ → ℝ,
      u t = f t ∧ (∀ s, f s ≤ u s) ∧ Qr ℝ u t ∧ -C ≤ deriv u t) :
    f a ≤ f b + C * (b - a) := by
  have hrev : Qn (fun t => f (-t)) (Icc (-b) (-a)) :=
    hf.comp continuous_neg.continuousOn (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have h := wx3 (neg_le_neg hab) hrev (C := C) (by
    intro t ht
    obtain ⟨u, heq, j4, hu, hder⟩ := hsupport (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hd : Qy (fun s => u (-s)) (-deriv u (-t)) t := by
      convert! hu.hasDerivAt.comp t (hasDerivAt_neg t) using 1
      simp
    exact ⟨fun s => u (-s), heq, fun s => j4 (-s), hd.differentiableAt,
      by rw [hd.deriv]; linarith⟩)
  simpa only [neg_neg, neg_sub_neg] using h
end Poincare.air
universe u
namespace PoincareMT.bY
variable {m : ℕ} {M : Type u} [Qb M] [T3Space M] [Qi M]
  [Qd (Qa ℝ (Fin (m + 1))) M] [Qe (𝓡 (m + 1)) ∞ M]
  {J : Set ℝ}
theorem toReal_edist_le_add_of_ricci_upper_on_balls_intrinsic
    (F : bY (m + 1) M J) (hm : 0 < m)
    {a b Λ scale : ℝ} (hab : a ≤ b) (hJ : Icc a b ⊆ interior J)
    (hcomplete : ∀ t ∈ Icc a b, mC (F.metric t))
    (m5 : ∀ t ∈ Icc a b, ∀ x : M, ∀ v : Qc (𝓡 (m + 1)) x,
      0 ≤ (F.connection t).e4 x v v)
    (hΛ : 0 ≤ Λ) (jg : 0 < scale) (p x : M)
    (hlocal : ∀ t ∈ Icc a b, ∃ r : ℝ, x ∈ (F.metric t).ball p r ∧
      ∀ y ∈ (F.metric t).ball p r, ∀ v : Qc (𝓡 (m + 1)) y,
        (F.connection t).e4 y v v ≤ Λ * (F.metric t).inner y v v) :
    ((F.metric a).edist p x).toReal ≤ ((F.metric b).edist p x).toReal +
      (4 * (((m + 1 : ℕ) : ℝ)) * scale + 8 * Λ / scale) * (b - a) := by
  by_cases hpx : p = x
  · subst x
    simp only [RiemannianMetric.edist, Manifold.riemannianEDist_self, ENNReal.toReal_zero, zero_add]
    positivity
  have aox := F.pic hJ
    (hcomplete b ⟨hab, le_rfl⟩) m5 p
  have hcont : Qn (fun t => ((F.metric t).edist p x).toReal) (Icc a b) :=
    aox.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht, mem_univ x⟩)
  apply Poincare.air.plE hab hcont
  intro t ht
  obtain ⟨r, hx, j4⟩ := hlocal t (Ioc_subset_Icc_self ht)
  obtain ⟨U, rho, _hU, hxU, _hsmooth, heq, habove, _hgrad, _hlap, hd, hder⟩ :=
    F.pip (hJ (Ioc_subset_Icc_self ht)) hm
      (hcomplete t (Ioc_subset_Icc_self ht)) (m5 t (Ioc_subset_Icc_self ht))
      hΛ jg p x hx hpx j4
  exact ⟨fun s => rho s x, heq, fun s => habove s x hxU, hd, hder⟩
theorem toReal_edist_le_add_of_ricci_upper_on_balls
    (hC : ai0.{u}) (F : bY (m + 1) M J) (hm : 0 < m)
    {a b Λ scale : ℝ} (hab : a ≤ b) (hJ : Icc a b ⊆ interior J)
    (hcomplete : ∀ t ∈ Icc a b, mC (F.metric t))
    (m5 : ∀ t ∈ Icc a b, ∀ x : M, ∀ v : Qc (𝓡 (m + 1)) x,
      0 ≤ (F.connection t).e4 x v v)
    (hΛ : 0 ≤ Λ) (jg : 0 < scale) (p x : M)
    (hlocal : ∀ t ∈ Icc a b, ∃ r : ℝ, x ∈ (F.metric t).ball p r ∧
      ∀ y ∈ (F.metric t).ball p r, ∀ v : Qc (𝓡 (m + 1)) y,
        (F.connection t).e4 y v v ≤ Λ * (F.metric t).inner y v v) :
    ((F.metric a).edist p x).toReal ≤ ((F.metric b).edist p x).toReal +
      (4 * (((m + 1 : ℕ) : ℝ)) * scale + 8 * Λ / scale) * (b - a) := by
  exact F.toReal_edist_le_add_of_ricci_upper_on_balls_intrinsic hm hab hJ
    hcomplete m5 hΛ jg p x hlocal
theorem toReal_edist_le_add_of_ricci_upper_on_terminal_ball_intrinsic
    (F : bY (m + 1) M J) (hm : 0 < m)
    {a b Λ scale r R : ℝ} (hab : a ≤ b) (hJ : Icc a b ⊆ interior J)
    (hcomplete : ∀ t ∈ Icc a b, mC (F.metric t))
    (m5 : ∀ t ∈ Icc a b, ∀ x : M, ∀ v : Qc (𝓡 (m + 1)) x,
      0 ≤ (F.connection t).e4 x v v)
    (hΛ : 0 ≤ Λ) (jg : 0 < scale) (hr : 0 < r)
    (aby : 4 * Real.exp (Λ * (b - a)) * r ≤ R) (O : M)
    (j4 : ∀ t ∈ Icc a b, ∀ z ∈ (F.metric b).ball O R,
      ∀ v : Qc (𝓡 (m + 1)) z,
        (F.connection t).e4 z v v ≤ Λ * (F.metric t).inner z v v)
    (x y : M) (hx : x ∈ (F.metric b).ball O r) (hy : y ∈ (F.metric b).ball O r) :
    ((F.metric a).edist x y).toReal ≤ ((F.metric b).edist x y).toReal +
      (4 * (((m + 1 : ℕ) : ℝ)) * scale + 8 * Λ / scale) * (b - a) := by
  let E := Real.exp (Λ * (b - a))
  have hE : 0 < E := Real.exp_pos _
  have fTX : 1 ≤ E := Real.one_le_exp_iff.mpr (mul_nonneg hΛ (sub_nonneg.mpr hab))
  have aGy : 3 * r ≤ R := by nlinarith [mul_le_mul_of_nonneg_right fTX hr.le]
  have hxy : ((F.metric b).edist x y).toReal < 2 * r := by
    let := (F.metric b).toMetricSpace
    have hx' : dist x O < r := by
      simpa only [← (F.metric b).toMetricSpace_ball, Metric.mem_ball] using hx
    have hy' : dist O y < r := by
      simpa only [← (F.metric b).toMetricSpace_ball, Metric.mem_ball, dist_comm] using hy
    change dist x y < 2 * r
    linarith [dist_triangle x O y]
  apply F.toReal_edist_le_add_of_ricci_upper_on_balls_intrinsic hm hab hJ hcomplete m5 hΛ jg x y
  intro t ht
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have acM := F.er3 (convex_Icc a b)
    (hJ.trans interior_subset) O r Λ hr hb ht (fun s hs z hz v => by
      rw [abs_of_nonneg (m5 s hs z v)]
      exact j4 s hs z (lt_of_lt_of_le hz (ENNReal.ofReal_le_ofReal aGy)) v) hx hy
  have hfinite : ENNReal.ofReal (Real.exp (Λ * |t - b|)) * (F.metric b).edist x y ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((F.metric b).edist_ne_top x y)
  have hdist : ((F.metric t).edist x y).toReal ≤
      Real.exp (Λ * |t - b|) * ((F.metric b).edist x y).toReal := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
      ENNReal.toReal_mono hfinite acM
  have hexp : Real.exp (Λ * |t - b|) ≤ E := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hΛ
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
    linarith [ht.1]
  have be0 : ((F.metric t).edist x y).toReal < 3 * E * r := by
    have hle := hdist.trans (mul_le_mul_of_nonneg_right hexp ENNReal.toReal_nonneg)
    have hlt := mul_lt_mul_of_pos_left hxy hE
    nlinarith
  have hrad : 0 < 3 * E * r := by positivity
  refine ⟨3 * E * r, ?_, ?_⟩
  · change (F.metric t).edist x y < ENNReal.ofReal (3 * E * r)
    rw [← ENNReal.ofReal_toReal ((F.metric t).edist_ne_top x y)]
    exact (ENNReal.ofReal_lt_ofReal_iff hrad).mpr be0
  · intro z hz v
    have lJf : z ∈ (F.metric b).ball x (3 * E * r) :=
      F.c2c hJ x (3 * E * r) ht hb ht.2
        (fun s hs w _ wv => m5 s hs w wv) hz
    have lJg : z ∈ (F.metric b).ball O R := by
      let := (F.metric b).toMetricSpace
      have hx' : dist x O < r := by
        simpa only [← (F.metric b).toMetricSpace_ball, Metric.mem_ball] using hx
      have hz' : dist z x < 3 * E * r := by
        simpa only [← (F.metric b).toMetricSpace_ball, Metric.mem_ball] using lJf
      rw [← (F.metric b).toMetricSpace_ball, Metric.mem_ball]
      have cQ : r + 3 * E * r ≤ R := by
        change 4 * E * r ≤ R at aby
        nlinarith [mul_le_mul_of_nonneg_right fTX hr.le]
      linarith [dist_triangle z x O]
    exact j4 t ht z lJg v
end PoincareMT.bY
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qg M] [Ql M] [T3Space M] [SecondCountableTopology M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem piu
    (g : RiemannianMetric n M) (D : aO g) (hn : 1 ≤ n)
    (hcomplete : mC g)
    (m5 : ∀ x : M, ∀ v : Qc (𝓡 n) x, 0 ≤ D.e4 x v v)
    (p y : M) {r ρ w : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hρr : ρ ≤ r)
    (_hw : 0 ≤ w) (hy : y ∈ g.ball p (r / 2))
    (hvol : ENNReal.ofReal (w * r ^ n) ≤ g.e6 (g.ball p r)) :
    ENNReal.ofReal ((w / 2 ^ n) * ρ ^ n) ≤ g.e6 (g.ball y ρ) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qq (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hcompact : Qh (closure (g.ball y (3 * r))) := by
    apply (g.aEl hcomplete y (3 * r)).of_isClosed_subset
      isClosed_closure
    apply closure_minimal
    · exact fun x hx => (show g.edist y x < ENNReal.ofReal (3 * r) from hx).le
    · exact isClosed_le (continuous_const.edist continuous_id) continuous_const
  have hbase : g.ball p r ⊆ g.ball y (2 * r) := by
    intro x hx
    have hyp : g.edist y p < ENNReal.ofReal (r / 2) := by
      change g.edist p y < ENNReal.ofReal (r / 2) at hy
      simpa only [edist, Manifold.riemannianEDist_comm] using hy
    have hsum := ENNReal.add_lt_add hyp hx
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ r / 2) hr.le] at hsum
    exact (Manifold.riemannianEDist_triangle.trans_lt hsum).trans_le
      (ENNReal.ofReal_le_ofReal (by linarith))
  have lHj : ENNReal.ofReal (w * r ^ n) ≤ g.e6 (g.ball y (2 * r)) :=
    hvol.trans (measure_mono hbase)
  have cQ := g.gqh y hn
    (by positivity : 0 < 3 * r) (le_refl (0 : ℝ)) hcompact D
    (by intro x _ v; simpa only [mul_zero, neg_zero, zero_mul] using m5 x v)
    hρ (by linarith : ρ ≤ 2 * r) (by linarith : 2 * r < 3 * r)
  have hratio : ENNReal.ofReal (akE n 0 ρ) /
      ENNReal.ofReal (akE n 0 (2 * r)) = ENNReal.ofReal ((ρ / (2 * r)) ^ n) := by
    rw [← ENNReal.ofReal_div_of_pos (bl1 hn (le_refl _) (by positivity))]
    congr 1
    rw [c7h hn, c7h hn,
      mul_div_mul_left _ _ (bzK n).ne', div_pow]
  rw [hratio] at cQ
  have ad7 : ENNReal.ofReal ((ρ / (2 * r)) ^ n) * ENNReal.ofReal (w * r ^ n) =
      ENNReal.ofReal ((w / 2 ^ n) * ρ ^ n) := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (ρ / (2 * r)) ^ n)]
    congr 1
    rw [div_pow, mul_pow]
    field_simp
  rw [← ad7]
  exact (mul_le_mul' le_rfl lHj).trans cQ
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology Bundle
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private lemma pih (D : aO g)
    {ρ : M → ℝ} {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hρ : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ U)
    {χ : ℝ → ℝ} (hχ : Qm ℝ ∞ χ) (hanti : Antitone χ)
    {A B C L δ d₀ : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (hA : ∀ r, deriv χ r ^ 2 ≤ A * χ r)
    (hB : ∀ r, -B ≤ deriv (deriv χ) r) (hC : ∀ r, -C ≤ deriv χ r)
    (oR : g.inner x (D.gradient ρ x) (D.gradient ρ x) = 1)
    (ab7 : D.laplacian ρ x ≤ L) :
    g.inner x (D.gradient (fun y => χ ((ρ y - d₀) / δ)) x)
        (D.gradient (fun y => χ ((ρ y - d₀) / δ)) x) ≤
          A / δ ^ 2 * χ ((ρ x - d₀) / δ) ∧
      -(B / δ ^ 2 + C * L / δ) ≤ D.laplacian (fun y => χ ((ρ y - d₀) / δ)) x := by
  obtain ⟨f, hf, heq⟩ := Poincare.Manifold.cXY hU hρ hx
  let η : ℝ → ℝ := fun r => χ (r - d₀ / δ)
  have hη : Qm ℝ ∞ η := hχ.comp (contDiff_id.sub contDiff_const)
  have hd (r : ℝ) : deriv η r = deriv χ (r - d₀ / δ) := deriv_comp_sub_const χ _ r
  have hd₂ (r : ℝ) : deriv (deriv η) r = deriv (deriv χ) (r - d₀ / δ) := by
    rw [show deriv η = fun r => deriv χ (r - d₀ / δ) from funext hd]
    exact deriv_comp_sub_const (deriv χ) _ r
  have hgf : D.gradient f x = D.gradient ρ x := by
    unfold gradient
    rw [Poincare.aMc heq]
  have hb := D.n8m (x := x) hf hη
    (fun r s hrs => hanti (sub_le_sub_right hrs _)) hδ hL
    (fun r => by simpa only [hd, η] using hA (r - d₀ / δ))
    (fun r => by simpa only [hd₂] using hB (r - d₀ / δ))
    (fun r => by simpa only [hd] using hC (r - d₀ / δ))
    (by simpa only [hgf] using oR)
    (by simpa only [D.aUf heq] using ab7)
  have hcomp : (fun y => η (f y / δ)) =ᶠ[𝓝 x]
      (fun y => χ ((ρ y - d₀) / δ)) := by
    filter_upwards [heq] with y hy
    simp only [η, hy, sub_div]
  have hgc : D.gradient (fun y => η (f y / δ)) x =
      D.gradient (fun y => χ ((ρ y - d₀) / δ)) x := by
    unfold gradient
    rw [Poincare.aMc hcomp]
  simpa only [hgc, D.aUf hcomp, η, heq.self_of_nhds,
    sub_div] using hb
private lemma lHd {χ : ℝ → ℝ} (hχ : Qm ℝ ∞ χ)
    (d₀ δ r : ℝ) :
    deriv (fun z => χ ((z - d₀) / δ)) r = deriv χ ((r - d₀) / δ) / δ := by
  have h := ((hχ.differentiable (by simp) _).hasDerivAt).comp r
    (((hasDerivAt_id r).sub_const d₀).div_const δ)
  simpa only [Function.comp_def, id_eq, div_eq_mul_inv, one_mul] using h.deriv
private lemma wou (D : aO g)
    {ρ : M → ℝ} {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hρ : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ U)
    {χ : ℝ → ℝ} (hχ : Qm ℝ ∞ χ) (d₀ δ : ℝ)
    (oR : g.inner x (D.gradient ρ x) (D.gradient ρ x) = 1) :
    D.laplacian (fun y => χ ((ρ y - d₀) / δ)) x =
      deriv χ ((ρ x - d₀) / δ) / δ * D.laplacian ρ x +
        deriv (deriv χ) ((ρ x - d₀) / δ) / δ ^ 2 := by
  obtain ⟨f, hf, heq⟩ := Poincare.Manifold.cXY hU hρ hx
  let η : ℝ → ℝ := fun r => χ ((r - d₀) / δ)
  have hη : Qm ℝ ∞ η :=
    hχ.comp ((contDiff_id.sub contDiff_const).div_const δ)
  have hd (r : ℝ) : deriv η r = deriv χ ((r - d₀) / δ) / δ :=
    lHd hχ d₀ δ r
  have hd₂ (r : ℝ) : deriv (deriv η) r =
      deriv (deriv χ) ((r - d₀) / δ) / δ ^ 2 := by
    rw [show deriv η = fun r => deriv χ ((r - d₀) / δ) / δ from
      funext (lHd hχ d₀ δ)]
    rw [deriv_div_const, lHd (hχ.deriv' (n := ∞))]
    ring
  have hgf : D.gradient f x = D.gradient ρ x := by
    unfold gradient
    rw [Poincare.aMc heq]
  have hcomp : (η ∘ f) =ᶠ[𝓝 x] (fun y => χ ((ρ y - d₀) / δ)) := by
    filter_upwards [heq] with y hy
    simp only [Function.comp_apply, η, hy]
  have hl := D.c7B hf hη x
  simpa only [D.aUf hcomp,
    D.aUf heq, hgf, oR, mul_one,
    hd, hd₂, heq.self_of_nhds] using hl
theorem wov (D : aO g)
    {ρ : ℝ → M → ℝ} {t : ℝ} {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hρ : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (ρ t) U)
    (htime : Qr ℝ (fun s => ρ s x) t)
    {χ : ℝ → ℝ} (hχ : Qm ℝ ∞ χ) (hanti : Antitone χ)
    {A B C H L δ d₀ : ℝ} (hδ : 0 < δ) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hA : ∀ r, deriv χ r ^ 2 ≤ A * χ r)
    (hB : ∀ r, -B ≤ deriv (deriv χ) r) (hC : ∀ r, -C ≤ deriv χ r)
    (oR : g.inner x (D.gradient (ρ t) x) (D.gradient (ρ t) x) = 1)
    (ab7 : D.laplacian (ρ t) x ≤ L)
    (hderiv : -H ≤ deriv (fun s => ρ s x) t)
    (hpos : 0 < χ ((ρ t x - d₀) / δ)) :
    deriv (fun s => χ ((ρ s x - d₀) / δ)) t -
        D.laplacian (fun y => χ ((ρ t y - d₀) / δ)) x +
        2 * g.inner x (D.gradient (fun y => χ ((ρ t y - d₀) / δ)) x)
          (D.gradient (fun y => χ ((ρ t y - d₀) / δ)) x) / χ ((ρ t x - d₀) / δ) ≤
      C * H / δ + (B + 2 * A) / δ ^ 2 + C * L / δ := by
  obtain ⟨hg, hl⟩ := pih D (d₀ := d₀) hU hx hρ hχ hanti hδ hL
    hA hB hC oR ab7
  have hd := ((hχ.differentiable (by simp) _).hasDerivAt).comp t
    ((htime.hasDerivAt.sub_const d₀).div_const δ)
  have b4M : deriv (fun s => χ ((ρ s x - d₀) / δ)) t =
      deriv χ ((ρ t x - d₀) / δ) * (deriv (fun s => ρ s x) t / δ) := by
    simpa only [Function.comp_def] using hd.deriv
  have a0p : deriv (fun s => χ ((ρ s x - d₀) / δ)) t ≤ C * H / δ := by
    rw [b4M]
    have h₁ := mul_le_mul_of_nonpos_left hderiv (hanti.deriv_nonpos (x := (ρ t x - d₀) / δ))
    have h₂ := mul_le_mul_of_nonneg_right (hC ((ρ t x - d₀) / δ)) hH
    have h₃ : deriv χ ((ρ t x - d₀) / δ) * deriv (fun s => ρ s x) t ≤ C * H := by
      nlinarith
    simpa only [Function.comp_def, mul_div_assoc] using
      div_le_div_of_nonneg_right h₃ hδ.le
  have hg' : 2 * g.inner x (D.gradient (fun y => χ ((ρ t y - d₀) / δ)) x)
      (D.gradient (fun y => χ ((ρ t y - d₀) / δ)) x) / χ ((ρ t x - d₀) / δ) ≤
      2 * A / δ ^ 2 := by
    apply (div_le_iff₀ hpos).mpr
    calc
      _ ≤ 2 * (A / δ ^ 2 * χ ((ρ t x - d₀) / δ)) :=
        mul_le_mul_of_nonneg_left hg (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ C * H / δ + (B / δ ^ 2 + C * L / δ) + 2 * A / δ ^ 2 := by linarith
    _ = _ := by ring
private lemma wow {χ : ℝ → ℝ} (hanti : Antitone χ)
    (hflat : ∀ r, r ≤ 1 → χ r = 1) {r : ℝ} (hr : r ≤ 1) : deriv χ r = 0 := by
  have hm : IsLocalMax χ r := Filter.Eventually.of_forall (fun s => by
    rw [hflat r hr]
    by_cases hs : s ≤ 1
    · rw [hflat s hs]
    · exact (hanti (le_of_not_ge hs)).trans_eq (hflat 1 le_rfl))
  exact hm.deriv_eq_zero
theorem wot (D : aO g)
    {ρ : ℝ → M → ℝ} {t : ℝ} {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hρ : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (ρ t) U)
    (htime : Qr ℝ (fun s => ρ s x) t)
    {χ : ℝ → ℝ} (hχ : Qm ℝ ∞ χ) (hanti : Antitone χ)
    (hflat : ∀ r, r ≤ 1 → χ r = 1)
    {A B C H δ d₀ : ℝ} {m : ℕ} (hδ : 0 < δ) (hd₀ : 0 ≤ d₀) (hH : 0 ≤ H)
    (hA : ∀ r, deriv χ r ^ 2 ≤ A * χ r)
    (hB : ∀ r, -B ≤ deriv (deriv χ) r) (hC : ∀ r, -C ≤ deriv χ r)
    (hd : 0 < ρ t x)
    (oR : g.inner x (D.gradient (ρ t) x) (D.gradient (ρ t) x) = 1)
    (ab7 : D.laplacian (ρ t) x ≤ 2 * (m : ℝ) / ρ t x)
    (hderiv : -H ≤ deriv (fun s => ρ s x) t)
    (hpos : 0 < χ ((ρ t x - d₀) / δ)) :
    deriv (fun s => χ ((ρ s x - d₀) / δ)) t -
        D.laplacian (fun y => χ ((ρ t y - d₀) / δ)) x +
        2 * g.inner x (D.gradient (fun y => χ ((ρ t y - d₀) / δ)) x)
          (D.gradient (fun y => χ ((ρ t y - d₀) / δ)) x) / χ ((ρ t x - d₀) / δ) ≤
      C * H / δ + (B + 2 * A + 2 * (m : ℝ) * C) / δ ^ 2 := by
  have hC₀ : 0 ≤ C := by
    have h₁ := hC ((ρ t x - d₀) / δ)
    have h₂ := hanti.deriv_nonpos (x := (ρ t x - d₀) / δ)
    linarith
  by_cases cQ : (ρ t x - d₀) / δ ≤ 1
  · have hz := wow hanti hflat cQ
    have hl := wou D hU hx hρ hχ d₀ δ oR
    rw [hz, zero_div, zero_mul, zero_add] at hl
    have hg : g.inner x (D.gradient (fun y => χ ((ρ t y - d₀) / δ)) x)
        (D.gradient (fun y => χ ((ρ t y - d₀) / δ)) x) ≤
          A / δ ^ 2 * χ ((ρ t x - d₀) / δ) :=
      (pih D hU hx hρ hχ hanti hδ
        (show 0 ≤ 2 * (m : ℝ) / ρ t x by positivity) hA hB hC oR ab7).1
    have b5b := ((hχ.differentiable (by simp) _).hasDerivAt).comp t
      ((htime.hasDerivAt.sub_const d₀).div_const δ)
    have hdt : deriv (fun s => χ ((ρ s x - d₀) / δ)) t = 0 := by
      simpa only [Function.comp_def, hz, zero_mul] using b5b.deriv
    have hg' : 2 * g.inner x (D.gradient (fun y => χ ((ρ t y - d₀) / δ)) x)
        (D.gradient (fun y => χ ((ρ t y - d₀) / δ)) x) / χ ((ρ t x - d₀) / δ) ≤
        2 * A / δ ^ 2 := by
      apply (div_le_iff₀ hpos).mpr
      calc
        _ ≤ 2 * (A / δ ^ 2 * χ ((ρ t x - d₀) / δ)) :=
          mul_le_mul_of_nonneg_left hg (by norm_num)
        _ = _ := by ring
    have hl' := div_le_div_of_nonneg_right (hB ((ρ t x - d₀) / δ)) (sq_nonneg δ)
    have dko : -(deriv (deriv χ) ((ρ t x - d₀) / δ) / δ ^ 2) ≤ B / δ ^ 2 := by
      simpa only [neg_div, neg_neg] using neg_le_neg hl'
    have hcH : 0 ≤ C * H / δ := by positivity
    have hcm : 0 ≤ 2 * (m : ℝ) * C / δ ^ 2 := by positivity
    rw [hdt, hl]
    calc
      _ ≤ B / δ ^ 2 + 2 * A / δ ^ 2 := by
        simpa only [zero_sub] using add_le_add dko hg'
      _ ≤ C * H / δ + (B / δ ^ 2 + 2 * A / δ ^ 2) + 2 * (m : ℝ) * C / δ ^ 2 := by
        linarith only [hcH, hcm]
      _ = _ := by ring
  · have abo : δ ≤ ρ t x := by
      have hh := (lt_div_iff₀ hδ).mp (lt_of_not_ge cQ)
      linarith
    have h := D.wov hU hx hρ htime hχ hanti hδ hH
      (show 0 ≤ 2 * (m : ℝ) / ρ t x by positivity) hA hB hC oR ab7 hderiv hpos
    apply h.trans
    have hdist := div_le_div_of_nonneg_left
      (show 0 ≤ 2 * (m : ℝ) * C by positivity) hδ abo
    have be0 := div_le_div_of_nonneg_right hdist hδ.le
    have hterm : C * (2 * (m : ℝ) / ρ t x) / δ ≤ 2 * (m : ℝ) * C / δ ^ 2 := by
      calc
        _ = (2 * (m : ℝ) * C / ρ t x) / δ := by ring
        _ ≤ (2 * (m : ℝ) * C / δ) / δ := be0
        _ = _ := by ring
    calc
      _ ≤ C * H / δ + (B + 2 * A) / δ ^ 2 + 2 * (m : ℝ) * C / δ ^ 2 := by linarith
      _ = _ := by ring
end PoincareMT.aO
namespace PoincareMT.bY
end PoincareMT.bY
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.bY
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {m : ℕ} {M : Type u} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin (m + 1))) M]
  [Qe (𝓡 (m + 1)) ∞ M] {J : Set ℝ}
private lemma ioI (w : Qa ℝ (Fin (m + 1))) (R : ℝ) :
    IsOpen {s : ℝ | s • w ∈ Metric.ball 0 R} :=
  Metric.isOpen_ball.preimage (continuous_id.smul continuous_const)
private lemma fTw {w : Qa ℝ (Fin (m + 1))}
    {R : ℝ} (hw : w ∈ Metric.ball 0 R) :
    Icc (0 : ℝ) 1 ⊆ {s : ℝ | s • w ∈ Metric.ball 0 R} := by
  intro s hs
  rw [mem_ofPred_eq, Metric.mem_ball, dist_zero_right, norm_smul,
    Real.norm_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg w) hs.2).trans_lt
    (by simpa only [Metric.mem_ball, dist_zero_right] using hw)
private lemma wox
    (F : bY (m + 1) M J) {t : ℝ} (ht : t ∈ interior J)
    {e : Qa ℝ (Fin (m + 1)) → M} {R : ℝ}
    {w : Qa ℝ (Fin (m + 1))} (hw : w ∈ Metric.ball 0 R) (hw0 : w ≠ 0)
    (ow : (F.metric t).og (fun s : ℝ => e (s • w))
      {s : ℝ | s • w ∈ Metric.ball 0 R})
    (oM : ∀ s ∈ Icc (0 : ℝ) 1,
      (F.metric t).cV (e (s • w))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (fun u : ℝ => e (u • w)) s 1) = ‖w‖) :
    Qy (fun s => ∫ u in (0 : ℝ)..1,
      (F.metric s).cV (e (u • w))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (fun a : ℝ => e (a • w)) u 1))
      (-(∫ u in (0 : ℝ)..1, (F.connection t).e4 (e (u • w))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (fun a : ℝ => e (a • w)) u 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (fun a : ℝ => e (a • w)) u 1) / ‖w‖)) t := by
  have h := F.lHc zero_le_one (ioI w R)
    (fTw hw)
    (fun s hs => (Conjugate.Realization.aVh
      ow hs).contMDiffWithinAt) ht (by
      intro s hs hzero
      have h := oM s hs
      rw [hzero, RiemannianMetric.cV, map_zero, Real.sqrt_zero] at h
      exact hw0 (norm_eq_zero.mp h.symm))
  apply h.congr_deriv
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  dsimp only
  rw [oM s hs]
  exact neg_div _ _
theorem pif
    (F : bY (m + 1) M J)
    {t r Λ scale : ℝ} (ht : t ∈ interior J) (hm : 0 < m)
    (hcomplete : mC (F.metric t))
    (m5 : ∀ y : M, ∀ v : Qc (𝓡 (m + 1)) y,
      0 ≤ (F.connection t).e4 y v v)
    (hΛ : 0 ≤ Λ) (jg : 0 < scale) (p x : M)
    (hx : x ∈ (F.metric t).ball p r) (hpx : p ≠ x)
    (j4 : ∀ y ∈ (F.metric t).ball p r,
      ∀ v : Qc (𝓡 (m + 1)) y,
      (F.connection t).e4 y v v ≤ Λ * (F.metric t).inner y v v) :
    ∃ (U : Set M) (rho : ℝ → M → ℝ), IsOpen U ∧ x ∈ U ∧
      Qj (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ (rho t) U ∧
      rho t x = ((F.metric t).edist p x).toReal ∧
      (∀ s : ℝ, ∀ y ∈ U, ((F.metric s).edist p y).toReal ≤ rho s y) ∧
      (F.metric t).inner x ((F.connection t).gradient (rho t) x)
        ((F.connection t).gradient (rho t) x) = 1 ∧
      (F.connection t).laplacian (rho t) x ≤
        2 * (m : ℝ) / ((F.metric t).edist p x).toReal ∧
      Qr ℝ (fun s => rho s x) t ∧
      -(4 * ((m + 1 : ℕ) : ℝ) * scale + 8 * Λ / scale) ≤
        deriv (fun s => rho s x) t := by
  have hfinite : (F.metric t).edist p x ≠ ⊤ := by
    exact ne_top_of_lt (show (F.metric t).edist p x < ENNReal.ofReal r from hx)
  obtain ⟨R, e, w, v, B, ow, oM, hw, hw0, hwp, hvB, hBU, heB, hvx,
    hzero, bHU, hsum, aDQ, oR, ab7⟩ :=
    pii (F.metric t) (F.connection t) hm hcomplete m5
      p x hx hpx hfinite
  have hxB : x ∈ B.target := by rw [← hvx, heB hvB]; exact B.map_source hvB
  have eSI : B.symm x = v := by rw [← hvx, heB hvB, B.left_inv hvB]
  have hv0 : v ≠ 0 := by simpa only [eSI] using hzero x hxB
  have hv : v ∈ Metric.ball 0 R := hBU hvB
  let len : ℝ → Qa ℝ (Fin (m + 1)) → ℝ := fun s z =>
    ∫ u in (0 : ℝ)..1, (F.metric s).cV (e (u • z))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (fun a : ℝ => e (a • z)) u 1)
  let rho : ℝ → M → ℝ := fun s y => len s w + len s (B.symm y)
  have hlen (z : Qa ℝ (Fin (m + 1))) (hz : z ∈ Metric.ball 0 R) :
      len t z = ‖z‖ := by
    calc
      len t z = ∫ _u in (0 : ℝ)..1, ‖z‖ := by
        apply intervalIntegral.integral_congr
        intro u hu
        exact oM z hz u (by simpa only [uIcc_of_le zero_le_one] using hu)
      _ = ‖z‖ := by simp
  have fTx : EqOn (rho t) (fun y => ‖w‖ + ‖B.symm y‖) B.target := by
    intro y hy
    dsimp only [rho]
    rw [hlen w hw, hlen (B.symm y) (hBU (B.map_target hy))]
  have ioJ : rho t =ᶠ[𝓝 x] (fun y => ‖w‖ + ‖B.symm y‖) :=
    fTx.eventuallyEq_of_mem (B.open_target.mem_nhds hxB)
  have htime (z : Qa ℝ (Fin (m + 1))) (hz : z ∈ Metric.ball 0 R)
      (hz0 : z ≠ 0) : Qy (fun s => len s z)
        (-(∫ u in (0 : ℝ)..1, (F.connection t).e4 (e (u • z))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (fun a : ℝ => e (a • z)) u 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (fun a : ℝ => e (a • z)) u 1) / ‖z‖)) t :=
    wox F ht hz hz0 (ow z hz) (oM z hz)
  have ioK (z : Qa ℝ (Fin (m + 1)))
      (hz : z ∈ Metric.ball 0 R) (hz0 : z ≠ 0) (cSD : z ∈ ({w, v} : Set _)) :
      -(2 * ((m + 1 : ℕ) : ℝ) * scale + 4 * Λ / scale) ≤ deriv (fun s => len s z) t := by
    rw [(htime z hz hz0).deriv]
    apply neg_le_neg
    apply (F.connection t).pib
      (ioI z R) (fTw hz) (ow z hz)
      zero_le_one (norm_pos_iff.mpr hz0) (oM z hz)
      (by simpa only [zero_smul, one_smul, one_mul] using (aDQ z cSD).1) hΛ jg
    intro u hu
    have h := j4 (e (u • z)) ((aDQ z cSD).2 u hu)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (fun a : ℝ => e (a • z)) u 1)
    have hsq : (F.metric t).inner (e (u • z))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (fun a : ℝ => e (a • z)) u 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (fun a : ℝ => e (a • z)) u 1) = ‖z‖ ^ 2 := by
      have hh := congrArg (fun c : ℝ => c ^ 2) (oM z hz u hu)
      dsimp only [RiemannianMetric.cV] at hh
      rw [Real.sq_sqrt] at hh
      · exact hh
      · by_cases hzv : mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (fun a : ℝ => e (a • z)) u 1 = 0
        · simp [hzv]
        · exact ((F.metric t).pos _ _ hzv).le
    rwa [hsq] at h
  have hrad : Qt (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞
      (fun y => ‖B.symm y‖) x := bHU.contMDiffAt (B.open_target.mem_nhds hxB)
  refine ⟨B.target, rho, B.open_target, hxB,
    (contMDiffOn_const.add bHU).congr fTx, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      rho t x = ‖w‖ + ‖B.symm x‖ := fTx hxB
      _ = ‖w‖ + ‖v‖ := by rw [eSI]
      _ = _ := hsum
  · intro s y hy
    have hdist (z : Qa ℝ (Fin (m + 1))) (hz : z ∈ Metric.ball 0 R) :
        ((F.metric s).edist (e 0) (e z)).toReal ≤ len s z := by
      have h := (F.metric s).toReal_edist_le_integral_speed zero_le_one
        (ioI z R) (fTw hz)
        (fun u hu => (Conjugate.Realization.aVh
          (ow z hz) hu).contMDiffWithinAt)
      simpa only [zero_smul, one_smul] using h
    have fO := hdist w hw
    have kJ := hdist (B.symm y) (hBU (B.map_target hy))
    have hγw : Qj 𝓘(ℝ, ℝ) (𝓡 (m + 1)) 1
        (fun u : ℝ => e (u • w)) (Icc 0 1) := fun u hu =>
        ((Conjugate.Realization.aVh (ow w hw)
          (fTw hw hu)).of_le (by norm_num)).contMDiffWithinAt
    have hγy : Qj 𝓘(ℝ, ℝ) (𝓡 (m + 1)) 1
        (fun u : ℝ => e (u • (B.symm y))) (Icc 0 1) := fun u hu =>
        ((Conjugate.Realization.aVh
          (ow (B.symm y) (hBU (B.map_target hy)))
          (fTw (hBU (B.map_target hy)) hu)).of_le
            (by norm_num)).contMDiffWithinAt
    have lHe := (F.metric s).eIb zero_le_one hγw
      ((PoincareMT.RiemannianMetric.enz (F.metric s)
        (ioI w R)
        (fun u hu => (Conjugate.Realization.aVh
          (ow w hw) hu).contMDiffWithinAt)).mono (fTw hw))
    have lHf := (F.metric s).eIb zero_le_one hγy
      ((PoincareMT.RiemannianMetric.enz (F.metric s)
        (ioI (B.symm y) R)
        (fun u hu => (Conjugate.Realization.aVh
          (ow (B.symm y) (hBU (B.map_target hy))) hu).contMDiffWithinAt)).mono
        (fTw (hBU (B.map_target hy))))
    rw [hwp] at fO
    rw [heB (B.map_target hy), B.right_inv hy] at kJ
    simp only [zero_smul, one_smul] at lHe lHf
    rw [hwp] at lHe
    rw [heB (B.map_target hy), B.right_inv hy] at lHf
    have woy : (F.metric s).edist (e 0) p ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by
        exact lHe)
    have pij : (F.metric s).edist (e 0) y ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top lHf
    let : Bundle.RiemannianBundle (Qc (𝓡 (m + 1)) : M → Type _) :=
      ⟨(F.metric s).toRiemannianMetric⟩
    have adp := Manifold.riemannianEDist_triangle (I := 𝓡 (m + 1))
      (x := p) (y := e 0) (z := y)
    change (F.metric s).edist p y ≤ (F.metric s).edist p (e 0) +
      (F.metric s).edist (e 0) y at adp
    have hcomm : (F.metric s).edist p (e 0) = (F.metric s).edist (e 0) p :=
      Manifold.riemannianEDist_comm
    have a1l : ((F.metric s).edist p (e 0)).toReal ≤ len s w := by
      simpa only [hcomm] using fO
    have pik : (F.metric s).edist p (e 0) ≠ ⊤ := by
      simpa only [hcomm] using woy
    have woz : (F.metric s).edist p (e 0) +
        (F.metric s).edist (e 0) y ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨pik, pij⟩
    have hreal := ENNReal.toReal_mono woz adp
    rw [ENNReal.toReal_add pik pij] at hreal
    dsimp only [rho]
    exact hreal.trans (add_le_add a1l kJ)
  · have acP : (F.connection t).gradient (rho t) x =
        (F.connection t).gradient (fun y => ‖w‖ + ‖B.symm y‖) x := by
      unfold aO.gradient
      rw [Poincare.aMc ioJ]
    rw [acP, (F.connection t).d2Q (hrad.mdifferentiableAt (by simp))]
    exact oR
  · rw [(F.connection t).aUf ioJ,
      (F.connection t).eob hrad]
    exact ab7
  · dsimp only [rho]
    rw [eSI]
    exact (htime w hw hw0).differentiableAt.add (htime v hv hv0).differentiableAt
  · dsimp only [rho]
    rw [eSI, deriv_fun_add (htime w hw hw0).differentiableAt
      (htime v hv hv0).differentiableAt]
    have lHg := ioK w hw hw0 (by simp)
    have d5F := ioK v hv hv0 (by simp)
    have ckE : -(4 * ((m + 1 : ℕ) : ℝ) * scale + 8 * Λ / scale) =
        -(2 * ((m + 1 : ℕ) : ℝ) * scale + 4 * Λ / scale) +
        -(2 * ((m + 1 : ℕ) : ℝ) * scale + 4 * Λ / scale) := by ring
    rw [ckE]
    exact add_le_add lHg d5F
end PoincareMT.bY
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qg M] [Ql M] [T3Space M] [SecondCountableTopology M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
omit [SecondCountableTopology M] in
theorem b44
    (g : RiemannianMetric n M) (hc : mC g) (p : M) (r : ℝ) :
    g.e6 (g.ball p r) ≠ ⊤ := by
  exact (lt_of_le_of_lt (measure_mono (subset_closure : g.ball p r ⊆ _))
    (g.cy3
      (g.aLd hc p r))).ne
theorem fHe
    (g : RiemannianMetric n M) (D : aO g) (hn : 1 ≤ n)
    (hc : mC g)
    (m5 : ∀ x : M, ∀ v : Qc (𝓡 n) x, 0 ≤ D.e4 x v v)
    (p : M) :
    AntitoneOn (fun r : ℝ => (g.e6 (g.ball p r)).toReal / r ^ n)
      (Ioi 0) := by
  intro r hr s hs hrs
  change 0 < r at hr
  change 0 < s at hs
  have hm := (g.gkQ p hn
    (show 0 < s + 1 by linarith) (le_refl (0 : ℝ))
    (g.aLd hc p (s + 1)) D
    (by intro x _ v; simpa only [mul_zero, neg_zero, zero_mul] using m5 x v)).1
      ⟨hr, by linarith⟩ ⟨hs, by linarith⟩ hrs
  have hden : ENNReal.ofReal (akE n 0 r) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (bl1 hn (le_refl _) hr)).ne'
  have hreal := ENNReal.toReal_mono
    (ENNReal.div_ne_top (g.b44 hc p r) hden) hm
  rw [ENNReal.toReal_div, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (bl1 hn (le_refl _) hs).le,
    ENNReal.toReal_ofReal (bl1 hn (le_refl _) hr).le,
    c7h hn, c7h hn,
    mul_comm (axf n) (s ^ n),
    mul_comm (axf n) (r ^ n), ← div_div, ← div_div] at hreal
  exact (div_le_div_iff_of_pos_right (bzK n)).mp hreal
theorem woa
    (g : RiemannianMetric n M) (D : aO g) (hn : 1 ≤ n)
    (hc : mC g)
    (m5 : ∀ x : M, ∀ v : Qc (𝓡 n) x, 0 ≤ D.e4 x v v)
    (p : M) :
    ∃ V : ℝ, Tendsto
      (fun r : ℝ => (g.e6 (g.ball p r)).toReal / r ^ n) atTop (𝓝 V) := by
  let f : ℝ → ℝ := fun r =>
    (g.e6 (g.ball p (max 1 r))).toReal / (max 1 r) ^ n
  have hf : Antitone f := by
    intro r s hrs
    exact g.fHe D hn hc m5 p
      (show max 1 r ∈ Ioi (0 : ℝ) from lt_of_lt_of_le zero_lt_one (le_max_left 1 r))
      (show max 1 s ∈ Ioi (0 : ℝ) from lt_of_lt_of_le zero_lt_one (le_max_left 1 s))
      (max_le_max_left 1 hrs)
  have hbdd : BddBelow (range f) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨r, rfl⟩
    dsimp only [f]
    positivity
  refine ⟨_, (tendsto_atTop_ciInf hf hbdd).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  simp only [f, max_eq_right hr]
end PoincareMT.RiemannianMetric
end
end
section
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators Matrix.Norms.Elementwise
namespace PoincareMT.o8K
open aw8 anS fjn fjo
  bI6 c1I doU
  c88 jJp
variable {n : ℕ}
theorem v2E (B C q : boS (n := n)) (i j : Fin n) :
    bXp B q i j - bXp C q i j =
      bXp B (cgX q) i j -
        bXp C (cgX q) i j := by
  rw [lBG B q, lBG C q]
  ring
variable {M iota : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [CompactSpace M] [SecondCountableTopology M] [Qg M] [Ql M]
  [Fintype iota] (F : iota → akQ (n := n) (M := M))
  {base : M} {K : Set M} (C : cbu (n := n) base K) (g0 : RiemannianMetric n M)
def o8L (p : Expr (Fin n ⊕ iota) n) (m kb : ℕ)
    (hbg : p.aA3 true ≤ kb)
    (cBm cBn : C(M, Matrix (Fin n) (Fin n) ℝ) → C(M, Matrix (Fin n) (Fin n) ℝ)) :
    cI6 p m → (aMF (M := M) (iota := iota) kb ×
      aMF (M := M) (iota := iota) m) → C(M, ℝ)
  | ⟨⟨.metric false word i j, _⟩, hw⟩, Q => eRQ F C g0 word hw i j Q.2
  | ⟨⟨.metric true word i j, ha⟩, _⟩, Q => eRQ F C g0 word
      ((p.dC7 true word i j ha).trans hbg) i j Q.1
  | ⟨⟨.inverse false i j, _⟩, _⟩, Q => jIT F C g0 cBn i j Q.2
  | ⟨⟨.inverse true i j, _⟩, _⟩, Q => jIT F C g0 cBm i j Q.1
theorem v2F (p : Expr (Fin n ⊕ iota) n) (m kb : ℕ)
    (hbg : p.aA3 true ≤ kb)
    (cBm cBn : C(M, Matrix (Fin n) (Fin n) ℝ) → C(M, Matrix (Fin n) (Fin n) ℝ))
    (fR8 : Qm ℝ ∞ cBm) (fR9 : Qm ℝ ∞ cBn) (a : cI6 p m) :
    Qm ℝ ∞ (o8L F C g0 p m kb hbg cBm cBn a) := by
  rcases a with ⟨⟨a, ha⟩, hw⟩
  cases a with
  | metric b word i j =>
    cases b with
    | false => exact (jIR F C g0 word hw i j).comp contDiff_snd
    | true => exact (jIR F C g0 word
        ((p.dC7 true word i j ha).trans hbg) i j).comp contDiff_fst
  | inverse b i j =>
    cases b with
    | false => exact (lA7 F C g0 cBn fR9 i j).comp contDiff_snd
    | true => exact (lA7 F C g0 cBm fR8 i j).comp contDiff_fst
def jJq (p : Expr (Fin n ⊕ iota) n) (m kb : ℕ)
    (hbg : p.aA3 true ≤ kb)
    (cBm cBn : C(M, Matrix (Fin n) (Fin n) ℝ) → C(M, Matrix (Fin n) (Fin n) ℝ))
    (Q : aMF (M := M) (iota := iota) kb ×
      aMF (M := M) (iota := iota) m) : C(M, cI6 p m → ℝ) :=
  dca (fun a => o8L F C g0 p m kb hbg cBm cBn a Q)
theorem v2G (p : Expr (Fin n ⊕ iota) n) (m kb : ℕ)
    (hbg : p.aA3 true ≤ kb)
    (cBm cBn : C(M, Matrix (Fin n) (Fin n) ℝ) → C(M, Matrix (Fin n) (Fin n) ℝ))
    (fR8 : Qm ℝ ∞ cBm) (fR9 : Qm ℝ ∞ cBn) :
    Qm ℝ ∞ (jJq F C g0 p m kb hbg cBm cBn) := by
  apply (dca (M := M) (A := cI6 p m)).contDiff.comp
  exact contDiff_pi.mpr (v2F F C g0 p m kb hbg cBm cBn fR8 fR9)
theorem v2H
    (hF : ∀ (x : M) (v : Qc (𝓡 n) x),
      (∑ a, g0.inner x (F a x) v • F a x) = v)
    (p : Expr (Fin n ⊕ iota) n) (m kb : ℕ) (hbg : p.aA3 true ≤ kb)
    (cBm cBn : C(M, Matrix (Fin n) (Fin n) ℝ) → C(M, Matrix (Fin n) (Fin n) ℝ))
    (QB : aMF (M := M) (iota := iota) kb)
    (QC : aMF (M := M) (iota := iota) m)
    (background g : RiemannianMetric n M)
    (hQB : ∀ ab w (hw : w.length ≤ kb) x,
      QB ab (aui w hw) x = aiC F w (a1O F background g0 ab) x)
    (hQC : ∀ ab w (hw : w.length ≤ m) x,
      QC ab (aui w hw) x = aiC F w (a1O F g g0 ab) x)
    (fR8 : ∀ x, cBm (b6q F C g0 QB) x =
      (b6q F C g0 QB x)⁻¹)
    (fR9 : ∀ x, cBn (b6q F C g0 QC) x =
      (b6q F C g0 QC x)⁻¹) (x : M) (a : cI6 p m) :
    jJq F C g0 p m kb hbg cBm cBn (QB, QC) x a =
      aJK (aYa F C) (boT C background g) x a.val.val := by
  rw [jJq, jIK]
  rcases a with ⟨⟨a, ha⟩, hw⟩
  cases a with
  | metric b word i j =>
    cases b with
    | false => exact ilW F C g0 hF word hw i j QC g hQC x
    | true =>
      exact ilW F C g0 hF word
        ((p.dC7 true word i j ha).trans hbg) i j QB background hQB x
  | inverse b i j =>
    cases b with
    | false =>
      change cBn (b6q F C g0 QC) x i j = (C.matrix g x)⁻¹ i j
      rw [fR9, jIS F C g0 hF QC g hQC x]
    | true =>
      change cBm (b6q F C g0 QB) x i j = (C.matrix background x)⁻¹ i j
      rw [fR8, jIS F C g0 hF QB background hQB x]
variable (μ : Measure M) [IsFiniteMeasure μ]
def o8M (p : Expr (Fin n ⊕ iota) n) (m kb kc : ℕ)
    (hbg : p.aA3 true ≤ kb) (hcur : p.aA3 false ≤ kc) :
    dcd p m → (aMF (M := M) (iota := iota) kb ×
      a1P (iota := iota) μ kc) → Lp ℝ 2 μ
  | ⟨⟨.metric false word i j, ha⟩, _⟩, Q => jIV F C g0 μ word
      ((p.dC7 false word i j ha).trans hcur) i j Q.2
  | ⟨⟨.metric true word i j, ha⟩, _⟩, Q => ContinuousMap.toLp 2 μ ℝ
      (eRQ F C g0 word
        ((p.dC7 true word i j ha).trans hbg) i j Q.1)
  | ⟨⟨.inverse _ _ _, _⟩, hw⟩, _ => False.elim (hw (Nat.zero_le m))
theorem v2I (p : Expr (Fin n ⊕ iota) n) (m kb kc : ℕ)
    (hbg : p.aA3 true ≤ kb) (hcur : p.aA3 false ≤ kc) (a : dcd p m) :
    Qm ℝ ∞ (o8M F C g0 μ p m kb kc hbg hcur a) := by
  rcases a with ⟨⟨a, ha⟩, hw⟩
  cases a with
  | metric b word i j =>
    cases b with
    | false => exact (o7D F C g0 μ word
        ((p.dC7 false word i j ha).trans hcur) i j).comp contDiff_snd
    | true =>
      exact (ContinuousMap.toLp 2 μ ℝ : C(M, ℝ) →L[ℝ] Lp ℝ 2 μ).contDiff.comp
        ((jIR F C g0 word
          ((p.dC7 true word i j ha).trans hbg) i j).comp contDiff_fst)
  | inverse b i j => exact False.elim (hw (Nat.zero_le m))
def lBH (p : Expr (Fin n ⊕ iota) n) (m kb kc : ℕ)
    (hbg : p.aA3 true ≤ kb) (hcur : p.aA3 false ≤ kc)
    (Q : aMF (M := M) (iota := iota) kb ×
      a1P (iota := iota) μ kc) : Lp (dcd p m → ℝ) 2 μ :=
  fRS μ (fun a => o8M F C g0 μ p m kb kc hbg hcur a Q)
theorem v2J (p : Expr (Fin n ⊕ iota) n) (m kb kc : ℕ)
    (hbg : p.aA3 true ≤ kb) (hcur : p.aA3 false ≤ kc) :
    Qm ℝ ∞ (lBH F C g0 μ p m kb kc hbg hcur) := by
  apply (fRS (A := dcd p m) μ).contDiff.comp
  exact contDiff_pi.mpr (v2I F C g0 μ p m kb kc hbg hcur)
theorem v2K
    (hF : ∀ (x : M) (v : Qc (𝓡 n) x),
      (∑ a, g0.inner x (F a x) v • F a x) = v)
    (p : Expr (Fin n ⊕ iota) n) (m kb kc : ℕ)
    (hbg : p.aA3 true ≤ kb) (hcur : p.aA3 false ≤ kc)
    (QB : aMF (M := M) (iota := iota) kb)
    (HC : a1P (iota := iota) μ kc) (background g : RiemannianMetric n M)
    (hQB : ∀ ab w (hw : w.length ≤ kb) x,
      QB ab (aui w hw) x = aiC F w (a1O F background g0 ab) x)
    (hHC : ∀ ab w (hw : w.length ≤ kc),
      HC ab (aui w hw) =ᵐ[μ] aiC F w (a1O F g g0 ab)) :
    lBH F C g0 μ p m kb kc hbg hcur (QB, HC) =ᵐ[μ] fun x a =>
      aJK (aYa F C) (boT C background g) x a.val.val := by
  apply o7h
  intro a
  rcases a with ⟨⟨a, ha⟩, hw⟩
  cases a with
  | metric b word i j =>
    cases b with
    | false =>
      exact o7E F C g0 μ hF word
        ((p.dC7 false word i j ha).trans hcur) i j HC g hHC
    | true =>
      filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ENNReal)) (μ := μ) (𝕜 := ℝ)
        (eRQ F C g0 word
          ((p.dC7 true word i j ha).trans hbg) i j QB)] with x hx
      exact hx.trans (ilW F C g0 hF word
        ((p.dC7 true word i j ha).trans hbg) i j QB background hQB x)
  | inverse b i j => exact False.elim (hw (Nat.zero_le m))
theorem v2L
    (hF : ∀ (x : M) (v : Qc (𝓡 n) x),
      (∑ a, g0.inner x (F a x) v • F a x) = v)
    (p : Expr (Fin n ⊕ iota) n) (m kb kc : ℕ) (hp : p.degree ≤ 2 * m)
    (hbg : p.aA3 true ≤ kb) (hcur : p.aA3 false ≤ kc) :
    ∃ delta : ℝ, 0 < delta ∧
      ∃ dQ : (aMF (M := M) (iota := iota) kb ×
          (aMF (M := M) (iota := iota) m ×
            a1P (iota := iota) μ kc)) → Lp ℝ 2 μ,
      Qm ℝ ∞ dQ ∧
      ∀ QB : aMF (M := M) (iota := iota) kb, ‖QB‖ < delta →
        ∀ QC : aMF (M := M) (iota := iota) m, ‖QC‖ < delta →
        ∀ HC : a1P (iota := iota) μ kc, ∀ background g : RiemannianMetric n M,
        (∀ ab w (hw : w.length ≤ kb) x,
          QB ab (aui w hw) x = aiC F w (a1O F background g0 ab) x) →
        (∀ ab w (hw : w.length ≤ m) x,
          QC ab (aui w hw) x = aiC F w (a1O F g g0 ab) x) →
        (∀ ab w (hw : w.length ≤ kc),
          HC ab (aui w hw) =ᵐ[μ] aiC F w (a1O F g g0 ab)) →
        dQ (QB, QC, HC) =ᵐ[μ] fun x =>
          p.eval (aJK (aYa F C) (boT C background g) x) := by
  obtain ⟨db, hdb, cBm, fR8, v2M⟩ := jJr F C g0 kb
  obtain ⟨dc, hdc, cBn, fR9, v2N⟩ := jJr F C g0 m
  let low := jJq F C g0 p m kb hbg cBm cBn
  let high := lBH F C g0 μ p m kb kc hbg hcur
  let dQ := fun z : aMF (M := M) (iota := iota) kb ×
      (aMF (M := M) (iota := iota) m × a1P (iota := iota) μ kc) =>
    gCf μ p m (low (z.1, z.2.1), high (z.1, z.2.2))
  have nW : Qm ℝ ∞ low :=
    v2G F C g0 p m kb hbg cBm cBn fR8 fR9
  have tW : Qm ℝ ∞ high := v2J F C g0 μ p m kb kc hbg hcur
  refine ⟨min db dc, lt_min hdb hdc, dQ, ?_, ?_⟩
  · exact (o8N μ p m).comp
      ((nW.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
        (tW.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))))
  · intro QB cR9 QC gCg HC background g hQB hQC hHC
    apply o8O μ p m hp
      (low (QB, QC), high (QB, HC))
      (fun x => aJK (aYa F C) (boT C background g) x)
    · intro x
      funext a
      exact (v2H F C g0 hF p m kb hbg cBm cBn QB QC background g hQB hQC
        (v2M QB (cR9.trans_le (min_le_left _ _)))
        (v2N QC (gCg.trans_le (min_le_right _ _))) x a).symm
    · exact (v2K F C g0 μ hF p m kb kc hbg hcur
        QB HC background g hQB hHC).symm
private theorem v2O (word : List iota) {f q : M → ℝ}
    (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hq : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ q) :
    aiC F word (fun x => f x - q x) =
      fun x => aiC F word f x - aiC F word q x := by
  induction word with
  | nil => rfl
  | cons a word ih =>
    funext x
    rw [doR, ih]
    exact jIF (F a)
      ((cbt F word hf).mdifferentiable (by simp) x)
      ((cbt F word hq).mdifferentiable (by simp) x)
private theorem v2P (word : List iota) :
    aiC F word (fun _ : M => (0 : ℝ)) = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons a word ih =>
    rw [doR, ih]
    funext x
    simp only [ae1, mfderiv_const]
    rfl
theorem v2Q (kb : ℕ) (ab : iota × iota)
    (word : List iota) (hw : word.length ≤ kb) (x : M) :
    (0 : aMF (M := M) (iota := iota) kb) ab (aui word hw) x =
      aiC F word (a1O F g0 g0 ab) x := by
  have hp : a1O F g0 g0 ab = fun _ => 0 := by
    funext y
    exact sub_self _
  rw [hp, v2P]
  rfl
def dDb (background g : RiemannianMetric n M)
    (i j : Fin n) (x : M) : ℝ :=
  bXp (C.jet background x) (C.jet g x) i j -
    bXp (C.jet g0 x) (C.jet g x) i j
theorem o8P (background g : RiemannianMetric n M)
    (i j : Fin n) (x : M) :
    dDb C g0 background g i j x =
      do1 (C.jet background x) (cgV (C.jet g x)) i j -
        do1 (C.jet g0 x) (cgV (C.jet g x)) i j :=
  v2E (C.jet background x) (C.jet g0 x) (C.jet g x) i j
include F in
theorem jJs (background g : RiemannianMetric n M) (i j : Fin n) :
    Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun x => do1 (C.jet background x) (cgV (C.jet g x)) i j) := by
  have heq : (fun x => do1 (C.jet background x) (cgV (C.jet g x)) i j) =
      fun x => (dcb (Sum.inl : Fin n → Fin n ⊕ iota) true i j).eval
        (aJK (aYa F C) (boT C background g) x) := by
    funext x
    exact (vZp F C background g i j x).symm
  rw [heq]
  exact Expr.fjq _ (aYa F C) (boT C background g)
    (gBZ C background g) (gB0 C background g)
include F in
theorem v2R (background g : RiemannianMetric n M)
    (i j : Fin n) :
    Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (dDb C g0 background g i j) := by
  have heq : dDb C g0 background g i j = fun x =>
      do1 (C.jet background x) (cgV (C.jet g x)) i j -
        do1 (C.jet g0 x) (cgV (C.jet g x)) i j :=
    funext (o8P C g0 background g i j)
  rw [heq]
  exact (jJs F C background g i j).sub (jJs F C g0 g i j)
theorem v2S (background g : RiemannianMetric n M)
    (i j : Fin n) (word : List iota) (x : M) :
    ((dcb Sum.inl true i j).bmP (word.map Sum.inr)).eval
        (aJK (aYa F C) (boT C background g) x) -
      ((dcb Sum.inl true i j).bmP (word.map Sum.inr)).eval
        (aJK (aYa F C) (boT C g0 g) x) =
      aiC F word (dDb C g0 background g i j) x := by
  rw [o7u, o7u]
  have heq : dDb C g0 background g i j = fun y =>
      do1 (C.jet background y) (cgV (C.jet g y)) i j -
        do1 (C.jet g0 y) (cgV (C.jet g y)) i j :=
    funext (o8P C g0 background g i j)
  rw [heq, v2O F word (jJs F C background g i j)
    (jJs F C g0 g i j)]
theorem v2T (background g : RiemannianMetric n M)
    (D : aO g) (B : aO background) (B0 : aO g0)
    {x : M} (hx : x ∈ K) (i j : Fin n) :
    dDb C g0 background g i j x =
      (baQ D B - baQ D B0) x
        (C.field i x) (C.field j x) := by
  have hsource (b : RiemannianMetric n M) (Db : aO b) :
      bXp (C.jet b x) (C.jet g x) i j =
        baQ D Db x (C.field i x) (C.field j x) := by
    rw [C.jID b hx, C.jID g hx,
      (C.cSb (C.cSc x (C.cSe hx)) i).eq_of_nhds,
      (C.cSb (C.cSc x (C.cSe hx)) j).eq_of_nhds,
      fRu]
    exact lAR D Db base
      (C.b6n (C.cSe hx)) i j
  change bXp (C.jet background x) (C.jet g x) i j -
    bXp (C.jet g0 x) (C.jet g x) i j =
      baQ D B x (C.field i x) (C.field j x) -
        baQ D B0 x (C.field i x) (C.field j x)
  rw [hsource background B, hsource g0 B0]
private theorem v2U {aXm : Type*} (p : Expr aXm n) (b : Bool) :
    p.aA3 b ≤ p.degree := by
  induction p with
  | constant c => exact le_rfl
  | atom a =>
    cases a with
    | metric c word i j =>
      simp only [Expr.aA3, Expr.degree, Atom.weight]
      split_ifs <;> omega
    | inverse c i j => exact le_rfl
  | add p q hp hq => exact max_le_max hp hq
  | mul p q hp hq =>
    change max (p.aA3 b) (q.aA3 b) ≤ p.degree + q.degree
    omega
  | neg p hp => exact hp
theorem v2V
    (hF : ∀ (x : M) (v : Qc (𝓡 n) x),
      (∑ a, g0.inner x (F a x) v • F a x) = v)
    (k m : ℕ) (hkm : k + 2 ≤ 2 * m)
    (i j : Fin n) (word : List iota) (hw : word.length ≤ k) :
    ∃ delta : ℝ, 0 < delta ∧
      ∃ Psi : (aMF (M := M) (iota := iota) (k + 2) ×
          (aMF (M := M) (iota := iota) m ×
            a1P (iota := iota) μ (k + 1))) → Lp ℝ 2 μ,
      Qm ℝ ∞ Psi ∧ (∀ QC HC, Psi (0, QC, HC) = 0) ∧
      ∀ QB : aMF (M := M) (iota := iota) (k + 2), ‖QB‖ < delta →
        ∀ QC : aMF (M := M) (iota := iota) m, ‖QC‖ < delta →
        ∀ HC : a1P (iota := iota) μ (k + 1), ∀ background g : RiemannianMetric n M,
        (∀ ab w (hw : w.length ≤ k + 2) x,
          QB ab (aui w hw) x = aiC F w (a1O F background g0 ab) x) →
        (∀ ab w (hw : w.length ≤ m) x,
          QC ab (aui w hw) x = aiC F w (a1O F g g0 ab) x) →
        (∀ ab w (hw : w.length ≤ k + 1),
          HC ab (aui w hw) =ᵐ[μ] aiC F w (a1O F g g0 ab)) →
        Psi (QB, QC, HC) =ᵐ[μ]
          aiC F word (dDb C g0 background g i j) := by
  let p : Expr (Fin n ⊕ iota) n :=
    (dcb Sum.inl true i j).bmP (word.map Sum.inr)
  have hpdeg : p.degree ≤ k + 2 := by
    have h := vZf (Sum.inl : Fin n → Fin n ⊕ iota)
      true i j (word.map Sum.inr)
    simp only [List.length_map] at h
    exact h.trans (by omega)
  have v2W : p.aA3 true ≤ k + 2 := (v2U p true).trans hpdeg
  have v2X : p.aA3 false ≤ k + 1 := by
    have h := vZm (Sum.inl : Fin n → Fin n ⊕ iota)
      i j (word.map Sum.inr)
    simp only [List.length_map] at h
    exact h.trans (by omega)
  obtain ⟨delta, hdelta, dQ, aaV, hEq⟩ := v2L F C g0 μ hF
    p m (k + 2) (k + 1) (hpdeg.trans hkm) v2W v2X
  let Psi := fun z : aMF (M := M) (iota := iota) (k + 2) ×
      (aMF (M := M) (iota := iota) m ×
        a1P (iota := iota) μ (k + 1)) => dQ z - dQ (0, z.2)
  refine ⟨delta, hdelta, Psi, aaV.sub (aaV.comp (contDiff_const.prodMk contDiff_snd)),
    fun QC HC => sub_self _, ?_⟩
  intro QB cR9 QC gCg HC background g hQB hQC hHC
  have hbg := hEq QB cR9 QC gCg HC background g hQB hQC hHC
  have hbase := hEq 0 (by simpa only [norm_zero] using hdelta) QC gCg HC g0 g
    (v2Q F g0 (k + 2)) hQC hHC
  filter_upwards [Lp.coeFn_sub (dQ (QB, QC, HC)) (dQ (0, QC, HC)), hbg, hbase]
    with x hsub hb hc
  change (dQ (QB, QC, HC) - dQ (0, QC, HC)) x = _
  rw [hsub, Pi.sub_apply, hb, hc]
  exact v2S F C g0 background g i j word x
section lA2
variable (A : eRL (n := n) (M := M))
theorem v2Y (background g : RiemannianMetric n M)
    (D : aO g) (B : aO background) (B0 : aO g0)
    (ab : iota × iota) :
    imb F A g0
        (fun a ij => dDb (A.aA4 a) g0 background g ij.1 ij.2) ab =
      (fun x => (baQ D B - baQ D B0) x
        (F ab.1 x) (F ab.2 x)) := by
  funext x
  let R := baQ D B - baQ D B0
  change (∑ a : A.centers, ∑ ij : Fin n × Fin n,
    doX (A.aA4 a) g0 (A.partition a) (F ab.1) (F ab.2) ij.1 ij.2 x *
      dDb (A.aA4 a) g0 background g ij.1 ij.2 x) =
        R x (F ab.1 x) (F ab.2 x)
  calc
    _ = ∑ a : A.centers, A.partition a x * R x (F ab.1 x) (F ab.2 x) := by
      apply Finset.sum_congr rfl
      intro a _
      have heq := o7g (A.aA4 a) g0 (A.partition a)
        (subset_tsupport (A.partition a)) (F ab.1) (F ab.2) R
        (fun y i j => dDb (A.aA4 a) g0 background g i j y)
        (fun y hy i j => v2T (A.aA4 a) g0
          background g D B B0 hy i j) x
      simpa only [Fintype.sum_prod_type] using heq.symm
    _ = _ := by rw [← Finset.sum_mul, A.weight_sum, one_mul]
theorem v2Z {k : ℕ} (Q : cbx (iota := iota) A μ k)
    (background g : RiemannianMetric n M)
    (D : aO g) (B : aO background) (B0 : aO g0)
    (hQ : ∀ a ij word (hw : word.length ≤ k),
      Q a ij (aui word hw) =ᵐ[μ] aiC F word
        (dDb (A.aA4 a) g0 background g ij.1 ij.2))
    (ab : iota × iota) (word : List iota) (hw : word.length ≤ k) :
    dSV F A g0 μ k Q ab (aui word hw) =ᵐ[μ] aiC F word
      (fun x => (baQ D B - baQ D B0) x
        (F ab.1 x) (F ab.2 x)) := by
  have heq := v21 F A g0 μ Q
    (fun a ij => dDb (A.aA4 a) g0 background g ij.1 ij.2)
    (fun a ij => v2R F (A.aA4 a) g0 background g ij.1 ij.2)
    hQ ab word hw
  rw [v2Y F g0 A background g D B B0 ab] at heq
  exact heq
theorem v22
    (hF : ∀ (x : M) (v : Qc (𝓡 n) x),
      (∑ a, g0.inner x (F a x) v • F a x) = v)
    (k m : ℕ) (hkm : k + 2 ≤ 2 * m) :
    ∃ delta : ℝ, 0 < delta ∧
      ∃ Psi : (aMF (M := M) (iota := iota) (k + 2) ×
          (aMF (M := M) (iota := iota) m ×
            a1P (iota := iota) μ (k + 1))) → cbx (iota := iota) A μ k,
      Qm ℝ ∞ Psi ∧ (∀ QC HC, Psi (0, QC, HC) = 0) ∧
      ∀ QB : aMF (M := M) (iota := iota) (k + 2), ‖QB‖ < delta →
        ∀ QC : aMF (M := M) (iota := iota) m, ‖QC‖ < delta →
        ∀ HC : a1P (iota := iota) μ (k + 1), ∀ background g : RiemannianMetric n M,
        (∀ ab w (hw : w.length ≤ k + 2) x,
          QB ab (aui w hw) x = aiC F w (a1O F background g0 ab) x) →
        (∀ ab w (hw : w.length ≤ m) x,
          QC ab (aui w hw) x = aiC F w (a1O F g g0 ab) x) →
        (∀ ab w (hw : w.length ≤ k + 1),
          HC ab (aui w hw) =ᵐ[μ] aiC F w (a1O F g g0 ab)) →
        ∀ a ij word (hw : word.length ≤ k),
          Psi (QB, QC, HC) a ij (aui word hw) =ᵐ[μ]
            aiC F word (dDb (A.aA4 a) g0 background g ij.1 ij.2) := by
  classical
  have z4 (a : A.centers) (ij : Fin n × Fin n) (word : aTB iota k) :=
    v2V F (A.aA4 a) g0 μ hF k m hkm ij.1 ij.2
      (List.ofFn word.2) (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ word.1.isLt)
  choose delta hdelta Psi aMq bWb lBI using z4
  obtain ⟨r, hr, hrd⟩ := ikR
    (Finset.univ : Finset (A.centers × (Fin n × Fin n) × aTB iota k))
    (fun z => delta z.1 z.2.1 z.2.2) (fun z _ => hdelta z.1 z.2.1 z.2.2)
  refine ⟨r, hr, fun z a ij word => Psi a ij word z,
    contDiff_pi.mpr (fun a => contDiff_pi.mpr (fun ij => contDiff_pi.mpr (aMq a ij))), ?_, ?_⟩
  · intro QC HC
    funext a ij word
    exact bWb a ij word QC HC
  · intro QB cR9 QC gCg HC background g hQB hQC hHC a ij word hw
    have hbound := hrd (a, ij, aui word hw) (Finset.mem_univ _)
    have heq := lBI a ij (aui word hw) QB (cR9.trans_le hbound)
      QC (gCg.trans_le hbound) HC background g hQB hQC hHC
    simpa only [cgT] using heq
end lA2
end PoincareMT.o8K
end
end
section
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators Matrix.Norms.Elementwise
namespace PoincareMT.fRv
open aw8 byw c1L aUD
  anS doU bI6
  c1I fRl jJp
  eRw o8c
  lAU fjo fjn
  amv cfq
universe u
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [CompactSpace M] [SecondCountableTopology M] [Qg M] [Ql M]
  {g0 : RiemannianMetric n M} (d : Data g0)
  (L : aXl d.charts)
  (A : eRL (n := n) (M := M))
local notation "StateD" => amv.State d.awV
local notation "LowD" r:max => aMF (M := M) (iota := Fin d.ai1) (r + 1)
local notation "InverseD" => A.centers → C(M, Matrix (Fin n) (Fin n) ℝ)
def b1N (r p : ℕ) (hpr : 2 * p ≤ r) (hp : (n : ℝ) < 2 * (2 * (p : ℝ))) :
    StateD →L[ℝ] LowD r :=
  o6F d L (2 * r + 1) (r + 1) p (by omega) hp
def d9Z (r : ℕ) :
    StateD →L[ℝ] a1P (iota := Fin d.ai1) d.charts.measure (2 * r + 1) :=
  d9E d L (2 * r + 1) (2 * r + 1) le_rfl
def jJC (r : ℕ) :
    StateD →L[ℝ] a1P (iota := Fin d.ai1) d.charts.measure (2 * r + 2) :=
  d9E d L (2 * r + 2) (2 * r + 2) le_rfl
theorem v4y :
    aea d.ale = aIe d.ale 1 := by
  ext x i
  change (1 / Real.sqrt (1 + (d.ale i : ℝ))) * x i =
    (bqk d.ale 1 i)⁻¹ * x i
  simp only [bqk, pow_one, one_div]
theorem ili (k : ℕ)
    (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qc (𝓡 n) x), h x v w = h x w v) :
    aea d.ale (d.aqv (k + 1) h hsymm) =
      d.aqv k h hsymm := by
  rw [v4y d]
  apply fRo d.ale k
  calc
    _ = aIe d.ale (k + 1)
        (d.aqv (k + 1) h hsymm) := by
      rw [ilb]
      rfl
    _ = d.bfT.repr (d.aZS h hsymm) :=
      fi6 d.ale (k + 1) _ _
    _ = _ := (fi6 d.ale k _ _).symm
theorem lBN (r p : ℕ) (hpr : 2 * p ≤ r)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
    (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qc (𝓡 n) x), h x v w = h x w v)
    (ab : d.agP) (w : List (Fin d.ai1)) (hw : w.length ≤ r + 1) (x : M) :
    b1N d L r p hpr hp (d.aqv (2 * r + 1) h hsymm) ab
      (aui w hw) x = aiC d.fields w (aps d.fields h ab) x :=
  vXh d L (2 * r + 1) (r + 1) p
    (by omega) hp h hsymm ab w hw x
theorem lBW (r : ℕ)
    (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qc (𝓡 n) x), h x v w = h x w v)
    (ab : d.agP) (w : List (Fin d.ai1)) (hw : w.length ≤ 2 * r + 1) :
    d9Z d L r (d.aqv (2 * r + 1) h hsymm) ab
      (aui w hw) =ᵐ[d.charts.measure]
      aiC d.fields w (aps d.fields h ab) :=
  o6B d L (2 * r + 1) (2 * r + 1) le_rfl
    h hsymm ab w hw
theorem v4z (r : ℕ)
    (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qc (𝓡 n) x), h x v w = h x w v)
    (ab : d.agP) (w : List (Fin d.ai1)) (hw : w.length ≤ 2 * r + 2) :
    jJC d L r (d.aqv (2 * r + 2) h hsymm) ab
      (aui w hw) =ᵐ[d.charts.measure]
      aiC d.fields w (aps d.fields h ab) :=
  o6B d L (2 * r + 2) (2 * r + 2) le_rfl
    h hsymm ab w hw
theorem iml (g : RiemannianMetric n M)
    (h : alv (n := n) (M := M))
    (d7 : ∀ (x : M) (v w : Qc (𝓡 n) x),
      g.inner x v w = g0.inner x v w + h x v w) (ab : d.agP) :
    a1O d.fields g g0 ab = aps d.fields h ab := by
  funext x
  change g.inner x (d.fields ab.1 x) (d.fields ab.2 x) -
    g0.inner x (d.fields ab.1 x) (d.fields ab.2 x) = h x (d.fields ab.1 x) (d.fields ab.2 x)
  rw [d7]
  ring
def byz (r : ℕ) :
    a1P (iota := Fin d.ai1) d.charts.measure (2 * r + 1) →L[ℝ]
      cbx (iota := Fin d.ai1) A d.charts.measure (2 * r) :=
  ContinuousLinearMap.pi (fun a =>
    lBw d.fields d.charts g0 (A.aA4 a) d.charts.measure (2 * r))
theorem v4A (r : ℕ)
    (Q : a1P (iota := Fin d.ai1) d.charts.measure (2 * r + 1))
    (h : alv (n := n) (M := M))
    (hQ : ∀ ab w (hw : w.length ≤ 2 * r + 1),
      Q ab (aui w hw) =ᵐ[d.charts.measure]
        aiC d.fields w (aps d.fields h ab))
    (a : A.centers) (ij : Fin n × Fin n) (word : List (Fin d.ai1))
    (hw : word.length ≤ 2 * r) :
    byz d A r Q a ij (aui word hw) =ᵐ[d.charts.measure]
      aiC d.fields word
        (d9X d.fields d.charts g0 (A.aA4 a) h ij.1 ij.2) :=
  v1s d.fields d.charts g0 (A.aA4 a) d.charts.measure Q h hQ
    ij.1 ij.2 word hw
def bCa (r p : ℕ) (hpr : 2 * p ≤ r)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
    (B : LowD r → InverseD) (z : StateD) : StateD →L[ℝ] StateD :=
  (b6m d r).comp
    ((imk d.fields A g0 d.charts.measure (2 * r)
      (B (b1N d L r p hpr hp z))).comp (jJC d L r))
theorem o9k (r p : ℕ) (hpr : 2 * p ≤ r)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
    (B : LowD r → InverseD) (hB : Qm ℝ ∞ B) :
    Qm ℝ ∞ (bCa d L A r p hpr hp B) := by
  have hc : Qm ℝ ∞ (fun z : StateD =>
      imk d.fields A g0 d.charts.measure (2 * r)
        (B (b1N d L r p hpr hp z))) :=
    (imk d.fields A g0 d.charts.measure (2 * r)).contDiff.comp
      (hB.comp (b1N d L r p hpr hp).contDiff)
  exact contDiff_const.clm_comp (hc.clm_comp contDiff_const)
theorem o9l (r p : ℕ) (hpr : 2 * p ≤ r)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
    (B : LowD r → InverseD) (hB0 : B 0 = 0) :
    bCa d L A r p hpr hp B 0 = 0 := by
  simp only [bCa, map_zero, hB0, ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_zero]
def bvV (r p : ℕ) (hpr : 2 * p ≤ r)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
    (dQ : (LowD r × a1P (iota := Fin d.ai1) d.charts.measure (2 * r + 1)) →
      cbx (iota := Fin d.ai1) A d.charts.measure (2 * r))
    (z : StateD) : StateD :=
  b6m d r (dSV d.fields A g0 d.charts.measure (2 * r)
    (dQ (b1N d L r p hpr hp z, d9Z d L r z) +
      byz d A r (d9Z d L r z)))
theorem o9m (r p : ℕ) (hpr : 2 * p ≤ r)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
    (dQ : (LowD r × a1P (iota := Fin d.ai1) d.charts.measure (2 * r + 1)) →
      cbx (iota := Fin d.ai1) A d.charts.measure (2 * r))
    (aaV : Qm ℝ ∞ dQ) :
    Qm ℝ ∞ (bvV d L A r p hpr hp dQ) :=
  (b6m d r).contDiff.comp
    ((dSV d.fields A g0 d.charts.measure (2 * r)).contDiff.comp
      ((aaV.comp ((b1N d L r p hpr hp).contDiff.prodMk
        (d9Z d L r).contDiff)).add
        ((byz d A r).contDiff.comp (d9Z d L r).contDiff)))
def imm (r p : ℕ) (hpr : 2 * p ≤ r)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
    (B : LowD r → InverseD)
    (dQ : (LowD r × a1P (iota := Fin d.ai1) d.charts.measure (2 * r + 1)) →
      cbx (iota := Fin d.ai1) A d.charts.measure (2 * r))
    (x : StateD) : StateD :=
  bCa d L A r p hpr hp B (aea d.ale x) x +
    bvV d L A r p hpr hp dQ (aea d.ale x)
theorem v4B (r p : ℕ) (hpr : 2 * p ≤ r)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
    (B : LowD r → InverseD)
    (dQ : (LowD r × a1P (iota := Fin d.ai1) d.charts.measure (2 * r + 1)) →
      cbx (iota := Fin d.ai1) A d.charts.measure (2 * r))
    (x : StateD) :
    imm d L A r p hpr hp B dQ x =
      b6m d r (dSV d.fields A g0 d.charts.measure (2 * r)
        (gCl d.fields A g0 d.charts.measure (2 * r)
            (B (b1N d L r p hpr hp (aea d.ale x)))
            (jJC d L r x) +
          dQ (b1N d L r p hpr hp (aea d.ale x),
            d9Z d L r (aea d.ale x)) +
          byz d A r (d9Z d L r (aea d.ale x)))) := by
  simp only [imm, bCa, bvV, ContinuousLinearMap.comp_apply,
    v3W, map_add]
  abel
theorem v4C (r p : ℕ) (hpr : 2 * p ≤ r)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
    (B : LowD r → InverseD) (hB : Qm ℝ ∞ B) (hB0 : B 0 = 0)
    (dQ : (LowD r × a1P (iota := Fin d.ai1) d.charts.measure (2 * r + 1)) →
      cbx (iota := Fin d.ai1) A d.charts.measure (2 * r))
    (aaV : Qm ℝ ∞ dQ) :
    ∃ rho : ℝ, 0 < rho ∧ ∃ C C0 : NNReal,
      cI4 d.ale rho C C0 (imm d L A r p hpr hp B dQ) :=
  vXP d.ale
    (bCa d L A r p hpr hp B) (bvV d L A r p hpr hp dQ)
    ((o9k d L A r p hpr hp B hB).of_le (by simp)).contDiffAt
    ((o9m d L A r p hpr hp dQ aaV).of_le (by simp)).contDiffAt
    (o9l d L A r p hpr hp B hB0)
def fjC (g : RiemannianMetric n M)
    (h : alv (n := n) (M := M)) (a : A.centers) (ij : Fin n × Fin n) (x : M) : ℝ :=
  (A.aA4 a).residual g0 g x ij.1 ij.2 +
    d9X d.fields d.charts g0 (A.aA4 a) h ij.1 ij.2 x
include d in
theorem o9n (g : RiemannianMetric n M)
    (a : A.centers) (ij : Fin n × Fin n) :
    Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => (A.aA4 a).residual g0 g x ij.1 ij.2) := by
  simpa only [o7b] using
    (fRR (Sum.inl : Fin n → Fin n ⊕ Fin d.ai1) ij.1 ij.2).fjq
      (aYa d.fields (A.aA4 a)) (boT (A.aA4 a) g0 g)
      (gBZ (A.aA4 a) g0 g)
      (gB0 (A.aA4 a) g0 g)
theorem v4D (g : RiemannianMetric n M)
    (h : alv (n := n) (M := M)) (a : A.centers) (ij : Fin n × Fin n) :
    Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fjC d A g h a ij) :=
  (o9n d A g a ij).add
    (o8h d.fields d.charts g0 (A.aA4 a) h ij.1 ij.2)
theorem v4E (g : RiemannianMetric n M)
    (h : alv (n := n) (M := M)) (a : A.centers) (ij : Fin n × Fin n)
    (w : List (Fin d.ai1)) (x : M) :
    aiC d.fields w (fjC d A g h a ij) x =
      aiC d.fields w (fun y => (A.aA4 a).residual g0 g y ij.1 ij.2) x +
        aiC d.fields w
          (d9X d.fields d.charts g0 (A.aA4 a) h ij.1 ij.2) x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    have heq : aiC d.fields w (fjC d A g h a ij) = fun y =>
        aiC d.fields w (fun z => (A.aA4 a).residual g0 g z ij.1 ij.2) y +
          aiC d.fields w
            (d9X d.fields d.charts g0 (A.aA4 a) h ij.1 ij.2) y := funext ih
    rw [doR, heq]
    exact congrArg (fun Q : Qc (𝓡 n) x →L[ℝ] ℝ => Q (d.fields i x))
      (mfderiv_add
        ((cbt d.fields w
          (o9n d A g a ij)).mdifferentiable (by simp) x)
        ((cbt d.fields w
          (o8h d.fields d.charts g0 (A.aA4 a) h ij.1 ij.2)).mdifferentiable
          (by simp) x))
theorem v4F {g : RiemannianMetric n M}
    (D : aO g) (B : aO g0)
    (h : alv (n := n) (M := M))
    (d7 : ∀ (x : M) (v w : Qc (𝓡 n) x),
      g.inner x v w = g0.inner x v w + h x v w) (ab : d.agP) :
    imb d.fields A g0 (fjC d A g h) ab =
      aps d.fields (fjw d.fields d.charts D B h) ab := by
  funext x
  let R := fjw d.fields d.charts D B h
  change (∑ a : A.centers, ∑ ij : Fin n × Fin n,
    doX (A.aA4 a) g0 (A.partition a)
      (d.fields ab.1) (d.fields ab.2) ij.1 ij.2 x * fjC d A g h a ij x) =
        R x (d.fields ab.1 x) (d.fields ab.2 x)
  calc
    _ = ∑ a : A.centers, A.partition a x * R x (d.fields ab.1 x) (d.fields ab.2 x) := by
      apply Finset.sum_congr rfl
      intro a _
      have heq := o7g (A.aA4 a) g0 (A.partition a)
        (subset_tsupport (A.partition a)) (d.fields ab.1) (d.fields ab.2) R
        (fun y i j => fjC d A g h a (i, j) y)
        (fun y hy i j => (v1C d.fields d.charts g0
          (A.aA4 a) d.bXm D B h d7 hy i j).symm) x
      simpa only [Fintype.sum_prod_type] using heq.symm
    _ = _ := by rw [← Finset.sum_mul, A.weight_sum, one_mul]
theorem v4G (r : ℕ)
    (Q : cbx (iota := Fin d.ai1) A d.charts.measure (2 * r))
    {g : RiemannianMetric n M} (D : aO g) (B : aO g0)
    (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qc (𝓡 n) x), h x v w = h x w v)
    (d7 : ∀ (x : M) (v w : Qc (𝓡 n) x),
      g.inner x v w = g0.inner x v w + h x v w)
    (hQ : ∀ a ij w (hw : w.length ≤ 2 * r),
      Q a ij (aui w hw) =ᵐ[d.charts.measure]
        aiC d.fields w (fjC d A g h a ij)) :
    b6m d r (dSV d.fields A g0 d.charts.measure (2 * r) Q) =
      d.jJz (2 * r) D B h hsymm := by
  apply jI8 d r _ (fjw d.fields d.charts D B h)
    (o9o d.fields d.charts D B h hsymm)
  intro ab w hw
  rw [o89]
  have heq := o88 d.fields A g0 d.charts.measure ab w hw
    Q (fjC d A g h) (v4D d A g h) hQ
  rw [v4F d A D B h d7 ab] at heq
  exact heq
include L A in
theorem v4g (r p : ℕ) (hpr : 2 * p ≤ r)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ))) :
    ∃ (Aop : StateD → StateD →L[ℝ] StateD) (b : StateD → StateD),
      Qm ℝ ∞ Aop ∧ Qm ℝ ∞ b ∧ Aop 0 = 0 ∧
      ∃ rho : ℝ, 0 < rho ∧ ∃ C C0 : NNReal,
      cI4 d.ale rho C C0
        (fun x => Aop (aea d.ale x) x +
          b (aea d.ale x)) ∧
      ∀ (g : RiemannianMetric n M) (D : aO g) (B : aO g0)
        (h : alv (n := n) (M := M))
        (hsymm : ∀ (x : M) (v w : Qc (𝓡 n) x), h x v w = h x w v),
        (∀ (x : M) (v w : Qc (𝓡 n) x),
          g.inner x v w = g0.inner x v w + h x v w) →
        ‖d.aqv (2 * r + 1) h hsymm‖ ≤ rho →
        Aop (aea d.ale
            (d.aqv (2 * r + 2) h hsymm))
            (d.aqv (2 * r + 2) h hsymm) +
          b (aea d.ale
            (d.aqv (2 * r + 2) h hsymm)) =
          d.jJz (2 * r) D B h hsymm := by
  obtain ⟨dmX, fLv, fjD, aVs, o9p, v4H⟩ :=
    v3Y d.fields A g0 d.bXm (r + 1)
  obtain ⟨lBY, v4I, dQ, aaV, v4J⟩ :=
    v31 d.fields A g0 d.charts.measure d.bXm
      (2 * r) (r + 1) (by omega)
  obtain ⟨aWb, cOX, C, C0, aPp⟩ :=
    v4C d L A r p hpr hp fjD aVs o9p dQ aaV
  let delta := min dmX lBY
  have hdelta : 0 < delta := lt_min fLv v4I
  have hden : 0 < ‖b1N d L r p hpr hp‖ + 1 := by positivity
  have hbound : 0 < delta / (‖b1N d L r p hpr hp‖ + 1) := div_pos hdelta hden
  let rho := min aWb (delta / (‖b1N d L r p hpr hp‖ + 1)) / 2
  have jD : 0 < rho := half_pos (lt_min cOX hbound)
  have o9q : rho ≤ aWb :=
    (half_le_self (le_of_lt (lt_min cOX hbound))).trans (min_le_left _ _)
  have v4K : rho < delta / (‖b1N d L r p hpr hp‖ + 1) :=
    (half_lt_self (lt_min cOX hbound)).trans_le (min_le_right _ _)
  have v4L (z : StateD) (hz : ‖z‖ ≤ rho) : ‖b1N d L r p hpr hp z‖ < delta := by
    have ad7 := (lt_div_iff₀ hden).mp (hz.trans_lt v4K)
    have hop := (b1N d L r p hpr hp).le_opNorm z
    nlinarith [norm_nonneg z]
  have v4M : cI4 d.ale rho C C0
      (imm d L A r p hpr hp fjD dQ) := by
    intro x y hx hy
    exact aPp x y (hx.trans o9q) (hy.trans o9q)
  refine ⟨bCa d L A r p hpr hp fjD, bvV d L A r p hpr hp dQ,
    o9k d L A r p hpr hp fjD aVs,
    o9m d L A r p hpr hp dQ aaV,
    o9l d L A r p hpr hp fjD o9p,
    rho, jD, C, C0, v4M, ?_⟩
  intro g D B h hsymm d7 cQ
  have hJ : aea d.ale
      (d.aqv (2 * r + 2) h hsymm) =
      d.aqv (2 * r + 1) h hsymm := by
    simpa only [Nat.add_assoc] using
      ili d (2 * r + 1) h hsymm
  change imm d L A r p hpr hp fjD dQ _ = _
  rw [v4B, hJ]
  apply v4G d A r _ D B h hsymm d7
  let q := b1N d L r p hpr hp (d.aqv (2 * r + 1) h hsymm)
  let fSc := d9Z d L r (d.aqv (2 * r + 1) h hsymm)
  let lBZ := jJC d L r (d.aqv (2 * r + 2) h hsymm)
  have hq : ∀ ab w (hw : w.length ≤ r + 1) x,
      q ab (aui w hw) x = aiC d.fields w (a1O d.fields g g0 ab) x := by
    intro ab w hw x
    rw [iml d g h d7 ab]
    exact lBN d L r p hpr hp h hsymm ab w hw x
  have htrace : ∀ ab w (hw : w.length ≤ 2 * r + 1),
      fSc ab (aui w hw) =ᵐ[d.charts.measure]
        aiC d.fields w (a1O d.fields g g0 ab) := by
    intro ab w hw
    rw [iml d g h d7 ab]
    exact lBW d L r h hsymm ab w hw
  have tW : ∀ ab w (hw : w.length ≤ 2 * r + 2),
      lBZ ab (aui w hw) =ᵐ[d.charts.measure]
        aiC d.fields w (a1O d.fields g g0 ab) := by
    intro ab w hw
    rw [iml d g h d7 ab]
    exact v4z d L r h hsymm ab w hw
  have b8V : ‖q‖ < delta := v4L _ cQ
  have v4N := v4H q (b8V.trans_le (min_le_left dmX lBY)) g hq
  have v4O := v4J q (b8V.trans_le (min_le_right dmX lBY)) fSc g hq htrace
  let U := gCl d.fields A g0 d.charts.measure (2 * r) (fjD q) lBZ +
    dQ (q, fSc)
  intro a ij word hw
  have hU := v34 d.fields A g0 d.charts.measure d.bXm
    (fjD q) lBZ (dQ (q, fSc)) g v4N tW v4O a ij word hw
  have v4P := v4A d A r fSc h
    (lBW d L r h hsymm) a ij word hw
  change (U a ij (aui word hw) +
    byz d A r fSc a ij (aui word hw)) =ᵐ[d.charts.measure] _
  filter_upwards [hU, v4P, Lp.coeFn_add (U a ij (aui word hw))
    (byz d A r fSc a ij (aui word hw))] with x hx hcx hadd
  rw [hadd, Pi.add_apply, hx, hcx]
  exact (v4E d A g h a ij word x).symm
end PoincareMT.fRv
end
end
section
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators ENNReal
namespace PoincareMT.gBo
open aw8 byw cgR aUD
  bI6 c1I dCZ
  fRl eRw ik8
  bg2 amv
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
def cgS (dQ : Qf (𝓡 n) (𝓡 n) M M ∞)
    (V : akQ (n := n) (M := M)) : akQ (n := n) (M := M) where
  toFun := dSz.aXk dQ.symm V
  contMDiff_toFun := by
    apply contMDiffOn_univ.mp
    simpa only [preimage_univ] using
      dSz.fRf dQ.symm (U := univ) V.contMDiff.contMDiffOn
theorem gBp (dQ : Qf (𝓡 n) (𝓡 n) M M ∞)
    (V : akQ (n := n) (M := M)) (x : M) :
    cgS dQ V (dQ x) = mfderiv (𝓡 n) (𝓡 n) dQ x (V x) := by
  have hid : ((dQ.symm : M → M) ∘ dQ) = id := funext dQ.symm_apply_apply
  have hcomp : (mfderiv (𝓡 n) (𝓡 n) dQ.symm (dQ x)).comp
      (mfderiv (𝓡 n) (𝓡 n) dQ x) = ContinuousLinearMap.id ℝ _ := by
    rw [← mfderiv_comp x (dQ.symm.mdifferentiable (by simp) (dQ x))
      (dQ.mdifferentiable (by simp) x), hid, mfderiv_id]
  apply (dQ.symm.mfderivToContinuousLinearEquiv (by simp) (dQ x)).injective
  change mfderiv (𝓡 n) (𝓡 n) dQ.symm (dQ x)
      (dSz.aXk dQ.symm V (dQ x)) =
    mfderiv (𝓡 n) (𝓡 n) dQ.symm (dQ x)
      (mfderiv (𝓡 n) (𝓡 n) dQ x (V x))
  rw [dSz.dbZ, dQ.symm_apply_apply]
  exact (congrArg (fun A : E →L[ℝ] E => A (V x)) hcomp).symm
theorem vUm (dQ : Qf (𝓡 n) (𝓡 n) M M ∞)
    (V : akQ (n := n) (M := M)) {f : M → ℝ}
    (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    ae1 V (f ∘ dQ) x =
      ae1 (cgS dQ V) f (dQ x) := by
  change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (f ∘ dQ) x (V x) = _
  rw [mfderiv_comp_apply x (hf.mdifferentiable (by simp) (dQ x))
    (dQ.mdifferentiable (by simp) x), ← gBp]
  rfl
theorem vUn {iota : Type*}
    (dQ : Qf (𝓡 n) (𝓡 n) M M ∞)
    (F : iota → akQ (n := n) (M := M)) (w : List iota)
    {f : M → ℝ} (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    aiC F w (f ∘ dQ) x =
      aiC (fun i => cgS dQ (F i)) w f (dQ x) := by
  have hsmooth : ∀ v : List iota, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (aiC (fun i => cgS dQ (F i)) v f) := by
    intro v
    induction v with
    | nil => exact hf
    | cons i v ih => exact bPK ih (cgS dQ (F i))
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    have heq : aiC F w (f ∘ dQ) =
        aiC (fun j => cgS dQ (F j)) w f ∘ dQ := funext ih
    change ae1 (F i) (aiC F w (f ∘ dQ)) x =
      ae1 (cgS dQ (F i))
        (aiC (fun j => cgS dQ (F j)) w f) (dQ x)
    rw [heq, vUm dQ (F i) (hsmooth w)]
variable [T2Space M] [CompactSpace M] {g0 : RiemannianMetric n M} (d : Data g0)
def db2 (dQ : Qf (𝓡 n) (𝓡 n) M M ∞)
    (i a : Fin d.ai1) (y : M) : ℝ :=
  g0.inner y (d.fields a y) (cgS dQ (d.fields i) y)
theorem gBq (dQ : Qf (𝓡 n) (𝓡 n) M M ∞)
    (i a : Fin d.ai1) :
    Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (db2 d dQ i a) :=
  cmL (cIX g0) (d.fields a) (cgS dQ (d.fields i))
theorem lz0 (dQ : Qf (𝓡 n) (𝓡 n) M M ∞)
    (i : Fin d.ai1) (y : M) :
    cgS dQ (d.fields i) y =
      ∑ a, db2 d dQ i a y • d.fields a y :=
  (d.bXm y (cgS dQ (d.fields i) y)).symm
def o5J (dQ : Qf (𝓡 n) (𝓡 n) M M ∞)
    (h : alv (n := n) (M := M)) (x : M) :
    Qc (𝓡 n) x →L[ℝ] Qc (𝓡 n) x →L[ℝ] ℝ := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := h (dQ x)
  let J : E →L[ℝ] E := mfderiv (𝓡 n) (𝓡 n) dQ x
  exact B.bilinearComp J J
def jHZ (dQ : Qf (𝓡 n) (𝓡 n) M M ∞)
    (h : alv (n := n) (M := M)) (x : M) : Coefficients (Fin d.ai1) :=
  WithLp.toLp 2 (fun ab : d.agP => h (dQ x)
    (cgS dQ (d.fields ab.1) (dQ x))
    (cgS dQ (d.fields ab.2) (dQ x)))
theorem vUo (dQ : Qf (𝓡 n) (𝓡 n) M M ∞)
    (h : alv (n := n) (M := M)) (ab : d.agP) :
    Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => jHZ d dQ h x ab) :=
  (cmL h (cgS dQ (d.fields ab.1))
    (cgS dQ (d.fields ab.2))).comp dQ.contMDiff
def cBi (dQ : Qf (𝓡 n) (𝓡 n) M M ∞)
    (h : alv (n := n) (M := M)) : alv (n := n) (M := M) :=
  fi0 g0 d.fields (jHZ d dQ h) (vUo d dQ h)
theorem vUp (dQ : Qf (𝓡 n) (𝓡 n) M M ∞)
    (h : alv (n := n) (M := M)) (x : M) :
    cBi d dQ h x = o5J dQ h x := by
  letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g0.toRiemannianMetric⟩
  have doP : jHZ d dQ h x =
      encode (fun a => d.fields a x) (o5J dQ h x) := by
    ext ab
    change h (dQ x) (cgS dQ (d.fields ab.1) (dQ x))
        (cgS dQ (d.fields ab.2) (dQ x)) =
      h (dQ x) (mfderiv (𝓡 n) (𝓡 n) dQ x (d.fields ab.1 x))
        (mfderiv (𝓡 n) (𝓡 n) dQ x (d.fields ab.2 x))
    rw [gBp, gBp]
  change decode (fun a => d.fields a x) (jHZ d dQ h x) = _
  rw [doP]
  exact decode_encode (fun a => d.fields a x) (d.bXm x) _
theorem fRm (dQ : Qf (𝓡 n) (𝓡 n) M M ∞)
    (h : alv (n := n) (M := M)) (x : M) (v w : Qc (𝓡 n) x) :
    cBi d dQ h x v w =
      h (dQ x) (mfderiv (𝓡 n) (𝓡 n) dQ x v) (mfderiv (𝓡 n) (𝓡 n) dQ x w) := by
  rw [vUp]
  rfl
theorem lz1 (dQ : Qf (𝓡 n) (𝓡 n) M M ∞)
    (h : alv (n := n) (M := M))
    (hs : ∀ (x : M) (v w : Qc (𝓡 n) x), h x v w = h x w v)
    (x : M) (v w : Qc (𝓡 n) x) :
    cBi d dQ h x v w = cBi d dQ h x w v := by
  rw [fRm, fRm]
  exact hs _ _ _
theorem vUq (h : alv (n := n) (M := M)) :
    cBi d (Diffeomorph.refl (𝓡 n) M ∞) h = h := by
  ext x v w
  rw [fRm]
  simp only [Diffeomorph.coe_refl, mfderiv_id, ContinuousLinearMap.id_apply, id_eq]
def fRn (dQ : Qf (𝓡 n) (𝓡 n) M M ∞)
    (ab cd : d.agP) (y : M) : ℝ :=
  db2 d dQ ab.1 cd.1 y * db2 d dQ ab.2 cd.2 y
theorem jH0 (dQ : Qf (𝓡 n) (𝓡 n) M M ∞)
    (ab cd : d.agP) : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fRn d dQ ab cd) :=
  (gBq d dQ ab.1 cd.1).mul
    (gBq d dQ ab.2 cd.2)
theorem vUr (dQ : Qf (𝓡 n) (𝓡 n) M M ∞)
    (h : alv (n := n) (M := M)) (ab : d.agP) (x : M) :
    aps d.fields (cBi d dQ h) ab x =
      ∑ cd : d.agP, fRn d dQ ab cd (dQ x) *
        aps d.fields h cd (dQ x) := by
  classical
  change cBi d dQ h x (d.fields ab.1 x) (d.fields ab.2 x) = _
  rw [fRm, ← gBp, ← gBp,
    lz0 d dQ ab.1, lz0 d dQ ab.2]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  dsimp only [fRn, aps]
  ring
def eRx (dQ : Qf (𝓡 n) (𝓡 n) M M ∞)
    (ab cd : d.agP) (w : List (Fin d.ai1)) :
    List (baP (n := n) (M := M) (iota := Fin d.ai1)) :=
  d9D d.fields (db2 d dQ)
    (gBq d dQ) (fRn d dQ ab cd)
    (jH0 d dQ ab cd) w
theorem jH1 (dQ : Qf (𝓡 n) (𝓡 n) M M ∞)
    (ab cd : d.agP) (w : List (Fin d.ai1)) :
    ∀ t ∈ eRx d dQ ab cd w, t.word.length ≤ w.length :=
  ik9 d.fields (db2 d dQ)
    (gBq d dQ) (fRn d dQ ab cd)
    (jH0 d dQ ab cd) w
private theorem vUs {iota : Type*} (s : Finset iota)
    (f : iota → M → ℝ) (hf : ∀ i ∈ s, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i)) :
    Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contMDiff_const (c := (0 : ℝ)))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
theorem vUt (dQ : Qf (𝓡 n) (𝓡 n) M M ∞)
    (h : alv (n := n) (M := M)) (ab : d.agP)
    (w : List (Fin d.ai1)) (x : M) :
    aiC d.fields w (aps d.fields (cBi d dQ h) ab) x =
      ∑ cd : d.agP, aUE d.fields (eRx d dQ ab cd w)
        (aps d.fields h cd) (dQ x) := by
  classical
  let f (cd : d.agP) : M → ℝ :=
    fun y => fRn d dQ ab cd y * aps d.fields h cd y
  have hf (cd : d.agP) : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f cd) :=
    (jH0 d dQ ab cd).mul (bC3 d.fields h cd)
  have heq : aps d.fields (cBi d dQ h) ab =
      (fun y => ∑ cd : d.agP, f cd y) ∘ dQ :=
    funext (vUr d dQ h ab)
  rw [heq, vUn dQ d.fields w
      (vUs Finset.univ f (fun cd _ => hf cd)),
    fi3 Finset.univ (fun i => cgS dQ (d.fields i))
      w f (fun cd _ => hf cd)]
  apply Finset.sum_congr rfl
  intro cd _
  exact (jH2 d.fields (db2 d dQ)
    (gBq d dQ) (fun i => cgS dQ (d.fields i))
    (lz0 d dQ) (fRn d dQ ab cd)
    (jH0 d dQ ab cd) w (bC3 d.fields h cd) (dQ x)).symm
variable [Qg M] [Ql M]
def cIY (dQ : Qf (𝓡 n) (𝓡 n) M M ∞)
    (k : ℕ) (ab : d.agP) (w : List (Fin d.ai1)) (hw : w.length ≤ k) :
    bPL d k →L[ℝ] Lp ℝ 2 d.charts.measure :=
  ∑ cd : d.agP,
    (bPM d.charts.measure (eRx d dQ ab cd w)
      (fun t ht => (jH1 d dQ ab cd w t ht).trans hw)).comp
        (ContinuousLinearMap.proj cd)
theorem vUu (dQ : Qf (𝓡 n) (𝓡 n) M M ∞)
    (k : ℕ) (ab : d.agP) (w : List (Fin d.ai1)) (hw : w.length ≤ k)
    (Q : bPL d k) (h : alv (n := n) (M := M))
    (hQ : ∀ cd v (hv : v.length ≤ k), Q cd (aui v hv) =ᵐ[d.charts.measure]
      aiC d.fields v (aps d.fields h cd)) :
    cIY d dQ k ab w hw Q =ᵐ[d.charts.measure]
      fun y => ∑ cd : d.agP, aUE d.fields (eRx d dQ ab cd w)
        (aps d.fields h cd) y := by
  let q (cd : d.agP) : Lp ℝ 2 d.charts.measure :=
    bPM d.charts.measure (eRx d dQ ab cd w)
      (fun t ht => (jH1 d dQ ab cd w t ht).trans hw) (Q cd)
  have hq (cd : d.agP) : q cd =ᵐ[d.charts.measure]
      aUE d.fields (eRx d dQ ab cd w) (aps d.fields h cd) :=
    fi4 d.fields d.charts.measure _ _ (Q cd) _ (hQ cd)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ q, ae_all_iff.mpr hq]
    with x hsum bFe
  simp only [cIY, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  change (∑ cd : d.agP, q cd) x = _
  rw [hsum]
  simp only [bFe]
section Dominated
variable (dQ : Qf (𝓡 n) (𝓡 n) M M ∞) {C : ℝ≥0∞}
  (hC : C ≠ ⊤) (hdom : d.charts.measure.map dQ ≤ C • d.charts.measure)
def fi5 (k : ℕ) : bPL d k →L[ℝ] bPL d k :=
  ContinuousLinearMap.pi (fun ab => ContinuousLinearMap.pi (fun w =>
    (b98 dQ dQ.continuous.measurable.aemeasurable hC hdom).comp
      (cIY d dQ k ab (List.ofFn w.2)
        (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ w.1.isLt))))
theorem vUv (k : ℕ) (Q : bPL d k)
    (h : alv (n := n) (M := M))
    (hQ : ∀ cd v (hv : v.length ≤ k), Q cd (aui v hv) =ᵐ[d.charts.measure]
      aiC d.fields v (aps d.fields h cd))
    (ab : d.agP) (w : List (Fin d.ai1)) (hw : w.length ≤ k) :
    fi5 d dQ hC hdom k Q ab (aui w hw) =ᵐ[d.charts.measure]
      aiC d.fields w (aps d.fields (cBi d dQ h) ab) := by
  have heq := vUu d dQ k ab w hw Q h hQ
  have hcomp := ae_of_ae_map dQ.continuous.measurable.aemeasurable
    (ae_mono hdom (Measure.ae_smul_measure heq C))
  have hp := c9E dQ dQ.continuous.measurable.aemeasurable hC hdom
    (cIY d dQ k ab w hw Q)
  change b98 dQ dQ.continuous.measurable.aemeasurable hC hdom
      (cIY d dQ k ab (List.ofFn (aui w hw).2) _ Q) =ᵐ[_] _
  simp only [cgT]
  filter_upwards [hp, hcomp] with x hx hc
  exact hx.trans (hc.trans (vUt d dQ h ab w x).symm)
theorem vUw (k : ℕ) (h : alv (n := n) (M := M)) :
    fi5 d dQ hC hdom k (dSE d k h) =
      dSE d k (cBi d dQ h) := by
  funext ab w
  apply Lp.ext
  have hw : (List.ofFn w.2).length ≤ k := by
    simpa only [List.length_ofFn] using Nat.le_of_lt_succ w.1.isLt
  have ha := vUv d dQ hC hdom k (dSE d k h) h
    (lz2 d k h) ab (List.ofFn w.2) hw
  have hb := lz2 d k (cBi d dQ h) ab (List.ofFn w.2) hw
  have hi : aui (List.ofFn w.2) hw = w := by
    rcases w with ⟨⟨j, hj⟩, w⟩
    simp [aui]
    apply (Fin.heq_fun_iff (List.length_ofFn (f := w))).mpr
    intro i
    exact List.get_ofFn w i
  rw [hi] at ha hb
  exact ha.trans hb.symm
variable (L : aXl d.charts)
def aTA (r : ℕ) : State d.awV →L[ℝ] State d.awV :=
  (b6m d r).comp ((fi5 d dQ hC hdom (2 * r)).comp
    (d9E d L (2 * r) (2 * r) le_rfl))
theorem gBr (r : ℕ)
    (h : alv (n := n) (M := M))
    (hs : ∀ (x : M) (v w : Qc (𝓡 n) x), h x v w = h x w v) :
    aTA d dQ hC hdom L r (d.aqv (2 * r) h hs) =
      d.aqv (2 * r) (cBi d dQ h)
        (lz1 d dQ h hs) := by
  change b6m d r (fi5 d dQ hC hdom (2 * r)
    (d9E d L (2 * r) (2 * r) le_rfl
      (d.aqv (2 * r) h hs))) = _
  rw [vUx, vUw,
    lz3]
end Dominated
theorem ila (k l : ℕ)
    (h : alv (n := n) (M := M))
    (hs : ∀ (x : M) (v w : Qc (𝓡 n) x), h x v w = h x w v) :
    aIe d.ale l (d.aqv (k + l) h hs) =
      d.aqv k h hs := by
  apply fRo d.ale k
  calc
    _ = aIe d.ale (k + l)
        (d.aqv (k + l) h hs) := by
      rw [ilb]
      rfl
    _ = d.bfT.repr (d.aZS h hs) :=
      fi6 d.ale (k + l) _ _
    _ = _ := (fi6 d.ale k _ _).symm
theorem vUy (L : aXl d.charts) (r : ℕ)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hdom : d.charts.measure.map (Diffeomorph.refl (𝓡 n) M ∞) ≤ C • d.charts.measure)
    (z : State d.awV) :
    aTA d (Diffeomorph.refl (𝓡 n) M ∞) hC hdom L r z = z := by
  obtain ⟨h, hs, hlim⟩ := fRp d L r z
  have hout := ((aTA d (Diffeomorph.refl (𝓡 n) M ∞) hC hdom L r).continuous.tendsto _).comp hlim
  have hid (j : ℕ) : aTA d (Diffeomorph.refl (𝓡 n) M ∞) hC hdom L r
      (d.aqv (2 * r) (h j) (hs j)) =
        d.aqv (2 * r) (h j) (hs j) := by
    rw [gBr]
    simp only [vUq]
  exact tendsto_nhds_unique (by simpa only [Function.comp_def, hid] using hout) hlim
theorem o5K (L : aXl d.charts)
    (dQ : Qf (𝓡 n) (𝓡 n) M M ∞) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hdom : d.charts.measure.map dQ ≤ C • d.charts.measure)
    (r : ℕ) (z : State d.awV) :
    aTA d dQ hC hdom L r (aIe d.ale 2 z) =
      aIe d.ale 2 (aTA d dQ hC hdom L (r + 1) z) := by
  obtain ⟨h, hs, hlim⟩ := fRp d L (r + 1) z
  have oW : 2 * (r + 1) = 2 * r + 2 := by omega
  have hsmooth (j : ℕ) :
      aTA d dQ hC hdom L r (aIe d.ale 2
        (d.aqv (2 * (r + 1)) (h j) (hs j))) =
      aIe d.ale 2 (aTA d dQ hC hdom L (r + 1)
        (d.aqv (2 * (r + 1)) (h j) (hs j))) := by
    rw [gBr, oW,
      ila, ila,
      gBr]
  have hleft := ((aTA d dQ hC hdom L r).continuous.tendsto _).comp
    (((aIe d.ale 2).continuous.tendsto _).comp hlim)
  have hright := ((aIe d.ale 2).continuous.tendsto _).comp
    (((aTA d dQ hC hdom L (r + 1)).continuous.tendsto _).comp hlim)
  exact tendsto_nhds_unique (by simpa only [Function.comp_def, hsmooth] using hleft) hright
section vUz
variable (L : aXl d.charts)
def fRq (a : L.patches) : Set M :=
  {x | L.aOp a / 2 ≤ d.charts.weight a.val.1 x}
theorem o5L (a : L.patches) : Qh (fRq d L a) :=
  (isClosed_le continuous_const (d.charts.weight a.val.1).continuous).isCompact
theorem o5M (a : L.patches) :
    fRq d L a ⊆ (L.chart a).source := by
  intro x hx
  have hpos : 0 < d.charts.weight a.val.1 x :=
    (div_pos (L.doQ a) (by norm_num : (0 : ℝ) < 2)).trans_le hx
  exact d.charts.cR6 a.val.1
    (subset_tsupport (d.charts.weight a.val.1) hpos.ne')
theorem vUA (a : L.patches) {S : Set M}
    (hS : Qv S) (hSK : S ⊆ tsupport (L.weight a)) :
    volume (L.chart a '' S) ≤
      (ENNReal.ofReal (L.aOp a))⁻¹ * d.charts.measure S := by
  have hA := (L.aKS a).measurableSet
  have hmeas : AEMeasurable (L.chart a).symm (volume.restrict (L.region a)) :=
    ((L.chart a).symm.continuousOn.mono (L.db3 a)).aemeasurable hA
  have hdom := k33
    (ne_of_gt (ENNReal.ofReal_pos.mpr (L.doQ a))) ENNReal.ofReal_ne_top
    (L.d9F a)
  have hbound := (Measure.le_iff.mp hdom) S hS
  rw [Measure.map_apply_of_aemeasurable hmeas hS, Measure.restrict_apply' hA,
    Measure.smul_apply, smul_eq_mul] at hbound
  have hset : (L.chart a).symm ⁻¹' S ∩ L.region a = L.chart a '' S := by
    ext z
    constructor
    · rintro ⟨hzS, hzA⟩
      exact ⟨(L.chart a).symm z, hzS, (L.chart a).right_inv (L.db3 a hzA)⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, L.ilc a ⟨x, hSK hx, rfl⟩⟩
      change (L.chart a).symm (L.chart a x) ∈ S
      rwa [(L.chart a).left_inv (L.bvT a (hSK hx))]
  rwa [hset] at hbound
theorem vUB (x : M) : ∃ a : L.patches, x ∈ tsupport (L.weight a) := by
  classical
  by_contra h
  have hz : ∀ a : L.patches, L.weight a x = 0 := by
    intro a
    by_contra ha
    exact h ⟨a, subset_tsupport (L.weight a) ha⟩
  have hsum := L.weight_sum x
  simp only [hz, Finset.sum_const_zero] at hsum
  exact zero_ne_one hsum
variable {P : Type*} [Qw P] [NormedSpace ℝ P]
  (dQ : P → Qf (𝓡 n) (𝓡 n) M M ∞)
def d9G (a : L.patches) (q : P × E) : E :=
  L.chart a ((dQ q.1).symm ((L.chart a).symm q.2))
theorem vUC
    (hzero : dQ 0 = Diffeomorph.refl (𝓡 n) M ∞)
    (hsmooth : ∀ x : M, Qt (𝓘(ℝ, P).prod (𝓡 n)) (𝓡 n) ∞
      (fun q : P × M => (dQ q.1).symm q.2) (0, x))
    (a : L.patches) {z : E} (hz : z ∈ (L.chart a).target) :
    Qz ℝ ∞ (d9G d L dQ a) (0, z) := by
  have hi : Qt 𝓘(ℝ, E) (𝓡 n) ∞ (L.chart a).symm z :=
    (contMDiffOn_chart_symm (I := 𝓡 n) (x := a.val.1.val)).contMDiffAt
      ((L.chart a).open_target.mem_nhds hz)
  have hsrc : (dQ 0).symm ((L.chart a).symm z) ∈ (L.chart a).source := by
    simpa only [hzero, Diffeomorph.symm_refl, Diffeomorph.coe_refl, id_eq] using
      (L.chart a).map_target hz
  have ho : Qt (𝓡 n) 𝓘(ℝ, E) ∞ (L.chart a)
      ((dQ 0).symm ((L.chart a).symm z)) :=
    (contMDiffOn_chart (I := 𝓡 n) (x := a.val.1.val)).contMDiffAt
      ((L.chart a).open_source.mem_nhds hsrc)
  have hm := (hsmooth ((L.chart a).symm z)).comp (0, z)
    (contMDiffAt_fst.prodMk (hi.comp (0, z) contMDiffAt_snd))
  have h := ho.comp (0, z) hm
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h.contDiffAt
theorem vUD
    (hzero : dQ 0 = Diffeomorph.refl (𝓡 n) M ∞)
    (a : L.patches) {z : E} (hz : z ∈ (L.chart a).target) :
    fderiv ℝ (fun y => d9G d L dQ a (0, y)) z =
      ContinuousLinearMap.id ℝ E := by
  have heq : (fun y => d9G d L dQ a (0, y)) =ᶠ[𝓝 z] id := by
    filter_upwards [(L.chart a).open_target.mem_nhds hz] with y hy
    simp only [d9G, hzero, Diffeomorph.symm_refl,
      Diffeomorph.coe_refl, id_eq, (L.chart a).right_inv hy]
  exact ((hasFDerivAt_id z).congr_of_eventuallyEq heq).fderiv
theorem vUE
    (hzero : dQ 0 = Diffeomorph.refl (𝓡 n) M ∞)
    (hsmooth : ∀ x : M, Qt (𝓘(ℝ, P).prod (𝓡 n)) (𝓡 n) ∞
      (fun q : P × M => (dQ q.1).symm q.2) (0, x)) (a : L.patches) :
    ∀ᶠ p in 𝓝 (0 : P), ∀ A : Set E, Qv A → A ⊆ L.gBs a →
      volume ((fun z => d9G d L dQ a (p, z)) '' A) ≤
        ENNReal.ofReal 2 * volume A := by
  let H := d9G d L dQ a
  let D (q : P × E) : E →L[ℝ] E :=
    (fderiv ℝ H q).comp (ContinuousLinearMap.inr ℝ P E)
  have hloc (z : E) (hz : z ∈ L.gBs a) :
      ∀ᶠ q in 𝓝 ((0 : P), z), Qr ℝ H q ∧ |(D q).det| < 2 := by
    have hzt := L.db3 a (L.ilc a hz)
    have hH := vUC d L dQ hzero hsmooth a hzt
    have hder : fderiv ℝ (fun y => H (0, y)) z = D (0, z) :=
      ((hH.differentiableAt (by simp)).hasFDerivAt.comp z
        (hasFDerivAt_prodMk_right (0 : P) z)).fderiv
    have hD : D (0, z) = ContinuousLinearMap.id ℝ E :=
      hder.symm.trans (vUD d L dQ hzero a hzt)
    have hc : ContinuousAt (fun q => |(D q).det|) (0, z) :=
      (ContinuousLinearMap.continuous_det.continuousAt.comp
        ((hH.continuousAt_fderiv (by simp)).clm_comp continuousAt_const)).abs
    have hlt : |(D (0, z)).det| < 2 := by
      rw [hD]
      change |LinearMap.det (LinearMap.id : E →ₗ[ℝ] E)| < 2
      rw [LinearMap.det_id]
      norm_num
    have hH1 : ContDiffAt ℝ 1 H (0, z) := hH.of_le (by simp)
    filter_upwards [hH1.eventually (by norm_num), hc (Iio_mem_nhds hlt)] with q hq vUF
    exact ⟨hq.differentiableAt (by norm_num), vUF⟩
  filter_upwards [(L.o5N a).eventually_forall_of_forall_eventually
    (P := fun p z => Qr ℝ H (p, z) ∧ |(D (p, z)).det| < 2) hloc]
    with p hp
  intro A hA hAK
  calc
    _ ≤ ∫⁻ z in A, ENNReal.ofReal |(D (p, z)).det| := by
      apply addHaar_image_le_lintegral_abs_det_fderiv volume hA
      intro z hz
      exact ((hp z (hAK hz)).1.hasFDerivAt.comp z
        (hasFDerivAt_prodMk_right p z)).hasFDerivWithinAt
    _ ≤ ∫⁻ _z in A, ENNReal.ofReal 2 := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hA] with z hz
      exact ENNReal.ofReal_le_ofReal (hp z (hAK hz)).2.le
    _ = _ := by simp
theorem vUG
    (hzero : dQ 0 = Diffeomorph.refl (𝓡 n) M ∞)
    (hsmooth : ∀ x : M, Qt (𝓘(ℝ, P).prod (𝓡 n)) (𝓡 n) ∞
      (fun q : P × M => (dQ q.1).symm q.2) (0, x)) (a : L.patches) :
    ∀ᶠ p in 𝓝 (0 : P), MapsTo (dQ p).symm (tsupport (L.weight a)) (fRq d L a) := by
  apply (isClosed_tsupport (L.weight a)).isCompact.eventually_forall_of_forall_eventually
  intro x hx
  have hc : ContinuousAt (fun q : P × M => d.charts.weight a.val.1 ((dQ q.1).symm q.2))
      (0, x) := (d.charts.weight a.val.1).continuous.continuousAt.comp (hsmooth x).continuousAt
  have hxpos : L.aOp a < d.charts.weight a.val.1 x := (L.support_subset a hx).2
  have hlt : L.aOp a / 2 < d.charts.weight a.val.1 ((dQ 0).symm x) := by
    simp only [hzero, Diffeomorph.symm_refl, Diffeomorph.coe_refl, id_eq]
    linarith [L.doQ a]
  filter_upwards [hc (Ioi_mem_nhds hlt)] with q hq
  change L.aOp a / 2 < d.charts.weight a.val.1 ((dQ q.1).symm q.2) at hq
  exact hq.le
include L in
theorem vUH
    (hzero : dQ 0 = Diffeomorph.refl (𝓡 n) M ∞)
    (hsmooth : ∀ x : M, Qt (𝓘(ℝ, P).prod (𝓡 n)) (𝓡 n) ∞
      (fun q : P × M => (dQ q.1).symm q.2) (0, x)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ N : Set P, N ∈ 𝓝 0 ∧
      ∀ p ∈ N, d.charts.measure.map (dQ p) ≤ C • d.charts.measure := by
  classical
  choose A hA j4 using fun a : L.patches =>
    d.charts.fRr a.val.1.val
      (o5L d L a) (o5M d L a)
  let C : ℝ≥0∞ := ∑ a : L.patches,
    A a * ENNReal.ofReal 2 * (ENNReal.ofReal (L.aOp a))⁻¹
  have hC : C ≠ ⊤ := by
    apply ENNReal.sum_ne_top.mpr
    intro a _
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (hA a) ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr (L.doQ a))))
  have ae3 : ∀ᶠ p in 𝓝 (0 : P), ∀ a : L.patches,
      MapsTo (dQ p).symm (tsupport (L.weight a)) (fRq d L a) ∧
      ∀ S : Set E, Qv S → S ⊆ L.gBs a →
        volume ((fun z => d9G d L dQ a (p, z)) '' S) ≤
          ENNReal.ofReal 2 * volume S := by
    apply Filter.eventually_all.mpr
    intro a
    exact (vUG d L dQ hzero hsmooth a).and
      (vUE d L dQ hzero hsmooth a)
  refine ⟨C, hC, {p | ∀ a : L.patches,
      MapsTo (dQ p).symm (tsupport (L.weight a)) (fRq d L a) ∧
      ∀ S : Set E, Qv S → S ⊆ L.gBs a →
        volume ((fun z => d9G d L dQ a (p, z)) '' S) ≤
          ENNReal.ofReal 2 * volume S}, ae3, ?_⟩
  intro p hp
  apply Measure.le_iff.mpr
  intro S hS
  let T (a : L.patches) : Set M := (dQ p).symm '' (S ∩ tsupport (L.weight a))
  have hT (a : L.patches) : Qv (T a) :=
    (dQ p).symm.toHomeomorph.measurableEmbedding.measurableSet_image.mpr
      (hS.inter (isClosed_tsupport (L.weight a)).measurableSet)
  have hTJ (a : L.patches) : T a ⊆ fRq d L a := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hp a).1 hx.2
  have hlocal (a : L.patches) : d.charts.measure (T a) ≤
      (A a * ENNReal.ofReal 2 * (ENNReal.ofReal (L.aOp a))⁻¹) *
        d.charts.measure S := by
    have hu := (Measure.le_iff.mp (j4 a)) (T a) (hT a)
    rw [Measure.restrict_apply (hT a), inter_eq_left.mpr (hTJ a),
      Measure.smul_apply, smul_eq_mul] at hu
    change d.charts.measure (T a) ≤
      A a * db4 (L.chart a) (fRq d L a) (T a) at hu
    rw [lz4 (L.chart a) (o5L d L a).measurableSet
        (o5M d L a) (hT a), inter_eq_left.mpr (hTJ a)] at hu
    have himage : L.chart a '' T a =
        (fun z => d9G d L dQ a (p, z)) ''
          (L.chart a '' (S ∩ tsupport (L.weight a))) := by
      ext z
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨L.chart a x, ⟨x, hx, rfl⟩, ?_⟩
        simp only [d9G,
          (L.chart a).left_inv (L.bvT a hx.2)]
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨(dQ p).symm x, ⟨x, hx, rfl⟩, ?_⟩
        simp only [d9G,
          (L.chart a).left_inv (L.bvT a hx.2)]
    have hv := (hp a).2 (L.chart a '' (S ∩ tsupport (L.weight a)))
      (ild (L.chart a)
        (hS.inter (isClosed_tsupport (L.weight a)).measurableSet)
        (inter_subset_right.trans (L.bvT a)))
      (image_mono inter_subset_right)
    have jG := vUA d L a
      (hS.inter (isClosed_tsupport (L.weight a)).measurableSet) inter_subset_right
    calc
      _ ≤ A a * volume (L.chart a '' T a) := hu
      _ ≤ A a * (ENNReal.ofReal 2 * volume (L.chart a '' (S ∩ tsupport (L.weight a)))) := by
        rw [himage]
        exact mul_le_mul_right hv (A a)
      _ ≤ A a * (ENNReal.ofReal 2 *
          ((ENNReal.ofReal (L.aOp a))⁻¹ * d.charts.measure S)) := by
        apply mul_le_mul_right
        apply mul_le_mul_right
        exact jG.trans (mul_le_mul_right (measure_mono inter_subset_left) _)
      _ = _ := by ac_rfl
  have hcover : (dQ p) ⁻¹' S ⊆ ⋃ a : L.patches, T a := by
    intro x hx
    obtain ⟨a, ha⟩ := vUB d L (dQ p x)
    exact mem_iUnion.mpr ⟨a, dQ p x, ⟨hx, ha⟩, (dQ p).symm_apply_apply x⟩
  rw [Measure.map_apply (dQ p).continuous.measurable hS, Measure.smul_apply, smul_eq_mul]
  calc
    _ ≤ d.charts.measure (⋃ a : L.patches, T a) := measure_mono hcover
    _ ≤ ∑ a : L.patches, d.charts.measure (T a) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ a : L.patches,
        (A a * ENNReal.ofReal 2 * (ENNReal.ofReal (L.aOp a))⁻¹) *
          d.charts.measure S := Finset.sum_le_sum (fun a _ => hlocal a)
    _ = C * d.charts.measure S := by rw [← Finset.sum_mul]
end vUz
section vUI
variable {X : Type*} [Qb X]
  (dQ : X → Qf (𝓡 n) (𝓡 n) M M ∞)
  {C : ℝ≥0∞} (hC : C ≠ ⊤)
  (hdom : ∀ p, d.charts.measure.map (dQ p) ≤ C • d.charts.measure)
theorem vUJ
    (aaV : Qu (fun q : X × M => dQ q.1 q.2)) :
    Qu (fun q : X × Lp ℝ 2 d.charts.measure =>
      b98 (dQ q.1) (dQ q.1).continuous.measurable.aemeasurable
        hC (hdom q.1) q.2) := by
  letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  letI : d.charts.measure.WeaklyRegular := inferInstance
  let K : NNReal := ⟨C.toReal ^ (1 / (2 : ℝ≥0∞)).toReal,
    Real.rpow_nonneg ENNReal.toReal_nonneg _⟩
  apply continuous_prod_of_dense_continuous_lipschitzWith' _ K
    (ContinuousMap.toLp_denseRange (p := (2 : ENNReal)) ℝ d.charts.measure ℝ (by simp))
  · intro p
    exact ContinuousLinearMap.lipschitzWith_of_opNorm_le (K := K)
      (vUK («E» := ℝ) (dQ p)
        (dQ p).continuous.measurable.aemeasurable hC (hdom p))
  · rintro _ ⟨f, rfl⟩
    let family (p : X) : C(M, ℝ) :=
      ⟨fun x => f (dQ p x), f.continuous.comp (dQ p).continuous⟩
    have acg : Qu family :=
      ContinuousMap.continuous_of_continuous_uncurry family (f.continuous.comp aaV)
    have heq (p : X) : b98 (dQ p)
        (dQ p).continuous.measurable.aemeasurable hC (hdom p)
          (ContinuousMap.toLp 2 d.charts.measure ℝ f) =
        ContinuousMap.toLp 2 d.charts.measure ℝ (family p) := by
      apply Lp.ext
      have hp := c9E (dQ p)
        (dQ p).continuous.measurable.aemeasurable hC (hdom p)
        (ContinuousMap.toLp 2 d.charts.measure ℝ f)
      have hf := ae_of_ae_map (dQ p).continuous.measurable.aemeasurable
        (ae_mono (hdom p) (Measure.ae_smul_measure
          (ContinuousMap.coeFn_toLp (p := (2 : ENNReal)) (𝕜 := ℝ) d.charts.measure f) C))
      filter_upwards [hp, hf,
        ContinuousMap.coeFn_toLp (p := (2 : ENNReal)) (𝕜 := ℝ) d.charts.measure (family p)]
        with x hx hfx vUL
      exact hx.trans (hfx.trans vUL.symm)
    simpa only [Function.comp_def, heq] using
      (ContinuousMap.toLp 2 d.charts.measure ℝ).continuous.comp acg
end vUI
end PoincareMT.gBo
end
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.oz
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  [Qg M] [Ql M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M]
theorem zab (K : oz 2 M)
    (p : M) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ tau : ℝ, 0 < tau → tau ≤ B →
      aat K.flow 0 p p tau ≤ C * tau / 2 := by
  have hR : Qn (fun s => (K.flow.connection (-s)).aF p)
      (Icc 0 B) :=
    (K.flow.evc p).comp
      continuous_neg.continuousOn (fun _ hs => neg_nonpos.mpr hs.1)
  obtain ⟨A, hA⟩ := isCompact_Icc.bddAbove_image hR
  refine ⟨max A 0, le_max_right _ _, ?_⟩
  intro tau kB ffj
  apply K.qgE p kB (le_max_right A 0)
  intro s hs
  exact (hA (mem_image_of_mem _ ⟨hs.1, hs.2.trans ffj⟩)).trans (le_max_left A 0)
theorem mjY (K : oz 2 M)
    (p : M) (B : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ tau : ℝ, 0 < tau → tau ≤ B →
      aat K.flow 0 p p tau ≤ L := by
  obtain ⟨C, hC, hbound⟩ := K.zab p B
  refine ⟨C * max B 0 / 2, by positivity, ?_⟩
  intro tau kB ffj
  apply (hbound tau kB ffj).trans
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ffj.trans (le_max_left _ _)) hC) (by norm_num)
theorem y9X (K : oz 2 M)
    (p : M) (B A : ℝ) :
    ∃ S : Set M, Qh S ∧ ∀ tau : ℝ, 0 < tau → tau ≤ B →
      {q | aat K.flow 0 p q tau ≤ A} ⊆ S := by
  let R := Real.sqrt (4 * max B 0 * max A 0)
  refine ⟨{q | (K.flow.metric 0).edist p q ≤ ENNReal.ofReal R},
    (K.flow.metric 0).aEl (K.complete 0 le_rfl) p R, ?_⟩
  intro tau kB ffj q hq
  have hq' : aat K.flow 0 p q tau ≤ max A 0 :=
    hq.trans (le_max_left _ _)
  change (K.flow.metric 0).edist p q ≤ ENNReal.ofReal R
  apply le_trans (K.zac p kB (max A 0) hq')
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ffj.trans (le_max_left _ _)) (by norm_num))
    (le_max_right _ _)
theorem mlW (K : oz 2 M)
    {B : ℝ} (hB : 0 < B) :
    Qn (fun z : ℝ × M => (K.flow.connection z.1).aF z.2)
      (Icc (-B) 0 ×ˢ univ) := by
  have hab : -B < 0 := neg_lt_zero.mpr hB
  let F := Poincare.Geometry.bY.ad8.asr K.flow
    (show Icc (-B) 0 ⊆ Iic 0 from fun _ ht => ht.2) ordConnected_Icc
    ⟨-B, ⟨le_rfl, hab.le⟩, 0, ⟨hab.le, le_rfl⟩, hab.ne⟩
  exact (F.j3t hab).continuousOn
set_option backward.isDefEq.respectTransparency true in
theorem y9Y (K : oz 2 M)
    {S : Set M} (hS : Qh S) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (-B) 0, ∀ q ∈ S,
      |(K.flow.connection t).iQ q| ≤ C := by
  have hR : Qn (fun z : ℝ × M => |(K.flow.connection z.1).aF z.2|)
      (Icc (-B) 0 ×ˢ S) :=
    (K.mlW hB).abs.mono
      (prod_mono Subset.rfl (subset_univ S))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hS).bddAbove_image hR
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro t ht q hq
  have hnorm : |(K.flow.connection t).iQ q| =
      |(K.flow.connection t).aF q| :=
    (congrArg abs ((K.flow.connection t).hn5 q)).trans
      (abs_abs _)
  have hscalar : |(K.flow.connection t).aF q| ≤ C :=
    hC ⟨(t, q), ⟨ht, hq⟩, rfl⟩
  exact hnorm.le.trans (hscalar.trans (le_max_left C 0))
theorem eed (K : oz 2 M)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (S : Set M) :
    Qn (fun z : ℝ × M =>
      2 * z.1 ^ 2 * (K.flow.connection (0 - z.1 ^ 2)).aF z.2)
      (Icc a b ×ˢ S) := by
  have hB : 0 < b ^ 2 + 1 := by positivity
  have u7 : Qu (fun z : ℝ × M => (0 - z.1 ^ 2, z.2)) :=
    (continuous_const.sub (continuous_fst.pow 2)).prodMk continuous_snd
  have hscalar := (K.mlW hB).comp
    u7.continuousOn (show MapsTo (fun z : ℝ × M => (0 - z.1 ^ 2, z.2))
      (Icc a b ×ˢ S) (Icc (-(b ^ 2 + 1)) 0 ×ˢ univ) from by
        intro z hz
        have hsq := (sq_le_sq₀ (ha.trans hz.1.1) (ha.trans hab)).mpr hz.1.2
        exact ⟨⟨by linarith, by nlinarith [sq_nonneg z.1]⟩, mem_univ _⟩)
  exact (continuous_const.mul (continuous_fst.pow 2)).continuousOn.mul hscalar
end PoincareMT.oz
end
section
open Set MeasureTheory
open Filter
open scoped Manifold ContDiff Bundle intervalIntegral Topology BoundedContinuousFunction
universe u
namespace PoincareMT.aaE
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
noncomputable def apu (g : RiemannianMetric n M)
    (γ : ℝ → M) (s : ℝ) : ℝ :=
  g.inner (γ s) (jV (n := n) γ s) (jV (n := n) γ s)
theorem bX3 (g : RiemannianMetric n M)
    (γ : ℝ → M) (s : ℝ) : 0 ≤ apu g γ s := by
  by_cases hv : jV (n := n) γ s = 0
  · simp [apu, hv]
  · exact (g.pos (γ s) _ hv).le
theorem drd {γ : ℝ → M} {I : Set ℝ}
    (g : RiemannianMetric n M) (hI : IsOpen I)
    (hγ : Qj (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ I) :
    Qn (apu g γ) I := by
  have h := (g.qgB hI hγ).pow 2
  apply h.congr
  intro s _
  exact (Real.sq_sqrt (bX3 g γ s)).symm
omit [Qe (𝓡 n) ∞ M] in
theorem edJ {γ : ℝ → M} {s : ℝ}
    (hγ : MDifferentiableAt (𝓘(ℝ, ℝ)) (𝓡 n) γ (s ^ 2)) :
    jV (n := n) (fun r ↦ γ (r ^ 2)) s =
      (2 * s) • jV (n := n) γ (s ^ 2) := by
  have hsq : Qy (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have mhH : mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ))
      (fun r : ℝ ↦ r ^ 2) s 1 = 2 * s := by
    have hm := hsq.hasFDerivAt.hasMFDerivAt.mfderiv
    have hv := congrArg (fun L : Qc (𝓘(ℝ, ℝ)) s →L[ℝ]
        Qc (𝓘(ℝ, ℝ)) (s ^ 2) ↦ L 1) hm
    change (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) (fun r : ℝ ↦ r ^ 2) s) (1 : ℝ) =
      (ContinuousLinearMap.toSpanSingleton ℝ (2 * s)) (1 : ℝ) at hv
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hv
  change (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (γ ∘ fun r : ℝ ↦ r ^ 2) s) 1 = _
  have hchain := mfderiv_comp_apply s (f := fun r : ℝ ↦ r ^ 2) (g := γ)
    hγ hsq.differentiableAt.mdifferentiableAt (1 : Qc (𝓘(ℝ, ℝ)) s)
  have anc : mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ))
      (fun r : ℝ ↦ r ^ 2) s 1 =
      (2 * s) • (1 : Qc (𝓘(ℝ, ℝ)) s) := by
    rw [mhH]
    simp
  rw [anc, map_smul] at hchain
  simpa only [jV, Function.comp_apply] using hchain
private theorem qgC {J : Set ℝ} {F : bY n M J}
    {T τ : ℝ} (p : adA F T 0 τ)
    (g : RiemannianMetric n M) {s : ℝ} (hs : s ∈ Ioo 0 (Real.sqrt τ)) :
    apu g (fun r ↦ p.curve (r ^ 2)) s =
      2 * ((Real.sqrt (s ^ 2) * apu g p.curve (s ^ 2)) * (2 * s)) := by
  have hτ : s ^ 2 ∈ Ioo 0 τ :=
    ⟨sq_pos_of_pos hs.1, (Real.lt_sqrt hs.1.le).mp hs.2⟩
  have hγ := (p.regular _ hτ).contMDiffAt (isOpen_Ioo.mem_nhds hτ)
  have hv := edJ (hγ.mdifferentiableAt one_ne_zero)
  unfold apu
  rw [hv, Real.sqrt_sq hs.1.le]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring
theorem f1j {J : Set ℝ} {F : bY n M J}
    {T τ : ℝ} (p : adA F T 0 τ) (g : RiemannianMetric n M)
    (hW : Qo (fun s ↦ Real.sqrt s * apu g p.curve s)
      volume 0 τ) :
    Qo (apu g (fun r ↦ p.curve (r ^ 2)))
      volume 0 (Real.sqrt τ) ∧
    (∫ s in 0..Real.sqrt τ, apu g (fun r ↦ p.curve (r ^ 2)) s) =
      2 * ∫ s in 0..τ, Real.sqrt s * apu g p.curve s := by
  let W := fun s ↦ Real.sqrt s * apu g p.curve s
  have hderiv (s : ℝ) : Qy (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have hnonneg : ∀ s ∈ uIoo 0 (Real.sqrt τ), 0 ≤ 2 * s := by
    intro s hs
    rw [uIoo_of_le (Real.sqrt_nonneg τ)] at hs
    exact mul_nonneg (by norm_num) hs.1.le
  have adx : Qo (fun s ↦ W (s ^ 2) * (2 * s))
      volume 0 (Real.sqrt τ) := by
    apply (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
      (f := fun s : ℝ ↦ s ^ 2) (f' := fun s ↦ 2 * s) (g := W)
      (continuous_id.pow 2).continuousOn (fun s _ ↦ hderiv s) hnonneg).mpr
    simpa only [zero_pow two_ne_zero, Real.sq_sqrt p.ordered.le] using hW
  have aro : (∫ s in 0..Real.sqrt τ, W (s ^ 2) * (2 * s)) =
      ∫ s in 0..τ, W s := by
    have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := fun s : ℝ ↦ s ^ 2) (f' := fun s ↦ 2 * s) (g := W)
      (continuous_id.pow 2).continuousOn (fun s _ ↦ hderiv s) hnonneg
    simpa only [Function.comp_apply, zero_pow two_ne_zero, Real.sq_sqrt p.ordered.le] using h
  constructor
  · apply (adx.const_mul 2).congr_uIoo
    intro s hs
    rw [uIoo_of_le (Real.sqrt_nonneg τ)] at hs
    exact (qgC p g hs).symm
  · calc
      _ = ∫ s in 0..Real.sqrt τ, 2 * (W (s ^ 2) * (2 * s)) :=
        intervalIntegral.integral_congr_Ioo_of_le (Real.sqrt_nonneg τ)
          (fun s hs ↦ qgC p g hs)
      _ = 2 * ∫ s in 0..Real.sqrt τ, W (s ^ 2) * (2 * s) :=
        intervalIntegral.integral_const_mul _ _
      _ = _ := by rw [aro]
private theorem mhG {q : ℝ → ℝ} {s t : ℝ}
    (hst : s ≤ t) (hq : Qn q (Icc s t)) (hnonneg : ∀ r, 0 ≤ q r) :
    (∫ r in Icc s t, Real.sqrt (q r)) ≤
      Real.sqrt (∫ r in s..t, q r) * Real.sqrt (t - s) := by
  have hsq : MemLp (fun r ↦ Real.sqrt (q r)) 2 (volume.restrict (Icc s t)) := by
    apply (memLp_two_iff_integrable_sq
      ((Real.continuous_sqrt.comp_continuousOn hq).aestronglyMeasurable
        measurableSet_Icc)).mpr
    simpa only [Function.comp_apply, Real.sq_sqrt (hnonneg _)] using
      (show Integrable (fun r ↦ q r) (volume.restrict (Icc s t)) from hq.integrableOn_Icc)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ (fun r ↦ Real.sqrt_nonneg (q r)))
    (ae_of_all _ (fun _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)))
    (by simpa using hsq) (memLp_const (1 : ℝ))
  simpa only [mul_one, Real.rpow_two, Real.sq_sqrt (hnonneg _), one_pow,
    ← Real.sqrt_eq_rpow, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Icc_of_le hst, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hst] using h
variable [Qi M] [T3Space M]
theorem toReal_edist_le_sqrt_energy (g : RiemannianMetric n M) {α : ℝ → M}
    {a b C : ℝ} (hab : a < b) (hα : Qn α (Icc a b))
    (hreg : Qj (𝓘(ℝ, ℝ)) (𝓡 n) 1 α (Ioo a b))
    (hE : Qo (apu g α) volume a b)
    (hbound : (∫ r in a..b, apu g α r) ≤ C) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      (g.edist (α s) (α t)).toReal ≤ Real.sqrt C * Real.sqrt |t - s| := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qq (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : MetricSpace M := EMetricSpace.toMetricSpace (g.edist_ne_top)
  change ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
    dist (α s) (α t) ≤ Real.sqrt C * Real.sqrt |t - s|
  have aj4 (s t : ℝ) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s ≤ t) :
      dist (α s) (α t) ≤ Real.sqrt C * Real.sqrt (t - s) := by
    have hsub : Icc s t ⊆ Ioo a b := Icc_subset_Ioo hs.1 ht.2
    have hq := (drd g isOpen_Ioo hreg).mono hsub
    have yT : Qn (fun r ↦ Real.sqrt (apu g α r)) (Icc s t) :=
      Real.continuous_sqrt.comp_continuousOn hq
    have uj : Manifold.pathELength (𝓡 n) α s t =
        ENNReal.ofReal (∫ r in Icc s t, Real.sqrt (apu g α r)) := by
      rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc,
        ofReal_integral_eq_lintegral_ofReal yT.integrableOn_Icc
          (ae_of_all _ (fun r ↦ Real.sqrt_nonneg _))]
      apply lintegral_congr
      intro r
      rw [← ofReal_norm, norm_eq_sqrt_real_inner]
      rfl
    have hdist : dist (α s) (α t) ≤
        ∫ r in Icc s t, Real.sqrt (apu g α r) := by
      apply (edist_le_ofReal (integral_nonneg (fun r ↦ Real.sqrt_nonneg _))).mp
      change Manifold.riemannianEDist (𝓡 n) (α s) (α t) ≤ _
      rw [← uj]
      exact Manifold.riemannianEDist_le_pathELength (hreg.mono hsub) rfl rfl hst
    have hpart : (∫ r in s..t, apu g α r) ≤ C :=
      (intervalIntegral.integral_mono_interval hs.1.le hst ht.2.le
        (ae_of_all _ (bX3 g α)) hE).trans hbound
    exact hdist.trans ((mhG hst hq (bX3 g α)).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hpart) (Real.sqrt_nonneg _)))
  have hopen (s : ℝ) (hs : s ∈ Ioo a b) (t : ℝ) (ht : t ∈ Ioo a b) :
      dist (α s) (α t) ≤ Real.sqrt C * Real.sqrt |t - s| := by
    rcases le_total s t with hst | hts
    · simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using aj4 s t hs ht hst
    · simpa only [dist_comm, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)] using
        aj4 t s ht hs hts
  have hleft (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Ioo a b) :
      dist (α s) (α t) ≤ Real.sqrt C * Real.sqrt |t - s| := by
    apply le_on_closure (fun r hr ↦ hopen r hr t ht)
    · simpa only [closure_Ioo hab.ne, Function.comp_def] using
        continuous_dist.comp_continuousOn (hα.prodMk continuousOn_const)
    · exact (continuous_const.mul
        (Real.continuous_sqrt.comp (continuous_const.sub continuous_id).abs)).continuousOn
    · simpa only [closure_Ioo hab.ne] using hs
  intro s hs t ht
  apply le_on_closure (fun r hr ↦ hleft s hs r hr)
  · simpa only [closure_Ioo hab.ne, Function.comp_def] using
      continuous_dist.comp_continuousOn (continuousOn_const.prodMk hα)
  · exact (continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_id.sub continuous_const).abs)).continuousOn
  · simpa only [closure_Ioo hab.ne] using ht
end PoincareMT.aaE
namespace PoincareMT.oz
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  [Qg M] [Ql M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M]
theorem mlU (K : oz 2 M)
    {τ : ℝ} (p : adA K.flow 0 0 τ) :
    Qo (fun s ↦ Real.sqrt s *
      aaE.apu (K.flow.metric 0) p.curve s) volume 0 τ ∧
    (∫ s in 0..τ, Real.sqrt s *
      aaE.apu (K.flow.metric 0) p.curve s) ≤
        ag4 K.flow 0 0 τ p.curve := by
  let W := fun s ↦ Real.sqrt s *
    aaE.apu (K.flow.metric 0) p.curve s
  have fJk (s : ℝ) : 0 ≤ W s :=
    mul_nonneg (Real.sqrt_nonneg _) (aaE.bX3 _ _ _)
  have c9I (s : ℝ) (hs : s ∈ Icc 0 τ) :
      W s ≤ aBX K.flow 0 p.curve s := by
    have hR := (K.flow.connection (0 - s)).ezb
      (p.curve s) (K.au2 (0 - s) (by linarith [hs.1]) (p.curve s))
    have hg := K.qgD (s := 0 - s) (t := 0) (by linarith [hs.1]) le_rfl
      (p.curve s) (jV p.curve s)
    exact mul_le_mul_of_nonneg_left (hg.trans (le_add_of_nonneg_left hR))
      (Real.sqrt_nonneg s)
  have hmeas : AEStronglyMeasurable W (volume.restrict (uIoc 0 τ)) := by
    rw [uIoc_of_le p.ordered.le, ← restrict_Ioo_eq_restrict_Ioc]
    exact (Real.continuous_sqrt.continuousOn.mul
      (aaE.drd (K.flow.metric 0)
        isOpen_Ioo p.regular)).aestronglyMeasurable measurableSet_Ioo
  have hW : Qo W volume 0 τ := by
    apply p.a1G.mono_fun' hmeas
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (fJk s)]
    apply c9I
    simpa only [uIcc_of_le p.ordered.le] using uIoc_subset_uIcc hs
  exact ⟨hW, intervalIntegral.integral_mono_on p.ordered.le hW p.a1G c9I⟩
theorem y95 (K : oz 2 M)
    {τ C : ℝ} (p : adA K.flow 0 0 τ)
    (hC : ag4 K.flow 0 0 τ p.curve ≤ C) :
    ∀ s ∈ Icc 0 (Real.sqrt τ), ∀ t ∈ Icc 0 (Real.sqrt τ),
      ((K.flow.metric 0).edist (p.curve (s ^ 2)) (p.curve (t ^ 2))).toReal ≤
        Real.sqrt (2 * C) * Real.sqrt |t - s| := by
  let g := K.flow.metric 0
  let α := fun s ↦ p.curve (s ^ 2)
  have aqO := K.mlU p
  have zQ := aaE.f1j p g aqO.1
  have hcont : Qn α (Icc 0 (Real.sqrt τ)) := by
    apply p.continuous.comp (continuous_id.pow 2).continuousOn
    intro s hs
    exact ⟨sq_nonneg s, (Real.le_sqrt hs.1 p.ordered.le).mp hs.2⟩
  have hreg : Qj (𝓘(ℝ, ℝ)) (𝓡 2) 1 α (Ioo 0 (Real.sqrt τ)) := by
    apply p.regular.comp ((contDiff_id.pow 2).contMDiff.contMDiffOn)
    intro s hs
    exact ⟨sq_pos_of_pos hs.1, (Real.lt_sqrt hs.1.le).mp hs.2⟩
  apply aaE.toReal_edist_le_sqrt_energy g
    (Real.sqrt_pos.mpr p.ordered) hcont hreg zQ.1
  rw [zQ.2]
  exact mul_le_mul_of_nonneg_left (aqO.2.trans hC) (by norm_num)
theorem y96 (K : oz 2 M)
    (p : M) {τ C : ℝ}
    (paths : ℕ → adA K.flow 0 0 τ)
    (hstart : ∀ k, (paths k).curve 0 = p)
    (afT : ∀ k, ag4 K.flow 0 0 τ (paths k).curve ≤ C) :
    ∃ α : C(Icc 0 (Real.sqrt τ), M), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      α ⟨0, le_rfl, Real.sqrt_nonneg τ⟩ = p ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ s : Icc 0 (Real.sqrt τ),
        ((K.flow.metric 0).edist ((paths (φ k)).curve (s.val ^ 2)) (α s)).toReal < ε := by
  classical
  let g := K.flow.metric 0
  let : Bundle.RiemannianBundle (Qc (𝓡 2) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qq (Qa ℝ (Fin 2))
      (Qc (𝓡 2) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 2) M
  let : MetricSpace M := EMetricSpace.toMetricSpace (g.edist_ne_top)
  let f : ℕ → Icc 0 (Real.sqrt τ) → M := fun k s ↦ (paths k).curve (s.val ^ 2)
  have hmod (k : ℕ) (s t : Icc 0 (Real.sqrt τ)) :
      dist (f k s) (f k t) ≤ Real.sqrt (2 * C) * Real.sqrt |t.val - s.val| :=
    K.y95 (paths k) (afT k) s s.property t t.property
  have bVS : Equicontinuous f := by
    intro s
    apply Metric.equicontinuousAt_iff_right.mpr
    intro ε hε
    have hcont : Qu (fun t : Icc 0 (Real.sqrt τ) ↦
        Real.sqrt (2 * C) * Real.sqrt |t.val - s.val|) := by fun_prop
    have iJ := hcont.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (show Real.sqrt (2 * C) * Real.sqrt |s.val - s.val| < ε by
        simpa only [sub_self, abs_zero, Real.sqrt_zero, mul_zero] using hε))
    exact Filter.mem_of_superset iJ (fun t ht k ↦ (hmod k s t).trans_lt ht)
  let B := {q : M | g.edist p q ≤
    ENNReal.ofReal (Real.sqrt (2 * C) * Real.sqrt (Real.sqrt τ))}
  have hB : Qh B := g.aEl (K.complete 0 le_rfl) p _
  have hfB (k : ℕ) (s : Icc 0 (Real.sqrt τ)) : f k s ∈ B := by
    have h := hmod k ⟨0, le_rfl, Real.sqrt_nonneg τ⟩ s
    simp only [f, zero_pow two_ne_zero, hstart, sub_zero,
      abs_of_nonneg s.property.1] at h
    have hd : dist p (f k s) ≤ Real.sqrt (2 * C) * Real.sqrt (Real.sqrt τ) :=
      h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt s.property.2)
        (Real.sqrt_nonneg _))
    exact (ENNReal.ofReal_toReal (g.edist_ne_top p (f k s))).symm.le.trans
      (ENNReal.ofReal_le_ofReal hd)
  let F : ℕ → Icc 0 (Real.sqrt τ) →ᵇ M := fun k ↦
    BoundedContinuousFunction.mkOfCompact ⟨f k, bVS.continuous k⟩
  have y97 : Equicontinuous (fun q : range F ↦ (q.1 : Icc 0 (Real.sqrt τ) → M)) := by
    have h := bVS.comp (fun q : range F ↦ Classical.choose q.2)
    convert h using 1
    funext q t
    have hq := congrArg (fun a : Icc 0 (Real.sqrt τ) →ᵇ M ↦ a t)
      (Classical.choose_spec q.2)
    exact hq.symm
  have hcompact := BoundedContinuousFunction.arzela_ascoli B hB (range F)
    (by rintro _ s ⟨k, rfl⟩; exact hfB k s) y97
  obtain ⟨α, _, φ, hφ, hlim⟩ := hcompact.tendsto_subseq
    (fun k ↦ subset_closure (mem_range_self k))
  have hunif := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
  refine ⟨α.toContinuousMap, φ, hφ, ?_, ?_⟩
  · have hzero := hunif.tendsto_at ⟨0, le_rfl, Real.sqrt_nonneg τ⟩
    have hz : Tendsto (fun _ : ℕ ↦ p) atTop (𝓝 (α ⟨0, le_rfl, Real.sqrt_nonneg τ⟩)) := by
      simpa only [F, f, BoundedContinuousFunction.mkOfCompact_apply,
        Function.comp_apply, ContinuousMap.coe_mk, zero_pow two_ne_zero, hstart] using hzero
    exact (tendsto_nhds_unique tendsto_const_nhds hz).symm
  · intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
    refine ⟨N, fun k hk s ↦ ?_⟩
    exact (BoundedContinuousFunction.dist_coe_le_dist s).trans_lt (hN k hk)
theorem qgA (K : oz 2 M)
    (p : M) {τ : ℝ} (hτ : 0 < τ) :
    ∃ paths : ℕ → adA K.flow 0 0 τ,
      ∃ α : C(Icc 0 (Real.sqrt τ), M),
      (∀ k, (paths k).curve 0 = p) ∧
      Antitone (fun k ↦ ag4 K.flow 0 0 τ (paths k).curve) ∧
      Tendsto (fun k ↦ ag4 K.flow 0 0 τ (paths k).curve) atTop
        (𝓝 (2 * Real.sqrt τ * K.aZ9 p τ)) ∧
      α ⟨0, le_rfl, Real.sqrt_nonneg τ⟩ = p ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ s : Icc 0 (Real.sqrt τ),
        ((K.flow.metric 0).edist ((paths k).curve (s.val ^ 2)) (α s)).toReal < ε := by
  classical
  let S : Set ℝ := {L | ∃ path : adA K.flow 0 0 τ,
    path.curve 0 = p ∧ L = ag4 K.flow 0 0 τ path.curve}
  have hS : S.Nonempty := by
    obtain ⟨path, hp, _⟩ := K.mlV p p hτ
    exact ⟨_, path, hp, rfl⟩
  have bqa : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro L ⟨path, _, rfl⟩
    exact K.j3s path.curve hτ.le
  have hden : 0 < 2 * Real.sqrt τ := by positivity
  have hinf : sInf S / (2 * Real.sqrt τ) = K.aZ9 p τ := by
    apply le_antisymm
    · apply le_csInf (range_nonempty (f := fun q ↦ aat K.flow 0 p q τ))
      rintro L ⟨q, rfl⟩
      unfold PoincareMT.aat
      simp only [dif_pos hτ]
      apply div_le_div_of_nonneg_right _ hden.le
      have arf : {L : ℝ | ∃ path : adA K.flow 0 0 τ,
          path.curve 0 = p ∧ path.curve τ = q ∧
          L = ag4 K.flow 0 0 τ path.curve}.Nonempty := by
        obtain ⟨path, hp, hq⟩ := K.mlV p q hτ
        exact ⟨_, path, hp, hq, rfl⟩
      apply le_csInf arf
      rintro L ⟨path, hp, _, rfl⟩
      exact csInf_le bqa ⟨path, hp, rfl⟩
    · apply (le_div_iff₀ hden).mpr
      apply le_csInf hS
      rintro L ⟨path, hp, rfl⟩
      exact (le_div_iff₀ hden).mp ((K.ees p
        (path.curve τ) τ).trans (K.cve path hp rfl))
  have y98 : sInf S = 2 * Real.sqrt τ * K.aZ9 p τ := by
    exact (div_eq_iff hden.ne').mp hinf |>.trans (mul_comm _ _)
  obtain ⟨u, hanti, hlim, hu⟩ := exists_seq_tendsto_sInf hS bqa
  choose paths hstart hvalue using hu
  have hbound (k : ℕ) : ag4 K.flow 0 0 τ (paths k).curve ≤ u 0 := by
    rw [← hvalue k]
    exact hanti (Nat.zero_le k)
  obtain ⟨α, φ, hφ, hα0, huniform⟩ :=
    K.y96 p paths hstart hbound
  refine ⟨paths ∘ φ, α, (fun k ↦ hstart (φ k)), ?_, ?_, hα0, huniform⟩
  · intro i j hij
    simpa only [Function.comp_apply, ← hvalue] using hanti (hφ.monotone hij)
  · simpa only [Function.comp_def, ← hvalue, y98] using hlim.comp hφ.tendsto_atTop
end PoincareMT.oz
end
section
noncomputable section
open scoped Manifold ContDiff Bundle ENNReal Topology
open Poincare.Geometry.Riemannian.akh
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qg M] [Ql M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qi M]
theorem zdr
    {S : akq 3 M} {G : apL S}
    (C : cig G) :
    Nonempty (qhB G) := by
  classical
  let : CompactSpace M := C.compact
  obtain ⟨q, c8b, bTD, cg2, eaj⟩ :=
    g7E C.eXQ C.zds
  let : Finite (b80 q) := jfJ q cg2
  let Γ := ULift.{u} (b80 q)
  let : Fintype Γ := Fintype.ofFinite Γ
  refine ⟨{
    group := Γ
    imt := inferInstance
    imu := inferInstance
    representation := fun a => dxj a.down.val
    zdj := kIl
    zdk := fun a b => nPO a.down.val b.down.val
    lCp := fun a => kIm a.down.val
    lCq := fun a => kIn q cg2 a.down
    action := fun a x => a.down • x
    lCf := fun x => one_smul (b80 q) x
    lCg := fun a b x => mul_smul a.down b.down x
    lCr := fun a x => kIo q a.down x
    imv := ?_
    cSo := fun a => jfL q a.down
    lCh := fun a x y => nPQ q a.down x y
    compact := C.compact
    quotient_map := q
    eR3 := bTD
    do7 := c8b
    mmn := cg2
    lCj := ?_
    iFU := gMX.metric
    qhC := gMX.connection
    round := fun t _ => gMX.round t
    zdl := ?_
    cgZ := G.flow.metric
    dDe := G.flow.connection
    lCi := ?_
    imw := fun _ _ _ _ _ => rfl
    zdm := fun _ _ _ _ _ => rfl
  }⟩
  · intro a x ha
    apply ULift.ext
    exact g7D q cg2 a.down x ha
  · intro x y
    rw [jfK C.eXQ q cg2 eaj]
    exact ⟨fun ⟨a, ha⟩ => ⟨ULift.up a, ha⟩, fun ⟨a, ha⟩ => ⟨a.down, ha⟩⟩
  · intro t ht x v w
    rw [gMX.inner t ht, buU,
      RiemannianMetric.a8E]
  · intro t ht x u v
    rw [gMX.inner t ht]
    exact C.zdu q eaj t ht x u v
end PoincareMT
end
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.bY.Splitting
theorem gM2
    {E B : Type*} [Qb E] [Qb B] [T2Space B]
    {f : E → B} (hf : Qs f) : T2Space E := by
  constructor
  intro a b hab
  by_cases he : f a = f b
  · obtain ⟨hd, U, haU, hU, hfU, H, hH⟩ := hf (f a)
    let : DiscreteTopology (f ⁻¹' {f a}) := hd
    let : T2Space (f ⁻¹' U) := H.symm.t2Space
    let a' : f ⁻¹' U := ⟨a, haU⟩
    let b' : f ⁻¹' U := ⟨b, by change f b ∈ U; rwa [← he]⟩
    have hne : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
    obtain ⟨V, W, hV, hW, haV, hbW, hVW⟩ := t2_separation hne
    exact ⟨Subtype.val '' V, Subtype.val '' W,
      hfU.isOpenMap_subtype_val V hV, hfU.isOpenMap_subtype_val W hW,
      ⟨a', haV, rfl⟩, ⟨b', hbW, rfl⟩,
      disjoint_image_of_injective Subtype.val_injective hVW⟩
  · obtain ⟨V, W, hV, hW, haV, hbW, hVW⟩ := t2_separation he
    exact ⟨f ⁻¹' V, f ⁻¹' W, hV.preimage hf.continuous,
      hW.preimage hf.continuous, haV, hbW, hVW.preimage f⟩
private theorem zh7
    {E B : Type*} [Qb E] [Qb B]
    {f : E → B} (hf : Qs f)
    (hfinite : ∀ x, Finite (f ⁻¹' {x})) : IsProperMap f := by
  choose U hxU hU hfU H hH using fun x => (hf x).2
  have hcover : TopologicalSpace.IsOpenCover (fun x => ⟨U x, hU x⟩) :=
    TopologicalSpace.IsOpenCover.of_sets hU (iUnion_eq_univ_iff.mpr fun x => ⟨x, hxU x⟩)
  have hclosed : IsClosedMap f := by
    apply hcover.isClosedMap_iff_restrictPreimage.mpr
    intro x
    let := hfinite x
    have heq : (U x).restrictPreimage f = Prod.fst ∘ H x := by
      funext p
      exact Subtype.ext (hH x p).symm
    rw [heq]
    exact isClosedMap_fst_of_compactSpace.comp (H x).isClosedMap
  apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr
  refine ⟨hf.continuous, hclosed, fun x => ?_⟩
  let := hfinite x
  exact (Set.toFinite (f ⁻¹' {x})).isCompact
theorem qi8
    {n m : ℕ} {M N : Type*} [Qb M] [Qb N]
    [Qd (Qa ℝ (Fin n)) M]
    [Qd (Qa ℝ (Fin m)) N]
    [Qe (𝓡 n) ∞ M] [Qe (𝓡 m) ∞ N]
    [T3Space M] [T3Space N]
    (gM : RiemannianMetric n M) (gN : RiemannianMetric m N) {F : M → N}
    (hF : Qk (𝓡 n) (𝓡 m) ∞ F) (hp : IsProperMap F)
    (hinner : ∀ (x : M) (v w : Qc (𝓡 n) x),
      gM.inner x v w = gN.inner (F x)
        (mfderiv (𝓡 n) (𝓡 m) F x v) (mfderiv (𝓡 n) (𝓡 m) F x w))
    (hc : mC gN) : mC gM := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨gM.toRiemannianMetric⟩
  let : Qq (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨gM.inner, gM.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : Bundle.RiemannianBundle (Qc (𝓡 m) : N → Type _) :=
    ⟨gN.toRiemannianMetric⟩
  let : Qq (Qa ℝ (Fin m))
      (Qc (𝓡 m) : N → Type _) :=
    ⟨⟨gN.inner, gN.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace N := EMetricSpace.ofRiemannianMetric (𝓡 m) N
  let : CompleteSpace N := hc
  have zO : LipschitzWith 1 F := by
    intro x y
    change gN.edist (F x) (F y) ≤ (1 : ℝ≥0∞) * gM.edist x y
    simpa only [one_mul] using
      RiemannianMetric.cN9 gM gN hF hinner x y
  apply EMetric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
    (zO.uniformContinuous.comp_cauchySeq hu)
  have hyc : MapClusterPt y (map u atTop) F := by
    simpa only [MapClusterPt, map_map, Function.comp_def] using hy.mapClusterPt
  obtain ⟨x, _, hx⟩ := hp.clusterPt_of_mapClusterPt hyc
  exact ⟨x, le_nhds_of_cauchy_adhp hu hx⟩
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem cuA [T2Space M] (D : aO g)
    (hc : Qs (am7 D)) :
    T3Space (auR D) := by
  let : T2Space (auR D) := gM2 hc
  let : T1Space (auR D) := T2Space.t1Space
  let : T0Space (auR D) := T1Space.t0Space
  let : R1Space (auR D) := T2Space.r1Space
  let := azN D hc
  let : LocallyCompactSpace (auR D) :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) (auR D)
  exact { toRegularSpace :=
    RegularSpace.of_hasBasis isCompact_isClosed_basis_nhds (fun _ _ ⟨_, _, h⟩ => h) }
theorem j34 (D : aO g)
    (hc : Qs (am7 D))
    (hcard : ∀ x, Nat.card (am7 D ⁻¹' {x}) = 2) :
    IsProperMap (am7 D) :=
  zh7 hc fun x => Nat.finite_of_card_ne_zero (by rw [hcard x]; decide)
theorem lWn [T3Space M] (D : aO g)
    (hc : IsCoveringMap (am7 D))
    (hcard : ∀ x, Nat.card (am7 D ⁻¹' {x}) = 2)
    (hcomplete : mC g) :
    letI := azN D hc
    letI := aEW D hc
    letI := cuA D hc
    mC (b6W D hc) := by
  let := azN D hc
  let := aEW D hc
  let := cuA D hc
  exact qi8 (b6W D hc) g
    (bAQ D hc).contMDiff
    (j34 D hc hcard) (fun _ _ _ => rfl) hcomplete
end PoincareMT.bY.Splitting
end
end
section
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.bY.Splitting
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
def bYc (D : aO g) (f : M → ℝ)
    (p : auR D) : ℝ :=
  2 * g.inner p.1.proj (D.gradient f p.1.proj) p.1.snd
@[simp] theorem zh3 (D : aO g)
    (f : M → ℝ) (p : auR D) :
    bYc D f (bGC D p) =
      -bYc D f p := by
  simp [bYc, bGC]
theorem jKI (D : aO g)
    {U : Set M} (hU : IsOpen U)
    (V : (y : M) → Qc (𝓡 n) y)
    (hV : Qj (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) U)
    (hdim : ∀ y ∈ U, at3 D y = 1)
    (hunit : ∀ y ∈ U, g.inner y (V y) (V y) = 1)
    (aag : ∀ y ∈ U, ∀ w, D.e4 y (V y) w = 0)
    (p : auR D) (hp : p.1.proj ∈ U) (hVp : V p.1.proj = p.1.snd) :
    ∀ᶠ q : auR D in 𝓝 p, q.1.snd = V q.1.proj := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have cS2 := (fW5 D).continuousAt (x := p)
  have iJ : ∀ᶠ q : auR D in 𝓝 p, q.1.proj ∈ U :=
    cS2.preimage_mem_nhds (hU.mem_nhds hp)
  have hs : ContinuousAt (fun q : auR D =>
      (V q.1.proj : TangentBundle (𝓡 n) M)) p := by
    exact ContinuousAt.comp (f := am7 D)
      (hV.continuousOn.continuousAt (hU.mem_nhds hp)) cS2
  have hi : ContinuousAt (fun q : auR D =>
      g.inner q.1.proj q.1.snd (V q.1.proj)) p :=
    continuous_subtype_val.continuousAt.inner_bundle hs
  have hip : 0 < g.inner p.1.proj p.1.snd (V p.1.proj) := by
    rw [hVp, p.2.1]
    norm_num
  filter_upwards [iJ, hi.eventually (Ioi_mem_nhds hip)] with q hq hpos
  rcases qi6 D q.1.proj (hdim _ hq)
      (V q.1.proj) q.1.snd (aag _ hq) q.2.2 (hunit _ hq) q.2.1 with he | he
  · exact he
  · exfalso
    change 0 < g.inner q.1.proj q.1.snd (V q.1.proj) at hpos
    rw [he, map_neg, neg_apply, hunit _ hq] at hpos
    norm_num at hpos
theorem lDK
    (hC : kD.{u}) {a b : ℝ} (hab : a < b)
    (F : bY n M (Icc a b))
    (hsec : ∀ t ∈ Icc a b, (F.connection t).ahW)
    (hdim : ∀ y : M, at3 (F.connection b) y = 1)
    (p : auR (F.connection b)) :
    ∃ (U : Set M) (V : (y : M) → Qc (𝓡 n) y),
      IsOpen U ∧ p.1.proj ∈ U ∧
      Qj (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) U ∧ V p.1.proj = p.1.snd ∧
      ∀ y ∈ U, (F.metric b).inner y (V y) (V y) = 1 ∧
        (∀ w, (F.connection b).e4 y (V y) w = 0) ∧
        ∀ w, (F.connection b).connection V y w = 0 := by
  obtain ⟨U, V, hU, hp, hV, hVp, hn⟩ := jS6
    (F.connection b) (hC.acO n M (F.metric b) (F.connection b))
    (Eventually.of_forall fun y => (hdim y).trans (hdim p.1.proj).symm)
    p.1.snd p.2.2 p.2.1
  refine ⟨U, V, hU, hp, hV, hVp, fun y hy => ⟨(hn y hy).1, (hn y hy).2, ?_⟩⟩
  intro v
  exact inz hC hab F hsec V
    (hV.contMDiffAt (hU.mem_nhds hy))
    (Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => (hn z hz).2)
    (Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => (hn z hz).1) (hdim y) v
theorem zig (D : aO g)
    (hc : IsCoveringMap (am7 D))
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    (V : (y : M) → TangentSpace (𝓡 n) y)
    (hV : ContMDiffOn (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) U)
    (hdim : ∀ y ∈ U, at3 D y = 1)
    (hunit : ∀ y ∈ U, g.inner y (V y) (V y) = 1)
    (aag : ∀ y ∈ U, ∀ w, D.e4 y (V y) w = 0)
    (aum : ∀ y ∈ U, ∀ v, D.connection V y v = 0)
    (adR : ∀ y ∈ U, ∀ v,
      D.k8 f y v (V y) = (1 / 2 : ℝ) * g.inner y v (V y))
    (p : auR D) (hp : p.1.proj ∈ U) (hVp : V p.1.proj = p.1.snd) :
    letI := azN D hc
    letI := aEW D hc
    let g' := b6W D hc
    let D' := g'.abj
    ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (bYc D f) p ∧
      g'.inner p (D'.gradient (bYc D f) p)
        (D'.gradient (bYc D f) p) = 1 ∧
      ∀ v w, D'.k8 (bYc D f) p v w = 0 := by
  let := azN D hc
  let := aEW D hc
  let g' := b6W D hc
  let D' := g'.abj
  let proj := am7 D
  let c : M → ℝ := fun y => 2 * g.inner y (D.gradient f y) (V y)
  have hπ := bAQ D hc
  have dxn : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ c (proj p) :=
    qjj D (hf.contMDiffAt (hU.mem_nhds hp))
      (hV.contMDiffAt (hU.mem_nhds hp))
  have heq : bYc D f =ᶠ[𝓝 p] c ∘ proj := by
    filter_upwards [jKI D hU V hV hdim hunit aag
      p hp hVp] with q hq
    change 2 * g.inner q.1.proj (D.gradient f q.1.proj) q.1.snd =
      2 * g.inner q.1.proj (D.gradient f q.1.proj) (V q.1.proj)
    rw [hq]
  have hinv (q : auR D) : (mfderiv (𝓡 n) (𝓡 n) proj q).IsInvertible :=
    ⟨hπ.mfderivToContinuousLinearEquiv (by simp) q, rfl⟩
  have d7 (q : auR D) (v w : TangentSpace (𝓡 n) q) :
      g'.inner q v w = g.inner (proj q)
        (mfderiv (𝓡 n) (𝓡 n) proj q v) (mfderiv (𝓡 n) (𝓡 n) proj q w) := rfl
  have oR : D'.gradient (bYc D f) p =
      (mfderiv (𝓡 n) (𝓡 n) proj p).inverse p.1.snd := by
    have acP : D'.gradient (bYc D f) p =
        D'.gradient (c ∘ proj) p := by
      unfold aO.gradient
      rw [Poincare.aMc heq]
    rw [acP, D'.cX1 D
      ((hπ p).mdifferentiableAt (by simp)) (dxn.mdifferentiableAt (by simp))
      (hinv p) (d7 p)]
    change (mfderiv (𝓡 n) (𝓡 n) proj p).inverse (D.gradient c (proj p)) = _
    exact congrArg ((mfderiv (𝓡 n) (𝓡 n) proj p).inverse)
      ((qjk D (hf.contMDiffAt (hU.mem_nhds hp))
        (hV.contMDiffAt (hU.mem_nhds hp)) (aum _ hp) (adR _ hp)).trans hVp)
  refine ⟨(dxn.comp p (hπ.contMDiff p)).congr_of_eventuallyEq heq, ?_, ?_⟩
  · rw [oR, d7, (hinv p).self_apply_inverse]
    exact p.2.1
  · intro v w
    rw [D'.dMH heq,
      D'.cx3 D (hπ.contMDiff p)
        (Eventually.of_forall hinv) (Eventually.of_forall d7) dxn]
    exact zib D hU hf hV aum adR hp _ _
theorem zh2
    (hC : kD.{u}) {a b : ℝ} (hab : a < b)
    (F : bY n M (Icc a b))
    (hsec : ∀ t ∈ Icc a b, (F.connection t).ahW)
    (hdim : ∀ y : M, at3 (F.connection b) y = 1)
    (f : M → ℝ) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (adR : ∀ y, ∀ v w, (F.connection b).e4 y v w +
      (F.connection b).k8 f y v w = (1 / 2 : ℝ) * (F.metric b).inner y v w) :
    let hc := jKJ hC hab F hsec hdim
    letI := azN (F.connection b) hc
    letI := aEW (F.connection b) hc
    let D' := (b6W (F.connection b) hc).abj
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (bYc (F.connection b) f) ∧
      RiemannianMetric.aJ6 D' (bYc (F.connection b) f) ∧
      RiemannianMetric.aIC D' (bYc (F.connection b) f) := by
  let hc := jKJ hC hab F hsec hdim
  let := azN (F.connection b) hc
  let := aEW (F.connection b) hc
  let D' := (b6W (F.connection b) hc).abj
  have hlocal (p : auR (F.connection b)) :
      ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (bYc (F.connection b) f) p ∧
        (b6W (F.connection b) hc).inner p
          (D'.gradient (bYc (F.connection b) f) p)
          (D'.gradient (bYc (F.connection b) f) p) = 1 ∧
        ∀ v w, D'.k8 (bYc (F.connection b) f) p v w = 0 := by
    obtain ⟨U, V, hU, hp, hV, hVp, hn⟩ :=
      lDK hC hab F hsec hdim p
    have hs (y : M) (hy : y ∈ U) (v : TangentSpace (𝓡 n) y) :
        (F.connection b).k8 f y v (V y) =
          (1 / 2 : ℝ) * (F.metric b).inner y v (V y) := by
      have he := adR y v (V y)
      have hsym := ((hC.acO n M (F.metric b) (F.connection b)).2.2.2.1
        y v (V y) v (V y)).2.2.2
      rw [hsym, (hn y hy).2.1 v, zero_add] at he
      exact he
    exact zig (F.connection b) hc hU hf.contMDiffOn
      V hV (fun y _ => hdim y) (fun y hy => (hn y hy).1)
      (fun y hy => (hn y hy).2.1) (fun y hy => (hn y hy).2.2) hs p hp hVp
  exact ⟨fun p => (hlocal p).1, fun p => (hlocal p).2.1, fun p => (hlocal p).2.2⟩
end PoincareMT.bY.Splitting
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qg M] [Ql M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qi M]
def qjd
    (S : akq 3 M)
    (G : apL S) : Prop :=
  Nonempty (dFU G) ∨
    Nonempty (a3l G)
theorem zhK
    {S : akq 3 M}
    {G : apL S}
    (h : qjd S G) :
    Nonempty (ezd S G) := by
  rcases h with ⟨⟨ad7⟩⟩ | ⟨⟨b8K⟩⟩
  · exact ⟨.cSl ad7⟩
  · exact ⟨.edL b8K⟩
end PoincareMT
end
end
section
noncomputable section
open Set Filter PoincareMT Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.bY.Splitting
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private instance : Qi (ajl 2) := by
  apply isConnected_iff_connectedSpace.mp
  apply isConnected_sphere _ _ (by norm_num)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num
variable {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
theorem ziu
    (g : RiemannianMetric 2 M) (q : ajl 2 → M)
    (hq : Qp (𝓡 2) (𝓡 2) ∞ q)
    (d7 : ∀ x u v, g.inner (q x)
      (mfderiv (𝓡 2) (𝓡 2) q x u) (mfderiv (𝓡 2) (𝓡 2) q x v) =
        (ady 2).inner x u v)
    {x y : ajl 2} (hxy : q x = q y) :
    ∃ L : Qa ℝ (Fin 3) ≃ₗᵢ[ℝ] Qa ℝ (Fin 3),
      av0 L x = y ∧ ∀ z, q (av0 L z) = q z := by
  let Lx := hq.mfderivToContinuousLinearEquiv (by simp) x
  let Ly := hq.mfderivToContinuousLinearEquiv (by simp) y
  let A : Qc (𝓡 2) x ≃L[ℝ] Qc (𝓡 2) y := Lx.trans Ly.symm
  have hA (u v : Qc (𝓡 2) x) :
      (ady 2).inner y (A u) (A v) =
        (ady 2).inner x u v := by
    rw [← d7 y (A u) (A v)]
    change g.inner (q y) (Ly (Ly.symm (Lx u))) (Ly (Ly.symm (Lx v))) = _
    rw [Ly.apply_symm_apply, Ly.apply_symm_apply, ← hxy]
    exact d7 x u v
  obtain ⟨L, hpos, hder⟩ := jfH x y A hA
  refine ⟨L, hpos, ?_⟩
  have hcomp : Qk (𝓡 2) (𝓡 2) ∞ (q ∘ av0 L) :=
    hq.contMDiff.comp (av0 L).contMDiff
  have kIi (z : ajl 2) (u v : Qc (𝓡 2) z) :
      (ady 2).inner z u v = g.inner ((q ∘ av0 L) z)
        (mfderiv (𝓡 2) (𝓡 2) (q ∘ av0 L) z u)
        (mfderiv (𝓡 2) (𝓡 2) (q ∘ av0 L) z v) := by
    rw [mfderiv_comp z (hq.mdifferentiable (by simp) _)
      ((av0 L).contMDiffAt.mdifferentiableAt (by simp))]
    exact (fDf L z u v).symm.trans (d7 _ _ _).symm
  have kIj : mfderiv (𝓡 2) (𝓡 2) (q ∘ av0 L) x =
      mfderiv (𝓡 2) (𝓡 2) q x := by
    rw [mfderiv_comp x (hq.mdifferentiable (by simp) _)
      ((av0 L).contMDiffAt.mdifferentiableAt (by simp))]
    ext v
    change mfderiv (𝓡 2) (𝓡 2) q (av0 L x)
      (mfderiv (𝓡 2) (𝓡 2) (av0 L) x v) = _
    rw [hder]
    erw [hpos]
    change Ly (Ly.symm (Lx v)) = Lx v
    exact Ly.apply_symm_apply (Lx v)
  have heq := PoincareMT.akh.jfI
    (ady 2) g isOpen_univ isPreconnected_univ
    hcomp.contMDiffOn hq.contMDiff.contMDiffOn
    (fun z _ u v => kIi z u v)
    (fun z _ u v => (d7 z u v).symm) (mem_univ x)
    (by simpa only [Function.comp_apply, hpos] using hxy.symm) kIj
  exact fun z => heq (mem_univ z)
private theorem qjm (x : ajl 2) :
    av0 (1 : Qa ℝ (Fin 3) ≃ₗᵢ[ℝ] Qa ℝ (Fin 3)) x = x :=
  Subtype.ext rfl
private theorem qjn
    (L K : Qa ℝ (Fin 3) ≃ₗᵢ[ℝ] Qa ℝ (Fin 3))
    (x : ajl 2) :
    av0 (L * K) x = av0 L (av0 K x) := Subtype.ext rfl
private theorem ziv
    (L : Qa ℝ (Fin 3) ≃ₗᵢ[ℝ] Qa ℝ (Fin 3))
    (x : ajl 2) : av0 L (av0 L⁻¹ x) = x :=
  Subtype.ext (L.apply_symm_apply x)
theorem pcN :
    Function.Injective (fun L : Qa ℝ (Fin 3) ≃ₗᵢ[ℝ]
      Qa ℝ (Fin 3) => (av0 L : ajl 2 → ajl 2)) := by
  intro L K h
  apply LinearIsometryEquiv.ext
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let x : ajl 2 := ⟨‖v‖⁻¹ • v, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ hn]⟩
  have hx : L (x : Qa ℝ (Fin 3)) = K x :=
    congrArg Subtype.val (congrFun h x)
  have jg : ‖v‖ • (x : Qa ℝ (Fin 3)) = v := by
    change ‖v‖ • (‖v‖⁻¹ • v) = v
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  calc
    L v = L (‖v‖ • (x : Qa ℝ (Fin 3))) := congrArg L jg.symm
    _ = ‖v‖ • L (x : Qa ℝ (Fin 3)) := L.map_smul _ _
    _ = ‖v‖ • K (x : Qa ℝ (Fin 3)) := congrArg (‖v‖ • ·) hx
    _ = K (‖v‖ • (x : Qa ℝ (Fin 3))) := (K.map_smul _ _).symm
    _ = K v := congrArg K jg
def dDr (q : ajl 2 → M) :
    Subgroup (Qa ℝ (Fin 3) ≃ₗᵢ[ℝ] Qa ℝ (Fin 3)) where
  carrier := {L | ∀ x, q (av0 L x) = q x}
  one_mem' := fun x => congrArg q (qjm x)
  mul_mem' := by
    intro L K hL hK x
    rw [qjn, hL, hK]
  inv_mem' := by
    intro L hL x
    have h := hL (av0 L⁻¹ x)
    rw [ziv] at h
    exact h.symm
instance aftG (q : ajl 2 → M) :
    MulAction (dDr q) (ajl 2) where
  smul L x := av0 L.val x
  one_smul := qjm
  mul_smul L K x := qjn L.val K.val x
omit [Qb M] [T2Space M]
    [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M] in
@[simp] theorem aftH (q : ajl 2 → M)
    (L : dDr q) (x : ajl 2) :
    L • x = av0 L.val x := rfl
omit [Qb M] [T2Space M]
    [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M] in
theorem ziw (q : ajl 2 → M)
    (L : dDr q) (x : ajl 2) : q (L • x) = q x :=
  L.property x
omit [Qe (𝓡 2) ∞ M] in
theorem zix (q : ajl 2 → M)
    (hq : Qp (𝓡 2) (𝓡 2) ∞ q) (x : ajl 2) :
    Function.Injective (fun L : dDr q => L • x) := by
  intro L K hLK
  apply Subtype.ext
  apply pcN
  have hcov : Qs q := isLocalHomeomorph_iff_isCoveringMap.mp hq.isLocalHomeomorph
  exact hcov.eq_of_comp_eq (av0 L.val).continuous (av0 K.val).continuous
    (funext fun z => (L.property z).trans (K.property z).symm) x hLK
omit [Qe (𝓡 2) ∞ M] in
theorem ziy (q : ajl 2 → M)
    (hq : Qp (𝓡 2) (𝓡 2) ∞ q)
    (L : dDr q) (x : ajl 2) (hL : L • x = x) : L = 1 :=
  zix q hq x (hL.trans (one_smul _ x).symm)
theorem mm4
    (g : RiemannianMetric 2 M) (q : ajl 2 → M)
    (hq : Qp (𝓡 2) (𝓡 2) ∞ q)
    (d7 : ∀ x u v, g.inner (q x)
      (mfderiv (𝓡 2) (𝓡 2) q x u) (mfderiv (𝓡 2) (𝓡 2) q x v) =
        (ady 2).inner x u v)
    (x y : ajl 2) :
    q x = q y ↔ ∃ L : dDr q, L • x = y := by
  constructor
  · intro hxy
    obtain ⟨L, kIk, hL⟩ := ziu g q hq d7 hxy
    exact ⟨⟨L, hL⟩, kIk⟩
  · rintro ⟨L, rfl⟩
    exact (ziw q L x).symm
omit [Qe (𝓡 2) ∞ M] in
theorem ziz (q : ajl 2 → M)
    (hq : Qp (𝓡 2) (𝓡 2) ∞ q)
    (L : dDr q) (hL : L ≠ 1)
    (x : Qa ℝ (Fin 3)) (hx : ‖x‖ = 1) : L.val x ≠ x := by
  intro hfix
  let y : ajl 2 := ⟨x, by simpa only [Metric.mem_sphere, dist_zero_right] using hx⟩
  exact hL (ziy q hq L y (Subtype.ext hfix))
omit [Qe (𝓡 2) ∞ M] in
theorem ziA (q : ajl 2 → M)
    (hq : Qp (𝓡 2) (𝓡 2) ∞ q)
    (L : dDr q) (hL : L ≠ 1) :
    L.val = LinearIsometryEquiv.neg ℝ :=
  pcO (dDr q)
    (ziz q hq) L hL
omit [Qe (𝓡 2) ∞ M] in
theorem qjo (q : ajl 2 → M)
    (hq : Qp (𝓡 2) (𝓡 2) ∞ q)
    (L : dDr q) (hL : L ≠ 1) (x : ajl 2) : L • x = -x := by
  apply Subtype.ext
  change L.val (x : EuclideanSpace ℝ (Fin 3)) = -x.val
  rw [ziA q hq L hL]
  rfl
theorem mmW
    (g : RiemannianMetric 2 M) (q : ajl 2 → M)
    (hq : Qp (𝓡 2) (𝓡 2) ∞ q)
    (d7 : ∀ x u v, g.inner (q x)
      (mfderiv (𝓡 2) (𝓡 2) q x u) (mfderiv (𝓡 2) (𝓡 2) q x v) =
        (ady 2).inner x u v) :
    Function.Injective q ∨ ∀ x y, q x = q y ↔ y = x ∨ y = -x := by
  classical
  by_cases cii : ∀ L : dDr q, L = 1
  · left
    intro x y hxy
    obtain ⟨L, hL⟩ := (mm4 g q hq d7 x y).mp hxy
    simpa only [cii L, one_smul] using hL
  · push Not at cii
    obtain ⟨L, hL⟩ := cii
    right
    intro x y
    constructor
    · intro hxy
      obtain ⟨K, hK⟩ := (mm4 g q hq d7 x y).mp hxy
      by_cases ePc : K = 1
      · left
        simpa only [ePc, one_smul] using hK.symm
      · exact Or.inr (hK.symm.trans (qjo q hq K ePc x))
    · rintro (rfl | rfl)
      · rfl
      · exact (mm4 g q hq d7 x (-x)).mpr
          ⟨L, qjo q hq L hL x⟩
end PoincareMT.bY.Splitting
end
end
section
noncomputable section
open Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle
namespace PoincareMT.bY.Splitting
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  [T2Space M] [T3Space M] [Qi M] [CompactSpace M]
theorem qjq
    {g : RiemannianMetric 2 M} (D : aO g) {φ : M → ℝ}
    (hφ : Qk (𝓡 2) 𝓘(ℝ, ℝ) 2 φ)
    (adR : ∀ x, ∀ u v : Qc (𝓡 2) x,
      D.e4 x u v + D.k8 φ x u v = (1 / 2 : ℝ) * g.inner x u v)
    (aeV : aC7 g D) :
    ∃ q : ajl 2 → M,
      Qk (𝓡 2) (𝓡 2) ∞ q ∧ Function.Surjective q ∧
      Qp (𝓡 2) (𝓡 2) ∞ q ∧ Qs q ∧
      ∀ x (u v : Qc (𝓡 2) x),
        g.inner (q x) (mfderiv (𝓡 2) (𝓡 2) q x u)
          (mfderiv (𝓡 2) (𝓡 2) q x v) = 2 * (ady 2).inner x u v := by
  let h := ac3 g (1 / 2) (by norm_num)
  let Dh := asA g D (1 / 2) (by norm_num)
  have hsec (x : M) (u v : Qc (𝓡 2) x)
      (huv : h.inner x u u * h.inner x v v - (h.inner x u v) ^ 2 ≠ 0) :
      h.abj.oH x u v = 1 := by
    have acN : g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 ≠ 0 := by
      intro hzero
      apply huv
      change (1 / 2 : ℝ) * g.inner x u u * ((1 / 2 : ℝ) * g.inner x v v) -
        ((1 / 2 : ℝ) * g.inner x u v) ^ 2 = 0
      nlinarith [hzero]
    have heq : h.abj.oH x u v =
        Dh.oH x u v := by
      simp only [aO.oH,
        h.abj.bHY Dh]
      rfl
    rw [heq, cN6,
      ziD D hφ adR aeV x u v acN]
    norm_num
  obtain ⟨q, hq, hsurj, hlocal, d7⟩ := qiY h hsec
  refine ⟨q, hq, hsurj, hlocal,
    isLocalHomeomorph_iff_isCoveringMap.mp hlocal.isLocalHomeomorph, ?_⟩
  intro x u v
  have heq := d7 x u v
  change (1 / 2 : ℝ) * g.inner (q x) (mfderiv (𝓡 2) (𝓡 2) q x u)
    (mfderiv (𝓡 2) (𝓡 2) q x v) = (ady 2).inner x u v at heq
  linarith
end PoincareMT.bY.Splitting
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.oz
variable {M : Type*} [Qb M] [Qg M] [Ql M]
  [T2Space M] [T3Space M] [CompactSpace M] [SecondCountableTopology M] [Qi M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
theorem zkv (K : oz 2 M)
    {a : ℕ → ℝ} (ha : Tendsto a atTop atBot)
    (hlim : Tendsto (fun k => a9f.bJM (K.flow.connection (a k)))
      atTop (𝓝 0)) {t : ℝ} (ht : t < 0) :
    a9f.bJM (K.flow.connection t) = 0 := by
  have hpos : ∀ s ∈ interior (Iic (0 : ℝ)), ∀ x,
      0 < (K.flow.connection s).aF x := by
    intro s hs x
    exact K.mng s (mem_Iic.mp (interior_subset hs)) x
  have hmono := K.flow.zkw (convex_Iic 0) hpos
  rw [interior_Iic] at hmono
  apply le_antisymm
  · apply ge_of_tendsto hlim
    filter_upwards [ha.eventually (eventually_lt_atBot t)] with k hk
    exact hmono (lt_trans hk ht) ht hk.le
  · exact a9f.zkj _
      (K.mng t ht.le)
theorem zjW (K : oz 2 M)
    {a : ℕ → ℝ} (ha : Tendsto a atTop atBot)
    (hlim : Tendsto (fun k => a9f.bJM (K.flow.connection (a k)))
      atTop (𝓝 0)) : bC7 K := by
  have aeV (t : ℝ) (ht : t < 0) :
      aC7 (K.flow.metric t) (K.flow.connection t) := by
    have hpos := K.mng t ht.le
    apply (bXu _).mpr
    exact ⟨a9f.bMV (K.flow.connection t),
      a9f.gM6 _ hpos,
      (a9f.zkl _ hpos).mp
        (K.zkv ha hlim ht)⟩
  refine ⟨inferInstance, fun t ht => ?_⟩
  rcases ht.lt_or_eq with ht | rfl
  · exact aeV t ht
  · exact K.zjR aeV
end PoincareMT.oz
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
theorem x8y (F : kW.{u})
    {s t : ℝ} (hs : s ∈ F.vO) (ht : t ∈ F.vO)
    (hst : s ≤ t) (hne : Nonempty (F.slice t).carrier) :
    Nonempty (F.slice s).carrier := by
  by_contra h
  obtain ⟨x⟩ := hne
  exact (F.bMs s t hs ht hst ⟨fun y => h ⟨y⟩⟩).false x
theorem x8k (F : kW.{u}) {T : ℝ}
    (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier] :
    Disjoint F.lG (Ioo (F.event T hT).kQ T) := by
  apply Set.disjoint_left.mpr
  intro S hS hST
  let E := F.event T hT
  have l6w : E.kQ ∈ F.vO :=
    F.aJc.out F.zero_mem (F.aiI hT)
      ⟨E.ayz, E.ag9.le⟩
  let : Nonempty (F.slice S).carrier := x8y F
    (F.aiI hS) (F.aiI hT) hST.2.le inferInstance
  obtain ⟨a, ha, hstart, haS, hI, hfree, hne⟩ := F.pmC hS
  let : Nonempty (F.slice a).carrier := hne
  let b := (E.kQ + S) / 2
  have hEb : E.kQ < b := by dsimp [b]; linarith [hST.1]
  have hbS : b < S := by dsimp [b]; linarith [hST.1]
  have hsub : Icc b S ×ˢ (univ : Set (F.slice E.kQ).carrier) ⊆
      Ico E.kQ T ×ˢ univ := by
    intro p hp
    exact ⟨⟨hEb.le.trans hp.1.1, hp.1.2.trans_lt hST.2⟩, hp.2⟩
  have hcont := (M04.contMDiffOn_flow_curvatureDerivativeEnergy E.aiO 0).continuousOn
  have hcompact := (isCompact_Icc : Qh (Icc b S)).prod
    (F.aLV E.kQ l6w)
  obtain ⟨L, hL⟩ := hcompact.bddAbove_image (hcont.mono hsub)
  obtain ⟨t, ht, x, hx⟩ := F.cSO a S ha hstart haS hI hfree
    (Or.inl hS) (|L| + 1) b hbS
  have hbt : b < t := (le_max_right a b).trans_lt ht.1
  have bJj : t ∈ Ico E.kQ T := ⟨hEb.le.trans hbt.le, ht.2.trans hST.2⟩
  let e := E.abr ⟨t, bJj⟩
  have d7 : ame (E.aiO.metric t) (F.metric t) e 1 := by
    intro y v w
    simpa only [one_mul] using E.bhk ⟨t, bJj⟩ y v w
  have hnorm := (M13.b4U (E.aiO.metric t)
    (F.metric t) e 1 (by norm_num) d7).bEU
      (E.aiO.connection t) (F.connection t) (e.symm x)
  rw [e.apply_symm_apply, div_one] at hnorm
  have hsq := hL ⟨(t, e.symm x), ⟨⟨hbt.le, ht.2.le⟩, mem_univ _⟩, rfl⟩
  change (E.aiO.connection t).aah 0 (e.symm x) ^ 2 ≤ L at hsq
  rw [aO.aXU] at hsq
  rw [← hnorm] at hsq
  have afkW : L ≤ |L| := le_abs_self L
  have hnonneg : 0 ≤ |L| := abs_nonneg L
  nlinarith [sq_nonneg ((F.connection t).iQ x - 1)]
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
noncomputable def btW (lambda c : ℝ) (z : e8) : e8 :=
  (z.1, (z.2 - c) / lambda)
theorem gHM (lambda c : ℝ) :
    Qk ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (btW lambda c) := by
  have h : Qm ℝ ∞ (fun s : ℝ => (s - c) / lambda) :=
    (contDiff_id.sub contDiff_const).div_const lambda
  exact contMDiff_fst.prodMk (h.contMDiff.comp contMDiff_snd)
theorem iv4 {lambda : ℝ} (aaY : lambda ≠ 0)
    (c : ℝ) (z : e8) :
    btW lambda c (ayO lambda c z) = z := by
  apply Prod.ext
  · rfl
  · dsimp only [btW, ayO]
    field_simp
    ring
theorem lXV {lambda : ℝ} (aaY : lambda ≠ 0)
    (c : ℝ) (z : e8) :
    ayO lambda c (btW lambda c z) = z := by
  apply Prod.ext
  · rfl
  · dsimp only [btW, ayO]
    field_simp
    ring
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
def eUW (N : d9 g) (lambda c : ℝ) : Set M :=
  N.carrier ∩ (btW lambda c ∘ N.dD) ⁻¹'
    (univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
theorem xv7 (N : d9 g) (lambda c : ℝ) :
    IsOpen (eUW N lambda c) := by
  have h : Qn (btW lambda c ∘ N.dD) N.carrier :=
    (gHM lambda c).continuous.comp_continuousOn
      N.afX.continuousOn
  exact h.isOpen_inter_preimage N.rO (isOpen_univ.prod isOpen_Ioo)
noncomputable def fXx (N : d9 g)
    {lambda c : ℝ} (aaY : lambda ∈ Ioo (0 : ℝ) 1)
    (hc : |c| < (1 - lambda) * N.epsilon⁻¹) :
    axX N.epsilon ≃ₜ eUW N lambda c := by
  let inc : axX N.epsilon → axX N.epsilon := fun z =>
    (z.1, ⟨lambda * z.2 + c,
      dE2 N.epsilon_pos aaY hc
        ⟨z.2.property.1.le, z.2.property.2.le⟩⟩)
  have hinc : Qu inc := continuous_fst.prodMk
    ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).add
      continuous_const |>.subtype_mk _)
  have hleft (z : axX N.epsilon) :
      btW lambda c (N.dD (N.coordinate (inc z))) =
        (z.1, (z.2 : ℝ)) := by
    rw [N.dD_left]
    exact iv4 aaY.1.ne' c (z.1, z.2)
  have hmap (z : axX N.epsilon) :
      (N.coordinate (inc z) : M) ∈ eUW N lambda c := by
    refine ⟨(N.coordinate (inc z)).property, ?_⟩
    change btW lambda c (N.dD (N.coordinate (inc z))) ∈
      univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
    rw [hleft]
    exact ⟨mem_univ _, z.2.property⟩
  have dcX : Qu (fun x : eUW N lambda c =>
      btW lambda c (N.dD (x : M))) :=
    (gHM lambda c).continuous.comp
      (N.afX.continuousOn.comp_continuous
        continuous_subtype_val (fun x => x.property.1))
  refine {
    toFun := fun z => ⟨N.coordinate (inc z), hmap z⟩
    invFun := fun x => ((btW lambda c (N.dD x)).1,
      ⟨(btW lambda c (N.dD x)).2, x.property.2.2⟩)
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
    rw [lXV aaY.1.ne']
    have h := congrArg (fun y : N.carrier => (y : M))
      (N.dD_right x x.property.1)
    rw [N.cO_eq] at h
    exact h
theorem lXG (N : d9 g)
    {lambda c : ℝ} (aaY : lambda ∈ Ioo (0 : ℝ) 1)
    (hc : |c| < (1 - lambda) * N.epsilon⁻¹) (z : axX N.epsilon) :
    (fXx N aaY hc z : M) =
      N.cO (ayO lambda c (z.1, (z.2 : ℝ))) := by
  exact N.cO_eq _
theorem xv9 (N : d9 g)
    {lambda c : ℝ} (aaY : lambda ∈ Ioo (0 : ℝ) 1)
    (hc : |c| < (1 - lambda) * N.epsilon⁻¹) (z : axX N.epsilon) :
    btW lambda c
        (N.dD (fXx N aaY hc z)) =
      (z.1, (z.2 : ℝ)) := by
  rw [lXG,
    N.cnq
      (dE2 N.epsilon_pos aaY hc
        ⟨z.2.property.1.le, z.2.property.2.le⟩)]
  exact iv4 aaY.1.ne' c _
theorem xv8 (N : d9 g)
    {lambda c : ℝ} (aaY : lambda ∈ Ioo (0 : ℝ) 1)
    (hc : |c| < (1 - lambda) * N.epsilon⁻¹) :
    Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (N.cO ∘ ayO lambda c)
      (univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) := by
  apply N.acz.comp (eUV lambda c).contMDiffOn
  intro z hz
  exact ⟨mem_univ _, dE2 N.epsilon_pos aaY hc
    ⟨hz.2.1.le, hz.2.2.le⟩⟩
theorem xwa (N : d9 g)
    (lambda c : ℝ) :
    Qj (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (btW lambda c ∘ N.dD)
      (eUW N lambda c) := by
  exact (gHM lambda c).comp_contMDiffOn
    (N.afX.mono inter_subset_left)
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
theorem xw9
    {M : Type u} [Qb M] [Qd E₃ M]
    [Qe (𝓡 3) ∞ M]
    {a b : ℝ} (hab : a < b) (F : bY 3 M (Icc a b))
    {g0 : RiemannianMetric 3 M} (N : d9 g0)
    {R : ℝ} (hR : R < N.epsilon⁻¹) (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t ∈ Icc a b, ∀ q : aZ,
      ∀ z1 ∈ Icc (-R) R, ∀ z2 ∈ Icc (-R) R, ∀ j ≤ m, ∀ i l : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
            vh (oP (F.metric t) N.cO)
              (chartAt E₂ q) y i l) (0, z1) -
          iteratedFDeriv ℝ j (fun y =>
            vh (oP (F.metric t) N.cO)
              (chartAt E₂ q) y i l) (0, z2)‖ ≤ B * |z1 - z2| := by
  obtain ⟨B, hB, hbound⟩ := lXL hab F N hR (m + 1)
  refine ⟨B, hB, ?_⟩
  intro t ht q z1 hz1 z2 hz2 j hj i l
  let f : V → ℝ := fun y =>
    vh (oP (F.metric t) N.cO)
      (chartAt E₂ q) y i l
  let K : Set V := ({0} : Set E₂) ×ˢ Icc (-R) R
  have hconvex : Convex ℝ K := (convex_singleton (0 : E₂)).prod (convex_Icc _ _)
  have hsmooth (x : V) (hx : x ∈ K) : Qz ℝ ∞ f x := by
    have mJ : x.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
      ⟨(neg_lt_neg hR).trans_le hx.2.1, hx.2.2.trans_lt hR⟩
    apply (b2g
      (F.metric t) N.acz q i l).contDiffAt
    apply ((chartAt E₂ q).open_target.prod isOpen_Ioo).mem_nhds
    exact ⟨by rw [bfL]; trivial, mJ⟩
  have hdiff (x : V) (hx : x ∈ K) : Qr ℝ (iteratedFDeriv ℝ j f) x :=
    ((hsmooth x hx).of_le (show ((j + 1 : ℕ) : ℕ∞ω) ≤ ∞ from
      by exact_mod_cast le_top)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self j)
  have hderiv (x : V) (hx : x ∈ K) : ‖fderiv ℝ (iteratedFDeriv ℝ j f) x‖ ≤ B := by
    rcases x with ⟨v, z⟩
    have hv : v = 0 := hx.1
    subst v
    rw [norm_fderiv_iteratedFDeriv]
    exact hbound t ht q z hx.2 (j + 1) (by omega) i l
  have h := hconvex.norm_image_sub_le_of_norm_fderiv_le hdiff hderiv
    (show (0, z2) ∈ K from ⟨rfl, hz2⟩) (show (0, z1) ∈ K from ⟨rfl, hz1⟩)
  simpa [Prod.norm_def, Real.norm_eq_abs] using h
theorem pHO {lambda : ℝ} (aaY : lambda ∈ Icc 0 1) :
    ‖bDr lambda‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  have mJ : |lambda * x.2| ≤ |x.2| := by
    rw [abs_mul, abs_of_nonneg aaY.1]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right aaY.2 (abs_nonneg x.2)
  calc
    _ = max ‖x.1‖ |lambda * x.2| := by simp [bDr, Prod.norm_def, Real.norm_eq_abs]
    _ ≤ max ‖x.1‖ |x.2| := max_le_max le_rfl mJ
    _ = 1 * ‖x‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
theorem xxa
    (lambda c : ℝ) (f : V → ℝ) (x : V) (j : ℕ)
    (hc : Qz ℝ ∞ f (aCj lambda c x))
    (h0 : Qz ℝ ∞ f (aCj lambda 0 x)) :
    ‖iteratedFDeriv ℝ j (fun y => f (aCj lambda c y) -
        f (aCj lambda 0 y)) x‖ ≤
      ‖iteratedFDeriv ℝ j f (aCj lambda c x) -
        iteratedFDeriv ℝ j f (aCj lambda 0 x)‖ *
          ‖bDr lambda‖ ^ j := by
  let L := bDr lambda
  let H : V → ℝ := fun y => f (y + (0, c)) - f y
  have aeB : L x + (0, c) = aCj lambda c x := by
    ext <;> simp [L, bDr, aCj]
  have hzero : L x = aCj lambda 0 x := by
    ext <;> simp [L, bDr, aCj]
  have hc' : ContDiffAt ℝ ∞ f (L x + (0, c)) := by rw [aeB]; exact hc
  have h0' : ContDiffAt ℝ ∞ f (L x) := by rw [hzero]; exact h0
  have hshift : Qz ℝ ∞ (fun y : V => f (y + (0, c))) (L x) :=
    hc'.comp (L x) (contDiffAt_id.add contDiffAt_const)
  have nQ : iteratedFDeriv ℝ j H (L x) =
      iteratedFDeriv ℝ j f (aCj lambda c x) -
        iteratedFDeriv ℝ j f (aCj lambda 0 x) := by
    change iteratedFDeriv ℝ j ((fun y : V => f (y + (0, c))) - f) (L x) = _
    rw [iteratedFDeriv_sub_apply (hshift.of_le (by exact_mod_cast le_top))
      (h0'.of_le (by exact_mod_cast le_top)), iteratedFDeriv_comp_add_right, aeB, hzero]
  have heq : (fun y => f (aCj lambda c y) -
      f (aCj lambda 0 y)) = H ∘ L := by
    funext y
    simp [H, L, bDr, aCj]
  rw [heq]
  have h := L.fVg
    ((hshift.sub h0').of_le (by exact_mod_cast le_top) : Qz ℝ (j : ℕ∞ω) H (L x))
  change ‖iteratedFDeriv ℝ j (H ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ j H (L x)‖ * ‖L‖ ^ j at h
  rw [nQ] at h
  exact h
end PoincareMT.Proofs.je
end
section
open Set TopologicalSpace
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.je
open bY.Splitting
theorem xoL
    {M : Type u} [Qb M] [T2Space M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (D : aO g)
    (hC : kD.{u})
    {ι : Type*} (U : ι → Opens M) [∀ i, Qi (U i)]
    (tau : ι → ℝ) (kB : ∀ i, 0 < tau i)
    (F : ∀ i, bY 3 (U i) (Icc (-tau i) 0))
    (d7 : ∀ i (y : U i) (v w : Qc (𝓡 3) y),
      ((F i).metric 0).inner y v w = g.inner y.val v w)
    (yZ : ∀ i t, t ∈ Icc (-tau i) 0 → ∀ y,
      ((F i).connection t).aaO y)
    (p : M) (hscalar : D.aF p ≠ 0)
    (x : M) (v w : Qc (𝓡 3) x)
    (hv : g.inner x v v = 1) (hw : g.inner x w w = 1)
    (hvw : g.inner x v w = 0) (hzero : D.jW x v w v w = 0)
    (hcover : ∀ y : M, ∃ i, p ∈ U i ∧ x ∈ U i ∧ y ∈ U i) :
    ∀ y, at3 D y = 1 := by
  intro y
  obtain ⟨i, hp, hx, hy⟩ := hcover y
  let pi : U i := ⟨p, hp⟩
  let xi : U i := ⟨x, hx⟩
  let yi : U i := ⟨y, hy⟩
  have yA := lV9 D (U i)
    ((F i).connection 0) (d7 i)
  have hpi : ((F i).connection 0).aF pi ≠ 0 := by
    rw [(yA pi).1]
    exact hscalar
  have hxi : ((F i).connection 0).jW xi v w v w = 0 := by
    rw [(yA xi).2.1]
    exact hzero
  have hrank := xoQ hC
    (show -tau i < 0 by linarith [kB i]) (F i) (yZ i)
    pi hpi xi v w ((d7 i xi v v).trans hv)
    ((d7 i xi w w).trans hw) ((d7 i xi v w).trans hvw) hxi yi
  exact (yA yi).2.2.2.2.symm.trans hrank
end PoincareMT.je
end
section
noncomputable section
open Set Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.alE.bnc
open Cylinders
variable {F : kW.{u}} (W : al9 F)
  (L : ∀ t, t ∈ F.lG → t ∈ W.interval →
    a6O 3 (F.slice t).carrier)
  {C : l5.{u}} {origin scale : ℝ} {J : Set ℝ} {U : Set C.carrier}
  (e : rJ F C origin scale J U)
  (htime : ∀ s ∈ J, origin + s / scale ∈ W.interval)
  (anG : ∀ s hs, e.forward s hs '' U ⊆ aUP F (origin + s / scale))
include anG
def l7f : abI (generalized W L) C origin scale J U where
  iO := e.iO
  forward := cb9 W e htime
  inverse := gJM W e
  aa6 := l7g W e htime anG
  yF := pVE W e htime anG
  tA := jXo W e htime anG
  z7 := pVF W e htime anG
  embedding := uO.ya6
    (G := generalized W L) (origin := origin) (scale := scale) (J := J) (X := U)
    e.iO htime
    (fun s hs (x : U) => cb9 W e htime s hs x.val)
    (pVG W L e htime anG)
  aAZ := ya7 W L e htime anG
theorem ya8 (s : ℝ) (hs : s ∈ J) (x : C.carrier) (hx : x ∈ U) :
    (realization W L).forward (origin + s / scale) (htime s hs)
      ((l7f W L e htime anG).forward s hs x) = e.forward s hs x :=
  fZL W e htime anG s hs x hx
theorem ya9 (hU : IsOpen U)
    (s : ℝ) (hs : s ∈ J) (x : C.carrier) (hx : x ∈ U)
    (v w : Qc (𝓡 3) x) :
    (l7f W L e htime anG).abL s hs x v w =
      e.abL s hs x v w :=
  yba W e htime anG hU s hs x hx v w
theorem cJP (hU : IsOpen U) :
    ∃ d : abI (generalized W L) C origin scale J U,
      (∀ s hs x, x ∈ U →
        (realization W L).forward (origin + s / scale) (htime s hs) (d.forward s hs x) =
          e.forward s hs x) ∧
      (∀ s hs x, x ∈ U → ∀ v w : Qc (𝓡 3) x,
        d.abL s hs x v w = e.abL s hs x v w) := by
  exact ⟨l7f W L e htime anG,
    ya8 W L e htime anG,
    ya9 W L e htime anG hU⟩
end PoincareMT.alE.bnc
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ajR
theorem pXA {F : kW.{u}} {t epsilon C : ℝ}
    (S : l5.{u}) (g : RiemannianMetric 3 S.carrier)
    (D : aO g)
    (e : Qf (𝓡 3) (𝓡 3) S.carrier (F.slice t).carrier ∞)
    (he : ame g (F.metric t) e 1) (x : S.carrier)
    (h : ajR F t (e x) epsilon C) :
    (∃ N : d9 g, N.center = x ∧ N.epsilon = epsilon) ∨
    (∃ N : nJ g, x ∈ N.core ∧ N.epsilon = epsilon ∧ N.aan ≤ C) ∨
    (∃ U : Set S.carrier, x ∈ U ∧ U = connectedComponent x ∧
      ∀ y ∈ U, ∀ v w : Qc (𝓡 3) y,
        aO.afl g y v w → 0 < D.oH y v w) ∨
    (∃ N : amn g epsilon, x ∈ N.carrier) := by
  have H : aI5 g (F.metric t) e 1 :=
    Homothety.b4U _ _ _ 1 (by norm_num) he
  cases h with
  | b9 N hcenter =>
    left
    refine ⟨N.b9.boV he H D, ?_, N.aaX⟩
    change e.symm N.b9.center = x
    rw [hcenter, e.symm_apply_apply]
  | cap N hepsilon hconstant _ lP =>
    exact Or.inr (Or.inl ⟨N.boV he H D, lP, hepsilon, hconstant⟩)
  | component N an4 =>
    let K := N.boV he H D
    have hx : x ∈ K.carrier := an4
    refine Or.inr (Or.inr (Or.inl ⟨K.carrier, hx, ?_, K.bPk⟩))
    rw [K.arX] at hx ⊢
    exact connectedComponent_eq hx
  | round N an4 =>
    exact Or.inr (Or.inr (Or.inr ⟨N.boV he, an4⟩))
end PoincareMT.ajR
end
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.aCQ
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {K : agd}
  {g₀ : k5} {I : aPV K g}
  (R : aCQ g₀ I)
theorem pX4 :
    interior (closure (R.at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4))) =
      R.at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4) := by
  have hball : g₀.metric.ball 0 (g₀.s9.radius + 4) =
      Metric.ball 0 R.cKk :=
    adY.bf2 g₀
      (by linarith [g₀.s9.radius_pos])
  have aPA : IsOpen (g₀.metric.ball 0 (g₀.s9.radius + 5)) := by
    rw [adY.bf2 g₀
      (by linarith [g₀.s9.radius_pos])]
    exact Metric.isOpen_ball
  have hopen : IsOpen (R.at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4)) := by
    rw [hball]
    exact R.l8F Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans R.cvo)
  refine Subset.antisymm ?_ (interior_maximal subset_closure hopen)
  intro y hy
  obtain ⟨x, hx, rfl⟩ := R.foI.superset (interior_subset hy)
  have hxc := (R.c2I x (R.cvo hx)).contMDiffAt
    (aPA.mem_nhds (R.cvo hx))
  have hpre := hxc.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hy)
  have hnhds : Metric.closedBall (0 : cZ) R.cKk ∈ 𝓝 x := by
    filter_upwards [hpre, aPA.mem_nhds (R.cvo hx)] with z hz l1R
    obtain ⟨w, hw, heq⟩ := R.foI.superset hz
    have hwz := R.dqo.injOn (R.cvo hw) l1R heq
    exact hwz ▸ hw
  have hxi := mem_interior_iff_mem_nhds.mpr hnhds
  rw [interior_closedBall _ R.jX5.ne'] at hxi
  exact mem_image_of_mem _ (hball ▸ hxi)
theorem pXW :
    frontier (closure (R.at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4))) =
      R.collapse '' I.b9.lK := by
  rw [R.bTK, frontier, frontier, closure_closure, R.pX4]
  have hopen : IsOpen (R.at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4)) := by
    rw [adY.bf2 g₀
      (by linarith [g₀.s9.radius_pos])]
    exact R.l8F Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans R.cvo)
  rw [hopen.interior_eq]
end PoincareMT.aCQ
namespace PoincareMT.alE.Terminal.Gluing
variable {ι : Type u} [Countable ι] {S : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {K : agd}
  {g₀ : k5} (I : ι → aPV K g)
  (R : ∀ i, aCQ g₀ (I i)) (U : Opens S.carrier) (hU : Nonempty U)
  (hd : Pairwise (fun i j => Disjoint ((I i).aAn : Set S.carrier)
    ((I j).aAn : Set S.carrier)))
  (hc : ∀ i, Disjoint (U : Set S.carrier) (I i).b9.lK)
theorem l8K (i : ι) :
    frontier (bQi I R U hU hd hc i).carrier =
      blo I R U hU hd hc i '' ((R i).collapse '' (I i).b9.lK) := by
  let f := blo I R U hU hd hc i
  let C := closure ((R i).at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4))
  have hf := dra I R U hU hd hc i
  have heq : f ⁻¹' frontier (f '' C) = frontier C := by
    rw [hf.isOpenMap.preimage_frontier_eq_frontier_preimage hf.continuous,
      preimage_image_eq _ hf.injective]
  have hsub : frontier (f '' C) ⊆ range f :=
    ((R i).jYf.image hf.continuous).isClosed.frontier_subset.trans
      (image_subset_range _ _)
  have himage := congrArg (fun A => f '' A) heq
  rw [image_preimage_eq_inter_range, inter_eq_left.mpr hsub] at himage
  exact himage.trans (congrArg (fun A => f '' A) (R i).pXW)
theorem ygh (i : ι) :
    closure (interior (bQi I R U hU hd hc i).carrier) =
      (bQi I R U hU hd hc i).carrier := by
  have hf := dra I R U hU hd hc i
  let O := (R i).at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4)
  have hO : IsOpen O := by
    dsimp only [O]
    rw [← (R i).pX4]
    exact isOpen_interior
  have hin : blo I R U hU hd hc i '' O ⊆
      interior (bQi I R U hU hd hc i).carrier :=
    interior_maximal (image_mono subset_closure) (hf.isOpenMap O hO)
  refine Subset.antisymm
    (closure_minimal interior_subset (bQi I R U hU hd hc i).cBG.isClosed) ?_
  exact (image_closure_subset_closure_image hf.continuous).trans (closure_mono hin)
end PoincareMT.alE.Terminal.Gluing
end
end
section
set_option backward.isDefEq.respectTransparency true
universe u
namespace PoincareMT.cm6
variable {g₀ : k5} {S : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {h k : ℝ}
def ygr (C : cm6 g₀ S g h) (hk : h = k) : cm6 g₀ S g k where
  radius := C.radius
  chf := C.chf
  tip := C.tip
  map := C.map
  inverse := C.inverse
  domain := C.domain
  domain_eq := C.domain_eq
  carrier := C.carrier
  image := C.image
  cBG := C.cBG
  homeomorph := C.homeomorph
  eaP := C.eaP
  cuI := C.cuI
  tA := C.tA
  z7 := C.z7
  agA := C.agA
  yF := C.yF
  eaQ := by rw [← hk]; exact C.eaQ
  bTI := by rw [← hk]; exact C.bTI
end PoincareMT.cm6
end
section
noncomputable section
open Set TopologicalSpace Topology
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
abbrev jX7 (j : Option ι) : Type u :=
  Piece U (fun i => {x : (R i).output.carrier // x ≠ (R i).tip}) j
def jX8 : ∀ j, jX7 I R U j → (vY I R U hU hd hc).carrier
  | none => b2w I R U hU hd hc
  | some i => fun x => blo I R U hU hd hc i x.val
def l8E : ∀ j, jX7 I R U j → S.carrier
  | none => Subtype.val
  | some i => fun x => ((R i).drc x).val
theorem pXK (j : Option ι) :
    IsOpenEmbedding (jX8 I R U hU hd hc j) := by
  cases j with
  | none => exact iAN I R U hU hd hc
  | some i =>
    exact (dra I R U hU hd hc i).comp
      isOpen_ne.isOpenEmbedding_subtypeVal
omit [Countable ι] in
theorem pXL (j : Option ι) :
    IsOpenEmbedding (l8E I R U j) := by
  cases j with
  | none => exact U.isOpen.isOpenEmbedding_subtypeVal
  | some i => exact (R i).yfE
variable (ach : Pairwise (fun i j => Disjoint (I i).b9.carrier (I j).b9.carrier))
  (hUn : ∀ i, (U : Set S.carrier) ∩ (I i).b9.carrier = (I i).aAn)
include hUn in
theorem pXM (i : ι) (x : U)
    (y : {y : (R i).output.carrier // y ≠ (R i).tip}) :
    x.val = ((R i).drc y).val ↔
      b2w I R U hU hd hc x = blo I R U hU hd hc i y.val := by
  constructor
  · intro hxy
    have hx : x.val ∈ (I i).aAn := by
      change x.val ∈ ((I i).aAn : Set S.carrier)
      rw [← hUn i]
      refine ⟨x.property, ?_⟩
      rw [hxy]
      exact ((R i).drc y).property
    have hy : y.val = (R i).collapse x.val := by
      have he : (R i).drc y =
          (R i).drc
            ⟨(R i).collapse x.val, (R i).iAP hx⟩ := by
        apply Subtype.ext
        rw [(R i).pXN x.val hx]
        exact hxy.symm
      exact congrArg Subtype.val ((R i).drc.injective he)
    rw [hy]
    exact eWe I R U hU hd hc i x hx
  · intro hxy
    have hx := (jX1 I R U hU hd hc i x).mp ⟨y.val, hxy.symm⟩
    have hy : (R i).collapse x.val = y.val :=
      (dra I R U hU hd hc i).injective
        ((eWe I R U hU hd hc i x hx).symm.trans hxy)
    have he : y = ⟨(R i).collapse x.val, (R i).iAP hx⟩ := Subtype.ext hy.symm
    rw [he, (R i).pXN x.val hx]
include ach hUn in
theorem yfF (i j : Option ι)
    (x : jX7 I R U i) (y : jX7 I R U j) :
    l8E I R U i x = l8E I R U j y ↔
      jX8 I R U hU hd hc i x = jX8 I R U hU hd hc j y := by
  cases i with
  | none =>
    cases j with
    | none =>
      exact (Subtype.ext_iff).symm.trans
        (iAN I R U hU hd hc).injective.eq_iff.symm
    | some j => exact pXM I R U hU hd hc hUn j x y
  | some i =>
    cases j with
    | none =>
      exact eq_comm.trans ((pXM I R U hU hd hc hUn i y x).trans eq_comm)
    | some j =>
      by_cases hij : i = j
      · subst j
        exact (pXL I R U (some i)).injective.eq_iff.trans
          (pXK I R U hU hd hc (some i)).injective.eq_iff.symm
      · constructor
        · intro hxy
          change ((R i).drc x).val =
            ((R j).drc y).val at hxy
          exact False.elim (Set.disjoint_left.mp (ach hij)
            ((R i).drc x).property
            (by rw [hxy]; exact ((R j).drc y).property))
        · intro hxy
          exact False.elim (Set.disjoint_left.mp (jX2 I R U hU hd hc hij)
            ⟨x.val, rfl⟩ ⟨y.val, hxy.symm⟩)
end PoincareMT.alE.Terminal.Gluing
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Filter
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
namespace aTG
variable {P₀ P₁ : aEX}
    {byG bhD : ℝ → l5.{u}}
    {cBL : ∀ t, RiemannianMetric 3 (byG t).carrier}
    {chm : ∀ t, RiemannianMetric 3 (bhD t).carrier}
    {T : ℝ}
structure bDg (A : aTG P₀ byG cBL T)
    (bhD : ℝ → l5.{u})
    (chm : ∀ t, RiemannianMetric 3 (bhD t).carrier)
    (initial : Qf (𝓡 3) (𝓡 3)
      (bhD A.kQ).carrier (byG A.kQ).carrier ∞) where
  aTH : ∀ t : Set.Ico A.kQ T,
    Qf (𝓡 3) (𝓡 3)
      (byG t.1).carrier (bhD t.1).carrier ∞
  fUd : ∀ x,
    aTH ⟨A.kQ, le_rfl, A.ag9⟩ (initial x) = x
  ipL : ∀ (t : Set.Ico A.kQ T)
      (y : (byG t.1).carrier) (v w : Qc (𝓡 3) y),
      (chm t.1).inner (aTH t y)
          (mfderiv (𝓡 3) (𝓡 3) (aTH t) y v)
          (mfderiv (𝓡 3) (𝓡 3) (aTH t) y w) =
        (cBL t.1).inner y v w
noncomputable def bDg.toEvent
    (m13 : avd.{u} 3)
    (A : aTG P₀ byG cBL T)
    {initial : Qf (𝓡 3) (𝓡 3)
      (bhD A.kQ).carrier (byG A.kQ).carrier ∞}
    (D : bDg A bhD chm initial) :
    aTG P₀ bhD chm T := by
  let e := initial
  let he : Qp (𝓡 3) (𝓡 3) ∞ e := initial.isLocalDiffeomorph
  let F := A.aiO.caM e he
      (fun t => ((A.aiO.metric t).atF e he).abj)
  let gEm : ∀ t : Set.Ico A.kQ T,
      Qf (𝓡 3) (𝓡 3)
        (bhD A.kQ).carrier (bhD t.1).carrier ∞ := fun t =>
    e.trans ((A.abr t).trans (D.aTH t))
  have hpre : ∀ t : Set.Ico A.kQ T,
      ame (F.metric t.1) (A.aiO.metric t.1) initial 1 := by
    intro t x v w
    simp only [one_mul]
    change (A.aiO.metric t.1).inner (e x)
        (mfderiv (𝓡 3) (𝓡 3) e x v)
        (mfderiv (𝓡 3) (𝓡 3) e x w) =
      (F.metric t.1).inner x v w
    rfl
  have pm8 : ∀ t : Set.Ico A.kQ T,
      aI5 (F.metric t.1) (A.aiO.metric t.1)
        initial 1 := by
    intro t
    exact m13.bkE _ _ _ _ _ 1 (by norm_num) (hpre t)
  have wCi : ∀ x, gEm ⟨A.kQ, le_rfl, A.ag9⟩ x = x := by
    intro x
    change D.aTH ⟨A.kQ, le_rfl, A.ag9⟩
      (A.abr ⟨A.kQ, le_rfl, A.ag9⟩ (e x)) = x
    rw [A.clU, D.fUd]
  refine {
    kQ := A.kQ
    ayz := A.ayz
    ag9 := A.ag9
    dTK := by
      obtain ⟨y⟩ := A.dTK
      exact ⟨D.aTH ⟨A.kQ, le_rfl, A.ag9⟩ y⟩
    aiO := F
    abr := gEm
    clU := wCi
    bhk := ?_
    bJi := A.bJi
    dcG := ?_
    aRp := A.aRp
    bF7 := A.bF7
    cm8 := ?_
    b14 := ?_ }
  · intro t x v w
    let j := A.abr t
    let k := D.aTH t
    let c := e.trans (j.trans k)
    have hc : (c : (bhD A.kQ).carrier → (bhD t.1).carrier) =
        k ∘ j ∘ e := by
      funext z
      rfl
    change (chm t.1).inner (gEm t x)
        (mfderiv (𝓡 3) (𝓡 3) (gEm t) x v)
        (mfderiv (𝓡 3) (𝓡 3) (gEm t) x w) =
      (F.metric t.1).inner x v w
    rw [show (gEm t : (bhD A.kQ).carrier → (bhD t.1).carrier) = c from rfl, hc,
      mfderiv_comp x
        (k.contMDiff.mdifferentiable (by simp) (j (e x)))
        ((j.contMDiff.comp e.contMDiff).mdifferentiable (by simp) x),
      mfderiv_comp x
        (j.contMDiff.mdifferentiable (by simp) (e x))
        (e.contMDiff.mdifferentiable (by simp) x)]
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
    change (chm t.1).inner (D.aTH t (A.abr t (e x)))
        (mfderiv (𝓡 3) (𝓡 3) (D.aTH t) (A.abr t (e x))
          (mfderiv (𝓡 3) (𝓡 3) (A.abr t) (e x)
            (mfderiv (𝓡 3) (𝓡 3) e x v)))
        (mfderiv (𝓡 3) (𝓡 3) (D.aTH t) (A.abr t (e x))
          (mfderiv (𝓡 3) (𝓡 3) (A.abr t) (e x)
            (mfderiv (𝓡 3) (𝓡 3) e x w))) =
      (F.metric t.1).inner x v w
    rw [D.ipL t (j (e x)) _ _, A.bhk t (e x) _ _]
    rfl
  · apply A.dcG.congr'
    filter_upwards [Ioo_mem_nhdsLT A.ag9] with t ht
    let rt : Set.Ico A.kQ T := ⟨t, ht.1.le, ht.2⟩
    have hi : ame (cBL t) (chm t) (D.aTH rt) 1 := by
      intro x v w
      simpa only [one_mul] using D.ipL rt x v w
    have hv := (m13.bkE (byG t).carrier (bhD t).carrier
      (cBL t) (chm t) (D.aTH rt) 1 (by norm_num) hi).b4V Set.univ
    change m7 (chm t) (D.aTH rt '' Set.univ) =
      ENNReal.ofReal ((1 : ℝ) ^ ((3 : ℝ) / 2)) *
        m7 (cBL t) Set.univ at hv
    rw [image_univ_of_surjective
      (f := (D.aTH rt : (byG t).carrier → (bhD t).carrier))
      (D.aTH rt).surjective,
      Real.one_rpow, ENNReal.ofReal_one, one_mul] at hv
    exact hv.symm
  · intro L hL
    obtain ⟨s, hs0, hs1, hs⟩ := A.cm8 L hL
    refine ⟨s, hs0, hs1, ?_⟩
    intro t ht x
    have H := pm8 ⟨t, hs0.trans ht.1, ht.2⟩
    exact (hs t ht (e x)).trans_eq (by
      simpa only [div_one] using
        H.scalar_eq (F.connection t) (A.aiO.connection t) x)
  · intro t ht x
    have bJj : t ∈ Set.Ico A.kQ T :=
      ⟨A.bF7.1.le.trans ht.1, ht.2⟩
    have he := hpre ⟨t, bJj⟩
    have H := pm8 ⟨t, bJj⟩
    obtain hcover := A.b14 t ht (e x)
    cases hcover with
    | inl ach =>
        obtain ⟨N, hcenter, hepsilon⟩ := ach
        refine Or.inl ⟨N.boV he H (F.connection t), ?_, hepsilon⟩
        change e.symm N.center = x
        rw [hcenter]
        exact e.symm_apply_apply x
    | inr hrest =>
        cases hrest with
        | inl hcap =>
            obtain ⟨N, hx, hepsilon, hconstant⟩ := hcap
            refine Or.inr (Or.inl ⟨N.boV he H (F.connection t), ?_,
              hepsilon, hconstant⟩)
            change e x ∈ N.core
            exact hx
        | inr xO =>
            obtain ⟨U, hx, hU, mo⟩ := xO
            let V : Set (bhD A.kQ).carrier := e ⁻¹' U
            refine Or.inr (Or.inr ⟨V, ?_, ?_, ?_⟩)
            · exact hx
            · change e ⁻¹' U = connectedComponent x
              rw [hU]
              change e.toHomeomorph ⁻¹' connectedComponent (e x) = connectedComponent x
              rw [M48.preimage_connectedComponent e.toHomeomorph]
              exact congrArg connectedComponent (e.symm_apply_apply x)
            · intro y hy v w hpair
              change e y ∈ U at hy
              have ea2 :
                  aO.afl (A.aiO.metric t) (e y)
                    (mfderiv (𝓡 3) (𝓡 3) e y v)
                    (mfderiv (𝓡 3) (𝓡 3) e y w) := by
                simpa only [e, aO.afl,
                  he y v v, he y w w, he y v w, one_mul] using hpair
              have hbound := mo (e y) hy _ _ ea2
              simpa only [e, H.fbi (F.connection t)
                (A.aiO.connection t), div_one] using hbound
@[simp] theorem bDg.toEvent_tMinus
    (m13 : avd.{u} 3)
    (A : aTG P₀ byG cBL T)
    {initial : Qf (𝓡 3) (𝓡 3)
      (bhD A.kQ).carrier (byG A.kQ).carrier ∞}
    (D : bDg A bhD chm initial) :
    (bDg.toEvent m13 A D).kQ = A.kQ := rfl
@[simp] theorem bDg.toEvent_disappearing_start
    (m13 : avd.{u} 3)
    (A : aTG P₀ byG cBL T)
    {initial : Qf (𝓡 3) (𝓡 3)
      (bhD A.kQ).carrier (byG A.kQ).carrier ∞}
    (D : bDg A bhD chm initial) :
    (bDg.toEvent m13 A D).aRp = A.aRp := rfl
@[simp] theorem bDg.toEvent_left_limit_volume
    (m13 : avd.{u} 3)
    (A : aTG P₀ byG cBL T)
    {initial : Qf (𝓡 3) (𝓡 3)
      (bhD A.kQ).carrier (byG A.kQ).carrier ∞}
    (D : bDg A bhD chm initial) :
    (bDg.toEvent m13 A D).bJi = A.bJi := rfl
theorem bDg.toEvent_pre_metric_homothety
    (m13 : avd.{u} 3)
    (A : aTG P₀ byG cBL T)
    {initial : Qf (𝓡 3) (𝓡 3)
      (bhD A.kQ).carrier (byG A.kQ).carrier ∞}
    (D : bDg A bhD chm initial) (t : ℝ) :
    ame ((bDg.toEvent m13 A D).aiO.metric t)
      (A.aiO.metric t) initial 1 := by
  intro x v w
  simp only [one_mul]
  rfl
theorem bDg.toEvent_terminalPolicy
    (m13 : avd.{u} 3)
    (A : aTG P₀ byG cBL T)
    {initial : Qf (𝓡 3) (𝓡 3)
      (bhD A.kQ).carrier (byG A.kQ).carrier ∞}
    (D : bDg A bhD chm initial)
    (policy : cSL A) :
    cSL (bDg.toEvent m13 A D) := by
  exact wCj m13 A (bDg.toEvent m13 A D)
    rfl rfl initial (fun t _ => D.toEvent_pre_metric_homothety m13 A t) policy
end aTG
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem apc.dpF
    {F : kW.{u}} {W : al9 F}
    (H : apc W) (m13 : avd.{u} 3)
    (t : ℝ) (ht : t ∈ H.generalized.interval) (l7 : t ∉ F.lG)
    (x : (H.generalized.slice t).carrier) {epsilon C : ℝ}
    (ae8 : ajR F t (H.history.forward t ht x) epsilon C) :
    aRg (F := H.generalized) t x epsilon C := by
  let e := H.jY6 t ht l7
  have he : ame (H.generalized.metric t) (F.metric t) e 1 := by
    intro y v w
    change (F.metric t).inner (H.history.forward t ht y)
      (mfderiv (𝓡 3) (𝓡 3) (H.history.forward t ht) y v)
      (mfderiv (𝓡 3) (𝓡 3) (H.history.forward t ht) y w) =
        1 * (H.generalized.metric t).inner y v w
    rw [one_mul]
    exact H.history.amg t ht y v w
  have K := m13.bkE _ _ (H.generalized.metric t) (F.metric t)
    e 1 zero_lt_one he
  cases ae8 with
  | b9 N hcenter => exact H.ytg ht N l7 C x hcenter
  | cap N hepsilon hconstant _ lP =>
    exact .cap (N.boV he K (H.generalized.connection t))
      hepsilon hconstant rfl lP
  | component N hx =>
    exact .component (N.boV he K (H.generalized.connection t)) hx
  | round N hx => exact .round (N.boV he) hx
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aC8
variable {F : kW.{u}} (E : aC8 F)
noncomputable def dS7 (m13 : avd.{u} 3)
    (t : ℝ) (ht : t ∈ F.vO) {epsilon : ℝ}
    (N : bfY F t epsilon) : bfY E.extended t epsilon := by
  let e := (E.identify t ht).symm
  let K := N.b9.boV (E.fkW t ht)
    (E.maO m13 t ht) (E.extended.connection t)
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
theorem lCL (m13 : avd.{u} 3)
    (t : ℝ) (ht : t ∈ F.vO) {epsilon : ℝ}
    (N : bfY F t epsilon) :
    (E.dS7 m13 t ht N).b9.center = E.identify t ht N.b9.center := rfl
theorem dpF (m13 : avd.{u} 3)
    (t : ℝ) (ht : t ∈ F.vO) (x : (F.slice t).carrier) (epsilon C : ℝ)
    (h : ajR F t x epsilon C) :
    ajR E.extended t (E.identify t ht x) epsilon C := by
  let e := (E.identify t ht).symm
  have he : ame (E.extended.metric t) (F.metric t) e 1 :=
    E.fkW t ht
  have H : aI5 (E.extended.metric t) (F.metric t) e 1 :=
    E.maO m13 t ht
  cases h with
  | b9 N hcenter =>
    exact .b9 (E.dS7 m13 t ht N)
      ((E.lCL m13 t ht N).trans (congrArg (E.identify t ht) hcenter))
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
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.M04
export PoincareMT.aaH (dA9)
end PoincareMT.M04
namespace PoincareMT.M04
export PoincareMT.aaH (bcl)
end PoincareMT.M04
namespace PoincareMT.M13
export PoincareMT.aDq.aXs (eVl)
end PoincareMT.M13
namespace PoincareMT.Proofs.wI
private theorem ykn {n : ℕ} {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (x : M) {r : ℝ} (hr : 0 < r) : x ∈ g.ball x r := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change Manifold.riemannianEDist (𝓡 n) x x < ENNReal.ofReal r
  simpa only [Manifold.riemannianEDist_self] using ENNReal.ofReal_pos.mpr hr
theorem pLR {F : kW.{u}}
    {W : al9 F} (H : apc W)
    {t r : ℝ} (ht : t ∈ H.generalized.interval)
    (x : (H.generalized.slice t).carrier) (hr : 0 < r)
    (alI : (F.metric t).ball (H.history.forward t ht x) r ⊆ aUP F t) :
    Qh (closure ((H.generalized.metric t).ball x (r / 2))) := by
  have kL : (F.metric t).ball (H.history.forward t ht x) r ⊆
      range (H.history.forward t ht) := by
    simpa only [H.b2n] using alI
  have kF : (F.metric t).ball (H.history.forward t ht x) (r / 2) ⊆
      range (H.history.forward t ht) := by
    intro y hy
    apply kL
    exact hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have hcompact : Qh
      (closure ((F.metric t).ball (H.history.forward t ht x) (r / 2))) :=
    (F.aLV t (W.afN (H.aPg ▸ ht))).of_isClosed_subset
      isClosed_closure (subset_univ _)
  have hsubset : closure ((F.metric t).ball (H.history.forward t ht x) (r / 2)) ⊆
      range (H.history.forward t ht) :=
    (M04.dA9 (F.metric t)
      (H.history.forward t ht x) hr).trans kL
  rw [(H.history.az5 t ht).isEmbedding.closure_eq_preimage_closure_image,
    H.history.jTw t ht x (r / 2) kF]
  exact (H.history.az5 t ht).isEmbedding.isInducing.isCompact_preimage'
    hcompact hsubset
private theorem ixc {F : kW.{u}}
    {G : uO.{u}} (H : aG8 G F)
    {s t : ℝ} (hs : s ∈ G.interval) (ht : t ∈ G.interval)
    {x : (G.slice s).carrier} {y : (G.slice t).carrier} (hst : s = t)
    (h : HEq (H.forward s hs x) (H.forward t ht y)) : HEq x y := by
  subst t
  exact heq_of_eq ((H.az5 s hs).injective (eq_of_heq h))
theorem yko (P : aBn.{u})
    {F : kW.{u}} {O : adG F}
    (D : bcN F O) : Nonempty (ccb D) := by
  obtain ⟨R⟩ := P.jUF D.window
  have ht : D.time ∈ R.history.generalized.interval := by
    rw [R.history.aPg]
    exact ⟨D.cylinder.pYo D.radius_pos |>.le, le_rfl⟩
  have alI := D.cylinder.l0r D.center D.radius_pos D.based
  have hx := ykn (F.metric D.time) D.center D.radius_pos
  obtain ⟨x, hx⟩ : D.center ∈ range (R.history.history.forward D.time ht) := by
    rw [R.history.b2n]
    exact alI hx
  have hJ : Icc (-(D.radius / 2) ^ 2) 0 ⊆ Icc (-D.radius ^ 2) 0 := by
    intro s hs
    constructor
    · nlinarith [hs.1, sq_nonneg D.radius]
    · exact hs.2
  let U := (F.metric D.time).ball (R.history.history.forward D.time ht x) (D.radius / 2)
  have hU : U ⊆ (F.metric D.time).ball D.center D.radius := by
    intro y hy
    rw [← hx]
    exact hy.trans_le (ENNReal.ofReal_le_ofReal (half_le_self D.radius_pos.le))
  let e := D.cylinder.restrict hJ ordConnected_Icc hU
  have htime (s : ℝ) (hs : s ∈ Icc (-(D.radius / 2) ^ 2) 0) :
      D.time + s / 1 ∈ R.history.generalized.interval := by
    rw [R.history.aPg]
    have hn := F.ao7 (e.afN ⟨s, hs, rfl⟩)
    exact ⟨hn, by simpa using hs.2⟩
  have hreg (s : ℝ) (hs : s ∈ Icc (-(D.radius / 2) ^ 2) 0) :
      e.forward s hs '' U ⊆
        aUP F (D.time + s / 1) := by
    rintro y ⟨z, hz, rfl⟩
    exact (D.cylinder.jUC
      (half_pos D.radius_pos) (half_lt_self D.radius_pos) hs).choose_spec
        ⟨z, hU hz, rfl⟩
  obtain ⟨d, hd, _⟩ := R.history.cJP (F.slice D.time) D.time 1
    (Icc (-(D.radius / 2) ^ 2) 0) U
    (M04.bcl _ _ _) htime e hreg
  let c := R.history.history.pLQ D.time ht x (D.radius / 2) d
  have hmaps (y : (R.history.generalized.slice D.time).carrier)
      (hy : y ∈ (R.history.generalized.metric D.time).ball x (D.radius / 2)) :
      R.history.history.forward D.time ht y ∈ U :=
    R.history.history.ixf D.time ht x (D.radius / 2) ⟨y, hy, rfl⟩
  have hb : ∀ h y,
      y ∈ (R.history.generalized.metric D.time).ball x (D.radius / 2) →
      c.aaF 0 h y = (⟨D.time, y⟩ : R.history.generalized.point) := by
    intro h y hy
    apply Sigma.ext (by simp [abI.aaF])
    apply ixc R.history.history (htime 0 h) ht (by simp)
    exact (heq_of_eq (hd 0 h _ (hmaps y hy))).trans
      (D.based (hJ h) _ (hU (hmaps y hy)))
  have hc : ∀ s hs y,
      y ∈ (R.history.generalized.metric D.time).ball x (D.radius / 2) →
      R.history.generalized.aPX (c.aaF s hs y) ≤ (D.radius / 2)⁻¹ ^ 2 := by
    intro s hs y hy
    have hp := R.history.dqx (D.time + s / 1) (htime s hs)
      (d.forward s hs (R.history.history.forward D.time ht y))
    rw [hd s hs _ (hmaps y hy)] at hp
    change (R.history.generalized.connection (D.time + s / 1)).iQ
      (d.forward s hs (R.history.history.forward D.time ht y)) ≤ _
    rw [← hp]
    apply (D.curvature s (hJ hs) _ (hU (hmaps y hy))).trans
    exact pow_le_pow_left₀ (inv_nonneg.mpr D.radius_pos.le)
      (inv_le_inv₀ D.radius_pos (half_pos D.radius_pos) |>.2
        (half_le_self D.radius_pos.le)) 2
  refine ⟨{
    e9 := R
    agF := ht
    center := x
    bfG := hx
    cylinder := c
    afN := ?_
    based := hb
    curvature := hc
    dBv := ?_
  }⟩
  · intro s hs
    have h := htime (s - D.time) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simpa only [div_one, add_sub_cancel] using h
  · have hcompact := pLR R.history ht x D.radius_pos
      (by simpa only [hx] using alI)
    change IsCompact (closure
      ((R.geometry.realization.slices D.time).abN.ball
        ((R.geometry.ag2 D.time).identification x) (D.radius / 2)))
    rw [← M13.eVl R.geometry P.m13 D.time x (D.radius / 2)]
    convert! hcompact.image (R.geometry.ag2 D.time).identification.continuous
      using 1
    exact ((R.geometry.ag2 D.time).identification.toHomeomorph.image_closure
      ((R.history.generalized.metric D.time).ball x (D.radius / 2))).symm
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.Proofs.wI.l9z.compact PoincareMT.Proofs.wI.l9z.topology
open Set Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.M04
end PoincareMT.M04
open PoincareMT.aaH
namespace PoincareMT.Proofs.wI
open PoincareMT.M04
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {J : Set ℝ}
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem gHf [CompactSpace M]
    (F : bY 3 M J) {a : ℝ} (ha : a ∈ J)
    {S : Set M} (hS : IsClosed S)
    (hpos : ∀ y ∈ S, ∀ u v : Qc (𝓡 3) y,
      aO.afl (F.metric a) y u v →
        0 < (F.connection a).oH y u v) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ S, ∀ u v : Qc (𝓡 3) y,
      c * aj1 (F.metric a) y u v ≤ (F.connection a).jW y u v u v := by
  classical
  obtain ⟨P⟩ := iuY F
  let C := P.point ⁻¹' S
  let : CompactSpace C :=
    isCompact_iff_compactSpace.mp (hS.preimage P.ivF).isCompact
  let q : C → ℝ := fun z =>
    (F.connection a).jW (P.point z.1) (P.left z.1) (P.right z.1)
      (P.left z.1) (P.right z.1) /
      aj1 (F.metric a) (P.point z.1) (P.left z.1) (P.right z.1)
  have hG (z : C) :
      0 < aj1 (F.metric a) (P.point z.1) (P.left z.1) (P.right z.1) :=
    cAr (F.metric a) _ _ _ (P.independent z.1)
  have hqc : Qu q := P.gHh.comp_continuous
    (continuous_const.prodMk continuous_subtype_val) (fun z => ⟨ha, mem_univ z.1⟩)
  have hqpos (z : C) : 0 < q z := div_pos
    (pE3 (F.connection a) (P.point z.1)
      (hpos _ z.2) _ _ (P.independent z.1)) (hG z)
  by_cases hC : Nonempty C
  · let : Nonempty C := hC
    obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty : (univ : Set C).Nonempty)
      hqc.continuousOn
    refine ⟨q z, hqpos z, P.ivG S a (q z) ?_⟩
    intro w hw
    exact (le_div_iff₀ (hG ⟨w, hw⟩)).mp (hz (mem_univ ⟨w, hw⟩))
  · have : IsEmpty C := not_nonempty_iff.mp hC
    refine ⟨1, zero_lt_one, P.ivG S a 1 ?_⟩
    intro z hz
    exact isEmptyElim (⟨z, hz⟩ : C)
def yk3 (F : bY 3 M J)
    {a b : ℝ} (hab : a < b) (hI : Icc a b ⊆ J) : bY 3 M (Icc 0 (b - a)) where
  metric s := F.metric (a + s)
  connection s := F.connection (a + s)
  interval := ordConnected_Icc
  nontrivial := ⟨0, ⟨le_rfl, (sub_pos.mpr hab).le⟩,
    b - a, ⟨(sub_pos.mpr hab).le, le_rfl⟩, (sub_pos.mpr hab).ne⟩
  smooth := by
    have hs : Qk (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (fun p : ℝ × M => (a + p.1, p.2)) :=
      (contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd
    exact F.smooth.comp hs.contMDiffOn (fun p hp =>
      ⟨hI ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩)
  equation s hs x u v := by
    have htime : a + s ∈ J := hI ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hshift : HasDerivWithinAt (fun t : ℝ => a + t) 1 (Icc 0 (b - a)) s := by
      simpa only [id_eq] using ((hasDerivAt_id s).const_add a).hasDerivWithinAt
    have h := (F.equation (a + s) htime x u v).comp s hshift
      (fun t ht => hI ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    convert! h using 1
    simp only [mul_one]
theorem jST
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    (F : bY 3 M J) {a b c : ℝ} (hab : a < b) (hc : 0 ≤ c)
    (hI : Icc a b ⊆ J) {S : Set M} (hSopen : IsOpen S) (aNE : IsClosed S)
    (oC : ∀ y ∈ S, ∀ u v : Qc (𝓡 3) y,
      c * aj1 (F.metric a) y u v ≤ (F.connection a).jW y u v u v) :
    ∀ t ∈ Icc a b, ∀ y ∈ S, ∀ u v : Qc (𝓡 3) y,
      c * aj1 (F.metric t) y u v ≤ (F.connection t).jW y u v u v := by
  let F0 := yk3 F hab hI
  have hi : ∀ y ∈ S, ∀ u v : Qc (𝓡 3) y,
      c * aj1 (F0.metric 0) y u v ≤ (F0.connection 0).jW y u v u v := by
    change ∀ y ∈ S, ∀ u v : TangentSpace (𝓡 3) y,
      c * aj1 (F.metric (a + 0)) y u v ≤
        (F.connection (a + 0)).jW y u v u v
    exact (congrArg (fun t => ∀ y ∈ S, ∀ u v : Qc (𝓡 3) y,
      c * aj1 (F.metric t) y u v ≤ (F.connection t).jW y u v u v)
      (add_zero a)).mpr oC
  intro t ht y hy u v
  have h := yk2 (sub_pos.mpr hab) hc F0 hSopen aNE
    hi (t - a) ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩ y hy u v
  have heq : a + (t - a) = t := by ring
  change c * aj1 (F.metric (a + (t - a))) y u v ≤
    (F.connection (a + (t - a))).jW y u v u v at h
  rwa [heq] at h
theorem pZt
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    (F : bY 3 M J) {a : ℝ} (ha : a ∈ J) (x : M)
    (hpos : ∀ y ∈ connectedComponent x, ∀ u v : Qc (𝓡 3) y,
      aO.afl (F.metric a) y u v →
        0 < (F.connection a).oH y u v) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ J, a ≤ t → ∀ y ∈ connectedComponent x,
      ∀ u v : Qc (𝓡 3) y,
        c * aj1 (F.metric t) y u v ≤ (F.connection t).jW y u v u v := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) M
  have hC := isClopen_connectedComponent (x := x)
  obtain ⟨c, hc, oC⟩ := gHf F ha hC.isClosed hpos
  refine ⟨c, hc, ?_⟩
  intro t ht hat
  rcases lt_or_eq_of_le hat with hlt | rfl
  · exact jST F hlt hc.le
      (F.interval.out ha ht) hC.isOpen hC.isClosed oC t ⟨hat, le_rfl⟩
  · exact oC
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.wI
def ykm {n : ℕ} {auO l0 V : ℝ}
    (U : bvJ.{u} n auO l0 V)
    (k : ℝ) (hk : 0 < k) (hkU : k ≤ U.kappa) :
    bvJ.{u} n auO l0 V where
  jAG := U.jAG
  jAH := U.jAH
  jAI := U.jAI
  kappa := k
  aqS := hk
  estimate := by
    intro X _ time I G T x E r J C _ _ _ _ _ B Q
    exact (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hkU (pow_nonneg B.radius_pos.le n))).trans
        (U.estimate X time I G T x E r J C B Q)
noncomputable def pZa {auO l0 V : ℝ}
    (U : bvJ.{u} 3 auO l0 V)
    (cCI : ℝ) (eWi : 0 < cCI) :
    bvJ.{u} 3 auO l0 V :=
  ykm U (min U.kappa (8 * cCI))
    (lt_min U.aqS (mul_pos (by norm_num) eWi)) (min_le_left _ _)
theorem pZb {K : agd}
    (p : afC K) {auO l0 V : ℝ}
    (U : bvJ.{u} 3 auO l0 V)
    (cCI : ℝ) (eWi : 0 < cCI) :
    dFK p (pZa U cCI eWi) ≤ cCI := by
  apply (pZc p _).trans
  change min U.kappa (8 * cCI) / 8 ≤ cCI
  have h := min_le_right U.kappa (8 * cCI)
  linarith
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
namespace PoincareMT.Proofs.wI
noncomputable def cCw (B r : ℝ) : ℝ := r / (32 * B)
theorem pNf {B r : ℝ} (hB : 1 ≤ B) (hr : 0 < r) :
    0 < cCw B r :=
  div_pos hr (mul_pos (by norm_num) (zero_lt_one.trans_le hB))
theorem pNg {B r : ℝ} (hB : 1 ≤ B) (hr : 0 < r) :
    cCw B r ≤ r := by
  unfold cCw
  apply (div_le_iff₀ (by positivity : 0 < 32 * B)).mpr
  nlinarith
theorem pNj {B r : ℝ} (hB : 1 ≤ B) (hr : 0 < r) :
    2 * cCw B r ≤ r / (8 * B) := by
  have am1 : 0 < B := zero_lt_one.trans_le hB
  unfold cCw
  field_simp
  nlinarith
theorem pNi {B r : ℝ} (hB : 1 ≤ B) (hr : 0 < r) :
    cCw B r ^ 2 ≤ r ^ 2 / (64 * B) := by
  have am1 : 0 < B := zero_lt_one.trans_le hB
  unfold cCw
  apply (le_div_iff₀ (by positivity : 0 < 64 * B)).mpr
  field_simp
  nlinarith [sq_nonneg r, mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hB)]
theorem pNk {B r : ℝ}
    (hB : 1 ≤ B) (hr : 0 < r) :
    52 * r⁻¹ ^ 2 ≤ (cCw B r)⁻¹ ^ 2 := by
  have b9g : 1 ≤ B ^ 2 := one_le_pow₀ hB
  have hi : 0 ≤ r⁻¹ ^ 2 := (sq_pos_of_pos (inv_pos.mpr hr)).le
  have hmul := mul_le_mul_of_nonneg_right b9g hi
  have hinv : (cCw B r)⁻¹ = 32 * B * r⁻¹ := by
    simp [cCw, div_eq_mul_inv]
  rw [hinv, mul_pow, mul_pow]
  nlinarith only [hi, hmul]
end PoincareMT.Proofs.wI
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.Proofs.wI
open Poincare.Geometry.Riemannian.akh
noncomputable def b6X : RiemannianMetric 2 aZ :=
  ac3 (ady 2) 2 (by norm_num)
noncomputable def pZy : aO b6X :=
  asA (ady 2) (ady 2).abj
    2 (by norm_num)
noncomputable def cCp : ℝ :=
  cbJ.toReal / (2 * Real.pi + 1) ^ 2
theorem ivD : 0 < cCp :=
  div_pos pfW (sq_pos_of_pos (by positivity))
theorem ylb (x : aZ)
    (v : Qc (𝓡 2) x) : 0 ≤ pZy.e4 x v v := by
  let g := ady 2
  let D := g.abj
  have adH (u w : Qc (𝓡 2) x) : 0 ≤ D.jW x u w u w := by
    rw [kIf, g.symm x w u]
    apply sub_nonneg.mpr
    let : Bundle.RiemannianBundle (Qc (𝓡 2) : aZ → Type _) :=
      ⟨g.toRiemannianMetric⟩
    exact real_inner_mul_inner_self_le u w
  change 0 ≤ (asA g D 2 (by norm_num)).e4 x v v
  rw [dj1]
  exact Finset.sum_nonneg fun i _ => adH v (g.orthonormalBasis x i)
theorem ylc (q : aZ) :
    b6X.ball q (2 * Real.pi + 1) = univ := by
  apply eq_univ_of_forall
  intro y
  change b6X.edist q y < ENNReal.ofReal (2 * Real.pi + 1)
  rw [b6X, beT,
    cGd (by norm_num),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
  have yT : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hangle : Real.arccos (1 - dist q y ^ 2 / 2) ≤ Real.pi :=
    Real.arccos_le_pi _
  have hmul := mul_le_mul_of_nonneg_left hangle (Real.sqrt_nonneg 2)
  have hpi := mul_le_mul_of_nonneg_right yT Real.pi_pos.le
  linarith
theorem pGX (q : aZ) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) :
    ENNReal.ofReal (cCp * a ^ 2) ≤
      fks (b6X.ball q a) := by
  let R := 2 * Real.pi + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have haR : a ≤ R := ha1.trans (by dsimp [R]; linarith [Real.pi_pos])
  have h := b6X.gqh q
    (by norm_num : 1 ≤ 2) (by positivity : 0 < R + 1) (le_refl (0 : ℝ))
    isClosed_closure.isCompact pZy
    (fun x _ v => by simpa using ylb x v)
    ha haR (by linarith : R < R + 1)
  rw [show b6X.ball q R = univ from ylc q] at h
  have aeW : b6X.e6 univ = cbJ := rfl
  rw [aeW, RiemannianMetric.c7h (by norm_num : 1 ≤ 2),
    RiemannianMetric.c7h (by norm_num : 1 ≤ 2)] at h
  have hw := RiemannianMetric.bzK 2
  have heq : (ENNReal.ofReal (RiemannianMetric.axf 2 * a ^ 2) /
      ENNReal.ofReal (RiemannianMetric.axf 2 * R ^ 2)) *
        cbJ =
      ENNReal.ofReal (cCp * a ^ 2) := by
    rw [← ENNReal.ofReal_div_of_pos (mul_pos hw (sq_pos_of_pos hR)),
      ← ENNReal.ofReal_toReal jLw.ne,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold cCp
    change _ = cbJ.toReal / R ^ 2 * a ^ 2
    field_simp [hw.ne', hR.ne']
  rw [heq] at h
  exact h
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter MeasureTheory
open scoped ENNReal Manifold ContDiff Topology
namespace PoincareMT.Proofs.wI
theorem yla {n : ℕ} {K r s : ℝ}
    (hK : 0 ≤ K) (hr : 0 ≤ r) (hrs : r ≤ s) :
    RiemannianMetric.akE n K r ≤ RiemannianMetric.akE n K s := by
  unfold RiemannianMetric.akE
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (Nat.cast_nonneg n) (RiemannianMetric.cF1 n))
  exact intervalIntegral.integral_mono_interval (le_refl (0 : ℝ)) hr hrs
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      pow_nonneg (RiemannianMetric.d2E hK ht.1.le) _)
    (RiemannianMetric.d2D n K 0 s)
theorem lXj
    {n : ℕ} {M : Type*} [Qb M] [T3Space M]
    [Qg M] [Ql M] [SecondCountableTopology M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (p : M) (hn : 1 ≤ n) {R K s : ℝ}
    (hK : 0 ≤ K) (hs : 0 < s) (hsR : s ≤ R)
    (hcompact : Qh (closure (g.ball p R))) (D : aO g)
    (m5 : ∀ x ∈ g.ball p R, ∀ v : Qc (𝓡 n) x,
      -(((n : ℝ) - 1) * K) * g.inner x v v ≤ D.e4 x v v) :
    (ENNReal.ofReal (RiemannianMetric.akE n K s) /
        ENNReal.ofReal (RiemannianMetric.akE n K R)) *
      g.e6 (g.ball p R) ≤ g.e6 (g.ball p s) := by
  have hR := hs.trans_le hsR
  rcases hsR.eq_or_lt with aap | hsR
  · subst R
    have hpos := ENNReal.ofReal_pos.mpr (RiemannianMetric.bl1 hn hK hs)
    rw [ENNReal.div_self hpos.ne' ENNReal.ofReal_ne_top, one_mul]
  let u : ℕ → ℝ := fun j => R - (R - s) / ((j : ℝ) + 1)
  have hu (j : ℕ) : s ≤ u j ∧ u j < R := by
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hdiv : (R - s) / ((j : ℝ) + 1) ≤ R - s := by
      apply (div_le_iff₀ hj).mpr
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have afme := div_pos (sub_pos.mpr hsR) hj
    constructor <;> dsimp [u] <;> linarith
  have cYj : Monotone u := by
    intro j k hjk
    have hcast : (j : ℝ) ≤ k := by exact_mod_cast hjk
    have hdiv := div_le_div_of_nonneg_left (sub_nonneg.mpr hsR.le)
      (by positivity : (0 : ℝ) < (j : ℝ) + 1) (by linarith : (j : ℝ) + 1 ≤ k + 1)
    dsimp [u]
    linarith
  have k6l : Tendsto u atTop (𝓝 R) := by
    have h := (tendsto_const_nhds (x := R)).sub
      ((tendsto_const_nhds (x := R - s)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    simpa only [mul_zero, sub_zero, one_div, ← div_eq_mul_inv] using h
  have ahJ : Monotone (fun j => g.ball p (u j)) := by
    intro j k hjk x hx
    exact hx.trans_le (ENNReal.ofReal_le_ofReal (cYj hjk))
  have hunion : (⋃ j, g.ball p (u j)) = g.ball p R := by
    ext x
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, hx⟩
      exact hx.trans_le (ENNReal.ofReal_le_ofReal (hu j).2.le)
    · intro hx
      have hlt : g.edist p x < ENNReal.ofReal R := hx
      have ae3 := ((ENNReal.continuous_ofReal.tendsto R).comp k6l).eventually
        (Ioi_mem_nhds hlt)
      obtain ⟨j, hj⟩ := ae3.exists
      exact mem_iUnion.mpr ⟨j, hj⟩
  rw [← hunion, ahJ.measure_iUnion, ENNReal.mul_iSup]
  apply iSup_le
  intro j
  have acM := g.gqh p hn hR hK
    hcompact D m5 hs (hu j).1 (hu j).2
  apply le_trans _ acM
  apply mul_le_mul' _ le_rfl
  apply ENNReal.div_le_div_left
  exact ENNReal.ofReal_le_ofReal
    (yla hK (hs.le.trans (hu j).1) (hu j).2.le)
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
universe u
namespace PoincareMT.Proofs.wI
theorem b2q {K : agd}
    {p : afC K} {F : kW.{u}}
    (O : adG F)
    (aPF : F.n5 = p.setup.n5) :
    HEq (O.aUS aPF).anT p.setup.anT := by
  exact eqRec_heq _ _
theorem yi2 {g0 : k5}
    (P : bTO.{u} g0) {K : agd}
    (bsQ : P.dTO.constants = K)
    (p : afC K)
    (aPF : p.setup.n5 = g0)
    (nO : ℝ) (hr : 0 < nO) (akr : nO ≤ p.r (Fin.last p.i))
    (A eta theta : ℝ) (hA : 0 < A) (jh : 0 < eta)
    (lX : 0 < theta) (chP : theta < 1) :
    ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
      ∀ (F : kW.{u}) (O : adG F),
        bMw p O →
        ∀ old : apF p F O,
          ayj F → ai7 F →
          aJk p F O nO cutoff →
          apl F (abg O) nO →
          (∀ t ∈ abg O ∩ aOG p,
            F.parameters.delta t ≤ cutoff) →
          cCv p O old A eta theta := by
  subst K
  obtain ⟨aKn, hdelta, daK⟩ :=
    P.lKI p nO aPF hr akr A eta theta
      hA jh lX chP
  refine ⟨min (p.Delta (Fin.last p.i)) aKn,
    lt_min (p.cna _) hdelta, min_le_left _ _, ?_⟩
  intro F O hO old aGd aLl next ae8 overlap
  have lZN : aJk p F O nO aKn := {
    r_eq := next.r_eq
    bcC := fun t ht => (next.bcC t ht).trans (min_le_right _ _)
    h_eq := next.h_eq
  }
  have lZO : ∀ t ∈ abg O ∩ aOG p,
      F.parameters.delta t ≤ aKn :=
    fun t ht => (overlap t ht).trans (min_le_right _ _)
  have scales := old.eTx hO.2 akr lZN lZO
  have lZP : cbR p.setup F
      (O.aUS old.alW)
      (wO (p.i - 1)) nO aKn := {
    alW := scales.alW
    aZ0 := scales.aZ0
    aaX := scales.aaX
    C_eq := scales.C_eq
    iqh := scales.iqh
    bcC := scales.bcC
    h_eq := scales.h_eq
  }
  intro t hT _ ht hstart j
  have yi3 : F.parameters.delta t ≤ aKn :=
    scales.bcC t ⟨ht, hstart⟩
  exact daK F (O.aUS old.alW)
    (b2q O old.alW)
    lZP aGd aLl ae8 t hT ht hstart yi3 j
theorem l0j
    (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p)
    (nO : ℝ) (hr : 0 < nO) (akr : nO ≤ p.r (Fin.last p.i))
    (A eta theta : ℝ) (hA : 0 < A) (jh : 0 < eta)
    (lX : 0 < theta) (chP : theta < 1) :
    ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
      ∀ (F : kW.{u}) (O : adG F),
        bMw p O →
        ∀ old : apF p F O,
          ayj F → ai7 F →
          aJk p F O nO cutoff →
          apl F (abg O) nO →
          (∀ t ∈ abg O ∩ aOG p,
            F.parameters.delta t ≤ cutoff) →
          cCv p O old A eta theta := by
  apply yi2 S.apM S.gH8 p
    (by simpa only [hp.ayk] using S.brb) nO hr akr
    A eta theta hA jh lX chP
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
noncomputable def bcJ (S : afB.{u}) : ℝ :=
  max S.setup.C (max S.aiz.cnL.dER
    S.aiz.cnL.dUE)
theorem exy (S : afB.{u}) :
    0 < bcJ S :=
  S.setup.C_pos.trans_le (le_max_left _ _)
theorem jUY (S : afB.{u})
    (F : kW.{u}) (t : ℝ) (x : (F.slice t).carrier)
    (ae8 : ajR F t x F.parameters.epsilon S.setup.C)
    (mo : ¬ auT F t x) :
    bhI (F.metric t) (F.connection t) x
      (bcJ S) := by
  have hC : S.setup.C ≤ bcJ S := le_max_left _ _
  have ach : S.aiz.cnL.dER ≤ bcJ S :=
    (le_max_left _ _).trans (le_max_right _ _)
  have aeV : S.aiz.cnL.dUE ≤ bcJ S :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hmono {B : ℝ} (hB : B ≤ bcJ S)
      (h : bhI (F.metric t) (F.connection t) x B) :
      bhI (F.metric t) (F.connection t) x
        (bcJ S) :=
    ⟨h.1,
      h.2.1.trans (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg h.1.le _)),
      h.2.2.trans (mul_le_mul_of_nonneg_right hB (sq_nonneg _))⟩
  cases ae8 with
  | b9 N hcenter =>
      have cQ : N.b9.epsilon ≤ 1 / 200 :=
        N.aaX.le.trans F.parameters.a3g
      have h := S.aiz.cnL.b9 (F.metric t) (F.connection t)
        N.b9 cQ
      rw [hcenter] at h
      exact hmono ach h
  | cap N _ hconstant aeS hx =>
      have bDp : x ∈ N.carrier := by
        rw [N.ar6] at hx
        have hclosed := interior_subset hx
        rw [N.al8] at hclosed
        exact hclosed.1
      have hR := N.ahx x bDp
      obtain ⟨pEs, e8B, oR⟩ := N.aND
      obtain ⟨pEt, eTO, aoC⟩ := N.aUC
      have hg := oR x bDp
      have he := aoC x bDp
      rw [aeS] at hR hg he
      exact ⟨hR,
        hg.trans (mul_le_mul_of_nonneg_right
          ((e8B.le.trans hconstant).trans hC) (Real.rpow_nonneg hR.le _)),
        he.trans (mul_le_mul_of_nonneg_right
          ((eTO.le.trans hconstant).trans hC) (sq_nonneg _))⟩
  | component N hx =>
      have ecL : x ∈ connectedComponent N.basepoint := by
        rwa [← N.arX]
      have xO : connectedComponent x = N.carrier :=
        (connectedComponent_eq ecL).symm.trans N.arX.symm
      exact (mo (by
        intro y hy v w hvw
        exact N.bPk y (xO ▸ hy) v w hvw)).elim
  | round N hx =>
      exact hmono aeV
        (S.aiz.cnL.round (F.metric t) (F.connection t)
          F.parameters.epsilon N F.parameters.a3g x hx)
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem pLZ {T S Q : ℝ} {x y : G.Point}
    (p : zH G T 0 S x y) (hQ : 0 ≤ Q)
    (aby : 3 < (Q / 16 - 6) * S)
    (hscalar : ∀ s ∈ Icc 0 S,
      -6 ≤ afA G.wC (p.curve s))
    (afT : ag5 G p ≤ 3 * Real.sqrt S) :
    ∃ s ∈ Icc (3 * S / 4) (7 * S / 8),
      afA G.wC (p.curve s) < Q := by
  by_contra! tW
  have hS : 0 < S := p.ad4
  have yT : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS
  have hleft : 0 ≤ 3 * S / 4 := by positivity
  have hright : 7 * S / 8 ≤ S := by linarith
  have hmid : 3 * S / 4 ≤ 7 * S / 8 := by linarith
  let f : ℝ → ℝ := fun s => a0I G p s + 6 * Real.sqrt S
  have hf : Qo f volume 0 S :=
    p.a7U.add intervalIntegrable_const
  have zQ (s : ℝ) : 0 ≤ G.e9.q8.inner (p.curve s)
      (p.zP s) (p.zP s) :=
    (G.e9.q8.toRiemannianMetric.toCore
      (p.curve s)).re_inner_nonneg _
  have hnonneg (s : ℝ) (hs : s ∈ Icc 0 S) : 0 ≤ f s := by
    have hsum : -6 ≤ afA G.wC (p.curve s) +
        G.e9.q8.inner (p.curve s)
          (p.zP s) (p.zP s) := by
      linarith [hscalar s hs, zQ s]
    have hmul := mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg s)
    have afmh : Real.sqrt s ≤ Real.sqrt S := Real.sqrt_le_sqrt hs.2
    dsimp [f, a0I, aD5]
    nlinarith
  have yl1 : Qo f volume (3 * S / 4) (7 * S / 8) := by
    apply hf.mono_set
    rw [uIcc_of_le hmid, uIcc_of_le hS.le]
    exact Icc_subset_Icc hleft hright
  have hpoint (s : ℝ) (hs : s ∈ Icc (3 * S / 4) (7 * S / 8)) :
      Q * Real.sqrt S / 2 ≤ f s := by
    have hroot : Real.sqrt S / 2 ≤ Real.sqrt s := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [Real.sq_sqrt hS.le, hs.1]
    have hsum : Q ≤ afA G.wC (p.curve s) +
        G.e9.q8.inner (p.curve s)
          (p.zP s) (p.zP s) := by
      linarith [tW s hs, zQ s]
    have hmul := mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg s)
    have afmi := mul_le_mul_of_nonneg_left hroot hQ
    dsimp [f, a0I, aD5]
    nlinarith [Real.sqrt_nonneg S]
  have jG := intervalIntegral.integral_mono_on hmid
    (intervalIntegrable_const (c := Q * Real.sqrt S / 2)) yl1 hpoint
  have j4 := intervalIntegral.integral_mono_interval hleft hmid hright
    ((ae_restrict_iff' measurableSet_Ioc).mpr
      (ae_of_all volume (fun s hs => hnonneg s ⟨hs.1.le, hs.2⟩))) hf
  have hvalue : (∫ s in (0 : ℝ)..S, f s) =
      ag5 G p + S * (6 * Real.sqrt S) := by
    change (∫ s in (0 : ℝ)..S,
      aD5 G p.curve p.zP s + 6 * Real.sqrt S) = _
    rw [intervalIntegral.integral_add p.a7U intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, ag5, a0I]
  rw [intervalIntegral.integral_const, smul_eq_mul] at jG
  rw [hvalue] at j4
  have abK := mul_lt_mul_of_pos_right aby yT
  nlinarith
theorem pL0 {K : agd}
    (p : afC K) {S : ℝ} (hS : 1 / 32 ≤ S) :
    3 < ((p.r (Fin.last p.i))⁻¹ ^ 2 / 16 - 6) * S := by
  have hr : p.r (Fin.last p.i) ≤ 1 / 200 :=
    (p.bd5 _).trans (p.setup.a3g.trans (min_le_left _ _))
  have hinv : (200 : ℝ) ≤ (p.r (Fin.last p.i))⁻¹ := by
    have h := one_div_le_one_div_of_le (p.r_pos (Fin.last p.i)) hr
    norm_num at h
    exact h
  have hQ : (40000 : ℝ) ≤ (p.r (Fin.last p.i))⁻¹ ^ 2 := by nlinarith
  have hcoeff : (2494 : ℝ) ≤ (p.r (Fin.last p.i))⁻¹ ^ 2 / 16 - 6 := by
    linarith
  have hprod := mul_le_mul hcoeff hS (by norm_num : (0 : ℝ) ≤ 1 / 32)
    (by linarith : 0 ≤ (p.r (Fin.last p.i))⁻¹ ^ 2 / 16 - 6)
  exact (by norm_num : (3 : ℝ) < 2494 * (1 / 32)).trans_le hprod
theorem yl3 {a T epsilon : ℝ}
    (ha : 1 / 32 ≤ a) (bT7 : 2 * a ≤ T) (bo9 : T ≤ 4 * a)
    (hepsilon : 0 ≤ epsilon) (afmj : epsilon ≤ 1 / 200) :
    Icc (3 * (T - a) / 4) (7 * (T - a) / 8) ⊆
      Icc (max (epsilon ^ 2) (T - 2 * a)) (T - a - epsilon ^ 2) := by
  have jYF : epsilon ^ 2 ≤ (1 / 40000 : ℝ) := by nlinarith
  intro s hs
  refine ⟨max_le_iff.mpr ⟨?_, ?_⟩, ?_⟩ <;> nlinarith [hs.1, hs.2]
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
theorem yl5 {T S tau : ℝ} {x y : G.Point}
    (p : zH G T 0 S x y) (kB : 0 < tau) (b18 : tau ≤ S)
    (hscalar : ∀ s ∈ Icc 0 S,
      -6 ≤ afA G.wC (p.curve s)) :
    ag5 G (k6.cmv p tau kB b18) ≤
      ag5 G p + 4 * S * Real.sqrt S := by
  let f s := a0I G p s + 6 * Real.sqrt s
  have hroot : Qo (fun s : ℝ => 6 * Real.sqrt s) volume 0 S :=
    (Real.continuous_sqrt.const_mul 6).intervalIntegrable _ _
  have hf : Qo f volume 0 S := p.a7U.add hroot
  have hsub : uIcc 0 tau ⊆ uIcc 0 S := by
    rw [uIcc_of_le kB.le, uIcc_of_le p.ad4.le]
    exact Icc_subset_Icc_right b18
  have hnonneg (s : ℝ) (hs : s ∈ Icc 0 S) : 0 ≤ f s := by
    have aOh : 0 ≤ G.e9.q8.inner (p.curve s)
        (p.zP s) (p.zP s) :=
      (G.e9.q8.toRiemannianMetric.toCore
        (p.curve s)).re_inner_nonneg (p.zP s)
    have hsum : 0 ≤ afA G.wC (p.curve s) +
        G.e9.q8.inner (p.curve s)
          (p.zP s) (p.zP s) + 6 := by
      linarith [hscalar s hs]
    have h := mul_nonneg (Real.sqrt_nonneg s) hsum
    dsimp only [f, a0I, aD5]
    nlinarith
  have hprefix : (∫ s in (0 : ℝ)..tau, a0I G p s) ≤
      ∫ s in (0 : ℝ)..tau, f s :=
    intervalIntegral.integral_mono_on kB.le (p.a7U.mono_set hsub)
      (hf.mono_set hsub) (fun s _ => by
        dsimp only [f]
        exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.sqrt_nonneg s)))
  have oL := intervalIntegral.integral_mono_interval le_rfl kB.le b18
    ((ae_restrict_iff' measurableSet_Ioc).mpr
      (ae_of_all volume (fun s hs => hnonneg s ⟨hs.1.le, hs.2⟩))) hf
  have hvalue : (∫ s in (0 : ℝ)..S, f s) =
      ag5 G p + 4 * S * Real.sqrt S := by
    change (∫ s in (0 : ℝ)..S,
      aD5 G p.curve p.zP s + 6 * Real.sqrt s) = _
    rw [intervalIntegral.integral_add p.a7U hroot,
      intervalIntegral.integral_const_mul, pYx p.ad4.le]
    change ag5 G p + 6 * ((2 / 3 : ℝ) * S * Real.sqrt S) = _
    ring
  exact hprefix.trans (hvalue ▸ oL)
theorem ylZ {K : agd}
    (l9I : afC K) {T S tau : ℝ} {x y : G.Point}
    (path : zH G T 0 S x y) (kB : 0 < tau) (b18 : tau ≤ S)
    (hS : S ≤ wO (l9I.i + 1))
    (hscalar : ∀ s ∈ Icc 0 S,
      -6 ≤ afA G.wC (path.curve s))
    (tO : ag5 G path ≤ 3 * Real.sqrt S) :
    ag5 G (k6.cmv path tau kB b18) ≤
      aPZ l9I / 2 - Real.sqrt (wO (l9I.i + 1)) := by
  have hroot := Real.sqrt_le_sqrt hS
  have hprod := mul_le_mul hS hroot (Real.sqrt_nonneg S)
    (path.ad4.le.trans hS)
  have hbound := yl5 path kB b18 hscalar
  unfold aPZ
  nlinarith
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.M13
export PoincareMT.aDq.aXs (eVl)
end PoincareMT.M13
namespace PoincareMT.M13
export PoincareMT.aDq.aXs (gKa)
end PoincareMT.M13
namespace PoincareMT.Proofs.wI
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T tau : ℝ} {x : G.Point} {E : acB G T x}
theorem yms (H : alT G T tau x E)
    {Z : G.Horizontal x} (hZ : Z ∈ H.carrier) :
    E.bmG Z (Real.sqrt tau) =
      aQx G T 0 tau x (H.ahe Z).val := by
  have ht : Real.sqrt tau ^ 2 = tau := Real.sq_sqrt H.ai5.le
  have hpos : 0 < Real.sqrt tau := Real.sqrt_pos.mpr H.ai5
  have hs := H.awG Z hZ
  obtain ⟨p, htrace, hp, _⟩ := H.c0L Z hZ
  have afT : E.action Z (Real.sqrt tau) =
      aMx G T 0 tau x (H.av4 Z) := by
    rw [← k6.dol p hp]
    have hex : ∃ q : zH G T 0 (Real.sqrt tau ^ 2) x
        (E.gamma Z (Real.sqrt tau)),
        EqOn q.curve (fun s => E.gamma Z (Real.sqrt s)) (Icc 0 (Real.sqrt tau ^ 2)) ∧
        E.action Z (Real.sqrt tau) = ag5 G q :=
      ⟨E.path Z (Real.sqrt tau) hs hpos,
        E.cH8 Z (Real.sqrt tau) hs hpos,
        E.bPp Z (Real.sqrt tau) hs hpos⟩
    rw [ht, ← H.cgc Z hZ] at hex
    obtain ⟨q, lkV, hqa⟩ := hex
    exact hqa.trans (k6.et7 q p
      (fun _ hsmem => (lkV (Ioo_subset_Icc_self hsmem)).trans
        (htrace (Ioo_subset_Icc_self hsmem)).symm))
  rw [E.c0M Z (Real.sqrt tau) hs hpos, afT,
    H.bPn Z hZ]
  rfl
theorem ymf {L epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hL : 0 ≤ L) (kB : epsilon ^ 2 ≤ tau)
    {y : G.Point} (afT : aMx G T 0 tau x y ≤ L / 2) :
    aQx G T 0 tau x y ≤ L / (4 * epsilon) := by
  have hroot : epsilon ≤ Real.sqrt tau := Real.le_sqrt_of_sq_le kB
  have l9O : 0 < Real.sqrt tau := hepsilon.trans_le hroot
  calc
    aQx G T 0 tau x y ≤ (L / 2) / (2 * Real.sqrt tau) :=
      div_le_div_of_nonneg_right afT (by positivity)
    _ ≤ (L / 2) / (2 * epsilon) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hroot (by norm_num))
    _ = L / (4 * epsilon) := by ring
theorem pLL (H : alT G T tau x E)
    (A : Set (G.slices (T - tau)).Point) (hA : IsOpen A)
    {l0 V : ℝ}
    (uj : ∀ q ∈ A, aQx G T 0 tau x q.val ≤ l0)
    (z9 : ENNReal.ofReal V ≤
      m7 (G.slices (T - tau)).abN A)
    (aag : m7 (G.slices (T - tau)).abN
      (A \ (H.ahe '' H.carrier)) = 0) :
    ∃ W : Set (G.Horizontal x), IsOpen W ∧ W ⊆ H.carrier ∧
      (∀ Z ∈ W, E.bmG Z (Real.sqrt tau) ≤ l0) ∧
      ENNReal.ofReal V ≤
        m7 (G.slices (T - tau)).abN
          (H.ahe '' W) := by
  let W : Set (G.Horizontal x) := H.carrier ∩ H.ahe ⁻¹' A
  have himage : H.ahe '' W =
      A ∩ (H.ahe '' H.carrier) := by
    ext q
    constructor
    · rintro ⟨Z, ⟨hZ, hZA⟩, rfl⟩
      exact ⟨hZA, ⟨Z, hZ, rfl⟩⟩
    · rintro ⟨hqA, Z, hZ, rfl⟩
      exact ⟨Z, ⟨hZ, hqA⟩, rfl⟩
  refine ⟨W, H.dQ8.isOpen_inter_preimage
    H.rO hA, inter_subset_left, ?_, ?_⟩
  · intro Z hZ
    rw [yms H hZ.1]
    exact uj _ hZ.2
  · rw [himage, measure_inter_conull' aag]
    exact z9
theorem ymg
    {F : kW.{u}} {O : adG F}
    {D : bcN F O} (history : ccb D)
    {auO l0 V tau : ℝ}
    (E : acB history.e9.geometry.toacL D.time
      ((history.e9.geometry.ag2 D.time).identification
        history.center).val)
    (H : alT history.e9.geometry.toacL D.time tau
      ((history.e9.geometry.ag2 D.time).identification
        history.center).val E)
    (kB : tau ≤ auO) (aao : (D.radius / 2) ^ 2 ≤ tau)
    (yP : D.time - tau ∈
      history.e9.history.generalized.interval)
    (A : Set (history.e9.geometry.toacL.slices (D.time - tau)).Point)
    (hA : IsOpen A)
    (uj : ∀ q ∈ A,
      aQx history.e9.geometry.toacL D.time 0 tau
        ((history.e9.geometry.ag2 D.time).identification
          history.center).val q.val ≤ l0)
    (z9 : ENNReal.ofReal V ≤ m7
      (history.e9.geometry.toacL.slices (D.time - tau)).abN A)
    (aag : m7
      (history.e9.geometry.toacL.slices (D.time - tau)).abN
      (A \ (H.ahe '' H.carrier)) = 0) :
    Nonempty (eyo history auO l0 V) := by
  obtain ⟨W, hW, hWH, hlW, hvW⟩ :=
    pLL H A hA uj z9 aag
  exact ⟨{
    exponential := E
    tau := tau
    ai5 := H.ai5
    pZh := kB
    pZi := aao
    bhj := yP
    stable := H
    W := W
    W_open := hW
    pZj := hWH
    bmG := hlW
    pZk := hvW
  }⟩
end PoincareMT.Proofs.wI
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.M45
open PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem yoW {Q : ℝ} (hQ : 0 < Q) :
    Q * Real.sqrt Q = Q ^ (3 / 2 : ℝ) := by
  calc
    _ = Q ^ (1 : ℝ) * Q ^ (1 / 2 : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
    _ = Q ^ (1 + 1 / 2 : ℝ) := (Real.rpow_add hQ _ _).symm
    _ = _ := by norm_num
theorem yoX
    (g : RiemannianMetric 3 E) (D : aO g) {Q : ℝ} (hQ : 0 < Q)
    (x : E) {C : ℝ}
    (hbound : ∀ v : E, (aEY g Q hQ).inner x v v = 1 →
      |fderiv ℝ (byK g D Q hQ).aF x v| ≤ C)
    (v : E) (hv : g.inner x v v = 1) :
    |fderiv ℝ D.aF x v| ≤ C * Q ^ (3 / 2 : ℝ) := by
  let DQ := byK g D Q hQ
  have yT : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hS : DQ.aF = fun y => Q⁻¹ * D.aF y := by
    funext y
    have h := M13.bgV g (aEY g Q hQ)
      (Diffeomorph.refl (𝓡 3) E ∞) Q hQ (c2z hQ) D DQ y
    simpa only [Diffeomorph.coe_refl, id_eq, div_eq_mul_inv, mul_comm] using h
  let w : E := (Real.sqrt Q)⁻¹ • v
  have hw : (aEY g Q hQ).inner x w w = 1 := by
    change Q * g.inner x ((Real.sqrt Q)⁻¹ • v) ((Real.sqrt Q)⁻¹ • v) = 1
    simp only [map_smul, smul_apply, smul_eq_mul, hv, mul_one]
    rw [M13.dND Q hQ.le, mul_inv_cancel₀ hQ.ne']
  have hder : fderiv ℝ DQ.aF x w =
      Q⁻¹ * ((Real.sqrt Q)⁻¹ * fderiv ℝ D.aF x v) := by
    rw [hS, fderiv_const_mul ((lLx D).differentiable
      (by simp) x)]
    simp only [w, smul_apply, map_smul, smul_eq_mul]
    ring
  have h := hbound w hw
  change |fderiv ℝ DQ.aF x w| ≤ C at h
  rw [hder, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hQ),
    abs_of_pos (inv_pos.mpr yT)] at h
  have jg := mul_le_mul_of_nonneg_left h (mul_pos hQ yT).le
  have heq : (Q * Real.sqrt Q) *
      (Q⁻¹ * ((Real.sqrt Q)⁻¹ * |fderiv ℝ D.aF x v|)) =
      |fderiv ℝ D.aF x v| := by
    field_simp
  rw [heq, yoW hQ, mul_comm] at jg
  exact jg
theorem p0k
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (D : aO g)
    (gE : RiemannianMetric 3 E) (DE : aO gE)
    {Q Cg Ce : ℝ} (hQ : 0 < Q) (hCg : 0 < Cg) (hCe : 0 < Ce)
    {f : E → M} {U : Set E} (hU : IsOpen U) (hzero : (0 : E) ∈ U)
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible)
    (d7 : ∀ y ∈ U, ∀ u v : E,
      gE.inner y u v = g.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y u)
        (mfderiv (𝓡 3) (𝓡 3) f y v))
    (hscalar : Q ≤ D.aF (f 0))
    (awQ : ∀ v : E, (aEY gE Q hQ).inner 0 v v = 1 →
      |fderiv ℝ (byK gE DE Q hQ).aF 0 v| ≤ Cg)
    (ay2 :
      let DQ := byK gE DE Q hQ
      |DQ.laplacian DQ.aF 0 + 2 * DQ.z6 0| ≤ Ce) :
    bhI g D (f 0) (max Cg Ce) := by
  have hR : 0 < D.aF (f 0) := lt_of_lt_of_le hQ hscalar
  refine ⟨hR, pEC g D (f 0) ?_, ?_⟩
  · intro v hv
    let L := mfderiv (𝓡 3) (𝓡 3) f 0
    let w : E := L.inverse v
    have hLw : L w = v := (hinv 0 hzero).self_apply_inverse v
    have hw : gE.inner 0 w w = 1 := by
      rw [d7 0 hzero]
      change g.inner (f 0) (L w) (L w) = 1
      rw [hLw]
      exact hv
    have hd := pEI DE D hU hf d7 hzero w
    have hd' : fderiv ℝ DE.aF 0 w =
        mvfderiv (𝓡 3) D.aF (f 0) v := by
      change mvfderiv (𝓡 3) DE.aF 0 w =
        mvfderiv (𝓡 3) D.aF (f 0) (L w) at hd
      rw [hLw] at hd
      simpa only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply] using! hd
    rw [← hd']
    calc
      _ ≤ Cg * Q ^ (3 / 2 : ℝ) :=
        yoX gE DE hQ 0 awQ w hw
      _ ≤ max Cg Ce * D.aF (f 0) ^ (3 / 2 : ℝ) :=
        mul_le_mul (le_max_left _ _)
          (Real.rpow_le_rpow hQ.le hscalar (by norm_num))
          (Real.rpow_nonneg hQ.le _) (hCg.le.trans (le_max_left _ _))
  · have heq := yoY DE D hU hf hinv d7 hzero
    have jg := jN4 DE hQ 0 (jYO DE)
    dsimp only at ay2 jg
    rw [jg, abs_div, abs_of_pos (sq_pos_of_pos hQ)] at ay2
    have hbound := (div_le_iff₀ (sq_pos_of_pos hQ)).mp ay2
    rw [heq] at hbound
    exact hbound.trans (mul_le_mul (le_max_right _ _)
      (sq_le_sq₀ hQ.le hR.le |>.mpr hscalar) (sq_nonneg _)
      (hCe.le.trans (le_max_right _ _)))
end PoincareMT.M45
end
section
set_option maxSynthPendingDepth 12
open scoped ContDiff Topology BigOperators
namespace PoincareMT.adY
open PoincareMT.aaI
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem ewb
    {F G : E₃ → aaT 3} {x : E₃}
    (hF : Qz ℝ ∞ F x) (hG : Qz ℝ ∞ G x) :
    aax (fun p => F p - G p) x = aax F x - aax G x := by
  have hd : fderiv ℝ (fun p => F p - G p) =ᶠ[𝓝 x]
      (fun p => fderiv ℝ F p - fderiv ℝ G p) := by
    filter_upwards [(hF.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp),
      (hG.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with p hpF hpG
    exact fderiv_fun_sub (hpF.differentiableAt (by simp)) (hpG.differentiableAt (by simp))
  apply Prod.ext
  · rfl
  apply Prod.ext
  · exact fderiv_fun_sub (hF.differentiableAt (by simp)) (hG.differentiableAt (by simp))
  change fderiv ℝ (fderiv ℝ (fun p => F p - G p)) x =
    fderiv ℝ (fderiv ℝ F) x - fderiv ℝ (fderiv ℝ G) x
  rw [hd.fderiv_eq]
  exact fderiv_fun_sub
    ((hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
    ((hG.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
noncomputable def b19 : afh 3 := aax asv 0
theorem xfZ : b19.1.IsInvertible := by
  apply aF4.bu6 (a := 1) zero_lt_one
  intro v
  simpa only [b19, aax, one_mul] using fTf v
theorem xgb (u v : E₃) :
    aKk b19 u v = 0 := by
  simp [aKk, b19, aax,
    gEQ, asL]
theorem xf2 (u w v z : E₃) :
    aY3 b19 u w v z =
      2 * (aTI u v * aTI w z -
        aTI u z * aTI w v) := by
  unfold aY3
  simp only [xgb]
  change (2⁻¹ : ℝ) *
      (fderiv ℝ (fderiv ℝ asv) 0 u z w v -
        fderiv ℝ (fderiv ℝ asv) 0 u v w z -
        fderiv ℝ (fderiv ℝ asv) 0 w z u v +
        fderiv ℝ (fderiv ℝ asv) 0 w v u z) + _ = _
  simp only [lLE, b19, aax,
    gEQ, zero_apply, map_zero, neg_zero, add_zero,
    sub_zero]
  ring
theorem lLI {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {B : abl} (hB : acF epsilon 0 B)
    (horder : 2 ≤ ⌊epsilon⁻¹⌋₊) (z : e8)
    (hz : z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹) :
    ‖aax (amj B z.1 z.2) 0 - b19‖ ≤
      810 * epsilon := by
  have hF := jN9 hB z hz
  rw [b19, ← ewb hF
    cmW.contDiffAt, dDw]
  obtain ⟨h0, h1, h2⟩ := in8 hepsilon hB horder z hz
  simp only [aax, Prod.norm_def]
  exact max_le (by linarith) (max_le (by linarith) h2)
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.M32
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
set_option backward.isDefEq.respectTransparency false in
private theorem xWR
    {J : Set ℝ} {L : akC.{u} J} {F : uO.{u}}
    {origin scale : ℝ} {I : Set ℝ} {U : Set L.rS.carrier}
    (e : abI F L.rS origin scale I U)
    (q : L.rS.carrier) {s : ℝ} (hs : s ∈ I) (y v w : E₃) :
    (∑ a : Fin 3, ∑ b : Fin 3,
      (azQ e q a b (s, y) -
        d5.ahT L.carrier q
          (fun t x v w => (L.flow.metric t).inner x v w) a b (s, y)) •
        (innerSL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ a)).smulRight
          (innerSL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ b))) v w =
      e.abL s hs ((extChartAt (𝓡 3) q).symm y)
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm y v)
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm y w) -
      (L.flow.metric s).inner ((extChartAt (𝓡 3) q).symm y)
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm y v)
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm y w) := by
  let c := extChartAt (𝓡 3) q
  let f := e.forward s hs
  let : Qw (Qc (𝓡 3) (f (c.symm y))) := by
    unfold TangentSpace
    infer_instance
  let : NormedSpace ℝ (Qc (𝓡 3) (f (c.symm y))) := by
    unfold TangentSpace
    infer_instance
  let : Qw (Qc (𝓡 3) (c.symm y)) := by
    unfold TangentSpace
    infer_instance
  let : NormedSpace ℝ (Qc (𝓡 3) (c.symm y)) := by
    unfold TangentSpace
    infer_instance
  let A : E₃ →L[ℝ] Qc (𝓡 3) (f (c.symm y)) :=
    (mfderiv (𝓡 3) (𝓡 3) f (c.symm y)).comp
      (mfderiv (𝓡 3) (𝓡 3) c.symm y)
  let D : E₃ →L[ℝ] Qc (𝓡 3) (c.symm y) := mfderiv (𝓡 3) (𝓡 3) c.symm y
  let B : E₃ →L[ℝ] E₃ →L[ℝ] ℝ :=
    scale • ((F.metric (origin + s / scale)).inner (f (c.symm y))).bilinearComp A A -
      ((L.flow.metric s).inner (c.symm y)).bilinearComp D D
  have hB := aaI.eTD (EuclideanSpace.basisFun (Fin 3) ℝ) B
  have hentry (a b : Fin 3) : B (EuclideanSpace.basisFun (Fin 3) ℝ a)
      (EuclideanSpace.basisFun (Fin 3) ℝ b) =
      azQ e q a b (s, y) -
        d5.ahT L.carrier q
          (fun t x v w => (L.flow.metric t).inner x v w) a b (s, y) := by
    simp only [azQ, dif_pos hs, d5.ahT]
    rfl
  simp only [hentry] at hB
  rw [← hB]
  rfl
private theorem pQU
    {M : Type*} [Qb M] [Qd E₃ M] [Qe (𝓡 3) ∞ M]
    (q : aZ) (f : e8 → M) (p : n6)
    (hf : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f
      ((chartAt E₂ q).symm p.1, p.2)) (v : n6) :
    mfderiv 𝓘(ℝ, n6) (𝓡 3)
      (fun y => f ((chartAt E₂ q).symm y.1, y.2)) p v =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f ((chartAt E₂ q).symm p.1, p.2)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ q).symm p.1 v.1, v.2) := by
  let c := chartAt E₂ q
  have hc : MDifferentiableAt (𝓡 2) (𝓡 2) c.symm p.1 := by
    apply ((contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) (x := q)).contMDiffAt
      ?_).mdifferentiableAt (by simp)
    exact c.open_target.mem_nhds (by rw [bfL]; trivial)
  let A := ContinuousLinearMap.fst ℝ E₂ ℝ
  let B := ContinuousLinearMap.snd ℝ E₂ ℝ
  have ha := hc.comp p A.mdifferentiableAt
  have hb := B.mdifferentiableAt (x := p)
  have h := mfderiv_comp p hf (ha.prodMk hb)
  have hA : mfderiv 𝓘(ℝ, n6) (𝓡 2) Prod.fst p = A := A.mfderiv_eq
  have hB : mfderiv 𝓘(ℝ, n6) 𝓘(ℝ, ℝ) B p = B := B.mfderiv_eq
  rw [mfderiv_prodMk ha hb, mfderiv_comp p hc A.mdifferentiableAt, hA, hB] at h
  exact congrArg (fun L => L v) h
set_option backward.isDefEq.respectTransparency false in
theorem xWG
    {J : Set ℝ} {L : akC.{u} J} {F : uO.{u}}
    {origin scale : ℝ} {I : Set ℝ} {U : Set L.rS.carrier}
    (e : abI F L.rS origin scale I U)
    (coordinate : e8 → L.rS.carrier)
    (q : aZ) (a : L.rS.carrier) {s : ℝ} (hs : s ∈ I)
    (p : n6)
    (hf : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate
      ((chartAt E₂ q).symm p.1, p.2))
    (ha : coordinate ((chartAt E₂ q).symm p.1, p.2) ∈ (extChartAt (𝓡 3) a).source)
    (i j : Fin 3) :
    let φ := fun y : n6 => coordinate ((chartAt E₂ q).symm y.1, y.2)
    let f := (extChartAt (𝓡 3) a) ∘ φ
    let B := fun y : E₃ => ∑ v : Fin 3, ∑ w : Fin 3,
      (azQ e a v w (s, y) -
        d5.ahT L.carrier a
          (fun t x v w => (L.flow.metric t).inner x v w) v w (s, y)) •
        (innerSL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ v)).smulRight
          (innerSL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ w))
    vh (avJ e coordinate s)
        (chartAt E₂ q) p i j -
      vh (oP (L.flow.metric s) coordinate)
        (chartAt E₂ q) p i j =
      ((B (f p)).bilinearComp (fderiv ℝ f p) (fderiv ℝ f p))
        (oK i) (oK j) := by
  dsimp only
  let φ : n6 → L.rS.carrier := fun y =>
    coordinate ((chartAt E₂ q).symm y.1, y.2)
  let c := extChartAt (𝓡 3) a
  let f := c ∘ φ
  have hφ : MDifferentiableAt 𝓘(ℝ, n6) (𝓡 3) φ p :=
    hf.comp p ((byl q p).mdifferentiableAt (by simp))
  have hd := gFy a hφ ha
  have hvi := congrArg (fun A => A (oK i)) hd
  have hvj := congrArg (fun A => A (oK j)) hd
  simp only [ContinuousLinearMap.comp_apply] at hvi hvj
  have hb := xWR e a hs (f p)
    (fderiv ℝ f p (oK i))
    (fderiv ℝ f p (oK j))
  have hleft : c.symm (f p) = φ p := c.left_inv ha
  have aJy := congrArg₂ (fun V W : E₃ =>
    e.abL s hs (c.symm (f p)) V W -
      (L.flow.metric s).inner (c.symm (f p)) V W) hvi hvj
  have hpoint := congrArg (fun Y : L.rS.carrier =>
    e.abL s hs Y
        (mfderiv 𝓘(ℝ, n6) (𝓡 3) φ p (oK i))
        (mfderiv 𝓘(ℝ, n6) (𝓡 3) φ p (oK j)) -
      (L.flow.metric s).inner Y
        (mfderiv 𝓘(ℝ, n6) (𝓡 3) φ p (oK i))
        (mfderiv 𝓘(ℝ, n6) (𝓡 3) φ p (oK j))) hleft
  have yA := hb.trans (aJy.trans hpoint)
  have hi := pQU q coordinate p hf (oK i)
  have hj := pQU q coordinate p hf (oK j)
  rw [hi, hj] at yA
  simpa only [ContinuousLinearMap.bilinearComp_apply, avJ,
    dif_pos hs, vh, oP, φ] using yA.symm
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
variable {S : aew.{u}} {J : Set ℝ}
private theorem pPO
    (G : ab9 S J) {r C : ℝ} (hr : 0 < r) (hC : 1 < C) :
    ∀ᶠ k in atTop,
      (G.limit.flow.metric 0).ball G.limit.base (C * r) ⊆
        (aYe G k).source ∧
      S.aj2 (G.subsequence k) r ⊆
        aYe G k ''
          (G.limit.flow.metric 0).ball G.limit.base (C * r) := by
  let g := G.limit.flow.metric 0
  let R := C * r + 1
  have hCpos : 0 < C := zero_lt_one.trans hC
  have hR : 0 < R := by dsimp [R]; positivity
  let : Bundle.RiemannianBundle
      (Qc (𝓡 3) : G.limit.carrier.carrier → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qq (Qa ℝ (Fin 3))
      (Qc (𝓡 3) : G.limit.carrier.carrier → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace G.limit.carrier.carrier :=
    EMetricSpace.ofRiemannianMetric (𝓡 3) G.limit.carrier.carrier
  have hcompact : Qh (closure (g.ball G.limit.base R)) := by
    apply (g.aEl
      (G.limit.complete 0 G.limit.zero_mem) G.limit.base R).of_isClosed_subset
      isClosed_closure
    apply closure_minimal (fun x (hx : g.edist G.limit.base x < ENNReal.ofReal R) => hx.le)
    exact isClosed_le (continuous_const.edist continuous_id) continuous_const
  have cQ : g.ball G.limit.base (C * r) ⊆ closure (g.ball G.limit.base R) := by
    intro x hx
    apply subset_closure
    exact (show g.edist G.limit.base x < ENNReal.ofReal (C * r) from hx).trans_le
      (ENNReal.ofReal_le_ofReal (by dsimp [R]; linarith))
  obtain ⟨j, hj⟩ := dFt G hcompact
  filter_upwards [pPt G hcompact hC,
    eventually_ge_atTop j] with k hk hjk
  let e := aYe G k
  let h := exF G k
  have hsource : closure (g.ball G.limit.base R) ⊆ e.source := by
    simpa only [e, eVB] using
      hj.trans (G.exhaustion.avu hjk)
  have he : Qj (𝓡 3) (𝓡 3) ∞ e e.source := by
    simpa only [e, eVB] using l3e G k
  have hei : ∀ y ∈ e.target, Qt (𝓡 3) (𝓡 3) ∞ e.symm y :=
    fun y hy => (pPM G k y hy).contMDiffAt
      (e.open_target.mem_nhds hy)
  have cy6 : e.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨he.mdifferentiableOn (by simp), fun y hy =>
      (hei                     y hy).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt⟩
  have hbound : ∀ y ∈ e '' closure (g.ball G.limit.base R),
      ∀ v : Qc (𝓡 3) y,
      g.cV (e.symm y) (mfderiv (𝓡 3) (𝓡 3) e.symm y v) ≤
        C * h.cV y v := by
    rintro y ⟨x, hx, rfl⟩ v
    have hleft := e.left_inv (hsource hx)
    have wL := congrArg (fun A => A v)
      (cy6.comp_symm_deriv (e.map_source (hsource hx)))
    simp only [ContinuousLinearMap.comp_apply] at wL
    rw [hleft] at wL
    have hh := (hk x hx (mfderiv (𝓡 3) (𝓡 3) e.symm (e x) v)).2
    change g.cV x _ ≤ C * h.cV (e x)
      (mfderiv (𝓡 3) (𝓡 3) e x _) at hh
    erw [wL] at hh
    erw [hleft]
    exact hh
  have hcover := g.dcr h e G.limit.base
    (r := r) hR hCpos (by dsimp [R]; linarith) hcompact hsource
    (fun y hy => (hei y hy).of_le (by simp)) hbound
  rw [l3f, pPN] at hcover
  exact ⟨cQ.trans hsource, hcover⟩
theorem xTs
    (G : ab9 S J) {r C : ℝ} (hr : 0 < r) (hC : 1 < C) :
    ∀ᶠ k in atTop, S.aj2 (G.subsequence k) r ⊆
      aYe G k ''
        (G.limit.flow.metric 0).ball G.limit.base (C * r) :=
  (pPO G hr hC).mono fun _ hk => hk.2
theorem l22
    (G : ab9 S J) {r C : ℝ} (hr : 0 < r) (hC : 1 < C) :
    ∀ᶠ k in atTop, ∀ y ∈ S.aj2 (G.subsequence k) r,
      y ∈ (aYe G k).target ∧
      (aYe G k).symm y ∈
        (G.limit.flow.metric 0).ball G.limit.base (C * r) := by
  filter_upwards [pPO G hr hC] with k hk y hy
  obtain ⟨x, hx, rfl⟩ := hk.2 hy
  refine ⟨(aYe G k).map_source (hk.1 hx), ?_⟩
  rw [(aYe G k).left_inv (hk.1 hx)]
  exact hx
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M32
open aaI
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem pPu
    {n : ℕ} {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {phi : Qa ℝ (Fin n) → M}
    (jw : Qj (𝓡 n) (𝓡 n) ∞ phi U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) phi y).IsInvertible)
    {x : Qa ℝ (Fin n)} (hx : x ∈ U) :
    fnS (aax (g.c7 phi) x) =
      D.aF (phi x) := by
  have hcoeff : ContDiffOn ℝ ∞ (g.c7 phi) U := fun y hy =>
    (g.aii
      (jw.contMDiffAt (hU.mem_nhds hy))).contDiffWithinAt
  obtain ⟨gE, DE, V, hV, hxV, hVU, heq⟩ := RiemannianMetric.aIZ
    hU hx (g.c7 phi) hcoeff (fun y _ u v => g.symm (phi y) _ _)
    (fun y hy w hw => by
      apply g.pos (phi y)
      intro hz
      apply hw
      apply (hinv y hy).injective
      rw [map_zero]
      convert! hz using 1)
  have d7 (y : Qa ℝ (Fin n)) (hy : y ∈ V) (u v) :
      gE.inner y u v = g.inner (phi y)
        (mfderiv (𝓡 n) (𝓡 n) phi y u) (mfderiv (𝓡 n) (𝓡 n) phi y v) :=
    congrArg (fun B => B u v) (heq y hy)
  have hB : gE.jd =ᶠ[𝓝 x] g.c7 phi := by
    filter_upwards [hV.mem_nhds hxV] with y hy
    exact heq y hy
  rw [← dnM hB, xSH DE]
  exact DE.av9 D hV (jw.mono hVU) d7 hxV
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
def bMH : ℝ := c22 / 512
theorem pQ9 : 0 < bMH :=
  div_pos jVV (by norm_num)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qg M] [Ql M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M} (N : d9 g)
theorem xXA (q : aZ)
    (x : Qa ℝ (Fin 2)) :
    g.edist (N.cO (q, 0))
      (N.cO ((chartAt (Qa ℝ (Fin 2)) q).symm x, 0)) ≤
        ENNReal.ofReal (2 * N.scale * ‖x‖) := by
  let c := chartAt (Qa ℝ (Fin 2)) q
  let f : Qa ℝ (Fin 2) → M := fun y => N.cO (c.symm y, 0)
  have hz : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  have jU (y : Qa ℝ (Fin 2)) :
      Qt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        N.cO (c.symm y, 0) :=
    N.acz.contMDiffAt (N.aJf.mem_nhds ⟨mem_univ _, hz⟩)
  have hf : Qk (𝓡 2) (𝓡 3) 1 f := by
    intro y
    exact ((jU y).comp y
      ((cer q y).prodMk contMDiffAt_const)).of_le (by simp)
  have hd (y : Qa ℝ (Fin 2)) (v : Qc (𝓡 2) y) :
      mfderiv (𝓡 2) (𝓡 3) f y v =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (c.symm y, 0)
          (mfderiv (𝓡 2) (𝓡 2) c.symm y v, 0) := by
    change mfderiv (𝓡 2) (𝓡 3) (N.cO ∘ fun y => (c.symm y, 0)) y v = _
    rw [mfderiv_comp_apply y ((jU y).mdifferentiableAt (by simp))
      (((cer q y).mdifferentiableAt (by simp)).prodMk
        mdifferentiableAt_const)]
    rw [mfderiv_prodMk
      ((cer q y).mdifferentiableAt (by simp)) mdifferentiableAt_const,
      mfderiv_const]
    rfl
  have hbound (y : Qa ℝ (Fin 2)) (v : Qc (𝓡 2) y) :
      g.inner (f y) (mfderiv (𝓡 2) (𝓡 3) f y v)
        (mfderiv (𝓡 2) (𝓡 3) f y v) ≤
          (2 * N.scale) ^ 2 * (RiemannianMetric.aFI 2).inner y v v := by
    have h := (N.bAA (z := (c.symm y, 0)) hz
      (mfderiv (𝓡 2) (𝓡 2) c.symm y v, 0)).2
    have aeV := (glA q (x := y) le_rfl v).2
    change (ady 2).inner (c.symm y)
      (mfderiv (𝓡 2) (𝓡 2) c.symm y v)
      (mfderiv (𝓡 2) (𝓡 2) c.symm y v) ≤ ‖v‖ ^ 2 at aeV
    rw [hd]
    change oP g N.cO (c.symm y, 0) _ _ ≤ _
    simp only [ada, sub_zero, mul_one, mul_zero, add_zero] at h
    have aB6 : (1 + N.epsilon) * N.scale ^ 2 * 2 ≤ (2 * N.scale) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg N.scale) (show 0 ≤ 1 / 2 - N.epsilon by
        linarith [N.aiJ])]
    calc
      _ ≤ (1 + N.epsilon) * N.scale ^ 2 * (2 *
          (ady 2).inner (c.symm y)
            (mfderiv (𝓡 2) (𝓡 2) c.symm y v)
            (mfderiv (𝓡 2) (𝓡 2) c.symm y v)) := h
      _ ≤ ((1 + N.epsilon) * N.scale ^ 2 * 2) * ‖v‖ ^ 2 := by
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left aeV (by norm_num : (0 : ℝ) ≤ 2))
          (mul_nonneg (by linarith [N.epsilon_pos]) (sq_nonneg _))).trans_eq (by ring)
      _ ≤ (2 * N.scale) ^ 2 * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right aB6 (sq_nonneg _)
      _ = _ := congrArg (fun z : ℝ => (2 * N.scale) ^ 2 * z)
        ((RiemannianMetric.a8E y (v : Qa ℝ (Fin 2)) v).trans
          (real_inner_self_eq_norm_sq (F := Qa ℝ (Fin 2)) v)).symm
  have hdist := (RiemannianMetric.aFI 2).bSm
    g hf (mul_pos (by norm_num) N.iO) hbound 0 x
  simpa only [f, c, a9O, RiemannianMetric.epf,
    edist_dist, dist_zero_left,
    ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) N.iO.le)]
      using hdist
theorem xXB (q : aZ) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) :
    N.cO '' (exJ q a ×ˢ Ioo (-a) a) ⊆
      g.ball (N.cO (q, 0)) (4 * N.scale * a) := by
  have jg := N.iO
  rintro y ⟨⟨p, t⟩, ⟨⟨x, hx, rfl⟩, ht⟩, rfl⟩
  have hxnorm : ‖x‖ < a := by simpa only [Metric.mem_ball, dist_zero_right] using hx
  have igB : |t| < a := abs_lt.mpr ht
  have hinv : (1 : ℝ) < N.epsilon⁻¹ :=
    (one_lt_inv₀ N.epsilon_pos).mpr (by linarith [N.aiJ])
  have hzero : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  have htN : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨by linarith [ht.1], ht.2.trans_le (ha1.trans hinv.le)⟩
  have mJ := N.dCf
    ((chartAt (Qa ℝ (Fin 2)) q).symm x) hzero htN
  simp only [sub_zero] at mJ
  have hroot : Real.sqrt (1 + N.epsilon) ≤ 2 := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 + N.epsilon by linarith [N.epsilon_pos])
    nlinarith [Real.sqrt_nonneg (1 + N.epsilon), N.aiJ]
  have aEv : g.edist
      (N.cO ((chartAt (Qa ℝ (Fin 2)) q).symm x, 0))
      (N.cO ((chartAt (Qa ℝ (Fin 2)) q).symm x, t)) ≤
        ENNReal.ofReal (2 * N.scale * |t|) := by
    apply mJ.trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hroot N.iO.le) (abs_nonneg t)]
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change g.edist _ _ < _
  apply (Manifold.riemannianEDist_triangle (y :=
    N.cO ((chartAt (Qa ℝ (Fin 2)) q).symm x, 0))).trans_lt
  apply (add_le_add (xXA N q x) aEv).trans_lt
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 4 * N.scale * a)).mpr
  nlinarith [mul_pos N.iO (sub_pos.mpr hxnorm),
    mul_pos N.iO (sub_pos.mpr igB)]
theorem pRb {r : ℝ} (hr : 0 < r)
    (bn5 : r ≤ 2 * N.scale) :
    ENNReal.ofReal (bMH * r ^ 3) ≤
      g.e6 (g.ball N.center r) := by
  have jg := N.iO
  have aeW := jVV
  let a := r / (4 * N.scale)
  have ha : 0 < a := div_pos hr (mul_pos (by norm_num) N.iO)
  have ha1 : a ≤ 1 := by
    apply (div_le_iff₀ (mul_pos (by norm_num) N.iO)).mpr
    linarith [N.iO]
  have har : 4 * N.scale * a = r := by
    dsimp [a]
    field_simp [N.iO.ne']
  obtain ⟨⟨q, s⟩, ⟨_, hs⟩, hcenter⟩ := N.amF ▸ N.aay
  have hs0 : s = 0 := hs
  subst s
  let A := exJ q a ×ˢ Ioo (-a) a
  have hA : Qv A := (pQl q a).measurableSet.prod measurableSet_Ioo
  have hinv : (1 : ℝ) < N.epsilon⁻¹ :=
    (one_lt_inv₀ N.epsilon_pos).mpr (by linarith [N.aiJ])
  have hAN : A ⊆ N.acG := by
    rintro ⟨p, t⟩ ⟨hp, ht⟩
    exact ⟨mem_univ _, by linarith [ht.1], ht.2.trans_le (ha1.trans hinv.le)⟩
  have dFm : N.cO '' A ⊆ g.ball N.center r := by
    simpa only [hcenter, har, A] using xXB N q ha ha1
  have w8 : volume (Ioo (-a) a) = ENNReal.ofReal (2 * a) := by
    rw [Real.volume_Ioo]
    congr 1
    ring
  have oq : ENNReal.ofReal (c22 * a ^ 3) ≤
      cBw A := by
    rw [ior, Measure.prod_prod, w8]
    have cra : ENNReal.ofReal (c22 * a ^ 3) =
        ENNReal.ofReal (c22 * a ^ 2 / 2) * ENNReal.ofReal (2 * a) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ c22 * a ^ 2 / 2)]
      congr 1
      ring
    rw [cra]
    exact mul_le_mul' (pQm q ha ha1) le_rfl
  have hroot : (1 / 2 : ℝ) ≤ Real.sqrt (1 - N.epsilon) := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 - N.epsilon by linarith [N.aiJ])
    nlinarith [N.aiJ, Real.sqrt_nonneg (1 - N.epsilon)]
  have xg : N.scale / 2 ≤ N.scale * Real.sqrt (1 - N.epsilon) := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hroot N.iO.le
  have cra : ENNReal.ofReal (bMH * r ^ 3) =
      ENNReal.ofReal (N.scale / 2) ^ 3 *
        ENNReal.ofReal (c22 * a ^ 3) := by
    rw [← ENNReal.ofReal_pow (div_nonneg N.iO.le (by norm_num)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (N.scale / 2) ^ 3)]
    congr 1
    dsimp [a, bMH]
    field_simp [N.iO.ne']
    ring
  rw [cra]
  apply le_trans _ ((N.ion hA hAN).1.trans (measure_mono dFm))
  gcongr
end PoincareMT.M32
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD.brj
variable {g0 : k5} (A : brj g0)
theorem dqc (P : kD.{0})
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 A.time) {x : cZ}
    (hx : x ∈ bGe g0 k) (v : cZ) :
    Real.exp (-6 * A.apC 0 * t) * g0.metric.jd x v v ≤
        A.coefficients k t x v v ∧
      A.coefficients k t x v v ≤
        Real.exp (6 * A.apC 0 * t) * g0.metric.jd x v v := by
  have h := P.aj0 3 (gGb g0 k) (Icc 0 A.time)
    (A.flow k) 0 t (A.apC 0) ⟨le_rfl, A.af7.le⟩ ht ht.1
    (A.bound_pos 0).le (fun s hs q => A.itf k ⟨hs.1, hs.2.trans ht.2⟩ q)
    (fV4 g0 k x) (mfderiv (𝓡 3) (𝓡 3) (fV4 g0 k) x v)
  change Real.exp (-2 * (3 : ℝ) * A.apC 0 * (t - 0)) *
      A.coefficients k 0 x v v ≤ A.coefficients k t x v v ∧
    A.coefficients k t x v v ≤
      Real.exp (2 * (3 : ℝ) * A.apC 0 * (t - 0)) *
        A.coefficients k 0 x v v at h
  rw [A.itg k hx] at h
  norm_num at h ⊢
  exact h
theorem is7 (P : kD.{0})
    {K : Set cZ} (hK : Qh K) :
    ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ ∀ k t, t ∈ Icc 0 A.time →
      ∀ x ∈ K, x ∈ bGe g0 k → ∀ v : cZ,
        a * ‖v‖ ^ 2 ≤ A.coefficients k t x v v ∧
          A.coefficients k t x v v ≤ b * ‖v‖ ^ 2 := by
  have hcont : Qn g0.metric.jd K :=
    fun x _ => (g0.metric.afL x).continuousAt.continuousWithinAt
  obtain ⟨a, ha, jG⟩ := b4G hK hcont
    (fun x _ v hv => g0.metric.pos x v hv)
  have hnorm : ∃ b : ℝ, ∀ x ∈ K, ‖g0.metric.jd x‖ ≤ b :=
    hK.exists_bound_of_continuousOn (f := g0.metric.jd) hcont
  obtain ⟨b, hb⟩ := hnorm
  have j4 (x : cZ) (hx : x ∈ K) (v : cZ) :
      g0.metric.jd x v v ≤ max b 0 * ‖v‖ ^ 2 := by
    calc
      _ ≤ ‖g0.metric.jd x v v‖ := le_abs_self _
      _ ≤ ‖g0.metric.jd x‖ * ‖v‖ * ‖v‖ :=
        (g0.metric.jd x).le_opNorm₂ v v
      _ = ‖g0.metric.jd x‖ * ‖v‖ ^ 2 := by ring
      _ ≤ max b 0 * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right ((hb x hx).trans (le_max_left _ _)) (sq_nonneg _)
  refine ⟨Real.exp (-6 * A.apC 0 * A.time) * a,
    Real.exp (6 * A.apC 0 * A.time) * max b 0,
    mul_pos (Real.exp_pos _) ha, by positivity, ?_⟩
  intro k t ht x hx hsource v
  have hnonneg : 0 ≤ g0.metric.jd x v v :=
    (mul_nonneg ha.le (sq_nonneg _)).trans (jG x hx v)
  have mK := A.dqc P k ht hsource v
  have htime := mul_le_mul_of_nonneg_left ht.2
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (A.bound_pos 0).le)
  constructor
  · calc
      _ = Real.exp (-6 * A.apC 0 * A.time) * (a * ‖v‖ ^ 2) := by ring
      _ ≤ Real.exp (-6 * A.apC 0 * A.time) *
          g0.metric.jd x v v :=
        mul_le_mul_of_nonneg_left (jG x hx v) (Real.exp_pos _).le
      _ ≤ Real.exp (-6 * A.apC 0 * t) *
          g0.metric.jd x v v :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hnonneg
      _ ≤ _ := mK.1
  · calc
      _ ≤ Real.exp (6 * A.apC 0 * t) *
          g0.metric.jd x v v := mK.2
      _ ≤ Real.exp (6 * A.apC 0 * A.time) *
          g0.metric.jd x v v :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr htime) hnonneg
      _ ≤ Real.exp (6 * A.apC 0 * A.time) * (max b 0 * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (j4 x hx v) (Real.exp_pos _).le
      _ = _ := by ring
theorem lQB (k : ℕ) (t : ℝ) (x : cZ)
    {b : ℝ} (hb : 0 ≤ b) (j4 : ∀ v, A.coefficients k t x v v ≤ b * ‖v‖ ^ 2) :
    ‖A.coefficients k t x‖ ≤ b := by
  apply atf.cyO _ hb
  · intro u v
    exact ((A.flow k).metric t).symm _ _ _
  · intro v
    have hn : 0 ≤ A.coefficients k t x v v := by
      let w := mfderiv (𝓡 3) (𝓡 3) (fV4 g0 k) x v
      change 0 ≤ ((A.flow k).metric t).inner (fV4 g0 k x) w w
      by_cases hw : w = 0
      · simp [hw]
      · exact (((A.flow k).metric t).pos _ _ hw).le
    rw [abs_of_nonneg hn]
    exact j4 v
end PoincareMT.nD.brj
end
