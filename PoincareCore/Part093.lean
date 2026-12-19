/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Connected.Clopen
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Instances.Nat
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Topology.UnitInterval
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import PoincareCore.Part089
import PoincareCore.Part090
import PoincareCore.Part091
import PoincareCore.Part071
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => NormedSpace
local notation:max "Qg" => OpenPartialHomeomorph
local notation:max "Qh" => IsManifold
local notation:max "Qi" => HasCompactSupport
local notation:max "Qj" => ContMDiff
local notation:max "Qk" => ContMDiffOn
local notation:max "Ql" => IsCompact
local notation:max "Qm" => ContMDiffAt
local notation:max "Qn" => ContDiffOn
local notation:max "Qo" => MeasurableSpace
local notation:max "Qp" => ContDiff
local notation:max "Qq" => MDifferentiableAt
local notation:max "Qr" => PartialDiffeomorph
local notation:max "Qs" => Continuous
local notation:max "Qt" => ContDiffAt
local notation:max "Qu" => BorelSpace
local notation:max "Qv" => HasDerivAt
local notation:max "Qw" => PreconnectedSpace
local notation:max "Qx" => IsContinuousRiemannianBundle
local notation:max "Qy" => DifferentiableAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ : ℝ} {x : G.Point} {E : acB G T x}
private theorem bys : T2Space (G.Horizontal x) :=
  FiberBundle.t2Space (Qa ℝ (Fin n)) G.Horizontal x
attribute [local instance] bys
theorem lxr (H : alT G T τ x E)
    (b : Module.Basis (Fin n) ℝ (G.Horizontal x))
    (c : ∀ Z : G.Horizontal x, Z ∈ H.carrier →
      Module.Basis (Fin n) ℝ
        (Qb (𝓡 n) (H.ahe Z)))
    (z : Qa ℝ (Fin n)) (hz : b.bTr z ∈ H.carrier) :
    M10.asc (G.slices (T - τ)).abN
        (dSi H b) z =
      eQ3 G b c (b.bTr z) hz := by
  unfold M10.asc eQ3
  rw [max_comm, ← Real.sq_sqrt', Real.sqrt_sq (Real.sqrt_nonneg _)]
  apply congrArg Real.sqrt
  apply congrArg Matrix.det
  funext i j
  change (G.slices (T - τ)).abN.inner (dSi H b z)
    (mfderiv (𝓡 n) (𝓡 n) (dSi H b) z
      (EuclideanSpace.basisFun (Fin n) ℝ i))
    (mfderiv (𝓡 n) (𝓡 n) (dSi H b) z
      (EuclideanSpace.basisFun (Fin n) ℝ j)) = _
  rw [o2v H b z hz,
    o2v H b z hz,
    Module.Basis.o2w, Module.Basis.o2w]
  rfl
end PoincareMT.k6
end
section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.je
variable {F : kW.{u}} {W : al9 F}
  (H : apc W)
theorem jSO : H.generalized.interval ⊆ Ici 0 :=
  H.history.afN.trans F.ao7
noncomputable def lVw (t : ℝ) (ht : t ∈ H.generalized.interval) :
    Qr (𝓡 3) (𝓡 3)
      (H.generalized.slice t).carrier (F.slice t).carrier ∞ where
  toFun := H.history.forward t ht
  invFun := H.history.inverse t ht
  source := univ
  target := range (H.history.forward t ht)
  map_source' x _ := mem_range_self x
  map_target' _ _ := mem_univ _
  left_inv' x _ := H.history.tA t ht x
  right_inv' _ hx := H.history.z7 t ht hx
  open_source := isOpen_univ
  open_target := (H.history.az5 t ht).isOpen_range
  contMDiffOn_toFun := (H.history.aa6 t ht).contMDiffOn
  contMDiffOn_invFun := H.history.yF t ht
noncomputable def jSN (t : ℝ)
    (ht : t ∈ H.generalized.interval) (l7 : t ∉ F.lG) :
    Diffeomorph (𝓡 3) (𝓡 3)
      (H.generalized.slice t).carrier (F.slice t).carrier ∞ where
  toFun := H.history.forward t ht
  invFun := H.history.inverse t ht
  left_inv := H.history.tA t ht
  right_inv x := H.history.z7 t ht (by
    rw [H.b2n, eb9 F t l7]
    exact mem_univ x)
  contMDiff_toFun := H.history.aa6 t ht
  contMDiff_invFun := by
    have hi := H.history.yF t ht
    rw [H.b2n, eb9 F t l7] at hi
    exact contMDiffOn_univ.mp hi
theorem pEi
    (aLl : ∀ t ∈ W.interval, aUJ (F.connection t) t) :
    eOJ H.generalized := by
  intro t ht
  obtain ⟨aKe, hscalar, abH⟩ := aLl t (H.aPg ▸ ht)
  refine ⟨ht, aKe, ?_, ?_⟩
  · intro x
    simpa only [uO.scalar, H.aBH t ht] using
      hscalar (H.history.forward t ht x) (mem_univ _)
  · intro x hx
    have h := abH (H.history.forward t ht x) (mem_univ _) (by
      simpa only [H.ewU t ht] using hx)
    simpa only [uO.scalar, H.aBH t ht,
      H.ewU t ht] using h
end PoincareMT.je
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
theorem pOH
    {C : l5.{u}} {D : l5.{v}}
    [CompactSpace C.carrier] [ConnectedSpace C.carrier]
    (f : Qr (𝓡 3) (𝓡 3) C.carrier D.carrier ∞)
    (hsource : f.source = univ) (x : C.carrier) :
    f.target = connectedComponent (f x) := by
  have afe : Qs f := continuousOn_univ.mp
    (hsource ▸ f.contMDiffOn_toFun.continuousOn)
  have himage : f '' univ = f.target := by
    simpa only [hsource] using f.toPartialEquiv.image_source_eq_target
  have hclosed : IsClosed f.target := by
    rw [← himage]
    exact (isCompact_univ.image afe).isClosed
  have hconnected : IsPreconnected f.target := by
    rw [← himage]
    exact isPreconnected_univ.image f afe.continuousOn
  have hx : f x ∈ f.target := f.map_source (hsource ▸ mem_univ x)
  exact (hconnected.subset_connectedComponent hx).antisymm
    ((show IsClopen f.target from ⟨hclosed, f.open_target⟩).connectedComponent_subset hx)
theorem jVs
    {V : aew.{u}} {J : Set ℝ}
    (G : ab9 V J)
    (hcompact : Ql (univ : Set G.limit.rS.carrier)) :
    ∀ᶠ k in atTop, G.exhaustion.space k = univ := by
  obtain ⟨j, hj⟩ := G.aoZ hcompact
  filter_upwards [eventually_ge_atTop j] with k hk
  exact eq_univ_of_univ_subset (hj.trans (G.exhaustion.avu hk))
theorem l2y
    {V : aew.{u}} {J : Set ℝ}
    (G : ab9 V J)
    (F : ℕ → kW.{u})
    (R : ∀ i, aG8 (V.flow i) (F i))
    (hcompact : Ql (univ : Set G.limit.rS.carrier)) :
    ∀ᶠ k in atTop, G.exhaustion.space k = univ ∧
      ∀ (s : ℝ) (hs : s ∈ Icc (-G.exhaustion.time k) 0)
        (ht : (V.base (G.subsequence k)).1 + s / V.scale (G.subsequence k) ∈
          (V.flow (G.subsequence k)).interval),
        (cCx (G.embedding k) (G.exhaustion.ak0 k)
          (R (G.subsequence k)) s hs ht).target =
        connectedComponent (gIv (G.embedding k)
          (R (G.subsequence k)) s hs ht G.limit.base) := by
  let : CompactSpace G.limit.rS.carrier := isCompact_univ_iff.mp hcompact
  let : ConnectedSpace G.limit.rS.carrier := G.limit.connectedSpace
  filter_upwards [jVs G hcompact] with k hk
  refine ⟨hk, ?_⟩
  intro s hs ht
  exact pOH
    (cCx (G.embedding k) (G.exhaustion.ak0 k)
      (R (G.subsequence k)) s hs ht)
    ((ddH _ _ _ _ _ _).trans hk) G.limit.base
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem xLW {t r rho : ℝ}
    (jD : 0 < rho) (cQ : rho < r) :
    Icc (t - rho ^ 2) t ⊆ Ioc (t - r ^ 2) t := by
  have hsq : rho ^ 2 < r ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr cQ) (add_pos (jD.trans cQ) jD)]
  intro s hs
  exact ⟨by linarith [hs.1], hs.2⟩
theorem xNj {scale : ℝ} (jg : 0 < scale)
    (rho : ℝ) : scale * (rho / Real.sqrt scale) ^ 2 = rho ^ 2 := by
  rw [div_pow, Real.sq_sqrt jg.le]
  field_simp
theorem pNm {scale : ℝ} (jg : 0 < scale)
    (a rho : ℝ) :
    MapsTo (fun s => a + scale * s) (Icc (-(rho / Real.sqrt scale) ^ 2) 0)
      (Icc (a - rho ^ 2) a) := by
  intro s hs
  have hlo := mul_le_mul_of_nonneg_left hs.1 jg.le
  have hhi := mul_le_mul_of_nonneg_left hs.2 jg.le
  have hsq := xNj jg rho
  constructor <;> nlinarith
theorem pNn {scale : ℝ}
    (jg : 0 < scale) (rho : ℝ) :
    scale * rho⁻¹ ^ 2 = (rho / Real.sqrt scale)⁻¹ ^ 2 := by
  rw [inv_div, div_eq_mul_inv, mul_pow, Real.sq_sqrt jg.le]
theorem xL1 {scale rho K : ℝ}
    (jg : 0 < scale) (hK : |K| / scale ≤ rho⁻¹ ^ 2) :
    |K| ≤ (rho / Real.sqrt scale)⁻¹ ^ 2 := by
  rw [← pNn jg]
  have h := (div_le_iff₀ jg).mp hK
  nlinarith
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.je
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
  (e : rJ F C origin scale I U)
private noncomputable def ddD (s : ℝ) (hs : s ∈ I)
    (t : ℝ) (h : t = origin + s / scale) : C.carrier → (F.slice t).carrier := by
  subst t
  exact e.forward s hs
private noncomputable def jUz (s : ℝ) (hs : s ∈ I)
    (t : ℝ) (h : t = origin + s / scale) : (F.slice t).carrier → C.carrier := by
  subst t
  exact e.inverse s hs
private theorem xH0 (s : ℝ) (hs : s ∈ I)
    (t : ℝ) (h : t = origin + s / scale) :
    Qk (𝓡 3) (𝓡 3) ∞ (ddD e s hs t h) U := by
  subst t
  exact e.aa6 s hs
private theorem xH1 (s : ℝ) (hs : s ∈ I)
    (t : ℝ) (h : t = origin + s / scale) :
    Qk (𝓡 3) (𝓡 3) ∞ (jUz e s hs t h)
      (ddD e s hs t h '' U) := by
  subst t
  exact e.yF s hs
private theorem xH2 (s : ℝ) (hs : s ∈ I)
    (t : ℝ) (h : t = origin + s / scale) :
    LeftInvOn (jUz e s hs t h) (ddD e s hs t h) U := by
  subst t
  exact e.tA s hs
private theorem xH3 (s : ℝ) (hs : s ∈ I)
    (t : ℝ) (h : t = origin + s / scale) :
    LeftInvOn (ddD e s hs t h) (jUz e s hs t h)
      (ddD e s hs t h '' U) := by
  subst t
  exact e.z7 s hs
private theorem xH4 (s : ℝ) (hs : s ∈ I)
    (t : ℝ) (h : t = origin + s / scale) (x : C.carrier) :
    HEq (ddD e s hs t h x) (e.forward s hs x) := by
  subst t
  rfl
private theorem xH5 (s : ℝ) (hs : s ∈ I)
    (t : ℝ) (h : t = origin + s / scale) (x : C.carrier) :
    (F.connection t).iQ (ddD e s hs t h x) =
      (F.connection (origin + s / scale)).iQ (e.forward s hs x) := by
  subst t
  rfl
private theorem xH6 (a b : ℝ) (hab : a < b)
    (hJ : Icc a b ⊆ F.vO) (hS : Disjoint F.lG (Ioc a b))
    (s : ℝ) (hs : s ∈ I) (t : ℝ) (ht : t ∈ I)
    (s' t' : ℝ) (jUA : s' = origin + s / scale)
    (fUX : t' = origin + t / scale)
    (hs' : s' ∈ Icc a b) (ht' : t' ∈ Icc a b) (x : C.carrier) (hx : x ∈ U) :
    (F.am3 a b hab hJ hS).transport ⟨s', hs'⟩ ⟨t', ht'⟩
      (ddD e s hs s' jUA x) = ddD e t ht t' fUX x := by
  subst s'
  subst t'
  exact e.aNd a b hab hJ hS s hs t ht hs' ht' x hx
private theorem xH7 (s : ℝ) (hs : s ∈ I)
    (t : ℝ) (h : t = origin + s / scale) (hT : t ∈ F.lG)
    [Nonempty (F.slice t).carrier] (aXo : ∃ s' ∈ I, s' < s) :
    ddD e s hs t h '' U ⊆ interior (F.event t hT).at5 := by
  subst t
  exact e.bcA s hs hT aXo
private theorem xH8 (s : ℝ) (hs : s ∈ I)
    (t : ℝ) (ht : t ∈ I) (s' t' : ℝ)
    (jUA : s' = origin + s / scale) (fUX : t' = origin + t / scale)
    (hT : s' ∈ F.lG) [Nonempty (F.slice s').carrier]
    (ht' : t' ∈ Ico (F.event s' hT).kQ s') (x : C.carrier) (hx : x ∈ U) :
    ((F.event s' hT).abr ⟨t', ht'⟩).symm
      (ddD e t ht t' fUX x) ∈ interior (F.event s' hT).acu := by
  subst s'
  subst t'
  exact e.aVR s hs hT t ht ht' x hx
private theorem xH9 (s : ℝ) (hs : s ∈ I)
    (t : ℝ) (ht : t ∈ I) (s' t' : ℝ)
    (jUA : s' = origin + s / scale) (fUX : t' = origin + t / scale)
    (hT : s' ∈ F.lG) [Nonempty (F.slice s').carrier]
    (ht' : t' ∈ Ico (F.event s' hT).kQ s') (x : C.carrier) (hx : x ∈ U) :
    (F.event s' hT).abT.map
      (((F.event s' hT).abr ⟨t', ht'⟩).symm
        (ddD e t ht t' fUX x)) = ddD e s hs s' jUA x := by
  subst s'
  subst t'
  exact e.aY5 s hs hT t ht ht' x hx
variable {eUZ dqB : ℝ} {J : Set ℝ}
  (jg : 0 < dqB) (hJ : J.OrdConnected) (phi : ℝ → ℝ)
  (hmem : MapsTo phi J I) (hmono : StrictMonoOn phi J)
  (lB : ∀ s ∈ J, eUZ + s / dqB = origin + phi s / scale)
noncomputable def bm9 :
    rJ F C eUZ dqB J U where
  iO := jg
  aJd := hJ
  afN := by
    rintro _ ⟨s, hs, rfl⟩
    change eUZ + s / dqB ∈ F.vO
    rw [lB s hs]
    exact e.afN (mem_image_of_mem _ (hmem hs))
  forward := fun s hs => ddD e (phi s) (hmem hs) _ (lB s hs)
  inverse := fun s hs => jUz e (phi s) (hmem hs) _ (lB s hs)
  aa6 := fun s hs => xH0 e (phi s) (hmem hs) _ (lB s hs)
  yF := fun s hs => xH1 e (phi s) (hmem hs) _ (lB s hs)
  tA := fun s hs => xH2 e (phi s) (hmem hs) _ (lB s hs)
  z7 := fun s hs => xH3 e (phi s) (hmem hs) _ (lB s hs)
  aNd := fun a b hab hK hS s hs t ht hs' ht' x hx =>
    xH6 e a b hab hK hS (phi s) (hmem hs) (phi t) (hmem ht) _ _
      (lB s hs) (lB t ht) hs' ht' x hx
  bcA := by
    intro s hs hT _ aXo
    apply xH7 e (phi s) (hmem hs) _ (lB s hs) hT
    obtain ⟨t, ht, hts⟩ := aXo
    exact ⟨phi t, hmem ht, hmono ht hs hts⟩
  aVR := fun s hs hT _ t ht ht' x hx =>
    xH8 e (phi s) (hmem hs) (phi t) (hmem ht) _ _
      (lB s hs) (lB t ht) hT ht' x hx
  aY5 := fun s hs hT _ t ht ht' x hx =>
    xH9 e (phi s) (hmem hs) (phi t) (hmem ht) _ _
      (lB s hs) (lB t ht) hT ht' x hx
theorem bo7 (s : ℝ) (hs : s ∈ J) (x : C.carrier) :
    HEq ((bm9 e jg hJ phi hmem hmono lB).forward s hs x)
      (e.forward (phi s) (hmem hs) x) := by
  exact xH4 e (phi s) (hmem hs) _ (lB s hs) x
theorem jUa {K : ℝ}
    (hK : ∀ s (hs : s ∈ I), ∀ x ∈ U,
      (F.connection (origin + s / scale)).iQ (e.forward s hs x) ≤ K)
    (s : ℝ) (hs : s ∈ J) (x : C.carrier) (hx : x ∈ U) :
    (F.connection (eUZ + s / dqB)).iQ
      ((bm9 e jg hJ phi hmem hmono lB).forward s hs x) ≤ K := by
  change (F.connection _).iQ
    (ddD e (phi s) (hmem hs) _ (lB s hs) x) ≤ K
  rw [xH5]
  exact hK (phi s) (hmem hs) x hx
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.je
open PoincareMT.je
theorem xLO
    {G : uO.{u}} {F : kW.{u}}
    {C : l5.{u}} {origin scale : ℝ}
    {I : Set ℝ} {U : Set C.carrier}
    (e : abI G C origin scale I U) (hU : IsOpen U)
    (R : aG8 G F) (s : ℝ) (hs : s ∈ I)
    (ht : origin + s / scale ∈ G.interval) {x : C.carrier} (hx : x ∈ U)
    (v : Qb (𝓡 3) x) :
    (F.metric (origin + s / scale)).cV
        (cCx e hU R s hs ht x)
        (mfderiv (𝓡 3) (𝓡 3) (cCx e hU R s hs ht) x v) =
      (G.metric (origin + s / scale)).cV (e.forward s hs x)
        (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v) := by
  have heq := jU4 e hU R s hs ht hx v v
  dsimp only [abI.abL] at heq
  exact congrArg Real.sqrt (mul_left_cancel₀ e.iO.ne' heq)
variable {V : aew.{u}} {J : Set ℝ}
  (G : ab9 V J)
private local instance : Qc G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : Qe (Qa ℝ (Fin 3)) G.limit.carrier.carrier :=
  G.limit.carrier.chartedSpace
private local instance : Qh (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
theorem l1L
    (F : ℕ → kW.{u})
    (R : ∀ i, aG8 (V.flow i) (F i))
    {K : Set G.limit.rS.carrier} (hK : Ql K)
    (t : ℝ) (ht : t ∈ J) {lambda : ℝ}
    (aaY : 0 < lambda) (gIu : lambda < 1) :
    ∀ᶠ k in atTop,
      K ⊆ G.exhaustion.space k ∧ t ∈ Icc (-G.exhaustion.time k) 0 ∧
      ∀ hs : t ∈ Icc (-G.exhaustion.time k) 0,
        ∀ ht' : (V.base (G.subsequence k)).1 + t / V.scale (G.subsequence k) ∈
            (V.flow (G.subsequence k)).interval,
          let chart := cCx (G.embedding k)
            (G.exhaustion.ak0 k) (R (G.subsequence k)) t hs ht'
          ∀ x ∈ K, ∀ v : Qb (𝓡 3) x,
            (G.limit.flow.metric t).cV x v ≤
                (Real.sqrt (V.scale (G.subsequence k)) / lambda) *
                  ((F (G.subsequence k)).metric
                    ((V.base (G.subsequence k)).1 + t / V.scale (G.subsequence k))).cV
                    (chart x) (mfderiv (𝓡 3) (𝓡 3) chart x v) ∧
              ((F (G.subsequence k)).metric
                ((V.base (G.subsequence k)).1 + t / V.scale (G.subsequence k))).cV
                (chart x) (mfderiv (𝓡 3) (𝓡 3) chart x v) ≤
                  (1 / (lambda * Real.sqrt (V.scale (G.subsequence k)))) *
                    (G.limit.flow.metric t).cV x v := by
  filter_upwards [pNq
    G hK t ht aaY gIu] with k hk
  refine ⟨hk.1, hk.2.1, ?_⟩
  intro hs ht' chart x hx v
  dsimp only [chart]
  rw [xLO (G.embedding k)
    (G.exhaustion.ak0 k) (R (G.subsequence k)) t hs ht' (hk.1 hx) v]
  exact hk.2.2 x hx v hs
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace PoincareMT.je
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private theorem pFl (D : aO g) (x : M)
    (u w z : Qb (𝓡 n) x) : D.jW x u u w z = 0 := by
  linarith only [D.awa x u u w z]
private theorem gHm (D : aO g) (x : M)
    (u w z : Qb (𝓡 n) x) : D.jW x 0 u w z = 0 := by
  simpa only [zero_smul, zero_mul] using D.bnX x 0 u u w z
private theorem jS5 (D : aO g) (x : M)
    (u w : Qb (𝓡 n) x) (hpos : 0 < D.jW x u w u w)
    (a b : ℝ)
    (ha : D.jW x (a • u + b • w) w u w = 0)
    (hb : D.jW x (a • u + b • w) u u w = 0) : a = 0 ∧ b = 0 := by
  have ha0 : a = 0 := by
    have hh : a * D.jW x u w u w = 0 := by
      simpa only [D.ceb, D.bnX,
        pFl, mul_zero, add_zero] using ha
    exact (mul_eq_zero.mp hh).resolve_right (ne_of_gt hpos)
  have hb0 : b = 0 := by
    have hh : b * (-D.jW x u w u w) = 0 := by
      simpa only [D.ceb, D.bnX,
        pFl, mul_zero, zero_add, D.awa x w u u w]
        using hb
    exact (mul_eq_zero.mp hh).resolve_right (neg_ne_zero.mpr (ne_of_gt hpos))
  exact ⟨ha0, hb0⟩
theorem xoT
    (D : aO g) (hD : D.adt) (x : M)
    (hsec : ∀ u w : Qb (𝓡 n) x, 0 ≤ D.jW x u w u w)
    (v u w : Qb (𝓡 n) x) (hv : v ≠ 0) (aag : D.e4 x v v = 0)
    (hpos : 0 < D.jW x u w u w) :
    v ∉ Submodule.span ℝ ({u, w} : Set (Qb (𝓡 n) x)) := by
  rintro hmem
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
  have hzero := bY.Splitting.fiK
    D hD x hsec aag
  have hc := jS5 D x u w hpos a b
    (by rw [hab]; exact hzero w u w) (by rw [hab]; exact hzero u u w)
  apply hv
  simp only [← hab, hc.1, hc.2, zero_smul, zero_add]
theorem xoU
    (D : aO g) (hD : D.adt) (x : M)
    (hsec : ∀ u w : Qb (𝓡 n) x, 0 ≤ D.jW x u w u w)
    (L : Qa ℝ (Fin 2) →ₗ[ℝ] Qb (𝓡 n) x)
    (v : Qb (𝓡 n) x) (hv : v ≠ 0) (aag : D.e4 x v v = 0)
    (adH : ∃ a b, 0 < D.jW x (L a) (L b) (L a) (L b)) :
    Function.Injective L ∧ v ∉ range L := by
  obtain ⟨a, b, hab⟩ := adH
  have hLI : LinearIndependent ℝ ![L a, L b] := by
    apply linearIndependent_fin2.mpr
    constructor
    · intro hb
      have heq : L b = 0 := hb
      have hc := jS5 D x (L a) (L b) hab 0 1
        (by simp only [zero_smul, one_smul, zero_add, heq]; exact gHm D x _ _ _)
        (by simp only [zero_smul, one_smul, zero_add, heq]; exact gHm D x _ _ _)
      norm_num at hc
    · intro c hc
      have heq : c • L b = L a := hc
      have hz : (1 : ℝ) • L a + (-c) • L b = 0 := by
        rw [one_smul, ← heq, neg_smul, add_neg_cancel]
      have hcoef := jS5 D x (L a) (L b) hab 1 (-c)
        (by rw [hz]; exact gHm D x _ _ _) (by rw [hz]; exact gHm D x _ _ _)
      norm_num at hcoef
  have hsource : LinearIndependent ℝ ![a, b] := by
    apply LinearIndependent.of_comp L
    have heq : L ∘ ![a, b] = ![L a, L b] := by
      funext i
      fin_cases i <;> rfl
    rw [heq]
    exact hLI
  have hspan : Submodule.span ℝ ({a, b} : Set (Qa ℝ (Fin 2))) = ⊤ := by
    simpa only [Matrix.range_cons_cons_empty] using
      hsource.span_eq_top_of_card_eq_finrank (by simp)
  have azW (z : Qa ℝ (Fin 2)) : ∃ c d : ℝ, c • a + d • b = z := by
    apply Submodule.mem_span_pair.mp
    rw [hspan]
    trivial
  constructor
  · apply (injective_iff_map_eq_zero L).mpr
    intro z hz
    obtain ⟨c, d, rfl⟩ := azW z
    have hh : c • L a + d • L b = 0 := by simpa only [map_add, map_smul] using hz
    have hc := jS5 D x (L a) (L b) hab c d
      (by rw [hh]; exact gHm D x _ _ _) (by rw [hh]; exact gHm D x _ _ _)
    simp only [hc.1, hc.2, zero_smul, zero_add]
  · rintro ⟨z, hz⟩
    apply xoT D hD x hsec v (L a) (L b)
      hv aag hab
    obtain ⟨c, d, rfl⟩ := azW z
    apply Submodule.mem_span_pair.mpr
    exact ⟨c, d, by simpa only [map_add, map_smul] using hz⟩
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT.je
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {J : Set ℝ} {g : ℝ → RiemannianMetric n M}
theorem xrN
    (hg : RiemannianMetric.ahF g J)
    {f : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (hf : Qm (𝓡 n) (𝓡 n) ∞ f x) {t : ℝ} (ht : t ∈ J) :
    ContDiffWithinAt ℝ ∞
      (fun p : ℝ × Qa ℝ (Fin n) => (g p.1).c7 f p.2)
      (J ×ˢ univ) (t, x) := by
  have hs := Poincare.Gluing.dOx hg hf ht
  have hc := ((contMDiffWithinAt_hom_bundle _).mp hs).2
  simp only [RiemannianMetric.dNh
    (n := n) (M := EuclideanSpace ℝ (Fin n)) (fun _ _ => rfl)] at hc
  have hid : Qm 𝓘(ℝ, ℝ × Qa ℝ (Fin n))
      (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun p : ℝ × Qa ℝ (Fin n) => (p.1, p.2)) (t, x) :=
    contDiffAt_fst.contMDiffAt.prodMk contDiffAt_snd.contMDiffAt
  convert! (hc.comp (t, x) hid.contMDiffWithinAt (fun p hp => hp)).contDiffWithinAt using 1
theorem xrO
    (hg : RiemannianMetric.ahF g J)
    {U : Set (Qa ℝ (Fin n))} {f : Qa ℝ (Fin n) → M}
    (hf : ∀ x ∈ U, Qm (𝓡 n) (𝓡 n) ∞ f x) :
    Qn ℝ ∞
      (fun p : ℝ × Qa ℝ (Fin n) => (g p.1).c7 f p.2)
      (J ×ˢ U) := by
  intro p hp
  exact (xrN hg (hf p.2 hp.2) hp.1).mono
    (prod_mono subset_rfl (subset_univ U))
theorem xrG
    (hg : RiemannianMetric.ahF g J)
    (D : ∀ t, aO (g t)) (x : M) (v w : Qb (𝓡 n) x) :
    ContinuousOn (fun t => (D t).e4 x v w) J := by
  let c := extChartAt (𝓡 n) x
  have hc : Qn ℝ ∞
      (fun p : ℝ × Qa ℝ (Fin n) => (g p.1).c7 c.symm p.2)
      (J ×ˢ c.target) := by
    apply xrO hg
    intro y hy
    exact (contMDiffWithinAt_extChartAt_symm_target (n := ∞) x hy).contMDiffAt
      (extChartAt_target_mem_nhds' hy)
  intro t ht
  apply aO.jBf D (D t) x v w
  intro r _ a b
  have hscalar := (hc.clm_apply
    (contDiffOn_const (c := EuclideanSpace.basisFun (Fin n) ℝ a))).clm_apply
      (contDiffOn_const (c := EuclideanSpace.basisFun (Fin n) ℝ b))
  have nQ := xrP (isOpen_extChartAt_target x) hscalar r
  have htime := nQ.continuousOn.comp
    (continuous_id.prodMk (continuous_const (y := c x))).continuousOn
    (show MapsTo (fun s : ℝ => (s, c x)) J (J ×ˢ c.target) from
      fun s hs => ⟨hs, mem_extChartAt_target x⟩)
  exact htime t ht
end PoincareMT.je
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v w
namespace PoincareMT.au6
variable {X : Type u} {Y : Type v} [Qc X] [Qc Y]
  [Qe (Qa ℝ (Fin 3)) X]
  [Qe (Qa ℝ (Fin 3)) Y]
  [Qh (𝓡 3) ∞ X] [Qh (𝓡 3) ∞ Y]
theorem bIS
    (g : RiemannianMetric 3 X) {U : Set X} {γ : ℝ → X}
    {a b : ℝ} (hab : a ≤ b)
    (hγ : Qk 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Set.Icc a b))
    (hU : Set.MapsTo γ (Set.Icc a b) U) :
    adk g U (γ a) (γ b) ≤ g.pathELength γ a b := by
  let r : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.lineMap a b
  have hrange : Set.MapsTo r (Set.Icc 0 1) (Set.Icc a b) := by
    rw [Set.mapsTo_iff_image_subset, show (r : ℝ → ℝ) = AffineMap.lineMap a b from rfl,
      ← segment_eq_image_lineMap, segment_eq_Icc hab]
  have hcomp : Qk 𝓘(ℝ, ℝ) (𝓡 3) 1 (γ ∘ r) (Set.Icc 0 1) :=
    hγ.comp r.contDiff.contMDiff.contMDiffOn hrange
  have uj : g.pathELength (γ ∘ r) 0 1 = g.pathELength γ a b := by
    let : Bundle.RiemannianBundle (Qb (𝓡 3) : X → Type _) :=
      ⟨g.toRiemannianMetric⟩
    change Manifold.pathELength (𝓡 3) (γ ∘ r) 0 1 =
      Manifold.pathELength (𝓡 3) γ a b
    have h := Manifold.pathELength_comp_of_monotoneOn (I := 𝓡 3) (M := X)
      (γ := γ) (f := r) zero_le_one
      ((AffineMap.lineMap_mono hab).monotoneOn (Set.Icc 0 1))
      r.differentiableOn
      (by simpa [r, ContinuousAffineMap.coe_lineMap_eq] using
        hγ.mdifferentiableOn one_ne_zero)
    simpa [r, ContinuousAffineMap.coe_lineMap_eq] using h
  apply sInf_le
  refine ⟨γ ∘ r, hcomp, ?_, ?_, Set.mapsTo_iff_image_subset.mp (hU.comp hrange),
    uj.symm⟩
  · simp [r, ContinuousAffineMap.coe_lineMap_eq]
  · simp [r, ContinuousAffineMap.coe_lineMap_eq]
theorem yxc
    (g : RiemannianMetric 3 X) (h : RiemannianMetric 3 Y)
    {f : X → Y} {U : Set X} {C : ℝ} (hC : 0 < C)
    (hf : ∀ x ∈ U, Qm (𝓡 3) (𝓡 3) ∞ f x)
    (d7 : ∀ x ∈ U, ∀ v : Qb (𝓡 3) x,
      h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
        (mfderiv (𝓡 3) (𝓡 3) f x v) ≤ C ^ 2 * g.inner x v v)
    {γ : ℝ → X} {a b : ℝ}
    (hγ : Qk 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Set.Icc a b))
    (hU : Set.MapsTo γ (Set.Icc a b) U) :
    h.pathELength (f ∘ γ) a b ≤ ENNReal.ofReal C * g.pathELength γ a b := by
  have hb := adY.pDN
    (ac3 g (C ^ 2) (sq_pos_of_pos hC)) h hf d7 hγ
    (Set.mapsTo_iff_image_subset.mp hU)
  rwa [gl1, Real.sqrt_sq hC.le] at hb
theorem p1R
    (g : RiemannianMetric 3 X) (h : RiemannianMetric 3 Y)
    {f : X → Y} {U : Set X} {C : ℝ} (hC : 0 < C)
    (hf : ∀ x ∈ U, Qm (𝓡 3) (𝓡 3) ∞ f x)
    (d7 : ∀ x ∈ U, ∀ v : Qb (𝓡 3) x,
      h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
        (mfderiv (𝓡 3) (𝓡 3) f x v) ≤ C ^ 2 * g.inner x v v)
    {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hγ : Qk 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Set.Icc a b))
    (hU : Set.MapsTo γ (Set.Icc a b) U) :
    h.edist (f (γ a)) (f (γ b)) ≤ ENNReal.ofReal C * g.pathELength γ a b := by
  have hb := adY.eTF
    (ac3 g (C ^ 2) (sq_pos_of_pos hC)) h hf d7 hab hγ
    (Set.mapsTo_iff_image_subset.mp hU)
  rwa [gl1, Real.sqrt_sq hC.le] at hb
theorem ytT
    {Z : Type w} [Qc Z]
    [Qe (Qa ℝ (Fin 3)) Z] [Qh (𝓡 3) ∞ Z]
    (g : RiemannianMetric 3 X) (h : RiemannianMetric 3 Y)
    (k : RiemannianMetric 3 Z) {f : X → Y} {c : Y → Z}
    {U : Set X} {V : Set Y} {C : ℝ} (hC : 0 < C)
    (hf : ∀ x ∈ U, Qm (𝓡 3) (𝓡 3) ∞ f x)
    (d7 : ∀ x ∈ U, ∀ v : Qb (𝓡 3) x,
      h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
        (mfderiv (𝓡 3) (𝓡 3) f x v) ≤ C ^ 2 * g.inner x v v)
    (hfV : Set.MapsTo f U V)
    (b6x : ∀ x ∈ V, ∀ y ∈ V,
      k.edist (c x) (c y) ≤ adk h V x y)
    {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hγ : Qk 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Set.Icc a b))
    (hU : Set.MapsTo γ (Set.Icc a b) U) :
    k.edist (c (f (γ a))) (c (f (γ b))) ≤
      ENNReal.ofReal C * g.pathELength γ a b := by
  have hcomp : Qk 𝓘(ℝ, ℝ) (𝓡 3) 1 (f ∘ γ) (Set.Icc a b) := by
    intro t ht
    exact ((hf (γ t) (hU ht)).of_le (by simp)).comp_contMDiffWithinAt t (hγ t ht)
  exact (b6x _ (hfV (hU ⟨le_rfl, hab⟩)) _ (hfV (hU ⟨hab, le_rfl⟩))).trans
    ((bIS h hab hcomp (hfV.comp hU)).trans
      (yxc g h hC hf d7 hγ hU))
theorem mbg [RegularSpace Y]
    (g : RiemannianMetric 3 X) (h : RiemannianMetric 3 Y)
    {ι : Type*} (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) (f : X → Y)
    {C : ℝ} (hC : 0 < C)
    (hlocal : ∀ i, ∀ (γ : ℝ → X) (a b : ℝ), a ≤ b →
      Qk 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Set.Icc a b) →
      Set.MapsTo γ (Set.Icc a b) (U i) →
      h.edist (f (γ a)) (f (γ b)) ≤ ENNReal.ofReal C * g.pathELength γ a b)
    (x y : X) : h.edist (f x) (f y) ≤ ENNReal.ofReal C * g.edist x y := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : Y → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let : Qx (Qa ℝ (Fin 3))
      (Qb (𝓡 3) : Y → Type _) :=
    ⟨⟨h.inner, h.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : PseudoEMetricSpace Y := PseudoEMetricSpace.ofRiemannianMetric (𝓡 3) Y
  exact Manifold.ywX U hU hcover f
    (ENNReal.ofReal_ne_zero_iff.mpr hC) ENNReal.ofReal_ne_top hlocal x y
theorem p2I [RegularSpace Y]
    (g : RiemannianMetric 3 X) (h : RiemannianMetric 3 Y)
    {f : X → Y} {C : ℝ} (hC : 0 < C)
    (hf : Qj (𝓡 3) (𝓡 3) ∞ f)
    (d7 : ∀ x, ∀ v : Qb (𝓡 3) x,
      h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
        (mfderiv (𝓡 3) (𝓡 3) f x v) ≤ C ^ 2 * g.inner x v v)
    (x y : X) : h.edist (f x) (f y) ≤ ENNReal.ofReal C * g.edist x y := by
  apply mbg g h (fun _ : Unit => Set.univ)
    (fun _ => isOpen_univ) (fun _ => ⟨(), Set.mem_univ _⟩) f hC
  intro _ γ a b hab hγ hU
  exact p1R g h hC (fun z _ => hf z)
    (fun z _ => d7 z) hab hγ hU
end PoincareMT.au6
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure dVw
    {g₀ : k5}
    (D : ayb.{u} g₀)
    (T : ℝ) (hT : T ∈ D.flow.lG)
    [Nonempty (D.flow.slice T).carrier] where
  topology : ytL D T hT
  parent : aAY (D.flow.slice (D.flow.event T hT).kQ)
  child : aAY (D.flow.slice T)
  x8T : ∃ i : Fin topology.conclusion.a4D,
    topology.conclusion.kind i = .awG ∧
      topology.conclusion.bA8 i = Set.range child.inclusion
  admissible : ayj D.flow
  cAu : ℝ → RiemannianMetric 3 parent.carrier.carrier
  bSW : RiemannianMetric 3 child.carrier.carrier
  jAk : ∀ t : Set.Ico (D.flow.event T hT).kQ T,
    ∀ x v w, ((D.flow.event T hT).aiO.metric t.1).inner (parent.inclusion x)
      (mfderiv (𝓡 3) (𝓡 3) parent.inclusion x v)
      (mfderiv (𝓡 3) (𝓡 3) parent.inclusion x w) =
        (cAu t.1).inner x v w
  jAf : ∀ x v w, (D.flow.metric T).inner (child.inclusion x)
    (mfderiv (𝓡 3) (𝓡 3) child.inclusion x v)
    (mfderiv (𝓡 3) (𝓡 3) child.inclusion x w) = bSW.inner x v w
  separating : ∀ i : Fin (D.flow.event T hT).w6,
    (parent.inclusion ⁻¹' ((D.flow.event T hT).aaA.inverse ''
      ((D.flow.event T hT).vP i).b9.lK)).Nonempty →
    gJA
      (parent.inclusion ⁻¹' ((D.flow.event T hT).aaA.inverse ''
        ((D.flow.event T hT).vP i).b9.lK))
  retained : Set parent.carrier.carrier
  c2l : retained =
    {x | parent.inclusion x ∈ interior (D.flow.event T hT).acu ∧
      (D.flow.event T hT).abT.map (parent.inclusion x) ∈
        Set.range child.inclusion}
  dFA : IsOpen retained
  bUc : ∀ x ∈ retained,
    parent.inclusion x ∈ interior (D.flow.event T hT).acu
  iz0 : ∀ x ∈ retained,
      (D.flow.event T hT).abT.map (parent.inclusion x) ∈ Set.range child.inclusion
  inherited : retained.Nonempty
structure fo6
    {g₀ : k5} {D : ayb.{u} g₀}
    {T : ℝ} {hT : T ∈ D.flow.lG}
    [Nonempty (D.flow.slice T).carrier]
    (I : dVw D T hT) where
  map : ContinuousMap I.parent.carrier.carrier I.child.carrier.carrier
  da0 : I.child.carrier.carrier
  based : map I.parent.basepoint = da0
  c3r : ∀ x ∈ I.retained,
    I.child.inclusion (map x) = (D.flow.event T hT).abT.map
      (I.parent.inclusion x)
  dFA : IsOpen I.retained
  p1O : IsOpen (I.child.inclusion '' map '' I.retained)
  cCe : Qk (𝓡 3) (𝓡 3) ∞ map I.retained
  bTJ : ∀ x ∈ I.retained, ∀ v w : Qb (𝓡 3) x,
    I.bSW.inner (map x)
      (mfderiv (𝓡 3) (𝓡 3) map x v)
      (mfderiv (𝓡 3) (𝓡 3) map x w) =
      (D.flow.event T hT).ani.inner
        ((D.flow.event T hT).aaA.map (I.parent.inclusion x))
        (mfderiv (𝓡 3) (𝓡 3) (D.flow.event T hT).aaA.map
          (I.parent.inclusion x) (mfderiv (𝓡 3) (𝓡 3) I.parent.inclusion x v))
        (mfderiv (𝓡 3) (𝓡 3) (D.flow.event T hT).aaA.map
          (I.parent.inclusion x) (mfderiv (𝓡 3) (𝓡 3) I.parent.inclusion x w))
  jZg : ℝ
  ytM : 0 < jZg
  ytN : jZg ≤ T - (D.flow.event T hT).kQ
  iBT : ∀ x ∉ I.retained,
    ∃ i : Fin (D.flow.event T hT).w6,
      I.child.inclusion (map x) ∈ ((D.flow.event T hT).caps i).carrier
  p1P : ∀ eta : ℝ, 0 < eta →
    ∃ d : ℝ, 0 < d ∧ d ≤ jZg ∧
      ∀ t : ℝ, T - d < t → t < T →
        ∀ x y,
          I.bSW.edist (map x) (map y) ≤
            ENNReal.ofReal (1 + eta) * (I.cAu t).edist x y
noncomputable def bST
    (K : agd) : ℝ := K.a2X
noncomputable def bSU
    (K : agd) : ℝ := K.R₀ ^ (-1 / 2 : ℝ)
structure aO9
    {g₀ : k5}
    (D : ayb.{u} g₀) where
  comparison : ∀ (T : ℝ) (hT : T ∈ D.flow.lG)
      [Nonempty (D.flow.slice T).carrier],
      ∀ I : dVw D T hT,
        D.flow.parameters.delta T < bST
          D.flow.aj5 →
        D.flow.parameters.h T < bSU
          D.flow.aj5 →
        Nonempty (fo6 I)
end PoincareMT
end
section
noncomputable section
open CategoryTheory HomologicalComplex Set
open Poincare.Topology
universe u
namespace PoincareMT.au6.Topology
variable {X Y : Type u} [Qc X] [Qc Y]
theorem yu8
    (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : MapsTo f A B) (n : Nat) :
    a9o A n ≫ homologyMap (aqg f hf) n =
      homologyMap (aju.map (TopCat.ofHom f)) n ≫
        a9o B n := by
  simpa only [a9o, homologyMap_comp] using
    congrArg (fun k => homologyMap k n) (bjA f hf)
theorem yu9
    [T1Space X] [T1Space Y] (f : C(X, Y)) (x : X)
    (e : Qg X Y) (hx : x ∈ e.source)
    (he : EqOn f e e.source)
    (hf : MapsTo f ({x}ᶜ : Set X) ({f x}ᶜ : Set Y)) (n : Nat) :
    IsIso (homologyMap (aqg f hf) n) := by
  let A : Set e.source := (Subtype.val : e.source → X) ⁻¹' ({x}ᶜ : Set X)
  let B : Set e.target := (Subtype.val : e.target → Y) ⁻¹' ({f x}ᶜ : Set Y)
  have hpair (z : e.source) : z ∈ A ↔ e.toHomeomorphSourceTarget z ∈ B := by
    change z.val ≠ x ↔ e z.val ≠ f x
    rw [he hx]
    constructor
    · intro hz hzx
      exact hz (e.injOn z.property hx hzx)
    · intro hz hzx
      exact hz (congrArg e hzx)
  let E := eWt e.toHomeomorphSourceTarget A B hpair
  let iX := mbw x e.source
  let iY := mbw (f x) e.target
  let jX : C(e.source, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let jY : C(e.target, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  have hX : agk A ≫ iX =
      aju.map (TopCat.ofHom jX) ≫
        agk ({x}ᶜ : Set X) :=
    bjA jX (fun _ hz => hz)
  have hY : agk B ≫ iY =
      aju.map (TopCat.ofHom jY) ≫
        agk ({f x}ᶜ : Set Y) :=
    bjA jY (fun _ hz => hz)
  have hE : agk A ≫ E.hom =
      aju.map
        (TopCat.ofHom (e.toHomeomorphSourceTarget : C(e.source, e.target))) ≫
          agk B :=
    gKM _ _ _ _
  have hmaps : TopCat.ofHom jX ≫ TopCat.ofHom f =
      TopCat.ofHom (e.toHomeomorphSourceTarget : C(e.source, e.target)) ≫
        TopCat.ofHom jY := by
    ext z
    exact he z.property
  have aek : iX ≫ aqg f hf = E.hom ≫ iY := by
    apply (cancel_epi (agk A)).mp
    calc
      agk A ≫ (iX ≫ aqg f hf) =
          aju.map (TopCat.ofHom jX) ≫
            aju.map (TopCat.ofHom f) ≫
              agk ({f x}ᶜ : Set Y) := by
        rw [← Category.assoc, hX, Category.assoc, bjA]
      _ = aju.map
          (TopCat.ofHom (e.toHomeomorphSourceTarget : C(e.source, e.target))) ≫
            aju.map (TopCat.ofHom jY) ≫
              agk ({f x}ᶜ : Set Y) := by
        rw [← Category.assoc, ← aju.map_comp, hmaps,
          aju.map_comp, Category.assoc]
      _ = agk A ≫ (E.hom ≫ iY) := by
        rw [← Category.assoc (agk A), hE,
          Category.assoc, hY]
  let : IsIso (homologyMap iX n) :=
    p2q x e.source e.open_source hx n
  have hy : f x ∈ e.target := by
    rw [he hx]
    exact e.map_source hx
  let : IsIso (homologyMap iY n) :=
    p2q (f x) e.target e.open_target hy n
  have hhom := congrArg (fun k => homologyMap k n) aek
  rw [homologyMap_comp, homologyMap_comp] at hhom
  apply (isIso_comp_left_iff (homologyMap iX n) _).mp
  rw [hhom]
  infer_instance
theorem yva
    [T2Space X] [RegularSpace X] [CompactSpace X] [Qw X]
    (n : Nat) (x : X)
    (hD : ∀ K : Set X, Ql K → aTK K n)
    (omega : ∀ z : X, aiG ({z} : Set X) n)
    (basis : ∀ z : X, Int ≃ₗ[Int] aiG ({z} : Set X) n)
    (hbasis : ∀ z : X, basis z 1 = omega z)
    (hlocal : ∀ z : X, ∃ U : Set X, IsOpen U ∧ z ∈ U ∧
      ∃ b : aiG U n,
        ∀ w : X, ∀ hw : w ∈ U,
          ahH (singleton_subset_iff.mpr hw) n b = omega w) :
    Function.Bijective
      (ahH (subset_univ ({x} : Set X)) n) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    apply hD univ isCompact_univ
    intro z _
    apply (basis z).symm.injective
    rw [map_zero]
    have hc := (fpc
      n omega basis hbasis hlocal a).apply_eq_of_preconnectedSpace z x
    exact hc.trans (by rw [ha, map_zero])
  · obtain ⟨a, ha, _⟩ := eWu
      n hD omega univ isCompact_univ (fun z _ => hlocal z)
    intro b
    refine ⟨(basis x).symm b • a, ?_⟩
    rw [map_zsmul, ha x (mem_univ x), ← hbasis x, ← map_zsmul]
    simpa only [zsmul_eq_mul, Int.cast_id, mul_one] using
      (basis x).apply_symm_apply b
theorem p2r
    [T2Space X] [CompactSpace X]
    [Qe (Qa Real (Fin 3)) X]
    [SimplyConnectedSpace X] (x : X) :
    IsIso (a9o ({x}ᶜ : Set X) 3) := by
  classical
  obtain ⟨omega, hgen, hlocal⟩ := eyw x
  choose basis hbasis using hgen
  have hbij := yva 3 x
    (fun K hK => (edE K hK).2)
    omega basis hbasis hlocal
  let r := ahH (subset_univ ({x} : Set X)) 3
  let : IsIso r := (ConcreteCategory.isIso_iff_bijective r).mpr hbij
  have r8 : IsIso (a9o ((univ : Set X)ᶜ) 3) := by
    rw [compl_univ]
    let := eWv (X := X)
    change IsIso ((homologyFunctor (ModuleCat.{u} Int) (ComplexShape.down Nat) 3).map _)
    infer_instance
  let := r8
  have xg : a9o ((univ : Set X)ᶜ) 3 ≫ r =
      a9o ({x}ᶜ : Set X) 3 := by
    change homologyMap (agk _) 3 ≫
      homologyMap (aP0 _) 3 = _
    rw [← homologyMap_comp, bBa]
  rw [← xg]
  infer_instance
theorem yvb
    [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
    [Qe (Qa Real (Fin 3)) X]
    [Qe (Qa Real (Fin 3)) Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (f : C(X, Y)) (x : X) (e : Qg X Y)
    (hx : x ∈ e.source) (he : EqOn f e e.source)
    (hunique : ∀ z : X, f z = f x → z = x) :
    Function.Bijective
      (homologyMap (aju.map (TopCat.ofHom f)) 3) := by
  let hf : MapsTo f ({x}ᶜ : Set X) ({f x}ᶜ : Set Y) :=
    fun z hz hzx => hz (hunique z hzx)
  let : IsIso (homologyMap (aqg f hf) 3) :=
    yu9 f x e hx he hf 3
  let : IsIso (a9o ({x}ᶜ : Set X) 3) :=
    p2r x
  let : IsIso (a9o ({f x}ᶜ : Set Y) 3) :=
    p2r (f x)
  have aek := yu8 f hf 3
  have hcomp : IsIso
      (homologyMap (aju.map (TopCat.ofHom f)) 3 ≫
        a9o ({f x}ᶜ : Set Y) 3) := by
    rw [← aek]
    infer_instance
  let : IsIso (homologyMap (aju.map (TopCat.ofHom f)) 3) :=
    (isIso_comp_right_iff _ (a9o ({f x}ᶜ : Set Y) 3)).mp hcomp
  exact ConcreteCategory.bijective_of_isIso _
end PoincareMT.au6.Topology
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Analysis.Calculus
variable {d : ℕ}
def dVn (i j : Fin d) :
    (Qa ℝ (Fin d) →L[ℝ] Qa ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin d) ℝ j)).comp
    (ContinuousLinearMap.apply ℝ (Qa ℝ (Fin d) →L[ℝ] ℝ)
      (EuclideanSpace.basisFun (Fin d) ℝ i))
theorem dTt
    {A B : Qa ℝ (Fin d) →L[ℝ] Qa ℝ (Fin d) →L[ℝ] ℝ}
    (h : ∀ i j, dVn i j A = dVn i j B) :
    A = B := by
  have o9 : A.toLinearMap = B.toLinearMap :=
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext fun i => by
      have hinner : (A (EuclideanSpace.basisFun (Fin d) ℝ i)).toLinearMap =
          (B (EuclideanSpace.basisFun (Fin d) ℝ i)).toLinearMap :=
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext fun j => h i j
      exact ContinuousLinearMap.ext fun v => congrArg (fun L => L v) hinner
  exact ContinuousLinearMap.ext fun v => congrArg (fun L => L v) o9
def pX8 {E B F : Type*}
    [Qd E] [Qf ℝ E]
    [Qd B] [Qf ℝ B]
    [Qd F] [Qf ℝ F]
    (k : ℕ) (e : B →L[ℝ] F) :
    (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) B) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin k => E) F :=
  ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => E) B F e
private theorem ygJ {E F : Type*}
    [Qd E] [Qf ℝ E] [FiniteDimensional ℝ E]
    [Qd F] [Qf ℝ F] [FiniteDimensional ℝ F] (k : ℕ) :
    FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) F) := by
  induction k with
  | zero =>
      exact FiniteDimensional.of_injective
        (continuousMultilinearCurryFin0 ℝ E F).toLinearMap
        (continuousMultilinearCurryFin0 ℝ E F).injective
  | succ k ih =>
      let := ih
      exact FiniteDimensional.of_injective
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F).toLinearMap
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F).injective
theorem l8R
    {α : Type*} {l : Filter α} {K : Set (Qa ℝ (Fin d))}
    {B : α → Qa ℝ (Fin d) → Qa ℝ (Fin d) →L[ℝ]
      Qa ℝ (Fin d) →L[ℝ] ℝ}
    {B₀ : Qa ℝ (Fin d) → Qa ℝ (Fin d) →L[ℝ]
      Qa ℝ (Fin d) →L[ℝ] ℝ}
    (hB : ∀ t x, x ∈ K → Qt ℝ ∞ (B t) x)
    (hB₀ : ∀ x ∈ K, Qt ℝ ∞ B₀ x) (k : ℕ)
    (h : ∀ i j, TendstoUniformlyOn
      (fun t => iteratedFDeriv ℝ k (fun x => dVn i j (B t x)))
      (iteratedFDeriv ℝ k (fun x => dVn i j (B₀ x))) l K) :
    TendstoUniformlyOn (fun t => iteratedFDeriv ℝ k (B t))
      (iteratedFDeriv ℝ k B₀) l K := by
  let := ygJ (E := Qa ℝ (Fin d)) (F := ℝ) k
  apply ygK
    (fun ij : Fin d × Fin d => pX8
      (E := Qa ℝ (Fin d))
      (B := Qa ℝ (Fin d) →L[ℝ] Qa ℝ (Fin d) →L[ℝ] ℝ)
      (F := ℝ) k (dVn ij.1 ij.2))
  · intro A B hAB
    apply ContinuousMultilinearMap.ext
    intro v
    apply dTt
    intro i j
    exact congrArg (fun L => L v) (hAB (i, j))
  · rintro ⟨i, j⟩
    apply ((h i j).congr (Eventually.of_forall fun t x hx => ?_)).congr_right
    · intro x hx
      exact (dVn i j).iteratedFDeriv_comp_left
        (hB₀ x hx) (by exact_mod_cast le_top)
    · exact (dVn i j).iteratedFDeriv_comp_left
        (hB t x hx) (by exact_mod_cast le_top)
end Poincare.Analysis.Calculus
end
end
section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.alE.ajG
variable (F : kW.{u}) (T : ℝ) (C : l5.{u})
  {B : ℝ≥0∞} (R : bY 3 C.carrier {t : ℝ | T ≤ t ∧ ENNReal.ofReal t < B})
theorem pXk (I : aGo F T)
    (a b : ℝ) (ha : 0 ≤ a) (hstart : a = 0 ∨ a ∈ bUf F T) (hab : a < b)
    (hfree : Disjoint (bUf F T) (Ioo a b))
    (hb : b ∈ F.lG ∨ b = T) :
    ∀ L : ℝ, ∀ s : ℝ, s < b → ∃ t ∈ Ioo (max a s) b,
      ∃ x : (slice F T C R t).carrier, L < (connection F T C R t).iQ x := by
  have hbT : b ≤ T := by
    rcases hb with hb | rfl
    · exact ((I.azJ ▸ F.aiI hb).2).le
    · exact le_rfl
  have haT : a < T := hab.trans_le hbT
  have haF : a ∈ F.vO := I.azJ ▸ (show a ∈ Ico 0 T from ⟨ha, haT⟩)
  have lKe : a = 0 ∨ a ∈ F.lG := by
    rcases hstart with hzero | ae3
    · exact Or.inl hzero
    · rcases mem_insert_iff.mp ae3 with heq | hold
      · exact (haT.ne heq).elim
      · exact Or.inr hold
  have hJ : Ico a b ⊆ F.vO := by
    intro t ht
    rw [I.azJ]
    exact ⟨ha.trans ht.1, ht.2.trans_le hbT⟩
  have lKf := hfree.mono_left (subset_insert T F.lG)
  have hbF : b ∈ F.lG ∨ b ∉ F.vO := by
    rcases hb with hold | rfl
    · exact Or.inl hold
    · right
      rw [I.azJ]
      exact fun h => h.2.false
  let := I.b2v a haF
  intro L s hs
  obtain ⟨t, ht, x, hL⟩ := F.cSO a b haF lKe hab hJ lKf hbF L s hs
  have htT : t < T := ht.2.trans_le hbT
  refine ⟨t, ht, bel F T C R t htT x, ?_⟩
  rw [ybt F T C R t htT]
  exact hL
end PoincareMT.alE.ajG
end
section
open Set
universe u
namespace PoincareMT.kW
theorem eTm (F : kW.{u}) {a T : ℝ}
    (ha : a ∈ F.vO) [IsEmpty (F.slice a).carrier]
    (hT : T ∈ F.lG) : T ≤ a := by
  by_contra h
  have haT : a < T := lt_of_not_ge h
  let : IsEmpty (F.slice T).carrier :=
    F.bMs a T ha (F.aiI hT) haT.le inferInstance
  let E := F.aPe T hT
  let t := max a E.kQ
  have ht : t ∈ Ico E.kQ T :=
    ⟨le_max_right _ _, max_lt haT E.ag9⟩
  have htD : t ∈ F.vO :=
    F.aJc.out F.zero_mem (F.aiI hT)
      ⟨E.ayz.trans ht.1, ht.2.le⟩
  let : IsEmpty (F.slice t).carrier :=
    F.bMs a t ha htD (le_max_left _ _) inferInstance
  obtain ⟨x⟩ := E.dTK
  exact isEmptyElim (E.abr ⟨t, ht⟩ x)
theorem pmY (F : kW.{u}) {a : ℝ}
    (ha : a ∈ F.vO) [IsEmpty (F.slice a).carrier] :
    F.lG.Finite := by
  apply (F.chl isCompact_Icc
    (F.aJc.out F.zero_mem ha)).subset
  intro t ht
  exact ⟨ht, F.ao7 (F.aiI ht),
    F.eTm ha ht⟩
end PoincareMT.kW
end
section
universe u
namespace PoincareMT
structure bfZ (S : afB.{u}) where
  component : aG5.{u} S.setup.C
  jYn :
    S.bd7 ≤ component.delta S.setup.n5 S.constants
  iA1 :
    2 * S.bd7 * S.setup.epsilon ≤ (component.bo6 + 1)⁻¹
  jYo :
    S.aiz.cnL.dER ≤ S.aiz.awW
  jYp :
    S.aiz.cnL.dUE ≤ S.aiz.awW
  jYq : S.setup.C ≤ S.aiz.awW
  jYr : component.constant ≤ S.aiz.awW
end PoincareMT
end
section
universe u
namespace PoincareMT.afB
noncomputable def ysE
    (S : afB.{u}) (A : ℝ) (hA : 0 < A) :
    afB.{u} := by
  let raw := Classical.choice (S.aiz.pUR A hA)
  have hbound : 0 < S.constants.R₀ ^ (-1 / 2 : ℝ) :=
    Real.rpow_pos_of_pos S.constants.fWB _
  let selected := raw.jY1 S.constants.a2X
    (S.constants.R₀ ^ (-1 / 2 : ℝ)) S.constants.eb4 hbound
  let setup : a76 S.constants :=
    { S.setup with
      selector := selected.topOS
      pUO := fun rho delta _ _ =>
        raw.p1e _ _ S.constants.eb4 hbound rho delta }
  exact { S with
    setup := setup
    aiz := { S.aiz with
      awW := A
      bGd := hA
      fZA := selected
      jXe := rfl
      iz4 :=
        raw.p1g _ _ S.constants.eb4 hbound _ _ } }
end PoincareMT.afB
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {G : uO.{u}} {F : kW.{u}}
  (H : aG8 G F) (t : ℝ) (ht : t ∈ G.interval)
  (x : (G.slice t).carrier) (r : ℝ) {a q : ℝ} {J : Set ℝ}
  (d : abI G (F.slice t) a q J
    ((F.metric t).ball (H.forward t ht x) r))
noncomputable def aG8.pLQ :
    abI G (G.slice t) a q J ((G.metric t).ball x r) := by
  have hmaps : MapsTo (H.forward t ht) ((G.metric t).ball x r)
      ((F.metric t).ball (H.forward t ht x) r) :=
    fun y hy => H.ixf t ht x r ⟨y, hy, rfl⟩
  have himage (s : ℝ) (hs : s ∈ J) :
      (d.forward s hs ∘ H.forward t ht) '' (G.metric t).ball x r ⊆
        d.forward s hs '' (F.metric t).ball (H.forward t ht x) r := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨H.forward t ht y, hmaps hy, rfl⟩
  refine {
    iO := d.iO
    forward := fun s hs => d.forward s hs ∘ H.forward t ht
    inverse := fun s hs => H.inverse t ht ∘ d.inverse s hs
    aa6 := fun s hs =>
      (d.aa6 s hs).comp (H.aa6 t ht).contMDiffOn hmaps
    yF := ?_
    tA := ?_
    z7 := ?_
    embedding := ?_
    aAZ := fun s hs y hy => d.aAZ s hs _ (hmaps hy)
  }
  · intro s hs
    apply (H.yF t ht).comp ((d.yF s hs).mono (himage s hs))
    rintro _ ⟨y, hy, rfl⟩
    change d.inverse s hs (d.forward s hs (H.forward t ht y)) ∈ range (H.forward t ht)
    rw [d.tA s hs (hmaps hy)]
    exact ⟨y, rfl⟩
  · intro s hs y hy
    dsimp only [Function.comp_apply]
    rw [d.tA s hs (hmaps hy), H.tA t ht y]
  · intro s hs y hy
    rcases hy with ⟨z, hz, rfl⟩
    dsimp only [Function.comp_apply]
    rw [d.tA s hs (hmaps hz), H.tA t ht z]
  · exact d.embedding.comp
      (Topology.IsEmbedding.id.prodMap ((H.az5 t ht).isEmbedding.restrict hmaps))
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
variable {g0 : k5} {K : agd} {P : aEX}
  {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
theorem ykS
    (event : amG g0 K P slice metric T)
    (D : aO (metric T)) (i : Fin event.w6)
    (ach : ∀ x ∈ (event.vP i).b9.carrier,
      ∀ u v : Qb (𝓡 3) x,
        aO.afl event.ani x u v →
          0 < event.aZZ.oH x u v) :
    ∀ y ∈ (event.caps i).carrier, ∀ u v : Qb (𝓡 3) y,
      aO.afl (metric T) y u v →
        0 < D.oH y u v := by
  have hlocal := (event.ah7 i).bPk_preserved
    (fun x hx => (ykT event.aZZ
      (event.vP i).b9.connection x).mp (ach x hx))
  intro y hy
  rw [← event.b6F i] at hy
  obtain ⟨x, _, rfl⟩ := hy
  exact (fWZ (event.ah7 i).connection D
    isOpen_univ (event.bJh i).contMDiffOn
    (fun z _ u v => (event.chj i z u v).symm) (mem_univ x)).mp (hlocal x)
theorem ykU
    (event : amG g0 K P slice metric T)
    {x : (slice event.kQ).carrier} (hx : x ∈ event.acu)
    (hcap : ∀ i, event.abT.map x ∉ (event.caps i).carrier) :
    x ∈ interior event.acu := by
  by_contra hnot
  have hb : x ∈ frontier event.acu := by
    rw [frontier, event.bq8.isClosed.closure_eq]
    exact ⟨hx, hnot⟩
  rw [event.bm0] at hb
  obtain ⟨i, hi⟩ := mem_iUnion.mp hb
  have cW : event.abT.map x ∈ frontier (event.caps i).carrier :=
    event.cJp i ▸ mem_image_of_mem event.abT.map hi
  exact hcap i ((event.caps i).cBG.isClosed.frontier_subset cW)
theorem pZs
    (event : amG g0 K P slice metric T) :
    let U := event.aaA.inverse ⁻¹' interior event.acu
    let f := event.abT.map ∘ event.aaA.inverse
    IsOpen U ∧ Qk (𝓡 3) (𝓡 3) ∞ f U ∧
      ∀ y ∈ U, ∀ u v : Qb (𝓡 3) y,
        event.ani.inner y u v = (metric T).inner (f y)
          (mfderiv (𝓡 3) (𝓡 3) f y u) (mfderiv (𝓡 3) (𝓡 3) f y v) := by
  dsimp only
  let U := event.aaA.inverse ⁻¹' interior event.acu
  have hinv : Qj (𝓡 3) (𝓡 3) ∞ event.aaA.inverse :=
    contMDiffOn_univ.mp event.aaA.yF
  have hU : IsOpen U := isOpen_interior.preimage hinv.continuous
  have hret : Qk (𝓡 3) (𝓡 3) ∞ event.abT.map
      (interior event.acu) := event.abT.agA.mono interior_subset
  have hf : Qk (𝓡 3) (𝓡 3) ∞
      (event.abT.map ∘ event.aaA.inverse) U :=
    hret.comp hinv.contMDiffOn (fun _ hy => hy)
  refine ⟨hU, hf, ?_⟩
  intro y hy u v
  have hiy : event.aaA.inverse y ∈ interior event.acu := hy
  have hr : event.aaA.inverse y ∈ event.aBF :=
    event.bjp (interior_subset hiy)
  have lMI := (hret.contMDiffAt (isOpen_interior.mem_nhds hiy)).mdifferentiableAt
    (by simp)
  have a6o := (event.aaA.agA.contMDiffAt
    (event.aBF_open.mem_nhds hr)).mdifferentiableAt (by simp)
  have bzI := (hinv y).mdifferentiableAt (by simp)
  have hright : event.aaA.map ∘ event.aaA.inverse = id :=
    funext (fun z => event.aaA.z7 (mem_univ z))
  have hpull :
      event.ani.inner
          ((event.aaA.map ∘ event.aaA.inverse) y)
          (mfderiv (𝓡 3) (𝓡 3)
            (event.aaA.map ∘ event.aaA.inverse) y u)
          (mfderiv (𝓡 3) (𝓡 3)
            (event.aaA.map ∘ event.aaA.inverse) y v) =
        event.ani.inner y u v := by
    rw [hright]
    simp only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply]
  rw [mfderiv_comp y a6o bzI] at hpull
  rw [mfderiv_comp y lMI bzI]
  change event.ani.inner y u v = (metric T).inner
    (event.abT.map (event.aaA.inverse y))
    (mfderiv (𝓡 3) (𝓡 3) event.abT.map (event.aaA.inverse y)
      (mfderiv (𝓡 3) (𝓡 3) event.aaA.inverse y u))
    (mfderiv (𝓡 3) (𝓡 3) event.abT.map (event.aaA.inverse y)
      (mfderiv (𝓡 3) (𝓡 3) event.aaA.inverse y v))
  rw [event.bTJ _ (interior_subset hiy)]
  exact hpull.symm
theorem ykV
    (event : amG g0 K P slice metric T)
    (D : aO (metric T))
    {x : (slice event.kQ).carrier} (hx : x ∈ interior event.acu)
    (hpos : ∀ u v : Qb (𝓡 3) (event.aaA.map x),
      aO.afl event.ani (event.aaA.map x) u v →
        0 < event.aZZ.oH (event.aaA.map x) u v) :
    ∀ u v : Qb (𝓡 3) (event.abT.map x),
      aO.afl (metric T) (event.abT.map x) u v →
        0 < D.oH (event.abT.map x) u v := by
  obtain ⟨hU, hf, hm⟩ := pZs event
  have hreg := event.bjp (interior_subset hx)
  have hleft := event.aaA.tA hreg
  have hy : event.aaA.map x ∈
      event.aaA.inverse ⁻¹' interior event.acu := by
    change event.aaA.inverse (event.aaA.map x) ∈
      interior event.acu
    rwa [hleft]
  have h := (fWZ event.aZZ D
    hU hf hm hy).mp hpos
  exact congrArg event.abT.map hleft ▸ h
theorem ykW
    (event : amG g0 K P slice metric T)
    (D : aO (metric T))
    {S : Set (slice event.kQ).carrier} (hS : IsClopen S)
    (yP : ∀ x ∈ S, x ∈ event.aBF →
      ∀ u v : Qb (𝓡 3) (event.aaA.map x),
        aO.afl event.ani
          (event.aaA.map x) u v →
            0 < event.aZZ.oH (event.aaA.map x) u v) :
    ∀ y ∈ dVp event S, ∀ u v : Qb (𝓡 3) y,
      aO.afl (metric T) y u v →
        0 < D.oH y u v := by
  have ykX (i : Fin event.w6) (hi : foS event i ⊆ S) :
      ∀ y ∈ (event.caps i).carrier, ∀ u v : Qb (𝓡 3) y,
        aO.afl (metric T) y u v →
          0 < D.oH y u v := by
    apply ykS event D i
    intro z hz
    have agN := ykJ event hS i hi
      (mem_image_of_mem event.aaA.inverse hz)
    have hreg : event.aaA.inverse z ∈ event.aBF :=
      event.aaA.axZ.subset
        (mem_image_of_mem event.aaA.inverse (mem_univ z))
    have h := yP _ agN hreg
    rwa [event.aaA.z7 (mem_univ z)] at h
  intro y hy
  by_cases hcap : ∃ i, y ∈ (event.caps i).carrier
  · obtain ⟨i, hi⟩ := hcap
    rcases disjoint_or_subset_of_isClopen
        (jYC event i).isPreconnected hS with hd | hl
    · have abZ : foS event i ⊆ Sᶜ := fun x hx hxs =>
        Set.disjoint_left.mp hd hx hxs
      exact False.elim (Set.disjoint_left.mp (pZo event S)
        hy (Or.inr (mem_iUnion.mpr ⟨⟨i, abZ⟩, hi⟩)))
    · exact ykX i hl y hi
  · rcases hy with ⟨x, hx, rfl⟩ | hy
    · have cSu : ∀ i, event.abT.map x ∉ (event.caps i).carrier :=
        fun i hi => hcap ⟨i, hi⟩
      exact ykV event D
        (ykU event hx.1 cSu)
        (yP x hx.2 (event.bjp hx.1))
    · obtain ⟨⟨i, _⟩, hi⟩ := mem_iUnion.mp hy
      exact False.elim (hcap ⟨i, hi⟩)
theorem ykY
    (event : amG g0 K P slice metric T)
    (D : aO (metric T))
    {S : Set (slice event.kQ).carrier} (hS : IsClopen S)
    (yP : ∀ x ∈ S, x ∈ event.aBF →
      ∀ u v : Qb (𝓡 3) (event.aaA.map x),
        aO.afl event.ani
          (event.aaA.map x) u v →
            0 < event.aZZ.oH (event.aaA.map x) u v)
    {x : (slice event.kQ).carrier} (hx : x ∈ event.acu ∩ S) :
    ∀ y ∈ connectedComponent (event.abT.map x),
      ∀ u v : Qb (𝓡 3) y,
        aO.afl (metric T) y u v →
          0 < D.oH y u v := by
  have ykZ : event.abT.map x ∈ dVp event S :=
    Or.inl ⟨x, hx, rfl⟩
  have hC := (ykI event hS).connectedComponent_subset ykZ
  exact fun y hy => ykW event D hS yP y (hC hy)
end PoincareMT.Proofs.wI
end
section
universe u
namespace PoincareMT.Proofs.wI
theorem yjk (c : ℝ) (hc : 0 < c) (ell : ℝ) :
    ∃ theta : ℝ, 1 / 2 < theta ∧ theta < 1 ∧
      ell < -(c / 2) * (Real.log (1 - theta) + Real.log 2) := by
  let q : ℝ := 2 * (max ell 0 + 1) / c
  have hq : 0 < q := by
    dsimp only [q]
    positivity
  have hexp : 0 < Real.exp (-q) := Real.exp_pos _
  have afl7 : Real.exp (-q) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hq)
  let theta : ℝ := 1 - Real.exp (-q) / 2
  have lX : 1 / 2 < theta := by dsimp only [theta]; linarith
  have chP : theta < 1 := by dsimp only [theta]; linarith
  have hlog : Real.log (1 - theta) + Real.log 2 = -q := by
    have hsub : 1 - theta = Real.exp (-q) / 2 := by dsimp only [theta]; ring
    rw [hsub, Real.log_div hexp.ne' (by norm_num), Real.log_exp]
    ring
  refine ⟨theta, lX, chP, ?_⟩
  rw [hlog]
  have heq : -(c / 2) * -q = max ell 0 + 1 := by
    dsimp only [q]
    field_simp [hc.ne']
  rw [heq]
  exact lt_of_le_of_lt (le_max_left ell 0) (lt_add_one _)
theorem yjc {g0 : k5}
    (P : bTO.{u} g0) :
    ∃ c : ℝ, 0 < c ∧
      (∀ t ∈ Set.Ico 0 P.agW.flow.base.lifetime,
        ∀ x : cZ,
          c / (1 - t) ≤ (P.agW.flow.connection t).aF x) ∧
      ∀ ell : ℝ, ∃ theta : ℝ, 1 / 2 < theta ∧ theta < 1 ∧
        ell < -(c / 2) * (Real.log (1 - theta) + Real.log 2) := by
  obtain ⟨c, hc, hscalar⟩ := P.yjl
  exact ⟨c, hc, hscalar, yjk c hc⟩
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.wI
theorem pYI
    {F : kW.{u}} {W : al9 F}
    (H : apc W) {origin scale : ℝ} {I : Set ℝ}
    {U : Set (F.slice origin).carrier} (hU : IsOpen U)
    (e : rJ F (F.slice origin) origin scale I U)
    (hzero : (0 : ℝ) ∈ I) (hnonneg : ∀ s ∈ I, 0 ≤ s)
    (hbase : ∀ h x, x ∈ U → HEq (e.forward 0 h x) x)
    (htime : ∀ s ∈ I, origin + s / scale ∈ H.generalized.interval) :
    ∃ d : abI H.generalized (F.slice origin) origin scale I
        (U ∩ aUP F origin),
      (∀ s hs x, x ∈ U ∩ aUP F origin →
        H.history.forward (origin + s / scale) (htime s hs)
          (d.forward s hs x) = e.forward s hs x) ∧
      (∀ s hs x, x ∈ U ∩ aUP F origin →
        ∀ v w : Qb (𝓡 3) x,
          d.abL s hs x v w = e.abL s hs x v w) := by
  have horigin : origin ∈ H.generalized.interval := by simpa using htime 0 hzero
  have hopen : IsOpen (aUP F origin) := by
    rw [← H.b2n origin horigin]
    exact (H.history.az5 origin horigin).isOpen_range
  let small := rH.gEO e
    (inter_subset_left : U ∩ aUP F origin ⊆ U)
  have l7 : ∀ s hs,
      small.forward s hs '' (U ∩ aUP F origin) ⊆
        aUP F (origin + s / scale) := by
    intro s hs
    by_cases hz : s = 0
    · subst s
      rintro y ⟨x, ⟨hxU, bpT⟩, rfl⟩
      have heq : (⟨origin + 0 / scale, small.forward 0 hs x⟩ : Σ t, (F.slice t).carrier) =
          ⟨origin, x⟩ := Sigma.ext (by simp) (hbase hs x hxU)
      exact (congrArg (fun p : Σ t, (F.slice t).carrier =>
        p.2 ∈ aUP F p.1) heq).mpr bpT
    · apply small.dds hs
      exact ⟨0, hzero, lt_of_le_of_ne (hnonneg s hs) (Ne.symm hz)⟩
  exact H.cJP (F.slice origin) origin scale I
    (U ∩ aUP F origin) (hU.inter hopen) htime small l7
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M15
export PoincareMT.Generalized.asS (auP)
end PoincareMT.M15
namespace PoincareMT.Proofs.wI
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
theorem ylO
    (e : rJ F C origin scale I U) (hU : IsOpen U)
    (g : RiemannianMetric 3 C.carrier) (s : ℝ) (hs : s ∈ I)
    (d7 : ∀ x ∈ U, ∀ v : Qb (𝓡 3) x,
      g.inner x v v ≤ 2 * (F.metric (origin + s / scale)).inner (e.forward s hs x)
        (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v)
        (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v))
    {y : (F.slice (origin + s / scale)).carrier} (hy : y ∈ e.forward s hs '' U)
    (v : Qb (𝓡 3) y) :
    g.cV (e.inverse s hs y) (mfderiv (𝓡 3) (𝓡 3) (e.inverse s hs) y v) ≤
      2 * (F.metric (origin + s / scale)).cV y v := by
  let chart := rH.aWD e hU s hs
  have he : chart.toOpenPartialHomeomorph.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨chart.mdifferentiableOn (by simp), chart.symm.mdifferentiableOn (by simp)⟩
  have hd : (mfderiv (𝓡 3) (𝓡 3) chart (chart.symm y)).comp
      (mfderiv (𝓡 3) (𝓡 3) chart.symm y) =
        ContinuousLinearMap.id ℝ (Qb (𝓡 3) y) := he.comp_symm_deriv hy
  have hv : mfderiv (𝓡 3) (𝓡 3) chart (chart.symm y)
      (mfderiv (𝓡 3) (𝓡 3) chart.symm y v) = v := congrArg (fun A => A v) hd
  have hm := d7 (chart.symm y) (chart.map_target hy)
    (mfderiv (𝓡 3) (𝓡 3) chart.symm y v)
  change g.inner (chart.symm y) (mfderiv (𝓡 3) (𝓡 3) chart.symm y v)
      (mfderiv (𝓡 3) (𝓡 3) chart.symm y v) ≤
    2 * (F.metric (origin + s / scale)).inner (chart (chart.symm y))
      (mfderiv (𝓡 3) (𝓡 3) chart (chart.symm y)
        (mfderiv (𝓡 3) (𝓡 3) chart.symm y v))
      (mfderiv (𝓡 3) (𝓡 3) chart (chart.symm y)
        (mfderiv (𝓡 3) (𝓡 3) chart.symm y v)) at hm
  rw [hv] at hm
  have hright : chart.toPartialEquiv (chart.symm.toPartialEquiv y) = y := chart.right_inv hy
  have hinner := congrArg (fun q => (F.metric (origin + s / scale)).inner q v v) hright
  rw [hinner] at hm
  change g.inner (e.inverse s hs y) (mfderiv (𝓡 3) (𝓡 3) (e.inverse s hs) y v)
      (mfderiv (𝓡 3) (𝓡 3) (e.inverse s hs) y v) ≤
    2 * (F.metric (origin + s / scale)).inner y v v at hm
  have hn : 0 ≤ (F.metric (origin + s / scale)).inner y v v := by
    by_cases hv0 : v = 0
    · simp [hv0]
    · exact ((F.metric (origin + s / scale)).pos y v hv0).le
  dsimp only [RiemannianMetric.cV]
  apply (Real.sqrt_le_left (by positivity)).mpr
  nlinarith [Real.sq_sqrt hn]
theorem ylP
    (e : rJ F C origin scale I U) (hU : IsOpen U)
    (g : RiemannianMetric 3 C.carrier) (s : ℝ) (hs : s ∈ I)
    (d7 : ∀ x ∈ U, ∀ v : Qb (𝓡 3) x,
      g.inner x v v ≤ 2 * (F.metric (origin + s / scale)).inner (e.forward s hs x)
        (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v)
        (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v))
    {V : Set C.carrier} (hV : IsOpen V) (hVU : V ⊆ U) :
    m7 g V ≤
      8 * m7 (F.metric (origin + s / scale)) (e.forward s hs '' V) := by
  let chart := rH.aWD e hU s hs
  have hA : IsOpen (chart '' V) :=
    chart.toOpenPartialHomeomorph.isOpen_image_of_subset_source hV hVU
  have himage : chart.symm '' (chart '' V) = V := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hleft : chart.symm.toPartialEquiv (chart.toPartialEquiv y) = y :=
        chart.left_inv (hVU hy)
      exact hleft.symm ▸ hy
    · intro hx
      exact ⟨chart x, mem_image_of_mem _ hx, chart.left_inv (hVU hx)⟩
  have hvol := (F.metric (origin + s / scale)).ckW
    g chart.symm.toOpenPartialHomeomorph chart.open_target (Subset.refl _)
    (chart.symm.contMDiffOn.of_le (by simp)) (by norm_num : (0 : ℝ) < 2)
    (fun y hy v => ylO e hU g s hs d7 hy v)
    hA.measurableSet (image_mono hVU)
  change g.e6 (chart.symm '' (chart '' V)) ≤
    ENNReal.ofReal 2 ^ 3 * (F.metric (origin + s / scale)).e6 (chart '' V) at hvol
  rw [himage] at hvol
  change g.e6 V ≤ ENNReal.ofReal 2 ^ 3 *
    (F.metric (origin + s / scale)).e6 (e.forward s hs '' V) at hvol
  simpa only [M15.auP, ENNReal.ofReal_ofNat,
    show (2 : ℝ≥0∞) ^ (3 : ℕ) = 8 by norm_num] using hvol
theorem ylQ
    (e : rJ F C origin scale I U) (hU : IsOpen U)
    (s : ℝ) (hs : s ∈ I) (aXo : ∃ r ∈ I, r < s)
    {V : Set C.carrier} (hV : IsOpen V) (hcompact : Ql (closure V))
    (adr : closure V ⊆ U) :
    IsOpen (e.forward s hs '' V) ∧ Ql (closure (e.forward s hs '' V)) ∧
      closure (e.forward s hs '' V) ⊆ aUP F (origin + s / scale) := by
  let chart := rH.aWD e hU s hs
  have hclosure := chart.toOpenPartialHomeomorph.eTH
    hcompact adr
  change e.forward s hs '' closure V = closure (e.forward s hs '' V) at hclosure
  have hclosed : Ql (chart '' closure V) :=
    hcompact.image_of_continuousOn (chart.contMDiffOn.continuousOn.mono adr)
  change Ql (e.forward s hs '' closure V) at hclosed
  have l7 := e.dds hs aXo
  refine ⟨chart.toOpenPartialHomeomorph.isOpen_image_of_subset_source hV
    (subset_closure.trans adr), ?_, ?_⟩
  · exact hclosure ▸ hclosed
  · rw [← hclosure]
    exact (image_mono adr).trans l7
end PoincareMT.Proofs.wI
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure aKm
    (S : afB.{u}) where
  induction : ∀ p : afC S.constants,
    S.avL p → Nonempty (cbO.{u} p)
end PoincareMT
end
section
namespace PoincareMT.M45
theorem yrA
    (aLZ byB bwf common delta jY2 prescribed : ℝ)
    (h₁ : 0 < aLZ) (ewf : 0 < byB) (h₁₀ : 0 < bwf)
    (agh : 0 < common) (hdelta : 0 < delta)
    (aao : 0 < jY2) (iBE : 0 < prescribed) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1 / 2 ∧
      epsilon ≤ min (1 / 200 : ℝ)
        (min jY2 (min (aLZ / 2) (min (byB / 2) bwf))) ∧
      epsilon ≤ min (1 / 200 : ℝ) (delta / 2) ∧
      2 * epsilon ≤ bwf ∧ 2 * epsilon ≤ common ∧
      2 * epsilon ≤ prescribed ∧ 2 * epsilon ≤ byB ∧
      2 * epsilon ≤ aLZ := by
  let source := min (1 / 200 : ℝ)
    (min jY2 (min (aLZ / 2) (min (byB / 2) bwf)))
  let epsilon := min source
    (min (delta / 2) (min (bwf / 2) (min (common / 2) (prescribed / 2))))
  have hsource : 0 < source := by
    dsimp [source]
    exact lt_min (by norm_num)
      (lt_min aao (lt_min (half_pos h₁) (lt_min (half_pos ewf) h₁₀)))
  have mo : 0 < epsilon := by
    dsimp [epsilon]
    exact lt_min hsource (lt_min (half_pos hdelta)
      (lt_min (half_pos h₁₀) (lt_min (half_pos agh) (half_pos iBE))))
  have hb : epsilon ≤ source ∧ epsilon ≤ delta / 2 ∧ epsilon ≤ bwf / 2 ∧
      epsilon ≤ common / 2 ∧ epsilon ≤ prescribed / 2 := by
    simpa only [le_min_iff] using
      (show epsilon ≤ min source
        (min (delta / 2) (min (bwf / 2) (min (common / 2) (prescribed / 2))))
        from le_rfl)
  have hs : epsilon ≤ 1 / 200 ∧ epsilon ≤ jY2 ∧
      epsilon ≤ aLZ / 2 ∧ epsilon ≤ byB / 2 ∧ epsilon ≤ bwf := by
    simpa only [source, le_min_iff] using hb.1
  exact ⟨epsilon, mo, by linarith [hs.1], hb.1, le_min hs.1 hb.2.1,
    by linarith [hb.2.2.1], by linarith [hb.2.2.2.1],
    by linarith [hb.2.2.2.2], by linarith [hs.2.2.2.1], by linarith [hs.2.2.1]⟩
theorem yrE {epsilon beta : ℝ}
    (hepsilon : 0 < epsilon) (cQ : epsilon ≤ 1 / 200)
    (aam : 0 < beta) (kF : beta < 1 / 2) :
    0 < beta * epsilon / 3 ∧ beta * epsilon / 3 ≤ 1 / 200 ∧
      beta * epsilon / 3 < 1 / 2 := by
  have hpos : 0 < beta * epsilon / 3 := div_pos (mul_pos aam hepsilon) (by norm_num)
  have hle : beta * epsilon / 3 ≤ epsilon := by nlinarith
  exact ⟨hpos, hle.trans cQ, lt_of_le_of_lt (hle.trans cQ) (by norm_num)⟩
end PoincareMT.M45
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M45
def p08 (epsilon kappa : ℝ) : Prop :=
  ∀ {M : Type u} [Qc M] [Qo M]
    [Qu M] [T2Space M] [T3Space M] [CompactSpace M]
    [Qe (Qa ℝ (Fin 3)) M]
    [Qh (𝓡 3) ∞ M] [SecondCountableTopology M],
    ∀ N : aPs (M := M),
      ∃ F : bY 3 M (Set.Icc 0 (1 / 16 : ℝ)),
        F.metric 0 = N.metric ∧ HEq (F.connection 0) N.connection ∧
        (∀ t ∈ Set.Icc 0 (1 / 16 : ℝ), ∀ x : M,
          (F.connection t).iQ x ≤ 2) ∧
        (∀ t ∈ Set.Icc 0 (1 / 16 : ℝ), ∀ x : M, ∀ r : ℝ,
          0 < r → r ≤ epsilon →
            ENNReal.ofReal (kappa * r ^ 3) ≤
              m7 (F.metric t) ((F.metric t).ball x r))
def maH : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ 1 / 200 →
    ∃ kappa : ℝ, 0 < kappa ∧ p08.{u} epsilon kappa
def maI : Prop :=
  ∀ epsilon kappa : ℝ, 0 < epsilon → epsilon ≤ 1 / 200 → 0 < kappa →
    p08.{u} epsilon kappa → pUQ.{u} epsilon kappa
def p09 : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ 1 / 200 →
    ∃ beta : ℝ, 0 < beta ∧ beta < 1 / 2 ∧ fXQ.{u} epsilon beta
def maq : Prop :=
  ∀ {atlas : a4w} {g₀ : k5}
    {F : anL g₀} {t gamma C : ℝ} {x : cZ},
    gamma ≤ 1 / 200 → ∀ N : bm4 atlas F t gamma C x,
      Nonempty (l6E N)
end PoincareMT.M45
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
local macro "RepairedBoundedDistanceTheory" ".{" u:level "}" : term =>
  `(PoincareMT.esw.{$u})
namespace PoincareMT.M45
theorem yrk (h28 : RepairedBoundedDistanceTheory.{u}) :
    ∃ bwf : ℝ, 0 < bwf ∧ bwf ≤ 1 / 200 ∧
      (∀ eta : ℝ, 0 < eta → eta ≤ bwf →
        ∀ C : ℝ, 0 < C → ∀ a : ℝ, 0 ≤ a →
          ∃ D₀ D : ℝ, 0 < D₀ ∧ 0 < D ∧
            ∀ F : uO.{u},
              F.interval ⊆ Set.Ici 0 → eOJ F →
              ∀ t, t ∈ F.interval → ∀ x : (F.slice t).carrier,
                D₀ ≤ F.scalar ⟨t, x⟩ →
                esK F eta C t x →
                esL F a D t x) ∧
      jA4.{u} bwf := by
  obtain ⟨bwf, hpos, cQ, aap, hdense⟩ := h28.bounds
  refine ⟨bwf, hpos, cQ, ?_, hdense⟩
  intro eta jh hle C hC a ha
  obtain ⟨D₀, D, hD₀, hD, estimate⟩ := aap eta jh hle C hC a ha
  refine ⟨D₀, D, hD₀, hD, ?_⟩
  intro F _hinterval aLl t ht x hx ae8
  exact estimate F aLl.weak t ht x hx (ae8 t ht le_rfl)
theorem yrl (h27 : c1V.{u}) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [Qc M]
        [Qe (Qa ℝ (Fin 3)) M]
        [Qh (𝓡 3) ∞ M] [Qo M] [Qu M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M],
        ∀ K : oz 3 M, fjF K C := by
  obtain ⟨b1O, hpos, yrm⟩ := h27.jJM
  obtain ⟨C, hC, fo4⟩ := yrm (b1O / 2)
    (half_pos hpos) (half_lt_self hpos)
  exact ⟨C, hC, fun K => (fo4 K).derivatives⟩
theorem yrn (h27 : c1V.{u}) :
    ∃ byB : ℝ, 0 < byB ∧
      ∀ epsilon : ℝ, 0 < epsilon → 2 * epsilon ≤ byB →
        ∃ C : ℝ, 0 < C ∧
          (∀ {M : Type u} [Qc M]
            [Qe (Qa ℝ (Fin 3)) M]
            [Qh (𝓡 3) ∞ M] [Qo M] [Qu M]
            [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M],
            ∀ K : oz 3 M,
              ¬ Nonempty (bvY K) →
              ∀ eta : ℝ, (eta = epsilon ∨ eta = 2 * epsilon) →
                ∀ t, t ≤ 0 → ∀ x : M,
                  c1U K t x eta C) ∧
          (∀ {M : Type u} [Qc M]
            [Qe (Qa ℝ (Fin 3)) M]
            [Qh (𝓡 3) ∞ M] [Qo M] [Qu M]
            [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M],
            ∀ K : oz 3 M, fjF K C) := by
  obtain ⟨byB, ewf, ae8⟩ := h27.lCo
  obtain ⟨Cd, _, cZ0⟩ := yrl h27
  refine ⟨byB, ewf, ?_⟩
  intro epsilon hepsilon htwo
  have bIr : epsilon ≤ byB := by linarith
  obtain ⟨C₁, hC₁, yro⟩ := ae8 epsilon hepsilon bIr
  obtain ⟨C₂, _, yrp⟩ := ae8 (2 * epsilon)
    (mul_pos (by norm_num) hepsilon) htwo
  refine ⟨max C₁ (max C₂ Cd), hC₁.trans_le (le_max_left _ _), ?_, ?_⟩
  · intro M _ _ _ _ _ _ _ _ _ K hK eta jh t ht x
    rcases jh with rfl | rfl
    · exact (yro K hK t ht x).bkZ (le_max_left _ _)
    · exact (yrp K hK t ht x).bkZ
        ((le_max_left _ _).trans (le_max_right _ _))
  · intro M _ _ _ _ _ _ _ _ _ K
    exact (cZ0 K).bkZ
      ((le_max_right _ _).trans (le_max_right _ _))
end PoincareMT.M45
end
section
universe u
namespace PoincareMT.afB
variable (B : afB.{u})
theorem iBF : 0 < B.bd7 := by
  rw [B.aiz.pmR_eq]
  exact lt_min
    (div_pos (mul_pos B.aiz.beta_pos B.setup.epsilon_pos) (by norm_num))
    (lt_min B.aiz.ipF
      (lt_min (inv_pos.mpr B.apM.agW.bf0.jM7)
        (inv_pos.mpr B.apM.agW.bf0.cJv)))
theorem pmU : B.bd7 ≤ B.constants.a2X := by
  rw [B.aiz.pmR_eq]
  exact (min_le_right _ _).trans ((min_le_left _ _).trans B.aiz.jXd)
def dpC : afC B.constants where
  setup := B.setup
  i := 1
  i_pos := Nat.zero_lt_succ 0
  r := fun _ => B.setup.epsilon
  kappa := fun _ => B.dcI
  Delta := fun _ => B.bd7
  r_pos := fun _ => B.setup.epsilon_pos
  aqS := fun _ => B.aiz.lJJ
  cna := fun _ => B.iBF
  che := fun {_ _} _ => le_rfl
  c2n := fun {_ _} _ => le_rfl
  dpB := fun {_ _} _ => le_rfl
  r_zero := rfl
  bd5 := fun _ => le_rfl
  fZz := fun _ => B.pmU
@[simp] theorem afne : B.dpC.i = 1 := rfl
@[simp] theorem afnf : B.dpC.setup = B.setup := rfl
@[simp] theorem afng (j : Fin 2) :
    B.dpC.r j = B.setup.epsilon := rfl
@[simp] theorem afnh (j : Fin 2) :
    B.dpC.kappa j = B.dcI := rfl
@[simp] theorem afni (j : Fin 2) :
    B.dpC.Delta j = B.bd7 := rfl
theorem wBM : B.avL B.dpC :=
  ⟨rfl, rfl, rfl⟩
noncomputable def bXE (d : ℝ) (hd : 0 < d) :
    afB.{u} := by
  have hdelta : 0 < min B.bd7 d := lt_min B.iBF hd
  have jD : 0 ≤ min B.bd7 d * B.setup.epsilon :=
    mul_nonneg hdelta.le B.setup.epsilon_pos.le
  have yrJ : 0 ≤ B.bd7 * B.setup.epsilon :=
    mul_nonneg B.iBF.le B.setup.epsilon_pos.le
  have yrK :
      B.setup.selector.h (min B.bd7 d * B.setup.epsilon) (min B.bd7 d) ≤
        B.setup.selector.h (min B.bd7 d * B.setup.epsilon) B.bd7 :=
    B.setup.selector.fT4 _ jD hdelta.le B.iBF.le (min_le_left _ _)
  have yrL :
      B.setup.selector.h (min B.bd7 d * B.setup.epsilon) B.bd7 ≤
        B.setup.selector.h (B.bd7 * B.setup.epsilon) B.bd7 :=
    B.setup.selector.fT5 _ B.iBF.le jD yrJ
      (mul_le_mul_of_nonneg_right (min_le_left _ _) B.setup.epsilon_pos.le)
  exact { B with
    bd7 := min B.bd7 d
    aiz := { B.aiz with
      eTj := min B.aiz.eTj d
      ipF := lt_min B.aiz.ipF hd
      jXd := (min_le_left _ _).trans B.aiz.jXd
      pmR_eq := by
        exact (congrArg (fun z : ℝ => min z d)
          B.aiz.pmR_eq).trans (by ac_rfl)
      iz4 :=
        yrK.trans (yrL.trans B.aiz.iz4) } }
variable (d : ℝ) (hd : 0 < d)
@[simp] theorem afnj :
    (B.bXE d hd).constants = B.constants := rfl
@[simp] theorem afnk :
    (B.bXE d hd).setup = B.setup := rfl
@[simp] theorem afnl :
    (B.bXE d hd).dcI = B.dcI := rfl
@[simp] theorem afnm :
    (B.bXE d hd).bd7 = min B.bd7 d := rfl
@[simp] theorem afnn :
    (B.bXE d hd).n5 = B.n5 := rfl
@[simp] theorem afno :
    (B.bXE d hd).apM = B.apM := rfl
@[simp] theorem afnp :
    (B.bXE d hd).aiz.cKf = B.aiz.cKf := rfl
@[simp] theorem afnq :
    (B.bXE d hd).aiz.dVe = B.aiz.dVe := rfl
@[simp] theorem afnr :
    (B.bXE d hd).aiz.eTj = min B.aiz.eTj d := rfl
end PoincareMT.afB
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
local notation "m01_normalizedMetricVolume_finite" => PoincareMT.nQ3
namespace PoincareMT
namespace kW
theorem p1h (F : kW.{u}) :
    m7 (F.metric 0) = dj0 (F.metric 0) := rfl
noncomputable def pnr (F : kW.{u}) :
    aPs (M := (F.slice 0).carrier) := by
  letI : CompactSpace (F.slice 0).carrier :=
    isCompact_univ_iff.mp (F.aLV 0 F.zero_mem)
  refine ⟨F.metric 0, F.connection 0, m7 (F.metric 0),
    F.p1h, fun x => (F.cJt x).1, ?_, ?_, ?_⟩
  · intro x r hr hr1
    have hfinite : a3R ≠ ⊤ :=
      Metric.isBounded_ball.measure_lt_top.ne
    have hcoeff : ENNReal.ofReal (a3R.toReal * r ^ 3 / 2) =
        (a3R / 2) * ENNReal.ofReal r ^ 3 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num),
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfinite,
        ENNReal.ofReal_pow hr.le]
      norm_num only [ENNReal.ofReal_ofNat]
      simp only [div_eq_mul_inv, mul_right_comm]
    rw [← hcoeff]
    exact (F.cJt x).2 r hr hr1
  · rw [F.p1h]
    exact m01_normalizedMetricVolume_finite (F.metric 0)
  · unfold kJm
    let : Bundle.RiemannianBundle
        (Qb (𝓡 3) : (F.slice 0).carrier → Type _) :=
      ⟨(F.metric 0).toRiemannianMetric⟩
    let : Qx (Qa ℝ (Fin 3))
        (Qb (𝓡 3) : (F.slice 0).carrier → Type _) :=
      ⟨⟨(F.metric 0).inner, (F.metric 0).toContinuousRiemannianMetric.continuous,
        fun _ _ _ => rfl⟩⟩
    let : EMetricSpace (F.slice 0).carrier :=
      EMetricSpace.ofRiemannianMetric (𝓡 3) (F.slice 0).carrier
    exact complete_of_compact
end kW
namespace afB
theorem lJ2 (S : afB.{u})
    (F : kW.{u}) (H : ℝ) (hH : 0 < H)
    (cho : F.vO = Set.Ico 0 H) : 1 / 16 < H := by
  by_contra h
  have bEw : H ≤ 1 / 16 := le_of_not_gt h
  have hJ : Set.Ico 0 H ⊆ F.vO := by rw [cho]
  have yrI : Set.Ioo 0 H ⊆ Set.Icc 0 (1 / 16 : ℝ) :=
    fun _ ht => ⟨ht.1.le, ht.2.le.trans bEw⟩
  have hNo : Disjoint F.lG (Set.Ioo 0 H) :=
    (S.aiz.gEy F).1.mono_right yrI
  let : Nonempty (F.slice 0).carrier := F.daV
  have aFL : H ∉ F.vO := by simp [cho]
  obtain ⟨t, ht, x, hx⟩ :=
    F.cSO 0 H F.zero_mem (Or.inl rfl) hH hJ hNo
      (Or.inr aFL) 2 0 hH
  have ht0 : 0 < t := by simpa using ht.1
  have hBound := ((S.aiz.gEy F).2 t
    (hJ ⟨ht0.le, ht.2⟩) (ht.2.le.trans bEw) x).1
  exact (not_lt_of_ge hBound) hx
end afB
end PoincareMT
end
section
open scoped Manifold ContDiff Topology
namespace PoincareMT.adY
noncomputable def dUy (x : cZ) : aZ :=
  if hx : x = 0 then ⟨ahs 0, by simp [ahs]⟩
  else ⟨‖x‖⁻¹ • x, by simp [norm_smul, norm_ne_zero_iff.mpr hx]⟩
theorem iuD (x : cZ) (hx : x ≠ 0) :
    (dUy x).1 = ‖x‖⁻¹ • x := by simp [dUy, hx]
theorem pCx :
    Qk (𝓡 3) (𝓡 2) ∞ dUy ({0}ᶜ : Set cZ) := by
  let : Fact (Module.finrank ℝ cZ = 2 + 1) := ⟨by simp⟩
  let U : TopologicalSpace.Opens cZ := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hs : Qj (𝓡 3) (𝓡 3) ∞
      (fun x : U => ‖x.1‖⁻¹ • x.1) := by
    intro x
    have hx : x.1 ≠ 0 := x.2
    exact (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul
      contDiffAt_id).contMDiffAt.comp x contMDiff_subtype_val.contMDiffAt
  have hunit : ∀ x : U, ‖x.1‖⁻¹ • x.1 ∈ Metric.sphere (0 : cZ) 1 := by
    intro x
    have hx : x.1 ≠ 0 := x.2
    simp [norm_smul, norm_ne_zero_iff.mpr hx]
  have hdir : Qj (𝓡 3) (𝓡 2) ∞ (fun x : U => dUy x.1) := by
    convert! hs.codRestrict_sphere (n := 2) hunit using 1
    funext x
    apply Subtype.ext
    exact iuD x.1 x.2
  intro x hx
  exact (contMDiffAt_subtype_iff.mp (hdir (⟨x, hx⟩ : U))).contMDiffWithinAt
noncomputable def pCy (g₀ : k5)
    (x : cZ) : amy :=
  (dUy x, acJ g₀ ‖x‖)
theorem xho (g₀ : k5) :
    Qk (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (pCy g₀) ({0}ᶜ : Set cZ) := by
  apply pCx.prodMk
  intro x hx
  have hx0 : x ≠ 0 := by simpa using hx
  exact ((bGb g₀).contDiffAt.comp x
    (contDiffAt_norm ℝ hx0)).contMDiffAt.contMDiffWithinAt
theorem pCs (g₀ : k5)
    (z : amy) (hz : 0 < z.2) : ddl g₀ z ≠ 0 := by
  apply norm_pos_iff.mp
  rw [lUu g₀ z hz.le]
  exact (bPU g₀ z.2).mpr hz
theorem pCu (g₀ : k5)
    (z : amy) (hz : 0 < z.2) :
    dUy (ddl g₀ z) = z.1 := by
  apply Subtype.ext
  rw [iuD _ (pCs g₀ z hz),
    lUu g₀ z hz.le]
  change (auy g₀ z.2)⁻¹ •
    (auy g₀ z.2 • z.1.1) = z.1.1
  simp [smul_smul, ((bPU g₀ z.2).mpr hz).ne']
theorem xhr (g₀ : k5)
    (x : cZ) (hx : x ≠ 0) :
    ddl g₀ (pCy g₀ x) = x := by
  change auy g₀ (acJ g₀ ‖x‖) • (dUy x).1 = x
  rw [dTW, iuD x hx]
  simp [smul_smul, norm_ne_zero_iff.mpr hx]
end PoincareMT.adY
end
section
open scoped ENNReal Topology
namespace PoincareMT.adY
theorem xjN {N : Type*} [Qc N] [T2Space N]
    (g₀ : k5) {f : cZ → N} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hf : ContinuousOn f (g₀.metric.ball 0 R)) :
    f '' {x | g₀.metric.edist 0 x ≤ ENNReal.ofReal r} =
      closure (f '' g₀.metric.ball 0 r) := by
  have hsubset : {x | g₀.metric.edist 0 x ≤ ENNReal.ofReal r} ⊆
      g₀.metric.ball 0 R := by
    intro x hx
    exact lt_of_le_of_lt hx (ENNReal.ofReal_lt_ofReal_iff (hr.trans hrR) |>.mpr hrR)
  have hc : Ql (closure (g₀.metric.ball 0 r)) := by
    rw [dcR g₀ hr]
    exact byJ g₀ hr.le
  have hf' : ContinuousOn f (closure (g₀.metric.ball 0 r)) := by
    rw [dcR g₀ hr]
    exact hf.mono hsubset
  simpa only [dcR g₀ hr] using image_closure_of_isCompact hc hf'
theorem xjJ {N : Type*} [Qc N] [T2Space N]
    (g₀ : k5) {f : cZ → N}
    (hf : ContinuousOn f (g₀.metric.ball 0 (g₀.s9.radius + 5))) :
    f '' {x | g₀.metric.edist 0 x ≤ ENNReal.ofReal (g₀.s9.radius + 4)} =
      closure (f '' g₀.metric.ball 0 (g₀.s9.radius + 4)) := by
  apply xjN g₀ (by linarith [g₀.s9.radius_pos])
    (by linarith) hf
end PoincareMT.adY
end
section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.adY
abbrev azR (g₀ : k5) (L : ℝ) :=
  ULift.{u} (Metric.ball (0 : cZ) (auy g₀ L))
def asw (g₀ : k5) (L : ℝ)
    (y : azR.{u} g₀ L) : cZ := y.down.val
theorem dUz (g₀ : k5) (L : ℝ) :
    Topology.IsOpenEmbedding (asw.{u} g₀ L) :=
  Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.ulift.isOpenEmbedding
noncomputable instance xjO (g₀ : k5) (L : ℝ)
    [Nonempty (azR.{u} g₀ L)] :
    Qe cZ (azR.{u} g₀ L) :=
  (dUz g₀ L).singletonChartedSpace
instance afdE (g₀ : k5) (L : ℝ)
    [Nonempty (azR.{u} g₀ L)] :
    Qh (𝓡 3) ∞ (azR.{u} g₀ L) :=
  (dUz g₀ L).isManifold_singleton
instance afdF (g₀ : k5) (L : ℝ) :
    SecondCountableTopology (azR.{u} g₀ L) :=
  Homeomorph.ulift.secondCountableTopology
noncomputable def lTH (g₀ : k5) (L : ℝ)
    [Nonempty (azR.{u} g₀ L)] :
    l5.{u} where
  carrier := azR.{u} g₀ L
  topologicalSpace := inferInstance
  measurableSpace := inferInstance
  borelSpace := inferInstance
  chartedSpace := inferInstance
  isManifold := inferInstance
  t2Space := inferInstance
  t3Space := inferInstance
  abd := inferInstance
noncomputable def chF (g₀ : k5) {L : ℝ} (hL : 0 < L) :
    azR.{u} g₀ L :=
  ⟨⟨0, Metric.mem_ball_self ((bPU g₀ L).mpr hL)⟩⟩
@[simp]
theorem xjP (g₀ : k5) {L : ℝ} (hL : 0 < L) :
    asw g₀ L (chF.{u} g₀ hL) = 0 := rfl
theorem pDK (g₀ : k5) (L : ℝ) :
    Set.range (asw.{u} g₀ L) =
      Metric.ball 0 (auy g₀ L) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.down.property
  · intro hx
    exact ⟨⟨⟨x, hx⟩⟩, rfl⟩
theorem xhL (g₀ : k5) (L : ℝ)
    (y : azR.{u} g₀ L) :
    acJ g₀ ‖asw g₀ L y‖ < L := by
  have hy : ‖asw g₀ L y‖ < auy g₀ L := by
    simpa only [Metric.mem_ball, dist_zero_right, asw] using y.down.property
  simpa only [cS0] using aRr g₀ hy
theorem cbZ (g₀ : k5)
    (L : ℝ) [Nonempty (azR.{u} g₀ L)] :
    Qj (𝓡 3) (𝓡 3) ∞ (asw.{u} g₀ L) :=
  contMDiff_isOpenEmbedding (dUz g₀ L)
noncomputable def bcF (g₀ : k5) (L : ℝ)
    [Nonempty (azR.{u} g₀ L)] :
    cZ → azR.{u} g₀ L :=
  (dUz g₀ L).toOpenPartialHomeomorph
    (asw g₀ L) |>.symm
theorem gGP (g₀ : k5) (L : ℝ)
    [Nonempty (azR.{u} g₀ L)] :
    Function.LeftInverse (bcF.{u} g₀ L) (asw g₀ L) :=
  fun _ => (dUz g₀ L).toOpenPartialHomeomorph_left_inv _
theorem dUt (g₀ : k5) (L : ℝ)
    [Nonempty (azR.{u} g₀ L)]
    {x : cZ} (hx : x ∈ Metric.ball 0 (auy g₀ L)) :
    asw g₀ L (bcF.{u} g₀ L x) = x := by
  apply (dUz g₀ L).toOpenPartialHomeomorph_right_inv
  rw [pDK]
  exact hx
theorem dEP (g₀ : k5)
    (L : ℝ) [Nonempty (azR.{u} g₀ L)] :
    Qk (𝓡 3) (𝓡 3) ∞ (bcF.{u} g₀ L)
      (Metric.ball 0 (auy g₀ L)) := by
  simpa only [pDK, bcF, xjO] using
    (contMDiffOn_isOpenEmbedding_symm (I := 𝓡 3) (n := ∞)
      (dUz.{u} g₀ L))
theorem lTK (g₀ : k5) {L : ℝ}
    [Nonempty (azR.{u} g₀ L)] (hL : 0 < L) :
    bcF.{u} g₀ L 0 = chF g₀ hL :=
  gGP g₀ L (chF g₀ hL)
noncomputable def xeR (g₀ : k5)
    {L : ℝ} (hL : 0 < L) : azR.{u} g₀ L ≃ₜ ULift.{u} cZ := by
  let eball := OpenPartialHomeomorph.unitBallBall (0 : cZ)
    (auy g₀ L) ((bPU g₀ L).mpr hL)
  let e : cZ ≃ₜ Metric.ball (0 : cZ)
      (auy g₀ L) := Homeomorph.unitBall.trans eball.toHomeomorphSourceTarget
  exact Homeomorph.ulift.trans (e.symm.trans Homeomorph.ulift.symm)
end PoincareMT.adY
end
section
open scoped Manifold ContDiff ENNReal Topology
namespace PoincareMT.adY
theorem ewT (g₀ : k5) :
    g₀.s9.carrier =
      {x | g₀.s9.radius ≤ acJ g₀ ‖x‖} := by
  ext x
  rw [g₀.s9.aCZ]
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, RiemannianMetric.ball,
    Set.mem_ofPred_eq, cht,
    ENNReal.ofReal_lt_ofReal_iff g₀.s9.radius_pos, not_lt]
theorem pDH (g₀ : k5)
    (z : amy) (hz : 0 ≤ z.2) :
    g₀.s9.coordinate z ∈ g₀.s9.carrier := by
  rw [← g₀.s9.baW]
  exact ⟨z, ⟨Set.mem_univ _, hz⟩, rfl⟩
theorem iuM (g₀ : k5)
    (z : amy) (hz : 0 ≤ z.2) :
    g₀.s9.radius ≤
      acJ g₀ ‖g₀.s9.coordinate z‖ := by
  simpa only [ewT, Set.mem_ofPred_eq] using
    pDH g₀ z hz
theorem fWJ (g₀ : k5)
    (z : amy) (hz : -g₀.s9.collar < z.2) :
    Qm ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      g₀.s9.coordinate z :=
  (g₀.s9.av5 z ⟨Set.mem_univ _, hz⟩).contMDiffAt
    ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨Set.mem_univ _, hz⟩)
theorem lU3 (g₀ : k5)
    {x : cZ}
    (hx : g₀.s9.radius < acJ g₀ ‖x‖) :
    g₀.s9.carrier ∈ nhds x := by
  have hopen : IsOpen {x : cZ |
      g₀.s9.radius < acJ g₀ ‖x‖} :=
    isOpen_lt continuous_const ((bGb g₀).continuous.comp continuous_norm)
  filter_upwards [hopen.mem_nhds hx] with y hy
  rw [ewT]
  exact hy.le
theorem jSG (g₀ : k5) (theta : aZ) :
    acJ g₀ ‖g₀.s9.coordinate (theta, 0)‖ =
      g₀.s9.radius := by
  apply le_antisymm _ (iuM g₀ (theta, 0) le_rfl)
  by_contra hle
  have hstrict := lt_of_not_ge hle
  let gamma : ℝ → cZ := fun s => g₀.s9.coordinate (theta, s)
  let H : ℝ → ℝ := fun s => (g₀.s9.inverse (gamma s)).2
  have kN : Qm 𝓘(ℝ, ℝ) (𝓡 3) ∞ gamma 0 :=
    (fWJ g₀ (theta, 0)
      (neg_lt_zero.mpr g₀.s9.bm3)).comp 0
        (contMDiff_const.prodMk contMDiff_id).contMDiffAt
  have o7 : g₀.s9.carrier ∈ nhds (gamma 0) :=
    lU3 g₀ hstrict
  have hinv : Qm (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      g₀.s9.inverse (gamma 0) :=
    (g₀.s9.yF (gamma 0)
      (pDH g₀ (theta, 0) le_rfl)).contMDiffAt o7
  have hH : Qy ℝ H 0 :=
    ((hinv.comp 0 kN).snd).contDiffAt.differentiableAt (by simp)
  have lU4 : ∀ s ∈ Set.Ici (0 : ℝ), H s = s := by
    intro s hs
    exact congrArg Prod.snd
      (g₀.s9.aZ1 (x := (theta, s)) ⟨Set.mem_univ _, hs⟩)
  have hmin : IsLocalMin H 0 := by
    change ∀ᶠ s in nhds 0, H 0 ≤ H s
    filter_upwards [kN.continuousAt.preimage_mem_nhds o7] with s hs
    rw [lU4 0 Set.self_mem_Ici]
    exact g₀.s9.inverse_domain (gamma s) hs
  have hzero : deriv H 0 = 0 := hmin.hasDerivAt_eq_zero hH.hasDerivAt
  have hone : deriv H 0 = 1 :=
    (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hH.hasDerivAt.hasDerivWithinAt
      ((hasDerivWithinAt_id 0 (Set.Ici 0)).congr_of_mem lU4 Set.self_mem_Ici)
  exact zero_ne_one (hzero.symm.trans hone)
theorem xjB (g₀ : k5)
    (z : amy) (hz : 0 ≤ z.2) :
    Function.Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      g₀.s9.coordinate z) := by
  let D : ea8 →L[ℝ] cZ :=
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) g₀.s9.coordinate z
  let L : Qa ℝ (Fin 2) →L[ℝ] cZ :=
    mfderiv (𝓡 2) (𝓡 3) (fun theta : aZ => theta.1) z.1
  let : Fact (Module.finrank ℝ cZ = 2 + 1) := ⟨by simp⟩
  have hL : Function.Injective L := by
    convert! injective_mvfderiv_subtypeVal_sphere (n := 2) z.1
  have aag : ∀ v, D v = 0 → v = 0 := by
    intro v hv
    let B : cZ →L[ℝ] cZ →L[ℝ] ℝ :=
      g₀.metric.inner (g₀.s9.coordinate z)
    have hm := g₀.s9.amg z hz v v
    change B (D v) (D v) =
      2 * (1 - 0) * inner ℝ (L v.1) (L v.1) + v.2 * v.2 at hm
    simp only [hv, map_zero, sub_zero, mul_one,
      real_inner_self_eq_norm_sq] at hm
    have fO : L v.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg v.2] : ‖L v.1‖ ^ 2 = 0))
    have kJ : v.2 = 0 := by nlinarith [sq_nonneg ‖L v.1‖]
    exact Prod.ext (hL (fO.trans (map_zero L).symm)) kJ
  change Function.Injective D
  intro v w hvw
  apply sub_eq_zero.mp
  apply aag
  simp only [map_sub, hvw, sub_self]
theorem xjC (g₀ : k5)
    (z : amy) (hz : 0 ≤ z.2) :
    Function.Surjective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      g₀.s9.coordinate z) := by
  let D : ea8 →L[ℝ] cZ :=
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) g₀.s9.coordinate z
  change Function.Surjective D
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
    (by simp [ea8, cZ])).mp
  exact xjB g₀ z hz
set_option backward.isDefEq.respectTransparency false in
theorem xjD {E : Type*} [Qd E] [Qf ℝ E]
    {H N : Type*} [Qc H] [Qc N] [Qe H N]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {f : N → ℝ} {x : N} (hmin : IsLocalMin f x) :
    mfderiv I 𝓘(ℝ, ℝ) f x = 0 := by
  have lC : IsLocalMin (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
    apply IsLocalMin.comp_continuous _ (continuousAt_extChartAt_symm (I := I) x)
    simpa only [extChartAt_to_inv] using hmin
  by_cases hf : Qq I 𝓘(ℝ, ℝ) f x
  · rw [hf.mfderiv, I.range_eq_univ, fderivWithin_univ]
    simpa only [writtenInExtChartAt, extChartAt_self_eq, modelWithCornersSelf_coe,
      Function.id_comp] using lC.fderiv_eq_zero
  · exact mfderiv_zero_of_not_mdifferentiableAt hf
theorem xjE (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) :
    fderiv ℝ (fun y : cZ => acJ g₀ ‖y‖) x x =
      aEe g₀ ‖x‖ * ‖x‖ := by
  have hR : Qy ℝ
      (fun y : cZ => acJ g₀ ‖y‖) x :=
    ((bGb g₀).contDiffAt.comp x
      (contDiffAt_norm ℝ hx)).differentiableAt (by simp)
  have kN : Qv (fun s : ℝ => s • x) x 1 := by
    convert! (hasDerivAt_id (1 : ℝ)).smul_const x using 1
    simp
  have hrad := fUL g₀ kN (by simpa using hx)
  have hchain := hR.hasFDerivAt.comp_hasDerivAt_of_eq 1 kN (one_smul ℝ x).symm
  have heq := hchain.unique hrad
  simp only [one_smul, real_inner_smul_left, real_inner_self_eq_norm_sq] at heq
  convert! heq using 1
  field_simp
set_option backward.isDefEq.respectTransparency false in
theorem xjF (g₀ : k5)
    (z : amy) (hz : 0 < z.2) :
    g₀.s9.radius <
      acJ g₀ ‖g₀.s9.coordinate z‖ := by
  have hge := iuM g₀ z hz.le
  apply lt_of_le_of_ne hge
  intro heq
  let R : cZ → ℝ := fun x => acJ g₀ ‖x‖
  let C := g₀.s9.coordinate
  have fq : R (C z) = g₀.s9.radius := heq.symm
  have hx : C z ≠ 0 := by
    intro hx
    have : (0 : ℝ) = g₀.s9.radius := by
      simpa only [R, hx, norm_zero, aXq] using fq
    linarith [g₀.s9.radius_pos]
  have hR : Qq (𝓡 3) 𝓘(ℝ, ℝ) R (C z) :=
    (((bGb g₀).contDiffAt.comp (C z)
      (contDiffAt_norm ℝ hx)).differentiableAt (by simp)).mdifferentiableAt
  have hC : Qq ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) C z :=
    (fWJ g₀ z
      (lt_trans (neg_lt_zero.mpr g₀.s9.bm3) hz)).mdifferentiableAt
        (by simp)
  have hmin : IsLocalMin (R ∘ C) z := by
    change ∀ᶠ y in nhds z, R (C z) ≤ R (C y)
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hz] with y hy
    rw [fq]
    exact iuM g₀ y hy.le
  have hd : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (R ∘ C) z = 0 := by
    exact xjD ((𝓡 2).prod 𝓘(ℝ, ℝ)) hmin
  obtain ⟨v, hv⟩ := xjC g₀ z hz.le (C z)
  have hval := congrArg (fun L => L v) hd
  rw [mfderiv_comp z hR hC] at hval
  change mfderiv (𝓡 3) 𝓘(ℝ, ℝ) R (C z)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) C z v) = 0 at hval
  rw [hv] at hval
  change (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) R (C z) : cZ →L[ℝ] ℝ)
    (C z) = (0 : ℝ) at hval
  have hzero : fderiv ℝ (fun y : cZ => acJ g₀ ‖y‖)
      (C z) (C z) = 0 := by
    simpa only [mfderiv_eq_fderiv, R, TangentSpace] using hval
  rw [xjE g₀ hx] at hzero
  exact (mul_pos (bDh g₀ ‖C z‖) (norm_pos_iff.mpr hx)).ne' hzero
theorem xjw (g₀ : k5)
    (z : amy) (hz : 0 ≤ z.2) :
    acJ g₀ ‖g₀.s9.coordinate z‖ =
        g₀.s9.radius ↔ z.2 = 0 := by
  constructor
  · intro heq
    by_contra hne
    exact (xjF g₀ z (lt_of_le_of_ne hz (Ne.symm hne))).ne'
      heq
  · intro heq
    simpa only [← heq] using jSG g₀ z.1
end PoincareMT.adY
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nD
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem wTM (f : ℝ → ℝ) (z : e8)
    (hf : Qy ℝ f z.2) (hbound : |deriv f z.2| ≤ 1)
    (v : aiK z) :
    ada 0 (z.1, f z.2)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ))
          (fun w : e8 => (w.1, f w.2)) z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ))
          (fun w : e8 => (w.1, f w.2)) z v) ≤
      ada 0 z v v := by
  have hs : Qq ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ)
      (fun w : e8 => f w.2) z :=
    hf.mdifferentiableAt.comp z mdifferentiableAt_snd
  have hd : mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ))
      (fun w : e8 => (w.1, f w.2)) z v =
        (v.1, deriv f z.2 * v.2) := by
    rw [mfderiv_prodMk mdifferentiableAt_fst hs, mfderiv_fst]
    change (v.1, mfderiv ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) (f ∘ Prod.snd) z v) = _
    rw [mfderiv_comp_apply z hf.mdifferentiableAt mdifferentiableAt_snd v,
      mfderiv_snd, mfderiv_eq_fderiv]
    change (v.1, fderiv ℝ f z.2 v.2) = _
    rw [fderiv_eq_deriv_mul]
  rw [hd]
  have aek : (deriv f z.2) ^ 2 ≤ 1 := by
    nlinarith [(abs_le.mp hbound).1, (abs_le.mp hbound).2]
  have ad7 := mul_le_mul_of_nonneg_right aek (sq_nonneg v.2)
  dsimp [ada]
  nlinarith
end PoincareMT.nD
namespace PoincareMT.nJ
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  [Qo M] [Qu M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : nJ g)
theorem wTK {f : ℝ → ℝ} {c : ℝ}
    (hc : -N.epsilon⁻¹ < c) (hc' : c < N.epsilon⁻¹)
    (hf : Qp ℝ ∞ f) (hfix : ∀ s ≤ c, f s = s)
    (hderiv : ∀ s, |deriv f s| ≤ 1)
    (hvalid : ∀ x ∈ N.j9.carrier,
      f (N.j9.dD x).2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    {x : M} (hx : x ∈ N.carrier) (v : Qb (𝓡 3) x) :
    g.cV (N.bjr f x) (mfderiv (𝓡 3) (𝓡 3) (N.bjr f) x v) ≤
      2 * g.cV x v := by
  by_cases he : x ∈ N.j9.carrier
  · let z := N.j9.dD x
    let E : e8 → e8 := fun w => (w.1, f w.2)
    let w := mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) N.j9.dD x v
    let u := mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) E z w
    have hz := (N.j9.aa3 x he).2
    have hzE : (E z).2 ∈ Ioo (-N.j9.epsilon⁻¹) N.j9.epsilon⁻¹ := by
      simpa only [E, z, N.afa] using hvalid x he
    have hi := ((N.j9.afX x he).contMDiffAt
      (N.j9.rO.mem_nhds he)).mdifferentiableAt (by simp)
    have hE : Qq ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) E z :=
      mdifferentiableAt_fst.prodMk
        ((hf.differentiable (by simp) z.2).mdifferentiableAt.comp z mdifferentiableAt_snd)
    have hm := ((N.j9.acz (E z) ⟨mem_univ _, hzE⟩).contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hzE⟩)).mdifferentiableAt (by simp)
    have hlocal : N.bjr f =ᶠ[𝓝 x]
        N.j9.cO ∘ (E ∘ N.j9.dD) := by
      filter_upwards [N.j9.rO.mem_nhds he] with y hy
      simp only [bjr, if_pos hy, Function.comp_apply, E]
    have hd := hlocal.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
    rw [mfderiv_comp x hm (hE.comp x hi), mfderiv_comp x hE hi] at hd
    have hdv : mfderiv (𝓡 3) (𝓡 3) (N.bjr f) x v =
        mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) N.j9.cO (E z) u :=
      congrArg (fun A : Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) => A v) hd
    have hmap : N.j9.cO z = x :=
      N.j9.irg he
    have fd4 : N.bjr f x = N.j9.cO (E z) :=
      hlocal.eq_of_nhds
    have hpull : oP g N.j9.cO z w w = g.inner x v v := by
      unfold oP
      rw [N.j9.lOt he v]
      change g.inner (N.j9.cO z) v v = _
      rw [hmap]
    have wTN : oP g N.j9.cO (E z) u u =
        g.inner (N.bjr f x) (mfderiv (𝓡 3) (𝓡 3) (N.bjr f) x v)
          (mfderiv (𝓡 3) (𝓡 3) (N.bjr f) x v) := by
      unfold oP
      rw [← hdv]
      change g.inner (N.j9.cO (E z))
        (mfderiv (𝓡 3) (𝓡 3) (N.bjr f) x v)
        (mfderiv (𝓡 3) (𝓡 3) (N.bjr f) x v) = _
      rw [← fd4]
    have hl := (N.j9.gFm hz w).1
    have hu := (N.j9.gFm hzE u).2
    have oq := nD.wTM f z
      (hf.differentiable (by simp) z.2) (hderiv z.2) w
    change ada 0 (E z) u u ≤
      ada 0 z w w at oq
    rw [hpull] at hl
    rw [wTN] at hu
    have ha : 0 < N.j9.scale⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr N.j9.iO)
    have hsq : g.inner (N.bjr f x) (mfderiv (𝓡 3) (𝓡 3) (N.bjr f) x v)
        (mfderiv (𝓡 3) (𝓡 3) (N.bjr f) x v) ≤ 4 * g.inner x v v := by
      apply (mul_le_mul_iff_right₀ ha).mp
      nlinarith
    have hnonneg : 0 ≤ g.inner x v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (g.pos x v hv).le
    change Real.sqrt _ ≤ 2 * Real.sqrt (g.inner x v v)
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hnonneg]
    norm_num only [show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact hsq
  · have hy : x ∈ N.vQ := N.al8 ▸ ⟨hx, he⟩
    have hlocal : N.bjr f =ᶠ[𝓝 x] id := by
      filter_upwards [(N.cuR hc hc').mem_nhds (Or.inl hy)] with y hy
      exact N.pr8 hfix hy
    have hd := hlocal.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
    rw [mfderiv_id] at hd
    have hdv : mfderiv (𝓡 3) (𝓡 3) (N.bjr f) x v = v :=
      congrArg (fun A : Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) => A v) hd
    rw [hdv]
    change g.cV (N.bjr f x) v ≤ 2 * g.cV x v
    rw [N.pr7 f hy]
    have hnonneg : 0 ≤ g.cV x v := Real.sqrt_nonneg _
    linarith
end PoincareMT.nJ
end
section
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.d9
variable {M : Type u} {X : Type v} [Qc M] [Qc X]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qe (Qa ℝ (Fin 3)) X]
  [Qh (𝓡 3) ∞ M] [Qh (𝓡 3) ∞ X]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem wTj (h : RiemannianMetric 3 X)
    (e : Qg M X)
    (hf : Qk (𝓡 3) (𝓡 3) ∞ e e.source)
    (hsource : N.carrier ⊆ e.source) (c : ℝ) (z : e8)
    (hz : z.2 + c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v w : aiK z) :
    oP h (fun z => e (N.cO (z.1, z.2 + c))) z v w =
      oP h (e ∘ N.cO) (nD.bk9 c z) v w := by
  let y : e8 := nD.bk9 c z
  have hNy : N.cO y ∈ e.source := hsource (N.a4z hz)
  have hN : Qm ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ N.cO y :=
    N.acz.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz⟩)
  have he : Qm (𝓡 3) (𝓡 3) ∞ e (N.cO y) :=
    hf.contMDiffAt (e.open_source.mem_nhds hNy)
  have hd : Qq ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      (e ∘ N.cO) y := (he.comp y hN).mdifferentiableAt (by simp)
  have ht := (nD.flL c).mdifferentiable (by simp) z
  have hchain := mfderiv_comp z hd ht
  change h.inner _ (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      ((e ∘ N.cO) ∘ nD.bk9 c) z v)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
        ((e ∘ N.cO) ∘ nD.bk9 c) z w) = _
  rw [hchain]
  simp only [ContinuousLinearMap.comp_apply, nD.jPc]
  rfl
theorem wTa (h : RiemannianMetric 3 X)
    (e : Qg M X)
    (hf : Qk (𝓡 3) (𝓡 3) ∞ e e.source)
    (hsource : N.carrier ⊆ e.source) {R : ℝ} (hR : 0 < R)
    (c : ℝ) (z : e8)
    (hz : z.2 + c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v w : aiK z) :
    (R ^ (-1 / 2 : ℝ))⁻¹ ^ 2 *
      oP h (fun z => e (N.cO (z.1, z.2 + c))) z v w =
      (N.scale ^ 2 * R) * nD.cS8 c
        (fun z v w => N.scale⁻¹ ^ 2 * oP h (e ∘ N.cO) z v w)
        z v w := by
  have hr : (R ^ (-1 / 2 : ℝ))⁻¹ ^ 2 = R := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hR.le, inv_inv,
      ← Real.sqrt_eq_rpow, Real.sq_sqrt hR.le]
  rw [hr, N.wTj h e hf hsource c z hz v w]
  change R * _ = (N.scale ^ 2 * R) * (N.scale⁻¹ ^ 2 * _)
  have hs : N.scale ^ 2 * N.scale⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ N.iO.ne', one_pow]
  calc
    _ = (N.scale ^ 2 * N.scale⁻¹ ^ 2) * R *
        oP h (e ∘ N.cO) (nD.bk9 c z) v w := by
      rw [hs, one_mul]
    _ = _ := by ring
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
noncomputable def ews (f : E → M) (a b : ℝ) (z : E) : ℝ → M :=
  fun s => f (Real.cBW a b z s)
theorem lOV (a b : ℝ) {delta : ℝ} {z : E}
    (hz : z ∈ Metric.ball 0 delta) (s : ℝ) :
    Real.cBW a b z s ∈ Metric.ball 0 delta := by
  rw [Metric.mem_ball, dist_zero_right] at hz ⊢
  exact (Real.wUt a b z s).trans_lt hz
omit [Qc M] [Qe E M] [Qh (𝓡 n) ∞ M] in
theorem wUu (f : E → M) {a b : ℝ} (hab : a < b) (z : E) :
    ews f a b z a = f 0 ∧ ews f a b z b = f z := by
  simp [ews, Real.wUv, Real.wUw hab.ne]
omit [Qh (𝓡 n) ∞ M] in
theorem puQ (f : E → M) (a b : ℝ) {delta : ℝ} {z : E}
    (hz : z ∈ Metric.ball 0 delta)
    (hf : ContMDiffOn (𝓡 n) (𝓡 n) ∞ f (Metric.ball 0 delta)) :
    Qj (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (ews f a b z) := by
  intro s
  exact (hf.contMDiffAt (Metric.isOpen_ball.mem_nhds
    (lOV a b hz s))).comp s
      (Real.wUy a b z).contMDiff.contMDiffAt
omit [Qh (𝓡 n) ∞ M] in
theorem wUz (f : E → M) (a b : ℝ) {delta : ℝ} {z : E}
    (hz : z ∈ Metric.ball 0 delta)
    (hf : ContMDiffOn (𝓡 n) (𝓡 n) ∞ f (Metric.ball 0 delta)) (s : ℝ) :
    jV (ews f a b z) s =
      mfderiv (𝓡 n) (𝓡 n) f (Real.cBW a b z s)
        (deriv (F := E) (Real.cBW a b z) s) := by
  have hd := (Real.puR a b z s).differentiableAt.hasDerivAt
  have hvalue : mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (Real.cBW a b z) s 1 =
      deriv (Real.cBW a b z) s := by
    exact (congrArg (fun L : ℝ →L[ℝ] E => L 1)
      (mfderiv_eq_fderiv (f := Real.cBW a b z) (x := s))).trans
      ((congrArg (fun L : ℝ →L[ℝ] E => L 1) hd.hasFDerivAt.fderiv).trans
        (ContinuousLinearMap.toSpanSingleton_apply_one ℝ _))
  have hf' := (hf.contMDiffAt (Metric.isOpen_ball.mem_nhds
    (lOV a b hz s))).mdifferentiableAt (by simp)
  have hcomp := congrArg (fun L : ℝ →L[ℝ] E => L 1)
    (mfderiv_comp (f := Real.cBW a b z) (g := f) s hf'
      hd.hasFDerivAt.hasMFDerivAt.mdifferentiableAt)
  exact hcomp.trans (congrArg
    (fun v : E => mfderiv (𝓡 n) (𝓡 n) f (Real.cBW a b z s) v) hvalue)
theorem wUA (g : RiemannianMetric n M) (f : E → M)
    {a b delta c C : ℝ} (hab : a < b) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (aNA : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ C) {z : E}
    (hz : z ∈ Metric.ball 0 delta)
    (hf : ContMDiffOn (𝓡 n) (𝓡 n) ∞ f (Metric.ball 0 delta))
    (hbound : ∀ x ∈ Metric.ball 0 delta, ∀ v : E,
      g.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) ≤ c * ‖v‖) (s : ℝ) :
    g.cV (ews f a b z s)
      (jV (ews f a b z) s) ≤ c * (C / (b - a)) * delta := by
  rw [wUz f a b hz hf s]
  have hz' : ‖z‖ ≤ delta := by
    exact (show ‖z‖ < delta by simpa only [Metric.mem_ball, dist_zero_right] using hz).le
  calc
    _ ≤ c * ‖deriv (Real.cBW a b z) s‖ :=
      hbound _ (lOV a b hz s) _
    _ ≤ c * ((C / (b - a)) * ‖z‖) := mul_le_mul_of_nonneg_left
      (Real.wUB hab aNA z s) hc
    _ ≤ c * ((C / (b - a)) * delta) := by gcongr
    _ = _ := (mul_assoc _ _ _).symm
end PoincareMT.nD
end
section
open Filter
open scoped Topology ContDiff
namespace PoincareMT.nD
noncomputable def bMB (g₀ : k5) (r : ℝ) : ℝ :=
  deriv (bjt g₀) r / bDl g₀ r
theorem pxo (g₀ : k5) :
    Qp ℝ ∞ (bMB g₀) := by
  exact (gGg g₀).deriv'.div (gGh g₀)
    (fun r => (dUi g₀ r).ne')
theorem w2i (g₀ : k5) (r : ℝ) :
    Qv (bMB g₀)
      (deriv (deriv (bjt g₀)) r / bDl g₀ r -
        deriv (bjt g₀) r * deriv (bDl g₀) r /
          bDl g₀ r ^ 2) r := by
  have ha := (dUi g₀ r).ne'
  have hp := ((((gGg g₀).deriv' (n := ∞)).differentiable
    (by simp)) r).hasDerivAt
  have hd := (((gGh g₀).differentiable (by simp)) r).hasDerivAt
  convert! hp.div hd ha using 1
  field_simp
theorem w2j (g₀ : k5)
    {r : ℝ} (hr : r ≠ 0) :
    Qv (cuV g₀)
      (-2 / r ^ 3 -
        (deriv (bjt g₀) r ^ 2 +
          bjt g₀ r * deriv (deriv (bjt g₀)) r) /
            (bDl g₀ r ^ 2 * r ^ 3) +
        2 * bjt g₀ r * deriv (bjt g₀) r *
          deriv (bDl g₀) r / (bDl g₀ r ^ 3 * r ^ 3) +
        3 * bjt g₀ r * deriv (bjt g₀) r /
          (bDl g₀ r ^ 2 * r ^ 4)) r := by
  have ha := (dUi g₀ r).ne'
  have he : cuV g₀ =ᶠ[𝓝 r]
      (fun s => 1 / s ^ 2 - bjt g₀ s * deriv (bjt g₀) s /
        (bDl g₀ s ^ 2 * s ^ 3)) := by
    filter_upwards [eventually_ne_nhds hr] with s hs
    exact jQM g₀ hs
  have hf := (((gGg g₀).differentiable (by simp)) r).hasDerivAt
  have hp := ((((gGg g₀).deriv' (n := ∞)).differentiable
    (by simp)) r).hasDerivAt
  have hd := (((gGh g₀).differentiable (by simp)) r).hasDerivAt
  have h := ((hasDerivAt_const r (1 : ℝ)).div ((hasDerivAt_id r).pow 2)
    (pow_ne_zero 2 hr)).sub ((hf.mul hp).div ((hd.pow 2).mul ((hasDerivAt_id r).pow 3))
      (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 3 hr)))
  convert! h.congr_of_eventuallyEq he using 1
  simp only [Pi.mul_apply, Pi.pow_apply, id_eq, Nat.reduceSub, pow_one]
  field_simp
  ring
theorem w2k (g₀ : k5) {r : ℝ}
    (hr : 0 < r) :
    cuV g₀ r - cJN g₀ r +
        cJN g₀ r * cuV g₀ r * r ^ 2 =
      (1 - bMB g₀ r ^ 2) / r ^ 2 := by
  have ha := (dUi g₀ r).ne'
  have hf := (ito g₀ hr).ne'
  rw [lQ4 g₀ hr.ne' hf, jQM g₀ hr.ne']
  unfold bMB
  field_simp
  ring
theorem w2l (g₀ : k5) {r : ℝ}
    (hr : 0 < r) :
    (cuV g₀ r - cJN g₀ r +
        cJN g₀ r * cuV g₀ r * r ^ 2) +
      (deriv (cuV g₀) r / r - ebP g₀ r +
        cuV g₀ r ^ 2 +
          cuV g₀ r * ebP g₀ r * r ^ 2) * r ^ 2 =
      -bjt g₀ r * deriv (bMB g₀) r /
        (bDl g₀ r * r ^ 2) := by
  have ha := (dUi g₀ r).ne'
  have hf := (ito g₀ hr).ne'
  rw [w2g g₀ hr.ne' hf,
    lQ4 g₀ hr.ne' hf, jQM g₀ hr.ne',
    (w2j g₀ hr.ne').deriv,
    (w2i g₀ r).deriv]
  field_simp
  ring
end PoincareMT.nD
end
section
open Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nD
set_option backward.isDefEq.respectTransparency false in
theorem wWX {a : ℝ} (ha : 0 < a) (hapi : a ≤ Real.pi / 2)
    (D : aO (bDk a ha hapi))
    {x : cZ} (hx : x ≠ 0) (u v w : cZ) :
    D.curvature x u v w =
      ((1 - a5Q a ‖x‖ ^ 2) / ‖x‖ ^ 2) •
        (inner ℝ v w • u - inner ℝ u w • v) +
      ((-deriv (a5Q a) ‖x‖ / (aSj a ‖x‖ * ‖x‖ ^ 2) -
          (1 - a5Q a ‖x‖ ^ 2) / ‖x‖ ^ 4) * inner ℝ x w) •
        (inner ℝ x v • u - inner ℝ x u • v) +
      ((a5Q a ‖x‖ ^ 2 - 1 - aSj a ‖x‖ * deriv (a5Q a) ‖x‖) / ‖x‖ ^ 4 *
        (inner ℝ x u * inner ℝ v w - inner ℝ x v * inner ℝ u w)) • x := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hf : aSj a ‖x‖ ≠ 0 :=
    (isF ha.le hapi (norm_pos_iff.mpr hx)).ne'
  have he (p q : cZ) : D.aeZ p q =ᶠ[𝓝 x]
      (fun y => Poincare.bXO (cJH a ‖y‖)
        (c2E a ‖y‖) (dEw a ‖y‖) y p q) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact pv3 ha hapi D hy p q
  have hp (p q : cZ) : D.aeZ p q x =
      Poincare.bXO (cJH a ‖x‖)
        (c2E a ‖x‖) (dEw a ‖x‖) x p q :=
    pv3 ha hapi D hx p q
  rw [D.bZJ, (he v w).fderiv_eq, (he u w).fderiv_eq]
  simp only [hp]
  have h := Poincare.pv4 hx
    (lPC a hr hf).differentiableAt.hasDerivAt
    (lPD a hr).differentiableAt.hasDerivAt
    (wXA a hr hf).hasDerivAt u v w
  dsimp only at h
  rw [wW5 a hr hf, wW6 a hr hf,
    wW7 a hr hf] at h
  exact h
end PoincareMT.nD
end
section
open scoped Manifold ContDiff
namespace PoincareMT.nD
theorem wXF (a : ℝ) {r : ℝ} (hr : 0 < r)
    (u V W : cZ) (hu : ‖u‖ = 1)
    (hV : inner ℝ u V = 0) (hW : inner ℝ u W = 0) (s t : ℝ) :
    aXt a (r • u) (r • V + s • u) (r • W + t • u) =
      aSj a r ^ 2 * inner ℝ V W + s * t := by
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hVu : inner ℝ V u = 0 := by rw [real_inner_comm, hV]
  have hnr : ‖r • u‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu, mul_one]
  have hc : blc a r * r ^ 2 = aSj a r ^ 2 := by
    rw [blc, if_neg hr.ne', div_pow]
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')
  have hb := jQi a r
  rw [ebH, hnr]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hV, hW, hVu, huu, mul_zero, mul_one, add_zero, zero_add]
  nlinarith only [congrArg (fun q : ℝ => q * inner ℝ V W) hc,
    congrArg (fun q : ℝ => q * (s * t)) hb]
set_option backward.isDefEq.respectTransparency false in
theorem wXm {a : ℝ} (ha : 0 < a)
    (hapi : a ≤ Real.pi / 2) (hn : aSj a Real.pi = Real.sqrt 2)
    (R : ℝ) (z : amy) (hr : a + 1 / 2 ≤ R + z.2)
    (v w : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) z) :
    (bDk a ha hapi).inner (dqa R z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (dqa R) z v)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (dqa R) z w) =
        cST 0 z v w := by
  let V : cZ := mvfderiv (𝓡 2) (fun q : aZ => q.1) z.1 v.1
  let W : cZ := mvfderiv (𝓡 2) (fun q : aZ => q.1) z.1 w.1
  have hp : 0 < R + z.2 := by linarith
  have hV : inner ℝ (z.1 : cZ) V = 0 := pvS z.1 v.1
  have hW : inner ℝ (z.1 : cZ) W = 0 := pvS z.1 w.1
  change aXt a (dqa R z) _ _ = _
  rw [pvT, pvT]
  change aXt a ((R + z.2) • (z.1 : cZ))
    ((R + z.2) • V + v.2 • (z.1 : cZ))
    ((R + z.2) • W + w.2 • (z.1 : cZ)) = _
  rw [wXF a hp _ V W (norm_eq_of_mem_sphere z.1) hV hW,
    wXE hapi hn hr, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  change 2 * inner ℝ V W + v.2 * w.2 = 2 * (1 - 0) * inner ℝ V W + v.2 * w.2
  ring
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nD
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  [T3Space M] [Qo M] [Qu M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
def bwa (z : (aza R).point) : M := z.2.val.2
theorem wOh (t : I.domain) (x : M) :
    bwa R ⟨t.val, R.product.ag2 t x⟩ = x :=
  congrArg Prod.snd (R.product.b1d t x)
set_option backward.isDefEq.respectTransparency false in
theorem wOn
    {C : l5.{u}} {origin scale : ℝ}
    {K : Set ℝ} {U : Set C.carrier}
    (e : abI (aza R) C origin scale K U)
    {x : C.carrier} (hx : x ∈ U) :
    IsLocallyConstant (fun s : K =>
      bwa R (e.aaF s.val s.property x)) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro s
  obtain ⟨b, y, delta, hdelta, hlocal⟩ := e.aAZ s.val s.property x hx
  have hv (s' : K) (hs' : |s'.val - s.val| < delta) :
      bwa R (e.aaF s'.val s'.property x) = y := by
    obtain ⟨hb, he⟩ := hlocal s'.val s'.property hs'
    change (e.forward s'.val s'.property x).val.2 = y
    rw [he]
    exact congrArg Prod.snd
      (R.product.b1d ⟨origin + s'.val / scale, hb⟩ y)
  refine ⟨{s' : K | |s'.val - s.val| < delta},
    isOpen_lt (continuous_subtype_val.sub continuous_const).abs continuous_const,
    ?_, ?_⟩
  · simpa only [mem_ofPred_eq, sub_self, abs_zero] using hdelta
  · intro s' hs'
    exact (hv s' hs').trans (hv s (by simpa only [sub_self, abs_zero] using hdelta)).symm
theorem pr0
    {C : l5.{u}} {origin scale : ℝ}
    {K : Set ℝ} {U : Set C.carrier}
    (e : abI (aza R) C origin scale K U)
    (hK : IsPreconnected K) {x : C.carrier} (hx : x ∈ U)
    {s s' : ℝ} (hs : s ∈ K) (hs' : s' ∈ K) :
    bwa R (e.aaF s hs x) =
      bwa R (e.aaF s' hs' x) := by
  let : Qw K := isPreconnected_iff_preconnectedSpace.mp hK
  exact (wOn R e hx).apply_eq_of_preconnectedSpace
    ⟨s, hs⟩ ⟨s', hs'⟩
theorem wOf
    (p : (aza R).point) {scale : ℝ} {K : Set ℝ}
    {U : Set ((aza R).slice p.1).carrier}
    (e : abI (aza R)
      ((aza R).slice p.1) p.1 scale K U)
    (hK : IsPreconnected K) (hzero : 0 ∈ K)
    (hbase : ∀ x ∈ U, e.aaF 0 hzero x = ⟨p.1, x⟩)
    {x : ((aza R).slice p.1).carrier} (hx : x ∈ U)
    {s : ℝ} (hs : s ∈ K) :
    bwa R (e.aaF s hs x) = x.val.2 := by
  rw [pr0 R e hK hx hs hzero, hbase x hx]
  rfl
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "Ic" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem b2g
    {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) {epsilon : ℝ} {f : e8 → M}
    (hf : Qk Ic (𝓡 3) ∞ f (univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹)) :
    akJ epsilon (oP g f) := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  intro q a b x hx
  let ψ : n6 → e8 := fun y =>
    ((chartAt E₂ q).symm y.1, y.2)
  have hψ : Qj 𝓘(ℝ, n6) Ic ∞ ψ :=
    ((gFp (n := 2) (m := ∞) q).comp
      (ContinuousLinearMap.fst ℝ E₂ ℝ).contMDiff).prodMk
        (ContinuousLinearMap.snd ℝ E₂ ℝ).contMDiff
  let U : Set e8 := univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hfx : Qm Ic (𝓡 3) ∞ f (ψ x) :=
    hf.contMDiffAt (hU.mem_nhds ⟨mem_univ _, hx.2⟩)
  let φ := f ∘ ψ
  have hφ : Qm 𝓘(ℝ, n6) (𝓡 3) ∞ φ x :=
    hfx.comp x (hψ x)
  have hscalar : Qt ℝ ∞ (fun y =>
      g.inner (φ y) (mfderiv 𝓘(ℝ, n6) (𝓡 3) φ y
        (oK a))
        (mfderiv 𝓘(ℝ, n6) (𝓡 3) φ y
          (oK b))) x :=
    by
      have hg := (g.contMDiff (φ x)).comp x hφ
      have h := hg.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ)
        (RiemannianMetric.ceO hφ (oK a))
        (RiemannianMetric.ceO hφ (oK b))
      apply contMDiffAt_iff_contDiffAt.mp
      simpa using (Bundle.contMDiffAt_totalSpace.mp h).2
  have heq : (fun y => vh (oP g f)
      (chartAt E₂ q) y a b) =ᶠ[𝓝 x] (fun y =>
      g.inner (φ y) (mfderiv 𝓘(ℝ, n6) (𝓡 3) φ y
        (oK a))
        (mfderiv 𝓘(ℝ, n6) (𝓡 3) φ y
          (oK b))) := by
    have iJ := hψ.continuous.continuousAt.preimage_mem_nhds
      (hU.mem_nhds (show ψ x ∈ U from ⟨mem_univ _, hx.2⟩))
    filter_upwards [iJ] with y hy
    have hfy := (hf.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
    have hcs := ((gFp (n := 2) (m := ∞) q) y.1).mdifferentiableAt
      (by simp)
    let A := ContinuousLinearMap.fst ℝ E₂ ℝ
    let B := ContinuousLinearMap.snd ℝ E₂ ℝ
    have ha := hcs.comp y A.mdifferentiableAt
    have hb := B.mdifferentiableAt (x := y)
    have hpair : mfderiv 𝓘(ℝ, n6) Ic ψ y =
        ((mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ q).symm y.1).comp A).prod B := by
      calc
        _ = (mfderiv 𝓘(ℝ, n6) (𝓡 2)
            ((chartAt E₂ q).symm ∘ A) y).prod
              (mfderiv 𝓘(ℝ, n6) 𝓘(ℝ, ℝ) B y) :=
          mfderiv_prodMk ha hb
        _ = _ := congrArg₂ (fun L K => L.prod K)
          ((mfderiv_comp y hcs A.mdifferentiableAt).trans
            (congrArg (fun L => (mfderiv (𝓡 2) (𝓡 2)
              (chartAt E₂ q).symm y.1).comp L) A.mfderiv_eq)) B.mfderiv_eq
    have hd : ∀ v : n6,
        mfderiv 𝓘(ℝ, n6) (𝓡 3) φ y v =
          mfderiv Ic (𝓡 3) f (ψ y)
            (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ q).symm y.1 v.1, v.2) := by
      intro v
      have hh : mfderiv 𝓘(ℝ, n6) (𝓡 3) φ y =
          (mfderiv Ic (𝓡 3) f (ψ y)).comp
            (mfderiv 𝓘(ℝ, n6) Ic ψ y) :=
        mfderiv_comp y hfy (ha.prodMk hb)
      exact congrArg (fun L => L v) (hh.trans
        (congrArg (fun L => (mfderiv Ic (𝓡 3) f (ψ y)).comp L) hpair))
    rw [hd, hd]
    rfl
  exact (hscalar.congr_of_eventuallyEq heq).contDiffWithinAt
theorem wOJ
    {G : uO} {C : l5}
    {origin scale : ℝ} {K : Set ℝ} {U : Set C.carrier}
    (e : abI G C origin scale K U) (hU : IsOpen U)
    {epsilon : ℝ} {f : e8 → C.carrier}
    (hf : Qk Ic (𝓡 3) ∞ f (univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹))
    (hcap : MapsTo f (univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹) U)
    {s : ℝ} (hs : s ∈ K) :
    akJ epsilon (avJ e f s) := by
  have hcomp := (e.aa6 s hs).comp hf hcap
  have hb := (b2g
    (G.metric (origin + s / scale)) hcomp).const_mul (beta := scale)
  apply hb.congr_cylinder
  intro z hz v w
  have hφ := (hf.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz⟩)).mdifferentiableAt (by simp)
  have he := ((e.aa6 s hs).contMDiffAt
    (hU.mem_nhds (hcap ⟨mem_univ _, hz⟩))).mdifferentiableAt (by simp)
  simp only [avJ, dif_pos hs, oP]
  rw [mfderiv_comp z he hφ]
  rfl
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nJ
variable {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  [Qo M] [Qu M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : nJ g)
noncomputable def psN {c b : ℝ}
    (hc : -N.epsilon⁻¹ < c) (hcb : c < b) (hb : b < N.epsilon⁻¹)
    (e : ℝ ≃o ℝ) (he : Qp ℝ ∞ (e : ℝ → ℝ))
    (he' : Qp ℝ ∞ (e.symm : ℝ → ℝ))
    (o9 : e N.epsilon⁻¹ = b) (hfix : ∀ s ≤ c, e s = s) :
    Qr (𝓡 3) (𝓡 3) M M ∞ := by
  have hinner : e (-N.epsilon⁻¹) = -N.epsilon⁻¹ := hfix _ hc.le
  have c8L : e.symm (-N.epsilon⁻¹) = -N.epsilon⁻¹ := by
    apply e.injective
    rw [e.apply_symm_apply, hinner]
  have gFv : e.symm b = N.epsilon⁻¹ := by
    rw [← o9, e.symm_apply_apply]
  have cYt : ∀ s ≤ c, e.symm s = s := by
    intro s hs
    apply e.injective
    rw [e.apply_symm_apply, hfix s hs]
  have hold {x : M} (hx : x ∈ N.j9.carrier) :
      e (N.j9.dD x).2 ∈ Ioo (-N.epsilon⁻¹) b := by
    have ht : (N.j9.dD x).2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      simpa only [N.afa] using (N.j9.aa3 x hx).2
    exact ⟨hinner ▸ e.strictMono ht.1, o9 ▸ e.strictMono ht.2⟩
  have hnew {x : M} (hx : x ∈ N.awn b) (heX : x ∈ N.j9.carrier) :
      e.symm (N.j9.dD x).2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    have hxR : x ∈ N.j9.region (-N.epsilon⁻¹) b := by
      rcases hx with hx | hx
      · rw [N.al8] at hx
        exact False.elim (hx.2 heX)
      · exact hx
    exact ⟨c8L ▸ e.symm.strictMono hxR.2.1, gFv ▸ e.symm.strictMono hxR.2.2⟩
  have hvalid {x : M} (hx : x ∈ N.j9.carrier) :
      e (N.j9.dD x).2 ∈
        Ioo (-N.j9.epsilon⁻¹) N.j9.epsilon⁻¹ := by
    rw [N.afa]
    exact ⟨(hold hx).1, (hold hx).2.trans hb⟩
  have lNn {x : M} (hx : x ∈ N.awn b) (heX : x ∈ N.j9.carrier) :
      e.symm (N.j9.dD x).2 ∈
        Ioo (-N.j9.epsilon⁻¹) N.j9.epsilon⁻¹ := by
    rw [N.afa]
    exact hnew hx heX
  refine {
    toFun := N.bjr e
    invFun := N.bjr e.symm
    source := N.carrier
    target := N.awn b
    open_source := N.rO
    open_target := N.cuR (hc.trans hcb) hb
    map_source' := ?_
    map_target' := ?_
    left_inv' := ?_
    right_inv' := ?_
    contMDiffOn_toFun := N.pr9 hc (hcb.trans hb) (Subset.refl _)
      he hfix (fun _ _ hx => ⟨(hold hx).1, (hold hx).2.trans hb⟩)
    contMDiffOn_invFun := N.pr9 hc (hcb.trans hb)
      (N.dpX b) he' cYt (fun _ hx heX => hnew hx heX)
  }
  · intro x hx
    by_cases heX : x ∈ N.j9.carrier
    · simp only [bjr, if_pos heX]
      refine Or.inr ⟨N.j9.a4z (hvalid heX), ?_⟩
      rw [N.j9.cnq (hvalid heX)]
      exact hold heX
    · simp only [bjr, if_neg heX]
      exact Or.inl (N.al8 ▸ ⟨hx, heX⟩)
  · intro x hx
    by_cases heX : x ∈ N.j9.carrier
    · simp only [bjr, if_pos heX]
      exact N.aoh (N.j9.a4z (lNn hx heX))
    · simpa only [bjr, if_neg heX] using N.dpX b hx
  · intro x _hx
    by_cases heX : x ∈ N.j9.carrier
    · have him : N.j9.cO ((N.j9.dD x).1,
          e (N.j9.dD x).2) ∈ N.j9.carrier :=
        N.j9.a4z (hvalid heX)
      have heq : N.bjr e x = N.j9.cO
          ((N.j9.dD x).1, e (N.j9.dD x).2) := by
        simp only [bjr, if_pos heX]
      rw [heq, bjr, if_pos him,
        N.j9.cnq (hvalid heX)]
      simpa only [OrderIso.symm_apply_apply] using
        N.j9.aif heX
    · have nT (f : ℝ → ℝ) : N.bjr f x = x := by
        simp only [bjr, if_neg heX]
      exact (congrArg (N.bjr e.symm) (nT e)).trans (nT e.symm)
  · intro x hx
    by_cases heX : x ∈ N.j9.carrier
    · have him : N.j9.cO ((N.j9.dD x).1,
          e.symm (N.j9.dD x).2) ∈ N.j9.carrier :=
        N.j9.a4z (lNn hx heX)
      have heq : N.bjr e.symm x = N.j9.cO
          ((N.j9.dD x).1, e.symm (N.j9.dD x).2) := by
        simp only [bjr, if_pos heX]
      rw [heq, bjr, if_pos him,
        N.j9.cnq (lNn hx heX)]
      simpa only [OrderIso.apply_symm_apply] using
        N.j9.aif heX
    · have nT (f : ℝ → ℝ) : N.bjr f x = x := by
        simp only [bjr, if_neg heX]
      exact (congrArg (N.bjr e) (nT e.symm)).trans (nT e)
theorem wPJ {b : ℝ}
    (hb : -N.epsilon⁻¹ < b) (hb' : b < N.epsilon⁻¹) :
    Nonempty (aRl N.aqJ N.puncture (N.awn b)) := by
  let c := (-N.epsilon⁻¹ + b) / 2
  have hc : -N.epsilon⁻¹ < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  obtain ⟨e, he, he', o9, hfix, _hderiv⟩ :=
    Real.psO hcb hb'
  let d := N.psN hc hcb hb' e he he' o9 hfix
  exact ⟨aRl.transport d N.aIN⟩
end PoincareMT.nJ
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nJ
variable {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  [Qo M] [Qu M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : nJ g)
theorem wPC {b : ℝ} (hb : -N.epsilon⁻¹ < b) :
    N.aa4 = N.awn b ∩
      frontier (N.j9.region (-N.epsilon⁻¹) b) := by
  ext x
  constructor
  · intro hx
    have hy := (PoincareMT.nJ.brh.boX N) hx
    refine ⟨Or.inl hy, N.jPa hb hx, ?_⟩
    rw [(N.j9.cuS _ _).interior_eq]
    intro he
    rw [N.al8] at hy
    exact hy.2 he.1
  · rintro ⟨hx, hxf⟩
    have hnot : x ∉ N.j9.region (-N.epsilon⁻¹) b := by
      simpa only [(N.j9.cuS _ _).interior_eq] using hxf.2
    have hy : x ∈ N.vQ := hx.resolve_right hnot
    rw [N.al8] at hy
    rw [N.a87]
    refine ⟨hy.1, closure_mono (fun _ h => h.1) hxf.1, ?_⟩
    simpa only [N.j9.rO.interior_eq] using hy.2
theorem psL {b : ℝ}
    (hb : -N.epsilon⁻¹ < b) (hb' : b < N.epsilon⁻¹) :
    frontier (N.awn b) ⊆
      N.j9.cO '' (univ ×ˢ ({b} : Set ℝ)) := by
  intro x hx
  have hxV := (N.ewe hb hb').2 hx.1
  have hnot : x ∉ N.awn b := by
    simpa only [(N.cuR hb hb').interior_eq] using hx.2
  have he : x ∈ N.j9.carrier := by
    by_contra he
    apply hnot
    exact Or.inl (N.al8 ▸ ⟨hxV, he⟩)
  have ht : (N.j9.dD x).2 ∈
      Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    simpa only [N.afa] using (N.j9.aa3 x he).2
  have nW : b ≤ (N.j9.dD x).2 := by
    exact le_of_not_gt (fun hlt => hnot (Or.inr ⟨he, ht.1, hlt⟩))
  have apz : (N.j9.dD x).2 ≤ b := by
    by_contra hle
    have xQ : x ∈ N.j9.region b N.epsilon⁻¹ := ⟨he, lt_of_not_ge hle, ht.2⟩
    obtain ⟨y, hyO, hyR⟩ := mem_closure_iff.mp hx.1
      (N.j9.region b N.epsilon⁻¹) (N.j9.cuS _ _) xQ
    rcases hyR with hyY | hyE
    · rw [N.al8] at hyY
      exact hyY.2 hyO.1
    · exact (not_lt_of_ge hyE.2.2.le) hyO.2.1
  exact ⟨N.j9.dD x, ⟨mem_univ _, le_antisymm apz nW⟩,
    N.j9.aif he⟩
theorem iry {b : ℝ}
    (hb : -N.epsilon⁻¹ < b) (hb' : b < N.epsilon⁻¹) :
    frontier (N.awn b) =
      N.j9.cO '' (univ ×ˢ ({b} : Set ℝ)) := by
  apply Subset.antisymm (N.psL hb hb')
  rintro x ⟨z, hz, rfl⟩
  have hzB : z.2 = b := hz.2
  have hzN : z.2 ∈ Ioo (-N.j9.epsilon⁻¹) N.j9.epsilon⁻¹ := by
    simpa only [hzB, N.afa, mem_Ioo] using And.intro hb hb'
  have he := N.j9.a4z (z := z) hzN
  have hinv := N.j9.cnq (z := z) hzN
  have bxJ : z ∈ closure (univ ×ˢ Ioo (-N.epsilon⁻¹) b) := by
    rw [closure_prod_eq, closure_univ, closure_Ioo hb.ne]
    exact ⟨mem_univ _, by rw [hzB]; exact ⟨hb.le, le_rfl⟩⟩
  have hcont := N.j9.acz.continuousOn.continuousAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hzN⟩)
  have hcl := hcont.continuousWithinAt.mem_closure_image bxJ
  rw [← N.j9.cnr
    (by rw [N.afa]) (by simpa only [N.afa] using hb'.le)] at hcl
  refine ⟨closure_mono (fun _ h => Or.inr h) hcl, ?_⟩
  rw [(N.cuR hb hb').interior_eq]
  intro hx
  rcases hx with hxY | hxE
  · rw [N.al8] at hxY
    exact hxY.2 he
  · have hlt := hxE.2.2
    rw [hinv, hzB] at hlt
    exact (lt_irrefl b) hlt
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
theorem lNr (g : RiemannianMetric n M) (a : M)
    {φ : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (hφ : Qq (𝓡 n) (𝓡 n) φ x)
    (ha : φ x ∈ (extChartAt (𝓡 n) a).source) :
    (g.c7 (extChartAt (𝓡 n) a).symm
      ((extChartAt (𝓡 n) a) (φ x))).bilinearComp (fderiv ℝ ((extChartAt (𝓡 n) a) ∘ φ) x)
          (fderiv ℝ ((extChartAt (𝓡 n) a) ∘ φ) x) = g.c7 φ x := by
  have hd := gFy a hφ ha
  ext v w
  change g.inner _
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm ((extChartAt (𝓡 n) a) (φ x))
      (fderiv ℝ ((extChartAt (𝓡 n) a) ∘ φ) x v))
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm ((extChartAt (𝓡 n) a) (φ x))
      (fderiv ℝ ((extChartAt (𝓡 n) a) ∘ φ) x w)) =
    g.inner (φ x) (mfderiv (𝓡 n) (𝓡 n) φ x v) (mfderiv (𝓡 n) (𝓡 n) φ x w)
  have hv := congrArg (fun A => A v) hd
  have hw := congrArg (fun A => A w) hd
  exact (congrArg₂ (fun V W : Qa ℝ (Fin n) =>
    g.inner ((extChartAt (𝓡 n) a).symm ((extChartAt (𝓡 n) a) (φ x))) V W) hv hw).trans
      (congrArg (fun y : M => g.inner y (mfderiv (𝓡 n) (𝓡 n) φ x v)
        (mfderiv (𝓡 n) (𝓡 n) φ x w)) ((extChartAt (𝓡 n) a).left_inv ha))
end PoincareMT.RiemannianMetric
namespace PoincareMT.d9
open nD
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "Ic" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {M : Type u} [Qc M] [Qe E₃ M]
  [Qh (𝓡 3) ∞ M] {g : RiemannianMetric 3 M} (N : d9 g)
theorem psV (q : aZ) (s : ℝ)
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (v : E₃) :
    (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ N.scale⁻¹ ^ 2 *
      g.c7 (N.bhF q s) 0 v v := by
  have hx : (0 : E₃) 2 + s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by simpa using hs
  have hc := (N.gFm (z := cJB q s 0) hx
    (mfderiv (𝓡 3) Ic (cJB q s) 0 v)).1
  rw [prZ] at hc
  have oq : ‖v‖ ^ 2 ≤ btP 2 0 v v := by
    rw [ewc, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    norm_num only [cno, bTR,
      PiLp.zero_apply, zero_pow (by decide : 2 ≠ 0), zero_add, add_zero,
      OfNat.ofNat_ne_zero, div_self]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  apply (mul_le_mul_of_nonneg_left oq (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
  change (1 / 2 : ℝ) * btP 2 0 v v ≤
    N.scale⁻¹ ^ 2 * g.inner _
      (mfderiv (𝓡 3) (𝓡 3) (N.bhF q s) 0 v)
      (mfderiv (𝓡 3) (𝓡 3) (N.bhF q s) 0 v)
  rw [N.gFk q s hx]
  exact hc
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.nD
variable {I : mO}
  {F : bY 3 (Qa ℝ (Fin 3)) I.domain}
  (R : asF F.metric I)
local notation "G" => aza (I := I) (F := F) R
theorem ps6 (t : ℝ) (ht : t ∈ (G).interval) :
    Nonempty (Diffeomorph (𝓡 3) (𝓡 3) ((G).slice t).carrier
      (Qa ℝ (Fin 3)) ∞) :=
  ⟨(R.product.ag2 ⟨t, ht⟩).symm⟩
theorem wPE
    (p : ℕ → (G).point) (mo : ∀ k, 0 < (G).scalar (p k))
    (aG4 : Tendsto (fun k => (G).scalar (p k)) atTop atTop) {J : Set ℝ}
    (C : ab9
      (bo4 (G) p mo aG4) J) :
    ¬ Ql (univ : Set C.limit.rS.carrier) := by
  apply wQg C
  intro k t ht
  exact ps6 (I := I) (F := F) R t ht
theorem wPD
    (p : ℕ → (G).point) (mo : ∀ k, 0 < (G).scalar (p k))
    (aG4 : Tendsto (fun k => (G).scalar (p k)) atTop atTop)
    (C : ab9
      (bo4 (G) p mo aG4) (acV ⊤))
    {kappa : ℝ} (A : bPZ C.limit kappa) :
    letI := C.limit.carrier.topologicalSpace
    letI := C.limit.carrier.measurableSpace
    letI := C.limit.carrier.borelSpace
    letI := C.limit.carrier.chartedSpace
    letI := C.limit.carrier.isManifold
    letI := C.limit.carrier.t2Space
    letI := C.limit.carrier.t3Space
    letI := C.limit.carrier.abd
    letI := C.limit.connectedSpace
    ¬ Nonempty (bvY A.solution) := by
  apply wOm C A
  intro k t ht
  exact ps6 (I := I) (F := F) R t ht
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff ENNReal
namespace PoincareMT.nD
theorem w1g
    {g : RiemannianMetric 3 cZ} (e : ahQ g) :
    ∃ delta b j : ℝ, 0 < delta ∧ 0 < b ∧ 0 < j ∧ ∀ q : cZ,
      ∃ f : Qr (𝓡 3) (𝓡 3) cZ cZ ∞,
        f 0 = q ∧ Metric.ball 0 (2 * delta) ⊆ f.source ∧
        ∀ z ∈ Metric.ball 0 (2 * delta),
          ‖M10.axQ g f z‖ ≤ b ∧ j ≤ M10.asc g f z := by
  let C : Set cZ := {q | ax0 e q ≤ 4}
  let S := isp e
  have hC : Ql C := dT2 e 4
  have hS : Ql S := lOZ e
  obtain ⟨eta, jh, aby⟩ := hS.exists_cthickening_subset_open
    (aj6 e) (lO0 e)
  let delta : ℝ := eta / 4
  have hdelta : 0 < delta := by dsimp [delta]; positivity
  let K : Set cZ := Metric.cthickening eta (C ∪ S)
  have hK : Ql K := (hC.union hS).cthickening
  obtain ⟨b, j, hb, hj, hbound⟩ := wUO g hK
  have hshift (A : Set cZ) (x z : cZ) (hx : x ∈ A)
      (hz : z ∈ Metric.ball 0 (2 * delta)) : x + z ∈ Metric.cthickening eta A := by
    apply Metric.mem_cthickening_of_dist_le (x + z) x eta A hx
    have hn : ‖z‖ < 2 * delta := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    rw [dist_eq_norm]
    simpa only [add_sub_cancel_left] using (show ‖z‖ ≤ eta by dsimp [delta] at hn; linarith)
  refine ⟨delta, b, j, hdelta, hb, hj, fun q => ?_⟩
  have lC : ∃ x ∈ C ∪ S,
      ∃ f : Qr (𝓡 3) (𝓡 3) cZ cZ ∞,
        f 0 = q ∧ Metric.ball 0 (2 * delta) ⊆ f.source ∧
        ∀ z ∈ Metric.ball 0 (2 * delta),
          M10.axQ g f z = M10.axQ g id (x + z) := by
    by_cases hq : q ∈ C
    · let f := (eT2 (𝕜 := ℝ) q).toPartialDiffeomorph
      refine ⟨q, Or.inl hq, f, ?_, subset_univ _, fun z _ => ?_⟩
      · change q + 0 = q
        exact add_zero q
      · convert! wUU g q z using 1
    · have abo : 4 < ax0 e q := lt_of_not_ge hq
      obtain ⟨w, _hw, jU, jD⟩ := fU4 e (by linarith)
      have hH : 3 ≤ w.2 := by linarith
      obtain ⟨x, hx, hcenter⟩ := lO3 e w
      let d := pxh e hH
      let f := fVL d x
      have hsource (z : cZ) (hz : z ∈ Metric.ball 0 (2 * delta)) :
          x + z ∈ aoG e := aby (hshift S x z hx hz)
      refine ⟨x, Or.inr hx, f, ?_, ?_, fun z hz => ?_⟩
      · change amH e (w.2 - 4) (x + 0) = q
        simpa only [add_zero] using hcenter.trans jU
      · intro z hz
        exact (lPL d x z).mpr (hsource z hz)
      · exact (wUV g d x z (hsource z hz)).trans
          (w1h e hH (hsource z hz))
  obtain ⟨x, hx, f, hcenter, hsource, zF⟩ := lC
  refine ⟨f, hcenter, hsource, fun z hz => ?_⟩
  have hxz : x + z ∈ K := hshift (C ∪ S) x z hx hz
  have hjac : M10.asc g f z = M10.asc g id (x + z) := by
    simp only [M10.asc, zF z hz]
  rw [zF z hz, hjac]
  exact hbound (x + z) hxz
theorem pxe
    {g : RiemannianMetric 3 cZ} (e : ahQ g) :
    ∃ delta b v : ℝ, 0 < delta ∧ 0 < b ∧ 0 < v ∧ ∀ q : cZ,
      ∃ f : Qr (𝓡 3) (𝓡 3) cZ cZ ∞,
        f 0 = q ∧ Metric.ball 0 (2 * delta) ⊆ f.source ∧
        (∀ z ∈ Metric.ball 0 (2 * delta), ‖M10.axQ g f z‖ ≤ b) ∧
        ∀ r ∈ Ioc 0 delta, ENNReal.ofReal (v * r ^ 3) ≤
          m7 g (f '' Metric.ball 0 r) := by
  obtain ⟨delta, b, j, hdelta, hb, hj, abp⟩ :=
    w1g e
  refine ⟨delta, b, j * (Real.pi * 4 / 3), hdelta, hb, by positivity, fun q => ?_⟩
  obtain ⟨f, hf0, hsource, hbounds⟩ := abp q
  refine ⟨f, hf0, hsource, fun z hz => (hbounds z hz).1, fun r hr => ?_⟩
  have hball : Metric.ball (0 : cZ) r ⊆ Metric.ball 0 (2 * delta) :=
    Metric.ball_subset_ball (by linarith [hr.2])
  have hvol := wUP g f (hball.trans hsource)
    (fun z hz => (hbounds z (hball hz)).2)
  rw [EuclideanSpace.volume_ball_fin_three] at hvol
  calc
    ENNReal.ofReal (j * (Real.pi * 4 / 3) * r ^ 3) =
        ENNReal.ofReal j * (ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hj.le (by positivity)),
        ENNReal.ofReal_mul hj.le, ENNReal.ofReal_pow hr.1.le]
      ac_rfl
    _ ≤ _ := hvol
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
namespace kW
variable (F : kW.{u}) {a b q : ℝ} (hab : a < b)
  (hJ : Icc a b ⊆ F.vO) (hS : Disjoint F.lG (Ioc a b))
  (hq : 0 < q) {I : Set ℝ} (hI : I.OrdConnected)
  (htime : ∀ s ∈ I, a + s / q ∈ Icc a b) (U : Set (F.slice a).carrier)
noncomputable def lKS : rJ F (F.slice a) a q I U := by
  let S := F.am3 a b hab hJ hS
  have fUz (s : ℝ) (hs : s ∈ I) (hT : a + s / q ∈ F.lG) :
      a + s / q = a := by
    apply le_antisymm _ (htime s hs).1
    by_contra h
    exact Set.disjoint_left.mp hS hT ⟨lt_of_not_ge h, (htime s hs).2⟩
  refine {
    iO := hq
    aJd := hI
    afN := ?_
    forward := fun s hs => S.identify ⟨a + s / q, htime s hs⟩
    inverse := fun s hs => (S.identify ⟨a + s / q, htime s hs⟩).symm
    aa6 := fun s hs =>
      (S.identify ⟨a + s / q, htime s hs⟩).contMDiff.contMDiffOn
    yF := fun s hs =>
      (S.identify ⟨a + s / q, htime s hs⟩).symm.contMDiff.contMDiffOn
    tA := fun s hs x _ =>
      (S.identify ⟨a + s / q, htime s hs⟩).symm_apply_apply x
    z7 := fun s hs x _ =>
      (S.identify ⟨a + s / q, htime s hs⟩).apply_symm_apply x
    aNd := ?_
    bcA := ?_
    aVR := ?_
    aY5 := ?_
  }
  · rintro _ ⟨s, hs, rfl⟩
    exact hJ (htime s hs)
  · intro c d hcd hK hNo s hs t ht hs' ht' x _
    rw [F.clT c d a b hcd hK hNo hab hJ hS
      (a + s / q) (a + t / q) hs' ht' (htime s hs) (htime t ht)]
    exact congrArg (S.identify ⟨a + t / q, htime t ht⟩)
      ((S.identify ⟨a + s / q, htime s hs⟩).symm_apply_apply x)
  · intro s hs hT _ aXo
    obtain ⟨s', hs', hlt⟩ := aXo
    have lB : a + s' / q < a + s / q := by
      linarith [(div_lt_div_iff_of_pos_right hq).mpr hlt]
    rw [fUz s hs hT] at lB
    exact ((not_lt_of_ge (htime s' hs').1) lB).elim
  · intro s hs hT _ t ht ht' x _
    have aeP := ht'.2
    rw [fUz s hs hT] at aeP
    exact ((not_lt_of_ge (htime t ht).1) aeP).elim
  · intro s hs hT _ t ht ht' x _
    have aeP := ht'.2
    rw [fUz s hs hT] at aeP
    exact ((not_lt_of_ge (htime t ht).1) aeP).elim
theorem poj (hzero : (0 : ℝ) ∈ I) (x : (F.slice a).carrier) :
    HEq ((F.lKS hab hJ hS hq hI htime U).forward 0 hzero x) x := by
  exact (F.am3 a b hab hJ hS).poe
    ⟨a + 0 / q, htime 0 hzero⟩ (by simp) x
end kW
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem rJ.pon
    {F : kW.{u}} {C : l5.{u}}
    {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : rJ F C origin scale I U) (hU : IsPreconnected U)
    {aKV : ℝ} (bMx : aKV ∈ F.lG)
    [Nonempty (F.slice aKV).carrier] (s : ℝ) (hs : s ∈ I)
    (ht : origin + s / scale ∈ Ico (F.event aKV bMx).kQ aKV) :
    IsPreconnected ((fun x => ((F.event aKV bMx).abr
      ⟨origin + s / scale, ht⟩).symm (e.forward s hs x)) '' U) := by
  have hpre := ((F.event aKV bMx).abr
    ⟨origin + s / scale, ht⟩).symm.contMDiff.continuous
  exact hU.image _ (hpre.comp_continuousOn (e.aa6 s hs).continuousOn)
theorem amG.pqk
    {g₀ : k5} {K : agd} {P : aEX}
    {slice : ℝ → l5.{u}}
    {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
    (E : amG g₀ K P slice metric T)
    {U : Set (slice E.kQ).carrier} (hU : IsPreconnected U)
    (kO : ∀ i, Disjoint U
      (E.aaA.inverse '' (E.vP i).b9.lK))
    (b6K : ∃ x ∈ U, x ∉ interior E.acu) :
    U ⊆ (interior E.acu)ᶜ := by
  apply hU.wGk _ b6K
  rw [E.bm0]
  exact disjoint_iUnion_right.mpr kO
theorem rJ.wE4
    {F : kW.{u}} {origin scale : ℝ} {I : Set ℝ}
    {U : Set (F.slice origin).carrier}
    (e : rJ F (F.slice origin) origin scale I U)
    {aKV : ℝ} (bMx : aKV ∈ F.lG)
    [Nonempty (F.slice aKV).carrier]
    (z5 : ∀ h x, x ∈ U → HEq (e.forward 0 h x) x)
    {s0 : ℝ} (hs0 : s0 ∈ I)
    (apj : ∀ s (hs : s ∈ I), s0 ≤ s →
      ∀ ht : origin + s / scale ∈ Ico (F.event aKV bMx).kQ aKV,
      let V := (fun x => ((F.event aKV bMx).abr
        ⟨origin + s / scale, ht⟩).symm (e.forward s hs x)) '' U
      IsPreconnected V ∧
        (∀ i, Disjoint V ((F.event aKV bMx).aaA.inverse ''
          ((F.event aKV bMx).vP i).b9.lK)) ∧
        ∃ x ∈ V, x ∉ interior (F.event aKV bMx).acu) :
    dcM F e aKV := by
  refine Or.inr ⟨bMx, inferInstance, z5, s0, hs0, ?_⟩
  intro s hs aIB x hx ht
  obtain ⟨hconnected, kO, b6K⟩ := apj s hs aIB ht
  exact (F.event aKV bMx).pqk hconnected kO b6K
    (Set.mem_image_of_mem _ hx)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.rH
section Homothety
variable {n : ℕ} {M N : Type*}
  [Qc M] [Qe (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M] [T2Space M]
  [Qc N] [Qe (Qa ℝ (Fin n)) N]
  [Qh (𝓡 n) ∞ N] [T2Space N]
theorem ppj
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Diffeomorph (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hQ : 0 < Q)
    (hf : ame g h f Q) (D : aO g) (D' : aO h)
    (x : M) : D'.z6 (f x) = D.z6 x / Q ^ 2 := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 n) (f x)) := by
    unfold TangentSpace
    infer_instance
  let : FiniteDimensional ℝ (Qb (𝓡 n) x) := by
    unfold TangentSpace
    infer_instance
  let b := g.orthonormalBasis x
  let e := M13.cyQ g h f Q hQ hf x
  have heval (i j : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
      D'.e4 (f x) (e (b i)) (e (b j)) = D.e4 x (b i) (b j) / Q := by
    change M13.a9V D' (f x)
      ((Real.sqrt Q)⁻¹ • mfderiv (𝓡 n) (𝓡 n) f x (b i))
      ((Real.sqrt Q)⁻¹ • mfderiv (𝓡 n) (𝓡 n) f x (b j)) = _
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, M13.cGF]
    rw [M13.cGE g h f Q hQ hf D D', ← mul_assoc,
      M13.dND Q hQ.le, div_eq_mul_inv, mul_comm]
  have hn := M13.dkP (M13.a9V D' (f x))
    (h.orthonormalBasis (f x)) (b.map e)
  have hn0 := M13.dkP (M13.a9V D x)
    (g.orthonormalBasis x) b
  change D'.z6 (f x) = ∑ i, ∑ j, D'.e4 (f x) (e (b i)) (e (b j)) ^ 2 at hn
  change D.z6 x = ∑ i, ∑ j, D.e4 x (b i) (b j) ^ 2 at hn0
  simpa only [heval, div_pow, ← Finset.sum_div, ← hn0] using hn
end Homothety
section Scaling
variable {n : ℕ} {M : Type*}
  [Qc M] [Qe (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M] {g : RiemannianMetric n M}
theorem wHf (D : aO g) {Q : ℝ} (hQ : 0 < Q)
    (f : M → ℝ) (x : M) :
    (byK g D Q hQ).gradient f x = Q⁻¹ • D.gradient f x := by
  apply (g.akx x).injective
  ext v
  have h := (byK g D Q hQ).aha f x v
  change Q * g.inner x ((byK g D Q hQ).gradient f x) v =
    mvfderiv (𝓡 n) f x v at h
  simp only [map_smul, smul_apply, smul_eq_mul, D.aha]
  apply (mul_left_cancel₀ hQ.ne')
  rw [← mul_assoc, mul_inv_cancel₀ hQ.ne', one_mul]
  exact h
theorem wHg (D : aO g) {Q : ℝ} (hQ : 0 < Q)
    {f : M → ℝ} {x : M} (hf : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x) :
    (byK g D Q hQ).laplacian f x = Q⁻¹ * D.laplacian f x := by
  have oR : (byK g D Q hQ).gradient f =
      Q⁻¹ • D.gradient f := funext fun y => wHf D hQ f y
  rw [(byK g D Q hQ).eH5 hf,
    D.eH5 hf, oR]
  change LinearMap.trace ℝ (Qb (𝓡 n) x)
    (D.connection (Q⁻¹ • D.gradient f) x).toLinearMap = _
  rw [D.connection.isCovariantDerivativeOnUniv.smul_const Q⁻¹
    ((D.aH7 hf).mdifferentiableAt (by simp))]
  change LinearMap.trace ℝ (Qb (𝓡 n) x)
    (Q⁻¹ • (D.connection (D.gradient f) x).toLinearMap) = _
  exact (LinearMap.trace ℝ (Qb (𝓡 n) x)).map_smul Q⁻¹ _
theorem c2z {Q : ℝ} (hQ : 0 < Q) :
    ame g (aEY g Q hQ) (Diffeomorph.refl (𝓡 n) M ∞) Q := by
  intro x v w
  simp only [Diffeomorph.coe_refl, mfderiv_id]
  exact dpM g Q hQ x v w
theorem jN4 [T2Space M] (D : aO g)
    {Q : ℝ} (hQ : 0 < Q) (x : M)
    (hscalar : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ D.aF) :
    let DQ := byK g D Q hQ
    DQ.laplacian DQ.aF x + 2 * DQ.z6 x =
      (D.laplacian D.aF x + 2 * D.z6 x) / Q ^ 2 := by
  let DQ := byK g D Q hQ
  have hS : DQ.aF = fun y => Q⁻¹ * D.aF y := by
    funext y
    have h := M13.bgV g (aEY g Q hQ)
      (Diffeomorph.refl (𝓡 n) M ∞) Q hQ (c2z hQ) D DQ y
    simpa only [Diffeomorph.coe_refl, id_eq, div_eq_mul_inv, mul_comm] using h
  have hR : DQ.z6 x = D.z6 x / Q ^ 2 := by
    exact ppj g (aEY g Q hQ)
      (Diffeomorph.refl (𝓡 n) M ∞) Q hQ (c2z hQ) D DQ x
  change DQ.laplacian DQ.aF x + 2 * DQ.z6 x = _
  rw [hS, DQ.beZ, hR, wHg D hQ (hscalar x)]
  field_simp
end Scaling
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {J : Set ℝ}
lemma aO.zpg
    (D : aO g) (hD : D.adt) {k : ℕ}
    (T : r6 n M (k + 2)) (x : M)
    (v : Fin k → Qb (𝓡 n) x) :
    let b := g.orthonormalBasis x
    g.ak7 (D.aWq T) x v =
      D.aWq (g.ak7 T) x v +
        2 * ∑ i, ∑ j, D.e4 x (b i) (b j) *
          T x (Fin.cons (b i) (Fin.cons (b j) v)) := by
  let b := g.orthonormalBasis x
  have hu {m : ℕ} (w : Fin m → Qb (𝓡 n) x)
      (a c : Qb (𝓡 n) x) (i : Fin m) :
      Function.update (Fin.cons (α := fun _ => Qb (𝓡 n) x) a w) i.succ c =
        Fin.cons a (Function.update w i c) := by
    classical
    rw [← Fin.cons_update]
  have hexpand (a c : Qb (𝓡 n) x) :
      D.aWq T x (Fin.cons a (Fin.cons c v)) =
        (∑ j, D.e4 x a (b j) * T x (Fin.cons (b j) (Fin.cons c v))) +
        (∑ j, D.e4 x c (b j) * T x (Fin.cons a (Fin.cons (b j) v))) +
        ∑ l, ∑ j, D.e4 x (v l) (b j) *
          T x (Fin.cons a (Fin.cons c (Function.update v l (b j)))) := by
    simp only [aO.aWq, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, hu]
    dsimp only [b]
    ring
  have aCw : (∑ i, ∑ j, D.e4 x (b i) (b j) *
      T x (Fin.cons (b j) (Fin.cons (b i) v))) =
      ∑ i, ∑ j, D.e4 x (b i) (b j) * T x (Fin.cons (b i) (Fin.cons (b j) v)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [(hD.2.2.2.1 x (b j) (b i) (b i) (b j)).2.2.2]
  dsimp only
  change (∑ i, D.aWq T x (Fin.cons (b i) (Fin.cons (b i) v))) = _
  simp only [hexpand, Finset.sum_add_distrib]
  rw [aCw]
  have htail : (∑ i, ∑ l, ∑ j, D.e4 x (v l) (b j) *
      T x (Fin.cons (b i) (Fin.cons (b i) (Function.update v l (b j))))) =
      D.aWq (g.ak7 T) x v := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rfl
  rw [htail]
  ring
lemma bY.wmj
    (hC : ai0.{u}) (F : bY n M J)
    {T W : ℝ → r6 n M 6} {t : ℝ} (ht : t ∈ interior J)
    (hT : ∀ s, vX (T s))
    (hW : ∀ (y : M) (z : Fin 6 → Qb (𝓡 n) y),
      Qv (fun s => T s y z) (W t y z) t)
    (x : M) (a b c d : Qb (𝓡 n) x) :
    F.aIL (fun s => (F.metric s).ak7 (T s)) t x ![a, b, c, d] =
      (F.metric t).ak7 (F.aIL T t) x ![a, b, c, d] := by
  let D := F.connection t
  have hD := hC.acO n M (F.metric t) D
  have htime := (F.dQH ht x hT (hW x) ![a, b, c, d]).deriv
  have ab7 := D.tz8 (hT t) (hD.2.2.1 _ _ (hT t)) x a b c d
  have hact := D.zpg hD (T t) x ![a, b, c, d]
  have htrace : (F.metric t).ak7 (F.aIL T t) x ![a, b, c, d] =
      (F.metric t).ak7 (W t) x ![a, b, c, d] +
      (F.metric t).ak7 (D.aWq (T t)) x ![a, b, c, d] -
      (F.metric t).ak7 (D.agS (T t)) x ![a, b, c, d] := by
    simp only [RiemannianMetric.ak7, bY.aIL, (hW _ _).deriv,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rfl
  dsimp only at htime hact
  unfold bY.aIL
  rw [htime]
  change _ + D.aWq ((F.metric t).ak7 (T t)) x ![a, b, c, d] -
    D.agS ((F.metric t).ak7 (T t)) x ![a, b, c, d] = _
  rw [ab7]
  change _ = (F.metric t).ak7 (F.aIL T t) x ![a, b, c, d]
  rw [htrace]
  linarith only [hact]
end PoincareMT
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.ahq
theorem yKA
    {g₀ : k5} {K : agd} {P : aEX}
    {slice : ℝ → l5.{u}}
    {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
    (E : amG g₀ K P slice metric T) (i : Fin E.w6) :
    m7 (metric T) (E.caps i).carrier =
      m7 (E.ah7 i).metric
        (closure ((E.ah7 i).at6 ''
          g₀.metric.ball 0 (g₀.s9.radius + 4))) := by
  rw [← E.b6F i]
  exact l67
    (E.ah7 i).metric (metric T) (E.bJh i)
    (E.cJq i) (E.chj i) isClosed_closure.measurableSet
theorem yKk (g₀ : k5) :
    ∃ bMJ : ℝ, 0 < bMJ ∧ ∀ K : agd,
      ∃ d : ℝ, 0 < d ∧ d ≤ K.a2X ∧
        ∀ (P : aEX) (slice : ℝ → l5.{u})
          (metric : ∀ t, RiemannianMetric 3 (slice t).carrier) (T : ℝ)
          (E : amG g₀ K P slice metric T),
          P.delta T ≤ d → ∀ i : Fin E.w6,
            m7 (metric T) (E.caps i).carrier ≤
              ENNReal.ofReal (bMJ * (P.h T) ^ 3) := by
  obtain ⟨bMJ, ddO, hK⟩ := yKy.{u} g₀
  refine ⟨bMJ, ddO, ?_⟩
  intro K
  obtain ⟨d, hd, hdK, hbound⟩ := hK K
  refine ⟨d, hd, hdK, ?_⟩
  intro P slice metric T E hdelta i
  have h := hbound E.terminal E.ani (E.vP i) (E.ah7 i)
    (by simpa only [E.bTL i] using hdelta)
  rw [yKA E i]
  simpa only [E.chg i] using h
end PoincareMT.ahq
end
section
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
universe u
namespace PoincareMT.ahq
theorem yJx (F : kW.{u})
    {a b : ℝ} (hab : a ≤ b) (hJ : Icc a b ⊆ F.vO)
    (hno : Disjoint F.lG (Ioc a b)) :
    Nat.card (ConnectedComponents (F.slice b).carrier) =
      Nat.card (ConnectedComponents (F.slice a).carrier) := by
  rcases lt_or_eq_of_le hab with hab | rfl
  · let S := F.am3 a b hab hJ hno
    exact (S.identify ⟨b, hab.le, le_rfl⟩).toHomeomorph.mev.symm
  · rfl
theorem yJy
    {g0 : k5} {K : agd} {P : aEX}
    {slice : ℝ → l5.{u}}
    {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
    (E : amG g0 K P slice metric T) :
    Tendsto (fun t => Nat.card (ConnectedComponents (slice t).carrier))
      (𝓝[<] T) (𝓝 (Nat.card (ConnectedComponents (slice E.kQ).carrier))) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsLT E.ag9] with t ht
  exact (E.abr ⟨t, ht.1.le, ht.2⟩).toHomeomorph.mev
theorem yJz
    {P : aEX} {slice : ℝ → l5.{u}}
    {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
    (E : aTG P slice metric T) :
    Tendsto (fun t => Nat.card (ConnectedComponents (slice t).carrier))
      (𝓝[<] T) (𝓝 (Nat.card (ConnectedComponents (slice E.kQ).carrier))) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsLT E.ag9] with t ht
  exact (E.abr ⟨t, ht.1.le, ht.2⟩).toHomeomorph.mev
theorem yJA (F : kW.{u})
    (T : ℝ) (hT : T ∈ F.lG)
    (d6V : ∀ [Nonempty (F.slice T).carrier],
      (F.event T hT).w6 = 0 →
        ∃ x : (F.slice (F.event T hT).kQ).carrier,
          connectedComponent x ⊆ (F.event T hT).acuᶜ) :
    ∃ L : ℕ,
      Tendsto (fun t => Nat.card (ConnectedComponents (F.slice t).carrier))
        (𝓝[<] T) (𝓝 L) ∧
      Nat.card (ConnectedComponents (F.slice T).carrier) + f0R F T ≤
        L + cTW F T := by
  classical
  rcases isEmpty_or_nonempty (F.slice T).carrier with bSz | hNonempty
  · let := bSz
    let E := F.aPe T hT
    have hpre : E.kQ ∈ F.vO :=
      fUg F T hT ⟨le_rfl, E.ag9⟩
    let := meu F hpre
    let := E.dTK
    have hpos : 1 ≤ Nat.card (ConnectedComponents (F.slice E.kQ).carrier) :=
      Nat.succ_le_of_lt Nat.card_pos
    have hpost : Nat.card (ConnectedComponents (F.slice T).carrier) = 0 := by
      apply Nat.card_eq_zero.mpr
      refine Or.inl ⟨fun c => ?_⟩
      obtain ⟨y, _⟩ := ConnectedComponents.surjective_coe c
      exact isEmptyElim y
    refine ⟨_, yJz E, ?_⟩
    simpa [j0u F T hT, p6Y F T, hpost]
      using hpos
  · let := hNonempty
    let E := F.event T hT
    have hpre : E.kQ ∈ F.vO :=
      dpI F T hT ⟨le_rfl, E.ag9⟩
    let := meu F hpre
    have hcap : cTW F T = E.w6 := p6Z F T hT
    refine ⟨_, yJy E, ?_⟩
    by_cases hzero : E.w6 = 0
    · obtain ⟨x, hx⟩ := d6V hzero
      simpa [j0u F T hT, hcap, hzero] using
        yJB E hzero x hx
    · simpa [j0u F T hT, hcap, hzero] using yJC E
theorem yJD (F : kW.{u}) {b : ℝ}
    (hb : b ∈ F.vO)
    (d6V : ∀ (T : ℝ) (hT : T ∈ F.lG), T ∈ Icc 0 b →
      ∀ [Nonempty (F.slice T).carrier], (F.event T hT).w6 = 0 →
        ∃ x : (F.slice (F.event T hT).kQ).carrier,
          connectedComponent x ⊆ (F.event T hT).acuᶜ)
    (S : Finset ℝ) (hS : (S : Set ℝ) = F.lG ∩ Ioc 0 b) :
    Nat.card (ConnectedComponents (F.slice b).carrier) +
        ∑ T ∈ S, f0R F T ≤
      Nat.card (ConnectedComponents (F.slice 0).carrier) +
        ∑ T ∈ S, cTW F T := by
  have hmem (t : ℝ) : t ∈ S ↔ t ∈ F.lG ∩ Ioc 0 b := by
    change t ∈ (S : Set ℝ) ↔ _
    rw [hS]
  apply p60 S (F.ao7 hb)
    (fun t ht => ((hmem t).mp ht).2)
  · intro x hx y hy hxy hdisjoint
    have hno : Disjoint F.lG (Ioc x y) := by
      apply disjoint_left.mpr
      intro z hz hzxy
      exact disjoint_left.mp hdisjoint
        ((hmem z).mpr ⟨hz, hx.1.trans_lt hzxy.1, hzxy.2.trans hy.2⟩) hzxy
    have hJ : Icc x y ⊆ F.vO := fun t ht => gLj F hb
      ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
    exact (yJx F hxy hJ hno).le
  · intro T hTS
    have hT := (hmem T).mp hTS
    exact yJA F T hT.1
      (d6V T hT.1 ⟨hT.2.1.le, hT.2.2⟩)
theorem yJE (F : kW.{u}) {b : ℝ}
    (hb : b ∈ F.vO)
    (d6V : ∀ (T : ℝ) (hT : T ∈ F.lG), T ∈ Icc 0 b →
      ∀ [Nonempty (F.slice T).carrier], (F.event T hT).w6 = 0 →
        ∃ x : (F.slice (F.event T hT).kQ).carrier,
          connectedComponent x ⊆ (F.event T hT).acuᶜ)
    (S : Finset ℝ) (hS : (S : Set ℝ) = F.lG ∩ Ioc 0 b) :
    S.card ≤ Nat.card (ConnectedComponents (F.slice 0).carrier) +
      2 * ∑ T ∈ S, cTW F T := by
  have hcount : S.card ≤ (∑ T ∈ S, cTW F T) +
      ∑ T ∈ S, f0R F T := by
    calc
      S.card = ∑ _T ∈ S, (1 : ℕ) := by simp
      _ ≤ ∑ T ∈ S, (cTW F T + f0R F T) := by
        apply Finset.sum_le_sum
        intro T hT
        apply yJF F T
        have hTS : T ∈ (S : Set ℝ) := hT
        rw [hS] at hTS
        exact hTS.1
      _ = _ := Finset.sum_add_distrib
  have bqz := yJD F hb d6V S hS
  omega
end PoincareMT.ahq
end
section
open Set
open scoped ENNReal BigOperators
universe u
namespace PoincareMT.gLi
theorem yJ5
    (F : kW.{u}) (C : cBK F)
    (V : cbQ F C) (H : ℝ) (hH : 0 ≤ H) :
    ∃ n : ℕ, ∀ S : Finset ℝ,
      (↑S : Set ℝ) ⊆ {T ∈ F.lG ∩ Icc 0 H |
        ∃ hT : T ∈ F.lG,
          ∃ hN : Nonempty (F.slice T).carrier,
            letI := hN
            0 < (F.event T hT).w6} →
      S.card ≤ n := by
  obtain ⟨sigma, oO, jG⟩ := V.l83 H hH
  let w := Real.exp (-(6 * H)) * sigma
  have hw : 0 < w := mul_pos (Real.exp_pos _) oO
  obtain ⟨n, hn⟩ := exists_nat_ge
    ((m7 (F.metric 0) univ).toReal / w)
  refine ⟨n, ?_⟩
  intro S hS
  have hsum := yJ6 F C V sigma S (by
    intro T hTS
    obtain ⟨hTI, hT, hN, hcap⟩ := hS hTS
    let := hN
    exact ⟨hT, hN, (jG T hT hTI.2 hcap).1⟩)
  have hbound : (S.card : ℝ≥0∞) * ENNReal.ofReal w ≤
      m7 (F.metric 0) univ := by
    calc
      _ = ∑ _T ∈ S, ENNReal.ofReal w := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ T ∈ S, ENNReal.ofReal (Real.exp (-(6 * T))) *
          ENNReal.ofReal sigma := by
        apply Finset.sum_le_sum
        intro T hTS
        have hTH := (hS hTS).1.2.2
        have hexp : Real.exp (-(6 * H)) ≤ Real.exp (-(6 * T)) :=
          Real.exp_le_exp.mpr (by linarith)
        rw [show w = Real.exp (-(6 * H)) * sigma from rfl,
          ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hexp) le_rfl
      _ ≤ _ := hsum
  have hreal := ENNReal.toReal_mono V.l81 hbound
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hw.le] at hreal
  exact_mod_cast (((le_div_iff₀ hw).mpr hreal).trans hn)
theorem yJ7
    (F : kW.{u}) (C : cBK F)
    (V : cbQ F C) (H : ℝ) (hH : 0 ≤ H) :
    (F.lG ∩ Icc 0 H).Finite := by
  obtain ⟨yJ8, hcap⟩ := yJ5 F C V H hH
  obtain ⟨yJ9, hcomp⟩ := V.l84 H hH
  have yKa := Set.p6W _ yJ8 hcap
  have yKb := Set.p6W _ yJ9 hcomp
  apply (yKa.union yKb).subset
  intro T hTI
  rcases isEmpty_or_nonempty (F.slice T).carrier with bSz | hNonempty
  · exact Or.inr ⟨hTI, hTI.1, Or.inl bSz⟩
  · let := hNonempty
    by_cases hzero : (F.event T hTI.1).w6 = 0
    · exact Or.inr ⟨hTI, hTI.1, Or.inr ⟨hNonempty, hzero⟩⟩
    · exact Or.inl ⟨hTI, hTI.1, hNonempty, Nat.pos_of_ne_zero hzero⟩
end PoincareMT.gLi
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {m : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin (m + 1))) M] [Qh (𝓡 (m + 1)) ∞ M]
theorem tqR
    (g : RiemannianMetric (m + 1) M) (D : aO g) (hm : 0 < m)
    {e : Qa ℝ (Fin (m + 1)) → M}
    (θ : Qa ℝ (Fin (m + 1))) (hθ : ‖θ‖ = 1)
    {b t k : ℝ} (ht : t ∈ Ioo 0 b) (hk : 0 ≤ k)
    (hρ : Qy ℝ (g.zR e) (t • θ))
    (aLe : 0 < g.zR e (t • θ))
    (mD : ∀ u ∈ Ioo 0 b, ∀ v ∈ Ioo 0 b, u ≤ v →
      (v ^ m * g.zR e (v • θ)) * aI6 (k ^ 2) u ^ m ≤
        (u ^ m * g.zR e (u • θ)) * aI6 (k ^ 2) v ^ m)
    (B : Qg (Qa ℝ (Fin (m + 1))) M)
    (heB : EqOn e B B.source)
    (hB : Qk (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ B B.source)
    (hBi : Qk (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ B.symm B.target)
    (htB : t • θ ∈ B.source)
    (afr : ∀ᶠ y in 𝓝 (t • θ), ∀ v : Qa ℝ (Fin (m + 1)),
      g.inner (e y) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e y y)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e y v) = inner ℝ y v) :
    D.laplacian (fun y => ‖B.symm y‖) (e (t • θ)) ≤ (m : ℝ) / t + (m : ℝ) * k := by
  let ρ : ℝ → ℝ := fun s => g.zR e (s • θ)
  have hd : Qv ρ (fderiv ℝ (g.zR e) (t • θ) θ) t := by
    simpa using! hρ.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const θ)
  have hlog := tqS hm (sq_nonneg k) ht
    hd.differentiableAt aLe mD
  have hnorm : ‖t • θ‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg ht.1.le, hθ, mul_one]
  have hne : t • θ ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hnorm
    exact ht.1.ne' hnorm.symm
  rw [g.tqM D B heB hB hBi htB hne afr,
    hnorm, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
    map_smul, smul_eq_mul, mul_div_mul_left _ _ ht.1.ne', ← hd.deriv]
  calc
    (m : ℝ) / t + deriv ρ t / ρ t ≤
        (m : ℝ) * Real.cosh (Real.sqrt (k ^ 2) * t) / aI6 (k ^ 2) t := hlog
    _ ≤ (m : ℝ) / t + (m : ℝ) * k := by
      have h := mul_le_mul_of_nonneg_left (tqT hk ht.1)
        (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
      simpa only [← mul_div_assoc, mul_add, mul_one] using h
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace PoincareMT.aO
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
def hI5 (D : aO g) (x : M)
    (P : Qa ℝ (Fin n) ≃L[ℝ] Qb (𝓡 n) x)
    (v : Qb (𝓡 n) x) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap (P.symm.toLinearEquiv.conj (D.emY x v))
@[simp] theorem kUp (D : aO g) (x : M)
    (P : Qa ℝ (Fin n) ≃L[ℝ] Qb (𝓡 n) x)
    (v : Qb (𝓡 n) x) (u : Qa ℝ (Fin n)) :
    D.hI5 x P v u = P.symm (D.curvature x (P u) v v) := rfl
@[simp] theorem aeZ2 (D : aO g) (x : M)
    (P : Qa ℝ (Fin n) ≃L[ℝ] Qb (𝓡 n) x)
    (v : Qb (𝓡 n) x) :
    D.hI5 x P v (P.symm v) = 0 := by
  simp only [kUp, P.apply_symm_apply]
  change P.symm (D.emY x v v) = 0
  rw [D.tuZ, map_zero]
theorem oan (D : aO g) (x : M)
    (P : Qa ℝ (Fin n) ≃L[ℝ] Qb (𝓡 n) x)
    (v : Qb (𝓡 n) x) :
    LinearMap.trace ℝ (Qa ℝ (Fin n))
      (D.hI5 x P v).toLinearMap = D.e4 x v v := by
  change LinearMap.trace ℝ (Qa ℝ (Fin n))
    (P.symm.toLinearEquiv.conj (D.emY x v)) = _
  rw [LinearMap.trace_conj', D.tu0]
end PoincareMT.aO
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff
namespace PoincareMT
variable {E : Type*} [Qd E] [Qf ℝ E]
  [FiniteDimensional ℝ E]
theorem he9
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (hU : IsOpen U)
    (hB : Qn ℝ ∞ B U) (hinv : ∀ x ∈ U, (B x).IsInvertible)
    (hsymm : ∀ x ∈ U, ∀ u v, B x u v = B x v u)
    {x : E} (hx : x ∈ U) (v : E) :
    ∃ (V : Set (E × E)) (δ : ℝ) (Φ : (E × E) × ℝ → E × E),
      IsOpen V ∧ (x, v) ∈ V ∧ V ⊆ U ×ˢ univ ∧ 0 < δ ∧
      Qn ℝ ∞ Φ (V ×ˢ Ioo (-δ) δ) ∧
      (∀ z ∈ V, Φ (z, 0) = z) ∧
      (∀ z ∈ V, ∀ t ∈ Ioo (-δ) δ,
        (Φ (z, t)).1 ∈ U ∧
        Qv (fun s => Φ (z, s)) (aMY B (Φ (z, t))) t ∧
        B (Φ (z, t)).1 (Φ (z, t)).2 (Φ (z, t)).2 = B z.1 z.2 z.2) := by
  have aaL : Qn ℝ ∞ (aMY B) (U ×ˢ univ) := by
    intro z hz
    exact (eog
      ((hB z.1 hz.1).contDiffAt (hU.mem_nhds hz.1))
      (hinv z.1 hz.1)).contDiffWithinAt
  obtain ⟨V, δ, Φ, hV, hzV, hVU, hδ, hΦ, oC, hmaps, hderiv⟩ :=
    Poincare.ODE.aOT.dNi (hU.prod isOpen_univ) aaL
      (show (x, v) ∈ U ×ˢ univ from ⟨hx, mem_univ _⟩)
  refine ⟨V, δ, Φ, hV, hzV, hVU, hδ, hΦ, oC, ?_⟩
  intro z hz t ht
  refine ⟨(hmaps z hz t ht).1, hderiv z hz t ht, ?_⟩
  have zQ : ∀ s ∈ Ioo (-δ) δ,
      Qv (fun r => B (Φ (z, r)).1 (Φ (z, r)).2 (Φ (z, r)).2) 0 s := by
    intro s hs
    have hsU := (hmaps z hz s hs).1
    exact gn1
      ((hB _ hsU).contDiffAt (hU.mem_nhds hsU) |>.differentiableAt (by simp))
      (hinv _ hsU) (hsymm _ hsU)
      (hderiv z hz s hs).fst (hderiv z hz s hs).snd
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-δ) δ).isPreconnected
    (fun s hs => (zQ s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (zQ s hs).deriv) ht
    (show (0 : ℝ) ∈ Ioo (-δ) δ by constructor <;> linarith)
  simpa only [oC z hz] using hconst
end PoincareMT
namespace PoincareMT.RiemannianMetric
open scoped Manifold
theorem gn7
    {n : ℕ} {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (p : M) (v : Qa ℝ (Fin n)) :
    let E := Qa ℝ (Fin n)
    let c := extChartAt (𝓡 n) p
    let B := g.c7 c.symm
    ∃ (V : Set (E × E)) (δ : ℝ) (Φ : (E × E) × ℝ → E × E),
      IsOpen V ∧ (c p, v) ∈ V ∧ V ⊆ c.target ×ˢ univ ∧ 0 < δ ∧
      Qn ℝ ∞ Φ (V ×ˢ Ioo (-δ) δ) ∧
      (∀ z ∈ V, Φ (z, 0) = z) ∧
      (∀ z ∈ V, ∀ t ∈ Ioo (-δ) δ,
        (Φ (z, t)).1 ∈ c.target ∧
        Qv (fun s => Φ (z, s)) (aMY B (Φ (z, t))) t ∧
        B (Φ (z, t)).1 (Φ (z, t)).2 (Φ (z, t)).2 = B z.1 z.2 z.2) := by
  exact he9 (isOpen_extChartAt_target (I := 𝓡 n) p)
    (g.apf p) (fun x hx => g.aDh p hx)
    (fun x _ u w => g.symm _ _ _) (mem_extChartAt_target p) v
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Filter Bundle
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem kPl (D : aO g)
    {f : M → ℝ} (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (x : M) (z : Qb (𝓡 n) x) :
    (∑ i, D.j7 (fun y v => D.k8 f y (v 0) (v 1)) x
      ![g.orthonormalBasis x i, g.orthonormalBasis x i, z]) =
      mvfderiv (𝓡 n) (D.laplacian f) x z + D.e4 x (D.gradient f x) z := by
  have hterm (i) :
      D.j7 (fun y v => D.k8 f y (v 0) (v 1)) x
        ![g.orthonormalBasis x i, g.orthonormalBasis x i, z] =
      D.j7 (fun y v => D.k8 f y (v 0) (v 1)) x
        ![z, g.orthonormalBasis x i, g.orthonormalBasis x i] +
      D.jW x z (g.orthonormalBasis x i)
        (D.gradient f x) (g.orthonormalBasis x i) := by
    rw [D.nR4 hf]
    have h := D.gmd hf x
      (g.orthonormalBasis x i) z (g.orthonormalBasis x i)
    rw [← D.aha, g.symm] at h
    change _ = -D.jW x (g.orthonormalBasis x i) z
      (D.gradient f x) (g.orthonormalBasis x i) at h
    rw [D.awa, neg_neg] at h
    simpa only [add_comm] using (sub_eq_iff_eq_add).mp h
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, D.nR5 hf]
  congr 1
  unfold e4
  apply Finset.sum_congr rfl
  intro i _
  change g.inner x (D.curvature x z (g.orthonormalBasis x i) (g.orthonormalBasis x i))
    (D.gradient f x) = g.inner x
      (D.curvature x (D.gradient f x) (g.orthonormalBasis x i) (g.orthonormalBasis x i)) z
  simpa only [s1P, g.symm x z] using
    D.kIc x (g.orthonormalBasis x i) z (D.gradient f x)
theorem s1Q (D : aO g)
    {f : M → ℝ} (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (x : M) (z : Qb (𝓡 n) x) :
    let b := g.orthonormalBasis x
    let E := fun i => FiberBundle.extend (Qa ℝ (Fin n)) (b i)
    (∑ i, g.inner x
      (D.connection (D.aiR (E i) (D.gradient f)) x (b i) -
        D.connection (D.gradient f) x (D.connection (E i) x (b i))) z) =
      g.inner x (D.gradient (D.laplacian f) x) z + D.e4 x (D.gradient f x) z := by
  dsimp only
  rw [D.aha]
  simpa only [D.nR3 hf] using
    D.kPl hf x z
end PoincareMT.aO
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter Bundle
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.aO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
private def jkA
    {α : r6 n (Qa ℝ (Fin n)) 1}
    (hα : vX α) (x : Qa ℝ (Fin n)) :
    Qa ℝ (Fin n) →L[ℝ] ℝ :=
  ((MultilinearMap.ofSubsingleton ℝ (Qa ℝ (Fin n)) ℝ (0 : Fin 1)).symm
    (hα.1 x).choose).toContinuousLinearMap
private theorem kPN
    {α : r6 n (Qa ℝ (Fin n)) 1}
    (hα : vX α) (x v : Qa ℝ (Fin n)) :
    jkA hα x v = α x ![v] := by
  change (hα.1 x).choose (fun _ => v) = α x ![v]
  rw [← (hα.1 x).choose_spec]
  congr 1
  ext i
  fin_cases i
  rfl
def eJB (_D : aO g)
    {α : r6 n (Qa ℝ (Fin n)) 1}
    (hα : vX α) (x : Qa ℝ (Fin n)) :
    Qa ℝ (Fin n) :=
  (g.jd x).inverse (jkA hα x)
theorem n1H (D : aO g)
    {α : r6 n (Qa ℝ (Fin n)) 1}
    (hα : vX α) (x v : Qa ℝ (Fin n)) :
    g.inner x (D.eJB hα x) v = α x ![v] := by
  have h := congrArg (fun L : Qa ℝ (Fin n) →L[ℝ] ℝ => L v)
    ((g.akx x).self_apply_inverse (jkA hα x))
  exact h.trans (kPN hα x v)
theorem n1I (D : aO g)
    {α : r6 n (Qa ℝ (Fin n)) 1}
    (hα : vX α) :
    Qp ℝ ∞ (D.eJB hα) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hG := g.afL x
  have hginv : (g.jd x).IsInvertible := g.akx x
  have hinv := (hginv.contDiffAt_map_inverse (n := ∞)).comp x hG
  apply hinv.clm_apply
  apply contMDiffAt_iff_contDiffAt.mp
  apply PoincareMT.bkb
  intro v
  simp_rw [kPN]
  have hconst : Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (fun y => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) y
        (E := Qb (𝓡 n)) v) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have h := contMDiffOn_univ.mp
    (hα.2 Set.univ isOpen_univ (fun _ _ => v) (fun _ => hconst.contMDiffOn))
  have heq : (fun y => α y (fun _ => v)) = fun y => α y ![v] := by
    funext y
    congr 1
    ext i
    fin_cases i
    rfl
  rw [heq] at h
  exact h.contMDiffAt
theorem s4Q (D : aO g)
    {α : r6 n (Qa ℝ (Fin n)) 1}
    (hα : vX α) (x u v : Qa ℝ (Fin n)) :
    D.j7 α x ![u, v] =
      g.inner x (D.connection (D.eJB hα) x u) v := by
  let U := FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (show TangentSpace (𝓡 n) x from u)
  let V := FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (show TangentSpace (𝓡 n) x from v)
  let A := D.eJB hα
  have hA : Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun y => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) y
        (E := Qb (𝓡 n)) (A y)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr (D.n1I hα)
  have hV := FiberBundle.contMDiffAt_extend (k := ∞) (𝓡 n) (Qa ℝ (Fin n))
    (show TangentSpace (𝓡 n) x from v)
  have hd := D.mvfderiv_inner U ((hA x).mdifferentiableAt (by simp))
    (hV.mdifferentiableAt (by simp))
  have hfun : (fun y => g.inner y (A y) (V y)) = fun y => α y ![V y] := by
    funext y
    exact D.n1H hα y (V y)
  rw [hfun] at hd
  simp only [U, V, aiR, FiberBundle.extend_apply_self] at hd
  rw [D.n1H] at hd
  have ht := D.ceT hα (fun _ => V) x
    (fun _ => hV.mdifferentiableAt (by simp)) u
  have af9 (y : Qa ℝ (Fin n)) :
      (fun _ : Fin 1 => V y) = ![V y] := by
    ext i
    fin_cases i
    rfl
  simp only [af9, V, FiberBundle.extend_apply_self,
    Fin.sum_univ_one] at ht
  have s4R : (fun _ : Fin 1 => (show TangentSpace (𝓡 n) x from v)) =
      ![(show TangentSpace (𝓡 n) x from v)] := by
    ext i
    fin_cases i
    rfl
  rw [s4R] at ht
  simp only [Matrix.Fin.cons_vecCons] at ht
  have bCc : Function.update ![v] (0 : Fin 1) (D.connection V x u) =
      ![D.connection V x u] := by
    ext i
    fin_cases i
    simp
  rw [bCc] at ht
  rw [ht, hd]
  ring
theorem s4S (D : aO g)
    {α : r6 n (Qa ℝ (Fin n)) 1}
    (hα : vX α) (x : Qa ℝ (Fin n)) :
    LinearMap.trace ℝ (Qa ℝ (Fin n))
        (D.connection (D.eJB hα) x).toLinearMap =
      g.ak7 (D.j7 α) x ![] := by
  let : Bundle.RiemannianBundle
      (Qb (𝓡 n) : Qa ℝ (Fin n) → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change LinearMap.trace ℝ (Qb (𝓡 n) x)
    (D.connection (D.eJB hα) x).toLinearMap = _
  rw [LinearMap.trace_eq_sum_inner _ (g.orthonormalBasis x)]
  apply Finset.sum_congr rfl
  intro i _
  change g.inner x (g.orthonormalBasis x i)
    (D.connection (D.eJB hα) x (g.orthonormalBasis x i)) = _
  rw [g.symm]
  exact (D.s4Q hα x _ _).symm
theorem s4T (D : aO g)
    {α : r6 n (Qa ℝ (Fin n)) 1}
    (hα : vX α)
    (hc : Qi (fun x (v : Fin 1 → Qa ℝ (Fin n)) => α x v)) :
    Qi (D.eJB hα) := by
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro x hx
  by_contra hx'
  have hzero := image_eq_zero_of_notMem_tsupport hx'
  have b4T : jkA hα x = 0 := by
    ext v
    rw [kPN]
    exact congrFun hzero ![v]
  exact hx (by simp [eJB, b4T])
theorem s4U (D : aO g)
    {k : ℕ} {T : r6 n (Qa ℝ (Fin n)) k}
    {x : Qa ℝ (Fin n)}
    (hT : (fun y (v : Fin k → Qa ℝ (Fin n)) => T y v) =ᶠ[𝓝 x] fun _ => 0) :
    D.j7 T x = 0 := by
  funext v
  have hx : ∀ v, T x v = 0 := fun v => congrFun hT.eq_of_nhds v
  have hfun :
      (fun y => T y (fun i => FiberBundle.extend (Qa ℝ (Fin n))
        (v i.succ) y)) =ᶠ[𝓝 x] fun _ => 0 :=
    hT.mono fun y hy => congrFun hy _
  have hd : mvfderiv (𝓡 n)
      (fun y => T y (fun i => FiberBundle.extend (Qa ℝ (Fin n))
        (v i.succ) y)) x = mvfderiv (𝓡 n) (fun _ => (0 : ℝ)) x := by
    unfold mvfderiv
    rw [hfun.mfderiv_eq, mfderiv_const]
    simp
  unfold j7
  rw [hd, mvfderiv_const]
  simp [hx]
theorem n1e (D : aO g)
    {k : ℕ} {T : r6 n (Qa ℝ (Fin n)) k}
    (hc : Qi (fun x (v : Fin k → Qa ℝ (Fin n)) => T x v)) :
    Qi (fun x (v : Fin (k + 1) → Qa ℝ (Fin n)) =>
      D.j7 T x v) := by
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro x hx
  by_contra hx'
  exact hx (D.s4U
    (notMem_tsupport_iff_eventuallyEq.mp hx'))
theorem n1d (D : aO g)
    {F : r6 n (Qa ℝ (Fin n)) 3}
    {Z : r6 n (Qa ℝ (Fin n)) 2}
    (hF : vX F) (hZ : vX Z) :
    Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (g.aZr F (D.j7 Z)) := by
  have hα := D.n1J hF hZ
  have htrace := (D.a3P hα).ak7 (g := g)
  have hA := contMDiffOn_univ.mp
    (htrace.2 Set.univ isOpen_univ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i))
  have hB := D.eJy
    ((D.a3P hF).ak7 (g := g)) hZ
  convert hA.sub hB using 1
  funext x
  have hempty (v : Fin 0 → Qb (𝓡 n) x) :
      g.ak7 (D.j7 (g.b9q F Z)) x v =
      g.ak7 (D.j7 (g.b9q F Z)) x ![] :=
    congrArg _ (Subsingleton.elim _ _)
  rw [hempty]
  rw [D.n1K hF hZ]
  ring
theorem n1m (D : aO g)
    {F : r6 n (Qa ℝ (Fin n)) 3}
    {Z : r6 n (Qa ℝ (Fin n)) 2}
    (hF : vX F) (hZ : vX Z)
    (hc : Qi (fun x (v : Fin 2 → Qa ℝ (Fin n)) => Z x v)) :
    (∫ x, g.aHk (g.ak7 (D.j7 F)) Z x
      ∂g.e6) =
      -(∫ x, g.aZr F (D.j7 Z) x
        ∂g.e6) := by
  have hα := D.n1J hF hZ
  have hαc : Qi (fun x (v : Fin 1 → Qa ℝ (Fin n)) =>
      g.b9q F Z x v) := by
    apply HasCompactSupport.of_support_subset_isCompact hc
    intro x hx
    by_contra hx'
    have hz := image_eq_zero_of_notMem_tsupport hx'
    exact hx (by ext v; simp [RiemannianMetric.b9q, hz])
  have hdiv := D.n0q
    ((D.n1I hα).of_le (by simp))
    (D.s4T hα hαc)
  simp_rw [D.s4S,
    D.n1K hF hZ] at hdiv
  have hleft : Integrable
      (g.aHk (g.ak7 (D.j7 F)) Z)
      g.e6 := by
    apply (D.eJy
      ((D.a3P hF).ak7 (g := g)) hZ).continuous
        |>.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact hc
    intro x hx
    by_contra hx'
    exact hx (by simp [RiemannianMetric.aHk,
      image_eq_zero_of_notMem_tsupport hx'])
  have hright : Integrable
      (g.aZr F (D.j7 Z)) g.e6 := by
    apply (D.n1d hF hZ).continuous
      |>.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact
      (D.n1e hc)
    intro x hx
    by_contra hx'
    exact hx (by simp [RiemannianMetric.aZr,
      image_eq_zero_of_notMem_tsupport hx'])
  rw [integral_add hleft hright] at hdiv
  linarith
theorem s3M (D : aO g)
    {T Z : r6 n (Qa ℝ (Fin n)) 2}
    (hT : vX T) (hZ : vX Z)
    (hc : Qi (fun x (v : Fin 2 → Qa ℝ (Fin n)) => Z x v)) :
    (∫ x, g.aHk (D.agS T) Z x ∂g.e6) =
      -(∫ x, g.aZr (D.j7 T)
        (D.j7 Z) x ∂g.e6) :=
  D.n1m (D.a3P hT) hZ hc
end PoincareMT.aO
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma g7z (D : aO g)
    (x : M) (u v : Qb (𝓡 n) x) :
    D.jW x u v u v = D.oH x u v *
      (g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  by_cases acN : g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 = 0
  · rw [acN, mul_zero]
    by_cases hv : v = 0
    · subst v
      have h := D.bxr x (0 : ℝ) u u u 0
      simpa only [zero_smul, zero_mul] using h
    · have hvv : g.inner x v v ≠ 0 := ne_of_gt (g.pos x v hv)
      have hu : u = (g.inner x u v / g.inner x v v) • v := by
        apply sub_eq_zero.mp
        apply (inner_self_eq_zero (𝕜 := ℝ)).mp
        change g.inner x (u - (g.inner x u v / g.inner x v v) • v)
          (u - (g.inner x u v / g.inner x v v) • v) = 0
        simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, g.symm x v u]
        field_simp
        nlinarith [acN]
      rw [hu]
      rw [D.bnX, D.cec, mul_zero]
  · unfold oH
    exact (div_mul_cancel₀ _ acN).symm
lemma s0W
    (D : aO g) (x : M) {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ u v : Qb (𝓡 n) x, |D.oH x u v| ≤ K)
    (v u : Qb (𝓡 n) x) :
    g.cV x (D.curvature x u v v) ≤
      (K * g.cV x v ^ 2) * g.cV x u := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n)) (Qb (𝓡 n)) x
  let A := (D.emY x v).toContinuousLinearMap
  have hsymm : A.IsSymmetric := fun a b => D.kIc x v a b
  have afR (w : Qb (𝓡 n) x) :
      |inner ℝ (A w) w| ≤ (K * ‖v‖ ^ 2) * ‖w‖ ^ 2 := by
    have acN : 0 ≤ g.inner x w w * g.inner x v v - (g.inner x w v) ^ 2 := by
      have h := real_inner_mul_inner_self_le w v
      change g.inner x w v * g.inner x w v ≤ g.inner x w w * g.inner x v v at h
      nlinarith
    change |D.jW x w v w v| ≤ _
    rw [D.g7z, abs_mul, abs_of_nonneg acN]
    calc
      _ ≤ K * (g.inner x w w * g.inner x v v - (g.inner x w v) ^ 2) :=
        mul_le_mul_of_nonneg_right (hsec w v) acN
      _ ≤ K * (g.inner x w w * g.inner x v v) := by
        nlinarith [mul_nonneg hK (sq_nonneg (g.inner x w v))]
      _ = _ := by
        change K * (inner ℝ w w * inner ℝ v v) = _
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        ring
  have hnorm : ‖A‖ ≤ K * ‖v‖ ^ 2 := by
    rw [A.norm_eq_iSup_rayleighQuotient hsymm]
    apply ciSup_le
    intro w
    by_cases hw : w = 0
    · simp [hw, ContinuousLinearMap.rayleighQuotient]
      positivity
    · rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
      simp only [RCLike.re_to_real, abs_div, abs_of_nonneg (sq_nonneg ‖w‖)]
      exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hw))).mpr (afR w)
  have hn (w : Qb (𝓡 n) x) : g.cV x w = ‖w‖ := by
    change Real.sqrt (inner ℝ w w) = ‖w‖
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg w)]
  simp only [hn]
  exact (A.le_opNorm u).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg u))
lemma nPB (D : aO g) (x : M)
    (u v w z : Qb (𝓡 n) x) :
    3 * D.jW x u v z w =
      D.jW x u (v + w) z (v + w) -
        D.jW x u v z v - D.jW x u w z w -
      (D.jW x v (u + w) z (u + w) -
        D.jW x v u z u - D.jW x v w z w) := by
  have h := congrArg (fun y => g.inner x y z) (D.hi5₉₉ x u v w)
  simp only [map_add, add_apply, map_zero, zero_apply] at h
  change D.jW x u v z w + D.jW x v w z u +
    D.jW x w u z v = 0 at h
  rw [D.awa x w u z v] at h
  simp only [D.cki, D.b8Z]
  rw [D.awa x v u z w]
  linarith
lemma s0X (D : aO g) (x : M)
    {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ u v : Qb (𝓡 n) x, |D.oH x u v| ≤ K)
    (u v w z : Qb (𝓡 n) x)
    (hu : g.inner x u u = 1) (hv : g.inner x v v = 1)
    (hw : g.inner x w w = 1) (hz : g.inner x z z = 1) :
    |D.jW x u v w z| ≤ 4 * K := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hn (a : Qb (𝓡 n) x) : g.cV x a = ‖a‖ := by
    change Real.sqrt (inner ℝ a a) = ‖a‖
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg a)]
  have hunit (a : Qb (𝓡 n) x) (ha : g.inner x a a = 1) : ‖a‖ = 1 := by
    change inner ℝ a a = 1 at ha
    rw [real_inner_self_eq_norm_sq] at ha
    nlinarith [norm_nonneg a]
  have hu' := hunit u hu
  have hv' := hunit v hv
  have hw' := hunit w hw
  have hz' := hunit z hz
  have hrad (a b c : Qb (𝓡 n) x) (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) :
      |D.jW x a b c b| ≤ K * ‖b‖ ^ 2 := by
    have h := D.s0W x hK hsec b a
    simp only [hn, ha, mul_one] at h
    have hi := abs_real_inner_le_norm (D.curvature x a b b) c
    change |D.jW x a b c b| ≤ _ at hi
    simpa only [hc, mul_one] using hi.trans (mul_le_mul_of_nonneg_right h (norm_nonneg c))
  have hsum (a b c d : Qb (𝓡 n) x)
      (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) :
      |D.jW x a (b + d) c (b + d) -
        D.jW x a b c b - D.jW x a d c d| ≤ 6 * K := by
    have hbd : ‖b + d‖ ≤ 2 := by
      have h := norm_add_le b d
      rw [hb, hd] at h
      norm_num at h
      exact h
    have hsq : ‖b + d‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (b + d)]
    calc
      _ ≤ |D.jW x a (b + d) c (b + d)| +
          |D.jW x a b c b| + |D.jW x a d c d| :=
        (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ K * ‖b + d‖ ^ 2 + K * ‖b‖ ^ 2 + K * ‖d‖ ^ 2 :=
        add_le_add (add_le_add (hrad a (b + d) c ha hc) (hrad a b c ha hc))
          (hrad a d c ha hc)
      _ ≤ 6 * K := by rw [hb, hd]; nlinarith [mul_le_mul_of_nonneg_left hsq hK]
  have hp := congrArg abs (D.nPB x u v z w)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hp
  have hab := abs_sub
    (D.jW x u (v + z) w (v + z) -
      D.jW x u v w v - D.jW x u z w z)
    (D.jW x v (u + z) w (u + z) -
      D.jW x v u w u - D.jW x v z w z)
  rw [← hp] at hab
  have h1 := hsum u v w z hu' hv' hw' hz'
  have h2 := hsum v u w z hv' hu' hw' hz'
  linarith
lemma kO2 (D : aO g) (x : M)
    {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ u v : Qb (𝓡 n) x, |D.oH x u v| ≤ K) :
    D.iQ x ≤ 4 * (n : ℝ) ^ 2 * K := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have hb (i) : g.inner x (b i) (b i) = 1 := by
    change inner ℝ (b i) (b i) = 1
    rw [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow]
  have hterm (i j k l) : (D.jW x (b i) (b j) (b k) (b l)) ^ 2 ≤ (4 * K) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr
      (D.s0X x hK hsec _ _ _ _ (hb i) (hb j) (hb k) (hb l))
  have hdim : Module.finrank ℝ (Qb (𝓡 n) x) = n := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin n)), finrank_euclideanSpace]
    simp
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ i, ∑ j, ∑ k, ∑ l, (4 * K) ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hterm i j k l
    _ = (4 * (n : ℝ) ^ 2 * K) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, nsmul_eq_mul]
      ring
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.aO
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qe (Qa ℝ (Fin n)) M]
  [Qe (Qa ℝ (Fin n)) N]
  [Qh (𝓡 n) ∞ M] [Qh (𝓡 n) ∞ N]
  {g : RiemannianMetric n M} {h : RiemannianMetric n N}
theorem av9
    (D : aO g) (D' : aO h)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qk (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ u v : Qb (𝓡 n) y,
      g.inner y u v = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    {x : M} (hx : x ∈ U) :
    D.aF x = D'.aF (f x) := by
  let e : Qb (𝓡 n) x ≃ₗ[ℝ] Qb (𝓡 n) (f x) :=
    LinearEquiv.ofBijective (mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap
      (g.aXJ h x (fun a b => (d7 x hx a b).symm))
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let e' := e.isometryOfInner (fun a b => (d7 x hx a b).symm)
  rw [D'.e8P (f x)
    ((g.orthonormalBasis x).map e')]
  change (∑ i, ∑ j, D.jW x
      (g.orthonormalBasis x i) (g.orthonormalBasis x j)
      (g.orthonormalBasis x i) (g.orthonormalBasis x j)) =
    ∑ i, ∑ j, D'.jW (f x)
      (e (g.orthonormalBasis x i)) (e (g.orthonormalBasis x j))
      (e (g.orthonormalBasis x i)) (e (g.orthonormalBasis x j))
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact D.bdj D' hU hf d7 hx _ _ _ _
private theorem kIL {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ι → ι → ι → κ → κ → κ → κ → ℝ) :
    (∑ a, ∑ b, ∑ d, ∑ e, ∑ i, ∑ j, ∑ k, ∑ l, f a b d e i j k l) =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ a, ∑ b, ∑ d, ∑ e, f a b d e i j k l := by
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun a : (ι × ι) × (ι × ι) ↦
      fun i : (κ × κ) × (κ × κ) ↦
        f a.1.1 a.1.2 a.2.1 a.2.2 i.1.1 i.1.2 i.2.1 i.2.2))
private theorem emU {ι : Type*} [Fintype ι] {d : ℕ}
    (f : (Fin (d + 1) → ι) → ℝ) :
    (∑ p, f p) = ∑ a, ∑ q, f (Fin.cons a q) := by
  calc
    (∑ p, f p) = ∑ p : ι × (Fin d → ι), f (Fin.cons p.1 p.2) :=
      Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (d + 1) ↦ ι)).symm _ _
        (fun p ↦ congrArg f (Fin.cons_self_tail p).symm)
    _ = _ := Fintype.sum_prod_type _
private theorem kIM {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype ι] (b : Module.Basis ι ℝ E)
    (R : MultilinearMap ℝ (fun _ : Fin 4 ↦ E) ℝ) (v : Fin 4 → E) :
    R v = ∑ i, ∑ j, ∑ k, ∑ l,
      (b.repr (v 0) i * b.repr (v 1) j * b.repr (v 2) k * b.repr (v 3) l) *
        R ![b i, b j, b k, b l] := by
  classical
  conv_lhs => rw [show v = (fun a ↦ ∑ i, b.repr (v a) i • b i) by
    funext a; exact (b.sum_repr (v a)).symm]
  rw [R.map_sum]
  simp only [R.map_smul_univ, smul_eq_mul, emU, Fin.cons_zero,
    Fintype.sum_unique, Fin.prod_univ_succ, Fin.prod_univ_zero]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  simp only [Fin.cons_succ, mul_one]
  ring_nf
  congr 1
  apply congrArg R
  funext a
  fin_cases a <;> rfl
theorem e9l
    (D : aO g) (x : M) (hD : D.aaO x)
    {d : ℕ} (v : Fin d → Qb (𝓡 n) x)
    (A : Fin d → Fin d → ℝ) (hA : dMi d A) :
    0 ≤ ∑ a, ∑ b, ∑ c, ∑ e,
      A a b * A c e * D.jW x (v a) (v b) (v c) (v e) := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := (g.orthonormalBasis x).toBasis
  let U := fun a i ↦ b.repr (v a) i
  obtain ⟨R, hR⟩ := D.ene x
  let B := fun i j ↦ ∑ a, ∑ c, A a c * U a i * U c j
  have hB : dMi _ B := by
    intro i j
    dsimp only [B]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro a _
    rw [hA c a]
    ring
  have hexpand (a c e f) : D.jW x (v a) (v c) (v e) (v f) =
      ∑ i, ∑ j, ∑ k, ∑ l, (U a i * U c j * U e k * U f l) *
        D.jW x (b i) (b j) (b k) (b l) := by
    simpa [← hR, wX, U] using
      kIM b R ![v a, v c, v e, v f]
  have afR : (∑ a, ∑ c, ∑ e, ∑ f,
      A a c * A e f * D.jW x (v a) (v c) (v e) (v f)) =
      D.bVG x B := by
    simp only [hexpand, Finset.mul_sum]
    rw [kIL]
    unfold bVG
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    dsimp only [B]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro f _
    change _ = A a c * U a i * U c j * (A e f * U e k * U f l) *
      D.jW x (b i) (b j) (b k) (b l)
    ring
  rw [afR]
  exact hD B hB
theorem bOd
    (D : aO g) (D' : aO h)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qk (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ u v : Qb (𝓡 n) y,
      g.inner y u v = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    {x : M} (hx : x ∈ U) :
    D.aaO x ↔ D'.aaO (f x) := by
  let e : Qb (𝓡 n) x ≃ₗ[ℝ] Qb (𝓡 n) (f x) :=
    LinearEquiv.ofBijective (mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap
      (g.aXJ h x (fun a b => (d7 x hx a b).symm))
  have kq (a b c d : Qb (𝓡 n) x) :
      D.jW x a b c d =
        D'.jW (f x) (e a) (e b) (e c) (e d) :=
    D.bdj D' hU hf d7 hx a b c d
  constructor
  · intro hD A hA
    have hp := D.e9l x hD
      (fun i => e.symm (h.orthonormalBasis (f x) i)) A hA
    simpa only [kq, LinearEquiv.apply_symm_apply, bVG] using hp
  · intro hD' A hA
    have hp := D'.e9l (f x) hD'
      (fun i => e (g.orthonormalBasis x i)) A hA
    simpa only [← kq, bVG] using hp
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
theorem sCf
    {n : ℕ} {M N : Type*} [Qc M] [Qc N]
    [Qe (Qa ℝ (Fin n)) M]
    [Qe (Qa ℝ (Fin n)) N]
    [Qh (𝓡 n) ∞ M] [Qh (𝓡 n) ∞ N]
    {g : RiemannianMetric n M} {h : RiemannianMetric n N}
    (D : aO g) (D' : aO h)
    (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) {a : ℝ} (ha : 0 < a)
    (d7 : ∀ (x : M) (v w : Qb (𝓡 n) x),
      h.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
        (mfderiv (𝓡 n) (𝓡 n) e x w) = a * g.inner x v w)
    (x : M) (v w : Qb (𝓡 n) x) :
    D'.oH (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
      (mfderiv (𝓡 n) (𝓡 n) e x w) = a⁻¹ * D.oH x v w := by
  let G := ac3 g a ha
  let DS := asA g D a ha
  have hm : ∀ x ∈ (univ : Set M), ∀ v w : Qb (𝓡 n) x,
      G.inner x v w = h.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
        (mfderiv (𝓡 n) (𝓡 n) e x w) := fun x _ v w => (d7 x v w).symm
  have ht := DS.bdj D' isOpen_univ
    e.contMDiff.contMDiffOn hm (mem_univ x) v w v w
  calc
    D'.oH (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
        (mfderiv (𝓡 n) (𝓡 n) e x w) =
        DS.oH x v w := by
      unfold oH
      rw [← ht, ← hm x (mem_univ x) v v, ← hm x (mem_univ x) w w,
        ← hm x (mem_univ x) v w]
    _ = _ := cN6 g D a ha x v w
end PoincareMT.aO
theorem PoincareMT.aO.g6E
    {n : ℕ} {M N : Type*} [Qc M] [Qc N]
    [Qe (Qa ℝ (Fin n)) M]
    [Qe (Qa ℝ (Fin n)) N]
    [Qh (𝓡 n) ∞ M] [Qh (𝓡 n) ∞ N]
    {g : PoincareMT.RiemannianMetric n M} {h : PoincareMT.RiemannianMetric n N}
    (D : PoincareMT.aO g) (D' : PoincareMT.aO h)
    (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) {a : ℝ} (ha : 0 < a)
    (d7 : ∀ (x : M) (v w : Qb (𝓡 n) x),
      h.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
        (mfderiv (𝓡 n) (𝓡 n) e x w) = a * g.inner x v w)
    {K : M → ℝ}
    (hsec : ∀ x (v w : Qb (𝓡 n) x), -K x ≤ D.oH x v w) :
    ∀ y (v w : Qb (𝓡 n) y),
      -(a⁻¹ * K (e.symm y)) ≤ D'.oH y v w := by
  intro y v w
  obtain ⟨x, rfl⟩ := e.surjective y
  have hb := (PoincareMT.ac3 g a ha).aXJ
    h x (d7 x)
  obtain ⟨v', rfl⟩ := hb.2 v
  obtain ⟨w', rfl⟩ := hb.2 w
  change -(a⁻¹ * K (e.symm (e x))) ≤ D'.oH (e x)
    (mfderiv (𝓡 n) (𝓡 n) e x v') (mfderiv (𝓡 n) (𝓡 n) e x w')
  rw [e.symm_apply_apply, D.sCf D' e ha d7]
  have ht := mul_le_mul_of_nonneg_left (hsec x v' w') (inv_nonneg.mpr ha.le)
  simpa only [mul_neg] using ht
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
theorem sGh
    (P58 : bR3.{u}) :
    kJY.{u} := by
  intro M _ _ _ _ _ g hcompact η hη
  obtain ⟨ζ, hζ, hζη, cQ⟩ :=
    P58.d3k.gl4 g hcompact η hη
  refine ⟨ζ, hζ, hζη, ?_⟩
  intro γ hγ
  obtain ⟨D, hD⟩ := cQ γ hγ
  refine ⟨D, hD, dMF g γ D, ?_⟩
  exact (dMF g γ D).trans_lt hD
end PoincareMT
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
universe u
variable {n : ℕ} {M : Type u} [Qc M]
  [Qo M] [Qu M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem c67
    (D : aO g) {u v : M → ℝ}
    (hu : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hv : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ v)
    (hc : Qi u) :
    Integrable (fun x => u x * D.laplacian v x) g.e6 := by
  exact (hu.continuous.mul (D.bir hv)).integrable_of_hasCompactSupport
    hc.mul_right
theorem c66
    (D : aO g) {u v : M → ℝ}
    (hu : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hv : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ v)
    (hc : Qi u) :
    Integrable (fun x => g.inner x (D.gradient u x) (D.gradient v x)) g.e6 := by
  exact (D.bsj hu hv).integrable_of_hasCompactSupport
    (D.cXZ hc v)
theorem ocx [SigmaCompactSpace M]
    (D : aO g) {u v : M → ℝ}
    (hu : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hv : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ v)
    (hc : Qi u) :
    (∫ x, u x * D.laplacian v x ∂g.e6) =
      -(∫ x, g.inner x (D.gradient u x) (D.gradient v x) ∂g.e6) := by
  classical
  obtain ⟨s, w, hw, hwc, hws, hsum⟩ := ocy hu hc
  have hlocal (i : M) :
      (∫ x, w i x * D.laplacian v x ∂g.e6) =
        -(∫ x, g.inner x (D.gradient (w i) x) (D.gradient v x) ∂g.e6) :=
    D.kKR
      (chartAt (Qa ℝ (Fin n)) i).symm
      contMDiffOn_chart_symm contMDiffOn_chart (hw i) hv (hwc i) (hws i)
  have oR (x : M) : D.gradient u x = ∑ i ∈ s, D.gradient (w i) x := by
    rw [← funext hsum]
    exact D.jg2 s w x (fun i _ => (hw i x).mdifferentiableAt (by simp))
  calc
    _ = ∫ x, ∑ i ∈ s, w i x * D.laplacian v x ∂g.e6 := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        dsimp only
        rw [← Finset.sum_mul, hsum]
    _ = ∑ i ∈ s, ∫ x, w i x * D.laplacian v x ∂g.e6 :=
      integral_finsetSum s (fun i _ => D.c67 (hw i) hv (hwc i))
    _ = -(∑ i ∈ s, ∫ x, g.inner x (D.gradient (w i) x) (D.gradient v x)
        ∂g.e6) := by simp only [hlocal, Finset.sum_neg_distrib]
    _ = -(∫ x, ∑ i ∈ s, g.inner x (D.gradient (w i) x) (D.gradient v x)
        ∂g.e6) := by
      rw [integral_finsetSum s (fun i _ => D.c66 (hw i) hv (hwc i))]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        dsimp only
        rw [oR, map_sum, sum_apply]
theorem dkE [Qw M]
    (D : aO g) {u v : M → ℝ}
    (hu : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hv : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ v)
    (hc : Qi u) :
    (∫ x, u x * D.laplacian v x ∂g.e6) =
      -(∫ x, g.inner x (D.gradient u x) (D.gradient v x) ∂g.e6) := by
  obtain ⟨K⟩ := g.fbY
  let : SigmaCompactSpace M :=
    SigmaCompactSpace_iff_exists_compact_covering.mpr ⟨K, K.isCompact, K.iUnion_eq⟩
  exact D.ocx hu hv hc
theorem s1k [Qw M]
    (D : aO g) {u v : M → ℝ}
    (hu : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hv : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ v)
    (hcu : Qi u) (hcv : Qi v) :
    (∫ x, u x * D.laplacian v x ∂g.e6) =
      ∫ x, v x * D.laplacian u x ∂g.e6 := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  rw [D.dkE hu hv hcu,
    D.dkE hv hu hcv]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    change inner ℝ (D.gradient u x) (D.gradient v x) =
      inner ℝ (D.gradient v x) (D.gradient u x)
    rw [real_inner_comm])
theorem g7U [Qw M]
    (D : aO g) {u v : M → ℝ}
    (hu : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hv : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ v)
    (hcu : Qi u) :
    (∫ x, u x * D.laplacian v x ∂g.e6) =
      ∫ x, v x * D.laplacian u x ∂g.e6 := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨K⟩ := g.fbY
  let : SigmaCompactSpace M :=
    SigmaCompactSpace_iff_exists_compact_covering.mpr ⟨K, K.isCompact, K.iUnion_eq⟩
  obtain ⟨N, hN⟩ := K.exists_superset_of_isCompact hcu.isCompact
  obtain ⟨χ, bsI, awy, -⟩ := exists_contMDiffMap_zero_one_of_isClosed
    (n := ⊤) (𝓡 n) isOpen_interior.isClosed_compl
    (K.isCompact (N + 1)).isClosed
    (disjoint_compl_left_iff.mpr (K.subset_interior_succ (N + 1)))
  have hχc : Qi (χ : M → ℝ) := by
    apply HasCompactSupport.of_support_subset_isCompact (K.isCompact (N + 1 + 1))
    intro x hx
    by_contra hxK
    exact hx (bsI (fun hxI => hxK (interior_subset hxI)))
  have tyt (x : M) (hx : x ∈ tsupport u) :
      (fun y => χ y * v y) =ᶠ[𝓝 x] v := by
    filter_upwards [isOpen_interior.mem_nhds (K.subset_interior_succ N (hN hx))] with y hy
    rw [awy (interior_subset hy), Pi.one_apply, one_mul]
  have oR (x : M) (hx : x ∈ tsupport u) :
      D.gradient (fun y => χ y * v y) x = D.gradient v x := by
    unfold gradient
    rw [Poincare.aMc (tyt x hx)]
  rw [D.dkE hu hv hcu]
  calc
    _ = -(∫ x, g.inner x (D.gradient (fun y => χ y * v y) x) (D.gradient u x)
        ∂g.e6) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : x ∈ tsupport u
      · rw [oR x hx]
        change inner ℝ (D.gradient u x) (D.gradient v x) =
          inner ℝ (D.gradient v x) (D.gradient u x)
        exact real_inner_comm _ _
      · simp [D.bVB hx]
    _ = ∫ x, (χ x * v x) * D.laplacian u x ∂g.e6 :=
      (D.dkE (χ.contMDiff.mul hv) hu hχc.mul_right).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : x ∈ tsupport u
      · have hxK : x ∈ K (N + 1) := K.subset_succ N (hN hx)
        rw [awy hxK]
        simp
      · simp [D.dML hx]
theorem glM
    (D : aO g) {u v : M → ℝ} (hu : Qs u)
    (hv : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ v) (hcv : Qi v) :
    Integrable (fun x => u x * D.laplacian v x) g.e6 := by
  exact (hu.mul (D.bir hv)).integrable_of_hasCompactSupport
    (D.cGg hcv).mul_left
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {m k : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin (m+k))) M] [Qh (𝓡 (m+k)) ∞ M]
  {f : M → Fin k → ℝ} (hf : Qj (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) ∞ f)
  (U : Opens M) (hreg : ∀ x ∈ U,
    Surjective (mfderiv (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) f x)) (v : Fin k → ℝ)
local instance : Fact (Module.finrank ℝ (Qa ℝ (Fin (m+k))) = m+k) :=
  ⟨finrank_euclideanSpace_fin⟩
theorem sW6
    (g : RiemannianMetric (m+k) M) (a : ℝ) (ha : 0<a) :
    letI := ajb (m := m) hf U hreg v
    letI := akU (m := m) hf U hreg v
    aoz hf U hreg v (ac3 g a ha) =
      ac3 (aoz hf U hreg v g) a ha := by
  rfl
theorem sW7
    (g : RiemannianMetric (m+k) M) (a : ℝ) (ha : 0<a)
    (x y : afj f U v) :
    letI := ajb (m := m) hf U hreg v
    letI := akU (m := m) hf U hreg v
    (aoz hf U hreg v (ac3 g a ha)).edist x y =
      ENNReal.ofReal (Real.sqrt a) * (aoz hf U hreg v g).edist x y := by
  let := ajb (m := m) hf U hreg v
  let := akU (m := m) hf U hreg v
  rw [sW6]
  exact beT _ a ha x y
end PoincareMT.RiemannianMetric
theorem PoincareMT.RiemannianMetric.nMV
    {m k : ℕ} {M : Type*} [Qc M] [T3Space M]
    [Qe (Qa ℝ (Fin (m+k))) M]
    [Qh (𝓡 (m+k)) ∞ M]
    (g : PoincareMT.RiemannianMetric (m+k) M)
    {f : M → Fin k → ℝ} (hf : Qj (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) ∞ f)
    (U : TopologicalSpace.Opens M)
    (hreg : ∀ x ∈ U, Function.Surjective
      (mfderiv (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) f x))
    (v : Fin k → ℝ) {a : ℝ} (ha : 0<a) :
    let F := fun x => Real.sqrt a • f x
    let w := Real.sqrt a • v
    ∃ hF : Qj (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) ∞ F,
      ∃ bsm : ∀ x ∈ U, Function.Surjective
        (mfderiv (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) F x),
        letI : Fact (Module.finrank ℝ (Qa ℝ (Fin (m+k))) = m+k) :=
          ⟨finrank_euclideanSpace_fin⟩
        letI := ajb (m := m) hf U hreg v
        letI := akU (m := m) hf U hreg v
        letI := ajb (m := m) hF U bsm w
        letI := akU (m := m) hF U bsm w
        let a9L := PoincareMT.RiemannianMetric.aoz hf U hreg v g
        let bOa := PoincareMT.RiemannianMetric.aoz hF U bsm w
          (PoincareMT.ac3 g a ha)
        ∃ e : afj f U v ≃ₘ⟮𝓡 m,𝓡 m⟯ afj F U w,
          (∀ x, abe F U w (e x) = abe f U v x) ∧
          (∀ (x : afj f U v) (z z' : Qb (𝓡 m) x),
            bOa.inner (e x) (mfderiv (𝓡 m) (𝓡 m) e x z)
              (mfderiv (𝓡 m) (𝓡 m) e x z') = a * a9L.inner x z z') ∧
          (∀ x y, PoincareMT.RiemannianMetric.edist bOa (e x) (e y) =
            ENNReal.ofReal (Real.sqrt a) * a9L.edist x y) ∧
          (PoincareMT.mC g → f ⁻¹' {v} ⊆ U →
            PoincareMT.mC a9L ∧ PoincareMT.mC bOa) := by
  let F := fun x => Real.sqrt a • f x
  let w := Real.sqrt a • v
  have hs : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hF : Qj (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) ∞ F :=
    (show ContMDiff (𝓡 (m+k)) 𝓘(ℝ,ℝ) ∞ (fun _ : M => Real.sqrt a)
      from contMDiff_const).smul hf
  have bsm : ∀ x ∈ U, Surjective
      (mfderiv (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) F x) := by
    intro x hx
    exact sql ((hf x).mdifferentiableAt (by simp))
      (hreg x hx) hs
  refine ⟨hF,bsm,?_⟩
  let : Fact (Module.finrank ℝ (Qa ℝ (Fin (m+k))) = m+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m) hf U hreg v
  let := akU (m := m) hf U hreg v
  let := ajb (m := m) hF U bsm w
  let := akU (m := m) hF U bsm w
  let a9L := aoz hf U hreg v g
  let bOa := aoz hF U bsm w (ac3 g a ha)
  have abD (x : M) : F x = w ↔ f x = v := by
    constructor
    · intro he
      funext i
      apply mul_left_cancel₀ hs
      exact congrFun he i
    · intro he
      dsimp [F,w]
      rw [he]
  have he (x : M) : (x ∈ U ∧ f x=v) ↔ (x ∈ U ∧ F x=w) :=
    and_congr_right fun _ => (abD x).symm
  let e := eG4 (m := m) hf hF hreg bsm he
  refine ⟨e,fun _ => rfl,?_,?_,?_⟩
  · intro x z z'
    have hm := kHq hf hF hreg bsm he
      (ac3 g a ha) x z z'
    change bOa.inner (e x) (mfderiv (𝓡 m) (𝓡 m) e x z)
      (mfderiv (𝓡 m) (𝓡 m) e x z') = _
    exact hm.symm
  · intro x y
    calc
      _ = (aoz hf U hreg v (ac3 g a ha)).edist x y :=
        nNT hf hF hreg bsm he
          (ac3 g a ha) x y
      _ = _ := sW7 hf U hreg v g a ha x y
  · intro hc kL
    refine ⟨nX8 hf U hreg v g hc kL, ?_⟩
    apply nX8 hF U bsm w
      (ac3 g a ha) (cj3 g a ha hc)
    intro x hx
    exact kL ((abD x).mp hx)
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.q6
open Poincare.Riemannian.aVo
variable {E F : Type*}
  [Qd E] [Qf ℝ E]
  [Qd F] [Qf ℝ F]
theorem sPq
    {Γ : E → E →L[ℝ] F →L[ℝ] F}
    {G : E → F →L[ℝ] F →L[ℝ] ℝ} {Y Z : E → F} {O : Set E} {p : E}
    (hO : IsOpen O) (hp : p ∈ O)
    (hΓ : Qn ℝ ∞ Γ O) (hG : Qn ℝ ∞ G O)
    (hY : Qn ℝ ∞ Y O) (hZ : Qn ℝ ∞ Z O)
    (lV : ∀ x ∈ O, ∀ u : E, ∀ a b : F,
      fderiv ℝ (fun z => G z a b) x u =
        G x (Γ x u a) b + G x a (Γ x u b)) (u v : E) :
    fderiv ℝ (fun x => fderiv ℝ (fun z => G z (Y z) (Z z)) x u) p v =
      G p (awb Γ (fun x => awb Γ Y x u) p v) (Z p) +
      G p (awb Γ Y p u) (awb Γ Z p v) +
      G p (awb Γ Y p v) (awb Γ Z p u) +
      G p (Y p) (awb Γ (fun x => awb Γ Z x u) p v) := by
  have hΓp := hΓ.contDiffAt (hO.mem_nhds hp)
  have hGp := hG.contDiffAt (hO.mem_nhds hp)
  have hYp := hY.contDiffAt (hO.mem_nhds hp)
  have hZp := hZ.contDiffAt (hO.mem_nhds hp)
  have hDY := jh6 hΓp hYp u
  have hDZ := jh6 hΓp hZp u
  have heq : (fun x => fderiv ℝ (fun z => G z (Y z) (Z z)) x u) =ᶠ[𝓝 p]
      (fun x => G x (awb Γ Y x u) (Z x) +
        G x (Y x) (awb Γ Z x u)) := by
    filter_upwards [hO.mem_nhds hp] with x hx
    exact d3M
      ((hG.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp))
      ((hY.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp))
      ((hZ.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp))
      (lV x hx) u
  rw [heq.fderiv_eq, fderiv_fun_add
    (((hGp.clm_apply hDY).clm_apply hZp).differentiableAt (by simp))
    (((hGp.clm_apply hYp).clm_apply hDZ).differentiableAt (by simp))]
  simp only [add_apply]
  rw [d3M (hGp.differentiableAt (by simp))
    (hDY.differentiableAt (by simp)) (hZp.differentiableAt (by simp)) (lV p hp),
    d3M (hGp.differentiableAt (by simp))
      (hYp.differentiableAt (by simp)) (hDZ.differentiableAt (by simp)) (lV p hp)]
  ring
theorem nU1
    {Γ : E → E →L[ℝ] F →L[ℝ] F}
    {G : E → F →L[ℝ] F →L[ℝ] ℝ} {Y : E → F} {O : Set E} {p : E}
    (hO : IsOpen O) (hp : p ∈ O)
    (hΓ : Qn ℝ ∞ Γ O) (hG : Qn ℝ ∞ G O)
    (hY : Qn ℝ ∞ Y O)
    (lV : ∀ x ∈ O, ∀ u : E, ∀ a b : F,
      fderiv ℝ (fun z => G z a b) x u =
        G x (Γ x u a) b + G x a (Γ x u b))
    (hsymm : ∀ a b : F, G p a b = G p b a) (u : E) :
    fderiv ℝ (fun x => fderiv ℝ (fun z => G z (Y z) (Y z)) x u) p u =
      2 * G p (awb Γ (fun x => awb Γ Y x u) p u)
        (Y p) + 2 * G p (awb Γ Y p u) (awb Γ Y p u) := by
  rw [sPq hO hp hΓ hG hY hY lV]
  rw [hsymm (Y p)]
  ring
end PoincareMT.q6
end
end
section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace PoincareMT.q6
open Poincare.Analysis Poincare.Analysis.Elliptic
open Poincare.Analysis.Sobolev.Euclidean
open Poincare.Analysis.Sobolev.aOi
private theorem sO6 {n : ℕ} {f : Qa ℝ (Fin n) → ℝ}
    (hf : Qp ℝ ∞ f) (k : ℕ) {O : Set (Qa ℝ (Fin n))}
    (hO : IsOpen O) : bxC k f O := by
  intro x hx
  obtain ⟨eta, jh, eIB, -, a0o, -⟩ :=
    apg.bzR (isCompact_closedBall x 1)
      isOpen_univ (subset_univ _)
  let W := O ∩ Metric.ball x 1
  have hW : IsOpen W := hO.inter Metric.isOpen_ball
  refine ⟨W, hW, ⟨hx, Metric.mem_ball_self (by norm_num)⟩, inter_subset_left, ?_⟩
  have hreg := enY isOpen_univ (jh.mul hf)
    eIB.mul_right (subset_univ _) (by norm_num : (1 : ℝ≥0∞) ≤ 2) k
  apply (bu0 (by norm_num) hW (v := f) ?_).mp
    (hreg.mono_set (by norm_num) hW (subset_univ _))
  filter_upwards [ae_restrict_mem hW.measurableSet] with y hy
  change eta y * f y = f y
  rw [a0o y (Metric.ball_subset_closedBall hy.2), one_mul]
theorem sOq
    {n : ℕ} (hn : 0 < n)
    {O : Set (Qa ℝ (Fin n))} (hO : IsOpen O)
    (A : Qa ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f u : Qa ℝ (Fin n) → ℝ)
    (p : Fin n → Qa ℝ (Fin n) → ℝ)
    (hA : ∀ i j, Qn ℝ ∞ (fun x => A x i j) O)
    (hpos : ∀ x ∈ O, (A x).PosDef) (hf : Qn ℝ ∞ f O)
    (hu : ∀ K, Ql K → K ⊆ O → MemLp u 2 (volume.restrict K))
    (hp : ∀ i K, Ql K → K ⊆ O → MemLp (p i) 2 (volume.restrict K))
    (hpartial : ∀ i phi, Qp ℝ ∞ phi → Qi phi → tsupport phi ⊆ O →
      (∫ x in O, u x * fderiv ℝ phi x (EuclideanSpace.single i 1)) =
        -(∫ x in O, p i x * phi x))
    (heq : ∀ phi, Qp ℝ ∞ phi → Qi phi → tsupport phi ⊆ O →
      (∫ x in O, ∑ i, ∑ j, A x i j * p j x *
        fderiv ℝ phi x (EuclideanSpace.single i 1)) = ∫ x in O, f x * phi x) :
    ∃ U : Qa ℝ (Fin n) → ℝ,
      Qn ℝ ∞ U O ∧ U =ᵐ[volume.restrict O] u := by
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  apply Sobolev.g9h.kMf
  intro x hx k
  obtain ⟨V, hV, hxV, hVc, hVO, B, hBA, hBf⟩ :=
    gm9 hO (isCompact_singleton (x := x))
      (singleton_subset_iff.mpr hx) A f hA hpos hf
  have eIC : V ⊆ O := subset_closure.trans hVO
  have huV := (hu (closure V) hVc hVO).mono_measure
    (Measure.restrict_mono subset_closure le_rfl)
  have hpV (i : Fin n) := (hp i (closure V) hVc hVO).mono_measure
    (Measure.restrict_mono subset_closure le_rfl)
  have hwV (i : Fin n) : Sobolev.Weak.aaK i (p i) u V :=
    (show Sobolev.Weak.aaK i (p i) u O from hpartial i).restrict hV eIC
  have g9i : ∀ y ∈ V, (B.a y).PosDef := by
    intro y hy
    rw [hBA hy]
    exact hpos y (eIC hy)
  have dkm : Iteration.bBZ V (Iteration.b9e B.a p) B.c := by
    intro phi jw bKZ kMg
    have he := enZ eIC hBA (fun _ _ _ => rfl) heq
      phi jw bKZ kMg
    refine he.trans ?_
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hV.measurableSet] with y hy
    rw [hBf hy]
  have hreg := Iteration.nU6 k hV B.bxB g9i
    huV hpV hwV (sO6 B.d3A k hV) dkm
  obtain ⟨W, hW, hxW, hWV, huW⟩ := (hreg.b4F (by omega : k ≤ k + 2)) x
    (hxV (mem_singleton x))
  exact ⟨W, hW, hxW, hWV.trans eIC, huW⟩
end PoincareMT.q6
end
section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
theorem sQr (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qj (𝓡 2) (𝓡 n) 1 f)
    (q : RiemannianMetric 2 aZ) (F : aW → aZ)
    (hF : Qj (𝓡 2) (𝓡 2) 1 F)
    (hbound : ∀ (p : aZ) (v : Qb (𝓡 2) p),
      g.inner (f p) (mfderiv (𝓡 2) (𝓡 n) f p v) (mfderiv (𝓡 2) (𝓡 n) f p v) ≤
        q.inner p v v) (z : aW) :
    agl g (f ∘ F) z ≤ agl q F z := by
  have h (i : Fin 2) := hbound (F z)
    (mfderiv (𝓡 2) (𝓡 2) F z (EuclideanSpace.basisFun (Fin 2) ℝ i))
  unfold agl
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
  unfold xZ
  rw [mfderiv_comp z (hf.mdifferentiable (by simp) _) (hF.mdifferentiable (by simp) _)]
  change (1 / 2 : ℝ) *
      (g.inner (f (F z)) _ _ + g.inner (f (F z)) _ _) ≤
    (1 / 2 : ℝ) * (q.inner (F z) _ _ + q.inner (F z) _ _)
  exact mul_le_mul_of_nonneg_left (add_le_add (h 0) (h 1)) (by norm_num)
theorem sQs (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qj (𝓡 2) (𝓡 n) 1 f)
    (q : RiemannianMetric 2 aZ) (phi : aZ → aZ)
    (jw : Qj (𝓡 2) (𝓡 2) 1 phi)
    (hbound : ∀ (p : aZ) (v : Qb (𝓡 2) p),
      g.inner (f p) (mfderiv (𝓡 2) (𝓡 n) f p v) (mfderiv (𝓡 2) (𝓡 n) f p v) ≤
        q.inner p v v) :
    aOV g (f ∘ phi) ≤ aOV q phi := by
  apply integral_mono (eIi g (f ∘ phi) (hf.comp jw))
    (eIi q phi jw)
  intro z
  exact sQr g f hf q
    (phi ∘ aeJ) (jw.comp (bds.of_le (by simp)))
    hbound z
theorem sQt (f : aZ → M)
    (phi : aZ ≃ₜ aZ) :
    aFp (f ∘ phi) ↔ aFp f := by
  constructor
  · rintro ⟨hc, p, hp⟩
    have hf : Qs f := by
      simpa only [Function.comp_def, phi.apply_symm_apply] using hc.comp phi.symm.continuous
    refine ⟨hf, p, ?_⟩
    have h := hp.comp (ContinuousMap.Homotopic.refl
      (⟨phi.symm, phi.symm.continuous⟩ : ContinuousMap aZ aZ))
    convert h using 1 <;> ext x <;> simp
  · rintro ⟨hf, p, hp⟩
    refine ⟨hf.comp phi.continuous, p, ?_⟩
    exact hp.comp (ContinuousMap.Homotopic.refl
      (⟨phi, phi.continuous⟩ : ContinuousMap aZ aZ))
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev
open Poincare.Analysis.Sobolev.Weak
open Poincare.Analysis.Sobolev.aOi
open Poincare.Analysis.Elliptic.aXR
open Poincare.Analysis.Sobolev.bR5
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem nTv
    {Ω V W : Set E} (B : apg d Ω)
    (hV : IsOpen V) (hVc : Ql (closure V)) (hVΩ : closure V ⊆ Ω)
    (hW : IsOpen W) (hWc : Ql (closure W)) (hWV : closure W ⊆ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u f : E → ℝ} {p : Fin d → E → ℝ},
      MemLp u 2 volume → MemLp f 2 volume → (∀ i, MemLp (p i) 2 volume) →
      (∀ i, aaK i (p i) u univ) →
      (∀ j, MemLp (fun x => ∑ i : Fin d, B.a x i j * p i x) 2 volume) →
      (∀ φ : E → ℝ, Qp ℝ ∞ φ → Qi φ → tsupport φ ⊆ V →
        (∫ x in V, ∑ j : Fin d, (∑ i : Fin d, B.a x i j * p i x) *
          fderiv ℝ φ x (EuclideanSpace.single j 1)) = ∫ x in V, f x * φ x) →
      ∃ H : Fin d → Fin d → E → ℝ,
        (∀ i k, MemLp (H i k) 2 (volume.restrict W)) ∧
        (∀ i k, aaK k (H i k) (p i) W) ∧
        (∫ x in W, ∑ k : Fin d, ∑ i : Fin d, H i k x ^ 2) ≤
          C * ((∫ x in V, ∑ i : Fin d, p i x ^ 2) +
            (∫ x in V, u x ^ 2) + ∫ x in V, f x ^ 2) := by
  obtain ⟨η, hη, hηc, a1o, bbM, hηV, N, hN, hDη⟩ :=
    apg.jhJ hWc hV hWV
  obtain ⟨R, hR, hRV⟩ := hηc.isCompact.exists_cthickening_subset_open hV hηV
  let c : Fin d → ℝ := fun k => 2 * dkf B N hVc k / B.lam
  have hc (k : Fin d) : 0 ≤ c k :=
    div_nonneg (mul_nonneg (by norm_num)
      (jhK B hN hVc k)) B.cOD.le
  refine ⟨(d : ℝ) * ∑ k : Fin d, c k,
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun k _ => hc k), ?_⟩
  intro u f p hu hf hp hw hF heq
  let energy : ℝ := (∫ x in V, ∑ i : Fin d, p i x ^ 2) +
    (∫ x in V, u x ^ 2) + ∫ x in V, f x ^ 2
  have zQ : 0 ≤ energy := by
    dsimp [energy]
    positivity
  have hquot (k : Fin d) (h : ℝ) (hh : h ≠ 0) (hhR : |h| ≤ R) :
      (∫ x in W, ∑ i : Fin d, oI k h (p i) x ^ 2) ≤ c k * energy := by
    have hbound := nUk B hV hu hf hp hw
      hF heq hη hηc a1o hN hDη hV hVΩ hVc (Subset.rfl) hR
      (fun {h} hh => (Metric.cthickening_mono hh _).trans hRV)
      (fun x hx => bbM x (subset_closure hx)) hW.measurableSet k hh hhR
    rw [mul_comm (B.lam / 2)] at hbound
    have h' := (le_div_iff₀ (div_pos B.cOD (by norm_num : (0 : ℝ) < 2))).mpr hbound
    calc
      _ ≤ dkf B N hVc k * energy / (B.lam / 2) := h'
      _ = _ := by dsimp [c]; rw [div_div_eq_mul_div]; ring
  have hex (i k : Fin d) := kLM
    hW hWc hp hR hquot i k
  choose H hHm hHw kLN using hex
  have hbound (i k : Fin d) : (∫ x in W, H i k x ^ 2) ≤ c k * energy := by
    have hn := ENNReal.toReal_mono ENNReal.ofReal_ne_top (kLN i k)
    rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hn
    rw [← cYk (hHm i k),
      ← Real.sq_sqrt (mul_nonneg (hc k) zQ)]
    exact (sq_le_sq₀ ENNReal.toReal_nonneg (Real.sqrt_nonneg _)).mpr hn
  refine ⟨H, hHm, hHw, ?_⟩
  rw [integral_finsetSum _ (fun k _ =>
    integrable_finsetSum _ (fun i _ => (hHm i k).integrable_sq))]
  calc
    _ ≤ ∑ k : Fin d, ∑ _i : Fin d, c k * energy := by
      apply Finset.sum_le_sum
      intro k _
      rw [integral_finsetSum _ (fun i _ => (hHm i k).integrable_sq)]
      exact Finset.sum_le_sum fun i _ => hbound i k
    _ = _ := by simp [Finset.mul_sum, Finset.sum_mul, mul_assoc, energy]
theorem sLX
    {Ω O V W : Set E} (B : apg d Ω)
    (hO : IsOpen O) (hV : IsOpen V) (hVc : Ql (closure V))
    (hVO : closure V ⊆ O) (hVΩ : closure V ⊆ Ω)
    (hW : IsOpen W) (hWc : Ql (closure W)) (hWV : closure W ⊆ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u f : E → ℝ} {p : Fin d → E → ℝ},
      MemLp u 2 (volume.restrict O) → MemLp f 2 (volume.restrict V) →
      (∀ i, MemLp (p i) 2 (volume.restrict O)) →
      (∀ i, aaK i (p i) u O) →
      (∀ φ : E → ℝ, Qp ℝ ∞ φ → Qi φ → tsupport φ ⊆ V →
        (∫ x in V, ∑ j : Fin d, (∑ i : Fin d, B.a x i j * p i x) *
          fderiv ℝ φ x (EuclideanSpace.single j 1)) = ∫ x in V, f x * φ x) →
      ∃ H : Fin d → Fin d → E → ℝ,
        (∀ i k, MemLp (H i k) 2 (volume.restrict W)) ∧
        (∀ i k, aaK k (H i k) (p i) W) ∧
        (∫ x in W, ∑ k : Fin d, ∑ i : Fin d, H i k x ^ 2) ≤
          C * ((∫ x in V, ∑ i : Fin d, p i x ^ 2) +
            (∫ x in V, u x ^ 2) + ∫ x in V, f x ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := nTv B hV hVc hVΩ hW hWc hWV
  obtain ⟨χ, hχ, hχc, _, awy, hχO⟩ :=
    apg.bzR hVc hO hVO
  refine ⟨C, hC, ?_⟩
  intro u f p hu hf hp hw heq
  let u₀ : E → ℝ := fun x => χ x * u x
  let p₀ : Fin d → E → ℝ := fun i x => χ x * p i x +
    fderiv ℝ χ x (EuclideanSpace.single i 1) * u x
  let f₀ : E → ℝ := V.indicator f
  have huK (K : Set E) (_ : Ql K) (hKO : K ⊆ O) :
      MemLp u 2 (volume.restrict K) :=
    hu.mono_measure (Measure.restrict_mono hKO le_rfl)
  have hpK (i : Fin d) (K : Set E) (_ : Ql K) (hKO : K ⊆ O) :
      MemLp (p i) 2 (volume.restrict K) :=
    (hp i).mono_measure (Measure.restrict_mono hKO le_rfl)
  have hu₀ : MemLp u₀ 2 volume :=
    Poincare.Analysis.Elliptic.enO huK hχ.continuous hχc hχO
  have hp₀ (i : Fin d) : MemLp (p₀ i) 2 volume :=
    Poincare.Analysis.Elliptic.g8X i huK (hpK i) hχ hχc hχO
  have hw₀ (i : Fin d) : aaK i (p₀ i) u₀ univ :=
    Poincare.Analysis.Elliptic.g8Y i huK (hpK i) (hw i)
      hχ hχc hχO
  have fD6 (i : Fin d) : Qi (p₀ i) :=
    hχc.mul_right.add (hχc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)).mul_right
  have hf₀ : MemLp f₀ 2 volume :=
    (memLp_indicator_iff_restrict hV.measurableSet).mpr hf
  have hF (j : Fin d) : MemLp (fun x => ∑ i : Fin d, B.a x i j * p₀ i x) 2 volume :=
    memLp_finsetSum _ (fun i _ =>
      Poincare.Analysis.Elliptic.kLO
        (B.cYn i j) (hp₀ i) (fD6 i))
  have hident := Poincare.Analysis.Elliptic.kLP (u := u) (p := p) hV
    (fun x hx => awy x (subset_closure hx))
  have cyu : EqOn u₀ u V := hident.1
  have bHP (i : Fin d) : EqOn (p₀ i) (p i) V := hident.2 i
  have d3H (φ : E → ℝ) (hφ : Qp ℝ ∞ φ) (hφc : Qi φ)
      (hφV : tsupport φ ⊆ V) :
      (∫ x in V, ∑ j : Fin d, (∑ i : Fin d, B.a x i j * p₀ i x) *
        fderiv ℝ φ x (EuclideanSpace.single j 1)) = ∫ x in V, f₀ x * φ x := by
    calc
      _ = ∫ x in V, ∑ j : Fin d, (∑ i : Fin d, B.a x i j * p i x) *
          fderiv ℝ φ x (EuclideanSpace.single j 1) := by
        apply setIntegral_congr_fun hV.measurableSet
        intro x hx
        simp only [bHP _ hx]
      _ = ∫ x in V, f x * φ x := heq φ hφ hφc hφV
      _ = _ := by
        apply setIntegral_congr_fun hV.measurableSet
        intro x hx
        simp [f₀, hx]
  obtain ⟨H, hHm, hHw, hHb⟩ := hbound hu₀ hf₀ hp₀ hw₀ hF d3H
  refine ⟨H, hHm, ?_, ?_⟩
  · intro i k φ hφ hφc hφW
    calc
      _ = ∫ x in W, p₀ i x * fderiv ℝ φ x (EuclideanSpace.single k 1) := by
        apply setIntegral_congr_fun hW.measurableSet
        intro x hx
        simp only [bHP i (hWV (subset_closure hx))]
      _ = _ := hHw i k φ hφ hφc hφW
  · have aMk : (∫ x in V, ∑ i : Fin d, p₀ i x ^ 2) =
        ∫ x in V, ∑ i : Fin d, p i x ^ 2 := by
      apply setIntegral_congr_fun hV.measurableSet
      intro x hx
      simp only [bHP _ hx]
    have huint : (∫ x in V, u₀ x ^ 2) = ∫ x in V, u x ^ 2 := by
      apply setIntegral_congr_fun hV.measurableSet
      intro x hx
      simp only [cyu hx]
    have hfint : (∫ x in V, f₀ x ^ 2) = ∫ x in V, f x ^ 2 := by
      apply setIntegral_congr_fun hV.measurableSet
      intro x hx
      simp [f₀, hx]
    rwa [aMk, huint, hfint] at hHb
end PoincareMT.q6
end
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
universe u
variable {M : Type u} [Qc M] [Qo M] [Qu M]
  [Qe (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  [T3Space M]
theorem sEM
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] :
    Nonempty (sEI (M := M)) := by
  obtain ⟨g⟩ : Nonempty (RiemannianMetric 3 M) :=
    sEN (n := 3) (M := M)
  obtain ⟨D⟩ : Nonempty (aO g) := c7v g
  obtain ⟨B, _hB, kq⟩ := nQ1 D
  obtain ⟨r₀, hr₀, hball⟩ := sEO g
  let c := max (9 * B) ((1 / r₀) ^ 2) + 1
  have hc : 0 < c := by
    have h := le_max_right (9 * B) ((1 / r₀) ^ 2)
    dsimp [c]
    nlinarith [sq_nonneg (1 / r₀)]
  have hcB : 9 * B ≤ c := by
    have h := le_max_left (9 * B) ((1 / r₀) ^ 2)
    dsimp [c]
    linarith
  have jg : 1 ≤ Real.sqrt c * r₀ := by
    have hs : 1 / r₀ ≤ Real.sqrt c := by
      apply Real.le_sqrt_of_sq_le
      have h := le_max_right (9 * B) ((1 / r₀) ^ 2)
      dsimp [c]
      linarith
    exact (div_le_iff₀ hr₀).mp hs
  let g' := ac3 g c hc
  let D' := asA g D c hc
  suffices z4 : Nonempty (aPs (M := M)) by
    obtain ⟨data⟩ := z4
    exact ⟨{ data := data
             sEJ := nQ2 data.connection
               data.kJn }⟩
  refine ⟨aPs.mk g' D' (dj0 g') rfl
    (sEP D B kq c hc hcB)
    (sEQ g r₀ hr₀ hball c hc jg)
    (nQ3 g') ?_⟩
  · unfold kJm
    let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
      ⟨g'.toRiemannianMetric⟩
    let : Qx (Qa ℝ (Fin 3))
        (Qb (𝓡 3) : M → Type _) :=
      ⟨⟨g'.inner, g'.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
    exact complete_of_compact
end PoincareMT
end
section
open Set Filter PoincareMT
open scoped Topology ContDiff Manifold Bundle
set_option backward.isDefEq.respectTransparency false
namespace Poincare.Geometry.Riemannian.e9P.Gradient.Flow
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem sIn (D : aO g)
    {f : M → ℝ} {p : M} (hf : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ f p) :
    ContinuousAt (fun x => g.inner x (D.gradient f x) (D.gradient f x)) p := by
  have hG := D.aH7 hf
  have hi := ((g.contMDiff p).clm_bundle_apply hG).clm_bundle_apply hG
  exact (Bundle.contMDiffAt_totalSpace.mp hi).2.continuousAt
theorem jgW
    (D : aO g) (f : M → ℝ) (p : M) :
    D.gradient f p = 0 ↔ mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f p = 0 := by
  constructor
  · intro h
    ext v
    have hi := D.aha f p v
    change g.inner p (D.gradient f p) v = mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f p v at hi
    simpa [h] using hi.symm
  · intro h
    simp [aO.gradient, mvfderiv, h]
theorem nSr
    (D : aO g) (f : M → ℝ) (p : M) :
    g.inner p (D.gradient f p) (D.gradient f p) = 0 ↔
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f p = 0 := by
  rw [← jgW D f p]
  constructor
  · intro h
    by_contra hn
    exact (g.pos p _ hn).ne' h
  · intro h
    simp [h]
end Poincare.Geometry.Riemannian.e9P.Gradient.Flow
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface
theorem tay
    {E : Type*} [Qc E]
    (F : Qg (ℝ × ℝ) E) (ε : ℝ)
    (hsource : {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ ε} ⊆ F.source)
    {z : E} (hz : z ∈ F.target) :
    z ∈ F '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ ε} ↔
      0 ≤ (F.symm z).1 ∧ 0 ≤ (F.symm z).2 ∧ (F.symm z).1 + (F.symm z).2 ≤ ε := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa only [F.left_inv (hsource hq), mem_ofPred_eq] using hq
  · intro h
    exact ⟨F.symm z, h, F.right_inv hz⟩
theorem taz
    {E : Type*} [Qd E] [Qf ℝ E]
    (F : Qg (ℝ × ℝ) E) (ε : ℝ)
    (hsource : {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ ε} ⊆ F.source)
    {q : ℝ × ℝ} (hq₁ : 0 ≤ q.1) (hq₂ : 0 ≤ q.2) (hqs : q.1 + q.2 = ε) :
    ∀ᶠ z in 𝓝 (F q),
      z ∈ F '' {w : ℝ × ℝ | 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w.1 + w.2 ≤ ε} ↔
        (q.1 = 0 → 0 ≤ (F.symm z).1) ∧
        (q.2 = 0 → 0 ≤ (F.symm z).2) ∧ bva F ε z ≤ 0 := by
  have hq : q ∈ F.source := hsource ⟨hq₁, hq₂, hqs.le⟩
  have hc := F.continuousAt_symm (F.map_source hq)
  have hpos₁ : ∀ᶠ z in 𝓝 (F q), q.1 ≠ 0 → 0 < (F.symm z).1 := by
    by_cases h : q.1 = 0
    · exact Filter.Eventually.of_forall (fun _ hn => False.elim (hn h))
    · have hp : 0 < (F.symm (F q)).1 := by
        rw [F.left_inv hq]
        exact lt_of_le_of_ne hq₁ (Ne.symm h)
      exact (hc.fst.eventually (Ioi_mem_nhds hp)).mono (fun _ hz _ => hz)
  have hpos₂ : ∀ᶠ z in 𝓝 (F q), q.2 ≠ 0 → 0 < (F.symm z).2 := by
    by_cases h : q.2 = 0
    · exact Filter.Eventually.of_forall (fun _ hn => False.elim (hn h))
    · have hp : 0 < (F.symm (F q)).2 := by
        rw [F.left_inv hq]
        exact lt_of_le_of_ne hq₂ (Ne.symm h)
      exact (hc.snd.eventually (Ioi_mem_nhds hp)).mono (fun _ hz _ => hz)
  filter_upwards [F.open_target.mem_nhds (F.map_source hq), hpos₁, hpos₂] with z hz h₁ h₂
  rw [tay F ε hsource hz]
  unfold bva
  constructor
  · rintro ⟨ha, hb, hc⟩
    exact ⟨fun _ => ha, fun _ => hb, sub_nonpos.mpr hc⟩
  · rintro ⟨ha, hb, hc⟩
    refine ⟨?_, ?_, sub_nonpos.mp hc⟩
    · by_cases h : q.1 = 0
      · exact ha h
      · exact (h₁ h).le
    · by_cases h : q.2 = 0
      · exact hb h
      · exact (h₂ h).le
theorem taA
    {E : Type*} [Qd E] [Qf ℝ E]
    (F : Qg (ℝ × ℝ) E) (ε : ℝ)
    (hsource : {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ ε} ⊆ F.source)
    {q : ℝ × ℝ} (hq₁ : 0 < q.1) (hq₂ : 0 < q.2) (hqs : q.1 + q.2 = ε) :
    ∀ᶠ z in 𝓝 (F q),
      z ∈ F '' {w : ℝ × ℝ | 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w.1 + w.2 ≤ ε} ↔
        bva F ε z ≤ 0 := by
  simpa only [ne_of_gt hq₁, ne_of_gt hq₂, false_implies, true_and] using
    taz F ε hsource hq₁.le hq₂.le hqs
namespace aeO.aqm
variable {S : Type*} [Qc S] [T2Space S]
  [Qe (Qa ℝ (Fin 2)) S] [Qh (𝓡 2) ∞ S]
  {r : S → ℝ} {p : S} {P : aeO r p}
  {x : Bool × Bool → S} (B : aqm P x)
omit [T2Space S] in
theorem taB (i : Bool × Bool) :
    chartAt (Qa ℝ (Fin 2)) (x i) '' (B.face i).carrier =
      B.aC0 i ''
        {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ B.scale} := by
  rw [B.jlJ]
  apply subset_antisymm
  · rintro z ⟨y, ⟨w, hw, rfl⟩, rfl⟩
    have ht : w ∈ (chartAt (Qa ℝ (Fin 2)) (x i)).target := by
      obtain ⟨q, hq, rfl⟩ := hw
      exact B.fbt i ((B.aC0 i).map_source (B.crE i hq))
    simpa only [(chartAt (EuclideanSpace ℝ (Fin 2)) (x i)).right_inv ht] using hw
  · rintro z ⟨q, hq, rfl⟩
    have ht := B.fbt i ((B.aC0 i).map_source (B.crE i hq))
    exact ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩,
      (chartAt (Qa ℝ (Fin 2)) (x i)).right_inv ht⟩
omit [T2Space S] in
theorem taC (i : Bool × Bool) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ z in 𝓝 ((1 - t) • B.aC0 i (B.scale, 0) +
      t • B.aC0 i (0, B.scale)),
      z ∈ chartAt (Qa ℝ (Fin 2)) (x i) '' (B.face i).carrier ↔
        bva (B.aC0 i) B.scale z ≤ 0 := by
  rw [B.taB]
  have h := taA (B.aC0 i)
    B.scale (B.crE i) (q := ((1 - t) * B.scale, t * B.scale))
    (mul_pos (sub_pos.mpr ht.2) B.iO) (mul_pos ht.1 B.iO) (by ring)
  simpa only [B.fbs] using h
end aeO.aqm
end PoincareMT.Topology.Surface
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.aei
variable {E : Type*} [Qd E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {k : ℕ}
def evaluation (a : Fin k → E) : aei E k →L[ℝ] ℝ :=
  (show aei E k →ₗ[ℝ] ℝ from
    { toFun := fun T => T a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearMap
@[simp] lemma gqF (a : Fin k → E) (T : aei E k) :
    evaluation a T = T a := rfl
lemma kVR {H : Type*} [Qd H] [Qf ℝ H]
    {S : H → aei E k} {x : H}
    (hS : ∀ a, Qt ℝ ∞ (fun z => S z a) x) :
    Qt ℝ ∞ S x := by
  let C := components (E := E) k
  have hC : Qt ℝ ∞ (fun z => C (S z)) x := by
    apply (contDiffAt_piLp 2).2
    intro a
    exact hS _
  have hleft := C.leftInverse.toContinuousLinearMap.contDiff.contDiffAt.comp x hC
  change Qt ℝ ∞ (fun z => C.leftInverse (C (S z))) x at hleft
  have hker : C.ker = ⊥ := LinearMap.ker_eq_bot.mpr (kVP k)
  simpa only [LinearMap.leftInverse_apply_of_inj hker] using hleft
lemma gom {H : Type*} [Qd H] [Qf ℝ H]
    {S : H → aei E k} {x : H} (hS : Qy ℝ S x)
    (a : Fin k → E) (u : H) :
    fderiv ℝ (fun z => S z a) x u = (fderiv ℝ S x u) a := by
  exact congrArg (fun L => L u) ((evaluation a).hasFDerivAt.comp x hS.hasFDerivAt).fderiv
def fcq (A : E →L[ℝ] E) (i : Fin k) (T : aei E k) :
    aei E k :=
  toMultilinear.symm ((toMultilinear T).compLinearMap
    (Function.update (fun _ => LinearMap.id) i A.toLinearMap))
omit [FiniteDimensional ℝ E] in
@[simp] lemma kVS (A : E →L[ℝ] E) (i : Fin k)
    (T : aei E k) (a : Fin k → E) :
    fcq A i T a = T (Function.update a i (A (a i))) := by
  change T (fun j => Function.update (fun _ => LinearMap.id) i A.toLinearMap j (a j)) = _
  congr 1
  ext j
  by_cases h : j = i <;> simp [h, Function.update_of_ne]
def kVT (A : E →L[ℝ] E) : aei E k →L[ℝ] aei E k :=
  (show aei E k →ₗ[ℝ] aei E k from
    { toFun := fun T => -(∑ i, fcq A i T)
      map_add' := by
        intro T S
        apply aei.ext
        intro a
        change evaluation a (-(∑ i, fcq A i (T + S))) =
          evaluation a (-(∑ i, fcq A i T) + -(∑ i, fcq A i S))
        simp only [map_neg, map_sum, map_add, gqF, kVS,
          _root_.add_apply, Finset.sum_add_distrib, neg_add_rev]
        ring
      map_smul' := by
        intro c T
        apply aei.ext
        intro a
        change evaluation a (-(∑ i, fcq A i (c • T))) =
          evaluation a (c • -(∑ i, fcq A i T))
        simp only [map_neg, map_sum, map_smul, gqF, kVS,
          _root_.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        ring }).toContinuousLinearMap
@[simp] lemma eKZ (A : E →L[ℝ] E)
    (T : aei E k) (a : Fin k → E) :
    kVT A T a = -∑ i, T (Function.update a i (A (a i))) := by
  change evaluation a (-(∑ i, fcq A i T)) = _
  simp only [map_neg, map_sum, gqF, kVS]
end PoincareMT.aei
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
def c75 {k : ℕ} {T : r6 n M k}
    (hT : vX T) (p x : M) :
    aei (Qa ℝ (Fin n)) k :=
  aei.toMultilinear.symm ((hT.1 x).choose.compLinearMap
    (fun _ => ((trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) p).symmL ℝ x).toLinearMap))
@[simp] lemma cYG {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    (p x : M) (a : Fin k → Qa ℝ (Fin n)) :
    c75 hT p x a = bSb p T x a :=
  ((hT.1 x).choose_spec _).symm
lemma dx8 {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    (p : M) {z : Qa ℝ (Fin n)}
    (hz : z ∈ (extChartAt (𝓡 n) p).target) :
    Qt ℝ ∞
      (fun w => c75 hT p ((extChartAt (𝓡 n) p).symm w)) z := by
  apply aei.kVR
  intro a
  simp only [cYG]
  have hx : (extChartAt (𝓡 n) p).symm z ∈
      (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p).baseSet := by
    simpa using (extChartAt (𝓡 n) p).map_target hz
  have ht := hT.ceh
    (fun i => epo p (a i) hx)
  have hc := (contMDiffWithinAt_extChartAt_symm_range (I := 𝓡 n) (n := ∞) p hz).contMDiffAt
    (by simp)
  exact (ht.comp z hc).contDiffAt
def gqG (D : aO g) (p x : M) (k : ℕ) :
    Qa ℝ (Fin n) →L[ℝ]
      aei (Qa ℝ (Fin n)) k →L[ℝ]
        aei (Qa ℝ (Fin n)) k :=
  (show EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      aei (Qa ℝ (Fin n)) k →L[ℝ]
        aei (Qa ℝ (Fin n)) k from
    { toFun := fun u => aei.kVT (D.bZ4 p x u)
      map_add' := by
        intro u v
        apply ContinuousLinearMap.ext
        intro T
        apply aei.ext
        intro a
        simp only [add_apply, aei.eKZ,
          map_add]
        change -(∑ i, (aei.toMultilinear T)
          (Function.update a i (_ + _))) = _
        simp only [MultilinearMap.map_update_add, Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro c u
        apply ContinuousLinearMap.ext
        intro T
        apply aei.ext
        intro a
        simp only [smul_apply, aei.eKZ,
          map_smul, RingHom.id_apply]
        change -(∑ i, (aei.toMultilinear T)
          (Function.update a i (c • _))) = _
        simp only [MultilinearMap.map_update_smul, smul_eq_mul, ← Finset.mul_sum]
        ring
    }).toContinuousLinearMap
@[simp] lemma hOh
    (D : aO g) (p x : M) {k : ℕ}
    (u : Qa ℝ (Fin n)) (T : aei (Qa ℝ (Fin n)) k)
    (a : Fin k → Qa ℝ (Fin n)) :
    D.gqG p x k u T a =
      -∑ i, T (Function.update a i (D.bZ4 p x u (a i))) :=
  aei.eKZ _ _ _
theorem kVU (D : aO g)
    {k : ℕ} {T : r6 n M k} (hT : vX T)
    (p : M) {z : Qa ℝ (Fin n)}
    (hz : z ∈ (extChartAt (𝓡 n) p).target)
    (u : Qa ℝ (Fin n)) (a : Fin k → Qa ℝ (Fin n)) :
    Poincare.Riemannian.aVo.awb
      (fun w => D.gqG p ((extChartAt (𝓡 n) p).symm w) k)
      (fun w => c75 hT p ((extChartAt (𝓡 n) p).symm w)) z u a =
      bSb p (D.j7 T)
        ((extChartAt (𝓡 n) p).symm z) (Fin.cons u a) := by
  let e := extChartAt (𝓡 n) p
  have hx : e.symm z ∈ (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) p).baseSet := by
    simpa [e] using e.map_target hz
  have hf := (dx8 hT p hz).differentiableAt (by simp)
  rw [D.jjO hT p hx]
  rw [show extChartAt (𝓡 n) p ((extChartAt (𝓡 n) p).symm z) = z from e.right_inv hz]
  simp only [Poincare.Riemannian.aVo.awb,
    aei.add_apply, hOh,
    cYG, sub_eq_add_neg]
  congr 1
  simpa only [cYG] using (aei.gom hf a u).symm
theorem tAi (D : aO g)
    {k : ℕ} {T : r6 n M k} (hT : vX T)
    (p : M) {z : Qa ℝ (Fin n)}
    (hz : z ∈ (extChartAt (𝓡 n) p).target)
    (u v : Qa ℝ (Fin n)) (a : Fin k → Qa ℝ (Fin n)) :
    let Γ := fun w => D.gqG p
      ((extChartAt (𝓡 n) p).symm w) k
    let S := fun w => c75 hT p ((extChartAt (𝓡 n) p).symm w)
    Poincare.Riemannian.aVo.awb Γ
        (fun w => Poincare.Riemannian.aVo.awb Γ S w v) z u a -
      Poincare.Riemannian.aVo.awb Γ S z
        (D.bZ4 p ((extChartAt (𝓡 n) p).symm z) u v) a =
      bSb p (D.aaC T 2)
        ((extChartAt (𝓡 n) p).symm z) (Fin.cons u (Fin.cons v a)) := by
  let Γ := fun w => D.gqG p
    ((extChartAt (𝓡 n) p).symm w) k
  let S := fun w => c75 hT p ((extChartAt (𝓡 n) p).symm w)
  let B := fun w => Poincare.Riemannian.aVo.awb Γ S w v
  let e := extChartAt (𝓡 n) p
  have hDT := D.a3P hT
  have heq (b : Fin k → Qa ℝ (Fin n)) :
      (fun w => B w b) =ᶠ[𝓝 z]
        (fun w => bSb p (D.j7 T)
          (e.symm w) (Fin.cons v b)) := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds hz] with w hw
    exact D.kVU hT p hw v b
  have hB : Qt ℝ ∞ B z := by
    apply aei.kVR
    intro b
    have h := (aei.evaluation (Fin.cons v b)).contDiff.contDiffAt.comp z
      (dx8 hDT p hz)
    have h' : Qt ℝ ∞
        (fun w => bSb p (D.j7 T)
          (e.symm w) (Fin.cons v b)) z := by
      simpa only [Function.comp_def, aei.gqF,
        cYG] using h
    exact h'.congr_of_eventuallyEq (heq b)
  have hder : (fderiv ℝ B z u) a =
      fderiv ℝ (fun w => bSb p (D.j7 T)
        (e.symm w) (Fin.cons v a)) z u := by
    rw [← aei.gom (hB.differentiableAt (by simp))]
    exact congrArg (fun L => L u) ((heq a).fderiv_eq (𝕜 := ℝ))
  have hx : e.symm z ∈ (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) p).baseSet := by
    simpa [e] using e.map_target hz
  have hDD := D.jjO hDT p hx u (Fin.cons v a)
  rw [show extChartAt (𝓡 n) p (e.symm z) = z from e.right_inv hz] at hDD
  change Poincare.Riemannian.aVo.awb Γ B z u a - _ = _
  rw [Poincare.Riemannian.aVo.awb, aei.add_apply, hder]
  simp only [Γ, hOh]
  change _ + -(∑ i, B z (Function.update a i
    (D.bZ4 p (e.symm z) u (a i)))) - _ = _
  simp_rw [show ∀ b, B z b = bSb p
    (D.j7 T) (e.symm z) (Fin.cons v b) from
      fun b => D.kVU hT p hz v b]
  rw [D.kVU hT p hz]
  rw [Fin.sum_univ_succ] at hDD
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero] at hDD
  have bCc (i : Fin k) (w : Qa ℝ (Fin n)) :
      Function.update (Fin.cons v a : Fin (k + 1) → Qa ℝ (Fin n)) i.succ w =
        Fin.cons v (Function.update a i w) := by rw [Fin.cons_update]
  simp_rw [bCc] at hDD
  change _ = bSb p
    (D.j7 (D.j7 T)) (e.symm z)
      (Fin.cons u (Fin.cons v a))
  linarith [hDD]
end PoincareMT.aO
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma kV6 (p : M) {x : M}
    (hx : x ∈ (extChartAt (𝓡 n) p).source)
    (v w : Qa ℝ (Fin n)) :
    g.c7 (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p x) v w =
      g.inner x (aOj p v x) (aOj p w x) := by
  have hxc : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source := by simpa using hx
  have hs := TangentBundle.symmL_trivializationAt (I := 𝓡 n) hxc
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hs
  unfold RiemannianMetric.c7
  simp only [ContinuousLinearMap.bilinearComp_apply, aOj, hs]
  congr 2
  congr 1
  exact (extChartAt (𝓡 n) p).left_inv hx
theorem nYK (D : aO g) (p : M)
    {z : Qa ℝ (Fin n)} (hz : z ∈ (extChartAt (𝓡 n) p).target)
    (a v w : Qa ℝ (Fin n)) :
    fderiv ℝ (fun y => g.c7 (extChartAt (𝓡 n) p).symm y v w) z a =
      g.c7 (extChartAt (𝓡 n) p).symm z
        (D.bZ4 p ((extChartAt (𝓡 n) p).symm z) a v) w +
      g.c7 (extChartAt (𝓡 n) p).symm z v
        (D.bZ4 p ((extChartAt (𝓡 n) p).symm z) a w) := by
  let c := extChartAt (𝓡 n) p
  let x := c.symm z
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p
  have hx : x ∈ c.source := c.map_target hz
  have hxc : x ∈ e.baseSet := by simpa only [e, TangentBundle.trivializationAt_baseSet,
    c, extChartAt_source] using hx
  let V := aOj p v
  let W := aOj p w
  let f : M → ℝ := fun y => g.inner y (V y) (W y)
  have hV := epo p v hxc
  have hW := epo p w hxc
  have hf : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x := by
    have h := ((g.contMDiff x).clm_bundle_apply hV).clm_bundle_apply hW
    simpa [f, V, W] using (contMDiffAt_totalSpace.mp h).2
  have lV := D.mvfderiv_inner (aOj p a)
    (hV.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp))
  have hdiff := gme p hx
    (hf.mdifferentiableAt (by simp)) (aOj p a x)
  have jU : e.continuousLinearMapAt ℝ x (aOj p a x) = a :=
    e.continuousLinearMapAt_symmL hxc a
  change mvfderiv (𝓡 n) f x (aOj p a x) = _ at lV
  rw [hdiff, jU] at lV
  have heq : (f ∘ c.symm) =ᶠ[𝓝 z]
      (fun y => g.c7 c.symm y v w) := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds hz] with y hy
    have h := kV6 (g := g) p (c.map_target hy) v w
    change g.c7 c.symm (c (c.symm y)) v w = f (c.symm y) at h
    rw [c.right_inv hy] at h
    exact h.symm
  have hcenter : c x = z := c.right_inv hz
  rw [hcenter, heq.fderiv_eq] at lV
  rw [lV]
  have hv := D.goo p hxc a v
  have hw := D.goo p hxc a w
  have hlift (b : Qb (𝓡 n) x) :
      aOj p (e.continuousLinearMapAt ℝ x b) x = b :=
    e.symmL_continuousLinearMapAt hxc b
  have d7 (b d : Qa ℝ (Fin n)) :
      g.c7 c.symm z b d =
        g.inner x (aOj p b x) (aOj p d x) := by
    rw [← hcenter]
    exact kV6 (g := g) p hx b d
  change g.inner x (D.aiR (aOj p a) V x) (W x) +
      g.inner x (V x) (D.aiR (aOj p a) W x) =
    g.c7 c.symm z (D.bZ4 p x a v) w +
      g.c7 c.symm z v (D.bZ4 p x a w)
  rw [d7, d7, hv, hw]
  change _ = g.inner x
    (aOj p (e.continuousLinearMapAt ℝ x
      (D.aiR (aOj p a) V x)) x) (W x) +
    g.inner x (V x) (aOj p (e.continuousLinearMapAt ℝ x
      (D.aiR (aOj p a) W x)) x)
  rw [hlift, hlift]
def gqH (g : RiemannianMetric n M) (p : M)
    (z : Qa ℝ (Fin n)) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
  g.c7 (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p p + z)
lemma tAA (g : RiemannianMetric n M) (p : M) :
    Qn ℝ ∞ (gqH g p) (cZf p) := by
  exact (g.apf p).comp
    (contDiff_const.add contDiff_id).contDiffOn (fun _ hz => hz)
theorem tAB (D : aO g) (p : M)
    {z : Qa ℝ (Fin n)} (hz : z ∈ cZf p)
    (a v w : Qa ℝ (Fin n)) :
    fderiv ℝ (fun y => gqH g p y v w) z a =
      gqH g p z (D.cPH p z a v) w +
      gqH g p z v (D.cPH p z a w) := by
  let c := extChartAt (𝓡 n) p
  have hB := (g.apf p).contDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds hz)
  have hf := ((hB.clm_apply (contDiffAt_const (c := v))).clm_apply
    (contDiffAt_const (c := w))).differentiableAt (by simp)
  have hd := hf.hasFDerivAt.comp z ((hasFDerivAt_id z).const_add (c p))
  have heq : fderiv ℝ (fun y => g.c7 c.symm (c p + y) v w) z =
      fderiv ℝ (fun y => g.c7 c.symm y v w) (c p + z) := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hd.fderiv
  change fderiv ℝ (fun y => g.c7 c.symm (c p + y) v w) z a = _
  rw [heq]
  exact D.nYK p hz a v w
lemma odv (g : RiemannianMetric n M) (p : M)
    (Y Z : Qa ℝ (Fin n) → Qa ℝ (Fin n))
    {x : M} (hx : x ∈ (extChartAt (𝓡 n) p).source) :
    gqH g p (extChartAt (𝓡 n) p x - extChartAt (𝓡 n) p p)
        (Y (extChartAt (𝓡 n) p x - extChartAt (𝓡 n) p p))
        (Z (extChartAt (𝓡 n) p x - extChartAt (𝓡 n) p p)) =
      g.inner x (aVB p Y x) (aVB p Z x) := by
  unfold gqH aVB
  rw [show extChartAt (𝓡 n) p p +
    (extChartAt (𝓡 n) p x - extChartAt (𝓡 n) p p) = extChartAt (𝓡 n) p x by abel]
  exact kV6 p hx _ _
theorem tAx (D : aO g) (p : M)
    {r : ℝ} (hr : Metric.ball (0 : Qa ℝ (Fin n)) r ⊆ cZf p)
    (Y Z : Qa ℝ (Fin n) → Qa ℝ (Fin n))
    (hY : ∀ u ∈ Metric.ball 0 r, ∀ t ∈ Icc (-1 : ℝ) 1,
      Qv (fun s : ℝ => Y (s • u))
        (-(D.cPH p (t • u) u (Y (t • u)))) t)
    (hZ : ∀ u ∈ Metric.ball 0 r, ∀ t ∈ Icc (-1 : ℝ) 1,
      Qv (fun s : ℝ => Z (s • u))
        (-(D.cPH p (t • u) u (Z (t • u)))) t)
    {x : M} (hx : x ∈ (extChartAt (𝓡 n) p).source)
    (hxr : extChartAt (𝓡 n) p x - extChartAt (𝓡 n) p p ∈ Metric.ball 0 r) :
    g.inner x (aVB p Y x) (aVB p Z x) =
      g.inner p (aVB p Y p) (aVB p Z p) := by
  let u := extChartAt (𝓡 n) p x - extChartAt (𝓡 n) p p
  have ahG (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      t • u ∈ cZf p := by
    apply hr
    rw [Metric.mem_ball, dist_zero_right] at hxr ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg u) ht.2).trans_lt hxr
  have ht (t : ℝ) (h : t ∈ Icc (0 : ℝ) 1) : t ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [h.1], h.2⟩
  have h := Poincare.Riemannian.aVo.tAv
    (joB p)
    ((tAA g p).differentiableOn (by simp))
    (fun z hz a v w => D.tAB p hz a v w) u ahG Y Z
    (fun t h => hY u hxr t (ht t h)) (fun t h => hZ u hxr t (ht t h))
  rw [odv g p Y Z hx] at h
  have hzero := odv g p Y Z (mem_extChartAt_source p)
  simp only [sub_self] at hzero
  exact h.trans hzero
end PoincareMT.aO
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Bundle Set
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {F : ald n X time I}
  {S : ∀ t : ℝ, aFQ F t}
private theorem zr2
    (D : arj F S) (V : as6 F)
    (p : F.Point) {t : ℝ} (ht : F.rW p = t) (w : F.Horizontal p) :
    aUw D V p w =
      (S t).aoE ⟨p, ht⟩
        ((D.at1 t).connection (bqK S t V) ⟨p, ht⟩
          (((S t).aoE ⟨p, ht⟩).symm w)) := by
  subst t
  rfl
theorem ql9
    (D : arj F S) (V W : as6 F) (t : ℝ) :
    bqK S t (fun p => aUw D W p (V p)) =
      fun x => (D.at1 t).connection (bqK S t W) x
        (bqK S t V x) := by
  funext x
  change ((S t).aoE x).symm
    (aUw D W x.val (V x.val)) = _
  rw [zr2 D W x.val x.property]
  exact (S t).aoE x |>.symm_apply_apply _
theorem zr3
    (bvI : ao8.{u} n)
    (D : arj F S)
    {U : Set F.Point} (hU : IsOpen U) {V W Y Z : as6 F}
    (hV : aBV F V U)
    (hW : aBV F W U)
    (hZ : aBV F Z U)
    {p : F.Point} (hp : p ∈ U) :
    byg D p (V p) (W p) (Y p) (Z p) =
      F.q8.inner p
        (aUw D
            (fun q => aUw D Z q (W q)) p (V p) -
          aUw D
            (fun q => aUw D Z q (V q)) p (W p) -
          aUw D Z p
            (aUw D W p (V p) -
              aUw D V p (W p))) (Y p) := by
  let t := F.rW p
  let : Qe (Qa ℝ (Fin n)) (S t).Point := (S t).chartedSpace
  let x := aOx S p
  let j := (S t).aoE x
  have hv := mn5 (S := S) hU hV t
  have hw := mn5 (S := S) hU hW t
  have hz := mn5 (S := S) hU hZ t
  have hopen : IsOpen ((Subtype.val : (S t).Point → F.Point) ⁻¹' U) :=
    hU.preimage (S t).aBh.continuous
  have hxp : x ∈ (Subtype.val : (S t).Point → F.Point) ⁻¹' U := hp
  have kq := (bvI.gxk (S t).Point (S t).abN
    (D.at1 t)).2.2.2.2 _ hopen _ _ _ hv hw hz x hxp
  have htors := (D.at1 t).cqV
    ((hv.contMDiffAt (hopen.mem_nhds hxp)).mdifferentiableAt (by simp))
    ((hw.contMDiffAt (hopen.mem_nhds hxp)).mdifferentiableAt (by simp))
  change (S t).abN.inner x
      ((D.at1 t).curvature x
        (bqK S t V x) (bqK S t W x)
        (bqK S t Z x)) (j.symm (Y p)) = _
  rw [← kq, aO.abO, ← htors, (S t).ahN]
  have hd (A : as6 F) (a : F.Horizontal p) :
      aUw D A p a =
        j ((D.at1 t).connection (bqK S t A) x
          (j.symm a)) := rfl
  rw [hd, hd, hd, hd, hd]
  rw [ql9 D W Z t,
    ql9 D V Z t]
  simp only [j, map_sub, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  rfl
theorem zrU
    (bvI : ao8.{u} n)
    (v8 : ao8.{0} n)
    (D : arj F S) {T : a83}
    (cover : b08 F T) :
    cC5 F (k := 4)
      (fun p v => byg D p (v 0) (v 1) (v 2) (v 3)) := by
  constructor
  · intro p
    let t := F.rW p
    let : Qe (Qa ℝ (Fin n)) (S t).Point := (S t).chartedSpace
    let x := aOx S p
    obtain ⟨A, hA⟩ := (bvI.gxk (S t).Point (S t).abN
      (D.at1 t)).1.1 x
    refine ⟨A.compLinearMap (fun _ => ((S t).aoE x).symm.toLinearMap), ?_⟩
    exact fun v => hA (fun i => ((S t).aoE x).symm (v i))
  · intro U hU V hV
    have hd {W Z : as6 F}
        (hW : aBV F W U)
        (hZ : aBV F Z U) :=
      qlS v8 D cover hU hW hZ
    have hR := ((hd (hV 0) (hd (hV 1) (hV 3))).sub_section
      (hd (hV 1) (hd (hV 0) (hV 3)))).sub_section
      (hd ((hd (hV 0) (hV 1)).sub_section (hd (hV 1) (hV 0))) (hV 3))
    intro p hp
    have h := (contMDiffAt_totalSpace.mp
      ((F.q8.contMDiff p).clm_bundle_apply₂
        (F₃ := ℝ) (E₃ := Bundle.Trivial F.Point ℝ)
        (hR.contMDiffAt (hU.mem_nhds hp))
        ((hV 2).contMDiffAt (hU.mem_nhds hp)))).2
    apply ContMDiffAt.contMDiffWithinAt
    apply h.congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hp] with q hq
    exact zr3 bvI D hU (hV 0) (hV 1) (hV 3) hq
end PoincareMT
end
section
attribute [local instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qc X]
theorem zpW {time : X → ℝ} {I : mO}
    (b : byX n X time I) :
    Qj (gI n)
      𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) ∞
      (fun q : aYg b ↦ b.metric (q.1.val, q.2.val)) := by
  rw [← contMDiffOn_univ]
  exact b.dDa.contMDiffOn.comp
    ((qlj b).prodMk_space (eeu b)).contMDiffOn
    (fun q _ ↦ ⟨q.1.property, q.2.property⟩)
noncomputable def iGn (A : apE n X)
    (b : A.alS) (p : X) (hp : p ∈ b7g A b) :
    bDE A p →L[ℝ] bDE A p →L[ℝ] ℝ :=
  let q := (arN (A.box b)).symm p
  ((A.box b).metric (q.1.val, q.2.val)).bilinearComp
    (bQq A b p hp).symm.toContinuousLinearMap
    (bQq A b p hp).symm.toContinuousLinearMap
theorem fqo (A : apE n X)
    (b : A.alS) (p : X) (hp : p ∈ b7g A b)
    (v w : bDE A p) :
    iGn A b p hp v w =
      (A.box b).metric (((arN (A.box b)).symm p).1.val,
        ((arN (A.box b)).symm p).2.val)
        ((bQq A b p hp).symm v)
        ((bQq A b p hp).symm w) := rfl
theorem zpX (A : apE n X)
    (b c : A.alS) (p : X) (hb : p ∈ b7g A b) (hc : p ∈ b7g A c) :
    iGn A b p hb = iGn A c p hc := by
  let q := (arN (A.box b)).symm p
  have hq : (A.box b).tol9 q ∈ (arN (A.box c)).target := by
    rw [drM (A.box b) hb]
    exact hc
  obtain ⟨T⟩ := j4E A b c q hq
  have aae := j4F (A.box b) (A.box c) q T
  have hderiv : j4G A b c p =
      fderiv ℝ T.a9n q.2.val :=
    qlk A b c q hq T.a9n
      (T.smooth.contDiffAt (T.a9n.open_source.mem_nhds T.source_mem))
      (aae.mono fun _ h ↦ h.2)
  have bvj (v : bDE A p) :
      (bQq A c p hc).symm v =
        fderiv ℝ T.a9n q.2.val ((bQq A b p hb).symm v) := by
    rw [← hderiv, qll A b c p ⟨hb, hc⟩]
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have htime : q.1.val = ((arN (A.box c)).symm p).1.val :=
    (eXZ (A.box b) hb).trans
      (eXZ (A.box c) hc).symm
  have oD : T.a9n q.2.val =
      ((arN (A.box c)).symm p).2.val := by
    exact T.iBL.trans (congrArg
      (fun x ↦ ((arN (A.box c)).symm x).2.val)
      (drM (A.box b) hb))
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [fqo, fqo, bvj, bvj]
  have h := T.ahN q.1.val T.agF q.2.val T.source_mem
    ((bQq A b p hb).symm v) ((bQq A b p hb).symm w)
  rw [oD] at h
  exact h.trans (congrArg (fun t ↦ (A.box c).metric
    (t, ((arN (A.box c)).symm p).2.val)
    (fderiv ℝ T.a9n q.2.val ((bQq A b p hb).symm v))
    (fderiv ℝ T.a9n q.2.val ((bQq A b p hb).symm w))) htime)
noncomputable def dGy (A : apE n X) (p : X) :
    bDE A p →L[ℝ] bDE A p →L[ℝ] ℝ :=
  iGn A (bUv A p).choose p (bUv A p).choose_spec
theorem iGo (A : apE n X)
    (b : A.alS) (p : X) (hp : p ∈ b7g A b) :
    dGy A p = iGn A b p hp :=
  zpX A _ b p _ hp
theorem qkX (A : apE n X) (p : X)
    (v w : bDE A p) :
    dGy A p v w = dGy A p w v := by
  obtain ⟨b, hp⟩ := bUv A p
  rw [iGo A b p hp, fqo,
    fqo]
  exact (A.box b).iBS _ ((arN (A.box b)).symm p).1.property
    _ ((arN (A.box b)).symm p).2.property _ _
theorem mnM (A : apE n X) (p : X)
    (v : bDE A p) (hv : v ≠ 0) :
    0 < dGy A p v v := by
  obtain ⟨b, hp⟩ := bUv A p
  rw [iGo A b p hp, fqo]
  apply (A.box b).gKG _ ((arN (A.box b)).symm p).1.property
    _ ((arN (A.box b)).symm p).2.property
  exact fun h ↦ hv ((bQq A b p hp).symm.injective (h.trans (map_zero _).symm))
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Bundle Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qc X]
theorem qlz (A : apE n X) (b : A.alS)
    (p : X) (hp : p ∈ (arN (A.box b)).target) (v : bDE A p) :
    letI := bUu A
    fqq A b (TotalSpace.mk' (Qa ℝ (Fin n)) p v) =
      (p, (bQq A b p hp).symm v) :=
  iGq (b7g A b)
    (fun p hp ↦ (bQq A b p hp).symm) p hp v
noncomputable def j4K (A : apE n X) :
    letI := aHZ A
    TotalSpace (Qa ℝ (Fin n)) (fun p ↦ bDE A p) →
      TangentBundle (gI n) X :=
  fun v ↦ TotalSpace.mk' (ahC n) v.proj v.2.val
theorem qk2 (A : apE n X) :
    letI := aHZ A
    letI : Qh (gI n) ∞ X := cKK A
    letI := bUu A
    letI := b7f A
    letI := cvK A
    letI := drK A
    Qj ((gI n).prod (𝓡 n))
      ((gI n).prod 𝓘(ℝ, ahC n)) ∞ (j4K A) := by
  let := aHZ A
  let : Qh (gI n) ∞ X := cKK A
  let := bUu A
  let := b7f A
  let := cvK A
  let := drK A
  intro z
  obtain ⟨b, hb⟩ := bUv A z.proj
  let := aAo (A.box b).interval
  let e := fqq A b
  let : MemTrivializationAtlas e := iGp A b
  have hz : z ∈ e.source := hb
  have hid : Qm ((gI n).prod (𝓡 n))
      ((gI n).prod (𝓡 n)) ∞ id z := contMDiffAt_id
  have aae := (e.contMDiffAt_iff hz).mp hid
  have hinv := ((ezl A b).contMDiffAt
    ((arN (A.box b)).open_target.mem_nhds hb)).comp z aae.1
  have hpush := (zqa A b).contMDiffAt.comp z (hinv.prodMk aae.2)
  apply hpush.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hz] with w hw
  have hwb : w.proj ∈ (arN (A.box b)).target := hw
  have jU : (e w).2 = (bQq A b w.proj hwb).symm w.2 :=
    congrArg Prod.snd (qlz A b w.proj hwb w.2)
  have hvec := congrArg (fun v : bDE A w.proj ↦ v.val)
    ((bQq A b w.proj hwb).apply_symm_apply w.2)
  rw [iGm] at hvec
  refine TotalSpace.ext (drM (A.box b) hwb).symm ?_
  apply heq_of_eq
  change w.2.val = drL A b ((arN (A.box b)).symm w.proj) (0, (e w).2)
  rw [jU]
  exact hvec.symm
end Poincare.l9.Realization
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
theorem qmf (eWT : aaM.{u} n) :
    moa (aYh R Q hQ a) := by
  let P := aYh R Q hQ a
  have hsource := eWT.a1E X A.time A.interval
    R.e9 R.slices R.oZ R.jN
  have htarget := eWT.a1E X P.cik.atlas.time
    P.cik.atlas.interval P.realization.e9 P.realization.slices
    P.realization.oZ P.realization.jN
  obtain ⟨D⟩ := hsource.1
  obtain ⟨D'⟩ := htarget.1
  have gBc := ztv D D' (hsource.2 D) (htarget.2 D')
  refine {
    zr4 := ⟨D⟩
    zr5 := ⟨D'⟩
    zr6 := hsource.2
    zr7 := htarget.2
    dde := iGy
    zr8 := ⟨ztw P⟩
    zr9 := j40
    lie_eq := gBc
    dNA := zts
    b86 := moA
    scalar_eq := ztt
    norm_eq := qmT
    zsa := ztu
    equation_iff := ?_
    zsb := fun _ _ V _ p _ ↦ j41 V p
    zsc := qmU htarget.2
    idw := ztx htarget.2
    ccl := ccl P
    zsd := zta P
    mob := mob
    moc := moc P
    moe := moe P }
  intro D₁ D₂
  constructor
  · intro h p v w
    have hp := h p (P.horizontal p v) (P.horizontal p w)
    rw [gBc, moA D₁ D₂] at hp
    exact hp
  · intro h p v w
    obtain ⟨v₀, rfl⟩ := (P.horizontal p).surjective v
    obtain ⟨w₀, rfl⟩ := (P.horizontal p).surjective w
    rw [gBc, moA D₁ D₂]
    exact h p v₀ w₀
end PoincareMT.aNR
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure ljP : Prop where
  topology : ∀ N : aKf.{u},
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ N.l8 ∧
      ∀ F : kW.{u},
        ayj F →
        anJ * F.parameters.epsilon ≤ l8 →
          Nonempty (bIG F)
structure pUl : Prop where
  topology : ∀ N : aKf.{u},
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ N.l8 ∧
      ∀ {g₀ : k5},
        ∀ D : ayb.{u} g₀,
          ayj D.flow →
          anJ * D.flow.parameters.epsilon ≤ l8 →
            Nonempty (pUm D)
end PoincareMT
end
section
noncomputable section
open CategoryTheory HomologicalComplex
open Poincare.Topology
universe u
namespace PoincareMT.Topology.a41
variable {E : Type u} [Qc E] (D : Set E) (t : ℝ)
def kv7 : Set (E × ℝ) :=
  {p | p.2 = 0} ∪ (D ×ˢ Set.Icc (-t) t)ᶜ
def i48 : C(E, kv7 D t) :=
  ⟨fun u => ⟨(u, 0), Or.inl rfl⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩
theorem ac5O
    (hD : IsClosed D) (ht : 0 < t) (n : Nat) :
    IsIso (homologyMap (aqg (i48 D t)
      (A := Dᶜ)
      (B := (Subtype.val : kv7 D t → E × ℝ) ⁻¹'
        (D ×ˢ Set.Icc (-t) t)ᶜ)
      (fun _ hu hp => hu hp.1)) n) := by
  let A := kv7 D t
  let L : Set A := (Subtype.val : A → E × ℝ) ⁻¹' (D ×ˢ Set.Icc (-t) t)ᶜ
  let V : Set A := {a | |a.val.2| < t}
  let B := (kv8 D t) ⁻¹' Dᶜ
  let LV : Set V := (Subtype.val : V → A) ⁻¹' L
  have hL : IsOpen L := (hD.prod isClosed_Icc).isOpen_compl.preimage
    continuous_subtype_val
  have hV : IsOpen V := isOpen_lt
    (continuous_snd.comp continuous_subtype_val).abs continuous_const
  have hcover : L ∪ V = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro a
    rcases a.property with hz | hL
    · right
      change |a.val.2| < t
      rw [hz, abs_zero]
      exact ht
    · exact Or.inl hL
  let e : kv9 D t ≃ₜ V :=
    { toFun := fun x =>
        ⟨⟨x.val, by
          rcases x.property.1 with hz | hu
          · exact Or.inl hz
          · exact Or.inr (fun hp => hu hp.1)⟩, x.property.2⟩
      invFun := fun y => ⟨y.val.val, by
        refine ⟨?_, y.property⟩
        rcases y.val.property with hz | hL
        · exact Or.inl hz
        · right
          intro hu
          exact hL ⟨hu, (abs_lt.mp y.property).1.le, (abs_lt.mp y.property).2.le⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact continuous_subtype_val
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp continuous_subtype_val }
  have he : ∀ x, x ∈ B ↔ e x ∈ LV := by
    intro x
    change x.val.1 ∉ D ↔ x.val ∉ D ×ˢ Set.Icc (-t) t
    constructor
    · exact fun hu hp => hu hp.1
    · intro hp hu
      exact hp ⟨hu, (abs_lt.mp x.property.2).1.le, (abs_lt.mp x.property.2).2.le⟩
  let E := eWt e B LV he
  let j := aqg (i49 D t ht)
    (A := Dᶜ) (B := B) (fun _ hx => hx)
  let f := aqg (i48 D t)
    (A := Dᶜ) (B := L) (fun _ hu hp => hu hp.1)
  have hj : agk Dᶜ ≫ j =
      aju.map (TopCat.ofHom (i49 D t ht)) ≫
        agk B := bjA _ _
  have hf : agk Dᶜ ≫ f =
      aju.map (TopCat.ofHom (i48 D t)) ≫
        agk L := bjA _ _
  have xg : j ≫ E.hom ≫ bbD L V = f := by
    apply (cancel_epi (agk Dᶜ)).mp
    rw [← Category.assoc, ← Category.assoc, hj]
    simp only [Category.assoc, E, gKM_assoc, hf]
    rw [bRv L V]
    simp only [ahU, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
    rfl
  let : IsIso (homologyMap j n) :=
    ac5P D t ht n
  let : IsIso (homologyMap (bbD L V) n) :=
    eWw L V hL hV hcover n
  change IsIso (homologyMap f n)
  rw [← xg, homologyMap_comp, homologyMap_comp]
  infer_instance
end PoincareMT.Topology.a41
end
end
section
noncomputable section
open CategoryTheory HomologicalComplex Set
open Poincare.Topology
universe u
namespace PoincareMT.Topology.a41
theorem rOA
    {V : Type u} [Qd V] [Qf ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = 3) (x : V) :
    Nonempty (aiG ({x} : Set V) 3 ≃+ ℤ) := by
  let e : V ≃L[ℝ] Qa ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim)
  let : Qe (Qa ℝ (Fin 3)) V := e.symm.toHomeomorph.chartedSpace
  obtain ⟨A⟩ := fzy (X := V)
  exact ⟨(A.localFrame x x (A.diE x)).symm.toAddEquiv⟩
theorem ac56
    {X : Type u} [Qc X] [T2Space X]
    [Qe (Qa ℝ (Fin 3)) X]
    (S : Set X) (hS : IsPreconnected Sᶜ) (a : a2o S 3)
    {x y : X} (hx : S ⊆ ({x}ᶜ : Set X)) (hy : S ⊆ ({y}ᶜ : Set X)) :
    Even (homologyMap (aAK hx) 3 a) ↔
      Even (homologyMap (aAK hy) 3 a) := by
  classical
  generalize hK : Sᶜ = K at hS
  have hSK : S = Kᶜ := by rw [← hK, compl_compl]
  subst S
  have hxK : x ∈ K := by
    by_contra hn
    exact hx hn rfl
  have hyK : y ∈ K := by
    by_contra hn
    exact hy hn rfl
  exact ac57 K hS a hxK hyK
end PoincareMT.Topology.a41
end
end
section
open Set
open scoped ContDiff
namespace PoincareMT.M25.abJ
private theorem adnq {n : ℕ} (i : Fin (n + 1)) :
    i.castSucc.succ ≠ (0 : Fin (n + 3)) ∧
      i.castSucc.succ ≠ Fin.last (n + 2) ∧
      i.castSucc.succ.succAbove i.castSucc =
        (finRotate (n + 3)).symm i.castSucc.succ ∧
      i.castSucc.succ.succAbove i.succ = finRotate (n + 3) i.castSucc.succ := by
  have hleft : i.castSucc.succ.succAbove i.castSucc = i.castSucc.castSucc := by
    apply Fin.ext
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    rw [if_pos (by omega)]
    rfl
  have hright : i.castSucc.succ.succAbove i.succ = i.succ.succ := by
    apply Fin.ext
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    rw [if_neg (by omega)]
    rfl
  refine ⟨Fin.succ_ne_zero _, ?_, ?_, ?_⟩
  · intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at hv
    omega
  · rw [hleft]
    apply (finRotate (n + 3)).injective
    rw [Equiv.apply_symm_apply]
    exact finRotate_of_lt i.castSucc.isLt
  · have hmid : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
    rw [hright, hmid]
    exact (finRotate_of_lt i.succ.isLt).symm
theorem admI
    {E : Type*} [Qd E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (A B : E) (X : E →ₗ[ℝ] ℝ) (hAB : X A < X B)
    (ih : ∀ (q : ℝ → Polygon E (n + 2)),
      (∀ j, Qp ℝ ∞ (fun t => q t j)) →
      (∀ t, aq8 (q t) ∧ q t 0 = A ∧
        q t (Fin.last (n + 1)) = B ∧ ∀ j, j ≠ 0 → j ≠ Fin.last (n + 1) →
          X A < X (q t j) ∧ X (q t j) < X B) →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
      (∀ t, |t| < ε → ∀ j, q t j ∈ segment ℝ A B) →
      (∀ t, |t - 1| < ε → ∀ j, q t j ∈ segment ℝ A B) →
      ∃ ν : ℝ, 0 < ν ∧ ν < ε ∧ ∃ Q : ℝ × ℝ → Polygon E (n + 2),
        (∀ j, Qp ℝ ∞ (fun z => Q z j)) ∧
        (∀ s t, aq8 (Q (s, t)) ∧ Q (s, t) 0 = A ∧
          Q (s, t) (Fin.last (n + 1)) = B ∧
          ∀ j, j ≠ 0 → j ≠ Fin.last (n + 1) →
            X A < X (Q (s, t) j) ∧ X (Q (s, t) j) < X B) ∧
        (∀ s t, s ≤ 0 → Q (s, t) = q t) ∧
        (∀ s t, 1 ≤ s → Q (s, t) = Q (1, t)) ∧
        (∀ s t, t ≤ ν ∨ 1 - ν ≤ t → Q (s, t) = q t) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, Q (1, t) j ∈ segment ℝ A B)
    (H : ℝ → Polygon E (n + 3)) (i : Fin (n + 1))
    (cFw : ∀ j, Qp ℝ ∞ (fun t => H t j))
    (cNi : ∀ t, aq8 (H t) ∧ H t 0 = A ∧
      H t (Fin.last (n + 2)) = B ∧ ∀ j, j ≠ 0 → j ≠ Fin.last (n + 2) →
        X A < X (H t j) ∧ X (H t j) < X B)
    {a b ρ κ : ℝ} (hab : a < b) (hρ : 0 < ρ) (hκ : 0 < κ)
    (aQu : ∀ t ∈ Ioo (a - ρ) (b + ρ),
      H t i.castSucc.succ ∈ segment ℝ
        (H t ((finRotate (n + 3)).symm i.castSucc.succ))
        (H t (finRotate (n + 3) i.castSucc.succ)))
    (adnr : ∀ t, |t - a| < κ → ∀ j, H t j ∈ segment ℝ A B)
    (adns : ∀ t, |t - b| < κ → ∀ j, H t j ∈ segment ℝ A B) :
    ∃ σ : ℝ, 0 < σ ∧ σ < (b - a) / 4 ∧ ∃ R : ℝ × ℝ → Polygon E (n + 3),
      (∀ j, Qp ℝ ∞ (fun z => R z j)) ∧
      (∀ s t, aq8 (R (s, t)) ∧ R (s, t) 0 = A ∧
        R (s, t) (Fin.last (n + 2)) = B ∧
        ∀ j, j ≠ 0 → j ≠ Fin.last (n + 2) →
          X A < X (R (s, t) j) ∧ X (R (s, t) j) < X B) ∧
      (∀ s t, s ≤ 0 → R (s, t) = H t) ∧
      (∀ s t, 1 ≤ s → R (s, t) = R (1, t)) ∧
      (∀ s t, t ≤ a + σ ∨ b - σ ≤ t → R (s, t) = H t) ∧
      ∀ t ∈ Icc a b, ∀ j, R (1, t) j ∈ segment ℝ A B := by
  classical
  let h : ℝ := b - a
  have hh : 0 < h := sub_pos.mpr hab
  have hh0 : h ≠ 0 := ne_of_gt hh
  let k : Fin (n + 3) := i.castSucc.succ
  obtain ⟨hk0, hkl, iBP, nsi⟩ := adnq i
  obtain ⟨θ, hθ, b7l, cDc⟩ := i66
    (a := a - ρ / 4) (b := b + ρ / 4) (d := ρ / 4)
    (by linarith) (by positivity)
  have nsg (t : ℝ) : H (θ t) k ∈
      segment ℝ (H (θ t) ((finRotate (n + 3)).symm k))
        (H (θ t) (finRotate (n + 3) k)) := by
    apply aQu
    have ht := b7l t
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let q : ℝ → Polygon E (n + 2) := fun u =>
    bKw (H (θ (a + h * u))) k
  have hqs (j : Fin (n + 2)) : Qp ℝ ∞ (fun u => q u j) :=
    ((cFw (k.succAbove j)).comp hθ).comp
      (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hqg (u : ℝ) : aq8 (q u) ∧ q u 0 = A ∧
      q u (Fin.last (n + 1)) = B ∧ ∀ j, j ≠ 0 → j ≠ Fin.last (n + 1) →
        X A < X (q u j) ∧ X (q u j) < X B := by
    obtain ⟨hp, hp0, dQp, hpX⟩ := cNi (θ (a + h * u))
    have j6 := kx6 (H (θ (a + h * u))) k hk0 hkl
    refine ⟨hp.kx7 k hk0 hkl (nsg _),
      j6.1.trans hp0, j6.2.trans dQp, ?_⟩
    intro j hj0 hjl
    exact hpX _ (Fin.succAbove_ne_zero hk0 hj0) (Fin.succAbove_ne_last hkl hjl)
  let ξ : ℝ := min (min ρ κ) h / 16
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  have hξρ : ξ ≤ ρ / 16 := by
    dsimp [ξ]
    exact div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _))
      (by norm_num)
  have hξκ : ξ ≤ κ / 16 := by
    dsimp [ξ]
    exact div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _))
      (by norm_num)
  have hξh : ξ ≤ h / 16 := by
    dsimp [ξ]
    exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  let ε : ℝ := ξ / h
  have hε : 0 < ε := div_pos hξ hh
  have au7 : ε < 1 / 4 := by
    apply (div_lt_iff₀ hh).mpr
    linarith
  have jg (u : ℝ) (hu : |u| < ε) : |h * u| < ξ := by
    rw [abs_mul, abs_of_pos hh]
    have hu' : |u| < ξ / h := hu
    have hb := (lt_div_iff₀ hh).mp hu'
    nlinarith
  have adnt (u : ℝ) (hu : |u| < ε) : ∀ j, q u j ∈ segment ℝ A B := by
    have huξ := abs_lt.mp (jg u hu)
    have hfix : θ (a + h * u) = a + h * u :=
      cDc _ ⟨by linarith [huξ.1], by linarith [huξ.2]⟩
    intro j
    change H (θ (a + h * u)) (k.succAbove j) ∈ segment ℝ A B
    rw [hfix]
    apply adnr
    rw [add_sub_cancel_left]
    exact lt_of_lt_of_le (jg u hu) (by linarith)
  have adnu (u : ℝ) (hu : |u - 1| < ε) : ∀ j, q u j ∈ segment ℝ A B := by
    have huξ := abs_lt.mp (jg (u - 1) hu)
    have heq : a + h * u = b + h * (u - 1) := by dsimp [h]; ring
    have hfix : θ (a + h * u) = a + h * u := by
      apply cDc
      rw [heq]
      exact ⟨by linarith [huξ.1], by linarith [huξ.2]⟩
    intro j
    change H (θ (a + h * u)) (k.succAbove j) ∈ segment ℝ A B
    rw [hfix]
    apply adns
    rw [heq, add_sub_cancel_left]
    exact lt_of_lt_of_le (jg (u - 1) hu) (by linarith)
  obtain ⟨ν, hν, hνε, Q0, kb9, hQ0g, kx9, adnw, adnx, nsk⟩ :=
    ih q hqs hqg ε hε au7 adnt adnu
  have afCM : ν < 1 := by linarith
  have afCN : 0 < h * ν := mul_pos hh hν
  let Q : ℝ × ℝ → Polygon E (n + 2) := fun z => Q0 (z.1, (z.2 - a) / h)
  have hQs (j : Fin (n + 2)) : Qp ℝ ∞ (fun z : ℝ × ℝ => Q z j) :=
    (kb9 j).comp
      (contDiff_fst.prodMk ((contDiff_snd.sub contDiff_const).div_const h))
  have hQg (s t : ℝ) : aq8 (Q (s, t)) ∧ Q (s, t) 0 = A ∧
      Q (s, t) (Fin.last (n + 1)) = B ∧ ∀ j, j ≠ 0 → j ≠ Fin.last (n + 1) →
        X A < X (Q (s, t) j) ∧ X (Q (s, t) j) < X B := hQ0g _ _
  have hXk (t : ℝ) : a + h * ((t - a) / h) = t := by
    field_simp
    ring
  let K : Set ℝ := Icc (a + h * ν / 2) (b - h * ν / 2)
  let U : Set ℝ := Ioo (a - ρ / 4) (b + ρ / 4)
  have hKU : K ⊆ U := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hQzero (s t : ℝ) (hs : s ≤ 0) : Q (s, t) = Q (0, t) := by
    exact (kx9 s _ hs).trans (kx9 0 _ le_rfl).symm
  have i7a (s t : ℝ) (hs : 1 ≤ s) : Q (s, t) = Q (1, t) := adnw s _ hs
  have a16 (s t : ℝ) (ht : t ∉ K) : Q (s, t) = Q (0, t) := by
    have htail : (t - a) / h ≤ ν ∨ 1 - ν ≤ (t - a) / h := by
      by_cases hleft : t < a + h * ν / 2
      · left
        apply (div_le_iff₀ hh).mpr
        nlinarith
      · have hright : b - h * ν / 2 < t := by
          by_contra hn
          exact ht ⟨le_of_not_gt hleft, le_of_not_gt hn⟩
        right
        apply (le_div_iff₀ hh).mpr
        dsimp [h] at *
        nlinarith
    exact (adnx s _ htail).trans (kx9 0 _ le_rfl).symm
  have adny (t : ℝ) (ht : t ∈ U) :
      Q (0, t) = bKw (H t) k := by
    change Q0 (0, (t - a) / h) = _
    rw [kx9 0 _ le_rfl]
    change bKw (H (θ (a + h * ((t - a) / h)))) k = _
    rw [hXk, cDc t ⟨ht.1.le, ht.2.le⟩]
  obtain ⟨w, hws, hw, nsj⟩ := nsb H i cFw
    (a := a - ρ / 4) (b := b + ρ / 4) (d := ρ / 4)
    (by linarith) (by positivity) (fun t _ => (cNi t).1)
    (fun t ht => by
      rw [iBP, nsi]
      exact aQu t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨R, i7c, _, hRs, hRg, aFu, d5f, bfi, _, _⟩ :=
    kx0 A B X hAB i H Q w
      (K := K) (U := U) isClosed_Icc isOpen_Ioo hKU cFw cNi
      hQs hQg hws hw hQzero i7a a16 adny
      (fun t ht => nsj t ⟨ht.1.le, ht.2.le⟩)
  refine ⟨h * ν / 4, by positivity, ?_, R, hRs, hRg, aFu, d5f, ?_, ?_⟩
  · change h * ν / 4 < h / 4
    nlinarith
  · intro s t ht
    apply bfi
    intro hmem
    rcases ht with ht | ht
    · linarith [hmem.1]
    · linarith [hmem.2]
  · intro t ht
    have htU : t ∈ U := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have biM : (t - a) / h ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (sub_nonneg.mpr ht.1) hh.le, ?_⟩
      apply (div_le_one hh).mpr
      dsimp [h]
      linarith [ht.2]
    rw [i7c 1 t htU]
    obtain ⟨hc, hr, _, _, _⟩ := d1a (Q (1, t)) i (w t)
    intro j
    rcases Fin.eq_self_or_eq_succAbove i.castSucc.succ j with rfl | ⟨j, rfl⟩
    · rw [hc]
      exact (convex_segment (𝕜 := ℝ) A B).lineMap_mem
        (nsk _ biM i.castSucc) (nsk _ biM i.succ) ⟨(hw t).1.le, (hw t).2.le⟩
    · rw [hr]
      exact nsk _ biM j
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qd E] [Qf ℝ E]
theorem aq8.adow
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    {n : ℕ} {p : Polygon E (n + 2)} (hp : aq8 p)
    (X : E →ₗ[ℝ] ℝ) (hLR : X (p 0) < X (p (Fin.last (n + 1))))
    (hX : ∀ i, i ≠ 0 → i ≠ Fin.last (n + 1) →
      X (p 0) < X (p i) ∧ X (p i) < X (p (Fin.last (n + 1)))) :
    let B := {k : Fin (n + 2) | k ≠ 0 ∧ k ≠ Fin.last (n + 1) ∧
      ¬ bde p k}
    ∃ g : Fin (n + 2) → Fin (n + 2),
      (∀ k, k ∉ B → g k = k) ∧
      (∀ k ∈ B, ∃ f : E ≃ᴬ[ℝ] (ℝ × ℝ),
        f (p k) = (0, 0) ∧ f (p ((finRotate (n + 2)).symm k)) = (1, 0) ∧
        f (p (finRotate (n + 2) k)) = (0, 1) ∧
        g k ≠ 0 ∧ g k ≠ Fin.last (n + 1) ∧ g k ≠ k ∧
        g k ≠ (finRotate (n + 2)).symm k ∧ g k ≠ finRotate (n + 2) k ∧
        f (p (g k)) ∈ aFX ∧ 0 < (f (p (g k))).1 ∧
        0 < (f (p (g k))).2 ∧
        (∀ l, l ≠ k → l ≠ (finRotate (n + 2)).symm k →
          l ≠ finRotate (n + 2) k → f (p l) ∈ aFX →
          (f (p (g k))).1 + (f (p (g k))).2 ≤ (f (p l)).1 + (f (p l)).2) ∧
        Disjoint (openSegment ℝ (p k) (p (g k))) (aul p)) ∧
      (∀ k ∈ B, g k ≠ k) ∧
      (∀ k ∈ B, g k ∈ B → g (g k) ≠ k) ∧
      (∀ k ∈ B, Disjoint (openSegment ℝ (p k) (p (g k))) (aul p)) ∧
      (∀ k ∈ B, ∀ l ∈ B, k ≠ l →
        segment ℝ (p k) (p (g k)) ∩ segment ℝ (p l) (p (g l)) =
          {p k, p (g k)} ∩ {p l, p (g l)}) := by
  classical
  dsimp only
  let B := {k : Fin (n + 2) | k ≠ 0 ∧ k ≠ Fin.last (n + 1) ∧
    ¬ bde p k}
  have hc (k : B) := hp.adox hdim
    k.val k.property.1 k.property.2.1 k.property.2.2 X hLR hX
  choose f j hf using hc
  let g (k : Fin (n + 2)) := if h : k ∈ B then j ⟨k, h⟩ else k
  have hg (k : Fin (n + 2)) (hk : k ∈ B) :
      ∃ F : E ≃ᴬ[ℝ] (ℝ × ℝ),
        F (p k) = (0, 0) ∧ F (p ((finRotate (n + 2)).symm k)) = (1, 0) ∧
        F (p (finRotate (n + 2) k)) = (0, 1) ∧
        g k ≠ 0 ∧ g k ≠ Fin.last (n + 1) ∧ g k ≠ k ∧
        g k ≠ (finRotate (n + 2)).symm k ∧ g k ≠ finRotate (n + 2) k ∧
        F (p (g k)) ∈ aFX ∧ 0 < (F (p (g k))).1 ∧
        0 < (F (p (g k))).2 ∧
        (∀ l, l ≠ k → l ≠ (finRotate (n + 2)).symm k →
          l ≠ finRotate (n + 2) k → F (p l) ∈ aFX →
          (F (p (g k))).1 + (F (p (g k))).2 ≤ (F (p l)).1 + (F (p l)).2) ∧
        Disjoint (openSegment ℝ (p k) (p (g k))) (aul p) := by
    refine ⟨f ⟨k, hk⟩, ?_⟩
    simpa only [g, dif_pos hk] using hf ⟨k, hk⟩
  refine ⟨g, ?_, hg, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact dif_neg hk
  · intro k hk
    obtain ⟨F, _, _, _, _, _, hne, _⟩ := hg k hk
    exact hne
  · intro k hk hj wL
    obtain ⟨F, hFk, hFp, hFs, hj0, hjl, hjk, hjp, hjs, hjT, _, _, hmin, _⟩ := hg k hk
    have hex := hp.adn3 k (g k) F
      hk.1 hk.2.1 hj0 hjl hFk hFp hFs hjk hjp hjs hjT hmin
    obtain ⟨H, hHj, hHp, hHs, _, _, _, _, _, hhT, _⟩ := hg (g k) hj
    have him : H '' aBo p (g k) = aFX := by
      have hh := H.toAffineEquiv.toAffineMap.image_convexHull
        {p (g k), p ((finRotate (n + 2)).symm (g k)), p (finRotate (n + 2) (g k))}
      change H '' aBo p (g k) =
        convexHull ℝ (H '' {p (g k), p ((finRotate (n + 2)).symm (g k)),
          p (finRotate (n + 2) (g k))}) at hh
      rw [hh, image_insert_eq, image_insert_eq, image_singleton, hHj, hHp, hHs,
        ← f3y]
    have hmem : p (g (g k)) ∈ aBo p (g k) := by
      obtain ⟨x, hx, heq⟩ := him.symm ▸ hhT
      exact H.injective heq ▸ hx
    apply hex
    simpa only [wL] using hmem
  · intro k hk
    obtain ⟨F, _, _, _, _, _, _, _, _, _, _, _, _, cdN⟩ := hg k hk
    exact cdN
  · intro k hk l hl hkl
    obtain ⟨F, hFk, hFp, hFs, hj0, hjl, hjk, hjp, hjs, hjT, _, _, hmin, _⟩ := hg k hk
    obtain ⟨H, hHl, hHp, hHs, hm0, hml, hmk, hmp, hms, hmT, _, _, adoy, _⟩ := hg l hl
    exact hp.adn8 k (g k) F
      hk.1 hk.2.1 hj0 hjl hFk hFp hFs hjk hjp hjs hjT hmin l (g l) H
      hl.1 hl.2.1 hm0 hml hHl hHp hHs hmk hmp hms hmT adoy hkl
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qd E] [Qf ℝ E]
  [FiniteDimensional ℝ E]
private theorem adoq
    (r : Polygon E 3) (hr : amq r) (hdim : Module.finrank ℝ E = 2)
    (f : E ≃ᴬ[ℝ] ℝ × ℝ) (w : E) (hzero : f (r 0) = (0, 0))
    (hpos : 0 < (f (r 1)).1 ∧ 0 < (f (r 1)).2)
    (hlast : (f (r 2) = (1, 0) ∧ f w = (0, 1)) ∨
      (f (r 2) = (0, 1) ∧ f w = (1, 0))) :
    AffineMap.lineMap (r 0) w (1 / 2 : ℝ) ∉ awZ r := by
  have hsep (L : (ℝ × ℝ) →ₗ[ℝ] ℝ) (hL : ∀ i, 0 ≤ L (f (r i)))
      (hw : L (f w) < 0) :
      AffineMap.lineMap (r 0) w (1 / 2 : ℝ) ∉ awZ r := by
    intro hx
    have hxH : AffineMap.lineMap (r 0) w (1 / 2 : ℝ) ∈ convexHull ℝ (range r) :=
      hr.msv hdim ▸ subset_closure hx
    have hxF : f (AffineMap.lineMap (r 0) w (1 / 2 : ℝ)) ∈
        convexHull ℝ (f.toAffineMap '' range r) := by
      rw [← f.toAffineMap.image_convexHull]
      exact mem_image_of_mem f hxH
    have hgen : f.toAffineMap '' range r ⊆ {x | 0 ≤ L x} := by
      rintro x ⟨y, ⟨i, rfl⟩, rfl⟩
      exact hL i
    have hnonneg := convexHull_min hgen (convex_halfSpace_ge L.isLinear 0) hxF
    have hmid : f (AffineMap.lineMap (r 0) w (1 / 2 : ℝ)) =
        AffineMap.lineMap (0, 0) (f w) (1 / 2 : ℝ) := by
      change f.toAffineMap (AffineMap.lineMap (r 0) w (1 / 2 : ℝ)) = _
      rw [f.toAffineMap.apply_lineMap]
      change AffineMap.lineMap (f (r 0)) (f w) (1 / 2 : ℝ) = _
      rw [hzero]
    change 0 ≤ L (f (AffineMap.lineMap (r 0) w (1 / 2 : ℝ))) at hnonneg
    rw [hmid] at hnonneg
    have hh : L (AffineMap.lineMap (0, 0) (f w) (1 / 2 : ℝ)) =
        (1 / 2 : ℝ) * L (f w) := by
      rw [AffineMap.lineMap_apply_module]
      simp only [show (0, 0) = (0 : ℝ × ℝ) from rfl, smul_zero, zero_add,
        map_smul, smul_eq_mul]
    rw [hh] at hnonneg
    linarith
  rcases hlast with ⟨hlast, hw⟩ | ⟨hlast, hw⟩
  · let L : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
      (f (r 1)).2 • LinearMap.fst ℝ ℝ ℝ - (f (r 1)).1 • LinearMap.snd ℝ ℝ ℝ
    apply hsep L
    · intro i
      fin_cases i
      · change 0 ≤ L (f (r 0))
        rw [hzero]
        simp [L]
      · change 0 ≤ (f (r 1)).2 * (f (r 1)).1 - (f (r 1)).1 * (f (r 1)).2
        nlinarith
      · change 0 ≤ L (f (r 2))
        rw [hlast]
        simpa [L] using hpos.2.le
    · rw [hw]
      simpa [L] using neg_neg_of_pos hpos.1
  · let L : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
      (f (r 1)).1 • LinearMap.snd ℝ ℝ ℝ - (f (r 1)).2 • LinearMap.fst ℝ ℝ ℝ
    apply hsep L
    · intro i
      fin_cases i
      · change 0 ≤ L (f (r 0))
        rw [hzero]
        simp [L]
      · change 0 ≤ (f (r 1)).1 * (f (r 1)).2 - (f (r 1)).2 * (f (r 1)).1
        nlinarith
      · change 0 ≤ L (f (r 2))
        rw [hlast]
        simpa [L] using hpos.1.le
    · rw [hw]
      simpa [L] using neg_neg_of_pos hpos.2
private theorem ador {k : ℕ} (hk : 2 ≤ k)
    (U V : Prop) [Decidable U] [Decidable V]
    (e : Fin (k - 1 + (if U then 1 else 0) + (if V then 1 else 0)) ↪ Fin (k + 1))
    (he : ∀ i, (e i).val = (if U then 0 else 1) + i.val)
    (M : Fin (k - 1 + (if U then 1 else 0) + (if V then 1 else 0)) →
      Fin (k - 1 + (if U then 1 else 0) + (if V then 1 else 0)))
    (hM : fzS M)
    (heven : Even (k - 1 + (if U then 1 else 0) + (if V then 1 else 0)))
    (htwo : 2 ≤ k - 1 + (if U then 1 else 0) + (if V then 1 else 0))
    (htri : U → k ≠ 2) :
    ∃ a b, M a = b ∧ 0 < (e a).val ∧ (e a).val + 1 = (e b).val := by
  by_cases hU : U
  · have aGy : 3 ≤ k := by have hh := htri hU; omega
    have aCV : 4 ≤ k - 1 + (if U then 1 else 0) + (if V then 1 else 0) := by
      obtain ⟨a, ha⟩ := heven
      by_cases hV : V
      · simp only [if_pos hU, if_pos hV] at ha ⊢
        omega
      · simp only [if_pos hU, if_neg hV] at ha ⊢
        omega
    obtain ⟨a, b, ha, hab, hMa⟩ := hM.ados aCV
    refine ⟨a, b, hMa, ?_, ?_⟩
    · simpa only [he, if_pos hU, zero_add] using ha
    · simpa only [he, if_pos hU, zero_add] using hab
  · obtain ⟨a, b, hab, hMa⟩ := hM.adot (by omega)
    refine ⟨a, b, hMa, ?_, ?_⟩
    · rw [he, if_neg hU]
      omega
    · rw [he, he, if_neg hU]
      omega
theorem aq8.adou {n k : ℕ}
    {p : Polygon E (n + 2)} (hp : aq8 p)
    (hdim : Module.finrank ℝ E = 2) (hk : 2 ≤ k)
    (c : Fin (k + 1) ↪ Fin (n + 2))
    (hint : ∀ i, c i ≠ 0 ∧ c i ≠ Fin.last (n + 1))
    (hadj : c (Fin.last k) = (finRotate (n + 2)).symm (c 0) ∨
      c (Fin.last k) = finRotate (n + 2) (c 0))
    (diy : (if c (Fin.last k) = (finRotate (n + 2)).symm (c 0)
      then finRotate (n + 2) (c 0) else (finRotate (n + 2)).symm (c 0)) ∉ range c)
    (f : E ≃ᴬ[ℝ] ℝ × ℝ) (hf0 : f (p (c 0)) = (0, 0))
    (dMe : f (p ((finRotate (n + 2)).symm (c 0))) = (1, 0))
    (rVc : f (p (finRotate (n + 2) (c 0))) = (0, 1))
    (hfpos : 0 < (f (p (c ⟨1, by omega⟩))).1 ∧
      0 < (f (p (c ⟨1, by omega⟩))).2) :
    let r : Polygon E (k + 1) := ⟨fun i => p (c i)⟩
    let u := c 0
    let v := c (Fin.last k)
    let w := if v = (finRotate (n + 2)).symm u then finRotate (n + 2) u
      else (finRotate (n + 2)).symm u
    let I := awZ r
    let O := aHy r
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
    (∀ j : Fin k, Disjoint
      (openSegment ℝ (p (c j.castSucc)) (p (c j.succ))) (aul p)) →
    ∃ j : Fin k, 0 < j.val ∧
      let T := anj p '' Icc
        (min ((c j.castSucc).val : ℝ) ((c j.succ).val : ℝ))
        (max ((c j.castSucc).val : ℝ) ((c j.succ).val : ℝ))
      let S := anj p '' Ioo
        (min ((c j.castSucc).val : ℝ) ((c j.succ).val : ℝ))
        (max ((c j.castSucc).val : ℝ) ((c j.succ).val : ℝ))
      S ⊆ I ∧ T ∩ r.boundary ℝ = {r j.castSucc, r j.succ} ∧
      p w ∉ T ∧ p v ∉ S ∧
      Disjoint (openSegment ℝ (p (c j.castSucc)) (p (c j.succ)))
        (aul p) ∧
      ∃ ell : ℕ, ∃ q : Polygon E (ell + 2),
        ell + 1 = Nat.dist (c j.castSucc).val (c j.succ).val ∧
        aq8 q ∧ q 0 = p (c j.castSucc) ∧
        q (Fin.last (ell + 1)) = p (c j.succ) ∧
        (∀ i : Fin (ell + 2), q i = anj p
          (if c j.castSucc < c j.succ then ((c j.castSucc).val : ℝ) + i.val
            else ((c j.castSucc).val : ℝ) - i.val)) ∧
        (∀ t ∈ Icc (0 : ℝ) (ell + 1 : ℕ), anj q t =
          anj p (if c j.castSucc < c j.succ
            then ((c j.castSucc).val : ℝ) + t else ((c j.castSucc).val : ℝ) - t)) ∧
        aul q = T ∧
        aul q \ {p (c j.castSucc), p (c j.succ)} = S := by
  classical
  dsimp only
  intro hr kS fO hlast mD cdN
  let r : Polygon E (k + 1) := ⟨fun i => p (c i)⟩
  let u := c 0
  let v := c (Fin.last k)
  let w := if v = (finRotate (n + 2)).symm u then finRotate (n + 2) u
    else (finRotate (n + 2)).symm u
  let z := if v = (finRotate (n + 2)).symm u then (finRotate (n + 2)).symm v
    else finRotate (n + 2) v
  let U := AffineMap.lineMap (p u) (p w) (1 / 2 : ℝ) ∈ awZ r
  let V := AffineMap.lineMap (p v) (p z) (1 / 2 : ℝ) ∈ awZ r
  let m := k - 1 + (if U then 1 else 0) + (if V then 1 else 0)
  have htri : U → k ≠ 2 := by
    intro hU hk2
    subst k
    have j6 : (f (r 2) = (1, 0) ∧ f (p w) = (0, 1)) ∨
        (f (r 2) = (0, 1) ∧ f (p w) = (1, 0)) := by
      by_cases h : c (Fin.last 2) = (finRotate (n + 2)).symm (c 0)
      · left
        constructor
        · change f (p (c (Fin.last 2))) = (1, 0)
          rw [h]
          exact dMe
        · dsimp only [w, v, u]
          rw [if_pos h]
          exact rVc
      · right
        constructor
        · change f (p (c (Fin.last 2))) = (0, 1)
          rw [hadj.resolve_left h]
          exact rVc
        · dsimp only [w, v, u]
          rw [if_neg h]
          exact dMe
    exact adoq r hr hdim f (p w) hf0 hfpos j6 hU
  obtain ⟨e, he, M, hM, heven, htwo, _, hwO, hwI, lU, nZ, hq,
    hdis, _, _, _⟩ := hp.adov hdim hk c hint hadj diy
      hr kS fO hlast mD
  obtain ⟨a, b, hMa, hapos, hab⟩ :=
    ador hk U V e he M hM heven htwo htri
  let j : Fin k := ⟨(e a).val, by have hh := (e b).isLt; omega⟩
  have hj0 : j.castSucc = e a := Fin.ext rfl
  have hj1 : j.succ = e b := Fin.ext hab
  let T := fun i => anj p '' Icc
    (min ((c (e i)).val : ℝ) ((c (e (M i))).val : ℝ))
    (max ((c (e i)).val : ℝ) ((c (e (M i))).val : ℝ))
  let S := fun i => anj p '' Ioo
    (min ((c (e i)).val : ℝ) ((c (e (M i))).val : ℝ))
    (max ((c (e i)).val : ℝ) ((c (e (M i))).val : ℝ))
  have hST (i : Fin m) : S i ⊆ T i := by
    rintro x ⟨t, ht, rfl⟩
    exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
  have c8v (i : Fin (k + 1)) : p w ≠ r i := by
    intro hh
    exact diy ⟨i, hp.aTP hh.symm⟩
  have hw : p w ∉ T a := by
    by_cases hU : U
    · let i0 : Fin m := ⟨0, by omega⟩
      have he0 : e i0 = 0 := by
        apply Fin.ext
        have hh : (e i0).val = (if U then 0 else 1) + i0.val := he i0
        simpa only [if_pos hU, zero_add, i0, Fin.val_zero] using hh
      have h0a : i0 ≠ a := by
        intro hh
        have hv := congrArg Fin.val (congrArg e hh)
        rw [he0] at hv
        simp only [Fin.val_zero] at hv
        omega
      have h0b : i0 ≠ M a := by
        intro hh
        have hv := congrArg Fin.val (congrArg e hh)
        rw [he0, hMa] at hv
        simp only [Fin.val_zero] at hv
        omega
      exact fun hx => Set.disjoint_left.mp (hdis a i0 h0a h0b) hx
        (hST i0 (hwI i0 he0))
    · intro hx
      obtain ⟨ell, q, _, _, _, _, _, _, hT, hS⟩ := hq a
      have hpair : p w ∉ ({p (c (e a)), p (c (e (M a)))} : Set E) := by
        simpa only [mem_insert_iff, mem_singleton_iff, not_or] using
          And.intro (c8v (e a)) (c8v (e (M a)))
      have hqw : p w ∈ aul q := by rw [hT]; exact hx
      have hsw : p w ∈ S a := by
        change aul q \ {p (c (e a)), p (c (e (M a)))} = S a at hS
        rw [← hS]
        exact ⟨hqw, hpair⟩
      have hin := lU a hsw
      exact (hwO hU).2 hin.2
  have hv : p v ∉ S a := fun hx =>
    (lU a hx).1 (cDn r (Fin.last k))
  refine ⟨j, hapos, ?_, ?_, ?_, ?_, cdN j, ?_⟩
  · simpa only [hj0, hj1, ← hMa] using lU a
  · simpa only [hj0, hj1, ← hMa] using nZ a
  · simpa only [hj0, hj1, ← hMa] using hw
  · simpa only [hj0, hj1, ← hMa] using hv
  · simpa only [hj0, hj1, ← hMa] using hq a
end PoincareMT.M25.abJ
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory HomologicalComplex Set
open scoped Topology
universe u
namespace Poincare.Topology.Orientation.ProjectivePlane
open Poincare.Topology
variable {X Y Z : Type u} [Qc X] [Qc Y]
  [Qc Z]
abbrev dKW (X : Type u) [Qc X] (x : X) (d : Nat) :=
  aiG ({x} : Set X) d
def e6J (f : C(X, Y)) (hf : Function.Injective f) (x : X) :
    bpK ({x} : Set X) ⟶
      bpK ({f x} : Set Y) :=
  aqg f (by
    intro z hz h
    exact hz (hf h))
def aJX (f : C(X, Y)) (hf : Function.Injective f) (x : X) (d : Nat) :
    dKW X x d ⟶ dKW Y (f x) d :=
  homologyMap (e6J f hf x) d
@[reassoc]
theorem rXm (f : C(X, Y)) (hf : Function.Injective f) (x : X) :
    agk ({x}ᶜ : Set X) ≫ e6J f hf x =
      aju.map (TopCat.ofHom f) ≫
        agk ({f x}ᶜ : Set Y) :=
  bjA _ _
@[simp]
theorem adww (x : X) :
    e6J (ContinuousMap.id X) Function.injective_id x =
      𝟙 (bpK ({x} : Set X)) := by
  apply (cancel_epi (agk ({x}ᶜ : Set X))).mp
  rw [rXm, Category.comp_id]
  change aju.map (𝟙 (TopCat.of X)) ≫ _ = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  rfl
@[reassoc]
theorem adwx (f : C(X, Y)) (g : C(Y, Z))
    (hf : Function.Injective f) (hg : Function.Injective g) (x : X) :
    e6J f hf x ≫ e6J g hg (f x) =
      e6J (g.comp f) (hg.comp hf) x :=
  diD _ _ _ _
@[simp]
theorem adv8 (x : X) (d : Nat) :
    aJX (ContinuousMap.id X) Function.injective_id x d =
      𝟙 (dKW X x d) := by
  rw [aJX, adww, homologyMap_id]
@[reassoc]
theorem dKX (f : C(X, Y)) (g : C(Y, Z))
    (hf : Function.Injective f) (hg : Function.Injective g) (x : X) (d : Nat) :
    aJX f hf x d ≫ aJX g hg (f x) d =
      aJX (g.comp f) (hg.comp hf) x d := by
  rw [aJX, aJX, ← homologyMap_comp, adwx]
  rfl
theorem rXn (f : C(X, Y)) (hf : Function.Injective f) (x : X) :
    e6J f hf x = aFZ f hf ({x} : Set X) ≫
      (c6t
        (congrArg (fun K : Set Y => Kᶜ) (image_singleton (f := f) (a := x)))).hom := by
  apply (cancel_epi (agk ({x}ᶜ : Set X))).mp
  rw [rXm, ← Category.assoc,
    eFr, Category.assoc,
    ekT]
theorem adwy [T2Space Y]
    (f : C(X, Y)) (hf : _root_.Topology.IsOpenEmbedding f) (x : X) (d : Nat) :
    IsIso (aJX f hf.injective x d) := by
  let : IsIso (homologyMap
      (aFZ f hf.injective ({x} : Set X)) d) :=
    e6N f hf ⟨{x}, isCompact_singleton⟩ d
  rw [aJX, rXn, homologyMap_comp]
  have : IsIso (homologyMap (c6t
      (congrArg (fun K : Set Y => Kᶜ) (image_singleton (f := f) (a := x)))).hom d) := by
    change IsIso ((homologyFunctor (ModuleCat.{u} Int) (ComplexShape.down Nat) d).map _)
    infer_instance
  infer_instance
def bRi [T2Space Y]
    (f : C(X, Y)) (hf : _root_.Topology.IsOpenEmbedding f) (x : X) (d : Nat) :
    dKW X x d ≃ₗ[Int] dKW Y (f x) d := by
  let := adwy f hf x d
  exact (asIso (aJX f hf.injective x d)).toLinearEquiv
theorem rXo [T2Space X] [T2Space Y]
    [LocallyCompactSpace X] (f : C(X, Y)) (hf : _root_.Topology.IsOpenEmbedding f)
    (omega : ∀ y : Y, dKW Y y 3) (x : X) :
    aJX f hf.injective x 3 (bNV f hf omega x) =
      omega (f x) := by
  let hK : f '' ({x} : Set X) ⊆ ({f x} : Set Y) := by
    rintro _ ⟨z, rfl, rfl⟩
    rfl
  let e := c6t
    (congrArg (fun K : Set Y => Kᶜ) (image_singleton (f := f) (a := x)))
  have hid : aP0 hK ≫ e.hom =
      𝟙 (bpK ({f x} : Set Y)) := by
    apply (cancel_epi (agk ({f x}ᶜ : Set Y))).mp
    rw [← Category.assoc, bBa,
      ekT, Category.comp_id]
  have hH : ahH hK 3 ≫ homologyMap e.hom 3 = 𝟙 _ := by
    rw [ahH, ← homologyMap_comp, hid, homologyMap_id]
  rw [aJX, rXn, homologyMap_comp,
    ModuleCat.comp_apply, dKY]
  exact congrArg (fun k => k (omega (f x))) hH
theorem adwz
    (f : C(X, Y)) (hf : Function.Injective f) {K : Set X} (x : X)
    (hx : x ∈ K) (d : Nat) :
    ahH (singleton_subset_iff.mpr hx) d ≫
        aJX f hf x d =
      homologyMap (aFZ f hf K) d ≫
        ahH
          (singleton_subset_iff.mpr (mem_image_of_mem f hx)) d := by
  rw [aJX, ahH,
    ahH, ← homologyMap_comp, ← homologyMap_comp]
  congr 1
  apply (cancel_epi (agk Kᶜ)).mp
  rw [← Category.assoc, bBa,
    e6J, bjA,
    ← Category.assoc, eFr,
    Category.assoc, bBa]
theorem ntx
    {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g)
    {A : Set X} {B : Set Y} (hf : MapsTo f A B) (hg : MapsTo g A B)
    (hH : ∀ t : unitInterval, MapsTo (fun x => H (t, x)) A B) (d : Nat) :
    homologyMap (aqg f hf) d =
      homologyMap (aqg g hg) d := by
  obtain ⟨h⟩ := fzA H hf hg hH
  exact h.homologyMap_eq d
end Poincare.Topology.Orientation.ProjectivePlane
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.qpX
open ahp
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
theorem qwe {X : Type*}
    (g : X → E3) (D : E3 → E3) (v : E3) (F : Real × Real → X)
    {a b t : Real}
    (hflat : ∀ s ∈ Icc a b, D (g (F (s, t))) = g (F (s, 0)) + t • v) :
    (D ∘ g) '' (F '' (Icc a b ×ˢ ({t} : Set Real))) =
      (fun s => g (F (s, 0)) + t • v) '' Icc a b := by
  ext y
  constructor
  · rintro ⟨q, ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩, rfl⟩
    have hut : u = t := hu
    subst u
    exact ⟨s, hs, (hflat s hs).symm⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨F (s, t), ⟨(s, t), ⟨hs, rfl⟩, rfl⟩, hflat s hs⟩
theorem zzk
    {X : Type*} [Qc X] {h : X → Real} {c : Real}
    (g : X → E3) (D : E3 → E3) (v : E3)
    (e : Qg E2 X)
    (zF : ∀ x ∈ e.source, h (e x) = c - x 0 ^ 2 + x 1 ^ 2)
    {r w η : Real} (hw : 0 < w) (hηw : η < w)
    (hrs : agC r ⊆ e.source)
    {a b : Fin 2 → Real}
    {F : Fin 2 → Qg (Real × Real) X}
    (hFs : ∀ i, (F i).source = Ioo (a i - w) (b i + w) ×ˢ Ioo (-w) w)
    (bph : ∀ i z, z ∈ (F i).source → h (F i z) = c + z.2)
    (sW : h ⁻¹' Icc (c - η) (c + η) ⊆
      e '' aiU r ∪ ⋃ i, F i '' (Icc (a i) (b i) ×ˢ Icc (-η) η))
    (hflat : ∀ i t, t ∈ Icc (-η) η → ∀ s ∈ Icc (a i) (b i),
      D (g (F i (s, t))) = g (F i (s, 0)) + t • v)
    {t : Real} (ht : t ∈ Icc (-η) η) :
    (D ∘ g) '' (h ⁻¹' {c + t}) =
      (D ∘ g ∘ e) '' (agC r ∩ {x : E2 | -(x 0)^2 + (x 1)^2 = t}) ∪
      ⋃ i, (fun s => g (F i (s, 0)) + t • v) '' Icc (a i) (b i) := by
  rw [zLV e zF hw hηw hrs
    hFs bph sW ht, image_union, image_iUnion, ← image_comp]
  congr 1
  apply iUnion_congr
  intro i
  exact qwe g D v (F i) (hflat i t ht)
theorem zzl
    {X : Type*} [Qc X] {h : X → Real} {c r η t : Real}
    (g : X → E3) (D : E3 → E3) (v : E3)
    (e : Qg E2 X)
    (F : Fin 2 → Qg (Real × Real) X)
    (a b A B : Fin 2 → Real)
    (hA : ∀ i, a i ≤ A i) (hB : ∀ i, B i ≤ b i)
    (ayC : (h ⁻¹' {c + t}) \ e '' aiU r =
      ⋃ i, F i '' (Icc (A i) (B i) ×ˢ ({t} : Set Real)))
    (hflat : ∀ i t, t ∈ Icc (-η) η → ∀ s ∈ Icc (a i) (b i),
      D (g (F i (s, t))) = g (F i (s, 0)) + t • v)
    (ht : t ∈ Icc (-η) η) :
    (D ∘ g) '' ((h ⁻¹' {c + t}) \ e '' aiU r) =
      ⋃ i, (fun s => g (F i (s, 0)) + t • v) '' Icc (A i) (B i) := by
  rw [ayC, image_iUnion]
  apply iUnion_congr
  intro i
  apply qwe
  intro s hs
  exact hflat i t ht s ⟨(hA i).trans hs.1, hs.2.trans (hB i)⟩
end Poincare.Manifold.kG.Saddle.qpX
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Topology
namespace Poincare.Manifold.kG.ahp
private abbrev E2 := Qa Real (Fin 2)
def eAm {M : Type*} [Qc M]
    (F : Fin 2 → Qg (Real × Real) M)
    (a b : Fin 2 → Real) (t : Real) (i : Fin 2) : Set M :=
  F i '' (Icc (a i) (b i) ×ˢ ({t} : Set Real))
theorem muI {M : Type*} [Qc M]
    (F : Fin 2 → Qg (Real × Real) M)
    (a b : Fin 2 → Real) (t : Real) (hab : ∀ i, a i ≤ b i)
    (hsource : ∀ i, Icc (a i) (b i) ×ˢ ({t} : Set Real) ⊆ (F i).source)
    (hdisjoint : Pairwise (fun i j => Disjoint (F i).target (F j).target)) :
    (∀ i, Ql (eAm F a b t i) ∧ IsConnected (eAm F a b t i)) ∧
      Pairwise (fun i j => Disjoint (eAm F a b t i) (eAm F a b t j)) := by
  constructor
  · intro i
    refine ⟨(isCompact_Icc.prod isCompact_singleton).image_of_continuousOn
      ((F i).continuousOn.mono (hsource i)), ?_⟩
    exact ((isConnected_Icc (hab i)).prod isConnected_singleton).image
      (F i) ((F i).continuousOn.mono (hsource i))
  · intro i j hij
    exact (hdisjoint hij).mono ((F i).mapsTo.mono_left (hsource i)).image_subset
      ((F j).mapsTo.mono_left (hsource j)).image_subset
theorem qwa {M : Type*} [Qc M]
    (F : Fin 2 → Qg (Real × Real) M)
    (a b : Fin 2 → Real) (t : Real) (hab : ∀ i, a i ≤ b i)
    (hsource : ∀ i, Icc (a i) (b i) ×ˢ ({t} : Set Real) ⊆ (F i).source)
    (hdisjoint : Pairwise (fun i j => Disjoint (F i).target (F j).target))
    (L : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2))
    (q : Fin 2 × Fin 2 → M)
    (rP : ∀ k, F k.1 (bng a b k, t) = q (L k))
    (j : Fin 2 × Fin 2) (i : Fin 2) :
    q j ∈ eAm F a b t i ↔ (L.symm j).1 = i := by
  have bO9 (k : Fin 2 × Fin 2) : q (L k) ∈ eAm F a b t k.1 := by
    refine ⟨(bng a b k, t), ⟨?_, rfl⟩, rP k⟩
    unfold bng
    split_ifs <;> exact ⟨by linarith [hab k.1], by linarith [hab k.1]⟩
  have hj : q j ∈ eAm F a b t (L.symm j).1 := by
    simpa only [L.apply_symm_apply] using bO9 (L.symm j)
  constructor
  · intro hi
    by_contra hn
    exact disjoint_left.mp ((muI F a b t hab hsource hdisjoint).2 hn) hj hi
  · intro heq
    exact heq ▸ hj
theorem zL6 {M : Type*} [Qc M] [T2Space M]
    (F : Fin 2 → Qg (Real × Real) M)
    (a b : Fin 2 → Real) (hab : ∀ i, a i ≤ b i)
    (hsource : ∀ i, Icc (a i) (b i) ×ˢ ({0} : Set Real) ⊆ (F i).source)
    (hdisjoint : Pairwise (fun i j => Disjoint (F i).target (F j).target))
    {K : Set M} (hcover : (⋃ i, eAm F a b 0 i) = K)
    (L : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2))
    (q : Fin 2 × Fin 2 → M)
    (rP : ∀ k, F k.1 (bng a b k, 0) = q (L k))
    (i j : Fin 2 × Fin 2) :
    (L.symm i).1 = (L.symm j).1 ↔ q i ∈ connectedComponentIn K (q j) := by
  have hg := muI F a b 0 hab hsource hdisjoint
  exact Poincare.Topology.zL7
    (eAm F a b 0) (fun i => (hg.1 i).1.isClosed)
    (fun i => (hg.1 i).2.isPreconnected) hg.2 hcover q (fun j => (L.symm j).1)
    (fun j => (qwa F a b 0 hab hsource hdisjoint L q rP j _).mpr rfl) i j
theorem qqO {M : Type*} [Qc M] [T2Space M]
    {h : M → Real} {c r η : Real}
    (e : Qg E2 M) (hr : 0 < r)
    (hrs : agC r ⊆ e.source)
    (zF : ∀ x ∈ e.source, h (e x) = c - x 0 ^ 2 + x 1 ^ 2)
    (F : Fin 2 → Qg (Real × Real) M)
    (a b a₀ b₀ : Fin 2 → Real) (hη : 0 < η)
    (hchain : ∀ i, a i < a₀ i ∧ a₀ i < b₀ i ∧ b₀ i < b i)
    (afm : ∀ i, Icc (a i) (b i) ×ˢ Icc (-η) η ⊆ (F i).source)
    (ju : ∀ i z, z ∈ (F i).source → h (F i z) = c + z.2)
    (hdisjoint : Pairwise (fun i j => Disjoint (F i).target (F j).target))
    (agO : (⋃ i, F i '' (Icc (a₀ i) (b₀ i) ×ˢ ({0} : Set Real))) =
      (h ⁻¹' {c}) \ e '' aiU r)
    (rP : ∀ i, range (fun j : Fin 2 × Fin 2 => e (contact r j)) ∩
      (F i '' (Icc (a₀ i) (b₀ i) ×ˢ ({0} : Set Real))) =
        {F i (a₀ i, 0), F i (b₀ i, 0)})
    (sW : h ⁻¹' Icc (c - η) (c + η) ⊆ e '' aiU r ∪
      ⋃ i, F i '' (Icc (a i) (b i) ×ˢ Icc (-η) η))
    (hpair : (∀ i j : Fin 2 × Fin 2,
      e (contact r i) ∈ connectedComponentIn ((h ⁻¹' {c}) \ e '' aiU r)
        (e (contact r j)) ↔ i.1 = j.1) ∨
      (∀ i j : Fin 2 × Fin 2,
      e (contact r i) ∈ connectedComponentIn ((h ⁻¹' {c}) \ e '' aiU r)
        (e (contact r j)) ↔ i.2 = j.2)) :
    ∃ δ : Real, 0 < δ ∧ δ < η ∧ δ < r ^ 2 ∧
      ((∀ t : Real, 0 < t → t ≤ δ →
          IsConnected (h ⁻¹' {c + t}) ∧
          Nat.card (ConnectedComponents (h ⁻¹' {c - t})) = 2 ∧
          ∃ C : Fin 2 → Set M,
            Pairwise (fun i j => Disjoint (C i) (C j)) ∧
            (∀ i, bM1 e r t i ⊆ C i) ∧
            ∀ i q, q ∈ C i → connectedComponentIn (h ⁻¹' {c - t}) q = C i) ∨
       (∀ t : Real, 0 < t → t ≤ δ →
          IsConnected (h ⁻¹' {c - t}) ∧
          Nat.card (ConnectedComponents (h ⁻¹' {c + t})) = 2 ∧
          ∃ C : Fin 2 → Set M,
            Pairwise (fun i j => Disjoint (C i) (C j)) ∧
            (∀ i, coq e r t i ⊆ C i) ∧
            ∀ i q, q ∈ C i → connectedComponentIn (h ⁻¹' {c + t}) q = C i)) := by
  classical
  obtain ⟨δ, L, A, B, hδ, hδη, hδr, hL, _, z4⟩ :=
    mpM e hr hrs zF F a b a₀ b₀ hη hchain afm
      ju hdisjoint agO rP sW
  let K (t : Real) := eAm F (fun i => A i t) (fun i => B i t) t
  let k (j : Fin 2 × Fin 2) := (L.symm j).1
  have dpj (i : Fin 2) : Icc (a₀ i) (b₀ i) ×ˢ ({0} : Set Real) ⊆ (F i).source := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have ht0 : t = 0 := ht
    subst t
    exact afm i ⟨⟨(hchain i).1.le.trans hs.1, hs.2.trans (hchain i).2.2.le⟩,
      by constructor <;> linarith⟩
  have hk (i j : Fin 2 × Fin 2) : k i = k j ↔
      e (contact r i) ∈ connectedComponentIn ((h ⁻¹' {c}) \ e '' aiU r)
        (e (contact r j)) :=
    zL6 F a₀ b₀ (fun i => (hchain i).2.1.le) dpj
      hdisjoint agO L (fun j => e (contact r j)) hL i j
  have ad5 (t : Real) (ht : t ∈ Icc (-δ) δ) :
      (∀ i, Ql (K t i) ∧ IsConnected (K t i)) ∧
        Pairwise (fun i j => Disjoint (K t i) (K t j)) := by
    apply muI F (fun i => A i t) (fun i => B i t) t _ _ hdisjoint
    · intro i
      obtain ⟨_, _, _, hAB, _⟩ := (z4 t ht).1 i
      exact hAB.le
    · intro i
      obtain ⟨_, _, _, _, _, hs, _⟩ := (z4 t ht).1 i
      exact hs
  have hcover (t : Real) (ht : t ∈ Icc (-δ) δ) :
      (⋃ i, K t i) = (h ⁻¹' {c + t}) \ e '' aiU r := (z4 t ht).2.symm
  have kS (t : Real) (ht : t ∈ Icc (-δ) δ) (j : Fin 2 × Fin 2) :
      e (bbf r t j) ∈ K t (k j) := by
    apply (qwa F (fun i => A i t) (fun i => B i t) t
      (fun i => ((z4 t ht).1 i).2.2.2.1.le)
      (fun i => ((z4 t ht).1 i).2.2.2.2.2.1)
      hdisjoint L (fun j => e (bbf r t j)) ?_ j _).mpr rfl
    rintro ⟨i, l⟩
    obtain ⟨_, _, _, _, _, _, ha, hb, _⟩ := (z4 t ht).1 i
    fin_cases l
    · exact ha
    · exact hb
  refine ⟨δ, hδ, hδη, hδr, ?_⟩
  rcases hpair with hp | hp
  · left
    intro t ht htδ
    have htp : t ∈ Icc (-δ) δ := ⟨by linarith, htδ⟩
    have htn : -t ∈ Icc (-δ) δ := ⟨by linarith, by linarith⟩
    have htr := htδ.trans_lt hδr
    have eAn (i j : Fin 2 × Fin 2) : k i = k j ↔ i.1 = j.1 :=
      (hk i j).trans (hp i j)
    have j4 := zLW e hr ht htr hrs zF
      (K t) (fun i => ((ad5 t htp).1 i).2) (hcover t htp) k (kS t htp) eAn
    have muJ : (⋃ i, K (-t) i) = (h ⁻¹' {c - t}) \ e '' aiU r := by
      simpa only [sub_eq_add_neg] using hcover (-t) htn
    obtain ⟨E, hE, hEd, hcard⟩ := zLZ
      e hr ht htr hrs zF (K (-t)) (fun i => ((ad5 (-t) htn).1 i).1.isClosed)
      (fun i => ((ad5 (-t) htn).1 i).2) (ad5 (-t) htn).2 muJ
      k (kS (-t) htn) eAn
    exact ⟨j4, hcard, (fun i => bM1 e r t i ∪ K (-t) (E i)),
      hEd, (fun _ => subset_union_left), hE⟩
  · right
    intro t ht htδ
    have htp : t ∈ Icc (-δ) δ := ⟨by linarith, htδ⟩
    have htn : -t ∈ Icc (-δ) δ := ⟨by linarith, by linarith⟩
    have htr := htδ.trans_lt hδr
    have qwb (i j : Fin 2 × Fin 2) : k i = k j ↔ i.2 = j.2 :=
      (hk i j).trans (hp i j)
    have muJ : (⋃ i, K (-t) i) = (h ⁻¹' {c - t}) \ e '' aiU r := by
      simpa only [sub_eq_add_neg] using hcover (-t) htn
    have jG := zLX e hr ht htr hrs zF
      (K (-t)) (fun i => ((ad5 (-t) htn).1 i).2) muJ
      k (kS (-t) htn) qwb
    obtain ⟨E, hE, hEd, hcard⟩ := zLY
      e hr ht htr hrs zF (K t) (fun i => ((ad5 t htp).1 i).1.isClosed)
      (fun i => ((ad5 t htp).1 i).2) (ad5 t htp).2 (hcover t htp)
      k (kS t htp) qwb
    exact ⟨jG, hcard, (fun i => coq e r t i ∪ K t (E i)),
      hEd, (fun _ => subset_union_left), hE⟩
end Poincare.Manifold.kG.ahp
end
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
theorem abyw
    {E X : Type*} [Qd E] [Qf ℝ E] [Qc X]
    {C L : Set X} (hL : IsClosed L) {q : ℝ → X}
    (hzero : q 0 ∈ frontier L) (hone : q 1 ∈ frontier L)
    (kZ : ∀ t ∈ Ioo (0 : ℝ) 1, q t ∉ L)
    (hqC : MapsTo q (Icc (0 : ℝ) 1) (interior C))
    (K A D : SimplicialComplex ℝ E) (hAK : A ≤ K) (hDK : D ≤ K)
    (kL : ∀ t ∈ K.faces, (∀ p ∈ t, p ∈ D.vertices) → t ∈ D.faces)
    (hfinite : (A.space ∩ D.space).Finite) (g : E → X)
    (fw5 : MapsTo g A.space (q '' Icc (0 : ℝ) 1))
    (cW : ∀ z ∈ A.space, g z ∈ frontier L → z ∈ D.space)
    {s : Finset E} (hs : s ∈ A.faces) (hcard : s.card = 2) :
    ∃ p ∈ s, g p ∈ interior (C \ interior L) := by
  obtain ⟨p, hps, hpD⟩ :=
    m0O hAK kL hfinite hs hcard
  have hpA : p ∈ A.space := A.subset_space hs hps
  have rfz : g p ∉ frontier L := by
    intro h
    exact hpD (dZA hAK hDK hfinite
      hpA (cW p hpA h)).2
  obtain ⟨t, ht, hgt⟩ := fw5 hpA
  have ht0 : t ≠ 0 := by
    intro he
    apply rfz
    rw [← hgt, he]
    exact hzero
  have ht1 : t ≠ 1 := by
    intro he
    apply rfz
    rw [← hgt, he]
    exact hone
  have m1X : g p ∉ L := by
    rw [← hgt]
    exact kZ t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
  have hgpC : g p ∈ interior C := hgt ▸ hqC ht
  have hopen : IsOpen (interior C \ L) := isOpen_interior.sdiff hL
  have hsub : interior C \ L ⊆ C \ interior L :=
    fun _ hx => ⟨interior_subset hx.1, fun hy => hx.2 (interior_subset hy)⟩
  exact ⟨p, hps, interior_maximal hsub hopen ⟨hgpC, m1X⟩⟩
end PoincareMT.aY
end
section
open Set
open scoped BigOperators
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qd E] [Qf ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
  (c : K.faces → E)
  (hc : ∀ s : K.faces, ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
    (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c s)
theorem rgn
    {L : SimplicialComplex ℝ E} [Fintype L.faces] (hLK : L ≤ K) :
    L.aK3 (fun s => c ⟨s.val, hLK s.property⟩)
      (fun s => hc ⟨s.val, hLK s.property⟩) ≤ K.aK3 c hc := by
  classical
  let i : L.faces → K.faces := fun s => ⟨s.val, hLK s.property⟩
  intro t ht
  obtain ⟨a, ha, hchain, rfl⟩ :=
    (L.bwX (fun s => c (i s)) (fun s => hc (i s)) t).mp ht
  apply (K.bwX c hc _).mpr
  refine ⟨a.image i, ha.image i, ?_, ?_⟩
  · intro s hs t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
    exact hchain u hu v hv
  · rw [Finset.image_image]
    rfl
variable (d : K.faces → E)
  (hd : ∀ s : K.faces, ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
    (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = d s)
include hd in
theorem rgo {f : E → E}
    (hf : (K.aK3 c hc).n9 f)
    (akf : ∀ s : K.faces, f (c s) = d s)
    {L : SimplicialComplex ℝ E} (hLK : L ≤ K) : MapsTo f L.space L.space := by
  classical
  let : Fintype L.faces := ((Set.toFinite K.faces).subset (fun _ hs => hLK hs)).fintype
  let i : L.faces → K.faces := fun s => ⟨s.val, hLK s.property⟩
  let C := L.aK3 (fun s => c (i s)) (fun s => hc (i s))
  let D := L.aK3 (fun s => d (i s)) (fun s => hd (i s))
  have hC : C ≤ K.aK3 c hc :=
    K.rgn c hc hLK
  have hfC : C.n9 f :=
    hf.cVI (fun s hs => ⟨s, hC hs, Subset.rfl⟩)
  have q7 : ∀ s ∈ C.faces, ∃ t ∈ D.faces,
      f '' (s : Set E) ⊆ (t : Set E) := by
    intro s hs
    obtain ⟨a, ha, hchain, rfl⟩ :=
      (L.bwX (fun s => c (i s)) (fun s => hc (i s)) s).mp hs
    refine ⟨a.image (fun s => d (i s)),
      (L.bwX (fun s => d (i s)) (fun s => hd (i s)) _).mpr
        ⟨a, ha, hchain, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨s, hs, (akf (i s)).symm⟩
  have hCs : C.space = L.space :=
    L.e4e (fun s => c (i s)) (fun s => hc (i s))
  have hDs : D.space = L.space :=
    L.e4e (fun s => d (i s)) (fun s => hd (i s))
  intro x hx
  have hxC : x ∈ C.space := hCs.symm ▸ hx
  exact hDs ▸ hfC.iXW q7 hxC
theorem rgp {f g : E → E}
    (hf : (K.aK3 c hc).n9 f)
    (hg : (K.aK3 d hd).n9 g)
    (hfc : ∀ s : K.faces, f (c s) = d s)
    (hgd : ∀ s : K.faces, g (d s) = c s)
    (hfg : RightInvOn g f K.space)
    {L : SimplicialComplex ℝ E} (hLK : L ≤ K) : f '' L.space = L.space := by
  have bX9 := K.rgo c hc d hd hf hfc hLK
  have kmP := K.rgo d hd c hc hg hgd hLK
  apply Subset.antisymm bX9.image_subset
  intro x hx
  exact ⟨g x, kmP hx, hfg (zV hLK hx)⟩
theorem abAR {f : E → E}
    (hf : (K.aK3 c hc).n9 f)
    {L : SimplicialComplex ℝ E} (hLK : L ≤ K)
    (hfix : ∀ s : L.faces, f (c ⟨s.val, hLK s.property⟩) = c ⟨s.val, hLK s.property⟩) :
    EqOn f id L.space := by
  classical
  let : Fintype L.faces := ((Set.toFinite K.faces).subset (fun _ hs => hLK hs)).fintype
  let i : L.faces → K.faces := fun s => ⟨s.val, hLK s.property⟩
  let C := L.aK3 (fun s => c (i s)) (fun s => hc (i s))
  have hC : C ≤ K.aK3 c hc :=
    K.rgn c hc hLK
  have hfC : C.n9 f :=
    hf.cVI (fun s hs => ⟨s, hC hs, Subset.rfl⟩)
  have heq : EqOn f id C.space :=
    hfC.c5b (C.wY (ContinuousAffineMap.id ℝ E)) (by
      intro x hx
      obtain ⟨s, rfl⟩ :=
        (L.e4d (fun s => c (i s))
          (fun s => hc (i s))).subset hx
      exact hfix s)
  have hCs : C.space = L.space :=
    L.e4e (fun s => c (i s)) (fun s => hc (i s))
  rwa [hCs] at heq
end Geometry.SimplicialComplex
end
section
open Set
namespace OpenPartialHomeomorph
theorem m01
    {X E : Type*} [Qc X] [Qd E]
    [Qf ℝ E] [FiniteDimensional ℝ E]
    (B : Qg X E) {C L : Set X}
    (hsource : B.source ⊆ interior C)
    (ell : E →ᴬ[ℝ] ℝ) (hell : ell.toAffineMap.linear ≠ 0)
    (kF : ∀ x ∈ B.source, x ∈ L ↔ 0 ≤ ell (B x)) :
    (∀ x ∈ B.source, x ∈ C \ interior L ↔ 0 ≤ (-ell) (B x)) ∧
      ∀ x ∈ B.source, x ∈ frontier (C \ interior L) ↔ x ∈ frontier L := by
  have hopen : IsOpenMap (ell : E → ℝ) := ell.toAffineMap.isOpenMap ell.continuous
    (ell.toAffineMap.linear_surjective_iff.mp (LinearMap.surjective hell))
  have hInt : interior {z | 0 ≤ ell z} = {z | 0 < ell z} := by
    change interior ((ell : E → ℝ) ⁻¹' Ici 0) = (ell : E → ℝ) ⁻¹' Ioi 0
    rw [← hopen.preimage_interior_eq_interior_preimage ell.continuous, interior_Ici]
  have himage : B.IsImage L {z | 0 ≤ ell z} := fun {x} hx => (kF x hx).symm
  have hinterior (x : X) (hx : x ∈ B.source) :
      x ∈ interior L ↔ 0 < ell (B x) := by
    have h := himage.interior.apply_mem_iff hx
    rw [hInt] at h
    exact h.symm
  have hext (x : X) (hx : x ∈ B.source) :
      x ∈ C \ interior L ↔ 0 ≤ (-ell) (B x) := by
    change (x ∈ C ∧ x ∉ interior L) ↔ 0 ≤ -ell (B x)
    rw [hinterior x hx, not_lt, neg_nonneg]
    exact and_iff_right (interior_subset (hsource hx))
  have hneg : (-ell).toAffineMap.linear ≠ 0 := by
    change -ell.toAffineMap.linear ≠ 0
    exact neg_ne_zero.mpr hell
  refine ⟨hext, ?_⟩
  intro x hx
  have cW := (B.aN7 ell hell kF).apply_mem_iff hx
  have eiX :=
    (B.aN7 (-ell) hneg hext).apply_mem_iff hx
  change -ell (B x) = 0 ↔ x ∈ frontier (C \ interior L) at eiX
  change ell (B x) = 0 ↔ x ∈ frontier L at cW
  exact eiX.symm.trans ((neg_eq_zero).trans cW)
end OpenPartialHomeomorph
end
section
namespace Geometry.SimplicialComplex
open bnj
variable {E : Type*} [Qd E] [Qf ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E] (K : SimplicialComplex ℝ E)
  [Fintype K.vertices]
theorem rhw (u : K.vertices) :
    K.buq
      (K.lJ.toPreAbstractSimplicialComplex.cWh u
        (K.lJ.singleton_mem u)) =
      (⟨u, K.vertices_subset_space u.property⟩ : K.space) := by
  apply Subtype.ext
  exact km8 _ u
theorem abDL {u v : K.vertices}
    (h : K.lJ.pZ.Adj u v) (t : unitInterval) :
    K.buq (K.lJ.gbL h t) =
      K.cVS h t := by
  apply Subtype.ext
  change bQ8 ((↑) : K.vertices → E)
      (AffineMap.lineMap (Pi.single u 1 : K.vertices → ℝ)
        (Pi.single v 1 : K.vertices → ℝ) (t : ℝ)) =
    AffineMap.lineMap (u : E) (v : E) (t : ℝ)
  simp [AffineMap.lineMap_apply, km8]
theorem abDM {u v : K.vertices}
    (w : K.lJ.pZ.Walk u v) (t : unitInterval) :
    K.buq (K.lJ.gbM w t) =
      K.bBq w t := by
  induction w generalizing t with
  | nil => exact K.rhw _
  | cons h w ih =>
    change K.buq
        (((K.lJ.gbL h).trans
          (K.lJ.gbM w)) t) =
      ((K.cVS h).trans (K.bBq w)) t
    simp only [Path.trans_apply]
    split_ifs
    · exact K.abDL h _
    · exact ih _
theorem rdQ
    (c : K.lJ.toPreAbstractSimplicialComplex.aAa)
    {u : K.vertices} (w : K.lJ.pZ.Walk u u)
    (hw : c.dZL w ≠ 0) :
    ¬(K.bBq w).Homotopic (Path.refl _) := by
  rintro ⟨H⟩
  apply K.lJ.abDN c w hw
  have coW (t : unitInterval) : K.buq.symm
      (K.bBq w t) = K.lJ.gbM w t := by
    rw [← K.abDM w t]
    exact K.buq.symm_apply_apply _
  have hv : K.buq.symm
      (⟨u, K.vertices_subset_space u.property⟩ : K.space) =
      K.lJ.toPreAbstractSimplicialComplex.cWh u
        (K.lJ.singleton_mem u) := by
    rw [← K.rhw u]
    exact K.buq.symm_apply_apply _
  refine ⟨{
    toFun := fun z => K.buq.symm (H z)
    continuous_toFun := K.buq.symm.continuous.comp H.continuous
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    exact (congrArg K.buq.symm (H.map_zero_left t)).trans (coW t)
  · intro t
    exact (congrArg K.buq.symm (H.map_one_left t)).trans hv
  · intro t x hx
    exact (congrArg K.buq.symm (H.prop t x hx)).trans (coW x)
end Geometry.SimplicialComplex
end
section
open scoped BigOperators
namespace PreAbstractSimplicialComplex.afK
variable {V : Type*} [Fintype V] (A : PreAbstractSimplicialComplex V)
abbrev br4 := (e : Edge A) × (azV A e)
open Classical in
noncomputable def bKq
    (k9 : ∀ e : Edge A, (azV A e).card = 2) :
    Equiv.Perm (br4 A) :=
  Equiv.sigmaCongrRight fun e =>
    let index := Finset.equivFinOfCardEq (k9 e)
    (index.trans (Equiv.swap (0 : Fin 2) 1)).trans index.symm
theorem m3a
    (k9 : ∀ e : Edge A, (azV A e).card = 2)
    (d : br4 A) : (bKq A k9 d).1 = d.1 := rfl
theorem rhh
    (k9 : ∀ e : Edge A, (azV A e).card = 2) :
    Function.Involutive (bKq A k9) := by
  classical
  rintro ⟨e, t⟩
  simp [bKq]
theorem rhj
    (k9 : ∀ e : Edge A, (azV A e).card = 2)
    (d : br4 A) : bKq A k9 d ≠ d := by
  classical
  rcases d with ⟨e, t⟩
  intro he
  have ht := (Sigma.mk.inj_iff.mp he).2
  have hte : ((Finset.equivFinOfCardEq (k9 e)).symm
      (Equiv.swap (0 : Fin 2) 1 (Finset.equivFinOfCardEq (k9 e) t))) = t :=
    eq_of_heq ht
  have hi := congrArg (Finset.equivFinOfCardEq (k9 e)) hte
  simp only [Equiv.apply_symm_apply] at hi
  generalize hx : Finset.equivFinOfCardEq (k9 e) t = x at hi
  fin_cases x <;> norm_num [Equiv.swap_apply_def] at hi
theorem m28
    (k9 : ∀ e : Edge A, (azV A e).card = 2)
    (d : br4 A) : (bKq A k9 d).2.val ≠ d.2.val := by
  rcases d with ⟨e, t⟩
  intro he
  apply rhj A k9 ⟨e, t⟩
  apply Sigma.ext (m3a A k9 ⟨e, t⟩)
  exact heq_of_eq (Subtype.ext he)
open Classical in
theorem abCU
    (k9 : ∀ e : Edge A, (azV A e).card = 2)
    (d : br4 A) :
    azV A d.1 = {d.2.val, (bKq A k9 d).2.val} := by
  apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact d.2.property
    · rw [Finset.mem_singleton] at ht
      subst t
      exact (bKq A k9 d).2.property
  · rw [k9, Finset.card_pair (m28 A k9 d).symm]
open Classical in
theorem m27
    (k9 : ∀ e : Edge A, (azV A e).card = 2) :
    Fintype.card (br4 A) = 2 * Fintype.card (Edge A) := by
  classical
  simp only [br4, Fintype.card_sigma, Fintype.card_coe, k9,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]
  omega
open Classical in
theorem abC3
    (k9 : ∀ e : Edge A, (azV A e).card = 2) :
    Equiv.Perm.sign (bKq A k9) =
      (-1 : ℤˣ) ^ Fintype.card (Edge A) := by
  classical
  have hsq : bKq A k9 ^ 2 = 1 := by
    apply Equiv.ext
    intro d
    exact rhh A k9 d
  let : IsEmpty (Function.fixedPoints (bKq A k9)) :=
    ⟨fun d => rhj A k9 d.val d.property⟩
  have hzero : Fintype.card (Function.fixedPoints (bKq A k9)) = 0 :=
    Fintype.card_eq_zero
  rw [Equiv.Perm.sign_of_pow_two_eq_one hsq, hzero,
    Nat.sub_zero, m27 A k9]
  simp
end PreAbstractSimplicialComplex.afK
end
section
open Set
namespace Geometry.SimplicialComplex
theorem klj
    {E : Type*} [Qd E] [Qf ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) {n : ℕ} (p : Fin (n + 2) → E)
    (u6 : ∀ i : Fin (n + 1), {p i.castSucc, p i.succ} ∈ K.faces)
    (hcover : K.space = ⋃ i : Fin (n + 1), segment ℝ (p i.castSucc) (p i.succ))
    (s : Finset E) :
    s ∈ K.faces ↔ s.Nonempty ∧ ∃ i : Fin (n + 1), s ⊆ {p i.castSucc, p i.succ} := by
  constructor
  · intro hs
    have hne := K.nonempty_of_mem_faces hs
    obtain ⟨x, hx⟩ := (intrinsicInterior_nonempty (convex_convexHull ℝ (s : Set E))).mpr
      (convexHull_nonempty_iff.mpr hne.to_set)
    have hxK := K.convexHull_subset_space hs (intrinsicInterior_subset hx)
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.subset hxK)
    refine ⟨hne, i, K.aIr hs (u6 i) hx ?_⟩
    simpa only [Finset.coe_pair, convexHull_pair] using hi
  · rintro ⟨hne, i, hsi⟩
    exact K.down_closed (u6 i) hsi hne
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qd E] [Qf ℝ E]
  [FiniteDimensional ℝ E]
theorem mXG
    (K P : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hPK : P ≤ K) :
    ∃ N : SimplicialComplex ℝ E, N ≤ K ∧ N.faces.Finite ∧
      N.space = closure (K.space \ P.space) ∧
      ∀ L : SimplicialComplex ℝ E, L ≤ K →
        L.space ⊆ closure (K.space \ P.space) → L ≤ N := by
  let T := closure (K.space \ P.space)
  let N : SimplicialComplex ℝ E :=
    { faces := {s | s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ T}
      indep := fun hs => K.indep hs.1
      isRelLowerSet_faces := by
        intro s hs
        refine ⟨K.nonempty_of_mem_faces hs.1, ?_⟩
        intro t hts ht
        exact ⟨K.down_closed hs.1 hts ht, (convexHull_mono hts).trans hs.2⟩
      inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1 }
  have hNK : N ≤ K := fun _ hs => hs.1
  have hN : N.faces.Finite := hK.subset hNK
  have hNT : N.space ⊆ T := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact hs.2 hxs
  have lU : K.space \ P.space ⊆ N.space := by
    rintro x ⟨hxK, hxP⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hxK
    have hsP : s ∉ P.faces := fun hsP => hxP (P.convexHull_subset_space hsP hxs)
    have hrel : intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ⊆ K.space \ P.space := by
      intro y hy
      refine ⟨K.convexHull_subset_space hs (intrinsicInterior_subset hy), ?_⟩
      intro hyP
      obtain ⟨t, ht, hyt⟩ := mem_space_iff.mp hyP
      exact hsP (P.down_closed ht
        (K.aIr hs (hPK ht) hy hyt)
        (K.nonempty_of_mem_faces hs))
    have n8 : convexHull ℝ (s : Set E) ⊆ T :=
      (convex_convexHull ℝ (s : Set E)).e0X.trans
        (closure_mono hrel)
    exact N.convexHull_subset_space ⟨hs, n8⟩ hxs
  refine ⟨N, hNK, hN, hNT.antisymm ?_, ?_⟩
  · exact closure_minimal lU (N.adC hN).isClosed
  · intro L hLK hLT s hs
    exact ⟨hLK hs, (L.convexHull_subset_space hs).trans hLT⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry unitInterval
namespace Geometry.SimplicialComplex
theorem abhF
    {E ι : Type*} [Qd E] [Qf ℝ E]
    [FiniteDimensional ℝ E] [Finite ι]
    (J Q : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    (hcv : Convex ℝ J.space) (hQJ : Q ≤ J)
    (cW : frontier J.space ⊆ Q.space)
    {v : E} (hv : v ∈ J.vertices) (hvQ : v ∉ Q.vertices)
    (A : AffineSubspace ℝ E) (hvA : v ∈ A)
    (B : ι → AffineSubspace ℝ E) (hB : ∀ i, ¬A ≤ B i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : I → E ≃ₜ E,
      Qs (fun p : I × E => H p.1 p.2) ∧
      Qs (fun p : I × E => (H p.1).symm p.2) ∧
      (∀ x, H 0 x = x) ∧
      (∀ t x, x ∉ interior J.space → H t x = x) ∧
      (∀ t x, x ∈ Q.space → H t x = x) ∧
      (∀ t w, w ∈ J.vertices → w ≠ v → H t w = w) ∧
      (∀ t, H t '' J.space = J.space ∧
        ∃ e : J.space ≃ₜ J.space, e.f8 ∧
          ∀ x : J.space, (e x : E) = H t x) ∧
      (∀ t x, dist (H t x) x < ε) ∧
      (∀ t x, H t x - x ∈ A.direction) ∧
      (∀ i, H 1 v ∉ B i) ∧ ∀ t, J.n9 (H t) := by
  obtain ⟨u, hu⟩ := A.abhP hvA B hB
  obtain ⟨g, hg, hgv, hgw, hgb, hgQ⟩ :=
    J.q1c Q hQJ hv hvQ
  let f : E → E := fun x => g x • (u : E)
  have hf : J.n9 f :=
    hg.postcomp ((ContinuousLinearMap.id ℝ ℝ).smulRight (u : E)).toContinuousAffineMap
  have hfzero : ∀ x ∈ frontier J.space, f x = 0 := by
    intro x hx
    change g x • (u : E) = 0
    rw [hgQ (cW hx)]
    simp
  obtain ⟨δ, hδ, G, bZ8, apS, eis, eDC⟩ :=
    (hf.afb hJ).kcg hcv hfzero
  have hbound : 0 < min δ (ε / (‖(u : E)‖ + 1)) :=
    lt_min hδ (div_pos hε (by positivity))
  obtain ⟨a, ha, kO⟩ := hu hbound
  have haδ : a ≤ δ := ha.2.le.trans (min_le_left _ _)
  have gtC : a * ‖(u : E)‖ < ε := by
    have cQ := ha.2.trans_le (min_le_right δ (ε / (‖(u : E)‖ + 1)))
    have hmul : a * (‖(u : E)‖ + 1) < ε :=
      (lt_div_iff₀ (by positivity)).mp cQ
    nlinarith [ha.1]
  have htime (t : I) : 0 ≤ (t : ℝ) * a ∧ (t : ℝ) * a ≤ a := by
    constructor
    · exact mul_nonneg t.property.1 ha.1.le
    · nlinarith [t.property.2, ha.1]
  let θ : I → Icc (-δ) δ := fun t =>
    ⟨(t : ℝ) * a, ⟨(neg_nonpos.mpr hδ.le).trans (htime t).1,
      (htime t).2.trans haδ⟩⟩
  have hθ : Qs θ :=
    (continuous_subtype_val.mul continuous_const).subtype_mk _
  let H : I → E ≃ₜ E := fun t => G (θ t)
  have oA (t : I) (x : E) (hx : x ∈ J.space) :
      H t x = x + ((t : ℝ) * a) • f x := by
    simpa only [H, θ, f, indicator_of_mem hx] using eis (θ t) x
  refine ⟨H, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bZ8.comp ((hθ.comp continuous_fst).prodMk continuous_snd)
  · exact apS.comp ((hθ.comp continuous_fst).prodMk continuous_snd)
  · intro x
    change G (θ 0) x = x
    rw [eis]
    change x + ((0 : ℝ) * a) • J.space.indicator f x = x
    simp only [zero_mul, zero_smul, add_zero]
  · intro t x hx
    exact (eDC (θ t)).1 x hx
  · intro t x hx
    rw [oA t x (zV hQJ hx)]
    change x + ((t : ℝ) * a) • (g x • (u : E)) = x
    rw [hgQ hx]
    simp
  · intro t w hw hwv
    rw [oA t w (J.vertices_subset_space hw)]
    change w + ((t : ℝ) * a) • (g w • (u : E)) = w
    rw [hgw w hw hwv]
    simp
  · intro t
    exact (eDC (θ t)).2
  · intro t x
    by_cases hx : x ∈ J.space
    · have hV8 : ‖f x‖ ≤ ‖(u : E)‖ := by
        change ‖g x • (u : E)‖ ≤ ‖(u : E)‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hgb hx).1]
        nlinarith [(hgb hx).2, norm_nonneg (u : E)]
      rw [oA t x hx, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (htime t).1]
      have hmul : ((t : ℝ) * a) * ‖f x‖ ≤ a * ‖(u : E)‖ := by
        calc
          ((t : ℝ) * a) * ‖f x‖ ≤ ((t : ℝ) * a) * ‖(u : E)‖ :=
            mul_le_mul_of_nonneg_left hV8 (htime t).1
          _ ≤ a * ‖(u : E)‖ := by
            exact mul_le_mul_of_nonneg_right (htime t).2 (norm_nonneg (u : E))
      exact hmul.trans_lt gtC
    · have hfix : H t x = x :=
        (eDC (θ t)).1 x (fun hi => hx (interior_subset hi))
      rw [hfix, dist_self]
      exact hε
  · intro t x
    by_cases hx : x ∈ J.space
    · rw [oA t x hx, add_sub_cancel_left]
      exact A.direction.smul_mem _ (A.direction.smul_mem _ u.property)
    · have hfix : H t x = x :=
        (eDC (θ t)).1 x (fun hi => hx (interior_subset hi))
      rw [hfix, sub_self]
      exact A.direction.zero_mem
  · intro i
    have hval : H 1 v = v + a • (u : E) := by
      simpa only [Set.Icc.coe_one, one_mul, one_smul, f, hgv] using
        oA 1 v (J.vertices_subset_space hv)
    rw [hval]
    exact kO i
  · intro t s hs
    obtain ⟨b, hb⟩ := hf s hs
    refine ⟨ContinuousAffineMap.id ℝ E + ((t : ℝ) * a) • b, ?_⟩
    intro x hx
    change H t x = x + ((t : ℝ) * a) • b x
    rw [oA t x (J.convexHull_subset_space hs hx), hb hx]
end Geometry.SimplicialComplex
end
section
open Set
variable {E : Type*} [Qd E] [Qf ℝ E]
theorem Set.mCJ
    {S : Set E} {p : E} (hp : p ∈ intrinsicInterior ℝ S) :
    ∃ U : Set E, IsOpen U ∧ p ∈ U ∧ ∀ x ∈ U, x ∈ S ↔ x ∈ affineSpan ℝ S := by
  obtain ⟨q, hq, hqp⟩ := mem_intrinsicInterior.mp hp
  obtain ⟨U, hU, hUs⟩ := isOpen_induced_iff.mp
    (isOpen_interior : IsOpen (interior ((↑) ⁻¹' S : Set (affineSpan ℝ S))))
  have hpU : p ∈ U := by
    rw [← hqp]
    exact hUs.symm.subset hq
  refine ⟨U, hU, hpU, ?_⟩
  intro x hx
  refine ⟨(fun hxS => subset_affineSpan ℝ S hxS), ?_⟩
  intro hxS
  have hint : (⟨x, hxS⟩ : affineSpan ℝ S) ∈ interior ((↑) ⁻¹' S) := hUs.subset hx
  have hmem : (⟨x, hxS⟩ : affineSpan ℝ S) ∈ (Subtype.val ⁻¹' S) :=
    interior_subset hint
  exact hmem
namespace Geometry.SimplicialComplex
theorem eZ0
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {a : Finset E} (ha : a ∈ K.faces)
    (hmax : ∀ b ∈ K.faces, a ⊆ b → b = a)
    {p : E} (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (a : Set E))) :
    ∃ U : Set E, IsOpen U ∧ p ∈ U ∧
      ∀ x ∈ U, x ∈ K.space ↔ x ∈ affineSpan ℝ (a : Set E) := by
  classical
  let bad := hK.toFinset.filter (fun b => b ≠ a)
  let Z := ⋃ b ∈ bad, convexHull ℝ (b : Set E)
  have hZ : IsClosed Z :=
    (bad.finite_toSet.isCompact_biUnion
      (fun b _ => b.finite_toSet.isCompact_convexHull ℝ)).isClosed
  have hpZ : p ∉ Z := by
    intro hp'
    obtain ⟨b, hb, hpb⟩ := mem_iUnion₂.mp hp'
    obtain ⟨hbK, hbne⟩ := Finset.mem_filter.mp hb
    have q8N := hK.mem_toFinset.mp hbK
    exact hbne (hmax b q8N (K.aIr ha q8N hp hpb))
  obtain ⟨V, hV, hpV, abhK⟩ := Set.mCJ hp
  refine ⟨V ∩ Zᶜ, hV.inter hZ.isOpen_compl, ⟨hpV, hpZ⟩, ?_⟩
  intro x hx
  have o7 : x ∈ K.space ↔ x ∈ convexHull ℝ (a : Set E) := by
    refine ⟨?_, fun hxa => K.convexHull_subset_space ha hxa⟩
    intro hxK
    obtain ⟨b, hb, hxb⟩ := mem_space_iff.mp hxK
    have hba : b = a := by
      by_contra hne
      exact hx.2 (mem_iUnion₂.mpr ⟨b,
        Finset.mem_filter.mpr ⟨hK.mem_toFinset.mpr hb, hne⟩, hxb⟩)
    exact hba ▸ hxb
  exact o7.trans (by simpa only [affineSpan_convexHull] using abhK x hx.1)
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qd E] [Qf ℝ E]
  [Qd F] [Qf ℝ F] [DecidableEq E]
theorem aqi.abaL
    {R K : SimplicialComplex ℝ E} (hRK : R.aqi K) (hK : K.faces.Finite)
    {p : E} (hp : p ∈ R.vertices) :
    ∃ v ∈ K.vertices, ∀ s ∈ (R.jZ p).faces,
      ∃ t ∈ (K.jZ v).faces,
        convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  have hpK := hRK.aaN.subset (R.vertices_subset_space hp)
  obtain ⟨a, ha, _, hmin, _⟩ :=
    K.gSk hK ⟨p, hpK⟩
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces ha
  refine ⟨v, K.down_closed ha (Finset.singleton_subset_iff.mpr hv)
    (Finset.singleton_nonempty v), ?_⟩
  intro s hs
  obtain ⟨t, ht, hst⟩ := hRK.bDU (insert p s) hs.2
  have hpt : p ∈ convexHull ℝ (t : Set E) :=
    hst (subset_convexHull ℝ _ (Finset.mem_insert_self p s))
  have hvt := hmin t ht hpt hv
  refine ⟨t, ⟨ht, ?_⟩, ?_⟩
  · simpa only [Finset.insert_eq_of_mem hvt] using ht
  · exact (convexHull_mono (Finset.subset_insert p s)).trans hst
theorem aqi.mTD
    {R K : SimplicialComplex ℝ E} (hRK : R.aqi K) (hK : K.faces.Finite)
    {p : E} (hp : p ∈ R.vertices) :
    ∃ v ∈ K.vertices,
      (R.jZ p).space ⊆ (K.jZ v).space ∧
      ∀ f : E → F, (K.jZ v).n9 f → (R.jZ p).n9 f := by
  obtain ⟨v, hv, q7⟩ := hRK.abaL hK hp
  refine ⟨v, hv, ?_, ?_⟩
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨t, ht, hst⟩ := q7 s hs
    exact (K.jZ v).convexHull_subset_space ht (hst hxs)
  · intro f hf s hs
    obtain ⟨t, ht, hst⟩ := q7 s hs
    obtain ⟨a, ha⟩ := hf t ht
    exact ⟨a, fun x hx => ha (hst hx)⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace PoincareMT.aY.dO
local notation "I01" => Icc (0 : ℝ) 1
private theorem q8I
    {E : Type*} [Qc E] {U : Set E} {a b : E}
    (p : I01 ≃ₜ U) (hp0 : (p (0 : unitInterval) : E) = a)
    (hp1 : (p (1 : unitInterval) : E) = b) (t : I01) :
    (p t : E) ∈ ({a, b} : Set E) ↔ t = 0 ∨ t = 1 := by
  rw [← hp0, ← hp1]
  simp only [mem_insert_iff, mem_singleton_iff, Subtype.coe_inj, p.injective.eq_iff]
theorem mXo
    {E F : Type*}
    [Qd E] [Qf ℝ E] [FiniteDimensional ℝ E]
    [Qd F] [Qf ℝ F]
    {U V : Set E} {W Z : Set F} {a b : E} {c d : F}
    (hUV : U ∩ V = {a, b}) (hWZ : W ∩ Z = {c, d})
    (p0 : I01 ≃ₜ U) (p1 : I01 ≃ₜ V)
    (q0 : I01 ≃ₜ W) (q1 : I01 ≃ₜ Z)
    (hp0 : p0.f8) (hp1 : p1.f8)
    (hq0 : q0.f8) (hq1 : q1.f8)
    (bBu : (p0 (0 : unitInterval) : E) = a)
    (bvx : (p0 (1 : unitInterval) : E) = b)
    (bwh : (p1 (0 : unitInterval) : E) = a)
    (bGo : (p1 (1 : unitInterval) : E) = b)
    (dg6 : (q0 (0 : unitInterval) : F) = c)
    (cEI : (q0 (1 : unitInterval) : F) = d)
    (eC1 : (q1 (0 : unitInterval) : F) = c)
    (dX7 : (q1 (1 : unitInterval) : F) = d) :
    ∃ H : (U ∪ V : Set E) ≃ₜ (W ∪ Z : Set F), H.f8 ∧
      (∀ t : I01, (H ⟨p0 t, Or.inl (p0 t).property⟩ : F) = q0 t) ∧
      (∀ t : I01, (H ⟨p1 t, Or.inr (p1 t).property⟩ : F) = q1 t) := by
  let e := p0.symm.trans q0
  let f := p1.symm.trans q1
  have adq (x : U) : (x : E) ∈ V ↔ (e x : F) ∈ Z := by
    obtain ⟨t, rfl⟩ := p0.surjective x
    have hleft : (p0 t : E) ∈ V ↔ (p0 t : E) ∈ ({a, b} : Set E) := by
      rw [← hUV]
      simp only [mem_inter_iff, (p0 t).property, true_and]
    have hright : (q0 t : F) ∈ Z ↔ (q0 t : F) ∈ ({c, d} : Set F) := by
      rw [← hWZ]
      simp only [mem_inter_iff, (q0 t).property, true_and]
    simpa only [e, Homeomorph.trans_apply, p0.symm_apply_apply] using
      hleft.trans ((q8I p0 bBu bvx t).trans
        ((q8I q0 dg6 cEI t).symm.trans hright.symm))
  have hagree (x : E) (hxU : x ∈ U) (hxV : x ∈ V) :
      (e ⟨x, hxU⟩ : F) = f ⟨x, hxV⟩ := by
    have hx : x ∈ ({a, b} : Set E) := hUV.subset ⟨hxU, hxV⟩
    rcases hx with hx | hx
    · have h0 : (⟨x, hxU⟩ : U) = p0 0 := Subtype.ext (hx.trans bBu.symm)
      have h1 : (⟨x, hxV⟩ : V) = p1 0 := Subtype.ext (hx.trans bwh.symm)
      simp only [h0, h1, e, f, Homeomorph.trans_apply,
        p0.symm_apply_apply, p1.symm_apply_apply, dg6, eC1]
    · have h0 : (⟨x, hxU⟩ : U) = p0 1 := Subtype.ext (hx.trans bvx.symm)
      have h1 : (⟨x, hxV⟩ : V) = p1 1 := Subtype.ext (hx.trans bGo.symm)
      simp only [h0, h1, e, f, Homeomorph.trans_apply,
        p0.symm_apply_apply, p1.symm_apply_apply, cEI, dX7]
  obtain ⟨H, hH, h0, h1⟩ := Homeomorph.a8h e f
    (hp0.symm.trans hq0) (hp1.symm.trans hq1) adq hagree
  refine ⟨H, hH, ?_, ?_⟩
  · intro t
    simpa only [e, Homeomorph.trans_apply, p0.symm_apply_apply] using h0 (p0 t)
  · intro t
    simpa only [f, Homeomorph.trans_apply, p1.symm_apply_apply] using h1 (p1 t)
theorem q14
    {X : Type*} [Qc X] (e : I01 ≃ₜ X)
    {a b : X} (p q : Path a b) : p.Homotopic q := by
  have h := Path.e2J (convex_Icc (0 : ℝ) 1) Subset.rfl
    (p.map e.symm.continuous) (q.map e.symm.continuous)
    (fun t => (e.symm (p t)).property) (fun t => (e.symm (q t)).property)
  have wL := h.map ⟨e, e.continuous⟩
  have hcast := wL.pathCast (e.apply_symm_apply a).symm (e.apply_symm_apply b).symm
  have hp : ((p.map e.symm.continuous).map e.continuous).cast
      (e.apply_symm_apply a).symm (e.apply_symm_apply b).symm = p := by
    apply Path.ext
    funext t
    exact e.apply_symm_apply (p t)
  have hq : ((q.map e.symm.continuous).map e.continuous).cast
      (e.apply_symm_apply a).symm (e.apply_symm_apply b).symm = q := by
    apply Path.ext
    funext t
    exact e.apply_symm_apply (q t)
  simpa only [hp, hq] using hcast
end PoincareMT.aY.dO
end
section
open Set Metric Geometry Polygon
open scoped unitInterval
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
theorem abkW (i : Fin 4) (s : unitInterval) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hs : 4 * (s : ℝ) = (i : ℝ) + u) :
    (acZ s : V2) =
      AffineMap.lineMap (aK2 i) (aK2 (finRotate 4 i)) u := by
  rw [Wall.dYM]
  fin_cases i <;> norm_num at hs
  all_goals
    split_ifs <;> ext k <;> fin_cases k <;>
      norm_num [aK2, bQS, finRotate_apply, Fin.add_def,
        AffineMap.lineMap_apply_module] <;> linarith [hu.1, hu.2]
theorem abgn (m : ℕ) (k : Fin (4 * (m + 1)))
    (a s : unitInterval)
    (ht : 4 * (m + 1 : ℝ) * (s : ℝ) = (k : ℝ) + (a : ℝ)) :
    let U := aK2.bNB (bHb m)
    (acZ s : V2) =
      AffineMap.lineMap (U k) (U (finRotate (4 * (m + 1)) k)) (a : ℝ) := by
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  have hden : (0 : ℝ) < m + 1 := by positivity
  have hj : (j : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hj0 : (0 : ℝ) ≤ j := by positivity
  let u : ℝ := ((j : ℝ) + (a : ℝ)) / (m + 1 : ℝ)
  have hu : u ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by linarith [a.property.1]) hden.le, ?_⟩
    exact (div_le_one hden).mpr (by linarith [a.property.2])
  have ht' : 4 * (m + 1 : ℝ) * (s : ℝ) =
      (j : ℝ) + (m + 1 : ℝ) * (i : ℝ) + (a : ℝ) := by
    simpa only [finProdFinEquiv_apply_val, Nat.cast_add, Nat.cast_mul, Nat.cast_one] using ht
  have hs : 4 * (s : ℝ) = (i : ℝ) + u := by
    dsimp [u]
    field_simp
    nlinarith [ht']
  change (acZ s : V2) =
    AffineMap.lineMap
      (aK2.bNB (bHb m) (finProdFinEquiv (i, j)))
      (aK2.bNB (bHb m)
        (finRotate (4 * (m + 1)) (finProdFinEquiv (i, j)))) (a : ℝ)
  rw [aK2.duC,
    aK2.iUs _ (e3i m)
      (e3j m), ← AffineMap.apply_lineMap]
  have u7 : AffineMap.lineMap (bHb m j.castSucc)
      (bHb m j.succ) (a : ℝ) = u := by
    simp only [bHb, Fin.val_castSucc, Fin.val_succ,
      Nat.cast_add, Nat.cast_one, AffineMap.lineMap_apply_module, smul_eq_mul]
    dsimp [u]
    ring
  rw [u7]
  exact abkW i s hu hs
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
variable {E : Type*} [Qd E] [Qf ℝ E]
  [FiniteDimensional ℝ E]
theorem aa8Q
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hLK : L ≤ K) :
    ∃ J : SimplicialComplex ℝ E, J.faces.Finite ∧
      J.space = closure (K.space \ L.space) := by
  classical
  let I := {s : Finset E // s ∈ K.faces ∧ s ∉ L.faces}
  let : Finite I := (hK.subset (show {s | s ∈ K.faces ∧ s ∉ L.faces} ⊆ K.faces
    from fun _ hs ↦ hs.1)).to_subtype
  obtain ⟨J, hJ, hJs, _⟩ :=
    SimplicialComplex.dtt
      (fun s : I ↦ s.val) (fun s ↦ K.indep s.property.1)
  refine ⟨J, hJ, Subset.antisymm ?_ ?_⟩
  · rw [hJs]
    intro x hx
    obtain ⟨s, hxs⟩ := mem_iUnion.mp hx
    have hrel : intrinsicInterior ℝ (convexHull ℝ (s.val : Set E)) ⊆
        K.space \ L.space := by
      intro y hy
      refine ⟨K.convexHull_subset_space s.property.1 (intrinsicInterior_subset hy), ?_⟩
      intro hyL
      obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.mp hyL
      have hst := K.aIr s.property.1 (hLK ht) hy hyt
      exact s.property.2 (L.down_closed ht hst (K.nonempty_of_mem_faces s.property.1))
    exact closure_mono hrel
      ((convex_convexHull ℝ (s.val : Set E)).e0X hxs)
  · apply closure_minimal ?_ (J.adC hJ).isClosed
    rintro x ⟨hxK, hxL⟩
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hxK
    have hsL : s ∉ L.faces := fun hsL ↦ hxL (L.convexHull_subset_space hsL hxs)
    rw [hJs]
    exact mem_iUnion.mpr ⟨⟨s, hs, hsL⟩, hxs⟩
theorem aa8R
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hLK : L.space ⊆ K.space) :
    ∃ J : SimplicialComplex ℝ E, J.faces.Finite ∧
      J.space = closure (K.space \ L.space) := by
  obtain ⟨R, A, hR, hRK, hAR, hAL⟩ :=
    K.eCd L hK hL hLK
  obtain ⟨J, hJ, hJs⟩ := aa8Q R A hR hAR
  exact ⟨J, hJ, by simpa only [hRK.aaN, hAL] using hJs⟩
theorem aa8P
    (K C B : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (hC : C.faces.Finite) (hB : B.faces.Finite)
    (hCK : C.space ⊆ K.space) {O : Set E} (hOC : O ⊆ C.space)
    (aZf : C.space \ O = B.space) (hclosed : IsClosed (K.space \ O)) :
    ∃ J : SimplicialComplex ℝ E, J.faces.Finite ∧ J.space = K.space \ O := by
  obtain ⟨L, hL, hLs⟩ := aa8R K C hK hC hCK
  obtain ⟨J, hJ, hJs⟩ := L.a8k B hL hB
  refine ⟨J, hJ, hJs.trans ?_⟩
  rw [hLs, ← aZf]
  apply Subset.antisymm
  · apply union_subset
    · exact closure_minimal (sdiff_subset_sdiff_right hOC) hclosed
    · exact sdiff_subset_sdiff_left hCK
  · rintro x ⟨hxK, xQ⟩
    by_cases hxC : x ∈ C.space
    · exact Or.inr ⟨hxC, xQ⟩
    · exact Or.inl (subset_closure ⟨hxK, hxC⟩)
end PoincareMT.aY.dO
end
section
namespace PreAbstractSimplicialComplex.afK
variable (κ : Type*) [Finite κ]
noncomputable def dZn :
    (κ → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (κ → ZMod 2) := by
  classical
  exact (Pi.basisFun (ZMod 2) κ).toDualEquiv
open Classical in
theorem mXq (f : κ → ZMod 2) (q : κ) :
    dZn κ f (Pi.single q 1) = f q := by
  change (Pi.basisFun (ZMod 2) κ).toDual f (Pi.single q 1) = f q
  simpa only [Pi.basisFun_apply, Pi.basisFun_repr] using
    (Pi.basisFun (ZMod 2) κ).toDual_apply_left f q
end PreAbstractSimplicialComplex.afK
end
section
open Set Geometry
namespace PoincareMT.aY.dO
variable {E : Type*} [Qd E] [Qf ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
omit [DecidableEq E] in
theorem q3L
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (U V : Set E) (hU : IsClosed U) (hV : IsClosed V)
    (hcover : U ∪ V = K.space) (hinter : U ∩ V ⊆ K.vertices) :
    ∃ L : SimplicialComplex ℝ E, L ≤ K ∧ L.space = U ∧
      ∀ x ∈ K.vertices, x ∈ L.vertices ↔ x ∈ U := by
  classical
  let L : SimplicialComplex ℝ E :=
    { faces := {s | s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ U}
      indep := fun hs ↦ K.indep hs.1
      isRelLowerSet_faces := by
        intro s hs
        refine ⟨K.nonempty_of_mem_faces hs.1, ?_⟩
        intro t hts ht
        exact ⟨K.down_closed hs.1 hts ht, (convexHull_mono hts).trans hs.2⟩
      inter_subset_convexHull := fun hs ht ↦ K.inter_subset_convexHull hs.1 ht.1 }
  have hLK : L ≤ K := fun _ hs ↦ hs.1
  have aeu (x : E) (hx : x ∈ K.vertices) : x ∈ L.vertices ↔ x ∈ U := by
    have hx' : {x} ∈ K.faces := hx
    change ({x} ∈ K.faces ∧ convexHull ℝ (({x} : Finset E) : Set E) ⊆ U) ↔ x ∈ U
    simp only [Finset.coe_singleton, convexHull_singleton, singleton_subset_iff, hx', true_and]
  have hLU : L.space ⊆ U := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
    exact hs.2 hxs
  refine ⟨L, hLK, hLU.antisymm ?_, aeu⟩
  intro x hxU
  by_cases hxv : x ∈ K.vertices
  · exact L.vertices_subset_space ((aeu x hxv).mpr hxU)
  have hxK : x ∈ K.space := hcover ▸ Or.inl hxU
  obtain ⟨s, hs, hxs⟩ := K.aYl hK hxK
  have hdis : intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∩ (U ∩ V) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro y ⟨hy, hyU, hyV⟩
    have hyv := hinter ⟨hyU, hyV⟩
    have hsy := K.aIr hs hyv hy
      (by simp)
    have hxy : x = y := by
      have hx := convexHull_mono hsy (intrinsicInterior_subset hxs)
      simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using hx
    exact hxv (hxy ▸ hyv)
  have kH := isPreconnected_iff_subset_of_disjoint_closed.mp
    (convex_convexHull ℝ (s : Set E)).intrinsicInterior.isPreconnected U V hU hV
    (fun y hy ↦ hcover.symm ▸ K.convexHull_subset_space hs (intrinsicInterior_subset hy)) hdis
  have lU : intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ⊆ U :=
    kH.resolve_right (fun h ↦ hxv (hinter ⟨hxU, h hxs⟩))
  have n8 : convexHull ℝ (s : Set E) ⊆ U :=
    (convex_convexHull ℝ (s : Set E)).e0X.trans
      (closure_minimal lU hU)
  exact SimplicialComplex.mem_space_iff.mpr ⟨s, ⟨hs, n8⟩, intrinsicInterior_subset hxs⟩
theorem q3M
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (U V : Set E) (hU : IsClosed U) (hV : IsClosed V)
    (hcover : U ∪ V = K.space) (hinter : U ∩ V ⊆ K.vertices)
    (hconn : IsPreconnected U) {a b : E}
    (ha : a ∈ K.vertices) (hb : b ∈ K.vertices)
    (haU : a ∈ U) (hbU : b ∈ U) (hab : a ≠ b) :
    ∃ (n : ℕ) (p : ℕ → E), 0 < n ∧ p 0 = a ∧ p n = b ∧
      InjOn p (Icc 0 n) ∧ (∀ k ≤ n, p k ∈ U) ∧
      ∀ k < n, {p k, p (k + 1)} ∈ K.faces ∧
        convexHull ℝ ({p k, p (k + 1)} : Set E) ⊆ U := by
  obtain ⟨L, hLK, hLU, aeu⟩ :=
    q3L K hK U V hU hV hcover hinter
  let a' : L.vertices := ⟨a, (aeu a ha).mpr haU⟩
  let b' : L.vertices := ⟨b, (aeu b hb).mpr hbU⟩
  have hc := L.kiP (hK.subset hLK) (hLU.symm ▸ hconn)
  obtain ⟨w, hw⟩ := (hc a' b').exists_isPath
  let p : ℕ → E := fun k ↦ w.getVert k
  have hn : 0 < w.length := by
    by_contra hn
    have hz : w.length = 0 := by omega
    have he := w.getVert_length
    rw [hz, w.getVert_zero] at he
    exact hab (congrArg Subtype.val he)
  refine ⟨w.length, p, hn, congrArg Subtype.val w.getVert_zero,
    congrArg Subtype.val w.getVert_length, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    exact hw.getVert_injOn hi.2 hj.2 (Subtype.ext hij)
  · intro k _
    exact hLU ▸ L.vertices_subset_space (w.getVert k).property
  · intro k hk
    have hadj := (w.adj_getVert_succ hk).2
    change ({w.getVert k, w.getVert (k + 1)} : Finset L.vertices).map
      (Function.Embedding.subtype _) ∈ L.faces at hadj
    simp only [Finset.map_insert, Finset.map_singleton,
      Function.Embedding.coe_subtype] at hadj
    refine ⟨hLK hadj, ?_⟩
    intro x hx
    exact hLU ▸ L.convexHull_subset_space hadj (by simpa only [Finset.coe_pair] using hx)
theorem q3G
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) {W : Set E}
    (e : K.space ≃ₜ W) (U V : Set E) (hU : IsClosed U) (hV : IsClosed V)
    (hcover : U ∪ V = W) (hconn : IsPreconnected U)
    {a b : E} (ha : a ∈ K.vertices) (hb : b ∈ K.vertices) (hab : a ≠ b)
    (haU : (e ⟨a, K.vertices_subset_space ha⟩ : E) ∈ U)
    (hbU : (e ⟨b, K.vertices_subset_space hb⟩ : E) ∈ U)
    (hinter : U ∩ V ⊆
      {(e ⟨a, K.vertices_subset_space ha⟩ : E), (e ⟨b, K.vertices_subset_space hb⟩ : E)}) :
    ∃ (n : ℕ) (p : ℕ → E), 0 < n ∧ p 0 = a ∧ p n = b ∧
      InjOn p (Icc 0 n) ∧ (∀ k ≤ n, p k ∈ K.space) ∧
      ∀ k < n, {p k, p (k + 1)} ∈ K.faces ∧
        ∀ x : K.space, (x : E) ∈ convexHull ℝ ({p k, p (k + 1)} : Set E) →
          (e x : E) ∈ U := by
  let : CompactSpace K.space :=
    isCompact_iff_compactSpace.mp (K.adC hK)
  let f : K.space → E := fun x ↦ e x
  have hf : Qs f := continuous_subtype_val.comp e.continuous
  let U' := Subtype.val '' (f ⁻¹' U)
  let V' := Subtype.val '' (f ⁻¹' V)
  have hmem (S : Set E) (x : K.space) :
      (x : E) ∈ Subtype.val '' (f ⁻¹' S) ↔ f x ∈ S := by
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact Subtype.ext hxy ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hU' : IsClosed U' :=
    ((hU.preimage hf).isCompact.image continuous_subtype_val).isClosed
  have hV' : IsClosed V' :=
    ((hV.preimage hf).isCompact.image continuous_subtype_val).isClosed
  have asK : U' ∪ V' = K.space := by
    ext x
    constructor
    · rintro (⟨y, _, rfl⟩ | ⟨y, _, rfl⟩) <;> exact y.property
    · intro hx
      have hy : f ⟨x, hx⟩ ∈ U ∪ V := hcover.symm ▸ (e ⟨x, hx⟩).property
      exact hy.elim (fun h ↦ Or.inl ((hmem U ⟨x, hx⟩).mpr h))
        (fun h ↦ Or.inr ((hmem V ⟨x, hx⟩).mpr h))
  have bSM : U' ∩ V' ⊆ K.vertices := by
    rintro x ⟨hxU, hxV⟩
    obtain ⟨y, hy, rfl⟩ := hxU
    have h := hinter ⟨hy, (hmem V y).mp hxV⟩
    rcases h with h | h
    · have he := congrArg Subtype.val (e.injective (Subtype.ext h))
      exact he ▸ ha
    · have he := congrArg Subtype.val (e.injective (Subtype.ext h))
      exact he ▸ hb
  have himage : f '' (f ⁻¹' U) = U := by
    apply image_preimage_eq_of_subset
    intro y hy
    let y' : W := ⟨y, hcover ▸ Or.inl hy⟩
    exact ⟨e.symm y', congrArg Subtype.val (e.apply_symm_apply y')⟩
  have c7w : IsPreconnected U' := by
    have hi : Topology.IsInducing f :=
      Topology.IsInducing.subtypeVal.comp e.isInducing
    exact (hi.isPreconnected_image.mp (himage.symm ▸ hconn)).image
      Subtype.val continuous_subtype_val.continuousOn
  obtain ⟨n, p, hn, hp0, hpn, hpi, hpU, hpe⟩ :=
    q3M K hK U' V' hU' hV' asK bSM
      c7w ha hb ((hmem U ⟨a, K.vertices_subset_space ha⟩).mpr haU)
      ((hmem U ⟨b, K.vertices_subset_space hb⟩).mpr hbU) hab
  refine ⟨n, p, hn, hp0, hpn, hpi,
    fun k hk ↦ asK ▸ Or.inl (hpU k hk), ?_⟩
  intro k hk
  exact ⟨(hpe k hk).1, fun x hx ↦ (hmem U x).mp ((hpe k hk).2 hx)⟩
end PoincareMT.aY.dO
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qd E] [Qf ℝ E]
theorem f6E
    {J K : SimplicialComplex ℝ E} (hKJ : K ≤ J) {v : E}
    (hv : v ∈ J.vertices) (hvK : v ∈ K.space) : v ∈ K.vertices := by
  obtain ⟨s, hs, hvs⟩ := mem_space_iff.mp hvK
  exact K.down_closed hs
    (Finset.singleton_subset_iff.mpr ((J.vertex_mem_convexHull_iff hv (hKJ hs)).mp hvs))
    (Finset.singleton_nonempty v)
theorem fsM
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hcv : Convex ℝ J.space) :
    ∃ B : SimplicialComplex ℝ E, B.faces.Finite ∧ B.space = frontier J.space := by
  have hclosed := (J.adC hJ).isClosed
  by_cases hi : (interior J.space).Nonempty
  · exact ⟨J.aVZ J.space, J.a8i _ hJ,
      J.a8j hclosed hcv hi rfl⟩
  · have hempty : interior J.space = ∅ := Set.not_nonempty_iff_eq_empty.mp hi
    have hf : frontier J.space = J.space := by
      rw [frontier, hclosed.closure_eq, hempty, sdiff_empty]
    exact ⟨J, hJ, hf.symm⟩
theorem mP7 [FiniteDimensional ℝ E]
    (J P P₀ : SimplicialComplex ℝ E)
    (hJ : J.faces.Finite) (hP : P.faces.Finite) (hP₀ : P₀.faces.Finite)
    (hcv : Convex ℝ J.space) (aGq : P₀.space ⊆ P.space)
    (hPJ : P.space ⊆ J.space)
    (cW : P.space ∩ frontier J.space ⊆ P₀.space) :
    ∃ R K K₀ Q : SimplicialComplex ℝ E,
      R.faces.Finite ∧ R.aqi J ∧ K ≤ R ∧ K.space = P.space ∧
      K₀ ≤ K ∧ K₀.space = P₀.space ∧
      (∀ s ∈ K.faces, (∀ v ∈ s, v ∈ K₀.vertices) → s ∈ K₀.faces) ∧
      Q ≤ R ∧ Q.space = P₀.space ∪ frontier J.space ∧
      ∀ v ∈ K.vertices, v ∉ K₀.vertices → v ∉ Q.vertices := by
  classical
  obtain ⟨B, hB, hBs⟩ := J.fsM hJ hcv
  let M : Option Bool → SimplicialComplex ℝ E
    | none => B
    | some false => P₀
    | some true => P
  have hM : ∀ i, (M i).faces.Finite := by
    intro i
    cases i with
    | none => exact hB
    | some b => cases b <;> assumption
  have hMJ : ∀ i, (M i).space ⊆ J.space := by
    intro i
    cases i with
    | none =>
      change B.space ⊆ J.space
      rw [hBs]
      exact (J.adC hJ).isClosed.frontier_subset
    | some b =>
      cases b
      · exact aGq.trans hPJ
      · exact hPJ
  obtain ⟨R, L, hR, hRJ, hL⟩ :=
    J.b27 hJ M hM hMJ
  let K := L (some true)
  let K₀ := L (some false)
  let B' := L none
  have hK : K ≤ R := (hL (some true)).1
  have hK₀ : K₀ ≤ R := (hL (some false)).1
  have hB' : B' ≤ R := (hL none).1
  have hKs : K.space = P.space := (hL (some true)).2.1
  have aw5 : K₀.space = P₀.space := (hL (some false)).2.1
  have eAZ : B'.space = frontier J.space := (hL none).2.1.trans hBs
  have brl : K₀ ≤ K := by
    intro s hs
    apply (hL (some true)).2.2 s (hK₀ hs)
    intro v hv
    apply f6E hK
    · exact R.down_closed (hK₀ hs) (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v)
    · rw [hKs]
      exact aGq (aw5 ▸ K₀.subset_space hs hv)
  have mD : ∀ s ∈ K₀.faces, ∀ t ∈ B'.faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ t) :=
    fun _ hs _ ht => R.inter_subset_convexHull (hK₀ hs) (hB' ht)
  let Q := K₀.cEB B' mD
  have hQ : Q ≤ R := fun _ hs => hs.elim (fun h => hK₀ h) (fun h => hB' h)
  have hQs : Q.space = P₀.space ∪ frontier J.space := by
    rw [dIM, aw5, eAZ]
  refine ⟨R, K, K₀, Q, hR, hRJ, hK, hKs, brl, aw5,
    fun s hs => (hL (some false)).2.2 s (hK hs), hQ, hQs, ?_⟩
  intro v hv hv₀ hvQ
  change v ∈ K₀.vertices ∪ B'.vertices at hvQ
  rcases hvQ with hv₀' | hvB
  · exact hv₀ hv₀'
  · apply hv₀
    apply f6E hK₀ (hK hv)
    rw [aw5]
    exact cW ⟨hKs ▸ K.vertices_subset_space hv,
      eAZ ▸ B'.vertices_subset_space hvB⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry unitInterval
namespace Geometry.SimplicialComplex
theorem abhl
    {E ι : Type*} [Qd E] [Qf ℝ E]
    [FiniteDimensional ℝ E] [Finite ι]
    (J Q : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    (hcv : Convex ℝ J.space) (hQJ : Q ≤ J)
    (cW : frontier J.space ⊆ Q.space)
    {v : E} (hv : v ∈ J.vertices) (hvQ : v ∉ Q.vertices)
    (A : ι → AffineSubspace ℝ E) (hA : ∀ i, A i ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : I → E ≃ₜ E,
      Qs (fun p : I × E => H p.1 p.2) ∧
      Qs (fun p : I × E => (H p.1).symm p.2) ∧
      (∀ x, H 0 x = x) ∧
      (∀ t x, x ∉ interior J.space → H t x = x) ∧
      (∀ t x, x ∈ Q.space → H t x = x) ∧
      (∀ t w, w ∈ J.vertices → w ≠ v → H t w = w) ∧
      (∀ t, H t '' J.space = J.space ∧
        ∃ e : J.space ≃ₜ J.space, e.f8 ∧ ∀ x : J.space, (e x : E) = H t x) ∧
      (∀ t x, dist (H t x) x < ε) ∧
      (∀ i, H 1 v ∉ A i) ∧ ∀ t, J.n9 (H t) := by
  obtain ⟨u, hu⟩ := AffineSubspace.q8z A hA
  obtain ⟨f, hf, hfv, hfw, hfb, hfQ⟩ :=
    J.aa2B Q hQJ hv hvQ u
  have hfzero : ∀ x ∈ frontier J.space, f x = 0 := fun _ hx => hfQ (cW hx)
  obtain ⟨δ, hδ, G, bZ8, apS, eis, eDC⟩ :=
    (hf.afb hJ).kcg hcv hfzero
  have hbound : 0 < min δ (ε / (‖u‖ + 1)) :=
    lt_min hδ (div_pos hε (by positivity))
  obtain ⟨a, ha, kO⟩ := AffineSubspace.q8A A v u hu hbound
  have haδ : a ≤ δ := ha.2.le.trans (min_le_left _ _)
  have haε : a * (‖u‖ + 1) < ε :=
    (lt_div_iff₀ (by positivity)).mp (ha.2.trans_le (min_le_right _ _))
  have gtC : a * ‖u‖ < ε := by nlinarith [ha.1]
  have htime (t : I) : 0 ≤ (t : ℝ) * a ∧ (t : ℝ) * a ≤ a := by
    constructor
    · exact mul_nonneg t.property.1 ha.1.le
    · nlinarith [t.property.2, ha.1]
  let θ : I → Icc (-δ) δ := fun t =>
    ⟨(t : ℝ) * a, ⟨(neg_nonpos.mpr hδ.le).trans (htime t).1,
      (htime t).2.trans haδ⟩⟩
  have hθ : Qs θ :=
    (continuous_subtype_val.mul continuous_const).subtype_mk _
  let H : I → E ≃ₜ E := fun t => G (θ t)
  have oA (t : I) (x : E) (hx : x ∈ J.space) :
      H t x = x + ((t : ℝ) * a) • f x := by
    simpa only [H, θ, indicator_of_mem hx] using eis (θ t) x
  refine ⟨H, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bZ8.comp ((hθ.comp continuous_fst).prodMk continuous_snd)
  · exact apS.comp ((hθ.comp continuous_fst).prodMk continuous_snd)
  · intro x
    change G (θ 0) x = x
    rw [eis]
    change x + ((0 : ℝ) * a) • J.space.indicator f x = x
    simp only [zero_mul, zero_smul, add_zero]
  · intro t x hx
    exact (eDC (θ t)).1 x hx
  · intro t x hx
    rw [oA t x (zV hQJ hx), hfQ hx, smul_zero, add_zero]
  · intro t w hw hwv
    rw [oA t w (J.vertices_subset_space hw), hfw w hw hwv, smul_zero, add_zero]
  · intro t
    exact (eDC (θ t)).2
  · intro t x
    by_cases hx : x ∈ J.space
    · rw [oA t x hx, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (htime t).1]
      exact ((mul_le_mul_of_nonneg_left (hfb x hx) (htime t).1).trans
        (mul_le_mul_of_nonneg_right (htime t).2 (norm_nonneg u))).trans_lt gtC
    · have hfix : H t x = x :=
        (eDC (θ t)).1 x (fun hi => hx (interior_subset hi))
      rw [hfix, dist_self]
      exact hε
  · intro i
    have hval : H 1 v = v + a • u := by
      simpa only [Set.Icc.coe_one, one_mul, hfv] using
        oA 1 v (J.vertices_subset_space hv)
    rw [hval]
    exact kO i
  · intro t s hs
    obtain ⟨b, hb⟩ := hf s hs
    refine ⟨ContinuousAffineMap.id ℝ E + ((t : ℝ) * a) • b, ?_⟩
    intro x hx
    change H t x = x + ((t : ℝ) * a) • b x
    rw [oA t x (J.convexHull_subset_space hs hx), hb hx]
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry Polygon
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
theorem abgm
    {E : Type*} [Qd E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (P : Polygon E (n + 3))
    (hP : P.vH) (hinj : Function.Injective P) :
    let U := aK2.bNB (bHb (n + 2))
    let V := P.bNB (bHb 3)
    let hsize : 4 * (n + 3) = (n + 3) * 4 := Nat.mul_comm _ _
    ∃ e : Q ≃ₜ P.boundary ℝ, e.f8 ∧ (e ajf : E) = P 0 ∧
      ∀ (i : Fin (4 * (n + 3))) (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1)
        (hx : AffineMap.lineMap (U i) (U (finRotate (4 * (n + 3)) i)) t ∈ Q),
        (e ⟨AffineMap.lineMap (U i) (U (finRotate (4 * (n + 3)) i)) t, hx⟩ : E) =
          AffineMap.lineMap (V (Fin.cast hsize i))
            (V (finRotate ((n + 3) * 4) (Fin.cast hsize i))) t := by
  let U := aK2.bNB (bHb (n + 2))
  let V := P.bNB (bHb 3)
  let hsize : 4 * (n + 3) = (n + 3) * 4 := Nat.mul_comm _ _
  have hU := aK2.gVh
    a7i fvl
    (bHb (n + 2))
    (f9Z _) (e3i _)
    (e3j _)
  have hiU := aK2.gVi
    a7i fvl
    (bHb (n + 2))
    (f9Z _) (e3i _)
    (e3j _)
  have hUb : U.boundary ℝ = Q :=
    (aK2.gVj (bHb (n + 2))
      (f9Z _)
      (e3i _) (e3j _)).trans
        bD9
  have hV := P.gVh hP hinj (bHb 3)
    (f9Z _) (e3i _)
    (e3j _)
  have hiV := P.gVi hP hinj (bHb 3)
    (f9Z _) (e3i _)
    (e3j _)
  have hVb : V.boundary ℝ = P.boundary ℝ :=
    P.gVj (bHb 3) (f9Z _)
      (e3i _) (e3j _)
  obtain ⟨H, hH, jU⟩ := U.abgd
    V hsize (by omega) hU hV hiU hiV
  let e := (Homeomorph.setCongr hUb.symm).trans (H.trans (Homeomorph.setCongr hVb))
  refine ⟨e, hH.setCongr hUb hVb, ?_, ?_⟩
  · have hu0 : U 0 = (ajf : V2) := by
      change aK2.bNB (bHb (n + 2)) 0 = _
      rw [q7P]
      rfl
    have hv0 : V 0 = P 0 := P.q7P 3
    have hzero := jU 0 0 (left_mem_Icc.mpr zero_le_one)
      (by rw [AffineMap.lineMap_apply_zero, hu0]; exact hUb.symm.subset ajf.property)
    change (H ⟨(ajf : V2), hUb.symm.subset ajf.property⟩ : E) = P 0
    simpa only [AffineMap.lineMap_apply_zero, Fin.cast_zero, hu0, hv0] using hzero
  · intro i t ht hx
    exact jU i t ht (hUb.symm.subset hx)
end PoincareMT.aY.dO
end
section
open scoped BigOperators
namespace PreAbstractSimplicialComplex.afK
variable {ι : Type*} [Fintype ι] (A : PreAbstractSimplicialComplex ι)
open Classical in
theorem kjY
    (k9 : ∀ e : Edge A, (azV A e).card ≤ 2)
    (e : Edge A) (q r : Triangle A) (hqr : q ≠ r)
    (heq : e.val ⊆ q.val) (her : e.val ⊆ r.val) :
    azV A e = {q, r} := by
  have hq : q ∈ azV A e := Finset.mem_filter.mpr ⟨Finset.mem_univ q, heq⟩
  have hr : r ∈ azV A e := Finset.mem_filter.mpr ⟨Finset.mem_univ r, her⟩
  have hpair : {q, r} ⊆ azV A e :=
    Finset.insert_subset_iff.mpr ⟨hq, Finset.singleton_subset_iff.mpr hr⟩
  apply (Finset.eq_of_subset_of_card_le hpair ?_).symm
  rw [Finset.card_pair hqr]
  exact k9 e
open Classical in
theorem q7X
    (k9 : ∀ e : Edge A, (azV A e).card ≤ 2)
    (hconn : (bNt A).Preconnected)
    (c : Module.Dual (ZMod 2) (Triangle A → ZMod 2))
    (hc : (ak5 A).dualMap c = 0) (q r : Triangle A) :
    c (Pi.single q 1) = c (Pi.single r 1) := by
  have hadj {q r : Triangle A} (hqr : (bNt A).Adj q r) :
      c (Pi.single q 1) = c (Pi.single r 1) := by
    obtain ⟨hne, e, heq, her⟩ := hqr
    have hpair := kjY A k9 e q r hne heq her
    have hz : (ak5 A).dualMap c (Pi.single e 1) = 0 := by rw [hc]; rfl
    rw [f9J, hpair, Finset.sum_pair hne] at hz
    exact CharTwo.add_eq_zero.mp hz
  obtain ⟨p⟩ := hconn q r
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hadj h).trans ih
open Classical in
theorem q7Y
    (k9 : ∀ e : Edge A, (azV A e).card ≤ 2)
    (hconn : (bNt A).Preconnected)
    (c : Module.Dual (ZMod 2) (Triangle A → ZMod 2))
    (hc : (ak5 A).dualMap c = 0) (q : Triangle A) :
    c = c (Pi.single q 1) • cWf A :=
  mVM A c _
    (fun t => q7X A k9 hconn c hc t q)
open Classical in
theorem abgf
    (k9 : ∀ e : Edge A, (azV A e).card ≤ 2)
    (hconn : (bNt A).Preconnected)
    (hne : ∃ e : Edge A, (azV A e).card = 1) :
    LinearMap.ker (ak5 A).dualMap = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  obtain ⟨e, he⟩ := hne
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp he
  have hz : c (Pi.single q 1) = 0 := by
    have hz : (ak5 A).dualMap c (Pi.single e 1) = 0 := by rw [hc]; rfl
    rw [f9J, hq, Finset.sum_singleton] at hz
    exact hz
  rw [q7Y A k9 hconn c hc q, hz, zero_smul]
open Classical in
noncomputable def abgg
    (k9 : ∀ e : Edge A, (azV A e).card = 2)
    (hconn : (bNt A).Preconnected) (q : Triangle A) :
    LinearMap.ker (ak5 A).dualMap ≃ₗ[ZMod 2] ZMod 2 where
  toFun c := c.val (Pi.single q 1)
  invFun r := ⟨r • cWf A, by
    change (ak5 A).dualMap (r • cWf A) = 0
    rw [map_smul, q7T A k9, smul_zero]⟩
  left_inv c := by
    apply Subtype.ext
    exact (q7Y A (fun e => (k9 e).le)
      hconn c.val c.property q).symm
  right_inv r := by
    simp only [LinearMap.smul_apply, smul_eq_mul, abge, mul_one]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem kjT
    (k9 : ∀ e : Edge A, (azV A e).card = 2)
    (hconn : (bNt A).Connected) :
    Module.finrank (ZMod 2) (LinearMap.ker (ak5 A).dualMap) = 1 := by
  let q : Triangle A := Classical.choice hconn.nonempty
  simpa using (abgg A k9 hconn.preconnected q).finrank_eq
theorem mVO
    (k9 : ∀ e : Edge A, (azV A e).card ≤ 2)
    (hconn : (bNt A).Preconnected)
    (hne : ∃ e : Edge A, (azV A e).card = 1) :
    Module.finrank (ZMod 2) (LinearMap.ker (ak5 A).dualMap) = 0 := by
  rw [abgf A k9 hconn hne]
  simp
end PreAbstractSimplicialComplex.afK
end
section
open Set PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qd E] [Qf ℝ E]
  (K : SimplicialComplex ℝ E)
theorem eCE
    (hconn : (bNt K.toPreAbstractSimplicialComplex).Connected) :
    (bNt K.lJ.toPreAbstractSimplicialComplex).Connected := by
  let e := K.aFD 3
  let f : bNt K.toPreAbstractSimplicialComplex →g
      bNt K.lJ.toPreAbstractSimplicialComplex := {
    toFun := e.symm
    map_rel' := by
      intro q r hqr
      obtain ⟨hne, t, htq, htr⟩ := hqr
      refine ⟨fun h => hne (e.symm.injective h), (K.aFD 2).symm t, ?_, ?_⟩
      · apply Finset.map_subset_map.mp
        change ((K.aFD 2).symm t).val.map (Function.Embedding.subtype _) ⊆
          ((K.aFD 3).symm q).val.map (Function.Embedding.subtype _)
        rw [K.bQX, K.bQX]
        exact htq
      · apply Finset.map_subset_map.mp
        change ((K.aFD 2).symm t).val.map (Function.Embedding.subtype _) ⊆
          ((K.aFD 3).symm r).val.map (Function.Embedding.subtype _)
        rw [K.bQX, K.bQX]
        exact htr }
  exact hconn.map f e.symm.surjective
theorem cwO [Fintype K.vertices]
    (e : Edge K.lJ.toPreAbstractSimplicialComplex) :
    (azV K.lJ.toPreAbstractSimplicialComplex e).card =
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧
        e.val.map (Function.Embedding.subtype _) ⊆ t}.ncard := by
  classical
  let : DecidableEq K.vertices := Classical.decEq K.vertices
  let A := K.lJ.toPreAbstractSimplicialComplex
  let emb : K.vertices ↪ E := Function.Embedding.subtype _
  rw [← ncard_coe_finset (azV A e)]
  apply ncard_congr (fun t _ => t.val.map emb)
  · intro t ht
    have hsub : e.val ⊆ t.val := (Finset.mem_filter.mp ht).2
    refine ⟨t.property.1, ?_, Finset.map_subset_map.mpr hsub⟩
    simpa only [Finset.card_map] using t.property.2
  · intro q r _ _ hqr
    exact Subtype.ext (Finset.map_injective emb hqr)
  · rintro t ⟨ht, htc, het⟩
    have hv (x : E) (hx : x ∈ t) : x ∈ K.vertices :=
      K.down_closed ht (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x)
    let b : Finset K.vertices := t.subtype (fun x => x ∈ K.vertices)
    have hbt : b.map emb = t := Finset.subtype_map_of_mem hv
    have hb : b ∈ A.faces := by
      change b.map emb ∈ K.faces
      rw [hbt]
      exact ht
    have hbc : b.card = 3 := by
      calc
        b.card = (b.map emb).card := by rw [Finset.card_map]
        _ = 3 := by rw [hbt]; exact htc
    have heb : e.val ⊆ b := Finset.map_subset_map.mp (hbt.symm ▸ het)
    refine ⟨⟨b, hb, hbc⟩, ?_, hbt⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heb⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
theorem kdB
    {E : Type*} [Qd E] [Qf ℝ E]
    [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {A O : Set K.space} (hA : Ql A) (hO : IsOpen O) (hAO : A ⊆ O) :
    ∃ (J : SimplicialComplex ℝ E) (V : Set K.space),
      J.faces.Finite ∧ J.space ⊆ K.space ∧ IsOpen V ∧ A ⊆ V ∧
      Subtype.val '' V ⊆ J.space ∧
      (Subtype.val : K.space → E) ⁻¹' J.space ⊆ O := by
  classical
  choose L W hL hLK hW hxW hWL hLO using fun x : A =>
    K.a7f hK x.val hO (hAO x.property)
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover W hW
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩)
  obtain ⟨J, hJ, hJs, _⟩ := bcW
    (fun x : t => L x) (fun x => hL x)
  let V : Set K.space := ⋃ x : t, W x
  refine ⟨J, V, hJ, ?_, isOpen_iUnion (fun x => hW x), ?_, ?_, ?_⟩
  · intro y hy
    rw [hJs] at hy
    obtain ⟨x, hx⟩ := mem_iUnion.mp hy
    exact hLK x hx
  · intro x hx
    obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion.mpr ⟨⟨y, hyt⟩, hxy⟩
  · rintro y ⟨x, hx, rfl⟩
    obtain ⟨a, hxa⟩ := mem_iUnion.mp hx
    rw [hJs]
    exact mem_iUnion.mpr ⟨a, hWL a (mem_image_of_mem Subtype.val hxa)⟩
  · intro y hy
    change (y : E) ∈ J.space at hy
    rw [hJs] at hy
    obtain ⟨a, hya⟩ := mem_iUnion.mp hy
    exact hLO a hya
end Geometry.SimplicialComplex
end
section
open Set Metric
namespace PoincareMT.aY.dO
theorem aa0J
    {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {U K : Set ((ι → ℝ) × (κ → ℝ))}
    (hU : IsOpen U) (hbounded : Bornology.IsBounded U) (hK : IsClosed K)
    (lU : K ⊆ (closedBall (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) 2) \
      (closedBall (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) 1))
    (o9 : K ⊆ closedBall (0 : ι → ℝ) 1 ×ˢ ball (0 : κ → ℝ) 2)
    (eRq : K ∩ (sphere (0 : ι → ℝ) 1 ×ˢ (univ : Set (κ → ℝ))) ⊆
      sphere (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) (3 / 2))
    (cW : frontier U = K ∪
      (sphere (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) (3 / 2))) :
    closure U ⊆ closedBall (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) 2 ∧
    closure U ⊆ closedBall (0 : ι → ℝ) 1 ×ˢ ball (0 : κ → ℝ) 2 ∧
    closedBall (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) 1 ⊆ closure U ∧
    ((Subtype.val : (closedBall (0 : ι → ℝ) 1 ×ˢ (univ : Set (κ → ℝ))) →
      (ι → ℝ) × (κ → ℝ)) ⁻¹'
      (closedBall (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) 1) ⊆
      interior (Subtype.val ⁻¹' closure U)) ∧
    closure U ∩ frontier (closedBall (0 : ι → ℝ) 1 ×ˢ (univ : Set (κ → ℝ))) =
      sphere (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) (3 / 2) := by
  have khc : frontier U ⊆
      closedBall (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) 2 := by
    intro x hx
    rcases cW.subset hx with hx | hx
    · exact (lU hx).1
    · exact ⟨sphere_subset_closedBall hx.1, closedBall_subset_closedBall (by norm_num) hx.2⟩
  have hbounds := aa0G
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2) hU hbounded khc
  have hstrict := aa0H
    (by norm_num : (0 : ℝ) < 2) hU hbounded (show frontier U ⊆
      (univ : Set (ι → ℝ)) ×ˢ ball (0 : κ → ℝ) 2 from by
      intro x hx
      rcases cW.subset hx with hx | hx
      · exact ⟨mem_univ _, (o9 hx).2⟩
      · exact ⟨mem_univ _, closedBall_subset_ball (by norm_num) hx.2⟩)
  have hUR : U ⊆ closedBall (0 : ι → ℝ) 1 ×ˢ (univ : Set (κ → ℝ)) :=
    fun x hx ↦ ⟨(hbounds (subset_closure hx)).1, mem_univ _⟩
  have hdis : Disjoint K
      (closedBall (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) 1) :=
    Set.disjoint_left.mpr fun x hx ↦ (lU hx).2
  have lP : closedBall (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) 1 ⊆ closure U := by
    apply aa0K (by norm_num) (by norm_num) hU hUR
    · apply Set.disjoint_left.mpr
      intro x hx aj8
      rcases cW.subset hx with hx | hx
      · exact (lU hx).2 ⟨ball_subset_closedBall aj8.1, ball_subset_closedBall aj8.2⟩
      · exact (not_lt_of_ge (mem_sphere_zero_iff_norm.mp hx.1).ge)
          (mem_ball_zero_iff.mp aj8.1)
    · refine ⟨(fun _ : ι ↦ (1 : ℝ), 0), ?_, mem_univ _, mem_ball_self (by norm_num)⟩
      apply cW.symm.subset
      right
      constructor
      · simp
      · exact mem_closedBall_self (by norm_num)
  refine ⟨hbounds, (fun x hx ↦ ⟨(hbounds hx).1, (hstrict hx).2⟩), lP,
    aa0L
      (by norm_num) hU hUR hK hdis cW lP, ?_⟩
  apply aa0M hU hUR
  rw [cW]
  have bex : frontier (closedBall (0 : ι → ℝ) 1 ×ˢ (univ : Set (κ → ℝ))) =
      sphere (0 : ι → ℝ) 1 ×ˢ (univ : Set (κ → ℝ)) := by
    simp only [frontier_prod_eq, frontier_univ, closure_univ,
      frontier_closedBall _ (by norm_num : (1 : ℝ) ≠ 0), prod_empty, empty_union]
  rw [bex]
  apply Set.Subset.antisymm
  · intro x hx
    rcases hx.1 with hxK | hxA
    · exact eRq ⟨hxK, hx.2⟩
    · exact hxA
  · exact fun x hx ↦ ⟨Or.inr hx, hx.1, mem_univ _⟩
end PoincareMT.aY.dO
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qd E] [Qf ℝ E]
theorem abg3
    {K : SimplicialComplex ℝ E} {n : ℕ} (order : Fin n → K.faces)
    (hinj : Function.Injective order)
    (aeP : ∀ i k, (order k).val ⊂ (order i).val → k < i)
    (P : ℕ → SimplicialComplex ℝ E)
    (hP : ∀ k, (P k).faces = {a | ∃ i : Fin n, i.val < k ∧ (order i).val = a})
    (i : Fin n) :
    Disjoint (P i.val).space
      (intrinsicInterior ℝ (convexHull ℝ ((order i).val : Set E))) := by
  classical
  apply disjoint_left.mpr
  intro x hx aga
  obtain ⟨a, ha, hxa⟩ := mem_space_iff.mp hx
  obtain ⟨k, hk, hka⟩ := (hP i.val).subset ha
  have hxk : x ∈ convexHull ℝ ((order k).val : Set E) := by
    rw [hka]
    exact hxa
  have hsub := K.aIr
    (order i).property (order k).property aga hxk
  have hne : (order i).val ≠ (order k).val := by
    intro heq
    have hik : i = k := hinj (Subtype.ext heq)
    exact (Nat.lt_irrefl i.val) (hik.symm ▸ hk)
  have hik := aeP k i (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  exact (not_lt_of_ge hik.le) hk
theorem gTF
    {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    {n : ℕ} (order : Fin n → K.faces) (horder : Function.Bijective order)
    (aeP : ∀ i k, (order k).val ⊂ (order i).val → k < i)
    (P : ℕ → SimplicialComplex ℝ E)
    (hP : ∀ k, (P k).faces = {a | ∃ i : Fin n, i.val < k ∧ (order i).val = a})
    {Y : Type*} {p : E → Y}
    (hcell : ∀ a : K.faces, InjOn p (convexHull ℝ (a.val : Set E)))
    {x y : E} (hx : x ∈ K.space) (hy : y ∈ K.space)
    (hne : x ≠ y) (hxy : p x = p y) :
    ∃ (i k : Fin n) (x' y' : E), k < i ∧
      ((x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x)) ∧
      x' ∈ intrinsicInterior ℝ (convexHull ℝ ((order i).val : Set E)) ∧
      y' ∈ intrinsicInterior ℝ (convexHull ℝ ((order k).val : Set E)) ∧
      x' ∉ (P i.val).space ∧ (order k).val ∈ (P i.val).faces ∧ p x' = p y' := by
  obtain ⟨a, ha, hxa⟩ := K.aYl hK hx
  obtain ⟨b, hb, hyb⟩ := K.aYl hK hy
  obtain ⟨i, hi⟩ := horder.surjective ⟨a, ha⟩
  obtain ⟨k, hk⟩ := horder.surjective ⟨b, hb⟩
  have hxi : x ∈ intrinsicInterior ℝ (convexHull ℝ ((order i).val : Set E)) := by
    simpa only [hi] using hxa
  have hyk : y ∈ intrinsicInterior ℝ (convexHull ℝ ((order k).val : Set E)) := by
    simpa only [hk] using hyb
  have hik : i ≠ k := by
    intro heq
    have hyi : y ∈ convexHull ℝ ((order i).val : Set E) := by
      rw [heq]
      exact intrinsicInterior_subset hyk
    exact hne (hcell (order i) (intrinsicInterior_subset hxi) hyi hxy)
  have hfree (q : Fin n) {z : E}
      (hz : z ∈ intrinsicInterior ℝ (convexHull ℝ ((order q).val : Set E))) :
      z ∉ (P q.val).space := fun hzP =>
    disjoint_left.mp
      (abg3 order horder.injective aeP P hP q) hzP hz
  rcases lt_or_gt_of_ne hik with hik | hki
  · exact ⟨k, i, y, x, hik, Or.inr ⟨rfl, rfl⟩, hyk, hxi, hfree k hyk,
      (hP k.val).symm.subset ⟨i, hik, rfl⟩, hxy.symm⟩
  · exact ⟨i, k, x, y, hki, Or.inl ⟨rfl, rfl⟩, hxi, hyk, hfree i hxi,
      (hP i.val).symm.subset ⟨k, hki, rfl⟩, hxy⟩
end Geometry.SimplicialComplex
end
section
open scoped BigOperators
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qd E] [Qf ℝ E]
  (K : SimplicialComplex ℝ E)
abbrev acf (n : ℕ) := {s : Finset E // s ∈ K.faces ∧ s.card = n}
theorem bwK (hK : K.faces.Finite) (n : ℕ) :
    Finite (K.acf n) :=
  (hK.subset (fun _ hs => hs.1)).to_subtype
noncomputable def abg5 : K.vertices ≃ K.acf 1 := by
  let f : K.vertices → K.acf 1 := fun p =>
    ⟨{p.val}, p.property, Finset.card_singleton p.val⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q h
    exact Subtype.ext (Finset.singleton_injective (congrArg Subtype.val h))
  · intro t
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp t.property.2
    have hpK : p ∈ K.vertices := by
      change {p} ∈ K.faces
      rw [← hp]
      exact t.property.1
    exact ⟨⟨p, hpK⟩, Subtype.ext hp.symm⟩
theorem mXb : Nat.card (K.acf 1) = Nat.card K.vertices :=
  (Nat.card_congr K.abg5).symm
def abg6 (A : SimplicialComplex ℝ E) (hAK : A ≤ K) (n : ℕ) :
    {s : K.acf n // s.val ∈ A.faces} ≃ A.acf n where
  toFun s := ⟨s.val.val, s.property, s.val.property.2⟩
  invFun s := ⟨⟨s.val, hAK s.property.1, s.property.2⟩, s.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
def abg7 (A : SimplicialComplex ℝ E) (hAK : A ≤ K) :
    {p : K.vertices // p.val ∈ A.vertices} ≃ A.vertices where
  toFun p := ⟨p.val.val, p.property⟩
  invFun p := ⟨⟨p.val, hAK p.property⟩, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
end Geometry.SimplicialComplex
namespace Fintype
open Classical in
theorem q8o {ι : Type*} [Fintype ι] (P : ι → Prop) :
    (∑ i, if P i then 1 else 2) + Nat.card {i // P i} = 2 * Nat.card ι := by
  classical
  have hmark : Nat.card {i // P i} = ∑ i, if P i then 1 else 0 := by
    rw [Nat.subtype_card (Finset.univ.filter P) (by simp), Finset.card_filter]
  rw [hmark, ← Finset.sum_add_distrib]
  calc
    (∑ i, ((if P i then 1 else 2) + if P i then 1 else 0)) = ∑ _i : ι, 2 := by
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> rfl
    _ = 2 * Nat.card ι := by
      simp only [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
        smul_eq_mul, Nat.mul_comm]
end Fintype
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qd E] [Qf ℝ E]
  [FiniteDimensional ℝ E]
theorem mV9
    (K P : SimplicialComplex ℝ E) (hPK : P ≤ K)
    {C : Set E} (hC : IsClosed C) (hcover : K.space ⊆ P.space ∪ C)
    {a : Finset E} (ha : a ∈ K.faces) (haP : a ∉ P.faces) :
    convexHull ℝ (a : Set E) ⊆ C := by
  have hrel : intrinsicInterior ℝ (convexHull ℝ (a : Set E)) ⊆ C := by
    intro x hx
    rcases hcover (K.convexHull_subset_space ha (intrinsicInterior_subset hx)) with hxP | hxC
    · obtain ⟨b, hb, hxb⟩ := mem_space_iff.mp hxP
      exact False.elim (haP (P.down_closed hb
        (K.aIr ha (hPK hb) hx hxb)
        (K.nonempty_of_mem_faces ha)))
    · exact hxC
  exact (convex_convexHull ℝ (a : Set E)).e0X.trans
    (closure_minimal hrel hC)
theorem dta
    (K L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    {a : Finset E} (ha : a ∈ K.faces)
    (hsub : convexHull ℝ (a : Set E) ⊆ L.space)
    {n : ℕ} (hbound : ∀ b ∈ L.faces, b.card ≤ n) : a.card ≤ n := by
  let : Finite L.faces := hL.to_subtype
  have hcover : convexHull ℝ (a : Set E) ⊆
      ⋃ b : L.faces, (affineSpan ℝ (b.val : Set E) : Set E) := by
    intro x hx
    obtain ⟨b, hb, hxb⟩ := mem_space_iff.mp (hsub hx)
    exact mem_iUnion.mpr ⟨⟨b, hb⟩, convexHull_subset_affineSpan (s := (b : Set E)) hxb⟩
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces ha
  have hne : (convexHull ℝ (a : Set E)).Nonempty :=
    ⟨v, subset_convexHull ℝ (a : Set E) hv⟩
  obtain ⟨b, hb⟩ := Convex.f6F
    (convex_convexHull ℝ (a : Set E)) hne
    (fun b : L.faces => affineSpan ℝ (b.val : Set E)) hcover
  exact ((K.indep ha).card_le_card_of_subset_affineSpan
    ((subset_convexHull ℝ (a : Set E)).trans hb)).trans (hbound b.val b.property)
end Geometry.SimplicialComplex
end
section
open Set Metric
namespace Geometry.SimplicialComplex
variable {E G : Type*} [Qd E] [Qf ℝ E]
  [FiniteDimensional ℝ E]
  [Qd G] [Qf ℝ G] [FiniteDimensional ℝ G]
theorem abgq
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (P Z : SimplicialComplex ℝ G) (hP : P.faces.Finite) (hZP : Z ≤ P)
    (f : C(K.space, P.space)) (B : Set K.space) (hB : Ql B)
    (O : Set G) (hO : IsOpen ((Subtype.val : Z.space → G) ⁻¹' O))
    (hBO : MapsTo (fun x : K.space => (f x : G)) B (O ∩ Z.space)) :
    ∃ g : E → G, fF g K.space ∧
      (∀ x : K.space, segment ℝ (f x : G) (g x) ⊆ P.space) ∧
      ∀ x ∈ B, segment ℝ (f x : G) (g x) ⊆ O ∩ Z.space := by
  classical
  obtain ⟨U, hU, hUO⟩ := isOpen_induced_iff.mp hO
  have himage : Ql ((fun x : K.space => (f x : G)) '' B) :=
    hB.image (continuous_subtype_val.comp f.continuous)
  have edZ : (fun x : K.space => (f x : G)) '' B ⊆ U := by
    rintro y ⟨x, hx, rfl⟩
    have h : (⟨(f x : G), (hBO hx).2⟩ : Z.space) ∈
        (Subtype.val : Z.space → G) ⁻¹' O := (hBO hx).1
    rw [← hUO] at h
    exact h
  obtain ⟨rho, jD, abgR⟩ := himage.exists_thickening_subset_open hU edZ
  let n := hP.toFinset.sup Finset.card
  have hn (s : Finset G) (hs : s ∈ P.faces) : s.card ≤ n + 1 :=
    (Finset.le_sup (hP.mem_toFinset.mpr hs)).trans (Nat.le_succ n)
  obtain ⟨P₀, hP₀, aGq, _, aIG⟩ :=
    P.gRL hP hn (half_pos jD)
  have hZP₀ : Z.space ⊆ P₀.space := fun _ hx =>
    aGq.aaN.symm.subset (zV hZP hx)
  obtain ⟨R, Z', hR, q8g, q8h, hZ'⟩ :=
    P₀.eCd Z hP₀ (hP.subset hZP) hZP₀
  have hRP : R.aqi P := q8g.trans aGq
  have hdiam (t : Finset G) (ht : t ∈ R.faces) :
      diam (convexHull ℝ (t : Set G)) ≤ rho / 2 := by
    obtain ⟨s, hs, hts⟩ := q8g.bDU t ht
    exact (diam_mono hts (s.finite_toSet.isCompact_convexHull ℝ).isBounded).trans (aIG s hs)
  let fR : C(K.space, R.space) :=
    ⟨fun x => ⟨(f x : G), hRP.aaN.symm.subset (f x).property⟩,
      (continuous_subtype_val.comp f.continuous).subtype_mk _⟩
  obtain ⟨g, L, hL, hLK, hg, o7⟩ :=
    K.abgT hK R hR fR
  refine ⟨g, ⟨L, hL, hLK.aaN, hg⟩, ?_, ?_⟩
  · intro x
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp (fR x).property
    have hgt := o7 x t ht hxt
    exact ((convex_convexHull ℝ (t : Set G)).segment_subset hxt hgt).trans
      (fun _ hy => hRP.aaN.subset (R.convexHull_subset_space ht hy))
  · intro x hx y hy
    have mbL : (fR x : G) ∈ Z'.space := by
      rw [hZ']
      exact (hBO hx).2
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp mbL
    have hgt := o7 x t (q8h ht) hxt
    have hyt : y ∈ convexHull ℝ (t : Set G) :=
      (convex_convexHull ℝ (t : Set G)).segment_subset hxt hgt hy
    have hyZ : y ∈ Z.space := hZ'.subset (Z'.convexHull_subset_space ht hyt)
    have hdist : dist y (f x : G) < rho :=
      ((dist_le_diam_of_mem (t.finite_toSet.isCompact_convexHull ℝ).isBounded hyt hxt).trans
        (hdiam t (q8h ht))).trans_lt (half_lt_self jD)
    have hyU : y ∈ U := abgR (mem_thickening_iff.mpr
      ⟨(f x : G), mem_image_of_mem (fun x : K.space => (f x : G)) hx, hdist⟩)
    have hyO : (⟨y, hyZ⟩ : Z.space) ∈ (Subtype.val : Z.space → G) ⁻¹' O := by
      rw [← hUO]
      exact hyU
    exact ⟨hyO, hyZ⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace OpenPartialHomeomorph
theorem abg4
    {U X E : Type*} [Qc X]
    [Qd E] [Qf ℝ E]
    (Q : Qg X E) (ell : E →ᴬ[ℝ] ℝ)
    {D A P S : Set U} {R : Set X} {J C : Set E} {f : U → X}
    (hC : C = J ∩ {z | 0 ≤ ell z})
    (hSD : S ⊆ D) (hAP : A ⊆ P) (hfR : MapsTo f D R)
    (kZ : ∀ x ∈ D, f x ∈ frontier R ↔ x ∈ A)
    (hfQ : MapsTo f S Q.source)
    (kF : ∀ y ∈ Q.source, y ∈ R ↔ 0 ≤ ell (Q y))
    (cW : ∀ y ∈ Q.source, y ∈ frontier R ↔ ell (Q y) = 0)
    (kL : ∀ x ∈ S, Q (f x) ∈ interior J) :
    ∀ x ∈ S, x ∉ P → Q (f x) ∈ interior C := by
  intro x hx hxP
  have hnonneg : 0 ≤ ell (Q (f x)) := (kF _ (hfQ hx)).mp (hfR (hSD hx))
  have hne : ell (Q (f x)) ≠ 0 := by
    intro hz
    exact hxP (hAP ((kZ x (hSD hx)).mp ((cW _ (hfQ hx)).mpr hz)))
  have hpos : 0 < ell (Q (f x)) := lt_of_le_of_ne hnonneg (Ne.symm hne)
  have hstrict : {z | 0 < ell z} ⊆ {z | 0 ≤ ell z} :=
    fun z hz => (show 0 < ell z from hz).le
  have ju : Q (f x) ∈ interior {z | 0 ≤ ell z} :=
    interior_maximal hstrict (isOpen_lt continuous_const ell.continuous) hpos
  rw [hC, interior_inter]
  exact ⟨kL x hx, ju⟩
end OpenPartialHomeomorph
end
section
open Set Geometry
namespace OpenPartialHomeomorph
variable {M E G : Type*} [Qc M] [T2Space M]
  [Qd E] [Qf ℝ E] [FiniteDimensional ℝ E]
  [Qd G] [Qf ℝ G] [FiniteDimensional ℝ G]
omit [T2Space M] [FiniteDimensional ℝ G] in
private theorem abgy
    {N : Set M} {F : M → G} (hinj : InjOn F N)
    (B : Qg M E) (psi : E →ᴬ[ℝ] ℝ)
    (aad : psi.toAffineMap.linear ≠ 0)
    (hBN : ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ psi (B y))
    (hF : k7 (F ∘ B.symm) B.target)
    {x : M} (hxB : x ∈ B.source) :
    ∃ (U D : Set M) (K L : SimplicialComplex ℝ G),
      IsOpen U ∧ x ∈ U ∧ D ⊆ N ∧ U ∩ N ⊆ D ∧
      K.faces.Finite ∧ L.faces.Finite ∧
      K.space = F '' D ∧ L.space = F '' (D ∩ frontier N) := by
  classical
  obtain ⟨J, hJ, hxJ, hJt, hFJ⟩ := hF (B x) (B.mapsTo hxB)
  let A : E →ᵃ[ℝ] ℝ := psi.toAffineMap
  let cuts : Finset (E →ᵃ[ℝ] ℝ) := {A, -A}
  let n := hJ.toFinset.sup Finset.card
  have hn (s : Finset E) (hs : s ∈ J.faces) : s.card ≤ n + 1 :=
    (Finset.le_sup (hJ.mem_toFinset.mpr hs)).trans (Nat.le_succ n)
  obtain ⟨T, hT, hTJ, _, ahw⟩ :=
    J.bNi hJ hn cuts
  let P := T.ehr {-A}
  let Z := T.ehr cuts
  have hP : P.faces.Finite := T.gTM {-A} hT
  have hZ : Z.faces.Finite := T.gTM cuts hT
  have cws : P.space = T.space ∩ {y | 0 ≤ psi y} := by
    rw [T.fuU {-A} (by
      intro a ha
      rcases Finset.mem_singleton.mp ha with rfl
      exact ahw (-A) (by simp [cuts]))]
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, Finset.mem_singleton, forall_eq]
    change (y ∈ T.space ∧ -psi y ≤ 0) ↔ (y ∈ T.space ∧ 0 ≤ psi y)
    rw [neg_nonpos]
  have dJs : Z.space = T.space ∩ {y | psi y = 0} := by
    rw [T.fuU cuts ahw]
    ext y
    simp only [cuts, mem_inter_iff, mem_ofPred_eq, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    change (y ∈ T.space ∧ psi y ≤ 0 ∧ -psi y ≤ 0) ↔
      (y ∈ T.space ∧ psi y = 0)
    rw [neg_nonpos]
    exact and_congr_right fun _ => ⟨fun h => le_antisymm h.1 h.2,
      fun h => ⟨h.le, h.ge⟩⟩
  have hPt : P.space ⊆ B.target := by
    rw [cws, hTJ.aaN]
    exact inter_subset_left.trans hJt
  have hZP : Z.space ⊆ P.space := by
    rw [dJs, cws]
    exact fun _ hy => ⟨hy.1, hy.2.ge⟩
  have f90 : MapsTo B.symm P.space N := by
    intro y hy
    apply (hBN (B.symm y) (B.symm.mapsTo (hPt hy))).mpr
    rw [B.right_inv (hPt hy)]
    exact (cws ▸ hy).2
  have amM : InjOn (F ∘ B.symm) P.space := by
    intro y hy z hz hyz
    exact B.symm.injOn (hPt hy) (hPt hz) (hinj (f90 hy) (f90 hz) hyz)
  have hFT : T.n9 (F ∘ B.symm) := hTJ.a50 hFJ
  have hFP : P.n9 (F ∘ B.symm) := fun s hs => hFT s hs.1
  have hFZ : Z.n9 (F ∘ B.symm) := fun s hs => hFT s hs.1
  let D : Set M := B.symm '' P.space
  let U : Set M := B.source ∩ B ⁻¹' interior J.space
  have hU : IsOpen U :=
    B.continuousOn.isOpen_inter_preimage B.open_source isOpen_interior
  have hUN : U ∩ N ⊆ D := by
    intro y hy
    refine ⟨B y, ?_, B.left_inv hy.1.1⟩
    rw [cws, hTJ.aaN]
    exact ⟨interior_subset hy.1.2, (hBN y hy.1.1).mp hy.2⟩
  have cW := B.aN7 psi aad hBN
  have bbm : B.symm '' Z.space = D ∩ frontier N := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨z, hZP hz, rfl⟩, ?_⟩
      exact (cW.symm_apply_mem_iff (hPt (hZP hz))).mpr ((dJs ▸ hz).2)
    · rintro ⟨⟨z, hz, rfl⟩, avH⟩
      refine ⟨z, ?_, rfl⟩
      rw [dJs]
      exact ⟨(cws ▸ hz).1, (cW.symm_apply_mem_iff (hPt hz)).mp avH⟩
  refine ⟨U, D, hFP.afc amM, hFZ.afc (amM.mono hZP),
    hU, ⟨hxB, hxJ⟩, ?_, hUN, hFP.apx amM hP,
    hFZ.apx (amM.mono hZP) hZ, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact f90 hy
  · rw [hFP.akX]
    exact (image_image F B.symm P.space).symm
  · rw [hFZ.akX]
    exact (image_image F B.symm Z.space).symm.trans
      (congrArg (fun Q : Set M => F '' Q) bbm)
omit [T2Space M] [FiniteDimensional ℝ G] in
private theorem abgz
    {N : Set M} {F : M → G} (hinj : InjOn F N)
    (B : Qg M E)
    (hF : k7 (F ∘ B.symm) B.target)
    {x : M} (hxB : x ∈ B.source) (hxN : x ∈ interior N) :
    ∃ (U D : Set M) (K L : SimplicialComplex ℝ G),
      IsOpen U ∧ x ∈ U ∧ D ⊆ N ∧ U ∩ N ⊆ D ∧
      K.faces.Finite ∧ L.faces.Finite ∧
      K.space = F '' D ∧ L.space = F '' (D ∩ frontier N) := by
  classical
  obtain ⟨J, hJ, hxJ, _, hFJ⟩ := hF (B x) (B.mapsTo hxB)
  let V : Set E := B.target ∩ B.symm ⁻¹' interior N
  have hV : IsOpen V :=
    B.symm.continuousOn.isOpen_inter_preimage B.open_target isOpen_interior
  have hxV : B x ∈ V := by
    refine ⟨B.mapsTo hxB, ?_⟩
    change B.symm (B x) ∈ interior N
    rw [B.left_inv hxB]
    exact hxN
  obtain ⟨T, hT, hxT, hTV, hFT⟩ := hFJ.e3k hJ
    (isCompact_singleton (x := B x)) hV (singleton_subset_iff.mpr ⟨hxJ, hxV⟩)
  have hTt : T.space ⊆ B.target := fun _ hy => (hTV hy).2.1
  have mW5 : MapsTo B.symm T.space (interior N) := fun _ hy => (hTV hy).2.2
  have e3l : InjOn (F ∘ B.symm) T.space := by
    intro y hy z hz hyz
    exact B.symm.injOn (hTt hy) (hTt hz)
      (hinj (interior_subset (mW5 hy)) (interior_subset (mW5 hz)) hyz)
  let D : Set M := B.symm '' T.space
  let U : Set M := B.source ∩ B ⁻¹' interior T.space
  have hU : IsOpen U :=
    B.continuousOn.isOpen_inter_preimage B.open_source isOpen_interior
  have q70 : D ⊆ interior N := by
    rintro _ ⟨y, hy, rfl⟩
    exact mW5 hy
  have bbm : D ∩ frontier N = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact disjoint_left.mp disjoint_interior_frontier (q70 hy.1) hy.2
  refine ⟨U, D, hFT.afc e3l, ⊥, hU,
    ⟨hxB, hxT (mem_singleton _)⟩, q70.trans interior_subset, ?_,
    hFT.apx e3l hT, ?_, ?_, ?_⟩
  · intro y hy
    exact ⟨B y, interior_subset hy.1.2, B.left_inv hy.1.1⟩
  · exact Set.finite_empty
  · rw [hFT.akX]
    exact (image_image F B.symm T.space).symm
  · rw [SimplicialComplex.space_bot, bbm, image_empty]
theorem aa2N
    {ι : Type*} (e : ι → Qg M E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {F : M → G} (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    {N : Set M} (hN : Ql N) (hinj : InjOn F N)
    (fq : ∀ x ∈ frontier N,
      ∃ (psi : E →ᴬ[ℝ] ℝ) (v : E) (B : Qg M E),
        psi.contLinear v = 1 ∧ x ∈ B.source ∧ psi (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ jz E) ∧
        ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ psi (B y)) :
    ∃ K L : SimplicialComplex ℝ G, K.faces.Finite ∧ L.faces.Finite ∧
      K.space = F '' N ∧ L.space = F '' frontier N := by
  classical
  have hlocal (x : N) :
      ∃ (U D : Set M) (K L : SimplicialComplex ℝ G),
        IsOpen U ∧ (x : M) ∈ U ∧ D ⊆ N ∧ U ∩ N ⊆ D ∧
        K.faces.Finite ∧ L.faces.Finite ∧
        K.space = F '' D ∧ L.space = F '' (D ∩ frontier N) := by
    by_cases hx : (x : M) ∈ frontier N
    · obtain ⟨psi, v, B, hnorm, hxB, _, aXD, hBN⟩ := fq x hx
      have aad : psi.toAffineMap.linear ≠ 0 := by
        intro hzero
        have hv : psi.toAffineMap.linear v = 1 := hnorm
        rw [hzero, LinearMap.zero_apply] at hv
        exact zero_ne_one hv
      exact abgy hinj B psi aad hBN
        (iNQ e hcover hF B aXD) hxB
    · obtain ⟨i, hxi⟩ := hcover x
      exact abgz hinj (e i) (hF i) hxi
        ((mem_interior_iff_notMem_frontier x.property).mpr hx)
  choose U D K L hU hxU hDN hUD hK hL hKD hLD using hlocal
  obtain ⟨s, hs⟩ := hN.elim_finite_subcover U hU
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  have cft : (⋃ a : s, D a) = N := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨a, hxa⟩ := mem_iUnion.mp hx
      exact hDN a hxa
    · intro x hx
      obtain ⟨a, has, hxa⟩ := mem_iUnion₂.mp (hs hx)
      exact mem_iUnion.mpr ⟨⟨a, has⟩, hUD a ⟨hxa, hx⟩⟩
  obtain ⟨K', hK', hKs, _⟩ :=
    SimplicialComplex.bcW (fun a : s => K a) (fun a => hK a)
  obtain ⟨L', hL', hLs, _⟩ :=
    SimplicialComplex.bcW (fun a : s => L a) (fun a => hL a)
  refine ⟨K', L', hK', hL', ?_, ?_⟩
  · rw [hKs]
    simp_rw [hKD]
    rw [← image_iUnion, cft]
  · rw [hLs]
    simp_rw [hLD]
    rw [← image_iUnion, ← iUnion_inter, cft,
      inter_eq_self_of_subset_right hN.isClosed.frontier_subset]
end OpenPartialHomeomorph
end
section
open Set
namespace ContinuousAffineMap
variable {E : Type*} [Qd E] [Qf ℝ E]
  [FiniteDimensional ℝ E]
theorem abgu
    (ell : E →ᴬ[ℝ] ℝ) (hell : ell.toAffineMap.linear ≠ 0)
    {U A : Set E} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hne : (U ∩ {x | 0 ≤ ell x}).Nonempty)
    (hA : A ⊆ {x | ell x = 0}) :
    IsConnected ((U ∩ {x | 0 ≤ ell x}) \ A) := by
  have hopen : IsOpenMap (ell : E → ℝ) := ell.toAffineMap.isOpenMap ell.continuous
    (ell.toAffineMap.linear_surjective_iff.mp (LinearMap.surjective hell))
  have hclosure : closure {x | 0 < ell x} = {x | 0 ≤ ell x} := by
    change closure ((ell : E → ℝ) ⁻¹' Ioi 0) = (ell : E → ℝ) ⁻¹' Ici 0
    rw [← hopen.preimage_closure_eq_closure_preimage ell.continuous, closure_Ioi]
  have hdense : U ∩ {x | 0 ≤ ell x} ⊆ closure (U ∩ {x | 0 < ell x}) := by
    intro x hx
    exact hU.inter_closure ⟨hx.1, hclosure.symm ▸ hx.2⟩
  have hpos : (U ∩ {x | 0 < ell x}).Nonempty := (hne.mono hdense).of_closure
  have hconnected : IsConnected (U ∩ {x | 0 < ell x}) :=
    (hconv.inter ((convex_Ioi (0 : ℝ)).affine_preimage ell.toAffineMap)).isConnected hpos
  apply hconnected.subset_closure
  · intro x hx
    have hxpos : 0 < ell x := hx.2
    refine ⟨⟨hx.1, hxpos.le⟩, ?_⟩
    intro hxA
    exact (ne_of_gt hxpos) (hA hxA)
  · intro x hx
    exact hdense hx.1
end ContinuousAffineMap
end
section
open Set
namespace Geometry
variable {E F G : Type*} [Qd E] [Qf ℝ E]
  [Qd F] [Qf ℝ F]
  [Qd G] [Qf ℝ G]
  [FiniteDimensional ℝ E]
theorem k7.prod_mk {f : E → F} {g : E → G} {U : Set E}
    (hf : k7 f U) (hg : k7 g U) :
    k7 (fun x => (f x, g x)) U := by
  intro x hx
  obtain ⟨K, hK, hxK, hKU, hfK⟩ := hf x hx
  obtain ⟨L, hL, hxL, _, hgL⟩ := hg x hx
  obtain ⟨R, hR, hxR, eku⟩ :=
    SimplicialComplex.a3s isCompact_singleton
      (isOpen_interior.inter isOpen_interior) (singleton_subset_iff.mpr ⟨hxK, hxL⟩)
  have hRf := (hfK.afb hK).restrict R hR
    (fun _ hp => interior_subset (eku hp).1)
  have hRg := (hgL.afb hL).restrict R hR
    (fun _ hp => interior_subset (eku hp).2)
  obtain ⟨T, hT, hTR, hfg⟩ := hRf.prod_mk hRg
  refine ⟨T, hT, ?_, ?_, hfg⟩
  · rw [hTR]
    exact hxR (mem_singleton x)
  · rw [hTR]
    exact fun _ hp => hKU (interior_subset (eku hp).1)
variable [FiniteDimensional ℝ F]
variable {H : Type*} [Qd H] [Qf ℝ H]
theorem k7.prodMap {f : E → G} {g : F → H}
    {U : Set E} {V : Set F}
    (hf : k7 f U) (hg : k7 g V) :
    k7 (Prod.map f g) (U ×ˢ V) := by
  have hUV : IsOpen (U ×ˢ V) := hf.isOpen.prod hg.isOpen
  let a := (ContinuousLinearMap.fst ℝ E F).toContinuousAffineMap
  let b := (ContinuousLinearMap.snd ℝ E F).toContinuousAffineMap
  have ha := (hf.comp (adV a isOpen_univ)).mono hUV
    (fun p hp => ⟨mem_univ _, hp.1⟩)
  have hb := (hg.comp (adV b isOpen_univ)).mono hUV
    (fun p hp => ⟨mem_univ _, hp.2⟩)
  exact ha.prod_mk hb
theorem fv5
    (e : Qg E E) (f : Qg F F)
    (he : e ∈ jz E) (hf : f ∈ jz F) :
    e.prod f ∈ jz (E × F) := by
  have he' := (aTW E e).mp he
  have hf' := (aTW F f).mp hf
  exact ⟨he'.1.prodMap hf'.1, he'.2.prodMap hf'.2⟩
end Geometry
end
section
open Set
namespace Geometry
variable {E : Type*} [Qd E] [Qf ℝ E]
  [FiniteDimensional ℝ E]
theorem fF.min {f g : E → ℝ} {S : Set E}
    (hf : fF f S) (hg : fF g S) :
    fF (fun x => min (f x) (g x)) S := by
  apply (hf.sub (hf.sub hg).cdm).congr
  intro x _
  change f x - max 0 (f x - g x) = Min.min (f x) (g x)
  by_cases h : f x ≤ g x
  · rw [min_eq_left h, max_eq_left (by linarith), sub_zero]
  · rw [min_eq_right (le_of_not_ge h), max_eq_right (by linarith)]
    ring
end Geometry
end
