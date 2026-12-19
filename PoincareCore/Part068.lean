/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Separation.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Logic.Relation
import Mathlib.Order.Zorn
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Convex.Basic
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import PoincareCore.Part059
import PoincareCore.Part060
import PoincareCore.Part058
import PoincareCore.Part061
import PoincareCore.Part062
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => MDifferentiableAt
local notation:max "Qf" => IsManifold
local notation:max "Qg" => ContMDiffAt
local notation:max "Qh" => ContMDiff
local notation:max "Qi" => ContMDiffOn
local notation:max "Qj" => HasDerivAt
local notation:max "Qk" => NormedAddCommGroup
local notation:max "Ql" => Continuous
local notation:max "Qm" => TangentBundle
local notation:max "Qn" => IsLocalDiffeomorphOn
local notation:max "Qo" => MeasurableSpace
local notation:max "Qp" => ContinuousOn
local notation:max "Qq" => OpenPartialHomeomorph
local notation:max "Qr" => HasCompactSupport
local notation:max "Qs" => ContinuousAt
local notation:max "Qt" => IsCompact
local notation:max "Qu" => ContDiffAt
local notation:max "Qv" => ContDiff
local notation:max "Qw" => NormedSpace
local notation:max "Qx" => Diffeomorph
local notation:max "Qy" => BorelSpace
local notation:max "Qz" => LocallyConnectedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.je
variable {S : aew.{u}} {J : Set ℝ}
  (G : ab9 S J)
private local instance : Qc G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : Qd (Qa ℝ (Fin 3)) G.limit.carrier.carrier :=
  G.limit.carrier.chartedSpace
private local instance : Qf (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
theorem xM3
    (t : ℝ) (ht : t ∈ J) (x y : G.limit.rS.carrier)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∀ᶠ k : ℕ in atTop,
      t ∈ Icc (-G.exhaustion.time k) 0 ∧
      x ∈ G.exhaustion.space k ∧ y ∈ G.exhaustion.space k ∧
      ∀ hs : t ∈ Icc (-G.exhaustion.time k) 0,
        let h := (S.flow (G.subsequence k)).metric
          ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k))
        let xk := (G.embedding k).forward t hs x
        let yk := (G.embedding k).forward t hs y
        h.edist xk yk ≠ ⊤ ∧
        Real.sqrt (S.scale (G.subsequence k)) * (h.edist xk yk).toReal <
          2 * (((G.limit.flow.metric t).edist x y).toReal + delta) := by
  let : T3Space G.limit.carrier.carrier := G.limit.carrier.t3Space
  let : ConnectedSpace G.limit.carrier.carrier := G.limit.connectedSpace
  let g := G.limit.flow.metric t
  let r := (g.edist x y).toReal + delta
  have hr : 0 < r := by dsimp only [r]; positivity
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : G.limit.carrier.carrier → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hxy : g.edist x y < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal (g.edist_ne_top x y)]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by dsimp [r]; linarith)
  obtain ⟨gamma, hg0, hg1, kN, uj, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hxy zero_lt_one
  let K := gamma '' Icc (0 : ℝ) 1
  have hK : Qt K := isCompact_Icc.image kN.continuous
  have hxK : x ∈ K := ⟨0, by norm_num, hg0⟩
  have hyK : y ∈ K := ⟨1, by norm_num, hg1⟩
  filter_upwards [pNq G hK t ht
    (lambda := 1 / 2) (by norm_num) (by norm_num)] with k hk
  refine ⟨hk.2.1, hk.1 hxK, hk.1 hyK, ?_⟩
  intro hs
  let f := (G.embedding k).forward t hs
  let h := (S.flow (G.subsequence k)).metric
    ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k))
  let C := 2 / Real.sqrt (S.scale (G.subsequence k))
  have hroot : 0 < Real.sqrt (S.scale (G.subsequence k)) :=
    Real.sqrt_pos.mpr (G.embedding k).iO
  have hC : 0 < C := div_pos two_pos hroot
  have hf : ∀ u ∈ Icc (0 : ℝ) 1, Qg (𝓡 3) (𝓡 3) 1 f (gamma u) := by
    intro u hu
    have hgu := hk.1 (mem_image_of_mem gamma hu)
    exact ((G.embedding k).aa6 t hs (gamma u) hgu).contMDiffAt
      ((G.exhaustion.ak0 k).mem_nhds hgu) |>.of_le (by simp)
  have xg : 1 / ((1 / 2) * Real.sqrt (S.scale (G.subsequence k))) = C := by
    dsimp [C]
    field_simp
  have ecN : h.pathELength (f ∘ gamma) 0 1 ≤ ENNReal.ofReal C * g.pathELength gamma 0 1 :=
    g.gIz h hC.le kN hf
      (fun u hu v => by
        simpa only [xg] using (hk.2.2 (gamma u) (mem_image_of_mem gamma hu) v hs).2)
  have hdist : h.edist (f x) (f y) ≤ h.pathELength (f ∘ gamma) 0 1 := by
    let : Bundle.RiemannianBundle
        (Qb (𝓡 3) : ((S.flow (G.subsequence k)).slice
          ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k))).carrier → Type _) :=
      ⟨h.toRiemannianMetric⟩
    exact Manifold.riemannianEDist_le_pathELength
      (fun u hu => ((hf u hu).comp u kN.contMDiffAt).contMDiffWithinAt)
      (by simp only [Function.comp_apply, hg0])
      (by simp only [Function.comp_apply, hg1]) zero_le_one
  have hstrict : h.edist (f x) (f y) < ENNReal.ofReal (C * r) := by
    rw [ENNReal.ofReal_mul hC.le]
    exact (hdist.trans ecN).trans_lt
      (ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hC).ne'
        ENNReal.ofReal_ne_top uj)
  refine ⟨ne_top_of_lt hstrict, ?_⟩
  have xNp := mul_lt_mul_of_pos_left (ENNReal.toReal_lt_of_lt_ofReal hstrict) hroot
  have hcancel : Real.sqrt (S.scale (G.subsequence k)) * (C * r) = 2 * r := by
    dsimp only [C]
    field_simp
  rwa [hcancel] at xNp
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT
namespace aIO
def relabel {C : ℝ → Sort v} {s t : ℝ} (h : s = t) (x : C s) : C t := h ▸ x
noncomputable def cBI (slice : ℝ → l5.{u})
    (s t : ℝ) (h : s = t) :
    Qx (𝓡 3) (𝓡 3) (slice s).carrier (slice t).carrier ∞ := by
  subst t
  exact Diffeomorph.refl (𝓡 3) (slice s).carrier ∞
noncomputable def identify (slice : ℝ → l5.{u})
    (tau : ℝ → ℝ) (t : ℝ) (h : tau t = t) :
    Qx (𝓡 3) (𝓡 3) (slice t).carrier (slice (tau t)).carrier ∞ :=
  cBI slice t (tau t) h.symm
theorem gEi (slice : ℝ → l5.{u})
    {s t : ℝ} (h : s = t) (U : Set (slice s).carrier) :
    cBI slice s t h '' U =
      relabel (C := fun r => Set (slice r).carrier) h U := by
  subst t
  exact Set.image_id _
def dD3 (slice : ℝ → l5.{u})
    {s t : ℝ} (h : s = t) (B : l5.{u})
    (U : Set (slice s).carrier) (V : Set B.carrier)
    (e : ak4 (slice s) B U V) :
    ak4 (slice t) B
      (relabel (C := fun r => Set (slice r).carrier) h U) V := by
  subst t
  exact e
theorem jNb (slice : ℝ → l5.{u})
    {s t : ℝ} (h : s = t) (B : l5.{u})
    (U : Set (slice s).carrier) (V : Set B.carrier)
    (e : ak4 (slice s) B U V) (x : (slice s).carrier) :
    (dD3 slice h B U V e).map (cBI slice s t h x) = e.map x := by
  subst t
  rfl
theorem wBU (slice : ℝ → l5.{u})
    {s t : ℝ} (h : s = t) (B : l5.{u})
    (U : Set (slice s).carrier) (V : Set B.carrier)
    (e : ak4 (slice s) B U V) (x : B.carrier) :
    (dD3 slice h B U V e).inverse x =
      cBI slice s t h (e.inverse x) := by
  subst t
  rfl
def region (slice : ℝ → l5.{u})
    {s s' t t' : ℝ} (hs : s = s') (ht : t = t')
    (U : Set (slice s).carrier) (V : Set (slice t).carrier)
    (e : ak4 (slice s) (slice t) U V) :
    ak4 (slice s') (slice t')
      (relabel (C := fun r => Set (slice r).carrier) hs U)
      (relabel (C := fun r => Set (slice r).carrier) ht V) := by
  subst s'
  subst t'
  exact e
theorem jNc (slice : ℝ → l5.{u})
    {s s' t t' : ℝ} (hs : s = s') (ht : t = t')
    (U : Set (slice s).carrier) (V : Set (slice t).carrier)
    (e : ak4 (slice s) (slice t) U V) (x : (slice s).carrier) :
    (region slice hs ht U V e).map (cBI slice s s' hs x) =
      cBI slice t t' ht (e.map x) := by
  subst s'
  subst t'
  rfl
theorem wBV (slice : ℝ → l5.{u})
    (s t : ℝ) (h : s = t) (x : (slice s).carrier) :
    HEq (cBI slice s t h x) x := by
  subst t
  rfl
theorem fT9 (slice : ℝ → l5.{u})
    (tau : ℝ → ℝ) (t : ℝ) (h : tau t = t) (x : (slice t).carrier) :
    HEq (identify slice tau t h x) x :=
  wBV slice t (tau t) h.symm x
theorem wBW (slice : ℝ → l5.{u})
    (s t : ℝ) (h : s = t) (x : (slice t).carrier) :
    HEq ((cBI slice s t h).symm x) x := by
  subst t
  rfl
theorem lJR (slice : ℝ → l5.{u})
    (tau : ℝ → ℝ) (t : ℝ) (h : tau t = t) (x : (slice (tau t)).carrier) :
    HEq ((identify slice tau t h).symm x) x :=
  wBW slice t (tau t) h.symm x
noncomputable def diffeomorph (slice : ℝ → l5.{u})
    {s s' t t' : ℝ} (hs : s = s') (ht : t = t')
    (f : Qx (𝓡 3) (𝓡 3) (slice s).carrier (slice t).carrier ∞) :
    Qx (𝓡 3) (𝓡 3) (slice s').carrier (slice t').carrier ∞ := by
  subst s'
  subst t'
  exact f
theorem cJw (slice : ℝ → l5.{u})
    {s s' t t' : ℝ} (hs : s = s') (ht : t = t')
    (f : Qx (𝓡 3) (𝓡 3) (slice s).carrier (slice t).carrier ∞)
    (x : (slice s).carrier) :
    diffeomorph slice hs ht f (cBI slice s s' hs x) =
      cBI slice t t' ht (f x) := by
  subst s'
  subst t'
  rfl
noncomputable def flow (slice : ℝ → l5.{u})
    {s t : ℝ} (h : s = t) {J : Set ℝ}
    (B : bY 3 (slice s).carrier J) : bY 3 (slice t).carrier J :=
  h ▸ B
theorem lJS (slice : ℝ → l5.{u})
    {s t : ℝ} (h : s = t) {J : Set ℝ} (B : bY 3 (slice s).carrier J) :
    HEq (flow slice h B) B := by
  subst t
  rfl
theorem eTl
    (slice : ℝ → l5.{u})
    (metric : ∀ t, RiemannianMetric 3 (slice t).carrier)
    {s s' t t' : ℝ} (hs : s = s') (ht : t = t') {J : Set ℝ}
    (B : bY 3 (slice s).carrier J) (r : ℝ)
    (f : Qx (𝓡 3) (𝓡 3) (slice s).carrier (slice t).carrier ∞)
    (h : ∀ x v w, (metric t).inner (f x)
      (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w) =
        (B.metric r).inner x v w) :
    ∀ x v w, (metric t').inner (diffeomorph slice hs ht f x)
      (mfderiv (𝓡 3) (𝓡 3) (diffeomorph slice hs ht f) x v)
      (mfderiv (𝓡 3) (𝓡 3) (diffeomorph slice hs ht f) x w) =
        ((flow slice hs B).metric r).inner x v w := by
  subst s'
  subst t'
  exact h
theorem wBX
    (slice : ℝ → l5.{u})
    (metric : ∀ t, RiemannianMetric 3 (slice t).carrier)
    (s t : ℝ) (h : s = t) (x : (slice s).carrier)
    (v w : Qb (𝓡 3) x) :
    (metric t).inner (cBI slice s t h x)
      (mfderiv (𝓡 3) (𝓡 3) (cBI slice s t h) x v)
      (mfderiv (𝓡 3) (𝓡 3) (cBI slice s t h) x w) =
        (metric s).inner x v w := by
  subst t
  change (metric s).inner x (mfderiv (𝓡 3) (𝓡 3) id x v)
    (mfderiv (𝓡 3) (𝓡 3) id x w) = _
  rw [mfderiv_id]
  rfl
theorem lJT (slice : ℝ → l5.{u})
    (metric : ∀ t, RiemannianMetric 3 (slice t).carrier)
    (tau : ℝ → ℝ) (t : ℝ) (h : tau t = t) (x : (slice t).carrier)
    (v w : Qb (𝓡 3) x) :
    (metric (tau t)).inner (identify slice tau t h x)
      (mfderiv (𝓡 3) (𝓡 3) (identify slice tau t h) x v)
      (mfderiv (𝓡 3) (𝓡 3) (identify slice tau t h) x w) =
        (metric t).inner x v w :=
  wBX slice metric t (tau t) h.symm x v w
end aIO
namespace amG
variable {g₀ : k5} {K : agd}
    {P : aEX} {slice : ℝ → l5.{u}}
    {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
noncomputable def bF9 (E : amG g₀ K P slice metric T)
    (tau : ℝ → ℝ) (aC3 : ∀ t ≤ T, tau t = t) :
    amG g₀ K P (fun t => slice (tau t)) (fun t => metric (tau t)) T := by
  have hm := aC3 E.kQ E.ag9.le
  have hT := aC3 T le_rfl
  refine {
    kQ := E.kQ
    ayz := E.ayz
    ag9 := E.ag9
    pnk_close := E.pnk_close
    aiO := aIO.flow slice hm.symm E.aiO
    abr := fun t => aIO.diffeomorph slice hm.symm
      (aC3 t.1 t.2.2.le).symm (E.abr t)
    clU := by
      intro x
      obtain ⟨y, rfl⟩ := (aIO.cBI slice E.kQ
        (tau E.kQ) hm.symm).surjective x
      exact (aIO.cJw slice hm.symm hm.symm
        (E.abr ⟨E.kQ, ⟨le_rfl, E.ag9⟩⟩) y).trans
          (congrArg (aIO.cBI slice E.kQ
            (tau E.kQ) hm.symm) (E.clU y))
    bhk := fun t => aIO.eTl slice metric
      hm.symm (aC3 t.1 t.2.2.le).symm E.aiO t.1
      (E.abr t) (E.bhk t)
    aBF := aIO.relabel (C := fun t => Set (slice t).carrier)
      hm.symm E.aBF
    aBF_eq := ?_
    aBF_open := ?_
    terminal := E.terminal
    aaA := aIO.dD3 slice hm.symm E.terminal
      E.aBF Set.univ E.aaA
    ani := E.ani
    aZZ := E.aZZ
    cm7 := ?_
    acu := aIO.relabel (C := fun t => Set (slice t).carrier)
      hm.symm E.acu
    bq8 := ?_
    bjp := ?_
    eTa := ?_
    at5 := aIO.relabel (C := fun t => Set (slice t).carrier)
      hT.symm E.at5
    eaR := ?_
    abT := aIO.region slice hm.symm hT.symm
      E.acu E.at5 E.abT
    bTJ := ?_
    w6 := E.w6
    caps := aIO.relabel
      (C := fun t => Fin E.w6 → cm6 g₀ (slice t) (metric t) (P.h T))
      hT.symm E.caps
    dTJ := ?_
    b13 := ?_
    bTK := ?_
    vP := E.vP
    dD0 := E.dD0
    eTb := E.eTb
    bTL := E.bTL
    chg := E.chg
    bm0 := ?_
    cJp := ?_
    cSM := ?_
    dD1 := ?_
    ah7 := E.ah7
    atJ := aIO.relabel
      (C := fun t => ∀ i, (E.ah7 i).output.carrier → (slice t).carrier)
      hT.symm E.atJ
    bJh := ?_
    cJq := ?_
    chj := ?_
    cSN := ?_
    b6F := ?_
    cJr := ?_
    aRp := E.aRp
    bF7 := E.bF7
    cm8 := ?_
    b14 := ?_ }
  all_goals
    try dsimp only [aIO.flow, aIO.diffeomorph,
      aIO.relabel, aIO.dD3, aIO.region] at *
    generalize hval : tau E.kQ = m at *
    clear hval
    subst m
    generalize hval : tau T = b at *
    clear hval
    subst b
  · exact E.aBF_eq
  · exact E.aBF_open
  · exact E.cm7
  · exact E.bq8
  · exact E.bjp
  · exact E.eTa
  · exact E.eaR
  · exact E.bTJ
  · exact E.dTJ
  · exact E.b13
  · exact E.bTK
  · exact E.bm0
  · exact E.cJp
  · exact E.cSM
  · exact E.dD1
  · exact E.bJh
  · exact E.cJq
  · exact E.chj
  · exact E.cSN
  · exact E.b6F
  · exact E.cJr
  · exact E.cm8
  · exact E.b14
variable (E : amG g₀ K P slice metric T)
    (tau : ℝ → ℝ) (aC3 : ∀ t ≤ T, tau t = t)
@[simp] theorem wBY : (E.bF9 tau aC3).kQ = E.kQ := rfl
@[simp] theorem wBZ :
    (E.bF9 tau aC3).aRp = E.aRp := rfl
@[simp] theorem ae7r :
    (E.bF9 tau aC3).terminal = E.terminal := rfl
@[simp] theorem ae7s :
    (E.bF9 tau aC3).ani = E.ani := rfl
@[simp] theorem ae7t :
    (E.bF9 tau aC3).aZZ = E.aZZ := rfl
@[simp] theorem ae7u :
    (E.bF9 tau aC3).w6 = E.w6 := rfl
@[simp] theorem ae7v : (E.bF9 tau aC3).vP = E.vP := rfl
@[simp] theorem ae7w :
    (E.bF9 tau aC3).ah7 = E.ah7 := rfl
theorem fUa (t : Set.Ico E.kQ T)
    (x : (slice E.kQ).carrier) :
    (E.bF9 tau aC3).abr t
      (aIO.identify slice tau E.kQ (aC3 E.kQ E.ag9.le) x) =
        aIO.identify slice tau t.1 (aC3 t.1 t.2.2.le) (E.abr t x) :=
  aIO.cJw slice (aC3 E.kQ E.ag9.le).symm
    (aC3 t.1 t.2.2.le).symm (E.abr t) x
theorem lJU :
    aIO.identify slice tau E.kQ (aC3 E.kQ E.ag9.le) ''
      E.acu = (E.bF9 tau aC3).acu :=
  aIO.gEi slice (aC3 E.kQ E.ag9.le).symm E.acu
theorem wB0 :
    aIO.identify slice tau T (aC3 T le_rfl) ''
      E.at5 = (E.bF9 tau aC3).at5 :=
  aIO.gEi slice (aC3 T le_rfl).symm E.at5
theorem wB1 (x : (slice E.kQ).carrier) :
    (E.bF9 tau aC3).aaA.map
      (aIO.identify slice tau E.kQ (aC3 E.kQ E.ag9.le) x) =
        E.aaA.map x :=
  aIO.jNb slice (aC3 E.kQ E.ag9.le).symm
    E.terminal E.aBF Set.univ E.aaA x
theorem wB2 (x : E.terminal.carrier) :
    (E.bF9 tau aC3).aaA.inverse x =
      aIO.identify slice tau E.kQ (aC3 E.kQ E.ag9.le)
        (E.aaA.inverse x) :=
  aIO.wBU slice (aC3 E.kQ E.ag9.le).symm
    E.terminal E.aBF Set.univ E.aaA x
theorem wB3 (x : (slice E.kQ).carrier) :
    (E.bF9 tau aC3).abT.map
      (aIO.identify slice tau E.kQ (aC3 E.kQ E.ag9.le) x) =
        aIO.identify slice tau T (aC3 T le_rfl) (E.abT.map x) :=
  aIO.jNc slice (aC3 E.kQ E.ag9.le).symm
    (aC3 T le_rfl).symm E.acu E.at5 E.abT x
end amG
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M51
variable {A B : l5.{u}}
theorem pnT
    (gT : RiemannianMetric 3 B.carrier)
    (f : Qx (𝓡 3) (𝓡 3) A.carrier B.carrier ∞)
    (q : A.carrier) (a b : Fin 3)
    {p : Qa ℝ (Fin 3)} (hp : p ∈ (extChartAt (𝓡 3) q).target) :
    bmZ (gT.atF f f.isLocalDiffeomorph)
      q a b p =
    bd6 gT (fun z => f ((extChartAt (𝓡 3) q).symm z)) a b p := by
  have hc := (contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds hp)
  have hcomp := mfderiv_comp p (f.mdifferentiable (by simp) _)
    (hc.mdifferentiableAt (by simp))
  simp only [bmZ, ea7,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    RiemannianMetric.eod, bd6]
  rw [show (fun z => f ((extChartAt (𝓡 3) q).symm z)) =
    f ∘ (extChartAt (𝓡 3) q).symm from rfl, hcomp]
  rfl
theorem wEG
    (gT : RiemannianMetric 3 B.carrier)
    (f : Qx (𝓡 3) (𝓡 3) A.carrier B.carrier ∞)
    (q : A.carrier) (a b : Fin 3) (k : ℕ)
    {p : Qa ℝ (Fin 3)} (hp : p ∈ (extChartAt (𝓡 3) q).target) :
    iteratedFDeriv ℝ k
      (bmZ (gT.atF f f.isLocalDiffeomorph)
        q a b) p =
    iteratedFDeriv ℝ k
      (bd6 gT (fun z => f ((extChartAt (𝓡 3) q).symm z)) a b) p := by
  have heq : bmZ
      (gT.atF f f.isLocalDiffeomorph) q a b =ᶠ[𝓝 p]
      bd6 gT (fun z => f ((extChartAt (𝓡 3) q).symm z)) a b := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds hp] with z hz
    exact pnT gT f q a b hz
  exact heq.iteratedFDeriv ℝ k |>.eq_of_nhds
theorem wD9
    (g : ℝ → RiemannianMetric 3 A.carrier)
    (gT : RiemannianMetric 3 B.carrier)
    (f : Qx (𝓡 3) (𝓡 3) A.carrier B.carrier ∞)
    {U : Set A.carrier} {T : ℝ}
    (hlim : a6T A B g gT f U T) :
    a6T A A g
      (gT.atF f f.isLocalDiffeomorph) id U T := by
  intro q hq K hK htarget hU k a b eta jh
  obtain ⟨d, hd, hbound⟩ := hlim q hq K hK htarget hU k a b eta jh
  refine ⟨d, hd, fun t ht hT p hp => ?_⟩
  have nQ := wEG gT f q a b k (htarget hp)
  have hcoeff : bd6
      (gT.atF f f.isLocalDiffeomorph)
      (fun z => id ((extChartAt (𝓡 3) q).symm z)) a b =
      bmZ
        (gT.atF f f.isLocalDiffeomorph) q a b := rfl
  rw [hcoeff, nQ]
  exact hbound t ht hT p hp
end PoincareMT.M51
end
section
open scoped Manifold ContDiff
universe u
namespace PoincareMT.dpG
variable (F : kW.{u}) {a H : ℝ} (haH : a < H)
    (hI : Set.Ico a H ⊆ F.vO)
    (hS : Disjoint F.lG (Set.Ioo a H))
noncomputable def cuJ (b : ℝ) (hab : a < b) (hbH : b < H) :
    az4 F.slice F.metric a b :=
  F.am3 a b hab
    (fun _ ht => hI ⟨ht.1, ht.2.trans_lt hbH⟩)
    (hS.mono_right (show Set.Ioc a b ⊆ Set.Ioo a H from
      fun _ ht => ⟨ht.1, ht.2.trans_lt hbH⟩))
include hI hS
theorem pnS (b : ℝ) (hab : a < b) (hbH : b < H)
    (x : (F.slice a).carrier) :
    ((cuJ F hI hS b hab hbH).identify ⟨a, le_rfl, hab.le⟩).symm x = x := by
  have h := ((cuJ F hI hS b hab hbH).identify
    ⟨a, le_rfl, hab.le⟩).symm_apply_apply x
  rw [(cuJ F hI hS b hab hbH).bqI] at h
  exact h
theorem pnc (b c : ℝ) (hab : a < b) (hbH : b < H)
    (hac : a < c) (hcH : c < H) (t : ℝ) (htb : t ∈ Set.Icc a b)
    (htc : t ∈ Set.Icc a c) :
    ⇑((cuJ F hI hS b hab hbH).identify ⟨t, htb⟩) =
      (cuJ F hI hS c hac hcH).identify ⟨t, htc⟩ := by
  funext x
  have h := F.clT a b a c hab
    (fun _ ht => hI ⟨ht.1, ht.2.trans_lt hbH⟩)
    (hS.mono_right (show Set.Ioc a b ⊆ Set.Ioo a H from
      fun _ ht => ⟨ht.1, ht.2.trans_lt hbH⟩)) hac
    (fun _ ht => hI ⟨ht.1, ht.2.trans_lt hcH⟩)
    (hS.mono_right (show Set.Ioc a c ⊆ Set.Ioo a H from
      fun _ ht => ⟨ht.1, ht.2.trans_lt hcH⟩)) a t
    ⟨le_rfl, hab.le⟩ htb ⟨le_rfl, hac.le⟩ htc x
  change (cuJ F hI hS b hab hbH).transport ⟨a, le_rfl, hab.le⟩ ⟨t, htb⟩ x =
    (cuJ F hI hS c hac hcH).transport ⟨a, le_rfl, hac.le⟩ ⟨t, htc⟩ x at h
  simpa only [az4.transport,
    pnS F hI hS b hab hbH x,
    pnS F hI hS c hac hcH x] using h
theorem wCo (b c : ℝ) (hab : a < b) (hbH : b < H)
    (hac : a < c) (hcH : c < H) (t : ℝ) (htb : t ∈ Set.Icc a b)
    (htc : t ∈ Set.Icc a c) :
    (cuJ F hI hS b hab hbH).flow.metric t =
      (cuJ F hI hS c hac hcH).flow.metric t := by
  have he := pnc F hI hS b c hab hbH hac hcH t htb htc
  have hinner : ∀ x v w,
      ((cuJ F hI hS b hab hbH).flow.metric t).inner x v w =
        ((cuJ F hI hS c hac hcH).flow.metric t).inner x v w := by
    intro x v w
    rw [← (cuJ F hI hS b hab hbH).amg ⟨t, htb⟩,
      ← (cuJ F hI hS c hac hcH).amg ⟨t, htc⟩, he]
  cases h₁ : (cuJ F hI hS b hab hbH).flow.metric t
  cases h₂ : (cuJ F hI hS c hac hcH).flow.metric t
  rw [h₁, h₂] at hinner
  simp only [Bundle.ContMDiffRiemannianMetric.mk.injEq]
  funext x
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  exact hinner x v w
end PoincareMT.dpG
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rJ
variable {F : kW.{u}} {C C' : l5.{u}}
  {a q : ℝ} {J : Set ℝ} {U : Set C.carrier}
  (d : rJ F C a q J U)
  (f : Qx (𝓡 3) (𝓡 3) C'.carrier C.carrier ∞)
noncomputable def dU8 : rJ F C' a q J (f ⁻¹' U) := by
  have hmaps : MapsTo f (f ⁻¹' U) U := fun _ hx => hx
  have himage (s : ℝ) (hs : s ∈ J) :
      (d.forward s hs ∘ f) '' (f ⁻¹' U) ⊆ d.forward s hs '' U := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨f x, hx, rfl⟩
  refine {
    iO := d.iO
    aJd := d.aJd
    afN := d.afN
    forward := fun s hs => d.forward s hs ∘ f
    inverse := fun s hs => f.symm ∘ d.inverse s hs
    aa6 := fun s hs => (d.aa6 s hs).comp f.contMDiff.contMDiffOn hmaps
    yF := fun s hs =>
      f.symm.contMDiff.comp_contMDiffOn ((d.yF s hs).mono (himage s hs))
    tA := ?_
    z7 := ?_
    aNd := ?_
    bcA := ?_
    aVR := ?_
    aY5 := ?_ }
  · intro s hs x hx
    dsimp only [Function.comp_apply]
    rw [d.tA s hs hx, f.symm_apply_apply]
  · intro s hs y hy
    rcases hy with ⟨x, hx, rfl⟩
    dsimp only [Function.comp_apply]
    rw [d.tA s hs hx, f.apply_symm_apply]
  · intro l r hlr hJ hfree s hs t ht hs' ht' x hx
    exact d.aNd l r hlr hJ hfree s hs t ht hs' ht' (f x) hx
  · intro s hs hT _ aXo
    exact (himage s hs).trans (d.bcA s hs hT aXo)
  · intro s hs hT _ t ht ht' x hx
    exact d.aVR s hs hT t ht ht' (f x) hx
  · intro s hs hT _ t ht ht' x hx
    exact d.aY5 s hs hT t ht ht' (f x) hx
theorem iy5 (hU : IsOpen U) (s : ℝ) (hs : s ∈ J)
    (x : C'.carrier) (hx : f x ∈ U) (v w : Qb (𝓡 3) x) :
    (d.dU8 f).abL s hs x v w =
      d.abL s hs (f x)
        (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w) := by
  have hd := ((d.aa6 s hs).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt
    (by simp)
  have hf := f.contMDiff.mdifferentiable (by simp) x
  dsimp only [abL, dU8]
  rw [mfderiv_comp x hd hf]
  rfl
end PoincareMT.rJ
namespace PoincareMT.rJ
variable {F : kW.{u}} {C : l5.{u}}
  {a q : ℝ} {J : Set ℝ} {U V : Set C.carrier}
noncomputable def restrictSource (d : rJ F C a q J U) (hVU : V ⊆ U) :
    rJ F C a q J V where
  iO := d.iO
  aJd := d.aJd
  afN := d.afN
  forward := d.forward
  inverse := d.inverse
  aa6 := fun s hs => (d.aa6 s hs).mono hVU
  yF := fun s hs => (d.yF s hs).mono (image_mono hVU)
  tA := fun s hs => (d.tA s hs).mono hVU
  z7 := fun s hs => (d.z7 s hs).mono (image_mono hVU)
  aNd := fun l r hlr hJ hfree s hs t ht hs' ht' x hx =>
    d.aNd l r hlr hJ hfree s hs t ht hs' ht' x (hVU hx)
  bcA := fun s hs hT _ aXo =>
    (image_mono hVU).trans (d.bcA s hs hT aXo)
  aVR := fun s hs hT _ t ht ht' x hx =>
    d.aVR s hs hT t ht ht' x (hVU hx)
  aY5 := fun s hs hT _ t ht ht' x hx =>
    d.aY5 s hs hT t ht ht' x (hVU hx)
end PoincareMT.rJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
structure eyn (gamma : ℝ → G.Point) (T b c : ℝ)
    (j : G.jN.index)
    (lift : G.Point → (G.oZ.interval (G.jN.interval j)).Point ×
      G.jN.wA j) (U : Set G.Point) where
  cutoff : ℝ → ℝ
  pYY : Qv ℝ ∞ cutoff
  pY0 : cutoff c = 1
  parameters : Set (Qa ℝ (Fin n))
  cgK : IsOpen parameters
  zero_mem : 0 ∈ parameters
  family : ℝ × Qa ℝ (Fin n) → G.Point
  smooth : Qi ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, Qa ℝ (Fin n))))
    (gI n) ∞ family (Icc 0 b ×ˢ parameters)
  clock : ∀ s ∈ Icc 0 b, ∀ v ∈ parameters,
    G.e9.rW (family (s, v)) = T - s ^ 2
  initial : ∀ v ∈ parameters, family (0, v) = gamma 0
  recovery : ∀ s ∈ Icc 0 b, family (s, 0) = gamma s
  target : ∀ s ∈ Icc 0 b, gamma s ∈ U → cutoff s ≠ 0 → ∀ q ∈ U,
    G.e9.rW q = T - s ^ 2 →
    family (s, (cutoff s)⁻¹ • ((lift q).2.val - (lift (gamma s)).2.val)) = q
theorem ykd {T b c : ℝ}
    (gamma : ℝ → G.Point) (hc : c ∈ Ioc 0 b)
    (kN : Qi (𝓘(ℝ, ℝ)) (gI n) ∞ gamma (Icc 0 b))
    (lB : ∀ s ∈ Icc 0 b, G.e9.rW (gamma s) = T - s ^ 2)
    (j : G.jN.index)
    (lift : G.Point → (G.oZ.interval (G.jN.interval j)).Point ×
      G.jN.wA j) {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qi (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder j).tol9 (lift q) = q)
    (jYz : ∀ q ∈ U, (lift q).1.val = G.e9.rW q)
    (hcenter : gamma c ∈ U) :
    Nonempty (eyn gamma T b c j lift U) := by
  have hcC : c ∈ Icc 0 b := ⟨hc.1.le, hc.2⟩
  obtain ⟨O, hO, hcO, hOU⟩ := mem_nhdsWithin.mp
    ((kN c hcC).continuousWithinAt.preimage_mem_nhdsWithin (hU.mem_nhds hcenter))
  obtain ⟨oF, hsupport, _, alb, _, cyv⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
      ((hO.inter isOpen_Ioi).mem_nhds ⟨hcO, hc.1⟩)
  let f : ℝ × Qa ℝ (Fin n) → G.Point := fun z => gamma z.1
  have hf : Qi ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, Qa ℝ (Fin n))))
      (gI n) ∞ f (Icc 0 b ×ˢ (univ : Set (Qa ℝ (Fin n)))) :=
    kN.comp contMDiff_fst.contMDiffOn (fun _ hz => hz.1)
  have hsrc : ∀ z ∈ Icc 0 b ×ˢ (univ : Set (Qa ℝ (Fin n))),
      z.1 ∈ tsupport oF → f z ∈ U := by
    intro z hz hs
    exact hOU ⟨(hsupport hs).1, hz.1⟩
  obtain ⟨N, hN, hzero, _, hshift⟩ := k6.oZw
    f j lift oF id isCompact_Icc isOpen_univ hf.continuousOn hlift.continuousOn
    alb.continuous continuousOn_id hsrc (mem_univ (0 : Qa ℝ (Fin n))) rfl
  let F := k6.dbO f j lift oF id
  have eQS : ∀ z ∈ Icc 0 b ×ˢ N, z.1 ∈ tsupport oF → f z ∈ U :=
    fun z hz hs => hsrc z ⟨hz.1, mem_univ _⟩ hs
  refine ⟨{
    cutoff := oF
    pYY := alb
    pY0 := cyv
    parameters := N
    cgK := hN
    zero_mem := hzero
    family := F
    smooth := k6.oZx f j lift oF id
      (hf.mono (fun _ hz => ⟨hz.1, mem_univ _⟩)) hU hlift hright alb
      contDiffOn_id eQS hshift
    clock := ?_
    initial := ?_
    recovery := ?_
    target := ?_ }⟩
  · intro s hs v hv
    exact (k6.oZy f j lift oF id
      (fun ht => hright _ (eQS (s, v) ⟨hs, hv⟩ ht))).trans (lB s hs)
  · intro v _
    exact k6.gz8 f j lift oF id
      (fun hs => (lt_irrefl (0 : ℝ)) (hsupport hs).2)
  · intro s hs
    by_cases ht : s ∈ tsupport oF
    · exact k6.oZz f j lift oF id
        (hright _ (eQS (s, 0) ⟨hs, hzero⟩ ht)) rfl
    · exact k6.gz8 f j lift oF id ht
  · intro s hs hgs eIt q hq hqt
    have pY4 : (lift (gamma s)).2.val +
        oF s • ((oF s)⁻¹ • ((lift q).2.val - (lift (gamma s)).2.val)) = (lift q).2.val := by
      rw [smul_smul, mul_inv_cancel₀ eIt, one_smul, add_comm, sub_add_cancel]
    have ykh : (G.jN.wA j).bCZ (lift (gamma s)).2
        (oF s • ((oF s)⁻¹ • ((lift q).2.val - (lift (gamma s)).2.val))) = (lift q).2 := by
      have hm : (lift (gamma s)).2.val +
          oF s • ((oF s)⁻¹ • ((lift q).2.val - (lift (gamma s)).2.val)) ∈
          G.jN.wA j := by
        rw [pY4]
        exact (lift q).2.property
      apply Subtype.ext
      rw [(G.jN.wA j).dCm hm, pY4]
    have ht : (lift (gamma s)).1 = (lift q).1 := by
      apply Subtype.ext
      rw [jYz _ hgs, jYz _ hq, lB s hs, hqt]
    change k6.dbO f j lift oF id _ = q
    rw [k6.gAm f j lift oF id (hright _ hgs)]
    change (G.jN.cylinder j).tol9 ((lift (gamma s)).1,
      (G.jN.wA j).bCZ (lift (gamma s)).2 _) = q
    dsimp only [id_eq, Prod.fst, Prod.snd]
    rw [ykh, ht]
    exact hright q hq
end PoincareMT.Proofs.wI
end
section
open Set Filter Asymptotics
open scoped ContDiff Topology
namespace PoincareMT.M45
variable {ι E F G H : Type*} [Qk E] [Qw ℝ E]
  [Qk F] [Qw ℝ F]
  [Qk G] [Qw ℝ G]
  [Qk H] [Qw ℝ H]
def aSW (f : ι → E → F) (x : ι → E) (l : Filter ι) : Prop :=
  ∀ m : ℕ, Tendsto (fun i => iteratedFDeriv ℝ m (f i) (x i)) l (𝓝 0)
theorem yq1 (q : FormalMultilinearSeries ℝ E F) (m : ℕ) :
    (0 : FormalMultilinearSeries ℝ F G).taylorComp q m = 0 := by
  classical
  unfold FormalMultilinearSeries.taylorComp
  apply Finset.sum_eq_zero
  intro c _
  ext v
  simp [FormalMultilinearSeries.compAlongOrderedFinpartition]
namespace aSW
variable {l : Filter ι} {x : ι → E}
theorem comp {f : ι → E → F} {g : ι → F → G}
    (hg : aSW g (fun i => f i (x i)) l)
    (hf : ∀ m, blq m f x l)
    (hfs : ∀ i, Qu ℝ ∞ (f i) (x i))
    (hgs : ∀ i, Qu ℝ ∞ (g i) (f i (x i))) :
    aSW (fun i => g i ∘ f i) x l := by
  intro m
  let p := fun i => ftaylorSeries ℝ (g i) (f i (x i))
  let q := fun i => ftaylorSeries ℝ (f i) (x i)
  have hp (k : ℕ) : (fun i => p i k) =o[l] (fun _ : ι => (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr (hg k)
  have h := FormalMultilinearSeries.taylorComp_sub_taylorComp_isLittleO
    (p₁ := p) (p₂ := fun _ => (0 : FormalMultilinearSeries ℝ F G)) (q₁ := q) (q₂ := q)
    (f := fun _ : ι => (1 : ℝ))
    (fun k _ => (hg k).norm.isBoundedUnder_le)
    (fun k _ => by
      change (fun i => p i k - (0 : F [×k]→L[ℝ] G)) =o[l] (fun _ : ι => (1 : ℝ))
      simpa only [sub_zero] using hp k)
    (fun k hk => hf m k hk) (fun k hk => hf m k hk)
    (fun k _ => by simp only [sub_self]; exact isLittleO_zero _ _)
  have ht := (isLittleO_one_iff ℝ).mp h
  simpa only [yq1, sub_zero, p, q,
    iteratedFDeriv_comp (hgs _) (hfs _) (by exact_mod_cast le_top)] using ht
end aSW
theorem yq2
    (B : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G} {x : E}
    (hf : Qu ℝ ∞ f x) (hg : Qu ℝ ∞ g x) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y => B (f y) (g y)) x‖ ≤
      ‖B‖ * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j f x‖ * ‖iteratedFDeriv ℝ (m - j) g x‖ := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := (m : ℕ∞ω)) (by exact_mod_cast le_top) (by simp)
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn (m := (m : ℕ∞ω)) (by exact_mod_cast le_top) (by simp)
  obtain ⟨v, hv, hvo, hxv⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear
    (hfs.mono (fun _ hy => (hv hy).1)) (hgt.mono (fun _ hy => (hv hy).2))
    hvo.uniqueDiffOn hxv (le_refl (m : ℕ∞ω))
  simpa only [iteratedFDerivWithin_of_isOpen _ hvo hxv] using h
namespace aSW
theorem bilinear {l : Filter ι} {x : ι → E} {f : ι → E → F} {g : ι → E → G}
    (hf : aSW f x l) (hg : ∀ m, blq m g x l)
    (hfs : ∀ i, Qu ℝ ∞ (f i) (x i))
    (hgs : ∀ i, Qu ℝ ∞ (g i) (x i)) (B : F →L[ℝ] G →L[ℝ] H) :
    aSW (fun i y => B (f i y) (g i y)) x l := by
  intro m
  have hterm (j : ℕ) : Tendsto (fun i => (m.choose j : ℝ) *
      ‖iteratedFDeriv ℝ j (f i) (x i)‖ * ‖iteratedFDeriv ℝ (m - j) (g i) (x i)‖) l (𝓝 0) := by
    have hf0 : Tendsto (fun i => ‖iteratedFDeriv ℝ j (f i) (x i)‖) l (𝓝 0) := by
      simpa only [norm_zero] using (hf j).norm
    have hb : l.IsBoundedUnder (· ≤ ·)
        (fun i => ‖‖iteratedFDeriv ℝ (m - j) (g i) (x i)‖‖) := by
      simpa only [norm_norm] using hg m (m - j) (Nat.sub_le _ _)
    have hm := hf0.zero_mul_isBoundedUnder_le hb
    simpa only [mul_zero, mul_assoc] using hm.const_mul (m.choose j : ℝ)
  have hsum := (tendsto_finsetSum (s := Finset.range (m + 1))
    (fun j _ => hterm j)).const_mul ‖B‖
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun i => yq2 B (hfs i) (hgs i) m)
  simpa only [Finset.sum_const_zero, mul_zero] using hsum
end aSW
end PoincareMT.M45
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.M45
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem iu5
    {M : Type*} [Qc M] [Qd E M] [Qf (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) {f : E → M} {U : Set E}
    (hU : IsOpen U) (hzero : (0 : E) ∈ U)
    (hf : Qi (𝓡 3) (𝓡 3) ∞ f U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible) :
    ∃ (gE : RiemannianMetric 3 E) (_DE : aO gE) (W : Set E),
      IsOpen W ∧ (0 : E) ∈ W ∧ W ⊆ U ∧
      ∀ y ∈ W, gE.jd y = g.c7 f y := by
  apply RiemannianMetric.aIZ hU hzero (g.c7 f)
  · exact fun y hy => (g.aii
      (hf.contMDiffAt (hU.mem_nhds hy))).contDiffWithinAt
  · exact fun y _ v w => g.symm (f y) _ _
  · intro y hy v hv
    apply g.pos (f y)
    intro hz
    apply hv
    apply (hinv y hy).injective
    rw [map_zero]
    exact hz
end PoincareMT.M45
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.bm4
variable {atlas : a4w} {g₀ : k5}
  {F : anL g₀} {t epsilon C : ℝ} {x : cZ}
theorem ypL
    (N : bm4 atlas F t epsilon C x) :
    aog (F.metric t) N.carrier <
      ENNReal.ofReal ((C + 1) *
        aem (F.metric t) (F.connection t) N.carrier ^ (-1 / 2 : ℝ)) := by
  have hp := Real.rpow_pos_of_pos N.mar (-1 / 2 : ℝ)
  have hdiam : aog (F.metric t) N.carrier ≤
      ENNReal.ofReal (C *
        aem (F.metric t) (F.connection t) N.carrier ^ (-1 / 2 : ℝ)) := by
    apply sSup_le
    rintro _ ⟨⟨y, z⟩, rfl⟩
    exact (N.esQ y.1 y.2 z.1 z.2).le
  apply hdiam.trans_lt
  apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by linarith [N.an2]) hp)).2
  nlinarith
theorem ypM (N : bm4 atlas F t epsilon C x) :
    ∃ bound : ℝ, bound < C + 1 ∧ ∀ y ∈ N.carrier, ∀ z ∈ N.carrier,
      (F.connection t).aF z ≤ bound * (F.connection t).aF y := by
  exact ⟨C, by linarith, fun y hy z hz => (N.aKj y hy z hz).le⟩
theorem ypN (N : bm4 atlas F t epsilon C x) :
    m7 (F.metric t) N.carrier < ENNReal.ofReal (C + 1) *
      ENNReal.ofReal
        (aem (F.metric t) (F.connection t) N.carrier ^ (-3 / 2 : ℝ)) := by
  rw [← ENNReal.ofReal_mul (by linarith [N.an2] : 0 ≤ C + 1)]
  exact N.aUB.trans_le (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1)
      (Real.rpow_nonneg N.mar.le _)))
theorem ypJ (N : bm4 atlas F t epsilon C x) :
    ∃ radius : cZ → ℝ,
      (∀ y ∈ interior N.vQ, 0 < radius y) ∧
      (∀ y ∈ interior N.vQ,
        aem (F.metric t) (F.connection t)
          ((F.metric t).ball y (radius y)) = (radius y)⁻¹ ^ 2) ∧
      (∀ y ∈ interior N.vQ,
        closure ((F.metric t).ball y (radius y)) ⊆ N.carrier) ∧
      (∀ y ∈ interior N.vQ,
        Qt (closure ((F.metric t).ball y (radius y)))) ∧
      ∃ bound : ℝ, (C + 1)⁻¹ < bound ∧
        ∀ y ∈ interior N.vQ,
          ENNReal.ofReal (bound * radius y ^ 3) ≤
            m7 (F.metric t) ((F.metric t).ball y (radius y)) := by
  classical
  let radius : cZ → ℝ := fun y =>
    if hy : y ∈ interior N.vQ then (N.iqe y hy).choose else 1
  have hspec (y : cZ) (hy : y ∈ interior N.vQ) :
      0 < radius y ∧
      aem (F.metric t) (F.connection t)
        ((F.metric t).ball y (radius y)) = (radius y)⁻¹ ^ 2 ∧
      closure ((F.metric t).ball y (radius y)) ⊆ N.carrier ∧
      Qt (closure ((F.metric t).ball y (radius y))) ∧
      ENNReal.ofReal (C⁻¹ * radius y ^ 3) <
        m7 (F.metric t) ((F.metric t).ball y (radius y)) := by
    simpa only [radius, dif_pos hy] using (N.iqe y hy).choose_spec
  refine ⟨radius, fun y hy => (hspec y hy).1, fun y hy => (hspec y hy).2.1,
    fun y hy => (hspec y hy).2.2.1, fun y hy => (hspec y hy).2.2.2.1,
    C⁻¹, ?_, fun y hy => (hspec y hy).2.2.2.2.le⟩
  exact (inv_lt_inv₀ (by linarith [N.an2]) N.an2).2 (by linarith)
theorem ypO (N : bm4 atlas F t epsilon C x) :
    ∃ bound : ℝ, bound < C + 1 ∧ ∀ y ∈ N.carrier,
      aje (F.metric t) (F.connection t) y ≤
        bound * (F.connection t).aF y ^ (3 / 2 : ℝ) := by
  exact ⟨C, by linarith, fun y hy => (N.aND y hy).le⟩
theorem ypP (N : bm4 atlas F t epsilon C x) :
    ∃ bound : ℝ, bound < C + 1 ∧ ∀ y ∈ N.carrier,
      |(F.connection t).laplacian (F.connection t).aF y +
        2 * (F.connection t).z6 y| ≤
          bound * (F.connection t).aF y ^ 2 := by
  exact ⟨C, by linarith, fun y hy => (N.jNC y hy).le⟩
end PoincareMT.bm4
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff BigOperators
universe u
namespace PoincareMT.adY
local notation "C" => n6
theorem xj9 (epsilon : ℝ) (hepsilon : 0 ≤ epsilon)
    (B : C →L[ℝ] C →L[ℝ] ℝ)
    (hB : ∀ i j, |B (oK i) (oK j) -
      Matrix.diagonal ![(2 : ℝ), 2, 1] i j| ≤ 2 * epsilon) (v : C) :
    |B v v - (2 * (v.1 0 ^ 2 + v.1 1 ^ 2) + v.2 ^ 2)| ≤
      6 * epsilon * (2 * (v.1 0 ^ 2 + v.1 1 ^ 2) + v.2 ^ 2) := by
  have h := pDV epsilon hepsilon
    (fun i j => B (oK i) (oK j) -
      Matrix.diagonal ![(2 : ℝ), 2, 1] i j) hB (c2L v)
  have heq : (∑ i : Fin 3, ∑ j : Fin 3, c2L v i * c2L v j *
      (B (oK i) (oK j) -
        Matrix.diagonal ![(2 : ℝ), 2, 1] i j)) =
      B v v - (2 * (v.1 0 ^ 2 + v.1 1 ^ 2) + v.2 ^ 2) := by
    rw [pDU]
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    simp [Fin.sum_univ_three, c2L, Matrix.diagonal]
    ring
  rw [heq] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 6 * epsilon)
  rw [Fin.sum_univ_three]
  change (v.1 0) ^ 2 + (v.1 1) ^ 2 + v.2 ^ 2 ≤
    2 * ((v.1 0) ^ 2 + (v.1 1) ^ 2) + v.2 ^ 2
  nlinarith [sq_nonneg (v.1 0), sq_nonneg (v.1 1)]
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem xj3 (N : d9 g) (z : e8)
    (hz : z.2 ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (v : C) :
    N.connection.aF N.center * oP g N.cO z v v ≤
      (1 + 6 * N.epsilon) * (ada 0) z v v := by
  have hcoeff (i j : Fin 3) :
      |byE N z (oK i) (oK j) -
        Matrix.diagonal ![(2 : ℝ), 2, 1] i j| ≤ 2 * N.epsilon := by
    have h := lTV N.epsilon_pos N.aj0.close z hz i j
    rw [pDS, fWh] at h
    exact h
  have h := (abs_le.mp
    (xj9 N.epsilon N.epsilon_pos.le (byE N z) hcoeff v)).2
  rw [iqN] at h
  rw [pDT]
  nlinarith
end PoincareMT.adY
end
section
namespace PoincareMT.adY
theorem pBZ {q s : ℝ} (hq : 0 < q) (hs : 0 < s) :
    (q ^ 2 / s ^ 4) * Real.exp (-q / s) ≤ 24 / q ^ 2 := by
  have hexp := Real.pow_div_factorial_le_exp (q / s) (le_of_lt (div_pos hq hs)) 4
  norm_num at hexp
  have hinv := one_div_le_one_div_of_le
    (by positivity : 0 < (q / s) ^ 4 / 24) hexp
  calc
    (q ^ 2 / s ^ 4) * Real.exp (-q / s) =
        (q ^ 2 / s ^ 4) * (1 / Real.exp (q / s)) := by
      rw [neg_div, Real.exp_neg, one_div]
    _ ≤ (q ^ 2 / s ^ 4) * (1 / ((q / s) ^ 4 / 24)) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 24 / q ^ 2 := by field_simp
theorem xhg {q s : ℝ} (hq : 100 < q) (hs : 0 < s) :
    (q ^ 2 / s ^ 4) * Real.exp (-q / s) < 1 / 100 := by
  have hq0 : 0 < q := by linarith
  refine (pBZ hq0 hs).trans_lt ?_
  apply (div_lt_iff₀ (sq_pos_of_pos hq0)).2
  nlinarith [sq_nonneg (q - 100)]
theorem xg8 (g₀ : k5) (K : agd)
    (hq : 100 < K.q)
    (hA : 100 * (4 + g₀.s9.radius) ^ 2 < K.q) :
    gGM g₀ K := by
  refine ⟨hA, ?_⟩
  intro s hs _
  exact xhg hq hs
theorem iuB (g₀ : k5) {upper : ℝ}
    (j4 : 0 < upper) :
    ∃ delta : ℝ, 0 < delta ∧ delta < 1 / 200 ∧ delta ≤ upper ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ delta →
        4 + g₀.s9.radius < epsilon⁻¹ := by
  let A := 4 + g₀.s9.radius
  have hA : 0 < A + 1 := by
    dsimp [A]
    linarith [g₀.s9.radius_pos]
  refine ⟨min upper (min (1 / 400) (1 / (A + 1))), ?_, ?_, ?_, ?_⟩
  · exact lt_min j4 (lt_min (by norm_num) (one_div_pos.mpr hA))
  · exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  · exact min_le_left _ _
  · intro epsilon hepsilon hle
    have hbound : epsilon ≤ 1 / (A + 1) :=
      hle.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hinv := one_div_le_one_div_of_le hepsilon hbound
    simp only [one_div, inv_inv] at hinv
    change A < epsilon⁻¹
    linarith
end PoincareMT.adY
end
section
open scoped ContDiff
namespace PoincareMT.adY
noncomputable def aEe (g₀ : k5) (r : ℝ) : ℝ :=
  Real.sqrt (ai8 g₀ r)
theorem bDh (g₀ : k5) (r : ℝ) :
    0 < aEe g₀ r := Real.sqrt_pos.mpr (az8 g₀ r)
theorem ewQ (g₀ : k5) :
    Qv ℝ ∞ (aEe g₀) :=
  (b2l g₀).sqrt fun r => (az8 g₀ r).ne'
noncomputable def acJ (g₀ : k5) (r : ℝ) : ℝ :=
  ∫ t in 0..r, aEe g₀ t
theorem aXq (g₀ : k5) :
    acJ g₀ 0 = 0 := intervalIntegral.integral_same
theorem bGj (g₀ : k5) (r : ℝ) :
    Qj (acJ g₀) (aEe g₀ r) r := by
  have hc := (ewQ g₀).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 r)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
theorem pCM (g₀ : k5) :
    deriv (acJ g₀) = aEe g₀ :=
  funext fun r => (bGj g₀ r).deriv
theorem bGb (g₀ : k5) :
    Qv ℝ ∞ (acJ g₀) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun r => (bGj g₀ r).differentiableAt, ?_⟩
  rw [pCM]
  exact ewQ g₀
theorem aRr (g₀ : k5) :
    StrictMono (acJ g₀) :=
  strictMono_of_hasDerivAt_pos (bGj g₀) (bDh g₀)
theorem eTG (g₀ : k5) {r : ℝ} (hr : 0 < r) :
    0 < acJ g₀ r := by
  simpa only [aXq] using aRr g₀ hr
noncomputable def bf5 (g₀ : k5) (r : ℝ) : ℝ :=
  r * Real.sqrt (anU g₀ r)
theorem fWP (g₀ : k5) :
    Qv ℝ ∞ (bf5 g₀) :=
  contDiff_id.mul ((ddm g₀).sqrt
    fun r => (brm g₀ r).ne')
theorem eUG (g₀ : k5) {r : ℝ} (hr : 0 < r) :
    0 < bf5 g₀ r :=
  mul_pos hr (Real.sqrt_pos.mpr (brm g₀ r))
end PoincareMT.adY
end
section
open scoped RealInnerProductSpace
namespace PoincareMT.adY
noncomputable def fmK (L : cZ ≃ₗᵢ[ℝ] cZ)
    (hdet : LinearMap.det L.toLinearMap = 1) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨L.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨
      L.toMatrix_mem_unitaryGroup _ _, by
        rw [LinearMap.det_toMatrix]
        exact hdet⟩⟩
theorem xi7 (L : cZ ≃ₗᵢ[ℝ] cZ)
    (hdet : LinearMap.det L.toLinearMap = 1) (v : cZ) :
    aav (fmK L hdet) v = L v := by
  rw [pDu, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  change Matrix.toLin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearMap) v = L v
  rw [Matrix.toLin_toMatrix]
  rfl
theorem lU1 (u : cZ) (hu : ‖u‖ = 1) :
    ∃ L : cZ ≃ₗᵢ[ℝ] cZ,
      LinearMap.det L.toLinearMap = 1 ∧ L (ahs 0) = u := by
  by_cases heq : ahs 0 = u
  · refine ⟨LinearIsometryEquiv.refl ℝ cZ, ?_, heq⟩
    simp
  let D := (ℝ ∙ ahs 1)ᗮ.reflection
  let H := (ℝ ∙ (ahs 0 - u))ᗮ.reflection
  have hD : D (ahs 0) = ahs 0 := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp [ahs, EuclideanSpace.inner_single_left]
  have hH : H (ahs 0) = u := by
    apply Submodule.reflection_sub
    simpa [ahs] using hu.symm
  have xi8 : LinearMap.det D.toLinearMap = -1 := by
    dsimp [D]
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
      finrank_span_singleton (lUZ 1)]
    norm_num
  have kUK : LinearMap.det H.toLinearMap = -1 := by
    dsimp [H]
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
      finrank_span_singleton (sub_ne_zero.mpr heq)]
    norm_num
  refine ⟨D.trans H, ?_, ?_⟩
  · change LinearMap.det (H.toLinearMap.comp D.toLinearMap) = 1
    rw [LinearMap.det_comp, kUK, xi8]
    norm_num
  · change H (D (ahs 0)) = u
    rw [hD, hH]
theorem lU2 (g₀ : k5)
    (L : cZ ≃ₗᵢ[ℝ] cZ)
    (hdet : LinearMap.det L.toLinearMap = 1) (x v w : cZ) :
    g₀.metric.inner (L x) (L v) (L w) = g₀.metric.inner x v w := by
  have h := xi9 g₀ (fmK L hdet) x v w
  change g₀.metric.inner (aav (fmK L hdet) x)
    (aav (fmK L hdet) v)
    (aav (fmK L hdet) w) = _ at h
  let G : cZ → cZ →L[ℝ] cZ →L[ℝ] ℝ :=
    g₀.metric.inner
  change G (aav (fmK L hdet) x)
    (aav (fmK L hdet) v)
    (aav (fmK L hdet) w) = G x v w at h
  simp only [xi7] at h
  exact h
end PoincareMT.adY
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M32
private theorem l4c
    {V W : Type*} [Qk V] [Qw ℝ V] [CompleteSpace V]
    [Qk W] [Qw ℝ W] [CompleteSpace W]
    {M N : Type*} [Qc M] [Qc N]
    [Qd V M] [Qd W N] {f : M → N} {x : M}
    (hf : Qg 𝓘(ℝ, V) 𝓘(ℝ, W) ∞ f x)
    (hbij : Function.Bijective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) f x)) :
    ∃ U ∈ 𝓝 x, InjOn f U := by
  classical
  let c := extChartAt 𝓘(ℝ, V) x
  let A := writtenInExtChartAt 𝓘(ℝ, V) 𝓘(ℝ, W) x f
  have hA : Qu ℝ 1 A (c x) := by
    simpa [A, c, writtenInExtChartAt, contDiffWithinAt_univ] using
      (contMDiffAt_iff.mp (hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))).2
  have hderiv : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) f x = fderiv ℝ A (c x) := by
    change (if Qe 𝓘(ℝ, V) 𝓘(ℝ, W) f x then
      fderivWithin ℝ A (range 𝓘(ℝ, V)) (c x) else (0 : V →L[ℝ] W)) = _
    rw [if_pos (hf.mdifferentiableAt (by simp))]
    simp [A, c]
  have dwV : Function.Bijective (fderiv ℝ A (c x)) := by rwa [hderiv] at hbij
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ A (c x))
    (LinearMap.ker_eq_bot.mpr dwV.1) (LinearMap.range_eq_top.mpr dwV.2)
  have hstrict : HasStrictFDerivAt A (L : V →L[ℝ] W) (c x) :=
    hA.hasStrictFDerivAt' (hA.differentiableAt (by norm_num)).hasFDerivAt (by norm_num)
  let e := hstrict.toOpenPartialHomeomorph A
  refine ⟨c.source ∩ c ⁻¹' e.source, inter_mem (extChartAt_source_mem_nhds x)
    ((continuousAt_extChartAt x).preimage_mem_nhds
      (e.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source)), ?_⟩
  intro y hy z hz heq
  apply c.injOn hy.1 hz.1
  apply e.injOn hy.2 hz.2
  change A (c y) = A (c z)
  simp only [A, writtenInExtChartAt, Function.comp_apply]
  rw [c.left_inv hy.1, c.left_inv hz.1, heq]
variable {F : uO.{u}} {T epsilon : ℝ}
  {E : awo F T}
theorem pPn (horn : apt E epsilon) :
    horn.aa4 ⊆ horn.carrier := by
  rw [horn.cKb]
  rintro x ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
  have ht0 : t = 0 := ht
  subst t
  have hx := (horn.coordinate (q, ⟨0, le_rfl, by norm_num⟩)).property
  rwa [horn.aLn] at hx
theorem pO8 (horn : apt E epsilon)
    {x : (E.extended.slice T).carrier} (hx : x ∈ horn.aa4) :
    x ∉ interior horn.carrier := by
  classical
  rw [horn.cKb] at hx
  rcases hx with ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
  have ht0 : t = 0 := ht
  subst t
  let : Qd (Qa ℝ (Fin 2) × ℝ) e8 :=
    prodChartedSpace (Qa ℝ (Fin 2)) aZ ℝ ℝ
  let z0 : e8 := (q, 0)
  have hz0 : z0 ∈ univ ×ˢ Ioo (-horn.collar) 1 :=
    ⟨mem_univ _, neg_lt_zero.mpr horn.bm3, by norm_num⟩
  have hf := horn.chV.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz0)
  have hf' : Qg 𝓘(ℝ, Qa ℝ (Fin 2) × ℝ) (𝓡 3) ∞
      horn.parameterization z0 := by
    simpa only [modelWithCornersSelf_prod] using hf
  have hbij : Function.Bijective
      (mfderiv 𝓘(ℝ, Qa ℝ (Fin 2) × ℝ) (𝓡 3) horn.parameterization z0) := by
    have hd : (mfderiv 𝓘(ℝ, Qa ℝ (Fin 2) × ℝ) (𝓡 3)
        horn.parameterization z0 :
        (Qa ℝ (Fin 2) × ℝ) →L[ℝ] Qa ℝ (Fin 3)) =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) horn.parameterization z0 :=
      congrArg (β := (Qa ℝ (Fin 2) × ℝ) →L[ℝ] Qa ℝ (Fin 3))
        (fun I : ModelWithCorners ℝ (Qa ℝ (Fin 2) × ℝ)
          (Qa ℝ (Fin 2) × ℝ) =>
            mfderiv I (𝓡 3) horn.parameterization z0) modelWithCornersSelf_prod
    rw [hd]
    exact horn.ecQ z0
      (show (0 : ℝ) ∈ Ico 0 1 by constructor <;> norm_num)
  obtain ⟨U, hU, hinj⟩ := l4c hf' hbij
  let inv : (E.extended.slice T).carrier → e8 := fun y =>
    if hy : y ∈ horn.carrier then
      ((horn.coordinate.symm ⟨y, hy⟩).1, ((horn.coordinate.symm ⟨y, hy⟩).2 : ℝ)) else z0
  have hinv : Qp inv horn.carrier := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc := (continuous_fst.comp horn.coordinate.symm.continuous).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp horn.coordinate.symm.continuous))
    convert hc using 1
    ext y <;> simp [inv, y.property]
  have bO3 (y : (E.extended.slice T).carrier) (hy : y ∈ horn.carrier) :
      horn.parameterization (inv y) = y := by
    simp only [inv, dif_pos hy]
    rw [← horn.aLn]
    exact congrArg Subtype.val (horn.coordinate.apply_symm_apply ⟨y, hy⟩)
  have hnonneg (y : (E.extended.slice T).carrier) (hy : y ∈ horn.carrier) :
      0 ≤ (inv y).2 := by
    simp only [inv, dif_pos hy]
    exact (horn.coordinate.symm ⟨y, hy⟩).2.property.1
  have hp0 : horn.parameterization z0 ∈ horn.carrier := by
    have h := (horn.coordinate (q, ⟨0, le_rfl, by norm_num⟩)).property
    rwa [horn.aLn] at h
  have hi0 : inv (horn.parameterization z0) = z0 := by
    have hc : (⟨horn.parameterization z0, hp0⟩ : horn.carrier) =
        horn.coordinate (q, ⟨0, le_rfl, by norm_num⟩) :=
      Subtype.ext                           (horn.aLn (q, ⟨0, le_rfl, by norm_num⟩)).symm
    simp [inv, hp0, hc, z0]
  intro hinterior
  have hnhds := mem_interior_iff_mem_nhds.mp hinterior
  have hi : Qs inv (horn.parameterization z0) := (hinv _ hp0).continuousAt hnhds
  have wL : ∀ᶠ z in 𝓝 z0, inv (horn.parameterization z) ∈ U :=
    (hi.tendsto.comp hf.continuousAt.tendsto).eventually (hi0.symm ▸ hU)
  have kH : ∀ᶠ z in 𝓝 z0, 0 ≤ z.2 := by
    filter_upwards [hU, hf.continuousAt.tendsto.eventually hnhds, wL] with z hz hzH l4d
    have l4e : inv (horn.parameterization z) = z := hinj l4d hz (bO3 _ hzH)
    rw [← l4e]
    exact hnonneg _ hzH
  have htend : Tendsto (fun s : ℝ => (q, s)) (𝓝 0) (𝓝 z0) :=
    continuousAt_const.prodMk continuousAt_id
  have kF : Ici (0 : ℝ) ∈ 𝓝 (0 : ℝ) := htend.eventually kH
  have hzero : (0 : ℝ) ∈ interior (Ici (0 : ℝ)) := mem_interior_iff_mem_nhds.mpr kF
  simp only [interior_Ici, mem_Ioi, lt_self_iff_false] at hzero
theorem xYD (horn : apt E epsilon) :
    horn.aa4 ⊆ closure (horn.carrier \ horn.aa4) := by
  rw [l2X, horn.cKb]
  rintro x ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
  have ht0 : t = 0 := ht
  subst t
  apply mem_closure_image
  · exact (horn.chV.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        ⟨mem_univ _, neg_lt_zero.mpr horn.bm3, by norm_num⟩)).continuousAt
  · rw [closure_prod_eq, closure_univ, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨mem_univ _, le_rfl, by norm_num⟩
theorem xSs (horn : apt E epsilon)
    {delta : ℝ} (N : aIR E delta) (hdelta : delta < 1 / 2)
    (aaW : N.lK = horn.aa4) :
    (atU N hdelta).IsSeparating := by
  let P := atU N hdelta
  have hpN : N.center ∈ N.carrier := P.abQ P.aay
  have hpB : N.center ∈ horn.aa4 := aaW ▸ P.aay
  have lU := xYD horn hpB
  have abY : N.center ∈ closure horn.carrierᶜ := by
    rw [closure_compl]
    exact pO8 horn hpB
  obtain ⟨x, hxN, hxH⟩ := mem_closure_iff.mp lU N.carrier N.rO hpN
  obtain ⟨y, hyN, hyH⟩ := mem_closure_iff.mp abY N.carrier N.rO hpN
  refine ⟨P.iy2, ?_⟩
  intro hc
  have hcover : connectedComponent N.center \ N.lK ⊆
      (horn.carrier \ horn.aa4) ∪ horn.carrierᶜ := by
    intro z hz
    by_cases hzH : z ∈ horn.carrier
    · exact Or.inl ⟨hzH, aaW ▸ hz.2⟩
    · exact Or.inr hzH
  have hdis : Disjoint (horn.carrier \ horn.aa4) horn.carrierᶜ :=
    disjoint_left.mpr (fun z hz hz' => hz' hz.1)
  have hxC : x ∈ connectedComponent N.center \ N.lK :=
    ⟨P.bhJ hxN, aaW.symm ▸ hxH.2⟩
  have hyC : y ∈ connectedComponent N.center \ N.lK :=
    ⟨P.bhJ hyN,
      fun hyS => hyH (pPn horn (aaW ▸ hyS))⟩
  have hsub := hc.isPreconnected.subset_left_of_subset_union
    (l2Y horn) (l4f horn).isOpen_compl
    hdis hcover ⟨x, hxC, hxH⟩
  exact hyH (hsub hyC).1
end PoincareMT.M32
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology Bundle BigOperators
universe u
namespace PoincareMT.M32
variable {M : Type u} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
theorem xSL
    {F : ℝ × aZ → M}
    (hF : Qh (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ F)
    (aQ8 : ∀ t, Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun q => F (t, q)))
    {U : Set M} (hU : IsOpen U) (hFU : ∀ t, range (fun q => F (t, q)) ⊆ U)
    (hleft : ∀ t : ℝ, t ≤ 0 → ∀ q, F (t, q) = F (0, q))
    (hright : ∀ t : ℝ, 1 ≤ t → ∀ q, F (t, q) = F (1, q)) :
    ∃ (K : Set M) (X : ℝ → (x : M) → Qb (𝓡 3) x),
      Qt K ∧ K ⊆ U ∧
      Qh (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3).tangent ∞
        (fun z : ℝ × M => (⟨z.2, X z.1 z.2⟩ : Qm (𝓡 3) M)) ∧
      (∀ t x, x ∉ K → X t x = 0) ∧
      ∀ t q, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun τ => F (τ, q)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (F (t, q)))) := by
  classical
  let IP := 𝓘(ℝ, ℝ).prod (𝓡 3)
  have hlocal (z : ℝ × aZ) :=
    xSM hF aQ8 hU hFU z.1 z.2
  choose W Y hWo hzW hWU hY xSN using hlocal
  let j : ℝ × aZ → ℝ × M := fun z => (z.1, F z)
  let C := j '' (Icc (0 : ℝ) 1 ×ˢ (univ : Set aZ))
  have hC : Qt C :=
    (isCompact_Icc.prod isCompact_univ).image (continuous_fst.prodMk hF.continuous)
  have hcover : C ⊆ ⋃ z, W z := by
    rintro _ ⟨z, _, rfl⟩
    exact mem_iUnion.mpr ⟨z, hzW z⟩
  obtain ⟨S, c, V, _, hCV, ρ, hρc, hρW⟩ :=
    xSO (I := IP) hC W hWo hcover
  let K : Set M := ⋃ i : S, Prod.snd '' tsupport (ρ i : ℝ × M → ℝ)
  have hK : Qt K := isCompact_iUnion (fun i => (hρc i).image continuous_snd)
  have hKU : K ⊆ U := by
    intro x hx
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hx
    exact (hWU (c i) (hρW i hz)).2
  let X : ℝ → (x : M) → Qb (𝓡 3) x :=
    fun t x => ∑ i : S, ρ i (t, x) • Y (c i) t x
  let Z : S → (z : ℝ × M) → Qb IP z :=
    fun i z => (0, Y (c i) z.1 z.2)
  have xSP : Qh IP 𝓘(ℝ, ℝ).tangent ∞
      (fun z : ℝ × M => (⟨z.1, 0⟩ : Qm 𝓘(ℝ, ℝ) ℝ)) :=
    (Bundle.contMDiff_zeroSection ℝ (Qb 𝓘(ℝ, ℝ) : ℝ → Type)).comp
      contMDiff_fst
  have hZ (i : S) : Qi IP IP.tangent ∞
      (fun z => (⟨z, Z i z⟩ : Qm IP (ℝ × M))) (W (c i)) :=
    (contMDiff_equivTangentBundleProd_symm
      (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := 𝓡 3) (M' := M)).comp_contMDiffOn
      (xSP.contMDiffOn.prodMk (hY (c i)))
  have aqO (i : S) : Qh IP IP.tangent ∞
      (fun z => (⟨z, ρ i z • Z i z⟩ : Qm IP (ℝ × M))) :=
    (ρ i).contMDiff.contMDiffOn.smul_section_of_tsupport (hWo (c i)) (hρW i) (hZ i)
  have hsum : Qh IP IP.tangent ∞
      (fun z => (⟨z, ∑ i : S, ρ i z • Z i z⟩ : Qm IP (ℝ × M))) :=
    ContMDiff.sum_section (fun i _ => aqO i)
  have hX : Qh IP (𝓡 3).tangent ∞
      (fun z : ℝ × M => (⟨z.2, X z.1 z.2⟩ : Qm (𝓡 3) M)) := by
    have hh := ((contMDiff_equivTangentBundleProd
      (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := 𝓡 3) (M' := M)).comp hsum).snd
    convert hh using 1
    funext z
    simp only [Finset.univ_eq_attach, Function.comp_apply,
      equivTangentBundleProd_apply, TotalSpace.mk_inj]
    change (∑ i : S, ρ i z • (Y (c i) z.1 z.2 : Qa ℝ (Fin 3))) =
      (∑ i : S, ρ i z • ((0 : ℝ), (Y (c i) z.1 z.2 : Qa ℝ (Fin 3)))).2
    exact (Prod.snd_sum (s := Finset.univ)
      (f := fun i : S => ρ i z • ((0 : ℝ),
        (Y (c i) z.1 z.2 : Qa ℝ (Fin 3))))).symm
  have hzero (t : ℝ) (x : M) (hx : x ∉ K) : X t x = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hn : (t, x) ∉ tsupport (ρ i : ℝ × M → ℝ) := by
      intro hi
      exact hx (mem_iUnion.mpr ⟨i, (t, x), hi, rfl⟩)
    rw [image_eq_zero_of_notMem_tsupport hn, zero_smul]
  let v (t : ℝ) (q : aZ) : Qb (𝓡 3) (F (t, q)) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun τ => F (τ, q)) t 1
  have aak (t : ℝ) (q : aZ) :
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun τ => F (τ, q)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (v t q)) := by
    have hh : Qh 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun τ => F (τ, q)) :=
      hF.comp (contMDiff_id.prodMk contMDiff_const)
    apply ((hh.mdifferentiable (by simp) t).hasMFDerivAt).congr_mfderiv
    apply ContinuousLinearMap.ext
    intro a
    change ℝ at a
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun τ => F (τ, q)) t a = a • v t q
    simpa only [smul_eq_mul, mul_one] using
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun τ => F (τ, q)) t).map_smul a 1
  have hterm (i : S) (t : ℝ) (q : aZ) (hi : ρ i (t, F (t, q)) ≠ 0) :
      Y (c i) t (F (t, q)) = v t q := by
    have htW := hρW i (subset_tsupport (ρ i) hi)
    have he := hasMFDerivAt_unique (xSN (c i) t q htW) (aak t q)
    simpa using congrArg (fun L : ℝ →L[ℝ] TangentSpace (𝓡 3) (F (t, q)) => L 1) he
  have aom (t : ℝ) (q : aZ) (ht : t ∉ Icc (0 : ℝ) 1) : v t q = 0 := by
    have hconst : ∃ x : M, (fun τ => F (τ, q)) =ᶠ[𝓝 t] (fun _ => x) := by
      by_cases hlt : t < 0
      · refine ⟨F (0, q), ?_⟩
        filter_upwards [Iio_mem_nhds hlt] with τ hτ
        exact hleft τ (le_of_lt hτ) q
      · have hgt : 1 < t := lt_of_not_ge (fun hle => ht ⟨le_of_not_gt hlt, hle⟩)
        refine ⟨F (1, q), ?_⟩
        filter_upwards [Ioi_mem_nhds hgt] with τ hτ
        exact hright τ (le_of_lt hτ) q
    obtain ⟨x, hx⟩ := hconst
    have hc := (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) x t).congr_of_eventuallyEq hx
    have he := hasMFDerivAt_unique (aak t q) hc
    simpa using congrArg (fun L : ℝ →L[ℝ] TangentSpace (𝓡 3) (F (t, q)) => L 1) he
  refine ⟨K, X, hK, hKU, hX, hzero, ?_⟩
  intro t q
  suffices he : X t (F (t, q)) = v t q by
    rw [he]
    exact aak t q
  change (∑ i : S, ρ i (t, F (t, q)) • Y (c i) t (F (t, q))) = v t q
  have hs : (∑ i : S, ρ i (t, F (t, q)) • Y (c i) t (F (t, q))) =
      (∑ i : S, ρ i (t, F (t, q))) • v t q := by
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : ρ i (t, F (t, q)) = 0
    · rw [hi, zero_smul, zero_smul]
    · rw [hterm i t q hi]
  rw [hs]
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · have hmem : (t, F (t, q)) ∈ V := hCV ⟨(t, q), ⟨ht, mem_univ _⟩, rfl⟩
    have hone : (∑ i : S, ρ i (t, F (t, q))) = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hmem
    rw [hone, one_smul]
  · rw [aom t q ht, smul_zero]
end PoincareMT.M32
end
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M32
theorem pQh {epsilon : ℝ} {J : Set ℝ}
    {B B' : ℝ → abl}
    (hB : ∀ s ∈ J, ∀ z : e8, z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
      ∀ v w, B s z v w = B' s z v w)
    (h : aiP epsilon J B') : aiP epsilon J B := by
  obtain ⟨hsmooth, bound, hbound, nQ⟩ := h
  refine ⟨?_, bound, hbound, ?_⟩
  · intro s hs q a b
    apply (hsmooth s hs q a b).congr
    intro p hp
    exact hB s hs _ hp.2 _ _
  · intro s hs z hz
    rw [jV9 isOpen_Ioo (hB s hs) s _ z hz]
    exact nQ s hs z hz
variable {F : uO.{u}} {T : ℝ} (E : awo F T)
noncomputable def l32 (t : ℝ) (ht : t ∈ F.interval) {epsilon : ℝ}
    (N : zS F t epsilon) : zS E.extended t epsilon := by
  let f := fn3 E t ht
  let V := f.symm ⁻¹' N.carrier
  let coordinate : e8 → (E.extended.slice t).carrier :=
    f ∘ N.cO
  let inverse := N.dD ∘ f.symm
  let fV : V ≃ₜ N.carrier := f.symm.toHomeomorph.sets rfl
  let d := l33 E N.alC ⟨N.center⟩
  let c := l34 d f.symm
  have jU (z : e8) (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) :
      N.cO z ∈ N.carrier := by
    have h := N.cO_eq (z.1, ⟨z.2, hz⟩)
    exact h ▸ (N.coordinate (z.1, ⟨z.2, hz⟩)).property
  have bVx : Qi ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ coordinate
      (univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹) :=
    f.contMDiff.comp_contMDiffOn N.acz
  have hscalar : (E.extended.connection t).aF (f N.center) =
      (F.connection t).aF N.center := E.aBH t ht N.center
  have hzero : ∀ h x, x ∈ V → c.aaF 0 h x = (⟨t, x⟩ : E.extended.point) := by
    intro h x hx
    calc
      c.aaF 0 h x = d.aaF 0 h (f.symm x) := rfl
      _ = E.btZ (N.alC.aaF 0 h (f.symm x)) :=
        xXR E N.alC ⟨N.center⟩ 0 h (f.symm x)
      _ = E.btZ (⟨t, f.symm x⟩ : F.point) := by
        rw [N.bWY h (f.symm x) hx]
      _ = (⟨t, E.forward t ht (f.symm x)⟩ : E.extended.point) := E.cKa t ht _
      _ = (⟨t, x⟩ : E.extended.point) := by
        change (⟨t, f (f.symm x)⟩ : E.extended.point) = _
        rw [f.apply_symm_apply]
  have mK : aiP epsilon (Ioc (-1 : ℝ) 0)
      (avJ c coordinate) := by
    apply pQh
      (B' := avJ N.alC N.cO) ?_
      N.aj0
    intro s hs z hz v w
    have hmem : f.symm (coordinate z) ∈ N.carrier := by
      simpa only [coordinate, Function.comp_apply, f.symm_apply_apply] using jU z hz
    have hdiff := (bVx.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz⟩)).mdifferentiableAt (by simp)
    have hcomp : f.symm ∘ coordinate = N.cO := by
      funext z
      exact f.symm_apply_apply _
    have hderiv : (mfderiv (𝓡 3) (𝓡 3) f.symm (coordinate z)).comp
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z) =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z := by
      rw [← mfderiv_comp z (f.symm.contMDiff.mdifferentiable (by simp) _) hdiff, hcomp]
    have hv (v : aiK z) :
        mfderiv (𝓡 3) (𝓡 3) f.symm (coordinate z)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z v) =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v :=
      congrArg (fun A => A v) hderiv
    simp only [avJ, dif_pos hs]
    rw [xXS d f.symm N.rO s hs (coordinate z) hmem,
      hv v, hv w]
    change d.abL s hs (f.symm (f (N.cO z))) _ _ = _
    rw [f.symm_apply_apply]
    exact xXT E N.alC ⟨N.center⟩ N.rO
      s hs (N.cO z) (jU z hz) _ _
  exact {
    epsilon_pos := N.epsilon_pos
    center := f N.center
    aiy := hscalar.symm ▸ N.aiy
    scale := N.scale
    iO := N.iO
    bII := by rw [hscalar]; exact N.bII
    carrier := V
    rO := N.rO.preimage f.symm.continuous
    coordinate := N.coordinate.trans fV.symm
    cO := coordinate
    cO_eq := by
      intro z
      change f (N.coordinate z) = f (N.cO (z.1, (z.2 : ℝ)))
      rw [N.cO_eq]
    acz := bVx
    dD := inverse
    aa3 := fun x hx => N.aa3 (f.symm x) hx
    dD_left := by
      intro z
      change N.dD (f.symm (f (N.coordinate z))) = _
      rw [f.symm_apply_apply]
      exact N.dD_left z
    dD_right := by
      intro x hx
      change f (N.cO (N.dD (f.symm x))) = x
      rw [N.dD_right (f.symm x) hx, f.apply_symm_apply]
    afX := N.afX.comp
      f.symm.contMDiff.contMDiffOn (fun _ hx => hx)
    lK := f.symm ⁻¹' N.lK
    amF := by
      ext x
      change (f.symm x ∈ N.lK) ↔ x ∈ coordinate '' (univ ×ˢ {0})
      rw [N.amF]
      constructor
      · rintro ⟨z, hz, hzx⟩
        refine ⟨z, hz, ?_⟩
        dsimp only [coordinate, Function.comp_apply]
        rw [hzx, f.apply_symm_apply]
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, (f.symm_apply_apply _).symm⟩
    aay := by
      change f.symm (f N.center) ∈ N.lK
      rw [f.symm_apply_apply]
      exact N.aay
    abQ := fun _ hx => N.abQ hx
    alC := c
    bWY := hzero
    aj0 := mK }
@[simp] theorem xXU (t : ℝ) (ht : t ∈ F.interval) {epsilon : ℝ}
    (N : zS F t epsilon) :
    (l32 E t ht N).center = E.forward t ht N.center := rfl
@[simp] theorem afkw (t : ℝ) (ht : t ∈ F.interval) {epsilon : ℝ}
    (N : zS F t epsilon) :
    (l32 E t ht N).scale = N.scale := rfl
end PoincareMT.M32
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qo M] [Qy M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem fY5 (H : zX F T M) : 0 < T := by
  obtain ⟨s, hs⟩ := F.cAw.nonempty
  exact (H.dFp hs).1.trans_lt (H.dFp hs).2
theorem xXr (H : zX F T M)
    {s a : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T) (has : a < s) :
    ∃ r, r ∈ F.interval ∧ a < r ∧ r ≤ s ∧ (r = 0 ∨ r ∉ H.chU) := by
  by_cases hs : s = 0
  · exact ⟨0, H.dFq ⟨le_rfl, fY5 H⟩,
      by simpa only [hs] using has, hs0, Or.inl rfl⟩
  have agR : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
  obtain ⟨b, hb, hbs⟩ := exists_between (max_lt has agR)
  have hbF : b ∈ F.interval := H.dFq
    ⟨(le_max_right a 0).trans hb.le, hbs.trans_le hsT⟩
  obtain ⟨r, hr, har, hrb, l7⟩ :=
    H.xXs hbF a ((le_max_left a 0).trans_lt hb)
  exact ⟨r, hr, har, hrb.trans hbs.le, l7⟩
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aEd
private theorem l4c
    {E D : Type*} [Qk E] [Qw ℝ E] [CompleteSpace E]
    [Qk D] [Qw ℝ D] [CompleteSpace D]
    {M N : Type*} [Qc M] [Qc N]
    [Qd E M] [Qd D N] {f : M → N} {x : M}
    (hf : Qg 𝓘(ℝ, E) 𝓘(ℝ, D) ∞ f x)
    (hbij : Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, D) f x)) :
    ∃ U ∈ 𝓝 x, InjOn f U := by
  let c := extChartAt 𝓘(ℝ, E) x
  let d := extChartAt 𝓘(ℝ, D) (f x)
  let A := writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, D) x f
  have hA : Qu ℝ 1 A (c x) := by
    simpa [A, c, writtenInExtChartAt, contDiffWithinAt_univ] using
      (contMDiffAt_iff.mp (hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))).2
  have hderiv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, D) f x = fderiv ℝ A (c x) := by
    rw [mfderiv, if_pos (hf.mdifferentiableAt (by simp))]
    simp [A, c]
  have dwV : Function.Bijective (fderiv ℝ A (c x)) := by rwa [hderiv] at hbij
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ A (c x))
    (LinearMap.ker_eq_bot.mpr dwV.1) (LinearMap.range_eq_top.mpr dwV.2)
  have hstrict : HasStrictFDerivAt A (L : E →L[ℝ] D) (c x) :=
    hA.hasStrictFDerivAt' (hA.differentiableAt (by norm_num)).hasFDerivAt (by norm_num)
  let e := hstrict.toOpenPartialHomeomorph A
  refine ⟨c.source ∩ c ⁻¹' e.source, inter_mem (extChartAt_source_mem_nhds x)
    ((continuousAt_extChartAt x).preimage_mem_nhds
      (e.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source)), ?_⟩
  intro y hy z hz heq
  apply c.injOn hy.1 hz.1
  apply e.injOn hy.2 hz.2
  change A (c y) = A (c z)
  simp only [A, writtenInExtChartAt, Function.comp_apply]
  rw [c.left_inv hy.1, c.left_inv hz.1, heq]
end PoincareMT.aEd
namespace PoincareMT.apt
variable {F : uO.{u}} {T epsilon : ℝ}
  {E : awo F T}
theorem l4w (horn : apt E epsilon) :
    horn.aa4 ⊆ horn.carrier := by
  rw [horn.cKb]
  rintro x ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
  have ht0 : t = 0 := ht
  subst t
  have hx := (horn.coordinate (q, ⟨0, le_rfl, by norm_num⟩)).property
  rwa [horn.aLn] at hx
theorem l4x (horn : apt E epsilon)
    {x : (E.extended.slice T).carrier} (hx : x ∈ horn.aa4) :
    x ∉ interior horn.carrier := by
  classical
  rw [horn.cKb] at hx
  rcases hx with ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
  have ht0 : t = 0 := ht
  subst t
  let : Qd (Qa ℝ (Fin 2) × ℝ) e8 :=
    prodChartedSpace (Qa ℝ (Fin 2)) aZ ℝ ℝ
  let z0 : e8 := (q, 0)
  have hz0 : z0 ∈ univ ×ˢ Ioo (-horn.collar) 1 := by
    exact ⟨mem_univ _, neg_lt_zero.mpr horn.bm3, by norm_num⟩
  have hf := horn.chV.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz0)
  have hf' : Qg 𝓘(ℝ, Qa ℝ (Fin 2) × ℝ) (𝓡 3) ∞
      horn.parameterization z0 := by
    simpa only [modelWithCornersSelf_prod] using hf
  have hbij : Function.Bijective
      (mfderiv 𝓘(ℝ, Qa ℝ (Fin 2) × ℝ) (𝓡 3) horn.parameterization z0) := by
    have hd : (mfderiv 𝓘(ℝ, Qa ℝ (Fin 2) × ℝ) (𝓡 3)
        horn.parameterization z0 :
        (Qa ℝ (Fin 2) × ℝ) →L[ℝ] Qa ℝ (Fin 3)) =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) horn.parameterization z0 :=
      congrArg (β := (Qa ℝ (Fin 2) × ℝ) →L[ℝ] Qa ℝ (Fin 3))
        (fun I : ModelWithCorners ℝ (Qa ℝ (Fin 2) × ℝ)
          (Qa ℝ (Fin 2) × ℝ) =>
            mfderiv I (𝓡 3) horn.parameterization z0) modelWithCornersSelf_prod
    rw [hd]
    exact horn.ecQ z0
      (show (0 : ℝ) ∈ Ico 0 1 by constructor <;> norm_num)
  obtain ⟨U, hU, hinj⟩ := aEd.l4c hf' hbij
  let inv : (E.extended.slice T).carrier → e8 := fun y =>
    if hy : y ∈ horn.carrier then
      ((horn.coordinate.symm ⟨y, hy⟩).1, ((horn.coordinate.symm ⟨y, hy⟩).2 : ℝ)) else z0
  have hinv : Qp inv horn.carrier := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc := (continuous_fst.comp horn.coordinate.symm.continuous).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp horn.coordinate.symm.continuous))
    convert hc using 1
    ext y <;> simp [inv, y.property]
  have bO3 (y : (E.extended.slice T).carrier) (hy : y ∈ horn.carrier) :
      horn.parameterization (inv y) = y := by
    simp only [inv, dif_pos hy]
    rw [← horn.aLn]
    exact congrArg Subtype.val (horn.coordinate.apply_symm_apply ⟨y, hy⟩)
  have hnonneg (y : (E.extended.slice T).carrier) (hy : y ∈ horn.carrier) :
      0 ≤ (inv y).2 := by
    simp only [inv, dif_pos hy]
    exact (horn.coordinate.symm ⟨y, hy⟩).2.property.1
  have hp0 : horn.parameterization z0 ∈ horn.carrier := by
    have h := (horn.coordinate (q, ⟨0, le_rfl, by norm_num⟩)).property
    rwa [horn.aLn] at h
  have hi0 : inv (horn.parameterization z0) = z0 := by
    have hc : (⟨horn.parameterization z0, hp0⟩ : horn.carrier) =
        horn.coordinate (q, ⟨0, le_rfl, by norm_num⟩) :=
      Subtype.ext                           (horn.aLn (q, ⟨0, le_rfl, by norm_num⟩)).symm
    simp [inv, hp0, hc, z0]
  intro hinterior
  have hnhds := mem_interior_iff_mem_nhds.mp hinterior
  have hi : Qs inv (horn.parameterization z0) := (hinv _ hp0).continuousAt hnhds
  have wL : ∀ᶠ z in 𝓝 z0, inv (horn.parameterization z) ∈ U :=
    (hi.tendsto.comp hf.continuousAt.tendsto).eventually (hi0.symm ▸ hU)
  have kH : ∀ᶠ z in 𝓝 z0, 0 ≤ z.2 := by
    filter_upwards [hU, hf.continuousAt.tendsto.eventually hnhds, wL] with z hz hzH l4d
    have l4e : inv (horn.parameterization z) = z := hinj l4d hz (bO3 _ hzH)
    rw [← l4e]
    exact hnonneg _ hzH
  have htend : Tendsto (fun s : ℝ => (q, s)) (𝓝 0) (𝓝 z0) :=
    continuousAt_const.prodMk continuousAt_id
  have kF : Ici (0 : ℝ) ∈ 𝓝 (0 : ℝ) := htend.eventually kH
  have hzero : (0 : ℝ) ∈ interior (Ici (0 : ℝ)) := mem_interior_iff_mem_nhds.mpr kF
  simp only [interior_Ici, mem_Ioi, lt_self_iff_false] at hzero
theorem xZJ (horn : apt E epsilon) :
    horn.aa4 ⊆ closure (horn.carrier \ horn.aa4) := by
  rw [horn.gIU, horn.cKb]
  rintro x ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
  have ht0 : t = 0 := ht
  subst t
  apply mem_closure_image
  · exact (horn.chV.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        ⟨mem_univ _, neg_lt_zero.mpr horn.bm3, by norm_num⟩)).continuousAt
  · rw [closure_prod_eq, closure_univ, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨mem_univ _, le_rfl, by norm_num⟩
theorem gI4 (horn : apt E epsilon)
    {delta : ℝ} (N : aIR E delta) (hdelta : delta < 1 / 2)
    (aaW : N.lK = horn.aa4) :
    (N.atU hdelta).IsSeparating := by
  let P := N.atU hdelta
  have hpN : N.center ∈ N.carrier := P.abQ P.aay
  have hpB : N.center ∈ horn.aa4 := aaW ▸ P.aay
  have lU := horn.xZJ hpB
  have abY : N.center ∈ closure horn.carrierᶜ := by
    rw [closure_compl]
    exact horn.l4x hpB
  obtain ⟨x, hxN, hxH⟩ := mem_closure_iff.mp lU N.carrier N.rO hpN
  obtain ⟨y, hyN, hyH⟩ := mem_closure_iff.mp abY N.carrier N.rO hpN
  refine ⟨P.iy2, ?_⟩
  intro hc
  have hcover : connectedComponent N.center \ N.lK ⊆
      (horn.carrier \ horn.aa4) ∪ horn.carrierᶜ := by
    intro z hz
    by_cases hzH : z ∈ horn.carrier
    · exact Or.inl ⟨hzH, aaW ▸ hz.2⟩
    · exact Or.inr hzH
  have hdis : Disjoint (horn.carrier \ horn.aa4) horn.carrierᶜ :=
    disjoint_left.mpr (fun z hz hz' => hz' hz.1)
  have hxC : x ∈ connectedComponent N.center \ N.lK :=
    ⟨P.bhJ hxN, aaW.symm ▸ hxH.2⟩
  have hyC : y ∈ connectedComponent N.center \ N.lK :=
    ⟨P.bhJ hyN,
      fun hyS => hyH (horn.l4w (aaW ▸ hyS))⟩
  have hsub := hc.isPreconnected.subset_left_of_subset_union
    horn.l2Q horn.aoL.isOpen_compl hdis hcover
    ⟨x, hxC, hxH⟩
  exact hyH (hsub hyC).1
end PoincareMT.apt
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure pOS where
  h : ℝ → ℝ → ℝ
  h_pos : ∀ rho delta, 0 < rho → 0 < delta → 0 < h rho delta
  h_le : ∀ rho delta, 0 < rho → 0 < delta → h rho delta ≤ rho * delta
  fT5 : ∀ delta, 0 ≤ delta →
    MonotoneOn (fun rho => h rho delta) (Set.Ici 0)
  fT4 : ∀ rho, 0 ≤ rho → MonotoneOn (h rho) (Set.Ici 0)
structure c2Z (epsilon C a1Z : ℝ)
    extends pOS where
  ecS : ∀ rho delta, 0 < rho → 0 < delta → h rho delta ≤ rho / (2 * C)
  gIM : ∀ rho delta a : ℝ,
    0 < rho → 0 < delta → 0 < a → a ≤ h rho delta →
    ∀ {F : uO.{u}} {T : ℝ}
      {M : Type u} [Qc M]
      [Qd (Qa ℝ (Fin 3)) M]
      [Qf (𝓡 3) ∞ M] [Qo M] [Qy M]
      [T2Space M] [T3Space M] [SecondCountableTopology M],
      ∀ H : zX F T M,
        rho < H.r₀ → H.epsilon = epsilon → H.constant = C →
        H.awW = a1Z →
        ∀ Q : arM H,
          ∀ horn : apt Q.extension (anJ * H.epsilon),
            cJ9 horn (rho / (2 * H.constant)) →
              Nonempty (fnN Q.extension
                (anJ * H.epsilon) H.constant rho delta horn a)
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qo M] [Qy M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
structure btY
    {F : uO.{u}} {T : ℝ}
    (H : zX F T M) where
  limit : arM H
def zX.ecT
    {F : uO.{u}} {T : ℝ}
    (H : zX F T M) (r : ℝ)
    (hr : 0 < r) (hle : r ≤ H.r₀) : zX F T M := by
  have ap3 : H.r₀⁻¹ ^ 2 ≤ r⁻¹ ^ 2 := by
    exact pow_le_pow_left₀ (inv_nonneg.mpr H.cnQ.le)
      ((inv_le_inv₀ H.cnQ hr).2 hle) 2
  exact { H with
    r₀ := r
    cnQ := hr
    dp1 := fun b t ht x hx =>
      H.dp1 b t ht x (ap3.trans hx)
    lM6_bound := fun t ht x hx =>
      H.lM6_bound t ht x (ap3.trans hx)
    dpF := fun t ht l7 x hx =>
      H.dpF t ht l7 x (ap3.trans hx) }
def arM.ecT
    {F : uO.{u}} {T : ℝ}
    {H : zX F T M}
    (Q : arM H) (r : ℝ)
    (hr : 0 < r) (hle : r ≤ H.r₀) :
    arM (H.ecT r hr hle) := by
  have ap3 : H.r₀⁻¹ ^ 2 ≤ r⁻¹ ^ 2 := by
    exact pow_le_pow_left₀ (inv_nonneg.mpr H.cnQ.le)
      ((inv_le_inv₀ H.cnQ hr).2 hle) 2
  exact { Q with
    iyr := fun x hx =>
      Q.iyr x (ap3.trans_lt hx) }
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.a5T
variable {F : uO.{u}} {T : ℝ}
  {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M]
  {C : l5.{u}} {origin scale : ℝ}
  {I : Set ℝ} {U : Set C.carrier}
theorem pTH (R : a5T F T M)
    (e : abI F C origin scale I U) (hI : OrdConnected I)
    (x : C.carrier) (hx : x ∈ U) (y : M)
    {t : ℝ} (ht : t ∈ I) (hrt : origin + t / scale ∈ Ico R.kQ T)
    (heq : R.forward (origin + t / scale) hrt y = e.forward t ht x)
    {s : ℝ} (hs : s ∈ I) (hrs : origin + s / scale ∈ Ico R.kQ T) :
    R.forward (origin + s / scale) hrs y = e.forward s hs x := by
  let J : Set ℝ := I ∩ (fun z => origin + z / scale) ⁻¹' Ico R.kQ T
  have lB : Monotone (fun z : ℝ => origin + z / scale) := by
    intro z w hzw
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hzw e.iO.le)
  let : T2Space F.point := F.dni
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp
    (hI.inter (ordConnected_Ico.preimage_mono lB)).isPreconnected
  let r : J → F.point := fun z =>
    R.btZ (⟨origin + (z : ℝ) / scale, z.property.2⟩, y)
  let c : J → F.point := fun z => e.aaF z z.property.1 x
  have hr : Ql r := R.jVv.continuous.comp
    (((continuous_const.add (continuous_subtype_val.div_const scale)).subtype_mk
      (fun z => z.property.2)).prodMk continuous_const)
  have hc : Ql c := e.embedding.continuous.comp
    ((continuous_subtype_val.subtype_mk (fun z => z.property.1)).prodMk
      (continuous_const (y := (⟨x, hx⟩ : U))))
  have hclosed : IsClosed {z : J | r z = c z} := isClosed_eq hr hc
  have hopen : IsOpen {z : J | r z = c z} := by
    rw [Metric.isOpen_iff]
    intro z hz
    obtain ⟨b, w, δ, hδ, hloc⟩ := e.aAZ z z.property.1 x hx
    obtain ⟨hbz, x5U⟩ := hloc z z.property.1 (by simpa using hδ)
    have hbase : R.forward (origin + (z : ℝ) / scale) z.property.2 y =
        (F.box b).forward (origin + (z : ℝ) / scale) hbz w := by
      have hsig := hz
      change R.btZ (⟨origin + (z : ℝ) / scale, z.property.2⟩, y) = _ at hsig
      rw [R.fog] at hsig
      exact (eq_of_heq (Sigma.mk.inj_iff.mp hsig).2).trans x5U
    refine ⟨δ, hδ, ?_⟩
    intro v hv
    have hvδ : |(v : ℝ) - (z : ℝ)| < δ := by
      simpa only [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hv
    obtain ⟨hbv, x5V⟩ := hloc v v.property.1 hvδ
    change R.btZ (⟨origin + (v : ℝ) / scale, v.property.2⟩, y) = _
    rw [R.fog]
    exact congrArg (Sigma.mk (origin + (v : ℝ) / scale))
      ((R.pTL b w y z.property.2 hbz hbase v.property.2 hbv).trans
        x5V.symm)
  have hall : {z : J | r z = c z} = univ :=
    (show IsClopen {z : J | r z = c z} from ⟨hclosed, hopen⟩).eq_univ
      ⟨⟨t, ht, hrt⟩, by
        change R.btZ (⟨origin + t / scale, hrt⟩, y) = _
        rw [R.fog]
        exact congrArg (Sigma.mk (origin + t / scale)) heq⟩
  have hsig : r ⟨s, hs, hrs⟩ = c ⟨s, hs, hrs⟩ :=
    Set.eq_univ_iff_forall.mp hall ⟨s, hs, hrs⟩
  change R.btZ (⟨origin + s / scale, hrs⟩, y) = _ at hsig
  rw [R.fog] at hsig
  exact eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
end PoincareMT.a5T
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
namespace awo
noncomputable def refl (F : uO.{u}) (T : ℝ) :
    awo F T where
  extended := F
  eVy := Set.subset_union_left
  bhC := Set.Subset.rfl
  forward := fun _ _ => id
  inverse := fun _ _ => id
  aa6 := fun _ _ => contMDiff_id
  yF := fun _ _ => contMDiff_id
  tA := fun _ _ _ => rfl
  z7 := fun _ _ _ => rfl
  amg := by intros; simp
  aBH := by intros; rfl
  btZ := id
  fnO := fun _ => rfl
  cKa := fun _ _ _ => rfl
  iyo := Topology.IsOpenEmbedding.id
  iyn := by
    ext p
    simp only [Set.range_id, Set.mem_univ, Set.mem_ofPred_eq, true_iff]
    exact (F.aXf p.1).mp ⟨p.2⟩
  aAZ := by
    intro b t ht x
    exact ⟨b, x, 1, zero_lt_one, fun s hs _ => ⟨hs, rfl⟩⟩
end awo
namespace zX
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qo M] [Qy M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
noncomputable def xZN (H : zX F T M)
    (hempty : H.reference.anV = ∅) :
    bjx H := by
  letI : IsEmpty (F.slice T).carrier :=
    ⟨fun x => H.eVx ((F.aXf T).mp ⟨x⟩)⟩
  letI : IsEmpty ((awo.refl F T).extended.slice T).carrier :=
    inferInstanceAs (IsEmpty (F.slice T).carrier)
  let i : (F.slice T).carrier → M := isEmptyElim
  let G : Set.Ioc H.reference.kQ T × (F.slice T).carrier → F.point :=
    fun p => isEmptyElim p.2
  refine {
    jVA := by rw [hempty]; exact isOpen_empty
    pOO := by simp [hempty]
    extension := awo.refl F T
    bek := i
    eVz := (Set.range_eq_empty i).trans hempty.symm
    gIP := Topology.IsOpenEmbedding.of_isEmpty i
    iyp := by intro x; exact isEmptyElim x
    l2C := by intro x; exact isEmptyElim x
    pOP := by simp [awo.refl, hempty,
      H.eVx]
    eVA := F.metric T
    l2D := rfl
    arD := (F.connection T).aF
    bcI := rfl
    dBA := ⟨0, fun x => isEmptyElim x⟩
    fYN := by
      intro K _
      change Qt ((F.connection T).aF ⁻¹' K)
      rw [Set.eq_empty_of_isEmpty ((F.connection T).aF ⁻¹' K)]
      exact isCompact_empty
    l2E := by intro q; exact isEmptyElim q
    cCz := G
    pOQ := fun p => isEmptyElim p.2
    iyq := fun _ _ _ x => isEmptyElim x
    jVB := fun x => isEmptyElim x
    jVC := Topology.IsOpenEmbedding.of_isEmpty G
    pOR := by
      change Set.range (id : F.point → F.point) ∪ Set.range G = Set.univ
      rw [Set.range_id, Set.univ_union]
    l2F := fun _ _ x => isEmptyElim x
    l2G := fun x => isEmptyElim x
    l2H := fun K => isEmptyElim K.basepoint
    iyr := fun x => isEmptyElim x
  }
end zX
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
theorem wVM (u : ℝ)
    (c : Qq aZ E₂)
    {B B' : abl} {p : n6}
    (h : ∀ a b : Fin 3,
      (fun y => vh B c y a b) =ᶠ[𝓝 p]
        (fun y => vh B' c y a b))
    (k : ℕ) (a : Fin (2 + k) → Fin 3) :
    (fun y => abt u c B k y a) =ᶠ[𝓝 p]
      (fun y => abt u c B' k y a) := by
  classical
  induction k with
  | zero => exact (h (a 0) (a 1)).sub (Filter.EventuallyEq.refl _ _)
  | succ k ih =>
    have hd := (ih (fun i => a i.succ)).fderiv (𝕜 := ℝ)
    have hv : ∀ᶠ y in 𝓝 p, ∀ i : Fin (2 + k), ∀ d : Fin 3,
        abt u c B k y
          (Function.update (fun l => a l.succ) i d) =
        abt u c B' k y
          (Function.update (fun l => a l.succ) i d) :=
      Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun d =>
        ih (Function.update (fun l => a l.succ) i d)
    filter_upwards [hd, hv] with y hy hvy
    simp only [abt, awk]
    congr 1
    · convert! congrArg (fun L => L (oK (a 0))) hy
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro d _
      congr 1
      convert! hvy i d
theorem wVo (u : ℝ)
    {B B' : abl} (m : ℕ) (z : e8)
    (h : ∀ a b : Fin 3,
      (fun y => vh B (chartAt E₂ z.1) y a b) =ᶠ[
        𝓝 ((chartAt E₂ z.1) z.1, z.2)]
      (fun y => vh B' (chartAt E₂ z.1) y a b)) :
    ah1 u B m z = ah1 u B' m z := by
  unfold ah1
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  funext a
  exact (wVM u _ h k a).self_of_nhds
theorem wVl
    {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) {f f' : e8 → M}
    {z : e8} (h : f =ᶠ[𝓝 z] f') :
    oP g f z = oP g f' z := by
  have hd := h.mfderiv_eq (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) (I' := 𝓡 3)
  funext v w
  simp only [oP, hd]
  exact congrArg (fun p => g.inner p
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f' z v)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f' z w)) h.self_of_nhds
theorem wVm
    {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (f : e8 → M) (s : ℝ)
    (z : e8)
    (hf : Qe ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f
      (bk9 s z)) :
    oP g (f ∘ bk9 s) z =
      cS8 s (oP g f) z := by
  have hd := mfderiv_comp z hf
    ((flL s).mdifferentiableAt (by simp))
  funext v w
  simp only [oP, cS8, hd, ContinuousLinearMap.comp_apply,
    jPc, Function.comp_apply]
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ}
noncomputable def bTV (t : ℝ) : ℝ :=
  if t ∈ Ico 0 1 then t else 0
theorem wVc (t : ℝ) : 0 ≤ bTV t := by
  unfold bTV
  split_ifs with ht
  · exact ht.1
  · exact le_rfl
theorem lO8 (t : ℝ) : bTV t < 1 := by
  unfold bTV
  split_ifs with ht
  · exact ht.2
  · norm_num
noncomputable def lO9 (e : ahQ g) (x : cZ) :
    cZ →L[ℝ] cZ →L[ℝ] ℝ :=
  (fderiv ℝ (ax0 e) x).smulRight (fderiv ℝ (ax0 e) x)
noncomputable def bJt (e : ahQ g) (s : ℝ)
    (x : cZ) : cZ →L[ℝ] cZ →L[ℝ] ℝ :=
  (1 - s) • g.jd x + s • lO9 e x
theorem fl0 (e : ahQ g) (s : ℝ)
    (x u v : cZ) :
    bJt e s x u v = (1 - s) * g.inner x u v +
      s * (fderiv ℝ (ax0 e) x u * fderiv ℝ (ax0 e) x v) := by
  simp only [bJt, lO9, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rfl
theorem wVd (e : ahQ g) :
    Qv ℝ ∞ (lO9 e) := by
  have hf : Qv ℝ ∞ (ax0 e) :=
    contMDiff_iff_contDiff.mp (dpU e)
  have hd := hf.fderiv_right (m := ∞) (by simp)
  exact hd.smulRight hd
theorem fVi (e : ahQ g) :
    Qv ℝ ∞ (fun z : ℝ × cZ => bJt e z.1 z.2) := by
  have : IsBoundedSMul ℝ (cZ →L[ℝ] cZ →L[ℝ] ℝ) :=
    NormedSpace.toIsBoundedSMul
      (𝕜 := ℝ) (E := cZ →L[ℝ] cZ →L[ℝ] ℝ)
  have hg : Qv ℝ ∞ g.jd :=
    contDiff_iff_contDiffAt.mpr g.afL
  exact ((contDiff_const.sub contDiff_fst).smul
    (hg.comp contDiff_snd)).add
      (contDiff_fst.smul ((wVd e).comp contDiff_snd))
theorem pva (e : ahQ g)
    {s : ℝ} (hs : s ∈ Ico 0 1) (x u : cZ) (hu : u ≠ 0) :
    0 < bJt e s x u u := by
  rw [fl0]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hs.2) (g.pos x u hu))
    (mul_nonneg hs.1 (mul_self_nonneg _))
noncomputable def cJF (e : ahQ g) (t : ℝ) :
    RiemannianMetric 3 cZ :=
  RiemannianMetric.cyF (bJt e (bTV t))
    ((fVi e).comp (contDiff_const.prodMk contDiff_id))
    (fun x u v => by rw [fl0, fl0,
      g.symm x u v]; ring)
    (pva e ⟨wVc t,
      lO8 t⟩)
theorem pvb (e : ahQ g) {t : ℝ}
    (ht : t ∈ Ico 0 1) (x u v : cZ) :
    (cJF e t).inner x u v = bJt e t x u v := by
  change bJt e (bTV t) x u v = _
  simp only [bTV, ht, if_true]
theorem pu7 (e : ahQ g) :
    cJF e 0 = g := by
  apply Bundle.ContMDiffRiemannianMetric.fVP
  intro x
  ext u v
  rw [pvb e (by norm_num), fl0]
  simp
theorem wVe (e : ahQ g) :
    RiemannianMetric.ahF (cJF e) (Ico 0 1) := by
  apply RiemannianMetric.evC (fun _ _ => rfl)
    (cJF e) (fun z => bJt e z.1 z.2)
  · have hmap : Qh (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × cZ) ∞
        (fun p : ℝ × cZ => (p.1, p.2)) :=
      contMDiff_fst.prodMk_space contMDiff_snd
    exact (fVi e).contDiffOn.contMDiffOn.comp
      hmap.contMDiffOn (fun _ hp => hp)
  · intro t ht x u v
    exact pvb e ht x u v
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace PoincareMT.nD
local notation "E3" => EuclideanSpace ℝ (Fin 3)
noncomputable def bTR (x : E3) : ℝ := 4 + x 0 ^ 2 + x 1 ^ 2
noncomputable def cno (x : E3) : ℝ :=
  16 / bTR x ^ 2
noncomputable def pvv : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj 0).smulRight (EuclideanSpace.proj 0) +
    (EuclideanSpace.proj 1).smulRight (EuclideanSpace.proj 1)
noncomputable def pvx : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj 2).smulRight (EuclideanSpace.proj 2)
noncomputable def btP (b : ℝ) (x : E3) :
    E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  (b * cno x) • pvv +
    pvx
theorem ewc (b : ℝ) (x u v : E3) :
    btP b x u v =
      b * cno x * (u 0 * v 0 + u 1 * v 1) + u 2 * v 2 := by
  simp only [btP, pvv,
    pvx, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rfl
theorem fl2 (x : E3) :
    0 < bTR x := by
  dsimp only [bTR]
  positivity
theorem wV8 (x : E3) : 0 < cno x :=
  div_pos (by norm_num) (sq_pos_of_pos (fl2 x))
theorem pvq : Qv ℝ ∞ cno := by
  have hd : Qv ℝ ∞ bTR := by
    change Qv ℝ ∞ (fun x : E3 => 4 + EuclideanSpace.proj 0 x ^ 2 +
      EuclideanSpace.proj 1 x ^ 2)
    fun_prop
  exact contDiff_const.div (hd.pow 2) (fun x =>
    (sq_pos_of_pos (fl2 x)).ne')
theorem pu6 :
    Qv ℝ ∞ (fun z : ℝ × E3 => btP z.1 z.2) := by
  have : IsBoundedSMul ℝ (E3 →L[ℝ] E3 →L[ℝ] ℝ) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := E3 →L[ℝ] E3 →L[ℝ] ℝ)
  exact (contDiff_fst.mul (pvq.comp contDiff_snd)).smul
    contDiff_const |>.add contDiff_const
theorem lMZ {b : ℝ} (hb : 0 < b)
    (x u : E3) (hu : u ≠ 0) : 0 < btP b x u u := by
  rw [ewc]
  have hc : 0 < b * cno x :=
    mul_pos hb (wV8 x)
  by_cases h0 : u 0 = 0
  · by_cases h1 : u 1 = 0
    · have h2 : u 2 ≠ 0 := by
        intro h2
        apply hu
        ext i
        fin_cases i <;> simp [h0, h1, h2]
      simpa [h0, h1, ← sq] using sq_pos_of_ne_zero h2
    · have hp : 0 < u 0 * u 0 + u 1 * u 1 := by nlinarith [sq_pos_of_ne_zero h1]
      exact add_pos_of_pos_of_nonneg (mul_pos hc hp) (mul_self_nonneg _)
  · have hp : 0 < u 0 * u 0 + u 1 * u 1 := by nlinarith [sq_pos_of_ne_zero h0]
    exact add_pos_of_pos_of_nonneg (mul_pos hc hp) (mul_self_nonneg _)
noncomputable def dEl (b : ℝ) (hb : 0 < b) : RiemannianMetric 3 E3 :=
  RiemannianMetric.cyF (btP b)
    (pu6.comp (contDiff_const.prodMk contDiff_id))
    (fun x u v => by simp only [ewc]; ring)
    (lMZ hb)
end PoincareMT.nD
end
section
open Set Topology Poincare.Gluing
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ}
abbrev bAY (e : ahQ g) (L : ℝ) :=
  bjs e (L + 1)
theorem bP4 (e : ahQ g)
    {L : ℝ} (hL : 1 < L) : Nonempty (bAY e L) := by
  let z : amy := ((e.inverse 0).1, 0)
  exact ⟨⟨e.coordinate z,
    (fVN e (L := L + 1) (by linarith)
      (z := z) (by simp [z])).mpr (by dsimp [z]; linarith)⟩⟩
noncomputable def bTX (e : ahQ g)
    {L : ℝ} (hL : 1 < L) :
    Qq (bAY e L) (bAY e L) := by
  let := bP4 e hL
  exact (fV2 e hL).dEy
    (bMA e (show 0 ≤ L + 1 by linarith))
theorem gGc (e : ahQ g)
    {L : ℝ} (hL : 1 < L) :
    (bTX e hL).source =
      (Subtype.val : bAY e L → cZ) ⁻¹' cbX e L := by
  let := bP4 e hL
  exact OpenPartialHomeomorph.pv9 (fV2 e hL)
    (bMA e (show 0 ≤ L + 1 by linarith))
    (lQu e hL)
theorem gGd (e : ahQ g)
    {L : ℝ} (hL : 1 < L) {x : bAY e L}
    (hx : (x : cZ) ∈ cbX e L) :
    ((bTX e hL x : bAY e L) : cZ) =
      cB3 e (2 * L) x := by
  let := bP4 e hL
  exact OpenPartialHomeomorph.wYe (fV2 e hL)
    (bMA e (show 0 ≤ L + 1 by linarith)) x
    (lQu e hL (jQA e hL hx))
theorem w0Q (e : ahQ g)
    {L : ℝ} (hL : 1 < L) :
    (bTX e hL).symm = bTX e hL := by
  let := bP4 e hL
  exact OpenPartialHomeomorph.wYg (fV2 e hL)
    (bMA e (show 0 ≤ L + 1 by linarith)) (w0B e hL)
theorem w0R (e : ahQ g)
    {L : ℝ} (hL : 1 < L) :
    IsClosed {p : bAY e L × bAY e L |
      p.1 ∈ (bTX e hL).source ∧ bTX e hL p.1 = p.2} := by
  have heq : {p : bAY e L × bAY e L |
      p.1 ∈ (bTX e hL).source ∧ bTX e hL p.1 = p.2} =
      (fun p : bAY e L × bAY e L =>
        ((p.1 : cZ), (p.2 : cZ))) ⁻¹'
          lQz e L := by
    ext p
    rw [mem_preimage, w0D e hL p.1.property p.2.property]
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [gGc]
    constructor
    · rintro ⟨hx, hxy⟩
      exact ⟨hx, (gGd e hL hx).symm.trans
        (congrArg Subtype.val hxy)⟩
    · rintro ⟨hx, hxy⟩
      exact ⟨hx, Subtype.ext ((gGd e hL hx).trans hxy)⟩
  rw [heq]
  exact (w0C e hL).isClosed.preimage
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
noncomputable def bGg (e : ahQ g)
    {L : ℝ} (hL : 1 < L) : avO (fun _ : Bool => bAY e L) :=
  irZ (bTX e hL) (w0Q e hL)
abbrev bJv (e : ahQ g) {L : ℝ} (hL : 1 < L) :=
  Quotient (bGg e hL).setoid
instance w0m (e : ahQ g)
    {L : ℝ} (hL : 1 < L) : T2Space (bJv e hL) :=
  (bGg e hL).ePa
    (wSd _ _ (w0R e hL))
instance afcN (e : ahQ g)
    {L : ℝ} (hL : 1 < L) : SecondCountableTopology (bJv e hL) :=
  (bGg e hL).gxI
theorem w0S (e : ahQ g)
    {L : ℝ} (hL : 1 < L) :
    Qt ((Subtype.val : bAY e L → cZ) ⁻¹'
      dUh e L) := by
  apply Subtype.isCompact_iff.mpr
  rw [image_preimage_eq_of_subset]
  · exact jP2 e (by linarith)
  · simpa only [Subtype.range_coe] using
      w0y e (show L < L + 1 by linarith)
theorem w0T (e : ahQ g)
    {L : ℝ} (hL : 1 < L) (x : bAY e L) :
    (x : cZ) ∈ dUh e L ∨
      x ∈ (bTX e hL).source ∧
      ((bTX e hL x : bAY e L) : cZ) ∈
        dUh e L := by
  by_cases hx : (x : cZ) ∈ dUh e L
  · exact Or.inl hx
  have ht : (x : cZ) ∈ e.coordinate '' (univ ×ˢ Ioi L) := not_not.mp hx
  obtain ⟨z, hz, hxz⟩ := ht
  have jG : L < z.2 := hz.2
  have hzpos : 0 ≤ z.2 := by linarith
  have j4 : z.2 < L + 1 :=
    (fVN e (L := L + 1) (by linarith) hzpos).mp
      (by rw [hxz]; exact x.property)
  have ad6 : (x : cZ) ∈ cbX e L :=
    ⟨z, ⟨mem_univ _, by linarith, j4⟩, hxz⟩
  refine Or.inr ⟨?_, ?_⟩
  · rw [gGc]
    exact ad6
  · rw [gGd e hL ad6, ← hxz,
      fV3 e (2 * L) hzpos]
    exact (w0x e (L := L) (by linarith)
      (z := (z.1, 2 * L - z.2)) (by dsimp only; linarith)).mpr
        (by dsimp only; linarith)
instance w0n (e : ahQ g)
    {L : ℝ} (hL : 1 < L) : CompactSpace (bJv e hL) :=
  wSe _ _ (w0S e hL)
    (w0T e hL)
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT.nD
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I K : mO} {S : ald n X time I}
  {D : ayA K} {M : Type v} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem pt2 (e : auf S D M)
    (g : aPa e) {A : Set ℝ} {clock : ℝ → ℝ} {gamma : ℝ → M}
    {s a : ℝ} (hs : s ∈ A) (hA : UniqueDiffWithinAt ℝ A s)
    (lB : HasDerivWithinAt clock a A s) (hmap : MapsTo clock A K.domain)
    (kN : MDifferentiableWithinAt (𝓘(ℝ, ℝ)) (𝓡 n) gamma A s) :
    mfderivWithin (𝓘(ℝ, ℝ)) (gI n)
      (fun r => e.tol9 (D.aD4 (clock r), gamma r)) A s 1 =
      a • S.ajt (e.tol9 (D.aD4 (clock s), gamma s)) +
        (g.abS (D.aD4 (clock s)) (gamma s)
          (mfderivWithin (𝓘(ℝ, ℝ)) (𝓡 n) gamma A s 1)).val := by
  have aam : MDifferentiableWithinAt (𝓘(ℝ, ℝ)) (𝓡∂ 1)
      (fun r => D.aD4 (clock r)) A s :=
    (D.dBt.mdifferentiableOn (by simp) _ (hmap hs)).comp s
      lB.hasFDerivWithinAt.hasMFDerivWithinAt.mdifferentiableWithinAt hmap
  have hpair := aam.prodMk kN
  have hd := mfderiv_comp_mfderivWithin s (e.smooth.mdifferentiableAt (by simp))
    hpair hA.uniqueMDiffWithinAt
  rw [mfderivWithin_prodMk aam kN hA.uniqueMDiffWithinAt] at hd
  have hv := congrArg (fun L : ℝ →L[ℝ] ahC n => L 1) hd
  change mfderivWithin (𝓘(ℝ, ℝ)) (gI n)
    (fun r => e.tol9 (D.aD4 (clock r), gamma r)) A s 1 =
    mfderiv (gI n) (gI n) e.tol9
      (D.aD4 (clock s), gamma s)
      (mfderivWithin (𝓘(ℝ, ℝ)) (𝓡∂ 1) (fun r => D.aD4 (clock r)) A s 1,
        mfderivWithin (𝓘(ℝ, ℝ)) (𝓡 n) gamma A s 1) at hv
  rw [wRX D hs hA lB hmap] at hv
  exact hv.trans (pua e g _ _ a _)
end PoincareMT.nD
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.ab9
variable {S : aew.{u}} {J : Set ℝ}
  (C : ab9 S J)
local instance : Qc C.limit.carrier.carrier := C.limit.carrier.topologicalSpace
local instance : Qd (Qa ℝ (Fin 3)) C.limit.carrier.carrier :=
  C.limit.carrier.chartedSpace
local instance : Qf (𝓡 3) ∞ C.limit.carrier.carrier := C.limit.carrier.isManifold
local instance : Qo C.limit.carrier.carrier := C.limit.carrier.measurableSpace
local instance : Qy C.limit.carrier.carrier := C.limit.carrier.borelSpace
local instance : T3Space C.limit.carrier.carrier := C.limit.carrier.t3Space
theorem wR5 (a : ℝ) (ha : 0 < a) :
    ∀ᶠ k : ℕ in atTop,
      m7 ((S.flow (C.subsequence k)).metric
        (S.base (C.subsequence k)).1) (S.aj2 (C.subsequence k) a) ≤
      ENNReal.ofReal (2 / Real.sqrt (S.scale (C.subsequence k))) ^ 3 *
        m7 (C.limit.flow.metric 0)
          ((C.limit.flow.metric 0).ball C.limit.base (2 * a)) := by
  let : ConnectedSpace C.limit.carrier.carrier := C.limit.connectedSpace
  let g := C.limit.flow.metric 0
  let : PseudoEMetricSpace C.limit.carrier.carrier := g.btQ
  let K := closure (g.ball C.limit.base (3 * a + 1))
  let V := g.ball C.limit.base (3 * a)
  have hK : Qt K := Proofs.M09.bri g
    (C.limit.complete 0 C.limit.zero_mem) C.limit.base (3 * a + 1)
  have hV : IsOpen V := isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have hVK : V ⊆ K := by
    intro x hx
    apply subset_closure
    exact hx.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have hAV : g.ball C.limit.base (2 * a) ⊆ V := by
    intro x hx
    exact hx.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  let h0 : ∀ k, 0 ∈ Icc (-C.exhaustion.time k) 0 :=
    fun k => ⟨neg_nonpos.mpr (C.exhaustion.af7 k).le, le_rfl⟩
  filter_upwards [C.jPe hK,
    C.pt7 a ha] with k hk hlocal
  apply (C.embedding k).wSk
    (C.exhaustion.ak0 k) (h0 k) (S.aez (C.subsequence k))
    g C.limit.base (C.ay7 k (h0 k)) hV (hVK.trans hk.1) hAV
  · intro x hx
    obtain ⟨y, hy, hy0, he⟩ := hlocal x hx
    exact ⟨y, hy, he⟩
  · intro x hx v
    exact (hk.2 x (hVK hx) v).2
end PoincareMT.ab9
end
section
set_option autoImplicit true
local notation:max D ".laplacian_nonneg_of_isLocalMin" =>
  PoincareMT.nD.Source.wNu D
set_option autoImplicit false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem wSa
    (g : ℝ → RiemannianMetric n M) (D : (t : ℝ) → aO (g t))
    {T N A C : ℝ} (hT : 0 < T) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (f v c : ℝ → M → ℝ) (rho : M → ℝ)
    (hf : Qp (Function.uncurry f) (Icc 0 T ×ˢ univ))
    (hsmooth : ∀ t ∈ Icc 0 T, Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f t))
    (hderiv : ∀ t ∈ Icc 0 T, ∀ x : M,
      HasDerivWithinAt (fun s => f s x) (v t x) (Icc 0 T) t)
    (oC : ∀ x : M, 0 ≤ f 0 x)
    (jG : ∀ t ∈ Icc 0 T, ∀ x : M, -N ≤ f t x)
    (hcoeff : ∀ t ∈ Icc 0 T, ∀ x : M, c t x ≤ A)
    (aoC : ∀ t ∈ Ioc 0 T, ∀ x : M,
      (D t).laplacian (f t) x + c t x * f t x ≤ v t x)
    (jD : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho) (bK3 : ∀ x : M, 1 ≤ rho x)
    (hcompact : ∀ R : ℝ, Qt {x : M | rho x ≤ R})
    (ab7 : ∀ t ∈ Icc 0 T, ∀ x : M, (D t).laplacian rho x ≤ C * rho x) :
    ∀ t ∈ Icc 0 T, ∀ x : M, 0 ≤ f t x := by
  intro t ht x
  by_contra hbad
  have hneg : f t x < 0 := lt_of_not_ge hbad
  let L := C + A
  have hL : 0 ≤ L := add_nonneg hC hA
  let eps := -f t x / (2 * Real.exp (L * t) * rho x)
  have oQ : 0 < eps := div_pos (neg_pos.mpr hneg)
    (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (lt_of_lt_of_le zero_lt_one (bK3 x)))
  let R := max (rho x + 1) (N / eps + 1)
  let K : Set M := {y | rho y ≤ R}
  have hxK : x ∈ K := by
    exact (le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1)).trans (le_max_left _ _)
  have dQm : N < eps * R := by
    have h := mul_le_mul_of_nonneg_left (le_max_right (rho x + 1) (N / eps + 1)) oQ.le
    have irW : eps * (N / eps) = N := by field_simp
    dsimp only [R]
    rw [mul_add, irW, mul_one] at h
    linarith
  let w := fun s y => f s y + eps * Real.exp (L * s) * rho y
  let velocity := fun s y => v s y + eps * Real.exp (L * s) * L * rho y
  have hw : Qp (Function.uncurry w) (Icc 0 T ×ˢ K) := by
    apply (hf.mono (prod_mono (Subset.refl _) (subset_univ K))).add
    exact ((continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).mul
      (jD.continuous.comp continuous_snd)).continuousOn
  have hdw : ∀ s ∈ Icc 0 T, ∀ y ∈ K,
      HasDerivWithinAt (fun r => w r y) (velocity s y) (Icc 0 T) s := by
    intro s hs y _hy
    have eHS := ((hasDerivAt_id s).const_mul L).exp
    have hb := ((eHS.const_mul eps).mul_const (rho y)).hasDerivWithinAt (s := Icc 0 T)
    convert! (hderiv s hs y).add hb using 1
    simp only [id_eq, mul_one]
    ring
  have fVr (y : M) (_hy : y ∈ K) : 0 ≤ w 0 y := by
    have hterm := mul_nonneg oQ.le (le_trans zero_le_one (bK3 y))
    simpa only [w, mul_zero, Real.exp_zero, mul_one] using add_nonneg (oC y) hterm
  have dRv : ∀ s ∈ Ioc 0 T, ∀ y ∈ K,
      (∀ z ∈ K, w s y ≤ w s z) → w s y < 0 → -(-A) * w s y ≤ velocity s y := by
    intro s hs y hy hmin dbE
    have hsJ : s ∈ Icc 0 T := ⟨hs.1.le, hs.2⟩
    have hexp : 1 ≤ Real.exp (L * s) := Real.one_le_exp (mul_nonneg hL hs.1.le)
    have pt8 : 0 ≤ rho y := le_trans zero_le_one (bK3 y)
    have he : 0 ≤ eps * Real.exp (L * s) := mul_nonneg oQ.le (Real.exp_nonneg _)
    have hylt : rho y < R := by
      by_contra h
      have bz9 : R ≤ rho y := le_of_not_gt h
      have h1 := mul_le_mul_of_nonneg_left bz9 oQ.le
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp oQ.le) pt8
      have h3 := jG s hsJ y
      dsimp only [w] at dbE
      nlinarith
    have hlocal : IsLocalMin (w s) y := by
      have hopen : IsOpen {z : M | rho z < R} := isOpen_lt jD.continuous continuous_const
      filter_upwards [hopen.mem_nhds hylt] with z hz
      exact hmin z (le_of_lt hz)
    have cYs : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun z => (eps * Real.exp (L * s)) * rho z) := by
      exact (contDiff_const.mul contDiff_id).contMDiff.comp jD
    have wSb : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (w s) := (hsmooth s hsJ).add cYs
    have wSc := (D s).laplacian_nonneg_of_isLocalMin (wSb y) hlocal
    have lOi : (D s).laplacian (w s) y = (D s).laplacian (f s) y +
        eps * Real.exp (L * s) * (D s).laplacian rho y := by
      rw [show w s = fun z => f s z + (eps * Real.exp (L * s)) * rho z from rfl,
        (D s).laplacian_add (hsmooth s hsJ) cYs,
        (D s).beZ]
    rw [lOi] at wSc
    have aQ9 := aoC s hs y
    have avZ := mul_le_mul_of_nonneg_left (ab7 s hsJ y) he
    have afcC := mul_le_mul_of_nonneg_left (hcoeff s hsJ y) (mul_nonneg he pt8)
    have afcD := mul_le_mul_of_nonpos_right (hcoeff s hsJ y) dbE.le
    dsimp only [velocity, w, L] at *
    nlinarith
  have hnonneg := M04.jPC (hcompact R)
    (K := -A) hT w velocity hw hdw dRv fVr t ht x hxK
  have heq : eps * Real.exp (L * t) * rho x = -f t x / 2 := by
    have lOc : rho x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (bK3 x))
    dsimp only [eps]
    field_simp [lOc]
  dsimp only [w] at hnonneg
  rw [heq] at hnonneg
  linarith
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.nD
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem wSt {T tau : ℝ} {x y : G.Point}
    (p : zH G T 0 tau x y) (S : agU G p)
    (E : ahK G S.curve (nU 0 tau) S.zP)
    (aCz : ∀ s ∈ nU 0 tau, ∀ W,
      aCy G S E s W = 0) :
    ∃ Z : G.Horizontal x, Nonempty (aIj G T tau x y Z) := by
  have hzero : 0 ∈ nU 0 tau := by
    simpa only [nU, Real.sqrt_zero, Set.mem_Icc] using
      (show 0 ≤ (0 : ℝ) ∧ 0 ≤ Real.sqrt tau from ⟨le_rfl, Real.sqrt_nonneg _⟩)
  have h : S.curve 0 = x := (S.agrees 0 hzero).trans (by simpa using p.aTy)
  let V : G.Horizontal x := h ▸ S.zP 0
  refine ⟨(1 / 2 : ℝ) • V, ⟨{
    path := p
    adZ := S
    extension := E
    euler := aCz
    bSZ := ⟨h, ?_⟩ }⟩⟩
  change V = (2 : ℝ) • ((1 / 2 : ℝ) • V)
  rw [smul_smul]
  norm_num
end PoincareMT.nD
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ}
def aoG (e : ahQ g) : Set cZ :=
  e.coordinate '' (univ ×ˢ Ioo (3 : ℝ) 5)
def isp (e : ahQ g) : Set cZ :=
  e.coordinate '' (univ ×ˢ ({4} : Set ℝ))
theorem aj6 (e : ahQ g) :
    IsOpen (aoG e) :=
  ebD e (isOpen_univ.prod isOpen_Ioo)
    (fun _ hz => (by norm_num : (0 : ℝ) < 3).trans hz.2.1)
theorem lOZ (e : ahQ g) :
    Qt (isp e) := by
  apply (isCompact_univ.prod (isCompact_singleton (x := (4 : ℝ)))).image_of_continuousOn
  apply e.av5.continuousOn.mono
  intro z hz
  have hh : z.2 = 4 := hz.2
  refine ⟨mem_univ _, ?_⟩
  change -e.collar < z.2
  rw [hh]
  linarith [e.bm3]
theorem lO0 (e : ahQ g) :
    isp e ⊆ aoG e := by
  apply image_mono
  rintro z ⟨_, hz⟩
  have hh : z.2 = 4 := hz
  exact ⟨mem_univ _, by rw [hh]; norm_num⟩
theorem lO1 (e : ahQ g)
    {s : ℝ} (hs : 3 ≤ s) :
    Qi (𝓡 3) (𝓡 3) ∞ (amH e (s - 4)) (aoG e) := by
  rintro _ ⟨z, hz, rfl⟩
  have ju : 3 < z.2 := hz.2.1
  have h := flZ e (s - 4)
    (show 0 < z.2 by linarith) (show 0 < z.2 + (s - 4) by linarith)
  exact h.contMDiffWithinAt
theorem jP0 (e : ahQ g) {s : ℝ} (hs : 3 ≤ s)
    {x : cZ} (hx : x ∈ aoG e)
    (u v : Qb (𝓡 3) x) :
    g.inner x u v = g.inner (amH e (s - 4) x)
      (mfderiv (𝓡 3) (𝓡 3) (amH e (s - 4)) x u)
      (mfderiv (𝓡 3) (𝓡 3) (amH e (s - 4)) x v) := by
  obtain ⟨z, hz, rfl⟩ := hx
  have hh : 3 < z.2 := hz.2.1
  exact jP1 e (s - 4) (by linarith) (by linarith) u v
set_option backward.isDefEq.respectTransparency false in
theorem pu3 (e : ahQ g)
    {s : ℝ} (hs : 3 ≤ s) {x : cZ} (hx : x ∈ aoG e) :
    (mfderiv (𝓡 3) (𝓡 3) (amH e (s - 4)) x).IsInvertible := by
  have hbij := g.aXJ g x
    (fun u v => (jP0 e hs hx u v).symm)
  let L : cZ →L[ℝ] cZ :=
    mfderiv (𝓡 3) (𝓡 3) (amH e (s - 4)) x
  change L.IsInvertible
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hbij.1)
    (LinearMap.range_eq_top.mpr hbij.2), rfl⟩
theorem lO2 (e : ahQ g)
    {s : ℝ} (hs : 3 ≤ s) {x : cZ} (hx : x ∈ aoG e) :
    ax0 e (amH e (s - 4) x) - (s - 4) = ax0 e x := by
  obtain ⟨z, hz, rfl⟩ := hx
  have hh : 3 < z.2 := hz.2.1
  rw [bPY e (s - 4) (by linarith),
    fVM e (show 2 ≤ z.2 + (s - 4) by linarith),
    fVM e (by linarith)]
  dsimp only
  ring
theorem lO3 (e : ahQ g)
    (z : amy) :
    ∃ x ∈ isp e,
      amH e (z.2 - 4) x = e.coordinate z := by
  refine ⟨e.coordinate (z.1, 4), ⟨(z.1, 4), ⟨mem_univ _, rfl⟩, rfl⟩, ?_⟩
  rw [bPY e (z.2 - 4) (by norm_num)]
  congr 1
  ext <;> simp
end PoincareMT.nD
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
set_option backward.isDefEq.respectTransparency false in
theorem eT0
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (f : Qa ℝ (Fin n) → M)
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {p : Qa ℝ (Fin n)} (hp : p ∈ U)
    (hf : Qi (𝓡 n) (𝓡 n) ∞ f U)
    (hi : ∀ x ∈ U, Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x)) :
    ∃ (g' : RiemannianMetric n (Qa ℝ (Fin n)))
      (_D : aO g') (V : Set (Qa ℝ (Fin n))),
      IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
        ∀ x ∈ V, g'.jd x = g.c7 f x := by
  apply aIZ hU hp (g.c7 f)
  · intro x hx
    exact (g.aii
      ((hf x hx).contMDiffAt (hU.mem_nhds hx))).contDiffWithinAt
  · intro x hx v w
    exact g.symm (f x) _ _
  · intro x hx v hv
    apply g.pos (f x)
    intro hzero
    apply hv
    apply hi x hx
    rw [map_zero]
    convert! hzero using 1
end PoincareMT.RiemannianMetric
end
section
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH (gFI)
end PoincareMT.M04
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (d7Y)
end PoincareMT.Proofs.M03
end
section
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH (ljq)
end PoincareMT.M04
namespace PoincareMT.M04
export PoincareMT.aaH (c0D)
end PoincareMT.M04
namespace PoincareMT.M04
export PoincareMT.aaH (ffU)
end PoincareMT.M04
end
section
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH (icc)
end PoincareMT.M04
end
section
open scoped Manifold ContDiff
namespace PoincareMT.nD
theorem jQi (a r : ℝ) :
    bP2 a r * r ^ 2 = 1 - blc a r := by
  by_cases hr : r = 0
  · simp [hr, blc]
  · rw [bP2, if_neg hr]
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hr)
theorem wXB {a : ℝ} (ha : 0 ≤ a)
    (hapi : a ≤ Real.pi / 2) (x v : cZ) :
    aXt a x v v ≤ ‖v‖ ^ 2 := by
  have hcs := real_inner_mul_inner_self_le x v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
  have abK := mul_le_mul_of_nonneg_left hcs
    (lPz ha hapi (norm_nonneg x))
  have hid := congrArg (fun q : ℝ => q * ‖v‖ ^ 2)
    (jQi a ‖x‖)
  rw [ebH, real_inner_self_eq_norm_sq]
  nlinarith only [abK, hid]
theorem wXp {a : ℝ} (ha : 0 ≤ a)
    (hapi : a ≤ Real.pi / 2) (x v : cZ) :
    (inner ℝ x v) ^ 2 ≤ ‖x‖ ^ 2 * aXt a x v v := by
  have hcs := real_inner_mul_inner_self_le x v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
  have abK := mul_le_mul_of_nonneg_left hcs
    (jQf ha hapi (norm_nonneg x)).le
  have hid := congrArg (fun q : ℝ => q * (inner ℝ x v) ^ 2)
    (jQi a ‖x‖)
  rw [ebH, real_inner_self_eq_norm_sq]
  nlinarith only [abK, hid]
theorem wXu {a : ℝ} (ha : 0 < a)
    (hapi : a ≤ Real.pi / 2) (x v : cZ) :
    (bDk a ha hapi).cV x v ≤ ‖v‖ := by
  change Real.sqrt (aXt a x v v) ≤ ‖v‖
  exact (Real.sqrt_le_left (norm_nonneg v)).mpr
    (wXB ha.le hapi x v)
end PoincareMT.nD
end
section
open Matrix
open scoped Manifold ContDiff
namespace PoincareMT.nD
theorem fl4 (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u v : cZ) :
    inner ℝ (aav A u) (aav A v) = inner ℝ u v := by
  have hA : A.1.transpose * A.1 = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp A.2).1
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (A.1 *ᵥ WithLp.ofLp v) ⬝ᵥ (A.1 *ᵥ WithLp.ofLp u) =
    WithLp.ofLp v ⬝ᵥ WithLp.ofLp u
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose A.1 (WithLp.ofLp v),
    Matrix.vecMul_vecMul, hA, Matrix.vecMul_one]
noncomputable def eT7 (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    cZ →ₗᵢ[ℝ] cZ :=
  (Matrix.toLpLin 2 2 A.1).isometryOfInner (fl4 A)
theorem cJG (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : cZ) :
    mfderiv (𝓡 3) (𝓡 3) (aav A) x =
      (eT7 A).toContinuousLinearMap := by
  rw [mfderiv_eq_fderiv]
  exact (eT7 A).toContinuousLinearMap.fderiv
theorem wWF (a : ℝ) (ha : 0 < a)
    (hapi : a ≤ Real.pi / 2) (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : cZ) (u v : Qb (𝓡 3) x) :
    (bDk a ha hapi).inner (aav A x)
      (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
      (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) =
        (bDk a ha hapi).inner x u v := by
  rw [cJG]
  exact wWG a (eT7 A) x u v
end PoincareMT.nD
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nD
theorem wPp
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M]
    {U Y : Set M} {f : M → ℝ} {x : M}
    (hU : IsOpen U) (hx : x ∈ U)
    (hsub : ∀ y ∈ U, y ∈ Y ↔ f y ≤ 0) (hzero : f x = 0)
    (hc : Qp f U) (hf : Qe (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (hd : mvfderiv (𝓡 n) f x ≠ 0) : x ∈ closure (interior Y) := by
  have iJ : x ∈ closure (U ∩ {y | f y < 0}) := by
    by_contra hnot
    have hn : ∀ᶠ y in 𝓝 x, y ∉ closure (U ∩ {z | f z < 0}) :=
      isClosed_closure.isOpen_compl.mem_nhds hnot
    have hmin : IsLocalMin f x := by
      filter_upwards [hU.mem_nhds hx, hn] with y hy hny
      rw [hzero]
      exact le_of_not_gt (fun hlt => hny (subset_closure ⟨hy, hlt⟩))
    exact hd (M10.lNj hf hmin)
  apply closure_mono (t := interior Y) ?_ iJ
  rintro y ⟨hy, hfy⟩
  apply mem_interior_iff_mem_nhds.mpr
  have hfn : ∀ᶠ z in 𝓝 y, f z < 0 :=
    ((hc y hy).continuousAt (hU.mem_nhds hy)) (isOpen_Iio.mem_nhds hfy)
  filter_upwards [hU.mem_nhds hy, hfn] with z hz hfz
  exact (hsub z hz).mpr hfz.le
end PoincareMT.nD
namespace PoincareMT.nJ
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qo M] [Qy M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : nJ g)
namespace brh
theorem irv : N.aa4 ⊆ closure N.core := by
  rw [N.ar6]
  intro x hx
  obtain ⟨U, f, hU, hxU, _, hsub, hzero, hf, d, _, hd⟩ :=
    N.bdR x hx
  apply nD.wPp hU hxU hsub hzero
    hf.continuousOn ((hf.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp))
  intro hz
  exact hd (by rw [hz]; rfl)
end brh
export brh (irv)
namespace brh
end brh
end PoincareMT.nJ
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem cnq {z : e8}
    (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    N.dD (N.cO z) = z := by
  let z' : axX N.epsilon := (z.1, ⟨z.2, hz⟩)
  have h := N.dD_left z'
  rw [N.cO_eq] at h
  exact h
theorem a4z {z : e8}
    (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) : N.cO z ∈ N.carrier := by
  let z' : axX N.epsilon := (z.1, ⟨z.2, hz⟩)
  rw [← N.cO_eq z']
  exact (N.coordinate z').property
def fU9 (epsilon : ℝ) : Set M :=
  N.carrier ∩ N.dD ⁻¹' (univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹)
theorem wPO (epsilon : ℝ) : IsOpen (N.fU9 epsilon) :=
  N.afX.continuousOn.isOpen_inter_preimage N.rO
    (isOpen_univ.prod isOpen_Ioo)
namespace brh
noncomputable def restrictedCoordinate {epsilon : ℝ} (h : N.epsilon ≤ epsilon) :
    axX epsilon ≃ₜ N.fU9 epsilon := by
  have hinv : epsilon⁻¹ ≤ N.epsilon⁻¹ := inv_anti₀ N.epsilon_pos h
  let inc : axX epsilon → axX N.epsilon := fun z =>
    (z.1, ⟨z.2, lt_of_le_of_lt (neg_le_neg hinv) z.2.property.1,
      z.2.property.2.trans_le hinv⟩)
  have hinc : Ql inc :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  have hmap (z : axX epsilon) :
      (N.coordinate (inc z) : M) ∈ N.fU9 epsilon := by
    refine ⟨(N.coordinate (inc z)).property, mem_univ _, ?_⟩
    rw [N.dD_left]
    exact z.2.property
  have dcX : Ql (fun x : N.fU9 epsilon =>
      N.dD (x : M)) :=
    N.afX.continuousOn.comp_continuous continuous_subtype_val
      (fun x => x.property.1)
  refine {
    toFun := fun z => ⟨N.coordinate (inc z), hmap z⟩
    invFun := fun x => ((N.dD x).1,
      ⟨(N.dD x).2, x.property.2.2⟩)
    left_inv := ?_
    right_inv := ?_
    continuous_toFun :=
      (continuous_subtype_val.comp (N.coordinate.continuous.comp hinc)).subtype_mk _
    continuous_invFun := dcX.fst.prodMk (dcX.snd.subtype_mk _)
  }
  · intro z
    have hz := N.dD_left (inc z)
    apply Prod.ext
    · exact congrArg (fun y : e8 => y.1) hz
    · apply Subtype.ext
      exact congrArg (fun y : e8 => y.2) hz
  · intro x
    apply Subtype.ext
    exact congrArg (fun y : N.carrier => (y : M))
      (N.dD_right x x.property.1)
end brh
local notation "N.restrictedCoordinate" => brh.restrictedCoordinate N
noncomputable def restrict {epsilon : ℝ} (h : N.epsilon ≤ epsilon)
    (hepsilon : epsilon < 1 / 2) : d9 g where
  epsilon := epsilon
  epsilon_pos := N.epsilon_pos.trans_le h
  aiJ := hepsilon
  scale := N.scale
  iO := N.iO
  center := N.center
  connection := N.connection
  aiy := N.aiy
  aye := N.aye
  carrier := N.fU9 epsilon
  rO := N.wPO epsilon
  coordinate := N.restrictedCoordinate h
  cO := N.cO
  cO_eq := fun z => N.cO_eq _
  acz := N.acz.mono (by
    have hinv := inv_anti₀ N.epsilon_pos h
    intro z hz
    exact ⟨hz.1, lt_of_le_of_lt (neg_le_neg hinv) hz.2.1, hz.2.2.trans_le hinv⟩)
  dD := N.dD
  aa3 := fun _ hx => hx.2
  dD_left := fun z => N.dD_left _
  dD_right := fun x hx => (N.restrictedCoordinate h).apply_symm_apply ⟨x, hx⟩
  afX := N.afX.mono inter_subset_left
  lK := N.lK
  amF := N.amF
  aay := N.aay
  abQ := by
    intro x hx
    refine ⟨N.abQ hx, mem_univ _, ?_⟩
    obtain ⟨z, hz, rfl⟩ := N.amF ▸ hx
    have hz0 : z.2 = 0 := hz.2
    have hpos := inv_pos.mpr (N.epsilon_pos.trans_le h)
    rw [N.cnq (by
      rw [hz0]
      exact ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩), hz0]
    exact ⟨neg_neg_of_pos hpos, hpos⟩
  aj0 := ⟨N.aj0.close.dT6 N.epsilon_pos h (by norm_num)⟩
end PoincareMT.d9
namespace PoincareMT.amh
end PoincareMT.amh
end
section
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
theorem dT4 {m : ℕ∞ω} (u : ℝ)
    (q : aZ) (a b : Fin 3) :
    Qv ℝ m (fun p : n6 =>
      ab6 u (chartAt E₂ q) p a b) := by
  have hf : Qv ℝ m (fun p : n6 =>
      2 * (1 - u) * (16 / (‖p.1‖ ^ 2 + 4) ^ 2)) :=
    contDiff_const.mul (contDiff_const.div
      ((((contDiff_norm_sq ℝ).comp contDiff_fst).add contDiff_const).pow 2)
      (fun _ => by positivity))
  simp only [ewj, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst b
    fin_cases a
    · exact hf
    · exact hf
    · exact contDiff_const
  · simp only [if_neg hab]
    exact contDiff_const
theorem wPY {u : ℝ} (hu : u < 1)
    (q : aZ) (p : n6) :
    (ab6 u (chartAt E₂ q) p).det ≠ 0 := by
  rw [ewj, Matrix.det_diagonal]
  have hp : 0 < 2 * (1 - u) * (16 / (‖p.1‖ ^ 2 + 4) ^ 2) := by positivity
  apply (Finset.prod_pos fun i _ => ?_).ne'
  fin_cases i
  · exact hp
  · exact hp
  · norm_num
theorem jPb {m : ℕ∞ω} {u : ℝ}
    (hu : u < 1) (q : aZ) (a b d : Fin 3) :
    Qv ℝ m (fun p : n6 =>
      akc u (chartAt E₂ q) p a b d) := by
  have hinv (i j : Fin 3) : Qv ℝ m (fun p : n6 =>
      (ab6 u (chartAt E₂ q) p)⁻¹ i j) := by
    apply contDiffOn_univ.mp
    exact ContDiffOn.psX
      (fun l k => (dT4 (m := m) u q l k).contDiffOn)
      (fun p _ => wPY hu q p) i j
  have hd (i j k : Fin 3) : Qv ℝ m (fun p : n6 =>
      fderiv ℝ (fun y => ab6 u (chartAt E₂ q) y i j) p
        (oK k)) :=
    ((dT4 (m := m + 1) u q i j).fderiv_right
      (m := m) le_rfl).clm_apply contDiff_const
  unfold akc
  exact contDiff_const.mul (ContDiff.sum fun j _ =>
    (hinv a j).mul (((hd d j b).add (hd b j d)).sub (hd b d j)))
theorem wPZ (u : ℝ) (q q' : aZ) :
    akc u (chartAt E₂ q) =
      akc u (chartAt E₂ q') := by
  funext p a b d
  simp only [akc, ewj]
theorem wP0 {u : ℝ} (hu : u < 1)
    {K : Set n6} (hK : Qt K) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ q : aZ, ∀ x ∈ K, ∀ j ≤ N,
      ∀ a b d : Fin 3, ‖iteratedFDeriv ℝ j (fun y =>
        akc u (chartAt E₂ q) y a b d) x‖ ≤ D := by
  classical
  let q₀ : aZ := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hb (i : Fin (N + 1) × Fin 3 × Fin 3 × Fin 3) : ∃ C : ℝ,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ i.1.val (fun y =>
        akc u (chartAt E₂ q₀) y i.2.1 i.2.2.1 i.2.2.2) x‖ ≤ C := by
    apply hK.exists_bound_of_continuousOn
    have hs := jPb (m := ∞)
      hu q₀ i.2.1 i.2.2.1 i.2.2.2
    exact (hs.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  choose C hC using hb
  let D : ℝ := ∑ i : Fin (N + 1) × Fin 3 × Fin 3 × Fin 3, max (C i) 0
  refine ⟨D, Finset.sum_nonneg (fun _ _ => le_max_right _ _), ?_⟩
  intro q x hx j hj a b d
  rw [wPZ u q q₀]
  let i : Fin (N + 1) × Fin 3 × Fin 3 × Fin 3 :=
    (⟨j, Nat.lt_succ_of_le hj⟩, a, b, d)
  exact (hC i x hx).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ i)))
theorem wP1 (s u : ℝ)
    (q : aZ) (p : n6) (j : ℕ) (a b d : Fin 3) :
    iteratedFDeriv ℝ j (fun y => akc u (chartAt E₂ q) y a b d)
        (p + (0, s)) =
      iteratedFDeriv ℝ j (fun y => akc u (chartAt E₂ q) y a b d) p := by
  rw [← iteratedFDeriv_comp_add_right j (0, s)]
  congr 1
  funext y
  exact fTl s u _ y a b d
theorem psC
    {u : ℝ} (hu : u < 1) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : aZ) (s : ℝ), ∀ j ≤ N,
      ∀ a b d : Fin 3, ‖iteratedFDeriv ℝ j (fun y =>
        akc u (chartAt E₂ q) y a b d) (chartAt E₂ q q, s)‖ ≤ D := by
  obtain ⟨D, hD, hDb⟩ := wP0
    hu (isCompact_singleton (x := (0 : n6))) N
  refine ⟨D, hD, ?_⟩
  intro q s j hj a b d
  rw [aVm]
  have he := wP1 s u q 0 j a b d
  simpa only [zero_add] using
    (congrArg norm he).le.trans (hDb q 0 (mem_singleton _) j hj a b d)
end PoincareMT.nD
end
section
universe u
namespace PoincareMT
structure u7y : Prop where
  m04 : kD.{u}
  m25 : Nonempty (aKf.{u})
end PoincareMT
end
section
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.rH
theorem lKQ (F : kW.{u})
    {t : ℝ} (ht : t ∈ F.vO) :
    ∃ a b : ℝ, a < t ∧ t < b ∧
      ∀ s ∈ F.lG, s ∈ Ioo a b → s = t := by
  obtain ⟨d, hd, hfinite⟩ := F.eTc t ht
  have hcomp : ((F.lG ∩ Ioo (t - d) (t + d)) \ {t})ᶜ ∈ 𝓝 t :=
    (hfinite.sdiff.isClosed.isOpen_compl).mem_nhds (by simp)
  have htime : Ioo (t - d) (t + d) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨a, b, ⟨hat, htb⟩, hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hcomp htime)
  refine ⟨a, b, hat, htb, ?_⟩
  intro s hs hsI
  have h := hsub hsI
  by_contra hne
  exact h.1 ⟨⟨hs, h.2⟩, hne⟩
theorem dpK (F : kW.{u})
    {t H : ℝ} (ht : t ∈ F.vO) (htH : t < H) :
    ∃ b : ℝ, t < b ∧ b < H ∧ Disjoint F.lG (Ioc t b) := by
  obtain ⟨a, z, hat, htz, hlocal⟩ := lKQ F ht
  let b := (t + min H z) / 2
  have htmin : t < min H z := lt_min htH htz
  have htb : t < b := by dsimp [b]; linarith
  have hbmin : b < min H z := by dsimp [b]; linarith
  refine ⟨b, htb, hbmin.trans_le (min_le_left _ _), Set.disjoint_left.mpr ?_⟩
  intro s hs hsI
  have hst := hlocal s hs ⟨hat.trans hsI.1, hsI.2.trans_lt
    (hbmin.trans_le (min_le_right _ _))⟩
  exact (ne_of_gt hsI.1) hst
theorem gEE (F : kW.{u})
    {l t h : ℝ} (ht : t ∈ F.vO) (hlt : l < t) (hth : t < h)
    (hnot : t ∉ F.lG) :
    ∃ a b : ℝ, l < a ∧ a < t ∧ t < b ∧ b < h ∧
      Disjoint F.lG (Icc a b) := by
  obtain ⟨u, v, hut, htv, hlocal⟩ := lKQ F ht
  let a := (max l u + t) / 2
  let b := (t + min h v) / 2
  have nW : max l u < t := max_lt hlt hut
  have tW : t < min h v := lt_min hth htv
  have hamax : max l u < a := by dsimp [a]; linarith
  have hat : a < t := by dsimp [a]; linarith
  have htb : t < b := by dsimp [b]; linarith
  have hbmin : b < min h v := by dsimp [b]; linarith
  refine ⟨a, b, (le_max_left _ _).trans_lt hamax, hat, htb,
    hbmin.trans_le (min_le_left _ _), Set.disjoint_left.mpr ?_⟩
  intro s hs hsI
  have hst := hlocal s hs ⟨((le_max_right _ _).trans_lt hamax).trans_le hsI.1,
    hsI.2.trans_lt (hbmin.trans_le (min_le_right _ _))⟩
  exact hnot (hst ▸ hs)
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
variable {X : Type u} [Qc X]
  [Qd (Qa ℝ (Fin 3)) X] [Qf (𝓡 3) ∞ X]
theorem wLd
    (g : RiemannianMetric 3 X) (D : aO g)
    (B : r6 3 X 2) {j k : ℕ} (hjk : j ≤ k) (x : X) :
    (g.acp (D.aaC
      (fun y v => B y v - g.inner y (v 0) (v 1)) j) x) ^ 2 ≤
      aYV g D B k x := by
  exact Finset.single_le_sum (fun l _ => sq_nonneg
    (g.acp (D.aaC
      (fun y v => B y v - g.inner y (v 0) (v 1)) l) x))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hjk))
theorem lLt
    (g : RiemannianMetric 3 X) (D : aO g)
    (B : r6 3 X 2) {j k : ℕ} (hjk : j ≤ k)
    {x : X} {eta : ℝ} (jh : 0 < eta)
    (nQ : aYV g D B k x < eta ^ 2) :
    g.acp (D.aaC
      (fun y v => B y v - g.inner y (v 0) (v 1)) j) x < eta := by
  exact (sq_lt_sq₀ (Real.sqrt_nonneg _) jh.le).mp
    ((wLd g D B hjk x).trans_lt nQ)
theorem azy.pqO
    {g₀ : k5} {S : l5.{u}}
    {g : RiemannianMetric 3 S.carrier} {tip : S.carrier} {scale eta : ℝ}
    (Q : azy g₀ S g tip scale eta)
    {x : cZ} (hx : x ∈ g₀.metric.ball 0 eta⁻¹)
    {j : ℕ} (hj : j ≤ ⌊eta⁻¹⌋₊) :
    g₀.metric.acp (g₀.connection.aaC
      (fun y v => scale⁻¹ ^ 2 * dcU g Q.map y v -
        g₀.metric.inner y (v 0) (v 1)) j) x < eta := by
  obtain ⟨bound, hbound, qO⟩ := Q.aX1
  exact lLt g₀.metric g₀.connection
    (fun y v => scale⁻¹ ^ 2 * dcU g Q.map y v) hj Q.aIP
    ((qO x hx).trans_lt hbound)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
variable {A B : l5.{u}} {U : Set A.carrier} {V : Set B.carrier}
theorem wMl (e : ak4 A B U V) :
    IsOpen (e.map '' interior U) := by
  have himage : e.map '' interior U ⊆ V := by
    exact (image_mono interior_subset).trans e.aoi.subset
  exact Poincare.ev4 isOpen_interior
    (e.agA.mono interior_subset) (e.yF.mono himage)
    (e.tA.mono interior_subset)
theorem prh (e : ak4 A B U V) :
    IsOpen (e.inverse '' interior V) := by
  have himage : e.inverse '' interior V ⊆ U := by
    exact (image_mono interior_subset).trans e.axZ.subset
  exact Poincare.ev4 isOpen_interior
    (e.yF.mono interior_subset) (e.agA.mono himage)
    (e.z7.mono interior_subset)
theorem prj (e : ak4 A B U V) :
    e.map '' interior U = interior V := by
  have hmap : e.map '' interior U ⊆ V := by
    exact (image_mono interior_subset).trans e.aoi.subset
  have hinv : e.inverse '' interior V ⊆ U := by
    exact (image_mono interior_subset).trans e.axZ.subset
  have wMm := interior_maximal hmap (wMl e)
  have wMn := interior_maximal hinv (prh e)
  refine subset_antisymm wMm ?_
  intro y hy
  exact ⟨e.inverse y, wMn (mem_image_of_mem _ hy), e.z7 (interior_subset hy)⟩
noncomputable def dTQ (e : ak4 A B U V) :
    PartialDiffeomorph (𝓡 3) (𝓡 3) A.carrier B.carrier ∞ where
  toFun := e.map
  invFun := e.inverse
  source := interior U
  target := interior V
  map_source' _ hx := prj e ▸ mem_image_of_mem e.map hx
  map_target' y hy := by
    have hsub : e.inverse '' interior V ⊆ U := by
      exact (image_mono interior_subset).trans e.axZ.subset
    exact interior_maximal hsub (prh e)
      (mem_image_of_mem _ hy)
  left_inv' _ hx := e.tA (interior_subset hx)
  right_inv' _ hy := e.z7 (interior_subset hy)
  open_source := isOpen_interior
  open_target := isOpen_interior
  contMDiffOn_toFun := e.agA.mono interior_subset
  contMDiffOn_invFun := e.yF.mono interior_subset
end PoincareMT.rH
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M02.Topology
export Poincare.Topology
  (cJA gEW)
end PoincareMT.Proofs.M02.Topology
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
private theorem zo4 {f : M → ℝ}
    (hf : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    vX (k := 2)
      (fun x v ↦ mvfderiv (𝓡 n) f x (v 0) * mvfderiv (𝓡 n) f x (v 1)) := by
  constructor
  · intro x
    refine ⟨{
      toFun := fun v ↦ mvfderiv (𝓡 n) f x (v 0) * mvfderiv (𝓡 n) f x (v 1)
      map_update_add' := ?_
      map_update_smul' := ?_ }, fun _ ↦ rfl⟩
    · intro _ v i a b
      fin_cases i <;> simp [map_add, add_mul, mul_add]
    · intro _ v i c a
      fin_cases i <;> simp [map_smul, mul_assoc, mul_left_comm]
  · intro U hU X hX
    exact ((fFx hf).2 U hU
      (fun _ ↦ X 0) (fun _ ↦ hX 0)).mul
      ((fFx hf).2 U hU
        (fun _ ↦ X 1) (fun _ ↦ hX 1))
private theorem zo5 {g : RiemannianMetric n M}
    (D : aO g) (f : M → ℝ) (x : M) :
    D.e4 x (D.gradient f x) (D.gradient f x) =
      ∑ i, ∑ j, D.e4 x (g.orthonormalBasis x i) (g.orthonormalBasis x j) *
        (mvfderiv (𝓡 n) f x (g.orthonormalBasis x i) *
          mvfderiv (𝓡 n) f x (g.orthonormalBasis x j)) := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  let B := ∑ k, D.a3N x (b k) (b k)
  have hB (u v : Qb (𝓡 n) x) : B u v = D.e4 x u v := by
    simp only [B, LinearMap.sum_apply,
      aO.bEt, aO.e4, b]
  have oR : (∑ i, mvfderiv (𝓡 n) f x (b i) • b i) = D.gradient f x := by
    have hinner (i) : inner ℝ (b i) (D.gradient f x) = mvfderiv (𝓡 n) f x (b i) := by
      change g.inner x (b i) (D.gradient f x) = _
      rw [g.symm, D.aha]
    have h := b.sum_repr (D.gradient f x)
    simpa only [OrthonormalBasis.repr_apply_apply, hinner] using h
  rw [← hB, ← oR]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum, hB]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
namespace bY
variable {J : Set ℝ}
theorem enr
    (F : bY n M J) {f : ℝ × M → ℝ} {df : M → ℝ}
    {t : ℝ} (ht : t ∈ interior J)
    (oD : ∀ s, Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y ↦ f (s, y)))
    (hreg : ∀ y, Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ f (t, y))
    (hdf : ∀ y, Qj (fun s ↦ f (s, y)) (df y) t) (x : M) :
    Qj
      (fun s ↦ (F.metric s).inner x
        ((F.connection s).gradient (fun y ↦ f (s, y)) x)
        ((F.connection s).gradient (fun y ↦ f (s, y)) x))
      (2 * (F.connection t).e4 x
          ((F.connection t).gradient (fun y ↦ f (t, y)) x)
          ((F.connection t).gradient (fun y ↦ f (t, y)) x) +
        2 * (F.metric t).inner x
          ((F.connection t).gradient (fun y ↦ f (t, y)) x)
          ((F.connection t).gradient df x)) t := by
  let T : ℝ → r6 n M 2 := fun s y v ↦
    mvfderiv (𝓡 n) (fun z ↦ f (s, z)) y (v 0) *
      mvfderiv (𝓡 n) (fun z ↦ f (s, z)) y (v 1)
  let W : ℝ → r6 n M 2 := fun _ y v ↦
    mvfderiv (𝓡 n) df y (v 0) * mvfderiv (𝓡 n) (fun z ↦ f (t, z)) y (v 1) +
      mvfderiv (𝓡 n) (fun z ↦ f (t, z)) y (v 0) * mvfderiv (𝓡 n) df y (v 1)
  have hW (v : Fin 2 → Qb (𝓡 n) x) :
      Qj (fun s ↦ T s x v) (W t x v) t :=
    (Poincare.Manifold.c64 (hreg x) hdf (v 0)).mul
      (Poincare.Manifold.c64 (hreg x) hdf (v 1))
  have h := F.dQH (T := T) (W := W) ht x
    (fun s ↦ zo4 (oD s)) hW (Fin.elim0)
  have htrace (s : ℝ) : (F.metric s).ak7 (T s) x Fin.elim0 =
      (F.metric s).inner x ((F.connection s).gradient (fun y ↦ f (s, y)) x)
        ((F.connection s).gradient (fun y ↦ f (s, y)) x) := by
    simpa only [RiemannianMetric.ak7, T, Fin.cons_zero, Fin.cons_one, pow_two] using
      ((F.connection s).d3p (fun y ↦ f (s, y)) x).symm
  simp_rw [htrace] at h
  apply h.congr_deriv
  simp only [RiemannianMetric.ak7, W, T, Fin.cons_zero, Fin.cons_one,
    Finset.sum_add_distrib]
  rw [(F.connection t).e9I,
    (F.connection t).e9I,
    ← zo5]
  rw [(F.metric t).symm x ((F.connection t).gradient df x)]
  ring
theorem mmY
    (F : bY n M J) {f : M × ℝ → ℝ} {t : ℝ}
    (ht : t ∈ interior J)
    (hf : Qi ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f (univ ×ˢ J))
    (x : M) :
    Qj
      (fun s ↦ (F.metric s).inner x
        ((F.connection s).gradient (fun y ↦ f (y, s)) x)
        ((F.connection s).gradient (fun y ↦ f (y, s)) x))
      (2 * (F.connection t).e4 x
          ((F.connection t).gradient (fun y ↦ f (y, t)) x)
          ((F.connection t).gradient (fun y ↦ f (y, t)) x) +
        2 * (F.metric t).inner x
          ((F.connection t).gradient (fun y ↦ f (y, t)) x)
          ((F.connection t).gradient (fun y ↦ deriv (fun s ↦ f (y, s)) t) x)) t := by
  classical
  let f' : ℝ × M → ℝ := fun p ↦ if p.1 ∈ J then f (p.2, p.1) else 0
  have iJ : J ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp ht
  have hsmooth (y : M) : Qg ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f (y, t) :=
    hf.contMDiffAt (prod_mem_nhds Filter.univ_mem iJ)
  have oD (s : ℝ) : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y ↦ f' (s, y)) := by
    by_cases hs : s ∈ J
    · have sO : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y ↦ f (y, s)) :=
        contMDiffOn_univ.mp (hf.comp
          (contMDiffOn_id.prodMk contMDiffOn_const) (fun y _ ↦ ⟨mem_univ y, hs⟩))
      simpa only [f', if_pos hs] using sO
    · simpa only [f', if_neg hs] using
        (contMDiff_const : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun _ : M ↦ (0 : ℝ)))
  have hreg (y : M) : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ f' (t, y) := by
    have hswap : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M ↦ f (p.2, p.1)) (t, y) :=
      (hsmooth y).comp_of_eq (contMDiffAt_snd.prodMk contMDiffAt_fst) rfl
    apply hswap.congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.tendsto.eventually iJ] with p hp
    exact if_pos hp
  have hdf (y : M) : Qj (fun s ↦ f' (s, y))
      (deriv (fun s ↦ f (y, s)) t) t := by
    have hs : Qg 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s ↦ f (y, s)) t :=
      (hsmooth y).comp t (contMDiffAt_const.prodMk contMDiffAt_id)
    apply (hs.contDiffAt.differentiableAt (by simp)).hasDerivAt.congr_of_eventuallyEq
    filter_upwards [iJ] with s hs
    exact if_pos hs
  have h := F.enr ht oD hreg hdf x
  have hft : (fun y ↦ f' (t, y)) = (fun y ↦ f (y, t)) := by
    funext y
    exact if_pos (interior_subset ht)
  rw [hft] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [iJ] with s hs
  simp only [f', if_pos hs]
end bY
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ}
lemma zo3
    (F : bY n M J) {f : ℝ × M → ℝ} {df : M → ℝ}
    {t : ℝ} (ht : t ∈ interior J)
    (oD : ∀ s, Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => f (s, y)))
    (hreg : ∀ y, Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ f (t, y))
    (hdf : ∀ y, Qj (fun s => f (s, y)) (df y) t)
    (x : M) (u v : Qb (𝓡 n) x) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    let A := deriv (fun s => (F.connection s).connection
      (FiberBundle.extend (Qa ℝ (Fin n)) v) x) t
    Qj (fun s => (F.connection s).k8 (fun y => f (s, y)) x u v)
      ((F.connection t).k8 df x u v -
        mvfderiv (𝓡 n) (fun y => f (t, y)) x (A u)) t := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let T : ℝ → r6 n M 1 := fun s => eJK (fun y => f (s, y))
  let W : ℝ → r6 n M 1 := fun _ => eJK df
  have h := F.jMV (T := T) (W := W) ht x
    (fun s => fFx (oD s))
    (fun y X hX => Poincare.Manifold.emB (hreg y) (hX 0))
    (fun y z => Poincare.Manifold.c64 (hreg y) hdf (z 0)) u ![v]
  simpa only [T, W, Matrix.Fin.cons_vecCons, Fin.sum_univ_one,
    ← aO.kP9,
    eJK, Function.update_self, Matrix.cons_val_zero] using h
end PoincareMT.bY
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ahq
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem yKe (N : d9 g) :
    IsConnected N.lK := by
  have hdim : 1 < Module.rank ℝ (Qa ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank]
    norm_num
  let : ConnectedSpace aZ :=
    Subtype.connectedSpace (isConnected_sphere hdim (0 : Qa ℝ (Fin 3))
      (by norm_num : (0 : ℝ) ≤ 1))
  rw [N.amF]
  refine ((isConnected_univ : IsConnected (univ : Set aZ)).prod
    isConnected_singleton).image N.cO ?_
  apply N.acz.continuousOn.mono
  rintro ⟨q, t⟩ ⟨hq, ht⟩
  have ht0 : t = 0 := mem_singleton_iff.mp ht
  subst t
  exact ⟨hq, neg_lt_zero.mpr (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
theorem l6r (N : d9 g) :
    (N.region (-N.epsilon⁻¹) 0).Nonempty := by
  have he : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  rw [← meH N (-N.epsilon⁻¹) 0 le_rfl he.le]
  apply Set.Nonempty.image
  refine ⟨((N.dD N.center).1, -N.epsilon⁻¹ / 2), mem_univ _, ?_⟩
  constructor <;> linarith
variable {g0 : k5} {K : agd}
  {P : aEX} {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
theorem p7d
    (E : amG g0 K P slice metric T) (i : Fin E.w6) :
    IsConnected (E.aaA.inverse '' (E.vP i).b9.lK) := by
  exact (yKe (E.vP i).b9).image
    E.aaA.inverse (E.aaA.yF.continuousOn.mono
      (subset_univ _))
theorem l6s
    (E : amG g0 K P slice metric T) (y : (slice T).carrier) :
    ∃ z ∈ E.at5, z ∈ connectedComponent y := by
  have hy : y ∈ E.at5 ∪ ⋃ i, (E.caps i).carrier := by
    rw [E.b13]
    exact mem_univ _
  rcases hy with hy | hy
  · exact ⟨y, hy, mem_connectedComponent⟩
  obtain ⟨i, hyi⟩ := mem_iUnion.mp hy
  obtain ⟨e⟩ := (E.ah7 i).gGO
  let : ConnectedSpace (E.ah7 i).output.carrier :=
    (e.trans Homeomorph.ulift).connectedSpace_iff.mpr inferInstance
  have hc : IsConnected (range (E.atJ i)) :=
    isConnected_range (E.bJh i).continuous
  have hyc : y ∈ range (E.atJ i) := by
    rw [← E.b6F i] at hyi
    obtain ⟨w, _, rfl⟩ := hyi
    exact mem_range_self _
  obtain ⟨a, ha⟩ := l6r (E.vP i).b9
  obtain ⟨x, hx, hxa⟩ := E.cSM i ha
  have hinv : E.aaA.inverse a ∈ E.acu := by
    rw [← hxa, E.aaA.tA (E.bjp hx)]
    exact hx
  refine ⟨E.atJ i ((E.ah7 i).collapse a), ?_,
    hc.subset_connectedComponent hyc (mem_range_self _)⟩
  rw [E.cJr i a ha]
  exact E.abT.aoi.subset (mem_image_of_mem _ hinv)
theorem p7e
    (E : amG g0 K P slice metric T) :
    Function.Surjective
      E.abT.agA.continuousOn.domRestrict.connectedComponentsMap := by
  intro c
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨z, hz, hzy⟩ := l6s E y
  rw [← E.abT.aoi] at hz
  obtain ⟨x, hx, hxz⟩ := hz
  refine ⟨ConnectedComponents.mk ⟨x, hx⟩, ?_⟩
  change ConnectedComponents.mk (E.abT.map x) = ConnectedComponents.mk y
  rw [hxz]
  exact ConnectedComponents.coe_eq_coe'.mpr hzy
theorem p7f
    (E : amG g0 K P slice metric T)
    [Finite (ConnectedComponents (slice E.kQ).carrier)] :
    Finite (ConnectedComponents E.acu) := by
  let : Qz (slice E.kQ).carrier :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) (slice E.kQ).carrier
  apply E.bq8.isClosed.yJJ
    (fun i => E.aaA.inverse '' (E.vP i).b9.lK)
    (fun i => (p7d E i).isPreconnected)
  · intro i x hx
    apply E.bq8.isClosed.frontier_subset
    rw [E.bm0]
    exact mem_iUnion.mpr ⟨i, hx⟩
  · exact E.bm0.subset
theorem yJC
    (E : amG g0 K P slice metric T)
    [Finite (ConnectedComponents (slice E.kQ).carrier)] :
    Nat.card (ConnectedComponents (slice T).carrier) ≤
      Nat.card (ConnectedComponents (slice E.kQ).carrier) + E.w6 := by
  let := p7f E
  let : Qz (slice E.kQ).carrier :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) (slice E.kQ).carrier
  have hpost := Nat.card_le_card_of_surjective
    E.abT.agA.continuousOn.domRestrict.connectedComponentsMap
    (p7e E)
  have hret := E.bq8.isClosed.yJK
    (fun i => E.aaA.inverse '' (E.vP i).b9.lK)
    (fun i => (p7d E i).isPreconnected)
    (fun i x hx => E.bq8.isClosed.frontier_subset
      (E.bm0.symm ▸ mem_iUnion.mpr ⟨i, hx⟩)) E.bm0.subset
  exact hpost.trans (by simpa using hret)
theorem yJB
    (E : amG g0 K P slice metric T)
    [Finite (ConnectedComponents (slice E.kQ).carrier)]
    (hzero : E.w6 = 0) (x : (slice E.kQ).carrier)
    (hx : connectedComponent x ⊆ E.acuᶜ) :
    Nat.card (ConnectedComponents (slice T).carrier) + 1 ≤
      Nat.card (ConnectedComponents (slice E.kQ).carrier) := by
  let := p7f E
  have hpost := Nat.card_le_card_of_surjective
    E.abT.agA.continuousOn.domRestrict.connectedComponentsMap
    (p7e E)
  have hclopen : IsClopen E.acu := by
    apply isClopen_iff_frontier_eq_empty.mpr
    apply subset_empty_iff.mp
    intro y hy
    rw [E.bm0] at hy
    obtain ⟨i, _⟩ := mem_iUnion.mp hy
    have hi := i.isLt
    omega
  exact Nat.add_one_le_iff.mpr
    (hpost.trans_lt (hclopen.yJM x hx))
end PoincareMT.ahq
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.ahq
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} (F : bY n M J)
theorem yJN
    (f : Qa ℝ (Fin n) → M) (x : Qa ℝ (Fin n)) :
    Qp (fun t => ahq.Measure.asc (F.metric t) f x) J := by
  intro t ht
  have a7E : ContinuousWithinAt (fun s => (fun i j : Fin n =>
      ahq.Measure.axQ (F.metric s) f x
        (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j))) J t :=
    continuousWithinAt_pi.mpr fun i => continuousWithinAt_pi.mpr fun j =>
      (F.equation t ht (f x)
        (mfderiv (𝓡 n) (𝓡 n) f x (EuclideanSpace.basisFun (Fin n) ℝ i))
        (mfderiv (𝓡 n) (𝓡 n) f x
          (EuclideanSpace.basisFun (Fin n) ℝ j))).continuousWithinAt
  exact Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
    (continuous_id.matrix_det.continuousAt.comp_continuousWithinAt a7E)
set_option backward.isDefEq.respectTransparency false in
theorem yJO
    (f : Qa ℝ (Fin n) → M) (x : Qa ℝ (Fin n))
    (hD : Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x))
    {t : ℝ} (ht : J ∈ 𝓝 t) :
    Qj (fun s => ahq.Measure.asc (F.metric s) f x)
      (-(F.connection t).aF (f x) *
        ahq.Measure.asc (F.metric t) f x) t := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let D : Qa ℝ (Fin n) ≃L[ℝ] Qb (𝓡 n) (f x) :=
    LinearEquiv.toContinuousLinearEquiv
      (LinearEquiv.ofBijective (mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap hD)
  let C := (ahq.Measure.apY (F.metric t) (f x)).toContinuousLinearEquiv.trans
    D.symm
  have hC (v : Qa ℝ (Fin n)) :
      mfderiv (𝓡 n) (𝓡 n) f x (C v) = ahq.Measure.apY (F.metric t) (f x) v := by
    change D (C v) = _
    simp only [C, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.apply_symm_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  let A : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s => fun i j =>
    ahq.Measure.axQ (F.metric s) f x
      (C (EuclideanSpace.basisFun (Fin n) ℝ i))
      (C (EuclideanSpace.basisFun (Fin n) ℝ j))
  let B : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    -2 * (F.connection t).e4 (f x)
      (mfderiv (𝓡 n) (𝓡 n) f x (C (EuclideanSpace.basisFun (Fin n) ℝ i)))
      (mfderiv (𝓡 n) (𝓡 n) f x (C (EuclideanSpace.basisFun (Fin n) ℝ j)))
  have hA : Qj A B t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
      (F.equation t (mem_of_mem_nhds ht) (f x)
        (mfderiv (𝓡 n) (𝓡 n) f x (C (EuclideanSpace.basisFun (Fin n) ℝ i)))
        (mfderiv (𝓡 n) (𝓡 n) f x
          (C (EuclideanSpace.basisFun (Fin n) ℝ j)))).hasDerivAt ht
  have hAt : A t = 1 := by
    ext i j
    change (F.metric t).inner (f x)
      (mfderiv (𝓡 n) (𝓡 n) f x (C (EuclideanSpace.basisFun (Fin n) ℝ i)))
      (mfderiv (𝓡 n) (𝓡 n) f x (C (EuclideanSpace.basisFun (Fin n) ℝ j))) = _
    rw [hC, hC, ahq.Measure.gLl, Matrix.one_apply]
  have jg :
      (fun s => C.toLinearMap.normDet * ahq.Measure.asc (F.metric s) f x) =ᶠ[𝓝 t]
        (fun s => Real.sqrt (A s).det) := by
    apply Eventually.of_forall
    intro s
    simpa only [A, mul_comm] using!
      (ahq.Measure.gLm (F.metric s) f x C.toLinearMap).symm
  have htrace : B.trace / 2 = -(F.connection t).aF (f x) := by
    change (∑ i : Fin n, -2 * (F.connection t).e4 (f x)
      (mfderiv (𝓡 n) (𝓡 n) f x (C (EuclideanSpace.basisFun (Fin n) ℝ i)))
      (mfderiv (𝓡 n) (𝓡 n) f x (C (EuclideanSpace.basisFun (Fin n) ℝ i)))) / 2 = _
    simp_rw [hC]
    rw [← Finset.mul_sum, ahq.Measure.meB]
    ring
  have h := ahq.Measure.gAt
    (ahq.Measure.iCT C).ne' jg hA hAt
  rw [htrace] at h
  simpa only [mul_comm] using h
end PoincareMT.ahq
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
universe u
namespace PoincareMT.ahq.Measure
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [T3Space M] [Qo M] [Qy M]
set_option backward.isDefEq.respectTransparency false in
theorem meL (g : RiemannianMetric n M)
    (e : Qq (Qa ℝ (Fin n)) M)
    (he : Qi (𝓡 n) (𝓡 n) 1 e e.source)
    (hei : Qi (𝓡 n) (𝓡 n) 1 e.symm e.target)
    {x : Qa ℝ (Fin n)} (hx : x ∈ e.source)
    {r : ℝ≥0} (hr : (1 : ℝ) < r) :
    ∃ V : Set (Qa ℝ (Fin n)), IsOpen V ∧ x ∈ V ∧ V ⊆ e.source ∧
      ∀ A : Set (Qa ℝ (Fin n)), MeasurableSet A → A ⊆ V →
        m7 g (e '' A) ≤ (r : ℝ≥0∞) ^ (n + 1) *
          (volume.withDensity (fun y ↦ ENNReal.ofReal (asc g e y))) A ∧
        (volume.withDensity (fun y ↦ ENNReal.ofReal (asc g e y))) A ≤
          (r : ℝ≥0∞) ^ (n + 1) * m7 g (e '' A) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : Qo (Qb (𝓡 n) (e x)) := borel _
  let : Qy (Qb (𝓡 n) (e x)) := ⟨rfl⟩
  have heD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn one_ne_zero, hei.mdifferentiableOn one_ne_zero⟩
  let L : Qa ℝ (Fin n) ≃L[ℝ] Qb (𝓡 n) (e x) := heD.mfderiv hx
  have hL : ∀ v, ‖L v‖ = g.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) :=
    fun v ↦ norm_eq_sqrt_real_inner (L v)
  have hJL : ENNReal.ofReal L.toLinearMap.normDet =
      ENNReal.ofReal (asc g e x) := by
    congr 1
    exact (fpB g e x).symm
  obtain ⟨V, hVo, hxV, b54, yI, yQ⟩ :=
    me5 g e he hei hx L hL hr
  have hJ := meQ g
    (he.contMDiffAt (e.open_source.mem_nhds hx)) (heD.mfderiv_bijective hx).injective hr
  obtain ⟨W, hWsub, hWo, hxW⟩ := mem_nhds_iff.mp hJ
  refine ⟨V ∩ W, hVo.inter hWo, ⟨hxV, hxW⟩,
    inter_subset_left.trans b54, ?_⟩
  intro A hA f0V
  have hAV : A ⊆ V := f0V.trans inter_subset_left
  have hu := me3 g L hAV yI
  have hl := me4 g L hAV
    (fun y hy ↦ congrArg L (e.left_inv (b54 hy))) yQ
  rw [hJL] at hu hl
  have hd := me2 volume hA (zero_lt_one.trans hr)
    (fun y hy ↦ (hWsub (f0V hy).2).1) (fun y hy ↦ (hWsub (f0V hy).2).2)
  constructor
  · calc
      _ ≤ (r : ℝ≥0∞) ^ n *
          (ENNReal.ofReal (asc g e x) * volume A) := by
        simpa only [mul_assoc] using hu
      _ ≤ (r : ℝ≥0∞) ^ n *
          ((r : ℝ≥0∞) * (volume.withDensity
            (fun y ↦ ENNReal.ofReal (asc g e y))) A) :=
        mul_le_mul_right hd.1 _
      _ = _ := by rw [pow_succ, mul_assoc]
  · calc
      _ ≤ (r : ℝ≥0∞) *
          (ENNReal.ofReal (asc g e x) * volume A) := by
        simpa only [mul_assoc] using hd.2
      _ ≤ (r : ℝ≥0∞) *
          ((r : ℝ≥0∞) ^ n * m7 g (e '' A)) :=
        mul_le_mul_right hl _
      _ = _ := by rw [pow_succ]; ac_rfl
end PoincareMT.ahq.Measure
end
section
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT.ahq
set_option backward.isDefEq.respectTransparency false in
theorem yKs
    {n : ℕ} {M : Type u} {N : Type v}
    [Qc M] [Qc N]
    [Qd (Qa ℝ (Fin n)) M]
    [Qd (Qa ℝ (Fin n)) N]
    [Qf (𝓡 n) ∞ M] [Qf (𝓡 n) ∞ N]
    (g₀ : RiemannianMetric n M) (g₁ : RiemannianMetric n N)
    (f₀ : Qa ℝ (Fin n) → M) (f₁ : Qa ℝ (Fin n) → N)
    (x : Qa ℝ (Fin n)) {h eta : ℝ} (hh : 0 < h)
    (jh : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, |A i j - if i = j then 1 else 0| ≤ eta) →
        (1 / 2 : ℝ) ≤ Real.sqrt A.det ∧ Real.sqrt A.det ≤ 2)
    (hD : (mfderiv (𝓡 n) (𝓡 n) f₀ x).IsInvertible)
    (yJ : ∀ v w : Qa ℝ (Fin n),
      |h⁻¹ ^ 2 * ahq.Measure.axQ g₁ f₁ x v w -
        ahq.Measure.axQ g₀ f₀ x v w| ≤
        eta * g₀.cV (f₀ x) (mfderiv (𝓡 n) (𝓡 n) f₀ x v) *
          g₀.cV (f₀ x) (mfderiv (𝓡 n) (𝓡 n) f₀ x w)) :
    (h ^ n / 2) * ahq.Measure.asc g₀ f₀ x ≤ ahq.Measure.asc g₁ f₁ x ∧
      ahq.Measure.asc g₁ f₁ x ≤ (2 * h ^ n) * ahq.Measure.asc g₀ f₀ x := by
  obtain ⟨C, hC⟩ := ahq.Measure.j0x g₀ hD
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let G : Matrix (Fin n) (Fin n) ℝ :=
    fun i j => ahq.Measure.axQ g₁ f₁ x (C (b i)) (C (b j))
  let A : Matrix (Fin n) (Fin n) ℝ := h⁻¹ ^ 2 • G
  have hnorm (i : Fin n) :
      g₀.cV (f₀ x) (mfderiv (𝓡 n) (𝓡 n) f₀ x (C (b i))) = 1 := by
    rw [hC, ahq.Measure.meJ]
    exact b.norm_eq_one i
  have acN (i j : Fin n) :
      ahq.Measure.axQ g₀ f₀ x (C (b i)) (C (b j)) =
        if i = j then 1 else 0 := by
    have hp : g₀.inner (f₀ x)
        (mfderiv (𝓡 n) (𝓡 n) f₀ x (C (b i)))
        (mfderiv (𝓡 n) (𝓡 n) f₀ x (C (b j))) =
          if i = j then 1 else 0 := by
      rw [hC, hC]
      exact ahq.Measure.gLl g₀ (f₀ x) i j
    simpa only [ahq.Measure.axQ, ContinuousLinearMap.bilinearComp_apply] using! hp
  have hA := jh A (fun i j => by
    have he := yJ (C (b i)) (C (b j))
    simpa only [A, G, Matrix.smul_apply, smul_eq_mul, acN, hnorm, mul_one] using! he)
  have hJ₀ : ahq.Measure.asc g₀ f₀ x * C.toLinearMap.normDet = 1 := by
    have hI : (fun i j : Fin n => ahq.Measure.axQ g₀ f₀ x
        (C (b i)) (C (b j))) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      rw [acN, Matrix.one_apply]
    have hsource : Real.sqrt (Matrix.det (fun i j : Fin n =>
        ahq.Measure.axQ g₀ f₀ x (C (b i)) (C (b j)))) =
          ahq.Measure.asc g₀ f₀ x * C.toLinearMap.normDet :=
      ahq.Measure.gLm g₀ f₀ x C.toLinearMap
    rw [hI, Matrix.det_one, Real.sqrt_one] at hsource
    exact hsource.symm
  have jg : Real.sqrt A.det * h ^ n =
      ahq.Measure.asc g₁ f₁ x * C.toLinearMap.normDet := by
    dsimp only [A]
    rw [Matrix.p7a G (inv_nonneg.mpr hh.le), Fintype.card_fin]
    change (h⁻¹ ^ n * Real.sqrt G.det) * h ^ n = _
    rw [show Real.sqrt G.det = ahq.Measure.asc g₁ f₁ x *
        C.toLinearMap.normDet from
      ahq.Measure.gLm g₁ f₁ x C.toLinearMap]
    rw [inv_pow]
    field_simp
  have hk := ahq.Measure.iCT C
  constructor
  · apply (mul_le_mul_iff_left₀ hk).mp
    have hl := mul_le_mul_of_nonneg_right hA.1 (pow_nonneg hh.le n)
    rw [jg] at hl
    simpa only [mul_assoc, hJ₀, mul_one, one_div, div_eq_mul_inv, mul_comm] using hl
  · apply (mul_le_mul_iff_left₀ hk).mp
    have hu := mul_le_mul_of_nonneg_right hA.2 (pow_nonneg hh.le n)
    rw [jg] at hu
    simpa only [mul_assoc, hJ₀, mul_one] using hu
end PoincareMT.ahq
end
section
open Set MeasureTheory
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.ahq
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
  {Q : Type v} [Qc Q]
  [Qd (Qa ℝ (Fin 3)) Q] [Qf (𝓡 3) ∞ Q]
  [T3Space Q] [SecondCountableTopology Q] [Qo Q] [Qy Q]
theorem p7b
    (h : RiemannianMetric 3 Q) (N : d9 g) {f : M → Q}
    (hf : MDifferentiableOn (𝓡 3) (𝓡 3) f N.lK) :
    m7 h (f '' N.lK) = 0 := by
  classical
  let c := fun q : aZ => chartAt (Qa ℝ (Fin 2)) q
  let e := c3x N
  let A := fun q => (e q).source ∩ {x : Qa ℝ (Fin 3) | x 2 = 0}
  have hzero : 0 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    have hp := inv_pos.mpr N.epsilon_pos
    exact ⟨neg_neg_of_pos hp, hp⟩
  have hmaps (q : aZ) : MapsTo (e q) (A q) N.lK := by
    intro x hx
    rw [N.amF]
    refine ⟨((c q).symm (wP x).1, 0),
      ⟨mem_univ _, mem_singleton 0⟩, ?_⟩
    change N.cO ((c q).symm (wP x).1, 0) =
      N.cO ((c q).symm (wP x).1,
        (wP x).2)
    rw [iCX, hx.2]
  have aag (q : aZ) : m7 h ((f ∘ e q) '' A q) = 0 := by
    apply yKB h
    · exact hf.comp
        (((p7j N q).mdifferentiableOn
          (by simp)).mono inter_subset_left) (hmaps q)
    · exact measure_mono_null inter_subset_right
        (EuclideanSpace.yJ2 (2 : Fin 3) 0)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun q : aZ => (c q).source) (fun q => (c q).open_source)
    (by intro q _; exact mem_iUnion.mpr ⟨q, mem_chart_source _ _⟩)
  have hcover : f '' N.lK ⊆ ⋃ q ∈ s, (f ∘ e q) '' A q := by
    rintro _ ⟨y, hy, rfl⟩
    rw [N.amF] at hy
    obtain ⟨⟨z, t⟩, hzt, rfl⟩ := hy
    have ht : t = 0 := hzt.2
    subst t
    obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.mp (hs (mem_univ z))
    let x := wP.symm ((c q) z, 0)
    have hxL : wP x = ((c q) z, 0) :=
      wP.apply_symm_apply _
    have hxA : x ∈ A q := by
      constructor
      · rw [j0w]
        change wP x ∈ (c q).target ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
        rw [hxL]
        exact ⟨(c q).map_source hzq, hzero⟩
      · have hx2 := congrArg Prod.snd hxL
        change x 2 = 0
        simpa only [iCX] using hx2
    refine mem_iUnion₂.mpr ⟨q, hq, x, hxA, ?_⟩
    change f (N.cO ((c q).symm (wP x).1,
      (wP x).2)) = f (N.cO (z, 0))
    rw [hxL, (c q).left_inv hzq]
  exact measure_mono_null hcover
    ((measure_biUnion_null_iff s.countable_toSet).mpr (fun q _ => aag q))
end PoincareMT.ahq
end
section
open Set
open scoped Manifold ContDiff Bundle BigOperators Matrix
universe u
namespace PoincareMT.ahq
set_option backward.isDefEq.respectTransparency false in
theorem yKP (u : ℝ) (hu : u < 1)
    (B : abl) (k : ℕ) (z : e8)
    (A : LinearMap.BilinForm ℝ (aiK z))
    (hA : ∀ v w, B z v w = A v w) (v w : aiK z) :
    |B z v w - ada u z v w| ≤
      Real.sqrt (ah1 u B k z) *
        Real.sqrt (ada u z v v) *
        Real.sqrt (ada u z w w) := by
  let c := chartAt (Qa ℝ (Fin 2)) z.1
  let p : n6 := (c z.1, z.2)
  have hp : p.1 ∈ c.target := c.map_source (mem_chart_source _ _)
  have hcz : c.symm p.1 = z.1 := c.left_inv (mem_chart_source _ _)
  have hz : (c.symm p.1, p.2) = z := Prod.ext hcz rfl
  have hc : c.MDifferentiable (𝓡 2) (𝓡 2) :=
    ⟨(contMDiffOn_chart (I := 𝓡 2) (n := 1)).mdifferentiableOn one_ne_zero,
      (contMDiffOn_chart_symm (I := 𝓡 2) (n := 1)).mdifferentiableOn one_ne_zero⟩
  let D : n6 ≃ₗ[ℝ] aiK z :=
    (LinearEquiv.ofBijective (mfderiv (𝓡 2) (𝓡 2) c.symm p.1).toLinearMap
      (hc.symm.mfderiv_bijective hp)).prodCongr (LinearEquiv.refl ℝ ℝ)
  let b0 : Module.Basis (Fin 3) ℝ n6 :=
    basisOfLinearIndependentOfCardEqFinrank p7k
      (by simp [n6, Module.finrank_prod])
  let b := b0.map D
  have hb (i : Fin 3) : b i =
      (mfderiv (𝓡 2) (𝓡 2) c.symm p.1 (oK i).1,
        (oK i).2) := by
    simp only [b, Module.Basis.map_apply, b0,
      coe_basisOfLinearIndependentOfCardEqFinrank]
    rfl
  let s : aiK z →ₗ[ℝ] Qb (𝓡 2) z.1 :=
    ⟨⟨fun v => v.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let t : aiK z →ₗ[ℝ] ℝ :=
    ⟨⟨fun v => v.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let L : aiK z →ₗ[ℝ] Qa ℝ (Fin 3) :=
    (mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) z.1).toLinearMap.comp s
  let G : LinearMap.BilinForm ℝ (aiK z) :=
    LinearMap.mk₂ ℝ (fun v w => 2 * (1 - u) * inner ℝ (L v) (L w) + t v * t w)
      (by intros; simp only [map_add, inner_add_left]; ring)
      (by intros; simp only [map_smul, real_inner_smul_left, smul_eq_mul]; ring)
      (by intros; simp only [map_add, inner_add_right]; ring)
      (by intros; simp only [map_smul, real_inner_smul_right, smul_eq_mul]; ring)
  have fiZ (v w : aiK z) :
      G v w = ada u z v w := rfl
  have acN : LinearMap.BilinForm.toMatrix b G = ab6 u c p := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, fiZ, hb,
      ab6, vh]
    rw [hz]
  have hcoeff (i j : Fin 3) : LinearMap.BilinForm.toMatrix b (A - G) i j =
      vh B c p i j - ab6 u c p i j := by
    rw [LinearMap.BilinForm.toMatrix_apply]
    change A (b i) (b j) - G (b i) (b j) = _
    simp only [fiZ, ← hA, hb, ab6, vh]
    rw [hz]
  have hG : (LinearMap.BilinForm.toMatrix b G).PosDef := by
    rw [acN]
    exact iol u hu z.1 p hp
  have hbound := Matrix.yJ3 hG
    (LinearMap.BilinForm.toMatrix b (A - G)) (b.repr v) (b.repr w)
  rw [← LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec,
    ← LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec,
    ← LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec] at hbound
  simp_rw [acN, hcoeff] at hbound
  have aWT : |B z v w - ada u z v w| ≤
      Real.sqrt (akP u c p
        (abt u c B 0 p)) *
        Real.sqrt (ada u z v v) *
        Real.sqrt (ada u z w w) := by
    simpa only [LinearMap.sub_apply, fiZ, hA,
      akP, abt] using hbound
  exact aWT.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (yKG u hu B k z))
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
set_option backward.isDefEq.respectTransparency false in
theorem yKN
    {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (N : d9 g) (z : e8)
    (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (v w : aiK z) :
    |N.scale⁻¹ ^ 2 * oP g N.cO z v w -
        ada 0 z v w| ≤
      N.epsilon * Real.sqrt (ada 0 z v v) *
        Real.sqrt (ada 0 z w w) := by
  let B : abl := fun x a b =>
    N.scale⁻¹ ^ 2 * oP g N.cO x a b
  let A : LinearMap.BilinForm ℝ (aiK z) :=
    LinearMap.mk₂ ℝ (B z)
      (by intros; simp [B, oP, map_add, mul_add])
      (by intros; simp [B, oP, map_smul, smul_eq_mul]; ring)
      (by intros; simp [B, oP, map_add, mul_add])
      (by intros; simp [B, oP, map_smul, smul_eq_mul]; ring)
  have hbound := yKP 0 (by norm_num) B
    ⌊N.epsilon⁻¹⌋₊ z A (fun _ _ => rfl) v w
  obtain ⟨bound, hb, nQ⟩ := N.aj0.close.2
  have cQ : Real.sqrt (ah1 0 B ⌊N.epsilon⁻¹⌋₊ z) ≤
      N.epsilon := by
    exact (Real.sqrt_le_iff).2 ⟨N.epsilon_pos.le, (nQ z hz).trans hb.le⟩
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right cQ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
end PoincareMT.ahq
end
section
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff
namespace PoincareMT
theorem fbg
    {E : Type*} [Qc E] (U : Set E) (hU : IsOpen U) [Nonempty U] :
    hU.isOpenEmbedding_subtypeVal.singletonChartedSpace =
      @Opens.instChartedSpace E E _ _ (chartedSpaceSelf E) ⟨U, hU⟩ := by
  let e := hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
  apply ChartedSpace.ext
  · change {e} = ⋃ _ : U, {e.trans (OpenPartialHomeomorph.refl E)}
    simp only [OpenPartialHomeomorph.trans_refl, iUnion_const]
  · funext x
    change e = e.trans (OpenPartialHomeomorph.refl E)
    exact e.trans_refl.symm
noncomputable def RiemannianMetric.jkE
    {n : ℕ} (U : Set (Qa ℝ (Fin n))) (hU : IsOpen U) [Nonempty U] :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ g : RiemannianMetric n U, aO g := by
  have aeF : ∀ C : Qd (Qa ℝ (Fin n)) U,
      C = @Opens.instChartedSpace _ _ _ _
        (chartedSpaceSelf (Qa ℝ (Fin n))) ⟨U, hU⟩ →
      letI := C
      ∀ hM : Qf (𝓡 n) ∞ U,
      letI := hM
      ∀ g : RiemannianMetric n U, aO g := by
    intro C hC
    subst C
    intro hM g
    exact g.fFD (⟨U, hU⟩ : Opens (Qa ℝ (Fin n)))
  exact aeF _ (fbg U hU) _
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Bundle Filter Set VectorField
universe u v w
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
variable (g : RiemannianMetric n M)
  (cov : CovariantDerivative (𝓡 n) (Qa ℝ (Fin n))
    (Qb (𝓡 n) : M → Type _))
  (htorsion : cov.torsion = 0)
  (d7 : letI : RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩; cov.IsMetricCompatible)
include htorsion d7
private theorem s5i
    {X Y Z : (x : M) → Qb (𝓡 n) x} {x : M}
    (hX : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% X) x)
    (hY : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Y) x)
    (hZ : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Z) x) :
    2 * g.inner x (cov Y x (X x)) (Z x) =
      mvfderiv (𝓡 n) (fun y => g.inner y (Y y) (Z y)) x (X x) +
      mvfderiv (𝓡 n) (fun y => g.inner y (Z y) (X y)) x (Y x) -
      mvfderiv (𝓡 n) (fun y => g.inner y (X y) (Y y)) x (Z x) +
      g.inner x (mlieBracket (𝓡 n) X Y x) (Z x) -
      g.inner x (mlieBracket (𝓡 n) Y Z x) (X x) +
      g.inner x (mlieBracket (𝓡 n) Z X x) (Y x) := by
  let : RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hm := CovariantDerivative.IsMetricCompatible.mvfderiv_inner_eq
    (cov := cov) (x := x) d7
  have hXY := cov.torsion_eq_zero_iff.mp htorsion hX hY
  have hYZ := cov.torsion_eq_zero_iff.mp htorsion hY hZ
  have hZX := cov.torsion_eq_zero_iff.mp htorsion hZ hX
  rw [show mvfderiv (𝓡 n) (fun y => g.inner y (Y y) (Z y)) x (X x) =
      g.inner x (cov Y x (X x)) (Z x) + g.inner x (Y x) (cov Z x (X x)) from
      hm X hY hZ,
    show mvfderiv (𝓡 n) (fun y => g.inner y (Z y) (X y)) x (Y x) =
      g.inner x (cov Z x (Y x)) (X x) + g.inner x (Z x) (cov X x (Y x)) from
      hm Y hZ hX,
    show mvfderiv (𝓡 n) (fun y => g.inner y (X y) (Y y)) x (Z x) =
      g.inner x (cov X x (Z x)) (Y x) + g.inner x (X x) (cov Y x (Z x)) from
      hm Z hX hY,
    ← hXY, ← hYZ, ← hZX]
  simp only [map_sub, sub_apply]
  rw [g.symm x (Y x), g.symm x (Z x), g.symm x (X x)]
  ring
private theorem s5j
    {X Y Z : (x : M) → Qb (𝓡 n) x} {x : M}
    (hX : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% X) x)
    (hY : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Y) x)
    (hZ : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Z) x) :
    Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => g.inner y (cov Y y (X y)) (Z y)) x := by
  let : RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hi (A B : (x : M) → Qb (𝓡 n) x)
      (hA : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% A) x)
      (hB : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% B) x) :
      Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => g.inner y (A y) (B y)) x :=
    hA.inner_bundle hB
  have hs := (((((aO.djV (hi Y Z hY hZ) hX).add
    (aO.djV (hi Z X hZ hX) hY)).sub
    (aO.djV (hi X Y hX hY) hZ)).add
    (hi _ Z (aO.cqZ hX hY) hZ)).sub
    (hi _ X (aO.cqZ hY hZ) hX)).add
    (hi _ Y (aO.cqZ hZ hX) hY)
  have kF := (ContinuousLinearMap.lsmul ℝ ℝ (1 / 2 : ℝ)).contDiff.contMDiff.contMDiffAt.comp x hs
  apply kF.congr_of_eventuallyEq
  filter_upwards [aO.bHI hX,
    aO.bHI hY,
    aO.bHI hZ] with y hyX hyY hyZ
  simp only [Function.comp_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul, Pi.add_apply]
  linarith [s5i g cov htorsion d7 hyX hyY hyZ]
private theorem s5k
    {X Y : (x : M) → Qb (𝓡 n) x} {x : M}
    (hX : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% X) x)
    (hY : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Y) x) :
    Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (fun y => cov Y y (X y))) x := by
  apply g.fDJ
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  apply bkb
  intro v
  let E := Qa ℝ (Fin n)
  let V := Qb (𝓡 n) (M := M)
  let e := trivializationAt E V x
  have hv : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E y v) x := by
    rw [contMDiffAt_totalSpace]
    exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := v)⟩
  have hZ := (e.contMDiffAt_symmL (IB := 𝓡 n) (n := ∞)
    (FiberBundle.mem_baseSet_trivializationAt E V x)).clm_bundle_apply hv
  have h := s5j g cov htorsion d7 hX hY hZ
  change Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞
    (fun y => (ContinuousLinearMap.inCoordinates E V ℝ (fun _ : M => ℝ)
      x y x y (g.inner y (cov Y y (X y)))) v) x
  have he : trivializationAt ℝ (fun _ : M => ℝ) x = Bundle.Trivial.trivialization M ℝ := rfl
  simpa only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    he, Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_apply] using h
theorem s5l :
    CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := by
  constructor
  constructor
  intro Y hY
  apply contMDiffOn_univ.mpr
  intro x
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  apply bkb
  intro v
  let E := Qa ℝ (Fin n)
  let V := Qb (𝓡 n) (M := M)
  let e := trivializationAt E V x
  have hv : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E y v) x := by
    rw [contMDiffAt_totalSpace]
    exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := v)⟩
  have hX := (e.contMDiffAt_symmL (IB := 𝓡 n) (n := ∞)
    (FiberBundle.mem_baseSet_trivializationAt E V x)).clm_bundle_apply hv
  have aaL := s5k g cov htorsion d7 hX
    ((contMDiffOn_univ.mp hY) x)
  have hc := (contMDiffAt_totalSpace.mp aaL).2
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E V x)]
    with y hy
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hy]
end PoincareMT.RiemannianMetric
namespace PoincareMT.jkF
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
private structure kPT (g : RiemannianMetric n M) (x : M) where
  toFun : ((y : M) → Qb (𝓡 n) y) →
    Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x
  add {Y Z : (y : M) → Qb (𝓡 n) y}
    (hY : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x)
    (hZ : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x) :
    toFun (Y + Z) = toFun Y + toFun Z
  leibniz {Y : (y : M) → Qb (𝓡 n) y} {a : M → ℝ}
    (hY : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x)
    (ha : Qe (𝓡 n) 𝓘(ℝ, ℝ) a x) :
    toFun (a • Y) = a x • toFun Y + (mvfderiv (𝓡 n) a x).smulRight (Y x)
  torsion {Y Z : (y : M) → Qb (𝓡 n) y}
    (hY : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x)
    (hZ : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x) :
    toFun Z (Y x) - toFun Y (Z x) = mlieBracket (𝓡 n) Y Z x
  metric {Y Z : (y : M) → Qb (𝓡 n) y}
    (hY : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x)
    (hZ : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x)
    (v : Qb (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun y => g.inner y (Y y) (Z y)) x v =
      g.inner x (toFun Y v) (Z x) + g.inner x (Y x) (toFun Z v)
private noncomputable def s5m (g : RiemannianMetric n M)
    (data : ∀ x, kPT g x) : aO g := by
  let cov : CovariantDerivative (𝓡 n) (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) := {
    toFun := fun Y x => (data x).toFun Y
    isCovariantDerivativeOnUniv := {
      add := fun hY hZ _ => (data _).add hY hZ
      leibniz := fun hY ha _ => (data _).leibniz hY ha } }
  have ht : cov.torsion = 0 := cov.torsion_eq_zero_iff.mpr
    (fun hY hZ => (data _).torsion hY hZ)
  let : RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hm : cov.IsMetricCompatible := (cov.isMetricCompatible_iff).mpr
    (fun _ hY hZ => (data _).metric hY hZ _)
  exact {
    connection := cov
    smooth := g.s5l cov ht hm
    aTg := ht
    a7t := hm }
variable {N : Type v} [Qc N]
  [Qd (Qa ℝ (Fin n)) N] [Qf (𝓡 n) ∞ N]
  (g : RiemannianMetric n M) (h : RiemannianMetric n N) (D : aO h)
  (e : N → M) (he : Qh (𝓡 n) (𝓡 n) ∞ e)
  (hinv : ∀ y, (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible)
  (d7 : ∀ y (v w : Qb (𝓡 n) y),
    h.inner y v w = g.inner (e y)
      (mfderiv (𝓡 n) (𝓡 n) e y v) (mfderiv (𝓡 n) (𝓡 n) e y w))
private noncomputable def transported (y : N)
    (Y : (x : M) → Qb (𝓡 n) x) :
    Qb (𝓡 n) (e y) →L[ℝ] Qb (𝓡 n) (e y) :=
  (mfderiv (𝓡 n) (𝓡 n) e y).comp
    ((D.connection (mpullback (𝓡 n) (𝓡 n) e Y) y).comp
      (mfderiv (𝓡 n) (𝓡 n) e y).inverse)
include he hinv in
private theorem s5n (y : N)
    {Y Z : (x : M) → Qb (𝓡 n) x}
    (hY : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Y) (e y))
    (hZ : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Z) (e y)) :
    transported h D e y (Y + Z) = transported h D e y Y + transported h D e y Z := by
  have hpY := hY.mpullback_vectorField (he y) (hinv y) (by norm_cast)
  have hpZ := hZ.mpullback_vectorField (he y) (hinv y) (by norm_cast)
  simp only [transported, mpullback_add,
    D.connection.isCovariantDerivativeOn.add hpY hpZ,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
include he hinv in
private theorem s5o (y : N)
    {Y : (x : M) → Qb (𝓡 n) x} {a : M → ℝ}
    (hY : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Y) (e y))
    (ha : Qe (𝓡 n) 𝓘(ℝ, ℝ) a (e y)) :
    transported h D e y (a • Y) = a (e y) • transported h D e y Y +
      (mvfderiv (𝓡 n) a (e y)).smulRight (Y (e y)) := by
  have hpY := hY.mpullback_vectorField (he y) (hinv y) (by norm_cast)
  have ha' := ha.comp y ((he y).mdifferentiableAt (by simp))
  ext v
  simp only [transported, mpullback_smul,
    D.connection.isCovariantDerivativeOn.leibniz hpY ha',
    ContinuousLinearMap.comp_apply, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    Function.comp_apply, map_add, map_smul]
  rw [mvfderiv_comp y ha ((he y).mdifferentiableAt (by simp))]
  simp only [ContinuousLinearMap.comp_apply, mpullback, (hinv y).self_apply_inverse]
include he hinv in
private theorem s5p (y : N)
    {Y Z : (x : M) → Qb (𝓡 n) x}
    (hY : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Y) (e y))
    (hZ : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Z) (e y)) :
    transported h D e y Z (Y (e y)) - transported h D e y Y (Z (e y)) =
      mlieBracket (𝓡 n) Y Z (e y) := by
  have : Qf (𝓡 n) (minSmoothness ℝ 2) N := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      (inferInstance : Qf (𝓡 n) 2 N)
  have : Qf (𝓡 n) (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      (inferInstance : Qf (𝓡 n) 2 M)
  have hpY := hY.mpullback_vectorField (he y) (hinv y) (by norm_cast)
  have hpZ := hZ.mpullback_vectorField (he y) (hinv y) (by norm_cast)
  have ht := D.connection.torsion_eq_zero_iff.mp D.aTg hpY hpZ
  have hb := mpullback_mlieBracket hY hZ (he y)
    (by simp only [minSmoothness_of_isRCLikeNormedField]; norm_cast)
  have hh := congrArg (mfderiv (𝓡 n) (𝓡 n) e y) ht
  simpa only [transported, ContinuousLinearMap.comp_apply, map_sub,
    ← hb, mpullback, (hinv y).self_apply_inverse] using hh
include hinv d7 in
private theorem s5q (y : N)
    (Y Z : (x : M) → Qb (𝓡 n) x) :
    h.inner y (mpullback (𝓡 n) (𝓡 n) e Y y) (mpullback (𝓡 n) (𝓡 n) e Z y) =
      g.inner (e y) (Y (e y)) (Z (e y)) := by
  rw [d7]
  simp only [mpullback, (hinv y).self_apply_inverse]
include he hinv d7 in
private theorem s5r (y : N)
    {Y Z : (x : M) → Qb (𝓡 n) x}
    (hY : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Y) (e y))
    (hZ : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Z) (e y)) (v : Qb (𝓡 n) (e y)) :
    mvfderiv (𝓡 n) (fun x => g.inner x (Y x) (Z x)) (e y) v =
      g.inner (e y) (transported h D e y Y v) (Z (e y)) +
      g.inner (e y) (Y (e y)) (transported h D e y Z v) := by
  let : RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hscalar : Qe (𝓡 n) 𝓘(ℝ, ℝ)
      (fun x => g.inner x (Y x) (Z x)) (e y) := hY.inner_bundle hZ
  have hpY := hY.mpullback_vectorField (he y) (hinv y) (by norm_cast)
  have hpZ := hZ.mpullback_vectorField (he y) (hinv y) (by norm_cast)
  let w := (mfderiv (𝓡 n) (𝓡 n) e y).inverse v
  have hm := D.mvfderiv_inner
    (FiberBundle.extend (Qa ℝ (Fin n)) w) hpY hpZ
  have kPU : (fun z => h.inner z (mpullback (𝓡 n) (𝓡 n) e Y z)
      (mpullback (𝓡 n) (𝓡 n) e Z z)) =
      (fun x => g.inner x (Y x) (Z x)) ∘ e := by
    funext z
    exact s5q g h e hinv d7 z Y Z
  rw [kPU, mvfderiv_comp y hscalar ((he y).mdifferentiableAt (by simp))] at hm
  simp only [FiberBundle.extend_apply_self, ContinuousLinearMap.comp_apply,
    w, (hinv y).self_apply_inverse, aO.aiR] at hm
  rw [hm, d7, d7]
  simp only [transported, ContinuousLinearMap.comp_apply, mpullback,
    (hinv y).self_apply_inverse]
private noncomputable def s5s (y : N) : kPT g (e y) where
  toFun := transported h D e y
  add := s5n h D e he hinv y
  leibniz := s5o h D e he hinv y
  torsion := s5p h D e he hinv y
  metric := s5r g h D e he hinv d7 y
end PoincareMT.jkF
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
noncomputable def eJE
    {ι : Type w} {N : ι → Type v} [∀ i, Qc (N i)]
    [∀ i, Qd (Qa ℝ (Fin n)) (N i)]
    [∀ i, Qf (𝓡 n) ∞ (N i)]
    (g : RiemannianMetric n M) (h : ∀ i, RiemannianMetric n (N i))
    (D : ∀ i, aO (h i)) (e : ∀ i, N i → M)
    (he : ∀ i, Qh (𝓡 n) (𝓡 n) ∞ (e i))
    (hinv : ∀ i y, (mfderiv (𝓡 n) (𝓡 n) (e i) y).IsInvertible)
    (d7 : ∀ i y (v w : Qb (𝓡 n) y),
      (h i).inner y v w = g.inner (e i y)
        (mfderiv (𝓡 n) (𝓡 n) (e i) y v) (mfderiv (𝓡 n) (𝓡 n) (e i) y w))
    (hcover : ∀ x, ∃ i y, e i y = x) : aO g := by
  classical
  have z4 : ∀ x, Nonempty (jkF.kPT g x) := by
    intro x
    obtain ⟨i, y, rfl⟩ := hcover x
    exact ⟨jkF.s5s g (h i) (D i) (e i)
      (he i) (hinv i) (d7 i) y⟩
  exact jkF.s5m g (fun x => Classical.choice (z4 x))
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem og.c73
    {g : RiemannianMetric n M} {γ : ℝ → M} {s : Set ℝ}
    (hγ : g.og γ s) (hs : IsOpen s) (p : M)
    (hp : MapsTo γ s (extChartAt (𝓡 n) p).source) :
    let q := fun t => extChartAt (𝓡 n) p (γ t)
    ∀ t ∈ s, Qj q (deriv q t) t ∧
      Qj (deriv q)
        (-ajp (g.c7 (extChartAt (𝓡 n) p).symm)
          (q t) (deriv q t) (deriv q t)) t := by
  dsimp only
  let Q := fun t => extChartAt (𝓡 n) p (γ t)
  intro t ht
  obtain ⟨r, q, w, hlocal⟩ := hγ t ht
  let f := fun y => extChartAt (𝓡 n) p ((extChartAt (𝓡 n) r).symm y)
  have heq : Q =ᶠ[𝓝 t] (fun u => f (q u)) := by
    filter_upwards [hlocal] with u hu
    exact congrArg (extChartAt (𝓡 n) p) hu.1
  have aeF : ∀ᶠ u in 𝓝 t,
      Qj (fun v => f (q v)) (fderiv ℝ f (q u) (w u)) u ∧
      Qj (fun v => fderiv ℝ f (q v) (w v))
        (-ajp (g.c7 (extChartAt (𝓡 n) p).symm)
          (f (q u)) (fderiv ℝ f (q u) (w u)) (fderiv ℝ f (q u) (w u))) u := by
    filter_upwards [hlocal, hs.mem_nhds ht] with u hu hus
    exact g.sZR r p hu.2.1
      (hu.1 ▸ hp hus) hu.2.2.1 hu.2.2.2
  have hQ : ∀ᶠ u in 𝓝 t, Qj Q (fderiv ℝ f (q u) (w u)) u := by
    filter_upwards [aeF, eventually_eventually_nhds.mpr heq] with u hu hueq
    exact hu.1.congr_of_eventuallyEq hueq
  have aev : deriv Q =ᶠ[𝓝 t] (fun u => fderiv ℝ f (q u) (w u)) :=
    hQ.mono fun _ hu => hu.deriv
  refine ⟨hQ.self_of_nhds.differentiableAt.hasDerivAt, ?_⟩
  have hW := aeF.self_of_nhds.2.congr_of_eventuallyEq aev
  have hqt := heq.self_of_nhds
  have hwt := aev.self_of_nhds
  simpa only [Q, hqt, hwt] using hW
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {γ : ℝ → M} {s : Set ℝ}
theorem og.contMDiffOn (hγ : g.og γ s) :
    Qi (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ s := by
  intro t ht
  obtain ⟨p, q, w, h⟩ := hγ t ht
  obtain ⟨U, hUsub, hUopen, htU⟩ := mem_nhds_iff.mp h
  have hq : ContDiffOn ℝ 1 q U := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hUopen]
    refine ⟨fun u hu => (hUsub hu).2.2.1.differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    rw [contDiffOn_zero]
    apply (show ContinuousOn w U from fun u hu =>
      (hUsub hu).2.2.2.continuousAt.continuousWithinAt).congr
    intro u hu
    exact (hUsub hu).2.2.1.deriv
  have hcomp : Qi (𝓘(ℝ, ℝ)) (𝓡 n) 1
      (fun u => (extChartAt (𝓡 n) p).symm (q u)) U :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := 1) p).comp
      (contMDiffOn_iff_contDiffOn.mpr hq) (fun u hu => (hUsub hu).2.1)
  exact ((hcomp.contMDiffAt (hUopen.mem_nhds htU)).congr_of_eventuallyEq
    (h.mono fun u hu => hu.1)).contMDiffWithinAt
theorem og.b8X (hγ : g.og γ s)
    {t : ℝ} (ht : t ∈ s) :
    Qj (fun u =>
      g.cV (γ u) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ u 1)) 0 t := by
  obtain ⟨p, q, w, h⟩ := hγ t ht
  obtain ⟨c, d, dNq, hcd⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  let B := g.c7 (extChartAt (𝓡 n) p).symm
  have zQ : ∀ u ∈ Ioo c d,
      Qj (fun v => B (q v) (w v) (w v)) 0 u := by
    intro u hu
    have hqu := (hcd hu).2.1
    exact gn1
      (((g.apf p (q u) hqu).contDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds hqu)).differentiableAt
        (by simp)) (g.aDh p hqu)
      (fun v z => g.symm _ _ _) (hcd hu).2.2.1 (hcd hu).2.2.2
  have hconst : ∀ u ∈ Ioo c d, B (q u) (w u) (w u) = B (q t) (w t) (w t) := by
    intro u hu
    exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo c d).isPreconnected
      (fun v hv => (zQ v hv).differentiableAt.differentiableWithinAt)
      (fun v hv => (zQ v hv).deriv) hu dNq
  apply (hasDerivAt_const t (Real.sqrt (B (q t) (w t) (w t)))).congr_of_eventuallyEq
  have heq : γ =ᶠ[𝓝 t] fun u => (extChartAt (𝓡 n) p).symm (q u) :=
    h.mono fun u hu => hu.1
  filter_upwards [eventually_eventually_nhds.mpr heq,
    Ioo_mem_nhds dNq.1 dNq.2] with u fFk hu
  change γ =ᶠ[𝓝 u] (fun v => (extChartAt (𝓡 n) p).symm (q v)) at fFk
  rw [fFk.mfderiv_eq, fFk.self_of_nhds,
    g.gn8 p (hcd hu).2.2.1 (hcd hu).2.1, hconst u hu]
theorem og.bxo {a b : ℝ}
    (hγ : g.og γ (Ioo a b)) (hab : a < b) :
    ∃ C : ℝ≥0, ∀ t ∈ Ioo a b,
      g.cV (γ t) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1) = C := by
  let t₀ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := by dsimp [t₀]; constructor <;> linarith
  refine ⟨⟨g.cV (γ t₀) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t₀ 1),
    Real.sqrt_nonneg _⟩, fun t ht => ?_⟩
  exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo a b).isPreconnected
    (fun u hu => (hγ.b8X hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hγ.b8X hu).deriv) ht ht₀
theorem og.glJ {a b : ℝ}
    (hγ : g.og γ (Ioo a b)) {C : ℝ≥0}
    (hC : ∀ t ∈ Ioo a b,
      g.cV (γ t) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1) = C)
    {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    g.edist (γ s) (γ t) ≤ C * EDist.edist s t := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have yI : ∀ {u v : ℝ}, u ∈ Ioo a b → v ∈ Ioo a b → u ≤ v →
      g.edist (γ u) (γ v) ≤ C * EDist.edist u v := by
    intro u v hu hv huv
    have hsub : Icc u v ⊆ Ioo a b :=
      fun z hz => ⟨hu.1.trans_le hz.1, hz.2.trans_lt hv.2⟩
    have hdist : g.edist (γ u) (γ v) ≤ g.pathELength γ u v :=
      Manifold.riemannianEDist_le_pathELength (hγ.contMDiffOn.mono hsub) rfl rfl huv
    have uj : g.pathELength γ u v = C * ENNReal.ofReal (v - u) := by
      rw [aUb]
      have heq : (fun z => ENNReal.ofReal
          (g.cV (γ z) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ z 1))) =ᵐ[
            volume.restrict (Icc u v)] fun _ => (C : ℝ≥0∞) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
        rw [hC z (hsub hz), ENNReal.ofReal_coe_nnreal]
      rw [lintegral_congr_ae heq, lintegral_const, Measure.restrict_apply_univ,
        Real.volume_Icc]
    have het : EDist.edist u v = ENNReal.ofReal (v - u) := by
      rw [edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
    rw [het]
    exact hdist.trans_eq uj
  rcases le_total s t with hst | hts
  · exact yI hs ht hst
  · simpa only [edist, Manifold.riemannianEDist_comm, edist_comm] using
      yI ht hs hts
theorem og.sXW {a b : ℝ}
    (hγ : g.og γ (Ioo a b)) (hab : a < b) :
    ∃ C : ℝ≥0, ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b,
      g.edist (γ s) (γ t) ≤ C * EDist.edist s t := by
  obtain ⟨C, hC⟩ := hγ.bxo hab
  exact ⟨C, fun _ hs _ ht => hγ.glJ hC hs ht⟩
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem hj4
    {V : (x : M) → Qb (𝓡 n) x}
    (hV : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% V)) :
    Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => g.inner x (V x) (V x)) := by
  intro x
  have h := ((g.contMDiff x).clm_bundle_apply (hV x)).clm_bundle_apply (hV x)
  exact (Bundle.contMDiffAt_totalSpace.mp h).2
theorem s14 (D : aO g)
    {V : (x : M) → Qb (𝓡 n) x} {x : M}
    (hV : Qe (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% V) x) :
    let Q := fun y => g.inner y (V y) (V y)
    g.inner x (D.gradient Q x) (D.gradient Q x) ≤
      4 * Q x * ∑ i, g.inner x
        (D.connection V x (g.orthonormalBasis x i))
        (D.connection V x (g.orthonormalBasis x i)) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  rw [D.d3p]
  simp_rw [D.jgJ hV]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := real_inner_mul_inner_self_le
    (D.connection V x (g.orthonormalBasis x i)) (V x)
  change (2 * inner ℝ (D.connection V x (g.orthonormalBasis x i)) (V x)) ^ 2 ≤
    4 * inner ℝ (V x) (V x) *
      inner ℝ (D.connection V x (g.orthonormalBasis x i))
        (D.connection V x (g.orthonormalBasis x i))
  nlinarith only [h]
theorem goy
    (V : (x : M) → Qb (𝓡 n) x) {ε : ℝ} (hε : 0 < ε) (x : M) :
    0 < Real.sqrt (g.inner x (V x) (V x) + ε) := by
  have hQ : 0 ≤ g.inner x (V x) (V x) := by
    by_cases h : V x = 0
    · simp [h]
    · exact (g.pos x _ h).le
  exact Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos hQ hε)
theorem gmh
    {V : (x : M) → Qb (𝓡 n) x}
    (hV : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% V))
    {ε : ℝ} (hε : 0 < ε) :
    Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun x => Real.sqrt (g.inner x (V x) (V x) + ε)) := by
  intro x
  have hpos := Real.sqrt_pos.mp (goy (g := g) V hε x)
  exact (Real.contDiffAt_sqrt hpos.ne').contMDiffAt.comp x
    ((hj4 (g := g) hV x).add contMDiffAt_const)
theorem nSf (D : aO g)
    {V : (x : M) → Qb (𝓡 n) x}
    (hV : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% V))
    {ε : ℝ} (hε : 0 < ε) (x : M) :
    let w := fun y => Real.sqrt (g.inner y (V y) (V y) + ε)
    g.inner x (D.gradient w x) (D.gradient w x) ≤
      ∑ i, g.inner x (D.connection V x (g.orthonormalBasis x i))
        (D.connection V x (g.orthonormalBasis x i)) := by
  let Q := fun y => g.inner y (V y) (V y)
  let w := fun y => Real.sqrt (Q y + ε)
  let A := ∑ i, g.inner x (D.connection V x (g.orthonormalBasis x i))
    (D.connection V x (g.orthonormalBasis x i))
  have hA : 0 ≤ A := by
    apply Finset.sum_nonneg
    intro i _
    by_cases h : D.connection V x (g.orthonormalBasis x i) = 0
    · simp [h]
    · exact (g.pos x _ h).le
  have ar3 (y : M) : 0 < w y := goy (g := g) V hε y
  have dkF (y : M) : w y ^ 2 = Q y + ε :=
    Real.sq_sqrt (Real.sqrt_pos.mp (ar3 y)).le
  have hQ : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ Q := hj4 hV
  have hw : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ w := gmh hV hε
  have hshift (y : M) : mvfderiv (𝓡 n) (fun z => Q z + ε) y =
      mvfderiv (𝓡 n) Q y := by
    simpa only [mvfderiv_const, add_zero] using
      mvfderiv_fun_add ((hQ y).mdifferentiableAt (by simp))
        (mdifferentiableAt_const (c := ε))
  have eJt : D.gradient (fun y => Q y + ε) x = D.gradient Q x := by
    simp only [gradient, hshift]
  have oR := D.biq ((hw x).mdifferentiableAt (by simp))
    ((hw x).mdifferentiableAt (by simp))
  change D.gradient (fun y => w y * w y) x =
    w x • D.gradient w x + w x • D.gradient w x at oR
  simp only [← pow_two, dkF, eJt] at oR
  have fFq : g.inner x (D.gradient Q x) (D.gradient Q x) =
      4 * w x ^ 2 * g.inner x (D.gradient w x) (D.gradient w x) := by
    rw [oR]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  have d4c := D.s14 ((hV x).mdifferentiableAt (by simp))
  change g.inner x (D.gradient Q x) (D.gradient Q x) ≤ 4 * Q x * A at d4c
  rw [fFq] at d4c
  change g.inner x (D.gradient w x) (D.gradient w x) ≤ A
  apply (mul_le_mul_iff_right₀ (show 0 < 4 * w x ^ 2 from
    mul_pos (by norm_num) (sq_pos_of_pos (ar3 x)))).mp
  nlinarith only [d4c, congrArg (fun z => 4 * z * A) (dkF x), mul_nonneg hε.le hA]
end PoincareMT.aO
end
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
lemma kIT {ι E : Type*} [Fintype ι]
    (K : E → E → E → E → E → ℝ) (b : ι → E)
    (fO : ∀ u a b c d, K u a b c d = -K u b a c d)
    (hlast : ∀ u a b c d, K u a b c d = -K u a b d c)
    (hcyc : ∀ u a b c d, K u a b c d + K a b u c d + K b u a c d = 0)
    (v : E) :
    ∑ p, ∑ q, K (b p) v (b q) (b p) (b q) =
      (∑ p, ∑ q, K v (b p) (b q) (b p) (b q)) / 2 := by
  have hb (p q : ι) : K v (b p) (b q) (b p) (b q) -
      K (b p) v (b q) (b p) (b q) - K (b q) v (b p) (b q) (b p) = 0 := by
    have h := hcyc v (b p) (b q) (b p) (b q)
    rw [fO (b p) (b q) v (b p) (b q), hlast (b q) v (b p) (b p) (b q)] at h
    linarith
  have h := congrArg (fun f : ι → ι → ℝ => ∑ p, ∑ q, f p q)
    (funext fun p => funext fun q => hb p q)
  simp only [Finset.sum_sub_distrib, Finset.sum_const_zero] at h
  rw [Finset.sum_comm (f := fun p q => K (b q) v (b p) (b q) (b p))] at h
  linarith
end PoincareMT
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
noncomputable def dxk (D : aO g) (x : M)
    (i j k : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) : ℝ :=
  D.j7 D.v9 x
    ![g.orthonormalBasis x i, g.orthonormalBasis x j, g.orthonormalBasis x k]
noncomputable def kIU (D : aO g) (x : M)
    (i : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) : ℝ :=
  mvfderiv (𝓡 n) (D.aF) x (g.orthonormalBasis x i)
lemma glE
    (D : aO g) (hD : D.adt) (x : M)
    (u v w z q : Qb (𝓡 n) x) :
    D.j7 D.wX x ![u, v, w, z, q] +
      D.j7 D.wX x ![v, w, u, z, q] +
      D.j7 D.wX x ![w, u, v, z, q] = 0 := by
  rw [D.kID hD,
    D.kID hD,
    D.kID hD]
  exact D.sCx z
    (FiberBundle.contMDiffAt_extend _ _ u)
    (FiberBundle.contMDiffAt_extend _ _ v)
    (FiberBundle.contMDiffAt_extend _ _ w)
    (FiberBundle.contMDiffAt_extend _ _ q)
lemma g7P
    (D : aO g) (hD : D.adt) (x : M)
    (i : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
    ∑ p, dxk D x p i p =
      kIU D x i / 2 := by
  let b := g.orthonormalBasis x
  change (∑ p, D.j7 D.v9 x ![b p, b i, b p]) =
    mvfderiv (𝓡 n) D.aF x (b i) / 2
  rw [← D.e9n hD x (b i)]
  simp_rw [D.fDj hD]
  exact kIT
    (fun u a b c d => D.j7 D.wX x ![u, a, b, c, d])
    b (D.dMu hD x)
    (D.eHH hD x)
    (D.glE hD x) (b i)
lemma jf3
    (D : aO g) (hD : D.adt) (x : M)
    (i : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
    ∑ p, dxk D x i p p = kIU D x i := by
  exact D.e9n hD x (g.orthonormalBasis x i)
end PoincareMT.aO
namespace Poincare.bY.ad8
open PoincareMT
end Poincare.bY.ad8
end
section
set_option maxHeartbeats 200000
set_option maxSynthPendingDepth 12
open scoped Manifold ContDiff Bundle Topology
open Filter
namespace PoincareMT.aO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
private lemma sCo (B : Qa ℝ (Fin n) →L[ℝ]
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (u u' v : Qa ℝ (Fin n)) :
    asL B (u + u') v = asL B u v +
      asL B u' v := by
  ext w
  simp only [asL, smul_apply,
    add_apply, sub_apply,
    ContinuousLinearMap.flip_apply, map_add, smul_eq_mul]
  ring
private lemma sCp (B : Qa ℝ (Fin n) →L[ℝ]
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (c : ℝ) (u v : Qa ℝ (Fin n)) :
    asL B (c • u) v = c • asL B u v := by
  ext w
  simp only [asL, smul_apply,
    add_apply, sub_apply,
    ContinuousLinearMap.flip_apply, map_smul, smul_eq_mul]
  ring
private lemma sCq (B : Qa ℝ (Fin n) →L[ℝ]
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (u v v' : Qa ℝ (Fin n)) :
    asL B u (v + v') = asL B u v +
      asL B u v' := by
  ext w
  simp only [asL, smul_apply,
    add_apply, sub_apply,
    ContinuousLinearMap.flip_apply, map_add, smul_eq_mul]
  ring
private lemma sCr (B : Qa ℝ (Fin n) →L[ℝ]
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (c : ℝ) (u v : Qa ℝ (Fin n)) :
    asL B u (c • v) = c • asL B u v := by
  ext w
  simp only [asL, smul_apply,
    add_apply, sub_apply,
    ContinuousLinearMap.flip_apply, map_smul, smul_eq_mul]
  ring
theorem g7K (D : aO g)
    (u u' v : Qa ℝ (Fin n)) :
    D.aeZ (u + u') v =
      D.aeZ u v + D.aeZ u' v := by
  funext x
  simp only [Pi.add_apply, aeZ]
  rw [bbL, bbL, bbL]
  rw [sCo]
  rw [(g.jd x).inverse.map_add]
theorem g7L (D : aO g)
    (c : ℝ) (u v : Qa ℝ (Fin n)) :
    D.aeZ (c • u) v = c • D.aeZ u v := by
  funext x
  simp only [Pi.smul_apply, aeZ]
  rw [bbL, bbL]
  rw [sCp]
  rw [(g.jd x).inverse.map_smul]
theorem g7J (D : aO g)
    (u v v' : Qa ℝ (Fin n)) :
    D.aeZ u (v + v') =
      D.aeZ u v + D.aeZ u v' := by
  funext x
  simp only [Pi.add_apply, aeZ]
  rw [bbL, bbL, bbL]
  rw [sCq]
  rw [(g.jd x).inverse.map_add]
theorem glB (D : aO g)
    (c : ℝ) (u v : Qa ℝ (Fin n)) :
    D.aeZ u (c • v) = c • D.aeZ u v := by
  funext x
  simp only [Pi.smul_apply, aeZ]
  rw [bbL, bbL]
  rw [sCr]
  rw [(g.jd x).inverse.map_smul]
private lemma nP6 (D : aO g)
    (x u v : Qa ℝ (Fin n)) :
    DifferentiableAt ℝ (D.aeZ u v) x :=
  (D.bZO x u v).differentiableAt (by simp)
theorem bRY (D : aO g)
    (x : Qa ℝ (Fin n)) :
    ∃ A : MultilinearMap ℝ (fun _ : Fin 4 => Qa ℝ (Fin n)) ℝ,
      ∀ v, D.jW x (v 0) (v 1) (v 2) (v 3) = A v := by
  let R : (Fin 4 → Qa ℝ (Fin n)) → ℝ := fun v =>
    g.jd x
      (fderiv ℝ (D.aeZ (v 1) (v 3)) x (v 0) +
        D.aeZ (v 0) (D.aeZ (v 1) (v 3) x) x -
      (fderiv ℝ (D.aeZ (v 0) (v 3)) x (v 1) +
        D.aeZ (v 1) (D.aeZ (v 0) (v 3) x) x)) (v 2)
  have hadd (v : Fin 4 → Qa ℝ (Fin n)) (i : Fin 4)
      (a b : Qa ℝ (Fin n)) :
      R (Function.update v i (a + b)) = R (Function.update v i a) +
        R (Function.update v i b) := by
    fin_cases i <;>
      simp [R, g7K, g7J,
        fderiv_add, nP6, map_add, map_sub,
        add_apply, sub_apply] <;> ring
  have hsmul (v : Fin 4 → Qa ℝ (Fin n)) (i : Fin 4)
      (c : ℝ) (a : Qa ℝ (Fin n)) :
      R (Function.update v i (c • a)) = c • R (Function.update v i a) := by
    fin_cases i <;>
      simp [R, g7L, glB,
        fderiv_const_smul, nP6, map_add, map_sub,
        map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul] <;> ring
  refine ⟨MultilinearMap.mk' R hadd hsmul, ?_⟩
  intro v
  change g.inner x (D.curvature x (v 0) (v 1) (v 3)) (v 2) = R v
  rw [bZJ]
  rfl
theorem kIJ
    {α : Type*} {l : Filter α}
    {aa1 : α → RiemannianMetric n (Qa ℝ (Fin n))}
    (aiq : ∀ a, aO (aa1 a)) (D : aO g)
    (x : Qa ℝ (Fin n))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (Qa ℝ (Fin n)))
    (hzero : Tendsto (fun a => (aa1 a).jd x) l
      (𝓝 (g.jd x)))
    (hone : Tendsto (fun a => fderiv ℝ (aa1 a).jd x) l
      (𝓝 (fderiv ℝ g.jd x)))
    (htwo : Tendsto
      (fun a => fderiv ℝ (fderiv ℝ (aa1 a).jd) x) l
      (𝓝 (fderiv ℝ (fderiv ℝ g.jd) x))) :
    Tendsto (fun a => (aiq a).iQ x) l
      (𝓝 (D.iQ x)) := by
  have e9i (a : α) : ∃ A : MultilinearMap ℝ
      (fun _ : Fin 4 => Qa ℝ (Fin n)) ℝ,
      ∀ v, (aiq a).jW x (v 0) (v 1) (v 2) (v 3) = A v :=
    (aiq a).bRY x
  have hA : ∃ A : MultilinearMap ℝ
      (fun _ : Fin 4 => Qa ℝ (Fin n)) ℝ,
      ∀ v, D.jW x (v 0) (v 1) (v 2) (v 3) = A v :=
    D.bRY x
  apply sCg aiq D x b e9i hA
  · intro i j
    have hev : Ql
        (fun q : Qa ℝ (Fin n) →L[ℝ]
          Qa ℝ (Fin n) →L[ℝ] ℝ => q (b i) (b j)) := by
      fun_prop
    exact hev.continuousAt.tendsto.comp hzero
  · intro i
    exact fDi aiq D x
      (b (i 0)) (b (i 1)) (b (i 2)) (b (i 3)) hzero hone htwo
theorem e9j
    {α : Type*} {l : Filter α}
    {aa1 : α → RiemannianMetric n (Qa ℝ (Fin n))}
    (aiq : ∀ a, aO (aa1 a)) (D : aO g)
    (x : Qa ℝ (Fin n))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (Qa ℝ (Fin n)))
    (h : ∀ r : ℕ, r ≤ 2 → ∀ a c : ι,
      Tendsto (fun i => iteratedFDeriv ℝ r
        (fun y => (aa1 i).inner y (b a) (b c)) x) l
        (𝓝 (iteratedFDeriv ℝ r (fun y => g.inner y (b a) (b c)) x))) :
    Tendsto (fun a => (aiq a).iQ x) l
      (𝓝 (D.iQ x)) := by
  obtain ⟨hzero, hone, htwo⟩ :=
    RiemannianMetric.em9 x b h
  exact kIJ aiq D x b hzero hone htwo
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma sCU
    (D : aO g) (hD : D.adt) (x : M)
    (a b c d : Qb (𝓡 n) x) :
    D.j7 (D.j7 D.v9)
        x ![a, b, c, d] =
      ∑ i, D.j7 (D.j7 D.wX)
        x ![a, b, c, g.orthonormalBasis x i, d, g.orthonormalBasis x i] := by
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective ![2, 3, 0, 4, 1] (by decide)
  let S : r6 n M 5 := fun y z =>
    D.j7 D.wX y (z ∘ σ)
  have hS : vX S :=
    PoincareMT.vX.perm (hD.2.2.1 _ _ hD.1) σ
  have heq : D.j7 D.v9 = g.ak7 S := by
    funext y z
    have hz : z = ![z 0, z 1, z 2] := by ext i; fin_cases i <;> rfl
    rw [hz, D.fDj hD]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    ext j
    fin_cases j <;> rfl
  rw [heq]
  have h := D.cq1 hS x a ![b, c, d]
  rw [Matrix.Fin.cons_vecCons] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [show S = (fun y z => D.j7 D.wX y (z ∘ σ))
    from rfl, D.bpY]
  congr 1
  ext j
  fin_cases j <;> rfl
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
namespace PoincareMT
lemma aO.adt.atH
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} {D : aO g}
    (hD : D.adt) :
    Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ D.aF := by
  intro x
  have h := (hD.2.1.ak7 (g := g)).ceh
    (x := x) (X := fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i)
  convert h using 1
  funext y
  unfold RiemannianMetric.ak7 aO.aF
  apply Finset.sum_congr rfl
  intro i _
  rfl
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem n0f (D : aO g)
    {f : M → ℝ} {x : M} (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x) :
    let q := fun y => g.inner y (D.gradient f y) (D.gradient f y)
    g.inner x (D.gradient q x) (D.gradient q x) ≤
      4 * q x * (∑ i, ∑ j, (D.k8 f x
        (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  rw [D.d3p]
  simp_rw [D.emE hf, D.g8r hf,
    D.aHf hf]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := real_inner_mul_inner_self_le
    (D.connection (D.gradient f) x (g.orthonormalBasis x i)) (D.gradient f x)
  change (2 * inner ℝ (D.connection (D.gradient f) x (g.orthonormalBasis x i))
      (D.gradient f x)) ^ 2 ≤
    4 * inner ℝ (D.gradient f x) (D.gradient f x) *
      inner ℝ (D.connection (D.gradient f) x (g.orthonormalBasis x i))
        (D.connection (D.gradient f) x (g.orthonormalBasis x i))
  nlinarith only [h]
theorem tgO (D : aO g)
    {F : ℝ × M → ℝ} {t : ℝ}
    (hF : ∀ x, Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (t, x))
    (alz : ∀ x, Qj (fun s => F (s, x))
      (D.laplacian (fun y => F (t, y)) x) t) (x : M) :
    deriv (fun s => F (s, x) ^ 2) t -
      D.laplacian (fun y => F (t, y) ^ 2) x =
      -2 * g.inner x (D.gradient (fun y => F (t, y)) x)
        (D.gradient (fun y => F (t, y)) x) := by
  have hs : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => F (t, y)) := by
    intro y
    exact (hF y).comp y (contMDiffAt_const.prodMk contMDiffAt_id)
  have hd := (alz x).pow 2
  simp only [Pi.pow_def] at hd
  rw [hd.deriv, D.g8s hs]
  norm_num
theorem tgT (D : aO g)
    {F : ℝ × M → ℝ} {t : ℝ}
    (hF : ∀ x, Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (t, x))
    (alz : ∀ x, Qj (fun s => F (s, x))
      (D.laplacian (fun y => F (t, y)) x) t) (x : M) :
    deriv (fun s => g.inner x (D.gradient (fun y => F (s, y)) x)
        (D.gradient (fun y => F (s, y)) x)) t -
      D.laplacian (fun y => g.inner y (D.gradient (fun z => F (t, z)) y)
        (D.gradient (fun z => F (t, z)) y)) x =
      -2 * (∑ i, ∑ j, (D.k8 (fun y => F (t, y)) x
        (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2) -
      2 * D.e4 x (D.gradient (fun y => F (t, y)) x)
        (D.gradient (fun y => F (t, y)) x) := by
  have hs : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => F (t, y)) := by
    intro y
    exact (hF y).comp y (contMDiffAt_const.prodMk contMDiffAt_id)
  rw [(D.enr (hF x) alz).deriv,
    D.d2w hs]
  ring
theorem tgU (D : aO g)
    {F : ℝ × M → ℝ} {t k ε : ℝ} (hk : 0 ≤ k) (hε : 0 < ε)
    (hF : ∀ x, Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (t, x))
    (alz : ∀ x, Qj (fun s => F (s, x))
      (D.laplacian (fun y => F (t, y)) x) t)
    (x : M)
    (m5 : -k * g.inner x (D.gradient (fun y => F (t, y)) x)
        (D.gradient (fun y => F (t, y)) x) ≤
      D.e4 x (D.gradient (fun y => F (t, y)) x)
        (D.gradient (fun y => F (t, y)) x)) :
    let w := fun s y => Real.sqrt (g.inner y (D.gradient (fun z => F (s, z)) y)
      (D.gradient (fun z => F (s, z)) y) + ε)
    deriv (fun s => w s x) t - D.laplacian (w t) x ≤ k * w t x := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let q := fun s y => g.inner y (D.gradient (fun z => F (s, z)) y)
    (D.gradient (fun z => F (s, z)) y)
  let w := fun s y => Real.sqrt (q s y + ε)
  let H := ∑ i, ∑ j, (D.k8 (fun y => F (t, y)) x
    (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2
  have hH : 0 ≤ H :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hqpos (s : ℝ) (y : M) : 0 ≤ q s y := by
    change 0 ≤ inner ℝ (D.gradient (fun z => F (s, z)) y)
      (D.gradient (fun z => F (s, z)) y)
    exact real_inner_self_nonneg
  have hpos (s : ℝ) (y : M) : 0 < q s y + ε := add_pos_of_nonneg_of_pos (hqpos s y) hε
  have ar3 (s : ℝ) (y : M) : 0 < w s y := Real.sqrt_pos.mpr (hpos s y)
  have dkF (s : ℝ) (y : M) : w s y ^ 2 = q s y + ε := Real.sq_sqrt (hpos s y).le
  have hs (y : M) : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun z => F (t, z)) y :=
    (hF y).comp y (contMDiffAt_const.prodMk contMDiffAt_id)
  have hq (y : M) : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (q t) y := by
    have hg := D.aH7 (hs y)
    have hi := ((g.contMDiff y).clm_bundle_apply hg).clm_bundle_apply hg
    exact (Bundle.contMDiffAt_totalSpace.mp hi).2
  have hw (y : M) : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (w t) y :=
    (Real.contDiffAt_sqrt (hpos t y).ne').contMDiffAt.comp y
      ((hq y).add contMDiffAt_const)
  have hshift (y : M) : mvfderiv (𝓡 n) (fun z => q t z + ε) y =
      mvfderiv (𝓡 n) (q t) y := by
    simp only [mvfderiv_fun_add ((hq y).mdifferentiableAt (by simp)) mdifferentiableAt_const,
      mvfderiv_const, add_zero]
  have eJt : D.gradient (fun y => q t y + ε) x = D.gradient (q t) x := by
    simp only [gradient, hshift]
  have tgV : D.laplacian (fun y => q t y + ε) x = D.laplacian (q t) x := by
    simp only [laplacian, k8, axg, hshift]
  have oR := D.biq ((hw x).mdifferentiableAt (by simp))
    ((hw x).mdifferentiableAt (by simp))
  simp only [← pow_two, dkF, eJt] at oR
  have fFq : g.inner x (D.gradient (q t) x) (D.gradient (q t) x) =
      4 * w t x ^ 2 * g.inner x (D.gradient (w t) x) (D.gradient (w t) x) := by
    rw [oR]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  have d4c := D.n0f (hs x)
  change g.inner x (D.gradient (q t) x) (D.gradient (q t) x) ≤ 4 * q t x * H at d4c
  rw [fFq] at d4c
  have tgW : g.inner x (D.gradient (w t) x) (D.gradient (w t) x) ≤ H := by
    apply (mul_le_mul_iff_right₀ (show 0 < 4 * w t x ^ 2 from
      mul_pos (by norm_num) (sq_pos_of_pos (ar3 t x)))).mp
    nlinarith only [d4c, congrArg (fun z => 4 * z * H) (dkF t x),
      mul_nonneg hε.le hH]
  have ab7 := D.g8s hw x
  simp only [dkF, tgV] at ab7
  have hdq := D.enr (hF x) alz
  have hdw := (hdq.add_const ε).sqrt (hpos t x).ne'
  change Qj (fun s => w s x) _ t at hdw
  have htime : 2 * w t x * deriv (fun s => w s x) t = deriv (fun s => q s x) t := by
    rw [hdw.deriv, hdq.deriv]
    change 2 * w t x * (_ / (2 * w t x)) = _
    field_simp [(ar3 t x).ne']
  have n7i := D.tgT hF alz x
  change deriv (fun s => q s x) t - D.laplacian (q t) x = -2 * H - _ at n7i
  change deriv (fun s => w s x) t - D.laplacian (w t) x ≤ k * w t x
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * w t x from
    mul_pos (by norm_num) (ar3 t x))).mp
  nlinarith only [htime, ab7, n7i, tgW, m5,
    congrArg (fun z => 2 * k * z) (dkF t x), mul_nonneg hk hε.le]
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.Homothety
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [T2Space M] {g : RiemannianMetric n M}
noncomputable def a9V (D : aO g) (x : M) :
    Qb (𝓡 n) x →ₗ[ℝ] Qb (𝓡 n) x →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (D.e4 x)
    (fun u u' v ↦ by
      simp only [aO.e4, ← eoA, map_add,
        LinearMap.add_apply, Finset.sum_add_distrib])
    (fun c u v ↦ by
      simp only [aO.e4, ← eoA, map_smul,
        LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum])
    (fun u v v' ↦ by
      simp only [aO.e4, ← eoA, map_add,
        LinearMap.add_apply, Finset.sum_add_distrib])
    (fun c u v ↦ by
      simp only [aO.e4, ← eoA, map_smul,
        LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum])
theorem cGF (D : aO g) (x : M)
    (u v : Qb (𝓡 n) x) : a9V D x u v = D.e4 x u v := rfl
theorem cPb (D : aO g) (x : M) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (Qb (𝓡 n) x))
      (u v : Qb (𝓡 n) x),
      D.e4 x u v = ∑ i, D.jW x u (b i) v (b i) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x
  intro ι _ b u v
  exact n2d ((crx D x u).flip v)
    (g.orthonormalBasis x) b
theorem fFH (D : aO g) (x : M) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (Qb (𝓡 n) x)),
      D.aF x = ∑ i, D.e4 x (b i) (b i) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x
  intro ι _ b
  exact n2d (a9V D x) (g.orthonormalBasis x) b
theorem s6l (D : aO g) (x : M) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (Qb (𝓡 n) x)),
      D.iQ x = Real.sqrt
        (∑ i, ∑ j, ∑ k, ∑ l, (D.jW x (b i) (b j) (b k) (b l)) ^ 2) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x
  intro ι _ b
  exact congrArg Real.sqrt (jkQ
    (crx D x) (g.orthonormalBasis x) b)
end PoincareMT.Homothety
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.LoopSpace
variable {M : Type u} [Qc M]
  [Qd lQ M] [Qf (𝓡 3) ∞ M]
noncomputable def jgv (g : RiemannianMetric 3 M)
    (γ : yW (M := M)) (F : aW → M)
    (hF : Qh (𝓡 2) (𝓡 3) 1 F) (fq : ∀ z : q9, F z.val = γ z) :
    aok g γ := by
  let K := (jgw g hF).choose
  have hK := (jgw g hF).choose_spec
  exact {
    map := F
    b4t := hF.continuous.continuousOn
    beY := Filter.Eventually.of_forall
      (fun z _ => hF.mdifferentiableAt one_ne_zero)
    reparameterization := {
      map := id
      inverse := id
      tA := fun _ => rfl
      z7 := fun _ => rfl
      continuous_map := continuous_id
      bp3 := continuous_id }
    aBy := fq
    axD := K
    aLK := hK.1
    bZR := hK.2
    a2y := sFY g hF
    bKV := sFZ g F }
theorem sF0 (g : RiemannianMetric 3 M)
    (γ : yW (M := M)) (F : aW → M)
    (hF : Qh (𝓡 2) (𝓡 3) 1 F) (fq : ∀ z : q9, F z.val = γ z) :
    (jgv g γ F hF fq).area = dxr g F := rfl
end PoincareMT.LoopSpace
end
section
open Set Filter Real
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.LoopSpace
noncomputable def aoc (t : ℝ) : aW := !₂[-sin t, cos t]
theorem b4w (t : ℝ) : Qj lO (aoc t) t := by
  have h : Qj (fun s : ℝ => ![cos s, sin s]) ![-sin t, cos t] t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_cos t
    · exact hasDerivAt_sin t
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt t h
variable {M : Type u} [Qc M]
  [Qd lQ M] [Qf (𝓡 3) ∞ M]
theorem kJ1 (C : ℝ × (M × M) → M)
    (p : M) (γ : yW (M := M)) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    b85 C p γ (r • lO t) =
      C (ay0 r, p, qo γ t) := by
  have hnorm : ‖r • lO t‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, amC, mul_one]
  have hz : r • lO t ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    exact hr.ne' hnorm.symm
  have hrad : aCW (r • lO t) = lO t := by
    rw [aCW, hnorm, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rw [b85, if_neg hz, hnorm, hrad]
  rfl
theorem sGj (C : ℝ × (M × M) → M)
    (p : M) (γ : yW (M := M)) {r : ℝ} (hr : 0 < r) (t : ℝ)
    (hF : Qe (𝓡 2) (𝓡 3) (b85 C p γ) (r • lO t))
    (hC : Qe (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
      (ay0 r, p, qo γ t)) :
    mfderiv (𝓡 2) (𝓡 3) (b85 C p γ) (r • lO t) (lO t) =
      deriv ay0 r •
        mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
          (ay0 r, p, qo γ t) (1, 0, 0) := by
  let δ : ℝ → aW := fun s => s • lO t
  have hδ : Qj δ (lO t) r := by
    simpa +instances only [one_smul] using! (hasDerivAt_id r).smul_const (lO t)
  have hδM : Qe 𝓘(ℝ, ℝ) (𝓡 2) δ r :=
    hδ.differentiableAt.mdifferentiableAt
  have hδv : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) δ r 1 = lO t := by
    simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using! hδ.deriv
  have hχ : Qe 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ay0 r :=
    eHX.contMDiff.mdifferentiableAt (by simp)
  have anc : Qe 𝓘(ℝ, ℝ)
      (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3)))
      (fun s => (ay0 s, p, qo γ t)) r :=
    hχ.prodMk (mdifferentiableAt_const.prodMk mdifferentiableAt_const)
  have heq : (b85 C p γ ∘ δ) =ᶠ[𝓝 r]
      (fun s => C (ay0 s, p, qo γ t)) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact kJ1 C p γ hs t
  have hderiv := congrArg (fun D => D (1 : ℝ))
    (heq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3))
  erw [mfderiv_comp_apply r hF hδM, hδv] at hderiv
  have hchain := mfderiv_comp_apply_of_eq r hC anc rfl (1 : ℝ)
  erw [mfderiv_prodMk hχ (mdifferentiableAt_const.prodMk mdifferentiableAt_const),
    mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_const] at hchain
  simp only [mfderiv_const] at hchain
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
      (fun s => C (ay0 s, p, qo γ t)) r 1 =
    mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
      (ay0 r, p, qo γ t)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ay0 r 1, 0, 0) at hchain
  have hχv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ay0 r 1 = deriv ay0 r := by
    simpa +instances only [mfderiv_eq_fderiv] using!
      (fderiv_apply_one_eq_deriv : fderiv ℝ ay0 r 1 = deriv ay0 r)
  erw [hχv] at hchain
  apply hderiv.trans (hchain.trans ?_)
  have hv : (deriv ay0 r, 0, 0) = deriv ay0 r •
      ((1, 0, 0) : ℝ × (lQ × lQ)) := by simp
  erw [hv, map_smul]
theorem sGk (C : ℝ × (M × M) → M)
    (p : M) (γ : yW (M := M)) {r : ℝ} (hr : 0 < r) (t : ℝ)
    (hF : Qe (𝓡 2) (𝓡 3) (b85 C p γ) (r • lO t))
    (hC : Qe (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
      (ay0 r, p, qo γ t)) :
    mfderiv (𝓡 2) (𝓡 3) (b85 C p γ) (r • lO t)
        (r • aoc t) =
      mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
        (ay0 r, p, qo γ t)
        (0, 0, jV (qo γ) t) := by
  let δ : ℝ → aW := fun s => r • lO s
  have hδ : Qj δ (r • aoc t) t := (b4w t).const_smul r
  have hδM : Qe 𝓘(ℝ, ℝ) (𝓡 2) δ t :=
    hδ.differentiableAt.mdifferentiableAt
  have hδv : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) δ t 1 = r • aoc t := by
    simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using! hδ.deriv
  have hγ : Qe 𝓘(ℝ, ℝ) (𝓡 3) (qo γ) t :=
    (bn9 γ t).mdifferentiableAt one_ne_zero
  have anc : Qe 𝓘(ℝ, ℝ)
      (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3)))
      (fun s => (ay0 r, p, qo γ s)) t :=
    mdifferentiableAt_const.prodMk (mdifferentiableAt_const.prodMk hγ)
  have heq : b85 C p γ ∘ δ =
      (fun s => C (ay0 r, p, qo γ s)) :=
    funext (kJ1 C p γ hr)
  have hderiv := mfderiv_comp_apply t hF hδM (1 : ℝ)
  erw [heq, hδv] at hderiv
  have hchain := mfderiv_comp_apply_of_eq t hC anc rfl (1 : ℝ)
  erw [mfderiv_prodMk mdifferentiableAt_const (mdifferentiableAt_const.prodMk hγ),
    mfderiv_prodMk mdifferentiableAt_const hγ] at hchain
  simp only [mfderiv_const] at hchain
  exact hderiv.symm.trans hchain
end PoincareMT.LoopSpace
end
section
open Set Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.LoopSpace
variable {M : Type u} [Qc M]
  [Qd lQ M] [Qf (𝓡 3) ∞ M]
theorem kJT :
    Ql (fun v : ℝ × (M × M) =>
      (⟨v, (1, 0, 0)⟩ :
        Qm (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (ℝ × (M × M)))) := by
  have ht : Ql (fun v : ℝ × (M × M) =>
      (⟨v.1, 1⟩ : Qm 𝓘(ℝ, ℝ) ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_fst.prodMk continuous_const)
  have hp : Ql (fun v : ℝ × (M × M) =>
      (⟨v.2, 0⟩ : Qm ((𝓡 3).prod (𝓡 3)) (M × M))) :=
    (Bundle.Trivialization.continuous_zeroSection ℝ).comp continuous_snd
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ))
    (I' := (𝓡 3).prod (𝓡 3)) (M := ℝ) (M' := M × M) (n := 0)).continuous.comp
      (ht.prodMk hp)
theorem jgB [T2Space M]
    (g : RiemannianMetric 3 M) (hcompact : Qt (univ : Set M))
    (C : ℝ × (M × M) → M) {L : Set (M × M)} (hL : Qt L)
    (hC : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ L,
      Qg (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C x) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ L, g.cV (C x)
        (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C x (1, 0, 0)) ≤ A) ∧
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ L, ∀ v : Qb (𝓡 3) x.2.2,
        g.cV (C x)
          (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C x (0, 0, v)) ≤
            B * g.cV x.2.2 v) := by
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle lQ (Qb (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let D := mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
  have htime : Qp (fun x => ‖D x (1, 0, 0)‖) (Icc (0 : ℝ) 1 ×ˢ L) := by
    intro x hx
    exact (Poincare.VectorBundle.jgC.continuousAt.comp
      ((c7z (hC x hx)).comp
        kJT.continuousAt)).continuousWithinAt
  obtain ⟨A, hA⟩ := (isCompact_Icc.prod hL).exists_bound_of_continuousOn htime
  let Q : Set (Qm (𝓡 3) M) := {v | v.proj ∈ (univ : Set M) ∧ ‖v.2‖ ≤ 1}
  have hQ : Qt Q := Poincare.VectorBundle.kJU hcompact 1
  let S : Set (ℝ × (M × Qm (𝓡 3) M)) :=
    (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ Q)) ∩ {v | (v.2.1, v.2.2.proj) ∈ L}
  have r8 : Ql (fun v : ℝ × (M × Qm (𝓡 3) M) =>
      (v.2.1, v.2.2.proj)) := continuous_snd.fst.prodMk
        ((FiberBundle.continuous_proj lQ (Qb (𝓡 3))).comp continuous_snd.snd)
  have hS : Qt S := (isCompact_Icc.prod (hcompact.prod hQ)).inter_right
    (hL.isClosed.preimage r8)
  have hlast : Qp (fun v : ℝ × (M × Qm (𝓡 3) M) =>
      ‖D (v.1, v.2.1, v.2.2.proj) (0, 0, v.2.2.2)‖) S := by
    intro v hv
    exact (Poincare.VectorBundle.jgC.continuousAt.comp
      ((c7z
        (hC (v.1, v.2.1, v.2.2.proj) ⟨hv.1.1, hv.2⟩)).comp
        nRt.continuousAt)).continuousWithinAt
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hlast
  refine ⟨max A 0, max B 0, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro x hx
    exact (le_abs_self _).trans ((hA x hx).trans (le_max_left _ _))
  · intro x hx v
    change ‖D x (0, 0, v)‖ ≤ max B 0 * ‖v‖
    by_cases hv : v = 0
    · subst v
      change ‖D x 0‖ ≤ max B 0 * ‖(0 : Qb (𝓡 3) x.2.2)‖
      erw [map_zero]
      simp
    · let w : Qb (𝓡 3) x.2.2 := ‖v‖⁻¹ • v
      have hw : ‖w‖ = 1 := norm_smul_inv_norm hv
      have hmem : (x.1, x.2.1, (⟨x.2.2, w⟩ : Qm (𝓡 3) M)) ∈ S :=
        ⟨⟨hx.1, mem_univ _, mem_univ _, hw.le⟩, hx.2⟩
      have hb : ‖D x (0, 0, w)‖ ≤ max B 0 :=
        (le_abs_self _).trans ((hB _ hmem).trans (le_max_left _ _))
      have heq : (0, 0, w) = ‖v‖⁻¹ •
          ((0, 0, v) : Qb (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) x) := by
        change (0, 0, w) = (‖v‖⁻¹ • (0 : ℝ), ‖v‖⁻¹ • (0 : lQ), ‖v‖⁻¹ • v)
        simp [w]
      erw [heq] at hb
      erw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v))] at hb
      exact (div_le_iff₀ (norm_pos_iff.mpr hv)).mp (by simpa [div_eq_mul_inv, mul_comm] using hb)
theorem sF9 [T2Space M]
    (g : RiemannianMetric 3 M) (hcompact : Qt (univ : Set M)) :
    ∃ (C : ℝ × (M × M) → M) (U : Set (M × M)) (A B : ℝ),
      IsOpen U ∧ diagonal M ⊆ U ∧ 0 ≤ A ∧ 0 ≤ B ∧
      (∀ p q, C (0, p, q) = q) ∧
      (∀ v ∈ U, C (1, v) = v.1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ U,
        Qg (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ U, g.cV (C x)
        (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C x (1, 0, 0)) ≤ A) ∧
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ U, ∀ v : Qb (𝓡 3) x.2.2,
        g.cV (C x)
          (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C x (0, 0, v)) ≤
            B * g.cV x.2.2 v) := by
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  obtain ⟨C, U, hU, gl5, h0, h1, -, hC⟩ := eHW (𝓡 3) hcompact 1
  obtain ⟨L, hL, fDE, hLU⟩ := exists_compact_between isCompact_diagonal hU gl5
  have hCL : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ L,
      Qg (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C x :=
    fun x hx => hC x ⟨hx.1, hLU hx.2⟩
  obtain ⟨A, B, hA, hB, ht, hq⟩ := jgB g hcompact C hL hCL
  refine ⟨C, interior L, A, B, isOpen_interior, fDE, hA, hB, h0, ?_, ?_, ?_, ?_⟩
  · exact fun v hv => h1 v (hLU (interior_subset hv))
  · exact fun x hx => hCL x ⟨hx.1, interior_subset hx.2⟩
  · exact fun x hx => ht x ⟨hx.1, interior_subset hx.2⟩
  · exact fun x hx => hq x ⟨hx.1, interior_subset hx.2⟩
end PoincareMT.LoopSpace
end
section
open Set Function MeasureTheory TopologicalSpace
open Poincare.EuclideanSpace Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.RiemannianMetric
private theorem tyS {n : ℕ}
    {F : Qa ℝ (Fin (n + 1)) → ℝ}
    (hF : Ql F) (hFc : Qr F) :
    Ql (fun c : ℝ => ∫ y : Qa ℝ (Fin n), F (aJs c y)) := by
  let K := aYw '' tsupport F
  have hK : Qt K := hFc.isCompact.image (nLv n)
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support hK
  · have h := hF.comp (eGU n).continuous
    exact h.continuousOn
  · intro c y _ hy
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact hy ⟨aJs c y, hmem, kFr c y⟩
variable {n : ℕ} {M : Type*} [Qc M]
  [Qo M] [Qy M] [T3Space M]
  [Qd (Qa ℝ (Fin (n + 1))) M]
  [Qf (𝓡 (n + 1)) ∞ M]
  (g : RiemannianMetric (n + 1) M)
  {f : M → ℝ} (hf : Qh (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
  (U : Opens M)
  (hreg : ∀ x ∈ U, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0)
include hf in
theorem kVw
    {h : M → ℝ} (hc : Qr h) :
    Qr (fun c : ℝ => ∫ z, h (aai f U c z)
      ∂g.awL hf U hreg c) := by
  apply HasCompactSupport.intro (hc.isCompact.image hf.continuous)
  intro c hc
  apply integral_eq_zero_of_ae
  filter_upwards [] with z
  apply image_eq_zero_of_notMem_tsupport
  intro hz
  exact hc ⟨aai f U c z, hz, z.2⟩
include hf hreg in
theorem tyT
    (e : Qq (Qa ℝ (Fin (n + 1))) M)
    (heU : e.target ⊆ U) (hef : ∀ y ∈ e.source, f (e y) = y 0)
    (he : Qi (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ e e.source)
    (hei : Qi (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ e.symm e.target)
    {h : M → ℝ} (hh : Ql h) (hc : Qr h)
    (hs : tsupport h ⊆ e.target) :
    Ql (fun c : ℝ => ∫ z, h (aai f U c z)
      ∂g.awL hf U hreg c) := by
  let F := fun x => azX e h x * g.dlA e x
  have hD : e.MDifferentiable (𝓡 (n + 1)) (𝓡 (n + 1)) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hρ : Qp (g.zR e) e.source := by
    intro x hx
    exact (g.aFq
      (he.contMDiffAt (e.open_source.mem_nhds hx))
      (hD.mfderiv_injective hx)).1.continuousAt.continuousWithinAt
  have hσ : Qp (g.dlA e) e.source := by
    apply (hρ.mul ((g.cqP hf).comp_continuousOn e.continuousOn)).congr
    intro x hx
    exact g.kVz hf e hef he hei hx
  have hF : Ql F :=
    ((ocI e hh hc hs).continuousOn.mul hσ).continuous_of_tsupport_subset
      e.open_source (tsupport_mul_subset_left.trans (gp7 e hc hs))
  have hFc : Qr F := (dN8 e hc hs).mul_right
  apply (tyS hF hFc).congr
  intro c
  rw [g.kVv hf U hreg c e heU hef he hei
    hh.continuousOn ((subset_tsupport h).trans hs)]
  rw [← integral_indicator (e.open_source.preimage (jdN c).continuous).measurableSet]
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hy : aJs c y ∈ e.source
  · simp [F, azX, hy]
  · simp [F, azX, hy]
include hf hreg in
theorem eHh
    {h : M → ℝ} (hh : Ql h) (hc : Qr h)
    (hs : tsupport h ⊆ U) :
    Ql (fun c : ℝ => ∫ z, h (aai f U c z)
      ∂g.awL hf U hreg c) := by
  classical
  let : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin (n + 1))) M
  let eAt : ∀ p : M, p ∈ tsupport h →
      Qq (Qa ℝ (Fin (n + 1))) M := fun p hp =>
    Classical.choose (dLU hf U (hs hp) (hreg p (hs hp)))
  have kVA : ∀ (p : M) (hp : p ∈ tsupport h), p ∈ (eAt p hp).target :=
    fun p hp => (Classical.choose_spec (dLU hf U (hs hp)
      (hreg p (hs hp)))).1
  have joj : ∀ (p : M) (hp : p ∈ tsupport h), (eAt p hp).target ⊆ U :=
    fun p hp => (Classical.choose_spec (dLU hf U (hs hp)
      (hreg p (hs hp)))).2.1
  have jok : ∀ (p : M) (hp : p ∈ tsupport h),
      Qi (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (eAt p hp) (eAt p hp).source :=
    fun p hp => (Classical.choose_spec (dLU hf U (hs hp)
      (hreg p (hs hp)))).2.2.1
  have jol : ∀ (p : M) (hp : p ∈ tsupport h),
      Qi (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (eAt p hp).symm (eAt p hp).target :=
    fun p hp => (Classical.choose_spec (dLU hf U (hs hp)
      (hreg p (hs hp)))).2.2.2.1
  have jom : ∀ (p : M) (hp : p ∈ tsupport h) (y : Qa ℝ (Fin (n + 1))),
      y ∈ (eAt p hp).source → f ((eAt p hp) y) = y 0 :=
    fun p hp => (Classical.choose_spec (dLU hf U (hs hp)
      (hreg p (hs hp)))).2.2.2.2
  have hcover : tsupport h ⊆ ⋃ p : tsupport h, (eAt p p.2).target := by
    intro x hx
    exact mem_iUnion_of_mem ⟨x, hx⟩ (kVA x hx)
  obtain ⟨s, H, biK, cZe, eKW, e94⟩ :=
    Poincare.bRN.ocJ
      (fun p : tsupport h => (eAt p p.2).target)
      (fun p => (eAt p p.2).open_target) hh hc hcover
  have hlocal : ∀ i : s, Ql (fun c : ℝ => ∫ z, H i (aai f U c z)
      ∂g.awL hf U hreg c) := fun i =>
    g.tyT hf U hreg (eAt i.1 i.1.2)
      (joj i.1 i.1.2) (jom i.1 i.1.2) (jok i.1 i.1.2)
      (jol i.1 i.1.2) (biK i) (cZe i)
      ((eKW i).trans inter_subset_left)
  have hinner : ∀ (c : ℝ) (i : s), Integrable (fun z => H i (aai f U c z))
      (g.awL hf U hreg c) := fun c i =>
    g.hM8 hf U hreg c
      (biK i) (cZe i) (((eKW i).trans inter_subset_right).trans hs)
  apply (continuous_finsetSum Finset.univ (fun i _ => hlocal i)).congr
  intro c
  rw [← integral_finsetSum _ (fun i _ => hinner c i)]
  apply integral_congr_ae
  filter_upwards [] with z
  exact e94 (aai f U c z)
end PoincareMT.RiemannianMetric
end
section
open Set MeasureTheory TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qo M] [Qy M] [T3Space M]
  [Qd (Qa ℝ (Fin (n + 1))) M]
  [Qf (𝓡 (n + 1)) ∞ M]
  (g : RiemannianMetric (n + 1) M)
  {f : M → ℝ} (hf : Qh (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
  (U : Opens M)
  (hreg : ∀ x ∈ U, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0)
theorem jon
    {h : M → ℝ} (hh : Ql h) (hc : Qr h)
    (hs : tsupport h ⊆ U) {w : ℝ → ℝ} (hw : Ql w) :
    (∫ x, w (f x) * h x * g.cV x (g.gradient f x) ∂g.e6) =
      ∫ c : ℝ, w c * ∫ z, h (aai f U c z)
        ∂g.awL hf U hreg c := by
  have hsupport : tsupport (fun x => w (f x) * h x) ⊆ U :=
    tsupport_mul_subset_right.trans hs
  have hi := g.kVx hf U hreg ((hw.comp hf.continuous).mul hh)
    hc.mul_left hsupport
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    change w (f x) * h x * g.cV x (g.gradient f x) = 0
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht)), mul_zero,
      zero_mul])] at hi
  have hleft : (∫ x, w (f x) * h x * g.cV x (g.gradient f x)
      ∂g.e6) =
      ∫ x, (w ∘ f * h) x * g.cV x (g.gradient f x)
        ∂g.e6 := by
    apply integral_congr_ae
    filter_upwards [] with x
    rfl
  rw [hleft, hi]
  apply integral_congr_ae
  filter_upwards [] with c
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  have hz : f (aai f U c z) = c := z.2
  change w (f (aai f U c z)) * h (aai f U c z) = _
  rw [hz]
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology BigOperators
universe u v w
namespace PoincareMT.q6
variable {E H : Type*} [Qk E] [Qw ℝ E]
  [Qc H] {J : ModelWithCorners ℝ E H}
  {N : Type u} [Qc N] [Qd H N]
private theorem dwW {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : N → Matrix ι ι ℝ) (x : N)
    (hG : ∀ i j, Qg J 𝓘(ℝ, ℝ) ∞ (fun y => G y i j) x) :
    Qg J 𝓘(ℝ, ℝ) ∞ (fun y => (G y).det) x := by
  simp only [Matrix.det_apply']
  exact ContMDiffAt.sum fun σ _ =>
    contMDiffAt_const.mul (ContMDiffAt.prod fun i _ => hG (σ i) i)
private theorem d2r {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : N → Matrix ι ι ℝ) (x : N)
    (hG : ∀ i j, Qg J 𝓘(ℝ, ℝ) ∞ (fun y => G y i j) x)
    (hx : (G x).det ≠ 0) (i j : ι) :
    Qg J 𝓘(ℝ, ℝ) ∞ (fun y => (G y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((dwW G x hG).inv₀ hx).mul
  apply dwW
  intro a b
  by_cases ha : a = j
  · subst a
    simpa using (contMDiffAt_const (I := J) (x := x) (n := ∞)
      (c := (Pi.single i (1 : ℝ) : ι → ℝ) b))
  · simpa [Matrix.updateRow_apply, ha] using hG a b
variable {n m : ℕ} {X : Type v} {Y : Type w} [Qc X] [Qc Y]
  [Qd (Qa ℝ (Fin n)) X]
  [Qd (Qa ℝ (Fin m)) Y]
  [Qf (𝓡 n) ∞ X] [Qf (𝓡 m) ∞ Y]
local notation "TX" => TangentSpace (𝓡 n) (M := X)
local notation "TY" => TangentSpace (𝓡 m) (M := Y)
theorem nSY [Qf J 1 N]
    (f : N → X → Y) (p : N → X) {x : N}
    (hf : Qg (J.prod (𝓡 n)) (𝓡 m) ∞ (Function.uncurry f) (x, p x))
    (hp : Qg J (𝓡 n) ∞ p x)
    (V : (y : N) → TX (p y))
    (hV : Qg J ((𝓡 n).prod (𝓡 n)) ∞
      (fun y => (⟨p y, V y⟩ : Qm (𝓡 n) X)) x) :
    Qg J ((𝓡 m).prod (𝓡 m)) ∞
      (fun y => (⟨f y (p y), mfderiv (𝓡 n) (𝓡 m) (f y) (p y) (V y)⟩ :
        Qm (𝓡 m) Y)) x := by
  have hA := hf.mfderiv f p hp (by simp)
  have hb := hf.comp x (contMDiffAt_id.prodMk hp)
  exact ContMDiffAt.clm_apply_of_inCoordinates hA hV hb
omit [Qf (𝓡 m) ∞ Y] in
theorem sIX (g : RiemannianMetric n X)
    (p : N → X) {x : N} (hp : Qg J (𝓡 n) ∞ p x)
    (A : (y : N) → TX (p y) →ₗ[ℝ] TX (p y) →ₗ[ℝ] ℝ)
    (hA : ∀ (V W : (y : N) → TX (p y)),
      Qg J ((𝓡 n).prod (𝓡 n)) ∞
        (fun y => (⟨p y, V y⟩ : Qm (𝓡 n) X)) x →
      Qg J ((𝓡 n).prod (𝓡 n)) ∞
        (fun y => (⟨p y, W y⟩ : Qm (𝓡 n) X)) x →
      Qg J 𝓘(ℝ, ℝ) ∞ (fun y => A y (V y) (W y)) x) :
    Qg J 𝓘(ℝ, ℝ) ∞
      (fun y => ∑ i, A y (g.orthonormalBasis (p y) i) (g.orthonormalBasis (p y) i)) x := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡 n) ∞ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : X → Type _) := ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  let b := g.orthonormalBasis (p x)
  let V := fun i => FiberBundle.extend (Qa ℝ (Fin n)) (b i)
  let G : N → Matrix (Fin (Module.finrank ℝ (TX (p x))))
      (Fin (Module.finrank ℝ (TX (p x)))) ℝ := fun y i j =>
    g.inner (p y) (V i (p y)) (V j (p y))
  have hV (i) : Qg J ((𝓡 n).prod (𝓡 n)) ∞
      (fun y => (⟨p y, V i (p y)⟩ : Qm (𝓡 n) X)) x :=
    (FiberBundle.contMDiffAt_extend (k := ∞) (𝓡 n) _ (b i)).comp x hp
  have hG (i j) : Qg J 𝓘(ℝ, ℝ) ∞ (fun y => G y i j) x :=
    (hV i).inner_bundle (hV j)
  have hGx : G x = 1 := by
    ext i j
    change g.inner (p x) (V i (p x)) (V j (p x)) = _
    simp only [V, FiberBundle.extend_apply_self]
    exact b.inner_eq_ite i j
  have hinv := d2r G x hG (by simp [hGx])
  have hsum : Qg J 𝓘(ℝ, ℝ) ∞
      (fun y => ∑ i, ∑ j, (G y)⁻¹ i j * A y (V i (p y)) (V j (p y))) x :=
    ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ =>
      (hinv i j).mul (hA _ _ (hV i) (hV j))
  apply hsum.congr_of_eventuallyEq
  let e := trivializationAt (Qa ℝ (Fin n)) TX (p x)
  have hx : p x ∈ e.baseSet := mem_baseSet_trivializationAt _ TX (p x)
  filter_upwards [hp.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx)] with y hy
  let L := (e.continuousLinearEquivAt ℝ (p x) hx).trans
    (e.continuousLinearEquivAt ℝ (p y) hy).symm
  let c := b.toBasis.map L.toLinearEquiv
  have hc (i) : c i = V i (p y) := by
    change (e.continuousLinearEquivAt ℝ (p y) hy).symm
      ((e.continuousLinearEquivAt ℝ (p x) hx) (b i)) = _
    rw [Bundle.Trivialization.symm_continuousLinearEquivAt_eq,
      Bundle.Trivialization.symmL_apply _ hy]
    rfl
  have h := cew (A y) c (g.orthonormalBasis (p y))
  change _ = ∑ i, ∑ j, (Matrix.of (fun i j => g.inner (p y) (c i) (c j)))⁻¹ i j *
    A y (c i) (c j) at h
  simp only [hc] at h
  have hGy : G y = Matrix.of (fun i j => g.inner (p y) (V i (p y)) (V j (p y))) := by
    ext i j
    rfl
  rw [← hGy] at h
  exact h
end PoincareMT.q6
end
section
set_option autoImplicit true
namespace PoincareMT.M36
export PoincareMT.adY (be1 aGB bEG eIA gm6 aHK jhS gm2 aVm gmu gmv e9Z)
end PoincareMT.M36
end
section
set_option autoImplicit true
namespace PoincareMT
alias enN := c7v
alias sQi := nQ1
alias aO.nUI := aO.mvfderiv_inner
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
universe u
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem eH5 (D : aO g)
    {f : M → ℝ} {x : M}
    (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x) :
    D.laplacian f x =
      LinearMap.trace ℝ (Qb (𝓡 n) x)
        (D.connection (D.gradient f) x).toLinearMap := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  rw [D.g6h hf,
    LinearMap.trace_eq_sum_inner _ (g.orthonormalBasis x)]
  apply Finset.sum_congr rfl
  intro i _
  exact g.symm x _ _
theorem kKj (D : aO g)
    {f : M → ℝ} {x : M}
    (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (Qb (𝓡 n) x)) :
    D.laplacian f x = ∑ i, b.repr (D.connection (D.gradient f) x (b i)) i := by
  rw [D.eH5 hf,
    LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe]
end PoincareMT.aO
namespace PoincareMT.aO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
set_option backward.isDefEq.respectTransparency false
private noncomputable def dMI
    (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (x : Qa ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => g.inner x (EuclideanSpace.basisFun (Fin n) ℝ i)
    (EuclideanSpace.basisFun (Fin n) ℝ j)
private noncomputable def jgL (D : aO g)
    (x v : Qa ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (D.aeZ
    (EuclideanSpace.basisFun (Fin n) ℝ j) v x) i
private theorem sHG (D : aO g)
    (x v a b : Qa ℝ (Fin n)) :
    fderiv ℝ (fun y => g.inner y a b) x v =
      g.inner x (D.aeZ a v x) b +
        g.inner x a (D.aeZ b v x) := by
  have h1 := D.bZK x a v b
  have h2 := D.bZK x b v a
  have hab : (fun y => g.inner y a b) = (fun y => g.inner y b a) :=
    funext (fun y => g.symm y a b)
  have hav : (fun y => g.inner y a v) = (fun y => g.inner y v a) :=
    funext (fun y => g.symm y a v)
  have hbv : (fun y => g.inner y b v) = (fun y => g.inner y v b) :=
    funext (fun y => g.symm y b v)
  change 2 * g.inner x (D.aeZ a v x) b = _ at h1
  change 2 * g.inner x (D.aeZ b v x) a = _ at h2
  simp only [hab, hav, hbv] at h1 h2 ⊢
  rw [g.symm x a]
  linarith
private theorem nR8
    (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (x a b : Qa ℝ (Fin n)) :
    g.inner x a b = ∑ k, a k * g.inner x (EuclideanSpace.basisFun (Fin n) ℝ k) b := by
  have h := congrArg (fun v : Qa ℝ (Fin n) => g.inner x v b)
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.sum_repr a)
  simpa only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr] using h.symm
private theorem sHH (D : aO g)
    (x v : Qa ℝ (Fin n)) :
    Matrix.of (fun i j => fderiv ℝ (fun y => dMI g y i j) x v) =
      (jgL D x v).transpose * dMI g x +
        dMI g x * jgL D x v := by
  ext i j
  change fderiv ℝ (fun y => g.inner y (EuclideanSpace.basisFun (Fin n) ℝ i)
    (EuclideanSpace.basisFun (Fin n) ℝ j)) x v = _
  rw [D.sHG, nR8,
    g.symm x (EuclideanSpace.basisFun (Fin n) ℝ i), nR8]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    dMI, jgL, Matrix.of_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [g.symm x _ (EuclideanSpace.basisFun (Fin n) ℝ i), mul_comm]
private theorem nR9
    (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (x : Qa ℝ (Fin n)) : 0 < (dMI g x).det := by
  have h := (g.aFq
    (f := id) (x := x) contMDiffAt_id (by simpa using Function.injective_id)).2
  simpa [RiemannianMetric.zR, dMI, mfderiv_id,
    Real.sqrt_pos] using h
private theorem sHI (D : aO g)
    (x v : Qa ℝ (Fin n)) :
    Matrix.trace ((dMI g x)⁻¹ *
      Matrix.of (fun i j => fderiv ℝ (fun y => dMI g y i j) x v)) =
      2 * ∑ i, (D.aeZ (EuclideanSpace.basisFun (Fin n) ℝ i) v x) i := by
  rw [D.sHH, Matrix.mul_add, Matrix.trace_add]
  have hu : IsUnit (dMI g x).det := (nR9 g x).ne'.isUnit
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul,
    Matrix.trace_transpose, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu,
    Matrix.one_mul]
  simp only [jgL, Matrix.trace, Matrix.diag, Matrix.of_apply]
  ring
private theorem sHJ
    (g : RiemannianMetric n (Qa ℝ (Fin n))) :
    g.zR id = fun x => Real.sqrt (dMI g x).det := by
  funext x
  simp [RiemannianMetric.zR, dMI, mfderiv_id]
theorem nSa (D : aO g)
    (x v : Qa ℝ (Fin n)) :
    fderiv ℝ (g.zR id) x v =
      g.zR id x *
        ∑ i, (D.aeZ (EuclideanSpace.basisFun (Fin n) ℝ i) v x) i := by
  have hG (i j : Fin n) : DifferentiableAt ℝ
      (fun y => dMI g y i j) x := by
    exact (((g.afL x).clm_apply contDiffAt_const).clm_apply
      contDiffAt_const).differentiableAt (by simp)
  rw [sHJ, Poincare.Matrix.sHK hG (nR9 g x),
    D.sHI]
  ring
theorem fDI (D : aO g)
    {f : Qa ℝ (Fin n) → ℝ} {x : Qa ℝ (Fin n)}
    (hf : Qu ℝ ∞ f x) : Qu ℝ ∞ (D.gradient f) x := by
  have h := (Bundle.contMDiffAt_totalSpace.mp
    (D.aH7 (contMDiffAt_iff_contDiffAt.mpr hf))).2
  exact contMDiffAt_iff_contDiffAt.mp (by simpa using h)
theorem sHL (D : aO g)
    {f : Qa ℝ (Fin n) → ℝ} {x : Qa ℝ (Fin n)}
    (hf : Qu ℝ ∞ f x) :
    D.laplacian f x =
      ∑ i, (fderiv ℝ (D.gradient f) x (EuclideanSpace.basisFun (Fin n) ℝ i)) i +
        ∑ i, (D.aeZ (EuclideanSpace.basisFun (Fin n) ℝ i)
          (D.gradient f x) x) i := by
  have hfm : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x :=
    contMDiffAt_iff_contDiffAt.mpr hf
  have oR : DifferentiableAt ℝ (D.gradient f) x := by
    exact (D.fDI hf).differentiableAt (by simp)
  rw [D.kKj hfm
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  change (∑ i, WithLp.ofLp (show EuclideanSpace ℝ (Fin n) from
    D.connection (D.gradient f) x (EuclideanSpace.basisFun (Fin n) ℝ i)) i) = _
  simp_rw [D.buP oR]
  simpa using Finset.sum_add_distrib
    (s := Finset.univ)
    (f := fun i => (fderiv ℝ (D.gradient f) x
      (EuclideanSpace.basisFun (Fin n) ℝ i)) i)
    (g := fun i => (D.aeZ (EuclideanSpace.basisFun (Fin n) ℝ i)
      (D.gradient f x) x) i)
private theorem kKn
    (L : Qa ℝ (Fin n) →L[ℝ] ℝ) (v : Qa ℝ (Fin n)) :
    L v = ∑ i, L (EuclideanSpace.basisFun (Fin n) ℝ i) * v i := by
  have h := congrArg L ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.sum_repr v)
  simpa only [map_sum, map_smul, smul_eq_mul, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    mul_comm] using h.symm
theorem jgM
    (D : aO g)
    {f : Qa ℝ (Fin n) → ℝ} {x : Qa ℝ (Fin n)}
    (hf : Qu ℝ ∞ f x) :
    g.zR id x * D.laplacian f x =
      ∑ i, fderiv ℝ (fun y => g.zR id y *
        WithLp.ofLp (D.gradient f y) i) x (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  have jD : DifferentiableAt ℝ (g.zR id) x :=
    (g.aFq (f := id) contMDiffAt_id
      (by simpa using Function.injective_id)).1.differentiableAt (by simp)
  have oR := (D.fDI hf).differentiableAt (by simp)
  have aqc (i : Fin n) :
      fderiv ℝ (fun y => g.zR id y * WithLp.ofLp (D.gradient f y) i)
        x (EuclideanSpace.basisFun (Fin n) ℝ i) =
      fderiv ℝ (g.zR id) x (EuclideanSpace.basisFun (Fin n) ℝ i) *
        WithLp.ofLp (D.gradient f x) i + g.zR id x *
          WithLp.ofLp (fderiv ℝ (D.gradient f) x
            (EuclideanSpace.basisFun (Fin n) ℝ i)) i := by
    have hp := (EuclideanSpace.proj i).hasFDerivAt.comp x oR.hasFDerivAt
    have h := congrArg (fun L : Qa ℝ (Fin n) →L[ℝ] ℝ =>
      L (EuclideanSpace.basisFun (Fin n) ℝ i)) (jD.hasFDerivAt.mul hp).fderiv
    simpa only [Pi.mul_def, Function.comp_def, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, EuclideanSpace.coe_proj,
      mul_comm, add_comm] using! h
  simp_rw [aqc]
  rw [Finset.sum_add_distrib, ← kKn,
    ← Finset.mul_sum, D.nSa,
    D.sHL hf]
  ring
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem bBM (D : aO g) {f : M → ℝ}
    (hf : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (D.laplacian f) := by
  have htrace := (D.dMK hf).ak7 (g := g) (k := 0)
  have h := htrace.2 Set.univ isOpen_univ (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i)
  unfold laplacian
  simpa [contMDiffOn_univ, RiemannianMetric.ak7] using h
theorem bir (D : aO g) {f : M → ℝ}
    (hf : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    Ql (D.laplacian f) :=
  (D.bBM hf).continuous
theorem bBL (D : aO g) {u v : M → ℝ}
    (hu : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hv : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ v) :
    Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun x => g.inner x (D.gradient u x) (D.gradient v x)) := by
  intro x
  have h := ((g.contMDiff x).clm_bundle_apply (D.aH7 (hu x))).clm_bundle_apply
    (D.aH7 (hv x))
  simpa using (contMDiffAt_totalSpace.mp h).2
theorem bsj (D : aO g) {u v : M → ℝ}
    (hu : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hv : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ v) :
    Ql (fun x => g.inner x (D.gradient u x) (D.gradient v x)) :=
  (D.bBL hu hv).continuous
theorem bVB (D : aO g)
    {f : M → ℝ} {x : M} (hx : x ∉ tsupport f) :
    D.gradient f x = 0 := by
  have heq := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [gradient, Poincare.aMc heq]
  change (g.inner x).inverse (mvfderiv (𝓡 n) (fun _ : M => (0 : ℝ)) x) = 0
  simp only [mvfderiv_const, map_zero]
theorem dML (D : aO g)
    {f : M → ℝ} {x : M} (hx : x ∉ tsupport f) :
    D.laplacian f x = 0 := by
  have heq := notMem_tsupport_iff_eventuallyEq.mp hx
  have hd (Y : (y : M) → Qb (𝓡 n) y) :
      (fun y => mvfderiv (𝓡 n) f y (Y y)) =ᶠ[𝓝 x] 0 := by
    filter_upwards [heq.eventually_nhds] with y hy
    rw [Poincare.aMc hy]
    simp
  simp only [laplacian, k8, axg,
    Poincare.aMc (hd _),
    Poincare.aMc heq]
  simp
theorem cyq (D : aO g) (f : M → ℝ) :
    tsupport (D.laplacian f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hxf
  exact hx (D.dML hxf)
theorem cGg (D : aO g)
    {f : M → ℝ} (hf : Qr f) : Qr (D.laplacian f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (D.cyq f)
theorem jg1 (D : aO g)
    (u v : M → ℝ) :
    tsupport (fun x => g.inner x (D.gradient u x) (D.gradient v x)) ⊆ tsupport u := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hxu
  exact hx (by simp [D.bVB hxu])
theorem cXZ (D : aO g)
    {u : M → ℝ} (hu : Qr u) (v : M → ℝ) :
    Qr (fun x => g.inner x (D.gradient u x) (D.gradient v x)) :=
  hu.of_isClosed_subset (isClosed_tsupport _) (D.jg1 u v)
theorem jg2 (D : aO g) {ι : Type*}
    (s : Finset ι) (f : ι → M → ℝ) (x : M)
    (hf : ∀ i ∈ s, Qe (𝓡 n) 𝓘(ℝ, ℝ) (f i) x) :
    D.gradient (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, D.gradient (f i) x := by
  have hd : mvfderiv (𝓡 n) (fun y => ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, mvfderiv (𝓡 n) (f i) x := by
    ext v
    simpa only [sum_apply] using
      Poincare.fCn s f x v hf
  simp only [gradient, hd, map_sum]
end PoincareMT.aO
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators InnerProductSpace
namespace PoincareMT.aO
universe u
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem g8z (D : aO g)
    {f : M → ℝ} (hf : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x =>
      ∑ i, ∑ j, (D.k8 f x
        (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2) := by
  let T : r6 n M 2 := fun x v =>
    g.inner x (D.connection (D.gradient f) x (v 0))
      (D.connection (D.gradient f) x (v 1))
  have hT : vX T := by
    constructor
    · intro x
      let A : MultilinearMap ℝ (fun _ : Fin 2 => Qb (𝓡 n) x) ℝ :=
        { toFun := T x
          map_update_add' := by
            intro _ v i a b
            fin_cases i <;> simp [T, map_add]
          map_update_smul' := by
            intro _ v i c a
            fin_cases i <;> simp [T, map_smul, smul_eq_mul] }
      exact ⟨A, fun _ => rfl⟩
    · intro U hU X hX
      have oR := D.bp1 hf
      have aeS := D.smooth.contMDiff.contMDiff
        (show ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
          (∞ + 1) (T% (D.gradient f)) Set.univ from by simpa using oR.contMDiffOn)
      have hc (i : Fin 2) :=
        (contMDiffOn_univ.mp aeS).contMDiffOn.clm_bundle_apply (hX i)
      have hi := (g.contMDiff.contMDiffOn.clm_bundle_apply (hc 0)).clm_bundle_apply (hc 1)
      intro x hx
      have hs := (Bundle.contMDiffAt_totalSpace.mp
        ((hi x hx).contMDiffAt (hU.mem_nhds hx))).2
      exact hs.contMDiffWithinAt
  have htrace := hT.ak7 (g := g) (k := 0)
  have h := htrace.2 Set.univ isOpen_univ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  simp only [contMDiffOn_univ, RiemannianMetric.ak7, T, Fin.cons_zero,
    Fin.cons_one] at h
  simpa only [D.g8r (hf _)] using h
private theorem sIq
    {E ι : Type*} [Qk E] [InnerProductSpace ℝ E] [Fintype ι]
    (L : E →L[ℝ] E) (b : OrthonormalBasis ι ℝ E) (v : E) :
    |⟪L v, v⟫_ℝ| ≤
      Real.sqrt (∑ i, ⟪L (b i), L (b i)⟫_ℝ) * ⟪v, v⟫_ℝ := by
  have hexp : ⟪L v, v⟫_ℝ = ∑ i, ⟪b i, v⟫_ℝ * ⟪L (b i), v⟫_ℝ := by
    have h := congrArg (fun w => ⟪L w, v⟫_ℝ) (b.sum_repr' v)
    simpa only [map_sum, map_smul, sum_inner, real_inner_smul_left] using h.symm
  have dMA : (∑ i, ⟪b i, v⟫_ℝ ^ 2) = ⟪v, v⟫_ℝ := by
    simpa only [Real.norm_eq_abs, sq_abs, real_inner_self_eq_norm_sq] using
      b.sum_sq_norm_inner_right v
  have j4 : (∑ i, ⟪L (b i), v⟫_ℝ ^ 2) ≤
      (∑ i, ⟪L (b i), L (b i)⟫_ℝ) * ⟪v, v⟫_ℝ := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    simpa only [← pow_two] using real_inner_mul_inner_self_le (L (b i)) v
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => ⟪b i, v⟫_ℝ) (fun i => ⟪L (b i), v⟫_ℝ)
  rw [← hexp, dMA] at hcs
  have hbound := hcs.trans (mul_le_mul_of_nonneg_left j4 real_inner_self_nonneg)
  have hsum : 0 ≤ ∑ i, ⟪L (b i), L (b i)⟫_ℝ :=
    Finset.sum_nonneg fun _ _ => real_inner_self_nonneg
  have yT := Real.sq_sqrt hsum
  have hnonneg : 0 ≤ Real.sqrt (∑ i, ⟪L (b i), L (b i)⟫_ℝ) * ⟪v, v⟫_ℝ :=
    mul_nonneg (Real.sqrt_nonneg _) real_inner_self_nonneg
  apply (sq_le_sq₀ (abs_nonneg _) hnonneg).mp
  rw [sq_abs, mul_pow, yT]
  nlinarith only [hbound]
theorem nSw (D : aO g)
    {f : M → ℝ} {x : M} (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    (v : Qb (𝓡 n) x) :
    |D.k8 f x v v| ≤
      Real.sqrt (∑ i, ∑ j, (D.k8 f x
        (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2) * g.inner x v v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  simp_rw [D.g8r hf]
  rw [D.aHf hf]
  exact sIq (D.connection (D.gradient f) x)
    (g.orthonormalBasis x) v
end PoincareMT.aO
end
end
section
open scoped Manifold ContDiff Bundle BigOperators
open Bundle
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem nXl
    (D : aO g) {f : M → ℝ}
    (hf : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (m5 : D.bKS)
    (ai3 : ∀ x, D.laplacian f x = 0) {c : ℝ}
    (hconst : ∀ x, g.inner x (D.gradient f x) (D.gradient f x) = c)
    (x : M) (v : Qb (𝓡 n) x) :
    D.connection (D.gradient f) x v = 0 := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hb := D.d2w hf x
  have hn : (fun y => g.inner y (D.gradient f y) (D.gradient f y)) =
      fun _ => c := funext hconst
  have hl : D.laplacian f = fun _ => 0 := funext ai3
  have sU9 : D.laplacian (fun _ : M => c) x = 0 := by
    simp only [laplacian, k8, axg, mvfderiv_const,
      zero_apply, sub_self, Finset.sum_const_zero]
  rw [hn, hl, sU9, mvfderiv_const] at hb
  simp only [zero_apply, mul_zero, add_zero] at hb
  have hsum : (∑ i, ∑ j, (D.k8 f x
      (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2) = 0 := by
    have hnonneg : 0 ≤ ∑ i, ∑ j, (D.k8 f x
        (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have awc := m5 x (D.gradient f x)
    linarith
  have hrow (i) : (∑ j, (D.k8 f x
      (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hsum i
        (Finset.mem_univ i)
  have hbase (i) : D.connection (D.gradient f) x (g.orthonormalBasis x i) = 0 := by
    have h := hrow i
    rw [D.g8r (hf x)] at h
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp h
  have hlin : (D.connection (D.gradient f) x).toLinearMap = 0 := by
    apply (g.orthonormalBasis x).toBasis.ext
    intro i
    exact hbase i
  exact congrArg (fun L => L v) hlin
theorem sVa
    (D : aO g) {f : M → ℝ}
    (hf : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (m5 : D.bKS)
    (ai3 : ∀ x, D.laplacian f x = 0) {c : ℝ}
    (hconst : ∀ x, g.inner x (D.gradient f x) (D.gradient f x) = c)
    (x : M) (v w : Qb (𝓡 n) x) :
    D.k8 f x v w = 0 := by
  rw [D.aHf (hf x),
    D.nXl hf m5 ai3 hconst]
  simp
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.Curves Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface
private theorem teO
    {f : (ℝ × ℝ) → ℝ} {f' : (ℝ × ℝ) →L[ℝ] ℝ} {h : ℝ → ℝ} {t : ℝ}
    (hf : HasStrictFDerivAt f f' (t, h t)) (hpos : 0 < f' (0, 1))
    (hh : Qs h t) (hzero : ∀ᶠ s in 𝓝 t, f (s, h s) = 0) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (t, h t), 0 ≤ f q ↔ h q.1 ≤ q.2 := by
  have hpair : Tendsto (fun q : ℝ × ℝ => (q, (q.1, h q.1)))
      (𝓝 (t, h t)) (𝓝 ((t, h t), (t, h t))) :=
    continuousAt_id.prodMk (continuousAt_fst.prodMk (hh.comp continuousAt_fst))
  have hbound := hpair.eventually (hf.isLittleO.bound (half_pos hpos))
  have hz := (continuousAt_fst : Qs Prod.fst (t, h t)).eventually hzero
  filter_upwards [hbound, hz] with q hq ajO
  have hdiff : q - (q.1, h q.1) = (q.2 - h q.1) • (0, 1) := by
    ext <;> simp
  have hn : ‖q - (q.1, h q.1)‖ = |q.2 - h q.1| := by simp [hdiff]
  rw [ajO, sub_zero, hn, hdiff, map_smul] at hq
  change |f q - (q.2 - h q.1) * f' (0, 1)| ≤
    f' (0, 1) / 2 * |q.2 - h q.1| at hq
  constructor
  · intro hnonneg
    by_contra hbad
    have hn : q.2 - h q.1 < 0 := sub_neg.mpr (lt_of_not_ge hbad)
    rw [abs_of_neg hn] at hq
    have hb := (abs_le.mp hq).2
    nlinarith [mul_neg_of_neg_of_pos hn hpos]
  · intro hle
    by_cases he : q.2 = h q.1
    · have hqeq : q = (q.1, h q.1) := Prod.ext rfl he
      rw [hqeq, ajO]
    · have hp : 0 < q.2 - h q.1 := sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm he))
      rw [abs_of_pos hp] at hq
      have hb := (abs_le.mp hq).1
      nlinarith [mul_pos hp hpos]
noncomputable def cPr (lo : ℝ → ℝ) (a u w : ℝ) :
    Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  ((w • ((LinearMap.fst ℝ ℝ ℝ).toAffineMap - AffineMap.const ℝ (ℝ × ℝ) a)) -
    u • ((LinearMap.snd ℝ ℝ ℝ).toAffineMap - AffineMap.const ℝ (ℝ × ℝ) (lo a))).comp
      m8.toContinuousLinearMap.toLinearMap.toAffineMap
@[simp] theorem kRP (lo : ℝ → ℝ) (a u w : ℝ)
    (q : Qa ℝ (Fin 2)) :
    cPr lo a u w q =
      w * ((m8 q).1 - a) - u * ((m8 q).2 - lo a) := rfl
theorem n6C
    {lo : ℝ → ℝ} {a u w : ℝ} (C : c8B lo a u w) :
    (cPr lo a u w).linear ≠ 0 := by
  intro h
  have hx : (cPr lo a u w).linear (m8.symm (1, 0)) = w := by
    simp [cPr]
  have hy : (cPr lo a u w).linear (m8.symm (0, 1)) = -u := by
    simp [cPr]
  rw [h, LinearMap.zero_apply] at hx hy
  have hw : w = 0 := hx.symm
  have hu : u = 0 := neg_eq_zero.mp hy.symm
  have heq : (C.parameter : ℝ → ℝ) = fun _ => 0 := by
    funext r
    rw [C.map_eq]
    simp [cPs, hu, hw]
  have hp := C.kRQ 0 C.dNV
  rw [heq] at hp
  simp at hp
theorem teP
    {lo : ℝ → ℝ} {a u w η : ℝ} (C : c8B lo a u w)
    (hη : η ∈ C.parameter.target) (hlo : Qu ℝ ∞ lo (C.horizontal η)) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (η, C.horizontal η),
      (cPr lo a u w
        (m8.symm (q.2, lo q.2 + q.1)) ≤ 0 ↔ q.2 ≤ C.horizontal q.1) ∧
      (0 ≤ cPr lo a u w
        (m8.symm (q.2, lo q.2 + q.1)) ↔ C.horizontal q.1 ≤ q.2) := by
  let f : (ℝ × ℝ) → ℝ := fun q => w * (q.2 - a) - u * (lo q.2 + q.1 - lo a)
  have hfc : Qu ℝ ∞ f (η, C.horizontal η) :=
    (contDiffAt_const.mul (contDiffAt_snd.sub contDiffAt_const)).sub
      (contDiffAt_const.mul (((hlo.comp (η, C.horizontal η) contDiffAt_snd).add contDiffAt_fst).sub
        contDiffAt_const))
  have cOb := (hlo.differentiableAt (by simp)).hasDerivAt
  have hd : Qj (fun x => f (η, x)) (w - u * deriv lo (C.horizontal η)) (C.horizontal η) := by
    convert! (((hasDerivAt_id _).sub_const a).const_mul w).sub
      (((cOb.add_const η).sub_const (lo a)).const_mul u) using 1
    simp
  have heval : fderiv ℝ f (η, C.horizontal η) (0, 1) = w - u * deriv lo (C.horizontal η) := by
    have h := (hfc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (C.horizontal η)
      ((hasDerivAt_const _ η).prodMk (hasDerivAt_id _))
    exact h.unique hd
  have hpos : 0 < w - u * deriv lo (C.horizontal η) := by
    have hdx : Qj (fun r : ℝ => a + r * u) u (C.parameter.symm η) := by
      simpa using ((hasDerivAt_id (C.parameter.symm η)).mul_const u).const_add a
    have kRR : Qj lo (deriv lo (C.horizontal η)) (a + C.parameter.symm η * u) := cOb
    have ju : Qj C.parameter (w - deriv lo (C.horizontal η) * u) (C.parameter.symm η) := by
      have heq : (C.parameter : ℝ → ℝ) = cPs lo a u w := funext C.map_eq
      rw [heq]
      convert! (((hasDerivAt_id (C.parameter.symm η)).mul_const w).const_add (lo a)).sub
        (kRR.comp (C.parameter.symm η) hdx) using 1
      simp
    have h := C.kRQ (C.parameter.symm η) (C.parameter.map_target hη)
    rw [ju.deriv] at h
    nlinarith
  have hh : Qs C.horizontal η :=
    C.fGo.continuousOn.continuousAt (C.parameter.open_target.mem_nhds hη)
  have hz : ∀ᶠ s in 𝓝 η, f (s, C.horizontal s) = 0 := by
    filter_upwards [C.parameter.open_target.mem_nhds hη] with s hs
    have w8 := congrArg Prod.snd (C.eJS hs)
    change lo (C.horizontal s) + s = lo a + C.parameter.symm s * w at w8
    dsimp only [f]
    rw [w8]
    dsimp [c8B.horizontal]
    ring
  have hf := hfc.hasStrictFDerivAt (by simp)
  have hp : 0 < fderiv ℝ f (η, C.horizontal η) (0, 1) := heval.symm ▸ hpos
  filter_upwards [n6x hf hp hh hz,
    teO hf hp hh hz] with q hle hge
  simpa only [kRP, m8.apply_symm_apply] using And.intro hle hge
end PoincareMT.Topology.Surface
namespace PoincareMT.Topology.Surface.ajc
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 2)) M] [Qf (𝓡 2) ∞ M]
  {F : Qq (Qa ℝ (Fin 2)) M}
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc F lo a b ua wa ub wb ra rb)
private theorem n6D
    {c u w ξ η : ℝ} (C : c8B lo c u w)
    (hη : η ∈ Ioo (-B.cuts.radius) B.cuts.radius)
    (hCη : η ∈ C.parameter.target)
    (aak : ∀ z, C.horizontal z = B.cuts.A z + ξ * (B.cuts.B z - B.cuts.A z))
    (hlo : Qu ℝ ∞ lo (C.horizontal η)) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (ξ, η),
      (cPr lo c u w (m8.symm
        (B.cuts.coordinates B.acq B.ajT q)) ≤ 0 ↔ q.1 ≤ ξ) ∧
      (0 ≤ cPr lo c u w (m8.symm
        (B.cuts.coordinates B.acq B.ajT q)) ↔ ξ ≤ q.1) := by
  have hA : Qs B.cuts.A η :=
    B.cuts.dNT.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hη)
  have hBc : Qs B.cuts.B η :=
    B.cuts.dk6.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hη)
  have hA' : Qs (fun q : ℝ × ℝ => B.cuts.A q.2) (ξ, η) :=
    ContinuousAt.comp (g := B.cuts.A) (f := Prod.snd) hA continuousAt_snd
  have hB' : Qs (fun q : ℝ × ℝ => B.cuts.B q.2) (ξ, η) :=
    ContinuousAt.comp (g := B.cuts.B) (f := Prod.snd) hBc continuousAt_snd
  have hmap : Qs (fun q : ℝ × ℝ =>
      (q.2, B.cuts.A q.2 + q.1 * (B.cuts.B q.2 - B.cuts.A q.2))) (ξ, η) :=
    continuousAt_snd.prodMk (hA'.add (continuousAt_fst.mul (hB'.sub hA')))
  have hg := hmap.eventually (by
    simpa only [aak η] using teP C hCη hlo)
  have hz := (continuousAt_snd : Qs Prod.snd (ξ, η)).eventually
    (isOpen_Ioo.mem_nhds hη)
  filter_upwards [hg, hz] with q hq hqη
  have o8 := B.cuts.separated q.2 hqη
  simp only [B.cuts.a33, b4Z]
  change (cPr lo c u w (m8.symm
    (B.cuts.A q.2 + q.1 * (B.cuts.B q.2 - B.cuts.A q.2),
      lo (B.cuts.A q.2 + q.1 * (B.cuts.B q.2 - B.cuts.A q.2)) + q.2)) ≤ 0 ↔ _) ∧ _
  rw [hq.1, hq.2, aak q.2]
  constructor <;> constructor <;> intro h <;> nlinarith
noncomputable def cYX (_B : ajc F lo a b ua wa ub wb ra rb)
    (right : Bool) :
    Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  if right then cPr lo b ub wb else -cPr lo a ua wa
theorem taq (right : Bool) :
    (B.cYX right).linear ≠ 0 := by
  cases right
  · have h := n6C B.cuts.left
    simpa [cYX] using h
  · exact n6C B.cuts.right
theorem tat :
    B.cYX false (B.cPi 0) = 0 := by
  change -cPr lo a ua wa (m8.symm
    (B.interface.cut 0, lo (B.interface.cut 0) + B.interface.height 0)) = 0
  rw [B.interface.hv7, kRP, m8.apply_symm_apply]
  ring
theorem tav :
    B.cYX true (B.cPi (Fin.last B.interface.count)) = 0 := by
  change cPr lo b ub wb (m8.symm
    (B.interface.cut (Fin.last B.interface.count),
      lo (B.interface.cut (Fin.last B.interface.count)) + B.interface.height (Fin.last B.interface.count))) = 0
  rw [B.interface.n6E, kRP, m8.apply_symm_apply]
  ring
theorem teR :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (0, B.interface.height 0),
      B.cYX false (m8.symm
        (B.cuts.coordinates B.acq B.ajT q)) ≤ 0 ↔ 0 ≤ q.1 := by
  have hη := B.interface.cGQ 0
  have hx : B.cuts.A (B.interface.height 0) = B.interface.cut 0 := by
    change B.cuts.left.horizontal (B.interface.height 0) = _
    rw [B.interface.dyB, B.cuts.left.c8C B.interface.ce3,
      B.interface.aJ7]
  have hdom : B.interface.cut 0 ∈ B.domain :=
    B.interface.jmn B.agr ⟨le_rfl,
      (B.interface.aof (Fin.castSucc_lt_succ (i := B.agr))).le⟩
  have hlo : Qu ℝ ∞ lo (B.cuts.left.horizontal (B.interface.height 0)) := by
    rw [show B.cuts.left.horizontal (B.interface.height 0) = B.interface.cut 0 from hx]
    exact (B.ajT _ hdom).contDiffAt (B.acq.mem_nhds hdom)
  have hg := B.n6D B.cuts.left (ξ := 0)
    (η := B.interface.height 0) ⟨by linarith [B.cuts.radius_pos], hη.2⟩
    (by rw [B.interface.dyB]; exact B.cuts.left.parameter.map_source B.interface.ce3)
    (fun _ => by simp) hlo
  filter_upwards [hg] with q hq
  change -cPr lo a ua wa _ ≤ 0 ↔ _
  simpa only [neg_nonpos] using hq.2
private theorem dk5 : B.agp.succ = Fin.last B.interface.count := by
  apply Fin.ext
  simp only [agp, Fin.val_succ, Fin.val_last]
  have hn := B.interface.count_pos
  omega
theorem teS :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (1, B.interface.height (Fin.last B.interface.count)),
      B.cYX true (m8.symm
        (B.cuts.coordinates B.acq B.ajT q)) ≤ 0 ↔ q.1 ≤ 1 := by
  have hη := B.interface.cGQ (Fin.last B.interface.count)
  have hx : B.cuts.B (B.interface.height (Fin.last B.interface.count)) =
      B.interface.cut (Fin.last B.interface.count) := by
    change B.cuts.right.horizontal (B.interface.height (Fin.last B.interface.count)) = _
    rw [B.interface.cGM, B.cuts.right.c8C B.interface.ce2,
      B.interface.aId]
  have hdom : B.interface.cut (Fin.last B.interface.count) ∈ B.domain := by
    rw [← B.dk5]
    exact B.interface.jmn B.agp
      ⟨(B.interface.aof Fin.castSucc_lt_succ).le, le_rfl⟩
  have hlo : Qu ℝ ∞ lo (B.cuts.right.horizontal
      (B.interface.height (Fin.last B.interface.count))) := by
    rw [show B.cuts.right.horizontal (B.interface.height (Fin.last B.interface.count)) =
      B.interface.cut (Fin.last B.interface.count) from hx]
    exact (B.ajT _ hdom).contDiffAt (B.acq.mem_nhds hdom)
  have hg := B.n6D B.cuts.right (ξ := 1)
    (η := B.interface.height (Fin.last B.interface.count)) ⟨by linarith [B.cuts.radius_pos], hη.2⟩
    (by rw [B.interface.cGM]; exact B.cuts.right.parameter.map_source B.interface.ce2)
    (fun _ => by simp) hlo
  filter_upwards [hg] with q hq
  simpa only [cYX, ↓reduceIte] using hq.1
theorem teT :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (0, B.interface.height 0),
      m8.symm q ∈ B.rE ↔
        B.cYX false (m8.symm
          (B.cuts.coordinates B.acq B.ajT q)) ≤ 0 ∧
        B.crG B.agr (m8.symm
          (B.cuts.coordinates B.acq B.ajT q)) ≤ 0 := by
  have hi : (0 : ℝ) ∈ Icc (B.cut B.agr.castSucc) (B.cut B.agr.succ) := by
    change 0 ∈ Icc (B.cut 0) (B.cut B.agr.succ)
    rw [B.aJ7]
    exact ⟨le_rfl, by simpa using (B.aof (show 0 < B.agr.succ by change 0 < 1; norm_num)).le⟩
  have ju : B.aur B.agr 0 = B.interface.height 0 := by
    simpa only [show B.agr.castSucc = 0 from rfl, B.aJ7] using
      (B.a1s B.agr).1
  have hg := B.jml
    (q := m8.symm (0, B.interface.height 0))
    (by simp) (by simp [B.ce4 hi, ju])
  have hc : Qs (fun q : ℝ × ℝ => m8.symm q)
      (0, B.interface.height 0) := m8.symm.continuous.continuousAt
  have htop := B.gpQ B.agr hi
  rw [ju] at htop
  filter_upwards [hc.eventually hg, htop, B.teR]
    with q hq htop j8
  simp only [m8.apply_symm_apply] at hq
  rw [hq, hv5, htop, j8]
  have huniq (k : Fin B.interface.count)
      (hk : (0 : ℝ) ∈ Icc (B.cut k.castSucc) (B.cut k.succ)) : k = B.agr := by
    have hzero : B.cut k.castSucc = B.cut 0 := by
      rw [B.aJ7]
      exact le_antisymm hk.1 (by simpa using B.aof.monotone (Fin.zero_le k.castSucc))
    have he := congrArg Fin.val (B.aof.injective hzero)
    exact Fin.ext he
  constructor
  · rintro ⟨k, hk, hl, _, htop⟩
    have he := huniq k hk
    subst k
    exact ⟨by simpa [agr] using hl (by simp [agr]), htop⟩
  · rintro ⟨kH, htop⟩
    refine ⟨B.agr, hi, fun _ => by simpa [agr] using kH, ?_, htop⟩
    intro h
    have hp : 0 < B.cut B.agr.succ := by
      simpa using B.aof (show 0 < B.agr.succ by change 0 < 1; norm_num)
    exact False.elim (hp.ne h)
theorem teU :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (1, B.interface.height (Fin.last B.interface.count)),
      m8.symm q ∈ B.rE ↔
        B.cYX true (m8.symm
          (B.cuts.coordinates B.acq B.ajT q)) ≤ 0 ∧
        B.crG B.agp (m8.symm
          (B.cuts.coordinates B.acq B.ajT q)) ≤ 0 := by
  have hi : (1 : ℝ) ∈ Icc (B.cut B.agp.castSucc) (B.cut B.agp.succ) := by
    rw [B.dk5, B.aId]
    exact ⟨by simpa using B.aof.monotone (Fin.le_last B.agp.castSucc), le_rfl⟩
  have ju : B.aur B.agp 1 = B.interface.height (Fin.last B.interface.count) := by
    simpa only [B.dk5, B.aId] using (B.a1s B.agp).2
  have hg := B.jml
    (q := m8.symm (1, B.interface.height (Fin.last B.interface.count)))
    (by simp) (by simp [B.ce4 hi, ju])
  have hc : Qs (fun q : ℝ × ℝ => m8.symm q)
      (1, B.interface.height (Fin.last B.interface.count)) := m8.symm.continuous.continuousAt
  have htop := B.gpQ B.agp hi
  rw [ju] at htop
  filter_upwards [hc.eventually hg, htop, B.teS]
    with q hq htop j8
  simp only [m8.apply_symm_apply] at hq
  rw [hq, hv5, htop, j8]
  have huniq (k : Fin B.interface.count)
      (hk : (1 : ℝ) ∈ Icc (B.cut k.castSucc) (B.cut k.succ)) : k = B.agp := by
    have hlast : B.cut k.succ = B.cut (Fin.last B.interface.count) := by
      rw [B.aId]
      exact le_antisymm (by simpa using B.aof.monotone (Fin.le_last k.succ)) hk.2
    have he := B.aof.injective hlast
    rw [← B.dk5] at he
    exact Fin.succ_injective _ he
  constructor
  · rintro ⟨k, hk, _, hr, htop⟩
    have he := huniq k hk
    subst k
    exact ⟨by simpa [B.dk5] using hr (by simp [B.dk5]), htop⟩
  · rintro ⟨kH, htop⟩
    refine ⟨B.agp, hi, ?_, fun _ => by simpa [B.dk5] using kH, htop⟩
    intro h
    have hp : B.cut B.agp.castSucc < 1 := by
      simpa only [B.dk5, B.aId] using B.aof
        (Fin.castSucc_lt_succ (i := B.agp))
    exact False.elim (hp.ne h)
private theorem n6F
    (q : ℝ × ℝ) (hq : q ∈ (B.cuts.coordinates B.acq B.ajT).source)
    (P : Qa ℝ (Fin 2) → Prop)
    (hlocal : ∀ᶠ w in 𝓝 q, m8.symm w ∈ B.rE ↔
      P (m8.symm (B.cuts.coordinates B.acq B.ajT w))) :
    ∀ᶠ z in 𝓝 (m8.symm (B.cuts.coordinates B.acq B.ajT q)),
      z ∈ F.symm '' B.carrier ↔ P z := by
  let G := B.cuts.coordinates B.acq B.ajT
  have hv6 : Qs (fun z : Qa ℝ (Fin 2) => G.symm (m8 z))
      (m8.symm (G q)) := by
    apply (G.continuousAt_symm (G.map_source hq)).comp_of_eq
      m8.continuous.continuousAt
    exact m8.apply_symm_apply _
  have ae3 := hv6.eventually (by
    simpa only [m8.apply_symm_apply, G.left_inv hq] using hlocal)
  have htarget := (G.open_target.preimage m8.continuous).mem_nhds
    (show m8 (m8.symm (G q)) ∈ G.target by
      simpa using G.map_source hq)
  filter_upwards [ae3, htarget] with z hz hzt
  have hzG : B.cuts.coordinates B.acq B.ajT (G.symm (m8 z)) =
      m8 z := G.right_inv hzt
  rw [hzG, m8.symm_apply_apply] at hz
  rw [← hz, B.kRL]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hwG : m8 w ∈ G.source := (B.a2C hw).1.1.2
    change m8.symm (G.symm (m8
      (m8.symm (G (m8 w))))) ∈ B.rE
    simpa only [m8.apply_symm_apply, G.left_inv hwG,
      m8.symm_apply_apply] using hw
  · intro hw
    refine ⟨m8.symm (G.symm (m8 z)), hw, ?_⟩
    change m8.symm (G (m8
      (m8.symm (G.symm (m8 z))))) = z
    simp only [m8.apply_symm_apply, G.right_inv hzt,
      m8.symm_apply_apply]
theorem teV :
    ∀ᶠ z in 𝓝 (B.cPi 0), z ∈ F.symm '' B.carrier ↔
      B.cYX false z ≤ 0 ∧ B.crG B.agr z ≤ 0 := by
  have hi : (0 : ℝ) ∈ Icc (B.cut B.agr.castSucc) (B.cut B.agr.succ) := by
    change 0 ∈ Icc (B.cut 0) (B.cut B.agr.succ)
    rw [B.aJ7]
    exact ⟨le_rfl, by simpa using (B.aof (show 0 < B.agr.succ by change 0 < 1; norm_num)).le⟩
  have hh : B.aur B.agr 0 = B.interface.height 0 := by
    simpa only [show B.agr.castSucc = 0 from rfl, B.aJ7] using
      (B.a1s B.agr).1
  have hq : (0, B.interface.height 0) ∈ (B.cuts.coordinates B.acq B.ajT).source := by
    rw [← hh]
    exact (B.interface.aKJ B.acq B.ajT B.agr).fbL
      B.acq B.ajT ⟨hi,
        ((B.interface.aKJ B.acq B.ajT B.agr).c8z hi).1.le,
        le_rfl⟩
  have hx : B.cuts.A (B.interface.height 0) = B.interface.cut 0 := by
    change B.cuts.left.horizontal (B.interface.height 0) = _
    rw [B.interface.dyB, B.cuts.left.c8C B.interface.ce3,
      B.interface.aJ7]
  have hmap : m8.symm
      (B.cuts.coordinates B.acq B.ajT (0, B.interface.height 0)) = B.cPi 0 := by
    rw [B.cuts.a33, fGp, hx]
    rfl
  rw [← hmap]
  exact B.n6F _ hq _ B.teT
theorem teW :
    ∀ᶠ z in 𝓝 (B.cPi (Fin.last B.interface.count)), z ∈ F.symm '' B.carrier ↔
      B.cYX true z ≤ 0 ∧ B.crG B.agp z ≤ 0 := by
  have hi : (1 : ℝ) ∈ Icc (B.cut B.agp.castSucc) (B.cut B.agp.succ) := by
    rw [B.dk5, B.aId]
    exact ⟨by simpa using B.aof.monotone (Fin.le_last B.agp.castSucc), le_rfl⟩
  have hh : B.aur B.agp 1 = B.interface.height (Fin.last B.interface.count) := by
    simpa only [B.dk5, B.aId] using (B.a1s B.agp).2
  have hq : (1, B.interface.height (Fin.last B.interface.count)) ∈
      (B.cuts.coordinates B.acq B.ajT).source := by
    rw [← hh]
    exact (B.interface.aKJ B.acq B.ajT B.agp).fbL
      B.acq B.ajT ⟨hi,
        ((B.interface.aKJ B.acq B.ajT B.agp).c8z hi).1.le,
        le_rfl⟩
  have hx : B.cuts.B (B.interface.height (Fin.last B.interface.count)) =
      B.interface.cut (Fin.last B.interface.count) := by
    change B.cuts.right.horizontal (B.interface.height (Fin.last B.interface.count)) = _
    rw [B.interface.cGM, B.cuts.right.c8C B.interface.ce2,
      B.interface.aId]
  have hmap : m8.symm
      (B.cuts.coordinates B.acq B.ajT
        (1, B.interface.height (Fin.last B.interface.count))) = B.cPi (Fin.last B.interface.count) := by
    rw [B.cuts.a33, fbv, hx]
    rfl
  rw [← hmap]
  exact B.n6F _ hq _ B.teU
end PoincareMT.Topology.Surface.ajc
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.Curves Poincare.Topology.Plane.Triangles
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.ajc
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 2)) M] [Qf (𝓡 2) ∞ M]
  {F : Qq (Qa ℝ (Fin 2)) M}
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc F lo a b ua wa ub wb ra rb)
theorem tfv (i : Fin B.interface.count) :
    (B.crG i).linear (m8.symm (1, 0)) =
      -(B.interface.piece i).linear 1 := by
  simp [crG]
theorem tfw
    (i j : Fin B.interface.count) (hij : i.succ = j.castSucc)
    (he : (B.interface.piece i).linear 1 = (B.interface.piece j).linear 1) :
    B.crG i = B.crG j := by
  have hlin : (B.interface.piece i).linear = (B.interface.piece j).linear := by
    ext
    exact he
  have aqP : B.interface.piece i = B.interface.piece j := AffineMap.ext_linear hlin
    (show B.interface.piece i (B.interface.cut i.succ) =
      B.interface.piece j (B.interface.cut i.succ) from by
      rw [(B.interface.ce8 i).2, hij, (B.interface.ce8 j).1])
  simp only [crG, aqP]
end PoincareMT.Topology.Surface.ajc
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma tz3
    (D : aO g) (hD : D.adt)
    {k : ℕ} {T : r6 n M k} (hT : vX T)
    (x : M) (a : Qb (𝓡 n) x) (v : Fin k → Qb (𝓡 n) x) :
    let b := g.orthonormalBasis x
    let S : r6 n M (k + 2) := fun y z =>
      D.c8S T y (z 0) (z 1) (fun i => z i.succ.succ)
    D.j7 (D.agS T) x (Fin.cons a v) -
        D.agS (D.j7 T) x (Fin.cons a v) =
      -∑ i, (D.c8S (D.j7 T) x a (b i)
          (Fin.cons (b i) v) +
        D.j7 S x (Fin.cons (b i) (Fin.cons a (Fin.cons (b i) v)))) := by
  let S : r6 n M (k + 2) := fun y z =>
    D.c8S T y (z 0) (z 1) (fun i => z i.succ.succ)
  let A := D.j7 T
  let B := D.j7 A
  have hA := hD.2.2.1 _ _ hT
  have hB := hD.2.2.1 _ _ hA
  have hcons {V : Type} (z : Fin (k + 2) → V) :
      Fin.cons (z 0) (Fin.cons (z 1) (fun i : Fin k => z i.succ.succ)) = z := by
    ext i
    refine Fin.cases rfl (fun j => ?_) i
    exact Fin.cases rfl (fun _ => rfl) j
  have hswap {V : Type} (p q : V) (w : Fin k → V) :
      Fin.cons p (Fin.cons q w) ∘ Equiv.swap 0 1 = Fin.cons q (Fin.cons p w) :=
    Matrix.cons_cons_comp_swap_zero_one p q w
  have hS : S = fun y z => B y (z ∘ Equiv.swap 0 1) - B y z := by
    funext y z
    have h := D.d40 hT y (z 0) (z 1)
      (fun i => z i.succ.succ)
    have tz4 : Fin.cons (z 1) (Fin.cons (z 0) (fun i : Fin k => z i.succ.succ)) =
        z ∘ Equiv.swap 0 1 := by
      have hh := hswap (z 0) (z 1) (fun i => z i.succ.succ)
      rw [hcons] at hh
      exact hh.symm
    simp only [hcons, tz4] at h
    dsimp only [S, B, A, c8S]
    linarith only [h]
  have hDS (d p q : Qb (𝓡 n) x) :
      D.j7 S x (Fin.cons d (Fin.cons p (Fin.cons q v))) =
        D.j7 B x (Fin.cons d (Fin.cons q (Fin.cons p v))) -
          D.j7 B x (Fin.cons d (Fin.cons p (Fin.cons q v))) := by
    rw [hS, D.cYN (hB.perm (Equiv.swap 0 1)) hB]
    dsimp only
    rw [D.bpY]
    congr 2
    exact congrArg (fun w : Fin (k + 2) → Qb (𝓡 n) x =>
      (Fin.cons d w : Fin (k + 3) → Qb (𝓡 n) x))
      (hswap p q v)
  have hpoint (d : Qb (𝓡 n) x) :
      D.j7 B x (Fin.cons a (Fin.cons d (Fin.cons d v))) -
        D.j7 B x (Fin.cons d (Fin.cons d (Fin.cons a v))) =
      -(D.c8S A x a d (Fin.cons d v) +
        D.j7 S x (Fin.cons d (Fin.cons a (Fin.cons d v)))) := by
    have h := D.d40 hA x a d (Fin.cons d v)
    change D.j7 B x (Fin.cons a (Fin.cons d (Fin.cons d v))) -
      D.j7 B x (Fin.cons d (Fin.cons a (Fin.cons d v))) =
      -D.c8S A x a d (Fin.cons d v) at h
    rw [hDS]
    linarith only [h]
  dsimp only
  rw [D.jos hD hT]
  simp only [agS, aaC,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => hpoint _)
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma tz6
    (D : aO g) {T : r6 n M 4}
    (hT : vX T)
    (hDT : vX (D.j7 T))
    (x : M) (a b c d : Qb (𝓡 n) x) :
    D.j7 (D.j7 (g.ak7 T)) x ![a, b, c, d] =
      ∑ i, D.j7 (D.j7 T) x
        ![a, b, g.orthonormalBasis x i, g.orthonormalBasis x i, c, d] := by
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective ![2, 0, 1, 3, 4] (by decide)
  let S : r6 n M 5 :=
    fun y z => D.j7 T y (z ∘ σ)
  have hp (y : M) (p q r s t : Qb (𝓡 n) y) :
      ![p, q, r, s, t] ∘ σ = ![r, p, q, s, t] := by
    ext i; fin_cases i <;> rfl
  have htrace : D.j7 (g.ak7 T) = g.ak7 S := by
    funext y z
    have hz : ![z 0, z 1, z 2] = z := by ext i; fin_cases i <;> rfl
    rw [← hz]
    have h := D.cq1 hT y (z 0) ![z 1, z 2]
    simpa only [Matrix.Fin.cons_vecCons, RiemannianMetric.ak7, S, hp] using h
  rw [htrace]
  have h := D.cq1 (hDT.perm σ) x a ![b, c, d]
  simp only [Matrix.Fin.cons_vecCons] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [D.bpY]
  congr 1
  ext j; fin_cases j <;> rfl
lemma odi
    (D : aO g) {T : r6 n M 4}
    (hT : vX T)
    (hDT : vX (D.j7 T))
    (x : M) (u v : Qb (𝓡 n) x) :
    D.agS (g.ak7 T) x ![u, v] =
      g.ak7 (D.agS T) x ![u, v] := by
  change (∑ i, D.j7 (D.j7 (g.ak7 T)) x
    ![g.orthonormalBasis x i, g.orthonormalBasis x i, u, v]) =
      ∑ j, ∑ i, D.j7 (D.j7 T) x
        ![g.orthonormalBasis x i, g.orthonormalBasis x i,
          g.orthonormalBasis x j, g.orthonormalBasis x j, u, v]
  simp only [D.tz6 hT hDT]
  exact Finset.sum_comm
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma tz7
    (D : aO g) {T : r6 n M 6}
    (hT : vX T)
    (hDT : vX (D.j7 T))
    (x : M) (a b c d e f : Qb (𝓡 n) x) :
    D.j7 (D.j7 (g.ak7 T)) x
        ![a, b, c, d, e, f] =
      ∑ i, D.j7 (D.j7 T) x
        ![a, b, g.orthonormalBasis x i, g.orthonormalBasis x i, c, d, e, f] := by
  let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective ![2, 0, 1, 3, 4, 5, 6] (by decide)
  let S : r6 n M 7 :=
    fun y z => D.j7 T y (z ∘ σ)
  have hp (y : M) (p q r s t u v : Qb (𝓡 n) y) :
      ![p, q, r, s, t, u, v] ∘ σ = ![r, p, q, s, t, u, v] := by
    ext i; fin_cases i <;> rfl
  have htrace : D.j7 (g.ak7 T) = g.ak7 S := by
    funext y z
    have hz : ![z 0, z 1, z 2, z 3, z 4] = z := by ext i; fin_cases i <;> rfl
    rw [← hz]
    have h := D.cq1 hT y (z 0) ![z 1, z 2, z 3, z 4]
    simpa only [Matrix.Fin.cons_vecCons, RiemannianMetric.ak7, S, hp] using h
  rw [htrace]
  have h := D.cq1 (hDT.perm σ) x a ![b, c, d, e, f]
  simp only [Matrix.Fin.cons_vecCons] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [D.bpY]
  congr 1
  ext j; fin_cases j <;> rfl
lemma tz8
    (D : aO g) {T : r6 n M 6}
    (hT : vX T)
    (hDT : vX (D.j7 T))
    (x : M) (a b c d : Qb (𝓡 n) x) :
    D.agS (g.ak7 T) x ![a, b, c, d] =
      g.ak7 (D.agS T) x ![a, b, c, d] := by
  change (∑ i, D.j7 (D.j7 (g.ak7 T)) x
    ![g.orthonormalBasis x i, g.orthonormalBasis x i, a, b, c, d]) =
      ∑ j, ∑ i, D.j7 (D.j7 T) x
        ![g.orthonormalBasis x i, g.orthonormalBasis x i,
          g.orthonormalBasis x j, g.orthonormalBasis x j, a, b, c, d]
  simp only [D.tz7 hT hDT]
  exact Finset.sum_comm
end PoincareMT.aO
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem tAo (D : aO g) {k : ℕ}
    {T : r6 n M k} (hT : vX T) :
    vX (D.agS T) :=
  (D.a3P (D.a3P hT)).ak7
theorem joA (D : aO g) {k : ℕ}
    {T : r6 n M k} (hT : vX T) (p : M) :
    ∃ A : MultilinearMap ℝ (fun _ : Fin k => Qb (𝓡 n) p) ℝ,
      ∀ v, D.agS T p v = A v :=
  (D.tAo hT).1 p
def dOl (D : aO g) {k : ℕ}
    {T : r6 n M k} (hT : vX T) (p : M) :
    aei (Qb (𝓡 n) p) k :=
  aei.toMultilinear.symm (D.joA hT p).choose
@[simp] theorem hN9 (D : aO g) {k : ℕ}
    {T : r6 n M k} (hT : vX T) (p : M)
    (v : Fin k → Qb (𝓡 n) p) :
    D.dOl hT p v = D.agS T p v :=
  ((D.joA hT p).choose_spec v).symm
end PoincareMT.aO
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Filter Set
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma odp [T2Space M]
    (D : aO g) {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U) {x : M} (hx : x ∈ U)
    (hmax : IsLocalMax f x) : D.laplacian f x ≤ 0 := by
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) x).mem_iff.mp
    (hU.mem_nhds hx)
  let F : M → ℝ := fun y => b y * f y
  have hF : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ F := by
    apply contMDiff_of_tsupport
    intro y hy
    have hyU : y ∈ U := hb (tsupport_mul_subset_left hy)
    exact b.contMDiffAt.mul ((hf y hyU).contMDiffAt (hU.mem_nhds hyU))
  have heq : F =ᶠ[𝓝 x] f := by
    filter_upwards [b.eventuallyEq_one] with y hy
    simp only [F, hy, Pi.one_apply, one_mul]
  have kS8 : IsLocalMax F x := by
    filter_upwards [heq, hmax] with y hy tAj
    simpa only [hy, heq.self_of_nhds] using tAj
  rw [← D.aUf heq]
  exact D.laplacian_nonpos_of_isLocalMax hF kS8
private lemma tAk (D : aO g) {J : Type} [Fintype J]
    (f : J → M → ℝ) {U : Set M} (hU : IsOpen U)
    (hf : ∀ j, Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f j) U)
    {x : M} (hx : x ∈ U) (a b : Qb (𝓡 n) x) :
    D.k8 (fun y => ∑ j, f j y) x a b = ∑ j, D.k8 (f j) x a b := by
  let Y := FiberBundle.extend (Qa ℝ (Fin n)) b
  have hY := FiberBundle.contMDiffAt_extend (𝓡 n)
    (Qa ℝ (Fin n)) (k := ∞) b
  have hfx j := (hf j x hx).contMDiffAt (hU.mem_nhds hx)
  have hi : (fun y => mvfderiv (𝓡 n) (fun z => ∑ j, f j z) y (Y y)) =ᶠ[𝓝 x]
      (fun y => ∑ j, mvfderiv (𝓡 n) (f j) y (Y y)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact dMx f y (Y y) fun j =>
      ((hf j y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hdiff (j : J) : Qe (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y => mvfderiv (𝓡 n) (f j) y (Y y)) x :=
    (djV (hfx j) hY).mdifferentiableAt (by simp)
  simp only [k8, axg, FiberBundle.extend_apply_self]
  change mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) (fun z => ∑ j, f j z) y (Y y)) x a -
      mvfderiv (𝓡 n) (fun y => ∑ j, f j y) x (D.connection Y x a) = _
  rw [Poincare.aMc hi, dMx _ x a hdiff,
    dMx f x (D.connection Y x a)
      (fun j => (hfx j).mdifferentiableAt (by simp)), Finset.sum_sub_distrib]
lemma kVV (D : aO g) {J : Type} [Fintype J]
    (f : J → M → ℝ) {U : Set M} (hU : IsOpen U)
    (hf : ∀ j, Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f j) U)
    {x : M} (hx : x ∈ U) :
    D.laplacian (fun y => ∑ j, f j y) x = ∑ j, D.laplacian (f j) x := by
  simp only [laplacian, D.tAk f hU hf hx]
  exact Finset.sum_comm
theorem odq
    (D : aO g) {J : Type} [Fintype J] {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    (c : J → ℝ) (W : J → Fin k → (y : M) → Qb (𝓡 n) y)
    {U : Set M} (hU : IsOpen U)
    (hW : ∀ j i, Qi (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (W j i)) U)
    {x : M} (hx : x ∈ U)
    (fO : ∀ j i v, D.connection (W j i) x v = 0)
    (kJ : ∀ j i v, D.connection
      (D.aiR
        (FiberBundle.extend (Qa ℝ (Fin n)) v) (W j i)) x v = 0) :
    (∑ j, c j * D.agS T x (fun i => W j i x)) =
      D.laplacian (fun y => ∑ j, c j * T y (fun i => W j i y)) x := by
  have hsmooth j := (contMDiffOn_const (c := c j)).mul (hT.2 U hU (W j) (hW j))
  rw [D.kVV (fun j y => c j * T y (fun i => W j i y)) hU hsmooth hx]
  apply Finset.sum_congr rfl
  intro j _
  rw [D.beZ, D.kVQ hT (W j) x
    (fun i => (hW j i x hx).contMDiffAt (hU.mem_nhds hx)) (fO j) (kJ j)]
theorem odl [T2Space M]
    (D : aO g) {J : Type} [Fintype J] {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    (c : J → ℝ) (W : J → Fin k → (y : M) → Qb (𝓡 n) y)
    {U : Set M} (hU : IsOpen U)
    (hW : ∀ j i, Qi (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (W j i)) U)
    {x : M} (hx : x ∈ U)
    (fO : ∀ j i v, D.connection (W j i) x v = 0)
    (kJ : ∀ j i v, D.connection
      (D.aiR
        (FiberBundle.extend (Qa ℝ (Fin n)) v) (W j i)) x v = 0)
    (hmax : IsLocalMax (fun y => ∑ j, c j * T y (fun i => W j i y)) x) :
    (∑ j, c j * D.agS T x (fun i => W j i x)) ≤ 0 := by
  rw [D.odq hT c W hU hW hx fO kJ]
  apply D.odp hU _ hx hmax
  intro y hy
  exact ContMDiffWithinAt.sum fun j _ =>
    contMDiffWithinAt_const.mul (hT.2 U hU (W j) (hW j) y hy)
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma cO7
    {k l : ℕ} (D : aO g)
    {S : r6 n M k} {T : r6 n M l}
    (hS : vX S) (hT : vX T)
    (x : M) (u : Qb (𝓡 n) x)
    (v : Fin (k + l) → Qb (𝓡 n) x) :
    D.j7 (tensorProduct S T) x (Fin.cons u v) =
      D.j7 S x
          (Fin.cons u (fun i => v (Fin.castAdd l i))) *
        T x (fun j => v (Fin.natAdd k j)) +
      S x (fun i => v (Fin.castAdd l i)) *
        D.j7 T x
          (Fin.cons u (fun j => v (Fin.natAdd k j))) := by
  classical
  let X := fun z : Qb (𝓡 n) x =>
    FiberBundle.extend (Qa ℝ (Fin n)) z
  have hSx := hS.contMDiffAt_extend x (fun i => v (Fin.castAdd l i))
  have hTx := hT.contMDiffAt_extend x (fun j => v (Fin.natAdd k j))
  have hderiv := tzD hS hT x v u
  simp only [j7, tensorProduct, Fin.cons_zero, Fin.cons_succ] at hderiv ⊢
  rw [hderiv]
  simp only [Fin.sum_univ_add]
  have hcast (i : Fin k) (q : Fin k) (z : Qb (𝓡 n) x) :
      (Function.update v (Fin.castAdd l i) z) (Fin.castAdd l q) =
        (Function.update (fun r => v (Fin.castAdd l r)) i z) q := by
    by_cases h : q = i
    · subst q; simp
    · have h' : Fin.castAdd l i ≠ Fin.castAdd l q := by
        intro hh
        exact h (Fin.castAdd_injective k l hh.symm)
      simp [Function.update_of_ne h', h]
  have hnat (i : Fin l) (q : Fin l) (z : Qb (𝓡 n) x) :
      (Function.update v (Fin.natAdd k i) z) (Fin.natAdd k q) =
        (Function.update (fun r => v (Fin.natAdd k r)) i z) q := by
    by_cases h : q = i
    · subst q; simp
    · have h' : Fin.natAdd k i ≠ Fin.natAdd k q := by
        intro hh
        exact h (Fin.natAdd_injective l k hh.symm)
      simp [Function.update_of_ne h', h]
  have jor (i : Fin k) (j : Fin l) :
      Fin.natAdd k j ≠ Fin.castAdd l i := by
    intro h
    have hh := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hh
    omega
  have kVK (i : Fin l) (j : Fin k) :
      Fin.castAdd l j ≠ Fin.natAdd k i := by
    intro h
    exact jor j i h.symm
  have fO (i : Fin k) :
      (fun q => Function.update v (Fin.castAdd l i)
        ((D.connection (FiberBundle.extend (Qa ℝ (Fin n))
          (v (Fin.castAdd l i))) x) u) (Fin.castAdd l q)) =
      Function.update (fun q => v (Fin.castAdd l q)) i
        ((D.connection (FiberBundle.extend (Qa ℝ (Fin n))
          (v (Fin.castAdd l i))) x) u) := by
    funext q
    exact hcast i q _
  have kJ (i : Fin l) :
      (fun q => Function.update v (Fin.natAdd k i)
        ((D.connection (FiberBundle.extend (Qa ℝ (Fin n))
          (v (Fin.natAdd k i))) x) u) (Fin.natAdd k q)) =
      Function.update (fun q => v (Fin.natAdd k q)) i
        ((D.connection (FiberBundle.extend (Qa ℝ (Fin n))
          (v (Fin.natAdd k i))) x) u) := by
    funext q
    exact hnat i q _
  have kVL (i : Fin k) :
      (fun j => Function.update v (Fin.castAdd l i)
        ((D.connection (FiberBundle.extend (Qa ℝ (Fin n))
          (v (Fin.castAdd l i))) x) u) (Fin.natAdd k j)) =
      (fun j => v (Fin.natAdd k j)) := by
    funext j
    simp [Function.update_of_ne (jor i j)]
  have d2G (i : Fin l) :
      (fun j => Function.update v (Fin.natAdd k i)
        ((D.connection (FiberBundle.extend (Qa ℝ (Fin n))
          (v (Fin.natAdd k i))) x) u) (Fin.castAdd l j)) =
      (fun j => v (Fin.castAdd l j)) := by
    funext j
    simp [Function.update_of_ne (kVK i j)]
  simp_rw [fO, kVL, kJ, d2G]
  simp only [smul_eq_mul, FiberBundle.extend_apply_self]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring
lemma tzE
    (D : aO g)
    {S T : r6 n M 2}
    (hS : vX S) (hT : vX T)
    (x : M) (a b c : Qb (𝓡 n) x) :
    D.j7
        (fun y z => ∑ i, S y ![z 0, (g.orthonormalBasis y i)] *
          T y ![(g.orthonormalBasis y i), z 1]) x ![a, b, c] =
      ∑ i, (D.j7 S x
          ![a, b, g.orthonormalBasis x i] * T x ![g.orthonormalBasis x i, c] +
        S x ![b, g.orthonormalBasis x i] *
          D.j7 T x
            ![a, g.orthonormalBasis x i, c]) := by
  let σ : Equiv.Perm (Fin 4) :=
    Equiv.ofBijective ![2, 0, 1, 3] (by decide)
  have hP := bHX hS hT
  have htrace := D.cq1 (hP.perm σ) x a ![b, c]
  simp only [Matrix.Fin.cons_vecCons] at htrace
  have hC :
      g.ak7 (fun y (w : Fin 4 → Qb (𝓡 n) y) => tensorProduct S T y (w ∘ σ)) =
        (fun y (z : Fin 2 → Qb (𝓡 n) y) => ∑ i, S y ![z 0, (g.orthonormalBasis y i)] *
          T y ![(g.orthonormalBasis y i), z 1]) := by
    funext y z
    apply Finset.sum_congr rfl
    intro i hi
    have hz :
        (Fin.cons (g.orthonormalBasis y i)
          (Fin.cons (g.orthonormalBasis y i) z)) ∘ σ =
          ![z 0, g.orthonormalBasis y i, g.orthonormalBasis y i, z 1] := by
      ext j
      fin_cases j <;> rfl
    change tensorProduct S T y
      ((Fin.cons (g.orthonormalBasis y i)
        (Fin.cons (g.orthonormalBasis y i) z)) ∘ σ) = _
    rw [hz]
    simp only [tensorProduct]
    congr 1
    · congr 1
      ext j
      fin_cases j <;> rfl
    · congr 1
      ext j
      fin_cases j <;> rfl
  rw [← hC, htrace]
  apply Finset.sum_congr rfl
  intro i hi
  rw [D.bpY]
  have heq : Fin.cons a (fun j : Fin 4 =>
      ![a, g.orthonormalBasis x i, g.orthonormalBasis x i, b, c]
        (σ j).succ) =
      ![a, b, g.orthonormalBasis x i, g.orthonormalBasis x i, c] := by
    ext j
    fin_cases j <;> rfl
  change D.j7 (tensorProduct S T) x
      (Fin.cons a (fun j : Fin 4 =>
        ![a, g.orthonormalBasis x i, g.orthonormalBasis x i, b, c]
          (σ j).succ)) = _
  rw [heq]
  have hp := D.cO7 hS hT x a
    ![b, g.orthonormalBasis x i, g.orthonormalBasis x i, c]
  simp only [Matrix.Fin.cons_vecCons] at hp
  rw [hp]
  have tzF : (fun j : Fin 2 =>
      ![b, g.orthonormalBasis x i, g.orthonormalBasis x i, c]
        (Fin.castAdd 2 j)) = ![b, g.orthonormalBasis x i] := by
    funext j
    fin_cases j <;> rfl
  have tzG : (fun j : Fin 2 =>
      ![b, g.orthonormalBasis x i, g.orthonormalBasis x i, c]
        (Fin.natAdd 2 j)) = ![g.orthonormalBasis x i, c] := by
    funext j
    fin_cases j <;> rfl
  rw [tzF, tzG]
  have tzH : Fin.cons a ![b, g.orthonormalBasis x i] =
      ![a, b, g.orthonormalBasis x i] := by
    ext j; fin_cases j <;> rfl
  have tzI : Fin.cons a ![g.orthonormalBasis x i, c] =
      ![a, g.orthonormalBasis x i, c] := by
    ext j; fin_cases j <;> rfl
  rw [tzH, tzI]
lemma oc3
    (D : aO g)
    {S T : r6 n M 2}
    (hS : vX S) (hT : vX T) :
    vX (fun y (z : Fin 2 → Qb (𝓡 n) y) =>
      ∑ i, S y ![z 0, (g.orthonormalBasis y i)] *
        T y ![(g.orthonormalBasis y i), z 1]) := by
  let σ : Equiv.Perm (Fin 4) :=
    Equiv.ofBijective ![2, 0, 1, 3] (by decide)
  have hP := bHX hS hT
  have hC :
      g.ak7 (fun y (w : Fin 4 → Qb (𝓡 n) y) => tensorProduct S T y (w ∘ σ)) =
        (fun y (z : Fin 2 → Qb (𝓡 n) y) => ∑ i, S y ![z 0, (g.orthonormalBasis y i)] *
          T y ![(g.orthonormalBasis y i), z 1]) := by
    funext y z
    apply Finset.sum_congr rfl
    intro i hi
    have hz :
        (Fin.cons (g.orthonormalBasis y i)
          (Fin.cons (g.orthonormalBasis y i) z)) ∘ σ =
          ![z 0, g.orthonormalBasis y i, g.orthonormalBasis y i, z 1] := by
      ext j
      fin_cases j <;> rfl
    change tensorProduct S T y
      ((Fin.cons (g.orthonormalBasis y i)
        (Fin.cons (g.orthonormalBasis y i) z)) ∘ σ) = _
    rw [hz]
    simp only [tensorProduct]
    congr 1
    · congr 1
      ext j
      fin_cases j <;> rfl
    · congr 1
      ext j
      fin_cases j <;> rfl
  rw [← hC]
  exact (hP.perm σ).ak7
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma jkB
    (D : aO g) {k : ℕ} {T : r6 n M (k + 4)}
    (hT : vX T) (x : M) (u : Qb (𝓡 n) x)
    (v : Fin k → Qb (𝓡 n) x) :
    D.j7 (g.ak7 (g.ak7 T)) x (Fin.cons u v) =
      ∑ i, ∑ j, D.j7 T x
        (Fin.cons u (Fin.cons (g.orthonormalBasis x i) (Fin.cons (g.orthonormalBasis x i)
          (Fin.cons (g.orthonormalBasis x j) (Fin.cons (g.orthonormalBasis x j) v))))) := by
  rw [D.cq1 (hT.ak7 (g := g))]
  simp_rw [D.cq1 hT]
  exact Finset.sum_comm
end PoincareMT.aO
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
local notation "H% " V => (fun q : F.Point ↦ TotalSpace.mk'
  (Qa ℝ (Fin n)) (E := F.Horizontal) q (V q))
theorem zrR
    (D : arj F S) {V W : as6 F} {p : F.Point}
    (hV : Qe (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (H% V) p)
    (hW : Qe (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (H% W) p) :
    aUw D (V + W) p =
      aUw D V p + aUw D W p := by
  let t := F.rW p
  let x := aOx S p
  have hv := (S t).fNt V x hV
  have hw := (S t).fNt W x hW
  have hr : bqK S t (V + W) =
      bqK S t V + bqK S t W := by
    funext y
    exact map_add ((S t).aoE y).symm _ _
  let j := (S t).aoE x
  apply ContinuousLinearMap.ext
  intro v
  change j ((D.at1 t).connection (bqK S t (V + W)) x
    (j.symm v)) = j ((D.at1 t).connection (bqK S t V) x
    (j.symm v)) + j ((D.at1 t).connection (bqK S t W) x
    (j.symm v))
  erw [hr, (D.at1 t).connection.isCovariantDerivativeOn.add hv hw]
  simp only [add_apply, map_add]
  rfl
theorem zrS
    (D : arj F S) {V : as6 F}
    {f : F.Point → ℝ} {p : F.Point}
    (hf : Qe (gI n) 𝓘(ℝ) f p)
    (hV : Qe (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (H% V) p)
    (v : F.Horizontal p) :
    aUw D (f • V) p v =
      f p • aUw D V p v +
        mvfderiv (gI n) f p v.val • V p := by
  let t := F.rW p
  let : Qd (Qa ℝ (Fin n)) (S t).Point := (S t).chartedSpace
  let x := aOx S p
  let j := (S t).aoE x
  have hv := (S t).fNt V x hV
  have hi := ((S t).aBh x).mdifferentiableAt (by simp)
  have hf' : Qe (𝓡 n) 𝓘(ℝ)
      (f ∘ (Subtype.val : (S t).Point → F.Point)) x := hf.comp x hi
  have hr : bqK S t (f • V) =
      (f ∘ (Subtype.val : (S t).Point → F.Point)) • bqK S t V := by
    funext y
    exact map_smul ((S t).aoE y).symm _ _
  have hd : mvfderiv (𝓡 n) (f ∘ (Subtype.val : (S t).Point → F.Point)) x (j.symm v) =
      mvfderiv (gI n) f p v.val := by
    rw [mvfderiv_comp_apply x hf hi, ← (S t).dQ2]
    simp only [j, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  change j ((D.at1 t).connection (bqK S t (f • V)) x
    (j.symm v)) = _
  erw [hr, (D.at1 t).connection.isCovariantDerivativeOn.leibniz hv hf']
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, hd]
  simp only [j, ContinuousLinearEquiv.apply_symm_apply]
  rfl
theorem fQl
    (D : arj F S) :
    IsCovariantDerivativeOn (I := gI n) (Qa ℝ (Fin n))
      (aYW D) univ where
  add hV hW _ := by
    apply ContinuousLinearMap.ext
    intro Z
    simp only [aYW, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      zrR D hV hW, qlX hV hW,
      smul_add]
    abel
  leibniz := by
    intro V f p hV hf _
    apply ContinuousLinearMap.ext
    intro Z
    simp only [aYW, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, zrS D hf hV,
      qlY hf hV, smul_add, smul_smul]
    have hd := congrArg (mvfderiv (gI n) f p) (F.eON p Z)
    simp only [map_add, map_smul, smul_eq_mul] at hd
    rw [hd]
    simp only [ald.rW]
    module
noncomputable def qlT (D : arj F S) :
    CovariantDerivative (gI n) (Qa ℝ (Fin n)) F.Horizontal :=
  ⟨aYW D, fQl D⟩
theorem oZU
    (D : arj F S) (V : as6 F) (p : F.Point) :
    aYW D V p (F.ajt p) =
      bqL F V p := by
  have hp : F.aou p (F.ajt p) = 0 := by
    apply Subtype.ext
    simp only [F.cRj, F.ajt_normalized, one_smul, sub_self]
    rfl
  change aUw D V p (F.aou p (F.ajt p)) +
    (show ℝ from mfderiv (gI n) 𝓘(ℝ) F.rW p (F.ajt p)) •
      bqL F V p = _
  erw [hp, map_zero, F.ajt_normalized, one_smul, zero_add]
theorem oZV
    (D : arj F S) (V : as6 F) (p : F.Point)
    (v : F.Horizontal p) :
    aYW D V p v.val =
      aUw D V p v := by
  change aUw D V p (F.aou p v.val) +
    (show ℝ from mfderiv (gI n) 𝓘(ℝ) F.rW p v.val) •
      bqL F V p = _
  erw [F.bIL, v.property, zero_smul, add_zero]
theorem j4R
    (D : arj F S) {V W : as6 F} {p : F.Point}
    (hV : Qe (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (H% V) p)
    (hW : Qe (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (H% W) p)
    (v : F.Horizontal p) :
    mvfderiv (gI n) (fun q ↦ F.q8.inner q (V q) (W q)) p v.val =
      F.q8.inner p (aUw D V p v) (W p) +
        F.q8.inner p (V p) (aUw D W p v) := by
  let t := F.rW p
  let : Qd (Qa ℝ (Fin n)) (S t).Point := (S t).chartedSpace
  let x := aOx S p
  let j := (S t).aoE x
  let : RiemannianBundle (Qb (𝓡 n) : (S t).Point → Type _) :=
    ⟨(S t).abN.toRiemannianMetric⟩
  have hv := (S t).fNt V x hV
  have hw := (S t).fNt W x hW
  have hm := (D.at1 t).a7t.mvfderiv_inner_eq
    (x := x) (fun _ ↦ j.symm v) hv hw
  change mvfderiv (𝓡 n) (fun y : (S t).Point ↦ (S t).abN.inner y
      (bqK S t V y) (bqK S t W y)) x
      (j.symm v) =
    (S t).abN.inner x
        ((D.at1 t).connection (bqK S t V) x (j.symm v))
        (bqK S t W x) +
      (S t).abN.inner x (bqK S t V x)
        ((D.at1 t).connection (bqK S t W) x (j.symm v)) at hm
  have he : (fun y : (S t).Point ↦ (S t).abN.inner y
      (bqK S t V y) (bqK S t W y)) =
      (fun q : F.Point ↦ F.q8.inner q (V q) (W q)) ∘ Subtype.val := by
    funext y
    exact ((S t).ahN y _ _).trans (by
      simp only [bqK, ContinuousLinearEquiv.apply_symm_apply]
      rfl)
  have hg := (F.q8.contMDiff p).mdifferentiableAt (by simp)
  have hh := hg.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : F.Point ↦ ℝ) hV hW
  rw [mdifferentiableAt_totalSpace] at hh
  have hpair : Qe (gI n) 𝓘(ℝ)
      (fun q ↦ F.q8.inner q (V q) (W q)) p := hh.2
  have hi := ((S t).aBh x).mdifferentiableAt (by simp)
  erw [he, mvfderiv_comp_apply x hpair hi, ← (S t).dQ2] at hm
  simp only [j, ContinuousLinearEquiv.apply_symm_apply] at hm
  erw [(S t).ahN, (S t).ahN] at hm
  simpa only [bqK, aUw,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply] using! hm
theorem jAC
    (D : arj F S) {V W : as6 F} {p : F.Point}
    (hV : Qe (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (H% V) p)
    (hW : Qe (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (H% W) p)
    (Z : Qb (gI n) p) :
    mvfderiv (gI n) (fun q ↦ F.q8.inner q (V q) (W q)) p Z -
      F.q8.inner p (aYW D V p Z) (W p) -
      F.q8.inner p (V p) (aYW D W p Z) =
    (show ℝ from mfderiv (gI n) 𝓘(ℝ) F.rW p Z) *
      byf F p (V p) (W p) := by
  have hd := congrArg
    (mvfderiv (gI n) (fun q ↦ F.q8.inner q (V q) (W q)) p)
    (F.eON p Z)
  simp only [map_add, map_smul, smul_eq_mul,
    j4R D hV hW] at hd
  rw [ql3 hV hW]
  simp only [aYW, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_apply, smul_eq_mul,
    b6g]
  rw [hd]
  simp only [ald.rW]
  ring!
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
noncomputable def ezk (A : apE n X) :
    letI := aHZ A
    ∀ p : X, Qb (gI n) p := by
  letI := aHZ A
  intro p
  let b := Classical.choose (bUv A p)
  letI := aAo (A.box b).interval
  let q := (arN (A.box b)).symm p
  exact mfderiv (gI n) (gI n) (A.box b).tol9 q
    (dGA (A.box b) q)
theorem j4H (A : apE n X) (b : A.alS)
    (p : aYg (A.box b)) :
    letI := aAo (A.box b).interval
    letI := aHZ A
    ezk A ((A.box b).tol9 p) =
      mfderiv (gI n) (gI n) (A.box b).tol9 p
        (dGA (A.box b) p) := by
  let := aAo (A.box b).interval
  let := aHZ A
  let c := Classical.choose (bUv A ((A.box b).tol9 p))
  let := aAo (A.box c).interval
  let f : aYg (A.box b) → aYg (A.box c) :=
    (arN (A.box c)).symm ∘ (A.box b).tol9
  have hp : (A.box b).tol9 p ∈ (arN (A.box c)).target :=
    Classical.choose_spec (bUv A ((A.box b).tol9 p))
  have hf : Qg (gI n) (gI n) ∞ f p :=
    (ezm A b c).contMDiffAt
      (((arN (A.box b)).trans (arN (A.box c)).symm).open_source.mem_nhds
        ⟨mem_univ p, hp⟩)
  have heq : (A.box c).tol9 ∘ f =ᶠ[𝓝 p] (A.box b).tol9 := by
    filter_upwards [((arN (A.box c)).open_target.preimage
      (A.box b).cTR.continuous).mem_nhds hp] with q hq
    exact drM (A.box c) hq
  have hchain := mfderiv_comp_apply p
    (((deP A c).contMDiff (f p)).mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)) (dGA (A.box b) p)
  have ae5 := congrArg
    (fun L : ahC n →L[ℝ] ahC n ↦
      L (dGA (A.box b) p))
    (heq.mfderiv_eq (I := gI n) (I' := gI n))
  have bvj := zp2 A b c p hp
  rw [bvj] at hchain
  exact hchain.symm.trans ae5
theorem qk1 (A : apE n X) :
    letI := aHZ A
    ∀ p : X, mfderiv (gI n) 𝓘(ℝ) A.time p (ezk A p) = 1 := by
  let := aHZ A
  intro p
  let b := Classical.choose (bUv A p)
  let := aAo (A.box b).interval
  let q := (arN (A.box b)).symm p
  have hp : p ∈ (arN (A.box b)).target :=
    Classical.choose_spec (bUv A p)
  have hright : (A.box b).tol9 q = p := drM (A.box b) hp
  have hchain := mfderiv_comp_apply q
    ((j4y A ((A.box b).tol9 q)).mdifferentiableAt (by simp))
    (((deP A b).contMDiff q).mdifferentiableAt (by simp))
    (dGA (A.box b) q)
  have heq : A.time ∘ (A.box b).tol9 = (fun q : aYg (A.box b) ↦ q.1.val) :=
    funext (A.box b).edC
  rw [heq, qln, hright] at hchain
  exact hchain.symm
theorem qk0 (A : apE n X) :
    letI := aHZ A
    letI : Qf (gI n) ∞ X := cKK A
    Qh (gI n)
      ((gI n).prod 𝓘(ℝ, ahC n)) ∞
      (fun p : X ↦ Bundle.TotalSpace.mk' (ahC n)
        (E := (Qb (gI n) : X → Type _)) p (ezk A p)) := by
  let := aHZ A
  let : Qf (gI n) ∞ X := cKK A
  apply (j4D (fun b ↦ arN (A.box b)) (bUv A)
    (ezm A) _).mpr
  intro b
  let := aAo (A.box b).interval
  let : Qf (𝓡∂ 1) ∞ (A.box b).interval.domain := f2p (A.box b).interval
  have hmap := (deP A b).contMDiff.contMDiff_tangentMap
    (m := ∞) (by simp)
  have hcomp := hmap.comp (zp4 (A.box b))
  apply hcomp.contMDiffOn.congr
  intro q _
  change Bundle.TotalSpace.mk' (ahC n) ((A.box b).tol9 q)
      (ezk A ((A.box b).tol9 q)) =
    Bundle.TotalSpace.mk' (ahC n) ((A.box b).tol9 q)
      (mfderiv (gI n) (gI n) (A.box b).tol9 q
        (dGA (A.box b) q))
  rw [j4H]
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
noncomputable def zsK
    (hc : dGw.{u, u}
      (aLp R.e9 Q hQ a) R.oZ)
    (hcc : dGw.{u, 0}
      (aLp R.e9 Q hQ a) R.oZ) :
    bJN R Q hQ a where
  cik := cik A Q hQ a
  realization := zsL hc hcc
  dV5_eq := rfl
  bQr := bI2 R.oZ Q hQ a
  lxc := rfl
  identification := gAx R.e9 Q hQ a
  b5T := lw8 R.e9 Q hQ a
  qmj := ijA R.e9 Q hQ a
  qmk := fQC R.e9 Q a
  ajt_eq := zsM R.e9 Q hQ a
  horizontal := aB1 R.e9 Q hQ a
  zsy := ijz R.e9 Q hQ a
  qml := jGi R.e9 Q hQ a
  qmm := qmt R.e9 Q hQ a
  clW := fQD R.e9 Q hQ a
  ahN := dCC R.e9 Q hQ a
  ag2 := dCB R.e9 R.slices Q hQ a
  b1d := gAw R.e9 R.slices Q hQ a
  jGl := ijy R.e9 R.slices Q hQ a
  ijE := gAv R.e9 R.slices Q hQ a
noncomputable def aYh (R : GeneralizedFlowCarrierConclusion A)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ) : bJN R Q hQ a :=
  zsK
    (qmu R.compatible)
    (qmu R.fNs)
end PoincareMT.aNR
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure ahm (A : l5.{u}) where
  map : cZ → A.carrier
  inverse : A.carrier → cZ
  agA : Qi (𝓡 3) (𝓡 3) ∞ map (Metric.ball 0 2)
  yF : Qi (𝓡 3) (𝓡 3) ∞ inverse (map '' Metric.ball 0 2)
  tA : Set.LeftInvOn inverse map (Metric.ball 0 2)
  z7 : Set.LeftInvOn map inverse (map '' Metric.ball 0 2)
  open_embedding : Topology.IsOpenEmbedding
    (fun x : Metric.ball (0 : cZ) 2 => map x.1)
def ahm.closedBall {A : l5.{u}}
    (B : ahm A) : Set A.carrier :=
  B.map '' Metric.closedBall 0 1
structure a66 (A B C : l5.{u}) where
  aP1 : ahm A
  aYi : ahm B
  ayh : Set C.carrier
  aGn : Set C.carrier
  bC6 : IsOpen ayh
  bAM : IsOpen aGn
  bet : ak4 A C aP1.closedBallᶜ ayh
  bbe : ak4 B C aYi.closedBallᶜ aGn
  b2H : Disjoint ayh aGn
  bMX : Qx (𝓡 2) (𝓡 2) aZ aZ ∞
  collar : e8 → C.carrier
  bYe : C.carrier → e8
  b7j : Qi ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ collar
    (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)
  b7k : Qi (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
    bYe (collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1))
  cC8 : Set.LeftInvOn bYe collar
    (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)
  drP : Set.LeftInvOn collar bYe
    (collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1))
  bMk : IsOpen (collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1))
  cKM : ∀ z : aZ, ∀ s ∈ Set.Ioo (-1 : ℝ) 0,
    collar (z, s) = bet.map (aP1.map ((1 - s) • z.1))
  deS : ∀ z : aZ, ∀ s ∈ Set.Ioo (0 : ℝ) 1,
    collar (z, s) = bbe.map
      (aYi.map ((1 + s) • (bMX z).1))
  b2I : Disjoint (collar '' (Set.univ ×ˢ ({0} : Set ℝ)))
    (ayh ∪ aGn)
  cover : ayh ∪ aGn ∪
    (collar '' (Set.univ ×ˢ ({0} : Set ℝ))) = Set.univ
structure aAF {n : ℕ}
    (pieces : Fin n → l5.{u})
    (C : l5.{u}) where
  region : Fin n → Set C.carrier
  aKS : ∀ i, IsOpen (region i)
  by2 : ∀ i, IsClosed (region i)
  identify : ∀ i, ak4 (pieces i) C Set.univ (region i)
  pairwise_disjoint : ∀ i j, i ≠ j → Disjoint (region i) (region j)
  cover : (⋃ i, region i) = Set.univ
def bhQ (A C : l5.{u}) : Prop :=
  ∃ B D : l5.{u},
    Nonempty (aAF ![B, D] A) ∧
      Nonempty (a66 B D C)
structure aAG {n : ℕ}
    (pieces : Fin n → l5.{u})
    (C : l5.{u}) where
  initial : l5.{u}
  disjoint_union : aAF pieces initial
  operations : Relation.ReflTransGen bhQ initial C
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure fM7 (F : kW.{u}) where
  bWV : ℝ
  ljU : bWV ∈ F.vO
  ljV : IsEmpty (F.slice bWV).carrier
  ljW : bWV ∈ F.lG
  jzF : ∀ t : ℝ, ∀ _ht : t ∈ F.vO,
    bWV ≤ t → IsEmpty (F.slice t).carrier
end PoincareMT
end
section
noncomputable section
open CategoryTheory HomologicalComplex
open Poincare.Topology
universe u
namespace PoincareMT.Topology.a41
variable {X Y : Type u} [Qc X] [Qc Y]
def ac6G (f : C(X, Y)) {A : Set X} {A' : Set Y}
    (hf : Set.MapsTo f A A') : cqf A ⟶ cqf A' where
  τ₁ := aju.map (TopCat.ofHom
    ((f.restrictPreimage A').comp (ContinuousMap.inclusion hf)))
  τ₂ := aju.map (TopCat.ofHom f)
  τ₃ := aqg f hf
  comm₁₂ := by
    change aju.map (TopCat.ofHom
        ((f.restrictPreimage A').comp (ContinuousMap.inclusion hf))) ≫
      ahU A' = ahU A ≫
        aju.map (TopCat.ofHom f)
    simp only [ahU, ← CategoryTheory.Functor.map_comp]
    rfl
  comm₂₃ := (bjA f hf).symm
theorem kwg
    (f : C(X, Y)) {A : Set X} {A' : Set Y} (hf : Set.MapsTo f A A') (n : Nat) :
    cxw A n ≫ homologyMap (aju.map (TopCat.ofHom
        ((f.restrictPreimage A').comp (ContinuousMap.inclusion hf)))) n =
      homologyMap (aqg f hf) (n + 1) ≫ cxw A' n :=
  HomologySequence.δ_naturality (ac6G f hf)
    (bRw A) (bRw A') (n + 1) n rfl
theorem ac6D
    (f : C(X, Y)) {A B : Set X} {A' B' : Set Y}
    (hBA : B ⊆ A) (g0M : B' ⊆ A')
    (hfA : Set.MapsTo f A A') (hfB : Set.MapsTo f B B') (n : Nat) :
    cNf A B hBA n ≫
      homologyMap (aqg
        ((f.restrictPreimage A').comp (ContinuousMap.inclusion hfA))
        (A := (Subtype.val : A → X) ⁻¹' B)
        (B := (Subtype.val : A' → Y) ⁻¹' B') (fun _ hx => hfB hx)) n =
      homologyMap (aqg f hfA) (n + 1) ≫
        cNf A' B' g0M n := by
  let fA := (f.restrictPreimage A').comp (ContinuousMap.inclusion hfA)
  let hAB : Set.MapsTo fA ((Subtype.val : A → X) ⁻¹' B)
      ((Subtype.val : A' → Y) ⁻¹' B') := fun _ hx => hfB hx
  have hπ : a9o ((Subtype.val : A → X) ⁻¹' B) n ≫
      homologyMap (aqg fA hAB) n =
      homologyMap (aju.map (TopCat.ofHom fA)) n ≫
        a9o ((Subtype.val : A' → Y) ⁻¹' B') n := by
    simpa only [homologyMap_comp] using
      congrArg (fun g => homologyMap g n) (bjA fA hAB)
  change cNf A B hBA n ≫ homologyMap (aqg fA hAB) n = _
  rw [nmX, nmX,
    Category.assoc, hπ, ← Category.assoc, kwg f hfA n,
    Category.assoc]
end PoincareMT.Topology.a41
end
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qo M] [Qy M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
  (C : nJ g)
omit [T2Space M] in
theorem dd5 :
    C.carrier ⊆ connectedComponent C.tZ.center := by
  apply C.aNT.subset_connectedComponent
  exact C.aEz
    (C.tZ.abQ C.tZ.aay)
theorem iAF {x : M} (hx : x ∈ C.core) :
    C.core = connectedComponentIn C.aa4ᶜ x := by
  have hc : C.core ⊆ C.aa4ᶜ :=
    Set.disjoint_left.mp C.edj
  apply Subset.antisymm
  · exact C.cKi.isPreconnected.subset_connectedComponentIn hx hc
  · have kO : Disjoint (connectedComponentIn C.aa4ᶜ x)
        C.aa4 := by
      exact disjoint_compl_left.mono_left (connectedComponentIn_subset _ _)
    rcases C.e6E isPreconnected_connectedComponentIn kO with
      h | h
    · exact h
    · exact False.elim (h (mem_connectedComponentIn (hc hx)) (C.aUF hx))
theorem rWn :
    IsConnected (C.vQᶜ ∩ C.tZ.carrier) := by
  have he : 0 < C.tZ.epsilon⁻¹ := inv_pos.mpr C.tZ.epsilon_pos
  have hdis x (hc : x ∈ C.vQᶜ) (hb : x ∈ C.tZ.lK) : False :=
    hc (C.boX (C.ar5.symm ▸ hb))
  rcases C.fZX with ⟨hn, hp⟩ | ⟨hp, hn⟩
  · have heq : C.vQᶜ ∩ C.tZ.carrier =
        C.tZ.region 0 C.tZ.epsilon⁻¹ := by
      apply Subset.antisymm
      · rintro x ⟨hc, hx⟩
        rcases C.tZ.c01 hx with
          (hneg | aaW) | hpos
        · exact (hc (C.aUF (hn hneg))).elim
        · exact (hdis x hc aaW).elim
        · exact hpos
      · intro x hx
        exact ⟨fun hc => Set.disjoint_left.mp C.byD hc (hp hx), hx.1⟩
    rw [heq]
    exact C.tZ.aXh (neg_nonpos.mpr he.le) le_rfl he
  · have heq : C.vQᶜ ∩ C.tZ.carrier =
        C.tZ.region (-C.tZ.epsilon⁻¹) 0 := by
      apply Subset.antisymm
      · rintro x ⟨hc, hx⟩
        rcases C.tZ.c01 hx with
          (hneg | aaW) | hpos
        · exact hneg
        · exact (hdis x hc aaW).elim
        · exact (hc (C.aUF (hp hpos))).elim
      · intro x hx
        exact ⟨fun hc => Set.disjoint_left.mp C.byD hc (hn hx), hx.1⟩
    rw [heq]
    exact C.tZ.aXh le_rfl he.le (neg_lt_zero.mpr he)
theorem iAG :
    IsConnected (connectedComponent C.tZ.center \ C.vQ) := by
  let : Qz M :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) M
  let V := connectedComponent C.tZ.center
  have hV : IsOpen V := isOpen_connectedComponent
  let : Qz V := hV.locallyConnectedSpace
  let : ConnectedSpace V := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let A : Set V := Subtype.val ⁻¹' C.vQᶜ
  let U : Set V := Subtype.val ⁻¹' C.tZ.carrier
  have hA : IsOpen A := C.eSu.isOpen_compl.preimage continuous_subtype_val
  have hU : IsOpen U := C.tZ.rO.preimage continuous_subtype_val
  have a5l : Subtype.val '' (A ∩ U) = C.vQᶜ ∩ C.tZ.carrier := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, C.tZ.bhJ hx.2⟩, hx, rfl⟩
  have hAU : IsConnected (A ∩ U) := by
    refine ⟨?_, ?_⟩
    · have hn := C.rWn.nonempty
      rw [← a5l] at hn
      exact hn.of_image
    · apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
      rw [a5l]
      exact C.rWn.isPreconnected
  have cW : frontier A ⊆ U := by
    intro x hx
    have hb : x.val ∈ C.aa4 := by
      rw [← C.aFw, ← frontier_compl]
      exact continuous_subtype_val.frontier_preimage_subset C.vQᶜ hx
    exact C.tZ.abQ (C.ar5 ▸ hb)
  have hne : A ≠ univ := by
    intro h
    obtain ⟨x, hx⟩ := C.aA1
    let y : V := ⟨x, C.dd5 (C.aWy hx)⟩
    have hy : y ∈ A := h ▸ mem_univ y
    exact hy (C.aUF hx)
  have hconn := Poincare.Topology.eSw hA hU hAU cW hne
  have ns8 : Subtype.val '' A = V \ C.vQ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · intro hx
      exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  rw [← ns8]
  exact hconn.image _ continuous_subtype_val.continuousOn
theorem adsa :
    C.core ∪ (connectedComponent C.tZ.center \ C.vQ) =
      connectedComponent C.tZ.center \ C.aa4 := by
  ext x
  rw [C.ggT]
  have hc : x ∈ C.core → x ∈ connectedComponent C.tZ.center :=
    fun hx => C.dd5 (C.aWy hx)
  have hk := C.aUF (a := x)
  simp only [mem_union, mem_sdiff]
  tauto
theorem l72 {x : M}
    (hx : x ∈ connectedComponent C.tZ.center \ C.vQ) :
    connectedComponent C.tZ.center \ C.vQ =
      connectedComponentIn C.aa4ᶜ x := by
  have ayC : connectedComponent C.tZ.center \ C.vQ ⊆
      C.aa4ᶜ := by
    intro y hy hb
    exact hy.2 (C.boX hb)
  apply Subset.antisymm
  · exact C.iAG.isPreconnected.subset_connectedComponentIn
      hx ayC
  · have xO : connectedComponentIn C.aa4ᶜ x ⊆
        connectedComponent C.tZ.center := by
      have hs := isPreconnected_connectedComponentIn.subset_connectedComponent
        (mem_connectedComponentIn (ayC hx))
      rwa [← connectedComponent_eq hx.1] at hs
    have kO : Disjoint (connectedComponentIn C.aa4ᶜ x)
        C.aa4 :=
      disjoint_compl_left.mono_left (connectedComponentIn_subset _ _)
    rcases C.e6E isPreconnected_connectedComponentIn kO with
      h | h
    · exact False.elim (hx.2 (C.aUF
        (h (mem_connectedComponentIn (ayC hx)))))
    · exact fun y hy => ⟨xO hy, h hy⟩
theorem rWo :
    frontier (connectedComponent C.tZ.center \ C.vQ) =
      C.aa4 := by
  let : Qz M :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) M
  apply Subset.antisymm
  · have hcc : IsClopen (connectedComponent C.tZ.center) :=
      ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    intro x hx
    rcases frontier_inter_subset (connectedComponent C.tZ.center) C.vQᶜ hx
      with h | h
    · exact (hcc.frontier_eq ▸ h.1).elim
    · simpa only [frontier_compl, C.aFw] using h.2
  · intro x hx
    refine ⟨?_, ?_⟩
    · apply closure_mono (show C.j9.carrier ⊆
          connectedComponent C.tZ.center \ C.vQ from ?_)
        (C.rWg hx)
      intro y hy
      exact ⟨C.dd5 (C.aoh hy),
        fun hk => Set.disjoint_left.mp C.byD hk hy⟩
    · exact fun hi => (interior_subset hi).2 (C.boX hx)
theorem ggU :
    C.vQ ∪ closure (connectedComponent C.tZ.center \ C.vQ) =
      connectedComponent C.tZ.center := by
  have hK := C.a3e.trans C.dd5
  apply Subset.antisymm
  · exact union_subset hK (closure_minimal sdiff_subset isClosed_connectedComponent)
  · intro x hx
    by_cases hk : x ∈ C.vQ
    · exact Or.inl hk
    · exact Or.inr (subset_closure ⟨hx, hk⟩)
end PoincareMT.nJ
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qo M] [Qy M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
  (C : nJ g)
  (e : Qq M (Qa ℝ (Fin 3)))
  (hs : e.source = C.carrier) (ht : e.target = univ)
include hs ht
omit hs ht
end PoincareMT.nJ
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {ε : ℝ}
namespace aaz
def fS8 (C : aaz g ε) : Prop :=
  ∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
    (C.b9 i).region (ε⁻¹ / 2) ε⁻¹ ⊆ (C.b9 (i + 1)).cO ''
      (univ ×ˢ Icc (-(3 / 4 : ℝ) * (C.b9 (i + 1)).epsilon⁻¹)
        ((3 / 4 : ℝ) * (C.b9 (i + 1)).epsilon⁻¹)) ∨
    (C.b9 (i + 1)).region (-ε⁻¹) (-ε⁻¹ / 2) ⊆ (C.b9 i).cO ''
      (univ ×ˢ Icc (-(3 / 4 : ℝ) * (C.b9 i).epsilon⁻¹)
        ((3 / 4 : ℝ) * (C.b9 i).epsilon⁻¹))
end aaz
namespace axp
open aaz
end axp
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.bhy
theorem ac8e
    {Q : Type u} [Qc Q]
    [Qd (Qa ℝ (Fin 3)) Q]
    (D : PoincareMT.bhy Q) :
    ∃ T : PoincareMT.gCq Q
        (inferInstance : Qc Q),
      T.sphere = D.sphere ∧
      T.gCr = D.ayh ∪ D.sphere ∧
      T.gCs = D.aGn ∪ D.sphere ∧
      T.cI9 = D.cI9 ∧
      T.dDd = D.dDd := by
  let V : Set PoincareMT.e8 := univ ×ˢ Ioo (-1 : ℝ) 1
  have hV : IsOpen V := isOpen_univ.prod isOpen_Ioo
  let c : V → Q := fun z => D.collar z.1
  have hloc : IsLocalHomeomorph c := by
    apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    have hval := hV.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    exact D.dSY.isLocalHomeomorphOn.comp
      hval.isLocalHomeomorphOn (fun z _ => z.2)
  have bbZ : Function.Injective c := by
    intro x y h
    exact Subtype.ext (D.dck x.2 y.2 h)
  have hce := (hloc.isOpenEmbedding_of_injective bbZ).isEmbedding
  let j : PoincareMT.aZ → V := fun q =>
    ⟨(q, 0), mem_prod.mpr ⟨mem_univ _, by constructor <;> norm_num⟩⟩
  let pr : V → PoincareMT.aZ := fun z => z.1.1
  have hj : Ql j :=
    (continuous_id.prodMk continuous_const).subtype_mk _
  have hpr : Ql pr := continuous_fst.comp continuous_subtype_val
  have hleft : Function.LeftInverse pr j := fun _ => rfl
  let sigma : PoincareMT.aZ → Q := fun q => D.collar (q, 0)
  have oO : Topology.IsEmbedding sigma :=
    hce.comp (hleft.isEmbedding hpr hj)
  have hrange : range sigma = D.sphere := by
    calc
      range sigma = D.collar '' (univ ×ˢ ({0} : Set ℝ)) := by
        ext x
        constructor
        · rintro ⟨q, hq⟩
          exact ⟨(q, 0), ⟨mem_univ _, mem_singleton 0⟩, hq⟩
        · rintro ⟨⟨q, s⟩, ⟨_, hs⟩, hx⟩
          have hs0 : s = 0 := hs
          subst s
          exact ⟨q, hx⟩
      _ = D.sphere := D.c1S
  let eS : D.sphere ≃ₜ PoincareMT.aZ :=
    (oO.toHomeomorph.trans (Homeomorph.setCongr hrange)).symm
  have hunion :
      (D.ayh ∪ D.sphere) ∪ (D.aGn ∪ D.sphere) = univ := by
    calc
      (D.ayh ∪ D.sphere) ∪ (D.aGn ∪ D.sphere) =
          D.ayh ∪ D.aGn ∪ D.sphere := by
        ext x
        simp only [mem_union]
        tauto
      _ = univ := D.cover
  have hinter :
      (D.ayh ∪ D.sphere) ∩ (D.aGn ∪ D.sphere) = D.sphere := by
    ext x
    constructor
    · rintro ⟨hx1 | hxS, hx2 | hxS⟩
      · exact False.elim (disjoint_left.mp D.disjoint hx1 hx2)
      · exact hxS
      · exact hxS
      · exact hxS
    · intro hxS
      exact ⟨Or.inr hxS, Or.inr hxS⟩
  have fO : (D.ayh ∪ D.sphere) \ D.sphere = D.ayh := by
    ext x
    constructor
    · intro hx
      exact hx.1.resolve_right hx.2
    · intro hx
      exact ⟨Or.inl hx, fun hxS => disjoint_left.mp D.bTw hxS (Or.inl hx)⟩
  have kJ : (D.aGn ∪ D.sphere) \ D.sphere = D.aGn := by
    ext x
    constructor
    · intro hx
      exact hx.1.resolve_right hx.2
    · intro hx
      exact ⟨Or.inl hx, fun hxS => disjoint_left.mp D.bTw hxS (Or.inr hx)⟩
  obtain ⟨e1, _, _⟩ :=
    PoincareMT.ata.rPf D.cJa
  obtain ⟨e2, _, _⟩ :=
    PoincareMT.ata.rPf D.fSg
  let T : PoincareMT.gCq Q
      (inferInstance : Qc Q) :=
    { sphere := D.sphere
      o9E := eS
      gCr := D.ayh ∪ D.sphere
      gCs := D.aGn ∪ D.sphere
      union_eq := hunion
      o9F := hinter
      cI9 := D.cI9
      dDd := D.dDd
      o9G := (Homeomorph.setCongr fO).trans e1
      o9H := (Homeomorph.setCongr kJ).trans e2 }
  exact ⟨T, rfl, rfl, rfl, rfl, rfl⟩
end PoincareMT.bhy
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ
namespace ata
variable {Q : Type u} [Qc Q]
  [Qd (Qa ℝ (Fin 3)) Q]
  {p : akp} {U : Set Q}
  (C : PoincareMT.ata Q p U)
theorem adeX
    (kappa : aZ × ℝ → Q) {a b t0 : ℝ}
    (ht0 : t0 ∈ Ioo a b)
    (hk : Qp kappa (univ ×ˢ Ioo a b))
    (hU : MapsTo kappa (univ ×ˢ Ioo a b) U)
    (L0 : aZ → vG) (hL0 : Ql L0)
    (i6C : ∀ q, L0 q ∈ aAL p)
    (i6D : ∀ q, C.cover (L0 q) = kappa (q, t0)) :
    ∃ L : aZ × ℝ → vG,
      (∀ q, L (q, t0) = L0 q) ∧
      MapsTo L (univ ×ˢ Ioo a b) (aAL p) ∧
      EqOn (C.cover ∘ L) kappa (univ ×ˢ Ioo a b) ∧
      Qp L (univ ×ˢ Ioo a b) := by
  classical
  let B := (univ ×ˢ Ioo a b : Set (aZ × ℝ))
  let R : unitInterval × B → aZ × ℝ :=
    fun w => (w.2.1.1, AffineMap.lineMap t0 w.2.1.2 w.1.1)
  have guI (w : unitInterval × B) : R w ∈ B := by
    refine ⟨mem_univ _, ?_⟩
    exact (convex_Ioo a b).lineMap_mem ht0 w.2.2.2 w.1.2
  have bFH : Ql R := by
    dsimp [R]
    simp only [AffineMap.lineMap_apply_ring]
    fun_prop
  let H : C(unitInterval × B, U) :=
    { toFun := fun w => ⟨kappa (R w), hU (guI w)⟩
      continuous_toFun := (hk.comp_continuous bFH guI).subtype_mk _ }
  let f : C(B, aAL p) :=
    { toFun := fun z => ⟨L0 z.1.1, i6C z.1.1⟩
      continuous_toFun :=
        (hL0.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _ }
  have hH0 (z : B) : H (0, z) = a0h C (f z) := by
    apply Subtype.ext
    simpa [H, R, f, a0h] using (i6D z.1.1).symm
  let cov := i6B C
  let lifted := cov.liftHomotopy H f hH0
  let d08 : C(B, aAL p) :=
    { toFun := fun z => lifted (1, z)
      continuous_toFun := lifted.continuous.comp (continuous_const.prodMk continuous_id) }
  have adeY (z : B) : C.cover (d08 z).1 = kappa z.1 := by
    have hz := congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts H f hH0) (1, z))
    simpa [d08, lifted, H, R, a0h] using hz
  have adeZ (q : aZ) :
      (d08 ⟨(q, t0), mem_univ q, ht0⟩).1 = L0 q := by
    let z : B := ⟨(q, t0), mem_univ q, ht0⟩
    have abf : Ql (fun t : unitInterval => lifted (t, z)) :=
      lifted.continuous.comp (continuous_id.prodMk continuous_const)
    have epB (t t' : unitInterval) :
        a0h C (lifted (t, z)) = a0h C (lifted (t', z)) := by
      have ht : a0h C (lifted (t, z)) = H (t, z) :=
        congrFun (cov.liftHomotopy_lifts H f hH0) (t, z)
      have ht' : a0h C (lifted (t', z)) = H (t', z) :=
        congrFun (cov.liftHomotopy_lifts H f hH0) (t', z)
      rw [ht, ht']
      apply Subtype.ext
      simp [H, R, z]
    have heq := cov.const_of_comp abf epB 1 0
    have hzero := cov.liftHomotopy_zero H f hH0 z
    exact congrArg Subtype.val (heq.trans hzero)
  let L : aZ × ℝ → vG :=
    fun z => if hz : z ∈ B then (d08 ⟨z, hz⟩).1 else L0 z.1
  have daM (z : B) : L z.1 = (d08 z).1 := by simp [L, z.2]
  have hcont : Qp L B := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : B.domRestrict L = fun z : B => (d08 z).1 := funext daM
    rw [heq]
    exact continuous_subtype_val.comp d08.continuous
  refine ⟨L, ?_, ?_, ?_, hcont⟩
  · intro q
    rw [daM ⟨(q, t0), mem_univ q, ht0⟩]
    exact adeZ q
  · intro z hz
    rw [daM ⟨z, hz⟩]
    exact (d08 ⟨z, hz⟩).2
  · intro z hz
    change C.cover (L z) = kappa z
    rw [daM ⟨z, hz⟩]
    exact adeY ⟨z, hz⟩
theorem rRT
    {kappa : aZ × ℝ → Q} {L : aZ × ℝ → vG}
    {a b : ℝ}
    (hloc : Qn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      kappa (univ ×ˢ Ioo a b))
    (hL : Qp L (univ ×ˢ Ioo a b))
    (hLD : MapsTo L (univ ×ˢ Ioo a b) (aAL p))
    (hcover : EqOn (C.cover ∘ L) kappa (univ ×ˢ Ioo a b)) :
    Qn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      L (univ ×ˢ Ioo a b) := by
  intro z
  have hnhds : (univ ×ˢ Ioo a b : Set (aZ × ℝ)) ∈ 𝓝 z.1 :=
    (isOpen_univ.prod isOpen_Ioo).mem_nhds z.2
  have hcomp := (hloc z).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hnhds hcover)
  exact hcomp.of_comp_left (C.aHq ⟨L z.1, hLD z.2⟩)
    ((hL z.1 z.2).continuousAt hnhds)
theorem ade0
    {kappa : aZ × ℝ → Q} {L : aZ × ℝ → vG}
    {a b : ℝ}
    (hloc : Qn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      kappa (univ ×ˢ Ioo a b))
    (hinj : InjOn kappa (univ ×ˢ Ioo a b))
    (hL : Qp L (univ ×ˢ Ioo a b))
    (hLD : MapsTo L (univ ×ˢ Ioo a b) (aAL p))
    (hcover : EqOn (C.cover ∘ L) kappa (univ ×ˢ Ioo a b)) :
    Qn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      L (univ ×ˢ Ioo a b) ∧
    InjOn L (univ ×ˢ Ioo a b) ∧
    MapsTo (fun z => -L z) (univ ×ˢ Ioo a b) (aAL p) ∧
    EqOn (fun z => C.cover (-L z)) kappa (univ ×ˢ Ioo a b) ∧
    Qn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (fun z => -L z) (univ ×ˢ Ioo a b) ∧
    InjOn (fun z => -L z) (univ ×ˢ Ioo a b) ∧
    Disjoint (L '' (univ ×ˢ Ioo a b)) ((fun z => -L z) '' (univ ×ˢ Ioo a b)) ∧
    aAL p ∩ C.cover ⁻¹' (kappa '' (univ ×ˢ Ioo a b)) =
      L '' (univ ×ˢ Ioo a b) ∪ (fun z => -L z) '' (univ ×ˢ Ioo a b) := by
  have bS7 : MapsTo (fun z => -L z) (univ ×ˢ Ioo a b)
      (aAL p) := by
    intro z hz
    exact (dKR p (L z)).mpr (hLD hz)
  have g1e : EqOn (fun z => C.cover (-L z)) kappa (univ ×ˢ Ioo a b) := by
    intro z hz
    exact (d07 C (hLD hz)).trans (hcover hz)
  have c3W : InjOn L (univ ×ˢ Ioo a b) := by
    intro z hz w hw heq
    apply hinj hz hw
    exact (hcover hz).symm.trans ((congrArg C.cover heq).trans (hcover hw))
  have ade1 : InjOn (fun z => -L z) (univ ×ˢ Ioo a b) := by
    intro z hz w hw heq
    apply hinj hz hw
    exact (g1e hz).symm.trans ((congrArg C.cover heq).trans (g1e hw))
  refine ⟨rRT C hloc hL hLD hcover,
    c3W, bS7, g1e,
    rRT C hloc
      (continuous_neg.comp_continuousOn hL) bS7 g1e, ade1, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, heq⟩
    have hzw : z = w := hinj hz hw
      ((hcover hz).symm.trans ((congrArg C.cover heq.symm).trans (g1e hw)))
    subst w
    exact ne_neg_of_mem_unit_sphere ℝ (L z) heq.symm
  · apply Subset.antisymm
    · rintro x ⟨hx, z, hz, heq⟩
      have hcov : C.cover x = C.cover (L z) := heq.symm.trans (hcover hz).symm
      rcases (C.fibers x (L z) hx (hLD hz)).mp hcov with h | h
      · exact Or.inl ⟨z, hz, h.symm⟩
      · exact Or.inr ⟨z, hz, h.symm⟩
    · rintro x (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨hLD hz, z, hz, (hcover hz).symm⟩
      · exact ⟨bS7 hz, z, hz, (g1e hz).symm⟩
theorem ade2
    (kappa : aZ × ℝ → Q) {a b t0 : ℝ}
    (ht0 : t0 ∈ Ioo a b)
    (hloc : Qn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      kappa (univ ×ˢ Ioo a b))
    (hinj : InjOn kappa (univ ×ˢ Ioo a b))
    (hU : MapsTo kappa (univ ×ˢ Ioo a b) U)
    (L0 : aZ → vG) (hL0 : Ql L0)
    (i6C : ∀ q, L0 q ∈ aAL p)
    (i6D : ∀ q, C.cover (L0 q) = kappa (q, t0)) :
    ∃ L : aZ × ℝ → vG,
      (∀ q, L (q, t0) = L0 q) ∧
      MapsTo L (univ ×ˢ Ioo a b) (aAL p) ∧
      EqOn (C.cover ∘ L) kappa (univ ×ˢ Ioo a b) ∧
      Qn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ L (univ ×ˢ Ioo a b) ∧
      InjOn L (univ ×ˢ Ioo a b) ∧
      MapsTo (fun z => -L z) (univ ×ˢ Ioo a b) (aAL p) ∧
      EqOn (fun z => C.cover (-L z)) kappa (univ ×ˢ Ioo a b) ∧
      Qn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        (fun z => -L z) (univ ×ˢ Ioo a b) ∧
      InjOn (fun z => -L z) (univ ×ˢ Ioo a b) ∧
      Disjoint (L '' (univ ×ˢ Ioo a b)) ((fun z => -L z) '' (univ ×ˢ Ioo a b)) ∧
      aAL p ∩ C.cover ⁻¹' (kappa '' (univ ×ˢ Ioo a b)) =
        L '' (univ ×ˢ Ioo a b) ∪ (fun z => -L z) '' (univ ×ˢ Ioo a b) := by
  obtain ⟨L, sO, hLD, hcover, hcont⟩ :=
    adeX C kappa ht0 hloc.contMDiffOn.continuousOn
      hU L0 hL0 i6C i6D
  exact ⟨L, sO, hLD, hcover,
    ade0 C hloc hinj hcont hLD hcover⟩
theorem rRU
    (kappa : aZ × ℝ → Q) {a b t0 : ℝ}
    (ht0 : t0 ∈ Ioo a b)
    (hloc : Qn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      kappa (univ ×ˢ Ioo a b))
    (hinj : InjOn kappa (univ ×ˢ Ioo a b))
    (hU : MapsTo kappa (univ ×ˢ Ioo a b) U)
    (q0 : aZ) (x0 : vG)
    (hx0 : x0 ∈ aAL p)
    (hbase : C.cover x0 = kappa (q0, t0)) :
    ∃ L : aZ × ℝ → vG,
      L (q0, t0) = x0 ∧
      MapsTo L (univ ×ˢ Ioo a b) (aAL p) ∧
      EqOn (C.cover ∘ L) kappa (univ ×ˢ Ioo a b) ∧
      Qn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ L (univ ×ˢ Ioo a b) ∧
      InjOn L (univ ×ˢ Ioo a b) ∧
      MapsTo (fun z => -L z) (univ ×ˢ Ioo a b) (aAL p) ∧
      EqOn (fun z => C.cover (-L z)) kappa (univ ×ˢ Ioo a b) ∧
      Qn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        (fun z => -L z) (univ ×ˢ Ioo a b) ∧
      InjOn (fun z => -L z) (univ ×ˢ Ioo a b) ∧
      Disjoint (L '' (univ ×ˢ Ioo a b)) ((fun z => -L z) '' (univ ×ˢ Ioo a b)) ∧
      aAL p ∩ C.cover ⁻¹' (kappa '' (univ ×ˢ Ioo a b)) =
        L '' (univ ×ˢ Ioo a b) ∪ (fun z => -L z) '' (univ ×ˢ Ioo a b) := by
  have hsmooth : Qh (𝓡 2) (𝓡 3) ∞ (fun q => kappa (q, t0)) :=
    hloc.contMDiffOn.comp_contMDiff (contMDiff_id.prodMk contMDiff_const)
      (fun q => ⟨mem_univ q, ht0⟩)
  have ade3 : Function.Injective (fun q : aZ => kappa (q, t0)) := by
    intro q r hqr
    exact congrArg Prod.fst (hinj ⟨mem_univ q, ht0⟩ ⟨mem_univ r, ht0⟩ hqr)
  have ade4 : range (fun q : aZ => kappa (q, t0)) ⊆ U := by
    rintro _ ⟨q, rfl⟩
    exact hU ⟨mem_univ q, ht0⟩
  obtain ⟨L0, ade5, i6C, i6D, ade6, _⟩ :=
    adeN C (fun q => kappa (q, t0))
      hsmooth ade3 ade4 q0 x0 hx0 hbase
  obtain ⟨L, sO, hrest⟩ := ade2
    C kappa ht0 hloc hinj hU L0 ade6.continuous i6C i6D
  exact ⟨L, (sO q0).trans ade5, hrest⟩
end ata
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set Function
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qk E] [Qw ℝ E]
theorem rUa
    {n : ℕ} (p : Polygon E (n + 2)) (P : E → ℝ) (m : Fin (n + 2) → ℝ)
    (hm : StrictMono m)
    (hv : ∀ k, P (p k) = m k)
    (hmono : ∀ i : Fin (n + 1),
      StrictMonoOn (fun t : ℝ => P (p.edgePath ℝ i.castSucc t))
        (Icc (0 : ℝ) 1))
    (himage : ∀ i : Fin (n + 1),
      (fun t : ℝ => P (p.edgePath ℝ i.castSucc t)) '' Icc (0 : ℝ) 1 =
        Icc (m i.castSucc) (m i.succ)) :
    aq8 p ∧
      BijOn P (aul p) (Icc (m 0) (m (Fin.last (n + 1)))) := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  have hmem : ∀ i : Fin (n + 1), ∀ t ∈ Icc (0 : ℝ) 1,
      P (p.edgePath ℝ i.castSucc t) ∈ Icc (m i.castSucc) (m i.succ) := by
    intro i t ht
    rw [← himage i]
    exact mem_image_of_mem _ ht
  have rP : ∀ i : Fin (n + 1),
      P (p.edgePath ℝ i.castSucc 0) = m i.castSucc ∧
      P (p.edgePath ℝ i.castSucc 1) = m i.succ := by
    intro i
    have hab : m i.castSucc ≤ m i.succ := hm.monotone (by
      change i.val ≤ i.val + 1
      omega)
    have hl : m i.castSucc ∈
        (fun t : ℝ => P (p.edgePath ℝ i.castSucc t)) '' Icc (0 : ℝ) 1 := by
      rw [himage i]
      exact ⟨le_rfl, hab⟩
    have hr : m i.succ ∈
        (fun t : ℝ => P (p.edgePath ℝ i.castSucc t)) '' Icc (0 : ℝ) 1 := by
      rw [himage i]
      exact ⟨hab, le_rfl⟩
    obtain ⟨t, ht, hlt⟩ := hl
    obtain ⟨u, hu, hut⟩ := hr
    constructor
    · exact le_antisymm (hlt ▸ (hmono i).monotoneOn h0 ht ht.1)
        (hmem i 0 h0).1
    · exact le_antisymm (hmem i 1 h1).2
        (hut ▸ (hmono i).monotoneOn hu h1 hu.2)
  have j6 : ∀ i : Fin (n + 1), ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 →
      (P (p.edgePath ℝ i.castSucc t) = m i.castSucc ∨
        P (p.edgePath ℝ i.castSucc t) = m i.succ) →
      (t = 0 ∧ p.edgePath ℝ i.castSucc t = p i.castSucc) ∨
        (t = 1 ∧ p.edgePath ℝ i.castSucc t = p i.succ) := by
    intro i t ht he
    rcases he with he | he
    · have ht0 : t = 0 := (hmono i).injOn ht h0
        (he.trans (rP i).1.symm)
      left
      subst t
      exact ⟨rfl, by simp [Polygon.edgePath]⟩
    · have ht1 : t = 1 := (hmono i).injOn ht h1
        (he.trans (rP i).2.symm)
      right
      subst t
      exact ⟨rfl, by simp [Polygon.edgePath]⟩
  have aeu : Function.Injective p := by
    intro i j hij
    apply hm.injective
    exact (hv i).symm.trans ((congrArg P hij).trans (hv j))
  have alR : ∀ i : Fin (n + 1), ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 →
      ∀ j : Fin (n + 1), ∀ u : ℝ, u ∈ Icc (0 : ℝ) 1 →
      P (p.edgePath ℝ i.castSucc t) = P (p.edgePath ℝ j.castSucc u) →
      (i = j ∧ t = u) ∨
        ((t = 0 ∨ t = 1) ∧ (u = 0 ∨ u = 1) ∧
          p.edgePath ℝ i.castSucc t = p.edgePath ℝ j.castSucc u) := by
    intro i t ht j u hu hp
    by_cases hij : i = j
    · subst j
      exact Or.inl ⟨rfl, (hmono i).injOn ht hu hp⟩
    · have hi := hmem i t ht
      have hj := hmem j u hu
      obtain ⟨iIf, gOl⟩ := qsf hm hij hi
        (hp ▸ hj)
      obtain ⟨ht0, hxt⟩ | ⟨ht1, hxt⟩ := j6 i t ht iIf
      · rcases j6 j u hu (by simpa only [hp] using gOl) with ⟨hu0, hyu⟩ | ⟨hu1, hyu⟩
        · have hidx : i.castSucc = j.castSucc := by
            apply hm.injective
            calc
              m i.castSucc = P (p i.castSucc) := (hv i.castSucc).symm
              _ = P (p.edgePath ℝ i.castSucc t) := congrArg P hxt.symm
              _ = P (p.edgePath ℝ j.castSucc u) := hp
              _ = P (p j.castSucc) := congrArg P hyu
              _ = m j.castSucc := hv j.castSucc
          exact Or.inr ⟨Or.inl ht0, Or.inl hu0, by
            calc
              p.edgePath ℝ i.castSucc t = p i.castSucc := hxt
              _ = p j.castSucc := congrArg p hidx
              _ = p.edgePath ℝ j.castSucc u := hyu.symm⟩
        · have hidx : i.castSucc = j.succ := by
            apply hm.injective
            calc
              m i.castSucc = P (p i.castSucc) := (hv i.castSucc).symm
              _ = P (p.edgePath ℝ i.castSucc t) := congrArg P hxt.symm
              _ = P (p.edgePath ℝ j.castSucc u) := hp
              _ = P (p j.succ) := congrArg P hyu
              _ = m j.succ := hv j.succ
          exact Or.inr ⟨Or.inl ht0, Or.inr hu1, by
            calc
              p.edgePath ℝ i.castSucc t = p i.castSucc := hxt
              _ = p j.succ := congrArg p hidx
              _ = p.edgePath ℝ j.castSucc u := hyu.symm⟩
      · rcases j6 j u hu (by simpa only [hp] using gOl) with ⟨hu0, hyu⟩ | ⟨hu1, hyu⟩
        · have hidx : i.succ = j.castSucc := by
            apply hm.injective
            calc
              m i.succ = P (p i.succ) := (hv i.succ).symm
              _ = P (p.edgePath ℝ i.castSucc t) := congrArg P hxt.symm
              _ = P (p.edgePath ℝ j.castSucc u) := hp
              _ = P (p j.castSucc) := congrArg P hyu
              _ = m j.castSucc := hv j.castSucc
          exact Or.inr ⟨Or.inr ht1, Or.inl hu0, by
            calc
              p.edgePath ℝ i.castSucc t = p i.succ := hxt
              _ = p j.castSucc := congrArg p hidx
              _ = p.edgePath ℝ j.castSucc u := hyu.symm⟩
        · have hidx : i.succ = j.succ := by
            apply hm.injective
            calc
              m i.succ = P (p i.succ) := (hv i.succ).symm
              _ = P (p.edgePath ℝ i.castSucc t) := congrArg P hxt.symm
              _ = P (p.edgePath ℝ j.castSucc u) := hp
              _ = P (p j.succ) := congrArg P hyu
              _ = m j.succ := hv j.succ
          exact Or.inr ⟨Or.inr ht1, Or.inr hu1, by
            calc
              p.edgePath ℝ i.castSucc t = p i.succ := hxt
              _ = p j.succ := congrArg p hidx
              _ = p.edgePath ℝ j.castSucc u := hyu.symm⟩
  have adkt : ∀ i j : Fin (n + 1), i ≠ j →
      p.edgeSet ℝ i.castSucc ∩ p.edgeSet ℝ j.castSucc ⊆
        {p i.castSucc, p i.succ} ∩ {p j.castSucc, p j.succ} := by
    intro i j hij x hx
    obtain ⟨t, ht, hxt⟩ := hx.1
    obtain ⟨u, hu, hxu⟩ := hx.2
    have hp : P (p.edgePath ℝ i.castSucc t) =
        P (p.edgePath ℝ j.castSucc u) := congrArg P (hxt.trans hxu.symm)
    rcases alR i t ht j u hu hp with ⟨hij', _⟩ | ⟨hte, hue, heq⟩
    · exact (hij hij').elim
    · constructor
      · rcases hte with ht0 | ht1
        · change x = p i.castSucc ∨ x = p i.succ
          exact Or.inl (by
            calc
              x = p.edgePath ℝ i.castSucc t := hxt.symm
              _ = p.edgePath ℝ i.castSucc 0 := by rw [ht0]
              _ = p i.castSucc := by simp [Polygon.edgePath])
        · change x = p i.castSucc ∨ x = p i.succ
          exact Or.inr (by
            calc
              x = p.edgePath ℝ i.castSucc t := hxt.symm
              _ = p.edgePath ℝ i.castSucc 1 := by rw [ht1]
              _ = p i.succ := by simp [Polygon.edgePath])
      · rcases hue with hu0 | hu1
        · change x = p j.castSucc ∨ x = p j.succ
          exact Or.inl (by
            calc
              x = p.edgePath ℝ j.castSucc u := hxu.symm
              _ = p.edgePath ℝ j.castSucc 0 := by rw [hu0]
              _ = p j.castSucc := by simp [Polygon.edgePath])
        · change x = p j.castSucc ∨ x = p j.succ
          exact Or.inr (by
            calc
              x = p.edgePath ℝ j.castSucc u := hxu.symm
              _ = p.edgePath ℝ j.castSucc 1 := by rw [hu1]
              _ = p j.succ := by simp [Polygon.edgePath])
  have hmaps : MapsTo P (aul p)
      (Icc (m 0) (m (Fin.last (n + 1)))) := by
    intro x hx
    change x ∈ ⋃ i : Fin (n + 1), p.edgeSet ℝ i.castSucc at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨t, ht, rfl⟩ := hi
    have hleft : m 0 ≤ m i.castSucc := hm.monotone (Fin.zero_le _)
    have hright : m i.succ ≤ m (Fin.last (n + 1)) := hm.monotone (Fin.le_last _)
    exact ⟨hleft.trans (hmem i t ht).1, (hmem i t ht).2.trans hright⟩
  have hinj : InjOn P (aul p) := by
    intro x hx y hy hxy
    change x ∈ ⋃ i : Fin (n + 1), p.edgeSet ℝ i.castSucc at hx
    change y ∈ ⋃ i : Fin (n + 1), p.edgeSet ℝ i.castSucc at hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    obtain ⟨t, ht, rfl⟩ := hi
    obtain ⟨u, hu, rfl⟩ := hj
    rcases alR i t ht j u hu hxy with ⟨hij, htu⟩ | ⟨_, _, heq⟩
    · subst j
      simp [htu]
    · exact heq
  have hsurj : SurjOn P (aul p)
      (Icc (m 0) (m (Fin.last (n + 1)))) := by
    intro x hx
    obtain ⟨i, hi⟩ := msd (n := n + 1)
      (by omega : 0 < n + 1) m hx
    have hxi : x ∈
        (fun t : ℝ => P (p.edgePath ℝ i.castSucc t)) '' Icc (0 : ℝ) 1 := by
      rw [himage i]
      exact hi
    obtain ⟨t, ht, htx⟩ := hxi
    refine ⟨p.edgePath ℝ i.castSucc t,
      b30 p i ⟨t, ht, rfl⟩, ?_⟩
    exact htx
  refine ⟨⟨aeu, adkt⟩, hmaps, hinj, hsurj⟩
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qk E] [Qw ℝ E]
theorem aq8.adnV {k : ℕ}
    {q : Polygon E (k + 2)} (hq : aq8 q)
    (lZ : Disjoint (openSegment ℝ (q (Fin.last (k + 1))) (q 0))
      (aul q)) :
    3 ≤ k + 2 ∧ amq q ∧
      q.boundary ℝ = aul q ∪
        segment ℝ (q (Fin.last (k + 1))) (q 0) := by
  have hlast : q.edgeSet ℝ (Fin.last (k + 1)) =
      segment ℝ (q (Fin.last (k + 1))) (q 0) := by
    rw [aRu, finRotate_last]
  have hnext (i : Fin (k + 1)) : finRotate (k + 2) i.castSucc = i.succ :=
    finRotate_of_lt i.isLt
  have fq : q.boundary ℝ = aul q ∪
      segment ℝ (q (Fin.last (k + 1))) (q 0) := by
    apply subset_antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := (cK0 q x).mp hx
      revert hi
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro hi
        exact Or.inr (hlast ▸ hi)
      · intro hi
        exact Or.inl (b30 q j hi)
    · rintro x (hx | hx)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact bGN q i.castSucc hi
      · exact bGN q (Fin.last (k + 1)) (hlast.symm ▸ hx)
  have aGy : 3 ≤ k + 2 := by
    by_contra h
    have hk : k = 0 := by omega
    subst k
    have hmid := midpoint_mem_openSegment (𝕜 := ℝ) (q (Fin.last 1)) (q 0)
    apply Set.disjoint_left.mp lZ hmid
    apply b30 q (0 : Fin 1)
    rw [aCK, segment_symm]
    exact openSegment_subset_segment ℝ _ _ hmid
  have aIE (i : Fin (k + 1)) :
      q.edgeSet ℝ (Fin.last (k + 1)) ∩ q.edgeSet ℝ i.castSucc ⊆
        {q (Fin.last (k + 1)), q 0} ∩ {q i.castSucc, q i.succ} := by
    rintro x ⟨fth, hxi⟩
    rw [hlast, ← insert_endpoints_openSegment] at fth
    rcases fth with rfl | rfl | hopen
    · refine ⟨Or.inl rfl, ?_⟩
      rcases (hq.aVV (Fin.last (k + 1)) i).mp hxi with hi | hi
      · exact Or.inl (congrArg q hi)
      · exact Or.inr (congrArg q hi)
    · refine ⟨Or.inr rfl, ?_⟩
      rcases (hq.aVV 0 i).mp hxi with hi | hi
      · exact Or.inl (congrArg q hi)
      · exact Or.inr (congrArg q hi)
    · exact (Set.disjoint_left.mp lZ hopen (b30 q i hxi)).elim
  have bFs : amq q := by
    refine ⟨aGy, hq.aTP, ?_⟩
    intro i j
    refine Fin.lastCases ?_ (fun a => ?_) i
    · refine Fin.lastCases ?_ (fun b => ?_) j
      · intro hne
        exact (hne rfl).elim
      · intro _
        simpa only [finRotate_last, hnext] using aIE b
    · refine Fin.lastCases ?_ (fun b => ?_) j
      · intro _ x hx
        have hh := aIE a ⟨hx.2, hx.1⟩
        simpa only [finRotate_last, hnext, mem_inter_iff] using And.intro hh.2 hh.1
      · intro hne
        simpa only [hnext] using hq.bt3 a b
          (fun hab => hne (congrArg (fun x : Fin (k + 1) => x.castSucc) hab))
  exact ⟨aGy, bFs, fq⟩
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qk E] [Qw ℝ E]
theorem bsb {m : ℕ} [NeZero m]
    (p : Polygon E m) (i : Fin m) :
    anj p (i.val : ℝ) = p i := by
  have ht : (i.val : ℝ) ∈ Icc ((i.val : ℤ) : ℝ) (((i.val : ℤ) : ℝ) + 1) := by
    simp only [Int.cast_natCast, mem_Icc]
    exact ⟨le_rfl, by linarith⟩
  rw [drT p (i.val : ℤ) ht, cKO]
  simp only [Int.cast_natCast, sub_self, Polygon.edgePath, AffineMap.lineMap_apply_zero]
private theorem nsy {n : ℕ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (n + 1 : ℕ)) :
    ∃ i : Fin (n + 1), t ∈ Icc (i.val : ℝ) ((i.val : ℝ) + 1) := by
  by_cases heq : t = (n + 1 : ℕ)
  · refine ⟨Fin.last n, ?_⟩
    rw [heq]
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one, mem_Icc]
    exact ⟨by linarith, le_rfl⟩
  · let j : ℤ := ⌊t⌋
    have hj0 : 0 ≤ j := Int.floor_nonneg.mpr ht.1
    have hjn : j < (n + 1 : ℕ) := by
      exact_mod_cast (Int.floor_le t).trans_lt (lt_of_le_of_ne ht.2 heq)
    let i : Fin (n + 1) := ⟨j.toNat, (Int.toNat_lt hj0).mpr hjn⟩
    have hval : (i.val : ℝ) = (j : ℝ) := by
      dsimp only [i]
      exact_mod_cast Int.toNat_of_nonneg hj0
    refine ⟨i, ?_⟩
    rw [hval]
    exact ⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩
private theorem kyf {n : ℕ} (p : Polygon E (n + 2))
    (i : Fin (n + 1)) {t : ℝ} (ht : t ∈ Icc (i.val : ℝ) ((i.val : ℝ) + 1)) :
    anj p t = p.edgePath ℝ i.castSucc (t - i.val) := by
  have hi : aFV (n + 2) (i.val : ℤ) = i.castSucc :=
    cKO i.castSucc
  simpa only [hi, Int.cast_natCast] using
    drT p (i.val : ℤ) (by simpa only [Int.cast_natCast] using ht)
theorem ggM {n : ℕ} (p : Polygon E (n + 2)) :
    anj p '' Icc (0 : ℝ) (n + 1 : ℕ) = aul p := by
  apply subset_antisymm
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨i, hi⟩ := nsy ht
    apply b30 p i
    refine ⟨t - i.val, ⟨by linarith [hi.1], by linarith [hi.2]⟩, ?_⟩
    exact (kyf p i hi).symm
  · intro x hx
    obtain ⟨i, θ, hθ, rfl⟩ := mem_iUnion.mp hx
    have ht : (i.val : ℝ) + θ ∈ Icc (0 : ℝ) (n + 1 : ℕ) := by
      have hi : (i.val : ℝ) + 1 ≤ (n + 1 : ℕ) := by exact_mod_cast i.isLt
      constructor
      · exact add_nonneg (Nat.cast_nonneg _) hθ.1
      · linarith [hθ.2]
    refine ⟨(i.val : ℝ) + θ, ht, ?_⟩
    rw [kyf p i (by constructor <;> linarith [hθ.1, hθ.2])]
    congr 1
    ring
theorem aq8.dGH {n : ℕ}
    {p : Polygon E (n + 2)} (hp : aq8 p) :
    InjOn (anj p) (Icc (0 : ℝ) (n + 1 : ℕ)) := by
  intro s hs t ht heq
  obtain ⟨i, hi⟩ := nsy hs
  obtain ⟨j, hj⟩ := nsy ht
  rw [kyf p i hi, kyf p j hj] at heq
  by_cases hij : i = j
  · subst j
    have hab := hp.eYI i heq
    linarith
  · have rP := hp.bt3 i j hij
      ⟨⟨s - i.val, ⟨by linarith [hi.1], by linarith [hi.2]⟩, rfl⟩,
        ⟨t - j.val, ⟨by linarith [hj.1], by linarith [hj.2]⟩, heq.symm⟩⟩
    have ao4 (l : Fin (n + 1)) (u : ℝ) (v : E)
        (hu : p.edgePath ℝ l.castSucc (u - l.val) = v)
        (hv : v ∈ ({p l.castSucc, p l.succ} : Set E)) :
        ∃ k : Fin (n + 2), v = p k ∧ u = (k.val : ℝ) := by
      have hnext : finRotate (n + 2) l.castSucc = l.succ := finRotate_of_lt l.isLt
      rcases hv with hv | hv
      · have u7 : u - l.val = 0 := hp.eYI l (by
          simpa only [Polygon.edgePath, AffineMap.lineMap_apply_zero] using hu.trans hv)
        exact ⟨l.castSucc, hv, by simpa only [Fin.val_castSucc] using sub_eq_zero.mp u7⟩
      · have u7 : u - l.val = 1 := hp.eYI l (by
          simpa only [Polygon.edgePath, AffineMap.lineMap_apply_one, hnext] using hu.trans hv)
        refine ⟨l.succ, hv, ?_⟩
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
        linarith
    obtain ⟨a, ha, hsa⟩ := ao4 i s _ rfl rP.1
    obtain ⟨b, hb, htb⟩ := ao4 j t _ heq.symm rP.2
    have hab := hp.aTP (ha.symm.trans hb)
    rw [hsa, htb, hab]
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qk E] [Qw ℝ E] {n m : ℕ}
  {p : Polygon E n} {q : Polygon E (m + 2)}
private theorem adoQ (hp : amq p) (a b : Fin n)
    (hab : b ≠ a) (fO : q 0 = p a) (hlast : q (Fin.last (m + 1)) = p b)
    (kO : Disjoint (aul q \ {p a, p b}) (p.boundary ℝ)) :
    3 ≤ atr a b + (m + 1) := by
  have hpos : 0 < atr a b := by
    by_contra h
    have hz : atr a b = 0 := by omega
    have hh := cUs a b
    rw [hz] at hh
    exact hab hh.symm
  by_contra h
  have hd : atr a b = 1 := by omega
  have hm : m = 0 := by omega
  subst m
  have alH : finRotate n a = b := by
    simpa only [hd, Function.iterate_one] using cUs a b
  have u6 : q.edgeSet ℝ (0 : Fin 2) = p.edgeSet ℝ a := by
    change q.edgeSet ℝ (0 : Fin 1).castSucc = p.edgeSet ℝ a
    rw [aCK q (0 : Fin 1), aRu, alH]
    change segment ℝ (q 0) (q (Fin.last 1)) = segment ℝ (p a) (p b)
    rw [fO, hlast]
  let x := p.edgePath ℝ a (1 / 2 : ℝ)
  have hx : x ∈ p.edgeSet ℝ a := ⟨1 / 2, by constructor <;> norm_num, rfl⟩
  have hxa : x ≠ p a := by
    intro hh
    have he : (1 / 2 : ℝ) = 0 := hp.eYI a (by
      simpa only [x, Polygon.edgePath, AffineMap.lineMap_apply_zero] using hh)
    norm_num at he
  have hxb : x ≠ p b := by
    intro hh
    have he : (1 / 2 : ℝ) = 1 := hp.eYI a (by
      simpa only [x, Polygon.edgePath, AffineMap.lineMap_apply_one, alH] using hh)
    norm_num at he
  exact Set.disjoint_left.mp kO
    ⟨b30 q (0 : Fin 1) (u6.symm ▸ hx),
      fun he => he.elim hxa hxb⟩ (bGN p a hx)
theorem amq.exists_polygon_of_boundary_path_and_crosscut
    (hp : amq p) (hq : aq8 q) (a b : Fin n) (hab : b ≠ a)
    (fO : q 0 = p a) (hlast : q (Fin.last (m + 1)) = p b)
    (kO : Disjoint (aul q \ {p a, p b}) (p.boundary ℝ)) :
    ∃ r : Polygon E (atr a b + (m + 1)), amq r ∧
      r.boundary ℝ = cNj p a b ∪ aul q := by
  classical
  let d := atr a b
  let N := d + (m + 1)
  have hd : d < n := cK1 a b
  have hN : 3 ≤ N := adoQ hp a b hab fO hlast kO
  let r : Polygon E N := ⟨fun i => if hi : i.val ≤ d then
    p (aN4 a d ⟨i.val, by omega⟩)
    else q ⟨N - i.val, by dsimp [N]; omega⟩⟩
  have hf (i : Fin N) (hi : i.val ≤ d) :
      r i = p (aN4 a d ⟨i.val, by omega⟩) := by
    change (if hi : i.val ≤ d then _ else _) = _
    rw [dif_pos hi]
  have hb (i : Fin N) (hi : d ≤ i.val) :
      r i = q ⟨N - i.val, by dsimp [N]; omega⟩ := by
    by_cases he : i.val = d
    · rw [hf i (by omega)]
      have hi' : (⟨i.val, by omega⟩ : Fin (d + 1)) = Fin.last d := Fin.ext he
      rw [hi', f3w]
      change p ((finRotate n)^[atr a b] a) = _
      rw [cUs, ← hlast]
      congr 1
      apply Fin.ext
      dsimp [N]
      omega
    · change (if hi : i.val ≤ d then _ else _) = _
      rw [dif_neg (by omega)]
  have hzero : r ⟨0, by omega⟩ = q 0 := by
    rw [hf _ (by simp)]
    exact fO.symm
  have cW (i : Fin N) (hi : i.val < d) :
      r i = p (aN4 a d (⟨i.val, hi⟩ : Fin d).castSucc) ∧
      r (finRotate N i) = p (aN4 a d (⟨i.val, hi⟩ : Fin d).succ) := by
    constructor
    · exact hf i hi.le
    · have hiN : i.val < d + m := by omega
      have alH : finRotate N i = ⟨i.val + 1, by dsimp [N]; omega⟩ :=
        finRotate_of_lt                          hiN
      rw [alH, hf _ (by dsimp; omega)]
      rfl
  have wL (i : Fin N) (hi : d ≤ i.val) :
      r i = q (⟨N - i.val - 1, by dsimp [N]; omega⟩ : Fin (m + 1)).succ ∧
      r (finRotate N i) =
        q (⟨N - i.val - 1, by dsimp [N]; omega⟩ : Fin (m + 1)).castSucc := by
    constructor
    · rw [hb i hi]
      congr 1
      apply Fin.ext
      dsimp
      omega
    · by_cases hiN : i.val < d + m
      · have alH : finRotate N i = ⟨i.val + 1, by dsimp [N]; omega⟩ :=
          finRotate_of_lt                          hiN
        rw [alH, hb _ (by dsimp; omega)]
        congr 1
      · have he : i = Fin.last (d + m) := by apply Fin.ext; dsimp [N] at *; omega
        have hz : finRotate N i = ⟨0, by omega⟩ :=
          (congrArg                       (finRotate N) he).trans finRotate_last
        rw [hz, hzero]
        congr 1
        apply Fin.ext
        dsimp [N] at *
        omega
  have i7p (i : Fin N) (hi : i.val < d) :
      r.edgeSet ℝ i = p.edgeSet ℝ (aN4 a d (⟨i.val, hi⟩ : Fin d).castSucc) := by
    rw [aRu, aRu,
      (cW i hi).1, (cW i hi).2, ez6]
  have f3o (i : Fin N) (hi : d ≤ i.val) :
      r.edgeSet ℝ i =
        q.edgeSet ℝ (⟨N - i.val - 1, by dsimp [N]; omega⟩ : Fin (m + 1)).castSucc := by
    rw [aRu, aCK,
      (wL i hi).1, (wL i hi).2, segment_symm]
  have rVk (i j : Fin N) (hi : i.val ≤ d) (hj : d < j.val) : r i ≠ r j := by
    rw [hf i hi, hb j hj.le]
    intro he
    let k : Fin (m + 2) := ⟨N - j.val, by dsimp [N]; omega⟩
    have hk0 : k ≠ 0 := by
      intro hh
      have hh' := congrArg Fin.val hh
      dsimp [k] at hh'
      omega
    have hke : k ≠ Fin.last (m + 1) := by
      intro hh
      have hh' := congrArg Fin.val hh
      dsimp [k, N] at hh'
      omega
    have adoR : q k ∉ ({p a, p b} : Set E) := by
      rintro (hh | hh)
      · exact hk0 (hq.aTP (hh.trans fO.symm))
      · exact hke (hq.aTP (hh.trans hlast.symm))
    exact Set.disjoint_left.mp kO ⟨e6B q k, adoR⟩
      (he ▸ cDn p _)
  have hinj : Function.Injective r := by
    intro i j hij
    by_cases hi : i.val ≤ d
    · by_cases hj : j.val ≤ d
      · rw [hf i hi, hf j hj] at hij
        have hh := congrArg Fin.val (iIh a hd (hp.aTP hij))
        exact Fin.ext hh
      · exact (rVk i j hi (by omega) hij).elim
    · by_cases hj : j.val ≤ d
      · exact (rVk j i hj (by omega) hij.symm).elim
      · rw [hb i (by omega), hb j (by omega)] at hij
        have hh := congrArg Fin.val (hq.aTP hij)
        apply Fin.ext
        dsimp at hh
        omega
  have ik4 (i : Fin N) (hi : i.val < d) :
      ({r i, r (finRotate N i)} : Set E) =
        {p (aN4 a d (⟨i.val, hi⟩ : Fin d).castSucc),
          p (finRotate n (aN4 a d (⟨i.val, hi⟩ : Fin d).castSucc))} := by
    rw [(cW i hi).1, (cW i hi).2, ez6]
  have h7F (i : Fin N) (hi : d ≤ i.val) :
      ({r i, r (finRotate N i)} : Set E) =
        {q (⟨N - i.val - 1, by dsimp [N]; omega⟩ : Fin (m + 1)).castSucc,
          q (⟨N - i.val - 1, by dsimp [N]; omega⟩ : Fin (m + 1)).succ} := by
    rw [(wL i hi).1, (wL i hi).2, pair_comm]
  have aIE (i j : Fin N) (hi : i.val < d) (hj : d ≤ j.val) :
      r.edgeSet ℝ i ∩ r.edgeSet ℝ j ⊆
        {r i, r (finRotate N i)} ∩ {r j, r (finRotate N j)} := by
    rw [i7p i hi, f3o j hj, ik4 i hi, h7F j hj]
    intro x hx
    have b29 : x ∈ ({p a, p b} : Set E) := by
      by_contra hh
      exact Set.disjoint_left.mp kO
        ⟨b30 q _ hx.2, hh⟩
        (bGN p _ hx.1)
    have rP (k : Fin n) (l : Fin (m + 2)) (hkl : q l = p k) (hxk : x = p k) :
        x ∈ ({p (aN4 a d (⟨i.val, hi⟩ : Fin d).castSucc),
          p (finRotate n (aN4 a d (⟨i.val, hi⟩ : Fin d).castSucc))} : Set E) ∩
        {q (⟨N - j.val - 1, by dsimp [N]; omega⟩ : Fin (m + 1)).castSucc,
          q (⟨N - j.val - 1, by dsimp [N]; omega⟩ : Fin (m + 1)).succ} := by
      constructor
      · have hh := (hp.aVV k _).mp (hxk ▸ hx.1)
        rcases hh with hh | hh
        · exact Or.inl (hxk.trans (congrArg p hh))
        · exact Or.inr (hxk.trans (congrArg p hh))
      · have hxl : x = q l := hxk.trans hkl.symm
        have hh := (hq.aVV l _).mp (hxl ▸ hx.2)
        rcases hh with hh | hh
        · exact Or.inl (hxl.trans (congrArg q hh))
        · exact Or.inr (hxl.trans (congrArg q hh))
    rcases b29 with hx | hx
    · exact rP a 0 fO hx
    · exact rP b (Fin.last (m + 1)) hlast hx
  have bFs : amq r := by
    refine ⟨hN, hinj, ?_⟩
    intro i j hij
    by_cases hi : i.val < d
    · by_cases hj : j.val < d
      · rw [i7p i hi, i7p j hj, ik4 i hi, ik4 j hj]
        apply hp.bt3
        intro hh
        have hh' := congrArg Fin.val (iIh a hd hh)
        exact hij (Fin.ext hh')
      · exact aIE i j hi (by omega)
    · by_cases hj : j.val < d
      · intro x hx
        exact (aIE j i hj (by omega) ⟨hx.2, hx.1⟩).symm
      · rw [f3o i (by omega), f3o j (by omega),
          h7F i (by omega), h7F j (by omega)]
        apply hq.bt3
        intro hh
        have hh' := congrArg Fin.val hh
        apply hij
        apply Fin.ext
        dsimp at hh'
        omega
  refine ⟨r, bFs, subset_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := (cK0 r x).mp hx
    by_cases hdi : i.val < d
    · exact Or.inl (mem_iUnion.mpr ⟨⟨i.val, hdi⟩, i7p i hdi ▸ hi⟩)
    · exact Or.inr (b30 q _ (f3o i (by omega) ▸ hi))
  · intro x hx
    rcases hx with hx | hx
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      let i : Fin N := ⟨j.val, by dsimp [N, d]; have := j.isLt; omega⟩
      apply bGN r i
      rw [i7p i j.isLt]
      exact hj
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      let i : Fin N := ⟨N - j.val - 1, by have := j.isLt; dsimp [N]; omega⟩
      have hi : d ≤ i.val := by dsimp [i, N]; have := j.isLt; omega
      apply bGN r i
      rw [f3o i hi]
      have he : (⟨N - i.val - 1, by dsimp [N]; omega⟩ : Fin (m + 1)) = j := by
        apply Fin.ext
        dsimp [i, N]
        have := j.isLt
        omega
      rw [he]
      exact hj
end PoincareMT.M25.abJ
end
section
open Set Metric Filter
open scoped ContDiff Manifold Topology InnerProductSpace
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qk E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
theorem adqe (f : E → E) {U : Set E}
    (hU : IsOpen U) (hSU : sphere (0 : E) 1 ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) (nT : ∀ x ∈ sphere (0 : E) 1, f x = x)
    (hn : ∀ x ∈ sphere (0 : E) 1, 0 < ⟪x, fderiv ℝ f x x⟫_ℝ) :
    ∃ Φ : ℝ → Qx 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞,
      Qv ℝ ∞ (fun p : ℝ × E => Φ p.1 p.2) ∧
      (∀ x, Φ 0 x = x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : E) 1, Φ t x = x) ∧
      (∀ᶠ x in 𝓝ˢ (sphere (0 : E) 1), Φ 1 x = f x) ∧
      ∃ C : Set E, Qt C ∧ ∀ t x, x ∉ C → Φ t x = x := by
  obtain ⟨e, heq, hsource, _, he, hi⟩ :=
    adrc f hU hSU hf nT hn (-1) 2
  obtain ⟨V, W, _, hW, hIV, hSW, hVW⟩ := generalized_tube_lemma
    isCompact_Icc (isCompact_sphere (0 : E) 1) e.open_source hsource
  obtain ⟨S, hS, hSS, hSW'⟩ := exists_compact_between (isCompact_sphere (0 : E) 1) hW hSW
  have hIS : Icc (-1 : ℝ) 2 ×ˢ S ⊆ e.source :=
    fun _ hp => hVW ⟨hIV hp.1, hSW' hp.2⟩
  have htime (p : ℝ × E) (_hp : p ∈ e.source) : (e p).1 = p.1 := by
    rw [heq]
    rfl
  have aj7 (p : ℝ × E) (_hp : p ∈ e.source) :
      (0 : E →L[ℝ] ℝ) (e p).2 = (0 : E →L[ℝ] ℝ) p.2 := rfl
  obtain ⟨Φ, hΦ, hzero, dd3, ⟨C, hC, _, hsupport⟩, _⟩ :=
    rTM e he hi htime (0 : E →L[ℝ] ℝ) aj7 hS
      (show (0 : ℝ) ∈ Ioo (-1) 2 by norm_num) hIS
  have hagree (x : E) (hx : x ∈ S) (t : ℝ) (ht : t ∈ Ioo (-1) 2) :
      Φ t x = (dKU f (t, x)).2 := by
    have h := dd3 x hx t ht
    rw [heq, adq7] at h
    exact h
  refine ⟨Φ, hΦ, hzero, ?_, ?_, C, hC, hsupport⟩
  · intro t ht x hx
    rw [hagree x (interior_subset (hSS hx)) t ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      ns1 f t (nT x hx)]
  · apply eventually_nhdsSet_iff_forall.mpr
    intro x hx
    filter_upwards [isOpen_interior.mem_nhds (hSS hx)] with y hy
    rw [hagree y (interior_subset hy) 1 (by norm_num), adq8]
end PoincareMT.M25.abJ
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits HomologicalComplex Set
universe u
namespace Poincare.Topology.Orientation.ProjectivePlane
open Poincare.Topology
variable {X : Type u} [Qc X]
def i7C (A B : Set X) (f : C(X, X))
    (hAB : MapsTo f A B) (hBA : MapsTo f B A) : C(↥(A ∩ B), ↥(A ∩ B)) :=
  ⟨fun x => ⟨f x, hBA x.property.2, hAB x.property.1⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
theorem adwv
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = univ)
    (f : C(X, X)) (hAB : MapsTo f A B) (hBA : MapsTo f B A) (n : Nat) :
    homologyMap (aju.map (TopCat.ofHom f)) (n + 1) ≫
        cNk A B hA hB hcover n =
      -(cNk A B hA hB hcover n ≫
        homologyMap (aju.map
          (TopCat.ofHom (i7C A B f hAB hBA))) n) := by
  let a : C(A, B) := ⟨fun x => ⟨f x, hAB x.property⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let b : C(B, A) := ⟨fun x => ⟨f x, hBA x.property⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let i := aju.map (TopCat.ofHom (i7C A B f hAB hBA))
  let m : zY A ⊞ zY B ⟶ zY A ⊞ zY B :=
    biprod.desc (aju.map (TopCat.ofHom a) ≫ biprod.inr)
      (aju.map (TopCat.ofHom b) ≫ biprod.inl)
  have hf : ∀ t : Bool, MapsTo f (aPl A B t)
      (aPl A B (!t)) := by
    intro t
    cases t
    · exact hBA
    · exact hAB
  let c := rXk (aPl A B)
    (aPl A B) Bool.not f hf
  have hiA : i ≫ aCF (inter_subset_left : A ∩ B ⊆ A) =
      aCF (inter_subset_right : A ∩ B ⊆ B) ≫
        aju.map (TopCat.ofHom b) := by
    dsimp only [i, aCF]
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    rfl
  have hiB : i ≫ aCF (inter_subset_right : A ∩ B ⊆ B) =
      aCF (inter_subset_left : A ∩ B ⊆ A) ≫
        aju.map (TopCat.ofHom a) := by
    dsimp only [i, aCF]
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    rfl
  have hdiff : (-i) ≫ bjL A B = bjL A B ≫ m := by
    apply biprod.hom_ext
    · simp [m, bjL, Preadditive.neg_comp, hiA]
    · simp [m, bjL, Preadditive.neg_comp, hiB]
  have hsum : m ≫ bwN A B = bwN A B ≫ c := by
    let := e6L (aPl A B)
    apply (cancel_mono (a8l (aPl A B))).mp
    rw [Category.assoc, egw, Category.assoc,
      rXl, ← Category.assoc, egw]
    apply biprod.hom_ext'
    · simp only [m, biprod.inl_desc_assoc, Category.assoc, biprod.inr_desc,
        ahU]
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      rfl
    · simp only [m, biprod.inr_desc_assoc, Category.assoc, biprod.inl_desc,
        ahU]
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      rfl
  let S := dgs A B
  let hS := dH5 A B
  let F : S ⟶ S := { τ₁ := -i, τ₂ := m, τ₃ := c, comm₁₂ := hdiff, comm₂₃ := hsum }
  have hn := HomologySequence.δ_naturality F hS hS (n + 1) n rfl
  change hS.δ (n + 1) n rfl ≫ homologyMap (-i) n =
    homologyMap c (n + 1) ≫ hS.δ (n + 1) n rfl at hn
  rw [homologyMap_neg, Preadditive.comp_neg] at hn
  let e := e6M A B hA hB hcover (n + 1)
  have hc : homologyMap c (n + 1) ≫ e.hom =
      e.hom ≫ homologyMap (aju.map (TopCat.ofHom f)) (n + 1) := by
    change homologyMap c (n + 1) ≫
        homologyMap (a8l (aPl A B)) (n + 1) = _
    rw [← homologyMap_comp, rXl, homologyMap_comp]
    rfl
  apply (cancel_epi e.hom).mp
  change e.hom ≫ homologyMap (aju.map (TopCat.ofHom f)) (n + 1) ≫
      e.inv ≫ hS.δ (n + 1) n rfl =
    e.hom ≫ (-(e.inv ≫ hS.δ (n + 1) n rfl ≫ homologyMap i n))
  rw [← Category.assoc e.hom, ← hc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Preadditive.comp_neg]
  exact hn.symm
theorem adwi
    (A B : Set X) [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = univ)
    (f : C(X, X)) (hAB : MapsTo f A B) (hBA : MapsTo f B A) (n : Nat)
    (hi : homologyMap (aju.map
      (TopCat.ofHom (i7C A B f hAB hBA))) n = 𝟙 _) :
    homologyMap (aju.map (TopCat.ofHom f)) (n + 1) =
      -𝟙 (ayQ X (n + 1)) := by
  have hAz := ModuleCat.isZero_iff_subsingleton.mp
    (cJA A (n + 1) (by omega))
  have hBz := ModuleCat.isZero_iff_subsingleton.mp
    (cJA B (n + 1) (by omega))
  have hz : IsZero ((zY A ⊞ zY B).homology (n + 1)) :=
    ModuleCat.isZero_iff_subsingleton.mpr ⟨fun a b =>
      ggY _ _ _ (hAz.elim _ _) (hBz.elim _ _)⟩
  let hS := dH5 A B
  let : Mono (hS.δ (n + 1) n rfl) :=
    (hS.homology_exact₃ (n + 1) n rfl).mono_g (hz.eq_of_src _ _)
  let : Mono (cNk A B hA hB hcover n) := by
    dsimp only [cNk]
    infer_instance
  apply (cancel_mono (cNk A B hA hB hcover n)).mp
  rw [adwv A B hA hB hcover f hAB hBA n, hi,
    Category.comp_id, Preadditive.neg_comp, Category.id_comp]
end Poincare.Topology.Orientation.ProjectivePlane
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ahp
private abbrev E2 := Qa Real (Fin 2)
private abbrev S2 := sphere (0 : Qa Real (Fin 3)) 1
private theorem zLm
    {M : Type*} [Qc M] {K L : Set M}
    {γ : Real → M} {δ : Real} (hδ : 0 < δ)
    (hγ : Qp γ (Ioo (-δ) δ)) (hinj : InjOn γ (Ioo (-δ) δ))
    (hK : ∀ t ∈ Ioo (-δ) δ, γ t ∈ K ↔ 0 ≤ t)
    (hL : ∀ᶠ t in 𝓝 (0 : Real), γ t ∈ L) :
    (connectedComponentIn K (γ 0)).Nontrivial ∧
      ∃ z ∈ connectedComponentIn L (γ 0), z ∉ K := by
  obtain ⟨r, hr, hrL⟩ := Metric.eventually_nhds_iff.mp hL
  let s := min δ r / 2
  have hs : 0 < s := half_pos (lt_min hδ hr)
  have hsδ : s < δ := lt_of_lt_of_le (half_lt_self (lt_min hδ hr)) (min_le_left _ _)
  have hsr : s < r := lt_of_lt_of_le (half_lt_self (lt_min hδ hr)) (min_le_right _ _)
  have cQ : Icc (-s) s ⊆ Ioo (-δ) δ := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hzero : (0 : Real) ∈ Ioo (-δ) δ := ⟨neg_neg_of_pos hδ, hδ⟩
  have hpos : γ '' Icc 0 s ⊆ connectedComponentIn K (γ 0) := by
    apply (isPreconnected_Icc.image γ (hγ.mono ?_)).subset_connectedComponentIn
      (mem_image_of_mem γ (left_mem_Icc.mpr hs.le))
    · rintro y ⟨t, ht, rfl⟩
      exact (hK t (cQ ⟨by linarith [ht.1], ht.2⟩)).mpr ht.1
    · intro t ht
      exact cQ ⟨by linarith [ht.1], ht.2⟩
  have hneg : γ '' Icc (-s) 0 ⊆ connectedComponentIn L (γ 0) := by
    apply (isPreconnected_Icc.image γ (hγ.mono ?_)).subset_connectedComponentIn
      (mem_image_of_mem γ (right_mem_Icc.mpr (neg_nonpos.mpr hs.le)))
    · rintro y ⟨t, ht, rfl⟩
      apply hrL
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · intro t ht
      exact cQ ⟨ht.1, by linarith [ht.2]⟩
  refine ⟨⟨γ 0, hpos (mem_image_of_mem γ (left_mem_Icc.mpr hs.le)),
    γ s, hpos (mem_image_of_mem γ (right_mem_Icc.mpr hs.le)), ?_⟩,
    γ (-s), hneg (mem_image_of_mem γ (left_mem_Icc.mpr (by linarith))), ?_⟩
  · intro heq
    have := hinj hzero (cQ ⟨by linarith, le_rfl⟩) heq
    linarith
  · intro eYW
    have := (hK (-s) (cQ ⟨le_rfl, by linarith⟩)).mp eYW
    linarith
theorem zLl
    {h : S2 → Real} (hh : Qh (𝓡 2) 𝓘(Real, Real) ∞ h)
    {p : S2} (hunique : ∀ q, h q = h p →
      mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0 → q = p)
    (e : Qq E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : Qi (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qi (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, h (e x) = h p - x 0 ^ 2 + x 1 ^ 2)
    {r : Real} (hr : 0 < r) (hrs : agC r ⊆ e.source) :
    let K := connectedComponentIn (h ⁻¹' {h p}) p \ e '' aiU r
    ∃ H : S2 → Real, Qh (𝓡 2) 𝓘(Real, Real) ∞ H ∧
      (∀ q, H q = h p → mfderiv (𝓡 2) 𝓘(Real, Real) H q ≠ 0) ∧
      (∀ q ∈ K, H =ᶠ[𝓝 q] h) ∧ K ⊆ H ⁻¹' {h p} ∧
      ∀ q ∈ K, (connectedComponentIn K q).Nontrivial ∧
        ∃ z ∈ connectedComponentIn (H ⁻¹' {h p}) q, z ∉ K := by
  let K := connectedComponentIn (h ⁻¹' {h p}) p \ e '' aiU r
  have hball : closedBall (0 : E2) (r / 2) ⊆ aiU r := by
    intro x hx
    have hn := mem_closedBall_zero_iff.mp hx
    exact ⟨lt_of_le_of_lt ((Real.norm_eq_abs (x 0)) ▸ PiLp.norm_apply_le x 0)
      (by linarith),
      lt_of_le_of_lt ((Real.norm_eq_abs (x 1)) ▸ PiLp.norm_apply_le x 1)
      (by linarith)⟩
  have chN := hball.trans ((bJP r).trans hrs)
  have hdis : Disjoint K (e '' closedBall (0 : E2) (r / 2)) := by
    apply disjoint_left.mpr
    intro q hq hqb
    exact hq.2 (image_mono hball hqb)
  have zLn (x : E2) (hx : x ∈ e.source) :
      h (e x) = h p + ∑ i : Fin 2, (![-1, 1] i : Real) * x i ^ 2 := by
    rw [zF x hx]
    simp [Fin.sum_univ_two]
    ring
  obtain ⟨H, hH, _, hreg, acP, hKL⟩ :=
    zLf hh hunique e he0 hep he hei
      ![-1, 1] (by intro i; fin_cases i <;> norm_num) zLn
      (half_pos hr) chN
      (fun q hq => connectedComponentIn_subset _ _ hq.1) hdis
  obtain ⟨_, fq, _, _, aph, _⟩ :=
    iIU hh hunique e he0 hep zF hr hrs
  refine ⟨H, hH, hreg, acP, hKL, ?_⟩
  intro q hq
  obtain ⟨i, hi⟩ := aph q hq
  have hiK := connectedComponentIn_subset K q hi
  obtain ⟨δ, hδ, _, W, _, _, hγ, hinj, oW, _, _, kF⟩ :=
    qvE e he hei hr hrs zF i
  let γ : Real → S2 := fun t => e ((1 + t) • contact r i)
  have hγ0 : γ 0 = e (contact r i) := by simp [γ]
  have hzero : (0 : Real) ∈ Ioo (-δ) δ := ⟨neg_neg_of_pos hδ, hδ⟩
  have hcont : Qs γ 0 := hγ.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hzero)
  have hHL : ∀ᶠ t in 𝓝 (0 : Real), γ t ∈ H ⁻¹' {h p} := by
    have ae3 := hcont.eventually (hγ0 ▸ acP _ hiK)
    filter_upwards [ae3, isOpen_Ioo.mem_nhds hzero] with t ht htδ
    change H (γ t) = h p
    rw [ht]
    exact (oW.symm ▸ mem_image_of_mem γ htδ).2
  have gwE : ∀ t ∈ Ioo (-δ) δ, γ t ∈ K ↔ 0 ≤ t := by
    simpa only [hep] using kF
  obtain ⟨hnontrivial, z, hz, hzK⟩ :=
    zLm hδ hγ.continuousOn hinj gwE hHL
  simp only [add_zero, one_smul] at hnontrivial hz
  rw [← connectedComponentIn_eq hi] at hnontrivial
  refine ⟨hnontrivial, z, ?_, hzK⟩
  have hiL := connectedComponentIn_mono q hKL hi
  rwa [← connectedComponentIn_eq hiL] at hz
end Poincare.Manifold.kG.ahp
end
end
