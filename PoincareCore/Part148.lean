/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.FinCases
import Mathlib.Data.Real.Pointwise
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.SeparatedMap
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Topology.Homeomorph.Lemmas
import PoincareCore.Part144
import PoincareCore.Part142
import PoincareCore.Part143
import PoincareCore.Part145
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => OpenPartialHomeomorph
local notation:max "Qg" => ContDiff
local notation:max "Qh" => ContMDiffOn
local notation:max "Qi" => HasCompactSupport
local notation:max "Qj" => ContDiffAt
local notation:max "Qk" => MeasurableSpace
local notation:max "Ql" => Continuous
local notation:max "Qm" => HasDerivAt
local notation:max "Qn" => MDifferentiableAt
local notation:max "Qo" => NormedAddCommGroup
local notation:max "Qp" => IsCompact
local notation:max "Qq" => ContMDiff
local notation:max "Qr" => ContMDiffAt
local notation:max "Qs" => BorelSpace
local notation:max "Qt" => ContDiffOn
local notation:max "Qu" => Diffeomorph
local notation:max "Qv" => OrthonormalBasis
local notation:max "Qw" => ContinuousOn
local notation:max "Qx" => IsContinuousRiemannianBundle
local notation:max "Qy" => NormedSpace
local notation:max "Qz" => DifferentiableAt
local notation:max "Ja" => PartialDiffeomorph
local notation:max "Jb" => MeasurableSet
local notation:max "Jc" => LocallyCompactSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.nJ
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qk M] [Qs M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
  (C : nJ g)
theorem yc3 {a : ℝ}
    (ha : -C.epsilon⁻¹ < a) :
    C.aa4 ⊆ closure (C.j9.region (-C.epsilon⁻¹) a) := by
  have hR : 0 < C.epsilon⁻¹ := inv_pos.mpr C.epsilon_pos
  intro x hx
  by_cases kF : -C.epsilon⁻¹ / 2 ≤ a
  · have hsub : C.j9.region (-C.epsilon⁻¹) (-C.epsilon⁻¹ / 2) ⊆
        C.j9.region (-C.epsilon⁻¹) a :=
      fun y hy => ⟨hy.1, hy.2.1, hy.2.2.trans_le kF⟩
    exact closure_mono hsub (C.aUy hx)
  · let K := C.j9.cO '' (univ ×ˢ Icc a (-C.epsilon⁻¹ / 2))
    have hK : Qp K := C.j9.aOz
      (by simpa only [C.afa] using ha)
      (by rw [C.afa]; linarith)
    have irm : K ⊆ C.j9.carrier :=
      C.j9.foC
        (by simpa only [C.afa] using ha)
        (by rw [C.afa]; linarith)
    have hsub : C.j9.region (-C.epsilon⁻¹) (-C.epsilon⁻¹ / 2) ⊆
        C.j9.region (-C.epsilon⁻¹) a ∪ K := by
      intro y hy
      by_cases hya : (C.j9.dD y).2 < a
      · exact Or.inl ⟨hy.1, hy.2.1, hya⟩
      · exact Or.inr ⟨C.j9.dD y,
          ⟨mem_univ _, le_of_not_gt hya, hy.2.2.le⟩,
          C.j9.aif hy.1⟩
    have h := closure_mono hsub (C.aUy hx)
    rw [closure_union, hK.isClosed.closure_eq] at h
    exact h.resolve_right fun hxK => disjoint_left.mp C.byD
      (C.boX hx) (irm hxK)
theorem yc4 :
    ∃ a ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹,
      Qp (closure (C.j9.region (-C.epsilon⁻¹) a)) ∧
      closure (C.j9.region (-C.epsilon⁻¹) a) ⊆ C.carrier := by
  let : Jc M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin 3)) M
  obtain ⟨K, hK, lP, hKC⟩ := exists_compact_between C.aCB
    C.rO C.a3e
  have cW : frontier K ⊆ C.j9.carrier := by
    intro x hx
    have hxC := hKC (hK.isClosed.frontier_subset hx)
    rcases C.b1R ▸ hxC with aj8 | arW
    · exact False.elim (hx.2 (lP aj8))
    · exact arW
  have hR : 0 < C.epsilon⁻¹ := inv_pos.mpr C.epsilon_pos
  have hchoose : ∃ a ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹,
      Disjoint (C.j9.region (-C.epsilon⁻¹) a) (frontier K) := by
    by_cases hne : (frontier K).Nonempty
    · obtain ⟨x, hx, hmin⟩ := (hK.of_isClosed_subset isClosed_frontier
        hK.isClosed.frontier_subset).exists_isMinOn hne
          (C.j9.afX.continuousOn.snd.mono cW)
      have a1i := (C.j9.aa3 x (cW hx)).2.1
      rw [C.afa] at a1i
      obtain ⟨a, ha, ha'⟩ := exists_between (lt_min a1i (neg_lt_self hR))
      refine ⟨a, ⟨ha, ha'.trans_le (min_le_right _ _)⟩,
        disjoint_left.mpr ?_⟩
      intro y hy hyK
      exact (not_lt_of_ge (hmin hyK))
        (hy.2.2.trans (ha'.trans_le (min_le_left _ _)))
    · exact ⟨0, ⟨neg_lt_zero.mpr hR, hR⟩, by
        rw [not_nonempty_iff_eq_empty.mp hne]; exact disjoint_empty _⟩
  obtain ⟨a, ha, kO⟩ := hchoose
  have hb : C.tZ.center ∈ C.aa4 :=
    C.ar5.symm ▸ C.tZ.aay
  obtain ⟨x, hxK, arW⟩ := mem_closure_iff_nhds.mp
    (C.yc3 ha.1 hb) _
      (isOpen_interior.mem_nhds (lP (C.boX hb)))
  have hsub : C.j9.region (-C.epsilon⁻¹) a ⊆ interior K :=
    Poincare.Topology.beV
      (C.j9.aXh (by rw [C.afa])
        (by simpa only [C.afa] using ha.2.le) ha.1).isPreconnected
      kO ⟨x, arW, hxK⟩
  have hclosure := closure_minimal (hsub.trans interior_subset) hK.isClosed
  exact ⟨a, ha, hK.of_isClosed_subset isClosed_closure hclosure,
    hclosure.trans hKC⟩
theorem l7q {b : ℝ} (hb : b < C.epsilon⁻¹) :
    Qp (C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) b)) ∧
      C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) b) ⊆ C.carrier := by
  obtain ⟨a, ha, abH, yc5⟩ := C.yc4
  let K := C.j9.cO '' (univ ×ˢ Icc a (max a b))
  have hlo : -C.j9.epsilon⁻¹ < a := by
    simpa only [C.afa] using ha.1
  have hhi : max a b < C.j9.epsilon⁻¹ := by
    simpa only [C.afa] using max_lt ha.2 hb
  have hK : Qp K := C.j9.aOz hlo hhi
  have hKC : K ⊆ C.carrier :=
    (C.j9.foC hlo hhi).trans C.aoh
  have hsub : C.j9.region (-C.epsilon⁻¹) b ⊆
      C.j9.region (-C.epsilon⁻¹) a ∪ K := by
    intro x hx
    by_cases hxa : (C.j9.dD x).2 < a
    · exact Or.inl ⟨hx.1, hx.2.1, hxa⟩
    · exact Or.inr ⟨C.j9.dD x,
        ⟨mem_univ _, le_of_not_gt hxa, hx.2.2.le.trans (le_max_right _ _)⟩,
        C.j9.aif hx.1⟩
  have hclosure : closure (C.j9.region (-C.epsilon⁻¹) b) ⊆
      closure (C.j9.region (-C.epsilon⁻¹) a) ∪ K := by
    simpa only [closure_union, hK.isClosed.closure_eq] using closure_mono hsub
  exact ⟨C.aCB.union
      ((abH.union hK).of_isClosed_subset isClosed_closure hclosure),
    union_subset C.a3e
      (hclosure.trans (union_subset yc5 hKC))⟩
end PoincareMT.nJ
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aRq
variable {F : kW.{u}} {T : ℝ} (S : aRq F T)
def brr (r : Ico S.start T) :
    bY 3 (F.slice r.1).carrier (Ico r.1 T) := by
  let H := S.flow.a5z (S.identify r).symm
  apply Poincare.Geometry.bY.ad8.asr H
    (Ico_subset_Ico_left r.2.1) ordConnected_Ico
  obtain ⟨s, hrs, hsT⟩ := exists_between r.2.2
  exact ⟨r.1, ⟨le_rfl, r.2.2⟩, s, ⟨hrs.le, hsT⟩, hrs.ne⟩
def bX2 (r : Ico S.start T) (t : Ico r.1 T) :
    Qu (𝓡 3) (𝓡 3) (F.slice r.1).carrier (F.slice t.1).carrier ∞ :=
  (S.identify r).symm.trans (S.identify ⟨t.1, r.2.1.trans t.2.1, t.2.2⟩)
@[simp] theorem pXz (r : Ico S.start T) (x : (F.slice r.1).carrier) :
    S.bX2 r ⟨r.1, le_rfl, r.2.2⟩ x = x :=
  (S.identify r).apply_symm_apply x
theorem pXf (r : Ico S.start T) (t : Ico r.1 T)
    (x : (F.slice S.start).carrier) :
    S.bX2 r t (S.identify r x) =
      S.identify ⟨t.1, r.2.1.trans t.2.1, t.2.2⟩ x := by
  change S.identify _ ((S.identify r).symm (S.identify r x)) = _
  rw [Diffeomorph.symm_apply_apply]
theorem ye7 (r : Ico S.start T) : Nonempty (F.slice r.1).carrier := by
  obtain ⟨x⟩ := S.l7i
  exact ⟨S.identify r x⟩
theorem pXB (r : Ico S.start T) (a b : ℝ) (hab : a < b)
    (hJ : Icc a b ⊆ F.vO) (hfree : Disjoint F.lG (Ioc a b))
    (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hs' : s ∈ Ico r.1 T) (ht' : t ∈ Ico r.1 T) (x : (F.slice r.1).carrier) :
    (F.am3 a b hab hJ hfree).transport ⟨s, hs⟩ ⟨t, ht⟩
        (S.bX2 r ⟨s, hs'⟩ x) = S.bX2 r ⟨t, ht'⟩ x :=
  S.ea3 a b hab hJ hfree s t hs ht
    ⟨r.2.1.trans hs'.1, hs'.2⟩ ⟨r.2.1.trans ht'.1, ht'.2⟩ ((S.identify r).symm x)
theorem l8t (r : Ico S.start T) (t : ℝ)
    (x : (F.slice r.1).carrier) (v w : Qc (𝓡 3) x) :
    ((S.brr r).metric t).inner x v w =
      (S.flow.metric t).inner ((S.identify r).symm x)
        (mfderiv (𝓡 3) (𝓡 3) (S.identify r).symm x v)
        (mfderiv (𝓡 3) (𝓡 3) (S.identify r).symm x w) := rfl
theorem jXY (r : Ico S.start T) (t : ℝ) (x : (F.slice r.1).carrier) :
    ((S.brr r).connection t).aF x =
      (S.flow.connection t).aF ((S.identify r).symm x) :=
  S.flow.fMk (S.identify r).symm t x
theorem iAL (r : Ico S.start T) (t : Ico r.1 T)
    (x : (F.slice r.1).carrier) (v w : Qc (𝓡 3) x) :
    (F.metric t.1).inner (S.bX2 r t x)
      (mfderiv (𝓡 3) (𝓡 3) (S.bX2 r t) x v)
      (mfderiv (𝓡 3) (𝓡 3) (S.bX2 r t) x w) =
        ((S.brr r).metric t.1).inner x v w := by
  rw [S.l8t]
  simp only [bX2, Diffeomorph.coe_trans]
  rw [mfderiv_comp x
    ((S.identify _).contMDiff.mdifferentiable (by simp) _)
    ((S.identify r).symm.contMDiff.mdifferentiable (by simp) _)]
  exact S.amg ⟨t.1, r.2.1.trans t.2.1, t.2.2⟩ ((S.identify r).symm x)
    (mfderiv (𝓡 3) (𝓡 3) (S.identify r).symm x v)
    (mfderiv (𝓡 3) (𝓡 3) (S.identify r).symm x w)
theorem pXg (r : Ico S.start T) (t : ℝ)
    (x : (F.slice S.start).carrier) (v w : Qc (𝓡 3) x) :
    ((S.brr r).metric t).inner (S.identify r x)
      (mfderiv (𝓡 3) (𝓡 3) (S.identify r) x v)
      (mfderiv (𝓡 3) (𝓡 3) (S.identify r) x w) =
        (S.flow.metric t).inner x v w := by
  let e := S.identify r
  have hcomp : e.symm ∘ e = id := funext e.symm_apply_apply
  have hd := mfderiv_comp x (e.symm.contMDiff.mdifferentiable (by simp) (e x))
    (e.contMDiff.mdifferentiable (by simp) x)
  rw [hcomp, mfderiv_id] at hd
  have hv (a : Qc (𝓡 3) x) :
      mfderiv (𝓡 3) (𝓡 3) e.symm (e x) (mfderiv (𝓡 3) (𝓡 3) e x a) = a :=
    (congrArg (fun D => D a) hd).symm
  rw [S.l8t]
  change (S.flow.metric t).inner (e.symm (e x))
    (mfderiv (𝓡 3) (𝓡 3) e.symm (e x) (mfderiv (𝓡 3) (𝓡 3) e x v))
    (mfderiv (𝓡 3) (𝓡 3) e.symm (e x) (mfderiv (𝓡 3) (𝓡 3) e x w)) = _
  rw [hv, hv, e.symm_apply_apply]
end PoincareMT.aRq
namespace PoincareMT.aGo
variable {F : kW.{u}} {T : ℝ} (I : aGo F T)
def gJW : ℝ :=
  (max I.akS.start (T - F.parameters.h T ^ 2) + T) / 2
theorem l8h :
    I.akS.start < I.gJW ∧ I.gJW < T ∧
      T - F.parameters.h T ^ 2 < I.gJW := by
  have hh : 0 < F.parameters.h T ^ 2 :=
    sq_pos_of_pos (F.parameters.h_pos T I.a6V.le)
  have hmax : max I.akS.start (T - F.parameters.h T ^ 2) < T :=
    max_lt I.akS.start_lt (by linarith)
  dsimp [gJW]
  constructor
  · linarith [le_max_left I.akS.start (T - F.parameters.h T ^ 2)]
  constructor
  · linarith
  · linarith [le_max_right I.akS.start (T - F.parameters.h T ^ 2)]
def jXP : Ico I.akS.start T :=
  ⟨I.gJW, I.l8h.1.le, I.l8h.2.1⟩
end PoincareMT.aGo
end
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qk M] [Qs M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {g : RiemannianMetric 3 M} {K : agd}
namespace aPV
def pXG (_I : aPV K g) : l5.{u} where
  carrier := M
  topologicalSpace := inferInstance
  measurableSpace := inferInstance
  borelSpace := inferInstance
  chartedSpace := inferInstance
  isManifold := inferInstance
  t2Space := inferInstance
  t3Space := inferInstance
  abd := inferInstance
def bMM (I : aPV K g) : Opens M :=
  ⟨I.b9.region (-I.b9.epsilon⁻¹) 1, adY.bXK _ _ _⟩
def aAn (I : aPV K g) : Opens M :=
  ⟨I.b9.region (-I.b9.epsilon⁻¹) 0, adY.bXK _ _ _⟩
omit [Qk M] [Qs M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] in
theorem cvn (I : aPV K g) :
    (I.aAn : Set M) ⊆ I.bMM := by
  intro x hx
  exact ⟨hx.1, hx.2.1, hx.2.2.trans (by norm_num)⟩
omit [Qk M] [Qs M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] in
theorem dFG (I : aPV K g) :
    I.b9.lK ⊆ I.bMM := by
  intro x hx
  obtain ⟨hxN, hx0⟩ := (adY.b2a I.b9).mp hx
  exact ⟨hxN, by rw [hx0]; linarith [inv_pos.mpr I.b9.epsilon_pos], by rw [hx0]; norm_num⟩
end aPV
namespace aCQ
variable {g₀ : k5} {I : aPV K g}
  (R : aCQ g₀ I)
def iAO (U : Set M) (hU : U ⊆ I.bMM) :
    ak4 I.pXG R.output U (R.collapse '' U) where
  map := R.collapse
  inverse := R.bm5
  aoi := rfl
  axZ := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa only [R.b6U (hU hz)] using hz
    · intro hx
      exact ⟨R.collapse x, mem_image_of_mem _ hx, R.b6U (hU hx)⟩
  tA := R.b6U.mono hU
  z7 := R.eUC.mono (image_subset_range _ _)
  agA := R.cCe.mono hU
  yF := R.eb3.mono (image_mono hU)
theorem jX3 (U : Opens M) (hU : (U : Set M) ⊆ I.bMM) :
    IsOpen (R.collapse '' (U : Set M)) :=
  (R.iAO U hU).l7a U.isOpen
    (by rw [U.isOpen.interior_eq])
def gJ0 (U : Opens M) (hU : (U : Set M) ⊆ I.bMM) :
    Opens R.output.carrier := ⟨R.collapse '' (U : Set M), R.jX3 U hU⟩
def jX4 (U : Opens M) (hU : (U : Set M) ⊆ I.bMM) :
    Qu (𝓡 3) (𝓡 3) U (R.gJ0 U hU) ∞ where
  toFun x := ⟨R.collapse x.val, mem_image_of_mem _ x.property⟩
  invFun y := ⟨R.bm5 y.val, by
    obtain ⟨x, hx, hxy⟩ := y.property
    rw [← hxy, R.b6U (hU hx)]
    exact hx⟩
  left_inv x := Subtype.ext (R.b6U (hU x.property))
  right_inv y := Subtype.ext (R.eUC (image_subset_range _ _ y.property))
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff (R.gJ0 U hU) _).mp
    intro x
    apply contMDiffAt_subtype_iff.mpr
    exact ((R.cCe.mono hU) x x.property).contMDiffAt (U.isOpen.mem_nhds x.property)
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff U _).mp
    intro y
    apply contMDiffAt_subtype_iff.mpr
    exact (R.eb3 y ((image_mono hU) y.property)).contMDiffAt
      (Filter.mem_of_superset ((R.gJ0 U hU).isOpen.mem_nhds y.property) (image_mono hU))
@[simp] theorem aflE (U : Opens M) (hU : (U : Set M) ⊆ I.bMM)
    (x : U) : (R.jX4 U hU x).val = R.collapse x.val := rfl
@[simp] theorem aflF (U : Opens M)
    (hU : (U : Set M) ⊆ I.bMM) (y : R.gJ0 U hU) :
    ((R.jX4 U hU).symm y).val = R.bm5 y.val := rfl
def aRt (U : Opens M) (_hU : (U : Set M) ⊆ I.bMM) :
    U → R.output.carrier := fun x => R.collapse x.val
theorem yfl (U : Opens M) (hU : (U : Set M) ⊆ I.bMM) :
    Topology.IsOpenEmbedding (R.aRt U hU) :=
  (R.gJ0 U hU).isOpen.isOpenEmbedding_subtypeVal.comp
    (R.jX4 U hU).toHomeomorph.isOpenEmbedding
theorem yfm (U : Opens M)
    (hU : (U : Set M) ⊆ I.bMM) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (R.aRt U hU) := by
  intro x
  exact ((R.jX4 U hU).isLocalDiffeomorph x).comp (𝓡 3) R.output.carrier
    (Poincare.auM (𝓡 3) (R.gJ0 U hU) _)
end aCQ
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle BigOperators
universe u v
namespace PoincareMT
theorem ysQ
    {E : Type*} [Qo E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (b : Qv ι ℝ E) (c : Qv κ ℝ E) :
    (∑ i, ∑ j, (B (b i) (b j)) ^ 2) =
      ∑ i, ∑ j, (B (c i) (c j)) ^ 2 := by
  have right (x : E) :
      (∑ j, (B x (b j)) ^ 2) = ∑ j, (B x (c j)) ^ 2 :=
    (b.norm_dual (B x).toContinuousLinearMap).symm.trans
      (c.norm_dual (B x).toContinuousLinearMap)
  have left (y : E) :
      (∑ i, (B (b i) y) ^ 2) = ∑ i, (B (c i) y) ^ 2 :=
    (b.norm_dual (B.flip y).toContinuousLinearMap).symm.trans
      (c.norm_dual (B.flip y).toContinuousLinearMap)
  calc
    (∑ i, ∑ j, (B (b i) (b j)) ^ 2) =
        ∑ i, ∑ j, (B (b i) (c j)) ^ 2 := by simp_rw [right]
    _ = ∑ j, ∑ i, (B (b i) (c j)) ^ 2 := Finset.sum_comm
    _ = ∑ j, ∑ i, (B (c i) (c j)) ^ 2 := by simp_rw [left]
    _ = ∑ i, ∑ j, (B (c i) (c j)) ^ 2 := Finset.sum_comm
theorem ysR
    {E : Type*} [Qo E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : MultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ)
    (b : Qv ι ℝ E) (c : Qv κ ℝ E) :
    (∑ i, ∑ j, (T ![b i, b j]) ^ 2) =
      ∑ i, ∑ j, (T ![c i, c j]) ^ 2 := by
  have update_zero (u v w : E) :
      Function.update ![u, v] 0 w = ![w, v] := by
    funext i
    fin_cases i <;> rfl
  have update_one (u v w : E) :
      Function.update ![u, v] 1 w = ![u, w] := by
    funext i
    fin_cases i <;> rfl
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := fun v => T ![u, v]
          map_add' := by
            intro v w
            simpa only [update_one] using T.map_update_add ![u, 0] 1 v w
          map_smul' := by
            intro a v
            simpa only [update_one, RingHom.id_apply] using
              T.map_update_smul ![u, 0] 1 a v }
      map_add' := by
        intro u v
        ext w
        change T ![u + v, w] = T ![u, w] + T ![v, w]
        simpa only [update_zero] using T.map_update_add ![0, w] 0 u v
      map_smul' := by
        intro a u
        ext w
        change T ![a • u, w] = a • T ![u, w]
        simpa only [update_zero] using T.map_update_smul ![0, w] 0 a u }
  simpa [B] using ysQ B b c
theorem aO.ysS
    {n : ℕ} {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (Qc (𝓡 n) x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    D.z6 x = ∑ i, ∑ j, (D.e4 x (b i) (b j)) ^ 2 := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qc (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) x
  have hb' : Orthonormal ℝ b := orthonormal_iff_ite.mpr hb
  obtain ⟨T, hT⟩ := D.bRZ.2.1.1 x
  have asq (u v : Qc (𝓡 n) x) : D.e4 x u v = T ![u, v] :=
    hT ![u, v]
  simpa only [aO.z6, asq,
    Module.Basis.coe_toOrthonormalBasis] using
      ysR T (g.orthonormalBasis x)
        (b.toOrthonormalBasis hb')
theorem aI5.jZa
    {n : ℕ} {M : Type u} {N : Type v}
    [Qb M] [Qd (Qa ℝ (Fin n)) M]
    [Qe (𝓡 n) ∞ M] [T3Space M] [Qk M] [Qs M]
    [Qb N] [Qd (Qa ℝ (Fin n)) N]
    [Qe (𝓡 n) ∞ N] [T3Space N] [Qk N] [Qs N]
    {g : RiemannianMetric n M} {h : RiemannianMetric n N}
    {f : Qu (𝓡 n) (𝓡 n) M N ∞}
    (H : aI5 g h f 1) (hf : ame g h f 1)
    (D : aO g) (D' : aO h) (x : M) :
    D'.z6 (f x) = D.z6 x := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qc (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) x
  let b := (g.orthonormalBasis x).toBasis
  let e : Qc (𝓡 n) x ≃ₗ[ℝ] Qc (𝓡 n) (f x) :=
    ((f.toOpenPartialHomeomorph_mdifferentiable (by simp)).mfderiv
      (x := x) (Set.mem_univ x)).toLinearEquiv
  have he (u : Qc (𝓡 n) x) :
      e u = mfderiv (𝓡 n) (𝓡 n) f x u := rfl
  have hb (i j) : g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    exact (g.orthonormalBasis x).inner_eq_ite i j
  have hc (i j) : h.inner (f x) ((b.map e) i) ((b.map e) j) =
      if i = j then 1 else 0 := by
    rw [Module.Basis.map_apply, Module.Basis.map_apply, he, he, hf]
    simpa using hb i j
  rw [D'.ysS (f x) (b.map e) hc]
  simp_rw [Module.Basis.map_apply, he, H.b86 D D']
  rfl
theorem az4.jZa
    {slice : ℝ → l5.{u}}
    {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {a b : ℝ}
    (B : az4 slice metric a b) (t : Set.Icc a b)
    (D : aO (metric t.1)) (x : (slice a).carrier) :
    D.z6 (B.identify t x) = (B.flow.connection t.1).z6 x := by
  have hf : ame (B.flow.metric t.1) (metric t.1) (B.identify t) 1 := by
    intro y v w
    simpa only [one_mul] using B.amg t y v w
  have H := Homothety.b4U (B.flow.metric t.1) (metric t.1)
    (B.identify t) 1 (by norm_num) hf
  exact H.jZa hf (B.flow.connection t.1) D x
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aDq.aXs
variable {F : uO.{u}}
  (G : l9.boH F)
theorem p1k (t : ℝ) (x : (F.slice t).carrier) :
    (G.ag2 t).identification x =
      aOx G.realization.slices (⟨t, x⟩ : F.point) := by
  apply Subtype.ext
  exact (G.ag2 t).b5T x
theorem yr0 (t : ℝ) :
    ame (F.metric t) (G.realization.slices t).abN
      (G.ag2 t).identification 1 := by
  intro x v w
  simpa only [l9.edy, one_mul] using (G.ag2 t).ahN x v w
theorem jY3 (h : avd.{u} 3) (t : ℝ) :
    aI5 (F.metric t) (G.realization.slices t).abN
      (G.ag2 t).identification 1 :=
  h.bkE (F.slice t).carrier (G.realization.slices t).Point
    (F.metric t) (G.realization.slices t).abN
    (G.ag2 t).identification 1 zero_lt_one (yr0 G t)
variable (h : avd.{u} 3)
include h
theorem dFd (t : ℝ) (x : (F.slice t).carrier) :
    afA G.wC (⟨t, x⟩ : F.point) =
      (F.connection t).aF x := by
  have H := (jY3 G h t).scalar_eq
    (F.connection t) (G.wC.at1 t) x
  exact (congrArg (G.wC.at1 t).aF
    (p1k G t x)).symm.trans (by simpa only [div_one, l9.edy] using H)
theorem yrZ (t : ℝ) (x : (F.slice t).carrier) :
    bfH G.wC (⟨t, x⟩ : F.point) =
      (F.connection t).iQ x := by
  have H := (jY3 G h t).bEU
    (F.connection t) (G.wC.at1 t) x
  exact (congrArg (G.wC.at1 t).iQ
    (p1k G t x)).symm.trans (by simpa only [div_one, l9.edy] using H)
theorem eVl (t : ℝ) (x : (F.slice t).carrier) (r : ℝ) :
    (G.ag2 t).identification '' (F.metric t).ball x r =
      (G.realization.slices t).abN.ball
        ((G.ag2 t).identification x) r := by
  simpa [l9.edy] using (jY3 G h t).ceW x r
theorem gKa (t : ℝ) (U : Set (F.slice t).carrier) :
    m7 (G.realization.slices t).abN
      ((G.ag2 t).identification '' U) =
        m7 (F.metric t) U := by
  simpa [l9.edy] using (jY3 G h t).b4V U
end PoincareMT.aDq.aXs
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Function Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aDq.l9
open Poincare.l9.Realization
variable {F : uO.{u}}
  (R : bDt (bT8 F))
  {C : l5.{u}} {a q : ℝ} {J : mO}
  {U : TopologicalSpace.Opens C.carrier}
  (e : abI F C a q J.domain U)
structure pYT
    (p : (R.oZ.interval (ap5 a q e.iO J)).Point × U) where
  interval : mO
  subset : interval.domain ⊆ (ap5 a q e.iO J).domain
  aCc : p.1.val ∈ interval.domain
  bi9 :
    IsOpen {v : (ap5 a q e.iO J).domain | v.val ∈ interval.domain}
  box : F.alS
  b0J : interval.domain ⊆ (bdP F box).domain
  wA : U → (F.box box).carrier.carrier
  wA_smooth : Qr (𝓡 3) (𝓡 3) ∞ wA p.2
  wA_injective : Injective (mfderiv (𝓡 3) (𝓡 3) wA p.2)
  eWg :
    (fun z : (R.oZ.interval interval).Point × U =>
      ato R e
        (aGP (R.oZ.interval interval)
          (R.oZ.interval (ap5 a q e.iO J)) subset z.1,
          z.2)) =ᶠ[𝓝 (⟨p.1.val, aCc⟩, p.2)]
    (fun z => blp F R box
      (aGP (R.oZ.interval interval)
        (R.oZ.interval (bdP F box)) b0J z.1, wA z.2))
theorem iA3
    (hI : (ap5 a q e.iO J).domain ⊆ F.interval)
    (p : (R.oZ.interval (ap5 a q e.iO J)).Point × U) :
    Nonempty (pYT R e p) := by
  let K := ap5 a q e.iO J
  let s := bCH a q e.iO J p.1
  let T := a + s.val / q
  have hT : T = p.1.val := caW q e.iO a p.1.val
  obtain ⟨b, y, δ, hδ, hv⟩ := e.aAZ s.val s.property p.2.val p.2.property
  obtain ⟨hb0, hbase⟩ := hv s.val s.property (by simpa using hδ)
  have cTK : p.1.val ∈ (F.box b).interval := hT ▸ hb0
  obtain ⟨O, hO, hOb⟩ := (F.box b).bi9
  have hopen : IsOpen {t : K.domain | t.val ∈ (F.box b).interval} := by
    have he : {t : K.domain | t.val ∈ (F.box b).interval} =
        (Subtype.val : K.domain → ℝ) ⁻¹' O := by
      ext t
      simp only [hOb, mem_ofPred_eq, mem_inter_iff, mem_preimage, hI t.property, true_and]
    rw [he]
    exact hO.preimage continuous_subtype_val
  obtain ⟨L, hK, htL, ho, hLb⟩ := p1E K p.1
    (hopen.mem_nhds cTK)
  have hb : L.domain ⊆ (bdP F b).domain := fun t ht => hLb ⟨t, ht⟩
  let f := f0b e s
  let k : U → (F.box b).carrier.carrier := (F.box b).inverse T hb0 ∘ f
  have hfx : f p.2 ∈ range ((F.box b).forward T hb0) := ⟨y, hbase.symm⟩
  have hrange := ((F.box b).az5 T hb0).isOpen_range
  have iJ : ∀ᶠ z in 𝓝 p.2, f z ∈ range ((F.box b).forward T hb0) :=
    (jYy e s p.2).continuousAt (hrange.mem_nhds hfx)
  have hk : Qr (𝓡 3) (𝓡 3) ∞ k p.2 :=
    ((F.box b).yF T hb0 |>.contMDiffAt (hrange.mem_nhds hfx)).comp p.2
      (jYy e s p.2)
  have iBP : (F.box b).forward T hb0 ∘ k =ᶠ[𝓝 p.2] f := by
    filter_upwards [iJ] with z hz
    exact (F.box b).z7 T hb0 hz
  have fUZ := iBP.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  rw [mfderiv_comp p.2 ((F.box b).aa6 T hb0 (k p.2) |>.mdifferentiableAt
    (by simp)) (hk.mdifferentiableAt (by simp))] at fUZ
  have hinj : Injective (mfderiv (𝓡 3) (𝓡 3) k p.2) := by
    intro v w hvw
    apply pYP e s p.2
    have hv' := congrArg (fun d : Qc (𝓡 3) p.2 →L[ℝ]
      Qc (𝓡 3) (f p.2) => d v) fUZ
    have hw' := congrArg (fun d : Qc (𝓡 3) p.2 →L[ℝ]
      Qc (𝓡 3) (f p.2) => d w) fUZ
    exact hv'.symm.trans ((congrArg (mfderiv (𝓡 3) (𝓡 3)
      ((F.box b).forward T hb0) (k p.2)) hvw).trans hw')
  refine ⟨⟨L, hK, htL, ho, b, hb, k, hk, hinj, ?_⟩⟩
  filter_upwards [continuous_snd.continuousAt iJ] with z hz
  let γ := ytw R e hI z.2
  let η := ma6 (cKo F R b).toa7V (k z.2)
  have hTK : T ∈ K.domain := ⟨s.val, s.property, rfl⟩
  have hstart : γ.curve ⟨T, hTK⟩ = η.curve ⟨T, hb0⟩ :=
    (dUR R e s z.2).trans
      (congrArg (fun w => (⟨T, w⟩ : F.point)) ((F.box b).z7 T hb0 hz).symm)
  exact R.compatible.jZd K (bdP F b) γ η T hTK hb0 hstart
    z.1.val (hK z.1.property) (hb z.1.property)
end PoincareMT.aDq.l9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Function
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
variable {F : uO.{u}} {C : l5.{u}}
  {a q : ℝ} {J : mO} {U : TopologicalSpace.Opens C.carrier}
  (e : abI F C a q J.domain U)
theorem yjP [Nonempty U] (s : J.domain) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (f0b e s) := by
  apply oNF (jYy e s)
  · intro x y hxy
    apply Subtype.ext
    have h := congrArg (e.inverse s.val s.property) hxy
    exact (e.tA s.val s.property x.property).symm.trans
      (h.trans (e.tA s.val s.property y.property))
  · intro x
    let L : Qa ℝ (Fin 3) ≃ₗ[ℝ] Qa ℝ (Fin 3) :=
      LinearEquiv.ofInjectiveEndo
        (mfderiv (𝓡 3) (𝓡 3) (f0b e s) x).toLinearMap
        (pYP e s x)
    exact L.bijective
theorem yjQ [Nonempty U] (s : J.domain) :
    IsOpen (e.forward s.val s.property '' U) := by
  have heq : range (f0b e s) = e.forward s.val s.property '' U := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [← heq]
  exact (yjP e s).isOpen_range
theorem yjR (s : J.domain) (x : U) :
    Qr (𝓡 3) (𝓡 3) ∞ (e.inverse s.val s.property)
      (e.forward s.val s.property x.val) := by
  let : Nonempty U := ⟨x⟩
  exact (e.yF s.val s.property _ (mem_image_of_mem _ x.property)).contMDiffAt
    ((yjQ e s).mem_nhds (mem_image_of_mem _ x.property))
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.Proofs.wI
def fYi (F : kW.{u}) (t : ℝ)
    (hT : t ∈ F.lG) [Nonempty (F.slice t).carrier] (R : ℝ) :
    Set (F.slice t).carrier :=
  (⋃ i : Fin (F.event t hT).w6,
    (F.metric t).ball ((F.event t hT).caps i).tip (R * F.parameters.h t))ᶜ
theorem jUI
    (F : kW.{u}) (t : ℝ) (hT : t ∈ F.lG)
    [Nonempty (F.slice t).carrier] {R : ℝ}
    (hR : F.n5.s9.radius + 5 < R) :
    Qp (fYi F t hT R) ∧
      fYi F t hT R ⊆ aUP F t := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : (F.slice t).carrier → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let : EMetricSpace (F.slice t).carrier := .ofRiemannianMetric (𝓡 3) (F.slice t).carrier
  have hopen : IsOpen (⋃ i : Fin (F.event t hT).w6,
      (F.metric t).ball ((F.event t hT).caps i).tip (R * F.parameters.h t)) := by
    apply isOpen_iUnion
    intro i
    change IsOpen {x | edist ((F.event t hT).caps i).tip x <
      ENNReal.ofReal (R * F.parameters.h t)}
    exact isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have hcompact : Qp (fYi F t hT R) :=
    (F.aLV t (F.aiI hT)).of_isClosed_subset
      hopen.isClosed_compl (subset_univ _)
  refine ⟨hcompact, ?_⟩
  intro x hx hT'
  have hh : 0 < F.parameters.h t :=
    F.parameters.h_pos t (F.ao7 (F.aiI hT))
  have aja : 0 < R := by linarith [F.n5.s9.radius_pos]
  have cSu : x ∉ ⋃ i : Fin (F.event t hT).w6, ((F.event t hT).caps i).carrier := by
    intro hcap
    obtain ⟨i, hi⟩ := mem_iUnion.mp hcap
    have o9 := ((F.event t hT).caps i).bTI hi
    apply hx
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    change (F.metric t).edist ((F.event t hT).caps i).tip x <
      ENNReal.ofReal (R * F.parameters.h t)
    apply o9.trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos aja hh)).mpr
    nlinarith
  have hclosed : IsClosed
      (⋃ i : Fin (F.event t hT).w6, ((F.event t hT).caps i).carrier) :=
    isClosed_iUnion_of_finite (fun i => ((F.event t hT).caps i).cBG.isClosed)
  have hret : (⋃ i : Fin (F.event t hT).w6, ((F.event t hT).caps i).carrier)ᶜ ⊆
      (F.event t hT).at5 := by
    intro z hz
    have hcover : z ∈ (F.event t hT).at5 ∪
        ⋃ i : Fin (F.event t hT).w6, ((F.event t hT).caps i).carrier := by
      rw [(F.event t hT).b13]
      exact mem_univ z
    exact hcover.resolve_right hz
  apply interior_mono hret
  rw [hclosed.isOpen_compl.interior_eq]
  exact cSu
theorem l0t
    {F : kW.{u}} {W : al9 F}
    (H : apc W) {t : ℝ} (ht : t ∈ H.generalized.interval)
    {K : Set (F.slice t).carrier} (hK : Qp K)
    (l7 : K ⊆ aUP F t) :
    Qp ((fun x => (⟨t, H.history.inverse t ht x⟩ : H.generalized.point)) '' K) ∧
      ∀ y : (H.generalized.slice t).carrier, H.history.forward t ht y ∈ K →
        (⟨t, y⟩ : H.generalized.point) ∈
          (fun x => (⟨t, H.history.inverse t ht x⟩ : H.generalized.point)) '' K := by
  have hrange : K ⊆ range (H.history.forward t ht) := by
    rwa [H.b2n t ht]
  have hcont : Qw (fun x =>
      (⟨t, H.history.inverse t ht x⟩ : H.generalized.point)) K :=
    (H.generalized.dBs t).continuous.comp_continuousOn
      ((H.history.yF t ht).continuousOn.mono hrange)
  refine ⟨hK.image_of_continuousOn hcont, ?_⟩
  intro y hy
  refine ⟨H.history.forward t ht y, hy, ?_⟩
  dsimp only
  rw [H.history.tA t ht y]
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT.Proofs.M12
export PoincareMT.aDq.l9 (boH)
end PoincareMT.Proofs.M12
namespace PoincareMT.Proofs.M12
export PoincareMT.aDq.l9 (eO2)
end PoincareMT.Proofs.M12
namespace PoincareMT
structure cnN {F : kW.{u}}
    (W : al9 F) where
  history : apc W
  geometry : Proofs.M12.boH history.generalized
theorem aBn.jUF (P : aBn.{u})
    {F : kW.{u}} (W : al9 F) :
    Nonempty (cnN W) := by
  obtain ⟨H⟩ := P.dpz F W
  obtain ⟨G⟩ := Proofs.M12.eO2 H.generalized P.m11 P.m12
  exact ⟨⟨H, G⟩⟩
theorem rJ.pYo
    {F : kW.{u}} {C : l5.{u}}
    {T r : ℝ} {U : Set C.carrier} (hr : 0 < r)
    (e : rJ F C T 1 (Icc (-r ^ 2) 0) U) : 0 < T := by
  have ht := F.ao7 (e.afN
    ⟨-r ^ 2, ⟨le_rfl, neg_nonpos.mpr (sq_nonneg r)⟩, rfl⟩)
  simp only [div_one, mem_Ici] at ht
  nlinarith [sq_pos_of_pos hr]
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
open PoincareMT.aaH
namespace PoincareMT.M45
open PoincareMT.M04
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem lk4
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J) (x : M) :
    let D := F.connection t
    let b := (F.metric t).orthonormalBasis x
    let d := Module.finrank ℝ (TangentSpace (𝓡 n) x)
    HasDerivAt (fun s => ((F.connection s).iQ x) ^ 2)
      (2 * c0w (F.metric t) D.wX
          (D.agS D.wX) x +
        4 * (∑ a : Fin 4 → Fin d,
          D.wX x (fun i => b (a i)) *
            cgd D x (fun i => b (a i)))) t := by
  classical
  let D := F.connection t
  let b := (F.metric t).orthonormalBasis x
  let d := Module.finrank ℝ (TangentSpace (𝓡 n) x)
  let P : (Fin 4 → TangentSpace (𝓡 n) x) → ℝ := fun v =>
    D.agS D.wX x v +
      D.aMV x (v 0) (v 1) (v 2) (v 3)
  have htime (v : Fin 4 → TangentSpace (𝓡 n) x) :
      HasDerivAt (fun s => (F.connection s).wX x v) (P v) t := by
    have lk5 : ![v 0, v 1, v 2, v 3] = v := by
      funext i
      fin_cases i <;> rfl
    have hv := (F.ffD t (interior_subset ht) x
      (v 0) (v 1) (v 2) (v 3)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
    simpa only [aO.wX, P, D, lk5] using hv
  have hnorm := lho F
    (fun s => (F.connection s).wX)
    (fun s => isSmoothCovariantTensor_riemannEvaluation (F.connection s)) ht x P htime
  change HasDerivAt (fun s => ((F.connection s).aah 0 x) ^ 2)
    _ t at hnorm
  simp only [aO.aXU] at hnorm
  apply hnorm.congr_deriv
  change
    2 * (∑ a : Fin 4 → Fin d,
      D.wX x (fun i => b (a i)) *
        (D.agS D.wX x (fun i => b (a i)) +
          D.aMV x (b (a 0)) (b (a 1)) (b (a 2)) (b (a 3)))) +
      2 * (∑ j : Fin 4, ∑ a : Fin 4 → Fin d, ∑ l : Fin d,
        D.e4 x (b (a j)) (b l) *
          D.wX x (fun i => b (a i)) *
          D.wX x (fun i => b (Function.update a j l i))) = _
  have bCc (a : Fin 4 → Fin d) (j : Fin 4) (l : Fin d) :
      Function.update (fun i => b (a i)) j (b l) =
        (fun i => b (Function.update a j l i)) := (Function.comp_update b a j l).symm
  have a2z (a : Fin 4 → Fin d) :
      D.aMV x (b (a 0)) (b (a 1)) (b (a 2)) (b (a 3)) =
        2 * cgd D x (fun i => b (a i)) -
          ∑ j : Fin 4, ∑ l : Fin d,
            D.e4 x (b (a j)) (b l) *
              D.wX x (fun i => b (Function.update a j l i)) := by
    have h := lk2 D x (fun i => b (a i))
    change _ = 2 * cgd D x (fun i => b (a i)) -
      ∑ j : Fin 4, ∑ l : Fin d, D.e4 x (b (a j)) (b l) *
        D.wX x (Function.update (fun i => b (a i)) j (b l)) at h
    simpa only [bCc] using h
  simp_rw [a2z]
  have hsum :
      (∑ a : Fin 4 → Fin d,
        D.wX x (fun i => b (a i)) *
          (∑ j : Fin 4, ∑ l : Fin d,
            D.e4 x (b (a j)) (b l) *
              D.wX x (fun i => b (Function.update a j l i)))) =
      ∑ j : Fin 4, ∑ a : Fin 4 → Fin d, ∑ l : Fin d,
        D.e4 x (b (a j)) (b l) *
          D.wX x (fun i => b (a i)) *
          D.wX x (fun i => b (Function.update a j l i)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro l _
    ring
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsum]
  have hB :
      (∑ a : Fin 4 → Fin d,
        D.wX x (fun i => b (a i)) *
          (2 * cgd D x (fun i => b (a i)))) =
      2 * (∑ a : Fin 4 → Fin d,
        D.wX x (fun i => b (a i)) *
          cgd D x (fun i => b (a i))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  simp only [c0w]
  rw [hB]
  ring
theorem lk6
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J) (x : M) :
    derivWithin (fun s => ((F.connection s).iQ x) ^ 2) J t ≤
      (F.connection t).laplacian
        (fun y => ((F.connection t).iQ y) ^ 2) x +
        16 * ((F.connection t).iQ x) ^ 3 := by
  have hconv : Convex ℝ J := F.interval.convex
  have hne : (interior J).Nonempty :=
    hconv.nontrivial_iff_nonempty_interior.mp F.nontrivial
  have hderiv := (lk4 F ht x).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_convex hconv hne t (interior_subset ht))
  have cGC := lhp (D := F.connection t)
    (isSmoothCovariantTensor_riemannEvaluation (F.connection t)) x
  change (F.connection t).laplacian
      (fun y => ((F.connection t).aah 0 y) ^ 2) x = _ at cGC
  simp only [aO.aXU] at cGC
  have aQ9 := lk3 (F.connection t) x
  dsimp only at hderiv aQ9
  nlinarith [sq_nonneg ((F.metric t).acp
    ((F.connection t).j7 (F.connection t).wX) x)]
theorem jAS (F : bY n M J) (x : M) :
    Qt ℝ ∞ (fun s => ((F.connection s).iQ x) ^ 2) J := by
  have sO : Qq 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun s : ℝ => (s, x)) := contMDiff_id.prodMk contMDiff_const
  have h := (contMDiffOn_flow_curvatureDerivativeEnergy F 0).comp sO.contMDiffOn
    (show MapsTo (fun s : ℝ => (s, x)) J (J ×ˢ univ) from
      fun _ hs => ⟨hs, mem_univ x⟩)
  simpa only [Function.comp_def, aO.aXU] using h.contDiffOn
theorem lk7 (F : bY n M J) (x : M) :
    Qw
      (fun t => (F.connection t).laplacian
          (fun y => ((F.connection t).iQ y) ^ 2) x +
        16 * ((F.connection t).iQ x) ^ 3) J := by
  have hE : Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ((F.connection p.1).iQ p.2) ^ 2)
      (J ×ˢ univ) := by
    simpa only [aO.aXU] using
      contMDiffOn_flow_curvatureDerivativeEnergy F 0
  have sO : Qw (fun t : ℝ => (t, x)) J :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hmaps : MapsTo (fun t : ℝ => (t, x)) J (J ×ˢ univ) :=
    fun _ ht => ⟨ht, mem_univ x⟩
  have bgJ := (eOj F hE).comp sO hmaps
  have l6w := hE.continuousOn.comp sO hmaps
  have hN : Qw (fun t => (F.connection t).iQ x) J := by
    apply l6w.sqrt.congr
    intro t _
    exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
  exact bgJ.add ((hN.pow 3).const_mul 16)
theorem idq
    (F : bY n M J) {t : ℝ} (ht : t ∈ J) (x : M) :
    derivWithin (fun s => ((F.connection s).iQ x) ^ 2) J t ≤
      (F.connection t).laplacian
        (fun y => ((F.connection t).iQ y) ^ 2) x +
        16 * ((F.connection t).iQ x) ^ 3 := by
  have hconv : Convex ℝ J := F.interval.convex
  have hne : (interior J).Nonempty :=
    hconv.nontrivial_iff_nonempty_interior.mp F.nontrivial
  have hdense : J ⊆ closure (interior J) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure
  have hderiv := (jAS F x).continuousOn_derivWithin
    (uniqueDiffOn_convex hconv hne) (by simp)
  exact ContinuousWithinAt.closure_le (hdense ht)
    ((hderiv t ht).mono interior_subset)
    (((lk7 F x) t ht).mono interior_subset)
    (fun s hs => lk6 F hs x)
end PoincareMT.M45
end
section
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace PoincareMT.adY
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem pDL (N : d9 g) {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (a / N.connection.aF N.center) = Real.sqrt a * N.scale := by
  rw [← lU7 N, Real.sqrt_div ha, Real.sqrt_sq (inv_pos.mpr N.iO).le,
    div_eq_mul_inv, inv_inv]
theorem lU8 (g₀ : k5)
    (N : d9 g) (j8 : aoH g₀ < N.epsilon⁻¹)
    (cQ : N.epsilon < 1 / 200) {C : ℝ} (hC : 0 ≤ C) (q : ℝ)
    {r : ℝ} (hr : 0 < r) (y : azR.{u} g₀ (apN g₀ N.epsilon)) :
    ENNReal.ofReal (Real.sqrt ((1 - 6 * N.epsilon) * Real.exp (-2 * C * N.epsilon)) *
        N.scale * acJ g₀ ‖asw g₀ _ y‖) ≤
      (a0X g₀ N j8 C q (1 - 6 * N.epsilon) r N.aiy
        (b6T N cQ) hr).edist
          (chF g₀ (cCd g₀ N)) y ∧
      (a0X g₀ N j8 C q (1 - 6 * N.epsilon) r N.aiy
        (b6T N cQ) hr).edist
          (chF g₀ (cCd g₀ N)) y ≤
      ENNReal.ofReal (Real.sqrt (1 + 6 * N.epsilon) *
        N.scale * acJ g₀ ‖asw g₀ _ y‖) := by
  let G := a0X g₀ N j8 C q (1 - 6 * N.epsilon) r N.aiy
    (b6T N cQ) hr
  have aam : 0 < (1 - 6 * N.epsilon) * Real.exp (-2 * C * N.epsilon) :=
    mul_pos (b6T N cQ) (Real.exp_pos _)
  have j4 : 0 < 1 + 6 * N.epsilon := by have := N.epsilon_pos; positivity
  constructor
  · have hbound := xjQ g₀ (cCd g₀ N) G
      (div_pos aam N.aiy) (fun z v => ?_) y
    · rw [pDL N aam.le] at hbound
      exact hbound
    · rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ N.aiy).mpr
      have hb := (pDM g₀ N j8 cQ hC q hr z v).1
      exact hb.trans_eq (mul_comm _ _)
  · have hbound := xjR g₀ (cCd g₀ N) G
      (div_pos j4 N.aiy) (fun z v => ?_) y
    · rw [pDL N j4.le] at hbound
      exact hbound
    · rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ N.aiy).mpr
      have hb := (pDM g₀ N j8 cQ hC q hr z v).2
      exact (mul_comm _ _).trans_le hb
theorem xeO (g₀ : k5)
    (N : d9 g) (j8 : aoH g₀ < N.epsilon⁻¹)
    (cQ : N.epsilon < 1 / 200) {C : ℝ} (hC : 0 ≤ C) (q : ℝ)
    {r : ℝ} (hr : 0 < r)
    (hsize : N.epsilon ≤ 1 / (aoH g₀ * (6 + 2 * C))) :
    (a0X g₀ N j8 C q (1 - 6 * N.epsilon) r N.aiy
        (b6T N cQ) hr).ball
      (chF g₀ (cCd g₀ N))
      (N.scale * (g₀.s9.radius + 3)) ⊆
        bcF g₀ (apN g₀ N.epsilon) ''
          g₀.metric.ball 0 (aoH g₀) ∧
      bcF g₀ (apN g₀ N.epsilon) ''
          g₀.metric.ball 0 (aoH g₀) ⊆
        (a0X g₀ N j8 C q (1 - 6 * N.epsilon) r N.aiy
          (b6T N cQ) hr).ball
        (chF g₀ (cCd g₀ N))
        (N.scale * (g₀.s9.radius + 5)) := by
  let A := aoH g₀
  let beta := (1 - 6 * N.epsilon) * Real.exp (-2 * C * N.epsilon)
  let R := fun y : azR.{u} g₀ (apN g₀ N.epsilon) =>
    acJ g₀ ‖asw g₀ _ y‖
  have hA : 1 < A := by dsimp [A, aoH]; linarith [g₀.s9.radius_pos]
  have dOf := xjS hA hC N.epsilon_pos.le
    (b6T N cQ) hsize
  change A - 1 < Real.sqrt beta * A ∧ Real.sqrt (1 + 6 * N.epsilon) * A < A + 1 at dOf
  have aam : 0 < beta :=
    mul_pos (b6T N cQ) (Real.exp_pos _)
  have j4 : 0 < 1 + 6 * N.epsilon := by have := N.epsilon_pos; positivity
  have hinner : g₀.s9.radius + 3 = A - 1 := by dsimp [A, aoH]; ring
  have o9 : g₀.s9.radius + 5 = A + 1 := by dsimp [A, aoH]; ring
  rw [xjI g₀ _ (eb5 g₀)
    (le_add_of_nonneg_right (inv_pos.mpr N.epsilon_pos).le), hinner, o9]
  constructor
  · intro y hy
    change R y < A
    have hlo := (lU8 g₀ N j8 cQ hC q hr y).1
    have hpos : 0 < N.scale * (A - 1) := mul_pos N.iO (sub_pos.mpr hA)
    have hlt : Real.sqrt beta * N.scale * R y < N.scale * (A - 1) :=
      (ENNReal.ofReal_lt_ofReal_iff hpos).mp (hlo.trans_lt hy)
    by_contra hnot
    have hge := le_of_not_gt hnot
    have hR := mul_le_mul_of_nonneg_left hge
      (mul_nonneg (Real.sqrt_nonneg beta) N.iO.le)
    have aby := mul_lt_mul_of_pos_left dOf.1 N.iO
    nlinarith
  · intro y hy
    change R y < A at hy
    change _ < ENNReal.ofReal (N.scale * (A + 1))
    apply lt_of_le_of_lt (lU8 g₀ N j8 cQ hC q hr y).2
    apply ENNReal.ofReal_lt_ofReal_iff (mul_pos N.iO (by linarith)) |>.mpr
    have hR := mul_lt_mul_of_pos_left hy
      (mul_pos (Real.sqrt_pos.mpr j4) N.iO)
    have aby := mul_lt_mul_of_pos_left dOf.2 N.iO
    nlinarith
end PoincareMT.adY
end
section
open Set
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.M32
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "V" => n6
noncomputable def exG (tau : ℝ) (kB : tau < 1) : V ≃L[ℝ] V :=
  (ContinuousLinearEquiv.refl ℝ E2).prodCongr
    (LinearEquiv.smulOfNeZero ℝ ℝ (Real.sqrt (1 - tau))
      (Real.sqrt_pos.mpr (sub_pos.mpr kB)).ne').toContinuousLinearEquiv
private theorem l3m (tau : ℝ) (kB : tau < 1) (p : V) :
    exG tau kB p = (p.1, Real.sqrt (1 - tau) * p.2) := by
  rfl
theorem l3n (tau : ℝ) (q : aZ) (p : V) :
    ab6 tau (chartAt E2 q) p =
      Matrix.diagonal ![(1 - tau) * (32 / (‖p.1‖ ^ 2 + 4) ^ 2),
        (1 - tau) * (32 / (‖p.1‖ ^ 2 + 4) ^ 2), 1] := by
  ext i j
  rw [bS4]
  fin_cases i <;> fin_cases j <;>
    simp [oK, Matrix.diagonal,
      EuclideanSpace.basisFun, EuclideanSpace.inner_single_left] <;> ring
private noncomputable def iyE (p : V) : ℝ :=
  32 / (‖p.1‖ ^ 2 + 4) ^ 2
private theorem xTF (p : V) :
    HasFDerivAt iyE
      ((-128 / (‖p.1‖ ^ 2 + 4) ^ 3) •
        (innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ E2 ℝ)) p := by
  have hn := (hasStrictFDerivAt_norm_sq p.1).hasFDerivAt.comp p hasFDerivAt_fst
  have hne : ‖p.1‖ ^ 2 + 4 ≠ 0 := ne_of_gt (by positivity)
  have hi := (hasFDerivAt_inv (pow_ne_zero 2 hne)).comp p ((hn.add_const 4).pow 2)
  have hd := hi.const_smul (32 : ℝ)
  have hfun : iyE =
      (32 : ℝ) • ((fun x : ℝ => x⁻¹) ∘ fun y : V => (‖y.1‖ ^ 2 + 4) ^ 2) := by
    funext y
    simp [iyE, div_eq_mul_inv]
  rw [hfun]
  refine hd.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [ContinuousLinearMap.comp_apply, smul_eq_mul]
  field_simp
  ring
private theorem lMi
    (tau : ℝ) (q : aZ) (p v : V) (i j : Fin 3) :
    fderiv ℝ (fun y => ab6 tau (chartAt E2 q) y i j) p v =
      (1 - tau) * ((-128 / (‖p.1‖ ^ 2 + 4) ^ 3) * inner ℝ p.1 v.1 *
        inner ℝ (oK i).1 (oK j).1) := by
  have heq : (fun y => ab6 tau (chartAt E2 q) y i j) =
      fun y => (1 - tau) * (iyE y *
        inner ℝ (oK i).1 (oK j).1) +
        (oK i).2 * (oK j).2 := by
    funext y
    rw [bS4]
    dsimp [iyE]
    ring
  have hd := (((xTF p).mul_const
    (inner ℝ (oK i).1 (oK j).1)).const_mul
      (1 - tau)).add_const
        ((oK i).2 * (oK j).2)
  rw [heq]
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    congrArg (fun L : V →L[ℝ] ℝ => L v) hd.fderiv
private theorem gE5 {tau : ℝ} (kB : tau < 1)
    (q : aZ) (p : V) :
    (ab6 tau (chartAt E2 q) p)⁻¹ =
      Matrix.diagonal ![((1 - tau) * (32 / (‖p.1‖ ^ 2 + 4) ^ 2))⁻¹,
        ((1 - tau) * (32 / (‖p.1‖ ^ 2 + 4) ^ 2))⁻¹, 1] := by
  have htime : 1 - tau ≠ 0 := (sub_pos.mpr kB).ne'
  have hden : ‖p.1‖ ^ 2 + 4 ≠ 0 := ne_of_gt (by positivity)
  apply Matrix.inv_eq_left_inv
  rw [l3n, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal, htime, mul_assoc] <;> field_simp [hden]
set_option maxHeartbeats 800000 in
theorem pPZ {tau : ℝ} (kB : tau < 1)
    (q : aZ) (p : V) (a b d : Fin 3) :
    akc tau (chartAt E2 q) p a b d =
      akc 0 (chartAt E2 q) p a b d := by
  have hne : ‖p.1‖ ^ 2 + 4 ≠ 0 := ne_of_gt (by positivity)
  have htime : 1 - tau ≠ 0 := (sub_pos.mpr kB).ne'
  unfold akc
  simp only [gE5 kB,
    gE5 (tau := 0) (by norm_num), lMi]
  fin_cases a <;> fin_cases b <;> fin_cases d <;>
    simp [Matrix.diagonal, oK, EuclideanSpace.basisFun,
      real_inner_comm] <;> field_simp [hne, htime]
private theorem pP0 {r : ℕ}
    (d : Fin 3 → ℝ) (a b : Fin r → Fin 3) :
    (∏ i, Matrix.diagonal d (a i) (b i)) = if a = b then ∏ i, d (a i) else 0 := by
  classical
  by_cases hab : a = b
  · subst b
    simp [Matrix.diagonal]
  · rw [if_neg hab]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Matrix.diagonal, hi])
theorem dEi {tau : ℝ} (kB : tau < 1)
    {r : ℕ} (q : aZ) (z : ℝ) (T : (Fin r → Fin 3) → ℝ) :
    akP tau (chartAt E2 q) (0, z) T =
      ∑ a, (∏ i, (![(2 * (1 - tau))⁻¹, (2 * (1 - tau))⁻¹, 1] : Fin 3 → ℝ) (a i)) *
        (T a) ^ 2 := by
  classical
  have hcenter : (ab6 tau (chartAt E2 q) (0, z))⁻¹ =
      Matrix.diagonal ![(2 * (1 - tau))⁻¹, (2 * (1 - tau))⁻¹, 1] := by
    rw [gE5 kB]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal, mul_comm]
  unfold akP
  rw [hcenter]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single a]
  · rw [pP0, if_pos rfl]
    ring
  · intro b _ hba
    rw [pP0, if_neg (Ne.symm hba), zero_mul, zero_mul]
  · simp
theorem l3o {tau : ℝ} (kB : tau ∈ Icc (-1) 0) :
    ‖(exG tau (lt_of_le_of_lt kB.2 zero_lt_one) : V →L[ℝ] V)‖ ≤ 2 ∧
      (∀ i : Fin 3,
        exG tau (lt_of_le_of_lt kB.2 zero_lt_one)
            (oK i) =
          (if i = 2 then Real.sqrt (1 - tau) else 1) • oK i) ∧
      ∀ (q : aZ) (z : ℝ) (p : V) (i j : Fin 3),
        ((1 - tau)⁻¹ * (if i = 2 then Real.sqrt (1 - tau) else 1) *
          (if j = 2 then Real.sqrt (1 - tau) else 1)) *
          ab6 tau (chartAt E2 q)
            ((0, z) + exG tau
              (lt_of_le_of_lt kB.2 zero_lt_one) p) i j =
          ab6 0 (chartAt E2 q) p i j := by
  have ha : 0 < 1 - tau := by linarith [kB.2]
  have yT : Real.sqrt (1 - tau) ≤ 2 := by
    have hs := Real.sq_sqrt ha.le
    have hn := Real.sqrt_nonneg (1 - tau)
    nlinarith [kB.1]
  refine ⟨?_, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro p
    change ‖exG tau (lt_of_le_of_lt kB.2 zero_lt_one) p‖ ≤ 2 * ‖p‖
    rw [l3m]
    change max ‖p.1‖ ‖Real.sqrt (1 - tau) * p.2‖ ≤ 2 * max ‖p.1‖ ‖p.2‖
    apply max_le
    · have h := le_max_left ‖p.1‖ ‖p.2‖
      have hn : 0 ≤ max ‖p.1‖ ‖p.2‖ := (norm_nonneg _).trans h
      linarith
    · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul_of_nonneg_right yT (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  · intro i
    rw [l3m]
    fin_cases i <;> simp [oK]
  · intro q z p i j
    rw [l3n, l3n,
      l3m]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal, ha.ne', mul_assoc]
    field_simp
    nlinarith [Real.sq_sqrt ha.le]
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 1600000
set_option maxSynthPendingDepth 3
open Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.M32
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
private noncomputable def dU6 {n : ℕ} (u v : E n) :
    (E n →L[ℝ] E n →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (E n →L[ℝ] ℝ) u)
private theorem pQj {n : ℕ} (h : RiemannianMetric n (E n)) (x : E n)
    (u v : E n) {r : ℕ} :
    iteratedFDeriv ℝ r (fun y => h.inner y u v) x =
      (dU6 u v).compContinuousMultilinearMap
        (iteratedFDeriv ℝ r h.jd x) := by
  have hfun : (fun y => h.inner y u v) = dU6 u v ∘ h.jd := rfl
  rw [hfun]
  exact (dU6 u v).iteratedFDeriv_comp_left (h.afL x)
    (by exact_mod_cast le_top)
theorem jVR {n : ℕ}
    {g : RiemannianMetric n (E n)} (D : aO g) (x : E n)
    {alpha : ℝ} (aal : 0 < alpha) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ (h : RiemannianMetric n (E n)) (D' : aO h),
      (∀ j : ℕ, j ≤ 4 → ‖iteratedFDeriv ℝ j h.jd x -
        iteratedFDeriv ℝ j g.jd x‖ < delta) →
      |D'.laplacian D'.aF x - D.laplacian D.aF x| < alpha := by
  classical
  let b : Module.Basis (Fin n) ℝ (E n) := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  obtain ⟨δ, hδ, adh⟩ :=
    aO.jVR D x b aal
  let C : ℝ := ∑ i, ∑ j, ‖dU6 (b i) (b j)‖
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hC (i j : Fin n) : ‖dU6 (b i) (b j)‖ ≤ C :=
    (Finset.single_le_sum (f := fun j => ‖dU6 (b i) (b j)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖dU6 (b i) (b j)‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  refine ⟨δ / (C + 1), div_pos hδ (by linarith), ?_⟩
  intro h D' qO
  apply adh h D'
  intro r hr i j
  rw [pQj, pQj]
  have hsub : (dU6 (b i) (b j)).compContinuousMultilinearMap
        (iteratedFDeriv ℝ r h.jd x) -
      (dU6 (b i) (b j)).compContinuousMultilinearMap
        (iteratedFDeriv ℝ r g.jd x) =
      (dU6 (b i) (b j)).compContinuousMultilinearMap
        (iteratedFDeriv ℝ r h.jd x -
          iteratedFDeriv ℝ r g.jd x) := by
    ext m
    simp
  rw [hsub]
  calc ‖(dU6 (b i) (b j)).compContinuousMultilinearMap
          (iteratedFDeriv ℝ r h.jd x -
            iteratedFDeriv ℝ r g.jd x)‖
      ≤ ‖dU6 (b i) (b j)‖ * ‖iteratedFDeriv ℝ r h.jd x -
            iteratedFDeriv ℝ r g.jd x‖ :=
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ C * (δ / (C + 1)) :=
        mul_le_mul (hC i j) (qO r hr).le (norm_nonneg _) hC0
    _ < δ := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
section xYI
variable {F : uO.{u}} {T epsilon : ℝ}
  {E : awo F T}
theorem gI2 (horn : apt E epsilon)
    (K : Set (E.extended.slice T).carrier) (hK : Qp K) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧
      ∀ s : aZ, ∀ t : ℝ, b < t → t < 1 →
        horn.parameterization (s, t) ∉ K := by
  let A : Set (aZ × Set.Ico (0 : ℝ) 1) :=
    {z | horn.parameterization (z.1, (z.2 : ℝ)) ∈ K}
  have hA : Qp A := horn.proper K hK
  by_cases hne : A.Nonempty
  · obtain ⟨z, hz, hmax⟩ := hA.exists_isMaxOn hne
      (continuous_subtype_val.comp continuous_snd).continuousOn
    refine ⟨z.2, z.2.property.1, z.2.property.2, ?_⟩
    intro s t hzt ht hx
    have hmem : (s, ⟨t, ⟨z.2.property.1.trans hzt.le, ht⟩⟩) ∈ A := hx
    exact (not_le_of_gt hzt) (hmax hmem)
  · refine ⟨0, le_rfl, by norm_num, ?_⟩
    intro s t ht ht1 hx
    exact hne ⟨(s, ⟨t, ⟨ht.le, ht1⟩⟩), hx⟩
theorem xYJ (horn : apt E epsilon)
    (b : ℝ) (hb : b < 1)
    (K : Set (E.extended.slice T).carrier) (hK : Qp K) :
    ¬ horn.parameterization '' (Set.univ ×ˢ Set.Ioo b 1) ⊆ K := by
  obtain ⟨c, _, hc1, hc⟩ := gI2 horn K hK
  obtain ⟨t, ht, ht1⟩ := exists_between (max_lt hb hc1)
  have aaW : (Metric.sphere (0 : Qa ℝ (Fin 3)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨s, hs⟩ := aaW
  let p : aZ := ⟨s, hs⟩
  intro hsub
  exact hc p t ((le_max_right b c).trans_lt ht) ht1
    (hsub ⟨(p, t), ⟨Set.mem_univ _, (le_max_left b c).trans_lt ht, ht1⟩, rfl⟩)
end xYI
section xYK
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qk M] [Qs M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T epsilon : ℝ}
  {H : zX F T M}
theorem pRs (Q : arM H)
    (horn : apt Q.extension epsilon) (q : ℝ) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧
      ∀ s : aZ, ∀ t : ℝ, b < t → t < 1 →
        q < (Q.extension.extended.connection T).aF
          (horn.parameterization (s, t)) := by
  obtain ⟨b, hb0, hb1, hb⟩ := gI2 horn _
    (l3V Q q)
  exact ⟨b, hb0, hb1, fun s t ht ht1 => lt_of_not_ge (hb s t ht ht1)⟩
theorem xYL (Q : arM H)
    {delta rho : ℝ} {horn : apt Q.extension epsilon}
    {N : aIR Q.extension delta} (cut : bcK horn N rho) (q : ℝ) :
    ∃ x ∈ cut.carrier, q < (Q.extension.extended.connection T).aF x := by
  by_contra h
  push Not at h
  exact cut.chb _ (l3V Q q) h
theorem xXg (Q : arM H)
    {delta rho : ℝ} {horn : apt Q.extension epsilon}
    {N : aIR Q.extension delta} (cut : bcK horn N rho)
    {x0 : (Q.extension.extended.slice T).carrier} (hx0 : x0 ∈ closure cut.carrier)
    {q : ℝ} (hq : (Q.extension.extended.connection T).aF x0 < q) :
    ∃ x ∈ cut.carrier,
      (Q.extension.extended.connection T).aF x = q := by
  let R := (Q.extension.extended.connection T).aF
  have hR : Ql R := (Q.extension.extended.connection T).ayr
  obtain ⟨a, haq, ha⟩ := mem_closure_iff.mp hx0 {x | R x < q}
    (isOpen_lt hR continuous_const) hq
  obtain ⟨b, hb, hbq⟩ := xYL Q cut q
  have j8 : IsPreconnected cut.carrier := by
    rw [cut.arX]
    exact isPreconnected_connectedComponentIn
  exact j8.intermediate_value ha hb hR.continuousOn ⟨haq.le, hbq.le⟩
end xYK
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
noncomputable def l3y
    {F : uO.{u}} {C : l5.{u}}
    {origin scale : ℝ} {I : Set ℝ} {U V : Set C.carrier}
    (e : abI F C origin scale I U) (hVU : V ⊆ U) :
    abI F C origin scale I V where
  iO := e.iO
  forward := e.forward
  inverse := e.inverse
  aa6 s hs := (e.aa6 s hs).mono hVU
  yF s hs := (e.yF s hs).mono (Set.image_mono hVU)
  tA s hs := (e.tA s hs).mono hVU
  z7 s hs := (e.z7 s hs).mono (Set.image_mono hVU)
  embedding := e.embedding.comp
    (Topology.IsEmbedding.id.prodMap (Topology.IsEmbedding.inclusion hVU))
  aAZ s hs x hx := e.aAZ s hs x (hVU hx)
section d78
variable {F : uO.{u}} {t epsilon delta : ℝ}
private def iyS (he : 0 < epsilon) (hed : epsilon ≤ delta) :
    axX delta → axX epsilon :=
  Prod.map id (Set.inclusion (bC8 he hed))
private theorem l3N (he : 0 < epsilon) (hed : epsilon ≤ delta) :
    Topology.IsOpenEmbedding (iyS he hed) :=
  Topology.IsOpenEmbedding.id.prodMap
    (Topology.IsOpenEmbedding.inclusion _ (isOpen_Ioo.preimage continuous_subtype_val))
private def iyT (N : zS F t epsilon) (hed : epsilon ≤ delta) :
    axX delta → (F.slice t).carrier :=
  fun z => N.coordinate (iyS N.epsilon_pos hed z)
private theorem l3O (N : zS F t epsilon)
    (hed : epsilon ≤ delta) : Topology.IsOpenEmbedding (iyT N hed) :=
  N.rO.isOpenEmbedding_subtypeVal.comp
    (N.coordinate.isOpenEmbedding.comp (l3N N.epsilon_pos hed))
noncomputable def cTC (N : zS F t epsilon)
    (hed : epsilon ≤ delta) : zS F t delta := by
  let f := iyT N hed
  have hf : Topology.IsOpenEmbedding f := l3O N hed
  have hsub : Set.range f ⊆ N.carrier := by
    rintro x ⟨z, rfl⟩
    exact (N.coordinate _).property
  have hmap (z : axX delta) : f z = N.cO (z.1, (z.2 : ℝ)) :=
    N.cO_eq _
  have hinv (z : axX delta) : N.dD (f z) = (z.1, (z.2 : ℝ)) :=
    N.dD_left _
  refine {
    epsilon_pos := N.epsilon_pos.trans_le hed
    center := N.center
    aiy := N.aiy
    scale := N.scale
    iO := N.iO
    bII := N.bII
    carrier := Set.range f
    rO := hf.isOpen_range
    coordinate := hf.isEmbedding.toHomeomorph
    cO := N.cO
    cO_eq := hmap
    acz := N.acz.mono
      (Set.prod_mono subset_rfl (bC8 N.epsilon_pos hed))
    dD := N.dD
    aa3 := ?_
    dD_left := hinv
    dD_right := fun x hx => N.dD_right x (hsub hx)
    afX := N.afX.mono hsub
    lK := N.lK
    amF := N.amF
    aay := N.aay
    abQ := ?_
    alC := l3y N.alC hsub
    bWY := fun h x hx => N.bWY h x (hsub hx)
    aj0 := imW N.epsilon_pos hed
      (fun s hs => hs.2.trans_lt (by norm_num)) N.aj0 }
  · rintro x ⟨z, rfl⟩
    rw [hinv]
    exact z.2.property
  · intro x hx
    rw [N.amF] at hx
    obtain ⟨⟨s, a⟩, ⟨_, ha⟩, rfl⟩ := hx
    have ha0 : a = 0 := ha
    subst a
    have hd : 0 < delta⁻¹ := inv_pos.mpr (N.epsilon_pos.trans_le hed)
    exact ⟨(s, ⟨0, by constructor <;> linarith⟩), hmap _⟩
@[simp] theorem afko (N : zS F t epsilon)
    (hed : epsilon ≤ delta) : (cTC N hed).center = N.center := rfl
@[simp] theorem afkp (N : zS F t epsilon)
    (hed : epsilon ≤ delta) :
    (cTC N hed).lK = N.lK := rfl
@[simp] theorem afkq (N : zS F t epsilon)
    (hed : epsilon ≤ delta) : (cTC N hed).scale = N.scale := rfl
theorem jV3 (N : zS F t epsilon)
    (hed : epsilon ≤ delta) : (cTC N hed).carrier ⊆ N.carrier := by
  rintro x ⟨z, rfl⟩
  exact (N.coordinate _).property
end d78
noncomputable def jV4
    {F : uO.{u}} {T epsilon delta eta rho : ℝ}
    {E : awo F T} {horn : apt E epsilon}
    {N : aIR E delta} (cut : bcK horn N rho)
    (hde : delta ≤ eta) : bcK horn (cTC N hde) rho where
  point := cut.point
  bTh := cut.bTh
  carrier := cut.carrier
  arX := cut.arX
  cTz := cut.cTz
  ecR := cut.ecR
  dU3 := cut.dU3
  dU4 := cut.dU4
  chb := cut.chb
  ddK := cut.ddK
def pQW
    {F : uO.{u}} {T epsilon delta rho sigma : ℝ}
    {E : awo F T} {horn : apt E epsilon}
    {N : aIR E delta} (cut : bcK horn N rho)
    (hr : 0 < rho) (hrs : rho ≤ sigma) : bcK horn N sigma where
  point := cut.point
  bTh := cut.bTh
  carrier := cut.carrier
  arX := cut.arX
  cTz := cut.cTz
  ecR := cut.ecR
  dU3 := cut.dU3
  dU4 := cut.dU4
  chb := cut.chb
  ddK := cut.ddK.mono_right (by
    intro x hx
    exact hx.trans (pow_le_pow_left₀ (inv_nonneg.mpr (hr.trans_le hrs).le)
      ((inv_le_inv₀ (hr.trans_le hrs) hr).2 hrs) 2))
theorem jV5
    {F : uO.{u}} {T epsilon C rho sigma delta eta h : ℝ}
    {E : awo F T} {horn : apt E epsilon}
    (D : fnN E epsilon C rho delta horn h)
    (hC : 0 < C) (hr : 0 < rho) (hrs : rho ≤ sigma)
    (hd : 0 < delta) (hde : delta ≤ eta) :
    fnN E epsilon C sigma eta horn h where
  h_pos := D.h_pos
  ecS := D.ecS.trans (min_le_min
    (mul_le_mul hrs hde hd.le (hr.trans_le hrs).le)
    (div_le_div_of_nonneg_right hrs (by positivity)))
  gIQ := by
    intro x hx hR
    obtain ⟨N, hc, hN⟩ := D.gIQ x hx hR
    exact ⟨cTC N hde, hc,
      (jV3 N hde).trans hN⟩
  gIR := by
    obtain ⟨N, hc, hN, hR, ⟨cut⟩⟩ := D.gIR
    exact ⟨cTC N hde, hc,
      (jV3 N hde).trans hN, hR,
      ⟨pQW (jV4 cut hde) hr hrs⟩⟩
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M32
variable {F : uO.{u}} {T : ℝ}
  {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qk M] [Qs M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
private theorem xXG
    (H : zX F T M) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    F.interval ∈ 𝓝 t :=
  mem_of_superset (Ioo_mem_nhds ht.1 ht.2)
    (fun _ hs => H.dFq ⟨hs.1.le, hs.2⟩)
private theorem pRc
    (G : uO.{u}) (b : G.alS) {t : ℝ}
    (ht : t ∈ (G.box b).interval) (hI : G.interval ∈ 𝓝 t) :
    (G.box b).interval ∈ 𝓝 t := by
  obtain ⟨U, hU, heq⟩ := (G.box b).bi9
  rw [heq] at ht ⊢
  exact inter_mem hI (hU.mem_nhds ht.2)
private theorem pRd (G : uO.{u})
    (b : G.alS) {t : ℝ} (ht : t ∈ (G.box b).interval) : t ∈ G.interval := by
  obtain ⟨U, _, heq⟩ := (G.box b).bi9
  exact (heq ▸ ht).1
theorem l3X
    (jo : kD.{u})
    (H : zX F T M) (E : awo F T)
    (b : E.extended.alS) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hb : t ∈ (E.extended.box b).interval)
    (x : (E.extended.box b).carrier.carrier)
    (hx : H.r₀⁻¹ ^ 2 ≤ ((E.extended.box b).flow.connection t).aF x) :
    |((E.extended.box b).flow.connection t).laplacian
        ((E.extended.box b).flow.connection t).aF x +
      2 * ((E.extended.box b).flow.connection t).z6 x| ≤
      H.awW * ((E.extended.box b).flow.connection t).aF x ^ 2 := by
  have htF : t ∈ F.interval := H.dFq ⟨ht.1.le, ht.2⟩
  obtain ⟨a, ha, y, hay⟩ := F.bIK t
    (E.inverse t htF ((E.extended.box b).forward t hb x))
  obtain ⟨c, z, δ, hδ, lV⟩ := E.aAZ a t ha y
  obtain ⟨hc, hc_eq⟩ := lV t ha (by simpa using hδ)
  rw [E.cKa t htF, hay, E.z7] at hc_eq
  have hbc : (E.extended.box b).forward t hb x =
      (E.extended.box c).forward t hc z := eq_of_heq (Sigma.mk.inj hc_eq).2
  have hFn := xXG H ht
  have haN := pRc F a ha hFn
  have hbN := pRc E.extended b hb
    (mem_of_superset hFn E.bhC)
  have heq : (fun s => ((E.extended.box b).flow.connection s).aF x) =ᶠ[𝓝 t]
      (fun s => ((F.box a).flow.connection s).aF y) := by
    filter_upwards [haN, hbN, Metric.ball_mem_nhds t hδ] with s hsa hsb hsδ
    obtain ⟨hsc, hext⟩ := lV s hsa
      (by simpa only [Metric.mem_ball, Real.dist_eq] using hsδ)
    have hsF := pRd F a hsa
    rw [E.cKa s hsF] at hext
    have l3Y := eq_of_heq (Sigma.mk.inj hext).2
    calc
      _ = (E.extended.connection s).aF ((E.extended.box b).forward s hsb x) :=
        (cTA E.extended b s hsb x).symm
      _ = (E.extended.connection s).aF ((E.extended.box c).forward s hsc z) :=
        congrArg _ (E.extended.aAZ b c t hb hc x z hbc s hsb hsc)
      _ = (F.connection s).aF ((F.box a).forward s hsa y) := by
        rw [← l3Y, E.aBH]
      _ = _ := cTA F a s hsa y
  have c8h := heq.eq_of_nhds
  obtain ⟨d, hd, xXH⟩ := H.dp1 a t ha y (c8h ▸ hx)
  have hdb := (hd.hasDerivAt haN).congr_of_eventuallyEq heq
  have hev := (jo.ay4 3 _ _ (E.extended.box b).flow t hb x).hasDerivAt hbN
  rw [hev.unique hdb, c8h]
  exact xXH
private theorem pRe
    (jo : kD.{u})
    (G : uO.{u}) (b : G.alS)
    (x : (G.box b).carrier.carrier) :
    Qw (fun t => ((G.box b).flow.connection t).laplacian
        ((G.box b).flow.connection t).aF x +
      2 * ((G.box b).flow.connection t).z6 x) (G.box b).interval := by
  have hJ : UniqueDiffOn ℝ (G.box b).interval :=
    uniqueDiffOn_convex (G.box b).flow.interval.convex
      ((G.box b).flow.interval.convex.nontrivial_iff_nonempty_interior.mp
        (G.box b).flow.nontrivial)
  have h := (Poincare.Geometry.bY.ad8.lGP
    jo _ (G.box b).flow x).continuousOn_derivWithin hJ (by simp)
  apply h.congr
  intro t ht
  exact ((jo.ay4 3 _ _ (G.box b).flow t ht x).derivWithin (hJ t ht)).symm
theorem xXI
    (jo : kD.{u})
    (H : zX F T M) (E : awo F T)
    (b : E.extended.alS) (hT : T ∈ (E.extended.box b).interval)
    (x : (E.extended.box b).carrier.carrier)
    (hx : H.r₀⁻¹ ^ 2 < ((E.extended.box b).flow.connection T).aF x) :
    ∃ d : ℝ, HasDerivWithinAt
      (fun s => ((E.extended.box b).flow.connection s).aF x) d
      (E.extended.box b).interval T ∧
      |d| ≤ H.awW * ((E.extended.box b).flow.connection T).aF x ^ 2 := by
  refine ⟨_, jo.ay4 3 _ _ (E.extended.box b).flow T hT x, ?_⟩
  have ae3 := iyu H E b hT
  have hfilter : 𝓝[<] T ≤ 𝓝[(E.extended.box b).interval] T :=
    nhdsWithin_le_iff.mpr (ae3.mono fun _ ht => ht.2)
  have hscalar := (Poincare.Geometry.bY.ad8.evs
    jo _ (E.extended.box b).flow x T hT).tendsto.mono_left hfilter
  have ay2 :=
    (pRe jo E.extended b x T hT).tendsto.mono_left hfilter
  apply le_of_tendsto_of_tendsto ay2.abs ((hscalar.pow 2).const_mul H.awW)
  filter_upwards [ae3, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioi_mem_nhds (fY5 H)),
    hscalar.eventually (Ioi_mem_nhds hx)] with t ht htt ht0 htx
  exact l3X jo H E b ⟨ht0, htt⟩ ht.2 x htx.le
private theorem xXJ
    (H : zX F T M) (E : awo F T)
    (b : E.extended.alS) (hzero : 0 ∈ (E.extended.box b).interval) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 T ∧ t ∈ (E.extended.box b).interval := by
  obtain ⟨U, hU, heq⟩ := (E.extended.box b).bi9
  have aO7 : 0 ∈ U := (heq ▸ hzero).2
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (fY5 H)),
    nhdsWithin_le_nhds (hU.mem_nhds aO7)] with t ht0 htT htU
  have htF : t ∈ F.interval := H.dFq ⟨ht0.le, htT⟩
  exact ⟨⟨ht0, htT⟩, heq ▸ ⟨E.bhC htF, htU⟩⟩
theorem xXK
    (jo : kD.{u})
    (H : zX F T M) (E : awo F T)
    (b : E.extended.alS) (hzero : 0 ∈ (E.extended.box b).interval)
    (x : (E.extended.box b).carrier.carrier)
    (hx : H.r₀⁻¹ ^ 2 < ((E.extended.box b).flow.connection 0).aF x) :
    ∃ d : ℝ, HasDerivWithinAt
      (fun s => ((E.extended.box b).flow.connection s).aF x) d
      (E.extended.box b).interval 0 ∧
      |d| ≤ H.awW * ((E.extended.box b).flow.connection 0).aF x ^ 2 := by
  refine ⟨_, jo.ay4 3 _ _ (E.extended.box b).flow 0 hzero x, ?_⟩
  have ae3 := xXJ H E b hzero
  have hfilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[(E.extended.box b).interval] 0 :=
    nhdsWithin_le_iff.mpr (ae3.mono fun _ ht => ht.2)
  have hscalar := (Poincare.Geometry.bY.ad8.evs
    jo _ (E.extended.box b).flow x 0 hzero).tendsto.mono_left hfilter
  have ay2 :=
    (pRe jo E.extended b x 0 hzero).tendsto.mono_left hfilter
  apply le_of_tendsto_of_tendsto ay2.abs
    ((hscalar.pow 2).const_mul H.awW)
  filter_upwards [ae3, hscalar.eventually (Ioi_mem_nhds hx)] with t ht htx
  exact l3X jo H E b ht.1 ht.2 x htx.le
theorem xXL
    (jo : kD.{u})
    (H : zX F T M) (E : awo F T)
    (b : E.extended.alS) (t : ℝ) (ht : t ∈ (E.extended.box b).interval)
    (x : (E.extended.box b).carrier.carrier)
    (hx : H.r₀⁻¹ ^ 2 < ((E.extended.box b).flow.connection t).aF x) :
    ∃ d : ℝ, HasDerivWithinAt
      (fun s => ((E.extended.box b).flow.connection s).aF x) d
      (E.extended.box b).interval t ∧
      |d| ≤ H.awW * ((E.extended.box b).flow.connection t).aF x ^ 2 := by
  have htE : t ∈ E.extended.interval := pRd E.extended b ht
  rcases E.eVy htE with aR4 | htT
  · have pRf := H.dFp aR4
    by_cases aBR : t = 0
    · subst t
      exact xXK jo H E b ht x hx
    · have htpos : 0 < t := lt_of_le_of_ne pRf.1 (Ne.symm aBR)
      exact ⟨_, jo.ay4 3 _ _ (E.extended.box b).flow t ht x,
        l3X jo H E b ⟨htpos, pRf.2⟩ ht x hx.le⟩
  · have pRg : t = T := mem_singleton_iff.mp htT
    subst t
    exact xXI jo H E b ht x hx
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.apt
variable {F : uO.{u}} {T epsilon : ℝ}
  {E : awo F T}
private instance : ConnectedSpace aZ := by
  apply isConnected_iff_connectedSpace.mp
  exact isConnected_sphere
    (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
noncomputable def dFr (horn : apt E epsilon) (x : horn.carrier) : ℝ :=
  (horn.coordinate.symm x).2
theorem pOY (horn : apt E epsilon) :
    Ql horn.dFr :=
  continuous_subtype_val.comp (continuous_snd.comp horn.coordinate.symm.continuous)
def fnQ (horn : apt E epsilon) (b : ℝ) :
    Set (E.extended.slice T).carrier :=
  horn.parameterization '' (Set.univ ×ˢ Set.Ioo b 1)
theorem jVD (horn : apt E epsilon)
    (x : horn.carrier) :
    horn.parameterization ((horn.coordinate.symm x).1,
      ((horn.coordinate.symm x).2 : ℝ)) = x := by
  rw [← horn.aLn]
  exact congrArg Subtype.val (horn.coordinate.apply_symm_apply x)
theorem xRI (horn : apt E epsilon)
    {b : ℝ} (hb0 : 0 ≤ b) : horn.fnQ b ⊆ horn.carrier := by
  rintro x ⟨⟨s, t⟩, ⟨_, hbt, ht1⟩, rfl⟩
  have hx := (horn.coordinate (s, ⟨t, hb0.trans hbt.le, ht1⟩)).property
  rwa [horn.aLn] at hx
theorem xRJ (horn : apt E epsilon)
    {b : ℝ} (hb0 : 0 ≤ b) : IsPreconnected (horn.fnQ b) := by
  apply (isPreconnected_univ.prod isPreconnected_Ioo).image
  apply horn.chV.continuousOn.mono
  intro z hz
  exact ⟨hz.1, (neg_lt_zero.mpr horn.bm3).trans_le (hb0.trans hz.2.1.le), hz.2.2⟩
end PoincareMT.apt
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators
universe u
namespace PoincareMT
noncomputable def abI.pRy
    {F : uO.{u}} {C : l5.{u}}
    {origin scale : ℝ} {I : Set ℝ} {U V : Set C.carrier}
    (e : abI F C origin scale I U) (hVU : V ⊆ U) :
    abI F C origin scale I V where
  iO := e.iO
  forward := e.forward
  inverse := e.inverse
  aa6 s hs := (e.aa6 s hs).mono hVU
  yF s hs := (e.yF s hs).mono (Set.image_mono hVU)
  tA s hs := (e.tA s hs).mono hVU
  z7 s hs := (e.z7 s hs).mono (Set.image_mono hVU)
  embedding := e.embedding.comp
    (Topology.IsEmbedding.id.prodMap (Topology.IsEmbedding.inclusion hVU))
  aAZ s hs x hx := e.aAZ s hs x (hVU hx)
namespace zS
variable {F : uO.{u}} {t epsilon delta : ℝ}
private def iyS (he : 0 < epsilon) (hed : epsilon ≤ delta) :
    axX delta → axX epsilon :=
  Prod.map id (Set.inclusion (aEd.bC8 he hed))
private theorem l3N (he : 0 < epsilon) (hed : epsilon ≤ delta) :
    Topology.IsOpenEmbedding (iyS he hed) :=
  Topology.IsOpenEmbedding.id.prodMap
    (Topology.IsOpenEmbedding.inclusion _ (isOpen_Ioo.preimage continuous_subtype_val))
private def iyT (N : zS F t epsilon) (hed : epsilon ≤ delta) :
    axX delta → (F.slice t).carrier :=
  fun z => N.coordinate (iyS N.epsilon_pos hed z)
private theorem l3O (N : zS F t epsilon)
    (hed : epsilon ≤ delta) : Topology.IsOpenEmbedding (iyT N hed) :=
  N.rO.isOpenEmbedding_subtypeVal.comp
    (N.coordinate.isOpenEmbedding.comp (l3N N.epsilon_pos hed))
noncomputable def ba1 (N : zS F t epsilon)
    (hed : epsilon ≤ delta) : zS F t delta := by
  let f := iyT N hed
  have hf : Topology.IsOpenEmbedding f := l3O N hed
  have hsub : Set.range f ⊆ N.carrier := by
    rintro x ⟨z, rfl⟩
    exact (N.coordinate _).property
  have hmap (z : axX delta) : f z = N.cO (z.1, (z.2 : ℝ)) :=
    N.cO_eq _
  have hinv (z : axX delta) : N.dD (f z) = (z.1, (z.2 : ℝ)) :=
    N.dD_left _
  refine {
    epsilon_pos := N.epsilon_pos.trans_le hed
    center := N.center
    aiy := N.aiy
    scale := N.scale
    iO := N.iO
    bII := N.bII
    carrier := Set.range f
    rO := hf.isOpen_range
    coordinate := hf.isEmbedding.toHomeomorph
    cO := N.cO
    cO_eq := ?_
    acz := N.acz.mono
      (Set.prod_mono subset_rfl (aEd.bC8 N.epsilon_pos hed))
    dD := N.dD
    aa3 := ?_
    dD_left := ?_
    dD_right := fun x hx => N.dD_right x (hsub hx)
    afX := N.afX.mono hsub
    lK := N.lK
    amF := N.amF
    aay := N.aay
    abQ := ?_
    alC := N.alC.pRy hsub
    bWY := fun h x hx => N.bWY h x (hsub hx)
    aj0 := aEd.imW N.epsilon_pos hed
      (fun u hu => hu.2.trans_lt (by norm_num)) N.aj0
  }
  · exact hmap
  · rintro x ⟨z, rfl⟩
    rw [hinv]
    exact z.2.property
  · exact hinv
  · intro x hx
    rw [N.amF] at hx
    obtain ⟨⟨s, a⟩, ⟨_, ha⟩, rfl⟩ := hx
    have ha0 : a = 0 := ha
    subst a
    have hd : 0 < delta⁻¹ := inv_pos.mpr (N.epsilon_pos.trans_le hed)
    exact ⟨(s, ⟨0, by constructor <;> linarith⟩), hmap _⟩
@[simp] theorem afkA (N : zS F t epsilon)
    (hed : epsilon ≤ delta) : (N.ba1 hed).center = N.center := rfl
@[simp] theorem afkB (N : zS F t epsilon)
    (hed : epsilon ≤ delta) : (N.ba1 hed).lK = N.lK := rfl
@[simp] theorem xRx (N : zS F t epsilon)
    (hed : epsilon ≤ delta) : (N.ba1 hed).scale = N.scale := rfl
theorem iy4 (N : zS F t epsilon)
    (hed : epsilon ≤ delta) : (N.ba1 hed).carrier ⊆ N.carrier := by
  rintro x ⟨z, rfl⟩
  exact (N.coordinate _).property
end zS
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.cuD
def coordinates (s : ℝ) (p : n6) : n6 :=
  (p.1, p.2 + s)
def space (s : ℝ) (z : e8) : e8 := (z.1, z.2 + s)
def pullback (s : ℝ) (B : abl) : abl :=
  fun z v w => B (space s z) v w
theorem x3Z (s : ℝ) (p : n6) :
    coordinates s p = p + (0, s) := by
  apply Prod.ext <;> simp [coordinates]
theorem fkk (s : ℝ) (B : abl)
    (c : Qf aZ (Qa ℝ (Fin 2)))
    (p : n6) (a b : Fin 3) :
    vh (pullback s B) c p a b =
      vh B c (coordinates s p) a b := rfl
theorem jWK (s : ℝ) (f : n6 → ℝ)
    (p : n6) :
    fderiv ℝ (fun q => f (coordinates s q)) p = fderiv ℝ f (coordinates s p) := by
  simp only [x3Z]
  exact fderiv_comp_add_right _
theorem jin (s u : ℝ)
    (c : Qf aZ (Qa ℝ (Fin 2)))
    (p : n6) :
    ab6 u c (coordinates s p) = ab6 u c p := rfl
theorem x31 (s u : ℝ)
    (c : Qf aZ (Qa ℝ (Fin 2)))
    (p : n6) (a b : Fin 3) :
    fderiv ℝ (fun q => ab6 u c q a b) (coordinates s p) =
      fderiv ℝ (fun q => ab6 u c q a b) p := by
  rw [← jWK]
  rfl
theorem pTb (s u : ℝ)
    (c : Qf aZ (Qa ℝ (Fin 2)))
    (p : n6) (a b d : Fin 3) :
    akc u c (coordinates s p) a b d =
      akc u c p a b d := by
  simp only [akc, jin, x31]
theorem gJh (s u : ℝ)
    (c : Qf aZ (Qa ℝ (Fin 2)))
    {r : ℕ} (A : n6 → (Fin r → Fin 3) → ℝ)
    (p : n6) (a : Fin (r + 1) → Fin 3) :
    awk u c (fun q => A (coordinates s q)) p a =
      awk u c A (coordinates s p) a := by
  simp only [awk, pTb]
  rw [jWK s (fun q => A q (fun i => a i.succ)) p]
theorem ioa (s u : ℝ) (B : abl)
    (c : Qf aZ (Qa ℝ (Fin 2))) :
    ∀ k : ℕ, abt u c (pullback s B) k =
      fun p => abt u c B k (coordinates s p)
  | 0 => by
    funext p a
    simp only [abt, fkk, jin]
  | k + 1 => by
    change awk u c
      (abt u c (pullback s B) k) = _
    rw [ioa s u B c k]
    funext p a
    exact gJh s u c (abt u c B k) p a
theorem in7 (s u : ℝ) (B : abl)
    (order : ℕ) (z : e8) :
    ah1 u (pullback s B) order z =
      ah1 u B order (space s z) := by
  unfold ah1
  dsimp only [space]
  apply Finset.sum_congr rfl
  intro k _
  rw [ioa]
  rfl
theorem fTb {ε δ : ℝ} (s : ℝ) {B : abl}
    (hB : akJ ε B)
    (hsub : MapsTo (fun t : ℝ => t + s) (Ioo (-δ⁻¹) δ⁻¹) (Ioo (-ε⁻¹) ε⁻¹)) :
    akJ δ (pullback s B) := by
  intro q a b
  change ContDiffOn ℝ ∞ (fun p => vh B
    (chartAt (Qa ℝ (Fin 2)) q) (coordinates s p) a b) _
  apply (hB q a b).comp ?_ (fun p hp => ⟨hp.1, hsub hp.2⟩)
  exact (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contDiffOn
theorem wfw
    {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (f : e8 → M)
    (s : ℝ) (z : e8)
    (hf : Qn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (space s z))
    (v w : aiK z) :
    oP g (f ∘ space s) z v w =
      pullback s (oP g f) z v w := by
  have hss : Qq ((𝓡 2).prod 𝓘(ℝ, ℝ))
      ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (space s) :=
    contMDiff_fst.prodMk (contMDiff_snd.add contMDiff_const)
  have hs : Qn ((𝓡 2).prod 𝓘(ℝ, ℝ))
      ((𝓡 2).prod 𝓘(ℝ, ℝ)) (space s) z :=
    (hss z).mdifferentiableAt (by simp)
  have hder (v : aiK z) :
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (space s) z v = v := by
    have hh := aOB.l5x z ((hasDerivAt_id z.2).add_const s) v
    dsimp only [TangentSpace] at hh ⊢
    change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun p : e8 => (p.1, p.2 + s)) z v = v
    simpa only [TangentSpace, id_eq, one_mul, Prod.eta] using hh
  unfold oP pullback
  rw [mfderiv_comp z hf hs]
  dsimp only [TangentSpace]
  change g.inner (f (space s z))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (space s z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (space s) z v))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (space s z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (space s) z w)) = _
  rw [hder, hder]
  rfl
end PoincareMT.cuD
namespace PoincareMT.d9
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff Bundle Topology BigOperators InnerProductSpace
noncomputable section
namespace PoincareMT.aho
def bUa (p : n6) : ℝ :=
  16 / (‖p.1‖ ^ 2 + 4) ^ 2
theorem gJl (p : n6) : 0 < bUa p := by
  unfold bUa
  positivity
theorem pTJ : Qg ℝ ∞ bUa := by
  unfold bUa
  exact contDiff_const.div (((contDiff_fst.norm_sq ℝ).add contDiff_const).pow 2)
    (fun p => by positivity)
theorem x56 (u : ℝ) (q : aZ)
    (p : n6) :
    ab6 u (chartAt (Qa ℝ (Fin 2)) q) p =
      Matrix.diagonal ![2 * (1 - u) * bUa p,
        2 * (1 - u) * bUa p, 1] := by
  ext a b
  rw [bS4]
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.diagonal, oK, bUa,
      EuclideanSpace.inner_single_left]
theorem l5y (u : ℝ) (q : aZ)
    (p : n6) (a b : Fin 3) :
    fderiv ℝ (fun r => ab6 u
      (chartAt (Qa ℝ (Fin 2)) q) r a b) p =
      (2 * (1 - u) * ⟪(oK a).1,
        (oK b).1⟫_ℝ) • fderiv ℝ bUa p := by
  have heq : (fun r => ab6 u
      (chartAt (Qa ℝ (Fin 2)) q) r a b) =
      fun r => (2 * (1 - u) * ⟪(oK a).1,
        (oK b).1⟫_ℝ) * bUa r +
        (oK a).2 * (oK b).2 := by
    funext r
    rw [bS4]
    dsimp only [bUa]
    ring
  rw [heq, fderiv_add_const,
    fderiv_const_mul (pTJ.differentiable (by simp) p)]
theorem izE (p : n6) :
    fderiv ℝ bUa p (0, 1) = 0 := by
  have heq : bUa = (fun x : Qa ℝ (Fin 2) =>
      16 / (‖x‖ ^ 2 + 4) ^ 2) ∘ Prod.fst := rfl
  have hd : Qz ℝ
      (fun x : Qa ℝ (Fin 2) => 16 / (‖x‖ ^ 2 + 4) ^ 2) p.1 := by
    have h : Qg ℝ ∞
        (fun x : Qa ℝ (Fin 2) => 16 / (‖x‖ ^ 2 + 4) ^ 2) :=
      contDiff_const.div (((contDiff_id.norm_sq ℝ).add contDiff_const).pow 2)
        (fun x => by positivity)
    exact h.differentiable (by simp) p.1
  rw [heq, fderiv_comp p hd differentiableAt_fst]
  simp [fderiv_fst]
def cvh (u : ℝ) (p : n6) (i : Fin 3) : ℝ :=
  ![(2 * (1 - u) * bUa p)⁻¹, (2 * (1 - u) * bUa p)⁻¹, 1] i
theorem izD {u : ℝ} (hu : u ≠ 1) (q : aZ)
    (p : n6) :
    (ab6 u (chartAt (Qa ℝ (Fin 2)) q) p)⁻¹ =
      Matrix.diagonal (cvh u p) := by
  have hu' : 1 - u ≠ 0 := sub_ne_zero.mpr hu.symm
  have hp : bUa p ≠ 0 := (gJl p).ne'
  apply Matrix.inv_eq_right_inv
  rw [x56, Matrix.diagonal_mul_diagonal]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.diagonal, cvh] <;> field_simp
theorem ddU {u : ℝ} (hu : u ≠ 1) (q : aZ)
    (p : n6) {r : ℕ} (A : (Fin r → Fin 3) → ℝ) :
    akP u (chartAt (Qa ℝ (Fin 2)) q) p A =
      ∑ a : Fin r → Fin 3, (∏ i, cvh u p (a i)) * (A a) ^ 2 := by
  unfold akP
  rw [izD hu]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single a]
  · simp only [Matrix.diagonal_apply_eq]
    ring
  · intro b _ hba
    have hab : a ≠ b := Ne.symm hba
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    have hp : (∏ i, Matrix.diagonal (cvh u p) (a i) (b i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)
    rw [hp, zero_mul, zero_mul]
  · simp
theorem x5E {u v : ℝ} (huv : u ≤ v) (hv : v < 1)
    (q : aZ) (p : n6)
    {r : ℕ} (A : (Fin r → Fin 3) → ℝ) :
    akP u (chartAt (Qa ℝ (Fin 2)) q) p A ≤
      akP v (chartAt (Qa ℝ (Fin 2)) q) p A := by
  have hu : u < 1 := huv.trans_lt hv
  have hs := gJl p
  have hupos : 0 < 2 * (1 - u) * bUa p := by positivity
  have alA : 0 < 2 * (1 - v) * bUa p := by positivity
  have hw (i : Fin 3) : 0 ≤ cvh u p i := by
    fin_cases i
    · exact (inv_pos.mpr hupos).le
    · exact (inv_pos.mpr hupos).le
    · exact zero_le_one
  have hmono (i : Fin 3) : cvh u p i ≤ cvh v p i := by
    have hinv : (2 * (1 - u) * bUa p)⁻¹ ≤
        (2 * (1 - v) * bUa p)⁻¹ :=
      (inv_le_inv₀ hupos alA).2 (by nlinarith)
    fin_cases i
    · exact hinv
    · exact hinv
    · exact le_rfl
  rw [ddU hu.ne, ddU hv.ne]
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply Finset.prod_le_prod
  · exact fun i _ => hw (a i)
  · exact fun i _ => hmono (a i)
theorem jWL {u : ℝ} (hu : u ≠ 1)
    (q : aZ) :
    akc u (chartAt (Qa ℝ (Fin 2)) q) =
      akc 0 (chartAt (Qa ℝ (Fin 2)) q) := by
  funext p a b d
  have hu' : 1 - u ≠ 0 := sub_ne_zero.mpr hu.symm
  have hp : bUa p ≠ 0 := (gJl p).ne'
  simp only [akc, l5y]
  rw [izD hu, izD (by norm_num : (0 : ℝ) ≠ 1)]
  fin_cases a <;> fin_cases b <;> fin_cases d <;>
    simp [Matrix.diagonal, cvh, oK,
      EuclideanSpace.inner_single_left, izE] <;> field_simp
end PoincareMT.aho
end
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
def restrictedCoordinate {δ : ℝ} : Qf e8 M :=
  N.aMz.restrOpen (univ ×ˢ Ioo (-δ⁻¹) δ⁻¹) (isOpen_univ.prod isOpen_Ioo)
theorem x6K {δ : ℝ} (hεδ : N.epsilon ≤ δ) :
    (N.restrictedCoordinate (δ := δ)).source = univ ×ˢ Ioo (-δ⁻¹) δ⁻¹ := by
  apply inter_eq_right.mpr
  exact prod_mono subset_rfl (aEd.bC8 N.epsilon_pos hεδ)
theorem pT1 {δ : ℝ} :
    (N.restrictedCoordinate (δ := δ)).target = N.region (-δ⁻¹) δ⁻¹ := by
  ext x
  change (x ∈ N.carrier ∧ N.dD x ∈ univ ×ˢ Ioo (-δ⁻¹) δ⁻¹) ↔ _
  simp only [mem_prod, mem_univ, true_and, region, mem_ofPred_eq, mem_Ioo]
theorem x6L {δ : ℝ} (hδ : 0 < δ) :
    N.lK ⊆ (N.restrictedCoordinate (δ := δ)).target := by
  rw [N.pT1]
  intro x hx
  obtain ⟨z, hz, rfl⟩ := N.amF ▸ hx
  have hz0 : z.2 = 0 := hz.2
  have a9M : z ∈ N.acG := by
    refine ⟨mem_univ _, ?_⟩
    rw [hz0]
    exact ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  refine ⟨N.acj a9M, ?_⟩
  rw [N.aib a9M, hz0]
  exact ⟨neg_neg_of_pos (inv_pos.mpr hδ), inv_pos.mpr hδ⟩
variable (h : RiemannianMetric 3 M) (D : aO h)
  {δ : ℝ} (hεδ : N.epsilon ≤ δ) (aqE : δ < 1 / 2)
  (hR : 0 < D.aF N.center)
  (lZ : acF δ 0 (fun z v w =>
    D.aF N.center * oP h N.cO z v w))
def dkL : d9 h := by
  let e := N.restrictedCoordinate (δ := δ)
  have hsource := N.x6K hεδ
  have hδ : 0 < δ := N.epsilon_pos.trans_le hεδ
  have agO := N.x6L hδ
  have hpow : ((D.aF N.center) ^ (-1 / 2 : ℝ))⁻¹ ^ 2 =
      D.aF N.center := by
    rw [neg_div, Real.rpow_neg hR.le, inv_inv, ← Real.rpow_natCast,
      ← Real.rpow_mul hR.le]
    norm_num
  exact {
    epsilon := δ
    epsilon_pos := hδ
    aiJ := aqE
    scale := D.aF N.center ^ (-1 / 2 : ℝ)
    iO := Real.rpow_pos_of_pos hR _
    center := N.center
    connection := D
    aiy := hR
    aye := rfl
    carrier := e.target
    rO := e.open_target
    coordinate := dS6 e hsource
    cO := N.cO
    cO_eq := fun _ => rfl
    acz := N.acz.mono
      (prod_mono subset_rfl (aEd.bC8 N.epsilon_pos hεδ))
    dD := N.dD
    aa3 := fun _ hx => eu3 e hsource hx
    dD_left := eR6 e hsource
    dD_right := fjQ e hsource
    afX := N.afX.mono (fun _ hx => hx.1)
    lK := N.lK
    amF := N.amF
    aay := N.aay
    abQ := agO
    aj0 := ⟨by simpa only [hpow] using lZ⟩ }
theorem pTZ :
    (N.dkL h D hεδ aqE hR lZ).carrier = N.region (-δ⁻¹) δ⁻¹ :=
  N.pT1
theorem x6F (a b : ℝ) :
    (N.dkL h D hεδ aqE hR lZ).region a b =
      N.region (-δ⁻¹) δ⁻¹ ∩ N.region a b := by
  rw [region, N.pTZ]
  ext x
  change (x ∈ N.region (-δ⁻¹) δ⁻¹ ∧ a < (N.dD x).2 ∧
    (N.dD x).2 < b) ↔ _
  constructor
  · exact fun hx => ⟨hx.1, hx.1.1, hx.2⟩
  · exact fun hx => ⟨hx.1, hx.2.2⟩
end PoincareMT.d9
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter Manifold
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qk M] [Qs M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem pSB
    (H : zX F T M) (g9 : kD.{u})
    {q : M} (hq : q ∈ H.reference.anV) :
    ∃ s r a b : ℝ, H.reference.kQ < s ∧ s < T ∧
      0 < r ∧ 0 < a ∧ 0 ≤ b ∧
      let c := extChartAt (𝓡 3) q
      Metric.closedBall (c q) r ⊆ c.target ∧
      c.symm '' Metric.closedBall (c q) r ⊆ H.reference.anV ∧
      (∀ t ∈ Ico s T, ∀ z ∈ Metric.closedBall (c q) r, ∀ v,
        a * ‖v‖ ^ 2 ≤ (H.reference.flow.metric t).c7 c.symm z v v ∧
        (H.reference.flow.metric t).c7 c.symm z v v ≤ b * ‖v‖ ^ 2) ∧
      (∀ k : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Ico s T,
        ∀ z ∈ Metric.closedBall (c q) r,
          (H.reference.flow.connection t).aah k (c.symm z) ≤ K) := by
  obtain ⟨s, U, hs, hsT, hU, hqU, eVS, hder⟩ :=
    H.pRL g9 hq
  obtain ⟨r₀, C, hr₀, hC, htarget, _, hell⟩ :=
    (H.reference.flow.metric s).sXJ q
  let c := extChartAt (𝓡 3) q
  have hcont : ContinuousAt c.symm (c q) := continuousAt_extChartAt_symm q
  have hpre : c.symm ⁻¹' U ∈ 𝓝 (c q) := hcont.preimage_mem_nhds
    (by simpa [c] using hU.mem_nhds hqU)
  obtain ⟨r₁, hr₁, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hpre
  let r := min r₀ r₁
  have cQ : Metric.closedBall (c q) r ⊆ Metric.closedBall (c q) r₀ :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hsub : ∀ z ∈ Metric.closedBall (c q) r, c.symm z ∈ U := by
    intro z hz
    exact hball (Metric.closedBall_subset_closedBall (min_le_right _ _) hz)
  obtain ⟨K, hK, hbound⟩ := hder 0
  let L := Real.exp (-2 * (3 : ℝ) * K * (T - s))
  let B := Real.exp (2 * (3 : ℝ) * K * (T - s))
  have hL : 0 < L := Real.exp_pos _
  have hB : 0 < B := Real.exp_pos _
  refine ⟨s, r, L / C ^ 2, B * C ^ 2, hs, hsT, lt_min hr₀ hr₁,
    div_pos hL (sq_pos_of_pos hC), by positivity, ?_, ?_, ?_, ?_⟩
  · exact fun z hz => htarget (cQ hz)
  · rintro _ ⟨z, hz, rfl⟩
    exact eVS (hsub z hz)
  · intro t ht z hz v
    let w := mfderiv (𝓡 3) (𝓡 3) c.symm z v
    have hnorm := hell z (cQ hz) v
    have hpos : 0 ≤ (H.reference.flow.metric s).inner (c.symm z) w w := by
      by_cases hw : w = 0
      · simp [hw]
      · exact ((H.reference.flow.metric s).pos _ w hw).le
    have hsq : ((H.reference.flow.metric s).cV (c.symm z) w) ^ 2 =
        (H.reference.flow.metric s).inner (c.symm z) w w := Real.sq_sqrt hpos
    have hlo : ‖v‖ ^ 2 ≤ C ^ 2 * (H.reference.flow.metric s).inner (c.symm z) w w := by
      have h := sq_le_sq₀ (norm_nonneg v)
        (mul_nonneg hC.le (Real.sqrt_nonneg _)) |>.mpr hnorm.1
      rw [← hsq]
      simpa only [mul_pow, RiemannianMetric.cV, c, w] using h
    have hhi : (H.reference.flow.metric s).inner (c.symm z) w w ≤ C ^ 2 * ‖v‖ ^ 2 := by
      have h := sq_le_sq₀ (Real.sqrt_nonneg _)
        (mul_nonneg hC.le (norm_nonneg v)) |>.mpr hnorm.2
      rw [← hsq]
      simpa only [mul_pow, RiemannianMetric.cV, c, w] using h
    have kq : ∀ τ ∈ Ico s T,
        (H.reference.flow.connection τ).iQ (c.symm z) ≤ K := by
      intro τ hτ
      rw [← g9.dA4 3 M (H.reference.flow.metric τ)
        (H.reference.flow.connection τ)]
      exact hbound τ hτ (c.symm z) (hsub z hz)
    have htime := aaH.gI6
      H.reference.flow hs.le hsT hK.le (c.symm z) kq w ht
    change L / C ^ 2 * ‖v‖ ^ 2 ≤ (H.reference.flow.metric t).inner (c.symm z) w w ∧
      (H.reference.flow.metric t).inner (c.symm z) w w ≤ B * C ^ 2 * ‖v‖ ^ 2
    constructor
    · calc
        L / C ^ 2 * ‖v‖ ^ 2 = L * (‖v‖ ^ 2 / C ^ 2) := by ring
        _ ≤ L * (H.reference.flow.metric s).inner (c.symm z) w w :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ (sq_pos_of_pos hC)).mpr
            (by simpa only [mul_comm] using hlo)) hL.le
        _ ≤ _ := htime.1
    · calc
        _ ≤ B * (H.reference.flow.metric s).inner (c.symm z) w w := htime.2
        _ ≤ B * (C ^ 2 * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hhi hB.le
        _ = _ := by ring
  · intro k
    obtain ⟨D, hD, bfd⟩ := hder k
    exact ⟨D, hD, fun t ht z hz => bfd t ht (c.symm z) (hsub z hz)⟩
end PoincareMT.zX
end
section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology InnerProductSpace
open Poincare.Geometry.Riemannian.akh
namespace PoincareMT.nD
private noncomputable def fTo (a b : Fin 3) :
    (n6 →L[ℝ] n6 →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (oK b)).comp
    (ContinuousLinearMap.apply ℝ (n6 →L[ℝ] ℝ)
      (oK a))
noncomputable def ewu (u : ℝ)
    (p : n6) :
    n6 →L[ℝ] n6 →L[ℝ] ℝ := by
  let B : n6 →L[ℝ] n6 →L[ℝ] ℝ :=
    ContinuousLinearMap.bilinearComp (σ₁₃' := RingHom.id ℝ)
      (innerSL ℝ : Qa ℝ (Fin 2) →L[ℝ] Qa ℝ (Fin 2) →L[ℝ] ℝ)
      (ContinuousLinearMap.fst ℝ (Qa ℝ (Fin 2)) ℝ)
      (ContinuousLinearMap.fst ℝ (Qa ℝ (Fin 2)) ℝ)
  exact (2 * (1 - u) * (16 / (‖p.1‖ ^ 2 + 4) ^ 2)) • B +
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      (ContinuousLinearMap.snd ℝ (Qa ℝ (Fin 2)) ℝ)
      (ContinuousLinearMap.snd ℝ (Qa ℝ (Fin 2)) ℝ)
@[simp] theorem lPd
    (u : ℝ) (p v w : n6) :
    ewu u p v w =
      2 * (1 - u) * (16 / (‖p.1‖ ^ 2 + 4) ^ 2) *
        inner ℝ v.1 w.1 + v.2 * w.2 :=
  rfl
theorem wVJ (u : ℝ) :
    Qg ℝ ∞ (ewu u) := by
  let : IsBoundedSMul ℝ
      (n6 →L[ℝ] n6 →L[ℝ] ℝ) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ)
      (E := n6 →L[ℝ] n6 →L[ℝ] ℝ)
  have hs : Qg ℝ ∞ (fun p : n6 =>
      2 * (1 - u) * (16 / (‖p.1‖ ^ 2 + 4) ^ 2)) :=
    contDiff_const.mul (contDiff_const.div
      ((((contDiff_norm_sq ℝ).comp contDiff_fst).add contDiff_const).pow 2)
      (fun p => by positivity))
  exact (hs.smul contDiff_const).add contDiff_const
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => Set.prod (Iio (1 : ℝ)) (univ : Set n6)
theorem lNb (q : aZ) (a b : Fin 3) :
    Qg ℝ ∞ (fun z : ℝ × n6 =>
      ab6 z.1 (chartAt E₂ q) z.2 a b) := by
  simp_rw [bS4]
  have hρ : Qg ℝ ∞ (fun z : ℝ × n6 =>
      (16 : ℝ) / (‖z.2.1‖ ^ 2 + 4) ^ 2) :=
    contDiff_const.div
      (((contDiff_norm_sq ℝ).comp contDiff_snd.fst).add contDiff_const |>.pow 2)
      (fun _ => by positivity)
  exact ((contDiff_const.mul (contDiff_const.sub contDiff_fst)).mul hρ
    |>.mul contDiff_const).add contDiff_const
theorem wV7 (q : aZ) (a b : Fin 3) :
    Qt ℝ ∞ (fun z : ℝ × n6 =>
      (ab6 z.1 (chartAt E₂ q) z.2)⁻¹ a b) Q :=
  ContDiffOn.psX (fun i j => (lNb q i j).contDiffOn)
    (fun z hz => fSJ hz.1 q z.2) a b
theorem psd (q : aZ) (a b d : Fin 3) :
    Qt ℝ ∞ (fun z : ℝ × n6 =>
      akc z.1 (chartAt E₂ q) z.2 a b d) Q := by
  have hd (i j k : Fin 3) : Qt ℝ ∞
      (fun z : ℝ × n6 => fderiv ℝ
        (fun y => ab6 z.1 (chartAt E₂ q) y i j) z.2
          (oK k)) Q :=
    ((lNb q i j).contDiffOn.pvt
      (S := Iio (1 : ℝ)) isOpen_univ).clm_apply contDiffOn_const
  unfold akc
  exact contDiffOn_const.mul (ContDiffOn.sum fun j _ =>
    (wV7 q a j).mul
      (((hd d j b).add (hd b j d)).sub (hd b d j)))
theorem wVs
    {T : ℝ} (hT : T < 1) {K : Set n6} (hK : Qp K) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (0 : ℝ) T, ∀ q : aZ,
      ∀ x ∈ K, ∀ a b d : Fin 3,
        ‖iteratedFDeriv ℝ m (fun y =>
          akc u (chartAt E₂ q) y a b d) x‖ ≤ C := by
  classical
  let q₀ : aZ := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hcompact : Qp (Icc (0 : ℝ) T ×ˢ K) := isCompact_Icc.prod hK
  have hbounds (a : Fin 3 × Fin 3 × Fin 3) : ∃ C : ℝ,
      ∀ u ∈ Icc (0 : ℝ) T, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ m (fun y =>
          akc u (chartAt E₂ q₀) y a.1 a.2.1 a.2.2) x‖ ≤ C := by
    have hs := psd q₀ a.1 a.2.1 a.2.2
    have hc := (hs.c2C isOpen_univ m).continuousOn
    obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn
      (hc.mono (fun z hz => ⟨hz.1.2.trans_lt hT, mem_univ _⟩))
    exact ⟨C, fun u hu x hx => hC (u, x) ⟨hu, hx⟩⟩
  choose C hC using hbounds
  let D : ℝ := ∑ a : Fin 3 × Fin 3 × Fin 3, max (C a) 0
  refine ⟨D, Finset.sum_nonneg (fun _ _ => le_max_right _ _), ?_⟩
  intro u hu q x hx a b d
  rw [fgO u q₀ q]
  exact (hC (a, b, d) u hu x hx).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ (a, b, d))))
end PoincareMT.nD
end
section
open Set Topology Filter Poincare.Gluing
open scoped Manifold ContDiff
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ}
noncomputable def fV5 (e : ahQ g)
    (h : RiemannianMetric 3 cZ) {R : ℝ} (hR : 1 < R) :
    let := bTW e hR
    let := dEE e hR
    RiemannianMetric 3 (bAY e R) := by
  let := bTW e hR
  let := dEE e hR
  exact h.atF Subtype.val
    (lQt e hR)
theorem w00 (e : ahQ g)
    (h : RiemannianMetric 3 cZ) {R : ℝ} (hR : 1 < R) :
    let := bTW e hR
    let := dEE e hR
    ∀ (x : bAY e R) (u v : TangentSpace (𝓡 3) x),
      (fV5 e h hR).inner x u v = h.inner (x : cZ)
        (mfderiv (𝓡 3) (𝓡 3) Subtype.val x u)
        (mfderiv (𝓡 3) (𝓡 3) Subtype.val x v) := by
  let := bTW e hR
  let := dEE e hR
  dsimp only
  intro x u v
  rfl
theorem pw7 (e : ahQ g)
    (h : RiemannianMetric 3 cZ) {R : ℝ} (hR : 1 < R)
    (aFy : EqOn h.jd g.jd (cbX e R)) :
    let := bP4 e hR
    bK7 (fun _ : Bool => bjs e (R + 1))
      (fun _ => bMA e (show 0 ≤ R + 1 by linarith))
      (bGg e hR) (fun _ => fV5 e h hR) := by
  let := bP4 e hR
  let := bTW e hR
  let := dEE e hR
  have heq (x : bAY e R) (hx : (x : cZ) ∈ cbX e R)
      (u v : TangentSpace (𝓡 3) x) :
      (fV5 e h hR).inner x u v =
        (eUh e hR).inner x u v := by
    rw [w00, lQJ]
    exact congrArg (fun B => B (mfderiv (𝓡 3) (𝓡 3) Subtype.val x u)
      (mfderiv (𝓡 3) (𝓡 3) Subtype.val x v)) (aFy hx)
  dsimp only [bK7]
  intro i j x hx u v
  by_cases hij : i = j
  · subst j
    rw [(bGg e hR).self]
    change (fV5 e h hR).inner x u v =
      (fV5 e h hR).inner x
        (mfderiv (𝓡 3) (𝓡 3) id x u) (mfderiv (𝓡 3) (𝓡 3) id x v)
    rw [mfderiv_id]
    rfl
  · have ht : (bGg e hR).transition i j = bTX e hR :=
      ir1 _ _ hij
    rw [ht] at hx ⊢
    have hxval : (x : cZ) ∈ cbX e R := by
      simpa only [gGc, mem_preimage] using hx
    have bx2 : ((bTX e hR x) : cZ) ∈ cbX e R := by
      rw [gGd e hR hxval]
      exact jQA e hR hxval
    rw [heq x hxval, heq _ bx2]
    exact pw8 e hR x hx u v
noncomputable def jQC (e : ahQ g)
    (h : RiemannianMetric 3 cZ) {R : ℝ} (hR : 1 < R)
    (aFy : EqOn h.jd g.jd (cbX e R)) :
    RiemannianMetric 3 (bJv e hR) := by
  let := bP4 e hR
  exact bof (fun _ : Bool => bjs e (R + 1))
    (fun _ => bMA e (show 0 ≤ R + 1 by linarith))
    (bGg e hR) (gF9 e hR)
    (fun _ => fV5 e h hR)
    (pw7 e h hR aFy)
theorem w01 (e : ahQ g)
    (h : RiemannianMetric 3 cZ) {R : ℝ} (hR : 1 < R)
    (aFy : EqOn h.jd g.jd (cbX e R))
    (i : Bool) :
    let := bTW e hR
    ∀ (x : bAY e R) (u v : TangentSpace (𝓡 3) x),
      h.inner (x : cZ)
        (mfderiv (𝓡 3) (𝓡 3) Subtype.val x u)
        (mfderiv (𝓡 3) (𝓡 3) Subtype.val x v) =
      (jQC e h hR aFy).inner ((bGg e hR).include i x)
        (mfderiv (𝓡 3) (𝓡 3) ((bGg e hR).include i) x u)
        (mfderiv (𝓡 3) (𝓡 3) ((bGg e hR).include i) x v) := by
  let := bTW e hR
  let := bP4 e hR
  dsimp only
  intro x u v
  exact faR (fun _ : Bool => bjs e (R + 1))
    (fun _ => bMA e (show 0 ≤ R + 1 by linarith))
    (bGg e hR) (gF9 e hR)
    (fun _ => fV5 e h hR)
    (pw7 e h hR aFy) i x u v
theorem pw5 (e : ahQ g)
    (h : RiemannianMetric 3 cZ) {R : ℝ} (hR : 1 < R)
    (aFy : EqOn h.jd g.jd (cbX e R))
    (i : Bool) {x : cZ} (hx : x ∈ bjs e (R + 1))
    (u v : Qc (𝓡 3) x) :
    h.inner x u v =
      (jQC e h hR aFy).inner (dc5 e hR i x)
        (mfderiv (𝓡 3) (𝓡 3) (dc5 e hR i) x u)
        (mfderiv (𝓡 3) (𝓡 3) (dc5 e hR i) x v) := by
  let := bP4 e hR
  let := bTW e hR
  let := dEE e hR
  let p : bAY e R := ⟨x, hx⟩
  have hp := w01 e h hR aFy i p u v
  rw [eT1
    (bMA e (show 0 ≤ R + 1 by linarith)) p] at hp
  change h.inner x u v = _ at hp
  rw [show x = (p : cZ) from rfl,
    lQK, pw9]
  exact hp
theorem w0X (e : ahQ g)
    (h : RiemannianMetric 3 cZ) (D : aO h)
    {R : ℝ} (hR : 1 < R)
    (aFy : EqOn h.jd g.jd (cbX e R))
    (m : ℕ) {C : ℝ} (hbound : ∀ x : cZ, D.aah m x ≤ C)
    (D' : aO (jQC e h hR aFy)) (q : bJv e hR) :
    D'.aah m q ≤ C := by
  obtain ⟨i, x, hx, rfl⟩ := pwU e hR q
  rw [← D.ckG D'
    (bMA e (show 0 ≤ R + 1 by linarith))
    (jQy e hR i)
    (fun _ hy => jQx e hR i hy)
    (fun _ hy u v => pw5 e h hR aFy i hy u v) m hx]
  exact hbound x
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.nJ
variable {M X : Type*} [Qb M] [Qb X]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qk M] [Qs M] [T3Space M]
  {m : ℕ} [Qd (Qa ℝ (Fin m)) X] [Qe (𝓡 m) ∞ X]
  [T3Space X] {g : RiemannianMetric 3 M} (N : nJ g)
theorem wTA
    (h : RiemannianMetric m X) (e : Qf M X)
    (hf : Qh (𝓡 3) (𝓡 m) 1 e e.source)
    (hi : Qh (𝓡 m) (𝓡 3) 1 e.symm e.target)
    {c d b A mu L r : ℝ} (hc : -N.epsilon⁻¹ < c) (hcd : c < d) (hdb : d < b)
    (hb : b < N.epsilon⁻¹) (hA : 0 < A)
    (w7 : closure (N.awn b) ⊆ e.source)
    (hbound : ∀ x ∈ closure (N.awn b), ∀ v : Qc (𝓡 3) x,
      g.cV x v ≤ A * h.cV (e x) (mfderiv (𝓡 3) (𝓡 m) e x v))
    (hmu : 0 < mu) (hL : 0 < L) (o8 : 1 < mu * L ^ 2)
    (tO : (2 / N.j9.scale) * A * L ≤ b - d)
    {R : X → ℝ} (fq : ∀ x ∈ N.aa4, mu ≤ R (e x))
    {o : M} (ho : o ∈ N.vQ) (hr : 0 < r)
    (hbounded : BddAbove (R '' h.ball (e o) r))
    (aiA : sSup (R '' h.ball (e o) r) = r⁻¹ ^ 2) :
    closure (h.ball (e o) r) ⊆ e '' N.awn b := by
  have lP : N.vQ ⊆ e.source := fun x hx => w7 (subset_closure (Or.inl hx))
  have isd : Qp (e '' N.vQ) :=
    N.aCB.image_of_continuousOn (e.continuousOn.mono lP)
  have cW : e '' N.aa4 = frontier (e '' N.vQ) := by
    rw [← N.aFw]
    apply e.lOu
    · simpa only [N.aCB.isClosed.closure_eq] using N.aCB
    · simpa only [N.aCB.isClosed.closure_eq] using lP
  apply h.wSv isd.isClosed
    (image_mono (fun _ hx => Or.inl hx)) (mem_image_of_mem e ho) hmu hL o8
    (fun x hx => ?_) (fun s hs => ?_) hr hbounded aiA
  · rw [← cW] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact fq y hy
  · apply N.wSE h e hf hi hc hcd hdb hb hA
      w7 hbound _ ho
    exact (mul_le_mul_of_nonneg_left hs.le
      (mul_nonneg (div_nonneg (by norm_num) N.j9.iO.le) hA.le)).trans tO
theorem wS9 [ConnectedSpace X]
    (h : RiemannianMetric m X) (hcomplete : mC h)
    (e : Qf M X)
    (hf : Qh (𝓡 3) (𝓡 m) 1 e e.source)
    (hi : Qh (𝓡 m) (𝓡 3) 1 e.symm e.target)
    {c d b A mu L : ℝ} (hc : -N.epsilon⁻¹ < c) (hcd : c < d) (hdb : d < b)
    (hb : b < N.epsilon⁻¹) (hA : 0 < A)
    (w7 : closure (N.awn b) ⊆ e.source)
    (hbound : ∀ x ∈ closure (N.awn b), ∀ v : Qc (𝓡 3) x,
      g.cV x v ≤ A * h.cV (e x) (mfderiv (𝓡 3) (𝓡 m) e x v))
    (hmu : 0 < mu) (hL : 0 < L) (o8 : 1 < mu * L ^ 2)
    (tO : (2 / N.j9.scale) * A * L ≤ b - d)
    {R : X → ℝ} (hR : Ql R)
    (fq : ∀ x ∈ N.aa4, mu ≤ R (e x))
    {o : M} (ho : o ∈ N.vQ) (hRo : 0 < R (e o)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ (Real.sqrt (R (e o)))⁻¹ ∧
      sSup (R '' h.ball (e o) r) = r⁻¹ ^ 2 ∧
      Qp (closure (h.ball (e o) r)) ∧
      closure (h.ball (e o) r) ⊆ e '' N.awn b := by
  obtain ⟨r, hr, hrr, hnorm, hcompact⟩ :=
    h.psR hcomplete hR (e o) hRo
  have hbounded : BddAbove (R '' h.ball (e o) r) :=
    (hcompact.image hR).bddAbove.mono (image_mono subset_closure)
  exact ⟨r, hr, hrr, hnorm, hcompact,
    N.wTA h e hf hi hc hcd hdb hb hA
      w7 hbound hmu hL o8 tO fq ho hr hbounded hnorm⟩
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.nD
variable {n : ℕ} {M X : Type*} [Qb M] [Qb X]
  [Qd (Qa ℝ (Fin n)) M]
  [Qd (Qa ℝ (Fin n)) X]
  [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ X] [T2Space X]
  {g : RiemannianMetric n M} {h : RiemannianMetric n X}
  (f : Qu (𝓡 n) (𝓡 n) M X ∞) (hf : ame g h f 1)
  (D : aO g) (D' : aO h)
include hf
theorem gFq (x : M) : D'.aF (f x) = D.aF x := by
  symm
  simpa only [div_one] using
    D.dEn D' (by norm_num : (0 : ℝ) < 1)
      isOpen_univ f.contMDiff.contMDiffOn
      (fun y _ v w => by simpa only [one_mul] using (hf y v w).symm) (mem_univ x)
theorem psq (x : M) :
    D'.laplacian D'.aF (f x) + 2 * D'.z6 (f x) =
      D.laplacian D.aF x + 2 * D.z6 x := by
  symm
  simpa only [one_pow, div_one] using
    D.fU7 D' (by norm_num : (0 : ℝ) < 1)
      isOpen_univ f.contMDiff.contMDiffOn
      (fun y _ v w => by simpa only [one_mul] using (hf y v w).symm) (mem_univ x)
end PoincareMT.nD
namespace PoincareMT.nD
variable {M X : Type*} [Qb M] [Qb X]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qd (Qa ℝ (Fin 3)) X]
  [Qe (𝓡 3) ∞ M] [Qe (𝓡 3) ∞ X] [T2Space X]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 X}
  (f : Qu (𝓡 3) (𝓡 3) M X ∞) (hf : ame g h f 1)
  (D : aO g) (D' : aO h)
include hf
theorem psp (x : M) :
    aje h D' (f x) = aje g D x := by
  symm
  simpa only [Real.one_rpow, div_one] using
    gFJ D D' (by norm_num : (0 : ℝ) < 1)
      isOpen_univ f.contMDiff.contMDiffOn
      (fun y _ v w => by simpa only [one_mul] using (hf y v w).symm) (mem_univ x)
theorem ptE (U : Set M) :
    aem h D' (f '' U) = aem g D U := by
  simp only [aem, ← image_eq_range, image_image]
  have heq : (fun x => D'.aF (f x)) = D.aF := by
    funext x
    exact gFq f hf D D' x
  rw [heq]
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.M13
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [T2Space M]
  {g : RiemannianMetric 3 M}
theorem lOa (D : aO g)
    (Q : ℝ) (hQ : 0 < Q) (X : Set M) :
    aem (ado g Q hQ) (aol D Q hQ) X =
      aem g D X / Q := by
  change (⨆ z : X, (aol D Q hQ).aF z.1) =
    (⨆ z : X, D.aF z.1) / Q
  simp_rw [dEp, div_eq_mul_inv]
  simpa only [smul_eq_mul, mul_comm] using
    (Real.smul_iSup_of_nonneg (inv_nonneg.mpr hQ.le)
      (fun z : X => D.aF z.1)).symm
theorem ptP (D : aO g)
    (Q : ℝ) (hQ : 0 < Q) (X : Set M)
    (hS : 0 ≤ aem g D X) (p : ℝ) :
    aem (ado g Q hQ) (aol D Q hQ) X ^ p =
      Q ^ (-p) * aem g D X ^ p := by
  rw [lOa D Q hQ X,
    Real.div_rpow hS hQ.le, Real.rpow_neg hQ.le, div_eq_mul_inv, mul_comm]
theorem lNe (D : aO g)
    (Q : ℝ) (hQ : 0 < Q) (x : M) :
    aje (ado g Q hQ) (aol D Q hQ) x =
      aje g D x / Q ^ (3 / 2 : ℝ) := by
  apply gFJ
    (aol D Q hQ) D hQ (f := id) isOpen_univ
    contMDiff_id.contMDiffOn ?_ (mem_univ x)
  intro y _ v w
  simp only [mfderiv_id, ContinuousLinearMap.id_apply, id_eq, bHZ]
end PoincareMT.M13
namespace PoincareMT.M13
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [T2Space M] {g : RiemannianMetric n M}
theorem lNf (D : aO g)
    (Q : ℝ) (hQ : 0 < Q) (x : M) :
    (aol D Q hQ).laplacian
        (aol D Q hQ).aF x +
      2 * (aol D Q hQ).z6 x =
      (D.laplacian D.aF x + 2 * D.z6 x) / Q ^ 2 := by
  apply (aol D Q hQ).fU7
    D hQ (f := id) isOpen_univ contMDiff_id.contMDiffOn ?_ (mem_univ x)
  intro y _ v w
  simp only [mfderiv_id, ContinuousLinearMap.id_apply, id_eq, bHZ]
end PoincareMT.M13
namespace PoincareMT.nJ
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qk M] [Qs M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : nJ g)
omit [T2Space M] in
theorem ptQ {X : Set M} (hX : X ⊆ N.carrier) :
    BddAbove (range (fun z : X => N.connection.aF z.1)) := by
  obtain ⟨o, ho⟩ := N.aA1
  have hoc : o ∈ N.carrier := by
    rw [N.ar6] at ho
    have ho' := interior_subset ho
    rw [N.al8] at ho'
    exact ho'.1
  obtain ⟨b, _, hb⟩ := N.aKj
  refine ⟨b * N.connection.aF o, ?_⟩
  rintro r ⟨z, rfl⟩
  exact hb o hoc z.1 (hX z.2)
omit [T2Space M] in
theorem lOb {X : Set M} (hX : X ⊆ N.carrier) (hne : X.Nonempty) :
    0 < aem g N.connection X := by
  obtain ⟨x, hx⟩ := hne
  exact (N.ahx x (hX hx)).trans_le
    (le_csSup (N.ptQ hX) ⟨⟨x, hx⟩, rfl⟩)
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.d5
theorem ird
    {n : ℕ} (C : d5 n) (gM : C.metric)
    (DM : @aO n C.carrier C.topologicalSpace C.chartedSpace C.isManifold gM)
    (q : C.carrier) (t : ℝ) (p : EuclideanSpace ℝ (Fin n))
    (hp :
      letI : TopologicalSpace C.carrier := C.topologicalSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
      p ∈ (extChartAt (𝓡 n) q).target)
    (gE : RiemannianMetric n (EuclideanSpace ℝ (Fin n))) (DE : aO gE)
    (h : ∀ᶠ x in 𝓝 p, ∀ a b : Fin n,
      gE.jd x (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b) =
      C.ahT q (fun _ y v w => C.aGK gM y v w) a b (t, x)) :
    letI : TopologicalSpace C.carrier := C.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
    letI : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
    DE.laplacian DE.aF p + 2 * DE.z6 p =
      DM.laplacian DM.aF ((extChartAt (𝓡 n) q).symm p) +
        2 * DM.z6 ((extChartAt (𝓡 n) q).symm p) := by
  let : TopologicalSpace C.carrier := C.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
  let : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
  let : T2Space C.carrier := C.t2Space
  obtain ⟨V, hVo, hpV, hf, hm⟩ := C.ptU
    gM q t p hp gE h
  simpa only [one_mul, one_pow, div_one] using
    DE.fU7 DM (Q := 1) (by norm_num) hVo hf
      (fun x hx v w => (hm x hx v w).trans (one_mul _).symm) hpV
end PoincareMT.d5
namespace PoincareMT.abI
theorem ird
    {J : Set ℝ} {L : akC.{u} J} {F : uO.{u}}
    {origin scale : ℝ} {K : Set ℝ} {U : Set L.rS.carrier}
    (e : abI F L.rS origin scale K U)
    (hU : IsOpen U) (q : L.rS.carrier)
    {s : ℝ} (hs : s ∈ K) (p : EuclideanSpace ℝ (Fin 3))
    (hp : p ∈ (extChartAt (𝓡 3) q).target ∧ (extChartAt (𝓡 3) q).symm p ∈ U)
    (gE : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3))) (DE : aO gE)
    (h : ∀ᶠ x in 𝓝 p, ∀ a b : Fin 3,
      gE.jd x (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b) = azQ e q a b (s, x)) :
    let z := e.aaF s hs ((extChartAt (𝓡 3) q).symm p)
    DE.laplacian DE.aF p + 2 * DE.z6 p =
      ((F.connection z.1).laplacian (F.connection z.1).aF z.2 +
        2 * (F.connection z.1).z6 z.2) / scale ^ 2 := by
  obtain ⟨V, hVo, hpV, hf, hm⟩ := e.ptV
    hU q hs p hp gE h
  exact DE.fU7
    (F.connection (origin + s / scale)) e.iO hVo hf hm hpV
end PoincareMT.abI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.d5
theorem irf
    (C : d5 3) (gM : C.metric)
    (DM : @aO 3 C.carrier C.topologicalSpace C.chartedSpace C.isManifold gM)
    (q : C.carrier) (t : ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (hp :
      letI : TopologicalSpace C.carrier := C.topologicalSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) C.carrier := C.chartedSpace
      p ∈ (extChartAt (𝓡 3) q).target)
    (gE : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3))) (DE : aO gE)
    (h : ∀ᶠ x in 𝓝 p, ∀ a b : Fin 3,
      gE.jd x (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b) =
      C.ahT q (fun _ y v w => C.aGK gM y v w) a b (t, x)) :
    letI : TopologicalSpace C.carrier := C.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) C.carrier := C.chartedSpace
    letI : IsManifold (𝓡 3) ∞ C.carrier := C.isManifold
    aje gE DE p = aje gM DM ((extChartAt (𝓡 3) q).symm p) := by
  let : TopologicalSpace C.carrier := C.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) C.carrier := C.chartedSpace
  let : IsManifold (𝓡 3) ∞ C.carrier := C.isManifold
  let : T2Space C.carrier := C.t2Space
  obtain ⟨V, hVo, hpV, hf, hm⟩ := C.ptU
    gM q t p hp gE h
  simpa only [one_mul, Real.one_rpow, div_one] using
    gFJ DE DM (Q := 1) (by norm_num) hVo hf
      (fun x hx v w => (hm x hx v w).trans (one_mul _).symm) hpV
end PoincareMT.d5
namespace PoincareMT.abI
theorem irf
    {J : Set ℝ} {L : akC.{u} J} {F : uO.{u}}
    {origin scale : ℝ} {K : Set ℝ} {U : Set L.rS.carrier}
    (e : abI F L.rS origin scale K U)
    (hU : IsOpen U) (q : L.rS.carrier)
    {s : ℝ} (hs : s ∈ K) (p : EuclideanSpace ℝ (Fin 3))
    (hp : p ∈ (extChartAt (𝓡 3) q).target ∧ (extChartAt (𝓡 3) q).symm p ∈ U)
    (gE : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3))) (DE : aO gE)
    (h : ∀ᶠ x in 𝓝 p, ∀ a b : Fin 3,
      gE.jd x (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b) = azQ e q a b (s, x)) :
    let z := e.aaF s hs ((extChartAt (𝓡 3) q).symm p)
    aje gE DE p =
      aje (F.metric z.1) (F.connection z.1) z.2 / scale ^ (3 / 2 : ℝ) := by
  obtain ⟨V, hVo, hpV, hf, hm⟩ := e.ptV
    hU q hs p hp gE h
  exact gFJ DE (F.connection (origin + s / scale))
    e.iO hVo hf hm hpV
end PoincareMT.abI
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
namespace PoincareMT.bY
theorem ptO
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {J : Set ℝ} (F : bY n M J) (m : ℕ) :
    Qw (fun p : ℝ × M => (F.connection p.1).aah m p.2)
      (J ×ˢ univ) := by
  have hsq := (M04.contMDiffOn_flow_curvatureDerivativeEnergy F m).continuousOn
  apply hsq.sqrt.congr
  intro p _hp
  change (F.connection p.1).aah m p.2 =
    Real.sqrt (((F.connection p.1).aah m p.2) ^ 2)
  rw [Real.sqrt_sq_eq_abs]
  exact (abs_of_nonneg (Real.sqrt_nonneg _)).symm
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
open M04
theorem wRH : (a7S 3).Nonempty := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  refine ⟨(b 0, b 1), b.orthonormal.norm_eq_one 0, b.orthonormal.norm_eq_one 1, ?_⟩
  rw [b.inner_eq_ite]
  norm_num
noncomputable def cuQ
    {g : RiemannianMetric 3 (Qa ℝ (Fin 3))} (D : aO g)
    (x : Qa ℝ (Fin 3)) : ℝ :=
  sInf (range (fun p : a7S 3 =>
    D.jW x p.1.1 p.1.2 p.1.1 p.1.2 / aj1 g x p.1.1 p.1.2))
theorem lMP
    {g : RiemannianMetric 3 (Qa ℝ (Fin 3))} (D : aO g)
    (x : Qa ℝ (Fin 3)) {c : ℝ}
    (h : ∀ p ∈ a7S 3,
      c ≤ D.jW x p.1 p.2 p.1 p.2 / aj1 g x p.1 p.2) :
    c ≤ cuQ D x := by
  obtain ⟨p, hp⟩ := wRH
  unfold cuQ
  apply le_csInf
  · exact ⟨_, ⟨⟨p, hp⟩, rfl⟩⟩
  · rintro y ⟨q, rfl⟩
    exact h q.1 q.2
theorem prH
    {g : RiemannianMetric 3 (Qa ℝ (Fin 3))} (D : aO g)
    (x : Qa ℝ (Fin 3))
    (p : Qa ℝ (Fin 3) × Qa ℝ (Fin 3))
    (hp : p ∈ a7S 3) :
    cuQ D x ≤ D.jW x p.1 p.2 p.1 p.2 / aj1 g x p.1 p.2 := by
  unfold cuQ
  apply csInf_le
  · refine ⟨-D.iQ x, ?_⟩
    rintro y ⟨q, rfl⟩
    exact ptC D x q.1.1 q.1.2
      (cAr g x q.1.1 q.1.2
        (gFj q.2))
  · exact ⟨⟨p, hp⟩, rfl⟩
set_option maxHeartbeats 800000 in
theorem wRI {J : Set ℝ}
    (F : bY 3 (Qa ℝ (Fin 3)) J) :
    Ql (fun z : J × Qa ℝ (Fin 3) =>
      cuQ (F.connection z.1.1) z.2) := by
  let E := Qa ℝ (Fin 3)
  let P := a7S 3
  let : CompactSpace P := isCompact_iff_compactSpace.mp (d7C 3)
  let f := fun (z : J × E) (p : P) =>
    (F.connection z.1.1).jW z.2 p.1.1 p.1.2 p.1.1 p.1.2 /
      aj1 (F.metric z.1.1) z.2 p.1.1 p.1.2
  have hc : Ql (Function.uncurry f) := by
    apply continuousOn_univ.mp
    exact (lN3 F).comp
      (((continuous_subtype_val.comp continuous_fst.fst).prodMk
        (continuous_fst.snd.prodMk
          (continuous_subtype_val.comp continuous_snd))).continuousOn)
      (fun z _ => ⟨z.1.1.2, mem_univ _, z.2.2⟩)
  simpa only [image_univ, cuQ] using
    (isCompact_univ (X := P)).continuous_sInf hc
set_option maxHeartbeats 800000 in
theorem ptR {J : Set ℝ}
    (F : bY 3 (Qa ℝ (Fin 3)) J) {t : ℝ} (ht : t ∈ J) :
    Ql (cuQ (F.connection t)) := by
  have h := (wRI F).comp
    (continuous_const.prodMk continuous_id : Ql
      (fun x : Qa ℝ (Fin 3) => ((⟨t, ht⟩ : J), x)))
  convert! h using 1
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
open M04
theorem wNy
    {T B C : ℝ} (hT : 0 < T) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (F : bY 3 (Qa ℝ (Fin 3)) (Icc 0 T))
    (hbound : ∀ t ∈ Icc 0 T, ∀ x, (F.connection t).iQ x ≤ B)
    (oC : (F.connection 0).ahW)
    (rho : Qa ℝ (Fin 3) → ℝ)
    (jD : Qq (𝓡 3) 𝓘(ℝ, ℝ) ∞ rho) (bK3 : ∀ x, 1 ≤ rho x)
    (hcompact : ∀ R : ℝ, Qp {x | rho x ≤ R})
    (ab7 : ∀ t ∈ Icc 0 T, ∀ x, (F.connection t).laplacian rho x ≤ C * rho x) :
    ∀ t ∈ Icc 0 T, (F.connection t).ahW := by
  let E := Qa ℝ (Fin 3)
  let q := fun s (z : E × (E × E)) =>
    (F.connection s).jW z.1 z.2.1 z.2.2 z.2.1 z.2.2 /
      aj1 (F.metric s) z.1 z.2.1 z.2.2
  have acN (s : ℝ) (x : E) (p : E × E) (hp : p ∈ a7S 3) :
      0 < aj1 (F.metric s) x p.1 p.2 :=
    cAr _ _ _ _ (gFj hp)
  have nW (s : ℝ) (hs : s ∈ Icc 0 T) (z : E × (E × E))
      (hz : z.2 ∈ a7S 3) : -B ≤ q s z :=
    (neg_le_neg (hbound s hs z.1)).trans
      (ptC (F.connection s) z.1 z.2.1 z.2.2
        (acN s z.1 z.2 hz))
  have hscalar (s : ℝ) (hs : s ∈ Icc 0 T) (x : E) :
      (F.connection s).aF x ≤ 9 * B := by
    have h := M10.cS3 (F.metric s) (F.connection s) x
    norm_num only [Nat.cast_ofNat, show (3 : ℝ) ^ 2 = 9 by norm_num] at h
    exact (le_abs_self _).trans (h.trans
      (mul_le_mul_of_nonneg_left (hbound s hs x) (by norm_num)))
  have c15 : ∀ t ∈ Icc 0 T, ∀ x : E, ∀ p ∈ a7S 3,
      0 ≤ q t (x, p) := by
    intro t ht x p hp
    by_contra hbad
    have hneg : q t (x, p) < 0 := lt_of_not_ge hbad
    let A := 11 * B
    let L := C + A
    have hL : 0 ≤ L := add_nonneg hC (mul_nonneg (by norm_num) hB)
    let eps := -q t (x, p) / (2 * Real.exp (L * t) * rho x)
    have oQ : 0 < eps := div_pos (neg_pos.mpr hneg)
      (mul_pos (mul_pos (by norm_num) (Real.exp_pos _))
        (lt_of_lt_of_le zero_lt_one (bK3 x)))
    let R := max (rho x + 1) (B / eps + 1)
    let K : Set E := {y | rho y ≤ R}
    let S := K ×ˢ a7S 3
    have hxK : x ∈ K :=
      (le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1)).trans (le_max_left _ _)
    have dQm : B < eps * R := by
      have h := mul_le_mul_of_nonneg_left (le_max_right (rho x + 1) (B / eps + 1)) oQ.le
      have irW : eps * (B / eps) = B := by field_simp
      rw [mul_add, irW, mul_one] at h
      dsimp only [R]
      linarith
    let w := fun s (z : E × (E × E)) => q s z + eps * Real.exp (L * s) * rho z.1
    let velocity := fun s (z : E × (E × E)) =>
      gFH (F.connection s) z.1 z.2.1 z.2.2 +
        eps * Real.exp (L * s) * L * rho z.1
    have hw : Qw (Function.uncurry w) (Icc 0 T ×ˢ S) := by
      apply ((lN3 F).mono
        (prod_mono (Subset.refl _) (prod_mono (subset_univ K) (Subset.refl _)))).add
      exact ((continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).mul
        (jD.continuous.comp continuous_snd.fst)).continuousOn
    have hdw : ∀ s ∈ Icc 0 T, ∀ z ∈ S,
        HasDerivWithinAt (fun r => w r z) (velocity s z) (Icc 0 T) s := by
      intro s hs z hz
      have hdq := ptw F s hs z.1 z.2.1 z.2.2
        (acN s z.1 z.2 hz.2)
      have eHS := ((hasDerivAt_id s).const_mul L).exp
      have hb := ((eHS.const_mul eps).mul_const (rho z.1)).hasDerivWithinAt
        (s := Icc 0 T)
      convert! hdq.add hb using 1
      simp only [id_eq, mul_one]
      ring
    have fVr (z : E × (E × E)) (hz : z ∈ S) : 0 ≤ w 0 z := by
      have hq0 : 0 ≤ q 0 z := div_nonneg (oC z.1 z.2.1 z.2.2)
        (acN 0 z.1 z.2 hz.2).le
      have hterm := mul_nonneg oQ.le (le_trans zero_le_one (bK3 z.1))
      simpa only [w, mul_zero, Real.exp_zero, mul_one] using add_nonneg hq0 hterm
    have dRv : ∀ s ∈ Ioc 0 T, ∀ z ∈ S,
        (∀ y ∈ S, w s z ≤ w s y) → w s z < 0 →
          -(-A) * w s z ≤ velocity s z := by
      intro s hs z hz hmin dbE
      have hsJ : s ∈ Icc 0 T := ⟨hs.1.le, hs.2⟩
      let a := eps * Real.exp (L * s)
      have ha : 0 ≤ a := mul_nonneg oQ.le (Real.exp_nonneg _)
      have cy8 : 0 ≤ rho z.1 := le_trans zero_le_one (bK3 z.1)
      have hexp : 1 ≤ Real.exp (L * s) := Real.one_le_exp (mul_nonneg hL hs.1.le)
      have b93 : rho z.1 < R := by
        by_contra h
        have h1 := mul_le_mul_of_nonneg_left (le_of_not_gt h) oQ.le
        have h2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp oQ.le) cy8
        have h3 := nW s hsJ z hz.2
        dsimp only [w] at dbE
        nlinarith
      let U : Set E := {y | rho y < R}
      have hU : IsOpen U := isOpen_lt jD.continuous continuous_const
      let f := fun y : E => w s z - a * rho y
      have cYs : Qq (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => a * rho y) :=
        (contDiff_const.mul contDiff_id).contMDiff.comp jD
      have hf : Qq (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := contMDiff_const.sub cYs
      have jPz : ∀ y ∈ U, ∀ u v : Qc (𝓡 3) y,
          f y * aj1 (F.metric s) y u v ≤
            (F.connection s).jW y u v u v := by
        intro y hy u v
        apply gwP (F.connection s) y (f y)
        intro p' hp'
        have hyK : y ∈ K := (show rho y < R from hy).le
        have hm := hmin (y, p') ⟨hyK, hp'⟩
        change w s z ≤ q s (y, p') + a * rho y at hm
        change w s z - a * rho y ≤ q s (y, p')
        linarith
      have hfx : f z.1 = q s z := by dsimp only [f, w, a]; ring
      have aag : (F.connection s).jW z.1 z.2.1 z.2.2 z.2.1 z.2.2 =
          f z.1 * aj1 (F.metric s) z.1 z.2.1 z.2.2 := by
        rw [hfx]
        exact (div_mul_cancel₀ _ (acN s z.1 z.2 hz.2).ne').symm
      have hv := ptx (F.connection s) hf hU b93
        jPz z.2.1 z.2.2 (acN s z.1 z.2 hz.2) aag
      have lN4 : (F.connection s).laplacian f z.1 =
          -a * (F.connection s).laplacian rho z.1 := by
        dsimp only [f]
        rw [(F.connection s).laplacian_sub contMDiff_const cYs,
          M10.flT, (F.connection s).beZ]
        ring
      rw [lN4, hfx] at hv
      have dxX : q s z < 0 := by
        have afcB := mul_nonneg ha cy8
        change q s z + a * rho z.1 < 0 at dbE
        linarith
      have hcoeff : (F.connection s).aF z.1 - 2 * q s z ≤ A := by
        have h1 := hscalar s hsJ z.1
        have h2 := nW s hsJ z hz.2
        dsimp only [A]
        linarith
      have a2z : A * q s z ≤ q s z *
          ((F.connection s).aF z.1 - 2 * q s z) := by
        simpa only [mul_comm] using mul_le_mul_of_nonpos_left hcoeff dxX.le
      have hbar := mul_le_mul_of_nonneg_left (ab7 s hsJ z.1) ha
      change -(-A) * (q s z + a * rho z.1) ≤
        gFH (F.connection s) z.1 z.2.1 z.2.2 + a * L * rho z.1
      dsimp only [L]
      nlinarith only [hv, a2z, hbar]
    have hnonneg := jPC
      ((hcompact R).prod (d7C 3)) (K := -A) hT
      w velocity hw hdw dRv fVr t ht (x, p) ⟨hxK, hp⟩
    have heq : eps * Real.exp (L * t) * rho x = -q t (x, p) / 2 := by
      have lOc : rho x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (bK3 x))
      dsimp only [eps]
      field_simp [lOc]
    dsimp only [w] at hnonneg
    rw [heq] at hnonneg
    linarith
  intro t ht x u v
  have h := gwP (F.connection t) x 0 (c15 t ht x) u v
  simpa only [zero_mul] using h
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH (bcl)
end PoincareMT.M04
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
namespace PoincareMT.aO
alias dPh := PoincareMT.aO.bRZ
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ}
def itp (e : ahQ g) : Set cZ :=
  e.vQ ∪ e.coordinate '' (univ ×ˢ Icc (0 : ℝ) 1)
theorem pxp (e : ahQ g) :
    Qp (itp e) := by
  apply e.b6I.union
  apply (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
  apply e.av5.continuousOn.mono
  intro z hz
  exact ⟨mem_univ _, by
    change -e.collar < z.2
    have h := hz.2.1
    linarith [e.bm3]⟩
theorem w15 (e : ahQ g)
    {x : cZ} (hx : x ∉ itp e) :
    ∃ z : amy, 1 < z.2 ∧ e.coordinate z = x := by
  have aj8 : x ∉ e.vQ := fun h => hx (Or.inl h)
  have o7 : x ∈ e.carrier := by
    rw [e.aCZ]
    refine ⟨mem_univ _, fun hb => aj8 ?_⟩
    rw [e.dD9]
    exact (show g.edist 0 x < ENNReal.ofReal e.radius from hb).le
  refine ⟨e.inverse x, ?_, e.aZ2 o7⟩
  by_contra h
  apply hx
  exact Or.inr ⟨e.inverse x, ⟨mem_univ _, e.inverse_domain x o7, le_of_not_gt h⟩,
    e.aZ2 o7⟩
theorem pxq (D : aO g)
    (e : ahQ g) (x : cZ) :
    ∃ y ∈ itp e, D.aF x = D.aF y ∧
      ∀ k : ℕ, D.aah k x = D.aah k y := by
  by_cases hx : x ∈ itp e
  · exact ⟨x, hx, rfl, fun _ => rfl⟩
  obtain ⟨z, hz, rfl⟩ := w15 e hx
  have hzpos : 0 < z.2 := zero_lt_one.trans hz
  have hsum : z.2 + (1 - z.2) = 1 := by ring
  have hpos : 0 < z.2 + (1 - z.2) := by rw [hsum]; exact zero_lt_one
  refine ⟨e.coordinate (z.1, 1), Or.inr ⟨(z.1, 1), ?_, rfl⟩, ?_, ?_⟩
  · exact ⟨mem_univ _, zero_le_one, le_rfl⟩
  · simpa only [hsum] using w16 D e (1 - z.2) hzpos hpos
  · intro k
    simpa only [hsum] using w17 D e (1 - z.2) hzpos hpos k
theorem w18 (D : aO g)
    (e : ahQ g) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : cZ, D.aah k x ≤ C := by
  obtain ⟨C, hC0, hC⟩ :=
    w19 D k (pxp e)
  refine ⟨C, hC0, fun x => ?_⟩
  obtain ⟨y, hy, _, hnorm⟩ := pxq D e x
  rw [hnorm k]
  exact hC y hy
theorem w2a (D : aO g)
    (e : ahQ g)
    (hpos : ∀ x ∈ itp e, 0 < D.aF x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : cZ,
      C⁻¹ ≤ D.aF x ∧ D.aF x ≤ C := by
  obtain ⟨C, hC0, hC⟩ :=
    w2b D (pxp e) hpos
  refine ⟨C, hC0, fun x => ?_⟩
  obtain ⟨y, hy, hscalar, _⟩ := pxq D e x
  rw [hscalar]
  exact hC y hy
theorem w1Z (g₀ : k5)
    (hpos : ∀ x : cZ, 0 < g₀.connection.aF x) :
    Nonempty (aHV g₀) := by
  obtain ⟨C, hC0, hC⟩ := w2a g₀.connection g₀.s9
    (fun x _ => hpos x)
  obtain ⟨V, hV0, hV⟩ := w2c g₀
  exact ⟨{
    bDf := C
    cJv := hC0
    fUs := hC
    gEf := V
    jM7 := hV0
    wEH := hV
    fUt :=
      w18 g₀.connection g₀.s9 }⟩
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
namespace PoincareMT.nD
noncomputable def wXG (a : ℝ) (ha : 0 < a)
    (hapi : a ≤ Real.pi / 2) (hn : aSj a Real.pi = Real.sqrt 2) :
    k5 where
  metric := bDk a ha hapi
  connection := lPH a ha hapi
  complete := wXz ha hapi
  bk5 := wWQ ha hapi (lPH a ha hapi)
  apb := wWF a ha hapi
  s9 := wXk ha hapi hn
  gEB := wWU ha hapi (lPH a ha hapi)
theorem wNs : Nonempty k5 := by
  obtain ⟨a, ha, hn⟩ := wXa
  exact ⟨wXG a ha.1 ha.2.le hn⟩
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nD
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
variable {J : Set ℝ} {L : akC.{u} J}
private local instance : Qb L.carrier.carrier := L.carrier.topologicalSpace
private local instance : Qd E₃ L.carrier.carrier := L.carrier.chartedSpace
private local instance : Qe (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
theorem wQc
    {G : uO.{u}} {origin scale : ℝ} {K : Set ℝ}
    {U : Set L.rS.carrier}
    (e : abI G L.rS origin scale K U)
    (q : L.rS.carrier) {s : ℝ} (hs : s ∈ K) (y v w : E₃) :
    bJp e q s y v w =
      e.abL s hs ((extChartAt (𝓡 3) q).symm y)
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm y v)
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm y w) := by
  let c := extChartAt (𝓡 3) q
  let f := e.forward s hs
  let : Qo (Qc (𝓡 3) (f (c.symm y))) := by
    unfold TangentSpace
    infer_instance
  let : Qy ℝ (Qc (𝓡 3) (f (c.symm y))) := by
    unfold TangentSpace
    infer_instance
  let A : E₃ →L[ℝ] Qc (𝓡 3) (f (c.symm y)) :=
    (mfderiv (𝓡 3) (𝓡 3) f (c.symm y)).comp
    (mfderiv (𝓡 3) (𝓡 3) c.symm y)
  let B : E₃ →L[ℝ] E₃ →L[ℝ] ℝ := scale •
    ((G.metric (origin + s / scale)).inner (f (c.symm y))).bilinearComp A A
  have hB : bJp e q s y = B := by
    have hc : (fun a b => azQ e q a b (s, y)) =
        (fun a b => B (PiLp.single 2 a 1) (PiLp.single 2 b 1)) := by
      funext a b
      simp only [azQ, dif_pos hs, EuclideanSpace.basisFun_apply]
      rfl
    exact (congrArg (ContinuousLinearMap.a77
      (p := 2) (q := 2) (𝕜 := ℝ)) hc).trans
        (ContinuousLinearMap.fU2 B)
  rw [hB]
  rfl
theorem jPh (q : L.rS.carrier) (s : ℝ) (y v w : E₃) :
    bJq L q s y v w =
      (L.flow.metric s).inner ((extChartAt (𝓡 3) q).symm y)
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm y v)
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm y w) := by
  let c := extChartAt (𝓡 3) q
  let : Qo (Qc (𝓡 3) (c.symm y)) := by
    unfold TangentSpace
    infer_instance
  let : Qy ℝ (Qc (𝓡 3) (c.symm y)) := by
    unfold TangentSpace
    infer_instance
  let A : E₃ →L[ℝ] Qc (𝓡 3) (c.symm y) := mfderiv (𝓡 3) (𝓡 3) c.symm y
  let B : E₃ →L[ℝ] E₃ →L[ℝ] ℝ :=
    ((L.flow.metric s).inner (c.symm y)).bilinearComp A A
  have hB : bJq L q s y = B := by
    have hc : (fun a b => d5.ahT L.carrier q
        (fun t x v w => (L.flow.metric t).inner x v w) a b (s, y)) =
        (fun a b => B (PiLp.single 2 a 1) (PiLp.single 2 b 1)) := by
      funext a b
      simp only [d5.ahT, EuclideanSpace.basisFun_apply]
      rfl
    exact (congrArg (ContinuousLinearMap.a77
      (p := 2) (q := 2) (𝕜 := ℝ)) hc).trans
        (ContinuousLinearMap.fU2 B)
  rw [hB]
  rfl
theorem jO4
    {G : uO.{u}} {origin scale : ℝ} {K : Set ℝ}
    {U : Set L.rS.carrier}
    (e : abI G L.rS origin scale K U)
    (q : L.rS.carrier) {s : ℝ} (hs : s ∈ K)
    {E : Type*} [Qo E] [Qy ℝ E]
    {φ : E → L.rS.carrier} {x : E}
    (hφ : Qn 𝓘(ℝ, E) (𝓡 3) φ x)
    (hq : φ x ∈ (extChartAt (𝓡 3) q).source) (v w : E) :
    ((bJp e q s ((extChartAt (𝓡 3) q) (φ x))).bilinearComp
      (fderiv ℝ ((extChartAt (𝓡 3) q) ∘ φ) x)
      (fderiv ℝ ((extChartAt (𝓡 3) q) ∘ φ) x)) v w =
      e.abL s hs (φ x)
        (mfderiv 𝓘(ℝ, E) (𝓡 3) φ x v) (mfderiv 𝓘(ℝ, E) (𝓡 3) φ x w) := by
  have hd := gFy q hφ hq
  change bJp e q s ((extChartAt (𝓡 3) q) (φ x)) _ _ = _
  rw [wQc e q hs]
  have hv := congrArg (fun A => A v) hd
  have hw := congrArg (fun A => A w) hd
  exact (congrArg₂ (fun V W : E₃ => e.abL s hs
    ((extChartAt (𝓡 3) q).symm ((extChartAt (𝓡 3) q) (φ x))) V W) hv hw).trans
      (congrArg (fun Y : L.rS.carrier => e.abL s hs Y
        (mfderiv 𝓘(ℝ, E) (𝓡 3) φ x v) (mfderiv 𝓘(ℝ, E) (𝓡 3) φ x w))
        ((extChartAt (𝓡 3) q).left_inv hq))
theorem jO5
    (q : L.rS.carrier) (s : ℝ)
    {E : Type*} [Qo E] [Qy ℝ E]
    {φ : E → L.rS.carrier} {x : E}
    (hφ : Qn 𝓘(ℝ, E) (𝓡 3) φ x)
    (hq : φ x ∈ (extChartAt (𝓡 3) q).source) (v w : E) :
    ((bJq L q s ((extChartAt (𝓡 3) q) (φ x))).bilinearComp
      (fderiv ℝ ((extChartAt (𝓡 3) q) ∘ φ) x)
      (fderiv ℝ ((extChartAt (𝓡 3) q) ∘ φ) x)) v w =
      (L.flow.metric s).inner (φ x)
        (mfderiv 𝓘(ℝ, E) (𝓡 3) φ x v) (mfderiv 𝓘(ℝ, E) (𝓡 3) φ x w) := by
  have hd := gFy q hφ hq
  change bJq L q s ((extChartAt (𝓡 3) q) (φ x)) _ _ = _
  rw [jPh]
  have hv := congrArg (fun A => A v) hd
  have hw := congrArg (fun A => A w) hd
  exact (congrArg₂ (fun V W : E₃ => (L.flow.metric s).inner
    ((extChartAt (𝓡 3) q).symm ((extChartAt (𝓡 3) q) (φ x))) V W) hv hw).trans
      (congrArg (fun Y : L.rS.carrier => (L.flow.metric s).inner Y
        (mfderiv 𝓘(ℝ, E) (𝓡 3) φ x v) (mfderiv 𝓘(ℝ, E) (𝓡 3) φ x w))
        ((extChartAt (𝓡 3) q).left_inv hq))
end PoincareMT.nD
end
section
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.rH
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem wKw {J : Set ℝ} (F : bY n M J)
    (e : Ja (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    (t : ℝ) (x : (⟨e.target, e.open_target⟩ : Opens M)) :
    ((dTZ F e).connection t).iQ x =
      (F.connection t).iQ x.1 := by
  simpa only [aO.aXU] using
    pqJ F e t 0 x
theorem lMo {J : Set ℝ} (F : bY n M J)
    (e : Ja (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    (p : (⟨e.target, e.open_target⟩ : Opens M)) (t : ℝ)
    {x : Qa ℝ (Fin n)} (hx : x ∈ e.source) :
    ((dTZ F e).metric t).c7 (atK e p) x =
      (F.metric t).c7 e x := by
  have heq : (Subtype.val ∘ atK e p) =ᶠ[𝓝 x] (e : _ → M) := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact cBQ e p hy
  have hd : (mfderiv (𝓡 n) (𝓡 n) Subtype.val (atK e p x)).comp
      (mfderiv (𝓡 n) (𝓡 n) (atK e p) x) = mfderiv (𝓡 n) (𝓡 n) e x := by
    rw [← mfderiv_comp x ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
      (((ebk e p).contMDiffAt
        (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp))]
    exact heq.mfderiv_eq
  ext v w
  change (F.metric t).inner (atK e p x).1
      (mfderiv (𝓡 n) (𝓡 n) Subtype.val (atK e p x)
        (mfderiv (𝓡 n) (𝓡 n) (atK e p) x v))
      (mfderiv (𝓡 n) (𝓡 n) Subtype.val (atK e p x)
        (mfderiv (𝓡 n) (𝓡 n) (atK e p) x w)) =
    (F.metric t).inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
      (mfderiv (𝓡 n) (𝓡 n) e x w)
  have hv := congrArg (fun A => A v) hd
  have hw := congrArg (fun A => A w) hd
  change mfderiv (𝓡 n) (𝓡 n) Subtype.val (atK e p x)
    (mfderiv (𝓡 n) (𝓡 n) (atK e p) x v) = mfderiv (𝓡 n) (𝓡 n) e x v at hv
  change mfderiv (𝓡 n) (𝓡 n) Subtype.val (atK e p x)
    (mfderiv (𝓡 n) (𝓡 n) (atK e p) x w) = mfderiv (𝓡 n) (𝓡 n) e x w at hw
  rw [hv, hw, cBQ e p hx]
theorem jOJ {J : Set ℝ} (F : bY n M J)
    (e : Ja (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    (p : (⟨e.target, e.open_target⟩ : Opens M)) (t : ℝ) (m : ℕ)
    {x : Qa ℝ (Fin n)} (hx : x ∈ e.source) :
    iteratedFDeriv ℝ m (((dTZ F e).metric t).c7
      (atK e p)) x =
        iteratedFDeriv ℝ m ((F.metric t).c7 e) x := by
  have heq : ((dTZ F e).metric t).c7 (atK e p)
      =ᶠ[𝓝 x] (F.metric t).c7 e := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact lMo F e p t hy
  exact (heq.iteratedFDeriv ℝ m).self_of_nhds
end PoincareMT.rH
end
section
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
noncomputable def jOK
    (e : Ja (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    (F : bY n (⟨e.source, e.open_source⟩ : Opens (Qa ℝ (Fin n))) J) :
    bY n (⟨e.target, e.open_target⟩ : Opens M) J :=
  F.caM (dTX e).symm
    (dTX e).symm.isLocalDiffeomorph
    (fun t => pqI
      (⟨e.source, e.open_source⟩ : Opens (Qa ℝ (Fin n)))
      (dTX e)
      ((F.metric t).atF (dTX e).symm
        (dTX e).symm.isLocalDiffeomorph))
theorem wK9
    (e : Ja (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    (F : bY n (⟨e.source, e.open_source⟩ : Opens (Qa ℝ (Fin n))) J)
    (t : ℝ) (x : (⟨e.source, e.open_source⟩ : Opens (Qa ℝ (Fin n))))
    (v w : Qc (𝓡 n) x) :
    ((jOK e F).metric t).inner (dTX e x)
      (mfderiv (𝓡 n) (𝓡 n) (dTX e) x v)
      (mfderiv (𝓡 n) (𝓡 n) (dTX e) x w) =
        (F.metric t).inner x v w := by
  let d := dTX e
  have hid : (d.symm ∘ d :
      (⟨e.source, e.open_source⟩ : Opens (Qa ℝ (Fin n))) →
      (⟨e.source, e.open_source⟩ : Opens (Qa ℝ (Fin n)))) = id :=
    funext d.symm_apply_apply
  have hd : (mfderiv (𝓡 n) (𝓡 n) d.symm (d x)).comp
      (mfderiv (𝓡 n) (𝓡 n) d x) = ContinuousLinearMap.id ℝ (Qc (𝓡 n) x) := by
    rw [← mfderiv_comp x (d.symm.contMDiff.mdifferentiable (by simp) _)
      (d.contMDiff.mdifferentiable (by simp) _), hid, mfderiv_id]
  have hdv (v : Qc (𝓡 n) x) :
      mfderiv (𝓡 n) (𝓡 n) d.symm (d x) (mfderiv (𝓡 n) (𝓡 n) d x v) = v :=
    congrArg (fun L => L v) hd
  change (F.metric t).inner (d.symm (d x))
    (mfderiv (𝓡 n) (𝓡 n) d.symm (d x) (mfderiv (𝓡 n) (𝓡 n) d x v))
    (mfderiv (𝓡 n) (𝓡 n) d.symm (d x) (mfderiv (𝓡 n) (𝓡 n) d x w)) = _
  rw [hdv v, hdv w, d.symm_apply_apply]
end PoincareMT.rH
end
section
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.rH
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [T2Space M] {g : RiemannianMetric 3 M}
theorem lLr (D : aO g)
    (hsec : ∀ x v w, aO.afl g x v w →
      D.oH x v w = 1) (x : M) : D.iQ x ≤ 9 := by
  classical
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have hdim : Module.finrank ℝ (Qc (𝓡 3) x) = 3 := by
    unfold TangentSpace
    simp
  have hb (i j : Fin (Module.finrank ℝ (Qc (𝓡 3) x))) :
      g.inner x (b i) (b j) = if i = j then 1 else 0 := b.inner_eq_ite i j
  have xO (i j k l : Fin (Module.finrank ℝ (Qc (𝓡 3) x))) :
      (D.jW x (b i) (b j) (b k) (b l)) ^ 2 ≤ 1 := by
    rw [jN5 D hsec]
    simp only [hb]
    split_ifs <;> norm_num
  change Real.sqrt (∑ i, ∑ j, ∑ k, ∑ l,
    (D.jW x (b i) (b j) (b k) (b l)) ^ 2) ≤ 9
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by norm_num, ?_⟩
  calc
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (Qc (𝓡 3) x)),
        ∑ _j : Fin (Module.finrank ℝ (Qc (𝓡 3) x)),
          ∑ _k : Fin (Module.finrank ℝ (Qc (𝓡 3) x)),
            ∑ _l : Fin (Module.finrank ℝ (Qc (𝓡 3) x)), (1 : ℝ) := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => xO i j k l
    _ = 9 ^ 2 := by norm_num [hdim]
theorem wHa (D : aO g)
    (hsec : ∀ x v w, aO.afl g x v w →
      D.oH x v w = 1) (m : ℕ) (x : M) :
    D.aah m x ≤ 9 := by
  cases m with
  | zero =>
    rw [D.aXU]
    exact lLr D hsec x
  | succ m =>
    rw [wG8 D hsec]
    norm_num
end PoincareMT.rH
end
section
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.rH
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g h : RiemannianMetric 3 M}
theorem ppc (D : aO h)
    (x : M) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) (cQ : epsilon ≤ 1 / 200)
    (d7 : ∀ u v : Qc (𝓡 3) x,
      |h.inner x u v - g.inner x u v| ≤
        epsilon * (g.cV x u * g.cV x v))
    (kq : ∀ u v : Qc (𝓡 3) x,
      |D.jW x u v u v -
        (g.inner x u u * g.inner x v v - g.inner x u v ^ 2)| ≤
          13 * epsilon * (g.inner x u u * g.inner x v v))
    (u v : Qc (𝓡 3) x) (horth : aO.afl h x u v) :
    (1 / 2 : ℝ) ≤ D.oH x u v := by
  have hpos (z : Qc (𝓡 3) x) : 0 ≤ g.inner x z z := by
    by_cases hz : z = 0
    · simp [hz]
    · exact (g.pos x z hz).le
  have yT (z : Qc (𝓡 3) x) : g.cV x z ^ 2 = g.inner x z z :=
    Real.sq_sqrt (hpos z)
  have afR (z : Qc (𝓡 3) x) (hz : h.inner x z z = 1) :
      (4 / 5 : ℝ) ≤ g.inner x z z ∧ g.inner x z z ≤ 4 / 3 := by
    have he := d7 z z
    rw [hz, ← sq, yT] at he
    have habs := abs_le.mp he
    have oQ : epsilon * g.inner x z z ≤ (1 / 4 : ℝ) * g.inner x z z :=
      mul_le_mul_of_nonneg_right (by linarith) (hpos z)
    constructor <;> linarith [habs.1, habs.2]
  obtain ⟨hu0, huv⟩ := afR u horth.1
  obtain ⟨hv0, hvv⟩ := afR v horth.2.1
  have hprod : g.inner x u u * g.inner x v v ≤ (16 / 9 : ℝ) := by
    nlinarith [mul_le_mul huv hvv (hpos v) (by norm_num : (0 : ℝ) ≤ 4 / 3)]
  have ae8P : (16 / 25 : ℝ) ≤ g.inner x u u * g.inner x v v := by
    nlinarith [mul_le_mul hu0 hv0 (by norm_num : (0 : ℝ) ≤ 4 / 5) (hpos u)]
  have wG4 : g.cV x u * g.cV x v ≤ (4 / 3 : ℝ) := by
    have hp : (g.cV x u * g.cV x v) ^ 2 =
        g.inner x u u * g.inner x v v := by rw [mul_pow, yT, yT]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (g.inner x u u))
      (Real.sqrt_nonneg (g.inner x v v))]
  have mD : |g.inner x u v| ≤ (1 / 10 : ℝ) := by
    have he := d7 u v
    rw [horth.2.2, zero_sub, abs_neg] at he
    have hb := mul_le_mul_of_nonneg_left wG4 hepsilon
    linarith
  have ae8Q : g.inner x u v ^ 2 ≤ (1 / 100 : ℝ) := by
    have hs := sq_le_sq₀ (abs_nonneg (g.inner x u v)) (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have hh := hs.mpr mD
    norm_num [sq_abs] at hh
    exact hh
  have yJ : 13 * epsilon * (g.inner x u u * g.inner x v v) ≤ (26 / 225 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hprod
      (show (0 : ℝ) ≤ 13 * epsilon from mul_nonneg (by norm_num) hepsilon)
    linarith
  have hlo := (abs_le.mp (kq u v)).1
  rw [aO.oH, horth.1, horth.2.1, horth.2.2]
  norm_num only [one_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero, div_one]
  linarith
theorem wG2 (D : aO h) (x : M)
    (hsec : ∀ u v : Qc (𝓡 3) x,
      aO.afl h x u v → (1 / 2 : ℝ) ≤ D.oH x u v) :
    3 ≤ D.aF x := by
  classical
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let b := h.orthonormalBasis x
  have hdim : Module.finrank ℝ (Qc (𝓡 3) x) = 3 := by
    unfold TangentSpace
    simp
  have hb (i j : Fin (Module.finrank ℝ (Qc (𝓡 3) x))) :
      h.inner x (b i) (b j) = if i = j then 1 else 0 := b.inner_eq_ite i j
  have hc (i j : Fin (Module.finrank ℝ (Qc (𝓡 3) x))) :
      (if i = j then 0 else (1 / 2 : ℝ)) ≤ D.jW x (b i) (b j) (b i) (b j) := by
    by_cases hij : i = j
    · subst j
      have hh := M04.awa D x (b i) (b i) (b i) (b i)
      simp only [ite_true]
      linarith
    · have horth : aO.afl h x (b i) (b j) := by
        simp only [aO.afl, hb, hij, ite_true, ite_false, and_self]
      have hs := hsec (b i) (b j) horth
      simpa only [aO.oH, hb, hij, ite_true, ite_false,
        one_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero, div_one] using hs
  calc
    3 = ∑ i : Fin (Module.finrank ℝ (Qc (𝓡 3) x)),
        ∑ j : Fin (Module.finrank ℝ (Qc (𝓡 3) x)),
          (if i = j then 0 else (1 / 2 : ℝ)) := by
      have he (i j : Fin (Module.finrank ℝ (Qc (𝓡 3) x))) :
          (if i = j then 0 else (1 / 2 : ℝ)) = 1 / 2 - (if i = j then 1 / 2 else 0) := by
        split_ifs <;> norm_num
      simp_rw [he, Finset.sum_sub_distrib]
      norm_num [hdim]
    _ ≤ ∑ i, ∑ j, D.jW x (b i) (b j) (b i) (b j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hc i j
    _ = D.aF x := rfl
end PoincareMT.rH
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem zo9
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J) (x : M) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    let b := (F.metric t).orthonormalBasis x
    ∑ i, (deriv (fun s => (F.connection s).connection
      (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (b i)) x) t) (b i) = 0 := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let D := F.connection t
  let b := (F.metric t).orthonormalBasis x
  let A (i) := (deriv (fun s => (F.connection s).connection
    (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (b i)) x) t) (b i)
  have hD := D.bRZ
  have hcoef (i j) : inner ℝ (b j) (A i) =
      -D.dxk x i j i - D.dxk x i j i +
        D.dxk x j i i := by
    rw [real_inner_comm]
    change (F.metric t).inner x (A i) (b j) = _
    rw [F.gwm ht]
    change -D.j7 D.v9 x ![b i, b i, b j] -
      D.j7 D.v9 x ![b i, b i, b j] +
      D.j7 D.v9 x ![b j, b i, b i] = _
    rw [D.cPG hD x (b i) (b i) (b j)]
    rfl
  have hzero (j) : inner ℝ (b j) (∑ i, A i) = 0 := by
    simp only [inner_sum, hcoef, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, D.g7P hD,
      D.jf3 hD]
    ring
  have h := b.sum_repr' (∑ i, A i)
  simp only [hzero, zero_smul, Finset.sum_const_zero] at h
  exact h.symm
theorem jgO
    (F : bY n M J) {f : ℝ × M → ℝ} {df : M → ℝ}
    {t : ℝ} (ht : t ∈ interior J)
    (oD : ∀ s, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => f (s, y)))
    (hreg : ∀ y, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ f (t, y))
    (hdf : ∀ y, HasDerivAt (fun s => f (s, y)) (df y) t) (x : M) :
    let D := F.connection t
    let b := (F.metric t).orthonormalBasis x
    HasDerivAt (fun s => (F.connection s).laplacian (fun y => f (s, y)) x)
      (D.laplacian df x + 2 * ∑ i, ∑ j,
        D.e4 x (b i) (b j) * D.k8 (fun y => f (t, y)) x (b i) (b j)) t := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let T : ℝ → r6 n M 2 := fun s y v =>
    (F.connection s).k8 (fun z => f (s, z)) y (v 0) (v 1)
  let W : ℝ → r6 n M 2 := fun _ y v =>
    (F.connection t).k8 df y (v 0) (v 1) -
      mvfderiv (𝓡 n) (fun z => f (t, z)) y
        ((deriv (fun s => (F.connection s).connection
          (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (v 1)) y) t) (v 0))
  have hW (v : Fin 2 → TangentSpace (𝓡 n) x) :
      HasDerivAt (fun s => T s x v) (W t x v) t :=
    F.zo3 ht oD hreg hdf x (v 0) (v 1)
  have h := F.dQH (T := T) (W := W) ht x
    (fun s => (F.connection s).dMK (oD s)) hW Fin.elim0
  change HasDerivAt (fun s => (F.connection s).laplacian (fun y => f (s, y)) x) _ t at h
  apply h.congr_deriv
  simp only [RiemannianMetric.ak7, W, T, Fin.cons_zero, Fin.cons_one,
    Finset.sum_sub_distrib, ← map_sum, F.zo9 ht, map_zero,
    sub_zero, aO.laplacian]
theorem qjH
    (F : bY n M J) {f : M × ℝ → ℝ} {t : ℝ}
    (ht : t ∈ interior J)
    (hf : ContMDiffOn ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f (univ ×ˢ J))
    (x : M) :
    let D := F.connection t
    let b := (F.metric t).orthonormalBasis x
    HasDerivAt (fun s => (F.connection s).laplacian (fun y => f (y, s)) x)
      (D.laplacian (fun y => deriv (fun s => f (y, s)) t) x +
        2 * ∑ i, ∑ j, D.e4 x (b i) (b j) *
          D.k8 (fun y => f (y, t)) x (b i) (b j)) t := by
  classical
  let f' : ℝ × M → ℝ := fun p => if p.1 ∈ J then f (p.2, p.1) else 0
  have iJ : J ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp ht
  have hsmooth (y : M) : ContMDiffAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f (y, t) :=
    hf.contMDiffAt (prod_mem_nhds Filter.univ_mem iJ)
  have oD (s : ℝ) : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => f' (s, y)) := by
    by_cases hs : s ∈ J
    · have sO : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => f (y, s)) :=
        contMDiffOn_univ.mp (hf.comp
          (contMDiffOn_id.prodMk contMDiffOn_const) (fun y _ => ⟨mem_univ y, hs⟩))
      simpa only [f', if_pos hs] using sO
    · simpa only [f', if_neg hs] using
        (contMDiff_const : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun _ : M => (0 : ℝ)))
  have hreg (y : M) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ f' (t, y) := by
    have hswap : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => f (p.2, p.1)) (t, y) :=
      (hsmooth y).comp_of_eq (contMDiffAt_snd.prodMk contMDiffAt_fst) rfl
    apply hswap.congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.tendsto.eventually iJ] with p hp
    exact if_pos hp
  have hdf (y : M) : HasDerivAt (fun s => f' (s, y))
      (deriv (fun s => f (y, s)) t) t := by
    have hs : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s => f (y, s)) t :=
      (hsmooth y).comp t (contMDiffAt_const.prodMk contMDiffAt_id)
    apply (hs.contDiffAt.differentiableAt (by simp)).hasDerivAt.congr_of_eventuallyEq
    filter_upwards [iJ] with s hs
    exact if_pos hs
  have h := F.jgO ht oD hreg hdf x
  have hft : (fun y => f' (t, y)) = (fun y => f (y, t)) := by
    funext y
    exact if_pos (interior_subset ht)
  dsimp only at h ⊢
  rw [hft] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [iJ] with s hs
  simp only [f', if_pos hs]
end PoincareMT.bY
end
section
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem ts9
    (g : RiemannianMetric n M)
    {f : EuclideanSpace ℝ (Fin n) → M} {R : ℝ}
    (hf : ContMDiffOn (𝓡 n) (𝓡 n) ∞ f (Metric.ball 0 R))
    (hbij : ∀ x ∈ Metric.ball 0 R, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x))
    (jG : ∀ x ∈ Metric.ball 0 R, ∀ w : EuclideanSpace ℝ (Fin n),
      ‖w‖ / 2 ≤ g.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x w))
    (oM : ∀ v ∈ Metric.ball 0 R, ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (f (t • v))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun u : ℝ => f (u • v)) t 1) ≤ ‖v‖)
    (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) (hx : f x = f 0) :
    let A := {v : EuclideanSpace ℝ (Fin n) // ‖(x : EuclideanSpace ℝ (Fin n))‖ + 2 * ‖v‖ < R}
    ∃ D : C(A, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R),
      (∀ v, f (D v) = f v) ∧
      (∀ v, ‖(D v : EuclideanSpace ℝ (Fin n)) - x‖ ≤ 2 * ‖(v : EuclideanSpace ℝ (Fin n))‖) ∧
      (∀ v, ∃ l : C(unitInterval, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R),
        l 0 = x ∧ l 1 = D v ∧ ∀ t, f (l t) = f ((t : ℝ) • (v : EuclideanSpace ℝ (Fin n)))) ∧
      (∀ v : A, (v : EuclideanSpace ℝ (Fin n)) = 0 → D v = x) ∧
      ((x : EuclideanSpace ℝ (Fin n)) ≠ 0 →
        ∀ v, (D v : EuclideanSpace ℝ (Fin n)) ≠ (v : EuclideanSpace ℝ (Fin n))) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin n)
  let A := {v : E // ‖(x : E)‖ + 2 * ‖v‖ < R}
  let B := Metric.ball (0 : E) R
  let F := B.domRestrict f
  have hlocal : IsLocalHomeomorph F :=
    fca Metric.isOpen_ball hf hbij
  have hvR (v : A) : (v : E) ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right]
    have := v.property
    have := norm_nonneg (x : E)
    have := norm_nonneg (v : E)
    linarith
  have htmem (v : A) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      t • (v : E) ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (v : E))).trans_lt
      (by simpa using hvR v)
  have hc (v : A) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun u : ℝ => f (u • (v : E))) t :=
    (hf.contMDiffAt (Metric.isOpen_ball.mem_nhds (htmem v t ht))).comp t
      (contMDiffAt_iff_contDiffAt.mpr (by fun_prop))
  choose l hl h0 r8 hbound using fun v : A =>
    kUD g hf hbij jG (hc v)
      (norm_nonneg (v : E)) (oM v (hvR v)) x (by simpa using hx) v.property
  let c (v : A) : C(unitInterval, B) :=
    ⟨fun t => l v t, (hl v).comp_continuous continuous_subtype_val (fun t => t.property)⟩
  let H : C(unitInterval × A, M) :=
    ⟨fun tv => f ((tv.1 : ℝ) • (tv.2 : E)),
      hf.continuousOn.comp_continuous
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp continuous_snd))
        (fun tv => htmem tv.2 tv.1 tv.1.property)⟩
  have hK5 (v : A) (t : unitInterval) : F (c v t) = H (t, v) :=
    r8 v t.property
  have hc0 (v : A) : c v 0 = x := h0 v
  have aox : Continuous (fun tv : unitInterval × A => c tv.2 tv.1) := by
    apply hlocal.continuous_lift (T2Space.isSeparatedMap F) H
    · exact funext fun tv => hK5 tv.2 tv.1
    · simpa only [hc0] using (continuous_const : Continuous (fun _ : A => x))
    · exact fun v => (c v).continuous
  let D : C(A, B) := ⟨fun v => c v 1, aox.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    change f (c v 1) = f (v : E)
    simpa [F, H] using hK5 v 1
  · intro v
    change ‖(l v 1 : E) - x‖ ≤ 2 * ‖(v : E)‖
    simpa only [mul_one] using hbound v 1 (by simp)
  · intro v
    exact ⟨c v, hc0 v, rfl, hK5 v⟩
  · intro v hv
    have heq := (T2Space.isSeparatedMap F).eq_of_comp_eq hlocal.isLocallyInjective
      (c v).continuous (continuous_const : Continuous (fun _ : unitInterval => x))
      (funext fun t => by
        change F (c v t) = f x
        rw [hK5]
        simpa [H, hv] using hx.symm) 0 (hc0 v)
    exact congrFun heq 1
  · intro aF3 v heq
    change (c v 1 : E) = (v : E) at heq
    let r : C(unitInterval, B) :=
      ⟨fun t => ⟨(t : ℝ) • (v : E), htmem v t t.property⟩,
        (continuous_subtype_val.smul continuous_const).subtype_mk _⟩
    have aap := (T2Space.isSeparatedMap F).eq_of_comp_eq hlocal.isLocallyInjective
      (c v).continuous r.continuous (funext fun t => hK5 v t) 1
      (Subtype.ext (by simpa [r] using heq))
    have hzero := congrArg Subtype.val (congrFun aap 0)
    rw [hc0] at hzero
    exact aF3 (by simpa [r] using hzero)
end PoincareMT
end
end
section
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem tsH
    (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M} {R C : ℝ}
    (hf : Qh (𝓡 n) (𝓡 n) ∞ f (Metric.ball 0 R))
    (hbij : ∀ x ∈ Metric.ball 0 R, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x))
    (jG : ∀ x ∈ Metric.ball 0 R, ∀ w : Qa ℝ (Fin n),
      ‖w‖ / 2 ≤ g.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x w))
    {c : ℝ → M} (hc : ∀ t ∈ Icc (0 : ℝ) 1, Qr 𝓘(ℝ, ℝ) (𝓡 n) ∞ c t)
    (hC : 0 ≤ C)
    (oM : ∀ t ∈ Icc (0 : ℝ) 1, g.cV (c t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) c t 1) ≤ C)
    {k : ℕ} (y : Fin k → Qa ℝ (Fin n)) (hy : Injective y)
    (gqq : ∀ i, f (y i) = c 0) (tO : ∀ i, ‖y i‖ + 2 * C < R) :
    ∃ z : Fin k → Qa ℝ (Fin n), Injective z ∧
      ∀ i, z i ∈ Metric.ball 0 R ∧ f (z i) = c 1 ∧ ‖z i - y i‖ ≤ 2 * C := by
  have hymem i : y i ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (le_add_of_nonneg_right (show 0 ≤ 2 * C by positivity)).trans_lt (tO i)
  choose l hl h0 r8 hbound using fun i =>
    kUD g hf hbij jG hc hC oM
      ⟨y i, hymem i⟩ (gqq i) (tO i)
  refine ⟨fun i => l i 1, ?_, ?_⟩
  · intro i j hij
    have heq := (T2Space.isSeparatedMap ((Metric.ball (0 : Qa ℝ (Fin n)) R).domRestrict f)).eqOn_of_comp_eqOn
      (fca Metric.isOpen_ball hf hbij).isLocallyInjective
      isPreconnected_Icc (hl i) (hl j)
      ((r8 i).trans (r8 j).symm) (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
      (Subtype.ext hij)
    have h := congrArg Subtype.val (heq (by simp : (0 : ℝ) ∈ Icc (0 : ℝ) 1))
    rw [h0 i, h0 j] at h
    exact hy h
  · intro i
    exact ⟨(l i 1).2, r8 i (by simp), by simpa only [mul_one] using hbound i 1 (by simp)⟩
end PoincareMT
end
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem oas
    (g : RiemannianMetric n M) (D : aO g) (p : M)
    {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    (hcompact : IsCompact (closure (g.ball p R)))
    (kq : ∀ x ∈ g.ball p R, D.iQ x ≤ K) :
    let E := EuclideanSpace ℝ (Fin n)
    let c := extChartAt (𝓡 n) p
    let s := min R (Poincare.ODE.Jacobi.a5b K)
    ∃ L : E ≃L[ℝ] E, ∃ e : E → M,
      (∀ v w, g.c7 c.symm (c p) (L v) (L w) = inner ℝ v w) ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R) ∧ e 0 = p ∧
      HasFDerivAt (fun v => c (e v)) L.toContinuousLinearMap 0 ∧
      (∀ v ∈ Metric.ball 0 R,
        g.og (fun t : ℝ => e (t • v))
          {t : ℝ | t • v ∈ Metric.ball 0 R} ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          g.cV (e (t • v))
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun u : ℝ => e (u • v)) t 1) = ‖v‖ ∧
          g.edist p (e (t • v)) ≤ ENNReal.ofReal ‖v‖ * ENNReal.ofReal t) ∧
      (∀ v ∈ Metric.ball 0 R, ∀ w : E,
        g.inner (e v) (mfderiv (𝓡 n) (𝓡 n) e v v)
          (mfderiv (𝓡 n) (𝓡 n) e v w) = inner ℝ v w) ∧
      (∀ v ∈ Metric.ball 0 s,
        Function.Bijective (mfderiv (𝓡 n) (𝓡 n) e v) ∧
        ∀ w : E, ‖w‖ / 2 ≤ g.cV (e v) (mfderiv (𝓡 n) (𝓡 n) e v w) ∧
          g.cV (e v) (mfderiv (𝓡 n) (𝓡 n) e v w) ≤ 3 * ‖w‖ / 2) ∧
      (∀ r : ℝ, 0 < r → 2 * r < s → ¬ InjOn e (Metric.closedBall 0 r) →
        ∃ v : E, 0 < ‖v‖ ∧ ‖v‖ ≤ r ∧ e ((2 : ℝ) • v) = p) ∧
      (∀ a b : E, g.c7 e 0 a b = inner ℝ a b) ∧
      ∀ r : ℝ, 0 < r → r ≤ R → MapsTo e (Metric.ball 0 r) (g.ball p r) := by
  dsimp only
  obtain ⟨L, e, hL, he, he0, hed, ow, hb⟩ :=
    g.kUs D p hR hK hcompact kq
  have hnorm := g.bZM p
    (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (by simpa using hR))) he0 hed hL
  have afr := g.djP D he hnorm (fun v hv => (ow v hv).1)
  let s := min R (Poincare.ODE.Jacobi.a5b K)
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s ⊆ Metric.ball 0 R :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hbounds (v) (hv : v ∈ Metric.ball 0 s) :=
    hb v (hsub hv) ((by simpa using hv : ‖v‖ < s).le.trans (min_le_right _ _))
  refine ⟨L, e, hL, he, he0, hed, ow, afr, hbounds, ?_, hnorm, ?_⟩
  · intro r hr hrs hnot
    obtain ⟨v, alA, hvr, aqe⟩ := g.trE
      hr hrs (he.mono hsub) (fun v hv => (hbounds v hv).1)
      (fun v hv => afr v (hsub hv))
      (fun v hv t ht => (ow v (hsub hv)).1 t (hsub ht)) hnot
    exact ⟨v, alA, hvr, aqe.trans he0⟩
  · intro r hr hrR v hv
    have hvR := Metric.ball_subset_ball hrR hv
    have hdist := ((ow v hvR).2 1 (by simp)).2
    simp only [one_smul, ENNReal.ofReal_one, mul_one] at hdist
    exact hdist.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by simpa using hv))
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace PoincareMT.abq
open ah8
variable {E : Type*} [Qo E] [InnerProductSpace ℝ E]
private theorem trA
    {u : ℝ → E} {t : ℝ} (hu : Qj ℝ 1 u t)
    (hu' : Qz ℝ (deriv u) t) :
    (deriv^[2] (fun s => ‖u s‖ ^ 2)) t =
      2 * (inner ℝ (deriv u t) (deriv u t) + inner ℝ (u t) (deriv (deriv u) t)) := by
  have fO : deriv (fun s => ‖u s‖ ^ 2) =ᶠ[𝓝 t]
      (fun s => 2 * inner ℝ (u s) (deriv u s)) := by
    filter_upwards [hu.eventually (by simp)] with s hs
    exact ((hs.differentiableAt (by norm_num)).hasDerivAt.norm_sq).deriv
  have kJ := ((hu.differentiableAt (by norm_num)).hasDerivAt.inner ℝ
    hu'.hasDerivAt).const_mul 2
  change deriv (deriv (fun s => ‖u s‖ ^ 2)) t = _
  rw [fO.deriv_eq, kJ.deriv]
  ring
theorem oar
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (hB : Qz ℝ B x) (hinv : (B x).IsInvertible)
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, B y a b = B y b a)
    (afr : ∀ᶠ y in 𝓝 x, ∀ w, B y y w = inner ℝ y w) (w : E) :
    inner ℝ w w - inner ℝ x (ajp B x w w) =
      B x (w + ajp B x x w) w := by
  have hleft := (hB.hasFDerivAt.clm_apply (hasFDerivAt_id x)).clm_apply
    (hasFDerivAt_const w x)
  have hright := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_const w x)
  have heq : (fun y => B y y w) =ᶠ[𝓝 x] (fun y => inner ℝ y w) :=
    afr.mono fun y hy => hy w
  have hd := congrArg (fun L : E →L[ℝ] ℝ => L w)
    (hleft.fderiv.symm.trans (heq.fderiv_eq.trans hright.fderiv))
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply,
    zero_apply, map_zero, zero_add, id_eq, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, inner_zero_right] at hd
  have hm := djO hB hinv hsymm x w w
  have hs := cqW hB hsymm w x
  simp only [cem] at hs
  rw [hs, afr.self_of_nhds (ajp B x w w)] at hm
  simp only [map_add, add_apply]
  linarith
theorem jnw
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {u : ℝ → E} {t : ℝ}
    (hB : Qz ℝ B (u t)) (hinv : (B (u t)).IsInvertible)
    (hsymm : ∀ᶠ y in 𝓝 (u t), ∀ a b, B y a b = B y b a)
    (afr : ∀ᶠ y in 𝓝 (u t), ∀ w, B y y w = inner ℝ y w)
    (hu : Qj ℝ 1 u t)
    (hu' : Qz ℝ (deriv u) t)
    (ow : deriv (deriv u) t =
      -ajp B (u t) (deriv u t) (deriv u t)) :
    (deriv^[2] (fun s => ‖u s‖ ^ 2)) t =
      2 * B (u t) (deriv u t +
        ajp B (u t) (u t) (deriv u t)) (deriv u t) := by
  rw [trA hu hu', ow, inner_neg_right]
  have hp := oar hB hinv hsymm afr (deriv u t)
  linarith
theorem trB
    (B : E → E →L[ℝ] E →L[ℝ] ℝ) (x w : E) :
    aco (aaZ B)
      (fun r : ℝ => r • x) (fun r : ℝ => r • w) 1 1 =
        w + ajp B x x w := by
  have w8 (v : E) : Qm (fun r : ℝ => r • v) v 1 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const v
  simp only [aco, fderiv_eq_smul_deriv, one_smul,
    (w8 w).deriv, (w8 x).deriv, cem]
end PoincareMT.abq
namespace PoincareMT.RiemannianMetric
open abq
theorem og.jnw
    {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
    {u : ℝ → Qa ℝ (Fin n)} {I : Set ℝ}
    (ow : g.og u I) (hI : IsOpen I) {t : ℝ} (ht : t ∈ I)
    (afr : ∀ᶠ y in 𝓝 (u t), ∀ w, g.inner y y w = inner ℝ y w) :
    (deriv^[2] (fun s => ‖u s‖ ^ 2)) t =
      2 * g.inner (u t) (deriv u t +
        ajp g.jd (u t) (u t) (deriv u t))
        (deriv u t) := by
  have azn := (ow.c73 hI (u t)
    (by simp) t ht).2
  have hcoeff : g.c7 id = g.jd := by
    ext x v w
    simp only [c7, mfderiv_id, jd]
    rfl
  have heq : deriv (deriv u) t =
      -ajp g.jd (u t) (deriv u t) (deriv u t) := by
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, hcoeff, id_eq] using azn.deriv
  have hu' : Qz ℝ (deriv u) t := by
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
      using azn.differentiableAt
  exact abq.jnw
    ((g.afL (u t)).differentiableAt (by simp))
    (g.akx (u t))
    (Filter.Eventually.of_forall fun y a b => g.symm _ _ _) afr
    (contMDiffAt_iff_contDiffAt.mp (ow.contMDiffAt ht)) hu' heq
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem nPp
    (g : RiemannianMetric n M) (D : aO g)
    {e : Qa ℝ (Fin n) → M} {R : ℝ}
    (he : Qh (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hnorm : ∀ a b, g.c7 e 0 a b = inner ℝ a b)
    (ads : ∀ v ∈ Metric.ball 0 R,
      g.og (fun r : ℝ => e (r • v))
        {r : ℝ | r • v ∈ Metric.ball 0 R})
    {u : ℝ → Qa ℝ (Fin n)} {t : ℝ}
    (hut : u t ∈ Metric.ball 0 R)
    (hi : Function.Bijective (mfderiv (𝓡 n) (𝓡 n) e (u t)))
    (hu : Qj ℝ 2 u t)
    (ow : deriv (deriv u) t =
      -ajp (g.c7 e) (u t) (deriv u t) (deriv u t)) :
    (deriv^[2] (fun s => ‖u s‖ ^ 2)) t =
      2 * g.c7 e (u t) (deriv u t +
        ajp (g.c7 e) (u t) (u t) (deriv u t))
        (deriv u t) := by
  have hat := he.contMDiffAt (Metric.isOpen_ball.mem_nhds hut)
  have hu' : Qz ℝ (deriv u) t := by
    simpa only [fderiv_eq_smul_deriv, one_smul] using
      (((hu.fderiv_right (m := 1) (by norm_num)).clm_apply
        (contDiffAt_const (c := (1 : ℝ)))).differentiableAt (by norm_num))
  apply jnw
    ((g.aii hat).differentiableAt (by simp))
    (g.aVi hi.1) _ _ (hu.of_le (by norm_num)) hu' ow
  · exact Filter.Eventually.of_forall fun y a b => g.symm _ _ _
  · filter_upwards [Metric.isOpen_ball.mem_nhds hut] with y hy w
    exact g.djP D he hnorm ads y hy w
end PoincareMT.RiemannianMetric
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem ttH
    (g : RiemannianMetric n M) (hc : mC g) (p : M) {R C : ℝ}
    (hC : 0 < C) (hCR : C < R)
    (hρC : g.aVj hc C p < C)
    (L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
    (e : Qa ℝ (Fin n) → M)
    (hL : ∀ v w, g.c7 (extChartAt (𝓡 n) p).symm
      (extChartAt (𝓡 n) p p) (L v) (L w) = inner ℝ v w)
    (he0 : e 0 = p)
    (hed : HasFDerivAt (fun v => extChartAt (𝓡 n) p (e v)) L.toContinuousLinearMap 0)
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v)) {t : ℝ | t • v ∈ Metric.ball 0 R})
    (he : Qh (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hbij : ∀ z ∈ Metric.ball 0 R, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) e z))
    (afr : ∀ z ∈ Metric.ball 0 R, ∀ a : Qa ℝ (Fin n),
      g.inner (e z) (mfderiv (𝓡 n) (𝓡 n) e z z)
        (mfderiv (𝓡 n) (𝓡 n) e z a) = inner ℝ z a) :
    ∃ v w : Qa ℝ (Fin n),
      ‖v‖ = g.aVj hc C p ∧
      ‖w‖ = g.aVj hc C p ∧
      v ≠ w ∧ e v = e w ∧
      mfderiv (𝓡 n) (𝓡 n) e v v = -mfderiv (𝓡 n) (𝓡 n) e w w := by
  have hR : 0 < R := hC.trans hCR
  obtain ⟨r, hρr, hrC⟩ := exists_between hρC
  have hrR : r < R := hrC.trans hCR
  have hr : 0 < r := (g.jnF hc hC p).trans hρr
  have hnot : ¬ InjOn e (Metric.closedBall 0 r) := by
    intro hi
    exact (not_le_of_gt hρr) (g.oba
      hc p hR hr.le hrR.le hrC.le L e hL he0 hed ow
      (hi.mono Metric.ball_subset_closedBall))
  have hsub : Metric.closedBall (0 : Qa ℝ (Fin n)) r ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball hrR
  have hlocal (z) (hz : z ∈ Metric.closedBall 0 r) : ∃ U ∈ 𝓝 z, InjOn e U := by
    obtain ⟨b, hb, _, hbe, _, _⟩ :=
      _root_.PoincareMT.cOn Metric.isOpen_ball he hbij (hsub hz)
    exact ⟨b.source, b.open_source.mem_nhds hb, b.injOn.congr hbe⟩
  obtain ⟨v, hv, w, hw, heq, hne, _, hmin⟩ :=
    oaW (he.continuousOn.mono hsub) hlocal hnot
  obtain ⟨ev, hvs, _, hev, dOg, eKA⟩ :=
    _root_.PoincareMT.cOn Metric.isOpen_ball he hbij (hsub hv)
  obtain ⟨ew, hws, _, hew, cGT, eKB⟩ :=
    _root_.PoincareMT.cOn Metric.isOpen_ball he hbij (hsub hw)
  have dyV : ‖v‖ ≤ r := by simpa using hv
  have hwle : ‖w‖ ≤ r := by simpa using hw
  have hnorm := kUz dyV hwle heq hne
    ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds (hsub hv))).continuousAt)
    ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds (hsub hw))).continuousAt)
    ev ew hvs hws hev.symm hew.symm hmin
  have obc : ‖v‖ ≤ g.aVj hc C p := by
    apply g.oba hc p hR
      (norm_nonneg v) (dyV.trans hrR.le) (dyV.trans hrC.le) L e hL he0 hed ow
    intro x hx y hy hxy
    by_contra hxyne
    have bLi : ‖x‖ < ‖v‖ := by simpa using hx
    have hylt : ‖y‖ < ‖v‖ := by simpa using hy
    have hbound := hmin x (by simpa using bLi.le.trans dyV)
      y (by simpa using hylt.le.trans dyV) hxy hxyne
    exact (not_lt_of_ge hbound) ((max_lt bLi hylt).trans_le (le_max_left _ _))
  have crX : g.aVj hc C p ≤ ‖v‖ := by
    have h := g.oa9 hc hC.le p
      (fun h => hne (L.injective h))
      ((g.eKD hc p hR L e he0 hed ow (hsub hv)).trans
        (heq.trans (g.eKD hc p hR L e he0 hed ow
          (hsub hw)).symm))
    simpa only [g.d4S p L hL, ← hnorm, max_self] using h
  have fG2 (a : Qa ℝ (Fin n)) :
      mfderiv (𝓡 n) (𝓡 n) ev v a = mfderiv (𝓡 n) (𝓡 n) e v a := by
    have h := (hev.eventuallyEq_of_mem (ev.open_source.mem_nhds hvs)).mfderiv_eq
      (I := 𝓡 n) (I' := 𝓡 n)
    exact congrArg (fun A : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) => A a) h
  have fG3 (a : Qa ℝ (Fin n)) :
      mfderiv (𝓡 n) (𝓡 n) ew w a = mfderiv (𝓡 n) (𝓡 n) e w a := by
    have h := (hew.eventuallyEq_of_mem (ew.open_source.mem_nhds hws)).mfderiv_eq
      (I := 𝓡 n) (I' := 𝓡 n)
    exact congrArg (fun A : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) => A a) h
  have aqe := g.oaT dyV hwle heq hne
    ev ew hvs hws hev.symm hew.symm dOg cGT eKA eKB
    (by intro a; rw [fG2, fG2]; exact afr v (hsub hv) a)
    (by intro a; rw [fG3, fG3, heq]; exact afr w (hsub hw) a) hmin
  exact ⟨v, w, le_antisymm obc crX,
    hnorm.symm.trans (le_antisymm obc crX), hne, heq,
    (fG2 v).symm.trans (aqe.trans (congrArg Neg.neg (fG3 w)))⟩
theorem tts
    (g : RiemannianMetric n M) (hc : mC g) (p : M) {R C : ℝ}
    (hC : 0 < C) (hCR : C < R)
    (hρC : g.aVj hc C p < C)
    (L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
    (e : Qa ℝ (Fin n) → M)
    (hL : ∀ v w, g.c7 (extChartAt (𝓡 n) p).symm
      (extChartAt (𝓡 n) p p) (L v) (L w) = inner ℝ v w)
    (he0 : e 0 = p)
    (hed : HasFDerivAt (fun v => extChartAt (𝓡 n) p (e v)) L.toContinuousLinearMap 0)
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v)) {t : ℝ | t • v ∈ Metric.ball 0 R})
    (he : Qh (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hbij : ∀ z ∈ Metric.ball 0 R, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) e z))
    (afr : ∀ z ∈ Metric.ball 0 R, ∀ a : Qa ℝ (Fin n),
      g.inner (e z) (mfderiv (𝓡 n) (𝓡 n) e z z)
        (mfderiv (𝓡 n) (𝓡 n) e z a) = inner ℝ z a) :
    ∃ v w : Qa ℝ (Fin n),
      ∃ ev ew : Qf (Qa ℝ (Fin n)) M,
      ‖v‖ = g.aVj hc C p ∧
      ‖w‖ = g.aVj hc C p ∧ v ≠ w ∧ e v = e w ∧
      v ∈ ev.source ∧ w ∈ ew.source ∧
      ev.source ⊆ Metric.ball 0 R ∧ ew.source ⊆ Metric.ball 0 R ∧
      EqOn ev e ev.source ∧ EqOn ew e ew.source ∧
      Qh (𝓡 n) (𝓡 n) ∞ ev ev.source ∧
      Qh (𝓡 n) (𝓡 n) ∞ ew ew.source ∧
      Qh (𝓡 n) (𝓡 n) ∞ ev.symm ev.target ∧
      Qh (𝓡 n) (𝓡 n) ∞ ew.symm ew.target ∧
      mfderiv (𝓡 n) (𝓡 n) ev v v = -mfderiv (𝓡 n) (𝓡 n) ew w w := by
  obtain ⟨v, w, hv, hw, hne, heq, abx⟩ :=
    g.ttH hc p hC hCR hρC
      L e hL he0 hed ow he hbij afr
  have hvR : v ∈ Metric.ball 0 R := by simpa [hv] using hρC.trans hCR
  have hwR : w ∈ Metric.ball 0 R := by simpa [hw] using hρC.trans hCR
  obtain ⟨ev, hvs, enG, hev, dOg, eKA⟩ :=
    _root_.PoincareMT.cOn Metric.isOpen_ball he hbij hvR
  obtain ⟨ew, hws, jnG, hew, cGT, eKB⟩ :=
    _root_.PoincareMT.cOn Metric.isOpen_ball he hbij hwR
  refine ⟨v, w, ev, ew, hv, hw, hne, heq, hvs, hws, enG, jnG,
    hev, hew, dOg, cGT, eKA, eKB, ?_⟩
  have hdv := (hev.eventuallyEq_of_mem (ev.open_source.mem_nhds hvs)).mfderiv_eq
    (I := 𝓡 n) (I' := 𝓡 n)
  have hdw := (hew.eventuallyEq_of_mem (ew.open_source.mem_nhds hws)).mfderiv_eq
    (I := 𝓡 n) (I' := 𝓡 n)
  rw [hdv, hdw]
  exact abx
end PoincareMT.RiemannianMetric
end
section
open Set Filter
open scoped Manifold ContDiff Topology Bundle ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem aLd₉₉ (g : RiemannianMetric n M)
    (hc : mC g) (p : M) (R : ℝ) :
    Qp (closure (g.ball p R)) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qx (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  apply (g.aEl hc p R).of_isClosed_subset isClosed_closure
  apply closure_minimal (fun q h => (show g.edist p q < ENNReal.ofReal R from h).le)
  exact isClosed_le (continuous_const.edist continuous_id) continuous_const
theorem ttE
    (g : RiemannianMetric n M) (D : aO g) (hc : mC g)
    {K : ℝ} (hK : 0 ≤ K) (kq : ∀ x : M, D.iQ x ≤ K)
    (p : M) {v : Qa ℝ (Fin n)}
    (hv : g.cV p v < Poincare.ODE.Jacobi.a5b K) :
    Function.Injective (mfderiv (𝓡 n) (𝓡 n) (g.a91 hc p) v) := by
  let R := Poincare.ODE.Jacobi.a5b K + 1
  have hR : 0 < R := by dsimp [R]; linarith [Poincare.ODE.Jacobi.eKy K]
  obtain ⟨L, e, hL, he, he0, hed, ow, hb⟩ :=
    g.kUs D p hR hK
      (g.aLd₉₉ hc p R) (fun x _ => kq x)
  have hnorm : ‖L.symm v‖ = g.cV p v := by
    simpa only [L.apply_symm_apply] using
      (g.d4S p L hL (L.symm v)).symm
  have bE0 : L.symm v ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right, hnorm]
    exact hv.trans (by dsimp [R]; linarith)
  have heq : g.a91 hc p =ᶠ[𝓝 v] e ∘ L.symm := by
    filter_upwards [L.symm.continuous.continuousAt.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds bE0)] with w hw
    simpa only [L.apply_symm_apply, Function.comp_apply] using
      g.eKD hc p hR L e he0 hed
        (fun u hu => (ow u hu).1) hw
  have cy6 := (he.contMDiffAt (Metric.isOpen_ball.mem_nhds bE0)).mdifferentiableAt
    (by simp)
  have ttG : Qn (𝓡 n) (𝓡 n) L.symm v :=
    (contMDiffAt_iff_contDiffAt.mpr
      (L.symm.contDiff.contDiffAt : ContDiffAt ℝ ∞ L.symm v)).mdifferentiableAt (by simp)
  rw [heq.mfderiv_eq, mfderiv_comp v cy6 ttG, mfderiv_eq_fderiv, L.symm.fderiv]
  exact (hb _ bE0 (by rw [hnorm]; exact hv.le)).1.1.comp L.symm.injective
end PoincareMT.RiemannianMetric
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem jgQ (g : RiemannianMetric n M)
    (hc : mC g) (p : M) (v : Qa ℝ (Fin n)) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (g.a5c hc p v) 0 1 = v := by
  obtain ⟨hγ, hzero, abx⟩ := g.b4y hc p v
  have lC := (contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞)
    (mem_chart_source _ p)).mdifferentiableAt (by simp)
  have hcomp := congrArg (fun L => L 1)
    (mfderiv_comp_of_eq lC ((hγ.contMDiffAt (mem_univ 0)).mdifferentiableAt
      (by simp)) hzero)
  rw [mfderiv_eq_fderiv] at hcomp
  change deriv (fun t => extChartAt (𝓡 n) p (g.a5c hc p v t)) 0 = _ at hcomp
  rw [abx.deriv] at hcomp
  change v = (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p)
    (g.a5c hc p v 0))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (g.a5c hc p v) 0 1) at hcomp
  have bxN := congrArg (fun y : M =>
    (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
      mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) y)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (g.a5c hc p v) 0 1)) hzero
  have hid := congrArg (fun L => L
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (g.a5c hc p v) 0 1))
    (mfderiv_extChartAt_self (I := 𝓡 n) (x := p))
  exact (hcomp.trans (bxN.trans hid)).symm
theorem tto (g : RiemannianMetric n M)
    (hc : mC g) (a : M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (extChartAt (𝓡 n) a).target)
    (v : EuclideanSpace ℝ (Fin n)) :
    let c := extChartAt (𝓡 n) a
    let γ := g.a5c hc (c.symm x) (mfderiv (𝓡 n) (𝓡 n) c.symm x v)
    HasDerivAt (fun t => c (γ t)) v 0 := by
  dsimp only
  let c := extChartAt (𝓡 n) a
  let w := mfderiv (𝓡 n) (𝓡 n) c.symm x v
  let γ := g.a5c hc (c.symm x) w
  obtain ⟨hγ, hzero, _⟩ := g.b4y hc (c.symm x) w
  change γ 0 = c.symm x at hzero
  have hp : γ 0 ∈ c.source := by rw [hzero]; exact c.map_target hx
  have hd := (hγ.aQV (mem_univ 0) a hp).1
  have lC : MDifferentiableAt (𝓡 n) (𝓡 n) c (c.symm x) :=
    mdifferentiableAt_extChartAt (I := 𝓡 n)
      (by simpa only [c, extChartAt_source] using c.map_target hx)
  have hcomp := congrArg (fun L => L 1)
    (mfderiv_comp_of_eq lC ((hγ.contMDiffAt (mem_univ 0)).mdifferentiableAt
      (by simp)) hzero)
  rw [mfderiv_eq_fderiv] at hcomp
  change deriv (fun t => c (γ t)) 0 = _ at hcomp
  change deriv (fun t => c (γ t)) 0 =
    (mfderiv (𝓡 n) (𝓡 n) c (γ 0))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) at hcomp
  have hu : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1 = w :=
    g.jgQ hc (c.symm x) w
  rw [hu] at hcomp
  have bxN := congrArg (fun y : M =>
    (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
      mfderiv (𝓡 n) (𝓡 n) c y) w) hzero
  have hinv := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 n) hx
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hinv
  have hinv' := congrArg (fun L => L v) hinv
  exact hd.congr_deriv (hcomp.trans (bxN.trans hinv'))
noncomputable def gqr (g : RiemannianMetric n M)
    (hc : mC g) (a : M)
    (z : Qa ℝ (Fin n) × Qa ℝ (Fin n)) : M :=
  let c := extChartAt (𝓡 n) a
  g.a91 hc (c.symm z.1) (mfderiv (𝓡 n) (𝓡 n) c.symm z.1 z.2)
theorem kUH (g : RiemannianMetric n M)
    (hc : mC g) (a : M)
    {z : Qa ℝ (Fin n) × Qa ℝ (Fin n)}
    (hz : z.1 ∈ (extChartAt (𝓡 n) a).target) :
    Qr 𝓘(ℝ, Qa ℝ (Fin n) × Qa ℝ (Fin n))
      (𝓡 n) ∞ (g.gqr hc a) z := by
  let c := extChartAt (𝓡 n) a
  let Γ := fun y : Qa ℝ (Fin n) × Qa ℝ (Fin n) =>
    g.a5c hc (c.symm y.1) (mfderiv (𝓡 n) (𝓡 n) c.symm y.1 y.2)
  have ow : ∀ᶠ y in 𝓝 z, g.og (Γ y) univ :=
    Eventually.of_forall fun y => (g.b4y hc _ _).1
  have hzero (y) : Γ y 0 = c.symm y.1 := (g.b4y hc _ _).2.1
  have hbase : Qr
      𝓘(ℝ, Qa ℝ (Fin n) × Qa ℝ (Fin n))
      (𝓡 n) ∞ (fun y => Γ y 0) z := by
    have hsymm := (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) a).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) a).mem_nhds hz)
    have hcomp := hsymm.comp z (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst)
    exact hcomp.congr_of_eventuallyEq (Eventually.of_forall hzero)
  have abx : Qj ℝ ∞ (fun y => deriv (fun t => c (Γ y t)) 0) z := by
    apply contDiffAt_snd.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_target (I := 𝓡 n) a).mem_nhds hz)] with y hy
    exact (g.tto hc a hy y.2).deriv
  have dkS := kOt ow (mem_univ (0 : ℝ)) hbase
    a (Γ z 0) (by rw [hzero]; exact c.map_target hz) (mem_extChartAt_source (Γ z 0)) abx
  exact gnS ow convex_univ (mem_univ (0 : ℝ))
    (mem_univ (1 : ℝ)) hbase dkS
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle ENNReal
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem trf (D : aO g)
    {f : M → ℝ} (zO : ∀ x y, |f x - f y| ≤ (g.edist x y).toReal)
    {γ : ℝ → M} {t : ℝ}
    (hf : Qn (𝓡 n) 𝓘(ℝ, ℝ) f (γ t))
    (hγ : Qn 𝓘(ℝ, ℝ) (𝓡 n) γ t)
    (oM : g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1)
    (atI : Qm (fun s => f (γ s)) 1 t) :
    D.gradient f (γ t) = mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1 := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hnorm := D.g8v (by norm_num : (0 : ℝ) ≤ 1)
    (fun x y => by simpa only [one_mul] using zO x y) hf
  have hd := (hf.hasMFDerivAt.comp t hγ.hasMFDerivAt).hasFDerivAt.hasDerivAt
  change HasDerivAt (fun s => f (γ s))
    (mvfderiv (𝓡 n) f (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)) t at hd
  have hinner := hd.unique atI
  rw [← D.aha] at hinner
  let u := D.gradient f (γ t)
  let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1
  change ‖u‖ ≤ 1 at hnorm
  change ‖v‖ = 1 at oM
  change inner ℝ u v = 1 at hinner
  have c8L : inner ℝ v u = 1 := (real_inner_comm _ _).trans hinner
  have hsub : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq,
      hinner, c8L, oM]
    ring
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg u, norm_nonneg (u - v), sq_nonneg (‖u - v‖)]
theorem trh
    [T3Space M] [PreconnectedSpace M] (D : aO g) (p : M)
    {γ : ℝ → M} {t : ℝ} (ht : 0 < t)
    (hd : Qn (𝓡 n) 𝓘(ℝ, ℝ)
      (fun x => (g.edist p x).toReal) (γ t))
    (hγ : Qn 𝓘(ℝ, ℝ) (𝓡 n) γ t)
    (oM : g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1)
    (atI : ∀ᶠ s in 𝓝 t, g.edist p (γ s) = ENNReal.ofReal s)
    {φ : M → ℝ} (hφ : Qn (𝓡 n) 𝓘(ℝ, ℝ) φ (γ t)) :
    mvfderiv (𝓡 n) (fun x => (g.edist p x).toReal) (γ t)
      (D.gradient φ (γ t)) = deriv (fun s => φ (γ s)) t := by
  have hc : Qm (fun s => (g.edist p (γ s)).toReal) 1 t := by
    apply (hasDerivAt_id t).congr_of_eventuallyEq
    filter_upwards [atI, Ioi_mem_nhds ht] with s hs agR
    rw [hs, ENNReal.toReal_ofReal agR.le]
    rfl
  have oR := D.trf
    (g.cYB p) hd hγ oM hc
  have hderiv := (hφ.hasMFDerivAt.comp t hγ.hasMFDerivAt).hasFDerivAt.hasDerivAt
  change HasDerivAt (fun s => φ (γ s))
    (mvfderiv (𝓡 n) φ (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)) t at hderiv
  rw [← D.aha, oR, g.symm, D.aha, hderiv.deriv]
end PoincareMT.aO
namespace PoincareMT.RiemannianMetric
open Poincare.aCt
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem trj
    (g : RiemannianMetric n M) {p : M} {R : ℝ}
    {e : Qa ℝ (Fin n) → M}
    (he : Qh (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (oM : ∀ v ∈ Metric.ball 0 R, ∀ s ∈ Icc (0 : ℝ) 1,
      g.cV (e (s • v))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun u : ℝ => e (u • v)) s 1) = ‖v‖)
    (hdist : ∀ v ∈ Metric.ball 0 R, ∀ s ∈ Icc (0 : ℝ) 1,
      g.edist p (e (s • v)) ≤ ENNReal.ofReal ‖v‖ * ENNReal.ofReal s)
    {θ : Qa ℝ (Fin n)} (hθ : ‖θ‖ = 1)
    {t : ℝ} (ht : 0 < t)
    (htS : t • θ ∈ aC2 (fun v => g.edist p (e v)) R \
      aVz (aC2 (fun v => g.edist p (e v)) R) R) :
    ∀ᶠ s in 𝓝 t, g.edist p (e (s • θ)) = ENNReal.ofReal s := by
  have hnorm : ‖t • θ‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, hθ, mul_one]
  have hne : t • θ ≠ 0 := by
    intro h
    have hh := congrArg norm h
    rw [hnorm, norm_zero] at hh
    exact ht.ne' hh
  obtain ⟨q, hq, hqR, hqS⟩ : ∃ q : ℚ, 1 < (q : ℝ) ∧
      (q : ℝ) * ‖t • θ‖ < R ∧ (q : ℝ) • (t • θ) ∈
        aC2 (fun v => g.edist p (e v)) R := by
    by_contra h
    exact htS.2 ⟨htS.1, hne, mem_iInter.mpr (fun q hq => h ⟨q, hq⟩)⟩
  have hqt : t < (q : ℝ) * t := by nlinarith
  have oai : 0 < (q : ℝ) * t := ht.trans hqt
  filter_upwards [Ioo_mem_nhds ht hqt] with s hs
  have ha0 : 0 ≤ s / ((q : ℝ) * t) := div_nonneg hs.1.le oai.le
  have ha1 : s / ((q : ℝ) * t) ≤ 1 := (div_le_one oai).mpr hs.2.le
  have hsS := hIk g he hqS (oM _ hqS.1)
    (hdist _ hqS.1) _ ha0 ha1
  have jg : (s / ((q : ℝ) * t)) • ((q : ℝ) • (t • θ)) = s • θ := by
    rw [smul_smul, smul_smul, div_mul_eq_div_mul_one_div]
    field_simp
  rw [jg] at hsS
  have hn : ‖s • θ‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg hs.1.le, hθ, mul_one]
  simpa only [mem_ofPred_eq, hn] using hsS.2
theorem tq2
    [PreconnectedSpace M]
    (g : RiemannianMetric n M) (D : aO g) {p : M} {R : ℝ}
    {e : Qa ℝ (Fin n) → M}
    (he : Qh (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (oM : ∀ v ∈ Metric.ball 0 R, ∀ s ∈ Icc (0 : ℝ) 1,
      g.cV (e (s • v))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun u : ℝ => e (u • v)) s 1) = ‖v‖)
    (hdist : ∀ v ∈ Metric.ball 0 R, ∀ s ∈ Icc (0 : ℝ) 1,
      g.edist p (e (s • v)) ≤ ENNReal.ofReal ‖v‖ * ENNReal.ofReal s)
    {θ : Qa ℝ (Fin n)} (hθ : ‖θ‖ = 1)
    {t : ℝ} (ht : 0 < t)
    (htS : t • θ ∈ aC2 (fun v => g.edist p (e v)) R \
      aVz (aC2 (fun v => g.edist p (e v)) R) R)
    (hd : Qn (𝓡 n) 𝓘(ℝ, ℝ)
      (fun x => (g.edist p x).toReal) (e (t • θ)))
    {φ : M → ℝ} (hφ : Qn (𝓡 n) 𝓘(ℝ, ℝ) φ (e (t • θ))) :
    mvfderiv (𝓡 n) (fun x => (g.edist p x).toReal) (e (t • θ))
      (D.gradient φ (e (t • θ))) = deriv (fun s => φ (e (s • θ))) t := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hed := (he.contMDiffAt (Metric.isOpen_ball.mem_nhds htS.1.1)).mdifferentiableAt
    (by simp : (∞ : ℕ∞ω) ≠ 0)
  have w8 : Qm (fun s : ℝ => s • θ) θ t := by
    simpa using (hasDerivAt_id t).smul_const θ
  have hγ := hed.comp t w8.differentiableAt.mdifferentiableAt
  have hv : g.cV (e (t • θ))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (s • θ)) t 1) = 1 := by
    rw [eHD θ hed]
    have hs := oM (t • θ) htS.1.1 1 (by simp)
    rw [← g.oaj hed] at hs
    change ‖mfderiv (𝓡 n) (𝓡 n) e (t • θ) (t • θ)‖ = ‖t • θ‖ at hs
    rw [map_smul, norm_smul, norm_smul, Real.norm_of_nonneg ht.le, hθ, mul_one] at hs
    change ‖mfderiv (𝓡 n) (𝓡 n) e (t • θ) θ‖ = 1
    nlinarith
  exact D.trh p ht hd hγ hv
    (g.trj he oM hdist hθ ht htS) hφ
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.dOi
open abq ah8 aOe aRH
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {γ η₀ η₁ : ℝ → M}
  {V : ℝ → Qa ℝ (Fin n)} {a b : ℝ}
theorem crq.source (R : crq g γ V a b η₀ η₁)
    {i : ℕ} (hi : i < R.N) {t : ℝ} (ht : t ∈ Icc (R.τ i) (R.τ (i + 1))) :
    γ t ∈ (extChartAt (𝓡 n) (R.β i)).source :=
  R.fcc i hi t ⟨by linarith [ht.1, R.b9F], by linarith [ht.2, R.b9F]⟩
theorem crq.afN (R : crq g γ V a b η₀ η₁)
    {i : ℕ} (hi : i < R.N) : Icc (R.τ i) (R.τ (i + 1)) ⊆ Icc a b := by
  intro t ht
  exact ⟨(R.agF i (by omega)).1.trans ht.1,
    ht.2.trans (R.agF (i + 1) (by omega)).2⟩
theorem crq.kUN [T2Space M]
    (R : crq g γ V a b η₀ η₁) (D : aO g)
    {I : Set ℝ} (hsub : Icc a b ⊆ I) (ow : g.og γ I)
    (hV : ∀ t ∈ I, Qj ℝ ∞ (af5 γ (γ t) V) t)
    {C : ℝ} (hC : 0 < C)
    (oM : ∀ t ∈ Icc a b, g.cV (γ t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = C)
    (hmin : ∀ᶠ s in 𝓝 (0 : ℝ),
      ENNReal.ofReal ((b - a) * C) ≤ g.edist (η₀ s) (η₁ s)) :
    0 ≤ ∑ i ∈ Finset.range R.N, ∫ t in (R.τ i)..(R.τ (i + 1)),
      a7s g D γ V t := by
  classical
  let B := fun i => g.c7 (extChartAt (𝓡 n) (R.β i)).symm
  let A := fun i => aaZ (B i)
  let E := fun i s => ∫ t in (R.τ i)..(R.τ (i + 1)), a6t (B i) (R.u i) (0, 1) (s, t)
  have hτ (i : ℕ) (_hi : i < R.N) : R.τ i ≤ R.τ (i + 1) := (R.strict i).le
  have hG (i : ℕ) : Qt ℝ 2 (B i) (extChartAt (𝓡 n) (R.β i)).target :=
    (g.apf (R.β i)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hA (i : ℕ) : Qt ℝ 1 (A i) (extChartAt (𝓡 n) (R.β i)).target := by
    intro x hx
    have hAx : Qj ℝ ∞ (A i) x := aOg
      ((g.apf (R.β i)).contDiffAt
        ((isOpen_extChartAt_target (R.β i)).mem_nhds hx))
      (g.aDh (R.β i) hx)
    exact (hAx.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)).contDiffWithinAt
  have ajU (i : ℕ) (hi : i < R.N) :
      ∀ p ∈ Ioo (-R.ε) R.ε ×ˢ Ioo (R.τ i - R.ε) (R.τ (i + 1) + R.ε),
        R.u i p ∈ (extChartAt (𝓡 n) (R.β i)).target := by
    intro p hp
    exact R.iG i hi p ⟨hp.1,
      ⟨by linarith [hp.2.1, R.d4U], by linarith [hp.2.2, R.d4U]⟩⟩
  have hzero (i : ℕ) (hi : i < R.N) (t : ℝ) (ht : t ∈ Icc (R.τ i) (R.τ (i + 1))) :
      a6t (B i) (R.u i) (0, 1) (0, t) = (1 / 2 : ℝ) * C ^ 2 := by
    rw [kUO g (R.β i)
      ((ow.contMDiffAt (hsub (R.afN hi ht))).mdifferentiableAt one_ne_zero)
      (R.source hi ht) ((R.smooth i hi).differentiable (by norm_num) _) (R.base i hi t ht),
      oM t (R.afN hi ht)]
  have fG6 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i < R.N,
      (extChartAt (𝓡 n) (R.β i)).symm (R.u i (s, R.τ i)) = R.η i s ∧
      (extChartAt (𝓡 n) (R.β i)).symm (R.u i (s, R.τ (i + 1))) = R.η (i + 1) s := by
    have hfinite : ∀ i ∈ Finset.range R.N, ∀ᶠ s in 𝓝 (0 : ℝ),
        (extChartAt (𝓡 n) (R.β i)).symm (R.u i (s, R.τ i)) = R.η i s ∧
        (extChartAt (𝓡 n) (R.β i)).symm (R.u i (s, R.τ (i + 1))) = R.η (i + 1) s := by
      intro i hi
      filter_upwards [R.dlv i (Finset.mem_range.mp hi),
        R.dlw i (Finset.mem_range.mp hi)] with s hs hs'
      exact ⟨hs.1 ▸ (extChartAt (𝓡 n) (R.β i)).left_inv hs.2,
        hs'.1 ▸ (extChartAt (𝓡 n) (R.β i)).left_inv hs'.2⟩
    simpa only [Finset.mem_range] using (eventually_all_finset (Finset.range R.N)).mpr hfinite
  obtain ⟨l, r, hlr, ko⟩ := (fG6.and hmin).exists_Ioo_subset
  let ε := min R.ε (min (-l) r)
  have hε : 0 < ε := lt_min R.ε_pos (lt_min (neg_pos.mpr hlr.1) hlr.2)
  have hεR : ε ≤ R.ε := min_le_left _ _
  have hεl : ε ≤ -l := (min_le_right _ _).trans (min_le_left _ _)
  have hεr : ε ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  have cQ {s : ℝ} (hs : s ∈ Ioo (-ε) ε) : s ∈ Ioo (-R.ε) R.ε :=
    ⟨by linarith [hs.1], hs.2.trans_le hεR⟩
  have hj {s : ℝ} (hs : s ∈ Ioo (-ε) ε) := ko
    (show s ∈ Ioo l r from ⟨by linarith [hs.1], hs.2.trans_le hεr⟩)
  have hlocal : IsLocalMin (fun s => ∑ i ∈ Finset.range R.N, E i s) 0 :=
    Poincare.aCt.Conjugate.obn
      g R.τ R.β R.u R.η hε hC hτ R.smooth
      (fun s hs i hi t ht => R.iG i hi (s, t)
        ⟨cQ hs, ⟨by linarith [ht.1, R.b9F], by linarith [ht.2, R.b9F]⟩⟩)
      (fun _ hs i hi => ((hj hs).1 i hi).1)
      (fun _ hs i hi => ((hj hs).1 i hi).2)
      (fun s hs => by simpa only [R.obk, R.obl, R.left, R.right]
        using (hj hs).2) hzero
  have fO (i : ℕ) (hi : i < R.N) (s : ℝ) (hs : s ∈ Ioo (-R.ε) R.ε) :
      Qm (E i) (deriv (E i) s) s := by
    exact (kUP (hτ i hi) R.ε_pos (hG i) (R.smooth i hi)
      (ajU i hi) hs).differentiableAt.hasDerivAt
  have kJ (i : ℕ) (hi : i < R.N) :
      Qm (deriv (E i))
        (∫ t in (R.τ i)..(R.τ (i + 1)), dlx (B i) (A i) (R.u i) t) 0 := by
    apply kUQ (hτ i hi) R.ε_pos
      (isOpen_extChartAt_target (R.β i)) (fun _ _ _ => g.symm _ _ _)
      (c7E g (R.β i))
      (fun _ hx => cYl g (R.β i) hx)
      (hG i) (hA i) (R.smooth i hi) (ajU i hi)
    · intro t ht
      exact eKG g (R.β i) ow
        (hsub (R.afN hi ht)) (R.source hi ht)
        (((R.smooth i hi).of_le (by norm_num)).contDiffAt)
        (fun s => (hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s))
        (R.base i hi t ht)
    · exact eKG g (R.β i) (R.d4V i)
        ⟨by linarith [R.δ_pos i], R.δ_pos i⟩ (R.dlv i hi).self_of_nhds.2
        (((R.smooth i hi).of_le (by norm_num)).contDiffAt)
        (fun s => (hasDerivAt_id s).prodMk (hasDerivAt_const s (R.τ i)))
        ((R.dlv i hi).mono fun _ h => h.1)
    · exact eKG g (R.β i) (R.d4V (i + 1))
        ⟨by linarith [R.δ_pos (i + 1)], R.δ_pos (i + 1)⟩
        (R.dlw i hi).self_of_nhds.2
        (((R.smooth i hi).of_le (by norm_num)).contDiffAt)
        (fun s => (hasDerivAt_id s).prodMk (hasDerivAt_const s (R.τ (i + 1))))
        ((R.dlw i hi).mono fun _ h => h.1)
  have hnonneg := obo R.ε_pos fO kJ hlocal
  convert hnonneg using 1
  apply Finset.sum_congr rfl
  intro i hi
  apply intervalIntegral.integral_congr
  intro t ht
  have hi' := Finset.mem_range.mp hi
  have ht' : t ∈ Icc (R.τ i) (R.τ (i + 1)) := by
    simpa only [uIcc_of_le (R.strict i).le] using ht
  have hqt := Conjugate.Realization.aVh ow
    (hsub (R.afN hi' ht'))
  have hVa := eJJ hqt (mem_extChartAt_source _) (R.source hi' ht')
    (hV t (hsub (R.afN hi' ht')))
  exact (hL4 g D (R.β i) hqt (R.source hi' ht')
    (hVa.differentiableAt (by simp))
    (((R.smooth i hi').of_le (by norm_num)).contDiffAt)
    (R.base i hi' t ht') (R.field i hi' t ht')).symm
theorem crq.jnL [T2Space M]
    (R : crq g γ V a b η₀ η₁) (D : aO g)
    {I : Set ℝ} (hsub : Icc a b ⊆ I) (ow : g.og γ I)
    (hV : ∀ t ∈ I, Qj ℝ ∞ (af5 γ (γ t) V) t)
    (i : ℕ) (hi : i < R.N) :
    IntervalIntegrable (a7s g D γ V)
      MeasureTheory.volume (R.τ i) (R.τ (i + 1)) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (R.strict i).le]
  let B := g.c7 (extChartAt (𝓡 n) (R.β i)).symm
  let A := aaZ B
  have hG : Qt ℝ 2 B (extChartAt (𝓡 n) (R.β i)).target :=
    (g.apf (R.β i)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hA : Qt ℝ 1 A (extChartAt (𝓡 n) (R.β i)).target := by
    intro x hx
    have hAx : Qj ℝ ∞ A x := aOg
      ((g.apf (R.β i)).contDiffAt
        ((isOpen_extChartAt_target (R.β i)).mem_nhds hx))
      (g.aDh (R.β i) hx)
    exact (hAx.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)).contDiffWithinAt
  have hc := jnM
    (isOpen_extChartAt_target (R.β i)) hG hA (R.smooth i hi)
    (J := Icc (R.τ i) (R.τ (i + 1)))
    (fun t ht => R.iG i hi (0, t) ⟨⟨by linarith [R.ε_pos], R.ε_pos⟩,
      ⟨by linarith [ht.1, R.b9F], by linarith [ht.2, R.b9F]⟩⟩)
  apply hc.congr
  intro t ht
  have hqt := Conjugate.Realization.aVh ow
    (hsub (R.afN hi ht))
  have hVa := eJJ hqt (mem_extChartAt_source _) (R.source hi ht)
    (hV t (hsub (R.afN hi ht)))
  exact (hL4 g D (R.β i) hqt (R.source hi ht)
    (hVa.differentiableAt (by simp))
    (((R.smooth i hi).of_le (by norm_num)).contDiffAt)
    (R.base i hi t ht) (R.field i hi t ht)).symm
end PoincareMT.dOi
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.cen
open aOe ah8 abq
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem d2Y
    (g : RiemannianMetric n M)
    {q : ℝ → M} {I : Set ℝ} {a b : ℝ} (hab : a < b)
    (hI : IsOpen I) (hq : Qh 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I)
    (hsub : Icc a b ⊆ I) :
    ∃ P : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n),
      (∀ t ∈ Icc a b, (P t).IsInvertible) ∧
      (∀ t ∈ Icc a b, ∀ u,
        Qj ℝ ∞ (af5 q (q t) (fun s => P s u)) t ∧
        afs g q (fun s => P s u) 1 t = 0) ∧
      ∀ t ∈ Icc a b, ∀ u v,
        g.inner (q t) (P t u) (P t v) = inner ℝ u v := by
  obtain ⟨Q, _, hQi, hQ, hpair⟩ := jfF g hab hI hq hsub
  obtain ⟨L, hL⟩ := g.eJf (q a)
  refine ⟨fun t => (Q t).comp L.toContinuousLinearMap, ?_, ?_, ?_⟩
  · exact fun t ht => (hQi t ht).comp ⟨L, rfl⟩
  · exact fun t ht u => hQ t ht (L u)
  · intro t ht u v
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ← g.eJe] using (hpair t ht (L u) (L v)).trans
        (by simpa only [g.eJe] using hL u v)
omit [Qe (𝓡 n) ∞ M] in
theorem d2Z
    {q : ℝ → M} {P : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)}
    {W : ℝ → Qa ℝ (Fin n)} {a : M} {t : ℝ}
    (hP : ∀ u, Qj ℝ ∞ (af5 q a (fun s => P s u)) t)
    (hW : Qj ℝ ∞ W t) :
    Qj ℝ ∞ (af5 q a (fun s => P s (W s))) t := by
  let Q := fun s => (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) (q s)).comp (P s)
  have hQ : Qj ℝ ∞ Q t := eJD hP
  exact hQ.clm_apply hW
theorem hMX
    {q : ℝ → M} {P : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)}
    {W : ℝ → Qa ℝ (Fin n)} {a b t : ℝ}
    (ht : t ∈ Ioo a b)
    (hi : ∀ s ∈ Icc a b, (P s).IsInvertible)
    (hq : Qr 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t)
    (hP : ∀ u, Qj ℝ ∞ (af5 q (q t) (fun s => P s u)) t ∧
      afs g q (fun s => P s u) 1 t = 0)
    (hW : Qj ℝ ∞ W t) :
    afs g q (fun s => P s (W s)) 1 t = P t (deriv W t) := by
  have hV := d2Z (fun u => (hP u).1) hW
  have hd := bZL g (ht.1.trans ht.2)
    (Ioo_subset_Icc_self ht) hi hq hP (hV.differentiableAt (by simp))
  have heq : (fun s => (P s).inverse (P s (W s))) =ᶠ[𝓝 t] W := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact (hi s hs).inverse_apply_self (W s)
  have hd' := (hd.congr_of_eventuallyEq heq.symm).deriv
  have hp := congrArg (P t) hd'
  rw [(hi t (Ioo_subset_Icc_self ht)).self_apply_inverse] at hp
  exact hp.symm
theorem emX
    {q : ℝ → M} {P : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)}
    {J : (s : ℝ) → Qc (𝓡 n) (q s)} {t : ℝ}
    (hi : (P t).IsInvertible)
    (hq : Qr 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t)
    (hP : ∀ u, Qj ℝ ∞ (af5 q (q t) (fun s => P s u)) t)
    (hJ : Qj ℝ ∞ (af5 q (q t) J) t) :
    Qj ℝ ∞ (fun s => (P s).inverse (J s)) t := by
  let L : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    fun s => mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) (q t)) (q s)
  let Q := fun s => (L s).comp (P s)
  have hL : (L t).IsInvertible := isInvertible_mfderiv_extChartAt (mem_extChartAt_source _)
  have hQ : Qj ℝ ∞ Q t := eJD hP
  have hInv := ((hL.comp hi).contDiffAt_map_inverse (n := ∞)).comp t hQ
  have hrep : (fun s => (P s).inverse (J s)) =ᶠ[𝓝 t]
      fun s => (Q s).inverse (af5 q (q t) J s) := by
    filter_upwards [hq.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓡 n) (q t)).mem_nhds (mem_extChartAt_source _))]
      with s hs
    have hLs : (L s).IsInvertible := isInvertible_mfderiv_extChartAt hs
    change (P s).inverse (J s) = ((L s).comp (P s)).inverse (L s (J s))
    rw [hLs.inverse_comp_apply_of_left, hLs.inverse_apply_self]
  exact (hInv.clm_apply hJ).congr_of_eventuallyEq hrep
theorem e9b (D : aO g)
    {q : ℝ → M} {P : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)}
    {W : ℝ → Qa ℝ (Fin n)} {a b t : ℝ}
    (ht : t ∈ Ioo a b)
    (hi : ∀ s ∈ Icc a b, (P s).IsInvertible)
    (hq : Qr 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t)
    (hP : ∀ u, Qj ℝ ∞ (af5 q (q t) (fun s => P s u)) t ∧
      afs g q (fun s => P s u) 1 t = 0)
    (hp : ∀ u v, g.inner (q t) (P t u) (P t v) = inner ℝ u v)
    (hW : Qj ℝ ∞ W t) :
    aRH.a7s g D q (fun s => P s (W s)) t =
      Poincare.ODE.Jacobi.a0m (coefficient g q P) W (deriv W) W (deriv W) t := by
  unfold aRH.a7s Poincare.ODE.Jacobi.a0m
  rw [hMX ht hi hq hP hW, hp]
  congr 1
  simp only [coefficient, djQ D P (mem_extChartAt_source _) hq]
  rw [← hp, (hi t (Ioo_subset_Icc_self ht)).self_apply_inverse]
end PoincareMT.cen
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.Conjugate.Realization
open abq ah8 aOe aRH
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {γ : ℝ → M}
  {V₀ V₁ : ℝ → Qa ℝ (Fin n)} {a c b : ℝ}
private theorem eKO.source
    (R : eKO g γ V₀ V₁ a c b)
    {i : ℕ} (hi : i < R.N) {t : ℝ} (ht : t ∈ Icc (R.τ i) (R.τ (i + 1))) :
    γ t ∈ (extChartAt (𝓡 n) (R.β i)).source :=
  R.fcc i hi t ⟨by linarith [ht.1, R.b9F], by linarith [ht.2, R.b9F]⟩
private theorem eKO.afN
    (R : eKO g γ V₀ V₁ a c b)
    {i : ℕ} (hi : i < R.N) : Icc (R.τ i) (R.τ (i + 1)) ⊆ Icc a b := by
  intro t ht
  exact ⟨(R.agF i (by omega)).1.trans ht.1,
    ht.2.trans (R.agF (i + 1) (by omega)).2⟩
theorem eKO.kUN [T2Space M]
    (R : eKO g γ V₀ V₁ a c b) (D : aO g)
    {I : Set ℝ} (hsub : Icc a b ⊆ I) (ow : g.og γ I)
    (hV₀ : ∀ t ∈ I, Qj ℝ ∞ (af5 γ (γ t) V₀) t)
    (hV₁ : ∀ t ∈ I, Qj ℝ ∞ (af5 γ (γ t) V₁) t)
    {C : ℝ} (hC : 0 < C)
    (oM : ∀ t ∈ Icc a b, g.cV (γ t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = C)
    (hmin : g.edist (γ a) (γ b) = ENNReal.ofReal ((b - a) * C)) :
    0 ≤ ∑ i ∈ Finset.range R.N, ∫ t in (R.τ i)..(R.τ (i + 1)),
      a7s g D γ (if i < R.k then V₀ else V₁) t := by
  classical
  let B := fun i => g.c7 (extChartAt (𝓡 n) (R.β i)).symm
  let A := fun i => aaZ (B i)
  let E := fun i s => ∫ t in (R.τ i)..(R.τ (i + 1)), a6t (B i) (R.u i) (0, 1) (s, t)
  have hτ (i : ℕ) (_hi : i < R.N) : R.τ i ≤ R.τ (i + 1) := (R.strict i).le
  have hG (i : ℕ) : Qt ℝ 2 (B i) (extChartAt (𝓡 n) (R.β i)).target :=
    (g.apf (R.β i)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hA (i : ℕ) : Qt ℝ 1 (A i) (extChartAt (𝓡 n) (R.β i)).target := by
    intro x hx
    have hAx : Qj ℝ ∞ (A i) x := aOg
      ((g.apf (R.β i)).contDiffAt
        ((isOpen_extChartAt_target (R.β i)).mem_nhds hx))
      (g.aDh (R.β i) hx)
    exact (hAx.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)).contDiffWithinAt
  have ajU (i : ℕ) (hi : i < R.N) :
      ∀ p ∈ Ioo (-R.ε) R.ε ×ˢ Ioo (R.τ i - R.ε) (R.τ (i + 1) + R.ε),
        R.u i p ∈ (extChartAt (𝓡 n) (R.β i)).target := by
    intro p hp
    exact R.iG i hi p ⟨hp.1,
      ⟨by linarith [hp.2.1, R.d4U], by linarith [hp.2.2, R.d4U]⟩⟩
  have hzero (i : ℕ) (hi : i < R.N) (t : ℝ) (ht : t ∈ Icc (R.τ i) (R.τ (i + 1))) :
      a6t (B i) (R.u i) (0, 1) (0, t) = (1 / 2 : ℝ) * C ^ 2 := by
    rw [kUO g (R.β i)
      ((ow.contMDiffAt (hsub (R.afN hi ht))).mdifferentiableAt one_ne_zero)
      (R.source hi ht) ((R.smooth i hi).differentiable (by norm_num) _) (R.base i hi t ht),
      oM t (R.afN hi ht)]
  have fG6 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i < R.N,
      (extChartAt (𝓡 n) (R.β i)).symm (R.u i (s, R.τ i)) = R.η i s ∧
      (extChartAt (𝓡 n) (R.β i)).symm (R.u i (s, R.τ (i + 1))) = R.η (i + 1) s := by
    have hfinite : ∀ i ∈ Finset.range R.N, ∀ᶠ s in 𝓝 (0 : ℝ),
        (extChartAt (𝓡 n) (R.β i)).symm (R.u i (s, R.τ i)) = R.η i s ∧
        (extChartAt (𝓡 n) (R.β i)).symm (R.u i (s, R.τ (i + 1))) = R.η (i + 1) s := by
      intro i hi
      filter_upwards [R.dlv i (Finset.mem_range.mp hi),
        R.dlw i (Finset.mem_range.mp hi)] with s hs hs'
      exact ⟨hs.1 ▸ (extChartAt (𝓡 n) (R.β i)).left_inv hs.2,
        hs'.1 ▸ (extChartAt (𝓡 n) (R.β i)).left_inv hs'.2⟩
    simpa only [Finset.mem_range] using (eventually_all_finset (Finset.range R.N)).mpr hfinite
  obtain ⟨l, r, hlr, ko⟩ := fG6.exists_Ioo_subset
  let ε := min R.ε (min (-l) r)
  have hε : 0 < ε := lt_min R.ε_pos (lt_min (neg_pos.mpr hlr.1) hlr.2)
  have hεR : ε ≤ R.ε := min_le_left _ _
  have hεl : ε ≤ -l := (min_le_right _ _).trans (min_le_left _ _)
  have hεr : ε ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  have cQ {s : ℝ} (hs : s ∈ Ioo (-ε) ε) : s ∈ Ioo (-R.ε) R.ε :=
    ⟨by linarith [hs.1], hs.2.trans_le hεR⟩
  have hj {s : ℝ} (hs : s ∈ Ioo (-ε) ε) := ko
    (show s ∈ Ioo l r from ⟨by linarith [hs.1], hs.2.trans_le hεr⟩)
  have hlocal : IsLocalMin (fun s => ∑ i ∈ Finset.range R.N, E i s) 0 :=
    Poincare.aCt.Conjugate.twh g R.τ R.β R.u R.η
      hε hC hτ R.smooth
      (fun s hs i hi t ht => R.iG i hi (s, t)
        ⟨cQ hs, ⟨by linarith [ht.1, R.b9F], by linarith [ht.2, R.b9F]⟩⟩)
      (fun _ hs i hi => (hj hs i hi).1) (fun _ hs i hi => (hj hs i hi).2)
      (fun s _ => by simpa only [R.cPC, R.gqv, R.left, R.right] using hmin)
      hzero
  have fO (i : ℕ) (hi : i < R.N) (s : ℝ) (hs : s ∈ Ioo (-R.ε) R.ε) :
      Qm (E i) (deriv (E i) s) s := by
    exact (kUP (hτ i hi) R.ε_pos (hG i) (R.smooth i hi)
      (ajU i hi) hs).differentiableAt.hasDerivAt
  have kJ (i : ℕ) (hi : i < R.N) :
      Qm (deriv (E i))
        (∫ t in (R.τ i)..(R.τ (i + 1)), dlx (B i) (A i) (R.u i) t) 0 := by
    apply kUQ (hτ i hi) R.ε_pos
      (isOpen_extChartAt_target (R.β i)) (fun _ _ _ => g.symm _ _ _)
      (c7E g (R.β i))
      (fun _ hx => cYl g (R.β i) hx)
      (hG i) (hA i) (R.smooth i hi) (ajU i hi)
    · intro t ht
      exact eKG g (R.β i) ow
        (hsub (R.afN hi ht)) (R.source hi ht)
        (((R.smooth i hi).of_le (by norm_num)).contDiffAt)
        (fun s => (hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s))
        (R.base i hi t ht)
    · exact eKG g (R.β i) (R.d4V i)
        ⟨by linarith [R.δ_pos i], R.δ_pos i⟩ (R.dlv i hi).self_of_nhds.2
        (((R.smooth i hi).of_le (by norm_num)).contDiffAt)
        (fun s => (hasDerivAt_id s).prodMk (hasDerivAt_const s (R.τ i)))
        ((R.dlv i hi).mono fun _ h => h.1)
    · exact eKG g (R.β i) (R.d4V (i + 1))
        ⟨by linarith [R.δ_pos (i + 1)], R.δ_pos (i + 1)⟩
        (R.dlw i hi).self_of_nhds.2
        (((R.smooth i hi).of_le (by norm_num)).contDiffAt)
        (fun s => (hasDerivAt_id s).prodMk (hasDerivAt_const s (R.τ (i + 1))))
        ((R.dlw i hi).mono fun _ h => h.1)
  have hnonneg := obo R.ε_pos fO kJ hlocal
  convert hnonneg using 1
  apply Finset.sum_congr rfl
  intro i hi
  apply intervalIntegral.integral_congr
  intro t ht
  have hi' := Finset.mem_range.mp hi
  have ht' : t ∈ Icc (R.τ i) (R.τ (i + 1)) := by
    simpa only [uIcc_of_le (R.strict i).le] using ht
  have hqt := aVh ow (hsub (R.afN hi' ht'))
  have hV : Qj ℝ ∞ (af5 γ (γ t) (if i < R.k then V₀ else V₁)) t := by
    split_ifs
    · exact hV₀ t (hsub (R.afN hi' ht'))
    · exact hV₁ t (hsub (R.afN hi' ht'))
  have hVa := eJJ hqt (mem_extChartAt_source _) (R.source hi' ht') hV
  exact (hL4 g D (R.β i) hqt (R.source hi' ht')
    (hVa.differentiableAt (by simp))
    (((R.smooth i hi').of_le (by norm_num)).contDiffAt)
    (R.base i hi' t ht') (R.field i hi' t ht')).symm
private theorem eKO.jnL [T2Space M]
    (R : eKO g γ V₀ V₁ a c b) (D : aO g)
    {I : Set ℝ} (hsub : Icc a b ⊆ I) (ow : g.og γ I)
    (hV₀ : ∀ t ∈ I, Qj ℝ ∞ (af5 γ (γ t) V₀) t)
    (hV₁ : ∀ t ∈ I, Qj ℝ ∞ (af5 γ (γ t) V₁) t)
    (i : ℕ) (hi : i < R.N) :
    IntervalIntegrable (a7s g D γ (if i < R.k then V₀ else V₁))
      MeasureTheory.volume (R.τ i) (R.τ (i + 1)) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (R.strict i).le]
  let B := g.c7 (extChartAt (𝓡 n) (R.β i)).symm
  let A := aaZ B
  have hG : Qt ℝ 2 B (extChartAt (𝓡 n) (R.β i)).target :=
    (g.apf (R.β i)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hA : Qt ℝ 1 A (extChartAt (𝓡 n) (R.β i)).target := by
    intro x hx
    have hAx : Qj ℝ ∞ A x := aOg
      ((g.apf (R.β i)).contDiffAt
        ((isOpen_extChartAt_target (R.β i)).mem_nhds hx))
      (g.aDh (R.β i) hx)
    exact (hAx.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)).contDiffWithinAt
  have hc := jnM
    (isOpen_extChartAt_target (R.β i)) hG hA (R.smooth i hi)
    (J := Icc (R.τ i) (R.τ (i + 1)))
    (fun t ht => R.iG i hi (0, t) ⟨⟨by linarith [R.ε_pos], R.ε_pos⟩,
      ⟨by linarith [ht.1, R.b9F], by linarith [ht.2, R.b9F]⟩⟩)
  apply hc.congr
  intro t ht
  have hqt := aVh ow (hsub (R.afN hi ht))
  have hV : Qj ℝ ∞ (af5 γ (γ t) (if i < R.k then V₀ else V₁)) t := by
    split_ifs
    · exact hV₀ t (hsub (R.afN hi ht))
    · exact hV₁ t (hsub (R.afN hi ht))
  have hVa := eJJ hqt (mem_extChartAt_source _) (R.source hi ht) hV
  exact (hL4 g D (R.β i) hqt (R.source hi ht)
    (hVa.differentiableAt (by simp))
    (((R.smooth i hi).of_le (by norm_num)).contDiffAt)
    (R.base i hi t ht) (R.field i hi t ht)).symm
theorem fDa [T2Space M]
    (g : RiemannianMetric n M) (D : aO g)
    {γ : ℝ → M} {V₀ V₁ : ℝ → Qa ℝ (Fin n)} {a c b : ℝ}
    (hac : a < c) (hcb : c < b) {I : Set ℝ} (hI : IsOpen I) (hsub : Icc a b ⊆ I)
    (ow : g.og γ I)
    (hV₀ : ∀ t ∈ I, Qj ℝ ∞ (af5 γ (γ t) V₀) t)
    (hV₁ : ∀ t ∈ I, Qj ℝ ∞ (af5 γ (γ t) V₁) t)
    (hmatch : V₀ c = V₁ c) (hleft : V₀ a = 0) (hright : V₁ b = 0)
    {C : ℝ} (hC : 0 < C)
    (oM : ∀ t ∈ Icc a b, g.cV (γ t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = C)
    (hmin : g.edist (γ a) (γ b) = ENNReal.ofReal ((b - a) * C)) :
    0 ≤ (∫ t in a..c, a7s g D γ V₀ t) +
      ∫ t in c..b, a7s g D γ V₁ t := by
  classical
  obtain ⟨R⟩ := tws g hac hcb hI hsub ow hV₀ hV₁ hmatch hleft hright
  have hnonneg := R.kUN D hsub ow hV₀ hV₁ hC oM hmin
  have hsum : (∑ i ∈ Finset.range R.N, ∫ t in (R.τ i)..(R.τ (i + 1)),
      a7s g D γ (if i < R.k then V₀ else V₁) t) =
        (∫ t in a..c, a7s g D γ V₀ t) +
          ∫ t in c..b, a7s g D γ V₁ t := by
    rw [← Finset.sum_range_add_sum_Ico _ R.jnV.le]
    have hleft : (∑ i ∈ Finset.range R.k, ∫ t in (R.τ i)..(R.τ (i + 1)),
        a7s g D γ (if i < R.k then V₀ else V₁) t) =
          ∫ t in (R.τ 0)..(R.τ R.k), a7s g D γ V₀ t := by
      calc
        _ = ∑ i ∈ Finset.range R.k, ∫ t in (R.τ i)..(R.τ (i + 1)),
            a7s g D γ V₀ t := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [if_pos (Finset.mem_range.mp hi)]
        _ = _ := intervalIntegral.sum_integral_adjacent_intervals fun i hi => by
          simpa only [if_pos hi] using
            R.jnL D hsub ow hV₀ hV₁ i (hi.trans R.jnV)
    have hright : (∑ i ∈ Finset.Ico R.k R.N, ∫ t in (R.τ i)..(R.τ (i + 1)),
        a7s g D γ (if i < R.k then V₀ else V₁) t) =
          ∫ t in (R.τ R.k)..(R.τ R.N), a7s g D γ V₁ t := by
      calc
        _ = ∑ i ∈ Finset.Ico R.k R.N, ∫ t in (R.τ i)..(R.τ (i + 1)),
            a7s g D γ V₁ t := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [if_neg (not_lt.mpr (Finset.mem_Ico.mp hi).1)]
        _ = _ := intervalIntegral.sum_integral_adjacent_intervals_Ico R.jnV.le fun i hi => by
          simpa only [if_neg (not_lt.mpr hi.1)] using
            R.jnL D hsub ow hV₀ hV₁ i hi.2
    rw [hleft, hright, R.left, R.corner, R.right]
  simpa only [hsum] using hnonneg
end PoincareMT.Conjugate.Realization
end
end
section
noncomputable section
open Set Function MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem tuQ
    (g : RiemannianMetric n M) {f : Qa ℝ (Fin n) → M}
    {x : Qa ℝ (Fin n)} {C : ℝ} (hC : 0 < C)
    (hi : Injective (mfderiv (𝓡 n) (𝓡 n) f x))
    (hbound : ∀ w : Qa ℝ (Fin n),
      ‖w‖ ≤ C * g.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x w)) :
    ((n.factorial : ℝ) * C ^ n)⁻¹ ≤ g.zR f x := by
  obtain ⟨A, hA, hdet⟩ := g.dlk hi
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hentry (i j : Fin n) :
      |LinearMap.toMatrix b.toBasis b.toBasis A.symm.toContinuousLinearMap.toLinearMap i j| ≤ C := by
    rw [LinearMap.toMatrix_apply]
    change |(A.symm (b j)) i| ≤ C
    calc
      |(A.symm (b j)) i| ≤ ‖A.symm (b j)‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (A.symm (b j)) i
      _ ≤ C * g.cV (f x)
          (mfderiv (𝓡 n) (𝓡 n) f x (A.symm (b j))) := hbound _
      _ = C * ‖b j‖ := by rw [← hA, A.apply_symm_apply]
      _ = C := by simp [b, EuclideanSpace.basisFun_apply]
  have hinv := Matrix.det_le (abv := AbsoluteValue.abs) hentry
  rw [LinearMap.det_toMatrix] at hinv
  change |A.symm.toContinuousLinearMap.det| ≤ _ at hinv
  have hinv' : |A.symm.toContinuousLinearMap.det| ≤ (n.factorial : ℝ) * C ^ n := by
    simpa only [Fintype.card_fin, nsmul_eq_mul] using hinv
  have ad7 : |A.symm.toContinuousLinearMap.det| * |A.toContinuousLinearMap.det| = 1 := by
    rw [← abs_mul]
    change |A.toLinearEquiv.symm.toLinearMap.det * A.toLinearEquiv.toLinearMap.det| = 1
    rw [A.toLinearEquiv.det_symm_mul_det, abs_one]
  have mo : 0 < (n.factorial : ℝ) * C ^ n := by positivity
  rw [inv_eq_one_div]
  apply (div_le_iff₀ mo).mpr
  rw [← hdet]
  nlinarith [mul_le_mul_of_nonneg_right hinv' (abs_nonneg A.toContinuousLinearMap.det)]
theorem tuR
    [Qk M] [Qs M] [T3Space M]
    (g : RiemannianMetric n M) {f : Qa ℝ (Fin n) → M}
    {U : Set (Qa ℝ (Fin n))} {C : ℝ} (hC : 0 < C)
    (hU : Jb U) (hf : ∀ x ∈ U, Qn (𝓡 n) (𝓡 n) f x)
    (hinj : InjOn f U)
    (hderiv : ∀ x ∈ U, Injective (mfderiv (𝓡 n) (𝓡 n) f x))
    (hbound : ∀ x ∈ U, ∀ w : Qa ℝ (Fin n),
      ‖w‖ ≤ C * g.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x w)) :
    ENNReal.ofReal (((n.factorial : ℝ) * C ^ n)⁻¹) * volume U ≤
      g.e6 (f '' U) := by
  rw [g.gqn hU hf hinj]
  calc
    _ = ∫⁻ _ in U, ENNReal.ofReal (((n.factorial : ℝ) * C ^ n)⁻¹) := by simp
    _ ≤ _ := setLIntegral_mono' hU fun x hx => ENNReal.ofReal_le_ofReal
      (g.tuQ hC (hderiv x hx) (hbound x hx))
theorem tuH
    [Qk M] [Qs M] [T3Space M]
    (g : RiemannianMetric n M) (p : M)
    {e : Qa ℝ (Fin n) → M} {r R : ℝ}
    (he : Qh (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 r))
    (hinj : InjOn e (Metric.ball 0 r))
    (hmaps : MapsTo e (Metric.ball 0 r) (g.ball p R))
    (jG : ∀ x ∈ Metric.ball 0 r, ∀ w : Qa ℝ (Fin n),
      ‖w‖ / 2 ≤ g.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x w)) :
    ENNReal.ofReal (((n.factorial : ℝ) * (2 : ℝ) ^ n)⁻¹) *
        volume (Metric.ball (0 : Qa ℝ (Fin n)) r) ≤
      g.e6 (g.ball p R) := by
  refine (g.tuR
    (by norm_num : (0 : ℝ) < 2) Metric.isOpen_ball.measurableSet
    (fun x hx => (he.contMDiffAt (Metric.isOpen_ball.mem_nhds hx)).mdifferentiableAt
      (by simp)) hinj
    (fun x hx => (g.jnB x (jG x hx)).1)
    (fun x hx w => by linarith [jG x hx w])).trans ?_
  exact measure_mono (image_subset_iff.mpr hmaps)
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
namespace Poincare.aCt
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
omit [T2Space M] in
theorem eH6
    (g : PoincareMT.RiemannianMetric n M) {γ : ℝ → M} {I : Set ℝ}
    (hγ : g.og γ I) {t : ℝ} (ht : t ∈ I)
    {p : M} (hp : γ t = p) {w : Qa ℝ (Fin n)}
    (hd : Qm (fun u => extChartAt (𝓡 n) p (γ u)) w t) :
    g.cV p w =
      g.cV (γ t) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1) := by
  have hc : Qn (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (γ t) := by
    rw [hp]
    exact mdifferentiableAt_extChartAt (mem_chart_source _ p)
  have hchain := mfderiv_comp t hc
    ((hγ.contMDiffAt ht).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hchain
  have hv := congrArg (fun L => L (1 : ℝ)) hchain
  change (fderiv ℝ (fun u => extChartAt (𝓡 n) p (γ u)) t) 1 =
    mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (γ t)
      (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1) at hv
  rw [fderiv_eq_smul_deriv, one_smul, hd.deriv] at hv
  have hid : ∀ v : Qc (𝓡 n) (γ t),
      mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (γ t) v = v := by
    rw [hp]
    intro v
    rw [mfderiv_extChartAt_self]
    rfl
  rw [hid] at hv
  unfold PoincareMT.RiemannianMetric.cV
  rw [hv, hp]
omit [T2Space M] in
theorem enu
    (g : PoincareMT.RiemannianMetric n M) {γ : ℝ → M} {a b s t : ℝ}
    (hγ : g.og γ (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    g.cV (γ s) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ s 1) =
      g.cV (γ t) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1) := by
  have hh := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hγ.b8X hu).hasDerivWithinAt)
    (fun _ _ => (by simp : ‖(0 : ℝ)‖ ≤ (0 : ℝ))) ht hs
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hh
omit [T2Space M] in
theorem fDK
    (g : PoincareMT.RiemannianMetric n M) {γ : ℝ → M} {a b C s t : ℝ}
    (hγ : g.og γ (Icc a b))
    (hC : ∀ u ∈ Icc a b,
      g.cV (γ u) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ u 1) = C)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    g.edist (γ s) (γ t) ≤ ENNReal.ofReal (|s - t| * C) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have yI : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
      g.edist (γ u) (γ v) ≤ ENNReal.ofReal ((v - u) * C) := by
    intro u hu v hv huv
    have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
    have hd := Manifold.riemannianEDist_le_pathELength
      (hγ.contMDiffOn.mono hsub) rfl rfl huv
    have hl := g.cPA (fun z hz => hC z (hsub hz))
    change g.edist (γ u) (γ v) ≤ g.pathELength γ u v at hd
    rw [hl, mul_comm, ← ENNReal.ofReal_mul (sub_nonneg.mpr huv)] at hd
    exact hd
  rcases le_total s t with hst | hts
  · simpa only [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub] using yI s hs t ht hst
  · simpa only [PoincareMT.RiemannianMetric.edist, Manifold.riemannianEDist_comm,
      abs_of_nonneg (sub_nonneg.mpr hts)] using yI t ht s hs hts
theorem tvY
    (g : PoincareMT.RiemannianMetric n M) (p : M)
    {α η β : ℝ → M}
    (hα : g.og α (Icc (0 : ℝ) 1))
    (hη : g.og η (Icc (0 : ℝ) 1))
    (hβ : g.og β (Icc (0 : ℝ) 1))
    (hα0 : α 0 = p) (hη0 : η 0 = p) (hβ0 : β 0 = p)
    {u v w : Qa ℝ (Fin n)}
    (hαv : Qm (fun t => extChartAt (𝓡 n) p (α t)) u 0)
    (hηv : Qm (fun t => extChartAt (𝓡 n) p (η t)) v 0)
    (hβv : Qm (fun t => extChartAt (𝓡 n) p (β t)) w 0)
    (hu : 0 < g.cV p u) (hw : 0 < g.cV p w)
    (huv : g.cV p u = g.cV p v)
    (dlj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (α s) (α t) ≤ ENNReal.ofReal (|s - t| * g.cV p u))
    (tvZ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (η s) (η t) ≤ ENNReal.ofReal (|s - t| * g.cV p v))
    (c8I : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (β s) (β t) ≤ ENNReal.ofReal (|s - t| * g.cV p w))
    (j6 : α 1 = η 1)
    (hdist : g.edist (α 1) (β 1) =
      ENNReal.ofReal (g.cV p u + g.cV p w)) :
    ∀ t ∈ Icc (0 : ℝ) 1, α =ᶠ[𝓝 t] η := by
  have h₁ := g.fb2 p
    hα hβ hα0 hβ0 hαv hβv hu hw dlj c8I hdist
  have h₂ := g.fb2 p
    hη hβ hη0 hβ0 hηv hβv (huv ▸ hu) hw tvZ c8I
    (by simpa only [← j6, ← huv] using hdist)
  have huv' : u = v := by
    have hh := neg_injective (h₁.symm.trans h₂)
    rw [← huv] at hh
    exact (smul_right_injective _ (inv_ne_zero hu.ne')) hh
  apply hα.b4f hη (convex_Icc _ _).isPreconnected
    (by simp : (0 : ℝ) ∈ Icc (0 : ℝ) 1) p
    (by simpa only [hα0] using mem_extChartAt_source p)
    (hα0.trans hη0.symm)
  exact hαv.deriv.trans (huv'.trans hηv.deriv.symm)
omit [T2Space M] in
private theorem ckU (g : PoincareMT.RiemannianMetric n M)
    (p : M) (a : ℝ) (v : Qa ℝ (Fin n)) :
    g.cV p (a • v) = |a| * g.cV p v := by
  simp only [PoincareMT.RiemannianMetric.cV, map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]
theorem tvz
    (g : PoincareMT.RiemannianMetric n M) {γ η : ℝ → M} {q C : ℝ}
    (hq : 1 < q) (hC : 0 < C)
    (hγ : g.og γ (Icc (0 : ℝ) q))
    (hη : g.og η (Icc (0 : ℝ) 1))
    (hstart : γ 0 = η 0) (j6 : γ 1 = η 1)
    (bRT : ∀ t ∈ Icc (0 : ℝ) q,
      g.cV (γ t) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1) = C)
    (gqu : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (η t) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) η t 1) = C)
    (hdist : g.edist (γ 0) (γ q) = ENNReal.ofReal (q * C)) :
    ∀ t ∈ Icc (0 : ℝ) 1, γ =ᶠ[𝓝 t] η := by
  let p := γ 1
  let c := extChartAt (𝓡 n) p
  let u := deriv (fun t => c (γ t)) 1
  let v := deriv (fun t => c (η t)) 1
  have h1q : (1 : ℝ) ∈ Icc (0 : ℝ) q := ⟨zero_le_one, hq.le⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hu : Qm (fun t => c (γ t)) u 1 :=
    (hγ.aQV h1q p (mem_extChartAt_source p)).1
  have hv : Qm (fun t => c (η t)) v 1 :=
    (hη.aQV h1 p (by rw [← j6]; exact mem_extChartAt_source p)).1
  have huC : g.cV p u = C :=
    (eH6 g hγ h1q rfl hu).trans (bRT 1 h1q)
  have hvC : g.cV p v = C :=
    (eH6 g hη h1 j6.symm hv).trans (gqu 1 h1)
  let α := fun t : ℝ => γ ((-1) * t + 1)
  let ξ := fun t : ℝ => η ((-1) * t + 1)
  let β := fun t : ℝ => γ ((q - 1) * t + 1)
  have hrev (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (-1) * t + 1 ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [ht.1, ht.2]
  have hfwd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (q - 1) * t + 1 ∈ Icc (0 : ℝ) q := by
    have hlo := mul_nonneg (sub_pos.mpr hq).le ht.1
    have hhi := mul_le_mul_of_nonneg_left ht.2 (sub_pos.mpr hq).le
    constructor <;> linarith
  have hα : g.og α (Icc (0 : ℝ) 1) := fun t ht =>
    hγ.bip (-1) 1 t ⟨(hrev t ht).1, (hrev t ht).2.trans hq.le⟩
  have hξ : g.og ξ (Icc (0 : ℝ) 1) := fun t ht =>
    hη.bip (-1) 1 t (hrev t ht)
  have hβ : g.og β (Icc (0 : ℝ) 1) := fun t ht =>
    hγ.bip (q - 1) 1 t (hfwd t ht)
  have hdu : Qm (fun t => c (α t)) ((-1 : ℝ) • u) 0 := by
    have hu' : HasDerivAt (fun t => c (γ t)) u ((-1 : ℝ) * 0 + 1) := by simpa using hu
    simpa only [α, Function.comp_def, mul_one, id_eq] using!
      hu'.scomp 0 (((hasDerivAt_id (0 : ℝ)).const_mul (-1)).add_const 1)
  have hdv : Qm (fun t => c (ξ t)) ((-1 : ℝ) • v) 0 := by
    have hv' : HasDerivAt (fun t => c (η t)) v ((-1 : ℝ) * 0 + 1) := by simpa using hv
    simpa only [ξ, Function.comp_def, mul_one, id_eq] using!
      hv'.scomp 0 (((hasDerivAt_id (0 : ℝ)).const_mul (-1)).add_const 1)
  have hdw : Qm (fun t => c (β t)) ((q - 1) • u) 0 := by
    have hu' : HasDerivAt (fun t => c (γ t)) u ((q - 1) * 0 + 1) := by simpa using hu
    simpa only [β, Function.comp_def, mul_one, id_eq] using!
      hu'.scomp 0 (((hasDerivAt_id (0 : ℝ)).const_mul (q - 1)).add_const 1)
  have hnu : g.cV p ((-1 : ℝ) • u) = C := by
    rw [ckU, huC]; norm_num
  have hnv : g.cV p ((-1 : ℝ) • v) = C := by
    rw [ckU, hvC]; norm_num
  have hnw : g.cV p ((q - 1) • u) = (q - 1) * C := by
    rw [ckU, abs_of_pos (sub_pos.mpr hq), huC]
  have tv0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (α s) (α t) ≤ ENNReal.ofReal (|s - t| * C) := by
    intro s hs t ht
    have hh := fDK g hγ bRT
      ⟨(hrev s hs).1, (hrev s hs).2.trans hq.le⟩
      ⟨(hrev t ht).1, (hrev t ht).2.trans hq.le⟩
    have heq : -1 * s + 1 - (-1 * t + 1) = -(s - t) := by ring
    simpa only [α, heq, abs_neg] using hh
  have tv1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (ξ s) (ξ t) ≤ ENNReal.ofReal (|s - t| * C) := by
    intro s hs t ht
    have hh := fDK g hη gqu (hrev s hs) (hrev t ht)
    have heq : -1 * s + 1 - (-1 * t + 1) = -(s - t) := by ring
    simpa only [ξ, heq, abs_neg] using hh
  have tv2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (β s) (β t) ≤ ENNReal.ofReal (|s - t| * ((q - 1) * C)) := by
    intro s hs t ht
    have hh := fDK g hγ bRT (hfwd s hs) (hfwd t ht)
    have heq : (q - 1) * s + 1 - ((q - 1) * t + 1) = (q - 1) * (s - t) := by ring
    simpa only [β, heq, abs_mul, abs_of_pos (sub_pos.mpr hq),
      mul_left_comm, mul_assoc] using hh
  have heq := tvY g p hα hξ hβ
    (by simp [α, p]) (by simp [ξ, p, ← j6]) (by simp [β, p])
    hdu hdv hdw (by simpa only [hnu] using hC)
    (by simpa only [hnw] using mul_pos (sub_pos.mpr hq) hC)
    (hnu.trans hnv.symm)
    (by simpa only [hnu] using tv0)
    (by simpa only [hnv] using tv1)
    (by simpa only [hnw] using tv2)
    (by simpa [α, ξ] using hstart)
    (by
      rw [hnu, hnw]
      simpa only [α, β, mul_one, neg_add_cancel, sub_add_cancel,
        show C + (q - 1) * C = q * C by ring] using hdist)
  have huv : u = v := by
    have hh := ((heq 0 (by simp)).fun_comp c).deriv_eq
    change deriv (fun t => c (α t)) 0 = deriv (fun t => c (ξ t)) 0 at hh
    rw [hdu.deriv, hdv.deriv] at hh
    simpa only [neg_one_smul, neg_inj] using hh
  have hγ' : g.og γ (Icc (0 : ℝ) 1) :=
    fun t ht => hγ t ⟨ht.1, ht.2.trans hq.le⟩
  exact hγ'.b4f hη (convex_Icc _ _).isPreconnected h1 p
    (mem_extChartAt_source p) j6 (hu.deriv.trans (huv.trans hv.deriv.symm))
end Poincare.aCt
end
end
section
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
open aOe ah8
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem kUV
    (g : RiemannianMetric n M) (D : aO g)
    {e : EuclideanSpace ℝ (Fin n) → M} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ U)
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e U)
    (ow : ∀ v ∈ U, g.og (fun s : ℝ => e (s • v)) {s | s • v ∈ U})
    (d7 : ∀ u v : EuclideanSpace ℝ (Fin n),
      g.inner (e 0) (mfderiv (𝓡 n) (𝓡 n) e 0 u)
        (mfderiv (𝓡 n) (𝓡 n) e 0 v) = inner ℝ u v)
    (θ : EuclideanSpace ℝ (Fin n)) {b : ℝ} (hb : 0 < b)
    (hsub : ∀ s ∈ Icc 0 b, s • θ ∈ U) :
    ∃ P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      P 0 = mfderiv (𝓡 n) (𝓡 n) e 0 ∧
      (∀ t ∈ Icc 0 b, (P t).IsInvertible) ∧
      (∀ t ∈ Icc 0 b, ∀ u v, g.inner (e (t • θ)) (P t u) (P t v) = inner ℝ u v) ∧
      (∀ t ∈ Icc 0 b, P t θ = mfderiv (𝓡 n) (𝓡 n) e (t • θ) θ) ∧
      let J : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
        fun t : ℝ => (P t).inverse.comp
        (t • mfderiv (𝓡 n) (𝓡 n) e (t • θ))
      let K : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
        fun t : ℝ => (P t).inverse.comp
        ((g.ckV (e (t • θ)) (P t θ)).comp (P t))
      J 0 = 0 ∧ (∀ t ∈ Icc 0 b, ContDiffAt ℝ ∞ J t) ∧
        ∀ t ∈ Icc 0 b, HasDerivAt (deriv J) (-((K t).comp (J t))) t := by
  let q : ℝ → M := fun t => e (t • θ)
  let I : Set ℝ := {s | s • θ ∈ U}
  have hI : IsOpen I := hU.preimage (by fun_prop)
  have hq : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I := by
    intro t ht
    exact ((he.contMDiffAt (hU.mem_nhds ht)).comp t
      (show ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun s : ℝ => s • θ) t from
        contMDiffAt_iff_contDiffAt.mpr (by fun_prop))).contMDiffWithinAt
  have hg := g.nPH (hU.mem_nhds h0) ow
  obtain ⟨P, hP0, hPi, hP, hpair⟩ := g.obB hb hI hq hsub
    (mfderiv (𝓡 n) (𝓡 n) e 0) (by
      intro u v
      change g.inner (e ((0 : ℝ) • θ)) _ _ = _
      erw [zero_smul]
      exact d7 u v)
  have abx (t : ℝ) (ht : t ∈ I) :
      mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1 = mfderiv (𝓡 n) (𝓡 n) e (t • θ) θ :=
    eHD θ ((he.contMDiffAt (hU.mem_nhds ht)).mdifferentiableAt (by simp))
  have hrad (t : ℝ) (ht : t ∈ Icc 0 b) :
      P t θ = mfderiv (𝓡 n) (𝓡 n) e (t • θ) θ := by
    rw [← abx t (hsub t ht)]
    apply g.jnJ hb hI (hg θ) hq hsub hPi hP θ _ ht
    rw [abx 0 (by simpa [I] using h0)]
    erw [zero_smul]
    exact congrArg (fun A => A θ) hP0
  refine ⟨P, hP0, hPi, hpair, hrad, ?_⟩
  let F : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun t => t • mfderiv (𝓡 n) (𝓡 n) e (t • θ)
  have hF (t : ℝ) (ht : t ∈ I) (u : EuclideanSpace ℝ (Fin n)) :
      ContDiffAt ℝ ∞ (af5 q (q t) (fun s => F s u)) t := by
    simpa only [F, q, af5, smul_apply, map_smul] using!
      nPI hU he θ u ht (mem_extChartAt_source _)
  have hjac (t : ℝ) (ht : t ∈ Icc 0 b) (u : EuclideanSpace ℝ (Fin n)) :
      afs g q (afs g q (fun s => F s u) 1) 1 t =
        -D.curvature (q t) (F t u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) := by
    simpa only [F, q, smul_apply, map_smul] using!
      g.nPJ D hU he hg θ u (hsub t ht)
  refine ⟨?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro u
    simp only [zero_smul, ContinuousLinearMap.comp_apply, zero_apply, map_zero]
  · intro t ht
    apply eJD
    intro u
    exact emX (hq.contMDiffAt (hI.mem_nhds (hsub t ht)))
      (hPi t ht) (fun v => (hP t ht v).1) (hF t (hsub t ht) u)
  · intro t ht
    have h := g.tvi D hb hI hq hsub hPi hP hF hjac ht
    dsimp only at h ⊢
    rw [abx t (hsub t ht), ← hrad t ht] at h
    exact h
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter
open scoped ContDiff Topology Manifold
namespace PoincareMT.abq
open ah8 Poincare.Riemannian.aVo
variable {E : Type*} [Qo E] [Qy ℝ E]
local instance : Qo (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qy ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace
local instance : Qo (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qy ℝ (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace
local instance : Qo (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qy ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace
def fFa (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (T : E → E →L[ℝ] E) (x u v : E) : E →L[ℝ] E :=
  (T x).inverse.comp
    ((fderiv ℝ Γ x (T x u) (T x v) - fderiv ℝ Γ x (T x v) (T x u) +
      (Γ x (T x u)).comp (Γ x (T x v)) -
      (Γ x (T x v)).comp (Γ x (T x u))).comp (T x))
@[simp] theorem kOv
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (T : E → E →L[ℝ] E) (x u v w : E) :
    fFa Γ T x u v w =
      (T x).inverse (aWd Γ x (T x u) (T x v) (T x w)) := by
  rfl
variable [CompleteSpace E]
theorem sYB
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {T : E → E →L[ℝ] E}
    (hΓ : Qg ℝ ∞ Γ) (hT : Qg ℝ ∞ T)
    (hTi : ∀ x, (T x).IsInvertible) :
    Qg ℝ ∞ (fun p : E × E × E =>
      fFa Γ T p.1 p.2.1 p.2.2) := by
  have hInv : Qg ℝ ∞ (fun x => (T x).inverse) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (hTi x).contDiffAt_map_inverse.comp x hT.contDiffAt
  have hTp : Qg ℝ ∞ (fun p : E × E × E => T p.1) := hT.comp contDiff_fst
  have hΓp : Qg ℝ ∞ (fun p : E × E × E => Γ p.1) := hΓ.comp contDiff_fst
  have hDΓ : Qg ℝ ∞ (fun p : E × E × E => fderiv ℝ Γ p.1) :=
    (hΓ.fderiv_right (m := ∞) (by simp)).comp contDiff_fst
  have hu : Qg ℝ ∞ (fun p : E × E × E => T p.1 p.2.1) :=
    hTp.clm_apply (contDiff_fst.comp contDiff_snd)
  have hv : Qg ℝ ∞ (fun p : E × E × E => T p.1 p.2.2) :=
    hTp.clm_apply (contDiff_snd.comp contDiff_snd)
  have hR := ((((hDΓ.clm_apply hu).clm_apply hv).sub
    ((hDΓ.clm_apply hv).clm_apply hu)).add
      ((hΓp.clm_apply hu).clm_comp (hΓp.clm_apply hv))).sub
      ((hΓp.clm_apply hv).clm_comp (hΓp.clm_apply hu))
  exact (hInv.comp contDiff_fst).clm_comp (hR.clm_comp hTp)
variable [FiniteDimensional ℝ E]
theorem nYO
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (hΓ : Qg ℝ ∞ Γ)
    (ow : ∀ x : E, ∀ t : ℝ, Γ (t • x) x x = 0)
    {T : E → E →L[ℝ] E} (hTv : ∀ x v, T x v = field Γ v x)
    (x : E) (t : ℝ) : T (t • x) x = x := by
  by_cases ht : t = 0
  · simp only [ht, zero_smul, hTv, goh hΓ]
  · have h := (hTv (t • x) (t • x)).trans
      (nYP hΓ ow (t • x))
    rw [map_smul] at h
    exact (smul_right_injective E ht) h
theorem sYC
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (hΓ : Qg ℝ ∞ Γ)
    (ow : ∀ x : E, ∀ t : ℝ, Γ (t • x) x x = 0)
    {T : E → E →L[ℝ] E} (hT : Qg ℝ ∞ T)
    (hTi : ∀ x, (T x).IsInvertible)
    (hTv : ∀ x v, T x v = field Γ v x) (x d v : E) :
    eol Γ T x d v =
      ∫ t : ℝ in 0..1, fFa Γ T (t • x) x
        ((T (t • x)).inverse (t • d)) v := by
  rw [kOw hT hTv, nYQ hΓ hT hTi hTv]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [kOv, nYO hΓ ow hTv,
    (hTi (t • x)).self_apply_inverse, hTv]
section Metric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem nYR
    (D : aO g)
    (h0 : ∀ v w : Qa ℝ (Fin n), g.inner 0 v w = inner ℝ v w)
    {T : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)}
    (hTi : ∀ x, (T x).IsInvertible)
    (hTv : ∀ x v, T x v = field (aaZ g.jd) v x)
    (x u v w z : Qa ℝ (Fin n)) :
    inner ℝ (fFa (aaZ g.jd)
      T x u v w) z = bu7 D 0 ![u, v, z, w] x := by
  have hΓ := aOg (g.afL x)
    (g.akx x)
  rw [kOv, ← h0]
  rw [← gof D x, ← hTv, (hTi x).self_apply_inverse]
  rw [← dxM (hΓ.differentiableAt (by simp)),
    fa4 D]
  simp only [bu7, aO.aaC,
    aO.wX, aO.jW,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    hTv]
  rfl
end Metric
end PoincareMT.abq
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter
open scoped ContDiff Topology BigOperators Manifold
namespace PoincareMT.abq
def bB8 (q : ℕ) (A D : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * |A i| * |D (q - i)|
def goq (n l q : ℕ) (A B C D : ℕ → ℝ) : ℝ :=
  n * bB8 q A D + n * (4 + l) * bB8 q B C
theorem eJp (q : ℕ) (A D : ℕ → ℝ) :
    0 ≤ bB8 q A D := by
  unfold bB8
  positivity
theorem sZs (n l q : ℕ) (A B C D : ℕ → ℝ) :
    0 ≤ goq n l q A B C D := by
  unfold goq
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (eJp ..))
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
      (eJp ..))
section Calculus
variable {P : Type*} [Qo P] [Qy ℝ P]
theorem nZc
    {f : P → ℝ} {U : Set P} (hU : IsOpen U) (hf : Qt ℝ ∞ f U)
    {x : P} (hx : x ∈ U) (q : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ u, ‖iteratedFDeriv ℝ q (fun y => fderiv ℝ f y u) x‖ ≤ L * ‖u‖) :
    ‖iteratedFDeriv ℝ (q + 1) f x‖ ≤ L := by
  rw [← norm_iteratedFDeriv_fderiv]
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  apply ContinuousMultilinearMap.opNorm_le_bound hL
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL (Finset.prod_nonneg (by simp)))
  intro u
  have heq := iteratedFDerivWithin_clm_apply_const_apply hU.uniqueDiffOn hd
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl q) hx (u := u) (m := v)
  rw [iteratedFDerivWithin_of_isOpen q hU hx,
    iteratedFDerivWithin_of_isOpen q hU hx] at heq
  rw [← heq]
  calc
    ‖(iteratedFDeriv ℝ q (fun y => fderiv ℝ f y u) x) v‖ ≤
        ‖iteratedFDeriv ℝ q (fun y => fderiv ℝ f y u) x‖ * ∏ i, ‖v i‖ :=
      ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ (L * ‖u‖) * ∏ i, ‖v i‖ :=
      mul_le_mul_of_nonneg_right (h u) (Finset.prod_nonneg (by simp))
    _ = (L * ∏ i, ‖v i‖) * ‖u‖ := by ring
theorem gok
    {f g : P → ℝ} {U : Set P} (hU : IsOpen U) {q : ℕ}
    (hf : Qt ℝ q f U) (hg : Qt ℝ q g U)
    {x : P} (hx : x ∈ U) (A D : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hA : ∀ i ≤ q, ‖iteratedFDeriv ℝ i f x‖ ≤ A i * t)
    (hD : ∀ i ≤ q, ‖iteratedFDeriv ℝ i g x‖ ≤ D i) :
    ‖iteratedFDeriv ℝ q (fun y => f y * g y) x‖ ≤ bB8 q A D * t := by
  have h := norm_iteratedFDerivWithin_mul_le hf hg hU.uniqueDiffOn hx le_rfl
  simp only [iteratedFDerivWithin_of_isOpen _ hU hx] at h
  refine h.trans ?_
  rw [bB8, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hiq : i ≤ q := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hAi : ‖iteratedFDeriv ℝ i f x‖ ≤ |A i| * t :=
    (hA i hiq).trans (mul_le_mul_of_nonneg_right (le_abs_self _) ht)
  have hDi : ‖iteratedFDeriv ℝ (q - i) g x‖ ≤ |D (q - i)| :=
    (hD (q - i) (Nat.sub_le ..)).trans (le_abs_self _)
  calc
    (q.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (q - i) g x‖ ≤
        (q.choose i : ℝ) * (|A i| * t) * |D (q - i)| := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hAi (Nat.cast_nonneg _)
      · exact hDi
      · exact norm_nonneg _
      · positivity
    _ = (q.choose i : ℝ) * |A i| * |D (q - i)| * t := by ring
theorem cyM
    {Q : Type*} [Qo Q] [Qy ℝ Q]
    {ι : Type*} [Fintype ι] {f : ι → P → Q} {q : ℕ} {x : P}
    (hf : ∀ a, Qj ℝ q (f a) x) {L : ℝ}
    (h : ∀ a, ‖iteratedFDeriv ℝ q (f a) x‖ ≤ L) :
    ‖iteratedFDeriv ℝ q (fun y => ∑ a, f a y) x‖ ≤ Fintype.card ι * L := by
  classical
  rw [iteratedFDeriv_fun_sum_apply (fun a _ => hf a)]
  exact (norm_sum_le _ _).trans (by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun a _ => h a))
end Calculus
open ah8 Poincare.Riemannian.aVo
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
def ceS
    (b : Qv (Fin n) ℝ (Qa ℝ (Fin n)))
    (T : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n))
    (a : Fin n) (x u : Qa ℝ (Fin n)) : ℝ :=
  b.repr ((T x).inverse u) a
def dNn
    (b : Qv (Fin n) ℝ (Qa ℝ (Fin n)))
    (Γ : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
    (T : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n))
    (j a : Fin n) (x u : Qa ℝ (Fin n)) : ℝ :=
  b.repr (eol Γ T x u (b j)) a
theorem kOA
    (b : Qv (Fin n) ℝ (Qa ℝ (Fin n)))
    {T : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)}
    (hT : Qg ℝ ∞ T) (hTi : ∀ x, (T x).IsInvertible)
    (a : Fin n) (u : Qa ℝ (Fin n)) :
    Qg ℝ ∞ (fun x => ceS b T a x u) := by
  have hInv : Qg ℝ ∞ (fun x => (T x).inverse) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (hTi x).contDiffAt_map_inverse.comp x hT.contDiffAt
  simpa only [ceS, OrthonormalBasis.repr_apply_apply,
    innerSL_apply_apply, Function.comp_def] using
    (innerSL ℝ (b a)).contDiff.comp (hInv.clm_apply contDiff_const)
theorem sZt
    (b : Qv (Fin n) ℝ (Qa ℝ (Fin n)))
    {Γ : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)}
    (hΓ : Qg ℝ ∞ Γ)
    {T : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)}
    (hT : Qg ℝ ∞ T) (hTi : ∀ x, (T x).IsInvertible)
    (j a : Fin n) (u : Qa ℝ (Fin n)) :
    Qg ℝ ∞ (fun x => dNn b Γ T j a x u) := by
  have h := (nY5 hΓ hT hTi).comp
    (contDiff_id.prodMk ((contDiff_const (c := u)).prodMk (contDiff_const (c := b j))))
  simpa only [dNn, OrthonormalBasis.repr_apply_apply,
    innerSL_apply_apply, Function.comp_def, id_eq] using (innerSL ℝ (b a)).contDiff.comp h
theorem nY7
    (D : aO g)
    (b : Qv (Fin n) ℝ (Qa ℝ (Fin n)))
    {T : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)}
    (hT : Qg ℝ ∞ T) (hTi : ∀ x, (T x).IsInvertible)
    (hTv : ∀ x v, T x v = field (aaZ g.jd) v x)
    (l q : ℕ) (A B C C' : ℕ → ℝ) (x : Qa ℝ (Fin n))
    (hA : ∀ i ≤ q, ∀ a u,
      ‖iteratedFDeriv ℝ i (fun y => ceS b T a y u) x‖ ≤ A i * ‖u‖)
    (hB : ∀ i ≤ q, ∀ j a u, ‖iteratedFDeriv ℝ i
      (fun y => dNn b (aaZ g.jd)
        T j a y u) x‖ ≤ B i * ‖u‖)
    (hC : ∀ i ≤ q, ∀ J : Fin (4 + l) → Fin n,
      ‖iteratedFDeriv ℝ i (bu7 D l (fun j => b (J j))) x‖ ≤ C i)
    (hC' : ∀ i ≤ q, ∀ J : Fin (4 + (l + 1)) → Fin n,
      ‖iteratedFDeriv ℝ i (bu7 D (l + 1) (fun j => b (J j))) x‖ ≤ C' i)
    (J : Fin (4 + l) → Fin n) :
    ‖iteratedFDeriv ℝ (q + 1) (bu7 D l (fun j => b (J j))) x‖ ≤
      goq n l q A B C C' := by
  classical
  let Γ := aaZ g.jd
  have hΓ : Qg ℝ ∞ Γ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    exact aOg (g.afL y)
      (g.akx y)
  have hq : (q : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl q
  let K (s : ℕ) (Q : Fin (4 + s) → Fin n) :=
    bu7 D s (fun j => b (Q j))
  have hK (s : ℕ) (Q : Fin (4 + s) → Fin n) : Qg ℝ q (K s Q) :=
    (hg9 D s _).of_le hq
  have hθ (a u) : Qg ℝ q (fun y => ceS b T a y u) :=
    (kOA b hT hTi a u).of_le hq
  have hω (j a u) : Qg ℝ q (fun y => dNn b Γ T j a y u) :=
    (sZt b hΓ hT hTi j a u).of_le hq
  apply nZc isOpen_univ
    (hg9 D l _).contDiffOn (mem_univ x) q
    (sZs ..)
  intro u
  let f₁ (a : Fin n) (y : Qa ℝ (Fin n)) : ℝ :=
    ceS b T a y u * K (l + 1) (Fin.cons a J) y
  let f₂ (j : Fin (4 + l)) (a : Fin n) (y : Qa ℝ (Fin n)) : ℝ :=
    dNn b Γ T (J j) a y u * K l (Function.update J j a) y
  have hf₁ (a) : Qg ℝ q (f₁ a) := (hθ a u).mul (hK _ _)
  have hf₂ (j a) : Qg ℝ q (f₂ j a) := (hω (J j) a u).mul (hK _ _)
  have h₁ (a) : ‖iteratedFDeriv ℝ q (f₁ a) x‖ ≤ bB8 q A C' * ‖u‖ :=
    gok isOpen_univ (hθ a u).contDiffOn
      (hK _ _).contDiffOn (mem_univ x) A C' (norm_nonneg _)
      (fun i hi => hA i hi a u) (fun i hi => hC' i hi _)
  have h₂ (j a) : ‖iteratedFDeriv ℝ q (f₂ j a) x‖ ≤ bB8 q B C * ‖u‖ :=
    gok isOpen_univ (hω (J j) a u).contDiffOn
      (hK _ _).contDiffOn (mem_univ x) B C (norm_nonneg _)
      (fun i hi => hB i hi (J j) a u) (fun i hi => hC i hi _)
  have hs₁ : Qj ℝ q (fun y => ∑ a, f₁ a y) x :=
    ContDiffAt.sum (fun a _ => (hf₁ a).contDiffAt)
  have hs₂ (j) : Qj ℝ q (fun y => ∑ a, f₂ j a y) x :=
    ContDiffAt.sum (fun a _ => (hf₂ j a).contDiffAt)
  have hsum₁ := cyM (fun a => (hf₁ a).contDiffAt) h₁
  have hsum₂ (j) := cyM (fun a => (hf₂ j a).contDiffAt) (h₂ j)
  have kOE := cyM hs₂ hsum₂
  have heq : (fun y => fderiv ℝ (K l J) y u) =
      (fun y => (∑ a, f₁ a y) + ∑ j, ∑ a, f₂ j a y) := by
    funext y
    rw [sZr D b hTi hTv]
    refine congrArg₂ (· + ·) ?_ ?_
    · rfl
    · apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro a _
      dsimp only [f₂, K, dNn]
      rw [kOw hT hTv]
      congr 2
      funext i
      by_cases hi : i = j <;> simp [hi]
  change ‖iteratedFDeriv ℝ q (fun y => fderiv ℝ (K l J) y u) x‖ ≤ _
  rw [heq, fun_iteratedFDeriv_add_apply hs₁ (ContDiffAt.sum (fun j _ => hs₂ j))]
  refine (norm_add_le _ _).trans ((add_le_add hsum₁ kOE).trans_eq ?_)
  simp only [Fintype.card_fin, goq]
  push_cast
  ring
end PoincareMT.abq
end
end
section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.abq
variable {E : Type*} [Qo E] [InnerProductSpace ℝ E] [CompleteSpace E]
theorem fE8
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} (hB : Qg ℝ ∞ B)
    (hinv : ∀ y, (B y).IsInvertible)
    (hsymm : ∀ x v w, B x v w = B x w v)
    (afr : ∀ x w, B x x w = inner ℝ x w) (x : E) (t : ℝ) :
    aaZ B (t • x) x x = 0 := by
  have hd (y d w : E) : fderiv ℝ B y d y w + B y d w = inner ℝ d w := by
    have h := (((hB.differentiable (by simp)).differentiableAt.hasFDerivAt.clm_apply
      (hasFDerivAt_id y)).clm_apply (hasFDerivAt_const w y)).fderiv
    have heq : (fun z => B z z w) = (innerSL ℝ).flip w := funext fun z => afr z w
    simp only [id_eq] at h
    rw [heq, ContinuousLinearMap.fderiv] at h
    have hh := congrArg (fun L => L d) h
    simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_zero, zero_add,
      innerSL_apply_apply, add_comm] using hh.symm
  have hd_symm (y d v w : E) : fderiv ℝ B y d v w = fderiv ℝ B y d w v := by
    have happ (v w : E) : fderiv ℝ (fun z => B z v w) y d = fderiv ℝ B y d v w := by
      have h := (((hB.differentiable (by simp)).differentiableAt.hasFDerivAt.clm_apply
        (hasFDerivAt_const v y)).clm_apply (hasFDerivAt_const w y)).fderiv
      simpa only [ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.flip_apply] using congrArg (fun L => L d) h
    rw [← happ v w, ← happ w v]
    exact congrArg (fun L => L d) (congrArg (fun f => fderiv ℝ f y)
      (funext fun z => hsymm z v w))
  have hdiag (y : E) : aaZ B y y y = 0 := by
    have h1 (w : E) : fderiv ℝ B y y y w = 0 := by
      have h := hd y y w
      rw [afr] at h
      linarith
    have h2 (w : E) : fderiv ℝ B y w y y = 0 := by
      have h := hd y w y
      rw [hsymm y w y, afr, real_inner_comm y w] at h
      linarith
    change (B y).inverse (asL (fderiv ℝ B y) y y) = 0
    have hk : asL (fderiv ℝ B y) y y = 0 := by
      ext w
      simp only [asL, smul_apply, add_apply, sub_apply,
        ContinuousLinearMap.flip_apply, smul_eq_mul, zero_apply]
      rw [hd_symm y y w y, h1, h2]
      ring
    rw [hk, map_zero]
  have hc : Ql (fun s : ℝ => aaZ B (s • x) x x) := by
    have hΓ : Ql (aaZ B) := continuous_iff_continuousAt.mpr
      (fun y => (aOg hB.contDiffAt (hinv y)).continuousAt)
    exact ((hΓ.comp (continuous_id.smul continuous_const)).clm_apply
      continuous_const).clm_apply continuous_const
  have heq : (fun s : ℝ => aaZ B (s • x) x x) = fun _ => 0 := by
    apply Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hc continuous_const
    intro s hs
    have hs0 : s ≠ 0 := hs
    have h := hdiag (s • x)
    simp only [map_smul, smul_apply] at h
    exact (smul_eq_zero.mp (smul_eq_zero.mp h |>.resolve_left hs0)).resolve_left hs0
  exact congrFun heq t
end PoincareMT.abq
end
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.atf
theorem n1u {n : ℕ} (hn : 2 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    let B₀ : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
    ∃ δ : ℝ, 0 < δ ∧ ∀ R a b K : ℝ,
      0 < R → R ≤ 1 → 0 < a → 0 ≤ b → 0 ≤ K →
      ∃ L : ℝ, 0 < L ∧
      ∀ (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))) (D : aO g),
        (∀ x ∈ Metric.ball 0 R, ∀ v : EuclideanSpace ℝ (Fin n),
          a * ‖v‖ ^ 2 ≤ g.jd x v v ∧
            g.jd x v v ≤ b * ‖v‖ ^ 2) →
        (∀ x ∈ Metric.ball 0 R, D.iQ x ≤ K) →
        (∀ x ∈ Metric.ball 0 R, ∀ i : Fin n,
          D.laplacian (fun y : EuclideanSpace ℝ (Fin n) => y i) x = 0) →
        (∀ x ∈ Metric.ball 0 R, ‖g.jd x - B₀‖ < δ) →
        (∀ x ∈ Metric.ball 0 R,
          ‖g.a7y x -
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ < ε) ∧
        (∀ x ∈ Metric.ball 0 (R / 8),
          ‖fderiv ℝ g.a7y x‖ ≤ L) ∧
        (∀ x ∈ Metric.ball 0 (R / 8), ∀ y ∈ Metric.ball 0 (R / 8),
          ‖g.a7y x - g.a7y y‖ ≤
            L * ‖x - y‖) := by
  obtain ⟨δ₀, hδ₀, cQ⟩ := nZ5 (n := n) hε
  obtain ⟨δ₁, C, hδ₁, hC, hchain⟩ := s31 (n := n)
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun R a b K hR hR1 ha hb hK => ?_⟩
  obtain ⟨B, hB, d7⟩ :=
    n1q hn hR hR1 ha hb hK
  refine ⟨C * B, mul_pos hC hB,
    fun g D hell kq ai3 iJ => ?_⟩
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R / 8) ⊆ Metric.ball 0 R :=
    Metric.ball_subset_ball (by linarith)
  have hder : ∀ x ∈ Metric.ball 0 (R / 8),
      ‖fderiv ℝ g.a7y x‖ ≤ C * B := by
    intro x hx
    exact (hchain g x ((iJ x (hsub hx)).trans_le (min_le_right _ _))).trans
      (mul_le_mul_of_nonneg_left (d7 g D hell kq ai3 x hx) hC.le)
  refine ⟨fun x hx => cQ g x ((iJ x hx).trans_le (min_le_left _ _)), hder, ?_⟩
  intro x hx y hy
  exact (convex_ball (0 : EuclideanSpace ℝ (Fin n)) (R / 8)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => g.hlE.differentiable (by simp) z)
    hder hy hx
end PoincareMT.atf
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
omit [T2Space M] in
private theorem norm_smul (g : RiemannianMetric n M) (p : M)
    (v : Qa ℝ (Fin n)) (c : ℝ) :
    g.cV p (c • v) = |c| * g.cV p v := by
  simp only [cV, map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
omit [T2Space M] in
private theorem tpa {g : RiemannianMetric n M} {γ : ℝ → M}
    {S : Set ℝ} (hγ : g.og γ S) {t : ℝ} (ht : t ∈ S)
    {v : Qa ℝ (Fin n)}
    (hv : Qm (fun u => extChartAt (𝓡 n) (γ t) (γ u)) v t) :
    g.cV (γ t) v =
      g.cV (γ t) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1) := by
  have hc := (contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞)
    (mem_chart_source _ (γ t))).mdifferentiableAt (by simp)
  have heq := congrArg (fun L => L 1)
    (mfderiv_comp t hc ((hγ.contMDiffAt ht).mdifferentiableAt one_ne_zero))
  rw [mfderiv_eq_fderiv] at heq
  change deriv (fun u => extChartAt (𝓡 n) (γ t) (γ u)) t = _ at heq
  rw [hv.deriv] at heq
  change v = (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) (γ t)) (γ t))
    (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1) at heq
  have lC := congrArg (fun L => L (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1))
    (mfderiv_extChartAt_self (I := 𝓡 n) (x := γ t))
  exact congrArg (g.cV (γ t)) (heq.trans lC)
omit [T2Space M] in
private theorem n9v {g : RiemannianMetric n M} {γ : ℝ → M}
    {a b : ℝ} (hγ : g.og γ (Ioo a b))
    (h0 : (0 : ℝ) ∈ Ioo a b) {p : M} (hp : γ 0 = p)
    {v : Qa ℝ (Fin n)}
    (hv : Qm (fun t => extChartAt (𝓡 n) p (γ t)) v 0) :
    (∀ t ∈ Ioo a b,
      g.cV (γ t) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1) =
        g.cV p v) ∧
    (∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b,
      g.edist (γ s) (γ t) ≤ ENNReal.ofReal (|s - t| * g.cV p v)) := by
  obtain ⟨C, hC⟩ := hγ.bxo (h0.1.trans h0.2)
  have hCv : g.cV p v = (C : ℝ) := by
    have hh := (hγ.bVJ h0 hp hv).symm.trans (hC 0 h0)
    simpa only [bHH, cV] using hh
  refine ⟨fun t ht => (hC t ht).trans hCv.symm, ?_⟩
  intro s hs t ht
  have hh := hγ.glJ hC hs ht
  rw [hCv, ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_coe_nnreal,
    mul_comm]
  simpa only [edist_dist, Real.dist_eq] using hh
theorem cro
    (g : RiemannianMetric n M) (p q : M) {R : ℝ} (hR : 0 < R)
    (hcompact : Qp (closure (g.ball p R)))
    (hq : q ∈ g.ball p R) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → M,
      g.og γ (Ioo (-ε) (1 + ε)) ∧
      γ 0 = p ∧ γ 1 = q ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist p q := by
  classical
  let : Jc M := ChartedSpace.locallyCompactSpace
    (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qx (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  rcases eq_or_ne p q with rfl | hpq
  · exact g.toV p
  have hd : 0 < g.edist p q := edist_pos.mpr hpq
  have hfinite : g.edist p q ≠ ⊤ := ne_top_of_lt (hq.trans_le le_top)
  let D := (g.edist p q).toReal
  have hD : 0 < D := ENNReal.toReal_pos (ne_of_gt hd) hfinite
  have gqc : g.edist p q = ENNReal.ofReal D := (ENNReal.ofReal_toReal hfinite).symm
  have hDR : D < R := ENNReal.toReal_lt_of_lt_ofReal hq
  obtain ⟨v, η, ha, haD, hη, hη0, hηv, hadd⟩ :=
    g.n9m p q hR hcompact hq hd
  let a := g.cV p v
  let w := (D / a) • v
  have hw : g.cV p w = D := by
    rw [norm_smul, abs_of_pos (div_pos hD ha)]
    exact div_mul_cancel₀ D ha.ne'
  have hwR : Real.sqrt (g.c7 (extChartAt (𝓡 n) p).symm
      (extChartAt (𝓡 n) p p) w w) < R := by
    rw [bHH]
    change g.cV p w < R
    rwa [hw]
  obtain ⟨ε, hε, γ, hγ, hγ0, hγv, _⟩ :=
    g.hg6 p hR hcompact w hwR
  have hI : Icc (0 : ℝ) 1 ⊆ Ioo (-ε) (1 + ε) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨oM, hbound⟩ := n9v hγ (hI (by simp)) hγ0 hγv
  rw [hw] at oM hbound
  have j4 := fun s hs t ht => hbound s (hI hs) t (hI ht)
  let t₀ := a / D
  have ht₀ : t₀ ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos ha hD, ((div_lt_one hD).mpr haD).le⟩
  have jg : g.og (fun u => γ (t₀ * u)) (Icc (0 : ℝ) 1) := by
    intro u hu
    exact hγ.comp_mul t₀ u (hI ⟨mul_nonneg ht₀.1.le hu.1,
      mul_le_one₀ ht₀.2 hu.1 hu.2⟩)
  have gqd : Qm (fun u => extChartAt (𝓡 n) p (γ (t₀ * u))) v 0 := by
    have hv0 : Qm (fun t => extChartAt (𝓡 n) p (γ t)) w (t₀ * 0) := by
      simpa only [mul_zero] using hγv
    have hh := hv0.scomp 0 ((hasDerivAt_id (0 : ℝ)).const_mul t₀)
    have hvw : t₀ • w = v := by
      dsimp [t₀, w]
      rw [smul_smul, show a / D * (D / a) = 1 by
        field_simp [show a ≠ 0 from ha.ne', hD.ne'],
        one_smul]
    simpa only [Function.comp_def, mul_one, hvw] using hh
  have hηI : g.og η (Icc (0 : ℝ) 1) := by
    intro u hu
    exact hη u ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have yA : γ t₀ = η 1 := by
    simpa only [mul_one] using eKp jg hηI
      (by simpa only [mul_zero] using hγ0) hη0 gqd hηv
  have oC : g.edist (γ t₀) q = ENNReal.ofReal ((1 - t₀) * D) := by
    apply (ENNReal.add_right_inj (a := ENNReal.ofReal a) ENNReal.ofReal_ne_top).mp
    rw [yA, ← hadd, gqc,
      ← ENNReal.ofReal_add ha.le (mul_nonneg (sub_nonneg.mpr ht₀.2) hD.le)]
    congr 1
    dsimp [t₀]
    field_simp
    ring
  have hstep : ∀ t ∈ Ioo (0 : ℝ) 1,
      (∀ s ∈ Icc (0 : ℝ) t,
        g.edist p (γ s) = ENNReal.ofReal (s * D) ∧
        g.edist (γ s) q = ENNReal.ofReal ((1 - s) * D)) →
      ∃ u ∈ Ioc t 1, g.edist (γ u) q = ENNReal.ofReal ((1 - u) * D) := by
    intro t ht hprefix
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨hpt, htq⟩ := hprefix t ⟨ht.1.le, le_rfl⟩
    have n9w : g.edist p (γ t) + g.edist (γ t) q = g.edist p q := by
      rw [hpt, htq, gqc, ← ENNReal.ofReal_add (mul_nonneg ht.1.le hD.le)
        (mul_nonneg (sub_nonneg.mpr ht.2.le) hD.le)]
      congr 1
      ring
    obtain ⟨r, hr, hrc, hqr⟩ :=
      g.tpb p (γ t) q hcompact hq n9w
    obtain ⟨vb, β, hb, cY6, hβ, hβ0, hβv, kTL⟩ :=
      g.n9m (γ t) q hr hrc hqr
        (by rw [htq]; exact ENNReal.ofReal_pos.mpr (mul_pos (sub_pos.mpr ht.2) hD))
    let b := g.cV (γ t) vb
    have tpc : b < (1 - t) * D := by
      simpa only [htq, ENNReal.toReal_ofReal
        (mul_nonneg (sub_nonneg.mpr ht.2.le) hD.le)] using cY6
    have hβI : g.og β (Icc (0 : ℝ) 1) := by
      intro u hu
      exact hβ u ⟨by linarith [hu.1], by linarith [hu.2]⟩
    obtain ⟨_, tpd⟩ := n9v hβ (by norm_num) hβ0 hβv
    have c8I := fun s (hs : s ∈ Icc (0 : ℝ) 1) u (hu : u ∈ Icc (0 : ℝ) 1) =>
      tpd s ⟨by linarith [hs.1], by linarith [hs.2]⟩
        u ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have tpe : g.edist (β 1) q ≠ ⊤ := by
      apply ne_top_of_le_ne_top (ne_top_of_lt (hqr.trans_le le_top))
      rw [kTL]
      exact le_add_left le_rfl
    have tpf : g.edist p (β 1) = ENNReal.ofReal (t * D + b) := by
      apply le_antisymm
      · have hh := edist_triangle p (γ t) (β 1)
        change g.edist p (β 1) ≤ g.edist p (γ t) + g.edist (γ t) (β 1) at hh
        have tpg : g.edist (γ t) (β 1) ≤ ENNReal.ofReal b := by
          simpa only [hβ0, zero_sub, abs_neg, abs_one, one_mul] using
            c8I 0 (by simp) 1 (by simp)
        exact (hh.trans (add_le_add hpt.le tpg)).trans_eq
          (ENNReal.ofReal_add (mul_nonneg ht.1.le hD.le) hb.le).symm
      · apply ENNReal.le_of_add_le_add_right tpe
        rw [ENNReal.ofReal_add (mul_nonneg ht.1.le hD.le) hb.le,
          add_assoc, ← kTL, ← hpt, n9w]
        exact edist_triangle p (β 1) q
    let wt := deriv (fun s => extChartAt (𝓡 n) (γ t) (γ s)) t
    have hwt := (hγ.aQV (hI htI) (γ t) (mem_extChartAt_source _)).1
    have tph : g.cV (γ t) wt = D :=
      (tpa hγ (hI htI) hwt).trans (oM t (hI htI))
    let α := fun s => γ (-t * s + t)
    have kTM (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : -t * s + t ∈ Icc (0 : ℝ) 1 := by
      constructor <;> nlinarith [ht.1, ht.2, hs.1, hs.2]
    have hα : g.og α (Icc (0 : ℝ) 1) := by
      intro s hs
      exact hγ.bip (-t) t s (hI (kTM s hs))
    have hα0 : α 0 = γ t := by simp [α]
    have hα1 : α 1 = p := by simp [α, hγ0]
    have hαv : Qm (fun s => extChartAt (𝓡 n) (γ t) (α s)) ((-t) • wt) 0 := by
      have hh : Qm (fun s => extChartAt (𝓡 n) (γ t) (γ s)) wt (-t * 0 + t) := by
        simpa only [mul_zero, zero_add] using hwt
      simpa! only [Function.comp_def, id_eq, mul_one, α] using
        hh.scomp 0 (((hasDerivAt_id (0 : ℝ)).const_mul (-t)).add_const t)
    have bBT : g.cV (γ t) ((-t) • wt) = t * D := by
      rw [norm_smul, abs_neg, abs_of_pos ht.1, tph]
    have dlj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
        g.edist (α s) (α u) ≤ ENNReal.ofReal (|s - u| * g.cV (γ t) ((-t) • wt)) := by
      intro s hs u hu
      have hh := j4 (-t * s + t) (kTM s hs) (-t * u + t) (kTM u hu)
      rw [show (-t * s + t) - (-t * u + t) = -t * (s - u) by ring,
        abs_mul, abs_neg, abs_of_pos ht.1] at hh
      simpa only [α, bBT, mul_assoc, mul_comm, mul_left_comm] using hh
    have hdir := g.fb2 (γ t)
      hα hβI hα0 hβ0 hαv hβv (by rw [bBT]; exact mul_pos ht.1 hD) hb
      dlj c8I (by rw [hα1, bBT]; exact tpf)
    have hvb : vb = (b / D) • wt := by
      rw [bBT, smul_smul, ← neg_smul] at hdir
      have hscalar : -((t * D)⁻¹ * -t) = D⁻¹ := by field_simp [ht.1.ne', hD.ne']
      rw [hscalar] at hdir
      change b⁻¹ • vb = D⁻¹ • wt at hdir
      have hh := congrArg (fun z => b • z) hdir
      simpa only [smul_smul, mul_inv_cancel₀ (show b ≠ 0 from hb.ne'), one_smul,
        ← div_eq_mul_inv] using hh
    let k := b / D
    have hk : 0 < k := div_pos hb hD
    have htk : t + k < 1 := by
      have hh : k < 1 - t := (div_lt_iff₀ hD).mpr tpc
      linarith
    have hfwd : g.og (fun s => γ (k * s + t)) (Icc (0 : ℝ) 1) := by
      intro s hs
      exact hγ.bip k t s (hI ⟨by nlinarith [ht.1, hs.1],
        by nlinarith [hs.2]⟩)
    have tpi : Qm (fun s => extChartAt (𝓡 n) (γ t) (γ (k * s + t))) vb 0 := by
      have hh : Qm (fun s => extChartAt (𝓡 n) (γ t) (γ s)) wt (k * 0 + t) := by
        simpa only [mul_zero, zero_add] using hwt
      simpa! only [Function.comp_def, id_eq, mul_one, k, ← hvb] using
        hh.scomp 0 (((hasDerivAt_id (0 : ℝ)).const_mul k).add_const t)
    have tpj : γ (t + k) = β 1 := by
      simpa only [mul_one, add_comm] using eKp
        hfwd hβI (by simp) hβ0 tpi hβv
    refine ⟨t + k, ⟨by linarith, htk.le⟩, ?_⟩
    apply (ENNReal.add_right_inj (a := ENNReal.ofReal b) ENNReal.ofReal_ne_top).mp
    rw [tpj, ← kTL, htq, ← ENNReal.ofReal_add hb.le
      (mul_nonneg (sub_nonneg.mpr htk.le) hD.le)]
    congr 1
    dsimp [k]
    field_simp
    ring
  obtain ⟨hγ1, hmin⟩ := PoincareMT.tpk hD.le hγ0 gqc
    j4 ht₀ oC hstep
  refine ⟨ε, hε, γ, hγ, hγ0, hγ1, ?_⟩
  intro s hs t ht
  rw [gqc, ← ENNReal.ofReal_mul (abs_nonneg _)]
  exact hmin s hs t ht
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [PreconnectedSpace M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem sB4
    (g : RiemannianMetric n M) (p : M)
    {f : M → ℝ} (hf : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (aoS : f =ᶠ[𝓝 p] (fun y => (g.edist y p).toReal ^ 2))
    {Y : (y : M) → Qc (𝓡 n) y}
    (hY : Qq (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Y))
    (aaL : ∀ᶠ y in 𝓝 p, Y y = (1 / 2 : ℝ) • g.gradient f y)
    {Φ : ℝ → M → M} (hzero : ∀ x, Φ 0 x = x)
    (amZ : ∀ x, IsMIntegralCurve (I := 𝓡 n) (fun t => Φ t x) Y)
    (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hs : Qq (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (Function.uncurry Φ))
    (aao : ∀ x, x ≠ p → ∀ r : ℝ, 0 < r →
      ∃ t : ℝ, (g.edist p (Φ t x)).toReal = r) :
    ∃ d : Qu (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞,
      d 0 = p := by
  let := g.toMetricSpace
  obtain ⟨e, r, hr, he0, hsource, he, hei, sB5⟩ :=
    g.sB6 p hf aoS aaL
  have hlocal := Poincare.Manifold.sow hY hzero amZ
    (he.mono hsource) sB5
  have h0 : (0 : Qa ℝ (Fin n)) ∈ e.source :=
    hsource (Metric.mem_ball_self hr)
  have hU : e '' Metric.ball 0 r ∈ 𝓝 p := by
    simpa only [he0] using e.image_mem_nhds h0 (Metric.ball_mem_nhds _ hr)
  obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp hU
  have bbG (x : M) : ∃ t : ℝ, Φ t x ∈ e '' Metric.ball 0 r := by
    by_cases hxp : x = p
    · refine ⟨0, ?_⟩
      rw [hzero, hxp]
      exact ⟨0, Metric.mem_ball_self hr, he0⟩
    · obtain ⟨t, ht⟩ := aao x hxp (a / 2) (half_pos ha)
      refine ⟨t, hball ?_⟩
      change dist (Φ t x) p < a
      rw [dist_comm, g.toMetricSpace_dist, ht]
      exact half_lt_self ha
  obtain ⟨d, hd⟩ := Poincare.Manifold.soj
    Φ hs hzero hadd e he hei hr hsource hlocal bbG
  exact ⟨d, (hd 0 (Metric.mem_ball_self hr)).trans he0⟩
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT.aO.Dirichlet.Boundary
open Poincare.Analysis.Sobolev
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M]
  [Qk M] [Qs M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {Ω : Set M}
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem tnP (D : aO g)
    (S : Poincare.Manifold.auB n Ω) (x : closure Ω) :
    ∃ (e : Qf E M) (χ : M → ℝ) (V : Set E),
      (x : M) ∈ e.target ∧ e.symm x ∈ V ∧ IsOpen V ∧
      Qp (closure V) ∧ closure V ⊆ e.source ∧
      Qh (𝓡 n) (𝓡 n) ∞ e e.source ∧
      Qh (𝓡 n) (𝓡 n) ∞ e.symm e.target ∧
      Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ ∧ Qi χ ∧
      tsupport χ ⊆ e.target ∧ (∀ z ∈ V, χ (e z) = 1) ∧
      (∀ z ∈ e.source, e z ∈ Ω ↔ 0 < z 0) ∧
      ∀ (k : ℕ) (t : ℝ), 0 < t → ∀ f : Lp ℝ 2 (g.e6.restrict Ω),
        ∃ F : E → ℝ,
          Ql F ∧ Qt ℝ ∞ F (V ∩ {z : E | 0 < z 0}) ∧
          (azX e (fun y => χ y * toL2 D Ω
            (crS D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
              S.isOpen S.isCompact_closure k t f) y)
            =ᵐ[volume.restrict (V ∩ {z : E | 0 < z 0})] F) ∧
          ∀ z : E, z 0 ≤ 0 → F z = 0 := by
  obtain ⟨e, χ, W, hx, hxW, hW, hWc, hWs, he, hei, hχ, hc, hs, hone, hflat, hreg⟩ :=
    tnQ D S x
  obtain ⟨V, hV, hxV, hVW, hVc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := e.symm x)) hW (singleton_subset_iff.mpr hxW)
  obtain ⟨ψ, hψ, hψc, _, bbH, hψs⟩ :=
    aOi.apg.bzR hVc hW hVW
  have hVW' : V ⊆ W := subset_closure.trans hVW
  refine ⟨e, χ, V, hx, hxV (mem_singleton _), hV, hVc,
    hVW.trans (subset_closure.trans hWs), he, hei, hχ, hc, hs,
    fun z hz => hone z (hVW' hz), hflat, ?_⟩
  intro k t ht f
  let hn := Nat.pos_of_ne_zero (NeZero.ne n)
  let u := crS D Ω hn S.isOpen S.isCompact_closure k t f
  let U := azX e (fun y => χ y * toL2 D Ω u y)
  let H : Set E := {z | 0 < z 0}
  have hH : IsOpen H := aPG.ayw
  have hVH : IsOpen (V ∩ H) := hV.inter hH
  have hu0 : Weak.aLR 2 U H := fGM e he hei χ hχ hc hs hflat u
  have hw0 := aPG.fGP hH hu0 hψ hψc
  have hwk := b9A.cfe (n + 1)
    hH hW (hreg (n + 1) k t ht f) hψ hψc hψs
  obtain ⟨F, hF, hUF, hzero⟩ := dyO.jna
    hψc.mul_right hw0 hwk
  have n9c : U =ᵐ[volume.restrict (V ∩ H)] F := by
    filter_upwards [ae_restrict_of_ae hUF, ae_restrict_mem hVH.measurableSet] with z hz hzV
    change H.indicator (ψ * U) z = F z at hz
    simpa only [indicator_of_mem hzV.2, Pi.mul_apply, bbH z (subset_closure hzV.1), one_mul] using hz
  have huV (r : ℕ) : Euclidean.ac4 r 2 U (V ∩ H) :=
    (hreg r k t ht f).mono_set (by norm_num) hVH (inter_subset_inter_left _ hVW')
  obtain ⟨G, hG, hUG⟩ := g9h.tnR hVH huV
  have hFG : EqOn F G (V ∩ H) :=
    Measure.eqOn_open_of_ae_eq (n9c.symm.trans hUG) hVH hF.continuousOn hG.continuousOn
  exact ⟨F, hF, hG.congr hFG, n9c, hzero⟩
end PoincareMT.aO.Dirichlet.Boundary
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set MeasureTheory Metric Filter
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem sG8
    {n : ℕ} {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (f : aW → M)
    {K : ℝ} (hK : 0 ≤ K) (ell : ℝ → ℝ) (hell : Ql ell)
    (ceA : ∀ t, 0 ≤ ell t)
    (hbound : ∀ r ∈ Ioc (1 / 2 : ℝ) 1, ∀ t ∈ Ioo (-Real.pi) Real.pi,
      r * abV g f (r • Proofs.lT.lO t) ≤ K * ell t) :
    (∫ z in (closedBall (0 : aW) (1 / 2 : ℝ))ᶜ ∩ n7,
      abV g f z) ≤ K * ∫ t in Ioo (-Real.pi) Real.pi, ell t := by
  classical
  let A := (closedBall (0 : aW) (1 / 2 : ℝ))ᶜ
  let S := Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi
  let Q := Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi
  have hA : Jb A := measurableSet_closedBall.compl
  have hS : Jb S := measurableSet_Ioc.prod measurableSet_Ioo
  have hSQ : S ⊆ Q := prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self
  have hright : IntegrableOn (fun p : ℝ × ℝ => K * ell p.2) S volume :=
    ((continuous_const.mul (hell.comp continuous_snd)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hSQ
  have hnonneg : ∀ᵐ p ∂volume.restrict S,
      0 ≤ p.1 * A.indicator (abV g f) (p.1 • Proofs.lT.lO p.2) := by
    filter_upwards [ae_restrict_mem hS] with p hp
    exact mul_nonneg hp.1.1.le (indicator_nonneg (fun z _ => ckn g f z) _)
  have hle : ∀ᵐ p ∂volume.restrict S,
      p.1 * A.indicator (abV g f) (p.1 • Proofs.lT.lO p.2) ≤ K * ell p.2 := by
    filter_upwards [ae_restrict_mem hS] with p hp
    have hnorm : ‖p.1 • Proofs.lT.lO p.2‖ = p.1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp.1.1, Proofs.lT.amC, mul_one]
    by_cases hmem : p.1 • Proofs.lT.lO p.2 ∈ A
    · rw [indicator_of_mem hmem]
      have hr : (1 / 2 : ℝ) < p.1 := by
        simpa only [A, mem_compl_iff, mem_closedBall, dist_zero_right, hnorm, not_le] using hmem
      exact hbound p.1 ⟨hr, hp.1.2⟩ p.2 hp.2
    · rw [indicator_of_notMem hmem, mul_zero]
      exact mul_nonneg hK (ceA p.2)
  have hid : (∫ z in A ∩ n7, abV g f z) =
      ∫ z in n7, A.indicator (abV g f) z := by
    rw [integral_indicator hA, Measure.restrict_restrict hA]
  rw [hid, Proofs.lT.e9F]
  calc
    _ ≤ ∫ p in S, K * ell p.2 := integral_mono_of_nonneg hnonneg hright hle
    _ = K * ∫ t in Ioo (-Real.pi) Real.pi, ell t := by
      change (∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi,
        (fun _ : ℝ => K) p.1 * ell p.2 ∂volume.prod volume) = _
      rw [setIntegral_prod_mul (fun _ : ℝ => K) ell (Ioc (0 : ℝ) 1) (Ioo (-Real.pi) Real.pi)]
      simp
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem sHa
    {M : Type u} [Qb M] [T2Space M] [SecondCountableTopology M]
    [Qd lQ M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) {F : aW → M} (hF : Ql F)
    {r₀ r : ℝ} (hr : r₀ < r)
    (l7 : ∀ z : aW, r₀ < ‖z‖ → Qr (𝓡 2) (𝓡 3) 1 F z) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ n7 ∩ {z | r ≤ ‖z‖},
      ∀ y ∈ n7 ∩ {z | r ≤ ‖z‖},
        g.edist (F x) (F y) ≤ ENNReal.ofReal L * ENNReal.ofReal ‖x - y‖ := by
  let : Jc M := ChartedSpace.locallyCompactSpace lQ M
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 3) M
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨G, hG, hEq⟩ := q6.nRU (F := lQ)
    (⟨F, hF⟩ : C(aW, M)) (isCompact_closedBall (0 : aW) r₀)
    (isOpen_ball (x := (0 : aW)) (ε := r))
    (closedBall_subset_ball hr)
    (fun z hz => l7 z (by
      simpa only [mem_closedBall, dist_zero_right, not_le] using hz))
  obtain ⟨L, hL, zO⟩ := Proofs.lT.jgw g hG
  refine ⟨L, hL, ?_⟩
  intro x hx y hy
  have hx' : x ∈ (ball (0 : aW) r)ᶜ := by
    simpa only [mem_compl_iff, mem_ball, dist_zero_right, not_lt, mem_ofPred_eq] using hx.2
  have hy' : y ∈ (ball (0 : aW) r)ᶜ := by
    simpa only [mem_compl_iff, mem_ball, dist_zero_right, not_lt, mem_ofPred_eq] using hy.2
  simpa only [hEq hx', hEq hy', ContinuousMap.coe_mk] using zO ⟨x, hx.1⟩ ⟨y, hy.1⟩
end PoincareMT
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
theorem kKh
    {n : ℕ} {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) {f : ℝ → M} (hf : Qq 𝓘(ℝ, ℝ) (𝓡 n) 1 f)
    {L : ℝ} (hL : 0 ≤ L) (hbound : ∀ t, g.cV (f t) (jV f t) ≤ L)
    (s t : ℝ) : g.edist (f s) (f t) ≤ ENNReal.ofReal L * ENNReal.ofReal |s - t| := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have aj4 (a b : ℝ) (hab : a ≤ b) :
      g.edist (f a) (f b) ≤ ENNReal.ofReal L * ENNReal.ofReal |a - b| := by
    have hi := intervalIntegral.integral_mono (μ := volume) hab
      ((M04.bR2 g hf).intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b) hbound
    have hi' : (∫ t in a..b, M04.aPt g f t) ≤ (b - a) * L := by
      simpa only [intervalIntegral.integral_const, smul_eq_mul] using hi
    calc
      g.edist (f a) (f b) ≤ g.pathELength f a b :=
        Manifold.riemannianEDist_le_pathELength hf.contMDiffOn rfl rfl hab
      _ = ENNReal.ofReal (∫ t in a..b, M04.aPt g f t) :=
        M04.cey g hf hab
      _ ≤ ENNReal.ofReal ((b - a) * L) := ENNReal.ofReal_le_ofReal hi'
      _ = ENNReal.ofReal L * ENNReal.ofReal |a - b| := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab), mul_comm (b - a),
          ENNReal.ofReal_mul hL]
  rcases le_total s t with hst | hts
  · exact aj4 s t hst
  · have heq : g.edist (f s) (f t) = g.edist (f t) (f s) :=
      Manifold.riemannianEDist_comm
    rw [heq, abs_sub_comm]
    exact aj4 t s hts
theorem sGu
    {M : Type u} [Qb M]
    [Qd lQ M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (gamma : yW (M := M)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s t : ℝ,
      g.edist (qo gamma s) (qo gamma t) ≤
        ENNReal.ofReal L * ENNReal.ofReal |s - t| := by
  have hp : acA ≠ 0 := by dsimp [acA]; positivity
  obtain ⟨B, hB⟩ := ((Proofs.lT.gl2 g gamma).compact_of_continuous hp
    (Proofs.lT.dxo g gamma)).bddAbove
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  apply kKh g (Proofs.lT.bn9 gamma)
    (le_max_right _ _)
  intro t
  exact (hB (mem_range_self t)).trans (le_max_left _ _)
theorem sHw : LipschitzWith 1 Proofs.lT.lO := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun t => (Proofs.lT.b4w t).differentiableAt)
  intro t
  rw [(Proofs.lT.b4w t).deriv]
  apply NNReal.coe_le_coe.mp
  change ‖Proofs.lT.aoc t‖ ≤ 1
  simp [Proofs.lT.aoc, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    Real.sin_sq_add_cos_sq]
theorem sGv
    {M : Type u} [Qb M]
    [Qd lQ M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) {gamma : yW (M := M)}
    (D : aok g gamma) (s t : ℝ) :
    g.edist (D.map (Proofs.lT.lO s)) (D.map (Proofs.lT.lO t)) ≤
      ENNReal.ofReal D.axD * ENNReal.ofReal |s - t| := by
  have hd (x : ℝ) : Proofs.lT.lO x ∈ n7 := by
    simp [n7, Metric.mem_closedBall, Proofs.lT.amC]
  have h := D.bZR ⟨Proofs.lT.lO s, hd s⟩
    ⟨Proofs.lT.lO t, hd t⟩
  apply h.trans
  gcongr
  simpa only [Real.norm_eq_abs, NNReal.coe_one, one_mul] using
    sHw.norm_sub_le s t
end PoincareMT
end
section
open Set
open scoped Topology
namespace PoincareMT
noncomputable def enq : q9 ≃ₜ Circle where
  toFun z := ⟨Complex.orthonormalBasisOneI.repr.symm z.val, by
    change Complex.orthonormalBasisOneI.repr.symm z.val ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right,
      Complex.orthonormalBasisOneI.repr.symm.norm_map, z.property]⟩
  invFun z := ⟨Complex.orthonormalBasisOneI.repr (z : ℂ), by
    rw [Complex.orthonormalBasisOneI.repr.norm_map, Circle.norm_coe]⟩
  left_inv z := Subtype.ext (Complex.orthonormalBasisOneI.repr.apply_symm_apply z.val)
  right_inv z := Subtype.ext (Complex.orthonormalBasisOneI.repr.symm_apply_apply (z : ℂ))
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val
theorem c7A (t : ℝ) :
    enq
      ⟨Proofs.lT.lO t, Proofs.lT.amC t⟩ = Circle.exp t := by
  apply Subtype.ext
  change Complex.orthonormalBasisOneI.repr.symm (Proofs.lT.lO t) = (Circle.exp t : ℂ)
  rw [Complex.orthonormalBasisOneI_repr_symm_apply, Circle.coe_exp]
  change (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I = Complex.exp (t * Complex.I)
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
theorem sGK (sigma : b4v) :
    ∃ H : ℝ ≃ₜ ℝ,
      (∀ t : ℝ,
        (⟨Proofs.lT.lO (H t), Proofs.lT.amC (H t)⟩ : q9) =
          sigma.map ⟨Proofs.lT.lO t, Proofs.lT.amC t⟩) ∧
      (StrictMono H ∨ StrictAnti H) := by
  let e : q9 ≃ₜ q9 :=
    { toFun := sigma.map
      invFun := sigma.inverse
      left_inv := sigma.tA
      right_inv := sigma.z7
      continuous_toFun := sigma.continuous_map
      continuous_invFun := sigma.bp3 }
  let c := enq
  let e' : Circle ≃ₜ Circle := (c.symm.trans e).trans c
  obtain ⟨b, hb⟩ := Circle.exp_surjective (e' (Circle.exp 0))
  obtain ⟨H, _, hH⟩ := q6.sGL Circle.isCoveringMap_exp e' 0 b hb
  refine ⟨H, ?_, H.continuous.strictMono_of_inj H.injective⟩
  intro t
  apply c.injective
  rw [c7A]
  have hc : c.symm (Circle.exp t) =
      ⟨Proofs.lT.lO t, Proofs.lT.amC t⟩ := by
    apply c.injective
    rw [c.apply_symm_apply, c7A]
  have hh := hH t
  dsimp only [e', Homeomorph.trans_apply] at hh
  rw [hc] at hh
  exact hh
theorem sGM (sigma : b4v) (H : ℝ ≃ₜ ℝ)
    (hlift : ∀ t : ℝ,
      (⟨Proofs.lT.lO (H t), Proofs.lT.amC (H t)⟩ : q9) =
        sigma.map ⟨Proofs.lT.lO t, Proofs.lT.amC t⟩) :
    (StrictMono H ∧ ∀ t, H (t + acA) = H t + acA) ∨
      (StrictAnti H ∧ ∀ t, H (t + acA) = H t - acA) := by
  let c := enq
  let e : Circle → Circle := fun z => c (sigma.map (c.symm z))
  have he : Function.Injective e :=
    c.injective.comp (sigma.tA.injective.comp c.symm.injective)
  have bKX (t : ℝ) : Circle.exp (H t) = e (Circle.exp t) := by
    rw [← c7A (H t), hlift]
    dsimp only [e]
    rw [← c7A t, c.symm_apply_apply]
  rcases H.continuous.strictMono_of_inj H.injective with hmono | hanti
  · exact Or.inl ⟨hmono, fun t =>
      q6.nRM he H.continuous hmono bKX t⟩
  · exact Or.inr ⟨hanti, fun t =>
      q6.sGN he H.continuous hanti bKX t⟩
end PoincareMT
end
section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
omit [Qe (𝓡 3) ∞ M] in
theorem sHj (C : ℝ × (M × M) → M)
    (hfix : ∀ t p, C (t, p, p) = p) (t : ℝ) (p : M)
    (hC : Qn (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C (t, p, p)) :
    mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C (t, p, p) (1, 0, 0) = 0 := by
  have anc : Qn 𝓘(ℝ, ℝ)
      (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (fun s : ℝ => (s, p, p)) t :=
    mdifferentiableAt_id.prodMk (mdifferentiableAt_const.prodMk mdifferentiableAt_const)
  have hc := mfderiv_comp_apply t hC anc (1 : ℝ)
  have heq : C ∘ (fun s : ℝ => (s, p, p)) = fun _ : ℝ => p := funext (fun s => hfix s p)
  rw [heq, mfderiv_const] at hc
  erw [mfderiv_prodMk mdifferentiableAt_id
    (mdifferentiableAt_const.prodMk mdifferentiableAt_const),
    mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_const] at hc
  simp only [mfderiv_id, mfderiv_const] at hc
  exact hc.symm
theorem sHk (g : RiemannianMetric 3 M)
    {C : ℝ × (M × M) → M} {x : ℝ × (M × M)}
    (hC : Qr (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C x) :
    ContinuousAt (fun y => g.cV (C y)
      (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C y (1, 0, 0))) x := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qx lQ (Qc (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  change ContinuousAt (fun y =>
    ‖mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C y (1, 0, 0)‖) x
  exact Proofs.lT.eH1.continuousAt.comp
    ((Proofs.lT.c7z hC).comp
      Proofs.lT.kJT.continuousAt)
theorem sGR [T2Space M]
    (g : RiemannianMetric 3 M) (hcompact : Qp (univ : Set M))
    (C : ℝ × (M × M) → M) {U : Set (M × M)} (hU : IsOpen U)
    (hdiag : diagonal M ⊆ U) (hfix : ∀ t p, C (t, p, p) = p)
    (hC : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ U,
      Qr (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C x)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ V : Set (M × M), IsOpen V ∧ diagonal M ⊆ V ∧ V ⊆ U ∧
      ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ V, g.cV (C x)
        (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C x (1, 0, 0)) < epsilon := by
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let A := fun x => g.cV (C x)
    (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C x (1, 0, 0))
  let W := interior {x | A x < epsilon}
  have hW : Icc (0 : ℝ) 1 ×ˢ diagonal M ⊆ W := by
    rintro ⟨t, p, q⟩ ⟨ht, hpq⟩
    have hpq' : p = q := hpq
    subst q
    have hc := hC (t, p, p) ⟨ht, hdiag rfl⟩
    have hzero : A (t, p, p) = 0 := by
      dsimp only [A]
      rw [sHj C hfix t p (hc.mdifferentiableAt one_ne_zero)]
      change ‖(0 : TangentSpace (𝓡 3) (C (t, p, p)))‖ = 0
      exact norm_zero
    apply mem_interior_iff_mem_nhds.mpr
    exact (sHk g hc).preimage_mem_nhds
      (isOpen_Iio.mem_nhds (by change A (t, p, p) < epsilon; rwa [hzero]))
  obtain ⟨T, V, _, hV, hT, kKe, hTV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_diagonal isOpen_interior hW
  refine ⟨V ∩ U, hV.inter hU, subset_inter kKe hdiag, inter_subset_right, ?_⟩
  intro x hx
  have hxW : x ∈ {y | A y < epsilon} := interior_subset (hTV ⟨hT hx.1, hx.2.1⟩)
  exact hxW
end PoincareMT
end
section
open Set Filter Bundle
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
open Proofs.lT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
theorem sGY (γ : yW (M := M)) (t : ℝ) :
    jV (qo γ) t =
      mfderiv (𝓡 2) (𝓡 3) γ.extension (lO t)
        (bdp ⟨lO t, amC t⟩) := by
  have hγ := γ.regularity.contMDiffAt
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const) |>.mem_nhds
        (kJR t))
  have hd := mfderiv_comp_apply t (hγ.mdifferentiableAt one_ne_zero)
    (b4w t).differentiableAt.mdifferentiableAt (1 : ℝ)
  have hv : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) lO t 1 = aoc t := by
    simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv]
      using! (b4w t).deriv
  erw [hv] at hd
  exact hd
theorem sGZ (g : RiemannianMetric 3 M) :
    Ql (fun p : yW (M := M) × q9 =>
      g.cV (p.1 p.2) (aSw p.1 p.2).2) := by
  let : RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qx lQ (Qc (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  exact eH1.comp e9G
theorem sGr (g : RiemannianMetric 3 M)
    (γ₀ : yW (M := M)) :
    ∃ (U : Set (yW (M := M))) (L : ℝ),
      IsOpen U ∧ γ₀ ∈ U ∧ 0 ≤ L ∧ ∀ γ ∈ U, ayZ g γ ≤ L := by
  let S := fun p : yW (M := M) × q9 =>
    g.cV (p.1 p.2) (aSw p.1 p.2).2
  have hS : Ql S := sGZ g
  obtain ⟨B, hB⟩ :=
    (isCompact_univ : Qp (univ : Set q9)).exists_bound_of_continuousOn
      (hS.comp (continuous_const.prodMk continuous_id)).continuousOn
  let K := max B 0 + 1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hbound : ({γ₀} : Set (yW (M := M))) ×ˢ univ ⊆ {p | S p < K} := by
    rintro ⟨γ, z⟩ ⟨hγ, _⟩
    have heq : γ = γ₀ := hγ
    subst γ
    have hz := hB z (mem_univ z)
    have hz' : S (γ₀, z) ≤ B := (le_abs_self _).trans hz
    exact hz'.trans_lt (lt_of_le_of_lt (le_max_left B 0) (by dsimp [K]; linarith))
  obtain ⟨U, V, hU, _, hγ₀, hV, hUV⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_univ (isOpen_lt hS continuous_const) hbound
  refine ⟨U, acA * K, hU, hγ₀ (mem_singleton γ₀), ?_, ?_⟩
  · exact mul_nonneg (by dsimp [acA]; positivity) hK
  · intro γ hγ
    have hs : ∀ t : ℝ, g.cV (qo γ t)
        (jV (qo γ) t) ≤ K := by
      intro t
      have hb := hUV (a := (γ, ⟨lO t, amC t⟩))
        ⟨hγ, hV (mem_univ (⟨lO t, amC t⟩ : q9))⟩
      rw [sGY]
      have heq := γ.boundary ⟨lO t, amC t⟩
      change γ.extension (lO t) = γ ⟨lO t, amC t⟩ at heq
      change g.cV (γ.extension (lO t)) _ ≤ K
      rw [heq]
      exact le_of_lt hb
    have hi := intervalIntegral.integral_mono (μ := MeasureTheory.volume)
      (a := 0) (b := acA)
      (by dsimp [acA]; positivity)
      ((dxo g γ).intervalIntegrable 0 acA)
      (continuous_const.intervalIntegrable 0 acA) hs
    simpa +instances only [ayZ, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul] using! hi
theorem nRB [T2Space M] (g : RiemannianMetric 3 M)
    (γ₀ : yW (M := M)) {delta : ℝ} (hdelta : 0 < delta) :
    ∃ U : Set (yW (M := M)), IsOpen U ∧ γ₀ ∈ U ∧
      ∀ γ ∈ U, ∀ z : q9, g.edist (γ z) (γ₀ z) < ENNReal.ofReal delta := by
  let : Jc M := ChartedSpace.locallyCompactSpace lQ M
  let : RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qx lQ (Qc (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric (𝓡 3) M
  let W := {p : yW (M := M) × q9 |
    g.edist (p.1 p.2) (γ₀ p.2) < ENNReal.ofReal delta}
  have hW : IsOpen W := isOpen_lt
    (d3m.edist (γ₀.continuous.comp continuous_snd)) continuous_const
  have hbase : ({γ₀} : Set (yW (M := M))) ×ˢ univ ⊆ W := by
    rintro ⟨γ, z⟩ ⟨hγ, _⟩
    have heq : γ = γ₀ := hγ
    subst γ
    change edist (γ₀ z) (γ₀ z) < ENNReal.ofReal delta
    simpa only [edist_self] using (ENNReal.ofReal_pos.mpr hdelta)
  obtain ⟨U, V, hU, _, hγ₀, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hW hbase
  exact ⟨U, hU, hγ₀ (mem_singleton γ₀),
    fun γ hγ z => hUV (a := (γ, z)) ⟨hγ, hV (mem_univ z)⟩⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
open Proofs.lT
noncomputable def g8n (z : aW) : aW :=
  (max (1 / 2 : ℝ) ‖z‖)⁻¹ • z
theorem sF6 : Ql g8n :=
  ((continuous_const.max continuous_norm).inv₀
    (fun z => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left (1 / 2 : ℝ) ‖z‖)))).smul
    continuous_id
theorem nRp {z : aW} (hz : 1 / 2 ≤ ‖z‖) :
    g8n z = aCW z := by
  simp only [g8n, max_eq_right hz, aCW]
theorem sF7
    {M : Type u} [Qb M]
    [Qd lQ M] [Qe (𝓡 3) ∞ M]
    (γ : yW (M := M)) (aag : a9Q γ) :
    ∃ F : aW → M, Ql F ∧
      (∀ z : q9, F z.val = γ z) ∧
      ∀ z : aW, 1 / 2 < ‖z‖ → Qr (𝓡 2) (𝓡 3) 1 F z := by
  obtain ⟨e, he, fq⟩ := aag
  refine ⟨e ∘ g8n, he.comp sF6, ?_, ?_⟩
  · intro z
    dsimp only [Function.comp_def]
    rw [nRp (by rw [z.property]; norm_num),
      cYc z.property, fq]
  · intro z hz
    have hz0 : z ≠ 0 := by
      intro h
      simp only [h, norm_zero] at hz
      norm_num at hz
    apply (gl7 γ hz0).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
    have hw0 : w ≠ 0 := by
      intro h
      simp only [h, norm_zero] at hw
      norm_num at hw
    change e (g8n w) = γ.extension (aCW w)
    rw [nRp hw.le]
    let q : q9 := ⟨aCW w, dj2 hw0⟩
    exact (fq q).trans (γ.boundary q).symm
end PoincareMT
end
section
noncomputable section
open Set Function TopologicalSpace Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle Topology BigOperators InnerProductSpace
namespace PoincareMT.RiemannianMetric
variable {m k : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin (m + k))) M]
  [Qe (𝓡 (m + k)) ∞ M]
  {f : M → Fin k → ℝ}
  (hf : Qq (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) ∞ f) (U : Opens M)
  (hreg : ∀ x ∈ U, Surjective (mfderiv (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) f x))
  (c : Fin k → ℝ)
local instance aeZc :
    Fact (Module.finrank ℝ (Qa ℝ (Fin (m + k))) = m + k) :=
  ⟨finrank_euclideanSpace_fin⟩
theorem sXo
    {g : RiemannianMetric (m + k) M} (D : aO g)
    (x : afj f U c) (u v : EuclideanSpace ℝ (Fin m)) :
    letI := ajb (m := m) hf U hreg c
    letI := akU (m := m) hf U hreg c
    let D' := (aoz hf U hreg c g).abj
    ∃ B : TangentSpace (𝓡 (m + k)) (abe f U c x),
      (∀ w : TangentSpace (𝓡 m) x,
        g.inner (abe f U c x) B
          (mfderiv (𝓡 m) (𝓡 (m + k)) (abe f U c) x w) = 0) ∧
      (∀ i : Fin k, g.inner (abe f U c x)
        (D.gradient (fun y => f y i) (abe f U c x)) B =
          -D.k8 (fun y => f y i) (abe f U c x)
            (mfderiv (𝓡 m) (𝓡 (m + k)) (abe f U c) x u)
            (mfderiv (𝓡 m) (𝓡 (m + k)) (abe f U c) x v)) ∧
      ∀ (φ : M → ℝ), ContMDiffAt (𝓡 (m + k)) 𝓘(ℝ, ℝ) ∞ φ (abe f U c x) →
        D'.k8 (φ ∘ abe f U c) x u v =
          D.k8 φ (abe f U c x)
            (mfderiv (𝓡 m) (𝓡 (m + k)) (abe f U c) x u)
            (mfderiv (𝓡 m) (𝓡 (m + k)) (abe f U c) x v) +
          g.inner (abe f U c x) (D.gradient φ (abe f U c x)) B := by
  let := ajb (m := m) hf U hreg c
  let := akU (m := m) hf U hreg c
  let D' := (aoz hf U hreg c g).abj
  change ∃ B : TangentSpace (𝓡 (m + k)) (abe f U c x), _
  obtain ⟨B, hn, hB⟩ := Induced.nYd D D'
    (aF1 hf U hreg c) x
    (Filter.Eventually.of_forall (dMc hf U hreg c g)) u v
  refine ⟨B, hn, ?_, hB⟩
  intro i
  have he : ((fun y => f y i) ∘ abe f U c) = fun _ => c i := by
    funext z
    exact congrFun z.2 i
  have hi := hB (fun y => f y i)
    ((contMDiff_pi_space.mp hf i) (abe f U c x))
  rw [he] at hi
  have hz : D'.k8 (fun _ => c i) x u v = 0 := by
    simp only [aO.k8, aO.axg,
      mvfderiv_const, zero_apply, sub_zero]
  rw [hz] at hi
  linarith
theorem sxz
    {g : RiemannianMetric (m + k) M} (D : aO g)
    {φ : M → ℝ} (hφ : ContMDiff (𝓡 (m + k)) 𝓘(ℝ, ℝ) ∞ φ)
    (x : afj f U c) :
    letI := ajb (m := m) hf U hreg c
    letI := akU (m := m) hf U hreg c
    let h := aoz hf U hreg c g
    ∃ a : Fin k → ℝ,
      g.gradient φ (abe f U c x) =
        mfderiv (𝓡 m) (𝓡 (m + k)) (abe f U c) x
          (h.gradient (φ ∘ abe f U c) x) +
        ∑ i, a i • g.gradient (fun y => f y i) (abe f U c x) ∧
      ∀ u v : TangentSpace (𝓡 m) x,
        h.abj.k8 (φ ∘ abe f U c) x u v =
          D.k8 φ (abe f U c x)
            (mfderiv (𝓡 m) (𝓡 (m + k)) (abe f U c) x u)
            (mfderiv (𝓡 m) (𝓡 (m + k)) (abe f U c) x v) -
          ∑ i, a i * D.k8 (fun y => f y i) (abe f U c x)
            (mfderiv (𝓡 m) (𝓡 (m + k)) (abe f U c) x u)
            (mfderiv (𝓡 m) (𝓡 (m + k)) (abe f U c) x v) := by
  let := ajb (m := m) hf U hreg c
  let := akU (m := m) hf U hreg c
  let h := aoz hf U hreg c g
  let p := abe f U c x
  let dι := mfderiv (𝓡 m) (𝓡 (m + k)) (abe f U c) x
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m + k)) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (TangentSpace (𝓡 (m + k)) p) := by
    unfold TangentSpace
    infer_instance
  let S := Submodule.span ℝ (Set.range (fun i : Fin k => g.gradient (fun y => f y i) p))
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (S.starProjection_apply_mem (g.gradient φ p))
  have ht : dι (h.gradient (φ ∘ abe f U c) x) =
      Sᗮ.starProjection (g.gradient φ p) :=
    je6 hf U hreg c g hφ x
  have hg : g.gradient φ p = dι (h.gradient (φ ∘ abe f U c) x) +
      ∑ i, a i • g.gradient (fun y => f y i) p := by
    rw [ht, ha]
    exact (S.starProjection_add_starProjection_orthogonal (g.gradient φ p)).symm.trans
      (add_comm _ _)
  change ∃ a : Fin k → ℝ, _
  refine ⟨a, hg, ?_⟩
  intro u v
  obtain ⟨B, hn, hfi, hB⟩ :=
    sXo hf U hreg c D x u v
  have bn1 : g.inner p (D.gradient φ p) B =
      -∑ i, a i * D.k8 (fun y => f y i) p (dι u) (dι v) := by
    change g.inner p (g.gradient φ p) B = _
    rw [hg]
    simp only [map_add, add_apply, map_sum, sum_apply, map_smul,
      smul_apply, smul_eq_mul]
    have hn' : g.inner p (dι (h.gradient (φ ∘ abe f U c) x)) B = 0 := by
      rw [g.symm]
      exact hn _
    rw [hn', zero_add, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change a i * g.inner p (D.gradient (fun y => f y i) p) B = _
    rw [hfi]
    ring
  have hh := hB φ (hφ p)
  rw [bn1] at hh
  exact hh
end PoincareMT.RiemannianMetric
end
end
section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal Convolution
open Poincare.Analysis.Sobolev
open Poincare.Analysis.Sobolev.Weak Poincare.Analysis.Sobolev.dMN
open Poincare.Analysis.Sobolev.Euclidean
open Poincare.Analysis.Sobolev.dM7
noncomputable section
namespace PoincareMT.q6
private abbrev Plane := Qa ℝ (Fin 2)
private theorem nW5
    {X : Type*} [Qk X] {μ : Measure X} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    {f v : X → ℝ} {w : ℕ → X → ℝ}
    (hf : MemLp f p μ) (hv : MemLp v q μ) (hw : ∀ j, MemLp (w j) q μ)
    (hlim : Tendsto (fun j => eLpNorm (w j - v) q μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, f x * w j x ∂μ) atTop (𝓝 (∫ x, f x * v x ∂μ)) := by
  let B := ContinuousLinearMap.mul ℝ ℝ
  have heq (a : X → ℝ) (ha : MemLp a q μ) :
      B.lpPairing μ p q (hf.toLp f) (ha.toLp a) = ∫ x, f x * a x ∂μ := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, ha.coeFn_toLp] with x hx hy
    simp [B, hx, hy]
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' w hw v hv).mpr hlim
  have h := (B.lpPairing μ p q (hf.toLp f)).continuous.tendsto (hv.toLp v)
  simpa only [Function.comp_def, heq] using h.comp ht
private theorem kNs
    {v : Plane → ℝ} (hv : Ql v) (hvc : Qi v)
    {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j) (hlim : Tendsto ε atTop (𝓝 0)) :
    TendstoUniformly (fun j => aI1 (hε j) v) v atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro a ha
  obtain ⟨d, hd, hdelta⟩ := Metric.uniformContinuous_iff.mp
    (hvc.uniformContinuous_of_continuous hv) (a / 2) (by positivity)
  filter_upwards [hlim.eventually (gt_mem_nhds hd)] with j hj
  intro x
  have hb : dist (aI1 (hε j) v x) (v x) ≤ a / 2 := by
    exact ContDiffBump.dist_normed_convolution_le hv.aestronglyMeasurable
      (fun y hy => (hdelta ((show dist y x < ε j from hy).trans hj)).le)
  exact lt_of_le_of_lt (by simpa only [dist_comm] using hb) (by linarith)
private theorem kNt
    {O : Set Plane} (hO : IsOpen O) {v : Plane → ℝ}
    (hv : Ql v) (hvc : Qi v) (hvO : tsupport v ⊆ O) :
    ∃ (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j), Tendsto ε atTop (𝓝 0) ∧
      ∀ j, Qg ℝ ∞ (aI1 (hε j) v) ∧
        Qi (aI1 (hε j) v) ∧ tsupport (aI1 (hε j) v) ⊆ O := by
  obtain ⟨δ, hδ, hδO⟩ := hvc.isCompact.exists_cthickening_subset_open hO hvO
  let ε : ℕ → ℝ := fun j => min δ (1 / (j + 1 : ℝ))
  have hε : ∀ j, 0 < ε j := fun j => lt_min hδ (by positivity)
  refine ⟨ε, hε, ?_, fun j => ?_⟩
  · have h := (tendsto_const_nhds (x := δ)).min
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [min_eq_right hδ.le] using h
  · have he : aI1 (hε j) v =
        v ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] azq (hε j) := by
      funext x
      rw [aI1, convolution_lsmul, convolution_lsmul_swap]
      exact integral_congr_ae <| Eventually.of_forall fun y => by simp only [smul_eq_mul, mul_comm]
    have hs : tsupport (aI1 (hε j) v) ⊆ cthickening δ (tsupport v) := by
      rw [he]
      exact (kNu (hε j)).trans
        (cthickening_mono (min_le_left _ _) _)
    exact ⟨fER (hε j) hv.locallyIntegrable,
      (hvc.isCompact.cthickening (r := δ)).of_isClosed_subset (isClosed_tsupport _) hs,
      hs.trans hδO⟩
theorem nW6
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (bHW : p ≠ ⊤) (hq : 1 ≤ q)
    [ENNReal.HolderConjugate q p]
    {O : Set Plane} (hO : IsOpen O)
    {F : Fin 2 → Plane → ℝ} {b v : Plane → ℝ} {dv : Fin 2 → Plane → ℝ}
    (hF : ∀ i, MemLp (F i) q volume) (hb : Integrable b)
    (hv : Ql v) (hvc : Qi v) (hvO : tsupport v ⊆ O)
    (hvp : MemLp v p volume) (hdv : ∀ i, MemLp (dv i) p volume)
    (aaj : ∀ i, aaK i (dv i) v univ)
    (heq : ∀ φ : Plane → ℝ, Qg ℝ ∞ φ → Qi φ →
      tsupport φ ⊆ O →
      (∫ x, ∑ i : Fin 2, F i x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        ∫ x, b x * φ x) :
    (∫ x, ∑ i : Fin 2, F i x * dv i x) = ∫ x, b x * v x := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  let : Fact (1 ≤ q) := ⟨hq⟩
  obtain ⟨ε, hε, bEN, aDX⟩ := kNt hO hv hvc hvO
  let φ : ℕ → Plane → ℝ := fun j => aI1 (hε j) v
  have hφ (j) : Qg ℝ ∞ (φ j) := (aDX j).1
  have hφc (j) : Qi (φ j) := (aDX j).2.1
  have hdφ (j) (i : Fin 2) :
      MemLp (fun x => fderiv ℝ (φ j) x (EuclideanSpace.single i 1)) p volume :=
    (((hφ j).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
      |>.memLp_of_hasCompactSupport ((hφc j).fderiv_apply (𝕜 := ℝ) _)
  have hleft (i : Fin 2) : Tendsto
      (fun j => ∫ x, F i x * fderiv ℝ (φ j) x (EuclideanSpace.single i 1)) atTop
      (𝓝 (∫ x, F i x * dv i x)) := by
    apply nW5 (hF i) (hdv i) (fun j => hdφ j i)
    exact ji2 hε bEN hp bHW
      (hvp.locallyIntegrable hp) (hdv i) (aaj i)
  have hsum : Tendsto
      (fun j => ∫ x, ∑ i : Fin 2, F i x * fderiv ℝ (φ j) x (EuclideanSpace.single i 1))
      atTop (𝓝 (∫ x, ∑ i : Fin 2, F i x * dv i x)) := by
    simp_rw [integral_finsetSum Finset.univ (fun i _ =>
      memLp_one_iff_integrable.mp ((hdv i).mul' (hF i)))]
    convert tendsto_finsetSum Finset.univ (fun i _ => hleft i) using 1
    funext j
    exact integral_finsetSum Finset.univ (fun i _ =>
      memLp_one_iff_integrable.mp ((hdφ j i).mul' (hF i)))
  have hunif : TendstoUniformly φ v atTop := kNs hv hvc hε bEN
  have kNv : MemLp v ⊤ volume := hv.memLp_of_hasCompactSupport hvc
  have bZB (j) : MemLp (φ j) ⊤ volume :=
    (hφ j).continuous.memLp_of_hasCompactSupport (hφc j)
  have htop : Tendsto (fun j => eLpNorm (φ j - v) ⊤ volume) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro a ha
    obtain ⟨r, _, hr, hra⟩ := ENNReal.lt_iff_exists_real_btwn.mp ha
    have hrpos : 0 < r := ENNReal.ofReal_pos.mp hr
    filter_upwards [Metric.tendstoUniformly_iff.mp hunif r hrpos] with j hj
    rw [eLpNorm_exponent_top]
    apply (eLpNormEssSup_le_of_ae_bound
      (Eventually.of_forall fun x => ?_)).trans hra.le
    simpa only [Pi.sub_apply, ← dist_eq_norm, dist_comm] using (hj x).le
  have hright := nW5
    (memLp_one_iff_integrable.mpr hb) kNv bZB htop
  exact tendsto_nhds_unique hsum (by
    simpa only [heq _ (hφ _) (hφc _) (aDX _).2.2] using hright)
theorem sTD
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (bHW : p ≠ ⊤) (hq : 1 ≤ q)
    [ENNReal.HolderConjugate q p]
    {O : Set Plane} (hO : IsOpen O)
    {F : Fin 2 → Plane → ℝ} {b u ξ : Plane → ℝ} {du : Fin 2 → Plane → ℝ}
    (hF : ∀ i, MemLp (F i) q volume) (hb : Integrable b)
    (hu : Ql u) (hdu : ∀ i, MemLp (du i) p volume)
    (aaj : ∀ i, aaK i (du i) u univ)
    (hξ : Qg ℝ ∞ ξ) (hξc : Qi ξ) (hξO : tsupport ξ ⊆ O)
    (heq : ∀ φ : Plane → ℝ, Qg ℝ ∞ φ → Qi φ →
      tsupport φ ⊆ O →
      (∫ x, ∑ i : Fin 2, F i x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        ∫ x, b x * φ x) :
    (∫ x, ∑ i : Fin 2, F i x *
      (ξ x ^ 2 * du i x + 2 * ξ x *
        fderiv ℝ ξ x (EuclideanSpace.single i 1) * u x)) =
      ∫ x, b x * (ξ x ^ 2 * u x) := by
  let η : Plane → ℝ := fun x => ξ x ^ 2
  have hη : Qg ℝ ∞ η := hξ.pow 2
  have dNa : tsupport η ⊆ tsupport ξ := by
    exact tsupport_comp_subset (g := fun t : ℝ => t ^ 2) (by simp) ξ
  have hηc : Qi η :=
    hξc.of_isClosed_subset (isClosed_tsupport η) dNa
  have gnJ : MemLp η ⊤ volume := hη.continuous.memLp_of_hasCompactSupport hηc
  have hdη (i : Fin 2) (x : Plane) :
      fderiv ℝ η x (EuclideanSpace.single i 1) =
        2 * ξ x * fderiv ℝ ξ x (EuclideanSpace.single i 1) := by
    rw [show η = fun x => ξ x ^ 2 from rfl,
      fderiv_fun_pow 2 (hξ.differentiable (by simp) x)]
    simp only [Nat.add_one_sub_one, pow_one, smul_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]
  have ht := nW6 hp bHW hq hO hF hb
    (hη.continuous.mul hu) hηc.mul_right
    (tsupport_mul_subset_left.trans (dNa.trans hξO))
    ((hη.continuous.mul hu).memLp_of_hasCompactSupport hηc.mul_right)
    (fun i => ((hdu i).mul' gnJ).add
      ((((hη.continuous_fderiv (by simp)).clm_apply continuous_const).mul hu
        ).memLp_of_hasCompactSupport ((hηc.fderiv_apply (𝕜 := ℝ) _).mul_right)))
    (fun i => (aaj i).bVZ isOpen_univ hη
      (by simpa using hu.locallyIntegrable)
      (by simpa using (hdu i).locallyIntegrable hp)) heq
  simpa only [η, hdη, Pi.add_apply, Pi.mul_apply] using ht
theorem cYw
    {p : ℝ≥0∞} {f : Plane → ℝ} (hf : MemLp f p volume) (k : Fin 2) (h : ℝ) :
    MemLp (oI k h f) p volume := by
  by_cases hh : h = 0
  · simpa only [hh, dkv] using (MemLp.zero (p := p) (μ := (volume : Measure Plane)))
  · rw [kNw k hh]
    simpa only [Pi.sub_apply, div_eq_mul_inv, mul_comm] using
      ((d3X k h hf).sub hf).const_mul h⁻¹
private theorem nW7
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate q p]
    {f v : Plane → ℝ} (hf : MemLp f q volume) (hv : MemLp v p volume)
    (k : Fin 2) {h : ℝ} (hh : h ≠ 0) :
    (∫ x, oI k h f x * v x) = -(∫ x, f x * oI k (-h) v x) := by
  have hfv : Integrable (fun x => f x * v x) :=
    memLp_one_iff_integrable.mp (hv.mul' hf)
  have htv : Integrable (fun x => translate k h f x * v x) :=
    memLp_one_iff_integrable.mp (hv.mul' (d3X k h hf))
  have hft : Integrable (fun x => f x * translate k (-h) v x) :=
    memLp_one_iff_integrable.mp ((d3X k (-h) hv).mul' hf)
  have ht : (∫ x, translate k h f x * v x) = ∫ x, f x * translate k (-h) v x := by
    have he := integral_add_right_eq_self
      (μ := (volume : Measure Plane))
      (fun x : Plane => f (x + h • EuclideanSpace.single k 1) * v x)
      ((-h) • EuclideanSpace.single k 1)
    simpa only [Poincare.Analysis.Sobolev.translate, neg_smul,
      add_assoc, neg_add_cancel, add_zero] using he.symm
  have hL : (fun x => oI k h f x * v x) =
      fun x => (translate k h f x * v x - f x * v x) / h := by
    funext x
    rw [a3Y k hh]
    dsimp only [Poincare.Analysis.Sobolev.translate]
    ring
  have hR : (fun x => f x * oI k (-h) v x) =
      fun x => (f x * translate k (-h) v x - f x * v x) / (-h) := by
    funext x
    rw [a3Y k (neg_ne_zero.mpr hh)]
    dsimp only [Poincare.Analysis.Sobolev.translate]
    ring
  rw [hL, hR, integral_div, integral_div, integral_sub htv hfv,
    integral_sub hft hfv, ht, div_neg, neg_neg]
theorem sTK
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (bHW : p ≠ ⊤) (hq : 1 ≤ q)
    [ENNReal.HolderConjugate q p]
    {O : Set Plane} (hO : IsOpen O)
    {F du : Fin 2 → Plane → ℝ} {b u ξ : Plane → ℝ}
    (hF : ∀ i, MemLp (F i) q volume) (hb : Integrable b)
    (hu : Ql u) (hdu : ∀ i, MemLp (du i) p volume)
    (aaj : ∀ i, aaK i (du i) u univ)
    (hξ : Qg ℝ ∞ ξ) (hξc : Qi ξ)
    (heq : ∀ φ : Plane → ℝ, Qg ℝ ∞ φ → Qi φ →
      tsupport φ ⊆ O →
      (∫ x, ∑ i : Fin 2, F i x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        ∫ x, b x * φ x)
    (k : Fin 2) {h : ℝ} (hh : h ≠ 0)
    (hsupp : cthickening |h| (tsupport ξ) ⊆ O) :
    (∫ x, ∑ i : Fin 2, oI k h (F i) x *
      (ξ x ^ 2 * oI k h (du i) x + 2 * ξ x *
        fderiv ℝ ξ x (EuclideanSpace.single i 1) * oI k h u x)) =
      ∫ x, oI k h b x * (ξ x ^ 2 * oI k h u x) := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  let : Fact (1 ≤ q) := ⟨hq⟩
  let w : Plane → ℝ := fun x => ξ x ^ 2 * oI k h u x
  let dw (i : Fin 2) (x : Plane) := ξ x ^ 2 * oI k h (du i) x +
    2 * ξ x * fderiv ℝ ξ x (EuclideanSpace.single i 1) * oI k h u x
  have huc := faI k h hu
  have gnw : Qi (fun x => ξ x ^ 2) :=
    hξc.of_isClosed_subset (isClosed_tsupport _) <|
      tsupport_comp_subset (g := fun t : ℝ => t ^ 2) (by simp) ξ
  have hwc : Qi w := gnw.mul_right
  have b4L : Ql w := (hξ.continuous.pow 2).mul huc
  have hdw (i : Fin 2) : MemLp (dw i) p volume := by
    apply ((cYw (hdu i) k h).mul'
      ((hξ.continuous.pow 2).memLp_of_hasCompactSupport gnw : MemLp _ ⊤ volume)).add
    have hc : Ql (fun x => 2 * ξ x *
        fderiv ℝ ξ x (EuclideanSpace.single i 1) * oI k h u x) :=
      ((continuous_const.mul hξ.continuous).mul
        ((hξ.continuous_fderiv (by simp)).clm_apply continuous_const)).mul huc
    exact hc.memLp_of_hasCompactSupport ((hξc.mul_left.mul_right).mul_right)
  have hvc := ji3 k h hξc u
  have bHN : Ql (bsE k h ξ u) :=
    faI k (-h) b4L
  have hvO : tsupport (bsE k h ξ u) ⊆ O := by
    intro x hx
    apply hsupp
    rcases nW8 k h u hx with hx | hx
    · exact self_subset_cthickening _ hx
    · apply mem_cthickening_of_dist_le _ (x + (-h) • EuclideanSpace.single k 1) _ _ hx
      simp [dist_eq_norm, norm_smul, Real.norm_eq_abs]
  have ht := nW6 hp bHW hq hO hF hb bHN hvc hvO
    (bHN.memLp_of_hasCompactSupport hvc)
    (fun i => cYw (hdw i) k (-h))
    (fun i => kNx k i h hξ
      (by simpa using hu.locallyIntegrable)
      (by simpa using (hdu i).locallyIntegrable hp) (aaj i)) heq
  have hpair (i : Fin 2) := nW7 (hF i) (hdw i) k hh
  have d30 := nW7 (memLp_one_iff_integrable.mpr hb)
    (b4L.memLp_of_hasCompactSupport hwc : MemLp w ⊤ volume) k hh
  rw [integral_finsetSum _ (fun i _ => memLp_one_iff_integrable.mp
    ((cYw (hdw i) k (-h)).mul' (hF i)))] at ht
  rw [integral_finsetSum _ (fun i _ => memLp_one_iff_integrable.mp
    ((hdw i).mul' (cYw (hF i) k h)))]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hpair i)
  rw [Finset.sum_neg_distrib, ht] at hsum
  exact hsum.trans d30.symm
private theorem nW9
    {X : Type*} [Qk X] {μ : Measure X} {p r t : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] [Fact (1 ≤ t)]
    [ENNReal.HolderTriple p p t] [ENNReal.HolderConjugate r t]
    {W v : X → ℝ} {f : ℕ → X → ℝ}
    (hW : MemLp W r μ) (hv : MemLp v p μ) (hf : ∀ j, MemLp (f j) p μ)
    (hlim : Tendsto (fun j => eLpNorm (f j - v) p μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, W x * f j x ^ 2 ∂μ) atTop
      (𝓝 (∫ x, W x * v x ^ 2 ∂μ)) := by
  let B := ContinuousLinearMap.mul ℝ ℝ
  let C := B.holderL μ p p t
  let L := B.lpPairing μ r t (hW.toLp W)
  have heq (a : X → ℝ) (ha : MemLp a p μ) :
      L (C (ha.toLp a) (ha.toLp a)) = ∫ x, W x * a x ^ 2 ∂μ := by
    rw [show L = B.lpPairing μ r t (hW.toLp W) from rfl,
      ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    have hc := B.coeFn_holder (r := t) (ha.toLp a) (ha.toLp a)
    filter_upwards [hW.coeFn_toLp, ha.coeFn_toLp, hc] with x hx ha' hc'
    change (hW.toLp W) x * (B.holder t (ha.toLp a) (ha.toLp a)) x = _
    rw [hx, hc']
    simp [B, ha', pow_two]
  have hc : Ql (fun a : Lp ℝ p μ => L (C a a)) :=
    L.continuous.comp (C.continuous.clm_apply continuous_id)
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf v hv).mpr hlim
  simpa only [Function.comp_def, heq] using hc.tendsto (hv.toLp v) |>.comp ht
theorem sTI
    {p r t : ℝ≥0∞} (hp : 1 ≤ p) (bHW : p ≠ ⊤)
    [Fact (1 ≤ r)] [Fact (1 ≤ t)]
    [ENNReal.HolderTriple p p t] [ENNReal.HolderConjugate r t]
    {O : Set Plane} (hO : IsOpen O)
    {H W v : Plane → ℝ} {dv : Fin 2 → Plane → ℝ} {c : ℝ}
    (hH : Integrable H) (hW : MemLp W r volume)
    (hv : Ql v) (hvc : Qi v) (hvO : tsupport v ⊆ O)
    (hdv : ∀ i, MemLp (dv i) p volume)
    (aaj : ∀ i, aaK i (dv i) v univ)
    (hbound : ∀ φ : Plane → ℝ, Qg ℝ ∞ φ → Qi φ →
      tsupport φ ⊆ O →
      (∫ x, H x * φ x ^ 2) ≤ c *
        ∫ x, W x * ∑ i : Fin 2, (fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2) :
    (∫ x, H x * v x ^ 2) ≤ c * ∫ x, W x * ∑ i : Fin 2, dv i x ^ 2 := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨ε, hε, bEN, aDX⟩ := kNt hO hv hvc hvO
  let φ : ℕ → Plane → ℝ := fun j => aI1 (hε j) v
  have hφ (j) : Qg ℝ ∞ (φ j) := (aDX j).1
  have hφc (j) : Qi (φ j) := (aDX j).2.1
  have hdφ (j) (i : Fin 2) :
      MemLp (fun x => fderiv ℝ (φ j) x (EuclideanSpace.single i 1)) p volume :=
    (((hφ j).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
      |>.memLp_of_hasCompactSupport ((hφc j).fderiv_apply (𝕜 := ℝ) _)
  have a6o (i : Fin 2) := nW9 (t := t) hW (hdv i) (fun j => hdφ j i)
    (ji2 hε bEN hp bHW
      hv.locallyIntegrable (hdv i) (aaj i))
  have hsum : Tendsto
      (fun j => ∫ x, W x * ∑ i : Fin 2,
        (fderiv ℝ (φ j) x (EuclideanSpace.single i 1)) ^ 2) atTop
      (𝓝 (∫ x, W x * ∑ i : Fin 2, dv i x ^ 2)) := by
    have hi {f : Plane → ℝ} (hf : MemLp f p volume) : Integrable (fun x => W x * f x ^ 2) := by
      have hs : MemLp (fun x => f x ^ 2) t volume := by simpa only [pow_two] using hf.mul' hf
      exact memLp_one_iff_integrable.mp (hs.mul' hW)
    simpa only [Finset.mul_sum, integral_finsetSum _ (fun i _ => hi (hdv i)),
      integral_finsetSum _ (fun i _ => hi (hdφ _ i))] using
      tendsto_finsetSum Finset.univ (fun i _ => a6o i)
  have hunif := kNs hv hvc hε bEN
  have htop : Tendsto (fun j => eLpNorm (φ j - v) ⊤ volume) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro a ha
    obtain ⟨s, _, hs, hsa⟩ := ENNReal.lt_iff_exists_real_btwn.mp ha
    filter_upwards [Metric.tendstoUniformly_iff.mp hunif s (ENNReal.ofReal_pos.mp hs)] with j hj
    rw [eLpNorm_exponent_top]
    apply (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => ?_)).trans hsa.le
    simpa only [Pi.sub_apply, ← dist_eq_norm, dist_comm] using (hj x).le
  have hleft := nW9 (t := ⊤) (memLp_one_iff_integrable.mpr hH)
    (hv.memLp_of_hasCompactSupport hvc : MemLp v ⊤ volume)
    (fun j => (hφ j).continuous.memLp_of_hasCompactSupport (hφc j)) htop
  exact le_of_tendsto_of_tendsto hleft (hsum.const_mul c)
    (Eventually.of_forall fun j => hbound (φ j) (hφ j) (hφc j) (aDX j).2.2)
theorem sTM
    {p : ℝ≥0∞} (hp : 1 ≤ p) (bHW : p ≠ ⊤)
    {u : Plane → ℝ} {du : Fin 2 → Plane → ℝ}
    (hu : Ql u) (huc : Qi u)
    (hdu : ∀ i, MemLp (du i) p volume)
    (aaj : ∀ i, aaK i (du i) u univ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (k : Fin 2) (h : ℝ), eLpNorm (oI k h u) p volume ≤ C := by
  obtain ⟨ε, hε, bEN, aDX⟩ := kNt isOpen_univ hu huc (subset_univ _)
  let φ : ℕ → Plane → ℝ := fun j => aI1 (hε j) u
  let d (j : ℕ) (i : Fin 2) (x : Plane) := fderiv ℝ (φ j) x (EuclideanSpace.single i 1)
  have hφ (j) : Qg ℝ ∞ (φ j) := (aDX j).1
  have hdc (j) (i : Fin 2) : Ql (d j i) :=
    ((hφ j).continuous_fderiv (by simp)).clm_apply continuous_const
  have a6o (i : Fin 2) : Tendsto (fun j => eLpNorm (d j i - du i) p volume) atTop (𝓝 0) :=
    ji2 hε bEN hp bHW hu.locallyIntegrable (hdu i) (aaj i)
  have hdb : ∀ᶠ j in atTop, ∀ i : Fin 2,
      eLpNorm (d j i) p volume ≤ 1 + eLpNorm (du i) p volume := by
    apply eventually_all.mpr
    intro i
    filter_upwards [(a6o i).eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))] with j hj
    calc
      _ = eLpNorm ((d j i - du i) + du i) p volume := by rw [sub_add_cancel]
      _ ≤ eLpNorm (d j i - du i) p volume + eLpNorm (du i) p volume :=
        eLpNorm_add_le ((hdc j i).aestronglyMeasurable.sub (hdu i).1) (hdu i).1 hp
      _ ≤ 1 + eLpNorm (du i) p volume := add_le_add hj.le le_rfl
  let C := (1 + eLpNorm (du 0) p volume) + (1 + eLpNorm (du 1) p volume)
  have hC : C < ⊤ := by
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨by simp, (hdu 0).2⟩,
      ENNReal.add_lt_top.mpr ⟨by simp, (hdu 1).2⟩⟩
  have hL (L : Plane →L[ℝ] ℝ) :
      ‖L‖ ≤ |L (EuclideanSpace.single 0 1)| + |L (EuclideanSpace.single 1 1)| := by
    have hsq := (EuclideanSpace.basisFun (Fin 2) ℝ).norm_dual L
    simp only [Fin.sum_univ_two, EuclideanSpace.basisFun_apply] at hsq
    nlinarith [abs_nonneg (L (EuclideanSpace.single 0 1)),
      abs_nonneg (L (EuclideanSpace.single 1 1)), sq_abs (L (EuclideanSpace.single 0 1)),
      sq_abs (L (EuclideanSpace.single 1 1)), norm_nonneg L]
  have oR : ∀ᶠ j in atTop, eLpNorm (fun x => ‖fderiv ℝ (φ j) x‖) p volume ≤ C := by
    filter_upwards [hdb] with j hj
    calc
      _ ≤ eLpNorm (fun x => ‖d j 0 x‖ + ‖d j 1 x‖) p volume := by
        apply eLpNorm_mono
        intro x
        rw [norm_norm, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        simpa only [d, Real.norm_eq_abs] using hL (fderiv ℝ (φ j) x)
      _ ≤ eLpNorm (d j 0) p volume + eLpNorm (d j 1) p volume := by
        simpa only [Pi.add_def, eLpNorm_norm] using
          eLpNorm_add_le (hdc j 0).norm.aestronglyMeasurable (hdc j 1).norm.aestronglyMeasurable hp
      _ ≤ C := add_le_add (hj 0) (hj 1)
  refine ⟨C, hC, fun k h => ?_⟩
  by_cases hh : h = 0
  · simp [hh]
  have hbound : ∀ᶠ j in atTop, eLpNorm (oI k h (φ j)) p volume ≤ C := by
    filter_upwards [oR] with j hj
    have ht := ji4 hp bHW (hφ j)
      ((-h) • EuclideanSpace.single k 1)
    have he : (fun x => φ j x - φ j (x - (-h) • EuclideanSpace.single k 1)) =
        (-h) • oI k h (φ j) := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, neg_smul, sub_neg_eq_add,
        a3Y k hh]
      field_simp
      ring
    rw [he, eLpNorm_const_smul] at ht
    have ht' : ENNReal.ofReal |h| * eLpNorm (oI k h (φ j)) p volume ≤
        ENNReal.ofReal |h| * eLpNorm (fun x => ‖fderiv ℝ (φ j) x‖) p volume := by
      simpa only [norm_smul, norm_neg, Real.norm_eq_abs, PiLp.norm_single,
        norm_one, mul_one, enorm_neg, ← ofReal_norm] using ht
    exact ((ENNReal.mul_le_mul_iff_right
      (ENNReal.ofReal_pos.mpr (abs_pos.mpr hh)).ne' ENNReal.ofReal_ne_top).mp ht').trans hj
  apply Lp.eLpNorm_le_of_ae_tendsto hbound
    (fun j => (faI k h (hφ j).continuous).aestronglyMeasurable)
  have ht := (kNs hu huc hε bEN).tendsto_at
  exact Eventually.of_forall fun x => by
    simp only [a3Y k hh]
    exact ((ht _).sub (ht _)).div_const h
theorem sTO
    {O : Set Plane} (hO : IsOpen O) {p : ℝ} (hp : 1 < p)
    {u ξ : Plane → ℝ} {du : Fin 2 → Plane → ℝ}
    (hu : Qw u O) (hup : MemLp u (ENNReal.ofReal p) (volume.restrict O))
    (hdu : ∀ i, MemLp (du i) (ENNReal.ofReal p) (volume.restrict O))
    (aaj : ∀ i, aaK i (du i) u O)
    (hξ : Qg ℝ ∞ ξ) (hξc : Qi ξ) (hξO : tsupport ξ ⊆ O) :
    Ql (fun x => ξ x * u x) ∧ Qi (fun x => ξ x * u x) ∧
      MemLp (fun x => ξ x * u x) (ENNReal.ofReal p) volume ∧
      ∀ i, MemLp (fun x => ξ x * du i x +
          fderiv ℝ ξ x (EuclideanSpace.single i 1) * u x) (ENNReal.ofReal p) volume ∧
        aaK i
          (fun x => ξ x * du i x + fderiv ℝ ξ x (EuclideanSpace.single i 1) * u x)
          (fun x => ξ x * u x) univ := by
  classical
  let v (x : Plane) := ξ x * u x
  let dv (i : Fin 2) (x : Plane) :=
    ξ x * du i x + fderiv ℝ ξ x (EuclideanSpace.single i 1) * u x
  have hvO : tsupport v ⊆ O := tsupport_mul_subset_left.trans hξO
  have hv : Ql v :=
    (hξ.continuous.continuousOn.mul hu).continuous_of_tsupport_subset hO hvO
  have hvc : Qi v := hξc.mul_right
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (le_of_lt hp)
  have sUS : MemLp ξ ⊤ (volume.restrict O) :=
    (hξ.continuous.memLp_of_hasCompactSupport hξc).restrict O
  have hdv (i : Fin 2) : MemLp (dv i) (ENNReal.ofReal p) (volume.restrict O) := by
    have hdξ : MemLp (fun x => fderiv ℝ ξ x (EuclideanSpace.single i 1)) ⊤
        (volume.restrict O) :=
      (((hξ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hξc.fderiv_apply (𝕜 := ℝ) _)).restrict O
    exact ((hdu i).mul' sUS).add (hup.mul' hdξ)
  let hw : aLN (ENNReal.ofReal p) v O :=
    { memLp := (hv.memLp_of_hasCompactSupport hvc).restrict O
      ak8 := fun x => WithLp.toLp 2 (fun i => dv i x)
      aJC := hdv
      aWg := fun i => (aaj i).bVZ hO hξ
        (hup.locallyIntegrable hp1) ((hdu i).locallyIntegrable hp1) }
  have hw0 := ji5 hO hp
    (show awB (ENNReal.ofReal p) v O from
      ⟨hw.memLp, fun i => ⟨dv i, hdv i, hw.aWg i⟩⟩) hvc hvO
  let hext := eIX hO hp hw0 hw
  have sUT : O.indicator v = v := by
    exact indicator_eq_self.mpr (subset_tsupport v |>.trans hvO)
  have nXa (i : Fin 2) : O.indicator (dv i) = dv i := by
    apply indicator_eq_self.mpr
    intro x hx
    by_contra xQ
    have hξ0 : ξ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => xQ (hξO h))
    have sUU : fderiv ℝ ξ x (EuclideanSpace.single i 1) = 0 :=
      image_eq_zero_of_notMem_tsupport
        (f := fun y => fderiv ℝ ξ y (EuclideanSpace.single i 1)) (fun h => xQ
        (((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1 : ℝ))).trans hξO) h))
    exact hx (by simp only [dv, hξ0, sUU, zero_mul, add_zero])
  refine ⟨hv, hvc, hv.memLp_of_hasCompactSupport hvc, fun i => ⟨?_, ?_⟩⟩
  · simpa only [hext, eIX, PiLp.toLp_apply, hw,
      nXa, Measure.restrict_univ] using hext.aJC i
  · simpa only [hext, eIX, PiLp.toLp_apply, hw,
      nXa, sUT] using hext.aWg i
theorem sTP {O : Set Plane} (hO : IsOpen O)
    {u v : Plane → ℝ} {i : Fin 2}
    (hu : LocallyIntegrable u (volume.restrict O))
    (aaj : aaK i v u O) (c : ℝ) :
    aaK i v (fun x => u x - c) O := by
  intro phi jw hc hsupport
  have hderiv := (jw.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))
  have nXb := hc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ))
  have hui : Integrable (fun x => u x * fderiv ℝ phi x (EuclideanSpace.single i 1))
      (volume.restrict O) := by
    simpa only [smul_eq_mul] using
      hu.integrable_smul_right_of_hasCompactSupport hderiv nXb
  have hci : Integrable (fun x => c * fderiv ℝ phi x (EuclideanSpace.single i 1))
      (volume.restrict O) :=
    ((continuous_const.mul hderiv).integrable_of_hasCompactSupport nXb.mul_left).restrict
  have hconst := aaK.of_contDiff hO
    (i := i) (contDiff_const : Qg ℝ 1 (fun _ : Plane => c))
      phi jw hc hsupport
  simp only [fderiv_const_apply, zero_apply, zero_mul, integral_zero,
    neg_zero] at hconst
  simp_rw [sub_mul]
  rw [integral_sub hui hci, hconst, sub_zero]
  exact aaj phi jw hc hsupport
def aVq {m : ℕ} (a : Fin m) (i : Fin 2) :
    Qa ℝ (Fin m) × Qa ℝ (Fin m) :=
  if i = 0 then (EuclideanSpace.single a 1, 0) else (0, EuclideanSpace.single a 1)
theorem g9L {m : ℕ}
    (L : Qa ℝ (Fin m) →L[ℝ] ℝ) (v : Qa ℝ (Fin m)) :
    (∑ a : Fin m, L (EuclideanSpace.single a 1) * v a) = L v := by
  have hv : (∑ a : Fin m, v a • EuclideanSpace.single a (1 : ℝ)) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr v
  rw [← hv]
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [hv]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _
theorem jiF {m : ℕ}
    (L : (Qa ℝ (Fin m) × Qa ℝ (Fin m)) →L[ℝ] ℝ)
    (v : Fin 2 → Qa ℝ (Fin m)) :
    (∑ a : Fin m, ∑ i : Fin 2, L (aVq a i) * v i a) = L (v 0, v 1) := by
  simp only [Fin.sum_univ_two, Finset.sum_add_distrib, aVq, ↓reduceIte, one_ne_zero]
  have h0 := g9L
    (L.comp (ContinuousLinearMap.inl ℝ _ _)) (v 0)
  have h1 := g9L
    (L.comp (ContinuousLinearMap.inr ℝ _ _)) (v 1)
  change (∑ a : Fin m, L (EuclideanSpace.single a 1, 0) * v 0 a) = L (v 0, 0) at h0
  change (∑ a : Fin m, L (0, EuclideanSpace.single a 1) * v 1 a) = L (0, v 1) at h1
  rw [h0, h1, ← map_add]
  simp only [Prod.mk_add_mk, add_zero, zero_add]
namespace bsC
variable {m : ℕ} {u : aW → Qa ℝ (Fin m)}
  {V : Fin 2 → aW → Qa ℝ (Fin m)} {center : aW} {R : ℝ}
def cOV (S : bsC u V center R)
    (a : Fin m) (i : Fin 2) (x : aW) : ℝ :=
  S.asX (x, u x) (V 0 x, V 1 x) (aVq a i)
def cYu (S : bsC u V center R)
    (a : Fin m) (x : aW) : ℝ :=
  S.source (x, u x) (V 0 x, V 1 x) (EuclideanSpace.single a 1)
theorem aKG (S : bsC u V center R)
    {x : aW} (hx : x ∈ Metric.closedBall center R) :
    (x, u x) ∈ Metric.closedBall center R ×ˢ
      Metric.closedBall (u center) S.cky := by
  exact ⟨hx, (Metric.closedBall_subset_closedBall (by linarith [S.nWK]))
    (Metric.ball_subset_closedBall (S.b9b hx))⟩
theorem sUV (S : bsC u V center R) :
    let mu := volume.restrict (Metric.ball center R)
    MemLp (fun x => S.asX (x, u x) (V 0 x, V 1 x)) 2 mu ∧
      Integrable (fun x => S.source (x, u x) (V 0 x, V 1 x)) mu := by
  classical
  let E := EuclideanSpace ℝ (Fin m)
  let mu := volume.restrict (Metric.ball center R)
  let K := (Metric.closedBall center R ×ˢ Metric.closedBall (u center) S.cky) ×ˢ
    (univ : Set (E × E))
  have hK : MeasurableSet K :=
    (measurableSet_closedBall.prod measurableSet_closedBall).prod MeasurableSet.univ
  let q (x : aW) := (V 0 x, V 1 x)
  let z (x : aW) := ((x, u x), q x)
  have hq : MemLp q 2 mu := memLp_prod_iff.mpr ⟨S.bgN 0, S.bgN 1⟩
  have hz : AEMeasurable z mu :=
    (measurable_id.aemeasurable.prodMk S.bHT.1.aemeasurable).prodMk
      hq.1.aemeasurable
  have hzK : ∀ᵐ x ∂mu, z x ∈ K := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact ⟨S.aKG (Metric.ball_subset_closedBall hx), mem_univ _⟩
  have hAF : Measurable (K.indicator (fun z => S.asX z.1 z.2)) := by
    convert S.asX_continuous.measurable_piecewise (continuousOn_const (c := 0)) hK using 1
    funext z
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz, piecewise_eq_of_mem _ _ _ hz]
    · rw [indicator_of_notMem hz, piecewise_eq_of_notMem _ _ _ hz]
  have hAB : Measurable (K.indicator (fun z => S.source z.1 z.2)) := by
    convert S.en7.measurable_piecewise (continuousOn_const (c := 0)) hK using 1
    funext z
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz, piecewise_eq_of_mem _ _ _ hz]
    · rw [indicator_of_notMem hz, piecewise_eq_of_notMem _ _ _ hz]
  have hF : AEStronglyMeasurable (fun x => S.asX (x, u x) (q x)) mu := by
    apply (hAF.comp_aemeasurable hz).aestronglyMeasurable.congr
    filter_upwards [hzK] with x hx
    exact indicator_of_mem hx _
  have hB : AEStronglyMeasurable (fun x => S.source (x, u x) (q x)) mu := by
    apply (hAB.comp_aemeasurable hz).aestronglyMeasurable.congr
    filter_upwards [hzK] with x hx
    exact indicator_of_mem hx _
  let : IsFiniteMeasure mu := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have gnK : MemLp (fun x => S.constant * (1 + ‖q x‖)) 2 mu :=
    ((memLp_const (1 : ℝ)).add hq.norm).const_mul S.constant
  have hsq : MemLp (fun x => ‖q x‖ ^ 2) 1 mu := by
    simpa only [pow_two] using hq.norm.mul' hq.norm
  have sUW : MemLp (fun x => S.constant * (1 + ‖q x‖ ^ 2)) 1 mu :=
    ((memLp_const (1 : ℝ)).add hsq).const_mul S.constant
  refine ⟨gnK.mono' hF ?_, memLp_one_iff_integrable.mp (sUW.mono' hB ?_)⟩
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact S.asX_bound _ (S.aKG (Metric.ball_subset_closedBall hx)) _
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact S.g9M _ (S.aKG (Metric.ball_subset_closedBall hx)) _
theorem gnr (S : bsC u V center R) :
    let mu := volume.restrict (Metric.ball center R)
    (∀ a i, MemLp (S.cOV a i) 2 mu) ∧
      ∀ a, Integrable (S.cYu a) mu := by
  obtain ⟨hF, hB⟩ := S.sUV
  refine ⟨fun a i => ?_, fun a => ?_⟩
  · exact (ContinuousLinearMap.apply ℝ ℝ (aVq a i)).comp_memLp' hF
  · exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a (1 : ℝ))).integrable_comp hB
theorem gnp (S : bsC u V center R) (a : Fin m)
    {phi : aW → ℝ} (jw : Qg ℝ ∞ phi) (hc : Qi phi)
    (hs : tsupport phi ⊆ Metric.ball center R) :
    (∫ x in Metric.ball center R, ∑ i : Fin 2,
      S.cOV a i x * fderiv ℝ phi x (EuclideanSpace.single i 1)) =
      ∫ x in Metric.ball center R, S.cYu a x * phi x := by
  let eta (x : aW) := phi x • EuclideanSpace.single a (1 : ℝ)
  have jh : Qg ℝ ∞ eta := jw.smul contDiff_const
  have hD (x : aW) (i : Fin 2) :
      fderiv ℝ eta x (EuclideanSpace.single i 1) =
        fderiv ℝ phi x (EuclideanSpace.single i 1) • EuclideanSpace.single a (1 : ℝ) := by
    rw [((jw.differentiable (by simp) x).hasFDerivAt.smul_const
      (EuclideanSpace.single a (1 : ℝ))).fderiv]
    rfl
  have hp (x : aW) :
      (fderiv ℝ eta x (EuclideanSpace.single 0 1),
        fderiv ℝ eta x (EuclideanSpace.single 1 1)) =
      fderiv ℝ phi x (EuclideanSpace.single 0 1) • aVq a 0 +
        fderiv ℝ phi x (EuclideanSpace.single 1 1) • aVq a 1 := by
    rw [hD, hD]
    simp [aVq]
  have heq := S.equation eta jh hc.smul_right
    ((tsupport_smul_subset_left _ _).trans hs)
  simpa only [hp, map_add, map_smul, smul_eq_mul, eta, cOV, cYu,
    Fin.sum_univ_two, mul_comm] using heq
theorem gnq (S : bsC u V center R)
    {r : ℝ} (hrR : r ≤ R) (a : Fin m)
    {phi : aW → ℝ} (jw : Qg ℝ ∞ phi) (hc : Qi phi)
    (hs : tsupport phi ⊆ Metric.ball center r) :
    (∫ x, ∑ i : Fin 2, (Metric.ball center r).indicator (S.cOV a i) x *
      fderiv ℝ phi x (EuclideanSpace.single i 1)) =
      ∫ x, (Metric.ball center r).indicator (S.cYu a) x * phi x := by
  classical
  have hsub := Metric.ball_subset_ball (x := center) hrR
  have heq := S.gnp a jw hc (hs.trans hsub)
  have hD (x : aW) (hx : x ∉ Metric.ball center r) (i : Fin 2) :
      fderiv ℝ phi x (EuclideanSpace.single i 1) = 0 :=
    image_eq_zero_of_notMem_tsupport
      (f := fun y => fderiv ℝ phi y (EuclideanSpace.single i 1))
      (fun h => hx (hs (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1) h)))
  have hp (x : aW) (hx : x ∉ Metric.ball center r) : phi x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hsub
      (fun x hx => by simp only [hD x hx.2, mul_zero, Finset.sum_const_zero]),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hsub
      (fun x hx => by rw [hp x hx.2, mul_zero])] at heq
  have hleft : (fun x => ∑ i : Fin 2,
      (Metric.ball center r).indicator (S.cOV a i) x *
        fderiv ℝ phi x (EuclideanSpace.single i 1)) =
      (Metric.ball center r).indicator (fun x => ∑ i : Fin 2,
        S.cOV a i x * fderiv ℝ phi x (EuclideanSpace.single i 1)) := by
    funext x
    by_cases hx : x ∈ Metric.ball center r <;> simp [hx]
  have hright : (fun x => (Metric.ball center r).indicator (S.cYu a) x * phi x) =
      (Metric.ball center r).indicator (fun x => S.cYu a x * phi x) := by
    funext x
    by_cases hx : x ∈ Metric.ball center r <;> simp [hx]
  rw [hleft, hright, integral_indicator measurableSet_ball, integral_indicator measurableSet_ball]
  exact heq
end bsC
end PoincareMT.q6
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.q6
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem nVi (D : aO g) {q : M → ℝ}
    (hq : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ q) (ε : ℝ) (x : M)
    (hpos : 0 < q x + ε) :
    D.laplacian (fun y => Real.log (q y + ε)) x =
      D.laplacian q x / (q x + ε) - M04.aOX g q x / (q x + ε) ^ 2 := by
  let φ : ℝ → ℝ := fun t => Real.log (t + ε)
  have hφ : Qt ℝ ∞ φ (Ioi (-ε)) := by
    intro t ht
    change -ε < t at ht
    exact ((contDiffAt_id.add contDiffAt_const).log (by dsimp; linarith)).contDiffWithinAt
  have fO {t : ℝ} (ht : -ε < t) : deriv φ t = (t + ε)⁻¹ := by
    have h := ((hasDerivAt_id t).add_const ε).log (by linarith : t + ε ≠ 0)
    simpa [φ] using h.deriv
  have sP4 : deriv φ =ᶠ[𝓝 (q x)] fun t => (t + ε)⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds (by change -ε < q x; linarith : q x ∈ Ioi (-ε))]
      with t ht
    exact fO ht
  have kJ : deriv (deriv φ) (q x) = -(1 / (q x + ε) ^ 2) := by
    rw [sP4.deriv_eq]
    convert! (((hasDerivAt_id (q x)).add_const ε).inv hpos.ne').deriv using 1
    simp only [neg_div, id_eq]
  have h := sO2 D hq isOpen_Ioi hφ
    (by change -ε < q x; linarith : q x ∈ Ioi (-ε))
  rw [fO (by linarith), kJ] at h
  simpa only [φ, div_eq_mul_inv, one_mul, mul_one, neg_mul, sub_eq_add_neg, mul_comm] using h
theorem sP5 (D : aO g) {q k : M → ℝ}
    (hq : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ q) (hnonneg : ∀ x, 0 ≤ q x)
    (hreg : ∀ x, 0 < q x →
      M04.aOX g q x / q x + 2 * q x - 2 * q x * k x ≤ D.laplacian q x)
    {ε : ℝ} (he : 0 < ε) (x : M) :
    2 * q x / (q x + ε) - 2 * q x * k x / (q x + ε) ≤
      D.laplacian (fun y => Real.log (q y + ε)) x := by
  by_cases hx : 0 < q x
  · rw [nVi D hq ε x (add_pos hx he)]
    exact nUX hx he
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hreg x hx)
  · have hz : q x = 0 := le_antisymm (le_of_not_gt hx) (hnonneg x)
    have hlog : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => Real.log (q y + ε)) := by
      intro y
      exact (Real.contDiffAt_log.mpr
        (add_pos_of_nonneg_of_pos (hnonneg y) he).ne').contMDiffAt.comp y
        ((hq y).add contMDiffAt_const)
    have hmin : IsLocalMin (fun y => Real.log (q y + ε)) x := by
      apply Eventually.of_forall
      intro y
      dsimp
      rw [hz, zero_add]
      exact Real.strictMonoOn_log.monotoneOn he
        (add_pos_of_nonneg_of_pos (hnonneg y) he)
        (le_add_of_nonneg_left (hnonneg y))
    simpa only [hz, mul_zero, zero_mul, zero_div, sub_self] using
      D.laplacian_nonneg_of_isLocalMin (hlog x) hmin
end PoincareMT.q6
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.akh
open aOe ah8
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem sBc
    (D : aO g) {q : ℝ → M} {I : Set ℝ} {b : ℝ}
    (hb : 0 < b) (hI : IsOpen I)
    (hq : Qh 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I) (hsub : Icc 0 b ⊆ I)
    (ow : g.og q I)
    (hunit : g.inner (q 0)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 0 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 0 1) = 1)
    (J : (t : ℝ) → Qc (𝓡 n) (q t))
    (hJ : ∀ t ∈ I, Qj ℝ ∞ (af5 q (q t) J) t)
    (hjac : ∀ t ∈ Icc 0 b,
      afs g q (afs g q J 1) 1 t =
        -D.curvature (q t) (J t)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1))
    (hsec : ∀ t ∈ Icc 0 b, ∀ u v : Qc (𝓡 n) (q t),
      g.inner (q t) u u * g.inner (q t) v v - (g.inner (q t) u v) ^ 2 ≠ 0 →
        D.oH (q t) u v = 1)
    (hJ0 : J 0 = 0)
    (hnormal : g.inner (q 0) (afs g q J 1 0)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 0 1) = 0) {t : ℝ} (ht : t ∈ Icc 0 b) :
    g.inner (q t) (J t) (J t) = Real.sin t ^ 2 *
      g.inner (q 0) (afs g q J 1 0)
        (afs g q J 1 0) := by
  obtain ⟨P, _, _, hpair, oA, _⟩ := sBd D
    hb hI hq hsub (fun s => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q s 1) J
    (fun s hs => RiemannianMetric.g7x hI hq hs
      (mem_extChartAt_source _))
    (fun s hs => ow.kIb hI hq (hsub hs))
    hunit hJ hjac hsec hJ0 hnormal
  rw [oA t ht]
  simp only [map_smul, smul_apply, smul_eq_mul, hpair t ht]
  ring
end PoincareMT.akh
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin (n + 1))) M]
  [Qe (𝓡 (n + 1)) ∞ M]
abbrev aty (f : M → ℝ) :=
  akZ f (⊤ : Opens M) 0
abbrev aFs (f : M → ℝ) : aty f → M :=
  aai f (⊤ : Opens M) 0
theorem sWf
    {g : RiemannianMetric (n + 1) M} {D : aO g}
    {f : M → ℝ} (hf : Qq (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hunit : aJ6 D f) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ (D.gradient f))
    {x : M} (hγ0 : γ 0 = x) :
    Nonempty (aty f) := by
  refine ⟨⟨⟨γ (-f x), Set.mem_univ _⟩, ?_⟩⟩
  simpa using sWa hf hunit hγ hγ0
theorem sWg [T3Space M] [Nonempty M]
    {g : RiemannianMetric (n + 1) M} {D : aO g}
    {f : M → ℝ} (hc : mC g)
    (hf : Qq (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hunit : aJ6 D f) (hzero : aIC D f) :
    Nonempty (aty f) := by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨γ, hγ0, hγ, _, _⟩ := nXG hc hf hunit hzero x
  exact sWf hf hunit hγ hγ0
theorem sWh (f : M → ℝ) :
    Set.range (aFs f) = f ⁻¹' {0} := by
  simpa [aFs] using
    (emw f (⊤ : Opens M) 0)
end PoincareMT.RiemannianMetric
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
omit [T3Space M] in
private theorem sWm
    {D : aO g} {f : M → ℝ}
    (hf : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    Qr (𝓡 n) (𝓡 n) ∞
      (fun y => mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x) y (D.gradient f y)) x := by
  have hs := (Bundle.contMDiffAt_section x).mp (D.aH7 (hf x))
  apply hs.congr_of_eventuallyEq
  filter_upwards [(chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds
    (mem_chart_source _ x)] with y hy
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hy]
  exact Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    (trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x) hy (D.gradient f y)
omit [T3Space M] in
theorem kNN
    {D : aO g} {f : M → ℝ} {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ (D.gradient f)) (p : M) (t : ℝ)
    (hp : γ t ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    Qm (fun u => extChartAt (𝓡 n) p (γ u))
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (γ t) (D.gradient f (γ t))) t := by
  have hc := ((contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞) hp).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have h := hc.comp t (hγ t)
  rw [hasDerivAt_iff_hasFDerivAt, ← hasMFDerivAt_iff_hasFDerivAt]
  apply h.congr_mfderiv
  ext
  exact (congrArg (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (γ t))
    (one_smul ℝ (D.gradient f (γ t)))).trans (one_smul ℝ _).symm
theorem sWk
    {D : aO g} {f : M → ℝ} {Φ : ℝ → M → M}
    (hf : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ x, IsMIntegralCurve (fun t => Φ t x) (D.gradient f))
    (ow : ∀ x, g.og (fun t => Φ t x) univ) :
    Qq (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (fun z : ℝ × M => Φ z.1 z.2) := by
  rintro ⟨t, p⟩
  let c := extChartAt (𝓡 n) p
  let z₀ : ℝ × Qa ℝ (Fin n) := (t, c p)
  let Γ : (ℝ × Qa ℝ (Fin n)) → ℝ → M :=
    fun z u => Φ (z.1 * u) (c.symm z.2)
  have hc : Qr (𝓡 n) (𝓡 n) ∞ c.symm (c p) :=
    (contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 n) (n := ∞) p
      (mem_extChartAt_target p)).contMDiffAt (extChartAt_target_mem_nhds p)
  have hΓ0 : Γ z₀ 0 = p := by simp [Γ, z₀, hΦ0, c]
  have hg : ∀ᶠ z in 𝓝 z₀, g.og (Γ z) univ := by
    filter_upwards [] with z
    exact fun u _ => (ow (c.symm z.2)).comp_mul z.1 u (mem_univ _)
  have hpnt : Qr 𝓘(ℝ, ℝ × Qa ℝ (Fin n)) (𝓡 n) ∞
      (fun z => Γ z 0) z₀ := by
    simpa +instances only [Γ, mul_zero, hΦ0, Function.comp_def] using
      hc.comp z₀ (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd)
  have abx : Qj ℝ ∞
      (fun z => deriv (fun u => extChartAt (𝓡 n) (Γ z₀ 0) (Γ z u)) 0) z₀ := by
    rw [hΓ0]
    have oR : Qj ℝ ∞
        (fun y => mfderiv (𝓡 n) (𝓡 n) c (c.symm y) (D.gradient f (c.symm y))) (c p) := by
      apply contMDiffAt_iff_contDiffAt.mp
      have hs := sWm (D := D) hf p
      have hs' : Qr (𝓡 n) (𝓡 n) ∞
          (fun y => mfderiv (𝓡 n) (𝓡 n) c y (D.gradient f y)) (c.symm (c p)) := by
        simpa only [c, extChartAt_to_inv] using hs
      exact hs'.comp (c p) hc
    have hs : Qj ℝ ∞
        (fun z : ℝ × Qa ℝ (Fin n) =>
          z.1 • mfderiv (𝓡 n) (𝓡 n) c (c.symm z.2) (D.gradient f (c.symm z.2))) z₀ :=
      contDiffAt_fst.smul (oR.comp z₀ contDiffAt_snd)
    apply hs.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (extChartAt_target_mem_nhds (I := 𝓡 n) p)] with z hz
    have hsource : Φ 0 (c.symm z.2) ∈ (chartAt (Qa ℝ (Fin n)) p).source := by
      rw [hΦ0]
      simpa only [c, extChartAt_source] using c.map_target hz
    have hd := kNN (hΦ (c.symm z.2)) p 0 hsource
    rw [hΦ0] at hd
    have hd' : Qm (fun u => c (Φ u (c.symm z.2)))
        (mfderiv (𝓡 n) (𝓡 n) c (c.symm z.2) (D.gradient f (c.symm z.2))) (z.1 * 0) := by
      simpa only [mul_zero] using hd
    have sWn := hd'.scomp 0 ((hasDerivAt_id (0 : ℝ)).const_mul z.1)
    simpa only [Γ, Function.comp_def, mul_one] using sWn.deriv
  have j6 := gnS hg (convex_univ : Convex ℝ (univ : Set ℝ))
    (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) hpnt abx
  have yA : Qr 𝓘(ℝ, ℝ × Qa ℝ (Fin n)) (𝓡 n) ∞
      (fun z => Φ z.1 (c.symm z.2)) z₀ := by
    simpa only [Γ, mul_one] using j6
  have lC : Qr (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, ℝ × Qa ℝ (Fin n)) ∞ (fun z : ℝ × M => (z.1, c z.2)) (t, p) :=
    contMDiffAt_fst.prodMk_space
      ((contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞) (mem_chart_source _ p)).comp
        (t, p) contMDiffAt_snd)
  apply (yA.comp (t, p) lC).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := 𝓡 n) p).mem_nhds (mem_extChartAt_source p))] with z hz
  exact congrArg (Φ z.1) (c.left_inv hz).symm
end PoincareMT.RiemannianMetric
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology Matrix
namespace PoincareMT.RiemannianMetric
variable {S : Type*} [Qb S]
  [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S]
noncomputable def dyh (g : RiemannianMetric 2 S)
    (f : ℝ × ℝ → S) (p : ℝ × ℝ) : ℝ :=
  let u := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f p (1, 0)
  let v := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f p (0, 1)
  Real.sqrt (g.inner (f p) u u * g.inner (f p) v v - (g.inner (f p) u v) ^ 2)
theorem s6O (g : RiemannianMetric 2 S)
    (f : ℝ × ℝ → S) (p : ℝ × ℝ) : 0 ≤ g.dyh f p :=
  Real.sqrt_nonneg _
theorem s6P (g : RiemannianMetric 2 S)
    (f : ℝ × ℝ → S) (p : ℝ × ℝ) (e₁ e₂ : TangentSpace (𝓡 2) (f p))
    (he₁ : g.inner (f p) e₁ e₁ = 1) (he₂ : g.inner (f p) e₂ e₂ = 1)
    (horth : g.inner (f p) e₁ e₂ = 0) :
    g.dyh f p =
      let u := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f p (1, 0)
      let v := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f p (0, 1)
      |g.inner (f p) u e₁ * g.inner (f p) v e₂ -
        g.inner (f p) u e₂ * g.inner (f p) v e₁| := by
  have h := congrArg Real.sqrt (aO.kQk g (f p)
    he₁ he₂ horth (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f p (1, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f p (0, 1)))
  rw [Real.sqrt_sq_eq_abs] at h
  exact h
private noncomputable def boj : Qa ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
private theorem s6Q : MeasurePreserving boj := by
  exact (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
private theorem n2s
    (g : RiemannianMetric 2 S) {f : ℝ × ℝ → S} {x : Qa ℝ (Fin 2)}
    (hf : Qn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (boj x)) :
    g.zR (f ∘ boj) x =
      g.dyh f (boj x) := by
  have hd := mfderiv_comp x hf boj.differentiableAt.mdifferentiableAt
  have hv (w : Qa ℝ (Fin 2)) :
      mfderiv (𝓡 2) (𝓡 2) (f ∘ boj) x w =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (boj x) (boj w) := by
    have h := congrArg (fun L => L w) hd
    simp only [mfderiv_eq_fderiv, boj.fderiv] at h
    exact h
  have h₀ : boj (EuclideanSpace.basisFun (Fin 2) ℝ 0) = (1, 0) := by
    ext <;> simp [boj, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have h₁ : boj (EuclideanSpace.basisFun (Fin 2) ℝ 1) = (0, 1) := by
    ext <;> simp [boj, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  unfold zR dyh
  simp only [Matrix.det_fin_two, Matrix.of_apply, Function.comp_apply]
  dsimp only [TangentSpace] at *
  rw [hv, hv, h₀, h₁]
  let p := boj x
  let u := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f p (1, 0)
  let v := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f p (0, 1)
  change Real.sqrt (g.inner (f p) u u * g.inner (f p) v v -
    g.inner (f p) u v * g.inner (f p) v u) =
    Real.sqrt (g.inner (f p) u u * g.inner (f p) v v - (g.inner (f p) u v) ^ 2)
  rw [g.symm (f p) v u]
  simp only [pow_two]
theorem n2t
    (g : RiemannianMetric 2 S) (f : Qf (ℝ × ℝ) S)
    (hf : Qh 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f f.source)
    (hfi : Qh (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ f.symm f.target) :
    Qw (g.dyh f) f.source := by
  let e := boj.toHomeomorph.toOpenPartialHomeomorph.trans f
  have hes : e.source = boj ⁻¹' f.source := by simp [e]
  have het : e.target = f.target := by simp [e]
  have he : Qh (𝓡 2) (𝓡 2) ∞ e e.source := by
    change ContMDiffOn (𝓡 2) (𝓡 2) ∞ (f ∘ boj) e.source
    exact hf.comp boj.contDiff.contMDiff.contMDiffOn (by
      intro x hx
      exact hes ▸ hx)
  have hei : Qh (𝓡 2) (𝓡 2) ∞ e.symm e.target := by
    change ContMDiffOn (𝓡 2) (𝓡 2) ∞ (boj.symm ∘ f.symm) e.target
    rw [het]
    exact boj.symm.contDiff.contMDiff.comp_contMDiffOn hfi
  have hD : e.MDifferentiable (𝓡 2) (𝓡 2) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hρ : Qw (g.zR e) e.source := by
    intro x hx
    exact (g.aFq
      (he.contMDiffAt (e.open_source.mem_nhds hx))
      (hD.mfderiv_injective hx)).1.continuousAt.continuousWithinAt
  apply (hρ.comp boj.symm.continuous.continuousOn (by
    intro p hp
    simpa [hes] using hp)).congr
  intro p hp
  have h := n2s g (x := boj.symm p)
    (by simpa using ((hf.contMDiffAt (f.open_source.mem_nhds hp)).mdifferentiableAt
      (by simp)))
  simp only [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm
variable [Qk S] [Qs S] [T3Space S]
theorem s6R
    (g : RiemannianMetric 2 S) (f : Qf (ℝ × ℝ) S)
    (hf : Qh 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f f.source)
    (hfi : Qh (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ f.symm f.target)
    {s : Set (ℝ × ℝ)} (hs : Jb s) (hsf : s ⊆ f.source) :
    g.e6 (f '' s) =
      ∫⁻ p in s, ENNReal.ofReal (g.dyh f p) := by
  let e := boj.toHomeomorph.toOpenPartialHomeomorph.trans f
  have hes : e.source = boj ⁻¹' f.source := by
    simp [e]
  have het : e.target = f.target := by
    simp [e]
  have he : Qh (𝓡 2) (𝓡 2) ∞ e e.source := by
    change ContMDiffOn (𝓡 2) (𝓡 2) ∞ (f ∘ boj) e.source
    exact hf.comp boj.contDiff.contMDiff.contMDiffOn (by
      intro x hx
      exact hes ▸ hx)
  have hei : Qh (𝓡 2) (𝓡 2) ∞ e.symm e.target := by
    change ContMDiffOn (𝓡 2) (𝓡 2) ∞ (boj.symm ∘ f.symm) e.target
    rw [het]
    exact boj.symm.contDiff.contMDiff.comp_contMDiffOn hfi
  have hpre : Jb (boj ⁻¹' s) := hs.preimage boj.continuous.measurable
  have hsub : boj ⁻¹' s ⊆ e.source := by
    rw [hes]
    exact preimage_mono hsf
  have himg : e '' (boj ⁻¹' s) = f '' s := by
    change (f ∘ boj) '' (boj ⁻¹' s) = _
    rw [image_comp, image_preimage_eq _ boj.surjective]
  rw [← himg, g.cYg e he hei hpre hsub]
  calc
    _ = ∫⁻ x in boj ⁻¹' s,
        ENNReal.ofReal (g.dyh f (boj x)) := by
      apply setLIntegral_congr_fun hpre
      intro x hx
      exact congrArg ENNReal.ofReal (n2s g
        ((hf.contMDiffAt (f.open_source.mem_nhds (hsf hx))).mdifferentiableAt (by simp)))
    _ = _ := by
      convert s6Q.setLIntegral_comp_preimage_emb
        boj.toHomeomorph.measurableEmbedding
        (fun p => ENNReal.ofReal (g.dyh f p)) s using 1
theorem s6S
    (g : RiemannianMetric 2 S) (f : Qf (ℝ × ℝ) S)
    (hf : Qh 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f f.source)
    (hfi : Qh (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ f.symm f.target) :
    ((g.e6.restrict f.target).map f.symm) =
      (volume.withDensity (fun p => ENNReal.ofReal (g.dyh f p))).restrict
        f.source := by
  ext s hs
  have hm : AEMeasurable f.symm (g.e6.restrict f.target) :=
    f.symm.continuousOn.aemeasurable f.open_target.measurableSet
  have hset : f.symm ⁻¹' s ∩ f.target = f '' (s ∩ f.source) := by
    ext y
    constructor
    · intro hy
      exact ⟨f.symm y, ⟨hy.1, f.map_target hy.2⟩, f.right_inv hy.2⟩
    · rintro ⟨x, ⟨hxs, hxf⟩, rfl⟩
      exact ⟨by simpa only [mem_preimage, f.left_inv hxf], f.map_source hxf⟩
  rw [Measure.map_apply_of_aemeasurable hm hs,
    Measure.restrict_apply' f.open_target.measurableSet, hset,
    g.s6R f hf hfi
      (hs.inter f.open_source.measurableSet) inter_subset_right,
    Measure.restrict_apply hs, withDensity_apply _ (hs.inter f.open_source.measurableSet)]
theorem s6T
    (g : RiemannianMetric 2 S) (f : Qf (ℝ × ℝ) S)
    (hf : Qh 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f f.source)
    (hfi : Qh (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ f.symm f.target)
    {H : S → ℝ} (hH : Qw H f.target)
    {s : Set (ℝ × ℝ)} (hs : Jb s) (hsf : s ⊆ f.source) :
    (∫ x in f '' s, H x ∂g.e6) =
      ∫ p in s, H (f p) * g.dyh f p := by
  have hmap := g.s6S f hf hfi
  have hc : Qw (fun p => H (f p)) f.source :=
    hH.comp f.continuousOn f.mapsTo
  have hm : AEStronglyMeasurable (fun p => H (f p))
      ((g.e6.restrict f.target).map f.symm) := by
    rw [hmap]
    exact hc.aestronglyMeasurable f.open_source.measurableSet
  have hi := setIntegral_map hs hm
    (f.symm.continuousOn.aemeasurable f.open_target.measurableSet)
  have hset : f.symm ⁻¹' s ∩ f.target = f '' s := by
    ext x
    constructor
    · intro hx
      exact ⟨f.symm x, hx.1, f.right_inv hx.2⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨by simpa only [mem_preimage, f.left_inv (hsf hp)], f.map_source (hsf hp)⟩
  rw [hmap, Measure.restrict_restrict_of_subset hsf,
    Measure.restrict_restrict' f.open_target.measurableSet, hset] at hi
  have hid : (∫ x in f '' s, H (f (f.symm x)) ∂g.e6) =
      ∫ x in f '' s, H x ∂g.e6 := by
    apply integral_congr_ae
    apply ae_restrict_of_ae_restrict_of_subset (image_subset_iff.mpr
      (fun p hp => f.map_source (hsf hp)))
    filter_upwards [ae_restrict_mem f.open_target.measurableSet] with x hx
    rw [f.right_inv hx]
  rw [hid] at hi
  rw [← hi]
  have kQl := setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    (μ := volume) (f := fun p => ENNReal.ofReal (g.dyh f p)) (s := s)
    ((ENNReal.continuous_ofReal.comp_continuousOn
      ((g.n2t f hf hfi).mono hsf)).aemeasurable hs)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) (fun p => H (f p)) hs
  rw [kQl]
  apply setIntegral_congr_fun hs
  intro p hp
  simp only [ENNReal.toReal_ofReal (g.s6O f p), smul_eq_mul, mul_comm]
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency true
open Set MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qb S] [Qk S] [Qs S]
  [T3Space S] [Qd (Qa ℝ (Fin 2)) S]
  [Qe (𝓡 2) ∞ S]
theorem aVx.tf4
    (e : aVx S) (g : RiemannianMetric 2 S) :
    g.e6 (e.map '' Icc (0 : ℝ) 1) = 0 :=
  g.tf5 e.smooth
omit [Qk S] [Qs S] [T3Space S] in
theorem auq.fF9 (f : auq S) : Qp f.carrier := by
  rw [f.bOw]
  exact f.hw7.image_of_continuousOn f.smooth.continuousOn
theorem auq.kRc
    (f : auq S) (g : RiemannianMetric 2 S) :
    g.e6 (frontier f.carrier) = 0 := by
  rw [f.bLg]
  exact measure_iUnion_null fun i => (f.boundary i).tf4 g
namespace n69
end n69
end PoincareMT.Topology.Surface
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
variable {S : Type*} [Qb S]
  [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S]
theorem goV
    (g : RiemannianMetric 2 S) (x : S) {e₁ e₂ : Qc (𝓡 2) x}
    (he₁ : g.inner x e₁ e₁ = 1) (he₂ : g.inner x e₂ e₂ = 1)
    (horth : g.inner x e₁ e₂ = 0) (v : Qc (𝓡 2) x) :
    g.inner x v v = (g.inner x v e₁) ^ 2 + (g.inner x v e₂) ^ 2 := by
  have h := aO.kQk g x he₁ he₂ horth v e₁
  simp only [he₁, horth, mul_one, mul_zero, zero_sub, neg_sq] at h
  linarith
theorem enU
    (g : RiemannianMetric 2 S) (x : S) {e₁ e₂ : Qc (𝓡 2) x}
    (he₁ : g.inner x e₁ e₁ = 1) (he₂ : g.inner x e₂ e₂ = 1)
    (horth : g.inner x e₁ e₂ = 0) (v : Qc (𝓡 2) x) :
    v = g.inner x v e₁ • e₁ + g.inner x v e₂ • e₂ := by
  let : Bundle.RiemannianBundle (Qc (𝓡 2) : S → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let r := v - (g.inner x v e₁ • e₁ + g.inner x v e₂ • e₂)
  have cyR : g.inner x e₂ e₁ = 0 := by rw [g.symm]; exact horth
  have hr₁ : g.inner x r e₁ = 0 := by
    simp [r, he₁, cyR]
  have hr₂ : g.inner x r e₂ = 0 := by
    simp [r, he₂, horth]
  have hr : g.inner x r r = 0 := by
    rw [g.goV x he₁ he₂ horth r, hr₁, hr₂]
    norm_num
  have hz : r = 0 := inner_self_eq_zero.mp hr
  exact sub_eq_zero.mp hz
theorem sOk
    (g : RiemannianMetric 2 S) (x : S) {e₁ e₂ : Qc (𝓡 2) x}
    (he₁ : g.inner x e₁ e₁ = 1) (he₂ : g.inner x e₂ e₂ = 1)
    (horth : g.inner x e₁ e₂ = 0) (v w : Qc (𝓡 2) x) :
    g.inner x v w = g.inner x v e₁ * g.inner x w e₁ +
      g.inner x v e₂ * g.inner x w e₂ := by
  conv_lhs => rw [g.enU x he₁ he₂ horth w]
  simp only [map_add, map_smul, smul_eq_mul]
  ring
theorem s61
    (g : RiemannianMetric 2 S) (x : S) {e₁ e₂ X Y : Qc (𝓡 2) x}
    (he₁ : g.inner x e₁ e₁ = 1) (horth : g.inner x e₁ e₂ = 0)
    (aRQ : e₁ = (Real.sqrt (g.inner x X X))⁻¹ • X)
    (hdet : 0 < g.inner x X e₁ * g.inner x Y e₂ -
      g.inner x X e₂ * g.inner x Y e₁) :
    0 < Real.sqrt (g.inner x X X) ∧
      X = Real.sqrt (g.inner x X X) • e₁ ∧
      g.inner x X e₂ = 0 ∧ 0 < g.inner x Y e₂ := by
  let : Bundle.RiemannianBundle (Qc (𝓡 2) : S → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have eoB : X ≠ 0 := by intro hz; simp [hz] at hdet
  have hs : 0 < Real.sqrt (g.inner x X X) :=
    Real.sqrt_pos.mpr (real_inner_self_pos.mpr eoB)
  have bLc : X = Real.sqrt (g.inner x X X) • e₁ := by
    rw [aRQ]
    simp [smul_smul, hs.ne']
  have hX₁ : g.inner x X e₁ = Real.sqrt (g.inner x X X) := by
    conv_lhs => rw [bLc]
    simp only [map_smul, smul_apply, smul_eq_mul, he₁, mul_one]
  have hX₂ : g.inner x X e₂ = 0 := by
    rw [bLc]
    simp only [map_smul, smul_apply, smul_eq_mul, horth, mul_zero]
  rw [hX₁, hX₂, zero_mul, sub_zero] at hdet
  exact ⟨hs, bLc, hX₂, (mul_pos_iff_of_pos_left hs).mp hdet⟩
end PoincareMT.RiemannianMetric
end
section
open Set Filter
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.Curves Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface
theorem jmi
    {M : Type*} [Qb M]
    (C : Qf (Qa ℝ (Fin 2)) M)
    (L : Qa ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ)) (A : Set M)
    (z : Qa ℝ (Fin 2)) :
    z ∈ C.symm '' A ↔ m8.symm (L z) ∈ (cy1 C L).symm '' A := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, h⟩
    refine ⟨x, hx, ?_⟩
    exact L.injective (m8.symm.injective h)
namespace afO.aE6.azF
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {D : afO (M := M)} {e : D.ajr} {R : D.regions}
  {C : Qf (Qa ℝ (Fin 2)) M} {a b : ℝ}
  {G : D.aE6 e R C a b} {ua wa ub wb : ℝ}
  {P : aF9 G.lower (G.parameter a) (G.parameter b) ua wa ub wb}
  {δ ra rb : ℝ} (B : G.azF P δ ra rb)
noncomputable def aLQ (right : Bool) : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  (B.faces.cYX right).comp
    (G.frame.trans m8.symm).toContinuousLinearMap.toLinearMap.toAffineMap
noncomputable def aVv (right : Bool) : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  (B.faces.crG (if right then B.faces.agp else B.faces.agr)).comp
    (G.frame.trans m8.symm).toContinuousLinearMap.toLinearMap.toAffineMap
theorem eJT (right : Bool) (v : Qa ℝ (Fin 2)) :
    (B.aLQ right).linear v =
      if right then wb * (G.frame v).1 - ub * (G.frame v).2
      else -(wa * (G.frame v).1 - ua * (G.frame v).2) := by
  cases right <;> simp [aLQ, ajc.cYX,
    cPr]
theorem kQI (hab : a ≤ b) :
    B.aLQ false (C.symm ((D.edge e.1 e.2).map a)) = 0 := by
  have hbase := G.cYV a (G.bEW (left_mem_Icc.mpr hab))
  change -(wa * ((G.frame (C.symm ((D.edge e.1 e.2).map a))).1 - G.parameter a) -
    ua * ((G.frame (C.symm ((D.edge e.1 e.2).map a))).2 - G.lower (G.parameter a))) = 0
  rw [hbase]
  simp
theorem n3F (hab : a ≤ b) :
    B.aLQ true (C.symm ((D.edge e.1 e.2).map b)) = 0 := by
  have hbase := G.cYV b (G.bEW (right_mem_Icc.mpr hab))
  change wb * ((G.frame (C.symm ((D.edge e.1 e.2).map b))).1 - G.parameter b) -
    ub * ((G.frame (C.symm ((D.edge e.1 e.2).map b))).2 - G.lower (G.parameter b)) = 0
  rw [hbase]
  simp
theorem ho9 (hab : a ≤ b) :
    m8.symm (G.frame
      (C.symm ((D.edge e.1 e.2).map a) + ra • G.frame.symm (ua, wa))) = B.faces.cPi 0 := by
  have hbase := G.cYV a (G.bEW (left_mem_Icc.mpr hab))
  apply m8.injective
  rw [m8.apply_symm_apply]
  change G.frame (C.symm ((D.edge e.1 e.2).map a) + ra • G.frame.symm (ua, wa)) =
    (B.faces.interface.cut 0,
      G.lower (B.faces.interface.cut 0) + B.faces.interface.height 0)
  rw [B.faces.interface.hv7, map_add, map_smul, G.frame.apply_symm_apply, hbase]
  ext <;> simp [smul_eq_mul]
theorem hp5 (hab : a ≤ b) :
    m8.symm (G.frame
      (C.symm ((D.edge e.1 e.2).map b) + rb • G.frame.symm (ub, wb))) =
        B.faces.cPi (Fin.last B.faces.interface.count) := by
  have hbase := G.cYV b (G.bEW (right_mem_Icc.mpr hab))
  apply m8.injective
  rw [m8.apply_symm_apply]
  change G.frame (C.symm ((D.edge e.1 e.2).map b) + rb • G.frame.symm (ub, wb)) =
    (B.faces.interface.cut (Fin.last B.faces.interface.count),
      G.lower (B.faces.interface.cut (Fin.last B.faces.interface.count)) +
        B.faces.interface.height (Fin.last B.faces.interface.count))
  rw [B.faces.interface.n6E, map_add, map_smul, G.frame.apply_symm_apply, hbase]
  ext <;> simp [smul_eq_mul]
theorem n4y (hab : a ≤ b) :
    ∀ᶠ z in 𝓝 (C.symm ((D.edge e.1 e.2).map a) + ra • G.frame.symm (ua, wa)),
      z ∈ C.symm '' B.faces.carrier ↔
        B.aLQ false z ≤ 0 ∧ B.aVv false z ≤ 0 := by
  have hc : ContinuousAt (fun z => m8.symm (G.frame z))
      (C.symm ((D.edge e.1 e.2).map a) + ra • G.frame.symm (ua, wa)) :=
    (m8.symm.continuous.comp G.frame.continuous).continuousAt
  have hlocal := hc.eventually (by
    simpa only [B.ho9 hab] using B.faces.teV)
  filter_upwards [hlocal] with z hz
  rw [jmi C G.frame B.faces.carrier]
  exact hz
theorem n4z (hab : a ≤ b) :
    ∀ᶠ z in 𝓝 (C.symm ((D.edge e.1 e.2).map b) + rb • G.frame.symm (ub, wb)),
      z ∈ C.symm '' B.faces.carrier ↔
        B.aLQ true z ≤ 0 ∧ B.aVv true z ≤ 0 := by
  have hc : ContinuousAt (fun z => m8.symm (G.frame z))
      (C.symm ((D.edge e.1 e.2).map b) + rb • G.frame.symm (ub, wb)) :=
    (m8.symm.continuous.comp G.frame.continuous).continuousAt
  have hlocal := hc.eventually (by
    simpa only [B.hp5 hab] using B.faces.teW)
  filter_upwards [hlocal] with z hz
  rw [jmi C G.frame B.faces.carrier]
  exact hz
end afO.aE6.azF
namespace afO.aGE.aPD
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {D : afO (M := M)} {e : D.ajr} {R : D.regions}
  {C : Qf (Qa ℝ (Fin 2)) M} {a b : ℝ}
  {S : D.aGE e R C a b}
  {aWZ aVw : Qa ℝ (Fin 2)} (K : S.aPD aWZ aVw)
  {δ r : ℝ}
  (B : ∀ i : Fin S.count, (S.piece i).azF (K.atz i) δ r r)
private theorem jmt
    (L : Qa ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ))
    (f : Qa ℝ (Fin 2) →ₗ[ℝ] ℝ) (hf : f (L.symm (0, 1)) = 0)
    (v : Qa ℝ (Fin 2)) :
    f v = (L v).1 * f (L.symm (1, 0)) := by
  have hv : v = (L v).1 • L.symm (1, 0) + (L v).2 • L.symm (0, 1) := by
    apply L.injective
    simp only [map_add, map_smul, L.apply_symm_apply]
    ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, hf, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
theorem n65
    (i j : Fin S.count) (hij : i.succ = j.castSucc) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : Qa ℝ (Fin 2),
      (B j).aLQ false z = -c * (B i).aLQ true z := by
  let L := (S.piece i).frame
  let d := K.direction i.succ
  let v := (S.piece j).frame.symm
    (1, deriv (S.piece j).lower ((S.piece j).parameter (S.cut i.succ)))
  let f := ((B j).aLQ false).linear
  let e₁ := L.symm (1, 0)
  have hd : d = L.symm (0, 1) := K.n66 i j hij
  have hdir : (S.piece j).frame (K.direction j.castSucc) = (S.piece j).frame d :=
    congrArg (S.piece j).frame (congrArg K.direction hij.symm)
  have hfd : f (L.symm (0, 1)) = 0 := by
    rw [← hd]
    dsimp only [f]
    rw [(B j).eJT]
    simp only [Bool.false_eq_true, ↓reduceIte, hdir]
    ring
  have hsep : (K.separator i j hij) (L.symm (0, 1)) = 0 := by
    rw [← hd]
    exact K.kR8 i j hij
  have hse : 0 < (K.separator i j hij) e₁ := by
    have hp := K.kR9 i j hij
    change 0 < (K.separator i j hij).toLinearMap
      ((S.piece i).frame.symm (1, deriv (S.piece i).lower ((S.piece i).parameter (S.cut i.succ)))) at hp
    rw [jmt L (K.separator i j hij).toLinearMap hsep] at hp
    simp only [L, ContinuousLinearEquiv.apply_symm_apply, one_mul] at hp
    exact hp
  have hvx : 0 < (L v).1 := by
    have hp := K.kSa i j hij
    change 0 < (K.separator i j hij).toLinearMap v at hp
    rw [jmt L (K.separator i j hij).toLinearMap hsep] at hp
    exact (mul_pos_iff_of_pos_right hse).mp hp
  have hfv : f v < 0 := by
    have hp := K.jmu j
    have j8 : deriv (S.piece j).lower ((S.piece j).parameter (S.cut j.castSucc)) =
        deriv (S.piece j).lower ((S.piece j).parameter (S.cut i.succ)) :=
      congrArg (fun x => deriv (S.piece j).lower ((S.piece j).parameter (S.cut x))) hij.symm
    rw [j8] at hp
    dsimp only [f]
    rw [(B j).eJT]
    simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [v]
    rw [(S.piece j).frame.apply_symm_apply]
    change -(((S.piece j).frame (K.direction j.castSucc)).2 * 1 -
      ((S.piece j).frame (K.direction j.castSucc)).1 *
        deriv (S.piece j).lower ((S.piece j).parameter (S.cut i.succ))) < 0
    nlinarith
  have hfe : f e₁ < 0 := by
    rw [jmt L f hfd v] at hfv
    by_contra hn
    have hh := mul_nonneg hvx.le (le_of_not_gt hn)
    exact (not_lt_of_ge hh) hfv
  refine ⟨-f e₁, neg_pos.mpr hfe, ?_⟩
  intro z
  let p := C.symm ((D.edge e.1 e.2).map (S.cut i.succ))
  have hip : (B i).aLQ true p = 0 :=
    (B i).n3F (S.aAR i).le
  have hjp : (B j).aLQ false p = 0 := by
    have h := (B j).kQI (S.aAR j).le
    have hp : C.symm ((D.edge e.1 e.2).map (S.cut j.castSucc)) = p := by dsimp [p]; rw [hij]
    rwa [hp] at h
  have tfJ : ((B i).aLQ true).linear (z - p) = (L (z - p)).1 := by
    rw [(B i).eJT]
    have hdi : L d = (0, 1) := by rw [hd, L.apply_symm_apply]
    change (L d).2 * (L (z - p)).1 - (L d).1 * (L (z - p)).2 = _
    rw [hdi]
    simp
  have hi := ((B i).aLQ true).linearMap_vsub z p
  have hj := ((B j).aLQ false).linearMap_vsub z p
  simp only [vsub_eq_sub, hip, hjp, sub_zero] at hi hj
  rw [← hj, ← hi, tfJ]
  change f (z - p) = -(-f e₁) * (L (z - p)).1
  rw [jmt L f hfd, neg_neg]
  ring
theorem tfK
    (i j : Fin S.count) (hij : i.succ = j.castSucc) :
    ∀ᶠ z in 𝓝 (C.symm ((D.edge e.1 e.2).map (S.cut i.succ)) + r • K.direction i.succ),
      z ∈ C.symm '' ((B i).faces.carrier ∪ (B j).faces.carrier) ↔
        ((B i).aLQ true z ≤ 0 ∧ (B i).aVv true z ≤ 0) ∨
        ((B j).aLQ false z ≤ 0 ∧ (B j).aVv false z ≤ 0) := by
  have hi := (B i).n4z (S.aAR i).le
  have hj := (B j).n4y (S.aAR j).le
  simp only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply] at hi hj
  have hpoint : C.symm ((D.edge e.1 e.2).map (S.cut j.castSucc)) + r • K.direction j.castSucc =
      C.symm ((D.edge e.1 e.2).map (S.cut i.succ)) + r • K.direction i.succ := by rw [hij]
  rw [hpoint] at hj
  filter_upwards [hi, hj] with z hiz hjz
  rw [image_union, mem_union, hiz, hjz]
theorem tfL
    (i j : Fin S.count) (hij : i.succ = j.castSucc) :
    ∀ᶠ z in 𝓝 (C.symm ((D.edge e.1 e.2).map (S.cut i.succ)) + r • K.direction i.succ),
      z ∈ C.symm '' ((B i).faces.carrier ∪ (B j).faces.carrier) ↔
        ((B i).aLQ true z ≤ 0 ∧ (B i).aVv true z ≤ 0) ∨
        (0 ≤ (B i).aLQ true z ∧ (B j).aVv false z ≤ 0) := by
  obtain ⟨c, hc, heq⟩ := K.n65 B i j hij
  filter_upwards [K.tfK B i j hij] with z hz
  rw [hz, heq z]
  have hsign : -c * (B i).aLQ true z ≤ 0 ↔ 0 ≤ (B i).aLQ true z := by
    constructor
    · intro h
      by_contra hn
      have hp := mul_neg_of_pos_of_neg hc (lt_of_not_ge hn)
      nlinarith
    · intro h
      have hp := mul_nonneg hc.le h
      nlinarith
  rw [hsign]
end afO.aGE.aPD
end PoincareMT.Topology.Surface
end
section
noncomputable section
open Set Metric IsManifold
open scoped Manifold ContDiff
namespace Poincare.Manifold.dfz
private abbrev E2 := Qa ℝ (Fin 2)
private abbrev E3 := Qa ℝ (Fin 3)
private abbrev S2 := PoincareMT.aZ
theorem z13
    (d : Qu (𝓡 2) (𝓡 2) S2 S2 ∞) (p : S2) :
    ∃ A : E3 ≃ₗᵢ[ℝ] E3,
      ∃ a : Qu (𝓡 2) (𝓡 2) S2 S2 ∞,
      (∀ q, (a q : E3) = A (q : E3)) ∧
      ∃ Φ : ℝ → Qu (𝓡 2) (𝓡 2) S2 S2 ∞,
      (∀ q, Φ 0 q = q) ∧
      Qq (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun z : ℝ × S2 => Φ z.1 z.2) ∧
      ∃ U : Set S2, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ U, Φ 1 (d q) = a q := by
  obtain ⟨r, hr, L, _, _, _, P, hP0, hPs, _, hP⟩ := z3D d p
  obtain ⟨Q, hQ⟩ := z3E L
  let B (t : ℝ) : E2 →L[ℝ] E2 :=
    (1 - t) • L.toContinuousLinearMap + t • Q.toContinuousLinearEquiv.toContinuousLinearMap
  let G : ℝ × E2 → E2 := fun z => B z.1 z.2
  have hG : Qg ℝ ∞ G :=
    ((contDiff_const.sub contDiff_fst).smul (L.contDiff.comp contDiff_snd)).add
      (contDiff_fst.smul (Q.contDiff.comp contDiff_snd))
  obtain ⟨R, hR0, hRs, ⟨S, hS, bfi⟩, hR⟩ :=
    kG.qs4
      (isCompact_closedBall (0 : E2) r) G hG
      (fun t ht => (hQ t ht).1.injOn)
      (fun t ht x _ => by
        change Function.Bijective (fderiv ℝ (B t) x)
        rw [(B t).fderiv]
        exact hQ t ht)
  let c := bua (d p)
  have hcm := iJ7 (d p)
  obtain ⟨_, _, T, hT0, hTs, _, hT⟩ :=
    kG.iIs c.symm
      (contMDiffOn_symm_of_mem_maximalAtlas hcm)
      (contMDiffOn_of_mem_maximalAtlas hcm) hS (by simp [c]) R hR0 hRs bfi
  let Φ : ℝ → Qu (𝓡 2) (𝓡 2) S2 S2 ∞ := fun t => (P t).trans (T t)
  obtain ⟨A, a, ha, _, kOh⟩ := z3F p (d p) Q
  let U := (bua p).source ∩ bua p ⁻¹' ball (0 : E2) r
  have hU : IsOpen U := (bua p).continuousOn_toFun.isOpen_inter_preimage
    (bua p).open_source isOpen_ball
  have hpU : p ∈ U := by
    refine ⟨?_, ?_⟩
    · simpa using ne_neg_of_mem_unit_sphere ℝ p
    · simpa [mem_ball, dist_zero_right] using hr
  refine ⟨A, a, ha, Φ, ?_, hTs.comp (contMDiff_fst.prodMk hPs), U, hU, hpU, ?_⟩
  · intro q
    change T 0 (P 0 q) = q
    rw [hP0, hT0]
  intro q hq
  let x := bua p q
  have hx : x ∈ closedBall (0 : E2) r := ball_subset_closedBall hq.2
  have hcx : (bua p).symm x = q := (bua p).left_inv hq.1
  have hR1 : R 1 (L x) = Q x := by
    simpa [G, B] using hR 1 (show (1 : ℝ) ∈ Icc 0 1 by simp) x hx
  change T 1 (P 1 (d q)) = a q
  rw [← hcx, hP x hx, hT 1 (L x) (by simp [c]), hR1, kOh]
end Poincare.Manifold.dfz
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
namespace PoincareMT.aaz
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {ε : ℝ} {C D : aaz g ε}
local notation "slab(" N ")" => d9.cO N ''
  (Set.prod univ (Icc (-(3 / 4 : ℝ) * (d9.epsilon N)⁻¹)
    ((3 / 4 : ℝ) * (d9.epsilon N)⁻¹)))
theorem fS8.pee (hC : C.fS8)
    (hext : C.IsExtension D) {b : ℤ} (hb : b ∈ C.shape.active)
    (hnext : b + 1 ∉ C.shape.active) (hshape : D.shape = C.shape.extendRight)
    (hnew : (C.b9 b).region (ε⁻¹ / 2) ε⁻¹ ⊆ slab(D.b9 (b + 1))) :
    D.fS8 := by
  have aaD : D.shape.active = insert (b + 1) C.shape.active := by
    rw [hshape, ae6.jK4 hb hnext]
  intro i hi hj
  rw [aaD, mem_insert_iff] at hi hj
  have hmax {k : ℤ} (hk : k ∈ C.shape.active) : k ≤ b :=
    ae6.rWN hb hnext hk
  have bZg : i ∈ C.shape.active := by
    rcases hi with rfl | hi
    · rcases hj with hj | hj
      · omega
      · have := hmax hj
        omega
    · exact hi
  rcases hj with hj | hj
  · have hib : i = b := by omega
    subst i
    rw [← hext.2.2 b hb]
    exact Or.inl hnew
  · rw [← hext.2.2 i bZg, ← hext.2.2 (i + 1) hj]
    exact hC i bZg hj
end PoincareMT.aaz
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M]
  [Qk M] [Qs M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
omit [Qk M] [Qs M] [T2Space M] [T3Space M] in
private theorem bPx (N : d9 g) {a b : ℝ}
    (ha : -N.epsilon⁻¹ < a) (hb : b < N.epsilon⁻¹) {x : M} :
    x ∈ N.cO '' (univ ×ˢ Icc a b) ↔
      x ∈ N.carrier ∧ a ≤ (N.dD x).2 ∧
        (N.dD x).2 ≤ b := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hdom : z ∈ N.acG :=
      ⟨mem_univ _, ha.trans_le hz.2.1, hz.2.2.trans_lt hb⟩
    exact ⟨N.acj hdom,
      by simpa [N.aib hdom] using hz.2⟩
  · rintro ⟨hx, hab⟩
    exact ⟨N.dD x, ⟨mem_univ _, hab⟩,
      N.aif hx⟩
theorem rWJ (N N' : d9 g)
    (hpos : N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆ N'.carrier)
    (hneg : N'.region (-N'.epsilon⁻¹) (-N'.epsilon⁻¹ / 2) ⊆ N.carrier)
    (ars : N.carrier ∩ N'.carrier ⊆
      N.region (-N.epsilon⁻¹ / 2) N.epsilon⁻¹ ∩
        N'.region (-N'.epsilon⁻¹) (N'.epsilon⁻¹ / 2)) :
    closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) \ N.carrier ⊆ N'.carrier := by
  let r := N.epsilon⁻¹
  let s := N'.epsilon⁻¹
  have hr : 0 < r := inv_pos.mpr N.epsilon_pos
  have hs : 0 < s := inv_pos.mpr N'.epsilon_pos
  let c : ℝ := -3 * s / 4
  have hc : -s < c := by dsimp [c]; linarith
  have hcs : c < s := by dsimp [c]; linarith
  have aduy : c < -s / 2 := by dsimp [c]; linarith
  let K := N'.cO '' (univ ×ˢ Icc c c)
  have hKcompact : Qp K := N'.aOz hc hcs
  have hKsub : K ⊆ N.carrier := by
    intro x hx
    obtain ⟨hx', hcl, hcu⟩ := (bPx N' hc hcs).mp hx
    apply hneg
    exact ⟨hx', by change -s < _; linarith, by change _ < -s / 2; linarith⟩
  have hKne : K.Nonempty := by
    exact ⟨N'.cO ((N'.dD N'.center).1, c),
      ((N'.dD N'.center).1, c), ⟨mem_univ _, le_rfl, le_rfl⟩, rfl⟩
  obtain ⟨z, hz, hmax⟩ := hKcompact.exists_isMaxOn hKne
    (N.afX.continuousOn.snd.mono hKsub)
  have hzr : (N.dD z).2 < r :=
    (N.aa3 z (hKsub hz)).2.2
  obtain ⟨a, fhW, har⟩ := exists_between
    (show max (N.dD z).2 (r / 2) < r from
      max_lt hzr (by linarith))
  have kF : r / 2 < a := (le_max_right _ _).trans_lt fhW
  have hKa : ∀ x ∈ K, (N.dD x).2 < a := by
    intro x hx
    exact (hmax hx).trans_lt ((le_max_left _ _).trans_lt fhW)
  let T := N.region a r
  have bfc : T ⊆ N'.carrier := by
    intro x hx
    exact hpos ⟨hx.1, kF.trans hx.2.1, hx.2.2⟩
  have gfM : IsConnected T :=
    N.aXh (by change -r ≤ a; linarith) le_rfl har
  have bqc : ∀ x ∈ T, (N'.dD x).2 ≠ c := by
    intro x hx heq
    have hxK : x ∈ K :=
      (bPx N' hc hcs).mpr ⟨bfc hx, heq.ge, heq.le⟩
    exact (hKa x hxK).not_gt hx.2.1
  have gbS : ∀ x ∈ T, c < (N'.dD x).2 := by
    rcases gfM.2.mapsTo_Ioi_or_Iio
      (N'.afX.continuousOn.snd.mono bfc) bqc with
      habove | hbelow
    · exact habove
    exfalso
    let S := N'.region c s
    have igQ : IsConnected S :=
      N'.aXh hc.le le_rfl hcs
    have hSopen : IsOpen S := N'.a5F c s
    let B := N.cO '' (univ ×ˢ Icc (-r / 2) a)
    have hBcompact : Qp B :=
      N.aOz (by change -r < -r / 2; linarith) har
    have hBsub : B ⊆ N.carrier :=
      N.foC (by change -r < -r / 2; linarith) har
    have fLp : N.carrier ∩ S ⊆ B := by
      intro x hx
      have hover := ars ⟨hx.1, hx.2.1⟩
      apply (bPx N
        (by change -r < -r / 2; linarith) har).mpr
      refine ⟨hx.1, hover.1.2.1.le, ?_⟩
      by_contra hxa
      have hxT : x ∈ T :=
        ⟨hx.1, lt_of_not_ge hxa, (N.aa3 x hx.1).2.2⟩
      exact (hbelow hxT).not_gt hx.2.2.1
    have nZ : (S ∩ (N.carrier ∩ S)).Nonempty := by
      obtain ⟨x, hx⟩ := (N'.aXh hc.le
        (show -s / 2 ≤ N'.epsilon⁻¹ by change -s / 2 ≤ s; linarith)
        aduy).1
      have hxS : x ∈ S := ⟨hx.1, hx.2.1, hx.2.2.trans (by linarith)⟩
      have hxN : x ∈ N.carrier :=
        hneg ⟨hx.1, hc.trans hx.2.1, hx.2.2⟩
      exact ⟨x, hxS, hxN, hxS⟩
    have hSsub : S ⊆ N.carrier ∩ S :=
      igQ.2.subset_of_closure_inter_subset (N.rO.inter hSopen)
        nZ (by
          intro x hx
          exact ⟨hBsub ((closure_minimal fLp hBcompact.isClosed) hx.1), hx.2⟩)
    obtain ⟨x, hx⟩ := (N'.aXh
      (show -N'.epsilon⁻¹ ≤ s / 2 by change -s ≤ s / 2; linarith)
      le_rfl (show s / 2 < N'.epsilon⁻¹ by change s / 2 < s; linarith)).1
    have hxS : x ∈ S := ⟨hx.1, (by dsimp [c]; linarith [hx.2.1]), hx.2.2⟩
    exact ((ars ⟨(hSsub hxS).1, hx.1⟩).2.2.2).not_gt hx.2.1
  let B' := N'.cO '' (univ ×ˢ Icc c (s / 2))
  have aduz : Qp B' :=
    N'.aOz hc (by change s / 2 < s; linarith)
  have aduA : B' ⊆ N'.carrier :=
    N'.foC hc (by change s / 2 < s; linarith)
  have hTB' : T ⊆ B' := by
    intro x hx
    exact (bPx N' hc
      (by change s / 2 < s; linarith)).mpr
      ⟨bfc hx, (gbS x hx).le, (ars ⟨hx.1, bfc hx⟩).2.2.2.le⟩
  have lrm : closure T ⊆ N'.carrier :=
    (closure_minimal hTB' aduz.isClosed).trans aduA
  let B := N.cO '' (univ ×ˢ Icc (r / 2) a)
  have hBcompact : Qp B :=
    N.aOz (by change -r < r / 2; linarith) har
  have hBsub : B ⊆ N.carrier :=
    N.foC (by change -r < r / 2; linarith) har
  have aiw : N.region (r / 2) r ⊆ B ∪ T := by
    intro x hx
    by_cases hxa : a < (N.dD x).2
    · exact Or.inr ⟨hx.1, hxa, hx.2.2⟩
    · exact Or.inl ((bPx N
        (by change -r < r / 2; linarith) har).mpr
        ⟨hx.1, hx.2.1.le, le_of_not_gt hxa⟩)
  intro x hx
  have hxc := closure_mono aiw hx.1
  rw [closure_union, hBcompact.isClosed.closure_eq] at hxc
  exact hxc.elim (fun hxB => False.elim (hx.2 (hBsub hxB))) (lrm ·)
end PoincareMT.d9
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.d9
open b1A
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
private theorem l7k :
    es0 g N.epsilon N.scale (N.cO ∘ space) := by
  let B : abl := fun z v w =>
    N.scale⁻¹ ^ 2 * oP g N.cO z v w
  have hB : ∀ (z : e8) (a b : ℝ) (v w : aiK z),
      B z (a • v) (b • w) = a * b * B z v w := by
    intro z a b v w
    simp only [B, oP, map_smul, smul_apply, smul_eq_mul]
    ring
  have lZ := wgC B hB N.aj0.close
  refine ⟨?_⟩
  rw [adt1]
  exact lZ
def reversed : d9 g :=
  { N with
    coordinate := (domain N.epsilon).trans N.coordinate
    cO := N.cO ∘ space
    cO_eq := fun z => N.cO_eq (domain N.epsilon z)
    acz := by
      apply N.acz.comp bT9.contMDiffOn
      intro z hz
      exact ⟨mem_univ _, et5 hz.2⟩
    dD := space ∘ N.dD
    aa3 := by
      intro x hx
      exact ⟨mem_univ _, et5 (N.aa3 x hx).2⟩
    dD_left := by
      intro z
      change space (N.dD (N.coordinate (domain N.epsilon z))) = _
      rw [N.dD_left]
      simp [space, domain]
    dD_right := by
      intro x hx
      convert N.dD_right x hx using 1
      simp [Homeomorph.trans_apply, domain, space]
    afX :=
      bT9.comp_contMDiffOn N.afX
    amF := by
      apply N.amF.trans
      apply image_congr
      rintro ⟨q, t⟩ ⟨_, ht⟩
      have ht' : t = 0 := ht
      subst t
      simp [space]
    aj0 := N.l7k }
@[simp] theorem a26 : N.reversed.epsilon = N.epsilon := rfl
@[simp] theorem jDL : N.reversed.scale = N.scale := rfl
@[simp] theorem gyD : N.reversed.center = N.center := rfl
@[simp] theorem bkQ : N.reversed.carrier = N.carrier := rfl
@[simp] theorem oVc : N.reversed.lK = N.lK := rfl
@[simp] theorem eQj (z : e8) :
    N.reversed.cO z = N.cO (z.1, -z.2) := rfl
@[simp] theorem bL8 (x : M) :
    N.reversed.dD x = ((N.dD x).1, -(N.dD x).2) :=
  rfl
theorem igm : N.reversed.btt N := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, -1, Or.inr rfl, ?_⟩
  intro z _
  simp only [eQj, neg_one_mul]
@[simp] theorem b1u (a b : ℝ) : N.reversed.region a b = N.region (-b) (-a) := by
  ext x
  simp only [region, mem_ofPred_eq, bkQ, bL8]
  constructor <;> rintro ⟨hx, h₁, h₂⟩ <;> refine ⟨hx, ?_, ?_⟩ <;> linarith
@[simp] theorem yd5 : N.reversed.IsSeparating ↔ N.IsSeparating :=
  N.igm.isSeparating_iff
@[simp] theorem afDg : N.reversed.bAz ↔ N.bAz :=
  N.igm.ac6H
end PoincareMT.d9
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
private theorem kwh (p : aZ) :
    (p, (0 : ℝ)) ∈ N.acG :=
  ⟨mem_univ _, neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
theorem iDI :
    Qq (𝓡 2) (𝓡 3) ∞ (fun p : aZ => N.cO (p, 0)) := by
  intro p
  exact (N.acz.contMDiffAt
    (N.aJf.mem_nhds (N.kwh p))).comp p
      (contMDiffAt_id.prodMk contMDiffAt_const)
private def rOL (p : aZ) :
    Qf M (Qa ℝ (Fin 3)) :=
  (N.aMz.symm.trans
    ((chartAt (Qa ℝ (Fin 2)) p).prod (OpenPartialHomeomorph.refl ℝ))).trans
    (RiemannianMetric.alu 2).toHomeomorph.toOpenPartialHomeomorph
private theorem ac6Q (p : aZ) :
    N.rOL p ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · apply (RiemannianMetric.alu 2).contDiff.contMDiff.comp_contMDiffOn
    apply ContMDiffOn.prodMk_space
    · apply (contMDiffOn_chart (I := 𝓡 2) (x := p)).comp
      · exact contMDiff_fst.comp_contMDiffOn
          (N.afX.mono (fun x hx => hx.1.1))
      · intro x hx
        exact hx.1.2.1
    · exact contMDiff_snd.comp_contMDiffOn
        (N.afX.mono (fun x hx => hx.1.1))
  · apply N.acz.comp
    · apply ContMDiffOn.prodMk
      · apply (contMDiffOn_chart_symm (I := 𝓡 2) (x := p)).comp
        · exact (contDiff_fst.comp (RiemannianMetric.alu 2).symm.contDiff).contMDiff.contMDiffOn
        · intro z hz
          exact hz.2.1.1
      · exact (contDiff_snd.comp (RiemannianMetric.alu 2).symm.contDiff).contMDiff.contMDiffOn
    · intro z hz
      exact hz.2.2
theorem ac6R :
    Manifold.IsImmersion (𝓡 2) (𝓡 3) ∞
      (fun p : aZ => N.cO (p, 0)) := by
  apply Manifold.IsImmersionOfComplement.isImmersion (F := ℝ)
  intro p
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    (N.iDI.continuous.continuousAt)
    (RiemannianMetric.alu 2)
    (chartAt (Qa ℝ (Fin 2)) p) (N.rOL p)
    (mem_chart_source _ p) ?_ (IsManifold.chart_mem_maximalAtlas p)
    (N.ac6Q p) ?_
  · change ((N.cO (p, 0) ∈ N.carrier ∧
      N.dD (N.cO (p, 0)) ∈
        (chartAt (Qa ℝ (Fin 2)) p).source ×ˢ univ) ∧ _)
    refine ⟨⟨N.acj (N.kwh p), ?_⟩, mem_univ _⟩
    rw [N.aib (N.kwh p)]
    exact ⟨mem_chart_source _ p, mem_univ _⟩
  · intro y hy
    have hy' : y ∈ (chartAt (Qa ℝ (Fin 2)) p).target := by
      exact hy.2
    change RiemannianMetric.alu 2
      (((chartAt (Qa ℝ (Fin 2)) p)
        (N.dD (N.cO
          ((chartAt (Qa ℝ (Fin 2)) p).symm y, 0))).1),
        (N.dD (N.cO
          ((chartAt (Qa ℝ (Fin 2)) p).symm y, 0))).2) = _
    rw [N.aib (N.kwh _)]
    dsimp
    rw [(chartAt (EuclideanSpace ℝ (Fin 2)) p).right_inv hy']
theorem gCT :
    Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞
      (fun p : aZ => N.cO (p, 0)) := by
  refine ⟨N.ac6R, ?_⟩
  let z : Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨0, neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  have h := Topology.IsEmbedding.subtypeVal.comp
    (N.coordinate.isEmbedding.comp (isEmbedding_prodMkLeft z))
  convert h using 1
  funext p
  exact (N.cO_eq (p, z)).symm
theorem bkT :
    Set.range (fun p : aZ => N.cO (p, 0)) = N.lK := by
  rw [N.amF]
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨(p, 0), ⟨mem_univ _, mem_singleton 0⟩, rfl⟩
  · rintro ⟨⟨p, t⟩, ⟨_, ht⟩, hx⟩
    have ht' : t = 0 := ht
    subst t
    exact ⟨p, hx⟩
theorem oV9 :
    at2 N.carrier N.lK N.lK := by
  refine ⟨fun z => N.cO (z.2, 0),
    (N.iDI.comp contMDiff_snd).contMDiffOn, ?_,
    N.bkT, N.bkT⟩
  intro t ht
  refine ⟨N.gCT, ?_⟩
  rw [N.bkT]
  exact N.abQ
end PoincareMT.d9
end
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem ntn
    (f : aZ → ℝ) (hf : Qq (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hdom : ∀ q, f q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    ∃ D : Qu ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
        e8 N.aeb ∞,
      (∀ p, (N.dD (D p)).1 = p.1) ∧
      (∀ q, (D (q, 0) : M) = N.cO (q, f q)) ∧
      (∀ p : e8, ∃ a : ℝ, 0 < a ∧
        Qm (fun t => (N.dD (D (p.1, t))).2) a p.2) ∧
      ∀ (q : aZ) (t : ℝ),
        (N.dD (D (q, t))).2 ≤ f q ↔ t ≤ 0 := by
  let c : ℝ := N.epsilon⁻¹ / (Real.pi / 2)
  have hc : 0 < c := div_pos (inv_pos.mpr N.epsilon_pos) (by positivity)
  have hcr : c * (Real.pi / 2) = N.epsilon⁻¹ :=
    div_mul_cancel₀ _ (by positivity)
  have abK {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
      s / c ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor
    · apply (lt_div_iff₀ hc).2
      nlinarith [hs.1]
    · apply (div_lt_iff₀ hc).2
      nlinarith [hs.2]
  have adu0 (t : ℝ) : c * Real.arctan t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    constructor
    · nlinarith [mul_lt_mul_of_pos_left (Real.neg_pi_div_two_lt_arctan t) hc]
    · nlinarith [mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two t) hc]
  let shift : aZ → ℝ := fun q => Real.tan (f q / c)
  have hshift : Qq (𝓡 2) 𝓘(ℝ, ℝ) ∞ shift := by
    intro q
    apply ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ)) (f := fun q => f q / c) (g := Real.tan) q
    · exact (Real.contDiffAt_tan.mpr
        (Real.cos_pos_of_mem_Ioo (abK (hdom q))).ne').contMDiffAt
    · exact (hf.div_const c).contMDiffAt
  let P : e8 → N.dVa := fun p =>
    ⟨(p.1, c * Real.arctan (p.2 + shift p.1)), mem_univ _, adu0 _⟩
  let Q : N.dVa → e8 := fun z =>
    (z.1.1, Real.tan (z.1.2 / c) - shift z.1.1)
  have hP : Qq ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ P := by
    rw [← ContMDiff.subtypeVal_comp_iff N.dVa]
    exact contMDiff_fst.prodMk (contMDiff_const.mul
      (Real.contDiff_arctan.contMDiff.comp (contMDiff_snd.add
        (hshift.comp contMDiff_fst))))
  have hQ : Qq ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ Q := by
    have hsnd : Qq ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun z : N.dVa => Real.tan (z.1.2 / c)) := by
      intro z
      apply ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ)) (f := fun z : N.dVa => z.1.2 / c)
        (g := Real.tan) z
      · exact (Real.contDiffAt_tan.mpr
          (Real.cos_pos_of_mem_Ioo (abK z.property.2)).ne').contMDiffAt
      · exact ((contMDiff_snd.comp contMDiff_subtype_val).div_const c).contMDiffAt
    exact (contMDiff_fst.comp contMDiff_subtype_val).prodMk
      (hsnd.sub (hshift.comp (contMDiff_fst.comp contMDiff_subtype_val)))
  have hleft : Function.LeftInverse Q P := by
    rintro ⟨q, t⟩
    refine Prod.ext ?_ ?_
    · rfl
    dsimp [Q, P]
    rw [mul_div_cancel_left₀ _ hc.ne', Real.tan_arctan]
    exact add_sub_cancel_right _ _
  have hright : Function.RightInverse Q P := by
    intro z
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    dsimp [P, Q]
    rw [sub_add_cancel, Real.arctan_tan (abK z.property.2).1 (abK z.property.2).2]
    field_simp
  let K : Qu ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      e8 N.dVa ∞ :=
    { toFun := P
      invFun := Q
      left_inv := hleft
      right_inv := hright
      contMDiff_toFun := hP
      contMDiff_invFun := hQ }
  have a0F (q : aZ) : (K (q, 0)).1 = (q, f q) := by
    refine Prod.ext ?_ ?_
    · rfl
    change c * Real.arctan (0 + Real.tan (f q / c)) = f q
    rw [zero_add, Real.arctan_tan (abK (hdom q)).1 (abK (hdom q)).2]
    field_simp
  have kyu (p : e8) : ∃ a : ℝ, 0 < a ∧
      Qm (fun t => (K (p.1, t)).1.2) a p.2 := by
    refine ⟨c * (1 / (1 + (p.2 + shift p.1) ^ 2)), by positivity, ?_⟩
    change HasDerivAt (fun t => c * Real.arctan (t + shift p.1)) _ p.2
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id p.2).add_const (shift p.1)).arctan.const_mul c)
  let D := K.trans N.exW
  have aae (p : e8) : N.dD (D p) = (K p).1 :=
    N.aib (K p).property
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [aae]
    rfl
  · intro q
    change N.cO (K (q, 0)).1 = N.cO (q, f q)
    rw [a0F]
  · intro p
    simpa only [aae] using kyu p
  · intro q t
    have hm : StrictMono (fun t : ℝ => (K (q, t)).1.2) := by
      apply strictMono_of_deriv_pos
      intro t
      obtain ⟨a, ha, hd⟩ := kyu (q, t)
      rwa [hd.deriv]
    rw [aae]
    have h := hm.le_iff_le (a := t) (b := 0)
    rw [a0F] at h
    exact h
end PoincareMT.d9
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E3 := Qa Real (Fin 3)
private abbrev E2 := Qa Real (Fin 2)
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
private theorem zHO
    (F : Qu (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hball : F '' closedBall 0 1 = closedBall 0 1) :
    ∃ d : Qu (𝓡 2) (𝓡 2) S2 S2 ∞, ∀ p : S2, (d p : E3) = F p := by
  have hs : F '' sphere (0 : E3) 1 = sphere 0 1 := by
    have h := F.toHomeomorph.image_frontier (closedBall (0 : E3) 1)
    change F '' frontier (closedBall 0 1) = frontier (F '' closedBall 0 1) at h
    simpa only [hball, frontier_closedBall _ (by norm_num : (1 : Real) ≠ 0)] using h
  have hi (p : S2) : F.symm p ∈ sphere (0 : E3) 1 := by
    obtain ⟨x, hx, heq⟩ := hs.superset p.property
    rwa [← heq, F.symm_apply_apply]
  let e : S2 ≃ S2 := {
    toFun := fun p => ⟨F p, hs.subset (mem_image_of_mem F p.property)⟩
    invFun := fun p => ⟨F.symm p, hi p⟩
    left_inv := fun p => Subtype.ext (F.symm_apply_apply p)
    right_inv := fun p => Subtype.ext (F.apply_symm_apply p) }
  exact ⟨{
    toEquiv := e
    contMDiff_toFun := (F.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere _
    contMDiff_invFun := (F.symm.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere _ },
    fun _ => rfl⟩
theorem j64
    {r : Real} (hr : 0 < r) (f : E2 -> S2)
    (hinj : InjOn f (closedBall 0 r))
    (hloc : ∀ x ∈ closedBall (0 : E2) r,
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f x) :
    ∃ (R : Real) (e : Qf E2 S2),
      0 < R ∧ closedBall 0 R ⊆ e.source ∧
      Qh (𝓡 2) (𝓡 2) ∞ e e.source ∧
      Qh (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
      e '' closedBall 0 R = (f '' ball 0 r)ᶜ := by
  obtain ⟨J, F, bpQ, hF⟩ := qtC hr f hinj hloc
  obtain ⟨d, hd⟩ := zHO F bpQ
  let v : E3 := f 0
  have hv : ‖v‖ = 1 := norm_eq_of_mem_sphere (f 0)
  have hdf (x : E2) (hx : x ∈ closedBall 0 r) :
      d (f x) = Hemisphere.toSphere hv (J x) := by
    apply Subtype.ext
    exact (hd (f x)).trans (hF x hx)
  have bmC (s : Real) : J '' ball (0 : E2) s = ball 0 s := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [mem_ball_zero_iff, J.norm_map] using hy
    · intro hx
      exact ⟨J.symm x, by simpa only [mem_ball_zero_iff, J.symm.norm_map] using hx,
        J.apply_symm_apply x⟩
  have ePO (s : Real) : J '' closedBall (0 : E2) s = closedBall 0 s := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [mem_closedBall, dist_zero_right, J.norm_map] using hy
    · intro hx
      exact ⟨J.symm x, by simpa only [mem_closedBall, dist_zero_right, J.symm.norm_map] using hx,
        J.apply_symm_apply x⟩
  have himage : d '' (f '' ball 0 r) =
      Hemisphere.toSphere hv '' ball (0 : Hemisphere.Plane v) r := by
    rw [image_image]
    calc
      (fun x => d (f x)) '' ball 0 r =
          (fun x => Hemisphere.toSphere hv (J x)) '' ball 0 r :=
        image_congr (fun x hx => hdf x (ball_subset_closedBall hx))
      _ = Hemisphere.toSphere hv '' ball 0 r := by rw [← image_image, bmC]
  let R := Hemisphere.gOo (Hemisphere.bcR r)
  let e := (J.toHomeomorph.toOpenPartialHomeomorph.trans (stereographic hv).symm).trans
    d.symm.toHomeomorph.toOpenPartialHomeomorph
  have he : Qh (𝓡 2) (𝓡 2) ∞ e e.source :=
    d.symm.contMDiff.comp_contMDiffOn
      ((Hemisphere.zGd hv).comp
        J.toContinuousLinearEquiv.contDiff.contMDiff).contMDiffOn
  have hei : Qh (𝓡 2) (𝓡 2) ∞ e.symm e.target := by
    apply J.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn
    apply (Hemisphere.zGe hv).comp d.contMDiff.contMDiffOn
    intro p hp
    exact hp.2.1
  refine ⟨R, e, Hemisphere.zGb
    (by linarith [Hemisphere.j61 r]) (Hemisphere.qs0 hr),
    (fun _ _ => ⟨⟨mem_univ _, mem_univ _⟩, mem_univ _⟩), he, hei, ?_⟩
  change (fun x => d.symm (stereoInvFun hv (J x))) '' closedBall 0 R = _
  calc
    (fun x => d.symm (stereoInvFun hv (J x))) '' closedBall 0 R =
        d.symm '' (stereoInvFun hv '' (J '' closedBall 0 R)) := by
      rw [image_image, image_image]
    _ = (f '' ball 0 r)ᶜ := by
      rw [ePO, ← Hemisphere.zGc hv hr, ← himage]
      change d.toEquiv.symm '' (d.toEquiv '' (f '' ball 0 r))ᶜ = _
      rw [← d.toEquiv.image_compl, d.toEquiv.symm_image_image]
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Plane.deX.deY
abbrev E2 := Qa Real (Fin 2)
open ahp
theorem qoZ
    (Φ : Real → Qu (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hΦ : Qg Real ∞ (fun z : Real × E2 => Φ z.1 z.2)) :
    Qg Real ∞ (fun z : Real × E2 => (Φ z.1).symm z.2) := by
  have hm : Qq (𝓘(Real, Real).prod (𝓡 2)) (𝓡 2) ∞
      (fun z : Real × E2 => Φ z.1 z.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hΦ.contMDiff
  have hi := Poincare.Manifold.eYp Φ hm
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hi
  exact hi.contDiff
end Poincare.Manifold.kG.Plane.deX.deY
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U M ι : Type*} [Qo U] [Qy ℝ U]
  [Qb M]
  {e : ι → Qf M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem Stage.f9U (s : Stage e S f r C) {R : Set M}
    (he : PoincareMT.aY.j3 e R) :
    PoincareMT.aY.j3 s.charts (s.projection ⁻¹' R) :=
  ⟨s.cover, s.compatible, he.closed.preimage s.projection.continuous,
    s.khy he.halfspace⟩
end Geometry.aaU
end
section
set_option backward.isDefEq.respectTransparency true
open Set Topology
namespace wZ
theorem cEp {L d : ℝ}
    (hL : 0 < L) (hd : 0 ≤ d) (oT : 4 * d < L) :
    ∃ e : (AddCircle (4 * L) × Icc (-d) d) ≃ₜ m9 L d,
      ∀ p, (e p : ℝ × ℝ) = aen L hL (p.1, p.2) := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  have he := (kiU hd oT).isClosedEmbedding
    (cVJ hL oT)
  exact ⟨he.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (gXs hL hd oT)), fun _ => rfl⟩
end wZ
end
