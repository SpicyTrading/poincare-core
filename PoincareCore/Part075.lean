/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.Zorn
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Module
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Data.Nat.Dist
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.Homotopy.Lifting
import PoincareCore.Part067
import PoincareCore.Part066
import PoincareCore.Part068
import PoincareCore.Part070
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => NormedAddCommGroup
local notation:max "Qg" => ContMDiff
local notation:max "Qh" => Continuous
local notation:max "Qi" => MeasurableSpace
local notation:max "Qj" => MDifferentiableAt
local notation:max "Qk" => HasCompactSupport
local notation:max "Ql" => NormedSpace
local notation:max "Qm" => ContDiff
local notation:max "Qn" => IsCompact
local notation:max "Qo" => ContMDiffOn
local notation:max "Qp" => ContDiffAt
local notation:max "Qq" => HasDerivAt
local notation:max "Qr" => IsLocalDiffeomorph
local notation:max "Qs" => BorelSpace
local notation:max "Qt" => ContMDiffAt
local notation:max "Qu" => ContinuousOn
local notation:max "Qv" => IsContinuousRiemannianBundle
local notation:max "Qw" => OpenPartialHomeomorph
local notation:max "Qx" => Diffeomorph
local notation:max "Qy" => DifferentiableAt
local notation:max "Qz" => StrictMono
local notation:max "Ja" => InnerProductSpace
local notation:max "Jb" => ConnectedSpace
local notation:max "Jc" => TangentBundle
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle MeasureTheory Set
universe u
namespace PoincareMT.bY.Local
theorem vNG
    {n : ℕ} {M : Type u} [Qc M] [T2Space M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [CompactSpace M] :
    let V := Qa ℝ (Fin n)
    letI : Qf (V →L[ℝ] V) := inferInstance
    letI : Ql ℝ (V →L[ℝ] V) := inferInstance
    letI : Qf (V →L[ℝ] V →L[ℝ] V) := inferInstance
    letI : Ql ℝ (V →L[ℝ] V →L[ℝ] V) := inferInstance
    let FH := V →L[ℝ] V →L[ℝ] ℝ
    let FA := V →L[ℝ] V →L[ℝ] V
    let FS := V →L[ℝ] V →L[ℝ] V →L[ℝ] V
    let BH := fun x : M => Qb (𝓡 n) x →L[ℝ]
      Qb (𝓡 n) x →L[ℝ] ℝ
    let BA := fun x : M => Qb (𝓡 n) x →L[ℝ]
      Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x
    let BS := fun x : M => Qb (𝓡 n) x →L[ℝ]
      Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ]
      Qb (𝓡 n) x
    let dH := Module.finrank ℝ FH
    let dA := Module.finrank ℝ FA
    let dS := Module.finrank ℝ FS
    letI : Qi V := borel _
    letI : Qs V := ⟨rfl⟩
    ∃ (qH : FH ≃L[ℝ] Qa ℝ (Fin dH))
      (qA : FA ≃L[ℝ] Qa ℝ (Fin dA))
      (qS : FS ≃L[ℝ] Qa ℝ (Fin dS))
      (s : Finset M) (φ : M → V → ℝ) (C : ℝ),
      0 ≤ C ∧
      (∀ a ∈ s, Qm ℝ ∞ (φ a) ∧ Qk (φ a) ∧
        tsupport (φ a) ⊆ (chartAt V a).target) ∧
      (∀ x : M, ∃ a ∈ s, x ∈ (chartAt V a).source ∧
        φ a (chartAt V a x) = 1) ∧
      ∀ (J J' : Set ℝ) (F : bY n M J) (F' : bY n M J'),
        ∃ (R R' : (t : ℝ) → (x : M) → BS x),
          (∀ t x u v w, R t x u v w = (F.connection t).curvature x u v w) ∧
          (∀ t x u v w, R' t x u v w = (F'.connection t).curvature x u v w) ∧
          Qo (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, FS)) ∞
            (fun p : ℝ × M => TotalSpace.mk' FS p.2 (R p.1 p.2))
            (J ×ˢ Set.univ) ∧
          Qo (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, FS)) ∞
            (fun p : ℝ × M => TotalSpace.mk' FS p.2 (R' p.1 p.2))
            (J' ×ˢ Set.univ) ∧
          ∀ (K : Set ℝ), Qn K → K ⊆ J ∩ J' →
            let c := chartAt V
            let eH := trivializationAt FH BH
            let eA := trivializationAt FA BA
            let eS := trivializationAt FS BS
            let H : (t : ℝ) → (x : M) → BH x :=
              fun t x => (F.metric t).inner x - (F'.metric t).inner x
            let A : (t : ℝ) → (x : M) → BA x := fun t x =>
              CovariantDerivative.difference
                (F.connection t).connection (F'.connection t).connection x
            let S : (t : ℝ) → (x : M) → BS x := fun t x => R t x - R' t x
            let fH : M → Fin dH → ℝ × V → ℝ := fun a i p =>
              qH ((eH a) (TotalSpace.mk' FH
                ((c a).symm p.2) (H p.1 ((c a).symm p.2)))).2 i
            let fA : M → Fin dA → ℝ × V → ℝ := fun a i p =>
              qA ((eA a) (TotalSpace.mk' FA
                ((c a).symm p.2) (A p.1 ((c a).symm p.2)))).2 i
            let fS : M → Fin dS → ℝ × V → ℝ := fun a i p =>
              qS ((eS a) (TotalSpace.mk' FS
                ((c a).symm p.2) (S p.1 ((c a).symm p.2)))).2 i
            let euv := fun {d : ℕ}
                (f : M → Fin d → ℝ × V → ℝ) (t : ℝ) =>
              ∑ a ∈ s, ∑ i, ∫ z, (φ a z * f a i (t, z)) ^ 2
            let eRf := fun {d : ℕ}
                (f : M → Fin d → ℝ × V → ℝ) (t : ℝ) =>
              ∑ a ∈ s, ∑ i, ∫ z, 2 * φ a z ^ 2 * f a i (t, z) *
                fderiv ℝ (f a i) (t, z) (1, 0)
            let EH := euv fH
            let EA := euv fA
            let ES := euv fS
            let E := fun t => EH t + EA t + ES t
            Qu EH K ∧ Qu EA K ∧ Qu ES K ∧
            Qu E K ∧
            (∀ t ∈ K, 0 ≤ EH t ∧ 0 ≤ EA t ∧ 0 ≤ ES t ∧ 0 ≤ E t) ∧
            (∀ t ∈ K, E t = 0 ↔ F.metric t = F'.metric t) ∧
            (∀ t ∈ interior K,
              Qq EH (eRf fH t) t ∧
              Qq EA (eRf fA t) t ∧
              Qq ES (eRf fS t) t ∧
              Qq E
                (eRf fH t + eRf fA t + eRf fS t) t) ∧
            (∀ t ∈ K, ∀ a ∈ s,
              (∫ z in tsupport (φ a), ∑ i, (fH a i (t, z)) ^ 2) +
                (∫ z in tsupport (φ a), ∑ i, (fA a i (t, z)) ^ 2) +
                (∫ z in tsupport (φ a), ∑ i, (fS a i (t, z)) ^ 2) ≤ C * E t) ∧
            (0 ∈ K → F.metric 0 = F'.metric 0 →
              EH 0 = 0 ∧ EA 0 = 0 ∧ ES 0 = 0 ∧ E 0 = 0) := by
  let V := Qa ℝ (Fin n)
  let : Qf (V →L[ℝ] V) := inferInstance
  let : Ql ℝ (V →L[ℝ] V) := inferInstance
  let : Qf (V →L[ℝ] V →L[ℝ] V) := inferInstance
  let : Ql ℝ (V →L[ℝ] V →L[ℝ] V) := inferInstance
  let FH := V →L[ℝ] V →L[ℝ] ℝ
  let FA := V →L[ℝ] V →L[ℝ] V
  let FS := V →L[ℝ] V →L[ℝ] V →L[ℝ] V
  let BH := fun x : M => Qb (𝓡 n) x →L[ℝ]
    Qb (𝓡 n) x →L[ℝ] ℝ
  let BA := fun x : M => Qb (𝓡 n) x →L[ℝ]
    Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x
  let BS := fun x : M => Qb (𝓡 n) x →L[ℝ]
    Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ]
    Qb (𝓡 n) x
  let : Qf FH := inferInstance
  let : Ql ℝ FH := inferInstance
  let : Qf FS := inferInstance
  let : Ql ℝ FS := inferInstance
  let : ∀ x, AddCommGroup (BA x) := inferInstance
  let : ∀ x, Module ℝ (BA x) := inferInstance
  let : ∀ x, AddCommGroup (BS x) := inferInstance
  let : ∀ x, Module ℝ (BS x) := inferInstance
  let : Qi V := borel _
  let : Qs V := ⟨rfl⟩
  classical
  obtain ⟨qH, s, φ, CH, hCH, hφ, hcover, d7⟩ :=
    vNH (n := n) (M := M)
  obtain ⟨qA, _, _, _⟩ := lyB (F := FA)
  obtain ⟨qS, _, _, _⟩ := lyB (F := FS)
  have aM6 : ∀ a ∈ s, (chartAt V a).source ⊆
      (trivializationAt FA BA a).baseSet := by
    intro a _
    simp only [V, FA, BA, hom_trivializationAt_baseSet,
      TangentBundle.trivializationAt_baseSet]
    intro x hx
    exact ⟨hx, hx, hx⟩
  have btG : ∀ a ∈ s, (chartAt V a).source ⊆
      (trivializationAt FS BS a).baseSet := by
    intro a _
    simp only [V, FS, BS, hom_trivializationAt_baseSet,
      TangentBundle.trivializationAt_baseSet]
    intro x hx
    exact ⟨hx, hx, hx, hx⟩
  obtain ⟨CA, hCA, vNI⟩ := lyx (E := BA) qA s φ
    (fun a ha => (hφ a ha).1.continuous) (fun a ha => (hφ a ha).2.1)
    (fun a ha => (hφ a ha).2.2) aM6 hcover
  obtain ⟨CS, hCS, vNJ⟩ := lyx (E := BS) qS s φ
    (fun a ha => (hφ a ha).1.continuous) (fun a ha => (hφ a ha).2.1)
    (fun a ha => (hφ a ha).2.2) btG hcover
  refine ⟨qH, qA, qS, s, φ, CH + CA + CS,
    add_nonneg (add_nonneg hCH hCA) hCS, hφ, hcover, ?_⟩
  intro J J' F F'
  obtain ⟨R, hR, b6h⟩ :=
    cRZ F.smooth F.connection
  obtain ⟨R', hR', bXj⟩ :=
    cRZ F'.smooth F'.connection
  refine ⟨R, R', hR, hR', b6h, bXj, ?_⟩
  intro K hK hKsub
  let c := chartAt V (M := M)
  let eH := trivializationAt FH BH
  let eA := trivializationAt FA BA
  let eS := trivializationAt FS BS
  let H : (t : ℝ) → (x : M) → BH x :=
    fun t x => (F.metric t).inner x - (F'.metric t).inner x
  let A : (t : ℝ) → (x : M) → BA x := fun t x =>
    CovariantDerivative.difference
      (F.connection t).connection (F'.connection t).connection x
  let S : (t : ℝ) → (x : M) → BS x := fun t x => R t x - R' t x
  let fH : M → Fin (Module.finrank ℝ FH) → ℝ × V → ℝ := fun a i p =>
    qH ((eH a) (TotalSpace.mk' FH ((c a).symm p.2)
      (H p.1 ((c a).symm p.2)))).2 i
  let fA : M → Fin (Module.finrank ℝ FA) → ℝ × V → ℝ := fun a i p =>
    qA ((eA a) (TotalSpace.mk' FA ((c a).symm p.2)
      (A p.1 ((c a).symm p.2)))).2 i
  let fS : M → Fin (Module.finrank ℝ FS) → ℝ × V → ℝ := fun a i p =>
    qS ((eS a) (TotalSpace.mk' FS ((c a).symm p.2)
      (S p.1 ((c a).symm p.2)))).2 i
  let euv := fun {d : ℕ} (f : M → Fin d → ℝ × V → ℝ) (t : ℝ) =>
    ∑ a ∈ s, ∑ i, ∫ z, (φ a z * f a i (t, z)) ^ 2
  let eRf := fun {d : ℕ} (f : M → Fin d → ℝ × V → ℝ) (t : ℝ) =>
    ∑ a ∈ s, ∑ i, ∫ z, 2 * φ a z ^ 2 * f a i (t, z) *
      fderiv ℝ (f a i) (t, z) (1, 0)
  let EH := euv fH
  let EA := euv fA
  let ES := euv fS
  let E := fun t => EH t + EA t + ES t
  have hF : RiemannianMetric.ahF F.metric K :=
    F.smooth.mono (Set.prod_mono (fun _ ht => (hKsub ht).1) subset_rfl)
  have hF' : RiemannianMetric.ahF F'.metric K :=
    F'.smooth.mono (Set.prod_mono (fun _ ht => (hKsub ht).2) subset_rfl)
  have eRg := fQZ hF hF' F.connection F'.connection
  have hRk := b6h.mono (Set.prod_mono (fun _ ht => (hKsub ht).1) subset_rfl)
  have vNK := bXj.mono (Set.prod_mono (fun _ ht => (hKsub ht).2) subset_rfl)
  have vNL : Qo (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, FS)) ∞
      (fun p : ℝ × M => TotalSpace.mk' FS p.2 (S p.1 p.2)) (K ×ˢ Set.univ) := by
    intro p hp
    apply Bundle.contMDiffWithinAt_totalSpace.mpr
    refine ⟨contMDiffWithinAt_snd, ?_⟩
    have hc := (Bundle.contMDiffWithinAt_totalSpace.mp (hRk p hp)).2
    have hc' := (Bundle.contMDiffWithinAt_totalSpace.mp (vNK p hp)).2
    let e := trivializationAt FS BS p.2
    have he : p.2 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p.2
    have iJ : ∀ᶠ z in 𝓝[K ×ˢ (Set.univ : Set M)] p, z.2 ∈ e.baseSet :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (continuous_snd.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he))
    apply (hc.sub hc').congr_of_eventuallyEq_of_mem _ hp
    filter_upwards [iJ] with z hz
    exact (e.linearEquivAt ℝ z.2 hz).map_sub (R z.1 z.2) (R' z.1 z.2)
  obtain ⟨hHc, hHn, hHz, hHd, hHb⟩ := d7 J J' F F' K hK hKsub
  obtain ⟨hAc, hAn, hAz, hAd, hAb⟩ := vNI K hK A eRg
  obtain ⟨hSc, hSn, hSz, hSd, hSb⟩ := vNJ K hK S vNL
  have a5e (t : ℝ) (heq : F.metric t = F'.metric t) (x : M) : A t x = 0 := by
    have aap {g g' : RiemannianMetric n M} (D : aO g)
        (D' : aO g') (hgg' : g = g') :
        CovariantDerivative.difference D.connection D'.connection x = 0 := by
      subst g'
      exact lyD D D' x
    exact aap (F.connection t) (F'.connection t) heq
  have kq {g g' : RiemannianMetric n M} (D : aO g)
      (D' : aO g')
      (hzero : ∀ x, CovariantDerivative.difference D.connection D'.connection x = 0)
      (x : M) (u v w : Qb (𝓡 n) x) :
      D.curvature x u v w = D'.curvature x u v w := by
    have hconn (Y : (y : M) → Qb (𝓡 n) y) (y : M)
        (hY : Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) (T% Y) y) :
        D.connection Y y = D'.connection Y y := by
      have hd := IsCovariantDerivativeOn.difference_apply
        D.connection.isCovariantDerivativeOnUniv D'.connection.isCovariantDerivativeOnUniv
        (Set.mem_univ y) hY
      change CovariantDerivative.difference D.connection D'.connection y (Y y) =
        D.connection Y y - D'.connection Y y at hd
      rw [hzero y, zero_apply] at hd
      exact sub_eq_zero.mp hd.symm
    let X := FiberBundle.extend V u
    let Y := FiberBundle.extend V v
    let Z := FiberBundle.extend V w
    obtain ⟨U₁, hU₁, hX₁⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n) V u
    obtain ⟨U₂, hU₂, hY₂⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n) V v
    obtain ⟨U₃, hU₃, hZ₃⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n) V w
    obtain ⟨U, hU, hUopen, hxU⟩ :=
      mem_nhds_iff.mp (Filter.inter_mem (Filter.inter_mem hU₁ hU₂) hU₃)
    have hX := hX₁.mono (fun _ hy => (hU hy).1.1)
    have hY := hY₂.mono (fun _ hy => (hU hy).1.2)
    have hZ := hZ₃.mono (fun _ hy => (hU hy).2)
    have hmd (W : (y : M) → Qb (𝓡 n) y)
        (hW : Qo (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% W) U)
        {y : M} (hy : y ∈ U) :
        Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) (T% W) y :=
      (hW.contMDiffAt (hUopen.mem_nhds hy)).mdifferentiableAt (by simp)
    have o9 (W : (y : M) → Qb (𝓡 n) y)
        (hW : Qo (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% W) U) :
        D.connection (fun y => D.connection Z y (W y)) x =
          D'.connection (fun y => D'.connection Z y (W y)) x := by
      have hQ := D.baN hUopen W Z hW hZ
      have hQ' := D'.baN hUopen W Z hW hZ
      have iJ : ∀ᶠ y in 𝓝 x,
          D.connection Z y (W y) = D'.connection Z y (W y) := by
        filter_upwards [hUopen.mem_nhds hxU] with y hy
        exact congrArg (fun L => L (W y)) (hconn Z y (hmd Z hZ hy))
      exact (hconn _ x (hmd _ hQ hxU)).trans
        (D'.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          (hmd _ hQ hxU) (hmd _ hQ' hxU) (by simp) iJ)
    change D.abO X Y Z x = D'.abO X Y Z x
    delta aO.abO
    rw [o9 Y hY, o9 X hX, hconn Z x (hmd Z hZ hxU)]
  have bSS (t : ℝ) (heq : F.metric t = F'.metric t) (x : M) : S t x = 0 := by
    apply sub_eq_zero.mpr
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    rw [hR, hR']
    exact kq (F.connection t) (F'.connection t) (a5e t heq) x u v w
  have hzero (t : ℝ) (ht : t ∈ K) (heq : F.metric t = F'.metric t) :
      EH t = 0 ∧ EA t = 0 ∧ ES t = 0 :=
    ⟨(hHz t ht).mpr heq, (hAz t ht).mpr (a5e t heq),
      (hSz t ht).mpr (bSS t heq)⟩
  change Qu EH K ∧ _
  refine ⟨hHc, hAc, hSc, (hHc.add hAc).add hSc, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact ⟨hHn t ht, hAn t ht, hSn t ht,
      add_nonneg (add_nonneg (hHn t ht) (hAn t ht)) (hSn t ht)⟩
  · intro t ht
    constructor
    · intro he
      apply (hHz t ht).mp
      change E t = 0 at he
      have hh : 0 ≤ EH t := hHn t ht
      have ha : 0 ≤ EA t := hAn t ht
      have hs : 0 ≤ ES t := hSn t ht
      dsimp only [E] at he
      linarith
    · intro heq
      obtain ⟨hh, ha, hs⟩ := hzero t ht heq
      change E t = 0
      dsimp only [E]
      rw [hh, ha, hs, add_zero, add_zero]
  · intro t ht
    exact ⟨hHd t ht, hAd t ht, hSd t ht, ((hHd t ht).add (hAd t ht)).add (hSd t ht)⟩
  · intro t ht a ha
    have hh := hHb t ht a ha
    have hA := hAb t ht a ha
    have hS := hSb t ht a ha
    have hnH : 0 ≤ EH t := hHn t ht
    have hnA : 0 ≤ EA t := hAn t ht
    have hnS : 0 ≤ ES t := hSn t ht
    have hsum : CH * EH t + CA * EA t + CS * ES t ≤ (CH + CA + CS) * E t := by
      dsimp only [E]
      nlinarith [mul_nonneg hCH hnA, mul_nonneg hCH hnS,
        mul_nonneg hCA hnH, mul_nonneg hCA hnS,
        mul_nonneg hCS hnH, mul_nonneg hCS hnA]
    exact (add_le_add (add_le_add hh hA) hS).trans hsum
  · intro h0 heq
    obtain ⟨hh, ha, hs⟩ := hzero 0 h0 heq
    refine ⟨hh, ha, hs, ?_⟩
    change E 0 = 0
    dsimp only [E]
    rw [hh, ha, hs, add_zero, add_zero]
end PoincareMT.bY.Local
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.ahf
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qi M] [Qs M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Jb M]
  {K : oz n M} {S : afq K}
theorem jK3 (G : ahf S)
    (hcompact :
      letI : Qc G.limit.carrier.carrier := G.limit.carrier.topologicalSpace
      CompactSpace G.limit.carrier.carrier) : CompactSpace M := by
  let : Qc G.limit.carrier.carrier := G.limit.carrier.topologicalSpace
  let : Qd (Qa ℝ (Fin n)) G.limit.carrier.carrier :=
    G.limit.carrier.chartedSpace
  let : Qe (𝓡 n) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
  let : CompactSpace G.limit.carrier.carrier := hcompact
  obtain ⟨j, hj⟩ := G.aoZ isCompact_univ
  have hmem (x : G.limit.carrier.carrier) : x ∈ G.exhaustion j := hj (mem_univ x)
  let f : G.limit.carrier.carrier → M := fun x => ((G.embedding j).toFun (-1, x)).2
  have hf : Qg (𝓡 n) (𝓡 n) ∞ f := fun x =>
    (G.embedding j).aVQ (G.ae9 j)
      (G.fpk j) (hmem x)
  have hbij : ∀ x, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x) := fun x =>
    (G.embedding j).dcy (G.ae9 j)
      (G.fpk j) (hmem x)
  have hopen : IsOpen (range f) :=
    (Poincare.cd8 hf hbij).isOpenMap.isOpen_range
  have hc : IsCompact (range f) := by simpa using isCompact_univ.image hf.continuous
  have hu : range f = univ :=
    (show IsClopen (range f) from ⟨hc.isClosed, hopen⟩).eq_univ
      ⟨f G.limit.base, mem_range_self G.limit.base⟩
  exact ⟨hu ▸ hc⟩
end PoincareMT.ahf
end
section
set_option autoImplicit true
namespace PoincareMT.M36
export PoincareMT.adY (bXK)
end PoincareMT.M36
namespace PoincareMT.M49
export PoincareMT.ahq
  (l6r l6s)
end PoincareMT.M49
end
section
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.je
theorem fYA : acV ⊤ = Iic 0 := by
  ext t
  simp [acV]
def dUX (L : akC.{u} (acV ⊤)) :
    bY 3 L.rS.carrier (Iic 0) :=
  Poincare.Geometry.bY.ad8.asr L.flow
    (by rw [fYA]) ordConnected_Iic
    ⟨-1, by norm_num, 0, by simp, by norm_num⟩
theorem pNX
    (L : akC.{u} (acV ⊤)) (t : ℝ) (ht : t ≤ 0) :
    mC ((dUX L).metric t) :=
  L.complete t (by simpa only [fYA, mem_Iic] using ht)
theorem pNY
    (L : akC.{u} (acV ⊤)) (t : ℝ) (ht : t ≤ 0)
    (x : L.rS.carrier) :
    ((dUX L).connection t).aaO x :=
  L.au2 t
    (by simpa only [fYA, mem_Iic] using ht) x
theorem pNW
    (L : akC.{u} (acV ⊤))
    (I : Set ℝ) (hI : Qn I) (hsub : I ⊆ Iic 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ I, ∀ x : L.rS.carrier,
      |((dUX L).connection t).iQ x| ≤ B := by
  obtain ⟨B, _, hB⟩ := L.c2X I hI
    (by simpa only [fYA] using hsub)
  exact ⟨max B 0, le_max_right _ _, fun t ht x => (hB t ht x).trans (le_max_left _ _)⟩
theorem xNx
    (L : akC.{u} (acV ⊤)) (t : ℝ) (ht : t ≤ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : L.rS.carrier,
      |((dUX L).connection t).iQ x| ≤ B := by
  obtain ⟨B, hB, hbound⟩ := pNW L {t}
    isCompact_singleton (singleton_subset_iff.mpr ht)
  exact ⟨B, hB, hbound t (mem_singleton t)⟩
theorem xNv
    (L : akC.{u} (acV ⊤)) :
    ((dUX L).connection 0).aF L.base = 1 :=
  L.bC9
theorem xNy
    (L : akC.{u} (acV ⊤)) (κ : ℝ)
    (hnc : cCy L κ) :
    aBl (dUX L) κ := by
  intro r₀ _ t ht p r hr _ kq
  exact hnc t (by simpa only [fYA, mem_Iic] using ht) p r hr
    (by simpa only [fYA] using
      (show Ioc (t - r ^ 2) t ⊆ Iic 0 from fun _ hs => hs.2.trans ht)) kq
end PoincareMT.je
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aKp
private noncomputable def gHe {ι : Type*} [DecidableEq ι]
    (X : ι → ℝ) (i j k : ι) : ℝ :=
  (if j = k then (3 / 10 : ℝ) * X i else 0) +
    (if i = k then (1 / 20 : ℝ) * X j else 0) +
    (if i = j then (1 / 20 : ℝ) * X k else 0)
private theorem pEK {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ι → ι → ι → ℝ) (X : ι → ℝ)
    (hsym : ∀ i j k, T i j k = T i k j)
    (htrace : ∀ i, ∑ j, T i j j = X i)
    (hdiv : ∀ i, ∑ j, T j i j = X i / 2) :
    (∑ i, ∑ j, ∑ k, T i j k * gHe X i j k) =
      (7 / 20 : ℝ) * ∑ i, (X i) ^ 2 := by
  have h1 : (∑ i, ∑ j, T i j j * ((3 / 10 : ℝ) * X i)) =
      (3 / 10 : ℝ) * ∑ i, (X i) ^ 2 := by
    simp only [← Finset.sum_mul, htrace]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h2 : (∑ i, ∑ j, T i j i * ((1 / 20 : ℝ) * X j)) =
      (1 / 40 : ℝ) * ∑ i, (X i) ^ 2 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hdiv]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h3 : (∑ i, ∑ k, T i i k * ((1 / 20 : ℝ) * X k)) =
      (1 / 40 : ℝ) * ∑ i, (X i) ^ 2 := by
    calc
      _ = ∑ i, ∑ k, T i k i * ((1 / 20 : ℝ) * X k) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro k _
        rw [hsym i i k]
      _ = _ := h2
  simp only [gHe, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [h1, h2, h3]
  ring
theorem xm0 {ι : Type*} [Fintype ι]
    (hdim : Fintype.card ι = 3) (T : ι → ι → ι → ℝ) (X : ι → ℝ)
    (hsym : ∀ i j k, T i j k = T i k j)
    (htrace : ∀ i, ∑ j, T i j j = X i)
    (hdiv : ∀ i, ∑ j, T j i j = X i / 2) :
    (7 / 20 : ℝ) * (∑ i, (X i) ^ 2) ≤ ∑ i, ∑ j, ∑ k, (T i j k) ^ 2 := by
  classical
  let B := gHe X
  have ibP (i j k : ι) : B i j k = B i k j := by
    simp only [B, gHe, eq_comm]
    ring
  have liw (i : ι) : ∑ j, B i j j = X i := by
    simp [B, gHe, Finset.sum_add_distrib, hdim]
    ring
  have xm1 (i : ι) : ∑ j, B j i j = X i / 2 := by
    simp [B, gHe, Finset.sum_add_distrib, hdim]
    ring
  have hpair := pEK T X hsym htrace hdiv
  have hnorm := pEK B X ibP liw xm1
  change (∑ i, ∑ j, ∑ k, T i j k * B i j k) = _ at hpair
  change (∑ i, ∑ j, ∑ k, B i j k * B i j k) = _ at hnorm
  have hnonneg : 0 ≤ ∑ i, ∑ j, ∑ k, (T i j k - B i j k) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hid : (∑ i, ∑ j, ∑ k, (T i j k - B i j k) ^ 2) =
      (∑ i, ∑ j, ∑ k, (T i j k) ^ 2) -
        2 * (∑ i, ∑ j, ∑ k, T i j k * B i j k) +
          (∑ i, ∑ j, ∑ k, B i j k * B i j k) := by
    calc
      _ = ∑ i, ∑ j, ∑ k,
          ((T i j k) ^ 2 - 2 * (T i j k * B i j k) + B i j k * B i j k) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hid, hpair, hnorm] at hnonneg
  linarith only [hnonneg]
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem xm2 (D : aO g)
    (hD : D.adt) (x : M) :
    (7 / 20 : ℝ) * g.inner x (D.gradient D.aF x) (D.gradient D.aF x) ≤
      ∑ k, ∑ i, ∑ j, (D.j7 D.v9 x
        ![g.orthonormalBasis x k, g.orthonormalBasis x i, g.orthonormalBasis x j]) ^ 2 := by
  have hdim : Fintype.card (Fin (Module.finrank ℝ (Qb (𝓡 3) x))) = 3 := by
    rw [Fintype.card_fin, VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin 3)),
      finrank_euclideanSpace]
    simp
  have hsym (i j k : Fin (Module.finrank ℝ (Qb (𝓡 3) x))) :
      D.dxk x i j k = D.dxk x i k j :=
    D.cPG hD x
      (g.orthonormalBasis x i) (g.orthonormalBasis x j) (g.orthonormalBasis x k)
  have h := xm0 hdim (D.dxk x)
    (D.kIU x) hsym
    (D.jf3 hD x) (D.g7P hD x)
  rw [D.d3p]
  exact h
end PoincareMT.aKp
end
section
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.je
def bJA (V : aew.{u})
    (sigma : ℕ → ℕ) (oO : Qz sigma) : aew.{u} where
  flow k := V.flow (sigma k)
  base k := V.base (sigma k)
  aez k := V.aez (sigma k)
  bts := V.bts.comp oO.tendsto_atTop
def pFU
    {V : aew.{u}} {sigma : ℕ → ℕ} (oO : Qz sigma)
    {k : ℕ} {A T B eta : ℝ}
    (e : aJN V (sigma k) A T B eta) :
    aJN (bJA V sigma oO) k A T B eta where
  embedding := e.embedding
  aL2 := e.aL2
  apC := e.apC
  bA1 := e.bA1
def xtB
    {V : aew.{u}} {sigma : ℕ → ℕ} {oO : Qz sigma}
    {k : ℕ} {A T B eta : ℝ}
    (e : aJN (bJA V sigma oO)
      k A T B eta) : aJN V (sigma k) A T B eta where
  embedding := e.embedding
  aL2 := e.aL2
  apC := e.apC
  bA1 := e.bA1
theorem jTv
    {V : aew.{u}} {sigma : ℕ → ℕ} {oO : Qz sigma}
    {k : ℕ} {A T B eta : ℝ} :
    Nonempty (aJN (bJA V sigma oO)
      k A T B eta) ↔ Nonempty (aJN V (sigma k) A T B eta) :=
  ⟨fun ⟨e⟩ => ⟨xtB e⟩,
    fun ⟨e⟩ => ⟨pFU oO e⟩⟩
noncomputable def jTf
    {V : aew.{u}} {k : ℕ} {A T B eta A' T' B' fmX : ℝ}
    (e : aJN V k A T B eta)
    (hA : A' ≤ A) (hT : T' ≤ T) (hB : B ≤ B') (jh : eta ≤ fmX) :
    aJN V k A' T' B' fmX := by
  have htime : Icc (-T') 0 ⊆ Icc (-T) 0 := Icc_subset_Icc (neg_le_neg hT) le_rfl
  have oD : V.aj2 k A' ⊆ V.aj2 k A := by
    intro x hx
    exact hx.trans_le (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right hA (Real.sqrt_nonneg _)))
  refine {
    embedding := e.embedding.restrict htime oD
    aL2 := fun h x hx => e.aL2 (htime h) x (oD hx)
    apC := ?_
    bA1 := ?_ }
  · intro s hs x hx
    exact (e.apC s (htime hs) x (oD hx)).trans
      (mul_le_mul_of_nonneg_right hB (V.aez k).le)
  · intro s hs x hx
    exact (e.bA1 s (htime hs) x (oD hx)).trans
      (mul_le_mul_of_nonneg_right jh (V.aez k).le)
def xtC
    {V : aew.{u}} {sigma : ℕ → ℕ}
    (oO : Qz sigma) {J : Set ℝ}
    (G : ab9 (bJA V sigma oO) J) :
    ab9 V J where
  limit := G.limit
  subsequence := sigma ∘ G.subsequence
  ahP := oO.comp G.ahP
  exhaustion := G.exhaustion
  embedding := G.embedding
  ay7 := G.ay7
  ebA := G.ebA
  aWC := G.aWC
theorem xqU
    {V : aew.{u}} (h : bT0 V)
    {sigma : ℕ → ℕ} (oO : Qz sigma) :
    bT0 (bJA V sigma oO) := by
  intro A hA
  exact oO.tendsto_atTop.eventually (h A hA)
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Poincare.Gluing
open scoped Manifold ContDiff Topology
namespace PoincareMT.je
theorem pGn
    {ι : Type*} {n : ℕ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)] (i : ι)
    {J : Set ℝ} {t0 : ℝ} (ht0 : t0 ∈ J)
    (apT : ℕ → ℝ × Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (B : ℝ × Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : ContDiffOn ℝ ∞ B (J ×ˢ U i))
    (hsymm : ∀ k, ∀ t ∈ J, ∀ x ∈ U i, ∀ v w,
      apT k (t, x) v w = apT k (t, x) w v)
    (hconv : ∀ t ∈ J, ∀ x ∈ U i, ∀ v w,
      Tendsto (fun k => apT k (t, x) v w) atTop (𝓝 (B (t, x) v w)))
    (jG : ∀ t ∈ J, ∀ x ∈ U i, ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      ∀ v, c * ‖v‖ ^ 2 ≤ apT k (t, x) v v)
    (g0 : a7w U hU i)
    (yP :
      letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
      ∀ (x : Piece U i) v w, g0.inner x v w = B (t0, x) v w) :
    letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∃ g : ℝ → a7w U hU i,
      RiemannianMetric.ahF g J ∧
      (∀ t ∈ J, ∀ (x : Piece U i) v w, (g t).inner x v w = B (t, x) v w) ∧
      g t0 = g0 := by
  classical
  let := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  have hex : ∀ t : J, ∃ g : a7w U hU i,
      ∀ (x : Piece U i) v w, g.inner x v w = B (t, x) v w := by
    intro t
    apply adN.gxE U hU
      (fun k x => apT k (t, x)) (fun x => B (t, x)) i ?_
      (fun k x hx => hsymm k t t.property x hx)
      (fun x hx => hconv t t.property x hx)
      (fun x hx => jG t t.property x hx)
    exact hB.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun x hx => ⟨t.property, hx⟩)
  choose gs hgs using hex
  let g : ℝ → a7w U hU i :=
    fun t => if ht : t ∈ J then gs ⟨t, ht⟩ else gs ⟨t0, ht0⟩
  have hcoeff : ∀ t ∈ J, ∀ (x : Piece U i) v w,
      (g t).inner x v w = B (t, x) v w := by
    intro t ht x v w
    simp only [g, dif_pos ht]
    exact hgs ⟨t, ht⟩ x v w
  refine ⟨g, adN.idO
    U hU i g B hB hcoeff, hcoeff, ?_⟩
  have hinner : (g t0).inner = g0.inner := by
    funext x
    ext v w
    exact (hcoeff t0 ht0 x v w).trans (yP x v w).symm
  generalize g t0 = gt at hinner ⊢
  cases gt
  cases g0
  cases hinner
  rfl
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} {N : Type v} [Qc M] [Qc N]
  [Qd E M] [Qd E N]
  [Qe (𝓡 3) ∞ N] [T3Space N]
def ew1 (g : RiemannianMetric 3 N) (p : N)
    (f : M → N) {B : ℝ} (hball : ∀ x, f x ∈ g.ball p B) :
    M → Poincare.atD E p :=
  fun x => ⟨f x, RiemannianMetric.jew
    (U := Poincare.atD E p) isClosed_connectedComponent g
    mem_connectedComponent ((hball x).trans_le le_top)⟩
omit [T3Space N] in
theorem pF0
    (g : RiemannianMetric 3 N) (p : N) (f : M → N) {B : ℝ}
    (hball : ∀ x, f x ∈ g.ball p B) (hopen : Topology.IsOpenEmbedding f)
    (hsmooth : Qr (𝓡 3) (𝓡 3) ∞ f) :
    Topology.IsOpenEmbedding (ew1 g p f hball) ∧
      Qr (𝓡 3) (𝓡 3) ∞ (ew1 g p f hball) := by
  let C := Poincare.atD E p
  refine ⟨?_, ?_⟩
  · exact Topology.IsOpenEmbedding.of_comp _ C.isOpen.isOpenEmbedding_subtypeVal hopen
  · exact jTk C hsmooth
omit [T3Space N] in
theorem pF1
    (g : RiemannianMetric 3 N) (p : N) (f : M → N) {B : ℝ}
    (hball : ∀ x, f x ∈ g.ball p B)
    (hsmooth : Qr (𝓡 3) (𝓡 3) ∞ f)
    (x : M) (v w : Qb (𝓡 3) x) :
    let fC := ew1 g p f hball
    (g.aFF p).inner (fC x)
      (mfderiv (𝓡 3) (𝓡 3) fC x v) (mfderiv (𝓡 3) (𝓡 3) fC x w) =
      g.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w) := by
  let C := Poincare.atD E p
  let fC := ew1 g p f hball
  have hfC : Qr (𝓡 3) (𝓡 3) ∞ fC :=
    jTk C hsmooth
  have hchain := mfderiv_comp x
    ((Poincare.auM (𝓡 3) C).mdifferentiable (by simp) (fC x))
    (hfC.mdifferentiable (by simp) x)
  change mfderiv (𝓡 3) (𝓡 3) f x =
    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : C → N) (fC x)).comp
      (mfderiv (𝓡 3) (𝓡 3) fC x) at hchain
  change g.inner (f x)
    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : C → N) (fC x)
      (mfderiv (𝓡 3) (𝓡 3) fC x v))
    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : C → N) (fC x)
      (mfderiv (𝓡 3) (𝓡 3) fC x w)) = _
  exact congrArg₂ (fun a b : E => g.inner (f x) a b)
    (congrArg (fun A => A v) hchain).symm (congrArg (fun A => A w) hchain).symm
omit [Qc M] [Qd E M] in
theorem xs8
    (g : RiemannianMetric 3 N) (p : N) (f : M → N) {B : ℝ}
    (hball : ∀ x, f x ∈ g.ball p B) :
    letI := bT2 g p
    ∀ x y, edist (ew1 g p f hball x)
        (ew1 g p f hball y) = g.edist (f x) (f y) ∧
      dist (ew1 g p f hball x)
        (ew1 g p f hball y) = (g.edist (f x) (f y)).toReal := by
  let : MetricSpace (Poincare.atD E p) := bT2 g p
  intro x y
  exact pGx g p _ _
end PoincareMT.je
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.az4
open a11
variable {past future : ℝ → bln.{u}} {a b : ℝ}
  (A : az4 (fun t => (past t).1) (fun t => (past t).2) a b)
  (h : Set.EqOn past future (Set.Icc a b))
private theorem d8u (A : az4
    (fun t => (past t).1) (fun t => (past t).2) a b)
    (h : Set.EqOn past future (Set.Icc a b)) : past a = future a :=
  h ⟨le_rfl, A.ordered.le⟩
def jXr : az4
    (fun t => (future t).1) (fun t => (future t).2) a b where
  ordered := A.ordered
  flow := a11.flow (d8u A h) A.flow
  identify t := diffeomorph (d8u A h) (h t.property) (A.identify t)
  bqI := by
    intro x
    obtain ⟨y, rfl⟩ := (a11.identify
      (past a) (future a) (d8u A h)).surjective x
    exact (cJw (d8u A h) (d8u A h)
      (A.identify ⟨a, le_rfl, A.ordered.le⟩) y).trans
      (congrArg (a11.identify (past a) (future a) (d8u A h))
        (A.bqI y))
  amg t x v w :=
    eTl (d8u A h) (h t.property)
      A.flow t (A.identify t) (A.amg t) x v w
theorem pVS (t : Set.Icc a b) (x : (past a).1.carrier) :
    (A.jXr h).identify t
        (a11.identify (past a) (future a) (d8u A h) x) =
      a11.identify (past t) (future t) (h t.property) (A.identify t x) :=
  cJw (d8u A h) (h t.property) (A.identify t) x
theorem pVR (s t : Set.Icc a b) (x : (past s).1.carrier) :
    (A.jXr h).transport s t
        (a11.identify (past s) (future s) (h s.property) x) =
      a11.identify (past t) (future t) (h t.property) (A.transport s t x) := by
  have hs := A.pVS h s ((A.identify s).symm x)
  simp only [Diffeomorph.apply_symm_apply] at hs
  rw [← hs]
  simp only [az4.transport, Diffeomorph.symm_apply_apply]
  exact A.pVS h t _
end PoincareMT.az4
end
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.nJ
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qi M] [Qs M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem ycJ
    (C : nJ g) (e : M ≃ₜ M) {L : Set M}
    (hL : Qn L) (hLC : L ⊆ C.carrier)
    (hfix : ∀ x, x ∉ L → e x = x)
    (fq : e '' C.aa4 ⊆ C.core) :
    e '' C.vQ ⊆ C.vQ := by
  have hnot : ¬ C.carrier ⊆ C.vQ ∪ L := by
    intro h
    have heq := Subset.antisymm h (union_subset C.a3e hLC)
    exact C.dcu (heq ▸ C.aCB.union hL)
  obtain ⟨p, hpC, aKQ⟩ := not_subset.mp hnot
  have hp : p ∈ connectedComponent C.tZ.center \ C.vQ :=
    ⟨C.dd5 hpC, fun h => aKQ (Or.inl h)⟩
  have hfp := hfix p (fun h => aKQ (Or.inr h))
  have kO : connectedComponent C.tZ.center \ C.vQ ⊆
      (e '' C.aa4)ᶜ :=
    fun _ hx hb => hx.2 (C.aUF (fq hb))
  have hcomp : e '' connectedComponent C.tZ.center =
      connectedComponent C.tZ.center := by
    rw [connectedComponent_eq hp.1]
    have h := e.image_connectedComponentIn (s := univ) (x := p) (mem_univ _)
    simpa only [image_univ, e.surjective.range_eq, connectedComponentIn_univ, hfp] using h
  have hext : connectedComponent C.tZ.center \ C.vQ ⊆
      e '' (connectedComponent C.tZ.center \ C.vQ) := by
    have l71 : p ∈ C.aa4ᶜ :=
      fun hb => hp.2 (C.boX hb)
    rw [C.l72 hp,
      e.image_connectedComponentIn l71,
      e.image_compl, hfp]
    rw [← C.l72 hp]
    exact C.iAG.isPreconnected.subset_connectedComponentIn
      hp kO
  intro x hx
  by_contra hxc
  have ecL : x ∈ connectedComponent C.tZ.center := by
    rw [← hcomp]
    exact image_mono (C.a3e.trans C.dd5) hx
  obtain ⟨y, hy, hyx⟩ := hext ⟨ecL, hxc⟩
  obtain ⟨z, hz, hzx⟩ := hx
  exact hy.2 (e.injective (hyx.trans hzx.symm) ▸ hz)
end PoincareMT.nJ
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ak4
variable {A B C : l5.{u}}
  {U : Set A.carrier} {V : Set B.carrier} {W : Set C.carrier}
def restrict (e : ak4 A B U V) (S : Set A.carrier) (hS : S ⊆ U) :
    ak4 A B S (e.map '' S) where
  map := e.map
  inverse := e.inverse
  aoi := rfl
  axZ := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      simpa only [e.tA (hS hy)] using hy
    · intro hx
      exact ⟨e.map x, mem_image_of_mem _ hx, e.tA (hS hx)⟩
  tA := fun _ hx => e.tA (hS hx)
  z7 := fun _ hx => e.z7 (e.aoi ▸ image_mono hS hx)
  agA := e.agA.mono hS
  yF := e.yF.mono (by
    rintro _ ⟨x, hx, rfl⟩
    exact e.mapsTo (hS hx))
def trans (e : ak4 A B U V) (f : ak4 B C V W) :
    ak4 A C U W where
  map := f.map ∘ e.map
  inverse := e.inverse ∘ f.inverse
  aoi := by rw [image_comp, e.aoi, f.aoi]
  axZ := by rw [image_comp, f.axZ, e.axZ]
  tA := by
    intro x hx
    simp only [Function.comp_apply, f.tA (e.mapsTo hx), e.tA hx]
  z7 := by
    intro x hx
    change f.map (e.map (e.inverse (f.inverse x))) = x
    have he : e.map (e.inverse (f.inverse x)) = f.inverse x :=
      e.z7 (f.symm.mapsTo hx)
    rw [he]
    exact f.z7 hx
  agA := f.agA.comp e.agA e.mapsTo
  yF := e.yF.comp f.yF f.symm.mapsTo
theorem image_frontier (e : ak4 A B U V)
    (hU : IsClosed U) (hV : IsClosed V) : e.map '' frontier U = frontier V := by
  rw [frontier, frontier, hU.closure_eq, hV.closure_eq]
  apply Subset.antisymm
  · rintro _ ⟨x, ⟨hx, hxi⟩, rfl⟩
    refine ⟨e.mapsTo hx, ?_⟩
    intro hi
    have h := e.symm.mapsTo_interior hi
    apply hxi
    simpa only [symm, e.tA hx] using h
  · rintro y ⟨hy, hyi⟩
    refine ⟨e.inverse y, ⟨e.symm.mapsTo hy, ?_⟩, e.z7 hy⟩
    intro hi
    have h := e.mapsTo_interior hi
    exact hyi (e.z7 hy ▸ h)
end PoincareMT.ak4
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.arM
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qi M] [Qs M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T epsilon : ℝ}
  {H : zX G T M} (Q : arM H)
  (N : aIR Q.extension epsilon)
theorem pYh (x : (Q.extension.extended.slice T).carrier)
    (hx : x ∈ N.carrier) (s : ℝ) (hs : s ∈ Ioc (-1 : ℝ) 0)
    (ht : T + s / (N.scale⁻¹ ^ 2) ∈ Ioc H.reference.kQ T) :
    Q.cCz (⟨T + s / (N.scale⁻¹ ^ 2), ht⟩, x) = N.alC.aaF s hs x := by
  let q := N.scale⁻¹ ^ 2
  have hq : 0 < q := N.alC.iO
  let J : Set ℝ := Ioc (-1 : ℝ) 0 ∩ (fun z => T + z / q) ⁻¹' Ioc H.reference.kQ T
  have lB : Monotone (fun z : ℝ => T + z / q) := by
    intro z w hzw
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hzw hq.le)
  let : T2Space Q.extension.extended.point := Q.extension.extended.dni
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp
    (ordConnected_Ioc.inter (ordConnected_Ioc.preimage_mono lB)).isPreconnected
  let r : J → Q.extension.extended.point := fun z =>
    Q.cCz (⟨T + (z : ℝ) / q, z.property.2⟩, x)
  let c : J → Q.extension.extended.point := fun z =>
    N.alC.aaF z z.property.1 x
  have hr : Qh r := Q.jVC.continuous.comp
    (((continuous_const.add (continuous_subtype_val.div_const q)).subtype_mk
      (fun z => z.property.2)).prodMk continuous_const)
  have hc : Qh c := N.alC.embedding.continuous.comp
    ((continuous_subtype_val.subtype_mk (fun z => z.property.1)).prodMk
      (continuous_const (y := (⟨x, hx⟩ : N.carrier))))
  have hclosed : IsClosed {z : J | r z = c z} := isClosed_eq hr hc
  have hopen : IsOpen {z : J | r z = c z} := by
    rw [Metric.isOpen_iff]
    intro z hz
    obtain ⟨b, y, δ, hδ, aak⟩ :=
      N.alC.aAZ z z.property.1 x hx
    obtain ⟨k, w, ε, hε, a7D⟩ :=
      Q.l2F (T + (z : ℝ) / q) z.property.2 x
    obtain ⟨hb, hby⟩ := aak z z.property.1 (by simpa using hδ)
    obtain ⟨hk, hkw⟩ := a7D (T + (z : ℝ) / q) z.property.2 (by simpa using hε)
    have hbase : (Q.extension.extended.box k).forward (T + (z : ℝ) / q) hk w =
        (Q.extension.extended.box b).forward (T + (z : ℝ) / q) hb y := by
      have he : (⟨T + (z : ℝ) / q,
          (Q.extension.extended.box k).forward (T + (z : ℝ) / q) hk w⟩ :
          Q.extension.extended.point) = N.alC.aaF z z.property.1 x :=
        hkw.symm.trans hz
      exact (eq_of_heq (Sigma.mk.inj he).2).trans hby
    refine ⟨min δ (ε * q), lt_min hδ (mul_pos hε hq), ?_⟩
    intro v hv
    have hvδ : |(v : ℝ) - (z : ℝ)| < min δ (ε * q) := by
      simpa only [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hv
    have aar : |(T + (v : ℝ) / q) - (T + (z : ℝ) / q)| < ε := by
      rw [show (T + (v : ℝ) / q) - (T + (z : ℝ) / q) = ((v : ℝ) - z) / q by ring,
        abs_div, abs_of_pos hq]
      exact (div_lt_iff₀ hq).mpr (hvδ.trans_le (min_le_right _ _))
    obtain ⟨hbv, yhd⟩ := aak v v.property.1 (hvδ.trans_le (min_le_left _ _))
    obtain ⟨hkv, yhe⟩ := a7D (T + (v : ℝ) / q) v.property.2 aar
    have aap := Q.extension.extended.aAZ k b
      (T + (z : ℝ) / q) hk hb w y hbase (T + (v : ℝ) / q) hkv hbv
    exact yhe.trans (congrArg (Sigma.mk (T + (v : ℝ) / q)) (aap.trans yhd.symm))
  have hzero : (0 : ℝ) ∈ J := by
    exact ⟨by norm_num, by simpa using (show T ∈ Ioc H.reference.kQ T from
      ⟨H.reference.ag9, le_rfl⟩)⟩
  have hall : {z : J | r z = c z} = univ :=
    (show IsClopen {z : J | r z = c z} from ⟨hclosed, hopen⟩).eq_univ
      ⟨⟨0, hzero⟩, by
        change Q.cCz (⟨T + 0 / q, _⟩, x) = N.alC.aaF 0 _ x
        simpa only [zero_div, add_zero] using
          (Q.jVB x).trans (N.bWY hzero.1 x hx).symm⟩
  exact Set.eq_univ_iff_forall.mp hall ⟨s, hs, ht⟩
theorem yhf (x : (Q.extension.extended.slice T).carrier)
    (hx : x ∈ N.carrier) (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 0)
    (ht : T + s / (N.scale⁻¹ ^ 2) ∈ Ico H.reference.kQ T) :
    Q.extension.inverse (T + s / (N.scale⁻¹ ^ 2)) (H.reference.bwm ht)
        (N.alC.forward s ⟨hs.1, hs.2.le⟩ x) =
      H.reference.forward (T + s / (N.scale⁻¹ ^ 2)) ht (Q.bek x) := by
  obtain ⟨t, htt, htT⟩ := exists_between (max_lt ht.2 H.reference.ag9)
  have yhg : T + s / (N.scale⁻¹ ^ 2) < T := ht.2
  by_cases hstart : H.reference.kQ < T + s / (N.scale⁻¹ ^ 2)
  · have he := Q.pYh N x hx s ⟨hs.1, hs.2.le⟩ ⟨hstart, ht.2.le⟩
    rw [Q.iyq _ ⟨hstart, ht.2.le⟩ yhg x,
      Q.extension.cKa _ (H.reference.bwm ht) _] at he
    have hf := eq_of_heq (Sigma.mk.inj he).2
    have hi := congrArg (Q.extension.inverse _ (H.reference.bwm ht)) hf
    exact hi.symm.trans (Q.extension.tA _ _ _)
  · have hC : Nonempty (Q.extension.extended.slice T).carrier := ⟨x⟩
    have avE (r : ℝ) (hr : r ∈ Ioo (-1 : ℝ) 0) :
        T + r / (N.scale⁻¹ ^ 2) ∈ G.interval := by
      have hm := Q.extension.eVy
        (N.alC.fY8 hC r ⟨hr.1, hr.2.le⟩)
      exact hm.resolve_right (by
        have hh := div_neg_of_neg_of_pos hr.2 N.alC.iO
        simp only [mem_singleton_iff]
        linarith)
    let d := Q.extension.fZ7
      (N.alC.pYi (show Ioo (-1 : ℝ) 0 ⊆ Ioc (-1 : ℝ) 0 from
        fun _ hr => ⟨hr.1, hr.2.le⟩)) avE
    let r := (t - T) * (N.scale⁻¹ ^ 2)
    have gJ7 : T + r / (N.scale⁻¹ ^ 2) = t := by
      dsimp [r]
      rw [mul_div_cancel_right₀ _ (ne_of_gt N.alC.iO)]
      ring
    have hsr : s < r := by
      have ht' := (le_max_left _ _).trans_lt htt
      dsimp [r]
      apply (div_lt_iff₀ N.alC.iO).mp
      linarith
    have hr : r ∈ Ioo (-1 : ℝ) 0 := by
      refine ⟨hs.1.trans hsr, ?_⟩
      exact mul_neg_of_neg_of_pos (sub_neg.mpr htT) N.alC.iO
    have hrt : T + r / (N.scale⁻¹ ^ 2) ∈ Ico H.reference.kQ T := by
      rw [gJ7]
      exact ⟨((le_max_right _ _).trans_lt htt).le, htT⟩
    have a7D := Q.pYh N x hx r ⟨hr.1, hr.2.le⟩
      (show T + r / (N.scale⁻¹ ^ 2) ∈ Ioc H.reference.kQ T by
        rw [gJ7]; exact ⟨(le_max_right _ _).trans_lt htt, htT.le⟩)
    rw [Q.iyq _ _ hrt.2 x,
      Q.extension.cKa _ (H.reference.bwm hrt) _] at a7D
    have hf := eq_of_heq (Sigma.mk.inj a7D).2
    have hbase : H.reference.forward _ hrt (Q.bek x) = d.forward r hr x := by
      exact (Q.extension.tA _ _ _).symm.trans
        (congrArg (Q.extension.inverse _ (H.reference.bwm hrt)) hf)
    exact (H.reference.pTH d ordConnected_Ioo x hx
      (Q.bek x) hr hrt hbase hs ht).symm
end PoincareMT.arM
end
end
section
universe u
namespace PoincareMT
structure eTn
    {g₀ g₁ : k5} {K₀ K₁ : agd}
    {P₀ P₁ : aEX} {byG bhD : ℝ → l5.{u}}
    {cBL : ∀ t, RiemannianMetric 3 (byG t).carrier}
    {chm : ∀ t, RiemannianMetric 3 (bhD t).carrier} {T : ℝ}
    (A : amG g₀ K₀ P₀ byG cBL T)
    (B : amG g₁ K₁ P₁ bhD chm T) : Prop where
  jNd : B.terminal = A.terminal
  jNe : HEq B.ani A.ani
  jNf : HEq B.aZZ A.aZZ
  jNg : B.w6 = A.w6
  jNh : HEq (fun i : Fin B.w6 => (B.vP i).b9)
    (fun i : Fin A.w6 => (A.vP i).b9)
  jNi : HEq (B.aaA.map '' B.acu)
    (A.aaA.map '' A.acu)
structure gEj
    {P₀ P₁ : aEX} {byG bhD : ℝ → l5.{u}}
    {cBL : ∀ t, RiemannianMetric 3 (byG t).carrier}
    {chm : ∀ t, RiemannianMetric 3 (bhD t).carrier} {T : ℝ}
    (A : aTG P₀ byG cBL T)
    (B : aTG P₁ bhD chm T) : Prop where
  gEk : B.kQ = A.kQ
  lJX : bhD B.kQ = byG A.kQ
  lJY : HEq B.aiO A.aiO
structure fUc
    {F : kW.{u}} (E : aC8 F) : Prop where
  nonempty : ∀ T hT [Nonempty (F.slice T).carrier]
    [Nonempty (E.extended.slice T).carrier], ∀ hT' : T ∈ E.extended.lG,
      eTn (F.event T hT) (E.extended.event T hT')
  vanishing : ∀ T hT [IsEmpty (F.slice T).carrier]
    [IsEmpty (E.extended.slice T).carrier], ∀ hT' : T ∈ E.extended.lG,
      gEj
        (F.aPe T hT) (E.extended.aPe T hT')
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M]
theorem bk1.x9K
    {g : RiemannianMetric 3 M} {N : d9 g}
    (cut : bk1 N) {x : M} (hC : Qn (connectedComponent x)) :
    Disjoint cut.tail (connectedComponent x) := by
  have hc : IsPreconnected cut.tail := by
    rw [cut.arX]
    exact isPreconnected_connectedComponentIn
  refine Set.disjoint_left.2 fun y hy hyC => ?_
  apply cut.chb (connectedComponent x) hC
  simpa only [← connectedComponent_eq hyC] using hc.subset_connectedComponent hy
theorem chc.xsm
    {g₀ : k5} {K : agd}
    {P : aEX} {slice : ℝ → l5.{u}}
    {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
    {E : amG g₀ K P slice metric T} (policy : chc E)
    {x : E.terminal.carrier} (hC : Qn (connectedComponent x))
    (nW : ∃ y ∈ connectedComponent x,
      E.aZZ.aF y ≤ (P.delta T * P.r T)⁻¹ ^ 2) :
    connectedComponent x ⊆ E.aaA.map '' E.acu := by
  rw [policy.c2l]
  obtain ⟨z, hz, hR⟩ := nW
  intro y hy
  refine ⟨⟨z, hR, ?_⟩, ?_⟩
  · simpa only [← connectedComponent_eq hz] using hy
  · intro htail
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 htail
    exact Set.disjoint_left.1 ((policy.cuts i).x9K hC) hi hy
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure a76 (K : agd) where
  n5 : k5
  anT : anL n5
  poF : anT.base.lifetime = 1
  epsilon : ℝ
  C : ℝ
  epsilon_pos : 0 < epsilon
  aiJ : epsilon < 1 / 2
  a3g : epsilon ≤ min (1 / 200) (K.a2X / 2)
  C_pos : 0 < C
  eca : 1 ≤ C
  x9n : K.C₀ ≤ C
  selector : pOS
  pUO : ∀ rho delta, 0 < rho → 0 < delta →
    selector.h rho delta ≤ K.a2X * rho
noncomputable def wO (j : ℕ) : ℝ := (2 : ℝ) ^ j / 32
def bJm (j : ℕ) : Set ℝ :=
  Set.Ico (wO j) (wO (j + 1))
def auk (j : ℕ) : Set ℝ :=
  if j = 0 then Set.Ico 0 (wO 0) else
    Set.Ico (wO (j - 1)) (wO j)
structure afC (K : agd) where
  setup : a76 K
  i : ℕ
  i_pos : 0 < i
  r : Fin (i + 1) → ℝ
  kappa : Fin (i + 1) → ℝ
  Delta : Fin (i + 1) → ℝ
  r_pos : ∀ j, 0 < r j
  aqS : ∀ j, 0 < kappa j
  cna : ∀ j, 0 < Delta j
  che : ∀ ⦃j k⦄, j.val ≤ k.val → r k ≤ r j
  c2n : ∀ ⦃j k⦄, j.val ≤ k.val → kappa k ≤ kappa j
  dpB : ∀ ⦃j k⦄, j.val ≤ k.val → Delta k ≤ Delta j
  r_zero : r ⟨0, Nat.zero_lt_succ _⟩ = setup.epsilon
  bd5 : ∀ j, r j ≤ setup.epsilon
  fZz : ∀ j, Delta j ≤ K.a2X
structure adG (F : kW.{u}) where
  H : ℝ
  bMv : 0 < H
  adn : Set.Ico 0 H ⊆ F.vO
  anT : anL F.n5
def adG.x9o {F : kW.{u}}
    (O : adG F)
    (anT : anL F.n5) :
    adG F :=
  { H := O.H
    bMv := O.bMv
    adn := O.adn
    anT := anT }
def adG.aUS
    {K : agd} {p : afC K}
    {F : kW.{u}} (O : adG F)
    (aPF : F.n5 = p.setup.n5) :
    adG F :=
  O.x9o (aPF ▸ p.setup.anT)
def apl (F : kW.{u})
    (J : Set ℝ) (r : ℝ) : Prop :=
  ∀ t ∈ J, t ∈ F.vO → ∀ x : (F.slice t).carrier,
    r⁻¹ ^ 2 ≤ (F.connection t).aF x →
      ajR F t x F.parameters.epsilon F.parameters.C
def cBJ (F : kW.{u})
    (J : Set ℝ) (kappa : ℝ) : Prop :=
  ∀ t ∈ J, t ∈ F.vO → ∀ x : (F.slice t).carrier,
    ¬ auT F t x →
    ∀ r : ℝ, 0 < r → r ≤ F.parameters.epsilon →
    ∀ e : rJ F (F.slice t) t 1
      (Set.Icc (-r ^ 2) 0) ((F.metric t).ball x r),
      (∀ (h : (0 : ℝ) ∈ Set.Icc (-r ^ 2) 0) y,
        y ∈ (F.metric t).ball x r → HEq (e.forward 0 h y) y) →
      (∀ s hs y, y ∈ (F.metric t).ball x r →
        (F.connection (t + s / 1)).iQ (e.forward s hs y) ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (kappa * r ^ 3) ≤
        m7 (F.metric t) ((F.metric t).ball x r)
def lJ9 (F : kW.{u})
    (J : Set ℝ) : Prop :=
  ∀ t ∈ J, t ∈ F.vO → ∀ x : (F.slice t).carrier,
    ¬ auT F t x →
    ∀ r : ℝ, 0 < r → r ≤ F.parameters.epsilon →
    ∀ e : rJ F (F.slice t) t 1
      (Set.Icc (-r ^ 2) 0) ((F.metric t).ball x r),
      (∀ h y, y ∈ (F.metric t).ball x r → HEq (e.forward 0 h y) y) →
      (∀ s hs y, y ∈ (F.metric t).ball x r →
        (F.connection (t + s / 1)).iQ
          (e.forward s hs y) ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (F.parameters.kappa t * r ^ 3) ≤
        m7 (F.metric t) ((F.metric t).ball x r)
def abg {F : kW.{u}}
    (O : adG F) : Set ℝ :=
  Set.Ico 0 O.H
structure apF {K : agd}
    (p : afC K)
    (F : kW.{u}) (O : adG F) : Prop where
  alW : F.n5 = p.setup.n5
  aZ0 : F.aj5 = K
  aaX : F.parameters.epsilon = p.setup.epsilon
  C_eq : F.parameters.C = p.setup.C
  admissible : ayj F
  amQ : ∀ t ∈ abg O,
    t ∈ F.vO → aUJ (F.connection t) t
  canonical : ∀ (j : Fin (p.i + 1)), j.val ≤ p.i →
    apl F
      (abg O ∩ auk j.val) (p.r j)
  asd : ∀ (j : Fin (p.i + 1)), j.val ≤ p.i →
    cBJ F (abg O ∩ auk j.val)
      (p.kappa j)
  eaY : ∀ (j : Fin (p.i + 1)), j.val ≤ p.i →
    ∀ t ∈ abg O ∩ auk j.val,
      F.parameters.delta t ≤ p.Delta j
  dD5 : ∀ (j : Fin (p.i + 1)), j.val ≤ p.i →
    ∀ t ∈ abg O ∩ auk j.val,
      F.parameters.r t = p.r j
  dD6 : ∀ (j : Fin (p.i + 1)), j.val ≤ p.i →
    ∀ t ∈ abg O ∩ auk j.val,
      F.parameters.kappa t = p.kappa j
  eaZ : ∀ (j : Fin (p.i + 1)), j.val ≤ p.i →
    ∀ t ∈ abg O ∩ auk j.val,
      F.parameters.h t = p.setup.selector.h
        (F.parameters.delta t * F.parameters.r t)
        (F.parameters.delta t)
def aOG {K : agd}
    (p : afC K) : Set ℝ :=
  Set.Ico (wO (p.i - 1))
    (wO (p.i + 1))
def cu7 {K : agd}
    (p : afC K) : Set ℝ :=
  Set.Ico 0 (wO p.i)
structure cbR {K : agd}
    (setup : a76 K) (F : kW.{u})
    (O : adG F) (start r cng : ℝ) : Prop where
  alW : F.n5 = setup.n5
  aZ0 : F.aj5 = K
  aaX : F.parameters.epsilon = setup.epsilon
  C_eq : F.parameters.C = setup.C
  iqh : ∀ t ∈ abg O ∩ Set.Ici start,
    r ≤ F.parameters.r t
  bcC : ∀ t ∈ abg O ∩ Set.Ici start,
    F.parameters.delta t ≤ cng
  h_eq : ∀ t ∈ abg O ∩ Set.Ici start,
    F.parameters.h t = setup.selector.h
      (F.parameters.delta t * F.parameters.r t) (F.parameters.delta t)
def iz3 (F : kW.{u})
    (J : Set ℝ) (r C : ℝ) : Prop :=
  ∀ t ∈ J, t ∈ F.vO → ∀ x : (F.slice t).carrier,
    r⁻¹ ^ 2 ≤ (F.connection t).aF x →
      aje (F.metric t) (F.connection t) x ≤
          C * (F.connection t).aF x ^ (3 / 2 : ℝ) ∧
        |(F.connection t).laplacian
            (F.connection t).aF x +
            2 * (F.connection t).z6 x| ≤
          C * (F.connection t).aF x ^ 2
def l6F (F : kW.{u})
    (J : Set ℝ) (r C : ℝ) : Prop :=
  ∀ a b : ℝ, ∀ hab : a < b, ∀ hJ : Set.Icc a b ⊆ F.vO,
    ∀ hS : Disjoint F.lG (Set.Ioc a b),
    ∀ x : (F.slice a).carrier, ∀ t ∈ J ∩ Set.Ioo a b,
      r⁻¹ ^ 2 ≤
          ((F.am3 a b hab hJ hS).flow.connection t).aF x →
        ∃ d : ℝ,
          Qq
            (fun s => ((F.am3 a b hab hJ hS).flow.connection s).aF x)
            d t ∧
          |d| ≤ C *
            (((F.am3 a b hab hJ hS).flow.connection t).aF x) ^ 2
end PoincareMT
end
section
open scoped Manifold ContDiff
universe u
namespace PoincareMT.az4
variable {slice : ℝ → l5.{u}}
    {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {p q : ℝ}
noncomputable def lJV (S : az4 slice metric p q)
    (tau : ℝ → ℝ) (aC3 : ∀ t ≤ q, tau t = t) :
    az4 (fun t => slice (tau t)) (fun t => metric (tau t)) p q := by
  have hp := aC3 p S.ordered.le
  refine {
    ordered := S.ordered
    flow := aIO.flow slice hp.symm S.flow
    identify := fun t => aIO.diffeomorph slice hp.symm
      (aC3 t.1 t.2.2).symm (S.identify t)
    bqI := ?_
    amg := ?_ }
  · intro x
    obtain ⟨y, rfl⟩ := (aIO.cBI slice p (tau p) hp.symm).surjective x
    exact (aIO.cJw slice hp.symm hp.symm
      (S.identify ⟨p, le_rfl, S.ordered.le⟩) y).trans
        (congrArg (aIO.cBI slice p (tau p) hp.symm)
          (S.bqI y))
  · intro t
    exact aIO.eTl slice metric hp.symm
      (aC3 t.1 t.2.2).symm S.flow t.1 (S.identify t) (S.amg t)
theorem wB4 (S : az4 slice metric p q)
    (tau : ℝ → ℝ) (aC3 : ∀ t ≤ q, tau t = t) (s t : Set.Icc p q)
    {x : (slice s.1).carrier} {y : (slice (tau s.1)).carrier} (hy : HEq y x) :
    HEq ((S.lJV tau aC3).transport s t y) (S.transport s t x) := by
  let S' := S.lJV tau aC3
  let c := aIO.identify slice tau p (aC3 p S.ordered.le)
  have hmap (r : Set.Icc p q) (z : (slice p).carrier) :
      S'.identify r (c z) =
        aIO.identify slice tau r.1 (aC3 r.1 r.2.2) (S.identify r z) :=
    aIO.cJw slice (aC3 p S.ordered.le).symm
      (aC3 r.1 r.2.2).symm (S.identify r) z
  have hsource : y = aIO.identify slice tau s.1 (aC3 s.1 s.2.2) x :=
    eq_of_heq (hy.trans (aIO.fT9 slice tau s.1
      (aC3 s.1 s.2.2) x).symm)
  have yQ : (S'.identify s).symm y = c ((S.identify s).symm x) := by
    apply (S'.identify s).injective
    change (S'.identify s) ((S'.identify s).symm y) =
      (S'.identify s) (c ((S.identify s).symm x))
    rw [Diffeomorph.apply_symm_apply, hmap, Diffeomorph.apply_symm_apply]
    exact hsource
  change HEq (S'.identify t ((S'.identify s).symm y)) _
  rw [yQ, hmap]
  exact aIO.fT9 slice tau t.1 (aC3 t.1 t.2.2) _
end PoincareMT.az4
end
section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.aTG
variable {P : aEX} {slice : ℝ → l5.{u}}
    {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
noncomputable def bF9 (E : aTG P slice metric T)
    (tau : ℝ → ℝ) (aC3 : ∀ t ≤ T, tau t = t) :
    aTG P (fun t => slice (tau t))
      (fun t => metric (tau t)) T := by
  have hm := aC3 E.kQ E.ag9.le
  refine {
    kQ := E.kQ
    ayz := E.ayz
    ag9 := E.ag9
    dTK := by rw [hm]; exact E.dTK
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
    bJi := E.bJi
    dcG := ?_
    aRp := E.aRp
    bF7 := E.bF7
    cm8 := ?_
    b14 := ?_ }
  all_goals
    try dsimp only [aIO.flow, aIO.diffeomorph] at *
    generalize hval : tau E.kQ = m at *
    clear hval
    subst m
  · apply E.dcG.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [aC3 t ht.le]
  · exact E.cm8
  · exact E.b14
variable (E : aTG P slice metric T)
    (tau : ℝ → ℝ) (aC3 : ∀ t ≤ T, tau t = t)
@[simp] theorem wBY : (E.bF9 tau aC3).kQ = E.kQ := rfl
@[simp] theorem wBZ :
    (E.bF9 tau aC3).aRp = E.aRp := rfl
@[simp] theorem ae7x :
    (E.bF9 tau aC3).bJi = E.bJi := rfl
theorem wB5 : HEq (E.bF9 tau aC3).aiO E.aiO :=
  aIO.lJS slice (aC3 E.kQ E.ag9.le).symm E.aiO
theorem fUa (t : Set.Ico E.kQ T)
    (x : (slice E.kQ).carrier) :
    (E.bF9 tau aC3).abr t
      (aIO.identify slice tau E.kQ (aC3 E.kQ E.ag9.le) x) =
        aIO.identify slice tau t.1 (aC3 t.1 t.2.2.le) (E.abr t x) :=
  aIO.cJw slice (aC3 E.kQ E.ag9.le).symm
    (aC3 t.1 t.2.2.le).symm (E.abr t) x
end PoincareMT.aTG
end
section
open scoped Manifold ContDiff
universe u
namespace PoincareMT.dpG
noncomputable def cutoff (a H t : ℝ) : ℝ :=
  if t ∈ Set.Ico a H then (t + H) / 2 else (a + H) / 2
theorem dcJ {a H : ℝ} (haH : a < H) (t : ℝ) :
    a < cutoff a H t ∧ cutoff a H t < H := by
  classical
  unfold cutoff
  split_ifs with ht
  · constructor <;> linarith [ht.1, ht.2]
  · constructor <;> linarith
theorem fUe {a H t : ℝ} (ht : t ∈ Set.Ico a H) : t < cutoff a H t := by
  rw [cutoff, if_pos ht]
  linarith [ht.2]
variable (F : kW.{u}) {a H : ℝ} (haH : a < H)
    (hI : Set.Ico a H ⊆ F.vO)
    (hS : Disjoint F.lG (Set.Ioo a H))
noncomputable def eTo (t : ℝ) : az4 F.slice F.metric a (cutoff a H t) :=
  cuJ F hI hS (cutoff a H t) (dcJ haH t).1 (dcJ haH t).2
noncomputable def metric (t : ℝ) : RiemannianMetric 3 (F.slice a).carrier :=
  (eTo F haH hI hS t).flow.metric t
noncomputable def connection (t : ℝ) : aO (metric F haH hI hS t) :=
  (eTo F haH hI hS t).flow.connection t
noncomputable def identify (t : Set.Ico a H) :
    Qx (𝓡 3) (𝓡 3) (F.slice a).carrier (F.slice t.1).carrier ∞ :=
  (eTo F haH hI hS t).identify ⟨t.1, t.2.1, (fUe t.2).le⟩
theorem pnb (t : Set.Ico a H) (b : ℝ) (hab : a < b) (hbH : b < H)
    (htb : t.1 ≤ b) :
    ⇑(identify F haH hI hS t) =
      (cuJ F hI hS b hab hbH).identify ⟨t.1, t.2.1, htb⟩ :=
  pnc F hI hS _ _ (dcJ haH t).1 (dcJ haH t).2
    hab hbH t ⟨t.2.1, (fUe t.2).le⟩ ⟨t.2.1, htb⟩
theorem pnd (t : ℝ) (ht : t ∈ Set.Ico a H)
    (b : ℝ) (hab : a < b) (hbH : b < H) (htb : t ≤ b) :
    metric F haH hI hS t = (cuJ F hI hS b hab hbH).flow.metric t :=
  wCo F hI hS _ _ (dcJ haH t).1 (dcJ haH t).2
    hab hbH t ⟨ht.1, (fUe ht).le⟩ ⟨ht.1, htb⟩
theorem bqI (x : (F.slice a).carrier) :
    identify F haH hI hS ⟨a, le_rfl, haH⟩ x = x :=
  (eTo F haH hI hS a).bqI x
theorem amg (t : Set.Ico a H) (x : (F.slice a).carrier)
    (v w : Qb (𝓡 3) x) :
    (F.metric t.1).inner (identify F haH hI hS t x)
      (mfderiv (𝓡 3) (𝓡 3) (identify F haH hI hS t) x v)
      (mfderiv (𝓡 3) (𝓡 3) (identify F haH hI hS t) x w) =
        (metric F haH hI hS t).inner x v w :=
  (eTo F haH hI hS t).amg ⟨t.1, t.2.1, (fUe t.2).le⟩ x v w
theorem ea3 (b c : ℝ) (hbc : b < c)
    (hJ : Set.Icc b c ⊆ F.vO)
    (hfree : Disjoint F.lG (Set.Ioc b c))
    (s t : ℝ) (hs : s ∈ Set.Icc b c) (ht : t ∈ Set.Icc b c)
    (hs' : s ∈ Set.Ico a H) (ht' : t ∈ Set.Ico a H) (x : (F.slice a).carrier) :
    (F.am3 b c hbc hJ hfree).transport ⟨s, hs⟩ ⟨t, ht⟩
      (identify F haH hI hS ⟨s, hs'⟩ x) = identify F haH hI hS ⟨t, ht'⟩ x := by
  obtain ⟨d, hd, hdH⟩ := exists_between (max_lt hs'.2 ht'.2)
  have hsd : s < d := (le_max_left _ _).trans_lt hd
  have htd : t < d := (le_max_right _ _).trans_lt hd
  have had : a < d := hs'.1.trans_lt hsd
  rw [pnb F haH hI hS ⟨s, hs'⟩ d had hdH hsd.le,
    pnb F haH hI hS ⟨t, ht'⟩ d had hdH htd.le]
  have hc := F.clT b c a d hbc hJ hfree had
    (fun _ hu => hI ⟨hu.1, hu.2.trans_lt hdH⟩)
    (hS.mono_right (show Set.Ioc a d ⊆ Set.Ioo a H from
      fun _ hu => ⟨hu.1, hu.2.trans_lt hdH⟩)) s t
    hs ht ⟨hs'.1, hsd.le⟩ ⟨ht'.1, htd.le⟩
    ((cuJ F hI hS d had hdH).identify ⟨s, hs'.1, hsd.le⟩ x)
  simpa only [cuJ, az4.transport,
    Diffeomorph.symm_apply_apply] using hc
end PoincareMT.dpG
end
section
universe u
namespace PoincareMT
noncomputable def c2Z.jY1
    {epsilon C a1Z : ℝ}
    (S : c2Z.{u} epsilon C a1Z)
    (factor bound : ℝ) (xg : 0 < factor) (hbound : 0 < bound) :
    c2Z.{u} epsilon C a1Z where
  h := fun rho delta => min (S.h rho delta) (min (factor * rho) bound)
  h_pos := fun rho delta hr hd =>
    lt_min (S.h_pos rho delta hr hd) (lt_min (mul_pos xg hr) hbound)
  h_le := fun rho delta hr hd =>
    (min_le_left _ _).trans (S.h_le rho delta hr hd)
  fT5 := by
    intro delta hd rho hr gIb hr' hle
    exact min_le_min (S.fT5 delta hd hr hr' hle)
      (min_le_min (mul_le_mul_of_nonneg_left hle xg.le) le_rfl)
  fT4 := by
    intro rho hr delta hd aNH hd' hle
    exact min_le_min (S.fT4 rho hr hd hd' hle) le_rfl
  ecS := fun rho delta hr hd =>
    (min_le_left _ _).trans (S.ecS rho delta hr hd)
  gIM := by
    intro rho delta a hr hd ha hle
    exact S.gIM rho delta a hr hd ha (hle.trans (min_le_left _ _))
theorem c2Z.p1e
    {epsilon C a1Z : ℝ}
    (S : c2Z.{u} epsilon C a1Z)
    (factor bound : ℝ) (xg : 0 < factor) (hbound : 0 < bound)
    (rho delta : ℝ) :
    (S.jY1 factor bound xg hbound).h rho delta ≤ factor * rho :=
  (min_le_right _ _).trans (min_le_left _ _)
theorem c2Z.p1g
    {epsilon C a1Z : ℝ}
    (S : c2Z.{u} epsilon C a1Z)
    (factor bound : ℝ) (xg : 0 < factor) (hbound : 0 < bound)
    (rho delta : ℝ) :
    (S.jY1 factor bound xg hbound).h rho delta ≤ bound :=
  (min_le_right _ _).trans (min_le_right _ _)
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aC8
variable {F : kW.{u}} (E : aC8 F)
  {C : l5.{u}} {a q : ℝ} {J : Set ℝ} {U : Set C.carrier}
theorem iAp (d : rJ F C a q J U)
    (l r : ℝ) (hlr : l < r) (hJ : Icc l r ⊆ E.extended.vO)
    (hfree : Disjoint E.extended.lG (Ioc l r))
    (s : ℝ) (hs : s ∈ J) (t : ℝ) (ht : t ∈ J)
    (hs' : a + s / q ∈ Icc l r) (ht' : a + t / q ∈ Icc l r)
    (x : C.carrier) (hx : x ∈ U) :
    (E.extended.am3 l r hlr hJ hfree).transport
        ⟨a + s / q, hs'⟩ ⟨a + t / q, ht'⟩
        (E.identify (a + s / q) (d.afN ⟨s, hs, rfl⟩) (d.forward s hs x)) =
      E.identify (a + t / q) (d.afN ⟨t, ht, rfl⟩) (d.forward t ht x) := by
  by_cases lB : a + s / q = a + t / q
  · have hst : s = t := by
      have hdiv : s / q = t / q := add_left_cancel lB
      simpa only [div_mul_cancel₀ _ d.iO.ne'] using
        congrArg (fun z : ℝ => z * q) hdiv
    subst t
    simp [az4.transport]
  · let b := min (a + s / q) (a + t / q)
    let c := max (a + s / q) (a + t / q)
    have hbc : b < c := min_lt_max.mpr lB
    have hold : Icc b c ⊆ F.vO :=
      F.aJc.uIcc_subset (d.afN ⟨s, hs, rfl⟩)
        (d.afN ⟨t, ht, rfl⟩)
    have hin : Ioc b c ⊆ Ioc l r := by
      intro z hz
      exact ⟨lt_of_le_of_lt (le_min hs'.1 ht'.1) hz.1,
        hz.2.trans (max_le hs'.2 ht'.2)⟩
    have f0o : Disjoint E.extended.lG (Ioc b c) :=
      hfree.mono_right hin
    have p1m : Disjoint F.lG (Ioc b c) := by
      rw [Set.disjoint_left]
      intro z hz hzi
      exact Set.disjoint_left.mp f0o
        ((E.bXF z (hold ⟨hzi.1.le, hzi.2⟩)).mpr hz) hzi
    have hsb : a + s / q ∈ Icc b c := ⟨min_le_left _ _, le_max_left _ _⟩
    have htb : a + t / q ∈ Icc b c := ⟨min_le_right _ _, le_max_right _ _⟩
    rw [E.extended.clT l r b c hlr hJ hfree hbc
      (hold.trans E.bhC) f0o _ _ hs' ht' hsb htb]
    rw [E.eaU b c hbc hold p1m (hold.trans E.bhC)
      f0o ⟨_, hsb⟩ ⟨_, htb⟩]
    rw [d.aNd b c hbc hold p1m s hs t ht hsb htb x hx]
end PoincareMT.aC8
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.wI
theorem pNd
    (F : kW.{u}) {t L : ℝ} (hT : t ∈ F.lG)
    [Nonempty (F.slice t).carrier]
    (hcap : ∀ i : Fin (F.event t hT).w6,
      ∀ y ∈ ((F.event t hT).caps i).carrier,
        L < (F.connection t).aF y) :
    {y | (F.connection t).aF y ≤ L} ⊆
      interior (F.event t hT).at5 := by
  let event := F.event t hT
  let U : Set (F.slice t).carrier := (⋃ i, (event.caps i).carrier)ᶜ
  have hU : IsOpen U :=
    (isClosed_iUnion_of_finite (fun i => (event.caps i).cBG.isClosed)).isOpen_compl
  have hret : U ⊆ event.at5 := by
    intro y hy
    have hcover : y ∈ event.at5 ∪ ⋃ i, (event.caps i).carrier := by
      rw [event.b13]
      exact mem_univ _
    exact hcover.resolve_right hy
  intro y hy
  apply interior_maximal hret hU
  intro hmem
  obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
  exact not_lt_of_ge hy (hcap i y hi)
end PoincareMT.Proofs.wI
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
namespace cTq
variable {S : l5.{u}} {length : ℝ} {center : S.carrier}
theorem aCc (P : cTq S length center) : center ∈ P.carrier := by
  obtain ⟨q, hq⟩ := P.brd
  rw [← P.baW]
  exact ⟨(q, 0), ⟨Set.mem_univ _, neg_lt_zero.mpr P.length_pos, P.length_pos⟩, hq⟩
noncomputable def restrict (P : cTq S length center)
    (radius : ℝ) (aao : 0 < radius) (hle : radius ≤ length) :
    cTq S radius center where
  length_pos := aao
  carrier := P.carrier ∩ P.inverse ⁻¹' (Set.univ ×ˢ Set.Ioo (-radius) radius)
  rO := P.yF.continuousOn.isOpen_inter_preimage
    P.rO (isOpen_univ.prod isOpen_Ioo)
  coordinate := P.coordinate
  inverse := P.inverse
  baW := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : z ∈ Set.univ ×ˢ Set.Ioo (-length) length :=
        ⟨hz.1, lt_of_le_of_lt (neg_le_neg hle) hz.2.1, lt_of_lt_of_le hz.2.2 hle⟩
      refine ⟨?_, ?_⟩
      · rw [← P.baW]
        exact Set.mem_image_of_mem P.coordinate hz'
      · simpa only [Set.mem_preimage, P.aZ1 hz'] using hz
    · intro hx
      refine ⟨P.inverse x, hx.2, P.aZ2 hx.1⟩
  aZ1 := fun z hz => P.aZ1
    ⟨hz.1, lt_of_le_of_lt (neg_le_neg hle) hz.2.1, lt_of_lt_of_le hz.2.2 hle⟩
  aZ2 := fun x hx => P.aZ2 hx.1
  inverse_domain := fun x hx => hx.2.2
  av5 := P.av5.mono fun z hz =>
    ⟨hz.1, lt_of_le_of_lt (neg_le_neg hle) hz.2.1, lt_of_lt_of_le hz.2.2 hle⟩
  yF := P.yF.mono Set.inter_subset_left
  brd := P.brd
theorem restrict_subset (P : cTq S length center)
    (radius : ℝ) (aao : 0 < radius) (hle : radius ≤ length) :
    (P.restrict radius aao hle).carrier ⊆ P.carrier :=
  Set.inter_subset_left
end cTq
namespace a1Y
variable {epsilon beta : ℝ} (I : a1Y.{u} epsilon beta)
theorem yqN :
    I.aBI + I.aNh.b9.scale ^ 2 ≤ I.cJZ := by
  have hs : -I.aBI - I.aNh.b9.scale ^ 2 <
      -I.aBI := by nlinarith [sq_pos_of_pos I.aNh.b9.iO]
  have h := (Set.Ioc_subset_Ioc_iff hs).mp I.aNh.jMY
  linarith [h.2]
theorem yqO (h : 1 ≤ I.cJZ) :
    ∀ t ∈ Set.Ioc (-1 : ℝ) 0, t < -I.aBI →
      t ∈ Set.Ioc (-I.cJZ) (-I.aBI) := by
  intro t ht beh
  exact ⟨lt_of_le_of_lt (neg_le_neg h) ht.1, beh.le⟩
end a1Y
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.M45
variable {ι E F : Type*} [Qf E] [Ql ℝ E]
  [Qf F] [Ql ℝ F]
namespace aSW
variable {l : Filter ι} {x : ι → E} {f g : ι → E → F}
theorem congr (hf : aSW f x l)
    (heq : ∀ i, f i =ᶠ[𝓝 (x i)] g i) : aSW g x l := by
  intro m
  have h : (fun i => iteratedFDeriv ℝ m (f i) (x i)) =
      fun i => iteratedFDeriv ℝ m (g i) (x i) := by
    funext i
    exact ((heq i).iteratedFDeriv (𝕜 := ℝ) m).self_of_nhds
  rw [← h]
  exact hf m
theorem add (hf : aSW f x l) (hg : aSW g x l)
    (hfs : ∀ i, Qp ℝ ∞ (f i) (x i))
    (hgs : ∀ i, Qp ℝ ∞ (g i) (x i)) :
    aSW (fun i y => f i y + g i y) x l := by
  intro m
  simpa only [fun_iteratedFDeriv_add_apply
    ((hfs _).of_le (by exact_mod_cast le_top))
    ((hgs _).of_le (by exact_mod_cast le_top)), add_zero]
    using (hf m).add (hg m)
theorem sub (hf : aSW f x l) (hg : aSW g x l)
    (hfs : ∀ i, Qp ℝ ∞ (f i) (x i))
    (hgs : ∀ i, Qp ℝ ∞ (g i) (x i)) :
    aSW (fun i y => f i y - g i y) x l := by
  intro m
  simpa only [fun_iteratedFDeriv_sub_apply
    ((hfs _).of_le (by exact_mod_cast le_top))
    ((hgs _).of_le (by exact_mod_cast le_top)), sub_self]
    using (hf m).sub (hg m)
theorem smul (hf : aSW f x l) {c : ι → ℝ}
    (hc : l.IsBoundedUnder (· ≤ ·) (fun i => ‖c i‖))
    (hfs : ∀ i, Qp ℝ ∞ (f i) (x i)) :
    aSW (fun i y => c i • f i y) x l := by
  intro m
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hz : Tendsto (fun i => ‖iteratedFDeriv ℝ m (f i) (x i)‖) l (𝓝 0) := by
    simpa only [norm_zero] using (hf m).norm
  have hb : l.IsBoundedUnder (· ≤ ·) (fun i => ‖‖c i‖‖) := by
    simpa only [norm_norm] using hc
  simpa only [iteratedFDeriv_const_smul_apply'
    ((hfs _).of_le (by exact_mod_cast le_top)),
    norm_smul, Real.norm_eq_abs, abs_abs, mul_comm] using hz.zero_mul_isBoundedUnder_le hb
end aSW
theorem a9m.yqg {l : Filter ι} {x : ι → E}
    {f g : ι → E → F} {f0 : E → F} {x0 : E}
    (hf : a9m f x f0 x0 l) (hg : a9m g x f0 x0 l)
    (hfs : ∀ i, Qp ℝ ∞ (f i) (x i))
    (hgs : ∀ i, Qp ℝ ∞ (g i) (x i)) :
    aSW (fun i y => f i y - g i y) x l := by
  intro m
  simpa only [fun_iteratedFDeriv_sub_apply
    ((hfs _).of_le (by exact_mod_cast le_top))
    ((hgs _).of_le (by exact_mod_cast le_top)), sub_self]
    using (hf m).sub (hg m)
end PoincareMT.M45
end
section
namespace PoincareMT.adY
noncomputable def fWD (g₀ : k5)
    (q C R upper : ℝ) (comparison : ℝ → ℝ)
    (hq : 100 < q) (hC : 100 * q < C) (hR : 0 < R) (j4 : 0 < upper)
    (mK : ∀ eta : ℝ, 0 < eta → 0 < comparison eta) :
    agd where
  C₀ := C
  q := q
  R₀ := R
  a2X := (iuB g₀ j4).choose
  lTI := by linarith
  xe1 := by linarith
  q_pos := by linarith
  xe2 := by linarith
  fWB := hR
  eb4 := (iuB g₀ j4).choose_spec.1
  eUB := (iuB g₀ j4).choose_spec.2.1
  cBN := comparison
  iq3 := mK
theorem xe5 (g₀ : k5)
    (q C R upper : ℝ) (comparison : ℝ → ℝ)
    (hq : 100 < q) (hC : 100 * q < C) (hR : 0 < R) (j4 : 0 < upper)
    (mK : ∀ eta : ℝ, 0 < eta → 0 < comparison eta)
    (hA : 100 * (4 + g₀.s9.radius) ^ 2 < q) :
    gGM g₀
      (fWD g₀ q C R upper comparison hq hC hR j4 mK) :=
  xg8 g₀ _ hq hA
theorem xe6 (g₀ : k5)
    (q C R upper : ℝ) (comparison : ℝ → ℝ)
    (hq : 100 < q) (hC : 100 * q < C) (hR : 0 < R) (j4 : 0 < upper)
    (mK : ∀ eta : ℝ, 0 < eta → 0 < comparison eta) :
    (fWD g₀ q C R upper comparison hq hC hR j4 mK).a2X ≤
      upper :=
  (iuB g₀ j4).choose_spec.2.2.1
theorem xe7 (g₀ : k5)
    (q C R upper : ℝ) (comparison : ℝ → ℝ)
    (hq : 100 < q) (hC : 100 * q < C) (hR : 0 < R) (j4 : 0 < upper)
    (mK : ∀ eta : ℝ, 0 < eta → 0 < comparison eta)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hle : epsilon ≤
      (fWD g₀ q C R upper comparison hq hC hR j4 mK).a2X) :
    4 + g₀.s9.radius < epsilon⁻¹ :=
  (iuB g₀ j4).choose_spec.2.2.2 epsilon hepsilon hle
end PoincareMT.adY
end
section
open scoped Manifold ContDiff Bundle ENNReal
open MeasureTheory
namespace PoincareMT.adY
theorem xja (r : ℝ) : Qq at7 (ahs 0) r := by
  rw [show at7 = fun t => t • ahs 0 from funext cTj]
  convert! (hasDerivAt_id r).smul_const (ahs 0) using 1
  simp
theorem xjb (r : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) at7 r 1 = ahs 0 := by
  rw [mfderiv_eq_fderiv, (xja r).hasFDerivAt.fderiv]
  change (1 : ℝ) • ahs 0 = ahs 0
  exact one_smul ℝ (ahs 0)
theorem xjc (g₀ : k5) {a b : ℝ} (hab : a ≤ b) :
    g₀.metric.pathELength at7 a b =
      ENNReal.ofReal (acJ g₀ b - acJ g₀ a) := by
  let : Bundle.RiemannianBundle
      (Qb (𝓡 3) : cZ → Type _) :=
    ⟨g₀.metric.toRiemannianMetric⟩
  have hc := (ewQ g₀).continuous
  change Manifold.pathELength (𝓡 3) at7 a b = _
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  calc
    _ = ∫⁻ t in Set.Icc a b, ENNReal.ofReal (aEe g₀ t) := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t _
      dsimp only
      erw [← ofReal_norm, norm_eq_sqrt_real_inner]
      change ENNReal.ofReal (Real.sqrt (g₀.metric.inner (at7 t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) at7 t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) at7 t 1))) = _
      rw [xjb]
      rfl
    _ = ENNReal.ofReal (∫ t in Set.Icc a b, aEe g₀ t) := by
      symm
      exact ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc
        (Filter.Eventually.of_forall fun t => (bDh g₀ t).le)
    _ = ENNReal.ofReal (∫ t in a..b, aEe g₀ t) := by
      rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
    _ = _ := by
      congr 1
      exact (intervalIntegral.integral_interval_sub_left
        (hc.intervalIntegrable 0 b) (hc.intervalIntegrable 0 a)).symm
theorem lUP (g₀ : k5)
    {a b : ℝ} (hab : a ≤ b) :
    g₀.metric.edist (at7 a) (at7 b) ≤
      ENNReal.ofReal (acJ g₀ b - acJ g₀ a) := by
  let : Bundle.RiemannianBundle
      (Qb (𝓡 3) : cZ → Type _) :=
    ⟨g₀.metric.toRiemannianMetric⟩
  have hp : g₀.metric.edist (at7 a) (at7 b) ≤
      g₀.metric.pathELength at7 a b :=
    Manifold.riemannianEDist_le_pathELength
      (lU0.contMDiff.of_le (by norm_num)).contMDiffOn rfl rfl hab
  exact hp.trans_eq (xjc g₀ hab)
theorem xjd (g₀ : k5) (a b : ℝ) :
    g₀.metric.edist (at7 a) (at7 b) ≤
      edist (acJ g₀ a) (acJ g₀ b) := by
  have hmono := (aRr g₀).monotone
  rcases le_total a b with hab | hba
  · rw [edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hmono hab)), neg_sub]
    exact lUP g₀ hab
  · let : Bundle.RiemannianBundle
        (Qb (𝓡 3) : cZ → Type _) :=
      ⟨g₀.metric.toRiemannianMetric⟩
    have hcomm : g₀.metric.edist (at7 a) (at7 b) =
        g₀.metric.edist (at7 b) (at7 a) := Manifold.riemannianEDist_comm
    rw [hcomm, edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono hba))]
    exact lUP g₀ hba
end PoincareMT.adY
end
section
open scoped RealInnerProductSpace
namespace PoincareMT.adY
theorem xjq (g₀ : k5) (r : ℝ)
    (v w : cZ) :
    g₀.metric.inner (at7 r) v w =
      anU g₀ r * inner ℝ v w +
        (ai8 g₀ r - anU g₀ r) * v 0 * w 0 := by
  rw [lUM]
  simp [PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply]
  ring
theorem iuF (g₀ : k5)
    (x : cZ) (hx : x ≠ 0) (v w : cZ) :
    g₀.metric.inner x v w =
      anU g₀ ‖x‖ * inner ℝ v w +
        (ai8 g₀ ‖x‖ - anU g₀ ‖x‖) *
          inner ℝ (‖x‖⁻¹ • x) v * inner ℝ (‖x‖⁻¹ • x) w := by
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : cZ := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, hxnorm.ne']
  obtain ⟨L, hdet, hLu⟩ := lU1 u hu
  have hLx : L (at7 ‖x‖) = x := by
    rw [cTj, map_smul, hLu]
    simp [u, smul_smul, hxnorm.ne']
  have hv : (L.symm v) 0 = inner ℝ u v := by
    rw [← hLu, L.inner_map_eq_flip]
    simp [ahs, EuclideanSpace.inner_single_left]
  have hw : (L.symm w) 0 = inner ℝ u w := by
    rw [← hLu, L.inner_map_eq_flip]
    simp [ahs, EuclideanSpace.inner_single_left]
  have d7 := lU2 g₀ L hdet
    (at7 ‖x‖) (L.symm v) (L.symm w)
  rw [hLx, L.apply_symm_apply, L.apply_symm_apply] at d7
  rw [d7, xjq, L.symm.inner_map_map, hv, hw]
end PoincareMT.adY
end
section
universe u
namespace PoincareMT.M32
open scoped Manifold ContDiff ENNReal
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
theorem xWe
    (L : akC.{u} (acV ⊤)) {κ : ℝ}
    (I : cS4 L κ) (t : ℝ) (ht : t ≤ 0)
    (x : L.carrier.carrier) :
    letI : Jb L.carrier.carrier := L.connectedSpace
    (I.certificate.solution.flow.connection t).aF x =
      (L.flow.connection t).aF x := by
  let : Jb L.carrier.carrier := L.connectedSpace
  have z4 :
      (⟨I.certificate.solution.flow.metric t, I.certificate.solution.flow.connection t⟩ :
        Σ g : RiemannianMetric 3 L.carrier.carrier, aO g) =
      ⟨L.flow.metric t, L.flow.connection t⟩ :=
    Sigma.ext (I.certificate.ahN t ht) (I.a9U t ht)
  have hscalar := congrArg
    (fun d : Σ g : RiemannianMetric 3 L.carrier.carrier, aO g =>
      d.2.aF x) z4
  exact hscalar
theorem pQG
    (L : akC.{u} (acV ⊤)) {κ : ℝ}
    (I : cS4 L κ) (t : ℝ) (ht : t ≤ 0)
    (x : L.carrier.carrier) :
    letI : Jb L.carrier.carrier := L.connectedSpace
    (I.certificate.solution.flow.connection t).iQ x =
      (L.flow.connection t).iQ x := by
  let : Jb L.carrier.carrier := L.connectedSpace
  have z4 :
      (⟨I.certificate.solution.flow.metric t, I.certificate.solution.flow.connection t⟩ :
        Σ g : RiemannianMetric 3 L.carrier.carrier, aO g) =
      ⟨L.flow.metric t, L.flow.connection t⟩ :=
    Sigma.ext (I.certificate.ahN t ht) (I.a9U t ht)
  have hnorm := congrArg
    (fun d : Σ g : RiemannianMetric 3 L.carrier.carrier, aO g =>
      d.2.iQ x) z4
  exact hnorm
end PoincareMT.M32
end
section
open scoped ENNReal Topology
universe u
namespace PoincareMT.M32
noncomputable def iyH
    {F : uO.{u}} {C : l5.{u}}
    {origin scale : ℝ} {I J : Set ℝ} {U : Set C.carrier}
    (e : abI F C origin scale I U) (hJI : J ⊆ I) :
    abI F C origin scale J U where
  iO := e.iO
  forward s hs := e.forward s (hJI hs)
  inverse s hs := e.inverse s (hJI hs)
  aa6 s hs := e.aa6 s (hJI hs)
  yF s hs := e.yF s (hJI hs)
  tA s hs := e.tA s (hJI hs)
  z7 s hs := e.z7 s (hJI hs)
  embedding := e.embedding.comp
    ((Topology.IsEmbedding.inclusion hJI).prodMap Topology.IsEmbedding.id)
  aAZ s hs x hx := by
    obtain ⟨b, y, delta, hdelta, hlocal⟩ := e.aAZ s (hJI hs) x hx
    exact ⟨b, y, delta, hdelta, fun s' hs' hdist => hlocal s' (hJI hs') hdist⟩
noncomputable def xWV
    {S : aew.{u}} {k : ℕ} {A T T' kappa r₀ : ℝ}
    (L : bAW S k A T' kappa r₀) (hTT' : T ≤ T') :
    bAW S k A T kappa r₀ := by
  have hI : Set.Ioc (-T) 0 ⊆ Set.Ioc (-T') 0 := by
    intro s hs
    exact ⟨(neg_le_neg hTT').trans_lt hs.1, hs.2⟩
  exact {
    embedding := iyH L.embedding hI
    aL2 := fun hzero x hx => L.aL2 (hI hzero) x hx
    asd := fun s hs x hx => L.asd s (hI hs) x hx }
noncomputable def xVa
    {S : aew.{u}} {epsilon C kappa r₀ mu c : ℝ}
    (H : bf6 S epsilon C kappa r₀ mu) (hc : 0 < c)
    (agz : ∀ n : ℕ, ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in Filter.atTop,
      Nonempty (bAW S k A ((n : ℝ) * c) kappa r₀)) :
    cS5 S epsilon C kappa r₀ mu ⊤ where
  tobf6 := H
  cSP := by simp
  aHW T _ _ A hA := by
    obtain ⟨n, hn⟩ := exists_nat_gt (T / c)
    have hT : T ≤ (n : ℝ) * c := ((div_lt_iff₀ hc).mp hn).le
    filter_upwards [agz n A hA] with k hk
    exact hk.map fun L => xWV L hT
end PoincareMT.M32
end
section
open Set Function
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
private theorem xX8 {α : Type*} (I : α → Set ℝ)
    (hI : ∀ i, (I i).OrdConnected) (hdir : Directed (· ⊆ ·) I)
    {x : ℝ} (hx : x ∈ ⋃ i, I i) :
    ∃ i, x ∈ I i ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ ⋃ i, I i, |y - x| < δ → y ∈ I i := by
  obtain ⟨i₀, hx₀⟩ := mem_iUnion.mp hx
  have hleft : ∃ i, x ∈ I i ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ ⋃ i, I i, y ≤ x → x - y < δ → y ∈ I i := by
    by_cases h : ∃ a ∈ ⋃ i, I i, a < x
    · obtain ⟨a, ha, hax⟩ := h
      obtain ⟨ia, ha⟩ := mem_iUnion.mp ha
      obtain ⟨i, hi₀, hia⟩ := hdir i₀ ia
      refine ⟨i, hi₀ hx₀, x - a, sub_pos.mpr hax, ?_⟩
      intro y _ hy hδ
      exact (hI i).out (hia ha) (hi₀ hx₀) ⟨by linarith, hy⟩
    · refine ⟨i₀, hx₀, 1, zero_lt_one, ?_⟩
      intro y hy hyx _
      have : x ≤ y := le_of_not_gt (fun hxy => h ⟨y, hy, hxy⟩)
      exact le_antisymm hyx this ▸ hx₀
  have hright : ∃ i, x ∈ I i ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ ⋃ i, I i, x ≤ y → y - x < δ → y ∈ I i := by
    by_cases h : ∃ b ∈ ⋃ i, I i, x < b
    · obtain ⟨b, hb, hxb⟩ := h
      obtain ⟨ib, hb⟩ := mem_iUnion.mp hb
      obtain ⟨i, hi₀, hib⟩ := hdir i₀ ib
      refine ⟨i, hi₀ hx₀, b - x, sub_pos.mpr hxb, ?_⟩
      intro y _ hy hδ
      exact (hI i).out (hi₀ hx₀) (hib hb) ⟨hy, by linarith⟩
    · refine ⟨i₀, hx₀, 1, zero_lt_one, ?_⟩
      intro y hy hxy _
      have : y ≤ x := le_of_not_gt (fun hyx => h ⟨y, hy, hyx⟩)
      exact le_antisymm this hxy ▸ hx₀
  obtain ⟨iL, hxL, δL, hδL, hL⟩ := hleft
  obtain ⟨iR, hxR, δR, hδR, hR⟩ := hright
  obtain ⟨i, hiL, hiR⟩ := hdir iL iR
  refine ⟨i, hiL hxL, min δL δR, lt_min hδL hδR, ?_⟩
  intro y hy hδ
  obtain ⟨hδL', xX9⟩ := lt_min_iff.mp hδ
  rcases le_total y x with hyx | hxy
  · exact hiL (hL y hy hyx (by linarith [neg_le_abs (y - x)]))
  · exact hiR (hR y hy hxy (lt_of_le_of_lt (le_abs_self _) xX9))
private structure bpb (F : uO.{u}) (origin scale : ℝ) where
  domain : Set ℝ
  connected : domain.OrdConnected
  value : ∀ s, s ∈ domain → (F.slice (origin + s / scale)).carrier
  continuous : Qh (fun s : domain => (⟨origin + s.1 / scale, value s.1 s.2⟩ : F.point))
  vertical : ∀ s, s ∈ domain →
    ∃ b, ∃ y : (F.box b).carrier.carrier, ∃ δ : ℝ, 0 < δ ∧
      ∀ s' hs', |s' - s| < δ → ∃ hb : origin + s' / scale ∈ (F.box b).interval,
        value s' hs' = (F.box b).forward (origin + s' / scale) hb y
private def bpb.Extends {F : uO.{u}} {origin scale : ℝ}
    (a b : bpb F origin scale) : Prop :=
  ∃ h : a.domain ⊆ b.domain, ∀ s hs, b.value s (h hs) = a.value s hs
private theorem bpb.Extends.refl {F : uO.{u}} {origin scale : ℝ}
    (a : bpb F origin scale) : a.Extends a := ⟨Subset.rfl, fun _ _ => rfl⟩
private theorem bpb.Extends.trans {F : uO.{u}} {origin scale : ℝ}
    {a b c : bpb F origin scale} (hab : a.Extends b) (hbc : b.Extends c) :
    a.Extends c := by
  obtain ⟨hab, eab⟩ := hab
  obtain ⟨hbc, ebc⟩ := hbc
  exact ⟨hab.trans hbc, fun s hs => (ebc s (hab hs)).trans (eab s hs)⟩
private def bpb.jWc {F : uO.{u}}
    {p : F.point} {scale : ℝ} {I : Set ℝ}
    (e : abI F (F.slice p.1) p.1 scale I {p.2})
    (hI : I.OrdConnected) : bpb F p.1 scale where
  domain := I
  connected := hI
  value s hs := e.forward s hs p.2
  continuous := e.embedding.continuous.comp
    (continuous_id.prodMk (continuous_const
      (y := (⟨p.2, mem_singleton p.2⟩ : ({p.2} : Set (F.slice p.1).carrier)))))
  vertical s hs := e.aAZ s hs p.2 (mem_singleton p.2)
private noncomputable def bpb.toCylinder {F : uO.{u}}
    {p : F.point} {scale : ℝ} (w : bpb F p.1 scale) (jg : 0 < scale) :
    abI F (F.slice p.1) p.1 scale w.domain {p.2} where
  iO := jg
  forward s hs _ := w.value s hs
  inverse _ _ _ := p.2
  aa6 _ _ := contMDiffOn_const
  yF _ _ := contMDiffOn_const
  tA _ _ x hx := (mem_singleton_iff.mp hx).symm
  z7 _ _ _ hx := by obtain ⟨x, _, rfl⟩ := hx; rfl
  embedding := by
    let f : w.domain → F.point := fun s => ⟨p.1 + s.1 / scale, w.value s.1 s.2⟩
    have hf : Topology.IsEmbedding f := by
      apply Topology.IsEmbedding.of_comp w.continuous
        (show Continuous (fun q : F.point => scale * (q.1 - p.1)) from
          continuous_const.mul (F.cf8.sub continuous_const))
      convert (Topology.IsEmbedding.subtypeVal :
        Topology.IsEmbedding (Subtype.val : w.domain → ℝ)) using 1
      ext s
      simp only [Function.comp_apply]
      field_simp [ne_of_gt jg]
      ring
    let : Unique ({p.2} : Set (F.slice p.1).carrier) :=
      ⟨⟨p.2, mem_singleton p.2⟩, fun x => Subtype.ext (mem_singleton_iff.mp x.2)⟩
    exact hf.comp (Homeomorph.prodUnique w.domain ({p.2} : Set (F.slice p.1).carrier)).isEmbedding
  aAZ s hs _ _ := w.vertical s hs
private theorem bpb.xYb {F : uO.{u}}
    {origin scale : ℝ} (c : Set (bpb F origin scale))
    (hc : IsChain bpb.Extends c) :
    ∃ w : bpb F origin scale, ∀ a ∈ c, a.Extends w := by
  classical
  let : Std.Refl (@bpb.Extends F origin scale) := ⟨bpb.Extends.refl⟩
  let I : c → Set ℝ := fun i => i.1.domain
  let D : Set ℝ := ⋃ i, I i
  have hdir : Directed (· ⊆ ·) I := by
    intro i j
    rcases hc.total i.2 j.2 with hij | hji
    · exact ⟨j, hij.1, Subset.rfl⟩
    · exact ⟨i, Subset.rfl, hji.1⟩
  have hconn : D.OrdConnected := by
    constructor
    intro x hx y hy z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    obtain ⟨k, hik, hjk⟩ := hdir i j
    exact mem_iUnion.mpr ⟨k, k.1.connected.out (hik hi) (hjk hj) hz⟩
  let idx (s : ℝ) (hs : s ∈ D) : c := Classical.choose (mem_iUnion.mp hs)
  have hidx (s : ℝ) (hs : s ∈ D) : s ∈ I (idx s hs) :=
    Classical.choose_spec (mem_iUnion.mp hs)
  let v (s : ℝ) (hs : s ∈ D) := (idx s hs).1.value s (hidx s hs)
  have hv (i : c) (s : ℝ) (hs : s ∈ D) (hi : s ∈ I i) : v s hs = i.1.value s hi := by
    rcases hc.total (idx s hs).2 i.2 with h | h
    · exact (h.2 s (hidx s hs)).symm
    · exact h.2 s hi
  have hlocal (s : ℝ) (hs : s ∈ D) : ∃ i : c, s ∈ I i ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ D, |y - s| < δ → y ∈ I i :=
    xX8 I (fun i => i.1.connected) hdir hs
  have hcont : Qh (fun s : D => (⟨origin + s.1 / scale, v s.1 s.2⟩ : F.point)) := by
    rw [continuous_iff_continuousAt]
    intro s
    obtain ⟨i, _, δ, hδ, hi⟩ := hlocal s.1 s.2
    let V : Set D := {r | |r.1 - s.1| < δ}
    have hV : IsOpen V := isOpen_lt
      ((continuous_subtype_val.sub continuous_const).abs) continuous_const
    have hsV : s ∈ V := by simpa [V] using hδ
    have hVI (r : V) : r.1.1 ∈ I i := hi _ r.1.2 r.2
    have hmap : Qh (fun r : V => (⟨r.1.1, hVI r⟩ : I i)) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have heq : (fun r : V => (⟨origin + r.1.1 / scale, v r.1.1 r.1.2⟩ : F.point)) =
        (fun s : i.1.domain => (⟨origin + s.1 / scale, i.1.value s.1 s.2⟩ : F.point)) ∘
          (fun r : V => (⟨r.1.1, hVI r⟩ : I i)) := by
      funext r
      exact congrArg (Sigma.mk (origin + r.1.1 / scale)) (hv i _ r.1.2 (hVI r))
    have hCV : Qu
        (fun s : D => (⟨origin + s.1 / scale, v s.1 s.2⟩ : F.point)) V := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      change Qh (fun r : V => (⟨origin + r.1.1 / scale, v r.1.1 r.1.2⟩ : F.point))
      rw [heq]
      exact i.1.continuous.comp hmap
    exact hCV.continuousAt (hV.mem_nhds hsV)
  have crn : ∀ s, s ∈ D →
      ∃ b, ∃ y : (F.box b).carrier.carrier, ∃ δ : ℝ, 0 < δ ∧
        ∀ s' hs', |s' - s| < δ → ∃ hb : origin + s' / scale ∈ (F.box b).interval,
          v s' hs' = (F.box b).forward (origin + s' / scale) hb y := by
    intro s hs
    obtain ⟨i, hsi, δ, hδ, hi⟩ := hlocal s hs
    obtain ⟨b, y, ε, hε, hb⟩ := i.1.vertical s hsi
    refine ⟨b, y, min δ ε, lt_min hδ hε, ?_⟩
    intro s' hs' lZ
    obtain ⟨xYc, xYd⟩ := lt_min_iff.mp lZ
    obtain ⟨ht, hvb⟩ := hb s' (hi s' hs' xYc) xYd
    exact ⟨ht, (hv i s' hs' _).trans hvb⟩
  let w : bpb F origin scale := ⟨D, hconn, v, hcont, crn⟩
  refine ⟨w, ?_⟩
  intro a ha
  refine ⟨fun _ hs => mem_iUnion.mpr ⟨⟨a, ha⟩, hs⟩, ?_⟩
  intro s hs
  exact hv ⟨a, ha⟩ s (mem_iUnion.mpr ⟨⟨a, ha⟩, hs⟩) hs
private theorem bpb.exists_maximal {F : uO.{u}}
    {origin scale : ℝ} (seed : bpb F origin scale) :
    ∃ w : bpb F origin scale, seed.Extends w ∧
      ∀ w', w.Extends w' → w'.Extends w := by
  let C := {w : bpb F origin scale // seed.Extends w}
  let r : C → C → Prop := fun a b => a.1.Extends b.1
  let : Nonempty C := ⟨⟨seed, bpb.Extends.refl seed⟩⟩
  have hbound : ∀ c : Set C, IsChain r c → c.Nonempty →
      ∃ b : C, ∀ a ∈ c, r a b := by
    intro c hc hne
    have hchain : IsChain bpb.Extends (Subtype.val '' c) := by
      rintro a ⟨a', ha, rfl⟩ b ⟨b', hb, rfl⟩ hab
      exact hc ha hb (fun h => hab (congrArg Subtype.val h))
    obtain ⟨w, hw⟩ := bpb.xYb (Subtype.val '' c) hchain
    obtain ⟨a, ha⟩ := hne
    refine ⟨⟨w, a.2.trans (hw a.1 ⟨a, ha, rfl⟩)⟩, ?_⟩
    intro b hb
    exact hw b.1 ⟨b, hb, rfl⟩
  obtain ⟨w, hw⟩ := exists_maximal_of_nonempty_chains_bounded hbound
    (fun {_ _ _} h₁ h₂ => bpb.Extends.trans h₁ h₂)
  refine ⟨w.1, w.2, ?_⟩
  intro w' hww'
  exact hw ⟨w', w.2.trans hww'⟩ hww'
private def pRm {F : uO.{u}} (p : F.point)
    {t : ℝ} (h : p.1 = t) : (F.slice t).carrier := h ▸ p.2
private theorem l39 {F : uO.{u}} (p : F.point)
    {t : ℝ} (h : p.1 = t) : (⟨t, pRm p h⟩ : F.point) = p := by
  cases p
  cases h
  rfl
private noncomputable def bpb.pRn {F : uO.{u}}
    {origin scale : ℝ} (I : Set ℝ) (hI : I.OrdConnected)
    (γ : I → F.point) (htime : ∀ s, (γ s).1 = origin + s.1 / scale)
    (hcont : Qh γ)
    (crn : ∀ s : I, ∃ b, ∃ y : (F.box b).carrier.carrier, ∃ δ : ℝ, 0 < δ ∧
      ∀ s' : I, |s'.1 - s.1| < δ → ∃ hb : origin + s'.1 / scale ∈ (F.box b).interval,
        γ s' = ⟨origin + s'.1 / scale, (F.box b).forward (origin + s'.1 / scale) hb y⟩) :
    bpb F origin scale where
  domain := I
  connected := hI
  value s hs := pRm (γ ⟨s, hs⟩) (htime ⟨s, hs⟩)
  continuous := by
    convert hcont using 1
    funext s
    exact l39 (γ s) (htime s)
  vertical s hs := by
    obtain ⟨b, y, δ, hδ, hb⟩ := crn ⟨s, hs⟩
    refine ⟨b, y, δ, hδ, ?_⟩
    intro s' hs' lZ
    obtain ⟨ht, hγ⟩ := hb ⟨s', hs'⟩ lZ
    exact ⟨ht, eq_of_heq (Sigma.mk.inj
      ((l39 (γ ⟨s', hs'⟩) (htime ⟨s', hs'⟩)).trans hγ)).2⟩
private noncomputable def bpb.rescale {F : uO.{u}}
    {origin r q : ℝ} (w : bpb F origin r) (hr : 0 < r) (hq : 0 < q) :
    bpb F origin q := by
  let I := (fun s : ℝ => s * r / q) ⁻¹' w.domain
  have hI : I.OrdConnected := w.connected.preimage_mono
    (fun _ _ h => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hr.le) hq.le)
  let f (s : I) : w.domain := ⟨s.1 * r / q, s.2⟩
  have hf : Qh f :=
    ((continuous_subtype_val.mul continuous_const).div_const q).subtype_mk _
  let γ (s : I) : F.point := ⟨origin + (f s).1 / r, w.value (f s).1 (f s).2⟩
  have lB (s : ℝ) : origin + (s * r / q) / r = origin + s / q := by
    field_simp
  have htime (s : I) : (γ s).1 = origin + s.1 / q := lB s.1
  apply bpb.pRn I hI γ htime (w.continuous.comp hf)
  intro s
  obtain ⟨b, y, δ, hδ, hb⟩ := w.vertical (f s).1 (f s).2
  refine ⟨b, y, δ * q / r, div_pos (mul_pos hδ hq) hr, ?_⟩
  intro s' lZ
  have cmT : |(f s').1 - (f s).1| < δ := by
    change |s'.1 * r / q - s.1 * r / q| < δ
    rw [show s'.1 * r / q - s.1 * r / q = (s'.1 - s.1) * r / q by ring,
      abs_div, abs_mul, abs_of_pos hr, abs_of_pos hq]
    apply (div_lt_iff₀ hq).mpr
    exact (lt_div_iff₀ hr).mp lZ
  obtain ⟨ht, hv⟩ := hb (f s').1 (f s').2 cmT
  refine ⟨lB s'.1 ▸ ht, ?_⟩
  change (⟨origin + (s'.1 * r / q) / r, w.value _ _⟩ : F.point) = _
  rw [hv]
  have agg (a a' : ℝ) (ha : a ∈ (F.box b).interval)
      (ha' : a' ∈ (F.box b).interval) (haa' : a = a') :
      (⟨a, (F.box b).forward a ha y⟩ : F.point) =
        ⟨a', (F.box b).forward a' ha' y⟩ := by
    subst a'
    rfl
  exact agg _ _ _ _ (lB s'.1)
theorem xYe
    {F : uO.{u}} {p : F.point} {scale duration : ℝ} {I : Set ℝ}
    (e : abI F (F.slice p.1) p.1 scale I {p.2})
    (hI : I.OrdConnected) (hzero : 0 ∈ I)
    (aro : e.aaF 0 hzero p.2 = p)
    (iri : Icc (-duration) 0 ⊆ I) :
    ∃ L : flG F p scale duration,
      ∃ h : I ⊆ L.dEo,
        ∀ s hs, L.embedding.aaF s (h hs) p.2 = e.aaF s hs p.2 := by
  let seed := bpb.jWc e hI
  obtain ⟨w, aqD, hw⟩ := bpb.exists_maximal seed
  let E := w.toCylinder e.iO
  have hval (s : ℝ) (hs : s ∈ I) : E.aaF s (aqD.1 hs) p.2 = e.aaF s hs p.2 :=
    congrArg (Sigma.mk (p.1 + s / scale)) (aqD.2 s hs)
  let L : flG F p scale duration := {
    dEo := w.domain
    jO7 := aqD.1 hzero
    lM4 := w.connected
    embedding := E
    aL2 := (hval 0 hzero).trans aro
    irj := iri.trans aqD.1
    maximal := by
      intro I' e' hI' hsub heq
      have hext : w.Extends (bpb.jWc e' hI') := by
        refine ⟨hsub, ?_⟩
        intro s hs
        exact eq_of_heq (Sigma.mk.inj (heq s hs)).2
      exact Subset.antisymm (hw _ hext).1 hsub }
  exact ⟨L, aqD.1, hval⟩
theorem xYf
    {F : uO.{u}} {p : F.point} {r q duration : ℝ} {I : Set ℝ}
    (e : abI F (F.slice p.1) p.1 r I {p.2})
    (hI : I.OrdConnected) (hzero : 0 ∈ I)
    (aro : e.aaF 0 hzero p.2 = p) (hq : 0 < q)
    (iri : ∀ s ∈ Icc (-duration) 0, s * r / q ∈ I) :
    Nonempty (flG F p q duration) := by
  let w := (bpb.jWc e hI).rescale e.iO hq
  have hz : 0 ∈ w.domain := by
    simpa [w, bpb.rescale, bpb.pRn, bpb.jWc] using hzero
  let e' := w.toCylinder hq
  have hid : e'.aaF 0 hz p.2 = p := by
    have azd : e'.aaF 0 hz p.2 = e.aaF (0 * r / q) hz p.2 :=
      l39 _ _
    exact azd.trans (by simpa only [zero_mul, zero_div] using aro)
  obtain ⟨L, _⟩ := xYe e' w.connected hz hid iri
  exact ⟨L⟩
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ}
theorem lPe (e : ahQ g)
    {z : amy} (hz : 2 < z.2)
    (v : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) z) :
    fderiv ℝ (ax0 e) (e.coordinate z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e.coordinate z v) = v.2 := by
  have heq : ax0 e ∘ e.coordinate =ᶠ[𝓝 z]
      (fun w : amy => w.2 + 1) := by
    filter_upwards [(isOpen_univ.prod isOpen_Ioi).mem_nhds
      (show z ∈ univ ×ˢ Ioi (2 : ℝ) from ⟨mem_univ _, hz⟩)] with w hw
    dsimp only [Function.comp_apply]
    rw [fVM e hw.2.le, add_comm]
  have hc := (dp6 e (by linarith : 0 < z.2)).mdifferentiableAt
    (by simp)
  have hr := (dpU e (e.coordinate z)).mdifferentiableAt (by simp)
  have hd := heq.mfderiv_eq (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
  rw [mfderiv_comp _ hr hc, mfderiv_eq_fderiv] at hd
  have hs : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (fun w : amy => w.2 + 1) z =
        ContinuousLinearMap.snd ℝ (Qa ℝ (Fin 2)) ℝ := by
    change mvfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun w : amy => w.2 + 1) z = _
    rw [mvfderiv_fun_add mdifferentiableAt_snd mdifferentiableAt_const,
      mvfderiv_const, add_zero]
    exact mfderiv_snd
  rw [hs] at hd
  exact congrArg (fun L => L v) hd
theorem pvn (e : ahQ g) (s : ℝ)
    {z : amy} (hz : 2 < z.2)
    (v w : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) z) :
    bJt e s (e.coordinate z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e.coordinate z v)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e.coordinate z w) =
        cST s z v w := by
  rw [fl0, e.amg z (by linarith),
    lPe e hz, lPe e hz]
  simp only [cST]
  ring
theorem lPf (e : ahQ g) (t : ℝ)
    {z : amy} (hz : 2 < z.2)
    (v w : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) z) :
    (cJF e t).inner (e.coordinate z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e.coordinate z v)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e.coordinate z w) =
        cST (bTV t) z v w :=
  pvn e (bTV t) hz v w
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
namespace PoincareMT.nD
local notation "E3" => EuclideanSpace ℝ (Fin 3)
noncomputable def cBX (i : Fin 2) (x : E3) : ℝ :=
  -2 * x i.castSucc / bTR x
theorem pvo (x : E3) :
    HasFDerivAt bTR
      ((2 * x 0) • (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) +
        (2 * x 1) • (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ)) x := by
  convert! ((hasFDerivAt_const (4 : ℝ) x).add
    ((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).hasFDerivAt.pow 2)).add
      ((EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).hasFDerivAt.pow 2) using 1
  simp
theorem wVX (x w : E3) :
    fderiv ℝ cno x w =
      -64 * (x 0 * w 0 + x 1 * w 1) / bTR x ^ 3 := by
  have hne := (fl2 x).ne'
  have ho : Qq (fun s : ℝ => 16 / s ^ 2)
      (-32 / bTR x ^ 3) (bTR x) := by
    convert! (hasDerivAt_const (bTR x) (16 : ℝ)).div
      ((hasDerivAt_id _).pow 2) (pow_ne_zero 2 hne) using 1
    simp only [Pi.pow_apply, id_eq, Nat.reduceSub, pow_one]
    field_simp
    ring
  have h := ho.comp_hasFDerivAt x (pvo x)
  change HasFDerivAt cno _ x at h
  rw [h.fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul]
  change (-32 / bTR x ^ 3) *
    (2 * x 0 * w 0 + 2 * x 1 * w 1) = _
  field_simp
  ring
theorem pvp (i : Fin 2) (x w : E3) :
    fderiv ℝ (cBX i) x w =
      -2 * w i.castSucc / bTR x +
        4 * x i.castSucc * (x 0 * w 0 + x 1 * w 1) /
          bTR x ^ 2 := by
  have hne := (fl2 x).ne'
  have hinv := (hasDerivAt_inv hne).comp_hasFDerivAt x
    (pvo x)
  have h := ((EuclideanSpace.proj i.castSucc : E3 →L[ℝ] ℝ).hasFDerivAt.const_mul
    (-2 : ℝ)).mul hinv
  rw [show cBX i =
    (fun y : E3 => (-2 * y i.castSucc) * (bTR y)⁻¹) from
      funext (fun y => by simp only [cBX, div_eq_mul_inv])]
  change HasFDerivAt (fun y : E3 => (-2 * y i.castSucc) *
    (bTR y)⁻¹) _ x at h
  rw [h.fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul, Function.comp_apply]
  change (-2 * x i.castSucc) * (-(bTR x ^ 2)⁻¹ *
    (2 * x 0 * w 0 + 2 * x 1 * w 1)) +
      (bTR x)⁻¹ * (-2 * w i.castSucc) = _
  field_simp
  ring
theorem lO7 (b : ℝ) (x u v w : E3) :
    fderiv ℝ (fun y => btP b y u v) x w =
      2 * b * cno x *
        (cBX 0 x * w 0 +
          cBX 1 x * w 1) * (u 0 * v 0 + u 1 * v 1) := by
  have hd := (pvq.differentiable (by simp) x).hasFDerivAt
  have h := ((hd.const_mul b).mul_const (u 0 * v 0 + u 1 * v 1)).add_const (u 2 * v 2)
  have heq : (fun y => btP b y u v) =
      (fun y => b * cno y * (u 0 * v 0 + u 1 * v 1) + u 2 * v 2) :=
    funext (fun y => ewc b y u v)
  rw [heq, h.fderiv]
  simp only [smul_apply, smul_eq_mul]
  rw [wVX]
  have hne := (fl2 x).ne'
  dsimp only [cno, cBX]
  norm_num only [Fin.castSucc_zero, Fin.castSucc_one]
  field_simp
  ring
end PoincareMT.nD
end
section
open Set Topology Poincare.Gluing
open scoped Manifold ContDiff
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ}
noncomputable abbrev bTW (e : ahQ g)
    {L : ℝ} (hL : 1 < L) : Qd cZ (bAY e L) := by
  let := bP4 e hL
  have hU := bMA e (show 0 ≤ L + 1 by linarith)
  exact hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
theorem dEE (e : ahQ g)
    {L : ℝ} (hL : 1 < L) :
    let := bTW e hL
    Qe (𝓡 3) ∞ (bAY e L) := by
  let := bP4 e hL
  have hU := bMA e (show 0 ≤ L + 1 by linarith)
  exact hU.isOpenEmbedding_subtypeVal.isManifold_singleton
theorem lQt (e : ahQ g)
    {L : ℝ} (hL : 1 < L) :
    let := bTW e hL
    Qr (𝓡 3) (𝓡 3) ∞ (Subtype.val : bAY e L → cZ) := by
  let := bP4 e hL
  exact Poincare.bHw (𝓡 3) _
    (bMA e (show 0 ≤ L + 1 by linarith)) ∞
theorem pwV (e : ahQ g)
    {L : ℝ} (hL : 1 < L) :
    let := bTW e hL
    Qo (𝓡 3) (𝓡 3) ∞ (bTX e hL)
      (bTX e hL).source := by
  let := bP4 e hL
  exact OpenPartialHomeomorph.wYq (𝓡 3)
    (fV2 e hL)
    (bMA e (show 0 ≤ L + 1 by linarith))
    (jQz e hL) (lQu e hL)
theorem gF9 (e : ahQ g)
    {L : ℝ} (hL : 1 < L) :
    let := bP4 e hL
    buN (fun _ : Bool => bjs e (L + 1))
      (fun _ => bMA e (show 0 ≤ L + 1 by linarith))
      (bGg e hL) := by
  let := bP4 e hL
  let := bTW e hL
  dsimp only
  intro i j
  by_cases hij : i = j
  · subst j
    rw [(bGg e hL).self]
    exact contMDiff_id.contMDiffOn
  · rw [show (bGg e hL).transition i j = bTX e hL from
      ir1 _ _ hij]
    exact pwV e hL
noncomputable instance afcK (e : ahQ g)
    {L : ℝ} (hL : 1 < L) : Qd cZ (bJv e hL) := by
  let := bP4 e hL
  exact atE (fun _ : Bool => bjs e (L + 1))
    (fun _ => bMA e (show 0 ≤ L + 1 by linarith)) (bGg e hL)
instance afcL (e : ahQ g)
    {L : ℝ} (hL : 1 < L) : Qe (𝓡 3) ∞ (bJv e hL) := by
  let := bP4 e hL
  exact aQU (fun _ : Bool => bjs e (L + 1))
    (fun _ => bMA e (show 0 ≤ L + 1 by linarith))
    (bGg e hL) (gF9 e hL)
instance afcM (e : ahQ g)
    {L : ℝ} (hL : 1 < L) : Nonempty (bJv e hL) :=
  let x := Classical.choice (bP4 e hL)
  ⟨(bGg e hL).include false x⟩
theorem pwW (e : ahQ g)
    {L : ℝ} (hL : 1 < L) (i : Bool) :
    let := bTW e hL
    Qr (𝓡 3) (𝓡 3) ∞ ((bGg e hL).include i) := by
  let := bP4 e hL
  exact cxX (fun _ : Bool => bjs e (L + 1))
    (fun _ => bMA e (show 0 ≤ L + 1 by linarith))
    (bGg e hL) (gF9 e hL) i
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
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
noncomputable def cS6 (e : auf S D M)
    (T : ℝ) (alpha : ℝ → M) : ℝ → S.Point :=
  fun s => e.tol9 (D.aD4 (T - s ^ 2), alpha s)
noncomputable def gFL (e : auf S D M)
    (g : aPa e) (T : ℝ) (alpha : ℝ → M) (s : ℝ) :
    S.Horizontal (cS6 e T alpha s) :=
  g.abS (D.aD4 (T - s ^ 2)) (alpha s)
    (jV (n := n) alpha s)
theorem wR2 (e : auf S D M)
    (T : ℝ) (alpha : ℝ → M) {s : ℝ} (hs : T - s ^ 2 ∈ K.domain) :
    S.rW (cS6 e T alpha s) = T - s ^ 2 :=
  (e.asE _).trans (D.cgb hs)
theorem wR3 (e : auf S D M)
    (T : ℝ) {alpha : ℝ → M} {A : Set ℝ}
    (lB : ∀ s ∈ A, T - s ^ 2 ∈ K.domain)
    (ha : Qo (𝓘(ℝ, ℝ)) (𝓡 n) ∞ alpha A) :
    Qo (𝓘(ℝ, ℝ)) (gI n) ∞ (cS6 e T alpha) A := by
  have hc : Qg (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞ (fun s : ℝ => T - s ^ 2) :=
    (contDiff_const.sub (contDiff_id.pow 2)).contMDiff
  exact e.smooth.comp_contMDiffOn
    ((D.dBt.comp hc.contMDiffOn lB).prodMk ha)
set_option backward.isDefEq.respectTransparency false in
theorem pt1 (e : auf S D M)
    (g : aPa e) (T : ℝ) {alpha : ℝ → M} {A : Set ℝ}
    (lB : ∀ s ∈ A, T - s ^ 2 ∈ K.domain)
    {s : ℝ} (hs : s ∈ A) (hA : UniqueDiffWithinAt ℝ A s)
    (ha : Qj (𝓘(ℝ, ℝ)) (𝓡 n) alpha s) :
    mfderivWithin (𝓘(ℝ, ℝ)) (gI n) (cS6 e T alpha) A s 1 =
      -(2 * s) • S.ajt (cS6 e T alpha s) +
        (gFL e g T alpha s).val := by
  have hc : HasDerivWithinAt (fun r : ℝ => T - r ^ 2) (-(2 * s)) A s := by
    simpa using ((hasDerivAt_pow 2 s).const_sub T).hasDerivWithinAt
  have hd := pt2 e g hs hA hc lB
    ha.mdifferentiableWithinAt
  rw [mfderivWithin_eq_mfderiv hA.uniqueMDiffWithinAt ha] at hd
  convert! hd using 1
end PoincareMT.nD
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abI
theorem bDa
    {J : Set ℝ} {L : akC.{u} J} {F : uO.{u}}
    {origin scale : ℝ} {K : Set ℝ} {U : Set L.rS.carrier}
    (e : abI F L.rS origin scale K U)
    (hU : IsOpen U) (q : L.rS.carrier)
    {s : ℝ} (hs : s ∈ K) (p : Qa ℝ (Fin 3))
    (hp : p ∈ (extChartAt (𝓡 3) q).target ∧ (extChartAt (𝓡 3) q).symm p ∈ U) :
    ∃ (g : RiemannianMetric 3 (Qa ℝ (Fin 3)))
      (_D : aO g) (V : Set (Qa ℝ (Fin 3))),
      IsOpen V ∧ p ∈ V ∧
        V ⊆ (extChartAt (𝓡 3) q).target ∩ (extChartAt (𝓡 3) q).symm ⁻¹' U ∧
        ∀ x ∈ V, ∀ a b : Fin 3,
          g.jd x (EuclideanSpace.basisFun (Fin 3) ℝ a)
            (EuclideanSpace.basisFun (Fin 3) ℝ b) =
          azQ e q a b (s, x) := by
  let c := extChartAt (𝓡 3) q
  let f := e.forward s hs
  let W := c.target ∩ c.symm ⁻¹' U
  let gS : RiemannianMetric 3 (F.slice (origin + s / scale)).carrier :=
    M13.ado (F.metric (origin + s / scale)) scale e.iO
  have hW : IsOpen W := (continuousOn_extChartAt_symm q).isOpen_inter_preimage
    (isOpen_extChartAt_target q) hU
  have hc (x : Qa ℝ (Fin 3)) (hx : x ∈ W) :
      Qt (𝓡 3) (𝓡 3) ∞ c.symm x :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hx.1).contMDiffAt
      (extChartAt_target_mem_nhds' hx.1)
  have hf (x : Qa ℝ (Fin 3)) (hx : x ∈ W) :
      Qt (𝓡 3) (𝓡 3) ∞ f (c.symm x) :=
    (e.aa6 s hs _ hx.2).contMDiffAt (hU.mem_nhds hx.2)
  have hd (x : Qa ℝ (Fin 3)) (hx : x ∈ W) :
      mfderiv (𝓡 3) (𝓡 3) (f ∘ c.symm) x =
        (mfderiv (𝓡 3) (𝓡 3) f (c.symm x)).comp
          (mfderiv (𝓡 3) (𝓡 3) c.symm x) :=
    mfderiv_comp x ((hf x hx).mdifferentiableAt (by simp))
      ((hc x hx).mdifferentiableAt (by simp))
  obtain ⟨g, D, V, hVo, hpV, hV, heq⟩ :=
    gS.eT0 (f ∘ c.symm) hW hp
      (fun x hx => ((hf x hx).comp x (hc x hx)).contMDiffWithinAt)
      (fun x hx => by
        rw [hd x hx]
        have hi : (mfderiv (𝓡 3) (𝓡 3) c.symm x).IsInvertible := by
          simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
            isInvertible_mfderivWithin_extChartAt_symm hx.1
        exact (e.flH hU hs hx.2).comp hi.injective)
  refine ⟨g, D, V, hVo, hpV, hV, ?_⟩
  intro x hx a b
  rw [heq x hx]
  simp only [azQ, dif_pos hs]
  change scale * (F.metric (origin + s / scale)).inner (f (c.symm x))
    (mfderiv (𝓡 3) (𝓡 3) (f ∘ c.symm) x (EuclideanSpace.basisFun (Fin 3) ℝ a))
    (mfderiv (𝓡 3) (𝓡 3) (f ∘ c.symm) x (EuclideanSpace.basisFun (Fin 3) ℝ b)) = _
  rw [hd x (hV hx)]
  rfl
end PoincareMT.abI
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
local instance : Qe (𝓡 3) ∞ C.limit.carrier.carrier := C.limit.carrier.isManifold
local instance : Qi C.limit.carrier.carrier := C.limit.carrier.measurableSpace
local instance : Qs C.limit.carrier.carrier := C.limit.carrier.borelSpace
local instance : T3Space C.limit.carrier.carrier := C.limit.carrier.t3Space
theorem wR4 (a : ℝ) (ha : 0 < a) :
    ∀ᶠ k : ℕ in atTop,
      m7 ((S.flow (C.subsequence k)).metric
        (S.base (C.subsequence k)).1) (S.aj2 (C.subsequence k) a) /
          ENNReal.ofReal (a / Real.sqrt (S.scale (C.subsequence k))) ^ 3 ≤
      64 * cS7 (C.limit.flow.metric 0) C.limit.base
        ⟨2 * a, mul_pos two_pos ha⟩ := by
  filter_upwards [C.wR5 a ha] with k hk
  apply (ENNReal.div_le_div_right hk _).trans_eq
  simpa only [cS7, show (2 : ℝ) * 2 = 4 by norm_num,
    ENNReal.ofReal_ofNat, show (4 : ℝ≥0∞) ^ 3 = 64 by norm_num] using
    ENNReal.wR6
      (m7 (C.limit.flow.metric 0)
        ((C.limit.flow.metric 0).ball C.limit.base (2 * a))) 3
      (q := Real.sqrt (S.scale (C.subsequence k))) ha
      (Real.sqrt_pos.mpr (S.aez (C.subsequence k)))
      (show (0 : ℝ) ≤ 2 by norm_num) (show (0 : ℝ) < 2 by norm_num)
end PoincareMT.ab9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Bundle
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.nD
noncomputable section
variable {n : ℕ} {I : mO}
  {g : ℝ → RiemannianMetric n (Qa ℝ (Fin n))}
def b6P (R : aYX g I)
    (z : R.e9.Point) :
    Qa ℝ (Fin n) →L[ℝ] R.e9.Horizontal z :=
  (R.e9.aou z).comp
    ((mfderiv (gI n) (gI n) R.aLW
      (R.aLW.symm z)).comp
      (ContinuousLinearMap.inr ℝ (Qa ℝ (Fin 1)) (Qa ℝ (Fin n))))
set_option backward.isDefEq.respectTransparency false in
theorem lOk
    (R : aYX g I)
    (t : (R.oZ.interval I).Point) (x v : Qa ℝ (Fin n)) :
    b6P R (R.amx.tol9 (t, x)) v =
      R.aGg.abS t x v := by
  have heq : (R.aLW : _ → R.e9.Point) =
      R.amx.tol9 := by
    funext p
    exact (R.c0K p).trans (R.bIM p).symm
  have hinv : R.aLW.symm (R.amx.tol9 (t, x)) =
      (t, x) := by
    rw [← heq, R.aLW.symm_apply_apply]
  change R.e9.aou (R.amx.tol9 (t, x))
    (mfderiv (gI n) (gI n) R.aLW
      (R.aLW.symm (R.amx.tol9 (t, x))) (0, v)) = _
  rw [hinv]
  rw [heq]
  have hd := ic7 R.amx.toaFv
    R.aGg.toaX3 t x v
  change mfderiv (gI n) (gI n)
    R.amx.tol9 (t, x) (0, v) =
      (R.aGg.abS t x v).val at hd
  exact (congrArg (R.e9.aou _) hd).trans
    (R.e9.bIL _ _)
set_option backward.isDefEq.respectTransparency false in
theorem puc
    (R : aYX g I)
    {E H A : Type u} [Qf E] [Ql ℝ E]
    [Qc H] {IA : ModelWithCorners ℝ E H}
    [Qc A] [Qd H A] [Qe IA ∞ A]
    {z : A → R.e9.Point} {a : A → Qa ℝ (Fin n)}
    (hz : Qg IA (gI n) ∞ z) (ha : Qg IA (𝓡 n) ∞ a) :
    Qg IA ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun r => TotalSpace.mk' (Qa ℝ (Fin n))
        (E := R.e9.Horizontal) (z r) (b6P R (z r) (a r))) := by
  have hq := R.aLW.symm.contMDiff.comp hz
  have ht := (Bundle.contMDiff_zeroSection (IB := 𝓡∂ 1)
    (F := Qa ℝ (Fin 1)) (n := ∞) ℝ
    (Qb (𝓡∂ 1) : (R.oZ.interval I).Point → Type _)).comp hq.fst
  have hx := (pt0 (𝓡 n) ∞).comp
    (hq.snd.prodMk ha)
  have hp := (contMDiff_equivTangentBundleProd_symm (I := 𝓡∂ 1)
    (M := (R.oZ.interval I).Point) (I' := 𝓡 n)
    (M' := Qa ℝ (Fin n))).comp (ht.prodMk hx)
  have hd := (R.aLW.contMDiff.contMDiff_tangentMap
    (m := ∞) (by simp)).comp hp
  have r8 : Qg (gI n).tangent
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun w : Jc (gI n) R.e9.Point =>
        TotalSpace.mk' (Qa ℝ (Fin n)) (E := R.e9.Horizontal)
          w.proj (R.e9.aou w.proj w.2)) :=
    R.e9.b5W
  have hh := r8.comp hd
  convert! hh using 1
  funext r
  change TotalSpace.mk' (Qa ℝ (Fin n)) (E := R.e9.Horizontal)
      (z r) (R.e9.aou (z r)
        (mfderiv (gI n) (gI n) R.aLW
          (R.aLW.symm (z r)) (0, a r))) =
    TotalSpace.mk' (Qa ℝ (Fin n)) (E := R.e9.Horizontal)
      (R.aLW (R.aLW.symm (z r)))
      (R.e9.aou
        (R.aLW (R.aLW.symm (z r)))
        (mfderiv (gI n) (gI n) R.aLW
          (R.aLW.symm (z r)) (0, a r)))
  rw [R.aLW.apply_symm_apply]
theorem wSo
    (R : aYX g I)
    {E H A : Type u} [Qf E] [Ql ℝ E]
    [Qc H] {IA : ModelWithCorners ℝ E H}
    [Qc A] [Qd H A] [Qe IA ∞ A]
    {U : Set A} {z : A → R.e9.Point} {a : A → Qa ℝ (Fin n)}
    (hz : Qo IA (gI n) ∞ z U)
    (ha : Qo IA (𝓡 n) ∞ a U) :
    Qo IA ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun r => TotalSpace.mk' (Qa ℝ (Fin n))
        (E := R.e9.Horizontal) (z r) (b6P R (z r) (a r))) U := by
  have h := puc R
    (z := fun p : R.e9.Point × Qa ℝ (Fin n) => p.1)
    (a := fun p => p.2) contMDiff_fst contMDiff_snd
  exact h.comp_contMDiffOn (hz.prodMk ha)
theorem pud (R : aYX g I)
    (v : Qa ℝ (Fin n)) :
    aBV R.e9
      (fun z => b6P R z v) univ :=
  (puc R contMDiff_id contMDiff_const).contMDiffOn
theorem pue (R : aYX g I)
    (v : Qa ℝ (Fin n)) (t : (R.oZ.interval I).Point)
    (x : Qa ℝ (Fin n)) :
    aQw R.aGg.toaX3
      (fun z => b6P R z v) t x = v := by
  change (R.aGg.abS t x).symm
    (b6P R (R.amx.tol9 (t, x)) v) = v
  rw [lOk]
  exact (R.aGg.abS t x).symm_apply_apply v
end
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
theorem wTc
    (u : ℝ) (q q₀ : aZ) (s : ℝ) (j : ℕ) (a b : Fin 3) :
    iteratedFDeriv ℝ j (fun y => ab6 u (chartAt E₂ q) y a b) (0, s) =
      iteratedFDeriv ℝ j (fun y => ab6 u (chartAt E₂ q₀) y a b) 0 := by
  have hshift : iteratedFDeriv ℝ j (fun y =>
      ab6 u (chartAt E₂ q) y a b) (0, s) =
      iteratedFDeriv ℝ j (fun y => ab6 u (chartAt E₂ q) y a b) 0 := by
    have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) j
      (f := fun y => ab6 u (chartAt E₂ q) y a b)
      (x := (0 : n6)) (0, s)
    have heq : (fun y => ab6 u (chartAt E₂ q) (y + (0, s)) a b) =
        fun y => ab6 u (chartAt E₂ q) y a b := by
      funext y
      exact congrFun (congrFun (eSD s u _ y) a) b
    rw [heq, zero_add] at h
    exact h.symm
  have hcenter : (fun y => ab6 u (chartAt E₂ q) y a b) =
      fun y => ab6 u (chartAt E₂ q₀) y a b := by
    funext y
    simp only [ewj]
  rw [hshift, hcenter]
theorem jPH (u : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : aZ) (s : ℝ), ∀ j ≤ m,
      ∀ a b : Fin 3, ‖iteratedFDeriv ℝ j (fun y =>
        ab6 u (chartAt E₂ q) y a b) (0, s)‖ ≤ C := by
  classical
  let q₀ : aZ := ⟨EuclideanSpace.single 0 1, by simp⟩
  let F : Fin (m + 1) × Fin 3 × Fin 3 → ℝ := fun i =>
    ‖iteratedFDeriv ℝ i.1.val (fun y =>
      ab6 u (chartAt E₂ q₀) y i.2.1 i.2.2) 0‖
  obtain ⟨C, hC⟩ := (Set.finite_range F).bddAbove
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro q s j hj a b
  rw [wTc u q q₀ s j a b]
  let i : Fin (m + 1) × Fin 3 × Fin 3 := (⟨j, Nat.lt_succ_of_le hj⟩, a, b)
  exact (hC (mem_range_self i)).trans (le_max_left _ _)
theorem pug {delta epsilon s : ℝ}
    (hdelta : 0 < delta) (hde : delta ≤ epsilon)
    (hs : s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) :
    s + (epsilon⁻¹ - delta⁻¹) ∈ Ioo (-delta⁻¹) delta⁻¹ := by
  have hinv := inv_anti₀ hdelta hde
  constructor <;> linarith [hs.1, hs.2]
end PoincareMT.nD
namespace PoincareMT
theorem akJ.wSB {delta epsilon c : ℝ}
    {B : abl} (hB : akJ delta B)
    (hmap : ∀ s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹,
      s + c ∈ Ioo (-delta⁻¹) delta⁻¹) :
    akJ epsilon (nD.cS8 c B) := by
  intro q a b
  have heq : (fun p => vh (nD.cS8 c B)
      (chartAt (Qa ℝ (Fin 2)) q) p a b) =
      (fun p => vh B
        (chartAt (Qa ℝ (Fin 2)) q) (p + (0, c)) a b) := by
    funext p
    exact nD.lOx c B _ p a b
  rw [heq]
  exact (hB q a b).comp (contDiff_id.add contDiff_const).contDiffOn
    (fun p hp => ⟨by simpa using hp.1, hmap p.2 hp.2⟩)
theorem akJ.const_mul {epsilon beta : ℝ}
    {B : abl} (hB : akJ epsilon B) :
    akJ epsilon (fun z v w => beta * B z v w) := by
  intro q a b
  exact contDiffOn_const.mul (hB q a b)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.M13
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem wRQ (D : aO g) {Q : ℝ} (hQ : 0 < Q)
    (u : M → ℝ) (x : M) :
    (aol D Q hQ).gradient u x = Q⁻¹ • D.gradient u x := by
  apply (g.akx x).injective
  ext v
  have h := (aol D Q hQ).aha u x v
  change Q * g.inner x ((aol D Q hQ).gradient u x) v =
    mvfderiv (𝓡 n) u x v at h
  simp only [map_smul, smul_apply, smul_eq_mul, D.aha]
  field_simp [hQ.ne'] at h ⊢
  nlinarith
theorem wRR (D : aO g) {Q : ℝ} (hQ : 0 < Q)
    {u : M → ℝ} {x : M} (hu : Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞ u x) :
    (aol D Q hQ).laplacian u x = D.laplacian u x / Q := by
  have oR : (aol D Q hQ).gradient u = Q⁻¹ • D.gradient u := by
    funext y
    exact wRQ D hQ u y
  rw [(aol D Q hQ).eH5 hu,
    D.eH5 hu, oR]
  change LinearMap.trace ℝ (Qb (𝓡 n) x)
    (D.connection (Q⁻¹ • D.gradient u) x).toLinearMap = _
  rw [D.connection.isCovariantDerivativeOn.smul_const Q⁻¹
    ((D.aH7 hu).mdifferentiableAt (by simp))]
  change LinearMap.trace ℝ (Qb (𝓡 n) x)
    (Q⁻¹ • (D.connection (D.gradient u) x).toLinearMap) = _
  simp only [map_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]
end PoincareMT.M13
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (cRZ)
end PoincareMT.Proofs.M03
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (jHB)
end PoincareMT.Proofs.M03
end
section
set_option autoImplicit true
namespace PoincareMT.M10
export PoincareMT.abG (flT)
end PoincareMT.M10
end
section
set_option autoImplicit true
namespace PoincareMT.M13
export PoincareMT.Homothety (cPb)
end PoincareMT.M13
namespace PoincareMT.M13
export PoincareMT.Homothety (a9V)
end PoincareMT.M13
namespace PoincareMT.M13
export PoincareMT.Homothety (cGF)
end PoincareMT.M13
end
section
open Matrix
open scoped Manifold ContDiff
namespace PoincareMT.nD
def eUi : Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine ⟨!![1, 0, 0; 0, -1, 0; 0, 0, -1], mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩⟩
  · rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two]
  · norm_num [Matrix.det_fin_three, Matrix.cons_val_two]
def fmb : Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine ⟨!![1, 0, 0; 0, 0, -1; 0, 1, 0], mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩⟩
  · rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two]
  · norm_num [Matrix.det_fin_three, Matrix.cons_val_two]
theorem w2m (x : cZ) :
    aav eUi x =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x 0, -x 1, -x 2] := by
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  ext i
  fin_cases i <;> simp [aav, eUi,
    dotProduct, Fin.sum_univ_three]
theorem lQ5 (x : cZ) :
    aav fmb x =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x 0, -x 2, x 1] := by
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  ext i
  fin_cases i <;> simp [aav, fmb,
    dotProduct, Fin.sum_univ_three]
set_option backward.isDefEq.respectTransparency false in
theorem itq (g₀ : k5)
    (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x u v : cZ) :
    g₀.metric.inner (aav A x) (aav A u) (aav A v) =
      g₀.metric.inner x u v := by
  have h := g₀.apb A x u v
  erw [cJG] at h
  exact h
private theorem jQN (i : Fin 3) (r : ℝ) :
    aav eUi (EuclideanSpace.single i r) =
      if i = 0 then EuclideanSpace.single i r else -EuclideanSpace.single i r := by
  rw [w2m]
  ext j
  fin_cases i <;> fin_cases j <;> simp
private theorem w2n (r : ℝ) :
    aav fmb (EuclideanSpace.single (0 : Fin 3) r) =
      EuclideanSpace.single (0 : Fin 3) r := by
  rw [lQ5]
  ext j
  fin_cases j <;> simp
private theorem pxs :
    aav fmb (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) =
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  rw [lQ5]
  ext j
  fin_cases j <;> simp
private theorem w2o :
    aav fmb (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
      -EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  rw [lQ5]
  ext j
  fin_cases j <;> simp
set_option backward.isDefEq.respectTransparency false in
theorem lQ6 (g₀ : k5) (r : ℝ) :
    let x := EuclideanSpace.single (0 : Fin 3) r
    let b := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    g₀.metric.inner x (b 0) (b 1) = 0 ∧
      g₀.metric.inner x (b 0) (b 2) = 0 ∧
      g₀.metric.inner x (b 1) (b 2) = 0 ∧
      g₀.metric.inner x (b 2) (b 2) = g₀.metric.inner x (b 1) (b 1) := by
  let x : cZ := EuclideanSpace.single 0 r
  let b := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
  change g₀.metric.inner x (b 0) (b 1) = 0 ∧
    g₀.metric.inner x (b 0) (b 2) = 0 ∧ g₀.metric.inner x (b 1) (b 2) = 0 ∧
    g₀.metric.inner x (b 2) (b 2) = g₀.metric.inner x (b 1) (b 1)
  have hxH : aav eUi x = x := by simp [x, jQN]
  have pxt : aav eUi (b 0) = b 0 := by simp [b, jQN]
  have w2p : aav eUi (b 1) = -b 1 := by simp [b, jQN]
  have w2q : aav eUi (b 2) = -b 2 := by simp [b, jQN]
  have h01 := itq g₀ eUi x (b 0) (b 1)
  have h02 := itq g₀ eUi x (b 0) (b 2)
  erw [hxH, pxt, w2p, map_neg] at h01
  erw [hxH, pxt, w2q, map_neg] at h02
  have hxQ : aav fmb x = x := w2n r
  have h12 := itq g₀ fmb x (b 1) (b 2)
  erw [hxQ, pxs, w2o, map_neg] at h12
  have hsym := g₀.metric.symm x (b 2) (b 1)
  have h22 := itq g₀ fmb x (b 1) (b 1)
  erw [hxQ, pxs] at h22
  exact ⟨by linarith, by linarith, by linarith, h22⟩
set_option backward.isDefEq.respectTransparency false in
theorem w2d (g₀ : k5) (r : ℝ)
    (u v : cZ) :
    let x := EuclideanSpace.single (0 : Fin 3) r
    let b := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    g₀.metric.inner x u v = g₀.metric.inner x (b 0) (b 0) * u 0 * v 0 +
      g₀.metric.inner x (b 1) (b 1) * (u 1 * v 1 + u 2 * v 2) := by
  let x : cZ := EuclideanSpace.single 0 r
  let b := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
  obtain ⟨h01, h02, h12, h22⟩ := lQ6 g₀ r
  change g₀.metric.inner x (b 0) (b 1) = 0 at h01
  change g₀.metric.inner x (b 0) (b 2) = 0 at h02
  change g₀.metric.inner x (b 1) (b 2) = 0 at h12
  change g₀.metric.inner x (b 2) (b 2) = g₀.metric.inner x (b 1) (b 1) at h22
  have h10 : g₀.metric.inner x (b 1) (b 0) = 0 :=
    (g₀.metric.symm x (b 1) (b 0)).trans h01
  have h20 : g₀.metric.inner x (b 2) (b 0) = 0 :=
    (g₀.metric.symm x (b 2) (b 0)).trans h02
  have h21 : g₀.metric.inner x (b 2) (b 1) = 0 :=
    (g₀.metric.symm x (b 2) (b 1)).trans h12
  have hsum (w : cZ) : ∑ i, w i • b i = w := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w
  let B : cZ →L[ℝ] cZ →L[ℝ] ℝ := g₀.metric.inner x
  change B (b 0) (b 1) = 0 at h01
  change B (b 0) (b 2) = 0 at h02
  change B (b 1) (b 2) = 0 at h12
  change B (b 1) (b 0) = 0 at h10
  change B (b 2) (b 0) = 0 at h20
  change B (b 2) (b 1) = 0 at h21
  change B (b 2) (b 2) = B (b 1) (b 1) at h22
  change B u v = B (b 0) (b 0) * u 0 * v 0 +
    B (b 1) (b 1) * (u 1 * v 1 + u 2 * v 2)
  calc
    B u v = B (∑ i, u i • b i) (∑ i, v i • b i) := by rw [hsum, hsum]
    _ = _ := by
      simp only [map_add, _root_.add_apply, map_smul, _root_.smul_apply, smul_eq_mul,
        Fin.sum_univ_three, h01, h02, h12, h10, h20, h21, h22]
      ring
end PoincareMT.nD
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.nD
noncomputable def cJH (a r : ℝ) : ℝ :=
  deriv (blc a) r / (2 * r * blc a r)
noncomputable def c2E (a r : ℝ) : ℝ :=
  bP2 a r - deriv (blc a) r / (2 * r)
noncomputable def dEw (a r : ℝ) : ℝ :=
  deriv (bP2 a) r / (2 * r) -
    2 * cJH a r * bP2 a r
theorem lPG (a : ℝ) {x : cZ} (hx : x ≠ 0)
    (u v w : cZ) :
    fderiv ℝ (fun y => aXt a y u v) x w =
      deriv (blc a) ‖x‖ / ‖x‖ * inner ℝ x w * inner ℝ u v +
      deriv (bP2 a) ‖x‖ / ‖x‖ * inner ℝ x w *
        (inner ℝ x u * inner ℝ x v) +
      bP2 a ‖x‖ *
        (inner ℝ w u * inner ℝ x v + inner ℝ x u * inner ℝ w v) := by
  exact Poincare.pv2 hx
    ((lPA a (norm_ne_zero_iff.mpr hx)).differentiableAt
      (by simp)).hasDerivAt
    ((pvX a (norm_ne_zero_iff.mpr hx)).differentiableAt
      (by simp)).hasDerivAt u v w
noncomputable def lPH (a : ℝ) (ha : 0 < a) (hapi : a ≤ Real.pi / 2) :
    aO (bDk a ha hapi) :=
  (bDk a ha hapi).a6k
set_option backward.isDefEq.respectTransparency false in
theorem pv3 {a : ℝ} (ha : 0 < a) (hapi : a ≤ Real.pi / 2)
    (D : aO (bDk a ha hapi))
    {x : cZ} (hx : x ≠ 0) (u v : cZ) :
    D.connection (fun _ => v) x u =
      Poincare.bXO (cJH a ‖x‖)
        (c2E a ‖x‖) (dEw a ‖x‖) x u v := by
  apply ((bDk a ha hapi).akx x).injective
  ext w
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hc : blc a ‖x‖ ≠ 0 :=
    (jQf ha.le hapi (norm_nonneg x)).ne'
  have hr : blc a ‖x‖ +
      bP2 a ‖x‖ * ‖x‖ ^ 2 = 1 := by
    rw [jQi]
    ring
  have hA : 2 * blc a ‖x‖ * cJH a ‖x‖ =
      deriv (blc a) ‖x‖ / ‖x‖ := by
    unfold cJH
    field_simp
  have hB : 2 * c2E a ‖x‖ = 2 * bP2 a ‖x‖ -
      deriv (blc a) ‖x‖ / ‖x‖ := by
    unfold c2E
    ring
  have hC : 2 * (dEw a ‖x‖ +
      2 * cJH a ‖x‖ * bP2 a ‖x‖) =
      deriv (bP2 a) ‖x‖ / ‖x‖ := by
    unfold dEw
    ring
  have hk := D.bZK x u v w
  change 2 * aXt a x (D.connection (fun _ => v) x u) w =
    fderiv ℝ (fun y => aXt a y v w) x u +
    fderiv ℝ (fun y => aXt a y w u) x v -
    fderiv ℝ (fun y => aXt a y u v) x w at hk
  rw [lPG a hx, lPG a hx,
    lPG a hx] at hk
  have he := Poincare.wXy _ _ _ _ _ _ _ x u v w hr hA hB hC
  change aXt a x (D.connection (fun _ => v) x u) w =
    aXt a x _ w
  rw [ebH a x (Poincare.bXO _ _ _ x u v) w]
  linarith only [hk, he]
end PoincareMT.nD
end
section
open Poincare Manifold
open scoped Manifold ContDiff Bundle ENNReal NNReal
namespace PoincareMT.nD
theorem wXn {a e : ℝ} (ha : 0 < a)
    (hapi : a ≤ Real.pi / 2) (he : 0 < e) (x v : cZ) :
    |(cuU e x)⁻¹ * inner ℝ x v| ≤
      (bDk a ha hapi).cV x v := by
  have hg : 0 ≤ aXt a x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (pvV ha.le hapi x v hv).le
  have hp := wXo he x
  have hs : cuU e x ^ 2 = ‖x‖ ^ 2 + e ^ 2 :=
    Real.sq_sqrt (by positivity)
  have ht : Real.sqrt (aXt a x v v) ^ 2 = aXt a x v v :=
    Real.sq_sqrt hg
  have hr := wXp ha.le hapi x v
  have hsq : (inner ℝ x v) ^ 2 ≤
      (cuU e x * Real.sqrt (aXt a x v v)) ^ 2 := by
    rw [mul_pow, hs, ht]
    nlinarith [mul_nonneg (sq_nonneg e) hg]
  have habs : |inner ℝ x v| ≤
      cuU e x * Real.sqrt (aXt a x v v) := by
    have hn := mul_nonneg hp.le (Real.sqrt_nonneg (aXt a x v v))
    nlinarith [sq_abs (inner ℝ x v), abs_nonneg (inner ℝ x v)]
  change |(cuU e x)⁻¹ * inner ℝ x v| ≤ Real.sqrt (aXt a x v v)
  rw [abs_mul, abs_inv, abs_of_pos hp, inv_mul_eq_div]
  exact (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using habs)
set_option backward.isDefEq.respectTransparency false in
theorem wXq {a e : ℝ} (ha : 0 < a)
    (hapi : a ≤ Real.pi / 2) (he : 0 < e) (x y : cZ) :
    edist (cuU e x) (cuU e y) ≤
      (bDk a ha hapi).edist x y := by
  let g := bDk a ha hapi
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : cZ → Type) :=
    ⟨g.toRiemannianMetric⟩
  apply wXr
    (contMDiff_iff_contDiff.mpr ((wXs he).of_le (by simp)))
  intro z
  let L : Qb (𝓡 3) z →L[ℝ] ℝ :=
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (cuU e) z
  change ‖L‖ₑ ≤ 1
  rw [← ofReal_norm, ENNReal.ofReal_le_one]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  change |L v| ≤
    Real.sqrt (aXt a z v v)
  have hL : L = (cuU e z)⁻¹ • innerSL ℝ z := by
    simpa only [L, mfderiv_eq_fderiv] using (wXt he z).fderiv
  rw [hL]
  exact wXn ha hapi he z v
set_option backward.isDefEq.respectTransparency false in
theorem pv1 {a : ℝ} (ha : 0 < a)
    (hapi : a ≤ Real.pi / 2) (x y : cZ) :
    (bDk a ha hapi).edist x y ≤ edist x y := by
  let g := bDk a ha hapi
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : cZ → Type) :=
    ⟨g.toRiemannianMetric⟩
  change riemannianEDist (𝓡 3) x y ≤ edist x y
  calc
    _ ≤ (1 : ℝ≥0∞) * edist x y := by
      apply dNp (I := 𝓡 3)
        (f := fun z : cZ => z) (s := Set.univ) (K := 1)
        convex_univ (fun _ _ => contMDiffAt_id) ?_ (Set.mem_univ x) (Set.mem_univ y)
      intro z _
      let L : cZ →L[ℝ] Qb (𝓡 3) z :=
        mfderiv (𝓡 3) (𝓡 3) (fun z : cZ => z) z
      change ‖L‖ₑ ≤ (1 : ℝ≥0)
      rw [← ofReal_norm, ENNReal.ofReal_le_coe]
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v
      rw [one_mul]
      change g.cV z
        (mfderiv (𝓡 3) (𝓡 3) (fun z : cZ => z) z v) ≤ ‖v‖
      rw [mfderiv_eq_fderiv, fderiv_fun_id]
      exact wXu ha hapi z v
    _ = _ := one_mul _
theorem wXv {a : ℝ} (ha : 0 < a)
    (hapi : a ≤ Real.pi / 2) (x : cZ) :
    ENNReal.ofReal ‖x‖ ≤ (bDk a ha hapi).edist 0 x := by
  have hfinite : (bDk a ha hapi).edist 0 x ≠ ⊤ :=
    ne_top_of_le_ne_top (edist_ne_top 0 x) (pv1 ha hapi 0 x)
  apply (ENNReal.ofReal_le_iff_le_toReal hfinite).mpr
  by_contra h
  have hlt : ((bDk a ha hapi).edist 0 x).toReal < ‖x‖ :=
    lt_of_not_ge h
  let e := (‖x‖ - ((bDk a ha hapi).edist 0 x).toReal) / 2
  have he : 0 < e := by dsimp [e]; linarith
  have hb := wXq ha hapi he 0 x
  rw [wXw he.le, edist_dist, Real.dist_eq,
    ENNReal.ofReal_le_iff_le_toReal hfinite, abs_sub_comm] at hb
  have hs := (le_abs_self (cuU e x - e)).trans hb
  have hn := wXx e x
  dsimp [e] at hs
  linarith
theorem jQh {a : ℝ} (ha : 0 < a)
    (hapi : a ≤ Real.pi / 2) (x : cZ) :
    (bDk a ha hapi).edist 0 x = ENNReal.ofReal ‖x‖ := by
  apply le_antisymm
  · simpa only [edist_dist, dist_zero_left] using pv1 ha hapi 0 x
  · exact wXv ha hapi x
theorem pvR {a : ℝ} (ha : 0 < a)
    (hapi : a ≤ Real.pi / 2) (r : ℝ) :
    (bDk a ha hapi).ball 0 r = Metric.ball 0 r := by
  ext x
  simp only [RiemannianMetric.ball, Set.mem_ofPred_eq, jQh ha hapi,
    Metric.mem_ball, dist_zero_right]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg x)
theorem wXl {a r : ℝ} (ha : 0 < a)
    (hapi : a ≤ Real.pi / 2) (hr : 0 ≤ r) :
    {x : cZ | (bDk a ha hapi).edist 0 x ≤
      ENNReal.ofReal r} = Metric.closedBall 0 r := by
  ext x
  simp only [Set.mem_ofPred_eq, jQh ha hapi,
    Metric.mem_closedBall, dist_zero_right]
  exact ENNReal.ofReal_le_ofReal_iff hr
end PoincareMT.nD
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.nD
structure dT3 (G : uO.{u})
    (epsilon C A : ℝ) (p : G.point) : Prop where
  canonical : Nonempty (aRg (F := G) p.1 p.2 epsilon C)
  lM6 : ∀ v : Qb (𝓡 3) p.2, (G.metric p.1).inner p.2 v v = 1 →
    |mvfderiv (𝓡 3) (G.connection p.1).aF p.2 v| ≤
      A * (G.scalar p) ^ (3 / 2 : ℝ)
  doq : ∀ b (ht : p.1 ∈ (G.box b).interval)
    (x : (G.box b).carrier.carrier), (G.box b).forward p.1 ht x = p.2 →
      ∃ d : ℝ, HasDerivWithinAt (fun s => ((G.box b).flow.connection s).aF x)
        d (G.box b).interval p.1 ∧
          |d| ≤ A * (((G.box b).flow.connection p.1).aF x) ^ 2
theorem wOi
    {G : uO.{u}} {epsilon C A : ℝ} (p : G.point)
    (adX : ∀ q : G.point, q.1 ≤ p.1 → 4 * G.scalar p ≤ G.scalar q →
      dT3 G epsilon C A q) :
    c0I G epsilon C p.1 p.2 := by
  apply esK.oOR
  intro t _ ht x hx
  exact (adX ⟨t, x⟩ ht hx).canonical
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.d9
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
namespace brh
theorem aif {x : M} (hx : x ∈ N.carrier) :
    N.cO (N.dD x) = x := by
  have h := congrArg Subtype.val (N.dD_right x hx)
  rw [N.cO_eq] at h
  exact h
end brh
export brh (aif)
theorem cuS (a b : ℝ) : IsOpen (N.region a b) :=
  N.afX.continuousOn.snd.isOpen_inter_preimage
    N.rO isOpen_Ioo
theorem cnr {a b : ℝ} (ha : -N.epsilon⁻¹ ≤ a) (hb : b ≤ N.epsilon⁻¹) :
    N.region a b = N.cO '' (univ ×ˢ Ioo a b) := by
  ext x
  constructor
  · intro hx
    exact ⟨N.dD x, ⟨mem_univ _, hx.2⟩,
      N.aif hx.1⟩
  · rintro ⟨z, hz, rfl⟩
    have hzN : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
      ⟨ha.trans_lt hz.2.1, hz.2.2.trans_le hb⟩
    refine ⟨N.a4z hzN, ?_⟩
    rw [N.cnq hzN]
    exact hz.2
theorem fU8 {a b : ℝ}
    (ha : -N.epsilon⁻¹ ≤ a) (hb : b ≤ N.epsilon⁻¹) : IsPreconnected (N.region a b) := by
  have hrank : 1 < Module.rank ℝ (Qa ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  let : PreconnectedSpace aZ :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere hrank 0 1)
  rw [N.cnr ha hb]
  apply (isPreconnected_univ.prod isPreconnected_Ioo).image N.cO
  apply N.acz.continuousOn.mono
  intro z hz
  exact ⟨mem_univ _, ha.trans_lt hz.2.1, hz.2.2.trans_le hb⟩
theorem ewd {x : M} (hx : x ∈ N.carrier) :
    x ∈ N.lK ↔ (N.dD x).2 = 0 := by
  rw [N.amF]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz0 : z.2 = 0 := hz.2
    have h0 : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
      ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
    rw [N.cnq (by simpa only [hz0] using h0)]
    exact hz0
  · intro hz
    exact ⟨N.dD x, ⟨mem_univ _, hz⟩,
      N.aif hx⟩
theorem wOw {O : Set M} (hO : IsOpen O)
    (hSO : N.lK ⊆ O) :
    ∃ r : ℝ, 0 < r ∧ r ≤ N.epsilon⁻¹ ∧ N.region (-r) r ⊆ O := by
  let W := (univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) ∩ N.cO ⁻¹' O
  have hW : IsOpen W := N.acz.continuousOn.isOpen_inter_preimage
    (isOpen_univ.prod isOpen_Ioo) hO
  have he : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have hSW : (univ : Set aZ) ×ˢ ({0} : Set ℝ) ⊆ W := by
    rintro ⟨q, s⟩ ⟨_, hs⟩
    have hs0 : s = 0 := hs
    subst s
    refine ⟨⟨mem_univ _, neg_neg_of_pos he, he⟩, hSO ?_⟩
    rw [N.amF]
    exact ⟨(q, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  obtain ⟨u, v, _, hv, hu, h0v, huv⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hW hSW
  obtain ⟨δ, hδ, hδv⟩ := Metric.isOpen_iff.mp hv 0 (h0v rfl)
  let r := min (δ / 2) (N.epsilon⁻¹ / 2)
  have hr : 0 < r := lt_min (half_pos hδ) (half_pos he)
  have hrδ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  refine ⟨r, hr, (min_le_right _ _).trans (half_le_self he.le), ?_⟩
  intro x hx
  have hball : (N.dD x).2 ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨(neg_lt_neg hrδ).trans hx.2.1, hx.2.2.trans hrδ⟩
  have xQ := (huv ⟨hu (mem_univ _), hδv hball⟩).2
  change N.cO (N.dD x) ∈ O at xQ
  rwa [N.aif hx.1] at xQ
theorem gFn {a b : ℝ}
    (ha : -N.epsilon⁻¹ < a) (hb : b < N.epsilon⁻¹) :
    Qn (N.cO '' (univ ×ˢ Icc a b)) := by
  apply (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
  apply N.acz.continuousOn.mono
  intro z hz
  exact ⟨mem_univ _, ha.trans_le hz.2.1, hz.2.2.trans_lt hb⟩
theorem jO9 {a b : ℝ}
    (ha : -N.epsilon⁻¹ < a) (hb : b < N.epsilon⁻¹) :
    N.cO '' (univ ×ˢ Icc a b) ⊆ N.carrier := by
  rintro _ ⟨z, hz, rfl⟩
  exact N.a4z ⟨ha.trans_le hz.2.1, hz.2.2.trans_lt hb⟩
end PoincareMT.d9
namespace PoincareMT.nJ
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qi M] [Qs M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : nJ g)
namespace brh
theorem boX : N.aa4 ⊆ N.vQ := by
  rw [← N.aFw]
  exact frontier_subset_closure.trans N.aCB.isClosed.closure_subset
end brh
export brh (boX)
theorem irn : Disjoint N.core N.j9.carrier := by
  apply Set.disjoint_left.mpr
  intro x hx he
  have hy : x ∈ N.vQ := interior_subset (N.ar6 ▸ hx)
  rw [N.al8] at hy
  exact hy.2 he
theorem jPa {b : ℝ} (hb : -N.epsilon⁻¹ < b) :
    N.aa4 ⊆ closure (N.j9.region (-N.epsilon⁻¹) b) := by
  by_cases kF : -N.epsilon⁻¹ / 2 ≤ b
  · apply N.aUy.trans
    apply closure_mono
    intro x hx
    exact ⟨hx.1, hx.2.1, hx.2.2.trans_le kF⟩
  have aBT : -N.j9.epsilon⁻¹ < b := by rwa [N.afa]
  have tW : -N.epsilon⁻¹ / 2 < N.j9.epsilon⁻¹ := by
    rw [N.afa]
    have he : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
    linarith
  let K := N.j9.cO '' (univ ×ˢ Icc b (-N.epsilon⁻¹ / 2))
  have hK : Qn K := N.j9.gFn aBT tW
  have irm : K ⊆ N.j9.carrier :=
    N.j9.jO9 aBT tW
  have hsplit : N.j9.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) ⊆
      N.j9.region (-N.epsilon⁻¹) b ∪ K := by
    intro x hx
    by_cases hxb : (N.j9.dD x).2 < b
    · exact Or.inl ⟨hx.1, hx.2.1, hxb⟩
    · apply Or.inr
      refine ⟨N.j9.dD x, ⟨mem_univ _, le_of_not_gt hxb, hx.2.2.le⟩,
        N.j9.aif hx.1⟩
  intro x hx
  have psQ := closure_mono hsplit (N.aUy hx)
  rw [closure_union, hK.isClosed.closure_eq] at psQ
  rcases psQ with cX5 | hxK
  · exact cX5
  · have aj8 := (PoincareMT.nJ.brh.boX N) hx
    rw [N.al8] at aj8
    exact False.elim (aj8.2 (irm hxK))
end PoincareMT.nJ
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem wOC {r : ℝ} (hr : r < N.epsilon⁻¹) :
    Qn (N.cO '' (univ ×ˢ Icc (-r) r)) := by
  have hsub : (univ : Set aZ) ×ˢ Icc (-r) r ⊆
      univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    intro z hz
    exact ⟨hz.1, (neg_lt_neg hr).trans_le hz.2.1, hz.2.2.trans_lt hr⟩
  exact (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    (N.acz.continuousOn.mono hsub)
theorem wOD (epsilon : ℝ) :
    N.fU9 epsilon ⊆
      N.cO '' (univ ×ˢ Icc (-epsilon⁻¹) epsilon⁻¹) := by
  intro x hx
  refine ⟨N.dD x, ⟨mem_univ _, hx.2.2.1.le, hx.2.2.2.le⟩, ?_⟩
  have h := congrArg (fun y : N.carrier => (y : M))
    (N.dD_right x hx.1)
  rw [N.cO_eq] at h
  exact h
end PoincareMT.d9
namespace PoincareMT.ab9
variable {S : aew.{u}} {J : Set ℝ}
  (C : ab9 S J)
theorem psf
    (g : RiemannianMetric 3 C.limit.rS.carrier) (N : d9 g)
    {r : ℝ} (hr : r < N.epsilon⁻¹) (hJ : Icc (-1 : ℝ) 0 ⊆ J) :
    ∀ᶠ k : ℕ in atTop,
      N.cO '' (univ ×ˢ Icc (-r) r) ⊆ C.exhaustion.space k ∧
      Icc (-1 : ℝ) 0 ⊆ Icc (-C.exhaustion.time k) 0 := by
  obtain ⟨j, hj⟩ := C.aoZ
    (N.wOC hr)
  filter_upwards [eventually_ge_atTop j, C.exhaustion.bJr _ isCompact_Icc hJ]
    with k hk ht
  exact ⟨hj.trans (C.exhaustion.avu hk), ht⟩
theorem wOE
    (g : RiemannianMetric 3 C.limit.rS.carrier) (N : d9 g)
    {epsilon : ℝ} (hepsilon : N.epsilon < epsilon) (hJ : Icc (-1 : ℝ) 0 ⊆ J) :
    ∀ᶠ k : ℕ in atTop,
      N.fU9 epsilon ⊆ C.exhaustion.space k ∧
      Icc (-1 : ℝ) 0 ⊆ Icc (-C.exhaustion.time k) 0 := by
  have hinv : epsilon⁻¹ < N.epsilon⁻¹ := inv_strictAnti₀ N.epsilon_pos hepsilon
  filter_upwards [C.psf g N hinv hJ] with k hk
  exact ⟨(N.wOD epsilon).trans hk.1, hk.2⟩
end PoincareMT.ab9
end
section
open Set Filter
open scoped Manifold ContDiff BigOperators Topology
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
theorem psD {u : ℝ} (hu : u < 1)
    (q : aZ) {B : abl} {x : n6}
    (hB : ∀ a b : Fin 3, Qp ℝ ∞ (fun y =>
      vh B (chartAt E₂ q) y a b) x)
    (k : ℕ) (a : Fin (2 + k) → Fin 3) :
    Qp ℝ ∞ (fun y =>
      abt u (chartAt E₂ q) B k y a) x := by
  induction k with
  | zero =>
    exact (hB (a 0) (a 1)).sub
      (dT4 u q (a 0) (a 1)).contDiffAt
  | succ k ih =>
    exact (((ih (fun i => a i.succ)).fderiv_right (by simp)).clm_apply
      contDiffAt_const).sub
      (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        (jPb hu q j (a 0) (a i.succ)).contDiffAt.mul
          (ih (Function.update (fun l => a l.succ) i j)))
theorem irF
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (delta : ℝ) (B : abl),
      acF delta 0 B → N ≤ Nat.floor delta⁻¹ →
      ∀ (q : aZ) (s : ℝ), s ∈ Ioo (-delta⁻¹) delta⁻¹ →
      ∀ j ≤ N, ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh B (chartAt E₂ q) y a b -
            ab6 0 (chartAt E₂ q) y a b) (chartAt E₂ q q, s)‖ ≤
          C * Real.sqrt (delta ^ 2 / (1 / 2 : ℝ) ^ (2 + N)) := by
  classical
  obtain ⟨D, hD, hDb⟩ :=
    psC
      (by norm_num : (0 : ℝ) < 1) N
  let ell : Fin 3 → n6 →L[ℝ] ℝ :=
    ![(EuclideanSpace.proj 0).comp (ContinuousLinearMap.fst ℝ E₂ ℝ),
      (EuclideanSpace.proj 1).comp (ContinuousLinearMap.fst ℝ E₂ ℝ),
      ContinuousLinearMap.snd ℝ E₂ ℝ]
  have hframe (v : n6) :
      ∑ i, ell i v • oK i = v := by
    convert lNy v using 1
    apply Finset.sum_congr rfl
    intro i _
    fin_cases i <;> rfl
  let L : ℝ := max 1 ((∑ i, ‖ContinuousLinearMap.smulRightL ℝ
    n6 ℝ (ell i)‖) *
      (1 + (2 + N : ℕ) * (3 : ℝ) * (2 : ℝ) ^ N * D))
  have hL₁ : 1 ≤ L := le_max_left _ _
  refine ⟨L ^ N, pow_nonneg (zero_le_one.trans hL₁) _, ?_⟩
  intro delta B hB hN q s hs j hj a b
  let x : n6 := (chartAt E₂ q q, s)
  let T := abt 0 (chartAt E₂ q) B
  have hxs : x ∈ (chartAt E₂ q).target ×ˢ Ioo (-delta⁻¹) delta⁻¹ :=
    ⟨(chartAt E₂ q).map_source (mem_chart_source E₂ q), hs⟩
  have hBs (a b : Fin 3) : Qp ℝ ∞ (fun y =>
      vh B (chartAt E₂ q) y a b) x :=
    (hB.1 q a b).contDiffAt (((chartAt E₂ q).open_target.prod isOpen_Ioo).mem_nhds hxs)
  have hTs (k : ℕ) (_hk : k ≤ N) (a : Fin (2 + k) → Fin 3) :
      Qp ℝ ∞ (fun y => T k y a) x :=
    psD (by norm_num) q hBs k a
  have h := wQd
    oK ell hframe 2 N x
    (fun y => akc 0 (chartAt E₂ q) y) T
    (fun a b d => (jPb
      (by norm_num : (0 : ℝ) < 1) q a b d).contDiffAt) hTs
    (fun _ _ _ => Filter.Eventually.of_forall fun _ => rfl)
    hD hL₁ (Real.sqrt_nonneg _)
    (by simpa only [Fintype.card_fin, Nat.cast_ofNat] using (le_max_right 1 _ : _ ≤ L))
    (fun l hl a b d => hDb q s l hl a b d)
    (fun k hk a => wOQ hB N hN q hs k hk a)
    0 j (by simpa using hj) ![a, b]
  change ‖iteratedFDeriv ℝ j (fun y => T 0 y ![a, b]) x‖ ≤ _
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hL₁ hj) (Real.sqrt_nonneg _))
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ}
theorem wZz (e : ahQ g)
    (s : ℝ) {z : amy} (hz : 0 < z.2) (hsz : 0 < z.2 + s) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (amH e s)
      (e.coordinate z) := by
  let V : ℝ → Set amy := fun r => univ ×ˢ Ioi (max 0 r)
  have hpos : ∀ r, ∀ w ∈ V r, 0 < w.2 :=
    fun _ _ hw => (le_max_left _ _).trans_lt hw.2
  have hshift : ∀ r, ∀ w ∈ V (-r), 0 < w.2 + r := by
    intro r w hw
    have hh := (le_max_right 0 (-r)).trans_lt hw.2
    linarith
  let D : PartialDiffeomorph (𝓡 3) (𝓡 3) cZ cZ ∞ :=
    { toFun := amH e s
      invFun := amH e (-s)
      source := e.coordinate '' V (-s)
      target := e.coordinate '' V s
      map_source' := by
        rintro _ ⟨w, hw, rfl⟩
        rw [bPY e s (hpos _ _ hw).le]
        refine ⟨(w.1, w.2 + s), ⟨mem_univ _, ?_⟩, rfl⟩
        change max 0 s < w.2 + s
        exact max_lt_iff.mpr ⟨hshift s w hw, by have hh := hpos _ _ hw; linarith⟩
      map_target' := by
        rintro _ ⟨w, hw, rfl⟩
        rw [bPY e (-s) (hpos _ _ hw).le]
        refine ⟨(w.1, w.2 + -s), ⟨mem_univ _, ?_⟩, rfl⟩
        change max 0 (-s) < w.2 + -s
        have hh := (le_max_right 0 s).trans_lt hw.2
        exact max_lt_iff.mpr ⟨by linarith, by have hp := hpos _ _ hw; linarith⟩
      left_inv' := by
        rintro _ ⟨w, hw, rfl⟩
        rw [bPY e s (hpos _ _ hw).le,
          bPY e (-s) (hshift s w hw).le]
        simp
      right_inv' := by
        rintro _ ⟨w, hw, rfl⟩
        have hh := (le_max_right 0 s).trans_lt hw.2
        rw [bPY e (-s) (hpos _ _ hw).le,
          bPY e s (show 0 ≤ w.2 + -s by linarith)]
        simp
      open_source := ebD e
        (isOpen_univ.prod isOpen_Ioi) (hpos (-s))
      open_target := ebD e
        (isOpen_univ.prod isOpen_Ioi) (hpos s)
      contMDiffOn_toFun := by
        rintro _ ⟨w, hw, rfl⟩
        exact (flZ e s
          (hpos _ _ hw) (hshift s w hw)).contMDiffWithinAt
      contMDiffOn_invFun := by
        rintro _ ⟨w, hw, rfl⟩
        have hh := (le_max_right 0 s).trans_lt hw.2
        exact (flZ e (-s)
          (hpos _ _ hw) (by linarith)).contMDiffWithinAt }
  refine ⟨D, ⟨z, ⟨mem_univ _, max_lt_iff.mpr ⟨hz, by linarith⟩⟩, rfl⟩, ?_⟩
  exact fun _ _ => rfl
instance afcH (e : ahQ g) :
    Nonempty (aoG e) := by
  let u : aZ := ⟨EuclideanSpace.single 0 1, by simp⟩
  exact ⟨⟨e.coordinate (u, 4), ⟨(u, 4), ⟨mem_univ _, by norm_num⟩, rfl⟩⟩⟩
theorem isP (e : ahQ g)
    {s : ℝ} (hs : -3 < s) :
    letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
    Qr (𝓡 3) (𝓡 3) ∞
      (fun x : aoG e => amH e s x) := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  intro x
  have hi := Poincare.bHw (𝓡 3)
    (aoG e) (aj6 e) ∞ x
  have ht : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (amH e s)
      (x : cZ) := by
    obtain ⟨z, hz, hx⟩ := x.property
    rw [← hx]
    have hh : 3 < z.2 := hz.2.1
    exact wZz e s (by linarith) (by linarith)
  exact hi.comp (𝓡 3) cZ ht
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ}
noncomputable def dUf : ContDiffBump (5 : ℝ) where
  rIn := 3 / 5
  rOut := 9 / 10
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
noncomputable def aSU (e : ahQ g) : cZ → ℝ :=
  dUf ∘ ax0 e
noncomputable def c2G (e : ahQ g)
    (x : cZ) : ℝ := Real.smoothTransition (6 - ax0 e x)
theorem c2D (e : ahQ g) :
    Qm ℝ ∞ (aSU e) ∧ Qm ℝ ∞ (c2G e) := by
  have jD := contMDiff_iff_contDiff.mp (dpU e)
  exact ⟨dUf.contDiff.comp jD,
    Real.smoothTransition.contDiff.comp (contDiff_const.sub jD)⟩
theorem wYY (e : ahQ g) {x : cZ}
    (hx : ax0 e x ∈ Icc (22 / 5 : ℝ) (28 / 5)) : aSU e x = 1 := by
  apply dUf.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq]
  change |ax0 e x - 5| ≤ 3 / 5
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2]
theorem pwp (e : ahQ g) {x : cZ}
    (hx : ax0 e x ≤ 5) : c2G e x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
theorem jQm (e : ahQ g) :
    tsupport (aSU e) ⊆
      {x | ax0 e x ∈ Icc (41 / 10 : ℝ) (59 / 10)} := by
  intro x hx
  have hh := tsupport_comp_subset_preimage (dUf : ℝ → ℝ)
    (dpU e).continuous hx
  change ax0 e x ∈ tsupport (dUf : ℝ → ℝ) at hh
  rw [dUf.tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at hh
  change |ax0 e x - 5| ≤ 9 / 10 at hh
  obtain ⟨hl, hu⟩ := abs_le.mp hh
  constructor <;> linarith
theorem pwq (e : ahQ g) :
    tsupport (c2G e) ⊆ {x | ax0 e x ≤ 6} := by
  apply closure_minimal
  · intro x hx
    by_contra hle
    change ¬ax0 e x ≤ 6 at hle
    have hz : c2G e x = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith [not_le.mp hle])
    exact hx hz
  · exact isClosed_le (dpU e).continuous continuous_const
theorem bXN (e : ahQ g) :
    Qk (aSU e) ∧ Qk (c2G e) := by
  constructor
  · exact (dT2 e (59 / 10)).of_isClosed_subset
      (isClosed_tsupport _) (fun x hx => (jQm e hx).2)
  · exact (dT2 e 6).of_isClosed_subset
      (isClosed_tsupport _) (pwq e)
theorem fU4 (e : ahQ g) {x : cZ}
    (hx : 3 < ax0 e x) :
    ∃ z : amy, 2 < z.2 ∧ e.coordinate z = x ∧
      ax0 e x = 1 + z.2 := by
  have eT3 : x ∈ e.carrier := by
    by_contra hn
    have heq : ax0 e x = 1 := by simp [ax0, hn]
    linarith
  have hz := e.inverse_domain x eT3
  have zF := pu5 e hz
  rw [e.aZ2 eT3] at zF
  have hle : ax0 e x ≤ 1 + (e.inverse x).2 := by
    rw [zF]
    have hb := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one ((e.inverse x).2 - 1)) hz
    linarith
  have htwo : 2 < (e.inverse x).2 := by linarith
  refine ⟨e.inverse x, htwo, e.aZ2 eT3, ?_⟩
  have heq := fVM e htwo.le
  rwa [e.aZ2 eT3] at heq
theorem cBY (e : ahQ g) :
    tsupport (aSU e) ⊆ aoG e := by
  intro x hx
  have hh := jQm e hx
  obtain ⟨z, _, hz, heq⟩ := fU4 e (by linarith [hh.1])
  refine ⟨z, ⟨mem_univ _, ?_⟩, hz⟩
  constructor <;> linarith [hh.1, hh.2]
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.rH
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
noncomputable def aWD
    (e : rJ F C origin scale I U) (hU : IsOpen U)
    (s : ℝ) (hs : s ∈ I) :
    PartialDiffeomorph (𝓡 3) (𝓡 3) C.carrier
      (F.slice (origin + s / scale)).carrier ∞ where
  toFun := e.forward s hs
  invFun := e.inverse s hs
  source := U
  target := e.forward s hs '' U
  map_source' _ hx := mem_image_of_mem _ hx
  map_target' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [e.tA s hs hx]
    exact hx
  left_inv' _ hx := e.tA s hs hx
  right_inv' _ hx := e.z7 s hs hx
  open_source := hU
  open_target := Poincare.ev4 hU
    (e.aa6 s hs) (e.yF s hs) (e.tA s hs)
  contMDiffOn_toFun := e.aa6 s hs
  contMDiffOn_invFun := e.yF s hs
noncomputable def lKJ
    (e : rJ F C origin scale I U) (hU : IsOpen U)
    {T : ℝ} (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier]
    (r : ℝ) (hr : r ∈ I)
    (hr' : origin + r / scale ∈ Ico (F.event T hT).kQ T) :
    PartialDiffeomorph (𝓡 3) (𝓡 3) C.carrier (F.slice T).carrier ∞ :=
  ((aWD e hU r hr).trans
    ((F.event T hT).abr ⟨origin + r / scale, hr'⟩).symm.toPartialDiffeomorph).trans
      (dTQ (F.event T hT).abT)
theorem wEP
    (e : rJ F C origin scale I U) (hU : IsOpen U)
    {T : ℝ} (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier]
    (r : ℝ) (hr : r ∈ I)
    (hr' : origin + r / scale ∈ Ico (F.event T hT).kQ T)
    (hret : ∀ x ∈ U, ((F.event T hT).abr
      ⟨origin + r / scale, hr'⟩).symm (e.forward r hr x) ∈
        interior (F.event T hT).acu) :
    (lKJ e hU hT r hr hr').source = U := by
  ext x
  change ((x ∈ U ∧ e.forward r hr x ∈
    (univ : Set (F.slice (origin + r / scale)).carrier)) ∧
    ((F.event T hT).abr ⟨origin + r / scale, hr'⟩).symm
      (e.forward r hr x) ∈ interior (F.event T hT).acu) ↔ x ∈ U
  exact ⟨fun hx => hx.1.1, fun hx => ⟨⟨hx, mem_univ _⟩, hret x hx⟩⟩
theorem wEQ
    (e : rJ F C origin scale I U) (hU : IsOpen U)
    {T : ℝ} (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier]
    (r : ℝ) (hr : r ∈ I)
    (hr' : origin + r / scale ∈ Ico (F.event T hT).kQ T)
    (hret : ∀ x ∈ U, ((F.event T hT).abr
      ⟨origin + r / scale, hr'⟩).symm (e.forward r hr x) ∈
        interior (F.event T hT).acu) {x : C.carrier} (hx : x ∈ U) :
    lKJ e hU hT r hr hr' x ∈
      interior (F.event T hT).at5 :=
  (dTQ (F.event T hT).abT).map_source (hret x hx)
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "basis" => EuclideanSpace.basisFun (Fin 3) ℝ
variable {g0 : k5} {K : agd} {P : aEX}
  {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
theorem wMu
    (event : amG g0 K P slice metric T)
    {f : E → (slice event.kQ).carrier} {x : E}
    (hf : Qt (𝓡 3) (𝓡 3) ∞ f x)
    (hx : f x ∈ interior event.acu) (a b : Fin 3) :
    bd6 (metric T) (event.abT.map ∘ f) a b x =
      bd6 event.ani (event.aaA.map ∘ f) a b x := by
  have hret := event.abT.agA.contMDiffAt (mem_interior_iff_mem_nhds.mp hx)
  have hlim := event.aaA.agA.contMDiffAt
    (event.aBF_open.mem_nhds (event.bjp (interior_subset hx)))
  have lMI := mfderiv_comp x (hret.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  have a6o := mfderiv_comp x (hlim.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  simpa only [bd6, Function.comp_apply, lMI, a6o,
    ContinuousLinearMap.comp_apply] using
      event.bTJ (f x) (interior_subset hx)
        (mfderiv (𝓡 3) (𝓡 3) f x (basis a)) (mfderiv (𝓡 3) (𝓡 3) f x (basis b))
theorem wMv
    (event : amG g0 K P slice metric T)
    (q : (slice event.kQ).carrier) {x : E}
    (hx : x ∈ (extChartAt (𝓡 3) q).target)
    (hret : (extChartAt (𝓡 3) q).symm x ∈ interior event.acu)
    (a b : Fin 3) :
    bd6 (metric T)
        (event.abT.map ∘ (extChartAt (𝓡 3) q).symm) a b =ᶠ[𝓝 x]
      bd6 event.ani
        (event.aaA.map ∘ (extChartAt (𝓡 3) q).symm) a b := by
  have hc : ∀ y ∈ (extChartAt (𝓡 3) q).target,
      Qt (𝓡 3) (𝓡 3) ∞ (extChartAt (𝓡 3) q).symm y := by
    intro y hy
    exact (contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hy)
  have iJ := (hc x hx).continuousAt.preimage_mem_nhds
    (isOpen_interior.mem_nhds hret)
  filter_upwards [(isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds hx, iJ] with y hy dT0
  exact wMu event (hc y hy) dT0 a b
theorem wMt
    (event : amG g0 K P slice metric T) :
    a6T (slice event.kQ) (slice T) event.aiO.metric
      (metric T) event.abT.map (interior event.acu) T := by
  intro q hq L hL lC hret k a b eta jh
  have l7 : (extChartAt (𝓡 3) q).symm '' L ⊆ event.aBF :=
    hret.trans (interior_subset.trans event.bjp)
  obtain ⟨d, hd, hbound⟩ := event.cm7 q
    (event.bjp (interior_subset hq)) L hL lC l7 k a b eta jh
  refine ⟨d, hd, ?_⟩
  intro t ht hT x hx
  have nQ := ((wMv event q (lC hx)
    (hret (mem_image_of_mem _ hx)) a b).iteratedFDeriv ℝ k).self_of_nhds
  change iteratedFDeriv ℝ k (bd6 (metric T)
      (fun z => event.abT.map ((extChartAt (𝓡 3) q).symm z)) a b) x =
    iteratedFDeriv ℝ k (bd6 event.ani
      (fun z => event.aaA.map ((extChartAt (𝓡 3) q).symm z)) a b) x at nQ
  rw [nQ]
  exact hbound t ht hT x hx
end PoincareMT.rH
end
section
open scoped ContinuousMap
namespace PoincareMT.rH
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
theorem wH1 : ¬ ContractibleSpace S2 := by
  intro h
  let : ContractibleSpace S2 := h
  have hz := Proofs.M02.Topology.cJA S2 2 (by decide)
  have hzZ := hz.of_iso Proofs.M02.Topology.gEW.symm
  have hsub := ModuleCat.isZero_iff_subsingleton.mp hzZ
  have h01 := hsub.elim (0 : ULift ℤ) 1
  exact (zero_ne_one : (0 : ℤ) ≠ 1) (congrArg ULift.down h01)
theorem wH2
    {X : Type*} [Qc X] [T2Space X]
    (f : C(S2, X)) (hf : IsLocalHomeomorph f) : ¬ f.Nullhomotopic := by
  let : PathConnectedSpace S2 := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp))
      (0 : Qa ℝ (Fin 3)) zero_le_one)
  intro hn
  exact wH1
    ((isLocalHomeomorph_iff_isCoveringMap.mp hf).wGl f hn)
end PoincareMT.rH
end
section
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
noncomputable def aWq (D : aO g) {k : ℕ}
    (T : r6 n M k) (x : M)
    (v : Fin k → Qb (𝓡 n) x) : ℝ :=
  ∑ j, ∑ i, D.e4 x (v j) (g.orthonormalBasis x i) *
    T x (Function.update v j (g.orthonormalBasis x i))
lemma jyR (D : aO g)
    (T : r6 n M 2) (x : M)
    (u v : Qb (𝓡 n) x) :
    D.aWq T x ![u, v] =
      ∑ i, (D.e4 x u (g.orthonormalBasis x i) *
          T x ![g.orthonormalBasis x i, v] +
        D.e4 x v (g.orthonormalBasis x i) *
          T x ![u, g.orthonormalBasis x i]) := by
  simp only [aWq, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have h0 : Function.update ![u, v] 0 (g.orthonormalBasis x i) =
      ![g.orthonormalBasis x i, v] := by ext j; fin_cases j <;> simp
    rw [h0]
  · apply Finset.sum_congr rfl
    intro i hi
    have h1 : Function.update ![u, v] 1 (g.orthonormalBasis x i) =
        ![u, g.orthonormalBasis x i] := by ext j; fin_cases j <;> simp
    rw [h1]
end PoincareMT.aO
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
universe u
namespace PoincareMT.ahq.Measure
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [T3Space M] [Qi M] [Qs M]
theorem j0y (g : RiemannianMetric n M)
    (e : Qw (Qa ℝ (Fin n)) M)
    (he : Qo (𝓡 n) (𝓡 n) 1 e e.source)
    (hei : Qo (𝓡 n) (𝓡 n) 1 e.symm e.target)
    {A : Set (Qa ℝ (Fin n))} (hA : MeasurableSet A)
    (bo3 : A ⊆ e.source) :
    m7 g (e '' A) =
      (volume.withDensity (fun y ↦ ENNReal.ofReal (asc g e y))) A := by
  let μ := m7 g
  let pulled := (μ.restrict e.target).map e.symm
  let ν := volume.withDensity (fun y ↦ ENNReal.ofReal (asc g e y))
  let r : ℕ → ℝ≥0 := fun k ↦ 1 + 1 / ((k : ℝ≥0) + 1)
  have hr : ∀ k, (1 : ℝ) < r k := by
    intro k
    have h : (1 : ℝ≥0) < r k := lt_add_of_pos_right _ (by positivity)
    exact_mod_cast h
  have hrt : Tendsto r atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ≥0))).add tendsto_one_div_add_atTop_nhds_zero_nat
  let c : ℕ → ℝ≥0∞ := fun k ↦ (r k : ℝ≥0∞) ^ (n + 1)
  have hc : Tendsto c atTop (𝓝 1) := by
    simpa only [c, Function.comp_apply, ENNReal.coe_one, one_pow] using
      ENNReal.Tendsto.pow (n := n + 1)
        ((ENNReal.continuous_coe.tendsto (1 : ℝ≥0)).comp hrt)
  have hlocal : ∀ k, ∀ x ∈ e.source,
      ∃ V : Set (Qa ℝ (Fin n)), IsOpen V ∧ x ∈ V ∧
        ∀ B : Set (Qa ℝ (Fin n)), MeasurableSet B → B ⊆ V →
          pulled B ≤ c k * ν B ∧ ν B ≤ c k * pulled B := by
    intro k x hx
    obtain ⟨V, hVo, hxV, b54, hbound⟩ :=
      meL g e he hei hx (hr k)
    refine ⟨V, hVo, hxV, ?_⟩
    intro B hB hBV
    have hmap : pulled B = μ (e '' B) :=
      dbT e μ hB (hBV.trans b54)
    rw [hmap]
    exact hbound B hB hBV
  have yI : ∀ k, ∀ x ∈ e.source,
      ∃ V : Set (Qa ℝ (Fin n)), IsOpen V ∧ x ∈ V ∧
        ∀ B : Set (Qa ℝ (Fin n)), MeasurableSet B → B ⊆ V →
          pulled B ≤ c k * ν B := by
    intro k x hx
    obtain ⟨V, hVo, hxV, hbound⟩ := hlocal k x hx
    exact ⟨V, hVo, hxV, fun B hB hBV ↦ (hbound B hB hBV).1⟩
  have ano : ∀ k, ∀ x ∈ e.source,
      ∃ V : Set (Qa ℝ (Fin n)), IsOpen V ∧ x ∈ V ∧
        ∀ B : Set (Qa ℝ (Fin n)), MeasurableSet B → B ⊆ V →
          ν B ≤ c k * pulled B := by
    intro k x hx
    obtain ⟨V, hVo, hxV, hbound⟩ := hlocal k x hx
    exact ⟨V, hVo, hxV, fun B hB hBV ↦ (hbound B hB hBV).2⟩
  have h := ijx c hc yI ano hA bo3
  rwa [dbT e μ hA bo3] at h
theorem cBa (g : RiemannianMetric n M)
    (e : Qw (Qa ℝ (Fin n)) M)
    (he : Qo (𝓡 n) (𝓡 n) 1 e e.source)
    (hei : Qo (𝓡 n) (𝓡 n) 1 e.symm e.target)
    {A : Set (Qa ℝ (Fin n))} (hA : MeasurableSet A)
    (bo3 : A ⊆ e.source) :
    m7 g (e '' A) =
      ∫⁻ y in A, ENNReal.ofReal (asc g e y) := by
  rw [j0y g e he hei hA bo3,
    withDensity_apply _ hA]
end PoincareMT.ahq.Measure
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.ahq
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
set_option backward.isDefEq.respectTransparency false in
theorem yKL
    (N : d9 g) (q : aZ) (x : Qa ℝ (Fin 3))
    (hx : x ∈ (c3x N q).source) (i j : Fin 3) :
    ahq.Measure.axQ g (c3x N q) x
        (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      vh (oP g N.cO)
        (chartAt (Qa ℝ (Fin 2)) q) (wP x) i j := by
  let c := chartAt (Qa ℝ (Fin 2)) q
  let p := wP x
  let L1 : Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ (Qa ℝ (Fin 2)) ℝ).comp
      wP.toContinuousLinearMap
  let L2 : Qa ℝ (Fin 3) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (Qa ℝ (Fin 2)) ℝ).comp
      wP.toContinuousLinearMap
  let F : Qa ℝ (Fin 3) → e8 :=
    fun y => (c.symm (L1 y), L2 y)
  have hx0 : p.1 ∈ c.target ∧ p.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    simpa only [j0w, mem_preimage, mem_prod] using hx
  have hL1 : Qj (𝓡 3) (𝓡 2) L1 x :=
    L1.contDiff.contMDiff.mdifferentiable (n := ∞) (by simp) x
  have hL2 : Qj (𝓡 3) 𝓘(ℝ, ℝ) L2 x :=
    L2.contDiff.contMDiff.mdifferentiable (n := ∞) (by simp) x
  have hcs : Qj (𝓡 2) (𝓡 2) c.symm (L1 x) :=
    (contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hx0.1)).mdifferentiableAt
      (n := ∞) (by simp)
  have hF : Qj (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) F x :=
    (hcs.comp x hL1).prodMk hL2
  have hN : Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (F x) :=
    (N.acz.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hx0.2⟩)).mdifferentiableAt
        (by simp)
  have fO : mfderiv (𝓡 3) (𝓡 2) (fun y => c.symm (L1 y)) x =
      (mfderiv (𝓡 2) (𝓡 2) c.symm p.1).comp L1 := by
    erw [mfderiv_comp x hcs hL1, mfderiv_eq_fderiv, L1.fderiv]
    rfl
  have hDF : mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) F x =
      ((mfderiv (𝓡 2) (𝓡 2) c.symm p.1).comp L1).prod L2 := by
    erw [mfderiv_prodMk (hcs.comp x hL1) hL2, fO, mfderiv_eq_fderiv, L2.fderiv]
  have hD : mfderiv (𝓡 3) (𝓡 3) (c3x N q) x =
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (F x)).comp
        (((mfderiv (𝓡 2) (𝓡 2) c.symm p.1).comp L1).prod L2) := by
    change mfderiv (𝓡 3) (𝓡 3) (N.cO ∘ F) x = _
    rw [mfderiv_comp x hN hF, hDF]
  have h1 (k : Fin 3) : L1 (EuclideanSpace.basisFun (Fin 3) ℝ k) =
      (oK k).1 :=
    congrArg Prod.fst (cTh k)
  have h2 (k : Fin 3) : L2 (EuclideanSpace.basisFun (Fin 3) ℝ k) =
      (oK k).2 :=
    congrArg Prod.snd (cTh k)
  have p7l (k : Fin 3) :
      mfderiv (𝓡 3) (𝓡 3) (c3x N q) x
          (EuclideanSpace.basisFun (Fin 3) ℝ k) =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (F x)
          (mfderiv (𝓡 2) (𝓡 2) c.symm p.1 (oK k).1,
            (oK k).2) := by
    rw [hD]
    change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (F x)
      (mfderiv (𝓡 2) (𝓡 2) c.symm p.1 (L1 (EuclideanSpace.basisFun (Fin 3) ℝ k)),
        L2 (EuclideanSpace.basisFun (Fin 3) ℝ k)) = _
    rw [h1, h2]
  simp only [ahq.Measure.axQ, ContinuousLinearMap.bilinearComp_apply]
  erw [p7l i, p7l j]
  rfl
theorem yKM (N : d9 g)
    (c : Qw aZ (Qa ℝ (Fin 2)))
    (p : n6) (hp : p.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (i j : Fin 3) :
    |N.scale⁻¹ ^ 2 * vh
        (oP g N.cO) c p i j - ab6 0 c p i j| ≤
      N.epsilon * Real.sqrt (ab6 0 c p i i) *
        Real.sqrt (ab6 0 c p j j) := by
  exact yKN N (c.symm p.1, p.2) hp
    (mfderiv (𝓡 2) (𝓡 2) c.symm p.1 (oK i).1,
      (oK i).2)
    (mfderiv (𝓡 2) (𝓡 2) c.symm p.1 (oK j).1,
      (oK j).2)
theorem yKO
    (N : d9 g) (q : aZ) (x : Qa ℝ (Fin 3))
    (hx : x ∈ (c3x N q).source) :
    ahq.Measure.asc g (c3x N q) x =
      N.scale ^ 3 * Real.sqrt (Matrix.det (fun i j : Fin 3 =>
        N.scale⁻¹ ^ 2 * vh
          (oP g N.cO)
          (chartAt (Qa ℝ (Fin 2)) q) (wP x) i j)) := by
  let Q : Matrix (Fin 3) (Fin 3) ℝ := vh
    (oP g N.cO)
    (chartAt (Qa ℝ (Fin 2)) q) (wP x)
  have hQ : (fun i j : Fin 3 => ahq.Measure.axQ g
      (c3x N q) x (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j)) = Q := by
    funext i j
    exact yKL N q x hx i j
  rw [ahq.Measure.asc, hQ]
  change Real.sqrt Q.det = N.scale ^ 3 * Real.sqrt ((N.scale⁻¹ ^ 2) • Q).det
  rw [Matrix.p7a Q (inv_nonneg.mpr N.iO.le)]
  simp only [Fintype.card_fin, inv_pow]
  field_simp [N.iO.ne']
end PoincareMT.ahq
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.aO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
def ajw (D : aO g) (x : Qa ℝ (Fin n)) :
    Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => LinearMap.toContinuousLinearMap {
      toFun := fun v => D.aeZ u v x
      map_add' := fun v w => congrFun (D.g7J u v w) x
      map_smul' := fun c v => congrFun (D.glB c u v) x }
    map_add' := fun u v => by
      apply ContinuousLinearMap.ext
      intro w
      exact congrFun (D.g7K u v w) x
    map_smul' := fun c u => by
      apply ContinuousLinearMap.ext
      intro w
      exact congrFun (D.g7L c u w) x }
theorem e84 (D : aO g)
    (x u v : Qa ℝ (Fin n)) :
    D.ajw x u v = D.aeZ u v x := rfl
theorem glv (D : aO g)
    (x u v : Qa ℝ (Fin n)) :
    D.ajw x u v = ajp g.jd x u v :=
  D.bbL x u v
theorem bEz (D : aO g) :
    Qm ℝ ∞ D.ajw := by
  apply contDiff_clm_apply_iff.mpr
  intro u
  apply contDiff_clm_apply_iff.mpr
  intro v
  exact contDiff_iff_contDiffAt.mpr fun x => D.bZO x u v
private theorem cGB (x a b c : Qa ℝ (Fin n)) :
    fderiv ℝ (fun y => g.inner y a b) x c =
      fderiv ℝ g.jd x c a b := by
  have hG := ((g.afL x).differentiableAt (by simp)).hasFDerivAt
  have h := (hG.clm_apply (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
  have hh := congrArg (fun L => L c) h.fderiv
  simp at hh
  convert! hh using 1
private theorem fFE (x a b c : Qa ℝ (Fin n)) :
    fderiv ℝ g.jd x c a b =
      fderiv ℝ g.jd x c b a := by
  rw [← cGB, ← cGB]
  congr 2
  ext y
  exact g.symm y a b
theorem fC2 (D : aO g)
    (x u v w : Qa ℝ (Fin n)) :
    fderiv ℝ g.jd x u v w =
      g.inner x (D.connection (fun _ => v) x u) w +
        g.inner x v (D.connection (fun _ => w) x u) := by
  have huv := D.bZK x u v w
  have huw := D.bZK x u w v
  rw [cGB, cGB, cGB] at huv huw
  rw [fFE x w v u, fFE x v u w,
    fFE x u w v] at huw
  rw [g.symm x v]
  linarith
end PoincareMT.aO
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
private def s5e (p : M) :
    PartialDiffeomorph (𝓡 n) (𝓡 n) M (Qa ℝ (Fin n)) ∞ :=
  { toPartialEquiv := (chartAt (Qa ℝ (Fin n)) p).toPartialEquiv
    open_source := (chartAt (EuclideanSpace ℝ (Fin n)) p).open_source
    open_target := (chartAt (EuclideanSpace ℝ (Fin n)) p).open_target
    contMDiffOn_toFun := contMDiffOn_chart
    contMDiffOn_invFun := contMDiffOn_chart_symm }
private theorem s5f (p : M)
    [Nonempty (chartAt (Qa ℝ (Fin n)) p).target] :
    let U := (chartAt (Qa ℝ (Fin n)) p).target
    let hU := (chartAt (Qa ℝ (Fin n)) p).open_target
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    Qr (𝓡 n) (𝓡 n) ∞
      (fun y : U => (chartAt (Qa ℝ (Fin n)) p).symm y) := by
  let U := (chartAt (Qa ℝ (Fin n)) p).target
  let hU := (chartAt (Qa ℝ (Fin n)) p).open_target
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  change Qr (𝓡 n) (𝓡 n) ∞
    (fun y : U => (chartAt (Qa ℝ (Fin n)) p).symm y)
  intro y
  exact (Poincare.bHw (𝓡 n) U hU ∞ y).comp
    (𝓡 n) M ((s5e p).symm.isLocalDiffeomorphAt
      (𝓡 n) (𝓡 n) ∞ y.property)
noncomputable def abj (g : RiemannianMetric n M) : aO g := by
  let U (p : M) := (chartAt (Qa ℝ (Fin n)) p).target
  let hU (p : M) : IsOpen (U p) :=
    (chartAt (Qa ℝ (Fin n)) p).open_target
  letI (p : M) : Nonempty (U p) :=
    ⟨⟨chartAt (Qa ℝ (Fin n)) p p,
      (chartAt (Qa ℝ (Fin n)) p).map_source (mem_chart_source _ p)⟩⟩
  letI (p : M) := (hU p).isOpenEmbedding_subtypeVal.singletonChartedSpace
  letI (p : M) := (hU p).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 n) (n := ∞)
  let e (p : M) (y : U p) := (chartAt (Qa ℝ (Fin n)) p).symm y
  have he (p : M) : Qr (𝓡 n) (𝓡 n) ∞ (e p) :=
    s5f p
  exact g.eJE
    (fun p => g.atF (e p) (he p))
    (fun p => jkE (U p) (hU p)
      (g.atF (e p) (he p))) e
    (fun p => (he p).contMDiff)
    (fun p y => ⟨(he p).mfderivToContinuousLinearEquiv (by simp) y, rfl⟩)
    (fun _ _ _ _ => rfl)
    (fun p => ⟨p, ⟨chartAt (Qa ℝ (Fin n)) p p,
      (chartAt (Qa ℝ (Fin n)) p).map_source (mem_chart_source _ p)⟩,
      (chartAt (Qa ℝ (Fin n)) p).left_inv (mem_chart_source _ p)⟩)
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {E : Type*} [Qf E] [Ql ℝ E] [CompleteSpace E]
theorem sYf
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {q₁ w₁ q₂ w₂ : ℝ → E} {t₀ : ℝ}
    (hB : Qp ℝ ∞ B (q₁ t₀)) (hinv : (B (q₁ t₀)).IsInvertible)
    (hq : q₁ t₀ = q₂ t₀) (hw : w₁ t₀ = w₂ t₀)
    (hd₁ : ∀ᶠ t in 𝓝 t₀, Qq q₁ (w₁ t) t ∧
      Qq w₁ (-ajp B (q₁ t) (w₁ t) (w₁ t)) t)
    (hd₂ : ∀ᶠ t in 𝓝 t₀, Qq q₂ (w₂ t) t ∧
      Qq w₂ (-ajp B (q₂ t) (w₂ t) (w₂ t)) t) :
    ∀ᶠ t in 𝓝 t₀, q₁ t = q₂ t ∧ w₁ t = w₂ t := by
  have hV := eog hB hinv (z := (q₁ t₀, w₁ t₀))
  obtain ⟨K, S, hS, zO⟩ :=
    (hV.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
  have dx5 : ∀ᶠ t in 𝓝 t₀, (q₁ t, w₁ t) ∈ S :=
    ((hd₁.self_of_nhds).1.continuousAt.prodMk
      (hd₁.self_of_nhds).2.continuousAt).preimage_mem_nhds hS
  have eJi : ∀ᶠ t in 𝓝 t₀, (q₂ t, w₂ t) ∈ S := by
    apply ((hd₂.self_of_nhds).1.continuousAt.prodMk
      (hd₂.self_of_nhds).2.continuousAt).preimage_mem_nhds
    simpa only [hq, hw] using hS
  have heq := ODE_solution_unique_of_eventually
    (v := fun _ : ℝ => aMY B) (s := fun _ : ℝ => S)
    (K := K) (t₀ := t₀) (Eventually.of_forall (fun _ => zO))
    (hd₁.and dx5 |>.mono fun t ht => ⟨ht.1.1.prodMk ht.1.2, ht.2⟩)
    (hd₂.and eJi |>.mono fun t ht => ⟨ht.1.1.prodMk ht.1.2, ht.2⟩)
    (show (q₁ t₀, w₁ t₀) = (q₂ t₀, w₂ t₀) by rw [hq, hw])
  exact heq.mono fun t ht => ⟨congrArg Prod.fst ht, congrArg Prod.snd ht⟩
end PoincareMT
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem og.nYy
    {g : RiemannianMetric n M} {γ η : ℝ → M} {s : Set ℝ}
    (hγ : g.og γ s) (hη : g.og η s)
    (hs : IsOpen s) (p : M)
    (faX : MapsTo γ s (extChartAt (𝓡 n) p).source)
    (fE6 : MapsTo η s (extChartAt (𝓡 n) p).source)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (hpos : γ t₀ = η t₀)
    (abx : deriv (fun t => extChartAt (𝓡 n) p (γ t)) t₀ =
      deriv (fun t => extChartAt (𝓡 n) p (η t)) t₀) :
    γ =ᶠ[𝓝 t₀] η := by
  let c := extChartAt (𝓡 n) p
  let B := g.c7 c.symm
  let q₁ := fun t : ℝ => c (γ t)
  let q₂ := fun t : ℝ => c (η t)
  have hqmem : q₁ t₀ ∈ c.target := c.map_source (faX ht₀)
  have hB : Qp ℝ ∞ B (q₁ t₀) :=
    (g.apf p (q₁ t₀) hqmem).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds hqmem)
  have hinv : (B (q₁ t₀)).IsInvertible := g.aDh p hqmem
  have hd₁ := Filter.Eventually.mono (hs.mem_nhds ht₀) (fun t ht =>
    hγ.c73 hs p faX t ht)
  have hd₂ := Filter.Eventually.mono (hs.mem_nhds ht₀) (fun t ht =>
    hη.c73 hs p fE6 t ht)
  have heq := sYf hB hinv
    (congrArg c hpos) abx hd₁ hd₂
  filter_upwards [heq, hs.mem_nhds ht₀] with t ht hts
  exact c.injOn (faX hts) (fE6 hts) ht.1
theorem og.eJj
    {g : RiemannianMetric n M} {γ : ℝ → M} {s : Set ℝ}
    (hγ : g.og γ s) {t : ℝ} (ht : t ∈ s) :
    ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ g.og γ U := by
  obtain ⟨p, q, w, hlocal⟩ := hγ t ht
  obtain ⟨U, hUsub, hUopen, htU⟩ :=
    mem_nhds_iff.mp (eventually_eventually_nhds.mpr hlocal)
  exact ⟨U, hUopen, htU, fun u hu => ⟨p, q, w, hUsub hu⟩⟩
theorem og.contMDiffAt
    {g : RiemannianMetric n M} {γ : ℝ → M} {s : Set ℝ}
    (hγ : g.og γ s) {t : ℝ} (ht : t ∈ s) :
    Qt (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ t := by
  obtain ⟨U, hUopen, htU, hU⟩ := hγ.eJj ht
  exact hU.contMDiffOn.contMDiffAt (hUopen.mem_nhds htU)
theorem og.kOp
    {g : RiemannianMetric n M} {γ η : ℝ → M} {s : Set ℝ}
    (hγ : g.og γ s) (hη : g.og η s)
    {t : ℝ} (ht : t ∈ s) (p : M)
    (hγp : γ t ∈ (extChartAt (𝓡 n) p).source)
    (hηp : η t ∈ (extChartAt (𝓡 n) p).source) :
    ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧
      g.og γ U ∧ g.og η U ∧
      MapsTo γ U (extChartAt (𝓡 n) p).source ∧
      MapsTo η U (extChartAt (𝓡 n) p).source := by
  obtain ⟨Uγ, sYg, htγ, hUγ⟩ := hγ.eJj ht
  obtain ⟨Uη, sYh, htη, hUη⟩ := hη.eJj ht
  have jjy : ∀ᶠ u in 𝓝 t, γ u ∈ (extChartAt (𝓡 n) p).source :=
    (hγ.contMDiffAt ht).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓡 n) p).mem_nhds hγp)
  have sYj : ∀ᶠ u in 𝓝 t, η u ∈ (extChartAt (𝓡 n) p).source :=
    (hη.contMDiffAt ht).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓡 n) p).mem_nhds hηp)
  obtain ⟨U, hUsub, hUopen, htU⟩ := mem_nhds_iff.mp
    ((jjy.and sYj).and (inter_mem (sYg.mem_nhds htγ) (sYh.mem_nhds htη)))
  exact ⟨U, hUopen, htU, fun u hu => hUγ u (hUsub hu).2.1,
    fun u hu => hUη u (hUsub hu).2.2,
    fun u hu => (hUsub hu).1.1, fun u hu => (hUsub hu).1.2⟩
theorem og.dNj
    {g : RiemannianMetric n M} {γ η : ℝ → M} {s : Set ℝ}
    (hγ : g.og γ s) (hη : g.og η s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (p : M)
    (hp : γ t₀ ∈ (extChartAt (𝓡 n) p).source) (hpos : γ t₀ = η t₀)
    (abx : deriv (fun t => extChartAt (𝓡 n) p (γ t)) t₀ =
      deriv (fun t => extChartAt (𝓡 n) p (η t)) t₀) :
    γ =ᶠ[𝓝 t₀] η := by
  obtain ⟨U, hUopen, htU, hγU, hηU, faX, fE6⟩ :=
    hγ.kOp hη ht₀ p hp (hpos ▸ hp)
  exact hγU.nYy hηU hUopen p faX fE6 htU hpos abx
theorem og.nYz [T2Space M]
    {g : RiemannianMetric n M} {γ η : ℝ → M} {s : Set ℝ}
    (hγ : g.og γ s) (hη : g.og η s)
    (hs : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (heq : γ =ᶠ[𝓝 t₀] η) :
    ∀ t ∈ s, γ =ᶠ[𝓝 t] η := by
  let G : Set ℝ := {t | γ =ᶠ[𝓝 t] η}
  have faY : IsOpen G := isOpen_setOfPred_eventually_nhds
  have b4Q : closure G ∩ s ⊆ G := by
    intro t ht
    have hfreq : ∃ᶠ u in 𝓝 t, u ∈ G := mem_closure_iff_frequently.mp ht.1
    have hpos : γ t = η t := tendsto_nhds_unique_of_frequently_eq
      (hγ.contMDiffAt ht.2).continuousAt (hη.contMDiffAt ht.2).continuousAt
      (hfreq.mono fun u hu => hu.self_of_nhds)
    let p := γ t
    have hγp : γ t ∈ (extChartAt (𝓡 n) p).source := mem_extChartAt_source p
    obtain ⟨U, hUopen, htU, hγU, hηU, faX, fE6⟩ :=
      hγ.kOp hη ht.2 p hγp (hpos ▸ hγp)
    have hγd := (hγU.c73 hUopen p faX t htU).2.continuousAt
    have hηd := (hηU.c73 hUopen p fE6 t htU).2.continuousAt
    have abx : deriv (fun u => extChartAt (𝓡 n) p (γ u)) t =
        deriv (fun u => extChartAt (𝓡 n) p (η u)) t := by
      apply tendsto_nhds_unique_of_frequently_eq hγd hηd
      exact hfreq.mono fun u hu =>
        (hu.fun_comp (extChartAt (𝓡 n) p)).deriv_eq
    exact hγU.nYy hηU hUopen p faX fE6 htU hpos abx
  exact hs.subset_of_closure_inter_subset faY ⟨t₀, ht₀, heq⟩ b4Q
theorem og.eok [T2Space M]
    {g : RiemannianMetric n M} {γ η : ℝ → M} {s : Set ℝ}
    (hγ : g.og γ s) (hη : g.og η s)
    (hs : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (heq : γ =ᶠ[𝓝 t₀] η) : EqOn γ η s :=
  fun t ht => (hγ.nYz hη hs ht₀ heq t ht).self_of_nhds
theorem og.sYk [T2Space M]
    {g : RiemannianMetric n M} {γ η : ℝ → M} {s : Set ℝ}
    (hγ : g.og γ s) (hη : g.og η s)
    (_hsopen : IsOpen s) (hs : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (heq : γ =ᶠ[𝓝 t₀] η) : EqOn γ η s :=
  hγ.eok hη hs ht₀ heq
theorem og.b4f [T2Space M]
    {g : RiemannianMetric n M} {γ η : ℝ → M} {s : Set ℝ}
    (hγ : g.og γ s) (hη : g.og η s)
    (hs : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s) (p : M)
    (hp : γ t₀ ∈ (extChartAt (𝓡 n) p).source) (hpos : γ t₀ = η t₀)
    (abx : deriv (fun t => extChartAt (𝓡 n) p (γ t)) t₀ =
      deriv (fun t => extChartAt (𝓡 n) p (η t)) t₀) :
    ∀ t ∈ s, γ =ᶠ[𝓝 t] η :=
  hγ.nYz hη hs ht₀
    (hγ.dNj hη ht₀ p hp hpos abx)
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter Bundle
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem s2s (D : aO g)
    {V Z : (x : M) → Qb (𝓡 n) x}
    (hV : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% V))
    (hZ : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z)) :
    Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => ∑ i,
      g.inner x (D.connection V x (g.orthonormalBasis x i))
        (D.connection Z x (g.orthonormalBasis x i))) := by
  let T : r6 n M 2 := fun x v =>
    g.inner x (D.connection V x (v 0)) (D.connection Z x (v 1))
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
      have hcV := D.smooth.contMDiff.contMDiff
        (show ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
          (∞ + 1) (T% V) Set.univ from by simpa using hV.contMDiffOn)
      have hcZ := D.smooth.contMDiff.contMDiff
        (show ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
          (∞ + 1) (T% Z) Set.univ from by simpa using hZ.contMDiffOn)
      have hVX := (contMDiffOn_univ.mp hcV).contMDiffOn.clm_bundle_apply (hX 0)
      have hZX := (contMDiffOn_univ.mp hcZ).contMDiffOn.clm_bundle_apply (hX 1)
      have hi := (g.contMDiff.contMDiffOn.clm_bundle_apply hVX).clm_bundle_apply hZX
      intro x hx
      exact (Bundle.contMDiffAt_totalSpace.mp
        ((hi x hx).contMDiffAt (hU.mem_nhds hx))).2.contMDiffWithinAt
  have htrace := hT.ak7 (g := g) (k := 0)
  have h := htrace.2 Set.univ isOpen_univ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  simpa only [contMDiffOn_univ, RiemannianMetric.ak7, T,
    Fin.cons_zero, Fin.cons_one] using h
theorem n0u (D : aO g)
    {Z : (x : M) → Qb (𝓡 n) x} {x : M}
    (hZ : Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Z) x) (hx : x ∉ tsupport Z) : D.connection Z x = 0 := by
  have h := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hZ
    (mdifferentiableAt_zeroSection ..) (by simp)
    (notMem_tsupport_iff_eventuallyEq.mp hx)
  exact h.trans (D.connection.isCovariantDerivativeOnUniv.zero (x := x))
theorem s2t [R1Space M] (D : aO g)
    (V : (x : M) → Qb (𝓡 n) x)
    {Z : (x : M) → Qb (𝓡 n) x}
    (hZ : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z))
    (hc : Qk Z) :
    Qk (fun x => ∑ i,
      g.inner x (D.connection V x (g.orthonormalBasis x i))
        (D.connection Z x (g.orthonormalBasis x i))) := by
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro x hx
  by_contra hx'
  exact hx (by simp [D.n0u
    ((hZ x).mdifferentiableAt (by simp)) hx'])
variable [Qi M] [Qs M] [T3Space M]
theorem goz (D : aO g)
    {V Z : (x : M) → Qb (𝓡 n) x}
    (hV : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% V))
    (hZ : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z))
    (hc : Qk Z) :
    Integrable (fun x => ∑ i,
      g.inner x (D.connection V x (g.orthonormalBasis x i))
        (D.connection Z x (g.orthonormalBasis x i))) g.e6 :=
  (D.s2s hV hZ).continuous.integrable_of_hasCompactSupport
    (D.s2t V hZ hc)
end PoincareMT.aO
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
namespace RiemannianMetric
def aHk (g : RiemannianMetric n M)
    (S T : r6 n M 2) (x : M) : ℝ :=
  ∑ i, ∑ j, S x ![g.orthonormalBasis x i, g.orthonormalBasis x j] *
    T x ![g.orthonormalBasis x i, g.orthonormalBasis x j]
def b9q (g : RiemannianMetric n M)
    (F : r6 n M 3) (Z : r6 n M 2) :
    r6 n M 1 :=
  fun x v => ∑ i, ∑ j,
    F x ![v 0, g.orthonormalBasis x i, g.orthonormalBasis x j] *
      Z x ![g.orthonormalBasis x i, g.orthonormalBasis x j]
def aZr (g : RiemannianMetric n M)
    (F G : r6 n M 3) (x : M) : ℝ :=
  ∑ a, ∑ i, ∑ j,
    F x ![g.orthonormalBasis x a, g.orthonormalBasis x i, g.orthonormalBasis x j] *
      G x ![g.orthonormalBasis x a, g.orthonormalBasis x i, g.orthonormalBasis x j]
theorem hk7
    (g : RiemannianMetric n M) (T : r6 n M 2) (x : M) :
    0 ≤ g.aHk T T x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
theorem n1p
    (g : RiemannianMetric n M) (T : r6 n M 2) (x : M) :
    g.aHk T T x = g.acp T x ^ 2 := by
  classical
  rw [acp, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  let I := Fin (Module.finrank ℝ (Qb (𝓡 n) x))
  have h := Fintype.sum_equiv (finTwoArrowEquiv I)
    (fun a => (T x (fun k => g.orthonormalBasis x (a k))) ^ 2)
    (fun p => (T x ![g.orthonormalBasis x p.1, g.orthonormalBasis x p.2]) ^ 2)
    (fun a => by
      congr 2
      ext k
      fin_cases k <;> rfl)
  rw [h, Fintype.sum_prod_type]
  simp only [aHk, pow_two]
  rfl
end RiemannianMetric
private def fFA : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective ![0, 2, 1, 3] (by decide)
private def hl7 : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective ![4, 0, 2, 1, 3] (by decide)
private theorem n1N
    (S T : r6 n M 2) :
    (fun x (_ : Fin 0 → Qb (𝓡 n) x) => g.aHk S T x) =
      g.ak7 (g.ak7 (fun x v =>
        tensorProduct S T x (v ∘ fFA))) := by
  funext x v
  dsimp only [RiemannianMetric.ak7, RiemannianMetric.aHk]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [tensorProduct]
  congr 1
  · congr 1
    ext k
    fin_cases k <;> rfl
  · congr 1
    ext k
    fin_cases k <;> rfl
private theorem n1O
    (F : r6 n M 3) (Z : r6 n M 2) :
    g.b9q F Z =
      g.ak7 (g.ak7 (fun x v =>
        tensorProduct F Z x (v ∘ hl7))) := by
  funext x v
  dsimp only [RiemannianMetric.ak7, RiemannianMetric.b9q]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [tensorProduct]
  congr 1
  · congr 1
    ext k
    fin_cases k <;> rfl
  · congr 1
    ext k
    fin_cases k <;> rfl
namespace aO
theorem eJy (_D : aO g)
    {S T : r6 n M 2}
    (hS : vX S) (hT : vX T) :
    Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (g.aHk S T) := by
  have hP := (bHX hS hT).perm fFA
  have htrace := (hP.ak7 (g := g)).ak7 (g := g)
  rw [← n1N S T] at htrace
  exact contMDiffOn_univ.mp
    (htrace.2 Set.univ isOpen_univ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i))
theorem n1J (_D : aO g)
    {F : r6 n M 3} {Z : r6 n M 2}
    (hF : vX F) (hZ : vX Z) :
    vX (g.b9q F Z) := by
  rw [n1O F Z]
  exact (((bHX hF hZ).perm
    hl7).ak7 (g := g)).ak7
theorem n1G (D : aO g)
    {S T : r6 n M 2}
    (hS : vX S) (hT : vX T)
    (x : M) (u : Qb (𝓡 n) x) :
    mvfderiv (𝓡 n) (g.aHk S T) x u =
      g.b9q (D.j7 S) T x ![u] +
      g.b9q (D.j7 T) S x ![u] := by
  have hP := (bHX hS hT).perm fFA
  have h := D.jkB hP x u ![]
  rw [← n1N S T] at h
  have hscalar : D.j7
      (fun y (_ : Fin 0 → Qb (𝓡 n) y) => g.aHk S T y)
        x (Fin.cons u ![]) = mvfderiv (𝓡 n) (g.aHk S T) x u := by
    simp only [j7, Fin.cons_zero, Fin.sum_univ_zero, sub_zero]
  rw [hscalar] at h
  rw [h]
  have hterm (i j) :
      D.j7
        (fun y v => tensorProduct S T y (v ∘ fFA)) x
          ![u, g.orthonormalBasis x i, g.orthonormalBasis x i,
            g.orthonormalBasis x j, g.orthonormalBasis x j] =
        D.j7 S x
            ![u, g.orthonormalBasis x i, g.orthonormalBasis x j] *
          T x ![g.orthonormalBasis x i, g.orthonormalBasis x j] +
        S x ![g.orthonormalBasis x i, g.orthonormalBasis x j] *
          D.j7 T x
            ![u, g.orthonormalBasis x i, g.orthonormalBasis x j] := by
    rw [D.bpY]
    have hv :
        Fin.cons u (fun k : Fin 4 =>
          ![u, g.orthonormalBasis x i, g.orthonormalBasis x i,
            g.orthonormalBasis x j, g.orthonormalBasis x j]
            (fFA k).succ) =
          ![u, g.orthonormalBasis x i, g.orthonormalBasis x j,
            g.orthonormalBasis x i, g.orthonormalBasis x j] := by
      ext k
      fin_cases k <;> rfl
    change D.j7 (tensorProduct S T) x
      (Fin.cons u (fun k : Fin 4 =>
        ![u, g.orthonormalBasis x i, g.orthonormalBasis x i,
          g.orthonormalBasis x j, g.orthonormalBasis x j]
          (fFA k).succ)) = _
    rw [hv]
    change D.j7 (tensorProduct S T) x
      (Fin.cons u ![g.orthonormalBasis x i, g.orthonormalBasis x j,
        g.orthonormalBasis x i, g.orthonormalBasis x j]) = _
    rw [D.cO7 hS hT]
    congr 1
    · congr 1
      · congr 1
        ext k
        fin_cases k <;> rfl
      · congr 1
        ext k
        fin_cases k <;> rfl
    · congr 1
      · congr 1
        ext k
        fin_cases k <;> rfl
      · congr 1
        ext k
        fin_cases k <;> rfl
  change (∑ i, ∑ j, D.j7
    (fun y v => tensorProduct S T y (v ∘ fFA)) x
      ![u, g.orthonormalBasis x i, g.orthonormalBasis x i,
        g.orthonormalBasis x j, g.orthonormalBasis x j]) = _
  simp_rw [hterm, Finset.sum_add_distrib]
  simp only [RiemannianMetric.b9q, Matrix.cons_val_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _
theorem s40 (D : aO g)
    {F : r6 n M 3} {Z : r6 n M 2}
    (hF : vX F) (hZ : vX Z)
    (x : M) (u v : Qb (𝓡 n) x) :
    D.j7 (g.b9q F Z) x ![u, v] =
      ∑ i, ∑ j,
        (D.j7 F x
            ![u, v, g.orthonormalBasis x i, g.orthonormalBasis x j] *
          Z x ![g.orthonormalBasis x i, g.orthonormalBasis x j] +
        F x ![v, g.orthonormalBasis x i, g.orthonormalBasis x j] *
          D.j7 Z x
            ![u, g.orthonormalBasis x i, g.orthonormalBasis x j]) := by
  have hP := (bHX hF hZ).perm hl7
  have h := D.jkB hP x u ![v]
  rw [← n1O F Z] at h
  simp only [Matrix.Fin.cons_vecCons] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [D.bpY]
  have hv :
      Fin.cons u (fun k : Fin 5 =>
        ![u, g.orthonormalBasis x i, g.orthonormalBasis x i,
          g.orthonormalBasis x j, g.orthonormalBasis x j, v]
          (hl7 k).succ) =
        ![u, v, g.orthonormalBasis x i, g.orthonormalBasis x j,
          g.orthonormalBasis x i, g.orthonormalBasis x j] := by
    ext k
    fin_cases k <;> rfl
  change D.j7 (tensorProduct F Z) x
    (Fin.cons u (fun k : Fin 5 =>
      ![u, g.orthonormalBasis x i, g.orthonormalBasis x i,
        g.orthonormalBasis x j, g.orthonormalBasis x j, v]
        (hl7 k).succ)) = _
  rw [hv]
  change D.j7 (tensorProduct F Z) x
    (Fin.cons u ![v, g.orthonormalBasis x i, g.orthonormalBasis x j,
      g.orthonormalBasis x i, g.orthonormalBasis x j]) = _
  rw [D.cO7 hF hZ]
  congr 1
  · congr 1
    · congr 1
      ext k
      fin_cases k <;> rfl
    · congr 1
      ext k
      fin_cases k <;> rfl
  · congr 1
    · congr 1
      ext k
      fin_cases k <;> rfl
    · congr 1
      ext k
      fin_cases k <;> rfl
theorem n1K (D : aO g)
    {F : r6 n M 3} {Z : r6 n M 2}
    (hF : vX F) (hZ : vX Z) (x : M) :
    g.ak7 (D.j7 (g.b9q F Z)) x ![] =
      g.aHk (g.ak7 (D.j7 F)) Z x +
        g.aZr F (D.j7 Z) x := by
  change (∑ i, D.j7 (g.b9q F Z) x
    ![g.orthonormalBasis x i, g.orthonormalBasis x i]) = _
  simp_rw [D.s40 hF hZ,
    Finset.sum_add_distrib]
  dsimp only [RiemannianMetric.aZr]
  congr 1
  dsimp only [RiemannianMetric.aHk, RiemannianMetric.ak7]
  simp only [Finset.sum_mul, Matrix.Fin.cons_vecCons]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
end aO
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT
private theorem sCQ
    {E : Type*} [Qf E] [Ja ℝ E]
    {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
    (A : MultilinearMap ℝ (fun _ : σ => E) ℝ)
    (b : OrthonormalBasis ι ℝ E) (v : σ → E) :
    |A v| ≤ Real.sqrt (∑ i : σ → ι, (A (fun r => b (i r))) ^ 2) *
      ∏ r, ‖v r‖ := by
  classical
  have hcoeff : (∑ i : σ → ι, (∏ r, b.toBasis.repr (v r) (i r)) ^ 2) =
      (∏ r, ‖v r‖) ^ 2 := by
    simp_rw [← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun r i => (b.toBasis.repr (v r) i) ^ 2)]
    apply Finset.prod_congr rfl
    intro r _
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    exact b.sum_sq_inner_right (v r)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : σ → ι => ∏ r, b.toBasis.repr (v r) (i r))
    (fun i : σ → ι => A (fun r => b (i r)))
  have hexp := glF A b.toBasis v
  simp only [OrthonormalBasis.coe_toBasis] at hexp
  rw [← hexp, hcoeff] at hcs
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  nlinarith only [hcs]
private lemma e9g {κ : Type*} [Fintype κ] {k : ℕ}
    (f : (Fin (k + 1) → κ) → ℝ) :
    (∑ a : Fin (k + 1) → κ, f a) =
      ∑ i : κ, ∑ a : Fin k → κ, f (Fin.cons i a) := by
  classical
  simpa only [Fintype.sum_prod_type] using
    (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => κ))
      (fun p => f (Fin.cons p.1 p.2)) f (fun _ => rfl)).symm
namespace aO
section Manifold
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem kIY
    (D : aO g) (x : M)
    (A : MultilinearMap ℝ (fun _ : Fin 4 => Qb (𝓡 n) x) ℝ)
    (hA : ∀ v, D.jW x (v 0) (v 1) (v 2) (v 3) = A v)
    (u v w z : Qb (𝓡 n) x) :
    |D.jW x u v w z| ≤ D.iQ x *
      g.cV x u * g.cV x v * g.cV x w *
        g.cV x z := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have hnorm (q : Qb (𝓡 n) x) : g.cV x q = ‖q‖ := by
    change Real.sqrt (inner ℝ q q) = ‖q‖
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg q)]
  have hN : D.iQ x =
      Real.sqrt (∑ i : Fin 4 → Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
        (A (fun r => b (i r))) ^ 2) := by
    simp_rw [← hA]
    dsimp only [iQ]
    apply congrArg Real.sqrt
    simp_rw [e9g]
    simp only [Fintype.sum_unique]
    rfl
  have h := sCQ A b ![u, v, w, z]
  rw [← hN] at h
  simpa [← hA, hnorm, Fin.prod_univ_succ, mul_assoc] using h
end Manifold
section Euclidean
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem jf7
    (D : aO g) (x u v w z : Qa ℝ (Fin n)) :
    |D.jW x u v w z| ≤ D.iQ x *
      g.cV x u * g.cV x v * g.cV x w *
        g.cV x z := by
  obtain ⟨A, hA⟩ := D.bRY x
  exact kIY D x A hA u v w z
theorem g7Q
    (D : aO g) (x u v w : Qa ℝ (Fin n)) :
    g.cV x (D.curvature x u v w) ≤ D.iQ x *
      g.cV x u * g.cV x v * g.cV x w := by
  let : Bundle.RiemannianBundle
      (Qb (𝓡 n) : Qa ℝ (Fin n) → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let R : Qb (𝓡 n) x := D.curvature x u v w
  have hnorm (q : Qb (𝓡 n) x) : g.cV x q = ‖q‖ := by
    change Real.sqrt (inner ℝ q q) = ‖q‖
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg q)]
  have h := D.jf7 x u v R w
  have hself : |D.jW x u v R w| = ‖R‖ ^ 2 := by
    change |inner ℝ R R| = ‖R‖ ^ 2
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]
  rw [hself, hnorm R] at h
  rw [hnorm]
  change ‖R‖ ≤ _
  by_cases hR : ‖R‖ = 0
  · rw [hR]
    unfold RiemannianMetric.cV iQ
    positivity
  · have hpos : 0 < ‖R‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hR)
    apply (mul_le_mul_iff_right₀ hpos).mp
    nlinarith only [h]
end Euclidean
end aO
namespace RiemannianMetric
variable {n : ℕ} (g : RiemannianMetric n (Qa ℝ (Fin n)))
noncomputable def sCR (p : Qa ℝ (Fin n))
    (A : Qa ℝ (Fin n) →ₗ[ℝ] Qa ℝ (Fin n)) :
    letI : Bundle.RiemannianBundle
        (Qb (𝓡 n) : Qa ℝ (Fin n) → Type _) :=
      ⟨g.toRiemannianMetric⟩
    Qb (𝓡 n) p →L[ℝ] Qb (𝓡 n) p := by
  letI : Bundle.RiemannianBundle
      (Qb (𝓡 n) : Qa ℝ (Fin n) → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (Qb (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : Qa ℝ (Fin n) → Type _) p
  let L : Qb (𝓡 n) p →ₗ[ℝ] Qb (𝓡 n) p := A
  exact L.toContinuousLinearMap
@[simp] theorem aeW8 (p : EuclideanSpace ℝ (Fin n))
    (A : Qa ℝ (Fin n) →ₗ[ℝ] Qa ℝ (Fin n))
    (u : Qa ℝ (Fin n)) : g.sCR p A u = A u := rfl
end RiemannianMetric
namespace aO
end aO
end PoincareMT
end
section
set_option maxSynthPendingDepth 12
open scoped Manifold ContDiff Bundle Topology
open Filter Bundle VectorField
namespace PoincareMT.aO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
private noncomputable def em7 (D : aO g)
    (x : Qa ℝ (Fin n)) :
    Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => LinearMap.toContinuousLinearMap {
      toFun := fun v => D.aeZ u v x
      map_add' := fun v w => congrFun (D.g7J u v w) x
      map_smul' := fun c v => congrFun (D.glB c u v) x }
    map_add' := fun u v => by
      apply ContinuousLinearMap.ext
      intro w
      exact congrFun (D.g7K u v w) x
    map_smul' := fun c u => by
      apply ContinuousLinearMap.ext
      intro w
      exact congrFun (D.g7L c u w) x }
private theorem sCc (D : aO g)
    (x u v : Qa ℝ (Fin n)) :
    D.em7 x u v = D.aeZ u v x := rfl
private theorem kIF (D : aO g) :
    Qm ℝ ∞ D.em7 := by
  apply contDiff_clm_apply_iff.mpr
  intro u
  apply contDiff_clm_apply_iff.mpr
  intro v
  exact contDiff_iff_contDiffAt.mpr fun x => D.bZO x u v
private theorem nPX (D : aO g)
    {Y Z : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    {x : Qa ℝ (Fin n)} (hZ : Qp ℝ ∞ Z x) :
    (fun y => D.connection Z y (Y y)) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ Z y (Y y) + D.em7 y (Y y) (Z y)) := by
  filter_upwards [(hZ.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with y hy
  exact D.buP (hy.differentiableAt (by simp)) (Y y)
private theorem nPY (D : aO g)
    {Y Z : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    {x : Qa ℝ (Fin n)}
    (hY : Qp ℝ ∞ Y x) (hZ : Qp ℝ ∞ Z x) :
    Qy ℝ (fun y => D.connection Z y (Y y)) x := by
  have hdZ : ContDiffAt ℝ ∞ (fderiv ℝ Z) x := hZ.fderiv_right (by simp)
  have h := (hdZ.clm_apply hY).add
    ((D.kIF.contDiffAt.clm_apply hY).clm_apply hZ)
  exact (h.differentiableAt (by simp)).congr_of_eventuallyEq
    (D.nPX hZ)
private theorem nPZ (D : aO g)
    {Y Z : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    {x : Qa ℝ (Fin n)}
    (hY : Qp ℝ ∞ Y x) (hZ : Qp ℝ ∞ Z x)
    (v : Qa ℝ (Fin n)) :
    fderiv ℝ (fun y => D.connection Z y (Y y)) x v =
      fderiv ℝ Z x (fderiv ℝ Y x v) +
        fderiv ℝ (fderiv ℝ Z) x v (Y x) +
      (D.em7 x (Y x) (fderiv ℝ Z x v) +
        D.em7 x (fderiv ℝ Y x v) (Z x) +
        fderiv ℝ D.em7 x v (Y x) (Z x)) := by
  have hY' := hY.differentiableAt (by simp)
  have hZ' := hZ.differentiableAt (by simp)
  have hdZ : Qy ℝ (fderiv ℝ Z) x :=
    (hZ.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  have hG : Qy ℝ D.em7 x :=
    D.kIF.differentiable (by simp) x
  rw [(D.nPX hZ).fderiv_eq,
    fderiv_fun_add (hdZ.clm_apply hY') ((hG.clm_apply hY').clm_apply hZ'),
    fderiv_clm_apply hdZ hY',
    fderiv_clm_apply (hG.clm_apply hY') hZ', fderiv_clm_apply hG hY']
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  abel
private theorem nP0 (D : aO g)
    (x u v w : Qa ℝ (Fin n)) :
    fderiv ℝ (D.aeZ u v) x w =
      fderiv ℝ D.em7 x w u v := by
  change fderiv ℝ (fun y => D.em7 y u v) x w = _
  have hG : Qy ℝ D.em7 x :=
    D.kIF.differentiable (by simp) x
  rw [fderiv_clm_apply (hG.clm_apply (differentiableAt_const u)) (differentiableAt_const v),
    fderiv_clm_apply hG (differentiableAt_const u)]
  simp
set_option backward.isDefEq.respectTransparency false in
theorem kIG (D : aO g)
    {X Y Z : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    {x : Qa ℝ (Fin n)}
    (hX : Qp ℝ ∞ X x) (hY : Qp ℝ ∞ Y x)
    (hZ : Qp ℝ ∞ Z x) :
    D.abO X Y Z x = D.curvature x (X x) (Y x) (Z x) := by
  have hZ' := hZ.differentiableAt (by simp)
  have hb : mlieBracket (𝓡 n) X Y x =
      fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x) := by
    simp only [mlieBracket, mlieBracketWithin_eq_lieBracketWithin,
      lieBracketWithin, fderivWithin_univ]
  have hs := (hZ.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)).eq (X x) (Y x)
  rw [bZJ]
  unfold abO
  rw [hb,
    D.buP (D.nPY hY hZ),
    D.buP (D.nPY hX hZ),
    D.buP hZ',
    D.nPZ hY hZ, D.nPZ hX hZ,
    D.buP hZ', D.buP hZ',
    D.nP0, D.nP0]
  simp only [← sCc, map_add, map_sub, sub_apply]
  rw [hs]
  module
theorem sCd (D : aO g)
    {X Y Z : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    {x : Qa ℝ (Fin n)}
    (hX : Qt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun y => TotalSpace.mk' (Qa ℝ (Fin n)) y
        (E := Qb (𝓡 n)) (X y)) x)
    (hY : Qt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun y => TotalSpace.mk' (Qa ℝ (Fin n)) y
        (E := Qb (𝓡 n)) (Y y)) x)
    (hZ : Qt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun y => TotalSpace.mk' (Qa ℝ (Fin n)) y
        (E := Qb (𝓡 n)) (Z y)) x) :
    D.abO X Y Z x = D.curvature x (X x) (Y x) (Z x) := by
  apply D.kIG
  · have h := (Bundle.contMDiffAt_totalSpace.mp hX).2
    exact contMDiffAt_iff_contDiffAt.mp (by simpa using h)
  · have h := (Bundle.contMDiffAt_totalSpace.mp hY).2
    exact contMDiffAt_iff_contDiffAt.mp (by simpa using h)
  · have h := (Bundle.contMDiffAt_totalSpace.mp hZ).2
    exact contMDiffAt_iff_contDiffAt.mp (by simpa using h)
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.aO
universe u
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem g72 (D : aO g)
    {f : M → ℝ} (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {S : Set M} (hS : Qn S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ S, ∀ v : Qb (𝓡 n) x,
      |D.k8 f x v v| ≤ B * g.inner x v v := by
  let H : M → ℝ := fun x => Real.sqrt (∑ i, ∑ j, (D.k8 f x
    (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2)
  have hH : Qh H := Real.continuous_sqrt.comp (D.g8z hf).continuous
  obtain ⟨B, hB⟩ := hS.bddAbove_image hH.continuousOn
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro x hx v
  apply (D.nSw (hf x) v).trans
  have hHx : H x ≤ max 0 B := (hB ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  apply mul_le_mul_of_nonneg_right hHx
  by_cases hv : v = 0
  · simp [hv]
  · exact (g.pos x v hv).le
theorem n9i (D : aO g)
    {f : M → ℝ} (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hc : Qk f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x (v : Qb (𝓡 n) x),
      |D.k8 f x v v| ≤ B * g.inner x v v := by
  obtain ⟨B, hB, hbound⟩ := D.g72 hf hc
  refine ⟨B, hB, ?_⟩
  intro x v
  by_cases hx : x ∈ tsupport f
  · exact hbound x hx v
  · have heq := notMem_tsupport_iff_eventuallyEq.mp hx
    rw [D.dMH heq]
    have hzero : D.k8 (fun _ : M => (0 : ℝ)) x v v = 0 := by
      simp only [k8, axg, mvfderiv_const, zero_apply, sub_self]
    change |D.k8 (fun _ : M => (0 : ℝ)) x v v| ≤ B * g.inner x v v
    rw [hzero, abs_zero]
    apply mul_nonneg hB
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos x v hv).le
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem e9r (g : RiemannianMetric n M) (p : M) (s : Set ℝ) :
    g.og (fun _ : ℝ => p) s := by
  intro t _
  refine ⟨p, fun _ => extChartAt (𝓡 n) p p, fun _ => 0,
    Eventually.of_forall (fun u => ?_)⟩
  refine ⟨((extChartAt (𝓡 n) p).left_inv (mem_extChartAt_source p)).symm,
    mem_extChartAt_target p, hasDerivAt_const u _, ?_⟩
  have hz : ajp
      (g.c7 (extChartAt (𝓡 n) p).symm)
      (extChartAt (𝓡 n) p p) 0 0 = 0 := by
    unfold ajp asL
    simp only [map_zero, zero_add, zero_sub, smul_zero, neg_zero]
  rw [hz, neg_zero]
  exact hasDerivAt_const u (0 : Qa ℝ (Fin n))
theorem cPA
    (g : RiemannianMetric n M) {γ : ℝ → M} {a b C : ℝ}
    (hC : ∀ t ∈ Icc a b,
      g.cV (γ t) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1) = C) :
    g.pathELength γ a b = ENNReal.ofReal C * ENNReal.ofReal (b - a) := by
  rw [aUb]
  have heq : (fun t => ENNReal.ofReal
      (g.cV (γ t) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1))) =ᵐ[
        volume.restrict (Icc a b)] fun _ => ENNReal.ofReal C := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [hC t ht]
  rw [lintegral_congr_ae heq, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Icc]
open scoped Bundle in
theorem toV (g : RiemannianMetric n M) (p : M) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → M,
      g.og γ (Ioo (-ε) (1 + ε)) ∧
      γ 0 = p ∧ γ 1 = p ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist p p := by
  refine ⟨1, zero_lt_one, fun _ => p, g.e9r p _, rfl, rfl, ?_⟩
  intro s _ t _
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  simp only [edist, Manifold.riemannianEDist_self, mul_zero]
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
omit [Qe (𝓡 n) ∞ M] in
private lemma tlN {f : M → ℝ}
    (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hpos : ∀ x, 0 < f x) :
    Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => Real.sqrt (f x)) := by
  intro x
  exact (Real.contDiffAt_sqrt (hpos x).ne').contMDiffAt.comp x (hf x)
theorem tg3 [T2Space M]
    (D : aO g) {F : ℝ × M → ℝ} {t k c : ℝ}
    (hF : ∀ x, Qt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (t, x))
    (alz : ∀ x, Qq (fun s => F (s, x))
      (D.laplacian (fun y => F (t, y)) x) t)
    (hk : 0 ≤ k) (x : M)
    (m5 : -k * g.inner x (D.gradient (fun y => F (t, y)) x)
        (D.gradient (fun y => F (t, y)) x) ≤
      D.e4 x (D.gradient (fun y => F (t, y)) x)
        (D.gradient (fun y => F (t, y)) x)) :
    let q := fun s y => g.inner y (D.gradient (fun z => F (s, z)) y)
      (D.gradient (fun z => F (s, z)) y)
    deriv (fun s => Real.exp (-k * s) * Real.sqrt (q s x + 1) - c) t ≤
      D.laplacian (fun y => Real.exp (-k * t) * Real.sqrt (q t y + 1) - c) x := by
  let q := fun s y => g.inner y (D.gradient (fun z => F (s, z)) y)
    (D.gradient (fun z => F (s, z)) y)
  have hq0 (s : ℝ) (y : M) : 0 ≤ q s y := by
    by_cases h : D.gradient (fun z => F (s, z)) y = 0
    · simp [q, h]
    · exact (g.pos y _ h).le
  have hs : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => F (t, y)) :=
    fun y => (hF y).comp y (contMDiffAt_const.prodMk contMDiffAt_id)
  have hq := D.bBL hs hs
  have hw : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => Real.sqrt (q t y + 1)) :=
    tlN (hq.add contMDiff_const) (fun y => by linarith [hq0 t y])
  have hqt := D.enr (hF x) alz
  have hwt := (hqt.add_const 1).sqrt (by linarith [hq0 t x] : q t x + 1 ≠ 0)
  have hzt := ((((hasDerivAt_id t).const_mul (-k)).exp).mul hwt).sub_const c
  simp only [Pi.mul_apply, id_eq, mul_one] at hzt
  have hlin : Qm ℝ ∞ (fun z : ℝ => Real.exp (-k * t) * z - c) :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  have ab7 := D.c7B hw hlin x
  simp [Function.comp_def] at ab7
  simp only [← neg_mul] at ab7
  have hb := D.tgU hk
    (by norm_num : (0 : ℝ) < 1) hF alz x m5
  change deriv (fun s => Real.exp (-k * s) * Real.sqrt (q s x + 1) - c) t ≤ _
  have hderiv : deriv (fun s => Real.exp (-k * s) * Real.sqrt (q s x + 1) - c) t =
      Real.exp (-k * t) * (-k * Real.sqrt (q t x + 1)) +
        Real.exp (-k * t) * deriv (fun s => Real.sqrt (q s x + 1)) t := by
    rw [hzt.deriv, hwt.deriv]
    ring
  rw [hderiv]
  rw [ab7]
  have hm := mul_le_mul_of_nonneg_left hb (Real.exp_nonneg (-k * t))
  nlinarith
end PoincareMT.aO
namespace Poincare.Analysis.bkf
theorem tg1 {q θ c : ℝ} (hq : 0 ≤ q)
    (hθ1 : θ ≤ 1) (hc : 1 ≤ c) :
    max (θ * Real.sqrt (q + 1) - c) 0 ^ 2 ≤ q := by
  have hq1 : 0 ≤ q + 1 := by linarith
  have hs : Real.sqrt (q + 1) ≤ Real.sqrt q + 1 := by
    have h1 := Real.sq_sqrt hq1
    have h2 := Real.sq_sqrt hq
    nlinarith [Real.sqrt_nonneg q, Real.sqrt_nonneg (q + 1)]
  have hθ := mul_le_mul_of_nonneg_right hθ1 (Real.sqrt_nonneg (q + 1))
  have he : max (θ * Real.sqrt (q + 1) - c) 0 ≤ Real.sqrt q := by
    apply max_le
    · nlinarith
    · exact Real.sqrt_nonneg q
  have hnonneg : 0 ≤ max (θ * Real.sqrt (q + 1) - c) 0 := le_max_right _ _
  nlinarith [Real.sq_sqrt hq]
end Poincare.Analysis.bkf
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem tjL (D : aO g) {χ : M → ℝ} {A : ℝ}
    (hχ : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
    (hA : ∀ x, g.inner x (D.gradient χ x) (D.gradient χ x) ≤ A) (x : M) :
    g.inner x (D.gradient (fun y => χ y ^ 2) x)
      (D.gradient (fun y => χ y ^ 2) x) ≤ 4 * A * χ x ^ 2 := by
  have hd := (hχ x).mdifferentiableAt (by simp)
  have he : D.gradient (fun y => χ y ^ 2) x = (2 * χ x) • D.gradient χ x := by
    simp only [pow_two, D.biq hd hd]
    module
  rw [he]
  simp only [map_smul, smul_apply, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left (hA x) (sq_nonneg (2 * χ x))]
theorem tjM (D : aO g) {η : M → ℝ}
    (hη : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ η) (hc : Qk η) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, |D.laplacian η x| ≤ B := by
  obtain ⟨B, hB⟩ := (D.cGg hc).exists_bound_of_continuous
    (D.bir hη)
  exact ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun x => (hB x).trans (le_max_right _ _)⟩
theorem tjN [T3Space M] [PreconnectedSpace M]
    (D : aO g) (hcomplete : mC g) (O : M)
    {R : ℝ} (hR : 1 ≤ R) :
    ∃ η : M → ℝ, ∃ B : ℝ, 0 < B ∧
      Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ η ∧ Qk η ∧
      (∀ x, η x ∈ Icc 0 1) ∧
      (∀ x, (g.edist O x).toReal ≤ R → η x = 1) ∧
      (tsupport η ⊆ {x | (g.edist O x).toReal ≤ 5 * R}) ∧
      (∀ x, g.inner x (D.gradient η x) (D.gradient η x) ≤
        (4 * (bOC / R) ^ 2) * η x) ∧
      (∀ x, |D.laplacian η x| ≤ B) := by
  obtain ⟨χ, hχ, hc, hr, hone, hs, hg⟩ := D.hx7 hcomplete O hR
  let η := fun x => χ x ^ 2
  have hη : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ η := by
    simpa only [η, pow_two, Pi.mul_def] using hχ.mul hχ
  have hcη : Qk η := by
    simpa only [η, pow_two, Pi.mul_def] using (hc.mul_right : HasCompactSupport (χ * χ))
  obtain ⟨B, hB, hΔ⟩ := D.tjM hη hcη
  refine ⟨η, B, hB, hη, hcη, ?_, ?_, ?_, ?_, hΔ⟩
  · intro x
    refine ⟨sq_nonneg _, ?_⟩
    dsimp [η]
    nlinarith [(hr x).1, (hr x).2]
  · intro x hx
    simp [η, hone x hx]
  · apply Subset.trans ?_ hs
    simpa only [η, pow_two] using (tsupport_mul_subset_left (f := χ) (g := χ))
  · exact D.tjL hχ hg
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle BigOperators
open Set
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem tjs (D : aO g)
    {f : ℝ × M → ℝ} {t : ℝ}
    (hf : ∀ x, Qt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ f (t, x))
    (heq : ∀ x, Qq (fun s => f (s, x))
      (D.laplacian (fun y => f (t, y)) x +
        g.inner x (D.gradient (fun y => f (t, y)) x)
          (D.gradient (fun y => f (t, y)) x)) t) (x : M) :
    let q := fun s y => -D.laplacian (fun z => f (s, z)) y
    deriv (fun s => q s x) t - D.laplacian (q t) x =
      2 * mvfderiv (𝓡 n) (q t) x (D.gradient (fun y => f (t, y)) x) -
        2 * (∑ i, ∑ j, D.k8 (fun y => f (t, y)) x
          (g.orthonormalBasis x i) (g.orthonormalBasis x j) ^ 2) -
        2 * D.e4 x (D.gradient (fun y => f (t, y)) x)
          (D.gradient (fun y => f (t, y)) x) := by
  have hs : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => f (t, y)) :=
    fun y => (hf y).comp y (contMDiffAt_const.prodMk contMDiffAt_id)
  have hd := (D.jgO hf heq x).neg
  simp only [Pi.neg_def] at hd
  dsimp only
  rw [hd.deriv, D.laplacian_add (D.bBM hs)
    (D.bBL hs hs)]
  have hneg : D.laplacian (fun y => -D.laplacian (fun z => f (t, z)) y) x =
      -D.laplacian (D.laplacian (fun z => f (t, z))) x := by
    simpa only [neg_one_mul] using D.beZ (-1)
      (D.laplacian (fun z => f (t, z))) x
  rw [hneg, D.d2w hs, mvfderiv_fun_neg]
  simp only [neg_apply]
  ring
theorem tjt (D : aO g)
    {f : ℝ × M → ℝ} {t : ℝ}
    (hf : ∀ x, Qt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ f (t, x))
    (heq : ∀ x, Qq (fun s => f (s, x))
      (D.laplacian (fun y => f (t, y)) x +
        g.inner x (D.gradient (fun y => f (t, y)) x)
          (D.gradient (fun y => f (t, y)) x)) t) (x : M) :
    let w := fun s y => g.inner y (D.gradient (fun z => f (s, z)) y)
      (D.gradient (fun z => f (s, z)) y)
    deriv (fun s => w s x) t - D.laplacian (w t) x =
      2 * mvfderiv (𝓡 n) (w t) x (D.gradient (fun y => f (t, y)) x) -
        2 * (∑ i, ∑ j, D.k8 (fun y => f (t, y)) x
          (g.orthonormalBasis x i) (g.orthonormalBasis x j) ^ 2) -
        2 * D.e4 x (D.gradient (fun y => f (t, y)) x)
          (D.gradient (fun y => f (t, y)) x) := by
  have hs : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => f (t, y)) :=
    fun y => (hf y).comp y (contMDiffAt_const.prodMk contMDiffAt_id)
  dsimp only
  rw [(D.enr (hf x) heq).deriv,
    D.d2w hs,
    mvfderiv_fun_add ((D.bBM hs x).mdifferentiableAt (by simp))
      ((D.bBL hs hs x).mdifferentiableAt (by simp))]
  simp only [add_apply]
  ring
theorem tju (D : aO g)
    {f : ℝ × M → ℝ} {t : ℝ}
    (hf : ∀ x, Qt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ f (t, x))
    (heq : ∀ x, Qq (fun s => f (s, x))
      (D.laplacian (fun y => f (t, y)) x +
        g.inner x (D.gradient (fun y => f (t, y)) x)
          (D.gradient (fun y => f (t, y)) x)) t) (α : ℝ) (x : M) :
    let q := fun s y => α * (-D.laplacian (fun z => f (s, z)) y) +
      (1 - α) * g.inner y (D.gradient (fun z => f (s, z)) y)
        (D.gradient (fun z => f (s, z)) y)
    deriv (fun s => q s x) t - D.laplacian (q t) x =
      2 * mvfderiv (𝓡 n) (q t) x (D.gradient (fun y => f (t, y)) x) -
        2 * (∑ i, ∑ j, D.k8 (fun y => f (t, y)) x
          (g.orthonormalBasis x i) (g.orthonormalBasis x j) ^ 2) -
        2 * D.e4 x (D.gradient (fun y => f (t, y)) x)
          (D.gradient (fun y => f (t, y)) x) := by
  let q := fun s y => -D.laplacian (fun z => f (s, z)) y
  let w := fun s y => g.inner y (D.gradient (fun z => f (s, z)) y)
    (D.gradient (fun z => f (s, z)) y)
  have hs : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => f (t, y)) :=
    fun y => (hf y).comp y (contMDiffAt_const.prodMk contMDiffAt_id)
  have hq : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (q t) := (D.bBM hs).neg
  have hw : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (w t) := D.bBL hs hs
  have hdq : Qy ℝ (fun s => q s x) t :=
    (D.jgO hf heq x).neg.differentiableAt
  have hdw : Qy ℝ (fun s => w s x) t :=
    (D.enr (hf x) heq).differentiableAt
  have hd := (hdq.hasDerivAt.const_mul α).add (hdw.hasDerivAt.const_mul (1 - α))
  have hqα : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => α * q t y) :=
    contMDiff_const.mul hq
  have hwα : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => (1 - α) * w t y) :=
    contMDiff_const.mul hw
  have h₁ := D.tjs hf heq x
  have h₂ := D.tjt hf heq x
  change deriv (fun s => α * q s x + (1 - α) * w s x) t -
    D.laplacian (fun y => α * q t y + (1 - α) * w t y) x =
      2 * mvfderiv (𝓡 n) (fun y => α * q t y + (1 - α) * w t y) x
        (D.gradient (fun y => f (t, y)) x) - _ - _
  simp only [Pi.add_def] at hd
  rw [hd.deriv, D.laplacian_add hqα hwα, D.beZ,
    D.beZ,
    mvfderiv_fun_add ((hqα x).mdifferentiableAt (by simp))
      ((hwα x).mdifferentiableAt (by simp))]
  simp only [add_apply, bsq]
  change deriv (fun s => q s x) t - D.laplacian (q t) x = _ at h₁
  change deriv (fun s => w s x) t - D.laplacian (w t) x = _ at h₂
  linear_combination α * h₁ + (1 - α) * h₂
end PoincareMT.aO
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology RealInnerProductSpace BigOperators
namespace Poincare.acI.Interior
variable {E F : Type*} [Qf E] [Ql ℝ E]
  [Qf F] [Ql ℝ F]
theorem tjn {f : E → F} (hf : Qm ℝ ∞ f)
    (v w x : E) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x w =
      fderiv ℝ (fun y => fderiv ℝ f y w) x v := by
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  simp only [fderiv_clm_apply (hd x) (differentiableAt_const _)]
  simpa using (hf.contDiffAt.isSymmSndFDerivAt
    (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) w v
theorem tjo {f : E × ℝ → F}
    (hf : Qm ℝ ∞ f) (v : E) (p : E × ℝ) :
    azY (fun q => ajI f q v) p =
      ajI (azY f) p v := by
  change fderiv ℝ (fun q => fderiv ℝ f q (v, 0)) p (0, 1) =
    fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (v, 0)
  exact tjn hf (v, 0) (0, 1) p
theorem kSI {G : Type*} [Qf G] [Ql ℝ G]
    {f : E × ℝ → G →L[ℝ] F} (hf : Qm ℝ ∞ f) (v : G) (p : E × ℝ) :
    azY (fun q => f q v) p = azY f p v := by
  simp [azY, fderiv_clm_apply (hf.differentiable (by simp) p)
    (differentiableAt_const _)]
theorem kSG {f : E × ℝ → F}
    (hf : Qm ℝ ∞ f) :
    azY (ajI f) = ajI (azY f) := by
  funext p
  ext v
  rw [← kSI (a5i hf)]
  exact tjo hf v p
theorem tjp
    {f : E × ℝ → F} (hf : Qm ℝ ∞ f) (v w : E) (p : E × ℝ) :
    azY (fun q => ajI (ajI f) q v w) p =
      ajI (ajI (azY f)) p v w := by
  have hd := a5i hf
  have hdd := a5i hd
  rw [kSI (hdd.clm_apply contDiff_const),
    kSI hdd,
    kSG hd, kSG hf]
theorem jmD {f g : E × ℝ → F} {p : E × ℝ}
    (hfg : f =ᶠ[𝓝 p] g) : azY f =ᶠ[𝓝 p] azY g :=
  (hfg.fderiv (𝕜 := ℝ)).mono fun _ hq => congrArg (fun L => L (0, 1)) hq
theorem fbW {f g : E × ℝ → F} {p : E × ℝ}
    (hfg : f =ᶠ[𝓝 p] g) : ajI f =ᶠ[𝓝 p] ajI g :=
  (hfg.fderiv (𝕜 := ℝ)).mono fun _ hq =>
    congrArg (fun L => L.comp (ContinuousLinearMap.inl ℝ E ℝ)) hq
theorem kSF {f g : E × ℝ → F} {p : E × ℝ}
    (hfg : f =ᶠ[𝓝 p] g) (k : ℕ) :
    (azY^[k]) f =ᶠ[𝓝 p] (azY^[k]) g := by
  induction k with
  | zero => exact hfg
  | succ k ih =>
    simpa only [Function.iterate_succ_apply'] using jmD ih
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem tjq
    {a : Qa ℝ ι → Qa ℝ ι →L[ℝ] Qa ℝ ι}
    {f : Qa ℝ ι × ℝ → F} (hf : Qm ℝ ∞ f)
    {S : Set (Qa ℝ ι)} {J : Set ℝ} (hJ : IsOpen J)
    (alz : ∀ x ∈ S, ∀ t ∈ J,
      azY f (x, t) = Kernel.a0t (a8R (a x))
        (ajI (ajI f) (x, t))) :
    ∀ x ∈ S, ∀ t ∈ J,
      azY (azY f) (x, t) =
        Kernel.a0t (a8R (a x))
          (ajI (ajI (azY f)) (x, t)) := by
  intro x hx t ht
  let e := EuclideanSpace.basisFun ι ℝ
  have hd := eKd hf
  have hdd := a5i (a5i hf)
  have he (i j : ι) : Qq
      (fun s => ajI (ajI f) (x, s) (e i) (e j))
      (ajI (ajI (azY f)) (x, t) (e i) (e j)) t := by
    have hh' := c8d
      (((hdd.clm_apply (contDiff_const (c := e i))).clm_apply
        (contDiff_const (c := e j))).differentiable (by simp)) x t
    rw [tjp hf] at hh'
    exact hh'
  have hr := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) =>
    HasDerivAt.sum fun j (_ : j ∈ Finset.univ) =>
      (he i j).const_smul (a8R (a x) i j)
  have heq : (fun s => Kernel.a0t (a8R (a x))
      (ajI (ajI f) (x, s))) =ᶠ[𝓝 t]
      (fun s => azY f (x, s)) := by
    filter_upwards [hJ.mem_nhds ht] with s hs
    exact (alz x hx s hs).symm
  have hr' : Qq (fun s => azY f (x, s))
      (Kernel.a0t (a8R (a x))
        (ajI (ajI (azY f)) (x, t))) t := by
    have hr'' : Qq
        (fun s => Kernel.a0t (a8R (a x))
          (ajI (ajI f) (x, s)))
        (Kernel.a0t (a8R (a x))
          (ajI (ajI (azY f)) (x, t))) t := by
      convert hr using 1
      · ext s
        simp [Kernel.a0t, e]
      · rfl
    exact hr''.congr_of_eventuallyEq heq.symm
  exact (c8d (hd.differentiable (by simp)) x t).unique hr'
theorem n70
    {a : Qa ℝ ι → Qa ℝ ι →L[ℝ] Qa ℝ ι}
    {f : Qa ℝ ι × ℝ → F} (hf : Qm ℝ ∞ f)
    {S : Set (Qa ℝ ι)} {J : Set ℝ} (hJ : IsOpen J)
    (alz : ∀ x ∈ S, ∀ t ∈ J,
      azY f (x, t) = Kernel.a0t (a8R (a x))
        (ajI (ajI f) (x, t))) (k : ℕ) :
    Qm ℝ ∞ ((azY^[k]) f) ∧
    ∀ x ∈ S, ∀ t ∈ J,
      azY ((azY^[k]) f) (x, t) =
        Kernel.a0t (a8R (a x))
          (ajI (ajI ((azY^[k]) f)) (x, t)) := by
  induction k with
  | zero => exact ⟨hf, alz⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨eKd ih.1, tjq ih.1 hJ ih.2⟩
theorem n75
    {a : Qa ℝ ι → Qa ℝ ι →L[ℝ] Qa ℝ ι}
    {f : Qa ℝ ι × ℝ → F}
    {S : Set (Qa ℝ ι)} {J : Set ℝ} (hS : IsOpen S) (hJ : IsOpen J)
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ J))
    (alz : ∀ x ∈ S, ∀ t ∈ J,
      azY f (x, t) = Kernel.a0t (a8R (a x))
        (ajI (ajI f) (x, t))) (k : ℕ) :
    ContDiffOn ℝ ∞ ((azY^[k]) f) (S ×ˢ J) ∧
    ∀ x ∈ S, ∀ t ∈ J,
      azY ((azY^[k]) f) (x, t) =
        Kernel.a0t (a8R (a x))
          (ajI (ajI ((azY^[k]) f)) (x, t)) := by
  have hsmooth (j : ℕ) : ContDiffOn ℝ ∞ ((azY^[j]) f) (S ×ˢ J) := by
    induction j with
    | zero => exact hf
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (ih.fderiv_of_isOpen (hS.prod hJ) (by simp)).clm_apply contDiffOn_const
  refine ⟨hsmooth k, ?_⟩
  intro x hx t ht
  obtain ⟨g, hg, _, hgf⟩ := cYK
    (isCompact_singleton (x := (x, t))) (hS.prod hJ)
    (singleton_subset_iff.mpr (show (x, t) ∈ S ×ˢ J from ⟨hx, ht⟩)) hf
  have heq := hgf (x, t) (by simp)
  have hset : {p | g p = f p} ∈ 𝓝 x ×ˢ 𝓝 t := by
    rw [← nhds_prod_eq]
    exact heq
  obtain ⟨S', hS', J', hJ', hsub⟩ := Filter.mem_prod_iff.mp hset
  obtain ⟨V, d4H, hVo, hxV⟩ := mem_nhds_iff.mp hS'
  obtain ⟨W, tjr, hWo, htW⟩ := mem_nhds_iff.mp hJ'
  have hlocal (y : Qa ℝ ι) (hy : y ∈ V ∩ S) (s : ℝ) (hs : s ∈ W ∩ J) :
      g =ᶠ[𝓝 (y, s)] f := by
    filter_upwards [((hVo.inter hS).prod (hWo.inter hJ)).mem_nhds ⟨hy, hs⟩] with q hq
    exact hsub ⟨d4H hq.1.1, tjr hq.2.1⟩
  have kSE : ∀ y ∈ V ∩ S, ∀ s ∈ W ∩ J,
      azY g (y, s) = Kernel.a0t (a8R (a y))
        (ajI (ajI g) (y, s)) := by
    intro y hy s hs
    have hq := hlocal y hy s hs
    rw [(jmD hq).eq_of_nhds,
      (fbW (fbW hq)).eq_of_nhds]
    exact alz y hy.2 s hs.2
  have h := (n70 hg (hWo.inter hJ) kSE k).2
    x ⟨hxV, hx⟩ t ⟨htW, ht⟩
  have hkeq := kSF heq k
  rw [(jmD hkeq).eq_of_nhds,
    (fbW (fbW hkeq)).eq_of_nhds] at h
  exact h
end Poincare.acI.Interior
end
end
section
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.Homothety
variable {n : ℕ} {M : Type*} {N : Type*}
  [Qc M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [T2Space M]
  [Qc N] [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 n) ∞ N] [T2Space N]
theorem cGE
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Qx (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hQ : 0 < Q)
    (hf : ame g h f Q) (D : aO g) (D' : aO h)
    (x : M) (u v : Qb (𝓡 n) x) :
    D'.e4 (f x) (mfderiv (𝓡 n) (𝓡 n) f x u) (mfderiv (𝓡 n) (𝓡 n) f x v) =
      D.e4 x u v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  let e := cyQ g h f Q hQ hf x
  rw [cPb D' (f x) (b.map e)]
  change (∑ i, D'.jW (f x) (mfderiv (𝓡 n) (𝓡 n) f x u)
    (e (b i)) (mfderiv (𝓡 n) (𝓡 n) f x v) (e (b i))) =
      ∑ i, D.jW x u (b i) v (b i)
  apply Finset.sum_congr rfl
  intro i _
  change crx D' (f x) (mfderiv (𝓡 n) (𝓡 n) f x u)
    ((Real.sqrt Q)⁻¹ • mfderiv (𝓡 n) (𝓡 n) f x (b i))
    (mfderiv (𝓡 n) (𝓡 n) f x v)
    ((Real.sqrt Q)⁻¹ • mfderiv (𝓡 n) (𝓡 n) f x (b i)) = _
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, eoA]
  rw [d4j g h f Q hf D D']
  simp only [← mul_assoc, dND Q hQ.le, inv_mul_cancel₀ hQ.ne', one_mul]
theorem bgV
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Qx (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hQ : 0 < Q)
    (hf : ame g h f Q) (D : aO g) (D' : aO h)
    (x : M) : D'.aF (f x) = D.aF x / Q := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  let e := cyQ g h f Q hQ hf x
  rw [fFH D' (f x) (b.map e)]
  change (∑ i, D'.e4 (f x) (e (b i)) (e (b i))) =
    (∑ i, D.e4 x (b i) (b i)) / Q
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  change a9V D' (f x) ((Real.sqrt Q)⁻¹ • mfderiv (𝓡 n) (𝓡 n) f x (b i))
    ((Real.sqrt Q)⁻¹ • mfderiv (𝓡 n) (𝓡 n) f x (b i)) = _
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, cGF]
  rw [cGE g h f Q hQ hf D D', ← mul_assoc,
    dND Q hQ.le, div_eq_mul_inv, mul_comm]
theorem n2f
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Qx (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hQ : 0 < Q)
    (hf : ame g h f Q) (D : aO g) (D' : aO h)
    (x : M) (u v w z : Qb (𝓡 n) x) :
    D'.jW (f x) (cyQ g h f Q hQ hf x u)
      (cyQ g h f Q hQ hf x v)
      (cyQ g h f Q hQ hf x w)
      (cyQ g h f Q hQ hf x z) = D.jW x u v w z / Q := by
  change crx D' (f x)
    ((Real.sqrt Q)⁻¹ • mfderiv (𝓡 n) (𝓡 n) f x u)
    ((Real.sqrt Q)⁻¹ • mfderiv (𝓡 n) (𝓡 n) f x v)
    ((Real.sqrt Q)⁻¹ • mfderiv (𝓡 n) (𝓡 n) f x w)
    ((Real.sqrt Q)⁻¹ • mfderiv (𝓡 n) (𝓡 n) f x z) = _
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, eoA]
  rw [d4j g h f Q hf D D']
  calc
    (Real.sqrt Q)⁻¹ * ((Real.sqrt Q)⁻¹ * ((Real.sqrt Q)⁻¹ *
        ((Real.sqrt Q)⁻¹ * (Q * D.jW x u v w z)))) =
        ((Real.sqrt Q)⁻¹ * (Real.sqrt Q)⁻¹) *
          ((Real.sqrt Q)⁻¹ * (Real.sqrt Q)⁻¹) * Q * D.jW x u v w z := by ring
    _ = Q⁻¹ * (Q⁻¹ * Q) * D.jW x u v w z := by
      rw [dND Q hQ.le, mul_assoc Q⁻¹ Q⁻¹ Q]
    _ = D.jW x u v w z / Q := by
      rw [inv_mul_cancel₀ hQ.ne', mul_one, div_eq_mul_inv, mul_comm]
theorem b4W
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Qx (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hQ : 0 < Q)
    (hf : ame g h f Q) (D : aO g) (D' : aO h)
    (x : M) : D'.iQ (f x) = D.iQ x / Q := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  let e := cyQ g h f Q hQ hf x
  rw [s6l D' (f x) (b.map e)]
  change Real.sqrt (∑ i, ∑ j, ∑ k, ∑ l,
    (D'.jW (f x) (e (b i)) (e (b j)) (e (b k)) (e (b l))) ^ 2) = _
  simp only [e, n2f g h f Q hQ hf D D',
    div_pow, ← Finset.sum_div]
  rw [Real.sqrt_div' _ (sq_nonneg Q), Real.sqrt_sq hQ.le]
  rfl
theorem s6b
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Qx (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hQ : 0 < Q)
    (hf : ame g h f Q) (D : aO g) (D' : aO h)
    (x : M) : (D'.iQ (f x)) ^ 2 = (D.iQ x) ^ 2 / Q ^ 2 := by
  rw [b4W g h f Q hQ hf D D', div_pow]
theorem s6d
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Qx (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hQ : 0 < Q)
    (hf : ame g h f Q) (D : aO g) (D' : aO h)
    (E : Set M) (K : ℝ) :
    (∀ y ∈ f '' E, D'.iQ y ≤ K / Q) ↔
      ∀ x ∈ E, D.iQ x ≤ K := by
  constructor
  · intro hbound x hx
    have H := hbound (f x) ⟨x, hx, rfl⟩
    rw [b4W g h f Q hQ hf D D'] at H
    exact (div_le_div_iff_of_pos_right hQ).mp H
  · rintro hbound _ ⟨x, hx, rfl⟩
    rw [b4W g h f Q hQ hf D D']
    exact (div_le_div_iff_of_pos_right hQ).mpr (hbound x hx)
theorem s6h
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Qx (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hQ : 0 < Q)
    (hf : ame g h f Q) (D : aO g) (D' : aO h) :
    (∃ y : N, D'.iQ y ≠ 0) ↔ ∃ x : M, D.iQ x ≠ 0 := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := f.surjective y
    change D'.iQ (f x) ≠ 0 at hy
    rw [b4W g h f Q hQ hf D D'] at hy
    exact ⟨x, fun hx ↦ hy (by rw [hx, zero_div])⟩
  · rintro ⟨x, hx⟩
    refine ⟨f x, ?_⟩
    rw [b4W g h f Q hQ hf D D']
    exact div_ne_zero hx hQ.ne'
end PoincareMT.Homothety
end
section
open Set Real Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.LoopSpace
variable {M : Type u} [Qc M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
theorem kJ0 (g : RiemannianMetric 3 M)
    (F : aW → M) (z : aW) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    r * bxx g F z ≤
      g.cV (F z) (mfderiv (𝓡 2) (𝓡 3) F z (lO t)) *
      g.cV (F z) (mfderiv (𝓡 2) (𝓡 3) F z (r • aoc t)) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let D := mfderiv (𝓡 2) (𝓡 3) F z
  let u := D (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  let v := D (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  have aeW : bxx g F z = bOf u v := by
    unfold bxx bOf
    dsimp only
    erw [Matrix.det_fin_two]
    change sqrt (max 0 (inner ℝ u u * inner ℝ v v - inner ℝ u v * inner ℝ v u)) = _
    rw [real_inner_comm v u, pow_two]
  have hrep (w : aW) : D w = w 0 • u + w 1 • v := by
    have hw : w = w 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        w 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
      simpa only [Fin.sum_univ_two, EuclideanSpace.basisFun_repr] using
        ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr w).symm
    calc
      D w = D (w 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
          w 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1) := congrArg D hw
      _ = _ := by erw [map_add, map_smul, map_smul]
  have hframe : bOf (D (lO t)) (D (r • aoc t)) =
      r * bxx g F z := by
    rw [hrep, hrep]
    change bOf (cos t • u + sin t • v) ((r * -sin t) • u + (r * cos t) • v) = _
    rw [gl6]
    have hdet : cos t * (r * cos t) - sin t * (r * -sin t) = r := by
      calc
        _ = r * (cos t ^ 2 + sin t ^ 2) := by ring
        _ = r := by rw [cos_sq_add_sin_sq, mul_one]
    rw [hdet, abs_of_nonneg hr, ← aeW]
  exact hframe ▸ g8l (D (lO t)) (D (r • aoc t))
end PoincareMT.LoopSpace
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology
private theorem ocF
    {X Y : Type*} [Qi X] [Qc Y]
    [Qi Y] [Qs Y] [HasOuterApproxClosed Y]
    {μ : Measure X} {H : X → ℝ}
    (hH : Integrable H μ) {f : X → Y} (hf : Measurable f)
    {s : Set Y} (hs : IsClosed s) :
    Tendsto (fun k : ℕ => ∫ x, (hs.apprSeq k (f x) : ℝ) * H x ∂μ)
      atTop (𝓝 (∫ x in f ⁻¹' s, H x ∂μ)) := by
  rw [← integral_indicator (hs.measurableSet.preimage hf)]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖H x‖)
  · intro k
    have hmeas : Measurable (fun x => (hs.apprSeq k (f x) : ℝ)) :=
      (NNReal.continuous_coe.comp (hs.apprSeq k).continuous).measurable.comp hf
    exact hmeas.aestronglyMeasurable.mul hH.aestronglyMeasurable
  · exact hH.norm
  · intro k
    filter_upwards [] with x
    rw [norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (hs.apprSeq k (f x)).coe_nonneg]
    exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hs k (f x)
  · filter_upwards [] with x
    have ht := (NNReal.continuous_coe.tendsto _).comp
      (tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hs) (f x))
    have hm := ht.mul_const (H x)
    by_cases hx : f x ∈ s <;> simpa [hx] using hm
theorem PoincareMT.RiemannianMetric.sv0
    {n : ℕ} {M : Type*} [Qc M]
    [Qi M] [Qs M] [T3Space M]
    [Qd (Qa ℝ (Fin (n + 1))) M]
    [Qe (𝓡 (n + 1)) ∞ M]
    (g : PoincareMT.RiemannianMetric (n + 1) M)
    {f : M → ℝ} (hf : Qg (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (U : TopologicalSpace.Opens M)
    (hreg : ∀ x ∈ U, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0)
    {S : Set M} (hS : Qn S) (hSU : S ⊆ U) :
    Integrable (fun t : ℝ => (g.awL hf U hreg t).real
      {z | aai f U t z ∈ S}) ∧
      (∫ x in S, g.cV x (g.gradient f x) ∂g.e6) =
        ∫ t : ℝ, (g.awL hf U hreg t).real
          {z | aai f U t z ∈ S} := by
  classical
  let : HasOuterApproxClosed M := by
    let : Bundle.RiemannianBundle (Qb (𝓡 (n + 1)) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let : Qv (Qa ℝ (Fin (n + 1)))
        (Qb (𝓡 (n + 1)) : M → Type _) :=
      ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 (n + 1)) M
    infer_instance
  obtain ⟨χ, hχ, hcχ, hsχ, c7u, awy⟩ :=
    PoincareMT.fCo (n := n + 1) hS U.isOpen hSU
  have hχS (x : M) (hx : x ∈ S) : χ x = 1 :=
    (awy x hx).eq_of_nhds
  let χk : ℕ → M → ℝ := fun k x => (hS.isClosed.apprSeq k x : ℝ) * χ x
  have hχk (k : ℕ) : Qh (χk k) :=
    (NNReal.continuous_coe.comp (hS.isClosed.apprSeq k).continuous).mul hχ.continuous
  have jog (k : ℕ) : Qk (χk k) := hcχ.mul_left
  have joh (k : ℕ) : tsupport (χk k) ⊆ U :=
    tsupport_mul_subset_right.trans hsχ
  have ocG (k : ℕ) (x : M) : 0 ≤ χk k x ∧ χk k x ≤ χ x := by
    constructor
    · exact mul_nonneg (hS.isClosed.apprSeq k x).coe_nonneg (c7u x).1
    · apply mul_le_of_le_one_left (c7u x).1
      exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hS.isClosed k x
  let A : ℝ → ℝ := fun t => (g.awL hf U hreg t).real
    {z | aai f U t z ∈ S}
  let B : ℝ → ℝ := fun t => ∫ z, χ (aai f U t z)
    ∂g.awL hf U hreg t
  let Ak : ℕ → ℝ → ℝ := fun k t => ∫ z, χk k (aai f U t z)
    ∂g.awL hf U hreg t
  have hBi : Integrable B :=
    (g.eHh hf U hreg hχ.continuous hcχ hsχ).integrable_of_hasCompactSupport
      (g.kVw hf U hreg hcχ)
  have ocH (k : ℕ) : Integrable (Ak k) :=
    (g.eHh hf U hreg (hχk k) (jog k) (joh k)).integrable_of_hasCompactSupport
      (g.kVw hf U hreg (jog k))
  have hχi (t : ℝ) : Integrable (fun z => χ (aai f U t z))
      (g.awL hf U hreg t) :=
    g.hM8 hf U hreg t hχ.continuous hcχ hsχ
  have tyQ (k : ℕ) (t : ℝ) : Integrable (fun z => χk k (aai f U t z))
      (g.awL hf U hreg t) :=
    g.hM8 hf U hreg t (h := χk k) (hχk k) (jog k) (joh k)
  have joi (k : ℕ) (t : ℝ) : 0 ≤ Ak k t ∧ Ak k t ≤ B t := by
    constructor
    · exact integral_nonneg fun z => (ocG k _).1
    · exact integral_mono (tyQ k t) (hχi t) fun z => (ocG k _).2
  have hlim (t : ℝ) : Tendsto (fun k => Ak k t) atTop (𝓝 (A t)) := by
    have hi := ocF (hχi t)
      (bHy f U t).continuous.measurable hS.isClosed
    have heq : (∫ z in {z | aai f U t z ∈ S},
        χ (aai f U t z) ∂g.awL hf U hreg t) = A t := by
      rw [show A t = ∫ z in {z | aai f U t z ∈ S}, (1 : ℝ)
          ∂g.awL hf U hreg t by simp [A]]
      apply setIntegral_congr_fun (hS.isClosed.measurableSet.preimage
        (bHy f U t).continuous.measurable)
      intro z hz
      exact hχS _ hz
    exact heq ▸ hi
  have hAb (t : ℝ) : 0 ≤ A t ∧ A t ≤ B t := by
    exact ⟨ge_of_tendsto' (hlim t) (fun k => (joi k t).1),
      le_of_tendsto' (hlim t) (fun k => (joi k t).2)⟩
  have hAm : AEStronglyMeasurable A :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (ocH k).aestronglyMeasurable)
      (Eventually.of_forall hlim)
  have hAi : Integrable A := hBi.mono' hAm (Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hAb t).1]
    exact (hAb t).2)
  refine ⟨hAi, ?_⟩
  have hout : Tendsto (fun k => ∫ t, Ak k t) atTop (𝓝 (∫ t, A t)) := by
    apply tendsto_integral_of_dominated_convergence B
    · exact fun k => (ocH k).aestronglyMeasurable
    · exact hBi
    · intro k
      filter_upwards [] with t
      rw [Real.norm_eq_abs, abs_of_nonneg (joi k t).1]
      exact (joi k t).2
    · exact Eventually.of_forall hlim
  have hleft := ocF
    (g.hn6
      (hχ.continuous.mul (g.cqP hf)) hcχ.mul_right)
    measurable_id hS.isClosed
  have tyR : (∫ x in S, χ x * g.cV x (g.gradient f x) ∂g.e6) =
      ∫ x in S, g.cV x (g.gradient f x) ∂g.e6 := by
    apply setIntegral_congr_fun hS.measurableSet
    intro x hx
    dsimp only
    rw [hχS x hx, one_mul]
  have heq (k : ℕ) :
      (∫ x, (hS.isClosed.apprSeq k x : ℝ) *
        (χ x * g.cV x (g.gradient f x)) ∂g.e6) = ∫ t, Ak k t := by
    have g6U := g.kVx hf U hreg (hχk k) (jog k) (joh k)
    calc
      _ = ∫ x in (U : Set M), χk k x *
          g.cV x (g.gradient f x) ∂g.e6 := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
        · apply integral_congr_ae
          filter_upwards [] with x
          exact (mul_assoc _ _ _).symm
        · intro x hx
          rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (joh k ht)), zero_mul]
      _ = _ := g6U
  have bxs : Tendsto (fun k => ∫ t, Ak k t) atTop
      (𝓝 (∫ x in S, g.cV x (g.gradient f x) ∂g.e6)) := by
    simp only [id_eq, Set.preimage_id, Pi.mul_apply] at hleft
    rw [tyR] at hleft
    exact hleft.congr' (Eventually.of_forall heq)
  exact tendsto_nhds_unique bxs hout
end
section
open Set Filter MeasureTheory TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
private theorem ocE
    {X : Type*} [Qi X] {μ : Measure X} {H : X → ℝ}
    (hH : Integrable H μ) {f : X → ℝ} (hf : Measurable f)
    {s : Set ℝ} (hs : IsClosed s) :
    Tendsto (fun k : ℕ => ∫ x, (hs.apprSeq k (f x) : ℝ) * H x ∂μ)
      atTop (𝓝 (∫ x in f ⁻¹' s, H x ∂μ)) := by
  rw [← integral_indicator (hs.measurableSet.preimage hf)]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖H x‖)
  · intro k
    have hmeas : Measurable (fun x => (hs.apprSeq k (f x) : ℝ)) :=
      (NNReal.continuous_coe.comp (hs.apprSeq k).continuous).measurable.comp hf
    exact hmeas.aestronglyMeasurable.mul hH.aestronglyMeasurable
  · exact hH.norm
  · intro k
    filter_upwards [] with x
    rw [norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (hs.apprSeq k (f x)).coe_nonneg]
    exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hs k (f x)
  · filter_upwards [] with x
    have ht := (NNReal.continuous_coe.tendsto _).comp
      (tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hs) (f x))
    have hm := ht.mul_const (H x)
    by_cases hx : f x ∈ s
    · simpa [hx] using hm
    · simpa [hx] using hm
variable {n : ℕ} {M : Type*} [Qc M]
  [Qi M] [Qs M] [T3Space M]
  [Qd (Qa ℝ (Fin (n + 1))) M]
  [Qe (𝓡 (n + 1)) ∞ M]
  (g : RiemannianMetric (n + 1) M)
  {f : M → ℝ} (hf : Qg (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
  (U : Opens M)
  (hreg : ∀ x ∈ U, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0)
include hf hreg in
theorem tyP
    {h : M → ℝ} (hh : Qh h) (hc : Qk h)
    (hU : tsupport h ⊆ U) {s : Set ℝ} (hs : IsClosed s) :
    (∫ x in f ⁻¹' s, h x * g.cV x (g.gradient f x) ∂g.e6) =
    ∫ c in s, ∫ z, h (aai f U c z)
      ∂g.awL hf U hreg c := by
  let H : ℝ → ℝ := fun c => ∫ z, h (aai f U c z)
    ∂g.awL hf U hreg c
  have hHi : Integrable H :=
    (g.eHh hf U hreg hh hc hU).integrable_of_hasCompactSupport
      (g.kVw hf U hreg hc)
  have hleft := ocE
    (g.hn6
      (hh.mul (g.cqP hf)) hc.mul_right)
    hf.continuous.measurable hs
  have hright := ocE hHi measurable_id hs
  have heq (k : ℕ) :
      (∫ x, (hs.apprSeq k (f x) : ℝ) *
        (h x * g.cV x (g.gradient f x)) ∂g.e6) =
      ∫ c, (hs.apprSeq k c : ℝ) * H c := by
    have hcont : Qh (fun x => h x * (hs.apprSeq k (f x) : ℝ)) :=
      hh.mul ((NNReal.continuous_coe.comp (hs.apprSeq k).continuous).comp hf.continuous)
    have g6U := g.kVx hf U hreg hcont hc.mul_right
      (tsupport_mul_subset_left.trans hU)
    calc
      _ = ∫ x in (U : Set M), (h x * (hs.apprSeq k (f x) : ℝ)) *
          g.cV x (g.gradient f x) ∂g.e6 := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
        · apply integral_congr_ae
          filter_upwards [] with x
          ring
        · intro x hx
          rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hU ht)), zero_mul, zero_mul]
      _ = _ := by
        rw [g6U]
        apply integral_congr_ae
        filter_upwards [] with c
        have oW (z : akZ f U c) : f (aai f U c z) = c := z.2
        simp_rw [oW]
        rw [integral_mul_const]
        exact mul_comm _ _
  exact tendsto_nhds_unique hleft (hright.congr' (Eventually.of_forall fun k => (heq k).symm))
theorem kG5
    {h : M → ℝ} (hh : Qh h) (hc : Qk h)
    (hU : tsupport h ⊆ U) (a b : ℝ) :
    (∫ x in f ⁻¹' Icc a b, h x * g.cV x (g.gradient f x) ∂g.e6) =
    ∫ c in Icc a b, ∫ z, h (aai f U c z)
      ∂g.awL hf U hreg c :=
  g.tyP hf U hreg hh hc hU isClosed_Icc
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter
open scoped Manifold ContDiff Topology
universe u
noncomputable section
namespace PoincareMT
local instance (p : aZ) : Qf (Qb (𝓡 2) p) :=
  inferInstanceAs (Qf aW)
local instance (p : aZ) : Ja ℝ (Qb (𝓡 2) p) :=
  inferInstanceAs (Ja ℝ aW)
theorem eIh (p : aZ)
    (v w : Qb (𝓡 2) p) : cys p v w = inner ℝ v w :=
  M36.e9Z p v w
theorem sJk :
    Qv aW (Qb (𝓡 2) : aZ → Type) := by
  let : Fact (Module.finrank ℝ lQ = 2 + 1) := ⟨by simp [lQ]⟩
  have hinc : Qh (fun v : Jc (𝓡 2) aZ =>
      (mfderiv (𝓡 2) (𝓡 3) (fun q : aZ => q.1) v.proj v.2 : lQ)) := by
    exact continuous_snd.comp
      ((tangentBundleModelSpaceHomeomorph (𝓡 3)).continuous.comp
        ((contMDiff_coe_sphere (n := 2) (m := 1)).continuous_tangentMap le_rfl))
  refine ⟨⟨fun _ => innerSL ℝ, ?_, fun _ _ _ => rfl⟩⟩
  rw [continuous_iff_continuousAt]
  intro p
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, ?_⟩
  rw [continuousAt_clm_apply]
  intro v
  rw [continuousAt_clm_apply]
  intro w
  let e := trivializationAt aW (Qb (𝓡 2) : aZ → Type) p
  have hp : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  have adi (a : aW) : ContinuousAt
      (fun q : aZ => (⟨q, e.symm q a⟩ : Jc (𝓡 2) aZ)) p :=
    (e.continuousOn_symm.continuousAt
      ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hp, mem_univ a⟩)).comp
      (continuousAt_id.prodMk continuousAt_const)
  have hpair := (hinc.continuousAt.comp (adi v)).inner (𝕜 := ℝ)
    (hinc.continuousAt.comp (adi w))
  apply hpair.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  rw [inCoordinates_apply_eq₂ hq hq (mem_univ q)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_apply]
  change inner ℝ (E := aW) (e.symm q v) (e.symm q w) = _
  exact (M36.e9Z q (e.symm q v) (e.symm q w)).symm
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem sJb (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qg (𝓡 2) (𝓡 n) 1 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : aZ) (v : Qb (𝓡 2) p),
      g.inner (f p) (mfderiv (𝓡 2) (𝓡 n) f p v) (mfderiv (𝓡 2) (𝓡 n) f p v) ≤
        C * cys p v v := by
  let : Qv aW
      (Qb (𝓡 2) : aZ → Type) := sJk
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qv (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let Q : Set (Jc (𝓡 2) aZ) :=
    {v | v.proj ∈ (univ : Set aZ) ∧ ‖v.2‖ ≤ 1}
  have hQ : Qn Q := Proofs.lT.kJ4 isCompact_univ 1
  have afe : Qh (fun v : Jc (𝓡 2) aZ =>
      g.inner (f v.proj) (mfderiv (𝓡 2) (𝓡 n) f v.proj v.2)
        (mfderiv (𝓡 2) (𝓡 n) f v.proj v.2)) :=
    (hf.continuous_tangentMap le_rfl).inner_bundle (hf.continuous_tangentMap le_rfl)
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn afe.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro p v
  rw [eIh, real_inner_self_eq_norm_sq]
  by_cases hv : v = 0
  · subst v
    simp
  · let w : Qb (𝓡 2) p := ‖v‖⁻¹ • v
    have hw : ‖w‖ = 1 := norm_smul_inv_norm hv
    have hmem : (⟨p, w⟩ : Jc (𝓡 2) aZ) ∈ Q :=
      ⟨mem_univ _, hw.le⟩
    have hbound : g.inner (f p) (mfderiv (𝓡 2) (𝓡 n) f p w)
        (mfderiv (𝓡 2) (𝓡 n) f p w) ≤ max C 0 :=
      (le_abs_self _).trans ((hC _ hmem).trans (le_max_left _ _))
    have heq : g.inner (f p) (mfderiv (𝓡 2) (𝓡 n) f p v)
        (mfderiv (𝓡 2) (𝓡 n) f p v) =
        ‖v‖ ^ 2 * g.inner (f p) (mfderiv (𝓡 2) (𝓡 n) f p w)
          (mfderiv (𝓡 2) (𝓡 n) f p w) := by
      have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      simp only [w, map_smul, smul_apply, smul_eq_mul]
      field_simp
    rw [heq, mul_comm (max C 0)]
    exact mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem cOB :
    arU = chartAt aW (-aF6) := by
  let : Fact (Module.finrank ℝ lQ = 2 + 1) := ⟨by simp [lQ]⟩
  change stereographic' 2 aF6 = stereographic' 2 (-(-aF6))
  rw [neg_neg]
theorem bds :
    Qg (𝓡 2) (𝓡 2) ∞ aeJ := by
  have ht : (chartAt aW (-aF6)).target = Set.univ := by
    let : Fact (Module.finrank ℝ lQ = 2 + 1) := ⟨by simp [lQ]⟩
    change (stereographic' 2 (-(-aF6))).target = Set.univ
    simp
  rw [aeJ, cOB]
  exact contMDiffOn_univ.mp (ht ▸ contMDiffOn_chart_symm (I := 𝓡 2))
theorem d3w (z v w : aW) :
    cys (aeJ z)
      (mfderiv (𝓡 2) (𝓡 2) aeJ z v)
      (mfderiv (𝓡 2) (𝓡 2) aeJ z w) =
      (16 / (‖z‖ ^ 2 + 4) ^ 2) * inner ℝ v w := by
  unfold cys aeJ
  rw [cOB]
  exact M36.gmu (-aF6) z v w
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem nSW (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qg (𝓡 2) (𝓡 n) 1 f)
    (hc : bEF g f) (z : aW) :
    ∃ scale : ℝ, 0 ≤ scale ∧ ∀ i j : Fin 2,
      xZ g (f ∘ aeJ) z i j =
        scale * (16 / (‖z‖ ^ 2 + 4) ^ 2) *
          inner ℝ (EuclideanSpace.basisFun (Fin 2) ℝ i)
            (EuclideanSpace.basisFun (Fin 2) ℝ j) := by
  obtain ⟨scale, jg, hinner⟩ := hc (aeJ z)
  refine ⟨scale, jg, ?_⟩
  intro i j
  unfold xZ
  rw [mfderiv_comp z (hf.mdifferentiable (by simp) _)
    (bds.mdifferentiable (by simp) _)]
  change g.inner _ (mfderiv (𝓡 2) (𝓡 n) f _
    (mfderiv (𝓡 2) (𝓡 2) aeJ z _))
    (mfderiv (𝓡 2) (𝓡 n) f _
      (mfderiv (𝓡 2) (𝓡 2) aeJ z _)) = _
  rw [hinner, d3w, mul_assoc]
theorem nSX (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qg (𝓡 2) (𝓡 n) 1 f)
    (hc : bEF g f) (z : aW) :
    a3S g f z = bBX g f z := by
  obtain ⟨scale, -, acN⟩ := nSW g f hf hc z
  apply sIW
  · rw [acN, acN]
    simp
  · rw [acN]
    simp [EuclideanSpace.basisFun, EuclideanSpace.inner_single_left]
theorem kKX (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qg (𝓡 2) (𝓡 n) 1 f)
    (hc : bEF g f) : aGY g f = aOV g f := by
  unfold aGY aOV
  congr 1
  funext z
  exact nSX g f hf hc z
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace PoincareMT.q6
private abbrev Plane := Qa ℝ (Fin 2)
theorem d3K (L : Plane →L[ℝ] ℝ) (v : Plane) :
    L v = L (EuclideanSpace.basisFun (Fin 2) ℝ 0) * v 0 +
      L (EuclideanSpace.basisFun (Fin 2) ℝ 1) * v 1 := by
  have h := congrArg L ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.sum_repr v)
  simpa only [map_sum, map_add, map_smul, smul_eq_mul, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    Fin.sum_univ_two, mul_comm] using h.symm
def crh (A B : Plane → ℝ) (x : Plane) : Plane →L[ℝ] ℝ :=
  -(B x) • EuclideanSpace.proj 0 + A x • EuclideanSpace.proj 1
theorem kL0
    {A B : Plane → ℝ} (hA : Qm ℝ ∞ A) (hB : Qm ℝ ∞ B)
    {S : Set Plane} (hS : StarConvex ℝ 0 S)
    (hdiv : ∀ x ∈ S,
      fderiv ℝ A x (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
        fderiv ℝ B x (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 0) :
    ∃ V : Plane → ℝ, Qm ℝ ∞ V ∧
      ∀ x ∈ S, HasFDerivAt V (crh A B x) x := by
  have hs : Qm ℝ ∞ (crh A B) :=
    (hB.neg.smul contDiff_const).add (hA.smul contDiff_const)
  refine ⟨dMT (crh A B), nUB hs, ?_⟩
  intro x hx
  apply jhP hs hS ?_ hx
  intro y hy v w
  have hd (v w : Plane) :
      fderiv ℝ (crh A B) y v w =
        -(fderiv ℝ B y v) * w 0 + fderiv ℝ A y v * w 1 := by
    have h := (((hB.differentiable (by simp) y).hasFDerivAt.neg.smul_const
      (show Plane →L[ℝ] ℝ from EuclideanSpace.proj 0)).add
      ((hA.differentiable (by simp) y).hasFDerivAt.smul_const
        (show Plane →L[ℝ] ℝ from EuclideanSpace.proj 1))).fderiv
    have he := congrArg (fun L : Plane →L[ℝ] Plane →L[ℝ] ℝ => L v w) h
    simpa only [crh, add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul, neg_apply, EuclideanSpace.coe_proj] using! he
  rw [hd, hd, d3K (fderiv ℝ B y) v,
    d3K (fderiv ℝ A y) v, d3K (fderiv ℝ B y) w,
    d3K (fderiv ℝ A y) w]
  linear_combination (v 0 * w 1 - v 1 * w 0) * hdiv y hy
theorem sN1
    (g : RiemannianMetric 2 Plane) (D : _root_.PoincareMT.aO g)
    {S : Set Plane} (hS : StarConvex ℝ 0 S)
    (c7H : ∀ x ∈ S, D.laplacian (fun y : Plane => y 0) x = 0) :
    ∃ V : Plane → ℝ, Qm ℝ ∞ V ∧ ∀ x ∈ S,
      HasFDerivAt V (crh
        (fun y => g.zR id y *
          WithLp.ofLp (D.gradient (fun z : Plane => z 0) y) 0)
        (fun y => g.zR id y *
          WithLp.ofLp (D.gradient (fun z : Plane => z 0) y) 1)
        x) x := by
  have hf : Qm ℝ ∞ (fun y : Plane => y 0) :=
    (show Plane →L[ℝ] ℝ from EuclideanSpace.proj 0).contDiff
  have jD : Qm ℝ ∞ (g.zR id) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact (g.aFq (f := id) contMDiffAt_id
      (by simpa using Function.injective_id)).1
  have oR : Qm ℝ ∞ (D.gradient (fun y : Plane => y 0)) :=
    contDiff_iff_contDiffAt.mpr fun _ => D.fDI hf.contDiffAt
  apply kL0
    (jD.mul ((show Plane →L[ℝ] ℝ from EuclideanSpace.proj 0).contDiff.comp oR))
    (jD.mul ((show Plane →L[ℝ] ℝ from EuclideanSpace.proj 1).contDiff.comp oR)) hS
  intro x hx
  have h := D.jgM hf.contDiffAt (x := x)
  simpa only [c7H x hx, mul_zero, Fin.sum_univ_two,
    Function.comp_def, EuclideanSpace.coe_proj] using! h.symm
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Bundle Filter Set VectorField
namespace PoincareMT.aO
universe u v
variable {n : ℕ} {M : Type u} {N : Type v}
  [Qc M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
  [Qc N] [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 n) ∞ N]
  {g : RiemannianMetric n M} {h : RiemannianMetric n N}
  {f : M → N} {x : M} {u : N → ℝ}
theorem cX1
    (D : aO g) (D' : aO h)
    (hf : Qj (𝓡 n) (𝓡 n) f x)
    (hu : Qj (𝓡 n) 𝓘(ℝ, ℝ) u (f x))
    (hinv : (mfderiv (𝓡 n) (𝓡 n) f x).IsInvertible)
    (d7 : ∀ a b : Qb (𝓡 n) x,
      g.inner x a b = h.inner (f x)
        (mfderiv (𝓡 n) (𝓡 n) f x a) (mfderiv (𝓡 n) (𝓡 n) f x b)) :
    D.gradient (u ∘ f) x = mpullback (𝓡 n) (𝓡 n) f (D'.gradient u) x := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro w
  change g.inner x (D.gradient (u ∘ f) x) w = g.inner x _ w
  rw [D.aha, mvfderiv_comp x hu hf, d7]
  simp only [ContinuousLinearMap.comp_apply, mpullback, hinv.self_apply_inverse,
    D'.aha]
theorem b89
    (D : aO g) (D' : aO h)
    (hf : Qt (𝓡 n) (𝓡 n) ∞ f x)
    (hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ a b : Qb (𝓡 n) y,
      g.inner y a b = h.inner (f y)
        (mfderiv (𝓡 n) (𝓡 n) f y a) (mfderiv (𝓡 n) (𝓡 n) f y b))
    (hu : Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞ u (f x)) :
    D.laplacian (u ∘ f) x = D'.laplacian u (f x) := by
  let : FiniteDimensional ℝ (Qb (𝓡 n) x) := by
    unfold TangentSpace
    infer_instance
  let : FiniteDimensional ℝ (Qb (𝓡 n) (f x)) := by
    unfold TangentSpace
    infer_instance
  have hf1 := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (hf.of_le (by norm_cast : (1 : ℕ∞ω) ≤ ∞))
  have hu1 := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (hu.of_le (by norm_cast : (1 : ℕ∞ω) ≤ ∞))
  have oR : D.gradient (u ∘ f) =ᶠ[𝓝 x]
      mpullback (𝓡 n) (𝓡 n) f (D'.gradient u) := by
    filter_upwards [hf1, hf.continuousAt.eventually hu1, hinv, d7]
      with y hfy huy hiy hmy
    exact D.cX1 D' (hfy.mdifferentiableAt (by simp))
      (huy.mdifferentiableAt (by simp)) hiy hmy
  have hsource := (D.aH7 (hu.comp x hf)).mdifferentiableAt (by simp)
  have hpull : Qj (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% (mpullback (𝓡 n) (𝓡 n) f (D'.gradient u))) x := by
    apply hsource.congr_of_eventuallyEq
    filter_upwards [oR] with y hy
    simp only [← hy]
  have hc := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hsource hpull (by simp) oR
  have aeF : (D.connection (D.gradient (u ∘ f)) x).toLinearMap =
      (mfderiv (𝓡 n) (𝓡 n) f x).inverse.toLinearMap.comp
        ((D'.connection (D'.gradient u) (f x)).toLinearMap.comp
          (mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap) := by
    ext v
    change D.connection (D.gradient (u ∘ f)) x v = _
    rw [congrArg (fun L => L v) hc]
    exact D.bZP D' hf hinv d7
      ((D'.aH7 hu).mdifferentiableAt (by simp)) v
  rw [D.eH5 (hu.comp x hf),
    D'.eH5 hu, aeF,
    LinearMap.trace_comp_comm']
  congr 1
  ext v
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    hinv.self_of_nhds.self_apply_inverse]
end PoincareMT.aO
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [T3Space M] [PreconnectedSpace M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  (g : RiemannianMetric n M) {γ : ℝ → M}
theorem sVt
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|)
    {t : ℝ} (ht : 0 ≤ t) (x : M) :
    |g.aQY γ t x| ≤ (g.edist (γ 0) x).toReal := by
  refine abs_le.mpr ⟨?_, g.nXn hγ t x⟩
  simpa only [aQY, zero_sub] using g.nXm hγ x ht
variable [Qi M] [Qs M]
theorem sVu
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|)
    {ψ : M → ℝ} (hψ : Qh ψ) (hc : Qk ψ) :
    Tendsto (fun t : ℝ => ∫ x, g.aQY γ t x * ψ x ∂g.e6)
      atTop (𝓝 (∫ x, g.aiH γ x * ψ x ∂g.e6)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => (g.edist (γ 0) x).toReal * ‖ψ x‖)
  · exact Eventually.of_forall fun t =>
      ((g.kNB γ t).mul hψ).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (g.sVt hγ ht x)
        (norm_nonneg _)
  · exact ((g.aSv (γ 0)).mul hψ.norm).integrable_of_hasCompactSupport
      hc.norm.mul_left
  · exact Eventually.of_forall fun x => (g.ckk hγ x).mul_const (ψ x)
theorem sVv
    (D : aO g)
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|)
    {φ : M → ℝ} (hφ : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hc : Qk φ) :
    Tendsto (fun t : ℝ =>
      ∫ x, g.aQY γ t x * D.laplacian φ x ∂g.e6)
      atTop (𝓝 (∫ x, g.aiH γ x * D.laplacian φ x ∂g.e6)) :=
  g.sVu hγ (D.bir hφ)
    (hc.of_isClosed_subset (isClosed_tsupport _) (D.cyq φ))
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma jou
    (D : aO g) (hD : D.adt) (x : M)
    (a b c : Qb (𝓡 n) x) :
    ∑ i, D.j7 D.wX x
        ![g.orthonormalBasis x i, a, g.orthonormalBasis x i, c, b] =
      D.j7 D.v9 x ![b, a, c] -
        D.j7 D.v9 x ![c, a, b] := by
  let e := g.orthonormalBasis x
  have hpoint (i : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
      D.j7 D.wX x
          ![e i, a, e i, c, b] =
        D.j7 D.wX x
          ![b, a, e i, c, e i] -
          D.j7 D.wX x
            ![c, a, e i, b, e i] := by
    let K := fun (u a b c d : Qb (𝓡 n) x) ↦
      D.j7 D.wX x ![u, a, b, c, d]
    have hcyc := D.glE hD x
      (e i) a (e i) c b
    have aeZ9 := D.glE hD x
      (e i) c b a (e i)
    have hzero := D.dMu hD x
      a (e i) (e i) c b
    have fO := D.dMu hD x
      (e i) c b a (e i)
    have a1l := D.dMu hD x
      b a (e i) c (e i)
    have hlast := D.eHH hD x
      c a (e i) (e i) b
    have hpair := D.em6 hD x
      c (e i) b a (e i)
    have aT8 := D.em6 hD x
      b (e i) c a (e i)
    have ae0a := D.em6 hD x
      (e i) (e i) a c b
    have kVM := D.eHH hD x
      (e i) c b (e i) a
    have ae0b := D.dMu hD x
      c b (e i) a (e i)
    have ae0c := D.eHH hD x
      b a (e i) (e i) c
    linarith
  change (∑ i, D.j7 D.wX x
      ![e i, a, e i, c, b]) = _
  simp_rw [hpoint]
  have tzK := D.fDj hD x b a c
  have tzL := D.fDj hD x c a b
  have tzM : D.j7 D.v9 x ![b, a, c] =
      ∑ i, D.j7 D.wX x ![b, a, e i, c, e i] := by
    simpa [e] using tzK
  have tzN : D.j7 D.v9 x ![c, a, b] =
      ∑ i, D.j7 D.wX x ![c, a, e i, b, e i] := by
    simpa [e] using tzL
  rw [Finset.sum_sub_distrib, ← tzM, ← tzN]
lemma oc4
    (D : aO g) {k : ℕ}
    {A : r6 n M (k + 1)}
    (hA : vX A) (x : M)
    (a : Qb (𝓡 n) x) (v : Fin k → Qb (𝓡 n) x) :
    ∑ i, A x (Fin.cons (D.curvature x a (g.orthonormalBasis x i)
      (g.orthonormalBasis x i)) v) =
    ∑ j, D.e4 x a (g.orthonormalBasis x j) *
        A x (Fin.cons (g.orthonormalBasis x j) v) := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let e := g.orthonormalBasis x
  obtain ⟨B, hB⟩ := hA.1 x
  have hterm (i : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
      A x (Fin.cons (D.curvature x a (e i) (e i)) v) =
        ∑ j, (g.inner x (D.curvature x a (e i) (e i)) (e j)) *
          A x (Fin.cons (e j) v) := by
    let L := B.toLinearMap (Fin.cons (0 : Qb (𝓡 n) x) v) 0
    have hL (q : Qb (𝓡 n) x) : B (Fin.cons q v) = L q := by
      simp only [L, MultilinearMap.toLinearMap_apply]
      congr 1
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp
    have he := congrArg L (e.sum_repr' (D.curvature x a (e i) (e i)))
    simp only [map_sum, map_smul, smul_eq_mul] at he
    change (∑ j, (g.inner x (e j) (D.curvature x a (e i) (e i))) * L (e j)) =
      L (D.curvature x a (e i) (e i)) at he
    have hsymm (u w : Qb (𝓡 n) x) : g.inner x u w = g.inner x w u := by
      change inner ℝ u w = inner ℝ w u
      exact real_inner_comm _ _
    have hcoef : (∑ j, (g.inner x (e j) (D.curvature x a (e i) (e i))) * L (e j)) =
        ∑ j, (g.inner x (D.curvature x a (e i) (e i)) (e j)) * L (e j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hsymm]
    rw [hcoef] at he
    simp_rw [hB, hL]
    change L (D.curvature x a (e i) (e i)) =
      ∑ j, (g.inner x (D.curvature x a (e i) (e i)) (e j)) * L (e j)
    simpa only [hL] using he.symm
  change (∑ i, A x (Fin.cons (D.curvature x a (e i) (e i)) v)) = _
  simp_rw [hterm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.sum_mul]
  congr 1
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma epn (D : aO g)
    {k : ℕ} {T : r6 n M k} (hT : vX T)
    (x : M) (v : Fin k → Qb (𝓡 n) x) (i : Fin k)
    (a b c : Qb (𝓡 n) x) :
    T x (Function.update v i (D.curvature x a b c)) =
      ∑ j, D.jW x a b (g.orthonormalBasis x j) c *
        T x (Function.update v i (g.orthonormalBasis x j)) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨A, hA⟩ := hT.1 x
  let L := A.toLinearMap v i
  have hL (w : Qb (𝓡 n) x) : L w = T x (Function.update v i w) :=
    (hA _).symm
  have h := congrArg L ((g.orthonormalBasis x).sum_repr' (D.curvature x a b c))
  simp only [map_sum, map_smul, smul_eq_mul] at h
  simp only [hL] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm]
  rfl
private lemma oc5 (D : aO g)
    {T : r6 n M 2} (hT : vX T) :
    let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective ![2, 3, 0, 4, 1, 5] (by decide)
    g.ak7 (fun y z => tensorProduct D.wX T y (z ∘ σ)) =
      fun y z => T y ![D.curvature y (z 0) (z 1) (z 2), z 3] := by
  dsimp only
  funext y z
  have h := D.epn hT y ![z 2, z 3] 0 (z 0) (z 1) (z 2)
  have hu (w : Qb (𝓡 n) y) : Function.update ![z 2, z 3] 0 w = ![w, z 3] := by
    ext i
    fin_cases i <;> simp
  simp only [hu] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective ![2, 3, 0, 4, 1, 5] (by decide)
  have hz : (Fin.cons (g.orthonormalBasis y i)
      (Fin.cons (g.orthonormalBasis y i) z)) ∘ σ =
      ![z 0, z 1, g.orthonormalBasis y i, z 2, g.orthonormalBasis y i, z 3] := by
    ext j
    fin_cases j <;> rfl
  change tensorProduct D.wX T y
    ((Fin.cons (g.orthonormalBasis y i) (Fin.cons (g.orthonormalBasis y i) z)) ∘ σ) = _
  rw [hz]
  change D.jW y (z 0) (z 1) (g.orthonormalBasis y i) (z 2) *
    T y (fun j => ![z 0, z 1, g.orthonormalBasis y i, z 2,
      g.orthonormalBasis y i, z 3] (Fin.natAdd 4 j)) = _
  congr 1
  congr 1
  ext j
  fin_cases j <;> rfl
lemma oc6
    (D : aO g) (hD : D.adt)
    {T : r6 n M 2} (hT : vX T)
    (x : M) (p a b c d : Qb (𝓡 n) x) :
    D.j7 (fun y z =>
        T y ![D.curvature y (z 0) (z 1) (z 2), z 3]) x ![p, a, b, c, d] =
      ∑ i, (D.j7 D.wX x
          ![p, a, b, g.orthonormalBasis x i, c] * T x ![g.orthonormalBasis x i, d] +
        D.jW x a b (g.orthonormalBasis x i) c *
          D.j7 T x ![p, g.orthonormalBasis x i, d]) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective ![2, 3, 0, 4, 1, 5] (by decide)
  have hP := bHX hD.1 hT
  rw [← D.oc5 hT]
  have htrace := D.cq1 (hP.perm σ) x p ![a, b, c, d]
  simp only [Matrix.Fin.cons_vecCons] at htrace
  rw [htrace]
  apply Finset.sum_congr rfl
  intro i _
  rw [D.bpY]
  have heq : Fin.cons p (fun j : Fin 6 =>
      ![p, g.orthonormalBasis x i, g.orthonormalBasis x i, a, b, c, d]
        (σ j).succ) = ![p, a, b, g.orthonormalBasis x i, c, g.orthonormalBasis x i, d] := by
    ext j
    fin_cases j <;> rfl
  change D.j7 (tensorProduct D.wX T) x
      (Fin.cons p (fun j =>
        ![p, g.orthonormalBasis x i, g.orthonormalBasis x i, a, b, c, d] (σ j).succ)) = _
  rw [heq]
  have hp := D.cO7 hD.1 hT x p
    ![a, b, g.orthonormalBasis x i, c, g.orthonormalBasis x i, d]
  simp only [Matrix.Fin.cons_vecCons] at hp
  rw [hp]
  congr 1
  · congr 1
    congr 1
    ext j
    fin_cases j <;> rfl
  · congr 1
    congr 1
    ext j
    fin_cases j <;> rfl
private lemma oc7
    (D : aO g) (hD : D.adt)
    {T : r6 n M 2} (hT : vX T) :
    vX (fun y (z : Fin 4 → Qb (𝓡 n) y) =>
      T y ![D.curvature y (z 0) (z 1) (z 2), z 3]) := by
  rw [← D.oc5 hT]
  exact ((bHX hD.1 hT).perm _).ak7
private lemma oc8 (D : aO g)
    (T : r6 n M 2) :
    (fun y (z : Fin 4 → Qb (𝓡 n) y) =>
      T y ![z 2, D.curvature y (z 0) (z 1) (z 3)]) =
      fun y z => (fun (w : Fin 4 → Qb (𝓡 n) y) =>
        (fun v => T y (v ∘ Equiv.swap 0 1))
          ![D.curvature y (w 0) (w 1) (w 2), w 3]) (z ∘ Equiv.swap 2 3) := by
  funext y z
  congr 1
  ext i
  fin_cases i <;> simp [Equiv.swap_apply_def]
lemma tzR
    (D : aO g) (hD : D.adt)
    {T : r6 n M 2} (hT : vX T)
    (x : M) (p a b c d : Qb (𝓡 n) x) :
    D.j7 (fun y z =>
        T y ![z 2, D.curvature y (z 0) (z 1) (z 3)]) x ![p, a, b, c, d] =
      ∑ i, (D.j7 D.wX x
          ![p, a, b, g.orthonormalBasis x i, d] * T x ![c, g.orthonormalBasis x i] +
        D.jW x a b (g.orthonormalBasis x i) d *
          D.j7 T x ![p, c, g.orthonormalBasis x i]) := by
  let U : r6 n M 2 := fun y z => T y (z ∘ Equiv.swap 0 1)
  let L : r6 n M 4 := fun y z =>
    U y ![D.curvature y (z 0) (z 1) (z 2), z 3]
  have hs : Fin.cons p (fun i : Fin 4 => ![p, a, b, c, d] ((Equiv.swap 2 3 i).succ)) =
      ![p, a, b, d, c] := by
    ext i
    fin_cases i <;> simp [Equiv.swap_apply_def] <;> rfl
  rw [D.oc8 T]
  change D.j7 (fun y z => L y (z ∘ Equiv.swap 2 3)) x
    ![p, a, b, c, d] = _
  rw [D.bpY]
  change D.j7 (fun y z =>
      U y ![D.curvature y (z 0) (z 1) (z 2), z 3]) x
      (Fin.cons p (fun i => ![p, a, b, c, d] ((Equiv.swap 2 3 i).succ))) = _
  rw [hs, D.oc6 hD (hT.perm (Equiv.swap 0 1))]
  apply Finset.sum_congr rfl
  intro i _
  have hU : U x ![g.orthonormalBasis x i, c] = T x ![c, g.orthonormalBasis x i] := by
    change T x (![g.orthonormalBasis x i, c] ∘ Equiv.swap 0 1) = _
    congr 1
    ext j
    fin_cases j <;> simp [U, Equiv.swap_apply_def]
  have hDU : D.j7 U x ![p, g.orthonormalBasis x i, c] =
      D.j7 T x ![p, c, g.orthonormalBasis x i] := by
    rw [show U = (fun y z => T y (z ∘ Equiv.swap 0 1)) from rfl,
      D.bpY]
    congr 1
    ext j
    fin_cases j <;> simp [Equiv.swap_apply_def] <;> rfl
  change _ * U x ![g.orthonormalBasis x i, c] +
    _ * D.j7 U x ![p, g.orthonormalBasis x i, c] = _
  rw [hU, hDU]
lemma tzQ
    (D : aO g) (hD : D.adt)
    {T : r6 n M 2} (hT : vX T)
    (x : M) (p a b c d : Qb (𝓡 n) x) :
    D.j7 (fun y z =>
        T y ![D.curvature y (z 0) (z 1) (z 2), z 3] +
          T y ![z 2, D.curvature y (z 0) (z 1) (z 3)]) x ![p, a, b, c, d] =
      ∑ i, (D.j7 D.wX x
          ![p, a, b, g.orthonormalBasis x i, c] * T x ![g.orthonormalBasis x i, d] +
        D.jW x a b (g.orthonormalBasis x i) c *
          D.j7 T x ![p, g.orthonormalBasis x i, d] +
        D.j7 D.wX x
          ![p, a, b, g.orthonormalBasis x i, d] * T x ![c, g.orthonormalBasis x i] +
        D.jW x a b (g.orthonormalBasis x i) d *
          D.j7 T x ![p, c, g.orthonormalBasis x i]) := by
  have hR : vX (fun y (z : Fin 4 → Qb (𝓡 n) y) =>
      T y ![z 2, D.curvature y (z 0) (z 1) (z 3)]) := by
    rw [D.oc8 T]
    exact (D.oc7 hD (hT.perm (Equiv.swap 0 1))).perm (Equiv.swap 2 3)
  rw [D.crw (D.oc7 hD hT) hR]
  dsimp only
  rw [D.oc6 hD hT,
    D.tzR hD hT]
  simp only [Finset.sum_add_distrib]
  ring
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private lemma ody (D : aO g)
    (T : r6 n M 3) :
    (fun y (z : Fin 3 → Qb (𝓡 n) y) =>
      ∑ i, ∑ j, D.jW y (z 0) (g.orthonormalBasis y i) (z 1)
        (g.orthonormalBasis y j) * T y ![g.orthonormalBasis y i, g.orthonormalBasis y j, z 2]) =
    g.ak7 (g.ak7 (fun y z => tensorProduct D.wX T y
      (z ∘ (Equiv.ofBijective ![4, 0, 5, 2, 1, 3, 6] (by decide))))) := by
  funext y z
  symm
  let e := g.orthonormalBasis y
  let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective ![4, 0, 5, 2, 1, 3, 6] (by decide)
  simp only [RiemannianMetric.ak7]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hz : (Fin.cons (e i) (Fin.cons (e i) (Fin.cons (e j) (Fin.cons (e j) z))) :
      Fin 7 → Qb (𝓡 n) y) ∘ σ =
      ![z 0, e i, z 1, e j, e i, e j, z 2] := by ext q; fin_cases q <;> rfl
  change tensorProduct D.wX T y
    ((Fin.cons (e i) (Fin.cons (e i) (Fin.cons (e j) (Fin.cons (e j) z))) :
      Fin 7 → Qb (𝓡 n) y) ∘ σ) = _
  rw [hz]
  change D.jW y (z 0) (e i) (z 1) (e j) *
    T y (fun q => ![z 0, e i, z 1, e j, e i, e j, z 2] (Fin.natAdd 4 q)) = _
  congr 1
  congr 1
  ext q; fin_cases q <;> rfl
lemma kWb
    (D : aO g) (hD : D.adt)
    {T : r6 n M 3} (hT : vX T) :
    vX (fun y (z : Fin 3 → Qb (𝓡 n) y) =>
      ∑ i, ∑ j, D.jW y (z 0) (g.orthonormalBasis y i) (z 1)
        (g.orthonormalBasis y j) * T y ![g.orthonormalBasis y i, g.orthonormalBasis y j, z 2]) := by
  rw [D.ody]
  exact ((bHX hD.1 hT).perm _).ak7.ak7
lemma kWc
    (D : aO g) (hD : D.adt)
    {T : r6 n M 3} (hT : vX T)
    (x : M) (p a b c : Qb (𝓡 n) x) :
    let e := g.orthonormalBasis x
    D.j7 (fun y z =>
      ∑ i, ∑ j, D.jW y (z 0) (g.orthonormalBasis y i) (z 1)
        (g.orthonormalBasis y j) * T y ![g.orthonormalBasis y i, g.orthonormalBasis y j, z 2])
      x ![p, a, b, c] =
      ∑ i, ∑ j, (D.j7 D.wX x ![p, a, e i, b, e j] *
        T x ![e i, e j, c] + D.jW x a (e i) b (e j) *
        D.j7 T x ![p, e i, e j, c]) := by
  let e := g.orthonormalBasis x
  let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective ![4, 0, 5, 2, 1, 3, 6] (by decide)
  let S := fun y z => tensorProduct D.wX T y (z ∘ σ)
  have hS : vX S := (bHX hD.1 hT).perm σ
  rw [D.ody]
  have h := D.jkB hS x p ![a, b, c]
  simp only [Matrix.Fin.cons_vecCons] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change D.j7 S x ![p, e i, e i, e j, e j, a, b, c] = _
  dsimp only [S]
  rw [D.bpY]
  have hz : Fin.cons p (fun q : Fin 7 => ![p, e i, e i, e j, e j, a, b, c] (σ q).succ) =
      ![p, a, e i, b, e j, e i, e j, c] := by ext q; fin_cases q <;> rfl
  change D.j7 (tensorProduct D.wX T) x
    (Fin.cons p (fun q : Fin 7 => ![p, e i, e i, e j, e j, a, b, c] (σ q).succ)) = _
  rw [hz]
  have hp := D.cO7 hD.1 hT x p ![a, e i, b, e j, e i, e j, c]
  simp only [Matrix.Fin.cons_vecCons] at hp
  rw [hp]
  have hv₁ : (fun q : Fin 4 => ![a, e i, b, e j, e i, e j, c] (Fin.castAdd 3 q)) =
      ![a, e i, b, e j] := by ext q; fin_cases q <;> rfl
  have hv₂ : (fun q : Fin 3 => ![a, e i, b, e j, e i, e j, c] (Fin.natAdd 4 q)) =
      ![e i, e j, c] := by ext q; fin_cases q <;> rfl
  rw [hv₁, hv₂]
  rfl
private lemma odz (D : aO g)
    (T : r6 n M 3) :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    (fun y (z : Fin 3 → Qb (𝓡 n) y) =>
      ∑ i, ∑ j, D.jW y (z 0) (g.orthonormalBasis y i) (z 2)
        (g.orthonormalBasis y j) * T y ![g.orthonormalBasis y i, z 1, g.orthonormalBasis y j]) =
    (fun y z => (fun w => ∑ i, ∑ j, D.jW y (w 0) (g.orthonormalBasis y i) (w 1)
      (g.orthonormalBasis y j) * T y (![g.orthonormalBasis y i, g.orthonormalBasis y j, w 2] ∘ σ))
        (z ∘ σ)) := by
  dsimp only
  funext y z
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  norm_num
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  congr 1
  ext q
  fin_cases q <;> norm_num [Equiv.swap_apply_def] <;> rfl
lemma tAX
    (D : aO g) (hD : D.adt)
    {T : r6 n M 3} (hT : vX T) :
    vX (fun y (z : Fin 3 → Qb (𝓡 n) y) =>
      ∑ i, ∑ j, D.jW y (z 0) (g.orthonormalBasis y i) (z 2)
        (g.orthonormalBasis y j) * T y ![g.orthonormalBasis y i, z 1, g.orthonormalBasis y j]) := by
  rw [D.odz]
  exact (D.kWb hD (hT.perm (Equiv.swap 1 2))).perm
    (Equiv.swap 1 2)
lemma tAY
    (D : aO g) (hD : D.adt)
    {T : r6 n M 3} (hT : vX T)
    (x : M) (p a b c : Qb (𝓡 n) x) :
    let e := g.orthonormalBasis x
    D.j7 (fun y z =>
      ∑ i, ∑ j, D.jW y (z 0) (g.orthonormalBasis y i) (z 2)
        (g.orthonormalBasis y j) * T y ![g.orthonormalBasis y i, z 1, g.orthonormalBasis y j])
      x ![p, a, b, c] =
      ∑ i, ∑ j, (D.j7 D.wX x ![p, a, e i, c, e j] *
        T x ![e i, b, e j] + D.jW x a (e i) c (e j) *
        D.j7 T x ![p, e i, b, e j]) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let S : r6 n M 3 := fun y w =>
    ∑ i, ∑ j, D.jW y (w 0) (g.orthonormalBasis y i) (w 1)
      (g.orthonormalBasis y j) * T y (![g.orthonormalBasis y i, g.orthonormalBasis y j, w 2] ∘ σ)
  have hσ (v w z : Qb (𝓡 n) x) : ![v, w, z] ∘ σ = ![v, z, w] := by
    ext q; fin_cases q <;> simp [σ, Equiv.swap_apply_def]
  have hdσ (v w z : Qb (𝓡 n) x) :
      Fin.cons p (fun q : Fin 3 => ![p, v, w, z] (σ q).succ) = ![p, v, z, w] := by
    ext q; fin_cases q <;> simp [σ, Fin.cons, Equiv.swap_apply_def] <;> rfl
  rw [D.odz]
  change D.j7 (fun y z => S y (z ∘ σ)) x ![p, a, b, c] = _
  rw [D.bpY]
  change D.j7 _ x
    (Fin.cons p (fun q : Fin 3 => ![p, a, b, c] (σ q).succ)) = _
  rw [hdσ, D.kWc hD (hT.perm σ)]
  simp_rw [hσ, D.bpY]
  simp only [Matrix.cons_val_zero]
  simp_rw [hdσ]
private lemma odA (D : aO g)
    (T : r6 n M 3) :
    let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective ![1, 2, 0] (by decide)
    let τ : Equiv.Perm (Fin 3) := Equiv.ofBijective ![2, 0, 1] (by decide)
    (fun y (z : Fin 3 → Qb (𝓡 n) y) =>
      ∑ i, ∑ j, D.jW y (z 1) (g.orthonormalBasis y i) (z 2)
        (g.orthonormalBasis y j) * T y ![z 0, g.orthonormalBasis y i, g.orthonormalBasis y j]) =
    (fun y z => (fun w => ∑ i, ∑ j, D.jW y (w 0) (g.orthonormalBasis y i) (w 1)
      (g.orthonormalBasis y j) * T y (![g.orthonormalBasis y i, g.orthonormalBasis y j, w 2] ∘ τ))
        (z ∘ σ)) := by
  dsimp only
  funext y z
  simp only [Function.comp_apply, Equiv.coe_ofBijective,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  congr 1
  ext q
  fin_cases q <;> simp
lemma tAZ
    (D : aO g) (hD : D.adt)
    {T : r6 n M 3} (hT : vX T) :
    vX (fun y (z : Fin 3 → Qb (𝓡 n) y) =>
      ∑ i, ∑ j, D.jW y (z 1) (g.orthonormalBasis y i) (z 2)
        (g.orthonormalBasis y j) * T y ![z 0, g.orthonormalBasis y i, g.orthonormalBasis y j]) := by
  rw [D.odA]
  exact (D.kWb hD (hT.perm _)).perm _
lemma tA0
    (D : aO g) (hD : D.adt)
    {T : r6 n M 3} (hT : vX T)
    (x : M) (p a b c : Qb (𝓡 n) x) :
    let e := g.orthonormalBasis x
    D.j7 (fun y z =>
      ∑ i, ∑ j, D.jW y (z 1) (g.orthonormalBasis y i) (z 2)
        (g.orthonormalBasis y j) * T y ![z 0, g.orthonormalBasis y i, g.orthonormalBasis y j])
      x ![p, a, b, c] =
      ∑ i, ∑ j, (D.j7 D.wX x ![p, b, e i, c, e j] *
        T x ![a, e i, e j] + D.jW x b (e i) c (e j) *
        D.j7 T x ![p, a, e i, e j]) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective ![1, 2, 0] (by decide)
  let τ : Equiv.Perm (Fin 3) := Equiv.ofBijective ![2, 0, 1] (by decide)
  let S : r6 n M 3 := fun y w =>
    ∑ i, ∑ j, D.jW y (w 0) (g.orthonormalBasis y i) (w 1)
      (g.orthonormalBasis y j) * T y (![g.orthonormalBasis y i, g.orthonormalBasis y j, w 2] ∘ τ)
  have hτ (v w z : Qb (𝓡 n) x) : ![v, w, z] ∘ τ = ![z, v, w] := by
    ext q; fin_cases q <;> simp [τ]
  have hdσ (v w z : Qb (𝓡 n) x) :
      Fin.cons p (fun q : Fin 3 => ![p, v, w, z] (σ q).succ) = ![p, w, z, v] := by
    ext q; fin_cases q <;> simp [σ, Fin.cons] <;> rfl
  have hdτ (v w z : Qb (𝓡 n) x) :
      Fin.cons p (fun q : Fin 3 => ![p, v, w, z] (τ q).succ) = ![p, z, v, w] := by
    ext q; fin_cases q <;> simp [τ, Fin.cons] <;> rfl
  rw [D.odA]
  change D.j7 (fun y z => S y (z ∘ σ)) x ![p, a, b, c] = _
  rw [D.bpY]
  change D.j7 _ x
    (Fin.cons p (fun q : Fin 3 => ![p, a, b, c] (σ q).succ)) = _
  rw [hdσ, D.kWc hD (hT.perm τ)]
  simp_rw [hτ, D.bpY]
  simp only [Matrix.cons_val_zero]
  simp_rw [hdτ]
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
private noncomputable def fcr : Equiv.Perm (Fin 7) :=
  Equiv.ofBijective ![0, 2, 1, 4, 5, 6, 3] (by decide)
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private lemma odx
    (A : r6 n M 2) (T : r6 n M 5) :
    (fun y (z : Fin 3 → Qb (𝓡 n) y) =>
      ∑ i, ∑ j, A y ![g.orthonormalBasis y i, g.orthonormalBasis y j] *
        T y ![g.orthonormalBasis y i, z 0, z 1, z 2, g.orthonormalBasis y j]) =
    g.ak7 (g.ak7 (fun y z => tensorProduct A T y
      (z ∘ (fcr)))) := by
  funext y z
  symm
  let e := g.orthonormalBasis y
  let σ : Equiv.Perm (Fin 7) := fcr
  simp only [RiemannianMetric.ak7]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hz : (Fin.cons (e i) (Fin.cons (e i) (Fin.cons (e j) (Fin.cons (e j) z))) :
      Fin 7 → Qb (𝓡 n) y) ∘ σ =
      ![e i, e j, e i, z 0, z 1, z 2, e j] := by ext q; fin_cases q <;> rfl
  change tensorProduct A T y
    ((Fin.cons (e i) (Fin.cons (e i) (Fin.cons (e j) (Fin.cons (e j) z))) :
      Fin 7 → Qb (𝓡 n) y) ∘ σ) = _
  rw [hz]
  rw [tensorProduct_apply]
  have hA : (fun q : Fin 2 => ![e i, e j, e i, z 0, z 1, z 2, e j] (Fin.castAdd 5 q)) =
      ![e i, e j] := by ext q; fin_cases q <;> rfl
  have hT : (fun q : Fin 5 => ![e i, e j, e i, z 0, z 1, z 2, e j] (Fin.natAdd 2 q)) =
      ![e i, z 0, z 1, z 2, e j] := by ext q; fin_cases q <;> rfl
  rw [hA, hT]
lemma tAR
    (_D : aO g) {A : r6 n M 2}
    {T : r6 n M 5} (hA : vX A)
    (hT : vX T) :
    vX (fun y (z : Fin 3 → Qb (𝓡 n) y) =>
      ∑ i, ∑ j, A y ![g.orthonormalBasis y i, g.orthonormalBasis y j] *
        T y ![g.orthonormalBasis y i, z 0, z 1, z 2, g.orthonormalBasis y j]) := by
  rw [odx (g := g) A T]
  exact ((bHX hA hT).perm _).ak7.ak7
private lemma tAS
    (D : aO g) {A : r6 n M 2}
    {T : r6 n M 5} (hA : vX A)
    (hT : vX T) (x : M) (p q r a b c : Qb (𝓡 n) x) :
    D.j7 (tensorProduct A T) x ![p, q, r, q, a, b, c, r] =
      D.j7 A x ![p, q, r] * T x ![q, a, b, c, r] +
      A x ![q, r] * D.j7 T x ![p, q, a, b, c, r] := by
  have hp := D.cO7 hA hT x p ![q, r, q, a, b, c, r]
  have hv₁ : (fun j : Fin 2 => ![q, r, q, a, b, c, r] (Fin.castAdd 5 j)) =
      ![q, r] := by ext j; fin_cases j <;> rfl
  have hv₂ : (fun j : Fin 5 => ![q, r, q, a, b, c, r] (Fin.natAdd 2 j)) =
      ![q, a, b, c, r] := by ext j; fin_cases j <;> rfl
  simpa only [hv₁, hv₂, Matrix.Fin.cons_vecCons] using hp
private lemma tAT {V : Type*} (p q r a b c : V) :
    Fin.cons (![p, q, q, r, r, a, b, c] 0)
      (fun j : Fin 7 => ![p, q, q, r, r, a, b, c] (fcr j).succ) =
      ![p, q, r, q, a, b, c, r] := by
  ext j
  fin_cases j <;> simp [fcr, Fin.cons] <;> rfl
private lemma tAU
    (D : aO g) (U : r6 n M 7)
    (x : M) (p q r a b c : Qb (𝓡 n) x) :
    D.j7 (fun y z => U y (z ∘ fcr)) x
      ![p, q, q, r, r, a, b, c] =
      D.j7 U x ![p, q, r, q, a, b, c, r] := by
  exact (D.bpY U fcr x
    ![p, q, q, r, r, a, b, c]).trans
      (congrArg (D.j7 U x) (tAT p q r a b c))
private lemma tAV
    (D : aO g) {A : r6 n M 2}
    {T : r6 n M 5} (hA : vX A)
    (hT : vX T) (x : M) (p q r a b c : Qb (𝓡 n) x) :
    let σ : Equiv.Perm (Fin 7) := fcr
    D.j7 (fun y z => tensorProduct A T y (z ∘ σ)) x
      ![p, q, q, r, r, a, b, c] =
      D.j7 A x ![p, q, r] * T x ![q, a, b, c, r] +
      A x ![q, r] * D.j7 T x ![p, q, a, b, c, r] := by
  exact (D.tAU (tensorProduct A T) x p q r a b c).trans
    (D.tAS hA hT x p q r a b c)
lemma tAW
    (D : aO g) {A : r6 n M 2}
    {T : r6 n M 5} (hA : vX A)
    (hT : vX T)
    (x : M) (p a b c : Qb (𝓡 n) x) :
    let e := g.orthonormalBasis x
    D.j7 (fun y z =>
      ∑ i, ∑ j, A y ![g.orthonormalBasis y i, g.orthonormalBasis y j] *
        T y ![g.orthonormalBasis y i, z 0, z 1, z 2, g.orthonormalBasis y j]) x ![p, a, b, c] =
      ∑ i, ∑ j, (D.j7 A x ![p, e i, e j] *
        T x ![e i, a, b, c, e j] + A x ![e i, e j] *
        D.j7 T x ![p, e i, a, b, c, e j]) := by
  let σ : Equiv.Perm (Fin 7) := fcr
  let S := fun y z => tensorProduct A T y (z ∘ σ)
  have hS : vX S := (bHX hA hT).perm σ
  rw [odx (g := g) A T]
  have h := D.jkB hS x p ![a, b, c]
  simp only [Matrix.Fin.cons_vecCons] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact D.tAV hA hT x p
    (g.orthonormalBasis x i) (g.orthonormalBasis x j) a b c
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private noncomputable def kWa : Equiv.Perm (Fin 7) :=
  Equiv.ofBijective ![1, 2, 3, 4, 0, 5, 6] (by decide)
private lemma tAM (D : aO g)
    {S : r6 n M 4} {T : r6 n M 2}
    (hS : vX S) (hT : vX T) :
    D.j7 (tensorProduct S T) = fun x v =>
      tensorProduct (D.j7 S) T x v +
      tensorProduct S (D.j7 T) x (v ∘ kWa) := by
  funext x v
  have hv : v = Fin.cons (v 0) (fun i : Fin 6 => v i.succ) := by
    ext i
    fin_cases i <;> rfl
  conv_lhs => rw [hv]
  rw [D.cO7 hS hT]
  simp only [tensorProduct]
  congr 2 <;> congr 1 <;> ext i <;> fin_cases i <;> rfl
lemma tAN
    (D : aO g)
    {S : r6 n M 4} {T : r6 n M 2}
    (hS : vX S) (hT : vX T)
    (hDS : vX (D.j7 S))
    (hDT : vX (D.j7 T))
    (x : M) (u w a b c d e f : Qb (𝓡 n) x) :
    D.aaC (tensorProduct S T) 2 x ![u,w,a,b,c,d,e,f] =
      D.aaC S 2 x ![u,w,a,b,c,d] * T x ![e,f] +
      D.j7 S x ![w,a,b,c,d] *
        D.j7 T x ![u,e,f] +
      (D.j7 S x ![u,a,b,c,d] *
        D.j7 T x ![w,e,f] +
      S x ![a,b,c,d] * D.aaC T 2 x ![u,w,e,f]) := by
  simp only [aaC]
  rw [tAM D hS hT,
    D.crw (bHX hDS hT)
      ((bHX hS hDT).perm kWa)]
  dsimp only
  rw [D.bpY]
  have hv : Fin.cons (![u,w,a,b,c,d,e,f] 0)
      (fun i => ![u,w,a,b,c,d,e,f] (kWa i).succ) =
      ![u,a,b,c,d,w,e,f] := by
    ext i
    fin_cases i <;> rfl
  rw [hv]
  have h₁ := D.cO7 hDS hT x u ![w,a,b,c,d,e,f]
  have h₂ := D.cO7 hS hDT x u ![a,b,c,d,w,e,f]
  simp only [Matrix.Fin.cons_vecCons] at h₁ h₂
  rw [h₁, h₂]
  congr 2 <;> congr 1 <;> congr 1 <;> ext i <;> fin_cases i <;> rfl
lemma tAO
    (D : aO g)
    {S : r6 n M 4} {T : r6 n M 2}
    (hS : vX S) (hT : vX T)
    (hDS : vX (D.j7 S))
    (hDT : vX (D.j7 T))
    (x : M) (a b c d e f : Qb (𝓡 n) x) :
    D.agS (tensorProduct S T) x ![a,b,c,d,e,f] =
      D.agS S x ![a,b,c,d] * T x ![e,f] +
      S x ![a,b,c,d] * D.agS T x ![e,f] +
      2 * ∑ i, D.j7 S x ![g.orthonormalBasis x i,a,b,c,d] *
        D.j7 T x ![g.orthonormalBasis x i,e,f] := by
  simp only [agS, Matrix.Fin.cons_vecCons]
  simp_rw [D.tAN hS hT hDS hDT]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring
private def tAP {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (k + 1)) where
  toFun := Fin.cases 0 (fun i => (σ i).succ)
  invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
  left_inv := by intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv := by intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
lemma joE {k : ℕ} (D : aO g)
    (T : r6 n M k) (σ : Equiv.Perm (Fin k))
    (x : M) (v : Fin k → Qb (𝓡 n) x) :
    D.agS (fun y w => T y (w ∘ σ)) x v =
      D.agS T x (v ∘ σ) := by
  have hD : D.j7 (fun y w => T y (w ∘ σ)) =
      fun y w => D.j7 T y (w ∘ tAP σ) := by
    funext y w
    rw [D.bpY]
    congr 1
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  simp only [agS, aaC, hD]
  apply Finset.sum_congr rfl
  intro i hi
  rw [D.bpY]
  congr 1
  ext j
  refine Fin.cases ?_ (fun l => ?_) j
  · rfl
  · refine Fin.cases ?_ (fun q => ?_) l <;> rfl
end PoincareMT.aO
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
local instance (x : M) : FiniteDimensional ℝ (Qb (𝓡 n) x) := by
  unfold TangentSpace
  infer_instance
theorem tAl (D : aO g)
    {k : ℕ} {T : r6 n M k}
    (hT : vX T) (p : M)
    {x : M}
    (hx : x ∈ (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) p).baseSet)
    (u : Qb (𝓡 n) x)
    (a : Fin k → Qa ℝ (Fin n)) :
    D.j7 T x
      (Fin.cons u (fun i => aOj p (a i) x)) =
      mvfderiv (𝓡 n)
        (fun y => T y (fun i => aOj p (a i) y)) x u -
      ∑ i, T x (Function.update
        (fun j => aOj p (a j) x) i
        (D.connection (aOj p (a i)) x u)) := by
  apply D.ceT hT
  intro i
  exact (epo p (a i) hx).mdifferentiableAt (by simp)
theorem tAm (D : aO g)
    {k : ℕ} {T : r6 n M k}
    (hT : vX T) (p : M)
    {x : M}
    (hx : x ∈ (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) p).baseSet)
    (u : Qb (𝓡 n) x)
    (a : Fin k → Qa ℝ (Fin n)) :
    D.j7 T x
      (Fin.cons u (fun i => aOj p (a i) x)) =
      fderiv ℝ
        (fun z => T ((extChartAt (𝓡 n) p).symm z)
          (fun i => aOj p (a i) ((extChartAt (𝓡 n) p).symm z)))
        (extChartAt (𝓡 n) p x)
        ((trivializationAt (Qa ℝ (Fin n))
          (Qb (𝓡 n)) p).continuousLinearMapAt ℝ x u) -
      ∑ i, T x (Function.update
        (fun j => aOj p (a j) x) i
        (D.connection (aOj p (a i)) x u)) := by
  rw [D.tAl hT p hx u a]
  congr 1
  apply gme p
  · simpa using hx
  · apply hT.hN6
    intro i
    exact (epo p (a i) hx).mdifferentiableAt (by simp)
lemma tAn (D : aO g) (p : M)
    {x : M}
    (hx : x ∈ (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) p).baseSet)
    (u v : Qa ℝ (Fin n)) :
    aOj p (D.bZ4 p x u v) x =
      D.connection (aOj p v) x (aOj p u x) := by
  rw [D.goo p hx]
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p
  exact e.symmL_continuousLinearMapAt hx _
def bSb {k : ℕ} (p : M) (T : r6 n M k)
    (x : M) (a : Fin k → Qa ℝ (Fin n)) : ℝ :=
  T x (fun i => aOj p (a i) x)
theorem jjO (D : aO g)
    {k : ℕ} {T : r6 n M k}
    (hT : vX T) (p : M)
    {x : M}
    (hx : x ∈ (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) p).baseSet)
    (u : Qa ℝ (Fin n)) (a : Fin k → Qa ℝ (Fin n)) :
    bSb p (D.j7 T) x (Fin.cons u a) =
      fderiv ℝ (fun z => bSb p T
        ((extChartAt (𝓡 n) p).symm z) a) (extChartAt (𝓡 n) p x) u -
        ∑ i, bSb p T x
          (Function.update a i (D.bZ4 p x u (a i))) := by
  have hcons : (fun i : Fin (k + 1) => aOj p
      ((Fin.cons u a : Fin (k + 1) → Qa ℝ (Fin n)) i) x) =
      Fin.cons (aOj p u x) (fun i => aOj p (a i) x) := by
    ext i
    cases i using Fin.cases <;> rfl
  have jU := odr p u hx
  have bVx : (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) p).continuousLinearMapAt ℝ x
      (aOj p u x) = u := jU
  unfold bSb
  rw [hcons, D.tAm hT p hx, bVx]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← D.tAn p hx]
  congr 1
  ext j
  by_cases h : j = i <;> simp [h, Function.update_of_ne]
end PoincareMT.aO
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {F : ald n X time I}
  {S : ∀ t : ℝ, aFQ F t}
structure fgt (D : arj F S) where
  connection : CovariantDerivative (gI n) (Qa ℝ (Fin n))
    F.Horizontal
  smooth : CovariantDerivative.ContMDiffCovariantDerivative connection ∞
  zrm : ∀ U : Set F.Point, IsOpen U →
    ContMDiffCovariantDerivativeOn (I := gI n) (V := F.Horizontal)
      (Qa ℝ (Fin n)) ∞ connection.toFun U
  llb : ∀ U : Set F.Point, IsOpen U →
    ∀ V : as6 F, aBV F V U →
      ∀ p ∈ U, connection V p = aYW D V p
  asE : ∀ U : Set F.Point, IsOpen U →
    ∀ V : as6 F, aBV F V U →
      ∀ p ∈ U, (connection V p (F.ajt p)).val =
        VectorField.mlieBracket (gI n)
          (show (q : F.Point) → TangentSpace (gI n) q from F.ajt)
          (a84 F V) p
  zrn : ∀ U : Set F.Point, IsOpen U →
    ∀ V : as6 F, aBV F V U →
      ∀ p ∈ U, ∀ v : F.Horizontal p,
        connection V p v.val = aUw D V p v
  oOJ : ∀ U : Set F.Point, IsOpen U →
    ∀ V W : as6 F,
      aBV F V U → aBV F W U →
      ∀ p ∈ U, ∀ Z : Qb (gI n) p,
        mvfderiv (gI n)
            (fun q : F.Point ↦ F.q8.inner q (V q) (W q)) p Z -
          F.q8.inner p (connection V p Z) (W p) -
          F.q8.inner p (V p) (connection W p Z) =
        (show ℝ from mfderiv (gI n) 𝓘(ℝ) F.rW p Z) *
          byf F p (V p) (W p)
structure dnn (D : arj F S) : Prop where
  zro : cC5 F (k := 2)
    (fun p v ↦ byf F p (v 0) (v 1))
  zrp : ∀ p : F.Point, ∀ u v : F.Horizontal p,
    byf F p u v = byf F p v u
  ijI : ∀ U : Set F.Point, IsOpen U →
    ∀ V W : as6 F,
      aBV F V U → aBV F W U →
      ∀ p ∈ U, byf F p (V p) (W p) =
        b6g F V W p
  zrq : ∀ U : Set F.Point, IsOpen U →
    ∀ V : as6 F, aBV F V U →
      ∀ p ∈ U, mfderiv (gI n) 𝓘(ℝ) F.rW p
        (VectorField.mlieBracket (gI n)
          (show (q : F.Point) → TangentSpace (gI n) q from F.ajt)
          (a84 F V) p) = 0
  zrr : cC5 F (k := 4)
    (fun p v ↦ byg D p (v 0) (v 1) (v 2) (v 3))
  e4_tensor : cC5 F (k := 2)
    (fun p v ↦ arB D p (v 0) (v 1))
  ena : ∀ p : F.Point, ∀ u v : F.Horizontal p,
    arB D p u v = arB D p v u
  bdO : Qg (gI n) 𝓘(ℝ) ∞ (afA D)
  zrs : Qg (gI n) 𝓘(ℝ) ∞ (cKL D)
  pZW : Qh (bfH D)
  dde : ∀ t : ℝ, (D.at1 t).adt
  zrt : ∀ D' : arj F S,
    ∀ p : F.Point, ∀ u v w z : F.Horizontal p,
      byg D p u v w z = byg D' p u v w z
  e4_choice : ∀ D' : arj F S,
    ∀ p : F.Point, ∀ u v : F.Horizontal p,
      arB D p u v = arB D' p u v
  zrv : ∀ D' : arj F S, ∀ p : F.Point,
    afA D p = afA D' p
  zrw : ∀ D' : arj F S, ∀ p : F.Point,
    bfH D p = bfH D' p
  zrx : ∀ D' : arj F S, ∀ p : F.Point,
    cKL D p = cKL D' p
  zry : ∀ D' : arj F S,
    a0G D ↔ a0G D'
  zrz : ∀ U : Set F.Point, IsOpen U →
    ∀ V : as6 F, aBV F V U →
      Qo (gI n)
        ((gI n).prod
          𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))) ∞
        (fun p : F.Point ↦ Bundle.TotalSpace.mk'
          (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
          (E := fun q : F.Point ↦ F.Horizontal q →L[ℝ] F.Horizontal q)
          p (aUw D V p)) U
  zrA : ∀ U : Set F.Point, IsOpen U →
    ∀ V W : as6 F,
      aBV F V U → aBV F W U →
      aBV F (fun p ↦ aUw D W p (V p)) U
  qlU : ∀ D' : arj F S,
    ∀ U : Set F.Point, IsOpen U →
      ∀ V : as6 F, aBV F V U →
        ∀ p ∈ U, aUw D V p =
          aUw D' V p
  zrB : ∀ D' : arj F S,
    ∀ U : Set F.Point, IsOpen U →
      ∀ V : as6 F, aBV F V U →
        ∀ p ∈ U, aYW D V p =
          aYW D' V p
  idw : Nonempty (fgt D)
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
noncomputable abbrev bDE (A : apE n X) (p : X) :
    Submodule ℝ (ahC n) :=
  letI := aHZ A
  bUp (n := n) A.time p
noncomputable def drL (A : apE n X) (b : A.alS)
    (q : aYg (A.box b)) : ahC n ≃L[ℝ] ahC n :=
  letI := aAo (A.box b).interval
  letI := aHZ A
  (deP A b).mfderivToContinuousLinearEquiv (by simp) q
theorem zqw (A : apE n X) (b : A.alS)
    (q : aYg (A.box b)) (v : ahC n) :
    letI := aHZ A
    mfderiv (gI n) 𝓘(ℝ) A.time ((A.box b).tol9 q)
        (drL A b q v) =
      (apO (A.box b).interval).aWs q.1 v.1 := by
  let := aAo (A.box b).interval
  let := aHZ A
  have hchain := mfderiv_comp_apply q
    ((j4y A ((A.box b).tol9 q)).mdifferentiableAt (by simp))
    (((deP A b).contMDiff q).mdifferentiableAt (by simp)) v
  have heq : A.time ∘ (A.box b).tol9 = (fun q : aYg (A.box b) ↦ q.1.val) :=
    funext (A.box b).edC
  rw [heq, mnQ] at hchain
  exact hchain.symm
noncomputable def bQq (A : apE n X) (b : A.alS)
    (p : X) (hp : p ∈ (arN (A.box b)).target) :
    Qa ℝ (Fin n) ≃L[ℝ] bDE A p := by
  letI := aHZ A
  let q := (arN (A.box b)).symm p
  refine qk9 (drL A b q)
    (mfderiv (gI n) 𝓘(ℝ) A.time p)
    ((apO (A.box b).interval).aWs q.1) ?_
  intro v
  have h := zqw A b q v
  rw [drM (A.box b) hp] at h
  exact h
theorem iGm (A : apE n X) (b : A.alS)
    (p : X) (hp : p ∈ (arN (A.box b)).target)
    (v : Qa ℝ (Fin n)) :
    (bQq A b p hp v).val =
      drL A b ((arN (A.box b)).symm p) (0, v) := rfl
theorem qli (A : apE n X) (b : A.alS)
    (p : X) (hp : p ∈ (arN (A.box b)).target) (v : bDE A p) :
    (bQq A b p hp).symm v =
      ((drL A b ((arN (A.box b)).symm p)).symm v.val).2 := rfl
noncomputable def iGl (A : apE n X) (p : X) :
    ahC n →L[ℝ] bDE A p :=
  letI := aHZ A
  j4L (G := ahC n)
    (mfderiv (gI n) 𝓘(ℝ) A.time p)
    (ezk A p) (qk1 A p)
theorem zpz (A : apE n X) (p : X)
    (v : ahC n) :
    letI := aHZ A
    (iGl A p v).val =
      v - (show ℝ from mfderiv (gI n) 𝓘(ℝ) A.time p v) •
        (show ahC n from ezk A p) := rfl
theorem zpA (A : apE n X) (p : X)
    (v : bDE A p) : iGl A p v.val = v := by
  apply zqx
theorem zpB (A : apE n X) (p : X)
    (v : ahC n) :
    letI := aHZ A
    v = (show ℝ from mfderiv (gI n) 𝓘(ℝ) A.time p v) •
      (show ahC n from ezk A p) +
      (iGl A p v).val := by
  apply zqy
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u v
open PoincareMT.Homothety
namespace PoincareMT.aNR
variable {n : ℕ} {X : Type u} [Qc X]
  {A : apE n X}
noncomputable def f2r (R : GeneralizedFlowCarrierConclusion A)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ) :
    cvL.{u, v} (aYh R Q hQ a) where
  cUh := cUh
  iGt _ _ _ := rfl
  qmd _ _ _ := rfl
  b7i := b7i
  eex _ _ _ _ _ _ := rfl
  j4S _ _ _ _ _ _ := rfl
  ccz := ccz
  iGu _ _ _ _ _ _ _ _ := rfl
  zsk _ _ _ _ _ _ _ _ := rfl
  mog _ _ _ _ _ _ := by
    apply gNr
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
noncomputable def ztw
    (P : bJN R Q hQ a) :
    qma P := by
  have hs : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  refine {
    linearEquiv := fun p ↦ ContinuousLinearEquiv.equivOfInverse
      ((1 / Real.sqrt Q : ℝ) • (P.horizontal p).toContinuousLinearMap)
      (Real.sqrt Q • (P.horizontal p).symm.toContinuousLinearMap)
      (by intro v; simp [smul_smul, hs])
      (by intro v; simp [smul_smul, hs])
    zsj := fun _ _ ↦ rfl
    inner_eq := ?_ }
  intro p v w
  change P.realization.e9.q8.inner p
    ((1 / Real.sqrt Q : ℝ) • P.horizontal p v)
    ((1 / Real.sqrt Q : ℝ) • P.horizontal p w) =
      R.e9.q8.inner p v w
  simp only [map_smul, smul_apply, smul_eq_mul, P.ahN, one_div]
  have jg : (Real.sqrt Q)⁻¹ * (Real.sqrt Q)⁻¹ * Q = 1 := by
    rw [dND Q hQ.le, inv_mul_cancel₀ hQ.ne']
  calc
    _ = ((Real.sqrt Q)⁻¹ * (Real.sqrt Q)⁻¹ * Q) *
        R.e9.q8.inner p v w := by ring
    _ = _ := by rw [jg, one_mul]
theorem j40
    (V : as6 R.e9) (U : Set R.e9.Point) :
    aBV (aYh R Q hQ a).realization.e9
      (deR (aYh R Q hQ a) V) U ↔
        aBV R.e9 V U := by
  let P := aYh R Q hQ a
  constructor
  · intro hV
    have h := P.qmm.comp_contMDiffOn hV
    change aBV R.e9
      (fun p ↦ (P.horizontal p).symm (P.horizontal p (V p))) U at h
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h
  · intro hV
    exact P.qml.comp_contMDiffOn hV
theorem j41
    (V : as6 R.e9) (p : R.e9.Point) :
    bqL (aYh R Q hQ a).realization.e9
      (deR (aYh R Q hQ a) V) p =
        (1 / Q : ℝ) • (aYh R Q hQ a).horizontal p
          (bqL R.e9 V p) := by
  let : Qd (ModelProd (EuclideanHalfSpace 1) (Qa ℝ (Fin n)))
      R.e9.Point := R.e9.chartedSpace
  let : Qe (gI n) ∞ R.e9.Point := R.e9.isManifold
  change (aLp R.e9 Q hQ a).aou p
    (VectorField.mlieBracket (gI n)
      ((1 / Q : ℝ) • R.e9.ajt)
      (a84 R.e9 V) p) = _
  rw [VectorField.mlieBracket_const_smul_left
    (R.e9.b1a.mdifferentiable (by simp) p), map_smul,
    fQD]
  rfl
theorem zty
    (V W : as6 R.e9) (p : R.e9.Point)
    (hV : Qj (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (fun q ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (E := R.e9.Horizontal) q (V q)) p)
    (hW : Qj (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (fun q ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (E := R.e9.Horizontal) q (W q)) p) :
    Qj (gI n) 𝓘(ℝ)
      (fun q ↦ R.e9.q8.inner q (V q) (W q)) p := by
  have ajC : Qj (gI n) ((gI n).prod 𝓘(ℝ))
      (fun q : R.e9.Point ↦ Bundle.TotalSpace.mk' ℝ
        (E := Bundle.Trivial R.e9.Point ℝ) q
        (R.e9.q8.inner q (V q) (W q))) p := by
    apply MDifferentiableAt.clm_bundle_apply₂
      (F₁ := Qa ℝ (Fin n)) (F₂ := Qa ℝ (Fin n))
    · exact R.e9.q8.contMDiff.mdifferentiableAt (by simp)
    · exact hV
    · exact hW
  simp only [mdifferentiableAt_totalSpace] at ajC
  exact ajC.2
end PoincareMT.aNR
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure aYj (C : l5.{u}) where
  projection : C.carrier → auS
  cSw : Qh projection
  dGF : Function.Surjective projection
  a12 : Qg (𝓡 3) (𝓡 1) ∞ projection
  dTl : ∀ b : auS, ∃ U : Set auS,
    IsOpen U ∧ b ∈ U ∧
      ∃ f : C.carrier → aZ × auS,
      ∃ g : aZ × auS → C.carrier,
        f '' (projection ⁻¹' U) = Set.univ ×ˢ U ∧
        Set.LeftInvOn g f (projection ⁻¹' U) ∧
        Set.LeftInvOn f g (Set.univ ×ˢ U) ∧
        Qo (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞ f (projection ⁻¹' U) ∧
        Qo ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ g (Set.univ ×ˢ U) ∧
        ∀ x ∈ projection ⁻¹' U, (f x).2 = projection x
structure a4J (C : l5.{u}) where
  metric : RiemannianMetric 3 C.carrier
  connection : aO metric
  compact : Qn (Set.univ : Set C.carrier)
  connected : IsConnected (Set.univ : Set C.carrier)
  round : aC7 metric connection
inductive iGH
  | awG
  | gNA
  | f2z
deriving DecidableEq
structure a8b (A B : l5.{u}) where
  a4D : ℕ
  piece : Fin a4D → l5.{u}
  dQu : ∀ i, Qn (Set.univ : Set (piece i).carrier)
  dGD : ∀ i, IsConnected (Set.univ : Set (piece i).carrier)
  kind : Fin a4D → iGH
  bA8 : Fin a4D → Set B.carrier
  awG : ∀ i, kind i = .awG →
    ak4 (piece i) B Set.univ (bA8 i)
  c3e : ∀ i, kind i = .awG →
    ∃ x : B.carrier, bA8 i = connectedComponent x
  ede : (⋃ i : {i // kind i = .awG}, bA8 i.1) = Set.univ
  fqy : ∀ i j, i ≠ j → kind i = .awG → kind j = .awG →
    Disjoint (bA8 i) (bA8 j)
  bundles : ∀ i, kind i = .gNA → Nonempty (aYj (piece i))
  fqz : ∀ i, kind i = .f2z → Nonempty (a4J (piece i))
  reconstruction : aAG piece A
end PoincareMT
end
section
noncomputable section
open CategoryTheory Limits
open Poincare.Topology
universe u
namespace PoincareMT.Topology.a41
theorem ac6i
    {X : Type u} [Qc X] [T1Space X] (x y : X) (hxy : x ≠ y) (n : Nat) :
    Function.Bijective (fun a : aiG ({x} ∪ {y}) n =>
      (ahH
        (Set.subset_union_left : ({x} : Set X) ⊆ {x} ∪ {y}) n a,
        ahH
          (Set.subset_union_right : ({y} : Set X) ⊆ {x} ∪ {y}) n a)) := by
  have hinter : ({x} : Set X) ∩ {y} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hxy (hz.1.symm.trans hz.2)
  have hI (k : Nat) : IsZero (aiG (({x} : Set X) ∩ {y}) k) := by
    rw [hinter]
    exact i5d k
  constructor
  · intro a b hab
    exact fzz {x} {y} isClosed_singleton isClosed_singleton n
      (hI (n + 1)) (congrArg Prod.fst hab) (congrArg Prod.snd hab)
  · rintro ⟨a, b⟩
    obtain ⟨c, hc₁, hc₂⟩ := gfL {x} {y}
      isClosed_singleton isClosed_singleton n a b
      ((ModuleCat.isZero_iff_subsingleton.mp (hI n)).elim _ _)
    exact ⟨c, Prod.ext hc₁ hc₂⟩
end PoincareMT.Topology.a41
end
end
section
noncomputable section
open CategoryTheory HomologicalComplex
open Poincare.Topology
universe u
namespace PoincareMT.Topology.a41
variable {E : Type u} [Qf E] [Ql ℝ E]
theorem ac6g
    (K : Set (E × ℝ)) (hK : Qn K) (hconv : Convex ℝ K)
    (c : ℝ) (hc : 0 < c) (hp : ((0 : E), c) ∈ K) (hm : ((0 : E), -c) ∈ K) :
    QuasiIso (aAK
      (fzx K c hc hp hm)) := by
  let A : Set (E × ℝ) := {y | y.2 = 0} ∪ Kᶜ
  let Q : Set (E × ℝ) := ({((0 : E), c)} ∪ {(0, -c)})ᶜ
  let incl := aju.map
    (TopCat.ofHom (rOy K c hc hp hm))
  have hincl : QuasiIso incl := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    change IsIso (cjH
      (ac50 K hK hconv c hc hp hm) n).hom
    infer_instance
  let T : cqf A ⟶ cqf Q :=
    { τ₁ := incl
      τ₂ := 𝟙 _
      τ₃ := aAK (fzx K c hc hp hm)
      comm₁₂ := by
        change incl ≫ ahU Q = ahU A ≫ 𝟙 _
        rw [Category.comp_id]
        dsimp only [incl, ahU]
        rw [← CategoryTheory.Functor.map_comp]
        rfl
      comm₂₃ := by
        change 𝟙 _ ≫ agk Q = agk A ≫
          aAK (fzx K c hc hp hm)
        rw [Category.id_comp, bnO] }
  exact HomologySequence.quasiIso_τ₃ T (bRw A)
    (bRw Q) hincl
    (by change QuasiIso (𝟙 (zY (E × ℝ))); infer_instance)
theorem ac6h
    (K : Set (E × ℝ)) (hK : Qn K) (hconv : Convex ℝ K)
    (c : ℝ) (hc : 0 < c) (hp : ((0 : E), c) ∈ K) (hm : ((0 : E), -c) ∈ K) (n : Nat) :
    IsIso (homologyMap (aAK
      (fzx K c hc hp hm)) n) := by
  let := ac6g K hK hconv c hc hp hm
  infer_instance
end PoincareMT.Topology.a41
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex
open Poincare.Topology
universe u
namespace PoincareMT.Topology.a41
variable {X : Type u} [Qc X]
theorem ac6E
    (A U : Set X) (hU : IsOpen U) (hcover : interior A ∪ U = Set.univ) :
    QuasiIso (bbD A U) := by
  let I := interior A
  let AU : Set U := (Subtype.val : U → X) ⁻¹' A
  let IU : Set U := (Subtype.val : U → X) ⁻¹' I
  let IA : Set A := (Subtype.val : A → X) ⁻¹' I
  let UA : Set A := (Subtype.val : A → X) ⁻¹' U
  let hIA : I ⊆ A := interior_subset
  let hIU : IU ⊆ AU := Set.preimage_mono hIA
  let f : C(AU, A) :=
    ⟨fun x => ⟨x.val.val, x.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let q := aqg f
    (A := (Subtype.val : AU → U) ⁻¹' IU) (B := IA) (fun _ hx => hx)
  have hq : agk ((Subtype.val : AU → U) ⁻¹' IU) ≫ q =
      aju.map (TopCat.ofHom f) ≫ agk IA :=
    bjA _ _
  let T : eE7 IU AU hIU ⟶
      eE7 I A hIA :=
    { τ₁ := q
      τ₂ := bbD I U
      τ₃ := bbD A U
      comm₁₂ := by
        change q ≫ bbD I A =
          bbD IU AU ≫ bbD I U
        apply (cancel_epi (agk
          ((Subtype.val : AU → U) ⁻¹' IU))).mp
        rw [← Category.assoc, hq]
        simp only [Category.assoc, bRv_assoc]
        rw [bRv I A, bRv I U]
        change aju.map (TopCat.ofHom f) ≫
            ahU A ≫ agk I =
          ahU AU ≫ ahU U ≫
            agk I
        simp only [ahU, ← Category.assoc, ← Functor.map_comp]
        rfl
      comm₂₃ := by
        change bbD I U ≫ aAK hIA =
          aAK hIU ≫ bbD A U
        apply (cancel_epi (agk IU)).mp
        rw [← Category.assoc, bRv, Category.assoc,
          bnO, ← Category.assoc,
          bnO, bRv] }
  have agG : QuasiIso T.τ₂ := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact eWw I U isOpen_interior hU hcover n
  have hleft : QuasiIso T.τ₁ := by
    let e : AU ≃ₜ UA :=
      { toFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
        invFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
        left_inv _ := rfl
        right_inv _ := rfl
        continuous_toFun :=
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
        continuous_invFun :=
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
    let E := eWt e
      ((Subtype.val : AU → U) ⁻¹' IU) ((Subtype.val : UA → A) ⁻¹' IA) (fun _ => Iff.rfl)
    have hf : E.hom ≫ bbD IA UA = q := by
      apply (cancel_epi (agk
        ((Subtype.val : AU → U) ⁻¹' IU))).mp
      rw [← Category.assoc, gKM, Category.assoc,
        bRv, hq]
      change aju.map (TopCat.ofHom (e : C(AU, UA))) ≫
        ahU UA ≫ agk IA =
          aju.map (TopCat.ofHom f) ≫ agk IA
      rw [← Category.assoc, ahU, ← Functor.map_comp]
      rfl
    have frt : IA ∪ UA = Set.univ := by
      apply Set.eq_univ_iff_forall.mpr
      intro a
      have ha : a.val ∈ I ∪ U := by rw [hcover]; exact Set.mem_univ _
      exact ha
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    change IsIso (homologyMap q n)
    let : IsIso (homologyMap (bbD IA UA) n) :=
      eWw IA UA
        (isOpen_interior.preimage continuous_subtype_val)
        (hU.preimage continuous_subtype_val) frt n
    rw [← hf, homologyMap_comp]
    infer_instance
  exact HomologySequence.quasiIso_τ₃ T
    (ekC IU AU hIU)
    (ekC I A hIA) hleft agG
theorem ac6B
    (A U : Set X) (hU : IsOpen U) (hcover : interior A ∪ U = Set.univ) (n : Nat) :
    IsIso (homologyMap (bbD A U) n) := by
  let := ac6E A U hU hcover
  infer_instance
end PoincareMT.Topology.a41
end
end
section
noncomputable section
open CategoryTheory HomologicalComplex
open Poincare.Topology
universe u
namespace PoincareMT.Topology.a41
variable {X Y : Type u} [Qc X] [Qc Y]
theorem ac6F {A B : Set X} (h : A ⊆ B) :
    aqg (ContinuousMap.id X) h = aAK h := by
  apply (cancel_epi (agk A)).mp
  rw [bjA (ContinuousMap.id X) h,
    bnO h]
  change aju.map (𝟙 (TopCat.of X)) ≫ agk B = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
theorem ac6w
    (f : C(X, Y)) {A A' : Set X} {B B' : Set Y}
    (hf : Set.MapsTo f A B) (hf' : Set.MapsTo f A' B')
    (hA : A ⊆ A') (hB : B ⊆ B') :
    aqg f hf ≫ aAK hB =
      aAK hA ≫ aqg f hf' := by
  apply (cancel_epi (agk A)).mp
  rw [← Category.assoc, bjA, Category.assoc,
    bnO, ← Category.assoc,
    bnO, bjA]
theorem ac6e
    {S A B : Set X} (hSA : S ⊆ A) (hBA : B ⊆ A) (n : Nat) :
    homologyMap (aAK hSA) (n + 1) ≫
        cNf A B hBA n =
      cxw S n ≫
        a9o ((Subtype.val : S → X) ⁻¹' B) n ≫
          homologyMap (aqg (ContinuousMap.inclusion hSA)
            (A := (Subtype.val : S → X) ⁻¹' B)
            (B := (Subtype.val : A → X) ⁻¹' B) (fun _ hx => hx)) n := by
  have hnat := kwg (ContinuousMap.id X) hSA n
  change cxw S n ≫
      homologyMap (aju.map (TopCat.ofHom (ContinuousMap.inclusion hSA))) n =
    homologyMap (aqg (ContinuousMap.id X) hSA) (n + 1) ≫
      cxw A n at hnat
  rw [ac6F] at hnat
  have hπ : a9o ((Subtype.val : S → X) ⁻¹' B) n ≫
      homologyMap (aqg (ContinuousMap.inclusion hSA)
        (A := (Subtype.val : S → X) ⁻¹' B)
        (B := (Subtype.val : A → X) ⁻¹' B) (fun _ hx => hx)) n =
      homologyMap (aju.map (TopCat.ofHom (ContinuousMap.inclusion hSA))) n ≫
        a9o ((Subtype.val : A → X) ⁻¹' B) n := by
    simpa only [homologyMap_comp] using congrArg (fun g => homologyMap g n)
      (bjA (ContinuousMap.inclusion hSA)
        (A := (Subtype.val : S → X) ⁻¹' B)
        (B := (Subtype.val : A → X) ⁻¹' B) (fun _ hx => hx))
  rw [nmX, ← Category.assoc, ← hnat, Category.assoc, hπ]
end PoincareMT.Topology.a41
end
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qi M] [Qs M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem adsF (C : nJ g) (e : M ≃ₜ M)
    (alI : C.vQ ⊆ e '' C.vQ)
    (fq : e '' C.aa4 ⊆
      C.j9.region ((0.9 : ℝ) * C.epsilon⁻¹) C.epsilon⁻¹) :
    C.carrier \ C.j9.region (C.epsilon⁻¹ / 2) C.epsilon⁻¹ ⊆ e '' C.core := by
  let N := C.j9
  let R := C.epsilon⁻¹
  let L := N.region (-R) ((0.75 : ℝ) * R)
  let U := N.region ((0.75 : ℝ) * R) R
  let K := C.vQ ∪ closure L
  have hR : 0 < R := inv_pos.mpr C.epsilon_pos
  have hL : IsConnected L := by
    apply N.aXh
    · rw [C.afa]
    · rw [C.afa]; change (0.75 : ℝ) * R ≤ R; linarith
    · linarith
  have abH : N.region (-R) (-R / 2) ⊆ L := by
    rintro x ⟨hx, a1i, bn4⟩
    exact ⟨hx, a1i, bn4.trans (by linarith)⟩
  have nZ : (C.vQ ∩ closure L).Nonempty := by
    have hp : C.tZ.center ∈ C.aa4 :=
      C.ar5.symm ▸ C.tZ.aay
    exact ⟨C.tZ.center, C.boX hp,
      closure_mono abH (C.aUy hp)⟩
  have hK : IsConnected K := C.jXF.union nZ hL.closure
  have j4 : e '' C.aa4 ⊆ U := by
    intro x hx
    have h := fq hx
    exact ⟨h.1, (by have := h.2.1; dsimp [R] at *; linarith), h.2.2⟩
  have kO : K ⊆ (e '' C.aa4)ᶜ := by
    intro x hx hxb
    have hxU := j4 hxb
    rcases hx with hxC | hxL
    · exact Set.disjoint_left.mp C.byD hxC hxU.1
    · obtain ⟨y, hyU, hyL⟩ := mem_closure_iff.mp hxL U (N.a5F _ _) hxU
      exact (not_lt_of_ge hyU.2.1.le) hyL.2.2
  obtain ⟨p, hp⟩ := C.cKi.nonempty
  have hpK : p ∈ K := Or.inl (C.aUF hp)
  obtain ⟨q, hq, hqp⟩ := alI (C.aUF hp)
  have dq9 : q ∈ C.core := by
    rw [C.l7Y] at hq
    rcases hq with hq | hq
    · exact hq
    · exact False.elim (kO hpK ⟨q, hq, hqp⟩)
  have l7Z : q ∈ C.aa4ᶜ := Set.disjoint_left.mp C.edj dq9
  have heq : e '' C.core = connectedComponentIn (e '' C.aa4)ᶜ p := by
    rw [C.iAF dq9, e.image_connectedComponentIn l7Z,
      e.image_compl, hqp]
  have hsub : K ⊆ e '' C.core := by
    rw [heq]
    exact hK.isPreconnected.subset_connectedComponentIn hpK kO
  rintro x ⟨hx, atQ⟩
  apply hsub
  rw [C.b1R] at hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · right
    apply subset_closure
    have hdom := C.j9.aa3 x hx
    have hhi : (N.dD x).2 ≤ R / 2 := by
      by_contra h
      apply atQ
      exact ⟨hx, lt_of_not_ge h, by simpa only [C.afa] using hdom.2.2⟩
    refine ⟨hx, ?_, hhi.trans_lt (by linarith)⟩
    simpa only [C.afa] using hdom.2.1
end PoincareMT.nJ
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qi M] [Qs M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
  (C D : nJ g)
theorem rWu (e : M ≃ₜ M)
    (fq : e '' D.aa4 = C.aa4) :
    e '' D.carrier ⊆ connectedComponent C.tZ.center := by
  have hmem : e D.tZ.center ∈ C.aa4 := by
    rw [← fq]
    apply mem_image_of_mem
    rw [D.ar5]
    exact D.tZ.aay
  have hcomp := C.dd5 (C.aoY hmem)
  rw [connectedComponent_eq hcomp]
  apply (D.aNT.image e e.continuous.continuousOn).subset_connectedComponent
  apply mem_image_of_mem
  exact D.aEz
    (D.tZ.abQ D.tZ.aay)
theorem adsC (e : M ≃ₜ M)
    (fq : e '' D.aa4 = C.aa4) :
    e '' D.core = C.core ∨
      e '' D.core = connectedComponent C.tZ.center \ C.vQ := by
  obtain ⟨x, hx⟩ := D.aA1
  have i7x : x ∈ D.aa4ᶜ := Set.disjoint_left.mp D.edj hx
  have adsD : e x ∉ C.aa4 := by
    rw [← fq, e.injective.mem_set_image]
    exact i7x
  have xO := C.rWu D e fq
    (mem_image_of_mem e (D.aWy hx))
  have byb : e x ∈ C.core ∪
      (connectedComponent C.tZ.center \ C.vQ) := by
    rw [C.adsa]
    exact ⟨xO, adsD⟩
  have himage : e '' D.core = connectedComponentIn C.aa4ᶜ (e x) := by
    rw [D.iAF hx, e.image_connectedComponentIn i7x,
      e.image_compl, fq]
  rcases byb with lP | hext
  · exact Or.inl (himage.trans (C.iAF lP).symm)
  · exact Or.inr (himage.trans (C.l72 hext).symm)
end PoincareMT.nJ
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qi M] [Qs M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem ads2 (C : nJ g)
    (ayi : C.aqJ = .euclidean) {S : Set M}
    (hS : Qn S) (hSC : S ⊆ C.carrier) :
    ∃ U : Set M, IsOpen U ∧ Qn (closure U) ∧
      closure U ⊆ C.carrier ∧ S ⊆ U ∧ IsConnected (frontier U) := by
  obtain ⟨e, hs, ht, _, _⟩ := C.g1E ayi
  have hei : Qh e.symm := continuousOn_univ.mp (ht ▸ e.continuousOn_symm)
  have hinj : Function.Injective e.symm := by
    intro x y hxy
    have h := congrArg e hxy
    simpa only [e.right_inv (ht.symm ▸ mem_univ x),
      e.right_inv (ht.symm ▸ mem_univ y)] using h
  obtain ⟨r, hr⟩ := (hS.image_of_continuousOn
    (e.continuousOn.mono (hs.symm ▸ hSC))).isBounded.subset_ball 0
  let R := max r 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let U := e.symm '' Metric.ball 0 R
  let K := e.symm '' Metric.closedBall 0 R
  have hU : IsOpen U := e.symm.isOpen_image_of_subset_source Metric.isOpen_ball
    (by simpa only [e.symm_source, ht] using subset_univ (Metric.ball 0 R))
  have hK : Qn K := (isCompact_closedBall 0 R).image hei
  have hcl : closure U = K := by
    apply Subset.antisymm
    · exact closure_minimal (image_mono Metric.ball_subset_closedBall) hK.isClosed
    · simpa only [closure_ball _ hR.ne'] using
        (image_closure_subset_closure_image (s := Metric.ball 0 R) hei)
  have hKC : K ⊆ C.carrier := by
    rintro _ ⟨y, _, rfl⟩
    exact hs ▸ e.map_target (ht.symm ▸ mem_univ y)
  have cW : frontier U = e.symm '' Metric.sphere 0 R := by
    rw [frontier, hU.interior_eq, hcl, ← image_sdiff hinj, Metric.closedBall_sdiff_ball]
  refine ⟨U, hU, hcl ▸ hK, hcl ▸ hKC, ?_, ?_⟩
  · intro x hx
    exact ⟨e x, Metric.ball_subset_ball (le_max_left _ _) (hr (mem_image_of_mem _ hx)),
      e.left_inv (hs.symm ▸ hSC hx)⟩
  · rw [cW]
    apply (isConnected_sphere (E := Qa ℝ (Fin 3)) ?_ 0 hR.le).image
      _ hei.continuousOn
    rw [← Module.finrank_eq_rank]
    norm_num
theorem ads3 (C : nJ g)
    {S : Set M} (hS : Qn S) (hSC : S ⊆ C.carrier) :
    ∃ U : Set M, IsOpen U ∧ Qn (closure U) ∧
      closure U ⊆ C.carrier ∧ S ⊆ U ∧ IsConnected (frontier U) := by
  cases hk : C.aqJ with
  | euclidean => exact C.ads2 hk hS hSC
  | bcw => exact C.ads1 hk hS hSC
omit [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qi M] [Qs M] [T2Space M] [T3Space M] in
private theorem i7y {A U : Set M}
    (hA : IsConnected A) (hU : IsOpen U)
    (nZ : (U ∩ A).Nonempty) (hdis : Disjoint A (frontier U)) : A ⊆ U := by
  let : Jb A := isConnected_iff_connectedSpace.mp hA
  have hopen := isClopen_preimage_val hU hdis.symm
  obtain ⟨x, hxU, hx⟩ := nZ
  have heq := hopen.eq_univ ⟨⟨x, hx⟩, hxU⟩
  intro y hy
  exact (show (⟨y, hy⟩ : A) ∈ Subtype.val ⁻¹' U from heq ▸ mem_univ _)
theorem rWt (C D : nJ g)
    (fq : D.aa4 ⊆ C.carrier) :
    D.vQ ⊆ C.carrier ∨
      (Qn (closure (connectedComponent D.tZ.center \ D.vQ)) ∧
        closure (connectedComponent D.tZ.center \ D.vQ) ⊆ C.carrier) := by
  have hDs : Qn D.aa4 :=
    D.aCB.of_isClosed_subset
      (D.aFw ▸ isClosed_frontier) D.boX
  obtain ⟨U, hU, hcompact, hUC, hDU, hconn⟩ :=
    C.ads3 hDs fq
  have hdis : Disjoint (frontier U) D.aa4 := by
    exact disjoint_left.mpr (fun x hx hxD => hx.2 (hU.interior_eq.symm ▸ hDU hxD))
  have hp : D.tZ.center ∈ D.aa4 :=
    D.ar5.symm ▸ D.tZ.aay
  have nta : (U ∩ D.core).Nonempty :=
    mem_closure_iff.mp (D.dKV.symm ▸ D.boX hp)
      U hU (hDU hp)
  have ntb : (U ∩ (connectedComponent D.tZ.center \ D.vQ)).Nonempty :=
    mem_closure_iff.mp ((D.rWo.symm ▸ hp).1) U hU (hDU hp)
  rcases D.e6E hconn.isPreconnected hdis with lP | hext
  · right
    have hsub : connectedComponent D.tZ.center \ D.vQ ⊆ U := by
      apply i7y D.iAG hU ntb
      exact disjoint_left.mpr (fun x hx hxF => hx.2 (D.aUF (lP hxF)))
    have hcl := closure_mono hsub
    exact ⟨hcompact.of_isClosed_subset isClosed_closure hcl, hcl.trans hUC⟩
  · left
    have hsub : D.core ⊆ U := by
      apply i7y D.cKi hU nta
      exact disjoint_left.mpr (fun x hx hxF => hext hxF (D.aUF hx))
    rw [← D.dKV]
    exact (closure_mono hsub).trans hUC
theorem ads4 (C D : nJ g)
    (hCD : C.carrier ⊆ D.carrier)
    (fq : D.aa4 ⊆ C.carrier) : D.vQ ⊆ C.carrier := by
  rcases C.rWt D fq with h | h
  · exact h
  · have hcompact : Qn (connectedComponent D.tZ.center) := by
      rw [← D.ggU]
      exact D.aCB.union h.1
    have kL : connectedComponent D.tZ.center = D.carrier := by
      apply Subset.antisymm _ D.dd5
      rw [← D.ggU]
      exact union_subset D.a3e (h.2.trans hCD)
    exact False.elim (D.dcu (kL ▸ hcompact))
theorem ads5 (C D : nJ g)
    (hCD : C.carrier ⊆ D.carrier)
    (kS : (frontier C.carrier ∩ D.vQ).Nonempty) :
    ¬ D.aa4 ⊆ C.carrier := by
  intro fq
  obtain ⟨x, hx, hxD⟩ := kS
  exact hx.2 (C.rO.interior_eq.symm ▸
    C.ads4 D hCD fq hxD)
end PoincareMT.nJ
end
section
open Poincare.Manifold.kG.Plane
open Set Function Filter
open scoped ContDiff Topology
namespace PoincareMT.M25.abJ
theorem fqK {E : Type*}
    [Qf E] [Ql ℝ E] (P : ℤ → E)
    (i : ℤ) {t : ℝ} (ht : t ∈ Icc (i : ℝ) ((i : ℝ) + 1)) :
    aFU abs P t = AffineMap.lineMap (P i) (P (i + 1)) (t - i) := by
  by_cases hleft : t < (i : ℝ) + 1 / 2
  · have hfloor : ⌊t + 1 / 2⌋ = i := Int.floor_eq_iff.mpr (by
      constructor <;> linarith [ht.1])
    rw [aFU, hfloor, aIp,
      abs_of_nonneg (sub_nonneg.mpr ht.1), AffineMap.lineMap_apply_module']
    module
  · have hfloor : ⌊t + 1 / 2⌋ = i + 1 := Int.floor_eq_iff.mpr (by
      simp only [Int.cast_add, Int.cast_one]
      constructor <;> linarith [ht.2])
    rw [aFU, hfloor, aIp]
    simp only [Int.cast_add, Int.cast_one, add_sub_cancel_right]
    rw [abs_of_nonpos (by linarith [ht.2]), AffineMap.lineMap_apply_module']
    module
private theorem rUd {E : Type*}
    [Qf E] [Ql ℝ E] (P : ℤ → E) (i : ℤ) :
    aFU abs P (i : ℝ) = P i := by
  rw [fqK P i ⟨le_rfl, by linarith⟩]
  simp only [sub_self, AffineMap.lineMap_apply_zero]
private theorem adkT {Z : Type*}
    [Qc Z] {P : Z → ℤ → ℝ × ℝ}
    (hP : ∀ i, Qh (fun z => P z i)) :
    Qh (fun x : Z × ℝ => aFU abs (P x.1) x.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let i : ℤ := ⌊x.2 + 1 / 2⌋
  have hlo : (i : ℝ) ≤ x.2 + 1 / 2 := Int.floor_le _
  have hhi : x.2 + 1 / 2 < (i : ℝ) + 1 := Int.lt_floor_add_one _
  have hx : x.2 ∈ Ioo ((i : ℝ) - 1 + 1 / 4) ((i : ℝ) + 1 - 1 / 4) := by
    constructor <;> linarith
  have hF : Qh (fun y : Z × ℝ => aIp abs
      (P y.1 i) (P y.1 i - P y.1 (i - 1))
      (P y.1 (i + 1) - P y.1 i) (y.2 - i)) := by
    have hi : Qh (fun y : Z × ℝ => P y.1 i) := (hP i).comp continuous_fst
    have hm : Qh (fun y : Z × ℝ => P y.1 (i - 1)) :=
      (hP (i - 1)).comp continuous_fst
    have hn : Qh (fun y : Z × ℝ => P y.1 (i + 1)) :=
      (hP (i + 1)).comp continuous_fst
    have ht : Qh (fun y : Z × ℝ => y.2 - (i : ℝ)) :=
      continuous_snd.sub continuous_const
    exact (hi.add (((ht.sub ht.abs).div_const 2).smul (hi.sub hm))).add
      (((ht.add ht.abs).div_const 2).smul (hn.sub hi))
  apply hF.continuousAt.congr_of_eventuallyEq
  have hU : ∀ᶠ y : Z × ℝ in 𝓝 x,
      y.2 ∈ Ioo ((i : ℝ) - 1 + 1 / 4) ((i : ℝ) + 1 - 1 / 4) :=
    continuous_snd.continuousAt (isOpen_Ioo.mem_nhds hx)
  filter_upwards [hU] with y hy
  exact cKN (P y.1) (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num) (fun _ _ => rfl) (fun s => ⟨le_rfl, by linarith⟩) i hy
variable {n : ℕ}
noncomputable def bid (p : Polygon (ℝ × ℝ) (n + 2))
    (j : ℤ) : ℝ × ℝ :=
  if 0 ≤ j ∧ j ≤ (n + 1 : ℕ) then p (aFV (n + 2) j)
  else ((j : ℝ), 0)
noncomputable def cqk (p : Polygon (ℝ × ℝ) (n + 2)) : ℝ → ℝ × ℝ :=
  aFU abs (bid p)
theorem g1q (p : Polygon (ℝ × ℝ) (n + 2))
    (i : Fin (n + 2)) : bid p (i.val : ℤ) = p i := by
  have hi : 0 ≤ (i.val : ℤ) ∧ (i.val : ℤ) ≤ (n + 1 : ℕ) := by
    constructor
    · exact Int.natCast_nonneg _
    · exact_mod_cast (show i.val ≤ n + 1 by omega)
  simp only [bid, if_pos hi, cKO]
theorem g1r (p : Polygon (ℝ × ℝ) (n + 2))
    (h0 : p 0 = (0, 0)) {j : ℤ} (hj : j ≤ 0) :
    bid p j = ((j : ℝ), 0) := by
  by_cases hj0 : j = 0
  · subst j
    simpa only [Fin.val_zero, Nat.cast_zero, Int.cast_zero, h0] using
      g1q p 0
  · have hnot : ¬ (0 ≤ j ∧ j ≤ (n + 1 : ℕ)) := by omega
    exact if_neg hnot
theorem i62 (p : Polygon (ℝ × ℝ) (n + 2))
    (hN : p (Fin.last (n + 1)) = (((n + 1 : ℕ) : ℝ), 0))
    {j : ℤ} (hj : (n + 1 : ℕ) ≤ j) :
    bid p j = ((j : ℝ), 0) := by
  by_cases hjN : j = (n + 1 : ℕ)
  · subst j
    simpa only [Fin.val_last, Int.cast_natCast, hN] using
      g1q p (Fin.last (n + 1))
  · have hnot : ¬ (0 ≤ j ∧ j ≤ (n + 1 : ℕ)) := by omega
    exact if_neg hnot
theorem adkU {V : Type*} [Qf V]
    [Ql ℝ V] {p : V → Polygon (ℝ × ℝ) (n + 2)}
    (hp : ∀ i, Qm ℝ ∞ (fun z => p z i)) (j : ℤ) :
    Qm ℝ ∞ (fun z => bid (p z) j) := by
  by_cases hj : 0 ≤ j ∧ j ≤ (n + 1 : ℕ)
  · simpa only [bid, if_pos hj] using hp (aFV (n + 2) j)
  · simpa only [bid, if_neg hj] using
      (contDiff_const : Qm ℝ ∞ (fun _ : V => ((j : ℝ), (0 : ℝ))))
theorem adkV {Z : Type*} [Qc Z]
    {p : Z → Polygon (ℝ × ℝ) (n + 2)} (hp : ∀ i, Qh (fun z => p z i)) :
    Qh (fun x : Z × ℝ => cqk (p x.1) x.2) := by
  change Qh (fun x : Z × ℝ => aFU abs (bid (p x.1)) x.2)
  apply adkT (P := fun z => bid (p z))
  intro j
  by_cases hj : 0 ≤ j ∧ j ≤ (n + 1 : ℕ)
  · simpa only [bid, if_pos hj] using hp (aFV (n + 2) j)
  · simpa only [bid, if_neg hj] using
      (continuous_const : Qh (fun _ : Z => ((j : ℝ), (0 : ℝ))))
private theorem adkW {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (n + 1 : ℕ)) :
    ∃ i : Fin (n + 1), u ∈ Icc (i.val : ℝ) ((i.val : ℝ) + 1) := by
  by_cases heq : u = (n + 1 : ℕ)
  · refine ⟨Fin.last n, ?_⟩
    rw [heq]
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one, mem_Icc]
    exact ⟨by linarith, le_rfl⟩
  · let j : ℤ := ⌊u⌋
    have hj0 : 0 ≤ j := Int.floor_nonneg.mpr hu.1
    have hjn : j < (n + 1 : ℕ) := by
      exact_mod_cast (Int.floor_le u).trans_lt (lt_of_le_of_ne hu.2 heq)
    let i : Fin (n + 1) := ⟨j.toNat, (Int.toNat_lt hj0).mpr hjn⟩
    have hval : (i.val : ℝ) = (j : ℝ) := by
      dsimp only [i]
      exact_mod_cast Int.toNat_of_nonneg hj0
    refine ⟨i, ?_⟩
    rw [hval]
    exact ⟨Int.floor_le u, (Int.lt_floor_add_one u).le⟩
theorem nrQ (p : Polygon (ℝ × ℝ) (n + 2))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (n + 1 : ℕ)) :
    cqk p u = anj p u := by
  obtain ⟨i, hi⟩ := adkW hu
  have hi' : u ∈ Icc ((i.val : ℤ) : ℝ) (((i.val : ℤ) : ℝ) + 1) := by
    simpa only [Int.cast_natCast] using hi
  have hleft : bid p (i.val : ℤ) = p i.castSucc :=
    g1q p i.castSucc
  have hright : bid p ((i.val : ℤ) + 1) = p i.succ := by
    simpa only [Fin.val_succ, Int.natCast_add, Int.natCast_one] using
      g1q p i.succ
  have hindex : aFV (n + 2) (i.val : ℤ) = i.castSucc :=
    cKO i.castSucc
  rw [cqk, fqK _ _ hi', hleft, hright,
    drT p (i.val : ℤ) hi', hindex]
  have hnext : finRotate (n + 2) i.castSucc = i.succ := finRotate_of_lt i.isLt
  rw [Polygon.edgePath, hnext]
theorem rUe (p : Polygon (ℝ × ℝ) (n + 2))
    (h0 : p 0 = (0, 0)) {u : ℝ} (hu : u ≤ 0) :
    cqk p u = (u, 0) := by
  by_cases hu0 : u = 0
  · subst u
    have heq : cqk p 0 = bid p 0 := by
      simpa only [cqk, Int.cast_zero] using
        rUd (bid p) 0
    exact heq.trans (by simpa only [Int.cast_zero] using
      g1r                p h0 (j := 0) le_rfl)
  · let j : ℤ := ⌊u⌋
    have hj : j < 0 := by
      exact_mod_cast (Int.floor_le u).trans_lt (lt_of_le_of_ne hu hu0)
    rw [cqk, fqK _ j
      ⟨Int.floor_le u, (Int.lt_floor_add_one u).le⟩,
      g1r p h0 hj.le,
      g1r p h0 (show j + 1 ≤ 0 by omega),
      AffineMap.lineMap_apply_module']
    simp only [Int.cast_add, Int.cast_one]
    ext <;> dsimp <;> ring
theorem rUf (p : Polygon (ℝ × ℝ) (n + 2))
    (hN : p (Fin.last (n + 1)) = (((n + 1 : ℕ) : ℝ), 0))
    {u : ℝ} (hu : (n + 1 : ℕ) ≤ u) : cqk p u = (u, 0) := by
  let j : ℤ := ⌊u⌋
  have hj : (n + 1 : ℕ) ≤ j := Int.le_floor.mpr (by simpa only [Int.cast_natCast] using hu)
  rw [cqk, fqK _ j
    ⟨Int.floor_le u, (Int.lt_floor_add_one u).le⟩,
    i62 p hN hj,
    i62 p hN (show (n + 1 : ℕ) ≤ j + 1 by omega),
    AffineMap.lineMap_apply_module']
  simp only [Int.cast_add, Int.cast_one]
  ext <;> dsimp <;> ring
private theorem adkX (p : Polygon (ℝ × ℝ) (n + 2))
    (hp : ∀ k, (p k).1 ∈ Icc (0 : ℝ) (n + 1 : ℕ))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (n + 1 : ℕ)) :
    (cqk p u).1 ∈ Icc (0 : ℝ) (n + 1 : ℕ) := by
  rw [nrQ p hu]
  have hmem : anj p u ∈ aul p := by
    rw [← ggM p]
    exact mem_image_of_mem _ hu
  obtain ⟨i, t, ht, heq⟩ := mem_iUnion.mp hmem
  change p.edgePath ℝ i.castSucc t = anj p u at heq
  rw [← heq]
  change (AffineMap.lineMap (p i.castSucc) (p (finRotate (n + 2) i.castSucc)) t).1 ∈ _
  have hnext : finRotate (n + 2) i.castSucc = i.succ := finRotate_of_lt i.isLt
  rw [hnext]
  have h := (convex_Icc (0 : ℝ) (n + 1 : ℕ)).lineMap_mem (hp i.castSucc) (hp i.succ) ht
  simpa only [AffineMap.lineMap_apply_module, Prod.fst_add, Prod.smul_fst] using h
theorem adkY (p : Polygon (ℝ × ℝ) (n + 2))
    (hp : aq8 p) (h0 : p 0 = (0, 0))
    (hN : p (Fin.last (n + 1)) = (((n + 1 : ℕ) : ℝ), 0))
    (aa9 : ∀ k, (p k).1 ∈ Icc (0 : ℝ) (n + 1 : ℕ)) :
    Injective (cqk p) := by
  have hout (u : ℝ) (hu : u ∉ Icc (0 : ℝ) (n + 1 : ℕ)) :
      cqk p u = (u, 0) := by
    by_cases hle : u ≤ 0
    · exact rUe p h0 hle
    · apply rUf p hN
      by_contra hn
      exact hu ⟨(lt_of_not_ge hle).le, (lt_of_not_ge hn).le⟩
  have hno (u v : ℝ) (hu : u ∉ Icc (0 : ℝ) (n + 1 : ℕ))
      (hv : v ∈ Icc (0 : ℝ) (n + 1 : ℕ)) :
      cqk p u ≠ cqk p v := by
    intro heq
    have hb := adkX p aa9 hv
    have he := congrArg Prod.fst heq
    rw [hout u hu] at he
    change u = (cqk p v).1 at he
    rw [← he] at hb
    exact hu hb
  intro s t heq
  by_cases hs : s ∈ Icc (0 : ℝ) (n + 1 : ℕ)
  · by_cases ht : t ∈ Icc (0 : ℝ) (n + 1 : ℕ)
    · rw [nrQ p hs, nrQ p ht] at heq
      exact hp.dGH hs ht heq
    · exact (hno t s ht hs heq.symm).elim
  · by_cases ht : t ∈ Icc (0 : ℝ) (n + 1 : ℕ)
    · exact (hno s t hs ht heq).elim
    · rw [hout s hs, hout t ht] at heq
      exact congrArg Prod.fst heq
theorem adkZ
    (P : ℤ → ℝ × ℝ) (hP : Injective (aFU abs P)) (i : ℤ) :
    ∃ ℓ : (ℝ × ℝ) →L[ℝ] ℝ,
      0 < ℓ (P i - P (i - 1)) ∧ 0 < ℓ (P (i + 1) - P i) := by
  have agu : ∀ j : ℤ, aFU abs P (j : ℝ) = P j :=
    rUd P
  have ha : P (i - 1) ≠ P i := by
    intro heq
    have h := hP ((agu (i - 1)).trans (heq.trans (agu i).symm))
    simp only [Int.cast_sub, Int.cast_one] at h
    linarith
  have hb : P (i + 1) ≠ P i := by
    intro heq
    have h := hP ((agu (i + 1)).trans (heq.trans (agu i).symm))
    simp only [Int.cast_add, Int.cast_one] at h
    linarith
  have hinter : segment ℝ (P i) (P (i - 1)) ∩ segment ℝ (P i) (P (i + 1)) ⊆ {P i} := by
    intro x hx
    rw [segment_eq_image_lineMap, segment_eq_image_lineMap] at hx
    obtain ⟨a, haI, hax⟩ := hx.1
    obtain ⟨b, hbI, hbx⟩ := hx.2
    have hleft : aFU abs P ((i : ℝ) - a) =
        AffineMap.lineMap (P i) (P (i - 1)) a := by
      rw [fqK P (i - 1) (by
        simp only [Int.cast_sub, Int.cast_one, mem_Icc]
        constructor <;> linarith [haI.1, haI.2])]
      simp only [sub_add_cancel, Int.cast_sub, Int.cast_one, AffineMap.lineMap_apply_module']
      module
    have hright : aFU abs P ((i : ℝ) + b) =
        AffineMap.lineMap (P i) (P (i + 1)) b := by
      rw [fqK P i (by constructor <;> linarith [hbI.1, hbI.2])]
      congr 1
      ring
    have heq := hP ((hleft.trans hax).trans (hright.trans hbx).symm)
    have ha0 : a = 0 := by linarith [haI.1, hbI.1]
    rw [ha0, AffineMap.lineMap_apply_zero] at hax
    exact hax.symm
  obtain ⟨X, hneg, hpos⟩ := j5f
    (gND ha hb hinter)
  refine ⟨X.toContinuousLinearMap, ?_, hpos⟩
  change 0 < X (P i - P (i - 1))
  have heq : X (P i - P (i - 1)) = -X (P (i - 1) - P i) := by
    simp only [map_sub]
    ring
  rw [heq]
  exact neg_pos.mpr hneg
theorem adk0 (p : Polygon (ℝ × ℝ) (n + 2))
    (h0 : p 0 = (0, 0)) (hN : p (Fin.last (n + 1)) = (((n + 1 : ℕ) : ℝ), 0))
    {j : ℤ} (hj : j < 0 ∨ (n + 1 : ℕ) < j) :
    (bid p (j + 1) - bid p j) -
      (bid p j - bid p (j - 1)) = 0 := by
  rcases hj with hj | hj
  · rw [g1r p h0 (show j + 1 ≤ 0 by omega),
      g1r p h0 hj.le,
      g1r p h0 (show j - 1 ≤ 0 by omega)]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_one]
    ext <;> dsimp <;> ring
  · rw [i62 p hN (show (n + 1 : ℕ) ≤ j + 1 by omega),
      i62 p hN hj.le,
      i62 p hN (show (n + 1 : ℕ) ≤ j - 1 by omega)]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_one]
    ext <;> dsimp <;> ring
end PoincareMT.M25.abJ
end
section
open Set Function
open scoped ContDiff
namespace PoincareMT.M25.abJ
private theorem admR {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ m : Fin (n + 3) → ℝ,
      Qz m ∧ m 0 = -r ∧ m (Fin.last (n + 2)) = r ∧
      (∀ v, m v = -r + (v.val : ℝ) * (2 * r / (n + 2))) ∧
      2 * r / (n + 2) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * r / ε)
  have hden : (0 : ℝ) < n + 2 := by positivity
  let h : ℝ := 2 * r / (n + 2)
  have hh : 0 < h := div_pos (by positivity) hden
  have hhε : h < ε := by
    apply (div_lt_iff₀ hden).mpr
    have hn' : 2 * r / ε < n + 2 := by linarith
    simpa only [mul_comm] using (div_lt_iff₀ hε).mp hn'
  refine ⟨n, fun v => -r + (v.val : ℝ) * h, ?_, ?_, ?_, fun _ => rfl, hhε⟩
  · intro i j hij
    change -r + (i.val : ℝ) * h < -r + (j.val : ℝ) * h
    have hij' : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
    linarith [mul_lt_mul_of_pos_right hij' hh]
  · simp
  · change -r + ((n + 2 : ℕ) : ℝ) * (2 * r / (n + 2)) = r
    push_cast
    field_simp
    ring
private theorem admS {n : ℕ} (p : Polygon (ℝ × ℝ) (n + 2))
    (m : Fin (n + 2) → ℝ) (hm : Qz m) (hp : ∀ v, p v = (m v, 0)) :
    aq8 p := by
  have he (i : Fin (n + 1)) (t : ℝ) :
      (p.edgePath ℝ i.castSucc t).1 =
        t * (m i.succ - m i.castSucc) + m i.castSucc := by
    have hi : finRotate (n + 2) i.castSucc = i.succ := finRotate_of_lt i.isLt
    simp [Polygon.edgePath, hi, hp, AffineMap.lineMap_apply_module']
  have hmono (i : Fin (n + 1)) :
      StrictMonoOn (fun t : ℝ => (p.edgePath ℝ i.castSucc t).1) (Icc (0 : ℝ) 1) := by
    intro a _ b _ hab
    change (p.edgePath ℝ i.castSucc a).1 < (p.edgePath ℝ i.castSucc b).1
    rw [he, he]
    have hmul := mul_lt_mul_of_pos_right hab
      (sub_pos.mpr (hm (show i.castSucc < i.succ from Nat.lt_succ_self _)))
    linarith
  refine (rUa p Prod.fst m hm
    (fun v => by rw [hp]) hmono ?_).1
  intro i
  have hc : Qu (fun t : ℝ => (p.edgePath ℝ i.castSucc t).1)
      (Icc (0 : ℝ) 1) := by
    simp_rw [he]
    exact ((continuous_id.mul continuous_const).add continuous_const).continuousOn
  simpa only [he, zero_mul, zero_add, one_mul, sub_add_cancel] using
    hc.image_Icc_of_monotoneOn (by norm_num) (hmono i).monotoneOn
theorem adk9
    (C : ℝ × ℝ → ℝ × ℝ) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hC : Qm ℝ ∞ C)
    (hinj : ∀ z, Injective (fun u : ℝ => C (z, u)))
    (hreg : ∀ z u : ℝ, fderiv ℝ (fun v : ℝ => C (z, v)) u 1 ≠ 0)
    (htail : ∀ z u, R ≤ |u| → C (z, u) = (u, 0))
    (a8G : ∀ z, z ≤ 0 ∨ 1 ≤ z → ∀ u, C (z, u) = (u, 0)) :
    ∃ n : ℕ, ∃ R' : ℝ, R < R' ∧ ∃ m : Fin (n + 3) → ℝ,
      Qz m ∧ m 0 = -R' ∧ m (Fin.last (n + 2)) = R' ∧
      (∀ v, m v = -R' + (v.val : ℝ) * (2 * R' / (n + 2))) ∧
      2 * R' / (n + 2) < ε ∧
      ∃ P : ℝ → Polygon (ℝ × ℝ) (n + 3),
        (∀ z v, P z v = C (z, m v)) ∧
        ∀ z, aq8 (P z) ∧ P z 0 = ((-R', 0) : ℝ × ℝ) ∧
          P z (Fin.last (n + 2)) = ((R', 0) : ℝ × ℝ) ∧
          ∀ v, v ≠ 0 → v ≠ Fin.last (n + 2) →
            LinearMap.fst ℝ ℝ ℝ ((-R', 0) : ℝ × ℝ) <
              LinearMap.fst ℝ ℝ ℝ (P z v) ∧
            LinearMap.fst ℝ ℝ ℝ (P z v) <
              LinearMap.fst ℝ ℝ ℝ ((R', 0) : ℝ × ℝ) := by
  let C0 : ((ℝ × ℝ) × ℝ) → ℝ × ℝ := fun p => C (p.1.1, p.2)
  have hC0 : Qm ℝ ∞ C0 :=
    hC.comp (contDiff_fst.fst.prodMk contDiff_snd)
  obtain ⟨η, hη, _, w, hw, _, T, hTs, hTf, _, hTi, _⟩ :=
    nrG C0 (a := 0) (b := 1) (c := 0) (d := 0)
      (by norm_num) le_rfl hR hC0 (fun z _ => hinj z.1)
      (fun z _ u => hreg z.1 u) (fun z u hu => htail z.1 u hu)
  have hsource (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) (u : ℝ) :
      ((z, (0 : ℝ)), (u, (0 : ℝ))) ∈ T.source := by
    rw [hTs]
    exact ⟨⟨⟨by linarith [hz.1], by linarith [hz.2]⟩,
      ⟨by linarith, by linarith⟩⟩, by simpa using hw⟩
  have hzero (z u : ℝ) : T ((z, (0 : ℝ)), (u, (0 : ℝ))) = ((z, 0), C (z, u)) := by
    rw [hTf]
    simp [C0]
  have aKg (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) (u : ℝ) :
      ((z, 0), C (z, u)) ∈ T.target := by
    rw [← hzero]
    exact T.map_source (hsource z hz u)
  have hinv (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) (u : ℝ) :
      T.symm ((z, 0), C (z, u)) = ((z, 0), (u, 0)) := by
    rw [← hzero]
    exact T.left_inv (hsource z hz u)
  have hcompact : Qn (C '' (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R)) :=
    (isCompact_Icc.prod isCompact_Icc).image hC.continuous
  obtain ⟨B, hB0, hB⟩ := hcompact.isBounded.exists_pos_norm_lt
  let R' := R + B + 1
  have hRR : R < R' := by dsimp [R']; linarith
  have hBR : B < R' := by dsimp [R']; linarith
  have hR' : 0 < R' := hR.trans hRR
  let D : ℝ × ℝ → ℝ × ℝ := fun p => fderiv ℝ (fun v => C (p.1, v)) p.2 1
  have hD : Qm ℝ ∞ D := by
    have hunc : Qm ℝ ∞
        (Function.uncurry (fun p : ℝ × ℝ => fun u => C (p.1, u))) :=
      hC.comp (contDiff_fst.fst.prodMk contDiff_snd)
    exact hunc.fderiv_apply (n := ∞) contDiff_snd contDiff_const (by simp)
  have hd (z u : ℝ) : Qq (fun v => C (z, v)) (D (z, u)) u :=
    ((hC.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) u).hasFDerivAt.hasDerivAt
  obtain ⟨δ, hδ, ahd⟩ := adk4 T hTi
    (K := Icc (0 : ℝ) 1) isCompact_Icc (l := -R') (u := R')
    (c := fun z u => C (z, u)) (d := fun z u => D (z, u))
    hC.continuous.continuousOn (fun z _ u _ => hd z u) hD.continuous.continuousOn
    (fun z hz u _ => aKg z hz u)
    (fun z hz u => by rw [hinv z hz u])
    (fun z hz u _ => by rw [hinv z hz u]) hw
  obtain ⟨n, m, hm, hm0, hmN, i65, aIG⟩ :=
    admR hR' (lt_min hδ hε)
  have hmI (v : Fin (n + 3)) : m v ∈ Icc (-R') R' := by
    constructor
    · rw [← hm0]
      exact hm.monotone (Fin.zero_le v)
    · rw [← hmN]
      exact hm.monotone (Fin.le_last v)
  have o8 (i : Fin (n + 2)) : m i.succ - m i.castSucc < δ := by
    rw [i65, i65]
    have hs : (((i.succ).val : ℕ) : ℝ) = (i.val : ℝ) + 1 := by simp
    rw [hs]
    change -R' + ((i.val : ℝ) + 1) * (2 * R' / (n + 2)) -
      (-R' + (i.val : ℝ) * (2 * R' / (n + 2))) < δ
    have hδ' := aIG.trans_le (min_le_left δ ε)
    nlinarith
  let P : ℝ → Polygon (ℝ × ℝ) (n + 3) := fun z => ⟨fun v => C (z, m v)⟩
  have u6 (z : ℝ) (i : Fin (n + 2)) :
      (P z).edgePath ℝ i.castSucc =
        AffineMap.lineMap (C (z, m i.castSucc)) (C (z, m i.succ)) := by
    have hi : finRotate (n + 3) i.castSucc = i.succ := finRotate_of_lt i.isLt
    simp only [Polygon.edgePath, hi, P]
  have bFs (z : ℝ) : aq8 (P z) := by
    by_cases hz : z ∈ Icc (0 : ℝ) 1
    · have hch (i : Fin (n + 2)) := ahd z hz (m i.castSucc) (hmI i.castSucc)
        (m i.succ) (hmI i.succ) (hm (show i.castSucc < i.succ from Nat.lt_succ_self _))
        (o8 i)
      refine (rUa (P z)
        (fun y => (T.symm ((z, 0), y)).2.1) m hm ?_ ?_ ?_).1
      · intro v
        change (T.symm ((z, 0), C (z, m v))).2.1 = m v
        rw [hinv z hz (m v)]
      · intro i
        simpa only [u6] using (hch i).2.1
      · intro i
        simpa only [u6] using (hch i).2.2
    · apply admS (P z) m hm
      intro v
      have hz' : z ≤ 0 ∨ 1 ≤ z := by
        simp only [mem_Icc, not_and_or, not_le] at hz
        exact hz.imp le_of_lt le_of_lt
      exact a8G z hz' (m v)
  refine ⟨n, R', hRR, m, hm, hm0, hmN, i65,
    aIG.trans_le (min_le_right δ ε), P, fun _ _ => rfl, ?_⟩
  intro z
  refine ⟨bFs z, ?_, ?_, ?_⟩
  · change C (z, m 0) = (-R', 0)
    rw [hm0]
    exact htail z (-R') (by simpa only [abs_neg, abs_of_pos hR'] using hRR.le)
  · change C (z, m (Fin.last (n + 2))) = (R', 0)
    rw [hmN]
    exact htail z R' (by simpa only [abs_of_pos hR'] using hRR.le)
  · intro v hv0 hvN
    have d5F : -R' < m v := by
      rw [← hm0]
      exact hm (lt_of_le_of_ne (Fin.zero_le v) (Ne.symm hv0))
    have jRy : m v < R' := by
      rw [← hmN]
      exact hm (lt_of_le_of_ne (Fin.le_last v) hvN)
    change -R' < (C (z, m v)).1 ∧ (C (z, m v)).1 < R'
    by_cases hz : z ∈ Icc (0 : ℝ) 1
    · by_cases hv : R ≤ |m v|
      · rw [htail z (m v) hv]
        exact ⟨d5F, jRy⟩
      · have hvR : m v ∈ Icc (-R) R := (abs_le.mp (le_of_lt (lt_of_not_ge hv)))
        have hnorm := hB (C (z, m v)) ⟨(z, m v), ⟨hz, hvR⟩, rfl⟩
        have habs : |(C (z, m v)).1| < R' := by
          have hfst := norm_fst_le (C (z, m v))
          rw [Real.norm_eq_abs] at hfst
          exact hfst.trans_lt (hnorm.trans hBR)
        exact abs_lt.mp habs
    · have hz' : z ≤ 0 ∨ 1 ≤ z := by
        simp only [mem_Icc, not_and_or, not_le] at hz
        exact hz.imp le_of_lt le_of_lt
      rw [a8G z hz' (m v)]
      exact ⟨d5F, jRy⟩
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set
namespace PoincareMT.M25.abJ
theorem b8o {n : ℕ} (k : Fin (n + 2))
    (hk0 : k ≠ 0) (hkl : k ≠ Fin.last (n + 1)) :
    ∃ i j : Fin (n + 1), i.succ = k ∧ j.castSucc = k ∧
      i.castSucc = (finRotate (n + 2)).symm k ∧
      j.succ = finRotate (n + 2) k ∧ i ≠ j := by
  have hpos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext h))
  have hlt : k.val < n + 1 := Fin.lt_last_iff_ne_last.mpr hkl
  let i : Fin (n + 1) := ⟨k.val - 1, by omega⟩
  let j : Fin (n + 1) := ⟨k.val, hlt⟩
  have hik : i.succ = k := Fin.ext (by change k.val - 1 + 1 = k.val; omega)
  have hjk : j.castSucc = k := Fin.ext rfl
  have hi : finRotate (n + 2) i.castSucc = i.succ := finRotate_of_lt i.isLt
  have hj : finRotate (n + 2) j.castSucc = j.succ := finRotate_of_lt j.isLt
  refine ⟨i, j, hik, hjk, ?_, ?_, ?_⟩
  · exact (finRotate (n + 2)).injective (by rw [hi, hik, Equiv.apply_symm_apply])
  · rw [← hjk, hj]
  · intro hij
    have hv := congrArg Fin.val hij
    change k.val - 1 = k.val at hv
    omega
variable {E : Type*} [Qf E] [Ql ℝ E] {n : ℕ}
theorem e6A
    (p : Polygon E (n + 2)) (k : Fin (n + 2))
    (hk0 : k ≠ 0) (hkl : k ≠ Fin.last (n + 1)) :
    segment ℝ (p k) (p ((finRotate (n + 2)).symm k)) ∪
        segment ℝ (p k) (p (finRotate (n + 2) k)) ⊆
      aBo p k ∩ aul p := by
  obtain ⟨i, j, hik, hjk, hip, hjs, _⟩ := b8o k hk0 hkl
  have hconv : Convex ℝ (aBo p k) := convex_convexHull ℝ _
  have hk : p k ∈ aBo p k := subset_convexHull ℝ _ (by simp)
  have hp : p ((finRotate (n + 2)).symm k) ∈ aBo p k :=
    subset_convexHull ℝ _ (by simp)
  have hs : p (finRotate (n + 2) k) ∈ aBo p k :=
    subset_convexHull ℝ _ (by simp)
  intro x hx
  rcases hx with hx | hx
  · refine ⟨hconv.segment_subset hk hp hx, b30 p i ?_⟩
    rw [aCK, hip, hik, segment_symm]
    exact hx
  · refine ⟨hconv.segment_subset hk hs hx, b30 p j ?_⟩
    rw [aCK, hjk, hjs]
    exact hx
theorem aq8.gOn
    {p : Polygon E (n + 2)} (hp : aq8 p) (k : Fin (n + 2))
    (had : bde p k) (l : Fin (n + 2)) :
    p l ∈ aBo p k ↔
      l = k ∨ l = (finRotate (n + 2)).symm k ∨ l = finRotate (n + 2) k := by
  obtain ⟨i, j, hik, hjk, hip, hjs, _⟩ :=
    b8o k had.1 had.2.1
  constructor
  · intro hl
    have hb : p l ∈ aBo p k ∩ aul p :=
      ⟨hl, e6B p l⟩
    rw [had.2.2] at hb
    rcases hb with hb | hb
    · have he : p l ∈ p.edgeSet ℝ i.castSucc := by
        rw [aCK, hip, hik, segment_symm]
        exact hb
      have hh := (hp.aVV l i).mp he
      rw [hip, hik] at hh
      exact hh.elim (Or.inr ∘ Or.inl) Or.inl
    · have he : p l ∈ p.edgeSet ℝ j.castSucc := by
        rw [aCK, hjk, hjs]
        exact hb
      have hh := (hp.aVV l j).mp he
      rw [hjk, hjs] at hh
      exact hh.elim Or.inl (Or.inr ∘ Or.inr)
  · intro hl
    apply subset_convexHull ℝ _
    rcases hl with rfl | rfl | rfl <;> simp
theorem aq8.ee0
    {p : Polygon E (n + 2)} (hp : aq8 p) (k : Fin (n + 2))
    (had : bde p k) (l : Fin (n + 1))
    (hlk : l.castSucc ≠ k) (hls : l.succ ≠ k) :
    aBo p k ∩ p.edgeSet ℝ l.castSucc ⊆
      {p ((finRotate (n + 2)).symm k), p (finRotate (n + 2) k)} ∩
        {p l.castSucc, p l.succ} := by
  obtain ⟨i, j, hik, hjk, hip, hjs, _⟩ :=
    b8o k had.1 had.2.1
  have hil : i ≠ l := fun h => hls (h ▸ hik)
  have hjl : j ≠ l := fun h => hlk (h ▸ hjk)
  rintro z ⟨hzT, hzl⟩
  have hzk : z ≠ p k := by
    intro hz
    have hh := (hp.aVV k l).mp (hz ▸ hzl)
    exact hh.elim (fun h => hlk h.symm) (fun h => hls h.symm)
  have hb : z ∈ aBo p k ∩ aul p :=
    ⟨hzT, b30 p l hzl⟩
  rw [had.2.2] at hb
  rcases hb with hb | hb
  · have hz : z ∈ p.edgeSet ℝ i.castSucc := by
      rw [aCK, hip, hik, segment_symm]
      exact hb
    have hh := hp.bt3 i l hil ⟨hz, hzl⟩
    rw [hip, hik] at hh
    exact ⟨Or.inl (hh.1.resolve_right hzk), hh.2⟩
  · have hz : z ∈ p.edgeSet ℝ j.castSucc := by
      rw [aCK, hjk, hjs]
      exact hb
    have hh := hp.bt3 j l hjl ⟨hz, hzl⟩
    rw [hjk, hjs] at hh
    exact ⟨Or.inr (hh.1.resolve_left hzk), hh.2⟩
theorem aq8.mso
    {p : Polygon E (n + 2)} (hp : aq8 p) (k : Fin (n + 2))
    (had : bde p k) (x : E) (hxT : x ∈ aBo p k)
    (hxa : x ≠ p ((finRotate (n + 2)).symm k))
    (hxb : x ≠ p (finRotate (n + 2) k))
    (hinter : segment ℝ x (p ((finRotate (n + 2)).symm k)) ∩
      segment ℝ x (p (finRotate (n + 2) k)) = {x}) :
    aq8 (eeZ p k x) := by
  obtain ⟨i, j, hik, hjk, hip, hjs, hij⟩ :=
    b8o k had.1 had.2.1
  let q := eeZ p k x
  have hpk : (finRotate (n + 2)).symm k ≠ k := by
    rw [← hip, ← hik]
    intro hh
    have hv := congrArg Fin.val hh
    simp only [Fin.val_castSucc, Fin.val_succ] at hv
    omega
  have hsk : finRotate (n + 2) k ≠ k := by
    rw [← hjs, ← hjk]
    intro hh
    have hv := congrArg Fin.val hh
    simp only [Fin.val_castSucc, Fin.val_succ] at hv
    omega
  have hqk : q k = x := eYJ p k x
  have btg (l : Fin (n + 2)) (hl : l ≠ k) : q l = p l :=
    deU p k x hl
  have eYL : q ((finRotate (n + 2)).symm k) = p ((finRotate (n + 2)).symm k) :=
    btg _ hpk
  have eYM : q (finRotate (n + 2) k) = p (finRotate (n + 2) k) := btg _ hsk
  have bpk (l : Fin (n + 1)) (hli : l ≠ i) (hlj : l ≠ j) :
      l.castSucc ≠ k ∧ l.succ ≠ k := by
    constructor
    · intro h
      have hv := congrArg Fin.val (h.trans hjk.symm)
      exact hlj (Fin.ext hv)
    · intro h
      apply hli
      apply Fin.ext
      have hv := congrArg Fin.val (h.trans hik.symm)
      simpa only [Fin.val_succ, Nat.add_right_cancel_iff] using hv
  have bH1 (l : Fin (n + 1)) (hli : l ≠ i) (hlj : l ≠ j) :
      q.edgeSet ℝ l.castSucc = p.edgeSet ℝ l.castSucc := by
    rw [aCK, aCK,
      btg _ (bpk l hli hlj).1, btg _ (bpk l hli hlj).2]
  have nsJ : q.edgeSet ℝ i.castSucc =
      segment ℝ x (p ((finRotate (n + 2)).symm k)) := by
    rw [aCK, hip, hik, eYL, hqk, segment_symm]
  have nsK : q.edgeSet ℝ j.castSucc =
      segment ℝ x (p (finRotate (n + 2) k)) := by
    rw [aCK, hjk, hjs, hqk, eYM]
  have haT : p ((finRotate (n + 2)).symm k) ∈ aBo p k :=
    subset_convexHull ℝ _ (by simp)
  have hbT : p (finRotate (n + 2) k) ∈ aBo p k :=
    subset_convexHull ℝ _ (by simp)
  have hA : segment ℝ x (p ((finRotate (n + 2)).symm k)) ⊆ aBo p k :=
    (convex_convexHull ℝ _).segment_subset hxT haT
  have hB : segment ℝ x (p (finRotate (n + 2) k)) ⊆ aBo p k :=
    (convex_convexHull ℝ _).segment_subset hxT hbT
  have aF3 (l : Fin (n + 2)) (hl : l ≠ k) : x ≠ p l := by
    intro h
    have hh := (hp.gOn k had l).mp (h ▸ hxT)
    rcases hh with hh | hh | hh
    · exact hl hh
    · exact hxa (h.trans (congrArg p hh))
    · exact hxb (h.trans (congrArg p hh))
  have a2U (l m : Fin (n + 1)) (hl : l = i ∨ l = j)
      (hmi : m ≠ i) (hmj : m ≠ j) :
      q.edgeSet ℝ l.castSucc ∩ q.edgeSet ℝ m.castSucc ⊆
        {q l.castSucc, q l.succ} ∩ {q m.castSucc, q m.succ} := by
    rcases hl with rfl | rfl
    · rintro z ⟨hzA, hzm⟩
      rw [nsJ] at hzA
      rw [bH1 m hmi hmj] at hzm
      have rP := hp.ee0 k had m
        (bpk m hmi hmj).1 (bpk m hmi hmj).2 ⟨hA hzA, hzm⟩
      have mss : z ≠ p (finRotate (n + 2) k) := by
        intro h
        have hbA : p (finRotate (n + 2) k) ∈
            segment ℝ x (p ((finRotate (n + 2)).symm k)) := h ▸ hzA
        have hbx : p (finRotate (n + 2) k) ∈ ({x} : Set E) :=
          hinter ▸ ⟨hbA, right_mem_segment ℝ _ _⟩
        exact hxb (mem_singleton_iff.mp hbx).symm
      refine ⟨Or.inl ?_, ?_⟩
      · rw [hip, eYL]
        exact rP.1.resolve_right mss
      · simpa only [btg _ (bpk m hmi hmj).1,
          btg _ (bpk m hmi hmj).2] using rP.2
    · rintro z ⟨hzB, hzm⟩
      rw [nsK] at hzB
      rw [bH1 m hmi hmj] at hzm
      have rP := hp.ee0 k had m
        (bpk m hmi hmj).1 (bpk m hmi hmj).2 ⟨hB hzB, hzm⟩
      have mst : z ≠ p ((finRotate (n + 2)).symm k) := by
        intro h
        have haB : p ((finRotate (n + 2)).symm k) ∈
            segment ℝ x (p (finRotate (n + 2) k)) := h ▸ hzB
        have hax : p ((finRotate (n + 2)).symm k) ∈ ({x} : Set E) :=
          hinter ▸ ⟨right_mem_segment ℝ _ _, haB⟩
        exact hxa (mem_singleton_iff.mp hax).symm
      refine ⟨Or.inr ?_, ?_⟩
      · rw [hjs, eYM]
        exact rP.1.resolve_left mst
      · simpa only [btg _ (bpk m hmi hmj).1,
          btg _ (bpk m hmi hmj).2] using rP.2
  refine ⟨?_, ?_⟩
  · intro l m hlm
    by_cases hlk : l = k
    · subst l
      by_cases hmk : m = k
      · exact hmk.symm
      · exact (aF3 m hmk (hqk.symm.trans (hlm.trans (btg m hmk)))).elim
    · by_cases hmk : m = k
      · subst m
        exact (aF3 l hlk (hqk.symm.trans (hlm.symm.trans (btg l hlk)))).elim
      · exact hp.aTP ((btg l hlk).symm.trans (hlm.trans (btg m hmk)))
  · intro l m hlm z hz
    change z ∈ {q l.castSucc, q l.succ} ∩ {q m.castSucc, q m.succ}
    change z ∈ q.edgeSet ℝ l.castSucc ∩ q.edgeSet ℝ m.castSucc at hz
    by_cases hl : l = i ∨ l = j
    · by_cases hm : m = i ∨ m = j
      · rcases hl with hl | hl <;> rcases hm with hm | hm
        · exact (hlm (hl.trans hm.symm)).elim
        · subst l
          subst m
          have hzx : z ∈ ({x} : Set E) :=
            hinter ▸ (by simpa only [nsJ, nsK] using hz)
          change z = x at hzx
          simp only [hip, hik, hjk, hjs, eYL, hqk, eYM]
          exact ⟨Or.inr hzx, Or.inl hzx⟩
        · subst l
          subst m
          have hswap : z ∈ q.edgeSet ℝ i.castSucc ∩ q.edgeSet ℝ j.castSucc :=
            ⟨hz.2, hz.1⟩
          rw [nsJ, nsK] at hswap
          have hzx : z ∈ ({x} : Set E) := hinter ▸ hswap
          change z = x at hzx
          simp only [hip, hik, hjk, hjs, eYL, hqk, eYM]
          exact ⟨Or.inl hzx, Or.inr hzx⟩
        · exact (hlm (hl.trans hm.symm)).elim
      · exact a2U l m hl (not_or.mp hm).1 (not_or.mp hm).2 hz
    · by_cases hm : m = i ∨ m = j
      · have hh := a2U m l hm (not_or.mp hl).1 (not_or.mp hl).2 ⟨hz.2, hz.1⟩
        exact ⟨hh.2, hh.1⟩
      · have hl' := not_or.mp hl
        have hm' := not_or.mp hm
        rw [bH1 l hl'.1 hl'.2, bH1 m hm'.1 hm'.2] at hz
        simpa only [btg _ (bpk l hl'.1 hl'.2).1,
          btg _ (bpk l hl'.1 hl'.2).2,
          btg _ (bpk m hm'.1 hm'.2).1,
          btg _ (bpk m hm'.1 hm'.2).2] using hp.bt3 l m hlm hz
theorem aq8.iGQ {p : Polygon E (n + 2)}
    (hp : aq8 p) (k : Fin (n + 2)) (had : bde p k)
    {t : ℝ} (ht : t ∈ Icc 0 1) : aq8 (bry p k t) := by
  obtain ⟨i, j, hik, hjk, hip, hjs, hij⟩ :=
    b8o k had.1 had.2.1
  have ha : p ((finRotate (n + 2)).symm k) ≠ p k := by
    rw [← hip, ← hik]
    exact hp.kyc i
  have hb : p (finRotate (n + 2) k) ≠ p k := by
    rw [← hjs, ← hjk]
    exact (hp.kyc j).symm
  have ccA : (finRotate (n + 2)).symm k ≠ finRotate (n + 2) k := by
    intro h
    have hv := congrArg Fin.val (hip.trans (h.trans hjs.symm))
    have hvk := congrArg Fin.val (hik.trans hjk.symm)
    simp only [Fin.val_castSucc, Fin.val_succ] at hv hvk
    omega
  have hinter : segment ℝ (p k) (p ((finRotate (n + 2)).symm k)) ∩
      segment ℝ (p k) (p (finRotate (n + 2) k)) ⊆ {p k} := by
    rintro z ⟨hzp, hzs⟩
    have j6T : z ∈ p.edgeSet ℝ i.castSucc := by
      rw [aCK, hip, hik, segment_symm]
      exact hzp
    have hzs' : z ∈ p.edgeSet ℝ j.castSucc := by
      rw [aCK, hjk, hjs]
      exact hzs
    have hh := hp.bt3 i j hij ⟨j6T, hzs'⟩
    rw [hip, hik, hjk, hjs] at hh
    rcases hh.1 with hzp | hzk
    · rcases hh.2 with hzk | hzs
      · exact hzk
      · exact (ccA (hp.aTP (hzp.symm.trans hzs))).elim
    · exact hzk
  have aij := qsu ha hb hinter ht
  exact hp.mso k had _
    (j6U _ _ _ ht) aij.1 aij.2.1 aij.2.2
theorem adoM (p : Polygon E (n + 2))
    (k : Fin (n + 2)) {t : ℝ} (ht : t ∈ Icc 0 1) :
    aul (bry p k t) \ aBo p k =
      aul p \ aBo p k := by
  let T := aBo p k
  let v := de9 (p k) (p ((finRotate (n + 2)).symm k))
    (p (finRotate (n + 2) k)) t
  let q := eeZ p k v
  have hconv : Convex ℝ T := convex_convexHull ℝ _
  have hk : p k ∈ T := subset_convexHull ℝ _ (by simp)
  have hp : p ((finRotate (n + 2)).symm k) ∈ T := subset_convexHull ℝ _ (by simp)
  have hs : p (finRotate (n + 2) k) ∈ T := subset_convexHull ℝ _ (by simp)
  have hv : v ∈ T := j6U _ _ _ ht
  have btg (j : Fin (n + 2)) (hj : j ≠ k) : q j = p j :=
    deU p k v hj
  have hqmem (j : Fin (n + 2)) (hj : p j ∈ T) : q j ∈ T := by
    by_cases hjk : j = k
    · subst j
      rw [show q k = v from eYJ p k v]
      exact hv
    · rw [btg j hjk]
      exact hj
  have rP (i : Fin (n + 1)) (hi : i.castSucc = k ∨ i.succ = k) :
      p i.castSucc ∈ T ∧ p i.succ ∈ T := by
    have hr : finRotate (n + 2) i.castSucc = i.succ := finRotate_of_lt i.isLt
    rcases hi with hi | hi
    · have hi' : i.succ = finRotate (n + 2) k := by rw [← hi, hr]
      rw [hi, hi']
      exact ⟨hk, hs⟩
    · have hi' : i.castSucc = (finRotate (n + 2)).symm k :=
        (finRotate (n + 2)).injective (by rw [hr, hi, Equiv.apply_symm_apply])
      rw [hi, hi']
      exact ⟨hp, hk⟩
  have cwt (i : Fin (n + 1)) (hi : i.castSucc = k ∨ i.succ = k) :
      p.edgeSet ℝ i.castSucc ⊆ T := by
    rw [aCK]
    exact hconv.segment_subset (rP i hi).1 (rP i hi).2
  have bH1 (i : Fin (n + 1)) (hi : i.castSucc = k ∨ i.succ = k) :
      q.edgeSet ℝ i.castSucc ⊆ T := by
    rw [aCK]
    exact hconv.segment_subset (hqmem _ (rP i hi).1) (hqmem _ (rP i hi).2)
  have heq (i : Fin (n + 1)) (hi : ¬ (i.castSucc = k ∨ i.succ = k)) :
      q.edgeSet ℝ i.castSucc = p.edgeSet ℝ i.castSucc := by
    rw [aCK, aCK,
      btg _ (not_or.mp hi).1, btg _ (not_or.mp hi).2]
  change aul q \ T = aul p \ T
  ext z
  constructor
  · rintro ⟨hz, hzT⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    by_cases hik : i.castSucc = k ∨ i.succ = k
    · exact (hzT (bH1 i hik hi)).elim
    · rw [heq i hik] at hi
      exact ⟨mem_iUnion.mpr ⟨i, hi⟩, hzT⟩
  · rintro ⟨hz, hzT⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    by_cases hik : i.castSucc = k ∨ i.succ = k
    · exact (hzT (cwt i hik hi)).elim
    · rw [← heq i hik] at hi
      exact ⟨mem_iUnion.mpr ⟨i, hi⟩, hzT⟩
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qf E] [Ql ℝ E]
private theorem adof {k : ℕ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (k + 1 : ℕ)) :
    ∃ i : Fin (k + 1), t ∈ Icc (i.val : ℝ) ((i.val : ℝ) + 1) := by
  by_cases heq : t = (k + 1 : ℕ)
  · refine ⟨Fin.last k, ?_⟩
    rw [heq]
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one, mem_Icc]
    exact ⟨by linarith, le_rfl⟩
  · let j : ℤ := ⌊t⌋
    have hj0 : 0 ≤ j := Int.floor_nonneg.mpr ht.1
    have hjk : j < (k + 1 : ℕ) := by
      exact_mod_cast (Int.floor_le t).trans_lt (lt_of_le_of_ne ht.2 heq)
    let i : Fin (k + 1) := ⟨j.toNat, (Int.toNat_lt hj0).mpr hjk⟩
    have hval : (i.val : ℝ) = (j : ℝ) := by
      dsimp only [i]
      exact_mod_cast Int.toNat_of_nonneg hj0
    refine ⟨i, ?_⟩
    rw [hval]
    exact ⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩
private theorem kyg {k : ℕ} (p : Polygon E (k + 2))
    (i : Fin (k + 1)) {t : ℝ} (ht : t ∈ Icc (i.val : ℝ) ((i.val : ℝ) + 1)) :
    anj p t = AffineMap.lineMap (p i.castSucc) (p i.succ)
      (t - i.val) := by
  have hi : aFV (k + 2) (i.val : ℤ) = i.castSucc :=
    cKO i.castSucc
  have hnext : finRotate (k + 2) i.castSucc = i.succ := finRotate_of_lt i.isLt
  simpa only [hi, Int.cast_natCast, Polygon.edgePath, hnext] using
    drT p (i.val : ℤ) (by simpa only [Int.cast_natCast] using ht)
private theorem adog {n : ℕ} {p : Polygon E (n + 2)}
    (hp : aq8 p) (a b : Fin (n + 2)) :
    (anj p '' Icc (min (a.val : ℝ) (b.val : ℝ))
      (max (a.val : ℝ) (b.val : ℝ))) \ {p a, p b} =
    anj p '' Ioo (min (a.val : ℝ) (b.val : ℝ))
      (max (a.val : ℝ) (b.val : ℝ)) := by
  have hindex (i : Fin (n + 2)) : (i.val : ℝ) ∈ Icc (0 : ℝ) (n + 1 : ℕ) := by
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast (show i.val ≤ n + 1 from by omega)⟩
  have ahM {t : ℝ}
      (ht : t ∈ Icc (min (a.val : ℝ) (b.val : ℝ)) (max (a.val : ℝ) (b.val : ℝ))) :
      t ∈ Icc (0 : ℝ) (n + 1 : ℕ) :=
    ⟨(le_min (hindex a).1 (hindex b).1).trans ht.1,
      ht.2.trans (max_le (hindex a).2 (hindex b).2)⟩
  ext x
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hnot⟩
    have hta : t ≠ (a.val : ℝ) := fun h =>
      hnot (Or.inl (h ▸ bsb p a))
    have htb : t ≠ (b.val : ℝ) := fun h =>
      hnot (Or.inr (h ▸ bsb p b))
    refine ⟨t, ?_, rfl⟩
    rcases le_total (a.val : ℝ) (b.val : ℝ) with hab | hba
    · simp only [min_eq_left hab, max_eq_right hab, mem_Icc, mem_Ioo] at ht ⊢
      exact ⟨lt_of_le_of_ne ht.1 hta.symm, lt_of_le_of_ne ht.2 htb⟩
    · simp only [min_eq_right hba, max_eq_left hba, mem_Icc, mem_Ioo] at ht ⊢
      exact ⟨lt_of_le_of_ne ht.1 htb.symm, lt_of_le_of_ne ht.2 hta⟩
  · rintro ⟨t, ht, rfl⟩
    have hne : t ≠ (a.val : ℝ) ∧ t ≠ (b.val : ℝ) := by
      rcases le_total (a.val : ℝ) (b.val : ℝ) with hab | hba
      · simp only [min_eq_left hab, max_eq_right hab, mem_Ioo] at ht
        exact ⟨ne_of_gt ht.1, ne_of_lt ht.2⟩
      · simp only [min_eq_right hba, max_eq_left hba, mem_Ioo] at ht
        exact ⟨ne_of_lt ht.2, ne_of_gt ht.1⟩
    refine ⟨⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩, ?_⟩
    rintro (ha | hb)
    · exact hne.1 (hp.dGH (ahM ⟨ht.1.le, ht.2.le⟩)
        (hindex a) (ha.trans (bsb p a).symm))
    · exact hne.2 (hp.dGH (ahM ⟨ht.1.le, ht.2.le⟩)
        (hindex b) (hb.trans (bsb p b).symm))
theorem aq8.nso {n : ℕ}
    {p : Polygon E (n + 2)} (hp : aq8 p)
    (a b : Fin (n + 2)) (hab : a ≠ b) :
    ∃ k : ℕ, ∃ q : Polygon E (k + 2), k + 1 = Nat.dist a.val b.val ∧
      aq8 q ∧ q 0 = p a ∧ q (Fin.last (k + 1)) = p b ∧
      (∀ j : Fin (k + 2), q j = anj p
        (if a < b then (a.val : ℝ) + j.val else (a.val : ℝ) - j.val)) ∧
      (∀ t ∈ Icc (0 : ℝ) (k + 1 : ℕ), anj q t =
        anj p (if a < b then (a.val : ℝ) + t else (a.val : ℝ) - t)) ∧
      aul q = anj p ''
        Icc (min (a.val : ℝ) (b.val : ℝ)) (max (a.val : ℝ) (b.val : ℝ)) ∧
      aul q \ {p a, p b} = anj p ''
        Ioo (min (a.val : ℝ) (b.val : ℝ)) (max (a.val : ℝ) (b.val : ℝ)) := by
  have habv : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have akF := Nat.dist_pos_of_ne habv
  let k := Nat.dist a.val b.val - 1
  have hk : k + 1 = Nat.dist a.val b.val := by dsimp only [k]; omega
  have hinc (h : a < b) : a.val + (k + 1) = b.val := by
    rw [Nat.dist_eq_sub_of_le (show a.val ≤ b.val from h.le)] at hk
    omega
  have hdec (h : ¬ a < b) : b.val + (k + 1) = a.val := by
    rw [Nat.dist_eq_sub_of_le_right (show b.val ≤ a.val from le_of_not_gt h)] at hk
    omega
  let f : Fin (k + 2) → Fin (n + 2) := fun j =>
    ⟨if a < b then a.val + j.val else a.val - j.val, by
      split_ifs with h
      · have := hinc h
        omega
      · have := hdec h
        omega⟩
  let e : Fin (k + 1) → Fin (n + 1) := fun j =>
    ⟨if a < b then a.val + j.val else a.val - j.val - 1, by
      split_ifs with h
      · have := hinc h
        omega
      · have := hdec h
        omega⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    have hval := congrArg Fin.val hij
    apply Fin.ext
    by_cases h : a < b
    · simp only [f, if_pos h] at hval
      omega
    · simp only [f, if_neg h] at hval
      have := hdec h
      omega
  have cqH : Function.Injective e := by
    intro i j hij
    have hval := congrArg Fin.val hij
    apply Fin.ext
    by_cases h : a < b
    · simp only [e, if_pos h] at hval
      omega
    · simp only [e, if_neg h] at hval
      have := hdec h
      omega
  have fO : f 0 = a := by
    apply Fin.ext
    simp only [f, Fin.val_zero, add_zero, Nat.sub_zero, ite_self]
  have hlast : f (Fin.last (k + 1)) = b := by
    apply Fin.ext
    by_cases h : a < b
    · simp only [f, if_pos h, Fin.val_last]
      exact hinc h
    · simp only [f, if_neg h, Fin.val_last]
      have := hdec h
      omega
  have g1w (h : a < b) (j : Fin (k + 1)) :
      f j.castSucc = (e j).castSucc ∧ f j.succ = (e j).succ := by
    constructor <;> apply Fin.ext <;>
      simp only [f, e, if_pos h, Fin.val_castSucc, Fin.val_succ]
    omega
  have g1x (h : ¬ a < b) (j : Fin (k + 1)) :
      f j.castSucc = (e j).succ ∧ f j.succ = (e j).castSucc := by
    have := hdec h
    constructor <;> apply Fin.ext <;>
      simp only [f, e, if_neg h, Fin.val_castSucc, Fin.val_succ] <;> omega
  let q : Polygon E (k + 2) := ⟨fun j => p (f j)⟩
  have u6 (j : Fin (k + 1)) : q.edgeSet ℝ j.castSucc = p.edgeSet ℝ (e j).castSucc := by
    rw [aCK, aCK]
    change segment ℝ (p (f j.castSucc)) (p (f j.succ)) = _
    by_cases h : a < b
    · rw [(g1w h j).1, (g1w h j).2]
    · rw [(g1x h j).1, (g1x h j).2, segment_symm]
  have rP (j : Fin (k + 1)) :
      ({q j.castSucc, q j.succ} : Set E) = {p (e j).castSucc, p (e j).succ} := by
    change ({p (f j.castSucc), p (f j.succ)} : Set E) = _
    by_cases h : a < b
    · rw [(g1w h j).1, (g1w h j).2]
    · rw [(g1x h j).1, (g1x h j).2, pair_comm]
  have hq : aq8 q := by
    refine ⟨hp.aTP.comp hfinj, ?_⟩
    intro i j hij x hx
    rw [u6 i, u6 j] at hx
    rw [rP i, rP j]
    exact hp.bt3 _ _ (fun h => hij (cqH h)) hx
  have aeu (j : Fin (k + 2)) : q j = anj p
      (if a < b then (a.val : ℝ) + j.val else (a.val : ℝ) - j.val) := by
    change p (f j) = _
    rw [← bsb p (f j)]
    congr 1
    by_cases h : a < b
    · simp only [f, if_pos h, Nat.cast_add]
    · have hj : j.val ≤ a.val := by have := hdec h; omega
      simp only [f, if_neg h, Nat.cast_sub hj]
  have apA (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (k + 1 : ℕ)) :
      anj q t = anj p
        (if a < b then (a.val : ℝ) + t else (a.val : ℝ) - t) := by
    obtain ⟨i, hi⟩ := adof ht
    by_cases h : a < b
    · have heval : ((e i).val : ℝ) = (a.val : ℝ) + i.val := by
        simp only [e, if_pos h, Nat.cast_add]
      have hint : (a.val : ℝ) + t ∈ Icc ((e i).val : ℝ) (((e i).val : ℝ) + 1) := by
        rw [heval]
        constructor <;> linarith [hi.1, hi.2]
      rw [if_pos h, kyg q i hi, kyg p (e i) hint]
      change AffineMap.lineMap (p (f i.castSucc)) (p (f i.succ)) (t - i.val) = _
      rw [(g1w h i).1, (g1w h i).2, heval]
      congr 1
      ring
    · have hiA : i.val + 1 ≤ a.val := by have := hdec h; omega
      have heval : ((e i).val : ℝ) = (a.val : ℝ) - i.val - 1 := by
        simp only [e, if_neg h, Nat.cast_sub (show 1 ≤ a.val - i.val from by omega),
          Nat.cast_sub (show i.val ≤ a.val from by omega), Nat.cast_one]
      have hint : (a.val : ℝ) - t ∈ Icc ((e i).val : ℝ) (((e i).val : ℝ) + 1) := by
        rw [heval]
        constructor <;> linarith [hi.1, hi.2]
      rw [if_neg h, kyg q i hi, kyg p (e i) hint]
      change AffineMap.lineMap (p (f i.castSucc)) (p (f i.succ)) (t - i.val) = _
      rw [(g1x h i).1, (g1x h i).2, heval]
      rw [show (a.val : ℝ) - t - ((a.val : ℝ) - i.val - 1) = 1 - (t - i.val) by ring]
      exact (AffineMap.lineMap_apply_one_sub _ _ _).symm
  have himage : (fun t : ℝ => if a < b then (a.val : ℝ) + t else (a.val : ℝ) - t) ''
      Icc (0 : ℝ) (k + 1 : ℕ) =
      Icc (min (a.val : ℝ) (b.val : ℝ)) (max (a.val : ℝ) (b.val : ℝ)) := by
    by_cases h : a < b
    · have f8X : (a.val : ℝ) ≤ b.val := by exact_mod_cast h.le
      have uj : (a.val : ℝ) + (k + 1 : ℕ) = b.val := by exact_mod_cast hinc h
      simp only [if_pos h, min_eq_left f8X, max_eq_right f8X]
      ext t
      constructor
      · rintro ⟨u, hu, rfl⟩
        constructor <;> linarith [hu.1, hu.2]
      · intro ht
        exact ⟨t - a.val, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩
    · have f8X : (b.val : ℝ) ≤ a.val := by exact_mod_cast le_of_not_gt h
      have uj : (b.val : ℝ) + (k + 1 : ℕ) = a.val := by exact_mod_cast hdec h
      simp only [if_neg h, min_eq_right f8X, max_eq_left f8X]
      ext t
      constructor
      · rintro ⟨u, hu, rfl⟩
        constructor <;> linarith [hu.1, hu.2]
      · intro ht
        exact ⟨a.val - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by ring⟩
  have fq : aul q = anj p ''
      Icc (min (a.val : ℝ) (b.val : ℝ)) (max (a.val : ℝ) (b.val : ℝ)) := by
    rw [← ggM q, ← himage, image_image]
    exact image_congr apA
  refine ⟨k, q, hk, hq, ?_, ?_, aeu, apA, fq, ?_⟩
  · change p (f 0) = p a
    rw [fO]
  · change p (f (Fin.last (k + 1))) = p b
    rw [hlast]
  · rw [fq]
    exact adog hp a b
end PoincareMT.M25.abJ
end
section
set_option autoImplicit true
open Poincare.Manifold.kG.Plane
local macro "hp.exists_polygon_of_boundary_path_and_crosscut" : term =>
  `($(Lean.mkIdent `PoincareMT.M25.abJ.amq.exists_polygon_of_boundary_path_and_crosscut) $(Lean.mkIdent `hp))
local macro "hp.polygonCyclicPathBoundary_inter" : term =>
  `($(Lean.mkIdent `PoincareMT.M25.abJ.amq.polygonCyclicPathBoundary_inter) $(Lean.mkIdent `hp))
local macro "hp.exists_local_regions_eq_of_boundary_agreement" : term =>
  `($(Lean.mkIdent `PoincareMT.M25.abJ.amq.exists_local_regions_eq_of_boundary_agreement) $(Lean.mkIdent `hp))
local macro "hp.crosscut_intersects_preconnected" : term =>
  `($(Lean.mkIdent `PoincareMT.M25.abJ.amq.crosscut_intersects_preconnected) $(Lean.mkIdent `hp))
local macro "hp.crosscut_intersects_continuous" : term =>
  `($(Lean.mkIdent `PoincareMT.M25.abJ.amq.crosscut_intersects_continuous) $(Lean.mkIdent `hp))
local macro "hp.vertex_mem_polygonCyclicPathBoundary_iff" : term =>
  `($(Lean.mkIdent `PoincareMT.M25.abJ.amq.vertex_mem_polygonCyclicPathBoundary_iff) $(Lean.mkIdent `hp))
set_option autoImplicit false
open Set
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qf E] [Ql ℝ E]
  [FiniteDimensional ℝ E] {n m : ℕ} {p : Polygon E n} {q : Polygon E (m + 2)}
theorem amq.crosscut_intersects_preconnected
    (hp : amq p) (hq : aq8 q) (hdim : Module.finrank ℝ E = 2)
    (a b : Fin n) (hab : b ≠ a) (fO : q 0 = p a)
    (hlast : q (Fin.last (m + 1)) = p b)
    (lU : aul q \ {p a, p b} ⊆ awZ p)
    (S : Set E) (hS : IsPreconnected S) (hSI : S ⊆ awZ p) (r s : E)
    (hr : r ∈ cNj p a b \ {p a, p b})
    (hs : s ∈ cNj p b a \ {p a, p b})
    (hrS : r ∈ closure S) (hsS : s ∈ closure S) :
    (S ∩ (aul q \ {p a, p b})).Nonempty := by
  classical
  have kO : Disjoint (aul q \ {p a, p b}) (p.boundary ℝ) :=
    Set.disjoint_left.mpr fun _ hx hxB => (lU hx).1 hxB
  obtain ⟨P, hP, hPB⟩ :=
    hp.exists_polygon_of_boundary_path_and_crosscut hq a b hab fO hlast kO
  have rP : ({p a, p b} : Set E) ⊆ p.boundary ℝ := by
    rintro x (rfl | rfl) <;> exact cDn p _
  have fq : P.boundary ℝ ⊆ closure (awZ p) := by
    rw [hPB, hp.frf hdim]
    intro x hx
    rcases hx with hx | hx
    · exact Or.inr (g1y p a b hx)
    · by_cases he : x ∈ ({p a, p b} : Set E)
      · exact Or.inr (rP he)
      · exact Or.inl (lU ⟨hx, he⟩)
  have hPI := (hp.msp hP hdim fq).1
  have kS {x : E} (hxB : x ∈ p.boundary ℝ) (hxE : x ∉ ({p a, p b} : Set E)) :
      x ∉ aul q := fun hxA => (lU ⟨hxA, hxE⟩).1 hxB
  have hrB := g1y p a b hr.1
  have hsB := g1y p b a hs.1
  have hrM : r ∉ cNj p b a := fun hrM =>
    hr.2 ((hp.polygonCyclicPathBoundary_inter a b hab) ▸ ⟨hr.1, hrM⟩)
  have hsL : s ∉ cNj p a b := fun hsL =>
    hs.2 ((hp.polygonCyclicPathBoundary_inter a b hab) ▸ ⟨hsL, hs.1⟩)
  let V := (aul q ∪ cNj p b a)ᶜ
  have hV : IsOpen V := ((adn0 q).union
    (adoN p b a)).isClosed.isOpen_compl
  have hrV : r ∈ V := fun hh => hh.elim (kS hrB hr.2) hrM
  have heq (z : E) (hz : z ∈ V) : z ∈ p.boundary ℝ ↔ z ∈ P.boundary ℝ := by
    rw [← adoP p a b hab, hPB]
    constructor
    · rintro (hzL | hzM)
      · exact Or.inl hzL
      · exact (hz (Or.inr hzM)).elim
    · rintro (hzL | hzA)
      · exact Or.inl hzL
      · exact (hz (Or.inl hzA)).elim
  obtain ⟨W, hW, hrW, _, hWI, _⟩ :=
    hp.exists_local_regions_eq_of_boundary_agreement hP hdim fq r hrB V hV hrV heq
  obtain ⟨x, hxW, hxS⟩ := mem_closure_iff.mp hrS W hW hrW
  have hxP : x ∈ awZ P :=
    (show x ∈ W ∩ awZ P from hWI ▸ ⟨hxW, hSI hxS⟩).2
  obtain ⟨hIP, hOP, _, _, hdis, hcover, _⟩ := hP.cK2 hdim
  have hsPB : s ∉ P.boundary ℝ := by
    rw [hPB]
    exact fun hh => hh.elim hsL (kS hsB hs.2)
  have hsIP : s ∉ awZ P := fun hh => (hPI hh).1 hsB
  have hsOP : s ∈ aHy P :=
    (show s ∈ awZ P ∪ aHy P from hcover.symm ▸ hsPB).resolve_left hsIP
  have hsclosed : s ∉ closure (awZ P) := by
    rwa [hP.j6Z hdim] at hsOP
  by_contra aso
  have adpM : S ⊆ awZ P ∪ aHy P := by
    rw [hcover]
    intro z hz hzP
    rcases hPB ▸ hzP with hzL | hzA
    · exact (hSI hz).1 (g1y p a b hzL)
    · exact aso ⟨z, hz, hzA, fun he => (hSI hz).1 (rP he)⟩
  exact hsclosed (closure_mono
    (hS.subset_left_of_subset_union hIP hOP hdis adpM ⟨x, hxS, hxP⟩) hsS)
theorem amq.crosscut_intersects_continuous
    (hp : amq p) (hq : aq8 q) (hdim : Module.finrank ℝ E = 2)
    (a b : Fin n) (hab : b ≠ a) (fO : q 0 = p a)
    (hlast : q (Fin.last (m + 1)) = p b)
    (lU : aul q \ {p a, p b} ⊆ awZ p)
    (f : ℝ → E) (hf : Qu f (Icc 0 1)) (r s : E) (hf0 : f 0 = r) (hf1 : f 1 = s)
    (hfI : f '' Ioo 0 1 ⊆ awZ p)
    (hr : r ∈ cNj p a b \ {p a, p b})
    (hs : s ∈ cNj p b a \ {p a, p b}) :
    ∃ t ∈ Ioo (0 : ℝ) 1, f t ∈ aul q \ {p a, p b} := by
  have hcl : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo (by norm_num)
  have hfc : Qu f (closure (Ioo (0 : ℝ) 1)) := hcl.symm ▸ hf
  have himage : f '' Icc (0 : ℝ) 1 ⊆ closure (f '' Ioo 0 1) := hcl ▸ hfc.image_closure
  have hrcl : r ∈ closure (f '' Ioo (0 : ℝ) 1) :=
    himage ⟨0, by constructor <;> norm_num, hf0⟩
  have hscl : s ∈ closure (f '' Ioo (0 : ℝ) 1) :=
    himage ⟨1, by constructor <;> norm_num, hf1⟩
  obtain ⟨x, ⟨t, ht, htx⟩, hx⟩ := hp.crosscut_intersects_preconnected hq hdim a b hab
    fO hlast lU (f '' Ioo 0 1)
    (isPreconnected_Ioo.image f (hf.mono Ioo_subset_Icc_self)) hfI r s hr hs hrcl hscl
  exact ⟨t, ht, htx.symm ▸ hx⟩
theorem amq.crosscut_intersects_continuous_of_cyclic_order
    (hp : amq p) (hq : aq8 q) (hdim : Module.finrank ℝ E = 2)
    (a b c d : Fin n) (fO : q 0 = p a) (hlast : q (Fin.last (m + 1)) = p b)
    (lU : aul q \ {p a, p b} ⊆ awZ p)
    (f : ℝ → E) (hf : Qu f (Icc 0 1)) (hf0 : f 0 = p c) (hf1 : f 1 = p d)
    (hfI : f '' Ioo 0 1 ⊆ awZ p)
    (hac : 0 < atr a c) (hcb : atr a c < atr a b)
    (hbd : atr a b < atr a d) :
    ∃ t ∈ Ioo (0 : ℝ) 1, f t ∈ aul q \ {p a, p b} := by
  have hab : b ≠ a := by
    intro hh
    rw [hh, gOm] at hcb
    omega
  have kvK : p c ∉ ({p a, p b} : Set E) := by
    rintro (hh | hh)
    · have hca := hp.aTP hh
      rw [hca, gOm] at hac
      omega
    · have hce := hp.aTP hh
      rw [hce] at hcb
      omega
  have adpP : p d ∉ ({p a, p b} : Set E) := by
    rintro (hh | hh)
    · have hda := hp.aTP hh
      rw [hda, gOm] at hbd
      omega
    · have hdb := hp.aTP hh
      rw [hdb] at hbd
      omega
  have ano : atr b d < atr b a := by
    rw [j6R a b d, if_neg (by omega)]
    have hsum := iIj a b hab
    have hdlt := cK1 a d
    omega
  exact hp.crosscut_intersects_continuous hq hdim a b hab fO hlast lU
    f hf (p c) (p d) hf0 hf1 hfI
    ⟨(hp.vertex_mem_polygonCyclicPathBoundary_iff a b hab c).mpr hcb.le, kvK⟩
    ⟨(hp.vertex_mem_polygonCyclicPathBoundary_iff b a hab.symm d).mpr ano.le, adpP⟩
end PoincareMT.M25.abJ
end
section
open Set Metric Filter
open scoped ContDiff Manifold Topology
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qf E] [Ja ℝ E]
variable [FiniteDimensional ℝ E]
theorem rSp (e : Qw E E)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hsource : sphere (0 : E) 1 ⊆ e.source)
    (nT : ∀ x ∈ sphere (0 : E) 1, e x = x)
    (hout : ∀ x ∈ sphere (0 : E) 1,
      ∀ᶠ y in 𝓝 x, 1 ≤ ‖y‖ → 1 ≤ ‖e y‖) :
    ∃ F : Qx 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞,
      (∀ x ∈ sphere (0 : E) 1, F x = x) ∧
      (∀ᶠ x in 𝓝ˢ (sphere (0 : E) 1), F x = e x) ∧
      F '' ball (0 : E) 1 = ball 0 1 ∧
      F '' closedBall (0 : E) 1 = closedBall 0 1 ∧
      ∃ C : Set E, Qn C ∧ ∀ x, x ∉ C → F x = x := by
  have hn (x : E) (hx : x ∈ sphere (0 : E) 1) :
      0 < inner ℝ x (fderiv ℝ e x x) := by
    obtain ⟨A, hA⟩ := adqc e he hi (hsource hx)
    apply adqd e (mem_sphere_zero_iff_norm.mp hx)
      hA.differentiableAt
      (Filter.Eventually.of_forall fun y hy => nT y (mem_sphere_zero_iff_norm.mpr hy))
      (by rw [hA.fderiv]; exact A.injective) (hout x hx)
  obtain ⟨Φ, hΦ, hzero, hfix, iJ, C, hC, hsupport⟩ :=
    adqe e e.open_source hsource he nT hn
  have ahJ := adqf (fun t => (Φ t).toHomeomorph)
    (fun x => (hΦ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn)
    hzero (fun t ht x hx => hfix t ht x (mem_sphere_zero_iff_norm.mpr hx))
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  exact ⟨Φ 1, hfix 1 (by norm_num), iJ, ahJ.1, ahJ.2,
    C, hC, hsupport 1⟩
end PoincareMT.M25.abJ
end
section
noncomputable section
open Set Metric CategoryTheory HomologicalComplex
open scoped Topology unitInterval
universe u
namespace Poincare.Topology.Orientation.ProjectivePlane
open Poincare.Topology
variable {E : Type u} [Qf E] [Ja Real E]
  [FiniteDimensional Real E]
def ggX (R : E ≃ₗᵢ[Real] E) : C(sphere (0 : E) 1, sphere (0 : E) 1) := by
  have hR (x : sphere (0 : E) 1) : R x.val ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, R.norm_map]
    exact mem_sphere_zero_iff_norm.mp x.property
  exact ⟨fun x => ⟨R x.val, hR x⟩,
    (R.continuous.comp continuous_subtype_val).subtype_mk hR⟩
def cXv (p : sphere (0 : E) 1) : E ≃ₗᵢ[Real] E :=
  (Real ∙ p.val)ᗮ.reflection
omit [FiniteDimensional Real E] in
@[simp]
theorem rXp (p : sphere (0 : E) 1) : cXv p p.val = -p.val :=
  Submodule.reflection_orthogonalComplement_singleton_eq_neg p.val
omit [FiniteDimensional Real E] in
theorem ntB (p : sphere (0 : E) 1) :
    MapsTo (ggX (cXv p)) ({p}ᶜ : Set (sphere (0 : E) 1))
      ({-p}ᶜ : Set (sphere (0 : E) 1)) := by
  intro x hx he
  apply hx
  apply Subtype.ext
  apply (cXv p).injective
  exact (congrArg Subtype.val he).trans (rXp p).symm
omit [FiniteDimensional Real E] in
theorem ntC (p : sphere (0 : E) 1) :
    MapsTo (ggX (cXv p)) ({-p}ᶜ : Set (sphere (0 : E) 1))
      ({p}ᶜ : Set (sphere (0 : E) 1)) := by
  intro x hx he
  apply hx
  apply Subtype.ext
  apply (cXv p).injective
  have koB : (cXv p) ((-p : sphere (0 : E) 1).val) = p.val := by
    rw [coe_neg_sphere, map_neg, rXp, neg_neg]
  exact (congrArg Subtype.val he).trans koB.symm
omit [FiniteDimensional Real E] in
theorem rXq (p x : sphere (0 : E) 1) :
    (Real ∙ p.val)ᗮ.starProjection x.val ≠ 0 ↔ x ≠ p ∧ x ≠ -p := by
  constructor
  · intro h
    constructor
    · rintro rfl
      exact h (Submodule.starProjection_orthogonalComplement_singleton_eq_zero _)
    · rintro rfl
      apply h
      simp only [coe_neg_sphere, map_neg,
        Submodule.starProjection_orthogonalComplement_singleton_eq_zero, neg_zero]
  · rintro ⟨hx, hx'⟩ hzero
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal] at hzero
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hzero
    have hn : |a| = 1 := by
      have hn := congrArg norm ha
      simpa only [norm_smul, Real.norm_eq_abs,
        mem_sphere_zero_iff_norm.mp p.property,
        mem_sphere_zero_iff_norm.mp x.property, mul_one] using hn
    by_cases ha0 : 0 ≤ a
    · have ha1 : a = 1 := by simpa only [abs_of_nonneg ha0] using hn
      apply hx
      apply Subtype.ext
      simpa only [ha1, one_smul] using ha.symm
    · have ha1 : a = -1 := by rw [abs_of_neg (lt_of_not_ge ha0)] at hn; linarith
      apply hx'
      apply Subtype.ext
      simpa only [ha1, neg_one_smul, coe_neg_sphere] using ha.symm
omit [FiniteDimensional Real E] in
theorem adwj (p : sphere (0 : E) 1) :
    (ContinuousMap.id (↥(({p}ᶜ : Set (sphere (0 : E) 1)) ∩ {-p}ᶜ))).Homotopic
      (i7C {p}ᶜ {-p}ᶜ (ggX (cXv p))
        (ntB p) (ntC p)) := by
  let K : Submodule Real E := (Real ∙ p.val)ᗮ
  let U : Set (sphere (0 : E) 1) := {p}ᶜ ∩ {-p}ᶜ
  let R := cXv p
  have hPP (x : E) : K.starProjection (K.starProjection x) = K.starProjection x :=
    Submodule.starProjection_eq_self_iff.mpr (K.orthogonalProjectionOnto x).property
  have hPR (x : E) : K.starProjection (R x) = K.starProjection x := by
    change K.starProjection (2 • K.starProjection x - x) = _
    rw [map_sub, map_nsmul, hPP]
    simp [two_smul]
  let v (z : unitInterval × U) : E :=
    (1 - (z.1 : Real)) • z.2.val.val + (z.1 : Real) • R z.2.val.val
  have hPv (z : unitInterval × U) : K.starProjection (v z) = K.starProjection z.2.val.val := by
    simp only [v, map_add, map_smul, hPR]
    rw [← add_smul]
    simp
  have hPx (x : U) : K.starProjection x.val.val ≠ 0 :=
    (rXq p x.val).mpr x.property
  have hv (z : unitInterval × U) : v z ≠ 0 := by
    intro he
    apply hPx z.2
    rw [← hPv z, he, map_zero]
  have hn (z : unitInterval × U) : ‖v z‖ ≠ 0 := norm_ne_zero_iff.mpr (hv z)
  let q (z : unitInterval × U) : sphere (0 : E) 1 :=
    ⟨‖v z‖⁻¹ • v z, by simp [norm_smul, hn z]⟩
  have hq (z : unitInterval × U) : q z ∈ U := by
    apply (rXq p (q z)).mp
    change K.starProjection (‖v z‖⁻¹ • v z) ≠ 0
    rw [map_smul, hPv]
    exact smul_ne_zero (inv_ne_zero (hn z)) (hPx z.2)
  have bHN : Continuous v := by dsimp [v]; fun_prop
  refine ⟨{
    toFun := fun z => ⟨q z, hq z⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · exact (((bHN.norm.inv₀ hn).smul bHN).subtype_mk _).subtype_mk _
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    change ‖v (0, x)‖⁻¹ • v (0, x) = x.val.val
    simp [v, mem_sphere_zero_iff_norm.mp x.val.property]
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    change ‖v (1, x)‖⁻¹ • v (1, x) = R x.val.val
    simp [v, R.norm_map, mem_sphere_zero_iff_norm.mp x.val.property]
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
theorem qvK
    {h : S2 → Real} (hh : Qg (𝓡 2) 𝓘(Real, Real) ∞ h)
    {p : S2} (hunique : ∀ q, h q = h p →
      mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0 → q = p)
    (e : Qw E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : Qo (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qo (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, h (e x) = h p - x 0 ^ 2 + x 1 ^ 2)
    {r : Real} (hr : 0 < r) (hrs : agC r ⊆ e.source)
    (H : S2 → Real)
    (acP : ∀ q ∈ connectedComponentIn (h ⁻¹' {h p}) p \ e '' aiU r,
      H =ᶠ[𝓝 q] h) :
    let K := connectedComponentIn (h ⁻¹' {h p}) p \ e '' aiU r
    let B := range (fun i : Fin 2 × Fin 2 => e (contact r i))
    B ⊆ K ∧
      (∀ q ∈ K \ B, ∃ W : Set S2, IsOpen W ∧ q ∈ W ∧ W ∩ H ⁻¹' {h p} ⊆ K) ∧
      ∀ q ∈ B, ∃ (δ : Real) (α : Real → S2), 0 < δ ∧
        Qu α (Ioo (-δ) δ) ∧ α 0 = q ∧ InjOn α (Ioo (-δ) δ) ∧
        α '' Ioo (-δ) δ ⊆ H ⁻¹' {h p} ∧
        ∀ t ∈ Ioo (-δ) δ, α t ∈ K ↔ 0 ≤ t := by
  let K := connectedComponentIn (h ⁻¹' {h p}) p \ e '' aiU r
  let B := range (fun i : Fin 2 × Fin 2 => e (contact r i))
  obtain ⟨_, fq, _, _, _, _⟩ :=
    iIU hh hunique e he0 hep zF hr hrs
  have hBK : B ⊆ K := by
    change range (fun i => e (contact r i)) ⊆ K
    rw [← fq]
    exact inter_subset_left
  obtain ⟨O, hO, hCO, oW⟩ :=
    zLa hh hunique e he0 hep zF
  have hclosed : IsClosed (e '' agC r) :=
    ((gNM hr.le).image_of_continuousOn (e.continuousOn.mono hrs)).isClosed
  refine ⟨hBK, ?_, ?_⟩
  · intro q hq
    obtain ⟨V, hVeq, hV, hqV⟩ := _root_.mem_nhds_iff.mp (acP q hq.1)
    have bDc : q ∉ e '' agC r := by
      intro hqp
      exact hq.2 (fq ▸ (show q ∈ K ∩ e '' agC r from ⟨hq.1, hqp⟩))
    refine ⟨(O \ e '' agC r) ∩ V,
      (hO.inter hclosed.isOpen_compl).inter hV, ⟨⟨hCO hq.1.1, bDc⟩, hqV⟩, ?_⟩
    rintro y ⟨⟨⟨hyO, aoF⟩, hyV⟩, hyH⟩
    have hyh : h y = h p := (hVeq hyV).symm.trans hyH
    refine ⟨oW ▸ (show y ∈ O ∩ h ⁻¹' {h p} from ⟨hyO, hyh⟩), ?_⟩
    exact fun hy => aoF (image_mono (bJP r) hy)
  · rintro q ⟨i, rfl⟩
    obtain ⟨δ, hδ, _, W, _, _, hα, hinj, zLo, _, _, kF⟩ :=
      qvE e he hei hr hrs zF i
    let α : Real → S2 := fun t => e ((1 + t) • contact r i)
    have hα0 : α 0 = e (contact r i) := by simp [α]
    have hzero : (0 : Real) ∈ Ioo (-δ) δ := ⟨neg_neg_of_pos hδ, hδ⟩
    have hcont : ContinuousAt α 0 :=
      hα.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hzero)
    have ae3 : ∀ᶠ t in 𝓝 (0 : Real), H (α t) = h (α t) :=
      hcont.eventually (by simpa [α, Filter.EventuallyEq] using acP _ (hBK ⟨i, rfl⟩))
    obtain ⟨s, hs, hseq⟩ := Metric.eventually_nhds_iff.mp ae3
    let d := min δ s / 2
    have hd : 0 < d := half_pos (lt_min hδ hs)
    have hdδ : d < δ := lt_of_lt_of_le (half_lt_self (lt_min hδ hs)) (min_le_left _ _)
    have hds : d < s := lt_of_lt_of_le (half_lt_self (lt_min hδ hs)) (min_le_right _ _)
    have hsub : Ioo (-d) d ⊆ Ioo (-δ) δ := by
      intro t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨d, α, hd, hα.continuousOn.mono hsub, hα0, hinj.mono hsub, ?_, ?_⟩
    · rintro y ⟨t, ht, rfl⟩
      change H (α t) = h p
      rw [hseq (show dist t 0 < s by
        rw [Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
      exact (zLo.symm ▸ mem_image_of_mem α (hsub ht)).2
    · intro t ht
      simpa only [hep] using kF t (hsub ht)
end Poincare.Manifold.kG.ahp
end
end
section
open Set
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qf E] [Ql ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} {p : Polygon E n}
theorem amq.zFa (hp : amq p)
    (hdim : Module.finrank ℝ E = 2) (a : Fin n)
    (hdiag : Disjoint (openSegment ℝ (p a) (p ((finRotate n)^[2] a))) (p.boundary ℝ))
    (acW : segment ℝ (p a) (p ((finRotate n)^[2] a)) ⊆ closure (awZ p)) :
    eez p (finRotate n a) ∧
      aBo p (finRotate n a) ⊆ closure (awZ p) := by
  let q : Polygon E 3 := bM3 p a 2
  let c := finRotate n a
  let b := (finRotate n)^[2] a
  have hq : amq q := hp.msl a 2 (by omega)
    (by have := hp.three_le; omega) hdiag
  have hq0 : q 0 = p a := rfl
  have hq1 : q 1 = p c := rfl
  have hq2 : q 2 = p b := rfl
  have hpred : (finRotate n).symm c = a := (finRotate n).symm_apply_apply a
  have hsucc : finRotate n c = b := rfl
  have zFb : aBo p c = convexHull ℝ (range q) := by
    unfold aBo
    rw [hpred, hsucc]
    apply congrArg (convexHull ℝ)
    ext x
    constructor
    · rintro (hx | hx | hx)
      · exact ⟨1, hq1.trans hx.symm⟩
      · exact ⟨0, hq0.trans hx.symm⟩
      · exact ⟨2, hq2.trans hx.symm⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inr (Or.inl hq0)
      · exact Or.inl hq1
      · exact Or.inr (Or.inr hq2)
  have fq : q.boundary ℝ ⊆
      p.edgeSet ℝ a ∪ p.edgeSet ℝ c ∪ segment ℝ (p a) (p b) := by
    intro x hx
    obtain ⟨i, hi⟩ := (cK0 q x).mp hx
    fin_cases i
    · change x ∈ (bM3 p a 2).edgeSet ℝ (0 : Fin 2).castSucc at hi
      rw [ez7] at hi
      exact Or.inl (Or.inl hi)
    · change x ∈ (bM3 p a 2).edgeSet ℝ (1 : Fin 2).castSucc at hi
      rw [ez7] at hi
      exact Or.inl (Or.inr hi)
    · change x ∈ (bM3 p a 2).edgeSet ℝ (Fin.last 2) at hi
      rw [iIi, segment_symm] at hi
      exact Or.inr hi
  have hB : q.boundary ℝ ⊆ closure (awZ p) := by
    intro x hx
    rcases fq hx with (ha | hc) | hd
    · rw [hp.frf hdim]
      exact Or.inr (bGN p a ha)
    · rw [hp.frf hdim]
      exact Or.inr (bGN p c hc)
    · exact acW hd
  have aF5 := hp.msp hq hdim hB
  have j6W : aBo p c = closure (awZ q) :=
    zFb.trans (hq.msv hdim).symm
  refine ⟨?_, ?_⟩
  · change aBo p c ∩ p.boundary ℝ = _
    apply subset_antisymm _ (msu p c)
    rintro x ⟨hxT, hxB⟩
    have hxq : x ∈ closure (awZ q) := j6W ▸ hxT
    rw [hq.frf hdim] at hxq
    have zFc : x ∈ q.boundary ℝ :=
      hxq.resolve_left fun hxI => (aF5.1 hxI).1 hxB
    rcases fq zFc with (ha | hc) | hd
    · left
      rw [hpred, segment_symm]
      exact (aRu p a) ▸ ha
    · right
      exact (aRu p c) ▸ hc
    · rw [← insert_endpoints_openSegment] at hd
      rcases hd with ha | hb | hopen
      · left
        rw [ha, hpred]
        exact right_mem_segment ℝ _ _
      · right
        rw [hb, hsucc]
        exact right_mem_segment ℝ _ _
      · exact (Set.disjoint_left.mp hdiag hopen hxB).elim
  · change aBo p c ⊆ closure (awZ p)
    rw [j6W]
    exact aF5.2
theorem amq.qn2 (hp : amq p)
    (hdim : Module.finrank ℝ E = 2) (hn : 3 < n) (i : Fin n) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ finRotate n i ∧ eez p k ∧
      aBo p k ⊆ closure (awZ p) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have aGe (c d : Fin n) (hcd : d ≠ c)
        (hq : amq (ez8 p c d))
        (cQ : atr c d + 1 < n)
        (abZ : atr d i < atr d c)
        (hdiag : Disjoint (openSegment ℝ (p c) (p d)) (p.boundary ℝ))
        (acW : segment ℝ (p c) (p d) ⊆ closure (awZ p)) :
        ∃ k : Fin n, k ≠ i ∧ k ≠ finRotate n i ∧ eez p k ∧
          aBo p k ⊆ closure (awZ p) := by
      by_cases aGy : atr c d + 1 = 3
      · have zFd : atr c d = 2 := by omega
        have hd : (finRotate n)^[2] c = d := by
          simpa only [zFd] using cUs c d
        obtain ⟨had, hT⟩ := hp.zFa hdim c
          (by simpa only [hd] using hdiag) (by simpa only [hd] using acW)
        let j : Fin (atr c d + 1) := ⟨1, by omega⟩
        have hj0 : j ≠ 0 := by
          intro h
          have hv := congrArg (fun x : Fin (atr c d + 1) => x.val) h
          norm_num [j] at hv
        have bIF : j ≠ Fin.last (atr c d) := by
          intro h
          have hv := congrArg (fun x : Fin (atr c d + 1) => x.val) h
          simp only [j, Fin.val_last] at hv
          omega
        have aHg := qsw c d hcd j hj0 bIF i abZ
        have hj : aN4 c (atr c d) j = finRotate n c := rfl
        rw [hj] at aHg
        exact ⟨finRotate n c, aHg.1, aHg.2, had, hT⟩
      · have abo : 3 < atr c d + 1 := by
          have := hq.three_le
          omega
        obtain ⟨j, bIF, b53, had, hT⟩ :=
          ih _ cQ hq abo (Fin.last (atr c d))
        have hj0 : j ≠ 0 := by simpa only [finRotate_last] using b53
        let l := aN4 c (atr c d) j
        have hpred : (ez8 p c d) ((finRotate (atr c d + 1)).symm j) =
            p ((finRotate n).symm l) :=
          congrArg p (zEZ c _ j hj0)
        have hsucc : (ez8 p c d) (finRotate (atr c d + 1) j) =
            p (finRotate n l) :=
          congrArg p (qsv c _ j bIF)
        have aMn := hp.zE0 c d hq hdim acW
        have aE3 := hq.zE9 hdim j l rfl hpred hsucc
          aMn.1 hT had
        have aHg := qsw c d hcd j hj0 bIF i abZ
        exact ⟨l, aHg.1, aHg.2, aE3⟩
    obtain ⟨e, a, hai, har, hmin, _, hli⟩ := hp.zE1 hdim i
    let X : E →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp e.toContinuousLinearMap
    have hX : Function.Surjective X := by
      intro t
      refine ⟨e.symm (t, 0), ?_⟩
      simp [X]
    have hsupport : ∀ j, X (p a) ≤ X (p j) := hmin
    by_cases hempty : ∀ j, p j ∈ aBo p a →
        j = a ∨ j = (finRotate n).symm a ∨ j = finRotate n a
    · exact ⟨a, hai, har,
        hp.zFe hdim hn a hli X hX hsupport hempty⟩
    · push Not at hempty
      obtain ⟨j, hjT, hja, zFf, zFg⟩ := hempty
      obtain ⟨b, hba, zFh, msw, hopen, acW⟩ :=
        hp.zE8 hdim a hli X hX hsupport
          ⟨j, hja, zFf, zFg, hjT⟩
      have hdiag : Disjoint (openSegment ℝ (p a) (p b)) (p.boundary ℝ) :=
        Set.disjoint_left.mpr fun _ hx hxB => (hopen hx).1 hxB
      obtain ⟨zFi, zFj, zFk, zFl⟩ :=
        hp.zEU a b hba msw zFh hdiag
      have hi : i ∈
          range (fun j : Fin (atr a b) =>
            aN4 a (atr a b) j.castSucc) ∪
          range (fun j : Fin (atr b a) =>
            aN4 b (atr b a) j.castSucc) := by
        rw [(msm a b hba).2]
        exact mem_univ i
      rcases hi with hi | hi
      · apply aGe b a hba.symm zFl zFj
          ((fre a _ (cK1 a b) i).mp hi)
        · simpa only [openSegment_symm] using hdiag
        · simpa only [segment_symm] using acW
      · exact aGe a b hba zFk zFi
          ((fre b _ (cK1 b a) i).mp hi) hdiag acW
end Poincare.Manifold.kG.Plane
end
section
open Set bnj
namespace PreAbstractSimplicialComplex.aAa
variable {ι : Type*} [Fintype ι] {A : PreAbstractSimplicialComplex ι}
theorem abDS (c : A.aAa)
    {s : Finset ι} (hs : s ∈ A.faces) {i : ι} (hi : i ∈ s) (b : ZMod 2) :
    Qh (fun q : {q : A.asf | q.val ∈ aSo s} =>
      (c.bundle.localTriv i).toOpenPartialHomeomorph.symm (q.val, b)) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  obtain ⟨k, hk⟩ := A.f9d q.val
  let U : Set {q : A.asf | q.val ∈ aSo s} :=
    {q | q.val ∈ A.bEf k}
  have hU : IsOpen U := (A.gUD k).preimage continuous_subtype_val
  have hlocal : Qu
      (fun q : {q : A.asf | q.val ∈ aSo s} =>
        (c.bundle.localTriv i).toOpenPartialHomeomorph.symm (q.val, b)) U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hc := (c.sheet k (b + c.value i k)).continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        (fun z : U => z.property))
    apply hc.congr
    intro z
    have hks : k ∈ s := A.fvy z.val.property z.property
    have hindex : c.bundle.indexAt z.val.val ∈ s :=
      A.fvy z.val.property (c.bundle.mem_baseSet_at _)
    have he := c.compose s hs i hi k hks (c.bundle.indexAt z.val.val) hindex
    change (⟨z.val.val, (b + c.value i k) + c.value k (c.bundle.indexAt z.val.val)⟩ :
      c.bundle.TotalSpace) = ⟨z.val.val, b + c.value i (c.bundle.indexAt z.val.val)⟩
    rw [add_assoc, he]
  exact hlocal.continuousAt (hU.mem_nhds hk)
theorem abDT (c : A.aAa)
    {s : Finset ι} (hs : s ∈ A.faces) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    {q : A.asf} (hq : q.val ∈ aSo s) (b : ZMod 2) :
    (c.bundle.localTriv j).toOpenPartialHomeomorph.symm (q, b + c.value i j) =
      (c.bundle.localTriv i).toOpenPartialHomeomorph.symm (q, b) := by
  have hk : c.bundle.indexAt q ∈ s :=
    A.fvy hq (c.bundle.mem_baseSet_at q)
  have he := c.compose s hs i hi j hj (c.bundle.indexAt q) hk
  change (⟨q, (b + c.value i j) + c.value j (c.bundle.indexAt q)⟩ :
    c.bundle.TotalSpace) = ⟨q, b + c.value i (c.bundle.indexAt q)⟩
  rw [add_assoc, he]
noncomputable def abDU (c : A.aAa)
    {s : Finset ι} (hs : s ∈ A.faces) {i : ι} (hi : i ∈ s) (b : ZMod 2)
    {x y : A.asf} (p : Path x y)
    (hp : ∀ t, (p t).val ∈ aSo s) :
    Path ((c.bundle.localTriv i).toOpenPartialHomeomorph.symm (x, b))
      ((c.bundle.localTriv i).toOpenPartialHomeomorph.symm (y, b)) where
  toFun t := (c.bundle.localTriv i).toOpenPartialHomeomorph.symm (p t, b)
  continuous_toFun := (c.abDS hs hi b).comp
    (p.continuous.subtype_mk hp)
  source' := by simp
  target' := by simp
theorem mIj (c : A.aAa)
    {s : Finset ι} (hs : s ∈ A.faces) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (b : ZMod 2) {x y : A.asf} (p : Path x y)
    (hp : ∀ t, (p t).val ∈ aSo s) :
    ∃ L : Path ((c.bundle.localTriv i).toOpenPartialHomeomorph.symm (x, b))
      ((c.bundle.localTriv j).toOpenPartialHomeomorph.symm (y, b + c.value i j)),
      ∀ t, c.bundle.proj (L t) = p t := by
  have hy : y.val ∈ aSo s := by simpa using hp 1
  exact ⟨(c.abDU hs hi b p hp).cast rfl
    (c.abDT hs hi hj hy b), fun _ => rfl⟩
end PreAbstractSimplicialComplex.aAa
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qf E] [Ql ℝ E]
  [FiniteDimensional ℝ E]
theorem co9 (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (A : E →ᵃ[ℝ] ℝ) (c : ℝ) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧
      L.space = K.space ∩ {x | A x = c} := by
  classical
  let B := A - AffineMap.const ℝ E c
  obtain ⟨L, hL, oD⟩ := K.bKa hK {B, -B}
  have oW : {x : E | ∀ C ∈ ({B, -B} : Finset (E →ᵃ[ℝ] ℝ)), C x ≤ 0} =
      {x | A x = c} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, mem_ofPred_eq]
    change (A x - c ≤ 0 ∧ -(A x - c) ≤ 0) ↔ A x = c
    constructor
    · rintro ⟨h₁, h₂⟩
      linarith
    · intro h
      constructor <;> linarith
  exact ⟨L, hL, oD.trans (congrArg (K.space ∩ ·) oW)⟩
end Geometry.SimplicialComplex
end
