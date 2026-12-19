/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.GroupTheory.CoprodI
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Logic.Equiv.Sum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import PoincareCore.Part079
import PoincareCore.Part078
import PoincareCore.Part080
import PoincareCore.Part081
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => IsManifold
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => ContMDiffAt
local notation:max "Qg" => HasDerivAt
local notation:max "Qh" => ContMDiffOn
local notation:max "Qi" => NormedAddCommGroup
local notation:max "Qj" => DifferentiableAt
local notation:max "Qk" => ContMDiff
local notation:max "Ql" => ContDiffAt
local notation:max "Qm" => MeasurableSpace
local notation:max "Qn" => NormedSpace
local notation:max "Qo" => IsCompact
local notation:max "Qp" => PartialDiffeomorph
local notation:max "Qq" => BorelSpace
local notation:max "Qr" => OrthonormalBasis
local notation:max "Qs" => ContinuousOn
local notation:max "Qt" => SimplyConnectedSpace
local notation:max "Qu" => ContDiff
local notation:max "Qv" => MDifferentiableAt
local notation:max "Qw" => OpenPartialHomeomorph
local notation:max "Qx" => TangentBundle
local notation:max "Qy" => CompleteSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Manifold Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
theorem jG7
    {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (hg : RiemannianMetric.ahF g J) (x : M) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(g 0).toRiemannianMetric⟩
    letI : Qi (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
    letI : Qn ℝ (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
    ContDiffOn ℝ ∞ (fun t => ((g t).inner x :
      Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ)) J := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(g 0).toRiemannianMetric⟩
  let : Qi (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : Qn ℝ (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : FiniteDimensional ℝ (Qb (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x
  apply contDiffOn_clm_apply.mpr
  intro a
  apply contDiffOn_clm_apply.mpr
  intro b
  obtain ⟨Sa, hSa, ha⟩ :=
    FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n) (Qa ℝ (Fin n)) a
  obtain ⟨Sb, hSb, hb⟩ :=
    FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n) (Qa ℝ (Fin n)) b
  obtain ⟨U, hUsub, _hU, hxU⟩ := mem_nhds_iff.mp (Filter.inter_mem hSa hSb)
  have hp := contMDiffOn_family_metric_pair hg
    (FiberBundle.extend (Qa ℝ (Fin n)) a)
    (FiberBundle.extend (Qa ℝ (Fin n)) b)
    (ha.mono (fun _ hy => (hUsub hy).1)) (hb.mono (fun _ hy => (hUsub hy).2))
  have hi : Qh 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun t : ℝ => (t, x)) J := contMDiffOn_id.prodMk contMDiffOn_const
  have ht := hp.comp hi (fun _ ht => ⟨ht, hxU⟩)
  apply ContMDiffOn.contDiffOn
  simpa only [Function.comp_def, FiberBundle.extend_apply_self] using ht
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem vPE
    {J : Set ℝ} (F : bY n M J) {t : ℝ} (ht : t ∈ interior J) (k : ℕ)
    (x0 : M) {x : M}
    (hx : x ∈ (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) x0).baseSet) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric 0).toRiemannianMetric⟩
    let V := Qa ℝ (Fin n)
    let e := trivializationAt V (Qb (𝓡 n)) x0
    let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let G := fun s : ℝ => ContinuousLinearMap.inCoordinates V
      (Qb (𝓡 n)) (V →L[ℝ] ℝ)
      (fun y => Qb (𝓡 n) y →L[ℝ] ℝ) x0 x x0 x ((F.metric s).inner x)
    let a := fun (s : ℝ) (i j : Fin n) =>
      (ContinuousLinearMap.inverse (G s) (EuclideanSpace.proj j)) i
    let K := fun s (α : Fin (k + 3) → Fin n) =>
      arL (F.connection s) k (fun j => E (α j)) x
    let bAJ := fun α => deriv (fun s => K s α) t
    let raised := fun i => e.symmL ℝ x ((G t).inverse (EuclideanSpace.proj i))
    let W := fun s (α β : Fin (k + 3) → Fin n) => ∏ r, a s (α r) (β r)
    Qg
      (fun s => ∑ α, ∑ β, W s α β * (F.metric s).inner x (K s α) (K s β))
      (2 * (∑ α, ∑ β, W t α β * (F.metric t).inner x (bAJ α) (K t β)) -
        2 * (∑ α, ∑ β, W t α β * (F.connection t).e4 x (K t α) (K t β)) +
        ∑ α, ∑ β, ∑ r : Fin (k + 3),
          2 * (F.connection t).e4 x (raised (β r)) (raised (α r)) *
            (∏ s ∈ Finset.univ.erase r, a t (α s) (β s)) *
              (F.metric t).inner x (K t α) (K t β)) t := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  let : Qi (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : Qn ℝ (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : Qi (Qb (𝓡 n) x →L[ℝ]
      Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : Qn ℝ (Qb (𝓡 n) x →L[ℝ]
      Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let V := Qa ℝ (Fin n)
  let e := trivializationAt V (Qb (𝓡 n)) x0
  let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let G := fun s : ℝ => ContinuousLinearMap.inCoordinates V
    (Qb (𝓡 n)) (V →L[ℝ] ℝ)
    (fun y => Qb (𝓡 n) y →L[ℝ] ℝ) x0 x x0 x ((F.metric s).inner x)
  let a := fun (s : ℝ) (i j : Fin n) =>
    (ContinuousLinearMap.inverse (G s) (EuclideanSpace.proj j)) i
  let K := fun s (α : Fin (k + 3) → Fin n) =>
    arL (F.connection s) k (fun j => E (α j)) x
  let bAJ := fun α => deriv (fun s => K s α) t
  let raised := fun i => e.symmL ℝ x ((G t).inverse (EuclideanSpace.proj i))
  let W := fun s (α β : Fin (k + 3) → Fin n) => ∏ r, a s (α r) (β r)
  let B := fun s : ℝ => (F.metric s).inner x
  let ric := (F.connection t).e4 x
  have htJ : J ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp ht
  have hB : Qg B (deriv B t) t :=
    (((jG7 F.smooth x).contDiffAt htJ).differentiableAt
      (by simp)).hasDerivAt
  have a2K (v w : Qb (𝓡 n) x) : (deriv B t) v w = -2 * ric v w := by
    have hh := (hB.clm_apply (hasDerivAt_const t v)).clm_apply (hasDerivAt_const t w)
    have hh' : Qg (fun s => B s v w) ((deriv B t) v w) t := by
      simpa only [map_zero, add_zero] using hh
    exact hh'.unique ((F.equation t (interior_subset ht) x v w).hasDerivAt htJ)
  have d7 (s : ℝ) (v w : V) :
      G s v w = B s (e.symmL ℝ x v) (e.symmL ℝ x w) := by
    dsimp only [G, B]
    rw [inCoordinates_apply_eq₂
      (F₁ := V) (F₂ := V) (F₃ := ℝ)
      (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
      (E₃ := fun _ : M => ℝ) hx hx (by simp)]
    rw [← Trivialization.symmL_apply (R := ℝ) e hx v,
      ← Trivialization.symmL_apply (R := ℝ) e hx w]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_coe, id_eq]
  have hInv := bI5 F.smooth x0
  have hGi (s : ℝ) : (G s).IsInvertible := hInv.1 (s, x) hx
  have hmap : Qf 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun s : ℝ => (s, x)) t := contMDiffAt_id.prodMk contMDiffAt_const
  have hGd : Qg G (deriv G t) t := by
    have hh := (hInv.2.1.contMDiffAt
      (prod_mem_nhds htJ (e.open_baseSet.mem_nhds hx))).comp t hmap
    exact (hh.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hId : Qg (fun s => (G s).inverse)
      (deriv (fun s => (G s).inverse) t) t := by
    have hh := (hInv.2.2.contMDiffAt
      (prod_mem_nhds htJ (e.open_baseSet.mem_nhds hx))).comp t hmap
    exact (hh.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have axV (v w : V) :
      (deriv G t) v w = -2 * ric (e.symmL ℝ x v) (e.symmL ℝ x w) := by
    have hd := (hGd.clm_apply (hasDerivAt_const t v)).clm_apply (hasDerivAt_const t w)
    have hd' : Qg (fun s => G s v w) ((deriv G t) v w) t := by
      simpa only [map_zero, add_zero] using hd
    exact hd'.unique (((F.equation t (interior_subset ht) x
      (e.symmL ℝ x v) (e.symmL ℝ x w)).hasDerivAt htJ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall (fun s => d7 s v w)))
  have o3Y (s : ℝ) (v w : V) : G s v w = G s w v := by
    rw [d7, d7]
    exact (F.metric s).symm x _ _
  have had (i j : Fin n) :
      Qg (fun s => a s i j) (2 * ric (raised j) (raised i)) t := by
    let v := (G t).inverse (EuclideanSpace.proj i)
    let w := (G t).inverse (EuclideanSpace.proj j)
    let wd := (deriv (fun s => (G s).inverse) t) (EuclideanSpace.proj j)
    have hw : Qg (fun s => (G s).inverse (EuclideanSpace.proj j)) wd t := by
      simpa only [map_zero, add_zero] using hId.clm_apply
        (hasDerivAt_const t (EuclideanSpace.proj j))
    have hzero : (deriv G t) w v + G t wd v = 0 := by
      have hd := (hGd.clm_apply hw).clm_apply (hasDerivAt_const t v)
      have heq : (fun _ : ℝ => (EuclideanSpace.proj j) v) =ᶠ[𝓝 t]
          (fun s => G s ((G s).inverse (EuclideanSpace.proj j)) v) := by
        filter_upwards [] with s
        exact (congrArg (fun L : V →L[ℝ] ℝ => L v)
          ((hGi s).self_apply_inverse (EuclideanSpace.proj j))).symm
      have hd' : Qg (fun _ : ℝ => (EuclideanSpace.proj j) v)
          ((deriv G t) w v + G t wd v) t := by
        simpa only [w, map_zero, add_zero, add_apply] using hd.congr_of_eventuallyEq heq
      exact hd'.unique (hasDerivAt_const t _)
    have kJ : G t wd v = wd i := by
      rw [o3Y]
      exact congrArg (fun L : V →L[ℝ] ℝ => L wd)
        ((hGi t).self_apply_inverse (EuclideanSpace.proj i))
    rw [axV, kJ] at hzero
    have hd : Qg (fun s => a s i j) (wd i) t := by
      have hh := (EuclideanSpace.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hw
      change Qg (fun s => a s i j) (wd i) t at hh
      exact hh
    apply hd.congr_deriv
    change wd i = 2 * ric (e.symmL ℝ x w) (e.symmL ℝ x v)
    linarith
  have iky (i j : Fin n) : a t i j = a t j i := by
    calc
      a t i j = G t ((G t).inverse (EuclideanSpace.proj i))
          ((G t).inverse (EuclideanSpace.proj j)) := by
        rw [(hGi t).self_apply_inverse]
        rfl
      _ = G t ((G t).inverse (EuclideanSpace.proj j))
          ((G t).inverse (EuclideanSpace.proj i)) := o3Y _ _ _
      _ = a t j i := by
        rw [(hGi t).self_apply_inverse]
        rfl
  have hE (i : Fin n) : Qh (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (E i)) e.baseSet :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ _ i
  have hKd (α : Fin (k + 3) → Fin n) : Qg (fun s => K s α) (bAJ α) t := by
    have hh := fQ1
      F.smooth F.connection e.open_baseSet k (fun j _ => E (α j))
      (fun j => (hE (α j)).comp (I := 𝓘(ℝ, ℝ).prod (𝓡 n)) contMDiffOn_snd
        (fun _ hp => hp.2))
    exact (c1C (F.metric 0) e.open_baseSet
      (fun s => arL (F.connection s) k
        (fun j => E (α j))) hh ht).1 x hx
  have hWd (α β : Fin (k + 3) → Fin n) : Qg (fun s => W s α β)
      (∑ r : Fin (k + 3), (∏ s ∈ Finset.univ.erase r, a t (α s) (β s)) *
        (2 * ric (raised (β r)) (raised (α r)))) t := by
    simpa only [W, smul_eq_mul] using HasDerivAt.fun_finsetProd
      (u := (Finset.univ : Finset (Fin (k + 3)))) (fun r _ => had (α r) (β r))
  have hp (α β : Fin (k + 3) → Fin n) : Qg
      (fun s => B s (K s α) (K s β))
      (-2 * ric (K t α) (K t β) + B t (bAJ α) (K t β) +
        B t (K t α) (bAJ β)) t := by
    have hd := (hB.clm_apply (hKd α)).clm_apply (hKd β)
    apply hd.congr_deriv
    simp only [add_apply, a2K]
  have vPF (α β : Fin (k + 3) → Fin n) : W t α β = W t β α := by
    apply Finset.prod_congr rfl
    intro r _
    exact iky _ _
  have hpair : (∑ α, ∑ β, W t α β * B t (K t α) (bAJ β)) =
      ∑ α, ∑ β, W t α β * B t (bAJ α) (K t β) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro β _
    rw [vPF β α, (F.metric t).symm]
  have hd := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (k + 3) → Fin n)))
    (fun α _ => HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (k + 3) → Fin n)))
      (fun β _ => (hWd α β).mul (hp α β)))
  change Qg
    (fun s => ∑ α, ∑ β, W s α β * B s (K s α) (K s β))
    (2 * (∑ α, ∑ β, W t α β * B t (bAJ α) (K t β)) -
      2 * (∑ α, ∑ β, W t α β * ric (K t α) (K t β)) +
      ∑ α, ∑ β, ∑ r : Fin (k + 3),
        2 * ric (raised (β r)) (raised (α r)) *
          (∏ s ∈ Finset.univ.erase r, a t (α s) (β s)) *
            B t (K t α) (K t β)) t
  apply hd.congr_deriv
  change (∑ α, ∑ β,
      ((∑ r : Fin (k + 3), (∏ s ∈ Finset.univ.erase r, a t (α s) (β s)) *
          (2 * ric (raised (β r)) (raised (α r)))) * B t (K t α) (K t β) +
        W t α β * (-2 * ric (K t α) (K t β) + B t (bAJ α) (K t β) +
          B t (K t α) (bAJ β)))) = _
  simp only [Finset.sum_add_distrib, mul_add]
  rw [hpair]
  have htime : (∑ α, ∑ β,
      (∑ r : Fin (k + 3), (∏ s ∈ Finset.univ.erase r, a t (α s) (β s)) *
        (2 * ric (raised (β r)) (raised (α r)))) * B t (K t α) (K t β)) =
      ∑ α, ∑ β, ∑ r : Fin (k + 3),
        2 * ric (raised (β r)) (raised (α r)) *
          (∏ s ∈ Finset.univ.erase r, a t (α s) (β s)) * B t (K t α) (K t β) := by
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro β _
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [htime]
  have hneg : (∑ α, ∑ β, W t α β * (-2 * ric (K t α) (K t β))) =
      -2 * (∑ α, ∑ β, W t α β * ric (K t α) (K t β)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro β _
    ring
  rw [hneg]
  ring
set_option maxHeartbeats 3600000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem vOq
    {n : ℕ} {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g) (rank : ℕ) (x0 : M) {x : M}
    (hx : x ∈ (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) x0).baseSet)
    (v : (Fin rank → Fin n) → Qb (𝓡 n) x) :
    let V := Qa ℝ (Fin n)
    let e := trivializationAt V (Qb (𝓡 n)) x0
    let G := ContinuousLinearMap.inCoordinates V (Qb (𝓡 n))
      (V →L[ℝ] ℝ) (fun y => Qb (𝓡 n) y →L[ℝ] ℝ)
      x0 x x0 x (g.inner x)
    let a := fun i j : Fin n => (G.inverse (EuclideanSpace.proj j)) i
    let W := fun α β : Fin rank → Fin n => ∏ r, a (α r) (β r)
    let raised := fun i => e.symmL ℝ x (G.inverse (EuclideanSpace.proj i))
    let q := ∑ α, ∑ β, W α β * g.inner x (v α) (v β);
    -2 * (∑ α, ∑ β, W α β * D.e4 x (v α) (v β)) +
      (∑ α, ∑ β, ∑ r : Fin rank, 2 * D.e4 x (raised (β r)) (raised (α r)) *
        (∏ s ∈ Finset.univ.erase r, a (α s) (β s)) * g.inner x (v α) (v β)) ≤
      (2 * (n : ℝ) + 2 * (rank : ℝ) * (n : ℝ) ^ 2) * D.iQ x * q := by
  classical
  have vPG
      {ι κ : Type} [Fintype ι] [Fintype κ]
      (theta : ι → κ → ℝ) (ric : κ → κ → ℝ) (r : Fin rank)
      (α β : Fin rank → ι) :
      let a := fun i j => ∑ p, theta i p * theta j p
      let d := fun (γ : Fin rank → κ) (δ : Fin rank → ι) => ∏ s, theta (δ s) (γ s)
      let h := fun i j => ∑ p, ∑ q, ric p q * theta i q * theta j p
      (∑ γ : Fin rank → κ, ∑ p : κ,
        ric p (γ r) * d γ α * d (Function.update γ r p) β) =
        (∏ s ∈ Finset.univ.erase r, a (α s) (β s)) * h (α r) (β r) := by
    classical
    let a := fun i j => ∑ p, theta i p * theta j p
    let d := fun (γ : Fin rank → κ) (δ : Fin rank → ι) => ∏ s, theta (δ s) (γ s)
    let h := fun i j => ∑ p, ∑ q, ric p q * theta i q * theta j p
    let rest := fun γ : Fin rank → κ =>
      ∏ s ∈ Finset.univ.erase r, theta (α s) (γ s) * theta (β s) (γ s)
    let weight := ∏ s ∈ Finset.univ.erase r, a (α s) (β s)
    have hd (γ : Fin rank → κ) (δ : Fin rank → ι) :
        d γ δ = theta (δ r) (γ r) *
          ∏ s ∈ Finset.univ.erase r, theta (δ s) (γ s) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ r)).symm
    have hterm (γ : Fin rank → κ) (p : κ) :
        d γ α * d (Function.update γ r p) β =
          (theta (α r) (γ r) * theta (β r) p) * rest γ := by
      rw [hd, hd, Function.update_self]
      have hp : (∏ s ∈ Finset.univ.erase r,
          theta (β s) (Function.update γ r p s)) =
          ∏ s ∈ Finset.univ.erase r, theta (β s) (γ s) := by
        apply Finset.prod_congr rfl
        intro s hs
        rw [Function.update_of_ne (Finset.mem_erase.mp hs).1]
      rw [hp]
      dsimp only [rest]
      rw [Finset.prod_mul_distrib]
      ring
    have hsep (c : κ → ℝ) :
        (∑ γ : Fin rank → κ, c (γ r) * rest γ) = (∑ p, c p) * weight := by
      let f := fun (s : Fin rank) (i : κ) =>
        if s = r then c i else theta (α s) i * theta (β s) i
      have hf (γ : Fin rank → κ) :
          (∏ s, f s (γ s)) = c (γ r) * rest γ := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
        simp only [f, ite_true]
        congr 1
        apply Finset.prod_congr rfl
        intro s hs
        rw [if_neg (Finset.mem_erase.mp hs).1]
      have hfs : (∏ s : Fin rank, ∑ i : κ, f s i) = (∑ i, c i) * weight := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
        simp only [f, ite_true]
        congr 1
        apply Finset.prod_congr rfl
        intro s hs
        simp only [if_neg (Finset.mem_erase.mp hs).1]
        rfl
      calc
        _ = ∑ γ : Fin rank → κ, ∏ s, f s (γ s) := by simp only [hf]
        _ = ∏ s : Fin rank, ∑ i : κ, f s i := (Fintype.prod_sum f).symm
        _ = _ := hfs
    change (∑ γ : Fin rank → κ, ∑ p : κ,
        ric p (γ r) * d γ α * d (Function.update γ r p) β) = weight * h (α r) (β r)
    calc
      _ = ∑ p : κ, ∑ γ : Fin rank → κ,
          (theta (α r) (γ r) * theta (β r) p * ric p (γ r)) * rest γ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro γ _
        calc
          _ = ric p (γ r) * (d γ α * d (Function.update γ r p) β) := by ring
          _ = _ := by rw [hterm]; ring
      _ = ∑ p : κ, (∑ q : κ, theta (α r) q * theta (β r) p * ric p q) * weight := by
        apply Finset.sum_congr rfl
        intro p _
        exact hsep (fun q => theta (α r) q * theta (β r) p * ric p q)
      _ = weight * h (α r) (β r) := by
        dsimp only [h]
        simp only [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro q _
        ring
  have vPH
      {ι κ Z : Type} [Fintype ι] [Fintype κ]
      [Qi Z] [Qn ℝ Z]
      (B : Z →L[ℝ] Z →L[ℝ] ℝ)
      (theta : ι → κ → ℝ) (ric : κ → κ → ℝ) (r : Fin rank)
      (v : (Fin rank → ι) → Z) :
      let a := fun i j => ∑ p, theta i p * theta j p
      let d := fun (γ : Fin rank → κ) (δ : Fin rank → ι) => ∏ s, theta (δ s) (γ s)
      let h := fun i j => ∑ p, ∑ q, ric p q * theta i q * theta j p
      let V := fun γ => ∑ α, d γ α • v α
      (∑ α, ∑ β, (∏ s ∈ Finset.univ.erase r, a (α s) (β s)) *
        h (α r) (β r) * B (v α) (v β)) =
        ∑ γ : Fin rank → κ, ∑ p : κ,
          ric p (γ r) * B (V γ) (V (Function.update γ r p)) := by
    classical
    let a := fun i j => ∑ p, theta i p * theta j p
    let d := fun (γ : Fin rank → κ) (δ : Fin rank → ι) => ∏ s, theta (δ s) (γ s)
    let h := fun i j => ∑ p, ∑ q, ric p q * theta i q * theta j p
    let V := fun γ => ∑ α, d γ α • v α
    have aiL (α β : Fin rank → ι) :
        (∏ s ∈ Finset.univ.erase r, a (α s) (β s)) * h (α r) (β r) =
          ∑ γ : Fin rank → κ, ∑ p : κ,
            ric p (γ r) * d γ α * d (Function.update γ r p) β :=
      (vPG theta ric r α β).symm
    have hswap (f : (Fin rank → ι) → (Fin rank → ι) → (Fin rank → κ) → κ → ℝ) :
        (∑ α, ∑ β, ∑ γ, ∑ p, f α β γ p) = ∑ γ, ∑ p, ∑ α, ∑ β, f α β γ p := by
      calc
        _ = ∑ α, ∑ γ, ∑ β, ∑ p, f α β γ p := by
          apply Finset.sum_congr rfl
          intro α _
          exact Finset.sum_comm
        _ = ∑ γ, ∑ α, ∑ β, ∑ p, f α β γ p := Finset.sum_comm
        _ = ∑ γ, ∑ α, ∑ p, ∑ β, f α β γ p := by
          apply Finset.sum_congr rfl
          intro γ _
          apply Finset.sum_congr rfl
          intro α _
          exact Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro γ _
          exact Finset.sum_comm
    change (∑ α, ∑ β, (∏ s ∈ Finset.univ.erase r, a (α s) (β s)) *
        h (α r) (β r) * B (v α) (v β)) =
        ∑ γ : Fin rank → κ, ∑ p : κ,
          ric p (γ r) * B (V γ) (V (Function.update γ r p))
    calc
      _ = ∑ α, ∑ β, (∑ γ : Fin rank → κ, ∑ p : κ,
          ric p (γ r) * d γ α * d (Function.update γ r p) β) * B (v α) (v β) := by
        simp only [aiL]
      _ = ∑ γ : Fin rank → κ, ∑ p : κ, ∑ α, ∑ β,
          (ric p (γ r) * d γ α * d (Function.update γ r p) β) * B (v α) (v β) := by
        simp only [Finset.sum_mul]
        exact hswap _
      _ = _ := by
        dsimp only [V]
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro γ _
        apply Finset.sum_congr rfl
        intro p _
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro α _
        apply Finset.sum_congr rfl
        intro β _
        ring
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let V := Qa ℝ (Fin n)
  let e := trivializationAt V (Qb (𝓡 n)) x0
  let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let theta := e.localFrameCoeff (𝓡 n) cb
  let G := ContinuousLinearMap.inCoordinates V (Qb (𝓡 n))
    (V →L[ℝ] ℝ) (fun y => Qb (𝓡 n) y →L[ℝ] ℝ)
    x0 x x0 x (g.inner x)
  let a := fun i j : Fin n => (G.inverse (EuclideanSpace.proj j)) i
  let W := fun α β : Fin rank → Fin n => ∏ r, a (α r) (β r)
  let raised := fun i => e.symmL ℝ x (G.inverse (EuclideanSpace.proj i))
  let q := ∑ α, ∑ β, W α β * g.inner x (v α) (v β)
  let A := D.iQ x
  let ι := Fin (Module.finrank ℝ (Qb (𝓡 n) x))
  let b := g.orthonormalBasis x
  let d := fun (γ : Fin rank → ι) (α : Fin rank → Fin n) =>
    ∏ r, theta (α r) x (b (γ r))
  let z := fun γ : Fin rank → ι => ∑ α, d γ α • v α
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hdim : Fintype.card ι = n := by
    simp only [ι, Fintype.card_fin]
    rw [VectorBundle.finrank_eq ℝ V (TangentSpace (𝓡 n)) x,
      finrank_euclideanSpace_fin]
  have hnorm (w : Qb (𝓡 n) x) : g.cV x w = ‖w‖ := by
    rw [RiemannianMetric.cV, show g.inner x w w = ‖w‖ ^ 2 from
      real_inner_self_eq_norm_sq w, Real.sqrt_sq (norm_nonneg _)]
  have htrace (i j : Fin n) : a i j = ∑ p, theta i x (b p) * theta j x (b p) :=
    cR0 g x0 x hx i j
  have g9U (α β : Fin rank → Fin n) :
      W α β = ∑ γ : Fin rank → ι, d γ α * d γ β := by
    dsimp only [W]
    simp_rw [htrace]
    rw [Fintype.prod_sum]
    simp only [d, Finset.prod_mul_distrib]
    rfl
  have kL (B : Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ) :
      (∑ γ, B (z γ) (z γ)) = ∑ α, ∑ β, W α β * B (v α) (v β) := by
    have hex (γ : Fin rank → ι) : B (z γ) (z γ) =
        ∑ α, ∑ β, (d γ α * d γ β) * B (v α) (v β) := by
      dsimp only [z]
      simp only [map_sum, map_smul, sum_apply, smul_apply,
        smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro α _
      apply Finset.sum_congr rfl
      intro β _
      ring
    simp only [hex]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro α _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro β _
    rw [← Finset.sum_mul, ← g9U]
  have hq : q = ∑ γ, ‖z γ‖ ^ 2 := by
    rw [show q = ∑ γ, g.inner x (z γ) (z γ) from (kL (g.inner x)).symm]
    exact Finset.sum_congr rfl fun γ _ => real_inner_self_eq_norm_sq (z γ)
  let : FiniteDimensional ℝ (Qb (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ V (Qb (𝓡 n)) x
  obtain ⟨T, hT⟩ := cmH D x
  let tr : Qb (𝓡 n) x →ₗ[ℝ] Qb (𝓡 n) x :=
    { toFun := fun u => ∑ i, T u (b i) (b i)
      map_add' := by
        intro u w
        simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib]
      map_smul' := by
        intro c u
        simp only [map_smul, LinearMap.smul_apply, Finset.smul_sum, RingHom.id_apply] }
  let Ric := (g.inner x).comp (LinearMap.toContinuousLinearMap tr)
  have m5 (u w : Qb (𝓡 n) x) : Ric u w = D.e4 x u w := by
    change g.inner x (∑ p, T u (b p) (b p)) w =
      ∑ p, D.jW x u (b p) w (b p)
    simp only [map_sum, sum_apply, hT, aO.jW]
  have hout : (∑ α, ∑ β, W α β * D.e4 x (v α) (v β)) =
      ∑ γ, D.e4 x (z γ) (z γ) := by
    simpa only [m5] using (kL Ric).symm
  have lX (p : Fin n) (w : Qb (𝓡 n) x) :
      theta p x w = (e.continuousLinearMapAt ℝ x w) p := by
    have hh := e.localFrameCoeff_apply_of_mem_baseSet (I := 𝓡 n) cb hx
      (FiberBundle.extend V w) p
    rw [FiberBundle.extend_apply_self] at hh
    change theta p x w = _ at hh
    rw [hh]
    simp only [Trivialization.basisAt, Module.Basis.map_repr, LinearEquiv.symm_symm,
      LinearEquiv.trans_apply, cb, OrthonormalBasis.coe_toBasis_repr_apply,
      Trivialization.linearEquivAt_apply]
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hx]
    rfl
  have d7 (u w : V) : G u w = g.inner x (e.symmL ℝ x u) (e.symmL ℝ x w) := by
    dsimp only [G]
    rw [inCoordinates_apply_eq₂ (F₁ := V) (F₂ := V) (F₃ := ℝ)
      (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
      (E₃ := fun _ : M => ℝ) hx hx (by simp)]
    rw [← Trivialization.symmL_apply (R := ℝ) e hx u,
      ← Trivialization.symmL_apply (R := ℝ) e hx w]
    simp only [Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_coe, id_eq]
  have acg : RiemannianMetric.ahF (fun _ : ℝ => g) Set.univ :=
    (g.contMDiff.comp contMDiff_snd).contMDiffOn
  have hGi : G.IsInvertible :=
    (bI5 acg x0).1 (0, x) hx
  have hpair (i : Fin n) (w : Qb (𝓡 n) x) :
      g.inner x (raised i) w = theta i x w := by
    calc
      _ = G (G.inverse (EuclideanSpace.proj i)) (e.continuousLinearMapAt ℝ x w) := by
        rw [d7, Trivialization.symmL_continuousLinearMapAt _ hx]
      _ = (e.continuousLinearMapAt ℝ x w) i := by rw [hGi.self_apply_inverse]; rfl
      _ = _ := (lX i w).symm
  have fQ8 (i : Fin n) : raised i = ∑ p, theta i x (b p) • b p := by
    have hh := b.sum_repr' (raised i)
    change (∑ p, g.inner x (b p) (raised i) • b p) = raised i at hh
    simpa only [g.symm x, hpair] using hh.symm
  have hentry (i j : Fin n) : D.e4 x (raised j) (raised i) =
      ∑ p, ∑ q, D.e4 x (b p) (b q) * theta i x (b q) * theta j x (b p) := by
    rw [← m5, fQ8 j, fQ8 i]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    rw [m5]
    ring
  have anc (r : Fin rank) :
      (∑ α, ∑ β, (∏ s ∈ Finset.univ.erase r, a (α s) (β s)) *
        D.e4 x (raised (β r)) (raised (α r)) * g.inner x (v α) (v β)) =
      ∑ γ, ∑ p, D.e4 x (b p) (b (γ r)) *
        g.inner x (z γ) (z (Function.update γ r p)) := by
    simpa only [htrace, hentry] using vPH (g.inner x)
      (fun i p => theta i x (b p)) (fun p q => D.e4 x (b p) (b q)) r v
  have awc (u w : Qb (𝓡 n) x) :
      |D.e4 x u w| ≤ (n : ℝ) * A * ‖u‖ * ‖w‖ := by
    simpa only [hnorm] using cz7 D x u w
  have vPI (i j : ι) : |D.e4 x (b i) (b j)| ≤ (n : ℝ) * A := by
    simpa only [b.norm_eq_one, mul_one] using awc (b i) (b j)
  have aFt (r : Fin rank) :
      (∑ γ, ∑ p, ‖z γ‖ * ‖z (Function.update γ r p)‖) ≤ (n : ℝ) * q := by
    let swap := fun s : (Fin rank → ι) × ι => (Function.update s.1 r s.2, s.1 r)
    have hs : Function.Involutive swap := by
      intro s
      apply Prod.ext
      · funext j
        by_cases hj : j = r
        · subst j
          simp [swap]
        · simp [swap, Function.update_of_ne hj]
      · simp [swap]
    let eqv : ((Fin rank → ι) × ι) ≃ ((Fin rank → ι) × ι) :=
      { toFun := swap, invFun := swap, left_inv := hs, right_inv := hs }
    have hswap : (∑ γ, ∑ p, ‖z (Function.update γ r p)‖ ^ 2) =
        ∑ γ, ∑ _p : ι, ‖z γ‖ ^ 2 := by
      have hh := eqv.sum_comp (fun s => ‖z s.1‖ ^ 2)
      change (∑ s : (Fin rank → ι) × ι, ‖z (Function.update s.1 r s.2)‖ ^ 2) =
        ∑ s : (Fin rank → ι) × ι, ‖z s.1‖ ^ 2 at hh
      simpa only [Fintype.sum_prod_type] using hh
    have hcard : (∑ γ, ∑ _p : ι, ‖z γ‖ ^ 2) = (n : ℝ) * q := by
      rw [hq]
      simp only [Finset.sum_const, Finset.card_univ, hdim, nsmul_eq_mul, Finset.mul_sum]
    have hh : (∑ γ, ∑ p, 2 * (‖z γ‖ * ‖z (Function.update γ r p)‖)) ≤
        ∑ γ, ∑ p, (‖z γ‖ ^ 2 + ‖z (Function.update γ r p)‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro γ _
      apply Finset.sum_le_sum
      intro p _
      nlinarith [sq_nonneg (‖z γ‖ - ‖z (Function.update γ r p)‖)]
    simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hh ⊢
    rw [hswap, hcard] at hh
    linarith
  have vPJ : -2 * (∑ α, ∑ β, W α β * D.e4 x (v α) (v β)) ≤
      2 * (n : ℝ) * A * q := by
    rw [hout, hq, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro γ _
    have hh := (neg_le_abs (D.e4 x (z γ) (z γ))).trans (awc (z γ) (z γ))
    nlinarith only [hh]
  have kXt (r : Fin rank) :
      (∑ α, ∑ β, (∏ s ∈ Finset.univ.erase r, a (α s) (β s)) *
        D.e4 x (raised (β r)) (raised (α r)) * g.inner x (v α) (v β)) ≤
      (n : ℝ) ^ 2 * A * q := by
    rw [anc]
    calc
      _ ≤ ∑ γ, ∑ p, (n : ℝ) * A * (‖z γ‖ * ‖z (Function.update γ r p)‖) := by
        apply Finset.sum_le_sum
        intro γ _
        apply Finset.sum_le_sum
        intro p _
        calc
          _ ≤ |D.e4 x (b p) (b (γ r)) *
              g.inner x (z γ) (z (Function.update γ r p))| := le_abs_self _
          _ = |D.e4 x (b p) (b (γ r))| *
              |g.inner x (z γ) (z (Function.update γ r p))| := abs_mul _ _
          _ ≤ ((n : ℝ) * A) * (‖z γ‖ * ‖z (Function.update γ r p)‖) :=
            mul_le_mul (vPI p (γ r)) (by
              change |inner ℝ (z γ) (z (Function.update γ r p))| ≤ _
              exact abs_real_inner_le_norm _ _)
              (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hA)
      _ = ((n : ℝ) * A) * ∑ γ, ∑ p, ‖z γ‖ * ‖z (Function.update γ r p)‖ := by
        simp only [Finset.mul_sum]
      _ ≤ ((n : ℝ) * A) * ((n : ℝ) * q) :=
        mul_le_mul_of_nonneg_left (aFt r) (mul_nonneg (Nat.cast_nonneg _) hA)
      _ = _ := by ring
  have hall : (∑ α, ∑ β, ∑ r : Fin rank,
      2 * D.e4 x (raised (β r)) (raised (α r)) *
        (∏ s ∈ Finset.univ.erase r, a (α s) (β s)) * g.inner x (v α) (v β)) =
      ∑ r : Fin rank, 2 * (∑ α, ∑ β, (∏ s ∈ Finset.univ.erase r, a (α s) (β s)) *
        D.e4 x (raised (β r)) (raised (α r)) * g.inner x (v α) (v β)) := by
    calc
      _ = ∑ α, ∑ r : Fin rank, ∑ β,
          2 * D.e4 x (raised (β r)) (raised (α r)) *
            (∏ s ∈ Finset.univ.erase r, a (α s) (β s)) * g.inner x (v α) (v β) := by
        apply Finset.sum_congr rfl
        intro α _
        exact Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro α _
        apply Finset.sum_congr rfl
        intro β _
        ring
  have vPK : (∑ r : Fin rank, 2 * (∑ α, ∑ β,
      (∏ s ∈ Finset.univ.erase r, a (α s) (β s)) *
        D.e4 x (raised (β r)) (raised (α r)) * g.inner x (v α) (v β))) ≤
      2 * (rank : ℝ) * (n : ℝ) ^ 2 * A * q := by
    calc
      _ ≤ ∑ _r : Fin rank, 2 * ((n : ℝ) ^ 2 * A * q) :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (kXt r) (by norm_num)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; ring
  change -2 * (∑ α, ∑ β, W α β * D.e4 x (v α) (v β)) +
    (∑ α, ∑ β, ∑ r : Fin rank, 2 * D.e4 x (raised (β r)) (raised (α r)) *
      (∏ s ∈ Finset.univ.erase r, a (α s) (β s)) * g.inner x (v α) (v β)) ≤
    (2 * (n : ℝ) + 2 * (rank : ℝ) * (n : ℝ) ^ 2) * A * q
  rw [hall]
  nlinarith only [vPJ, vPK]
theorem vOr
    {I : Set ℝ} (F : bY n M I) {t : ℝ} (ht : t ∈ interior I) (order : ℕ)
    (x0 : M) {x : M}
    (hx : x ∈ (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) x0).baseSet) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric 0).toRiemannianMetric⟩
    let V := Qa ℝ (Fin n)
    let e := trivializationAt V (Qb (𝓡 n)) x0
    let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let G := fun (s : ℝ) (y : M) => ContinuousLinearMap.inCoordinates V
      (Qb (𝓡 n)) (V →L[ℝ] ℝ)
      (fun z => Qb (𝓡 n) z →L[ℝ] ℝ) x0 y x0 y ((F.metric s).inner y)
    let a := fun (s : ℝ) (y : M) (i j : Fin n) =>
      ((G s y).inverse (EuclideanSpace.proj j)) i
    let N := fun s (P Q : (y : M) → Qb (𝓡 n) y) y =>
      (F.connection s).connection Q y (P y)
    let T := fun s => arL (F.connection s)
    let W := fun s y (α β : Fin (order + 3) → Fin n) => ∏ r, a s y (α r) (β r)
    let pair := fun s (y : M)
        (v w : (Fin (order + 3) → Fin n) → Qb (𝓡 n) y) =>
      ∑ α, ∑ β, W s y α β * (F.metric s).inner y (v α) (w β)
    let k := fun s (α : Fin (order + 3) → Fin n) =>
      T s order (fun r => E (α r))
    let k1 := fun i (α : Fin (order + 3) → Fin n) =>
      T t (order + 1) (Fin.cons (E i) (fun r => E (α r)))
    let k2 := fun i j (α : Fin (order + 3) → Fin n) =>
      T t (order + 2) (Fin.cons (E i) (Fin.cons (E j) (fun r => E (α r))))
    let q := fun s y => pair s y (fun α => k s α y) (fun α => k s α y)
    let d := fun (P : (y : M) → Qb (𝓡 n) y) (f : M → ℝ) y =>
      mvfderiv (𝓡 n) f y (P y)
    let raised := fun i => e.symmL ℝ x ((G t x).inverse (EuclideanSpace.proj i))
    deriv (fun s => q s x) t -
        (∑ i, ∑ j, a t x i j *
          (d (E i) (d (E j) (q t)) x - d (N t (E i) (E j)) (q t) x)) =
      -2 * (∑ i, ∑ j, a t x i j *
        pair t x (fun α => k1 i α x) (fun α => k1 j α x)) +
      2 * pair t x
        (fun α => deriv (fun s => k s α x) t - ∑ i, ∑ j, a t x i j • k2 i j α x)
        (fun α => k t α x) -
      2 * (∑ α, ∑ β, W t x α β * (F.connection t).e4 x (k t α x) (k t β x)) +
      ∑ α, ∑ β, ∑ r : Fin (order + 3),
        2 * (F.connection t).e4 x (raised (β r)) (raised (α r)) *
          (∏ s ∈ Finset.univ.erase r, a t x (α s) (β s)) *
            (F.metric t).inner x (k t α x) (k t β x) := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  let V := Qa ℝ (Fin n)
  let e := trivializationAt V (Qb (𝓡 n)) x0
  let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let G := fun (s : ℝ) (y : M) => ContinuousLinearMap.inCoordinates V
    (Qb (𝓡 n)) (V →L[ℝ] ℝ)
    (fun z => Qb (𝓡 n) z →L[ℝ] ℝ) x0 y x0 y ((F.metric s).inner y)
  let a := fun (s : ℝ) (y : M) (i j : Fin n) =>
    ((G s y).inverse (EuclideanSpace.proj j)) i
  let N := fun s (P Q : (y : M) → Qb (𝓡 n) y) y =>
    (F.connection s).connection Q y (P y)
  let T := fun s => arL (F.connection s)
  let W := fun s y (α β : Fin (order + 3) → Fin n) => ∏ r, a s y (α r) (β r)
  let pair := fun s (y : M)
      (v w : (Fin (order + 3) → Fin n) → Qb (𝓡 n) y) =>
    ∑ α, ∑ β, W s y α β * (F.metric s).inner y (v α) (w β)
  let k := fun s (α : Fin (order + 3) → Fin n) =>
    T s order (fun r => E (α r))
  let k1 := fun i (α : Fin (order + 3) → Fin n) =>
    T t (order + 1) (Fin.cons (E i) (fun r => E (α r)))
  let k2 := fun i j (α : Fin (order + 3) → Fin n) =>
    T t (order + 2) (Fin.cons (E i) (Fin.cons (E j) (fun r => E (α r))))
  let q := fun s y => pair s y (fun α => k s α y) (fun α => k s α y)
  let d := fun (P : (y : M) → Qb (𝓡 n) y) (f : M → ℝ) y =>
    mvfderiv (𝓡 n) f y (P y)
  let raised := fun i => e.symmL ℝ x ((G t x).inverse (EuclideanSpace.proj i))
  let ikz := fun α => deriv (fun s => k s α x) t
  let diff := fun α => ∑ i, ∑ j, a t x i j • k2 i j α x
  let G2 := ∑ i, ∑ j, a t x i j *
    pair t x (fun α => k1 i α x) (fun α => k1 j α x)
  let C2 := ∑ i, ∑ j, a t x i j *
    pair t x (fun α => k2 i j α x) (fun α => k t α x)
  let gAV := ∑ α, ∑ β,
    W t x α β * (F.connection t).e4 x (k t α x) (k t β x)
  let gAW := ∑ α, ∑ β, ∑ r : Fin (order + 3),
      2 * (F.connection t).e4 x (raised (β r)) (raised (α r)) *
        (∏ s ∈ Finset.univ.erase r, a t x (α s) (β s)) *
          (F.metric t).inner x (k t α x) (k t β x)
  have htime := (vPE
    F ht order x0 hx).deriv
  change deriv (fun s => q s x) t =
    2 * pair t x ikz (fun α => k t α x) - 2 * gAV + gAW at htime
  have oD := vPL (F.connection t) order x0 hx
  change (∑ i, ∑ j, a t x i j *
      (d (E i) (d (E j) (q t)) x - d (N t (E i) (E j)) (q t) x)) =
    2 * G2 + 2 * C2 at oD
  have aj7 {A B Z : Type} [Fintype A] [Fintype B]
      [Qi Z] [Qn ℝ Z]
      (L : Z →L[ℝ] Z →L[ℝ] ℝ) (w : A → A → ℝ) (c : B → B → ℝ)
      (v z : A → Z) (h : B → B → A → Z) :
      (∑ α, ∑ β, w α β * L (v α - ∑ i, ∑ j, c i j • h i j α) (z β)) =
        (∑ α, ∑ β, w α β * L (v α) (z β)) -
        ∑ i, ∑ j, c i j * (∑ α, ∑ β, w α β * L (h i j α) (z β)) := by
    simp only [map_sub, map_sum, map_smul, sub_apply, sum_apply, smul_apply,
      smul_eq_mul, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    calc
      _ = ∑ α, ∑ i, ∑ β, ∑ j, w α β * (c i j * L (h i j α) (z β)) := by
        apply Finset.sum_congr rfl
        intro α _
        exact Finset.sum_comm
      _ = ∑ i, ∑ α, ∑ β, ∑ j, w α β * (c i j * L (h i j α) (z β)) :=
        Finset.sum_comm
      _ = ∑ i, ∑ α, ∑ j, ∑ β, w α β * (c i j * L (h i j α) (z β)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro α _
        exact Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ α, ∑ β, w α β * (c i j * L (h i j α) (z β)) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro α _
        apply Finset.sum_congr rfl
        intro β _
        ring
  have hdiff : pair t x (fun α => ikz α - diff α) (fun α => k t α x) =
      pair t x ikz (fun α => k t α x) - C2 :=
    aj7 (A := Fin (order + 3) → Fin n) (B := Fin n) (Z := Qb (𝓡 n) x)
      ((F.metric t).inner x) (W t x) (a t x) ikz
      (fun α => k t α x) (fun i j α => k2 i j α x)
  change deriv (fun s => q s x) t -
      (∑ i, ∑ j, a t x i j *
        (d (E i) (d (E j) (q t)) x - d (N t (E i) (E j)) (q t) x)) =
    -2 * G2 + 2 * pair t x (fun α => ikz α - diff α) (fun α => k t α x) -
      2 * gAV + gAW
  rw [htime, oD, hdiff]
  ring
theorem o3t
    {J : Set ℝ} (F : bY n M J) (k : ℕ)
    {t : ℝ} (ht : t ∈ interior J) (x : M) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric 0).toRiemannianMetric⟩
    let Q := fun (s : ℝ) (y : M) =>
      let b := (F.metric s).orthonormalBasis y
      let ext := fun i => FiberBundle.extend (Qa ℝ (Fin n)) (b i)
      let K := arL (F.connection s) k
      ∑ γ : Fin (k + 3) → Fin (Module.finrank ℝ (Qb (𝓡 n) y)),
        (F.metric s).inner y (K (fun r => ext (γ r)) y) (K (fun r => ext (γ r)) y)
    Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Q p.1 p.2) (t, x) := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  let : ContMDiffMul 𝓘(ℝ, ℝ) ∞ ℝ :=
    { contMDiff_mul := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact contDiff_mul.contMDiff }
  let V := Qa ℝ (Fin n)
  let e := trivializationAt V (Qb (𝓡 n)) x
  let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let G := fun p : ℝ × M => ContinuousLinearMap.inCoordinates V
    (Qb (𝓡 n)) (V →L[ℝ] ℝ)
    (fun y => Qb (𝓡 n) y →L[ℝ] ℝ)
    x p.2 x p.2 ((F.metric p.1).inner p.2)
  let a := fun (p : ℝ × M) (i j : Fin n) => ((G p).inverse (EuclideanSpace.proj j)) i
  let K := fun (s : ℝ) (α : Fin (k + 3) → Fin n) =>
    arL (F.connection s) k (fun r => E (α r))
  let q := fun p : ℝ × M => ∑ α : Fin (k + 3) → Fin n,
    ∑ β : Fin (k + 3) → Fin n, (∏ r, a p (α r) (β r)) *
      (F.metric p.1).inner p.2 (K p.1 α p.2) (K p.1 β p.2)
  have hE (i : Fin n) : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞
      (T% (E i)) e.baseSet :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis i
  have hK (α : Fin (k + 3) → Fin n) :
      Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, V)) ∞
        (fun p : ℝ × M => Bundle.TotalSpace.mk' V p.2 (K p.1 α p.2))
        (J ×ˢ e.baseSet) := by
    apply fQ1
      F.smooth F.connection e.open_baseSet k (fun r _ => E (α r))
    intro r
    exact (hE (α r)).comp (I := 𝓘(ℝ, ℝ).prod (𝓡 n)) contMDiffOn_snd
      (fun _ hp => hp.2)
  have hpair (α β : Fin (k + 3) → Fin n) :
      Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => (F.metric p.1).inner p.2 (K p.1 α p.2) (K p.1 β p.2))
        (J ×ˢ e.baseSet) := by
    have hp := ContMDiffOn.clm_bundle_apply₂
      (F₁ := V) (F₂ := V) (F₃ := ℝ)
      (E₁ := fun y : M => Qb (𝓡 n) y)
      (E₂ := fun y : M => Qb (𝓡 n) y) (E₃ := fun _ : M => ℝ)
      (ψ := fun p : ℝ × M => (F.metric p.1).inner p.2) (b := Prod.snd)
      (F.smooth.mono (Set.prod_mono subset_rfl (subset_univ e.baseSet))) (hK α) (hK β)
    intro p hpS
    exact (Bundle.contMDiffWithinAt_totalSpace.mp (hp p hpS)).2
  have hinv := (bI5 F.smooth x).2.2
  have ha (i j : Fin n) : Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => a p i j) (J ×ˢ e.baseSet) :=
    (contMDiffOn_const (c := EuclideanSpace.proj i)).clm_apply
      (hinv.clm_apply (contMDiffOn_const (c := EuclideanSpace.proj j)))
  have hq : Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ q
      (J ×ˢ e.baseSet) := by
    apply contMDiffOn_finsetSum
    intro α _
    apply contMDiffOn_finsetSum
    intro β _
    exact (contMDiffOn_finsetProd (fun r _ => ha (α r) (β r))).mul (hpair α β)
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hdom : J ×ˢ e.baseSet ∈ 𝓝 (t, x) :=
    prod_mem_nhds (mem_interior_iff_mem_nhds.mp ht) (e.open_baseSet.mem_nhds hx)
  apply (hq.contMDiffAt hdom).congr_of_eventuallyEq
  filter_upwards [hdom] with p hp
  exact (lyH
    (F.connection p.1) k x hp.2).symm
end PoincareMT.bY.Local
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
noncomputable local instance afrN : Qi
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afrO : Qn ℝ
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
set_option backward.isDefEq.respectTransparency false in
theorem y3l (g : RiemannianMetric n M) (q₀ : M) :
    let e := extChartAt (𝓡 n) q₀
    let B := axQ g e.symm
    let ρ := asc g e.symm
    ∃ S : ℝ, 0 ≤ S ∧ ∀ᶠ y in 𝓝 (e q₀), y ∈ e.target ∧
      ‖fderiv ℝ B y‖ ≤ S ∧ ‖(B y).inverse‖ ≤ S ∧ ρ y ≤ S ∧ ‖fderiv ℝ ρ y‖ ≤ S := by
  let e := extChartAt (𝓡 n) q₀
  let ρ := asc g e.symm
  obtain ⟨S, hS, _, d7⟩ := qde g q₀ (C := 0) le_rfl
  have hρ : Ql ℝ ∞ ρ (e q₀) :=
    (j2C g q₀).contDiffAt (extChartAt_target_mem_nhds (I := 𝓡 n) q₀)
  let A := fun y ↦ |ρ y| + ‖fderiv ℝ ρ y‖
  have hA : ContinuousAt A (e q₀) :=
    hρ.continuousAt.abs.add (hρ.continuousAt_fderiv (by simp)).norm
  have hnonneg (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ A y := by dsimp only [A]; positivity
  have hbound : ∀ᶠ y in 𝓝 (e q₀), A y < A (e q₀) + 1 :=
    hA (eventually_lt_nhds (lt_add_one _))
  refine ⟨S + A (e q₀) + 1, by linarith [hnonneg (e q₀)], ?_⟩
  filter_upwards [d7, hbound] with y hy hyA
  refine ⟨hy.1, ?_, ?_, ?_, ?_⟩
  · linarith [hy.2.2.1, hnonneg (e q₀)]
  · linarith [hy.2.2.2, hnonneg (e q₀)]
  · dsimp only [A] at hyA
    linarith [le_abs_self (ρ y), norm_nonneg (fderiv ℝ ρ y)]
  · dsimp only [A] at hyA
    linarith [abs_nonneg (ρ y)]
end PoincareMT.abG
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {I : mO}
structure bIN (F : bY n M I.domain)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ) where
  flow : bY n M (alD Q hQ a I).domain
  ahN : ∀ (s : ℝ) (x : M) (u v : Qb (𝓡 n) x),
    (flow.metric s).inner x u v = Q * (F.metric (am6 Q a s)).inner x u v
  bkE : ∀ s : ℝ,
    ame (F.metric (am6 Q a s)) (flow.metric s)
      (Diffeomorph.refl (𝓡 n) M ∞) Q
  ctA : ∀ [T3Space M] [Qm M] [Qq M], ∀ s : ℝ,
    aI5 (F.metric (am6 Q a s)) (flow.metric s)
      (Diffeomorph.refl (𝓡 n) M ∞) Q
noncomputable def dVG (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (I : mO) : (alD Q hQ a I).domain × M → I.domain × M :=
  fun p ↦ (j0E Q hQ a I p.1, p.2)
structure p7p [Nonempty M]
    {F : bY n M I.domain} {Q : ℝ} {hQ : 0 < Q} {a : ℝ}
    (R : bIN F Q hQ a)
    (source : asF F.metric I)
    (target : asF R.flow.metric (alD Q hQ a I)) where
  j0C : a0G source.aIM
  yK2 : a0G target.aIM
  comparison : Diffeomorph (gI n) (gI n)
    target.product.e9.Point source.product.e9.Point ∞
  ev5 : ∀ p : target.product.e9.Point,
    comparison p = dVG Q hQ a I p
  aLn : ∀ p :
    (target.product.oZ.interval (alD Q hQ a I)).Point × M,
    comparison (target.product.aLW p) =
      source.product.aLW (dVG Q hQ a I p)
  yK3 : ∀ (p :
    (target.product.oZ.interval (alD Q hQ a I)).Point × M)
    (b : ℝ) (u : Qb (𝓡 n) p.2),
    mfderiv (gI n) (gI n) comparison
      (target.product.aLW p)
      (mfderiv (gI n) (gI n) target.product.aLW p
        (b • (target.product.oZ.interval
          (alD Q hQ a I)).apD p.1, u)) =
      mfderiv (gI n) (gI n) source.product.aLW
        (dVG Q hQ a I p)
        ((b / Q) • (source.product.oZ.interval I).apD
          (dVG Q hQ a I p).1, u)
  lkz : ∀ p : target.product.e9.Point,
    mfderiv (gI n) (gI n) comparison p
      (target.product.e9.ajt p) =
      (1 / Q : ℝ) • source.product.e9.ajt (comparison p)
  j0D : ∀ p : target.product.e9.Point,
    target.product.e9.Horizontal p ≃L[ℝ]
      source.product.e9.Horizontal (comparison p)
  yK4 : ∀ (p : target.product.e9.Point)
    (v : target.product.e9.Horizontal p),
    (j0D p v).val =
      mfderiv (gI n) (gI n) comparison p v.val
  lxd : ∀ (p : target.product.e9.Point)
    (u v : target.product.e9.Horizontal p),
    target.product.e9.q8.inner p u v =
      Q * source.product.e9.q8.inner (comparison p)
        (j0D p u) (j0D p v)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.aO
universe u
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [T2Space M] {g : RiemannianMetric 3 M}
theorem mm8 (D : aO g)
    (hD : D.adt) (x : M)
    (m5 : ∀ v : Qb (𝓡 3) x, v ≠ 0 → 0 < D.e4 x v v) :
    ∃ a b c : ℝ, b ≤ a ∧ c ≤ b ∧ 0 < c ∧
      D.aF x = a + b + c ∧ D.z6 x = a ^ 2 + b ^ 2 + c ^ 2 ∧
      (∑ i, ∑ j, ∑ k,
        D.e4 x (g.orthonormalBasis x i) (g.orthonormalBasis x j) *
        D.e4 x (g.orthonormalBasis x j) (g.orthonormalBasis x k) *
        D.e4 x (g.orthonormalBasis x k) (g.orthonormalBasis x i)) =
          a ^ 3 + b ^ 3 + c ^ 3 := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  let C : Matrix _ _ ℝ := fun i j => D.e4 x (b i) (b j)
  let T : Qb (𝓡 3) x →ₗ[ℝ] Qb (𝓡 3) x :=
    C.toLin b.toBasis b.toBasis
  have hsym (i j) : C i j = C j i :=
    (hD.2.2.2.1 x (b i) (b j) (b i) (b j)).2.2.2
  have hT : T.IsSymmetric := (Matrix.isSymmetric_toLin_iff b).mpr (by
    ext i j
    exact hsym j i)
  have hd : Module.finrank ℝ (Qb (𝓡 3) x) = 3 := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin 3)), finrank_euclideanSpace]
    simp
  let e := hT.eigenvalues hd
  let v := hT.eigenvectorBasis hd
  have hentry (i j) : inner ℝ (b i) (T (b j)) = C i j := by
    have hm : LinearMap.toMatrix b.toBasis b.toBasis T = C :=
      LinearMap.toMatrix_toLin b.toBasis b.toBasis C
    simpa only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply] using
      congrFun (congrFun hm i) j
  have zF (u v : Qb (𝓡 3) x) : inner ℝ u (T v) = D.e4 x u v := by
    rw [D.emT x u v]
    conv_lhs => rw [← b.sum_repr' u, ← b.sum_repr' v]
    simp only [map_sum, map_smul, inner_sum, sum_inner,
      real_inner_smul_left, real_inner_smul_right, hentry]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change _ = C i j * inner ℝ (b i) u * inner ℝ (b j) v
    ring
  have hpos : 0 < e 2 := by
    have hp := m5 (v 2) (v.toBasis.ne_zero 2)
    rw [← zF, hT.apply_eigenvectorBasis hd] at hp
    simpa [v, e, real_inner_smul_right, (hT.eigenvectorBasis hd).inner_eq_ite] using hp
  have htrace (k : ℕ) : Matrix.trace (C ^ k) = ∑ i, (e i) ^ k := by
    have hm : LinearMap.toMatrix b.toBasis b.toBasis T = C :=
      LinearMap.toMatrix_toLin b.toBasis b.toBasis C
    rw [← hm, LinearMap.toMatrix_pow,
      ← LinearMap.trace_eq_matrix_trace ℝ b.toBasis,
      LinearMap.trace_eq_matrix_trace ℝ v.toBasis,
      ← LinearMap.toMatrix_pow, hT.toMatrix_eigenvectorBasis hd,
      Matrix.diagonal_pow, Matrix.trace_diagonal]
    rfl
  refine ⟨e 0, e 1, e 2, hT.eigenvalues_antitone hd (by decide),
    hT.eigenvalues_antitone hd (by decide), hpos, ?_, ?_, ?_⟩
  · simpa only [pow_one, Matrix.trace, Matrix.diag_apply, C, b,
      Fin.sum_univ_three, aF] using htrace 1
  · have h := htrace 2
    simp only [pow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] at h
    simp_rw [hsym] at h
    simpa only [C, b, ← pow_two, Fin.sum_univ_three, z6] using h
  · have h := htrace 3
    have c7S : Matrix.trace (C ^ 3) = ∑ i, ∑ j, ∑ k, C i j * C j k * C k i := by
      rw [show C ^ 3 = C * C * C by noncomm_ring]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    rw [c7S] at h
    simpa only [C, b, Fin.sum_univ_three] using h
theorem zjd
    (D : aO g) (hD : D.adt) (x : M)
    (m5 : ∀ v : Qb (𝓡 3) x, v ≠ 0 → 0 < D.e4 x v v)
    (a2z : 0 ≤ D.aF x *
      (∑ i, ∑ j, D.e4 x (g.orthonormalBasis x i) (g.orthonormalBasis x j) *
        (∑ a, ∑ c, D.jW x (g.orthonormalBasis x i) (g.orthonormalBasis x a)
          (g.orthonormalBasis x j) (g.orthonormalBasis x c) *
          D.e4 x (g.orthonormalBasis x a) (g.orthonormalBasis x c))) -
        D.z6 x ^ 2) :
    D.z6 x = D.aF x ^ 2 / 3 := by
  obtain ⟨a, b, c, hab, hbc, hc, hR, hS, bav⟩ :=
    D.mm8 hD x m5
  rw [D.pE2 hD, hR, hS, bav] at a2z
  have hP : Poincare.cJQ.quartic a b c ≤ 0 := by
    rw [Poincare.cJQ.pE1]
    dsimp only [Poincare.cJQ.normSq,
      Poincare.cJQ.scalar]
    nlinarith only [a2z]
  have hbound := Poincare.cJQ.qjz
    hab hbc hc.le
  have hzero : Poincare.cJQ.dGt a b c = 0 := by
    apply le_antisymm _ (Poincare.cJQ.fmP a b c)
    exact nonpos_of_mul_nonpos_right (hbound.trans hP)
      (mul_pos (by norm_num) (sq_pos_of_pos hc))
  dsimp only [Poincare.cJQ.dGt,
    Poincare.cJQ.normSq,
    Poincare.cJQ.scalar] at hzero
  rw [hR, hS]
  linarith only [hzero]
theorem qjA (D : aO g)
    (hD : D.adt) (x : M)
    (m5 : ∀ v : Qb (𝓡 3) x, v ≠ 0 → 0 < D.e4 x v v) :
    0 < D.aF x := by
  obtain ⟨a, b, c, hab, hbc, hc, hR, _, _⟩ := D.mm8 hD x m5
  rw [hR]
  linarith
theorem zje
    (D : aO g) (hD : D.adt) (x : M)
    (m5 : ∀ v : Qb (𝓡 3) x, v ≠ 0 → 0 < D.e4 x v v) :
    D.aF x ^ 2 / 3 ≤ D.z6 x := by
  obtain ⟨a, b, c, _, _, _, hR, hS, _⟩ := D.mm8 hD x m5
  rw [hR, hS]
  exact sub_nonneg.mp (Poincare.cJQ.fmP a b c)
theorem zjf
    (D : aO g) (x : M)
    (hnorm : D.z6 x = D.aF x ^ 2 / 3)
    (u v : Qb (𝓡 3) x) :
    D.e4 x u v = (D.aF x / 3) * g.inner x u v := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  let C := fun i j => D.e4 x (b i) (b j)
  let R := D.aF x
  have hd : Module.finrank ℝ (Qb (𝓡 3) x) = 3 := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin 3)), finrank_euclideanSpace]
    simp
  have htrace : ∑ i, C i i = R := rfl
  have hsq : (∑ i, ∑ j, (C i j - if i = j then R / 3 else 0) ^ 2) = 0 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [mul_ite, mul_zero, ite_pow, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_ite_eq, Finset.mem_univ, if_true,
      ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, hd, nsmul_eq_mul, htrace]
    change D.z6 x - 2 * R * (R / 3) + 3 * (R / 3) ^ 2 = 0
    rw [hnorm]
    dsimp only [R]
    ring
  have hC (i j) : C i j = if i = j then R / 3 else 0 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)).mp hsq i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp
      hi j (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hij)
  rw [D.emT]
  change (∑ i, ∑ j, C i j * inner ℝ (b i) u * inner ℝ (b j) v) = R / 3 * inner ℝ u v
  simp_rw [hC]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    mul_assoc, ← Finset.mul_sum]
  congr 1
  have hs (i) : inner ℝ (b i) u = inner ℝ u (b i) := real_inner_comm _ _
  simp_rw [hs]
  exact b.sum_inner_mul_inner u v
end PoincareMT.aO
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bY.Splitting
variable {M N : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qm M] [Qq M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [ConnectedSpace M]
  [Qc N] [Qe (Qa ℝ (Fin 2)) N]
  [Qd (𝓡 2) ∞ N]
  {S : akq 3 M} (G : apL S)
def qhS
    (s : N ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
    (h : ℝ → RiemannianMetric 2 N) (D : ∀ t, aO (h t))
    (aeV : ∀ t, t < 0 → aC7 (h t) (D t))
    (hinner : ∀ t, t < 0 → ∀ (p : N) (v w : Qb (𝓡 2) p),
      (h t).inner p v w = (-2 * t) * inner ℝ
        (mfderiv (𝓡 2) (𝓡 3) (fun x : N => (s x).1) p v)
        (mfderiv (𝓡 2) (𝓡 3) (fun x : N => (s x).1) p w))
    (e : (N × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ M)
    (z8 : ∀ t : ℝ, t < 0 → ∀ (z : N × ℝ)
      (v w : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
      (G.flow.metric t).inner (e z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
          (h t).inner z.1 v.1 w.1 + v.2 * w.2) :
    dFU G := by
  apply ziY G s h D aeV hinner e.symm
  intro t ht p v w
  obtain ⟨z, rfl⟩ := e.surjective p
  let L := e.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) z
  obtain ⟨v', hv⟩ := L.surjective v
  obtain ⟨w', hw⟩ := L.surjective w
  change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v' = v at hv
  change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w' = w at hw
  have yQ (u : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) z) :
      mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e.symm (e z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z u) = u := by
    have he := mfderiv_comp z (e.symm.contMDiff.mdifferentiable (by simp) (e z))
      (e.contMDiff.mdifferentiable (by simp) z)
    have hcomp : e.symm ∘ e = id := funext e.symm_apply_apply
    rw [hcomp, mfderiv_id] at he
    exact (congrArg (fun T => T u) he).symm
  rw [← hv, ← hw]
  change (G.flow.metric t).inner (e z)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v')
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w') =
      (h t).inner (e.symm (e z)).1
        (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e.symm (e z)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v')).1
        (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e.symm (e z)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w')).1 +
        (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e.symm (e z)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v')).2 *
        (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e.symm (e z)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w')).2
  rw [yQ, yQ, e.symm_apply_apply]
  exact z8 t ht z v' w'
end PoincareMT.bY.Splitting
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bY.Splitting
variable {M N C : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qm M] [Qq M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [ConnectedSpace M]
  [Qc N] [Qe (Qa ℝ (Fin 2)) N]
  [Qd (𝓡 2) ∞ N]
  [Qc C] [Qe (Qa ℝ (Fin 3)) C]
  [Qd (𝓡 3) ∞ C]
  {S : akq 3 M} (G : apL S)
def mmx
    (s : N ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
    (h : ℝ → RiemannianMetric 2 N) (D : ∀ t, aO (h t))
    (aeV : ∀ t, t < 0 → aC7 (h t) (D t))
    (hinner : ∀ t, t < 0 → ∀ (p : N) (v w : Qb (𝓡 2) p),
      (h t).inner p v w = (-2 * t) * inner ℝ
        (mfderiv (𝓡 2) (𝓡 3) (fun x : N => (s x).1) p v)
        (mfderiv (𝓡 2) (𝓡 3) (fun x : N => (s x).1) p w))
    (e : (N × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ C)
    (τ : C ≃ₘ⟮𝓡 3, 𝓡 3⟯ C)
    (hττ : Function.Involutive τ) (hfree : ∀ p, τ p ≠ p)
    (projection : C → M) (aAx : Qk (𝓡 3) (𝓡 3) ∞ projection)
    (hsurj : Function.Surjective projection)
    (aiS : ∀ p q, projection p = projection q ↔ q = p ∨ q = τ p)
    (z8 : ∀ t : ℝ, t < 0 → ∀ (z : N × ℝ)
      (v w : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
      (G.flow.metric t).inner ((projection ∘ e) z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (projection ∘ e) z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (projection ∘ e) z w) =
          (-2 * t) * inner ℝ
            (mfderiv (𝓡 2) (𝓡 3) (fun x : N => (s x).1) z.1 v.1)
            (mfderiv (𝓡 2) (𝓡 3) (fun x : N => (s x).1) z.1 w.1) +
          v.2 * w.2) :
    a3l G := by
  let d := mm3 s h D aeV hinner e.symm
  let : Qe (Qa ℝ (Fin 3)) (N × ℝ) :=
    RiemannianMetric.aAN (n := 2) (M := N)
  let : Qd (𝓡 3) ∞ (N × ℝ) :=
    RiemannianMetric.aKB (n := 2) (M := N)
  let a := RiemannianMetric.bN9 (n := 2) (M := N)
  let b : (N × ℝ) ≃ₘ⟮𝓡 3, 𝓡 3⟯ C := a.symm.trans e
  let a0O : (N × ℝ) ≃ₘ⟮𝓡 3, 𝓡 3⟯ (N × ℝ) := b.trans (τ.trans b.symm)
  let q : N × ℝ → M := projection ∘ b
  have hq : Qk (𝓡 3) (𝓡 3) ∞ q := aAx.comp b.contMDiff
  have av3 (z : N × ℝ) : a0O z = b.symm (τ (b z)) := rfl
  have mmv : Function.Involutive a0O := by
    intro z
    rw [av3, av3, b.apply_symm_apply, hττ, b.symm_apply_apply]
  have mmw (z : N × ℝ) : a0O z ≠ z := by
    intro heq
    have he := congrArg b heq
    rw [av3, b.apply_symm_apply] at he
    exact hfree (b z) he
  have zij (z w : N × ℝ) : q z = q w ↔ w = z ∨ w = a0O z := by
    change projection (b z) = projection (b w) ↔ _
    rw [aiS]
    constructor
    · rintro (he | he)
      · exact Or.inl (b.injective he)
      · right
        apply b.injective
        change b w = b (a0O z)
        rw [av3, b.apply_symm_apply]
        exact he
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (b.apply_symm_apply _)
  have hba (z : N × ℝ) : b (a z) = e z := by
    change e (a.symm (a z)) = e z
    rw [a.symm_apply_apply]
  have hcomp : q ∘ a = projection ∘ e := by
    funext z
    change projection (b (a z)) = projection (e z)
    rw [hba]
  apply d.zii G a0O a0O.contMDiff mmv mmw q hq
    (hsurj.comp b.surjective) zij
  intro t ht p v w
  obtain ⟨z, rfl⟩ := a.surjective p
  let L := a.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) z
  obtain ⟨v', hv⟩ := L.surjective v
  obtain ⟨w', hw⟩ := L.surjective w
  change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) a z v' = v at hv
  change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) a z w' = w at hw
  rw [← hv, ← hw]
  have hderiv (u : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) z) :
      mfderiv (𝓡 3) (𝓡 3) q (a z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) a z u) =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (projection ∘ e) z u := by
    have he := mfderiv_comp z (hq.mdifferentiable (by simp) (a z))
      (a.contMDiff.mdifferentiable (by simp) z)
    rw [hcomp] at he
    exact (congrArg (fun T => T u) he).symm
  change (h t).c69.inner (a z)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) a z v')
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) a z w') = _
  rw [RiemannianMetric.eHa]
  change (h t).inner z.1 v'.1 w'.1 + v'.2 * w'.2 =
    (G.flow.metric t).inner (q (a z))
      (mfderiv (𝓡 3) (𝓡 3) q (a z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) a z v'))
      (mfderiv (𝓡 3) (𝓡 3) q (a z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) a z w'))
  rw [hderiv, hderiv]
  change (h t).inner z.1 v'.1 w'.1 + v'.2 * w'.2 =
    (G.flow.metric t).inner (projection (b (a z))) _ _
  rw [hba, hinner t ht]
  exact (z8 t ht z v' w').symm
end PoincareMT.bY.Splitting
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [Qm M] [Qq M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [ConnectedSpace M]
  {K : oz n M} {S : afq K}
theorem j0e (G : ahf S)
    (q : G.limit.carrier.carrier) (j r : ℕ) (a b : Fin n)
    {A : Set (ℝ × Qa ℝ (Fin n))} (hA : Qo A)
    (hsub : A ⊆ {p | p.1 ∈ a9r j ∧
      p.2 ∈ (extChartAt (𝓡 n) q).target ∧
      (extChartAt (𝓡 n) q).symm p.2 ∈ G.exhaustion j}) :
    TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ r (bUk (G.embedding k) q a b))
      (iteratedFDeriv ℝ r (G.limit.carrier.ahT q
        (fun t x v w => (G.limit.flow.metric t).inner x v w) a b)) atTop A := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨N, _, hN⟩ := G.aWC q j r A hA hsub ε hε
  filter_upwards [eventually_ge_atTop N] with k hk p hp
  simpa only [dist_eq_norm, bUm, norm_sub_rev] using hN k hk a b p hp
theorem qj0 {k : ℕ} (hk : 1 ≤ k) :
    a9r k ∈ 𝓝 (-1 : ℝ) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  apply Icc_mem_nhds
  · linarith
  · have hpos : 0 < (k : ℝ) + 1 := by positivity
    have hi : ((k : ℝ) + 1)⁻¹ < 1 := (inv_lt_one₀ hpos).mpr (by linarith)
    linarith
theorem zk2
    (G : ahf S) (q : G.limit.carrier.carrier)
    (j r : ℕ) (a b : Fin n) {A : Set (Qa ℝ (Fin n))}
    (hA : Qo A)
    (hsub : A ⊆ {y | y ∈ (extChartAt (𝓡 n) q).target ∧
      (extChartAt (𝓡 n) q).symm y ∈ G.exhaustion j}) :
    TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ r (fun y =>
        bUk (G.embedding k) q a b (-1, y)))
      (iteratedFDeriv ℝ r (fun y => G.limit.carrier.ahT q
        (fun t x v w => (G.limit.flow.metric t).inner x v w) a b (-1, y))) atTop A := by
  let P := ContinuousMultilinearMap.compContinuousLinearMapL
    (𝕜 := ℝ) (F := ℝ) (fun _ : Fin r =>
      ContinuousLinearMap.inr ℝ ℝ (Qa ℝ (Fin n)))
  let A' : Set (ℝ × Qa ℝ (Fin n)) := (fun y => (-1, y)) '' A
  have hA' : Qo A' := hA.image (continuous_const.prodMk continuous_id)
  have hsub' : A' ⊆ {p | p.1 ∈ a9r j ∧
      p.2 ∈ (extChartAt (𝓡 n) q).target ∧
      (extChartAt (𝓡 n) q).symm p.2 ∈ G.exhaustion j} := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨G.fpk j, hsub hy⟩
  have ht := (G.j0e q j r a b hA' hsub').comp
    (fun y : Qa ℝ (Fin n) => (-1, y))
  have hs := P.uniformContinuous.comp_tendstoUniformlyOn (ht.mono (fun y hy => ⟨y, hy, rfl⟩))
  have hlim : ∀ y ∈ A,
      iteratedFDeriv ℝ r (fun z => G.limit.carrier.ahT q
        (fun t x v w => (G.limit.flow.metric t).inner x v w) a b (-1, z)) y =
      P (iteratedFDeriv ℝ r (G.limit.carrier.ahT q
        (fun t x v w => (G.limit.flow.metric t).inner x v w) a b) (-1, y)) := by
    intro y hy
    ext v
    exact Poincare.Analysis.bPq _
      (G.iCx q a b (-1, y) (by norm_num)
        (hsub hy).1) r v
  have hsource : ∀ᶠ k in atTop, ∀ y ∈ A,
      iteratedFDeriv ℝ r (fun z => bUk (G.embedding k) q a b (-1, z)) y =
      P (iteratedFDeriv ℝ r (bUk (G.embedding k) q a b) (-1, y)) := by
    have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ G.aM9
    filter_upwards [eventually_ge_atTop (max j 1)] with k hk y hy
    ext v
    exact Poincare.Analysis.bPq _
      ((G.embedding k).mc9 (G.ae9 k)
        q a b (-1, y) (qj0 ((le_max_right _ _).trans hk)) (by norm_num)
        ⟨(hsub hy).1, hmono ((le_max_left _ _).trans hk) (hsub hy).2⟩) r v
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hs ε hε, hsource] with k hk heq y hy
  rw [heq y hy, hlim y hy]
  exact hk y hy
end PoincareMT.ahf
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure pUo (n : Nat) where
  carrier : Fin n → Type u
  group : ∀ i, Group (carrier i)
  kind : ∀ i, (Finite (carrier i)) ∨
    Nonempty (carrier i ≃* Multiplicative ℤ)
def jzH (G : Type u) [Group G] : Prop :=
  ∃ n : Nat, ∃ F : pUo.{u} n,
    letI : ∀ i, Group (F.carrier i) := F.group
    Nonempty (G ≃* Monoid.CoprodI F.carrier)
abbrev dq4 {A : l5.{u}}
    (C : aAY A) : Type u :=
  FundamentalGroup C.carrier.carrier C.basepoint
structure b66 (G H : Type u)
    [Group G] [Group H] where
  factor_map : G →* H
  pUp : Subgroup G
  x8a : factor_map.ker = pUp
  factor_surjective : Function.Surjective factor_map
  edd : H →* G
  pUq : Function.Injective edd
  l6k : factor_map.comp edd = MonoidHom.id H
theorem b66.jW5
    {G H : Type u} [Group G] [Group H]
    (D : b66 G H) [Subsingleton G] :
    Subsingleton H := by
  constructor
  intro a b
  apply D.pUq
  exact Subsingleton.elim _ _
structure fZs
    {A B : l5.{u}}
    (C : a8b A B) where
  fZu : ∀ (i : Fin C.a4D),
    C.kind i = .awG → (C.piece i).carrier → A.carrier
  l6l : ∀ (i : Fin C.a4D) (hi : C.kind i = .awG)
      (x : (C.piece i).carrier),
    b66
      (FundamentalGroup A.carrier (fZu i hi x))
      (FundamentalGroup (C.piece i).carrier x)
structure izY (F : kW.{u}) (T : ℝ)
    (component : ∀ s : Set.Icc (0 : ℝ) T,
      aAY (F.slice s.1)) where
  bhj : T ∈ F.vO
  l6m : 0 ≤ T
  afN : Set.Icc (0 : ℝ) T ⊆ F.vO
  lG : Finset ℝ
  esH : (↑lG : Set ℝ) =
    F.lG ∩ Set.Icc 0 T
  jzG :
    Subsingleton
      (dq4
        (component ⟨0, ⟨le_rfl, l6m⟩⟩))
  pUr : ∀ (a b : Set.Icc (0 : ℝ) T) (_hab : a.1 < b.1)
      (_hdisjoint : Disjoint F.lG (Set.Ioc a.1 b.1)),
      Nonempty (dq4 (component a) ≃*
        dq4 (component b))
  pUs : ∀ (s : Set.Icc (0 : ℝ) T)
      (hs : s.1 ∈ F.lG)
      (hpost : Nonempty (F.slice s.1).carrier),
      letI := hpost
      Nonempty (b66
        (dq4
          (component ⟨(F.event s.1 hs).kQ,
            ⟨(F.event s.1 hs).ayz,
              (F.event s.1 hs).ag9.le.trans s.2.2⟩⟩))
        (dq4 (component s)))
structure l6n (F : kW.{u}) (T : ℝ)
    (component : ∀ s : Set.Icc (0 : ℝ) T,
      aAY (F.slice s.1))
    (I : izY F T component) where
  persists : ∀ s : Set.Icc (0 : ℝ) T,
    Subsingleton (dq4 (component s))
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem jXa
    {A : l5.{u}} (C : aAY A)
    {x : A.carrier} (hx : x ∈ range C.inclusion) : C.inclusion (C.inverse x) = x := by
  obtain ⟨y, rfl⟩ := hx
  exact congrArg C.inclusion (C.tA y)
theorem x8Y
    {A B : l5.{u}} {U : Set A.carrier} {V : Set B.carrier}
    (e : ak4 A B U V) (hU : IsOpen U) (hV : IsOpen V)
    (y : B.carrier) (hy : y ∈ V) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e.inverse y := by
  let d : Qp (𝓡 3) (𝓡 3) B.carrier A.carrier ∞ :=
    { toFun := e.inverse
      invFun := e.map
      source := V
      target := U
      map_source' := by
        intro x hx
        exact e.axZ.subset ⟨x, hx, rfl⟩
      map_target' := by
        intro x hx
        exact e.aoi.subset ⟨x, hx, rfl⟩
      left_inv' := e.z7
      right_inv' := e.tA
      open_source := hV
      open_target := hU
      contMDiffOn_toFun := e.yF
      contMDiffOn_invFun := e.agA }
  exact ⟨d, hy, fun _ _ => rfl⟩
theorem x8Z
    {A : l5.{u}} (C : aAY A)
    (x : A.carrier) (hx : x ∈ range C.inclusion) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ C.inverse x := by
  let d : Qp (𝓡 3) (𝓡 3) A.carrier C.carrier.carrier ∞ :=
    { toFun := C.inverse
      invFun := C.inclusion
      source := range C.inclusion
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun y _ => ⟨y, rfl⟩
      left_inv' := fun _ hy => jXa C hy
      right_inv' := fun y _ => C.tA y
      open_source := C.bSV.isOpen_range
      open_target := isOpen_univ
      contMDiffOn_toFun := C.yF
      contMDiffOn_invFun := C.aBh.contMDiffOn }
  exact ⟨d, hx, fun _ _ => rfl⟩
end PoincareMT
end
section
namespace PoincareMT.je
theorem lX1 {c T D : ℝ}
    (hc : 0 < c) (hT : 0 ≤ T) (hD : 0 ≤ D) :
    ∃ azj aIQ : ℝ,
      1 / 2 < azj ∧ azj < aIQ ∧ aIQ < 1 ∧
      0 < 2 * azj - 1 ∧ 2 * azj - 1 < azj ∧
      2 * T * D < c / (2 * (1 - (2 * azj - 1))) := by
  let eps := min (1 / 4 : ℝ) (c / (16 * (T * D + 1)))
  have hTD : 0 ≤ T * D := mul_nonneg hT hD
  have hden : 0 < 16 * (T * D + 1) := by positivity
  have oQ : 0 < eps := lt_min (by norm_num) (div_pos hc hden)
  have aiw : eps ≤ 1 / 4 := min_le_left _ _
  have apU : eps * (16 * (T * D + 1)) ≤ c :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  refine ⟨1 - eps, (1 + (1 - eps)) / 2, by linarith, by linarith,
    by linarith, by linarith, by linarith, ?_⟩
  apply (lt_div_iff₀ (show 0 < 2 * (1 - (2 * (1 - eps) - 1)) by linarith)).mpr
  nlinarith [mul_nonneg oQ.le hTD]
theorem xD2 {c T D H ell theta : ℝ}
    (hD : 0 ≤ D) (hH : 0 < H)
    (hell : ell ≤ T) (lX : 1 / 2 < theta)
    (apU : 2 * T * D < c / (2 * (1 - (2 * theta - 1))))
    (acM : theta * H ≤ ell →
      ∃ R : ℝ, R ≤ D ∧ c / (2 * (1 - (2 * theta - 1))) ≤ H * R) :
    ell < theta * H := by
  by_cases kF : ell ≤ H / 2
  · nlinarith
  · by_contra hnot
    obtain ⟨R, hR, xD3⟩ := acM (le_of_not_gt hnot)
    have hHD : H * R ≤ H * D := mul_le_mul_of_nonneg_left hR hH.le
    have lZt : H ≤ 2 * T := by linarith
    have xD4 : H * D ≤ 2 * T * D := mul_le_mul_of_nonneg_right lZt hD
    exact (not_le_of_gt apU) (xD3.trans (hHD.trans xD4))
end PoincareMT.je
end
section
open Set
universe u
namespace PoincareMT.je
theorem iwL
    {K : agd} (p : afC K)
    {F : kW.{u}} {O : adG F}
    {base Q T s R d : ℝ} (hBase : base ∈ Ico (wO p.i) O.H)
    (hT : 0 ≤ T) (aN1 : 64 * (T + 1) ≤ Q) (hR : Q ≤ R) (hd : d ≤ 1)
    (hs : s ∈ Ico (base - T / Q) base) :
    Icc (s - d / R) s ⊆ abg O ∩
      Ico (wO (p.i - 1)) O.H := by
  have a3W : 0 < Q := by linarith
  have aja : 0 < R := a3W.trans_le hR
  have hdR : d / R ≤ 1 / Q := by
    calc
      d / R ≤ 1 / R := div_le_div_of_nonneg_right hd aja.le
      _ ≤ 1 / Q := by simpa only [one_div] using inv_anti₀ a3W hR
  have tO : T / Q + 1 / Q ≤ 1 / 64 := by
    rw [← add_div]
    exact (div_le_iff₀ a3W).mpr (by linarith)
  have gHZ : 1 / 32 ≤ wO (p.i - 1) :=
    div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      (by norm_num)
  have cJ0 : wO p.i = 2 * wO (p.i - 1) := by
    calc
      wO p.i = wO (p.i - 1 + 1) := by
        rw [Nat.sub_add_cancel p.i_pos]
      _ = 2 * wO (p.i - 1) := by
        unfold wO
        rw [pow_succ]
        ring
  have iwM : wO (p.i - 1) < s - d / R := by
    rw [cJ0] at hBase
    linarith [hBase.1, hs.1]
  intro u hu
  have a6x := iwM.trans_le hu.1
  have clP := hu.2.trans_lt (hs.2.trans hBase.2)
  exact ⟨⟨by linarith, clP⟩, a6x.le, clP⟩
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.je
theorem pHv
    {X : Type u} [Qc X]
    [Qe (Qa ℝ (Fin 3)) X] [Qd (𝓡 3) ∞ X]
    (g : RiemannianMetric 3 X) (D : aO g)
    (B : r6 3 X 2) {k m : ℕ} (hkm : k ≤ m) (x : X) :
    aYV g D B k x ≤
      aYV g D B m x := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hkm 1))
  intro j _ _
  exact sq_nonneg _
theorem ivQ
    {F : kW.{u}} {S : anL F.n5}
    {A eta fmX t : ℝ} {I : Set ℝ} {U : Set (F.slice t).carrier}
    {e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) I U}
    {chart : cZ → (F.slice t).carrier}
    (jh : 0 < eta) (hle : eta ≤ fmX)
    (acM : atT F S A eta e chart) :
    atT F S A fmX e chart := by
  obtain ⟨b, hb, bMt, htime, himage, qO⟩ := acM
  have horder : ⌊fmX⁻¹⌋₊ ≤ ⌊eta⁻¹⌋₊ :=
    Nat.floor_mono ((inv_le_inv₀ (jh.trans_le hle) jh).mpr hle)
  refine ⟨b, hb.trans_le (pow_le_pow_left₀ jh.le hle 2),
    bMt, htime, himage, ?_⟩
  intro s hs x hx
  exact (pHv (S.metric s) (S.connection s)
    _ horder x).trans (qO s hs x hx)
end PoincareMT.Proofs.je
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
theorem xwS
    {C : l5.{u}} {g : RiemannianMetric 3 C.carrier}
    (D : aO g) {eta : ℝ} {x : C.carrier}
    (patch : cTq C eta⁻¹ x) (jh : 0 < eta) (cQ : eta < 1 / 2)
    (hscalar : D.aF x = 1)
    (lZ : acF eta 0 (oP g patch.coordinate)) :
    ∃ N : d9 g,
      N.epsilon = eta ∧ N.scale = 1 ∧ N.center = x ∧ N.connection = D ∧
        N.carrier = patch.carrier ∧ N.cO = patch.coordinate := by
  let N : d9 g := {
    epsilon := eta
    epsilon_pos := jh
    aiJ := cQ
    scale := 1
    iO := zero_lt_one
    center := x
    connection := D
    aiy := by rw [hscalar]; exact zero_lt_one
    aye := by rw [hscalar]; simp
    carrier := patch.carrier
    rO := patch.rO
    coordinate := patch.jTM
    cO := patch.coordinate
    cO_eq := fun _ => rfl
    acz := patch.av5
    dD := patch.inverse
    aa3 := fun y hy => ⟨mem_univ _, patch.inverse_domain y hy⟩
    dD_left := fun z =>
      patch.aZ1 ⟨mem_univ z.1, z.2.2⟩
    dD_right := fun y hy => Subtype.ext (patch.aZ2 hy)
    afX := patch.yF
    lK := patch.coordinate '' (univ ×ˢ ({0} : Set ℝ))
    amF := rfl
    aay := by
      obtain ⟨z, hz⟩ := patch.brd
      exact ⟨(z, 0), ⟨mem_univ _, rfl⟩, hz⟩
    abQ := by
      rintro y ⟨⟨z, s⟩, ⟨_, hs⟩, rfl⟩
      have hs0 : s = 0 := hs
      rw [hs0, ← patch.baW]
      exact ⟨(z, 0), ⟨mem_univ _, by
        constructor <;> linarith [patch.length_pos]⟩, rfl⟩
    aj0 := ⟨by simpa only [inv_one, one_pow, one_mul] using lZ⟩ }
  exact ⟨N, rfl, rfl, rfl, rfl, rfl, rfl⟩
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
variable {G : uO.{u}} {F : kW.{u}}
  {C : l5.{u}} {origin scale : ℝ}
  {I : Set ℝ} {U : Set C.carrier}
noncomputable def l1Z
    (e : abI G C origin scale I U) (hU : IsOpen U)
    (s : ℝ) (hs : s ∈ I) :
    Qp (𝓡 3) (𝓡 3) C.carrier
      (G.slice (origin + s / scale)).carrier ∞ where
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
noncomputable def xNL (R : aG8 G F)
    (t : ℝ) (ht : t ∈ G.interval) :
    Qp (𝓡 3) (𝓡 3) (G.slice t).carrier (F.slice t).carrier ∞ where
  toFun := R.forward t ht
  invFun := R.inverse t ht
  source := univ
  target := range (R.forward t ht)
  map_source' x _ := mem_range_self x
  map_target' _ _ := mem_univ _
  left_inv' x _ := R.tA t ht x
  right_inv' _ hx := R.z7 t ht hx
  open_source := isOpen_univ
  open_target := (R.az5 t ht).isOpen_range
  contMDiffOn_toFun := (R.aa6 t ht).contMDiffOn
  contMDiffOn_invFun := R.yF t ht
noncomputable def gIv (e : abI G C origin scale I U)
    (R : aG8 G F) (s : ℝ) (hs : s ∈ I)
    (ht : origin + s / scale ∈ G.interval) :
    C.carrier → (F.slice (origin + s / scale)).carrier :=
  R.forward (origin + s / scale) ht ∘ e.forward s hs
theorem xNJ
    (e : abI G C origin scale I U) (hU : IsOpen U)
    (R : aG8 G F) (s : ℝ) (hs : s ∈ I)
    (ht : origin + s / scale ∈ G.interval) :
    Topology.IsOpenEmbedding (fun x : U => gIv e R s hs ht x) := by
  exact (R.az5 (origin + s / scale) ht).comp
    (l1Z e hU s hs).toOpenPartialHomeomorph.isOpenEmbedding_restrict
end PoincareMT.je
end
section
open Set Filter
open scoped Topology ENNReal
universe u
namespace PoincareMT.je
def cu5 (V : aew.{u}) (T : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ A : ℝ, 0 < A → ∀ eta : ℝ, 0 < eta →
    ∀ᶠ k in atTop, Nonempty (aJN V k A T B eta)
def fXm (V : aew.{u}) : Set ℝ≥0∞ :=
  {H | ∀ T : ℝ, 0 < T → ENNReal.ofReal T < H → cu5 V T}
theorem lW5
    {V : aew.{u}} {T T' : ℝ}
    (h : cu5 V T) (hT : T' ≤ T) :
    cu5 V T' := by
  obtain ⟨B, hB, hc⟩ := h
  refine ⟨B, hB, fun A hA eta jh => ?_⟩
  filter_upwards [hc A hA eta jh] with k hk
  exact hk.map (fun e => jTf e le_rfl hT le_rfl le_rfl)
theorem pFW
    {V : aew.{u}} {T : ℝ}
    (h : cu5 V T) {sigma : ℕ → ℕ} (oO : StrictMono sigma) :
    cu5 (bJA V sigma oO) T := by
  obtain ⟨B, hB, hc⟩ := h
  refine ⟨B, hB, fun A hA eta jh => ?_⟩
  filter_upwards [oO.tendsto_atTop.eventually (hc A hA eta jh)] with k hk
  exact jTv.mpr hk
theorem pGS
    (V : aew.{u}) (T : ℝ) :
    cu5 V T ↔
      ∃ b : ℕ, ∀ a m : ℕ, ∀ᶠ k in atTop,
        Nonempty (aJN V k (a + 1) T b (1 / (m + 1))) := by
  constructor
  · rintro ⟨B, _hB, hc⟩
    obtain ⟨b, hb⟩ := exists_nat_ge B
    refine ⟨b, fun a m => ?_⟩
    filter_upwards [hc (a + 1) (by positivity) (1 / (m + 1)) (by positivity)] with k hk
    exact hk.map (fun e => jTf e le_rfl le_rfl hb le_rfl)
  · rintro ⟨b, hc⟩
    refine ⟨b, Nat.cast_nonneg b, fun A _hA eta jh => ?_⟩
    obtain ⟨a, ha⟩ := exists_nat_ge A
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt jh
    filter_upwards [hc a m] with k hk
    exact hk.map (fun e => jTf e
      (by linarith : A ≤ (a : ℝ) + 1) le_rfl le_rfl hm.le)
theorem xtH
    {V : aew.{u}} (hdec : fmS V)
    {sigma : ℕ → ℕ} (oO : StrictMono sigma) (q : ℚ)
    (h : cu5 (bJA V sigma oO) q) :
    cu5 V q := by
  obtain ⟨b, hb⟩ := (pGS _ _).mp h
  apply (pGS _ _).mpr
  refine ⟨b, fun a m => ?_⟩
  rcases hdec q b a m with hyes | hno
  · exact hyes
  · have aRU : ∀ᶠ k in atTop,
        Nonempty (aJN V (sigma k) (a + 1) q b (1 / (m + 1))) :=
      (hb a m).mono (fun _ hk => jTv.mp hk)
    obtain ⟨k, hk, hn⟩ := (aRU.and (oO.tendsto_atTop.eventually hno)).exists
    exact (hn hk).elim
theorem xtI {T : ℝ} {H : ℝ≥0∞}
    (hT : 0 < T) (hH : ENNReal.ofReal T < H) :
    ∃ q : ℚ, T < (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < H := by
  by_cases htop : H = ⊤
  · obtain ⟨q, hq, _⟩ := exists_rat_btwn (show T < T + 1 by linarith)
    exact ⟨q, hq, htop ▸ ENNReal.ofReal_lt_top⟩
  · have hreal : T < H.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hT.le htop).mp hH
    obtain ⟨q, hq, hqH⟩ := exists_rat_btwn hreal
    exact ⟨q, hq, (ENNReal.ofReal_lt_iff_lt_toReal (hT.trans hq).le htop).mpr hqH⟩
theorem pGT
    {V : aew.{u}} (hdec : fmS V)
    {sigma : ℕ → ℕ} (oO : StrictMono sigma) :
    fXm (bJA V sigma oO) =
      fXm V := by
  ext H
  constructor
  · intro h T hT hTH
    obtain ⟨q, hq, hqH⟩ := xtI hT hTH
    exact lW5
      (xtH hdec oO q
        (h q (hT.trans hq) hqH)) hq.le
  · intro h T hT hTH
    exact pFW (h T hT hTH) oO
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Poincare.Gluing
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
theorem xrV
    {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
    {N : Type v} [Qc N]
    [Qe (Qa ℝ (Fin 3)) N] [Qd (𝓡 3) ∞ N]
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N) (f : M → N) (x : M)
    (lZ : ∀ v w : Qb (𝓡 3) x,
      g.cV x v ≤ 1 → g.cV x w ≤ 1 →
      |h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
          (mfderiv (𝓡 3) (𝓡 3) f x w) - g.inner x v w| < 1)
    (v : Qb (𝓡 3) x) :
    h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
      (mfderiv (𝓡 3) (𝓡 3) f x v) ≤ 4 * g.inner x v v := by
  by_cases hv : v = 0
  · subst v
    simp
  let a := g.cV x v
  have ha : 0 < a := Real.sqrt_pos.mpr (g.pos x v hv)
  have ha2 : a ^ 2 = g.inner x v v := Real.sq_sqrt (g.pos x v hv).le
  let w : Qb (𝓡 3) x := a⁻¹ • v
  have hw : g.cV x w = 1 := by
    dsimp [w, RiemannianMetric.cV]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [show a⁻¹ * (a⁻¹ * g.inner x v v) = a⁻¹ ^ 2 * a ^ 2 by rw [ha2]; ring]
    rw [show a⁻¹ ^ 2 * a ^ 2 = 1 by field_simp, Real.sqrt_one]
  have hbound := (le_abs_self _).trans_lt (lZ w w hw.le hw.le)
  simp only [w, map_smul, smul_apply, smul_eq_mul] at hbound
  have hainv : a⁻¹ ^ 2 * a ^ 2 = 1 := by field_simp
  have hpos : 0 < a⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr ha)
  nlinarith [g.pos x v hv]
open adN
theorem xrT
    (U : ℕ → Set (Qa ℝ (Fin 3))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    (O : avO (fun i => Piece U i)) (hO : buN U hU O)
    [T2Space (Quotient O.setoid)]
    (E : ℕ → Set (Quotient O.setoid)) (hE : ∀ k, IsOpen (E k))
    (hmono : Monotone E) (hcover : (⋃ k, E k) = univ)
    {N : ℕ → Type u} [∀ k, Qc (N k)]
    [∀ k, Qe (Qa ℝ (Fin 3)) (N k)]
    [∀ k, Qd (𝓡 3) ∞ (N k)]
    (f : ∀ k, Quotient O.setoid → N k)
    (hf : letI := atE U hU O
      ∀ k, IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (f k) (E k))
    (h : ∀ k, RiemannianMetric 3 (N k))
    (g : ∀ i, a7w U hU i) (hg : bK7 U hU O g)
    (B : ℕ → Qa ℝ (Fin 3) →
      Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ)
    (hB : ∀ i, Qs (B i) (U i))
    (hcoeff : letI : ∀ i, Qe (Qa ℝ (Fin 3)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI : ∀ i, Qd (𝓡 3) ∞ (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
      ∀ i (x : Piece U i) v w, (g i).inner x v w = B i x v w)
    (hconv : ∀ i K, Qo K → K ⊆ U i → TendstoUniformlyOn
      (fun k => (h k).c7 (aeT U hU (f k ∘ O.include i)))
      (B i) atTop K) :
    letI := atE U hU O
    letI := aQU U hU O hO
    ∀ K : Set (Quotient O.setoid), Qo K → ∀ᶠ k in atTop,
      ∀ x ∈ K, ∀ v : Qb (𝓡 3) x,
        (h k).inner (f k x) (mfderiv (𝓡 3) (𝓡 3) (f k) x v)
          (mfderiv (𝓡 3) (𝓡 3) (f k) x v) ≤
            4 * (bof U hU O hO g hg).inner x v v := by
  let := atE U hU O
  let := aQU U hU O hO
  have yJ := pGj U hU O hO hE hmono hcover f hf
    (fun k _ => h k) (fun i _ => g i) (fun _ => hg)
    (J := {0}) (fun i p => B i p.2)
    (fun i => (hB i).comp continuous_snd.continuousOn (fun _ hp => hp.2))
    (fun i _ _ x => hcoeff i x) (by
      intro i K hK hKU
      have hsub : Prod.snd '' K ⊆ U i := by
        rintro _ ⟨p, hp, rfl⟩
        exact (hKU hp).2
      exact ((hconv i (Prod.snd '' K) (hK.image continuous_snd) hsub).comp Prod.snd).mono
        (subset_preimage_image Prod.snd K))
  intro K hK
  filter_upwards [yJ K {0} hK isCompact_singleton Subset.rfl 1 zero_lt_one] with k hk
  intro x hx v
  exact xrV (bof U hU O hO g hg) (h k)
    (f k) x (hk 0 (mem_singleton 0) x hx) v
end PoincareMT.je
end
section
open Bornology Bundle Manifold
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
private abbrev cKp := Qa ℝ (Fin 3)
private noncomputable def iBU
    {A : l5.{u}} (C : aAY A)
    (g : RiemannianMetric 3 A.carrier) (x : C.carrier.carrier) :
    Qb (𝓡 3) x →L[ℝ] Qb (𝓡 3) x →L[ℝ] ℝ :=
  ((mfderiv (𝓡 3) (𝓡 3) C.inclusion x).precomp ℝ).comp
    ((g.inner (C.inclusion x)).comp (mfderiv (𝓡 3) (𝓡 3) C.inclusion x))
private theorem ytO
    {A : l5.{u}} (C : aAY A)
    (x : C.carrier.carrier) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) C.inclusion x) := by
  have hinv : Qv (𝓡 3) (𝓡 3) C.inverse (C.inclusion x) :=
    ((C.yF (C.inclusion x) ⟨x, rfl⟩).contMDiffAt
      (C.bSV.isOpen_range.mem_nhds ⟨x, rfl⟩)).mdifferentiableAt
      (by simp)
  have hcomp := mfderiv_comp x hinv
    (C.aBh.mdifferentiable (by simp) x)
  have heq : C.inverse ∘ C.inclusion = id := funext C.tA
  rw [heq, mfderiv_id] at hcomp
  intro v w hvw
  have h := congrArg (fun L => L v) hcomp
  have h' := congrArg (fun L => L w) hcomp
  change v = mfderiv (𝓡 3) (𝓡 3) C.inverse (C.inclusion x)
    (mfderiv (𝓡 3) (𝓡 3) C.inclusion x v) at h
  change w = mfderiv (𝓡 3) (𝓡 3) C.inverse (C.inclusion x)
    (mfderiv (𝓡 3) (𝓡 3) C.inclusion x w) at h'
  rw [hvw] at h
  exact h.trans h'.symm
private theorem ytP
    {A : l5.{u}} (C : aAY A)
    (g : RiemannianMetric 3 A.carrier) :
    Qk (𝓡 3)
      ((𝓡 3).prod 𝓘(ℝ, cKp →L[ℝ] cKp →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (cKp →L[ℝ] cKp →L[ℝ] ℝ)
        x (iBU C g x)) := by
  intro x₀
  rw [contMDiffAt_section]
  let d := inTangentCoordinates (𝓡 3) (𝓡 3) id C.inclusion
    (mfderiv (𝓡 3) (𝓡 3) C.inclusion) x₀
  let b := fun x : C.carrier.carrier =>
    ContinuousLinearMap.inCoordinates cKp (Qb (𝓡 3))
      (cKp →L[ℝ] ℝ)
      (fun y : A.carrier => Qb (𝓡 3) y →L[ℝ] ℝ)
      (C.inclusion x₀) (C.inclusion x) (C.inclusion x₀) (C.inclusion x)
      (g.inner (C.inclusion x))
  have hd : Qf (𝓡 3) 𝓘(ℝ, cKp →L[ℝ] cKp) ∞ d x₀ :=
    C.aBh.contMDiffAt.mfderiv_const (by simp)
  have hb : Qf (𝓡 3)
      𝓘(ℝ, cKp →L[ℝ] cKp →L[ℝ] ℝ) ∞ b x₀ := by
    have hg := (contMDiffAt_hom_bundle _).mp (g.contMDiff (C.inclusion x₀))
    exact hg.2.comp x₀ C.aBh.contMDiffAt
  apply ((hd.clm_precomp (F₃ := ℝ)).clm_comp (hb.clm_comp hd)).congr_of_eventuallyEq
  have hsource := (trivializationAt cKp
    (Qb (𝓡 3) : C.carrier.carrier → Type _) x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt cKp (Qb (𝓡 3)) x₀)
  have htarget := C.aBh.continuous.continuousAt.preimage_mem_nhds
    ((trivializationAt cKp
      (Qb (𝓡 3) : A.carrier → Type _) (C.inclusion x₀)).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt cKp (Qb (𝓡 3))
          (C.inclusion x₀)))
  filter_upwards [hsource, htarget] with x hx hy
  change C.inclusion x ∈ (trivializationAt cKp
    (Qb (𝓡 3) : A.carrier → Type _) (C.inclusion x₀)).baseSet at hy
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  simp only [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ hx hx (Set.mem_univ x)]
  simp only [iBU, ContinuousLinearMap.comp_apply]
  change (trivializationAt ℝ (Bundle.Trivial C.carrier.carrier ℝ) x₀).linearMapAt ℝ x
      (g.inner (C.inclusion x)
        (mfderiv (𝓡 3) (𝓡 3) C.inclusion x
          ((trivializationAt cKp (Qb (𝓡 3)) x₀).symm x v))
        (mfderiv (𝓡 3) (𝓡 3) C.inclusion x
          ((trivializationAt cKp (Qb (𝓡 3)) x₀).symm x w))) =
    b x (d x v) (d x w)
  dsimp [b]
  rw [inCoordinates_apply_eq₂ hy hy (Set.mem_univ (C.inclusion x))]
  simp only [d, inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply]
  simp only [Bundle.Trivial.eq_trivialization,
    Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_apply, Function.id_def]
  simp only [← Trivialization.symmL_apply (R := ℝ) _ hy,
    Trivialization.symmL_continuousLinearMapAt (R := ℝ) _ hy,
    Trivialization.symmL_apply (R := ℝ) _ hx]
theorem ljS
    {A : l5.{u}} (C : aAY A)
    (g : RiemannianMetric 3 A.carrier) :
    Nonempty {gC : RiemannianMetric 3 C.carrier.carrier //
      ∀ x v w, g.inner (C.inclusion x)
        (mfderiv (𝓡 3) (𝓡 3) C.inclusion x v)
        (mfderiv (𝓡 3) (𝓡 3) C.inclusion x w) = gC.inner x v w} := by
  have hpos (x : C.carrier.carrier) (v : Qb (𝓡 3) x) (hv : v ≠ 0) :
      0 < iBU C g x v v := by
    apply g.pos
    intro hz
    exact hv (ytO C x (by simpa using hz))
  refine ⟨⟨{
    inner := iBU C g
    symm := fun x v w => g.symm (C.inclusion x) _ _
    pos := hpos
    isVonNBounded := fun x => oVS
      (F := cKp) (iBU C g x) (hpos x)
    contMDiff := ytP C g
  }, fun _ _ _ => rfl⟩⟩
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.au6
variable {g₀ : k5} {K : agd}
  {P : aEX} {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
  (E : amG g₀ K P slice metric T)
def eWr (i : Fin E.w6) (a b : ℝ) :
    Set (slice E.kQ).carrier :=
  E.aaA.inverse '' (E.vP i).b9.region a b
def eWp (i : Fin E.w6) : Set (slice E.kQ).carrier :=
  E.aaA.inverse '' (E.vP i).b9.lK
def eWs (i : Fin E.w6) : Set (slice E.kQ).carrier :=
  E.aaA.inverse '' (E.vP i).b9.carrier
theorem iBW (V : Set E.terminal.carrier) :
    E.aaA.inverse '' V =
      E.aBF ∩ E.aaA.map ⁻¹' V := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨E.aaA.axZ.subset ⟨y, mem_univ _, rfl⟩, ?_⟩
    simpa only [mem_preimage, E.aaA.z7 (mem_univ y)] using hy
  · rintro ⟨hx, hV⟩
    exact ⟨E.aaA.map x, hV, E.aaA.tA hx⟩
theorem yuO (i : Fin E.w6) (a b : ℝ) :
    IsOpen (eWr E i a b) := by
  rw [eWr, iBW]
  exact E.aaA.agA.continuousOn.isOpen_inter_preimage
    E.aBF_open (adY.bXK _ a b)
theorem yuP (i : Fin E.w6) :
    IsOpen (eWs E i) := by
  rw [eWs, iBW]
  exact E.aaA.agA.continuousOn.isOpen_inter_preimage
    E.aBF_open (E.vP i).b9.rO
theorem iBr (i : Fin E.w6) {a b : ℝ}
    (ha : -(E.vP i).b9.epsilon⁻¹ ≤ a)
    (hb : b ≤ (E.vP i).b9.epsilon⁻¹) :
    (E.vP i).b9.region a b =
      (E.vP i).b9.cO '' (univ ×ˢ Ioo a b) := by
  ext x
  constructor
  · intro hx
    exact ⟨(E.vP i).b9.dD x,
      ⟨mem_univ _, hx.2⟩, adY.bk7 _ hx.1⟩
  · rintro ⟨z, hz, rfl⟩
    have hdom : z ∈ univ ×ˢ
        Ioo (-(E.vP i).b9.epsilon⁻¹) (E.vP i).b9.epsilon⁻¹ :=
      ⟨hz.1, lt_of_le_of_lt ha hz.2.1, lt_of_lt_of_le hz.2.2 hb⟩
    refine ⟨adY.b6y _ z hdom, ?_⟩
    simpa only [adY.bPV _ z hdom, mem_Ioo] using hz.2
theorem p2l (i : Fin E.w6) {a b : ℝ}
    (ha : -(E.vP i).b9.epsilon⁻¹ ≤ a) (hab : a < b)
    (hb : b ≤ (E.vP i).b9.epsilon⁻¹) :
    IsConnected (eWr E i a b) := by
  have : ConnectedSpace aZ := Subtype.connectedSpace
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp))
      (0 : Qa ℝ (Fin 3)) zero_le_one)
  have hdom : (univ ×ˢ Ioo a b : Set (aZ × ℝ)) ⊆
      univ ×ˢ Ioo (-(E.vP i).b9.epsilon⁻¹) (E.vP i).b9.epsilon⁻¹ := by
    intro z hz
    exact ⟨hz.1, lt_of_le_of_lt ha hz.2.1, lt_of_lt_of_le hz.2.2 hb⟩
  have ach : IsConnected ((E.vP i).b9.region a b) := by
    rw [iBr E i ha hb]
    exact (isConnected_univ.prod (isConnected_Ioo hab)).image _
      ((E.vP i).b9.acz.continuousOn.mono hdom)
  exact ach.image _
    (E.aaA.yF.continuousOn.mono (subset_univ _))
theorem yuQ (i : Fin E.w6) :
    eWs E i = eWr E i
      (-(E.vP i).b9.epsilon⁻¹) (E.vP i).b9.epsilon⁻¹ := by
  apply congrArg (fun V => E.aaA.inverse '' V)
  ext x
  exact ⟨fun hx => ⟨hx, ((E.vP i).b9.aa3 x hx).2⟩,
    fun hx => hx.1⟩
theorem yuR (i : Fin E.w6) :
    IsConnected (eWs E i) := by
  rw [yuQ]
  apply p2l E i le_rfl _ le_rfl
  have hpos := inv_pos.mpr (E.vP i).b9.epsilon_pos
  linarith
theorem p14 (i : Fin E.w6) (a b : ℝ) :
    eWr E i a b ⊆ eWs E i :=
  image_mono (adY.jOe _ a b)
theorem p2m (i : Fin E.w6) :
    eWp E i ⊆ eWs E i :=
  image_mono (E.vP i).b9.abQ
theorem yuS (i : Fin E.w6) :
    Qo (eWp E i) := by
  rw [eWp, (E.vP i).b9.amF]
  simpa only [fo9, Icc_self] using
    mbp E i (inv_pos.mpr (E.vP i).b9.epsilon_pos)
theorem yuT (i : Fin E.w6) {a b : ℝ}
    (ha : -(E.vP i).b9.epsilon⁻¹ ≤ a) (hab : a < b)
    (hb : b ≤ (E.vP i).b9.epsilon⁻¹) (ha0 : a ≤ 0) (hb0 : 0 ≤ b) :
    eWp E i ⊆ closure (eWr E i a b) := by
  rintro x ⟨y, hy, rfl⟩
  have a3k : y ∈ closure ((E.vP i).b9.region a b) := by
    rw [(E.vP i).b9.amF] at hy
    rcases hy with ⟨z, hz, rfl⟩
    have hz0 : z.2 = 0 := hz.2
    have hpos : 0 < (E.vP i).b9.epsilon⁻¹ :=
      inv_pos.mpr (E.vP i).b9.epsilon_pos
    have hdom : z ∈ univ ×ˢ
        Ioo (-(E.vP i).b9.epsilon⁻¹) (E.vP i).b9.epsilon⁻¹ := by
      refine ⟨hz.1, ?_⟩
      rw [hz0]
      exact ⟨neg_lt_zero.mpr hpos, hpos⟩
    rw [iBr E i ha hb]
    apply (adY.cSZ _ hdom).continuousAt.continuousWithinAt.mem_closure_image
    rw [closure_prod_eq, closure_univ, closure_Ioo hab.ne]
    exact ⟨mem_univ _, hz0.symm ▸ ⟨ha0, hb0⟩⟩
  exact map_mem_closure (continuousOn_univ.mp E.aaA.yF.continuousOn)
    a3k (mapsTo_image _ _)
theorem yuU (i : Fin E.w6) :
    eWs E i \ eWp E i =
      eWr E i (-(E.vP i).b9.epsilon⁻¹) 0 ∪
      eWr E i 0 (E.vP i).b9.epsilon⁻¹ := by
  have hinj : Function.Injective E.aaA.inverse := by
    intro x y hxy
    have h := congrArg E.aaA.map hxy
    simpa only [E.aaA.z7 (mem_univ x),
      E.aaA.z7 (mem_univ y)] using h
  have hsplit : (E.vP i).b9.carrier \ (E.vP i).b9.lK =
      (E.vP i).b9.region (-(E.vP i).b9.epsilon⁻¹) 0 ∪
      (E.vP i).b9.region 0 (E.vP i).b9.epsilon⁻¹ := by
    ext x
    constructor
    · rintro ⟨hx, hs⟩
      have hne : ((E.vP i).b9.dD x).2 ≠ 0 := by
        intro hzero
        exact hs ((adY.b2a _).mpr ⟨hx, hzero⟩)
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · exact Or.inl ⟨hx, ((E.vP i).b9.aa3 x hx).2.1, hneg⟩
      · exact Or.inr ⟨hx, hpos, ((E.vP i).b9.aa3 x hx).2.2⟩
    · rintro (hx | hx)
      · refine ⟨hx.1, fun hs => ?_⟩
        have hzero := ((adY.b2a _).mp hs).2
        linarith [hx.2.2]
      · refine ⟨hx.1, fun hs => ?_⟩
        have hzero := ((adY.b2a _).mp hs).2
        linarith [hx.2.1]
  change E.aaA.inverse '' _ \ E.aaA.inverse '' _ = _
  rw [← image_sdiff hinj, hsplit, image_union]
  rfl
theorem yuV (i : Fin E.w6)
    (C : aAY (slice E.kQ))
    (nZ : (C.inclusion ⁻¹' eWp E i).Nonempty) :
    eWs E i ⊆ range C.inclusion := by
  obtain ⟨x, hx⟩ := nZ
  have lCW := p2m E i hx
  have hsub := (yuR E i).subset_connectedComponent lCW
  have hxC : C.inclusion x ∈ connectedComponent (C.inclusion C.basepoint) := by
    rw [← C.cRh]
    exact mem_range_self x
  rw [C.cRh, connectedComponent_eq hxC]
  exact hsub
def cCM (i : Fin E.w6)
    (C : aAY (slice E.kQ)) (a b : ℝ) : Set C.carrier.carrier :=
  C.inclusion ⁻¹' eWr E i a b
def ch7 (i : Fin E.w6)
    (C : aAY (slice E.kQ)) : Set C.carrier.carrier :=
  C.inclusion ⁻¹' eWp E i
def eyt (i : Fin E.w6)
    (C : aAY (slice E.kQ)) : Set C.carrier.carrier :=
  C.inclusion ⁻¹' eWs E i
theorem p13 (i : Fin E.w6)
    (C : aAY (slice E.kQ)) (a b : ℝ) :
    IsOpen (cCM E i C a b) :=
  (yuO E i a b).preimage C.bSV.continuous
theorem p2o (i : Fin E.w6)
    (C : aAY (slice E.kQ))
    (nZ : (ch7 E i C).Nonempty) {a b : ℝ}
    (ha : -(E.vP i).b9.epsilon⁻¹ ≤ a) (hab : a < b)
    (hb : b ≤ (E.vP i).b9.epsilon⁻¹) :
    IsConnected (cCM E i C a b) :=
  (p2l E i ha hab hb).preimage_of_isOpenMap
    C.bSV.injective C.bSV.isOpenMap
    ((p14 E i a b).trans
      (yuV E i C nZ))
theorem p2p (i : Fin E.w6)
    (C : aAY (slice E.kQ)) {a b : ℝ}
    (ha : -(E.vP i).b9.epsilon⁻¹ ≤ a) (hab : a < b)
    (hb : b ≤ (E.vP i).b9.epsilon⁻¹) (ha0 : a ≤ 0) (hb0 : 0 ≤ b) :
    ch7 E i C ⊆ closure (cCM E i C a b) := by
  intro x hx
  exact C.bSV.isOpenMap.preimage_closure_subset_closure_preimage
    (yuT E i ha hab hb ha0 hb0 hx)
theorem jZl (i : Fin E.w6)
    (C : aAY (slice E.kQ))
    (nZ : (ch7 E i C).Nonempty) :
    IsClosed (ch7 E i C) ∧
    (ch7 E i C).Nonempty ∧
    IsOpen (eyt E i C) ∧
    ch7 E i C ⊆ eyt E i C ∧
    eyt E i C \ ch7 E i C =
      cCM E i C (-(E.vP i).b9.epsilon⁻¹) 0 ∪
      cCM E i C 0 (E.vP i).b9.epsilon⁻¹ ∧
    IsConnected (cCM E i C (-(E.vP i).b9.epsilon⁻¹) 0) ∧
    IsConnected (cCM E i C 0 (E.vP i).b9.epsilon⁻¹) ∧
    ch7 E i C ⊆
      closure (cCM E i C (-(E.vP i).b9.epsilon⁻¹) 0) ∧
    ch7 E i C ⊆
      closure (cCM E i C 0 (E.vP i).b9.epsilon⁻¹) := by
  have hpos : 0 < (E.vP i).b9.epsilon⁻¹ :=
    inv_pos.mpr (E.vP i).b9.epsilon_pos
  have hneg : -(E.vP i).b9.epsilon⁻¹ < 0 := neg_lt_zero.mpr hpos
  refine ⟨(yuS E i).isClosed.preimage
    C.bSV.continuous, nZ,
    (yuP E i).preimage C.bSV.continuous,
    preimage_mono (p2m E i), ?_,
    p2o E i C nZ le_rfl hneg hpos.le,
    p2o E i C nZ hneg.le hpos le_rfl,
    p2p E i C le_rfl hneg hpos.le hneg.le le_rfl,
    p2p E i C hneg.le hpos le_rfl le_rfl hpos.le⟩
  simpa only [eyt, ch7, cCM,
    preimage_sdiff, preimage_union] using
    congrArg (fun V => C.inclusion ⁻¹' V) (yuU E i)
end PoincareMT.au6
end
section
open scoped Topology unitInterval
universe u v
namespace PoincareMT.au6.Topology
noncomputable section
variable {X : Type u} {Y : Type v} [Qc X] [Qc Y]
theorem oMV (n : ℕ) (f : C(X, Y)) (x : X) :
    aBg (n := n + 1) f (show f x = f x from rfl) =
      Poincare.Topology.daY n f x := rfl
theorem ywJ [Qt Y]
    {x : X} {y : Y} {n : ℕ} (f g : C(X, Y)) (hf : f x = y) (hg : g x = y)
    (hfg : f.Homotopic g) (a : HomotopyGroup.Pi n X x) :
    aBg f hf a = aBg g hg a := by
  obtain ⟨H⟩ := hfg
  induction a using Quotient.inductionOn with | h a =>
    let p : Path y y :=
      { toFun := fun t => H (t, x)
        continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
        source' := (H.apply_zero x).trans hf
        target' := (H.apply_one x).trans hg }
    apply Quotient.sound
    apply Topology.p2t
      (fNk f hf a) (fNk g hg a)
      (H.compContinuousMap a.val) p
    intro t z
    exact congrArg (fun w => H (t, w)) (a.property z.val z.property)
theorem oNe
    [Qt X] [Qt Y]
    {x : X} {y : Y} (n : ℕ) (f : C(X, Y)) (hf : f x = y)
    (he : ∃ e : ContinuousMap.HomotopyEquiv X Y, e.toFun = f) :
    Function.Bijective (aBg (n := n + 1) f hf) := by
  obtain ⟨e, rfl⟩ := he
  subst y
  rw [oMV]
  exact Topology.yvh n e x
theorem ywK
    [Qt X] [Qt Y]
    {x : X} {y : Y} (f : C(X, Y)) (hf : f x = y)
    (he : ∃ e : ContinuousMap.HomotopyEquiv X Y, e.toFun = f) :
    Function.Bijective (aBg (n := 3) f hf) :=
  oNe 2 f hf he
end
end PoincareMT.au6.Topology
end
section
noncomputable section
open Set Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aG8
variable {G : uO.{u}} {F : kW.{u}}
  {C : l5.{u}} {origin scale : ℝ} {J : Set ℝ} {U : Set C.carrier}
  (h : aG8 G F)
theorem iAp
    (e : abI G C origin scale J U) (hJ : J.OrdConnected)
    (htime : ∀ s ∈ J, origin + s / scale ∈ G.interval)
    (a b : ℝ) (hab : a < b) (b5V : Icc a b ⊆ F.vO)
    (hfree : Disjoint F.lG (Ioc a b))
    (s : ℝ) (hs : s ∈ J) (t : ℝ) (ht : t ∈ J)
    (hs' : origin + s / scale ∈ Icc a b) (ht' : origin + t / scale ∈ Icc a b)
    (x : C.carrier) (hx : x ∈ U) :
    (F.am3 a b hab b5V hfree).transport
      ⟨origin + s / scale, hs'⟩ ⟨origin + t / scale, ht'⟩
      (h.forward (origin + s / scale) (htime s hs) (e.forward s hs x)) =
        h.forward (origin + t / scale) (htime t ht) (e.forward t ht x) := by
  let A := F.am3 a b hab b5V hfree
  let K := J ∩ (fun r => origin + r / scale) ⁻¹' Icc a b
  let f : K → (F.slice a).carrier := fun q =>
    (A.identify ⟨origin + q.val / scale, q.property.2⟩).symm
      (h.forward (origin + q.val / scale) (htime q.val q.property.1)
        (e.forward q.val q.property.1 x))
  have hK : K.OrdConnected :=
    hJ.inter (ordConnected_Icc.preimage_mono
      (fun r v hrv => add_le_add le_rfl (div_le_div_of_nonneg_right hrv e.iO.le)))
  have hf : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro q
    obtain ⟨c, y, d, hd, hlocal⟩ := e.aAZ q.val q.property.1 x hx
    obtain ⟨hqc, hqeq⟩ := hlocal q.val q.property.1 (by simpa using hd)
    have hball : Subtype.val ⁻¹' Metric.ball q.val d ∈ nhds q :=
      (Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds
        (Metric.mem_ball_self hd)
    apply Filter.mem_of_superset hball
    intro r hr
    obtain ⟨hrc, hreq⟩ := hlocal r.val r.property.1 (by
      simpa only [mem_preimage, Metric.mem_ball, Real.dist_eq] using hr)
    have aeF : A.transport
        ⟨origin + q.val / scale, q.property.2⟩ ⟨origin + r.val / scale, r.property.2⟩
        (h.forward (origin + q.val / scale) (htime q.val q.property.1)
          (e.forward q.val q.property.1 x)) =
        h.forward (origin + r.val / scale) (htime r.val r.property.1)
          (e.forward r.val r.property.1 x) := by
      rw [hqeq, hreq]
      exact h.aNd c a b hab b5V hfree
        (origin + q.val / scale) (origin + r.val / scale)
        q.property.2 r.property.2 hqc hrc y
    have aae := congrArg
      ((A.identify ⟨origin + r.val / scale, r.property.2⟩).symm) aeF
    change f r = f q
    simpa only [f, az4.transport, Diffeomorph.symm_apply_apply] using aae.symm
  let : PreconnectedSpace K := Subtype.preconnectedSpace hK.isPreconnected
  have heq := hf.apply_eq_of_preconnectedSpace (⟨s, hs, hs'⟩ : K) (⟨t, ht, ht'⟩ : K)
  change A.identify ⟨origin + t / scale, ht'⟩ (f ⟨s, hs, hs'⟩) = _
  rw [heq]
  exact (A.identify ⟨origin + t / scale, ht'⟩).apply_symm_apply _
end PoincareMT.aG8
end
end
section
open Set Filter Bundle
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
namespace alE.bnc.Gluing
variable {S : l5.{u}}
theorem yaZ
    (g : RiemannianMetric 3 S.carrier) (x0 : S.carrier) (a b : Fin 3)
    {z : Qa ℝ (Fin 3)}
    (hz : z ∈ (chartAt (Qa ℝ (Fin 3)) x0).target) :
    let V := Qa ℝ (Fin 3)
    let c := chartAt V x0
    let e := trivializationAt V (Qb (𝓡 3)) x0
    let E := e.localFrame (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    bmZ g x0 a b z =
      g.inner (c.symm z) (E a (c.symm z)) (E b (c.symm z)) := by
  let V := Qa ℝ (Fin 3)
  let c := chartAt V x0
  let e := trivializationAt V (Qb (𝓡 3)) x0
  let cb := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let E := e.localFrame cb
  let y := c.symm z
  have hy : y ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using c.map_target hz
  have he : e.symmL ℝ y = mfderiv (𝓡 3) (𝓡 3) c.symm z := by
    have hh := TangentBundle.symmL_trivializationAt (I := 𝓡 3) (x₀ := x0)
      (c.map_target hz)
    simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_def, id_eq, Set.range_id,
      mfderivWithin_univ] at hh
    change e.symmL ℝ y = mfderiv (𝓡 3) (𝓡 3) c.symm (c y) at hh
    rwa [c.right_inv hz] at hh
  have hframe (i : Fin 3) :
      E i y = e.symmL ℝ y (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
    calc
      E i y = e.basisAt cb hy i := e.localFrame_apply_of_mem_baseSet cb hy
      _ = e.symm y (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
        simp only [Trivialization.basisAt, Module.Basis.map_apply, cb,
          OrthonormalBasis.coe_toBasis, Trivialization.linearEquivAt_symm_apply]
      _ = e.symmL ℝ y (EuclideanSpace.basisFun (Fin 3) ℝ i) :=
        (e.symmL_apply hy _).symm
  change g.inner y
      (mfderiv (𝓡 3) (𝓡 3) c.symm z
        (EuclideanSpace.basisFun (Fin 3) ℝ a))
      (mfderiv (𝓡 3) (𝓡 3) c.symm z
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) = g.inner y (E a y) (E b y)
  rw [hframe a, hframe b, he]
  rfl
theorem pVD
    (g : RiemannianMetric 3 S.carrier) (x0 : S.carrier) (k : ℕ) (a b : Fin 3)
    {z : Qa ℝ (Fin 3)}
    (hz : z ∈ (chartAt (Qa ℝ (Fin 3)) x0).target) :
    let V := Qa ℝ (Fin 3)
    let c := chartAt V x0
    let e := trivializationAt V (Qb (𝓡 3)) x0
    let E := e.localFrame (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    iteratedFDeriv ℝ k (bmZ g x0 a b) z =
      iteratedFDeriv ℝ k
        (fun w => g.inner (c.symm w) (E a (c.symm w)) (E b (c.symm w))) z := by
  let V := Qa ℝ (Fin 3)
  let c := chartAt V x0
  let e := trivializationAt V (Qb (𝓡 3)) x0
  let E := e.localFrame (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have iJ : bmZ g x0 a b =ᶠ[𝓝 z]
      (fun w => g.inner (c.symm w) (E a (c.symm w)) (E b (c.symm w))) := by
    filter_upwards [c.open_target.mem_nhds hz] with w hw
    exact yaZ g x0 a b hw
  exact (iJ.iteratedFDeriv ℝ k).self_of_nhds
end alE.bnc.Gluing
theorem a6T.yaW
    {S : l5.{u}} {T δ : ℝ}
    {F : bY 3 S.carrier (Ico 0 T)}
    {G : bY 3 S.carrier (Ico T (T + δ))}
    (h : a6T S S F.metric (G.metric T) id univ T)
    (hT : 0 < T) (hδ : 0 < δ) :
    ∃ H : bY 3 S.carrier (Ico 0 (T + δ)),
      EqOn F.metric H.metric (Ico 0 T) ∧ EqOn G.metric H.metric (Ico T (T + δ)) := by
  apply bY.Local.o3h hT hδ F G
  intro x0
  dsimp only
  intro k K hK hKt a b
  have hKe : K ⊆ (extChartAt (𝓡 3) x0).target := by
    simpa only [extChartAt_target, modelWithCornersSelf_coe_symm,
      modelWithCornersSelf_coe, preimage_id, range_id, inter_univ] using hKt
  have hlim := h.tendstoUniformlyOn x0 (mem_univ _) K hK hKe (subset_univ _) k a b
  change TendstoUniformlyOn
    (fun t => iteratedFDeriv ℝ k (bmZ (F.metric t) x0 a b))
    (iteratedFDeriv ℝ k (bmZ (G.metric T) x0 a b)) (𝓝[<] T) K at hlim
  exact (hlim.congr (Eventually.of_forall (fun t z hz =>
    alE.bnc.Gluing.pVD
      (F.metric t) x0 k a b (hKt hz)))).congr_right (fun z hz =>
    alE.bnc.Gluing.pVD
      (G.metric T) x0 k a b (hKt hz))
end PoincareMT
end
section
open Set
universe u
namespace PoincareMT.fk1
theorem yab
    {F : kW.{u}} {T : ℝ} {I : aGo F T}
    (C : fk1 I) {B : ℝ} (hB : T < B) :
    ∃ U : ℝ, T < U ∧ U ≤ B ∧
      Ico 0 U ⊆ C.extension.extended.vO ∧
      Disjoint C.extension.extended.lG (Ioo T U) ∧
      (U < B → C.extension.extended.vO = Ico 0 U) ∧
      (C.extension.extended.vO = Ico 0 U →
        ∃ next : aRq C.extension.extended U,
          next.start = T) := by
  have hT : 0 ≤ T := I.a6V.le
  have am1 : 0 < B := I.a6V.trans hB
  have free (U : ℝ) (hU : Ico 0 U ⊆ C.extension.extended.vO) :
      Disjoint C.extension.extended.lG (Ioo T U) := by
    apply Set.disjoint_left.mpr
    intro t hs ht
    exact C.dVf t (hU ⟨hT.trans ht.1.le, ht.2⟩) ht.1 hs
  by_cases h : C.b6G < ENNReal.ofReal B
  · have hfinite : C.b6G ≠ ⊤ := ne_top_of_lt h
    have hTU : T < C.b6G.toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal hT hfinite).mp C.jNo
    have hUB : C.b6G.toReal < B := ENNReal.toReal_lt_of_lt_ofReal h
    have hdomain : C.extension.extended.vO = Ico 0 C.b6G.toReal := by
      rw [C.azJ]
      ext t
      constructor
      · rintro ⟨ht, he⟩
        exact ⟨ht, (ENNReal.ofReal_lt_iff_lt_toReal ht hfinite).mp he⟩
      · rintro ⟨ht, he⟩
        exact ⟨ht, (ENNReal.ofReal_lt_iff_lt_toReal ht hfinite).mpr he⟩
    have hsubset : Ico 0 C.b6G.toReal ⊆ C.extension.extended.vO :=
      hdomain.symm.subset
    exact ⟨C.b6G.toReal, hTU, hUB.le, hsubset, free _ hsubset,
      fun _ => hdomain, fun _ => C.fUi hfinite⟩
  · have j6 : ENNReal.ofReal B ≤ C.b6G := le_of_not_gt h
    have hsubset : Ico 0 B ⊆ C.extension.extended.vO := by
      intro t ht
      rw [C.azJ]
      exact ⟨ht.1, ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1).mpr ht.2).trans_le j6⟩
    refine ⟨B, hB, le_rfl, hsubset, free B hsubset, fun hlt => (lt_irrefl B hlt).elim, ?_⟩
    intro hdomain
    have dEL : B ∉ C.extension.extended.vO := by
      rw [hdomain]
      exact fun ht => (lt_irrefl B ht.2)
    have yad : C.b6G ≤ ENNReal.ofReal B := by
      by_contra hnot
      apply dEL
      rw [C.azJ]
      exact ⟨am1.le, lt_of_not_ge hnot⟩
    have heq : C.b6G = ENNReal.ofReal B := le_antisymm yad j6
    have hfinite : C.b6G ≠ ⊤ := by rw [heq]; exact ENNReal.ofReal_ne_top
    have hreal : C.b6G.toReal = B := by rw [heq, ENNReal.toReal_ofReal am1.le]
    rw [← hreal]
    exact C.fUi hfinite
end PoincareMT.fk1
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.alE.ajG
variable (F : kW.{u}) (T : ℝ) (C : l5.{u})
  {B : ℝ≥0∞} (R : bY 3 C.carrier {t : ℝ | T ≤ t ∧ ENNReal.ofReal t < B})
theorem pVO (hF : F.vO = Set.Ico 0 T)
    (a b c d : ℝ) (hab : a < b)
    (hJ : Set.Icc a b ⊆ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < B})
    (hfree : Disjoint (bUf F T) (Set.Ioc a b)) (hcd : c < d)
    (hK : Set.Icc c d ⊆ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < B})
    (aGM : Disjoint (bUf F T) (Set.Ioc c d))
    (s t : ℝ) (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (hs' : s ∈ Set.Icc c d) (ht' : t ∈ Set.Icc c d)
    (x : (slice F T C R s).carrier) :
    (bAT F T C R hF hab hJ hfree).transport ⟨s, hs⟩ ⟨t, ht⟩ x =
      (bAT F T C R hF hcd hK aGM).transport ⟨s, hs'⟩ ⟨t, ht'⟩ x := by
  rcases foy F T hfree with hb | ha
  · rcases foy F T aGM with hd | hc
    · have hold : Set.Icc a b ⊆ F.vO := by
        intro q hq
        rw [hF]
        exact ⟨(hJ hq).1, hq.2.trans_lt hb⟩
      have hold' : Set.Icc c d ⊆ F.vO := by
        intro q hq
        rw [hF]
        exact ⟨(hK hq).1, hq.2.trans_lt hd⟩
      have c3h := hfree.mono_left (Set.subset_insert T F.lG)
      have pVP := aGM.mono_left (Set.subset_insert T F.lG)
      obtain ⟨y, rfl⟩ := (bel F T C R s (hs.2.trans_lt hb)).surjective x
      exact (fZN F T C R hF hab hJ hfree hb hold c3h
        ⟨s, hs⟩ ⟨t, ht⟩ y).trans
        ((congrArg (bel F T C R t (ht.2.trans_lt hb))
          (F.clT a b c d hab hold c3h hcd hold' pVP
            s t hs ht hs' ht' y)).trans
          (fZN F T C R hF hcd hK aGM hd hold' pVP
            ⟨s, hs'⟩ ⟨t, ht'⟩ y).symm)
    · exact False.elim ((not_lt_of_ge (hc.trans hs'.1)) (hs.2.trans_lt hb))
  · rcases foy F T aGM with hd | hc
    · exact False.elim ((not_lt_of_ge (ha.trans hs.1)) (hs'.2.trans_lt hd))
    · obtain ⟨y, rfl⟩ := (dFD F T C R s (ha.trans hs.1)).surjective x
      exact (l7h F T C R hF hab hJ hfree ha
        ⟨s, hs⟩ ⟨t, ht⟩ y).trans
        (l7h F T C R hF hcd hK aGM hc
          ⟨s, hs'⟩ ⟨t, ht'⟩ y).symm
end PoincareMT.alE.ajG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.arM
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qm M] [Qq M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ} {H : zX G T M}
  (Q : arM H)
theorem pX9 (x : (Q.extension.extended.slice T).carrier) :
    Q.bek x ∈ H.reference.anV :=
  Q.eVz ▸ mem_range_self x
variable [Nonempty (Q.extension.extended.slice T).carrier]
def dFH : M → (Q.extension.extended.slice T).carrier :=
  Function.invFun Q.bek
@[simp] theorem jYi (x : (Q.extension.extended.slice T).carrier) :
    Q.dFH (Q.bek x) = x :=
  Function.leftInverse_invFun Q.gIP.injective x
theorem l8Q {x : M} (hx : x ∈ H.reference.anV) :
    Q.bek (Q.dFH x) = x := by
  apply Function.invFun_eq
  have : x ∈ range Q.bek := Q.eVz.symm ▸ hx
  exact this
theorem l8P :
    Qh (𝓡 3) (𝓡 3) ∞ Q.dFH H.reference.anV := by
  intro x hx
  obtain ⟨y, rfl⟩ := Q.eVz.symm ▸ hx
  exact (Poincare.cxZ (Q.iyp y)
    (Q.l2C y)
    (Eventually.of_forall Q.jYi)).contMDiffWithinAt
end PoincareMT.arM
end
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aGO
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qm M] [Qq M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ} {H : zX G T M}
  {L : bjx H} {N : btY H}
  {F : kW.{u}} {I : aGo F T}
  (B : aGO H L N I)
include B
theorem pXh :
    I.bjz.Nonempty ↔ ∃ z, N.limit.arD z ≤ I.rho⁻¹ ^ 2 := by
  rw [B.pU8]
  constructor
  · rintro ⟨_, _, z, _, hz⟩
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨N.limit.bek z,
      N.limit.eVz ▸ mem_range_self z, z, rfl, hz⟩
theorem pVY (hempty : I.bjz = ∅)
    (z : (N.limit.extension.extended.slice T).carrier) :
    I.rho⁻¹ ^ 2 < N.limit.arD z := by
  apply lt_of_not_ge
  intro hz
  have hne := B.pXh.mpr ⟨z, hz⟩
  simp only [hempty, Set.not_nonempty_empty] at hne
end PoincareMT.aGO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.a11
theorem yfa {s t : bln.{u}} (h : s = t) {J : Set ℝ}
    (X : bY 3 s.1.carrier J) (r : ℝ) (x : s.1.carrier)
    (v w : Qb (𝓡 3) x) :
    ((flow h X).metric r).inner (identify s t h x)
      (mfderiv (𝓡 3) (𝓡 3) (identify s t h) x v)
      (mfderiv (𝓡 3) (𝓡 3) (identify s t h) x w) =
        (X.metric r).inner x v w := by
  subst t
  simp only [flow, identify, Diffeomorph.coe_refl, id_eq, mfderiv_id,
    ContinuousLinearMap.id_apply]
end PoincareMT.a11
namespace PoincareMT.aTG
open a11
variable {P : aEX} {past future : ℝ → bln.{u}} {T : ℝ}
noncomputable def eWc
    (E : aTG P (fun t => (past t).1) (fun t => (past t).2) T)
    (axr : ∀ t ∈ Ico 0 T, past t = future t) :
    aTG P (fun t => (future t).1) (fun t => (future t).2) T := by
  have hm := axr E.kQ ⟨E.ayz, E.ag9⟩
  refine {
    kQ := E.kQ
    ayz := E.ayz
    ag9 := E.ag9
    dTK := by rw [← hm]; exact E.dTK
    aiO := flow hm E.aiO
    abr := fun t => diffeomorph hm
      (axr t.1 ⟨E.ayz.trans t.2.1, t.2.2⟩) (E.abr t)
    clU := by
      intro x
      obtain ⟨y, rfl⟩ := (identify (past E.kQ) (future E.kQ) hm).surjective x
      exact (cJw hm hm
        (E.abr ⟨E.kQ, le_rfl, E.ag9⟩) y).trans
          (congrArg (identify (past E.kQ) (future E.kQ) hm) (E.clU y))
    bhk := fun t => eTl
      hm (axr t.1 ⟨E.ayz.trans t.2.1, t.2.2⟩)
      E.aiO t.1 (E.abr t) (E.bhk t)
    bJi := E.bJi
    dcG := ?_
    aRp := E.aRp
    bF7 := E.bF7
    cm8 := ?_
    b14 := ?_ }
  all_goals
    try dsimp only [flow, diffeomorph] at *
    generalize hval : future E.kQ = m at *
    clear hval
    subst m
  · apply E.dcG.congr'
    have hzero : 0 < T := E.ayz.trans_lt E.ag9
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hzero)] with t ht ht0
    rw [axr t ⟨ht0.le, ht⟩]
  · exact E.cm8
  · exact E.b14
variable (E : aTG P (fun t => (past t).1) (fun t => (past t).2) T)
  (axr : ∀ t ∈ Ico 0 T, past t = future t)
@[simp] theorem aflB : (E.eWc axr).kQ = E.kQ := rfl
@[simp] theorem aflC :
    (E.eWc axr).aRp = E.aRp := rfl
@[simp] theorem aflD :
    (E.eWc axr).bJi = E.bJi := rfl
theorem yfb : HEq (E.eWc axr).aiO E.aiO :=
  lJS (axr E.kQ ⟨E.ayz, E.ag9⟩) E.aiO
theorem yev (r : ℝ) (x : (past E.kQ).1.carrier)
    (v w : Qb (𝓡 3) x) :
    let e := identify (past E.kQ) (future E.kQ)
      (axr E.kQ ⟨E.ayz, E.ag9⟩)
    ((E.eWc axr).aiO.metric r).inner (e x)
      (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w) =
        (E.aiO.metric r).inner x v w :=
  yfa (axr E.kQ ⟨E.ayz, E.ag9⟩) E.aiO r x v w
theorem yeC (t : Ico E.kQ T)
    (x : (past E.kQ).1.carrier) :
    (E.eWc axr).abr t
      (identify (past E.kQ) (future E.kQ)
        (axr E.kQ ⟨E.ayz, E.ag9⟩) x) =
      identify (past t.1) (future t.1)
        (axr t.1 ⟨E.ayz.trans t.2.1, t.2.2⟩) (E.abr t x) :=
  cJw (axr E.kQ ⟨E.ayz, E.ag9⟩)
    (axr t.1 ⟨E.ayz.trans t.2.1, t.2.2⟩) (E.abr t) x
theorem yfc : gEj E (E.eWc axr) where
  gEk := rfl
  lJX := congrArg Sigma.fst
    (axr E.kQ ⟨E.ayz, E.ag9⟩).symm
  lJY := E.yfb axr
theorem yep (h : cSL E) :
    cSL (E.eWc axr) :=
  (E.yfc axr).fkY rfl h
end PoincareMT.aTG
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aGO
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qm M] [Qq M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ} {H : zX G T M}
  {L : bjx H} {N : btY H}
  {F : kW.{u}} {I : aGo F T}
  (B : aGO H L N I)
theorem edl (t : Ico H.reference.kQ T)
    (x : (F.slice I.akS.start).carrier) :
    B.bhE x = B.aL3 t
      (I.akS.identify
        ⟨t.1, B.cvk.le.trans t.2.1, t.2.2⟩ x) := by
  obtain ⟨t, ht⟩ := t
  rw [B.l6Q]
  obtain heq | hlt := ht.1.eq_or_lt
  · subst t
    rfl
  have hJ : Icc H.reference.kQ t ⊆ F.vO := fun s hs =>
    I.akS.afN ⟨B.cvk.le.trans hs.1, hs.2.trans_lt ht.2⟩
  have hfree : Disjoint F.lG (Ioc H.reference.kQ t) := by
    apply I.akS.dD8.mono_right
    intro s hs
    exact ⟨B.cvk.trans hs.1, hs.2.trans_lt ht.2⟩
  have hc := B.pU7 H.reference.kQ t hlt hJ hfree
    H.reference.kQ t ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩
    ⟨le_rfl, H.reference.ag9⟩ ht
    (I.akS.identify
      ⟨H.reference.kQ, B.cvk.le, H.reference.ag9⟩ x)
  have hc' := I.akS.ea3 H.reference.kQ t hlt hJ hfree
    H.reference.kQ t ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩
    ⟨B.cvk.le, H.reference.ag9⟩
    ⟨B.cvk.le.trans ht.1, ht.2⟩ x
  rw [hc'] at hc
  exact hc.symm
theorem jXt (t : ℝ) (ht : t ∈ Ico H.reference.kQ T)
    (x : (F.slice I.akS.start).carrier) :
    H.reference.scalar t (B.bhE x) =
      (I.akS.flow.connection t).aF x := by
  rw [B.edl ⟨t, ht⟩]
  exact B.pU6 ⟨t, ht⟩ x
end PoincareMT.aGO
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aGO
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qm M] [Qq M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ} {H : zX G T M}
  {L : bjx H} {N : btY H}
  {F : kW.{u}} {I : aGo F T}
  (B : aGO H L N I)
include B in
theorem ybE (Q : arM H) :
    chd (Q.extension.extended.slice T) := by
  rintro ⟨f, hf⟩
  let t : Ico H.reference.kQ T := ⟨H.reference.kQ, le_rfl, H.reference.ag9⟩
  have ht : t.val ∈ F.vO := I.akS.afN
    ⟨B.cvk.le, H.reference.ag9⟩
  exact F.cJs t.val ht
    ⟨(B.aL3 t).symm ∘ Q.bek ∘ f,
      (B.aL3 t).symm.toHomeomorph.isOpenEmbedding.comp
        (Q.gIP.comp hf)⟩
end PoincareMT.aGO
end
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem iz8.gJF
    {F : kW.{u}} {T : ℝ}
    {I : aGo F T}
    {E : aC8 F}
    {hT : T ∈ E.extended.lG}
    {hpost : Nonempty (E.extended.slice T).carrier}
    (operation : iz8 I E hT hpost) :
    aIo E.extended ({T} : Set ℝ) := by
  constructor
  · intro t ht hT' icS
    have ht_eq : t = T := Set.mem_singleton_iff.mp ht
    subst t
    have l61 : hT' = hT := Subsingleton.elim _ _
    subst hT'
    exact ⟨by simpa only [operation.fgd] using operation.a6U⟩
  · intro t ht hT' pVl
    have ht_eq : t = T := Set.mem_singleton_iff.mp ht
    subst t
    exact False.elim ((not_nonempty_iff.mpr pVl) hpost)
theorem iAe.gJF
    {F : kW.{u}} {T : ℝ}
    {I : aGo F T}
    {E : aC8 F}
    {hT : T ∈ E.extended.lG}
    {hempty : IsEmpty (E.extended.slice T).carrier}
    (operation : iAe I E hT hempty) :
    aIo E.extended ({T} : Set ℝ) := by
  constructor
  · intro t ht hT' icS
    have ht_eq : t = T := Set.mem_singleton_iff.mp ht
    subst t
    exact False.elim ((not_nonempty_iff.mpr hempty) icS)
  · intro t ht hT' pVl
    have ht_eq : t = T := Set.mem_singleton_iff.mp ht
    subst t
    have l61 : hT' = hT := Subsingleton.elim _ _
    subst hT'
    simpa only [operation.fgd] using operation.a6U
theorem iz9.gJF
    {F : kW.{u}} {T : ℝ}
    {I : aGo F T}
    {E : aC8 F}
    {hT : T ∈ E.extended.lG}
    (operation : iz9 I E hT) :
    aIo E.extended ({T} : Set ℝ) := by
  cases operation with
  | nonempty hpost operation =>
      exact operation.gJF
  | vanishing hempty operation =>
      exact operation.gJF
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure pUT
    {F : kW.{u}} {T : ℝ}
    (I : aGo F T)
    (branch : cKg I) where
  pUW : Nonempty (branch.conclusion.extension.extended.slice T).carrier
  operation : iz8 I
    branch.conclusion.extension branch.conclusion.eV4
    pUW
  operation_eq : branch.conclusion.gJE =
    iz9.nonempty pUW operation
  fot : ∃ d : ℝ, 0 < d ∧
    Set.Ioo T (T + d) ⊆ branch.conclusion.extension.extended.vO ∧
    Disjoint branch.conclusion.extension.extended.lG (Set.Ioo T (T + d))
  x9L : ayj branch.conclusion.extension.extended
  x9M : ai7 branch.conclusion.extension.extended
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure al9 (F : kW.{u}) where
  interval : Set ℝ
  aJd : interval.OrdConnected
  cAw : interval.Nontrivial
  zero_mem : 0 ∈ interval
  afN : interval ⊆ F.vO
  cm9 : ∀ t ∈ interval, Nonempty (F.slice t).carrier
  eTg : (F.lG ∩ interval).Finite
def aUP (F : kW.{u}) (t : ℝ) : Set (F.slice t).carrier :=
  {x | ∀ hT : t ∈ F.lG,
    x ∈ interior (@kW.event F t hT ⟨x⟩).at5}
structure apc {F : kW.{u}}
    (W : al9 F) where
  generalized : uO.{u}
  aPg : generalized.interval = W.interval
  history : aG8 generalized F
  b2n : ∀ t ht,
    Set.range (history.forward t ht) = aUP F t
  aBH : ∀ t ht x,
    (F.connection t).aF (history.forward t ht x) =
      (generalized.connection t).aF x
  dqx : ∀ t ht x,
    (F.connection t).iQ (history.forward t ht x) =
      (generalized.connection t).iQ x
  ewU : ∀ t ht x,
    (F.connection t).agn (history.forward t ht x) =
      (generalized.connection t).agn x
  b4V : ∀ t ht (U : Set (generalized.slice t).carrier),
    m7 (F.metric t) (history.forward t ht '' U) =
      m7 (generalized.metric t) U
  l6M : ∀ t ht, t ∉ F.lG →
    ∀ x y : (generalized.slice t).carrier,
      (F.metric t).edist (history.forward t ht x) (history.forward t ht y) =
        (generalized.metric t).edist x y
  ecm : ∀ (C : l5.{u})
    (origin scale : ℝ) (J : Set ℝ) (U : Set C.carrier),
    J.OrdConnected → IsOpen U →
    ∀ htime : ∀ s ∈ J, origin + s / scale ∈ generalized.interval,
    ∀ e : abI generalized C origin scale J U,
      ∃ d : rJ F C origin scale J U,
        (∀ s hs x, x ∈ U → d.forward s hs x =
          history.forward (origin + s / scale) (htime s hs) (e.forward s hs x)) ∧
        (∀ s hs x, x ∈ U → ∀ v w : Qb (𝓡 3) x,
          d.abL s hs x v w = e.abL s hs x v w)
  cJP : ∀ (C : l5.{u})
    (origin scale : ℝ) (J : Set ℝ) (U : Set C.carrier),
    IsOpen U →
    ∀ htime : ∀ s ∈ J, origin + s / scale ∈ generalized.interval,
    ∀ e : rJ F C origin scale J U,
    (∀ s hs, e.forward s hs '' U ⊆ aUP F (origin + s / scale)) →
      ∃ d : abI generalized C origin scale J U,
        (∀ s hs x, x ∈ U →
          history.forward (origin + s / scale) (htime s hs) (d.forward s hs x) =
            e.forward s hs x) ∧
        (∀ s hs x, x ∈ U → ∀ v w : Qb (𝓡 3) x,
          d.abL s hs x v w = e.abL s hs x v w)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure pU0
    {F : kW.{u}} {T : ℝ}
    (I : aGo F T)
    (branch : cKg I) where
  pVf : IsEmpty (branch.conclusion.extension.extended.slice T).carrier
  operation : iAe I
    branch.conclusion.extension branch.conclusion.eV4
    pVf
  operation_eq : branch.conclusion.gJE =
    iz9.vanishing pVf operation
  afk1 : branch.conclusion.b6G = ⊤
  fot : ∃ d : ℝ, 0 < d ∧
    Set.Ioo T (T + d) ⊆ branch.conclusion.extension.extended.vO ∧
    Disjoint branch.conclusion.extension.extended.lG (Set.Ioo T (T + d))
  x9L : ayj branch.conclusion.extension.extended
  x9M : ai7 branch.conclusion.extension.extended
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure ayb (g₀ : k5) where
  flow : kW.{u}
  alW : flow.n5 = g₀
end PoincareMT
end
section
namespace PoincareMT
namespace auj
theorem fk0 : StrictMono wO := by
  intro i j hij
  exact div_lt_div_of_pos_right
    (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hij) (by norm_num)
theorem jNy (t : ℝ) : ∃ j : ℕ, t < wO j := by
  obtain ⟨j, _, hj⟩ := exists_nat_pow_near (le_max_left (1 : ℝ) (32 * t))
    (by norm_num : (1 : ℝ) < 2)
  have hbound := (le_max_right (1 : ℝ) (32 * t)).trans_lt hj
  refine ⟨j + 1, ?_⟩
  dsimp [wO]
  linarith
noncomputable def bJl (t : ℝ) : ℕ := by
  classical
  exact Nat.find (jNy t)
theorem fkZ (t : ℝ) : t < wO (bJl t) := by
  classical
  exact Nat.find_spec (jNy t)
theorem ipM {t : ℝ} {j : ℕ} (ht : t < wO j) :
    bJl t ≤ j := by
  classical
  exact Nat.find_min' (jNy t) ht
theorem pm6 {t : ℝ} {j : ℕ} (hj : j < bJl t) :
    wO j ≤ t := by
  classical
  exact not_lt.mp (Nat.find_min (jNy t) hj)
theorem lJ4 : Monotone bJl := by
  intro s t hst
  exact ipM (hst.trans_lt (fkZ t))
theorem pnJ {t : ℝ} (ht : t < wO 0) :
    bJl t = 0 := Nat.eq_zero_of_le_zero (ipM ht)
@[simp] theorem wCh : bJl 0 = 0 :=
  pnJ (by norm_num [wO])
@[simp] theorem ae7Q (j : ℕ) :
    bJl (wO j) = j + 1 := by
  apply le_antisymm
  · exact ipM (fk0 (Nat.lt_succ_self j))
  · by_contra h
    have hij : bJl (wO j) ≤ j := by omega
    exact (not_lt_of_ge (fk0.monotone hij))
      (fkZ (wO j))
theorem pm9 {t : ℝ} (ht : 0 ≤ t) :
    t ∈ auk (bJl t) := by
  by_cases hi : bJl t = 0
  · simpa [auk, hi] using And.intro ht (fkZ t)
  · simp only [auk, hi, if_false, Set.mem_Ico]
    exact ⟨pm6 (by omega), fkZ t⟩
theorem pm7 {t : ℝ} {j : ℕ} (ht : t ∈ auk j) :
    bJl t = j := by
  by_cases hj : j = 0
  · subst j
    exact pnJ (by simpa [auk] using ht.2)
  · have hbounds : wO (j - 1) ≤ t ∧ t < wO j := by
      simpa [auk, hj] using ht
    apply le_antisymm (ipM hbounds.2)
    by_contra h
    have hij : bJl t ≤ j - 1 := by omega
    exact (not_lt_of_ge (hbounds.1.trans' (fk0.monotone hij)))
      (fkZ t)
end auj
end PoincareMT
end
section
universe u
namespace PoincareMT
namespace kW
theorem dpI (F : kW.{u}) :
    ip4 F := by
  intro T hT _ t ht
  exact F.aJc.out F.zero_mem (F.aiI hT)
    ⟨(F.event T hT).ayz.trans ht.1, ht.2.le⟩
theorem fUg (F : kW.{u}) :
    ip5 F := by
  intro T hT _ t ht
  exact F.aJc.out F.zero_mem (F.aiI hT)
    ⟨(F.aPe T hT).ayz.trans ht.1, ht.2.le⟩
end kW
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
namespace aC8
noncomputable def refl (F : kW.{u}) : aC8 F where
  extended := F
  bhC := Subset.rfl
  alW := rfl
  aZ0 := rfl
  a1T := rfl
  identify := fun _ _ => Diffeomorph.refl (𝓡 3) _ ∞
  amg := by
    intro t ht x v w
    change (F.metric t).inner (id x)
      (mfderiv (𝓡 3) (𝓡 3) (id : (F.slice t).carrier → (F.slice t).carrier) x v)
      (mfderiv (𝓡 3) (𝓡 3) (id : (F.slice t).carrier → (F.slice t).carrier) x w) = _
    simp only [mfderiv_id]
    rfl
  bXF := fun _ _ => Iff.rfl
  eaU := by
    intro a b hab hJ hfree hJ' aGM s t x
    change (F.am3 a b hab hJ' aGM).transport s t x =
      (F.am3 a b hab hJ hfree).transport s t x
    exact F.clT a b a b hab hJ hfree hab hJ' aGM
      s t s.2 t.2 s.2 t.2 x
  dcH := by
    intro T hT hT' _ _
    rfl
  evS := by
    intro T hT hT' _ _
    change (fun x : (F.slice T).carrier => x) '' (F.event T hT).at5 = _
    exact Set.image_id _
  eaV := by
    intro T hT hT' _ _ t ht ht'
    change (fun x =>
      ((F.event T hT').abr ⟨t.1, ht'⟩).symm
        ((F.event T hT).abr t x)) '' (F.event T hT).acu = _
    cases Subsingleton.elim hT' hT
    rw [show (F.event T hT).abr ⟨t.1, ht'⟩ =
        (F.event T hT).abr t by congr 1]
    simp
  eaW := by
    intro T hT hT' _ _ t ht ht' x hx
    cases Subsingleton.elim hT' hT
    simp
  eTh := by
    intro T hT hT' _ _
    rfl
noncomputable def trans {F : kW.{u}}
    (E : aC8 F)
    (D : aC8 E.extended) : aC8 F where
  extended := D.extended
  bhC := fun t ht => D.bhC (E.bhC ht)
  alW := D.alW.trans E.alW
  aZ0 := D.aZ0.trans E.aZ0
  a1T := D.a1T.trans E.a1T
  identify := fun t ht =>
    (E.identify t ht).trans (D.identify t (E.bhC ht))
  amg := by
    intro t ht x v w
    let e := E.identify t ht
    let d := D.identify t (E.bhC ht)
    change (D.extended.metric t).inner (d (e x))
      (mfderiv (𝓡 3) (𝓡 3) (d ∘ e) x v)
      (mfderiv (𝓡 3) (𝓡 3) (d ∘ e) x w) = _
    rw [mfderiv_comp x (d.contMDiff.mdifferentiable (by simp) (e x))
      (e.contMDiff.mdifferentiable (by simp) x)]
    change (D.extended.metric t).inner (d (e x))
      (mfderiv (𝓡 3) (𝓡 3) d (e x)
        (mfderiv (𝓡 3) (𝓡 3) e x v))
      (mfderiv (𝓡 3) (𝓡 3) d (e x)
        (mfderiv (𝓡 3) (𝓡 3) e x w)) = _
    rw [D.amg]
    exact E.amg t ht x v w
  bXF := by
    intro t ht
    exact (D.bXF t (E.bhC ht)).trans (E.bXF t ht)
  eaU := by
    intro a b hab hJ hfree hJ' aGM s t x
    have hJE : Icc a b ⊆ E.extended.vO := hJ.trans E.bhC
    have pmW : Disjoint E.extended.lG (Ioc a b) := by
      rw [Set.disjoint_left]
      intro z hzE hzI
      exact Set.disjoint_left.mp aGM
        ((D.bXF z (hJE ⟨hzI.1.le, hzI.2⟩)).mpr hzE) hzI
    have hD := D.eaU a b hab hJE pmW hJ' aGM s t
      (E.identify s (hJ s.2) x)
    have hE := E.eaU a b hab hJ hfree hJE pmW s t x
    rw [hE] at hD
    exact hD
  dcH := by
    intro T hT hF hG hT'
    haveI : Nonempty (E.extended.slice T).carrier :=
      Nonempty.map (E.identify T (F.aiI hT)) hF
    have bF8 : T ∈ E.extended.lG :=
      (D.bXF T (E.bhC (F.aiI hT))).mp hT'
    have hD := D.dcH T bF8 hT'
    have hE := E.dcH T hT bF8
    exact hD.trans hE
  evS := by
    intro T hT hT' hF hG
    haveI : Nonempty (E.extended.slice T).carrier :=
      Nonempty.map (E.identify T (F.aiI hT)) hF
    have bF8 : T ∈ E.extended.lG :=
      (D.bXF T (E.bhC (F.aiI hT))).mp hT'
    have hE := E.evS T hT bF8
    have hD := D.evS T bF8 hT'
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change D.identify T (E.extended.aiI bF8)
        (E.identify T (F.aiI hT) x) ∈ _
      have hy : E.identify T (F.aiI hT) x ∈
          (E.extended.event T bF8).at5 := by
        rw [← hE]
        exact ⟨x, hx, rfl⟩
      rw [← hD]
      exact ⟨_, hy, rfl⟩
    · intro hy
      rw [← hD] at hy
      rcases hy with ⟨z, hz, rfl⟩
      rw [← hE] at hz
      rcases hz with ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  eaV := by
    intro T hT hT' hF hG t ht ht'
    haveI : Nonempty (E.extended.slice T).carrier :=
      Nonempty.map (E.identify T (F.aiI hT)) hF
    have bF8 : T ∈ E.extended.lG :=
      (D.bXF T (E.bhC (F.aiI hT))).mp hT'
    have lJO := E.dcH T hT bF8
    have fT7 : t.1 ∈ Set.Ico (E.extended.event T bF8).kQ T := by
      simpa only [lJO] using t.2
    let dpD : Set.Ico (E.extended.event T bF8).kQ T :=
      ⟨t.1, fT7⟩
    have hE := E.eaV T hT bF8 t ht fT7
    have hD := D.eaV T bF8 hT' dpD
      (E.bhC ht) ht'
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      let z := ((E.extended.event T bF8).abr dpD).symm
        (E.identify t.1 ht ((F.event T hT).abr t x))
      have hz : z ∈ (E.extended.event T bF8).acu := by
        rw [← hE]
        exact ⟨x, hx, rfl⟩
      rw [← hD]
      refine ⟨z, hz, ?_⟩
      simp [z, dpD, Diffeomorph.coe_trans, Function.comp_apply]
    · intro hy
      rw [← hD] at hy
      rcases hy with ⟨z, hz, hzy⟩
      rw [← hE] at hz
      rcases hz with ⟨x, hx, hzx⟩
      refine ⟨x, hx, ?_⟩
      have hcomp :
          (fun q => ((D.extended.event T hT').abr ⟨dpD.1, ht'⟩).symm
            ((D.identify dpD.1 (E.bhC ht))
              ((E.extended.event T bF8).abr dpD q)))
              (((E.extended.event T bF8).abr ⟨t.1, fT7⟩).symm
                (E.identify t.1 ht ((F.event T hT).abr t x))) = y := by
        exact (congrArg (fun q =>
          ((D.extended.event T hT').abr ⟨dpD.1, ht'⟩).symm
            ((D.identify dpD.1 (E.bhC ht))
              ((E.extended.event T bF8).abr dpD q))) hzx).trans hzy
      simpa [dpD] using hcomp
  eaW := by
    intro T hT hT' hF hG t ht ht' x hx
    letI : Nonempty (E.extended.slice T).carrier :=
      Nonempty.map (E.identify T (F.aiI hT)) hF
    have bF8 : T ∈ E.extended.lG :=
      (D.bXF T (E.bhC (F.aiI hT))).mp hT'
    have lJO := E.dcH T hT bF8
    have fT7 : t.1 ∈ Set.Ico (E.extended.event T bF8).kQ T := by
      simpa only [lJO] using t.2
    let dpD : Set.Ico (E.extended.event T bF8).kQ T :=
      ⟨t.1, fT7⟩
    let z := ((E.extended.event T bF8).abr dpD).symm
      (E.identify t.1 ht ((F.event T hT).abr t x))
    have wBQ := E.eaV T hT bF8 t ht fT7
    have hz : z ∈ (E.extended.event T bF8).acu := by
      rw [← wBQ]
      exact ⟨x, hx, rfl⟩
    have wBR := E.eaW T hT bF8 t ht fT7 x hx
    have wBS := D.eaW T bF8 hT' dpD
      (E.bhC ht) ht' z hz
    rw [Diffeomorph.coe_trans]
    change D.identify T (E.extended.aiI bF8)
        (E.identify T (F.aiI hT)
          ((F.event T hT).abT.map x)) =
      (D.extended.event T hT').abT.map
        (((D.extended.event T hT').abr ⟨t.1, ht'⟩).symm
          ((D.identify t.1 (E.bhC ht))
            (E.identify t.1 ht ((F.event T hT).abr t x))))
    rw [wBR, wBS]
    simp [z, dpD]
  eTh := by
    intro T hT hF hG hT'
    haveI : IsEmpty (E.extended.slice T).carrier :=
      ⟨fun y => isEmptyElim ((E.identify T (F.aiI hT)).symm y)⟩
    have bF8 : T ∈ E.extended.lG :=
      (D.bXF T (E.bhC (F.aiI hT))).mp hT'
    have hD := D.eTh T bF8 hT'
    have hE := E.eTh T hT bF8
    exact hD.trans hE
end aC8
end PoincareMT
end
section
open Set
universe u
namespace PoincareMT.M51
def dD4 (F : kW.{u}) : Prop :=
  F.vO = Ici 0 ∨
    ∃ T : ℝ, 0 < T ∧ F.vO = Ico 0 T ∧
      Nonempty (aRq F T)
theorem wCJ
    {F : kW.{u}} {T : ℝ} {I : aGo F T}
    (C : fk1 I) : dD4 C.extension.extended := by
  by_cases htop : C.b6G = ⊤
  · left
    rw [C.azJ, htop]
    ext t
    simp
  · right
    have hT : T < C.b6G.toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal I.a6V.le htop).mp C.jNo
    refine ⟨C.b6G.toReal, I.a6V.trans hT, ?_, ?_⟩
    · rw [C.azJ]
      ext t
      constructor
      · rintro ⟨ht, j6⟩
        exact ⟨ht, (ENNReal.ofReal_lt_iff_lt_toReal ht htop).mp j6⟩
      · rintro ⟨ht, j6⟩
        exact ⟨ht, (ENNReal.ofReal_lt_iff_lt_toReal ht htop).mpr j6⟩
    · obtain ⟨L, _⟩ := C.fUi htop
      exact ⟨L⟩
theorem dD4.lKa {F : kW.{u}}
    (hF : dD4 F) {H : ℝ} (hH : 0 < H)
    (hJ : F.vO = Ico 0 H) : Nonempty (aRq F H) := by
  rcases hF with ahv | ⟨T, hT, hdomain, abC⟩
  · have hmem : H ∈ F.vO := ahv ▸ hH.le
    rw [hJ] at hmem
    exact (lt_irrefl H hmem.2).elim
  · have hTH : T = H := by
      apply le_antisymm
      · by_contra h
        have hmem : H ∈ F.vO := hdomain ▸ ⟨hH.le, lt_of_not_ge h⟩
        rw [hJ] at hmem
        exact lt_irrefl H hmem.2
      · by_contra h
        have hmem : T ∈ F.vO := hJ ▸ ⟨hT.le, lt_of_not_ge h⟩
        rw [hdomain] at hmem
        exact lt_irrefl T hmem.2
    simpa only [hTH] using abC
theorem dD4.wCK {F : kW.{u}}
    (hF : dD4 F) (O : adG F) {B : ℝ} (hB : O.H ≤ B) :
    ∃ O' : adG F,
      O.H ≤ O'.H ∧ O'.H ≤ B ∧ O'.anT = O.anT ∧
      (O'.H < B → F.vO = Ico 0 O'.H) ∧
      (F.vO = Ico 0 O'.H → Nonempty (aRq F O'.H)) := by
  have am1 : 0 < B := O.bMv.trans_le hB
  rcases hF with ahv | ⟨T, hT, hdomain, abC⟩
  · let O' : adG F := {
      H := B
      bMv := am1
      adn := by rw [ahv]; exact fun _ ht => ht.1
      anT := O.anT }
    exact ⟨O', hB, le_rfl, rfl, fun h => (lt_irrefl B h).elim,
      dD4.lKa (Or.inl ahv) O'.bMv⟩
  · have hOT : O.H ≤ T := by
      by_contra h
      have hmem := O.adn ⟨hT.le, lt_of_not_ge h⟩
      rw [hdomain] at hmem
      exact lt_irrefl T hmem.2
    let O' : adG F := {
      H := min T B
      bMv := lt_min hT am1
      adn := by
        intro t ht
        rw [hdomain]
        exact ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
      anT := O.anT }
    refine ⟨O', le_min hOT hB, min_le_right _ _, rfl, ?_,
      dD4.lKa (Or.inr ⟨T, hT, hdomain, abC⟩) O'.bMv⟩
    intro hlt
    have hTB : T < B := (min_lt_iff.mp hlt).resolve_right (lt_irrefl B)
    change F.vO = Ico 0 (min T B)
    rw [min_eq_left hTB.le]
    exact hdomain
end PoincareMT.M51
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.dpH
variable {M : Type u} [Qc M] [Qm M] [Qq M]
  [Qe (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
abbrev carrier (M : Type u) [Qc M] [Qm M] [Qq M]
    [Qe (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
    [T2Space M] [T3Space M] [SecondCountableTopology M] : l5.{u} where
  carrier := M
  topologicalSpace := inferInstance
  measurableSpace := inferInstance
  borelSpace := inferInstance
  chartedSpace := inferInstance
  isManifold := inferInstance
  t2Space := inferInstance
  t3Space := inferInstance
  abd := inferInstance
omit [T2Space M] [SecondCountableTopology M] in
theorem pnP (I : aPs (M := M))
    {J : Set ℝ} (F : bY 3 M J) (h0 : F.metric 0 = I.metric) (x : M) :
    (F.connection 0).iQ x ≤ 1 := by
  have d7 : ∀ (g : RiemannianMetric 3 M) (D : aO g),
      g = I.metric → D.iQ x ≤ 1 := by
    intro g D hg
    subst g
    rw [D.dyg₉₉ I.connection]
    exact I.kJn x
  exact d7 _ _ h0
omit [T2Space M] [SecondCountableTopology M] in
theorem wD3 (I : aPs (M := M))
    {J : Set ℝ} (F : bY 3 M J) (h0 : F.metric 0 = I.metric)
    (x : M) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    ENNReal.ofReal (a3R.toReal * r ^ 3 / 2) ≤
      m7 (F.metric 0) ((F.metric 0).ball x r) := by
  rw [h0]
  have hfinite : a3R ≠ ⊤ :=
    Metric.isBounded_ball.measure_lt_top.ne
  have hcoeff : ENNReal.ofReal (a3R.toReal * r ^ 3 / 2) =
      (a3R / 2) * ENNReal.ofReal r ^ 3 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfinite,
      ENNReal.ofReal_pow hr.le]
    norm_num only [ENNReal.ofReal_ofNat]
    simp only [div_eq_mul_inv, mul_right_comm]
  rw [hcoeff]
  rw [show m7 I.metric = dj0 I.metric from rfl]
  rw [← I.nQZ]
  exact I.nQ0 x r hr hr1
noncomputable def bAT {J : Set ℝ} (F : bY 3 M J)
    (a b : ℝ) (hab : a < b) (hJ : Icc a b ⊆ J) :
    az4 (fun _ => carrier M) F.metric a b where
  ordered := hab
  flow := dD2.restrict F hJ ordConnected_Icc
    ⟨a, ⟨le_rfl, hab.le⟩, b, ⟨hab.le, le_rfl⟩, hab.ne⟩
  identify := fun _ => Diffeomorph.refl (𝓡 3) M ∞
  bqI := fun _ => rfl
  amg := by
    intro t x v w
    change (F.metric t.1).inner (id x)
      (mfderiv (𝓡 3) (𝓡 3) (id : M → M) x v)
      (mfderiv (𝓡 3) (𝓡 3) (id : M → M) x w) = _
    simp only [mfderiv_id, ContinuousLinearMap.id_apply]
    rfl
@[simp] theorem ae7R {J : Set ℝ} (F : bY 3 M J)
    (a b : ℝ) (hab : a < b) (hJ : Icc a b ⊆ J) (s t : Icc a b) (x : M) :
    (bAT F a b hab hJ).transport s t x = x := rfl
omit [Qm M] [Qq M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] in
theorem maximality {J : Set ℝ} (F : bY 3 M J)
    (hshape : J = Ici 0 ∨ ∃ T : ℝ, 0 < T ∧ J = Ico 0 T ∧
      ∀ L s : ℝ, s < T → ∃ t ∈ Ioo (max 0 s) T, ∃ x : M,
        L < (F.connection t).iQ x)
    (b : ℝ) (hb : 0 < b) (hsub : Ico 0 b ⊆ J) (hout : b ∉ J) :
    ∀ L s : ℝ, s < b → ∃ t ∈ Ioo (max 0 s) b, ∃ x : M,
      L < (F.connection t).iQ x := by
  rcases hshape with hJ | ⟨T, hT, hJ, kq⟩
  · exact False.elim (hout (hJ ▸ hb.le))
  · have hTb : T ≤ b := by
      by_contra h
      exact hout (hJ ▸ ⟨hb.le, lt_of_not_ge h⟩)
    have hbT : b ≤ T := by
      by_contra h
      have hmem := hsub (show T ∈ Ico 0 b from ⟨hT.le, lt_of_not_ge h⟩)
      rw [hJ] at hmem
      exact lt_irrefl T hmem.2
    have hEq := le_antisymm hbT hTb
    simpa only [hEq] using kq
variable [CompactSpace M] [Nonempty M]
noncomputable def jNj (g0 : k5) (K : agd)
    (P : aEX) (I : aPs (M := M))
    (hRP : dnf (M := M))
    {J : Set ℝ} (F : bY 3 M J) (h0 : F.metric 0 = I.metric)
    (asM : IsLeast J 0)
    (hmax : ∀ b : ℝ, 0 < b → Ico 0 b ⊆ J → b ∉ J →
      ∀ L s : ℝ, s < b → ∃ t ∈ Ioo (max 0 s) b, ∃ x : M,
        L < (F.connection t).iQ x) : kW.{u} where
  n5 := g0
  aj5 := K
  parameters := P
  vO := J
  aJc := F.interval
  ao7 := asM.2
  zero_mem := asM.1
  slice := fun _ => carrier M
  metric := F.metric
  connection := F.connection
  aLV := fun _ _ => (show IsCompact (univ : Set M) from isCompact_univ)
  cJs := fun _ _ => hRP
  daV := (show Nonempty M from inferInstance)
  cJt := fun x =>
    ⟨pnP I F h0 x, wD3 I F h0 x⟩
  lG := ∅
  aiI := empty_subset J
  cAv := by simp
  eTc := fun _ _ =>
    ⟨1, by norm_num, finite_empty.subset inter_subset_left⟩
  am3 := fun a b hab hJ _ => bAT F a b hab hJ
  clT := by intros; rfl
  event := fun _ hT => False.elim hT
  aPe := fun _ hT => False.elim hT
  cH5 := fun _ hT => False.elim hT
  eTd := fun _ hT => False.elim hT
  cSO := by
    intro a b _ hstart hab hsub _ _ j6
    have ha : a = 0 := hstart.elim id False.elim
    subst a
    exact hmax b hab hsub (j6.elim False.elim id)
  bMs := fun _ _ _ _ _ he => he
end PoincareMT.dpH
end
section
universe u
namespace PoincareMT
structure bMu {K : agd}
    (p : afC K) (Q : cbO.{u} p) where
  nO : ℝ
  bo1 : ℝ
  r_pos : 0 < nO
  evT : nO ≤ p.r ⟨p.i, Nat.lt_succ_self _⟩
  avI : 0 < bo1
  jTT : bo1 ≤ Q.cutoff nO
  canonical : ∀ (F : kW.{u}) (O : adG F),
    bMw p O →
    apF p F O →
    ayj F →
    ai7 F →
    aIo F (abg O) →
    aJk p F O nO bo1 →
    (∀ t ∈ abg O ∩ Set.Ico (wO (p.i - 1)) O.H,
      F.parameters.delta t ≤ bo1) →
    apl F (abg O) nO
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
structure ecb : Prop
    extends cnA.{u} where
  bfE :
    ∀ (k : ℕ) (K alpha r : ℝ), 0 < K → 0 < alpha → 0 < r →
      ∃ B : ℝ, 0 < B ∧
        ∀ (M : Type u) [Qc M]
          [Qe (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
          [T2Space M] [SecondCountableTopology M],
        ∀ T : ℝ, 0 < T → T ≤ alpha / K →
        ∀ (F : bY 3 M (Set.Icc 0 T)) (p : M),
          Qo (closure ((F.metric 0).ball p r)) →
          (∀ t ∈ Set.Icc 0 T, ∀ x ∈ (F.metric 0).ball p r,
            (F.connection t).iQ x ≤ K) →
          ∀ t ∈ Set.Ioc 0 T, ∀ x ∈ (F.metric 0).ball p (r / 2),
            (F.connection t).aah k x ≤ B / t ^ ((k : ℝ) / 2)
  aj0 :
    ∀ (M : Type u) [Qc M]
      [Qe (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
      (J : Set ℝ) (F : bY 3 M J) (s t K : ℝ),
      s ∈ J → t ∈ J → s ≤ t → 0 ≤ K →
      (∀ tau ∈ Set.Icc s t, ∀ x : M, (F.connection tau).iQ x ≤ K) →
      ∀ (x : M) (v : Qb (𝓡 3) x),
      Real.exp (-2 * (3 : ℝ) * K * (t - s)) * (F.metric s).inner x v v ≤
          (F.metric t).inner x v v ∧
        (F.metric t).inner x v v ≤
          Real.exp (2 * (3 : ℝ) * K * (t - s)) * (F.metric s).inner x v v
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aC8
variable {F : kW.{u}} (E : aC8 F)
  {C : l5.{u}} {a q : ℝ} {J : Set ℝ} {U : Set C.carrier}
noncomputable def c2r (d : rJ F C a q J U) :
    rJ E.extended C a q J U := by
  classical
  let f (s : ℝ) (hs : s ∈ J) := E.identify (a + s / q) (d.afN ⟨s, hs, rfl⟩)
  refine {
    iO := d.iO
    aJd := d.aJd
    afN := d.afN.trans E.bhC
    forward := fun s hs => f s hs ∘ d.forward s hs
    inverse := fun s hs => d.inverse s hs ∘ (f s hs).symm
    aa6 := fun s hs => (f s hs).contMDiff.comp_contMDiffOn (d.aa6 s hs)
    yF := ?_
    tA := ?_
    z7 := ?_
    aNd := E.iAp d
    bcA := ?_
    aVR := ?_
    aY5 := ?_ }
  · intro s hs
    apply (d.yF s hs).comp (f s hs).symm.contMDiff.contMDiffOn
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, by simp⟩
  · intro s hs x hx
    simpa only [Function.comp_apply, Diffeomorph.symm_apply_apply] using
      d.tA s hs hx
  · intro s hs y hy
    rcases hy with ⟨x, hx, rfl⟩
    dsimp only [Function.comp_apply]
    rw [Diffeomorph.symm_apply_apply, d.tA s hs hx]
  · intro s hs hT hne aXo
    let _ : Nonempty (F.slice (a + s / q)).carrier := Nonempty.map (f s hs).symm hne
    have b2t := (E.bXF _ (d.afN ⟨s, hs, rfl⟩)).mp hT
    rintro _ ⟨x, hx, rfl⟩
    rw [← E.p1l b2t hT]
    exact ⟨d.forward s hs x,
      d.bcA s hs b2t aXo ⟨x, hx, rfl⟩, rfl⟩
  · intro s hs hT hne t ht ht' x hx
    let _ : Nonempty (F.slice (a + s / q)).carrier := Nonempty.map (f s hs).symm hne
    have b2t := (E.bXF _ (d.afN ⟨s, hs, rfl⟩)).mp hT
    have aR4 : a + t / q ∈ Ico (F.event (a + s / q) b2t).kQ (a + s / q) := by
      simpa only [E.dcH _ b2t hT] using ht'
    rw [← E.maQ b2t hT ⟨_, aR4⟩
      (d.afN ⟨t, ht, rfl⟩) ht']
    refine ⟨((F.event _ b2t).abr ⟨_, aR4⟩).symm (d.forward t ht x),
      d.aVR s hs b2t t ht aR4 x hx, ?_⟩
    simp only [maP, Diffeomorph.apply_symm_apply]
    rfl
  · intro s hs hT hne t ht ht' x hx
    let _ : Nonempty (F.slice (a + s / q)).carrier := Nonempty.map (f s hs).symm hne
    have b2t := (E.bXF _ (d.afN ⟨s, hs, rfl⟩)).mp hT
    have aR4 : a + t / q ∈ Ico (F.event (a + s / q) b2t).kQ (a + s / q) := by
      simpa only [E.dcH _ b2t hT] using ht'
    have hret := E.eaW _ b2t hT ⟨_, aR4⟩
      (d.afN ⟨t, ht, rfl⟩) ht'
      (((F.event _ b2t).abr ⟨_, aR4⟩).symm (d.forward t ht x))
      (interior_subset (d.aVR s hs b2t t ht aR4 x hx))
    simpa only [Function.comp_apply, f, Diffeomorph.apply_symm_apply,
      d.aY5 s hs b2t t ht aR4 x hx] using hret.symm
noncomputable def fZ7
    (d : rJ E.extended C a q J U)
    (htime : ∀ s ∈ J, a + s / q ∈ F.vO) :
    rJ F C a q J U := by
  classical
  let f (s : ℝ) (hs : s ∈ J) := E.identify (a + s / q) (htime s hs)
  refine {
    iO := d.iO
    aJd := d.aJd
    afN := ?_
    forward := fun s hs => (f s hs).symm ∘ d.forward s hs
    inverse := fun s hs => d.inverse s hs ∘ f s hs
    aa6 := fun s hs => (f s hs).symm.contMDiff.comp_contMDiffOn
      (d.aa6 s hs)
    yF := ?_
    tA := ?_
    z7 := ?_
    aNd := ?_
    bcA := ?_
    aVR := ?_
    aY5 := ?_ }
  · rintro _ ⟨s, hs, rfl⟩
    exact htime s hs
  · intro s hs
    apply (d.yF s hs).comp (f s hs).contMDiff.contMDiffOn
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, by simp⟩
  · intro s hs x hx
    simpa only [Function.comp_apply, Diffeomorph.apply_symm_apply] using
      d.tA s hs hx
  · intro s hs y hy
    rcases hy with ⟨x, hx, rfl⟩
    dsimp only [Function.comp_apply]
    rw [Diffeomorph.apply_symm_apply, d.tA s hs hx]
  · intro l r hlr hJ hfree s hs t ht hs' ht' x hx
    have f0o : Disjoint E.extended.lG (Ioc l r) := by
      rw [Set.disjoint_left]
      intro z hz hzi
      exact Set.disjoint_left.mp hfree
        ((E.bXF z (hJ ⟨hzi.1.le, hzi.2⟩)).mp hz) hzi
    apply (f t ht).injective
    change E.identify (a + t / q) _
      ((F.am3 l r hlr hJ hfree).transport ⟨_, hs'⟩ ⟨_, ht'⟩
        ((f s hs).symm (d.forward s hs x))) = _
    rw [← E.eaU l r hlr hJ hfree (hJ.trans E.bhC)
      f0o ⟨_, hs'⟩ ⟨_, ht'⟩]
    change (E.extended.am3 l r hlr (hJ.trans E.bhC) f0o).transport
      ⟨_, hs'⟩ ⟨_, ht'⟩ ((f s hs) ((f s hs).symm (d.forward s hs x))) =
        (f t ht) ((f t ht).symm (d.forward t ht x))
    rw [Diffeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply]
    exact d.aNd l r hlr (hJ.trans E.bhC) f0o s hs t ht hs' ht' x hx
  · intro s hs hT hne aXo
    let _ : Nonempty (E.extended.slice (a + s / q)).carrier := Nonempty.map (f s hs) hne
    have cKn := (E.bXF _ (htime s hs)).mpr hT
    rintro _ ⟨x, hx, rfl⟩
    have hmem := d.bcA s hs cKn aXo ⟨x, hx, rfl⟩
    rw [← E.p1l hT cKn] at hmem
    rcases hmem with ⟨y, hy, heq⟩
    change (f s hs).symm (d.forward s hs x) ∈ _
    rw [← heq]
    simpa only [f, Diffeomorph.symm_apply_apply] using hy
  · intro s hs hT hne t ht ht' x hx
    let _ : Nonempty (E.extended.slice (a + s / q)).carrier := Nonempty.map (f s hs) hne
    have cKn := (E.bXF _ (htime s hs)).mpr hT
    have edz : a + t / q ∈ Ico (E.extended.event (a + s / q) cKn).kQ
        (a + s / q) := by
      simpa only [E.dcH _ hT cKn] using ht'
    have hmem := d.aVR s hs cKn t ht edz x hx
    rw [← E.maQ hT cKn ⟨_, ht'⟩ (htime t ht) edz] at hmem
    rcases hmem with ⟨y, hy, heq⟩
    have hy' : (F.event _ hT).abr ⟨_, ht'⟩ y =
        (f t ht).symm (d.forward t ht x) := by
      apply (f t ht).injective
      change (f t ht) ((F.event _ hT).abr ⟨_, ht'⟩ y) =
        (f t ht) ((f t ht).symm (d.forward t ht x))
      have hh := congrArg ((E.extended.event _ cKn).abr ⟨_, edz⟩) heq
      simpa only [f, maP, Diffeomorph.apply_symm_apply] using hh
    change ((F.event _ hT).abr ⟨_, ht'⟩).symm
      ((f t ht).symm (d.forward t ht x)) ∈ _
    rw [← hy', Diffeomorph.symm_apply_apply]
    exact hy
  · intro s hs hT hne t ht ht' x hx
    let _ : Nonempty (E.extended.slice (a + s / q)).carrier := Nonempty.map (f s hs) hne
    have cKn := (E.bXF _ (htime s hs)).mpr hT
    have edz : a + t / q ∈ Ico (E.extended.event (a + s / q) cKn).kQ
        (a + s / q) := by
      simpa only [E.dcH _ hT cKn] using ht'
    let y := ((F.event _ hT).abr ⟨_, ht'⟩).symm
      ((f t ht).symm (d.forward t ht x))
    have hy : y ∈ (F.event _ hT).acu := by
      have hmem := d.aVR s hs cKn t ht edz x hx
      rw [← E.maQ hT cKn ⟨_, ht'⟩ (htime t ht) edz] at hmem
      rcases hmem with ⟨z, hz, heq⟩
      have hzy : z = y := by
        apply (E.f0m hT cKn ⟨_, ht'⟩ (htime t ht) edz).injective
        change E.f0m hT cKn ⟨_, ht'⟩ (htime t ht) edz z =
          E.f0m hT cKn ⟨_, ht'⟩ (htime t ht) edz y
        simpa only [maP, y, f, Diffeomorph.apply_symm_apply] using heq
      exact hzy ▸ interior_subset hz
    apply (f s hs).injective
    have hret := E.eaW _ hT cKn ⟨_, ht'⟩ (htime t ht) edz y hy
    change (f s hs) ((F.event _ hT).abT.map y) =
      (f s hs) ((f s hs).symm (d.forward s hs x))
    simpa only [y, f, Diffeomorph.apply_symm_apply,
      d.aY5 s hs cKn t ht edz x hx] using hret
end PoincareMT.aC8
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
  {T tau : ℝ} {x y : G.Point}
noncomputable def bwk (p : zH G T 0 tau x y) (s : ℝ) : ℝ :=
  max (afA G.wC (p.curve s)) 0 +
    G.e9.q8.inner (p.curve s)
      (p.zP s) (p.zP s)
theorem pMW (p : zH G T 0 tau x y) (s : ℝ) :
    0 ≤ bwk p s := by
  apply add_nonneg (le_max_right _ _)
  by_cases hv : p.zP s = 0
  · simp only [hv, map_zero, le_refl]
  · exact (G.e9.q8.pos (p.curve s) (p.zP s) hv).le
theorem ixI
    (j5 : aaM.{u} 3) (p : zH G T 0 tau x y) :
    IntervalIntegrable (fun s => Real.sqrt s * bwk p s) volume 0 tau := by
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  have hscalar := H.bdO.continuous.comp_continuousOn p.bqM
  have bHJ : IntervalIntegrable (fun s => Real.sqrt s *
      (max (afA G.wC (p.curve s)) 0 -
        afA G.wC (p.curve s))) volume 0 tau := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le p.ad4.le]
    exact Real.continuous_sqrt.continuousOn.mul
      ((hscalar.sup continuousOn_const).sub hscalar)
  convert p.a7U.add bHJ using 1
  ext s
  dsimp only [bwk, aD5]
  ring
theorem pLN
    (j5 : aaM.{u} 3) (p : zH G T 0 tau x y)
    {K : ℝ} (hK : 0 ≤ K)
    (hscalar : ∀ s ∈ Ioo 0 tau, -K ≤ afA G.wC (p.curve s)) :
    (∫ s in 0..tau, Real.sqrt s * bwk p s) ≤
      ag5 G p + (2 / 3 : ℝ) * K * tau * Real.sqrt tau :=
  yiD p.ad4.le hK hscalar p.a7U
    (ixI j5 p)
theorem ixJ
    (j5 : aaM.{u} 3) (p : zH G T 0 tau x y)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (a8a : b ≤ tau) :
    IntervalIntegrable (bwk p) volume a b := by
  have hsub : uIcc a b ⊆ uIcc 0 tau := by
    rw [uIcc_of_le hab, uIcc_of_le p.ad4.le]
    exact Icc_subset_Icc ha.le a8a
  have hinv : Qs (fun s => (Real.sqrt s)⁻¹) (uIcc a b) := by
    apply Real.continuous_sqrt.continuousOn.inv₀
    intro s hs
    rw [uIcc_of_le hab] at hs
    exact (Real.sqrt_pos.mpr (ha.trans_le hs.1)).ne'
  have hprod := ((ixI j5 p).mono_set hsub).mul_continuousOn
    hinv
  apply hprod.congr_uIoo
  intro s hs
  rw [uIoo_of_le hab] at hs
  have hroot : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr (ha.trans hs.1)).ne'
  dsimp only
  rw [mul_comm (Real.sqrt s), mul_assoc, mul_inv_cancel₀ hroot, mul_one]
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.wI
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {F : kW.{u}} {t : ℝ} {I : Set ℝ}
  {U : Set (F.slice t).carrier}
noncomputable def a6Z
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) I U)
    (chart : cZ → (F.slice t).carrier)
    (s : ℝ) (hs : s ∈ I) :
    cZ → cZ →L[ℝ] cZ →L[ℝ] ℝ := by
  intro x
  let : Qi (Qb (𝓡 3) (e.forward s hs (chart x))) := by
    unfold TangentSpace
    infer_instance
  let : Qn ℝ (Qb (𝓡 3) (e.forward s hs (chart x))) := by
    unfold TangentSpace
    infer_instance
  let d : cZ →L[ℝ] Qb (𝓡 3) (e.forward s hs (chart x)) :=
    (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) (chart x)).comp
      (mfderiv (𝓡 3) (𝓡 3) chart x)
  exact ((F.parameters.h t)⁻¹ ^ 2) • ContinuousLinearMap.bilinearComp
    (E := Qb (𝓡 3) (e.forward s hs (chart x)))
    (F := Qb (𝓡 3) (e.forward s hs (chart x))) (G := ℝ)
    (E' := cZ) (F' := cZ)
    ((F.metric (t + s / ((F.parameters.h t)⁻¹ ^ 2))).inner
      (e.forward s hs (chart x))) d d
theorem ect
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) I U)
    (chart : cZ → (F.slice t).carrier)
    (s : ℝ) (hs : s ∈ I) (x v w : cZ) :
    a6Z e chart s hs x v w =
      e.abL s hs (chart x)
        (mfderiv (𝓡 3) (𝓡 3) chart x v)
        (mfderiv (𝓡 3) (𝓡 3) chart x w) := rfl
theorem lZE
    {S : anL F.n5} {A eta : ℝ}
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) I U)
    (chart : cZ → (F.slice t).carrier)
    (comparison : atT F S A eta e chart)
    (jh : 0 < eta) (s : ℝ) (hs : s ∈ I) {x : cZ}
    (hx : x ∈ F.n5.metric.ball 0 A) {j : ℕ} (hj : j ≤ ⌊eta⁻¹⌋₊) :
    (S.metric s).acp ((S.connection s).aaC (k := 2)
      (fun y v => a6Z e chart s hs y (v 0) (v 1) -
        (S.metric s).inner y (v 0) (v 1)) j) x < eta := by
  obtain ⟨bound, hbound, _hlifetime, _htime, _himage, qO⟩ := comparison
  exact lLt (S.metric s) (S.connection s)
    (fun y v => a6Z e chart s hs y (v 0) (v 1)) hj jh
    ((qO s hs x hx).trans_lt hbound)
theorem fXB
    {S : anL F.n5} {A eta : ℝ}
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) I U)
    (chart : cZ → (F.slice t).carrier)
    (comparison : atT F S A eta e chart)
    (jh : 0 < eta) (s : ℝ) (hs : s ∈ I) {x : cZ}
    (hx : x ∈ F.n5.metric.ball 0 A) (v : cZ) :
    (1 - eta) * (S.metric s).inner x v v ≤
      a6Z e chart s hs x v v ∧
    a6Z e chart s hs x v v ≤
      (1 + eta) * (S.metric s).inner x v v := by
  obtain ⟨bound, hbound, _hlifetime, _htime, _himage, qO⟩ := comparison
  exact pqV (S.metric s) (S.connection s)
    (a6Z e chart s hs) jh
    ((qO s hs x hx).trans_lt hbound) v
theorem ivP
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) I U)
    (hU : IsOpen U) {chart : cZ → (F.slice t).carrier}
    {V : Set cZ} (hV : IsOpen V)
    (lC : Qh (𝓡 3) (𝓡 3) ∞ chart V)
    (hmap : Set.MapsTo chart V U) (s : ℝ) (hs : s ∈ I) :
    ContDiffOn ℝ ∞ (a6Z e chart s hs) V := by
  apply ((rH.lMr e hV lC hmap s hs).const_smul
    ((F.parameters.h t)⁻¹ ^ 2)).congr
  intro x hx
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  exact (ect e chart s hs x v w).trans
    (rH.gFd e hU hV lC hmap s hs hx v w).symm
end PoincareMT.Proofs.wI
end
section
namespace PoincareMT
def byd.yrH {K : agd}
    (S : byd K) (i : Nat) (hi : 0 < i) :
    afC K where
  setup := S.setup
  i := i
  i_pos := hi
  r j := S.r j.val
  kappa j := S.kappa j.val
  Delta j := S.Delta j.val
  r_pos j := S.r_pos j.val
  aqS j := S.aqS j.val
  cna j := S.cna j.val
  che := fun {_ _} h => S.che h
  c2n := fun {_ _} h => S.c2n h
  dpB := fun {_ _} h => S.dpB h
  r_zero := S.r_zero
  bd5 j := S.bd5 j.val
  fZz j := S.lJK j.val
theorem wCI {K : agd}
    (S : byd K) (i : Nat) (hi : 0 < i) :
    Nonempty (pUN K S i) := by
  exact ⟨{
    gJB := S.yrH i hi
    bv6 := rfl
    ayk := rfl
    x85 := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ }⟩
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u v
namespace PoincareMT.adY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem xgO (D : aO g) (x : M)
    (v w : Qb (𝓡 n) x) :
    D.jW x v w v w = D.jW x w v w v := by
  rw [D.awa, D.ayW, neg_neg]
theorem lUe (D : aO g) (x : M) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ {ι : Type v} [Fintype ι] (b : Qr ι ℝ (Qb (𝓡 n) x)),
      D.aF x = ∑ i, ∑ j, D.jW x (b i) (b j) (b i) (b j) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro ι _ b
  let c := g.orthonormalBasis x
  have htrace (v : Qb (𝓡 n) x) :
      (∑ i, D.jW x (c i) v (c i) v) =
        ∑ i, D.jW x (b i) v (b i) v :=
    bRM (D.a3N x v v) c b
  change (∑ i, ∑ j, D.jW x (c i) (c j) (c i) (c j)) = _
  calc
    _ = ∑ j, ∑ i, D.jW x (b i) (c j) (b i) (c j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => htrace (c j)
    _ = ∑ i, ∑ j, D.jW x (b i) (c j) (b i) (c j) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simpa only [xgO D x] using htrace (b i)
theorem lTS (D : aO g) (x : M)
    (v : Qb (𝓡 n) x) : D.oH x v v = 0 := by
  simp [aO.oH, pow_two]
theorem eu2 (D : aO g) (x : M)
    (v w : Qb (𝓡 n) x) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    D.oH x (a • v) (b • w) = D.oH x v w := by
  unfold aO.oH
  simp only [D.bnX, D.bxr,
    D.bN8, D.bst,
    map_smul, smul_apply, smul_eq_mul]
  have hnum : a * (b * (a * (b * D.jW x v w v w))) =
      (a ^ 2 * b ^ 2) * D.jW x v w v w := by ring
  have hden : (a * (a * g.inner x v v)) * (b * (b * g.inner x w w)) -
      (b * (a * g.inner x v w)) ^ 2 =
        (a ^ 2 * b ^ 2) * (g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2) := by ring
  rw [hnum, hden]
  exact mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hb))
theorem lTR (D : aO g) (x : M) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ {ι : Type v} [Fintype ι] (b : Qr ι ℝ (Qb (𝓡 n) x)),
      D.aF x = ∑ i, ∑ j, D.oH x (b i) (b j) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro ι _ b
  rw [lUe D x b]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j
    rw [lTS]
    have h := D.awa x (b i) (b i) (b i) (b i)
    linarith
  · have hii : g.inner x (b i) (b i) = 1 := b.inner_eq_one i
    have hjj : g.inner x (b j) (b j) = 1 := b.inner_eq_one j
    have xgQ : g.inner x (b i) (b j) = 0 := b.inner_eq_zero hij
    simp [aO.oH, hii, hjj, xgQ]
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
open Filter Set Topology
namespace PoincareMT.adY
private theorem jSz {r : ℝ} (hr : 0 < r) : ‖at7 r‖ = r := by
  rw [cTj]
  simp [ahs, norm_smul, abs_of_pos hr]
private theorem lUL {r : ℝ} (hr : 0 < r) : at7 r ≠ 0 :=
  norm_ne_zero_iff.mp ((jSz hr).trans_ne hr.ne')
private theorem jSA (i j : Fin 3) :
    inner ℝ (ahs i) (ahs j) = if i = j then 1 else 0 := by
  simp [ahs, EuclideanSpace.inner_single_left]
private theorem pCZ (r : ℝ) (i : Fin 3) :
    inner ℝ (at7 r) (ahs i) = r * (if 0 = i then 1 else 0) := by
  rw [cTj, real_inner_smul_left, jSA]
private theorem xie (g₀ : k5) {r : ℝ} (hr : r ≠ 0) :
    Ql ℝ ∞ (fun t =>
      (ai8 g₀ t - anU g₀ t) / t ^ 2) r :=
  ((b2l g₀).contDiffAt.sub
    (ddm g₀).contDiffAt).div
      (contDiffAt_id.pow 2) (pow_ne_zero 2 hr)
private theorem pC0 (g₀ : k5) {r : ℝ} (hr : r ≠ 0) :
    deriv (fun t => (ai8 g₀ t - anU g₀ t) /
      t ^ 2) r =
      ((deriv (ai8 g₀) r - deriv (anU g₀) r) *
        r ^ 2 - (ai8 g₀ r - anU g₀ r) *
          (2 * r)) / (r ^ 2) ^ 2 := by
  have ha := ((b2l g₀).differentiable (by simp) r).hasDerivAt
  have hc := ((ddm g₀).differentiable (by simp) r).hasDerivAt
  simpa only [Pi.div_def, Pi.sub_def, Pi.pow_def, id_eq,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
    ((ha.sub hc).div ((hasDerivAt_id r).pow 2) (pow_ne_zero 2 hr)).deriv
private theorem pC1 (x v w : cZ) :
    fderiv ℝ (fun y : cZ => inner ℝ y w) x v = inner ℝ v w := by
  change fderiv ℝ ((innerSL ℝ).flip w) x v = _
  rw [ContinuousLinearMap.fderiv]
  rfl
private theorem pC2 {f : ℝ → ℝ} {x : cZ}
    (hf : Qj ℝ f ‖x‖) (hx : x ≠ 0) (v z : cZ) :
    fderiv ℝ (fun y : cZ => f ‖y‖ * inner ℝ y v) x z =
      deriv f ‖x‖ * (inner ℝ x z / ‖x‖) * inner ℝ x v +
        f ‖x‖ * inner ℝ z v := by
  erw [fderiv_fun_mul (hf.comp x ((differentiableAt_id (𝕜 := ℝ)).norm ℝ hx))
    (differentiableAt_id.inner ℝ (differentiableAt_const v))]
  simp only [Function.comp_def, id_eq]
  simp only [add_apply, smul_apply, smul_eq_mul,
    jSw hf hx, pC1]
  ring
private theorem pC3 {f : ℝ → ℝ} {x : cZ}
    (hf : Qj ℝ f ‖x‖) (hx : x ≠ 0) (v w z : cZ) :
    fderiv ℝ (fun y : cZ =>
      f ‖y‖ * (inner ℝ y w) ^ 2 * inner ℝ y v) x z =
      deriv f ‖x‖ * (inner ℝ x z / ‖x‖) * (inner ℝ x w) ^ 2 * inner ℝ x v +
        2 * f ‖x‖ * inner ℝ x w * inner ℝ z w * inner ℝ x v +
          f ‖x‖ * (inner ℝ x w) ^ 2 * inner ℝ z v := by
  have hv : Qj ℝ (fun y : cZ => inner ℝ y v) x :=
    differentiableAt_id.inner ℝ (differentiableAt_const v)
  have hw : Qj ℝ (fun y : cZ => inner ℝ y w) x :=
    differentiableAt_id.inner ℝ (differentiableAt_const w)
  have hf' := hf.comp x ((differentiableAt_id (𝕜 := ℝ)).norm ℝ hx)
  erw [fderiv_fun_mul (hf'.mul (hw.pow 2)) hv,
    fderiv_fun_mul hf' (hw.pow 2), fderiv_fun_pow 2 hw]
  simp only [Function.comp_def, Pi.mul_def, Pi.pow_def]
  simp only [add_apply, smul_apply, smul_eq_mul,
    jSw hf hx, pC1,
    Nat.reduceSub, pow_one]
  ring
private theorem pC4 (g₀ : k5) (x : cZ)
    {v w : cZ}
    (h : ∀ z : cZ, g₀.metric.inner x v z = g₀.metric.inner x w z) :
    v = w := by
  by_contra hne
  have hpos := g₀.metric.pos x _ (sub_ne_zero.mpr hne)
  let G : cZ →L[ℝ] cZ →L[ℝ] ℝ := g₀.metric.inner x
  have hz : G v (v - w) = G w (v - w) := h (v - w)
  have hzero : g₀.metric.inner x (v - w) (v - w) = 0 := by
    change G (v - w) (v - w) = 0
    rw [map_sub G, sub_apply, hz, sub_self]
  exact hpos.ne' hzero
private theorem xif (g₀ : k5)
    {r : ℝ} (hr : 0 < r) :
    g₀.connection.connection (fun _ : cZ => ahs 0)
      (at7 r) (ahs 0) =
        (deriv (ai8 g₀) r / (2 * ai8 g₀ r)) •
          ahs 0 := by
  apply pC4 g₀ (at7 r)
  intro z
  rw [gGZ g₀ (lUL hr), jSz hr,
    pC0 g₀ hr.ne', lUM]
  simp [cTj, real_inner_smul_left, ahs,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
  field_simp [hr.ne', (az8 g₀ r).ne']
  ring
private theorem xig (g₀ : k5)
    {r : ℝ} (hr : 0 < r) :
    g₀.connection.connection (fun _ : cZ => ahs 0)
      (at7 r) (ahs 1) =
        (deriv (anU g₀) r /
          (2 * anU g₀ r)) • ahs 1 := by
  apply pC4 g₀ (at7 r)
  intro z
  rw [gGZ g₀ (lUL hr), jSz hr,
    lUM]
  simp [cTj, real_inner_smul_left, ahs,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
  field_simp [hr.ne', (brm g₀ r).ne']
private theorem pC5 (v : cZ) :
    Qk (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞
      (fun x : cZ => (⟨x, v⟩ : Qx (𝓡 3) cZ)) :=
  contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
private theorem xih (v w : cZ) :
    VectorField.mlieBracket (𝓡 3) (fun _ : cZ => v)
      (fun _ : cZ => w) = 0 := by
  unfold VectorField.mlieBracket
  erw [VectorField.mlieBracketWithin_eq_lieBracketWithin,
    VectorField.lieBracketWithin_univ]
  simp [VectorField.lieBracket]
  rfl
private theorem xij (g₀ : k5) {r : ℝ} (hr : 0 < r) :
    g₀.metric.inner (at7 r)
      (g₀.connection.curvature (at7 r) (ahs 0) (ahs 1) (ahs 1))
      (ahs 0) =
      deriv (ai8 g₀) r / (2 * r) -
        deriv (anU g₀) r / r -
        deriv (deriv (anU g₀)) r / 2 -
        ((ai8 g₀ r - anU g₀ r) / r ^ 2 -
          deriv (anU g₀) r / (2 * r)) * r *
            (deriv (ai8 g₀) r / (2 * ai8 g₀ r)) +
        (deriv (anU g₀) r) ^ 2 /
          (4 * anU g₀ r) := by
  let x := at7 r
  let v := ahs 0
  let w := ahs 1
  let b : ℝ → ℝ := fun t =>
    (ai8 g₀ t - anU g₀ t) / t ^ 2
  let d : ℝ → ℝ := fun t => deriv (anU g₀) t / (2 * t)
  let e : ℝ → ℝ := fun t => deriv b t / (2 * t)
  let X := fun _ : cZ => v
  let Y := fun _ : cZ => w
  let W := fun y => g₀.connection.connection Y y w
  let V := fun y => g₀.connection.connection Y y v
  have hx : x ≠ 0 := lUL hr
  have hnorm : ‖x‖ = r := jSz hr
  have hvv : inner ℝ v v = 1 := by dsimp only [v]; rw [jSA, if_pos rfl]
  have hww : inner ℝ w w = 1 := by dsimp only [w]; rw [jSA, if_pos rfl]
  have hvw : inner ℝ v w = 0 := by simp [v, w, jSA]
  have hwv : inner ℝ w v = 0 := by rw [real_inner_comm, hvw]
  have hxv : inner ℝ x v = r := by simp [x, v, pCZ]
  have hxw : inner ℝ x w = 0 := by simp [x, w, pCZ]
  have hb : ContDiffAt ℝ ∞ b ‖x‖ := xie g₀ (norm_ne_zero_iff.mpr hx)
  have hc' := (contDiff_infty_iff_deriv.mp (ddm g₀)).2
  have hd : Qj ℝ d ‖x‖ :=
    (hc'.contDiffAt.div (contDiffAt_const.mul contDiffAt_id)
      (mul_ne_zero (by norm_num) (norm_ne_zero_iff.mpr hx))).differentiableAt (by simp)
  have he : Qj ℝ e ‖x‖ :=
    ((hb.derivWithin (m := ∞) (by simp)).div (contDiffAt_const.mul contDiffAt_id)
      (mul_ne_zero (by norm_num) (norm_ne_zero_iff.mpr hx))).differentiableAt (by simp)
  have hbd : Qj ℝ (fun t => b t - d t) ‖x‖ :=
    (hb.differentiableAt (by simp)).sub hd
  have hS : (fun y => g₀.metric.inner y (W y) v) =ᶠ[𝓝 x]
      (fun y => (b ‖y‖ - d ‖y‖) * inner ℝ y v +
        e ‖y‖ * (inner ℝ y w) ^ 2 * inner ℝ y v) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [show W y = g₀.connection.connection (fun _ => w) y w from rfl,
      gGZ g₀ hy]
    simp only [hwv, hww, mul_zero, add_zero, mul_one, zero_add]
    dsimp only [b, d, e]
    ring
  have hT : (fun y => g₀.metric.inner y (V y) v) =ᶠ[𝓝 x]
      (fun y => d ‖y‖ * inner ℝ y w + e ‖y‖ * (inner ℝ y v) ^ 2 * inner ℝ y w) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [show V y = g₀.connection.connection (fun _ => w) y v from rfl,
      gGZ g₀ hy]
    simp only [hwv, hvw, hvv, mul_zero, mul_one, zero_add]
    dsimp only [b, d, e]
    ring
  have hn := (differentiableAt_id (𝕜 := ℝ) (x := x)).norm ℝ hx
  have hl (z : cZ) :
      Qj ℝ (fun y : cZ => inner ℝ y z) x :=
    differentiableAt_id.inner ℝ (differentiableAt_const z)
  have hSd : fderiv ℝ (fun y => g₀.metric.inner y (W y) v) x v =
      (deriv b r - deriv d r) * r + b r - d r := by
    rw [hS.fderiv_eq]
    erw [fderiv_fun_add ((hbd.comp x hn).mul (hl v))
      (((he.comp x hn).mul ((hl w).pow 2)).mul (hl v))]
    simp only [Function.comp_def, Pi.mul_def, Pi.pow_def, add_apply,
      pC2 hbd hx, pC3 he hx,
      hxv, hxw, hvv, hvw, hnorm]
    rw [deriv_fun_sub (by simpa [hnorm] using hb.differentiableAt (by simp))
      (by simpa [hnorm] using hd)]
    field_simp
    ring
  have hTd : fderiv ℝ (fun y => g₀.metric.inner y (V y) v) x w = d r + e r * r ^ 2 := by
    rw [hT.fderiv_eq]
    erw [fderiv_fun_add ((hd.comp x hn).mul (hl w))
      (((he.comp x hn).mul ((hl v).pow 2)).mul (hl w))]
    simp only [Function.comp_def, Pi.mul_def, Pi.pow_def, add_apply,
      pC2 hd hx, pC3 he hx,
      hxv, hxw, hwv, hww, hnorm]
    ring
  have hX := pC5 v
  have hY := pC5 w
  have hW := g₀.connection.cGl isOpen_univ Y Y
    hY.contMDiffOn hY.contMDiffOn
  have hV := g₀.connection.cGl isOpen_univ X Y
    hX.contMDiffOn hY.contMDiffOn
  have hDW := g₀.connection.cYa X W X
    ((hW.contMDiffAt (x := x) (by simp)).mdifferentiableAt (by simp))
    ((hX x).mdifferentiableAt (by simp))
  have hDV := g₀.connection.cYa Y V X
    ((hV.contMDiffAt (x := x) (by simp)).mdifferentiableAt (by simp))
    ((hX x).mdifferentiableAt (by simp))
  simp only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    NormedSpace.fromTangentSpace] at hDW hDV
  change fderiv ℝ (fun y => g₀.metric.inner y (W y) v) x v =
    g₀.metric.inner x (g₀.connection.connection W x v) v +
      g₀.metric.inner x (W x) (g₀.connection.connection X x v) at hDW
  change fderiv ℝ (fun y => g₀.metric.inner y (V y) v) x w =
    g₀.metric.inner x (g₀.connection.connection V x w) v +
      g₀.metric.inner x (V x) (g₀.connection.connection X x w) at hDV
  rw [hSd, xif g₀ hr] at hDW
  rw [hTd, xig g₀ hr] at hDV
  simp only [map_smul, smul_eq_mul] at hDW hDV
  have hWv : g₀.metric.inner x (W x) v = (b r - d r) * r := by
    rw [hS.eq_of_nhds]
    simp [hxv, hxw, hnorm]
  have hVw : g₀.metric.inner x (V x) w = d r * r := by
    rw [show V x = g₀.connection.connection (fun _ => w) x v from rfl,
      gGZ g₀ hx]
    simp only [hww, hvw, hxv, hxw, hnorm, mul_zero, mul_one, add_zero]
    dsimp only [d]
  rw [hWv] at hDW
  rw [hVw] at hDV
  rw [← aaH.bOc g₀.connection isOpen_univ
    hX.contMDiffOn hY.contMDiffOn hY.contMDiffOn (mem_univ x)]
  change g₀.metric.inner x (g₀.connection.connection W x v -
    g₀.connection.connection V x w -
    g₀.connection.connection Y x (VectorField.mlieBracket (𝓡 3) X Y x)) v = _
  rw [show VectorField.mlieBracket (𝓡 3) X Y x = 0 by
    exact congrFun (xih v w) x, map_zero, sub_zero]
  simp only [map_sub, sub_apply]
  have hd' : deriv d r =
      (deriv (deriv (anU g₀)) r * (2 * r) -
        deriv (anU g₀) r * 2) / (2 * r) ^ 2 := by
    simpa only [d, Pi.div_def, id_eq, mul_one] using
      (((hc'.differentiable (by simp) r).hasDerivAt).div
      ((hasDerivAt_id r).const_mul 2) (mul_ne_zero (by norm_num) hr.ne')).deriv
  have hb' : deriv b r =
      ((deriv (ai8 g₀) r - deriv (anU g₀) r) *
        r ^ 2 - (ai8 g₀ r - anU g₀ r) *
          (2 * r)) / (r ^ 2) ^ 2 := pC0 g₀ hr.ne'
  have halg : (deriv b r - deriv d r) * r + b r - d r -
      deriv (ai8 g₀) r / (2 * ai8 g₀ r) *
        ((b r - d r) * r) -
      (d r + e r * r ^ 2 - deriv (anU g₀) r /
        (2 * anU g₀ r) * (d r * r)) =
      deriv (ai8 g₀) r / (2 * r) -
        deriv (anU g₀) r / r -
        deriv (deriv (anU g₀)) r / 2 -
        (b r - d r) * r *
          (deriv (ai8 g₀) r / (2 * ai8 g₀ r)) +
        (deriv (anU g₀) r) ^ 2 /
          (4 * anU g₀ r) := by
    dsimp only [e]
    rw [hb', hd']
    dsimp only [b, d]
    field_simp [hr.ne', (az8 g₀ r).ne',
      (brm g₀ r).ne']
    ring
  dsimp only [b, d] at halg
  linarith only [hDW, hDV, halg]
theorem xil (g₀ : k5) {r : ℝ} (hr : 0 < r) :
    g₀.connection.oH (at7 r) (ahs 0) (ahs 1) =
      -deriv (deriv (anU g₀)) r /
          (2 * ai8 g₀ r * anU g₀ r) -
        deriv (anU g₀) r /
          (ai8 g₀ r * r * anU g₀ r) +
        (deriv (anU g₀) r) ^ 2 /
          (4 * ai8 g₀ r * (anU g₀ r) ^ 2) +
        deriv (ai8 g₀) r / (2 * (ai8 g₀ r) ^ 2 * r) +
        deriv (ai8 g₀) r * deriv (anU g₀) r /
          (4 * (ai8 g₀ r) ^ 2 * anU g₀ r) := by
  unfold aO.oH aO.jW
  rw [xij g₀ hr, gG1]
  change _ / (ai8 g₀ r * anU g₀ r - 0 ^ 2) = _
  field_simp [hr.ne', (az8 g₀ r).ne',
    (brm g₀ r).ne']
  ring
noncomputable def beb (g₀ : k5) (r : ℝ) : ℝ :=
  deriv (bf5 g₀) r / aEe g₀ r
theorem jSB (g₀ : k5) :
    Qu ℝ ∞ (beb g₀) :=
  ((contDiff_infty_iff_deriv.mp (fWP g₀)).2).div
    (ewQ g₀) (fun r => (bDh g₀ r).ne')
private theorem lUN (g₀ : k5) (r : ℝ) :
    deriv (bf5 g₀) r = Real.sqrt (anU g₀ r) +
      r * (deriv (anU g₀) r /
        (2 * Real.sqrt (anU g₀ r))) := by
  have hc := ((ddm g₀).differentiable (by simp) r).hasDerivAt
  change deriv (fun t => t * Real.sqrt (anU g₀ t)) r = _
  simpa only [Pi.mul_def, id_eq, one_mul] using
    ((hasDerivAt_id r).mul (hc.sqrt (brm g₀ r).ne')).deriv
theorem lUK (g₀ : k5) (r : ℝ) :
    beb g₀ r =
      (2 * anU g₀ r + r * deriv (anU g₀) r) /
        (2 * aEe g₀ r * Real.sqrt (anU g₀ r)) := by
  rw [beb, lUN]
  have hs := Real.sq_sqrt (brm g₀ r).le
  have hs0 := (Real.sqrt_pos.mpr (brm g₀ r)).ne'
  field_simp [(bDh g₀ r).ne', hs0]
  nlinarith only [hs]
private theorem xim (g₀ : k5) (r : ℝ) :
    deriv (deriv (bf5 g₀)) r =
      deriv (anU g₀) r / Real.sqrt (anU g₀ r) +
        r * deriv (deriv (anU g₀)) r /
          (2 * Real.sqrt (anU g₀ r)) -
        r * (deriv (anU g₀) r) ^ 2 /
          (4 * (Real.sqrt (anU g₀ r)) ^ 3) := by
  have hc := ((ddm g₀).differentiable (by simp) r).hasDerivAt
  have hc' := ((contDiff_infty_iff_deriv.mp
    (ddm g₀)).2.differentiable (by simp) r).hasDerivAt
  have hs0 := (Real.sqrt_pos.mpr (brm g₀ r)).ne'
  have hs := hc.sqrt (brm g₀ r).ne'
  have h := (hs.add ((hasDerivAt_id r).mul (hc'.div (hs.const_mul 2)
    (mul_ne_zero (by norm_num) hs0)))).deriv
  have he : deriv (bf5 g₀) = fun t =>
      Real.sqrt (anU g₀ t) + t *
        (deriv (anU g₀) t /
          (2 * Real.sqrt (anU g₀ t))) := funext (lUN g₀)
  rw [he]
  simp only [Pi.mul_def, Pi.div_def, Pi.add_def, id_eq, one_mul] at h
  rw [h]
  field_simp [hs0]
  ring
private theorem xio (g₀ : k5) (r : ℝ) :
    deriv (aEe g₀) r =
      deriv (ai8 g₀) r / (2 * aEe g₀ r) :=
  (((b2l g₀).differentiable (by simp) r).hasDerivAt.sqrt
    (az8 g₀ r).ne').deriv
private theorem xip (g₀ : k5) (r : ℝ) :
    deriv (beb g₀) r =
      (deriv (deriv (bf5 g₀)) r * aEe g₀ r -
        deriv (bf5 g₀) r *
          (deriv (ai8 g₀) r / (2 * aEe g₀ r))) /
            (aEe g₀ r) ^ 2 := by
  have hp := ((contDiff_infty_iff_deriv.mp
    (fWP g₀)).2.differentiable (by simp) r).hasDerivAt
  have hl := ((ewQ g₀).differentiable (by simp) r).hasDerivAt
  change deriv (fun t => deriv (bf5 g₀) t / aEe g₀ t) r = _
  simpa only [Pi.div_def, xio] using
    (hp.div hl (bDh g₀ r).ne').deriv
theorem lUO (g₀ : k5)
    {r : ℝ} (hr : 0 < r) :
    g₀.connection.oH (at7 r) (ahs 0) (ahs 1) =
      -deriv (beb g₀) r / (aEe g₀ r * bf5 g₀ r) := by
  rw [xil g₀ hr, xip,
    xim, lUN]
  have hl0 := (bDh g₀ r).ne'
  have hs0 := (Real.sqrt_pos.mpr (brm g₀ r)).ne'
  have hl2 : (aEe g₀ r) ^ 2 = ai8 g₀ r :=
    Real.sq_sqrt (az8 g₀ r).le
  have hs2 := Real.sq_sqrt (brm g₀ r).le
  dsimp only [bf5]
  generalize afdB : Real.sqrt (anU g₀ r) = s at *
  generalize afdC : aEe g₀ r = l at *
  rw [← hl2, ← hs2]
  field_simp [hr.ne', hl0, hs0]
  ring
theorem pC6 (g₀ : k5)
    {r : ℝ} (hr : 0 < r) : deriv (beb g₀) r ≤ 0 := by
  have hK : 0 ≤ g₀.connection.oH (at7 r)
      (ahs 0) (ahs 1) := by
    unfold aO.oH
    apply div_nonneg (g₀.bk5 _ _ _)
    rw [gG1]
    change 0 ≤ ai8 g₀ r * anU g₀ r - 0 ^ 2
    have ha := az8 g₀ r
    have hc := brm g₀ r
    simpa only [zero_pow (by norm_num : 2 ≠ 0), sub_zero] using mul_nonneg ha.le hc.le
  rw [lUO g₀ hr] at hK
  have hden := mul_pos (bDh g₀ r) (eUG g₀ hr)
  have h := (le_div_iff₀ hden).mp hK
  linarith only [h]
theorem pC7 (g₀ : k5) :
    AntitoneOn (beb g₀) (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (jSB g₀).continuous.continuousOn
    ((jSB g₀).differentiable (by simp)).differentiableOn
  intro r hr
  exact pC6 g₀ (by simpa only [interior_Ioi, mem_Ioi] using hr)
theorem pC8 (g₀ : k5) {r : ℝ} (hr : 0 < r) :
    0 ≤ beb g₀ r := by
  by_contra h
  have hq : beb g₀ r < 0 := lt_of_not_ge h
  let H : ℝ → ℝ := fun t => bf5 g₀ t -
    beb g₀ r * acJ g₀ t
  have hd (t : ℝ) : Qg H
      (aEe g₀ t * (beb g₀ t - beb g₀ r)) t := by
    have hp := ((fWP g₀).differentiable (by simp) t).hasDerivAt
    apply (hp.sub ((bGj g₀ t).const_mul
      (beb g₀ r))).congr_deriv
    dsimp only [beb]
    field_simp [(bDh g₀ t).ne']
  have hanti : AntitoneOn H (Ici r) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici r)
      (((fWP g₀).continuous.sub
        ((bGb g₀).continuous.const_mul _)).continuousOn)
      (fun t _ => (hd t).hasDerivWithinAt)
    intro t ht
    have hrt : r < t := by simpa only [interior_Ici, mem_Ioi] using ht
    apply mul_nonpos_of_nonneg_of_nonpos (bDh g₀ t).le
    exact sub_nonpos.mpr (pC7 g₀ hr (hr.trans hrt) hrt.le)
  obtain ⟨t, hrt, ht⟩ := Filter.exists_lt_of_tendsto_atTop
    (gGj g₀) r
    (acJ g₀ r + bf5 g₀ r / (-beb g₀ r))
  have hbound := hanti (show r ∈ Ici r by simp) hrt hrt
  have hp := eUG g₀ (hr.trans_le hrt)
  have hneg : bf5 g₀ r <
      (-beb g₀ r) * (acJ g₀ t - acJ g₀ r) := by
    apply (div_lt_iff₀' (neg_pos.mpr hq)).mp
    linarith only [ht]
  dsimp only [H] at hbound
  nlinarith only [hp, hbound, hneg]
theorem pCG (g₀ : k5) :
    MonotoneOn (bf5 g₀) (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fWP g₀).continuous.continuousOn
    ((fWP g₀).differentiable (by simp)).differentiableOn
  intro r hr
  have h := pC8 g₀ (by simpa only [interior_Ici, mem_Ioi] using hr)
  change 0 ≤ deriv (bf5 g₀) r / aEe g₀ r at h
  simpa only [zero_mul] using (le_div_iff₀ (bDh g₀ r)).mp h
theorem xiq (g₀ : k5)
    {r : ℝ} (hr : 0 < r) : (beb g₀ r) ^ 2 ≤ 1 := by
  rw [lUK, div_pow]
  have he : (2 * aEe g₀ r * Real.sqrt (anU g₀ r)) ^ 2 =
      4 * ai8 g₀ r * anU g₀ r := by
    rw [mul_pow, mul_pow, show (aEe g₀ r) ^ 2 = ai8 g₀ r from
      Real.sq_sqrt (az8 g₀ r).le,
      Real.sq_sqrt (brm g₀ r).le]
    norm_num
  rw [he]
  have hden : 0 < 4 * ai8 g₀ r * anU g₀ r :=
    mul_pos (mul_pos (by norm_num) (az8 g₀ r))
      (brm g₀ r)
  exact (div_le_one hden).mpr (xhR g₀ hr)
private theorem xir (g₀ : k5) (x : cZ)
    (u v : cZ) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    g₀.connection.oH x (a • u) (b • v) =
      g₀.connection.oH x u v := by
  obtain ⟨A, hA⟩ := (aaH.isSmoothCovariantTensor_riemannEvaluation g₀.connection).1 x
  have jg := A.map_smul_univ ![a, b, a, b] ![u, v, u, v]
  have he : (fun i : Fin 4 => ![a, b, a, b] i • ![u, v, u, v] i) =
      ![a • u, b • v, a • u, b • v] := by
    funext i
    fin_cases i <;> rfl
  rw [he] at jg
  simp only [← hA, aO.wX, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_succ,
    Fin.prod_univ_succ, Fin.prod_univ_zero,
    smul_eq_mul, mul_one] at jg
  have hnum : g₀.connection.jW x (a • u) (b • v) (a • u) (b • v) =
      (a ^ 2 * b ^ 2) * g₀.connection.jW x u v u v := by
    rw [jg]
    ring
  have hden : g₀.metric.inner x (a • u) (a • u) *
      g₀.metric.inner x (b • v) (b • v) -
        (g₀.metric.inner x (a • u) (b • v)) ^ 2 =
      (a ^ 2 * b ^ 2) *
        (g₀.metric.inner x u u * g₀.metric.inner x v v - (g₀.metric.inner x u v) ^ 2) := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  unfold aO.oH
  rw [hnum, hden]
  exact mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hb))
private theorem xis (g₀ : k5) (r : ℝ) :
    aO.afl g₀.metric (at7 r)
      ((aEe g₀ r)⁻¹ • ahs 0)
      ((Real.sqrt (anU g₀ r))⁻¹ • ahs 1) := by
  have ha : (aEe g₀ r) ^ 2 = ai8 g₀ r :=
    Real.sq_sqrt (az8 g₀ r).le
  have hc := Real.sq_sqrt (brm g₀ r).le
  have ha0 := (bDh g₀ r).ne'
  have hc0 := (Real.sqrt_pos.mpr (brm g₀ r)).ne'
  unfold aO.afl
  simp only [map_smul, smul_apply, smul_eq_mul, gG1, mul_zero]
  change (aEe g₀ r)⁻¹ * ((aEe g₀ r)⁻¹ * ai8 g₀ r) = 1 ∧
    (Real.sqrt (anU g₀ r))⁻¹ *
      ((Real.sqrt (anU g₀ r))⁻¹ * anU g₀ r) = 1 ∧
        True
  constructor
  · rw [← ha]
    field_simp
  constructor
  · generalize hs : Real.sqrt (anU g₀ r) = s at *
    rw [← hc]
    field_simp
  · trivial
private theorem xit (g₀ : k5) :
    ∃ e : ℝ, 0 < e ∧ ∀ r ∈ Ioo 0 e,
      g₀.connection.oH (at7 r) (ahs 0) (ahs 1) =
        (1 / 4 : ℝ) := by
  obtain ⟨R, hR, htip⟩ := g₀.gEB
  have iJ : ∀ᶠ r in 𝓝 (0 : ℝ), acJ g₀ r < R :=
    (bGb g₀).continuous.continuousAt.eventually
      (gt_mem_nhds (by simpa only [aXq] using hR))
  obtain ⟨e, he, cQ⟩ := Metric.eventually_nhds_iff.mp iJ
  refine ⟨e, he, ?_⟩
  intro r hr
  have hdist := lUP g₀ hr.1.le
  have hzero : at7 0 = 0 := by simp [cTj]
  have hin : at7 r ∈ g₀.metric.ball 0 R := by
    change g₀.metric.edist 0 (at7 r) < ENNReal.ofReal R
    rw [hzero, aXq, sub_zero] at hdist
    apply hdist.trans_lt
    exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr
      (cQ (by simpa [Real.dist_eq, abs_of_pos hr.1] using hr.2))
  have hk := htip (at7 r) hin _ _ (xis g₀ r)
  rw [xir g₀ _ _ _ (inv_ne_zero (bDh g₀ r).ne')
    (inv_ne_zero (Real.sqrt_pos.mpr (brm g₀ r)).ne')] at hk
  exact hk
theorem pC9 (g₀ : k5) {r : ℝ} (hr : 0 < r) :
    beb g₀ r < 1 := by
  obtain ⟨e, he, htip⟩ := xit g₀
  have hneg (t : ℝ) (ht : t ∈ Ioo 0 e) : deriv (beb g₀) t < 0 := by
    have hk := htip t ht
    rw [lUO g₀ ht.1] at hk
    have hden := mul_pos (bDh g₀ t) (eUG g₀ ht.1)
    have hn : 0 < -deriv (beb g₀) t :=
      (div_pos_iff_of_pos_right hden).mp (by rw [hk]; norm_num)
    linarith only [hn]
  have hstrict : StrictAntiOn (beb g₀) (Ioo 0 e) :=
    strictAntiOn_of_deriv_neg (convex_Ioo 0 e)
      (jSB g₀).continuous.continuousOn
      (fun t ht => hneg t (by simpa only [interior_Ioo] using ht))
  let t := min r e / 2
  let s := t / 2
  have ht0 : 0 < t := by dsimp only [t]; positivity
  have htr : t < r := by dsimp only [t]; nlinarith only [min_le_left r e, hr]
  have hte : t < e := by dsimp only [t]; nlinarith only [min_le_right r e, he]
  have hs0 : 0 < s := half_pos ht0
  have hst : s < t := by dsimp only [s]; linarith only [ht0]
  have hqs : beb g₀ s ≤ 1 := by
    have hsq := xiq g₀ hs0
    nlinarith only [hsq, sq_nonneg (beb g₀ s - 1)]
  exact (pC7 g₀ ht0 hr htr.le).trans_lt
    ((hstrict ⟨hs0, hst.trans hte⟩ ⟨ht0, hte⟩ hst).trans_le hqs)
theorem xiu (g₀ : k5)
    {r : ℝ} (hr : 0 < r) :
    0 < g₀.connection.oH (at7 r) (ahs 1) (ahs 2) := by
  have hq0 := pC8 g₀ hr
  have hq1 := pC9 g₀ hr
  have hq : (beb g₀ r) ^ 2 < 1 := by nlinarith only [hq0, hq1]
  rw [lUK, div_pow] at hq
  have he : (2 * aEe g₀ r * Real.sqrt (anU g₀ r)) ^ 2 =
      4 * ai8 g₀ r * anU g₀ r := by
    rw [mul_pow, mul_pow, show (aEe g₀ r) ^ 2 = ai8 g₀ r from
      Real.sq_sqrt (az8 g₀ r).le,
      Real.sq_sqrt (brm g₀ r).le]
    norm_num
  rw [he] at hq
  have ha := az8 g₀ r
  have hc := brm g₀ r
  have hden : 0 < 4 * ai8 g₀ r * anU g₀ r := by
    positivity
  have hnum := (div_lt_one hden).mp hq
  rw [lUD g₀ hr]
  exact div_pos (sub_pos.mpr hnum) (by positivity)
end PoincareMT.adY
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
open MeasureTheory
namespace PoincareMT.adY
theorem xjh (g₀ : k5)
    {gamma : ℝ → cZ}
    (kN : Qk 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma) (hzero : gamma 0 = 0) :
    ENNReal.ofReal (acJ g₀ ‖gamma 1‖) ≤
      g₀.metric.pathELength gamma 0 1 := by
  let Z : Set ℝ := Set.Icc 0 1 ∩ gamma ⁻¹' {0}
  have hcompact : Qo Z :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage kN.continuous)
  have hZ : Z.Nonempty := ⟨0, ⟨⟨le_rfl, zero_le_one⟩, hzero⟩⟩
  obtain ⟨a, ha, hmax⟩ := hcompact.exists_isGreatest hZ
  have ha0 : 0 ≤ a := ha.1.1
  have ha1 : a ≤ 1 := ha.1.2
  have hga : gamma a = 0 := ha.2
  have aHg : ∀ t ∈ Set.Ioo a 1, gamma t ≠ 0 := by
    intro t ht heq
    have hta : t ≤ a := hmax ⟨⟨ha0.trans ht.1.le, ht.2.le⟩, heq⟩
    exact (not_lt_of_ge hta) ht.1
  have hdiff : Differentiable ℝ gamma := kN.contDiff.differentiable one_ne_zero
  have hbound := norm_sub_le_integral_of_norm_deriv_le_of_le ha1
    (((bGb g₀).continuous.comp kN.continuous.norm).continuousOn)
    (show DifferentiableOn ℝ (fun t => acJ g₀ ‖gamma t‖)
        (Set.Ioo a 1) from fun t ht =>
      (fUL g₀ (hdiff t).hasDerivAt (aHg t ht)).differentiableAt
        |>.differentiableWithinAt)
    (Filter.Eventually.of_forall fun t ht =>
      pDv g₀ (hdiff t) (aHg t ht))
    ((pDw g₀.metric kN).intervalIntegrable a 1)
  have hnonneg : 0 ≤ acJ g₀ ‖gamma 1‖ := by
    simpa only [aXq] using
      (aRr g₀).monotone (norm_nonneg (gamma 1))
  simp only [Function.comp_apply, hga, norm_zero, aXq, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg hnonneg] at hbound
  calc
    _ ≤ ENNReal.ofReal (∫ t in a..1, dcQ g₀.metric gamma t) :=
      ENNReal.ofReal_le_ofReal hbound
    _ = g₀.metric.pathELength gamma a 1 :=
      (iqO g₀.metric kN ha1).symm
    _ ≤ g₀.metric.pathELength gamma 0 1 := by
      let : Bundle.RiemannianBundle
          (Qb (𝓡 3) : cZ → Type _) :=
        ⟨g₀.metric.toRiemannianMetric⟩
      exact Manifold.pathELength_mono ha0 le_rfl
theorem xji (g₀ : k5) (x : cZ) :
    ENNReal.ofReal (acJ g₀ ‖x‖) ≤ g₀.metric.edist 0 x := by
  by_contra h
  have hlt := lt_of_not_ge h
  let : Bundle.RiemannianBundle
      (Qb (𝓡 3) : cZ → Type _) :=
    ⟨g₀.metric.toRiemannianMetric⟩
  obtain ⟨gamma, hzero, hx, kN, hlen, _, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hlt zero_lt_one
  have nW := xjh g₀ kN hzero
  rw [hx] at nW
  exact (not_lt_of_ge nW) hlen
theorem pDx (g₀ : k5)
    (u : cZ) (hu : ‖u‖ = 1) (t : ℝ) :
    g₀.metric.inner (t • u) u u = ai8 g₀ t := by
  obtain ⟨L, hdet, hLu⟩ := lU1 u hu
  have hp : L (at7 t) = t • u := by rw [cTj, map_smul, hLu]
  have h := lU2 g₀ L hdet
    (at7 t) (ahs 0) (ahs 0)
  rw [hp, hLu] at h
  exact h
theorem pDy (g₀ : k5)
    (u : cZ) (hu : ‖u‖ = 1) (t : ℝ) :
    dcQ g₀.metric (fun s : ℝ => s • u) t = aEe g₀ t := by
  have hd : Qg (fun s : ℝ => s • u) u t := by
    convert! (hasDerivAt_id t).smul_const u using 1
    simp
  have hm : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => s • u) t 1 = u := by
    rw [mfderiv_eq_fderiv]
    exact hd.deriv
  unfold dcQ RiemannianMetric.cV
  rw [hm, pDx g₀ u hu]
  rfl
theorem xjj (g₀ : k5) (x : cZ) :
    g₀.metric.edist 0 x ≤ ENNReal.ofReal (acJ g₀ ‖x‖) := by
  let : Bundle.RiemannianBundle
      (Qb (𝓡 3) : cZ → Type _) :=
    ⟨g₀.metric.toRiemannianMetric⟩
  by_cases hx : x = 0
  · subst x
    change Manifold.riemannianEDist (𝓡 3) 0 0 ≤ _
    rw [Manifold.riemannianEDist_self]
    exact bot_le
  let u : cZ := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.mpr hx]
  have kN : Qk 𝓘(ℝ, ℝ) (𝓡 3) 1 (fun t : ℝ => t • u) :=
    (contDiff_id.smul contDiff_const).contMDiff
  have arW : ‖x‖ • u = x := by simp [u, smul_smul, norm_ne_zero_iff.mpr hx]
  have hle : g₀.metric.edist 0 x ≤
      g₀.metric.pathELength (fun t : ℝ => t • u) 0 ‖x‖ :=
    Manifold.riemannianEDist_le_pathELength kN.contMDiffOn
      (zero_smul ℝ u) arW (norm_nonneg x)
  apply hle.trans_eq
  rw [iqO g₀.metric kN (norm_nonneg x)]
  simp_rw [pDy g₀ u hu]
  rfl
theorem cht (g₀ : k5) (x : cZ) :
    g₀.metric.edist 0 x = ENNReal.ofReal (acJ g₀ ‖x‖) :=
  le_antisymm (xjj g₀ x) (xji g₀ x)
end PoincareMT.adY
end
section
open scoped RealInnerProductSpace
namespace PoincareMT.adY
theorem lLK (g₀ : k5)
    {x v : cZ} (hx : x ≠ 0)
    (d7 : g₀.metric.inner x v v = 1)
    (ads : aEe g₀ ‖x‖ * inner ℝ (‖x‖⁻¹ • x) v = 1) :
    v = (aEe g₀ ‖x‖)⁻¹ • (‖x‖⁻¹ • x) := by
  let u := ‖x‖⁻¹ • x
  let alpha := inner ℝ u v
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.mpr hx]
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hvu : inner ℝ v u = alpha := (real_inner_comm v u).symm
  have aVp : inner ℝ (v - alpha • u) (v - alpha • u) =
      inner ℝ v v - alpha ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, huu, mul_one, hvu]
    dsimp only [alpha]
    ring
  have lgL : (aEe g₀ ‖x‖) ^ 2 = ai8 g₀ ‖x‖ :=
    Real.sq_sqrt (az8 g₀ ‖x‖).le
  have afdD : ai8 g₀ ‖x‖ * alpha ^ 2 = 1 := by
    have h := congrArg (fun s : ℝ => s ^ 2) ads
    simpa only [mul_pow, lgL, one_pow] using h
  have oA := iuF g₀ x hx v v
  have hzero : anU g₀ ‖x‖ *
      inner ℝ (v - alpha • u) (v - alpha • u) = 0 := by
    rw [aVp]
    change g₀.metric.inner x v v = anU g₀ ‖x‖ * inner ℝ v v +
      (ai8 g₀ ‖x‖ - anU g₀ ‖x‖) * alpha * alpha
      at oA
    nlinarith
  have hw : v - alpha • u = 0 := inner_self_eq_zero.mp
    ((mul_eq_zero.mp hzero).resolve_left (brm g₀ ‖x‖).ne')
  have aal : alpha = (aEe g₀ ‖x‖)⁻¹ := by
    apply mul_left_cancel₀ (bDh g₀ ‖x‖).ne'
    rw [mul_inv_cancel₀ (bDh g₀ ‖x‖).ne']
    exact ads
  simpa only [aal] using sub_eq_zero.mp hw
end PoincareMT.adY
end
section
open scoped ContDiff Topology
open Filter
namespace PoincareMT.adY
theorem xjm (g₀ : k5) (r : ℝ) :
    ai8 g₀ (-r) = ai8 g₀ r := by
  obtain ⟨L, hdet, hL⟩ := lU1 (-ahs 0) (by simp [ahs])
  have hp : L (at7 r) = at7 (-r) := by
    rw [cTj, map_smul, hL, cTj]
    simp
  have h := lU2 g₀ L hdet
    (at7 r) (ahs 0) (ahs 0)
  rw [hp, hL] at h
  let B : cZ →L[ℝ] cZ →L[ℝ] ℝ :=
    g₀.metric.inner (at7 (-r))
  change B (-ahs 0) (-ahs 0) = ai8 g₀ r at h
  change B (ahs 0) (ahs 0) = ai8 g₀ r
  simpa only [map_neg, neg_apply, neg_neg] using h
theorem xjn (g₀ : k5) (r : ℝ) :
    aEe g₀ (-r) = aEe g₀ r := by
  simp only [aEe, xjm]
theorem xjo (g₀ : k5) (r : ℝ) :
    acJ g₀ (-r) = -acJ g₀ r := by
  have h := intervalIntegral.integral_comp_neg (f := aEe g₀) (a := 0) (b := r)
  simp only [xjn, neg_zero] at h
  unfold acJ
  rw [intervalIntegral.integral_symm (-r) 0, ← h]
theorem xjp (g₀ : k5) :
    Tendsto (acJ g₀) atBot atBot := by
  have h := tendsto_neg_atTop_atBot.comp
    ((gGj g₀).comp tendsto_neg_atBot_atTop)
  simpa only [Function.comp_def, xjo, neg_neg] using h
theorem lRH (g₀ : k5) :
    Function.Surjective (acJ g₀) :=
  (bGb g₀).continuous.surjective
    (gGj g₀) (xjp g₀)
noncomputable def aAl (g₀ : k5) : ℝ ≃o ℝ :=
  (aRr g₀).orderIsoOfSurjective
    (acJ g₀) (lRH g₀)
noncomputable def auy (g₀ : k5) : ℝ → ℝ :=
  (aAl g₀).symm
theorem dTW (g₀ : k5) (r : ℝ) :
    auy g₀ (acJ g₀ r) = r :=
  (aAl g₀).symm_apply_apply r
theorem cS0 (g₀ : k5) (s : ℝ) :
    acJ g₀ (auy g₀ s) = s :=
  (aAl g₀).apply_symm_apply s
theorem gET (g₀ : k5) :
    auy g₀ 0 = 0 := by
  simpa only [aXq] using dTW g₀ 0
theorem fmG (g₀ : k5) :
    StrictMono (auy g₀) :=
  (aAl g₀).symm.strictMono
theorem bPU (g₀ : k5) (s : ℝ) :
    0 < auy g₀ s ↔ 0 < s := by
  simpa only [gET] using
    (fmG g₀).lt_iff_lt (a := 0) (b := s)
theorem gES (g₀ : k5) :
    Qu ℝ ∞ (auy g₀) :=
  (aAl g₀).toHomeomorph.contDiff_symm_deriv
    (fun r => (bDh g₀ r).ne') (bGj g₀)
    (bGb g₀)
theorem lLH (g₀ : k5) (s : ℝ) :
    Qg (auy g₀)
      (aEe g₀ (auy g₀ s))⁻¹ s :=
  (bGj g₀ (auy g₀ s)).of_local_left_inverse
    (gES g₀).continuous.continuousAt
    (bDh g₀ _).ne'
    (Filter.Eventually.of_forall (cS0 g₀))
end PoincareMT.adY
end
section
open Set Topology Poincare.Gluing
open scoped Manifold ContDiff
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ}
noncomputable def dc5 (e : ahQ g)
    {L : ℝ} (hL : 1 < L) (i : Bool) : cZ → bJv e hL := by
  let := bP4 e hL
  exact adN.aeT (fun _ : Bool => bjs e (L + 1))
    (fun _ => bMA e (show 0 ≤ L + 1 by linarith))
    (i := i) ((bGg e hL).include i)
theorem lQK (e : ahQ g)
    {L : ℝ} (hL : 1 < L) (i : Bool) (x : bAY e L) :
    dc5 e hL i (x : cZ) =
      (bGg e hL).include i x := by
  let := bP4 e hL
  exact adN.a6H
    (fun _ : Bool => bjs e (L + 1))
    (fun _ => bMA e (show 0 ≤ L + 1 by linarith))
    (i := i) ((bGg e hL).include i) x
theorem jQy (e : ahQ g)
    {L : ℝ} (hL : 1 < L) (i : Bool) :
    Qh (𝓡 3) (𝓡 3) ∞ (dc5 e hL i)
      (bjs e (L + 1)) := by
  let := bP4 e hL
  let := bTW e hL
  exact adN.caY
    (fun _ : Bool => bjs e (L + 1))
    (fun _ => bMA e (show 0 ≤ L + 1 by linarith))
    (i := i)
    (pwW e hL i).contMDiff
theorem pw9 (e : ahQ g)
    {L : ℝ} (hL : 1 < L) (i : Bool) :
    let := bTW e hL
    ∀ x : bAY e L,
      mfderiv (𝓡 3) (𝓡 3) (dc5 e hL i) (x : cZ) =
        mfderiv (𝓡 3) (𝓡 3) ((bGg e hL).include i) x := by
  let := bP4 e hL
  let := bTW e hL
  dsimp only
  intro x
  exact adN.cRn
    (fun _ : Bool => bjs e (L + 1))
    (fun _ => bMA e (show 0 ≤ L + 1 by linarith)) (i := i) x
    ((pwW e hL i).contMDiff x)
set_option backward.isDefEq.respectTransparency false in
theorem lQq (e : ahQ g)
    {L : ℝ} (hL : 1 < L) (i : Bool) {x : cZ}
    (hx : x ∈ bjs e (L + 1)) (u v : Qb (𝓡 3) x) :
    g.inner x u v = (dEC e hL).inner (dc5 e hL i x)
      (mfderiv (𝓡 3) (𝓡 3) (dc5 e hL i) x u)
      (mfderiv (𝓡 3) (𝓡 3) (dc5 e hL i) x v) := by
  let := bP4 e hL
  let := bTW e hL
  let := dEE e hL
  let p : bAY e L := ⟨x, hx⟩
  have hp := w02 e hL i p u v
  rw [eT1
    (bMA e (show 0 ≤ L + 1 by linarith)) p] at hp
  change g.inner x u v = _ at hp
  rw [show x = (p : cZ) from rfl,
    lQK, pw9]
  exact hp
theorem pwU (e : ahQ g)
    {L : ℝ} (hL : 1 < L) (q : bJv e hL) :
    ∃ (i : Bool) (x : cZ), x ∈ bjs e (L + 1) ∧
      dc5 e hL i x = q := by
  induction q using Quotient.inductionOn with
  | h a =>
    rcases a with ⟨i, x⟩
    exact ⟨i, x, x.property, lQK e hL i x⟩
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.d9
variable {M : Type u} {X : Type v} [Qc M] [Qc X]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qe (Qa ℝ (Fin 3)) X]
  [Qd (𝓡 3) ∞ M] [Qd (𝓡 3) ∞ X]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 X} (N : d9 g)
noncomputable def flX (e : Qw M X)
    (hf : Qh (𝓡 3) (𝓡 3) ∞ e e.source)
    (hi : Qh (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    {epsilon c r : ℝ} (hepsilon : 0 < epsilon) (bSG : epsilon < 1 / 2)
    (hdom : Ioo (-epsilon⁻¹ + c) (epsilon⁻¹ + c) ⊆
      Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (hsource : N.region (-epsilon⁻¹ + c) (epsilon⁻¹ + c) ⊆ e.source)
    (D : aO h) (q₀ : aZ) (hr : 0 < r)
    (hscalar : 0 < D.aF (e (N.cO (q₀, c))))
    (jg : r = D.aF (e (N.cO (q₀, c))) ^ (-1 / 2 : ℝ))
    (lZ : acF epsilon 0 (fun z v w => r⁻¹ ^ 2 *
      oP h (fun z => e (N.cO (z.1, z.2 + c))) z v w)) :
    d9 h := by
  let V := e '' N.region (-epsilon⁻¹ + c) (epsilon⁻¹ + c)
  let coordinate := (N.wS5 hdom).trans (N.wS6 e hsource)
  let aMl : e8 → X := fun z => e (N.cO (z.1, z.2 + c))
  let inverse : X → e8 := fun x =>
    ((N.dD (e.symm x)).1, (N.dD (e.symm x)).2 - c)
  have hinv (x : X) (hx : x ∈ V) :
      e.symm x ∈ N.region (-epsilon⁻¹ + c) (epsilon⁻¹ + c) := by
    obtain ⟨y, hy, rfl⟩ := hx
    simpa only [e.left_inv (hsource hy)] using hy
  have htarget : V ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hsource hx)
  have yQ : Qh (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ inverse V := by
    have hN : Qh (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (N.dD ∘ e.symm) V :=
      N.afX.comp (hi.mono htarget) (fun x hx => (hinv x hx).1)
    have ht : Qk ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun z : e8 => (z.1, z.2 - c)) :=
      contMDiff_fst.prodMk (contMDiff_snd.sub contMDiff_const)
    have htU : Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun z : e8 => (z.1, z.2 - c)) univ := ht.contMDiffOn
    exact htU.comp hN (fun _ _ => mem_univ _)
  have hzero : (0 : ℝ) ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr hepsilon), inv_pos.mpr hepsilon⟩
  refine {
    epsilon := epsilon
    epsilon_pos := hepsilon
    aiJ := bSG
    scale := r
    iO := hr
    center := e (N.cO (q₀, c))
    connection := D
    aiy := hscalar
    aye := jg
    carrier := V
    rO := e.isOpen_image_of_subset_source (N.cuS _ _) hsource
    coordinate := coordinate
    cO := aMl
    cO_eq := fun _ => rfl
    acz := hf.comp (N.wS7 hdom)
      (fun _ hz => hsource (N.jPI hdom hz.2))
    dD := inverse
    aa3 := ?_
    dD_left := ?_
    dD_right := ?_
    afX := yQ
    lK := e '' (N.cO '' (univ ×ˢ ({c} : Set ℝ)))
    amF := ?_
    aay := ⟨N.cO (q₀, c),
      ⟨(q₀, c), ⟨mem_univ _, rfl⟩, rfl⟩, rfl⟩
    abQ := ?_
    aj0 := ⟨lZ⟩
  }
  · intro x hx
    refine ⟨mem_univ _, ?_, ?_⟩ <;>
      dsimp only [inverse] <;> linarith [(hinv x hx).2.1, (hinv x hx).2.2]
  · intro z
    change ((N.dD (e.symm (e (N.cO (z.1, (z.2 : ℝ) + c))))).1,
      (N.dD (e.symm (e (N.cO (z.1, (z.2 : ℝ) + c))))).2 - c) = _
    rw [e.left_inv (hsource (N.jPI hdom
        (z := (z.1, (z.2 : ℝ))) z.2.property)),
      N.cnq
        (hdom ⟨by linarith [z.2.property.1], by linarith [z.2.property.2]⟩)]
    simp only [add_sub_cancel_right]
  · intro x hx
    apply Subtype.ext
    change e (N.cO ((N.dD (e.symm x)).1,
      (N.dD (e.symm x)).2 - c + c)) = x
    rw [sub_add_cancel, N.aif (hinv x hx).1]
    exact e.right_inv (htarget hx)
  · ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨(z.1, 0), ⟨mem_univ _, rfl⟩, ?_⟩
      have hz' : z.2 = c := hz.2
      simp only [aMl, zero_add, ← hz']
    · rintro ⟨z, hz, rfl⟩
      refine ⟨N.cO (z.1, c), ⟨(z.1, c), ⟨mem_univ _, rfl⟩, rfl⟩, ?_⟩
      have hz' : z.2 = 0 := hz.2
      simp only [aMl, hz', zero_add]
  · rintro _ ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨N.cO z, ?_, rfl⟩
    have hz' : z.2 = c := hz.2
    simpa only [zero_add, ← hz'] using
      N.jPI hdom (z := (z.1, 0)) hzero
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
theorem wSy
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ tau : ℝ, 0 < tau ∧ ∃ eta : ℝ, 0 < eta ∧
      ∀ (delta : ℝ), 0 < delta → delta ≤ epsilon →
      ∀ (B : abl), akJ delta B →
      (∀ (q : aZ) (s : ℝ), s ∈ Ioo (-delta⁻¹) delta⁻¹ →
        ∀ j ≤ Nat.floor epsilon⁻¹, ∀ a b : Fin 3,
          ‖iteratedFDeriv ℝ j (fun y =>
            vh B (chartAt E₂ q) y a b -
              ab6 0 (chartAt E₂ q) y a b) (0, s)‖ ≤ tau) →
      ∀ beta : ℝ, |beta - 1| ≤ eta →
      acF epsilon 0 (fun z v w => beta *
        cS8 (epsilon⁻¹ - delta⁻¹) B z v w) := by
  let m : ℕ := Nat.floor epsilon⁻¹
  obtain ⟨G, hG, a99⟩ := jPH 0 m
  obtain ⟨C, hC, ewp⟩ := psB m
  let sigma : ℝ := epsilon / (2 * (C + 1))
  have oO : 0 < sigma := div_pos hepsilon (by positivity)
  have heq : 2 * (C + 1) * sigma = epsilon := by
    dsimp [sigma]
    field_simp [show C + 1 ≠ 0 by positivity]
  have aek : 4 * (C + 1) ^ 2 * sigma ^ 2 = epsilon ^ 2 := by
    calc
      _ = (2 * (C + 1) * sigma) ^ 2 := by ring
      _ = _ := by rw [heq]
  have hstrict : C * sigma ^ 2 < epsilon ^ 2 := by
    have abo : C < 4 * (C + 1) ^ 2 := by nlinarith [sq_nonneg C]
    exact (mul_lt_mul_of_pos_right abo (sq_pos_of_pos oO)).trans_eq aek
  let tau : ℝ := sigma / 4
  let eta : ℝ := min 1 (sigma / (2 * (G + 1)))
  have kB : 0 < tau := div_pos oO (by norm_num)
  have jh : 0 < eta := lt_min zero_lt_one (div_pos oO (by positivity))
  refine ⟨tau, kB, eta, jh, ?_⟩
  intro delta hdelta hde B hB aFd beta aam
  have ir3 : eta * (2 * (G + 1)) ≤ sigma :=
    (le_div_iff₀ (by positivity : 0 < 2 * (G + 1))).mp (min_le_right _ _)
  have wSz : |beta| ≤ 2 := by
    have h := aam.trans (min_le_left _ _)
    rw [abs_le] at h ⊢
    constructor <;> linarith
  have wSA : |beta| * tau + |beta - 1| * G ≤ sigma := by
    have fO := mul_le_mul_of_nonneg_right wSz kB.le
    have kJ := mul_le_mul_of_nonneg_right aam hG
    have guD : 4 * tau = sigma := by dsimp [tau]; ring
    nlinarith
  let D : abl := fun z v w => beta *
    cS8 (epsilon⁻¹ - delta⁻¹) B z v w
  have hs : akJ epsilon D :=
    (hB.wSB (fun s hs => pug hdelta hde hs)).const_mul
  refine ⟨hs, C * sigma ^ 2, hstrict, ?_⟩
  intro z hz
  have a9M := pug hdelta hde hz
  have hzero : (0 : E₂) ∈ (chartAt E₂ z.1).target := by
    simpa only [aVm] using
      (chartAt E₂ z.1).map_source (mem_chart_source E₂ z.1)
  have hsD (a b : Fin 3) : Ql ℝ ∞ (fun y =>
      vh D (chartAt E₂ z.1) y a b) (0, z.2) :=
    (hs z.1 a b).contDiffAt
      (((chartAt E₂ z.1).open_target.prod isOpen_Ioo).mem_nhds ⟨hzero, hz⟩)
  apply ewp D z.1 z.2 hsD sigma oO.le
  intro j hj a b
  have hsB : Ql ℝ ∞ (fun y =>
      vh B (chartAt E₂ z.1) y a b)
      (0, z.2 + (epsilon⁻¹ - delta⁻¹)) :=
    (hB z.1 a b).contDiffAt
      (((chartAt E₂ z.1).open_target.prod isOpen_Ioo).mem_nhds ⟨hzero, a9M⟩)
  exact (wSC B z.1 z.2 (epsilon⁻¹ - delta⁻¹)
    beta j a b hsB (aFd z.1 _ a9M j hj a b)
      (a99 z.1 z.2 j hj a b)).trans wSA
end PoincareMT.nD
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.nD
theorem wUO {n : ℕ}
    (g : RiemannianMetric n (Qa ℝ (Fin n)))
    {K : Set (Qa ℝ (Fin n))} (hK : Qo K) :
    ∃ b j : ℝ, 0 < b ∧ 0 < j ∧ ∀ x ∈ K,
      ‖M10.axQ g id x‖ ≤ b ∧ j ≤ M10.asc g id x := by
  have hB : Continuous (M10.axQ g id) :=
    continuous_iff_continuousAt.mpr fun _ =>
      M10.fVK g contMDiffAt_id
  have hJ : Continuous (M10.asc g id) :=
    continuous_iff_continuousAt.mpr fun _ =>
      M10.dbU g contMDiffAt_id
  have hpos (x : Qa ℝ (Fin n)) : 0 < M10.asc g id x := by
    apply M10.evZ
    rw [mfderiv_id]
    exact fun _ _ h => h
  have hBn : Continuous (fun x => ‖M10.axQ g id x‖) := by
    let : Qi
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) := inferInstance
    apply Continuous.comp (g := norm) _ hB
    exact continuous_norm
  obtain ⟨A, hA⟩ := hK.bddAbove_image hBn.continuousOn
  obtain ⟨B, aVs⟩ := hK.bddAbove_image
    (hJ.inv₀ (fun x => (hpos x).ne')).continuousOn
  let b : ℝ := max 1 A
  let d : ℝ := max 1 B
  have hb : 0 < b := zero_lt_one.trans_le (le_max_left _ _)
  have hd : 0 < d := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨b, d⁻¹, hb, inv_pos.mpr hd, fun x hx => ?_⟩
  refine ⟨(hA ⟨x, hx, rfl⟩).trans (le_max_right _ _), ?_⟩
  apply (inv_le_comm₀ hd (hpos x)).mpr
  exact (aVs ⟨x, hx, rfl⟩).trans (le_max_right _ _)
theorem wUP {n : ℕ} {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    [T3Space M] [Qm M] [Qq M]
    (g : RiemannianMetric n M)
    (e : Qp (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    {r j : ℝ} (hsource : Metric.ball 0 r ⊆ e.source)
    (hjac : ∀ x ∈ Metric.ball 0 r, j ≤ M10.asc g e x) :
    ENNReal.ofReal j * volume (Metric.ball (0 : Qa ℝ (Fin n)) r) ≤
      m7 g (e '' Metric.ball 0 r) := by
  have hvol : m7 g (e '' Metric.ball 0 r) =
      ∫⁻ x in Metric.ball (0 : Qa ℝ (Fin n)) r,
        ENNReal.ofReal (M10.asc g e x) := by
    convert! M10.cBa g e.toOpenPartialHomeomorph
      (e.contMDiffOn_toFun.of_le (by simp)) (e.contMDiffOn_invFun.of_le (by simp))
      measurableSet_ball hsource using 1
  rw [hvol]
  calc
    _ = ∫⁻ _ in Metric.ball (0 : Qa ℝ (Fin n)) r, ENNReal.ofReal j := by
      simp
    _ ≤ _ := setLIntegral_mono' measurableSet_ball
      (fun x hx => ENNReal.ofReal_le_ofReal (hjac x hx))
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nD
variable {n : ℕ} {I : mO}
  {g : ℝ → RiemannianMetric n (Qa ℝ (Fin n))}
set_option backward.isDefEq.respectTransparency false in
theorem wT5
    (R : aYX g I) (v : Qa ℝ (Fin n))
    (t : (R.oZ.interval I).Point) (x : Qa ℝ (Fin n)) :
    eOM R.aGg.toaX3
      (fun z => b6P R z v) t x = 0 := by
  let : Bundle.RiemannianBundle
      (Qb (𝓡 n) : Qa ℝ (Fin n) → Type _) :=
    ⟨(R.aGg.toaX3.metric t.val).toRiemannianMetric⟩
  unfold eOM
  have heq : (fun s : (R.oZ.interval I).Point =>
      aQw R.aGg.toaX3
        (fun z => b6P R z v) s x) = fun _ => v :=
    funext (fun s => pue R v s x)
  rw [heq, mfderiv_const]
  rfl
set_option backward.isDefEq.respectTransparency false in
theorem wT6
    (R : asF g I) (c : a82 g)
    (v : Qa ℝ (Fin n)) (t : (R.product.oZ.interval I).Point)
    (x : Qa ℝ (Fin n)) (a : ℝ) (u : Qb (𝓡 n) x) :
    aYW R.aIM
      (fun z => b6P R.product z v)
      (R.product.amx.tol9 (t, x))
      (a • R.product.e9.ajt (R.product.amx.tol9 (t, x)) +
        (R.product.aGg.abS t x u).val) =
      R.product.aGg.abS t x
        ((c t.val).connection (fun _ => v) x u) := by
  have h : ∀ (h : ℝ → RiemannianMetric n (Qa ℝ (Fin n)))
      (c' : a82 h), R.product.aGg.metric = h →
      aYW R.aIM
        (fun z => b6P R.product z v)
        (R.product.amx.tol9 (t, x))
        (a • R.product.e9.ajt (R.product.amx.tol9 (t, x)) +
          (R.product.aGg.abS t x u).val) =
        R.product.aGg.abS t x
          ((c' t.val).connection (fun _ => v) x u) := by
    intro h c' hh
    subst h
    have hd := (jAx R.aIM
      R.product.amx.toaFv
      R.product.aGg.toaX3 c').fNm
      (fun z => b6P R.product z v) univ isOpen_univ
      (pud R.product v) t x (mem_univ _) a u
    have hpull : aQw
        R.product.aGg.toaX3
        (fun z => b6P R.product z v) t = fun _ => v :=
      funext (pue R.product v t)
    have hzero : aRh R.product.aGg.toaX3 t =
        0 := funext (fNq R.product.amx
          R.product.aGg t)
    change aYW R.aIM _ _
      (mfderiv (gI n) (gI n)
        R.product.amx.tol9 (t, x)
        (a • (R.product.oZ.interval I).apD t, u)) = _ at hd
    rw [pua R.product.amx
      R.product.aGg] at hd
    rw [wT5, hpull, hzero,
      CovariantDerivative.zero] at hd
    simpa only [smul_zero, zero_add, Pi.zero_apply, zero_apply, sub_zero] using! hd
  exact h g c R.product.dQ4
end PoincareMT.nD
end
section
open Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nD
noncomputable def cB4 (g₀ : k5) (r : ℝ) : ℝ :=
  (cTd g₀ r - bTY g₀ r) / r ^ 2
theorem pxu (g₀ : k5)
    {r : ℝ} (hr : r ≠ 0) : Ql ℝ ∞ (cB4 g₀) r :=
  ((lQ1 g₀).contDiffAt.sub
    (jQL g₀).contDiffAt).div
      (contDiffAt_id.pow 2) (pow_ne_zero 2 hr)
noncomputable def cJN (g₀ : k5) (r : ℝ) : ℝ :=
  deriv (bTY g₀) r / (2 * r * bTY g₀ r)
noncomputable def cuV (g₀ : k5) (r : ℝ) : ℝ :=
  (cB4 g₀ r - deriv (bTY g₀) r / (2 * r)) /
    cTd g₀ r
noncomputable def ebP (g₀ : k5) (r : ℝ) : ℝ :=
  (deriv (cB4 g₀) r / (2 * r) -
    2 * cJN g₀ r * cB4 g₀ r) /
      cTd g₀ r
theorem w2t (g₀ : k5)
    {r : ℝ} (hr : r ≠ 0) :
    Ql ℝ ∞ (cJN g₀) r ∧
      Ql ℝ ∞ (cuV g₀) r ∧
        Ql ℝ ∞ (ebP g₀) r := by
  have hl := (lQ1 g₀).contDiffAt (x := r)
  have hc := (jQL g₀).contDiffAt (x := r)
  have hb := pxu g₀ hr
  have hcp : Ql ℝ ∞ (deriv (bTY g₀)) r :=
    hc.derivWithin (by simp)
  have hbp : Ql ℝ ∞ (deriv (cB4 g₀)) r :=
    hb.derivWithin (by simp)
  have hA : Ql ℝ ∞ (cJN g₀) r := by
    exact hcp.div ((contDiffAt_const.mul contDiffAt_id).mul hc)
      (mul_ne_zero (mul_ne_zero (by norm_num) hr) (dc9 g₀ r).2.ne')
  refine ⟨hA, ?_, ?_⟩
  · exact (hb.sub (hcp.div (contDiffAt_const.mul contDiffAt_id)
      (mul_ne_zero (by norm_num) hr))).div hl (dc9 g₀ r).1.ne'
  · exact ((hbp.div (contDiffAt_const.mul contDiffAt_id)
      (mul_ne_zero (by norm_num) hr)).sub ((contDiffAt_const.mul hA).mul hb)).div
        hl (dc9 g₀ r).1.ne'
theorem lQ7 (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) (u v w : cZ) :
    fderiv ℝ (fun y => g₀.metric.inner y u v) x w =
      deriv (bTY g₀) ‖x‖ / ‖x‖ * inner ℝ x w * inner ℝ u v +
      deriv (cB4 g₀) ‖x‖ / ‖x‖ * inner ℝ x w *
        (inner ℝ x u * inner ℝ x v) +
      cB4 g₀ ‖x‖ *
        (inner ℝ w u * inner ℝ x v + inner ℝ x u * inner ℝ w v) := by
  have he : (fun y : cZ => g₀.metric.inner y u v) =ᶠ[𝓝 x]
      (fun y => bTY g₀ ‖y‖ * inner ℝ u v +
        cB4 g₀ ‖y‖ * (inner ℝ y u * inner ℝ y v)) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [lQ2 g₀ hy]
    simp only [cB4, mul_assoc]
  rw [he.fderiv_eq]
  exact Poincare.pv2 hx
    (((jQL g₀).differentiable (by simp)) ‖x‖).hasDerivAt
    ((pxu g₀ (norm_ne_zero_iff.mpr hx)).differentiableAt
      (by simp)).hasDerivAt u v w
set_option backward.isDefEq.respectTransparency false in
theorem pxv (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) (u v : cZ) :
    g₀.connection.connection (fun _ => v) x u =
      Poincare.bXO (cJN g₀ ‖x‖)
        (cuV g₀ ‖x‖) (ebP g₀ ‖x‖) x u v := by
  apply (g₀.metric.akx x).injective
  ext w
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hl : cTd g₀ ‖x‖ ≠ 0 := (dc9 g₀ ‖x‖).1.ne'
  have hc : bTY g₀ ‖x‖ ≠ 0 := (dc9 g₀ ‖x‖).2.ne'
  have hr : bTY g₀ ‖x‖ +
      cB4 g₀ ‖x‖ * ‖x‖ ^ 2 = cTd g₀ ‖x‖ := by
    unfold cB4
    field_simp
    ring
  have hA : 2 * bTY g₀ ‖x‖ * cJN g₀ ‖x‖ =
      deriv (bTY g₀) ‖x‖ / ‖x‖ := by
    unfold cJN
    field_simp
  have hB : 2 * cTd g₀ ‖x‖ * cuV g₀ ‖x‖ =
      2 * cB4 g₀ ‖x‖ -
        deriv (bTY g₀) ‖x‖ / ‖x‖ := by
    unfold cuV
    field_simp
  have hC : 2 * (cTd g₀ ‖x‖ * ebP g₀ ‖x‖ +
      2 * cJN g₀ ‖x‖ * cB4 g₀ ‖x‖) =
      deriv (cB4 g₀) ‖x‖ / ‖x‖ := by
    unfold ebP
    field_simp
    ring
  have hk := g₀.connection.bZK x u v w
  rw [lQ7 g₀ hx, lQ7 g₀ hx,
    lQ7 g₀ hx] at hk
  have he := Poincare.wYF _ _ _ _ _ _ _ _ x u v w hr hA hB hC
  change g₀.metric.inner x (g₀.connection.connection (fun _ => v) x u) w =
    g₀.metric.inner x _ w
  rw [lQ2 g₀ hx] at hk ⊢
  rw [lQ2 g₀ hx]
  change 2 * (bTY g₀ ‖x‖ * _ +
    cB4 g₀ ‖x‖ * _ * _) = _ at hk
  dsimp only [cB4] at he hk
  linarith only [hk, he]
end PoincareMT.nD
end
section
open Set MeasureTheory Manifold
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.nD
noncomputable def bDl (g₀ : k5) (r : ℝ) : ℝ :=
  Real.sqrt (cTd g₀ r)
noncomputable def bjt (g₀ : k5) (r : ℝ) : ℝ :=
  r * Real.sqrt (bTY g₀ r)
theorem dUi (g₀ : k5) (r : ℝ) :
    0 < bDl g₀ r := Real.sqrt_pos.mpr (dc9 g₀ r).1
theorem gGh (g₀ : k5) :
    Qu ℝ ∞ (bDl g₀) :=
  (lQ1 g₀).sqrt (fun r => (dc9 g₀ r).1.ne')
theorem gGg (g₀ : k5) :
    Qu ℝ ∞ (bjt g₀) :=
  contDiff_id.mul ((jQL g₀).sqrt
    (fun r => (dc9 g₀ r).2.ne'))
theorem ito (g₀ : k5) {r : ℝ} (hr : 0 < r) :
    0 < bjt g₀ r :=
  mul_pos hr (Real.sqrt_pos.mpr (dc9 g₀ r).2)
noncomputable def cJM (g₀ : k5) (r : ℝ) : ℝ :=
  ∫ t in 0..r, bDl g₀ t
theorem lQ0 (g₀ : k5) (r : ℝ) :
    Qg (cJM g₀) (bDl g₀ r) r := by
  have hc := (gGh g₀).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
set_option backward.isDefEq.respectTransparency false in
theorem pxw (g₀ : k5)
    {r : ℝ} (hr : 0 ≤ r) :
    g₀.metric.edist 0 (EuclideanSpace.single (0 : Fin 3) r) ≤
      ENNReal.ofReal (cJM g₀ r) := by
  let v : cZ := EuclideanSpace.single 0 1
  let γ : ℝ → cZ := fun t => t • v
  have hγ : Qk (𝓘(ℝ, ℝ)) (𝓡 3) 1 γ :=
    contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const)
  have hd (t : ℝ) : mfderiv (𝓘(ℝ, ℝ)) (𝓡 3) γ t 1 = v := by
    rw [mfderiv_eq_fderiv]
    have h : Qg γ v t := by
      simpa [γ] using (hasDerivAt_id t).smul_const v
    rw [h.hasFDerivAt.fderiv]
    exact one_smul ℝ v
  have mJ (t : ℝ) : γ t = EuclideanSpace.single (0 : Fin 3) t := by
    ext i
    simp [γ, v]
  have uj : g₀.metric.pathELength γ 0 r =
      ENNReal.ofReal (cJM g₀ r) := by
    rw [RiemannianMetric.aUb]
    have heq (t : ℝ) : g₀.metric.cV (γ t)
        (mfderiv (𝓘(ℝ, ℝ)) (𝓡 3) γ t 1) = bDl g₀ t := by
      rw [hd]
      unfold RiemannianMetric.cV bDl cTd
      erw [mJ]
    simp_rw [heq]
    unfold cJM
    rw [intervalIntegral.integral_of_le hr, ← integral_Icc_eq_integral_Ioc]
    exact (ofReal_integral_eq_lintegral_ofReal
      ((gGh g₀).continuous.integrableOn_Icc)
      (Filter.Eventually.of_forall (fun t => (dUi g₀ t).le))).symm
  rw [← uj]
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : cZ → Type) :=
    ⟨g₀.metric.toRiemannianMetric⟩
  exact riemannianEDist_le_pathELength hγ.contMDiffOn
    (by simp [γ]) (mJ r) hr
theorem w13 (g₀ : k5) (B : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ B < cJM g₀ r := by
  by_contra h
  have hbound : ∀ r : ℝ, 0 ≤ r → cJM g₀ r ≤ B := by
    intro r hr
    exact le_of_not_gt (fun hb => h ⟨r, hr, hb⟩)
  let K := closure (g₀.metric.ball 0 (max B 0 + 1))
  have hK : Qo K := Proofs.M09.bri
    g₀.metric g₀.complete 0 (max B 0 + 1)
  obtain ⟨C, hC⟩ := (hK.image continuous_norm).bddAbove
  let r := max C 0 + 1
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hmem : EuclideanSpace.single (0 : Fin 3) r ∈ K := by
    apply subset_closure
    change g₀.metric.edist 0 (EuclideanSpace.single (0 : Fin 3) r) <
      ENNReal.ofReal (max B 0 + 1)
    apply (pxw g₀ hr).trans_lt
    apply (ENNReal.ofReal_le_ofReal (hbound r hr)).trans_lt
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith [le_max_left B 0])
  have hb := hC (mem_image_of_mem (fun x : cZ => ‖x‖) hmem)
  have hn : ‖EuclideanSpace.single (0 : Fin 3) r‖ = r := by
    simp [abs_of_nonneg hr]
  rw [hn] at hb
  dsimp [r] at hb
  linarith [le_max_left C 0]
end PoincareMT.nD
end
section
open Filter
open scoped Topology ContDiff
namespace PoincareMT.nD
theorem lPC (a : ℝ) {r : ℝ} (hr : r ≠ 0)
    (hf : aSj a r ≠ 0) :
    Qg (cJH a)
      (deriv (a5Q a) r / (r * aSj a r) -
        a5Q a r / (r ^ 2 * aSj a r) -
        a5Q a r ^ 2 / (r * aSj a r ^ 2) + 2 / r ^ 3) r := by
  have he : cJH a =ᶠ[𝓝 r]
      (fun s => a5Q a s / (s * aSj a s) - 1 / s ^ 2) := by
    filter_upwards [eventually_ne_nhds hr,
      (lPB a).continuous.continuousAt.eventually_ne hf] with s hs hfs
    exact isD a hs hfs
  have hp := ((ebI a).differentiable (by simp) r).hasDerivAt
  have h := (hp.div ((hasDerivAt_id r).mul (isC a r))
    (mul_ne_zero hr hf)).sub
    ((hasDerivAt_const r (1 : ℝ)).div ((hasDerivAt_id r).pow 2) (pow_ne_zero 2 hr))
  convert! h.congr_of_eventuallyEq he using 1
  simp only [Pi.mul_apply, Pi.pow_apply, id_eq]
  field_simp
  ring
theorem lPD (a : ℝ) {r : ℝ} (hr : r ≠ 0) :
    Qg (c2E a)
      (-(2 + a5Q a r ^ 2 + aSj a r * deriv (a5Q a) r) / r ^ 3 +
        3 * aSj a r * a5Q a r / r ^ 4) r := by
  have he : c2E a =ᶠ[𝓝 r]
      (fun s => 1 / s ^ 2 - aSj a s * a5Q a s / s ^ 3) := by
    filter_upwards [eventually_ne_nhds hr] with s hs
    exact isE a hs
  have hp := ((ebI a).differentiable (by simp) r).hasDerivAt
  have h := ((hasDerivAt_const r (1 : ℝ)).div ((hasDerivAt_id r).pow 2)
    (pow_ne_zero 2 hr)).sub
    (((isC a r).mul hp).div ((hasDerivAt_id r).pow 3) (pow_ne_zero 3 hr))
  convert! h.congr_of_eventuallyEq he using 1
  simp only [Pi.mul_apply, Pi.pow_apply, id_eq]
  field_simp
  ring
theorem wXA (a : ℝ) {r : ℝ} (hr : r ≠ 0)
    (hf : aSj a r ≠ 0) : Qj ℝ (dEw a) r := by
  have he : dEw a =ᶠ[𝓝 r]
      (fun s => -(2 * cJH a s + c2E a s) / s ^ 2) := by
    filter_upwards [eventually_ne_nhds hr,
      (lPB a).continuous.continuousAt.eventually_ne hf] with s hs hfs
    exact lPv a hs hfs
  have h := ((((lPC a hr hf).const_mul 2).add
    (lPD a hr)).neg.div ((hasDerivAt_id r).pow 2)
    (pow_ne_zero 2 hr))
  exact (h.congr_of_eventuallyEq he).differentiableAt
end PoincareMT.nD
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
noncomputable def wXc : aZ :=
  ⟨EuclideanSpace.single 0 1, by simp⟩
noncomputable def eTT (x : cZ) : aZ := by
  classical
  exact if hx : x = 0 then wXc else
    ⟨‖x‖⁻¹ • x, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_nonneg (norm_nonneg x), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
theorem lPF {x : cZ} (hx : x ≠ 0) :
    (eTT x : cZ) = ‖x‖⁻¹ • x := by
  simp only [eTT, dif_neg hx]
theorem pr4 {r : ℝ} (hr : 0 < r) (u : aZ) :
    eTT (r • (u : cZ)) = u := by
  have hn : ‖r • (u : cZ)‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere u, mul_one]
  have hx : r • (u : cZ) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hn]; exact hr.ne')
  apply Subtype.ext
  rw [lPF hx, hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
noncomputable def dqa (R : ℝ) (z : amy) :
    cZ := (R + z.2) • (z.1 : cZ)
noncomputable def isH (R : ℝ) (x : cZ) :
    amy := (eTT x, ‖x‖ - R)
theorem pvZ (R : ℝ) (z : amy)
    (hz : 0 < R + z.2) : ‖dqa R z‖ = R + z.2 := by
  rw [dqa, norm_smul, Real.norm_eq_abs, abs_of_pos hz,
    norm_eq_of_mem_sphere z.1, mul_one]
theorem wXd (R : ℝ) (z : amy)
    (hz : 0 < R + z.2) : isH R (dqa R z) = z := by
  apply Prod.ext
  · exact pr4 hz z.1
  · change ‖dqa R z‖ - R = z.2
    rw [pvZ R z hz]
    ring
theorem pv0 (R : ℝ) {x : cZ} (hx : x ≠ 0) :
    dqa R (isH R x) = x := by
  change (R + (‖x‖ - R)) • (eTT x : cZ) = x
  rw [lPF hx, show R + (‖x‖ - R) = ‖x‖ by ring,
    smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
theorem wXe {R : ℝ} (hR : 0 < R) :
    dqa R '' (univ ×ˢ Ici (0 : ℝ)) =
      {x : cZ | R ≤ ‖x‖} := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    change R ≤ ‖dqa R z‖
    rw [pvZ R z (by have := hz.2; change 0 ≤ z.2 at this; linarith)]
    exact le_add_of_nonneg_right hz.2
  · intro hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp (hR.trans_le hx)
    refine ⟨isH R x, ⟨mem_univ _, ?_⟩, pv0 R hx0⟩
    change 0 ≤ ‖x‖ - R
    exact sub_nonneg.mpr hx
theorem wXf (R : ℝ) :
    Qk ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (dqa R) := by
  have : Fact (Module.finrank ℝ cZ = 2 + 1) := ⟨by simp [cZ]⟩
  exact (contMDiff_const.add contMDiff_snd).smul
    (contMDiff_coe_sphere.comp contMDiff_fst)
theorem pr5 {x : cZ} (hx : x ≠ 0) :
    Qf (𝓡 3) (𝓡 2) ∞ eTT x := by
  have : Fact (Module.finrank ℝ cZ = 2 + 1) := ⟨by simp [cZ]⟩
  apply ContMDiffAt.wXg
  rw [contMDiffAt_iff_contDiffAt]
  apply (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul
    contDiffAt_id).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx] with y hy
  exact lPF hy
theorem wXh (R : ℝ) {x : cZ} (hx : x ≠ 0) :
    Qf (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (isH R) x := by
  exact (pr5 hx).prodMk
    (((contDiffAt_norm ℝ hx).sub contDiffAt_const).contMDiffAt)
end PoincareMT.nD
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nJ
variable {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qm M] [Qq M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : nJ g)
def awn (b : ℝ) : Set M :=
  N.vQ ∪ N.j9.region (-N.epsilon⁻¹) b
theorem dpX (b : ℝ) : N.awn b ⊆ N.carrier := by
  intro x hx
  exact hx.elim (fun hy => (PoincareMT.nJ.brh.a3e N) hy) (fun he => N.aoh he.1)
theorem cuR {b : ℝ}
    (hb : -N.epsilon⁻¹ < b) (hb' : b < N.epsilon⁻¹) : IsOpen (N.awn b) := by
  have hbN : -N.j9.epsilon⁻¹ < b := by rwa [N.afa]
  have psb : b < N.j9.epsilon⁻¹ := by rwa [N.afa]
  let K := N.j9.cO '' (univ ×ˢ Icc b b)
  have hK : Qo K := N.j9.gFn hbN psb
  have irm : K ⊆ N.j9.carrier :=
    N.j9.jO9 hbN psb
  have hSK : N.tZ.lK ⊆ Kᶜ := by
    intro x hx hxK
    have hy := (PoincareMT.nJ.brh.boX N) (N.ar5.symm ▸ hx)
    rw [N.al8] at hy
    exact hy.2 (irm hxK)
  obtain ⟨r, hr, hrN, a0V⟩ :=
    N.tZ.wOw hK.isClosed.isOpen_compl hSK
  have he : 0 < N.tZ.epsilon⁻¹ := inv_pos.mpr N.tZ.epsilon_pos
  have agO {x : M} (hx : x ∈ N.tZ.carrier)
      (hz : (N.tZ.dD x).2 = 0) : x ∈ N.vQ := by
    apply (PoincareMT.nJ.brh.boX N)
    rw [N.ar5]
    exact (N.tZ.ewd hx).mpr hz
  have chy {x : M} (hx : x ∈ N.tZ.region (-r) r)
      (hxe : x ∈ N.j9.carrier) :
      x ∈ N.tZ.region (-r) 0 ∪ N.tZ.region 0 r := by
    have hn : (N.tZ.dD x).2 ≠ 0 := by
      intro hzero
      have hy := agO hx.1 hzero
      rw [N.al8] at hy
      exact hy.2 hxe
    exact (lt_or_gt_of_ne hn).elim
      (fun hs => Or.inl ⟨hx.1, hx.2.1, hs⟩)
      (fun hs => Or.inr ⟨hx.1, hs, hx.2.2⟩)
  have hcB : N.tZ.center ∈ N.aa4 :=
    N.ar5.symm ▸ N.tZ.aay
  have hcN := N.tZ.abQ N.tZ.aay
  have hc0 := (N.tZ.ewd hcN).mp
    N.tZ.aay
  have hc : N.tZ.center ∈ N.tZ.region (-r) r := by
    exact ⟨hcN, by rw [hc0]; exact neg_neg_of_pos hr, by rw [hc0]; exact hr⟩
  obtain ⟨y, fev, et2⟩ := mem_closure_iff.mp
    (N.jPa hb hcB)
    _ (N.tZ.cuS (-r) r) hc
  have hinner {S : Set M} (hS : IsPreconnected S)
      (hSS : S ⊆ N.tZ.region (-r) r) (hSE : S ⊆ N.j9.carrier)
      (hbelow : ∃ x ∈ S, (N.j9.dD x).2 < b) :
      S ⊆ N.j9.region (-N.epsilon⁻¹) b := by
    have ju := N.j9.afX.continuousOn.snd.mono hSE
    have hne : ∀ x ∈ S, (N.j9.dD x).2 ≠ b := by
      intro x hx hxb
      apply a0V (hSS hx)
      refine ⟨N.j9.dD x, ⟨mem_univ _, ?_, ?_⟩,
        N.j9.aif (hSE hx)⟩ <;> rw [hxb]
    intro x hx
    have nW := (N.j9.aa3 x (hSE hx)).2.1
    rw [N.afa] at nW
    exact ⟨hSE hx, nW, hS.gt_of_ne ju hne hbelow hx⟩
  have aa9 : N.tZ.region (-r) r ⊆ N.awn b := by
    rcases N.wOx hr hrN with ⟨hAc, hBe⟩ | ⟨hBc, hAe⟩
    · have hyB := (chy fev et2.1).resolve_left
        (fun hyA => Set.disjoint_left.mp N.irn (hAc hyA) et2.1)
      have hBi := hinner (N.tZ.fU8
        (neg_nonpos.mpr he.le) hrN)
        (fun _ hx => ⟨hx.1, (neg_neg_of_pos hr).trans hx.2.1, hx.2.2⟩)
        hBe ⟨y, hyB, et2.2.2⟩
      intro x hx
      rcases lt_trichotomy (N.tZ.dD x).2 0 with hneg | hz | hpos
      · exact Or.inl (interior_subset (N.ar6 ▸
          hAc ⟨hx.1, hx.2.1, hneg⟩))
      · exact Or.inl (agO hx.1 hz)
      · exact Or.inr (hBi ⟨hx.1, hpos, hx.2.2⟩)
    · have hyA := (chy fev et2.1).resolve_right
        (fun hyB => Set.disjoint_left.mp N.irn (hBc hyB) et2.1)
      have hAi := hinner (N.tZ.fU8 (neg_le_neg hrN) he.le)
        (fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.trans hr⟩) hAe ⟨y, hyA, et2.2.2⟩
      intro x hx
      rcases lt_trichotomy (N.tZ.dD x).2 0 with hneg | hz | hpos
      · exact Or.inr (hAi ⟨hx.1, hx.2.1, hneg⟩)
      · exact Or.inl (agO hx.1 hz)
      · exact Or.inl (interior_subset (N.ar6 ▸
          hBc ⟨hx.1, hpos, hx.2.2⟩))
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  rcases hx with hxY | hxE
  · by_cases hi : x ∈ interior N.vQ
    · exact mem_of_superset (isOpen_interior.mem_nhds hi)
        (fun _ h => Or.inl (interior_subset h))
    · have hxB : x ∈ N.aa4 :=
        N.aFw ▸
          (show x ∈ frontier N.vQ from ⟨subset_closure hxY, hi⟩)
      have hxS : x ∈ N.tZ.lK := N.ar5 ▸ hxB
      have hxN := N.tZ.abQ hxS
      have hx0 := (N.tZ.ewd hxN).mp hxS
      have biw : x ∈ N.tZ.region (-r) r := by
        exact ⟨hxN, by rw [hx0]; exact neg_neg_of_pos hr, by rw [hx0]; exact hr⟩
      exact mem_of_superset ((N.tZ.cuS (-r) r).mem_nhds biw) aa9
  · exact mem_of_superset ((N.j9.cuS (-N.epsilon⁻¹) b).mem_nhds hxE)
      (fun _ h => Or.inr h)
end PoincareMT.nJ
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
noncomputable def a4y : E₃ →L[ℝ] n6 :=
  bwb.prod (EuclideanSpace.proj 2)
theorem jO3 (a : Fin 3) :
    a4y (EuclideanSpace.basisFun (Fin 3) ℝ a) =
      oK a := by
  apply Prod.ext
  · ext i
    fin_cases a <;> fin_cases i <;>
      simp [a4y, gFx,
        EuclideanSpace.basisFun_apply, oK]
  · fin_cases a <;>
      simp [a4y, EuclideanSpace.basisFun_apply,
        oK]
theorem wQf (q : aZ) (s : ℝ)
    (x : E₃) (a b : Fin 3) :
    ab6 0 (chartAt E₂ q) (a4y x + (0, s)) a b =
      btP 2 x (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b) := by
  rw [ewj, ewc]
  have hd : ‖bwb x‖ ^ 2 + 4 = bTR x := by
    rw [ps5]
    dsimp [bTR]
    ring
  simp only [a4y, ContinuousLinearMap.prod_apply,
    Prod.fst_add, add_zero, hd]
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.diagonal, cno, EuclideanSpace.basisFun_apply]
theorem prV (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (delta : ℝ) (B : abl),
      acF delta 0 B → N ≤ Nat.floor delta⁻¹ →
      ∀ (q : aZ) (s : ℝ), s ∈ Ioo (-delta⁻¹) delta⁻¹ →
      ∀ j ≤ N, ∀ a b : Fin 3, ‖iteratedFDeriv ℝ j (fun x =>
        vh B (chartAt E₂ q)
            (a4y x + (0, s)) a b -
          btP 2 x (EuclideanSpace.basisFun (Fin 3) ℝ a)
            (EuclideanSpace.basisFun (Fin 3) ℝ b)) (0 : E₃)‖ ≤
        C * Real.sqrt (delta ^ 2 / (1 / 2 : ℝ) ^ (2 + N)) := by
  obtain ⟨C, hC, hCb⟩ := irF N
  let L := a4y
  let K := max 1 ‖L‖
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨C * K ^ N, mul_nonneg hC (pow_nonneg (zero_le_one.trans hK) _), ?_⟩
  intro delta B hB hN q s hs j hj a b
  let f : n6 → ℝ := fun y =>
    vh B (chartAt E₂ q) y a b -
      ab6 0 (chartAt E₂ q) y a b
  let fs := fun y : n6 => f (y + (0, s))
  have hxs : (0, s) ∈ (chartAt E₂ q).target ×ˢ Ioo (-delta⁻¹) delta⁻¹ := by
    refine ⟨?_, hs⟩
    simpa only [aVm] using
      (chartAt E₂ q).map_source (mem_chart_source E₂ q)
  have hf : Ql ℝ ∞ f (0, s) :=
    ((hB.1 q a b).contDiffAt
      (((chartAt E₂ q).open_target.prod isOpen_Ioo).mem_nhds hxs)).sub
      (dT4 0 q a b).contDiffAt
  have hfs : Ql ℝ ∞ fs (L 0) := by
    rw [map_zero]
    have ha : Ql ℝ ∞ (fun y : n6 => y + (0, s)) 0 :=
      contDiffAt_id.add contDiffAt_const
    have hf' : Ql ℝ ∞ f ((0 : n6) + (0, s)) := by
      simpa only [zero_add] using hf
    exact hf'.comp 0 ha
  have heq : (fun x : E₃ =>
      vh B (chartAt E₂ q) (L x + (0, s)) a b -
        btP 2 x (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)) = fs ∘ L := by
    funext x
    dsimp only [Function.comp_apply, fs, f]
    rw [wQf]
  rw [heq]
  have h := L.fVg
    (hfs.of_le (by exact_mod_cast le_top : (j : ℕ∞ω) ≤ ∞))
  have hb : ‖iteratedFDeriv ℝ j fs (L 0)‖ ≤
      C * Real.sqrt (delta ^ 2 / (1 / 2 : ℝ) ^ (2 + N)) := by
    rw [map_zero, iteratedFDeriv_comp_add_right, zero_add]
    simpa only [aVm] using hCb delta B hB hN q s hs j hj a b
  have hp : ‖L‖ ^ j ≤ K ^ N :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) j).trans
      (pow_le_pow_right₀ hK hj)
  calc
    _ ≤ ‖iteratedFDeriv ℝ j fs (L 0)‖ * ‖L‖ ^ j := h
    _ ≤ (C * Real.sqrt (delta ^ 2 / (1 / 2 : ℝ) ^ (2 + N))) * K ^ N :=
      mul_le_mul hb hp (pow_nonneg (norm_nonneg _) _) (by positivity)
    _ = _ := by ring
end PoincareMT.nD
end
section
open scoped Manifold ContDiff
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
theorem wNS
    (B D : abl) (q : aZ) (s lambda : ℝ)
    (j : ℕ) (a b : Fin 3) {A E : ℝ}
    (hB : Ql ℝ ∞ (fun y =>
      vh B (chartAt E₂ q) y a b) (0, s))
    (hD : Ql ℝ ∞ (fun y =>
      vh D (chartAt E₂ q) y a b) (0, s))
    (hdiff : ‖iteratedFDeriv ℝ j (fun y =>
      vh B (chartAt E₂ q) y a b -
        vh D (chartAt E₂ q) y a b) (0, s)‖ ≤ A)
    (hold : ‖iteratedFDeriv ℝ j (fun y =>
      vh (fun z v w => lambda * D z v w)
        (chartAt E₂ q) y a b - ab6 0 (chartAt E₂ q) y a b) (0, s)‖ ≤ E) :
    ‖iteratedFDeriv ℝ j (fun y =>
      vh (fun z v w => lambda * B z v w)
        (chartAt E₂ q) y a b - ab6 0 (chartAt E₂ q) y a b) (0, s)‖ ≤
      |lambda| * A + E := by
  let f := fun y => vh B (chartAt E₂ q) y a b -
    vh D (chartAt E₂ q) y a b
  let h := fun y => lambda * vh D (chartAt E₂ q) y a b -
    ab6 0 (chartAt E₂ q) y a b
  let L : ℝ →L[ℝ] ℝ := lambda • ContinuousLinearMap.id ℝ ℝ
  have hf : Ql ℝ ∞ f (0, s) := hB.sub hD
  have hh : Ql ℝ ∞ h (0, s) :=
    (contDiffAt_const.mul hD).sub (dT4 0 q a b).contDiffAt
  have hLf : Ql ℝ ∞ (L ∘ f) (0, s) := L.contDiff.contDiffAt.comp (0, s) hf
  have heq : (fun y => vh (fun z v w => lambda * B z v w)
      (chartAt E₂ q) y a b - ab6 0 (chartAt E₂ q) y a b) =
        L ∘ f + h := by
    funext y
    change lambda * vh B (chartAt E₂ q) y a b -
      ab6 0 (chartAt E₂ q) y a b =
        lambda * (vh B (chartAt E₂ q) y a b -
          vh D (chartAt E₂ q) y a b) +
        (lambda * vh D (chartAt E₂ q) y a b -
          ab6 0 (chartAt E₂ q) y a b)
    ring
  rw [heq, iteratedFDeriv_add_apply
    (hLf.of_le (by exact_mod_cast le_top)) (hh.of_le (by exact_mod_cast le_top))]
  apply (norm_add_le _ _).trans
  apply add_le_add _ hold
  have hnorm : ‖L‖ = |lambda| := by simp [L, norm_smul, Real.norm_eq_abs]
  have hb := L.norm_iteratedFDeriv_comp_left hf (by exact_mod_cast le_top : (j : ℕ∞ω) ≤ ∞)
  rw [hnorm] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _))
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nD
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  {I : mO} {g : ℝ → RiemannianMetric 3 M}
def flC (R : aYX g I) (t : ℝ) :
    l5 where
  carrier := (R.slices t).Point
  topologicalSpace := inferInstance
  measurableSpace := (R.slices t).measurableSpace
  borelSpace := (R.slices t).borelSpace
  chartedSpace := (R.slices t).chartedSpace
  isManifold := (R.slices t).isManifold
  t2Space := by
    let : T2Space R.e9.Point := R.e9.t2Space
    exact (R.slices t).flD.t2Space
  t3Space := (R.slices t).t3Space
  abd := (R.slices t).abd
theorem prJ (R : aYX g I)
    (t : ℝ) : Nonempty (flC R t).carrier ↔ t ∈ I.domain := by
  rw [← R.e9.ct9]
  constructor
  · rintro ⟨x⟩
    exact ⟨x.val, x.property⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨x, hx⟩⟩
def iq8 (R : aYX g I) :
    (Σ t : ℝ, (flC R t).carrier) ≃ R.e9.Point :=
  Equiv.sigmaFiberEquiv R.e9.rW
@[instance_reducible] def eTR
    (R : aYX g I) :
    Qc (Σ t : ℝ, (flC R t).carrier) :=
  TopologicalSpace.induced (iq8 R) inferInstance
def flE (R : aYX g I) :
    letI := eTR R
    (Σ t : ℝ, (flC R t).carrier) ≃ₜ R.e9.Point := by
  letI := eTR R
  exact (iq8 R).toHomeomorphOfIsInducing ⟨rfl⟩
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
namespace PoincareMT.rH
variable {M N : Type*} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qc N] [Qe (Qa ℝ (Fin 3)) N]
  [Qd (𝓡 3) ∞ N]
theorem wJS [T2Space M] {g : RiemannianMetric 3 M}
    (D : aO g) (x : M) (C : ℝ) (u v : Qb (𝓡 3) x)
    (acN : 0 < g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2)
    (aby : D.oH x u v < C⁻¹ * D.aF x) :
    ∃ p q : Qb (𝓡 3) x, aO.afl g x p q ∧
      D.oH x p q < C⁻¹ * D.aF x := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨p, q, hp, hq, hpq, hvalue⟩ :=
    jNV (M13.crx D x)
      (fun a b c d => D.awa x a b c d)
      (fun a b c d => D.ayW x a b c d) u v acN
  change g.inner x p p = 1 at hp
  change g.inner x q q = 1 at hq
  change g.inner x p q = 0 at hpq
  change D.jW x p q p q = D.oH x u v at hvalue
  refine ⟨p, q, ⟨hp, hq, hpq⟩, ?_⟩
  calc
    D.oH x p q = D.jW x p q p q := by
      simp only [aO.oH, hp, hq, hpq, one_mul,
        zero_pow (by decide : 2 ≠ 0), sub_zero, div_one]
    _ = D.oH x u v := hvalue
    _ < C⁻¹ * D.aF x := aby
end PoincareMT.rH
end
section
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem wET {t H h theta : ℝ}
    (ht : t < H) (hh : 0 < h) (lX : 0 < theta) :
    t < fk8 t H h theta := by
  exact lt_min ht (lt_add_of_pos_right t (mul_pos lX (sq_pos_of_pos hh)))
theorem lKO {t H h theta : ℝ}
    (ht : t < H) (hh : 0 < h) (lX : 0 < theta) :
    0 < bXI t H h theta := by
  exact div_pos (sub_pos.mpr (wET ht hh lX)) (sq_pos_of_pos hh)
theorem lKP {t H h theta : ℝ} (hh : 0 < h) :
    bXI t H h theta ≤ theta := by
  apply (div_le_iff₀ (sq_pos_of_pos hh)).mpr
  have he := min_le_right H (t + theta * h ^ 2)
  dsimp [fk8] at *
  linarith
theorem dTP (t h s : ℝ) :
    t + s / (h⁻¹ ^ 2) = t + s * h ^ 2 := by
  simp only [inv_pow, div_inv_eq_mul]
theorem poh {t H h theta s : ℝ}
    (hh : 0 < h) (hs : s ∈ Set.Ico 0 (bXI t H h theta)) :
    t + s / (h⁻¹ ^ 2) ∈ Set.Ico t (fk8 t H h theta) := by
  rw [dTP]
  have j4 := (lt_div_iff₀ (sq_pos_of_pos hh)).mp hs.2
  exact ⟨le_add_of_nonneg_right (mul_nonneg hs.1 (sq_nonneg h)), by linarith⟩
theorem wEU {t H h theta s : ℝ}
    (hh : 0 < h) (lX : theta < 1)
    (hs : s ∈ Set.Ico 0 (bXI t H h theta)) :
    s ∈ Set.Ico 0 (1 : ℝ) :=
  ⟨hs.1, (hs.2.trans_le (lKP hh)).trans lX⟩
namespace az4
variable {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {a b : ℝ}
  (S : az4 slice metric a b)
theorem poe (s : Set.Icc a b) (hs : s.1 = a)
    (x : (slice a).carrier) : HEq (S.identify s x) x := by
  rcases s with ⟨s, hsI⟩
  dsimp only at hs
  subst s
  exact heq_of_eq (S.bqI x)
theorem iqj (s : Set.Icc a b) (x : (slice s.1).carrier) :
    S.transport s s x = x := by
  exact (S.identify s).apply_symm_apply x
theorem eat (r s t : Set.Icc a b) (x : (slice r.1).carrier) :
    S.transport s t (S.transport r s x) = S.transport r t x := by
  simp only [transport, Diffeomorph.symm_apply_apply]
end az4
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem wLs
    {n : ℕ} {M N : Type*} [Qc M] [Qc N]
    [Qe (E n) M] [Qe (E n) N]
    [Qd (𝓡 n) ∞ M] [Qd (𝓡 n) ∞ N]
    (a : Qp (𝓡 n) (𝓡 n) (E n) M ∞)
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    {f : M → N} (hf : Qh (𝓡 n) (𝓡 n) ∞ f a.target) (c : ℝ)
    (hcoeff : ∀ x ∈ a.source, ∀ v w : E n,
      g.c7 a x v w = c * h.c7 (f ∘ a) x v w) :
    ∀ y ∈ a.target, ∀ v w : Qb (𝓡 n) y,
      g.inner y v w = c * h.inner (f y)
        (mfderiv (𝓡 n) (𝓡 n) f y v) (mfderiv (𝓡 n) (𝓡 n) f y w) := by
  have yA (x : E n) (hx : x ∈ a.source) :
      ∀ v w : Qb (𝓡 n) (a x),
        g.inner (a x) v w = c * h.inner (f (a x))
          (mfderiv (𝓡 n) (𝓡 n) f (a x) v) (mfderiv (𝓡 n) (𝓡 n) f (a x) w) := by
    have hi : (mfderiv (𝓡 n) (𝓡 n) a x).IsInvertible :=
      ⟨(a.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ hx).mfderivToContinuousLinearEquiv
        (by simp), rfl⟩
    intro v w
    obtain ⟨v0, hv⟩ := hi.surjective v
    obtain ⟨w0, hw⟩ := hi.surjective w
    have hcomp := mfderiv_comp x
      ((hf.contMDiffAt (a.open_target.mem_nhds (a.map_source hx))).mdifferentiableAt (by simp))
      ((a.contMDiffOn.contMDiffAt (a.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
    have hcoef := hcoeff x hx v0 w0
    change g.inner (a x) (mfderiv (𝓡 n) (𝓡 n) a x v0) (mfderiv (𝓡 n) (𝓡 n) a x w0) =
      c * h.inner (f (a x)) (mfderiv (𝓡 n) (𝓡 n) (f ∘ a) x v0)
        (mfderiv (𝓡 n) (𝓡 n) (f ∘ a) x w0) at hcoef
    rw [hcomp] at hcoef
    change g.inner (a x) (mfderiv (𝓡 n) (𝓡 n) a x v0) (mfderiv (𝓡 n) (𝓡 n) a x w0) =
      c * h.inner (f (a x))
        (mfderiv (𝓡 n) (𝓡 n) f (a x) (mfderiv (𝓡 n) (𝓡 n) a x v0))
        (mfderiv (𝓡 n) (𝓡 n) f (a x) (mfderiv (𝓡 n) (𝓡 n) a x w0)) at hcoef
    simpa only [hv, hw] using hcoef
  intro y hy
  have h := yA (a.symm y) (a.map_target hy)
  have hax : a (a.symm y) = y := a.right_inv hy
  rw [hax] at h
  exact h
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
def a4x
    (e : rJ F C origin scale I U)
    (f : Qp (𝓡 3) (𝓡 3) (E 3) C.carrier ∞)
    (s : ℝ) (hs : s ∈ I) :
    (⟨f.target, f.open_target⟩ : Opens C.carrier) → (F.slice (origin + s / scale)).carrier :=
  fun x => e.forward s hs x.1
theorem fUO
    (e : rJ F C origin scale I U)
    (f : Qp (𝓡 3) (𝓡 3) (E 3) C.carrier ∞) (hmap : f.target ⊆ U)
    (s : ℝ) (hs : s ∈ I) :
    Qk (𝓡 3) (𝓡 3) ∞ (a4x e f s hs) := by
  apply contMDiffOn_univ.mp
  exact (e.aa6 s hs).comp contMDiff_subtype_val.contMDiffOn
    (fun y _ => hmap y.2)
theorem jOE
    (e : rJ F C origin scale I U) (hU : IsOpen U)
    (f : Qp (𝓡 3) (𝓡 3) (E 3) C.carrier ∞) (hmap : f.target ⊆ U)
    (s : ℝ) (hs : s ∈ I) (x : (⟨f.target, f.open_target⟩ : Opens C.carrier)) :
    (mfderiv (𝓡 3) (𝓡 3) (a4x e f s hs) x).IsInvertible := by
  have he := (aWD e hU s hs).isLocalDiffeomorphAt
    (𝓡 3) (𝓡 3) ∞ (hmap x.2)
  have hi := jOf (I := 𝓡 3)
    (⟨f.target, f.open_target⟩ : Opens C.carrier)
  have hde : (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x.1).IsInvertible :=
    ⟨he.mfderivToContinuousLinearEquiv (by simp), rfl⟩
  have hdi : (mfderiv (𝓡 3) (𝓡 3) (Subtype.val :
      (⟨f.target, f.open_target⟩ : Opens C.carrier) → C.carrier) x).IsInvertible :=
    ⟨hi.mfderivToContinuousLinearEquiv (by simp) x, rfl⟩
  change (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs ∘ Subtype.val) x).IsInvertible
  rw [mfderiv_comp x
    (((e.aa6 s hs).contMDiffAt (hU.mem_nhds (hmap x.2))).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) x)]
  exact hde.comp hdi
theorem wEY
    (e : rJ F C origin scale I U) (hU : IsOpen U)
    (f : Qp (𝓡 3) (𝓡 3) (E 3) C.carrier ∞) (hmap : f.target ⊆ U)
    (s : ℝ) (hs : s ∈ I)
    (g : RiemannianMetric 3 (⟨f.target, f.open_target⟩ : Opens C.carrier))
    (hcoeff : ∀ (p : (⟨f.target, f.open_target⟩ : Opens C.carrier)),
      ∀ x ∈ f.source, ∀ v w : E 3,
        g.c7 (atK f p) x v w =
          e.abL s hs (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
            (mfderiv (𝓡 3) (𝓡 3) f x w))
    (y : (⟨f.target, f.open_target⟩ : Opens C.carrier))
    (v w : Qb (𝓡 3) y) :
    g.inner y v w = scale * (F.metric (origin + s / scale)).inner
      (a4x e f s hs y)
      (mfderiv (𝓡 3) (𝓡 3) (a4x e f s hs) y v)
      (mfderiv (𝓡 3) (𝓡 3) (a4x e f s hs) y w) := by
  apply wLs (eTI f y) g
    (F.metric (origin + s / scale))
    (fUO e f hmap s hs).contMDiffOn scale _ y (mem_univ _) v w
  intro x hx a b
  have heq : a4x e f s hs ∘ atK f y =ᶠ[𝓝 x]
      e.forward s hs ∘ f := by
    filter_upwards [f.open_source.mem_nhds hx] with z hz
    change e.forward s hs (atK f y z).1 = e.forward s hs (f z)
    rw [cBQ f y hz]
  have yA := fUP (F.metric (origin + s / scale)) heq
  change g.c7 (atK f y) x a b =
    scale * (F.metric (origin + s / scale)).c7
      (a4x e f s hs ∘ atK f y) x a b
  rw [yA]
  exact (hcoeff y x hx a b).trans
    (gFd e hU f.open_source f.contMDiffOn
      (fun _ hz => hmap (f.map_source hz)) s hs hx a b).symm
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
theorem pqS
    (e : rJ F C origin scale I U)
    {f : E → C.carrier} {V : Set E} (hV : IsOpen V)
    (hf : Qh (𝓡 3) (𝓡 3) ∞ f V) (hmap : MapsTo f V U)
    {a b : ℝ} (hab : a < b) (hJ : Icc a b ⊆ F.vO)
    (hNo : Disjoint F.lG (Ioc a b))
    (r : ℝ) (hr : r ∈ I) (hr' : origin + r / scale ∈ Icc a b)
    (s : ℝ) (hs : s ∈ I) (hs' : origin + s / scale ∈ Icc a b)
    {x : E} (hx : x ∈ V) :
    dcS e f s hs x =
      ((F.am3 a b hab hJ hNo).flow.metric (origin + s / scale)).c7
        (((F.am3 a b hab hJ hNo).identify ⟨origin + r / scale, hr'⟩).symm ∘
          e.forward r hr ∘ f) x := by
  let S := F.am3 a b hab hJ hNo
  let A := (S.identify ⟨origin + r / scale, hr'⟩).symm ∘ e.forward r hr ∘ f
  have hA : Qh (𝓡 3) (𝓡 3) ∞ A V :=
    (S.identify ⟨origin + r / scale, hr'⟩).symm.contMDiff.comp_contMDiffOn
      ((e.aa6 r hr).comp hf hmap)
  have heq : e.forward s hs ∘ f =ᶠ[𝓝 x]
      (S.identify ⟨origin + s / scale, hs'⟩) ∘ A := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact (e.aNd a b hab hJ hNo r hr s hs hr' hs' (f y) (hmap hy)).symm
  have hderiv := mfderiv_comp x
    ((S.identify ⟨origin + s / scale, hs'⟩).contMDiff.mdifferentiable (by simp) (A x))
    ((hA.contMDiffAt (hV.mem_nhds hx)).mdifferentiableAt (by simp))
  ext v w
  change (F.metric (origin + s / scale)).inner ((e.forward s hs ∘ f) x)
    (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs ∘ f) x v)
    (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs ∘ f) x w) = _
  rw [heq.mfderiv_eq, hderiv]
  change (F.metric (origin + s / scale)).inner ((e.forward s hs ∘ f) x)
    (mfderiv (𝓡 3) (𝓡 3) (S.identify ⟨origin + s / scale, hs'⟩) (A x)
      (mfderiv (𝓡 3) (𝓡 3) A x v))
    (mfderiv (𝓡 3) (𝓡 3) (S.identify ⟨origin + s / scale, hs'⟩) (A x)
      (mfderiv (𝓡 3) (𝓡 3) A x w)) = _
  rw [heq.self_of_nhds]
  exact S.amg ⟨origin + s / scale, hs'⟩ (A x)
    (mfderiv (𝓡 3) (𝓡 3) A x v) (mfderiv (𝓡 3) (𝓡 3) A x w)
end PoincareMT.rH
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.rH
def gEO
    {F : kW.{u}} {C : l5.{u}}
    {origin scale : ℝ} {I : Set ℝ} {U V : Set C.carrier}
    (e : rJ F C origin scale I U) (hVU : V ⊆ U) :
    rJ F C origin scale I V where
  iO := e.iO
  aJd := e.aJd
  afN := e.afN
  forward := e.forward
  inverse := e.inverse
  aa6 s hs := (e.aa6 s hs).mono hVU
  yF s hs := (e.yF s hs).mono (image_mono hVU)
  tA s hs _ hx := e.tA s hs (hVU hx)
  z7 s hs _ hx := e.z7 s hs (image_mono hVU hx)
  aNd a b hab hJ hNo s hs t ht hs' ht' x hx :=
    e.aNd a b hab hJ hNo s hs t ht hs' ht' x (hVU hx)
  bcA s hs hT _ aeH :=
    (image_mono hVU).trans (e.bcA s hs hT aeH)
  aVR s hs hT _ t ht ht' x hx :=
    e.aVR s hs hT t ht ht' x (hVU hx)
  aY5 s hs hT _ t ht ht' x hx :=
    e.aY5 s hs hT t ht ht' x (hVU hx)
theorem poK
    {F : kW.{u}} {origin scale aKV : ℝ} {I : Set ℝ}
    {U V : Set (F.slice origin).carrier}
    {e : rJ F (F.slice origin) origin scale I U}
    (he : dcM F e aKV) (hVU : V ⊆ U) :
    dcM F (gEO e hVU) aKV := by
  rcases he with hempty | ⟨hT, hn, z5, s0, hs0, b6K⟩
  · exact Or.inl hempty
  · refine Or.inr ⟨hT, hn, ?_, s0, hs0, ?_⟩
    · intro h x hx
      exact z5 h x (hVU hx)
    · intro s hs aIB x hx ht
      exact b6K s hs aIB x (hVU hx) ht
end PoincareMT.rH
end
section
universe u
namespace PoincareMT
theorem apF.eTx
    {K : agd} {p : afC K}
    {F : kW.{u}} {O : adG F}
    {nO cng : ℝ}
    (old : apF p F O)
    (jNF : O.H ≤ wO (p.i + 1))
    (hr : nO ≤ p.r (Fin.last p.i))
    (next : aJk p F O nO cng)
    (overlap : ∀ t ∈ abg O ∩ aOG p,
      F.parameters.delta t ≤ cng) :
    cbR p.setup F O
      (wO (p.i - 1)) nO cng := by
  have before : ∀ t ∈ abg O ∩
      Set.Ici (wO (p.i - 1)),
      t < wO p.i →
        t ∈ abg O ∩ auk p.i := by
    intro t ht fUy
    refine ⟨ht.1, ?_⟩
    simpa only [auk, Nat.ne_of_gt p.i_pos, if_false, Set.mem_Ico,
      Set.mem_Ici]
      using And.intro ht.2 fUy
  refine {
    alW := old.alW
    aZ0 := old.aZ0
    aaX := old.aaX
    C_eq := old.C_eq
    iqh := ?_
    bcC := ?_
    h_eq := ?_
  }
  · intro t ht
    by_cases fUy : t < wO p.i
    · rw [old.dD5 (Fin.last p.i) (by simp) t (before t ht fUy)]
      exact hr
    · rw [next.r_eq t ⟨ht.1, le_of_not_gt fUy⟩]
  · intro t ht
    exact overlap t ⟨ht.1, ht.2, ht.1.2.trans_le jNF⟩
  · intro t ht
    by_cases fUy : t < wO p.i
    · exact old.eaZ (Fin.last p.i) (by simp) t (before t ht fUy)
    · exact next.h_eq t ⟨ht.1, le_of_not_gt fUy⟩
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure bTO (g₀ : k5) where
  agW : agj g₀
  eba :
    Nonempty (cuK g₀ agW)
  dTO : pn7.{u} g₀
  lKI : ∀ (p : afC dTO.constants)
    (nO : ℝ),
    p.setup.n5 = g₀ →
    0 < nO → nO ≤ p.r ⟨p.i, Nat.lt_succ_self _⟩ →
    ∀ A eta theta : ℝ, 0 < A → 0 < eta → 0 < theta → theta < 1 →
      ∃ aKn : ℝ, 0 < aKn ∧
        ∀ (F : kW.{u}) (O : adG F),
          HEq O.anT p.setup.anT →
          cbR p.setup F O
            (wO (p.i - 1)) nO aKn →
          ayj F →
          ai7 F →
          apl F (abg O) nO →
          ∀ (t : ℝ) (hT : t ∈ F.lG)
            [Nonempty (F.slice t).carrier],
            t ∈ abg O →
            wO (p.i - 1) ≤ t →
            F.parameters.delta t ≤ aKn →
            ∀ i : Fin (F.event t hT).w6,
              bJn F O t hT i A eta theta
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {F : kW.{u}} {C : cBK F}
theorem x9c (V : cbQ F C)
    (aXg : Set ℝ) (hK : Qo aXg) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ t ∈ F.vO ∩ aXg,
      m7 (F.metric t) Set.univ ≤ B := by
  obtain ⟨H, hH⟩ := hK.bddAbove
  refine ⟨ENNReal.ofReal (Real.exp (6 * H)) *
    m7 (F.metric 0) Set.univ,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top V.l81, ?_⟩
  intro t ht
  have hgrowth := V.jYm 0 t F.zero_mem ht.1
    (F.ao7 ht.1)
  simp only [sub_zero] at hgrowth
  refine hgrowth.trans (mul_le_mul_left ?_ _)
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (hH ht.2) (by norm_num)))
theorem x9d (V : cbQ F C)
    (aXg : Set ℝ) (hK : Qo aXg) :
    ∃ loss : ∀ (T : ℝ) (_hT : T ∈ F.lG)
        [Nonempty (F.slice T).carrier], ℝ≥0∞,
      ∃ sigma : ℝ, 0 < sigma ∧
        ∀ T hT [Nonempty (F.slice T).carrier], T ∈ aXg →
          (m7 (F.metric T) Set.univ + loss T hT ≤
              m7 (F.event T hT).ani Set.univ ∧
           ((loss T hT ≠ 0 ∧
            loss T hT ≤ m7 (F.event T hT).ani Set.univ) ∨
           (loss T hT = 0 ∧ (F.event T hT).w6 = 0)) ∧
           (0 < (F.event T hT).w6 → ENNReal.ofReal sigma ≤ loss T hT)) := by
  obtain ⟨H, hH⟩ := hK.bddAbove
  obtain ⟨sigma, hpos, hbound⟩ := V.l83 (max 0 H) (le_max_left _ _)
  refine ⟨fun T hT => (V.fZ8 T hT).loss, sigma, hpos, ?_⟩
  intro T hT hN hTK
  let W := V.fZ8 T hT
  refine ⟨W.iAZ, ?_, ?_⟩
  · rcases W.pYm with ⟨i, mo, _⟩ | ⟨hcap, hzero, _⟩
    · exact Or.inl ⟨ne_of_gt mo,
        (le_add_left (le_refl W.loss)).trans W.iAZ⟩
    · exact Or.inr ⟨hzero, hcap⟩
  · intro hcap
    exact (hbound T hT
      ⟨F.ao7 (F.aiI hT),
        (hH hTK).trans (le_max_right _ _)⟩ hcap).1
theorem x9e (V : cbQ F C)
    (aXg : Set ℝ) (hK : Qo aXg) :
    ∃ n : ℕ, ∀ S : Finset ℝ,
      (↑S : Set ℝ) ⊆ {T ∈ F.lG ∩ aXg |
        ∀ (hT : T ∈ F.lG) (hN : Nonempty (F.slice T).carrier),
          letI := hN
          (F.event T hT).w6 = 0} → S.card ≤ n := by
  classical
  obtain ⟨H, hH⟩ := hK.bddAbove
  obtain ⟨n, hcount⟩ := V.l84 (max 0 H) (le_max_left _ _)
  refine ⟨n, ?_⟩
  intro S hS
  apply hcount S
  intro T hT
  obtain ⟨⟨ae3, hTK⟩, hcap⟩ := hS hT
  refine ⟨⟨ae3, F.ao7 (F.aiI ae3),
    (hH hTK).trans (le_max_right _ _)⟩, ae3, ?_⟩
  by_cases hN : Nonempty (F.slice T).carrier
  · exact Or.inr ⟨hN, hcap ae3 hN⟩
  · exact Or.inl (not_nonempty_iff.mp hN)
theorem x9f (V : cbQ F C)
    (aXg : Set ℝ) (_hK : Qo aXg) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a b : ℝ,
      a ∈ F.vO ∩ aXg → b ∈ F.vO ∩ aXg → a ≤ b →
      m7 (F.metric b) Set.univ ≤
        ENNReal.ofReal (Real.exp (B * (b - a))) *
          m7 (F.metric a) Set.univ := by
  exact ⟨6, by norm_num, fun a b ha hb hab => V.jYm a b ha.1 hb.1 hab⟩
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure jNr
    (F : kW.{u})
    (C : cBK F)
    (V : cbQ F C) where
  fUh : cbQ F C
  aflU : fUh = V
  cRf : ∀ aXg : Set ℝ, Qo aXg →
    (F.lG ∩ aXg).Finite
  gEh : ∀ T : ℝ,
    ∃ d : ℝ, 0 < d ∧
      (F.lG ∩ Set.Ioo (T - d) (T + d)).Finite
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure fM6 : Prop where
  wEs : ∀ (g₀ : k5) (K : agd),
    ∃ cng : ℝ, 0 < cng ∧ cng ≤ K.a2X ∧
      (∀ F : kW.{u},
        ∀ C : cBK F,
          F.n5 = g₀ → F.aj5 = K →
          (∀ T ∈ F.lG, F.parameters.delta T ≤ cng) →
          Nonempty (cbQ F C)) ∧
      (∀ (B : ℝ) (V₀ : ℝ≥0∞) (hMin : ℝ),
        0 < B → V₀ ≠ (⊤ : ℝ≥0∞) → 0 < hMin →
        ∃ n : ℕ, ∀ (F : kW.{u}) (O : adG F),
          F.n5 = g₀ → F.aj5 = K → O.H ≤ B →
          ea4 F O →
          m7 (F.metric 0) Set.univ ≤ V₀ →
          (∀ T ∈ F.lG ∩ abg O,
            F.parameters.delta T ≤ cng ∧ hMin ≤ F.parameters.h T) →
          ∀ S : Finset ℝ,
            (↑S : Set ℝ) ⊆ F.lG ∩ abg O →
              S.card ≤ n)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.bY
open PoincareMT
open PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {J : Set ℝ} {g : RiemannianMetric n M}
noncomputable def aIL (F : bY n M J)
    {k : ℕ} (T : ℝ → r6 n M k) (t : ℝ)
    (x : M) (v : Fin k → Qb (𝓡 n) x) : ℝ :=
  deriv (fun s => T s x v) t +
    (F.connection t).aWq (T t) x v -
    (F.connection t).agS (T t) x v
end PoincareMT.bY
end
section
open Set Filter MeasureTheory
open scoped Topology ENNReal
universe u
namespace PoincareMT.ahq
variable (F : kW.{u})
theorem gLj {T : ℝ} (hT : T ∈ F.vO) :
    Icc 0 T ⊆ F.vO :=
  F.aJc.out F.zero_mem hT
theorem j0v {T : ℝ} (hT : T ∈ F.lG) : 0 < T := by
  have hnonneg : 0 ≤ T := F.ao7 (F.aiI hT)
  exact lt_of_le_of_ne hnonneg (fun h => F.cAv (h.symm ▸ hT))
theorem dpI : ip4 F := by
  intro T hT hN t ht
  exact gLj F (F.aiI hT)
    ⟨(F.event T hT).ayz.trans ht.1, ht.2.le⟩
theorem fUg : ip5 F := by
  intro T hT hE t ht
  exact gLj F (F.aiI hT)
    ⟨(F.aPe T hT).ayz.trans ht.1, ht.2.le⟩
theorem yKn {K : Set ℝ} (hK : Qo K)
    (hKD : K ⊆ F.vO) : (F.lG ∩ K).Finite := by
  apply hK.induction_on (p := fun U => (F.lG ∩ U).Finite)
  · simp
  · intro U V hUV hV
    exact hV.subset (inter_subset_inter_right _ hUV)
  · intro U V hU hV
    simpa only [inter_union_distrib_left] using hU.union hV
  · intro t ht
    obtain ⟨d, hd, hfinite⟩ := F.eTc t (hKD ht)
    refine ⟨Ioo (t - d) (t + d), mem_nhdsWithin_of_mem_nhds ?_, hfinite⟩
    exact Ioo_mem_nhds (by linarith) (by linarith)
theorem mey {a b : ℝ}
    (ha : a ∈ F.vO) (hb : b ∈ F.vO) :
    (F.lG ∩ Icc a b).Finite :=
  yKn F isCompact_Icc (F.aJc.out ha hb)
theorem yJr (T : ℝ) (hT : T ∈ F.lG)
    [IsEmpty (F.slice T).carrier] : pYn F T hT where
  yhN := by rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty]
  yhO := by
    rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty]
    exact bot_le
end PoincareMT.ahq
end
section
universe u
namespace PoincareMT.ahq
noncomputable def cTW (F : kW.{u}) (T : ℝ) : ℕ := by
  classical
  exact if hT : T ∈ F.lG then
    if hN : Nonempty (F.slice T).carrier then
      letI := hN
      (F.event T hT).w6
    else 0
  else 0
noncomputable def f0R (F : kW.{u}) (T : ℝ) : ℕ := by
  classical
  exact if T ∈ F.lG ∧ cTW F T = 0 then 1 else 0
theorem p6Z (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] : cTW F T = (F.event T hT).w6 := by
  simp only [cTW, dif_pos hT, dif_pos (inferInstance : Nonempty (F.slice T).carrier)]
theorem p6Y (F : kW.{u}) (T : ℝ)
    [IsEmpty (F.slice T).carrier] : cTW F T = 0 := by
  classical
  simp [cTW, not_nonempty_iff.mpr (inferInstance : IsEmpty (F.slice T).carrier)]
theorem j0u (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG) :
    f0R F T = if cTW F T = 0 then 1 else 0 := by
  simp only [f0R, hT, true_and]
theorem yJF (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG) :
    1 ≤ cTW F T + f0R F T := by
  rw [j0u F T hT]
  split_ifs with h <;> omega
end PoincareMT.ahq
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ahq
def p7g {A B : l5.{u}}
    {U : Set A.carrier} {V : Set B.carrier} (E : ak4 A B U V)
    (hU : IsOpen U) (hV : IsOpen V) : Qw A.carrier B.carrier where
  toFun := E.map
  invFun := E.inverse
  source := U
  target := V
  map_source' := by
    intro x hx
    exact E.aoi.subset (mem_image_of_mem E.map hx)
  map_target' := by
    intro x hx
    exact E.axZ.subset (mem_image_of_mem E.inverse hx)
  left_inv' := E.tA
  right_inv' := E.z7
  open_source := hU
  open_target := hV
  continuousOn_toFun := E.agA.continuousOn
  continuousOn_invFun := E.yF.continuousOn
variable {A B : l5.{u}}
  {g : ℝ → RiemannianMetric 3 A.carrier} {gT : RiemannianMetric 3 B.carrier}
  {f : A.carrier → B.carrier} {U : Set A.carrier} {T : ℝ}
theorem yKf
    (h : a6T A B g gT f U T) {q : A.carrier} (hq : q ∈ U)
    {x : Qa ℝ (Fin 3)} (hx : x ∈ (extChartAt (𝓡 3) q).target)
    (hxU : (extChartAt (𝓡 3) q).symm x ∈ U) (i j : Fin 3) :
    Tendsto (fun t => bmZ (g t) q i j x) (𝓝[<] T)
      (𝓝 (bd6 gT
        (fun z => f ((extChartAt (𝓡 3) q).symm z)) i j x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d, hd, hbound⟩ := h q hq {x} isCompact_singleton
    (singleton_subset_iff.mpr hx)
    (by simpa only [image_singleton, singleton_subset_iff] using hxU) 0 i j ε hε
  filter_upwards [Ioo_mem_nhdsLT (show T - d < T by linarith)] with t ht
  have hb := hbound t ht.1 ht.2 x (mem_singleton x)
  rw [dist_eq_norm]
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
    LinearIsometryEquiv.norm_map] using hb
set_option backward.isDefEq.respectTransparency false in
theorem yKg
    (h : a6T A B g gT f U T) {q : A.carrier} (hq : q ∈ U)
    {x : Qa ℝ (Fin 3)} (hx : x ∈ (extChartAt (𝓡 3) q).target)
    (hxU : (extChartAt (𝓡 3) q).symm x ∈ U) :
    Tendsto (fun t => ahq.Measure.asc (g t) (extChartAt (𝓡 3) q).symm x)
      (𝓝[<] T)
      (𝓝 (ahq.Measure.asc gT (fun z => f ((extChartAt (𝓡 3) q).symm z)) x)) := by
  have hentry (i j : Fin 3) := yKf h hq hx hxU i j
  have a7E := tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (hentry i))
  have hdet := (continuous_id.matrix_det.tendsto _).comp a7E
  have yT := (Real.continuous_sqrt.tendsto _).comp hdet
  simpa only [ahq.Measure.asc, ahq.Measure.axQ,
    ContinuousLinearMap.bilinearComp_apply, bmZ,
    ea7, bd6, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Function.comp_def, id_eq] using! yT
end PoincareMT.ahq
end
section
open Set MeasureTheory
open scoped Manifold ContDiff
universe u
namespace PoincareMT.ahq
variable {g₀ : k5} {K : agd} {P : aEX}
  {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
theorem yKc
    (E : amG g₀ K P slice metric T) :
    m7 E.ani
      (E.aaA.map '' frontier E.acu) = 0 := by
  rw [E.bm0, image_iUnion]
  apply measure_iUnion_null
  intro i
  have aag : m7 E.ani (E.vP i).b9.lK = 0 := by
    simpa only [image_id] using p7b
      E.ani (E.vP i).b9 (f := id) mdifferentiableOn_id
  apply measure_mono_null _ aag
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  simpa only [E.aaA.z7 (mem_univ z)] using hz
theorem yKd
    (E : amG g₀ K P slice metric T) :
    m7 (metric T)
      (E.abT.map '' frontier E.acu) = 0 := by
  have hclosed := E.bq8.isClosed
  rw [E.bm0, image_iUnion]
  apply measure_iUnion_null
  intro i
  rw [image_image]
  apply p7b (metric T) (E.vP i).b9
  apply (E.abT.agA.mdifferentiableOn (by simp)).comp
    ((E.aaA.yF.mdifferentiableOn (by simp)).mono (subset_univ _))
  intro x hx
  apply hclosed.frontier_subset
  rw [E.bm0]
  exact mem_iUnion.mpr ⟨i, x, hx, rfl⟩
end PoincareMT.ahq
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.ahq
theorem l8f (F : kW.{u}) {t : ℝ}
    (ht : t ∈ F.vO) : m7 (F.metric t) univ < ⊤ :=
  idi (F.metric t) (F.aLV t ht)
theorem jNp (F : kW.{u}) :
    m7 (F.metric 0) univ ≠ ⊤ :=
  (l8f F F.zero_mem).ne
end PoincareMT.ahq
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.ahq
theorem yKz {n : ℕ} {M : Type u}
    [Qc M] [Qe (Qa ℝ (Fin n)) M]
    [Qd (𝓡 n) ∞ M] [T3Space M] [ConnectedSpace M]
    [Qm M] [Qq M]
    (g : RiemannianMetric n M) (hc : mC g) (p : M) (r : ℝ) :
    m7 g (g.ball p r) < ⊤ := by
  have hsub : g.ball p r ⊆ {q | g.edist p q ≤ ENNReal.ofReal r} :=
    fun q hq => (show g.edist p q < ENNReal.ofReal r from hq).le
  exact (measure_mono hsub).trans_lt
    (idi g
      (g.aEl hc p r))
end PoincareMT.ahq
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
theorem obN
    (g : RiemannianMetric n M) {f : Qa ℝ (Fin n) → M}
    {u : ℝ → Qa ℝ (Fin n)} {t : ℝ}
    (hf : Qv (𝓡 n) (𝓡 n) f (u t)) (hu : Qj ℝ u t) :
    g.cV (f (u t)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (f ∘ u) t 1) =
      Real.sqrt (g.c7 f (u t) (deriv u t) (deriv u t)) := by
  have hd := mfderiv_comp t hf hu.mdifferentiableAt
  rw [mfderiv_eq_fderiv] at hd
  have hd1 := congrArg (fun L => L 1) hd
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (f ∘ u) t 1 =
    mfderiv (𝓡 n) (𝓡 n) f (u t) (fderiv ℝ u t 1) at hd1
  rw [fderiv_eq_smul_deriv, one_smul] at hd1
  rw [hd1]
  rfl
theorem twe
    (g : RiemannianMetric n M) {f : Qa ℝ (Fin n) → M}
    {u : ℝ → Qa ℝ (Fin n)} {t : ℝ}
    (hf : Qv (𝓡 n) (𝓡 n) f (u t)) (hu : Qj ℝ u t) :
    (g.cV (f (u t)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (f ∘ u) t 1)) ^ 2 =
      g.c7 f (u t) (deriv u t) (deriv u t) := by
  rw [g.obN hf hu]
  apply Real.sq_sqrt
  change 0 ≤ g.inner (f (u t)) (mfderiv (𝓡 n) (𝓡 n) f (u t) (deriv u t))
    (mfderiv (𝓡 n) (𝓡 n) f (u t) (deriv u t))
  by_cases hv : mfderiv (𝓡 n) (𝓡 n) f (u t) (deriv u t) = 0
  · simp [hv]
  · exact (g.pos _ _ hv).le
theorem obO
    (g : RiemannianMetric n M) (p : M)
    {u : ℝ → Qa ℝ (Fin n)} {S : Set ℝ}
    (hu : ∀ t ∈ S, Ql ℝ 2 u t)
    (hmem : ∀ t ∈ S, u t ∈ (extChartAt (𝓡 n) p).target) :
    Qs (fun t => g.cV ((extChartAt (𝓡 n) p).symm (u t))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) ((extChartAt (𝓡 n) p).symm ∘ u) t 1)) S := by
  let f := (extChartAt (𝓡 n) p).symm
  have hf (t : ℝ) (ht : t ∈ S) : Qf (𝓡 n) (𝓡 n) ∞ f (u t) :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (hmem t ht))
  apply ContinuousOn.congr (f := fun t =>
    Real.sqrt (g.c7 f (u t) (deriv u t) (deriv u t)))
  · intro t ht
    have hB : Ql ℝ 1 (fun s => g.c7 f (u s)) t :=
      ((g.aii (hf t ht)).of_le (by simp)).comp t
        ((hu t ht).of_le (by norm_num))
    have hd : Ql ℝ 1 (deriv u) t :=
      ((hu t ht).fderiv_right (by norm_num)).clm_apply contDiffAt_const
    exact (((hB.clm_apply hd).clm_apply hd).continuousAt.sqrt).continuousWithinAt
  · intro t ht
    exact g.obN ((hf t ht).mdifferentiableAt (by simp))
      ((hu t ht).differentiableAt (by simp))
end PoincareMT.RiemannianMetric
end
end
section
open scoped Manifold ContDiff Bundle Topology BigOperators
open Filter Bundle VectorField
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
noncomputable def emY (D : aO g) (x : M)
    (v : Qb (𝓡 n) x) :
    Qb (𝓡 n) x →ₗ[ℝ] Qb (𝓡 n) x := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  refine { toFun := fun u => D.curvature x u v v, map_add' := ?_, map_smul' := ?_ }
  · intro a b
    apply ext_inner_right ℝ
    intro w
    rw [inner_add_left]
    exact D.ceb x a b v w v
  · intro c a
    apply ext_inner_right ℝ
    intro w
    rw [real_inner_smul_left]
    exact D.bnX x c a v w v
@[simp] theorem s1P (D : aO g) (x : M)
    (v u : Qb (𝓡 n) x) :
    D.emY x v u = D.curvature x u v v := rfl
@[simp] theorem tuZ (D : aO g) (x : M)
    (v : Qb (𝓡 n) x) : D.emY x v v = 0 := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro w
  rw [inner_zero_left]
  exact D.cec x v w v
theorem tu0 (D : aO g) (x : M)
    (v : Qb (𝓡 n) x) :
    LinearMap.trace ℝ (Qb (𝓡 n) x) (D.emY x v) =
      D.e4 x v v := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  rw [LinearMap.trace_eq_sum_inner _ (g.orthonormalBasis x)]
  unfold e4
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm]
  change D.jW x (g.orthonormalBasis x i) v
      (g.orthonormalBasis x i) v = _
  rw [D.awa, D.ayW, neg_neg]
end PoincareMT.aO
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff BigOperators Bundle
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem tvr
    (D : aO g) (x : M) (v : Qb (𝓡 n) x)
    (b : Qr (Fin n) ℝ (Qa ℝ (Fin n)))
    (P : Qa ℝ (Fin n) ≃L[ℝ] Qb (𝓡 n) x)
    (hP : ∀ u w, g.inner x (P u) (P w) = inner ℝ u w) :
    D.e4 x v v =
      ∑ i, g.inner x (D.curvature x (P (b i)) v v) (P (b i)) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let c := b.toBasis.map P.toLinearEquiv
  have hc : Orthonormal ℝ c := by
    apply orthonormal_iff_ite.mpr
    intro i j
    change g.inner x (P (b i)) (P (b j)) = _
    rw [hP]
    exact b.inner_eq_ite i j
  let d := c.toOrthonormalBasis hc
  have hd (i : Fin n) : d i = P (b i) := by
    simp [d, c]
  have htrace := bRM
    (D.a3N x v v) (g.orthonormalBasis x) d
  simp only [bEt, hd] at htrace
  calc
    D.e4 x v v = ∑ i, D.jW x (g.orthonormalBasis x i) v
        (g.orthonormalBasis x i) v := by
      apply Finset.sum_congr rfl
      intro i _
      rw [D.awa, D.ayW]
      simp
    _ = ∑ i, D.jW x (P (b i)) v (P (b i)) v := htrace
    _ = _ := rfl
theorem tvk
    {m : ℕ} {N : Type*} [Qc N]
    [Qe (Qa ℝ (Fin (m + 1))) N] [Qd (𝓡 (m + 1)) ∞ N]
    {g : RiemannianMetric (m + 1) N} (D : aO g) (x : N)
    (b : Qr (Fin (m + 1)) ℝ (Qa ℝ (Fin (m + 1))))
    (P : Qa ℝ (Fin (m + 1)) ≃L[ℝ] Qb (𝓡 (m + 1)) x)
    (hP : ∀ u w, g.inner x (P u) (P w) = inner ℝ u w) :
    D.e4 x (P (b 0)) (P (b 0)) =
      (Matrix.of (fun i j : Fin m =>
        g.inner x (D.curvature x (P (b j.succ)) (P (b 0)) (P (b 0)))
          (P (b i.succ)))).trace := by
  rw [D.tvr x (P (b 0)) b P hP, Fin.sum_univ_succ]
  have hzero : g.inner x (D.curvature x (P (b 0)) (P (b 0)) (P (b 0)))
      (P (b 0)) = 0 := by
    exact D.cec x (P (b 0)) (P (b 0)) (P (b 0))
  rw [hzero, zero_add]
  rfl
end PoincareMT.aO
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.aO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
private lemma n1r (x : Qa ℝ (Fin n))
    (u v : Qb (𝓡 n) x) :
    |g.inner x u v| ≤ g.cV x u * g.cV x v := by
  let : Bundle.RiemannianBundle
      (Qb (𝓡 n) : Qa ℝ (Fin n) → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hnorm (w : Qb (𝓡 n) x) : g.cV x w = ‖w‖ := by
    change Real.sqrt (inner ℝ w w) = ‖w‖
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg w)]
  change |inner ℝ u v| ≤ _
  rw [hnorm, hnorm]
  exact abs_real_inner_le_norm u v
private lemma jkr (x : Qa ℝ (Fin n))
    (i : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
    g.cV x (g.orthonormalBasis x i) = 1 := by
  let : Bundle.RiemannianBundle
      (Qb (𝓡 n) : Qa ℝ (Fin n) → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change Real.sqrt (inner ℝ (g.orthonormalBasis x i) (g.orthonormalBasis x i)) = 1
  rw [real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one]
  norm_num
theorem s3O (D : aO g)
    (f : Qa ℝ (Fin n) → ℝ) (x a b c : Qa ℝ (Fin n)) :
    |g.inner x a b * D.e4 x (D.gradient f x) c -
      mvfderiv (𝓡 n) f x (D.curvature x a b c)| ≤
      ((n : ℝ) + 1) * D.iQ x * g.cV x (D.gradient f x) *
        g.cV x a * g.cV x b * g.cV x c := by
  have hnorm (v : Qa ℝ (Fin n)) : 0 ≤ g.cV x v :=
    Real.sqrt_nonneg _
  have fO := mul_le_mul
    (n1r (g := g) x a b)
    (D.jjZ x (D.gradient f x) c)
    (abs_nonneg _) (mul_nonneg (hnorm a) (hnorm b))
  have kJ : |mvfderiv (𝓡 n) f x (D.curvature x a b c)| ≤
      g.cV x (D.gradient f x) * (D.iQ x *
        g.cV x a * g.cV x b * g.cV x c) := by
    rw [← D.aha]
    exact (n1r (g := g) x _ _).trans
      (mul_le_mul_of_nonneg_left (D.g7Q x a b c) (hnorm _))
  calc
    _ ≤ |g.inner x a b * D.e4 x (D.gradient f x) c| +
        |mvfderiv (𝓡 n) f x (D.curvature x a b c)| := abs_sub _ _
    _ = |g.inner x a b| * |D.e4 x (D.gradient f x) c| +
        |mvfderiv (𝓡 n) f x (D.curvature x a b c)| := by rw [abs_mul]
    _ ≤ (g.cV x a * g.cV x b) *
        ((n : ℝ) * D.iQ x * g.cV x (D.gradient f x) *
          g.cV x c) + g.cV x (D.gradient f x) *
        (D.iQ x * g.cV x a * g.cV x b *
          g.cV x c) := add_le_add fO kJ
    _ = _ := by ring
theorem s3P (D : aO g)
    (f : Qa ℝ (Fin n) → ℝ) (x : Qa ℝ (Fin n)) :
    let e := g.orthonormalBasis x
    (∑ k, ∑ i, ∑ j, (g.inner x (e k) (e i) * D.e4 x (D.gradient f x) (e j) -
      mvfderiv (𝓡 n) f x (D.curvature x (e k) (e i) (e j))) ^ 2) ≤
      (n : ℝ) ^ 3 * ((n : ℝ) + 1) ^ 2 * D.iQ x ^ 2 *
        g.cV x (D.gradient f x) ^ 2 := by
  let e := g.orthonormalBasis x
  let L := ((n : ℝ) + 1) * D.iQ x * g.cV x (D.gradient f x)
  have hL : 0 ≤ L := by dsimp [L, iQ, RiemannianMetric.cV]; positivity
  have hterm (k i j) :
      (g.inner x (e k) (e i) * D.e4 x (D.gradient f x) (e j) -
        mvfderiv (𝓡 n) f x (D.curvature x (e k) (e i) (e j))) ^ 2 ≤ L ^ 2 := by
    have h := D.s3O f x (e k) (e i) (e j)
    simp only [e, jkr, mul_one] at h
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hL).mpr h
  have hdim : Module.finrank ℝ (Qb (𝓡 n) x) = n := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin n)), finrank_euclideanSpace]
    simp
  calc
    _ ≤ ∑ k : Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
        ∑ i : Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
          ∑ j : Fin (Module.finrank ℝ (Qb (𝓡 n) x)), L ^ 2 :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => hterm k i j
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdim]
      dsimp [L]
      ring
theorem s3Q (D : aO g)
    {T : r6 n (Qa ℝ (Fin n)) 2}
    (hT : vX T) (x a b : Qa ℝ (Fin n)) :
    |-(∑ k, (T x ![D.curvature x (g.orthonormalBasis x k) a (g.orthonormalBasis x k), b] +
      T x ![g.orthonormalBasis x k, D.curvature x (g.orthonormalBasis x k) a b]))| ≤
      2 * (n : ℝ) * D.iQ x * g.acp T x *
        g.cV x a * g.cV x b := by
  obtain ⟨A, hA⟩ := hT.1 x
  have hnorm (v : Qa ℝ (Fin n)) : 0 ≤ g.cV x v :=
    Real.sqrt_nonneg _
  have cO6 : 0 ≤ g.acp T x := Real.sqrt_nonneg _
  have heval (v w : Qa ℝ (Fin n)) :
      |T x ![v, w]| ≤ g.acp T x * g.cV x v * g.cV x w := by
    simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc] using
      bSa g T x A hA ![v, w]
  have hterm (k) :
      |T x ![D.curvature x (g.orthonormalBasis x k) a (g.orthonormalBasis x k), b]| +
        |T x ![g.orthonormalBasis x k, D.curvature x (g.orthonormalBasis x k) a b]| ≤
      2 * D.iQ x * g.acp T x * g.cV x a * g.cV x b := by
    have hR₁ := D.g7Q x (g.orthonormalBasis x k) a
      (g.orthonormalBasis x k)
    have hR₂ := D.g7Q x (g.orthonormalBasis x k) a b
    simp only [jkr, mul_one] at hR₁ hR₂
    have h₁ := (heval (D.curvature x (g.orthonormalBasis x k) a
      (g.orthonormalBasis x k)) b).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR₁ cO6) (hnorm b))
    have h₂ := heval (g.orthonormalBasis x k) (D.curvature x (g.orthonormalBasis x k) a b)
    simp only [jkr, mul_one] at h₂
    have h₂' := h₂.trans (mul_le_mul_of_nonneg_left hR₂ cO6)
    calc
      _ ≤ _ := add_le_add h₁ h₂'
      _ = _ := by ring
  have hdim : Module.finrank ℝ (Qb (𝓡 n) x) = n := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin n)), finrank_euclideanSpace]
    simp
  rw [abs_neg]
  calc
    _ ≤ ∑ k, |T x ![D.curvature x (g.orthonormalBasis x k) a (g.orthonormalBasis x k), b] +
        T x ![g.orthonormalBasis x k, D.curvature x (g.orthonormalBasis x k) a b]| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, (|T x ![D.curvature x (g.orthonormalBasis x k) a (g.orthonormalBasis x k), b]| +
        |T x ![g.orthonormalBasis x k, D.curvature x (g.orthonormalBasis x k) a b]|) :=
      Finset.sum_le_sum fun _ _ => abs_add_le _ _
    _ ≤ ∑ _k : Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
        2 * D.iQ x * g.acp T x * g.cV x a * g.cV x b :=
      Finset.sum_le_sum fun k _ => hterm k
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdim]
      ring
theorem s3R (D : aO g)
    {T : r6 n (Qa ℝ (Fin n)) 2}
    (hT : vX T) (x : Qa ℝ (Fin n)) :
    let e := g.orthonormalBasis x
    (∑ i, ∑ j, (-(∑ k, (T x ![D.curvature x (e k) (e i) (e k), e j] +
      T x ![e k, D.curvature x (e k) (e i) (e j)]))) ^ 2) ≤
      4 * (n : ℝ) ^ 4 * D.iQ x ^ 2 * g.acp T x ^ 2 := by
  let e := g.orthonormalBasis x
  let L := 2 * (n : ℝ) * D.iQ x * g.acp T x
  have hL : 0 ≤ L := by dsimp [L, iQ, RiemannianMetric.acp]; positivity
  have hterm (i j) :
      (-(∑ k, (T x ![D.curvature x (e k) (e i) (e k), e j] +
        T x ![e k, D.curvature x (e k) (e i) (e j)]))) ^ 2 ≤ L ^ 2 := by
    have h := D.s3Q hT x (e i) (e j)
    simp only [e, jkr, mul_one] at h
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hL).mpr h
  have hdim : Module.finrank ℝ (Qb (𝓡 n) x) = n := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin n)), finrank_euclideanSpace]
    simp
  calc
    _ ≤ ∑ i : Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
        ∑ j : Fin (Module.finrank ℝ (Qb (𝓡 n) x)), L ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdim]
      dsimp [L]
      ring
end PoincareMT.aO
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.aO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem s1Y (D : aO g)
    (x U X : Qa ℝ (Fin n)) {K B r s : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (kq : D.iQ x ≤ K)
    (hX : g.cV x X ≤ B)
    (jg : r ^ 2 * (n : ℝ) * K * B ≤ s) :
    let V := U - X
    let w := Real.sqrt (g.inner x V V + s ^ 2);
    -(((n : ℝ) * K + (r ^ 2)⁻¹) * w ^ 2) ≤ D.e4 x U V := by
  let V := U - X
  let w := Real.sqrt (g.inner x V V + s ^ 2)
  have hK : 0 ≤ K := (Real.sqrt_nonneg _).trans kq
  have hB : 0 ≤ B := (Real.sqrt_nonneg _).trans hX
  have hVV : 0 ≤ g.inner x V V := by
    by_cases hV : V = 0
    · simp [hV]
    · exact (g.pos x _ hV).le
  have hv : 0 ≤ g.cV x V := Real.sqrt_nonneg _
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hvw : g.cV x V ≤ w :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg s))
  have hsw : s ≤ w := by
    have h := Real.sqrt_le_sqrt (le_add_of_nonneg_left hVV :
      s ^ 2 ≤ g.inner x V V + s ^ 2)
    simpa only [Real.sqrt_sq hs.le] using h
  have hcoeff : (n : ℝ) * K * B ≤ s / r ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by nlinarith [jg])
  have awc (u v : Qa ℝ (Fin n)) :
      |D.e4 x u v| ≤ (n : ℝ) * K * g.cV x u * g.cV x v := by
    refine (D.jjZ x u v).trans ?_
    gcongr <;> exact Real.sqrt_nonneg _
  have hdiag : |D.e4 x V V| ≤ (n : ℝ) * K * w ^ 2 := by
    calc
      _ ≤ (n : ℝ) * K * g.cV x V * g.cV x V := awc V V
      _ ≤ (n : ℝ) * K * w * w := by gcongr
      _ = _ := by ring
  have hsource : |D.e4 x X V| ≤ (r ^ 2)⁻¹ * w ^ 2 := by
    calc
      _ ≤ (n : ℝ) * K * g.cV x X * g.cV x V := awc X V
      _ ≤ ((n : ℝ) * K * B) * g.cV x V := by gcongr
      _ ≤ (s / r ^ 2) * w := by gcongr
      _ = (r ^ 2)⁻¹ * s * w := by rw [div_eq_mul_inv]; ring
      _ ≤ (r ^ 2)⁻¹ * w * w := by gcongr
      _ = _ := by ring
  have hsplit : D.e4 x U V = D.e4 x V V + D.e4 x X V := by
    have hU : U = V + X := by dsimp only [V]; abel
    conv_lhs => rw [hU]
    simp only [e4, ← bEt,
      map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  have habs : |D.e4 x U V| ≤ ((n : ℝ) * K + (r ^ 2)⁻¹) * w ^ 2 := by
    rw [hsplit]
    calc
      _ ≤ |D.e4 x V V| + |D.e4 x X V| := abs_add_le _ _
      _ ≤ (n : ℝ) * K * w ^ 2 + (r ^ 2)⁻¹ * w ^ 2 := add_le_add hdiag hsource
      _ = _ := by ring
  exact (abs_le.mp habs).1
theorem s1Z (D : aO g)
    (X : (x : Qa ℝ (Fin n)) → Qb (𝓡 n) x)
    (x V : Qa ℝ (Fin n)) {r s : ℝ}
    (aeS : (∑ i, g.inner x
      (D.connection X x (g.orthonormalBasis x i))
      (D.connection X x (g.orthonormalBasis x i))) ≤ (s / r) ^ 2) :
    (∑ i, g.inner x (D.connection X x (g.orthonormalBasis x i))
      (D.connection X x (g.orthonormalBasis x i))) ≤
      (r ^ 2)⁻¹ * (Real.sqrt (g.inner x V V + s ^ 2)) ^ 2 := by
  have hVV : 0 ≤ g.inner x V V := by
    by_cases hV : V = 0
    · simp [hV]
    · exact (g.pos x _ hV).le
  rw [Real.sq_sqrt (add_nonneg hVV (sq_nonneg s))]
  calc
    _ ≤ (s / r) ^ 2 := aeS
    _ = (r ^ 2)⁻¹ * s ^ 2 := by rw [div_pow, div_eq_mul_inv]; ring
    _ ≤ (r ^ 2)⁻¹ * (g.inner x V V + s ^ 2) := by
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hVV) (by positivity)
end PoincareMT.aO
end
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qd (𝓡 n) ∞ M] {g : RiemannianMetric n M}
theorem kG1
    (D : aO g) (x : M) {κ : ℝ} (hκ : κ ≤ 0)
    (hsec : ∀ u v : Qb (𝓡 n) x,
      g.inner x u u = 1 → g.inner x v v = 1 → g.inner x u v = 0 →
      κ ≤ D.oH x u v)
    (u v : Qb (𝓡 n) x) :
    κ ≤ D.oH x u v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  by_cases hxy : LinearIndependent ℝ ![u, v]
  · obtain ⟨a, b, c, d, hdet, hp, hq, hpq⟩ :=
      dxl u v hxy
    let p := a • u + b • v
    let q := c • u + d • v
    have hnum : D.jW x p q p q =
        (a * d - b * c) ^ 2 * D.jW x u v u v := by
      simp only [p, q, ceb, cki,
        cx2, b8Z,
        bnX, bxr,
        bN8, bst,
        cec, cGe]
      rw [awa, ayW,
        D.awa x v u u v]
      ring
    have acN : g.inner x p p * g.inner x q q - (g.inner x p q) ^ 2 =
        (a * d - b * c) ^ 2 *
          (g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2) := by
      change ((inner ℝ p p) * inner ℝ q q - (inner ℝ p q) ^ 2) =
        (a * d - b * c) ^ 2 *
          (inner ℝ u u * inner ℝ v v - (inner ℝ u v) ^ 2)
      simp only [p, q, inner_add_left, inner_add_right,
        real_inner_smul_right, real_inner_comm]
      ring
    have apo : D.oH x p q = D.oH x u v := by
      unfold oH
      rw [hnum, acN]
      field_simp [hdet]
    rw [← apo]
    exact hsec p q hp hq hpq
  · rw [linearIndependent_fin2] at hxy
    have acN : g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 = 0 := by
      by_cases hv : v = 0
      · simp [hv]
      · obtain ⟨a, ha⟩ : ∃ a : ℝ, a • v = u := by
          by_contra hn
          push Not at hn
          exact (hxy ⟨hv, hn⟩).elim
        rw [← ha]
        change inner ℝ (a • v) (a • v) * inner ℝ v v -
          (inner ℝ (a • v) v) ^ 2 = 0
        simp only [real_inner_smul_left, real_inner_smul_right]
        ring
    rw [D.gk2 x u v acN]
    exact hκ
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qe (Qa ℝ (Fin n)) M]
  [Qe (Qa ℝ (Fin n)) N]
  [Qd (𝓡 n) ∞ M] [Qd (𝓡 n) ∞ N]
  {g : RiemannianMetric n M} {h : RiemannianMetric n N}
private theorem sCi (g : RiemannianMetric n M) (x : M) :
    ∃ (gE : RiemannianMetric n (Qa ℝ (Fin n))) (_D : aO gE),
      ∀ᶠ y in 𝓝 (extChartAt (𝓡 n) x x), ∀ u v : Qa ℝ (Fin n),
        gE.inner y u v = g.inner ((extChartAt (𝓡 n) x).symm y)
          (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm y u)
          (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm y v) := by
  let c := extChartAt (𝓡 n) x
  have hc (y : Qa ℝ (Fin n)) (hy : y ∈ c.target) :
      Qf (𝓡 n) (𝓡 n) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) x hy).contMDiffAt
      (extChartAt_target_mem_nhds' hy)
  have hi (y : Qa ℝ (Fin n)) (hy : y ∈ c.target) :
      (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hy
  obtain ⟨gE, DE, V, hVo, hpV, _, heq⟩ :=
    RiemannianMetric.aIZ (isOpen_extChartAt_target x)
      (mem_extChartAt_target x) (g.c7 c.symm)
      (fun y hy => (g.aii (hc y hy)).contDiffWithinAt)
      (fun y _ u v => g.symm (c.symm y) _ _)
      (fun y hy v hv => by
        apply g.pos (c.symm y)
        intro hzero
        apply hv
        apply (hi y hy).injective
        rw [map_zero]
        convert! hzero using 1)
  refine ⟨gE, DE, ?_⟩
  filter_upwards [hVo.mem_nhds hpV] with y hy u v
  exact congrArg (fun B => B u v) (heq y hy)
namespace aO
private theorem nP4
    (D : aO g) (D' : aO h)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qh (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ u v : Qb (𝓡 n) y,
      g.inner y u v = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    {x : M} (hx : x ∈ U) :
    (∀ u v w z : Qb (𝓡 n) x,
      D.jW x u v w z = D'.jW (f x)
        (mfderiv (𝓡 n) (𝓡 n) f x u) (mfderiv (𝓡 n) (𝓡 n) f x v)
        (mfderiv (𝓡 n) (𝓡 n) f x w) (mfderiv (𝓡 n) (𝓡 n) f x z)) ∧
      D.iQ x = D'.iQ (f x) := by
  let c := extChartAt (𝓡 n) x
  let p := c x
  have hp : c.symm p = x := c.left_inv (mem_extChartAt_source x)
  have hc (y : Qa ℝ (Fin n)) (hy : y ∈ c.target) :
      Qf (𝓡 n) (𝓡 n) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) x hy).contMDiffAt
      (extChartAt_target_mem_nhds' hy)
  have hcp := hc p (mem_extChartAt_target x)
  have hi : ∀ᶠ y in 𝓝 p, (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible := by
    filter_upwards [extChartAt_target_mem_nhds' (mem_extChartAt_target x)] with y hy
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hy
  have hW : ∀ᶠ y in 𝓝 p, y ∈ c.target ∧ c.symm y ∈ U := by
    have hpre := hcp.continuousAt.preimage_mem_nhds (hU.mem_nhds (hp.symm ▸ hx))
    exact inter_mem (extChartAt_target_mem_nhds' (mem_extChartAt_target x)) hpre
  have hderiv (y : Qa ℝ (Fin n))
      (hy : y ∈ c.target ∧ c.symm y ∈ U) :
      mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) y =
        (mfderiv (𝓡 n) (𝓡 n) f (c.symm y)).comp
          (mfderiv (𝓡 n) (𝓡 n) c.symm y) :=
    mfderiv_comp y (((hf _ hy.2).contMDiffAt (hU.mem_nhds hy.2)).mdifferentiableAt
      (by simp)) ((hc y hy.1).mdifferentiableAt (by simp))
  obtain ⟨gE, DE, hE⟩ := sCi g x
  have hEf : ∀ᶠ y in 𝓝 p, ∀ u v : Qa ℝ (Fin n),
      gE.inner y u v = h.inner ((f ∘ c.symm) y)
        (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) y u)
        (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) y v) := by
    filter_upwards [hW, hE] with y hy he u v
    rw [hderiv y hy, he, d7 _ hy.2]
    rfl
  have hif : ∀ᶠ y in 𝓝 p, (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) y).IsInvertible := by
    filter_upwards [hEf] with y hy
    have hb := gE.aXJ h y (fun u v => (hy u v).symm)
    let : FiniteDimensional ℝ (Qb (𝓡 n) y) :=
      VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
        (Qb (𝓡 n) : Qa ℝ (Fin n) → Type _) _
    let : FiniteDimensional ℝ (Qb (𝓡 n) ((f ∘ c.symm) y)) :=
      VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
        (Qb (𝓡 n) : N → Type _) _
    exact ⟨(LinearEquiv.ofBijective
      (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) y).toLinearMap hb).toContinuousLinearEquiv,
      rfl⟩
  have hcf : Qf (𝓡 n) (𝓡 n) ∞ (f ∘ c.symm) p :=
    ((hf _ hW.self_of_nhds.2).contMDiffAt (hU.mem_nhds hW.self_of_nhds.2)).comp p hcp
  constructor
  · obtain ⟨e, he⟩ := hi.self_of_nhds
    intro u v w z
    have hg := DE.cqU D hcp hi hE
      (e.symm u) (e.symm v) (e.symm w) (e.symm z)
    have hh := DE.cqU D' hcf hif hEf
      (e.symm u) (e.symm v) (e.symm w) (e.symm z)
    have heq := hg.symm.trans hh
    rw [hderiv p hW.self_of_nhds, ← he] at heq
    change D.jW (c.symm p)
      (e (e.symm u)) (e (e.symm v)) (e (e.symm w)) (e (e.symm z)) =
        D'.jW (f (c.symm p))
          (mfderiv (𝓡 n) (𝓡 n) f (c.symm p) (e (e.symm u)))
          (mfderiv (𝓡 n) (𝓡 n) f (c.symm p) (e (e.symm v)))
          (mfderiv (𝓡 n) (𝓡 n) f (c.symm p) (e (e.symm w)))
          (mfderiv (𝓡 n) (𝓡 n) f (c.symm p) (e (e.symm z))) at heq
    simp only [ContinuousLinearEquiv.apply_symm_apply] at heq
    exact (congrArg (fun y =>
      D.jW y (show EuclideanSpace ℝ (Fin n) from u)
        (show EuclideanSpace ℝ (Fin n) from v) (show EuclideanSpace ℝ (Fin n) from w)
        (show EuclideanSpace ℝ (Fin n) from z) =
      D'.jW (f y)
        (mfderiv (𝓡 n) (𝓡 n) f y (show EuclideanSpace ℝ (Fin n) from u))
        (mfderiv (𝓡 n) (𝓡 n) f y (show EuclideanSpace ℝ (Fin n) from v))
        (mfderiv (𝓡 n) (𝓡 n) f y (show EuclideanSpace ℝ (Fin n) from w))
        (mfderiv (𝓡 n) (𝓡 n) f y (show EuclideanSpace ℝ (Fin n) from z))) hp).mp heq
  · have hg := DE.em8 D hcp hi hE
    have hh := DE.em8 D' hcf hif hEf
    simpa only [Function.comp_apply, hp] using hg.symm.trans hh
theorem bdj
    (D : aO g) (D' : aO h)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qh (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ u v : Qb (𝓡 n) y,
      g.inner y u v = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    {x : M} (hx : x ∈ U) (u v w z : Qb (𝓡 n) x) :
    D.jW x u v w z = D'.jW (f x)
      (mfderiv (𝓡 n) (𝓡 n) f x u) (mfderiv (𝓡 n) (𝓡 n) f x v)
      (mfderiv (𝓡 n) (𝓡 n) f x w) (mfderiv (𝓡 n) (𝓡 n) f x z) :=
  (nP4 D D' hU hf d7 hx).1 u v w z
theorem bj7
    (D : aO g) (D' : aO h)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qh (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ u v : Qb (𝓡 n) y,
      g.inner y u v = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    {x : M} (hx : x ∈ U) :
    D.iQ x = D'.iQ (f x) :=
  (nP4 D D' hU hf d7 hx).2
end aO
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem d2K (D : aO g) (x : M)
    (v w : Qb (𝓡 n) x) :
    D.jW x v w v w = D.jW x w v w v := by
  rw [D.awa x v w v w,
    D.ayW x w v v w, neg_neg]
theorem e8P (D : aO g) (x : M)
    {ι : Type*} [Fintype ι]
    (b : letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
      Qr ι ℝ (Qb (𝓡 n) x)) :
    D.aF x = ∑ i, ∑ j,
      D.jW x (b i) (b j) (b i) (b j) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let c := g.orthonormalBasis x
  change (∑ i, ∑ j, D.jW x (c i) (c j) (c i) (c j)) = _
  calc
    _ = ∑ j, ∑ i, D.jW x (c i) (c j) (c i) (c j) :=
      Finset.sum_comm
    _ = ∑ j, ∑ i, D.jW x (b i) (c j) (b i) (c j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact bRM
        (D.a3N x (c j) (c j)) c b
    _ = ∑ i, ∑ j, D.jW x (b i) (c j) (b i) (c j) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [d2K D x (b i)]
      exact bRM
        (D.a3N x (b i) (b i)) c b
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Bundle
open scoped Manifold ContDiff
universe u
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
theorem enz (g : RiemannianMetric n M)
    {γ : ℝ → M} {I : Set ℝ} (hI : IsOpen I)
    (hγ : Qh 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I) :
    Qs (fun u => g.cV (γ u)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ u 1)) I := by
  intro u hu
  have hγu := (hγ u hu).contMDiffAt (hI.mem_nhds hu)
  have hv := (Poincare.Manifold.nLO hI hγ u hu).contMDiffAt
    (hI.mem_nhds hu)
  have h := ((g.contMDiff (γ u)).comp u hγu).clm_bundle_apply₂
    (F₃ := ℝ) (E₃ := fun _ : M => ℝ) hv hv
  have hh := (contMDiffAt_totalSpace.mp h).2
  exact Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
    hh.continuousAt.continuousWithinAt
theorem toReal_edist_le_integral_speed (g : RiemannianMetric n M)
    {γ : ℝ → M} {I : Set ℝ} {a b : ℝ}
    (hab : a ≤ b) (hI : IsOpen I) (hsub : Icc a b ⊆ I)
    (hγ : Qh 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I) :
    (g.edist (γ a) (γ b)).toReal ≤ ∫ u in a..b,
      g.cV (γ u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ u 1) := by
  have h := g.eIb hab ((hγ.mono hsub).of_le (by simp))
    ((g.enz hI hγ).mono hsub)
  have hnonneg : 0 ≤ ∫ u in a..b,
      g.cV (γ u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ u 1) :=
    intervalIntegral.integral_nonneg hab (fun _ _ => Real.sqrt_nonneg _)
  simpa only [ENNReal.toReal_ofReal hnonneg] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem tp8
    (D : aO g) {T S : Set M} (hT : Qo T) (hST : S ⊆ T)
    {d : M → ℝ} (hd : Qs d T)
    {L H V : ℝ} (hL : 0 ≤ L) (hV : 0 ≤ V)
    {ι : Type*} (v : ι → (x : M) → Qb (𝓡 n) x)
    (lo hi : ι → M → ℝ)
    (hv : ∀ i x, x ∈ S → g.cV x (v i x) ≤ V)
    (hlocal : ∀ x ∈ T, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ e : ℝ, 0 < e → ∃ f : M → ℝ,
        Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U ∧
        (∀ y ∈ U, |f y - d y| ≤ e) ∧
        (∀ y ∈ U, g.cV y (D.gradient f y) ≤ L) ∧
        (∀ y ∈ U, ∀ w : Qb (𝓡 n) y,
          D.k8 f y w w ≤ H * g.inner y w w) ∧
        ∀ i y, y ∈ U → y ∈ S →
          lo i y ≤ mvfderiv (𝓡 n) f y (v i y) ∧
            mvfderiv (𝓡 n) f y (v i y) ≤ hi i y)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ rho : M → ℝ, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho ∧
      (∀ x ∈ T, |rho x - d x| ≤ ε) ∧
      (∀ x ∈ T, g.cV x (D.gradient rho x) ≤ L + η) ∧
      (∀ x ∈ T, ∀ w : Qb (𝓡 n) x,
        D.k8 rho x w w ≤ (H + η) * g.inner x w w) ∧
      ∀ i x, x ∈ S →
        lo i x - η ≤ mvfderiv (𝓡 n) rho x (v i x) ∧
          mvfderiv (𝓡 n) rho x (v i x) ≤ hi i x + η := by
  classical
  let v' := fun i x => if x ∈ S then v i x else 0
  let lo' := fun i x => if x ∈ S then lo i x else 0
  let hi' := fun i x => if x ∈ S then hi i x else 0
  have hv' (i : ι) (x : M) (_hx : x ∈ T) : g.cV x (v' i x) ≤ V := by
    by_cases hx : x ∈ S
    · simpa only [v', if_pos hx] using hv i x hx
    · simpa [v', hx, RiemannianMetric.cV] using hV
  obtain ⟨rho, jD, zL, oR, aze, hdir⟩ :=
    D.tp2 hT hd hL hV v' lo' hi'
      hv' (by
        intro x hx
        obtain ⟨U, hU, hxU, ha⟩ := hlocal x hx
        refine ⟨U, hU, hxU, ?_⟩
        intro e he
        obtain ⟨f, hf, zL, oR, aze, hdir⟩ := ha e he
        refine ⟨f, hf, zL, oR, aze, ?_⟩
        intro i y hy _
        by_cases hyS : y ∈ S
        · simpa only [v', lo', hi', if_pos hyS] using hdir i y hy hyS
        · simp [v', lo', hi', hyS]) hε hη
  refine ⟨rho, jD, zL, oR, aze, ?_⟩
  intro i x hx
  simpa only [v', lo', hi', if_pos hx] using hdir i x (hST hx)
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem tkz
    (D : aO g) {Ω : Set M} (hΩ : IsOpen Ω)
    {η : M → ℝ} (hη : Continuous η) (hηc : HasCompactSupport η)
    (hηΩ : tsupport η ⊆ Ω) {B b : ℝ} (hB : 0 ≤ B)
    (hsupport : ∀ x, 0 < η x → ∃ (U : Set M) (σ : M → ℝ),
      IsOpen U ∧ x ∈ U ∧ Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ σ U ∧
      σ x = η x ∧ (∀ y ∈ U, σ y ≤ η y) ∧ -B ≤ D.laplacian σ x)
    {F F' : M → ℝ → ℝ}
    (hcont : Qs (Function.uncurry F) (univ ×ˢ Icc 0 b))
    (oD : ∀ t ∈ Ioc 0 b, Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => F x t) Ω)
    (hderiv : ∀ x t, t ∈ Ioc 0 b → Qg (F x) (F' x t) t)
    (alz : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 b, D.laplacian (fun y => F y t) x ≤ F' x t)
    (hnonneg : ∀ x t, t ∈ Icc 0 b → 0 ≤ F x t)
    (oC : ∀ x, η x ≤ F x 0) :
    ∀ x t, t ∈ Icc 0 b → η x - B * t ≤ F x t := by
  let G := fun x t => η x - B * t - F x t
  let G' := fun x t => -B - F' x t
  have hc : Qs (Function.uncurry G) (univ ×ˢ Icc 0 b) :=
    (((hη.comp continuous_fst).continuousOn.sub
      (continuousOn_const.mul continuous_snd.continuousOn)).sub hcont)
  have hd (x : M) (t : ℝ) (ht : t ∈ Ioc 0 b) :
      HasDerivWithinAt (G x) (G' x t) (Icc 0 b) t := by
    have h := ((hasDerivAt_const t (η x)).sub
      ((hasDerivAt_id t).const_mul B)).sub (hderiv x t ht)
    convert! h.hasDerivWithinAt (s := Icc 0 b) using 1
    simp [G']
  have hmax (x : M) (t : ℝ) (ht : t ∈ Ioc 0 b) (hpos : 0 < G x t)
      (hm : ∀ y, G y t ≤ G x t) : G' x t ≤ 0 * G x t := by
    have eKh : 0 < η x := by
      have hu := hnonneg x t ⟨ht.1.le, ht.2⟩
      have hBt := mul_nonneg hB ht.1.le
      dsimp [G] at hpos
      linarith
    have hxΩ : x ∈ Ω := hηΩ (subset_tsupport η (ne_of_gt eKh))
    obtain ⟨U, σ, hU, hxU, hσ, hση, d2R, ab7⟩ := hsupport x eKh
    obtain ⟨χ, hχ, hχσ⟩ := Poincare.Manifold.cXY hU hσ hxU
    obtain ⟨ψ, hψ, hψF⟩ :=
      Poincare.Manifold.cXY hΩ (oD t ht) hxΩ
    have hm' : IsLocalMax (fun z => χ z - ψ z) x := by
      filter_upwards [hχσ, hψF, hU.mem_nhds hxU] with z hzχ hzψ hzU
      change χ z - ψ z ≤ χ x - ψ x
      rw [hzχ, hzψ, hχσ.self_of_nhds, hψF.self_of_nhds, hση]
      have h := hm z
      dsimp [G] at h
      linarith [d2R z hzU]
    have hl := D.laplacian_nonpos_of_isLocalMax (hχ.sub hψ) hm'
    rw [D.laplacian_sub hχ hψ,
      D.aUf hχσ,
      D.aUf hψF] at hl
    have hh := alz x hxΩ t ht
    dsimp [G']
    simp only [zero_mul]
    linarith
  have acM := Poincare.acI.jmQ
    hηc hc hd hmax
    (fun x => by simpa [G] using sub_nonpos.mpr (oC x))
    (fun x hx t ht => by
      dsimp [G]
      rw [image_eq_zero_of_notMem_tsupport hx]
      have h := hnonneg x t ht
      have hBt := mul_nonneg hB ht.1
      linarith)
  intro x t ht
  exact sub_nonpos.mp (acM x t ht)
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aO
theorem n8u
    {n : ℕ} {M : Type u} [Qc M] [T2Space M]
    [Qe (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    (hn : 0 < n) {k A B : ℝ} (hk : 0 ≤ k) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (m5 : ∀ x (v : Qb (𝓡 n) x), -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : Set M} (hΩ : IsOpen Ω) {u : ℝ × M → ℝ}
    (hu : Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ u (Ioi 0 ×ˢ Ω))
    (hpos : ∀ t, 0 < t → ∀ x ∈ Ω, 0 < u (t, x))
    (alz : ∀ t, 0 < t → ∀ x ∈ Ω, Qg (fun s => u (s, x))
      (D.laplacian (fun y => u (t, y)) x) t)
    {η : M → ℝ} (hηs : Continuous η) (hηc : HasCompactSupport η)
    (hηΩ : tsupport η ⊆ Ω) (hη : ∀ x, η x ∈ Icc 0 1)
    (hsupport : ∀ x, 0 < η x → ∃ (U : Set M) (σ : M → ℝ),
      IsOpen U ∧ x ∈ U ∧ Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ σ U ∧
      σ x = η x ∧ (∀ y ∈ U, σ y ≤ η y) ∧
      g.inner x (D.gradient σ x) (D.gradient σ x) ≤ A * η x ∧
      -B ≤ D.laplacian σ x) :
    ∀ t, 0 < t → ∀ x ∈ Ω,
      t * η x * (g.inner x (D.gradient (fun y => Real.log (u (t, y))) x)
          (D.gradient (fun y => Real.log (u (t, y))) x) -
        2 * deriv (fun s => Real.log (u (s, x))) t) ≤
      4 * (n : ℝ) * (1 + (B + ((n : ℝ) + 2) * A + k) * t) := by
  classical
  let f := fun p : ℝ × M => Real.log (u p)
  let w := fun t x => g.inner x (D.gradient (fun y => f (t, y)) x)
    (D.gradient (fun y => f (t, y)) x)
  let q := fun t x => 2 * (-D.laplacian (fun y => f (t, y)) x) + (1 - 2) * w t x
  let Q := fun t x => if x ∈ Ω then q t x else 0
  have hf (t : ℝ) (ht : 0 < t) (x : M) (hx : x ∈ Ω) :
      Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ f (t, x) :=
    gpY
      (hu.contMDiffAt ((isOpen_Ioi.prod hΩ).mem_nhds ⟨ht, hx⟩)) (hpos t ht x hx)
  have heq : ∀ t, 0 < t → ∀ x ∈ Ω,
      q t x = w t x - 2 * deriv (fun s => f (s, x)) t :=
    (D.n8v hn m5 hΩ hu hpos alz 2).1
  have hqs (t : ℝ) (ht : 0 < t) (x : M) (hx : x ∈ Ω) :
      Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => q p.1 p.2) (t, x) := by
    have hw := D.jgR (hf t ht x hx)
    have hd := Poincare.Manifold.cNZ (hf t ht x hx)
    apply (hw.sub (contMDiffAt_const.mul hd)).congr_of_eventuallyEq
    filter_upwards [(isOpen_Ioi.prod hΩ).mem_nhds ⟨ht, hx⟩] with p hp
    exact heq p.1 hp.1 p.2 hp.2
  have oD (t : ℝ) (ht : 0 < t) : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (q t) Ω :=
    fun y hy => ((hqs t ht y hy).comp y
      (contMDiffAt_const.prodMk contMDiffAt_id)).contMDiffWithinAt
  have fGH (t : ℝ) {x : M} (hx : x ∈ Ω) : Q t =ᶠ[𝓝 x] q t := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    simp only [Q, if_pos hy]
  have hcont : Qs (fun p : M × ℝ => η p.1 * Q p.2 p.1)
      (univ ×ˢ Ioi 0) := by
    intro p hp
    by_cases hx : p.1 ∈ Ω
    · have hswap : Qf ((𝓡 n).prod 𝓘(ℝ, ℝ))
          (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ Prod.swap p :=
        contMDiffAt_snd.prodMk contMDiffAt_fst
      have hh := (hqs p.2 hp.2 p.1 hx).comp p hswap
      have hc : ContinuousAt (fun z : M × ℝ => q z.2 z.1) p := hh.continuousAt
      apply ContinuousAt.continuousWithinAt
      apply (((hηs.comp continuous_fst).continuousAt).mul hc).congr_of_eventuallyEq
      filter_upwards [continuousAt_fst.eventually (hΩ.mem_nhds hx)] with z hz
      change z.1 ∈ Ω at hz
      simp only [Q, if_pos hz, Pi.mul_apply, Function.comp_apply]
    · have hz := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hηΩ h))
      apply ContinuousAt.continuousWithinAt
      apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [continuousAt_fst.eventually hz] with z hz
      simp only [hz, Pi.zero_apply, zero_mul]
  have hderiv (x : M) (t : ℝ) (ht : 0 < t) :
      Qg (fun s => Q s x) (deriv (fun s => Q s x) t) t := by
    by_cases hx : x ∈ Ω
    · have hh := (hqs t ht x hx).comp t
        (contMDiffAt_id.prodMk (contMDiffAt_const (c := x)))
      dsimp only [Q]
      simp only [if_pos hx]
      exact (hh.contDiffAt.differentiableAt (by simp)).hasDerivAt
    · simp only [Q, if_neg hx, deriv_const]
      exact hasDerivAt_const t 0
  have hbound := Poincare.acI.tk6
    (q := fun x t => Q t x) (qt := fun x t => deriv (fun s => Q s x) t)
    (Nat.cast_pos.mpr hn) (show 0 ≤ B + ((n : ℝ) + 2) * A by positivity) hk
    hηc hη hcont hderiv (fun x t ht kSY hmax => ?_)
  · intro t ht x hx
    have h := hbound x t ht
    simpa only [Q, if_pos hx, heq t ht x hx] using h
  · have eKh : 0 < η x := lt_of_le_of_ne (hη x).1 (by
      intro he; rw [← he, zero_mul] at kSY; exact (lt_irrefl 0) kSY)
    have hx : x ∈ Ω := hηΩ (subset_tsupport η (Function.mem_support.mpr eKh.ne'))
    have hqpos : 0 < q t x := by
      simpa only [Q, if_pos hx] using (mul_pos_iff_of_pos_left eKh).mp kSY
    obtain ⟨U, σ, hU, hxU, hσ, hση, d2R, hg, hl⟩ := hsupport x eKh
    obtain ⟨χ, hχ, he⟩ := Poincare.Manifold.cXY hU hσ hxU
    obtain ⟨F, hF, hFq⟩ := Poincare.Manifold.cXY hΩ (oD t ht) hx
    have hχη : χ x = η x := he.self_of_nhds.trans hση
    have aos : F x = q t x := hFq.self_of_nhds
    have oR : D.gradient χ x = D.gradient σ x := by
      unfold gradient
      rw [Poincare.aMc he]
    have hlocal : IsLocalMax (fun y => χ y * F y) x := by
      have iJ := (oD t ht).continuousOn.continuousAt
        (hΩ.mem_nhds hx) |>.eventually (eventually_gt_nhds hqpos)
      filter_upwards [he, hFq, fGH t hx, hU.mem_nhds hxU, iJ] with y hey hFy hQy hy hqy
      rw [hey, hFy, hχη, aos]
      exact (mul_le_mul_of_nonneg_right (d2R y hy) hqy.le).trans (by
        simpa only [hQy, Q, if_pos hx] using hmax y)
    have aoC := (D.n8v hn m5 hΩ hu hpos alz 2).2 t ht x hx
    have bxg : mvfderiv (𝓡 n) F x = mvfderiv (𝓡 n) (q t) x :=
      Poincare.aMc hFq
    have tk7 := D.aUf hFq
    have hb := D.tk8 hn hχ hF hlocal
      (hχη.symm ▸ eKh) (hχη.symm ▸ (hη x).2) (aos.symm ▸ hqpos.le) hA hk
      (by simpa only [oR, hχη] using hg)
      (by simpa only [D.aUf he] using hl)
      (show F x = -2 * D.laplacian (fun y => f (t, y)) x - w t x by
        rw [aos]; dsimp [q]; ring)
      (qt := deriv (fun s => Q s x) t)
      (by simpa only [Q, if_pos hx, bxg, tk7] using aoC)
    simpa only [hχη, aos, Q, if_pos hx] using hb
end PoincareMT.aO
end
section
open Set
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
omit [Qd (𝓡 n) ∞ M] in
set_option backward.isDefEq.respectTransparency false in
lemma tlj
    {f : ℝ × M → ℝ} {γ : ℝ → M} {a δ s : ℝ}
    (hf : Qv (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) f (a + δ * s, γ s))
    (hγ : Qv 𝓘(ℝ, ℝ) (𝓡 n) γ s) :
    Qg (fun r => f (a + δ * r, γ r))
      (δ * deriv (fun t => f (t, γ s)) (a + δ * s) +
        mvfderiv (𝓡 n) (fun x => f (a + δ * s, x)) (γ s)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)) s := by
  have ht : Qg (fun r : ℝ => a + δ * r) δ s := by
    simpa using ((hasDerivAt_id s).const_mul δ).const_add a
  have abf := ht.hasFDerivAt.hasMFDerivAt.prodMk hγ.hasMFDerivAt
  have h := (hf.hasMFDerivAt.comp s abf).hasFDerivAt.hasDerivAt
  change Qg (fun r => f (a + δ * r, γ r))
    (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) f (a + δ * s, γ s)
      ((1 : ℝ) • δ, mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)) s at h
  rw [one_smul, mfderiv_prod_eq_add_apply hf] at h
  rw [mfderiv_eq_fderiv] at h
  change Qg (fun r => f (a + δ * r, γ r))
    ((fderiv ℝ (fun t => f (t, γ s)) (a + δ * s)) δ +
      mvfderiv (𝓡 n) (fun x => f (a + δ * s, x)) (γ s)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)) s at h
  rw [fderiv_eq_smul_deriv, smul_eq_mul] at h
  exact h
lemma tlk (D : aO g) (f : M → ℝ)
    (x : M) (v : Qb (𝓡 n) x) {δ : ℝ} (hδ : 0 < δ) :
    -(g.inner x v v / (2 * δ)) ≤
      δ / 2 * g.inner x (D.gradient f x) (D.gradient f x) +
        mvfderiv (𝓡 n) f x v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have h : 0 ≤ g.inner x (δ • D.gradient f x + v) (δ • D.gradient f x + v) := by
    change 0 ≤ inner ℝ (δ • D.gradient f x + v) (δ • D.gradient f x + v)
    exact real_inner_self_nonneg
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at h
  rw [g.symm x v (D.gradient f x)] at h
  simp only [D.aha] at h ⊢
  apply (neg_le_iff_add_nonneg).mpr
  apply (nonneg_of_mul_nonneg_left (b := 2 * δ) ?_ (by positivity))
  field_simp
  nlinarith
set_option backward.isDefEq.respectTransparency false in
lemma n8x (D : aO g)
    {Ω : Set M} (hΩ : IsOpen Ω) {f : ℝ × M → ℝ}
    (hf : Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ f (Ioi 0 ×ˢ Ω))
    {γ : ℝ → M} (hγ : Qh 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc 0 1))
    (hγΩ : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ Ω)
    {c B L : ℝ}
    (hbound : ∀ t, 0 < t → ∀ s ∈ Icc (0 : ℝ) 1,
      g.inner (γ s) (D.gradient (fun y => f (t, y)) (γ s))
        (D.gradient (fun y => f (t, y)) (γ s)) -
          2 * deriv (fun r => f (r, γ s)) t ≤ 2 * c / t + 2 * B)
    (oM : ∀ s ∈ Ioo (0 : ℝ) 1,
      g.inner (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) ≤ L ^ 2)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    f (a, γ 0) ≤ f (b, γ 1) + c * Real.log (b / a) +
      B * (b - a) + L ^ 2 / (2 * (b - a)) := by
  let δ := b - a
  have hδ : 0 < δ := sub_pos.mpr hab
  let t := fun s : ℝ => a + δ * s
  have ht (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : 0 < t s :=
    add_pos_of_pos_of_nonneg ha (mul_nonneg hδ.le hs.1)
  let K := B * δ + L ^ 2 / (2 * δ)
  let F := fun s => f (t s, γ s) + c * Real.log (t s) + K * s
  have fGI : Continuous t := continuous_const.add (continuous_const.mul continuous_id)
  have hcont : Qs F (Icc 0 1) := by
    apply ((hf.continuousOn.comp (fGI.continuousOn.prodMk hγ.continuousOn)
      (fun s hs => ⟨ht s hs, hγΩ s hs⟩)).add
        ((Real.continuousOn_log.comp fGI.continuousOn
          (fun s hs => (ht s hs).ne')).const_mul c)).add
            (continuous_const.mul continuous_id).continuousOn
  have hderiv (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      Qg F
        (δ * deriv (fun r => f (r, γ s)) (t s) +
          mvfderiv (𝓡 n) (fun y => f (t s, y)) (γ s)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) + c * (δ / t s) + K) s := by
    have hfs := (hf.contMDiffAt (x := (t s, γ s))
      ((isOpen_Ioi.prod hΩ).mem_nhds
        ⟨ht s (Ioo_subset_Icc_self hs), hγΩ s (Ioo_subset_Icc_self hs)⟩))
    have hγs := (hγ s (Ioo_subset_Icc_self hs)).contMDiffAt (Icc_mem_nhds hs.1 hs.2)
    have hd := tlj
      (hfs.mdifferentiableAt (by simp)) (hγs.mdifferentiableAt one_ne_zero)
    have hdt : Qg t δ s := by
      simpa [t] using ((hasDerivAt_id s).const_mul δ).const_add a
    convert! (hd.add
      ((hdt.log (ht s (Ioo_subset_Icc_self hs)).ne').const_mul c)).add
        ((hasDerivAt_id s).const_mul K) using 1
    simp only [t, mul_one]
  have hmono : MonotoneOn F (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1) hcont
    · intro s hs
      exact (hderiv s (by simpa only [interior_Icc] using hs)).hasDerivWithinAt
    · intro s hs
      have hs' : s ∈ Ioo (0 : ℝ) 1 := by simpa only [interior_Icc] using hs
      have hq := hbound (t s) (ht s (Ioo_subset_Icc_self hs')) s (Ioo_subset_Icc_self hs')
      have hsq := D.tlk (fun y => f (t s, y)) (γ s)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) hδ
      have hv := div_le_div_of_nonneg_right (oM s hs') (show 0 ≤ 2 * δ by positivity)
      have he : 2 * c / t s = 2 * (c / t s) := by ring
      rw [he] at hq
      have abK := mul_le_mul_of_nonneg_left hq (show 0 ≤ δ / 2 by positivity)
      dsimp only [K]
      rw [show c * (δ / t s) = δ * (c / t s) by ring]
      nlinarith
  have j6 := hmono (by simp) (by simp) (by norm_num : (0 : ℝ) ≤ 1)
  have ht0 : t 0 = a := by simp [t]
  have ht1 : t 1 = b := by dsimp [t, δ]; ring
  dsimp only [F] at j6
  rw [ht0, ht1, mul_zero, mul_one] at j6
  rw [Real.log_div (ne_of_gt (ha.trans hab)) ha.ne']
  dsimp only [K, δ] at j6
  linarith
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.Homothety
variable {n : ℕ} {M : Type*} {N : Type*}
  [Qc M] [Qe (Qa ℝ (Fin n)) M]
  [Qd (𝓡 n) ∞ M] [T3Space M] [Qm M] [Qq M]
  [Qc N] [Qe (Qa ℝ (Fin n)) N]
  [Qd (𝓡 n) ∞ N] [T3Space N] [Qm N] [Qq N]
theorem b4U
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Diffeomorph (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hQ : 0 < Q)
    (hf : ame g h f Q) : aI5 g h f Q where
  n16 := hm5 g h f Q hQ hf
  n17 := s58 g h f Q hQ hf
  fFG a b _ γ hγ := dkN g h f Q hQ hf γ a b hγ
  edist_eq := b0d g h f Q hQ hf
  ceW := homothety_ball_image g h f Q hQ hf
  fbh := jkO g h f Q hQ hf
  s59 _ := f.toHomeomorph.isCompact_image
  n18 := s57 g h f Q hQ hf
  b4V := homothety_volume_image g h f Q hQ hf
  a9U := n19 g h f Q hf
  jkG := n2a g h f Q hf
  dNA := d4j g h f Q hf
  b86 := cGE g h f Q hQ hf
  scalar_eq := bgV g h f Q hQ hf
  fbi := dkO g h f Q hQ hf
  bEU := b4W g h f Q hQ hf
  s6a := s6b g h f Q hQ hf
  s6c := s6d g h f Q hQ hf
  jkP := n2b g h f Q hQ hf
  p2Y_iff := s6f g h f Q hQ hf
  s6g := s6h g h f Q hQ hf
end PoincareMT.Homothety
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.LoopSpace
variable {M : Type u} [Qc M] [T2Space M]
  [Qe lQ M] [Qd (𝓡 3) ∞ M]
theorem sGO (g : RiemannianMetric 3 M)
    (hcompact : Qo (univ : Set M)) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧
      ∀ γ : yW (M := M), ayZ g γ < ρ →
        ∃ D : aok g γ, D.area ≤ K * ayZ g γ := by
  obtain ⟨C, U, A, B, hU, hdiag, hA, hB, h0, h1, hC, ht, hq⟩ :=
    sF9 g hcompact
  obtain ⟨ρ, hρ, tO⟩ := nRg g hcompact hU
    (fun p => hdiag (by rfl : (p, p) ∈ diagonal M))
  obtain ⟨H, hH, aDT⟩ := jgx
  refine ⟨ρ, H * A * B, hρ, mul_nonneg (mul_nonneg hH hA) hB, ?_⟩
  intro γ hγ
  let p := γ dME
  have hpair (z : q9) : (p, γ z) ∈ U := tO γ hγ z
  have hangle (t : ℝ) : (p, qo γ t) ∈ U := by
    have heq : qo γ t = γ ⟨lO t, amC t⟩ :=
      γ.boundary ⟨lO t, amC t⟩
    rw [heq]
    exact hpair _
  have hF : Qk (𝓡 2) (𝓡 3) 1 (b85 C p γ) :=
    sGI C p γ (fun z => h1 _ (hpair z))
      (fun t z => hC _ ⟨t.property, hpair z⟩)
  refine ⟨jgv g γ (b85 C p γ) hF
    (sGJ C h0 p γ), ?_⟩
  rw [sF0]
  exact sGl g C p γ hF
    (fun s hs t => hC _ ⟨hs, hangle t⟩) hA hH
    (fun s hs t => ht _ ⟨hs, hangle t⟩)
    (fun s hs t => hq _ ⟨hs, hangle t⟩) aDT
theorem gl4 (g : RiemannianMetric 3 M)
    (hcompact : Qo (univ : Set M)) (η : ℝ) (hη : 0 < η) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ < η / 2 ∧
      ∀ γ : yW (M := M), ayZ g γ < ζ →
        ∃ D : aok g γ, D.area < η := by
  obtain ⟨ρ, K, hρ, hK, aAc⟩ := sGO g hcompact
  have hK1 : 0 < K + 1 := by linarith
  let ζ := min ρ (min (η / 4) (η / (K + 1)))
  have hζ : 0 < ζ := lt_min hρ (lt_min (div_pos hη (by norm_num)) (div_pos hη hK1))
  have hζη : ζ < η / 2 :=
    (min_le_right ρ _ |>.trans (min_le_left _ _)).trans_lt (by linarith)
  refine ⟨ζ, hζ, hζη, ?_⟩
  intro γ hγ
  obtain ⟨D, hD⟩ := aAc γ (hγ.trans_le (min_le_left _ _))
  refine ⟨D, ?_⟩
  have hlen : ayZ g γ < η / (K + 1) :=
    hγ.trans_le (min_le_right ρ _ |>.trans (min_le_right _ _))
  have hmul := (lt_div_iff₀ hK1).mp hlen
  have hnonneg := jgq g γ
  nlinarith
end PoincareMT.LoopSpace
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory VectorField
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aO
end PoincareMT.aO
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
set_option backward.isDefEq.respectTransparency false
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M P : Type*} [Qc M] [Qc P]
  [Qe (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [Qe (Qa ℝ (Fin (n+1))) P] [Qd (𝓡 (n+1)) ∞ P]
  (g : RiemannianMetric n M) (G : RiemannianMetric (n+1) P)
  (D : aO G)
  (e : (M × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ,ℝ), 𝓡 (n+1)⟯ P)
  (d7 : ∀ (z : M × ℝ) (v w : Qb ((𝓡 n).prod 𝓘(ℝ,ℝ)) z),
    G.inner (e z)
      (mfderiv ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+1)) e z v)
      (mfderiv ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+1)) e z w) =
      g.inner z.1 v.1 w.1 + v.2*w.2)
omit [Qd (𝓡 n) ∞ M] [Qd (𝓡 (n+1)) ∞ P] in
private theorem sWY (z : M × ℝ)
    (v : Qb ((𝓡 n).prod 𝓘(ℝ,ℝ)) z) :
    mfderiv (𝓡 (n+1)) ((𝓡 n).prod 𝓘(ℝ,ℝ)) e.symm (e z)
      (mfderiv ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+1)) e z v) = v := by
  have hh := mfderiv_comp z (e.symm.contMDiff.mdifferentiable (by simp) _)
    (e.contMDiff.mdifferentiable (by simp) _)
  have hid : (e.symm : P → M × ℝ) ∘ e = id := funext e.symm_apply_apply
  rw [hid, mfderiv_id] at hh
  exact (congrArg (fun L => L v) hh).symm
omit [Qd (𝓡 n) ∞ M] [Qd (𝓡 (n+1)) ∞ P] in
private theorem hb9 (z : M × ℝ) :
    Function.Surjective (mfderiv ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+1)) e z) := by
  intro w
  refine ⟨mfderiv (𝓡 (n+1)) ((𝓡 n).prod 𝓘(ℝ,ℝ)) e.symm (e z) w, ?_⟩
  have hh := mfderiv_comp (e z) (e.contMDiff.mdifferentiable (by simp) _)
    (e.symm.contMDiff.mdifferentiable (by simp) _)
  have hid : (e : M × ℝ → P) ∘ e.symm = id := funext e.apply_symm_apply
  rw [hid, mfderiv_id, e.symm_apply_apply] at hh
  exact (congrArg (fun L => L w) hh).symm
include d7 in
private theorem nX6 (z : M × ℝ) :
    D.gradient (Prod.snd ∘ e.symm) (e z) =
      mfderiv ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+1)) e z (0,1) := by
  apply (G.akx (e z)).injective
  ext w
  obtain ⟨v, rfl⟩ := hb9 e z w
  rw [D.aha, d7]
  change mfderiv (𝓡 (n+1)) 𝓘(ℝ,ℝ) (Prod.snd ∘ e.symm) (e z)
    (mfderiv ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+1)) e z v) = _
  rw [mfderiv_comp_apply _ mdifferentiableAt_snd
    (e.symm.contMDiff.mdifferentiable (by simp) _), sWY e z v,
    mfderiv_snd]
  simp
  rfl
private noncomputable def cyG (t : ℝ) (z : P) : P :=
  e ((e.symm z).1, 2*t - (e.symm z).2)
omit [Qd (𝓡 n) ∞ M] [Qd (𝓡 (n+1)) ∞ P] in
private theorem kN0 (t : ℝ) :
    Qk (𝓡 (n+1)) (𝓡 (n+1)) ∞ (cyG e t) := by
  exact e.contMDiff.comp ((contMDiff_fst.comp e.symm.contMDiff).prodMk
    (contMDiff_const.sub (contMDiff_snd.comp e.symm.contMDiff)))
omit [Qd (𝓡 n) ∞ M] [Qd (𝓡 (n+1)) ∞ P] in
private theorem jjm (t : ℝ) (z : M × ℝ)
    (v : Qb ((𝓡 n).prod 𝓘(ℝ,ℝ)) z) :
    mfderiv (𝓡 (n+1)) (𝓡 (n+1)) (cyG e t) (e z)
      (mfderiv ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+1)) e z v) =
    mfderiv ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+1)) e (z.1, 2*t-z.2) (v.1,-v.2) := by
  let j : M × ℝ → M × ℝ := fun z => (z.1, 2*t-z.2)
  have hj : Qk ((𝓡 n).prod 𝓘(ℝ,ℝ)) ((𝓡 n).prod 𝓘(ℝ,ℝ)) ∞ j :=
    contMDiff_fst.prodMk (contMDiff_const.sub contMDiff_snd)
  have heq : cyG e t ∘ e = e ∘ j := by
    ext z
    simp [cyG, j]
  have hd := mfderiv_comp_apply z
    ((kN0 e t).mdifferentiable (by simp) _) (e.contMDiff.mdifferentiable (by simp) _) v
  rw [heq, mfderiv_comp_apply z (e.contMDiff.mdifferentiable (by simp) _)
    (hj.mdifferentiable (by simp) _)] at hd
  rw [← hd]
  congr 1
  change mfderiv ((𝓡 n).prod 𝓘(ℝ,ℝ)) ((𝓡 n).prod 𝓘(ℝ,ℝ))
    (fun z : M × ℝ => (z.1, 2*t-z.2)) z v = _
  change Qa ℝ (Fin n) × ℝ at v
  rw [mfderiv_prodMk (f := Prod.fst) (g := fun z : M × ℝ => 2*t-z.2) mdifferentiableAt_fst
    (mdifferentiableAt_const.sub mdifferentiableAt_snd)]
  change (mfderiv ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 n) Prod.fst z v,
    mfderiv ((𝓡 n).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) (fun z : M × ℝ => 2*t-z.2) z v) = _
  erw [mfderiv_sub (f := fun _ : M × ℝ => 2*t) (g := Prod.snd) mdifferentiableAt_const mdifferentiableAt_snd, mfderiv_const,
    mfderiv_fst, mfderiv_snd]
  change (v.1, 0-v.2) = (v.1,-v.2)
  simp
include d7 in
private theorem sWZ (t : ℝ) (x : P)
    (v w : Qb (𝓡 (n+1)) x) :
    G.inner x v w = G.inner (cyG e t x)
      (mfderiv (𝓡 (n+1)) (𝓡 (n+1)) (cyG e t) x v)
      (mfderiv (𝓡 (n+1)) (𝓡 (n+1)) (cyG e t) x w) := by
  obtain ⟨z,rfl⟩ := e.surjective x
  obtain ⟨a,rfl⟩ := hb9 e z v
  obtain ⟨b,rfl⟩ := hb9 e z w
  erw [jjm e, jjm e, d7]
  have he : cyG e t (e z) = e (z.1,2*t-z.2) := by
    simp [cyG]
  erw [he, d7]
  change g.inner z.1 a.1 b.1 + a.2*b.2 =
    g.inner z.1 a.1 b.1 + (-a.2)*(-b.2)
  ring
omit [Qd (𝓡 n) ∞ M] [Qd (𝓡 (n+1)) ∞ P] in
private theorem nX7 (t : ℝ) :
    Function.Involutive (cyG e t) := by
  intro x
  simp only [cyG, e.symm_apply_apply]
  have he : 2*t-(2*t-(e.symm x).2) = (e.symm x).2 := by ring
  rw [he]
  exact e.apply_symm_apply x
omit [Qd (𝓡 n) ∞ M] [Qd (𝓡 (n+1)) ∞ P] in
private theorem sW0 (t : ℝ) (x : P) :
    (mfderiv (𝓡 (n+1)) (𝓡 (n+1)) (cyG e t) x).IsInvertible := by
  let J := cyG e t
  have hj := kN0 e t
  have hinv : J ∘ J = id := funext (nX7 e t)
  have hc (y : P) := mfderiv_comp y (hj.mdifferentiable (by simp) _) (hj.mdifferentiable (by simp) _)
  have h₁ := hc x
  have h₂ := hc (J x)
  rw [show (cyG e t ∘ cyG e t) = id from hinv, mfderiv_id] at h₁ h₂
  rw [nX7 e t x] at h₂
  exact ContinuousLinearMap.IsInvertible.of_inverse h₂.symm h₁.symm
include d7 in
private theorem sW1 (z : M × ℝ)
    (v w : Qb (𝓡 n) z.1) :
    D.k8 (Prod.snd ∘ e.symm) (e z)
      (mfderiv ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+1)) e z (v,0))
      (mfderiv ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+1)) e z (w,0)) = 0 := by
  let h : P → ℝ := Prod.snd ∘ e.symm
  have hh : Qk (𝓡 (n+1)) 𝓘(ℝ,ℝ) ∞ h := contMDiff_snd.comp e.symm.contMDiff
  have he : h ∘ cyG e z.2 = fun y => 2*z.2 + (-1)*h y := by
    ext y
    simp only [Function.comp_apply, h, cyG, e.symm_apply_apply]
    ring
  have hp := D.cx3 D
    (kN0 e z.2 (e z))
    (Filter.Eventually.of_forall (sW0 e z.2))
    (Filter.Eventually.of_forall (sWZ g G e d7 z.2))
    (hh _) (mfderiv ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+1)) e z (v,0))
    (mfderiv ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+1)) e z (w,0))
  rw [he, D.e82 (by simpa using (hh (e z)).neg),
    D.ceg, jjm e, jjm e] at hp
  have hz : 2*z.2-z.2 = z.2 := by ring
  have hfix : cyG e z.2 (e z) = e z := by
    simp [cyG, hz]
  simp only [neg_zero] at hp
  erw [hz, Prod.mk.eta, hfix] at hp
  change D.k8 h (e z) _ _ = 0
  linarith
include d7 in
theorem jji :
    aJ6 D (Prod.snd ∘ e.symm) ∧
      aIC D (Prod.snd ∘ e.symm) := by
  let h : P → ℝ := Prod.snd ∘ e.symm
  have hh : Qk (𝓡 (n+1)) 𝓘(ℝ,ℝ) ∞ h := contMDiff_snd.comp e.symm.contMDiff
  have hu : aJ6 D h := by
    intro x
    obtain ⟨z,rfl⟩ := e.surjective x
    erw [nX6 g G D e d7, d7]
    simp
  refine ⟨hu, ?_⟩
  intro x v w
  obtain ⟨z,rfl⟩ := e.surjective x
  obtain ⟨a,rfl⟩ := hb9 e z v
  obtain ⟨b,rfl⟩ := hb9 e z w
  let A := mfderiv ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+1)) e z
  let N := D.gradient h (e z)
  have hN : N = A (0,1) := nX6 g G D e d7 z
  have hz (v : Qb (𝓡 (n+1)) (e z)) : D.k8 h (e z) v N = 0 := by
    have hv := D.emE (hh (e z)) v
    have hfun : (fun y => G.inner y (D.gradient h y) (D.gradient h y)) = fun _ => 1 :=
      funext hu
    rw [hfun, mvfderiv_const] at hv
    change (0 : ℝ) = 2 * D.k8 h (e z) v N at hv
    linarith
  have hz' (v : Qb (𝓡 (n+1)) (e z)) : D.k8 h (e z) N v = 0 :=
    (D.dL0 hh _ _ _).trans (hz v)
  have hsplit (a : Qa ℝ (Fin n) × ℝ) :
      a = (a.1,0) + a.2 • ((0,1) : Qa ℝ (Fin n) × ℝ) := by
    ext <;> simp
  have ha : A a = A (a.1,0) + a.2 • N := by
    rw [hN, ← map_smul, ← map_add]
    congr 1
    change a = (a.1,0) + a.2 • ((0,1) : Qa ℝ (Fin n) × ℝ)
    exact hsplit a
  have hb : A b = A (b.1,0) + b.2 • N := by
    rw [hN, ← map_smul, ← map_add]
    congr 1
    change b = (b.1,0) + b.2 • ((0,1) : Qa ℝ (Fin n) × ℝ)
    exact hsplit b
  have kN1 (u v : Qb (𝓡 (n+1)) (e z)) :
      D.k8 h (e z) u v =
        G.inner (e z) (D.connection (D.gradient h) (e z) u) v :=
    D.aHf (hh (e z)) u v
  change D.k8 h (e z) (A a) (A b) = 0
  rw [ha,hb]
  simp only [kN1, map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul]
  have ha7 := sW1 g G D e d7 z a.1 b.1
  rw [kN1] at ha7
  have hz₁ := hz (A (a.1,0))
  have hz₂ := hz' (A (b.1,0))
  have hz₃ := hz N
  rw [kN1] at hz₁ hz₂ hz₃
  change G.inner (e z) (D.connection (D.gradient h) (e z) (A (a.1,0)))
      (A (b.1,0)) = 0 at ha7
  rw [ha7, hz₁, hz₂, hz₃]
  ring
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter
open scoped Manifold ContDiff Topology
universe u
noncomputable section
namespace PoincareMT.q6
local notation "E" => aW
local notation "T" => TangentSpace (𝓡 2) (M := aZ)
local notation "V" => (fun p : aZ => T p →L[ℝ] T p →L[ℝ] ℝ)
local instance aeYc (p : aZ) :
    Qi (T p) :=
  inferInstanceAs (Qi E)
local instance aeYd (p : aZ) : Qn ℝ (T p) :=
  inferInstanceAs (Qn ℝ E)
local instance aeYe :
    ∀ p : aZ, ContinuousAdd (T p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (E →L[ℝ] ℝ))
theorem sO3
    {n : ℕ} {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) {f : aZ → M} {p : aZ}
    (hf : Qf (𝓡 2) (𝓡 n) 1 f p) :
    Qf (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
        (aGB (n := 2) g f x)) p := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let F := Qa ℝ (Fin n)
  let TM := Qb (𝓡 n) (M := M)
  let A := inTangentCoordinates (𝓡 2) (𝓡 n) id f (mfderiv (𝓡 2) (𝓡 n) f) p
  let B := fun y => ContinuousLinearMap.inCoordinates F TM (F →L[ℝ] ℝ)
    (fun z => TM z →L[ℝ] ℝ) (f p) y (f p) y (g.inner y)
  have hA : Qf (𝓡 2) 𝓘(ℝ, E →L[ℝ] F) 0 A p :=
    hf.mfderiv_const (by norm_num)
  have hB : Qf (𝓡 n) 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) 0 B (f p) :=
    (((contMDiffAt_hom_bundle _).mp (g.contMDiff (f p))).2).of_le (by simp)
  have zF := (hA.clm_precomp (F₃ := ℝ)).clm_comp
    ((hB.comp p (hf.of_le (by norm_num))).clm_comp hA)
  apply zF.congr_of_eventuallyEq
  have hx := (trivializationAt E T p).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E T p)
  have hy := hf.continuousAt.preimage_mem_nhds
    ((trivializationAt F TM (f p)).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F TM (f p)))
  filter_upwards [hx, hy] with x hx hy
  exact gm6 g f hx hy
theorem nU4 (B : (p : aZ) → V p)
    {p : aZ}
    (hB : ContinuousAt (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (B x)) p)
    (hpos : ∀ v : T p, v ≠ 0 → 0 < B p v v) :
    ∀ᶠ x in 𝓝 p, ∀ v : T x, v ≠ 0 → 0 < B x v v := by
  let e := trivializationAt E T p
  have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt E T p
  let C := fun x => ContinuousLinearMap.inCoordinates E T (E →L[ℝ] ℝ)
    (fun y => T y →L[ℝ] ℝ) p x p x (B x)
  have hC : ContinuousAt C p := by
    simp only [continuousAt_hom_bundle] at hB
    exact hB.2
  have nU5 {x : aZ} (hx : x ∈ e.baseSet) (v w : E) :
      C x v w = B x (e.symmL ℝ x v) (e.symmL ℝ x w) := by
    dsimp only [C]
    rw [inCoordinates_apply_eq₂ (E₃ := Bundle.Trivial aZ ℝ) hx hx (by simp)]
    simp only [Bundle.Trivial.eq_trivialization, Bundle.Trivial.linearMapAt_trivialization,
      LinearMap.id_apply]
    change B x (e.symm x v) (e.symm x w) = _
    rw [← e.symmL_apply (R := ℝ) hx, ← e.symmL_apply (R := ℝ) hx]
  have hCp : ∀ v : E, v ≠ 0 → 0 < C p v v := by
    intro v hv
    rw [nU5 hp]
    apply hpos
    intro hzero
    apply hv
    have h := e.continuousLinearMapAt_symmL (R := ℝ) hp v
    rw [hzero, map_zero] at h
    exact h.symm
  filter_upwards [sO4 hC hCp, e.open_baseSet.mem_nhds hp]
    with x hx hxe
  intro v hv
  have hne : e.continuousLinearMapAt ℝ x v ≠ 0 := by
    intro hzero
    apply hv
    have h := e.symmL_continuousLinearMapAt (R := ℝ) hxe v
    rw [hzero, map_zero] at h
    exact h.symm
  have h := hx (e.continuousLinearMapAt ℝ x v) hne
  rw [nU5 hxe, e.symmL_continuousLinearMapAt (R := ℝ) hxe] at h
  exact h
theorem sO5 (p : aZ) (B : V p)
    (hB : ∀ v w, B v w = B w v) :
    ∃ U ∈ 𝓝 p, ∃ s : (x : aZ) → V x,
      Qh (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (s x)) U ∧
      s p = B ∧ ∀ x ∈ U, ∀ v w, s x v w = s x w v := by
  classical
  let e := trivializationAt E T p
  have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt E T p
  let e₀ := e.continuousLinearEquivAt ℝ p hp
  let B₀ := (e₀.arrowCongr (e₀.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))) B
  have hB₀ (v w : E) : B₀ v w = B (e₀.symm v) (e₀.symm w) := rfl
  let s : (x : aZ) → V x := fun x =>
    if hx : x ∈ e.baseSet then
      ((e.continuousLinearEquivAt ℝ x hx).symm.arrowCongr
        ((e.continuousLinearEquivAt ℝ x hx).symm.arrowCongr
          (ContinuousLinearEquiv.refl ℝ ℝ))) B₀
    else 0
  have eHU (x : aZ) (hx : x ∈ e.baseSet) (v w : T x) :
      s x v w = B₀ (e.continuousLinearEquivAt ℝ x hx v)
        (e.continuousLinearEquivAt ℝ x hx w) := by
    simp only [s, dif_pos hx]
    rfl
  refine ⟨e.baseSet, e.open_baseSet.mem_nhds hp, s, ?_, ?_, ?_⟩
  · have hbase : (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ) V p).baseSet = e.baseSet := by
      simp only [hom_trivializationAt_baseSet, Bundle.Trivial.eq_trivialization,
        Bundle.Trivial.trivialization, Set.inter_univ, Set.inter_self]
      rfl
    rw [← hbase, Bundle.Trivialization.contMDiffOn_section_baseSet_iff]
    refine (contMDiffOn_const (c := B₀)).congr ?_
    intro x hx
    rw [hbase] at hx
    ext v w
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply]
    have hx₂ : x ∈ (trivializationAt (E →L[ℝ] ℝ)
        (fun z => T z →L[ℝ] ℝ) p).baseSet := by
      rw [hom_trivializationAt_baseSet]
      exact ⟨hx, Set.mem_univ x⟩
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ
      (trivializationAt (E →L[ℝ] ℝ) (fun z => T z →L[ℝ] ℝ) p) hx₂]
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply]
    simp only [Bundle.Trivial.eq_trivialization,
      Bundle.Trivial.continuousLinearMapAt_trivialization,
      ContinuousLinearMap.id_apply, eHU x hx]
    change B₀ ((e.continuousLinearEquivAt ℝ x hx) (e.symmL ℝ x v))
      ((e.continuousLinearEquivAt ℝ x hx) (e.symmL ℝ x w)) = B₀ v w
    simp only [← Trivialization.symm_continuousLinearEquivAt_eq' e hx,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  · ext v w
    rw [eHU p hp, hB₀]
    exact congrArg₂ (fun v w => B v w) (e₀.symm_apply_apply v) (e₀.symm_apply_apply w)
  · intro x hx v w
    rw [eHU x hx, eHU x hx, hB₀, hB₀, hB]
end PoincareMT.q6
end
end
section
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem nRK
    {n : ℕ} {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (f : aZ → M)
    (hf : Qk (𝓡 2) (𝓡 n) 1 f) : nRu g f where
  a2y := fDS g f hf
  boa := eIi g f hf
  bKV := g8J g f
  nRv := kKZ g f
    (eIi g f hf)
  sGa := kKX g f hf
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
theorem nUF (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qk (𝓡 2) (𝓡 n) ∞ f)
    (p : aZ)
    (hoff : ∀ q, q ≠ p → ∃ s : ℝ, 0 ≤ s ∧ ∀ v w : Qb (𝓡 2) q,
      g.inner (f q) (mfderiv (𝓡 2) (𝓡 n) f q v) (mfderiv (𝓡 2) (𝓡 n) f q w) =
        s * cys q v w) : bEF g f := by
  intro q
  by_cases hqp : q = p
  · subst q
    let v₀ : Qb (𝓡 2) p := EuclideanSpace.basisFun (Fin 2) ℝ 0
    let V₀ := FiberBundle.extend aW v₀
    have hV₀ : Qf (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞
        (fun q => (⟨q, V₀ q⟩ : Qx (𝓡 2) aZ)) p :=
      FiberBundle.contMDiffAt_extend (𝓡 2) aW v₀
    let A : aZ → ℝ := fun q => q6.aGB (n := 2) g f q (V₀ q) (V₀ q)
    let B : aZ → ℝ := fun q => auC.inner q (V₀ q) (V₀ q)
    have hA : Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞ A p := by
      have h := (q6.eIA g (hf p)).clm_bundle_apply₂
        (F₃ := ℝ) (E₃ := Bundle.Trivial aZ ℝ) hV₀ hV₀
      simpa using (Bundle.contMDiffAt_totalSpace.mp h).2
    have hB : Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞ B p := by
      have h := (auC.contMDiff p).clm_bundle_apply₂
        (F₃ := ℝ) (E₃ := Bundle.Trivial aZ ℝ) hV₀ hV₀
      simpa using (Bundle.contMDiffAt_totalSpace.mp h).2
    have hBp : B p = 1 := by
      dsimp only [B, V₀]
      rw [FiberBundle.extend_apply_self, d3L,
        eIh]
      change inner ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0)
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 1
      simp only [real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one, one_pow]
    have bu2 : B p ≠ 0 := by rw [hBp]; norm_num
    have hAp : 0 ≤ A p := by
      let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      exact real_inner_self_nonneg (x := mfderiv (𝓡 2) (𝓡 n) f p (V₀ p))
    refine ⟨A p, hAp, ?_⟩
    intro v w
    let V := FiberBundle.extend aW v
    let W := FiberBundle.extend aW w
    have hV : Qf (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞
        (fun q => (⟨q, V q⟩ : Qx (𝓡 2) aZ)) p :=
      FiberBundle.contMDiffAt_extend (𝓡 2) aW v
    have hW : Qf (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞
        (fun q => (⟨q, W q⟩ : Qx (𝓡 2) aZ)) p :=
      FiberBundle.contMDiffAt_extend (𝓡 2) aW w
    let L : aZ → ℝ := fun q => q6.aGB (n := 2) g f q (V q) (W q)
    let R : aZ → ℝ := fun q => auC.inner q (V q) (W q)
    have hL : ContinuousAt L p := by
      have h := (q6.eIA g (hf p)).clm_bundle_apply₂
        (F₃ := ℝ) (E₃ := Bundle.Trivial aZ ℝ) hV hW
      exact (show ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ L p from
        by simpa using (Bundle.contMDiffAt_totalSpace.mp h).2).continuousAt
    have hR : ContinuousAt R p := by
      have h := (auC.contMDiff p).clm_bundle_apply₂
        (F₃ := ℝ) (E₃ := Bundle.Trivial aZ ℝ) hV hW
      exact (show ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ R p from
        by simpa using (Bundle.contMDiffAt_totalSpace.mp h).2).continuousAt
    have hd : Dense ({p}ᶜ : Set aZ) :=
      q6.kMd (H := aW) p
    let : NeBot (𝓝[≠] p) := mem_closure_iff_nhdsWithin_neBot.mp (hd p)
    have heq : L =ᶠ[𝓝[≠] p] (fun q => (A q / B q) * R q) := by
      filter_upwards [self_mem_nhdsWithin,
        (hB.continuousAt.eventually_ne bu2).filter_mono nhdsWithin_le_nhds] with q hq hBq
      obtain ⟨s, -, hs⟩ := hoff q hq
      have jg : A q = s * B q := by
        simpa only [A, B, q6.bEG, d3L]
          using hs (V₀ q) (V₀ q)
      have hpair : L q = s * R q := by
        simpa only [L, R, q6.bEG, d3L]
          using hs (V q) (W q)
      rw [hpair, jg, mul_div_cancel_right₀ s hBq]
    have hlim := tendsto_nhds_unique
      ((hL.tendsto.mono_left nhdsWithin_le_nhds).congr' heq)
      (((hA.continuousAt.div hB.continuousAt bu2).mul hR).tendsto.mono_left
        nhdsWithin_le_nhds)
    simpa only [Pi.mul_apply, Pi.div_apply, L, R, V, W, FiberBundle.extend_apply_self,
      q6.bEG, d3L, hBp, div_one] using hlim
  · exact hoff q hqp
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem sJe : Function.Injective aeJ := by
  have ht : arU.target = univ := by simp [arU]
  intro z w hzw
  exact arU.symm.injOn
    (by change z ∈ arU.target; rw [ht]; trivial)
    (by change w ∈ arU.target; rw [ht]; trivial) hzw
theorem sJf (z : aW) :
    Function.Injective (mfderiv (𝓡 2) (𝓡 2) aeJ z) := by
  intro v w hvw
  change aW at v w
  have hd : mfderiv (𝓡 2) (𝓡 2) aeJ z (v - w) = 0 := by
    rw [map_sub, hvw, sub_self]
  have h := d3w z (v - w) (v - w)
  rw [hd] at h
  have hc : (16 : ℝ) / (‖z‖ ^ 2 + 4) ^ 2 ≠ 0 := by positivity
  have hi : inner ℝ (v - w) (v - w) = 0 := by
    have hzero : cys (aeJ z) 0 0 = 0 := by
      simp only [cys, map_zero]
      change inner ℝ (0 : lQ) 0 = 0
      simp
    rw [hzero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hc
  have hsub : (v - w : aW) = 0 := inner_self_eq_zero.mp hi
  change @Eq aW v w
  exact sub_eq_zero.mp hsub
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
theorem sJg (g : RiemannianMetric n M)
    (F : aW → M) (z : aW)
    (hF : Function.Injective (mfderiv (𝓡 2) (𝓡 n) F z)) :
    0 < abV g F z := by
  have hli := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent.map'
    (mfderiv (𝓡 2) (𝓡 n) F z).toLinearMap (LinearMap.ker_eq_bot.mpr hF)
  have hne := (jgH g F z).mpr hli
  have hpos := lt_of_le_of_ne (dj4 g F z) (Ne.symm hne)
  exact Real.sqrt_pos.mpr (lt_max_of_lt_right hpos)
theorem nS8 [T2Space M] [SecondCountableTopology M]
    (g : RiemannianMetric n M) (f : aZ → M)
    (hf : Qk (𝓡 2) (𝓡 n) 1 f) (hfinite : (dka (n := n) f).Finite)
    (ajq : ∀ p : aZ, p ∉ dka (n := n) f →
      Function.Injective (mfderiv (𝓡 2) (𝓡 n) f p)) :
    0 < aGY g f := by
  have hpre : (aeJ ⁻¹' dka (n := n) f).Finite :=
    hfinite.preimage sJe.injOn
  obtain ⟨z, hz⟩ := hpre.exists_notMem
  have hinj : Function.Injective (mfderiv (𝓡 2) (𝓡 n) (f ∘ aeJ) z) := by
    rw [mfderiv_comp z (hf.mdifferentiable (by simp) _)
      (bds.mdifferentiable (by simp) _)]
    exact (ajq _ hz).comp (sJf z)
  have hpos := sJg g (f ∘ aeJ) z hinj
  exact integral_pos_of_integrable_nonneg_nonzero
    (fDR g (hf.comp (bds.of_le (by simp))))
    (fDS g f hf)
    (ckn g (f ∘ aeJ)) hpos.ne'
theorem sJh [T2Space M] [SecondCountableTopology M]
    {g : RiemannianMetric n M} {f : aZ → M} (hf : eHZ g f) :
    0 < aGY g f :=
  nS8 g f (hf.smooth.of_le (by simp))
    hf.nS9 hf.sJi
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
noncomputable section
namespace PoincareMT.q6
private abbrev Plane := Qa ℝ (Fin 2)
private def gm5 (g : RiemannianMetric 2 Plane)
    (D : _root_.PoincareMT.aO g) (x : Plane) : Plane →L[ℝ] Plane :=
  (EuclideanSpace.proj 0).smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
    (g9c g D x).smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 1)
private theorem nUQ (g : RiemannianMetric 2 Plane)
    (D : _root_.PoincareMT.aO g) (x v w : Plane) :
    g.inner x v w = (dkl g D x 0)⁻¹ *
      inner ℝ (gm5 g D x v) (gm5 g D x w) := by
  rw [sOv]
  congr 1
  simp only [gm5, add_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.coe_proj, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, conj_trivial,
    (EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_ite]
  norm_num
  ring
private theorem kL5 (g : RiemannianMetric 2 Plane)
    (D : _root_.PoincareMT.aO g) (x : Plane) : (gm5 g D x).IsInvertible := by
  let L := gm5 g D x
  have hinj : Function.Injective L := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have he := nUQ g D x v v
    change L v = 0 at hv
    change g.inner x v v = _ * inner ℝ (L v) (L v) at he
    rw [hv, inner_zero_left, mul_zero] at he
    by_contra hne
    exact (g.pos x v hne).ne' he
  exact ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv, rfl⟩
theorem nUP
    (g : RiemannianMetric 2 Plane) (D : _root_.PoincareMT.aO g)
    {S : Set Plane} (hS : IsOpen S) (ab8 : StarConvex ℝ 0 S) (hzero : 0 ∈ S)
    (c7H : ∀ x ∈ S, D.laplacian (fun y : Plane => y 0) x = 0) :
    ∃ e : Qw Plane Plane,
      0 ∈ e.source ∧ e.source ⊆ S ∧ Qu ℝ ∞ e ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ x ∈ e.source, (fderiv ℝ e x).IsInvertible ∧ ∀ v w : Plane,
        g.inner x v w = (dkl g D x 0)⁻¹ *
          inner ℝ (fderiv ℝ e x v) (fderiv ℝ e x w) := by
  obtain ⟨V, hV, hdV⟩ := sN1 g D ab8 c7H
  let H : Plane → Plane := fun x =>
    x 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      V x • EuclideanSpace.basisFun (Fin 2) ℝ 1
  have hH : Qu ℝ ∞ H :=
    ((show Plane →L[ℝ] ℝ from EuclideanSpace.proj 0).contDiff.smul contDiff_const).add
      (hV.smul contDiff_const)
  have hdH (x : Plane) (hx : x ∈ S) :
      HasFDerivAt H (gm5 g D x) x := by
    exact ((show Plane →L[ℝ] ℝ from EuclideanSpace.proj 0).hasFDerivAt.smul_const
      (EuclideanSpace.basisFun (Fin 2) ℝ 0)).add
      ((hdV x hx).smul_const (EuclideanSpace.basisFun (Fin 2) ℝ 1))
  obtain ⟨L, hL⟩ := kL5 g D 0
  have hd0 : HasFDerivAt H (L : Plane →L[ℝ] Plane) 0 := by
    rw [hL]
    exact hdH 0 hzero
  let e0 := hH.contDiffAt.toOpenPartialHomeomorph H hd0 (by simp)
  let e := e0.restr S
  have heH : (e : Plane → Plane) = H := rfl
  have aMX : e.source = e0.source ∩ S := e0.restr_source' S hS
  have hsub : e.source ⊆ S := by rw [aMX]; exact inter_subset_right
  refine ⟨e, ?_, hsub, ?_, ?_, ?_⟩
  · rw [aMX]
    exact ⟨hH.contDiffAt.mem_toOpenPartialHomeomorph_source hd0 (by simp), hzero⟩
  · rwa [heH]
  · intro y hy
    have hx := hsub (e.map_target hy)
    obtain ⟨Ly, hLy⟩ := kL5 g D (e.symm y)
    apply ContDiffAt.contDiffWithinAt
    apply e.contDiffAt_symm (f₀' := Ly) hy
    · rw [heH, hLy]
      exact hdH _ hx
    · rw [heH]
      exact hH.contDiffAt
  · intro x hx
    rw [heH, (hdH x (hsub hx)).fderiv]
    exact ⟨kL5 g D x,
      nUQ g D x⟩
end PoincareMT.q6
end
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
theorem c7x
    (g : RiemannianMetric n M) (D : aO g)
    (c : ℝ) (hc : 0 < c) (x : M)
    (u v w z : Qb (𝓡 n) x) :
    (asA g D c hc).jW x u v w z =
      c * D.jW x u v w z := by
  unfold aO.jW
  rw [a0l]
  rfl
theorem gl0
    (g : RiemannianMetric n M) (c : ℝ) (hc : 0 < c) (x : M)
    (B : Qb (𝓡 n) x →ₗ[ℝ] Qb (𝓡 n) x →ₗ[ℝ] ℝ) :
    (∑ i, B ((ac3 g c hc).orthonormalBasis x i)
      ((ac3 g c hc).orthonormalBasis x i)) =
      c⁻¹ * ∑ i, B (g.orthonormalBasis x i) (g.orthonormalBasis x i) := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := (g.orthonormalBasis x).toBasis
  have acN : Matrix.of (fun i j =>
      (ac3 g c hc).inner x (b i) (b j)) =
      Matrix.diagonal (fun _ : Fin (Module.finrank ℝ (Qb (𝓡 n) x)) => c) := by
    ext i j
    change c * inner ℝ (g.orthonormalBasis x i) (g.orthonormalBasis x j) = _
    rw [(g.orthonormalBasis x).inner_eq_ite]
    by_cases hij : i = j <;> simp [hij]
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(ac3 g c hc).toRiemannianMetric⟩
  have h := cew B b
    ((ac3 g c hc).orthonormalBasis x)
  change (∑ i, B ((ac3 g c hc).orthonormalBasis x i)
    ((ac3 g c hc).orthonormalBasis x i)) =
      ∑ i, ∑ j, (Matrix.of (fun i j =>
        (ac3 g c hc).inner x (b i) (b j)))⁻¹ i j * B (b i) (b j) at h
  have hinv : (Matrix.diagonal (fun _ : Fin (Module.finrank ℝ (Qb (𝓡 n) x)) => c))⁻¹ =
      Matrix.diagonal (fun _ => c⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    simp [hc.ne']
  rw [h, acN, hinv]
  simp [b, Matrix.diagonal_apply, Finset.mul_sum]
theorem dj1
    (g : RiemannianMetric n M) (D : aO g)
    (c : ℝ) (hc : 0 < c) (x : M) (u v : Qb (𝓡 n) x) :
    (asA g D c hc).e4 x u v = D.e4 x u v := by
  let B : Qb (𝓡 n) x →ₗ[ℝ] Qb (𝓡 n) x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b => D.jW x u a v b)
      (fun a b d => D.cki x u a b v d)
      (fun r a b => D.bxr x r u a v b)
      (fun a b d => D.b8Z x u a v b d)
      (fun r a b => D.bst x r u a v b)
  have h := gl0 g c hc x B
  simp only [aO.e4, c7x, ← Finset.mul_sum]
  change c * (∑ i, B ((ac3 g c hc).orthonormalBasis x i)
    ((ac3 g c hc).orthonormalBasis x i)) = _
  rw [h, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rfl
theorem bnW
    (g : RiemannianMetric n M) (D : aO g)
    (c : ℝ) (hc : 0 < c) (x : M) :
    (asA g D c hc).aF x =
      c⁻¹ * D.aF x := by
  let B := ∑ i, D.a3N x
    (g.orthonormalBasis x i) (g.orthonormalBasis x i)
  have h := gl0 g c hc x B
  simp only [aO.aF]
  simp_rw [dj1]
  simpa only [B, LinearMap.sum_apply, aO.bEt,
    aO.e4] using h
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff BigOperators Topology
open Set Filter
namespace PoincareMT.aO
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ}
private theorem sIu {x : Qa ℝ (Fin n)} (hx : x ≠ 0)
    (v : Qa ℝ (Fin n)) :
    fderiv ℝ (fun y : Qa ℝ (Fin n) => ‖y‖) x v = inner ℝ x v / ‖x‖ := by
  have hn : Qj ℝ (fun y : Qa ℝ (Fin n) => ‖y‖) x :=
    differentiableAt_id.norm ℝ hx
  have h := congrArg (fun L : Qa ℝ (Fin n) →L[ℝ] ℝ => L v)
    (hn.hasFDerivAt.pow 2).fderiv
  rw [fderiv_norm_sq_apply] at h
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, Nat.cast_ofNat, nsmul_eq_mul,
    Nat.reduceSub, pow_one] at h
  apply (eq_div_iff (norm_ne_zero_iff.mpr hx)).mpr
  linarith
theorem sIv {a : Qa ℝ (Fin n) → ℝ}
    {x : Qa ℝ (Fin n)} (ha : Qj ℝ a x) :
    (∑ i, fderiv ℝ (fun y => a y * WithLp.ofLp y i) x
      (EuclideanSpace.basisFun (Fin n) ℝ i)) =
      fderiv ℝ a x x + (n : ℝ) * a x := by
  have hi (i : Fin n) :
      fderiv ℝ (fun y => a y * WithLp.ofLp y i) x
        (EuclideanSpace.basisFun (Fin n) ℝ i) =
      fderiv ℝ a x (EuclideanSpace.basisFun (Fin n) ℝ i) * x i + a x := by
    have h := congrArg (fun L : Qa ℝ (Fin n) →L[ℝ] ℝ =>
      L (EuclideanSpace.basisFun (Fin n) ℝ i))
      (ha.hasFDerivAt.mul (EuclideanSpace.proj i).hasFDerivAt).fderiv
    simpa [Pi.mul_def, add_apply, smul_apply, smul_eq_mul,
      EuclideanSpace.basisFun_apply, mul_comm, add_comm] using h
  have hs := congrArg (fderiv ℝ a x)
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.sum_repr x)
  simp only [map_sum, map_smul, smul_eq_mul, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr] at hs
  simp_rw [hi]
  rw [Finset.sum_add_distrib]
  simpa [mul_comm] using congrArg (fun r => r + (n : ℝ) * a x) hs
theorem sIw {ρ : Qa ℝ (Fin n) → ℝ}
    {x : Qa ℝ (Fin n)} (hρ : Qj ℝ ρ x) (hx : x ≠ 0) :
    (∑ i, fderiv ℝ (fun y => (ρ y / ‖y‖) * WithLp.ofLp y i) x
      (EuclideanSpace.basisFun (Fin n) ℝ i)) =
      fderiv ℝ ρ x x / ‖x‖ + ((n : ℝ) - 1) * ρ x / ‖x‖ := by
  have hn : Qj ℝ (fun y : Qa ℝ (Fin n) => ‖y‖) x :=
    differentiableAt_id.norm ℝ hx
  have hi := (hasDerivAt_inv (norm_ne_zero_iff.mpr hx)).comp_hasFDerivAt x hn.hasFDerivAt
  have ha := hρ.hasFDerivAt.mul hi
  simp only [Pi.mul_def, Function.comp_def] at ha
  simp only [div_eq_mul_inv]
  rw [sIv ha.differentiableAt, ha.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, hn.fderiv_norm_self]
  field_simp
  ring
variable {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem jgl (D : aO g)
    (e : Qw (Qa ℝ (Fin n)) M)
    (he : Qh (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qh (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {x : Qa ℝ (Fin n)} (hx : x ∈ e.source) (hx0 : x ≠ 0)
    (afr : ∀ v : Qa ℝ (Fin n),
      g.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x x)
        (mfderiv (𝓡 n) (𝓡 n) e x v) = inner ℝ x v) :
    D.gradient (fun y => ‖e.symm y‖) (e x) =
      mfderiv (𝓡 n) (𝓡 n) e x ((‖x‖)⁻¹ • x) := by
  have bZS : e.MDifferentiable (𝓡 n) (𝓡 n) := ⟨
    fun y hy => (he y hy).mdifferentiableWithinAt (by simp),
    fun y hy => (hei y hy).mdifferentiableWithinAt (by simp)⟩
  have hinv : (mfderiv (𝓡 n) (𝓡 n) e x).IsInvertible := ⟨bZS.mfderiv hx, rfl⟩
  have hu : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => ‖e.symm y‖) (e x) := by
    have hnorm := (contDiffAt_norm ℝ
      (show e.symm (e x) ≠ 0 by simpa only [e.left_inv hx] using hx0) (n := ∞)).contMDiffAt
    exact hnorm.comp (e x) (hei.contMDiffAt (e.open_target.mem_nhds (e.map_source hx)))
  apply (g.akx (e x)).injective
  ext v
  let w := (mfderiv (𝓡 n) (𝓡 n) e x).inverse v
  have hw : mfderiv (𝓡 n) (𝓡 n) e x w = v := hinv.self_apply_inverse v
  have heq : (fun y => ‖e.symm (e y)‖) =ᶠ[𝓝 x]
      (fun y : Qa ℝ (Fin n) => ‖y‖) := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    rw [e.left_inv hy]
  have hd := congrArg (fun L => L w) (Poincare.aMc heq)
  change mvfderiv (𝓡 n) ((fun y => ‖e.symm y‖) ∘ e) x w = _ at hd
  rw [mvfderiv_comp x (hu.mdifferentiableAt (by simp)) (bZS.mdifferentiableAt hx)] at hd
  simp only [ContinuousLinearMap.comp_apply, hw] at hd
  have hnorm : mvfderiv (𝓡 n) (fun y : Qa ℝ (Fin n) => ‖y‖) x w =
      fderiv ℝ (fun y : Qa ℝ (Fin n) => ‖y‖) x w := by
    simp +instances only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
    rfl
  rw [hnorm] at hd
  rw [D.aha, ← hw, map_smul, map_smul, smul_apply, smul_eq_mul, afr]
  rw [← hw] at hd
  rw [hd, sIu hx0]
  ring
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {S : Type u} [Qc S]
  [Qe (Qa ℝ (Fin 2)) S] [Qd (𝓡 2) ∞ S]
  {g : RiemannianMetric 2 S}
private lemma kQj (D : aO g) (x : S)
    (v w : Qb (𝓡 2) x) :
    D.jW x v w v w = D.jW x w v w v := by
  rw [D.awa x v w v w,
    D.ayW x w v v w, neg_neg]
lemma s6K (D : aO g) (x : S)
    (b : letI : Bundle.RiemannianBundle (Qb (𝓡 2) : S → Type _) :=
      ⟨g.toRiemannianMetric⟩
      Qr (Fin 2) ℝ (Qb (𝓡 2) x)) :
    D.aF x = ∑ i, ∑ j,
      D.jW x (b i) (b j) (b i) (b j) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 2) : S → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let c := g.orthonormalBasis x
  change (∑ i, ∑ j, D.jW x (c i) (c j) (c i) (c j)) = _
  calc
    _ = ∑ j, ∑ i, D.jW x (c i) (c j) (c i) (c j) :=
      Finset.sum_comm
    _ = ∑ j, ∑ i, D.jW x (b i) (c j) (b i) (c j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact bRM
        (D.a3N x (c j) (c j)) c b
    _ = ∑ i, ∑ j, D.jW x (b i) (c j) (b i) (c j) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [kQj D x (b i)]
      exact bRM
        (D.a3N x (b i) (b i)) c b
theorem jhN (D : aO g) (x : S)
    (b : letI : Bundle.RiemannianBundle (Qb (𝓡 2) : S → Type _) :=
      ⟨g.toRiemannianMetric⟩
      Qr (Fin 2) ℝ (Qb (𝓡 2) x)) :
    D.aF x = 2 * D.jW x (b 0) (b 1) (b 0) (b 1) := by
  have hzero (v : Qb (𝓡 2) x) : D.jW x v v v v = 0 := by
    have h := D.awa x v v v v
    linarith
  rw [D.s6K x b]
  simp only [Fin.sum_univ_two, hzero, zero_add, add_zero]
  rw [kQj D x (b 1) (b 0)]
  ring
theorem nNS (D : aO g) (x : S)
    (b : letI : Bundle.RiemannianBundle (Qb (𝓡 2) : S → Type _) :=
      ⟨g.toRiemannianMetric⟩
      Qr (Fin 2) ℝ (Qb (𝓡 2) x)) :
    D.aF x = 2 * D.oH x (b 0) (b 1) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 2) : S → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hb (i j : Fin 2) : g.inner x (b i) (b j) = if i = j then 1 else 0 :=
    b.inner_eq_ite i j
  simpa [oH, hb] using D.jhN x b
private lemma s6L (D : aO g) (x : S)
    (v w : Qb (𝓡 2) x) (a b c d e f h i : ℝ) :
    D.jW x (a • v + b • w) (c • v + d • w)
      (e • v + f • w) (h • v + i • w) =
      (a * d - b * c) * (e * i - f * h) * D.jW x v w v w := by
  have fO (v w z : Qb (𝓡 2) x) : D.jW x v v w z = 0 := by
    have h := D.awa x v v w z
    linarith
  have hlast (v w z : Qb (𝓡 2) x) : D.jW x v w z z = 0 := by
    have h := D.ayW x v w z z
    linarith
  simp only [D.ceb, D.bnX,
    D.cki, D.bxr,
    D.cx2, D.bN8,
    D.b8Z, D.bst, fO, hlast,
    mul_zero, zero_add, add_zero]
  rw [D.awa x w v v w,
    D.ayW x v w w v,
    kQj D x w v]
  ring
theorem cYp (D : aO g) (x : S)
    (u v w z : Qb (𝓡 2) x) :
    D.jW x u v w z = D.aF x / 2 *
      (g.inner x u w * g.inner x v z - g.inner x u z * g.inner x v w) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 2) : S → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hd : Module.finrank ℝ (Qb (𝓡 2) x) = 2 := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin 2)), finrank_euclideanSpace]
    simp
  let b : Qr (Fin 2) ℝ (Qb (𝓡 2) x) :=
    (g.orthonormalBasis x).reindex (finCongr hd)
  have hexp (v : Qb (𝓡 2) x) :
      v = g.inner x (b 0) v • b 0 + g.inner x (b 1) v • b 1 := by
    change v = inner ℝ (b 0) v • b 0 + inner ℝ (b 1) v • b 1
    simpa only [Fin.sum_univ_two] using (b.sum_repr' v).symm
  have hinner (v w : Qb (𝓡 2) x) :
      g.inner x v w = g.inner x (b 0) v * g.inner x (b 0) w +
        g.inner x (b 1) v * g.inner x (b 1) w := by
    change inner ℝ v w = inner ℝ (b 0) v * inner ℝ (b 0) w +
      inner ℝ (b 1) v * inner ℝ (b 1) w
    simpa only [Fin.sum_univ_two, real_inner_comm v (b 0), real_inner_comm v (b 1)]
      using (b.sum_inner_mul_inner v w).symm
  have hR := D.jhN x b
  calc
    D.jW x u v w z =
        (g.inner x (b 0) u * g.inner x (b 1) v -
          g.inner x (b 1) u * g.inner x (b 0) v) *
        (g.inner x (b 0) w * g.inner x (b 1) z -
          g.inner x (b 1) w * g.inner x (b 0) z) *
        D.jW x (b 0) (b 1) (b 0) (b 1) := by
      conv_lhs => rw [hexp u, hexp v, hexp w, hexp z]
      exact s6L D x (b 0) (b 1) _ _ _ _ _ _ _ _
    _ = _ := by
      rw [hR, hinner u w, hinner v z, hinner u z, hinner v w]
      ring
theorem e8Q (D : aO g) (x : S)
    (u v : Qb (𝓡 2) x)
    (acN : g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 ≠ 0) :
    D.oH x u v = D.aF x / 2 := by
  rw [oH, D.cYp x,
    g.symm x v u, ← pow_two]
  exact mul_div_cancel_right₀ _ acN
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma tz5
    (D : aO g) (hD : D.adt)
    {T : r6 n M 3} (hT : vX T)
    (x : M) (a b c d : Qb (𝓡 n) x) :
    let e := g.orthonormalBasis x
    D.j7 (D.agS T) x ![a, b, c, d] -
        D.agS (D.j7 T) x ![a, b, c, d] =
      2 * (∑ i, ∑ j, D.jW x a (e i) b (e j) *
        D.j7 T x ![e i, e j, c, d]) +
      2 * (∑ i, ∑ j, D.jW x a (e i) c (e j) *
        D.j7 T x ![e i, b, e j, d]) +
      2 * (∑ i, ∑ j, D.jW x a (e i) d (e j) *
        D.j7 T x ![e i, b, c, e j]) -
      (∑ i, D.e4 x a (e i) * D.j7 T x ![e i, b, c, d]) +
      (∑ j, (D.j7 D.v9 x ![e j, a, b] -
        D.j7 D.v9 x ![b, a, e j]) * T x ![e j, c, d]) +
      (∑ j, (D.j7 D.v9 x ![e j, a, c] -
        D.j7 D.v9 x ![c, a, e j]) * T x ![b, e j, d]) +
      (∑ j, (D.j7 D.v9 x ![e j, a, d] -
        D.j7 D.v9 x ![d, a, e j]) * T x ![b, c, e j]) := by
  let e := g.orthonormalBasis x
  let A := D.j7 T
  have hA := hD.2.2.1 _ _ hT
  have bCc (p q r s w : Qb (𝓡 n) x) :
      Function.update ![p, q, r, s] 0 w = ![w, q, r, s] ∧
      Function.update ![p, q, r, s] 1 w = ![p, w, r, s] ∧
      Function.update ![p, q, r, s] 2 w = ![p, q, w, s] ∧
      Function.update ![p, q, r, s] 3 w = ![p, q, r, w] := by
    constructor
    · ext i; fin_cases i <;> simp
    constructor
    · ext i; fin_cases i <;> simp
    constructor <;> (ext i; fin_cases i <;> simp)
  have hleft (i) : A x ![e i, D.curvature x a (e i) b, c, d] =
      ∑ j, D.jW x a (e i) (e j) b * A x ![e i, e j, c, d] := by
    simpa only [bCc] using
      D.epn hA x ![e i, b, c, d] 1 a (e i) b
  have agG (i) : A x ![e i, b, D.curvature x a (e i) c, d] =
      ∑ j, D.jW x a (e i) (e j) c * A x ![e i, b, e j, d] := by
    simpa only [bCc] using
      D.epn hA x ![e i, b, c, d] 2 a (e i) c
  have hright (i) : A x ![e i, b, c, D.curvature x a (e i) d] =
      ∑ j, D.jW x a (e i) (e j) d * A x ![e i, b, c, e j] := by
    simpa only [bCc] using
      D.epn hA x ![e i, b, c, d] 3 a (e i) d
  have hact (f : Qb (𝓡 n) x) :
      D.c8S A x a f ![f, b, c, d] =
        A x ![D.curvature x a f f, b, c, d] + A x ![f, D.curvature x a f b, c, d] +
          A x ![f, b, D.curvature x a f c, d] + A x ![f, b, c, D.curvature x a f d] := by
    change (∑ i : Fin 4, A x (Function.update ![f, b, c, d] i
      (D.curvature x a f (![f, b, c, d] i)))) = _
    rw [Fin.sum_univ_four]
    simp only [
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      bCc]
    rfl
  have awc := D.oc4 hA x a ![b, c, d]
  simp only [Matrix.Fin.cons_vecCons] at awc
  have hdiv (s : Qb (𝓡 n) x) (f : Fin (Module.finrank ℝ (Qb (𝓡 n) x)) → ℝ) :
      (∑ i, ∑ j, D.j7 D.wX x
          ![e i, a, e i, e j, s] * f j) =
        ∑ j, (D.j7 D.v9 x ![s, a, e j] -
          D.j7 D.v9 x ![e j, a, s]) * f j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul]
    congr 1
    exact D.jou hD x a s (e j)
  have z8 := D.tz3 hD hT x a ![b, c, d]
  have htail (y : M) (z : Fin 5 → Qb (𝓡 n) y) :
      (fun i : Fin 3 => z i.succ.succ) = ![z 2, z 3, z 4] := by
    ext i; fin_cases i <;> rfl
  dsimp only at z8 ⊢
  simp only [Matrix.Fin.cons_vecCons, htail] at z8
  simp_rw [D.tz2 hD hT] at z8
  change _ = -∑ i, (D.c8S A x a (e i) ![e i, b, c, d] +
    ∑ j, (D.j7 D.wX x ![e i, a, e i, e j, b] *
      T x ![e j, c, d] + D.jW x a (e i) (e j) b * A x ![e i, e j, c, d] +
      D.j7 D.wX x ![e i, a, e i, e j, c] *
      T x ![b, e j, d] + D.jW x a (e i) (e j) c * A x ![e i, b, e j, d] +
      D.j7 D.wX x ![e i, a, e i, e j, d] *
      T x ![b, c, e j] + D.jW x a (e i) (e j) d * A x ![e i, b, c, e j])) at z8
  simp_rw [hact, hleft, agG, hright] at z8
  simp only [Finset.sum_add_distrib] at z8
  rw [awc, hdiv b (fun j => T x ![e j, c, d]),
    hdiv c (fun j => T x ![b, e j, d]), hdiv d (fun j => T x ![b, c, e j])] at z8
  have bgF (i j : Fin (Module.finrank ℝ (Qb (𝓡 n) x)))
      (s : Qb (𝓡 n) x) :
      D.jW x a (e i) (e j) s = -D.jW x a (e i) s (e j) :=
    (hD.2.2.2.1 x a (e i) (e j) s).1
  simp_rw [bgF] at z8
  simp only [neg_mul, Finset.sum_neg_distrib, sub_mul, Finset.sum_sub_distrib] at z8 ⊢
  dsimp only [A, e] at z8
  linarith only [z8]
end PoincareMT.aO
end
section
set_option autoImplicit true
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped ContDiff Topology
namespace Poincare.Riemannian.aVo
variable {E F : Type*}
  [Qi E] [Qn ℝ E] [FiniteDimensional ℝ E]
  [Qi F] [Qn ℝ F] [Qy F]
local instance : Qi (F →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qn ℝ (F →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
local instance : Qi (E →L[ℝ] F →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qn ℝ (E →L[ℝ] F →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
theorem tAK
    {Γ : E → E →L[ℝ] F →L[ℝ] F} {U : Set E}
    (hU : IsOpen U) (hzero : (0 : E) ∈ U) (hΓ : ContDiffOn ℝ ∞ Γ U) (v : F) :
    ∃ (r : ℝ) (Y : E → F), 0 < r ∧ ball 0 r ⊆ U ∧
      Qu ℝ ∞ Y ∧ Y 0 = v ∧
      (∀ u ∈ ball 0 r, ∀ t ∈ Icc (-1 : ℝ) 1,
        Qg (fun s : ℝ => Y (s • u)) (-(Γ (t • u) u (Y (t • u)))) t) ∧
      (∀ u, awb Γ Y 0 u = 0) ∧
      (∀ u, awb Γ (fun x => awb Γ Y x u) 0 u = 0) := by
  obtain ⟨d, hd, hdU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hzero)
  let χ : ContDiffBump (0 : E) :=
    { rIn := d / 2, rOut := d, rIn_pos := half_pos hd,
      rIn_lt_rOut := half_lt_self hd }
  let Γ' : E → E →L[ℝ] F →L[ℝ] F := fun x => χ x • Γ x
  have hΓ' : Qu ℝ ∞ Γ' := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport (χ : E → ℝ)
    · have hxU : x ∈ U := hdU (by simpa [χ.tsupport_eq] using hx)
      exact χ.contDiff.contDiffAt.smul (hΓ.contDiffAt (hU.mem_nhds hxU))
    · have heq : Γ' =ᶠ[𝓝 x] fun _ => (0 : E →L[ℝ] F →L[ℝ] F) := by
        filter_upwards [(isClosed_tsupport (χ : E → ℝ)).isOpen_compl.mem_nhds hx]
          with y hy
        exact show χ y • Γ y = 0 by rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  have hagree : EqOn Γ' Γ (ball 0 (d / 2)) := by
    intro x hx
    exact show χ x • Γ x = Γ x by
      rw [χ.one_of_mem_closedBall (ball_subset_closedBall hx), one_smul]
  have heq : Γ' =ᶠ[𝓝 0] Γ :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (half_pos hd))) hagree
  let Y := field Γ' v
  have hY : Qu ℝ ∞ Y := dNl hΓ' v
  have fO (u : E) : awb Γ Y 0 u = 0 := by
    rw [awb, ← heq.self_of_nhds]
    exact kV0 hΓ' v u
  refine ⟨d / 2, Y, half_pos hd,
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self hd.le))).trans hdU,
    hY, goh hΓ' v, ?_, fO, ?_⟩
  · intro u hu t ht
    have htu : t • u ∈ ball 0 (d / 2) := by
      rw [mem_ball, dist_zero_right] at hu ⊢
      rw [norm_smul, Real.norm_eq_abs]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg u) (abs_le.mpr ht)) hu
    have h := ((hY.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const u)
    have hc := fFc hΓ' v u t
    change fderiv ℝ Y (t • u) u + Γ' (t • u) u (Y (t • u)) = 0 at hc
    rw [hagree htu] at hc
    simpa only [Function.comp_def, id_eq, one_smul, eq_neg_of_add_eq_zero_left hc] using h
  · intro u
    have hconn : (fun x => awb Γ' Y x u) =ᶠ[𝓝 0]
        (fun x => awb Γ Y x u) := by
      filter_upwards [heq] with x hx
      simp only [awb, hx]
    have hd := hconn.fderiv_eq (𝕜 := ℝ)
    have tAL : awb Γ' Y 0 u = awb Γ Y 0 u :=
      hconn.self_of_nhds
    have hz := tAt hΓ' v u
    change fderiv ℝ (fun x => awb Γ' Y x u) 0 u +
      Γ' 0 u (awb Γ' Y 0 u) = 0 at hz
    rw [hd, tAL, heq.self_of_nhds] at hz
    exact hz
end Poincare.Riemannian.aVo
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff
namespace Poincare.Riemannian.aVo
variable {E F : Type*}
  [Qi E] [Qn ℝ E]
  [Qi F] [Qn ℝ F] [Qy F]
omit [Qy F] in
lemma fcp {G : E → F →L[ℝ] F →L[ℝ] ℝ} {x : E}
    (hG : Qj ℝ G x) (u : E) (a b : F) :
    fderiv ℝ (fun z => G z a b) x u = fderiv ℝ G x u a b := by
  have h := (hG.hasFDerivAt.clm_apply (hasFDerivAt_const a x)).clm_apply
    (hasFDerivAt_const b x)
  have hh := congrArg (fun L => L u) h.fderiv
  simpa using hh
omit [Qy F] in
lemma tAu
    {Γ : E → E →L[ℝ] F →L[ℝ] F}
    {G : E → F →L[ℝ] F →L[ℝ] ℝ} (x : E) {V W : ℝ → F} {t : ℝ}
    (hG : Qj ℝ G (t • x))
    (lV : ∀ a b : F, fderiv ℝ (fun z => G z a b) (t • x) x =
      G (t • x) (Γ (t • x) x a) b + G (t • x) a (Γ (t • x) x b))
    (hV : Qg V (-(Γ (t • x) x (V t))) t)
    (hW : Qg W (-(Γ (t • x) x (W t))) t) :
    Qg (fun r => G (r • x) (V r) (W r)) 0 t := by
  have aak : Qg (fun r : ℝ => G (r • x))
      (fderiv ℝ G (t • x) x) t := by
    have acX : Qg (fun r : ℝ => r • x) x t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const x
    exact HasFDerivAt.comp_hasDerivAt (l := G) (f := fun r : ℝ => r • x)
      t hG.hasFDerivAt acX
  have h := (aak.clm_apply hV).clm_apply hW
  have hc (a b : F) : fderiv ℝ G (t • x) x a b =
      G (t • x) (Γ (t • x) x a) b + G (t • x) a (Γ (t • x) x b) := by
    rw [← fcp hG]
    exact lV a b
  convert h using 1 <;> first | rfl | (simp only [add_apply, map_neg, neg_apply, hc]; ring)
omit [Qy F] in
theorem ods
    {Γ : E → E →L[ℝ] F →L[ℝ] F}
    {G : E → F →L[ℝ] F →L[ℝ] ℝ} {U : Set E} (hU : IsOpen U)
    (hG : DifferentiableOn ℝ G U)
    (lV : ∀ z ∈ U, ∀ u : E, ∀ a b : F, fderiv ℝ (fun y => G y a b) z u =
      G z (Γ z u a) b + G z a (Γ z u b))
    (x : E) (hx : ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U) (V W : ℝ → F)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, Qg V (-(Γ (t • x) x (V t))) t)
    (hW : ∀ t ∈ Icc (0 : ℝ) 1, Qg W (-(Γ (t • x) x (W t))) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    G (t • x) (V t) (W t) = G 0 (V 0) (W 0) := by
  let f : ℝ → ℝ := fun r => G (r • x) (V r) (W r)
  have hd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : Qg f 0 r :=
    tAu x
      ((hG _ (hx r hr)).differentiableAt (hU.mem_nhds (hx r hr)))
      (lV _ (hx r hr) x) (hV r hr) (hW r hr)
  have hbound := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun _ => (0 : ℝ)) (C := 0)
    (fun r hr => (hd r hr).hasDerivWithinAt) (fun _ _ => by simp)
    (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) ht
  have heq : f t = f 0 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hbound))
  simpa only [f, zero_smul] using heq
omit [Qy F] in
theorem tAv
    {Γ : E → E →L[ℝ] F →L[ℝ] F}
    {G : E → F →L[ℝ] F →L[ℝ] ℝ} {U : Set E} (hU : IsOpen U)
    (hG : DifferentiableOn ℝ G U)
    (lV : ∀ z ∈ U, ∀ u : E, ∀ a b : F, fderiv ℝ (fun y => G y a b) z u =
      G z (Γ z u a) b + G z a (Γ z u b))
    (x : E) (hx : ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U) (Y Z : E → F)
    (hY : ∀ t ∈ Icc (0 : ℝ) 1,
      Qg (fun r : ℝ => Y (r • x)) (-(Γ (t • x) x (Y (t • x)))) t)
    (hZ : ∀ t ∈ Icc (0 : ℝ) 1,
      Qg (fun r : ℝ => Z (r • x)) (-(Γ (t • x) x (Z (t • x)))) t) :
    G x (Y x) (Z x) = G 0 (Y 0) (Z 0) := by
  simpa only [one_smul, zero_smul] using
    ods hU hG lV x hx
      (fun r => Y (r • x)) (fun r => Z (r • x)) hY hZ (t := 1) (by norm_num)
theorem tAw
    {Γ : E → E →L[ℝ] F →L[ℝ] F} (hΓ : Qu ℝ ∞ Γ)
    {G : E → F →L[ℝ] F →L[ℝ] ℝ} {U : Set E} (hU : IsOpen U)
    (hG : DifferentiableOn ℝ G U)
    (lV : ∀ z ∈ U, ∀ u : E, ∀ a b : F, fderiv ℝ (fun y => G y a b) z u =
      G z (Γ z u a) b + G z a (Γ z u b))
    (x : E) (hx : ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U) (v w : F)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    G (t • x) (solution Γ v x t) (solution Γ w x t) = G 0 v w := by
  have htime {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : r ∈ Ioo (-2 : ℝ) 2 :=
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  simpa only [tAp] using
    ods hU hG lV x hx (solution Γ v x) (solution Γ w x)
      (fun _ hr => hOj hΓ v x (htime hr))
      (fun _ hr => hOj hΓ w x (htime hr)) ht
theorem nYL
    {Γ : E → E →L[ℝ] F →L[ℝ] F} (hΓ : Qu ℝ ∞ Γ)
    {G : E → F →L[ℝ] F →L[ℝ] ℝ} {U : Set E} (hU : IsOpen U)
    (hG : DifferentiableOn ℝ G U)
    (lV : ∀ z ∈ U, ∀ u : E, ∀ a b : F, fderiv ℝ (fun y => G y a b) z u =
      G z (Γ z u a) b + G z a (Γ z u b))
    (x : E) (hx : ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U) (v w : F) :
    G x (field Γ v x) (field Γ w x) = G 0 v w := by
  simpa only [one_smul, field] using
    tAw hΓ hU hG lV x hx v w (t := 1) (by norm_num)
end Poincare.Riemannian.aVo
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Bundle Set Filter
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {F : ald n X time I}
  {S : ∀ t : ℝ, aFQ F t}
local notation "H% " V => (fun q : F.Point => TotalSpace.mk'
  (Qa ℝ (Fin n)) (E := F.Horizontal) q (V q))
private theorem j4P
    {V W : as6 F} {p : F.Point}
    (hV : Qf (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (H% V) p)
    (hW : Qf (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (H% W) p) :
    Qf (gI n) 𝓘(ℝ) ∞
      (fun q => F.q8.inner q (V q) (W q)) p := by
  exact (contMDiffAt_totalSpace.mp ((F.q8.contMDiff p).clm_bundle_apply₂
    (F₃ := ℝ) (E₃ := fun _ : F.Point => ℝ) hV hW)).2
private theorem mn1
    {V : as6 F} {p : F.Point}
    (hV : Qf (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (H% V) p) :
    Qf (gI n) (gI n).tangent ∞
      (T% (a84 F V)) p := by
  have hi : Qk
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (gI n).tangent ∞
      (fun v : TotalSpace (Qa ℝ (Fin n)) F.Horizontal =>
        TotalSpace.mk' (ahC n)
          (E := (Qb (gI n) : F.Point → Type _)) v.proj v.2.val) :=
    F.dR9
  exact (hi _).comp p hV
private theorem mn2
    {V W : as6 F} {p : F.Point}
    (hV : Qf (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (H% V) p)
    (hW : Qf (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (H% W) p) :
    Qf (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (H% (fun q => F.aou q (VectorField.mlieBracket (gI n)
        (a84 F V) (a84 F W) q))) p := by
  have : Qd (gI n) (∞ + 1) F.Point := by
    simpa using (inferInstance : IsManifold (gI n) ∞ F.Point)
  have : Qd (gI n) (minSmoothness ℝ 2) F.Point := by
    simp only [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have hb := (mn1 hV).mlieBracket_vectorField
    (mn1 hW) (m := ⊤) (by simp)
  have hp : Qk (gI n).tangent
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun v : Qx (gI n) F.Point =>
        TotalSpace.mk' (Qa ℝ (Fin n)) (E := F.Horizontal) v.proj
          (F.aou v.proj v.2)) := F.b5W
  exact (hp _).comp p hb
private theorem mn3
    {V W Z : as6 F} {p : F.Point}
    (hV : Qf (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (H% V) p)
    (hW : Qf (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (H% W) p)
    (hZ : Qf (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (H% Z) p) :
    Qf (gI n) 𝓘(ℝ) ∞
      (fun q => mvfderiv (gI n)
        (fun r => F.q8.inner r (W r) (Z r)) q (V q).val) p := by
  have hf := j4P hW hZ
  have hd := (hf.mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates
    (mn1 hV) hf
  rw [contMDiffAt_totalSpace] at hd
  simp only [id_eq] at hd
  convert hd.2 using 1
  funext q
  simp only [mvfderiv, ContinuousLinearMap.comp_apply]
  simp
  rfl
theorem zre
    (v8 : ao8.{0} n)
    (D : arj F S) {T : a83}
    (cover : b08 F T)
    {V W Z : as6 F} {O : Set F.Point} (hO : IsOpen O)
    (hV : aBV F V O)
    (hW : aBV F W O)
    (hZ : aBV F Z O) :
    Qh (gI n) 𝓘(ℝ) ∞
      (fun p => F.q8.inner p (aUw D W p (V p)) (Z p))
      O := by
  intro p hp
  have hv := hV.contMDiffAt (hO.mem_nhds hp)
  have hw := hW.contMDiffAt (hO.mem_nhds hp)
  have hz := hZ.contMDiffAt (hO.mem_nhds hp)
  have h := (((((mn3 hv hw hz).add
    (mn3 hw hz hv)).sub
    (mn3 hz hv hw)).add
    (j4P (mn2 hv hw) hz)).sub
    (j4P (mn2 hw hz) hv)).add
    (j4P (mn2 hz hv) hw)
  have kF := ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).contDiff.contMDiff.contMDiffAt.comp p h
  apply (kF.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hO.mem_nhds hp] with q hq
  have hk := zrf v8 D cover hO hV hW hZ hq
  simp only [Function.comp_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    Pi.add_apply]
  linarith
private theorem zrg (p : F.Point) :
    (F.q8.inner p).IsInvertible := by
  let : RiemannianBundle F.Horizontal := ⟨F.q8.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (F.Horizontal p) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n)) F.Horizontal p
  have heq : F.q8.inner p =
      (InnerProductSpace.toDual ℝ (F.Horizontal p)).toContinuousLinearMap := by
    ext v w
    rfl
  rw [heq]
  exact ContinuousLinearMap.isInvertible_equiv
    (f := (InnerProductSpace.toDual ℝ (F.Horizontal p)).toContinuousLinearEquiv)
private theorem zrh
    {Z : as6 F} {p : F.Point}
    (hZ : Qf (gI n) ((gI n).prod
      𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun q => TotalSpace.mk' (Qa ℝ (Fin n) →L[ℝ] ℝ) q
        (F.q8.inner q (Z q))) p) :
    Qf (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (H% Z) p := by
  let E := Qa ℝ (Fin n)
  let e := trivializationAt E F.Horizontal p
  let e' := trivializationAt (E →L[ℝ] ℝ) (fun q => F.Horizontal q →L[ℝ] ℝ) p
  let G (q : F.Point) := ContinuousLinearMap.inCoordinates E F.Horizontal (E →L[ℝ] ℝ)
    (fun q => F.Horizontal q →L[ℝ] ℝ) p q p q (F.q8.inner q)
  have hG : Qf (gI n) 𝓘(ℝ, E →L[ℝ] (E →L[ℝ] ℝ)) ∞ G p :=
    (contMDiffAt_hom_bundle _).mp (F.q8.contMDiff p) |>.2
  have apS (q : F.Point) (hq : q ∈ e.baseSet) (hq' : q ∈ e'.baseSet) :
      (G q).IsInvertible := by
    dsimp only [G]
    rw [ContinuousLinearMap.inCoordinates_eq hq hq']
    exact ContinuousLinearMap.isInvertible_equiv.comp
      ((zrg q).comp ContinuousLinearMap.isInvertible_equiv)
  have hi := (apS p (FiberBundle.mem_baseSet_trivializationAt E F.Horizontal p)
    (FiberBundle.mem_baseSet_trivializationAt (E →L[ℝ] ℝ)
      (fun q => F.Horizontal q →L[ℝ] ℝ) p)).contDiffAt_map_inverse (n := ∞)
  have akj := (hi.contMDiffAt.comp p hG).clm_apply (contMDiffAt_totalSpace.mp hZ).2
  rw [contMDiffAt_section]
  apply akj.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E F.Horizontal p),
    e'.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt (E →L[ℝ] ℝ)
      (fun q => F.Horizontal q →L[ℝ] ℝ) p)] with q hq hq'
  change (e ⟨q, Z q⟩).2 = (G q).inverse ((e' ⟨q, F.q8.inner q (Z q)⟩).2)
  symm
  apply (apS q hq hq').inverse_apply_eq.mpr
  symm
  dsimp only [G]
  rw [ContinuousLinearMap.inCoordinates_eq hq hq']
  change (e'.continuousLinearEquivAt ℝ q hq')
    (F.q8.inner q ((e.continuousLinearEquivAt ℝ q hq).symm
      ((e.continuousLinearEquivAt ℝ q hq) (Z q)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl
theorem qlS
    (v8 : ao8.{0} n)
    (D : arj F S) {T : a83}
    (cover : b08 F T)
    {V W : as6 F} {O : Set F.Point} (hO : IsOpen O)
    (hV : aBV F V O)
    (hW : aBV F W O) :
    aBV F (fun p => aUw D W p (V p)) O := by
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  apply zrh
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  apply e8z
  intro v
  let E := Qa ℝ (Fin n)
  let e := trivializationAt E F.Horizontal p
  have hpe : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E F.Horizontal p
  let : Qc (TotalSpace E (Bundle.Trivial F.Point E)) :=
    Bundle.Trivial.topologicalSpace F.Point E
  let : FiberBundle E (Bundle.Trivial F.Point E) := Bundle.Trivial.fiberBundle F.Point E
  let : VectorBundle ℝ E (Bundle.Trivial F.Point E) := Bundle.Trivial.vectorBundle ℝ F.Point E
  have hc : Qk (gI n) ((gI n).prod 𝓘(ℝ, E)) ∞
      (fun q : F.Point => TotalSpace.mk' E (E := Bundle.Trivial F.Point E) q v) := by
    intro q
    rw [contMDiffAt_totalSpace]
    exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := v)⟩
  have hZ := (e.contMDiffOn_symmL (IB := gI n) (n := ∞)).clm_bundle_apply
    hc.contMDiffOn
  have h := (zre v8 D cover
    (hO.inter e.open_baseSet) (hV.mono inter_subset_left) (hW.mono inter_subset_left)
    (hZ.mono inter_subset_right)).contMDiffAt
      ((hO.inter e.open_baseSet).mem_nhds ⟨hp, hpe⟩)
  change Qf (gI n) 𝓘(ℝ, ℝ) ∞
    (fun q => (ContinuousLinearMap.inCoordinates E F.Horizontal ℝ (fun _ : F.Point => ℝ)
      p q p q (F.q8.inner q (aUw D W q (V q)))) v) p
  have he : trivializationAt ℝ (fun _ : F.Point => ℝ) p =
    Bundle.Trivial.trivialization F.Point ℝ := rfl
  simpa only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    he, Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_apply] using h
theorem zri
    (v8 : ao8.{0} n)
    (D : arj F S) {T : a83}
    (cover : b08 F T)
    {O : Set F.Point} (hO : IsOpen O) {W : as6 F}
    (hW : aBV F W O) :
    Qh (gI n)
      ((gI n).prod
        𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))) ∞
      (fun p => TotalSpace.mk'
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
        p (aUw D W p)) O := by
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  apply e8z
  intro v
  let E := Qa ℝ (Fin n)
  let e := trivializationAt E F.Horizontal p
  have hpe : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E F.Horizontal p
  let : Qc (TotalSpace E (Bundle.Trivial F.Point E)) :=
    Bundle.Trivial.topologicalSpace F.Point E
  let : FiberBundle E (Bundle.Trivial F.Point E) := Bundle.Trivial.fiberBundle F.Point E
  let : VectorBundle ℝ E (Bundle.Trivial F.Point E) := Bundle.Trivial.vectorBundle ℝ F.Point E
  have hc : Qk (gI n) ((gI n).prod 𝓘(ℝ, E)) ∞
      (fun q : F.Point => TotalSpace.mk' E (E := Bundle.Trivial F.Point E) q v) := by
    intro q
    rw [contMDiffAt_totalSpace]
    exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := v)⟩
  have hV := (e.contMDiffOn_symmL (IB := gI n) (n := ∞)).clm_bundle_apply
    hc.contMDiffOn
  have h := (qlS v8 D cover
    (hO.inter e.open_baseSet) (hV.mono inter_subset_right) (hW.mono inter_subset_left)).contMDiffAt
      ((hO.inter e.open_baseSet).mem_nhds ⟨hp, hpe⟩)
  rw [contMDiffAt_section] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hpe] with q hq
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  rw [e.symmL_apply hq]
  exact e.continuousLinearMapAt_apply_of_mem ℝ hq _
theorem zrj
    (D : arj F S) {V : as6 F}
    {Z : (p : F.Point) → Qb (gI n) p} {p : F.Point}
    (hV : Qf (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun q => TotalSpace.mk' (Qa ℝ (Fin n)) q (V q)) p)
    (hL : Qf (gI n)
      ((gI n).prod
        𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))) ∞
      (fun q => TotalSpace.mk'
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
        q (aUw D V q)) p)
    (hZ : Qf (gI n)
      ((gI n).prod 𝓘(ℝ, ahC n)) ∞
      (fun q => TotalSpace.mk' (ahC n) q (Z q)) p) :
    Qf (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun q => TotalSpace.mk' (Qa ℝ (Fin n)) q
        (aYW D V q (Z q))) p := by
  have hp : Qk
      ((gI n).prod 𝓘(ℝ, ahC n))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun z : Qx (gI n) F.Point =>
        TotalSpace.mk' (Qa ℝ (Fin n)) (E := F.Horizontal) z.proj
          (F.aou z.proj z.2)) := F.b5W
  have hsp := hL.clm_bundle_apply ((hp _).comp p hZ)
  have ht : Qk (gI n) 𝓘(ℝ) ∞ F.rW := F.bdJ
  have hdt := ((ht p).mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates
    (b₁ := id) (b₂ := F.rW) hZ (ht p)
  have hreal := (contMDiffAt_totalSpace.mp hdt).2
  have kHI : Qf (gI n) 𝓘(ℝ) ∞
      (fun q => mfderiv (gI n) 𝓘(ℝ) F.rW q (Z q)) p := by
    simpa using hreal
  exact hsp.add_section (kHI.smul_section (mn4 hV))
theorem zrk
    (D : arj F S) {V : as6 F} {p : F.Point}
    (hV : Qf (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun q => TotalSpace.mk' (Qa ℝ (Fin n)) q (V q)) p)
    (hL : Qf (gI n)
      ((gI n).prod
        𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))) ∞
      (fun q => TotalSpace.mk'
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
        q (aUw D V q)) p) :
    Qf (gI n)
      ((gI n).prod
        𝓘(ℝ, ahC n →L[ℝ] Qa ℝ (Fin n))) ∞
      (fun q => TotalSpace.mk'
        (ahC n →L[ℝ] Qa ℝ (Fin n))
        q (aYW D V q)) p := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  apply e8z
  intro v
  let E := ahC n
  let a := trivializationAt E (Qb (gI n) : F.Point → Type _) p
  let b := trivializationAt (Qa ℝ (Fin n)) F.Horizontal p
  have hp : p ∈ a.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hpb : p ∈ b.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  letI : Qc (TotalSpace E (Bundle.Trivial F.Point E)) :=
    Bundle.Trivial.topologicalSpace F.Point E
  letI : FiberBundle E (Bundle.Trivial F.Point E) := Bundle.Trivial.fiberBundle F.Point E
  letI : VectorBundle ℝ E (Bundle.Trivial F.Point E) := Bundle.Trivial.vectorBundle ℝ F.Point E
  have hc : Qf (gI n)
      ((gI n).prod 𝓘(ℝ, E)) ∞
      (fun q : F.Point => TotalSpace.mk' E (E := Bundle.Trivial F.Point E) q v) p := by
    rw [contMDiffAt_totalSpace]
    exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := v)⟩
  have hZ := (a.contMDiffAt_symmL (IB := gI n) (n := ∞) hp).clm_bundle_apply hc
  have h := zrj D hV hL hZ
  rw [contMDiffAt_section] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [a.open_baseSet.mem_nhds hp, b.open_baseSet.mem_nhds hpb] with q hq hqb
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  rw [a.symmL_apply hq]
  exact b.continuousLinearMapAt_apply_of_mem ℝ hqb _
noncomputable def zrl
    (D : arj F S)
    (fNl : ∀ U : Set F.Point, IsOpen U →
      ∀ V : as6 F, aBV F V U →
        Qh (gI n)
          ((gI n).prod
            𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))) ∞
          (fun p => TotalSpace.mk'
            (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
            p (aUw D V p)) U) :
    fgt D := by
  have hlocal (U : Set F.Point) (hU : IsOpen U) :
      ContMDiffCovariantDerivativeOn (I := gI n) (V := F.Horizontal)
        (Qa ℝ (Fin n)) ∞ (qlT D).toFun U := by
    constructor
    intro V hV p hp
    exact (zrk D
      (hV.contMDiffAt (hU.mem_nhds hp))
      ((fNl U hU V hV).contMDiffAt (hU.mem_nhds hp))).contMDiffWithinAt
  refine
    { connection := qlT D
      smooth := ⟨hlocal univ isOpen_univ⟩
      zrm := hlocal
      llb := fun _ _ _ _ _ _ => rfl
      asE := ?_
      zrn := ?_
      oOJ := ?_ }
  · intro U hU V hV p hp
    change (aYW D V p (F.ajt p)).val = _
    rw [oZU]
    exact oNW hU hV hp
  · intro U hU V hV p hp v
    exact oZV D V p v
  · intro U hU V W hV hW p hp Z
    exact jAC D
      ((hV.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
      ((hW.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)) Z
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
noncomputable def mnT (A : apE n X) (b c : A.alS)
    (q : aYg (A.box b)) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
  letI := aAo (A.box b).interval
  letI := aAo (A.box c).interval
  (ContinuousLinearMap.snd ℝ (Qa ℝ (Fin 1)) (Qa ℝ (Fin n))).comp
    ((mfderiv (gI n) (gI n)
      ((arN (A.box c)).symm ∘ (A.box b).tol9) q).comp
        (ContinuousLinearMap.inr ℝ (Qa ℝ (Fin 1)) (Qa ℝ (Fin n))))
theorem qlk (A : apE n X) (b c : A.alS)
    (q : aYg (A.box b))
    (hq : (A.box b).tol9 q ∈ (arN (A.box c)).target)
    (ψ : Qa ℝ (Fin n) → Qa ℝ (Fin n))
    (hψ : Ql ℝ ∞ ψ q.2.val)
    (heq : (fun r : aYg (A.box b) ↦
        ((arN (A.box c)).symm ((A.box b).tol9 r)).2.val) =ᶠ[𝓝 q]
      (fun r ↦ ψ r.2.val)) :
    mnT A b c q = fderiv ℝ ψ q.2.val := by
  let := aAo (A.box b).interval
  let := aAo (A.box c).interval
  let f : aYg (A.box b) → aYg (A.box c) :=
    (arN (A.box c)).symm ∘ (A.box b).tol9
  have hf := (ezm A b c).contMDiffAt
    (((arN (A.box b)).trans (arN (A.box c)).symm).open_source.mem_nhds
      ⟨mem_univ q, hq⟩)
  apply ContinuousLinearMap.ext
  intro v
  change (mfderiv (gI n) (gI n) f q (0, v)).2 = fderiv ℝ ψ q.2.val v
  have hchain := mfderiv_comp_apply q
    ((eeu (A.box c) (f q)).mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)) (0, v)
  rw [gNh] at hchain
  have qlq := mfderiv_comp_apply q (hψ.contMDiffAt.mdifferentiableAt (by simp))
    ((eeu (A.box b) q).mdifferentiableAt (by simp)) (0, v)
  rw [gNh, mfderiv_eq_fderiv] at qlq
  have ae5 := congrArg
    (fun L : ahC n →L[ℝ] Qa ℝ (Fin n) ↦ L (0, v))
    (heq.mfderiv_eq (I := gI n) (I' := 𝓡 n))
  exact hchain.symm.trans (ae5.trans qlq)
theorem zqb (A : apE n X) (b c : A.alS) :
    Qh (gI n)
      𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) ∞
      (mnT A b c)
      ((arN (A.box b)).trans (arN (A.box c)).symm).source := by
  let := aAo (A.box b).interval
  let := aAo (A.box c).interval
  intro q hq
  obtain ⟨T⟩ := j4E A b c q hq.2
  have aae := j4F (A.box b) (A.box c) q T
  have hT := (T.smooth.fderiv_of_isOpen T.a9n.open_source
    (m := ∞) (by simp)).contDiffAt (T.a9n.open_source.mem_nhds T.source_mem)
  have hlocal := hT.contMDiffAt.comp q (eeu (A.box b) q)
  apply ContMDiffAt.contMDiffWithinAt
  apply hlocal.congr_of_eventuallyEq
  have hsource : ∀ᶠ r : aYg (A.box b) in 𝓝 q,
      r.2.val ∈ T.a9n.source :=
    ((eeu (A.box b) q).continuousAt.preimage_mem_nhds
      (T.a9n.open_source.mem_nhds T.source_mem))
  filter_upwards [aae.eventually_nhds, hsource,
    ((arN (A.box b)).trans (arN (A.box c)).symm).open_source.mem_nhds hq]
    with r heq hr htarget
  exact qlk A b c r htarget.2 T.a9n
    (T.smooth.contDiffAt (T.a9n.open_source.mem_nhds hr))
    (heq.mono fun _ h ↦ h.2)
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qc X]
  {E : Type*} [Qi E] [Qn ℝ E]
  {H : Type*} [Qc H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [Qc M] [Qe H M]
theorem jGc (A : apE n X) (t : ℝ)
    (f : M → bes A.time t) (x : M) :
    letI := aHZ A
    letI := bhP A t
    Qf J (gI n) ∞ (Subtype.val ∘ f) x →
      Qf J (𝓡 n) ∞ f x := by
  let := aHZ A
  let := bhP A t
  intro hf
  obtain ⟨b, hb⟩ := ezo A t (f x)
  let := aAo (A.box b.val).interval
  have hp : (f x).val ∈ (arN (A.box b.val)).target := by
    rw [iGr] at hb
    exact hb
  have hi := ((ezl A b.val).contMDiffAt
    ((arN (A.box b.val)).open_target.mem_nhds hp)).snd.comp x hf
  have hs := (iGk A b.val t b.property).contMDiff
  apply (hs.contMDiffAt.comp x hi).congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.preimage_mem_nhds
    ((arN (A.box b.val)).open_target.mem_nhds hp)] with y hy
  have ht : ((arN (A.box b.val)).symm (f y).val).1 = ⟨t, b.property⟩ :=
    Subtype.ext ((eXZ (A.box b.val) hy).trans (f y).property)
  apply Subtype.ext
  change (f y).val = (A.box b.val).tol9
    (⟨t, b.property⟩, ((arN (A.box b.val)).symm (f y).val).2)
  rw [← ht]
  exact (drM (A.box b.val) hy).symm
theorem zqL (A : apE n X) (t : ℝ)
    (f : M → bes A.time t) :
    letI := aHZ A
    letI := bhP A t
    Qk J (𝓡 n) ∞ f ↔ Qk J (gI n) ∞ (Subtype.val ∘ f) := by
  let := aHZ A
  let := bhP A t
  exact ⟨fun hf ↦ (fqs A t).comp hf,
    fun hf x ↦ jGc A t f x (hf x)⟩
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qc X]
  {A : apE n X} {R : GeneralizedFlowCarrierConclusion A}
  {Q : ℝ} {hQ : 0 < Q} {a : ℝ}
structure qmc (P : bJN R Q hQ a) : Prop where
  apC : ∀ (D : arj R.e9 R.slices)
    (D' : arj P.realization.e9 P.realization.slices)
    (E : Set R.e9.Point) (K : ℝ),
    (∀ p ∈ E, bfH D' p ≤ K / Q) ↔
      ∀ p ∈ E, bfH D p ≤ K
  zsg : ∀ (D : arj R.e9 R.slices)
    (D' : arj P.realization.e9 P.realization.slices)
    (E : Set R.e9.Point) (r : ℝ) (_hr : 0 < r),
    (∀ p ∈ E, bfH D' p ≤ 1 / (Real.sqrt Q * r) ^ 2) ↔
      ∀ p ∈ E, bfH D p ≤ 1 / r ^ 2
  aUB : ∀ (t : ℝ) (x : (R.slices t).Point) (r κ : ℝ) (_hr : 0 < r) (_hκ : 0 < κ),
    (ENNReal.ofReal (κ * (Real.sqrt Q * r) ^ n) ≤
      m7 (P.realization.slices (afw Q a t)).abN
        ((P.realization.slices (afw Q a t)).abN.ball
          (P.ag2 t x) (Real.sqrt Q * r))) ↔
      ENNReal.ofReal (κ * r ^ n) ≤
        m7 (R.slices t).abN ((R.slices t).abN.ball x r)
  zsh : ∀ (r r₀ : ℝ),
    (0 < Real.sqrt Q * r ∧ Real.sqrt Q * r ≤ Real.sqrt Q * r₀) ↔ 0 < r ∧ r ≤ r₀
  zsi : ∀ (D : arj R.e9 R.slices)
    (D' : arj P.realization.e9 P.realization.slices)
    (p : R.e9.Point), Q = afA D p → a = R.e9.rW p →
      P.realization.e9.rW p = 0 ∧ afA D' p = 1
end PoincareMT
end
