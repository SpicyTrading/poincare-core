/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Data.Set.Card
import Mathlib.Analysis.Convex.Topology
import PoincareCore.Part255
import PoincareCore.Part256
import PoincareCore.Part257
import PoincareCore.Part258
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => NormedSpace
local notation:max "Qe" => EuclideanSpace
local notation:max "Qf" => IsCompact
local notation:max "Qg" => ContinuousOn
local notation:max "Qh" => DecidableEq
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {M : Type u} [Qb M]
  [ChartedSpace (Qe ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {J C : Set ℝ} (F : bY n M J) (T : ℝ) (x : M)
private noncomputable local instance cIM :
    Qc (Qe ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA5 :
    Qd ℝ (Qe ℝ (Fin n) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance c1t :
    Qc
      (Qe ℝ (Fin n) →L[ℝ] Qe ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA6 :
    Qd ℝ (Qe ℝ (Fin n) →L[ℝ] Qe ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem oYN (hC : UniqueDiffOn ℝ C)
    (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {q : ℝ → Qe ℝ (Fin n)} (hq : ContDiffOn ℝ ∞ q C)
    (hmap : MapsTo q C (extChartAt (𝓡 n) x).target) :
    ContDiffOn ℝ ∞ (fun s => M08.aPc
      (M08.ac9 F T x (s, q s)) (derivWithin q C s)) C := by
  have hB := M08.btE F T x htime
  have hv := hq.derivWithin hC (m := ∞) (by simp)
  let L := (InnerProductSpace.toDual ℝ (Qe ℝ (Fin n))).symm.toContinuousLinearEquiv
  exact L.contDiff.comp_contDiffOn ((hB.comp (contDiffOn_id.prodMk hq)
    (fun s hs => ⟨hs, hmap hs⟩)).clm_apply hv)
theorem vFN
    (htime : ∀ s ∈ C, T - s ^ 2 ∈ J) {s : ℝ} (hs : s ∈ C)
    {y : M} (hy : y ∈ (chartAt (Qe ℝ (Fin n)) x).source)
    (v w : Qe ℝ (Fin n)) :
    M08.ac9 F T x (s, extChartAt (𝓡 n) x y)
        (M08.aEa F T x C (s, extChartAt (𝓡 n) x y) v v) w =
      M08.auF C (extChartAt (𝓡 n) x).target
          (M08.ac9 F T x) (s, extChartAt (𝓡 n) x y) v v w -
        M08.auF C (extChartAt (𝓡 n) x).target
          (M08.ac9 F T x) (s, extChartAt (𝓡 n) x y) w v v / 2 := by
  rw [M08.a5H F T hy s, M08.fQf,
    ← M08.doz F T htime hy hs]
  exact M08.lwB F T htime hy hs v w
theorem oYO (hC : UniqueDiffOn ℝ C)
    (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {q : ℝ → EuclideanSpace ℝ (Fin n)} (hq : ContDiffOn ℝ ∞ q C)
    (hmap : MapsTo q C (extChartAt (𝓡 n) x).target)
    {s : ℝ} (hs : s ∈ C) (w : EuclideanSpace ℝ (Fin n)) :
    let B := M08.ac9 F T x
    let v := derivWithin q C
    let P := fun r => M08.aPc (B (r, q r)) (v r)
    inner ℝ w (derivWithin P C s -
        M08.aQC (M08.auF C (extChartAt (𝓡 n) x).target B (s, q s))
          (M08.auF C (extChartAt (𝓡 n) x).target
            (M08.ay9 F T x) (s, q s)) (v s)) =
      B (s, q s) (derivWithin v C s +
        M08.aEa F T x C (s, q s) (v s) (v s)) w -
        M08.auF C (extChartAt (𝓡 n) x).target
          (M08.ay9 F T x) (s, q s) w +
        M08.aYK C (extChartAt (𝓡 n) x).target B (s, q s) (v s) w := by
  dsimp only
  let B := M08.ac9 F T x
  let v := derivWithin q C
  let P := fun r => M08.aPc (B (r, q r)) (v r)
  have hB := M08.btE F T x htime
  have hv := hq.derivWithin hC (m := ∞) (by simp)
  have hPd := ((oYN F T x hC htime hq hmap) s hs)
    |>.differentiableWithinAt (by simp) |>.hasDerivWithinAt
  have hpair := M08.lwC B
    ((hB (s, q s) ⟨hs, hmap hs⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
    ((hq s hs).differentiableWithinAt (by simp)).hasDerivWithinAt
    ((hv s hs).differentiableWithinAt (by simp)).hasDerivWithinAt
    (fun r hr => ⟨hr, hmap hr⟩) w
  have hinner := (innerSL ℝ w).hasFDerivAt.comp_hasDerivWithinAt s hPd
  simp only [Function.comp_def, innerSL_apply_apply, M08.dbM] at hinner
  have hd := (hinner.derivWithin (hC s hs)).symm.trans (hpair.derivWithin (hC s hs))
  have hy : (extChartAt (𝓡 n) x).symm (q s) ∈
      (chartAt (EuclideanSpace ℝ (Fin n)) x).source := by
    simpa only [extChartAt_source] using (extChartAt (𝓡 n) x).map_target (hmap hs)
  have hdiag := vFN F T x htime hs hy (v s) w
  rw [(extChartAt (𝓡 n) x).right_inv (hmap hs)] at hdiag
  rw [inner_sub_right, M08.dbN, hd, map_add, add_apply, hdiag]
  dsimp only [M08.auF, M08.aYK,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  ring
end PoincareMT.k6
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
open Poincare.Geometry.Euclidean
private abbrev E2 := Qe Real (Fin 2)
private abbrev E3 := Qe Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
namespace ama
variable {f : S2 → E3} (M : ama f)
theorem zWo
    {g : S2 → E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun p => M.D (f p)) g)
    (hP : P.aIS ((fun p => inner Real (M.v : E3) (M.D (f p))) ''
      {p | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun q => inner Real (M.v : E3) (M.D (f q))) p = 0}))
    (adJ : P.a4M) {p : S2} (hp : p ∈ P.core)
    (hmax : IsLocalMax (fun q => inner Real (M.v : E3) (g q)) p) :
    ∃ D : adw (M.v : E3) g
      ((fun q => inner Real (M.v : E3) (M.D (f q))) ''
        {q | mfderiv (𝓡 2) 𝓘(Real, Real)
          (fun y => inner Real (M.v : E3) (M.D (f y))) q = 0}),
      P.core = (D.chart '' ball (0 : E2) 1)ᶜ := by
  have dsy := M.tree.bhS hg
  have adD : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞
      (fun q => inner Real (M.v : E3) (g q)) :=
    (innerSL Real (M.v : E3)).contMDiff.comp dsy.contMDiff
  have hc := Poincare.Geometry.Manifold.b8N adD.neg hmax.neg
  have hcp : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (M.v : E3) (g q)) p = 0 := by
    change mfderiv (𝓡 2) 𝓘(Real, Real)
      (-(fun q => inner Real (M.v : E3) (g q))) p = 0 at hc
    simpa only [mfderiv_neg, neg_eq_zero] using hc
  obtain ⟨q, _, aKC⟩ := P.dfq.isCompact.exists_isMinOn
    ⟨p, hp⟩ adD.continuous.continuousOn
  let c := inner Real (M.v : E3) (g p)
  let a := inner Real (M.v : E3) (g q) - 1
  have hbound (y : S2) (hy : y ∈ P.core) : a < inner Real (M.v : E3) (g y) := by
    have hle : inner Real (M.v : E3) (g q) ≤ inner Real (M.v : E3) (g y) := aKC hy
    dsimp [a]
    linarith
  have hac : a < c := hbound p hp
  obtain ⟨L, hpair, lP⟩ := P.iJz adJ hP
  have hL : L ≠ [] := M.qz6 hg P L lP
  obtain ⟨h, hh, acP, aFj, _, e, σ, hσ, he0, hep, he, hei, het, zF, mxb⟩ :=
    M.mxc hg P hP L hpair lP hp hcp a c
      ⟨hac.le, le_rfl⟩
  let H : S2 → Real := -h
  have hH : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ H := hh.neg
  have j8L : ∀ x ∈ e.source, -inner Real (M.v : E3) (g (e x)) =
      -inner Real (M.v : E3) (g (e 0)) + ∑ i : Fin 2, (-σ i) * x i ^ 2 := by
    intro x hx
    rw [zF x hx, hep]
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring
  have hsign : ∀ i, -σ i = 1 := f3F
    e he0 (fun i => -σ i) (fun i => by rcases hσ i with h | h <;> simp [h])
    j8L (by simpa only [hep] using hmax.neg)
  have hnorm : ∀ x ∈ e.source, H (e x) = -c + ‖x‖ ^ 2 := by
    intro x hx
    have haux : H (e x) = -h p + ∑ i : Fin 2, (-σ i) * x i ^ 2 := by
      change -h (e x) = _
      rw [mxb x hx]
      simp only [neg_mul, Finset.sum_neg_distrib]
      ring
    simpa only [hsign, one_mul, ← EuclideanSpace.real_norm_sq_eq,
      (acP p hp).eq_of_nhds] using haux
  have cQ : IsOpen {x : E2 | -c + ‖x‖ ^ 2 < -a} :=
    isOpen_lt (continuous_const.add (continuous_norm.pow 2)) continuous_const
  have hzero : (0 : E2) ∈ {x : E2 | -c + ‖x‖ ^ 2 < -a} := by simpa using neg_lt_neg hac
  obtain ⟨r, hr, azm⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (e.open_source.mem_nhds he0) (cQ.mem_nhds hzero))
  have hrs : closedBall (0 : E2) r ⊆ e.source := fun x hx => (azm hx).1
  have mxd : e '' closedBall (0 : E2) r ⊆ interior P.core := by
    rintro y ⟨x, hx, rfl⟩
    exact het (e.map_source (hrs hx))
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (E := E2)).mpr hr.le
  have hrb : -c + r ^ 2 < -a := by
    have ht := (azm (sphere_subset_closedBall hx)).2
    simpa only [mem_ofPred_eq, mem_sphere_zero_iff_norm.mp hx] using ht
  have hunique (y : S2) (hy : H y ∈ Icc (-c) (-a))
      (hyc : mfderiv (𝓡 2) 𝓘(Real, Real) H y = 0) : y = e 0 := by
    have cDs : h y ∈ Icc a c := by
      change -h y ∈ Icc (-c) (-a) at hy
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have gug : mfderiv (𝓡 2) 𝓘(Real, Real) h y = 0 := by
      simpa only [H, mfderiv_neg, neg_eq_zero] using hyc
    have hyp : y ∈ ({p} : Set S2) := aFj ▸ ⟨cDs, gug⟩
    simpa only [mem_singleton_iff, hep] using hyp
  obtain ⟨δ, hδ, F, hFs, hF, hFi, ju, acR, _⟩ :=
    qyL hH e hr hrs hnorm hrb hunique
  have f4b (y : S2) (hy : y ∈ P.core) : H y < -a := by
    change -h y < -a
    rw [(acP y hy).eq_of_nhds]
    exact neg_lt_neg (hbound y hy)
  have hcover := qyJ hH.continuous e hr hrs hnorm
    rfl hrb hδ F hFs ju acR (P.cKi adJ).isPreconnected
    (fun y hy => (f4b y hy).le) (hep ▸ hp)
  let R := arS (mem_sphere_zero_iff_norm.mp M.v.property)
  let G : S2 → E3 := fun y => R (g y)
  let LR : List (adw (M.v : E3) G ∅) := L.map (fun D => D.reflected)
  have hLR : LR ≠ [] := fun heq => hL (List.map_eq_nil_iff.mp heq)
  have mxe : LR.Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)) := by
    rw [show LR = L.map (fun D => D.reflected) from rfl, List.pairwise_map]
    exact hpair
  have mxf : P.core = (⋃ D ∈ LR, D.chart '' ball 0 1)ᶜ := by
    rw [lP]
    congr 1
    ext y
    simp only [mem_iUnion, LR, List.mem_map]
    constructor
    · rintro ⟨D, hD, hy⟩
      exact ⟨D.reflected, ⟨D, hD, rfl⟩, hy⟩
    · rintro ⟨_, ⟨D, hD, rfl⟩, hy⟩
      exact ⟨D, hD, hy⟩
  have zWp : EqOn H (fun y => inner Real (M.v : E3) (G y)) P.core := by
    intro y hy
    change -h y = inner Real (M.v : E3) (arS _ (g y))
    rw [aWU, (acP y hy).eq_of_nhds]
  obtain ⟨DR, hDR, af9⟩ := adw.qAe
    LR hLR mxe mxf (P.cKi adJ).isPreconnected P.dfq.isCompact
    hH.continuous.continuousOn zWp e hr hrs hnorm rfl hrb hδ mxd
    F hFs hF hFi ju acR hcover
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hDR
  refine ⟨D, ?_⟩
  rw [lP]
  congr 1
  ext y
  constructor
  · intro hy
    obtain ⟨A, hA, hyA⟩ := mem_iUnion₂.mp hy
    have hAD := congrArg adw.chart
      (af9 A.reflected (List.mem_map.mpr ⟨A, hA, rfl⟩))
    change A.chart = D.chart at hAD
    rwa [← hAD]
  · intro hy
    exact mem_iUnion_of_mem D (mem_iUnion_of_mem hD hy)
end ama
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.adw
private abbrev E2 := Qe Real (Fin 2)
private abbrev E3 := Qe Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
variable {v : E3} {g : S2 → E3} {B : Set Real}
def dfk (D : adw v g B) (θ : Real) : Set E3 :=
  (D.parametrization '' closedBall 0 1) ∩
    {y : E3 | θ ≤ (inner Real v y - D.center) / D.scale}
theorem qAc (D : adw v g B) (θ : Real) :
    D.dfk θ ⊆ range g := by
  intro y hy
  have hm := D.image_closedBall.symm ▸ hy.1
  obtain ⟨p, _, rfl⟩ := hm
  exact mem_range_self _
private theorem qAd
    (D : adw v g B)
    (F : Qa (S1 × Real) S2) {η : Real}
    (c9q : ∀ θ ∈ Icc (0 : Real) η,
      (D.chart '' closedBall 0 1) ∩
        {p : S2 | inner Real v (g p) = D.center + D.scale * θ} =
          range (fun q : S1 => F (q, D.center + D.scale * θ)))
    {y : E3} (hy : y ∈ D.parametrization '' closedBall 0 1) :
    y ∈ D.dfk η ∨ ∃ θ ∈ Icc (0 : Real) η,
      y ∈ g '' range (fun q : S1 => F (q, D.center + D.scale * θ)) := by
  by_cases abo : η ≤ (inner Real v y - D.center) / D.scale
  · exact Or.inl ⟨hy, abo⟩
  · obtain ⟨x, hx, rfl⟩ := hy
    let θ := (inner Real v (D.parametrization x) - D.center) / D.scale
    have hθ : θ ∈ Icc (0 : Real) η :=
      ⟨D.ezO hx, (lt_of_not_ge abo).le⟩
    refine Or.inr ⟨θ, hθ, ?_⟩
    rw [← c9q θ hθ]
    refine ⟨D.chart x, ⟨mem_image_of_mem D.chart hx, ?_⟩, D.bGJ x hx⟩
    change inner Real v (g (D.chart x)) = D.center + D.scale * θ
    rw [D.bGJ x hx]
    dsimp [θ]
    field_simp [D.aIq]
    ring
theorem zWj
    (D E : adw v g B)
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    (hDE : D.center < E.center) (dTe : D.scale < 0) (efm : 0 < E.scale)
    (F : Qa (S1 × Real) S2) {δ : Real} (hδ : 0 < δ)
    (hFs : F.source = univ ×ˢ Ioo (D.center - δ) (E.center + δ))
    (hF : ContMDiffOn Iprod (𝓡 2) ∞ F F.source)
    (hFi : ContMDiffOn (𝓡 2) Iprod ∞ F.symm F.target)
    (ju : ∀ q t, t ∈ Ioo (D.center - δ) (E.center + δ) →
      inner Real v (g (F (q, t))) = t)
    (mw7 : D.chart '' sphere (0 : E2) 1 ⊆ F.target)
    (iBq : E.chart '' sphere (0 : E2) 1 ⊆ F.target)
    (hrange : range g = (D.parametrization '' closedBall 0 1) ∪
      (g '' (F '' (univ ×ˢ Icc D.center E.center))) ∪
        (E.parametrization '' closedBall 0 1)) :
    ∃ α β : Real, 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧
      D.center + D.scale * α ∈ Ioo (D.center - δ) (E.center + δ) ∧
      E.center + E.scale * β ∈ Ioo (D.center - δ) (E.center + δ) ∧
      range g = D.dfk α ∪
        (g '' (F '' (univ ×ˢ Icc (D.center + D.scale * α) (E.center + E.scale * β)))) ∪
        E.dfk β ∧
      (∀ θ ∈ Icc (0 : Real) α,
        range (fun q : S1 => (Hemisphere.Plane v).orthogonalProjectionOnto
          (g (F (q, D.center + D.scale * θ)))) =
            D.aBK '' sphere (0 : Hemisphere.Plane v) 1) ∧
      (∀ θ ∈ Icc (0 : Real) β,
        range (fun q : S1 => (Hemisphere.Plane v).orthogonalProjectionOnto
          (g (F (q, E.center + E.scale * θ)))) =
            E.aBK '' sphere (0 : Hemisphere.Plane v) 1) := by
  obtain ⟨α, hα, hα1, hD⟩ := D.muQ hg F hFs hF hFi ju
    (by constructor <;> linarith) mw7
  obtain ⟨β, hβ, hβ1, hE⟩ := E.muQ hg F hFs hF hFi ju
    (by constructor <;> linarith) iBq
  have nW : D.center + D.scale * α < D.center := by nlinarith
  have apz : E.center < E.center + E.scale * β := by nlinarith
  refine ⟨α, β, hα, hα1, hβ, hβ1, (hD α ⟨hα.le, le_rfl⟩).1,
    (hE β ⟨hβ.le, le_rfl⟩).1, ?_, ?_, ?_⟩
  · apply Subset.antisymm
    · intro y hy
      rw [hrange] at hy
      rcases hy with (hyD | hyF) | hyE
      · rcases qAd D F (fun θ hθ => (hD θ hθ).2.1) hyD with
          hy | ⟨θ, hθ, p, ⟨q, rfl⟩, rfl⟩
        · exact Or.inl (Or.inl hy)
        · refine Or.inl (Or.inr ⟨F (q, D.center + D.scale * θ), ?_, rfl⟩)
          refine ⟨(q, D.center + D.scale * θ), ⟨mem_univ _, ?_⟩, rfl⟩
          constructor <;> nlinarith [hθ.1, hθ.2]
      · apply Or.inl ∘ Or.inr
        apply image_mono (image_mono (prod_mono Subset.rfl ?_)) hyF
        intro t ht
        exact ⟨nW.le.trans ht.1, ht.2.trans apz.le⟩
      · rcases qAd E F (fun θ hθ => (hE θ hθ).2.1) hyE with
          hy | ⟨θ, hθ, p, ⟨q, rfl⟩, rfl⟩
        · exact Or.inr hy
        · refine Or.inl (Or.inr ⟨F (q, E.center + E.scale * θ), ?_, rfl⟩)
          refine ⟨(q, E.center + E.scale * θ), ⟨mem_univ _, ?_⟩, rfl⟩
          constructor <;> nlinarith [hθ.1, hθ.2]
    · rintro y ((hyD | ⟨p, _, rfl⟩) | hyE)
      · exact D.qAc α hyD
      · exact mem_range_self p
      · exact E.qAc β hyE
  · intro θ hθ
    exact D.muR F _ (hD θ hθ).2.2
  · intro θ hθ
    exact E.muR F _ (hE θ hθ).2.2
end Poincare.Manifold.kG.adw
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
theorem anD.kjK
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
    {old : anM e f R} {i : old.Index}
    (D : anD old i) (lP : D.core ⊆ interior R)
    {n : ℕ} (t : Fin (n + 3) → ℝ) (ht : StrictMono t)
    (L : Fin (n + 2) → SimplicialComplex ℝ (D.sample → ℝ × V3))
    (hL : ∀ k, (L k).faces.Finite) (hLK : ∀ k, (L k).space ⊆ D.complex.space)
    (x y : Fin (n + 2) → V2) (C : ∀ k, aU6 e f R (x k) (y k))
    (hLC : ∀ k, MapsTo (fun z ↦ (D.inverse z : X)) (L k).space (C k).chart.source)
    (sigma : P2 × ℝ → (D.sample → ℝ × V3))
    (oO : ∀ k : Fin (n + 2), fF sigma
      (oN ×ˢ Icc (t k.castSucc) (t k.succ)))
    (himage : ∀ k, MapsTo sigma
      (oN ×ˢ Icc (t k.castSucc) (t k.succ)) (L k).space)
    (label : Fin (n + 2) → Equiv.Perm (Fin 2))
    (aae : ∀ k j z, z ∈ oN ×ˢ Icc (t k.castSucc) (t k.succ) →
      ((C k).chart (D.inverse (sigma z)) (label k j).castSucc = 0 ↔
        z.1 ∈ alP j)) :
    ∃ phi : Fin 2 → P2 → V2,
      (∀ j, fF (phi j)
        (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))))) ∧
      (∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) →
        phi j z ∈ D2 ∧
        f (phi j z) = (D.inverse (sigma (avw j z)) : X) ∧
        D.graph (f (phi j z)) = sigma (avw j z)) ∧
      (∀ k j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ) →
        phi j z ∈ (if label k j = 0 then (C k).left else (C k).right)) ∧
      (∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) →
        phi j z ≠ phi j.rev z) ∧
      D2 ∩ f ⁻¹' ((fun z => (D.inverse (sigma z) : X)) ''
        (oN ×ˢ Icc (t 0) (t (Fin.last (n + 2))))) =
        (⋃ j, phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))))) ∧
      ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) →
        z.1 ≠ 0 → ∀ w ∈ D2,
          f w = (D.inverse (sigma (avw j z)) : X) → w = phi j z := by
  classical
  have hex (j : Fin 2) (k : Fin (n + 2)) := D.mVc lP
    (L k) (hL k) (hLK k) (C k) (hLC k) (ht Fin.castSucc_lt_succ)
      sigma (oO k) (himage k) j (label k j)
      (fun z hz => (aae k j _ (aXB j hz)).mpr
        (gQ1 j hz))
  choose bb7 hPL hlocal using hex
  have hunique (j : Fin 2) (k : Fin (n + 2)) (z : P2)
      (hz : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ)) (hne : z.1 ≠ 0)
      (w : V2) (hw : w ∈ D2)
      (hwf : f w = (D.inverse (sigma (avw j z)) : X)) :
      w = bb7 j k z := by
    have hval := hlocal j k z hz
    have hpoint : f (bb7 j k z) ∈ (C k).chart.source := by
      rw [hval.2.2.1]
      exact hLC k (himage k (aXB j hz))
    have hnot : (avw j z).1 ∉ alP j.rev := by
      rw [bBn _ (aXB j hz).1]
      fin_cases j <;> simpa [aVY, Fin.rev] using hne
    have hc : (C k).chart (f (bb7 j k z)) (label k j.rev).castSucc ≠ 0 := by
      rw [hval.2.2.1]
      exact fun h => hnot ((aae k j.rev _ (aXB j hz)).mp h)
    have hc' : (C k).chart (f (bb7 j k z)) 0 ≠ 0 ∨
        (C k).chart (f (bb7 j k z)) 1 ≠ 0 := by
      by_cases h : label k j.rev = 0
      · left
        simpa [h] using hc
      · right
        have h' : label k j.rev = 1 := by omega
        simpa [h'] using hc
    exact ((C k).mVb hval.1 hw hpoint
      (hval.2.2.1.trans hwf.symm) hc').symm
  have a7D (j : Fin 2) := mVd f
    (fun z => (D.inverse (sigma (avw j z)) : X)) t ht (bb7 j)
      (hPL j) (fun k z hz => (hlocal j k z hz).1)
      (fun k z hz => (hlocal j k z hz).2.2.1) (hunique j)
  choose phi aDI dJj d5a iTu using a7D
  refine ⟨phi, aDI, ?_, ?_, ?_, ?_, ?_⟩
  · intro j z hz
    obtain ⟨k, hk⟩ := ht.monotone.bpv hz.2
    have hz' : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ) := ⟨hz.1, hk⟩
    refine ⟨d5a j hz, iTu j z hz, ?_⟩
    rw [dJj j k z hz']
    exact (hlocal j k z hz').2.2.2.1
  · intro k j z hz
    rw [dJj j k z hz]
    exact (hlocal j k z hz).2.1
  · intro j z hz heq
    obtain ⟨k, hk⟩ := ht.monotone.bpv hz.2
    have hz' : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ) := ⟨hz.1, hk⟩
    have hmem := (hlocal j k z hz').2.1
    have hmem' := (hlocal j.rev k z hz').2.1
    rw [← dJj j k z hz'] at hmem
    rw [← dJj j.rev k z hz'] at hmem'
    have ae0 : label k j ≠ label k j.rev := by
      intro h
      have hh := (label k).injective h
      fin_cases j <;> simp [Fin.rev] at hh
    by_cases h : label k j = 0
    · have h' : label k j.rev ≠ 0 := fun h' => ae0 (h.trans h'.symm)
      simp only [h, h', if_pos, if_false] at hmem hmem'
      exact (C k).disjoint.notMem_of_mem_left hmem (heq ▸ hmem')
    · have h' : label k j.rev = 0 := by omega
      simp only [h, h', if_pos, if_false] at hmem hmem'
      exact (C k).disjoint.notMem_of_mem_left hmem' (heq ▸ hmem)
  · ext w
    constructor
    · rintro ⟨hw, z, hz, hzf⟩
      obtain ⟨k, hk⟩ := ht.monotone.bpv hz.2
      have hz' : z ∈ oN ×ˢ Icc (t k.castSucc) (t k.succ) := ⟨hz.1, hk⟩
      have hpoint : (D.inverse (sigma z) : X) ∈ (C k).chart.source :=
        hLC k (himage k hz')
      have bfn := (C k).aS1.subset
        ⟨hw, show f w ∈ (C k).chart.source from hzf ▸ hpoint⟩
      have hcase (ell : Fin 2)
          (f9C : w ∈ (if ell = 0 then (C k).left else (C k).right)) :
          w ∈ ⋃ j, phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) := by
        let j := (label k).symm ell
        have hj : label k j = ell := (label k).apply_symm_apply ell
        have jU : (C k).chart (D.inverse (sigma z)) (label k j).castSucc = 0 := by
          rw [hj]
          fin_cases ell
          · exact ((C k).blR _ hpoint).mp ⟨w, f9C, hzf.symm⟩ |>.1
          · exact ((C k).blS _ hpoint).mp ⟨w, f9C, hzf.symm⟩ |>.1
        obtain ⟨u, hu, huz⟩ := q6o j hz'
          ((aae k j z hz').mp jU)
        have hu' : u ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) :=
          ⟨hu.1, (ht.monotone (Fin.zero_le _)).trans hu.2.1,
            hu.2.2.trans (ht.monotone (Fin.le_last _))⟩
        have hwf : f w = (D.inverse (sigma (avw j u)) : X) := by
          rw [huz]
          exact hzf.symm
        have hwu := (hlocal j k u hu).2.2.2.2 w (by simpa only [hj] using f9C) hwf
        exact mem_iUnion.mpr ⟨j, u, hu', (dJj j k u hu).trans hwu.symm⟩
      exact bfn.elim (hcase 0) (hcase 1)
    · intro hw
      obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.mp hw
      exact ⟨d5a j hu, avw j u, aXB j hu,
        (iTu j u hu).symm⟩
  · intro j z hz hne w hw hwf
    obtain ⟨k, hk⟩ := ht.monotone.bpv hz.2
    have hz' : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ) := ⟨hz.1, hk⟩
    exact (hunique j k z hz' hne w hw hwf).trans (dJj j k z hz').symm
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem anD.mU2
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : anM e f R} {i : old.Index}
    (D : anD old i)
    (s : Finset (D.sample → ℝ × V3)) (hs : s ∈ D.axis.faces) (hcard : s.card = 2)
    (p : D.sample → ℝ × V3) (hps : p ∈ s) :
    letI : Fintype D.complex.faces := D.aJU.fintype
    ∃ (x y : V2) (C : aU6 e f R x y),
      MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ p).space C.chart.source ∧
      (D.complex.jZ p).n9 (fun z ↦ C.chart (D.inverse z)) ∧
      (∀ z ∈ (D.complex.jZ p).space,
        z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
          C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0) ∧
      (∀ j : Fin 2,
        ((D.complex.jZ p).ayT
          {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
        (D.complex.jZ p).space ∩
          {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}) ∧
      c8 (ℝ × ℝ) (D.complex.m6 s).space
        ((D.complex.m6 s).link (s.centroid ℝ id)).space ∧
      (D.complex.m6 s).space ∩ D.axis.space = {s.centroid ℝ id} := by
  classical
  let : Fintype D.complex.faces := D.aJU.fintype
  have hp := D.axis.ala hs hps
  obtain ⟨x, y, C, hC, n8, mJ, aer⟩ := D.f9m p hp
  have bX1 : (D.inverse p : X) ∈ interior D.core := by
    apply D.bEi
    obtain ⟨a, ha, hap⟩ := D.cw2.subset (D.axis.vertices_subset_space hp)
    refine ⟨a, ha, ?_⟩
    exact (D.bgq _ (D.inverse p).property _
      ((D.aTX p (D.complex.vertices_subset_space (D.aKw hp))).trans hap.symm)).symm
  have cER : D.axis.jZ p ≤ D.complex.jZ p :=
    fun _ ht => ⟨D.aKw ht.1, D.aKw ht.2⟩
  have cMz (z : D.sample → ℝ × V3) (hz : z ∈ (D.axis.jZ p).space) :
      C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0 :=
    ((mJ z (SimplicialComplex.zV cER hz)).mp
      (SimplicialComplex.zV (show D.axis.jZ p ≤ D.axis
        from fun _ ht => ht.1) hz)).2
  have gUX := (D.complex.dgd
    D.aJU D.homeomorph D.inverse D.aU4 (D.aKw hp) bX1 C.chart hC).1
  have ju : (D.axis.jZ p).n9 (fun z => C.chart (D.inverse z) 2) := by
    change (D.axis.jZ p).n9
      (((ContinuousLinearMap.proj (2 : Fin 3) : V3 →L[ℝ] ℝ).toContinuousAffineMap) ∘
        fun z => C.chart (D.inverse z))
    exact (show (D.axis.jZ p).n9 (fun z => C.chart (D.inverse z)) from
      fun t ht => n8 t (cER ht)).postcomp _
  have mU3 : InjOn (fun z => C.chart (D.inverse z) 2) (D.axis.jZ p).space := by
    intro z hz w hw he
    apply gUX (SimplicialComplex.zV cER hz)
      (SimplicialComplex.zV cER hw)
    ext j
    fin_cases j
    · exact (cMz z hz).1.trans (cMz w hw).1.symm
    · exact (cMz z hz).2.trans (cMz w hw).2.symm
    · exact he
  have hmax (t : Finset (D.sample → ℝ × V3)) (ht : t ∈ D.axis.faces) (hst : s ⊆ t) : t = s := by
    have bcP : t ∈ (D.axis.jZ p).faces :=
      ⟨ht, by simpa only [Finset.insert_eq_of_mem (hst hps)] using ht⟩
    have hbound := ju.cwR mU3 bcP
    exact (Finset.eq_of_subset_of_card_le hst (by simpa [hcard] using hbound)).symm
  let : Fintype D.axis.faces := (D.aJU.subset D.aKw).fintype
  refine ⟨x, y, C, hC, n8, mJ, aer,
    kjG D.complex D.homeomorph D.inverse
      D.aU4 (D.aKw hs) hcard hps bX1 C.chart hC n8, ?_⟩
  exact (D.complex.aQO D.axis D.aKw s).trans
    (D.axis.e12 hs hmax)
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Geometry.SimplicialComplex Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
private theorem abjF
    {E : Type*} [Qc E] [Qd ℝ E]
    (K L : SimplicialComplex ℝ E) [hK : Fintype K.faces] [hL : Fintype L.faces]
    (h : K = L) (s : Finset E) : K.m6 s = L.m6 s := by
  subst L
  have hi : hK = hL := Subsingleton.elim _ _
  cases hi
  rfl
theorem kcu
    {E : Type*} [Qc E] [Qd ℝ E]
    {B : Set E} (map : ↥(oN ×ˢ Icc (0 : ℝ) 1) ≃ₜ B)
    (hmap : map.f8) (a : ℝ) :
    ∃ shifted : ↥(oN ×ˢ Icc a (a + 1)) ≃ₜ B,
      shifted.f8 ∧ ∀ x,
        (shifted x : E) = map ⟨((x : P2 × ℝ).1, (x : P2 × ℝ).2 - a),
          x.property.1, by constructor <;> linarith [x.property.2.1, x.property.2.2]⟩ := by
  let shift : (P2 × ℝ) →ᴬ[ℝ] (P2 × ℝ) :=
    (ContinuousLinearMap.fst ℝ P2 ℝ).toContinuousAffineMap.prod
      ((ContinuousLinearMap.snd ℝ P2 ℝ).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ (P2 × ℝ) a)
  have hval (x : P2 × ℝ) : shift x = (x.1, x.2 + a) := rfl
  have hinj : Function.Injective shift := by
    intro x y h
    have h0 := congrArg Prod.fst h
    have h1 := congrArg Prod.snd h
    exact Prod.ext h0 (add_right_cancel h1)
  have himage : shift '' (oN ×ˢ Icc (0 : ℝ) 1) =
      oN ×ˢ Icc a (a + 1) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy.1, by change a ≤ y.2 + a; linarith [hy.2.1],
        by change y.2 + a ≤ a + 1; linarith [hy.2.2]⟩
    · intro hx
      refine ⟨(x.1, x.2 - a), ⟨hx.1, ?_, ?_⟩, ?_⟩
      · linarith [hx.2.1]
      · linarith [hx.2.2]
      · simp [hval]
  have hmap' := hmap
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := hmap'
  have hshift : fF shift (oN ×ˢ Icc (0 : ℝ) 1) :=
    ⟨K, hK, hKs, K.wY shift⟩
  have he := hshift.akI hinj.injOn
  rw [himage] at he
  obtain ⟨e, he, heval⟩ := he
  refine ⟨e.symm.trans map, he.symm.trans hmap, ?_⟩
  intro x
  apply congrArg (fun z ↦ (map z : E))
  apply Subtype.ext
  have hv := heval (e.symm x)
  rw [e.apply_symm_apply] at hv
  have hv0 := congrArg Prod.fst hv
  have hv1 := congrArg Prod.snd hv
  exact Prod.ext hv0.symm (by change (e.symm x : P2 × ℝ).2 = x.val.2 - a; change x.val.2 = (e.symm x : P2 × ℝ).2 + a at hv1; linarith)
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
  {old : anM e f R} {i : old.Index}
theorem aT0.abjG
    (D : aT0 old i) (lP : D.core ⊆ interior R) :
    D.marks (.inl false) = D.complex := by
  classical
  apply le_antisymm (D.bh6 (.inl false)).1
  intro s hs
  apply (D.bh6 (.inl false)).2.2 s hs
  intro v hv
  have hvK : v ∈ D.complex.vertices :=
    D.complex.down_closed hs (by simpa using hv) (Finset.singleton_nonempty _)
  have hvR : v ∈ (D.marks (.inl false)).space :=
    (D.bRa D.duF v (D.complex.vertices_subset_space hvK)).mpr
      (interior_subset (lP (D.inverse v).property))
  obtain ⟨t, ht, hvt⟩ := mem_space_iff.mp hvR
  have hvt' : v ∈ t := (D.complex.vertex_mem_convexHull_iff hvK
    ((D.bh6 (.inl false)).1 ht)).mp hvt
  exact (D.marks (.inl false)).down_closed ht
    (by simpa using hvt') (Finset.singleton_nonempty _)
theorem aT0.abjH
    (D : aT0 old i) (lP : D.core ⊆ interior R) :
    letI : Fintype D.complex.faces := D.aJU.fintype
    let Edge := {s : Finset (D.sample → ℝ × V3) //
      s ∈ (D.marks (.inr 2)).faces ∧ s.card = 2}
    ∃ (B : (D.marks (.inr 2)).vertices → OpenPartialHomeomorph X V3)
      (G : ∀ s : Edge, oN ≃ₜ (D.complex.m6 s).space)
      (eta : ∀ (s : Edge) (v : (D.marks (.inr 2)).vertices),
        (v : D.sample → ℝ × V3) ∈ (s : Finset (D.sample → ℝ × V3)) → Fin 2 → Bool),
      (∀ p : (D.marks (.inr 2)).vertices,
        MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ p).space (B p).source ∧
        (D.complex.jZ p).n9 (fun z ↦ B p (D.inverse z)) ∧
        (∀ y ∈ (B p).source, y ∈ f '' old.pieces i ↔
          y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
        ∀ j : Fin 2, ∀ y ∈ (B p).source,
          y ∈ f '' (D.source j.castSucc).space ↔ y ∈ R ∧ B p y j.castSucc = 0) ∧
      (∀ p, (B p).source ⊆ interior R ∨
        (∀ y ∈ (B p).source, y ∈ R ↔ 0 ≤ B p y 2) ∧
        ∀ y ∈ (B p).source, y ∈ frontier R ↔ B p y 2 = 0) ∧
      (∀ s, (G s).f8) ∧
      (∀ s, (G s ⟨(0, 0), axu 0 false
        (left_mem_segment ℝ _ _)⟩ : D.sample → ℝ × V3) =
          (s : Finset (D.sample → ℝ × V3)).centroid ℝ id) ∧
      ∀ (s : Edge) (v : (D.marks (.inr 2)).vertices) (hv : (v : D.sample → ℝ × V3) ∈
        (s : Finset (D.sample → ℝ × V3))) eps delta (x : oN),
        (x : P2) ∈ ahI eps delta ↔
          (G s x : D.sample → ℝ × V3) ∈ a8p
            (D.complex.m6 s).space
            (fun j z ↦ B v (D.inverse z) j.castSucc) (eta s v hv) eps delta := by
  classical
  let _ : Fintype D.complex.faces := D.aJU.fintype
  let _ (j) : Fintype (D.marks j).faces := (D.bh6 j).2.1.fintype
  have hAR : f '' old.pieces i ⊆ R :=
    fun y hy ↦ interior_subset (lP (interior_subset (D.bEi hy)))
  have hAF : ((f '' old.pieces i) ∩ frontier R).Finite := by
    have hzero : (f '' old.pieces i) ∩ frontier R = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact (disjoint_interior_frontier.notMem_of_mem_left
        (lP (interior_subset (D.bEi hy.1)))) hy.2
    rw [hzero]
    exact finite_empty
  have afn (z : D.sample → ℝ × V3) (hz : z ∈ D.complex.space) :
      z ∈ (D.marks (.inr 2)).space ↔ (D.inverse z : X) ∈ f '' old.pieces i := by
    simpa only [D.dJx] using D.bRa (D.cWk 2) z hz
  choose point hmap n8 using fun p : (D.marks (.inr 2)).vertices ↦
    D.dJc p p.property
  let B (p : (D.marks (.inr 2)).vertices) := D.charts (point p)
  have hB (p : (D.marks (.inr 2)).vertices) :
      MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ p).space (B p).source ∧
      (D.complex.jZ p).n9 (fun z ↦ B p (D.inverse z)) ∧
      (∀ y ∈ (B p).source, y ∈ f '' old.pieces i ↔
        y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ j : Fin 2, ∀ y ∈ (B p).source,
        y ∈ f '' (D.source j.castSucc).space ↔ y ∈ R ∧ B p y j.castSucc = 0 := by
    refine ⟨hmap p, n8 p, D.dJb (point p), ?_⟩
    intro j y hy
    fin_cases j
    · exact (D.gan (point p) y hy).trans and_comm
    · exact (D.gao (point p) y hy).trans and_comm
  obtain ⟨G, eta, hG, hcenter, jh⟩ := mEc
    D.bEi hAR hAF (fun j : Fin 2 ↦ f '' (D.source j.castSucc).space)
    D.complex D.graph D.b7Y D.homeomorph D.bnB
    D.inverse D.aU4 D.bbs D.marks
    (fun j ↦ (D.bh6 j).1) (fun j ↦ (D.bh6 j).2.2)
    (.inl false) (.inl true) (.inr 2) (fun j : Fin 2 ↦ .inr j.castSucc)
    (D.bRa D.duF) (D.bRa D.dJy) afn
    (fun j ↦ D.bRa (D.cWk j.castSucc)) B (by
      convert hB using 1
      have hdec : (fun a b : D.sample → ℝ × V3 ↦ Fintype.decidablePiFintype a b) =
          Classical.decEq _ := Subsingleton.elim _ _
      rw [hdec])
  exact ⟨B, G, eta, hB, fun p ↦ D.gaq (point p), hG, hcenter, jh⟩
structure mXY (D : aT0 old i)
    [Fintype D.complex.faces] {n : ℕ} (p : Fin (n + 3) → D.sample → ℝ × V3) where
  joint : ∀ j, oN ≃ₜ
    (D.complex.m6 {p j, p (finRotate (n + 3) j)}).space
  dIY : ∀ j, (joint j).f8
  left : Fin (n + 3) → Fin 2 → Bool
  right : Fin (n + 3) → Fin 2 → Bool
  map : ∀ j, ↥(oN ×ˢ Icc (0 : ℝ) 1) ≃ₜ
    (D.complex.m6 {p j}).space
  dIX : ∀ j, (map j).f8
  lower : ∀ j (x : oN),
    (map j ⟨(x, 0), x.property, le_rfl, zero_le_one⟩ : D.sample → ℝ × V3) =
      joint ((finRotate (n + 3)).symm j) (azU (left j) x)
  upper : ∀ j (x : oN),
    (map j ⟨(x, 1), x.property, zero_le_one, le_rfl⟩ : D.sample → ℝ × V3) =
      joint j (azU (right j) x)
  cwv : ∀ j k (x : ↥(oN ×ˢ Icc (0 : ℝ) 1)),
    (x : P2 × ℝ).1 ∈ alP k ↔
      (map j x : D.sample → ℝ × V3) ∈ (D.marks (.inr k.castSucc)).space
  axis : ∀ j (x : ↥(oN ×ˢ Icc (0 : ℝ) 1)),
    (x : P2 × ℝ).1 = (0, 0) ↔
      (map j x : D.sample → ℝ × V3) ∈ (D.marks (.inr 2)).space
theorem aT0.abjI
    (D : aT0 old i) (lP : D.core ⊆ interior R)
    {m : ℕ} (P : Polygon V2 (m + 3)) (hP : P.vH)
    (hPi : Function.Injective P) (hPs : P.boundary ℝ = old.pieces i) :
    letI : Fintype D.complex.faces := D.aJU.fintype
    ∃ (n : ℕ) (p : Fin (n + 3) → D.sample → ℝ × V3),
      Function.Injective p ∧ range p = (D.marks (.inr 2)).vertices ∧
      (∀ s : Finset (D.sample → ℝ × V3), s ∈ (D.marks (.inr 2)).faces ↔
        s.Nonempty ∧ ∃ j : Fin (n + 3), s ⊆ {p j, p (finRotate (n + 3) j)}) ∧
      Nonempty (mXY D p) := by
  classical
  let _ : Fintype D.complex.faces := D.aJU.fintype
  let _ (j) : Fintype (D.marks j).faces := (D.bh6 j).2.1.fintype
  obtain ⟨n, p, hpi, _, hpv, _, hpf, _⟩ := D.abjJ P hP hPi hPs
  obtain ⟨B, G, eta, hB, wD, hG, hcenter, aiw⟩ := D.abjH lP
  have hreg := D.abjG lP
  have hnext (j : Fin (n + 3)) : j ≠ finRotate (n + 3) j := by
    intro h
    have h' : (1 : Fin (n + 3)) = 0 := add_left_cancel
      (show j + 1 = j + 0 by simpa only [finRotate_apply, add_zero] using h.symm)
    have := congrArg Fin.val h'
    norm_num at this
  let vertex (j : Fin (n + 3)) : (D.marks (.inr 2)).vertices :=
    ⟨p j, hpv ▸ mem_range_self j⟩
  let Edge := {s : Finset (D.sample → ℝ × V3) //
    s ∈ (D.marks (.inr 2)).faces ∧ s.card = 2}
  let edge (j : Fin (n + 3)) : Edge :=
    ⟨{p j, p (finRotate (n + 3) j)},
      (hpf _).mpr ⟨Finset.insert_nonempty _ _, j, subset_rfl⟩,
      Finset.card_pair (hpi.ne (hnext j))⟩
  have hAR : f '' old.pieces i ⊆ R :=
    fun y hy ↦ interior_subset (lP (interior_subset (D.bEi hy)))
  have hAF : ((f '' old.pieces i) ∩ frontier R).Finite := by
    apply (finite_empty : (∅ : Set X).Finite).subset
    rintro y ⟨hy, hyf⟩
    exact False.elim ((disjoint_interior_frontier.notMem_of_mem_left
      (lP (interior_subset (D.bEi hy)))) hyf)
  have afn (z : D.sample → ℝ × V3) (hz : z ∈ D.complex.space) :
      z ∈ (D.marks (.inr 2)).space ↔ (D.inverse z : X) ∈ f '' old.pieces i := by
    simpa only [D.dJx] using D.bRa (D.cWk 2) z hz
  have f5V := (D.complex.iMF (D.marks (.inr 2))
    (D.bh6 (.inr 2)).1 (D.bh6 (.inr 2)).2.2 p hpi hpv hpf).2.2.2.1
  let incident (j : Fin (n + 3)) (side : Bool) :=
    if side then j else (finRotate (n + 3)).symm j
  have a2U (j : Fin (n + 3)) (side : Bool) :
      (vertex j : D.sample → ℝ × V3) ∈ (edge (incident j side) : Finset _) := by
    cases side <;> simp [vertex, edge, incident]
  let sign (j : Fin (n + 3)) (side : Bool) :=
    eta (edge (incident j side)) (vertex j) (a2U j side)
  have aPN (j : Fin (n + 3)) :
      ∃ map : ↥(oN ×ˢ Icc (0 : ℝ) 1) ≃ₜ
        (D.complex.m6 {p j}).space,
        map.f8 ∧
        (∀ side (x : oN),
          (map ⟨(x, if side then 1 else 0), x.property, by cases side <;> norm_num⟩ :
            D.sample → ℝ × V3) = G (edge (incident j side))
              (azU (sign j side) x)) ∧
        (∀ k (x : ↥(oN ×ˢ Icc (0 : ℝ) 1)),
          (x : P2 × ℝ).1 ∈ alP k ↔
            (map x : D.sample → ℝ × V3) ∈ (D.marks (.inr k.castSucc)).space) ∧
        ∀ x : ↥(oN ×ˢ Icc (0 : ℝ) 1),
          (x : P2 × ℝ).1 = (0, 0) ↔
            (map x : D.sample → ℝ × V3) ∈ (D.marks (.inr 2)).space := by
    have hne : (finRotate (n + 3)).symm j ≠ j := by
      intro h
      exact hnext j (by simpa only [Equiv.apply_symm_apply] using congrArg (finRotate (n + 3)) h)
    have hdisj := f5V ((finRotate (n + 3)).symm j) j hne
    have hdisj' : Disjoint
        (D.complex.m6 (edge (incident j false))).space
        (D.complex.m6 (edge (incident j true))).space := by
      simpa only [edge, incident, Bool.false_eq_true, ↓reduceIte] using hdisj
    have hvfr : (D.inverse (vertex j) : X) ∉ frontier R :=
      disjoint_interior_frontier.notMem_of_mem_left (lP (D.inverse (vertex j)).property)
    let s : Bool → Finset (D.sample → ℝ × V3) := fun side ↦ edge (incident j side)
    let Gj : ∀ side : Bool, oN ≃ₜ
        (D.complex.m6 (s side)).space :=
      fun side ↦ G (edge (incident j side))
    obtain ⟨b, map, hb, hb0, hb1, hm, j6, mJ, jDT, aEv, aer⟩ :=
      qNf D.bEi hAR hAF
        (fun k : Fin 2 ↦ f '' (D.source k.castSucc).space)
        D.complex D.graph D.b7Y D.homeomorph D.bnB
        D.inverse D.aU4 D.bbs D.marks
        (fun k ↦ (D.bh6 k).1) (fun k ↦ (D.bh6 k).2.2)
        (.inl false) (.inl true) (.inr 2) (fun k : Fin 2 ↦ .inr k.castSucc)
        (D.bRa D.duF) (D.bRa D.dJy) afn
        (fun k ↦ D.bRa (D.cWk k.castSucc)) B (by
          convert hB using 1
          have hdec : (fun a b : D.sample → ℝ × V3 ↦ Fintype.decidablePiFintype a b) =
              Classical.decEq _ := Subsingleton.elim _ _
          rw [hdec])
        (vertex j) hvfr (wD (vertex j))
        s
        (fun side ↦ (edge (incident j side)).property.1)
        (fun side ↦ (edge (incident j side)).property.2) (a2U j)
        (by exact hdisj') Gj
        (fun side ↦ hG (edge (incident j side))) (sign j)
        (fun side ↦ aiw (edge (incident j side)) (vertex j) (a2U j side))
        (fun side ↦ hcenter (edge (incident j side)))
    have o7 := congrArg SimplicialComplex.space
      (abjF _ _ hreg {(vertex j : D.sample → ℝ × V3)})
    let map' := (Homeomorph.setCongr rfl).trans (map.trans (Homeomorph.setCongr o7))
    refine ⟨map', hm.setCongr rfl o7, j6, aer, ?_⟩
    intro x
    exact (aEv x).trans (and_iff_right (o7 ▸ (map x).property))
  choose map hmap j6 aer mJ using aPN
  refine ⟨n, p, hpi, hpv, hpf, ⟨{
    joint := fun j ↦ G (edge j)
    dIY := fun j ↦ hG (edge j)
    left := fun j ↦ sign j false
    right := fun j ↦ sign j true
    map := map
    dIX := hmap
    lower := fun j x ↦ j6 j false x
    upper := fun j x ↦ j6 j true x
    cwv := aer
    axis := mJ }⟩⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Geometry.SimplicialComplex AbstractSimplicialComplex
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
structure cEJ
    {E : Type*} [Qc E] [Qd ℝ E]
    [Qh E] (A L : SimplicialComplex ℝ E) [Fintype A.faces]
    {n : ℕ} (p : Fin (n + 3) → E) where
  joint : ∀ j, alP 0 ≃ₜ
    (A.m6 {p j, p (finRotate (n + 3) j)}).space
  dIY : ∀ j, (joint j).f8
  map : ∀ j, ↥(alP 0 ×ˢ Icc (0 : ℝ) 1) ≃ₜ
    (A.m6 {p j}).space
  dIX : ∀ j, (map j).f8
  lower : ∀ j (x : alP 0),
    (map j ⟨(x, 0), x.property, le_rfl, zero_le_one⟩ : E) =
      joint ((finRotate (n + 3)).symm j) x
  upper : ∀ j (x : alP 0),
    (map j ⟨(x, 1), x.property, zero_le_one, le_rfl⟩ : E) = joint j x
  axis : ∀ j (x : ↥(alP 0 ×ˢ Icc (0 : ℝ) 1)),
    (map j x : E) ∈ L.space ↔ x.val.1 = (0, 0)
theorem mSS
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qh E] (A L : SimplicialComplex ℝ E) [Fintype A.faces] [Fintype L.faces]
    (hLA : L ≤ A)
    (hpure : ∀ s ∈ A.faces, ∃ t ∈ A.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ A.faces, s.card = 2 →
      {t : Finset E | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (kL : ∀ t ∈ A.faces, (∀ v ∈ t, v ∈ L.vertices) → t ∈ L.faces)
    (aIs : ∀ s ∈ L.faces, s.card ≤ 2)
    (abz : ∀ v ∈ L.vertices, IsConnected (A.link v).space)
    (number : E → ℕ) (sign : Finset E → ZMod 2) (aBt : InjOn number A.vertices)
    (hcancel : ∀ t ∈ A.faces, t.card = 3 → ∀ u ∈ A.faces, u.card = 3 → t ≠ u →
      ∀ s : Finset E, s.card = 2 → s ⊆ t → s ⊆ u →
        (sign t + aqM number t s) +
          (sign u + aqM number u s) = 1)
    {n : ℕ} (p : Fin (n + 3) → E) (hpi : Function.Injective p)
    (hpv : range p = L.vertices)
    (hpf : ∀ s : Finset E, s ∈ L.faces ↔ s.Nonempty ∧
      ∃ j : Fin (n + 3), s ⊆ {p j, p (finRotate (n + 3) j)}) :
    Nonempty (cEJ A L p) := by
  classical
  let next := finRotate (n + 3)
  let edge := fun j => ({p j, p (next j)} : Finset E)
  have hnext (j : Fin (n + 3)) : j ≠ next j := by
    intro h
    have hh : (1 : Fin (n + 3)) = 0 := add_left_cancel
      (show j + 1 = j + 0 by simpa only [next, finRotate_apply, add_zero] using h.symm)
    have := congrArg Fin.val hh
    norm_num at this
  have gUp (j : Fin (n + 3)) : next.symm j ≠ next j := by
    intro h
    have hh : j = next (next j) := by rw [← h]; exact (next.apply_symm_apply j).symm
    have h11 : (1 : Fin (n + 3)) + 1 = 2 := by
      apply Fin.ext
      norm_num [Fin.val_add]
    have he : (0 : Fin (n + 3)) = 2 := add_left_cancel
      (show j + 0 = j + 2 by simpa only [next, finRotate_apply, add_zero, add_assoc,
        h11] using hh)
    have := congrArg Fin.val he
    norm_num [Nat.mod_eq_of_lt (show 2 < n + 3 by omega)] at this
  have he (j : Fin (n + 3)) : edge j ∈ L.faces :=
    (hpf _).mpr ⟨Finset.insert_nonempty _ _, j, subset_rfl⟩
  have hbound (s : Finset E) (hs : s ∈ A.faces) : s.card ≤ 3 := by
    obtain ⟨t, _, htc, hst⟩ := hpure s hs
    exact (Finset.card_le_card hst).trans_eq htc
  have caP (j : Fin (n + 3)) := aa8y A hbound k9
    number sign hcancel (hpi.ne (hnext j)) (hLA (he j))
  choose t G r ht htn eDa gUn hG hr hGr a7G hrm hrc hGm using caP
  let incident := fun (j : Fin (n + 3)) (b : Bool) => if b then j else next.symm j
  let neighbor := fun (j : Fin (n + 3)) (b : Bool) => if b then p (next j) else p (next.symm j)
  have f88 (j : Fin (n + 3)) (b : Bool) : edge (incident j b) = {p j, neighbor j b} := by
    cases b
    · simp [edge, incident, neighbor, Finset.pair_comm]
    · rfl
  have aPN (j : Fin (n + 3)) :
      ∃ H : ↥(alP 0 ×ˢ Icc (0 : ℝ) 1) ≃ₜ (A.m6 {p j}).space,
        H.f8 ∧
        (∀ b (x : alP 0),
          (H ⟨(x, if b then 1 else 0), x.property, by cases b <;> simp⟩ : E) =
            G (incident j b) x) ∧
        ∀ x : ↥(alP 0 ×ˢ Icc (0 : ℝ) 1),
          (H x : E) ∈ L.space ↔ x.val.1 = (0, 0) := by
    have hvp (b : Bool) : p j ≠ neighbor j b := by
      cases b
      · apply hpi.ne
        intro h
        exact hnext j (by simpa only [Equiv.apply_symm_apply] using (congrArg next h).symm)
      · exact hpi.ne (hnext j)
    have hpne : neighbor j false ≠ neighbor j true := hpi.ne (gUp j)
    have u6 (b : Bool) : ({p j, neighbor j b} : Finset E) ∈ L.faces := f88 j b ▸ he _
    have aJ2 (s : Finset E) (hs : s ∈ L.faces) (hps : p j ∈ s) (hsc : s.card = 2) :
        s = {p j, neighbor j false} ∨ s = {p j, neighbor j true} := by
      obtain ⟨k, hsk⟩ := ((hpf s).mp hs).2
      have heq : s = edge k := Finset.eq_of_subset_of_card_le hsk
        (by rw [Finset.card_pair (hpi.ne (hnext k)), hsc])
      have hpj : p j ∈ edge k := heq ▸ hps
      simp only [edge, Finset.mem_insert, Finset.mem_singleton, hpi.eq_iff] at hpj
      rcases hpj with rfl | hj
      · exact Or.inr heq
      · have hk : k = next.symm j := (next.eq_symm_apply).mpr hj.symm
        exact Or.inl (heq.trans (hk ▸ f88 j false))
    let tj := fun b side => t (incident j b) side
    let Gj := fun b => (G (incident j b)).trans (Homeomorph.setCongr
      (congrArg (fun s => (A.m6 s).space) (f88 j b)))
    let rj := fun b side => (r (incident j b) side).trans (Homeomorph.setCongr
      (congrArg (fun s : Finset E => segment ℝ (s.centroid ℝ id) ((tj b side).centroid ℝ id))
        (f88 j b)))
    have htj (b side : Bool) : tj b side ∈ A.faces ∧ (tj b side).card = 3 ∧
        ({p j, neighbor j b} : Finset E) ⊆ tj b side := by
      simpa only [← f88 j b] using ht (incident j b) side
    have aa8z (b : Bool) (u : Finset E) (hu : u ∈ A.faces) (huc : u.card = 3)
        (hsu : ({p j, neighbor j b} : Finset E) ⊆ u) : u = tj b false ∨ u = tj b true := by
      apply eDa (incident j b) u hu huc
      change edge (incident j b) ⊆ u
      rw [f88]
      exact hsu
    have aa8A (b side : Bool) : sign (tj b side) + aSr number (tj b side)
        (if b then p j else neighbor j false) (if b then neighbor j true else p j) =
          if side then 1 else 0 := by
      cases b
      · simpa only [tj, incident, neighbor, Bool.false_eq_true, ↓reduceIte,
          Equiv.apply_symm_apply] using gUn (next.symm j) side
      · exact gUn j side
    have hrj (b side : Bool) : (rj b side).f8 :=
      (hr (incident j b) side).setCongr rfl _
    have hGrj (b side : Bool) (x : afy 0 side) :
        (Gj b ⟨x, by cases side; exact Or.inl x.property; exact Or.inr x.property⟩ : E) = rj b side x :=
      hGr             (incident j b) side x
    have hrmj (b side : Bool) : (rj b side ⟨(0, 0), left_mem_segment ℝ _ _⟩ : E) =
        ({p j, neighbor j b} : Finset E).centroid ℝ id := by
      exact ((hrm (incident j b) side _).mpr rfl).trans (congrArg (fun s => s.centroid ℝ id) (f88 j b))
    have hrcj (b side : Bool) :
        (rj b side ⟨aoj 0 side, right_mem_segment ℝ _ _⟩ : E) = (tj b side).centroid ℝ id :=
      (hrc (incident j b) side _).mpr rfl
    exact aa8e A L hLA hpure k9 kL aIs
      number sign aBt hcancel (p j) (neighbor j) hvp hpne u6
      (abz (p j) (hpv ▸ mem_range_self j)) aJ2 tj htj aa8z aa8A
      Gj rj hrj hGrj hrmj hrcj
  choose H hH hHE hHA using aPN
  exact ⟨{ joint := G
           dIY := hG
           map := H
           dIX := hH
           lower := fun j x => hHE j false x
           upper := fun j x => hHE j true x
           axis := hHA }⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
variable {M ι : Type*} [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t} {R wS : Set M}
  {base : wS} {aEH : Subgroup (FundamentalGroup wS base)}
  {old : aSq t R wS base aEH}
theorem bny.mOY
    (data : bny step old)
    (he : PoincareMT.aY.j3 e R) (hF : wS ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' wS))
    (a b : D2) (hab : a ≠ b) (aRV : (a : V2) ∉ Q2)
    (hpair : step.projection (step.inclusion (data.initial.map a)) =
      step.projection (step.inclusion (data.initial.map b)))
    (U : Set s.Carrier) (hU : IsOpen U)
    (haU : step.projection (step.inclusion (data.initial.map a)) ∈ U) :
    ∃ (G : I → t.Carrier ≃ₜ t.Carrier) (Small : Set t.Carrier),
      Continuous (fun z : I × t.Carrier ↦ G z.1 z.2) ∧
      Continuous (fun z : I × t.Carrier ↦ (G z.1).symm z.2) ∧
      (∀ x, G 0 x = x) ∧
      (∀ i j, (t.charts i).symm.trans
        ((G 1).toOpenPartialHomeomorph.trans (t.charts j)) ∈ jz V3) ∧
      (∀ u, (G u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R) ∧
      (∀ u, (G u) ⁻¹' (t.projection ⁻¹' wS) = t.projection ⁻¹' wS) ∧
      (∀ u, EqOn (G u) id ((step.projection ∘ step.inclusion) ⁻¹' U)ᶜ) ∧
      Qf Small ∧ Small ⊆ (step.projection ∘ step.inclusion) ⁻¹' U ∧
      (∀ u, EqOn (G u) id (data.initial.map '' D2 \ Small)) ∧
      step.projection (step.inclusion (data.initial.map a)) ∈
        (step.projection ∘ step.inclusion) '' Small ∧
      ∀ x y : D2, x ≠ y →
        step.projection (step.inclusion (G 1 (data.initial.map x))) =
          step.projection (step.inclusion (G 1 (data.initial.map y))) →
        step.projection (step.inclusion (G 1 (data.initial.map x))) ∈
          (step.projection ∘ step.inclusion) '' (Small ∪ G 1 '' Small) →
        ∃ B : dYH s.charts (step.projection ∘ step.inclusion)
          (G 1 ∘ data.initial.map) (s.projection ⁻¹' R) x y,
          B.chart.source ⊆ U := by
  obtain ⟨w, c, Q, J, K, K₀, H, G, new, ρ,
    _ha, _hb, _haQ, _hQzero, hQU, hQw, _hQPL, _hJ, _hK, hJQ, _hzeroJ,
    _hρ, _hclosed, _hKold, _hcollar, biS, gTA,
    _hSmallEnd, aa1m, hcenter, iQO,
    hG, apS, aoQ, _hformula, anQ, _hGprotected, _hGleft, bpx, bEa,
    anu, b3n, _hrim, _hnewpath, _hrimpoint, eCG, hleft, mD, _relation⟩ :=
    data.aa06 he hF hopen
      a b hab aRV hpair U hU haU 1 zero_lt_one
  let p := step.projection ∘ step.inclusion
  have hwr : (w.right : t.Carrier → s.Carrier) = p := w.arF
  let Small := (w.right.trans Q).symm '' closedBall (0 : V3) ρ
  have mOZ : Small ⊆ p ⁻¹' U :=
    gTA.trans (khh w Q
      (interior_subset.trans hJQ) hQw (fun _ hz ↦ (hQU hz).1))
  have hmark (u : I) : (G u) ⁻¹' (t.projection ⁻¹' wS) = t.projection ⁻¹' wS := by
    have hfix : EqOn (G u) id (t.projection ⁻¹' wS) := by
      apply (bpx u).mono
      rw [t.bNu R]
      exact preimage_mono hF
    ext x
    constructor
    · intro hx
      change G u x ∈ t.projection ⁻¹' wS at hx
      have hval : G u x = x := (G u).injective (hfix hx)
      simpa only [hval] using hx
    · intro hx
      change G u x ∈ t.projection ⁻¹' wS
      simpa only [hfix hx, id_eq] using hx
  have hnew : new.map = G 1 ∘ data.initial.map := funext b3n
  refine ⟨G, Small, hG, apS, aoQ, anu 1, bEa, hmark,
    fun u ↦ gTB w Q hJQ hQw
      (fun _ hz ↦ (hQU hz).1) (anQ u), biS, mOZ, iQO, hcenter, ?_⟩
  intro x y hxy eCI dFw
  rw [← b3n x, ← b3n y] at eCI
  rw [← b3n x] at dFw
  rw [← hnew]
  change p (new.map x) = p (new.map y) at eCI
  obtain ⟨v, hv, hvp⟩ := dFw
  change p v = p (new.map x) at hvp
  obtain ⟨z, hzJ, hzs⟩ := aa1m hv
  have b7T := hJQ (interior_subset hzJ)
  have hzW : Q.symm z ∈ w.right.target :=
    w.bG6.symm ▸ hQw (Q.map_target b7T)
  have hpoint : p (new.map x) = Q.symm z := by
    rw [← hvp, ← hzs]
    change p (w.right.symm (Q.symm z)) = Q.symm z
    rw [← hwr, w.right.right_inv hzW]
  have hxQ : p (new.map x) ∈ Q.source := hpoint.symm ▸ Q.map_target b7T
  have hne : new.map x ≠ new.map y := fun h ↦ hxy (new.embedding.injective h)
  obtain ⟨fuK, eSO⟩ := iQP w
    (mem_image_of_mem new.map x.property) (mem_image_of_mem new.map y.property)
    hne eCI (hQw hxQ)
  have cly : Q (p (new.map x)) = z := by rw [hpoint, Q.right_inv b7T]
  have hz0 : (c z).2 = 0 := by
    have h := (hleft _ hxQ).mp fuK
    rwa [cly] at h
  have hzK : z ∈ H.map 1 '' K.space := by
    apply eCG.subset
    obtain ⟨v, ⟨hvD, hvR⟩, hvp⟩ := eSO
    change p v = p (new.map x) at hvp
    refine ⟨⟨v, ⟨hvD, hvR, ?_⟩, ?_⟩, interior_subset hzJ⟩
    · change w.right v ∈ Q.source
      rw [hwr, hvp]
      exact hxQ
    · change Q (w.right v) = z
      rw [hwr, hvp]
      exact cly
  have hzU : Q.symm z ∈ U := (hQU (Q.map_target b7T)).1
  obtain ⟨T, hzT, _hT0, hTU, aw1, _hpre, iQQ, iQR⟩ :=
    mD z hzK hzJ hz0 U hU hzU
  have bt2 : T.source ⊆ interior (s.projection ⁻¹' R) := fun _ hv ↦ (hTU hv).2.2
  obtain ⟨B, hBs⟩ := mO0 s.charts p new.map
    (s.projection ⁻¹' R) x y w T (c.trans cVP) hne eCI
    (hpoint.symm ▸ hzT) (fun _ hz ↦ hQw (hTU hz).2.1) aw1
    (fun v hv ↦ (iQQ v hv).trans
      ⟨fun h ↦ ⟨h, interior_subset (bt2 hv)⟩, And.left⟩)
    (fun v hv ↦ (iQR v hv).trans
      ⟨fun h ↦ ⟨h, interior_subset (bt2 hv)⟩, And.left⟩)
    (Or.inl bt2)
  exact ⟨B, fun v hv ↦ (hTU (hBs ▸ hv)).1⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
variable {M ι : Type*} [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
set_option maxHeartbeats 1600000 in
theorem bny.aa1o
    {s t : Stage e S f r C} (step : Step s t) {R wS : Set M}
    (he : PoincareMT.aY.j3 e R) (hF : wS ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' wS))
    {base : wS} {aEH : Subgroup (FundamentalGroup wS base)}
    (old : aSq t R wS base aEH)
    (data : bny step old) :
    let initial := data.initial
    ∀ a b : D, a ≠ b → (a : V2) ∈ Rim →
        step.projection (step.inclusion (initial.map a)) =
          step.projection (step.inclusion (initial.map b)) →
        ∀ U : Set s.Carrier, IsOpen U →
          step.projection (step.inclusion (initial.map a)) ∈ U →
          ∀ ε : ℝ, 0 < ε →
          ∃ (w : a3z (step.projection ∘ step.inclusion))
            (c : V3 ≃L[ℝ] C3) (Q : OpenPartialHomeomorph s.Carrier V3)
            (J C₀ B K : SimplicialComplex ℝ V3) (q : V3 → V2)
            (H : aCl J.space C₀.space ε)
            (G : I → t.Carrier ≃ₜ t.Carrier)
            (new : aSq t R wS base aEH)
            (eta : initial.rim.Homotopy new.rim),
            initial.map a ∈ w.left.source ∧ initial.map b ∈ w.right.source ∧
            step.projection (step.inclusion (initial.map a)) ∈ Q.source ∧
            Q (step.projection (step.inclusion (initial.map a))) = 0 ∧
            Q.source ⊆ U ∩ w.target ∧ J.faces.Finite ∧ J.space ⊆ Q.target ∧
            (∀ k, (s.charts k).symm.trans Q ∈ jz V3) ∧
            (∀ k, (t.charts k).symm.trans (w.left.trans Q) ∈ jz V3 ∧
              (t.charts k).symm.trans (w.right.trans Q) ∈ jz V3) ∧
            (step.projection ∘ step.inclusion) ⁻¹' (Q.symm '' J.space) =
              (w.left.trans Q).symm '' J.space ∪ (w.right.trans Q).symm '' J.space ∧
            Continuous (fun z : I × t.Carrier => G z.1 z.2) ∧
            Continuous (fun z : I × t.Carrier => (G z.1).symm z.2) ∧
            (∀ x, G 0 x = x) ∧
            (∀ u, EqOn (G u)
              ((w.right.trans Q).symm ∘ H.map u ∘ (w.right.trans Q))
                (w.right.trans Q).source) ∧
            (∀ u, EqOn (G u) id ((w.right.trans Q).symm '' J.space)ᶜ) ∧
            (∀ u, EqOn (G u) id ((w.right.trans Q).symm '' C₀.space)) ∧
            (∀ u, EqOn (G u) id w.left.source) ∧
            (∀ u, (G u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R ∧
              (G u) ⁻¹' frontier (t.projection ⁻¹' R) = frontier (t.projection ⁻¹' R) ∧
              (G u) ⁻¹' (t.projection ⁻¹' wS) = t.projection ⁻¹' wS) ∧
            (∀ u k l, (t.charts k).symm.trans
              ((G u).toOpenPartialHomeomorph.trans (t.charts l)) ∈ jz V3) ∧
            (∀ x, new.map x = G 1 (initial.map x)) ∧
            new.aFh = initial.aFh.trans (eta.evalAt ajf) ∧
            B.faces.Finite ∧ K.faces.Finite ∧ K ≤ B ∧
            B.space = (w.right.trans Q) ''
              (new.map '' D ∩ (w.right.trans Q).source) ∩ J.space ∧
            K.space = (w.right.trans Q) ''
              (new.map '' Rim ∩ (w.right.trans Q).source) ∩ J.space ∧
            K.space = B.space ∩ {z | (c z).1.1 = 0} ∧
            B.n9 q ∧ InjOn q B.space ∧ MapsTo q B.space D ∧
            (∀ z ∈ B.space, z ∈ K.space ↔ q z ∈ Rim) ∧
            (∀ v ∈ K.vertices, (c v).2 ≠ 0) ∧
            (∀ z ∈ K.space, z ∈ interior J.space → (c z).2 = 0 →
              ∀ W : Set s.Carrier, IsOpen W → Q.symm z ∈ W →
                ∃ T : OpenPartialHomeomorph s.Carrier V3,
                  Q.symm z ∈ T.source ∧ T (Q.symm z) = 0 ∧ T.source ⊆ W ∩ Q.source ∧
                  (∀ k, (s.charts k).symm.trans T ∈ jz V3) ∧
                  (step.projection ∘ step.inclusion) ⁻¹' T.source =
                    (w.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∪
                      (w.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∧
                  (∀ y ∈ T.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ (c (T y)).2) ∧
                  (∀ y ∈ T.source,
                    y ∈ frontier (s.projection ⁻¹' R) ↔ (c (T y)).2 = 0) ∧
                  (∀ y ∈ T.source,
                    y ∈ (step.projection ∘ step.inclusion) ''
                      (new.map '' D ∩ w.left.source) ↔
                        0 ≤ (c (T y)).2 ∧ (c (T y)).1.1 = 0) ∧
                  ∀ y ∈ T.source,
                    y ∈ (step.projection ∘ step.inclusion) ''
                      (new.map '' D ∩ w.right.source) ↔
                        0 ≤ (c (T y)).2 ∧ (c (T y)).1.2 = 0) ∧
            (∀ z ∈ B.space, z ∈ interior J.space → 0 < (c z).1.1 → (c z).2 = 0 →
              ∀ W : Set s.Carrier, IsOpen W → Q.symm z ∈ W →
                ∃ T : OpenPartialHomeomorph s.Carrier V3,
                  Q.symm z ∈ T.source ∧ T (Q.symm z) = 0 ∧
                  T.source ⊆ W ∩ (Q.source ∩ interior (s.projection ⁻¹' R)) ∧
                  (∀ k, (s.charts k).symm.trans T ∈ jz V3) ∧
                  (step.projection ∘ step.inclusion) ⁻¹' T.source =
                    (w.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∪
                      (w.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∧
                  (∀ y ∈ T.source,
                    y ∈ (step.projection ∘ step.inclusion) ''
                      (new.map '' D ∩ w.left.source) ↔ (c (T y)).1.1 = 0) ∧
                  ∀ y ∈ T.source,
                    y ∈ (step.projection ∘ step.inclusion) ''
                      (new.map '' D ∩ w.right.source) ↔ (c (T y)).2 = 0) ∧
            (∃ Small : Set t.Carrier,
              IsCompact Small ∧ IsCompact (Small ∪ G 1 '' Small) ∧
              Small ∪ G 1 '' Small ⊆ (w.right.trans Q).symm '' interior J.space ∧
              step.projection (step.inclusion (initial.map a)) ∈
                (step.projection ∘ step.inclusion) '' Small ∧
              ∀ u, EqOn (G u) id (initial.map '' D \ Small)) ∧
            Nonempty (gTE initial.map (w.right.trans Q) c J C₀ B q ε H) ∧
            (∀ y ∈ Q.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ (c (Q y)).1.1) ∧
            (∀ y ∈ Q.source,
              y ∈ (step.projection ∘ step.inclusion) '' (initial.map '' D ∩ w.left.source) ↔
                0 ≤ (c (Q y)).1.1 ∧ (c (Q y)).2 = 0) ∧
            (∀ y ∈ Q.source,
              y ∈ (step.projection ∘ step.inclusion) '' (new.map '' D ∩ w.left.source) ↔
                0 ≤ (c (Q y)).1.1 ∧ (c (Q y)).2 = 0) ∧
            (∀ y ∈ Q.source,
              y ∈ (fun z : V2 × V2 ↦
                step.projection (step.inclusion (initial.map z.1))) '' data.exceptional →
              y = step.projection (step.inclusion (initial.map a))) ∧
            ∃ (Z : SimplicialComplex ℝ (V2 × V2)) (E : SimplicialComplex ℝ V2)
              (first : Z.space ≃ₜ E.space),
              Z.faces.Finite ∧ E.faces.Finite ∧
              Z.space = {z | z.1 ∈ D ∧ z.2 ∈ D ∧
                step.projection (step.inclusion (new.map z.1)) =
                  step.projection (step.inclusion (new.map z.2)) ∧ z.1 ≠ z.2} ∧
              E.space = {x | x ∈ D ∧ ∃ y ∈ D, x ≠ y ∧
                step.projection (step.inclusion (new.map x)) =
                  step.projection (step.inclusion (new.map y))} ∧
              first.f8 ∧ first.symm.f8 ∧
              ∀ z : Z.space, (first z : V2) = z.val.1 := by
  classical
  dsimp only
  intro a b hab bG7 hpair U hU haU ε hε
  obtain ⟨w, c, Q, J, C₀, B, K, q, H, G, new, eta, ha, hb, haQ, hQzero,
    hQU, hJ, hJQ, akn, bfn, oL, hG, apS, aoQ, oA,
    anQ, dgq, bU0, bEa, anu, b3n, abf,
    hB, hK, hKB, hBs, hKs, a0F, hqB, hqi, hqD, cMh, aeu, mD,
    ⟨history⟩, wD, iQ0, e2d, hbad, relation⟩ :=
    bny.aa1B step he hF hopen old
      data a b hab bG7 hpair U hU haU ε hε
  have hJT : J.space ⊆ (w.right.trans Q).target := by
    intro z hz
    refine ⟨hJQ hz, ?_⟩
    exact w.bG6.symm.subset ((hQU (Q.map_target (hJQ hz))).2)
  let Small := (w.right.trans Q).symm '' closedBall (0 : V3) history.radius
  obtain ⟨biS, aa1C, gTA, iQO⟩ :=
    iQE (w.right.trans Q) (data.initial.map '' D)
      J.space history.sheet.space C₀.space history.radius history.mPh hJT
      history.fuM history.ci5 H G oA anQ dgq
  have hcenter : step.projection (step.inclusion (data.initial.map a)) ∈
      (step.projection ∘ step.inclusion) '' Small := by
    have eWW : (0 : V3) ∈ closedBall (0 : V3) history.radius :=
      mem_closedBall_self history.radius_pos.le
    have dP4 := hJT (interior_subset (history.mPh eWW))
    refine ⟨(w.right.trans Q).symm 0, ⟨0, eWW, rfl⟩, ?_⟩
    have bPz : (0 : V3) ∈ Q.target := hQzero ▸ Q.map_source haQ
    have hzW : Q.symm 0 ∈ w.right.target := dP4.2
    change (step.projection ∘ step.inclusion) (w.right.symm (Q.symm 0)) = _
    rw [← congrFun w.arF _, w.right.right_inv hzW, ← hQzero, Q.left_inv haQ]
  refine ⟨w, c, Q, J, C₀, B, K, q, H, G, new, eta, ha, hb, haQ, hQzero,
    hQU, hJ, hJQ, akn, bfn, oL, hG, apS, aoQ, oA,
    anQ, dgq, bU0, bEa, anu, b3n, abf,
    hB, hK, hKB, hBs, hKs, a0F, hqB, hqi, hqD, cMh, aeu, mD,
    ?_, ⟨Small, biS, aa1C, gTA, hcenter, iQO⟩,
    ⟨history⟩, wD, iQ0, e2d, hbad, relation⟩
  intro z hzB hzJ hzR hz0 W hW hzW
  let positive : Set V3 := {x | 0 < (c x).1.1}
  have mo : IsOpen positive := isOpen_lt continuous_const (by fun_prop)
  let O := (interior J.space ∩ (Q.target ∩ Q.symm ⁻¹' W)) ∩ positive
  have hO : IsOpen O :=
    (isOpen_interior.inter (Q.symm.isOpen_inter_preimage hW)).inter mo
  have hzO : z ∈ O := ⟨⟨hzJ, hJQ (interior_subset hzJ), hzW⟩, hzR⟩
  obtain ⟨T, hzT, hTs, hTz, aw1, hflat, hTK⟩ :=
    data.aa1D step a w c Q J C₀ B q ε H history
      hJQ akn hQzero iQ0 hbad z hzB hzJ hzR hz0 O hO hzO
  have aa1E : Q.source ∩ Q ⁻¹' positive ⊆ interior (s.projection ⁻¹' R) := by
    apply interior_maximal _ (Q.isOpen_inter_preimage mo)
    intro y hy
    exact (wD y hy.1).mpr (le_of_lt hy.2)
  apply khl s.charts
    (step.projection ∘ step.inclusion) w (new.map '' D) Q c J.space B.space
    (interior (s.projection ⁻¹' R)) W (fun _ hy => (hQU hy).2) akn hJQ hBs.symm
    hzJ T hzT hTz (fun _ hx => (hTs hx).1) aw1
  · intro y hy hyT
    exact aa1E ⟨hy, (hTs hyT).2⟩
  · intro y hy hyT
    rw [e2d y hy]
    have hp : 0 ≤ (c (Q y)).1.1 := le_of_lt (hTs hyT).2
    simp only [hp, true_and]
    exact hflat (Q y) hyT
  · exact hTK
end Geometry.aaU
end
section
open Set Metric Geometry CategoryTheory
open scoped BigOperators
namespace PoincareMT.aY
universe u
local notation "V3" => (Fin 3 → ℝ)
theorem aaAi
    {X κ : Type u} {ι : Type*} [Qb X] [T2Space X]
    [Fintype κ] [Qh κ] {e : ι → Qa X V3}
    (R Q : Set X) [Fintype (ConnectedComponents Q)] [Qh (ConnectedComponents Q)]
    (hR : Qf R) (aZc : j3 e R) (hRc : IsConnected R)
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (O : κ → Set X) (B : κ × Bool → Set X)
    (H : ∀ i b, S i ≃ₜ B (i,b)) (W : ∀ i, (S i × unitInterval) ≃ₜ closure (O i))
    (D : ConnectedComponents Q → Set X) (ends : κ → Bool → ConnectedComponents Q)
    (hQ : Q = R \ ⋃ i,O i) (hcQ : IsClosed Q)
    (hO : ∀ i, IsOpen (O i)) (hCR : ∀ i, closure (O i) ⊆ R)
    (hCC : Pairwise fun i j => Disjoint (closure (O i)) (closure (O j)))
    (hcover : (⋃ i,closure (O i)) ∪ Q = R)
    (hD : ∀ v, Qf (D v) ∧ j3 e (D v) ∧ IsConnected (D v) ∧ D v ⊆ Q)
    (hDD : Pairwise fun v w => Disjoint (D v) (D w)) (cft : (⋃ v,D v) = Q)
    (adD : ∀ x : Q, D (ConnectedComponents.mk x) = connectedComponentIn Q x)
    (hinc : ∀ i v, closure (O i) ∩ D v = ⋃ b ∈ {b | ends i b = v}, B (i,b))
    (hW : ∀ i x, (W i (x,0) : X) = H i false x ∧ (W i (x,1) : X) = H i true x) :
    Fintype.card κ + 1 ≤ Module.finrank (ZMod 2) (a3x.homology R 1) +
      {v | Limits.IsZero (a3x.homology (D v) 1)}.ncard := by
  classical
  let : ConnectedSpace R := isConnected_iff_connectedSpace.mp hRc
  let := aZc.iN9 hR 1
  have hQR : Q ⊆ R := hQ ▸ sdiff_subset
  obtain ⟨q,hqD,hqC⟩ := a2b.aaoa R D
    (fun i => closure (O i)) (fun i b => B (i,b)) ends (fun i => S i) W
    (fun v => (hD v).1.isClosed) (fun _ => isClosed_closure) hDD hCC
    (by rw [cft,union_comm]; exact hcover) hinc
    (fun i b x => a2b.aan9 (fun b => B (i,b)) (H i) (W i) (hW i) b x)
  have hnonempty (i : κ) : Nonempty (S i) := by
    obtain ⟨x,hx⟩ := (show (sphere (0 : V3) 1).Nonempty from
      NormedSpace.sphere_nonempty.mpr zero_le_one)
    exact ⟨(sS i).parametrization ⟨x,hx⟩⟩
  let : ∀ i, Nonempty (S i) := hnonempty
  have bza (i : κ) (b : Bool) (x : S i) :
      (W i (x,if b then 1 else 0) : X) ∈ D (ends i b) := by
    have hb : (W i (x,if b then 1 else 0) : X) ∈ B (i,b) := by
      cases b
      · simpa only [Bool.false_eq_true,if_false,(hW i x).1] using (H i false x).property
      · simpa only [if_true,(hW i x).2] using (H i true x).property
    exact ((hinc i (ends i b)).symm.subset (mem_iUnion₂.mpr ⟨b,rfl,hb⟩)).2
  obtain ⟨s,hqs⟩ := a2b.aam6 R D
    (fun i => closure (O i)) (fun v => (hD v).2.1) (fun v => (hD v).2.2.1)
    (fun v => (hD v).2.2.2.trans hQR) hCR (fun i => S i) W ends bza q hqD hqC
  have fts (i : κ) : closure (O i) ∩ Q = B (i,false) ∪ B (i,true) := by
    ext x
    constructor
    · rintro ⟨hxC,hxQ⟩
      obtain ⟨v,hv⟩ := mem_iUnion.mp (cft.symm ▸ hxQ)
      obtain ⟨b,_,hb⟩ := mem_iUnion₂.mp ((hinc i v).subset ⟨hxC,hv⟩)
      cases b
      · exact Or.inl hb
      · exact Or.inr hb
    · intro hx
      have hb : ∃ b : Bool, x ∈ B (i,b) := by
        rcases hx with hx | hx
        · exact ⟨false,hx⟩
        · exact ⟨true,hx⟩
      obtain ⟨b,hb⟩ := hb
      have hh := (hinc i (ends i b)).symm.subset (mem_iUnion₂.mpr ⟨b,rfl,hb⟩)
      exact ⟨hh.1,cft ▸ mem_iUnion.mpr ⟨ends i b,hh.2⟩⟩
  let j : C(Q,R) := ⟨Set.inclusion hQR,continuous_inclusion _⟩
  have hj : Function.Injective (a3x.a9A j 1) :=
    aaAm sS R Q O B W H hQ hcQ hO hCR hCC fts hW
  have hzero : a3x.a9A j 1 ≫
      a3x.a9A q 1 = 0 :=
    a2b.aaAg R Q hQR D adD ends q hqD 1 one_ne_zero
  have aeu : ∀ v, ∃ x, (q x : a2b.Ambient (ConnectedComponents Q) κ) =
      a2b.vertex v := by
    intro v
    obtain ⟨x,hx⟩ := (hD v).2.2.1.nonempty
    exact ⟨⟨x,hQR ((hD v).2.2.2 hx)⟩,hqD v _ hx⟩
  have bap := a2b.aaAn ends q aeu
  have hbound := a2b.aaAo ends j q s hqs hj hzero
  have hsum := j3.aaAp Q D (fun v => (hD v).1)
    (fun v => (hD v).2.1) hDD cft 1
  rw [hsum] at hbound
  have hcount := j3.aazz D
    (fun v => (hD v).1) (fun v => (hD v).2.1) 1
  omega
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem aala
    {X ι κ : Type*} [MetricSpace X]
    {e : ι → Qa X (Fin 3 → ℝ)} {R Q T U : Set X}
    (O : κ → Set X) (aoW : Q = R \ ⋃ i,O i)
    (hdis : Pairwise fun i j => Disjoint (closure (O i)) (closure (O j)))
    (hQ : Qf Q) (he : j3 e Q)
    (sT : oG e T) (hTQ : T ⊆ interior Q)
    (hU : IsOpen U) (hTU : T ⊆ U) :
    ∃ (Q' N : Set X) (B : Bool → Set X) (H : ∀ b,T ≃ₜ B b)
      (_sB : ∀ b,oG e (B b))
      (W : (T × unitInterval) ≃ₜ closure N) (r : X → X),
      Nonempty (eBo e Q T N B) ∧
      (∀ (b : Bool) (A : Set X), adW e A (B b) → A ⊆ Q' →
        ∃ A', Nonempty (adW e A' T) ∧ A ⊆ interior A' ∧
          A' ⊆ A ∪ closure N ∧ A' ⊆ Q) ∧
      Q' = Q \ N ∧ Q' = R \ ((⋃ i,O i) ∪ N) ∧
      Qf Q' ∧ j3 e Q' ∧
      IsOpen N ∧ Qf (closure N) ∧ IsConnected (closure N) ∧
      closure N ⊆ U ∩ interior Q ∧
      (∀ i,Disjoint (closure N) (closure (O i))) ∧
      Pairwise (fun i j : Option κ =>
        Disjoint (closure (i.elim N O)) (closure (j.elim N O))) ∧
      closure N ∩ Q' = B false ∪ B true ∧
      Pairwise (fun b d => Disjoint (B b) (B d)) ∧
      frontier Q' = frontier Q ∪ ⋃ b,B b ∧ Q' \ U = Q \ U ∧
      (∀ x,(W (x,0) : X) = H false x ∧ (W (x,1) : X) = H true x) ∧
      (∀ x,(W (x,⟨(1 / 2 : ℝ),by norm_num⟩) : X) = x) ∧
      (∀ z,(W z : X) ∈ N ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) ∧
      (∀ z,(W z : X) ∈ T ↔ (z.2 : ℝ) = 1 / 2) ∧ T ⊆ closure N ∧
      Qg r (Q \ T) ∧ MapsTo r (Q \ T) Q' ∧ EqOn r id Q' ∧
      (∀ x ∈ Q \ T,r x ∈ connectedComponentIn (Q \ T) x) ∧
      (∀ x ∈ Q',connectedComponentIn Q' x = connectedComponentIn (Q \ T) x ∩ Q') ∧
      ∀ x ∈ Q \ T,connectedComponentIn Q' (r x) =
        connectedComponentIn (Q \ T) x ∩ Q' := by
  obtain ⟨d, hdS, hdN, z8, aE3⟩ :=
    aal7 (fun _ : Unit => T) (fun _ => sT)
      (fun _ _ hne => False.elim (hne (Subsingleton.elim _ _)))
      hQ he (fun _ => hTQ) hU (fun _ => hTU)
  have hmarks : ∃ (H : ∀ b : Unit × Bool, d.spheres b.1 ≃ₜ d.ports b)
      (W : ∀ i, (d.spheres i × unitInterval) ≃ₜ closure (d.collar i)),
      (∀ i x, (W i (x,0) : X) = H (i,false) x ∧ (W i (x,1) : X) = H (i,true) x) ∧
      (∀ i x, (W i (x,⟨(1/2 : ℝ),by norm_num⟩) : X) = x) ∧
      (∀ i z, (W i z : X) ∈ d.collar i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) ∧
      (∀ i z, (W i z : X) ∈ d.spheres i ↔ (z.2 : ℝ) = 1/2) ∧
      (∀ i, d.spheres i ⊆ closure (d.collar i)) :=
    ⟨d.dHF, d.product, d.endpoints, d.center, d.dfU,
      d.dXp, d.dsZ⟩
  rw [hdS] at hmarks
  obtain ⟨H, W, hW, hcenter, hopen, hT, hTN⟩ := hmarks
  let Q' := d.carrier
  let N := d.collar
  let B := d.ports
  have j8 : Q' = Q \ ⋃ i, N i := rfl
  have hQ' : Qf Q' := d.dfT
  have he' : j3 e Q' := d.b2Y
  have hN (i : Unit) : IsOpen (N i) ∧ Qf (closure (N i)) ∧
      IsConnected (closure (N i)) ∧ closure (N i) ⊆ U ∩ interior Q :=
    ⟨d.dXo i, (hdN i).1, (hdN i).2.1,
      fun x hx => ⟨(hdN i).2.2 hx, d.cwh i hx⟩⟩
  have kS := d.dHH
  have avM := d.cU3
  have cW : frontier Q' = frontier Q ∪ ⋃ b, B b := d.cLv
  have hCR (i : Unit) : closure (N i) ⊆ Q := (d.cwh i).trans interior_subset
  obtain ⟨r, hrc, hrQ, a2N, cQy, hcomp, f4L⟩ :=
    f5B Q Q' N (fun _ : Unit => T) W j8
      hQ'.isClosed hCR d.dXn hopen hT hTN
  have hunit (A : Unit → Set X) : (⋃ i,A i) = A () := by
    ext x
    constructor
    · rintro ⟨_,⟨i,rfl⟩,hi⟩
      cases i
      exact hi
    · exact fun hx => mem_iUnion.mpr ⟨(),hx⟩
  have dm6 : Q' = Q \ N () := by simpa only [hunit] using j8
  have ajC : Q' = R \ ((⋃ i,O i) ∪ N ()) := by
    rw [dm6,aoW]
    ext x
    simp only [mem_sdiff,mem_union,not_or,and_assoc]
  have mD (i : κ) : Disjoint (closure (N ())) (closure (O i)) := by
    have kO : closure (O i) ⊆ (interior Q)ᶜ := by
      apply closure_minimal _ isOpen_interior.isClosed_compl
      intro x hx hxQ
      exact (aoW.subset (interior_subset hxQ)).2 (mem_iUnion.mpr ⟨i,hx⟩)
    exact disjoint_left.mpr fun _ hx hn => kO hn ((hN ()).2.2.2 hx).2
  have mDL : Pairwise (fun i j : Option κ =>
      Disjoint (closure (i.elim (N ()) O)) (closure (j.elim (N ()) O))) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact False.elim (hij rfl)
      | some j => exact mD j
    | some i =>
      cases j with
      | none => exact (mD i).symm
      | some j => exact hdis (fun h => hij (congrArg some h))
  have abY : Q' \ U = Q \ U := by
    rw [dm6]
    ext x
    constructor
    · exact fun hx => ⟨hx.1.1,hx.2⟩
    · intro hx
      exact ⟨⟨hx.1,fun hn => hx.2 ((hN ()).2.2.2 (subset_closure hn)).1⟩,hx.2⟩
  refine ⟨Q',N (),fun b => B ((),b),fun b => H ((),b),fun b => d.bDP ((),b),
    W (),r,z8 (), (fun b A => aE3 ((),b) A),dm6,ajC,hQ',he',
    (hN ()).1,(hN ()).2.1,(hN ()).2.2.1,
    (hN ()).2.2.2,mD,mDL,kS (),?_,?_,abY,
    hW (),hcenter (),hopen (),hT (),hTN (),?_,?_,a2N,?_,?_,?_⟩
  · intro b d hbd
    exact avM (fun h => hbd (congrArg Prod.snd h))
  · rw [cW]
    congr 1
    ext x
    constructor
    · intro hx
      obtain ⟨⟨u,b⟩,hb⟩ := mem_iUnion.mp hx
      cases u
      exact mem_iUnion.mpr ⟨b,hb⟩
    · intro hx
      obtain ⟨b,hb⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨((),b),hb⟩
  · simpa only [hunit] using hrc
  · simpa only [hunit] using hrQ
  · simpa only [hunit] using cQy
  · simpa only [hunit] using hcomp
  · simpa only [hunit] using f4L
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aA6
local notation "V3" => (Fin 3 → ℝ)
variable {ι κ α ν : Type*} [Fintype ι] [Fintype κ]
  (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L]
  {e : α → Qa (lY ι κ L) V3}
  {R : Set (lY ι κ L)} (c : aA6 e R ν)
theorem aaq0
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hR : R = univ)
    (Q : ν × Bool → Set (lY ι κ L)) (t : Finset (ν × Bool))
    (bQI : ∀ b,frontier (Q b) = c.ports b)
    (hball : ∀ b,aPk V3 (Q b) (c.ports b))
    (hdis : Pairwise fun b d : t => Disjoint (Q b) (Q d))
    (cD8 : ∀ b,b ∉ t → ∃ d : t,Q b ⊆ interior (Q d))
    (bkB : frontier (R \ ⋃ d : t,interior (Q d)) =
      frontier R ∪ ⋃ d : t,c.ports d) (i : ν) :
    R \ ⋃ d : t,interior (Q d) ≠ closure (c.collar i) := by
  classical
  intro heq
  have aeG (b : Bool) : (i,b) ∈ t := by
    by_contra hn
    obtain ⟨d,hd⟩ := cD8 (i,b) hn
    obtain ⟨x,hx⟩ := (c.bDP (i,b)).isConnected.nonempty
    have hxA : x ∈ R \ ⋃ d : t,interior (Q d) :=
      heq.symm ▸ c.ciG (i,b) hx
    exact hxA.2 (mem_iUnion.mpr ⟨d,hd ((hball (i,b)).1 hx)⟩)
  have aaq1 (d : t) : (d : ν × Bool) = (i,false) ∨ (d : ν × Bool) = (i,true) := by
    obtain ⟨x,hx⟩ := (c.bDP d).isConnected.nonempty
    have ag8 : x ∈ frontier (closure (c.collar i)) := by
      rw [← heq,bkB]
      exact Or.inr (mem_iUnion.mpr ⟨d,hx⟩)
    have b29 := frontier_closure_subset ag8
    rw [c.qNR] at b29
    rcases b29 with hx0 | hx1
    · left
      by_contra hn
      exact disjoint_left.mp (c.cU3 hn) hx hx0
    · right
      by_contra hn
      exact disjoint_left.mp (c.cU3 hn) hx hx1
  have aaq2 : Disjoint (Q (i,false)) (Q (i,true)) :=
    hdis (i := ⟨(i,false),aeG false⟩) (j := ⟨(i,true),aeG true⟩)
      (by intro h; have hh := congrArg (fun d : t => d.val.2) h; cases hh)
  have adq (b : Bool) : closure (c.collar i) ∩ Q (i,b) = c.ports (i,b) := by
    ext x
    constructor
    · rintro ⟨hxC,hxQ⟩
      have hxA : x ∈ R \ ⋃ d : t,interior (Q d) := heq.symm ▸ hxC
      rw [← bQI]
      exact ⟨subset_closure hxQ,fun hi =>
        hxA.2 (mem_iUnion.mpr ⟨⟨(i,b),aeG b⟩,hi⟩)⟩
    · intro hx
      exact ⟨c.ciG (i,b) hx,(hball (i,b)).1 hx⟩
  apply c.aaqY L i hdim
    (fun b => Q (i,b)) (fun b => hball (i,b)) aaq2 adq
  apply eq_univ_of_forall
  intro x
  by_cases hx : x ∈ R \ ⋃ d : t,interior (Q d)
  · exact Or.inl (Or.inl (heq ▸ hx))
  · have hxR : x ∈ R := hR.symm ▸ mem_univ x
    have cRE : x ∈ ⋃ d : t,interior (Q d) := by
      by_contra hn
      exact hx ⟨hxR,hn⟩
    obtain ⟨d,hd⟩ := mem_iUnion.mp cRE
    rcases aaq1 d with hd0 | hd1
    · exact Or.inl (Or.inr (hd0 ▸ interior_subset hd))
    · exact Or.inr (hd1 ▸ interior_subset hd)
theorem aaqZ
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hR : R = univ)
    (Q : ν × Bool → Set (lY ι κ L)) (t : Finset (ν × Bool))
    (bQI : ∀ b,frontier (Q b) = c.ports b)
    (hball : ∀ b,aPk V3 (Q b) (c.ports b))
    (hdis : Pairwise fun b d : t => Disjoint (Q b) (Q d))
    (cD8 : ∀ b,b ∉ t → ∃ d : t,Q b ⊆ interior (Q d))
    (bkB : frontier (R \ ⋃ d : t,interior (Q d)) =
      frontier R ∪ ⋃ d : t,c.ports d)
    (hA : j3 e (R \ ⋃ d : t,interior (Q d)))
    (hAc : IsConnected (R \ ⋃ d : t,interior (Q d))) :
    (R \ ⋃ d : t,interior (Q d)) ⊆ c.carrier ∧
      ∀ x ∈ R \ ⋃ d : t,interior (Q d),
        connectedComponentIn c.carrier x = R \ ⋃ d : t,interior (Q d) := by
  have cW : frontier (R \ ⋃ d : t,interior (Q d)) ⊆
      frontier R ∪ ⋃ b,c.ports b := by
    rw [bkB]
    exact union_subset_union_right _ (iUnion_subset fun d => subset_iUnion _ (d : ν × Bool))
  have hAC : (R \ ⋃ d : t,interior (Q d)) ⊆ c.carrier := by
    intro x hx
    refine ⟨hx.1,?_⟩
    intro cRE
    obtain ⟨i,hi⟩ := mem_iUnion.mp cRE
    rcases c.qNS hA hAc cW
      (c.qNT Q t bQI cD8 bkB) i with hd | heq
    · exact disjoint_left.mp hd hx hi
    · exact c.aaq0 L hdim hR
        Q t bQI hball hdis cD8 bkB i heq
  exact ⟨hAC,fun _ hx => c.qNU hA hAc hAC cW hx⟩
end PoincareMT.aY.aA6
end
section
open Set Metric Geometry aoI
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Base" => frontier (aqr 1)
local notation "I" => Icc (0 : ℝ) 1
theorem aasU
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {U S : Set X}
    (W : U ≃ₜ (Base ×ˢ I : Set (P3 × ℝ))) (σ : P3 × ℝ → X)
    (hσ : e5 e σ (Base ×ˢ I))
    (aBp : ∀ z : (Base ×ˢ I : Set (P3 × ℝ)), σ z = (W.symm z : X))
    (b : Bool) (hSU : S ⊆ U)
    (hmark : ∀ x : U, (x : X) ∈ S ↔
      (W x : P3 × ℝ).2 = if b then (1 : ℝ) else 0) :
    IsConnected U ∧
      ∃ (T : Set X) (_sT : oG e T),
        frontier U = S ∪ T ∧ Disjoint S T := by
  have hpair : c8 P3 (aqr 1) Base := by
    rw [fsS (Or.inl rfl)]
    exact eBN (Or.inl rfl)
  obtain ⟨C,_,hCb⟩ := hpair.aXz
    (ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]) : P3 ≃L[ℝ] V3)
  let db := C.aqz hpair.1 isClosed_closedBall.frontier_subset hCb
  have hBc : IsConnected Base := db.eBv
    (isCompact_closedBall _ _) (convex_closedBall _ _)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ (by simp)
  have himage : σ '' (Base ×ˢ I) = U := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact (aBp ⟨z,hz⟩).symm ▸ (W.symm ⟨z,hz⟩).property
    · intro x hx
      exact ⟨W ⟨x,hx⟩,(W ⟨x,hx⟩).property,
        (aBp _).trans (congrArg Subtype.val (W.symm_apply_apply _))⟩
  have hUc : IsConnected U := himage ▸
    (hBc.prod (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1))).image _ hσ.continuousOn
  let T := σ '' (Base ×ˢ {if b then (0 : ℝ) else 1})
  have hbt : (if b then (0 : ℝ) else 1) ∈ I := by cases b <;> norm_num
  obtain ⟨sT⟩ := kcX W σ hσ aBp hbt
  have hvalue (z : (Base ×ˢ I : Set (P3 × ℝ))) :
      W ⟨σ z,(aBp z).symm ▸ (W.symm z).property⟩ = z := by
    have hx : (⟨σ z,(aBp z).symm ▸ (W.symm z).property⟩ : U) = W.symm z :=
      Subtype.ext (aBp z)
    rw [hx,W.apply_symm_apply]
  have fsK (x : U) : (x : X) ∈ T ↔
      (W x : P3 × ℝ).2 = if b then (0 : ℝ) else 1 := by
    constructor
    · rintro ⟨z,hz,hzx⟩
      have hzI : z ∈ Base ×ˢ I := ⟨hz.1,hz.2 ▸ hbt⟩
      have hxx : x = ⟨σ z,(aBp ⟨z,hzI⟩).symm ▸ (W.symm ⟨z,hzI⟩).property⟩ :=
        Subtype.ext hzx.symm
      rw [hxx,hvalue ⟨z,hzI⟩]
      exact hz.2
    · intro hx
      exact ⟨W x,⟨(W x).property.1,hx⟩,
        (aBp _).trans (congrArg Subtype.val (W.symm_apply_apply x))⟩
  have hTU : T ⊆ U := by
    rintro _ ⟨z,hz,rfl⟩
    exact (aBp ⟨z,hz.1,hz.2 ▸ hbt⟩).symm ▸ (W.symm ⟨z,hz.1,hz.2 ▸ hbt⟩).property
  obtain ⟨hU,_,cW⟩ := iNe W σ hσ aBp
  refine ⟨hUc,T,sT,?_,?_⟩
  · rw [cW]
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hzt : z.2 = 0 ∨ z.2 = 1 := hz.2
      have hzI : z ∈ Base ×ˢ I := ⟨hz.1,by rcases hzt with h | h <;> rw [h] <;> norm_num⟩
      let y : U := ⟨σ z,(aBp ⟨z,hzI⟩).symm ▸ (W.symm ⟨z,hzI⟩).property⟩
      have hy := hvalue ⟨z,hzI⟩
      change W y = ⟨z,hzI⟩ at hy
      change (y : X) ∈ S ∪ T
      rw [mem_union,hmark,fsK,hy]
      cases b <;> simpa [or_comm] using hzt
    · intro hx
      have hxU : x ∈ U := hx.elim (fun h => hSU h) (fun h => hTU h)
      let y : U := ⟨x,hxU⟩
      have hzt : (W y : P3 × ℝ).2 = 0 ∨ (W y : P3 × ℝ).2 = 1 := by
        rcases hx with hs | ht
        · have hh := (hmark y).mp hs
          cases b <;> simp_all
        · have hh := (fsK y).mp ht
          cases b <;> simp_all
      exact ⟨W y,⟨(W y).property.1,hzt⟩,
        (aBp _).trans (congrArg Subtype.val (W.symm_apply_apply y))⟩
  · apply disjoint_left.mpr
    intro x hxS hxT
    have hs := (hmark ⟨x,hSU hxS⟩).mp hxS
    have ht := (fsK ⟨x,hSU hxS⟩).mp hxT
    cases b <;> simp_all
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => (P2 × ℝ)
theorem aatO
    {X ι κ : Type*} [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (J M : SimplicialComplex ℝ V3) (hJ : J.faces.Finite) (hJQ : J.space ⊆ Q.target)
    (bYH : ∀ x ∈ J.space, Q.symm x ∈ ⋃ i, S i ↔ x ∈ M.space)
    {n : ℕ} (L : Polygon V3 (n + 3)) (hLi : Function.Injective L)
    (hL : L.vH) {D : Set V3}
    (hD : c8 P2 D (L.boundary ℝ)) (hDJ : D ⊆ interior J.space)
    (hcap : (Q.symm '' D) ∩ (⋃ j, S j) = Q.symm '' L.boundary ℝ)
    (i : κ) (egl : Q.symm '' L.boundary ℝ ⊆ S i)
    (bbo : ∀ w ∈ L.boundary ℝ, ∀ O : Set V3, IsOpen O → w ∈ O →
      ∃ B : Qa V3 P3,
        w ∈ B.source ∧ B.source ⊆ O ∧ B w = 0 ∧
        (∀ x ∈ B.source, x ∈ M.space ↔ (B x).2 = 0) ∧
        ∀ x ∈ L.boundary ℝ ∩ B.source, (B x).1.1 = 0) :
    ∃ (m : ℕ) (R : Polygon V3 (m + 3)) (d₀ d₁ : Set V3),
      Function.Injective R ∧ R.vH ∧
      c8 P2 d₀ (R.boundary ℝ) ∧
      c8 P2 d₁ (R.boundary ℝ) ∧
      d₀ ∪ d₁ = sphere (0 : V3) 1 ∧ d₀ ∩ d₁ = R.boundary ℝ ∧
      ((sS i).map '' d₀) ∪ ((sS i).map '' d₁) = S i ∧
      ((sS i).map '' d₀) ∩ ((sS i).map '' d₁) = Q.symm '' L.boundary ℝ ∧
      ∃ (s₀ : oG e (((sS i).map '' d₀) ∪ (Q.symm '' D)))
        (s₁ : oG e (((sS i).map '' d₁) ∪ (Q.symm '' D))),
        EqOn s₀.map (sS i).map d₀ ∧ EqOn s₁.map (sS i).map d₁ ∧
        s₀.map '' d₁ = Q.symm '' D ∧ s₁.map '' d₀ = Q.symm '' D ∧
        ((((sS i).map '' d₀) ∪ (Q.symm '' D)) ∪
          (((sS i).map '' d₁) ∪ (Q.symm '' D)) = S i ∪ (Q.symm '' D)) ∧
        ((((sS i).map '' d₀) ∪ (Q.symm '' D)) ∩
          (((sS i).map '' d₁) ∪ (Q.symm '' D)) = Q.symm '' D) ∧
        ∀ j, j ≠ i →
          Disjoint (((sS i).map '' d₀) ∪ (Q.symm '' D)) (S j) ∧
          Disjoint (((sS i).map '' d₁) ∪ (Q.symm '' D)) (S j) := by
  classical
  obtain ⟨P, hP, hPs, _, qOV⟩ := (sS i).dHM Q hQ J hJ hJQ
  have hDQ : D ⊆ Q.target := hDJ.trans (interior_subset.trans hJQ)
  have hLP : L.boundary ℝ ⊆ P.space := by
    intro x hx
    exact (qOV x (interior_subset (hDJ (hD.1 hx)))).mp
      (egl (mem_image_of_mem Q.symm hx))
  obtain ⟨U, hU, hiU, aatP, _⟩ := eZ1 S sS hdis i
  let w := L 0
  have hw : w ∈ L.boundary ℝ := L.aWK 0
  let O := interior J.space ∩ (Q.target ∩ Q.symm ⁻¹' U)
  have hO : IsOpen O := isOpen_interior.inter (Q.symm.isOpen_inter_preimage hU)
  have hwO : w ∈ O := ⟨hDJ (hD.1 hw), hDQ (hD.1 hw),
    hiU (egl (mem_image_of_mem Q.symm hw))⟩
  obtain ⟨B, hwB, hBO, hBw, hBM, hBL⟩ := bbo w hw O hO hwO
  have hBP : ∀ x ∈ B.source, x ∈ P.space ↔ (B x).2 = 0 := by
    intro x hx
    have xQ := hBO hx
    have hxJ := interior_subset xQ.1
    rw [← qOV x hxJ, ← hBM x hx, ← bYH x hxJ]
    constructor
    · exact fun hx => mem_iUnion.mpr ⟨i, hx⟩
    · intro hxS
      exact aatP.subset ⟨xQ.2.2, hxS⟩
  have aatQ : (Q.symm '' D) ∩ S i = Q.symm '' L.boundary ℝ := by
    apply Subset.antisymm
    · exact fun x hx => hcap.subset ⟨hx.1, mem_iUnion.mpr ⟨i, hx.2⟩⟩
    · exact fun x hx => ⟨image_mono hD.1 hx, egl hx⟩
  obtain ⟨f, m, R, d₀, d₁, hf, hfi, hRi, hR, hRb, hd₀, hd₁,
      hunion, hinter, aar, e0J, s₀, s₁, hs₀, hs₁, kc5, kc6,
      qOW⟩ :=
    (sS i).aatR he Q hQ (fun x _ => hcover x) J P hJ hJQ hP hPs
      L hL hLi hLP B hwB hBw hBP hBL hD hDQ aatQ
  have kc7 : (((sS i).map '' d₀) ∪ (Q.symm '' D)) ∪
      (((sS i).map '' d₁) ∪ (Q.symm '' D)) = S i ∪ (Q.symm '' D) := by
    calc
      _ = (((sS i).map '' d₀) ∪ ((sS i).map '' d₁)) ∪ (Q.symm '' D) := by
        ext x
        simp only [mem_union]
        tauto
      _ = _ := congrArg (fun U => U ∪ (Q.symm '' D)) aar
  refine ⟨m, R, d₀, d₁, hRi, hR, hd₀, hd₁, hunion, hinter, aar,
    e0J, s₀, s₁, hs₀, hs₁, kc5, kc6, kc7, qOW, ?_⟩
  intro j hji
  have hDC : Disjoint (Q.symm '' D) (S j) := by
    apply disjoint_left.mpr
    intro x hxD hxj
    exact disjoint_left.mp (hdis (Ne.symm hji))
      (egl (hcap.subset ⟨hxD, mem_iUnion.mpr ⟨j, hxj⟩⟩)) hxj
  have hdisj : Disjoint (S i ∪ (Q.symm '' D)) (S j) :=
    (hdis (Ne.symm hji)).union_left hDC
  exact ⟨hdisj.mono_left (subset_union_left.trans kc7.subset),
    hdisj.mono_left (subset_union_right.trans kc7.subset)⟩
end PoincareMT.aY
end
section
open Set Geometry Module aDv
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
private theorem qOX {z : P2}
    (hz : z ∈ convexHull ℝ (range atV)) (hzero : z.2 = 0) :
    z ∈ segment ℝ (0, 0) (1, 0) := by
  rw [Polygon.ef3 rfl rfl (by norm_num : (0 : ℝ) ≤ 1)]
  obtain ⟨h0, _, h1⟩ := (b7C z).mp hz
  exact ⟨⟨h0, by simpa only [hzero, add_zero] using h1⟩, hzero⟩
private theorem aatS {z : P2}
    (hz : z ∈ convexHull ℝ (range atV)) (hzero : z.2 = 0) :
    z ∈ frontier (convexHull ℝ (range atV)) := by
  rw [atV.dgk ciL]
  apply mem_iUnion.mpr
  refine ⟨(0 : Fin 3), ?_⟩
  simpa [Polygon.edgeSet, Polygon.aq4, atV, affineSegment_eq_segment]
    using qOX hz hzero
private theorem aatT
    (a : Finset V3) (ha : AffineIndependent ℝ ((↑) : a → V3))
    (ha2 : a.card = 2) {x : V3} (hx : x ∈ convexHull ℝ (a : Set V3))
    (hxv : x ∉ a) : x ∈ intrinsicInterior ℝ (convexHull ℝ (a : Set V3)) := by
  by_contra hn
  have cW : x ∈ intrinsicFrontier ℝ (convexHull ℝ (a : Set V3)) := by
    rw [← intrinsicClosure_sdiff_intrinsicInterior]
    exact ⟨subset_intrinsicClosure hx, hn⟩
  obtain ⟨v, hv, hxv'⟩ := (ha.bYE
    (Finset.card_pos.mp (by omega)) x).mp cW
  have hcard : (a.erase v).card = 1 := by rw [Finset.card_erase_of_mem hv, ha2]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
  have hxw : x = w := by simpa only [hw, Finset.coe_singleton, convexHull_singleton,
    mem_singleton_iff] using hxv'
  exact hxv (hxw.symm ▸ Finset.mem_of_mem_erase
    (show w ∈ a.erase v by rw [hw]; simp))
private theorem aatU
    {E X : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qh E] [Qb X]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} (hSV : Disjoint S (g '' K.vertices))
    {s a : Finset E} (hs : s ∈ K.faces) (has : a ⊆ s) (ha2 : a.card = 2)
    (Q : Qa X V3) (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    (G : SimplicialComplex ℝ V3) (dQ : X ≃ₜ X) {W : Set X}
    (cLK : g '' convexHull ℝ (a : Set E) ⊆ W)
    (hagree : dQ '' S ∩ W = S ∩ W)
    (aar : Q.symm '' G.space = dQ '' S ∩ (g '' convexHull ℝ (s : Set E)))
    {x : V3} (hxG : x ∈ G.space) (hxa : x ∈ convexHull ℝ (A '' (a : Set E))) :
    x ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (a : Set E))) := by
  have hAi : InjOn A (convexHull ℝ (s : Set E)) := by
    intro x hx y hy hxy
    exact hgi (K.convexHull_subset_space hs hx) (K.convexHull_subset_space hs hy)
      (Q.injOn (hmap hx) (hmap hy) ((hA hx).trans (hxy.trans (hA hy).symm)))
  have kc8 : InjOn A (s : Set E) := hAi.mono (subset_convexHull ℝ _)
  have hind := gRh K g hgi hs Q A hmap hA
  have aatV : AffineIndependent ℝ ((↑) : (a.image A) → V3) := by
    change AffineIndependent ℝ ((↑) : ↥((a.image A : Finset V3) : Set V3) → V3)
    rw [Finset.coe_image]
    exact hind.mono (image_mono has)
  have hxnot : x ∉ a.image A := by
    rintro hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    have hvs : v ∈ convexHull ℝ (s : Set E) := subset_convexHull ℝ _ (has hv)
    have hQa : Q.symm (A v) = g v := by
      rw [← hA hvs]
      exact Q.left_inv (hmap hvs)
    have aatW : g v ∈ dQ '' S := by
      rw [← hQa]
      exact (aar.subset ⟨A v, hxG, rfl⟩).1
    have hvW : g v ∈ W := cLK ⟨v, subset_convexHull ℝ _ hv, rfl⟩
    exact disjoint_left.mp hSV (hagree.subset ⟨aatW, hvW⟩).1
      ⟨v, K.ala hs (has hv), rfl⟩
  have hcard : (a.image A).card = 2 :=
    (Finset.card_image_iff.mpr (kc8.mono has)).trans ha2
  simpa only [Finset.coe_image] using aatT
    (a.image A) aatV hcard (by simpa only [Finset.coe_image] using hxa) hxnot
private theorem aatX (R : V3 → P2) {x y : V3}
    (hxy : R x ≠ R y) (hx : (R x).2 = 0) (hy : (R y).2 = 0) :
    ∃ p : Fin 2 → V3, ({p 0, p 1} : Set V3) = {x, y} ∧
      p 0 ≠ p 1 ∧ (R (p 0)).1 < (R (p 1)).1 := by
  have fO : (R x).1 ≠ (R y).1 := fun h => hxy (Prod.ext h (hx.trans hy.symm))
  rcases lt_or_gt_of_ne fO with h | h
  · refine ⟨![x, y], by simp, ?_, h⟩
    exact fun he => hxy (congrArg R he)
  · refine ⟨![y, x], by simp [pair_comm], ?_, h⟩
    exact fun he => hxy (congrArg R he.symm)
private theorem qOY {r : ℝ} (hr : 0 < r)
    (f : P2 → P2) (hf : fF f (Icc (-r) r ×ˢ I))
    (hi : InjOn f (Icc (-r) r ×ˢ I)) {t : ℝ} (ht : t ∈ I)
    (hbase : ∀ c ∈ Icc (-r) r, f (c, t) ∈ Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ))
    {c : ℝ} (hc : c ∈ Ioo (-r) r) : (f (c, t)).1 ∈ Ioo (0 : ℝ) 1 := by
  have hI := aa2 (show -r < r by linarith)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hI
  let line : ℝ →ᴬ[ℝ] P2 :=
    (ContinuousAffineMap.id ℝ ℝ).prod (ContinuousAffineMap.const ℝ ℝ t)
  have w8 : fF line (Icc (-r) r) :=
    ⟨K, hK, hKs, K.wY line⟩
  have htrace : fF (fun c => f (c, t)) (Icc (-r) r) :=
    hf.comp w8 (fun c hc => ⟨hc, ht⟩)
  have hscalar : fF (fun c => (f (c, t)).1) (Icc (-r) r) := by
    obtain ⟨N, hN, hNs, hNt⟩ := htrace
    exact ⟨N, hN, hNs, hNt.postcomp (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap⟩
  have aatY : InjOn (fun c => (f (c, t)).1) (Icc (-r) r) := by
    intro c hc d hd heq
    have hp : f (c, t) = f (d, t) :=
      Prod.ext heq ((hbase c hc).2.trans (hbase d hd).2.symm)
    exact congrArg Prod.fst (hi ⟨hc, ht⟩ ⟨hd, ht⟩ hp)
  have hopen := hscalar.ciM rfl aatY
    (show c ∈ interior (Icc (-r) r) by simpa only [interior_Icc] using hc)
  have hsub : (fun c => (f (c, t)).1) '' Icc (-r) r ⊆ Icc (0 : ℝ) 1 := by
    rintro _ ⟨c, hc, rfl⟩
    exact (hbase c hc).1
  simpa only [interior_Icc] using interior_mono hsub hopen
theorem aatZ
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X] [T2Space X] [Finite κ]
    {e : ι → OpenPartialHomeomorph X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdisjoint : Pairwise fun i j => Disjoint (S i) (S j))
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hgc : ContinuousOn g K.space)
    (hgi : InjOn g K.space) (hSV : Disjoint (⋃ i, S i) (g '' K.vertices))
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (alO : ∀ a ∈ K.faces, a.card = 2 →
      ((⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (k9 : ∀ i, ∀ a ∈ K.faces, a.card = 2 → apP e (S i) K g a)
    (Q : OpenPartialHomeomorph X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3) (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    {D : Set X} (hD : IsClosed D) (hSD : Disjoint (⋃ i, S i) D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (J M G : SimplicialComplex ℝ V3) (dQ : X ≃ₜ X) (W : Set X),
      J.faces.Finite ∧ convexHull ℝ (A '' (s : Set E)) ⊆ interior J.space ∧
      J.space ⊆ Q.target ∧ M.faces.Finite ∧ M.space ⊆ J.space ∧ G.faces.Finite ∧
      G.space = M.space ∩ convexHull ℝ (A '' (s : Set E)) ∧
      (∀ a ∈ G.faces, a.card ≤ 2) ∧
      Q.symm '' G.space = dQ '' (⋃ i, S i) ∩ (g '' convexHull ℝ (s : Set E)) ∧
      EqOn dQ id (Q.symm '' J.space)ᶜ ∧
      (∀ i j, (e i).symm.trans (dQ.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (dQ.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ x ∈ J.space, Q.symm x ∈ dQ '' (⋃ i, S i) ↔ x ∈ M.space) ∧
      IsOpen W ∧ D ⊆ W ∧
      (∀ a ∈ K.faces, a.card ≤ 3 → a ≠ s → g '' convexHull ℝ (a : Set E) ⊆ W) ∧
      EqOn dQ id W ∧ dQ '' (⋃ i, S i) ∩ W = (⋃ i, S i) ∩ W ∧
      (∀ w ∈ M.space ∩ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))),
        ∀ O : Set V3, IsOpen O → w ∈ O →
          ∃ B : OpenPartialHomeomorph V3 ((ℝ × ℝ) × ℝ),
            w ∈ B.source ∧ B.source ⊆ O ∧ B w = 0 ∧
            k7 B B.source ∧
            k7 B.symm B.target ∧
            (∀ x ∈ B.source, x ∈ M.space ↔ (B x).2 = 0) ∧
            ∀ x ∈ B.source,
              x ∈ convexHull ℝ (A '' (s : Set E)) ↔ (B x).1.1 = 0) ∧
      (∀ w (hwG : w ∈ G.vertices),
        w ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet ⟨w, hwG⟩).ncard = 2) ∧
      (∀ w : G.vertices,
        (w : V3) ∉ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet w).ncard = 1) ∧
      (G.space ∩ intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E)))).Finite ∧
      ∀ a : Finset E, a ⊆ s → a.card = 2 →
      (∃ C : G.lJ.pZ.ConnectedComponent,
        (∃ v : C, (G.lJ.pZ.neighborSet v.val).ncard = 1) ∧
        Subtype.val '' {v : G.vertices | v ∈ C.supp ∧
          (G.lJ.pZ.neighborSet v).ncard = 1} ⊆
            convexHull ℝ (A '' (a : Set E))) →
      let dXL := {C : G.lJ.pZ.ConnectedComponent //
        (∃ v : C, (G.lJ.pZ.neighborSet v.val).ncard = 1) ∧
        Subtype.val '' {v : G.vertices | v ∈ C.supp ∧
          (G.lJ.pZ.neighborSet v).ncard = 1} ⊆
            convexHull ℝ (A '' (a : Set E))}
      ∃ (F : P2 →ᴬ[ℝ] V3) (R : V3 →ᴬ[ℝ] P2)
        (n : dXL → ℕ) (labels : ∀ j, Fin (n j + 2) ≃ j.val)
        (ciN : ∀ j, Polygon P2 (n j + 3)) (i : dXL) (p : Fin 2 → V3),
        let d := i.val.toSimpleGraph.akK (fun v => (v.val : V3))
        Function.LeftInverse R F ∧ EqOn (F ∘ R) id (affineSpan ℝ (A '' (s : Set E))) ∧
        F '' convexHull ℝ (range atV) = convexHull ℝ (A '' (s : Set E)) ∧
        F '' segment ℝ (0, 0) (1, 0) = convexHull ℝ (A '' (a : Set E)) ∧
        (∀ j, (ciN j).vH ∧ Function.Injective (ciN j)) ∧
        (∀ j k, 0 ≤ (ciN j k).2) ∧
        (∀ j, (ciN j).boundary ℝ =
          R '' j.val.toSimpleGraph.akK (fun v => (v.val : V3)) ∪
          segment ℝ (R ((labels j 0).val : V3))
            (R ((labels j (Fin.last (n j + 1))).val : V3))) ∧
        closure (ciN i).inside ∩ (⋃ j, (ciN j).boundary ℝ) = (ciN i).boundary ℝ ∧
        Disjoint (ciN i).inside (⋃ j, (ciN j).boundary ℝ) ∧
        c8 P2 (closure (ciN i).inside) ((ciN i).boundary ℝ) ∧
        closure (ciN i).inside ⊆ convexHull ℝ (range atV) ∧
        c8 ℝ d {p 0, p 1} ∧
        d ∩ intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E))) = {p 0, p 1} ∧
        (∀ k, p k ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (a : Set E)))) ∧
        (R (p 0)).1 < (R (p 1)).1 ∧
        (ciN i).boundary ℝ = R '' d ∪ segment ℝ (R (p 0)) (R (p 1)) ∧
        (R '' G.space) ∩ segment ℝ (R (p 0)) (R (p 1)) = {R (p 0), R (p 1)} ∧
        ∀ O : Set V3, IsOpen O → d ⊆ O →
          ∃ f : P2 → P2,
            fF f (Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ I) ∧
            InjOn f (Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ I) ∧
            MapsTo f (Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ I)
              (R '' convexHull ℝ (A '' (s : Set E))) ∧
            f (0, 0) = R (p 0) ∧ f (0, 1) = R (p 1) ∧
            (fun t : ℝ => f (0, t)) '' I = R '' d ∧
            (∀ z ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ I,
              f z ∈ R '' (convexHull ℝ (A '' (s : Set E)) ∩ M.space) ↔ z.1 = 0) ∧
            (∀ c ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), (f (c, 0)).2 = 0 ∧ (f (c, 1)).2 = 0) ∧
            (∀ z ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ I, F (f z) ∈ O ∩ interior J.space) ∧
            (∀ z ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ioo (0 : ℝ) 1,
              f z ∈ interior (R '' convexHull ℝ (A '' (s : Set E)))) ∧
            (∀ c ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2),
              (f (c, 0)).1 ∈ Ioo (0 : ℝ) 1 ∧ (f (c, 1)).1 ∈ Ioo (0 : ℝ) 1) ∧
            ∀ δ : ℝ, 0 < δ → ∃ c : ℝ,
              |c| < 1 / 2 ∧ |c| < δ ∧ c ≠ 0 ∧
              (f (c, 0)).1 < (R (p 0)).1 ∧ (R (p 1)).1 < (f (c, 1)).1 ∧
              fF (fun t : ℝ => f (c, t)) I ∧
              InjOn (fun t : ℝ => f (c, t)) I ∧
              c8 ℝ (segment ℝ (f (c, 0)) (f (c, 1))) {f (c, 0), f (c, 1)} ∧
              c8 ℝ ((fun t : ℝ => f (c, t)) '' I) {f (c, 0), f (c, 1)} ∧
              segment ℝ (f (c, 0)) (f (c, 1)) ∩ (R '' G.space) = {R (p 0), R (p 1)} ∧
              ((fun t : ℝ => f (c, t)) '' I) ∩ {z : P2 | z.2 = 0} = {f (c, 0), f (c, 1)} ∧
              Disjoint ((fun t : ℝ => f (c, t)) '' I)
                (R '' (convexHull ℝ (A '' (s : Set E)) ∩ M.space)) ∧
              ∃ axis : ↥(segment ℝ (f (c, 0)) (f (c, 1))) ≃ₜ
                ↥((fun t : ℝ => f (c, t)) '' I), axis.f8 ∧
                ∀ x : ↥(segment ℝ (f (c, 0)) (f (c, 1))),
                  (x : P2) ∈ ({f (c, 0), f (c, 1)} : Set P2) → (axis x : P2) = x := by
  classical
  obtain ⟨J, bFI, P₀, H, M, G, dQ, W, hbase, eSb⟩ :=
    aat0 S sS hdisjoint he K hK g hgc
      hgi hSV hs hs3 alO k9
      Q hQ A hmap hA hD hSD hε
  obtain ⟨hJ, bze, mFF, hJQ, mFG, cws, hP₀, afxW, hM, dgl, hMJ,
    f6n, hMpos, hG, fsW, dtg, aar, afxX, b7n, b28, bYB,
    ciI, hW, hDW, c4E, fio, hagree, bQO, iLN, hinterior, bbo,
    ayC, hfinite, cGG, cHN, qOZ, afxY, aqt⟩ := hbase
  have cLK (a : Finset E) (ha : a ∈ K.faces) (ha2 : a.card ≤ 2) :
      g '' convexHull ℝ (a : Set E) ⊆ W :=
    c4E a ha (by omega) (by intro h; subst a; omega)
  refine ⟨J, M, G, dQ, W, hJ, mFF, hJQ, hM, hMJ, hG, fsW, dtg,
    aar, b7n, b28, bYB, ciI, hW, hDW, c4E, fio, hagree,
    bbo, hinterior, ayC, hfinite, ?_⟩
  intro a has ha2 aqe
  let dXL := {C : G.lJ.pZ.ConnectedComponent //
    (∃ v : C, (G.lJ.pZ.neighborSet v.val).ncard = 1) ∧
    Subtype.val '' {v : G.vertices | v ∈ C.supp ∧
      (G.lJ.pZ.neighborSet v).ncard = 1} ⊆
        convexHull ℝ (A '' (a : Set E))}
  change ∃ (F : P2 →ᴬ[ℝ] V3) (R : V3 →ᴬ[ℝ] P2)
    (n : dXL → ℕ) (labels : ∀ j, Fin (n j + 2) ≃ j.val)
    (ciN : ∀ j, Polygon P2 (n j + 3)) (i : dXL) (p : Fin 2 → V3), _
  have hGT : G.space ⊆ convexHull ℝ (A '' (s : Set E)) :=
    fun x hx => (fsW.subset hx).2
  have hin (v : G.vertices) :
      (v : V3) ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 2 := hinterior v v.property
  obtain ⟨F, R, n, labels, ciN, hRF, hFR, n8, f6o,
      aat1, aDQ, qO0, mFH, afxZ, qO1, afx0,
      ahJ, dWn, gRn, kc9, edp, afx1, lU,
      i, qO2, afx2, hinner, mFI⟩ :=
    aat2 K g hgi hs hs3 has ha2 Q A hmap hA G hG
      dtg hGT hfinite hin ayC aqe
  let x : V3 := ((labels i 0).val : V3)
  let y : V3 := ((labels i (Fin.last (n i + 1))).val : V3)
  let d := i.val.toSimpleGraph.akK (fun v => (v.val : V3))
  have hdG : d ⊆ G.space := by
    intro z hz
    rw [qOZ]
    exact mem_iUnion.mpr ⟨i.val, hz⟩
  have hxyR : R x ≠ R y := by
    intro heq
    have hh := aat1 i heq
    have := congrArg Fin.val hh
    simp only [Fin.val_zero, Fin.val_last] at this
    omega
  have hx0 : (R x).2 = 0 := ((mFH i).symm.subset (by simp [x])).2
  have hy0 : (R y).2 = 0 := ((mFH i).symm.subset (by simp [y])).2
  obtain ⟨p, hpair, hpne, fT1⟩ := aatX R hxyR hx0 hy0
  have hdp : c8 ℝ d {p 0, p 1} := by
    rw [hpair]
    exact ahJ i
  have aat4 (k : Fin 2) : p k ∈ ({x, y} : Set V3) := by
    apply hpair.subset
    fin_cases k <;> simp
  have hpa (k : Fin 2) : p k ∈ convexHull ℝ (A '' (a : Set E)) := by
    apply i.property.2
    rw [dWn i]
    exact aat4 k
  have hpG (k : Fin 2) : p k ∈ G.space :=
    hdG (hdp.1 (by fin_cases k <;> simp))
  have haK : a ∈ K.faces := K.down_closed hs has (Finset.card_pos.mp (by omega))
  have cwt (k : Fin 2) : p k ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (a : Set E))) :=
    aatU K g hgi hSV hs has ha2 Q A hmap hA
      G dQ (cLK a haK ha2.le) hagree aar (hpG k) (hpa k)
  have hind := gRh K g hgi hs Q A hmap hA
  have htne : (s.image A).Nonempty := Finset.image_nonempty.mpr (Finset.card_pos.mp (by omega))
  have cW : d ∩ intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E))) = {p 0, p 1} := by
    rw [hpair]
    have hh := G.iNi dtg (s.image A) htne
      (by
        change AffineIndependent ℝ ((↑) : ↥((s.image A : Finset V3) : Set V3) → V3)
        rw [Finset.coe_image]
        exact hind)
      (by simpa only [Finset.coe_image] using hGT)
      (by simpa only [Finset.coe_image] using hfinite)
      (by simpa only [Finset.coe_image] using hin)
      (by simpa only [Finset.coe_image] using ayC) i.val
    simpa only [Finset.coe_image, dWn i] using hh
  have kda (j : dXL) : (ciN j).boundary ℝ =
      R '' j.val.toSimpleGraph.akK (fun v => (v.val : V3)) ∪
        segment ℝ (R ((labels j 0).val : V3)) (R ((labels j (Fin.last (n j + 1))).val : V3)) := by
    rw [qO1 j]
    exact edp j
  have acW : segment ℝ (R (p 0)) (R (p 1)) = segment ℝ (R x) (R y) := by
    rw [← convexHull_pair, ← convexHull_pair]
    congr 1
    simpa only [image_pair] using congrArg (image R) hpair
  have am5 : (ciN i).boundary ℝ = R '' d ∪ segment ℝ (R (p 0)) (R (p 1)) := by
    rw [acW]
    exact kda i
  have e0K : EqOn (F ∘ R) id (convexHull ℝ (A '' (s : Set E))) :=
    hFR.mono (convexHull_subset_affineSpan _)
  have j4 (z : V3) (hz : z ∈ convexHull ℝ (A '' (s : Set E))) : 0 ≤ (R z).2 := by
    obtain ⟨w, hw, rfl⟩ := n8.symm.subset hz
    rw [hRF]
    have hsub : convexHull ℝ (range atV) ⊆ (univ : Set ℝ) ×ˢ Ici (0 : ℝ) := by
      apply convexHull_min ?_ ((convex_univ : Convex ℝ (univ : Set ℝ)).prod (convex_Ici 0))
      rintro _ ⟨j, rfl⟩
      fin_cases j <;> norm_num [atV]
    exact (hsub hw).2
  have mFJ (z : V3) (hz : z ∈ convexHull ℝ (A '' (a : Set E))) : (R z).2 = 0 := by
    obtain ⟨w, hw, rfl⟩ := f6o.symm.subset hz
    rw [hRF]
    exact Polygon.coQ (show (0, 0) ∈ {z : P2 | z.2 = 0} from rfl)
      (show (1, 0) ∈ {z : P2 | z.2 = 0} from rfl) hw
  have aat5 (z : V3) (hz : z ∈ convexHull ℝ (A '' (s : Set E))) :
      (R z).2 = 0 ↔ z ∈ convexHull ℝ (A '' (a : Set E)) := by
    refine ⟨?_, mFJ z⟩
    intro hzero
    obtain ⟨w, hw, rfl⟩ := n8.symm.subset hz
    rw [hRF] at hzero
    exact f6o.subset ⟨w, qOX hw hzero, rfl⟩
  have aat6 : convexHull ℝ (A '' (a : Set E)) ⊆
      intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E))) := by
    intro z hz
    have qO3 := convexHull_mono (image_mono has) hz
    apply (fsX F R hRF n8 qO3).mp
    obtain ⟨w, hw, heq⟩ := n8.symm.subset qO3
    have hRw : R z = w := by rw [← heq, hRF]
    rw [hRw]
    exact aatS hw (hRw ▸ mFJ z hz)
  have aat7 := (aao2 R hGT aat5 aat6 hfinite).2
  have hRiG : InjOn R G.space := by
    intro x hx y hy heq
    exact (e0K (hGT hx)).symm.trans ((congrArg F heq).trans (e0K (hGT hy)))
  let e0L : dXL → P2 := fun j => if j = i then R (p 0) else R ((labels j 0).val : V3)
  let e0M : dXL → P2 := fun j => if j = i then R (p 1) else R ((labels j (Fin.last (n j + 1))).val : V3)
  have mFK (j : dXL) : ({e0L j, e0M j} : Set P2) =
      {R ((labels j 0).val : V3), R ((labels j (Fin.last (n j + 1))).val : V3)} := by
    by_cases hj : j = i
    · subst j
      simpa only [e0L, e0M, if_pos rfl, image_pair] using congrArg (image R) hpair
    · simp only [e0L, e0M, if_neg hj]
  have aat9 (j : dXL) : segment ℝ (e0L j) (e0M j) =
      segment ℝ (R ((labels j 0).val : V3)) (R ((labels j (Fin.last (n j + 1))).val : V3)) := by
    rw [← convexHull_pair, ← convexHull_pair, mFK j]
  have aaua (j : dXL) : c8 ℝ
      (R '' j.val.toSimpleGraph.akK (fun v => (v.val : V3))) {e0L j, e0M j} := by
    rw [mFK j]
    have hCG : j.val.toSimpleGraph.akK (fun v => (v.val : V3)) ⊆ G.space := by
      intro z hz
      rw [qOZ]
      exact mem_iUnion.mpr ⟨j.val, hz⟩
    simpa only [image_pair] using (ahJ j).affine_image R (hRiG.mono hCG)
  have fm3 (j : dXL) : (R '' j.val.toSimpleGraph.akK (fun v => (v.val : V3))) ∩
      {z : P2 | z.2 = 0} = {e0L j, e0M j} := by
    rw [mFK j, qO1 j]
    exact mFH j
  have axW : (R '' G.space) ∩ segment ℝ (R (p 0)) (R (p 1)) = {R (p 0), R (p 1)} := by
    have hh := aaub G hG dtg (s.image A) htne
      (by
        change AffineIndependent ℝ ((↑) : ↥((s.image A : Finset V3) : Set V3) → V3)
        rw [Finset.coe_image]
        exact hind)
      (by simpa only [Finset.coe_image] using hGT)
      (by simpa only [Finset.coe_image] using hfinite)
      (by simpa only [Finset.coe_image] using hin)
      (by simpa only [Finset.coe_image] using ayC)
      F R hRF (by simpa only [Finset.coe_image] using n8)
      (convexHull ℝ (A '' (a : Set E))) f6o n ciN e0L e0M
      (fun j => (gRn j).1) (fun j => (gRn j).2) kc9
      (fun j => by rw [aat9 j]; exact kda j) aaua fm3 lU i
      (by simpa only [e0L, e0M, if_pos rfl] using fT1) mFI
    simpa only [e0L, e0M, if_pos rfl] using hh
  refine ⟨F, R, n, labels, ciN, i, p, hRF, hFR, n8, f6o, gRn, kc9,
    kda, hinner, mFI, qO2, lU i, hdp, cW, cwt, fT1, am5, axW, ?_⟩
  intro O hO hdO
  obtain ⟨aP7, B, V, T, b, iG, ccV, afx3, egm, afx4,
      hB, avM, hBT, hBM, hV, hT, hcover, hb, hb0, hb1, ajU, mJ,
      egn, e0N, afW, aauc, aaud, bb2⟩ :=
    eSb a has ha2 i.val p hpne hdp cW cwt O hO hdO
  obtain ⟨f, hf, hfi, bX9, aeh, hfS, eMh, hfin, fsY⟩ :=
    aaue iG ajU egn e0N R F e0K
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  have hc0 : (0 : ℝ) ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by norm_num
  have f6p (t : I) : f (0, t) = R (b t : V3) :=
    (aeh ⟨0, hc0⟩ t).trans (congrArg R (mJ t))
  have hfu : f (0, 0) = R (p 0) := (f6p ⟨0, le_rfl, zero_le_one⟩).trans (congrArg R hb0)
  have hfv : f (0, 1) = R (p 1) := (f6p ⟨1, zero_le_one, le_rfl⟩).trans (congrArg R hb1)
  have agO : (fun t : ℝ => f (0, t)) '' I = R '' d := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨b ⟨t, ht⟩, (b ⟨t, ht⟩).property, (f6p ⟨t, ht⟩).symm⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨b.symm ⟨z, hz⟩, (b.symm ⟨z, hz⟩).property, ?_⟩
      exact (f6p _).trans (congrArg (fun y : d => R (y : V3)) (b.apply_symm_apply ⟨z, hz⟩))
  have f6q (c : ℝ) (hc : c ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
      (f (c, 0)).2 = 0 ∧ (f (c, 1)).2 = 0 := by
    have hh (t : I) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) : (f (c, t)).2 = 0 := by
      rw [aeh ⟨c, hc⟩ t]
      have hd : (0, c) ∈ dO.oN :=
        (dO.bQK (0, c)).mpr
          (by simpa using (abs_le.mpr hc).trans (show (1 / 2 : ℝ) ≤ 1 by norm_num))
      exact aaud R mFJ ⟨((0, c), t), hd, t.property⟩
        ((dO.bBn (0, c) hd 0).mpr (by simp)) ht
    exact ⟨hh ⟨0, le_rfl, zero_le_one⟩ (Or.inl rfl),
      hh ⟨1, zero_le_one, le_rfl⟩ (Or.inr rfl)⟩
  have a5u (z : P2) (hz : z ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ I) :
      F (f z) ∈ O ∩ interior J.space := by
    have hd : (0, z.1) ∈ dO.oN :=
      (dO.bQK (0, z.1)).mpr
        (by simpa using (abs_le.mpr hz.1).trans (show (1 / 2 : ℝ) ≤ 1 by norm_num))
    let zt : ↥(dO.oN ×ˢ I) := ⟨((0, z.1), z.2), hd, hz.2⟩
    have b0b : f z = R (iG zt : V3) := aeh ⟨z.1, hz.1⟩ ⟨z.2, hz.2⟩
    have aer : (iG zt : V3) ∈ convexHull ℝ (A '' (s : Set E)) :=
      (egn zt).mp ((dO.bBn (0, z.1) hd 0).mpr (by simp))
    have e0G : F (R (iG zt : V3)) = (iG zt : V3) := e0K aer
    rw [b0b, e0G]
    exact (hT (iG zt).property).2
  have bo8 (t : I) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1)
      (c : ℝ) (hc : c ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
      f (c, t) ∈ Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) := by
    have hd : (0, c) ∈ dO.oN :=
      (dO.bQK (0, c)).mpr
        (by simpa using (abs_le.mpr hc).trans (show (1 / 2 : ℝ) ≤ 1 by norm_num))
    let zt : ↥(dO.oN ×ˢ I) := ⟨((0, c), t), hd, t.property⟩
    have hbT := aauc zt ((dO.bBn (0, c) hd 0).mpr (by simp)) ht
    obtain ⟨w, hw, heq⟩ := f6o.symm.subset hbT
    have b0b : f (c, t) = R (iG zt : V3) := aeh ⟨c, hc⟩ t
    rw [b0b, ← heq, hRF]
    rw [← Polygon.ef3 (show ((0 : ℝ), (0 : ℝ)).2 = 0 from rfl)
      (show ((1 : ℝ), (0 : ℝ)).2 = 0 from rfl) zero_le_one]
    exact hw
  have kdb (c : ℝ) (hc : c ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
      (f (c, 0)).1 ∈ Ioo (0 : ℝ) 1 ∧ (f (c, 1)).1 ∈ Ioo (0 : ℝ) 1 := by
    exact ⟨qOY (by norm_num) f hf hfi
      (show (0 : ℝ) ∈ I by simp) (bo8 ⟨0, le_rfl, zero_le_one⟩ (Or.inl rfl)) hc,
      qOY (by norm_num) f hf hfi
      (show (1 : ℝ) ∈ I by simp) (bo8 ⟨1, zero_le_one, le_rfl⟩ (Or.inr rfl)) hc⟩
  refine ⟨f, hf, hfi, bX9, hfu, hfv, agO, hfS, f6q, a5u, hfin, kdb, ?_⟩
  intro δ hδ
  have l2x (z : P2) (hz : z ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ I) : 0 ≤ (f z).2 := by
    obtain ⟨w, hw, heq⟩ := bX9 hz
    rw [← heq]
    exact j4 w hw
  have mFL : (ciN i).boundary ℝ = ((fun t : ℝ => f (0, t)) '' I) ∪
      segment ℝ (f (0, 0)) (f (0, 1)) := by rwa [agO, hfu, hfv]
  have hfo : (f (0, 0)).1 < (f (0, 1)).1 := by rwa [hfu, hfv]
  have hGM : R '' (convexHull ℝ (A '' (s : Set E)) ∩ M.space) = R '' G.space := by
    rw [fsW, inter_comm]
  have aauf : ((R '' (convexHull ℝ (A '' (s : Set E)) ∩ M.space)) ∩
      {z : P2 | z.2 = 0}).Finite := by rw [hGM]; exact aat7
  have iNs : segment ℝ (f (0, 0)) (f (0, 1)) ∩
      (R '' (convexHull ℝ (A '' (s : Set E)) ∩ M.space)) = {f (0, 0), f (0, 1)} := by
    rw [hGM, hfu, hfv, inter_comm]
    exact axW
  obtain ⟨c, hc, hcδ, hcne, hleft, hright, hwball, hball, kS, mFM,
      hdis, axis, mFN, qO4⟩ :=
    aaon (show (0 : ℝ) < 1 / 2 by norm_num)
      f hf hfi l2x f6q hfS aauf iNs (ciN i) (gRn i).1 (gRn i).2
      (kc9 i) mFL hfo hδ
  simp only [hfu, hfv, hGM] at hleft hright kS
  obtain ⟨qO5, qO6, _⟩ := fsY c (Ioo_subset_Icc_self hc)
  exact ⟨c, abs_lt.mpr hc, hcδ, hcne, hleft, hright, qO5, qO6,
    hwball, hball, kS, mFM, hdis, axis, mFN, qO4⟩
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem aaRO
    {X γ ρ η : Type*} [TopologicalSpace X] [Finite γ] [Finite ρ] [Finite η]
    {S B F D : Set X} (P : γ → Set X) (rim : ρ → Set X)
    (old : ρ → γ) (R cap : η → Set X)
    (hP : ∀ c, IsClosed (P c))
    (aLv : Pairwise fun c d => Disjoint (P c) (P d))
    (a38 : S ∩ B ⊆ ⋃ c, P c) (hPS : ∀ c, P c ⊆ S)
    (c : γ) (hcap : ∀ k, IsClosed (cap k)) (kS : ∀ k, cap k ∩ S ⊆ P c)
    (lW : ∀ i, IsConnected (rim i))
    (dtP : ∀ i, rim i ⊆ (S ∩ B) ∩ F)
    (qW4 : ∀ i, rim i ⊆ P (old i))
    (cwK : Pairwise fun i j => Disjoint (rim i) (rim j))
    (hR : ∀ k, IsClosed (R k ∩ F)) (hRS : ∀ k, R k ⊆ S)
    (fug : S ∩ F ⊆ ⋃ k, R k ∩ F)
    (eWR : Pairwise fun k l => Disjoint (R k ∩ F) (R l ∩ F))
    {a b : ρ} (hab : a ≠ b) (aap : old a = old b)
    (repair : η) (aaRY : rim a ⊆ R repair)
    (cvy : ∀ x ∈ rim a,
      connectedComponentIn ((R repair ∪ cap repair) ∩ B) x = D)
    (bbm : D ∩ F = rim a) :
    ∃ (side : ρ → η) (point : ρ → X),
      (∀ i, point i ∈ rim i ∧ rim i ⊆ R (side i)) ∧
      side a = repair ∧
      ∀ selected : Set η,
        let retained := {i | side i ∈ selected}
        let label := fun i => (side i,
          connectedComponentIn ((R (side i) ∪ cap (side i)) ∩ B) (point i))
        retained.ncard - (label '' retained).ncard <
          Nat.card ρ - (Set.range old).ncard := by
  classical
  letI := Fintype.ofFinite ρ
  have kH (i : ρ) : ∃ k, rim i ⊆ R k ∩ F := by
    have hcover : rim i ⊆ ⋃ k, R k ∩ F := fun x hx =>
      fug ⟨(dtP i hx).1.1,(dtP i hx).2⟩
    obtain ⟨k,hk,_⟩ := (lW i).cDW (fun k => R k ∩ F)
      (fun k => hR k) eWR hcover
    exact ⟨k,hk⟩
  choose side kH using kH
  choose point hpoint using fun i => (lW i).nonempty
  have iPJ (i : ρ) : rim i ⊆ R (side i) := fun x hx => (kH i hx).1
  have qW5 : side a = repair := by
    by_contra hne
    exact disjoint_left.mp (eWR hne) (kH a (hpoint a))
      ⟨aaRY (hpoint a),(dtP a (hpoint a)).2⟩
  refine ⟨side,point,fun i => ⟨hpoint i,iPJ i⟩,qW5,?_⟩
  intro selected
  let retained := Finset.univ.filter (fun i => side i ∈ selected)
  let C := fun i => connectedComponentIn ((R (side i) ∪ cap (side i)) ∩ B) (point i)
  let label := fun i => (side i,C i)
  have mDE (i : ρ) : point i ∈ (R (side i) ∪ cap (side i)) ∩ B :=
    ⟨Or.inl (iPJ i (hpoint i)),(dtP i (hpoint i)).1.2⟩
  have mMf (i : ρ) : rim i ⊆ C i :=
    (lW i).isPreconnected.subset_connectedComponentIn (hpoint i)
      (fun x hx => ⟨Or.inl (iPJ i hx),(dtP i hx).1.2⟩)
  have iPM (i : ρ) : C i ∩ S ⊆ P (old i) := by
    have bgj : IsConnected (C i) := isConnected_connectedComponentIn_iff.mpr (mDE i)
    have aBf : C i ⊆ (S ∪ cap (side i)) ∩ B := by
      intro x hx
      obtain ⟨hxR | aLX,hxB⟩ := connectedComponentIn_subset _ _ hx
      · exact ⟨Or.inl (hRS (side i) hxR),hxB⟩
      · exact ⟨Or.inr aLX,hxB⟩
    obtain ⟨d,_,hd⟩ := qWU P hP aLv a38 hPS
      c (hcap (side i)) (kS (side i)) bgj aBf
    have heq : d = old i := by
      by_contra hne
      exact disjoint_left.mp (aLv hne)
        (hd ⟨mMf i (hpoint i),(dtP i (hpoint i)).1.1⟩)
        (qW4 i (hpoint i))
    simpa only [heq] using hd
  have dpR : ∀ i ∈ retained, ∀ j ∈ retained, label i = label j → old i = old j := by
    intro i hi j hj heq
    have hCC : C i = C j := congrArg Prod.snd heq
    by_contra hne
    exact disjoint_left.mp (aLv hne) (qW4 i (hpoint i))
      (iPM j ⟨hCC ▸ mMf i (hpoint i),(dtP i (hpoint i)).1.1⟩)
  have hCa : C a = D := by
    dsimp only [C]
    rw [qW5]
    exact cvy (point a) (hpoint a)
  have aZ6 : a ∈ retained → ∀ i ∈ retained, label i = label a → i = a := by
    intro ha i hi heq
    have hCC : C i = C a := congrArg Prod.snd heq
    have hxD : point i ∈ D := (hCC.trans hCa) ▸ mMf i (hpoint i)
    have hxa : point i ∈ rim a := bbm ▸ ⟨hxD,(dtP i (hpoint i)).2⟩
    by_contra hne
    exact disjoint_left.mp (cwK hne) (hpoint i) hxa
  have hlt := aaRZ Finset.univ retained
    (Finset.filter_subset _ _) old label dpR (Finset.mem_univ a) (Finset.mem_univ b)
    hab aap aZ6
  have hret : (retained : Set ρ) = {i | side i ∈ selected} := by
    ext i
    simp [retained]
  have hcard (U : Finset (η × Set X)) : U.card = (U : Set (η × Set X)).ncard := by simp
  have hrange : ((Finset.univ.image old : Finset γ) : Set γ) = Set.range old := by simp
  rw [←Set.ncard_coe_finset retained, hcard, Finset.coe_image, hret,
    ←Set.ncard_coe_finset (Finset.univ.image old), hrange, Finset.card_univ] at hlt
  simpa only [Nat.card_eq_fintype_card] using hlt
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem aaRn
    {E X γ : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X] [T2Space X] [Finite γ]
    {T F : Set E} {S : Set X} (C : γ → SimplicialComplex ℝ E) (g : E → X)
    (hC : ∀ c, (C c).faces.Finite ∧ IsConnected (C c).space ∧ (C c).space ⊆ T)
    (hdis : Pairwise fun c d => Disjoint (C c).space (C d).space)
    (hcover : (⋃ c, (C c).space) = T ∩ g ⁻¹' S)
    (hg : Qg g T) (hgi : InjOn g T) (hFT : F ⊆ T)
    (hF : IsClosed (g '' F)) (hne : b3m S (g '' T) (g '' F) ≠ 0) :
    ∃ c, ¬ c8 (ℝ × ℝ) (C c).space ((C c).space ∩ F) ∧
      ((C c).space ∩ F).Nonempty := by
  classical
  by_contra hbad
  have hall (c) (hc : ((C c).space ∩ F).Nonempty) :
      c8 (ℝ × ℝ) (C c).space ((C c).space ∩ F) := by
    by_contra hn
    exact hbad ⟨c,hn,hc⟩
  let P := fun c => g '' (C c).space
  have a98 (c) : IsClosed (P c) :=
    (((C c).adC (hC c).1).image_of_continuousOn
      (hg.mono (hC c).2.2)).isClosed
  have bUU (c) : IsConnected (P c) := (hC c).2.1.image g (hg.mono (hC c).2.2)
  have aLv : Pairwise fun c d => Disjoint (P c) (P d) := by
    intro c d hcd
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
    exact disjoint_left.mp (hdis hcd) hx (hgi ((hC d).2.2 hy) ((hC c).2.2 hx) hyx ▸ hy)
  have a38 : (⋃ c, P c) = S ∩ g '' T := by
    dsimp only [P]
    rw [←image_iUnion,hcover,image_inter_preimage,inter_comm]
  have cW (c) : IsPreconnected (P c ∩ g '' F) := by
    rw [show P c = g '' (C c).space from rfl,←hgi.image_inter (hC c).2.2 hFT]
    by_cases hc : ((C c).space ∩ F).Nonempty
    · exact (aeQ.mMh (hall c hc)).isPreconnected.image
        g (hg.mono (inter_subset_left.trans (hC c).2.2))
    · simp only [not_nonempty_iff_eq_empty] at hc
      rw [hc,image_empty]
      exact isPreconnected_empty
  exact hne (aaRN P a98 bUU
    aLv a38 hF (image_mono hFT) cW)
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem aaRV
    {X η : Type*} [Qb X] [Finite η]
    (S : η → Set X) (hclosed : ∀ k, IsClosed (S k))
    (hdis : Pairwise fun k l => Disjoint (S k) (S l))
    (selected : Set η) {B : Set X} {k : η} (hk : k ∈ selected)
    {x : X} (hx : x ∈ S k ∩ B) :
    connectedComponentIn ((⋃ k ∈ selected, S k) ∩ B) x =
      connectedComponentIn (S k ∩ B) x := by
  let U := (⋃ k ∈ selected, S k) ∩ B
  have bb2 : S k ∩ B ⊆ U := fun y hy =>
    ⟨mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hk,hy.1⟩⟩,hy.2⟩
  have hxU := bb2 hx
  have hconn := isConnected_connectedComponentIn_iff.mpr hxU
  have hsub : connectedComponentIn U x ⊆ ⋃ k, S k := by
    intro y hy
    obtain ⟨k,hk⟩ := mem_iUnion.mp (connectedComponentIn_subset U x hy).1
    obtain ⟨_,hy⟩ := mem_iUnion.mp hk
    exact mem_iUnion.mpr ⟨k,hy⟩
  obtain ⟨l,hl,_⟩ := hconn.cDW S hclosed hdis hsub
  have hlk : l = k := by
    by_contra hne
    exact disjoint_left.mp (hdis hne) (hl (mem_connectedComponentIn hxU)) hx.1
  subst l
  apply Subset.antisymm
  · exact hconn.isPreconnected.subset_connectedComponentIn (mem_connectedComponentIn hxU)
      (fun y hy => ⟨hl hy,(connectedComponentIn_subset U x hy).2⟩)
  · exact connectedComponentIn_mono x bb2
theorem aaRW
    {X ρ η : Type*} [Qb X] [Finite ρ] [Finite η]
    (S : η → Set X) (aNE : ∀ k, IsClosed (S k))
    (aP4 : Pairwise fun k l => Disjoint (S k) (S l))
    {B F : Set X} (hFB : F ⊆ B)
    (rim : ρ → Set X) (side : ρ → η) (point : ρ → X)
    (dtO : ∀ i, IsClosed (rim i)) (cwJ : ∀ i, IsConnected (rim i))
    (cwK : Pairwise fun i j => Disjoint (rim i) (rim j))
    (cVC : ∀ i, rim i ⊆ S (side i) ∩ F)
    (bG3 : (⋃ i, rim i) = (⋃ k, S k) ∩ F)
    (hpoint : ∀ i, point i ∈ rim i) (selected : Set η) :
    (connectedComponentIn ((⋃ k ∈ selected, S k) ∩ F) ''
      ((⋃ k ∈ selected, S k) ∩ F)).ncard = {i | side i ∈ selected}.ncard ∧
      (connectedComponentIn ((⋃ k ∈ selected, S k) ∩ B) ''
        ((⋃ k ∈ selected, S k) ∩ F)).ncard =
        ((fun i => (side i,connectedComponentIn (S (side i) ∩ B) (point i))) ''
          {i | side i ∈ selected}).ncard := by
  classical
  let U := ⋃ k ∈ selected, S k
  let retained : Set ρ := {i | side i ∈ selected}
  let C := fun i => connectedComponentIn (S (side i) ∩ B) (point i)
  let label := fun i => (side i,C i)
  have f7L (i : ρ) : rim i ⊆ S (side i) ∩ B := fun x hx =>
    ⟨(cVC i hx).1,hFB (cVC i hx).2⟩
  have qW1 (i : ρ) : point i ∈ S (side i) ∩ B := f7L i (hpoint i)
  have aas {i : ρ} {x : X} (hx : x ∈ rim i) (hxU : x ∈ U) : i ∈ retained := by
    obtain ⟨k,hk⟩ := mem_iUnion.mp hxU
    obtain ⟨hk,hy⟩ := mem_iUnion.mp hk
    have heq : side i = k := by
      by_contra hn
      exact disjoint_left.mp (aP4 hn) (cVC i hx).1 hy
    change side i ∈ selected
    rwa [heq]
  have mMe (i : ρ) (hi : i ∈ retained) : rim i ⊆ U ∩ F := by
    intro x hx
    exact ⟨mem_iUnion.mpr ⟨side i,mem_iUnion.mpr ⟨hi,(cVC i hx).1⟩⟩,
      (cVC i hx).2⟩
  have e1P : (⋃ i : retained, rim i) = U ∩ F := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mMe i i.property hi
    · intro x hx
      have df3 : x ∈ ⋃ k, S k := by
        obtain ⟨k,hk⟩ := mem_iUnion.mp hx.1
        obtain ⟨_,hk⟩ := mem_iUnion.mp hk
        exact mem_iUnion.mpr ⟨k,hk⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp (bG3.symm.subset ⟨df3,hx.2⟩)
      exact mem_iUnion.mpr ⟨⟨i,aas hi hx.1⟩,hi⟩
  have qW2 (i : retained) {x : X} (hx : x ∈ rim i) :
      connectedComponentIn (U ∩ F) x = rim i :=
    kf5 (fun i : retained => rim i)
      (fun i => dtO i) (fun i => cwJ i)
      (fun i j h => cwK (fun heq => h (Subtype.ext heq))) e1P i hx
  have fq : connectedComponentIn (U ∩ F) '' (U ∩ F) = rim '' retained := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp (e1P.symm.subset hx)
      exact ⟨i,i.property,(qW2 i hi).symm⟩
    · rintro _ ⟨i,hi,rfl⟩
      exact ⟨point i,mMe i hi (hpoint i),qW2 ⟨i,hi⟩ (hpoint i)⟩
  have mMc : Function.Injective rim := by
    intro i j heq
    by_contra hn
    exact disjoint_left.mp (cwK hn) (hpoint i) (heq ▸ hpoint i)
  have xO (i : ρ) (hi : i ∈ retained) {x : X} (hx : x ∈ rim i) :
      connectedComponentIn (U ∩ B) x = C i := by
    rw [aaRV S aNE aP4 selected hi (f7L i hx)]
    exact (connectedComponentIn_eq ((cwJ i).isPreconnected.subset_connectedComponentIn
      (hpoint i) (f7L i) hx)).symm
  have fL6 : connectedComponentIn (U ∩ B) '' (U ∩ F) = C '' retained := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp (e1P.symm.subset hx)
      exact ⟨i,i.property,(xO i i.property hi).symm⟩
    · rintro _ ⟨i,hi,rfl⟩
      exact ⟨point i,mMe i hi (hpoint i),xO i hi (hpoint i)⟩
  have iCb : InjOn (Prod.snd : η × Set X → Set X) (label '' retained) := by
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ heq
    have hc : C i = C j := heq
    have hs : side i = side j := by
      by_contra hn
      have hxj : point i ∈ C j := hc ▸ mem_connectedComponentIn (qW1 i)
      exact disjoint_left.mp (aP4 hn) (qW1 i).1
        (connectedComponentIn_subset _ _ hxj).1
    exact Prod.ext hs hc
  have aaRX : (C '' retained).ncard = (label '' retained).ncard := by
    have h := iCb.ncard_image
    rw [←image_comp] at h
    exact h
  change (connectedComponentIn (U ∩ F) '' (U ∩ F)).ncard = retained.ncard ∧
    (connectedComponentIn (U ∩ B) '' (U ∩ F)).ncard = (label '' retained).ncard
  constructor
  · rw [fq,ncard_image_of_injective _ mMc]
  · rw [fL6,aaRX]
theorem qW3
    {X ρ η : Type*} [Qb X] [Finite ρ] [Finite η]
    (S : η → Set X) (aNE : ∀ k, IsClosed (S k))
    (aP4 : Pairwise fun k l => Disjoint (S k) (S l))
    {B F : Set X} (hFB : F ⊆ B)
    (rim : ρ → Set X) (side : ρ → η) (point : ρ → X)
    (dtO : ∀ i, IsClosed (rim i)) (cwJ : ∀ i, IsConnected (rim i))
    (cwK : Pairwise fun i j => Disjoint (rim i) (rim j))
    (cVC : ∀ i, rim i ⊆ S (side i) ∩ F)
    (bG3 : (⋃ i, rim i) = (⋃ k, S k) ∩ F)
    (hpoint : ∀ i, point i ∈ rim i) (selected : Set η) :
    b3m (⋃ k ∈ selected, S k) B F =
      {i | side i ∈ selected}.ncard -
        ((fun i => (side i,connectedComponentIn (S (side i) ∩ B) (point i))) ''
          {i | side i ∈ selected}).ncard := by
  obtain ⟨fq,fL6⟩ := aaRW
    S aNE aP4 hFB rim side point dtO cwJ cwK cVC bG3 hpoint selected
  exact congrArg₂ (fun a b : ℕ => a - b) fq fL6
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "Q0" => afz.trans ahg
theorem aa8.rtk {ι κ : Type*}
    {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    (w : C(X0, ℝ))
    (hw : ∀ i, k7 (w ∘ (e i).symm) (e i).target)
    {U : Set X0} (hzero : ∀ x, x ∉ U → w x = 0) :
    ∃ (psi : C(H0, H0)) (G : C(unitInterval × X0, X0)),
      (∀ x, G (0, x) = q5 phi x) ∧
      (∀ x, G (1, x) = q5 psi x) ∧
      (∀ (t : unitInterval) (x : X0), x ∉ U →
        G (t, x) = q5 phi x) ∧
      (∀ (t : unitInterval) (x : X0),
        (Q0 (G (t, x))).2 = rG phi x) ∧
      (∀ (t : unitInterval) (x : X0),
        (Q0 (G (t, x))).1.1 = (Q0 (q5 phi x)).1.1) ∧
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      rG psi = rG phi ∧
      ∀ x, wM psi x =
        wM phi x + (w x : C0) := by
  classical
  let v : C(X0, V3) := ⟨fun x j => if j = 1 then w x else 0,
    continuous_pi (fun j => by split_ifs <;> fun_prop)⟩
  have hv (i : ι) : k7 (v ∘ (e i).symm) (e i).target := by
    apply k7.pi (e i).open_target
    intro j
    by_cases hj : j = 1
    · simpa only [Function.comp_def, v, ContinuousMap.coe_mk, hj, if_true] using hw i
    · exact (adV (ContinuousAffineMap.const ℝ V3 (0 : ℝ))
          (e i).open_target).congr (fun _ _ => by simp [v, hj])
  obtain ⟨G, hG, hstart, nT, hnormal, azZ, hPL, hF, hF0, zW⟩ :=
    jw.rpL hd F v hv
      (fun _ => by simp [v]) (fun x hx => by ext j; simp [v, hzero x hx])
  let g : C(X0, X0) := ⟨fun x => G (1, x),
    G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨bda g, G, hstart, ?_, nT, hnormal, ?_,
    hPL, hF, hF0, zW, ?_⟩
  · intro x
    rw [bRj]
    rfl
  · intro t x
    rw [hG, c5Y]
    simp [v]
  · intro x
    rw [bnI, bRj]
    change (Q0 (G (1, x))).1.2 = _
    rw [azZ]
    rw [bnI]
    rfl
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "Q0" => afz.trans ahg
theorem aa8.rsj
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    (W : C(X0, V3))
    (hW : ∀ i, k7 (W ∘ (e i).symm) (e i).target)
    (gdq : ∀ x, W x 1 = 0)
    {B : Set X0} (aRb : ∀ x ∈ B, W x = 0) :
    ∃ psi : C(H0, H0),
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      wM psi = wM phi ∧
      (∀ x, q5 psi x =
        aOP (W x, q5 phi x)) ∧
      ∃ G : (q5 phi).HomotopyRel (q5 psi) B,
        ∀ t x, (Q0 (G (t, x))).1.2 = wM phi x := by
  let G : C(unitInterval × X0, X0) :=
    ⟨fun z => aOP
      ((z.1 : ℝ) • W z.2, q5 phi z.2),
      aOP.continuous.comp
        (((continuous_subtype_val.comp continuous_fst).smul
          (W.continuous.comp continuous_snd)).prodMk
          ((q5 phi).continuous.comp continuous_snd))⟩
  have aoQ (x : X0) : G (0, x) = q5 phi x := by
    change aOP ((0 : ℝ) • W x, _) = _
    rw [zero_smul, d0m]
  have dKa (x : X0) : G (1, x) =
      aOP (W x, q5 phi x) := by
    change aOP ((1 : ℝ) • W x, _) = _
    rw [one_smul]
  let g : C(X0, X0) := ⟨fun x => G (1, x),
    G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let psi := bda g
  have hg (x : X0) : q5 psi x = G (1, x) := by
    rw [bRj]
    rfl
  have zW (t : unitInterval) (x : X0) :
      (Q0 (G (t, x))).1.2 = wM phi x := by
    change (Q0 (aOP
      ((t : ℝ) • W x, q5 phi x))).1.2 = _
    rw [c5Y]
    simp only [Pi.smul_apply, smul_eq_mul, gdq, mul_zero, AddCircle.coe_zero, add_zero]
    exact (bnI phi x).symm
  refine ⟨psi, ?_, ⟨cdv phi G aoQ⟩,
    ⟨F.trans (cdv phi G aoQ)⟩, ?_,
    fun x => (hg x).trans (dKa x), ?_⟩
  · rw [dKb]
    have heq : g = ⟨fun x => aOP
        (W x, q5 phi x),
      aOP.continuous.comp
        (W.continuous.prodMk (q5 phi).continuous)⟩ :=
      ContinuousMap.ext dKa
    rw [heq]
    exact m9i hd jw W hW
  · apply ContinuousMap.ext
    intro x
    rw [bnI, hg]
    exact zW 1 x
  · refine ⟨{
      toFun := G
      continuous_toFun := G.continuous
      map_zero_left := aoQ
      map_one_left := fun x => (hg x).symm
      prop' := ?_ }, zW⟩
    intro t x hx
    change aOP ((t : ℝ) • W x, _) = _
    rw [aRb x hx, smul_zero, d0m]
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
theorem ab5b
    {X ι : Type*} [Qb X] [T2Space X] [CompactSpace X]
    (e : ι → Qa X V3)
    {R : Set X} (heR : j3 e R)
    {j : V2 → X} (hj : e5 e j Disk)
    (hji : Topology.IsEmbedding (fun x : Disk => j x))
    (lW : ∀ x : Disk,
      (x : V2) ∈ sphere (0 : V2) 1 ↔ j x ∈ frontier R)
    (w : V2 → V3) (hw : fF w Disk)
    (hw1 : ∀ x ∈ Disk, w x 0 = 0)
    (ara : ∀ x : Disk,
      (x : V2) ∈ sphere (0 : V2) 1 → w x = 0)
    (U : Set X) (hU : IsOpen U) (hjU : ∀ x : Disk, j x ∈ U) :
    ∃ W : C(X, V3),
      (∀ i, k7 (W ∘ (e i).symm) (e i).target) ∧
      (∀ x : Disk, W (j x) = w x) ∧
      (∀ x ∈ frontier R, W x = 0) ∧ (∀ x, W x 0 = 0) ∧
      (∀ x, x ∉ U → W x = 0) := by
  classical
  obtain ⟨s, F, K, _, H, hFc, akw, hK, _, _, hKs, _, hHF, _, _⟩ :=
    OpenPartialHomeomorph.dXB e heR.compatible
      heR.cover (N := univ) isCompact_univ (by simp)
  let E := s → ℝ × V3
  have hFK (x : X) : F x ∈ K.space := hKs.symm.subset ⟨x, mem_univ _, rfl⟩
  have hFi : Function.Injective F := by
    intro x y hxy
    have gaY : H ⟨x, mem_univ _⟩ = H ⟨y, mem_univ _⟩ :=
      Subtype.ext ((hHF ⟨x, mem_univ _⟩).trans (hxy.trans (hHF ⟨y, mem_univ _⟩).symm))
    exact congrArg Subtype.val (H.injective gaY)
  obtain ⟨O₀, hO₀, i0P⟩ :=
    (hFc.isClosedEmbedding hFi).isEmbedding.isInducing.isOpen_iff.mp hU
  obtain ⟨_, Q, _, _, _, hQ, _, hQs, _, _⟩ :=
    OpenPartialHomeomorph.egO e heR.cover hFc akw
      (isCompact_univ.of_isClosed_subset heR.closed (subset_univ R)) hFi.injOn heR.halfspace
  have e47 := hw
  obtain ⟨J, hJ, hJs, _⟩ := e47
  have hjJ : e5 e j J.space := hJs ▸ hj
  have hf : fF (F ∘ j) Disk := by
    simpa only [hJs] using hjJ.aQN J hJ akw
  have hfi : InjOn (F ∘ j) Disk := by
    intro x hx y hy heq
    exact congrArg Subtype.val (hji.injective
      (show (fun x : Disk => j x) ⟨x, hx⟩ = (fun x : Disk => j x) ⟨y, hy⟩ from hFi heq))
  obtain ⟨B, hB, a2K⟩ := hf.akI hfi
  obtain ⟨inv, hinv, gdu⟩ := hB.symm
  let S : Set E := (F ∘ j) '' Disk
  have naA : MapsTo inv S Disk := by
    intro y hy
    rw [← gdu ⟨y, hy⟩]
    exact (B.symm ⟨y, hy⟩).property
  have i0Q (x : Disk) : inv (F (j x)) = x := by
    have h := gdu (B x)
    rw [B.symm_apply_apply, a2K] at h
    exact h.symm
  let v : E → V3 := S.indicator (w ∘ inv)
  have hvS : fF v S :=
    (hw.comp hinv naA).congr (fun x hx => (indicator_of_mem hx _).symm)
  have hvQ (y : E) (hy : y ∈ Q.space) : v y = 0 := by
    by_cases hyS : y ∈ S
    · obtain ⟨x, hx, hxy⟩ := hyS
      obtain ⟨z, hz, hzy⟩ := hQs.subset hy
      have hjx : j x = z := hFi (hxy.trans hzy.symm)
      have aLw := (lW ⟨x, hx⟩).mpr (hjx ▸ hz)
      rw [show y = F (j x) from hxy.symm]
      dsimp only [v]
      rw [indicator_of_mem (show F (j x) ∈ S from ⟨x, hx, rfl⟩)]
      change w (inv (F (j x))) = 0
      rw [i0Q ⟨x, hx⟩]
      exact ara ⟨x, hx⟩ aLw
    · exact indicator_of_notMem hyS _
  have naB : fF v Q.space :=
    (Q.wY (ContinuousAffineMap.const ℝ E (0 : V3))).afb hQ
      |>.congr (fun x hx => (hvQ x hx).symm)
  have hSK : S ∪ Q.space ⊆ K.space := by
    rintro y (⟨x, _, rfl⟩ | hy)
    · exact hFK (j x)
    · obtain ⟨x, _, rfl⟩ := hQs.subset hy
      exact hFK x
  have dXG : S ⊆ O₀ := by
    rintro _ ⟨x, hx, rfl⟩
    change j x ∈ F ⁻¹' O₀
    rw [i0P]
    exact hjU ⟨x, hx⟩
  obtain ⟨g, hg, hgv, naC, _⟩ :=
    (bJZ hvS naB).iZn
      K hK hSK hvS.isCompact (fun x _ hx => indicator_of_notMem hx _) hO₀ dXG
  obtain ⟨g', O, hO, hKO, gdv, gdw⟩ := hg.dYf
  have i0R : Continuous (g' ∘ F) :=
    gdv.continuousOn.comp_continuous hFc (fun x => hKO (hFK x))
  have i0S (i : ι) : k7 ((g' ∘ F) ∘ (e i).symm) (e i).target := by
    have hh := gdv.comp (akw i)
    apply (hh.mono (e i).open_target (fun x hx => ⟨hx, hKO (hFK _)⟩)).congr
    intro x hx
    rfl
  let W : C(X, V3) := ⟨fun x => ![0, g' (F x) 1, g' (F x) 2], by
    apply continuous_pi
    intro k
    fin_cases k
    · exact continuous_const
    · change Continuous (fun x => g' (F x) 1)
      exact (continuous_apply 1).comp i0R
    · change Continuous (fun x => g' (F x) 2)
      exact (continuous_apply 2).comp i0R⟩
  have hbase (x : Disk) : g' (F (j x)) = w x := by
    rw [gdw (hFK _), hgv (Or.inl (show F (j x) ∈ S from ⟨x, x.property, rfl⟩))]
    dsimp only [v]
    rw [indicator_of_mem (show F (j x) ∈ S from ⟨x, x.property, rfl⟩)]
    change w (inv (F (j x))) = w x
    rw [i0Q x]
  have cW (x : X) (hx : x ∈ frontier R) : g' (F x) = 0 := by
    have i0T : F x ∈ Q.space := hQs.symm.subset ⟨x, hx, rfl⟩
    rw [gdw (hFK x), hgv (Or.inr i0T), hvQ _ i0T]
  refine ⟨W, ?_, ?_, ?_, (fun _ => rfl), ?_⟩
  · intro i
    apply k7.pi (e i).open_target
    intro k
    fin_cases k
    · exact adV (ContinuousAffineMap.const ℝ V3 (0 : ℝ))
        (e i).open_target
    · have hh := (adV
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).toContinuousAffineMap
        isOpen_univ).comp (i0S i)
      rw [preimage_univ, inter_univ] at hh
      exact hh.congr (fun _ _ => rfl)
    · have hh := (adV
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).toContinuousAffineMap
        isOpen_univ).comp (i0S i)
      rw [preimage_univ, inter_univ] at hh
      exact hh.congr (fun _ _ => rfl)
  · intro x
    change ![0, g' (F (j x)) 1, g' (F (j x)) 2] = w x
    rw [hbase]
    ext k
    fin_cases k
    · exact (hw1 x x.property).symm
    · rfl
    · rfl
  · intro x hx
    change ![0, g' (F x) 1, g' (F x) 2] = 0
    rw [cW x hx]
    ext k
    fin_cases k <;> rfl
  · intro x hx
    have hFx : F x ∉ O₀ := by
      change x ∉ F ⁻¹' O₀
      rwa [i0P]
    change ![0, g' (F x) 1, g' (F x) 2] = 0
    rw [gdw (hFK x), naC _ hFx]
    ext k
    fin_cases k <;> rfl
private theorem naD
    {f g : V3 → V3} {U : Set V3} (hf : k7 f U)
    (hg : Qg g U) (ao3 : ∀ x ∈ U, g x = f x ∨ g x = 0) :
    k7 g U := by
  intro x hx
  obtain ⟨K, hK, hxK, hKU, hfK⟩ := hf x hx
  have hzero : fF (fun _ : V3 => (0 : V3)) K.space :=
    (K.wY (ContinuousAffineMap.const ℝ V3 (0 : V3))).afb hK
  obtain ⟨J, hJ, hJK, hgJ⟩ := (hfK.afb hK).kp8
    hzero (hg.mono hKU) (fun y hy => ao3 y (hKU hy))
  exact ⟨J, hJ, hJK.symm ▸ hxK, hJK ▸ hKU, hgJ⟩
theorem ab44
    {X ι : Type*} [Qb X] [T2Space X] [CompactSpace X]
    (e : ι → Qa X V3)
    {R : Set X} (heR : j3 e R)
    {j : V2 → X} (hj : e5 e j Disk)
    (hji : Topology.IsEmbedding (fun x : Disk => j x))
    (hjR : MapsTo j Disk R)
    (lW : ∀ x : Disk,
      (x : V2) ∈ sphere (0 : V2) 1 ↔ j x ∈ frontier R)
    (w : V2 → V3) (hw : fF w Disk)
    (hw1 : ∀ x ∈ Disk, w x 0 = 0)
    (ara : ∀ x : Disk,
      (x : V2) ∈ sphere (0 : V2) 1 → w x = 0)
    (U : Set X) (hU : IsOpen U) (hjU : ∀ x : Disk, j x ∈ U) :
    ∃ W : C(X, V3),
      (∀ i, k7 (W ∘ (e i).symm) (e i).target) ∧
      (∀ x : Disk, W (j x) = w x) ∧
      (∀ x ∈ frontier R, W x = 0) ∧ (∀ x, W x 0 = 0) ∧
      (∀ x, x ∉ R → W x = 0) ∧ (∀ x, x ∉ U → W x = 0) := by
  classical
  obtain ⟨W, cU5, cUa, cvq, hW1, naE⟩ :=
    ab5b e heR hj hji lW
      w hw hw1 ara U hU hjU
  let V : C(X, V3) := ⟨R.piecewise W (fun _ => 0),
    Continuous.piecewise cvq W.continuous continuous_const⟩
  have e48 (x : X) : V x = W x ∨ V x = 0 := by
    by_cases hx : x ∈ R
    · exact Or.inl (piecewise_eq_of_mem R W (fun _ => 0) hx)
    · exact Or.inr (piecewise_eq_of_notMem R W (fun _ => 0) hx)
  refine ⟨V, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact naD (cU5 i)
      (V.continuous.comp_continuousOn (e i).continuousOn_symm)
      (fun x _ => e48 ((e i).symm x))
  · intro x
    change R.piecewise W (fun _ => 0) (j x) = w x
    rw [piecewise_eq_of_mem R W (fun _ => 0) (hjR x.property), cUa x]
  · intro x hx
    exact (e48 x).elim (fun h => h.trans (cvq x hx)) id
  · intro x
    exact (e48 x).elim (fun h => (congrFun h 0).trans (hW1 x)) (fun h => congrFun h 0)
  · intro x hx
    exact piecewise_eq_of_notMem R W (fun _ => 0) hx
  · intro x hx
    exact (e48 x).elim (fun h => h.trans (naE x hx)) id
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
theorem abZd
    (phi : C(H, H)) {a b : ℝ} (o8 : b < a + p) :
    v7 phi (a : C) ∪ v7 phi (b : C) ⊆ wQ phi b (a + p) := by
  intro x hx
  rw [ejh]
  rcases hx with hx | hx
  · rw [bpG] at hx
    refine ⟨hx.1, ?_⟩
    change aT3 phi x ∈ AddCircle.nV p b (a + p)
    rw [hx.2]
    exact ⟨a + p, ⟨by linarith, le_rfl⟩, AddCircle.coe_add_period p a⟩
  · rw [bpG] at hx
    refine ⟨hx.1, ?_⟩
    change aT3 phi x ∈ AddCircle.nV p b (a + p)
    rw [hx.2]
    exact ⟨b, ⟨le_rfl, by linarith⟩, rfl⟩
theorem rpr
    {α : Type*} {e : α → Qa X V3}
    (phi : C(H, H)) {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (he : j3 e (wQ phi a b))
    (cW : frontier (wQ phi a b) = (wQ phi a b ∩ frontier R) ∪
      (v7 phi (a : C) ∪ v7 phi (b : C))) :
    frontier (wQ phi b (a + p)) = (wQ phi b (a + p) ∩ frontier R) ∪
      (v7 phi (a : C) ∪ v7 phi (b : C)) := by
  let : T2Space ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.t2Space
  have hclosed := (bRh phi b (a + p)).isClosed
  have hlocal (x : X) (hx : x ∈ interior R) :
      x ∈ frontier (wQ phi b (a + p)) ↔ x ∈ frontier (wQ phi a b) := by
    have h := kpo isOpen_interior
      (rpm phi ha hab hb cW) hx
    rwa [he.cLC] at h
  have hold (x : X) (hx : x ∈ wQ phi b (a + p)) (hxI : x ∉ interior R) :
      x ∈ frontier (wQ phi b (a + p)) := by
    apply (mem_frontier_iff_notMem_interior hx).mpr
    exact fun h => hxI (interior_mono (a7n phi b (a + p)) h)
  apply Subset.antisymm
  · intro x hx
    by_cases hxI : x ∈ interior R
    · have hf := (hlocal x hxI).mp hx
      rw [cW] at hf
      rcases hf with hf | hf
      · exact (disjoint_left.mp disjoint_interior_frontier hxI hf.2).elim
      · exact Or.inr hf
    · have hxM := hclosed.frontier_subset hx
      exact Or.inl ⟨hxM, (mem_frontier_iff_notMem_interior
        (a7n phi b (a + p) hxM)).mpr hxI⟩
  · intro x hx
    rcases hx with hx | hx
    · exact hold x hx.1 (fun h => disjoint_left.mp disjoint_interior_frontier h hx.2)
    · by_cases hxI : x ∈ interior R
      · exact (hlocal x hxI).mpr (cW.symm.subset (Or.inr hx))
      · exact hold x (abZd phi (by linarith : b < a + p) hx) hxI
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY.acr
theorem rnE
    {E X : Type*} [Qc E] [Qd ℝ E]
    [Qb X] {S : Set E} (hS : IsClosed S) (hconv : Convex ℝ S)
    {q : E → X} (hq : Qg q S) {B : Set X} (hB : IsClosed B)
    (l : E →ᴬ[ℝ] ℝ) {a b : ℝ} (hab : a < b)
    (hbound : ∀ x ∈ S, l x ∈ Icc a b)
    (aAb : ∀ x ∈ S, l x ∈ Ioo a b → q x ∈ B) :
    MapsTo q S B ∨ (∀ x ∈ S, l x = a) ∨ (∀ x ∈ S, l x = b) := by
  by_cases hinterior : ∃ y ∈ S, l y ∈ Ioo a b
  · obtain ⟨y, hy, hly⟩ := hinterior
    left
    intro x hx
    have acW : openSegment ℝ x y ⊆ S := hconv.openSegment_subset hx hy
    have hclosure : closure (openSegment ℝ x y) ⊆ S := closure_minimal acW hS
    have hmap : MapsTo q (openSegment ℝ x y) B := by
      intro z hz
      apply aAb z (acW hz)
      have hlz : l z ∈ openSegment ℝ (l x) (l y) := by
        exact (image_openSegment ℝ l.toAffineMap x y).subset ⟨z, hz, rfl⟩
      have f8d : l y ∈ interior (Icc a b) := by simpa only [interior_Icc] using hly
      simpa only [interior_Icc] using
        (convex_Icc a b).openSegment_self_interior_subset_interior (hbound x hx) f8d hlz
    have cEr : x ∈ closure (openSegment ℝ x y) :=
      segment_subset_closure_openSegment (left_mem_segment ℝ x y)
    exact hB.closure_eq ▸ hmap.closure_of_continuousOn (hq.mono hclosure) cEr
  · right
    have j6 (x : E) (hx : x ∈ S) : l x = a ∨ l x = b := by
      have h := hbound x hx
      by_contra! hn
      exact hinterior ⟨x, hx, lt_of_le_of_ne h.1 hn.1.symm, lt_of_le_of_ne h.2 hn.2⟩
    by_cases ha : ∀ x ∈ S, l x = a
    · exact Or.inl ha
    · right
      push Not at ha
      obtain ⟨x, hx, hxa⟩ := ha
      have hxb := (j6 x hx).resolve_left hxa
      intro y hy
      rcases j6 y hy with hya | hyb
      · have himage : Convex ℝ (l '' S) := hconv.affine_image l.toAffineMap
        have hm : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ l '' S :=
          himage ⟨y, hy, hya⟩ ⟨x, hx, hxb⟩ (by norm_num) (by norm_num) (by norm_num)
        obtain ⟨z, hz, hzm⟩ := hm
        exact False.elim (hinterior ⟨z, hz, by
          rw [hzm]; simp only [smul_eq_mul]; constructor <;> linarith⟩)
      · exact hyb
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
private instance : Fact (0 < (4 * (128 : ℝ))) := ⟨by norm_num⟩
theorem abVD
    {ι : Type*} (e : ι → OpenPartialHomeomorph X V3)
    (phi : C(H, H)) (F : (ContinuousMap.id H).HomotopyRel phi B)
    {u v : ℝ} {theta theta' : C}
    (he : j3 e (wQ phi u v))
    (cW : frontier (wQ phi u v) =
      (wQ phi u v ∩ frontier R) ∪
        (v7 phi theta ∪ v7 phi theta'))
    (hdis : Disjoint (v7 phi theta) (v7 phi theta'))
    (aij : ∀ x ∈ v7 phi theta ∩ frontier R,
      ∃ (psi lambda : V3 →ᴬ[ℝ] ℝ) (w z : V3) (G : OpenPartialHomeomorph X V3),
        psi.contLinear w = 1 ∧ psi.contLinear z = 0 ∧ lambda.contLinear z = 1 ∧
        x ∈ G.source ∧
        (∀ y ∈ G.source, y ∈ wQ phi u v ↔ 0 ≤ psi (G y)) ∧
        (∀ y ∈ G.source, y ∈ wQ phi u v ∩ frontier R ↔
          psi (G y) = 0 ∧ 0 ≤ lambda (G y)) ∧
        ∀ y ∈ G.source, y ∈ v7 phi theta ↔
          psi (G y) = 0 ∧ lambda (G y) ≤ 0) :
    let A : Set (v7 phi theta) :=
      {x | (x : X) ∉ frontier R}
    ∃ D : C(unitInterval × v7 phi theta, v7 phi theta),
      (∀ x, D (0, x) = x) ∧
      (∀ t, MapsTo (fun x => D (t, x)) A A) ∧
      ∀ x, D (1, x) ∈ A := by
  classical
  let : TopologicalSpace.MetrizableSpace
      ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.metrizableSpace
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let N := wQ phi u v
  let S0 := v7 phi theta
  let S : Set (frontier N) := Subtype.val ⁻¹' S0
  let O : Set (frontier N) := Subtype.val ⁻¹'
    ((N ∩ frontier R) ∪ v7 phi theta')
  obtain ⟨hSF, hSc, hOc, hcover, lW, hcompact, hne, hlocal⟩ :=
    m8c e phi F he cW hdis aij
  obtain ⟨iZD, abZ, U, hU, _, K, hbase, hpos, hneg, _⟩ :=
    mLH hSc hOc hcover hcompact hne hlocal
  have cev : ∀ z, (K z : frontier N) ∈ (interior S)ᶜ ↔ (z.2 : ℝ) ≤ 0 := by
    simpa only [abZ] using hneg
  obtain ⟨D, hzero, hpres, f7z, j6⟩ :=
    qV7 hSc (iZD.symm ▸ hcompact)
      hU K hbase hpos cev
  let E : S0 ≃ₜ S :=
    { toFun := fun x => ⟨⟨x.val, hSF x.property⟩, x.property⟩
      invFun := fun x => ⟨x.val.val, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hinter (y : S) : (y : frontier N) ∈ interior S ↔
      (E.symm y : X) ∉ frontier R := by
    rw [mem_interior_iff_notMem_frontier y.property, iZD, lW]
    change (¬((y.val : X) ∈ S0 ∧ (y.val : X) ∈ frontier R)) ↔
      (y.val : X) ∉ frontier R
    exact not_congr (and_iff_right (show (y.val : X) ∈ S0 from y.property))
  let DS : C(unitInterval × S, S) :=
    ⟨fun z => ⟨D (z.1, z.2), hpres z.1 z.2.property⟩,
      (D.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  let D0 : C(unitInterval × S0, S0) :=
    ⟨fun z => E.symm (DS (z.1, E z.2)),
      E.symm.continuous.comp (DS.continuous.comp
        (continuous_fst.prodMk (E.continuous.comp continuous_snd)))⟩
  refine ⟨D0, ?_, ?_, ?_⟩
  · intro x
    have hz : DS (0, E x) = E x := Subtype.ext (hzero _)
    change E.symm (DS (0, E x)) = x
    rw [hz, E.symm_apply_apply]
  · intro t x hx
    have hx' : ((E x : S) : frontier N) ∈ interior S := by
      apply (hinter (E x)).mpr
      simpa only [E.symm_apply_apply, mem_ofPred_eq] using hx
    exact (hinter (DS (t, E x))).mp (f7z t hx')
  · intro x
    exact (hinter (DS (1, E x))).mp (j6 (E x).property)
end PoincareMT.aY.acr
end
section
open Set Geometry amA
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
theorem abVx
    {ι : Type*} (e : ι → Qa X V3)
    (phi : C(H, H)) (F : (ContinuousMap.id H).HomotopyRel phi B)
    {u v : ℝ} {theta theta' : C}
    (he : j3 e (wQ phi u v))
    (cW : frontier (wQ phi u v) =
      (wQ phi u v ∩ frontier R) ∪
        (v7 phi theta ∪ v7 phi theta'))
    (hdis : Disjoint (v7 phi theta) (v7 phi theta'))
    (aij : ∀ x ∈ v7 phi theta ∩ frontier R,
      ∃ (psi lambda : V3 →ᴬ[ℝ] ℝ) (w z : V3) (G : Qa X V3),
        psi.contLinear w = 1 ∧ psi.contLinear z = 0 ∧ lambda.contLinear z = 1 ∧
        x ∈ G.source ∧
        (∀ y ∈ G.source, y ∈ wQ phi u v ↔ 0 ≤ psi (G y)) ∧
        (∀ y ∈ G.source, y ∈ wQ phi u v ∩ frontier R ↔
          psi (G y) = 0 ∧ 0 ≤ lambda (G y)) ∧
        ∀ y ∈ G.source, y ∈ v7 phi theta ↔
          psi (G y) = 0 ∧ lambda (G y) ≤ 0) :
    ∃ U : Set (v7 phi theta), IsOpen U ∧
      ∃ c : (↥(v7 phi theta ∩ frontier R) × Ico (0 : ℝ) 1) ≃ₜ U,
        ∀ x, (c (aeM x) : v7 phi theta) =
          Set.inclusion inter_subset_left x := by
  let : TopologicalSpace.MetrizableSpace
      ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.metrizableSpace
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let N := wQ phi u v
  let S0 := v7 phi theta
  let S : Set (frontier N) := Subtype.val ⁻¹' S0
  let O : Set (frontier N) :=
    Subtype.val ⁻¹' ((N ∩ frontier R) ∪ v7 phi theta')
  obtain ⟨hSF, hSc, hOc, hcover, lW, hcompact, hne, hlocal⟩ :=
    m8c e phi F he cW hdis aij
  obtain ⟨fq, _, A, hpos, _⟩ :=
    m8e hSc hOc hcover hcompact hne hlocal
  let d0b : ↥(S0 ∩ frontier R) ≃ₜ ↥(S ∩ O) :=
    { toFun := fun x => ⟨⟨x.val, hSF x.property.1⟩, (lW _).mpr x.property⟩
      invFun := fun x => ⟨x.val.val, (lW x.val).mp x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let rim : ↥(S0 ∩ frontier R) ≃ₜ frontier S :=
    d0b.trans (Homeomorph.setCongr fq.symm)
  let phase : S ≃ₜ S0 :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun x => ⟨⟨x.val, hSF x.property⟩, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let positive : A.positive ≃ₜ S0 := (Homeomorph.setCongr hpos).trans phase
  let U : Set S0 := positive '' A.dhw
  let c : (↥(S0 ∩ frontier R) × Ico (0 : ℝ) 1) ≃ₜ U :=
    ((rim.prodCongr (Homeomorph.refl _)).trans A.dZH).trans
      (positive.image A.dhw)
  refine ⟨U, positive.isOpenMap _ A.dZI, c, ?_⟩
  intro x
  apply Subtype.ext
  change (((A.dZH (aeM (rim x)) : A.positive) : frontier N) : X) = (x : X)
  exact congrArg (fun y : frontier N => (y : X)) (A.fwC (rim x))
end PoincareMT.aY.acr
end
section
open Set Geometry wZ
namespace PoincareMT.aY.acr
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
local notation "C32" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
theorem kpk
    (phi psi : C(H, H)) (theta : C)
    (F : (ContinuousMap.id H).HomotopyRel phi B)
    (G : (ContinuousMap.id H).HomotopyRel psi B)
    (A : Ann ≃ₜ v7 phi theta) (A' : Ann ≃ₜ v7 psi theta)
    (scale : C32 ≃ₜ C)
    (hA : ∀ side z, (A (dO.ab3 side z) : X) =
      (aU9 phi theta F (aQb side)
        (beK side) (scale z) : X))
    (hA' : ∀ side z, (A' (dO.ab3 side z) : X) =
      (aU9 psi theta G (aQb side)
        (beK side) (scale z) : X))
    (x : v7 phi theta) (hx : (x : X) ∈ frontier R) :
    (A' (A.symm x) : X) = x := by
  obtain ⟨side, c, hc⟩ := m8K phi theta F
    ⟨x.property, hx⟩
  have hAx : A (dO.ab3 side (scale.symm c)) = x := by
    apply Subtype.ext
    rw [hA, scale.apply_symm_apply]
    exact hc
  rw [← hAx, A.symm_apply_apply, hA', hA]
  rfl
theorem m8E
    (phi psi : C(H, H)) (a b : ℝ)
    (F : (ContinuousMap.id H).HomotopyRel phi B)
    (G : (ContinuousMap.id H).HomotopyRel psi B) :
    wQ phi a b ∩ frontier R = wQ psi a b ∩ frontier R := by
  let E := (dJ0 phi a b F).trans (dJ0 psi a b G).symm
  have hE (x : ↥(wQ phi a b ∩ frontier R)) : (E x : X) = x := by
    change ((dJ0 psi a b G).symm (dJ0 phi a b F x) : X) = x
    rw [rnD]
    exact congrArg Subtype.val ((dJ0 phi a b F).symm_apply_apply x)
  apply Subset.antisymm
  · intro x hx
    have hh := (E ⟨x, hx⟩).property
    change (E ⟨x, hx⟩ : X) ∈ wQ psi a b ∩ frontier R at hh
    rwa [hE] at hh
  · intro x hx
    obtain ⟨y, hy⟩ := E.surjective ⟨x, hx⟩
    have hxy : (y : X) = x := (hE y).symm.trans (congrArg Subtype.val hy)
    exact hxy ▸ y.property
theorem abXy
    (phi psi : C(H, H)) (F : (ContinuousMap.id H).HomotopyRel phi B)
    (G : (ContinuousMap.id H).HomotopyRel psi B)
    (a b : ℝ) (hne : (a : C) ≠ (b : C))
    (cW : frontier (wQ phi a b) = (wQ phi a b ∩ frontier R) ∪
      (v7 phi (a : C) ∪ v7 phi (b : C)))
    (arA : frontier (wQ psi a b) = (wQ psi a b ∩ frontier R) ∪
      (v7 psi (a : C) ∪ v7 psi (b : C)))
    (A : ∀ theta ∈ ({(a : C), (b : C)} : Set C), Ann ≃ₜ v7 phi theta)
    (A' : ∀ theta ∈ ({(a : C), (b : C)} : Set C), Ann ≃ₜ v7 psi theta)
    (scale : C32 ≃ₜ C)
    (hA : ∀ theta (lX : theta ∈ ({(a : C), (b : C)} : Set C)), ∀ side z,
      (A theta lX (dO.ab3 side z) : X) =
        (aU9 phi theta F (aQb side)
          (beK side) (scale z) : X))
    (hA' : ∀ theta (lX : theta ∈ ({(a : C), (b : C)} : Set C)), ∀ side z,
      (A' theta lX (dO.ab3 side z) : X) =
        (aU9 psi theta G (aQb side)
          (beK side) (scale z) : X)) :
    ∃ E : ↥(frontier (wQ phi a b)) ≃ₜ ↥(frontier (wQ psi a b)),
      (∀ x : frontier (wQ phi a b), (x : X) ∈ frontier R → (E x : X) = x) ∧
      ∀ theta (lX : theta ∈ ({(a : C), (b : C)} : Set C))
        (x : v7 phi theta),
        (E ⟨x, cW.symm ▸ Or.inr (by
          rcases lX with rfl | rfl
          · exact Or.inl x.property
          · exact Or.inr x.property)⟩ : X) = A' theta lX ((A theta lX).symm x) := by
  classical
  let : T2Space X := ((Homeomorph.refl (Fin 1 → ℝ)).prodCongr
    (aHc (Fin 2))).isEmbedding.t2Space
  have hdis (f : C(H, H)) : Disjoint (v7 f (a : C)) (v7 f (b : C)) := by
    rw [bpG, bpG]
    exact disjoint_left.mpr fun x hx hy => hne (hx.2.symm.trans hy.2)
  let ea := (A (a : C) (Or.inl rfl)).symm.trans (A' (a : C) (Or.inl rfl))
  let eb := (A (b : C) (Or.inr rfl)).symm.trans (A' (b : C) (Or.inr rfl))
  obtain ⟨Eph, hEa, hEb⟩ := Homeomorph.ftN
    (b3K phi (a : C)) (b3K phi (b : C)) ea eb
    (fun x => iff_of_false
      (fun hx => disjoint_left.mp (hdis phi) x.property hx)
      (fun hx => disjoint_left.mp (hdis psi) (ea x).property hx))
    (fun x hx hy => (disjoint_left.mp (hdis phi) hx hy).elim)
  let S := v7 phi (a : C) ∪ v7 phi (b : C)
  let S' := v7 psi (a : C) ∪ v7 psi (b : C)
  let O := wQ phi a b ∩ frontier R
  have bnl : O = wQ psi a b ∩ frontier R := m8E phi psi a b F G
  have hfix (x : S) (hx : (x : X) ∈ frontier R) : (Eph x : X) = x := by
    rcases x.property with ha | hb
    · rw [hEa ⟨x, ha⟩]
      exact kpk phi psi (a : C) F G
        (A (a : C) (Or.inl rfl)) (A' (a : C) (Or.inl rfl)) scale
          (hA _ (Or.inl rfl)) (hA' _ (Or.inl rfl)) ⟨x, ha⟩ hx
    · rw [hEb ⟨x, hb⟩]
      exact kpk phi psi (b : C) F G
        (A (b : C) (Or.inr rfl)) (A' (b : C) (Or.inr rfl)) scale
          (hA _ (Or.inr rfl)) (hA' _ (Or.inr rfl)) ⟨x, hb⟩ hx
  have abXB (x : S) : (x : X) ∈ frontier R ↔ (Eph x : X) ∈ frontier R := by
    constructor
    · intro hx
      rwa [hfix x hx]
    · intro hx
      rcases x.property with ha | hb
      · have hx' : (ea ⟨x, ha⟩ : X) ∈ frontier R := by rwa [hEa ⟨x, ha⟩] at hx
        have hh := kpk psi phi (a : C) G F
          (A' (a : C) (Or.inl rfl)) (A (a : C) (Or.inl rfl)) scale
            (hA' _ (Or.inl rfl)) (hA _ (Or.inl rfl))
          (ea ⟨x, ha⟩) hx'
        have heq : (ea ⟨x, ha⟩ : X) = x := by
          simpa only [ea, Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
            Homeomorph.apply_symm_apply] using hh.symm
        rwa [heq] at hx'
      · have hx' : (eb ⟨x, hb⟩ : X) ∈ frontier R := by rwa [hEb ⟨x, hb⟩] at hx
        have hh := kpk psi phi (b : C) G F
          (A' (b : C) (Or.inr rfl)) (A (b : C) (Or.inr rfl)) scale
            (hA' _ (Or.inr rfl)) (hA _ (Or.inr rfl))
          (eb ⟨x, hb⟩) hx'
        have heq : (eb ⟨x, hb⟩ : X) = x := by
          simpa only [eb, Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
            Homeomorph.apply_symm_apply] using hh.symm
        rwa [heq] at hx'
  have hSO (x : S) : (x : X) ∈ O ↔ (Eph x : X) ∈ O := by
    constructor
    · intro hx
      rwa [hfix x hx.2]
    · intro hx
      have hxR := (abXB x).mpr hx.2
      rwa [hfix x hxR] at hx
  have hOc : Qf O := (bRh phi a b).inter_right isClosed_frontier
  obtain ⟨E0, roN, hEO⟩ := Homeomorph.ftN
    ((b3K phi (a : C)).union (b3K phi (b : C)))
    hOc Eph (Homeomorph.refl O) hSO (fun x hxS xQ => hfix ⟨x, hxS⟩ xQ.2)
  have hsource : frontier (wQ phi a b) = S ∪ O := by rw [cW]; exact union_comm _ _
  have htarget : S' ∪ O = frontier (wQ psi a b) := by
    rw [bnl, arA]
    exact union_comm _ _
  let E := (Homeomorph.setCongr hsource).trans (E0.trans (Homeomorph.setCongr htarget))
  refine ⟨E, ?_, ?_⟩
  · intro x hxR
    have xQ : (x : X) ∈ O :=
      ⟨(bRh phi a b).isClosed.frontier_subset x.property, hxR⟩
    exact hEO ⟨x, xQ⟩
  · intro theta lX x
    rcases lX with rfl | rfl
    · exact (roN ⟨x, Or.inl x.property⟩).trans (hEa x)
    · exact (roN ⟨x, Or.inr x.property⟩).trans (hEb x)
end PoincareMT.aY.acr
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V2) 1
theorem abVJ
    {X ι : Type*} [Qb X] [T2Space X] [PreconnectedSpace X]
    {e : ι → Qa X V3} {N : Set X} {j : V2 → X}
    (P : uY e N j) (hI : alo e N) (hN : Qf N)
    (hopen : IsOpen ((Subtype.val : N → X) ⁻¹' P.acw))
    (q : V2 × ℝ → X) {l u : ℝ} (hlu : l < u)
    (jG : ∀ z ∈ Q, q (z, l) = P.map (z, (1 / 2 : ℝ)))
    (j4 : ∀ z ∈ Q, q (z, u) = P.map (z, -(1 / 2 : ℝ)))
    (hq : e5 e q (Q ×ˢ Icc l u))
    (hqi : InjOn q (Q ×ˢ Icc l u))
    (himage : q '' (Q ×ˢ Icc l u) = frontier N \ P.acw) :
    Nonempty (adW e P.vY (frontier P.vY)) := by
  obtain ⟨_, _, _, _, _, _, ⟨sph⟩⟩ :=
    P.rnV hI.1 hN hopen q hlu jG j4 hq hqi himage
  obtain ⟨hK, _, cW, _, _, hne⟩ := P.a9y hN hopen
  have heK := P.efY hN hI.1 hopen
  obtain ⟨s, K, HB, c, hKfin, hc, hi, lU, hbase, kZ,
      delta, hdelta, aZL, _, erD, oW, cxk, _⟩ :=
    rn4 hK heK hne sph isOpen_univ (subset_univ _)
  have hKN : P.vY ⊆ N := sdiff_subset
  obtain ⟨Db, hDbN, ⟨b⟩⟩ := hI.2 _ (cxk.trans (interior_mono hKN)) oW
  obtain ⟨_, ⟨abVZ⟩⟩ := P.rn5 hK cW sph K hKfin HB c hc hi
    lU hbase kZ hdelta aZL erD b hDbN cxk
  exact adW.rn6 heK K hKfin HB c hc hi lU hbase kZ
    (half_pos hdelta) (by linarith) abVZ
end PoincareMT.aY.uY
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
theorem abZD
    {α β : Type*} (e : α → Qa X V3)
    (d : β → Qa X V3) (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F0 : (ContinuousMap.id H).HomotopyRel phi B)
    {u v : ℝ} {theta theta' : C}
    (heN : j3 e (wQ phi u v))
    (cW : frontier (wQ phi u v) = (wQ phi u v ∩ frontier R) ∪
      (v7 phi theta ∪ v7 phi theta'))
    (hAB : Disjoint (v7 phi theta) (v7 phi theta'))
    (aij : ∀ x ∈ v7 phi theta ∩ frontier R,
      ∃ (psi lambda : V3 →ᴬ[ℝ] ℝ) (w z : V3) (G : Qa X V3),
        psi.contLinear w = 1 ∧ psi.contLinear z = 0 ∧ lambda.contLinear z = 1 ∧
        x ∈ G.source ∧ psi (G x) = 0 ∧
        (∀ i, (e i).symm.trans G ∈ jz V3) ∧
        (∀ y ∈ G.source, y ∈ wQ phi u v ↔ 0 ≤ psi (G y)) ∧
        (∀ y ∈ G.source, y ∈ wQ phi u v ∩ frontier R ↔
          psi (G y) = 0 ∧ 0 ≤ lambda (G y)) ∧
        ∀ y ∈ G.source, y ∈ v7 phi theta ↔
          psi (G y) = 0 ∧ lambda (G y) ≤ 0) :
    ∃ (s : Finset R) (F : X → (s → ℝ × V3)) (N : Set X)
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 4 → SimplicialComplex ℝ (s → ℝ × V3))
      (G : N ≃ₜ K.space) (g : (s → ℝ × V3) → N),
      Qf N ∧ R ⊆ interior N ∧ Continuous F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧
      (∀ i, A i ≤ K ∧ (A i).faces.Finite ∧
        ∀ z ∈ K.faces, (∀ w ∈ z, w ∈ (A i).vertices) → z ∈ (A i).faces) ∧
      K.space = F '' N ∧ (A 0).space = F '' R ∧
      (A 1).space = F '' frontier R ∧ (A 2).space = F '' v7 phi theta ∧
      (A 3).space = F '' (v7 phi theta ∩ frontier R) ∧
      (A 2).space ∩ (A 1).space = (A 3).space ∧
      (∀ x : N, (G x : s → ℝ × V3) = F x) ∧
      Qg g K.space ∧
      (∀ z : K.space, (g z : X) = (G.symm z : X)) ∧
      e5 e (fun z => (g z : X)) K.space ∧
      (v7 phi theta).Nonempty ∧
      ∀ x ∈ N, ∃ (i : α) (V : Set X) (a : (s → ℝ × V3) →ᴬ[ℝ] V3),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ F) (e i) V := by
  classical
  let he := jw.bh2
  have hR := bDR (Fin 1) (Fin 2) L
  have hS := b3K phi theta
  have hSne := ko5 phi theta F0
  have abp := abZy
    e phi heN cW hAB aij
  let S := v7 phi theta
  have hSR : S ⊆ R := bw0 phi theta
  let : T2Space ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.t2Space
  let : LocallyCompactSpace X := he.locallyCompactSpace
  obtain ⟨s, F, N, K0, G0, hN, kpC, _, hK0, hFc, hF, hG0, r8⟩ :=
    OpenPartialHomeomorph.dgH
      e he.compatible he.cover hR isOpen_univ (subset_univ _)
  have hRN : R ⊆ N := kpC.trans interior_subset
  have awv : InjOn F N := by
    intro x hx y hy hxy
    have h : G0 ⟨x, hx⟩ = G0 ⟨y, hy⟩ := Subtype.ext
      ((hG0 ⟨x, hx⟩).trans (hxy.trans (hG0 ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (G0.injective h)
  have aGr : K0.space = F '' N := by
    ext z
    constructor
    · intro hz
      exact ⟨G0.symm ⟨z, hz⟩, (G0.symm ⟨z, hz⟩).property,
        (hG0 (G0.symm ⟨z, hz⟩)).symm.trans
          (congrArg Subtype.val (G0.apply_symm_apply ⟨z, hz⟩))⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← hG0 ⟨x, hx⟩]
      exact (G0 ⟨x, hx⟩).property
  obtain ⟨P0, B0, _, hP0, _, hB0, bgh, bQJ, _, _⟩ :=
    OpenPartialHomeomorph.egO
      e he.cover hFc hF hR (awv.mono hRN) he.halfspace
  obtain ⟨P, Q, hP, hQ, hPs, hQs0⟩ :=
    mLJ e he.cover hF hS
      (awv.mono (hSR.trans hRN)) abp
  have hQs : Q.space = F '' (S ∩ frontier R) := by
    simpa only [S, ← inter_assoc, inter_self] using hQs0
  let J : Fin 4 → SimplicialComplex ℝ (s → ℝ × V3) := ![P0, B0, P, Q]
  have hJ : ∀ i, (J i).faces.Finite := by
    intro i
    fin_cases i
    · exact hP0
    · exact hB0
    · exact hP
    · exact hQ
  have hJK : ∀ i, (J i).space ⊆ K0.space := by
    intro i
    rw [aGr]
    fin_cases i
    · change P0.space ⊆ F '' N
      rw [bgh]
      exact image_mono hRN
    · change B0.space ⊆ F '' N
      rw [bQJ]
      exact image_mono (he.closed.frontier_subset.trans hRN)
    · change P.space ⊆ F '' N
      rw [hPs]
      exact image_mono (hSR.trans hRN)
    · change Q.space ⊆ F '' N
      rw [hQs]
      exact image_mono (inter_subset_left.trans (hSR.trans hRN))
  obtain ⟨K, A, hK, asp, hA⟩ :=
    K0.b27 hK0 J hJ hJK
  let G : N ≃ₜ K.space := G0.trans (Homeomorph.setCongr asp.aaN.symm)
  have hGF (x : N) : (G x : s → ℝ × V3) = F x := hG0 x
  have hA0 : (A 0).space = F '' R := (hA 0).2.1.trans bgh
  have hA1 : (A 1).space = F '' frontier R := (hA 1).2.1.trans bQJ
  have hA2 : (A 2).space = F '' S := (hA 2).2.1.trans hPs
  have hA3 : (A 3).space = F '' (S ∩ frontier R) := (hA 3).2.1.trans hQs
  have hAint : (A 2).space ∩ (A 1).space = (A 3).space := by
    rw [hA2, hA1, hA3]
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, heq⟩⟩
      have hyx := awv (hRN (he.closed.frontier_subset hy)) (hRN (hSR hx)) heq
      exact ⟨x, ⟨hx, hyx ▸ hy⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩
  obtain ⟨x0, hx0⟩ := hSne
  let xN : N := ⟨x0, hRN (hSR hx0)⟩
  obtain ⟨g, hgc, hg, abw⟩ :=
    c4w e K hK G F (Subset.refl N) xN hGF r8
  refine ⟨s, F, N, K, A, G, g, hN, kpC, hFc, hF, hK,
    ?_, asp.aaN.trans aGr, hA0, hA1, hA2, hA3, hAint,
    hGF, hgc, hg, abw, ⟨x0, hx0⟩, r8⟩
  exact fun i => ⟨(hA i).1, hK.subset (hA i).1, (hA i).2.2⟩
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
theorem abZI
    {α : Type*} (e : α → Qa X V3)
    (phi : C(H, H)) {a b : ℝ} {theta theta' : C}
    (he : j3 e (wQ phi a b))
    (cW : frontier (wQ phi a b) = (wQ phi a b ∩ frontier R) ∪
      (v7 phi theta ∪ v7 phi theta'))
    (hAB : Disjoint (v7 phi theta) (v7 phi theta'))
    (aij : ∀ x ∈ v7 phi theta ∩ frontier R,
      ∃ (psi lambda : V3 →ᴬ[ℝ] ℝ) (w v : V3) (G : Qa X V3),
        psi.contLinear w = 1 ∧ psi.contLinear v = 0 ∧ lambda.contLinear v = 1 ∧
        x ∈ G.source ∧ psi (G x) = 0 ∧
        (∀ i, (e i).symm.trans G ∈ jz V3) ∧
        (∀ y ∈ G.source, y ∈ wQ phi a b ↔ 0 ≤ psi (G y)) ∧
        (∀ y ∈ G.source, y ∈ wQ phi a b ∩ frontier R ↔
          psi (G y) = 0 ∧ 0 ≤ lambda (G y)) ∧
        ∀ y ∈ G.source, y ∈ v7 phi theta ↔
          psi (G y) = 0 ∧ lambda (G y) ≤ 0) :
    ∀ x ∈ v7 phi theta, ∃ T : Qa X V3,
      x ∈ T.source ∧ (∀ i, (e i).symm.trans T ∈ jz V3) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ T.source, y ∈ v7 phi theta ↔ ell (T y) = 0) ∧
          Disjoint T.source (frontier R)) ∨
        ∃ (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          psi.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (∀ y ∈ T.source, y ∈ v7 phi theta ↔
            ell (T y) = 0 ∧ 0 ≤ psi (T y)) ∧
          ∀ y ∈ T.source, y ∈ v7 phi theta →
            (y ∈ frontier R ↔ psi (T y) = 0)) := by
  classical
  let : T2Space ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.t2Space
  have hSF : v7 phi theta ⊆ frontier (wQ phi a b) :=
    fun _ hx => cW.symm.subset (Or.inr (Or.inl hx))
  have hSN := hSF.trans he.closed.frontier_subset
  intro x hxS
  by_cases hxR : x ∈ frontier R
  · obtain ⟨ell, lambda, w, z, T, hw, hz, hlz, hxT, _, hT, _, hold, zW⟩ :=
      aij x ⟨hxS, hxR⟩
    refine ⟨T, hxT, hT, Or.inr ⟨ell, -lambda, -z,
      w - lambda.contLinear w • z, ?_, ?_, ?_, ?_, ?_⟩⟩
    · change -lambda.contLinear (-z) = 1
      rw [map_neg, neg_neg, hlz]
    · simp [map_sub, map_smul, hw, hz]
    · simp [map_sub, map_smul, hlz]
    · intro y hy
      simpa only [ContinuousAffineMap.neg_apply, neg_nonneg] using zW y hy
    · intro y hy hyS
      have hp := (zW y hy).mp hyS
      change y ∈ frontier R ↔ -lambda (T y) = 0
      rw [neg_eq_zero]
      constructor
      · intro hyR
        exact le_antisymm hp.2 ((hold y hy).mp ⟨hSN hyS, hyR⟩).2
      · intro hy0
        exact ((hold y hy).mpr ⟨hp.1, hy0.ge⟩).2
  · obtain ⟨ell, v, T, hv, hxT, _, hT, kF⟩ := he.halfspace x (hSF hxS)
    have hell : ell.toAffineMap.linear ≠ 0 := by
      intro h
      have hv' : ell.toAffineMap.linear v = 1 := hv
      rw [h] at hv'
      norm_num at hv'
    have himage := T.aN7 ell hell kF
    let W := (frontier R)ᶜ ∩ (v7 phi theta')ᶜ
    have hW : IsOpen W := isClosed_frontier.isOpen_compl.inter
      (b3K phi theta').isClosed.isOpen_compl
    let T' := T.restrOpen W hW
    have hxW : x ∈ W := ⟨hxR, fun h => disjoint_left.mp hAB hxS h⟩
    refine ⟨T', ⟨hxT, hxW⟩, ?_, Or.inl ⟨ell, v, hv, ?_, ?_⟩⟩
    · intro i
      exact (e i).blG T (hT i) hW
    · intro y hy
      have hlocal : y ∈ v7 phi theta ↔ y ∈ frontier (wQ phi a b) := by
        refine ⟨fun h => hSF h, ?_⟩
        intro h
        rcases cW.subset h with h | h
        · exact False.elim (hy.2.1 h.2)
        · exact h.resolve_right hy.2.2
      exact hlocal.trans (himage.apply_mem_iff hy.1).symm
    · exact disjoint_left.mpr (fun y hy hyR => hy.2.1 hyR)
end PoincareMT.aY.acr
end
section
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "D" => closedBall (0 : V1) 1
local notation "C" => AddCircle (4 * (128 : ℝ))
local notation "Q2" => sphere (0 : V2) 1
theorem abZS
    {α β E : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E]
    {e : α → Qa X V3}
    {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (theta : C) (F0 : (ContinuousMap.id H).HomotopyRel phi B)
    (b : D) (hb : ‖(b : V1)‖ = 1)
    (F : X → E)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hFi : InjOn F (v7 phi theta)) :
    ∃ (j : Q2 ≃ₜ cp4 phi theta F0 b)
      (J : Q2 ≃ₜ Set.range (fun z : cp4 phi theta F0 b => F (z.val : X))),
      J.f8 ∧ J.symm.f8 ∧
      ∀ x : Q2, (J x : E) = F ((j x).val : X) := by
  obtain ⟨j, q, hq, hj⟩ :=
    abZQ hd phi jw theta F0 b hb
  obtain ⟨K, hK, hKs⟩ := kpD
  have hPL : fF (F ∘ q) Q2 := by
    have hqK : e5 e q K.space := hKs.symm ▸ hq
    simpa only [hKs] using hqK.aQN K hK hF
  have hqi : InjOn (F ∘ q) Q2 := by
    intro x hx y hy hxy
    have hxy' : F ((j ⟨x, hx⟩).val : X) = F ((j ⟨y, hy⟩).val : X) := by
      simpa only [hj, Function.comp_apply] using hxy
    have hxy'' := hFi (j ⟨x, hx⟩).val.property.1 (j ⟨y, hy⟩).val.property.1 hxy'
    have hz : j ⟨x, hx⟩ = j ⟨y, hy⟩ := Subtype.ext (Subtype.ext hxy'')
    exact congrArg Subtype.val (j.injective hz)
  obtain ⟨J0, _, hJ0⟩ := hPL.akI hqi
  have himage : (F ∘ q) '' Q2 =
      Set.range (fun z : cp4 phi theta F0 b => F (z.val : X)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨j ⟨x, hx⟩, congrArg F (hj ⟨x, hx⟩)⟩
    · rintro ⟨z, rfl⟩
      refine ⟨j.symm z, (j.symm z).property, ?_⟩
      rw [Function.comp_apply, ← hj, j.apply_symm_apply]
  let J := J0.trans (Homeomorph.setCongr himage)
  have hJ : J.f8 := ⟨F ∘ q, hPL, hJ0⟩
  refine ⟨j, J, hJ, hJ.symm, ?_⟩
  intro x
  exact (hJ0 x).trans (congrArg F (hj x).symm)
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
local notation "C32" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
theorem abZt
    {α β E : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E]
    {e : α → Qa X V3} {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (theta : C) (F0 : (ContinuousMap.id H).HomotopyRel phi B)
    (F : X → E)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    {S : Set X} (hS : S ⊆ v7 phi theta)
    {T : Set E} (aHC : T ≃ₜ S)
    (hHF : ∀ x : S, (aHC.symm x : E) = F x)
    (a : Ann ≃ₜ T) (ha : a.f8)
    (rim : Bool → Set E) (gc8 : ∀ side, rim side ⊆ T)
    (gamma : ∀ side, C ≃ₜ rim side)
    (kN : ∀ side z, (gamma side z : E) =
      F (aU9 phi theta F0 (aQb side)
        (beK side) z))
    (hsource : ∀ side z, (aU9 phi theta F0 (aQb side)
      (beK side) z : X) ∈ S)
    (lW : ∀ side (x : Ann), depth 8 (x : ℝ × ℝ) = (if side then 1 else -1) ↔
      (a x : E) ∈ rim side) :
    ∃ A : Ann ≃ₜ T, A.f8 ∧
      ∀ side z, (A (dO.ab3 side z) : E) =
        F (aU9 phi theta F0 (aQb side)
          (beK side)
          (AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) (4 * (128 : ℝ))
            (by norm_num) (by norm_num) z)) := by
  let scale : C32 ≃ₜ C := AddCircle.homeomorphAddCircle
    (4 * (8 : ℝ)) (4 * (128 : ℝ)) (by norm_num) (by norm_num)
  have jg (t : ℝ) : scale ((32 * t : ℝ) : C32) = ((512 * t : ℝ) : C) := by
    rw [AddCircle.homeomorphAddCircle_apply_mk]
    congr 1
    norm_num
    ring
  let fyg : ∀ side, C32 ≃ₜ rim side := fun side => scale.trans (gamma side)
  have p8 (side : Bool) : fF
      (fun t : ℝ => (fyg side ((32 * t : ℝ) : C32) : E)) (Icc 0 1) := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
      aa2 (a := (0 : ℝ)) (b := 1) zero_lt_one
    have hPL := rpC hd phi jw theta F0
      (aQb side) (beK side)
    have hPLK := hKs.symm ▸ hPL
    have hcomp := hPLK.aQN K hK hF
    rw [hKs] at hcomp
    apply hcomp.congr
    intro t _
    change F _ = (gamma side (scale ((32 * t : ℝ) : C32)) : E)
    rw [kN, jg]
  let radial : C(T, C32) := ⟨fun x => scale.symm
    ((dhR phi theta (Set.inclusion hS (aHC x))).2), by fun_prop⟩
  have ads (side : Bool) (z : C32) :
      radial ⟨fyg side z, gc8 side (fyg side z).property⟩ = z := by
    let y : S := ⟨aU9 phi theta F0 (aQb side)
      (beK side) (scale z), hsource side (scale z)⟩
    have hy : aHC.symm y =
        ⟨fyg side z, gc8 side (fyg side z).property⟩ := by
      apply Subtype.ext
      exact (hHF y).trans (kN side (scale z)).symm
    have hv : aHC ⟨fyg side z, gc8 side (fyg side z).property⟩ = y := by
      rw [← hy, aHC.apply_symm_apply]
    change scale.symm ((dhR phi theta
      (Set.inclusion hS (aHC _))).2) = z
    rw [hv]
    change scale.symm ((dhR phi theta
      (aU9 phi theta F0 (aQb side)
        (beK side) (scale z))).2) = z
    rw [m7Q, scale.symm_apply_apply]
  obtain ⟨A, hA, hAv⟩ := dO.mTo
    a ha rim gc8 fyg p8 lW radial ads
  refine ⟨A, hA, ?_⟩
  intro side z
  exact (hAv side z).trans (kN side (scale z))
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
variable {E ι : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
noncomputable def e4V
    (phi : C(H0, H0)) (J : SimplicialComplex ℝ E) {r : ℝ} (hr : 0 < r)
    (c : E × ℝ → X0) {e : ι → Qa X0 V3}
    (hc : e5 e c (J.space ×ˢ Icc (-r) r)) :
    C(J.space, C0 × C0) :=
  ⟨fun x => (Q0 (q5 phi (c (x, 0)))).1,
    continuous_fst.comp ((Q0).continuous.comp ((q5 phi).continuous.comp
      (hc.continuousOn.comp_continuous
        (continuous_subtype_val.prodMk continuous_const)
        (fun x => ⟨x.property, by constructor <;> linarith⟩))))⟩
open Classical in
noncomputable def cM1
    (J : SimplicialComplex ℝ E) (g : C(J.space, C0 × C0)) (theta : C0) : E → X0 :=
  fun x => if h : x ∈ J.space then (Q0).symm (g ⟨x, h⟩, theta) else (Q0).symm (0, theta)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
structure fyj (T : aoJ e R j) where
  map : Finset (T.index → ℝ × V3) → ℝ → (T.index → ℝ × V3)
  afd : ∀ s ∈ (T.marked 2).faces, s.card = 3 →
    fF (map s) I
  injective : ∀ s ∈ (T.marked 2).faces, s.card = 3 → InjOn (map s) I
  image_eq : ∀ s ∈ (T.marked 2).faces, s.card = 3 → map s '' I = T.ad3 s
  central : ∀ s ∈ (T.marked 2).faces, s.card = 3 → map s 0 = s.centroid ℝ id
  rim : ∀ s ∈ (T.marked 2).faces, s.card = 3 → ∀ r ∈ I,
    map s r ∈ T.ak6 s ↔ r ∈ ({-1, 1} : Set ℝ)
  positive : ∀ s ∈ (T.marked 2).faces, s.card = 3 →
    ∀ p : (T.marked 2).vertices, (p : T.index → ℝ × V3) ∈ s → ∀ r ∈ I,
      0 ≤ T.height p (map s r) ↔ 0 ≤ r
  negative : ∀ s ∈ (T.marked 2).faces, s.card = 3 →
    ∀ p : (T.marked 2).vertices, (p : T.index → ℝ × V3) ∈ s → ∀ r ∈ I,
      T.height p (map s r) ≤ 0 ↔ r ≤ 0
theorem aoJ.iWt [T2Space X]
    (T : aoJ e R j) : Nonempty (fyj T) := by
  classical
  let S := {s : Finset (T.index → ℝ × V3) // s ∈ (T.marked 2).faces ∧ s.card = 3}
  choose F hF hi him h0 lW hpos hneg using
    fun s : S => T.iWu s.property.1 s.property.2
  let f : Finset (T.index → ℝ × V3) → ℝ → (T.index → ℝ × V3) := fun s =>
    if h : s ∈ (T.marked 2).faces ∧ s.card = 3 then F ⟨s, h⟩ else fun _ => 0
  have hval (s : S) : f s = F s := by
    simp only [f, dif_pos s.property]
    rfl
  refine ⟨⟨f, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact hF ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact hi ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact him ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact h0 ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact lW ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact hpos ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact hneg ⟨s, hs, hc⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.cdw
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
open Classical in
theorem acBC {ι κ : Type*}
    (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 4 * 16)
    (he0 : j3 e ((rG phi) ⁻¹'
      AddCircle.nV (4 * 16) a b))
    (boM : frontier ((rG phi) ⁻¹'
      AddCircle.nV (4 * 16) a b) =
      (rG phi) ⁻¹' {(a : C0), (b : C0)}) :
        let f := q5 phi
        let Q := afz.trans ahg
        let q := rG phi
        let R := q ⁻¹' AddCircle.nV (4 * 16) a b
        let S := q ⁻¹' {(a : C0), (b : C0)}
        IsCompact (q ⁻¹' {(a : C0)}) ∧ (q ⁻¹' {(a : C0)}).Nonempty ∧
        IsCompact (q ⁻¹' {(b : C0)}) ∧ (q ⁻¹' {(b : C0)}).Nonempty ∧
        Disjoint (q ⁻¹' {(a : C0)}) (q ⁻¹' {(b : C0)}) ∧
        IsCompact R ∧ j3 e R ∧ frontier R = S ∧
        IsCompact (interior R)ᶜ ∧ j3 e (interior R)ᶜ ∧
        frontier (interior R)ᶜ = S ∧
        (interior R).Nonempty ∧ (interior (interior R)ᶜ).Nonempty ∧
        ∃ eta : ℝ, 0 < eta ∧ 0 < a - 2 * eta ∧
          a + 2 * eta < b - 2 * eta ∧ b + 2 * eta < 4 * 16 ∧
          ∀ U0 : Set X0, IsOpen U0 → S ⊆ U0 →
            ∃ (s : Finset R) (L : SimplicialComplex ℝ (s → ℝ × V3))
              (HB : L.space ≃ₜ frontier R) (c : (s → ℝ × V3) × ℝ → X0),
              L.faces.Finite ∧
              e5 e c (L.space ×ˢ Icc (-1 : ℝ) 1) ∧
              Topology.IsEmbedding
                (fun z : (L.space ×ˢ Icc (-1 : ℝ) 1 : Set ((s → ℝ × V3) × ℝ)) => c z) ∧
              (∀ x : L.space, c ((x : s → ℝ × V3), 0) = HB x) ∧
              (∀ z : (L.space ×ˢ Icc (-1 : ℝ) 1 : Set ((s → ℝ × V3) × ℝ)),
                (c z ∈ frontier R ↔ (z : (s → ℝ × V3) × ℝ).2 = 0) ∧
                (c z ∈ R ↔ 0 ≤ (z : (s → ℝ × V3) × ℝ).2) ∧
                (c z ∈ (interior R)ᶜ ↔ (z : (s → ℝ × V3) × ℝ).2 ≤ 0)) ∧
              ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 / 2 ∧
                MapsTo c (L.space ×ˢ Icc (-delta) delta) U0 ∧
                MapsTo (fun z => q (c z)) (L.space ×ˢ Icc (-delta) delta)
                  (AddCircle.bw6 (4 * 16) (a - eta) (a + eta) ∪
                    AddCircle.bw6 (4 * 16) (b - eta) (b + eta)) ∧
                (∀ eps : ℝ, 0 < eps → eps ≤ delta →
                  IsOpen (c '' (L.space ×ˢ Ioo (-eps) eps))) ∧
                ∃ v : (s → ℝ × V3) × ℝ → ℝ,
                  ContinuousOn v (L.space ×ˢ Icc (-delta) delta) ∧
                  (∀ z ∈ L.space ×ˢ Icc (-delta) delta, (v z : C0) = q (c z)) ∧
                  (∀ z ∈ L.space ×ˢ Icc (-delta) delta, v z ∈ Ioo (0 : ℝ) (4 * 16)) ∧
                  (∀ x ∈ L.space, q (c (x, 0)) ∈ ({(a : C0), (b : C0)} : Set C0)) ∧
                  (∀ x ∈ L.space,
                    (q (c (x, 0)) = (a : C0) → ∀ t ∈ Icc (-delta) delta,
                      |v (x, t) - a| < eta ∧ (v (x, t) = a ↔ t = 0) ∧
                      (a ≤ v (x, t) ↔ 0 ≤ t) ∧ (a < v (x, t) ↔ 0 < t) ∧
                      (v (x, t) < a ↔ t < 0)) ∧
                    (q (c (x, 0)) = (b : C0) → ∀ t ∈ Icc (-delta) delta,
                      |v (x, t) - b| < eta ∧ (v (x, t) = b ↔ t = 0) ∧
                      (v (x, t) ≤ b ↔ 0 ≤ t) ∧ (v (x, t) < b ↔ 0 < t) ∧
                      (b < v (x, t) ↔ t < 0))) ∧
                  ∃ r : ℝ, 0 < r ∧ 2 * r < delta ∧ r < eta / 4 ∧
                    ∃ (D : C(unitInterval × X0, X0)) (w : C(unitInterval × X0, ℝ))
                      (G : C(unitInterval × X0, X0)),
                      (∀ y : X0, D (0, y) = y) ∧
                      (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                        z ∈ L.space ×ˢ Icc (-delta) delta →
                        D (t, c z) = c (z.1, aH4.move r t z.2)) ∧
                      (∀ (t : unitInterval) (y : X0),
                        y ∉ c '' (L.space ×ˢ Ioo (-(2 * r)) (2 * r)) → D (t, y) = y) ∧
                      (∀ (t : unitInterval) (y : X0), y ∈ S → D (t, y) = y) ∧
                      (∀ (t : unitInterval) (y : X0), y ∉ U0 → D (t, y) = y) ∧
                      (∀ (t : unitInterval) (x : s → ℝ × V3), x ∈ L.space →
                        D (t, c (x, 0)) = c (x, 0)) ∧
                      (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                        z ∈ L.space ×ˢ ({-delta, delta} : Set ℝ) → D (t, c z) = c z) ∧
                      (∀ z : (s → ℝ × V3) × ℝ, z ∈ L.space ×ˢ Icc (-r) r →
                        D (1, c z) = c (z.1, 0)) ∧
                      (∀ y : X0, w (0, y) = 0) ∧
                      (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                        z ∈ L.space ×ˢ Icc (-delta) delta →
                        w (t, c z) = (t : ℝ) *
                          (if q (c (z.1, 0)) = (a : C0) then 1 else -1) *
                            aH4.displacement r z.2) ∧
                      (∀ (t : unitInterval) (y : X0),
                        y ∉ c '' (L.space ×ˢ Ioo (-(2 * r)) (2 * r)) → w (t, y) = 0) ∧
                      (∀ (t : unitInterval) (y : X0), y ∈ S → w (t, y) = 0) ∧
                      (∀ (t : unitInterval) (y : X0), y ∉ U0 → w (t, y) = 0) ∧
                      (∀ (t : unitInterval) (x : s → ℝ × V3), x ∈ L.space →
                        w (t, c (x, 0)) = 0) ∧
                      (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                        z ∈ L.space ×ˢ ({-delta, delta} : Set ℝ) → w (t, c z) = 0) ∧
                      (∀ (t : unitInterval) (y : X0), |w (t, y)| ≤ r) ∧
                      (∀ z : (s → ℝ × V3) × ℝ, z ∈ L.space ×ˢ Icc (-r) r →
                        (q (c (z.1, 0)) = (a : C0) → w (1, c z) = z.2) ∧
                        (q (c (z.1, 0)) = (b : C0) → w (1, c z) = -z.2)) ∧
                      (∀ (t : unitInterval) (y : X0),
                        G (t, y) = bzv (w (t, y), f (D (t, y)))) ∧
                      (∀ y : X0, G (0, y) = f y) ∧
                      (∀ (t : unitInterval) (y : X0), y ∈ S → G (t, y) = f y) ∧
                      (∀ (t : unitInterval) (y : X0), y ∉ U0 → G (t, y) = f y) ∧
                      (∀ (t : unitInterval) (y : X0),
                        y ∉ c '' (L.space ×ˢ Ioo (-(2 * r)) (2 * r)) → G (t, y) = f y) ∧
                      (∀ z : (s → ℝ × V3) × ℝ, z ∈ L.space ×ˢ Icc (-r) r →
                        Q (G (1, c z)) = ((Q (f (c (z.1, 0)))).1,
                          q (c (z.1, 0)) +
                            (((if q (c (z.1, 0)) = (a : C0) then 1 else -1) * z.2 : ℝ) : C0))) ∧
                      (∀ t : unitInterval,
                        (fun y => (Q (G (t, y))).2) ⁻¹' {(a : C0)} = q ⁻¹' {(a : C0)} ∧
                        (fun y => (Q (G (t, y))).2) ⁻¹' {(b : C0)} = q ⁻¹' {(b : C0)}) ∧
                      e5 d (fun z => G (1, c z))
                        (L.space ×ˢ Icc (-delta) delta) ∧
                      aa8 e d (bNH
                        ⟨fun y => G (1, y),
                          G.continuous.comp (continuous_const.prodMk continuous_id)⟩) ∧
                      ∃ rho : ℝ, 0 < rho ∧ rho < r ∧
                        (fun y => (Q (G (1, y))).2) ⁻¹'
                          (AddCircle.nV (4 * 16) (a - rho) (a + rho) ∪
                            AddCircle.nV (4 * 16) (b - rho) (b + rho)) ⊆
                          c '' (L.space ×ˢ Ioo (-r) r) ∧
                        (fun y => (Q (G (1, y))).2) ⁻¹'
                            AddCircle.nV (4 * 16) (a - rho) (a + rho) =
                          c '' ({x : s → ℝ × V3 | x ∈ L.space ∧ q (c (x, 0)) = (a : C0)} ×ˢ
                            Icc (-rho) rho) ∧
                        (fun y => (Q (G (1, y))).2) ⁻¹'
                            AddCircle.nV (4 * 16) (b - rho) (b + rho) =
                          c '' ({x : s → ℝ × V3 | x ∈ L.space ∧ q (c (x, 0)) = (b : C0)} ×ˢ
                            Icc (-rho) rho) := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨hSa, hna, hSb, hnb,
    hdisjoint, hR, he, cW, aec, bNG, bTn,
    hne, bzw, eta, jh, din, csp, aam, acg⟩ :=
    acBs e d hd phi jw F a b ha hab hb he0 boM
  refine ⟨hSa, hna, hSb, hnb,
    hdisjoint, hR, he, cW, aec, bNG, bTn,
    hne, bzw, eta, jh, din, csp, aam, ?_⟩
  intro U0 hU0 dJF
  obtain ⟨s, L, HB, c, hL, hc, hi, hbase, hmarks,
    delta, hdelta, ct0, hcU, hcA, hopen,
    v, hvc, hval, p8, ae0, ajv,
    r, hr, oT, boA, D, w, G,
    asP, cFk, b2u, hDS, bDS, b7F, cXc, bIX,
    ara, cM9, aZh, hwS, b5C, cLD, cMH, a8M, cyn,
    bsS, aoQ, hGS, anQ, a7m, cBA, ao2, apA,
    rho, jD, bQk, hpre, duL, cWr⟩ := acg U0 hU0 dJF
  let g : C(X0, X0) := ⟨fun y => G (1, y),
    G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have ao4 : aa8 e d (bNH g) :=
    ab9R jw L hL hc hi hdelta
      (by linarith) oT (hopen delta hdelta le_rfl) g apA (a7m 1)
  exact ⟨s, L, HB, c, hL, hc, hi, hbase, hmarks,
    delta, hdelta, ct0, hcU, hcA, hopen,
    v, hvc, hval, p8, ae0, ajv,
    r, hr, oT, boA, D, w, G,
    asP, cFk, b2u, hDS, bDS, b7F, cXc, bIX,
    ara, cM9, aZh, hwS, b5C, cLD, cMH, a8M, cyn,
    bsS, aoQ, hGS, anQ, a7m, cBA, ao2, apA, ao4,
    rho, jD, bQk, hpre, duL, cWr⟩
end PoincareMT.aY.cdw
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
namespace PoincareMT.aY
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
noncomputable def a2h {X : Type*} [Qb X]
    (f : C(Ann, X)) (b : Bool) : C(Circle, X) :=
  f.comp ⟨dO.ab3 b, dO.b3t b⟩
end PoincareMT.aY
namespace Geometry.aaU
open PoincareMT.aY PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
variable {U M ι : Type*} [Qc U] [Qd ℝ U]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
structure bVl (t : Stage e S f r C)
    (R : Set M) (F : Bool → Set M) where
  map : P2 → t.Carrier
  original : C(Ann, R)
  bKi : ∀ x : Ann, (original x : M) = t.projection (map x)
  afd : e5 t.charts map Ann
  embedding : IsEmbedding (fun x : Ann => map x)
  proper : ∀ x : Ann, map x ∈ frontier (t.projection ⁻¹' R) ↔
    depth 8 (x : P2) = -1 ∨ depth 8 (x : P2) = 1
  mark : ∀ b z, t.projection (map (ab3 b z)) ∈ F b
  essential : ∀ b, ¬ (a2h original b).Nullhomotopic
theorem bVl.region
    {t : Stage e S f r C} {R : Set M} {F : Bool → Set M}
    (A : bVl t R F) :
    MapsTo A.map Ann (t.projection ⁻¹' R) := by
  intro x hx
  change t.projection (A.map x) ∈ R
  rw [← A.bKi ⟨x, hx⟩]
  exact (A.original ⟨x, hx⟩).property
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*} [Qc U] [Qd ℝ U]
  [Qc V] [Qd ℝ V] [FiniteDimensional ℝ V]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K₀ A₀ : SimplicialComplex ℝ V} {j : V → t.Carrier} {R wS : Set M}
namespace aLz
variable (D : aLz step K₀ A₀ j R wS)
theorem gVd
    {x y : V} (hx : x ∈ D.K.space) (hy : y ∈ D.K.space) (hne : x ≠ y)
    (hxy : D.projected x = D.projected y) (hex : D.projected x ∉ D.cw7)
    (W : Set s.Carrier) (hW : IsOpen W) (hxW : D.projected x ∈ W) :
    ∃ (w : a3z (step.projection ∘ step.inclusion))
      (T : Qa s.Carrier V3),
      ((D.endpoint x ∈ w.left.source ∧ D.endpoint y ∈ w.right.source) ∨
        (D.endpoint x ∈ w.right.source ∧ D.endpoint y ∈ w.left.source)) ∧
      D.projected x ∈ T.source ∧
      T.source ⊆ W ∩ (interior (s.projection ⁻¹' R) ∩ w.target) ∧
      T (D.projected x) = 0 ∧
      (∀ k, (s.charts k).symm.trans T ∈ jz V3) ∧
      (∀ k, (t.charts k).symm.trans (w.left.trans T) ∈ jz V3 ∧
        (t.charts k).symm.trans (w.right.trans T) ∈ jz V3) ∧
      (step.projection ∘ step.inclusion) ⁻¹' T.source =
        (w.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∪
          (w.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∧
      (∀ z ∈ T.source, z ∈ (step.projection ∘ step.inclusion) ''
        (D.endpoint '' D.K.space ∩ w.left.source) ↔ T z 0 = 0) ∧
      ∀ z ∈ T.source, z ∈ (step.projection ∘ step.inclusion) ''
        (D.endpoint '' D.K.space ∩ w.right.source) ↔ T z 1 = 0 := by
  classical
  obtain ⟨i, x', y', old, H, hswap, aGG, bzl, hi3, hk3, hxQ, hyB,
    agh, hpH, abfr, hH0, apQ, _hHiPL, iUj, iUk⟩ :=
    D.mWF hx hy hne hxy hex
  let p := step.projection ∘ step.inclusion
  let B := (D.bYW i)
  let a : D.K.faces := ⟨(D.order i).val, (D.order i).property⟩
  let b : D.K.faces := ⟨old.val, (D.eCL i.val).1 old.property⟩
  have ax7 := D.K.convexHull_subset_space a.property (intrinsicInterior_subset aGG)
  have dRJ := D.K.convexHull_subset_space b.property (intrinsicInterior_subset bzl)
  have brx : D.projected x' = D.projected x := by
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hxy.symm
  have bOe : D.projected y' = D.projected x := by
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxy.symm
    · rfl
  have hneq : x' ≠ y' := by
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact hne.symm
  have hinj : InjOn D.endpoint D.K.space := by
    intro z hz v hv hzv
    exact congrArg Subtype.val ((D.states D.length).embedding.injective
      (a₁ := ⟨z, hz⟩) (a₂ := ⟨v, hv⟩) hzv)
  obtain ⟨w, hxw, hyw⟩ := step.dt3.eCO
    (fun z ↦ (step.cc7 z).1)
    (fun z ↦ (step.cc7 z).2)
    (brx.trans bOe.symm) (fun h ↦ hneq (hinj ax7 dRJ h))
  have hmax {c : Finset V} (hc3 : c.card = 3) :
      ∀ d ∈ D.K.faces, c ⊆ d → d = c := by
    intro d hd hcd
    exact (Finset.eq_of_subset_of_card_le hcd (by
      have h := D.fyN _ hd
      omega)).symm
  obtain ⟨V₀, hV₀, hxV₀, mWK, hVL⟩ :=
    D.K.rBC D.a9B
      (D.states D.length).embedding w.left w.aU2 a.property (hmax hi3) aGG hxw
  obtain ⟨V₁, hV₁, mWL, abfs, hVR⟩ :=
    D.K.rBC D.a9B
      (D.states D.length).embedding w.right w.arF b.property (hmax hk3) bzl hyw
  have hxV : D.projected x ∈ V₀ := brx ▸ hxV₀
  have hyV : D.projected x ∈ V₁ := bOe ▸ mWL
  let N := W ∩ (interior (s.projection ⁻¹' R) ∩ (V₀ ∩ V₁))
  have hN : IsOpen N := hW.inter (isOpen_interior.inter (hV₀.inter hV₁))
  have hxN : D.projected x ∈ N := ⟨hxW, D.rBD hx hy hne hxy hex, hxV, hyV⟩
  let coord := H.trans cVP.toHomeomorph.toOpenPartialHomeomorph
  let T := (B.trans coord).restrOpen N hN
  have hxB : D.projected x ∈ B.source := bOe ▸ hyB
  have beQ : B (D.projected x) = (D.b3o i) (D.endpoint x') :=
    (congrArg B bOe).symm.trans agh.symm
  have hxT : D.projected x ∈ T.source :=
    ⟨⟨hxB, beQ.symm ▸ hpH, mem_univ _⟩, hxN⟩
  have hTw : T.source ⊆ w.target := by
    intro z hz
    exact w.dIL.subset (mWK hz.2.2.2.1)
  have aw1 (k : s.Index) : (s.charts k).symm.trans T ∈ jz V3 := by
    have jU := (adV
      cVP.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp apQ
    have hcomp := jU.comp (D.gTI i k).1
    apply (amL _).mpr
    exact hcomp.mono ((s.charts k).symm.trans T).open_source
      (fun z hz ↦ ⟨⟨hz.1, hz.2.1.1⟩, hz.2.1.2⟩)
  have aDj : a.val ≠ b.val := by
    intro hab
    have mWM : y' ∈ convexHull ℝ (a.val : Set V) :=
      hab.symm ▸ intrinsicInterior_subset bzl
    have hcell : InjOn D.projected (convexHull ℝ (a.val : Set V)) := by
      simpa only [projected, endpoint, ← D.dYI] using D.khq a
    exact hneq (hcell (intrinsicInterior_subset aGG) mWM (brx.trans bOe.symm))
  have hno (c d : D.K.faces) (hc3 : c.val.card = 3) (hd3 : d.val.card = 3)
      (hcd : c.val ≠ d.val) {q : V}
      (hqc : q ∈ convexHull ℝ (c.val : Set V))
      (hqd : q ∈ intrinsicInterior ℝ (convexHull ℝ (d.val : Set V))) : False := by
    have hsub := D.K.aIr d.property c.property hqd hqc
    exact hcd ((Finset.eq_of_subset_of_card_le hsub (by omega)).symm)
  have hleft (z : s.Carrier) (hz : z ∈ T.source) :
      z ∈ p '' (D.endpoint '' D.K.space ∩ w.left.source) ↔
        z ∈ D.projected '' convexHull ℝ (a.val : Set V) := by
    constructor
    · rintro ⟨_, ⟨⟨q, hq, rfl⟩, hqL⟩, hqz⟩
      exact ⟨q, intrinsicInterior_subset (hVL z hz.2.2.2.1 q
        hq hqL hqz), hqz⟩
    · rintro ⟨q, aRd, hqz⟩
      have aWh := D.K.convexHull_subset_space a.property aRd
      have hqK := aWh
      have dzr : D.endpoint q ∈ w.left.source ∪ w.right.source := by
        apply w.aS1.subset
        change D.projected q ∈ w.target
        exact hqz.symm ▸ hTw hz
      rcases dzr with hqL | hqR
      · exact ⟨D.endpoint q, ⟨mem_image_of_mem _ hqK, hqL⟩, hqz⟩
      · exact (hno a b hi3 hk3 aDj aRd
          (hVR z hz.2.2.2.2 q aWh hqR hqz)).elim
  have hright (z : s.Carrier) (hz : z ∈ T.source) :
      z ∈ p '' (D.endpoint '' D.K.space ∩ w.right.source) ↔
        z ∈ D.projected '' convexHull ℝ (b.val : Set V) := by
    constructor
    · rintro ⟨_, ⟨⟨q, hq, rfl⟩, hqR⟩, hqz⟩
      exact ⟨q, intrinsicInterior_subset (hVR z hz.2.2.2.2 q
        hq hqR hqz), hqz⟩
    · rintro ⟨q, aRd, hqz⟩
      have aWh := D.K.convexHull_subset_space b.property aRd
      have hqK := aWh
      have dzr : D.endpoint q ∈ w.left.source ∪ w.right.source := by
        apply w.aS1.subset
        change D.projected q ∈ w.target
        exact hqz.symm ▸ hTw hz
      rcases dzr with hqL | hqR
      · exact (hno b a hk3 hi3 aDj.symm aRd
          (hVL z hz.2.2.2.1 q aWh hqL hqz)).elim
      · exact ⟨D.endpoint q, ⟨mem_image_of_mem _ hqK, hqR⟩, hqz⟩
  have apV (c : Finset V) (z : s.Carrier) (hz : z ∈ B.source) :
      z ∈ D.projected '' convexHull ℝ (c : Set V) ↔
        B z ∈ B '' (D.projected '' convexHull ℝ (c : Set V) ∩ B.source) := by
    constructor
    · intro hzc
      exact mem_image_of_mem B ⟨hzc, hz⟩
    · rintro ⟨v, ⟨hvc, hvB⟩, hvz⟩
      exact B.injOn hvB hz hvz ▸ hvc
  refine ⟨w, T, ?_, hxT, fun z hz ↦ ⟨hz.2.1, hz.2.2.1, hTw hz⟩,
    ?_, aw1, ?_, ?_, ?_, ?_⟩
  · rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hxw, hyw⟩
    · exact Or.inr ⟨hyw, hxw⟩
  · change cVP (H (B (D.projected x))) = 0
    rw [beQ, hH0]
    exact map_zero _
  · intro k
    exact ⟨step.dhl w.left (fun z _ ↦ congrFun w.aU2 z) T aw1 k,
      step.dhl w.right (fun z _ ↦ congrFun w.arF z) T aw1 k⟩
  · ext z
    constructor
    · intro hz
      rcases w.aS1.subset (hTw hz) with hl | hr
      · exact Or.inl ⟨hl, hz⟩
      · exact Or.inr ⟨hr, hz⟩
    · exact fun hz ↦ hz.elim And.right And.right
  · intro z hz
    exact (hleft z hz).trans ((apV a.val z hz.1.1).trans
      (iUj (B z) hz.1.2.1))
  · intro z hz
    exact (hright z hz).trans ((apV b.val z hz.1.1).trans
      (iUk (B z) hz.1.2.1))
end aLz
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "A" => (ℝ × ℝ)
variable {U M ι : Type*} [Qc U] [Qd ℝ U]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
variable {K : SimplicialComplex ℝ A} {j : A → t.Carrier} {R : Set M}
theorem Step.acxK
    (step : Step s t) (hK : K.faces.Finite)
    (hj : e5 t.charts j K.space)
    (hji : IsEmbedding (fun x : K.space => j x))
    (kZ : ∀ x ∈ K.space,
      j x ∈ frontier (t.projection ⁻¹' R) ↔ x ∈ frontier K.space)
    (a b : K.space) (hab : a ≠ b) (hpair : (step.projection ∘ step.inclusion ∘ j) a = (step.projection ∘ step.inclusion ∘ j) b)
    (aRV : (step.projection ∘ step.inclusion ∘ j) a ∈ interior (s.projection ⁻¹' R))
    {W : Set s.Carrier} (hW : IsOpen W) (haW : (step.projection ∘ step.inclusion ∘ j) a ∈ W) :
    ∃ (w : a3z (step.projection ∘ step.inclusion))
      (c : V3 ≃L[ℝ] C3) (Q : Qa s.Carrier V3),
      j a ∈ w.left.source ∧ j b ∈ w.right.source ∧
      (step.projection ∘ step.inclusion ∘ j) a ∈ Q.source ∧ Q ((step.projection ∘ step.inclusion ∘ j) a) = 0 ∧
      Q.source ⊆ W ∩ (interior (s.projection ⁻¹' R) ∩ w.target) ∧
      (∀ k, (s.charts k).symm.trans Q ∈ jz V3) ∧
      (∀ k, (t.charts k).symm.trans (w.left.trans Q) ∈ jz V3 ∧
        (t.charts k).symm.trans (w.right.trans Q) ∈ jz V3) ∧
      (step.projection ∘ step.inclusion) ⁻¹' Q.source =
        (w.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' Q.source) ∪
          (w.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' Q.source) ∧
      (∀ y ∈ Q.source, y ∈ (step.projection ∘ step.inclusion) ''
        (j '' K.space ∩ w.left.source) ↔ (c (Q y)).2 = 0) ∧
      ∀ J : SimplicialComplex ℝ V3, J.faces.Finite → J.space ⊆ Q.target →
        ∃ (P : SimplicialComplex ℝ V3) (g : V3 → A), P.faces.Finite ∧
          P.space = (w.right.trans Q) ''
            (j '' K.space ∩ (w.right.trans Q).source) ∩ J.space ∧
          fF g P.space ∧ InjOn g P.space ∧
          MapsTo g P.space K.space ∧
          (∀ z ∈ P.space, j (g z) ∈ (w.right.trans Q).source ∧
            (w.right.trans Q) (j (g z)) = z) ∧
          ∀ z ∈ K.space, j z ∈ (w.right.trans Q).source →
            (w.right.trans Q) (j z) ∈ J.space →
              g ((w.right.trans Q) (j z)) = z := by
  let p := step.projection ∘ step.inclusion
  have hp : Continuous p := step.projection.continuous.comp step.inclusion.continuous
  have acxL : (a : A) ∈ interior K.space := by
    by_contra hn
    have hf := (kZ a a.property).mpr ⟨subset_closure a.property, hn⟩
    rw [step.frontier_preimage R] at hf
    exact hf.2 aRV
  obtain ⟨w, hal, hbr⟩ := step.dt3.eCO
    (fun z ↦ (step.cc7 z).1)
    (fun z ↦ (step.cc7 z).2) hpair
    (fun h ↦ hab (hji.injective h))
  obtain ⟨k, hak⟩ := t.cover (j a)
  let V := w.left.source ∩ p ⁻¹' (W ∩ interior (s.projection ⁻¹' R))
  have hV : IsOpen V := w.left.open_source.inter
    ((hW.inter isOpen_interior).preimage hp)
  obtain ⟨H, haH, hHV, _, hHz, adH, apQ⟩ :=
    acxM K hK hj
      hji (t.charts k) (fun l ↦ t.compatible l k)
      a acxL hak hV ⟨hal, haW, aRV⟩
  let c : V3 ≃L[ℝ] C3 := ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  let T := H.trans c.symm.toHomeomorph.toOpenPartialHomeomorph
  have aw1 (l : t.Index) : (t.charts l).symm.trans T ∈ jz V3 := by
    apply (amL _).mpr
    have h := (adV c.symm.toContinuousLinearMap.toContinuousAffineMap
      isOpen_univ).comp (apQ l).1
    exact h.mono ((t.charts l).symm.trans T).open_source
      (fun z hz ↦ ⟨⟨hz.1, hz.2.1⟩, mem_univ _⟩)
  let Q := w.left.symm.trans T
  have hleft (x : t.Carrier) (hx : x ∈ w.left.source) : w.left.symm (p x) = x :=
    (congrArg w.left.symm (congrFun w.aU2 x)).symm.trans (w.left.left_inv hx)
  have r8 (y : s.Carrier) (hy : y ∈ w.left.target) : p (w.left.symm y) = y :=
    (congrFun w.aU2 (w.left.symm y)).symm.trans (w.left.right_inv hy)
  have haQ : (step.projection ∘ step.inclusion ∘ j) a ∈ Q.source := by
    refine ⟨?_, ?_⟩
    · change (step.projection ∘ step.inclusion) (j a) ∈ w.left.target
      exact (congrFun w.aU2 (j a)) ▸ w.left.map_source hal
    · change w.left.symm (p (j a)) ∈ T.source
      rw [hleft _ hal]
      exact ⟨haH, mem_univ _⟩
  have hQW : Q.source ⊆ W ∩ (interior (s.projection ⁻¹' R) ∩ w.target) := by
    intro y hy
    have h := (hHV hy.2.1).1.2
    change p (w.left.symm y) ∈ W ∩ interior (s.projection ⁻¹' R) at h
    rw [r8 y hy.1] at h
    exact ⟨h.1, h.2, w.dIL.subset hy.1⟩
  have akn (l : s.Index) : (s.charts l).symm.trans Q ∈ jz V3 :=
    (kkb step) w.left (fun z _ ↦ congrFun w.aU2 z) T k
      (fun _ hz ↦ (hHV hz.1).2) (aw1 k) l
  have ajQ (l : t.Index) :
      (t.charts l).symm.trans (w.left.trans Q) ∈ jz V3 ∧
      (t.charts l).symm.trans (w.right.trans Q) ∈ jz V3 :=
    ⟨step.dhl w.left (fun z _ ↦ congrFun w.aU2 z) Q akn l,
      step.dhl w.right (fun z _ ↦ congrFun w.arF z) Q akn l⟩
  refine ⟨w, c, Q, hal, hbr, haQ, ?_, hQW, akn, ajQ, ?_, ?_, ?_⟩
  · change c.symm (H (w.left.symm (p (j a)))) = 0
    rw [hleft _ hal, hHz, map_zero]
  · ext x
    constructor
    · intro hx
      rcases w.aS1.subset (hQW hx).2.2 with hl | hr
      · exact Or.inl ⟨hl, hx⟩
      · exact Or.inr ⟨hr, hx⟩
    · exact fun hx ↦ hx.elim And.right And.right
  · intro y hy
    have hmem : y ∈ p '' (j '' K.space ∩ w.left.source) ↔
        w.left.symm y ∈ j '' K.space := by
      constructor
      · rintro ⟨x, ⟨hxK, hxL⟩, rfl⟩
        rwa [hleft _ hxL]
      · intro hx
        exact ⟨w.left.symm y, ⟨hx, w.left.map_target hy.1⟩, r8 _ hy.1⟩
    have hc : c (Q y) = H (w.left.symm y) := c.apply_symm_apply _
    rw [hc]
    exact hmem.trans (adH _ hy.2.1)
  · intro J hJ hJQ
    have eig : J.space ⊆ (w.right.trans Q).target := by
      intro z hz
      refine ⟨hJQ hz, ?_⟩
      change Q.symm z ∈ w.right.target
      rw [w.bG6]
      exact (hQW (Q.map_target (hJQ hz))).2.2
    obtain ⟨P, g, hP, hPs, hg, hgK, hright, hvalue⟩ :=
      hj.egd K hK
        (fun x hx y hy hxy ↦ congrArg Subtype.val (hji.injective
          (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy))
        (w.right.trans Q) (fun l ↦ (ajQ l).2) J hJ eig
    refine ⟨P, g, hP, hPs, hg, ?_, hgK, hright, hvalue⟩
    intro z hz v hv hgv
    exact (hright z hz).2.symm.trans ((congrArg ((w.right.trans Q) ∘ j) hgv).trans
      (hright v hv).2)
end Geometry.aaU
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem acsb
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qh E] [Qb X] [T2Space X]
    {e : ι → Qa X V3}
    (Source : SimplicialComplex ℝ (ℝ × ℝ)) (axH : Source.faces.Finite)
    {f : (ℝ × ℝ) → X} (hf : e5 e f Source.space)
    (hfi : InjOn f Source.space)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hgc : Qg g K.space) (hgi : InjOn g K.space)
    (hSV : Disjoint (f '' Source.space) (g '' K.vertices))
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (alO : ∀ a ∈ K.faces, a ⊆ s → a.card = 2 →
      (f '' Source.space ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (k9 : ∀ a ∈ K.faces, a ⊆ s → a.card = 2 →
      apP e (f '' Source.space) K g a)
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (hinterior : ∀ x ∈ Source.space, f x ∈ Q.source → x ∈ interior Source.space)
    (A : E →ᴬ[ℝ] V3) (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E))) :
    ∃ (dQ : X ≃ₜ X) (W : Set X),
      IsOpen W ∧ EqOn dQ id W ∧ EqOn dQ id Q.sourceᶜ ∧
      (∀ a ∈ K.faces, a.card ≤ 3 → a ≠ s → g '' convexHull ℝ (a : Set E) ⊆ W) ∧
      (∀ i j, (e i).symm.trans (dQ.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (dQ.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      eBP Q (dQ '' (f '' Source.space))
        (g '' convexHull ℝ (s : Set E)) (convexHull ℝ (A '' (s : Set E))) := by
  obtain ⟨J, P, P₀, H, M, G, dQ, W, hJ, _, hTJ, hJQ, _, _, _, _, _, _, hMJ, _, _,
      hG, hGs, hGc, aar, _, hout, hPL, nfe, oL, hW, _, c4E,
      hfix, hagree, _, hdegree, mD⟩ :=
    acr5 Source axH hf hfi rfl
      he K hK g hgc hgi hSV hs hs3 alO k9 Q hQ hinterior A hmap hA
      (D := ∅) isClosed_empty (disjoint_empty _) zero_lt_one
  have hGQ : G.space ⊆ Q.target := fun _ hx => hJQ (hMJ (hGs.subset hx).1)
  have hGt : G.space ⊆ convexHull ℝ (A '' (s : Set E)) :=
    fun _ hx => (hGs.subset hx).2
  have cLK : ∀ a ∈ K.faces, a ⊆ s → a.card = 2 →
      g '' convexHull ℝ (a : Set E) ⊆ W := by
    intro a ha _ ha2
    exact c4E a ha (by omega) (fun h => by rw [h, hs3] at ha2; omega)
  have cW5 : ∀ y ∈ f '' Source.space, ∃ i, y ∈ (e i).source := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨i, P, V, _, _, _, hxV, hVP, hPe, _⟩ := hf.coordinates ⟨x, hx⟩
    exact ⟨i, hPe (hVP (mem_image_of_mem Subtype.val hxV))⟩
  have fq := acsf cW5 K g hgi hSV
    hs hs3 k9 Q hQ A hmap hA
    G hG hGQ hGt dQ hW cLK hagree aar
  have hfinite := qN9 K g hgi hs hs3 (f '' Source.space)
    alO Q A hmap hA G dQ cLK hagree aar
  refine ⟨dQ, W, hW, hfix, ?_, c4E, hPL, nfe,
    G, hG, subset_inter hGt hGQ, hGc, aar,
    fun v hv => hdegree v v.property hv, fq, hfinite, ?_⟩
  · intro x hx
    apply hout
    rintro ⟨y, hy, rfl⟩
    exact hx (Q.map_target (hJQ hy))
  · rintro w ⟨hwG, hwt⟩ O hO hwO
    obtain ⟨B, hwB, hBO, hBw, hB, hBi, hBS, hBT⟩ :=
      mD w ⟨(hGs.subset hwG).1, hwt⟩ (O ∩ interior J.space)
        (hO.inter isOpen_interior) ⟨hwO, hTJ (intrinsicInterior_subset hwt)⟩
    refine ⟨B, hwB, hBO.trans inter_subset_left, hBw, hB, hBi, ?_, hBT⟩
    intro x hx
    exact (oL x (interior_subset (hBO hx).2)).trans (hBS x hx)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem eBP.acro
    {E X : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X] [T2Space X]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {g : E → X} (hgc : Qg g K.space) (hgi : InjOn g K.space)
    {s : Finset E} (hs : s ∈ K.faces)
    (hmax : ∀ t ∈ K.faces, s ⊆ t → t = s)
    (Q : Qa X V3) (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    {S : Set X}
    (arx : eBP Q S (g '' convexHull ℝ (s : Set E))
      (convexHull ℝ (A '' (s : Set E))))
    {x : E} (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hgx : g x ∈ S)
    {O : Set V3} (hO : IsOpen O) (xQ : Q (g x) ∈ O) :
    ∃ B : Qa V3 C3,
      Q (g x) ∈ B.source ∧ B.source ⊆ O ∩ Q.target ∧ B (Q (g x)) = 0 ∧
      k7 B B.source ∧
      k7 B.symm B.target ∧
      (∀ z ∈ B.source, Q.symm z ∈ S ↔ (B z).2 = 0) ∧
      ∀ z ∈ B.source, Q.symm z ∈ g '' K.space ↔ (B z).1.1 = 0 := by
  obtain ⟨W, hW, hxW, oL⟩ :=
    K.acrk hK hgc hgi hs hmax hx
  obtain ⟨G, hG, cgl, hGcard, aar, hGi, hGb, afBu, mD⟩ := arx
  have hxQ : g x ∈ Q.source := hmap (intrinsicInterior_subset hx)
  have hAi : InjOn A (convexHull ℝ (s : Set E)) := by
    intro a ha b hb hab
    exact hgi (K.convexHull_subset_space hs ha) (K.convexHull_subset_space hs hb)
      (Q.injOn (hmap ha) (hmap hb) ((hA ha).trans (hab.trans (hA hb).symm)))
  have hspan := A.toAffineMap.bYI
    (convex_convexHull ℝ _) (K.nonempty_of_mem_faces hs).to_set.convexHull hAi
  have jU : Q (g x) ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) := by
    rw [show Q (g x) = A x from hA (intrinsicInterior_subset hx)]
    have himage := A.toAffineMap.image_convexHull (s : Set E)
    change A x ∈ intrinsicInterior ℝ (convexHull ℝ (A.toAffineMap '' (s : Set E)))
    rw [← himage, A.toAffineMap.rz3 _ hspan]
    exact mem_image_of_mem A.toAffineMap hx
  have hxG : Q (g x) ∈ G.space := by
    have hp : g x ∈ Q.symm '' G.space :=
      aar.symm.subset ⟨hgx, x, intrinsicInterior_subset hx, rfl⟩
    obtain ⟨z, hz, heq⟩ := hp
    rw [← heq, Q.right_inv (cgl hz).2]
    exact hz
  let V := O ∩ (Q.target ∩ Q.symm ⁻¹' W)
  have hV : IsOpen V := hO.inter (Q.symm.isOpen_inter_preimage hW)
  have hxV : Q (g x) ∈ V := by
    refine ⟨xQ, Q.map_source hxQ, ?_⟩
    simpa only [mem_preimage, Q.left_inv hxQ] using hxW
  obtain ⟨B, hxB, hBV, aQp, aXD, aVs, hS, hT⟩ :=
    mD (Q (g x)) ⟨hxG, jU⟩ V hV hxV
  have himage : Q '' (g '' convexHull ℝ (s : Set E)) =
      convexHull ℝ (A '' (s : Set E)) := by
    rw [image_image]
    calc
      (Q ∘ g) '' convexHull ℝ (s : Set E) = A '' convexHull ℝ (s : Set E) :=
        image_congr hA
      _ = convexHull ℝ (A '' (s : Set E)) := A.toAffineMap.image_convexHull _
  refine ⟨B, hxB, fun z hz => ⟨(hBV hz).1, (hBV hz).2.1⟩,
    aQp, aXD, aVs, hS, ?_⟩
  intro z hz
  have hzQ := (hBV hz).2.1
  rw [oL (Q.symm z) (hBV hz).2.2]
  have heq : Q.symm z ∈ g '' convexHull ℝ (s : Set E) ↔
      z ∈ convexHull ℝ (A '' (s : Set E)) := by
    rw [← himage]
    constructor
    · intro e1O
      exact ⟨Q.symm z, e1O, Q.right_inv hzQ⟩
    · rintro ⟨y, ⟨u, hu, rfl⟩, heq⟩
      exact ⟨u, hu, (Q.left_inv (hmap hu)).symm.trans (congrArg Q.symm heq)⟩
  exact heq.trans (hT z hz)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
open PoincareMT.aY.dO PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
theorem aciM {X : Type*} [Qb X] {x : X}
    (alpha : Path x x) (n : ℕ) : range (cW0 alpha n) ⊆ range alpha := by
  induction n with
  | zero =>
    rw [cW0, Path.refl_range]
    exact singleton_subset_iff.mpr ⟨0, alpha.source⟩
  | succ n hn =>
    rw [cW0, Path.trans_range]
    exact union_subset Subset.rfl hn
theorem aciN
    {E₀ E₁ X ι : Type*} [Qb E₀] [Qb E₁]
    [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X} (he : j3 e R)
    (F : Bool → Set X) (hF : ∀ b, F b ⊆ frontier R)
    (aRc : ∀ b, IsOpen ((Subtype.val : frontier R → X) ⁻¹' F b))
    (hdis : Disjoint (F false) (F true))
    (i₀ : C(E₀, R)) (i₁ : C(E₁, R))
    (hi₁ : ∀ x, (i₁ x : X) ∈ F true)
    (e₀ : E₀) (e₁ : E₁) (k : Path (i₀ e₀) (i₁ e₁))
    (hc : (FundamentalGroup.map i₀ e₀).range.Commensurable
      (((FundamentalGroup.fundamentalGroupMulEquivOfPath k.symm).toMonoidHom).comp
        (FundamentalGroup.map i₁ e₁)).range)
    (alpha : Path e₀ e₀) (aal : ∀ t, (i₀ (alpha t) : X) ∈ F false) :
    ∃ n : ℕ, 0 < n ∧ ∃ (beta : Path e₁ e₁) (g : (V1 × V2) → X)
      (gamma bzi : ∀ b, C(Q2, F b)),
      e5 e g source ∧ MapsTo g source R ∧
      (∀ (b : Bool) (u : Q2), g (endpoint b, u) = (bzi b u : X)) ∧
      (∀ b, Nonempty ((gamma b).Homotopy (bzi b))) ∧
      (∀ s : unitInterval, (gamma false (acZ s) : X) =
        (i₀ (cW0 alpha n s) : X)) ∧
      (∀ s : unitInterval, (gamma true (acZ s) : X) = (i₁ (beta s) : X)) := by
  obtain ⟨n, hn, beta, f, hf₀, hf₁⟩ :=
    aciz i₀ i₁ e₀ e₁ k hc alpha
  let inc (b : Bool) : C(Q2, source) :=
    ⟨fun u => ⟨(endpoint b, u), sphere_subset_closedBall (aOb b), u.property⟩,
      (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩
  have rw4 (u : Q2) : inc false u = cylinder (0, u) := (cylinder_zero u).symm
  have rw5 (u : Q2) : inc true u = cylinder (1, u) := (q4L u).symm
  have hfF (b : Bool) (u : Q2) : (f (inc b u) : X) ∈ F b := by
    obtain ⟨s, rfl⟩ := f9b u
    cases b
    · rw [rw4, hf₀]
      obtain ⟨t, ht⟩ := aciM alpha n (mem_range_self s)
      rw [← ht]
      exact aal t
    · rw [rw5, hf₁]
      exact hi₁ _
  let gamma (b : Bool) : C(Q2, F b) :=
    ⟨fun u => ⟨f (inc b u), hfF b u⟩,
      (continuous_subtype_val.comp (f.continuous.comp (inc b).continuous)).subtype_mk _⟩
  obtain ⟨g, a, hg, hga, bzi, lW, hhom⟩ :=
    aciO he F hF aRc hdis f gamma (fun _ _ => rfl)
  refine ⟨n, hn, beta, g, gamma, bzi, hg, ?_, lW, hhom, ?_, ?_⟩
  · intro x hx
    rw [hga ⟨x, hx⟩]
    exact (a ⟨x, hx⟩).property
  · intro s
    change (f (inc false (acZ s)) : X) = _
    rw [rw4, hf₀]
  · intro s
    change (f (inc true (acZ s)) : X) = _
    rw [rw5, hf₁]
theorem accK
    {E₀ E₁ X ι : Type*} [Qb E₀] [Qb E₁]
    [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X} (he : j3 e R)
    (F : Bool → Set X) (hF : ∀ b, F b ⊆ frontier R)
    (aRc : ∀ b, IsOpen ((Subtype.val : frontier R → X) ⁻¹' F b))
    (hdis : Disjoint (F false) (F true))
    (i₀ : C(E₀, R)) (i₁ : C(E₁, R))
    (hi₁ : ∀ x, (i₁ x : X) ∈ F true)
    (e₀ : E₀) (e₁ : E₁) (k : Path (i₀ e₀) (i₁ e₁))
    (hc : (FundamentalGroup.map i₀ e₀).range.Commensurable
      (((FundamentalGroup.fundamentalGroupMulEquivOfPath k.symm).toMonoidHom).comp
        (FundamentalGroup.map i₁ e₁)).range)
    (hinj : Function.Injective (FundamentalGroup.map i₀ e₀))
    (alpha : Path e₀ e₀) (aal : ∀ t, (i₀ (alpha t) : X) ∈ F false)
    (ha : orderOf (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk alpha)) = 0) :
    ∃ (g : (V1 × V2) → X) (f : C(source, R)),
      e5 e g source ∧
      (∀ x : source, g x = (f x : X)) ∧
      (∀ (b : Bool) (u : Q2), g (endpoint b, u) ∈ F b) ∧
      (∀ b, ¬ (a8s f b).Nullhomotopic) ∧
      ∃ n : ℕ, 0 < n ∧ ∃ (beta : Path e₁ e₁) (gamma bzi : ∀ b, C(Q2, F b)),
        (∀ (b : Bool) (u : Q2), g (endpoint b, u) = (bzi b u : X)) ∧
        (∀ b, Nonempty ((gamma b).Homotopy (bzi b))) ∧
        (∀ s : unitInterval, (gamma false (acZ s) : X) =
          (i₀ (cW0 alpha n s) : X)) ∧
        (∀ s : unitInterval, (gamma true (acZ s) : X) = (i₁ (beta s) : X)) := by
  obtain ⟨n, hn, beta, g, gamma, bzi, hg, hgR, lW, hhom, hleft, hright⟩ :=
    aciN he F hF aRc hdis
      i₀ i₁ hi₁ e₀ e₁ k hc alpha aal
  let f : C(source, R) :=
    ⟨fun x => ⟨g x, hgR x.property⟩, hg.continuousOn.domRestrict.subtype_mk _⟩
  let inc (b : Bool) : C(F b, R) :=
    ContinuousMap.inclusion ((hF b).trans he.closed.frontier_subset)
  have abH : ¬ (a8s f false).Nullhomotopic := by
    have heq : (inc false).comp (bzi false) = a8s f false := by
      ext u
      exact (lW false u).symm
    rw [← heq]
    apply aciL i₀ e₀ hinj alpha ha n hn
      ((inc false).comp (gamma false)) ((inc false).comp (bzi false))
      (fun s => Subtype.ext (hleft s))
    exact (ContinuousMap.Homotopic.refl (inc false)).comp (hhom false)
  have anv (b : Bool) : ¬ (a8s f b).Nullhomotopic := by
    cases b
    · exact abH
    · rintro ⟨y, hy⟩
      exact abH ⟨y, ContinuousMap.Homotopic.trans ⟨aciE f⟩ hy⟩
  refine ⟨g, f, hg, fun _ => rfl, ?_, anv,
    n, hn, beta, gamma, bzi, lW, hhom, hleft, hright⟩
  intro b u
  rw [lW]
  exact (bzi b u).property
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
theorem iWH
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hcard : s.card = 2) (hsB : s ∈ (T.marked 1).faces) :
    ∃ F : ℝ → (T.index → ℝ × V3), fF F I ∧ InjOn F I ∧
      F '' I = T.ad3 s ∩ (T.marked 1).space ∧ F 0 = s.centroid ℝ id ∧
      (∀ p : (T.marked 2).vertices, (p : T.index → ℝ × V3) ∈ s → ∀ r ∈ I,
        0 ≤ T.height p (F r) ↔ 0 ≤ r) ∧
      ∀ p : (T.marked 2).vertices, (p : T.index → ℝ × V3) ∈ s → ∀ r ∈ I,
        T.height p (F r) ≤ 0 ↔ r ≤ 0 := by
  classical
  let : Fintype (T.marked 1).faces := (T.aDd 1).fintype
  obtain ⟨p0, hp0⟩ := (T.marked 2).nonempty_of_mem_faces hs
  let p : (T.marked 2).vertices := ⟨p0, (T.marked 2).ala hs hp0⟩
  have hps : (p : T.index → ℝ × V3) ∈ s := hp0
  have ah0 : (T.inverse p : X) ∈ frontier R :=
    (T.c50 (T.ambient.subset_space (T.arG 1 hsB) hps)).mpr
      ((T.marked 1).subset_space hsB hps)
  obtain ⟨f, hf, hfi, _, aeh⟩ := T.gWY p ah0
  obtain ⟨t, ht, u, hu, hst, hsu, htc, huc, htu, hpair, _⟩ :=
    T.rwh hs hsB hcard
  have hNF : T.ad3 s ∩ (T.marked 1).space =
      ((T.marked 1).m6 s).space := T.iWI s
  have hzero : (T.ad3 s ∩ (T.marked 1).space) ∩
      {x | T.height p x = 0} = {s.centroid ℝ id} := by
    rw [← T.duT hs hcard hsB]
    ext x
    constructor
    · intro hx
      exact ⟨⟨hx.1.1, (T.cpQ p hps hx.1.1).mp hx.2⟩,
        hx.1.2⟩
    · intro hx
      exact ⟨⟨hx.1.1, hx.2⟩,
        (T.cpQ p hps hx.1.1).mpr hx.1.2⟩
  let ell : P2 →ₗ[ℝ] ℝ := T.weight (T.aS5 p) • LinearMap.snd ℝ ℝ ℝ
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro he
    have hz := congrArg (fun m : P2 →ₗ[ℝ] ℝ => m (0, 1)) he
    apply T.fyh (T.aS5 p)
    change T.weight (T.aS5 p) * 1 = 0 at hz
    simpa only [mul_one] using hz
  have heval (x : T.index → ℝ × V3) : ell (f x) = T.height p x := by
    rw [aeh]
    rfl
  have ab8 {v : Finset (T.index → ℝ × V3)} (hv : v ∈ (T.marked 1).faces)
      (hsv : s ⊆ v) : v ∈ ((T.marked 1).jZ p).faces :=
    ⟨hv, by simpa only [Finset.insert_eq_of_mem (hsv hps)] using hv⟩
  have eiQ : ∀ x ∈ s, ell (f x) = 0 := by
    intro x hx
    rw [heval]
    have bb5 : s ∈ (T.ambient.jZ p).faces :=
      ⟨T.arG 2 hs,
        by simpa only [Finset.insert_eq_of_mem hps] using T.arG 2 hs⟩
    have hxD := (T.marked 2).subset_space hs hx
    exact (T.height_eq_zero_iff p ((T.ambient.jZ p).subset_space bb5 hx)
      (T.fyk hxD)).mpr hxD
  have hsign := hf.cWc hfi (ab8 hsB Subset.rfl)
    (ab8 ht hst) (ab8 hu hsu)
    (by simpa only [Module.finrank_prod, Module.finrank_self] using hcard)
    (by simpa only [Module.finrank_prod, Module.finrank_self] using htc)
    (by simpa only [Module.finrank_prod, Module.finrank_self] using huc)
    hst hsu htu ell.toAffineMap hell eiQ
  change (ell (f (t.centroid ℝ id)) < 0 ∧ 0 < ell (f (u.centroid ℝ id))) ∨
    (0 < ell (f (t.centroid ℝ id)) ∧ ell (f (u.centroid ℝ id)) < 0) at hsign
  simp only [heval] at hsign
  obtain ⟨F, hF, hi, him, h0, _, hpos, hneg⟩ :=
    kmd (hNF.symm ▸ hpair) (T.height p)
      ((T.dZP p hps).mono inter_subset_left) hzero hsign
  refine ⟨F, hF, hi, him, h0, ?_, ?_⟩
  · intro q hqs r hr
    have hx : F r ∈ T.ad3 s := (him.subset (mem_image_of_mem F hr)).1
    have heq := (T.eiR p q hs hps hqs).1
    have he : 0 ≤ T.height q (F r) ↔ 0 ≤ T.height p (F r) :=
      ⟨fun h => (heq.symm.subset ⟨hx, h⟩).2, fun h => (heq.subset ⟨hx, h⟩).2⟩
    exact he.trans (hpos r hr)
  · intro q hqs r hr
    have hx : F r ∈ T.ad3 s := (him.subset (mem_image_of_mem F hr)).1
    have heq := (T.eiR p q hs hps hqs).2
    have he : T.height q (F r) ≤ 0 ↔ T.height p (F r) ≤ 0 :=
      ⟨fun h => (heq.symm.subset ⟨hx, h⟩).2, fun h => (heq.subset ⟨hx, h⟩).2⟩
    exact he.trans (hneg r hr)
end PoincareMT.aY.aoJ
end
section
open Set Geometry Classical
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash.aLA
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qh E]
  {K : SimplicialComplex ℝ E} [Fintype K.faces] [Fintype K.vertices]
  [Fintype K.aaB.faces]
  {P : SimpleGraph K.vertices}
  {D : SimpleGraph (PreAbstractSimplicialComplex.afK.Triangle
    K.lJ.toPreAbstractSimplicialComplex)}
  {hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P}
  {k9 : ∀ e ∈ K.faces, e.card = 2 →
    {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2}
  {hP : P ≤ K.lJ.pZ}
  [Fintype (ayD K P D)]
  {labels : ayD K P D ≃ Fin 2}
  (A : aLA K P D hD k9 hP labels)
noncomputable def gZJ : Set E :=
  (⋃ i : Fin 4, A.ape.aHE i) ∪ geK K P D k9 A.bands
theorem nhg : A.af8 '' A.rim = A.gZJ := by
  rw [A.ktl]
  ext x
  constructor
  · rintro ⟨p, hp | hp, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := hp
      obtain ⟨s, j, z, hz, rfl⟩ := mem_iUnion₂.mp hy
      exact Or.inr (mem_iUnion.mpr ⟨s, hz⟩)
    · obtain ⟨i, z, hz | hz, rfl⟩ := mem_iUnion.mp hp
      · exact Or.inl (mem_iUnion.mpr ⟨i, hz⟩)
      · exact Or.inl (mem_iUnion.mpr ⟨i + 1, hz⟩)
  · rintro (hx | hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨A.a6c i x, Or.inr (mem_iUnion.mpr ⟨i, x, Or.inl hi, rfl⟩), rfl⟩
    · obtain ⟨s, hs⟩ := mem_iUnion.mp hx
      exact ⟨aWP (a1b A.bjW (s, 0) x),
        Or.inl ⟨a1b A.bjW (s, 0) x,
          mem_iUnion₂.mpr ⟨s, 0, x, hs, rfl⟩, rfl⟩, rfl⟩
theorem acCQ :
    ekg K P D k9 A.bands ⊆ ⋃ i : Fin 4, A.ape.aHE i := by
  intro x hx
  rw [← nhe K P D k9 A.bands labels] at hx
  obtain ⟨j, rfl⟩ := hx
  refine mem_iUnion.mpr ⟨A.ape.order.symm j, ?_⟩
  have hj := (A.ape.geL (A.ape.order.symm j)).1 (Or.inr rfl)
  simpa only [A.ape.order.apply_symm_apply] using hj
theorem nhh
    (s : ayD K P D) {x : E}
    (hx : x ∈ buD K (aGU K P k9 s.val)
      ((A.bands s).ends 0) ((A.bands s).ends 1))
    (hxP : x ∈ K.aaB.aH1 (aT4 K P hP)) :
    x ∈ ⋃ i : Fin 4, A.ape.aHE i := by
  apply A.acCQ
  refine mem_iUnion.mpr ⟨s, ?_⟩
  exact (ng5 K P hP _
    (br2 K.lJ.toPreAbstractSimplicialComplex P
      (dKu K k9) s.val).property
    (A.bands s).dIx (A.bands s).bEn).subset ⟨hxP, hx⟩
variable (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
include hbound
theorem rDj
    {p : (E × (aDK K P D → ℝ)) × (Fin 4 → ℝ)}
    (hp : p ∈ A.carrier) (i : Fin 4) (hi : (A.af8) p ∈ A.ape.aHE i) :
    p ∈ A.rim := by
  by_cases hc : (A.af8) p = A.ape.center
  · have hf : p ∈ A.carrier ∩ A.af8 ⁻¹' {A.ape.center} := ⟨hp, hc⟩
    rw [A.nhk hbound] at hf
    obtain ⟨j, rfl⟩ := hf
    exact A.acCR j
  · have hf : p ∈ A.carrier ∩ A.af8 ⁻¹' {(A.af8) p} := ⟨hp, rfl⟩
    rw [A.nhm hbound i hi hc] at hf
    rcases hf with hf | hf
    · exact hf ▸ A.ktm i
        (mem_image_of_mem _ (Or.inl hi))
    · have hidx : i + 3 + 1 = i := by fin_cases i <;> decide
      exact hf ▸ A.ktm (i + 3)
        (mem_image_of_mem _ (Or.inr (hidx.symm ▸ hi)))
theorem nhn
    {p : (E × (aDK K P D → ℝ)) × (Fin 4 → ℝ)}
    (hp : p ∈ A.carrier) (j8 : (A.af8) p ∈ A.gZJ) : p ∈ A.rim := by
  rcases j8 with hsp | bix
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hsp
    exact A.rDj hbound hp i hi
  · obtain ⟨s, hs⟩ := mem_iUnion.mp bix
    by_cases hxP : (A.af8) p ∈
        K.aaB.aH1 (aT4 K P hP)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (A.nhh s hs hxP)
      exact A.rDj hbound hp i hi
    · have hf : p ∈ A.carrier ∩ A.af8 ⁻¹' {(A.af8) p} := ⟨hp, rfl⟩
      rw [A.nho hbound s hs hxP] at hf
      rw [A.ktl]
      rcases hf with hf | hf
      · exact Or.inl ⟨a1b A.bjW (s, 0) ((A.af8) p),
          mem_iUnion₂.mpr ⟨s, 0, (A.af8) p, hs, rfl⟩, hf.symm⟩
      · exact Or.inl ⟨a1b A.bjW (s, 1) ((A.af8) p),
          mem_iUnion₂.mpr ⟨s, 1, (A.af8) p, hs, rfl⟩, hf.symm⟩
theorem rDk
    {p q : (E × (aDK K P D → ℝ)) × (Fin 4 → ℝ)}
    (hp : p ∈ A.carrier) (hq : q ∈ A.carrier) (heq : (A.af8) p = (A.af8) q) :
    p = q ∨ p ∈ A.rim ∧ q ∈ A.rim := by
  by_cases j8 : (A.af8) p ∈ A.gZJ
  · exact Or.inr ⟨A.nhn hbound hp j8,
      A.nhn hbound hq (heq ▸ j8)⟩
  · have hxK : (A.af8) p ∈ K.space :=
      A.af8_image.subset (mem_image_of_mem A.af8 hp)
    obtain ⟨z, hz⟩ := A.nhq hbound hxK
      (fun h ↦ j8 (Or.inl h)) (fun h ↦ j8 (Or.inr h))
    have hpz : p = z := hz.subset ⟨hp, rfl⟩
    have hqz : q = z := hz.subset ⟨hq, heq.symm⟩
    exact Or.inl (hpz.trans hqz.symm)
theorem acCS : InjOn A.af8 (A.carrier \ A.rim) := by
  intro p hp q hq heq
  rcases A.rDk hbound hp.1 hq.1 heq with h | h
  · exact h
  · exact (hp.2 h.1).elim
end PoincareMT.aY.ash.aLA
end
section
open Set Geometry Classical
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qh E]
  {K : SimplicialComplex ℝ E} [Fintype K.faces] [Fintype K.vertices]
  [Fintype K.aaB.faces]
  {P : SimpleGraph K.vertices}
  {D : SimpleGraph (PreAbstractSimplicialComplex.afK.Triangle
    K.lJ.toPreAbstractSimplicialComplex)}
  {hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P}
  {k9 : ∀ e ∈ K.faces, e.card = 2 →
    {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2}
  {hP : P ≤ K.lJ.pZ}
  [Fintype (ayD K P D)]
  {labels : ayD K P D ≃ Fin 2}
namespace aLA
variable (A : aLA K P D hD k9 hP labels)
noncomputable def bNM (i : Fin 4) :=
  aWP (ι := Fin 4) '' e5E K P D k9 A.bands A.bjW
    (bnN K P D labels (A.gaps.cqd i))
noncomputable def a8v (i : Fin 4) := aWP (ι := Fin 4) (A.gaps.cXe i)
noncomputable def bdb (i : Fin 4) := aWP (ι := Fin 4) (A.gaps.cXd i)
noncomputable def bic (i : Fin 4) := A.a6c (A.matching i) A.ape.center
noncomputable def geO :=
  aWP (ι := Fin 4) '' c6d K P D k9 A.bands A.bjW
theorem acFq (i : Fin 4) : fF (A.a6c i) (A.ape.ab0 i) :=
  (ktu A.cjB i (A.rD4 i)).comp
    (ktR (A.nhX i)) (fun _ hx => mem_image_of_mem _ hx)
theorem rEs (i : Fin 4) : Function.Injective (A.a6c i) :=
  acFi A.bzx A.cjB i
theorem nh8 (i : Fin 4) {x : E} (hx : x ∈ A.ape.rim i) :
    A.a6c i x = aWP (ι := Fin 4) (aBN (A.bzx i) x) := by
  apply (dKw A.cjB i _ _).mpr
  exact ⟨rfl,(A.e5C i x ((A.ape.ab0_ball i).1 (Or.inl hx))).2.mpr hx⟩
theorem rEt :
    Pairwise (fun i j => Disjoint (A.a6c i '' A.ape.ab0 i)
      (A.a6c j '' A.ape.ab0 j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx,hxz⟩ ⟨y,hy,hyz⟩
  have hxy : x = y := congrArg (fun p => p.1.1) (hxz.trans hyz.symm)
  subst y
  exact A.ape.acDE A.bzx A.cjB
    (fun i x hx => (A.e5C i x hx).2) A.nh9
    hij hx hy (hxz.trans hyz.symm)
theorem rEu (i t : Fin 4) (ht : t = i ∨ t = i+1) :
    c8 ℝ (A.a6c i '' A.ape.aHE t)
      {A.a6c i A.ape.center,
        A.a6c i (bRt K P D k9 A.bands labels (A.ape.order t))} := by
  have hsub : A.ape.aHE t ⊆ A.ape.ab0 i := by
    apply Subset.trans ?_ (A.ape.ab0_ball i).1
    rcases ht with rfl | rfl
    · exact subset_union_left.trans subset_union_right
    · exact subset_union_right.trans subset_union_right
  simpa only [image_pair] using (A.ape.geL t).aqT
    (A.acFq i) hsub (A.rEs i).injOn
theorem ktz (i t : Fin 4) (ht : t = i ∨ t = i+1) :
    (A.a6c i '' A.ape.aHE t) ∩ A.geO =
      {A.a6c i (bRt K P D k9 A.bands labels (A.ape.order t))} := by
  let m := bRt K P D k9 A.bands labels
  have mOf : m (A.ape.order t) ∈ A.ape.rim i := by
    apply (A.ape.d0P i).1
    rcases ht with ht | ht
    · exact Or.inl (congrArg (m ∘ A.ape.order) ht)
    · exact Or.inr (congrArg (m ∘ A.ape.order) ht)
  have hsub : A.ape.aHE t ⊆ A.ape.ab0 i := by
    apply Subset.trans ?_ (A.ape.ab0_ball i).1
    rcases ht with rfl | rfl
    · exact subset_union_left.trans subset_union_right
    · exact subset_union_right.trans subset_union_right
  apply Subset.antisymm
  · rintro z ⟨⟨x,hx,rfl⟩,y,hy,heq⟩
    have hh := (dKw A.cjB i _ _).mp heq.symm
    have aLw := (A.e5C i x (hsub hx)).2.mp hh.2
    have hxm : x = m (A.ape.order t) :=
      (A.ape.ktr t).subset ⟨hx,A.ape.rDB i aLw⟩
    exact congrArg (A.a6c i) hxm
  · rintro z rfl
    refine ⟨mem_image_of_mem _ ((A.ape.geL t).1 (Or.inr rfl)),?_
      ⟩
    refine ⟨aBN (A.bzx i) (m (A.ape.order t)),?_,
      (A.nh8 i mOf).symm⟩
    apply (show _ ⊆ c6d K P D k9 A.bands A.bjW from
      (A.rEv K P D hD k9 labels hP i).symm.subset.trans
        inter_subset_left)
    rcases ht with ht | ht
    · exact Or.inl (congrArg (aBN (A.bzx i) ∘ m ∘ A.ape.order) ht)
    · exact Or.inr (congrArg (aBN (A.bzx i) ∘ m ∘ A.ape.order) ht)
theorem acFr (i : Fin 4) :
    (A.a6c i '' A.ape.aHE i) ∩ (A.a6c i '' A.ape.aHE (i+1)) =
      {A.a6c i A.ape.center} := by
  rw [← Set.image_inter (A.rEs i),A.ape.rDH i (i+1)
    (by fin_cases i <;> decide),image_singleton]
theorem acFs (i : Fin 4) :
    ({A.a6c (A.matching i)
        (bRt K P D k9 A.bands labels (A.ape.order (A.matching i))),
      A.a6c (A.matching i)
        (bRt K P D k9 A.bands labels (A.ape.order (A.matching i+1)))} : Set _) =
      {A.bdb i,A.a8v (i+1)} := by
  rw [A.nh8 _ ((A.ape.d0P _).1 (Or.inl rfl)),
    A.nh8 _ ((A.ape.d0P _).1 (Or.inr rfl))]
  have hp := A.rEw K P D hD k9 labels hP (A.matching i)
  rw [A.matching.symm_apply_apply] at hp
  simpa only [image_pair,bdb,a8v] using
    congrArg (fun S => aWP (ι := Fin 4) '' S) hp
theorem dKv (i : Fin 4) :
    c8 ℝ (A.bNM i) {A.a8v i,A.bdb i} := by
  have hb := rEo K P D k9 A.bands A.bjW
    A.rD3 (bnN K P D labels (A.gaps.cqd i))
  rw [← A.gaps.ktw i] at hb
  simpa only [bNM,a8v,bdb,image_pair] using
    hb.affine_image (aWP (ι := Fin 4)) fyV.injOn
theorem rEx : (⋃ i : Fin 4,A.bNM i) = A.geO := by
  ext z
  constructor
  · intro hz
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hz
    exact ⟨y,mem_iUnion₂.mpr ⟨(bnN K P D labels (A.gaps.cqd i)).1,
      (bnN K P D labels (A.gaps.cqd i)).2,hy⟩,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨s,j,hy⟩ := mem_iUnion₂.mp hy
    let i := A.gaps.cqd.symm ((bnN K P D labels).symm (s,j))
    refine mem_iUnion.mpr ⟨i,y,?_,rfl⟩
    rw [show bnN K P D labels (A.gaps.cqd i) = (s,j) by simp [i]]
    exact hy
theorem ktS (hbound : ∀ s ∈ K.faces, s.card ≤ 3) :
    Pairwise (fun i j => Disjoint (A.bNM i) (A.bNM j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx,hxz⟩ ⟨y,hy,hyz⟩
  have hxy := fyV (hxz.trans hyz.symm)
  subst y
  apply Set.disjoint_left.mp (rEp K P D k9 A.bands A.bjW
    hbound (fun i x hx => (A.i3k i x hx).2) ?_) hx hy
  exact fun he => hij (A.gaps.cqd.injective ((bnN K P D labels).injective he))
theorem gZC : Function.Injective A.bic := by
  intro i j he
  by_contra hij
  apply Set.disjoint_left.mp (A.rEt
    (fun hm => hij (A.matching.injective hm)))
    (mem_image_of_mem _ (A.ape.nhG (A.matching i)))
  change A.bic i ∈ A.a6c (A.matching j) '' A.ape.ab0 (A.matching j)
  rw [he]
  exact mem_image_of_mem _ (A.ape.nhG (A.matching j))
structure rEy (i : Fin 4) where
  left : Set ((E × (aDK K P D → ℝ)) × (Fin 4 → ℝ))
  right : Set ((E × (aDK K P D → ℝ)) × (Fin 4 → ℝ))
  duc : c8 ℝ left {A.bic i,A.bdb i}
  dud : c8 ℝ right {A.bic i,A.a8v (i+1)}
  b7Z : left ⊆ A.a6c (A.matching i) '' A.ape.ab0 (A.matching i)
  b70 : right ⊆ A.a6c (A.matching i) '' A.ape.ab0 (A.matching i)
  union_eq : left ∪ right = A.a6c (A.matching i) ''
    (A.ape.aHE (A.matching i) ∪ A.ape.aHE (A.matching i+1))
  inter_eq : left ∩ right = {A.bic i}
  i3u : left ∩ A.geO = {A.bdb i}
  i3v : right ∩ A.geO = {A.a8v (i+1)}
  selection :
    (left = A.a6c (A.matching i) '' A.ape.aHE (A.matching i) ∧
      right = A.a6c (A.matching i) '' A.ape.aHE (A.matching i+1)) ∨
    (left = A.a6c (A.matching i) '' A.ape.aHE (A.matching i+1) ∧
      right = A.a6c (A.matching i) '' A.ape.aHE (A.matching i))
theorem acFt (i : Fin 4) : Nonempty (A.rEy i) := by
  let j := A.matching i
  let m := bRt K P D k9 A.bands labels
  let L := A.a6c j '' A.ape.aHE j
  let R := A.a6c j '' A.ape.aHE (j+1)
  have hL := A.rEu j j (Or.inl rfl)
  have hR := A.rEu j (j+1) (Or.inr rfl)
  have hLU := A.ktz j j (Or.inl rfl)
  have hRU := A.ktz j (j+1) (Or.inr rfl)
  have hLs : L ⊆ A.a6c j '' A.ape.ab0 j :=
    image_mono (A.ape.nhF j)
  have hRs : R ⊆ A.a6c j '' A.ape.ab0 j :=
    image_mono (subset_union_right.trans (subset_union_right.trans (A.ape.ab0_ball j).1))
  have hI : L ∩ R = {A.bic i} := A.acFr j
  have hU : L ∪ R = A.a6c j '' (A.ape.aHE j ∪ A.ape.aHE (j+1)) :=
    (image_union _ _ _).symm
  rcases Set.pair_eq_pair_iff.mp (A.acFs i) with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · exact ⟨⟨L,R,h0 ▸ hL,h1 ▸ hR,hLs,hRs,hU,hI,h0 ▸ hLU,h1 ▸ hRU,
      Or.inl ⟨rfl,rfl⟩⟩⟩
  · exact ⟨⟨R,L,h1 ▸ hR,h0 ▸ hL,hRs,hLs,
      (union_comm R L).trans hU,(inter_comm R L).trans hI,h1 ▸ hRU,h0 ▸ hLU,
      Or.inr ⟨rfl,rfl⟩⟩⟩
noncomputable def aHd (i : Fin 4) : A.rEy i :=
  Classical.choice (A.acFt i)
noncomputable def aIx (i : Fin 4) :=
  ((A.aHd (i-1)).right ∪ A.bNM i) ∪ (A.aHd i).left
theorem eEU {i j : Fin 4} (hij : i ≠ j) :
    Disjoint ((A.aHd i).left ∪ (A.aHd i).right)
      ((A.aHd j).left ∪ (A.aHd j).right) :=
  (A.rEt (fun he => hij (A.matching.injective he))).mono
    (union_subset (A.aHd i).b7Z (A.aHd i).b70)
    (union_subset (A.aHd j).b7Z (A.aHd j).b70)
theorem nia (i : Fin 4) : A.bNM i ⊆ A.geO := by
  rw [← A.rEx]
  exact subset_iUnion _ i
theorem gZR (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (i j : Fin 4) (x : (E × (aDK K P D → ℝ)) × (Fin 4 → ℝ)) :
    x ∈ (A.aHd i).left ∩ A.bNM j ↔ i=j ∧ x=A.bdb i := by
  constructor
  · intro hx
    have he : x = A.bdb i := (A.aHd i).i3u.subset
      ⟨hx.1,A.nia j hx.2⟩
    refine ⟨?_,he⟩
    by_contra hij
    exact Set.disjoint_left.mp (A.ktS hbound hij)
      (he.symm ▸ (A.dKv i).1 (Or.inr rfl)) hx.2
  · rintro ⟨rfl,rfl⟩
    exact ⟨(A.aHd i).duc.1 (Or.inr rfl),(A.dKv i).1 (Or.inr rfl)⟩
theorem gZQ (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (i j : Fin 4) (x : (E × (aDK K P D → ℝ)) × (Fin 4 → ℝ)) :
    x ∈ (A.aHd i).right ∩ A.bNM j ↔ j=i+1 ∧ x=A.a8v (i+1) := by
  constructor
  · intro hx
    have he : x = A.a8v (i+1) := (A.aHd i).i3v.subset
      ⟨hx.1,A.nia j hx.2⟩
    refine ⟨?_,he⟩
    by_contra hij
    exact Set.disjoint_left.mp (A.ktS hbound (Ne.symm hij))
      (he.symm ▸ (A.dKv (i+1)).1 (Or.inl rfl)) hx.2
  · rintro ⟨rfl,rfl⟩
    exact ⟨(A.aHd i).dud.1 (Or.inr rfl),
      (A.dKv (i+1)).1 (Or.inl rfl)⟩
private theorem rEz {X : Type*} [Qc X] [Qd ℝ X]
    [FiniteDimensional ℝ X] {u : Set X} {a b : X}
    (hu : c8 ℝ u {a,b}) : a ≠ b := by
  intro he
  have hc := hu.i1y
  simp only [he,pair_eq_singleton,Set.ncard_singleton] at hc
  norm_num at hc
private theorem rEA {X : Type*} [Qc X] [Qd ℝ X]
    [FiniteDimensional ℝ X] {u v : Set X} {a b c : X}
    (hu : c8 ℝ u {a,b}) (hv : c8 ℝ v {b,c})
    (hinter : u ∩ v = {b}) : c8 ℝ (u∪v) {a,c} := by
  obtain ⟨p,hp,hp0,hp1⟩ := hu.aDH (rEz hu)
  obtain ⟨r,hr,hr0,hr1⟩ := hv.aDH (rEz hv)
  exact dO.mSq p r hp hr hp0 hp1 hr0 hr1 hinter
theorem geH (hbound : ∀ s ∈ K.faces, s.card ≤ 3) (i : Fin 4) :
    c8 ℝ (A.aIx i) {A.bic (i-1),A.bic i} := by
  have hn : i-1 ≠ i := by fin_cases i <;> decide
  have hright : c8 ℝ (A.aHd (i-1)).right
      {A.bic (i-1),A.a8v i} := by
    simpa only [sub_add_cancel] using (A.aHd (i-1)).dud
  have kS : (A.aHd (i-1)).right ∩ A.bNM i = {A.a8v i} := by
    ext x
    rw [A.gZQ hbound,sub_add_cancel]
    simp
  have fO := rEA hright (A.dKv i) kS
  have hlast : c8 ℝ (A.aHd i).left {A.bdb i,A.bic i} := by
    simpa only [Set.pair_comm] using (A.aHd i).duc
  apply rEA fO hlast
  have hdis : Disjoint (A.aHd (i-1)).right (A.aHd i).left :=
    (A.eEU hn).mono subset_union_right subset_union_left
  rw [union_inter_distrib_right,Set.disjoint_iff_inter_eq_empty.mp hdis,empty_union,inter_comm]
  ext x
  rw [A.gZR hbound]
  simp
theorem c6b (hbound : ∀ s ∈ K.faces, s.card ≤ 3) (i : Fin 4) :
    A.aIx i ∩ A.aIx (i+1) = {A.bic i} := by
  have hn : i ≠ i+1 := by fin_cases i <;> decide
  have hm : i-1 ≠ i := by fin_cases i <;> decide
  have hmp : i-1 ≠ i+1 := by fin_cases i <;> decide
  simp only [aIx]
  rw [show i+1-1 = i by fin_cases i <;> decide]
  apply Subset.antisymm
  · rintro x ⟨hx,hy⟩
    rcases hx with (hx | hx) | hx <;> rcases hy with (hy | hy) | hy
    · exact (Set.disjoint_left.mp (A.eEU hm) (Or.inr hx) (Or.inr hy)).elim
    · have he := ((A.gZQ hbound (i-1) (i+1) x).mp ⟨hx,hy⟩).1
      exact (hn (by simpa only [sub_add_cancel] using he.symm)).elim
    · exact (Set.disjoint_left.mp (A.eEU hmp) (Or.inr hx) (Or.inl hy)).elim
    · exact (hn ((A.gZQ hbound i i x).mp ⟨hy,hx⟩).1).elim
    · exact (Set.disjoint_left.mp (A.ktS hbound hn) hx hy).elim
    · exact (hn (((A.gZR hbound (i+1) i x).mp ⟨hy,hx⟩).1).symm).elim
    · exact (A.aHd i).inter_eq.subset ⟨hx,hy⟩
    · exact (hn ((A.gZR hbound i (i+1) x).mp ⟨hx,hy⟩).1).elim
    · exact (Set.disjoint_left.mp (A.eEU hn) (Or.inl hx) (Or.inl hy)).elim
  · rintro x rfl
    exact ⟨Or.inr ((A.aHd i).duc.1 (Or.inl rfl)),
      Or.inl (Or.inl ((A.aHd i).dud.1 (Or.inl rfl)))⟩
theorem i3c (hbound : ∀ s ∈ K.faces, s.card ≤ 3) (i : Fin 4) :
    Disjoint (A.aIx i) (A.aIx (i+2)) := by
  have h02 : i ≠ i+2 := by fin_cases i <;> decide
  have h01 : i ≠ i+1 := by fin_cases i <;> decide
  have hm1 : i-1 ≠ i+1 := by fin_cases i <;> decide
  have hm2 : i-1 ≠ i+2 := by fin_cases i <;> decide
  have hshift : i+2-1 = i+1 := by fin_cases i <;> decide
  apply Set.disjoint_left.mpr
  intro x hx hy
  simp only [aIx] at hx hy
  rw [hshift] at hy
  rcases hx with (hx | hx) | hx <;> rcases hy with (hy | hy) | hy
  · exact Set.disjoint_left.mp (A.eEU hm1) (Or.inr hx) (Or.inr hy)
  · have he := ((A.gZQ hbound (i-1) (i+2) x).mp ⟨hx,hy⟩).1
    exact h02 (by simpa only [sub_add_cancel] using he.symm)
  · exact Set.disjoint_left.mp (A.eEU hm2) (Or.inr hx) (Or.inl hy)
  · have he := ((A.gZQ hbound (i+1) i x).mp ⟨hy,hx⟩).1
    exact h02 (by simpa only [add_assoc,show (1:Fin 4)+1=2 from rfl] using he)
  · exact Set.disjoint_left.mp (A.ktS hbound h02) hx hy
  · exact h02 (((A.gZR hbound (i+2) i x).mp ⟨hy,hx⟩).1).symm
  · exact Set.disjoint_left.mp (A.eEU h01) (Or.inl hx) (Or.inr hy)
  · exact h02 ((A.gZR hbound i (i+2) x).mp ⟨hx,hy⟩).1
  · exact Set.disjoint_left.mp (A.eEU h02) (Or.inl hx) (Or.inl hy)
theorem geG : (⋃ i : Fin 4,A.aIx i) = A.rim := by
  have rEB (i : Fin 4) : (A.aHd i).left ∪ (A.aHd i).right ⊆ A.rim :=
    (A.aHd i).union_eq.subset.trans (A.ktm (A.matching i))
  apply Subset.antisymm
  · intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    rcases hi with (hr | hb) | hl
    · exact rEB (i-1) (Or.inr hr)
    · exact A.ktl.symm.subset
        (Or.inl (A.nia i hb))
    · exact rEB i (Or.inl hl)
  · intro z hz
    rcases A.ktl.subset hz with hb | hs
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (A.rEx.symm.subset hb)
      exact mem_iUnion.mpr ⟨i,Or.inl (Or.inr hi)⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hs
      let i := A.matching.symm j
      have hm : A.matching i = j := A.matching.apply_symm_apply j
      have hu := (A.aHd i).union_eq
      rw [hm] at hu
      rcases hu.symm.subset hj with hl | hr
      · exact mem_iUnion.mpr ⟨i,Or.inr hl⟩
      · apply mem_iUnion.mpr
        refine ⟨i+1,?_⟩
        simp only [aIx]
        have hshift : ∀ k : Fin 4,k+1-1=k := by intro k; fin_cases k <;> decide
        rw [hshift i]
        exact Or.inl (Or.inl hr)
end aLA
end PoincareMT.aY.ash
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Metric Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem bbz.acd8
    {E X ι : Type*}
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qb X] {R : Set X}
    {e : ι → Qa X V3} {G : R ≃ₜ R}
    (hG : bbz e e G)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (j : E → X) (hj : e5 e j K.space)
    (original : C(K.space, R)) (hvalue : ∀ x : K.space, j x = (original x : X)) :
    ∃ g : E → X, e5 e g K.space ∧
      ∀ x : K.space, g x = (G (original x) : X) := by
  classical
  by_cases hne : K.space.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    let q : E → R := fun x => if hx : x ∈ K.space then original ⟨x, hx⟩ else original ⟨x₀, hx₀⟩
    have hq (x : K.space) : q x = original x := by simp only [q, dif_pos x.property]
    have hqc : Qg q K.space := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      change Continuous (fun x : K.space => q x)
      have heq : (fun x : K.space => q x) = original := funext hq
      rw [heq]
      exact original.continuous
    have akv : e5 e (fun x => (q x : X)) K.space := hj.congr (by
      intro x hx
      exact (hvalue ⟨x, hx⟩).trans (congrArg Subtype.val (hq ⟨x, hx⟩)).symm)
    refine ⟨fun x => (G (q x) : X),
      hG.1.duM K hK q hqc akv (fun _ _ => mem_univ _), ?_⟩
    intro x
    change (G (q x) : X) = G (original x)
    rw [hq]
  · refine ⟨j, hj, ?_⟩
    intro x
    exact (hne ⟨x, x.property⟩).elim
theorem acd9
    {E X : Type*} [Qb E] [Qb X]
    {S : Set E} {R : Set X} (G : R ≃ₜ R)
    (j g : E → X) (original : C(S, R))
    (hvalue : ∀ x : S, j x = (original x : X))
    (hnew : ∀ x : S, g x = (G (original x) : X))
    (hemb : IsEmbedding (fun x : S => j x)) :
    IsEmbedding (fun x : S => g x) := by
  have acea : IsEmbedding original :=
    (Topology.IsEmbedding.of_comp_iff Topology.IsEmbedding.subtypeVal).mp
      (by simpa only [Function.comp_def, ← hvalue] using hemb)
  have hh := Topology.IsEmbedding.subtypeVal.comp (G.isEmbedding.comp acea)
  simpa only [Function.comp_def, ← hnew] using hh
theorem aceb
    {X : Type*} [Qb X] {R : Set X}
    (G : R ≃ₜ R) (original : C(dO.afx.source, R)) (b : Bool)
    (anv : ¬ (a8s original b).Nullhomotopic) :
    ¬ (a8s ((⟨G, G.continuous⟩ : C(R, R)).comp original) b).Nullhomotopic := by
  intro hn
  have wL := hn.comp_right (⟨G.symm, G.symm.continuous⟩ : C(R, R))
  have heq : (⟨G.symm, G.symm.continuous⟩ : C(R, R)).comp
      (a8s ((⟨G, G.continuous⟩ : C(R, R)).comp original) b) =
        a8s original b := by
    apply ContinuousMap.ext
    intro z
    exact G.symm_apply_apply _
  exact anv (heq ▸ wL)
namespace dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
theorem acec
    {X ι : Type*} [Qb X] {R : Set X}
    {e : ι → Qa X V3}
    (G : R ≃ₜ R) (hG : bbz e e G)
    (cW : ∀ x : R, (G x : X) ∈ frontier R ↔ (x : X) ∈ frontier R)
    (j : (V1 × V2) → X) (original : C(source, R))
    (hj : e5 e j source)
    (hemb : IsEmbedding (fun x : source => j x))
    (hvalue : ∀ x : source, j x = (original x : X))
    (kZ : ∀ x : source, j x ∈ frontier R ↔ (x : V1 × V2).1 ∈ sphere (0 : V1) 1)
    (anv : ∀ b, ¬ (a8s original b).Nullhomotopic) :
    ∃ (g : (V1 × V2) → X) (moved : C(source, R)),
      e5 e g source ∧ IsEmbedding (fun x : source => g x) ∧
      moved = (⟨G, G.continuous⟩ : C(R, R)).comp original ∧
      (∀ x : source, g x = (moved x : X)) ∧
      (∀ x : source, g x ∈ frontier R ↔ (x : V1 × V2).1 ∈ sphere (0 : V1) 1) ∧
      (∀ b, ¬ (a8s moved b).Nullhomotopic) ∧
      (∀ x : source, G (original x) = original x → g x = j x) ∧
      (∀ b, (∀ z : Q2, G (a8s original b z) = a8s original b z) →
        a8s moved b = a8s original b) ∧
      ∀ b (z : Q2), g (endpoint b, z) = (G (a8s original b z) : X) := by
  obtain ⟨K, hK, hKs⟩ := dIE
  let p : K.space ≃ₜ source := Homeomorph.setCongr hKs
  let aced : C(K.space, R) := original.comp ⟨p, p.continuous⟩
  have hjK : e5 e j K.space := hKs.symm ▸ hj
  obtain ⟨g, hg, hgv⟩ := hG.acd8 K hK j hjK aced
    (fun x => hvalue (p x))
  let moved : C(source, R) := (⟨G, G.continuous⟩ : C(R, R)).comp original
  have hnew (x : source) : g x = (G (original x) : X) := hgv (p.symm x)
  refine ⟨g, moved, hKs ▸ hg, acd9 G j g original
    hvalue hnew hemb, rfl, hnew, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hnew, cW, ← hvalue]
    exact kZ x
  · exact fun b => aceb G original b (anv b)
  · intro x hx
    rw [hnew, hx, hvalue]
  · intro b hfix
    apply ContinuousMap.ext
    exact hfix
  · intro b z
    exact hnew ⟨(endpoint b, z), sphere_subset_closedBall (aOb b), z.property⟩
end dO.afx
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.a57
local notation "W" => ((Fin 2 ⊕ Fin 1) → ℝ)
local notation "V" => (Fin 3 → ℝ)
local notation "J" => Finset.univ.map (Function.Embedding.inl : Fin 2 ↪ Fin 2 ⊕ Fin 1)
local notation "D" => ap1 J
local notation "D3" => ap1 ({0, 1} : Finset (Fin 3))
private theorem abSN : ahR ⁻¹' D3 = D := by
  ext x
  exact (m7n x).symm
private theorem rmW :
    ahR ⁻¹' frontier D3 = frontier D := by
  change ahR.toHomeomorph ⁻¹' frontier D3 = frontier D
  rw [ahR.toHomeomorph.preimage_frontier]
  exact congrArg frontier abSN
theorem abMk
    (A : W ≃ₜ W) (bJS : ∀ x : W, 2 ≤ ‖x‖ → A x = x)
    (bKI : EqOn A id (Dᶜ ∪ frontier D)) (P : Set W) :
    let A3 := ahR.symm.toHomeomorph.trans
      (A.trans ahR.toHomeomorph)
    (∀ x : V, 2 ≤ ‖x‖ → A3 x = x) ∧
      EqOn A3 id (D3ᶜ ∪ frontier D3) ∧
      A3 '' (ahR '' P) = ahR '' (A '' P) := by
  dsimp only
  have hnorm (x : V) : ‖ahR.symm x‖ = ‖x‖ := by
    have hh := e4z (ahR.symm x)
    rw [ahR.apply_symm_apply] at hh
    exact hh.symm
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    change ahR (A (ahR.symm x)) = x
    rw [bJS _ (by rwa [hnorm]), ahR.apply_symm_apply]
  · intro x hx
    have hm : ahR.symm x ∈ Dᶜ ∪ frontier D := by
      rcases hx with hx | hx
      · left
        intro hy
        have hh := (m7n _).mp hy
        rw [ahR.apply_symm_apply] at hh
        exact hx hh
      · right
        rw [← rmW]
        change ahR (ahR.symm x) ∈ frontier D3
        rwa [ahR.apply_symm_apply]
    change ahR (A (ahR.symm x)) = x
    rw [bKI hm, id_eq, ahR.apply_symm_apply]
  · ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      change ahR (A (ahR.symm (ahR x))) ∈ _
      rw [ahR.symm_apply_apply]
      exact mem_image_of_mem ahR (mem_image_of_mem A hx)
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨ahR x, mem_image_of_mem ahR hx, ?_⟩
      change ahR (A (ahR.symm (ahR x))) = _
      rw [ahR.symm_apply_apply]
theorem abMs
    (P : Set W) (A : W ≃ₜ W)
    (Q : V ≃ₜ V)
    (akn : fF Q (closedBall (0 : V) 1))
    (cMV : ∀ x : V, 2 ≤ ‖x‖ → Q x = x)
    (ei7 : EqOn Q id (D3ᶜ ∪ frontier D3))
    (bBh : MapsTo Q (closedBall (0 : V) 1) (ahR '' (A '' P))) :
    ∃ B : W ≃ₜ W,
      fF B (closedBall (0 : W) 1) ∧
      (∀ x : W, 2 ≤ ‖x‖ → B x = x) ∧
      EqOn B id (Dᶜ ∪ frontier D) ∧
      MapsTo B (closedBall (0 : W) 1) (A '' P) := by
  let B := ahR.toHomeomorph.trans
    (Q.trans ahR.symm.toHomeomorph)
  have hball : ahR.symm '' closedBall (0 : V) 1 =
      closedBall (0 : W) 1 := by
    rw [← abSF 1, image_image]
    simp only [ContinuousAffineEquiv.symm_apply_apply, image_id']
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · have hh := (akn.b72 ahR).postcomp
      ahR.symm.toContinuousAffineMap
    rw [hball] at hh
    exact hh
  · intro x hx
    change ahR.symm (Q (ahR x)) = x
    rw [cMV _ (by rwa [e4z]), ahR.symm_apply_apply]
  · intro x hx
    have hm : ahR x ∈ D3ᶜ ∪ frontier D3 := by
      rcases hx with hx | hx
      · exact Or.inl (fun hy => hx ((m7n x).mpr hy))
      · right
        have hh : x ∈ ahR ⁻¹' frontier D3 :=
          rmW.symm ▸ hx
        exact hh
    change ahR.symm (Q (ahR x)) = x
    rw [ei7 hm, id_eq, ahR.symm_apply_apply]
  · intro x hx
    have hcx : ahR x ∈ closedBall (0 : V) 1 := by
      simpa only [mem_closedBall_zero_iff, e4z] using hx
    obtain ⟨y, hy, heq⟩ := bBh hcx
    change ahR.symm (Q (ahR x)) ∈ A '' P
    rw [← heq, ahR.symm_apply_apply]
    exact hy
end PoincareMT.aY.a57
end
section
open Set Metric Geometry alF
namespace PoincareMT.aY
open a57
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "W" => ((Fin 2 ⊕ Fin 1) → ℝ)
local notation "J" => Finset.univ.map (Function.Embedding.inl : Fin 2 ↪ Fin 2 ⊕ Fin 1)
private theorem rhX (x : V2) :
    (x 0, x 1) ∈ base 1 ↔ x ∈ closedBall (0 : V2) 1 := by
  rw [mem_closedBall_zero_iff,
    pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  constructor
  · intro hx i
    fin_cases i
    · rw [Real.norm_eq_abs]
      exact abs_le.mpr hx.1
    · rw [Real.norm_eq_abs]
      exact abs_le.mpr hx.2
  · intro hx
    exact ⟨abs_le.mp (by simpa only [Real.norm_eq_abs] using hx 0),
      abs_le.mp (by simpa only [Real.norm_eq_abs] using hx 1)⟩
private theorem iYe (x : V2) :
    (x 0, x 1) ∈ bgk 1 ↔ x ∈ sphere (0 : V2) 1 := by
  let a := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).toHomeomorph
  have hbase : a ⁻¹' base 1 = closedBall (0 : V2) 1 := by
    ext y
    exact rhX y
  have cW : frontier (base 1) = bgk 1 :=
    (b22 (by norm_num : (0 : ℝ) < 1)).aGR rfl
  have heq := a.preimage_frontier (base 1)
  rw [cW, hbase, frontier_closedBall _ one_ne_zero] at heq
  change x ∈ a ⁻¹' bgk 1 ↔ x ∈ sphere (0 : V2) 1
  rw [heq]
private theorem m3A (x : V1) {r : ℝ} (hr : 0 ≤ r) :
    x 0 ∈ Icc (-r) r ↔ x ∈ closedBall (0 : V1) r := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr]
  constructor
  · intro hx i
    fin_cases i
    rw [Real.norm_eq_abs]
    exact abs_le.mpr hx
  · intro hx
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hx 0)
private theorem knf (x : W) (S : Set ((ℝ × ℝ) × ℝ)) :
    ahR x ∈ coordinates '' S ↔
      ((x (Sum.inl 0), x (Sum.inl 1)), x (Sum.inr 0)) ∈ S := by
  constructor
  · rintro ⟨z, hz, heq⟩
    have hz' : z = ((x (Sum.inl 0), x (Sum.inl 1)), x (Sum.inr 0)) :=
      coordinates.injective heq
    exact hz' ▸ hz
  · intro hx
    exact ⟨_, hx, rfl⟩
private theorem abFv (x : W) :
    ahR x ∈ Icc lowerBound upperBound ↔
      (fun i => x (Sum.inl i)) ∈ closedBall (0 : V2) 1 ∧
      (fun i => x (Sum.inr i)) ∈ closedBall (0 : V1) 2 := by
  rw [← m3B, knf]
  exact and_congr (rhX (fun i => x (Sum.inl i)))
    (m3A (fun i => x (Sum.inr i)) (r := 2) (by norm_num))
private theorem iYf (x : W) :
    ahR x ∈ side ↔
      (fun i => x (Sum.inl i)) ∈ sphere (0 : V2) 1 ∧
      (fun i => x (Sum.inr i)) ∈ closedBall (0 : V1) (3 / 2) := by
  rw [side, knf]
  exact and_congr (iYe (fun i => x (Sum.inl i)))
    (m3A (fun i => x (Sum.inr i)) (r := 3 / 2) (by norm_num))
private theorem abFw {x : W}
    (hx : ahR x ∈ frontier (Icc lowerBound upperBound))
    (ht : |x (Sum.inr 0)| < 2) :
    (fun i => x (Sum.inl i)) ∈ sphere (0 : V2) 1 := by
  change ahR x ∈ frontier (Icc frame.lower frame.upper) at hx
  rw [frame.frontier_eq] at hx
  rcases hx with (hx | hx) | hx
  · exact ((iYf x).mp hx).1
  · change ahR x ∈ coordinates '' dhJ (-2) (-(3 / 2)) at hx
    rw [knf] at hx
    rcases hx with hx | hx
    · exact (iYe _).mp hx.1
    · have hh : x (Sum.inr 0) = -2 := hx.2
      rw [hh] at ht
      norm_num at ht
  · change ahR x ∈ coordinates '' dZY (3 / 2) 2 at hx
    rw [knf] at hx
    rcases hx with hx | hx
    · exact (iYe _).mp hx.1
    · have hh : x (Sum.inr 0) = 2 := hx.2
      rw [hh] at ht
      norm_num at ht
variable (L : Submodule ℤ V1) {α : Type*}
  (e : α → Qa (lY (Fin 2) (Fin 1) L) V3)
  (T : dYE L e)
  (region : dgT (Fin 2) (Fin 1) L e (⋃ b, T.surface b))
structure m3C where
  aFi : Set W
  c5O : Bool → Set W
  iYg : aFi = {y | (fun i => y (Sum.inl i)) ∈ closedBall (0 : V2) 1 ∧
    (fun i => y (Sum.inr i)) ∈ closedBall (0 : V1) 2} ∩
      (aU8 (Fin 2) (Fin 1) L) ⁻¹' region.region
  abFx : ∀ b, c5O b =
    {y | (fun i => y (Sum.inl i)) ∈ closedBall (0 : V2) 1 ∧
      (fun i => y (Sum.inr i)) ∈ closedBall (0 : V1) 2} ∩
        (aU8 (Fin 2) (Fin 1) L) ⁻¹' T.surface b
  radius : ℝ
  iYh : 1 < radius
  iYi : radius < 2
  compact : Qf aFi
  abFy : ∀ b, Qf (c5O b)
  ei3 : aFi ⊆ ap1 J
  norm_le : ∀ y ∈ aFi, ‖y‖ ≤ radius
  dJO : aFi ≃ₜ region.region
  gbV : ∀ y : aFi,
    (dJO y : lY (Fin 2) (Fin 1) L) =
      aU8 (Fin 2) (Fin 1) L y
  rhY : ∀ b, c5O b ≃ₜ T.surface b
  abFz : ∀ b (y : c5O b),
    (rhY b y : lY (Fin 2) (Fin 1) L) =
      aU8 (Fin 2) (Fin 1) L y
  e4j : ∀ b, closedBall (0 : V2) 1 ≃ₜ c5O b
  rhZ : ∀ b (x : closedBall (0 : V2) 1),
    T.map b x = aU8 (Fin 2) (Fin 1) L (e4j b x)
  rh0 : ∀ b (x : closedBall (0 : V2) 1),
    (x : V2) ∈ sphere (0 : V2) 1 →
      ahR (e4j b x) = ![x.val 0, x.val 1, bHf b]
  cMQ : ahR '' aFi ⊆ Icc lowerBound upperBound
  du5 : (ahR '' aFi) ∩
    frontier (Icc lowerBound upperBound) = side
  dIv : ∀ b, c5O b ⊆ aFi
  du6 : ∀ b, (ahR '' c5O b) ∩ side = rim b
  rh1 : Disjoint (c5O false) (c5O true)
  iYj : ∀ y ∈ aFi,
    aU8 (Fin 2) (Fin 1) L y ∈ frontier region.region ↔
      ahR y ∈
        (side ∪ ahR '' c5O false) ∪ ahR '' c5O true
theorem aQR.abFA
    [DiscreteTopology L] {h : Qa (V2 × V1) V3}
    (retained : aQR (Fin 2) (Fin 1) L e h) :
    Nonempty (m3C L e T region) := by
  classical
  let c := (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin 2) (Fin 1)
    (fun _ => ℝ)).toHomeomorph
  let C2 : Set (V2 × V1) := closedBall (0 : V2) 1 ×ˢ closedBall (0 : V1) 2
  let pi := aU8 (Fin 2) (Fin 1) L
  let pull (B : Set (V2 × V1)) : (c ⁻¹' B) ≃ₜ B :=
    (c.image (c ⁻¹' B)).trans (Homeomorph.setCongr (c.image_preimage B))
  obtain ⟨P, r, aQg, hP, hr1, hr2, hPr, q, hq⟩ :=
    retained.rh2 region
  have ctR (b : Bool) : Qf (T.surface b) := by
    let : CompactSpace (closedBall (0 : V2) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact isCompact_iff_compactSpace.mpr (T.parametrization b).compactSpace
  have lBS (b : Bool) := retained.m3D
    (T.surface b) (ctR b) (fun _ hx => (T.inside b hx).1)
  choose delta abFB m3E qd hqd using lBS
  let aFi : Set W := c ⁻¹' P
  let ds (b : Bool) : Set W := c ⁻¹' delta b
  let qs : aFi ≃ₜ region.region := (pull P).trans q
  let qds (b : Bool) : ds b ≃ₜ T.surface b := (pull (delta b)).trans (qd b)
  let dp (b : Bool) : closedBall (0 : V2) 1 ≃ₜ ds b :=
    (T.parametrization b).trans (qds b).symm
  have baD (x : W) : x ∈ aFi ↔ c x ∈ C2 ∧ pi x ∈ region.region := by
    change c x ∈ P ↔ _
    rw [aQg]
    rfl
  have hdmem (b : Bool) (x : W) : x ∈ ds b ↔ c x ∈ C2 ∧ pi x ∈ T.surface b := by
    change c x ∈ delta b ↔ _
    rw [abFB b]
    rfl
  have hqs (x : aFi) :
      (qs x : lY (Fin 2) (Fin 1) L) = pi x := by
    exact hq ⟨c x, x.property⟩
  have rh3 (b : Bool) (x : ds b) :
      (qds b x : lY (Fin 2) (Fin 1) L) = pi x := by
    exact hqd b ⟨c x, x.property⟩
  have czb (b : Bool) (x : closedBall (0 : V2) 1) :
      T.map b x = pi (dp b x) := by
    rw [T.map_eq]
    have heq : qds b (dp b x) = T.parametrization b x :=
      (qds b).apply_symm_apply (T.parametrization b x)
    rw [← heq, rh3]
  have hTP (b : Bool) : T.surface b ⊆ region.region := by
    intro x hx
    apply region.compact.isClosed.frontier_subset
    rw [region.frontier_eq]
    exact Or.inl (mem_iUnion.mpr ⟨b, hx⟩)
  have hdP (b : Bool) : ds b ⊆ aFi := by
    intro x hx
    have hm := (hdmem b x).mp hx
    exact (baD x).mpr ⟨hm.1, hTP b hm.2⟩
  have hPC (x : W) (hx : x ∈ aFi) : c x ∈ C2 := ((baD x).mp hx).1
  have hPfree (x : W) (hx : x ∈ aFi) :
      (c x).2 ∈ ball (0 : V1) r := (hPr hx).2
  have iYl (x : W) :
      pi x ∈ frontier (p7 (Fin 2) (Fin 1) L) ↔
        (c x).1 ∈ sphere (0 : V2) 1 := by
    rw [p7, frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero]
    exact and_iff_left (mem_univ _)
  have e4k (x : W) (hx : c x ∈ C2) :
      pi x ∈ aCn (Fin 2) (Fin 1) L (3 / 2) ↔
        ahR x ∈ side := by
    constructor
    · rintro ⟨z, hz, iYm⟩
      have hzC : z ∈ C2 := ⟨sphere_subset_closedBall hz.1,
        closedBall_subset_closedBall (by norm_num : (3 / 2 : ℝ) ≤ 2) hz.2⟩
      have heq : z = c x := retained.cEw hzC hx iYm
      apply (iYf x).mpr
      change (c x).1 ∈ sphere (0 : V2) 1 ∧
        (c x).2 ∈ closedBall (0 : V1) (3 / 2)
      rw [← heq]
      exact hz
    · intro hs
      exact ⟨c x, (iYf x).mp hs, rfl⟩
  have fVc (b : Bool) (x : closedBall (0 : V2) 1)
      (hx : (x : V2) ∈ sphere (0 : V2) 1) :
      ahR (dp b x) = ![x.val 0, x.val 1, bHf b] := by
    let z : V2 × V1 := (x, fun _ => bHf b)
    have hzC : z ∈ C2 := by
      refine ⟨x.property, ?_⟩
      apply (m3A _ (by norm_num : (0 : ℝ) ≤ 2)).mp
      cases b <;> norm_num [z, bHf]
    have heq : c (dp b x) = z := retained.cEw
      (hPC _ (hdP b (dp b x).property)) hzC
        ((czb b x).symm.trans (T.brW b x hx))
    exact congrArg (fun z : V2 × V1 => ![z.1 0, z.1 1, z.2 0]) heq
  have hnorm (x : W) (hx : x ∈ aFi) : ‖x‖ ≤ r := by
    apply (pi_norm_le_iff_of_nonneg (le_trans (by norm_num) hr1.le)).mpr
    intro i
    rcases i with i | i
    · exact (norm_le_pi_norm (c x).1 i).trans
        ((mem_closedBall_zero_iff.mp (hPC x hx).1).trans hr1.le)
    · exact (norm_le_pi_norm (c x).2 i).trans
        (mem_ball_zero_iff.mp (hPfree x hx)).le
  have agg : ahR '' aFi ⊆ Icc lowerBound upperBound := by
    rintro _ ⟨x, hx, rfl⟩
    exact (abFv x).mpr (hPC x hx)
  have abFC : side ⊆ frontier (Icc lowerBound upperBound) := by
    intro x hx
    exact frame.frontier_eq.symm.subset (Or.inl (Or.inl hx))
  have kS : (ahR '' aFi) ∩
      frontier (Icc lowerBound upperBound) = side := by
    apply Subset.antisymm
    · rintro y ⟨⟨x, hx, rfl⟩, cW⟩
      have ht : |x (Sum.inr 0)| < 2 := by
        have ht' := (norm_le_pi_norm (c x).2 0).trans_lt
          ((mem_ball_zero_iff.mp (hPfree x hx)).trans hr2)
        change ‖x (Sum.inr 0)‖ < 2 at ht'
        rw [Real.norm_eq_abs] at ht'
        exact ht'
      have hb : pi x ∈ frontier (p7 (Fin 2) (Fin 1) L) :=
        (iYl x).mpr (abFw cW ht)
      exact (e4k x (hPC x hx)).mp
        (region.gTx.subset ⟨((baD x).mp hx).2, hb⟩)
    · intro y hy
      let x : W := ahR.symm y
      have hxy : ahR x = y := ahR.apply_symm_apply y
      have hs : ahR x ∈ side := hxy.symm ▸ hy
      have hc : c x ∈ C2 := by
        have hv := (iYf x).mp hs
        exact ⟨sphere_subset_closedBall hv.1,
          closedBall_subset_closedBall (by norm_num : (3 / 2 : ℝ) ≤ 2) hv.2⟩
      have hp : pi x ∈ region.region :=
        (region.gTx.symm.subset ((e4k x hc).mpr hs)).1
      exact ⟨⟨x, (baD x).mpr ⟨hc, hp⟩, hxy⟩, abFC hy⟩
  have eey (b : Bool) : (ahR '' ds b) ∩ side = rim b := by
    apply Subset.antisymm
    · rintro _ ⟨⟨y, hy, rfl⟩, hs⟩
      let x := (dp b).symm ⟨y, hy⟩
      have hxy : (dp b x : W) = y :=
        congrArg Subtype.val ((dp b).apply_symm_apply ⟨y, hy⟩)
      have hval : (T.parametrization b x : lY (Fin 2) (Fin 1) L) =
          pi y := by
        rw [← T.map_eq, czb, hxy]
      have hxs : (x : V2) ∈ sphere (0 : V2) 1 := by
        apply (T.e16 b x).mp
        rw [hval]
        exact (iYl y).mpr ((iYf y).mp hs).1
      have hb := fVc b x hxs
      rw [hxy] at hb
      rw [hb]
      exact ⟨((x.val 0, x.val 1), bHf b),
        ⟨(iYe x).mpr hxs, rfl⟩, rfl⟩
    · intro y hy
      have hs : y ∈ side := ((source.du6 b).symm.subset hy).2
      obtain ⟨z, hz, rfl⟩ := hy
      let u : V2 := ![z.1.1, z.1.2]
      have hu : u ∈ sphere (0 : V2) 1 := (iYe u).mp hz.1
      let ub : closedBall (0 : V2) 1 := ⟨u, sphere_subset_closedBall hu⟩
      have heq : ahR (dp b ub) = coordinates z := by
        rw [fVc b ub hu]
        ext i
        fin_cases i
        · rfl
        · rfl
        · exact hz.2.symm
      exact ⟨⟨dp b ub, (dp b ub).property, heq⟩, hs⟩
  have hdis : Disjoint (ds false) (ds true) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp T.disjoint ((hdmem false x).mp hx).2
      ((hdmem true x).mp hy).2
  have aaW (x : W) (hx : x ∈ aFi) :
      pi x ∈ frontier region.region ↔ ahR x ∈
        (side ∪ ahR '' ds false) ∪ ahR '' ds true := by
    rw [region.frontier_eq]
    constructor
    · rintro (hd | ha)
      · obtain ⟨b, hb⟩ := mem_iUnion.mp hd
        have hb' : ahR x ∈ ahR '' ds b :=
          mem_image_of_mem ahR ((hdmem b x).mpr ⟨hPC x hx, hb⟩)
        cases b with
        | false => exact Or.inl (Or.inr hb')
        | true => exact Or.inr hb'
      · exact Or.inl (Or.inl ((e4k x (hPC x hx)).mp ha))
    · rintro ((hs | hf) | ht)
      · exact Or.inr ((e4k x (hPC x hx)).mpr hs)
      · obtain ⟨y, hy, heq⟩ := hf
        have hyx : y = x := ahR.injective heq
        exact Or.inl (mem_iUnion.mpr ⟨false, ((hdmem false x).mp (hyx ▸ hy)).2⟩)
      · obtain ⟨y, hy, heq⟩ := ht
        have hyx : y = x := ahR.injective heq
        exact Or.inl (mem_iUnion.mpr ⟨true, ((hdmem true x).mp (hyx ▸ hy)).2⟩)
  refine ⟨{
    aFi := aFi
    c5O := ds
    iYg := Set.ext baD
    abFx := fun b => Set.ext (hdmem b)
    radius := r
    iYh := hr1
    iYi := hr2
    compact := c.isCompact_preimage.mpr hP
    abFy := fun b => c.isCompact_preimage.mpr (m3E b)
    ei3 := ?_
    norm_le := hnorm
    dJO := qs
    gbV := hqs
    rhY := qds
    abFz := rh3
    e4j := dp
    rhZ := czb
    rh0 := fVc
    cMQ := agg
    du5 := kS
    dIv := hdP
    du6 := eey
    rh1 := hdis
    iYj := aaW
  }⟩
  intro x hx i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
  have hbound := (norm_le_pi_norm (c x).1 j).trans
    (mem_closedBall_zero_iff.mp (hPC x hx).1)
  change ‖x (Sum.inl j)‖ ≤ 1 at hbound
  rw [Real.norm_eq_abs] at hbound
  exact hbound
end PoincareMT.aY
end
section
open Set Metric Geometry alF
namespace PoincareMT.aY.a57
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
private noncomputable def gbX (b : Bool) : V2 →ᴬ[ℝ] V3 :=
  coordinates.toContinuousAffineMap.comp
    ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearMap.toContinuousAffineMap.prod
      (ContinuousAffineMap.const ℝ V2 (bHf b)))
private theorem rib (b : Bool) (x : V2) :
    gbX b x = ![x 0, x 1, bHf b] := rfl
private theorem abFO (b : Bool) :
    gbX b '' closedBall (0 : V2) 1 = source.disk b := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hb (i : Fin 2) : |x i| ≤ 1 := by
      simpa only [Real.norm_eq_abs] using
        (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mp
          (mem_closedBall_zero_iff.mp hx) i
    exact ⟨((x 0, x 1), bHf b),
      ⟨⟨abs_le.mp (hb 0), abs_le.mp (hb 1)⟩, rfl⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    change p.1 ∈ base 1 ∧ p.2 = bHf b at hp
    refine ⟨![p.1.1, p.1.2], ?_, ?_⟩
    · apply mem_closedBall_zero_iff.mpr
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
      intro i
      fin_cases i
      · exact Real.norm_eq_abs _ ▸ abs_le.mpr hp.1.1
      · exact Real.norm_eq_abs _ ▸ abs_le.mpr hp.1.2
    · rw [rib, a33, hp.2]
      rfl
private theorem abFP (b : Bool) : Function.Injective (gbX b) := by
  intro x y h
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1
private theorem rie (b : Bool) :
    fF (gbX b) (closedBall (0 : V2) 1) := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKC, _⟩, _⟩, _⟩ :=
    arl (ι := Fin 2)
  exact ⟨K, hK, hKC, K.wY (gbX b)⟩
theorem abFQ (b : Bool) :
    ∃ e : closedBall (0 : V2) 1 ≃ₜ source.disk b,
      e.f8 ∧
      (∀ x : closedBall (0 : V2) 1,
        (e x : V3) = ![x.val 0, x.val 1, bHf b]) ∧
      (∀ x : closedBall (0 : V2) 1,
        (e x : V3) ∈ rim b ↔ (x : V2) ∈ sphere (0 : V2) 1) := by
  obtain ⟨f, _, aeh⟩ := (rie b).akI
    (abFP b).injOn
  let e := f.trans (Homeomorph.setCongr (abFO b))
  have heval (x : closedBall (0 : V2) 1) : (e x : V3) = gbX b x := aeh x
  refine ⟨e, ⟨gbX b, rie b, heval⟩,
    fun x => (heval x).trans (rib b x), ?_⟩
  intro x
  have hbound (i : Fin 2) : |x.val i| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using
      (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mp
        (mem_closedBall_zero_iff.mp x.property) i
  have hnorm : ‖(x : V2)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property
  rw [heval]
  change coordinates ((x.val 0, x.val 1), bHf b) ∈
    coordinates '' bzh (bHf b) ↔ (x : V2) ∈ sphere (0 : V2) 1
  rw [coordinates.injective.mem_set_image]
  change (x.val 0, x.val 1) ∈ bgk 1 ∧ bHf b = bHf b ↔ _
  simp only [and_true, bgk, mem_union, mem_prod, mem_insert_iff,
    mem_singleton_iff, mem_Icc]
  rw [mem_sphere_zero_iff_norm]
  constructor
  · rintro (⟨hx, _⟩ | ⟨_, hx⟩)
    · have hle := norm_le_pi_norm (x : V2) 0
      rcases hx with hx | hx <;> rw [hx] at hle <;> norm_num at hle <;> linarith
    · have hle := norm_le_pi_norm (x : V2) 1
      rcases hx with hx | hx <;> rw [hx] at hle <;> norm_num at hle <;> linarith
  · intro hx
    by_cases hzero : x.val 0 = -1 ∨ x.val 0 = 1
    · exact Or.inl ⟨hzero, abs_le.mp (hbound 1)⟩
    by_cases hone : x.val 1 = -1 ∨ x.val 1 = 1
    · exact Or.inr ⟨abs_le.mp (hbound 0), hone⟩
    have hlt : ‖(x : V2)‖ < 1 := by
      apply (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)).mpr
      intro i
      fin_cases i
      · rw [Real.norm_eq_abs, abs_lt]
        have hb := abs_le.mp (hbound 0)
        push Not at hzero
        exact ⟨lt_of_le_of_ne hb.1 hzero.1.symm, lt_of_le_of_ne hb.2 hzero.2⟩
      · rw [Real.norm_eq_abs, abs_lt]
        have hb := abs_le.mp (hbound 1)
        push Not at hone
        exact ⟨lt_of_le_of_ne hb.1 hone.1.symm, lt_of_le_of_ne hb.2 hone.2⟩
    linarith
end PoincareMT.aY.a57
end
section
open Set Metric Geometry
namespace PoincareMT.aY
namespace afP
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "V" => ((Fin 1 ⊕ Fin 2) → ℝ)
local notation "W" => (ℝ × (ℝ × ℝ))
local notation "J" => Finset.univ.map (Function.Embedding.inl : Fin 1 ↪ Fin 1 ⊕ Fin 2)
local notation "D" => ap1 J
noncomputable def du7 (A : V ≃ₜ V) : W ≃ₜ W :=
  ahR.symm.toHomeomorph.trans (A.trans ahR.toHomeomorph)
theorem m6f (A : V ≃ₜ V) (x : V) :
    du7 A (ahR x) = ahR (A x) := by
  change ahR (A (ahR.symm (ahR x))) = _
  rw [ahR.symm_apply_apply]
private theorem kod (A : V ≃ₜ V) (P : Set V) :
    du7 A '' (ahR '' P) = ahR '' (A '' P) := by
  rw [image_image, image_image]
  congr 1
  funext x
  exact m6f A x
theorem rli : ahR '' closedBall (0 : V) 1 =
    Icc (-1 : ℝ) 1 ×ˢ closedBall (0 : ℝ × ℝ) 1 := by
  have hball : ahR '' closedBall (0 : V) 1 = closedBall (0 : W) 1 := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      simpa only [mem_closedBall_zero_iff, e4z] using hx
    · intro y hy
      refine ⟨ahR.symm y, ?_, ahR.apply_symm_apply y⟩
      have hn := e4z (ahR.symm y)
      rw [ahR.apply_symm_apply] at hn
      exact mem_closedBall_zero_iff.mpr (hn.symm ▸ mem_closedBall_zero_iff.mp hy)
  rw [hball]
  ext x
  simp only [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff,
    Real.norm_eq_abs, mem_prod, mem_Icc, abs_le]
theorem abNr (A : V ≃ₜ V)
    (bJS : ∀ x : V, 2 ≤ ‖x‖ → A x = x)
    (bKI : EqOn A id (Dᶜ ∪ frontier D)) :
    EqOn (du7 A) id (interior aoP)ᶜ ∧
      du7 A '' aoP = aoP := by
  let B0 : Set V := ahR ⁻¹' aoP
  have hsub : D ∩ closedBall (0 : V) 2 ⊆ B0 := by
    intro x hx
    refine ⟨abs_le.mp (hx.1 (Sum.inl 0)
      (Finset.mem_map.mpr ⟨0, Finset.mem_univ _, rfl⟩)), ?_⟩
    apply mem_closedBall_zero_iff.mpr
    change max ‖x (Sum.inr 0)‖ ‖x (Sum.inr 1)‖ ≤ 2
    exact max_le ((norm_le_pi_norm x _).trans (mem_closedBall_zero_iff.mp hx.2))
      ((norm_le_pi_norm x _).trans (mem_closedBall_zero_iff.mp hx.2))
  have hfix : EqOn A id (interior B0)ᶜ := by
    intro x hx
    by_cases hn : 2 ≤ ‖x‖
    · exact bJS x hn
    by_cases hxi : x ∈ interior D
    · have hi : x ∈ interior (D ∩ closedBall (0 : V) 2) := by
        rw [interior_inter]
        exact ⟨hxi, ball_subset_interior_closedBall (mem_ball_zero_iff.mpr (lt_of_not_ge hn))⟩
      exact (hx (interior_mono hsub hi)).elim
    by_cases hxd : x ∈ D
    · exact bKI (Or.inr ⟨subset_closure hxd, hxi⟩)
    · exact bKI (Or.inl hxd)
  have aar : EqOn (du7 A) id (interior aoP)ᶜ := by
    intro x hx
    have hx' : ahR.symm x ∉ interior B0 := by
      change ahR.symm x ∉ interior (ahR.toHomeomorph ⁻¹' aoP)
      rw [← ahR.toHomeomorph.preimage_interior]
      change ahR (ahR.symm x) ∉ interior aoP
      rw [ahR.apply_symm_apply]
      exact hx
    change ahR (A (ahR.symm x)) = x
    rw [hfix hx']
    exact ahR.apply_symm_apply x
  exact ⟨aar, (du7 A).fxp
    (fun _ hx => aar (fun hi => hx (interior_subset hi)))⟩
private theorem abNs :
    c8 W (closedBall (0 : V3) 1) (sphere (0 : V3) 1) := by
  have oq := (aa2 (by norm_num : (-1 : ℝ) < 1)).prod
    (alF.b22 (by norm_num : (0 : ℝ) < 1))
  let c : W ≃L[ℝ] V3 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  obtain ⟨f, hf, hfb⟩ := oq.aXz c
  apply oq.bnm sphere_subset_closedBall f.symm hf.symm
  intro x
  have h := hfb (f.symm x)
  rw [f.apply_symm_apply, frontier_closedBall _ one_ne_zero] at h
  exact h.symm
private theorem abNt :
    ∃ v : (Icc (-1 : ℝ) 1 ×ˢ sphere (0 : V2) 1) ≃ₜ cdl,
      v.f8 ∧ ∀ x : Icc (-1 : ℝ) 1 ×ˢ sphere (0 : V2) 1,
        (v x : V1 × V2) = (fun _ => x.val.1, x.val.2) := by
  let a : (V1 × V2) ≃ᴬ[ℝ] (ℝ × V2) :=
    ((ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ)).prodCongr
      (ContinuousLinearEquiv.refl ℝ V2)).toContinuousAffineEquiv
  have hmem (x : V1 × V2) : a x ∈ Icc (-1 : ℝ) 1 ×ˢ sphere (0 : V2) 1 ↔
      x ∈ cdl := by
    change (x.1 0 ∈ Icc (-1 : ℝ) 1 ∧ x.2 ∈ sphere (0 : V2) 1) ↔ _
    change _ ↔ (x.1 ∈ closedBall (0 : V1) 1 ∧ x.2 ∈ sphere (0 : V2) 1)
    rw [mem_closedBall_zero_iff, ← gbW, Real.norm_eq_abs]
    exact and_congr abs_le.symm Iff.rfl
  have him : a '' cdl = Icc (-1 : ℝ) 1 ×ˢ sphere (0 : V2) 1 := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact (hmem x).mpr hx
    · intro y hy
      exact ⟨a.symm y, (hmem _).mp ((a.apply_symm_apply y).symm ▸ hy), a.apply_symm_apply y⟩
  let u := (a.toHomeomorph.image cdl).trans (Homeomorph.setCongr him)
  obtain ⟨K, hK, hKs⟩ := m6g
  have hu : u.f8 :=
    ⟨a, ⟨K, hK, hKs, K.wY a.toContinuousAffineMap⟩, fun _ => rfl⟩
  exact ⟨u.symm, hu.symm, fun _ => rfl⟩
end afP
open afP
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "V" => ((Fin 1 ⊕ Fin 2) → ℝ)
local notation "W" => (ℝ × (ℝ × ℝ))
local notation "J" => Finset.univ.map (Function.Embedding.inl : Fin 1 ↪ Fin 1 ⊕ Fin 2)
local notation "D" => ap1 J
variable {L : Submodule ℤ V2} [DiscreteTopology L] {α γ β : Type*}
  {e : α → Qa (lY (Fin 1) (Fin 2) L) V3}
  {T : dID L e}
  {region : dgT (Fin 1) (Fin 2) L e T.surface}
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
structure m4N
    (geometry : iYn L e T region) (A : V ≃ₜ V) where
  ball : c8 W (ahR '' (A '' geometry.aFi))
    ((ahR '' (A '' geometry.b3J)) ∪ aV2)
  cMQ : ahR '' (A '' geometry.aFi) ⊆ aoP
  fxs : Qf (ahR '' (A '' geometry.b3J))
  du5 : (ahR '' (A '' geometry.aFi)) ∩ frontier aoP =
    aV2
  fxt : (ahR '' (A '' geometry.b3J)) ∩ frontier aoP =
    bc7
  rjp : EqOn (du7 A) id (interior aoP)ᶜ
  rjq : du7 A '' aoP = aoP
  parameter : cdl ≃ₜ ahR '' (A '' geometry.b3J)
  f9Q : parameter.f8
  abNu : ∀ x : cdl,
    (parameter x : W) = ahR (A (geometry.eEb x))
  euB : (Icc (-1 : ℝ) 1 ×ˢ sphere (0 : V2) 1) ≃ₜ
    ahR '' (A '' geometry.b3J)
  euB_PL : euB.f8
  euB_eq : ∀ x : Icc (-1 : ℝ) 1 ×ˢ sphere (0 : V2) 1,
    (euB x : W) = ahR (A (geometry.eEb
      ⟨(fun _ => x.val.1, x.val.2), by
        refine ⟨mem_closedBall_zero_iff.mpr ?_, x.property.2⟩
        rw [← gbW, Real.norm_eq_abs]
        exact abs_le.mpr x.property.1⟩))
  tau : aNn ≃ₜ ahR '' (A '' geometry.b3J)
  m4O : tau.f8
  abNw : ∀ x : cdl, ∀ hx : btB x ∈ aNn,
    (tau ⟨btB x, hx⟩ : W) = parameter x
  rjs : ∀ x : Icc (-1 : ℝ) 1 ×ˢ sphere (0 : V2) 1,
    ∀ hx : cp0 x ∈ aNn,
      (tau ⟨cp0 x, hx⟩ : W) = euB x
  m4P : ∀ x : aNn, (x : W) ∈ bc7 → (tau x : W) = x
  b6I : Qf (du7 A ''
    (Icc (-1 : ℝ) 1 ×ˢ closedBall (0 : ℝ × ℝ) 1))
  bem : du7 A '' (Icc (-1 : ℝ) 1 ×ˢ closedBall (0 : ℝ × ℝ) 1) ⊆
    ahR '' (A '' geometry.aFi)
  iYp : Disjoint
    (du7 A '' (Icc (-1 : ℝ) 1 ×ˢ closedBall (0 : ℝ × ℝ) 1))
    (ahR '' (A '' geometry.b3J))
theorem iYn.abKf
    (geometry : iYn L e T region)
    (ball : aiV (Fin 1) (Fin 2) L e region.region)
    (e' : γ → Qa X V3)
    (d : β → Qa X V3)
    (hd : aex (Fin 1) (Fin 2) L d)
    (N : Set X)
    (aro : aIT e e' (ContinuousMap.id R)
      ((Subtype.val : R → X) ⁻¹' N))
    (g : abh (Fin 1) (Fin 2) L ≃ₜ abh (Fin 1) (Fin 2) L)
    (hg : bbz e' d
      (bjS (Fin 1) (Fin 2) L g))
    (G : D ≃ₜ D)
    (hG : ∀ y, ((bgs (Fin 1) (Fin 2) (G y)).1,
        QuotientAddGroup.mk (bgs (Fin 1) (Fin 2) (G y)).2) =
      g ((bgs (Fin 1) (Fin 2) y).1,
        QuotientAddGroup.mk (bgs (Fin 1) (Fin 2) y).2))
    (p : Qa V V) (hps : p.source = univ)
    (hp : k7 p p.source)
    (A : V ≃ₜ V) (hA : ∀ y : D, A (p y) = p (G y))
    (ba3 : EqOn p id geometry.aFi)
    (hPN : ∀ y ∈ geometry.aFi, aU8 (Fin 1) (Fin 2) L y ∈ N)
    (bJS : ∀ x : V, 2 ≤ ‖x‖ → A x = x)
    (bKI : EqOn A id (Dᶜ ∪ frontier D)) :
    Nonempty (m4N geometry A) := by
  classical
  let B : Set W := ahR '' (A '' geometry.aFi)
  let Z : Set W := ahR '' (A '' geometry.b3J)
  let H := du7 A
  obtain ⟨auH, hHL⟩ := abNr A bJS bKI
  have bDZ : EqOn H id (frontier aoP) := fun _ hx => auH hx.2
  have abNx : aV2 ⊆ frontier aoP := by
    intro x hx
    exact (geometry.du5.symm.subset hx).2
  have koe : EqOn H id aV2 := fun _ hx => bDZ (abNx hx)
  have iJu : H '' aV2 = aV2 := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rwa [koe hx]
    · intro x hx
      exact ⟨x, hx, koe hx⟩
  have fSG (x : V) : ahR (A x) ∈ aV2 ↔
      ahR x ∈ aV2 := by
    have hh : H (ahR x) ∈ H '' aV2 ↔
        ahR x ∈ aV2 := H.injective.mem_set_image
    rw [iJu] at hh
    simpa only [H, m6f] using hh
  have fxw (x : V) : ahR (A x) ∈ Z ↔
      ahR x ∈ ahR '' geometry.b3J := by
    change ahR (A x) ∈ ahR '' (A '' geometry.b3J) ↔ _
    rw [ahR.injective.mem_set_image, A.injective.mem_set_image,
      ahR.injective.mem_set_image]
  have hBsub : Z ∪ aV2 ⊆ B := by
    apply union_subset (image_mono (image_mono geometry.iYo))
    intro x hx
    have aJB : x ∈ ahR '' geometry.aFi :=
      (geometry.du5.symm.subset hx).1
    rw [← afP.kod A geometry.aFi]
    exact ⟨x, aJB, koe hx⟩
  let u : closedBall (0 : V3) 1 ≃ₜ geometry.aFi :=
    ball.ball.parametrization.trans geometry.dJO.symm
  have iY7 (x : closedBall (0 : V3) 1) :
      ball.ball.map x = aU8 (Fin 1) (Fin 2) L (u x) := by
    rw [ball.ball.map_eq]
    have hq := geometry.gbV (u x)
    rw [show geometry.dJO (u x) = ball.ball.parametrization x from
      geometry.dJO.apply_symm_apply (ball.ball.parametrization x)] at hq
    exact hq
  have huA : (u.trans (A.image geometry.aFi)).f8 :=
    m5Z e e' d hd N aro g hg G hG p hps hp A hA
      geometry.aFi geometry.ei3 ba3 hPN u ball.ball.map
      ball.ball.afd iY7
  let v : closedBall (0 : V3) 1 ≃ₜ B :=
    (u.trans (A.image geometry.aFi)).trans
      (ahR.toHomeomorph.image (A '' geometry.aFi))
  have hv : v.f8 := by
    obtain ⟨f, hf, hval⟩ := huA
    exact ⟨fun x => ahR (f x), hf.postcomp ahR.toContinuousAffineMap,
      fun x => congrArg ahR (hval x)⟩
  have cQZ (x : closedBall (0 : V3) 1) :
      (v x : W) ∈ Z ∪ aV2 ↔ (x : V3) ∈ sphere (0 : V3) 1 := by
    change (ahR (A (u x)) ∈ Z ∨
      ahR (A (u x)) ∈ aV2) ↔ _
    rw [fxw, fSG]
    change ahR (u x) ∈ (ahR '' geometry.b3J) ∪
      aV2 ↔ (x : V3) ∈ sphere (0 : V3) 1
    rw [← geometry.iYj (u x) (u x).property,
      ← iY7, ball.ball.map_eq]
    exact ball.ball.aBy x
  have hball : c8 W B (Z ∪ aV2) := by
    apply afP.abNs.bnm hBsub v.symm hv.symm
    intro y
    have h := cQZ (v.symm y)
    rw [v.apply_symm_apply] at h
    exact h
  obtain ⟨K, hK, hKs⟩ := m6g
  let uK : K.space ≃ₜ geometry.b3J :=
    (Homeomorph.setCongr hKs).trans geometry.eEb
  have hfK : e5 e T.map K.space := by rw [hKs]; exact T.afd
  have m53 (x : K.space) : T.map x =
      aU8 (Fin 1) (Fin 2) L (uK x) :=
    geometry.rh6 (Homeomorph.setCongr hKs x)
  obtain ⟨f, hf, hval⟩ := rk0
    e e' d hd N aro g hg G hG p hps hp A hA geometry.b3J
    (geometry.iYo.trans geometry.ei3) (ba3.mono geometry.iYo)
    (fun y hy => hPN y (geometry.iYo hy)) K hK uK T.map hfK m53
  let param : cdl ≃ₜ Z :=
    (geometry.eEb.trans (A.image geometry.b3J)).trans
      (ahR.toHomeomorph.image (A '' geometry.b3J))
  have u7 : param.f8 := by
    refine ⟨fun x => ahR (f x), ?_, ?_⟩
    · have hf' := hf.postcomp ahR.toContinuousAffineMap
      rwa [hKs] at hf'
    · intro x
      exact congrArg ahR (hval ⟨x, hKs.symm ▸ x.property⟩)
  obtain ⟨std, hstd, gW0⟩ := rh9
  let tau : aNn ≃ₜ Z := std.symm.trans param
  have kB : tau.f8 := hstd.symm.trans u7
  have rlj (x : cdl) (hx : btB x ∈ aNn) :
      (tau ⟨btB x, hx⟩ : W) = param x := by
    have heq : (⟨btB x, hx⟩ : aNn) = std x :=
      Subtype.ext (gW0 x).symm
    change (param (std.symm ⟨btB x, hx⟩) : W) = _
    rw [heq, std.symm_apply_apply]
  have abNy (x : aNn) (hx : (x : W) ∈ bc7) :
      (tau x : W) = x := by
    let z := std.symm x
    have hzx : btB z = (x : W) :=
      (gW0 z).symm.trans (congrArg Subtype.val (std.apply_symm_apply x))
    have hz : z.val.1 ∈ sphere (0 : V1) 1 :=
      (m3H z).mp (hzx.symm ▸ hx)
    change ahR (A (geometry.eEb z)) = (x : W)
    rw [← m6f, geometry.rh7 z hz, hzx]
    exact koe ⟨hx.1, sphere_subset_closedBall hx.2⟩
  obtain ⟨unit, hunit, rlm⟩ := afP.abNt
  have kS (P : Set V) (S : Set W)
      (hPS : (ahR '' P) ∩ frontier aoP = S) :
      (ahR '' (A '' P)) ∩ frontier aoP = S := by
    rw [← afP.kod A P]
    apply Subset.antisymm
    · rintro x ⟨⟨y, hy, hyx⟩, hxf⟩
      have heq : y = x := H.injective (hyx.trans (bDZ hxf).symm)
      exact hPS.subset ⟨heq ▸ hy, hxf⟩
    · intro x hx
      have hx' := hPS.symm.subset hx
      exact ⟨⟨x, hx'.1, bDZ hx'.2⟩, hx'.2⟩
  have cBv : H '' (Icc (-1 : ℝ) 1 ×ˢ closedBall (0 : ℝ × ℝ) 1) =
      ahR '' (A '' closedBall (0 : V) 1) := by
    rw [← rli]
    exact afP.kod A _
  refine ⟨{
    ball := hball
    cMQ := ?_
    fxs := (geometry.fxs.image A.continuous).image
      ahR.continuous
    du5 := kS _ _ geometry.du5
    fxt := kS _ _ geometry.fxt
    rjp := auH
    rjq := hHL
    parameter := param
    f9Q := u7
    abNu := fun _ => rfl
    euB := unit.trans param
    euB_PL := hunit.trans u7
    euB_eq := ?_
    tau := tau
    m4O := kB
    abNw := rlj
    rjs := ?_
    m4P := abNy
    b6I := (isCompact_Icc.prod (isCompact_closedBall _ _)).image H.continuous
    bem := ?_
    iYp := ?_
  }⟩
  · rw [← afP.kod A geometry.aFi, ← hHL]
    exact image_mono geometry.cMQ
  · intro x
    change ahR (A (geometry.eEb (unit x))) = _
    apply congrArg (fun z : cdl =>
      ahR (A (geometry.eEb z)))
    exact Subtype.ext (rlm x)
  · intro x hx
    have heq : btB (unit x) = cp0 x := by
      rw [rlm x]
      rfl
    have h := rlj (unit x) (heq.symm ▸ hx)
    have hsub : (⟨btB (unit x), heq.symm ▸ hx⟩ : aNn) =
        ⟨cp0 x, hx⟩ := Subtype.ext heq
    rwa [hsub] at h
  · rw [cBv]
    exact image_mono (image_mono geometry.bem)
  · rw [cBv]
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, ⟨u, hu, rfl⟩, rfl⟩ ⟨y, ⟨v, hv, rfl⟩, heq⟩
    have hvu : v = u := A.injective (ahR.injective heq)
    exact Set.disjoint_left.mp geometry.iYp hu (hvu ▸ hv)
end PoincareMT.aY
end
