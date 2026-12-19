/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part291
import PoincareCore.Part290
import PoincareCore.Part287
import PoincareCore.Part292
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => NormedSpace
local notation:max "Qe" => ContMDiffOn
local notation:max "Qf" => EuclideanSpace
local notation:max "Qg" => LinearIndependent
local notation:max "Qh" => Diffeomorph
local notation:max "Qi" => AddCircle
local notation:max "Qj" => FundamentalGroup
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface
theorem n2z
    (a : Plane) (d : Bool → Plane) (l : Plane →ᵃ[ℝ] ℝ)
    (hl : Function.Surjective l) (ha : l a = 0)
    (hd : ∀ j, d j ≠ 0) (hld : l.linear (d false) = 0)
    (hpos : ∀ c : ℝ, 0 < c → d true ≠ c • d false)
    (hind : ¬ Qg ℝ (![d false, d true] : Fin 2 → Plane)) :
    (⋃ j : Bool, (fun t : ℝ => a + t • d j) '' Ici (0 : ℝ)) = {z | l z = 0} := by
  obtain ⟨c, hc, he⟩ :=
    (kQo (hd false) (hd true) hpos).resolve_left hind
  have hu : (⋃ j : Bool, (fun t : ℝ => a + t • d j) '' Ici (0 : ℝ)) =
      ((fun t : ℝ => a + t • d false) '' Ici (0 : ℝ)) ∪
        ((fun t : ℝ => a + t • d true) '' Ici (0 : ℝ)) := by
    ext z
    constructor
    · intro h
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      cases j
      · exact Or.inl hj
      · exact Or.inr hj
    · rintro (h | h)
      · exact mem_iUnion.mpr ⟨false, h⟩
      · exact mem_iUnion.mpr ⟨true, h⟩
  rw [hu, he, s69 a (d false) hc]
  exact s7a l hl ha (hd false) hld
namespace aeO.aqm
variable {S : Type*} [Qb S] [T2Space S]
  [ChartedSpace Plane S] [IsManifold (𝓡 2) ∞ S]
  {r : S → ℝ} {p : S} {P : aeO r p}
  {x : Bool × Bool → S} (B : aqm P x)
omit [T2Space S] in
theorem jkZ (i j : Bool) :
    B.bma (i, j) (chartAt Plane (x (i, j)) (B.akN i)) = 0 ∧
      B.bma (i, j) (chartAt Plane (x (i, j)) (B.akO j)) = 0 := by
  have h₁ := (B.ceX (i, j)).2
    (left_mem_affineSegment ℝ
      (chartAt Plane (x (i, j)) (P.aBb (i, j) (B.scale, 0)))
      (chartAt Plane (x (i, j)) (P.aBb (i, j) (0, B.scale))))
  have h₂ := (B.ceX (i, j)).2
    (right_mem_affineSegment ℝ
      (chartAt Plane (x (i, j)) (P.aBb (i, j) (B.scale, 0)))
      (chartAt Plane (x (i, j)) (P.aBb (i, j) (0, B.scale))))
  constructor
  · simpa only [mem_ofPred_eq, B.dyi] using h₁
  · simpa only [mem_ofPred_eq, B.dyj] using h₂
theorem s7b (i : Bool) (v : S)
    (lC : ∀ j, x (i, j) = v)
    (hind : ¬ Qg ℝ
      (![chartAt Plane v (B.akO false) - chartAt Plane v (B.akN i),
        chartAt Plane v (B.akO true) - chartAt Plane v (B.akN i)] :
          Fin 2 → Plane)) :
    (⋃ j : Bool, (fun t : ℝ => chartAt Plane v (B.akN i) + t •
      (chartAt Plane v (B.akO j) - chartAt Plane v (B.akN i))) ''
        Ici (0 : ℝ)) = {z | B.bma (i, false) z = 0} := by
  let F := chartAt Plane v
  let l := B.bma (i, false)
  have he := B.jkZ i false
  rw [lC false] at he
  apply n2z
    (F (B.akN i)) (fun j => F (B.akO j) - F (B.akN i)) l
    (B.ceX (i, false)).1 he.1 _ _
    (fun c hc => B.n2A i v lC hc) hind
  · intro j
    have h := B.jk0 (i, j)
    simp only [lC, B.dyi, B.dyj] at h
    exact sub_ne_zero.mpr (Ne.symm h)
  · change l.linear (F (B.akO false) -ᵥ F (B.akN i)) = 0
    rw [l.linearMap_vsub, vsub_eq_sub, he.1, he.2, sub_self]
theorem s7c (i : Bool) (v : S)
    (lC : ∀ j, x (j, i) = v)
    (hind : ¬ Qg ℝ
      (![chartAt Plane v (B.akN false) - chartAt Plane v (B.akO i),
        chartAt Plane v (B.akN true) - chartAt Plane v (B.akO i)] :
          Fin 2 → Plane)) :
    (⋃ j : Bool, (fun t : ℝ => chartAt Plane v (B.akO i) + t •
      (chartAt Plane v (B.akN j) - chartAt Plane v (B.akO i))) ''
        Ici (0 : ℝ)) = {z | B.bma (false, i) z = 0} := by
  let F := chartAt Plane v
  let l := B.bma (false, i)
  have he := B.jkZ false i
  rw [lC false] at he
  apply n2z
    (F (B.akO i)) (fun j => F (B.akN j) - F (B.akO i)) l
    (B.ceX (false, i)).1 he.2 _ _
    (fun c hc => B.n2B i v lC hc) hind
  · intro j
    have h := B.jk0 (j, i)
    simp only [lC, B.dyi, B.dyj] at h
    exact sub_ne_zero.mpr h
  · change l.linear (F (B.akN false) -ᵥ F (B.akO i)) = 0
    rw [l.linearMap_vsub, vsub_eq_sub, he.1, he.2, sub_self]
end aeO.aqm
namespace awe
variable {S : Type*} [Qb S] [T2Space S]
  [ChartedSpace Plane S] [IsManifold (𝓡 2) ∞ S]
  (T : awe (M := S))
omit [T2Space S] in
theorem n2C
    (R : T.decomposition.regions) {z : Plane}
    (l : Plane →ᵃ[ℝ] ℝ) (hl : Function.Surjective l)
    (hmem : l ∈ T.decomposition.bgW T.chart T.cut T.graphs
      T.chains T.bands T.caps T.region R)
    (hlz : l z = 0)
    (cW : frontier (T.refined.mesh R).tobzA.support =ᶠ[𝓝 z] {w | l w = 0}) :
    ∃ m : Plane →ᵃ[ℝ] ℝ, Function.Surjective m ∧
      (∃ k ∈ T.decomposition.bgW T.chart T.cut T.graphs
        T.chains T.bands T.caps T.region R, ∃ c : ℝ, c ≠ 0 ∧ m = c • k) ∧
      m z = 0 ∧ (T.refined.mesh R).tobzA.support =ᶠ[𝓝 z] {w | 0 ≤ m w} := by
  rcases s7d (T.refined.mesh R) l hl hlz cW with hp | hn
  · exact ⟨l, hl, ⟨l, hmem, 1, one_ne_zero, by simp⟩, hlz, hp⟩
  · refine ⟨-l, ?_, ⟨l, hmem, -1, neg_ne_zero.mpr one_ne_zero, by simp⟩, ?_, ?_⟩
    · intro y
      obtain ⟨w, hw⟩ := hl (-y)
      refine ⟨w, ?_⟩
      change -l w = y
      rw [hw, neg_neg]
    · change -l z = 0
      rw [hlz, neg_zero]
    · filter_upwards [hn] with w hw
      change (T.refined.mesh R).tobzA.support w = (0 ≤ -l w)
      change (T.refined.mesh R).tobzA.support w = (l w ≤ 0) at hw
      simpa only [neg_nonneg] using hw
theorem s7e
    (p : T.decomposition.vertices) (R : T.decomposition.regions) (i : Bool) {z : Plane}
    (hz : z ∈ (T.refined.mesh R).tobzA.support)
    (hq : (chartAt Plane (T.chart R : S)).symm z = (T.caps p).akN i)
    (wD : ∀ s, (T.caps p).akN i ∈ ((T.caps p).face s).carrier →
      T.region p s = R)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      (T.caps p).akN i ∉ (T.bands a.1 a.2).faces.carrier)
    (hind : ¬ Qg ℝ
      (![chartAt Plane (T.chart R : S) ((T.caps p).akO false) - z,
        chartAt Plane (T.chart R : S) ((T.caps p).akO true) - z] : Fin 2 → Plane)) :
    ∃ m : Plane →ᵃ[ℝ] ℝ, Function.Surjective m ∧
      (∃ k ∈ T.decomposition.bgW T.chart T.cut T.graphs
        T.chains T.bands T.caps T.region R, ∃ c : ℝ, c ≠ 0 ∧ m = c • k) ∧
      m z = 0 ∧ (T.refined.mesh R).tobzA.support =ᶠ[𝓝 z] {w | 0 ≤ m w} := by
  have lC (j : Bool) : (T.chart (T.region p (i, j)) : S) = (T.chart R : S) := by
    rw [wD (i, j) (((T.caps p).cPc i (i, j)).mpr rfl)]
  have hp : chartAt Plane (T.chart R : S) ((T.caps p).akN i) = z := by
    rw [← hq, (chartAt Plane (T.chart R : S)).right_inv (T.refined.source R hz)]
  have w8 := (T.caps p).s7b i
    (T.chart R : S) lC (by simpa only [hp] using hind)
  rw [hp] at w8
  have cW := T.n2D p R i hz hq wD sW
  rw [w8] at cW
  let l := (T.caps p).bma (i, false)
  have hlz := ((T.caps p).jkZ i false).1
  rw [lC false, hp] at hlz
  apply T.n2C R l
    ((T.caps p).ceX (i, false)).1 _ hlz cW
  apply T.decomposition.eoC
  exact T.decomposition.eoD T.caps T.region
    (wD (i, false) (((T.caps p).cPc i (i, false)).mpr rfl))
theorem s7f
    (p : T.decomposition.vertices) (R : T.decomposition.regions) (i : Bool) {z : Plane}
    (hz : z ∈ (T.refined.mesh R).tobzA.support)
    (hq : (chartAt Plane (T.chart R : S)).symm z = (T.caps p).akO i)
    (wD : ∀ s, (T.caps p).akO i ∈ ((T.caps p).face s).carrier →
      T.region p s = R)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      (T.caps p).akO i ∉ (T.bands a.1 a.2).faces.carrier)
    (hind : ¬ Qg ℝ
      (![chartAt Plane (T.chart R : S) ((T.caps p).akN false) - z,
        chartAt Plane (T.chart R : S) ((T.caps p).akN true) - z] : Fin 2 → Plane)) :
    ∃ m : Plane →ᵃ[ℝ] ℝ, Function.Surjective m ∧
      (∃ k ∈ T.decomposition.bgW T.chart T.cut T.graphs
        T.chains T.bands T.caps T.region R, ∃ c : ℝ, c ≠ 0 ∧ m = c • k) ∧
      m z = 0 ∧ (T.refined.mesh R).tobzA.support =ᶠ[𝓝 z] {w | 0 ≤ m w} := by
  have lC (j : Bool) : (T.chart (T.region p (j, i)) : S) = (T.chart R : S) := by
    rw [wD (j, i) (((T.caps p).cPd i (j, i)).mpr rfl)]
  have hp : chartAt Plane (T.chart R : S) ((T.caps p).akO i) = z := by
    rw [← hq, (chartAt Plane (T.chart R : S)).right_inv (T.refined.source R hz)]
  have w8 := (T.caps p).s7c i
    (T.chart R : S) lC (by simpa only [hp] using hind)
  rw [hp] at w8
  have cW := T.n2E p R i hz hq wD sW
  rw [w8] at cW
  let l := (T.caps p).bma (false, i)
  have hlz := ((T.caps p).jkZ false i).2
  rw [lC false, hp] at hlz
  apply T.n2C R l
    ((T.caps p).ceX (false, i)).1 _ hlz cW
  apply T.decomposition.eoC
  exact T.decomposition.eoD T.caps T.region
    (wD (false, i) (((T.caps p).cPd i (false, i)).mpr rfl))
theorem s7g
    (g : RiemannianMetric 2 S) (p : T.decomposition.vertices)
    (R : T.decomposition.regions) (i : Bool)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    {z : Plane} (hzq : (chartAt Plane (T.chart R : S)).symm z = q.1)
    (hz : z ∈ (T.refined.mesh R).tobzA.support)
    (htip : q.1 = (T.caps p).akN i)
    (wD : ∀ s, (T.caps p).akN i ∈ ((T.caps p).face s).carrier →
      T.region p s = R)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      (T.caps p).akN i ∉ (T.bands a.1 a.2).faces.carrier)
    (hind : ¬ Qg ℝ
      (![chartAt Plane (T.chart R : S) ((T.caps p).akO false) - z,
        chartAt Plane (T.chart R : S) ((T.caps p).akO true) - z] : Fin 2 → Plane)) :
    (∑ t : (T.refined.mesh R).Triangle,
      afF g (chartAt Plane (T.chart R : S)).symm
        (T.refinement.mesh (.inr (.inr ⟨R, t⟩))) q.1) = Real.pi := by
  obtain ⟨l, hl, aRR, hlz, hlocal⟩ :=
    T.s7e p R i hz
      (hzq.trans htip) wD sW hind
  exact T.goW g R q hzq hz l hl aRR hlz hlocal
theorem s7h
    (g : RiemannianMetric 2 S) (p : T.decomposition.vertices)
    (R : T.decomposition.regions) (i : Bool)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    {z : Plane} (hzq : (chartAt Plane (T.chart R : S)).symm z = q.1)
    (hz : z ∈ (T.refined.mesh R).tobzA.support)
    (htip : q.1 = (T.caps p).akO i)
    (wD : ∀ s, (T.caps p).akO i ∈ ((T.caps p).face s).carrier →
      T.region p s = R)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      (T.caps p).akO i ∉ (T.bands a.1 a.2).faces.carrier)
    (hind : ¬ Qg ℝ
      (![chartAt Plane (T.chart R : S) ((T.caps p).akN false) - z,
        chartAt Plane (T.chart R : S) ((T.caps p).akN true) - z] : Fin 2 → Plane)) :
    (∑ t : (T.refined.mesh R).Triangle,
      afF g (chartAt Plane (T.chart R : S)).symm
        (T.refinement.mesh (.inr (.inr ⟨R, t⟩))) q.1) = Real.pi := by
  obtain ⟨l, hl, aRR, hlz, hlocal⟩ :=
    T.s7f p R i hz
      (hzq.trans htip) wD sW hind
  exact T.goW g R q hzq hz l hl aRR hlz hlocal
end awe
end PoincareMT.Topology.Surface
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
theorem n3o (z a b : Plane)
    (h : Qg ℝ (![a - z, b - z] : Fin 2 → Plane)) :
    ∃ c : AffineBasis (Fin 3) ℝ Plane, c 0 = z ∧ c 1 = a ∧ c 2 = b := by
  have hi : AffineIndependent ℝ (![z, a, b] : Fin 3 → Plane) := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0,
      ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))]
    have he : ((fun i : {i : Fin 3 // i ≠ 0} =>
        (![z, a, b] : Fin 3 → Plane) i -ᵥ ![z, a, b] 0) ∘
        ⇑(finSuccAboveEquiv (0 : Fin 3))) = (![a - z, b - z] : Fin 2 → Plane) := by
      funext i
      fin_cases i <;> rfl
    rw [he]
    exact h
  exact ⟨⟨![z, a, b], hi,
    hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Plane])⟩, rfl, rfl, rfl⟩
theorem n49
    (c : AffineBasis (Fin 3) ℝ Plane) (l : Plane →ᵃ[ℝ] ℝ)
    (hl : Function.Surjective l) (h0 : l (c 0) = 0) (h2 : l (c 2) = 0) :
    ∃ a : ℝ, a ≠ 0 ∧ c.coord 1 = a • l := by
  apply fFZ l (c.coord 1) hl
  · intro t
    exact ⟨AffineMap.lineMap (c 0) (c 1) t,
      by simp [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]⟩
  · exact sub_ne_zero.mpr (c.ind.injective.ne (by decide : (2 : Fin 3) ≠ 0))
  · exact h0
  · simp
  · change l.linear (c 2 -ᵥ c 0) = 0
    rw [AffineMap.linearMap_vsub, h2, h0, vsub_self]
  · change (c.coord 1).linear (c 2 -ᵥ c 0) = 0
    rw [AffineMap.linearMap_vsub]
    norm_num [AffineBasis.coord_apply, Fin.ext_iff]
theorem n5a
    (c : AffineBasis (Fin 3) ℝ Plane) (l : Plane →ᵃ[ℝ] ℝ)
    (hl : Function.Surjective l) (h0 : l (c 0) = 0) (h1 : l (c 1) = 0) :
    ∃ a : ℝ, a ≠ 0 ∧ c.coord 2 = a • l := by
  apply fFZ l (c.coord 2) hl
  · intro t
    exact ⟨AffineMap.lineMap (c 0) (c 2) t,
      by simp [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]⟩
  · exact sub_ne_zero.mpr (c.ind.injective.ne (by decide : (1 : Fin 3) ≠ 0))
  · exact h0
  · simp
  · change l.linear (c 1 -ᵥ c 0) = 0
    rw [AffineMap.linearMap_vsub, h1, h0, vsub_self]
  · change (c.coord 2).linear (c 1 -ᵥ c 0) = 0
    rw [AffineMap.linearMap_vsub]
    norm_num [AffineBasis.coord_apply, Fin.ext_iff]
namespace awe
variable {S : Type*} [Qb S] [T2Space S]
  [ChartedSpace Plane S] [IsManifold (𝓡 2) ∞ S]
  (T : awe (M := S))
omit [T2Space S] in
theorem fbA (p : T.decomposition.vertices)
    (s : Bool × Bool) (R : T.decomposition.regions) (hR : T.region p s = R) :
    (T.caps p).bma s
        (chartAt Plane (T.chart R : S) ((T.caps p).akN s.1)) = 0 ∧
      (T.caps p).bma s
        (chartAt Plane (T.chart R : S) ((T.caps p).akO s.2)) = 0 := by
  have h := ((T.caps p).ceX s).2
  rw [aeO.aqm.dkU,
    (T.caps p).dyi, (T.caps p).dyj, hR] at h
  exact ⟨h (left_mem_affineSegment ℝ _ _), h (right_mem_affineSegment ℝ _ _)⟩
theorem tbF (p : T.decomposition.vertices)
    (R : T.decomposition.regions) (i : Bool) {z : Plane}
    (hz : z ∈ (T.refined.mesh R).tobzA.support)
    (hq : (chartAt Plane (T.chart R : S)).symm z = (T.caps p).akN i)
    (wD : ∀ s, (T.caps p).akN i ∈ ((T.caps p).face s).carrier →
      T.region p s = R)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      (T.caps p).akN i ∉ (T.bands a.1 a.2).faces.carrier)
    (c : AffineBasis (Fin 3) ℝ Plane) (hc0 : c 0 = z)
    (hc1 : c 1 = chartAt Plane (T.chart R : S) ((T.caps p).akO false))
    (hc2 : c 2 = chartAt Plane (T.chart R : S) ((T.caps p).akO true)) :
    (∃ k ∈ T.decomposition.bgW T.chart T.cut T.graphs
      T.chains T.bands T.caps T.region R, ∃ a : ℝ, a ≠ 0 ∧ c.coord 1 = a • k) ∧
    (∃ k ∈ T.decomposition.bgW T.chart T.cut T.graphs
      T.chains T.bands T.caps T.region R, ∃ a : ℝ, a ≠ 0 ∧ c.coord 2 = a • k) ∧
    ((T.refined.mesh R).tobzA.support =ᶠ[𝓝 (c 0)]
      {w | 0 ≤ c.coord 1 w ∧ 0 ≤ c.coord 2 w}) ∨
      ((∃ k ∈ T.decomposition.bgW T.chart T.cut T.graphs
        T.chains T.bands T.caps T.region R, ∃ a : ℝ, a ≠ 0 ∧ c.coord 1 = a • k) ∧
      (∃ k ∈ T.decomposition.bgW T.chart T.cut T.graphs
        T.chains T.bands T.caps T.region R, ∃ a : ℝ, a ≠ 0 ∧ c.coord 2 = a • k) ∧
      ((T.refined.mesh R).tobzA.support =ᶠ[𝓝 (c 0)]
        {w | c.coord 1 w ≤ 0 ∨ c.coord 2 w ≤ 0})) := by
  have hR (j : Bool) : T.region p (i, j) = R :=
    wD (i, j) (((T.caps p).cPc i (i, j)).mpr rfl)
  have hp : chartAt Plane (T.chart R : S) ((T.caps p).akN i) = z := by
    rw [← hq, (chartAt Plane (T.chart R : S)).right_inv (T.refined.source R hz)]
  have h1 : ∃ k ∈ T.decomposition.bgW T.chart T.cut T.graphs
      T.chains T.bands T.caps T.region R, ∃ a : ℝ, a ≠ 0 ∧ c.coord 1 = a • k := by
    refine ⟨(T.caps p).bma (i, true), ?_, ?_⟩
    · apply T.decomposition.eoC
      exact T.decomposition.eoD T.caps T.region (hR true)
    · apply n49 c _
        ((T.caps p).ceX (i, true)).1
      · rw [hc0, ← hp]
        exact (T.fbA p (i, true) R (hR true)).1
      · rw [hc2]
        exact (T.fbA p (i, true) R (hR true)).2
  have h2 : ∃ k ∈ T.decomposition.bgW T.chart T.cut T.graphs
      T.chains T.bands T.caps T.region R, ∃ a : ℝ, a ≠ 0 ∧ c.coord 2 = a • k := by
    refine ⟨(T.caps p).bma (i, false), ?_, ?_⟩
    · apply T.decomposition.eoC
      exact T.decomposition.eoD T.caps T.region (hR false)
    · apply n5a c _
        ((T.caps p).ceX (i, false)).1
      · rw [hc0, ← hp]
        exact (T.fbA p (i, false) R (hR false)).1
      · rw [hc1]
        exact (T.fbA p (i, false) R (hR false)).2
  have hf := T.n2D p R i hz hq wD sW
  have hu : (⋃ j : Bool, (fun t : ℝ => z + t •
        (chartAt Plane (T.chart R : S) ((T.caps p).akO j) - z)) '' Ici (0 : ℝ)) =
      (((fun t : ℝ => c 0 + t • (c 1 - c 0)) '' Ici (0 : ℝ)) ∪
        ((fun t : ℝ => c 0 + t • (c 2 - c 0)) '' Ici (0 : ℝ))) := by
    rw [hc0, hc1, hc2]
    ext w
    simp only [mem_iUnion, mem_union, Bool.exists_bool]
  rw [hu, ← hc0] at hf
  rcases n5b (T.refined.mesh R) c hf with h | h
  · exact Or.inl ⟨h1, h2, h⟩
  · exact Or.inr ⟨h1, h2, h⟩
theorem tbG (p : T.decomposition.vertices)
    (R : T.decomposition.regions) (i : Bool) {z : Plane}
    (hz : z ∈ (T.refined.mesh R).tobzA.support)
    (hq : (chartAt Plane (T.chart R : S)).symm z = (T.caps p).akO i)
    (wD : ∀ s, (T.caps p).akO i ∈ ((T.caps p).face s).carrier →
      T.region p s = R)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      (T.caps p).akO i ∉ (T.bands a.1 a.2).faces.carrier)
    (c : AffineBasis (Fin 3) ℝ Plane) (hc0 : c 0 = z)
    (hc1 : c 1 = chartAt Plane (T.chart R : S) ((T.caps p).akN false))
    (hc2 : c 2 = chartAt Plane (T.chart R : S) ((T.caps p).akN true)) :
    (∃ k ∈ T.decomposition.bgW T.chart T.cut T.graphs
      T.chains T.bands T.caps T.region R, ∃ a : ℝ, a ≠ 0 ∧ c.coord 1 = a • k) ∧
    (∃ k ∈ T.decomposition.bgW T.chart T.cut T.graphs
      T.chains T.bands T.caps T.region R, ∃ a : ℝ, a ≠ 0 ∧ c.coord 2 = a • k) ∧
    ((T.refined.mesh R).tobzA.support =ᶠ[𝓝 (c 0)]
      {w | 0 ≤ c.coord 1 w ∧ 0 ≤ c.coord 2 w}) ∨
      ((∃ k ∈ T.decomposition.bgW T.chart T.cut T.graphs
        T.chains T.bands T.caps T.region R, ∃ a : ℝ, a ≠ 0 ∧ c.coord 1 = a • k) ∧
      (∃ k ∈ T.decomposition.bgW T.chart T.cut T.graphs
        T.chains T.bands T.caps T.region R, ∃ a : ℝ, a ≠ 0 ∧ c.coord 2 = a • k) ∧
      ((T.refined.mesh R).tobzA.support =ᶠ[𝓝 (c 0)]
        {w | c.coord 1 w ≤ 0 ∨ c.coord 2 w ≤ 0})) := by
  have hR (j : Bool) : T.region p (j, i) = R :=
    wD (j, i) (((T.caps p).cPd i (j, i)).mpr rfl)
  have hp : chartAt Plane (T.chart R : S) ((T.caps p).akO i) = z := by
    rw [← hq, (chartAt Plane (T.chart R : S)).right_inv (T.refined.source R hz)]
  have h1 : ∃ k ∈ T.decomposition.bgW T.chart T.cut T.graphs
      T.chains T.bands T.caps T.region R, ∃ a : ℝ, a ≠ 0 ∧ c.coord 1 = a • k := by
    refine ⟨(T.caps p).bma (true, i), ?_, ?_⟩
    · apply T.decomposition.eoC
      exact T.decomposition.eoD T.caps T.region (hR true)
    · apply n49 c _
        ((T.caps p).ceX (true, i)).1
      · rw [hc0, ← hp]
        exact (T.fbA p (true, i) R (hR true)).2
      · rw [hc2]
        exact (T.fbA p (true, i) R (hR true)).1
  have h2 : ∃ k ∈ T.decomposition.bgW T.chart T.cut T.graphs
      T.chains T.bands T.caps T.region R, ∃ a : ℝ, a ≠ 0 ∧ c.coord 2 = a • k := by
    refine ⟨(T.caps p).bma (false, i), ?_, ?_⟩
    · apply T.decomposition.eoC
      exact T.decomposition.eoD T.caps T.region (hR false)
    · apply n5a c _
        ((T.caps p).ceX (false, i)).1
      · rw [hc0, ← hp]
        exact (T.fbA p (false, i) R (hR false)).2
      · rw [hc1]
        exact (T.fbA p (false, i) R (hR false)).1
  have hf := T.n2E p R i hz hq wD sW
  have hu : (⋃ j : Bool, (fun t : ℝ => z + t •
        (chartAt Plane (T.chart R : S) ((T.caps p).akN j) - z)) '' Ici (0 : ℝ)) =
      (((fun t : ℝ => c 0 + t • (c 1 - c 0)) '' Ici (0 : ℝ)) ∪
        ((fun t : ℝ => c 0 + t • (c 2 - c 0)) '' Ici (0 : ℝ))) := by
    rw [hc0, hc1, hc2]
    ext w
    simp only [mem_iUnion, mem_union, Bool.exists_bool]
  rw [hu, ← hc0] at hf
  rcases n5b (T.refined.mesh R) c hf with h | h
  · exact Or.inl ⟨h1, h2, h⟩
  · exact Or.inr ⟨h1, h2, h⟩
theorem s8G (g : RiemannianMetric 2 S)
    (p : T.decomposition.vertices) (R : T.decomposition.regions) (i : Bool) {z : Plane}
    (hz : z ∈ (T.refined.mesh R).tobzA.support)
    (hq : (chartAt Plane (T.chart R : S)).symm z = (T.caps p).akN i)
    (wD : ∀ s, (T.caps p).akN i ∈ ((T.caps p).face s).carrier →
      T.region p s = R)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      (T.caps p).akN i ∉ (T.bands a.1 a.2).faces.carrier)
    (c : AffineBasis (Fin 3) ℝ Plane) (hc0 : c 0 = z)
    (hc1 : c 1 = chartAt Plane (T.chart R : S) ((T.caps p).akO false))
    (hc2 : c 2 = chartAt Plane (T.chart R : S) ((T.caps p).akO true)) :
    let μ := ∑ t : (T.refined.mesh R).Triangle,
      afF g (chartAt Plane (T.chart R : S)).symm
        (T.refinement.mesh (.inr (.inr ⟨R, t⟩))) ((chartAt Plane (T.chart R : S)).symm (c 0))
    let α := g.agT ((chartAt Plane (T.chart R : S)).symm (c 0))
      ((mfderiv (𝓡 2) (𝓡 2) (chartAt Plane (T.chart R : S)).symm (c 0)) (c 1 - c 0))
      ((mfderiv (𝓡 2) (𝓡 2) (chartAt Plane (T.chart R : S)).symm (c 0)) (c 2 - c 0))
    ((T.refined.mesh R).tobzA.support =ᶠ[𝓝 (c 0)]
      {w | 0 ≤ c.coord 1 w ∧ 0 ≤ c.coord 2 w}) ∧ μ = α ∨
    ((T.refined.mesh R).tobzA.support =ᶠ[𝓝 (c 0)]
      {w | c.coord 1 w ≤ 0 ∨ c.coord 2 w ≤ 0}) ∧ μ = 2 * Real.pi - α := by
  have hz' : c 0 ∈ (T.refined.mesh R).tobzA.support := hc0.symm ▸ hz
  rcases T.tbF p R i hz hq wD sW c hc0 hc1 hc2 with
    ⟨h1, h2, hs⟩ | ⟨h1, h2, hs⟩
  · exact Or.inl ⟨hs, T.go9 g R c h1 h2 hz' hs⟩
  · exact Or.inr ⟨hs, T.jll g R c h1 h2 hz'
      (by rwa [fF3])⟩
theorem s8K (g : RiemannianMetric 2 S)
    (p : T.decomposition.vertices) (R : T.decomposition.regions) (i : Bool) {z : Plane}
    (hz : z ∈ (T.refined.mesh R).tobzA.support)
    (hq : (chartAt Plane (T.chart R : S)).symm z = (T.caps p).akO i)
    (wD : ∀ s, (T.caps p).akO i ∈ ((T.caps p).face s).carrier →
      T.region p s = R)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      (T.caps p).akO i ∉ (T.bands a.1 a.2).faces.carrier)
    (c : AffineBasis (Fin 3) ℝ Plane) (hc0 : c 0 = z)
    (hc1 : c 1 = chartAt Plane (T.chart R : S) ((T.caps p).akN false))
    (hc2 : c 2 = chartAt Plane (T.chart R : S) ((T.caps p).akN true)) :
    let μ := ∑ t : (T.refined.mesh R).Triangle,
      afF g (chartAt Plane (T.chart R : S)).symm
        (T.refinement.mesh (.inr (.inr ⟨R, t⟩))) ((chartAt Plane (T.chart R : S)).symm (c 0))
    let α := g.agT ((chartAt Plane (T.chart R : S)).symm (c 0))
      ((mfderiv (𝓡 2) (𝓡 2) (chartAt Plane (T.chart R : S)).symm (c 0)) (c 1 - c 0))
      ((mfderiv (𝓡 2) (𝓡 2) (chartAt Plane (T.chart R : S)).symm (c 0)) (c 2 - c 0))
    ((T.refined.mesh R).tobzA.support =ᶠ[𝓝 (c 0)]
      {w | 0 ≤ c.coord 1 w ∧ 0 ≤ c.coord 2 w}) ∧ μ = α ∨
    ((T.refined.mesh R).tobzA.support =ᶠ[𝓝 (c 0)]
      {w | c.coord 1 w ≤ 0 ∨ c.coord 2 w ≤ 0}) ∧ μ = 2 * Real.pi - α := by
  have hz' : c 0 ∈ (T.refined.mesh R).tobzA.support := hc0.symm ▸ hz
  rcases T.tbG p R i hz hq wD sW c hc0 hc1 hc2 with
    ⟨h1, h2, hs⟩ | ⟨h1, h2, hs⟩
  · exact Or.inl ⟨hs, T.go9 g R c h1 h2 hz' hs⟩
  · exact Or.inr ⟨hs, T.jll g R c h1 h2 hz'
      (by rwa [fF3])⟩
end awe
end PoincareMT.Topology.Surface
end
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ
theorem addh
    (hS : ca5) (hD : cgn)
    {W : Type u} [Qb W] [ChartedSpace E3 W]
    [IsManifold (𝓡 3) ∞ W]
    (a3D : Qh (𝓡 3) (𝓡 3) W E3 ∞)
    (e : Qa (aZ × ℝ) W)
    {a b c η : ℝ}
    (hsource : e.source = univ ×ˢ Ioo a b)
    (he : Qe ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e e.source)
    (hei : Qe (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ e.symm e.target)
    (j6 : ∀ d ∈ Ioo a b, IsCompact (e.aJZ b d)ᶜ)
    (hc : c ∈ Ioo a b) (hη : 0 < η) (hcb : c + η < b) :
    ∃ (dQ : Qh (𝓡 3) (𝓡 3) W E3 ∞) (A : E3 ≃ₗᵢ[ℝ] E3)
      (r0 : ℝ) (sigma : Qa ℝ ℝ),
      0 < r0 ∧ sigma.source = Ioo (c + η) b ∧ sigma.target = Ioi r0 ∧
      ContDiffOn ℝ ∞ (sigma : ℝ → ℝ) sigma.source ∧
      ContDiffOn ℝ ∞ sigma.symm sigma.target ∧
      StrictMonoOn (sigma : ℝ → ℝ) sigma.source ∧
      (∀ s ∈ sigma.source, 0 < deriv (sigma : ℝ → ℝ) s) ∧
      (∀ q : aZ, ∀ s ∈ Ioo (c + η) b,
        dQ (e (q, s)) = sigma s • (azv A q).1) := by
  let h := min ((c - a) / 2) (min (η / 2) ((b - c) / 2))
  have hh : 0 < h := by
    dsimp only [h]
    apply lt_min
    · linarith [hc.1]
    · apply lt_min <;> linarith [hc.2]
  have hleft : h ≤ (c - a) / 2 := min_le_left _ _
  have o8 : h ≤ η / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hright : h ≤ (b - c) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have ha : a < c - h := by linarith [hc.1]
  have hb : c + h < b := by linarith [hc.2]
  have hv : c + η ∈ Ico (c + h * (3 / 4)) b := ⟨by linarith, hcb⟩
  have fyy : bIR (fun p => a3D (e (p.1, c + h * p.2))) :=
    rRN a3D e hsource he hei hh ha hb
  obtain ⟨S⟩ := hS (fun p => a3D (e (p.1, c + h * p.2))) fyy
    (1 / 8) (by norm_num) (by norm_num)
  obtain ⟨D⟩ := hD S.amf
  obtain ⟨dQ, r0, sigma, akj⟩ :=
    S.adem (tl := 1 / 4) (tm := 1 / 2) (tu := 3 / 4)
      a3D e D hsource he hei j6 fyy hh ha hb
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hv
  exact ⟨dQ, D.isometry, r0, sigma, akj⟩
end PoincareMT.M25.abJ
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open adw Poincare.Geometry.Euclidean
private abbrev E2 := Qf Real (Fin 2)
private abbrev E3 := Qf Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "IP" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
private theorem zOb
    (f : S1 × Real → S2) {W : Set (S1 × Real)} (hW : IsOpen W)
    (hi : InjOn f W) (hl : ∀ x ∈ W, IsLocalDiffeomorphAt IP (𝓡 2) ∞ f x) :
    ∃ T : Qa (S1 × Real) S2,
      T.source = W ∧ Qe IP (𝓡 2) ∞ T T.source ∧
      Qe (𝓡 2) IP ∞ T.symm T.target ∧ ∀ x, T x = f x := by
  let U : Opens (S1 × Real) := ⟨W, hW⟩
  have hf : IsLocalDiffeomorph IP (𝓡 2) ∞ (fun x : U => f x) := fun x =>
    (Poincare.auM IP U x).comp (𝓡 2) S2
      (hl x x.property)
  let T : Qa (S1 × Real) S2 :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv f W)
      (fun x hx => (hl x hx).contMDiffAt.continuousAt.continuousWithinAt)
      hf.isOpenMap hW
  refine ⟨T, rfl, fun x hx => (hl x hx).contMDiffAt.contMDiffWithinAt, ?_, fun _ => rfl⟩
  intro y hy
  let x := T.symm y
  have hx : x ∈ W := T.map_target hy
  have hlocal := hl x hx
  have hxy : f x = y := T.right_inv hy
  have heq : T.symm =ᶠ[𝓝 y] hlocal.localInverse := by
    have hc := T.continuousAt_symm hy
    filter_upwards [T.open_target.mem_nhds hy,
      hc.preimage_mem_nhds (hlocal.localInverse.open_target.mem_nhds
        hlocal.localInverse_mem_target)] with z hz cd4
    exact (hlocal.localInverse_left_inv cd4).symm.trans
      (congrArg hlocal.localInverse (T.right_inv hz))
  have hs : ContMDiffAt (𝓡 2) IP ∞ hlocal.localInverse y := by
    rw [← hxy]
    exact hlocal.localInverse_contMDiffAt
  exact (hs.congr_of_eventuallyEq heq).contMDiffWithinAt
theorem zOc
    {v : E3} {g : S2 → E3} {B : Set Real}
    {D : adw v g B} {C : Set S2} {h : S2 → Real} {a b : Real}
    (A : aUX D C h a b)
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    (haD : a ≤ D.center) (hDb : D.center < b)
    (acP : ∀ p ∈ C, h =ᶠ[𝓝 p] (fun q => inner Real v (g q))) :
    ∃ d δ : Real, d < D.center ∧ 0 < δ ∧
      ∃ T : Qa (S1 × Real) S2,
      ∃ L : Qh (𝓡 3) (𝓡 3) E3 E3 ∞,
        T.source = univ ×ˢ Ioo (d - δ) (b + δ) ∧
        Qe IP (𝓡 2) ∞ T T.source ∧
        Qe (𝓡 2) IP ∞ T.symm T.target ∧
        (∀ x, T x = A.chart x) ∧
        (∀ q t, t ∈ Ioo (d - δ) (b + δ) → inner Real v (g (T (q, t))) = t) ∧
        (∀ t ∈ Icc d D.center,
          range (fun q : S1 => (Hemisphere.Plane v).orthogonalProjectionOnto (g (T (q, t)))) =
            D.aBK '' sphere (0 : Hemisphere.Plane v) 1) ∧
        (∀ y, d ≤ inner Real v y → L y = y) ∧
        (∀ y, (Hemisphere.Plane v).orthogonalProjectionOnto (L y) =
          (Hemisphere.Plane v).orthogonalProjectionOnto y) ∧
        L '' (g '' A.bGK b) =
          (agE D.avY d D.scale D.aIq D.aBK ''
            ah3 v) ∪
          g '' (T '' (univ ×ˢ Icc d b)) := by
  let c := (D.center + b) / 2
  have hDc : D.center < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  have zOd : ∀ p ∈ D.chart '' sphere (0 : E2) 1,
      h =ᶠ[𝓝 p] (fun q => inner Real v (g q)) := by
    intro p hp
    obtain ⟨q, rfl⟩ := A.boundary.symm ▸ hp
    exact acP _ (A.retained (mem_image_of_mem A.chart ⟨mem_univ _, le_rfl, hDb.le⟩))
  obtain ⟨δ₀, η, hδ₀, hη, hη1, T₀, cK7, hT₀, zOe, iI7, dGR,
    j8, a8Y, L, _, gCV, mvd, dqS, _⟩ :=
    Saddle.Wall.Smoothing.Exterior.af4.zMD
      A hg haD hDc hcb zOd
  let d := D.center + D.scale * η
  have hdD : d < D.center := by dsimp [d]; nlinarith [A.b7p]
  have hdl : D.center - δ₀ < d := j8.1
  have cvR (y : E3) (hy : d ≤ inner Real v y) : L y = y :=
    (gCV y hy).eq_of_nhds
  obtain ⟨ε, hε, _, yP⟩ :=
    A.j7X (haD.trans hDb.le) hDb.le acP
  let δ := min ((d - (D.center - δ₀)) / 2) (min (ε / 2) (A.delta / 2))
  have hδ : 0 < δ := lt_min (half_pos (sub_pos.mpr hdl))
    (lt_min (half_pos hε) (half_pos A.avI))
  have e8W : δ < d - (D.center - δ₀) :=
    (min_le_left _ _).trans_lt (by linarith)
  have hδε : δ < ε := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hδA : δ < A.delta :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith [A.avI])
  let W : Set (S1 × Real) := univ ×ˢ Ioo (d - δ) (b + δ)
  have dpj (q : S1) (t : Real) (ht : t ∈ Ioo (d - δ) (b + δ))
      (htD : t < D.center) : (q, t) ∈ T₀.source := by
    rw [cK7]
    exact ⟨mem_univ _, by linarith [ht.1], by linarith⟩
  have cSz (q : S1) (t : Real) (ht : t ∈ Ioo (d - δ) (b + δ))
      (hDt : D.center ≤ t) : (q, t) ∈ A.chart.source := by
    rw [A.source]
    exact ⟨mem_univ _, by linarith [A.avI], by linarith [ht.2]⟩
  have aar (q : S1) (t : Real) (ht : t ∈ Ioo (d - δ) (b + δ)) :
      inner Real v (g (A.chart (q, t))) = t := by
    by_cases htD : t < D.center
    · rw [← iI7]
      exact dGR q t ((cK7 ▸ dpj q t ht htD).2)
    by_cases htb : t ≤ b
    · exact A.by4 q t ⟨le_of_not_gt htD, htb⟩
    exact yP q t ⟨by linarith [le_of_not_ge htb], by linarith [ht.2]⟩
  let P₀ : PartialDiffeomorph IP (𝓡 2) (S1 × Real) S2 ∞ :=
    { T₀ with contMDiffOn_toFun := hT₀, contMDiffOn_invFun := zOe }
  let PA : PartialDiffeomorph IP (𝓡 2) (S1 × Real) S2 ∞ :=
    { A.chart with contMDiffOn_toFun := A.smooth, contMDiffOn_invFun := A.bru }
  have hlocal (z : S1 × Real) (hz : z ∈ W) :
      IsLocalDiffeomorphAt IP (𝓡 2) ∞ A.chart z := by
    by_cases htD : z.2 < D.center
    · have hf : (T₀ : S1 × Real → S2) = A.chart := funext iI7
      rw [← hf]
      exact P₀.isLocalDiffeomorphAt IP (𝓡 2) ∞ (dpj z.1 z.2 hz.2 htD)
    exact PA.isLocalDiffeomorphAt IP (𝓡 2) ∞
      (cSz z.1 z.2 hz.2 (le_of_not_gt htD))
  have hinj : InjOn A.chart W := by
    rintro ⟨q, t⟩ hqt ⟨r, u⟩ hru heq
    have htu : t = u := (aar q t hqt.2).symm.trans
      ((congrArg (fun p => inner Real v (g p)) heq).trans (aar r u hru.2))
    subst u
    by_cases htD : t < D.center
    · exact T₀.injOn (dpj q t hqt.2 htD) (dpj r t hru.2 htD)
        (by simpa only [iI7] using heq)
    exact A.chart.injOn (cSz q t hqt.2 (le_of_not_gt htD))
      (cSz r t hru.2 (le_of_not_gt htD)) heq
  obtain ⟨T, hTs, hT, hTi, hTA⟩ := zOb A.chart
    (isOpen_univ.prod isOpen_Ioo) hinj hlocal
  have hsplit : A.bGK b = A.bGK c ∪ A.chart '' (univ ×ˢ Icc c b) := by
    unfold aUX.bGK
    rw [union_assoc, ← image_union, ← prod_union, Icc_union_Icc_eq_Icc hDc.le hcb.le]
  have zOf : EqOn L id (g '' (A.chart '' (univ ×ˢ Icc c b))) := by
    rintro _ ⟨_, ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩, rfl⟩
    apply cvR
    rw [A.by4 q t ⟨hDc.le.trans ht.1, ht.2⟩]
    exact hdD.le.trans (hDc.le.trans ht.1)
  refine ⟨d, δ, hdD, hδ, T, L, hTs, hT, hTi, hTA,
    (by intro q t ht; rw [hTA]; exact aar q t ht), ?_, cvR, mvd, ?_⟩
  · intro t ht
    let θ := (t - D.center) / D.scale
    have hθ : θ ∈ Icc (0 : Real) η := by
      refine ⟨div_nonneg_of_nonpos (by linarith [ht.2]) A.b7p.le,
        (div_le_iff_of_neg A.b7p).mpr ?_⟩
      have hdt : D.center + D.scale * η ≤ t := ht.1
      linarith
    have heq : D.center + D.scale * θ = t := by
      dsimp [θ]
      field_simp [D.aIq]
      ring
    simpa only [hTA, iI7, heq] using a8Y θ hθ
  · rw [hsplit, image_union, image_union, image_congr zOf, image_id]
    have zOg : (T₀ : S1 × Real → S2) = A.chart := funext iI7
    have hfun : (T : S1 × Real → S2) = A.chart := funext hTA
    rw [dqS, zOg, hfun, union_assoc, ← image_union, ← image_union,
      ← prod_union, Icc_union_Icc_eq_Icc (hdD.le.trans hDc.le) hcb.le]
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ahp
private abbrev E2 := Qf Real (Fin 2)
private abbrev E3 := Qf Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
def aQL {v : E3} {g : S2 → E3} {B : Set Real} {C : Set S2}
    (ends : adw.axt v g B C)
    (i : ends.a67) : Set S2 :=
  ends.c3O i ∪ match i with
    | .inl d => d.1.1.chart '' closedBall 0 1
    | .inr d => d.1.1.chart '' closedBall 0 1
structure alJ
    {f : S2 → E3} (M : ama f) {g : S2 → E3}
    (P : amr (M.v : E3) (fun q => M.D (f q)) g)
    (p : S2) (e : Qa E2 S2) where
  D : Qh (𝓡 3) (𝓡 3) E3 E3 ∞
  frame : Qh (𝓡 3) (𝓡 3) E3 E3 ∞
  bjF : ∀ y, frame y 2 = inner Real (M.v : E3) y
  ezG : Isometry frame
  ezH : frame 0 = 0
  r : Real
  delta : Real
  r_pos : 0 < r
  dGM : agC r ⊆ e.source
  avI : 0 < delta
  eYz : delta < r ^ 2
  brz : ∀ y, inner Real (M.v : E3) (D y) = inner Real (M.v : E3) y
  strips : Fin 2 → Qa (Real × Real) S2
  a : Fin 2 → Real
  b : Fin 2 → Real
  blB : Fin 2 → Real → Real
  blC : Fin 2 → Real → Real
  eeL : ∀ t ∈ Icc (-delta) delta,
    (∀ i, ContinuousAt (blB i) t ∧ ContinuousAt (blC i) t ∧
      a i < blB i t ∧ blB i t < blC i t ∧
      blC i t < b i) ∧
    (D ∘ g) '' {q | inner Real (M.v : E3) (g q) = inner Real (M.v : E3) (g p) + t} =
      (D ∘ g ∘ e) '' (agC r ∩ {x : E2 | -(x 0)^2 + (x 1)^2 = t}) ∪
      (⋃ i, (fun s => g (strips i (s, 0)) + t • (M.v : E3)) '' Icc (a i) (b i)) ∧
    (D ∘ g) '' ({q | inner Real (M.v : E3) (g q) =
      inner Real (M.v : E3) (g p) + t} \ e '' aiU r) =
      ⋃ i, (fun s => g (strips i (s, 0)) + t • (M.v : E3)) ''
        Icc (blB i t) (blC i t)
  model : Qh (𝓡 3) (𝓡 3) E3 E3 ∞
  aqJ : model = Saddle.shear ∨ model = Saddle.Nested.shear (3/10)
  transport : Qh (𝓡 3) (𝓡 3) E3 E3 ∞
  scale : Real
  iO : 0 < scale
  ap8 : Qa E2 S2
  c3Q : 0 ∈ ap8.source
  c3P : Qe (𝓡 2) (𝓡 2) ∞ ap8 ap8.source
  dsb : Qe (𝓡 2) (𝓡 2) ∞ ap8.symm ap8.target
  aPi : Real
  cKT : 0 < aPi
  eeR : closedBall 0 aPi ⊆ ap8.source
  dsa : ∀ x ∈ closedBall 0 aPi,
    Real.sqrt scale • x ∈ e.source
  bUz : ∀ y, inner Real (M.v : E3) (transport y) =
    inner Real (M.v : E3) (g p) + scale * (y 2 - model (ap8 0) 2)
  matching : ∀ x ∈ closedBall 0 aPi,
    transport (model (ap8 x)) = g (e (Real.sqrt scale • x))
  ends : adw.axt (M.v : E3) g
    ((fun q => inner Real (M.v : E3) (M.D (f q))) ''
      {q | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun y => inner Real (M.v : E3) (M.D (f y))) q = 0}) P.core
  eta : Real
  aIP : 0 < eta
  dWi : eta < delta
  bYi : ends.adT = inner Real (M.v : E3) (g p) - eta
  bYj : ends.adM = inner Real (M.v : E3) (g p) + eta
  labels : Fin 3 ≃ ends.a67
  aZa : Fin 3 → S2
  dGP : ∀ i, inner Real (M.v : E3)
    (transport (model (aZa i))) ∉ Icc ends.adT ends.adM
namespace alJ
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qa E2 S2}
def flatten (d : alJ M P p e) := d.D.trans d.frame
def aa7 (d : alJ M P p e) := d.model.trans d.transport
def I (d : alJ M P p e) := Icc d.ends.adT d.ends.adM
def A (d : alJ M P p e) (z : Real) : Set E2 :=
  {x | Saddle.toE3 x z ∈ d.flatten '' range g}
def B (d : alJ M P p e) (z : Real) : Set E2 :=
  {x | Saddle.toE3 x z ∈ d.flatten '' (d.aa7 '' sphere (0 : E3) 1)}
def C (d : alJ M P p e) (i : Fin 3) : Set E3 :=
  (d.flatten ∘ g) '' aQL d.ends (d.labels i)
def a8e (d : alJ M P p e) (i : Fin 3) : Set S2 :=
  closure (connectedComponentIn
    {q : S2 | inner Real (M.v : E3) (d.aa7 q) ∉ d.I} (d.aZa i))
def awq (d : alJ M P p e) (i : Fin 3) : Set E3 :=
  (fun q : S2 => d.flatten (d.aa7 q)) '' d.a8e i
def aKX (d : alJ M P p e) : Set E3 :=
  ⋃ z ∈ d.I, Saddle.slice (d.A z) z
def aqh (d : alJ M P p e) : Set E3 :=
  ⋃ z ∈ d.I, Saddle.slice (d.B z) z
end alJ
structure ayn
    {f : S2 → E3} (M : ama f) {g : S2 → E3}
    (P : amr (M.v : E3) (fun q => M.D (f q)) g)
    (p : S2) (e : Qa E2 S2)
    extends alJ M P p e where
  aUY : Fin 3 → Qa E2 S2
  dGS : ∀ i, closedBall 0 1 ⊆ (aUY i).source
  dWk : ∀ i, Qe (𝓡 2) (𝓡 2) ∞ (aUY i) (aUY i).source
  ezU : ∀ i,
    Qe (𝓡 2) (𝓡 2) ∞ (aUY i).symm (aUY i).target
  ezV : ∀ i, aUY i '' closedBall 0 1 = aQL ends (labels i)
  am9 : Fin 3 → Qa E2 S2
  cvS : ∀ i, closedBall 0 1 ⊆ (am9 i).source
  dWl : ∀ i, Qe (𝓡 2) (𝓡 2) ∞ (am9 i) (am9 i).source
  eeU : ∀ i,
    Qe (𝓡 2) (𝓡 2) ∞ (am9 i).symm (am9 i).target
  cir : ∀ i, am9 i '' closedBall 0 1 = toalJ.a8e i
  dGT : toalJ.flatten '' range g =
    toalJ.aKX ∪ ⋃ i, toalJ.C i
  dGU : toalJ.flatten ''
    (toalJ.aa7 '' sphere (0 : E3) 1) =
      toalJ.aqh ∪ ⋃ i, toalJ.awq i
  ezW : ∀ i, toalJ.C i ∩ toalJ.aKX =
    (toalJ.flatten ∘ g ∘ aUY i) '' sphere (0 : E2) 1
  cUq : ∀ i,
    toalJ.awq i ∩ toalJ.aqh =
      (fun x => toalJ.flatten
        (toalJ.aa7 (am9 i x))) '' sphere (0 : E2) 1
  dWm : Pairwise (fun i j =>
    Disjoint (toalJ.C i) (toalJ.C j))
  de4 : Pairwise (fun i j =>
    Disjoint (toalJ.awq i) (toalJ.awq j))
def ayP
    (Φ : Real → Real → Qh (𝓡 2) (𝓡 2) E2 E2 ∞) (t : Real) (y : E3) : E3 :=
  Saddle.toE3 (Φ t (y 2) (Saddle.toE2 y)) (y 2)
end Poincare.Manifold.kG.ahp
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.ama
open ahp adw
private abbrev E2 := Qf Real (Fin 2)
private abbrev E3 := Qf Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem mrj
    {f : S2 → E3} (M : ama f)
    {g : S2 → E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun p => M.D (f p)) g)
    (hP : P.aIS ((fun p => inner Real (M.v : E3) (M.D (f p))) ''
      {p | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun q => inner Real (M.v : E3) (M.D (f q))) p = 0}))
    (adJ : P.a4M) {p : S2} (hp : p ∈ P.core)
    (hc : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (M.v : E3) (g q)) p = 0)
    (e : Qa E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : Qe (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qe (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2)
    {ε : Real} (hε : 0 < ε) :
    ∃ r δ : Real, 0 < r ∧ r < ε ∧ agC r ⊆ e.source ∧
      0 < δ ∧ δ < ε ∧ δ < r ^ 2 ∧
      ∀ t : Real, 0 < t → t ≤ δ →
        ∃ A : axt (M.v : E3) g
          ((fun q => inner Real (M.v : E3) (M.D (f q))) ''
            {q | mfderiv (𝓡 2) 𝓘(Real, Real)
              (fun y => inner Real (M.v : E3) (M.D (f y))) q = 0}) P.core,
          A.adT = inner Real (M.v : E3) (g p) - t ∧
          A.adM = inner Real (M.v : E3) (g p) + t ∧
          A.caps.length = 3 ∧
          ((Nat.card A.aE1 = 1 ∧
            ∃ E : Fin 2 ≃ A.aLu,
              ∀ i, coq e r t i ⊆ range (A.bt5 (E i))) ∨
           (Nat.card A.aLu = 1 ∧
            ∃ E : Fin 2 ≃ A.aE1,
              ∀ i, bM1 e r t i ⊆ range (A.bhT (E i)))) := by
  let h := fun q => inner Real (M.v : E3) (g q)
  obtain ⟨ε₀, hε₀, frH⟩ :=
    M.qAy hg P hP adJ hp hc
  obtain ⟨r, w, η, a, b, F, hr, hrε, hrs, hw, hη, hηw, hηε, _, hFs,
      _, _, ju, hdisjoint, _, sW, ⟨a₀, b₀, hchain, agO, rP⟩,
      hpair, _⟩ := M.qpY hg P hP adJ hp hc
        e he0 hep he hei zF (lt_min hε hε₀)
  have afm (i : Fin 2) :
      Icc (a i) (b i) ×ˢ Icc (-η) η ⊆ (F i).source := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    rw [hFs i]
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩,
      ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  obtain ⟨δ, hδ, hδη, hδr, mrI⟩ :=
    qqO e hr hrs zF F a b a₀ b₀ hη hchain
      afm ju hdisjoint agO rP sW hpair
  refine ⟨r, δ, hr, hrε.trans_le (min_le_left _ _), hrs, hδ,
    (hδη.trans hηε).trans_le (min_le_left _ _), hδr, ?_⟩
  intro t ht htδ
  have htr := htδ.trans_lt hδr
  have zXh : t ≤ ε₀ :=
    ((htδ.trans_lt hδη).trans hηε).le.trans (min_le_right _ _)
  obtain ⟨A, nW, apz⟩ := frH t ht zXh
  have oW (c : Real) : h ⁻¹' {c} = {q | inner Real (M.v : E3) (g q) = c} := by
    ext q
    simp [h]
  have hzero : 0 ∈ Icc (-aFW r t) (aFW r t) :=
    ⟨neg_nonpos.mpr (bUy htr).le, (bUy htr).le⟩
  rcases mrI with abH | mo
  · obtain ⟨hconn, hcard, C, hdisj, awT, hC⟩ := abH t ht htδ
    have iJE : Nat.card
        (ConnectedComponents {q | inner Real (M.v : E3) (g q) = A.adT}) = 2 := by
      rw [nW, ← oW]
      exact hcard
    have hCA : ∀ i q, q ∈ C i → connectedComponentIn
        {q | inner Real (M.v : E3) (g q) = A.adT} q = C i := by
      simpa only [nW, preimage, mem_singleton_iff] using hC
    obtain ⟨E, hE⟩ := A.zWQ iJE C hCA
      hdisj (fun i => e (aUW t i 0))
      (fun i => awT i (mem_image_of_mem e (mem_image_of_mem _ hzero)))
    have hone : Nat.card A.aLu = 1 :=
      A.zWN
        (by simpa only [apz, preimage, mem_singleton_iff] using hconn)
    have htwo := A.qAs iJE
    exact ⟨A, nW, apz, A.qAB (Or.inr ⟨htwo, hone⟩),
      Or.inr ⟨hone, E, fun i => (awT i).trans (hE i).superset⟩⟩
  · obtain ⟨hconn, hcard, C, hdisj, awT, hC⟩ := mo t ht htδ
    have iJE : Nat.card
        (ConnectedComponents {q | inner Real (M.v : E3) (g q) = A.adM}) = 2 := by
      rw [apz, ← oW]
      exact hcard
    have hCA : ∀ i q, q ∈ C i → connectedComponentIn
        {q | inner Real (M.v : E3) (g q) = A.adM} q = C i := by
      simpa only [apz, preimage, mem_singleton_iff] using hC
    obtain ⟨E, hE⟩ := A.zWS iJE C hCA
      hdisj (fun i => e (a9v t i 0))
      (fun i => awT i (mem_image_of_mem e (mem_image_of_mem _ hzero)))
    have hone : Nat.card A.aE1 = 1 :=
      A.qwf
        (by simpa only [nW, preimage, mem_singleton_iff] using hconn)
    have htwo := A.qAt iJE
    exact ⟨A, nW, apz, A.qAB (Or.inl ⟨hone, htwo⟩),
      Or.inl ⟨hone, E, fun i => (awT i).trans (hE i).superset⟩⟩
end Poincare.Manifold.kG.ama
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp Saddle.qpX
private abbrev E2 := Qf Real (Fin 2)
private abbrev E3 := Qf Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
local notation "IR2" => 𝓘(Real, Real × Real)
theorem zzi
    {f : S2 → E3} (M : ama f)
    {g : S2 → E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun p => M.D (f p)) g)
    (hP : P.aIS ((fun p => inner Real (M.v : E3) (M.D (f p))) ''
      {p | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun q => inner Real (M.v : E3) (M.D (f q))) p = 0}))
    (adJ : P.a4M) {p : S2} (hp : p ∈ P.core)
    (hc : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (M.v : E3) (g q)) p = 0)
    (e : OpenPartialHomeomorph E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2)
    {ε : Real} (hε : 0 < ε) :
    let h := fun q => inner Real (M.v : E3) (g q)
    ∃ (r w η δ : Real) (a b a₀ b₀ : Fin 2 → Real)
        (F : Fin 2 → OpenPartialHomeomorph (Real × Real) S2)
        (K V : Set E3) (D : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
        (L : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2)) (A B : Fin 2 → Real → Real),
      0 < r ∧ r < ε ∧ agC r ⊆ e.source ∧
      0 < w ∧ 0 < η ∧ η < w ∧ η < ε ∧ (∀ i, a i < b i) ∧
      (∀ i, (F i).source = Ioo (a i - w) (b i + w) ×ˢ Ioo (-w) w) ∧
      (∀ i, ContMDiffOn IR2 (𝓡 2) ∞ (F i) (F i).source) ∧
      (∀ i, ContMDiffOn (𝓡 2) IR2 ∞ (F i).symm (F i).target) ∧
      (∀ i z, z ∈ (F i).source → h (F i z) = h p + z.2) ∧
      Pairwise (fun i j => Disjoint (F i).target (F j).target) ∧
      h ⁻¹' Icc (h p - η) (h p + η) ⊆ interior P.core ∧
      h ⁻¹' Icc (h p - η) (h p + η) ⊆ e '' aiU r ∪
        ⋃ i, F i '' (Icc (a i) (b i) ×ˢ Icc (-η) η) ∧
      (∀ i, a i < a₀ i ∧ a₀ i < b₀ i ∧ b₀ i < b i) ∧
      (⋃ i, F i '' (Icc (a₀ i) (b₀ i) ×ˢ ({0} : Set Real))) =
        (h ⁻¹' {h p}) \ e '' aiU r ∧
      (∀ i, range (fun j : Fin 2 × Fin 2 => e (contact r j)) ∩
          (F i '' (Icc (a₀ i) (b₀ i) ×ˢ ({0} : Set Real))) =
        {F i (a₀ i, 0), F i (b₀ i, 0)}) ∧
      ((∀ i j : Fin 2 × Fin 2,
        e (contact r i) ∈ connectedComponentIn ((h ⁻¹' {h p}) \ e '' aiU r)
          (e (contact r j)) ↔ i.1 = j.1) ∨
       (∀ i j : Fin 2 × Fin 2,
        e (contact r i) ∈ connectedComponentIn ((h ⁻¹' {h p}) \ e '' aiU r)
          (e (contact r j)) ↔ i.2 = j.2)) ∧
      IsCompact K ∧ K ⊆ {x | |inner Real (M.v : E3) x - h p| ≤ ε} ∧
      IsOpen V ∧ g p ∈ V ∧ EqOn D id V ∧
      (∀ x ∉ K, D x = x) ∧
      (∀ x, inner Real (M.v : E3) (D x) = inner Real (M.v : E3) x) ∧
      (∀ x, inner Real (M.v : E3) x = h p → D x = x) ∧
      (∀ i t, t ∈ Icc (-η) η → ∀ s ∈ Icc (a i) (b i),
        D (g (F i (s, t))) = g (F i (s, 0)) + t • (M.v : E3)) ∧
      0 < δ ∧ δ < η ∧ δ < ε ∧ δ < r ^ 2 ∧
      (∀ k, F k.1 (bng a₀ b₀ k, 0) = e (contact r (L k))) ∧
      (∀ i, A i 0 = a₀ i ∧ B i 0 = b₀ i) ∧
      ∀ t ∈ Icc (-δ) δ,
        (∀ i, ContinuousAt (A i) t ∧ ContinuousAt (B i) t ∧
          a i < A i t ∧ A i t < B i t ∧ B i t < b i ∧
          (Icc (A i t) (B i t) ×ˢ ({t} : Set Real) ⊆ (F i).source) ∧
          F i (A i t, t) = e (bbf r t (L (i, 0))) ∧
          F i (B i t, t) = e (bbf r t (L (i, 1))) ∧
          (∀ s ∈ Icc (a i) (b i),
            F i (s, t) ∉ e '' aiU r ↔ s ∈ Icc (A i t) (B i t))) ∧
        ((h ⁻¹' {h p + t}) \ e '' aiU r) =
          ⋃ i, F i '' (Icc (A i t) (B i t) ×ˢ ({t} : Set Real)) ∧
        (D ∘ g) '' (h ⁻¹' {h p + t}) =
          (D ∘ g ∘ e) '' (agC r ∩ {x : E2 | -(x 0)^2 + (x 1)^2 = t}) ∪
          (⋃ i, (fun s => g (F i (s, 0)) + t • (M.v : E3)) '' Icc (a i) (b i)) ∧
        (D ∘ g) '' ((h ⁻¹' {h p + t}) \ e '' aiU r) =
          ⋃ i, (fun s => g (F i (s, 0)) + t • (M.v : E3)) ''
            Icc (A i t) (B i t) := by
  dsimp only
  obtain ⟨r, w, η, a, b, F, hr, hrε, hrs, hw, hη, hηw, hηε, hab,
      hFs, hF, hFi, ju, hdisjoint, lP, sW,
      ⟨a₀, b₀, hchain, agO, rP⟩, hpair,
      K, V, D, hK, dON, hV, hpV, hDV, hDK, hDh, hDc, hflat⟩ :=
    M.qpY hg P hP adJ hp hc e he0 hep he hei
      zF hε
  have afm (i : Fin 2) : Icc (a i) (b i) ×ˢ Icc (-η) η ⊆ (F i).source := by
    intro z hz
    rw [hFs i]
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  obtain ⟨δ, L, A, B, hδ, hδη, hδr, hL, zzj, b1e⟩ :=
    mpM e hr hrs zF F a b a₀ b₀ hη hchain afm
      ju hdisjoint agO rP sW
  refine ⟨r, w, η, δ, a, b, a₀, b₀, F, K, V, D, L, A, B,
    hr, hrε, hrs, hw, hη, hηw, hηε, hab, hFs, hF, hFi, ju, hdisjoint,
    lP, sW, hchain, agO, rP, hpair, hK, dON, hV, hpV, hDV,
    hDK, hDh, hDc, hflat, hδ, hδη, hδη.trans hηε, hδr, hL, zzj, ?_⟩
  intro t ht
  have htη : t ∈ Icc (-η) η := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨hAB, ayC⟩ := b1e t ht
  refine ⟨hAB, ayC, ?_, ?_⟩
  · exact zzk g D (M.v : E3) e zF hw hηw hrs
      hFs ju sW hflat htη
  · exact zzl g D (M.v : E3) e F a b
      (fun i => A i t) (fun i => B i t)
      (fun i => (hAB i).2.2.1.le) (fun i => (hAB i).2.2.2.2.1.le)
      ayC hflat htη
end Poincare.Manifold.kG.akl.Terminal
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.aAp
open Poincare.Geometry.Euclidean Poincare.Geometry.Manifold
open Saddle.Wall.Arc.Separation.Orientation
private abbrev E2 := Qf Real (Fin 2)
private abbrev E3 := Qf Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
theorem gN8
    (J : Qh (𝓡 3) (𝓡 3) E3 E3 ∞)
    {f : S2 → E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) :
    _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (J ∘ f) := by
  apply bj0 (J.contMDiff.comp hf.contMDiff)
    (J.injective.comp hf.isEmbedding.injective)
  intro q
  rw [mfderiv_comp q (J.contMDiff.mdifferentiable (by simp) _)
    (hf.contMDiff.mdifferentiable (by simp) _)]
  exact (J.mfderivToContinuousLinearEquiv (by simp) (f q)).injective.comp
    ((hf.isImmersion.isImmersionAt q).drR (by simp))
private theorem qrS
    (J : Qh (𝓡 3) (𝓡 3) E3 E3 ∞)
    {k : E2 → E3} (hk : ContDiff Real ∞ k)
    (hki : ∀ x, Injective (fderiv Real k x)) (x : E2) :
    Injective (fderiv Real (J ∘ k) x) := by
  rw [fderiv_comp x (J.contMDiff.contDiff.differentiable (by simp) _)
    (hk.differentiable (by simp) _)]
  apply Injective.comp ?_ (hki x)
  have hi := (J.mfderivToContinuousLinearEquiv (by simp) (k x)).injective
  change Injective (mfderiv (𝓡 3) (𝓡 3) J (k x)) at hi
  rw [mfderiv_eq_fderiv] at hi
  convert! hi using 1
variable {f : S2 → E3} {v : E3} {c R : Real}
def reflected (S : aAp f v c R) :
    aAp (arS S.avY ∘ f) v (-c) R := by
  let J := arS S.avY
  let D := J.trans (S.D.trans J)
  let T := fra S.T
  have hD (q : S2) : D ((J ∘ f) q) = J (S.D (f q)) := by
    change J (S.D (J (J (f q)))) = _
    rw [cF9]
  have j6A : (fun q : S2 => D ((J ∘ f) q)) = J ∘ (fun q => S.D (f q)) := funext hD
  have abC : T '' (univ ×ˢ Icc (-S.a) S.a) =
      S.T '' (univ ×ˢ Icc (-S.a) S.a) := by
    ext q
    constructor
    · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, heq⟩
      exact ⟨(u, -t), ⟨hu, by constructor <;> linarith [ht.1, ht.2]⟩, heq⟩
    · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, heq⟩
      refine ⟨(u, -t), ⟨hu, by constructor <;> linarith [ht.1, ht.2]⟩, ?_⟩
      simpa only [T, mrR, neg_neg] using heq
  have aum (t : Real) (ht : t ∈ Icc (-(2 * S.a)) (2 * S.a)) :
      ((fun x : Hemisphere.Plane v => (-c + t) • v + (S.A x : E3)) '' closedBall 0 1) ∩
        range (fun q => D ((J ∘ f) q)) =
      (fun q => D ((J ∘ f) q)) '' range (fun q : S1 => T (q, t)) := by
    have hneg : -t ∈ Icc (-(2 * S.a)) (2 * S.a) := by
      constructor <;> linarith [ht.1, ht.2]
    have adH : J '' ((fun x : Hemisphere.Plane v =>
        (c + -t) • v + (S.A x : E3)) '' closedBall 0 1) =
        (fun x : Hemisphere.Plane v => (-c + t) • v + (S.A x : E3)) '' closedBall 0 1 := by
      rw [image_image]
      apply image_congr
      intro x _
      change J ((c + -t) • v + (S.A x : E3)) = _
      rw [emV]
      congr 2
      ring
    rw [j6A, ← adH, range_comp, ← image_inter (f := (J : E3 → E3)) J.injective,
      S.iHV (-t) hneg, image_image]
    rfl
  refine {
    f3q := gN8 J S.f3q
    avY := S.avY
    p := S.p
    j6B := by
      simpa only [comp_apply, J, aWU] using (congrArg Neg.neg S.j6B)
    D := D
    ccF := ?_
    mrS := ?_
    K := J '' S.K
    mrT := S.mrT.image J.continuous
    support_subset := ?_
    j6C := ?_
    ezZ := j6A.symm ▸ gN8 J S.ezZ
    ε := S.ε
    ε_pos := S.ε_pos
    mrU := S.mrU
    T := T
    iG_source := by
      simpa only [T, neg_neg] using (zDV S.T S.iG_source)
    iG_smooth := zDW S.T S.iG_smooth
    iG_symm_smooth := zDX S.T S.iG_symm_smooth
    j6D := ?_
    γ := S.γ
    iHW := S.iHW
    cylinder := ?_
    A := S.A
    dGY := S.dGY
    qrT := by
      simpa only [add_zero] using (aum 0 ⟨by linarith [S.a_pos], by linarith [S.a_pos]⟩)
    a := S.a
    a_pos := S.a_pos
    bgd := S.bgd
    eeV := S.eeV
    s := S.s
    s_pos := S.s_pos
    ccG := S.ccG
    ap9 := S.apw
    apw := S.ap9
    cDi := S.cDj
    cDj := S.cDi
    gN9 := S.gOa
    gOb := S.gOc
    gOa := S.gN9
    gOc := S.gOb
    eeW := S.eeW.symm
    eYC := by simpa only [T, mrR, neg_neg] using S.eYD
    eYD := S.eYC
    iHX := by
      rw [abC]
      convert S.iHX using 1
      ext x
      simp only [mem_union]
      tauto
    f3r := by rw [abC, S.f3r, union_comm]
    aWH := S.aWI
    aWI := S.aWH
    eYE := S.eYF
    eYF := S.eYE
    iHY := S.iHZ
    iH1 := S.iH2
    iHZ := S.iHY
    iH2 := S.iH1
    ez0 := S.ez1
    f3s := S.f3t
    ez1 := S.ez0
    f3t := S.f3s
    aKt := J ∘ S.aKs
    aKs := J ∘ S.aKt
    gOd := J.contMDiff.contDiff.comp S.gOe
    gOe := J.contMDiff.contDiff.comp S.gOd
    iH3 := J.injective.comp S.iH4
    iH4 := J.injective.comp S.iH3
    j6E := qrS J S.gOe S.j6F
    j6F := qrS J S.gOd S.j6E
    iH5 := ?_
    iH6 := ?_
    frb := ?_
    frc := ?_
    ayM := J ∘ S.ay8
    ay8 := J ∘ S.ayM
    fqX := gN8 J S.fqY
    fqY := gN8 J S.fqX
    gOf := ?_
    dsd := fun x hx => congrArg J (S.dsf x hx)
    dsf := fun x hx => congrArg J (S.dsd x hx)
    cKX := fun y hy => (congrArg J (S.cKY y hy)).trans (hD y).symm
    cKY := fun y hy => (congrArg J (S.cKX y hy)).trans (hD y).symm
    ez2 := ?_
    ez3 := ?_
    iHV := aum }
  · intro x
    change inner Real v (J (S.D (J x))) = _
    simp only [J, aWU, S.ccF, neg_neg]
  · intro x hx
    change J (S.D (J x)) = x
    have hJx : inner Real v (J x) = c := by rw [aWU, hx, neg_neg]
    rw [S.mrS _ hJx, cF9]
  · rintro y ⟨x, hx, rfl⟩
    have h : |inner Real v x - c| ≤ R := S.support_subset hx
    change |inner Real v (J x) - -c| ≤ R
    simpa only [J, aWU, neg_sub_neg, abs_sub_comm] using h
  · intro x hx
    change J (S.D (J x)) = x
    have hJx : J x ∉ S.K := by
      intro hmem
      exact hx ⟨J x, hmem, cF9 S.avY x⟩
    rw [S.j6C _ hJx, cF9]
  · simpa only [T, mrR, neg_zero, comp_apply, J,
      aWU, preimage, mem_singleton_iff, neg_inj] using S.j6D
  · intro q t ht
    rw [hD]
    change J (S.D (f (S.T (q, -t)))) = _
    rw [S.cylinder q (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      emV]
    congr 2
    ring
  · intro x
    change |inner Real v (J (S.aKs x)) - (-c - S.a)| < S.a / 2
    rw [aWU, show -inner Real v (S.aKs x) - (-c - S.a) =
      -(inner Real v (S.aKs x) - (c + S.a)) by ring, abs_neg]
    exact S.iH6 x
  · intro x
    change |inner Real v (J (S.aKt x)) - (-c + S.a)| < S.a / 2
    rw [aWU, show -inner Real v (S.aKt x) - (-c + S.a) =
      -(inner Real v (S.aKt x) - (c - S.a)) by ring, abs_neg]
    exact S.iH5 x
  · rw [image_comp, S.frc, fC4]
    simp only [neg_add_rev, neg_neg]
    congr 2 <;> ring
  · rw [image_comp, S.frb, fC4]
    congr 2 <;> ring
  · apply disjoint_left.mpr
    rintro x ⟨q, rfl⟩ ⟨r, hr⟩
    exact disjoint_left.mp S.gOf (mem_range_self r)
      ⟨q, (J.injective hr).symm⟩
  · rw [range_comp, S.ez3, image_union, image_image, j6A]
    rw [image_image]
    rfl
  · rw [range_comp, S.ez2, image_union, image_image, j6A]
    rw [image_image]
    rfl
@[simp] theorem afuO (S : aAp f v c R) :
    S.reflected.ayM = arS S.avY ∘ S.ay8 := rfl
@[simp] theorem afuP (S : aAp f v c R) :
    S.reflected.ay8 = arS S.avY ∘ S.ayM := rfl
@[simp] theorem afuQ (S : aAp f v c R) : S.reflected.ap9 = S.apw := rfl
@[simp] theorem afuR (S : aAp f v c R) : S.reflected.apw = S.ap9 := rfl
@[simp] theorem afuS (S : aAp f v c R) : S.reflected.aWH = S.aWI := rfl
@[simp] theorem afuT (S : aAp f v c R) : S.reflected.aWI = S.aWH := rfl
@[simp] theorem afuU (S : aAp f v c R) : S.reflected.a = S.a := rfl
@[simp] theorem afuV (S : aAp f v c R) : S.reflected.s = S.s := rfl
end Poincare.Manifold.kG.aAp
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU.cjg
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "A" => (V1 × V2)
local notation "Rim" => Set.prod (sphere (0 : V1) 1) (sphere (0 : V2) 1)
variable {U M ι : Type*} [Qc U] [Qd ℝ U]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K : SimplicialComplex ℝ A} {j : A → t.Carrier} {R : Set M}
  {D : a9E step K j R Rim}
  {a b : K.space} {W : Set s.Carrier} {ε : ℝ}
  (N : cjg D a b W ε)
theorem mWi
    (hcard : ∀ q ∈ K.faces, q.card ≤ 3)
    (hW : W ∩ D.cMB ⊆ {D.projected a})
    {z : V3} (hz : z ∈ N.bnE.space)
    (hzJ : z ∈ interior N.support.space) (hz0 : (N.coordinates z).2 = 0)
    (V : Set s.Carrier) (hV : IsOpen V) (hzV : N.chart.symm z ∈ V) :
    ∃ T : Qa s.Carrier V3,
      N.chart.symm z ∈ T.source ∧ T (N.chart.symm z) = 0 ∧
      T.source ⊆ V ∩ (N.chart.source ∩ interior (s.projection ⁻¹' R)) ∧
      (∀ k, (s.charts k).symm.trans T ∈ jz V3) ∧
      (step.projection ∘ step.inclusion) ⁻¹' T.source =
        (N.window.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∪
          (N.window.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∧
      (∀ y ∈ T.source, y ∈ (step.projection ∘ step.inclusion) ''
        ((N.ambient 1 ∘ D.endpoint) '' K.space ∩ N.window.left.source) ↔
          (N.coordinates (T y)).1.1 = 0) ∧
      ∀ y ∈ T.source, y ∈ (step.projection ∘ step.inclusion) ''
        ((N.ambient 1 ∘ D.endpoint) '' K.space ∩ N.window.right.source) ↔
          (N.coordinates (T y)).2 = 0 := by
  let O := interior N.support.space ∩ (N.chart.target ∩ N.chart.symm ⁻¹' V)
  have hO : IsOpen O := isOpen_interior.inter
    (N.chart.symm.isOpen_inter_preimage hV)
  have hzO : z ∈ O := ⟨hzJ, N.aTZ (interior_subset hzJ), hzV⟩
  obtain ⟨H, hzH, hHO, hH0, apQ, hflat, ajQ⟩ :=
    N.mWk hcard hW hz hzJ hz0 O hO hzO
  apply khl s.charts
    (step.projection ∘ step.inclusion) N.window
    ((N.ambient 1 ∘ D.endpoint) '' K.space) N.chart N.coordinates
    N.support.space N.bnE.space (interior (s.projection ⁻¹' R)) V
    (fun y hy ↦ (N.bc4 hy).2.2) N.dZf N.aTZ
    N.iT3 hzJ H hzH hH0 hHO apQ
    (fun y hy _ ↦ (N.bc4 hy).2.1) ?_ ajQ
  intro y hy hyH
  rw [N.iT2]
  exact (N.eih y hy).trans (hflat (N.chart y) hyH)
end Geometry.aaU.cjg
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO.Annuli
open Classical in
theorem abdR
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (N : Bool → Set E) (hN : ∀ b, IsClosed (N b))
    (iTF : Disjoint (N false) (N true))
    (hconn : IsPreconnected (K.space ∪ ⋃ b, N b))
    (c : ∀ b, m9 1 (1 / 8) ≃ₜ N b)
    (j8 : ∀ b x, (c b x : E) ∈ K.space ↔
      depth 1 x = -(1 / 8 : ℝ) ∨ depth 1 x = 1 / 8)
    (B : Bool × Bool → SimplicialComplex ℝ E) (hBK : ∀ i, B i ≤ K)
    (gamma : ∀ i, sphere (0 : Fin 2 → ℝ) 1 ≃ₜ (B i).space)
    (kN : ∀ i, (gamma i).f8)
    (oW : ∀ i x, (c i.1 x : E) ∈ (B i).space ↔
      depth 1 x = if i.2 then (1 / 8 : ℝ) else -(1 / 8 : ℝ)) :
    ∃ r : Bool → Bool → K.lJ.pZ.ConnectedComponent,
      (∀ b s, B (b, s) ≤ K.abX (r b s)) ∧
      (dZc r).Connected ∧
      ∀ C, ∃ b s, r b s = C := by
  classical
  let : Finite K.vertices := (K.asy hK).to_subtype
  have cDu (i : Bool × Bool) : IsConnected (B i).space :=
    (cVz (B i) (hK.subset (hBK i)) (gamma i) (kN i)).2.2.1
  obtain ⟨r₀, hr₀, _⟩ := kjW K hK B hBK cDu
  let r := fun b s ↦ r₀ (b, s)
  have r7 : (dZc r).Connected := by
    apply abdJ
      (fun C ↦ (K.abX C).space) N r
      (fun C ↦ ((K.abX C).adC
        (hK.subset (K.aqj C))).isClosed) hN
      (fun C ↦ (K.bD4 C).nonempty)
      K.c4W iTF ?_ ?_
    · intro C b nZ
      obtain ⟨x, hxC, hxN⟩ := nZ
      let p := (c b).symm ⟨x, hxN⟩
      have hp : (c b p : E) = x := congrArg Subtype.val ((c b).apply_symm_apply _)
      have hxK := SimplicialComplex.zV (K.aqj C) hxC
      have hd := (j8 b p).mp (hp ▸ hxK)
      have H (s : Bool) (hs : depth 1 p = if s then (1 / 8 : ℝ) else -(1 / 8 : ℝ)) :
          C = r b s := by
        have hxB : x ∈ (B (b, s)).space := hp ▸ (oW (b, s) p).mpr hs
        exact ((f9I K (B (b, s)) (r b s) C
          (hr₀ (b, s)) hxB).mp hxC).symm
      exact hd.elim (fun hd ↦ Or.inl (H false hd)) (fun hd ↦ Or.inr (H true hd))
    · simpa only [K.eCq] using hconn
  exact ⟨r, fun b s ↦ hr₀ (b, s), r7, abdK r r7⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ Topology
open _root_.dO
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "Cyl" => Set.prod Q (Icc (-1 : ℝ) 1)
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
variable (L : Submodule ℤ V2) {α : Type*}
  {e : α → Qa (lY (Fin 1) (Fin 2) L) V3}
  {h : Qa (V1 × V2) V3}
  (retained : aQR (Fin 1) (Fin 2) L e h)
  {S : SimplicialComplex ℝ (V1 × V2)}
  {f : (V1 × V2) → aIU L retained}
  {r : aIU L retained → ℝ} {C : Set (aIU L retained)}
  (s : Geometry.aaU.Stage (fun _ : Unit ↦
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe
      (aIU L retained) (b7R L retained)) S f r C)
theorem abdt
    (hS : S.space = source)
    (ae5 : ∀ x ∈ sphere (0 : V1) 1 ×ˢ Q, (f x : V3) = h (coordinates x))
    (period : Circle ≃ₜ Q) {l d : ℝ} (hd : 0 < d) (oT : 4 * d < l)
    (A : Fin 2 → Set P2) (B : ∀ k, azb l d (A k)) (j : Fin 2)
    (hA : ∀ k, A k ⊆ {p : P2 | -1 < depth 8 p ∧ depth 8 p < 1})
    (aZe : aeD 8 1 ⊆ (B j).outer.inside)
    (ate : closure (B j.rev).outer.inside ⊆
      {p : P2 | -1 < depth 8 p ∧ depth 8 p < 1})
    (f₀ : P2 → s.Carrier) (hf₀ : e5 s.charts f₀ Ann)
    (oL : ∀ b z, f₀ (ab3 b z) = s.aRB hS b (period z))
    (τ : (P2 × ℝ) → s.Carrier) (hτ : e5 s.charts τ (aeU l d))
    (abD : ∀ z ∈ aeU l d, ∀ w ∈ aeU l d,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : Qi (4 * l)) = (w.2 : Qi (4 * l)))
    (hvalue : ∀ (k : Fin 2) (t : ℝ) (_ht : t ∈ Icc 0 (4 * l)) (u : Icc (-d) d),
      f₀ ((B k).chart ⟨aen l (by linarith) ((t : Qi (4 * l)), u),
        ax1 hd oT _ u⟩) = τ (a05 k u, t)) : False := by
  obtain ⟨oa, _, hoa, _, ho0, ho1, _⟩ := Annuli.kja
    (B j) (hA j) aZe (by norm_num) (by norm_num)
  obtain ⟨C₀, hC₀, kgp⟩ := Annuli.egG
  let O := aeD 8 (-1) \ (B j).outer.inside
  let outer : Cyl ≃ₜ O := C₀.symm.trans oa
  have o9 : outer.f8 := hC₀.symm.trans hoa
  have hOU : O ⊆ Ann := fun x hx ↦
    ((Annuli.ki9 (B j) (hA j) aZe).1 x hx).1
  have ju (x : Cyl) : x.val.2 = depth 8 (C₀.symm x : P2) := by
    simpa only [C₀.apply_symm_apply] using kgp (C₀.symm x)
  have mVp (x : Cyl) : x.val.2 = -1 ↔ depth 8 (outer x : P2) = -1 := by
    rw [ju]
    exact ho0 (C₀.symm x)
  have kS := (Annuli.gUI (B j) (hA j)).1
  have hOA (x : Cyl) : (outer x : P2) ∈ A j ↔ x.val.2 = 1 := by
    rw [ju]
    exact (show (outer x : P2) ∈ A j ↔ (outer x : P2) ∈ (B j).outer.boundary ℝ from
      ⟨fun hx ↦ kS.subset ⟨hx, (outer x).property⟩,
        fun hx ↦ (kS.symm.subset hx).1⟩).trans (ho1 (C₀.symm x)).symm
  obtain ⟨H, hH, hH0, hH1⟩ := Annuli.mT1
    (L := l) hd (by linarith)
  let collar := H.trans (B j).chart
  have ad6 : collar.f8 := hH.trans (B j).bwT
  have hAO (x : Cyl) : (collar x : P2) ∈ O ↔ x.val.2 = -1 := by
    exact (show (collar x : P2) ∈ O ↔ (collar x : P2) ∈ (B j).outer.boundary ℝ from
      ⟨fun hx ↦ kS.subset ⟨(collar x).property, hx⟩,
        fun hx ↦ (kS.symm.subset hx).2⟩).trans
          (((B j).dug (H x)).trans (hH0 x).symm)
  obtain ⟨q, _, hq⟩ := Annuli.iS0
    outer collar o9 ad6 hOA hAO
  obtain ⟨a, _, ha, _, _, ha0, ha1⟩ := Annuli.iSO
    s.charts s.compatible hd oT (b := d / 2) (by linarith) (by linarith)
    A (fun k ↦ (B k).chart) f₀ τ hτ abD hvalue j
  let F₀ : C(Cyl, s.Carrier) := ⟨fun x ↦ f₀ (outer x),
    (hf₀.continuousOn.mono hOU).domRestrict.comp outer.continuous⟩
  let F₁ : C(Cyl, s.Carrier) := ⟨fun x ↦ a (H x),
    ha.continuousOn.domRestrict.comp H.continuous⟩
  have ajN (u : Q) : F₀ (Annuli.bnD u 1) =
      F₁ (Annuli.bnD (q u) 0) := by
    change f₀ (outer _) = a (H _)
    rw [ha0 _ ((hH0 _).mp (by norm_num [Annuli.bnD]))]
    apply congrArg f₀
    convert (hq u).symm using 1 <;> norm_num [Annuli.bnD, collar]
  let ddp := closure (B j.rev).inner.inside
  have bqY : ddp ⊆ Ann := fun x hx ↦ arO.mpr
    ⟨(ate (subset_closure ((B j.rev).nested hx))).1.le,
      (ate (subset_closure ((B j.rev).nested hx))).2.le⟩
  let cap : C(ddp, s.Carrier) := ⟨fun x ↦ f₀ x, (hf₀.continuousOn.mono bqY).domRestrict⟩
  have mVq (u : Q) : ((B j.rev).chart (H (Annuli.bnD (q u) 1)) : P2) ∈
      ddp := by
    have hh := ((B j.rev).beE (H (Annuli.bnD (q u) 1))).mpr
      ((hH1 _).mp (by norm_num [Annuli.bnD]))
    have hh' := ((B j.rev).inner.bJb
      (B j.rev).aGu (B j.rev).aGv).symm ▸ hh
    simpa only [closure_closure] using hh'.1
  let aAh : C(Q, ddp) := ⟨fun u ↦
    ⟨(B j.rev).chart (H (Annuli.bnD (q u) 1)), mVq u⟩,
    (continuous_subtype_val.comp ((B j.rev).chart.continuous.comp
      (H.continuous.comp (Annuli.e27.comp
        (continuous_const.prodMk q.continuous))))).subtype_mk _⟩
  have hcap (u : Q) : F₁ (Annuli.bnD (q u) 1) = cap (aAh u) :=
    ha1 (H (Annuli.bnD (q u) 1))
      ((hH1 _).mp (by norm_num [Annuli.bnD]))
  have aag := Annuli.q6z
    ((B j.rev).inner.aK1
      (B j.rev).aGu (B j.rev).aGv)
    F₀ F₁ q ajN cap aAh hcap
  have lW (u : Q) : (ab3 false (period.symm u) : P2) ∈ O := by
    have hh : depth 8 (ab3 false (period.symm u) : P2) = -1 :=
      bcZ false (period.symm u)
    refine ⟨(a0d 8 (-1) _).mpr hh.ge, ?_⟩
    intro hin
    have hlt := (bgn 8 (-1) _).mp
      ((Annuli.ehW (B j) (hA j)).2.2.1 (subset_closure hin))
    linarith
  let rim : C(Q, O) := ⟨fun u ↦ ⟨ab3 false (period.symm u), lW u⟩,
    ((continuous_subtype_val.comp (b3t false)).comp
      period.symm.continuous).subtype_mk _⟩
  let p : C(Q, Q) := ⟨fun u ↦ ⟨(outer.symm (rim u)).val.1, (outer.symm (rim u)).property.1⟩,
    (continuous_fst.comp (continuous_subtype_val.comp
      (outer.symm.continuous.comp rim.continuous))).subtype_mk _⟩
  have hp (u : Q) : Annuli.bnD (p u) 0 = outer.symm (rim u) := by
    have hh := (mVp (outer.symm (rim u))).mpr (by
      rw [outer.apply_symm_apply]
      exact bcZ false (period.symm u))
    apply Subtype.ext
    exact Prod.ext rfl (by simpa [Annuli.bnD] using hh.symm)
  have hn := aag.comp_left p
  have heq : (⟨fun u ↦ F₀ (Annuli.bnD u 0),
      F₀.continuous.comp (Annuli.e27.comp
        (continuous_const.prodMk continuous_id))⟩ : C(Q, s.Carrier)).comp p =
      s.aRB hS false := by
    ext u
    change f₀ (outer (Annuli.bnD (p u) 0)) = _
    rw [hp, outer.apply_symm_apply]
    change f₀ (ab3 false (period.symm u)) = _
    rw [oL, period.apply_symm_apply]
  rw [heq] at hn
  exact abdu L retained s hS ae5 false hn
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "Cyl" => Set.prod (sphere (0 : Fin 2 → ℝ) 1) (Icc (-1 : ℝ) 1)
theorem abbb
    {A₀ A₁ : Set P2} {l₀ r₀ l₁ r₁ L d : ℝ}
    (B₀ : azb l₀ r₀ A₀) (B₁ : azb l₁ r₁ A₁)
    (hA₀ : A₀ ⊆ {p : P2 | -d < depth L p ∧ depth L p < d})
    (hA₁ : A₁ ⊆ {p : P2 | -d < depth L p ∧ depth L p < d})
    (aZe : aeD L d ⊆ B₁.outer.inside)
    (aF5 : closure B₁.outer.inside ⊆ B₀.inner.inside)
    (hd : 0 < d) (oT : 2 * d < L) :
    let O := aeD L (-d) \ B₀.outer.inside
    let I := closure B₁.inner.inside \ interior (aeD L d)
    ∃ (outer : Cyl ≃ₜ O) (inner : Cyl ≃ₜ I),
      outer.f8 ∧ inner.f8 ∧
      O ⊆ m9 L d ∧ I ⊆ m9 L d ∧
      (∀ x : Cyl, x.val.2 = -1 ↔ depth L (outer x : P2) = -d) ∧
      (∀ x : Cyl, x.val.2 = 1 ↔ depth L (inner x : P2) = d) ∧
      (∀ x : Cyl, (outer x : P2) ∈ A₀ ↔ x.val.2 = 1) ∧
      (∀ p : m9 l₀ r₀, (B₀.chart p : P2) ∈ O ↔ depth l₀ p = -r₀) ∧
      (∀ p : m9 l₁ r₁, (B₁.chart p : P2) ∈ I ↔ depth l₁ p = r₁) ∧
      (∀ x : Cyl, (inner x : P2) ∈ A₁ ↔ x.val.2 = -1) ∧
      (∀ x : Cyl, (outer x : P2) ∈ A₀ ∪ A₁ ↔ x.val.2 = 1) ∧
      (∀ x : Cyl, (inner x : P2) ∈ A₀ ∪ A₁ ↔ x.val.2 = -1) ∧
      (∀ x : O, depth L x < d) ∧ (∀ x : I, -d < depth L x) := by
  dsimp only
  obtain ⟨oa, _, ia, hoa, _, hia, ho0, ho1, _, _, hi0, hi1, _⟩ :=
    abbc B₀ B₁ hA₀ hA₁ aZe aF5 hd oT
  obtain ⟨C, hC, hCv⟩ := egG
  let outer := C.symm.trans oa
  let inner := C.symm.trans ia
  have ju (x : Cyl) : x.val.2 = depth 8 (C.symm x : P2) := by
    simpa only [C.apply_symm_apply] using hCv (C.symm x)
  have q5d (x : Cyl) : (outer x : P2) ∈ B₀.outer.boundary ℝ ↔ x.val.2 = 1 := by
    rw [ju]
    exact (ho1 (C.symm x)).symm
  have dNt (x : Cyl) : (inner x : P2) ∈ B₁.inner.boundary ℝ ↔ x.val.2 = -1 := by
    rw [ju]
    exact (hi0 (C.symm x)).symm
  have hO := (gUI B₀ hA₀).1
  have hI := (gUI B₁ hA₁).2
  have hU := aba9 B₀ B₁ hA₀ hA₁ aF5
  have abbd : aeD L d ⊆ B₀.outer.inside :=
    aZe.trans (subset_closure.trans (aF5.trans (subset_closure.trans B₀.nested)))
  have hbO := (ki9 B₀ hA₀ abbd).1
  have hbI := (ki9 B₁ hA₁ aZe).2
  refine ⟨outer, inner, hC.symm.trans hoa, hC.symm.trans hia,
    fun x hx ↦ (hbO x hx).1, fun x hx ↦ (hbI x hx).1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun x ↦ (hbO x x.property).2, fun x ↦ (hbI x x.property).2⟩
  · intro x
    rw [ju]
    exact ho0 (C.symm x)
  · intro x
    rw [ju]
    exact hi1 (C.symm x)
  · intro x
    exact (show (outer x : P2) ∈ A₀ ↔ (outer x : P2) ∈ B₀.outer.boundary ℝ from
      ⟨fun h ↦ hO.subset ⟨h, (outer x).property⟩, fun h ↦ (hO.symm.subset h).1⟩).trans
        (q5d x)
  · intro p
    exact (show (B₀.chart p : P2) ∈ aeD L (-d) \ B₀.outer.inside ↔
        (B₀.chart p : P2) ∈ B₀.outer.boundary ℝ from
      ⟨fun h ↦ hO.subset ⟨(B₀.chart p).property, h⟩,
        fun h ↦ (hO.symm.subset h).2⟩).trans (B₀.dug p)
  · intro p
    exact (show (B₁.chart p : P2) ∈ closure B₁.inner.inside \ interior (aeD L d) ↔
        (B₁.chart p : P2) ∈ B₁.inner.boundary ℝ from
      ⟨fun h ↦ hI.subset ⟨(B₁.chart p).property, h⟩,
        fun h ↦ (hI.symm.subset h).2⟩).trans (B₁.beE p)
  · intro x
    exact (show (inner x : P2) ∈ A₁ ↔ (inner x : P2) ∈ B₁.inner.boundary ℝ from
      ⟨fun h ↦ hI.subset ⟨h, (inner x).property⟩, fun h ↦ (hI.symm.subset h).1⟩).trans
        (dNt x)
  · intro x
    exact (show (outer x : P2) ∈ A₀ ∪ A₁ ↔ (outer x : P2) ∈ B₀.outer.boundary ℝ from
      ⟨fun h ↦ hU.1.subset ⟨h, (outer x).property⟩, fun h ↦ (hU.1.symm.subset h).1⟩).trans
        (q5d x)
  · intro x
    exact (show (inner x : P2) ∈ A₀ ∪ A₁ ↔ (inner x : P2) ∈ B₁.inner.boundary ℝ from
      ⟨fun h ↦ hU.2.subset ⟨h, (inner x).property⟩, fun h ↦ (hU.2.symm.subset h).1⟩).trans
        (dNt x)
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem abbR
    {X ι : Type*} [Qb X] [T2Space X]
    (e : ι → Qa X V3)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (J : SimplicialComplex ℝ P2) (hJ : J.faces.Finite)
    {A : Fin 2 → Set P2} {L d b : ℝ} (B : ∀ k, azb L d (A k))
    (ate : ∀ k, closure (B k).outer.inside ⊆ interior J.space)
    (hdis : Disjoint (closure (B 0).outer.inside) (closure (B 1).outer.inside))
    (hd : 0 < d) (oT : 4 * d < L) (hb : 0 < b) (hbd : b < d)
    (f : P2 → X) (hf : e5 e f J.space)
    (τ : C3 → X) (hτ : e5 e τ (aeU L d))
    (abD : ∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : Qi (4 * L)) = (w.2 : Qi (4 * L)))
    (hvalue : ∀ (k : Fin 2) (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
      f ((B k).chart ⟨aen L (by linarith) ((s : Qi (4 * L)), u),
        ax1 hd oT _ u⟩) = τ (a05 k u, s)) :
    ∃ (H : closure (B 0).inner.inside ≃ₜ closure (B 1).inner.inside)
      (a : Fin 2 → P2 → X) (g : P2 → X),
      H.f8 ∧
      (∀ x : closure (B 0).inner.inside,
        (H x : P2) ∈ (B 1).inner.boundary ℝ ↔ (x : P2) ∈ (B 0).inner.boundary ℝ) ∧
      (∀ k, Topology.IsEmbedding (fun p : m9 L d ↦ a k p)) ∧
      (∀ k, e5 e (a k) (m9 L d)) ∧
      (∀ k, a k '' m9 L d ⊆ τ '' aeU L d) ∧
      Disjoint (a 0 '' m9 L d) (a 1 '' m9 L d) ∧
      e5 e g J.space ∧
      (∀ x : closure (B 0).inner.inside, g (H x) = f x) ∧
      (∀ x : closure (B 1).inner.inside, g (H.symm x) = f x) ∧
      EqOn g f (J.space \ ((B 0).outer.inside ∪ (B 1).outer.inside)) ∧
      EqOn g f (frontier J.space) ∧
      (∀ k (p : m9 L d), g ((B k).chart p) = a k p) ∧
      g '' J.space = ((f '' closure (B 0).inner.inside ∪ f '' closure (B 1).inner.inside) ∪
        f '' (J.space \ ((B 0).outer.inside ∪ (B 1).outer.inside))) ∪
          (a 0 '' m9 L d ∪ a 1 '' m9 L d) := by
  classical
  obtain ⟨H, hH, hHb, mTZ, iFF⟩ := q5x (B 0) (B 1)
  obtain ⟨O, hO, hOs, lW⟩ := q5y J hJ (B 0) (B 1)
    (ate 0) (ate 1) hdis
  obtain ⟨a, b3x, a3w, cw0, cpw, eDi, duk⟩ :=
    abbS e lV hd oT hb hbd A
      (fun k ↦ (B k).chart) f τ hτ abD hvalue
  have hI (k : Fin 2) := (B k).inner.aK1
    (B k).aGu (B k).aGv
  have hP (k : Fin 2) := (B k).outer.aK1
    (B k).aN9 (B k).aOa
  have dha (k : Fin 2) : closure (B k).inner.inside ⊆ J.space :=
    (B k).nested.trans (subset_closure.trans ((ate k).trans interior_subset))
  have hfI (k : Fin 2) : e5 e f (closure (B k).inner.inside) := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hI k
    simpa only [hKs] using hf.restrict_finite K hK (hKs.subset.trans (dha k))
  obtain ⟨v₀, hv₀, hv₀I, hv₀A, hv₀P, abbW⟩ :=
    q5w e lV (B 0) (B 1) H.symm hH.symm iFF f (a 0)
      (hfI 1) (a3w 0) (eDi 0) (duk 0)
  obtain ⟨v₁, hv₁, hv₁I, hv₁A, hv₁P, abb0⟩ :=
    q5w e lV (B 1) (B 0) H hH mTZ f (a 1)
      (hfI 0) (a3w 1) (eDi 1) (duk 1)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨P₀, hP₀, dun, _⟩, _⟩, _⟩ := hP 0
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨P₁, hP₁, e2U, _⟩, _⟩, _⟩ := hP 1
  obtain ⟨v, hv, hv0, hv1⟩ := bJ8 lV P₀ P₁ hP₀ hP₁
    (by simpa only [dun] using hv₀) (by simpa only [e2U] using hv₁)
    (fun x hx hy ↦ (disjoint_left.mp hdis (dun.subset hx) (e2U.subset hy)).elim)
  obtain ⟨P, hPf, hPs⟩ := P₀.a8k P₁ hP₀ hP₁
  have dI1 : closure (B 0).outer.inside ∩ O.space = (B 0).outer.boundary ℝ := by
    rw [hOs, ← (B 0).outer.aDc (B 0).aN9 (B 0).aOa,
      frontier, ((B 0).outer.aP6 (B 0).aN9 (B 0).aOa).interior_eq]
    ext x
    constructor
    · exact fun hx ↦ ⟨hx.1, fun h ↦ hx.2.2 (Or.inl h)⟩
    · intro hx
      refine ⟨hx.1, interior_subset (ate 0 hx.1), ?_⟩
      rintro (h | h)
      · exact hx.2 h
      · exact disjoint_left.mp hdis hx.1 (subset_closure h)
  have dI2 : closure (B 1).outer.inside ∩ O.space = (B 1).outer.boundary ℝ := by
    rw [hOs, ← (B 1).outer.aDc (B 1).aN9 (B 1).aOa,
      frontier, ((B 1).outer.aP6 (B 1).aN9 (B 1).aOa).interior_eq]
    ext x
    constructor
    · exact fun hx ↦ ⟨hx.1, fun h ↦ hx.2.2 (Or.inr h)⟩
    · intro hx
      refine ⟨hx.1, interior_subset (ate 1 hx.1), ?_⟩
      rintro (h | h)
      · exact disjoint_left.mp hdis (subset_closure h) hx.1
      · exact hx.2 h
  obtain ⟨g, hg, hgv, hgo⟩ := bJ8 lV P O hPf hO
    (by simpa only [hPs] using hv) (hf.restrict_finite O hO (hOs.subset.trans sdiff_subset)) (by
      intro x hx ho
      rcases hPs.subset hx with hx | hx
      · exact (hv0 hx).trans (hv₀P (dI1.subset ⟨dun.subset hx, ho⟩))
      · exact (hv1 hx).trans (hv₁P (dI2.subset ⟨e2U.subset hx, ho⟩)))
  have hdom : P.space ∪ O.space = J.space := by
    rw [hPs, dun, e2U, hOs]
    apply Subset.antisymm
      (union_subset (union_subset ((ate 0).trans interior_subset)
        ((ate 1).trans interior_subset)) sdiff_subset)
    intro x hx
    by_cases h : x ∈ (B 0).outer.inside ∪ (B 1).outer.inside
    · exact Or.inl (h.imp (fun h ↦ subset_closure h) (fun h ↦ subset_closure h))
    · exact Or.inr ⟨hx, h⟩
  have hg0 (x : P2) (hx : x ∈ closure (B 0).outer.inside) : g x = v₀ x :=
    (hgv (hPs.symm.subset (Or.inl (dun.symm.subset hx)))).trans (hv0 (dun.symm.subset hx))
  have hg1 (x : P2) (hx : x ∈ closure (B 1).outer.inside) : g x = v₁ x :=
    (hgv (hPs.symm.subset (Or.inr (e2U.symm.subset hx)))).trans (hv1 (e2U.symm.subset hx))
  have hgI0 (x : closure (B 0).inner.inside) : g (H x) = f x :=
    (hg1 _ (subset_closure ((B 1).nested (H x).property))).trans (hv₁I x)
  have hgI1 (x : closure (B 1).inner.inside) : g (H.symm x) = f x :=
    (hg0 _ (subset_closure ((B 0).nested (H.symm x).property))).trans (hv₀I x)
  have hgA (k : Fin 2) (p : m9 L d) : g ((B k).chart p) = a k p := by
    fin_cases k
    · exact (hg0 _ ((B 0).carrier.subset ((B 0).chart p).property).1).trans (hv₀A p)
    · exact (hg1 _ ((B 1).carrier.subset ((B 1).chart p).property).1).trans (hv₁A p)
  refine ⟨H, a, g, hH, hHb, b3x, a3w, cw0, cpw, hdom ▸ hg, hgI0, hgI1,
    fun x hx ↦ hgo (hOs.symm.subset hx), fun x hx ↦ hgo (lW hx), hgA, ?_⟩
  have iSW : g '' closure (B 0).outer.inside = v₀ '' closure (B 0).outer.inside :=
    image_congr hg0
  have iSX : g '' closure (B 1).outer.inside = v₁ '' closure (B 1).outer.inside :=
    image_congr hg1
  conv_lhs =>
    rw [← hdom, image_union, hPs, image_union, dun, e2U, iSW, iSX,
      abbW, abb0, image_congr hgo, hOs]
  ac_rfl
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem abbI
    {X ι : Type*} [Qb X] [T2Space X]
    (e : ι → Qa X V3)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (J : SimplicialComplex ℝ P2) (hJ : J.faces.Finite)
    {A : Fin 2 → Set P2} {L d b : ℝ}
    (B : ∀ k, azb L d (A k))
    (ate : closure (B 0).outer.inside ⊆ interior J.space)
    (ake : closure (B 1).outer.inside ⊆ (B 0).inner.inside)
    (hd : 0 < d) (oT : 4 * d < L) (hb : 0 < b) (hbd : b < d)
    (f : P2 → X) (hf : e5 e f J.space)
    (R : Set X) (hin : MapsTo f J.space R)
    (cW : ∀ x ∈ J.space, f x ∈ frontier R ↔ x ∈ frontier J.space)
    (τ : C3 → X) (hτ : e5 e τ (aeU L d))
    (abD : ∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : Qi (4 * L)) = (w.2 : Qi (4 * L)))
    (hτR : τ '' aeU L d ⊆ interior R)
    (hvalue : ∀ (k : Fin 2) (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
      f ((B k).chart ⟨aen L (by linarith) ((s : Qi (4 * L)), u),
        ax1 hd oT _ u⟩) = τ (a05 k u, s))
    (aHl : J.space ∩ f ⁻¹' (τ '' aeU L d) = A 0 ∪ A 1) :
    ∃ (H : closure (B 1).inner.inside ≃ₜ closure (B 0).inner.inside)
      (copy : P2 → P2) (a g : P2 → X),
      H.f8 ∧ fF copy (closure (B 1).inner.inside) ∧
      (∀ x : closure (B 1).inner.inside, copy x = (H x : P2)) ∧
      copy '' closure (B 1).inner.inside = closure (B 0).inner.inside ∧
      Topology.IsEmbedding (fun p : m9 L d ↦ a p) ∧
      e5 e a (m9 L d) ∧
      a '' m9 L d ⊆ τ '' aeU L d ∧
      e5 e g J.space ∧ MapsTo g J.space R ∧
      (∀ x ∈ J.space, g x ∈ frontier R ↔ x ∈ frontier J.space) ∧
      (∀ x : closure (B 1).inner.inside, g (copy x) = f x) ∧
      EqOn g f (J.space \ (B 0).outer.inside) ∧ EqOn g f (frontier J.space) ∧
      (∀ p : m9 L d, g ((B 0).chart p) = a p) ∧
      (∀ z ∈ A 0, ∀ w ∈ J.space, g w = g z → w = z) ∧
      g '' J.space = (f '' closure (B 1).inner.inside ∪
        f '' (J.space \ (B 0).outer.inside)) ∪ a '' m9 L d := by
  obtain ⟨H, copy, a, g, hH, hcopy, fvF, iSN, hai, a3w, cw0,
    abw, aas, hout, lW, ad6, af9, himage⟩ :=
    abbE e lV J hJ B ate ake
      hd oT hb hbd f hf τ hτ abD hvalue aHl
  have eDj : closure (B 0).inner.inside ⊆ interior J.space :=
    (B 0).nested.trans (subset_closure.trans ate)
  have bCh : closure (B 1).inner.inside ⊆ interior J.space :=
    (B 1).nested.trans (subset_closure.trans
      (ake.trans (subset_closure.trans eDj)))
  have hgI (x : closure (B 0).inner.inside) : g x = f (H.symm x) := by
    have hx : copy (H.symm x) = (x : P2) :=
      (fvF _).trans (congrArg Subtype.val (H.apply_symm_apply x))
    exact (congrArg g hx).symm.trans (aas (H.symm x))
  have aEK : MapsTo g J.space R := by
    intro x hx
    rcases himage.subset (mem_image_of_mem g hx) with (hQ | hO) | hA
    · obtain ⟨y, hy, heq⟩ := hQ
      exact heq ▸ hin (interior_subset (bCh hy))
    · obtain ⟨y, hy, heq⟩ := hO
      exact heq ▸ hin hy.1
    · exact interior_subset (hτR (cw0 hA))
  have blU (x : P2) (hx : x ∈ J.space) :
      g x ∈ frontier R ↔ x ∈ frontier J.space := by
    by_cases hxP : x ∈ (B 0).outer.inside
    · have aga : x ∈ interior J.space := ate (subset_closure hxP)
      have hxnot : x ∉ frontier J.space :=
        fun h ↦ disjoint_left.mp disjoint_interior_frontier aga h
      apply iff_of_false ?_ hxnot
      by_cases hxI : x ∈ closure (B 0).inner.inside
      · rw [hgI ⟨x, hxI⟩]
        intro h
        have aB5 := bCh (H.symm ⟨x, hxI⟩).property
        exact disjoint_left.mp disjoint_interior_frontier aB5
          ((cW _ (interior_subset aB5)).mp h)
      · have hxA : x ∈ A 0 := (B 0).carrier.symm.subset
          ⟨subset_closure hxP, fun h ↦ hxI (subset_closure h)⟩
        let p := (B 0).chart.symm ⟨x, hxA⟩
        have hcp : ((B 0).chart p : P2) = x :=
          congrArg Subtype.val ((B 0).chart.apply_symm_apply _)
        have hga : g x = a p := (congrArg g hcp).symm.trans (ad6 p)
        rw [hga]
        exact fun h ↦ disjoint_left.mp disjoint_interior_frontier
          (hτR (cw0 (mem_image_of_mem a p.property))) h
    · rw [hout ⟨hx, hxP⟩]
      exact cW x hx
  exact ⟨H, copy, a, g, hH, hcopy, fvF, iSN, hai, a3w, cw0,
    abw, aEK, blU, aas, hout, lW, ad6, af9, himage⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
theorem abbA
    {A₀ A₁ U S : Set P2} {l₀ r₀ l₁ r₁ : ℝ}
    (B₀ : azb l₀ r₀ A₀) (B₁ : azb l₁ r₁ A₁)
    (hU : IsPreconnected U) (hUS : U ⊆ S)
    (cAU : Disjoint U A₀) (bPu : Disjoint U A₁) :
    U ⊆ B₀.inner.inside ∨ U ⊆ B₁.inner.inside ∨
      U ⊆ S \ (closure B₀.outer.inside ∪ closure B₁.outer.inside) := by
  rcases fvB B₀ hU cAU with hi | ho₀
  · exact Or.inl hi
  rcases fvB B₁ hU bPu with hi | ho₁
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr (fun x hx ↦ ⟨hUS hx, fun h ↦ h.elim (ho₀ hx) (ho₁ hx)⟩))
theorem asJ.q5p
    {X : Type*} {f : P2 → X} {S A₀ A₁ : Set P2} {l₀ r₀ l₁ r₁ : ℝ}
    (M : asJ f S) (i k : M.Index)
    (B₀ : azb l₀ r₀ A₀) (B₁ : azb l₁ r₁ A₁)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hdis : Disjoint (closure B₀.outer.inside) (closure B₁.outer.inside))
    (cEL : (fun p : m9 l₀ r₀ ↦ (B₀.chart p : P2)) ''
      {p | depth l₀ p = 0} = M.pieces i)
    (cEM : (fun p : m9 l₁ r₁ ↦ (B₁.chart p : P2)) ''
      {p | depth l₁ p = 0} = M.pieces k)
    (ba4 : ∀ x ∈ A₀, x ∈ aac f S → x ∈ M.pieces i)
    (a5v : ∀ x ∈ A₁, x ∈ aac f S → x ∈ M.pieces k) :
    let K := (closure B₀.inner.inside ∪ closure B₁.inner.inside) ∪
      (S \ (B₀.outer.inside ∪ B₁.outer.inside))
    (∀ a, a ≠ i → a ≠ k → M.pieces a ⊆ K) ∧
      (∀ a, M.pieces a ⊆ K ∨ Disjoint (M.pieces a) K) ∧
      Disjoint (M.pieces i ∪ M.pieces k) K ∧
      ¬ M.pieces i ⊆ K ∧ ¬ M.pieces k ⊆ K := by
  dsimp only
  let K := (closure B₀.inner.inside ∪ closure B₁.inner.inside) ∪
    (S \ (B₀.outer.inside ∪ B₁.outer.inside))
  have hs₀ : M.pieces i ⊆ B₀.outer.inside \ closure B₀.inner.inside := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := cEL.symm.subset hx
    exact gUJ B₀ hr₀ p hp
  have hs₁ : M.pieces k ⊆ B₁.outer.inside \ closure B₁.inner.inside := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := cEM.symm.subset hx
    exact gUJ B₁ hr₁ p hp
  have hi : Disjoint (M.pieces i) K := by
    apply disjoint_left.mpr
    rintro x hx ((hi | hi) | ho)
    · exact (hs₀ hx).2 hi
    · exact disjoint_left.mp hdis (subset_closure (hs₀ hx).1)
        (subset_closure (B₁.nested hi))
    · exact ho.2 (Or.inl (hs₀ hx).1)
  have hk : Disjoint (M.pieces k) K := by
    apply disjoint_left.mpr
    rintro x hx ((hi | hi) | ho)
    · exact disjoint_left.mp hdis (subset_closure (B₀.nested hi))
        (subset_closure (hs₁ hx).1)
    · exact (hs₁ hx).2 hi
    · exact ho.2 (Or.inr (hs₁ hx).1)
  have cUt : ∀ a, a ≠ i → a ≠ k → M.pieces a ⊆ K := by
    intro a hai hak
    rcases abbA B₀ B₁
      (M.cwY a).isPreconnected (M.e2O a)
      (M.gUK i a hai ba4)
      (M.gUK k a hak a5v) with hi₀ | hi₁ | ho
    · exact fun x hx ↦ Or.inl (Or.inl (subset_closure (hi₀ hx)))
    · exact fun x hx ↦ Or.inl (Or.inr (subset_closure (hi₁ hx)))
    · intro x hx
      exact Or.inr ⟨(ho hx).1, fun h ↦ (ho hx).2
        (h.elim (fun h ↦ Or.inl (subset_closure h)) (fun h ↦ Or.inr (subset_closure h)))⟩
  refine ⟨cUt, ?_, hi.union_left hk, ?_, ?_⟩
  · intro a
    by_cases hai : a = i
    · subst a
      exact Or.inr hi
    by_cases hak : a = k
    · subst a
      exact Or.inr hk
    exact Or.inl (cUt a hai hak)
  · intro hh
    obtain ⟨x, hx⟩ := (M.cwY i).nonempty
    exact disjoint_left.mp hi hx (hh hx)
  · intro hh
    obtain ⟨x, hx⟩ := (M.cwY k).nonempty
    exact disjoint_left.mp hk hx (hh hx)
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
theorem kjd
    {A G : Set P2} {l r : ℝ} (B : azb l r A) (hr : 0 < r)
    (htrace : ∀ p : m9 l r, (B.chart p : P2) ∈ G → depth l p = 0) :
    Disjoint G (B.outer.boundary ℝ ∪ B.inner.boundary ℝ) := by
  apply disjoint_left.mpr
  intro x hx hb
  have hxA : x ∈ A := hb.elim (fun h ↦ (b3v B).1 h)
    (fun h ↦ (b3v B).2 h)
  let p := B.chart.symm ⟨x, hxA⟩
  have hp : (B.chart p : P2) = x := congrArg Subtype.val (B.chart.apply_symm_apply _)
  have hz := htrace p (hp.symm ▸ hx)
  rcases hb with ho | hi
  · have hh := (B.dug p).mp (hp.symm ▸ ho)
    linarith
  · have hh := (B.beE p).mp (hp.symm ▸ hi)
    linarith
theorem abby
    {A₀ A₁ G : Set P2} {l₀ r₀ l₁ r₁ L d : ℝ}
    (B₀ : azb l₀ r₀ A₀) (B₁ : azb l₁ r₁ A₁)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (ba4 : ∀ p : m9 l₀ r₀, (B₀.chart p : P2) ∈ G → depth l₀ p = 0)
    (a5v : ∀ p : m9 l₁ r₁, (B₁.chart p : P2) ∈ G → depth l₁ p = 0) :
    let O := aeD L (-d) \ B₀.outer.inside
    let I := closure B₁.inner.inside \ interior (aeD L d)
    let B := closure B₀.outer.inside \ B₁.inner.inside
    IsClosed B ∧ m9 L d ⊆ (O ∪ I) ∪ B ∧
      Disjoint ((O ∪ I) ∩ G) B := by
  dsimp only
  have dI1 := kjd B₀ hr₀ ba4
  have dI2 := kjd B₁ hr₁ a5v
  have ho : B₀.outer.boundary ℝ = closure B₀.outer.inside \ B₀.outer.inside := by
    rw [← B₀.outer.aDc B₀.aN9 B₀.aOa, frontier,
      (B₀.outer.aP6 B₀.aN9 B₀.aOa).interior_eq]
  have hi : B₁.inner.boundary ℝ = closure B₁.inner.inside \ B₁.inner.inside := by
    rw [← B₁.inner.aDc B₁.aGu B₁.aGv, frontier,
      (B₁.inner.aP6 B₁.aGu B₁.aGv).interior_eq]
  refine ⟨isClosed_closure.sdiff
    (B₁.inner.aP6 B₁.aGu B₁.aGv), ?_, ?_⟩
  · intro x hx
    have hd := arO.mp hx
    by_cases hxo : x ∈ B₀.outer.inside
    · by_cases hxi : x ∈ B₁.inner.inside
      · refine Or.inl (Or.inr ⟨subset_closure hxi, ?_⟩)
        intro hh
        exact (not_lt_of_ge hd.2) ((bgn L d x).mp hh)
      · exact Or.inr ⟨subset_closure hxo, hxi⟩
    · exact Or.inl (Or.inl ⟨(a0d L (-d) x).mpr hd.1, hxo⟩)
  · apply disjoint_left.mpr
    rintro x ⟨(hx | hx), hg⟩ hb
    · exact disjoint_left.mp dI1 hg (Or.inl (ho.symm.subset ⟨hb.1, hx.2⟩))
    · exact disjoint_left.mp dI2 hg (Or.inr (hi.symm.subset ⟨hx.1, hb.2⟩))
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem anD.iTl
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X] {S : Set E}
    {e : ι → Qa X V3} {f : E → X} {R : Set X}
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) [Fintype D.complex.faces]
    (lP : D.core ⊆ interior R)
    (s : Finset (D.sample → ℝ × V3)) (hs : s ∈ D.axis.faces) (hcard : s.card = 2)
    (p v : D.sample → ℝ × V3) (hps : p ∈ s) (hvs : v ∈ s)
    {x y x' y' : E} (C : arZ e f S R x y) (C' : arZ e f S R x' y')
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ p).space C.chart.source)
    (hC' : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ v).space C'.chart.source)
    (n8 : (D.complex.jZ v).n9 (fun z ↦ C'.chart (D.inverse z)))
    (mJ : ∀ z ∈ (D.complex.jZ v).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C'.chart (D.inverse z) 0 = 0 ∧ C'.chart (D.inverse z) 1 = 0)
    (aer : ∀ j : Fin 2,
      ((D.complex.jZ v).ayT
        {z | (D.inverse z : X) ∈ R ∧ C'.chart (D.inverse z) j.castSucc = 0}).space =
      (D.complex.jZ v).space ∩
        {z | (D.inverse z : X) ∈ R ∧ C'.chart (D.inverse z) j.castSucc = 0})
    (J : ax3 (D.sample → ℝ × V3))
    (hJ : J.disk = (D.complex.m6 s).space)
    (jU : J.coordinate = fun j z => C.chart (D.inverse z) j.castSucc)
    (aEF : ∀ j b, ∃ t : Finset (D.sample → ℝ × V3),
      t ∈ D.complex.faces ∧ s ⊆ t ∧ t.card = 3 ∧ J.endpoint j b = t.centroid ℝ id) :
    ∃ (swap : Bool) (eta : Fin 2 → Bool),
      (∀ j z, z ∈ J.disk → (J.coordinate j z = 0 ↔
        C'.chart (D.inverse z) (aGw swap j).castSucc = 0)) ∧
      (∀ j : Fin 2, if eta j then
        C'.chart (D.inverse (J.endpoint j.rev false)) (aGw swap j).castSucc < 0 ∧
          0 < C'.chart (D.inverse (J.endpoint j.rev true)) (aGw swap j).castSucc
        else
          0 < C'.chart (D.inverse (J.endpoint j.rev false)) (aGw swap j).castSucc ∧
          C'.chart (D.inverse (J.endpoint j.rev true)) (aGw swap j).castSucc < 0) ∧
      ∀ j b z, z ∈ J.disk →
        (ax3.side b (J.coordinate j z) ↔
          ax3.side (if eta j then b else !b)
            (C'.chart (D.inverse z) (aGw swap j).castSucc)) := by
  classical
  let L := D.complex.m6 s
  have hLK : L.space ⊆ D.complex.space := (D.e26 hs hps).trans
    (SimplicialComplex.zV
      (show D.complex.jZ p ≤ D.complex from fun _ ht => ht.1))
  have hLC : MapsTo (fun z ↦ (D.inverse z : X)) L.space C.chart.source :=
    fun _ hz => hC (D.e26 hs hps hz)
  have dhf : MapsTo (fun z ↦ (D.inverse z : X)) L.space C'.chart.source :=
    fun _ hz => hC' (D.e26 hs hvs hz)
  obtain ⟨swap, hswap⟩ := D.mU7 lP L
    (D.complex.cwl s) hLK C C' hLC dhf J hJ jU
  have hzero (j : Fin 2) (z : D.sample → ℝ × V3) (hz : z ∈ J.disk) :
      J.coordinate j z = 0 ↔ C'.chart (D.inverse z) (aGw swap j).castSucc = 0 := by
    rw [jU]
    have hzL := hJ.subset hz
    fin_cases j
    · cases swap <;> simpa [aGw] using hswap false z hzL
    · cases swap <;> simpa [aGw] using hswap true z hzL
  obtain ⟨eta, jh⟩ := D.mU8 lP s hs hcard v hvs
    C' hC' n8 mJ aer J hJ aEF swap hzero
  have hcont (j : Fin 2) : ContinuousOn
      (fun z => C'.chart (D.inverse z) (aGw swap j).castSucc) J.disk :=
    (continuous_apply _).comp_continuousOn
      (C'.chart.continuousOn.comp (D.bbs.continuousOn.mono (hJ.subset.trans hLK))
        (fun _ hz => dhf (hJ.subset hz)))
  exact ⟨swap, eta, hzero, jh, J.q6k
    (fun j z => C'.chart (D.inverse z) (aGw swap j).castSucc)
    hcont hzero eta jh⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
theorem abdd {n : ℕ}
    (P : Polygon P2 (n + 3)) (hP : P.vH)
    (amM : Function.Injective P) {r a b : ℝ} (hr : 0 < r) (hab : a < b)
    (phi : Fin 2 → P2 → P2)
    (hPL : ∀ j, fF (phi j) (Icc (-r) r ×ˢ Icc a b))
    (hinj : ∀ j, InjOn (phi j) (Ioo (-r) r ×ˢ Ioo a b))
    (mJ : ∀ j x, x ∈ Icc (-r) r ×ˢ Icc a b →
      (phi j x ∈ P.boundary ℝ ↔ x.1 = 0))
    (closing : anl)
    (lZ : ∀ (j : Fin 2) u, u ∈ Icc (-r) r →
      phi j (u, a) = phi (closing.index j)
        ((if closing.sign j.rev then u else -u), b)) :
    closing = anl.refl ∨
      (closing.swap = true ∧ closing.sign 0 = closing.sign 1) := by
  cases hs : closing.swap with
  | false =>
    have hsign (j : Fin 2) : closing.sign j.rev = true :=
      P.mVh hP amM hr hab (hPL j) (hinj j) (mJ j)
        (closing.sign j.rev)
        (by simpa [anl.index, aGw, hs] using
          lZ j r ⟨by linarith, le_rfl⟩)
    refine Or.inl (anl.ext hs ?_)
    funext j
    simpa [anl.refl] using hsign j.rev
  | true =>
    refine Or.inr ⟨rfl, P.q6r hP amM hr hab
      phi hPL (hinj 0) mJ closing.sign ?_⟩
    intro j u hu
    simpa [anl.index, aGw, hs] using lZ j u hu
theorem abde
    (n : Fin 2 → ℕ) (P : ∀ j, Polygon P2 (n j + 3))
    (hP : ∀ j, (P j).vH) (amM : ∀ j, Function.Injective (P j))
    {r a b : ℝ} (hr : 0 < r) (hab : a < b)
    (phi : Fin 2 → P2 → P2)
    (hPL : ∀ j, fF (phi j) (Icc (-r) r ×ˢ Icc a b))
    (hinj : ∀ j, InjOn (phi j) (Ioo (-r) r ×ˢ Ioo a b))
    (mJ : ∀ j x, x ∈ Icc (-r) r ×ˢ Icc a b →
      (phi j x ∈ (P j).boundary ℝ ↔ x.1 = 0))
    (closing : anl) (hswap : closing.swap = false)
    (lZ : ∀ (j : Fin 2) u, u ∈ Icc (-r) r →
      phi j (u, a) = phi (closing.index j)
        ((if closing.sign j.rev then u else -u), b)) :
    closing = anl.refl := by
  have hsign (j : Fin 2) : closing.sign j.rev = true :=
    (P j).mVh (hP j) (amM j) hr hab (hPL j) (hinj j) (mJ j)
      (closing.sign j.rev)
      (by simpa [anl.index, aGw, hswap] using
        lZ j r ⟨by linarith, le_rfl⟩)
  refine anl.ext hswap ?_
  funext j
  simpa [anl.refl] using hsign j.rev
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
alias kjL := _root_.PoincareMT.aY.dO.kjL
alias mVg := _root_.PoincareMT.aY.dO.mVg
alias kjM := _root_.PoincareMT.aY.dO.kjM
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {L : Submodule ℤ V2} {α : Type*}
  {e : α → Qa (lY (Fin 1) (Fin 2) L) V3}
  {h : Qa (V1 × V2) V3}
  {retained : aQR (Fin 1) (Fin 2) L e h}
  {d : cEK L retained}
open Classical in
set_option maxHeartbeats 1200000 in
theorem bnC.aba3
    (P : bnC L retained d) :
    letI : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
    ∃ C₀ : P.model.boundary.lJ.pZ.ConnectedComponent,
      let A := P.model.boundary.abX C₀
      letI : Fintype A.faces :=
        (P.model.finite.subset ((P.model.boundary.aqj C₀).trans
          P.model.boundary_le)).fintype
      let N := A.ai9 P.mark
      let C := A.aaB.auK N
      A.aiu = 0 ∧ (∀ b, P.aia b ≤ A) ∧
      C.faces.Finite ∧
      (∀ s ∈ C.faces, ∃ t ∈ C.faces, t.card = 3 ∧ s ⊆ t) ∧
      (∀ v ∈ C.vertices, IsConnected (C.link v).space) ∧
      (∀ s ∈ C.faces, s.card = 2 →
        {t | t ∈ C.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = if s ∈ N.faces then 1 else 2) ∧
      IsPreconnected (C.space ∪ ⋃ b,
        (P.model.boundary.ai9 (P.aia b)).space) ∧
      ∃ c : ∀ b : Bool, m9 1 (1 / 8) ≃ₜ
          (P.model.boundary.ai9 (P.aia b)).space,
        (∀ b, (c b).f8) ∧
        (∀ b x, (c b x : P.model.sample → ℝ × V3) ∈ (P.aia b).space ↔ depth 1 x = 0) ∧
        ∀ b x, (c b x : P.model.sample → ℝ × V3) ∈ C.space ↔
          depth 1 x = -(1 / 8 : ℝ) ∨ depth 1 x = 1 / 8 := by
  classical
  let : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
  obtain ⟨C₀, lW, hzero⟩ := P.aba0
  let A := P.model.boundary.abX C₀
  let : Fintype A.faces :=
    (P.model.finite.subset ((P.model.boundary.aqj C₀).trans
      P.model.boundary_le)).fintype
  let N := A.ai9 P.mark
  let C := A.aaB.auK N
  have hmark : P.mark ≤ A := by
    intro s hs
    change s ∈ P.mark.faces at hs
    rw [P.cV3] at hs
    exact hs.elim (fun hs ↦ lW false hs) (fun hs ↦ lW true hs)
  have hN : N = P.model.boundary.ai9 P.mark :=
    P.model.boundary.fvA C₀ P.mark hmark
  have hNb (b : Bool) : A.ai9 (P.aia b) =
      P.model.boundary.ai9 (P.aia b) :=
    P.model.boundary.fvA C₀ (P.aia b) (lW b)
  obtain ⟨hpure, k9, abz⟩ := P.iSC
  have mTG : ∀ s ∈ A.faces, ∃ t ∈ A.faces, t.card = 3 ∧ s ⊆ t := by
    intro s hs
    obtain ⟨t, ht, hst, hc⟩ := hpure s hs.1
    exact ⟨t, P.model.boundary.cc8 C₀ hs ht hst, hc, hst⟩
  have mTH : ∀ s ∈ A.faces, s.card = 2 →
      {t | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2 := by
    intro s hs hsc
    rw [P.model.boundary.cEA C₀ hs 3]
    simpa only [SimplicialComplex.a7d, hsc] using
      k9 s hs.1 hsc
  have mTI : ∀ v ∈ A.vertices, IsConnected (A.link v).space := by
    intro v hv
    rw [← A.aYo,
      P.model.boundary.cVQ C₀ hv]
    exact abz v hv.1
  obtain ⟨hfinite, mTJ, mTK, mTL⟩ :=
    A.q46 P.mark hmark mTG mTH mTI
  have hcover : C.space ∪ (⋃ b,
      (P.model.boundary.ai9 (P.aia b)).space) = A.space := by
    have hc := A.aaB.mLb N
      (A.bJ4 P.mark)
    rw [A.azA.aaN] at hc
    rw [hN, (P.model.boundary.ai9 P.mark).ki8
      _ _ P.iSD] at hc
    have hu : (⋃ b, (P.model.boundary.ai9 (P.aia b)).space) =
        (P.model.boundary.ai9 (P.aia false)).space ∪
          (P.model.boundary.ai9 (P.aia true)).space := by
      ext x
      simp only [mem_iUnion, Bool.exists_bool, mem_union]
    rw [hu, union_comm]
    simpa only [C, hN] using hc
  obtain ⟨c, hc, _, lP, j8⟩ := P.abaW
  refine ⟨C₀, hzero, lW, hfinite, mTJ, mTK, mTL, ?_, c, hc, lP, ?_⟩
  · rw [hcover]
    exact (P.model.boundary.bD4 C₀).isConnected.isPreconnected
  · intro b x
    have hxA : (c b x : P.model.sample → ℝ × V3) ∈ A.space := by
      have hxN : (c b x : P.model.sample → ℝ × V3) ∈
          (A.ai9 (P.aia b)).space := by
        rw [hNb b]
        exact (c b x).property
      have hx := SimplicialComplex.zV (A.bJ4 (P.aia b)) hxN
      exact A.azA.aaN ▸ hx
    change (c b x : P.model.sample → ℝ × V3) ∈ C.space ↔ _
    rw [P.model.boundary.q47 C₀ N, hN, mem_inter_iff]
    exact (and_iff_left hxA).trans (j8 b x)
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
open PoincareMT.aY.dO.aef
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
  {old : anM e f R} {i : old.Index}
  {D : aT0 old i} {L d : ℝ}
theorem bY4.q9W
    (G : bY4 D L d) (hd : 0 < d) (oT : 4 * d < L)
    {b : ℝ} (hb : 0 < b) (hbd : b < d)
    (hf : e5 e f D2)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hin : MapsTo f D2 R) (cW : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (j : Fin 2)
    (ake : closure (G.collar j.rev).outer.inside ⊆ (G.collar j).inner.inside) :
    ∃ g : V2 → X, e5 e g D2 ∧ MapsTo g D2 R ∧ EqOn g f Q2 ∧
      (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
      aQS g D2 Q2 ≤ aQS f D2 Q2 ∧
      aTY g D2 Q2 < aTY f D2 Q2 ∧
      Nonempty (anM e g R) := by
  let P := (G.collar j).outer
  let I := (G.collar j).inner
  let Q := (G.collar j.rev).inner
  have hQI : closure Q.inside ⊆ I.inside :=
    (G.collar j.rev).nested.trans (subset_closure.trans ake)
  obtain ⟨H, J, a, g, hH, hJ, hJH, bQh, b3x, a3w, abw, bMm,
    guY, abY, lW, ad6, mX8, mD, aHl,
    kZ, hball, b1k, gmb⟩ :=
    G.abkf hd oT hb hbd hf lV j ake
  have aas (x : closure Q.inside) : g (H x) = f x := by
    rw [← hJH x]
    exact guY x x.property
  obtain ⟨copy, facts, abky, fvE, abkz⟩ :=
    _root_.dO.abh2 P I Q
      (G.collar j).aN9 (G.collar j).aOa
      (G.collar j).aGu (G.collar j).aGv
      (G.collar j.rev).aGu (G.collar j.rev).aGv
      (G.eDI j).1 (G.eDI j.rev).2
      (G.collar j).nested hQI H hH (G.collar j).fwm f g a
      b3x.injective aas abY ad6 mD
  obtain ⟨oL, _, a3i, _, kO⟩ := G.abkA hd j ake
  obtain ⟨mX6⟩ := _root_.dO.abki P I Q
    (G.collar j).aN9 (G.collar j).aOa
    (G.collar j).aGu (G.collar j).aGv
    (G.collar j.rev).aGu (G.collar j.rev).aGv
    (G.eDI j).1 (G.collar j).nested hQI H hH copy facts
    abky fvE (fun x hx hg => disjoint_left.mp kO ⟨hx, hg⟩)
  obtain ⟨cde, gaB, iVh⟩ :=
    facts.mX7 old hf.continuousOn abw.continuousOn abkz mX6
      oL (if j = 0 then i else old.mate i) (G.q9T j) a3i
  have bh7 : closure P.inside ⊆ ball 0 1 := by
    obtain ⟨_, _, _, h⟩ := _root_.dO.cET P
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
      (G.collar j).aN9 (G.collar j).aOa
      (convex_ball _ _) (G.eDI j).1
    exact h
  have cpM : closure Q.inside ⊆ D2 :=
    (hQI.trans (subset_closure.trans (G.collar j).nested)).trans
      (subset_closure.trans (bh7.trans ball_subset_closedBall))
  have hgR : MapsTo g D2 R := by
    intro x hx
    rcases mX8.subset (mem_image_of_mem g hx) with (hQ | hO) | hA
    · obtain ⟨y, hy, heq⟩ := hQ
      exact heq ▸ hin (cpM hy)
    · obtain ⟨y, hy, heq⟩ := hO
      exact heq ▸ hin hy.1
    · obtain ⟨z, hz, heq⟩ := b1k hA
      exact heq ▸ interior_subset (G.iG_interior hz)
  have ajU : Disjoint (G.iG '' _root_.dO.aeU L d) (frontier R) := by
    apply disjoint_left.mpr
    rintro x ⟨z, hz, rfl⟩ hx
    exact disjoint_left.mp disjoint_interior_frontier (G.iG_interior hz) hx
  exact ⟨g, abw, hgR, lW, (kZ (frontier R) cW ajU).1,
    gaB, iVh, cde⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
  {old : anM e f R} {i : old.Index}
theorem anD.mVe
    (D : anD old i) (hself : old.mate i = i)
    {w : V2} (hw : w ∈ D2) (lP : f w ∈ D.core) :
    D.graph (f w) ∈ D.axis.space ↔ w ∈ old.pieces i := by
  have aar : D.graph (f w) ∈ D.axis.space ↔ f w ∈ f '' old.pieces i := by
    rw [D.cw2]
    constructor
    · rintro ⟨v, hv, r7⟩
      exact ⟨v, hv, (D.bgq (f w) lP (f v) r7.symm).symm⟩
    · rintro ⟨v, hv, hfv⟩
      exact ⟨v, hv, congrArg D.graph hfv⟩
  rw [aar, old.cES i w hw, hself, union_self]
theorem anD.iTv
    (D : anD old i) (hself : old.mate i = i)
    {a b : ℝ} (sigma : P2 × ℝ → (D.sample → ℝ × V3))
    (mJ : ∀ z ∈ oN ×ˢ Icc a b,
      sigma z ∈ D.axis.space ↔ z.1 = (0, 0))
    (phi : Fin 2 → P2 → V2)
    (jw : ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      phi j z ∈ D2 ∧ f (phi j z) = (D.inverse (sigma (avw j z)) : X) ∧
        D.graph (f (phi j z)) = sigma (avw j z)) :
    ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      (phi j z ∈ old.pieces i ↔ z.1 = 0) := by
  intro j z hz
  have h := jw j z hz
  have lP : f (phi j z) ∈ D.core := h.2.1.symm ▸ (D.inverse _).property
  rw [← D.mVe hself h.1 lP, h.2.2,
    mJ _ (aXB j hz)]
  fin_cases j <;> simp [aVY]
theorem anD.mVf
    (D : anD old i) (hself : old.mate i = i)
    {a b : ℝ} (sigma : P2 × ℝ → (D.sample → ℝ × V3))
    (mJ : ∀ z ∈ oN ×ˢ Icc a b,
      sigma z ∈ D.axis.space ↔ z.1 = (0, 0))
    (cpJ : (fun s => sigma ((0, 0), s)) '' Icc a b = D.axis.space)
    (phi : Fin 2 → P2 → V2)
    (jw : ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      phi j z ∈ D2 ∧ f (phi j z) = (D.inverse (sigma (avw j z)) : X) ∧
        D.graph (f (phi j z)) = sigma (avw j z))
    (oL : D2 ∩ f ⁻¹' ((fun z => (D.inverse (sigma z) : X)) ''
        (oN ×ˢ Icc a b)) =
      ⋃ j, phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b)) :
    (⋃ j, (fun s => phi j (0, s)) '' Icc a b) = old.pieces i := by
  have aeG := D.iTv hself sigma mJ phi jw
  have hzero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  ext w
  constructor
  · intro hw
    obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.mp hw
    exact (aeG j (0, s) ⟨hzero, hs⟩).mpr rfl
  · intro hw
    have hwD : w ∈ D2 := (old.aDw i hw).1
    have r7 : D.graph (f w) ∈ D.axis.space :=
      D.cw2.symm.subset ⟨w, hw, rfl⟩
    obtain ⟨s, hs, hsig⟩ := cpJ.symm.subset r7
    change sigma ((0, 0), s) = D.graph (f w) at hsig
    have hsK : sigma ((0, 0), s) ∈ D.complex.space :=
      SimplicialComplex.zV D.aKw (hsig.symm ▸ r7)
    have hvalue : (D.inverse (sigma ((0, 0), s)) : X) = f w :=
      D.bgq _ (D.inverse _).property _ ((D.aTX _ hsK).trans hsig)
    have iTt : w ∈ D2 ∩ f ⁻¹' ((fun z => (D.inverse (sigma z) : X)) ''
        (oN ×ˢ Icc a b)) := by
      refine ⟨hwD, ((0, 0), s), ⟨?_, hs⟩, hvalue⟩
      rw [bQK]
      norm_num
    obtain ⟨j, z, hz, hzw⟩ := mem_iUnion.mp (oL.subset iTt)
    have hz0 : z.1 = 0 := (aeG j z hz).mp (hzw.symm ▸ hw)
    refine mem_iUnion.mpr ⟨j, z.2, hz.2, ?_⟩
    have zF : (0, z.2) = z := Prod.ext hz0.symm rfl
    exact (congrArg (phi j) zF).trans hzw
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem anD.mU4
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : anM e f R} {i : old.Index}
    (D : anD old i) (lP : D.core ⊆ interior R) :
    letI : Fintype D.complex.faces := D.aJU.fintype
    ∃ (x y : D.axis.vertices → V2) (C : ∀ v, aU6 e f R (x v) (y v)),
      (∀ v : D.axis.vertices, MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ v).space
        (C v).chart.source) ∧
      (∀ v : D.axis.vertices,
        (D.complex.jZ v).n9 (fun z ↦ (C v).chart (D.inverse z))) ∧
      (∀ (v : D.axis.vertices) z, z ∈ (D.complex.jZ v).space →
        (z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
          (C v).chart (D.inverse z) 0 = 0 ∧ (C v).chart (D.inverse z) 1 = 0)) ∧
      (∀ (v : D.axis.vertices) (j : Fin 2),
        ((D.complex.jZ v).ayT
          {z | (D.inverse z : X) ∈ R ∧ (C v).chart (D.inverse z) j.castSucc = 0}).space =
        (D.complex.jZ v).space ∩
          {z | (D.inverse z : X) ∈ R ∧ (C v).chart (D.inverse z) j.castSucc = 0}) ∧
      ∀ s ∈ D.axis.faces, s.card = 2 →
        ∃ (J : ax3 (D.sample → ℝ × V3)),
          J.disk = (D.complex.m6 s).space ∧
          J.rim = ((D.complex.m6 s).link (s.centroid ℝ id)).space ∧
          J.center = s.centroid ℝ id ∧
          (∀ j b, ∃ t : Finset (D.sample → ℝ × V3),
            t ∈ D.complex.faces ∧ s ⊆ t ∧ t.card = 3 ∧ J.endpoint j b = t.centroid ℝ id) ∧
          ∀ v : D.axis.vertices, (v : D.sample → ℝ × V3) ∈ s →
            ∃ (swap : Bool) (eta : Fin 2 → Bool),
              (∀ j z, z ∈ J.disk → (J.coordinate j z = 0 ↔
                (C v).chart (D.inverse z) (aGw swap j).castSucc = 0)) ∧
              ∀ j b z, z ∈ J.disk →
                (ax3.side b (J.coordinate j z) ↔
                  ax3.side (if eta j then b else !b)
                    ((C v).chart (D.inverse z) (aGw swap j).castSucc)) := by
  classical
  let : Fintype D.complex.faces := D.aJU.fintype
  choose x y C hC n8 mJ aer using
    fun v : D.axis.vertices => D.f9m v v.property
  refine ⟨x, y, C, hC, n8, mJ, aer, ?_⟩
  intro s hs hcard
  obtain ⟨p, hp⟩ := D.axis.nonempty_of_mem_faces hs
  obtain ⟨x0, y0, C0, J, hC0, _, _, hJ, lW, jU, hcenter, aEF⟩ :=
    D.iTk lP s hs hcard p hp
  have e24 (j : Fin 2) (b : Bool) : ∃ t : Finset (D.sample → ℝ × V3),
      t ∈ D.complex.faces ∧ s ⊆ t ∧ t.card = 3 ∧ J.endpoint j b = t.centroid ℝ id := by
    obtain ⟨t, ht, hst, htc, he⟩ := aEF j b
    exact ⟨t, ht.1.1, hst, htc, he⟩
  refine ⟨J, hJ, lW, hcenter, e24, ?_⟩
  intro v hv
  obtain ⟨swap, eta, hzero, _, kH⟩ := D.iTl lP s hs hcard
    p v hp hv C0 (C v) hC0 (hC v) (n8 v) (mJ v) (aer v) J hJ jU e24
  exact ⟨swap, eta, hzero, kH⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem q5U
    {E : Type*} [Qc E] [Qd ℝ E]
    {n : ℕ} (t : Fin (n + 4) → ℝ) (ht : StrictMono t)
    (B : Fin (n + 3) → Set E) (J : Fin (n + 2) → Set E)
    (G : ∀ e, oN ≃ₜ J e) (hG : ∀ e, (G e).f8)
    (map : ∀ i, ↥(oN ×ˢ Icc (t i.castSucc) (t i.succ)) ≃ₜ B i)
    (hmap : ∀ i, (map i).f8)
    (left right : Fin (n + 2) → anl)
    (first last initial : anl)
    (kS : ∀ e : Fin (n + 2), B e.castSucc ∩ B e.succ = J e)
    (j4 : ∀ (e : Fin (n + 2)) (x : oN),
      (map e.castSucc ⟨(x, t e.castSucc.succ), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) =
          G e ((left e).diamond x))
    (jG : ∀ (e : Fin (n + 2)) (x : oN),
      (map e.succ ⟨(x, t e.succ.castSucc), x.property,
        le_rfl, (ht Fin.castSucc_lt_succ).le⟩ : E) =
          G e ((right e).diamond x))
    (bJ5 : Set E) (cda : oN ≃ₜ bJ5)
    (lZ : B 0 ∩ B (Fin.last (n + 2)) = bJ5)
    (fO : ∀ x : oN,
      (map 0 ⟨(x, t 0), x.property, le_rfl,
        (ht (show (0 : Fin (n + 4)) < (0 : Fin (n + 3)).succ by
          change (0 : ℕ) < 1; omega)).le⟩ : E) =
          cda (first.diamond x))
    (hlast : ∀ x : oN,
      (map (Fin.last (n + 2)) ⟨(x, t (Fin.last (n + 3))), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) =
          cda (last.diamond x))
    (acH : ∀ i j : Fin (n + 3), i.val + 1 < j.val →
      ¬ (i = 0 ∧ j = Fin.last (n + 2)) → Disjoint (B i) (B j)) :
    ∃ (frame : Fin (n + 3) → anl) (closing : anl)
      (τ : P2 × ℝ → E),
      frame 0 = initial ∧
      closing = f9i first last (frame 0) (frame (Fin.last (n + 2))) ∧
      fF τ (oN ×ˢ Icc (t 0) (t (Fin.last (n + 3)))) ∧
      (∀ i (x : ↥(oN ×ˢ Icc (t i.castSucc) (t i.succ))),
        τ x = map i (dJz
          (frame i).diamond (t i.castSucc) (t i.succ) x)) ∧
      τ '' (oN ×ˢ Icc (t 0) (t (Fin.last (n + 3)))) = ⋃ i, B i ∧
      ∀ x y : ↥(oN ×ˢ Icc (t 0) (t (Fin.last (n + 3)))),
        τ x = τ y ↔ x = y ∨
          ((x : P2 × ℝ).2 = t 0 ∧ (y : P2 × ℝ).2 = t (Fin.last (n + 3)) ∧
            closing.linear (x : P2 × ℝ).1 = (y : P2 × ℝ).1) ∨
          ((y : P2 × ℝ).2 = t 0 ∧ (x : P2 × ℝ).2 = t (Fin.last (n + 3)) ∧
            closing.linear (y : P2 × ℝ).1 = (x : P2 × ℝ).1) := by
  obtain ⟨frame, closing, h0, hframe, bzc, mXQ⟩ :=
    abjv n left right first last initial
  let maps := fun i ↦ (dJz
    (frame i).diamond (t i.castSucc) (t i.succ)).trans (map i)
  have hmaps (i) : (maps i).f8 :=
    (gUT
      (anl.iTa (hG 0) (frame i)) (ht Fin.castSucc_lt_succ)).trans
        (hmap i)
  let joint := fun e ↦ ((frame e.castSucc).diamond.trans
    (left e).diamond).trans (G e)
  have hu (e) (x : oN) :
      (maps e.castSucc ⟨(x, t e.castSucc.succ), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) = joint e x :=
    j4 e ((frame e.castSucc).diamond x)
  have hl (e) (x : oN) :
      (maps e.succ ⟨(x, t e.succ.castSucc), x.property,
        le_rfl, (ht Fin.castSucc_lt_succ).le⟩ : E) = joint e x := by
    exact (jG e ((frame e.succ).diamond x)).trans
      (congrArg (fun z : oN ↦ (G e z : E)) (hframe e x)).symm
  let gar := ((frame (Fin.last (n + 2))).diamond.trans last.diamond).trans cda
  have a1l (x : oN) :
      (maps 0 ⟨(x, t 0), x.property, le_rfl,
        (ht (show (0 : Fin (n + 4)) < (0 : Fin (n + 3)).succ by
          change (0 : ℕ) < 1; omega)).le⟩ : E) =
          gar (closing.diamond x) := by
    exact (fO ((frame 0).diamond x)).trans
      (congrArg (fun z : oN ↦ (cda z : E)) (mXQ x)).symm
  have hlast' (x : oN) :
      (maps (Fin.last (n + 2)) ⟨(x, t (Fin.last (n + 3))), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) = gar x :=
    hlast ((frame (Fin.last (n + 2))).diamond x)
  obtain ⟨τ, hτ, hval, himage, abD⟩ := q9r t ht B J joint maps
    hmaps kS hu hl bJ5 gar closing.diamond
      lZ a1l hlast' acH
  exact ⟨frame, closing, τ, h0, bzc, hτ, hval, himage, abD⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
open dO
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
noncomputable def eDG (closing : anl)
    (d : ℝ) (hd : 0 < d) : P2 ≃L[ℝ] P2 :=
  (LinearEquiv.smulOfNeZero ℝ P2 d⁻¹ (inv_ne_zero hd.ne')).toContinuousLinearEquiv.trans
    closing.gVy
theorem kkF (closing : anl)
    (d : ℝ) (hd : 0 < d) (x : P2) :
    eDG closing d hd x = closing.gVy (d⁻¹ • x) := rfl
theorem abi4 (closing : anl)
    (d : ℝ) (hd : 0 < d) (x : P2) :
    eDG closing d hd x ∈ oN ↔
      x ∈ Icc (-d) d ×ˢ Icc (-d) d := by
  rw [kkF, closing.abi5]
  change (d⁻¹ * x.1 ∈ Icc (-1 : ℝ) 1 ∧ d⁻¹ * x.2 ∈ Icc (-1 : ℝ) 1) ↔ _
  simp only [mem_prod, mem_Icc, inv_mul_eq_div, le_div_iff₀ hd, div_le_iff₀ hd,
    neg_one_mul, one_mul]
theorem abi6 (closing : anl)
    (hswap : closing.swap = true) (hsign : closing.sign 0 = closing.sign 1)
    (d : ℝ) (hd : 0 < d) (x : P2) :
    closing.linear (eDG closing d hd x) =
      eDG closing d hd (x.1, -x.2) := by
  rw [kkF, closing.abi7 hswap hsign,
    kkF]
  congr 1
  ext <;> simp [smul_eq_mul]
noncomputable def c5w (closing : anl)
    (a b L d : ℝ) (hab : a < b) (hL : 0 < L) (hd : 0 < d) : C3 ≃ᴬ[ℝ] C3 :=
  let time : ℝ ≃L[ℝ] ℝ :=
    (LinearEquiv.smulOfNeZero ℝ ℝ ((b - a) / (2 * L))
      (ne_of_gt (div_pos (sub_pos.mpr hab) (by positivity)))).toContinuousLinearEquiv
  (eDG closing d hd).toContinuousAffineEquiv.prodCongr
    (time.toContinuousAffineEquiv.trans
      (ContinuousAffineEquiv.constVAdd ℝ ℝ a))
theorem mXL (closing : anl)
    (a b L d : ℝ) (hab : a < b) (hL : 0 < L) (hd : 0 < d) (z : C3) :
    c5w closing a b L d hab hL hd z =
      (eDG closing d hd z.1, a + (b - a) / (2 * L) * z.2) := rfl
private theorem q9j {a b L : ℝ} (hL : 0 < L) :
    a + (b - a) / (2 * L) * (2 * L) = b := by
  rw [div_mul_cancel₀ _ (by positivity : 2 * L ≠ 0)]
  ring
theorem abi8 (closing : anl)
    (a b L d : ℝ) (hab : a < b) (hL : 0 < L) (hd : 0 < d) (z : C3) :
    (c5w closing a b L d hab hL hd z).2 ∈ Icc a b ↔
      z.2 ∈ Icc 0 (2 * L) := by
  rw [mXL]
  have hk : 0 < (b - a) / (2 * L) := div_pos (sub_pos.mpr hab) (by positivity)
  have j6 := q9j (a := a) (b := b) hL
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> nlinarith
theorem iU2 (closing : anl)
    (a b L d : ℝ) (hab : a < b) (hL : 0 < L) (hd : 0 < d) (z : C3) :
    c5w closing a b L d hab hL hd z ∈ oN ×ˢ Icc a b ↔
      z ∈ aSs L d := by
  change (_ ∈ oN ∧ _ ∈ Icc a b) ↔ _
  rw [abi8]
  change (eDG closing d hd z.1 ∈ oN ∧ _) ↔ _
  rw [abi4]
  rfl
theorem abi9 (closing : anl)
    (a b L d : ℝ) (hab : a < b) (hL : 0 < L) (hd : 0 < d) :
    c5w closing a b L d hab hL hd '' aSs L d =
      oN ×ˢ Icc a b := by
  let e := c5w closing a b L d hab hL hd
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (iU2 closing a b L d hab hL hd x).mpr hx
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    apply (iU2 closing a b L d hab hL hd (e.symm y)).mp
    change e (e.symm y) ∈ oN ×ˢ Icc a b
    simpa only [e.apply_symm_apply] using hy
theorem q9k (closing : anl)
    (a b L d : ℝ) (hab : a < b) (hL : 0 < L) (hd : 0 < d) (z : C3) :
    ((c5w closing a b L d hab hL hd z).2 = a ↔ z.2 = 0) ∧
      ((c5w closing a b L d hab hL hd z).2 = b ↔ z.2 = 2 * L) := by
  rw [mXL]
  have hk : 0 < (b - a) / (2 * L) := div_pos (sub_pos.mpr hab) (by positivity)
  have j6 := q9j (a := a) (b := b) hL
  constructor <;> constructor <;> intro h <;> nlinarith
theorem q9l (closing : anl)
    (hswap : closing.swap = true) (hsign : closing.sign 0 = closing.sign 1)
    (d : ℝ) (hd : 0 < d) (x y : P2) :
    closing.linear (eDG closing d hd x) =
        eDG closing d hd y ↔ x = (y.1, -y.2) := by
  rw [abi6 closing hswap hsign,
    (eDG closing d hd).injective.eq_iff]
  simp only [Prod.ext_iff, neg_eq_iff_eq_neg]
noncomputable def dJg {E : Type*} (closing : anl)
    (a b L d : ℝ) (hab : a < b) (hL : 0 < L) (hd : 0 < d) (sigma : C3 → E) : C3 → E :=
  sigma ∘ c5w closing a b L d hab hL hd
set_option maxHeartbeats 800000 in
theorem q6f {E : Type*} (closing : anl)
    (hswap : closing.swap = true) (hsign : closing.sign 0 = closing.sign 1)
    (a b L d : ℝ) (hab : a < b) (hL : 0 < L) (hd : 0 < d) (sigma : C3 → E)
    (abD : ∀ z ∈ oN ×ˢ Icc a b,
      ∀ w ∈ oN ×ˢ Icc a b,
        sigma z = sigma w ↔ z = w ∨
          (z.2 = a ∧ w.2 = b ∧ closing.linear z.1 = w.1) ∨
          (w.2 = a ∧ z.2 = b ∧ closing.linear w.1 = z.1))
    (z : C3) (hz : z ∈ aSs L d)
    (w : C3) (hw : w ∈ aSs L d) :
    dJg closing a b L d hab hL hd sigma z =
        dJg closing a b L d hab hL hd sigma w ↔
      z = w ∨ (z.1 = (w.1.1, -w.1.2) ∧
        ((z.2 = 0 ∧ w.2 = 2 * L) ∨ (z.2 = 2 * L ∧ w.2 = 0))) := by
  let e := c5w closing a b L d hab hL hd
  change sigma (e z) = sigma (e w) ↔ _
  rw [abD _ ((iU2 closing a b L d hab hL hd z).mpr hz)
    _ ((iU2 closing a b L d hab hL hd w).mpr hw),
    e.injective.eq_iff]
  have iOr := q9k closing a b L d hab hL hd z
  have cMH := q9k closing a b L d hab hL hd w
  have hzw := q9l closing hswap hsign d hd z.1 w.1
  have hwz := q9l closing hswap hsign d hd w.1 z.1
  change (closing.linear (e z).1 = (e w).1 ↔ _) at hzw
  change (closing.linear (e w).1 = (e z).1 ↔ _) at hwz
  rw [iOr.1, iOr.2, cMH.1, cMH.2, hzw, hwz]
  have hrev : w.1 = (z.1.1, -z.1.2) ↔ z.1 = (w.1.1, -w.1.2) := by
    simp only [Prod.ext_iff]
    constructor <;> rintro ⟨h₀, h₁⟩ <;> constructor
    · exact h₀.symm
    · linarith
    · exact h₀.symm
    · linarith
  rw [hrev]
  tauto
theorem q6g {E : Type*} (closing : anl)
    (a b L d : ℝ) (hab : a < b) (hL : 0 < L) (hd : 0 < d) (sigma : C3 → E) :
    dJg closing a b L d hab hL hd sigma '' aSs L d =
      sigma '' (oN ×ˢ Icc a b) := by
  rw [dJg, Function.comp_def,
    ← image_image sigma (c5w closing a b L d hab hL hd),
    abi9]
theorem q6e
    {F X ι : Type*} [Qc F] [Qd ℝ F]
    [FiniteDimensional ℝ F] [Qb X]
    (atlas : ι → Qa X F) (closing : anl)
    (a b L d : ℝ) (hab : a < b) (hL : 0 < L) (hd : 0 < d) (sigma : C3 → X)
    (hPL : e5 atlas sigma (oN ×ˢ Icc a b)) :
    e5 atlas (dJg closing a b L d hab hL hd sigma)
      (aSs L d) := by
  have hI := aa2 (show -d < d by linarith)
  have agg := (hI.prod hI).prod (aa2 (show 0 < 2 * L by linarith))
  obtain ⟨_, _, _, _, _, c, hc, _⟩ := agg
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := hc
  change K.space = aSs L d at hKs
  let e := c5w closing a b L d hab hL hd
  have he : fF e K.space :=
    (K.wY e.toContinuousAffineMap).afb hK
  have hm : MapsTo e K.space (oN ×ˢ Icc a b) := by
    intro z hz
    exact (iU2 closing a b L d hab hL hd z).mpr (hKs.subset hz)
  have hh := hPL.afH K hK he hm
  rw [hKs] at hh
  exact hh
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
theorem kjH
    {E F : Type*} (sigma : P2 × ℝ → E) {a b : ℝ}
    (closing : anl)
    (abD : ∀ x y : ↥(oN ×ˢ Icc a b),
      sigma x = sigma y ↔ x = y ∨
        ((x : P2 × ℝ).2 = a ∧ (y : P2 × ℝ).2 = b ∧
          closing.linear (x : P2 × ℝ).1 = (y : P2 × ℝ).1) ∨
        ((y : P2 × ℝ).2 = a ∧ (x : P2 × ℝ).2 = b ∧
          closing.linear (y : P2 × ℝ).1 = (x : P2 × ℝ).1))
    (phi : Fin 2 → P2 → F) (graph : F → E)
    (r7 : ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      graph (phi j z) = sigma (avw j z))
    (hsep : ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b → phi j z ≠ phi j.rev z)
    (lZ : ∀ j u, u ∈ Icc (-1 : ℝ) 1 →
      phi j (u, a) = phi (closing.index j) ((if closing.sign j.rev then u else -u), b)) :
    ∀ j k z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      ∀ w, w ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      (phi j z = phi k w ↔
        (j = k ∧ z = w) ∨
        (z.2 = a ∧ w.2 = b ∧ k = closing.index j ∧
          w.1 = (if closing.sign j.rev then z.1 else -z.1)) ∨
        (w.2 = a ∧ z.2 = b ∧ j = closing.index k ∧
          z.1 = (if closing.sign k.rev then w.1 else -w.1))) := by
  have hindex (j k : Fin 2) (z : P2) (hz : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b)
      (heq : phi j z = phi k z) : j = k := by
    by_contra hne
    have hk : k = j.rev := by fin_cases j <;> fin_cases k <;> simp_all [Fin.rev]
    exact hsep j z hz (hk ▸ heq)
  have cfU (j k : Fin 2) (z w : P2)
      (hw : w ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b) (hza : z.2 = a) (hwb : w.2 = b)
      (hc : closing.linear (avw j z).1 = (avw k w).1)
      (heq : phi j z = phi k w) :
      k = closing.index j ∧ w.1 = (if closing.sign j.rev then z.1 else -z.1) := by
    have aae : closing.linear (avw j (z.1, 0)).1 =
        (avw k (w.1, 0)).1 := by
      simpa only [aVY] using hc
    rcases (kjI closing j k z.1 w.1).mp aae with h | h
    · exact h
    · have eh5 : z = (0, a) := Prod.ext h.1 hza
      have dJi : w = (0, b) := Prod.ext h.2 hwb
      rw [eh5, dJi] at heq
      have hc0 : phi j (0, a) = phi (closing.index j) (0, b) := by
        simpa using lZ j 0 (by norm_num)
      have hind := hindex (closing.index j) k (0, b) (dJi ▸ hw) (hc0.symm.trans heq)
      exact ⟨hind.symm, by rw [h.1, h.2]; simp⟩
  intro j k z hz w hw
  constructor
  · intro heq
    have heq' := (r7 j z hz).symm.trans ((congrArg graph heq).trans (r7 k w hw))
    rcases (abD ⟨_, aXB j hz⟩
      ⟨_, aXB k hw⟩).mp heq' with h | h | h
    · have hv := congrArg Subtype.val h
      have htime : z.2 = w.2 := by simpa only [aVY] using congrArg Prod.snd hv
      have aae : anl.refl.linear (avw j (z.1, 0)).1 =
          (avw k (w.1, 0)).1 := by
        simpa [anl.ddV, anl.refl,
          aVY] using congrArg Prod.fst hv
      have hh := (kjI anl.refl j k z.1 w.1).mp aae
      simp only [anl.refl, anl.index, aGw,
        Bool.false_eq_true, if_false, if_true] at hh
      rcases hh with ⟨hkj, jU⟩ | ⟨hz0, hw0⟩
      · exact Or.inl ⟨hkj.symm, Prod.ext jU.symm htime⟩
      · have hzw : z = w := Prod.ext (hz0.trans hw0.symm) htime
        exact Or.inl ⟨hindex j k z hz (hzw.symm ▸ heq), hzw⟩
    · have hza : z.2 = a := by simpa only [aVY] using h.1
      have hwb : w.2 = b := by simpa only [aVY] using h.2.1
      exact Or.inr (Or.inl ⟨hza, hwb, cfU j k z w hw hza hwb h.2.2 heq⟩)
    · have hwa : w.2 = a := by simpa only [aVY] using h.1
      have hzb : z.2 = b := by simpa only [aVY] using h.2.1
      exact Or.inr (Or.inr ⟨hwa, hzb, cfU k j w z hz hwa hzb h.2.2 heq.symm⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨hza, hwb, rfl, jU⟩ | ⟨hwa, hzb, rfl, jU⟩)
    · rfl
    · have eh5 : z = (z.1, a) := Prod.ext rfl hza
      have dJi : w = ((if closing.sign j.rev then z.1 else -z.1), b) := Prod.ext jU hwb
      rw [eh5, dJi]
      exact lZ j z.1 hz.1
    · have dJi : w = (w.1, a) := Prod.ext rfl hwa
      have eh5 : z = ((if closing.sign k.rev then w.1 else -w.1), b) := Prod.ext jU hzb
      rw [eh5, dJi]
      exact (lZ k w.1 hw.1).symm
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
open dO
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => (P2 × ℝ)
theorem qM2
    {n : ℕ} (P : Polygon P2 (n + 3)) (hP : P.vH)
    (hPi : Function.Injective P) {D : Set P2}
    (hD : c8 P2 D (P.boundary ℝ))
    {β : ℝ} (hβ : 0 < β) (f : P2 → P2)
    (hf : fF f (Icc (-1 : ℝ) 1 ×ˢ Icc 0 β))
    (abD : ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 β,
      ∀ y ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 β,
      f x = f y ↔ x.1 = y.1 ∧
        (x.2 = y.2 ∨ (x.2 = 0 ∧ y.2 = β) ∨ (y.2 = 0 ∧ x.2 = β)))
    (mJ : ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 β,
      f x ∈ P.boundary ℝ ↔ x.1 = 0) :
    ∃ positive : Bool,
      (∀ c ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 β,
        f (if positive then c else -c, t) ∈ D \ P.boundary ℝ) ∧
      (∀ c ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 β,
        f (if positive then -c else c, t) ∉ D) ∧
      ∃ (m : ℕ) (Q : Polygon P2 (m + 3)),
        Function.Injective Q ∧ Q.vH ∧
        Q.boundary ℝ = (fun t => f (if positive then 1 / 2 else -1 / 2, t)) '' Icc 0 β ∧
        c8 P2 (closure Q.inside) (Q.boundary ℝ) ∧
        closure Q.inside ⊆ D \ P.boundary ℝ := by
  classical
  have hinj : InjOn f (Ioo (-1 : ℝ) 1 ×ˢ Ioo 0 β) := by
    intro x hx y hy heq
    have hx' : x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 β :=
      ⟨⟨hx.1.1.le, hx.1.2.le⟩, hx.2.1.le, hx.2.2.le⟩
    have hy' : y ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 β :=
      ⟨⟨hy.1.1.le, hy.1.2.le⟩, hy.2.1.le, hy.2.2.le⟩
    obtain ⟨hxy, ht | ht | ht⟩ := (abD x hx' y hy').mp heq
    · exact Prod.ext hxy ht
    · exact (hx.2.1.ne' ht.1).elim
    · exact (hy.2.1.ne' ht.1).elim
  obtain ae0 := P.qM4 hP hPi (by norm_num : (0 : ℝ) < 1)
    hβ hf hinj mJ
  have kH : ∃ positive : Bool,
      (∀ c ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 β,
        f (if positive then c else -c, t) ∈ P.inside) ∧
      ∀ c ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 β,
        f (if positive then -c else c, t) ∈ P.outside := by
    rcases ae0 with ⟨hi, ho⟩ | ⟨hi, ho⟩
    · refine ⟨true, fun c hc t ht => hi ⟨(c, t), ⟨hc, ht⟩, rfl⟩, ?_⟩
      intro c hc t ht
      exact ho ⟨(-c, t), ⟨⟨by linarith [hc.2], by linarith [hc.1]⟩, ht⟩, rfl⟩
    · refine ⟨false, ?_, fun c hc t ht => ho ⟨(c, t), ⟨hc, ht⟩, rfl⟩⟩
      intro c hc t ht
      exact hi ⟨(-c, t), ⟨⟨by linarith [hc.2], by linarith [hc.1]⟩, ht⟩, rfl⟩
  obtain ⟨positive, hin, hout⟩ := kH
  have b90 : D = closure P.inside := hD.kcm P hP hPi
  have lU : P.inside ⊆ D \ P.boundary ℝ := by
    intro x hx
    exact ⟨b90.symm ▸ subset_closure hx, hx.1⟩
  have abY : P.outside ⊆ Dᶜ := by
    intro x hx hxD
    have an3 := b90.subset hxD
    rw [closure_eq_self_union_frontier, P.aDc hP hPi] at an3
    rcases an3 with hi | hb
    · exact disjoint_left.mp P.bjK hi hx
    · exact hx.1 hb
  let c : ℝ := if positive then 1 / 2 else -1 / 2
  have hc : c ∈ Icc (-1 : ℝ) 1 := by cases positive <;> norm_num [c]
  let line : ℝ →ᴬ[ℝ] P2 := (ContinuousAffineMap.const ℝ ℝ c).prod
    (β • ContinuousAffineMap.id ℝ ℝ)
  have htime (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : β * t ∈ Icc 0 β :=
    ⟨mul_nonneg hβ.le ht.1, by nlinarith [ht.2]⟩
  have mD4 : MapsTo line (Icc (0 : ℝ) 1) (Icc (-1 : ℝ) 1 ×ˢ Icc 0 β) :=
    fun t ht => ⟨hc, htime t ht⟩
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    aa2 (show (0 : ℝ) < 1 by norm_num)
  have w8 : fF line (Icc (0 : ℝ) 1) :=
    ⟨K, hK, hKs, K.wY line⟩
  have iMA : fF (f ∘ line) (Icc (0 : ℝ) 1) := hf.comp w8 mD4
  have aapI : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      (f ∘ line) x = (f ∘ line) y ↔
        x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
    intro x hx y hy
    rw [Function.comp_apply, Function.comp_apply, abD _ (mD4 hx) _ (mD4 hy)]
    change c = c ∧ (β * x = β * y ∨ (β * x = 0 ∧ β * y = β) ∨
      (β * y = 0 ∧ β * x = β)) ↔ _
    have heq (x y : ℝ) : β * x = β * y ↔ x = y := mul_right_inj' hβ.ne'
    have hz (x : ℝ) : β * x = 0 ↔ x = 0 := by simpa only [mul_zero] using heq x 0
    have ho (x : ℝ) : β * x = β ↔ x = 1 := by simpa only [mul_one] using heq x 1
    rw [heq, hz, ho, hz, ho]
    tauto
  obtain ⟨m, Q, hQi, hQ, hQb⟩ := mD5 iMA aapI
  have gwc : (f ∘ line) '' Icc (0 : ℝ) 1 =
      (fun t => f (c, t)) '' Icc 0 β := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨β * t, htime t ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t / β, ⟨div_nonneg ht.1 hβ.le, (div_le_one hβ).mpr ht.2⟩, ?_⟩
      change f (c, β * (t / β)) = f (c, t)
      rw [mul_div_cancel₀ _ hβ.ne']
  have ccC : Q.boundary ℝ ⊆ P.inside := by
    rw [hQb, gwc]
    rintro _ ⟨t, ht, rfl⟩
    simpa only [c, neg_div] using hin (1 / 2) (by norm_num) t ht
  exact ⟨positive, fun c hc t ht => lU (hin c hc t ht),
    fun c hc t ht => abY (hout c hc t ht), m, Q, hQi, hQ,
    hQb.trans gwc, Q.aK1 hQ hQi,
    (P.ef8 Q hP hPi hQ hQi ccC).trans lU⟩
theorem aapJ
    {n : ℕ} (L : Polygon V3 (n + 3)) (hL : L.vH)
    (hLi : Function.Injective L) {D T : Set V3}
    (hD : c8 P2 D (L.boundary ℝ)) (hDT : D ⊆ T)
    (F : P2 →ᴬ[ℝ] V3) (R : V3 →ᴬ[ℝ] P2)
    (hRF : Function.LeftInverse R F) (hFR : EqOn (F ∘ R) id T)
    {β : ℝ} (hβ : 0 < β) (sigma : C3 → V3)
    (aUT : fF sigma (oN ×ˢ Icc 0 β))
    (adp : ∀ x ∈ oN ×ˢ Icc 0 β,
      sigma x ∈ T ↔ x.1 ∈ alP 0)
    (mJ : ∀ x ∈ oN ×ˢ Icc 0 β,
      sigma x ∈ L.boundary ℝ ↔ x.1 = (0, 0))
    (abD : ∀ x ∈ oN ×ˢ Icc 0 β,
      ∀ y ∈ oN ×ˢ Icc 0 β,
      sigma x = sigma y ↔ x.1 = y.1 ∧
        (x.2 = y.2 ∨ (x.2 = 0 ∧ y.2 = β) ∨ (y.2 = 0 ∧ x.2 = β))) :
    ∃ positive : Bool,
      (∀ c ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 β,
        sigma ((0, if positive then c else -c), t) ∈ D \ L.boundary ℝ) ∧
      (∀ c ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 β,
        sigma ((0, if positive then -c else c), t) ∉ D) ∧
      ∃ (m : ℕ) (P : Polygon V3 (m + 3)) (inner : Set V3),
        Function.Injective P ∧ P.vH ∧
        P.boundary ℝ =
          (fun t => sigma ((0, if positive then 1 / 2 else -1 / 2), t)) '' Icc 0 β ∧
        c8 P2 inner (P.boundary ℝ) ∧
        inner ⊆ D \ L.boundary ℝ := by
  classical
  have hRi : InjOn R T := by
    intro x hx y hy heq
    exact (hFR hx).symm.trans ((congrArg F heq).trans (hFR hy))
  have hLT : L.boundary ℝ ⊆ T := hD.1.trans hDT
  let P := L.aUZ R.toAffineMap
  have hPb : P.boundary ℝ = R '' L.boundary ℝ := L.bYD R.toAffineMap
  obtain ⟨hPi, hP, hFPr⟩ := L.cLE hL hLi R.toAffineMap
    F.toAffineMap (hFR.mono hLT)
  have hDp : c8 P2 (R '' D) (P.boundary ℝ) := by
    rw [hPb]
    exact hD.affine_image R (hRi.mono hDT)
  let f : P2 → P2 := R ∘ sigma ∘ avw 0
  have aa9 (x : P2) (hx : x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 β) :
      sigma (avw 0 x) ∈ T :=
    (adp _ (aXB 0 hx)).mpr (gQ1 0 hx)
  have hf : fF f (Icc (-1 : ℝ) 1 ×ˢ Icc 0 β) :=
    (aUT.comp (f5R hβ 0)
      (fun _ hx => aXB 0 hx)).postcomp R
  have mD6 : ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 β,
      ∀ y ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 β,
      f x = f y ↔ x.1 = y.1 ∧
        (x.2 = y.2 ∨ (x.2 = 0 ∧ y.2 = β) ∨ (y.2 = 0 ∧ x.2 = β)) := by
    intro x hx y hy
    have heq : f x = f y ↔ sigma (avw 0 x) = sigma (avw 0 y) :=
      ⟨fun h => hRi (aa9 x hx) (aa9 y hy) h, fun h => congrArg R h⟩
    rw [heq, abD _ (aXB 0 hx) _ (aXB 0 hy)]
    simp only [aVY, ↓reduceIte, Prod.mk.injEq, true_and]
  have mD7 : ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 β,
      f x ∈ P.boundary ℝ ↔ x.1 = 0 := by
    intro x hx
    have hmem : f x ∈ P.boundary ℝ ↔ sigma (avw 0 x) ∈ L.boundary ℝ := by
      rw [hPb]
      constructor
      · rintro ⟨y, hy, heq⟩
        exact hRi (hLT hy) (aa9 x hx) heq ▸ hy
      · exact fun h => mem_image_of_mem R h
    rw [hmem, mJ _ (aXB 0 hx)]
    simp only [aVY, ↓reduceIte, Prod.mk.injEq, true_and]
  obtain ⟨positive, hin, hout, m, Q, hQi, hQ, hQb, aapK, ccC⟩ :=
    qM2 P hP hPi hDp hβ f hf mD6 mD7
  have hFmem (x : P2) (hx : x ∈ (R '' D) \ P.boundary ℝ) : F x ∈ D \ L.boundary ℝ := by
    obtain ⟨y, hy, hyx⟩ := hx.1
    have hFx : F x = y := (congrArg F hyx.symm).trans (hFR (hDT hy))
    refine ⟨hFx.symm ▸ hy, ?_⟩
    intro hLx
    have hR : R (F x) = x := hRF x
    exact hx.2 (hPb.symm.subset ⟨F x, hLx, hR⟩)
  have hval (c t : ℝ) (hc : c ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Icc 0 β) :
      F (f (c, t)) = sigma ((0, c), t) := by
    exact hFR (aa9 (c, t) ⟨hc, ht⟩)
  have bj3 (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1) (b : Bool) :
      (if b then c else -c) ∈ Icc (-1 : ℝ) 1 := by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    all_goals constructor <;> linarith [hc.1, hc.2]
  let Q' := Q.aUZ F.toAffineMap
  let inner := F '' closure Q.inside
  have qM5 : Q'.boundary ℝ = F '' Q.boundary ℝ := Q.bYD F.toAffineMap
  refine ⟨positive, ?_, ?_, m, Q', inner, hRF.injective.comp hQi,
    Q.dXC hQ F.toAffineMap hRF.injective, ?_, ?_, ?_⟩
  · intro c hc t ht
    have h := hFmem _ (hin c hc t ht)
    rwa [hval _ _ (bj3 c hc positive) ht] at h
  · intro c hc t ht cIj
    apply hout c hc t ht
    have hc' : (if positive then -c else c) ∈ Icc (-1 : ℝ) 1 := by
      cases positive <;> simp only [Bool.false_eq_true, ↓reduceIte]
      all_goals constructor <;> linarith [hc.1, hc.2]
    refine ⟨sigma ((0, if positive then -c else c), t), cIj, ?_⟩
    rfl
  · rw [qM5, hQb, image_image]
    apply image_congr
    intro t ht
    exact hval _ t (by cases positive <;> norm_num) ht
  · rw [qM5]
    exact aapK.affine_image F hRF.injective.injOn
  · rintro _ ⟨x, hx, rfl⟩
    exact hFmem x (ccC hx)
end PoincareMT.aY
end
section
open Set Geometry aoI
namespace PoincareMT.aY.bc0
def asg : Fin 3 → (ℝ × ℝ) →ᴬ[ℝ] ℝ × ℝ :=
  let X := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  let Y := (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  let Z := ContinuousAffineMap.const ℝ (ℝ × ℝ) 1 - X - Y
  ![ContinuousAffineMap.id ℝ (ℝ × ℝ), Z.prod Y, X.prod Z]
@[simp] theorem qWn (x : ℝ × ℝ) : asg 0 x = x := rfl
@[simp] theorem qWo (x : ℝ × ℝ) : asg 1 x = (1 - x.1 - x.2, x.2) := rfl
@[simp] theorem qWp (x : ℝ × ℝ) : asg 2 x = (x.1, 1 - x.1 - x.2) := rfl
theorem cwH (c : Fin 3) : Function.Involutive (asg c) := by
  intro x
  fin_cases c <;> ext <;> dsimp [asg] <;> ring
def mLQ (c : Fin 3) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := asg c
  invFun := asg c
  left_inv := cwH c
  right_inv := cwH c
  continuous_toFun := (asg c).continuous
  continuous_invFun := (asg c).continuous
theorem mLR (c : Fin 3) (x : ℝ × ℝ) : asg c x ∈ base ↔ x ∈ base := by
  simp only [bD3, aDv.b7C]
  fin_cases c
  · rfl
  · dsimp [asg]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩
  · dsimp [asg]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩
theorem qWq (c : Fin 3) : asg c '' base = base := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (mLR c x).mpr hx
  · intro x hx
    exact ⟨asg c x, (mLR c x).mpr hx, cwH c x⟩
theorem qWr (c : Fin 3) : asg c '' frontier base = frontier base := by
  have h := (mLQ c).image_frontier base
  change asg c '' frontier base = frontier (asg c '' base) at h
  rwa [qWq] at h
theorem mLP (c : Fin 3) (x : ℝ × ℝ) :
    asg c x ∈ frontier base ↔ x ∈ frontier base := by
  constructor
  · intro hx
    have h := (qWr c).subset (mem_image_of_mem (asg c) hx)
    rwa [cwH] at h
  · exact fun hx => (qWr c).subset (mem_image_of_mem (asg c) hx)
theorem qWs {r : Set (ℝ × ℝ)} {c d : Fin 3} {a b u v : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hc : asg c '' r = {(0, b), (a, 0)})
    (hd : asg d '' r = {(0, v), (u, 0)}) : c = d := by
  have hpoint (z : ℝ × ℝ) (hz : z ∈ ({(0, b), (a, 0)} : Set (ℝ × ℝ))) :
      (asg d (asg c z)).1 = 0 ∨ (asg d (asg c z)).2 = 0 := by
    obtain ⟨x, hxr, hxz⟩ := hc.symm.subset hz
    have hx : x = asg c z := by
      rw [← hxz, cwH]
    have h := hd.subset (mem_image_of_mem (asg d) (hx ▸ hxr))
    rcases h with h | h
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr (congrArg Prod.snd (mem_singleton_iff.mp h))
  have hleft := hpoint (0, b) (by simp)
  have acR := hpoint (a, 0) (by simp)
  fin_cases c <;> fin_cases d
  all_goals first | rfl | skip
  all_goals dsimp [asg] at hleft acR
  all_goals rcases hleft with hleft | hleft <;> rcases acR with acR | acR <;>
    rcases ha with ⟨ha0, ha1⟩ <;> rcases hb with ⟨hb0, hb1⟩ <;> exfalso <;> linarith
end PoincareMT.aY.bc0
end
section
open Set Geometry aoI
namespace PoincareMT.aY.bc0
private theorem qWe
    {E : Type*} [Qb E] {A M D W Z T J : Set E}
    (hA : IsClosed A) (hM : IsClosed M) (hD : IsClosed D)
    (hcover : (A ∪ M) ∪ D = T) (hAM : A ∩ M = W) (hMD : M ∩ D = Z)
    (hAD : Disjoint A D) (hJ : IsPreconnected J) (hJT : J ⊆ T)
    (hJW : Disjoint J W) (hJZ : Disjoint J Z) (nZ : (J ∩ M).Nonempty) : J ⊆ M := by
  have hAMD : (A ∪ M) ∩ D = Z := by
    ext x
    constructor
    · rintro ⟨hxA | hxM, hxD⟩
      · exact False.elim (disjoint_left.mp hAD hxA hxD)
      · exact hMD.subset ⟨hxM, hxD⟩
    · intro hx
      exact ⟨Or.inr (hMD.symm.subset hx).1, (hMD.symm.subset hx).2⟩
  rcases dO.bUP hJ (hA.union hM) hD
      (hJT.trans hcover.symm.subset) hAMD hJZ with hleft | hright
  · rcases dO.bUP hJ hA hM hleft hAM hJW with ha | hm
    · obtain ⟨x, hxJ, hxM⟩ := nZ
      exact False.elim (disjoint_left.mp hJW hxJ (hAM.subset ⟨ha hxJ, hxM⟩))
    · exact hm
  · obtain ⟨x, hxJ, hxM⟩ := nZ
    exact False.elim (disjoint_left.mp hJZ hxJ (hMD.subset ⟨hxM, hright hxJ⟩))
private theorem aaPN
    {M W Z : Set (ℝ × ℝ)}
    (C : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) ≃ₜ M)
    (hC : C.f8)
    (hW : ∀ x, (C x : ℝ × ℝ) ∈ W ↔ (x : ℝ × ℝ).2 = 0)
    (hZ : ∀ x, (C x : ℝ × ℝ) ∈ Z ↔ (x : ℝ × ℝ).2 = 1) :
    IsConnected (M \ (W ∪ Z)) := by
  obtain ⟨f, hf, hfC⟩ := hC
  have hsub : (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) ⊆
      Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono Subset.rfl Ioo_subset_Icc_self
  have himage : f '' (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = M \ (W ∪ Z) := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [← hfC ⟨x, hsub hx⟩]
      refine ⟨(C _).property, ?_⟩
      rintro (hw | hz)
      · exact hx.2.1.ne' ((hW _).mp hw)
      · exact hx.2.2.ne ((hZ _).mp hz)
    · rintro y ⟨hyM, hy⟩
      obtain ⟨x, hx⟩ := C.surjective ⟨y, hyM⟩
      have hxy : (C x : ℝ × ℝ) = y := congrArg Subtype.val hx
      rw [← hxy] at hy ⊢
      have hw : (x : ℝ × ℝ).2 ≠ 0 := fun he => hy (Or.inl ((hW x).mpr he))
      have hz : (x : ℝ × ℝ).2 ≠ 1 := fun he => hy (Or.inr ((hZ x).mpr he))
      exact ⟨x, ⟨x.property.1, lt_of_le_of_ne x.property.2.1 hw.symm,
        lt_of_le_of_ne x.property.2.2 hz⟩, (hfC x).symm⟩
  rw [← himage]
  exact ((isConnected_Icc (show (0 : ℝ) ≤ 1 by norm_num)).prod
    (isConnected_Ioo (show (0 : ℝ) < 1 by norm_num))).image f (hf.continuousOn.mono hsub)
theorem aaPO
    {ι : Type*} (d r : ι → Set (ℝ × ℝ))
    (hd : ∀ i, c8 ℝ (d i) (r i))
    (hsub : ∀ i, d i ⊆ base) (lW : ∀ i, r i = d i ∩ frontier base)
    (hdis : Pairwise fun i j => Disjoint (d i) (d j))
    (i j : ι) (hne : i ≠ j)
    {a b c e : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (he : e ∈ Ioo (0 : ℝ) 1)
    (hi : r i = {(0, b), (a, 0)}) (hj : r j = {(0, e), (c, 0)})
    (hac : a < c)
    (hadj : ∀ k, k ≠ i → k ≠ j → ¬ r k ⊆ bKf a b c e) :
    ∃ M : Set (ℝ × ℝ),
      c8 (ℝ × ℝ) M (d i ∪ (d j ∪ bKf a b c e)) ∧
      M ∩ frontier base = bKf a b c e ∧
      (∀ k, k ≠ i → k ≠ j → Disjoint (d k) M) ∧
      (∀ x ∈ M \ (d i ∪ d j),
        connectedComponentIn (base \ ⋃ k, d k) x = M \ (d i ∪ d j)) ∧
      ∃ C : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) ≃ₜ M,
        C.f8 ∧
        (∀ x, (C x : ℝ × ℝ) ∈ d i ↔ (x : ℝ × ℝ).2 = 0) ∧
        (∀ x, (C x : ℝ × ℝ) ∈ d j ↔ (x : ℝ × ℝ).2 = 1) ∧
        (∀ x, (C x : ℝ × ℝ) ∈ ({0} ×ˢ Icc b e) ↔ (x : ℝ × ℝ).1 = 0) ∧
        (∀ x, (C x : ℝ × ℝ) ∈ (Icc a c ×ˢ {0}) ↔ (x : ℝ × ℝ).1 = 1) := by
  have kZ (k : ι) : d k \ r k ⊆ base \ frontier base := by
    intro x hx
    exact ⟨hsub k hx.1, fun hf => hx.2 ((lW k).symm.subset ⟨hx.1, hf⟩)⟩
  obtain ⟨A, M, D, V, hA, hM, hD, hcover, hAM, hMD, hAD, _, hMB, _, C, hC,
      hCW, hCZ, hCL, hCR⟩ := aaPP ha hb hc he
        (hi ▸ hd i) (hj ▸ hd j) (hi ▸ kZ i) (hj ▸ kZ j) (hdis hne) hac
  have abZ (k : ι) (hki : k ≠ i) (hkj : k ≠ j) : Disjoint (d k) M := by
    apply disjoint_left.mpr
    intro x hxk hxM
    have hkM := qWe hA.isCompact.isClosed hM.isCompact.isClosed
      hD.isCompact.isClosed hcover hAM hMD hAD (hd k).isConnected.isPreconnected
      (hsub k) (hdis hki) (hdis hkj) ⟨x, hxk, hxM⟩
    apply hadj k hki hkj
    intro y hy
    have hy' := (lW k).subset hy
    exact hMB.subset ⟨hkM hy'.1, hy'.2⟩
  have hMT : M ⊆ base := fun x hx => hcover.subset (Or.inl (Or.inr hx))
  have wD : M \ (d i ∪ d j) ⊆ base \ ⋃ k, d k := by
    classical
    intro x hx
    refine ⟨hMT hx.1, ?_⟩
    rintro ⟨_, ⟨k, rfl⟩, hxk⟩
    by_cases hki : k = i
    · exact hx.2 (Or.inl (hki ▸ hxk))
    by_cases hkj : k = j
    · exact hx.2 (Or.inr (hkj ▸ hxk))
    exact disjoint_left.mp (abZ k hki hkj) hxk hx.1
  have hconn := aaPN C hC hCW hCZ
  refine ⟨M, hM, hMB, abZ, ?_, C, hC, hCW, hCZ, hCL, hCR⟩
  intro x hx
  apply Subset.antisymm
  · have cIG := mem_connectedComponentIn (wD hx)
    have aaPQ := qWe hA.isCompact.isClosed hM.isCompact.isClosed
      hD.isCompact.isClosed hcover hAM hMD hAD isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans sdiff_subset)
      (disjoint_left.mpr (fun y hy hyi => (connectedComponentIn_subset _ _ hy).2
        (mem_iUnion.mpr ⟨i, hyi⟩)))
      (disjoint_left.mpr (fun y hy hyj => (connectedComponentIn_subset _ _ hy).2
        (mem_iUnion.mpr ⟨j, hyj⟩))) ⟨x, cIG, hx.1⟩
    intro y hy
    refine ⟨aaPQ hy, ?_⟩
    rintro (hyi | hyj)
    · exact (connectedComponentIn_subset _ _ hy).2 (mem_iUnion.mpr ⟨i, hyi⟩)
    · exact (connectedComponentIn_subset _ _ hy).2 (mem_iUnion.mpr ⟨j, hyj⟩)
  · exact hconn.isPreconnected.subset_connectedComponentIn hx wD
end PoincareMT.aY.bc0
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.SimplicialComplex
theorem qVH
    {E ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Finite ι]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hdim : ∀ s ∈ K.faces, s.card ≤ 2)
    (S : ι → Set E) (H : ∀ i, S i ≃ₜ Circle)
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hcover : (⋃ i, S i) = K.space) :
    ∃ (J : ι → SimplicialComplex ℝ E)
      (gamma : ∀ i, Metric.sphere (0 : Fin 2 → ℝ) 1 ≃ₜ (J i).space),
      (∀ i, J i ≤ K ∧ (J i).faces.Finite ∧ (J i).space = S i ∧
        (gamma i).f8) ∧
      (∀ t, t ∈ K.faces ↔ ∃ i, t ∈ (J i).faces) := by
  classical
  have hS (i : ι) : IsClosed (S i) :=
    (isCompact_iff_compactSpace.mpr (H i).symm.compactSpace).isClosed
  obtain ⟨J,hJK,hJS,q7⟩ :=
    PoincareMT.aY.dO.Annuli.kfH
      K hK S hS hdis hcover
  have kN (i : ι) :
      ∃ gamma : Metric.sphere (0 : Fin 2 → ℝ) 1 ≃ₜ (J i).space, gamma.f8 := by
    obtain ⟨n,P,hi,hP,hPs⟩ := (J i).qVn
      (hK.subset (hJK i)) (fun s hs => hdim s (hJK i hs))
      ((Homeomorph.setCongr (hJS i)).trans (H i))
    obtain ⟨gamma,hg⟩ := P.mLr hP hi
    exact ⟨gamma.trans (Homeomorph.setCongr hPs),hg.setCongr rfl hPs⟩
  choose gamma hg using kN
  exact ⟨J,gamma,fun i => ⟨hJK i,hK.subset (hJK i),hJS i,hg i⟩,q7⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaRP
    {E X ι κ η : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X] [T2Space X]
    [Finite κ] [Finite η]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (Q : K.acf 3 → Qa X V3)
    (A : K.acf 3 → E →ᴬ[ℝ] V3)
    (hmap : ∀ s, MapsTo g (convexHull ℝ (s.1 : Set E)) (Q s).source)
    (hA : ∀ s, EqOn ((Q s) ∘ g) (A s) (convexHull ℝ (s.1 : Set E)))
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hS : ∀ i, S i ⊆ g '' K.space)
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (kO : Disjoint (⋃ i, S i) (g '' K.vertices))
    (arx : ∀ s,
      a4S (Q s) (⋃ i, S i) g s.1 (A s))
    {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    (N : η → Set X) (sN : ∀ j, oG e (N j))
    (coO : Pairwise fun j k => Disjoint (N j) (N k))
    (bNh : (⋃ j, N j) ∩ g '' convexHull ℝ (t : Set E) =
      (⋃ i, S i) ∩ g '' convexHull ℝ (t : Set E)) (selected : Set η) :
    b3m (⋃ j ∈ selected, N j) (g '' convexHull ℝ (t : Set E))
      (g '' intrinsicFrontier ℝ (convexHull ℝ (t : Set E))) ≤
    b3m (⋃ i, S i) (g '' convexHull ℝ (t : Set E))
      (g '' intrinsicFrontier ℝ (convexHull ℝ (t : Set E))) := by
  classical
  obtain ⟨γ,δ,hγ,hδ,C,P,n,L,owner,hC,aLv,a38,hL,cpg,ayR,cW,_⟩ :=
    qWL he K hK g hg hgi Q A hmap hA
      S sS hS hdis kO arx ht ht4
  let : Finite γ := hγ
  let : Finite δ := hδ
  let F := intrinsicFrontier ℝ (convexHull ℝ (t : Set E))
  let rim := fun j => g '' (L j).boundary ℝ
  have hFT : F ⊆ convexHull ℝ (t : Set E) :=
    intrinsicFrontier_subset (t.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hFK := hFT.trans (K.convexHull_subset_space ht)
  have dtO (j) : IsClosed (rim j) :=
    ((L j).bJ6.image_of_continuousOn
      (hg.continuousOn.mono ((hL j).2.2.trans hFK))).isClosed
  have cwJ (j) : IsConnected (rim j) := by
    obtain ⟨H⟩ := (L j).blL (hL j).2.1 (hL j).1
    exact (isConnected_iff_connectedSpace.mpr (H.connectedSpace_iff.mpr inferInstance)).image
      g (hg.continuousOn.mono ((hL j).2.2.trans hFK))
  have aFO (c) : P c ⊆ ⋃ i, S i :=
    (subset_iUnion P c).trans (a38.subset.trans inter_subset_right)
  have gSX (j) : rim j ⊆ P (owner j) := (ayR j (owner j)).mpr rfl
  have bG3 : (⋃ j, rim j) = (⋃ i, S i) ∩ g '' F := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact ⟨aFO (owner j) (gSX j hj),image_mono (hL j).2.2 hj⟩
    · rintro x ⟨hx,hxF⟩
      obtain ⟨c,hc⟩ := mem_iUnion.mp (a38.symm.subset ⟨image_mono hFT hxF,hx⟩)
      obtain ⟨j,hj⟩ := mem_iUnion.mp ((cW c).subset ⟨hc,hxF⟩)
      exact mem_iUnion.mpr ⟨j.val,hj⟩
  exact aaRQ (S := ⋃ i, S i)
    (image_mono hFT) P rim owner (fun c => (hC c).2.2.2.2.2.1.isClosed)
    (fun c => (hC c).2.2.2.2.2.2) aLv (by simpa only [inter_comm] using a38)
    dtO cwJ cpg bG3 gSX N (fun j => (sN j).isCompact.isClosed)
    coO bNh selected
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem qWA
    {E X ι κ : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (Q : K.acf 3 → Qa X V3)
    (A : K.acf 3 → E →ᴬ[ℝ] V3)
    (hmap : ∀ s, MapsTo g (convexHull ℝ (s.1 : Set E)) (Q s).source)
    (hA : ∀ s, EqOn ((Q s) ∘ g) (A s) (convexHull ℝ (s.1 : Set E)))
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (alO : ∀ a ∈ K.faces, a.card = 2 →
      ((⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (arx : ∀ s,
      a4S (Q s) (⋃ i, S i) g s.1 (A s))
    {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    {n : ℕ} (P : Polygon E (n + 3)) (hPi : Function.Injective P)
    (aFO : P.boundary ℝ ⊆ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)))
    (i : κ) (hPS : g '' P.boundary ℝ ⊆ S i) :
    ((g '' P.boundary ℝ) ∩
      closure (S i ∩ interior (g '' convexHull ℝ (t : Set E))) ∩
      closure (S i \ (g '' convexHull ℝ (t : Set E)))).Nonempty := by
  classical
  have hPT : g '' P.boundary ℝ ⊆ ⋃ j, S j := hPS.trans (subset_iUnion S i)
  obtain ⟨x,hx,s,hst,hxs⟩ := aaS1
    K hK g hgi alO ht ht4 P hPi aFO hPT
  have aGG := intrinsicInterior_subset hxs
  have hxQ := hmap s aGG
  have hxS := hPS ⟨x,hx,rfl⟩
  obtain ⟨W,hW,hxW,cvq⟩ := qXk
    K hK g hg.continuousOn hgi ht ht4 s hst hxs
  obtain ⟨O,hO,hSO,hOS,_⟩ := eZ1 S sS hdis i
  obtain ⟨G,_,hGT,_,aar,_,_,_,mD,_,_⟩ := arx s
  have dXl : A s '' convexHull ℝ (s.1 : Set E) =
      convexHull ℝ (A s '' (s.1 : Set E)) := (A s).toAffineMap.image_convexHull _
  have mMp (y : X) (hy : y ∈ (Q s).source) :
      y ∈ g '' convexHull ℝ (s.1 : Set E) ↔
        Q s y ∈ convexHull ℝ (A s '' (s.1 : Set E)) := by
    rw [←dXl]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z,hz,(hA s hz).symm⟩
    · rintro ⟨z,hz,hzy⟩
      exact ⟨z,hz,(Q s).injOn (hmap s hz) hy ((hA s hz).trans hzy)⟩
  have hxG : Q s (g x) ∈ G.space := by
    obtain ⟨z,hz,hzx⟩ := aar.symm.subset ⟨hPT ⟨x,hx,rfl⟩,x,aGG,rfl⟩
    have hzQ := (hGT hz).2
    rw [←hzx,(Q s).right_inv hzQ]
    exact hz
  have hAi : InjOn (A s) (convexHull ℝ (s.1 : Set E)) := by
    intro z hz w hw heq
    exact hgi (K.convexHull_subset_space s.2.1 hz) (K.convexHull_subset_space s.2.1 hw)
      ((Q s).injOn (hmap s hz) (hmap s hw) ((hA s hz).trans (heq.trans (hA s hw).symm)))
  have cLJ := (A s).toAffineMap.bYI
    (convex_convexHull ℝ (s.1 : Set E))
    ((K.nonempty_of_mem_faces s.2.1).to_set.convexHull) hAi
  have aga : Q s (g x) ∈ intrinsicInterior ℝ (convexHull ℝ (A s '' (s.1 : Set E))) := by
    have hAx : Q s (g x) = A s x := hA s aGG
    have hInt : intrinsicInterior ℝ (A s '' convexHull ℝ (s.1 : Set E)) =
        A s '' intrinsicInterior ℝ (convexHull ℝ (s.1 : Set E)) :=
      (A s).toAffineMap.eBJ _ cLJ
    rw [hAx,←dXl,hInt]
    exact ⟨x,hxs,rfl⟩
  let U := (Q s).target ∩ (Q s).symm ⁻¹' (W ∩ O)
  have hU : IsOpen U := (Q s).symm.isOpen_inter_preimage (hW.inter hO)
  have hxU : Q s (g x) ∈ U := by
    refine ⟨(Q s).map_source hxQ,?_⟩
    change (Q s).symm (Q s (g x)) ∈ W ∩ O
    rw [(Q s).left_inv hxQ]
    exact ⟨hxW,hSO hxS⟩
  obtain ⟨B,hxB,hBU,hBx,_,_,hBS,hBF⟩ := mD _ ⟨hxG,aga⟩ U hU hxU
  let C := (Q s).trans B
  have hxC : g x ∈ C.source := ⟨hxQ,hxB⟩
  have hCx : C (g x) = 0 := hBx
  have hlocal (y : X) (hy : y ∈ C.source) : y ∈ W ∩ O := by
    have hh := (hBU hy.2).2
    change (Q s).symm (Q s y) ∈ W ∩ O at hh
    rwa [(Q s).left_inv hy.1] at hh
  have hCS (y : X) (hy : y ∈ C.source) : y ∈ S i ↔ (C y).2 = 0 := by
    have hmem : y ∈ S i ↔ y ∈ ⋃ j, S j :=
      ⟨fun h => mem_iUnion.mpr ⟨i,h⟩,fun h => hOS.subset ⟨(hlocal y hy).2,h⟩⟩
    have hh := hBS (Q s y) hy.2
    rw [(Q s).left_inv hy.1] at hh
    exact hmem.trans hh
  obtain ⟨ball⟩ := bUI
    (dgI t (K.indep ht) ht4)
    (ContinuousLinearEquiv.refl ℝ V3) hg (K.convexHull_subset_space ht) hgi
  have hCF (y : X) (hy : y ∈ C.source) :
      y ∈ frontier (g '' convexHull ℝ (t : Set E)) ↔ (C y).1.1 = 0 := by
    rw [ball.frontier_eq]
    exact (cvq y (hlocal y hy).1).trans
      ((mMp y hy.1).trans (hBF (Q s y) hy.2))
  have hreg : g x ∈ closure (interior (g '' convexHull ℝ (t : Set E))) := by
    rw [ball.aJn]
    exact ⟨x,convexHull_mono hst aGG,rfl⟩
  have aaS2 : g x ∈ closure (interior (g '' convexHull ℝ (t : Set E))ᶜ) := by
    rw [ball.isCompact.isClosed.isOpen_compl.interior_eq,closure_compl]
    exact ((hCF _ hxC).mpr (by rw [hCx]; rfl)).2
  have aaS3 (y : X) (hy : y ∈ C.source) :
      y ∈ frontier (g '' convexHull ℝ (t : Set E))ᶜ ↔ (C y).1.1 = 0 := by
    rw [frontier_compl]
    exact hCF y hy
  have hout := qXf
    C hxC hCx hCS aaS3 aaS2
  rw [ball.isCompact.isClosed.isOpen_compl.interior_eq] at hout
  exact ⟨g x,⟨⟨x,hx,rfl⟩,
    qXf C hxC hCx hCS hCF hreg⟩,hout⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
open Classical in
theorem aoJ.ab11
    (T : aoJ e R j) :
    ∃ P : uY e R j,
      P.map '' (D ×ˢ I) = (fun x => (T.inverse x : X)) ''
        (⋃ p : (T.marked 2).vertices, T.ad3 {(p : T.index → ℝ × V3)}) := by
  classical
  let E := T.index → ℝ × V3
  obtain ⟨P⟩ := T.e3Z
  obtain ⟨k, hk, hki, aMM, ab12, aRx⟩ := P.ab13
  have wD : MapsTo k (D ×ˢ I) (T.marked 0).space := by
    intro x hx
    obtain ⟨p, hp⟩ := mem_iUnion.mp (aMM.subset ⟨x, hx, rfl⟩)
    exact hp.2
  have o7 : MapsTo k (D ×ˢ I) T.ambient.space :=
    fun x hx => SimplicialComplex.zV (T.arG 0) (wD hx)
  let J : V2 × ℝ → X := (fun x => (T.inverse x : X)) ∘ k
  have hJ : e5 e J (D ×ˢ I) := by
    obtain ⟨K, hK, hKs, dWP⟩ := hk
    have hkK : fF k K.space := ⟨K, hK, rfl, dWP⟩
    have hcomp := T.rqm.afH K hK hkK
      (fun x hx => o7 (hKs.subset hx))
    exact hKs ▸ hcomp
  have hJi : InjOn J (D ×ˢ I) := by
    intro x hx y hy heq
    exact hki hx hy (T.ab14 (o7 hx) (o7 hy) heq)
  let : CompactSpace (D ×ˢ I : Set (V2 × ℝ)) :=
    isCompact_iff_compactSpace.mp ((isCompact_closedBall (0 : V2) 1).prod isCompact_Icc)
  have hemb : Topology.IsClosedEmbedding (fun z : (D ×ˢ I : Set (V2 × ℝ)) => J z) :=
    hJ.continuousOn.domRestrict.isClosedEmbedding
      (fun x y hxy => Subtype.ext (hJi x.property y.property hxy))
  let QP : uY e R j := {
    map := J
    polyhedral := hJ
    injective := hJi
    embedding := hemb
    inside := fun x hx => (T.ejJ (o7 hx)).mpr (wD hx)
    central := ab12
    proper := fun x hx => (T.c50 (o7 hx)).trans (aRx x hx) }
  refine ⟨QP, ?_⟩
  change ((fun x : E => (T.inverse x : X)) ∘ k) '' (D ×ˢ I) = _
  rw [Set.image_comp, aMM]
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric PoincareMT.aY
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
open Classical in
theorem ab7F
    (K B : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
        if s ∈ B.faces then 1 else 2)
    {m : ℕ} (J : Fin m → SimplicialComplex ℝ E)
    (gamma : ∀ i, sphere (0 : Fin 2 → ℝ) 1 ≃ₜ (J i).space)
    (hJ : ∀ i, J i ≤ B ∧ J i ≤ K ∧ (J i).faces.Finite ∧ (gamma i).f8)
    (hdis : Pairwise (fun i j => Disjoint (J i).space (J j).space))
    (hcover : (⋃ i, (J i).space) = B.space)
    (q7 : ∀ s, s ∈ B.faces ↔ ∃ i, s ∈ (J i).faces) :
    ∃ r : Fin m → K.lJ.pZ.ConnectedComponent,
      (∀ i D, r i = D ↔ J i ≤ K.abX D) ∧
      ∀ D : K.lJ.pZ.ConnectedComponent,
        (K.abX D).faces.Finite ∧
        (∀ s ∈ (K.abX D).faces,
          ∃ t ∈ (K.abX D).faces, t.card = 3 ∧ s ⊆ t) ∧
        (∀ v ∈ (K.abX D).vertices,
          IsConnected ((K.abX D).link v).space) ∧
        IsPathConnected (K.abX D).space ∧
        (∀ x ∈ (K.abX D).space,
          connectedComponentIn K.space x = (K.abX D).space) ∧
        (∀ i : {i : Fin m // r i = D}, J i.val ≤ K.abX D ∧
          J i.val ≤ B ∧ (J i.val).faces.Finite ∧ (gamma i.val).f8) ∧
        Pairwise (fun i j : {i : Fin m // r i = D} => Disjoint (J i.val).space (J j.val).space) ∧
        (⋃ i : {i : Fin m // r i = D}, (J i.val).space) =
          (K.abX D).space ∩ B.space ∧
        (∀ s ∈ (K.abX D).faces,
          s ∈ B.faces ↔ ∃ i : {i : Fin m // r i = D}, s ∈ (J i.val).faces) ∧
        ∀ s ∈ (K.abX D).faces, s.card = 2 →
          {t : Finset E | t ∈ (K.abX D).faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
            if ∃ i : {i : Fin m // r i = D}, s ∈ (J i.val).faces then 1 else 2 := by
  classical
  have hconn (i : Fin m) : IsConnected (J i).space :=
    (dO.Annuli.cVz (J i) (hJ i).2.2.1 (gamma i) (hJ i).2.2.2).2.2.1
  obtain ⟨r, hr, hmem⟩ := dO.Annuli.kjW
    K hK J (fun i => (hJ i).2.1) hconn
  have hassign (i : Fin m) (D : K.lJ.pZ.ConnectedComponent) :
      r i = D ↔ J i ≤ K.abX D := by
    constructor
    · rintro rfl
      exact hr i
    · intro hiD
      obtain ⟨x, hx⟩ := (hconn i).nonempty
      exact (dO.Annuli.f9I K (J i) (r i) D (hr i) hx).mp
        (zV hiD hx)
  refine ⟨r, hassign, ?_⟩
  intro D
  have hJD (i : {i : Fin m // r i = D}) : J i.val ≤ K.abX D :=
    (hassign i.val D).mp i.property
  have hmarked (s : Finset E) (hs : s ∈ (K.abX D).faces) :
      s ∈ B.faces ↔ ∃ i : {i : Fin m // r i = D}, s ∈ (J i.val).faces :=
    (q7 s).trans (hmem D s hs)
  refine ⟨hK.subset (K.aqj D), ?_, ?_,
    K.bD4 D,
    fun _ hx => acr.iZ9 K hK D hx,
    fun i => ⟨hJD i, (hJ i.val).1, (hJ i.val).2.2⟩, ?_, ?_, hmarked, ?_⟩
  · intro s hs
    obtain ⟨t, ht, htc, hst⟩ := hpure s hs.1
    exact ⟨t, K.cc8 D hs ht hst, htc, hst⟩
  · intro v hv
    rw [← aYo, K.cVQ D hv,
      aYo]
    exact abz v (K.aqj D hv)
  · intro i j hij
    exact hdis (fun heq => hij (Subtype.ext heq))
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨zV (hJD i) hi, zV (hJ i.val).1 hi⟩
    · rintro ⟨hxD, hxB⟩
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover.symm.subset hxB)
      have hiD : r i = D :=
        (dO.Annuli.f9I K (J i) (r i) D (hr i) hxi).mp hxD
      exact mem_iUnion.mpr ⟨⟨i, hiD⟩, hxi⟩
  · intro s hs hsc
    rw [K.cEA D hs 3, k9 s hs.1 hsc]
    simp only [hmarked s hs]
end Geometry.SimplicialComplex
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem ab7v
    {X ι : Type*} [Qb X] [T2Space X] [Nonempty X]
    (e : ι → Qa X V3) (hX : IsCompact (univ : Set X))
    {R S M : Set X} (he : j3 e R) (hS : IsCompact S)
    (hlocal : ∀ x ∈ S, ∃ T : Qa X V3,
      x ∈ T.source ∧ (∀ i, (e i).symm.trans T ∈ jz V3) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0) ∧ Disjoint T.source M) ∨
        ∃ (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          psi.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0 ∧ 0 ≤ psi (T y)) ∧
          ∀ y ∈ T.source, y ∈ M ↔ psi (T y) = 0)) :
    ∃ (s : Finset (univ : Set X)) (F : X → (s → ℝ × V3))
      (K B : SimplicialComplex ℝ (s → ℝ × V3)) (g : (s → ℝ × V3) → X),
      Continuous F ∧ Function.Injective F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧ B ≤ K ∧
      (∀ t ∈ K.faces, (∀ v ∈ t, v ∈ B.vertices) → t ∈ B.faces) ∧
      K.space = F '' S ∧ B.space = F '' (S ∩ M) ∧
      e5 e g K.space ∧ InjOn g K.space ∧
      (∀ z ∈ K.space, F (g z) = z) ∧ g '' K.space = S ∧
      (∀ t ∈ K.faces, ∃ q ∈ K.faces, q.card = 3 ∧ t ⊆ q) ∧
      (∀ t ∈ K.faces, t.card = 2 →
        {q : Finset (s → ℝ × V3) | q ∈ K.faces ∧ q.card = 3 ∧ t ⊆ q}.ncard =
          if t ∈ B.faces then 1 else 2) ∧
      (∀ v ∈ K.vertices, IsConnected (K.link v).space) ∧
      ∃ (m : ℕ) (J : Fin m → SimplicialComplex ℝ (s → ℝ × V3))
        (gamma : ∀ i, sphere (0 : Fin 2 → ℝ) 1 ≃ₜ (J i).space),
        (∀ i, J i ≤ B ∧ J i ≤ K ∧ (J i).faces.Finite ∧ (gamma i).f8) ∧
        Pairwise (fun i j => Disjoint (J i).space (J j).space) ∧
        (⋃ i, (J i).space) = F '' (S ∩ M) ∧
        ∀ t, t ∈ B.faces ↔ ∃ i, t ∈ (J i).faces := by
  classical
  obtain ⟨s, F, K, B, g, hFc, hFi, hF, hK, hBK, kL, hKs, hBs,
    hPL, hgi, hfg, hgs, hpure, aKZ, abz, bYG⟩ :=
    kpX e hX he hS hlocal
  obtain ⟨m, J, gamma, hJ, hdis, hcover, q7⟩ :=
    B.rru (hK.subset hBK) bYG
  exact ⟨s, F, K, B, g, hFc, hFi, hF, hK, hBK, kL, hKs, hBs,
    hPL, hgi, hfg, hgs, hpure, aKZ, abz, m, J, gamma,
    fun i => ⟨(hJ i).1, (hJ i).1.trans hBK, (hJ i).2⟩,
    hdis, hcover.trans hBs, q7⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option maxHeartbeats 800000
open Set Metric Geometry AbstractSimplicialComplex wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "X0" => lY (Fin 0) (Fin 3) afV
open Classical in
theorem ab7I
    {E ι β : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Fintype β] [Nonempty β]
    (e : ι → Qa X0 V3) {N S M : Set X0}
    (he : j3 e N) (hSN : S ⊆ frontier N)
    (K0 B0 : SimplicialComplex ℝ E) (hK0 : K0.faces.Finite) (dty : B0 ≤ K0)
    (H0 : K0.space ≃ₜ S) (g : E → X0)
    (hH0 : ∀ z : K0.space, (H0 z : X0) = g z)
    (abw : e5 e g K0.space)
    (f7A : ∀ z ∈ K0.space, g z ∈ M ↔ z ∈ B0.space)
    (hlocal : ∀ x ∈ S, ∃ T : Qa X0 V3,
      x ∈ T.source ∧ (∀ i, (e i).symm.trans T ∈ jz V3) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0) ∧ Disjoint T.source M) ∨
        ∃ (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          psi.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0 ∧ 0 ≤ psi (T y)) ∧
          ∀ y ∈ T.source, y ∈ M ↔ psi (T y) = 0))
    (L : β → SimplicialComplex ℝ E) (hLB : ∀ i, L i ≤ B0)
    (hdis : Pairwise (fun i j => Disjoint (L i).space (L j).space))
    (hcover : (⋃ i, (L i).space) = B0.space)
    (gamma : ∀ i, sphere (0 : Fin 2 → ℝ) 1 ≃ₜ (L i).space)
    (kN : ∀ i, (gamma i).f8)
    (hconn : IsConnected K0.space) (x : K0.space)
    [IsCyclic (Qj K0.space x)] [Nontrivial (Qj K0.space x)] :
    ∃ order : Bool ≃ β, ∃ A : m9 8 1 ≃ₜ K0.space,
      A.f8 ∧
      (∀ p : m9 8 1, depth 8 (p : ℝ × ℝ) = -1 ↔
        (A p : E) ∈ (L (order false)).space) ∧
      (∀ p : m9 8 1, depth 8 (p : ℝ × ℝ) = 1 ↔
        (A p : E) ∈ (L (order true)).space) ∧
      ∃ f : (ℝ × ℝ) → X0, e5 e f (m9 8 1) ∧
        ∀ p : m9 8 1, f p = g (A p) := by
  classical
  have hgS (z : K0.space) : g z ∈ S := by rw [← hH0 z]; exact (H0 z).property
  choose T hpT hcT hkT using fun z : K0.space => hlocal (g z) (hgS z)
  choose C hpC hcC hkC using fun z : K0.space =>
    he.f6L ⟨g z, he.closed.frontier_subset (hSN (hgS z))⟩
  let rtc : Option β → SimplicialComplex ℝ E := fun i => i.elim B0 L
  have hm0 (i : Option β) : rtc i ≤ K0 := by
    cases i with
    | none => exact dty
    | some i => exact (hLB i).trans dty
  obtain ⟨K, marks, hK, asp, hmarks, ac6⟩ :=
    abw.ab7N K0 hK0 T C hcT hcC hpT hpC
      rtc (fun i => hK0.subset (hm0 i))
      (fun i => SimplicialComplex.zV (hm0 i))
  let B := marks none
  let aia (i : β) := marks (some i)
  have hBK : B ≤ K := (hmarks none).1
  have hBs : B.space = B0.space := (hmarks none).2.1
  have hrK (i : β) : aia i ≤ K := (hmarks (some i)).1
  have hrs (i : β) : (aia i).space = (L i).space := (hmarks (some i)).2.1
  let H : K.space ≃ₜ S := (Homeomorph.setCongr asp.aaN).trans H0
  have hH (z : K.space) : (H z : X0) = g z := hH0 ⟨z, asp.aaN ▸ z.property⟩
  have hgi : InjOn g K.space := by
    intro a ha b hb hab
    have hh : H ⟨a, ha⟩ = H ⟨b, hb⟩ := Subtype.ext
      ((hH ⟨a, ha⟩).trans (hab.trans (hH ⟨b, hb⟩).symm))
    exact congrArg Subtype.val (H.injective hh)
  have hBM (z : E) (hz : z ∈ K.space) : g z ∈ M ↔ z ∈ B.space := by
    rw [hBs]
    exact f7A z (asp.aaN ▸ hz)
  have awY : ∀ p ∈ K.vertices, ∃ D : Qa X0 V3,
      MapsTo g (K.jZ p).space D.source ∧
      (K.jZ p).n9 (fun z => D (g z)) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ D.source, y ∈ S ↔ ell (D y) = 0) ∧ Disjoint D.source M) ∨
        ∃ (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          psi.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (∀ y ∈ D.source, y ∈ S ↔ ell (D y) = 0 ∧ 0 ≤ psi (D y)) ∧
          ∀ y ∈ D.source, y ∈ M ↔ psi (D y) = 0) := by
    intro p hp
    obtain ⟨q, hqT, hqTf, _, _⟩ := ac6 p hp
    exact ⟨T q, hqT, hqTf, hkT q⟩
  obtain ⟨hpure, aKZ, abz⟩ :=
    K.kfL B hK hBK
      (hmarks none).2.2 (nbo K B hK H g hH hBM awY)
  have cW : MapsTo g K.space (frontier N) := by
    intro z hz
    apply hSN
    rw [← hH ⟨z, hz⟩]
    exact (H ⟨z, hz⟩).property
  obtain ⟨number, sign, aBt, hcancel⟩ :=
    rtd e he.cover he.compatible K K
      le_rfl hK g N (by simpa only [asp.aaN] using abw.continuousOn) hgi cW
      (by
        intro p hp
        obtain ⟨q, _, _, hqC, hqCf⟩ := ac6 p hp
        refine ⟨C q, hcC q, hqC, hqCf, ?_⟩
        rcases hkC q with hi | ⟨ell, v, hv, _, hs⟩
        · exact Or.inl hi
        · exact Or.inr ⟨ell, v, hv, hs⟩)
  have hrf (s : Finset E) (hs : s ∈ K.faces) :
      s ∈ B.faces ↔ ∃ i, s ∈ (aia i).faces := by
    constructor
    · intro hsB
      obtain ⟨z, hz⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ (s : Set E))
        (Finset.coe_nonempty.mpr (B.nonempty_of_mem_faces hsB)).convexHull
      have hzB := B.convexHull_subset_space hsB (intrinsicInterior_subset hz)
      obtain ⟨i, hzi⟩ := mem_iUnion.mp (hcover.symm.subset (hBs.subset hzB))
      exact ⟨i, K.bNj (aia i) (hrK i) hs hz
        ((hrs i).symm.subset hzi)⟩
    · rintro ⟨i, hsi⟩
      apply K.bYR (aia i) B (hrK i) hBK _ hsi
      rw [hrs i, hBs]
      exact SimplicialComplex.zV (hLB i)
  let gamma' (i : β) := (gamma i).trans (Homeomorph.setCongr (hrs i).symm)
  have hg' (i : β) : (gamma' i).f8 :=
    (kN i).trans (Homeomorph.cD4 (hrs i).symm (L i)
      (hK0.subset ((hLB i).trans dty)) rfl)
  let xK : K.space := ⟨x, asp.aaN.symm ▸ x.property⟩
  have aE3 (U : Set E) (hU : U = K0.space) :
      IsCyclic (Qj U ⟨x, hU.symm ▸ x.property⟩) ∧
        Nontrivial (Qj U ⟨x, hU.symm ▸ x.property⟩) := by
    subst U
    exact ⟨inferInstance, inferInstance⟩
  let : IsCyclic (Qj K.space xK) := (aE3 K.space asp.aaN).1
  let : Nontrivial (Qj K.space xK) := (aE3 K.space asp.aaN).2
  obtain ⟨order, A, hA, ha, hb⟩ :=
    ab7Q K hK
      (by intro s hs; obtain ⟨t, ht, hst, htc⟩ := hpure s hs; exact ⟨t, ht, htc, hst⟩)
      (asp.aaN.symm ▸ hconn)
      (by
        intro v hv
        have hl := abz v hv
        rw [K.aYo] at hl
        convert! hl)
      aia hrK (by intro i j hij; simpa only [hrs] using hdis hij) gamma' hg'
      (by
        intro s hs hsc
        have hc : (K.aaQ s).vertices.ncard =
            {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard := by
          simpa only [hsc] using K.a7d s
        rw [← hc, aKZ s hs hsc, hrf s hs]
        by_cases h : ∃ i, s ∈ (aia i).faces <;> simp only [h, if_true, if_false])
      number aBt sign (by convert! hcancel) xK
  let A0 := A.trans (Homeomorph.setCongr asp.aaN)
  have hA0 : A0.f8 := hA.trans (Homeomorph.cD4 asp.aaN K hK rfl)
  refine ⟨order, A0, hA0, ?_, ?_, ?_⟩
  · intro p
    change depth 8 (p : ℝ × ℝ) = -1 ↔ (A p : E) ∈ (L (order false)).space
    simpa only [hrs] using ha p
  · intro p
    change depth 8 (p : ℝ × ℝ) = 1 ↔ (A p : E) ∈ (L (order true)).space
    simpa only [hrs] using hb p
  · obtain ⟨a, a3w, haa⟩ := hA0
    have aFg : MapsTo a (m9 8 1) K0.space := by
      intro y hy
      rw [← haa ⟨y, hy⟩]
      exact (A0 ⟨y, hy⟩).property
    obtain ⟨P, hP, hPs, hPa⟩ := a3w
    refine ⟨g ∘ a, ?_, fun p => congrArg g (haa p).symm⟩
    rw [← hPs]
    exact abw.afH P hP ⟨P, hP, rfl, hPa⟩
      (by simpa only [hPs] using aFg)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
open Classical in
theorem mLs
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (K B : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hBK : B ≤ K)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
        if s ∈ B.faces then 1 else 2)
    (bYG : asa B.space) (bu2 : B.space.Nonempty)
    [SimplyConnectedSpace K.space] :
    c8 (ℝ × ℝ) K.space B.space := by
  classical
  obtain ⟨m, L, gamma, hL, hdis, hcover, q7⟩ :=
    B.rru (hK.subset hBK) bYG
  obtain ⟨z, hz⟩ := bu2
  have fTT : z ∈ ⋃ i, (L i).space := hcover.symm ▸ hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp fTT
  have hinc := dO.Annuli.cVz (L i) (hL i).2.1 (gamma i) (hL i).2.2
  obtain ⟨s, hs, _⟩ := SimplicialComplex.mem_space_iff.mp hi
  obtain ⟨t, ht, htc, _⟩ := hinc.2.1 s hs
  have htB : t ∈ B.faces := (hL i).1 ht
  have fq : ∃ t ∈ K.faces, t.card = 2 ∧
      {u : Finset E | u ∈ K.faces ∧ u.card = 3 ∧ t ⊆ u}.ncard = 1 := by
    refine ⟨t, hBK htB, htc, ?_⟩
    simpa only [if_pos htB] using k9 t (hBK htB) htc
  have hcount := acr.rpu
    K hK hpure (fun t ht htc => by rw [k9 t ht htc]; split_ifs <;> omega)
    abz fq
  have hconn : IsConnected K.space := isConnected_iff_connectedSpace.mpr inferInstance
  have hle := K.f9H
    hK hpure hconn abz L (fun j => (hL j).1.trans hBK)
    hdis gamma (fun j => (hL j).2.2)
    (fun t ht htc => by simpa only [← q7] using k9 t ht htc)
  have hm : m = 1 := by
    simp only [Nat.card_fin, hcount] at hle
    have := i.isLt
    omega
  have cL3 (j : Fin m) : j = i := by
    apply Fin.ext
    have := j.isLt
    have := i.isLt
    omega
  have hLi : (L i).space = B.space := by
    rw [← hcover]
    ext y
    simp only [mem_iUnion]
    exact ⟨fun h => ⟨i, h⟩, fun ⟨j, hj⟩ => cL3 j ▸ hj⟩
  have n8 (t : Finset E) : t ∈ B.faces ↔ t ∈ (L i).faces := by
    rw [q7]
    exact ⟨fun ⟨j, hj⟩ => cL3 j ▸ hj, fun h => ⟨i, h⟩⟩
  have hball := dO.Annuli.iTG
    K (L i) hK hpure abz hconn hcount ((hL i).1.trans hBK)
    (gamma i) (hL i).2.2
    (fun t ht htc => by simpa only [n8] using k9 t ht htc)
  rwa [hLi] at hball
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry amA
namespace PoincareMT.aY.acr
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
local notation "Q2" => sphere (0 : Fin 2 → ℝ) 1
open Classical in
theorem abZM
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (phi : C(H, H)) (theta : C) (F0 : (ContinuousMap.id H).HomotopyRel phi B)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (aHC : K.space ≃ₜ v7 phi theta)
    (F : X → E) (hFc : Continuous F)
    (hHF : ∀ x : v7 phi theta, (aHC.symm x : E) = F x)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (J : Bool → SimplicialComplex ℝ E) (hJK : ∀ side, J side ≤ K)
    (gamma : ∀ side, Q2 ≃ₜ (J side).space) (kN : ∀ side, (gamma side).f8)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
        if ∃ side, s ∈ (J side).faces then 1 else 2)
    (delta : ∀ side, C ≃ₜ (J side).space)
    (hdelta : ∀ side c, (delta side c : E) = F (aU9 phi theta F0
      (aQb side) (beK side) c : X))
    (hinj : ∀ x : v7 phi theta, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(v7 phi theta, X)) x))
    {U : Set (v7 phi theta)} (hU : IsOpen U)
    (collar : (↥(v7 phi theta ∩ frontier R) × Ico (0 : ℝ) 1) ≃ₜ U)
    (hbase : ∀ x, (collar (aeM x) : v7 phi theta) =
      Set.inclusion inter_subset_left x) :
    ∃ (D : K.lJ.pZ.ConnectedComponent)
      (hJD : ∀ side, J side ≤ K.abX D),
      (K.abX D).faces.Finite ∧
      (∀ s ∈ (K.abX D).faces,
        ∃ t ∈ (K.abX D).faces, t.card = 3 ∧ s ⊆ t) ∧
      (∀ v ∈ (K.abX D).vertices,
        IsConnected ((K.abX D).link v).space) ∧
      IsPathConnected (K.abX D).space ∧
      (∀ s ∈ (K.abX D).faces, s.card = 2 →
        {t : Finset E | t ∈ (K.abX D).faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
          if ∃ side, s ∈ (J side).faces then 1 else 2) ∧
      ∀ side, Function.Bijective (FundamentalGroup.map
        (ContinuousMap.inclusion (SimplicialComplex.zV (hJD side))) (delta side 0)) ∧
        ∀ x : (J side).space,
          ∃ c : Qa ((J side).space × Ico (0 : ℝ) 1) (K.abX D).space,
            aeM x ∈ c.source ∧ ∀ a, aeM a ∈ c.source →
              c (aeM a) = Set.inclusion (SimplicialComplex.zV (hJD side)) a := by
  have hconn (side : Bool) : IsConnected (J side).space :=
    (dO.Annuli.cVz (J side) (hK.subset (hJK side))
      (gamma side) (kN side)).2.2.1
  obtain ⟨r, hr, hmem⟩ := dO.Annuli.kjW K hK J hJK hconn
  have hp (D : K.lJ.pZ.ConnectedComponent) :
      ∀ s ∈ (K.abX D).faces,
        ∃ t ∈ (K.abX D).faces, t.card = 3 ∧ s ⊆ t := by
    intro s hs
    obtain ⟨t, ht, htc, hst⟩ := hpure s hs.1
    exact ⟨t, K.cc8 D hs ht hst, htc, hst⟩
  have hl (D : K.lJ.pZ.ConnectedComponent) :
      ∀ v ∈ (K.abX D).vertices,
        IsConnected ((K.abX D).link v).space := by
    intro v hv
    rw [← SimplicialComplex.aYo,
      K.cVQ D hv, SimplicialComplex.aYo]
    exact abz v (K.aqj D hv)
  have aap : r false = r true := by
    by_contra hne
    have af9 (s : Finset E) (hs : s ∈ (K.abX (r false)).faces) :
        (∃ side, s ∈ (J side).faces) ↔ s ∈ (J false).faces := by
      rw [hmem (r false) s hs]
      constructor
      · rintro ⟨⟨side, kH⟩, hs⟩
        cases side
        · exact hs
        · exact False.elim (hne kH.symm)
      · intro hs
        exact ⟨⟨false, rfl⟩, hs⟩
    obtain ⟨hbij, hlocal⟩ := rpB phi theta F0 K (J false) hK
      aHC F hFc hHF (r false) (hr false) (aQb false)
      (beK false) (delta false) (hdelta false) hinj hU collar hbase
    apply abZN (K.abX (r false)) (J false)
      (hK.subset (K.aqj _)) (hp _) (hl _)
      (K.bD4 _) (hr false)
      (gamma false) (kN false) ?_ (delta false) hbij hlocal
    intro s hs hsc
    rw [K.cEA (r false) hs 3, k9 s hs.1 hsc]
    simp only [af9 s hs]
  have hJD (side : Bool) : J side ≤ K.abX (r false) := by
    cases side
    · exact hr false
    · simpa only [aap] using hr true
  refine ⟨r false, hJD, hK.subset (K.aqj _), hp _, hl _,
    K.bD4 _, ?_, ?_⟩
  · intro s hs hsc
    rw [K.cEA (r false) hs 3]
    exact k9 s hs.1 hsc
  · intro side
    obtain ⟨hbij, hlocal⟩ := rpB phi theta F0 K (J side) hK
      aHC F hFc hHF (r false) (hJD side) (aQb side)
      (beK side) (delta side) (hdelta side) hinj hU collar hbase
    refine ⟨?_, hlocal⟩
    rw [FundamentalGroup.map_comp] at hbij
    exact (Function.Bijective.of_comp_iff _ ((delta side).bjn 0).bijective).mp hbij
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
local notation "Q2" => sphere (0 : V2) 1
theorem abZK
    {α β E : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E]
    {e : α → Qa X V3}
    {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (theta : C) (F0 : (ContinuousMap.id H).HomotopyRel phi B)
    (F : X → E) (hFc : Continuous F)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hFi : InjOn F (v7 phi theta))
    (A : SimplicialComplex ℝ E) (hA : A.faces.Finite)
    (hAs : A.space = F '' (v7 phi theta ∩ frontier R)) :
    ∃ J : Bool → SimplicialComplex ℝ E,
      (∀ side, J side ≤ A ∧ (J side).faces.Finite) ∧
      Pairwise (fun a b => Disjoint (J a).space (J b).space) ∧
      (⋃ side, (J side).space) = A.space ∧
      (∀ s, s ∈ A.faces ↔ ∃ side, s ∈ (J side).faces) ∧
      (∀ side, (J side).space = Set.range
        (fun z : cp4 phi theta F0 (aQb side) => F (z.val : X))) ∧
      ∃ (j : ∀ side, Q2 ≃ₜ cp4 phi theta F0 (aQb side))
        (gamma : ∀ side, Q2 ≃ₜ (J side).space),
        (∀ side, (gamma side).f8 ∧ (gamma side).symm.f8) ∧
        ∀ side x, (gamma side x : E) = F ((j side x).val : X) := by
  classical
  let S := v7 phi theta ∩ frontier R
  have hS : IsCompact S := (b3K phi theta).inter_right isClosed_frontier
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let f : S → A.space := fun x => ⟨F x, hAs.symm ▸ mem_image_of_mem F x.property⟩
  have hf : Continuous f := (hFc.comp continuous_subtype_val).subtype_mk _
  have hfi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (hFi x.property.1 y.property.1 (congrArg Subtype.val h))
  have hfs : Function.Surjective f := by
    intro y
    obtain ⟨x, hx, hxy⟩ := hAs.subset y.property
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let cdu : S ≃ₜ A.space := hf.isClosedEmbedding hfi |>.isEmbedding.toHomeomorphOfSurjective hfs
  have aRy (x : S) : (cdu x : E) = F x := rfl
  obtain ⟨J, hJA, hdis, hcover, q7, delta, hdelta⟩ :=
    abZw phi theta F0 A hA cdu
  have hJs (side : Bool) : (J side).space = Set.range
      (fun z : cp4 phi theta F0 (aQb side) => F (z.val : X)) := by
    ext y
    constructor
    · intro hy
      obtain ⟨c, hc⟩ := (delta side).surjective ⟨y, hy⟩
      refine ⟨eEl phi theta F0 (aQb side)
        (beK side) c, ?_⟩
      exact ((hdelta side c).trans (aRy _)).symm.trans (congrArg Subtype.val hc)
    · rintro ⟨z, rfl⟩
      obtain ⟨c, rfl⟩ := (eEl phi theta F0
        (aQb side) (beK side)).surjective z
      have hv := (hdelta side c).trans (aRy _)
      dsimp only
      rw [← hv]
      exact (delta side c).property
  have hg (side : Bool) :
      ∃ (j : Q2 ≃ₜ cp4 phi theta F0 (aQb side))
        (gamma : Q2 ≃ₜ (J side).space), gamma.f8 ∧ gamma.symm.f8 ∧
        ∀ x, (gamma x : E) = F ((j x).val : X) := by
    obtain ⟨j, gamma, kN, _, hval⟩ :=
      abZS hd phi jw theta F0
        (aQb side) (beK side) F hF hFi
    let gamma' := gamma.trans (Homeomorph.setCongr (hJs side).symm)
    have dk8 : gamma'.f8 := by
      obtain ⟨g, hg, hgv⟩ := kN
      exact ⟨g, hg, hgv⟩
    exact ⟨j, gamma', dk8, dk8.symm, hval⟩
  choose j gamma kN abZT hval using hg
  refine ⟨J, ?_, hdis, hcover, q7, hJs, j, gamma,
    fun side => ⟨kN side, abZT side⟩, hval⟩
  intro side
  exact ⟨hJA side, hA.subset (hJA side)⟩
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
open Set Metric Geometry AbstractSimplicialComplex
open PoincareMT.aY
open Poincare.Topology.Orientation.ProjectivePlane
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY
theorem rAF
    {X : Type} [Qb X] [T2Space X] [LocallyCompactSpace X]
    (O : aqA X) {ι : Type*}
    (e : ι → Qa X (Fin 3 → ℝ))
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz (Fin 3 → ℝ)) :
    ∃ label : ∀ i, LocallyConstant (e i).source buv,
      ∀ i j (x : X) (hi : x ∈ (e i).source) (hj : x ∈ (e j).source),
        (label j ⟨x, hj⟩).val =
          a8o e he i j ⟨x, hi, hj⟩ * (label i ⟨x, hi⟩).val := by
  let a : (Fin 3 → ℝ) ≃ᴬ[ℝ] E3 :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousAffineEquiv
  let q (i : ι) := (e i).transHomeomorph a.toHomeomorph
  have hq := gcZ e he a
  obtain ⟨label, agN⟩ := iZZ
    O bTC q hq
  refine ⟨label, ?_⟩
  intro i j x hi hj
  have h := agN i j x hi hj
  rw [iZ0 e he a i j ⟨x, hi, hj⟩] at h
  exact h
end PoincareMT.aY
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem bY0.ks1
    {X ι : Type} [Qb X]
    {e : ι → Qa X V3}
    {S : SimplicialComplex ℝ (V1 × V2)} {f : (V1 × V2) → X}
    {r : X → ℝ} {C R : Set X} {st : Stage e S f r C}
    (N : bY0 st R) (O : aqA st.Carrier) :
    ∃ (number : (N.sample → ℝ × V3) → ℕ)
      (sign : Finset (N.sample → ℝ × V3) → ZMod 2),
      InjOn number N.boundary.vertices ∧
      ∀ t ∈ N.boundary.faces, t.card = 3 →
        ∀ u ∈ N.boundary.faces, u.card = 3 → t ≠ u →
          ∀ s : Finset (N.sample → ℝ × V3), s.card = 2 → s ⊆ t → s ⊆ u →
            (sign t + aqM number t s) +
              (sign u + aqM number u s) = 1 := by
  classical
  let E := N.sample → ℝ × V3
  let g : E → st.Carrier := fun z => N.inverse z
  have hgi : InjOn g N.complex.space := by
    intro x hx y hy hxy
    have h : N.homeomorph.symm ⟨x, hx⟩ = N.homeomorph.symm ⟨y, hy⟩ :=
      Subtype.ext ((N.aU4 ⟨x, hx⟩).symm.trans
        (hxy.trans (N.aU4 ⟨y, hy⟩)))
    exact congrArg Subtype.val (N.homeomorph.symm.injective h)
  have hg : ContinuousOn g N.boundary.space :=
    N.bbs.continuousOn.mono (SimplicialComplex.zV N.boundary_le)
  have cW : MapsTo g N.boundary.space (frontier N.region) := by
    intro z hz
    apply (bUK N.homeomorph N.graph N.inverse
      N.bnB N.aU4 N.domain.closed.frontier_subset
      ⟨z, SimplicialComplex.zV N.boundary_le hz⟩).mpr
    exact N.bM0 ▸ hz
  let charts := {D : Qa st.Carrier V3 |
    ∀ i, (st.charts i).symm.trans D ∈ jz V3}
  let q : charts → Qa st.Carrier V3 := Subtype.val
  have hq : ∀ H D, (q H).symm.trans (q D) ∈ jz V3 :=
    fun H D => e1u st.charts st.cover st.compatible
      H D H.property D.property
  obtain ⟨label, agN⟩ := rAF O q hq
  let pull (H : charts) : C({z : N.boundary.space | g z ∈ H.val.source}, H.val.source) :=
    ⟨fun z => ⟨g z.val, z.property⟩,
      (hg.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        (fun z => z.val.property)).subtype_mk _⟩
  let labels (H : charts) := LocallyConstant.comap (pull H) (label H)
  have ac6 : ∀ p ∈ N.complex.vertices, ∃ D : Qa st.Carrier V3,
      (∀ i, (st.charts i).symm.trans D ∈ jz V3) ∧
      MapsTo g (N.complex.jZ p).space D.source ∧
      (N.complex.jZ p).n9 (D ∘ g) ∧
      (D.source ⊆ N.region ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (n : V3),
        ell.contLinear n = 1 ∧ ∀ y ∈ D.source, y ∈ N.region ↔ 0 ≤ ell (D y)) := by
    intro p hp
    obtain ⟨D, hD, lV, bG5, hreg⟩ := N.stars p hp
    exact ⟨D, lV, hD, bG5, hreg⟩
  obtain ⟨number, sign, hsign⟩ :=
    fvq st.charts N.complex N.boundary
      N.boundary_le (N.finite.subset N.boundary_le) g N.region hgi cW ac6
      hq labels (fun H D z hH hD => agN H D (g z) hH hD)
  exact dO.gUq N.boundary number sign hsign
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
open PoincareMT.aY PoincareMT.aY.dO
open PreAbstractSimplicialComplex.afK
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
variable {M ι : Type} [Qb M]
  {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ (V1 × V2)} {g : (V1 × V2) → M}
  {r : M → ℝ} {C R : Set M} {st : Stage e S g r C}
structure bw9 (st : Stage e S g r C) (R : Set M) (F : Bool → Set M) where
  model : bY0 st R
  aia : Bool → SimplicialComplex ℝ (model.sample → ℝ × V3)
  mark : SimplicialComplex ℝ (model.sample → ℝ × V3)
  mTE : mark ≤ model.boundary
  cV3 : mark.faces = (aia false).faces ∪ (aia true).faces
  e2M : ∀ s ∈ model.complex.faces,
    (∀ v ∈ s, v ∈ mark.vertices) → s ∈ mark.faces
  bwS : ∀ b, aia b ≤ model.boundary
  disjoint : Disjoint (aia false).space (aia true).space
  parametrization : ∀ b, Q2 ≃ₜ (aia b).space
  gUG : ∀ b, (parametrization b).f8
  essential : ∀ b, ¬ (model.originalProjection.comp
    ((ContinuousMap.inclusion (SimplicialComplex.zV (bwS b))).comp
      (parametrization b : C(Q2, (aia b).space)))).Nullhomotopic
  marked : ∀ (b : Bool) (u : Q2),
    (model.originalProjection ⟨parametrization b u,
      SimplicialComplex.zV (bwS b) (parametrization b u).property⟩ : M) ∈ F b
theorem bY0.aciU
    (N : bY0 st R)
    (hsource : S.space = afx.source)
    (cW : ∀ u : Q2, g (afx.endpoint false, u) ∈ frontier R)
    (yP : ∀ (Y : Type) [Qb Y] [T2Space Y] [ConnectedSpace Y]
      (p : Y → st.Carrier), IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) →
      ∀ negative : C(Q2, Y),
        (∀ u, p (negative u) = st.af8 (afx.endpoint false, u)) → False)
    (a : Bool → V2 → (N.sample → ℝ × V3))
    (gamma : Bool → C(Q2, N.boundary.space))
    (a3w : ∀ b, fF (a b) Q2)
    (hai : ∀ b, InjOn (a b) Q2)
    (kN : ∀ (b : Bool) (u : Q2), (gamma b u : N.sample → ℝ × V3) = a b u)
    (hnon : ∀ b, ¬ (N.originalProjection.comp (gamma b)).Nullhomotopic)
    (hdis : Disjoint (a false '' Q2) (a true '' Q2))
    (F : Bool → Set M)
    (hmark : ∀ (b : Bool) (u : Q2), (N.originalProjection (gamma b u) : M) ∈ F b) :
    Nonempty (bw9 st R F) := by
  classical
  have haB (b : Bool) : MapsTo (a b) Q2 N.boundary.space := by
    intro u hu
    rw [← kN b ⟨u, hu⟩]
    exact (gamma b ⟨u, hu⟩).property
  obtain ⟨K, B, U, Q, n, P, delta, hK, hKN, hBK, hBs, dI0,
      hUB, e02, hUs, eMo, bQP, hQ⟩ :=
    N.complex.q4W N.boundary N.finite N.boundary_le
      a a3w hai haB hdis
  let J : N.region ≃ₜ K.space :=
    N.homeomorph.trans (Homeomorph.setCongr hKN.aaN.symm)
  have hJ (x : N.region) : (J x : N.sample → ℝ × V3) = N.graph x := N.bnB x
  have hInv (z : K.space) : (N.inverse z : st.Carrier) = (J.symm z : st.Carrier) :=
    N.aU4 ⟨z, hKN.aaN.subset z.property⟩
  have fq : B.space = N.graph '' frontier N.region := hBs.trans N.bM0
  have ac6 : ∀ p ∈ K.vertices, ∃ T : Qa st.Carrier V3,
      MapsTo (fun z ↦ (N.inverse z : st.Carrier)) (K.jZ p).space T.source ∧
      (∀ i, (st.charts i).symm.trans T ∈ jz V3) ∧
      (K.jZ p).n9 (fun z ↦ T (N.inverse z)) ∧
      (T.source ⊆ N.region ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ T.source, y ∈ N.region ↔ 0 ≤ ell (T y)) := by
    intro p hp
    obtain ⟨v, hv, hsub, bG5⟩ := hKN.mTD (F := V3) N.finite hp
    obtain ⟨T, hT, lV, hPL, hreg⟩ := N.stars v hv
    exact ⟨T, hT.mono_left hsub, lV, bG5 _ hPL, hreg⟩
  let : Fintype K.vertices := (K.asy hK).fintype
  let : Fintype B.vertices := (B.asy (hK.subset hBK)).fintype
  have hQK (b : Bool) : Q b ≤ K := (hQ b).2.1.trans hBK
  let : Fintype (Q false).vertices :=
    ((Q false).asy (hK.subset (hQK false))).fintype
  have hrank : Module.finrank (ZMod 2)
      (LinearMap.ker (ak5 K.lJ.toPreAbstractSimplicialComplex)) ≤
      Module.finrank (ZMod 2)
        (LinearMap.range (apR K.lJ.toPreAbstractSimplicialComplex)) + 1 := by
    apply rw3
      K.lJ.toPreAbstractSimplicialComplex
      K.lJ.singleton_mem N.ayI
      st.deformation (fun x ↦ st.ci6.subset (mem_range_self x))
      N.deformation (fun x ↦ N.ci6.subset (mem_range_self x))
      (K.buq.trans J.symm)
      (st.aRB hsource false)
      (fun u ↦ st.fvw hsource false (mem_range_self u)) yP
  let u0 : Q2 := acZ 0
  have hu0 : (afx.endpoint false, (u0 : V2)) ∈ S.space :=
    hsource.symm.subset ⟨sphere_subset_closedBall
      (afx.aOb false), u0.property⟩
  have ehU := st.ki5
    N.compact.isClosed N.ayI N.fvz hu0 (cW u0)
    N.endpoint N.deformation N.ci6 K hK B hBK dI0 J N.graph N.inverse
    hJ hInv fq (by
      intro p hp
      obtain ⟨T, hT, _, hPL, hreg⟩ := ac6 p hp
      exact ⟨T, hT, hPL, hreg⟩) hrank
  let model : bY0 st R := {
    N with
    complex := K
    boundary := B
    finite := hK
    boundary_le := hBK
    ki3 := dI0
    image := hKN.aaN.trans N.image
    bM0 := fq
    homeomorph := J
    bnB := hJ
    aU4 := hInv
    bbs := hKN.aaN.symm ▸ N.bbs
    stars := ac6
    ki4 := hrank
    gUF := ehU }
  have r8 (b : Bool) (u : Q2) :
      model.originalProjection ⟨delta b u,
        SimplicialComplex.zV (hQ b).2.1 (delta b u).property⟩ =
        N.originalProjection (gamma b u) := by
    apply Subtype.ext
    change st.projection (J.symm _) = st.projection (N.homeomorph.symm _)
    apply congrArg st.projection
    apply congrArg Subtype.val
    apply N.homeomorph.injective
    apply Subtype.ext
    have hv := J.apply_symm_apply ⟨delta b u,
      SimplicialComplex.zV ((hQ b).2.1.trans hBK) (delta b u).property⟩
    have hv' := congrArg (fun x : K.space ↦ (x : N.sample → ℝ × V3)) hv
    change (N.homeomorph (J.symm _) : N.sample → ℝ × V3) = _ at hv'
    rw [hv']
    rw [N.homeomorph.apply_symm_apply]
    exact ((hQ b).2.2.2.2.2.2.2.2.2 u).trans (kN b u).symm
  refine ⟨{
    model := model
    aia := Q
    mark := U
    mTE := hUB
    cV3 := e02
    e2M := eMo
    bwS := fun b ↦ (hQ b).2.1
    disjoint := bQP
    parametrization := delta
    gUG := fun b ↦ (hQ b).2.2.2.2.2.2.2.1
    essential := ?_
    marked := ?_ }⟩
  · intro b hn
    have heq : model.originalProjection.comp
        ((ContinuousMap.inclusion (SimplicialComplex.zV (hQ b).2.1)).comp
          (delta b : C(Q2, (Q b).space))) = N.originalProjection.comp (gamma b) :=
      ContinuousMap.ext (r8 b)
    exact hnon b (heq ▸ hn)
  · intro b u
    rw [r8]
    exact hmark b u
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ Topology
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "Cyl" => Set.prod Q (Icc (-1 : ℝ) 1)
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
theorem acyu
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X] [T2Space X]
    (e : ι → Qa X E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    {R : Set X} (period : Circle ≃ₜ Q)
    {l d : ℝ} (hd : 0 < d) (oT : 4 * d < l)
    (A : Fin 2 → Set P2) (B : ∀ k, azb l d (A k)) (j : Fin 2)
    (hA : ∀ k, A k ⊆ {p : P2 | -1 < depth 8 p ∧ depth 8 p < 1})
    (aZe : aeD 8 1 ⊆ (B j).outer.inside)
    (ate : closure (B j.rev).outer.inside ⊆
      {p : P2 | -1 < depth 8 p ∧ depth 8 p < 1})
    (f₀ : P2 → X) (hf₀ : e5 e f₀ Ann)
    (hfR : MapsTo f₀ Ann R)
    (rim : C(Q, R))
    (lW : ∀ u : Q, f₀ (ab3 false (period.symm u)) = (rim u : X))
    (τ : (P2 × ℝ) → X) (hτ : e5 e τ (aeU l d))
    (hτR : MapsTo τ (aeU l d) R)
    (abD : ∀ z ∈ aeU l d, ∀ w ∈ aeU l d,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : Qi (4 * l)) = (w.2 : Qi (4 * l)))
    (hvalue : ∀ (k : Fin 2) (t : ℝ) (_ht : t ∈ Icc 0 (4 * l)) (u : Icc (-d) d),
      f₀ ((B k).chart ⟨aen l (by linarith) ((t : Qi (4 * l)), u),
        ax1 hd oT _ u⟩) = τ (a05 k u, t)) :
    rim.Nullhomotopic := by
  obtain ⟨oa, _, hoa, _, ho0, ho1, _⟩ := kja
    (B j) (hA j) aZe (by norm_num) (by norm_num)
  obtain ⟨C₀, hC₀, kgp⟩ := egG
  let O := aeD 8 (-1) \ (B j).outer.inside
  let outer : Cyl ≃ₜ O := C₀.symm.trans oa
  have o9 : outer.f8 := hC₀.symm.trans hoa
  have hOU : O ⊆ Ann := fun x hx ↦
    ((ki9 (B j) (hA j) aZe).1 x hx).1
  have ju (x : Cyl) : x.val.2 = depth 8 (C₀.symm x : P2) := by
    simpa only [C₀.apply_symm_apply] using kgp (C₀.symm x)
  have mVp (x : Cyl) : x.val.2 = -1 ↔ depth 8 (outer x : P2) = -1 := by
    rw [ju]
    exact ho0 (C₀.symm x)
  have kS := (gUI (B j) (hA j)).1
  have hOA (x : Cyl) : (outer x : P2) ∈ A j ↔ x.val.2 = 1 := by
    rw [ju]
    exact (show (outer x : P2) ∈ A j ↔ (outer x : P2) ∈ (B j).outer.boundary ℝ from
      ⟨fun hx ↦ kS.subset ⟨hx, (outer x).property⟩,
        fun hx ↦ (kS.symm.subset hx).1⟩).trans (ho1 (C₀.symm x)).symm
  obtain ⟨H, hH, hH0, hH1⟩ := mT1
    (L := l) hd (by linarith)
  let collar := H.trans (B j).chart
  have ad6 : collar.f8 := hH.trans (B j).bwT
  have hAO (x : Cyl) : (collar x : P2) ∈ O ↔ x.val.2 = -1 := by
    exact (show (collar x : P2) ∈ O ↔ (collar x : P2) ∈ (B j).outer.boundary ℝ from
      ⟨fun hx ↦ kS.subset ⟨(collar x).property, hx⟩,
        fun hx ↦ (kS.symm.subset hx).2⟩).trans
          (((B j).dug (H x)).trans (hH0 x).symm)
  obtain ⟨q, _, hq⟩ := iS0 outer collar o9 ad6 hOA hAO
  obtain ⟨a, _, ha, aM5, _, ha0, ha1⟩ := iSO
    e lV hd oT (b := d / 2) (by linarith) (by linarith)
    A (fun k ↦ (B k).chart) f₀ τ hτ abD hvalue j
  have haR : MapsTo a (m9 l d) R := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := aM5 (mem_image_of_mem a hx)
    exact hzx ▸ hτR hz
  let F₀ : C(Cyl, R) := ⟨fun x ↦ ⟨f₀ (outer x), hfR (hOU (outer x).property)⟩,
    ((hf₀.continuousOn.mono hOU).domRestrict.comp outer.continuous).subtype_mk _⟩
  let F₁ : C(Cyl, R) := ⟨fun x ↦ ⟨a (H x), haR (H x).property⟩,
    (ha.continuousOn.domRestrict.comp H.continuous).subtype_mk _⟩
  have ajN (u : Q) : F₀ (bnD u 1) =
      F₁ (bnD (q u) 0) := by
    apply Subtype.ext
    change f₀ (outer _) = a (H _)
    rw [ha0 _ ((hH0 _).mp (by norm_num [bnD]))]
    apply congrArg f₀
    convert (hq u).symm using 1 <;> norm_num [bnD, collar]
  let ddp := closure (B j.rev).inner.inside
  have bqY : ddp ⊆ Ann := fun x hx ↦ arO.mpr
    ⟨(ate (subset_closure ((B j.rev).nested hx))).1.le,
      (ate (subset_closure ((B j.rev).nested hx))).2.le⟩
  let cap : C(ddp, R) := ⟨fun x ↦ ⟨f₀ x, hfR (bqY x.property)⟩,
    (hf₀.continuousOn.mono bqY).domRestrict.subtype_mk _⟩
  have mVq (u : Q) : ((B j.rev).chart (H (bnD (q u) 1)) : P2) ∈ ddp := by
    have hh := ((B j.rev).beE (H (bnD (q u) 1))).mpr
      ((hH1 _).mp (by norm_num [bnD]))
    have hh' := ((B j.rev).inner.bJb
      (B j.rev).aGu (B j.rev).aGv).symm ▸ hh
    simpa only [closure_closure] using hh'.1
  let aAh : C(Q, ddp) := ⟨fun u ↦
    ⟨(B j.rev).chart (H (bnD (q u) 1)), mVq u⟩,
    (continuous_subtype_val.comp ((B j.rev).chart.continuous.comp
      (H.continuous.comp (e27.comp
        (continuous_const.prodMk q.continuous))))).subtype_mk _⟩
  have hcap (u : Q) : F₁ (bnD (q u) 1) = cap (aAh u) :=
    Subtype.ext (ha1 (H (bnD (q u) 1))
      ((hH1 _).mp (by norm_num [bnD])))
  have aag := q6z
    ((B j.rev).inner.aK1
      (B j.rev).aGu (B j.rev).aGv)
    F₀ F₁ q ajN cap aAh hcap
  have kjw (u : Q) : (ab3 false (period.symm u) : P2) ∈ O := by
    have hh : depth 8 (ab3 false (period.symm u) : P2) = -1 :=
      bcZ false (period.symm u)
    refine ⟨(a0d 8 (-1) _).mpr hh.ge, ?_⟩
    intro hin
    have hlt := (bgn 8 (-1) _).mp
      ((ehW (B j) (hA j)).2.2.1 (subset_closure hin))
    linarith
  let i2M : C(Q, O) := ⟨fun u ↦ ⟨ab3 false (period.symm u), kjw u⟩,
    ((continuous_subtype_val.comp (b3t false)).comp
      period.symm.continuous).subtype_mk _⟩
  let p : C(Q, Q) := ⟨fun u ↦ ⟨(outer.symm (i2M u)).val.1, (outer.symm (i2M u)).property.1⟩,
    (continuous_fst.comp (continuous_subtype_val.comp
      (outer.symm.continuous.comp i2M.continuous))).subtype_mk _⟩
  have hp (u : Q) : bnD (p u) 0 = outer.symm (i2M u) := by
    have hh := (mVp (outer.symm (i2M u))).mpr (by
      rw [outer.apply_symm_apply]
      exact bcZ false (period.symm u))
    apply Subtype.ext
    exact Prod.ext rfl (by simpa [bnD] using hh.symm)
  have hn := aag.comp_left p
  have heq : (⟨fun u ↦ F₀ (bnD u 0),
      F₀.continuous.comp (e27.comp
        (continuous_const.prodMk continuous_id))⟩ : C(Q, R)).comp p = rim := by
    ext u
    change f₀ (outer (bnD (p u) 0)) = (rim u : X)
    rw [hp, outer.apply_symm_apply]
    exact lW u
  exact heq ▸ hn
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => wZ.m9 8 1
local notation "Rim" => Set.ofPred (fun z : P2 => wZ.depth 8 z = -1 ∨
  wZ.depth 8 z = 1)
variable {U M ι : Type*} [Qc U] [Qd ℝ U]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K₀ A₀ : SimplicialComplex ℝ P2} {j : P2 → t.Carrier} {R wS : Set M}
theorem aLz.acxz
    (D : aLz step K₀ A₀ j R wS)
    (aq5 : D.K.space = Ann) (bgg : A₀.space = Rim)
    (he : PoincareMT.aY.j3 e R) (hF : wS ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' wS))
    (a b : Ann) (hab : a ≠ b) (bG7 : (a : P2) ∈ Rim)
    (hpair : D.projected a = D.projected b)
    {W : Set s.Carrier} (amu : IsOpen W) (haW : D.projected a ∈ W)
    (hW : W ∩ ((fun z : P2 × P2 => D.projected z.1) '' D.bnM) ⊆ {D.projected a})
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : bbC step D.endpoint R wS a b W ε)
      (Small : Set t.Carrier),
      IsCompact Small ∧ IsCompact (Small ∪ N.ambient 1 '' Small) ∧
      Small ∪ N.ambient 1 '' Small ⊆ (step.projection ∘ step.inclusion) ⁻¹' W ∧
      D.projected a ∈ (step.projection ∘ step.inclusion) '' Small ∧
      (∀ u, EqOn (N.ambient u) id (D.endpoint '' D.K.space \ Small)) ∧
      ∀ x y : D.K.space, x ≠ y →
        (step.projection ∘ step.inclusion) (N.ambient 1 (D.endpoint x)) =
          (step.projection ∘ step.inclusion) (N.ambient 1 (D.endpoint y)) →
        (step.projection ∘ step.inclusion) (N.ambient 1 (D.endpoint x)) ∈
          (step.projection ∘ step.inclusion) '' (Small ∪ N.ambient 1 '' Small) →
        ∃ B : b3w s.charts (step.projection ∘ step.inclusion)
          (N.ambient 1 ∘ D.endpoint) D.K.space (s.projection ⁻¹' R) x y,
          B.chart.source ⊆ W := by
  have hj : e5 t.charts D.endpoint Ann :=
    aq5 ▸ (D.states D.length).bnz
  have hemb : IsEmbedding (fun x : Ann => D.endpoint x) :=
    (D.states D.length).embedding.comp (Homeomorph.setCongr aq5.symm).isEmbedding
  have wD : MapsTo D.endpoint Ann (t.projection ⁻¹' R) := by
    rw [← aq5]
    exact (D.states D.length).region
  have kZ (x : Ann) : D.endpoint x ∈ frontier (t.projection ⁻¹' R) ↔
      wZ.depth 8 (x : P2) = -1 ∨ wZ.depth 8 (x : P2) = 1 := by
    have h := (D.states D.length).proper x (aq5.symm.subset x.property)
    change D.endpoint x ∈ frontier (t.projection ⁻¹' R) ↔ (x : P2) ∈ A₀.space at h
    rw [bgg] at h
    exact h
  have hmark : MapsTo D.endpoint Rim (t.projection ⁻¹' wS) := by
    rw [← bgg]
    exact (D.states D.length).mark
  obtain ⟨N⟩ := step.acxU he hF hopen
    D.K D.a9B aq5 hj hemb wD kZ hmark a b hab bG7
    hpair amu haW ε hε
  obtain ⟨Small, biS, aFL, dhk, hcenter, hfix, mD⟩ :=
    N.iTZ aq5 bgg amu hW
  exact ⟨N, Small, biS, aFL, dhk, hcenter, hfix, mD⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
local notation "A" => (ℝ × ℝ)
variable {U M ι : Type*} [Qc U] [Qd ℝ U]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K₀ A₀ : SimplicialComplex ℝ A} {j : A → t.Carrier} {R wS : Set M}
  {D : aLz step K₀ A₀ j R wS}
  {a b : D.K.space} {W : Set s.Carrier} {ε : ℝ}
theorem cjy.iTZ
    (N : cjy step D.K D.endpoint R a b W ε)
    (amu : IsOpen W)
    (hW : W ∩ ((fun z : A × A => D.projected z.1) '' D.bnM) ⊆ {D.projected a}) :
    ∃ Small : Set t.Carrier,
      IsCompact Small ∧ IsCompact (Small ∪ N.ambient 1 '' Small) ∧
      Small ∪ N.ambient 1 '' Small ⊆ (step.projection ∘ step.inclusion) ⁻¹' W ∧
      D.projected a ∈ (step.projection ∘ step.inclusion) '' Small ∧
      (∀ u, EqOn (N.ambient u) id (D.endpoint '' D.K.space \ Small)) ∧
      ∀ x y : D.K.space, x ≠ y →
        (step.projection ∘ step.inclusion) (N.ambient 1 (D.endpoint x)) =
          (step.projection ∘ step.inclusion) (N.ambient 1 (D.endpoint y)) →
        (step.projection ∘ step.inclusion) (N.ambient 1 (D.endpoint x)) ∈
          (step.projection ∘ step.inclusion) '' (Small ∪ N.ambient 1 '' Small) →
        ∃ B : b3w s.charts (step.projection ∘ step.inclusion)
          (N.ambient 1 ∘ D.endpoint) D.K.space (s.projection ⁻¹' R) x y,
          B.chart.source ⊆ W := by
  obtain ⟨Small, biS, aFL, hinner, dhk, hcenter, hfix⟩ := N.mWh
  refine ⟨Small, biS, aFL, dhk, hcenter, hfix, ?_⟩
  intro x y hxy hpair dFw
  let p := step.projection ∘ step.inclusion
  let d := N.ambient 1 ∘ D.endpoint
  have hne : d x ≠ d y := fun h ↦
    hxy ((D.states D.length).embedding.injective ((N.ambient 1).injective h))
  obtain ⟨v, hv, hvp⟩ := dFw
  obtain ⟨z, hzJ, hzs⟩ := hinner hv
  have b7T := N.aTZ (interior_subset hzJ)
  have iT1 : N.chart.symm z ∈ N.window.right.target :=
    N.window.bG6.symm.subset ((N.bc4 (N.chart.map_target b7T)).2.2)
  have hpoint : p (d x) = N.chart.symm z := by
    change p v = p (d x) at hvp
    rw [← hvp, ← hzs]
    change p (N.window.right.symm (N.chart.symm z)) = N.chart.symm z
    exact (congrFun N.window.arF _).symm.trans (N.window.right.right_inv iT1)
  have hxQ : p (d x) ∈ N.chart.source := hpoint.symm ▸ N.chart.map_target b7T
  obtain ⟨fuK, eSO⟩ := iQP N.window
    (mem_image_of_mem d x.property) (mem_image_of_mem d y.property)
    hne hpair ((N.bc4 hxQ).2.2)
  have cly : N.chart (p (d x)) = z := by rw [hpoint, N.chart.right_inv b7T]
  have hz0 : (N.coordinates z).2 = 0 := by
    have hl : p (d x) ∈ p '' (D.endpoint '' D.K.space ∩ N.window.left.source) := by
      rw [← N.iT2 1]
      exact fuK
    have h := (N.eih _ hxQ).mp hl
    rwa [cly] at h
  have hzK : z ∈ N.bnE.space := by
    apply N.iT3.subset
    obtain ⟨v, ⟨hvD, hvR⟩, hvp⟩ := eSO
    refine ⟨⟨v, ⟨hvD, hvR, ?_⟩, ?_⟩, interior_subset hzJ⟩
    · change N.window.right v ∈ N.chart.source
      rw [congrFun N.window.arF v, hvp]
      exact hxQ
    · change N.chart (N.window.right v) = z
      rw [congrFun N.window.arF v, hvp]
      exact cly
  obtain ⟨T, hzT, _, hTW, aw1, _, hleft, hright⟩ := N.mWi
    hW hzK hzJ hz0 W amu (N.bc4 (N.chart.map_target b7T)).1
  have bt2 : T.source ⊆ interior (s.projection ⁻¹' R) := fun _ hv ↦ (hTW hv).2.2
  obtain ⟨B, hBs⟩ := b3w.kka
    s.charts p d D.K.space (s.projection ⁻¹' R) x y N.window T
    (N.coordinates.trans khi) hne hpair (hpoint.symm ▸ hzT)
    (fun _ hz ↦ (N.bc4 (hTW hz).2.1).2.2) aw1
    (fun v hv ↦ (hleft v hv).trans
      ⟨fun h ↦ ⟨h, interior_subset (bt2 hv)⟩, And.left⟩)
    (fun v hv ↦ (hright v hv).trans
      ⟨fun h ↦ ⟨h, interior_subset (bt2 hv)⟩, And.left⟩)
    (Or.inl bt2)
  exact ⟨B, fun v hv ↦ (hTW (hBs ▸ hv)).1⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem acpH
    {X ι E κ : Type*} [Qb X] [T2Space X] [Finite κ]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {A : Set X}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (J : SimplicialComplex ℝ P2) (hJ : J.faces.Finite)
    {n : ℕ} (P : Polygon P2 (n + 3))
    (hP : P.vH) (hPi : Function.Injective P)
    (hsub : closure P.inside ⊆ interior J.space)
    {f : P2 → X} (hf : e5 e f J.space) (hfi : InjOn f J.space)
    {c q : Set E} {g : E → X} (hc : c8 P2 c q)
    (hg : e5 e g c) (hgi : InjOn g c)
    (lW : f '' P.boundary ℝ = g '' q)
    (kS : (g '' c) ∩ (f '' (J.space \ P.inside)) = f '' P.boundary ℝ)
    (kO : Disjoint (g '' c) A)
    (pieces : κ → Set P2) (hclosed : ∀ i, IsClosed (pieces i))
    (hdis : Pairwise (fun i j => Disjoint (pieces i) (pieces j)))
    (hcover : ⋃ i, pieces i = J.space ∩ f ⁻¹' A)
    (hconn : ∀ i, IsConnected (pieces i))
    (a3i : (J.space ∩ f ⁻¹' A ∩ P.inside).Nonempty) :
    ∃ k : P2 → X, e5 e k J.space ∧ InjOn k J.space ∧
      EqOn k f (J.space \ P.inside) ∧ EqOn k f (frontier J.space) ∧
      k '' closure P.inside = g '' c ∧
      k '' J.space = (f '' (J.space \ P.inside)) ∪ (g '' c) ∧
      J.space ∩ k ⁻¹' A = (J.space ∩ f ⁻¹' A) \ P.inside ∧
      Nat.card (ConnectedComponents (J.space ∩ k ⁻¹' A : Set P2)) <
        Nat.card (ConnectedComponents (J.space ∩ f ⁻¹' A : Set P2)) := by
  obtain ⟨k, hk, hki, aas, cW, aj9, himage⟩ :=
    acpP he J hJ P hP hPi hsub hf hfi
      hc hg hgi lW kS
  have hsource : J.space ∩ k ⁻¹' A = (J.space ∩ f ⁻¹' A) \ P.inside := by
    ext x
    constructor
    · intro hx
      have atQ : x ∉ P.inside := by
        intro aJB
        exact disjoint_left.mp kO (aj9.subset ⟨x, subset_closure aJB, rfl⟩) hx.2
      refine ⟨⟨hx.1, ?_⟩, atQ⟩
      change f x ∈ A
      rw [← aas ⟨hx.1, atQ⟩]
      exact hx.2
    · intro hx
      refine ⟨hx.1.1, ?_⟩
      change k x ∈ A
      rw [aas ⟨hx.1.1, hx.2⟩]
      exact hx.1.2
  have fq : Disjoint (J.space ∩ f ⁻¹' A) (frontier P.inside) := by
    rw [P.aDc hP hPi]
    apply disjoint_left.mpr
    intro x hx hxP
    exact disjoint_left.mp kO
      (image_mono hc.1 (lW.subset (mem_image_of_mem f hxP))) hx.2
  refine ⟨k, hk, hki, aas, cW, aj9, himage, hsource, ?_⟩
  rw [hsource]
  exact acpW pieces hclosed hdis hcover hconn
    (P.aP6 hP hPi) fq a3i
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem acp4
    {X ι : Type*} [Qb X]
    (e : ι → Qa X V3)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {A₀ A₁ : Set P2} {L d : ℝ}
    (B₀ : azb L d A₀) (B₁ : azb L d A₁)
    (f a : P2 → X) (hf : e5 e f (closure B₁.inner.inside))
    (ha : e5 e a (m9 L d))
    (duk : ∀ p : m9 L d, depth L p = d → a p = f (B₁.chart p)) :
    ∃ (H : closure B₁.inner.inside ≃ₜ closure B₀.inner.inside) (v : P2 → X),
      H.f8 ∧ e5 e v (closure B₀.outer.inside) ∧
      (∀ x : closure B₁.inner.inside, v (H x) = f x) ∧
      (∀ p : m9 L d, v (B₀.chart p) = a p) ∧
      (∀ (p : m9 L d) (hp : depth L p = d),
        (H ⟨B₁.chart p, (B₁.inner.aK1
          B₁.aGu B₁.aGv).1 ((B₁.beE p).mpr hp)⟩ : P2) =
          B₀.chart p) ∧
      v '' closure B₀.outer.inside = f '' closure B₁.inner.inside ∪ a '' m9 L d := by
  obtain ⟨H, hH, _, p8, _⟩ := q5x B₁ B₀
  obtain ⟨rI, hrI, cMv⟩ := hH.symm
  obtain ⟨rC, hrC, cEN⟩ := B₀.bwT.symm
  have hI := B₀.inner.aK1 B₀.aGu B₀.aGv
  have hi : closure B₀.inner.inside ⊆ closure B₀.outer.inside := B₀.nested.trans subset_closure
  have cw1 : MapsTo rI (closure B₀.inner.inside) (closure B₁.inner.inside) := by
    intro x hx
    rw [← cMv ⟨x, hx⟩]
    exact (H.symm ⟨x, hx⟩).property
  have bzk : MapsTo rC A₀ (m9 L d) := by
    intro x hx
    rw [← cEN ⟨x, hx⟩]
    exact (B₀.chart.symm ⟨x, hx⟩).property
  have mTY (p : m9 L d) : rC (B₀.chart p) = p := by
    rw [← cEN, B₀.chart.symm_apply_apply]
  have jU (x : A₀) : (B₀.chart ⟨rC x, bzk x.property⟩ : P2) = x := by
    have hp : (⟨rC x, bzk x.property⟩ : m9 L d) = B₀.chart.symm x :=
      Subtype.ext (cEN x).symm
    rw [hp, B₀.chart.apply_symm_apply]
  have hcover : closure B₀.inner.inside ∪ A₀ = closure B₀.outer.inside := by
    conv_lhs => rhs; rw [B₀.carrier]
    ext x
    constructor
    · rintro (hx | hx)
      exacts [hi hx, hx.1]
    · intro hx
      by_cases h : x ∈ B₀.inner.inside
      · exact Or.inl (subset_closure h)
      · exact Or.inr ⟨hx, h⟩
  obtain ⟨KI, hKI, aXA, gUQ⟩ := hrI
  obtain ⟨KC, hKC, bBv, gUR⟩ := hrC
  have hfi : e5 e (f ∘ rI) KI.space :=
    hf.afH KI hKI ⟨KI, hKI, rfl, gUQ⟩
      (fun _ hx ↦ cw1 (aXA.subset hx))
  have hfa : e5 e (a ∘ rC) KC.space :=
    ha.afH KC hKC ⟨KC, hKC, rfl, gUR⟩
      (fun _ hx ↦ bzk (bBv.subset hx))
  obtain ⟨v, hv, hvi, hvc⟩ := bJ8 lV KI KC hKI hKC hfi hfa (by
    intro x hxi hxc
    have hxI := aXA.subset hxi
    have hxC := bBv.subset hxc
    have hxb : x ∈ B₀.inner.boundary ℝ := by
      rw [← B₀.inner.aDc B₀.aGu B₀.aGv,
        frontier, (B₀.inner.aP6 B₀.aGu B₀.aGv).interior_eq]
      exact ⟨hxI, (B₀.carrier.subset hxC).2⟩
    let p : m9 L d := ⟨rC x, bzk hxC⟩
    have hcp : (B₀.chart p : P2) = x := jU ⟨x, hxC⟩
    have hp : depth L p = d := (B₀.beE p).mp (hcp.symm ▸ hxb)
    have hh : rI x = B₁.chart p := by
      rw [← hcp, ← p8 p hp, ← cMv, H.symm_apply_apply]
    exact (congrArg f hh).trans (duk p hp).symm)
  have hdom : KI.space ∪ KC.space = closure B₀.outer.inside := by
    rwa [aXA, bBv]
  have eXb (x : closure B₁.inner.inside) : v (H x) = f x := by
    rw [hvi (aXA.symm.subset (H x).property)]
    change f (rI (H x)) = f x
    rw [← cMv, H.symm_apply_apply]
  have bY2 (p : m9 L d) : v (B₀.chart p) = a p := by
    rw [hvc (bBv.symm.subset (B₀.chart p).property)]
    change a (rC (B₀.chart p)) = a p
    rw [mTY]
  refine ⟨H, v, hH, hdom ▸ hv, eXb, bY2, p8, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hcover.symm.subset hx with hxI | hxC
    · exact Or.inl ⟨rI x, cw1 hxI, (hvi (aXA.symm.subset hxI)).symm⟩
    · exact Or.inr ⟨rC x, bzk hxC, (hvc (bBv.symm.subset hxC)).symm⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨H ⟨x, hx⟩, hi (H ⟨x, hx⟩).property, eXb ⟨x, hx⟩⟩
    · exact ⟨B₀.chart ⟨p, hp⟩, hcover.subset (Or.inr (B₀.chart ⟨p, hp⟩).property),
        bY2 ⟨p, hp⟩⟩
end PoincareMT.aY.dO.Annuli.aH2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Poincare.Topology.Orientation.ProjectivePlane
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.aqN
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem ackM
    {X : Type} {ι : Type*} [Qb X] [T2Space X] [LocallyCompactSpace X]
    (O : aqA X) {S : Set X}
    (A : amA.bBp P2 S ι)
    (hPL : ∀ i j, A.transition i j ∈ jz C3) :
    ∃ ambient : ∀ i, LocallyConstant (A.baseSet i) SignTypeˣ,
      ∀ i j (x : S) (hi : x ∈ A.baseSet i) (hj : x ∈ A.baseSet j),
        (ambient j ⟨x, hj⟩ : SignType) =
          aIV (A.transition i j) (hPL i j)
            ⟨(A.coordinate i x, 0), A.cEY i j x ⟨hi, hj⟩⟩ *
              (ambient i ⟨x, hi⟩ : SignType) := by
  let L : C3 ≃ᴬ[ℝ] E3 :=
    (ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]) :
      C3 ≃L[ℝ] E3).toContinuousAffineEquiv
  let q := fun i => (A.chart i).transHomeomorph L.toHomeomorph
  have hq := gcZ A.chart hPL L
  obtain ⟨label, agN⟩ := iZZ O bTC q hq
  let pull (i : ι) : C(A.baseSet i, (q i).source) :=
    ⟨fun x => ⟨x.val.val, x.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let ambient (i : ι) := LocallyConstant.map (fun s => Units.mk0 s.val s.property)
    (LocallyConstant.comap (pull i) (label i))
  refine ⟨ambient, ?_⟩
  intro i j x hi hj
  have h := agN i j x hi hj
  have hsign : a8o q hq i j ⟨x, hi, hj⟩ =
      a8o A.chart hPL i j ⟨x, hi, hj⟩ :=
    iZ0 A.chart hPL L i j ⟨x, hi, hj⟩
  rw [hsign] at h
  have hp :
      (⟨A.chart i x, by
        refine ⟨(A.chart i).map_source hi, ?_⟩
        change (A.chart i).symm (A.chart i x) ∈ (A.chart j).source
        rwa [(A.chart i).left_inv hi]⟩ : (A.transition i j).source) =
      ⟨(A.coordinate i x, 0), A.cEY i j x ⟨hi, hj⟩⟩ :=
    Subtype.ext (A.fsO i x hi).symm
  change (ambient j ⟨x, hj⟩ : SignType) =
    aIV (A.transition i j) (hPL i j) _ * (ambient i ⟨x, hi⟩ : SignType) at h
  exact h.trans (congrArg
    (fun z => aIV (A.transition i j) (hPL i j) z *
      (ambient i ⟨x, hi⟩ : SignType)) hp)
end PoincareMT.aY.dO.Annuli.aqN
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Geometry.SimplicialComplex
open PreAbstractSimplicialComplex.afK PoincareMT.aY.dO
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
theorem acmM
    (K N : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hNK : N ≤ K)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (dtd : ∀ s ∈ N.faces, ∃ t ∈ N.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (hconn : IsConnected (K.auK N).space)
    (i2l : K.aiu = 0) (i2m : N.aiu = -1)
    (gamma : Metric.sphere (0 : Fin 2 → ℝ) 1 ≃ₜ
      (N ⊓ K.auK N).space) (kN : gamma.f8) :
    c8 (ℝ × ℝ) (K.auK N).space
      (N ⊓ K.auK N).space := by
  obtain ⟨hC,mVG,acmN,e2N⟩ :=
    K.acmO N hK hNK hpure dtd
      k9 abz gamma kN
  have acmP := (Annuli.cVz (N ⊓ K.auK N)
    (hK.subset (fun _ hs ↦ hNK hs.1)) gamma kN).2.2.2.2
  have hcount : (K.auK N).aiu = 1 := by
    have atM := K.q6O N hK hNK
    rw [i2l,i2m,acmP] at atM
    omega
  exact Annuli.iTG
    (K.auK N) (N ⊓ K.auK N)
    hC mVG (by convert acmN using 1; congr!)
    hconn hcount inf_le_right gamma kN e2N
end Geometry.SimplicialComplex
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
open PoincareMT.aY PoincareMT.aY.dO
namespace Geometry.aaU.bY0
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
theorem acit
    {M ι : Type*} [Qb M]
    {e : ι → Qa M V3}
    {S : SimplicialComplex ℝ (V1 × V2)} {g : (V1 × V2) → M}
    {r : M → ℝ} {C R : Set M} {st : Stage e S g r C}
    (N : bY0 st R) (hS : S.space = afx.source)
    (cW : ∀ (b : Bool) (u : Q2), g (afx.endpoint b, u) ∈ frontier R)
    (f : C(afx.source, R))
    (hgf : ∀ x : afx.source, g x = (f x : M))
    (anv : ∀ b, ¬ (a8s f b).Nullhomotopic) (b : Bool) :
    ∃ (n : ℕ) (P : Polygon (N.sample → ℝ × V3) (n + 3))
      (hPB : P.boundary ℝ ⊆ N.boundary.space),
      Function.Injective P ∧ P.vH ∧
      P.boundary ℝ ⊆ range (fun u =>
        (N.ejV hS cW b u : N.sample → ℝ × V3)) ∧
      ¬ (N.originalProjection.comp (ContinuousMap.inclusion hPB)).Nullhomotopic := by
  classical
  let a := N.graph ∘ st.ehT b
  let Q := aK2.aSn a7i
  have hQ := aK2.bew a7i
  have hQs : Q.space = Q2 :=
    (aK2.a69 a7i).trans
      bD9
  have ha : fF a Q2 := by
    have h := st.ki0 hS b
    rw [← hQs] at h
    simpa only [hQs] using h.aQN Q hQ N.dYd
  have hAB : a '' Q2 ⊆ N.boundary.space := by
    rintro _ ⟨u, hu, rfl⟩
    exact N.rw1 hS cW b ⟨u, hu⟩
  let j : C(a '' Q2, R) := N.originalProjection.comp (ContinuousMap.inclusion hAB)
  have hj (u : Q2) : j ⟨a u, mem_image_of_mem a u.property⟩ = a8s f b u := by
    apply Subtype.ext
    exact (N.krc hS cW b u).trans
      (hgf ⟨(afx.endpoint b, u),
        sphere_subset_closedBall (afx.aOb b), u.property⟩)
  obtain ⟨n, P, hPA, hinj, hP, hnon⟩ :=
    aciu ha (a8s f b) (anv b) j hj
  refine ⟨n, P, hPA.trans hAB, hinj, hP, ?_, ?_⟩
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := hPA hx
    exact ⟨⟨u, hu⟩, rfl⟩
  · have heq : j.comp (ContinuousMap.inclusion hPA) =
        N.originalProjection.comp (ContinuousMap.inclusion (hPA.trans hAB)) := by
      ext x
      rfl
    exact heq ▸ hnon
end Geometry.aaU.bY0
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Classical AbstractSimplicialComplex
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash.aLA
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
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
local notation "sm" => A.af8 K P D hD k9 hP labels
theorem acCZ
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (number : E → ℕ) (aBt : InjOn number K.vertices)
    (a1a : Finset E → ZMod 2)
    (hcancel : ∀ T ∈ K.faces, ∀ U ∈ K.faces, T.card = 3 → U.card = 3 → T ≠ U →
      ∀ a b : E, a ≠ b → {a, b} ⊆ T → {a, b} ⊆ U →
      (a1a T + aqM number T {a, b}) +
        (a1a U + aqM number U {a, b}) = 1) :
    ∀ i : Fin 4, sm (A.a8v (A.aYt i)) = sm (A.bdb i) := by
  have hbound : ∀ t ∈ K.faces, t.card ≤ 3 := by
    intro t ht
    obtain ⟨u, _, htu, huc⟩ := hpure t ht
    exact (Finset.card_le_card htu).trans_eq huc
  obtain ⟨C, _, acR, htop, hleft, hright, f, L,
    hval, hL, hLs, hf, hF, q7, _, hO⟩ :=
    A.acFD hbound hpure
      number aBt a1a hcancel
  obtain ⟨bgw, rEF⟩ := acE3 L hL
  obtain ⟨O⟩ := hO bgw rEF
  obtain ⟨eps, hsign⟩ := O.acEZ hL hLs rEF
  have hmark (i : Fin 4) (x : aqa.aMN 1) :
      (C x).val ∈ A.aIx i ↔
        ![x.val.2 = 0, x.val.1 = 1, x.val.2 = 1, x.val.1 = 0] i := by
    fin_cases i
    · exact acR x
    · exact hright x
    · exact htop x
    · exact hleft x
  intro i
  let B := A.bands (A.aIw i).1
  let j := (A.aIw i).2
  let v : E := (B.ends 0).val
  let w : E := (B.ends 1).val
  have hvw : v ≠ w := fun h => B.dIx (Subtype.ext h)
  obtain ⟨ell, hell, _, ccn⟩ := acEN v w hvw
  have hi := A.rCU hpure C f L hL hLs hf hF q7
    hval hmark O eps hsign i ell hell ccn
  have fO : (A.aIw (A.aYt i)).1 = (A.aIw i).1 := by
    have hh := congrArg Prod.fst (A.fyZ i)
    simpa only [ktv, Equiv.coe_fn_mk] using hh
  have kJ : (A.aIw (A.aYt i)).2 = (A.aIw i).2 + 1 :=
    congrArg Prod.snd (A.fyZ i)
  have acFE : ell (((A.bands (A.aIw (A.aYt i)).1).ends 1).val -
      ((A.bands (A.aIw (A.aYt i)).1).ends 0).val) = 1 := by
    rw [fO]
    exact hell
  have acFF : InjOn ell (range (AffineMap.lineMap
      ((A.bands (A.aIw (A.aYt i)).1).ends 0).val
      ((A.bands (A.aIw (A.aYt i)).1).ends 1).val : ℝ → E)) := by
    rw [fO]
    exact ccn
  have hj := A.rCU hpure C f L hL hLs hf hF q7
    hval hmark O eps hsign (A.aYt i) ell acFE acFF
  have hne' (k : Fin 2) : (B.coface k).val ≠ (B.coface (k + 1)).val := by
    intro heq
    have heq' := Subtype.ext heq
    fin_cases k
    · exact B.e5z heq'
    · exact B.e5z heq'.symm
  have u6 (k : Fin 2) : ({v, w} : Finset E) ⊆ (B.coface k).val := by
    simpa [v, w, B.bEn] using B.cdA k
  have hco := hcancel (B.coface j).val (B.coface j).property.1
    (B.coface (j + 1)).val (B.coface (j + 1)).property.1
    (B.coface j).property.2 (B.coface (j + 1)).property.2 (hne' j)
    v w hvw (u6 j) (u6 (j + 1))
  have aj4 := dO.iSm number
    (B.coface j).val (B.coface (j + 1)).val v w
    (a1a (B.coface j).val) (a1a (B.coface (j + 1)).val) hco
  rcases pair_eq_pair_iff.mp (A.rDR i) with ⟨h0, h1⟩ | hrev
  · have hi' := hi.2
    have hj' := hj.2
    rw [h0, h1] at hj'
    rw [fO, kJ] at hj'
    change a1a (B.coface j).val + dO.aSr number
      (B.coface j).val v w + _ = eps at hi'
    change a1a (B.coface (j + 1)).val + dO.aSr number
      (B.coface (j + 1)).val v w + _ = eps at hj'
    have heq : a1a (B.coface j).val + dO.aSr number
        (B.coface j).val v w = a1a (B.coface (j + 1)).val +
          dO.aSr number (B.coface (j + 1)).val v w :=
      add_right_cancel (hi'.trans hj'.symm)
    rw [heq, CharTwo.add_self_eq_zero] at aj4
    exact (zero_ne_one aj4).elim
  · exact hrev.1
end PoincareMT.aY.ash.aLA
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
open Set Geometry AbstractSimplicialComplex
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "X0" => lY (Fin 0) (Fin 3) afV
local notation "Q0" => afz.trans ahg
theorem acCE
    {E ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (e : ι → Qa X0 V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K J : SimplicialComplex ℝ E) (hJK : J ≤ K) (hJ : J.faces.Finite)
    (g : E → X0) (N : Set X0)
    (hgi : InjOn g K.space) (hg : ContinuousOn g J.space)
    (cW : MapsTo g J.space (frontier N))
    (ac6 : ∀ p ∈ K.vertices, ∃ D : Qa X0 V3,
      (∀ i, (e i).symm.trans D ∈ jz V3) ∧
      MapsTo g (K.jZ p).space D.source ∧
      (K.jZ p).n9 (D ∘ g) ∧
      (D.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (n : V3),
        ell.contLinear n = 1 ∧ ∀ y ∈ D.source, y ∈ N ↔ 0 ≤ ell (D y))) :
    ∃ (number : J.vertices ↪ ℕ)
      (sigma : Triangle J.lJ.toPreAbstractSimplicialComplex → ZMod 2),
      ∀ (t u : Triangle J.lJ.toPreAbstractSimplicialComplex), t ≠ u →
        ∀ s : Edge J.lJ.toPreAbstractSimplicialComplex,
          s.val ⊆ t.val → s.val ⊆ u.val →
          (sigma t + aqM number t.val s.val) +
            (sigma u + aqM number u.val s.val) = 1 := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let : LocallyCompactSpace X0 := (Q0).isOpenEmbedding.locallyCompactSpace
  let charts := {D : Qa X0 V3 |
    ∀ i, (e i).symm.trans D ∈ jz V3}
  let q : charts → Qa X0 V3 := Subtype.val
  have hq : ∀ H D, (q H).symm.trans (q D) ∈ jz V3 :=
    fun H D ↦ e1u e hcover lV H D H.property D.property
  obtain ⟨label, agN⟩ := acgF
    (id : X0 → X0) (Homeomorph.refl X0).isLocalHomeomorph q hq
  let pull (D : charts) : C({z : J.space | g z ∈ D.val.source}, D.val.source) :=
    ⟨fun z ↦ ⟨g z.val, z.property⟩,
      (hg.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        (fun z ↦ z.val.property)).subtype_mk _⟩
  let labels (D : charts) := LocallyConstant.comap (pull D) (label D)
  exact fvq e K J hJK hJ g N hgi cW ac6
    hq labels (fun H D z hH hD ↦ agN H D (g z) hH hD)
end PoincareMT.aY
end
section
open Set Metric Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ahm
open M74 M25.abJ
variable {A : l5.{u}} (B : ahm A)
  (d : Qh (𝓡 3) (𝓡 3) A.carrier aBi ∞)
include d in
theorem qDO (hS : ca5)
    (hD : cgn) :
    ∃ (E : Qh (𝓡 3) (𝓡 3)
      (⟨B.closedBallᶜ, B.efy.isOpen_compl⟩ : TopologicalSpace.Opens A.carrier)
      cZ ∞) (ε : ℝ), 0 < ε ∧ ∃ hε1 : ε < 1,
        ∀ (q : aZ) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) ε),
          E ⟨B.map ((1 + s) • q.1), B.dWX q
            ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩ = (1 / s) • q.1 := by
  obtain ⟨D⟩ := hS (B.bpm d) (B.z5M d)
    (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨Ψ, qDP, hleft⟩ := D.ctO
  rw [B.myy d D] at qDP
  have hΨ : ContDiff ℝ ∞ Ψ := contDiffOn_univ.mp qDP
  obtain ⟨v, hv⟩ := exists_norm_eq cZ (by norm_num : (0 : ℝ) ≤ 1)
  let q0 : aZ := ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩
  obtain ⟨I⟩ := hD D.amf
  obtain ⟨f, k, a, ε0, hk, ha, haR, hε0, myO, hfs, hft, hff, hfi, myR, myS⟩ :=
    B.z5Z d D Ψ hΨ hleft q0
  let R := D.radial (1 / 2)
  have hR : 0 < R := D.bqT _ (by norm_num)
  have aiw : 0 < R / 4 := by positivity
  have myT : R / 4 < R / 2 := by linarith
  let K := eZu I q0 aiw myT
  have hK : ∀ x, ‖K x‖ = ‖x‖ := z5K I q0 aiw myT
  let KB := z5e K hK R
  let T := z5c f hfs hft hff hfi ha haR.le hk myR
  let C := B.z5d d D Ψ hΨ hleft
  let E := (C.trans KB.symm).trans T
  let ρ := B.bUF d D
  have hρ0 : ρ 0 = R := B.myN d D
  have iKh : ContinuousAt ρ 0 :=
    (B.gPx d D Ψ hΨ hleft q0 (by norm_num)).continuousAt
  have z50 : R / 2 < ρ 0 := by rw [hρ0]; linarith
  have ae3 : ∀ᶠ s in 𝓝 (0 : ℝ), R / 2 < ρ s :=
    iKh.eventually (isOpen_Ioi.mem_nhds z50)
  obtain ⟨δ, hδ, bxD⟩ := Metric.mem_nhds_iff.mp ae3
  let ε := min δ ε0
  have hε : 0 < ε := lt_min hδ hε0
  have myO : ε < 1 / 16 := (min_le_right _ _).trans_lt myO
  have hε1 : ε < 1 := by linarith
  refine ⟨E, ε, hε, hε1, ?_⟩
  intro q s hs
  have hs0 : s ∈ Ioo (0 : ℝ) ε0 := ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
  have hsI : s ∈ Ioo (-1 / 8 : ℝ) (1 / 8) := by
    constructor <;> linarith [hs.1, hs.2, myO]
  have aLe : 0 < ρ s := (B.frU d D hsI).1
  have hk8 : R / 2 < ρ s := by
    apply bxD
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hs.1]
    exact hs.2.trans_le (min_le_left _ _)
  have o9 : K (ρ s • q.1) = ρ s • (D.amf q).1 :=
    qDJ I q0 q aiw myT hk8.le
  have yQ : K.symm (ρ s • (D.amf q).1) = ρ s • q.1 := by
    rw [← o9, K.symm_apply_apply]
  change b7u f (K.symm (Ψ (B.aDb d (B.map ((1 + s) • q.1))))) =
    (1 / s) • q.1
  rw [show Ψ (B.aDb d (B.map ((1 + s) • q.1))) =
      ρ s • (D.amf q).1 from B.myU d D Ψ hleft q hsI,
    yQ]
  have hn : ‖ρ s • q.1‖ = ρ s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos aLe,
      mem_sphere_zero_iff_norm.mp q.2, mul_one]
  rw [b7u, hn, myS s hs0, smul_smul, div_mul_cancel₀ _ aLe.ne']
end PoincareMT.ahm
end
