/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part240
import PoincareCore.Part241
import PoincareCore.Part237
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
open Set Classical
open scoped Manifold ContDiff Bundle Matrix
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
open Poincare.Topology.Plane.Curves
namespace PoincareMT.Topology.Surface.ajc
variable {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {F : OpenPartialHomeomorph Plane S}
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc F lo a b ua wa ub wb ra rb)
private theorem hu9 (p : Fin B.interface.count × Bool) {w : Plane}
    (hw : w ∈ convexHull ℝ (range (B.aa5 p))) :
    w 0 ∈ Icc (B.cut p.1.castSucc) (B.cut p.1.succ) ∧ w 1 ∈ Icc (0 : ℝ) 1 := by
  change w ∈ {z : Plane | z 0 ∈ Icc (B.cut p.1.castSucc) (B.cut p.1.succ) ∧
    z 1 ∈ Icc (0 : ℝ) 1}
  rw [← dNS (B.aof Fin.castSucc_lt_succ) zero_lt_one]
  rcases p with ⟨i, s⟩
  cases s
  · exact Or.inl hw
  · exact Or.inr hw
private theorem tey {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    m8.symm (t, B.height t) ∈ B.coordinates.source := by
  apply B.a2C
  rw [B.a7A]
  simpa only [mem_ofPred_eq, m8.apply_symm_apply, Prod.fst, Prod.snd] using
    And.intro ht (And.intro (B.height_pos ht).le (le_refl (B.height t)))
theorem n6u (p : Fin B.interface.count × Bool) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {w : Plane}
    (hw : w ∈ convexHull ℝ (range (B.aa5 p)))
    (heq : B.adI p w = B.coordinates (m8.symm (t, B.height t))) :
    w = m8.symm (t, 1) := by
  have afm := B.hu9 p hw
  have hsource : m8.symm
      (a5k (fun _ => 0) (B.aur p.1) (m8 w)) ∈
      B.coordinates.source := (B.bdy p hw).2
  have hp := m8.symm.injective
    (B.coordinates.injOn hsource (B.tey ht) heq)
  have hx : w 0 = t := congrArg Prod.fst hp
  have hy : w 1 * B.aur p.1 (w 0) = B.height t := by
    have h : 0 + w 1 * (B.aur p.1 (w 0) - 0) = B.height t := congrArg Prod.snd hp
    simpa only [sub_zero, zero_add] using h
  have ahM : t ∈ Icc (B.cut p.1.castSucc) (B.cut p.1.succ) := hx ▸ afm.1
  rw [hx, ← B.ce4 ahM] at hy
  have hy1 : w 1 = 1 := by nlinarith [B.height_pos ht]
  ext k
  fin_cases k <;> simp [m8, hx, hy1]
private theorem tez (i : Fin B.interface.count) {t : ℝ}
    (ht : t ∈ Icc (B.cut i.castSucc) (B.cut i.succ)) :
    B.adI (i, true) (m8.symm (t, 1)) =
      B.coordinates (m8.symm (t, B.height t)) := by
  change B.coordinates (m8.symm
    (a5k (fun _ => 0) (B.aur i)
      (m8 (m8.symm (t, 1))))) = _
  simp [a5k, B.ce4 ht]
private theorem teA (i : Fin B.interface.count) {t : ℝ}
    (ht : t ∈ Icc (B.cut i.castSucc) (B.cut i.succ)) :
    m8.symm (t, 1) ∈ convexHull ℝ (range (B.aa5 (i, true))) := by
  rw [show B.aa5 (i, true) = bmf
    (B.aof Fin.castSucc_lt_succ) zero_lt_one from rfl,
    gpO]
  simp only [m8, sub_zero, div_one]
  exact ⟨div_nonneg (sub_nonneg.mpr ht.1)
      (sub_pos.mpr (B.aof Fin.castSucc_lt_succ)).le,
    (div_le_one (sub_pos.mpr (B.aof Fin.castSucc_lt_succ))).mpr
      (sub_le_sub_right ht.2 _), le_rfl⟩
private theorem kRJ {i j : Fin B.interface.count} {t : ℝ}
    (hi : t ∈ Ioo (B.cut i.castSucc) (B.cut i.succ))
    (hj : t ∈ Icc (B.cut j.castSucc) (B.cut j.succ)) : j = i := by
  rcases lt_trichotomy j i with hji | hji | hij
  · have hle : j.succ ≤ i.castSucc := hji
    exact False.elim (not_lt_of_ge (hj.2.trans (B.aof.monotone hle)) hi.1)
  · exact hji
  · have hle : i.succ ≤ j.castSucc := hij
    exact False.elim (not_lt_of_ge ((B.aof.monotone hle).trans hj.1) hi.2)
theorem n6v (i : Fin B.interface.count) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hi : t ∈ Ioo (B.cut i.castSucc) (B.cut i.succ))
    (p : Fin B.interface.count × Bool) :
    B.coordinates (m8.symm (t, B.height t)) ∈ (B.face p).carrier ↔
      p = (i, true) := by
  constructor
  · rw [B.aLP]
    rintro ⟨w, hw, heq⟩
    have hpos := B.n6u p ht hw heq
    rw [hpos] at hw
    have hr := B.hu9 p hw
    have hcell : p.1 = i := B.kRJ hi hr.1
    rcases p with ⟨j, s⟩
    dsimp at hcell
    subst j
    cases s
    · have hh := (fGm
        (B.aof (Fin.castSucc_lt_succ (i := i))) zero_lt_one
        (m8.symm (t, 1))).mp hw
      have hlt : (t - B.cut i.castSucc) / (B.cut i.succ - B.cut i.castSucc) < 1 :=
        (div_lt_one (sub_pos.mpr (B.aof Fin.castSucc_lt_succ))).mpr
          (sub_lt_sub_right hi.2 _)
      have hle : 1 ≤ (t - B.cut i.castSucc) / (B.cut i.succ - B.cut i.castSucc) := by
        simpa [m8] using hh.2.1
      exact False.elim (not_lt_of_ge hle hlt)
    · rfl
  · rintro rfl
    rw [B.aLP]
    exact ⟨m8.symm (t, 1), B.teA i ⟨hi.1.le, hi.2.le⟩,
      B.tez i ⟨hi.1.le, hi.2.le⟩⟩
theorem teB (i : Fin B.interface.count) {t : ℝ}
    (hi : t ∈ Ioo (B.cut i.castSucc) (B.cut i.succ)) :
    m8.symm (t, 1) ∈ openSegment ℝ
      (B.aa5 (i, true) 1) (B.aa5 (i, true) 2) := by
  rw [openSegment_eq_image_lineMap]
  let s := (t - B.cut i.castSucc) / (B.cut i.succ - B.cut i.castSucc)
  have hd : 0 < B.cut i.succ - B.cut i.castSucc :=
    sub_pos.mpr (B.aof Fin.castSucc_lt_succ)
  have hs : s ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hi.1) hd,
      (div_lt_one hd).mpr (sub_lt_sub_right hi.2 _)⟩
  refine ⟨s, hs, ?_⟩
  have he : s * (B.cut i.succ - B.cut i.castSucc) = t - B.cut i.castSucc :=
    div_mul_cancel₀ _ hd.ne'
  ext k
  fin_cases k <;>
    simp [aa5, bCf.aa5, AffineMap.lineMap_apply,
      vsub_eq_sub, vadd_eq_add, m8]
  linarith
private theorem kRK (p : Fin B.interface.count × Bool)
    (lines : List (Plane →ᵃ[ℝ] ℝ))
    (u : ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 lines).Triangle)
    (x : ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 lines).Vertex)
    (hx : x ∈ u.1) :
    ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 lines).position x ∈
      convexHull ℝ (range (B.aa5 p)) := by
  let M := (vE.single (B.aa5 p) (B.aa5 p).ind).ac7 lines
  have hr : M.position x ∈ range (acE M u) := by
    rw [aJD]
    exact ⟨x, hx, rfl⟩
  have hs := aMZ M u (subset_convexHull ℝ _ hr)
  simpa only [M, vE.bxH, vE.bH4] using hs
theorem teC (g : RiemannianMetric 2 S)
    (hF : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (lines : (Fin B.interface.count × Bool) → List (Plane →ᵃ[ℝ] ℝ))
    (i : Fin B.interface.count) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hi : t ∈ Ioo (B.cut i.castSucc) (B.cut i.succ))
    (aTk : ∃ (p : Fin B.interface.count × Bool)
      (u : ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p)).Triangle)
      (x : ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p)).Vertex),
      x ∈ u.1 ∧ B.adI p
        (((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p)).position x) =
          B.coordinates (m8.symm (t, B.height t))) :
    (∑ p : Fin B.interface.count × Bool,
      afF g (B.adI p)
        ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p))
        (B.coordinates (m8.symm (t, B.height t)))) = Real.pi := by
  obtain ⟨p, u, x, hx, hpoint⟩ := aTk
  have fbI := B.kRK p (lines p) u x hx
  have o7 : B.coordinates (m8.symm (t, B.height t)) ∈ (B.face p).carrier := by
    rw [B.aLP]
    exact ⟨_, fbI, hpoint⟩
  have hp := (B.n6v i ht hi p).mp o7
  subst p
  have bSi := B.n6u (i, true) ht fbI hpoint
  have ayv := kRf g (B.adI (i, true))
    (B.aa5 (i, true)) (lines (i, true)) 0
    (B.ce5 hF (i, true)) (B.ckO hFi (i, true))
    (B.bdy (i, true)) u x hx
    (by rw [bSi]; exact B.teB i hi)
  rw [hpoint] at ayv
  calc
    _ = afF g (B.adI (i, true))
        ((vE.single (B.aa5 (i, true))
          (B.aa5 (i, true)).ind).ac7 (lines (i, true)))
        (B.coordinates (m8.symm (t, B.height t))) := by
      apply Finset.sum_eq_single (i, true)
      · intro p _ hp
        exact B.dNO g p (lines p)
          ((B.n6v i ht hi p).not.mpr hp)
      · simp
    _ = Real.pi := ayv
theorem s8Y (g : RiemannianMetric 2 S)
    (hF : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (M : (Fin B.interface.count × Bool) → vE)
    (lines : (Fin B.interface.count × Bool) → List (Plane →ᵃ[ℝ] ℝ))
    (hM : ∀ p, M p = (vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p))
    (i : Fin B.interface.count) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hi : t ∈ Ioo (B.cut i.castSucc) (B.cut i.succ)) (q : S)
    (hq : B.coordinates (m8.symm (t, B.height t)) = q)
    (aTk : ∃ (p : Fin B.interface.count × Bool) (u : (M p).Triangle) (x : (M p).Vertex),
      x ∈ u.1 ∧ B.adI p ((M p).position x) = q) :
    (∑ p, afF g (B.adI p) (M p) q) = Real.pi := by
  have heq : M = fun p =>
      (vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p) := funext hM
  subst M
  subst q
  exact B.teC g hF hFi lines i ht hi aTk
end PoincareMT.Topology.Surface.ajc
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.adw
open Poincare.Geometry.Euclidean
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {v : E3} {g : S2 → E3} {B : Set Real}
theorem zXr (D : adw v g B)
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    {p : S2} (hp : p ∈ D.chart '' closedBall (0 : E2) 1)
    (ht : (inner Real v (g p) - D.center) / D.scale ∈ Ioo (0 : Real) 1) :
    mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (g q)) p ≠ 0 := by
  apply D.qzZ hg hp
  have heq : inner Real v (g p) - (D.center + D.scale / 2) =
      D.scale * ((inner Real v (g p) - D.center) / D.scale - 1/2) := by
    field_simp [D.aIq]
    ring
  rw [heq, abs_mul]
  have hh : |(inner Real v (g p) - D.center) / D.scale - 1/2| < (1/2 : Real) :=
    abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  nlinarith [abs_pos.mpr D.aIq]
theorem zXs
    (D : adw v g B)
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    {a : Real} (ha1 : a < 1) {p : S2}
    (hp : p ∉ (D.chart '' closedBall (0 : E2) 1) ∩
      {p : S2 | a < (inner Real v (g p) - D.center) / D.scale})
    (hc : mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (g q)) p = 0) :
    p ∉ D.chart '' ball (0 : E2) 1 := by
  intro hpD
  have cvg := image_mono ball_subset_closedBall hpD
  have hle : (inner Real v (g p) - D.center) / D.scale ≤ a :=
    le_of_not_gt (fun h => hp ⟨cvg, h⟩)
  exact D.zXr hg cvg
    ⟨D.f4a hpD, hle.trans_lt ha1⟩ hc
theorem zXt (D : adw v g B) (a : Real) :
    g '' ((D.chart '' closedBall (0 : E2) 1) ∩
      {p : S2 | a ≤ (inner Real v (g p) - D.center) / D.scale}) =
        (agE D.avY D.center D.scale D.aIq D.aBK ''
          ah3 v) ∩
            {y : E3 | a ≤ (inner Real v y - D.center) / D.scale} := by
  change g '' ((D.chart '' closedBall (0 : E2) 1) ∩
    g ⁻¹' {y : E3 | a ≤ (inner Real v y - D.center) / D.scale}) = _
  rw [image_inter_preimage, D.image_closedBall, D.range_eq]
  rfl
theorem zXq (D : adw v g B) (a : Real) :
    range g = g '' ((D.chart '' closedBall (0 : E2) 1) ∩
      {p : S2 | a < (inner Real v (g p) - D.center) / D.scale})ᶜ ∪
        ((agE D.avY D.center D.scale D.aIq D.aBK ''
          ah3 v) ∩
            {y : E3 | a ≤ (inner Real v y - D.center) / D.scale}) := by
  rw [← D.zXt a]
  apply Subset.antisymm
  · rintro y ⟨p, rfl⟩
    by_cases hp : p ∈ (D.chart '' closedBall (0 : E2) 1) ∩
        {p : S2 | a < (inner Real v (g p) - D.center) / D.scale}
    · exact Or.inr ⟨p, ⟨hp.1,
        le_of_lt (show a < (inner Real v (g p) - D.center) / D.scale from hp.2)⟩, rfl⟩
    · exact Or.inl ⟨p, hp, rfl⟩
  · rintro y (⟨p, _, rfl⟩ | ⟨p, _, rfl⟩) <;> exact mem_range_self _
end Poincare.Manifold.kG.adw
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.ama
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 -> E3} (M : ama f)
theorem jYS {g : S2 -> E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun p => M.D (f p)) g) : P.core ≠ univ := by
  let : Nontrivial S2 := ⟨⟨M.v, -M.v, ne_neg_of_mem_unit_sphere Real M.v⟩⟩
  intro lP
  obtain ⟨p, q, hpq, hp, hq⟩ := Poincare.Geometry.Manifold.sp5
    ((innerSL Real (M.v : E3)).contMDiff.comp (M.tree.bhS hg).contMDiff)
  exact hpq (M.f39 hg P
    ⟨by rw [lP]; trivial, hp⟩ ⟨by rw [lP]; trivial, hq⟩)
theorem qz6 {g : S2 -> E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun p => M.D (f p)) g)
    {B : Set Real} (L : List (adw (M.v : E3) g B))
    (lP : P.core = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ) : L ≠ [] := by
  intro hL
  apply M.jYS hg P
  simpa only [hL, List.not_mem_nil, iUnion_of_empty, iUnion_empty, compl_empty] using lP
end Poincare.Manifold.kG.ama
namespace Poincare.Manifold.kG.amr
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zVB
    {v : E3} {f g : S2 -> E3} (P : amr v f g)
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    (hcap : P.a4M) {B : Set Real}
    (L : List (adw v g B))
    (hpair : L.Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)))
    (lP : P.core = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ)
    (hreg : ∀ p ∈ P.core, mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real v (g q)) p ≠ 0) :
    ∃ D ∈ L, ∃ E ∈ L,
      (∃ p ∈ P.core, inner Real v (g p) = D.center) ∧
      (∃ q ∈ P.core, inner Real v (g q) = E.center) ∧
      (∀ p ∈ P.core, D.center ≤ inner Real v (g p) ∧
        inner Real v (g p) ≤ E.center) ∧
      D.center < E.center ∧ D ≠ E ∧
      ∀ p ∈ interior P.core, D.center < inner Real v (g p) ∧
        inner Real v (g p) < E.center := by
  obtain ⟨p, hp, q, hq, hmin, hmax⟩ :=
    Poincare.Geometry.Manifold.sp4
      ((innerSL Real v).contMDiff.comp hg.contMDiff) P.dfq.isCompact
      (P.cKi hcap).nonempty hreg
  have hpK := P.dfq.frontier_subset hp
  have hqK := P.dfq.frontier_subset hq
  rw [adw.eZh L hpair lP] at hp hq
  simp only [mem_iUnion] at hp hq
  obtain ⟨D, hD, hpD⟩ := hp
  obtain ⟨E, hE, hqE⟩ := hq
  have aVM := D.cv4 p hpD
  have a9a := E.cv4 q hqE
  have hstrict := Poincare.Geometry.Manifold.sp3
    ((innerSL Real v).contMDiff.comp hg.contMDiff) hmin hmax hreg
  obtain ⟨x, hx⟩ := adw.zVw L hpair lP
  have hlt : D.center < E.center := by
    rw [← aVM, ← a9a]
    exact (hstrict x hx).1.trans (hstrict x hx).2
  refine ⟨D, hD, E, hE, ⟨p, hpK, aVM⟩, ⟨q, hqK, a9a⟩,
    fun x hx => ⟨aVM ▸ hmin hx, a9a ▸ hmax hx⟩,
    hlt, fun heq => hlt.ne (congrArg adw.center heq), ?_⟩
  intro y hy
  exact ⟨aVM ▸ (hstrict y hy).1, a9a ▸ (hstrict y hy).2⟩
end Poincare.Manifold.kG.amr
end
end
