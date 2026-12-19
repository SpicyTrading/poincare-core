/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import PoincareCore.Part146
import PoincareCore.Part144
import PoincareCore.Part145
import PoincareCore.Part142
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ChartedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
noncomputable section
set_option maxHeartbeats 800000
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
open Poincare.Geometry.Manifold
open Poincare.Geometry.Euclidean
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private instance : Fact (Module.finrank Real E2 = 1 + 1) := ⟨by simp⟩
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Metric Filter Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.cob
private abbrev E2 := Qa Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private instance : Fact (Module.finrank Real E2 = 1 + 1) := ⟨by simp⟩
theorem zwc
    (P : PartialDiffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞) (p : S1)
    (hp : (p : E2) ∈ P.source)
    (fq : ∀ᶠ x in 𝓝 (p : E2), x ∈ sphere (0 : E2) 1 → P x ∈ sphere (0 : E2) 1)
    (lU : ∀ᶠ t in 𝓝[<] (0 : Real), ‖P ((1 + t) • (p : E2))‖ < 1) :
    ∃ G : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
      G '' closedBall (0 : E2) 1 = closedBall (0 : E2) 1 ∧
      G '' ball (0 : E2) 1 = ball (0 : E2) 1 ∧
      (G : E2 → E2) =ᶠ[𝓝 (p : E2)] P := by
  obtain ⟨f, hf, aeh⟩ := qoD P p hp fq
  obtain ⟨q, hq⟩ := zv2 f p hf
  obtain ⟨H, hHq, hHc, hHb⟩ := j5t q
  have agL : ∀ᶠ z : S1 in 𝓝 p, H (z : E2) = P z := by
    filter_upwards [hq, aeh] with z hqz hfz
    rw [hHq, hqz, hfz]
  have hlocal : ∀ᶠ x in 𝓝 (p : E2), x ∈ sphere (0 : E2) 1 → H x = P x :=
    eventually_nhdsWithin_iff.mp
      ((eventually_nhds_subtype_iff (sphere (0 : E2) 1) p (fun x => H x = P x)).mp agL)
  let k : E2 → E2 := fun x => H.symm (P x)
  have fdM : ContDiffOn Real ∞ k P.source := by
    exact H.symm.contMDiff.contDiff.comp_contDiffOn P.contMDiffOn.contDiffOn
  have bML : ∀ᶠ x in 𝓝 (p : E2), x ∈ sphere (0 : E2) 1 → k x = x := by
    filter_upwards [hlocal] with x hx
    intro hs
    change H.symm (P x) = x
    rw [← hx hs, H.symm_apply_apply]
  have hP : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ P (p : E2) :=
    ⟨P, hp, eqOn_refl _ _⟩
  have gNJ : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ k (p : E2) :=
    IsLocalDiffeomorphAt.comp (I := 𝓡 2) (J := 𝓡 2) (K := 𝓡 2) (P := E2) (n := ∞)
      hP (H.symm.isLocalDiffeomorph (P p))
  have bB0 : Injective (fderiv Real k p) := by
    rw [← mfderiv_eq_fderiv]
    exact (gNJ.mfderivToContinuousLinearEquiv (by simp)).injective
  have zwf : ∀ᶠ t in 𝓝[<] (0 : Real), ‖k ((1 + t) • (p : E2))‖ < 1 := by
    filter_upwards [lU] with t ht
    have csv : P ((1 + t) • (p : E2)) ∈ H '' ball (0 : E2) 1 := by
      rw [hHb]
      simpa only [mem_ball, dist_zero_right] using ht
    obtain ⟨x, hx, heq⟩ := csv
    change ‖H.symm (P ((1 + t) • (p : E2)))‖ < 1
    rw [← heq, H.symm_apply_apply]
    simpa only [mem_ball, dist_zero_right] using hx
  obtain ⟨G, hGc, hGb, _, cAn⟩ := zv7
    k p P.open_source hp fdM bML bB0 zwf
  refine ⟨G.trans H, ?_, ?_, ?_⟩
  · change (H ∘ G) '' closedBall (0 : E2) 1 = _
    rw [image_comp, hGc, hHc]
  · change (H ∘ G) '' ball (0 : E2) 1 = _
    rw [image_comp, hGb, hHb]
  · filter_upwards [cAn] with x hx
    change H (G x) = P x
    rw [hx]
    exact H.apply_symm_apply (P x)
end Poincare.Manifold.kG.cob
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Geometry
namespace Homeomorph
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
theorem f8.mRC {s : Set E} {C : Set F}
    {e : s ≃ₜ frontier C} (he : e.f8)
    (hC : IsCompact C) (hcv : Convex ℝ C) (hne : (interior C).Nonempty)
    (hdim : Module.finrank ℝ F = 3) {n : ℕ} (P : Polygon E (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    (hPs : P.boundary ℝ ⊆ s) (p : s) (hp : (p : E) ∉ P.boundary ℝ) :
    ∃ b c : Set E, c8 (ℝ × ℝ) b (P.boundary ℝ) ∧
      c8 (ℝ × ℝ) c (P.boundary ℝ) ∧ b ∪ c = s ∧
      b ∩ c = P.boundary ℝ ∧ (p : E) ∈ c \ P.boundary ℝ := by
  have bjN := he
  obtain ⟨f, hf, heval⟩ := bjN
  obtain ⟨g, hg, ag6⟩ := he.symm
  have hgf : LeftInvOn g f s := by
    intro x hx
    rw [← heval ⟨x, hx⟩, ← ag6, e.symm_apply_apply]
  have hfg : LeftInvOn f g (frontier C) := by
    intro y hy
    rw [← ag6 ⟨y, hy⟩, ← heval, e.apply_symm_apply]
  obtain ⟨N, R, hRi, hRs, hRb⟩ :=
    P.brO hP hinj hf hPs (hgf.injOn.mono hPs)
  have aJ4 : R.boundary ℝ ⊆ frontier C := by
    rw [hRb]
    rintro _ ⟨x, hx, rfl⟩
    rw [← heval ⟨x, hPs hx⟩]
    exact (e ⟨x, hPs hx⟩).property
  have hpR : (e p : F) ∉ R.boundary ℝ := by
    rw [hRb]
    rintro ⟨x, hx, hxp⟩
    rw [heval] at hxp
    have heq := hgf.injOn (hPs hx) p.property hxp
    exact hp (heq ▸ hx)
  have c4V := hg
  obtain ⟨K, hK, hKC, _⟩ := c4V
  obtain ⟨b, c, hb, hc, hunion, hinter, hpc⟩ :=
    K.gRk hK hC hcv hne hKC hdim R hRs hRi aJ4 (e p) hpR
  have hbC : b ⊆ frontier C := fun x hx => hunion ▸ Or.inl hx
  have hcC : c ⊆ frontier C := fun x hx => hunion ▸ Or.inr hx
  have wL : g '' R.boundary ℝ = P.boundary ℝ := by
    rw [hRb]
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
      rw [hgf (hPs hy)] at hxy
      exact hxy ▸ hy
    · intro hx
      exact ⟨f x, mem_image_of_mem f hx, hgf (hPs hx)⟩
  have hb' := hb.aqT hg hbC hfg.injOn
  have hc' := hc.aqT hg hcC hfg.injOn
  rw [wL] at hb' hc'
  refine ⟨g '' b, g '' c, hb', hc', ?_, ?_, ?_⟩
  · rw [← image_union, hunion]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← ag6 ⟨y, hy⟩]
      exact (e.symm ⟨y, hy⟩).property
    · intro hx
      refine ⟨e ⟨x, hx⟩, (e ⟨x, hx⟩).property, ?_⟩
      rw [← ag6, e.symm_apply_apply]
  · rw [← hfg.injOn.image_inter hbC hcC, hinter, wL]
  · refine ⟨⟨e p, hpc.1, ?_⟩, hp⟩
    rw [← ag6, e.symm_apply_apply]
end Homeomorph
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier]
abbrev ciE := azS F T hT ⊕ Fin (F.event T hT).w6
abbrev a9x : ciE F T hT → TopologicalSpace.Opens cZ
  | .inl x => ⟨(chartAt cZ x).target, (chartAt cZ x).open_target⟩
  | .inr _ => auW
instance gQj (j : ciE F T hT) :
    Nonempty (a9x F T hT j) := by
  cases j with
  | inl x => exact ⟨⟨chartAt cZ x x,
      (chartAt cZ x).map_source (mem_chart_source _ x)⟩⟩
  | inr i => exact coF
instance afxo (j : ciE F T hT) :
    Nonempty ↥(a9x F T hT j : Set cZ) :=
  gQj F T hT j
variable (P : ∀ i, auV F T hT i)
noncomputable def a8g (j : ciE F T hT) :
    Qb (a9x F T hT j) (azS F T hT) :=
  match j with
  | .inl x => (chartAt cZ x).symm.subtypeRestr
      (gQj F T hT (.inl x))
  | .inr i => (P i).aL8
theorem eZR (x : azS F T hT) :
    (a8g F T hT P (.inl x)).source = Set.univ := by
  change ((chartAt cZ x).symm.subtypeRestr
    (gQj F T hT (.inl x))).source = _
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  ext z
  exact iff_of_true z.property (Set.mem_univ _)
theorem f5j (x : azS F T hT) :
    IsOpenEmbedding (a8g F T hT P (.inl x)) :=
  (a8g F T hT P (.inl x)).isOpenEmbedding
    (eZR F T hT P x)
theorem gQi (j : ciE F T hT) :
    letI := (a9x F T hT j).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (a8g F T hT P j)
        (a8g F T hT P j).source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ (a8g F T hT P j).symm
        (a8g F T hT P j).target := by
  cases j with
  | inl x =>
      exact qGf (chartAt cZ x).symm
        (a9x F T hT (.inl x)) (gQj F T hT (.inl x))
        contMDiffOn_chart_symm contMDiffOn_chart
  | inr i => exact (P i).aafr
theorem aahE (j k : ciE F T hT) (hjk : j ≠ k) :
    IsClosed {q : a9x F T hT j × a9x F T hT k |
      q.1 ∈ (a8g F T hT P j).source ∧
      q.2 ∈ (a8g F T hT P k).source ∧
      a8g F T hT P j q.1 = a8g F T hT P k q.2} := by
  cases j with
  | inl x =>
      cases k with
      | inl y =>
          simp only [eZR, Set.mem_univ, true_and]
          exact isClosed_eq
            ((f5j F T hT P x).continuous.comp continuous_fst)
            ((f5j F T hT P y).continuous.comp continuous_snd)
      | inr i =>
          have h := (P i).qJ7.preimage
            (continuous_snd.prodMk
              ((f5j F T hT P x).continuous.comp continuous_fst))
          simp only [eZR, Set.mem_univ, true_and]
          change IsClosed {q : a9x F T hT (.inl x) × auW |
            q.2 ∈ (P i).aL8.source ∧
              a8g F T hT P (.inl x) q.1 = (P i).aL8 q.2}
          have hset : {q : a9x F T hT (.inl x) × auW |
              q.2 ∈ (P i).aL8.source ∧
                a8g F T hT P (.inl x) q.1 = (P i).aL8 q.2} =
              {q : a9x F T hT (.inl x) × auW |
                q.2 ∈ (P i).aL8.source ∧
                  (P i).aL8 q.2 = a8g F T hT P (.inl x) q.1} := by
            ext q
            exact and_congr Iff.rfl eq_comm
          rw [hset]
          exact h
  | inr i =>
      cases k with
      | inl y =>
          have h := (P i).qJ7.preimage
            (continuous_fst.prodMk
              ((f5j F T hT P y).continuous.comp continuous_snd))
          simp only [eZR, Set.mem_univ, true_and]
          exact h
      | inr l =>
          have hil : i ≠ l := fun h => hjk (congrArg Sum.inr h)
          have hempty : {q : auW × auW |
              q.1 ∈ (P i).aL8.source ∧ q.2 ∈ (P l).aL8.source ∧
                (P i).aL8 q.1 = (P l).aL8 q.2} = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            rintro q ⟨hx, hy, heq⟩
            exact Set.disjoint_left.mp ((P i).qI8 (P l) hil)
              ((P i).aL8.map_source hx)
              (heq.symm ▸ (P l).aL8.map_source hy)
          change IsClosed {q : auW × auW |
            q.1 ∈ (P i).aL8.source ∧ q.2 ∈ (P l).aL8.source ∧
              (P i).aL8 q.1 = (P l).aL8 q.2}
          rw [hempty]
          exact isClosed_empty
noncomputable def dXh :=
  dXb (a8g F T hT P)
abbrev bDO := Quotient (dXh F T hT P).setoid
theorem aafz : T2Space (bDO F T hT P) :=
  qGg (fun j => (a9x F T hT j : Set cZ))
    (a8g F T hT P) (aahE F T hT P)
@[implicit_reducible]
noncomputable def f5a :
    Qd cZ (bDO F T hT P) :=
  Poincare.Gluing.atE
    (fun j => (a9x F T hT j : Set cZ))
    (fun j => (a9x F T hT j).isOpen) (dXh F T hT P)
theorem mAO :
    letI := f5a F T hT P
    IsManifold (𝓡 3) ∞ (bDO F T hT P) :=
  Poincare.Gluing.aQU
    (fun j => (a9x F T hT j : Set cZ))
    (fun j => (a9x F T hT j).isOpen) (dXh F T hT P)
    (kav _ _ _ (gQi F T hT P))
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
  (S : Set (Fin (F.event T hT).w6))
noncomputable def aL9 (a : S × Bool) :
    Qb auW (aEE F T hT P S) :=
  ((((P a.1.val).cLh a.2).subtypeRestr coF).symm.subtypeRestr
    (iKE F T hT P S a.1.val a.2)).symm
theorem eA8 (a : S × Bool) :
    (aL9 F T hT P S a).source = {x : auW | 1 < ‖x.val‖} := by
  rw [aL9, qFT _ _ _ _ _
    (mAi F T hT P S a.1.val a.2)]
  ext x
  change (1 < ‖x.val‖ ∧ ‖x.val‖ < 2) ↔ 1 < ‖x.val‖
  exact and_iff_left (by simpa only [auW, TopologicalSpace.Opens.mem_mk,
    Metric.mem_ball, dist_zero_right] using x.property)
theorem iKN (a : S × Bool) :
    (aL9 F T hT P S a).target =
      Subtype.val ⁻¹' ((P a.1.val).cLh a.2).target := by
  change ((((P a.1.val).cLh a.2).subtypeRestr coF).symm.subtypeRestr
    (iKE F T hT P S a.1.val a.2)).source = _
  rw [OpenPartialHomeomorph.subtypeRestr_source, OpenPartialHomeomorph.symm_source]
  rw [mAj ((P a.1.val).cLh a.2)
    auW coF]
  intro x hx
  exact Metric.mem_ball.mpr (by simpa only [dist_zero_right] using hx.2)
theorem eZD (a : S × Bool) {x : auW} (hx : 1 < ‖x.val‖) :
    (aL9 F T hT P S a x).val =
      (P a.1.val).collar (bpn a.2 (bud x.val)) := by
  have hsrc : x ∈ (aL9 F T hT P S a).source := by
    rwa [eA8]
  exact (((P a.1.val).cLh a.2).subtypeRestr
    coF).symm.subtypeRestr_symm_apply
      (iKE F T hT P S a.1.val a.2) hsrc
theorem qFU (a : S × Bool) {y : aEE F T hT P S}
    (hy : y ∈ (aL9 F T hT P S a).target) :
    ((aL9 F T hT P S a).symm y).val =
      a02 (bpn a.2 ((P a.1.val).cwa y.val)) := by
  change ((((P a.1.val).cLh a.2).subtypeRestr
    coF).symm y.val).val = _
  simp only [aL9, OpenPartialHomeomorph.symm_target,
    OpenPartialHomeomorph.subtypeRestr_source, OpenPartialHomeomorph.symm_source,
    Set.mem_preimage] at hy
  exact ((P a.1.val).cLh a.2).subtypeRestr_symm_apply coF hy
theorem qFV (a : S × Bool) :
    IsClosed {q : auW × aEE F T hT P S |
      q.1 ∈ (aL9 F T hT P S a).source ∧
        aL9 F T hT P S a q.1 = q.2} := by
  have hC : ContinuousOn ((P a.1.val).collar ∘ bpn a.2)
      (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) :=
    ((fr5 F T hT a.1.val (P a.1.val).anr
      (P a.1.val).bQE (P a.1.val).ccL).comp
      (bpn a.2).contMDiff.contMDiffOn
      (fun z hz => (dW5 a.2 z).mpr hz)).continuousOn
  have hc (z : aZ) :
      ((P a.1.val).collar ∘ bpn a.2) (z, 0) ∈ cUM F T hT P S := by
    rw [Function.comp_apply, z8q]
    exact Set.mem_iUnion.mpr ⟨a.1, (z, 0), by simp, rfl⟩
  have h := qFW _ hC hc
  have heq : {q : auW × aEE F T hT P S |
      q.1 ∈ (aL9 F T hT P S a).source ∧
        aL9 F T hT P S a q.1 = q.2} =
      {q : auW × aEE F T hT P S |
        1 < ‖q.1.val‖ ∧ (P a.1.val).collar
          (bpn a.2 (bud q.1.val)) = q.2.val} := by
    ext q
    rw [Set.mem_setOf_eq, eA8]
    change (1 < ‖q.1.val‖ ∧ aL9 F T hT P S a q.1 = q.2) ↔ _
    constructor
    · rintro ⟨hx, hxy⟩
      exact ⟨hx, (eZD F T hT P S a hx).symm.trans
        (congrArg Subtype.val hxy)⟩
    · rintro ⟨hx, hxy⟩
      exact ⟨hx, Subtype.ext ((eZD F T hT P S a hx).trans hxy)⟩
  rw [heq]
  exact h
theorem qFX (a b : S × Bool) (hab : a ≠ b) :
    Disjoint (aL9 F T hT P S a).target
      (aL9 F T hT P S b).target := by
  rw [iKN, iKN]
  exact (z9F F T hT P S a b hab).preimage Subtype.val
theorem z9G (a : S × Bool) :
    letI : Nonempty auW := coF
    letI := auW.isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (aL9 F T hT P S a)
        (aL9 F T hT P S a).source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ (aL9 F T hT P S a).symm
        (aL9 F T hT P S a).target := by
  letI : Nonempty auW := coF
  letI := auW.isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
  constructor
  · have hdom : Set.MapsTo (Subtype.val : auW → cZ)
        (aL9 F T hT P S a).source ((P a.1.val).cLh a.2).source := by
      intro x hx
      rw [eA8] at hx
      exact ⟨hx, by simpa only [auW, TopologicalSpace.Opens.mem_mk,
        Metric.mem_ball, dist_zero_right] using x.property⟩
    have hs := ((P a.1.val).qFi a.2).comp
      (contMDiff_isOpenEmbedding (I := 𝓡 3) (n := ∞)
        auW.isOpen.isOpenEmbedding_subtypeVal).contMDiffOn hdom
    have hcoe : ContMDiffOn (𝓡 3) (𝓡 3) ∞
        (Subtype.val ∘ aL9 F T hT P S a)
        (aL9 F T hT P S a).source :=
      hs.congr (fun x hx => eZD F T hT P S a
        (by rwa [eA8] at hx))
    intro x hx
    exact (ContMDiffWithinAt.subtypeVal_comp_iff (aEE F T hT P S)
      (aL9 F T hT P S a) (aL9 F T hT P S a).source x).mp
        (hcoe x hx)
  · have hdom : Set.MapsTo
        (Subtype.val : aEE F T hT P S → (F.slice (F.event T hT).kQ).carrier)
        (aL9 F T hT P S a).target ((P a.1.val).cLh a.2).target := by
      intro y hy
      rwa [iKN] at hy
    have hs := ((P a.1.val).qFj a.2).comp
      contMDiff_subtype_val.contMDiffOn hdom
    have hrange (y : aEE F T hT P S)
        (hy : y ∈ (aL9 F T hT P S a).target) :
        a02 (bpn a.2 ((P a.1.val).cwa y.val)) ∈
          Set.range (Subtype.val : auW → cZ) :=
      ⟨(aL9 F T hT P S a).symm y,
        qFU F T hT P S a hy⟩
    have hcomp := (contMDiffOn_isOpenEmbedding_symm (I := 𝓡 3) (n := ∞)
      auW.isOpen.isOpenEmbedding_subtypeVal).comp hs hrange
    apply hcomp.congr
    intro y hy
    apply Subtype.ext
    exact (qFU F T hT P S a hy).trans
      (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_right_inv
        (f := (Subtype.val : auW → cZ))
        (h := auW.isOpen.isOpenEmbedding_subtypeVal) (hrange y hy)).symm
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open CategoryTheory Limits TopologicalSpace Set
open scoped Manifold ContDiff Topology
universe u
namespace Poincare.Topology
theorem zYi
    {X : Type} [Qc X] [T2Space X] [CompactSpace X]
    [Qd (Qa Real (Fin 3)) X]
    [SimplyConnectedSpace X] :
    IsZero (ayQ X 2) := by
  classical
  let : LocallyCompactSpace X :=
    ChartedSpace.locallyCompactSpace (Qa Real (Fin 3)) X
  let x0 : X := Classical.choice (inferInstance : Nonempty X)
  obtain ⟨aln, iJG, avN⟩ :=
    eyw x0
  let hDX : ∀ K : Set X, IsCompact K → aTK K 3 :=
    fun K hK => (edE K hK).2
  let U : X → Set X := fun x => (chartAt (Qa Real (Fin 3)) x).source
  have hU (x : X) : IsOpen (U x) :=
    (chartAt (Qa Real (Fin 3)) x).open_source
  have lC (x : X) (W : Set X) (hW : IsOpen W) (hWx : W ⊆ U x) :
      cv5 hDX aln avN W hW :=
    zYj hDX aln avN iJG
      (chartAt (Qa Real (Fin 3)) x) W hW hWx
  have hfinite (s : Finset X) :
      ∀ (W : Set X) (hW : IsOpen W), W ⊆ ⋃ x ∈ s, U x →
        cv5 hDX aln avN W hW := by
    induction s using Finset.induction_on with
    | empty =>
        intro W hW hWs
        apply lC x0 W hW
        intro x hx
        have h := hWs hx
        simp at h
    | @insert x s hx ih =>
        intro W hW hWs
        let S : Set X := ⋃ y ∈ s, U y
        have hS : IsOpen S := isOpen_biUnion fun y _ => hU y
        have hleft := lC x (W ∩ U x) (hW.inter (hU x)) inter_subset_right
        have hright := ih (W ∩ S) (hW.inter hS) inter_subset_right
        have hinter := lC x ((W ∩ U x) ∩ (W ∩ S))
          ((hW.inter (hU x)).inter (hW.inter hS))
          (fun _ hz => hz.1.2)
        have a85 := qAN hDX aln avN
          (W ∩ U x) (W ∩ S) (hW.inter (hU x)) (hW.inter hS)
          hleft hright hinter
        have hset : (W ∩ U x) ∪ (W ∩ S) = W := by
          apply subset_antisymm
          · rintro y (hy | hy)
            · exact hy.1
            · exact hy.1
          · intro y hy
            have hmem : y ∈ U x ∪ S := by
              simpa only [Finset.set_biUnion_insert] using hWs hy
            rcases hmem with hmem | hmem
            · exact Or.inl ⟨hy, hmem⟩
            · exact Or.inr ⟨hy, hmem⟩
        simpa only [hset] using a85
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU (by
    intro x _
    exact mem_iUnion.mpr ⟨x, mem_chart_source (Qa Real (Fin 3)) x⟩)
  have oL := hfinite s univ isOpen_univ hs
  let e := Homeomorph.Set.univ X
  let : CompactSpace (univ : Set X) := e.symm.compactSpace
  let : SimplyConnectedSpace (univ : Set X) :=
    e.toHomotopyEquiv.simplyConnectedSpace
  let : LocallyCompactSpace (univ : Set X) := isOpen_univ.locallyCompactSpace
  let d1 := bJW
    (an8 univ hDX isOpen_univ)
    (akm isOpen_univ aln)
    (an9 isOpen_univ aln avN)
  let : Epi d1 := oL.1
  have hzero : IsZero (ayQ (univ : Set X) 2) :=
    IsZero.of_epi d1 (zYk (univ : Set X))
  have hsub : Subsingleton (ayQ (univ : Set X) 2) :=
    ModuleCat.subsingleton_of_isZero hzero
  refine ModuleCat.isZero_iff_subsingleton.mpr ⟨?_⟩
  intro a b
  apply (mxs e 2).symm.injective
  exact @Subsingleton.elim _ hsub _ _
theorem zYh
    {M : Type u} [Qc M] [T2Space M] [CompactSpace M]
    [Qd (Qa Real (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [SimplyConnectedSpace M] :
    IsZero (ayQ M 2) := by
  obtain ⟨I, horder, hfinite, ⟨e⟩, _⟩ :=
    frJ (M := M)
  let := horder
  let := hfinite
  let X := (aJm I).space
  let : T2Space X := e.isEmbedding.t2Space
  let : CompactSpace X := e.symm.compactSpace
  let : Qd (Qa Real (Fin 3)) X := e.symm.chartedSpace
  let : SimplyConnectedSpace X := e.toHomotopyEquiv.simplyConnectedSpace
  have hzero := zYi (X := X)
  have hsub : Subsingleton (ayQ X 2) :=
    ModuleCat.subsingleton_of_isZero hzero
  refine ModuleCat.isZero_iff_subsingleton.mpr ⟨?_⟩
  intro a b
  apply (mxs e 2).symm.injective
  exact @Subsingleton.elim _ hsub _ _
end Poincare.Topology
end
end
section
open Set
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT.Topology.Surface
private theorem adPr
    {M : Type*} [Qc M]
    (F : Qb (Qa ℝ (Fin 2)) M) {A B : Set M}
    (hA : A ⊆ F.target) (hAr : closure (interior A) = A)
    (hBr : closure (interior B) = B) {q : M} (hq : q ∈ A ∩ B)
    (hpoint : A ∩ B ⊆ {q}) : q ∈ frontier A ∧ q ∈ frontier B := by
  have hd : Disjoint (interior A) (interior B) := by
    apply disjoint_left.mpr
    intro z hzA hzB
    have hopen := F.symm.isOpen_image_of_subset_source
      (isOpen_interior.inter isOpen_interior)
      (show interior A ∩ interior B ⊆ F.target from fun _ hz => hA (interior_subset hz.1))
    have hsub : F.symm '' (interior A ∩ interior B) ⊆ {F.symm q} := by
      rintro _ ⟨w, hw, rfl⟩
      exact congrArg F.symm (mem_singleton_iff.mp
        (hpoint ⟨interior_subset hw.1, interior_subset hw.2⟩))
    have h := hopen.subset_interior_iff.mpr hsub
    rw [interior_singleton] at h
    exact h ⟨z, ⟨hzA, hzB⟩, rfl⟩
  have hdA := hd.closure_right isOpen_interior
  have hdB := hd.closure_left isOpen_interior
  rw [hBr] at hdA
  rw [hAr] at hdB
  exact ⟨⟨subset_closure hq.1, fun h => disjoint_left.mp hdA h hq.2⟩,
    ⟨subset_closure hq.2, fun h => disjoint_left.mp hdB hq.1 h⟩⟩
private theorem r4y
    {M : Type*} [Qc M] [T2Space M]
    [Qd (Qa ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    (f g : auq M)
    (F G : Qb (Qa ℝ (Fin 2)) M)
    (b c : AffineBasis (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hf : f.carrier = F '' convexHull ℝ (range b))
    (hg : g.carrier = G '' convexHull ℝ (range c))
    (hff : frontier f.carrier = F '' frontier (convexHull ℝ (range b)))
    (hgf : frontier g.carrier = G '' frontier (convexHull ℝ (range c)))
    (hfb : ∀ k : Fin 3, (f.boundary k).map '' Icc (0 : ℝ) 1 =
      (F ∘ adz (b (k.succAbove 0)) (b (k.succAbove 1))) '' Icc (0 : ℝ) 1)
    (hgb : ∀ k : Fin 3, (g.boundary k).map '' Icc (0 : ℝ) 1 =
      (G ∘ adz (c (k.succAbove 0)) (c (k.succAbove 1))) '' Icc (0 : ℝ) 1)
    (h : (∃ k l : Fin 3, f.carrier ∩ g.carrier = (f.boundary k).map '' Icc (0 : ℝ) 1 ∧
        f.carrier ∩ g.carrier = (g.boundary l).map '' Icc (0 : ℝ) 1) ∨
      (∃ q, q ∈ frontier f.carrier ∧ q ∈ frontier g.carrier ∧ f.carrier ∩ g.carrier ⊆ {q}) ∨
      Disjoint f.carrier g.carrier) : aqX F G b c := by
  rcases h with ⟨k, l, hk, hl⟩ | ⟨q, hq, hq', hsub⟩ | hd
  · apply aqX.dAT k l 0 1 0 1
      (by simp) (by simp) (by simp) (by simp)
    · simpa only [← hf, ← hg, uIcc_of_le zero_le_one, ← hfb k] using hk
    · simpa only [← hf, ← hg, uIcc_of_le zero_le_one, ← hgb l] using hl
  · exact .point q (hff ▸ hq) (hgf ▸ hq') (by simpa only [← hf, ← hg] using hsub)
  · exact .disjoint (by simpa only [← hf, ← hg] using hd)
namespace ajc
universe u
variable {M : Type u} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  {F : Qb (Qa ℝ (Fin 2)) M}
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc F lo a b ua wa ub wb ra rb)
omit [T2Space M] in
private theorem adPs {z : M} (hz : z ∈ B.ajW) :
    (m8 (B.coordinates.symm z)).1 = 1 := by
  rw [← B.cyZ] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  have sW : m8.symm (1, s) ∈ B.rE := by
    rw [B.a7A]
    simpa only [mem_ofPred_eq, m8.apply_symm_apply, mem_Icc] using
      And.intro (by simp : (1 : ℝ) ∈ Icc 0 1) hs
  rw [B.coordinates.left_inv (B.a2C sW), m8.apply_symm_apply]
omit [T2Space M] in
private theorem adPt {z : M} (hz : z ∈ B.akV) :
    (m8 (B.coordinates.symm z)).1 = 0 := by
  rw [← B.cGN] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  have sW : m8.symm (0, s) ∈ B.rE := by
    rw [B.a7A]
    simpa only [mem_ofPred_eq, m8.apply_symm_apply, mem_Icc] using
      And.intro (by simp : (0 : ℝ) ∈ Icc 0 1) hs
  rw [B.coordinates.left_inv (B.a2C sW), m8.apply_symm_apply]
omit [T2Space M] in
private theorem nxi {i : Fin B.interface.count}
    (ht : (1 : ℝ) ∈ Icc (B.cut i.castSucc) (B.cut i.succ)) : i = B.agp := by
  have ho : B.cut i.succ = B.cut (Fin.last B.interface.count) := by
    rw [B.aId]
    exact le_antisymm (by simpa using B.aof.monotone (Fin.le_last i.succ)) ht.2
  have hi := congrArg Fin.val (B.aof.injective ho)
  apply Fin.ext
  dsimp [agp]
  simp only [Fin.val_succ, Fin.val_last] at hi
  omega
omit [T2Space M] in
private theorem kzZ {i : Fin B.interface.count}
    (ht : (0 : ℝ) ∈ Icc (B.cut i.castSucc) (B.cut i.succ)) : i = B.agr := by
  have hz : B.cut i.castSucc = B.cut 0 := by
    rw [B.aJ7]
    exact le_antisymm ht.1 (by simpa using B.aof.monotone (Fin.zero_le i.castSucc))
  have hi := congrArg Fin.val (B.aof.injective hz)
  exact Fin.ext hi
omit [T2Space M] in
theorem r4z
    (i : Fin B.interface.count × Bool) (hi : i ≠ (B.agp, false)) :
    (B.face i).carrier ∩ B.ajW ⊆ {B.vertex (B.agp.succ, true)} := by
  rintro z ⟨hz, j8⟩
  have hx := B.adPs j8
  have u7 := (B.pair i.1).c8D hz
  have hlast : i.1 = B.agp := B.nxi (hx ▸ u7.1)
  rcases i with ⟨i, side⟩
  dsimp at hlast
  subst i
  cases side
  · exact False.elim (hi rfl)
  · have hlast : B.agp.succ = Fin.last B.interface.count := by
      apply Fin.ext
      dsimp [agp]
      have hn := B.interface.count_pos
      omega
    have hz' := (B.pair B.agp).fbN hz
      (by simpa only [hlast, B.aId] using hx)
    simpa only [vertex, ↓reduceIte, mem_singleton_iff,
      (B.a1s B.agp).2] using hz'
omit [T2Space M] in
theorem r4A
    (i : Fin B.interface.count × Bool) (hi : i ≠ (B.agr, true)) :
    (B.face i).carrier ∩ B.akV ⊆ {B.vertex (B.agr.castSucc, false)} := by
  rintro z ⟨hz, j8⟩
  have hx := B.adPt j8
  have u7 := (B.pair i.1).c8D hz
  have fO : i.1 = B.agr := B.kzZ (hx ▸ u7.1)
  rcases i with ⟨i, side⟩
  dsimp at fO
  subst i
  cases side
  · have fO : B.agr.castSucc = 0 := rfl
    have hz' := (B.pair B.agr).fGr hz
      (by simpa only [fO, B.aJ7] using hx)
    exact hz'
  · exact False.elim (hi rfl)
variable {G : Qb (Qa ℝ (Fin 2)) M}
  {lo' : ℝ → ℝ} {a' b' ua' wa' ub' wb' ra' rb' : ℝ}
  (B' : ajc G lo' a' b' ua' wa' ub' wb' ra' rb')
theorem adPu
    (hinter : B.carrier ∩ B'.carrier = B.ajW) (j8 : B.ajW = B'.akV) :
    (B.pair B.agp).lower.carrier ∩ (B'.pair B'.agr).upper.carrier = B.ajW ∧
    (B.pair B.agp).lower.carrier ∩ (B'.pair B'.agr).upper.carrier =
      ((B.pair B.agp).lower.boundary 0).map '' Icc (0 : ℝ) 1 ∧
    (B.pair B.agp).lower.carrier ∩ (B'.pair B'.agr).upper.carrier =
      ((B'.pair B'.agr).upper.boundary 2).map '' Icc (0 : ℝ) 1 := by
  have heq : (B.pair B.agp).lower.carrier ∩
      (B'.pair B'.agr).upper.carrier = B.ajW := by
    apply subset_antisymm
    · rw [← hinter]
      exact inter_subset_inter
        (subset_iUnion (fun i => (B.face i).carrier) (B.agp, false))
        (subset_iUnion (fun i => (B'.face i).carrier) (B'.agr, true))
    · intro q hq
      constructor
      · exact (B.pair B.agp).lower.aoL.frontier_subset
          ((B.pair B.agp).lower.aPE 0
            (B.ffy.symm ▸ hq))
      · have hq' : q ∈ B'.akV := j8 ▸ hq
        exact (B'.pair B'.agr).upper.aoL.frontier_subset
          ((B'.pair B'.agr).upper.aPE 2
            (B'.fbO.symm ▸ hq'))
  exact ⟨heq, heq.trans B.ffy.symm, heq.trans (j8.trans B'.fbO.symm)⟩
theorem adPv
    (hinter : B.carrier ∩ B'.carrier = B.ajW) (j8 : B.ajW = B'.akV)
    (i : Fin B.interface.count × Bool) (j : Fin B'.interface.count × Bool) :
    (∃ k l : Fin 3,
      (B.face i).carrier ∩ (B'.face j).carrier =
        ((B.face i).boundary k).map '' Icc (0 : ℝ) 1 ∧
      (B.face i).carrier ∩ (B'.face j).carrier =
        ((B'.face j).boundary l).map '' Icc (0 : ℝ) 1) ∨
    (∃ q : M, q ∈ frontier (B.face i).carrier ∧ q ∈ frontier (B'.face j).carrier ∧
      (B.face i).carrier ∩ (B'.face j).carrier ⊆ {q}) ∨
    Disjoint (B.face i).carrier (B'.face j).carrier := by
  have hsub : (B.face i).carrier ∩ (B'.face j).carrier ⊆ B.ajW := by
    rw [← hinter]
    exact inter_subset_inter (subset_iUnion (fun i => (B.face i).carrier) i)
      (subset_iUnion (fun j => (B'.face j).carrier) j)
  have cW (q : M) (hq : q ∈ (B.face i).carrier ∩ (B'.face j).carrier) :
      q ∈ frontier (B.face i).carrier ∧ q ∈ frontier (B'.face j).carrier := by
    have hB : q ∈ frontier B.carrier := B.b9t (Or.inr (hsub hq))
    have hB' : q ∈ frontier B'.carrier :=
      B'.b9t (Or.inl (Or.inr (j8 ▸ hsub hq)))
    exact ⟨⟨subset_closure hq.1, fun h => hB.2 (interior_mono (subset_iUnion _ i) h)⟩,
      ⟨subset_closure hq.2, fun h => hB'.2 (interior_mono (subset_iUnion _ j) h)⟩⟩
  by_cases hi : i = (B.agp, false)
  · by_cases hj : j = (B'.agr, true)
    · subst i j
      exact Or.inl ⟨0, 2, (B.adPu B' hinter j8).2⟩
    · have hpoint : (B.face i).carrier ∩ (B'.face j).carrier ⊆
          {B'.vertex (B'.agr.castSucc, false)} :=
        fun _ hq => B'.r4A j hj ⟨hq.2, j8 ▸ hsub hq⟩
      by_cases hnonempty : ((B.face i).carrier ∩ (B'.face j).carrier).Nonempty
      · obtain ⟨q, hq⟩ := hnonempty
        exact Or.inr (Or.inl ⟨q, (cW q hq).1, (cW q hq).2,
          fun z hz => (mem_singleton_iff.mp (hpoint hz)).trans
            (mem_singleton_iff.mp (hpoint hq)).symm⟩)
      · exact Or.inr (Or.inr (disjoint_iff_inter_eq_empty.mpr
          (not_nonempty_iff_eq_empty.mp hnonempty)))
  · have hpoint : (B.face i).carrier ∩ (B'.face j).carrier ⊆
        {B.vertex (B.agp.succ, true)} :=
      fun _ hq => B.r4z i hi ⟨hq.1, hsub hq⟩
    by_cases hnonempty : ((B.face i).carrier ∩ (B'.face j).carrier).Nonempty
    · obtain ⟨q, hq⟩ := hnonempty
      exact Or.inr (Or.inl ⟨q, (cW q hq).1, (cW q hq).2,
        fun z hz => (mem_singleton_iff.mp (hpoint hz)).trans
          (mem_singleton_iff.mp (hpoint hq)).symm⟩)
    · exact Or.inr (Or.inr (disjoint_iff_inter_eq_empty.mpr
        (not_nonempty_iff_eq_empty.mp hnonempty)))
theorem adPw
    (i j : Fin B.interface.count × Bool) (hij : i ≠ j) :
    aqX (B.adI i) (B.adI j)
      (B.aa5 i) (B.aa5 j) := by
  apply r4y
    (B.face i) (B.face j) _ _ _ _
    (B.aLP i) (B.aLP j)
    (B.c0p i) (B.c0p j)
    (B.ckQ i) (B.ckQ j)
  rcases B.kRV i j hij with ⟨k, l, u6, hinter⟩ | ⟨v, hv⟩
  · exact Or.inl ⟨k, l, hinter, hinter.trans
      (congrArg (fun e : aVx M => e.map '' Icc (0 : ℝ) 1) u6)⟩
  · by_cases hnonempty : ((B.face i).carrier ∩ (B.face j).carrier).Nonempty
    · obtain ⟨q, hq⟩ := hnonempty
      have hpoint : (B.face i).carrier ∩ (B.face j).carrier ⊆ {q} :=
        fun _ hz => (mem_singleton_iff.mp (hv hz)).trans (mem_singleton_iff.mp (hv hq)).symm
      have l7 (i : Fin B.interface.count × Bool) :
          closure (interior (B.face i).carrier) = (B.face i).carrier := by
        rw [B.aLP i]
        exact ckN _ _ (B.bdy i)
      have cW := adPr B.coordinates
        ((subset_iUnion (fun i => (B.face i).carrier) i).trans B.dys)
        (l7 i) (l7 j) hq hpoint
      exact Or.inr (Or.inl ⟨q, cW.1, cW.2, hpoint⟩)
    · exact Or.inr (Or.inr (disjoint_iff_inter_eq_empty.mpr
        (not_nonempty_iff_eq_empty.mp hnonempty)))
end ajc
namespace afO
universe u
variable {M : Type u} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  {D : afO (M := M)} {e : D.ajr} {R : D.regions}
  {C : Qb (Qa ℝ (Fin 2)) M} {a b : ℝ}
namespace aGE.aPD
variable {S : D.aGE e R C a b}
  {aWZ aVw : Qa ℝ (Fin 2)} (K : S.aPD aWZ aVw)
  {δ r : ℝ}
  (B : ∀ i : Fin S.count, (S.piece i).azF (K.atz i) δ r r)
theorem r4B (i j : Fin S.count) (hij : i.succ = j.castSucc)
    (aDB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ z w : ℝ, |z| < δ → |w| < δ →
        (S.piece i).strip (K.atz i) (t, z) =
          (S.piece j).strip (K.atz j) (s, w) → t = 1 ∧ s = 0)
    (v : Fin (B i).faces.interface.count × Bool)
    (w : Fin (B j).faces.interface.count × Bool) :
    (∃ k l : Fin 3,
      ((B i).faces.face v).carrier ∩ ((B j).faces.face w).carrier =
        (((B i).faces.face v).boundary k).map '' Icc (0 : ℝ) 1 ∧
      ((B i).faces.face v).carrier ∩ ((B j).faces.face w).carrier =
        (((B j).faces.face w).boundary l).map '' Icc (0 : ℝ) 1) ∨
    (∃ q : M, q ∈ frontier ((B i).faces.face v).carrier ∧
      q ∈ frontier ((B j).faces.face w).carrier ∧
      ((B i).faces.face v).carrier ∩ ((B j).faces.face w).carrier ⊆ {q}) ∨
    Disjoint ((B i).faces.face v).carrier ((B j).faces.face w).carrier := by
  have hinter : (B i).faces.carrier ∩ (B j).faces.carrier = (B i).faces.ajW := by
    rw [K.nwX B i j hij aDB, (B i).ho6 (S.aAR i).le]
    simp only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply]
  have j8 : (B i).faces.ajW = (B j).faces.akV := by
    have h := K.kRT B i j hij
    simpa only [ajc.aVu, ↓reduceIte, Bool.false_eq_true] using h
  exact (B i).faces.adPv (B j).faces hinter j8 v w
end aGE.aPD
variable (D)
  (chart : D.regions → D.centers) (cut : D.ajr → Bool → ℝ)
  (S : ∀ p : D.aoB,
    D.aGE p.1.2 p.1.1
      (chartAt (Qa ℝ (Fin 2)) (chart p.1.1 : M)).symm
      (cut p.1.2 false) (1 - cut p.1.2 true))
  {aWZ aVw : D.aoB → Qa ℝ (Fin 2)}
  (K : ∀ p, (S p).aPD (aWZ p) (aVw p)) {δ r : ℝ}
  (B : ∀ p i, ((S p).piece i).azF ((K p).atz i) δ r r)
omit [T2Space M] in
theorem r4C
    (aDB : ∀ i j : D.aGD chart cut S,
      D.elg chart cut S i j → Disjoint
        (((S i.1).piece i.2).strip ((K i.1).atz i.2) '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-δ) δ))
        (((S j.1).piece j.2).strip ((K j.1).atz j.2) '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-δ) δ)))
    (i j : D.aGD chart cut S)
    (hij : D.elg chart cut S i j)
    (v : Fin (B i.1 i.2).faces.interface.count × Bool)
    (w : Fin (B j.1 j.2).faces.interface.count × Bool) :
    Disjoint ((B i.1 i.2).faces.face v).carrier ((B j.1 j.2).faces.face w).carrier :=
  (aDB i j hij).mono
    ((subset_iUnion (fun v => ((B i.1 i.2).faces.face v).carrier) v).trans
      (B i.1 i.2).kAm)
    ((subset_iUnion (fun w => ((B j.1 j.2).faces.face w).carrier) w).trans
      (B j.1 j.2).kAm)
theorem adPx
    (fAo : ∀ p (i j : Fin (S p).count), i.succ = j.castSucc →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ z w : ℝ, |z| < δ → |w| < δ →
          ((S p).piece i).strip ((K p).atz i) (t, z) =
            ((S p).piece j).strip ((K p).atz j) (s, w) → t = 1 ∧ s = 0)
    (aDB : ∀ i j : D.aGD chart cut S,
      D.elg chart cut S i j → Disjoint
        (((S i.1).piece i.2).strip ((K i.1).atz i.2) '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-δ) δ))
        (((S j.1).piece j.2).strip ((K j.1).atz j.2) '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-δ) δ)))
    (i j : D.aGD chart cut S) (hne : i ≠ j)
    (wD : i.1.1.1 = j.1.1.1)
    (v : Fin (B i.1 i.2).faces.interface.count × Bool)
    (w : Fin (B j.1 j.2).faces.interface.count × Bool) :
    (∃ k l : Fin 3,
      ((B i.1 i.2).faces.face v).carrier ∩ ((B j.1 j.2).faces.face w).carrier =
        (((B i.1 i.2).faces.face v).boundary k).map '' Icc (0 : ℝ) 1 ∧
      ((B i.1 i.2).faces.face v).carrier ∩ ((B j.1 j.2).faces.face w).carrier =
        (((B j.1 j.2).faces.face w).boundary l).map '' Icc (0 : ℝ) 1) ∨
    (∃ q : M, q ∈ frontier ((B i.1 i.2).faces.face v).carrier ∧
      q ∈ frontier ((B j.1 j.2).faces.face w).carrier ∧
      ((B i.1 i.2).faces.face v).carrier ∩ ((B j.1 j.2).faces.face w).carrier ⊆ {q}) ∨
    Disjoint ((B i.1 i.2).faces.face v).carrier ((B j.1 j.2).faces.face w).carrier := by
  by_cases he : i.1.1.2 = j.1.1.2
  · have hp : i.1 = j.1 := Subtype.ext (Prod.ext wD he)
    rcases i with ⟨p, i⟩
    rcases j with ⟨q, j⟩
    dsimp at hp
    subst q
    have hij : i ≠ j := fun h => hne (h ▸ rfl)
    by_cases hnext : i.succ = j.castSucc
    · exact (K p).r4B (B p) i j hnext (fAo p i j hnext) v w
    by_cases aeH : j.succ = i.castSucc
    · rcases (K p).r4B (B p) j i aeH (fAo p j i aeH) w v
        with ⟨k, l, hk, hl⟩ | ⟨z, hz, hz', hpoint⟩ | hdisjoint
      · exact Or.inl ⟨l, k, by rw [inter_comm]; exact hl, by rw [inter_comm]; exact hk⟩
      · exact Or.inr (Or.inl ⟨z, hz', hz, by rwa [inter_comm]⟩)
      · exact Or.inr (Or.inr hdisjoint.symm)
    have o8 : i.val + 1 < j.val ∨ j.val + 1 < i.val := by
      have rfH : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hn : i.val + 1 ≠ j.val := fun h => hnext (Fin.ext h)
      have hp : j.val + 1 ≠ i.val := fun h => aeH (Fin.ext h)
      omega
    exact Or.inr (Or.inr (D.r4C chart cut S K B aDB
      ⟨p, i⟩ ⟨p, j⟩ (Or.inr ⟨rfl, o8⟩) v w))
  · exact Or.inr (Or.inr (D.r4C chart cut S K B aDB
      i j (Or.inl he) v w))
theorem adPy
    (fAo : ∀ p (i j : Fin (S p).count), i.succ = j.castSucc →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ z w : ℝ, |z| < δ → |w| < δ →
          ((S p).piece i).strip ((K p).atz i) (t, z) =
            ((S p).piece j).strip ((K p).atz j) (s, w) → t = 1 ∧ s = 0)
    (aDB : ∀ i j : D.aGD chart cut S,
      D.elg chart cut S i j → Disjoint
        (((S i.1).piece i.2).strip ((K i.1).atz i.2) '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-δ) δ))
        (((S j.1).piece j.2).strip ((K j.1).atz j.2) '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-δ) δ)))
    (i j : D.aGD chart cut S) (hne : i ≠ j)
    (wD : i.1.1.1 = j.1.1.1)
    (v : Fin (B i.1 i.2).faces.interface.count × Bool)
    (w : Fin (B j.1 j.2).faces.interface.count × Bool) :
    aqX
      ((B i.1 i.2).faces.adI v) ((B j.1 j.2).faces.adI w)
      ((B i.1 i.2).faces.aa5 v) ((B j.1 j.2).faces.aa5 w) :=
  r4y
    ((B i.1 i.2).faces.face v) ((B j.1 j.2).faces.face w) _ _ _ _
    ((B i.1 i.2).faces.aLP v)
    ((B j.1 j.2).faces.aLP w)
    ((B i.1 i.2).faces.c0p v)
    ((B j.1 j.2).faces.c0p w)
    ((B i.1 i.2).faces.ckQ v)
    ((B j.1 j.2).faces.ckQ w)
    (D.adPx chart cut S K B fAo aDB i j hne wD v w)
end afO
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.Curves Poincare.Topology.Plane.anf
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
namespace ajc
variable {F : Qb Plane M} {lo : ℝ → ℝ}
  {a b ua wa ub wb ra rb : ℝ} (B : ajc F lo a b ua wa ub wb ra rb)
include B in
omit [T2Space M] in
theorem adPg :
    m8.symm '' segment ℝ (b, lo b) (b + rb * ub, lo b + rb * wb) ⊆ F.source := by
  rintro z ⟨q, hq, rfl⟩
  have he : (b + rb * ub, lo b + rb * wb) = (b, lo b) + rb • (ub, wb) := by
    ext <;> simp [smul_eq_mul]
  rw [he, ← B.cuts.right.kzj (b, lo b) (ub, wb)
    B.erL.le B.interface.ce2] at hq
  obtain ⟨h, hh, rfl⟩ := hq
  have htarget : h ∈ B.cuts.right.parameter.target := by
    rw [← B.cuts.right.nvS B.erL.le B.interface.ce2] at hh
    obtain ⟨v, hv, rfl⟩ := hh
    exact B.cuts.right.parameter.map_source
      (B.cuts.right.ffx B.interface.ce2 hv)
  have sW : m8.symm (1, h) ∈ B.rE := by
    rw [B.a7A]
    simp only [mem_ofPred_eq, m8.apply_symm_apply]
    exact ⟨by simp, hh.1, B.crF.symm ▸ hh.2⟩
  have hs := (B.a2C sW).2
  change m8.symm
    (B.cuts.coordinates B.acq B.ajT
      (m8 (m8.symm (1, h)))) ∈ F.source at hs
  rw [m8.apply_symm_apply, B.cuts.a33, fbv,
    B.cuts.right.eJS htarget] at hs
  exact hs
omit [T2Space M] in
theorem adPh (i : Fin B.interface.count) :
    B.vertex (i.succ, true) = ((B.pair i).upper.boundary 0).map 1 := by
  rw [(B.pair i).kzY]
  simp only [one_mul, add_sub_cancel, vertex, if_true]
  change B.coordinates (m8.symm (B.cut i.succ, B.interface.height i.succ)) =
    B.coordinates (m8.symm (B.cut i.succ, B.aur i (B.cut i.succ)))
  rw [(B.a1s i).2]
omit [T2Space M] in
theorem oIB (i : Fin B.interface.count) :
    B.vertex (i.succ, true) = ((B.pair i).lower.boundary 0).map 1 := by
  rw [(B.pair i).right_edge]
  simp only [sub_zero, one_mul, zero_add, vertex, if_true]
  change B.coordinates (m8.symm (B.cut i.succ, B.interface.height i.succ)) =
    B.coordinates (m8.symm (B.cut i.succ, B.aur i (B.cut i.succ)))
  rw [(B.a1s i).2]
end ajc
namespace afO.aE6.azF
variable {D : afO (M := M)} {e : D.ajr} {R : D.regions}
  {C : Qb Plane M} {a b : ℝ}
  {G : D.aE6 e R C a b} {ua wa ub wb : ℝ}
  {P : aF9 G.lower (G.parameter a) (G.parameter b) ua wa ub wb}
  {δ ra rb : ℝ} (B : G.azF P δ ra rb)
noncomputable def ajX (i : Fin (B.faces.interface.count + 1)) : Plane :=
  G.frame.symm (B.faces.interface.cut i,
    G.lower (B.faces.interface.cut i) + B.faces.interface.height i)
noncomputable def i8R (_B : G.azF P δ ra rb) : Plane :=
  G.frame.symm (G.parameter b, G.lower (G.parameter b))
noncomputable def i8S (_B : G.azF P δ ra rb) : Plane :=
  G.frame.symm (G.parameter b + rb * ub, G.lower (G.parameter b) + rb * wb)
omit [T2Space M] in
private theorem r4r (p q : ℝ × ℝ) :
    (fun z => cy1 C G.frame (m8.symm z)) ''
      segment ℝ p q = C '' segment ℝ (G.frame.symm p) (G.frame.symm q) := by
  have he : (fun z => cy1 C G.frame (m8.symm z)) =
      C ∘ G.frame.symm := by
    funext z
    rw [d4B, m8.apply_symm_apply]
    rfl
  rw [he]
  change (fun z => C (G.frame.symm z)) '' segment ℝ p q = _
  rw [← image_image (g := C) (f := G.frame.symm)]
  exact congrArg (fun S => C '' S)
    (image_segment ℝ G.frame.symm.toLinearMap.toAffineMap p q)
omit [T2Space M] in
private theorem r4s (p q : ℝ × ℝ) :
    G.frame.symm '' segment ℝ p q = segment ℝ (G.frame.symm p) (G.frame.symm q) :=
  image_segment ℝ G.frame.symm.toLinearMap.toAffineMap p q
omit [T2Space M] in
theorem hw5 (i : Fin B.faces.interface.count) :
    C '' segment ℝ (B.ajX i.castSucc) (B.ajX i.succ) =
      ((B.faces.pair i).upper.boundary 0).map '' Icc (0 : ℝ) 1 := by
  rw [B.faces.jyt, r4r]
  rfl
omit [T2Space M] in
theorem r4t :
    C '' segment ℝ B.i8R B.i8S =
      ((B.faces.pair B.faces.agp).lower.boundary 0).map '' Icc (0 : ℝ) 1 := by
  rw [B.faces.ffy, r4r]
  rfl
omit [T2Space M] in
theorem hwY (i : Fin B.faces.interface.count) :
    segment ℝ (B.ajX i.castSucc) (B.ajX i.succ) ⊆ C.source := by
  have hs := B.faces.r4u i
  have himage := r4s (G := G)
    (B.faces.interface.cut i.castSucc,
      G.lower (B.faces.interface.cut i.castSucc) + B.faces.interface.height i.castSucc)
    (B.faces.interface.cut i.succ,
      G.lower (B.faces.interface.cut i.succ) + B.faces.interface.height i.succ)
  change segment ℝ (G.frame.symm _) (G.frame.symm _) ⊆ C.source
  rw [← himage]
  rintro z ⟨q, hq, rfl⟩
  have h := (hs ⟨q, hq, rfl⟩).2
  change G.frame.symm (m8 (m8.symm q)) ∈ C.source at h
  simpa only [m8.apply_symm_apply] using h
omit [T2Space M] in
theorem adPi :
    segment ℝ B.i8R B.i8S ⊆ C.source := by
  have hs := B.faces.adPg
  have himage := r4s (G := G)
    (G.parameter b, G.lower (G.parameter b))
    (G.parameter b + rb * ub, G.lower (G.parameter b) + rb * wb)
  change segment ℝ (G.frame.symm _) (G.frame.symm _) ⊆ C.source
  rw [← himage]
  rintro z ⟨q, hq, rfl⟩
  have h := (hs ⟨q, hq, rfl⟩).2
  change G.frame.symm (m8 (m8.symm q)) ∈ C.source at h
  simpa only [m8.apply_symm_apply] using h
noncomputable def cyW (i : Fin B.faces.interface.count) : Plane →ᵃ[ℝ] ℝ :=
  Classical.choose (Poincare.Topology.Plane.dQE
    (B.ajX i.castSucc) (B.ajX i.succ))
noncomputable def i8T : Plane →ᵃ[ℝ] ℝ :=
  Classical.choose (Poincare.Topology.Plane.dQE
    B.i8R B.i8S)
omit [T2Space M] in
theorem fGs (i : Fin B.faces.interface.count) :
    Function.Surjective (B.cyW i) ∧
      segment ℝ (B.ajX i.castSucc) (B.ajX i.succ) ⊆
        {z | B.cyW i z = 0} :=
  Classical.choose_spec (Poincare.Topology.Plane.dQE _ _)
omit [T2Space M] in
theorem r4v : Function.Surjective B.i8T ∧
    segment ℝ B.i8R B.i8S ⊆ {z | B.i8T z = 0} :=
  Classical.choose_spec (Poincare.Topology.Plane.dQE _ _)
noncomputable def cyX : List (Plane →ᵃ[ℝ] ℝ) :=
  [cAj B.bfb, B.bfb.coord 1,
    B.bfb.coord 2, B.i8T] ++ List.ofFn B.cyW
private theorem i8U (T : vE) (t : T.Triangle)
    (hsource : T.tobzA.support ⊆ C.source)
    (i : Fin B.faces.interface.count × Bool) (j : Fin 3)
    (A : Set Plane) (hA : A ⊆ C.source) (hconvex : Convex ℝ A)
    (u6 : C '' A ⊆ ((B.faces.face i).boundary j).map '' Icc (0 : ℝ) 1)
    (kS : (C '' convexHull ℝ (range (acE T t))) ∩
      (B.faces.face i).carrier ⊆ C '' A)
    (l : Plane →ᵃ[ℝ] ℝ) (hsurj : Function.Surjective l)
    (hmono : T.aFJ l) (hzero : A ⊆ {z | l z = 0}) :
    aqX C (B.faces.adI i)
      (acE T t) (B.faces.aa5 i) := by
  have hK : convexHull ℝ (range (acE T t)) ⊆ C.source :=
    (aMZ T t).trans hsource
  have hAP : C '' A ⊆ (B.faces.face i).carrier :=
    u6.trans (((B.faces.face i).aPE j).trans
      (B.faces.face i).aoL.frontier_subset)
  have heq : (C '' convexHull ℝ (range (acE T t))) ∩
      (B.faces.face i).carrier = C '' (convexHull ℝ (range (acE T t)) ∩ A) := by
    apply subset_antisymm
    · rintro y ⟨⟨z, hz, rfl⟩, hp⟩
      obtain ⟨w, hw, hwz⟩ := kS ⟨mem_image_of_mem C hz, hp⟩
      have e0q := C.injOn (hA hw) (hK hz) hwz
      subst w
      exact ⟨z, ⟨hz, hw⟩, rfl⟩
    · rintro y ⟨z, ⟨hz, ha⟩, rfl⟩
      exact ⟨mem_image_of_mem C hz, hAP (mem_image_of_mem C ha)⟩
  have kH : (∀ k, 0 ≤ l (acE T t k)) ∨
      (∀ k, l (acE T t k) ≤ 0) := by
    have aeu (k : Fin 3) : acE T t k ∈ T.azs t.1 := by
      change _ ∈ convexHull ℝ (T.position '' (t.1 : Set T.Vertex))
      rw [← aJD]
      exact subset_convexHull ℝ _ (mem_range_self _)
    rcases hmono.d4w T t with hpos | hneg
    · exact Or.inl (fun k => hpos _ (aeu k))
    · exact Or.inr (fun k => hneg _ (aeu k))
  apply aqX.jym C
    (B.faces.adI i) (acE T t) (B.faces.aa5 i)
    hK (B.faces.bdy i) A hconvex
    (by simpa only [← B.faces.aLP i] using heq) l hsurj kH hzero j
  rw [← B.faces.aLP i]
  have ae8 : ((B.faces.face i).boundary j).map '' Icc (0 : ℝ) 1 =
      B.faces.adI i '' affineSegment ℝ
        (B.faces.aa5 i (j.succAbove 0)) (B.faces.aa5 i (j.succAbove 1)) := by
    rw [B.faces.ckQ]
    have himage (p q : Plane) : adz p q '' Icc (0 : ℝ) 1 =
        affineSegment ℝ p q := by
      unfold affineSegment
      congr 1
      funext u
      simp [adz, AffineMap.lineMap_apply, add_comm]
    rw [← himage, image_image]
    rfl
  exact kS.trans (u6.trans ae8.subset)
private theorem adPj (T : vE) (t : T.Triangle)
    (hsource : T.tobzA.support ⊆ C.source)
    (hinterior : Disjoint (C '' T.tobzA.support) (interior B.faces.carrier))
    (jG : Disjoint (C '' T.tobzA.support) B.faces.akz)
    (i : Fin B.faces.interface.count) (hi : i ≠ B.faces.agr)
    (hmono : T.aFJ (B.cyW i)) :
    aqX C (B.faces.adI (i, true))
      (acE T t) (B.faces.aa5 (i, true)) := by
  apply B.i8U T t hsource (i, true) 0
    (segment ℝ (B.ajX i.castSucc) (B.ajX i.succ))
    (B.hwY i) (convex_segment _ _) ?_ ?_
    (B.cyW i) (B.fGs i).1 hmono (B.fGs i).2
  · exact (B.hw5 i).subset
  · rw [B.hw5 i]
    exact (inter_subset_inter_left _ (image_mono (aMZ T t))).trans
      (B.faces.oID hinterior jG hi)
private theorem adPk (T : vE) (t : T.Triangle)
    (hsource : T.tobzA.support ⊆ C.source)
    (hinterior : Disjoint (C '' T.tobzA.support) (interior B.faces.carrier))
    (jG : Disjoint (C '' T.tobzA.support) B.faces.akz)
    (hmono : T.aFJ B.i8T) :
    aqX C (B.faces.adI (B.faces.agp, false))
      (acE T t) (B.faces.aa5 (B.faces.agp, false)) := by
  apply B.i8U T t hsource (B.faces.agp, false) 0
    (segment ℝ B.i8R B.i8S) B.adPi
    (convex_segment _ _) B.r4t.subset ?_
    B.i8T B.r4v.1 hmono B.r4v.2
  rw [B.r4t]
  rw [B.faces.ffy]
  exact (inter_subset_inter_left _ (image_mono (aMZ T t))).trans
    (B.faces.oIA hinterior jG)
private theorem adPl (T : vE) (t : T.Triangle)
    (hsource : T.tobzA.support ⊆ C.source)
    (hinterior : Disjoint (C '' T.tobzA.support) (interior B.faces.carrier))
    (jG : Disjoint (C '' T.tobzA.support) B.faces.akz)
    (i : Fin B.faces.interface.count) (hi : i ≠ B.faces.agp)
    (hmono : T.aFJ (B.cyW i)) :
    aqX C (B.faces.adI (i, false))
      (acE T t) (B.faces.aa5 (i, false)) := by
  have hv : B.faces.vertex (i.succ, true) ∈
      C '' segment ℝ (B.ajX i.castSucc) (B.ajX i.succ) := by
    rw [B.hw5 i, B.faces.adPh i]
    exact mem_image_of_mem _ (by simp)
  obtain ⟨z, hz, hzv⟩ := hv
  have himage : C '' ({z} : Set Plane) = {B.faces.vertex (i.succ, true)} := by
    simp only [image_singleton, hzv]
  apply B.i8U T t hsource (i, false) 0 {z}
    (singleton_subset_iff.mpr (B.hwY i hz)) (convex_singleton z) ?_ ?_
    (B.cyW i) (B.fGs i).1 hmono
    (singleton_subset_iff.mpr ((B.fGs i).2 hz))
  · rw [himage]
    apply singleton_subset_iff.mpr
    rw [B.faces.oIB i]
    exact mem_image_of_mem _ (by simp)
  · rw [himage]
    exact (inter_subset_inter_left _ (image_mono (aMZ T t))).trans
      (B.faces.oIC hinterior jG hi)
omit [T2Space M] in
private theorem r4w (j : Fin 3) :
    C '' segment ℝ (B.bfb 0) (B.bfb j) =
      cy1 C G.frame ''
        segment ℝ (B.faces.bCg 0) (B.faces.bCg j) := by
  let L := m8.trans G.frame.symm
  have himage (p q : Plane) : L '' segment ℝ p q = segment ℝ (L p) (L q) :=
    image_segment ℝ L.toLinearMap.toAffineMap p q
  change C '' segment ℝ (L (B.faces.bCg 0))
    (L (B.faces.bCg j)) = _
  rw [← himage, image_image]
  rfl
omit [T2Space M] in
private theorem adPm :
    C '' segment ℝ (B.bfb 0) (B.bfb 1) =
      ((B.faces.pair B.faces.agr).upper.boundary 0).map '' Icc (0 : ℝ) 1 := by
  rw [B.r4w, B.faces.lg2]
omit [T2Space M] in
private theorem adPn :
    C '' segment ℝ (B.bfb 0) (B.bfb 2) =
      ((B.faces.pair B.faces.agr).upper.boundary 2).map '' Icc (0 : ℝ) 1 := by
  rw [B.r4w, ← B.faces.lg3]
  exact B.faces.fbO.symm
private theorem adPo (T : vE) (t : T.Triangle)
    (hsource : T.tobzA.support ⊆ C.source)
    (hinterior : Disjoint (C '' T.tobzA.support) (interior B.faces.carrier))
    (jG : Disjoint (C '' T.tobzA.support) B.faces.akz)
    (aij : T.aFJ (cAj B.bfb))
    (kH : ∀ j : Fin 3, j = 1 ∨ j = 2 → T.aFJ (B.bfb.coord j)) :
    aqX C (B.faces.adI (B.faces.agr, true))
      (acE T t) (B.faces.aa5 (B.faces.agr, true)) := by
  let K := convexHull ℝ (range (acE T t))
  have r4x : K ⊆ T.tobzA.support := aMZ T t
  have kF : (∀ z ∈ K, 0 ≤ cAj B.bfb z) ∨
      (∀ z ∈ K, cAj B.bfb z ≤ 0) := by
    have h := aij.d4w T t
    change (∀ z ∈ convexHull ℝ (T.position '' (t.1 : Set T.Vertex)),
      0 ≤ cAj B.bfb z) ∨
      (∀ z ∈ convexHull ℝ (T.position '' (t.1 : Set T.Vertex)),
        cAj B.bfb z ≤ 0) at h
    simpa only [K, aJD] using h
  have hbound : (C '' K) ∩ (B.faces.pair B.faces.agr).upper.carrier ⊆
      C '' (K ∩ (segment ℝ (B.bfb 0) (B.bfb 1) ∪
        segment ℝ (B.bfb 0) (B.bfb 2))) := by
    rintro y ⟨⟨z, hz, rfl⟩, hp⟩
    have wL : z ∈ C.symm '' (B.faces.pair B.faces.agr).upper.carrier :=
      ⟨C z, hp, C.left_inv (hsource (r4x hz))⟩
    exact ⟨z, ⟨hz, B.adPp T hinterior jG
      ⟨r4x hz, wL⟩⟩, rfl⟩
  rcases oIH B.bfb kF with fO | kJ
  · apply B.i8U T t hsource (B.faces.agr, true) 0
      (segment ℝ (B.bfb 0) (B.bfb 1))
      (subset_union_left.trans B.kR2) (convex_segment _ _)
      B.adPm.subset ?_ (B.bfb.coord 2)
      (B.bfb.surjective_coord 2) (kH 2 (Or.inr rfl)) ?_
    · rw [fO] at hbound
      exact hbound.trans (image_mono inter_subset_right)
    · rintro z hz
      rw [segment_eq_image_lineMap] at hz
      obtain ⟨s, -, rfl⟩ := hz
      simp [AffineMap.apply_lineMap]
  · apply B.i8U T t hsource (B.faces.agr, true) 2
      (segment ℝ (B.bfb 0) (B.bfb 2))
      (subset_union_right.trans B.kR2) (convex_segment _ _)
      B.adPn.subset ?_ (B.bfb.coord 1)
      (B.bfb.surjective_coord 1) (kH 1 (Or.inl rfl)) ?_
    · rw [kJ] at hbound
      exact hbound.trans (image_mono inter_subset_right)
    · rintro z hz
      rw [segment_eq_image_lineMap] at hz
      obtain ⟨s, -, rfl⟩ := hz
      simp [AffineMap.apply_lineMap]
theorem adPq (T : vE)
    (hsource : T.tobzA.support ⊆ C.source)
    (hinterior : Disjoint (C '' T.tobzA.support) (interior B.faces.carrier))
    (jG : Disjoint (C '' T.tobzA.support) B.faces.akz)
    (hmono : ∀ l ∈ B.cyX, T.aFJ l)
    (t : T.Triangle) (i : Fin B.faces.interface.count × Bool) :
    aqX C (B.faces.adI i)
      (acE T t) (B.faces.aa5 i) := by
  have htop (j : Fin B.faces.interface.count) : T.aFJ (B.cyW j) :=
    hmono _ (by simp [cyX, List.mem_ofFn])
  rcases i with ⟨i, _ | _⟩
  · by_cases hi : i = B.faces.agp
    · subst i
      exact B.adPk T t hsource hinterior jG
        (hmono _ (by simp [cyX]))
    · exact B.adPl T t hsource hinterior jG i hi (htop i)
  · by_cases hi : i = B.faces.agr
    · subst i
      apply B.adPo T t hsource hinterior jG
        (hmono _ (by simp [cyX]))
      intro j hj
      rcases hj with rfl | rfl <;> exact hmono _ (by simp [cyX])
    · exact B.adPj T t hsource hinterior jG i hi (htop i)
end afO.aE6.azF
namespace afO
end afO
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface.afO
universe u
variable {M : Type u} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  (D : afO (M := M))
  (chart : D.regions → D.centers) (cut : D.ajr → Bool → ℝ)
  (S : ∀ p : D.aoB,
    D.aGE p.1.2 p.1.1
      (chartAt (Qa ℝ (Fin 2)) (chart p.1.1 : M)).symm
      (cut p.1.2 false) (1 - cut p.1.2 true))
  {P : ∀ p : D.vertices, aeO D.radius (p : M)}
  (region : D.vertices → Bool × Bool → D.regions)
  (caps : ∀ p, aeO.aqm (P p)
    (fun i => (chart (region p i) : M)))
  (L : ∀ p, D.aNz P region (fun R => (chart R : M)) caps p.1.2 p.1.1
    ((S p).piece (S p).asn) false (cut p.1.2 false))
  (T : ∀ p, D.aNz P region (fun R => (chart R : M)) caps p.1.2 p.1.1
    ((S p).piece (S p).asR) true (cut p.1.2 true))
  (K : ∀ p, (S p).aPD (L p).direction (T p).direction) {δ r : ℝ}
  (B : ∀ p i, ((S p).piece i).azF ((K p).atz i) δ r r)
theorem adP1 (hr : r ≤ 1)
    (aDB : ∀ p (i j : Fin (S p).count), i.succ = j.castSucc →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ z w : ℝ, |z| < δ → |w| < δ →
          ((S p).piece i).strip ((K p).atz i) (t, z) =
            ((S p).piece j).strip ((K p).atz j) (s, w) → t = 1 ∧ s = 0)
    (R : D.regions) :
    frontier (D.eoO chart cut S K B R) ⊆
      acU D.centers D.radius ∪ D.g2G caps region R ∪
        D.ghK chart cut S K B R := by
  rw [D.adPF]
  intro q hq
  obtain ⟨p, hp⟩ := mem_iUnion.mp
    (Poincare.Topology.jyr
      (fun p : {p : D.aoB // p.1.1 = R} => ⋃ i, (B p.1 i).faces.carrier)
      (fun p => isClosed_iUnion_of_finite (fun i => (B p.1 i).faces.aoL)) hq)
  rcases (K p.1).adO0 (B p.1) (aDB p.1) hp with
    ((u6 | htop) | hleft) | hright
  · left; left
    rw [← D.cGI]
    apply mem_iUnion.mpr
    refine ⟨p.1.1.2, image_mono ?_ u6⟩
    apply Icc_subset_Icc
    · simpa only [(S p.1).aJ7] using ((S p.1).ceZ 0).1.le
    · simpa only [(S p.1).aId] using ((S p.1).ceZ (Fin.last _)).2.le
  · obtain ⟨i, hi⟩ := mem_iUnion.mp htop
    exact Or.inr (mem_iUnion.mpr ⟨⟨⟨p.1, i⟩, p.2⟩, hi⟩)
  · have heq : (B p.1 (S p.1).asn).faces.akV = (L p.1).be8 r := by
      simpa only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply,
        OpenPartialHomeomorph.symm_symm, aGE.ceY,
        aGE.aJ7, (K p.1).first,
        aNz.be8, ahk, Bool.false_eq_true, ite_false] using
        (B p.1 (S p.1).asn).gpq ((S p.1).aAR (S p.1).asn).le
    exact Or.inl (Or.inr (mem_iUnion.mpr
      ⟨⟨(D.afi p.1.1.2 false, (L p.1).ab0), (L p.1).ab0_region.trans p.2⟩,
        (L p.1).goY hr (heq ▸ hleft)⟩))
  · have heq : (B p.1 (S p.1).asR).faces.ajW = (T p.1).be8 r := by
      simpa only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply,
        OpenPartialHomeomorph.symm_symm, aGE.b9r,
        aGE.aId, (K p.1).last,
        aNz.be8, ahk, ite_true] using
        (B p.1 (S p.1).asR).gpr ((S p.1).aAR (S p.1).asR).le
    exact Or.inl (Or.inr (mem_iUnion.mpr
      ⟨⟨(D.afi p.1.1.2 true, (T p.1).ab0), (T p.1).ab0_region.trans p.2⟩,
        (T p.1).goY hr (heq ▸ hright)⟩))
variable
  (aDB : ∀ p (i j : Fin (S p).count), i.succ = j.castSucc →
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ z w : ℝ, |z| < δ → |w| < δ →
        ((S p).piece i).strip ((K p).atz i) (t, z) =
          ((S p).piece j).strip ((K p).atz j) (s, w) → t = 1 ∧ s = 0)
  (adJ : ∀ p i, ((caps p).face i).carrier ⊆ closure (connectedComponentIn
    (acU D.centers D.radius)ᶜ (region p i)))
include aDB adJ
theorem adP2 (hr : r ≤ 1) (R : D.regions) :
    frontier (D.aZu chart cut S K B caps region R) ⊆
      acU D.centers D.radius ∪ D.g2G caps region R ∪
        D.ghK chart cut S K B R := by
  intro q hq
  rcases frontier_union_subset _ _ hq with hcap | sW
  · exact Or.inl (D.adP3 caps region adJ R hcap.1)
  · exact D.adP1 chart cut S region caps L T K B
      hr aDB R sW.2
theorem adJF
    (kO : ∀ p i, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z : ℝ, |z| < δ →
      ((K p).atz i).coordinates ((S p).piece i).parameter.open_target
        ((S p).piece i).a9X (t, z) ∉
          D.cjP region (fun R => (chart R : M)) caps p.1.1 ((S p).piece i).frame)
    (hdisjoint : ∀ p q, p ≠ q → Disjoint (P p).carrier (P q).carrier)
    (hlocal : ∀ p q, q ∈ (P p).carrier →
      (q ∈ acU D.centers D.radius ↔ q ∈ (P p).circles))
    (aus : ∀ p i, (P p).ab0 i ⊆ connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i))
    (hclosed : ∀ p i, (P p).a3F i ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i)))
    (j8 : ∀ a b, cut a b ∈ Ioo (0 : ℝ) 1)
    (hmatch : ∀ a b, ∃ (i j : Bool × Bool) (k : Fin 3), i ≠ j ∧ (k = 1 ∨ k = 2) ∧
      (((caps (D.afi a b)).face i).boundary k).map '' Icc (0 : ℝ) 1 =
        D.ahk a b '' Icc 0 (cut a b) ∧
      ∀ s, s = i ∨ s = j → (((caps (D.afi a b)).face s).boundary k).map 1 =
        D.ahk a b (cut a b))
    (hr : r ≤ 1) (R : D.regions) :
    frontier (D.aZu chart cut S K B caps region R) ⊆
      acU D.centers D.radius ∪
        D.g2H chart cut S K B caps region R := by
  intro q hq
  rcases D.adP2 chart cut S region caps L T K B
    aDB adJ hr R hq with (hK | ahd) | htop
  · exact Or.inl hK
  · obtain ⟨a, ha⟩ := mem_iUnion.mp ahd
    rcases (caps a.1.1).adP4
      (acU D.centers D.radius) a.1.2 r ha with
        (hK | awd) | aph
    · exact Or.inl hK
    · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨a, awd⟩))
    · have hc (terminal : Bool) :=
        D.adPS chart cut P region caps
          S L T K B kO hdisjoint hlocal aus hclosed j8 hmatch hr R
            a.1.1 a.1.2 terminal a.2
      exact False.elim (hq.2 (aph.elim (fun h => hc false h) (fun h => hc true h)))
  · exact Or.inr (Or.inr htop)
end PoincareMT.Topology.Surface.afO
end
