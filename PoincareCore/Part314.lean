/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import PoincareCore.Part302
import PoincareCore.Part301
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private theorem zN1 :
    Finite {q : S2 | mfderiv (𝓡 2) 𝓘(Real, Real) Saddle.height q = 0} ∧
    Nat.card {q : S2 | mfderiv (𝓡 2) 𝓘(Real, Real) Saddle.height q = 0} ≤ 4 := by
  classical
  let A : Finset E3 := {Saddle.vector 0 0 1, Saddle.vector 0 0 (-1),
    Saddle.vector (Real.sqrt (3/4)) 0 (-1/2),
    Saddle.vector (-Real.sqrt (3/4)) 0 (-1/2)}
  have hmem (q : S2) (hq : mfderiv (𝓡 2) 𝓘(Real, Real) Saddle.height q = 0) :
      (q : E3) ∈ A := by
    obtain ⟨hy, hx | hz⟩ := (Saddle.iIP q).mp hq
    · have hn := EuclideanSpace.norm_sq_eq (q : E3)
      simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, hx, hy] at hn
      have hz : (q : E3) 2 = 1 ∨ (q : E3) 2 = -1 := by
        apply sq_eq_one_iff.mp
        nlinarith
      rcases hz with hz | hz
      · have he : (q : E3) = Saddle.vector 0 0 1 := by
          ext j
          fin_cases j <;> simp [hx, hy, hz]
        simp [he, A]
      · have he : (q : E3) = Saddle.vector 0 0 (-1) := by
          ext j
          fin_cases j <;> simp [hx, hy, hz]
        simp [he, A]
    · have hn := EuclideanSpace.norm_sq_eq (q : E3)
      simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, hy, hz] at hn
      have hsq : ((q : E3) 0)^2 = (Real.sqrt (3/4))^2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : Real) ≤ 3/4)]
        nlinarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hx | hx
      · have he : (q : E3) = Saddle.vector (Real.sqrt (3/4)) 0 (-1/2) := by
          ext j
          fin_cases j <;> simp [hx, hy, hz]
        simp [he, A]
      · have he : (q : E3) = Saddle.vector (-Real.sqrt (3/4)) 0 (-1/2) := by
          ext j
          fin_cases j <;> simp [hx, hy, hz]
        simp [he, A]
  let j : {q : S2 | mfderiv (𝓡 2) 𝓘(Real, Real) Saddle.height q = 0} → ↑A :=
    fun q => ⟨q.val, hmem q.val q.property⟩
  have hj : Injective j := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : ↑A => (z : E3)) he
  refine ⟨Finite.of_injective j hj, ?_⟩
  calc
    _ ≤ Nat.card ↑A := Nat.card_le_card_of_injective j hj
    _ = A.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ 4 := by
      dsimp [A]
      exact le_trans (Finset.card_insert_le _ _) (by
        have h1 := Finset.card_insert_le (Saddle.vector (0 : Real) 0 (-1))
          {Saddle.vector (Real.sqrt (3/4)) 0 (-1/2),
            Saddle.vector (-Real.sqrt (3/4)) 0 (-1/2)}
        have h2 := Finset.card_le_two
          (a := Saddle.vector (Real.sqrt (3/4)) 0 (-1/2))
          (b := Saddle.vector (-Real.sqrt (3/4)) 0 (-1/2))
        omega)
open ahp
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
theorem qw8
    (data : ayn M P p e) (q : S2) :
    mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun y : S2 => inner Real (M.v : E3)
        (data.toalJ.aa7 y)) q = 0 ↔
    mfderiv (𝓡 2) 𝓘(Real, Real) (fun y : S2 => data.model y 2) q = 0 := by
  let h : S2 → Real := fun y => data.model y 2
  have hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h :=
    (EuclideanSpace.proj (𝕜 := Real) (2 : Fin 3)).contMDiff.comp
      (data.model.contMDiff.comp contMDiff_coe_sphere)
  have heq : (fun y : S2 => inner Real (M.v : E3)
      (data.toalJ.aa7 y)) =
      (fun _ : S2 => inner Real (M.v : E3) (g p)) +
        data.scale • (h - fun _ => data.model (data.ap8 0) 2) := by
    funext y
    exact data.bUz (data.model y)
  have hd := hh.mdifferentiable (by simp) q
  rw [heq, mfderiv_add mdifferentiableAt_const
    ((hd.sub mdifferentiableAt_const).const_smul data.scale),
    mfderiv_const, zero_add, const_smul_mfderiv (hd.sub mdifferentiableAt_const),
    mfderiv_sub hd mdifferentiableAt_const, mfderiv_const, sub_zero]
  exact smul_eq_zero.trans (or_iff_right (ne_of_gt data.iO))
theorem j7Z
    (data : ayn M P p e) :
    Finite {q : S2 | mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun y : S2 => inner Real (M.v : E3)
        (data.toalJ.aa7 y)) q = 0} ∧
    Nat.card {q : S2 | mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun y : S2 => inner Real (M.v : E3)
        (data.toalJ.aa7 y)) q = 0} ≤ 4 := by
  have heq := Set.ext (qw8 data)
  rw [heq]
  rcases data.aqJ with hstd | ake
  · rw [hstd]
    exact zN1
  · rw [ake]
    exact ⟨Saddle.Nested.qvo.to_subtype,
      Saddle.Nested.qvq⟩
private theorem zN2
    (data : ayn M P p e) (i : Fin 3)
    {q₀ : S2}
    (h₀ : inner Real (M.v : E3) (data.toalJ.aa7 q₀) ∈
      Ioo data.ends.adT data.ends.adM)
    (hc₀ : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun y : S2 => inner Real (M.v : E3)
        (data.toalJ.aa7 y)) q₀ = 0) :
    ∃! q : S2, q ∈ data.toalJ.a8e i ∧
      mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun y : S2 => inner Real (M.v : E3)
          (data.toalJ.aa7 y)) q = 0 := by
  classical
  let h : S2 → Real := fun y => inner Real (M.v : E3)
    (data.toalJ.aa7 y)
  let Z := {q : S2 | mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0}
  have hh : Continuous h :=
    (innerSL Real (M.v : E3)).continuous.comp
      (data.toalJ.aa7.contMDiff.continuous.comp continuous_subtype_val)
  have hdis (j k : Fin 3) (hjk : j ≠ k) :
      Disjoint (data.toalJ.a8e j)
        (data.toalJ.a8e k) := by
    apply disjoint_left.mpr
    intro y hyj hyk
    exact disjoint_left.mp (data.de4 hjk) ⟨y, hyj, rfl⟩ ⟨y, hyk, rfl⟩
  have hnot (j : Fin 3) : q₀ ∉ data.toalJ.a8e j := by
    have hsub : data.toalJ.a8e j ⊆
        {y : S2 | h y ∉ Ioo data.ends.adT data.ends.adM} := by
      apply closure_minimal _ (isOpen_Ioo.preimage hh).isClosed_compl
      intro y hy hiy
      exact connectedComponentIn_subset _ _ hy ⟨hiy.1.le, hiy.2.le⟩
    exact fun hq => hsub hq h₀
  choose q hqK bDc hqc using mu9 data
  let J : Option (Fin 3) → Z
    | none => ⟨q₀, hc₀⟩
    | some j => ⟨q j, hqc j⟩
  have hJ : Injective J := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some k =>
        have he : q₀ = q k := congrArg Subtype.val hab
        exact (hnot k (he ▸ hqK k)).elim
    | some j =>
      cases b with
      | none =>
        have he : q j = q₀ := congrArg Subtype.val hab
        exact (hnot j (he ▸ hqK j)).elim
      | some k =>
        have he : q j = q k := congrArg Subtype.val hab
        by_cases hjk : j = k
        · exact congrArg some hjk
        · exact (disjoint_left.mp (hdis j k hjk) (hqK j) (he ▸ hqK k)).elim
  have hfinite : Finite Z := (j7Z data).1
  let : Finite Z := hfinite
  let : Fintype Z := Fintype.ofFinite Z
  have hcard : Fintype.card Z ≤ 4 := by
    simpa only [Nat.card_eq_fintype_card] using
      (j7Z data).2
  have hsurj : Surjective J :=
    ((Fintype.bijective_iff_injective_and_card J).mpr ⟨hJ, by
      have hle := Fintype.card_le_of_injective J hJ
      simp only [Fintype.card_option, Fintype.card_fin] at hle ⊢
      omega⟩).2
  refine ⟨q i, ⟨hqK i, hqc i⟩, ?_⟩
  intro y hy
  obtain ⟨a, ha⟩ := hsurj ⟨y, hy.2⟩
  cases a with
  | none =>
    have he : q₀ = y := congrArg Subtype.val ha
    exact (hnot i (he ▸ hy.1)).elim
  | some j =>
    have he : q j = y := congrArg Subtype.val ha
    by_cases hji : j = i
    · simpa only [hji] using he.symm
    · exact (disjoint_left.mp (hdis j i hji) (hqK j) (he ▸ hy.1)).elim
theorem qw5
    (data : ayn M P p e) (i : Fin 3) :
    ∃! q : S2, q ∈ data.toalJ.a8e i ∧
      mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun y : S2 => inner Real (M.v : E3)
          (data.toalJ.aa7 y)) q = 0 := by
  obtain ⟨q₀, h₀, hc₀⟩ :=
    qw0 data.toalJ
  exact zN2 data i h₀ hc₀
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ahp.a8d
open Poincare.Geometry.Euclidean
private abbrev E3 := EuclideanSpace Real (Fin 3)
theorem qwD {v : E3} (hv : ‖v‖ = 1) (x : E3) :
    arS hv x = (Real ∙ v)ᗮ.reflection x := by
  rw [arS, bgG, Submodule.reflection_apply]
  have hsplit := (Real ∙ v).starProjection_add_starProjection_orthogonal x
  rw [Submodule.starProjection_unit_singleton Real hv] at hsplit
  change (0 + -1 * inner Real v x) • v +
      (Real ∙ v)ᗮ.starProjection x = 2 • (Real ∙ v)ᗮ.starProjection x - x
  simp only [zero_add, neg_one_mul, neg_smul]
  calc
    _ = 2 • (Real ∙ v)ᗮ.starProjection x -
        (inner Real v x • v + (Real ∙ v)ᗮ.starProjection x) := by module
    _ = _ := by rw [hsplit]
theorem qwB {v : E3} (hv : ‖v‖ = 1) :
    Isometry (arS hv) := by
  have heq : (arS hv : E3 → E3) = (Real ∙ v)ᗮ.reflection :=
    funext (qwD hv)
  rw [heq]
  exact (Real ∙ v)ᗮ.reflection.isometry
@[simp] theorem qwC {v : E3} (hv : ‖v‖ = 1) :
    arS hv 0 = 0 := by
  rw [qwD, map_zero]
theorem qwA : Isometry Rz := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  ring
end Poincare.Manifold.kG.ahp.a8d
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp adw
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
theorem eeO (d : alJ M P p e) (y : E3) :
    d.flatten y 2 = inner Real (M.v : E3) y := by
  change d.frame (d.D y) 2 = _
  rw [d.bjF, d.brz]
theorem mqP (d : alJ M P p e) :
    d.aKX = (d.flatten ∘ g) ''
      {q | inner Real (M.v : E3) (g q) ∈ d.I} := by
  have jU (y : E3) : Saddle.toE3 (Saddle.toE2 y) (y 2) = y := by
    ext i
    fin_cases i <;> rfl
  ext y
  constructor
  · intro hy
    obtain ⟨z, hy⟩ := mem_iUnion.mp hy
    obtain ⟨hz, hy⟩ := mem_iUnion.mp hy
    change Saddle.toE3 (Saddle.toE2 y) z ∈ d.flatten '' range g ∧ y 2 = z at hy
    obtain ⟨w, ⟨q, rfl⟩, hw⟩ := hy.1
    have heq : d.flatten (g q) = y := by
      rw [← hy.2] at hw
      exact hw.trans (jU y)
    refine ⟨q, ?_, heq⟩
    change inner Real (M.v : E3) (g q) ∈ d.I
    rw [← eeO d, heq, hy.2]
    exact hz
  · rintro ⟨q, hq, rfl⟩
    refine mem_iUnion_of_mem (d.flatten (g q) 2) (mem_iUnion_of_mem ?_ ?_)
    · rwa [eeO]
    · change Saddle.toE3 (Saddle.toE2 (d.flatten (g q))) (d.flatten (g q) 2) ∈
        d.flatten '' range g ∧ _
      exact ⟨jU _ ▸ mem_image_of_mem _ (mem_range_self q), rfl⟩
theorem zAl (d : alJ M P p e) :
    {q | inner Real (M.v : E3) (g q) ∈ d.I} = d.ends.f3a := by
  ext q
  constructor
  · intro hq
    have lP : q ∈ P.core := by
      rw [d.ends.ezJ]
      intro bpi
      obtain ⟨D, hD, x, hx, rfl⟩ := by simpa only [mem_iUnion, mem_image] using bpi
      have hout := d.ends.j6c D hD x (ball_subset_closedBall hx)
      rw [← D.bGJ x (ball_subset_closedBall hx)] at hout
      rcases hout with hl | hu
      · exact (not_lt_of_ge hq.1) hl
      · exact (not_lt_of_ge hq.2) hu
    refine ⟨lP, ?_⟩
    change d.ends.height q ∈ Icc d.ends.adT d.ends.adM
    rw [(d.ends.cUo q lP).eq_of_nhds]
    exact hq
  · rintro ⟨lP, hq⟩
    change d.ends.height q ∈ Icc d.ends.adT d.ends.adM at hq
    rw [(d.ends.cUo q lP).eq_of_nhds] at hq
    exact hq
theorem zAm (d : alJ M P p e) :
    d.aKX = (d.flatten ∘ g) '' d.ends.f3a := by
  rw [mqP, zAl]
theorem zAn (d : alJ M P p e) :
    d.flatten '' range g = d.aKX ∪ ⋃ i, d.C i := by
  rw [zAm]
  apply Subset.antisymm
  · rintro y ⟨w, ⟨q, rfl⟩, rfl⟩
    have hcap (i : d.ends.a67) (hq : q ∈ aQL d.ends i) :
        d.flatten (g q) ∈ ⋃ j, d.C j := by
      refine mem_iUnion_of_mem (d.labels.symm i) ?_
      change d.flatten (g q) ∈ (d.flatten ∘ g) ''
        aQL d.ends (d.labels (d.labels.symm i))
      rw [d.labels.apply_symm_apply]
      exact mem_image_of_mem _ hq
    by_cases hq : q ∈ P.core
    · rw [d.ends.qqv] at hq
      rcases hq with hm | he
      · exact Or.inl (mem_image_of_mem _ hm)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp he
        exact Or.inr (hcap i (Or.inl hi))
    · have bpi : q ∈ ⋃ D ∈ d.ends.caps, D.chart '' ball (0 : E2) 1 := by
        by_contra bpi
        exact hq (d.ends.ezJ.symm ▸ bpi)
      obtain ⟨D, hD, x, hx, rfl⟩ := by simpa only [mem_iUnion, mem_image] using bpi
      rcases d.ends.ezN D hD with hl | hu
      · exact Or.inr (hcap (.inl ⟨⟨D, hD⟩, hl⟩)
          (Or.inr (mem_image_of_mem _ (ball_subset_closedBall hx))))
      · exact Or.inr (hcap (.inr ⟨⟨D, hD⟩, hu⟩)
          (Or.inr (mem_image_of_mem _ (ball_subset_closedBall hx))))
  · rintro y (⟨q, _, rfl⟩ | hy)
    · exact mem_image_of_mem _ (mem_range_self q)
    · obtain ⟨i, q, _, rfl⟩ := by
        simpa only [mem_iUnion, alJ.C, mem_image] using hy
      exact mem_image_of_mem _ (mem_range_self q)
theorem qql (d : alJ M P p e)
    (i : d.ends.a67) :
    aQL d.ends i ∩ {q | inner Real (M.v : E3) (g q) ∈ d.I} =
      match i with
      | .inl j => range (d.ends.bhT j)
      | .inr j => range (d.ends.bt5 j) := by
  rcases i with j | j
  · let A := d.ends.lower j.1.1 j.1.2 j.2
    ext q
    constructor
    · rintro ⟨hq, ju⟩
      rcases hq with wD | hcap
      · obtain ⟨⟨x, t⟩, ⟨_, ht⟩, rfl⟩ := wD
        have hh := A.by4 x t ht
        have heq : t = d.ends.adT := by
          change inner Real (M.v : E3) (g (A.chart (x, t))) ∈ d.I at ju
          rw [hh] at ju
          exact le_antisymm ht.2 ju.1
        subst t
        exact mem_range_self x
      · have hh := A.fq1 hcap
        exact (not_le_of_gt j.2) (ju.1.trans hh) |>.elim
    · rintro ⟨x, rfl⟩
      refine ⟨Or.inl (mem_image_of_mem A.chart ⟨mem_univ x, j.2.le, le_rfl⟩), ?_⟩
      change inner Real (M.v : E3) (g (A.chart (x, d.ends.adT))) ∈ d.I
      rw [A.by4 x _ ⟨j.2.le, le_rfl⟩]
      exact ⟨le_rfl, d.ends.bwz.le⟩
  · let A := d.ends.upper j.1.1 j.1.2 j.2
    ext q
    constructor
    · rintro ⟨hq, ju⟩
      rcases hq with wD | hcap
      · change q ∈ A.region at wD
        rw [A.cnr] at wD
        obtain ⟨⟨x, t⟩, ⟨_, ht⟩, rfl⟩ := wD
        have hh := A.by4 x t ht
        have heq : t = d.ends.adM := by
          change inner Real (M.v : E3) (g (A.chart (x, t))) ∈ d.I at ju
          rw [hh] at ju
          exact le_antisymm ju.2 ht.1
        subst t
        exact mem_range_self x
      · obtain ⟨x, hx, rfl⟩ := hcap
        have hh := mul_nonneg (j.1.1.ezO hx) A.iO.le
        rw [div_mul_cancel₀ _ j.1.1.aIq] at hh
        have hle := ju.2
        rw [j.1.1.bGJ x hx] at hle
        linarith [j.2]
    · rintro ⟨x, rfl⟩
      refine ⟨Or.inl ?_, ?_⟩
      · change A.chart (x, d.ends.adM) ∈ A.region
        rw [A.cnr]
        exact mem_image_of_mem _ ⟨mem_univ x, le_rfl, j.2.le⟩
      · change inner Real (M.v : E3) (g (A.chart (x, d.ends.adM))) ∈ d.I
        rw [A.by4 x _ ⟨le_rfl, j.2.le⟩]
        exact ⟨d.ends.bwz.le, le_rfl⟩
theorem zAo
    (d : alJ M P p e) (hg : g ∈ M.tree.leaves) :
    ∃ m : Fin 3 → OpenPartialHomeomorph E2 S2, ∀ i,
      closedBall 0 1 ⊆ (m i).source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ (m i) (m i).source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ (m i).symm (m i).target ∧
      m i '' closedBall 0 1 = aQL d.ends (d.labels i) ∧
      d.C i ∩ d.aKX = (d.flatten ∘ g ∘ m i) '' sphere (0 : E2) 1 := by
  obtain ⟨m, hm⟩ := zAp d
  refine ⟨m, fun i => ⟨(hm i).1, (hm i).2.1, (hm i).2.2.1, (hm i).2.2.2.1, ?_⟩⟩
  rw [mqP]
  change (d.flatten ∘ g) '' aQL d.ends (d.labels i) ∩
    (d.flatten ∘ g) '' {q | inner Real (M.v : E3) (g q) ∈ d.I} = _
  have hinj : Injective (d.flatten ∘ g) := d.flatten.injective.comp
    (M.tree.bhS hg).isEmbedding.injective
  rw [← image_inter hinj, qql]
  exact (congrArg (fun S => (d.flatten ∘ g) '' S) (hm i).2.2.2.2.symm).trans
    (by rw [image_image]; rfl)
end Poincare.Manifold.kG.akl.Terminal
end
end
