/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Path
import PoincareCore.Part128
import PoincareCore.Part126
import PoincareCore.Part127
import PoincareCore.Part123
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => EuclideanSpace
local notation:max "Qc" => OpenPartialHomeomorph
local notation:max "Qd" => NormedSpace
local notation:max "Qe" => TopologicalSpace
local notation:max "Qf" => ContinuousOn
local notation:max "Qg" => IsCompact
local notation:max "Qh" => DecidableEq
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := Qb Real (Fin 2)
theorem zGW
    {a b l u : Real} (f : Real × Real → E2) (hf : ContDiff Real ∞ f)
    (hinj : ∀ t ∈ Icc a b, InjOn (fun s => f (t, s)) (Icc l u))
    (hder : ∀ t ∈ Icc a b, ∀ s ∈ Icc l u, deriv (fun y => f (t, y)) s ≠ 0) :
    ∃ W : Real × E2 → E2, ContDiff Real ∞ W ∧ HasCompactSupport W ∧
      ∀ t ∈ Icc a b, ∀ s ∈ Icc l u,
        W (t, f (t, s)) = deriv (fun y => f (y, s)) t := by
  let axis : Real → E2 := fun s => WithLp.toLp 2 ![s, 0]
  have mJ : Continuous axis := by
    have h : ContDiff Real ∞ axis := by
      apply (contDiff_piLp 2).mpr
      intro i
      fin_cases i
      · exact contDiff_id
      · exact contDiff_const
    exact h.continuous
  let K := axis '' Icc l u
  have hK : Qg K := isCompact_Icc.image mJ
  let G := dWp f
  have hG : ContDiff Real ∞ G := qs9 hf
  have heq (t s : Real) : G (t, axis s) = f (t, s) := by
    simp [G, dWp, axis]
  have bqU : ∀ t ∈ Icc a b, InjOn (fun x => G (t, x)) K := by
    intro t ht
    rintro x ⟨s, hs, rfl⟩ y ⟨v, hv, rfl⟩ he
    simp only [heq] at he
    exact congrArg axis (hinj t ht hs hv he)
  have djs : ∀ t ∈ Icc a b, ∀ x ∈ K,
      Function.Bijective (fderiv Real (fun y => G (t, y)) x) := by
    intro t ht
    rintro x ⟨s, hs, rfl⟩
    exact qs8 hf t (axis s) rfl
      (hder t ht s hs)
  obtain ⟨e, he, ms5, _, hei⟩ :=
    f3B hK G hG bqU djs
  obtain ⟨W, hW, hWc, cIi⟩ := gOq
    hK G hG e he hei (fun t ht x hx => ms5 (he ⟨ht, hx⟩))
  refine ⟨W, hW, hWc, fun t ht s hs => ?_⟩
  have abf : HasDerivAt (fun y => G (y, axis s))
      (fderiv Real G (t, axis s) (1, 0)) t :=
    (hG.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (axis s)))
  simpa only [heq] using
    (cIi t ht (axis s) (mem_image_of_mem axis hs)).trans abf.deriv.symm
end Poincare.Manifold.kG
end
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
variable {E : Type*} [Qa E] [Qd ℝ E]
  [Qh E]
private abbrev z (x : E) : E × ℝ := (x, 0)
private abbrev a (b : Bool) : E × ℝ := (0, a6a b)
omit [Qa E] [Qd ℝ E] [Qh E] in
private theorem zi : Function.Injective (z (E := E)) :=
  fun _ _ h ↦ congrArg Prod.fst h
omit [Qd ℝ E] [Qh E] in
private theorem az (b : Bool) (x : E) : a b ≠ z x := by
  intro h
  have hs := congrArg Prod.snd h
  cases b <;> norm_num [a, z, a6a] at hs
omit [Qd ℝ E] in
private theorem bBw (b : Bool) (s : Finset E) : a b ∉ s.image z := by
  simp only [Finset.mem_image]
  rintro ⟨x, _, hx⟩
  exact az b x hx.symm
omit [Qa E] [Qd ℝ E] in
private theorem b3A (s : Finset E) : (s.image z).card = s.card :=
  Finset.card_image_iff.mpr zi.injOn
omit [Qa E] [Qd ℝ E] in
private theorem f9K (s t : Finset E) : s.image z ⊆ t.image z ↔ s ⊆ t := by
  constructor
  · intro h x hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem _ hx))
    exact zi hyx ▸ hy
  · exact Finset.image_subset_image
omit [Qa E] [Qd ℝ E] in
private theorem iTM : Function.Injective (fun s : Finset E ↦ s.image z) := by
  intro s t h
  exact Finset.Subset.antisymm ((f9K s t).mp h.subset) ((f9K t s).mp h.symm.subset)
omit [Qd ℝ E] in
private theorem mVX (s t : Finset E) (b : Bool) :
    s.image z ⊆ insert (a b) (t.image z) ↔ s ⊆ t := by
  constructor
  · intro h x hx
    have hx' := Finset.mem_insert.mp (h (Finset.mem_image_of_mem _ hx))
    rcases hx' with he | hx'
    · exact (az b x he.symm).elim
    · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx'
      exact zi hyx ▸ hy
  · intro h
    exact (Finset.image_subset_image h).trans (Finset.subset_insert _ _)
omit [Qd ℝ E] [Qh E] in
private theorem ai : Function.Injective (a (E := E)) := by
  intro b c h
  have hs := congrArg Prod.snd h
  cases b <;> cases c
  · rfl
  · norm_num [a, a6a] at hs
  · norm_num [a, a6a] at hs
  · rfl
omit [Qd ℝ E] in
private theorem mVY (b : Bool) :
    Function.Injective (fun s : Finset E ↦ insert (a b) (s.image z)) := by
  intro s t h
  apply iTM
  have he := congrArg (fun u : Finset (E × ℝ) ↦ u.erase (a b)) h
  simpa only [Finset.erase_insert (bBw b s), Finset.erase_insert (bBw b t)] using he
variable (K : SimplicialComplex ℝ E) (L : Bool → SimplicialComplex ℝ E)
  (J : SimplicialComplex ℝ (E × ℝ))
  (q7 : ∀ s, s ∈ J.faces ↔
    (∃ t ∈ K.faces, s = t.image z) ∨
    ∃ b : Bool, s = {a b} ∨ ∃ t ∈ (L b).faces, s = insert (a b) (t.image z))
include q7
theorem mVT (s : Finset (E × ℝ)) :
    (s ∈ J.faces ∧ s.card = 3) ↔
      (∃ t ∈ K.faces, t.card = 3 ∧ s = t.image z) ∨
      ∃ b : Bool, ∃ t ∈ (L b).faces, t.card = 2 ∧ s = insert (a b) (t.image z) := by
  constructor
  · rintro ⟨hs, hc⟩
    rcases (q7 s).mp hs with ⟨t, ht, rfl⟩ | ⟨b, rfl | ⟨t, ht, rfl⟩⟩
    · exact Or.inl ⟨t, ht, (b3A t).symm.trans hc, rfl⟩
    · simp only [Finset.card_singleton] at hc
      omega
    · rw [Finset.card_insert_of_notMem (bBw b t), b3A] at hc
      exact Or.inr ⟨b, t, ht, by omega, rfl⟩
  · rintro (⟨t, ht, hc, rfl⟩ | ⟨b, t, ht, hc, rfl⟩)
    · exact ⟨(q7 _).mpr (Or.inl ⟨t, ht, rfl⟩), (b3A t).trans hc⟩
    · exact ⟨(q7 _).mpr (Or.inr ⟨b, Or.inr ⟨t, ht, rfl⟩⟩), by
        rw [Finset.card_insert_of_notMem (bBw b t), b3A, hc]⟩
theorem q69
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (dhi : ∀ b s, s ∈ (L b).faces →
      ∃ t ∈ (L b).faces, t.card = 2 ∧ s ⊆ t)
    (hne : ∀ b, (L b).space.Nonempty) :
    ∀ s ∈ J.faces, ∃ t ∈ J.faces, t.card = 3 ∧ s ⊆ t := by
  intro s hs
  rcases (q7 s).mp hs with ⟨u, hu, rfl⟩ | ⟨b, rfl | ⟨u, hu, rfl⟩⟩
  · obtain ⟨t, ht, hc, hut⟩ := hpure u hu
    exact ⟨t.image z, (q7 _).mpr (Or.inl ⟨t, ht, rfl⟩),
      (b3A t).trans hc, Finset.image_subset_image hut⟩
  · obtain ⟨x, hx⟩ := hne b
    obtain ⟨u, hu, _⟩ := SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨t, ht, hc, _⟩ := dhi b u hu
    refine ⟨insert (a b) (t.image z),
      (q7 _).mpr (Or.inr ⟨b, Or.inr ⟨t, ht, rfl⟩⟩), ?_, by simp⟩
    rw [Finset.card_insert_of_notMem (bBw b t), b3A, hc]
  · obtain ⟨t, ht, hc, hut⟩ := dhi b u hu
    refine ⟨insert (a b) (t.image z),
      (q7 _).mpr (Or.inr ⟨b, Or.inr ⟨t, ht, rfl⟩⟩), ?_,
      Finset.insert_subset_insert _ (Finset.image_subset_image hut)⟩
    rw [Finset.card_insert_of_notMem (bBw b t), b3A, hc]
theorem q7c (s : Finset E) (hsc : s.card = 2)
    (t : Finset (E × ℝ)) :
    (t ∈ J.faces ∧ t.card = 3 ∧ s.image z ⊆ t) ↔
      (∃ u ∈ K.faces, u.card = 3 ∧ s ⊆ u ∧ t = u.image z) ∨
      ∃ b : Bool, s ∈ (L b).faces ∧ t = insert (a b) (s.image z) := by
  constructor
  · rintro ⟨ht, htc, hst⟩
    rcases (mVT K L J q7 t).mp ⟨ht, htc⟩ with
      ⟨u, hu, hc, rfl⟩ | ⟨b, u, hu, hc, rfl⟩
    · exact Or.inl ⟨u, hu, hc, (f9K s u).mp hst, rfl⟩
    · have he : s = u := Finset.eq_of_subset_of_card_le
        ((mVX s u b).mp hst) (by omega)
      exact Or.inr ⟨b, he.symm ▸ hu, by rw [he]⟩
  · rintro (⟨u, hu, hc, hsu, rfl⟩ | ⟨b, hs, rfl⟩)
    · exact ⟨(q7 _).mpr (Or.inl ⟨u, hu, rfl⟩), (b3A u).trans hc,
        Finset.image_subset_image hsu⟩
    · exact ⟨(q7 _).mpr (Or.inr ⟨b, Or.inr ⟨s, hs, rfl⟩⟩), by
        rw [Finset.card_insert_of_notMem (bBw b s), b3A, hsc],
        Finset.subset_insert _ _⟩
theorem abeE (s : Finset E) (hsc : s.card = 2)
    (hmark : ∀ b, s ∉ (L b).faces) :
    {t : Finset (E × ℝ) | t ∈ J.faces ∧ t.card = 3 ∧ s.image z ⊆ t}.ncard =
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard := by
  have he : {t : Finset (E × ℝ) | t ∈ J.faces ∧ t.card = 3 ∧ s.image z ⊆ t} =
      (fun t : Finset E ↦ t.image z) ''
        {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t} := by
    ext t
    rw [mem_ofPred, q7c K L J q7 s hsc t]
    constructor
    · rintro (⟨u, hu, hc, hsu, rfl⟩ | ⟨b, hb, _⟩)
      · exact ⟨u, ⟨hu, hc, hsu⟩, rfl⟩
      · exact (hmark b hb).elim
    · rintro ⟨u, ⟨hu, hc, hsu⟩, rfl⟩
      exact Or.inl ⟨u, hu, hc, hsu, rfl⟩
  rw [he, ncard_image_of_injective _ iTM]
theorem abeF (s : Finset E) (hsc : s.card = 2)
    (b : Bool) (hsb : s ∈ (L b).faces)
    (hdis : Disjoint (L false).space (L true).space)
    (hcount : {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 1) :
    {t : Finset (E × ℝ) | t ∈ J.faces ∧ t.card = 3 ∧ s.image z ⊆ t}.ncard = 2 := by
  have agN (c : Bool) (hc : s ∈ (L c).faces) : c = b := by
    obtain ⟨v, hv⟩ := (L b).nonempty_of_mem_faces hsb
    have hvb := (L b).subset_space hsb hv
    have hvc := (L c).subset_space hc hv
    cases b <;> cases c
    · rfl
    · exact (disjoint_left.mp hdis hvb hvc).elim
    · exact (disjoint_left.mp hdis hvc hvb).elim
    · rfl
  obtain ⟨u, hu⟩ := ncard_eq_one.mp hcount
  have huc : u ∈ K.faces ∧ u.card = 3 ∧ s ⊆ u := hu.symm.subset (mem_singleton u)
  apply ncard_eq_two.mpr
  refine ⟨u.image z, insert (a b) (s.image z), ?_, ?_⟩
  · intro he
    exact bBw b u (he.symm ▸ Finset.mem_insert_self _ _)
  · ext t
    rw [mem_ofPred, q7c K L J q7 s hsc t]
    constructor
    · rintro (⟨v, hv, hc, hsv, rfl⟩ | ⟨c, hc, rfl⟩)
      · left
        have he : v = u := hu.subset ⟨hv, hc, hsv⟩
        rw [he]
      · right
        rw [agN c hc]
        exact mem_singleton _
    · rintro (rfl | rfl)
      · exact Or.inl ⟨u, huc.1, huc.2.1, huc.2.2, rfl⟩
      · exact Or.inr ⟨b, hsb, rfl⟩
theorem abeG (b : Bool) (v : E) (t : Finset (E × ℝ)) :
    (t ∈ J.faces ∧ t.card = 3 ∧ {a b, z v} ⊆ t) ↔
      ∃ u ∈ (L b).faces, u.card = 2 ∧ v ∈ u ∧ t = insert (a b) (u.image z) := by
  constructor
  · rintro ⟨ht, htc, hst⟩
    rcases (mVT K L J q7 t).mp ⟨ht, htc⟩ with
      ⟨u, hu, hc, rfl⟩ | ⟨c, u, hu, hc, rfl⟩
    · exact (bBw b u (hst (Finset.mem_insert_self _ _))).elim
    · have hbc : b = c := by
        rcases Finset.mem_insert.mp (hst (Finset.mem_insert_self _ _)) with h | h
        · exact ai h
        · exact (bBw b u h).elim
      subst c
      have hvu : v ∈ u := by
        rcases Finset.mem_insert.mp (hst (show z v ∈ {a b, z v} by simp)) with h | h
        · exact (az b v h.symm).elim
        · obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp h
          exact zi hwv ▸ hw
      exact ⟨u, hu, hc, hvu, rfl⟩
  · rintro ⟨u, hu, hc, hv, rfl⟩
    refine ⟨(q7 _).mpr (Or.inr ⟨b, Or.inr ⟨u, hu, rfl⟩⟩), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (bBw b u), b3A, hc]
    · exact Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self _ _,
        Finset.singleton_subset_iff.mpr
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv))⟩
theorem abeH (b : Bool) (v : E) :
    {t : Finset (E × ℝ) | t ∈ J.faces ∧ t.card = 3 ∧ {a b, z v} ⊆ t}.ncard =
      {t : Finset E | t ∈ (L b).faces ∧ t.card = 2 ∧ v ∈ t}.ncard := by
  have he : {t : Finset (E × ℝ) | t ∈ J.faces ∧ t.card = 3 ∧ {a b, z v} ⊆ t} =
      (fun t : Finset E ↦ insert (a b) (t.image z)) ''
        {t : Finset E | t ∈ (L b).faces ∧ t.card = 2 ∧ v ∈ t} := by
    ext t
    rw [mem_ofPred, abeG K L J q7 b v t]
    exact ⟨fun ⟨u, hu, hc, hv, he⟩ ↦ ⟨u, ⟨hu, hc, hv⟩, he.symm⟩,
      fun ⟨u, ⟨hu, hc, hv⟩, he⟩ ↦ ⟨u, hu, hc, hv, he.symm⟩⟩
  rw [he, ncard_image_of_injective _ (mVY b)]
open Classical in
theorem abex
    (hdis : Disjoint (L false).space (L true).space)
    (fq : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
        if ∃ b, s ∈ (L b).faces then 1 else 2)
    (lW : ∀ b v, v ∈ (L b).vertices →
      {t : Finset E | t ∈ (L b).faces ∧ t.card = 2 ∧ v ∈ t}.ncard = 2) :
    ∀ s ∈ J.faces, s.card = 2 →
      {t : Finset (E × ℝ) | t ∈ J.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2 := by
  classical
  intro s hs hsc
  rcases (q7 s).mp hs with ⟨u, hu, rfl⟩ | ⟨b, rfl | ⟨u, hu, rfl⟩⟩
  · have huc : u.card = 2 := (b3A u).symm.trans hsc
    by_cases hm : ∃ b, u ∈ (L b).faces
    · obtain ⟨b, hb⟩ := hm
      apply abeF K L J q7 u huc b hb hdis
      simpa only [if_pos (show ∃ b, u ∈ (L b).faces from ⟨b, hb⟩)] using fq u hu huc
    · rw [abeE K L J q7 u huc (by simpa using hm)]
      simpa only [if_neg hm] using fq u hu huc
  · simp only [Finset.card_singleton] at hsc
    omega
  · have huc : u.card = 1 := by
      rw [Finset.card_insert_of_notMem (bBw b u), b3A] at hsc
      omega
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp huc
    simp only [Finset.image_singleton]
    rw [abeH K L J q7]
    exact lW b v hu
end PoincareMT.aY.dO.Annuli
end
section
open Set
namespace Geometry
variable {E F X : Type*}
noncomputable def cjt (Q : E → F) (c : E × ℝ → X) (d : F × ℝ → X) :
    E × ℝ → X := fun z => if 0 ≤ z.2 then c z else d (Q z.1, -z.2)
theorem e5d (Q : E → F) (c : E × ℝ → X) (d : F × ℝ → X)
    {z : E × ℝ} (ht : 0 ≤ z.2) : cjt Q c d z = c z := by
  simp only [cjt, if_pos ht]
theorem rtA (Q : E → F) (c : E × ℝ → X) (d : F × ℝ → X)
    {L : Set E} (hzero : ∀ x ∈ L, c (x, 0) = d (Q x, 0))
    {z : E × ℝ} (hz : z.1 ∈ L) (ht : z.2 ≤ 0) :
    cjt Q c d z = d (Q z.1, -z.2) := by
  by_cases hpos : 0 ≤ z.2
  · have htime : z.2 = 0 := le_antisymm ht hpos
    have heq : z = (z.1, 0) := Prod.ext rfl htime
    rw [heq, e5d Q c d le_rfl, neg_zero]
    exact hzero z.1 hz
  · simp only [cjt, if_neg hpos]
variable {ι : Type*}
  [Qa E] [Qd ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qd ℝ F] [FiniteDimensional ℝ F]
  [Qe X] {e : ι → Qc X (Fin 3 → ℝ)}
theorem e5.ab9E
    {L : Set E} {K : Set F} {Q : E → F} {d : F × ℝ → X}
    (hd : e5 e d (K ×ˢ Icc (0 : ℝ) 1))
    (hQ : fF Q L) (b5A : MapsTo Q L K) :
    e5 e (fun z => d (Q z.1, -z.2)) (L ×ˢ Icc (-1 : ℝ) 0) := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJI, _⟩, _⟩, _⟩ :=
    aa2 (show (-1 : ℝ) < 0 by norm_num)
  let A : ℝ →ᴬ[ℝ] ℝ := -(ContinuousAffineMap.id ℝ ℝ)
  have hA : fF (fun t : ℝ => -t) (Icc (-1 : ℝ) 0) :=
    ⟨J, hJ, hJI, J.wY A⟩
  obtain ⟨P, hP, hPs, hPa⟩ := hQ.prodMap hA
  have hmap : MapsTo (Prod.map Q (fun t : ℝ => -t)) P.space
      (K ×ˢ Icc (0 : ℝ) 1) := by
    intro z hz
    have h := hPs.subset hz
    exact ⟨b5A h.1, by dsimp; linarith [h.2.2], by dsimp; linarith [h.2.1]⟩
  have h := hd.afH P hP ⟨P, hP, rfl, hPa⟩ hmap
  exact hPs ▸ h
theorem ab9F
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz (Fin 3 → ℝ))
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    {K : Set F} {Q : E → F} {c : E × ℝ → X} {d : F × ℝ → X}
    (hc : e5 e c (L.space ×ˢ Icc (0 : ℝ) 1))
    (hd : e5 e d (K ×ˢ Icc (0 : ℝ) 1))
    (hQ : fF Q L.space) (b5A : MapsTo Q L.space K)
    (hzero : ∀ x ∈ L.space, c (x, 0) = d (Q x, 0)) :
    e5 e (cjt Q c d) (L.space ×ˢ Icc (-1 : ℝ) 1) := by
  have aeB : e5 e (cjt Q c d)
      (L.space ×ˢ Icc (0 : ℝ) 1) :=
    hc.congr (fun z hz => (e5d Q c d hz.2.1).symm)
  have aec : e5 e (cjt Q c d)
      (L.space ×ˢ Icc (-1 : ℝ) 0) :=
    (hd.ab9E hQ b5A).congr
      (fun z hz => (rtA Q c d hzero hz.1 hz.2.2).symm)
  have hclosed : IsClosed L.space := (L.adC hL).isClosed
  have hcont : Qf (cjt Q c d) (L.space ×ˢ Icc (-1 : ℝ) 1) := by
    apply (aec.continuousOn.union_of_isClosed aeB.continuousOn
      (hclosed.prod isClosed_Icc) (hclosed.prod isClosed_Icc)).mono
    intro z hz
    by_cases ht : z.2 ≤ 0
    · exact Or.inl ⟨hz.1, hz.2.1, ht⟩
    · exact Or.inr ⟨hz.1, (not_le.mp ht).le, hz.2.2⟩
  obtain ⟨P, hP, hPs⟩ := L.bJ0 hL
    (show (-1 : ℝ) < 1 by norm_num)
  obtain ⟨N, hN, hNs⟩ := L.bJ0 hL
    (show (-1 : ℝ) < 0 by norm_num)
  obtain ⟨J, hJ, hJs⟩ := L.bJ0 hL
    (show (0 : ℝ) < 1 by norm_num)
  let pieces : Bool → SimplicialComplex ℝ (E × ℝ)
    | false => N
    | true => J
  have hfinite (b : Bool) : (pieces b).faces.Finite := by
    cases b <;> assumption
  have hPL (b : Bool) : e5 e (cjt Q c d) (pieces b).space := by
    cases b
    · exact hNs.symm ▸ aec
    · exact hJs.symm ▸ aeB
  have aR7 : P.space ⊆ ⋃ b, (pieces b).space := by
    intro z hz
    have h := hPs.subset hz
    by_cases ht : z.2 ≤ 0
    · exact mem_iUnion.mpr ⟨false, hNs.symm.subset ⟨h.1, h.2.1, ht⟩⟩
    · exact mem_iUnion.mpr ⟨true, hJs.symm.subset ⟨h.1, (not_le.mp ht).le, h.2.2⟩⟩
  have h := dJD hcover lV P hP pieces hfinite
    (hPs.symm ▸ hcont) hPL aR7
  exact hPs ▸ h
end Geometry
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X Y G ι κ : Type*} [Qe X] [Qe Y]
  [Qa G] [Qd ℝ G] [FiniteDimensional ℝ G]
  {e : ι → Qc X V3}
  {d : κ → Qc Y V3} {R : Set X} {T : Set Y}
theorem aa8.achj
    {f : C(R, T)} (hf : aa8 e d f)
    (hfi : InjOn f ((Subtype.val : R → X) ⁻¹' frontier R))
    (K : SimplicialComplex ℝ G) (hK : K.faces.Finite)
    (q : G → R) (hq : Qf q K.space)
    (hqB : MapsTo q K.space ((Subtype.val : R → X) ⁻¹' frontier R))
    (hfq : e5 d (fun z => (f (q z) : Y)) K.space) :
    e5 e (fun z => (q z : X)) K.space := by
  classical
  have hqc : Qf (fun z => (q z : X)) K.space :=
    continuous_subtype_val.comp_continuousOn hq
  refine ⟨hqc, ?_⟩
  intro x
  obtain ⟨B, J, V, hJ, hV, nbP, hVB, hJt, c0l, hVJ, aXD, dtD⟩ :=
    hf.bh2.achk (hqB x.property)
  let r : V3 → R := fun z =>
    if hz : B.symm z ∈ R then ⟨B.symm z, hz⟩ else q x
  have aDn (z : V3) (hz : z ∈ J.space) : (r z : X) = B.symm z := by
    have hzR : B.symm z ∈ R :=
      hf.bh2.closed.closure_subset (frontier_subset_closure (c0l hz))
    simp only [r, dif_pos hzR]
  have hrB (z : V3) (hz : z ∈ J.space) :
      r z ∈ (Subtype.val : R → X) ⁻¹' frontier R := by
    change (r z : X) ∈ frontier R
    rw [aDn z hz]
    exact c0l hz
  have hr : Qf r J.space :=
    Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
      ((B.symm.continuousOn.mono hJt).congr aDn)
  have hre : e5 e (fun z => (r z : X)) J.space :=
    aXD.congr (fun z hz => (aDn z hz).symm)
  have hfr : e5 d (fun z => (f (r z) : Y)) J.space :=
    hf.duM J hJ r hr hre (fun _ _ => mem_univ _)
  have achl : InjOn (fun z => (f (r z) : Y)) J.space := by
    intro z hz w hw heq
    have hrw : r z = r w := hfi (hrB z hz) (hrB w hw) (Subtype.ext heq)
    have hbw : B.symm z = B.symm w :=
      (aDn z hz).symm.trans ((congrArg Subtype.val hrw).trans (aDn w hw))
    exact B.symm.injOn (hJt hz) (hJt hw) hbw
  obtain ⟨i, hqxi⟩ := hf.bh2.cover (q x)
  let O : Set K.space := (fun y => (q y : X)) ⁻¹' (V ∩ (e i).source)
  have hO : IsOpen O := (hV.inter (e i).open_source).preimage hqc.domRestrict
  obtain ⟨N, W, hN, hNK, hW, hxW, hWN, hNO⟩ :=
    K.a7f hK x hO ⟨nbP, hqxi⟩
  have hqV (y : G) (hy : y ∈ N.space) : (q y : X) ∈ V :=
    (hNO (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy)).1
  have hqi (y : G) (hy : y ∈ N.space) : (q y : X) ∈ (e i).source :=
    (hNO (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy)).2
  have i1Q (y : G) (hy : y ∈ N.space) : (q y : X) ∈ B.source :=
    hVB (hqV y hy)
  have hqJ : MapsTo (fun y => B (q y)) N.space J.space := by
    intro y hy
    exact hVJ (q y) (hqV y hy) (hqB (hNK hy))
  have hrq (y : G) (hy : y ∈ N.space) : r (B (q y)) = q y := by
    apply Subtype.ext
    rw [aDn _ (hqJ hy), B.left_inv (i1Q y hy)]
  have achn : Qf (fun y => B (q y)) N.space :=
    B.continuousOn.comp (hqc.mono hNK) (fun y hy => i1Q y hy)
  have hfrq : e5 d
      ((fun z => (f (r z) : Y)) ∘ (fun y => B (q y))) N.space :=
    (hfq.restrict_finite N hN hNK).congr (fun y hy => by
      change (f (q y) : Y) = (f (r (B (q y))) : Y)
      rw [hrq y hy])
  have achp : fF (fun y => B (q y)) N.space :=
    hfr.a4T hf.ciT.compatible
      achl N hN achn hqJ hfrq
  have apo := ((aTW V3 _).mp (dtD i)).1
  have nbR := apo.afH achp (by
    intro y hy
    change B (q y) ∈ B.target ∧ B.symm (B (q y)) ∈ (e i).source
    refine ⟨B.map_source (i1Q y hy), ?_⟩
    rw [B.left_inv (i1Q y hy)]
    exact hqi y hy)
  have hfinal : fF (fun y => e i (q y)) N.space :=
    nbR.congr (fun y hy => by
      change e i (B.symm (B (q y))) = e i (q y)
      rw [B.left_inv (i1Q y hy)])
  exact ⟨i, N, W, hN, hNK, hW, hxW, hWN, fun y hy => hqi y hy, hfinal⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aa8.rsH
    {X Y ι κ : Type*} [Qe X] [T2Space X] [Qe Y]
    {e : ι → Qc X V3}
    {d : κ → Qc Y V3} {R N : Set X} {T : Set Y}
    {f : C(R, T)} (hf : aa8 e d f)
    (he : j3 e N) (hN : Qg N) (hne : N.Nonempty) (hNR : N ⊆ R) :
    aa8 e d (f.comp (ContinuousMap.inclusion hNR)) := by
  classical
  obtain ⟨s, _, K, _, H, g, _, _, _, hK, _, _, _, _, _, _, hgc, ag6, abw, _⟩ :=
    he.eiY hN hne
  let q : (s → ℝ × V3) → R := fun z => ⟨g z, hNR (g z).property⟩
  have hval : Qf (fun z => (g z : X)) K.space :=
    continuous_subtype_val.comp_continuousOn hgc
  have hqc : Qf q K.space := by
    apply Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
    exact hval
  have akv : e5 e (fun z => (q z : X)) K.space := abw
  have htarget := hf.duM K hK q hqc akv (fun _ _ => mem_univ _)
  have hg (z : K.space) : g z = H.symm z := Subtype.ext (ag6 z)
  have hsurj : Function.Surjective (fun z : K.space => g z) := by
    intro x
    exact ⟨H x, (hg (H x)).trans (H.symm_apply_apply x)⟩
  have hgi : Topology.IsEmbedding (fun z : K.space => g z) := by
    have heq : (fun z : K.space => g z) = H.symm := funext hg
    rw [heq]
    exact H.symm.isEmbedding
  apply gXQ (E := s → ℝ × V3)
    e d he hf.ciT (f.comp (ContinuousMap.inclusion hNR))
  intro x
  obtain ⟨z, hz⟩ := hsurj x
  exact ⟨K, g, z, hK, hgc, hgi, hz,
    hsurj.range_eq.symm ▸ Filter.univ_mem, abw, htarget⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => closedBall (0 : V3) 1
local notation "Q3" => sphere (0 : V3) 1
variable {E X ι : Type*} [Qa E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qe X]
  {e : ι → Qc X V3} {C S : Set X} {B : Set E}
theorem adW.achh
    (b : adW e C S)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hKB : K.space = B)
    (H : B ≃ₜ S) (f : E → X) (hf : e5 e f B)
    (anh : ∀ z : B, (H z : X) = f z) :
    ∃ qH : B ≃ₜ Q3, qH.f8 ∧
      ∀ z : B, b.map (qH z) = f z := by
  classical
  let rb : Q3 ≃ₜ S :=
    b.parametrization.aqz sphere_subset_closedBall b.aoY
      (fun x => (b.aBy x).symm)
  let qH : B ≃ₜ Q3 := H.trans rb.symm
  have hvalue (z : B) : b.map (qH z) = f z := by
    rw [b.map_eq ⟨qH z, sphere_subset_closedBall (qH z).property⟩]
    change (rb (rb.symm (H z)) : X) = f z
    rw [rb.apply_symm_apply, anh]
  let q : E → V3 := fun x => if hx : x ∈ B then qH ⟨x, hx⟩ else 0
  have abR (x : B) : q x = (qH x : V3) := by
    simp only [q, dif_pos x.property]
  have aVd : Qf q B := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.comp qH.continuous).congr
      (fun x => (abR x).symm)
  have aMB : MapsTo q B C3 := by
    intro x hx
    rw [abR ⟨x, hx⟩]
    exact sphere_subset_closedBall (qH ⟨x, hx⟩).property
  have achi : InjOn b.map C3 := by
    intro x hx y hy hxy
    have h : (⟨x, hx⟩ : C3) = ⟨y, hy⟩ := b.isEmbedding.injective hxy
    exact congrArg Subtype.val h
  have hcomp : e5 e (b.map ∘ q) B :=
    hf.congr (by
      intro x hx
      change f x = b.map (q x)
      rw [abR ⟨x, hx⟩, hvalue])
  have hq := b.afd.a4T lV achi K hK
    (aVd.mono hKB.subset) (fun _ hx => aMB (hKB.subset hx))
    (hKB.symm ▸ hcomp)
  exact ⟨qH, ⟨q, hKB ▸ hq, fun z => (abR z).symm⟩, hvalue⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry
variable {E F V X ι : Type*}
  [Qa E] [Qd ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qd ℝ F] [FiniteDimensional ℝ F]
  [Qa V] [Qd ℝ V] [Qe X]
theorem e5.rpE
    {e : ι → Qc X V} {u : E → F} {f : F → X} {S : Set E}
    (hu : fF u S) (hinj : InjOn u S)
    (hf : e5 e (f ∘ u) S) :
    ∃ K : SimplicialComplex ℝ F,
      K.faces.Finite ∧ K.space = u '' S ∧ e5 e f K.space := by
  obtain ⟨b, hb, atC⟩ := hu.akI hinj
  obtain ⟨r, hr, aDn⟩ := hb.symm
  have hr' := hr
  obtain ⟨K, hK, hKs, _⟩ := hr'
  have hrmem (y : F) (hy : y ∈ K.space) : r y ∈ S := by
    have he := aDn ⟨y, hKs.subset hy⟩
    rw [← he]
    exact (b.symm ⟨y, hKs.subset hy⟩).property
  have hright (y : F) (hy : y ∈ K.space) : u (r y) = y := by
    have he := aDn ⟨y, hKs.subset hy⟩
    rw [← he, ← atC, b.apply_symm_apply]
  refine ⟨K, hK, hKs, ?_⟩
  have hcomp := hf.afH K hK (hKs.symm ▸ hr) hrmem
  exact hcomp.congr (fun y hy => congrArg f (hright y hy))
end Geometry
namespace PoincareMT.aY.aqa
variable (p : ℝ) [Fact (0 < p)]
def bhA (b : Bool) : Set ℝ :=
  if b then Icc (p / 2) p else Icc 0 (p / 2)
def quarter (b : Bool × Bool) : Set (ℝ × ℝ) :=
  bhA p b.1 ×ˢ bhA p b.2
theorem f7I (b : Bool) : bhA p b ⊆ Icc 0 p := by
  have hp := (Fact.out : 0 < p)
  cases b <;> simp only [bhA, Bool.false_eq_true, if_false, if_true]
  · intro x hx
    exact ⟨hx.1, by linarith [hx.2]⟩
  · intro x hx
    exact ⟨by linarith [hx.1], hx.2⟩
theorem rwB (b : Bool × Bool) : quarter p b ⊆ Icc 0 p ×ˢ Icc 0 p :=
  fun _ hx => ⟨f7I p b.1 hx.1, f7I p b.2 hx.2⟩
theorem achA : (⋃ b, quarter p b) = Icc 0 p ×ˢ Icc 0 p := by
  apply Subset.antisymm
  · exact iUnion_subset (rwB p)
  · intro z hz
    have hex (x : ℝ) (hx : x ∈ Icc 0 p) : ∃ b, x ∈ bhA p b := by
      by_cases h : x ≤ p / 2
      · exact ⟨false, hx.1, h⟩
      · exact ⟨true, (le_of_not_ge h), hx.2⟩
    obtain ⟨b, hb⟩ := hex z.1 hz.1
    obtain ⟨c, hc⟩ := hex z.2 hz.2
    exact mem_iUnion.mpr ⟨(b, c), hb, hc⟩
theorem achB (b : Bool × Bool) :
    ∃ K : SimplicialComplex ℝ (ℝ × ℝ), K.faces.Finite ∧ K.space = quarter p b := by
  have hp := (Fact.out : 0 < p)
  have hI (c : Bool) : c8 ℝ (bhA p c)
      (if c then {p / 2, p} else {0, p / 2}) := by
    cases c
    · exact aa2 (by linarith : (0 : ℝ) < p / 2)
    · exact aa2 (by linarith : p / 2 < p)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := (hI b.1).prod (hI b.2)
  exact ⟨K, hK, hKs⟩
theorem achC (b : Bool × Bool) :
    InjOn (fun z : ℝ × ℝ => ((z.1 : AddCircle p), (z.2 : AddCircle p)))
      (quarter p b) := by
  have hp := (Fact.out : 0 < p)
  have jU (c : Bool) {x y : ℝ} (hx : x ∈ bhA p c)
      (hy : y ∈ bhA p c) (h : (x : AddCircle p) = (y : AddCircle p)) : x = y := by
    rcases (AddCircle.coR
      (f7I p c hx) (f7I p c hy)).mp h with
      he | ⟨hx0, hyp⟩ | ⟨hxp, hy0⟩
    · exact he
    · cases c <;> simp only [bhA, Bool.false_eq_true, if_false, if_true] at hx hy
      · linarith [hy.2]
      · linarith [hx.1]
    · cases c <;> simp only [bhA, Bool.false_eq_true, if_false, if_true] at hx hy
      · linarith [hx.2]
      · linarith [hy.1]
  intro z hz w hw he
  exact Prod.ext (jU b.1 hz.1 hw.1 (congrArg Prod.fst he))
    (jU b.2 hz.2 hw.2 (congrArg Prod.snd he))
theorem achD
    {E V X ι : Type*} [Qa E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qa V] [Qd ℝ V]
    [FiniteDimensional ℝ V] [Qe X]
    (e : ι → Qc X V)
    (he : ∀ x : X, ∃ i, x ∈ (e i).source)
    (hc : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    (u : ℝ × ℝ → E) (hu : fF u (Icc 0 p ×ˢ Icc 0 p))
    (himage : u '' (Icc 0 p ×ˢ Icc 0 p) = J.space)
    (abD : ∀ z w : Square p,
      u (z.1, z.2) = u (w.1, w.2) → projection p z = projection p w)
    (f : E → X) (hf : Qf f J.space)
    (hcomp : e5 e (f ∘ u) (Icc 0 p ×ˢ Icc 0 p)) :
    e5 e f J.space := by
  have aiE (b : Bool × Bool) : ∃ K : SimplicialComplex ℝ E,
      K.faces.Finite ∧ K.space = u '' quarter p b ∧ e5 e f K.space := by
    obtain ⟨L, hL, hLs⟩ := achB p b
    have hsub : L.space ⊆ Icc 0 p ×ˢ Icc 0 p := hLs.subset.trans (rwB p b)
    have hi : InjOn u L.space := by
      intro z hz w hw heq
      exact achC p b (hLs.subset hz) (hLs.subset hw)
        (abD (⟨z.1, (hsub hz).1⟩, ⟨z.2, (hsub hz).2⟩)
          (⟨w.1, (hsub hw).1⟩, ⟨w.2, (hsub hw).2⟩) heq)
    simpa only [hLs] using (hcomp.restrict_finite L hL hsub).rpE
      (hu.restrict L hL hsub) hi
  choose K hK hKs hPL using aiE
  apply dJD he hc J hJ K hK hf hPL
  intro x hx
  obtain ⟨z, hz, rfl⟩ := himage.symm.subset hx
  obtain ⟨b, hb⟩ := mem_iUnion.mp ((achA p).symm.subset hz)
  exact mem_iUnion.mpr ⟨b, (hKs b).symm.subset ⟨z, hb, rfl⟩⟩
end PoincareMT.aY.aqa
end
section
open Set Geometry
namespace PoincareMT.aY
variable {ι κ β : Type*} [Fintype ι] [Fintype κ]
  {L : Submodule ℤ (κ → ℝ)}
local notation "Vcoord" => ((ι ⊕ κ) → ℝ)
local notation "X" => lY ι κ L
local notation "pi" => aU8 ι κ L
theorem aex.naH
    {E : Type*} [Qa E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {d : β → Qc X (Fin 3 → ℝ)}
    (hd : aex ι κ L d)
    (T : C(X, X)) (B : Vcoord →ᴬ[ℝ] Vcoord) (hB : ∀ v, T (pi v) = pi (B v))
    {Y : E → X} {S : Set E} (hY : e5 d Y S) :
    e5 d (T ∘ Y) S := by
  classical
  refine ⟨T.continuous.comp_continuousOn hY.continuousOn, ?_⟩
  intro x
  obtain ⟨i, J, V, hJ, hJS, hV, hxV, hVJ, hYi, aae⟩ := hY.coordinates x
  obtain ⟨a0, ha0⟩ := hd.cMT i
  let split := (ContinuousLinearEquiv.sumPiEquivProdPi ℝ ι κ
    (fun _ => ℝ)).toContinuousAffineEquiv
  let a := a0.trans split.symm
  have ha (z : Fin 3 → ℝ) (hz : z ∈ (d i).target) : pi (a z) = (d i).symm z := by
    rw [ha0 z hz]
    rfl
  let v : E → ((ι ⊕ κ) → ℝ) := a ∘ (d i) ∘ Y
  have hv : fF v J.space := by
    simpa only [v, Function.comp_def, ContinuousAffineEquiv.coe_toContinuousAffineMap] using
      aae.postcomp a.toContinuousAffineMap
  have aAx (y : E) (hy : y ∈ J.space) : pi (v y) = Y y := by
    change pi (a (d i (Y y))) = Y y
    rw [ha _ ((d i).map_source (hYi hy)), (d i).left_inv (hYi hy)]
  have hlocal : e5 d (T ∘ Y) J.space := by
    apply (hd.cxg (hv.postcomp B)).congr
    intro y hy
    change pi (B (v y)) = T (Y y)
    rw [← hB, aAx y hy]
  have hxJ : (x : E) ∈ J.space := hVJ ⟨x, hxV, rfl⟩
  obtain ⟨j, N, W, hN, hNJ, hW, hxW, hWN, htarget, oA⟩ :=
    hlocal.coordinates ⟨x, hxJ⟩
  obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp hW
  have xQ : (x : E) ∈ O := by
    change (⟨x, hxJ⟩ : J.space) ∈ Subtype.val ⁻¹' O
    rw [hOW]
    exact hxW
  refine ⟨j, N, V ∩ (Subtype.val : S → E) ⁻¹' O,
    hN, hNJ.trans hJS, hV.inter (hO.preimage continuous_subtype_val),
    ⟨hxV, xQ⟩, ?_, htarget, oA⟩
  rintro y ⟨z, hz, rfl⟩
  have hzJ : (z : E) ∈ J.space := hVJ ⟨z, hz.1, rfl⟩
  have hzW : (⟨z, hzJ⟩ : J.space) ∈ W := by
    rw [← hOW]
    exact hz.2
  exact hWN ⟨⟨z, hzJ⟩, hzW, rfl⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "B" => closedBall (0 : V3) 1
local notation "B0" => closedBall (0 : V3) (7 / 8)
local notation "Q" => sphere (0 : V3) 1
local notation "Q0" => sphere (0 : V3) (7 / 8)
local notation "T" => (norm : V3 → ℝ) ⁻¹' Icc (7 / 8) 1
variable {X ι : Type*} [Qe X] [T2Space X]
  {e : ι → Qc X V3} {C N S K Bdy : Set X}
theorem rpS
    (ejG : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (J : SimplicialComplex ℝ V3) (hJ : J.faces.Finite) (hJT : J.space = T)
    (hcover : C ∪ N = K) (adq : C ∩ N = S)
    (hBdy : Bdy ⊆ K) (bao : Disjoint C Bdy)
    (f0 f1 : V3 → X)
    (h0 : e5 e f0 B0) (h1 : e5 e f1 T)
    (hi0 : InjOn f0 B0) (hi1 : InjOn f1 T)
    (cJJ : f0 '' B0 = C) (cJK : f1 '' T = N)
    (gX3 : ∀ x ∈ T, f1 x ∈ S ↔ x ∈ Q0)
    (ehH : ∀ x ∈ T, f1 x ∈ Bdy ↔ x ∈ Q)
    (hagree : EqOn f0 f1 Q0) : Nonempty (adW e K Bdy) := by
  classical
  obtain ⟨hsource, hinter, hQT⟩ := ab0k
  have hB0B : B0 ⊆ B := fun _ hx => hsource.subset (Or.inl hx)
  have hTB : T ⊆ B := fun _ hx => hsource.subset (Or.inr hx)
  have c4v {x : V3} (hx : x ∈ B) (hxt : x ∉ T) : x ∈ B0 :=
    (hsource.symm.subset hx).resolve_right hxt
  let f : V3 → X := fun x => if x ∈ T then f1 x else f0 x
  have hfT {x : V3} (hx : x ∈ T) : f x = f1 x := if_pos hx
  have hf0 {x : V3} (hx : x ∈ B0) : f x = f0 x := by
    by_cases hxt : x ∈ T
    · exact (hfT hxt).trans (hagree (hinter.subset ⟨hx, hxt⟩)).symm
    · exact if_neg hxt
  have h0f : e5 e f B0 := h0.congr (fun _ hx => (hf0 hx).symm)
  have h1f : e5 e f T := h1.congr (fun _ hx => (hfT hx).symm)
  have hc : Qf f B := by
    rw [← hsource]
    exact h0f.continuousOn.union_of_isClosed h1f.continuousOn isClosed_closedBall
      (isClosed_Icc.preimage continuous_norm)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K0, hK0, rpU, _⟩, _⟩, _⟩ :=
    rpV (ι := Fin 3) (by norm_num : (0 : ℝ) < 7 / 8)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨KB, hKB, h6i, _⟩, _⟩, _⟩ :=
    arl (ι := Fin 3)
  let pieces : Bool → SimplicialComplex ℝ V3
    | false => K0
    | true => J
  have aiE (i : Bool) : (pieces i).faces.Finite := by
    cases i
    · exact hK0
    · exact hJ
  have hPL (i : Bool) : e5 e f (pieces i).space := by
    cases i
    · exact rpU.symm ▸ h0f
    · exact hJT.symm ▸ h1f
  have hcov : KB.space ⊆ ⋃ i, (pieces i).space := by
    intro x hx
    rcases hsource.symm.subset (h6i.subset hx) with hx0 | hx1
    · exact mem_iUnion.mpr ⟨false, rpU.symm.subset hx0⟩
    · exact mem_iUnion.mpr ⟨true, hJT.symm.subset hx1⟩
  have hf : e5 e f B := by
    have h := dJD ejG lV KB hKB pieces
      aiE (h6i.symm ▸ hc) hPL hcov
    exact h6i ▸ h
  have dPo {x : V3} (hx : x ∈ B0) : f0 x ∈ C := cJJ.subset ⟨x, hx, rfl⟩
  have fd2 {x : V3} (hx : x ∈ T) : f1 x ∈ N := cJK.subset ⟨x, hx, rfl⟩
  have hfi : InjOn f B := by
    intro x hx y hy hxy
    by_cases hxt : x ∈ T <;> by_cases hyt : y ∈ T
    · rw [hfT hxt, hfT hyt] at hxy
      exact hi1 hxt hyt hxy
    · have hy0 := c4v hy hyt
      have hxS : f1 x ∈ S := adq.subset
        ⟨by rw [← hfT hxt, hxy, hf0 hy0]; exact dPo hy0, fd2 hxt⟩
      have hx0 : x ∈ B0 := sphere_subset_closedBall ((gX3 x hxt).mp hxS)
      rw [hf0 hx0, hf0 hy0] at hxy
      exact hi0 hx0 hy0 hxy
    · have hx0 := c4v hx hxt
      have hyS : f1 y ∈ S := adq.subset
        ⟨by rw [← hfT hyt, ← hxy, hf0 hx0]; exact dPo hx0, fd2 hyt⟩
      have hy0 : y ∈ B0 := sphere_subset_closedBall ((gX3 y hyt).mp hyS)
      rw [hf0 hx0, hf0 hy0] at hxy
      exact hi0 hx0 hy0 hxy
    · have hx0 := c4v hx hxt
      have hy0 := c4v hy hyt
      rw [hf0 hx0, hf0 hy0] at hxy
      exact hi0 hx0 hy0 hxy
  have himage : f '' B = K := by
    apply Subset.antisymm
    · rintro x ⟨z, hz, rfl⟩
      apply hcover.subset
      by_cases hzt : z ∈ T
      · exact Or.inr (by rw [hfT hzt]; exact fd2 hzt)
      · have hz0 := c4v hz hzt
        exact Or.inl (by rw [hf0 hz0]; exact dPo hz0)
    · intro x hx
      rcases hcover.symm.subset hx with hx0 | hx1
      · obtain ⟨z, hz, rfl⟩ := cJJ.symm.subset hx0
        exact ⟨z, hB0B hz, hf0 hz⟩
      · obtain ⟨z, hz, rfl⟩ := cJK.symm.subset hx1
        exact ⟨z, hTB hz, hfT hz⟩
  have fq (x : B) : f x ∈ Bdy ↔ (x : V3) ∈ Q := by
    by_cases hxt : (x : V3) ∈ T
    · rw [hfT hxt]
      exact ehH x hxt
    · have hx0 := c4v x.property hxt
      have hnf : f x ∉ Bdy := by
        rw [hf0 hx0]
        exact Set.disjoint_left.mp bao (dPo hx0)
      have hnq : (x : V3) ∉ Q := fun h => hxt (hQT h)
      simp only [hnf, hnq]
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : V3) 1)
  let H : B ≃ₜ f '' B := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn f B hfi) (hc.domRestrict.subtype_mk _)
  exact ⟨{
    aoY := hBdy
    parametrization := H.trans (Homeomorph.setCongr himage)
    map := f
    map_eq := fun _ => rfl
    afd := hf
    aBy := fq
  }⟩
theorem ab0m
    (ejG : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (J : SimplicialComplex ℝ V3) (hJ : J.faces.Finite) (hJT : J.space = T)
    (hcover : C ∪ N = K) (adq : C ∩ N = S)
    (bao : Disjoint C (frontier K))
    (f0 f1 : V3 → X)
    (h0 : e5 e f0 B0) (h1 : e5 e f1 T)
    (hi0 : InjOn f0 B0) (hi1 : InjOn f1 T)
    (cJJ : f0 '' B0 = C) (cJK : f1 '' T = N)
    (gX3 : ∀ x ∈ T, f1 x ∈ S ↔ x ∈ Q0)
    (ehH : ∀ x ∈ T, f1 x ∈ frontier K ↔ x ∈ Q)
    (hagree : EqOn f0 f1 Q0) : Nonempty (adW e K (frontier K)) := by
  have hC : Qg C := cJJ ▸
    (isCompact_closedBall (0 : V3) (7 / 8)).image_of_continuousOn h0.continuousOn
  have hT : Qg T := hJT ▸ J.adC hJ
  have hN : Qg N := cJK ▸ hT.image_of_continuousOn h1.continuousOn
  have hK : Qg K := hcover ▸ hC.union hN
  exact rpS ejG lV J hJ hJT
    hcover adq hK.isClosed.frontier_subset bao f0 f1 h0 h1 hi0 hi1
    cJJ cJK gX3 ehH hagree
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY.adW
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
variable {E X ι : Type*} [Qe E] [Qe X] [T2Space X]
  {e : ι → Qc X V3} {K Db : Set X} {A : Set E}
theorem ab1d (c : E × ℝ → X)
    (hA : IsConnected A) (hc : Qf c (A ×ˢ I)) (hi : InjOn c (A ×ˢ I))
    {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε < δ) (hδ1 : δ ≤ 1)
    (hopen : IsOpen (c '' (A ×ˢ Ioo 0 δ)))
    (b : adW e Db (c '' (A ×ˢ {ε})))
    (hBC : Db ⊆ K \ (c '' (A ×ˢ Ico 0 ε)))
    (hC : IsConnected (K \ (c '' (A ×ˢ Ico 0 ε)))) :
    Db = K \ (c '' (A ×ˢ Ico 0 ε)) := by
  have hε1 : ε ≤ 1 := hεδ.le.trans hδ1
  have hSO : c '' (A ×ˢ {ε}) ⊆ c '' (A ×ˢ Ioo 0 δ) := by
    apply image_mono
    intro z hz
    have ht : z.2 = ε := mem_singleton_iff.mp hz.2
    refine ⟨hz.1, ?_⟩
    rw [ht]
    exact ⟨hε, hεδ⟩
  have guB : A ×ˢ Ioo ε δ ⊆ A ×ˢ I := by
    intro z hz
    exact ⟨hz.1, (hε.trans hz.2.1).le, hz.2.2.le.trans hδ1⟩
  have m9w : IsConnected (c '' (A ×ˢ Ioo ε δ)) :=
    (hA.prod (isConnected_Ioo hεδ)).image c (hc.mono guB)
  have fyl : Disjoint (c '' (A ×ˢ Ioo ε δ)) (frontier Db) := by
    rw [b.frontier_eq]
    apply disjoint_left.mpr
    rintro x ⟨z, hz, rfl⟩ ⟨w, hw, heq⟩
    have ht : w.2 = ε := mem_singleton_iff.mp hw.2
    have hwI : w ∈ A ×ˢ I := by
      refine ⟨hw.1, ?_⟩
      rw [ht]
      exact ⟨hε.le, hε1⟩
    have hwz : w = z := hi hwI (guB hz) heq
    have hzt : z.2 = ε := (congrArg Prod.snd hwz).symm.trans ht
    exact (lt_irrefl ε) (hzt ▸ hz.2.1)
  obtain ⟨z0, hz0⟩ := hA.nonempty
  have hxS : c (z0, ε) ∈ c '' (A ×ˢ {ε}) := ⟨(z0, ε), ⟨hz0, rfl⟩, rfl⟩
  have ab1h : c (z0, ε) ∈ closure (interior Db) := by
    rw [b.aJn]
    exact b.aoY hxS
  obtain ⟨y, hyO, m9x⟩ := mem_closure_iff.mp ab1h _ hopen (hSO hxS)
  have hyV : y ∈ c '' (A ×ˢ Ioo ε δ) := by
    obtain ⟨z, hz, rfl⟩ := hyO
    have hge : ε ≤ z.2 := le_of_not_gt (fun h =>
      (hBC (interior_subset m9x)).2 ⟨z, ⟨hz.1, hz.2.1.le, h⟩, rfl⟩)
    have hne : z.2 ≠ ε := by
      intro ht
      have hS : c z ∈ c '' (A ×ˢ {ε}) := ⟨z, ⟨hz.1, ht⟩, rfl⟩
      have hf : c z ∈ frontier Db := b.frontier_eq.symm ▸ hS
      exact hf.2 m9x
    exact ⟨z, ⟨hz.1, lt_of_le_of_ne hge (Ne.symm hne), hz.2.2⟩, rfl⟩
  have m9y : c '' (A ×ˢ Ioo ε δ) ⊆ interior Db := by
    intro x hx
    have hxB : x ∈ Db :=
      (m9w.isPreconnected.e1s fyl hx hyV).mpr
        (interior_subset m9x)
    exact (mem_interior_iff_notMem_frontier hxB).mpr
      (fun hf => disjoint_left.mp fyl hx hf)
  have hlocal : (interior Db ∪ (c '' (A ×ˢ Ioo 0 δ))) ∩
      (K \ (c '' (A ×ˢ Ico 0 ε))) = Db := by
    ext x
    constructor
    · rintro ⟨hx | hx, hxC⟩
      · exact interior_subset hx
      · obtain ⟨z, hz, rfl⟩ := hx
        have hge : ε ≤ z.2 := le_of_not_gt (fun h =>
          hxC.2 ⟨z, ⟨hz.1, hz.2.1.le, h⟩, rfl⟩)
        rcases eq_or_lt_of_le hge with ht | ht
        · exact b.aoY ⟨z, ⟨hz.1, ht.symm⟩, rfl⟩
        · exact interior_subset (m9y ⟨z, ⟨hz.1, ht, hz.2.2⟩, rfl⟩)
    · intro hxB
      refine ⟨?_, hBC hxB⟩
      by_cases ftE : x ∈ c '' (A ×ˢ {ε})
      · exact Or.inr (hSO ftE)
      · left
        rw [b.dH8]
        exact ⟨hxB, ftE⟩
  let C : Set X := K \ (c '' (A ×ˢ Ico 0 ε))
  have bkK : IsClopen ((Subtype.val : C → X) ⁻¹' Db) := by
    refine ⟨b.isCompact.isClosed.preimage continuous_subtype_val, ?_⟩
    have heq : (Subtype.val : C → X) ⁻¹' Db =
        (Subtype.val : C → X) ⁻¹' (interior Db ∪ (c '' (A ×ˢ Ioo 0 δ))) := by
      ext x
      constructor
      · intro hx
        exact (hlocal.symm.subset hx).1
      · intro hx
        exact hlocal.subset ⟨hx, x.property⟩
    rw [heq]
    exact (isOpen_interior.union hopen).preimage continuous_subtype_val
  have hnonempty : ((Subtype.val : C → X) ⁻¹' Db).Nonempty :=
    ⟨⟨c (z0, ε), hBC (b.aoY hxS)⟩, b.aoY hxS⟩
  let : ConnectedSpace C := isConnected_iff_connectedSpace.mp hC
  have hall := bkK.eq_univ hnonempty
  apply Subset.antisymm hBC
  intro x hxC
  have h : (⟨x, hxC⟩ : C) ∈ (Subtype.val : C → X) ⁻¹' Db := hall.symm ▸ mem_univ _
  exact h
end PoincareMT.aY.adW
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qh E]
theorem ab7w
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (ac6 : ∀ p ∈ K.vertices, ∃ (a : E → ℝ),
      (K.jZ p).n9 a ∧ InjOn a (K.jZ p).space ∧
      a p ∈ interior (a '' (K.jZ p).space)) :
    (∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 2 ∧ s ⊆ t) ∧
      ∀ v, (K.lJ.pZ.neighborSet v).ncard = 2 := by
  classical
  have hbound : ∀ s ∈ K.faces, s.card ≤ 2 := by
    intro s hs
    obtain ⟨p, hps⟩ := K.nonempty_of_mem_faces hs
    obtain ⟨a, hf, hi, _⟩ := ac6 p (K.ala hs hps)
    have hsS : s ∈ (K.jZ p).faces :=
      ⟨hs, by simpa only [Finset.insert_eq_of_mem hps] using hs⟩
    have hsJ := (hf.aNm hi
      ((K.jZ p).subset_space hsS)).mpr hsS
    have hb := ((hf.afc hi).indep hsJ).card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simp only [Fintype.card_coe] at hb
    rw [Finset.card_image_iff.mpr (hi.mono ((K.jZ p).subset_space hsS))] at hb
    simpa using hb
  have hdegree : ∀ v, (K.lJ.pZ.neighborSet v).ncard = 2 := by
    intro v
    obtain ⟨a, hf, hi, hint⟩ := ac6 v v.property
    let S := K.jZ (v : E)
    have eoV : {(v : E)} ∈ K.faces := v.property
    have hvS : {(v : E)} ∈ S.faces :=
      ⟨eoV, by simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] using eoV⟩
    let J := hf.afc hi
    have hJ : J.faces.Finite := hf.apx hi (bnr hK v)
    have hvJ : ({(v : E)} : Finset E).image a ∈ J.faces :=
      (hf.aNm hi (S.subset_space hvS)).mpr hvS
    have hc := J.coY hJ hvJ (by simp)
      ⟨a v, by simp, by simpa only [J, hf.akX hi] using hint⟩
    rw [hf.bYK hi hvS] at hc
    have hSl : S.aaQ {(v : E)} = K.aaQ {(v : E)} := by
      rw [show S = K.ags {(v : E)} from
        (K.bUL v).symm]
      exact K.coZ (Finset.Subset.refl _)
    rw [hSl] at hc
    exact (K.cpl v).trans hc
  refine ⟨?_, hdegree⟩
  intro s hs
  have hpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces hs)
  have hle := hbound s hs
  by_cases hc : s.card = 2
  · exact ⟨s, hs, hc, Finset.Subset.refl _⟩
  have hc1 : s.card = 1 := by omega
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
  have hn := hdegree ⟨v, hs⟩
  obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (by omega :
    (K.lJ.pZ.neighborSet ⟨v, hs⟩).ncard ≠ 0)
  have u6 : ({v, (w : E)} : Finset E) ∈ K.faces := by
    have hh := hw.2
    change ({(⟨v, hs⟩ : K.vertices), w} : Finset K.vertices).map
      (Function.Embedding.subtype _) ∈ K.faces at hh
    simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype] using hh
  exact ⟨{v, (w : E)}, u6,
    Finset.card_pair (fun he => hw.1 (Subtype.ext he)), by simp⟩
theorem ab7x
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (ac6 : ∀ p ∈ K.vertices, ∃ (a : E → ℝ),
      (K.jZ p).n9 a ∧ InjOn a (K.jZ p).space ∧
      a p ∈ interior (a '' (K.jZ p).space)) :
    asa K.space := by
  classical
  obtain ⟨hpure, hdegree⟩ := K.ab7w hK ac6
  let : Finite K.vertices := (K.asy hK).to_subtype
  let G := K.lJ.pZ
  have u6 {v w : K.vertices} (hvw : G.Adj v w) :
      ({(v : E), (w : E)} : Finset E) ∈ K.faces := by
    have h := hvw.2
    change ({v, w} : Finset K.vertices).map (Function.Embedding.subtype _) ∈ K.faces at h
    simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype] using h
  have hinter {v w a b : K.vertices} (hvw : G.Adj v w) (hab : G.Adj a b) :
      segment ℝ (v : E) (w : E) ∩ segment ℝ (a : E) (b : E) ⊆
        convexHull ℝ (({(v : E), (w : E)} : Set E) ∩ {(a : E), (b : E)}) := by
    simpa only [Finset.coe_pair, convexHull_pair] using
      K.inter_subset_convexHull (u6 hvw) (u6 hab)
  have o7 : G.akK ((↑) : K.vertices → E) = K.space := by
    apply Subset.antisymm
    · rintro x ⟨v, w, hvw, hx⟩
      apply K.convexHull_subset_space (u6 hvw)
      simpa only [Finset.coe_pair, convexHull_pair] using hx
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
      obtain ⟨t, ht, htc, hst⟩ := hpure s hs
      obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.mp htc
      have hv := K.ala ht (Finset.mem_insert_self v {w})
      have hw := K.ala ht (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
      have hadj : G.Adj ⟨v, hv⟩ ⟨w, hw⟩ := by
        refine ⟨fun h => hvw (congrArg Subtype.val h), ?_⟩
        change ({(⟨v, hv⟩ : K.vertices), ⟨w, hw⟩} : Finset K.vertices).map
          (Function.Embedding.subtype _) ∈ K.faces
        simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype] using ht
      refine ⟨⟨v, hv⟩, ⟨w, hw⟩, hadj, ?_⟩
      simpa only [Finset.coe_pair, convexHull_pair] using convexHull_mono hst hxs
  obtain ⟨n, P, hP, hcover, hdis⟩ := G.f6X
    ((↑) : K.vertices → E) hdegree Subtype.val_injective
    (fun {_ _ _ _} hvw hab => hinter hvw hab)
  exact egz n P
    (fun i => ⟨(hP i).1, (hP i).2.1⟩) (o7.symm.trans hcover) hdis
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
theorem koY
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    (e : ι → OpenPartialHomeomorph X V3) {R : Set X}
    (he : j3 e R) (hR : IsCompact R)
    (p : ℝ) [Fact (0 < p)] (q : C(R, AddCircle p))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (hreg : ∀ theta ∈ ({a, b} : Set ℝ), ∀ x : R, q x = (theta : AddCircle p) →
      ∃ (d : ℝ) (ell : V3 →ᴬ[ℝ] ℝ) (v : V3) (T : OpenPartialHomeomorph X V3),
        (d : AddCircle p) = (theta : AddCircle p) ∧ ell.contLinear v = 1 ∧
        (x : X) ∈ T.source ∧ ell (T x) = 0 ∧
        (∀ i, (e i).symm.trans T ∈ jz V3) ∧
        ∀ y : R, (y : X) ∈ T.source → q y = ((ell (T y) + d : ℝ) : AddCircle p))
    (bVF : ∀ theta ∈ ({a, b} : Set ℝ), ∀ x : R,
      (x : X) ∈ frontier R → q x = (theta : AddCircle p) →
      ∃ (d : ℝ) (psi ell : V3 →ᴬ[ℝ] ℝ) (u v : V3) (T : OpenPartialHomeomorph X V3),
        (d : AddCircle p) = (theta : AddCircle p) ∧ psi.contLinear u = 1 ∧
        ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
        (x : X) ∈ T.source ∧ ell (T x) = 0 ∧ psi (T x) = 0 ∧
        (∀ i, (e i).symm.trans T ∈ jz V3) ∧
        (∀ y ∈ T.source, y ∈ R ↔ 0 ≤ psi (T y)) ∧
        (∀ y ∈ T.source, y ∈ frontier R ↔ psi (T y) = 0) ∧
        ∀ y : R, (y : X) ∈ T.source → q y = ((ell (T y) + d : ℝ) : AddCircle p)) :
    let N : Set X := Subtype.val '' (q ⁻¹' AddCircle.nV p a b)
    j3 e N ∧ frontier N = (N ∩ frontier R) ∪
      Subtype.val '' (q ⁻¹' {(a : AddCircle p), (b : AddCircle p)}) := by
  classical
  intro N
  let arc := AddCircle.nV p a b
  have afn : IsClosed arc := (AddCircle.br5 p a b).isClosed
  let : CompactSpace R := isCompact_iff_compactSpace.mp hR
  have hN : IsCompact N := (afn.preimage q.continuous).isCompact.image continuous_subtype_val
  have hNR : N ⊆ R := by rintro _ ⟨y, _, rfl⟩; exact y.property
  let M := (N ∩ frontier R) ∪ Subtype.val '' (q ⁻¹' {(a : AddCircle p), (b : AddCircle p)})
  have cW : frontier N ⊆ M := by
    have h := rnB hR q afn
    rw [AddCircle.dJZ p ha hab.le hb] at h
    exact h
  have hmem (y : X) : y ∈ N ↔ ∃ hy : y ∈ R, q ⟨y, hy⟩ ∈ arc := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, hz⟩
    · rintro ⟨hy, hq⟩
      exact ⟨⟨y, hy⟩, hq, rfl⟩
  have hMR : M ⊆ R := by
    rintro x (hx | ⟨y, _, rfl⟩)
    · exact hNR hx.1
    · exact y.property
  have abp (x : X) (hx : x ∈ M) :
      ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3) (G : OpenPartialHomeomorph X V3),
        ell.contLinear v = 1 ∧ x ∈ G.source ∧ ell (G x) = 0 ∧
        (∀ i, (e i).symm.trans G ∈ jz V3) ∧
        ∀ y ∈ G.source, y ∈ N ↔ 0 ≤ ell (G y) := by
    let x' : R := ⟨x, hMR hx⟩
    by_cases ao4 : q x' ∈ ({(a : AddCircle p), (b : AddCircle p)} : Set _)
    · obtain ⟨theta, lX, hxt⟩ : ∃ theta ∈ ({a, b} : Set ℝ), q x' = (theta : AddCircle p) := by
        rcases ao4 with h | h
        · exact ⟨a, Or.inl rfl, h⟩
        · exact ⟨b, Or.inr rfl, h⟩
      by_cases hxB : x ∈ frontier R
      · obtain ⟨d, psi, ell, u, v, T, hd, hpu, hlv, hpv, hxT, hlx, hpx,
          hT, hTR, hTB, hq⟩ := bVF theta lX x' hxB hxt
        obtain ⟨lambda, G, hxG, _, iZy, hG, _, hGN, _, _⟩ :=
          abUQ e p q ha hab hb lX hd
            psi ell u v T hpu hlv hpv hxT hpx hlx hT hTR hTB hq
        exact ⟨psi, u, G, hpu, hxG, iZy, hG,
          fun y hy => (hmem y).trans (hGN y hy)⟩
      · obtain ⟨d, ell, v, T, hd, hlv, hxT, hlx, hT, hq⟩ := hreg theta lX x' hxt
        obtain ⟨T', hTs, hTT, hT'⟩ :=
          m7W e T hT (isOpen_interior (s := R))
        have hxT' : x ∈ T'.source := hTs.symm.subset
          ⟨hxT, (mem_interior_iff_notMem_frontier x'.property).mpr hxB⟩
        have iZx : ell (T' x) = 0 := by rw [hTT]; exact hlx
        have hTR : T'.source ⊆ R := fun y hy => interior_subset (hTs.subset hy).2
        have hq' (y : R) (hy : (y : X) ∈ T'.source) :
            q y = ((ell (T' y) + d : ℝ) : AddCircle p) := by
          rw [hTT]
          exact hq y (hTs.subset hy).1
        obtain ⟨lambda, w, G, hlw, hxG, _, m7X, hG, hGN⟩ :=
          abUR e p q ha hab hb lX hd
            ell v T' hlv hxT' iZx hTR hT' hq'
        exact ⟨lambda, w, G, hlw, hxG, m7X, hG,
          fun y hy => (hmem y).trans (hGN y hy)⟩
    · have ajL : x ∈ N ∩ frontier R := by
        rcases hx with hx | ⟨y, hy, hyx⟩
        · exact hx
        · have hyx' : y = x' := Subtype.ext hyx
          exact False.elim (ao4 (hyx' ▸ hy))
      have hqx : q x' ∈ arc := by
        obtain ⟨hxR, hqx⟩ := (hmem x).mp ajL.1
        exact hqx
      have hqxI : q x' ∈ interior arc := by
        apply (mem_interior_iff_notMem_frontier hqx).mpr
        simpa only [arc, AddCircle.dJZ p ha hab.le hb] using ao4
      obtain ⟨U, hU, hUq⟩ := isOpen_induced_iff.mp (isOpen_interior.preimage q.continuous)
      have hxU : x ∈ U := hUq.symm.subset hqxI
      obtain ⟨ell, v, T, hlv, hxT, hlx, hT, hTR⟩ := he.halfspace x ajL.2
      obtain ⟨G, hGs, hGT, hG⟩ := m7W e T hT hU
      refine ⟨ell, v, G, hlv, hGs.symm.subset ⟨hxT, hxU⟩, ?_, hG, ?_⟩
      · rw [hGT]; exact hlx
      · intro y hy
        rw [hGT, ← hTR y (hGs.subset hy).1]
        constructor
        · exact fun hyN => hNR hyN
        · intro hyR
          have hyq : q ⟨y, hyR⟩ ∈ interior arc := hUq.subset (hGs.subset hy).2
          exact (hmem y).mpr ⟨hyR, interior_subset hyq⟩
  have hPL : j3 e N :=
    ⟨he.cover, he.compatible, hN.isClosed, fun x hx => abp x (cW hx)⟩
  refine ⟨hPL, Subset.antisymm cW ?_⟩
  intro x hx
  obtain ⟨ell, v, G, hv, hxG, amE, _, hGN⟩ := abp x hx
  have hn : ell.toAffineMap.linear ≠ 0 := by
    intro hn
    have hv' : ell.toAffineMap.linear v = 1 := hv
    rw [hn, LinearMap.zero_apply] at hv'
    exact zero_ne_one hv'
  exact ((G.aN7 ell hn hGN).apply_mem_iff hxG).mp amE
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qe X] [T2Space X] [LocallyCompactSpace X]
  {e : ι → Qc X V3} {R : Set X}
theorem j3.gc9 (he : j3 e R) (hR : Qg R)
    {f g : X → ℝ}
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hg : ∀ i, k7 (g ∘ (e i).symm) (e i).target)
    (eNo : ∀ x ∈ R, 0 ≤ g x)
    (hzero : ∀ x ∈ R, g x = 0 → f x ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ R, f x ≤ C * g x := by
  classical
  by_cases hne : R.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨s, G, D, P, Z, H, _, hRD, hP, _, _, _, _, _, hH, _, abp⟩ :=
      OpenPartialHomeomorph.q0U e he.compatible
        he.cover he.closed hR (Subset.rfl : R ⊆ R) he.halfspace
    have hRD' : R ⊆ D := hRD.trans interior_subset
    let q : ((s → ℝ × V3) × ℝ) → X := fun z =>
      if hz : z ∈ P.space then (H.symm ⟨z, hz⟩ : X) else x₀
    have hq (z : P.space) : q z = (H.symm z : X) := dif_pos z.property
    have hqc : Qf q P.space := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      exact (continuous_subtype_val.comp H.symm.continuous).congr (fun z => (hq z).symm)
    have hqD : MapsTo q P.space D := by
      intro z hz
      rw [hq ⟨z, hz⟩]
      exact (H.symm ⟨z, hz⟩).property.1
    have hqR : MapsTo q P.space R := by
      intro z hz
      rw [hq ⟨z, hz⟩]
      exact (H.symm ⟨z, hz⟩).property.2
    have hGq : EqOn (G ∘ q) id P.space := by
      intro z hz
      change G (q z) = z
      rw [hq ⟨z, hz⟩, ← hH (H.symm ⟨z, hz⟩), H.apply_symm_apply]
    have akv : e5 e q P.space :=
      fuR e G D abp P hP hqc hqD
        ((P.wY (ContinuousAffineMap.id ℝ _)).afb hP) hGq
    have hfq := akv.aQN P hP hf
    have hgq := akv.aQN P hP hg
    obtain ⟨C, hC, hbound⟩ := hfq.gc9 hgq
      (fun z hz => eNo (q z) (hqR hz))
      (fun z hz => hzero (q z) (hqR hz))
    refine ⟨C, hC, ?_⟩
    intro x hx
    let y : (D ∩ R : Set X) := ⟨x, hRD' hx, hx⟩
    have hqx : q (H y) = x := by rw [hq (H y), H.symm_apply_apply]
    simpa only [Function.comp_apply, hqx] using hbound (H y) (H y).property
  · exact ⟨1, zero_lt_one, fun x hx => (hne ⟨x, hx⟩).elim⟩
end PoincareMT.aY
end
section
open Set Geometry Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aes.rAU
    {X ι : Type*} [Qe X] {N S T : Set X}
    {e : ι → Qc X V3}
    (hN : IsOpen N) (d : ι × N → Qc N V3)
    (bQl : ∀ k, (d k).target ⊆ (e k.1).target)
    (bzI : ∀ k, EqOn ((Subtype.val : N → X) ∘ (d k).symm)
      (e k.1).symm (d k).target)
    (y : N) {b : Bool} (C : aes e S T y b) :
    ∃ B : aes d ((Subtype.val : N → X) ⁻¹' S)
        ((Subtype.val : N → X) ⁻¹' T) y b,
      B.coordinates.source ⊆ C.coordinates.source ∧
      (∀ z, B.coordinates z = C.coordinates z) ∧
      ∀ z ∈ B.coordinates.source, (B.chart.symm z : X) = C.chart.symm z := by
  classical
  let : Nonempty N := ⟨y⟩
  let J := hN.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : N → X)
  let A := J.trans C.chart
  have hAv (x : N) : A x = C.chart x := rfl
  have hyA : y ∈ A.source := ⟨mem_univ y, C.a3y⟩
  have hAi (z : V3) (hz : z ∈ A.target) : (A.symm z : X) = C.chart.symm z :=
    J.right_inv hz.2
  let Q := C.coordinates.restr A.target
  have hQs : Q.source = C.coordinates.source ∩ A.target :=
    C.coordinates.restr_source' A.target A.open_target
  have lV (k : ι × N) : (d k).symm.trans A ∈ jz V3 := by
    have hsub : ((d k).symm.trans A).source ⊆ ((e k.1).symm.trans C.chart).source := by
      intro z hz
      refine ⟨bQl k hz.1, ?_⟩
      have hh : ((d k).symm z : X) ∈ C.chart.source := hz.2.2
      rwa [show ((d k).symm z : X) = (e k.1).symm z from bzI k hz.1] at hh
    apply (amL _).mpr
    apply (((amL _).mp (C.compatible k.1)).mono
      ((d k).symm.trans A).open_source hsub).congr
    intro z hz
    change C.chart ((e k.1).symm z) = C.chart ((d k).symm z : X)
    rw [show ((d k).symm z : X) = (e k.1).symm z from bzI k hz.1]
  let B : aes d ((Subtype.val : N → X) ⁻¹' S)
      ((Subtype.val : N → X) ⁻¹' T) y b :=
    { chart := A
      coordinates := Q
      compatible := lV
      a3y := hyA
      bnt := hQs.symm.subset ⟨C.bnt, A.map_source hyA⟩
      center_zero := C.center_zero
      ayI := fun _ hz => (hQs.subset hz).2
      bwO := C.bwO.mono Q.open_source (fun _ hz => (hQs.subset hz).1)
      bQR := C.bQR.mono Q.open_target (fun _ hz => hz.1)
      bnu := by
        intro z hz
        change (A.symm z : X) ∈ S ↔ _
        rw [hAi z (hQs.subset hz).2]
        exact C.bnu z (hQs.subset hz).1
      bpz := by
        intro z hz
        change (A.symm z : X) ∈ T ↔ _
        rw [hAi z (hQs.subset hz).2]
        exact C.bpz z (hQs.subset hz).1 }
  exact ⟨B, fun _ hz => (hQs.subset hz).1, fun _ => rfl,
    fun z hz => hAi z (hQs.subset hz).2⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
theorem kk2
    {V E X : Type*} [Qa V] [Qd ℝ V]
    [FiniteDimensional ℝ V] [Qa E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qe X]
    (C : Set X) (K : SimplicialComplex ℝ E)
    (F : X → E) (H : C ≃ₜ K.space) (g : E → C)
    (hH : ∀ x : C, (H x : E) = F x)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hsep : ∀ x ∈ C, ∀ y : X, F x = F y → x = y)
    (P T : Fin 2 → SimplicialComplex ℝ V)
    (M : Fin 2 → SimplicialComplex ℝ E)
    (f : Fin 2 → V → X)
    (hinj : ∀ i, InjOn (f i) (P i).space)
    (aKo : ∀ i, (T i).space = (P i).space ∩ (f i) ⁻¹' C)
    (hPL : ∀ i, fF (F ∘ f i) (T i).space)
    (himage : ∀ i, (F ∘ f i) '' (T i).space = (M i).space)
    (hMK : ∀ i, M i ≤ K) :
    ∃ u : ∀ i : Fin 2, (M i).space ≃ₜ (T i).space,
      (∀ i, (u i).f8 ∧ (u i).symm.f8) ∧
      (∀ i (z : (M i).space), f i (u i z) = (g z : X)) ∧
      (∀ i (z : (M i).space), F (f i (u i z)) = z) ∧
      (∀ i (x : (T i).space), ((u i).symm x : E) = F (f i x)) ∧
      ∀ i (z : (M i).space) (x : V),
        x ∈ (P i).space → f i x = (g z : X) → x = (u i z : V) := by
  have hFg (z : E) (hz : z ∈ K.space) : F (g z) = z := by
    rw [← hH (g z)]
    have he : g z = H.symm ⟨z, hz⟩ := Subtype.ext (hg ⟨z, hz⟩)
    rw [he, H.apply_symm_apply]
  have hfi (i : Fin 2) : InjOn (F ∘ f i) (T i).space := by
    intro x hx y hy hxy
    have hx' := (aKo i).subset hx
    have hy' := (aKo i).subset hy
    exact hinj i hx'.1 hy'.1 (hsep (f i x) hx'.2 (f i y) hxy)
  have hex (i : Fin 2) : ∃ q : (T i).space ≃ₜ (M i).space,
      q.f8 ∧ ∀ x : (T i).space, (q x : E) = F (f i x) := by
    obtain ⟨q, hq, hval⟩ := (hPL i).akI (hfi i)
    let q' := q.trans (Homeomorph.setCongr (himage i))
    refine ⟨q', ?_, hval⟩
    obtain ⟨a, ha, axv⟩ := hq
    exact ⟨a, ha, axv⟩
  choose q hq hval using hex
  let u (i : Fin 2) : (M i).space ≃ₜ (T i).space := (q i).symm
  have hvalue (i : Fin 2) (z : (M i).space) : F (f i (u i z)) = z := by
    rw [← hval i, Homeomorph.apply_symm_apply]
  have bon (i : Fin 2) (z : (M i).space) : f i (u i z) = (g z : X) := by
    apply (hsep (g z) (g z).property (f i (u i z)) ?_).symm
    exact (hFg z (SimplicialComplex.zV (hMK i) z.property)).trans
      (hvalue i z).symm
  refine ⟨u, fun i => ⟨(hq i).symm, hq i⟩, bon, hvalue, hval, ?_⟩
  intro i z x hx hfx
  exact hinj i hx ((aKo i).subset (u i z).property).1
    (hfx.trans (bon i z).symm)
end PoincareMT.aY.dO.Annuli
end
section
open Set aDv
namespace PoincareMT.aY.dO.Annuli.ccZ
local notation "P2" => (ℝ × ℝ)
def half (b : Bool) : Set P2 :=
  convexHull ℝ (range (if b then aON else atV))
def whole : Set P2 := convexHull ℝ (range bQ3)
def aAh : Set P2 := segment ℝ (0, 1) (0, 0)
theorem cL0 (b : Bool) : c8 P2 (half b) (frontier (half b)) := by
  cases b
  · exact atV.dgr ciL
  · exact aON.dgr gTW
theorem gR7 : c8 P2 whole (frontier whole) :=
  bQ3.dgr khU
theorem egN : half false ∪ half true = whole := f8N
theorem qUe : half false ∩ half true = aAh := f8L
theorem dIi : c8 ℝ aAh {((0, 1) : P2), (0, 0)} := by
  have hab : ((0, 1) : P2) ≠ (0, 0) := by norm_num
  have h := bNe zero_lt_one
    (ContinuousAffineMap.lineMap ((0, 1) : P2) (0, 0))
    (AffineMap.lineMap_injective ℝ hab).injOn
  simpa only [aAh, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one, ← segment_eq_image_lineMap] using h
theorem egR (b : Bool) : aAh ⊆ frontier (half b) := by
  intro x hx
  cases b
  · change x ∈ frontier (convexHull ℝ (range atV))
    rw [atV.dgk ciL]
    simp only [Polygon.boundary, Polygon.edgeSet, atV,
      affineSegment_eq_segment]
    exact mem_iUnion.mpr ⟨2, hx⟩
  · change x ∈ frontier (convexHull ℝ (range aON))
    rw [aON.dgk gTW]
    simp only [Polygon.boundary, Polygon.edgeSet, aON,
      affineSegment_eq_segment]
    refine mem_iUnion.mpr ⟨2, ?_⟩
    change x ∈ segment ℝ ((0, 0) : P2) (0, 1)
    exact (segment_symm ℝ ((0, 1) : P2) (0, 0)) ▸ hx
theorem qUd :
    ∃ U : Bool → Set P2, ∀ b,
      c8 ℝ (U b) {((0, 1) : P2), (0, 0)} ∧
      U b ∪ aAh = frontier (half b) ∧ U b ∩ aAh = {((0, 1) : P2), (0, 0)} ∧
      ∀ x ∈ half b, x ∈ frontier whole ↔ x ∈ U b := by
  have hab : ((0, 1) : P2) ≠ (0, 0) := by norm_num
  have hex (b : Bool) := (cL0 b).bG2 dIi
    (egR b) hab
  choose U hU hcover hinter using hex
  refine ⟨U, fun b ↦ ⟨hU b, ?_, ?_, ?_⟩⟩
  · simpa only [union_comm] using hcover b
  · simpa only [inter_comm] using hinter b
  · intro x hx
    have cW : x ∈ frontier whole ↔
        x ∈ frontier (half b) ∧ x ∉ openSegment ℝ ((0, 1) : P2) (0, 0) := by
      cases b
      · exact gTX.1 x hx
      · exact gTX.2 x hx
    have ajN : x ∈ aAh ↔ x = (0, 1) ∨ x = (0, 0) ∨
        x ∈ openSegment ℝ ((0, 1) : P2) (0, 0) := by
      rw [aAh, ← insert_endpoints_openSegment]
      simp only [mem_insert_iff]
    have hopen : x ∈ openSegment ℝ ((0, 1) : P2) (0, 0) →
        x ≠ (0, 1) ∧ x ≠ (0, 0) := by
      intro h
      have hh := (mQR x).mp h
      constructor <;> intro heq <;> rw [heq] at hh <;> norm_num at hh
    rw [cW, ← hcover b]
    have hi := Set.ext_iff.mp (hinter b) x
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff] at hi
    simp only [mem_union]
    constructor
    · rintro ⟨hS | hU', hn⟩
      · rcases ajN.mp hS with ha | hb | ho
        · exact (hi.mpr (Or.inl ha)).2
        · exact (hi.mpr (Or.inr hb)).2
        · exact (hn ho).elim
      · exact hU'
    · intro hu
      refine ⟨Or.inr hu, ?_⟩
      intro ho
      have he := hi.mp ⟨ajN.mpr (Or.inr (Or.inr ho)), hu⟩
      exact he.elim (hopen ho).1 (hopen ho).2
end PoincareMT.aY.dO.Annuli.ccZ
end
section
open Set Geometry
namespace PoincareMT.aY
theorem gel
    {Z : Type*} [Qa Z] [Qd ℝ Z] [FiniteDimensional ℝ Z]
    (A : SimplicialComplex ℝ Z) (hA : A.faces.Finite) {a b : ℝ} (hab : a < b) :
    ∃ J : SimplicialComplex ℝ (ℝ × Z), J.faces.Finite ∧ J.space = Icc a b ×ˢ A.space := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨I, hI, hIs, _⟩, _⟩, _⟩ := aa2 hab
  obtain ⟨J, hJ, hJs, _⟩ := I.bwJ A hI hA
  exact ⟨J, hJ, hJs.trans (congrArg (fun s => s ×ˢ A.space) hIs)⟩
private theorem rAJ
    {E Z V X ι : Type*}
    [Qa E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qa Z] [Qd ℝ Z] [FiniteDimensional ℝ Z]
    [Qa V] [Qd ℝ V] [Qe X]
    {e : ι → Qc X V} {K : Set E} {c : E × ℝ → X} {a : ℝ}
    (hc : e5 e c (K ×ˢ Icc (0 : ℝ) a))
    (A : SimplicialComplex ℝ Z) (rim : Z → E)
    (lW : fF rim A.space) (bw5 : MapsTo rim A.space K)
    (J : SimplicialComplex ℝ (ℝ × Z)) (hJ : J.faces.Finite)
    (hJA : MapsTo Prod.snd J.space A.space) (h : (ℝ × Z) →ᴬ[ℝ] ℝ)
    (hh : MapsTo h J.space (Icc (0 : ℝ) a)) :
    e5 e (fun z => c (rim z.2, h z)) J.space := by
  let snd := (ContinuousLinearMap.snd ℝ ℝ Z).toContinuousAffineMap
  have hr : fF (fun z : ℝ × Z => rim z.2) J.space :=
    lW.comp ((J.wY snd).afb hJ) hJA
  exact hc.afH J hJ
    (hr.prod_mk ((J.wY h).afb hJ))
    (fun z hz => ⟨bw5 (hJA hz), hh hz⟩)
theorem acuG
    {E Z V X ι : Type*}
    [Qa E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qa Z] [Qd ℝ Z] [FiniteDimensional ℝ Z]
    [Qa V] [Qd ℝ V] [FiniteDimensional ℝ V]
    [Qe X] {e : ι → Qc X V}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    (c : E × ℝ → X) (rim : Bool → Z → E)
    {K : Set E} (A : SimplicialComplex ℝ Z) (hA : A.faces.Finite)
    {a : ℝ} (ha : 0 < a)
    (hc : e5 e c (K ×ˢ Icc (0 : ℝ) a))
    (lW : ∀ b, fF (rim b) A.space)
    (bw5 : ∀ b, MapsTo (rim b) A.space K)
    (G : X → X) (f : ℝ × Z → X)
    (hmid : e5 e (G ∘ f) (Icc (-1 : ℝ) 1 ×ˢ A.space))
    (hbase : ∀ b z, z ∈ A.space → c (rim b z, 0) = f (if b then 1 else -1, z))
    (oW : ∀ b z, z ∈ A.space → G (c (rim b z, 0)) = c (rim b z, a)) :
    e5 e (cqb c rim G f a)
      (Icc (-2 : ℝ) 2 ×ˢ A.space) := by
  obtain ⟨L, hL, hLs⟩ := gel A hA (show (-2 : ℝ) < -1 by norm_num)
  obtain ⟨M, hM, hMs⟩ := gel A hA (show (-1 : ℝ) < 1 by norm_num)
  obtain ⟨U, hU, hUs⟩ := gel A hA (show (1 : ℝ) < 2 by norm_num)
  let fst := (ContinuousLinearMap.fst ℝ ℝ Z).toContinuousAffineMap
  let lower : (ℝ × Z) →ᴬ[ℝ] ℝ := a • (fst + ContinuousAffineMap.const ℝ (ℝ × Z) 2)
  let upper : (ℝ × Z) →ᴬ[ℝ] ℝ := a • (ContinuousAffineMap.const ℝ (ℝ × Z) 2 - fst)
  have m8H := rAJ hc A (rim false) (lW false) (bw5 false)
    L hL (fun _ hz => (hLs.subset hz).2) lower (by
      intro z hz
      change 0 ≤ a * (z.1 + 2) ∧ a * (z.1 + 2) ≤ a
      have ht := (hLs.subset hz).1
      constructor <;> nlinarith [ht.1, ht.2])
  have cEn := rAJ hc A (rim true) (lW true) (bw5 true)
    U hU (fun _ hz => (hUs.subset hz).2) upper (by
      intro z hz
      change 0 ≤ a * (2 - z.1) ∧ a * (2 - z.1) ≤ a
      have ht := (hUs.subset hz).1
      constructor <;> nlinarith [ht.1, ht.2])
  have ccQ : e5 e (cqb c rim G f a) L.space := by
    apply m8H.congr
    intro z hz
    exact (if_pos (hLs.subset hz).1.2).symm
  have cEZ : e5 e (cqb c rim G f a) M.space := by
    apply (hMs.symm ▸ hmid).congr
    intro z hz
    exact (acuO c rim G f a hbase oW (hMs.subset hz)).symm
  have c4z : e5 e (cqb c rim G f a) U.space := by
    apply cEn.congr
    intro z hz
    have ht := (hUs.subset hz).1
    simp only [cqb, if_neg (show ¬z.1 ≤ -1 by linarith [ht.1]),
      if_pos ht.1]
    rfl
  obtain ⟨LM, hLM, rAK⟩ := L.a8k M hL hM
  have acuP : e5 e (cqb c rim G f a) LM.space :=
    rAK.symm ▸ e5.cL6 lV L M hL hM ccQ cEZ
  have hall := e5.cL6 lV LM U hLM hU acuP c4z
  have hcover : LM.space ∪ U.space = Icc (-2 : ℝ) 2 ×ˢ A.space := by
    rw [rAK, hLs, hMs, hUs]
    ext z
    constructor
    · rintro ((hz | hz) | hz)
      · exact ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, hz.2⟩
      · exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
      · exact ⟨⟨by linarith [hz.1.1], hz.1.2⟩, hz.2⟩
    · intro hz
      by_cases hl : z.1 ≤ -1
      · exact Or.inl (Or.inl ⟨⟨hz.1.1, hl⟩, hz.2⟩)
      · by_cases hu : 1 ≤ z.1
        · exact Or.inr ⟨⟨hu, hz.1.2⟩, hz.2⟩
        · exact Or.inl (Or.inr ⟨⟨(lt_of_not_ge hl).le, (lt_of_not_ge hu).le⟩, hz.2⟩)
  exact hcover ▸ hall
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem nfu
    {E Z V X ι : Type*}
    [Qa E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qa Z] [Qd ℝ Z] [FiniteDimensional ℝ Z]
    [Qa V] [Qd ℝ V] [FiniteDimensional ℝ V]
    [Qe X] {e : ι → Qc X V}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    {K : Set E} {B : Set X} (HB : K ≃ₜ B) {a : ℝ} (ha : 0 ≤ a)
    (c : E × ℝ → X) (hc : e5 e c (K ×ˢ Icc (0 : ℝ) a))
    (hi : InjOn c (K ×ˢ Icc (0 : ℝ) a))
    (hbase : ∀ x : K, c (x, 0) = HB x)
    (A : SimplicialComplex ℝ Z) (hA : A.faces.Finite)
    (f : Z → X) (hf : e5 e f A.space) (hfB : MapsTo f A.space B) :
    ∃ rim : Z → E, fF rim A.space ∧
      MapsTo rim A.space K ∧ ∀ z ∈ A.space, c (rim z, 0) = f z := by
  classical
  let rim (z : Z) : E := if hz : z ∈ A.space then HB.symm ⟨f z, hfB hz⟩ else 0
  have lW (z : Z) (hz : z ∈ A.space) : rim z = (HB.symm ⟨f z, hfB hz⟩ : E) := by
    simp only [rim, dif_pos hz]
  have bw5 : MapsTo rim A.space K := by
    intro z hz
    rw [lW z hz]
    exact (HB.symm ⟨f z, hfB hz⟩).property
  have kqm : Qf rim A.space := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun z : A.space => rim z)
    have heq : (fun z : A.space => rim z) =
        (fun z : A.space => (HB.symm ⟨f z, hfB z.property⟩ : E)) := by
      funext z
      exact lW z z.property
    rw [heq]
    exact continuous_subtype_val.comp (HB.symm.continuous.comp
      (hf.continuousOn.domRestrict.subtype_mk _))
  have hb (z : Z) (hz : z ∈ A.space) : c (rim z, 0) = f z := by
    rw [lW z hz, hbase]
    exact congrArg Subtype.val (HB.apply_symm_apply ⟨f z, hfB hz⟩)
  have hcomp : e5 e (fun z => c (rim z, 0)) A.space :=
    hf.congr (fun z hz => (hb z hz).symm)
  have hpair : fF (fun z => (rim z, (0 : ℝ))) A.space :=
    hc.a4T lV hi A hA
      (kqm.prodMk continuous_const.continuousOn) (fun _ hz => ⟨bw5 hz, le_rfl, ha⟩) hcomp
  exact ⟨rim, hpair.postcomp (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap, bw5, hb⟩
end PoincareMT.aY
end
section
open Set Geometry Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem rvb
    {X ι : Type*} [Qe X]
    {e : ι → Qc X V3} {R D : Set X}
    (he : j3 e R) (hD : IsClosed D) (cW : frontier R ⊆ D)
    (G : C(R, R)) (hfix : ∀ x : R, (x : X) ∉ D → G x = x) :
    aIT e e G ((Subtype.val : R → X) ⁻¹' Dᶜ) := by
  refine ⟨he, he, hD.isOpen_compl.preimage continuous_subtype_val, ?_⟩
  intro x hx
  have aJB : (x : X) ∈ interior R :=
    (mem_interior_iff_notMem_frontier x.property).mpr (fun h => hx (cW h))
  obtain ⟨i, hxi⟩ := he.cover x
  let O : Set V3 := (e i).target ∩ (e i).symm ⁻¹' (interior R ∩ Dᶜ)
  have hO : IsOpen O := (e i).symm.continuousOn.isOpen_inter_preimage
    (e i).open_target (isOpen_interior.inter hD.isOpen_compl)
  have hxe : e i x ∈ O := ⟨(e i).map_source hxi, by
    change (e i).symm (e i x) ∈ interior R ∩ Dᶜ
    rw [(e i).left_inv hxi]
    exact ⟨aJB, hx⟩⟩
  obtain ⟨K, hK, hxK, hKO⟩ := SimplicialComplex.a3s
    (isCompact_singleton : Qg {e i x}) hO (singleton_subset_iff.mpr hxe)
  let W : Set R := (Subtype.val : R → X) ⁻¹'
    ((e i).source ∩ (e i) ⁻¹' interior K.space)
  have hW : IsOpen W := ((e i).isOpen_inter_preimage isOpen_interior).preimage continuous_subtype_val
  have hWU : W ⊆ (Subtype.val : R → X) ⁻¹' Dᶜ := by
    intro y hy
    have hn := (hKO (interior_subset hy.2)).2.2
    rwa [(e i).left_inv hy.1] at hn
  refine ⟨i, i, K, W, id, hK, hW, ⟨hxi, hxK (mem_singleton _)⟩,
    hWU, fun y hy => hy.1, ?_, fun z hz => (hKO hz).1, ?_,
    (K.wY (ContinuousAffineMap.id ℝ V3)).afb hK, ?_⟩
  · rintro z ⟨y, hy, rfl⟩
    exact interior_subset hy.2
  · intro z hz
    exact ⟨⟨(e i).symm z, interior_subset (hKO hz).2.1⟩, (hKO hz).2.2, rfl⟩
  · intro y hy hz
    have hn := (hKO hz).2.2
    rw [(e i).left_inv hy] at hn
    rw [hfix y hn]
    exact ⟨hy, rfl⟩
theorem acuR
    {E X ι : Type*}
    [Qa E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qe X] [T2Space X]
    (e : ι → Qc X V3) {R : Set X} (he : j3 e R)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {eps delta : ℝ} (oQ : 0 < eps) (hed : eps < delta)
    (c : E × ℝ → X)
    (apZ : e5 e c (K.space ×ˢ Icc (0 : ℝ) delta))
    (hemb : IsEmbedding (fun z : (K.space ×ˢ Icc (0 : ℝ) delta) => c z))
    (hmap : MapsTo c (K.space ×ˢ Icc (0 : ℝ) delta) R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' (c '' (K.space ×ˢ Ico (0 : ℝ) delta))))
    (cW : frontier R ⊆ c '' (K.space ×ˢ Icc (0 : ℝ) eps))
    (G : C(R, R))
    (cQ : ∀ z : (K.space ×ˢ Icc (0 : ℝ) eps),
      (G ⟨c z, hmap ⟨z.property.1, z.property.2.1, z.property.2.2.trans hed.le⟩⟩ : X) =
        c (z.val.1, eps / 2 + z.val.2 / 2))
    (hout : ∀ x : R, (x : X) ∉ c '' (K.space ×ˢ Icc (0 : ℝ) eps) → G x = x) :
    aa8 e e G := by
  classical
  let P := K.space ×ˢ Icc (0 : ℝ) eps
  let B := K.space ×ˢ Icc (0 : ℝ) delta
  let D := c '' P
  have hPB : P ⊆ B := fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans hed.le⟩
  have hD : IsClosed D := (((K.adC hK).prod isCompact_Icc).image_of_continuousOn
    (apZ.continuousOn.mono hPB)).isClosed
  obtain ⟨J, hJ, hJs⟩ := K.bJ0 hK (oQ.trans hed)
  let f : E × ℝ → E × ℝ := fun z => (z.1, max z.2 (eps / 2 + z.2 / 2))
  let first := (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap
  let last := (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap
  let shifted : E × ℝ →ᴬ[ℝ] ℝ := (1 / 2 : ℝ) • last + ContinuousAffineMap.const ℝ (E × ℝ) (eps / 2)
  have hf : fF f J.space := by
    have ha := (J.wY first).afb hJ
    have hb := (J.wY last).afb hJ
    have hs := (J.wY shifted).afb hJ
    apply (ha.prod_mk (hb.max hs)).congr
    intro z _
    change (z.1, max z.2 (1 / 2 * z.2 + eps / 2)) = _
    simp only [f, div_eq_mul_inv]
    congr 2
    ring
  have aEP : MapsTo f B B := by
    intro z hz
    refine ⟨hz.1, le_max_of_le_left hz.2.1, max_le hz.2.2 ?_⟩
    linarith [hz.2.2]
  have hfv (z : B) : c (f z) = (G ⟨c z, hmap z.property⟩ : X) := by
    by_cases hz : z.val.2 ≤ eps
    · have hp : (z : E × ℝ) ∈ P := ⟨z.property.1, z.property.2.1, hz⟩
      rw [cQ ⟨z, hp⟩]
      change c (z.val.1, max z.val.2 (eps / 2 + z.val.2 / 2)) = _
      rw [max_eq_right (by linarith)]
    · have hnot : c z ∉ D := by
        rintro ⟨w, hw, heq⟩
        have aap := hemb.injective (a₁ := ⟨w, hPB hw⟩) (a₂ := z) heq
        have ju := congrArg (fun t : B => t.val.2) aap
        exact hz (ju ▸ hw.2.2)
      rw [hout _ hnot]
      change c (z.val.1, max z.val.2 (eps / 2 + z.val.2 / 2)) = c z
      rw [max_eq_left (by linarith [lt_of_not_ge hz])]
  have hcomp := apZ.afH J hJ hf (fun z hz => aEP (hJs.subset hz))
  have hU := rvb he hD cW G hout
  apply ejj (E := E × ℝ) e e G hU
  intro x hx
  have hxD : (x : X) ∈ D := not_not.mp hx
  let q (z : E × ℝ) : R := if hz : z ∈ B then ⟨c z, hmap hz⟩ else x
  have abR (z : E × ℝ) (hz : z ∈ B) : (q z : X) = c z := by
    simp only [q, dif_pos hz]
  have akv : e5 e (fun z => (q z : X)) J.space :=
    (hJs.symm ▸ apZ).congr (fun z hz => (abR z (hJs.subset hz)).symm)
  have hq : Qf q J.space := IsEmbedding.subtypeVal.continuousOn_iff.mpr akv.continuousOn
  have hi : IsEmbedding (fun z : J.space => q z) := by
    have hi0 := hemb.comp (Homeomorph.setCongr hJs).isEmbedding
    have hEq : (fun z : J.space => q z) =
        (fun z : J.space => (⟨c z, hmap (hJs.subset z.property)⟩ : R)) := by
      funext z
      exact Subtype.ext (abR z (hJs.subset z.property))
    rw [hEq]
    exact hi0.codRestrict R (fun z => hmap (hJs.subset z.property))
  let W : Set R := (Subtype.val : R → X) ⁻¹' (c '' (K.space ×ˢ Ico (0 : ℝ) delta))
  have b7D : W ⊆ range (fun z : J.space => q z) := by
    rintro y ⟨z, hz, hzy⟩
    have hzB : z ∈ B := ⟨hz.1, hz.2.1, hz.2.2.le⟩
    exact ⟨⟨z, hJs.symm.subset hzB⟩, Subtype.ext ((abR z hzB).trans hzy)⟩
  have hxW : x ∈ W := by
    obtain ⟨z, hz, hzx⟩ := hxD
    exact ⟨z, ⟨hz.1, hz.2.1, hz.2.2.trans_lt hed⟩, hzx⟩
  obtain ⟨z, hzx⟩ := b7D hxW
  have hnhds : range (fun z : J.space => q z) ∈ 𝓝 x :=
    Filter.mem_of_superset (hopen.mem_nhds hxW) b7D
  have hgq : e5 e (fun z => (G (q z) : X)) J.space :=
    hcomp.congr (by
      intro z hz
      have hzB := hJs.subset hz
      change c (f z) = _
      rw [hfv ⟨z, hzB⟩]
      exact congrArg (fun y : R => (G y : X)) (Subtype.ext (abR z hzB).symm))
  exact ⟨J, q, z, hJ, hq, hi, hzx, hnhds, akv, hgq⟩
end PoincareMT.aY
end
section
open Set Geometry Topology
namespace PoincareMT.aY
noncomputable def ej6 {X : Type*} {R : Set X} (G : R → R) (x : X) : X := by
  classical
  exact if hx : x ∈ R then G ⟨x, hx⟩ else x
theorem nfv {X : Type*} {R : Set X} (G : R → R) (x : R) :
    ej6 G x = (G x : X) := by
  classical
  simp only [ej6, dif_pos x.property]
theorem rAB {X : Type*} {R : Set X} {G : R → R}
    (hG : Function.Injective G) : Function.Injective (ej6 G) := by
  classical
  intro x y h
  by_cases hx : x ∈ R <;> by_cases hy : y ∈ R
  · simp only [ej6, dif_pos hx, dif_pos hy] at h
    exact congrArg Subtype.val (hG (Subtype.ext h))
  · simp only [ej6, dif_pos hx, dif_neg hy] at h
    exact (hy (h ▸ (G ⟨x, hx⟩).property)).elim
  · simp only [ej6, dif_neg hx, dif_pos hy] at h
    exact (hx (h.symm ▸ (G ⟨y, hy⟩).property)).elim
  · simpa only [ej6, dif_neg hx, dif_neg hy] using h
theorem aa8.rAA
    {E X ι : Type*} [Qa E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qe X]
    {e : ι → Qc X (Fin 3 → ℝ)} {R : Set X}
    {G : C(R, R)} (hG : aa8 e e G)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (x₀ : R) (f : E → X) (hf : e5 e f K.space)
    (hfR : MapsTo f K.space R) :
    e5 e (ej6 G ∘ f) K.space := by
  classical
  let q (z : E) : R := if hz : z ∈ K.space then ⟨f z, hfR hz⟩ else x₀
  have abR (z : E) (hz : z ∈ K.space) : (q z : X) = f z := by
    simp only [q, dif_pos hz]
  have akv : e5 e (fun z => (q z : X)) K.space :=
    hf.congr (fun z hz => (abR z hz).symm)
  have hq : Qf q K.space :=
    IsEmbedding.subtypeVal.continuousOn_iff.mpr akv.continuousOn
  apply (hG.duM K hK q hq akv (mapsTo_univ _ _)).congr
  intro z hz
  rw [Function.comp_apply, ← abR z hz, nfv]
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem acsA
    {E X ι : Type*} [Qa E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qe X] [T2Space X]
    {e : ι → Qc X (Fin 3 → ℝ)}
    (K G : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hG : G.faces.Finite)
    {g : E → X} (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (S : Set X) (rim : Set E) (lW : Qg rim) (bw5 : rim ⊆ K.space)
    (hGs : G.space = {x | x ∈ K.space ∧ g x ∈ S})
    (fq : ∀ x ∈ G.space ∩ rim,
      Nonempty (aes e S (g '' K.space) (g x) true))
    {z : E → ℝ} (hz : fF z K.space)
    (iJR : ∀ x ∈ K.space, 0 ≤ z x)
    (cUF : ∀ x ∈ K.space, z x = 0 ↔ x ∈ rim)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (c : ℝ) (R M P : SimplicialComplex ℝ E),
      0 < c ∧ c < δ ∧ R.faces.Finite ∧ R.aqi K ∧
      R.space = K.space ∧ M ≤ R ∧ M.faces.Finite ∧
      M.space = K.space ∩ {x | z x ≤ c} ∧ rim ⊆ M.space ∧
      (∀ s ∈ R.faces, (∀ v ∈ s, v ∈ M.vertices) → s ∈ M.faces) ∧
      P.faces.Finite ∧ (∀ s ∈ P.faces, s.card ≤ 2) ∧ P.n9 z ∧
      (∀ v ∈ P.vertices, z v ≠ c) ∧
      (G.space ∩ {x | z x = c}).Finite ∧
      (G.space ∩ {x | z x = c} = P.space ∩ {x | z x = c}) ∧
      ∀ x ∈ G.space ∩ {x | z x = c}, ∃ s ∈ P.faces, s.card = 2 ∧
        x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
  classical
  obtain ⟨ε, M₀, H, hε, hεδ, hM₀, _, hM₀s, hHs, _, _, hzH, lines, hdim, hcover⟩ :=
    acsC K G hK hG hg hgi S rim lW bw5
      hGs fq hz iJR cUF hδ
  obtain ⟨c, P, hc, hP, hPs, hPc, hPz, hreg, hfinite, aAW⟩ :=
    acsl hzH lines hdim hcover hε
  have oW : G.space ∩ {x | z x = c} = H.space ∩ {x | z x = c} := by
    ext x
    constructor
    · rintro ⟨hxG, hxc⟩
      refine ⟨hHs.symm.subset ⟨hxG, hM₀s.symm.subset ⟨(hGs.subset hxG).1, ?_⟩⟩, hxc⟩
      change z x ≤ ε
      rw [hxc]
      exact hc.2.le
    · rintro ⟨hxH, hxc⟩
      exact ⟨(hHs.subset hxH).1, hxc⟩
  let shift : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ c
  have fMO : fF (fun x => z x - c) K.space := hz.postcomp shift
  obtain ⟨R, Plus, Minus, hR, hRK, hRs, ao6⟩ :=
    K.aax4 hK (fun _ : Unit => K.space)
      (fun _ x => z x - c) (fun _ => fMO) (fun _ => subset_refl _)
  obtain ⟨_, hMR, _, hM, _, hMs, _, _, _, kL⟩ := ao6 ()
  have dgl : (Minus ()).space = K.space ∩ {x | z x ≤ c} := by
    simpa only [sub_nonpos] using hMs
  refine ⟨c, R, Minus (), P, hc.1, hc.2.trans hεδ, hR, hRK, hRs, hMR, hM,
    dgl, ?_, kL, hP, hPc, hPz, hreg, oW.symm ▸ hfinite,
    oW.trans (by rw [hPs]), ?_⟩
  · intro x hx
    apply dgl.symm.subset
    refine ⟨bw5 hx, ?_⟩
    change z x ≤ c
    rw [(cUF x (bw5 hx)).mpr hx]
    exact hc.1.le
  · intro x hx
    exact aAW x (oW.subset hx)
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry
local notation "V3" => (Fin 3 → ℝ)
local notation "V2" => (ℝ × ℝ)
theorem e5.acrZ
    {X ι : Type*} [Qe X] [T2Space X]
    {e : ι → Qc X V3}
    (K : SimplicialComplex ℝ V2) (hK : K.faces.Finite)
    {f : V2 → X} (hf : e5 e f K.space) (hinj : InjOn f K.space)
    (Q : Qc X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (J P A : SimplicialComplex ℝ V3) (hJ : J.faces.Finite)
    (hJQ : J.space ⊆ Q.target) (hP : P.faces.Finite)
    (hPs : P.space = Q '' (f '' K.space ∩ Q.source) ∩ J.space)
    (hinterior : ∀ x ∈ K.space, f x ∈ Q.source →
      Q (f x) ∈ interior J.space → x ∈ interior K.space)
    {Z : Set V3} {ε : ℝ} (H : aCl J.space Z ε)
    (hAs : A.space = H.map 1 '' P.space)
    {w : V3} (hw : w ∈ A.space) (hwJ : w ∈ interior J.space) :
    ∃ d q : Set V3, c8 (Fin 2 → ℝ) d q ∧ d ⊆ A.space ∧
      w ∈ d \ q ∧ IsOpen ((Subtype.val : A.space → V3) ⁻¹' (d \ q)) := by
  have wL (y : V3) (hy : y ∈ A.space) : (H.map 1).symm y ∈ P.space := by
    obtain ⟨x, hx, rfl⟩ := hAs.subset hy
    simpa only [Homeomorph.symm_apply_apply] using hx
  have iMY : (H.map 1).symm w ∈ interior J.space := by
    by_contra hn
    have hfix := H.outside 1 ((H.map 1).symm w) hn
    rw [(H.map 1).apply_symm_apply] at hfix
    exact hn (hfix ▸ hwJ)
  obtain ⟨d, q, hd, hdP, hwd, hopen⟩ :=
    hf.rAb K hK hinj Q hQ J P hJ hJQ hP hPs
      hinterior (wL w hw) iMY
  have hd' : c8 (Fin 2 → ℝ) d q :=
    hd.blH (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  obtain ⟨F, hF, aos⟩ := H.bno 1
  obtain ⟨f, hf, aeh⟩ := hF
  have apQ : fF (H.map 1) J.space := hf.congr
    (fun x hx => (aeh ⟨x, hx⟩).symm.trans (aos ⟨x, hx⟩))
  have hdJ : d ⊆ J.space := hdP.trans (hPs.subset.trans inter_subset_right)
  have himage := hd'.aqT apQ hdJ (H.map 1).injective.injOn
  have hmem (T : Set V3) (y : V3) : y ∈ H.map 1 '' T ↔ (H.map 1).symm y ∈ T := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [Homeomorph.symm_apply_apply] using hx
    · intro hy
      exact ⟨(H.map 1).symm y, hy, (H.map 1).apply_symm_apply y⟩
  refine ⟨H.map 1 '' d, H.map 1 '' q, himage,
    (image_mono hdP).trans hAs.symm.subset,
    ⟨(hmem d w).mpr hwd.1, fun h => hwd.2 ((hmem q w).mp h)⟩, ?_⟩
  let back : A.space → P.space := fun y => ⟨(H.map 1).symm y, wL y y.property⟩
  have e0s : Continuous back :=
    ((H.map 1).symm.continuous.comp continuous_subtype_val).subtype_mk _
  have heq : (Subtype.val : A.space → V3) ⁻¹' (H.map 1 '' d \ H.map 1 '' q) =
      back ⁻¹' ((Subtype.val : P.space → V3) ⁻¹' (d \ q)) := by
    ext y
    change ((y : V3) ∈ H.map 1 '' d ∧ (y : V3) ∉ H.map 1 '' q) ↔
      ((H.map 1).symm y ∈ d ∧ (H.map 1).symm y ∉ q)
    rw [hmem, hmem]
  rw [heq]
  exact hopen.preimage e0s
end Geometry
end
section
open Set Geometry Topology
namespace PoincareMT.aY
open Classical in
theorem acqV
    {E F X ι : Type*} [Qa E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qd ℝ F]
    [FiniteDimensional ℝ F] [Qe X] [T2Space X]
    {e : ι → Qc X (Fin 3 → ℝ)}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz (Fin 3 → ℝ))
    (K : SimplicialComplex ℝ E) (L : SimplicialComplex ℝ F)
    (hK : K.faces.Finite) (hL : L.faces.Finite)
    {f : E → X} {g : F → X}
    (hf : e5 e f K.space) (hg : e5 e g L.space)
    (hfi : InjOn f K.space) (hgi : InjOn g L.space) (Q : Set F)
    (fq : ∀ y ∈ L.space ∩ Q, g y ∈ f '' K.space →
      Nonempty (aes e (f '' K.space) (g '' L.space) (g y) true))
    (hinterior : ∀ y ∈ L.space \ Q, g y ∈ f '' K.space →
      Nonempty (aes e (f '' K.space) (g '' L.space) (g y) false)) :
    ∃ (A : SimplicialComplex ℝ E) (B : SimplicialComplex ℝ F) (H : A.space ≃ₜ B.space)
      (pieces : B.lJ.pZ.ConnectedComponent → Set F),
      A.faces.Finite ∧ B.faces.Finite ∧
      A.space = {x | x ∈ K.space ∧ f x ∈ g '' L.space} ∧
      B.space = {y | y ∈ L.space ∧ g y ∈ f '' K.space} ∧
      H.f8 ∧ H.symm.f8 ∧ (∀ x : A.space, f x = g (H x)) ∧
      (∀ b ∈ B.faces, b.card ≤ 2) ∧
      (∀ v : B.vertices, (B.lJ.pZ.neighborSet v).ncard =
        if (v : F) ∈ Q then 1 else 2) ∧
      Finite B.lJ.pZ.ConnectedComponent ∧
      (∀ C, pieces C = C.toSimpleGraph.akK (fun v => (v.val : F))) ∧
      B.space = ⋃ C, pieces C ∧
      Pairwise (fun C D => Disjoint (pieces C) (pieces D)) ∧
      (∀ C, Qg (pieces C) ∧ IsConnected (pieces C) ∧
        IsClopen ((Subtype.val : B.space → F) ⁻¹' pieces C)) ∧
      (∀ C, c8 ℝ (pieces C) (pieces C ∩ Q) ∨
        ∃ (n : ℕ) (P : Polygon F (n + 3)), Function.Injective P ∧
          P.vH ∧ P.boundary ℝ = pieces C ∧ Disjoint (pieces C) Q) ∧
      (∃ c : ConnectedComponents B.space ≃ B.lJ.pZ.ConnectedComponent,
        ∀ (x : B.space) C, c (ConnectedComponents.mk x) = C ↔ (x : F) ∈ pieces C) ∧
      (ConnectedComponents.mk '' ((Subtype.val : B.space → F) ⁻¹' Q)).ncard =
        {C | (pieces C ∩ Q).Nonempty}.ncard ∧
      (ConnectedComponents.mk '' ((Subtype.val : B.space → F) ⁻¹' Q))ᶜ.ncard =
        {C | Disjoint (pieces C) Q}.ncard := by
  obtain ⟨A, B, H, hA, hB, hAs, hBs, hH, aNc, anh, _, _⟩ :=
    hf.rzY he K L hK hL hg hfi hgi
  obtain ⟨hcard, hdegree, lW⟩ := acqW L B hL hB hg hgi
    (f '' K.space) Q hBs
    (fun y hy => fq y ⟨(hBs.subset hy.1).1, hy.2⟩ (hBs.subset hy.1).2)
    (fun y hy => hinterior y ⟨(hBs.subset hy.1).1, hy.2⟩ (hBs.subset hy.1).2)
  obtain ⟨pieces, hfinite, aiE, hcover, hdisjoint, cuB, ayf,
      aqt, gaB, iVh⟩ :=
    dO.acqX B Q hB hcard hdegree lW
  exact ⟨A, B, H, pieces, hA, hB, hAs, hBs, hH, aNc, anh, hcard, hdegree,
    hfinite, aiE, hcover, hdisjoint, cuB, ayf, aqt,
    gaB, iVh⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry
theorem fF.acrn
    {E F : Type*} [Qa E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qd ℝ F]
    [FiniteDimensional ℝ F]
    {K : Set E} {f : E → F} (hf : fF f K)
    (hfi : InjOn f K) {x : E} (hx : x ∈ interior K)
    (P : SimplicialComplex ℝ F) (hPs : P.space = f '' K) :
    ∃ d rim : Set F, c8 E d rim ∧ d ⊆ P.space ∧
      f x ∈ d \ rim ∧ IsOpen ((Subtype.val : P.space → F) ⁻¹' (d \ rim)) := by
  obtain ⟨B, hB, f6Y, hxB, hBK⟩ := isOpen_interior.bYC hx
  have hsub : B.space ⊆ K := hBK.trans interior_subset
  have hpair : c8 E B.space (frontier B.space) :=
    dtb (B.adC hB)
      f6Y ⟨x, hxB⟩ B hB rfl
  have cW : frontier B.space ⊆ K := hpair.1.trans hsub
  have hball := hpair.aqT hf hsub hfi
  obtain ⟨H, hH, anh⟩ := hf.akI hfi
  let H' : K ≃ₜ P.space := H.trans (Homeomorph.setCongr hPs.symm)
  have hH' (y : K) : (H' y : F) = f y := anh y
  have hin (y : E) (hy : y ∈ K) :
      f y ∈ f '' B.space \ f '' frontier B.space ↔ y ∈ interior B.space := by
    constructor
    · rintro ⟨⟨z, hz, heq⟩, hn⟩
      have hzy : z = y := hfi (hsub hz) hy heq
      have hyB : y ∈ B.space := hzy ▸ hz
      have auv : y ∉ frontier B.space := fun hh => hn ⟨y, hh, rfl⟩
      exact (self_sdiff_frontier B.space).subset ⟨hyB, auv⟩
    · intro hyB
      refine ⟨⟨y, interior_subset hyB, rfl⟩, ?_⟩
      rintro ⟨z, hz, heq⟩
      have hzy : z = y := hfi (cW hz) hy heq
      exact ((self_sdiff_frontier B.space).symm.subset hyB).2 (hzy ▸ hz)
  refine ⟨f '' B.space, f '' frontier B.space, hball,
    (image_mono hsub).trans hPs.symm.subset, (hin x (interior_subset hx)).mpr hxB, ?_⟩
  have heq : (Subtype.val : P.space → F) ⁻¹' (f '' B.space \ f '' frontier B.space) =
      H' '' ((Subtype.val : K → E) ⁻¹' interior B.space) := by
    ext y
    constructor
    · intro hy
      change (y : F) ∈ f '' B.space \ f '' frontier B.space at hy
      refine ⟨H'.symm y, ?_, H'.apply_symm_apply y⟩
      apply (hin (H'.symm y) (H'.symm y).property).mp
      have hv : f (H'.symm y) = (y : F) :=
        (hH' (H'.symm y)).symm.trans (congrArg Subtype.val (H'.apply_symm_apply y))
      simpa only [hv] using hy
    · rintro ⟨z, hz, rfl⟩
      change (H' z : F) ∈ f '' B.space \ f '' frontier B.space
      rw [hH']
      exact (hin z z.property).mpr hz
  rw [heq]
  exact H'.isOpenMap _ (isOpen_interior.preimage continuous_subtype_val)
end Geometry
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.cFi
theorem aco7
    {E V X ι σ : Type*} [Qa E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qa V] [Qd ℝ V]
    [FiniteDimensional ℝ V] [Qe X] [Finite σ]
    {e : ι → Qc X V}
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    (K : σ → SimplicialComplex ℝ E) (hK : ∀ i, (K i).faces.Finite)
    (f : σ → E → X) (base : X)
    (hf : ∀ i, e5 e (f i) (K i).space)
    (hagree : ∀ i j x, x ∈ (K i).space → x ∈ (K j).space → f i x = f j x) :
    ∃ g : E → X,
      e5 e g (⋃ i, (K i).space) ∧
      (∀ i, EqOn g (f i) (K i).space) ∧
      g '' (⋃ i, (K i).space) = ⋃ i, f i '' (K i).space ∧
      ∀ W : Set X, (⋃ i, (K i).space) ∩ g ⁻¹' W =
        ⋃ i, (K i).space ∩ (f i) ⁻¹' W := by
  classical
  let g : E → X := fun x ↦ if hx : x ∈ ⋃ i, (K i).space then
    f (mem_iUnion.mp hx).choose x else base
  have hvalue (i : σ) : EqOn g (f i) (K i).space := by
    intro x hx
    have hxU : x ∈ ⋃ i, (K i).space := mem_iUnion.mpr ⟨i, hx⟩
    dsimp only [g]
    rw [dif_pos hxU]
    exact hagree _ i x (mem_iUnion.mp hxU).choose_spec hx
  have aqP (i : σ) : e5 e g (K i).space :=
    (hf i).congr (fun x hx ↦ (hvalue i hx).symm)
  obtain ⟨J, hJ, hJs, _⟩ := SimplicialComplex.bcW K hK
  have hgc : Qf g (⋃ i, (K i).space) :=
    (locallyFinite_of_finite _).continuousOn_iUnion
      (fun i ↦ (K i).adC (hK i) |>.isClosed)
      (fun i ↦ (aqP i).continuousOn)
  have hg := dJD hcover lV J hJ K hK
    (hJs.symm ▸ hgc) aqP hJs.subset
  refine ⟨g, hJs ▸ hg, hvalue, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i, x, hi, (hvalue i hi).symm⟩
    · intro hy
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp hy
      exact ⟨x, mem_iUnion.mpr ⟨i, hx⟩, hvalue i hx⟩
  · intro W
    ext x
    constructor
    · rintro ⟨hx, hW⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i, hi, by simpa only [mem_preimage, hvalue i hi] using hW⟩
    · intro hx
      obtain ⟨i, hi, hW⟩ := mem_iUnion.mp hx
      exact ⟨mem_iUnion.mpr ⟨i, hi⟩, by simpa only [mem_preimage, hvalue i hi] using hW⟩
end PoincareMT.aY.dO.Annuli.cFi
end
section
open Set
namespace PoincareMT.aY
theorem alo.acla
    {X ι : Type*} [Qe X] [T2Space X]
    {e : ι → Qc X (Fin 3 → ℝ)} {R U : Set X}
    (hI : alo e R) (he : j3 e (R \ U))
    (hU : IsPreconnected U) (nZ : (U ∩ frontier R).Nonempty) :
    alo e (R \ U) := by
  refine ⟨he, ?_⟩
  intro S hSQ hs
  have hSR : S ⊆ interior R := hSQ.trans (interior_mono sdiff_subset)
  obtain ⟨D, hDR, ⟨ball⟩⟩ := hI.2 S hSR hs
  have blO : D ⊆ interior R := ball.subset_interior hDR hSR
  have kO : Disjoint U (frontier D) := by
    rw [ball.frontier_eq]
    exact disjoint_left.mpr (fun x hxU hxS => (interior_subset (hSQ hxS)).2 hxU)
  obtain ⟨x, hxU, hxR⟩ := nZ
  have hxD : x ∉ D := fun hx => hxR.2 (blO hx)
  refine ⟨D, ?_, ⟨ball⟩⟩
  intro y hyD
  refine ⟨hDR hyD, ?_⟩
  intro hyU
  exact hxD ((hU.e1s kO hxU hyU).mpr hyD)
end PoincareMT.aY
end
section
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bw8
theorem ryB
    {E G V X ι : Type*}
    [Qa E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qa G] [Qd ℝ G] [FiniteDimensional ℝ G]
    [Qa V] [Qd ℝ V] [FiniteDimensional ℝ V]
    [Qe X]
    {e : ι → Qc X V}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    (K : SimplicialComplex ℝ E) {S : Set X} (H : K.space ≃ₜ S)
    (a : E → X) (ha : e5 e a K.space)
    (axv : ∀ x : K.space, a x = (H x : X))
    (J : SimplicialComplex ℝ G) (hJ : J.faces.Finite)
    (f : G → X) (hf : e5 e f J.space)
    (hfi : InjOn f J.space) (hfS : MapsTo f J.space S) :
    ∃ g : G → E, fF g J.space ∧ InjOn g J.space ∧
      MapsTo g J.space K.space ∧ ∀ z ∈ J.space, a (g z) = f z := by
  classical
  let v : J.space → S := fun z => ⟨f z,hfS z.property⟩
  have hv : Continuous v := hf.continuousOn.domRestrict.subtype_mk _
  let g : G → E := fun z => if hz : z ∈ J.space then (H.symm (v ⟨z,hz⟩) : E) else 0
  have ag6 (z : J.space) : g z = (H.symm (v z) : E) := dif_pos z.property
  have hgK : MapsTo g J.space K.space := by
    intro z hz
    rw [ag6 ⟨z,hz⟩]
    exact (H.symm (v ⟨z,hz⟩)).property
  have hgf (z : G) (hz : z ∈ J.space) : a (g z) = f z := by
    rw [ag6 ⟨z,hz⟩,axv,H.apply_symm_apply]
  have hgc : Qf g J.space := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.comp (H.symm.continuous.comp hv)).congr
      (fun z => (ag6 z).symm)
  have hai : InjOn a K.space := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((axv ⟨x,hx⟩).symm.trans (hxy.trans (axv ⟨y,hy⟩)))))
  have dyZ : e5 e (a ∘ g) J.space :=
    hf.congr (fun z hz => (hgf z hz).symm)
  refine ⟨g,ha.a4T lV hai J hJ hgc hgK dyZ,?_,hgK,hgf⟩
  intro x hx y hy hxy
  exact hfi hx hy ((hgf x hx).symm.trans ((congrArg a hxy).trans (hgf y hy)))
end PoincareMT.aY.dO.Annuli.bw8
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO.Annuli.bw8
open aeQ
theorem acmX
    {E : Type*} [Qa E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (M m : Option Bool → Set E)
    (hM : ∀ i, c8 (ℝ × ℝ) (M i) (m i))
    (L l : Bool → Bool → Set E)
    (hL : ∀ i b, c8 ℝ (L i b) (l i b))
    (hMK : ∀ i, M i ⊆ K.space)
    (kS : ∀ b, M none ∩ M (some b) = L b false ∪ L b true)
    (cpg : ∀ b, Disjoint (L b false) (L b true))
    (efd : Disjoint (M (some false)) (M (some true))) :
    ∃ R N : SimplicialComplex ℝ E, R.faces.Finite ∧ R.aqi K ∧
      N ≤ R ∧ N.space = M none ∪ (M (some false) ∪ M (some true)) ∧
      (∀ s ∈ N.faces, s.card ≤ 3) ∧ N.aiu = -1 := by
  classical
  choose A a hA hAM ha ham using fun i => (hM i).aN8
  choose B b hB hBL hb hbl using fun i c => (hL i c).aN8
  let J : Option Bool ⊕ (Bool × Bool) → SimplicialComplex ℝ E :=
    Sum.elim A (fun p => B p.1 p.2)
  have hJ (i : Option Bool ⊕ (Bool × Bool)) : (J i).faces.Finite := by
    cases i with
    | inl i => exact hA i
    | inr p => exact hB p.1 p.2
  have hLK (i b : Bool) : L i b ⊆ K.space := by
    intro x hx
    apply hMK none
    apply ((kS i).symm.subset ?_).1
    cases b
    · exact Or.inl hx
    · exact Or.inr hx
  have hJK (i : Option Bool ⊕ (Bool × Bool)) : (J i).space ⊆ K.space := by
    cases i with
    | inl i => exact (hAM i).subset.trans (hMK i)
    | inr p => exact (hBL p.1 p.2).subset.trans (hLK p.1 p.2)
  obtain ⟨R,C,hR,hRK,hC⟩ := K.f6B hK J hJ hJK
  let D (i : Option Bool) := C (Sum.inl i)
  let F (i b : Bool) := C (Sum.inr (i,b))
  have hD (i : Option Bool) : D i ≤ R := (hC (Sum.inl i)).1
  have hDs (i : Option Bool) : (D i).space = M i := (hC (Sum.inl i)).2.trans (hAM i)
  have hF (i b : Bool) : F i b ≤ R := (hC (Sum.inr (i,b))).1
  have hFs (i b : Bool) : (F i b).space = L i b :=
    (hC (Sum.inr (i,b))).2.trans (hBL i b)
  let T (i : Bool) := (F i false).cEB (F i true)
    (fun _ hs _ ht => R.inter_subset_convexHull (hF i false hs) (hF i true ht))
  have hT (i : Bool) : T i ≤ R := fun _ hs => hs.elim (fun hs => hF i false hs) (fun hs => hF i true hs)
  have hTs (i : Bool) : (T i).space = L i false ∪ L i true := by
    rw [SimplicialComplex.dIM, hFs, hFs]
  have hTc (i : Bool) : (T i).aiu = 2 := by
    have hcount := (F i false).dgO (F i true) (T i)
      (hR.subset (hF i false)) (hR.subset (hF i true)) rfl
    have ryJ (b : Bool) : (F i b).aiu = 1 :=
      (gS7 (hL i b) (by simp) (F i b)
        (hR.subset (hF i b)) (hFs i b)).2
    have hempty : (F i false ⊓ F i true).space = ∅ := by
      rw [c4R R _ _ (hF i false) (hF i true), hFs,hFs]
      exact (cpg i).eq_bot
    rw [ryJ,ryJ,(F i false ⊓ F i true).kmK hempty] at hcount
    omega
  have hDT (i : Bool) : D none ⊓ D (some i) = T i := by
    have hs : (D none ⊓ D (some i)).space = (T i).space := by
      rw [c4R R _ _ (hD none) (hD (some i)),
        hDs,hDs,hTs,kS]
    exact le_antisymm
      (R.bYR _ _ (inf_le_left.trans (hD none)) (hT i) hs.subset)
      (R.bYR _ _ (hT i) (inf_le_left.trans (hD none)) hs.symm.subset)
  let U := (D none).cEB (D (some false))
    (fun _ hs _ ht => R.inter_subset_convexHull (hD none hs) (hD (some false) ht))
  have hU : U ≤ R := fun _ hs => hs.elim (fun hs => hD none hs) (fun hs => hD (some false) hs)
  have hUs : U.space = M none ∪ M (some false) := by
    rw [SimplicialComplex.dIM,hDs,hDs]
  let N := U.cEB (D (some true))
    (fun _ hs _ ht => R.inter_subset_convexHull (hU hs) (hD (some true) ht))
  have hN : N ≤ R := fun _ hs => hs.elim (fun hs => hU hs) (fun hs => hD (some true) hs)
  have hNs : N.space = M none ∪ (M (some false) ∪ M (some true)) := by
    rw [SimplicialComplex.dIM,hUs,hDs,union_assoc]
  have hUT : U ⊓ D (some true) = T true := by
    have hs : (U ⊓ D (some true)).space = (T true).space := by
      rw [c4R R _ _ hU (hD (some true)),
        hUs,hDs,union_inter_distrib_right,Set.disjoint_iff_inter_eq_empty.mp efd,
        union_empty,kS,hTs]
    exact le_antisymm
      (R.bYR _ _ (inf_le_left.trans hU) (hT true) hs.subset)
      (R.bYR _ _ (hT true) (inf_le_left.trans hU) hs.symm.subset)
  have fur (i : Option Bool) := gS7 (hM i)
    (by simp [Module.finrank_prod]) (D i) (hR.subset (hD i)) (hDs i)
  have hUc := (D none).dgO (D (some false)) U
    (hR.subset (hD none)) (hR.subset (hD (some false))) rfl
  have hNc := U.dgO (D (some true)) N
    (hR.subset hU) (hR.subset (hD (some true))) rfl
  rw [hDT,hTc,(fur none).2,(fur (some false)).2] at hUc
  rw [hUT,hTc,(fur (some true)).2] at hNc
  refine ⟨R,N,hR,hRK,hN,hNs,?_,by omega⟩
  intro s hs
  rcases hs with (hs | hs) | hs
  · exact (fur none).1 s hs
  · exact (fur (some false)).1 s hs
  · exact (fur (some true)).1 s hs
end PoincareMT.aY.dO.Annuli.bw8
end
section
open Set Geometry
namespace PoincareMT.aY.ash
variable {E F : Type*} [Qa E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qd ℝ F]
  [FiniteDimensional ℝ F]
theorem acFO
    {φ : ℝ → F} {t : Set F} {a b : F}
    (hφ : fF φ (Icc (0 : ℝ) 1))
    (ht : c8 ℝ t {a, b})
    (hopen : φ '' Ioo (0 : ℝ) 1 ⊆ t)
    (hi : InjOn φ (Ioo (0 : ℝ) 1))
    (h0 : φ 0 ∈ ({a, b} : Set F)) (h1 : φ 1 ∈ ({a, b} : Set F)) :
    InjOn φ (Icc (0 : ℝ) 1) ∧ φ 0 ≠ φ 1 ∧ φ '' Icc (0 : ℝ) 1 = t := by
  have hmap : MapsTo φ (Icc (0 : ℝ) 1) t := by
    intro x hx
    by_cases hx0 : x = 0
    · exact hx0 ▸ ht.1 h0
    by_cases hx1 : x = 1
    · exact hx1 ▸ ht.1 h1
    exact hopen ⟨x, ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0),
      lt_of_le_of_ne hx.2 hx1⟩, rfl⟩
  have acFP := ht
  obtain ⟨_, c, _, _, _, e, ⟨k, hk, hke⟩, _⟩ := acFP
  have hki : InjOn k t := by
    intro x hx y hy hxy
    apply congrArg Subtype.val (e.injective (show e ⟨x, hx⟩ = e ⟨y, hy⟩ from ?_))
    apply Subtype.ext
    simpa only [hke] using hxy
  have hci : InjOn (k ∘ φ) (Icc (0 : ℝ) 1) := by
    apply acB1 zero_lt_one
      (hk.continuousOn.comp hφ.continuousOn hmap)
    intro x hx y hy hxy
    exact hi hx hy (hki (hmap (Ioo_subset_Icc_self hx))
      (hmap (Ioo_subset_Icc_self hy)) hxy)
  have hclosed : InjOn φ (Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    exact hci hx hy (congrArg k hxy)
  have hne : φ 0 ≠ φ 1 := by
    intro heq
    exact zero_ne_one (hclosed ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ heq)
  have rP : ({φ 0, φ 1} : Set F) = {a, b} := by
    simp only [mem_insert_iff, mem_singleton_iff] at h0 h1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact False.elim (hne (h0.trans h1.symm))
    · rw [h0, h1]
    · rw [h0, h1, pair_comm]
    · exact False.elim (hne (h0.trans h1.symm))
  have himage : c8 ℝ (φ '' Icc (0 : ℝ) 1) {φ 0, φ 1} := by
    simpa only [image_pair] using (aa2 zero_lt_one).image hφ hclosed
  refine ⟨hclosed, hne, himage.ftW ?_ hmap.image_subset hne⟩
  simpa only [rP] using ht
theorem acCg
    {g : ℝ → E} {f : E → F} {t : Set F} {a b : F}
    (hg : fF g (Icc (0 : ℝ) 1))
    (hgi : InjOn g (Icc (0 : ℝ) 1))
    (hf : fF f (g '' Icc (0 : ℝ) 1))
    (ht : c8 ℝ t {a, b})
    (hopen : f '' (g '' Ioo (0 : ℝ) 1) ⊆ t)
    (hfi : InjOn f (g '' Ioo (0 : ℝ) 1))
    (h0 : f (g 0) ∈ ({a, b} : Set F)) (h1 : f (g 1) ∈ ({a, b} : Set F)) :
    ∃ e : (g '' Icc (0 : ℝ) 1) ≃ₜ t,
      e.f8 ∧ e.symm.f8 ∧ ∀ x, (e x : F) = f x := by
  have hcomp : fF (f ∘ g) (Icc (0 : ℝ) 1) :=
    hf.comp hg (fun x hx ↦ ⟨x, hx, rfl⟩)
  have acFQ : (f ∘ g) '' Ioo (0 : ℝ) 1 ⊆ t := by
    simpa only [image_comp] using hopen
  have lyw : InjOn (f ∘ g) (Ioo (0 : ℝ) 1) := by
    intro x hx y hy hxy
    exact hgi (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)
      (hfi ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hxy)
  obtain ⟨hclosed, _, himage⟩ :=
    acFO hcomp ht acFQ lyw h0 h1
  have hfinj : InjOn f (g '' Icc (0 : ℝ) 1) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact congrArg g (hclosed hx hy hxy)
  have htarget : f '' (g '' Icc (0 : ℝ) 1) = t := by
    simpa only [image_comp] using himage
  obtain ⟨e, _, heval⟩ := hf.akI hfinj
  let et := e.trans (Homeomorph.setCongr htarget)
  have het : et.f8 := ⟨f, hf, heval⟩
  exact ⟨et, het, het.symm, heval⟩
end PoincareMT.aY.ash
end
section
open Set Geometry
open scoped Topology
namespace PoincareMT.aY
variable {X ι : Type*} [Qe X] [T2Space X]
  {e : ι → Qc X (Fin 3 → ℝ)} {R : Set X}
theorem j3.acbp
    (he : j3 e R) (hR : Qg R) :
    LocallyPathConnectedSpace (frontier R) := by
  classical
  by_cases hne : R.Nonempty
  · obtain ⟨s, f, K, A, H, g, HB, _, _, _, _, hA, _⟩ :=
      he.eiY hR hne
    let : LocallyPathConnectedSpace A.space := A.locallyPathConnectedSpace_of_finite hA
    exact HB.isQuotientMap.locallyPathConnectedSpace
  · have hzero : R = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    subst R
    rw [frontier_empty]
    infer_instance
theorem j3.i1s
    (he : j3 e R) (hR : Qg R) {x : X} {S : Set X}
    (hx : x ∈ frontier R) (xO : _root_.connectedComponentIn (frontier R) x = S) :
    IsOpen ((Subtype.val : frontier R → X) ⁻¹' S) := by
  let : LocallyPathConnectedSpace (frontier R) := he.acbp hR
  rw [← xO]
  exact Set.bNc hx
theorem j3.nbT
    (he : j3 e R) (hR : Qg R) {x : X} {S : Set X}
    (hx : x ∈ frontier R) (xO : _root_.connectedComponentIn (frontier R) x = S) :
    IsClopen ((Subtype.val : frontier R → X) ⁻¹' S) := by
  refine ⟨?_, he.i1s hR hx xO⟩
  rw [← xO, connectedComponentIn_eq_image hx,
    preimage_image_eq _ Subtype.coe_injective]
  exact isClosed_connectedComponent
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
variable {X ι σ : Type*} [Qe X] [T2Space X]
  {e : ι → Qc X (Fin 3 → ℝ)} {R Ω : Set X}
theorem alo.rnU
    (hΩ : alo e Ω) (hR : j3 e R) (hRΩ : R ⊆ Ω)
    (M : σ → Set X) (a3u : ∀ i, M i ⊆ frontier R)
    (j8 : ∀ x ∈ frontier R, x ∈ interior Ω → ∃ i, x ∈ M i)
    (bNd : ∀ i, IsPreconnected (M i))
    (hpi : ∀ i (x : M i), Nontrivial (FundamentalGroup (M i) x) ∧
      Function.Injective (FundamentalGroup.map
        (ContinuousMap.inclusion
          ((a3u i).trans (hR.closed.frontier_subset.trans hRΩ))) x)) :
    alo e R := by
  refine ⟨hR, ?_⟩
  intro S hSR hs
  obtain ⟨s⟩ := hs
  have hSΩ : S ⊆ interior Ω := hSR.trans (interior_mono hRΩ)
  obtain ⟨D, hDΩ, ⟨b⟩⟩ := hΩ.2 S hSΩ ⟨s⟩
  have acbf : D ⊆ interior Ω := b.subset_interior hDΩ hSΩ
  have hDM (i : σ) : Disjoint D (M i) := by
    apply b.acbg hDΩ
      ((a3u i).trans (hR.closed.frontier_subset.trans hRΩ)) (bNd i)
    · exact disjoint_interior_frontier.symm.mono (a3u i) hSR
    · exact hpi i
  have bbm : Disjoint D (frontier R) := by
    rw [Set.disjoint_left]
    intro x hxD ag8
    obtain ⟨i, hxi⟩ := j8 x ag8 (acbf hxD)
    exact Set.disjoint_left.mp (hDM i) hxD hxi
  have cfZ : IsPreconnected D := by
    rw [← b.aJn]
    exact b.cDZ.isPreconnected.closure
  have acbh : D ⊆ interior R := by
    apply cfZ.subset_of_closure_inter_subset isOpen_interior
    · obtain ⟨x, hx⟩ := s.isConnected.nonempty
      exact ⟨x, b.aoY hx, hSR hx⟩
    · intro x hx
      have hxR : x ∈ R := by
        apply hR.closed.closure_eq.subset
        exact closure_mono interior_subset hx.1
      exact (mem_interior_iff_notMem_frontier hxR).mpr
        (fun hxf => Set.disjoint_left.mp bbm hx.2 hxf)
  exact ⟨D, acbh.trans interior_subset, ⟨b⟩⟩
end PoincareMT.aY
end
section
open Set
namespace Geometry
variable {X V ι : Type*} [Qe X]
    [Qa V] [Qd ℝ V] [FiniteDimensional ℝ V]
noncomputable def fyq (f g : ℝ → X) (t : ℝ) : X :=
  if t ≤ 1 / 2 then f (2 * t) else g (2 * t - 1)
theorem e5.rrG
    {e : ι → Qc X V} {f g : ℝ → X}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    (hf : e5 e f (Icc (0 : ℝ) 1))
    (hg : e5 e g (Icc (0 : ℝ) 1)) (hfg : f 1 = g 0) :
    e5 e (fyq f g) (Icc (0 : ℝ) 1) := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    aa2 (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨L, hL, hLs, _⟩, _⟩, _⟩ :=
    aa2 (show (1 / 2 : ℝ) < 1 by norm_num)
  let A : ℝ →ᴬ[ℝ] ℝ := (2 : ℝ) • ContinuousAffineMap.id ℝ ℝ
  let C : ℝ →ᴬ[ℝ] ℝ := (2 : ℝ) • ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ 1
  have hA : MapsTo A K.space (Icc (0 : ℝ) 1) := by
    intro x hx
    have hx' := hKs.subset hx
    change 0 ≤ 2 * x ∧ 2 * x ≤ 1
    constructor <;> linarith [hx'.1, hx'.2]
  have hC : MapsTo C L.space (Icc (0 : ℝ) 1) := by
    intro x hx
    have hx' := hLs.subset hx
    change 0 ≤ 2 * x - 1 ∧ 2 * x - 1 ≤ 1
    constructor <;> linarith [hx'.1, hx'.2]
  have hleft : e5 e (fyq f g) K.space := by
    apply (hf.afH K hK
      (show fF A K.space from ⟨K, hK, rfl, K.wY A⟩) hA).congr
    intro x hx
    have hx' := hKs.subset hx
    change f (2 * x) = if x ≤ 1 / 2 then f (2 * x) else g (2 * x - 1)
    rw [if_pos hx'.2]
  have hright : e5 e (fyq f g) L.space := by
    apply (hg.afH L hL
      (show fF C L.space from ⟨L, hL, rfl, L.wY C⟩) hC).congr
    intro x hx
    have hx' := hLs.subset hx
    change g (2 * x - 1) = if x ≤ 1 / 2 then f (2 * x) else g (2 * x - 1)
    by_cases clC : x ≤ 1 / 2
    · have heq : x = 1 / 2 := le_antisymm clC hx'.1
      subst x
      simpa using hfg.symm
    · rw [if_neg clC]
  have oL := e5.cL6 lV K L hK hL hleft hright
  rw [hKs, hLs, Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)] at oL
  exact oL
theorem rrF
    {x y z : X} (a : Path x y) (b : Path y z) {f g : ℝ → X}
    (hf : ∀ t : unitInterval, f t = a t) (hg : ∀ t : unitInterval, g t = b t)
    (t : unitInterval) : fyq f g t = a.trans b t := by
  rw [Path.trans_apply]
  unfold fyq
  split_ifs with ht
  · exact hf ⟨2 * (t : ℝ), by constructor <;> linarith [t.property.1, t.property.2]⟩
  · exact hg ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.property.1, t.property.2]⟩
end Geometry
end
section
open Set Geometry
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.aY
variable {M : Type u} [Qe M] [T2Space M]
  [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace (Qb ℝ (Fin 3)) M]
  {E : Type v} [Qa E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qh E]
theorem abS4
    (P : dsW (M := M)) (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
    (alO : ∀ t ∈ K.faces, t.card = 2 → IsConnected (K.aaQ t).space)
    (b3D : ∀ t ∈ K.faces, t.card = 3 → (K.aaQ t).vertices.ncard = 2)
    (gcB : ∀ p : E, {p} ∈ K.faces →
      ∃ f : E → Qb ℝ (Fin 3),
        (K.ags {p}).n9 f ∧
        InjOn f (K.ags {p}).space ∧
        (interior (f '' (K.ags {p}).space)).Nonempty)
    (e : M ≃ₜ K.space) : gQy P := by
  classical
  let : Fintype K.vertices := (K.asy hfinite).fintype
  obtain ⟨f, hf, hinj, hind, _⟩ := K.abS5
  refine abS6 P
    (hf.afc hinj) hind (hf.apx hinj hfinite)
    (hf.koK hinj hpure) ?_ ?_ ?_
    (e.trans (hf.gTk hinj hfinite))
  · intro t ht hcard
    rw [hf.aq0 hinj] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    have hc : s.card = 2 :=
      (Finset.card_image_iff.mpr (hinj.mono (K.subset_space hs))).symm.trans hcard
    exact hf.abS7 hinj hfinite hs (alO s hs hc)
  · intro t ht hcard
    rw [hf.aq0 hinj] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    have hc : s.card = 3 :=
      (Finset.card_image_iff.mpr (hinj.mono (K.subset_space hs))).symm.trans hcard
    rw [hf.bYK hinj hs]
    exact b3D s hs hc
  · intro p hp
    have hp' : p ∈ (hf.afc hinj).vertices := hp
    rw [hf.aTS hinj] at hp'
    obtain ⟨q, hq, rfl⟩ := hp'
    obtain ⟨h, hh, hhi, hint⟩ := gcB q hq
    obtain ⟨k, hk, hki, himage⟩ :=
      hf.abS8 hinj hq hh hhi
    refine ⟨k, ?_, ?_, ?_⟩
    · simpa only [Finset.image_singleton] using hk
    · simpa only [Finset.image_singleton] using hki
    · simp only [Finset.image_singleton] at himage
      rwa [himage]
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
theorem abQ4 (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {C : Set E} (hC : Qg C) (hcv : Convex ℝ C)
    (oD : K.space = C) (hdim : Module.finrank ℝ E = 3)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hq : q ∈ interior C) (hqA : A q = 0)
    {n : ℕ} (P : Polygon E (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) (hPC : P.boundary ℝ ⊆ frontier C)
    {a b : E} (hab : a ≠ b)
    (hzero : P.boundary ℝ ∩ {x | A x = 0} = {a, b})
    (hneg : ∃ x ∈ P.boundary ℝ, A x < 0)
    (hpos : ∃ x ∈ P.boundary ℝ, 0 < A x) :
    ∃ U V d₀₀ d₀₁ d₁₀ d₁₁ : Set E,
      c8 ℝ U {a, b} ∧ c8 ℝ V {a, b} ∧
      U ∪ V = frontier C ∩ {x | A x = 0} ∧ U ∩ V = {a, b} ∧
      c8 (ℝ × ℝ) d₀₀ (U ∪ (P.boundary ℝ ∩ {x | 0 ≤ A x})) ∧
      c8 (ℝ × ℝ) d₀₁ ((P.boundary ℝ ∩ {x | 0 ≤ A x}) ∪ V) ∧
      c8 (ℝ × ℝ) d₁₀ (U ∪ (P.boundary ℝ ∩ {x | A x ≤ 0})) ∧
      c8 (ℝ × ℝ) d₁₁ ((P.boundary ℝ ∩ {x | A x ≤ 0}) ∪ V) ∧
      d₀₀ ∪ d₀₁ = frontier C ∩ {x | 0 ≤ A x} ∧
      d₁₀ ∪ d₁₁ = frontier C ∩ {x | A x ≤ 0} ∧
      d₀₀ ∩ d₀₁ = P.boundary ℝ ∩ {x | 0 ≤ A x} ∧
      d₁₀ ∩ d₁₁ = P.boundary ℝ ∩ {x | A x ≤ 0} ∧
      d₀₀ ∩ (frontier C ∩ {x | A x = 0}) = U ∧
      d₀₁ ∩ (frontier C ∩ {x | A x = 0}) = V ∧
      d₁₀ ∩ (frontier C ∩ {x | A x = 0}) = U ∧
      d₁₁ ∩ (frontier C ∩ {x | A x = 0}) = V ∧
      d₀₀ ∩ d₁₀ = U ∧ d₀₁ ∩ d₁₁ = V ∧
      d₀₀ ∩ d₁₁ = {a, b} ∧ d₀₁ ∩ d₁₀ = {a, b} ∧
      (d₀₀ ∪ d₀₁) ∪ (d₁₀ ∪ d₁₁) = frontier C := by
  let R := frontier C ∩ {x | A x = 0}
  let Hpos := frontier C ∩ {x | 0 ≤ A x}
  let iZk := frontier C ∩ {x | A x ≤ 0}
  let eEh := P.boundary ℝ ∩ {x | 0 ≤ A x}
  let eEi := P.boundary ℝ ∩ {x | A x ≤ 0}
  have hmid (x : E) : A (midpoint ℝ q x) = A x / 2 := by
    rw [A.map_midpoint, midpoint_eq_smul_add, hqA, zero_add]
    simp only [invOf_eq_inv, smul_eq_mul]
    ring
  have rmH (x : E) (hx : x ∈ P.boundary ℝ) : midpoint ℝ q x ∈ interior C :=
    hcv.openSegment_interior_self_subset_interior hq
      (hC.isClosed.frontier_subset (hPC hx)) (midpoint_mem_openSegment q x)
  have bsr : Module.finrank ℝ E = Module.finrank ℝ (ℝ × ℝ) + 1 := by
    simpa [Module.finrank_prod] using hdim
  have abH : ∃ x ∈ interior C, A x < 0 := by
    obtain ⟨x, hx, hxA⟩ := hneg
    exact ⟨midpoint ℝ q x, rmH x hx, by rw [hmid]; linarith⟩
  have mo : ∃ x ∈ interior C, 0 < A x := by
    obtain ⟨x, hx, hxA⟩ := hpos
    exact ⟨midpoint ℝ q x, rmH x hx, by rw [hmid]; linarith⟩
  have a8C : c8 (ℝ × ℝ) Hpos R :=
    K.ciR hK hC hcv oD A
      abH ⟨q, hq, hqA⟩ bsr
  have c1j : c8 (ℝ × ℝ) iZk R := by
    have hn : ∃ x ∈ interior C, (-A) x < 0 := by
      obtain ⟨x, hx, hxA⟩ := mo
      exact ⟨x, hx, by change -A x < 0; exact neg_neg_of_pos hxA⟩
    have hz : ∃ x ∈ interior C, (-A) x = 0 :=
      ⟨q, hq, by change -A q = 0; rw [hqA, neg_zero]⟩
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_nonneg, neg_eq_zero] using
      K.ciR hK hC hcv oD (-A) hn hz bsr
  have ha : a ∈ R := by
    have ha' := hzero.symm.subset (show a ∈ ({a, b} : Set E) by simp)
    exact ⟨hPC ha'.1, ha'.2⟩
  have hb : b ∈ R := by
    have hb' := hzero.symm.subset (show b ∈ ({a, b} : Set E) by simp)
    exact ⟨hPC hb'.1, hb'.2⟩
  obtain ⟨U, V, hU, hV, hUV, cpE⟩ := a8C.b3g ha hb hab
  obtain ⟨e4E, bx1⟩ := P.kk4 hP hinj A
    A.continuous_of_finiteDimensional.continuousOn hab hzero hneg hpos
  have abRB : eEh \ {a, b} ⊆ Hpos \ R := by
    intro x hx
    refine ⟨⟨hPC hx.1.1, hx.1.2⟩, ?_⟩
    exact fun hr => hx.2 (hzero.subset ⟨hx.1.1, hr.2⟩)
  have abRC : eEi \ {a, b} ⊆ iZk \ R := by
    intro x hx
    refine ⟨⟨hPC hx.1.1, hx.1.2⟩, ?_⟩
    exact fun hr => hx.2 (hzero.subset ⟨hx.1.1, hr.2⟩)
  obtain ⟨d₀₀, d₀₁, h₀₀, h₀₁, e4C, koE, m67, m68⟩ :=
    a8C.ciP hU hV bx1 hab cpE.subset hUV abRB
  obtain ⟨d₁₀, d₁₁, h₁₀, h₁₁, e4D, koF, m69, m7a⟩ :=
    c1j.ciP hU hV e4E hab cpE.subset hUV abRC
  have rmI : d₀₀ ⊆ Hpos := subset_union_left.trans e4C.subset
  have rmJ : d₀₁ ⊆ Hpos := subset_union_right.trans e4C.subset
  have rmK : d₁₀ ⊆ iZk := subset_union_left.trans e4D.subset
  have rmL : d₁₁ ⊆ iZk := subset_union_right.trans e4D.subset
  have mD {D₀ D₁ U₀ U₁ : Set E} (hD₀ : D₀ ⊆ Hpos) (hD₁ : D₁ ⊆ iZk)
      (rmM : D₀ ∩ R = U₀) (rmN : D₁ ∩ R = U₁) : D₀ ∩ D₁ = U₀ ∩ U₁ := by
    ext x
    constructor
    · intro hx
      have hxR : x ∈ R :=
        ⟨(hD₀ hx.1).1, le_antisymm (hD₁ hx.2).2 (hD₀ hx.1).2⟩
      exact ⟨rmM.subset ⟨hx.1, hxR⟩, rmN.subset ⟨hx.2, hxR⟩⟩
    · intro hx
      exact ⟨(rmM.symm.subset hx.1).1, (rmN.symm.subset hx.2).1⟩
  refine ⟨U, V, d₀₀, d₀₁, d₁₀, d₁₁, hU, hV, hUV, cpE,
    h₀₀, h₀₁, h₁₀, h₁₁, e4C, e4D, koE, koF,
    m67, m68, m69, m7a, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [inter_self] using mD rmI rmK m67 m69
  · simpa only [inter_self] using mD rmJ rmL m68 m7a
  · exact (mD rmI rmL m67 m7a).trans cpE
  · exact (mD rmJ rmK m68 m69).trans ((inter_comm V U).trans cpE)
  · rw [e4C, e4D]
    ext x
    constructor
    · exact fun hx => hx.elim And.left And.left
    · intro hx
      rcases le_total 0 (A x) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qd ℝ F]
  [FiniteDimensional ℝ F]
theorem egh (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {s : Set E} (hs : Qg s) (hcv : Convex ℝ s)
    (hne : (interior s).Nonempty) (oD : K.space = frontier s)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1)
    (p : frontier s) {a : Set E} (ha : Qg a) (has : a ⊆ frontier s)
    (hpa : (p : E) ∉ a) :
    ∃ d q : Set E, c8 F d q ∧ d ⊆ frontier s ∧
      a ⊆ d \ q ∧ (p : E) ∉ d ∧
      IsOpen ((Subtype.val : frontier s → E) ⁻¹' (d \ q)) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let ι := Fin (Module.finrank ℝ E)
  let c : E ≃L[ℝ] (ι → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [ι])
  obtain ⟨e, he, hep⟩ := K.iXr hK hs hcv hne oD c p
  have bjN := he
  obtain ⟨f, hf, heval⟩ := bjN
  obtain ⟨g, hg, ag6⟩ := he.symm
  let T := frontier (Metric.closedBall (0 : ι → ℝ) 1)
  have aEP (x : E) (hx : x ∈ frontier s) : f x ∈ T := by
    rw [← heval ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  have aQG (y : ι → ℝ) (hy : y ∈ T) : g y ∈ frontier s := by
    rw [← ag6 ⟨y, hy⟩]
    exact (e.symm ⟨y, hy⟩).property
  have hgf : LeftInvOn g f (frontier s) := by
    intro x hx
    rw [← heval ⟨x, hx⟩, ← ag6, e.symm_apply_apply]
  have hfg : LeftInvOn f g T := by
    intro y hy
    rw [← ag6 ⟨y, hy⟩, ← heval, e.apply_symm_apply]
  have haf : Qg (f '' a) := ha.image_of_continuousOn (hf.continuousOn.mono has)
  have mL2 : f '' a ⊆ T := by
    rintro _ ⟨x, hx, rfl⟩
    exact aEP x (has hx)
  have hfp : f p = fun _ => 1 := (heval p).symm.trans hep
  have hpf : (fun _ : ι => (1 : ℝ)) ∉ f '' a := by
    rintro ⟨x, hx, hfx⟩
    have hxp := hgf.injOn (has hx) p.property (hfx.trans hfp.symm)
    exact hpa (hxp ▸ hx)
  obtain ⟨d, q, hd, hdT, had, hpd, hopen⟩ :=
    abGQ haf mL2 hpf
      (F := F) (by simpa [ι] using hdim)
  have cDY := hd
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJd, _⟩, _⟩, _⟩ := cDY
  have hgD : fF g d := by
    rw [← hJd]
    exact hg.restrict J hJ (hJd.subset.trans hdT)
  refine ⟨g '' d, g '' q, hd.image hgD (hfg.injOn.mono hdT), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact aQG y (hdT hy)
  · intro x hx
    have hfx := had (mem_image_of_mem f hx)
    refine ⟨⟨f x, hfx.1, hgf (has hx)⟩, ?_⟩
    rintro ⟨y, hy, hyx⟩
    have hfy : f x = y := by rw [← hyx, hfg (hdT (hd.1 hy))]
    exact hfx.2 (hfy.symm ▸ hy)
  · rintro ⟨y, hy, hyp⟩
    have hfy : y = fun _ => 1 := by rw [← hfg (hdT hy), hyp, hfp]
    exact hpd (hfy ▸ hy)
  · have hmem (b : Set (ι → ℝ)) (hb : b ⊆ T) (x : frontier s) :
        (x : E) ∈ g '' b ↔ (e x : ι → ℝ) ∈ b := by
      constructor
      · rintro ⟨y, hy, hyx⟩
        have hexy : (e x : ι → ℝ) = y := by
          rw [heval, ← hyx, hfg (hb hy)]
        rwa [hexy]
      · intro hx
        refine ⟨e x, hx, ?_⟩
        rw [← ag6 (e x), e.symm_apply_apply]
    have heq : (Subtype.val : frontier s → E) ⁻¹' (g '' d \ g '' q) =
        e ⁻¹' ((Subtype.val : T → (ι → ℝ)) ⁻¹' (d \ q)) := by
      ext x
      change ((x : E) ∈ g '' d ∧ (x : E) ∉ g '' q) ↔
        ((e x : ι → ℝ) ∈ d ∧ (e x : ι → ℝ) ∉ q)
      rw [hmem d hdT, hmem q (hd.1.trans hdT)]
    rw [heq]
    exact hopen.preimage e.continuous
theorem aaRk (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {s : Set E} (hs : Qg s) (hcv : Convex ℝ s)
    (hne : (interior s).Nonempty) (oD : K.space = frontier s)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1)
    (p : frontier s) {a : Set E} (ha : Qg a) (has : a ⊆ frontier s)
    (hpa : (p : E) ∉ a) :
    ∃ d q : Set E, c8 F d q ∧ d ⊆ frontier s ∧
      a ⊆ d \ q ∧ (p : E) ∉ d := by
  obtain ⟨d, q, hd, hds, had, hpd, _⟩ :=
    K.egh hK hs hcv hne oD
      hdim p ha has hpa
  exact ⟨d, q, hd, hds, had, hpd⟩
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry Filter
open scoped Topology
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => ((ℝ × ℝ) × ℝ)
variable {E : Type*} [Qa E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qh E]
  {R D : Set E} {b : closedBall (0 : V2) 1 ≃ₜ D}
noncomputable def aqk.aiQ
    (T : aqk R D b) (p : T.disk.vertices) :
    SimplicialComplex ℝ E :=
  let : Fintype T.ambient.faces := T.finite.fintype
  T.ambient.m6 {(p : E)}
omit [FiniteDimensional ℝ E] in
private theorem riW
    (K : SimplicialComplex ℝ E) [Fintype K.faces] {p : E} (hp : p ∈ K.vertices)
    {s : Finset E} (hs : s ∈ (K.m6 {p}).faces) :
    ∃ t ∈ (K.jZ p).faces,
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  have hs' : s ∈ (K.aaB.jZ p).faces := by
    rwa [← K.bNp hp]
  obtain ⟨a, ha, hchain, hsa, hpa⟩ :=
    (K.gRB hp s).mp hs'
  obtain ⟨m, hm, hmax⟩ := Finset.exists_maximal ha
  have him (i : K.faces) (hi : i ∈ a) : i.val ⊆ m.val := by
    rcases hchain i hi m hm with h | h
    · exact h
    · exact hmax hi h
  refine ⟨m.val, ⟨m.property, ?_⟩, ?_⟩
  · simpa only [Finset.insert_eq_of_mem (hpa m hm)] using m.property
  · apply convexHull_min _ (convex_convexHull ℝ _)
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hsa ▸ hx)
    exact convexHull_mono (him i hi)
      (i.val.centroid_mem_convexHull (K.nonempty_of_mem_faces i.property))
omit [FiniteDimensional ℝ E] in
theorem aqk.dhH
    (T : aqk R D b) (p : T.disk.vertices) :
    (T.aiQ p).faces.Finite ∧
      (p : E) ∈ (T.aiQ p).vertices ∧
      (T.aiQ p).jZ p = T.aiQ p ∧
      (T.aiQ p).space ⊆ (T.aB3 p).chart.source ∧
      ∃ f : E → V, (T.aiQ p).n9 f ∧
        InjOn f (T.aiQ p).space ∧ f p = 0 ∧
        (0 : V) ∈ interior (f '' (T.aiQ p).space) ∧
        ∀ x, f x = (T.aB3 p).chart x - (T.aB3 p).chart p := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let N := T.aiQ p
  let H := (T.aB3 p).chart
  have hpK : (p : E) ∈ T.ambient.vertices := T.aQa p.property
  have dez : N.faces.Finite := T.ambient.cwl {(p : E)}
  have hpN : (p : E) ∈ N.vertices := by
    simpa only [N, aqk.aiQ,
      Finset.centroid_singleton, id_eq] using
      T.ambient.blJ hpK
  have bUJ : N.jZ p = N := by
    simpa only [N, aqk.aiQ,
      Finset.centroid_singleton, id_eq] using
      T.ambient.bpt hpK
  have blh : N.space ⊆ H.source := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨t, ht, hst⟩ := riW T.ambient hpK hs
    exact T.bKr p ((T.ambient.jZ p).convexHull_subset_space ht (hst hxs))
  have iX9 : N.n9 H := by
    intro s hs
    obtain ⟨t, ht, hst⟩ := riW T.ambient hpK hs
    obtain ⟨a, ha⟩ := T.bBx p t ht
    exact ⟨a, fun x hx => ha (hst hx)⟩
  have cTv : (p : E) ∈ H.source := blh (N.vertices_subset_space hpN)
  have hpD : (p : E) ∈ D :=
    T.beI.subset (T.disk.vertices_subset_space p.property)
  have hpR : (p : E) ∈ R := by
    rcases (T.aB3 p).model with ⟨lU, _⟩ | ⟨wD, aj9⟩
    · exact interior_subset (lU cTv)
    · exact (wD p cTv).mpr ((aj9 p cTv).mp hpD).1
  have bYT : (p : E) ∈ interior N.space := by
    let K' := T.ambient.aaB
    have hpK' : (p : E) ∈ K'.vertices :=
      (T.ambient.bbp {(p : E)}) hpN
    have aMk : (p : E) ∈ interior K'.space := by
      rw [show K'.space = T.ambient.space from
        T.ambient.azA.aaN]
      exact T.cWG hpR
    obtain ⟨ε, hε, hsub⟩ := K'.b3e
      T.ambient.buk hpK'
    have cQ : interior K'.space ∩ ball (p : E) ε ⊆ (K'.jZ p).space :=
      fun _ hx => hsub ⟨interior_subset hx.1, hx.2⟩
    have h := interior_maximal cQ (isOpen_interior.inter isOpen_ball)
      ⟨aMk, mem_ball_self hε⟩
    simpa only [N, aqk.aiQ,
      T.ambient.bNp hpK] using h
  let a : V →ᴬ[ℝ] V := ContinuousAffineMap.id ℝ V - ContinuousAffineMap.const ℝ V (H p)
  let f : E → V := fun x => H x - H p
  have hf : N.n9 f := iX9.postcomp a
  have hinj : InjOn f N.space := by
    intro x hx y hy hxy
    exact H.injOn (blh hx) (blh hy) (sub_left_inj.mp hxy)
  have hfzero : f p = 0 := sub_self _
  have knt : H p ∈ interior (H '' N.space) :=
    mem_interior_iff_mem_nhds.mpr (H.image_mem_nhds cTv
      (mem_interior_iff_mem_nhds.mp bYT))
  let e := (ContinuousAffineEquiv.constVAdd ℝ V (-(H p))).toHomeomorph
  have hopen : IsOpen (e '' interior (H '' N.space)) := e.isOpenMap _ isOpen_interior
  have hsub : e '' interior (H '' N.space) ⊆ f '' N.space := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := interior_subset hy
    refine ⟨x, hx, ?_⟩
    change H x - H p = -(H p) + H x
    rw [sub_eq_add_neg, add_comm]
  have hz : (0 : V) ∈ e '' interior (H '' N.space) := by
    refine ⟨H p, knt, ?_⟩
    change -(H p) + H p = 0
    exact neg_add_cancel _
  exact ⟨dez, hpN, bUJ, blh, f, hf, hinj, hfzero,
    interior_maximal hsub hopen hz, fun _ => rfl⟩
end PoincareMT.aY.afP
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qh E]
theorem abEB (K : SimplicialComplex ℝ E)
    (hdim : Module.finrank ℝ E = 3) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hqK : q ∈ K.vertices) (hAq : A q = 0)
    {β : ℝ} (hβ : 0 < β) (o8 : ∀ v ∈ K.vertices, v ≠ q → β < A v)
    (ace : (K.link q).lJ.pZ.Connected) :
    ∃ d : Set E, c8 (ℝ × ℝ) d (K.space ∩ {x | A x = β}) ∧
      (∀ x ∈ d, A x = β) ∧ d ∩ K.space = K.space ∩ {x | A x = β} ∧
      c8 ((ℝ × ℝ) × ℝ) (convexJoin ℝ {q} d)
        (d ∪ (K.space ∩ {x | A x ≤ β})) := by
  classical
  let B : E →ᵃ[ℝ] ℝ := A - AffineMap.const ℝ E β
  have hB (x : E) : B x = A x - β := rfl
  have hzero : {x | B x = 0} = {x | A x = β} := by
    ext x
    simp only [mem_ofPred_eq, hB, sub_eq_zero]
  have hreg : ∀ v ∈ K.vertices, B v ≠ 0 := by
    intro v hv
    rw [hB, sub_ne_zero]
    by_cases hvq : v = q
    · rw [hvq, hAq]
      exact hβ.ne
    · exact (o8 v hv hvq).ne'
  have hconn : IsConnected (K.space ∩ {x | B x = 0}) := by
    rw [hzero]
    exact K.abEC hpure A hAq hβ o8 ace
  obtain ⟨d, hd, adH, hinter⟩ := K.abED
    hdim B hK hreg hpure k9 hconn
  rw [hzero] at hd adH hinter
  exact ⟨d, hd, adH, hinter, K.abEE hpure A hqK hAq hβ o8 hd adH⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem abE2
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (A : E →ᵃ[ℝ] ℝ) {c : ℝ} (hreg : ∀ z ∈ K.vertices, A z ≠ c) :
    asa (K.space ∩ {x | A x = c}) := by
  classical
  let B : E →ᵃ[ℝ] ℝ := A - AffineMap.const ℝ E c
  have hBc (x : E) : B x = 0 ↔ A x = c := sub_eq_zero
  have bVF : ∀ z ∈ K.vertices, B z ≠ 0 :=
    fun z hz h => hreg z hz ((hBc z).mp h)
  obtain ⟨n, P, hP, hcover, hpair⟩ :=
    K.m3s B hK bVF hpure k9
  let : Finite (K.dtv B).ConnectedComponent :=
    K.m3t B hK
  apply egz n P hP _ hpair
  simpa only [hBc] using hcover
end Geometry.SimplicialComplex
end
section
open Set
namespace PoincareMT.aY.a3B
variable {E V : Type*} [Qe E]
theorem abEp
    {B : Set V} {Q : Set E} {S : Set (E × ℝ)} {r tau epsilon : ℝ}
    (hr : 0 ≤ r) (bxZ : epsilon ≤ r) (gWS : epsilon ≤ tau)
    (F : V × (ℝ × ℝ) → E × ℝ)
    (ju : ∀ p ∈ B ×ˢ (Icc (-r) r ×ˢ Icc (-r) r), (F p).2 = p.2.1)
    (awY : ∀ p ∈ B ×ˢ (Icc (-r) r ×ˢ Icc (-r) r),
      F p ∈ S ↔ p.2.2 = 0)
    (sW : S ∩ {p | p.2 ∈ Icc (-tau) tau} ⊆
      F '' (B ×ˢ (Icc (-r) r ×ˢ Icc (-r) r)))
    (rhF : ∀ v ∈ B, (F (v, (0, 0))).1 ∈ Q)
    (e : (Q ×ˢ Icc (-epsilon) epsilon : Set (E × ℝ)) ≃ₜ
      (Q ×ˢ Icc (-epsilon) epsilon))
    (a5D : ∀ p, (e p : E × ℝ).2 = (p : E × ℝ).2)
    (eyi : ∀ (p : (Q ×ˢ Icc (-epsilon) epsilon : Set (E × ℝ)))
      (v : V), v ∈ B → (p : E × ℝ).1 = (F (v, (0, 0))).1 →
        (e p : E × ℝ) = F (v, ((p : E × ℝ).2, 0))) :
    (∀ p, (e p : E × ℝ) ∈ S ↔
      (p : E × ℝ).1 ∈ (fun v => (F (v, (0, 0))).1) '' B) ∧
      S ∩ {p | p.2 ∈ Icc (-epsilon) epsilon} ⊆
        Q ×ˢ Icc (-epsilon) epsilon := by
  have hzero : (0 : ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr, hr⟩
  have kL (y : E × ℝ) (hy : y ∈ S) (hyt : y.2 ∈ Icc (-epsilon) epsilon) :
      ∃ v ∈ B, F (v, (y.2, 0)) = y := by
    have abEq : y.2 ∈ Icc (-tau) tau :=
      ⟨(neg_le_neg gWS).trans hyt.1, hyt.2.trans gWS⟩
    obtain ⟨p, hp, hpy⟩ := sW ⟨hy, abEq⟩
    have hpz : p.2.2 = 0 := (awY p hp).mp (hpy.symm ▸ hy)
    have hpt : p.2.1 = y.2 := (ju p hp).symm.trans (congrArg Prod.snd hpy)
    refine ⟨p.1, hp.1, ?_⟩
    have abEr : p = (p.1, (y.2, 0)) := Prod.ext rfl (Prod.ext hpt hpz)
    rwa [abEr] at hpy
  constructor
  · intro p
    constructor
    · intro hpS
      have htime : (e p : E × ℝ).2 ∈ Icc (-epsilon) epsilon :=
        (e p).property.2
      obtain ⟨v, hv, hve⟩ := kL (e p) hpS htime
      let q : (Q ×ˢ Icc (-epsilon) epsilon : Set (E × ℝ)) :=
        ⟨((F (v, (0, 0))).1, (p : E × ℝ).2), rhF v hv, p.property.2⟩
      have heq : e q = e p := by
        apply Subtype.ext
        rw [eyi q v hv rfl]
        change F (v, ((p : E × ℝ).2, 0)) = (e p : E × ℝ)
        simpa only [a5D p] using hve
      have hqp : q = p := e.injective heq
      refine ⟨v, hv, ?_⟩
      exact congrArg (fun x : (Q ×ˢ Icc (-epsilon) epsilon : Set (E × ℝ)) =>
        (x : E × ℝ).1) hqp
    · rintro ⟨v, hv, hvp⟩
      rw [eyi p v hv hvp.symm]
      exact (awY (v, ((p : E × ℝ).2, 0))
        ⟨hv, ⟨(neg_le_neg bxZ).trans p.property.2.1,
        p.property.2.2.trans bxZ⟩, hzero⟩).mpr rfl
  · rintro y ⟨hy, hyt⟩
    obtain ⟨v, hv, hvy⟩ := kL y hy hyt
    let p : (Q ×ˢ Icc (-epsilon) epsilon : Set (E × ℝ)) :=
      ⟨((F (v, (0, 0))).1, y.2), rhF v hv, hyt⟩
    have hep : (e p : E × ℝ) = y := (eyi p v hv rfl).trans hvy
    exact hep ▸ (e p).property
end PoincareMT.aY.a3B
end
section
open Set
namespace PoincareMT.aY
variable {X E : Type*} [Qe X] [Qa E]
structure cE5 {D S : Set X} {eps : ℝ}
    (g : S × Ico (0 : ℝ) eps → X) where
  original : Qc X (ℝ × E)
  boundary : Qc S E
  chart : Qc X (ℝ × E)
  radius : ℝ
  arn : Set E
  radius_pos : 0 < radius
  euZ : radius ≤ eps
  arn_open : IsOpen arn
  rectangle : Set.prod (Ioo (-radius) radius) arn ⊆ original.target
  abJi : boundary.source = Subtype.val ⁻¹' original.source
  knH : boundary.target = {z | (0, z) ∈ original.target}
  abJj : ∀ x : S, boundary x = (original x).2
  knF : ∀ z ∈ boundary.target,
    (boundary.symm z : X) = original.symm (0, z)
  knI : ∀ x ∈ original.source, x ∈ D ↔ (original x).1 ≤ 0
  target : chart.target = Set.prod (Ioo (-radius) radius) arn
  source : chart.source = original.symm '' Set.prod (Ico (0 : ℝ) radius) arn ∪
    {x | ∃ z ∈ arn, ∃ t : Ico (0 : ℝ) eps, (t : ℝ) < radius ∧
      g (boundary.symm z, t) = x}
  positive : ∀ p : Set.prod (Ico (0 : ℝ) radius) arn,
    chart (original.symm (p : ℝ × E)) = (p : ℝ × E)
  negative : ∀ z ∈ arn, ∀ t : Ico (0 : ℝ) eps, (t : ℝ) < radius →
    chart (g (boundary.symm z, t)) = (-(t : ℝ), z)
namespace cE5
variable {D S : Set X} {eps : ℝ} {g : S × Ico (0 : ℝ) eps → X}
  (c : cE5 (E := E) (D := D) g)
theorem knJ (p : ℝ × E) (hp : p ∈ c.chart.target) (ht : 0 ≤ p.1) :
    c.chart.symm p = c.original.symm p := by
  have hp' := c.target.subset hp
  have hpP : p ∈ Set.prod (Ico (0 : ℝ) c.radius) c.arn := ⟨⟨ht, hp'.1.2⟩, hp'.2⟩
  have hx : c.original.symm p ∈ c.chart.source := by
    rw [c.source]
    exact Or.inl (mem_image_of_mem _ hpP)
  have h := congrArg c.chart.symm (c.positive ⟨p, hpP⟩)
  rw [c.chart.left_inv hx] at h
  exact h.symm
theorem knG (p : ℝ × E) (hp : p ∈ c.chart.target) (ht : p.1 ≤ 0) :
    ∃ t : Ico (0 : ℝ) eps, (t : ℝ) = -p.1 ∧ (t : ℝ) < c.radius ∧
      c.chart.symm p = g (c.boundary.symm p.2, t) := by
  have hp' := c.target.subset hp
  let t : Ico (0 : ℝ) eps := ⟨-p.1, neg_nonneg.mpr ht, by
    linarith [hp'.1.1, c.euZ]⟩
  have htr : (t : ℝ) < c.radius := by dsimp [t]; linarith [hp'.1.1]
  have hx : g (c.boundary.symm p.2, t) ∈ c.chart.source := by
    rw [c.source]
    exact Or.inr ⟨p.2, hp'.2, t, htr, rfl⟩
  have h := congrArg c.chart.symm (c.negative p.2 hp'.2 t htr)
  rw [c.chart.left_inv hx] at h
  have anH : (-(t : ℝ), p.2) = p := by dsimp [t]; exact Prod.ext (neg_neg p.1) rfl
  rw [anH] at h
  exact ⟨t, rfl, htr, h.symm⟩
theorem side (hg : ∀ p, g p ∈ D) (x : X) (hx : x ∈ c.chart.source) :
    x ∈ D ↔ (c.chart x).1 ≤ 0 := by
  let p := c.chart x
  have hp : p ∈ c.chart.target := c.chart.map_source hx
  by_cases ht : 0 ≤ p.1
  · have bO3 := c.knJ p hp ht
    have hpB : p ∈ c.original.target := c.rectangle (c.target.subset hp)
    have hxB : x ∈ c.original.source := by
      rw [← c.chart.left_inv hx, bO3]
      exact c.original.map_target hpB
    have hval : c.original x = p := by
      rw [← c.chart.left_inv hx, bO3, c.original.right_inv hpB]
    exact (c.knI x hxB).trans (by rw [hval])
  · have ht' : p.1 ≤ 0 := (lt_of_not_ge ht).le
    obtain ⟨t, _, _, hval⟩ := c.knG p hp ht'
    have hxD : x ∈ D := by
      rw [← c.chart.left_inv hx, hval]
      exact hg _
    exact ⟨fun _ => ht', fun _ => hxD⟩
theorem m4T (hg : ∀ p, g p ∈ D) (x : X) (hx : x ∈ c.chart.source) :
    x ∈ interior D ↔ (c.chart x).1 < 0 := by
  have hi : c.chart.IsImage D {p | p.1 ≤ 0} := fun {y} hy => (c.side hg y hy).symm
  have heq : interior {p : ℝ × E | p.1 ≤ 0} = {p | p.1 < 0} := by
    change interior ((Prod.fst : ℝ × E → ℝ) ⁻¹' Iic 0) =
      (Prod.fst : ℝ × E → ℝ) ⁻¹' Iio 0
    rw [← isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst, interior_Iic]
  have h := hi.interior.apply_mem_iff hx
  rw [heq] at h
  exact h.symm
theorem rjJ (p : ℝ × E) (hp : p ∈ c.chart.target) (ht : 0 ≤ p.1) :
    c.chart.symm p ∈ c.original.source ∧ c.original (c.chart.symm p) = p := by
  have hpB : p ∈ c.original.target := c.rectangle (c.target.subset hp)
  rw [c.knJ p hp ht]
  exact ⟨c.original.map_target hpB, c.original.right_inv hpB⟩
theorem m4S : c.arn ⊆ c.boundary.target := by
  intro z hz
  rw [c.knH]
  exact c.rectangle ⟨⟨neg_lt_zero.mpr c.radius_pos, c.radius_pos⟩, hz⟩
end cE5
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "I" => Icc (-(1 / 4 : ℝ)) (1 / 4)
local notation "Io" => Ioo (-(1 / 4 : ℝ)) (1 / 4)
private theorem abLE (S : Set V2) (r : ℝ) :
    a9F.symm '' (S ×ˢ Icc (-r) r) = S ×ˢ Icc (-r) r := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq.1, by change -q.2 ∈ Icc (-r) r; constructor <;> linarith [hq.2.1, hq.2.2]⟩
  · intro hp
    refine ⟨(p.1, -p.2), ⟨hp.1, ?_⟩, ?_⟩
    · constructor <;> linarith [hp.2.1, hp.2.2]
    · change (p.1, - -p.2) = p
      simp only [neg_neg, Prod.eta]
variable {E : Type*} [Qa E] [Qd ℝ E]
theorem rjV {R D : Set E} {b : D2 ≃ₜ D}
    (P : bRe R b)
    (F : (V2 × ℝ) → E) (hF : fF F (Q2 ×ˢ I))
    (awv : InjOn F (Q2 ×ˢ I))
    (bDQ : MapsTo F (Q2 ×ˢ I) (frontier R))
    (hcenter : ∀ x ∈ Q2, F (x, 0) = P.map (x, 0))
    (hopen : IsOpen ((Subtype.val : frontier R → E) ⁻¹' (F '' (Q2 ×ˢ Io))))
    {w : ℝ} (sW : MapsTo F (Q2 ×ˢ Icc (-w) w)
      (P.map '' (D2 ×ˢ Ioo (-1 : ℝ) 1))) :
    fF (F ∘ a9F) (Q2 ×ˢ I) ∧
      InjOn (F ∘ a9F) (Q2 ×ˢ I) ∧
      MapsTo (F ∘ a9F) (Q2 ×ˢ I) (frontier R) ∧
      (∀ x ∈ Q2, (F ∘ a9F) (x, 0) = P.reflected.map (x, 0)) ∧
      IsOpen ((Subtype.val : frontier R → E) ⁻¹'
        ((F ∘ a9F) '' (Q2 ×ˢ Io))) ∧
      MapsTo (F ∘ a9F) (Q2 ×ˢ Icc (-w) w)
        (P.reflected.map '' (D2 ×ˢ Ioo (-1 : ℝ) 1)) := by
  have hPL := hF.b72 a9F.toContinuousAffineEquiv
  change fF (F ∘ a9F)
    (a9F.symm '' (Q2 ×ˢ I)) at hPL
  rw [abLE] at hPL
  have hmap : MapsTo a9F (Q2 ×ˢ I) (Q2 ×ˢ I) := by
    intro p hp
    exact ⟨hp.1, by change -p.2 ∈ I; constructor <;> linarith [hp.2.1, hp.2.2]⟩
  have himage : (F ∘ a9F) '' (Q2 ×ˢ Io) = F '' (Q2 ×ˢ Io) := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨a9F p, ⟨hp.1, ?_⟩, rfl⟩
      change -p.2 ∈ Io
      constructor <;> linarith [hp.2.1, hp.2.2]
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(p.1, -p.2), ⟨hp.1, ?_⟩, ?_⟩
      · constructor <;> linarith [hp.2.1, hp.2.2]
      · change F (p.1, - -p.2) = F p
        simp only [neg_neg, Prod.eta]
  refine ⟨hPL, ?_, fun p hp => bDQ (hmap hp), ?_, ?_, ?_⟩
  · intro p hp q hq he
    exact a9F.injective (awv (hmap hp) (hmap hq) he)
  · intro x hx
    change F (x, -(0 : ℝ)) = P.map (x, -(0 : ℝ))
    rw [neg_zero]
    exact hcenter x hx
  · rwa [himage]
  · intro p hp
    have hpr : a9F p ∈ Q2 ×ˢ Icc (-w) w :=
      ⟨hp.1, by change -p.2 ∈ Icc (-w) w; constructor <;> linarith [hp.2.1, hp.2.2]⟩
    obtain ⟨z, hz, hzF⟩ := sW hpr
    refine ⟨(z.1, -z.2), ⟨hz.1, ?_⟩, ?_⟩
    · constructor <;> linarith [hz.2.1, hz.2.2]
    · change P.map (z.1, - -z.2) = F (a9F p)
      simpa only [neg_neg, Prod.eta] using hzF
variable [FiniteDimensional ℝ E]
theorem rjX {R D : Set E} {b : D2 ≃ₜ D}
    (P : bRe R b)
    (F : (V2 × ℝ) → E) (hF : fF F (Q2 ×ˢ I))
    (awv : InjOn F (Q2 ×ˢ I))
    (bDQ : MapsTo F (Q2 ×ˢ I) (frontier R))
    (hcenter : ∀ x ∈ Q2, F (x, 0) = P.map (x, 0))
    (hopen : IsOpen ((Subtype.val : frontier R → E) ⁻¹' (F '' (Q2 ×ˢ Io))))
    {w : ℝ} (hw : 0 < w) (biW : w ≤ 1 / 4)
    (sW : MapsTo F (Q2 ×ˢ Icc (-w) w)
      (P.map '' (D2 ×ˢ Ioo (-1 : ℝ) 1))) :
    (MapsTo F (Q2 ×ˢ Icc 0 w) (P.map '' (Q2 ×ˢ Ico (0 : ℝ) 1)) ∧
      MapsTo (F ∘ a9F) (Q2 ×ˢ Icc 0 w)
        (P.reflected.map '' (Q2 ×ˢ Ico (0 : ℝ) 1))) ∨
    (MapsTo F (Q2 ×ˢ Icc 0 w) (P.reflected.map '' (Q2 ×ˢ Ico (0 : ℝ) 1)) ∧
      MapsTo (F ∘ a9F) (Q2 ×ˢ Icc 0 w)
        (P.map '' (Q2 ×ˢ Ico (0 : ℝ) 1))) := by
  obtain ⟨j, _, _, hPj, jU, hzero, ao6⟩ :=
    abLF P F hF awv bDQ hcenter hopen hw biW sW
  have wL (p : V2 × ℝ) (hp : p ∈ Q2 ×ˢ Icc (-w) w) : P.map (j (F p)) = F p :=
    hPj _ (image_mono (prod_mono Subset.rfl Ioo_subset_Icc_self) (sW hp))
  have hpos (p : V2 × ℝ) (hp : p ∈ Q2 ×ˢ Icc (-w) w)
      (ht : 0 ≤ (j (F p)).2) : F p ∈ P.map '' (Q2 ×ˢ Ico (0 : ℝ) 1) :=
    ⟨j (F p), ⟨(jU p hp).1, ht, (jU p hp).2.2⟩, wL p hp⟩
  have hneg (p : V2 × ℝ) (hp : p ∈ Q2 ×ˢ Icc (-w) w)
      (ht : (j (F p)).2 ≤ 0) : F p ∈ P.reflected.map '' (Q2 ×ˢ Ico (0 : ℝ) 1) := by
    refine ⟨((j (F p)).1, -(j (F p)).2), ⟨(jU p hp).1, ?_⟩, ?_⟩
    · constructor <;> linarith [(jU p hp).2.1]
    · change P.map ((j (F p)).1, - -(j (F p)).2) = F p
      simpa only [neg_neg, Prod.eta] using wL p hp
  have aeB (p : V2 × ℝ) (hp : p ∈ Q2 ×ˢ Icc 0 w) :
      p ∈ Q2 ×ˢ Icc (-w) w := ⟨hp.1, by linarith [hp.2.1], hp.2.2⟩
  have aec (p : V2 × ℝ) (hp : p ∈ Q2 ×ˢ Icc 0 w) :
      a9F p ∈ Q2 ×ˢ Icc (-w) w :=
    ⟨hp.1, by change -p.2 ∈ Icc (-w) w; constructor <;> linarith [hp.2.1, hp.2.2]⟩
  have hz (p : V2 × ℝ) (hp : p.1 ∈ Q2) (ht : p.2 = 0) : (j (F p)).2 = 0 := by
    have he : p = (p.1, (0 : ℝ)) := Prod.ext rfl ht
    rw [he, hzero p.1 hp]
  rcases ao6 with ⟨hp, hn⟩ | ⟨hp, hn⟩
  · refine Or.inl ⟨?_, ?_⟩
    · intro p h
      apply hpos p (aeB p h)
      by_cases ht : p.2 = 0
      · exact (hz p h.1 ht).ge
      · exact (hp p ⟨h.1, lt_of_le_of_ne h.2.1 (Ne.symm ht), h.2.2⟩).le
    · intro p h
      apply hneg (a9F p) (aec p h)
      by_cases ht : p.2 = 0
      · exact (hz (a9F p) h.1 (by change -p.2 = 0; rw [ht, neg_zero])).le
      · apply (hn (a9F p) _).le
        have hp0 : 0 < p.2 := lt_of_le_of_ne h.2.1 (Ne.symm ht)
        exact ⟨h.1, by change -w ≤ -p.2 ∧ -p.2 < 0; constructor <;> linarith [h.2.1, h.2.2]⟩
  · refine Or.inr ⟨?_, ?_⟩
    · intro p h
      apply hneg p (aeB p h)
      by_cases ht : p.2 = 0
      · exact (hz p h.1 ht).le
      · exact (hp p ⟨h.1, lt_of_le_of_ne h.2.1 (Ne.symm ht), h.2.2⟩).le
    · intro p h
      apply hpos (a9F p) (aec p h)
      by_cases ht : p.2 = 0
      · exact (hz (a9F p) h.1 (by change -p.2 = 0; rw [ht, neg_zero])).ge
      · apply (hn (a9F p) _).le
        have hp0 : 0 < p.2 := lt_of_le_of_ne h.2.1 (Ne.symm ht)
        exact ⟨h.1, by change -w ≤ -p.2 ∧ -p.2 < 0; constructor <;> linarith [h.2.1, h.2.2]⟩
end PoincareMT.aY.afP
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M38
noncomputable def a02 (z : e8) : cZ :=
  (1 + z.2) • z.1.val
theorem mzV :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ a02 := by
  let : Fact (Module.finrank ℝ cZ = 2 + 1) := ⟨by simp [cZ]⟩
  have hrad : ContDiff ℝ ∞ (fun s : ℝ => 1 + s) := contDiff_const.add contDiff_id
  have hcoe : ContMDiff (𝓡 2) (𝓡 3) ∞ (fun z : aZ => z.val) :=
    contMDiff_coe_sphere
  exact (hrad.contMDiff.comp contMDiff_snd).smul (hcoe.comp contMDiff_fst)
theorem kah (x : cZ) :
    a02 (bud x) = x := by
  change (1 + (‖x‖ - 1)) • (aAq x).val = x
  rw [show 1 + (‖x‖ - 1) = ‖x‖ by ring, cLi]
theorem gPL {z : e8}
    (hz : z ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) :
    bud (a02 z) = z := by
  have hpos : 0 < 1 + z.2 := by linarith [hz.2.1]
  apply Prod.ext
  · exact efF z.1 hpos
  · change ‖(1 + z.2) • z.1.val‖ - 1 = z.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
      show ‖z.1.val‖ = 1 by simp, mul_one]
    ring
theorem f4R {x : cZ} (hx : 1 < ‖x‖ ∧ ‖x‖ < 2) :
    bud x ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨Set.mem_univ _, ?_, ?_⟩ <;> dsimp [bud] <;> linarith [hx.1, hx.2]
theorem eA5 {z : e8}
    (hz : z ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) :
    1 < ‖a02 z‖ ∧ ‖a02 z‖ < 2 := by
  have hpos : 0 < 1 + z.2 := by linarith [hz.2.1]
  simp only [a02, norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
    show ‖z.1.val‖ = 1 by simp, mul_one]
  constructor <;> linarith [hz.2.1, hz.2.2]
theorem coB :
    (Set.univ : Set aZ) ×ˢ Set.Ioo (0 : ℝ) 1 ⊆
      Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 :=
  fun _ hz => ⟨hz.1, neg_one_lt_zero.trans hz.2.1, hz.2.2⟩
namespace auV
variable {F : kW.{u}} {T : ℝ} {hT : T ∈ F.lG}
  [Nonempty (F.slice T).carrier] {i : Fin (F.event T hT).w6}
  (P : auV F T hT i)
theorem qI6 :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (P.collar ∘ bud)
      {x : cZ | 1 < ‖x‖ ∧ ‖x‖ < 2} := by
  apply (fr5 F T hT i P.anr P.bQE P.ccL).comp
    (mzU.mono ?_) ?_
  · intro x hx
    exact norm_pos_iff.mp (zero_lt_one.trans hx.1)
  · exact fun x hx => coB (f4R hx)
theorem qI7 :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (a02 ∘ P.cwa)
      (P.collar '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1)) :=
  mzV.comp_contMDiffOn
    ((iKy F T hT i P.anr P.bQE P.ccL).mono
      (Set.image_mono coB))
noncomputable def eZS :
    Qc cZ (F.slice (F.event T hT).kQ).carrier where
  toFun := P.collar ∘ bud
  invFun := a02 ∘ P.cwa
  source := {x | 1 < ‖x‖ ∧ ‖x‖ < 2}
  target := P.collar '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1)
  map_source' := fun x hx => Set.mem_image_of_mem P.collar (f4R hx)
  map_target' := by
    rintro y ⟨z, hz, rfl⟩
    change 1 < ‖a02 (P.cwa (P.collar z))‖ ∧
      ‖a02 (P.cwa (P.collar z))‖ < 2
    have hinv : P.cwa (P.collar z) = z := P.b7v.left_inv (coB hz)
    rw [hinv]
    exact eA5 hz
  left_inv' := by
    intro x hx
    change a02 (P.cwa (P.collar (bud x))) = x
    have hinv : P.cwa (P.collar (bud x)) = bud x :=
      P.b7v.left_inv (coB (f4R hx))
    rw [hinv, kah]
  right_inv' := by
    rintro y ⟨z, hz, rfl⟩
    change P.collar (bud (a02 (P.cwa (P.collar z)))) =
      P.collar z
    have hinv : P.cwa (P.collar z) = z := P.b7v.left_inv (coB hz)
    rw [hinv, gPL hz]
  continuousOn_toFun := P.qI6.continuousOn
  continuousOn_invFun := P.qI7.continuousOn
  open_source := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  open_target := P.iKz (isOpen_univ.prod isOpen_Ioo) coB
theorem gPY :
    P.eZS.target ⊆ (F.event T hT).acuᶜ :=
  fun _ hx => Set.disjoint_left.mp P.mAk hx
end auV
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
noncomputable def mBA : Set (F.slice (F.event T hT).kQ).carrier :=
  ⋃ i, (P i).collar '' (Set.univ ×ˢ Set.Ioo (-1 / 2 : ℝ) (1 / 2))
theorem aafA : IsOpen (mBA F T hT P) := by
  apply isOpen_iUnion
  intro i
  apply (P i).iKz (isOpen_univ.prod isOpen_Ioo)
  intro z hz
  exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
noncomputable def f5l : Set (F.slice (F.event T hT).kQ).carrier :=
  (interior (F.event T hT).acu)ᶜ \ mBA F T hT P
theorem aafv : Qg (f5l F T hT P) := by
  have ht := gPG F hT (F.event T hT).ayz
    (F.event T hT).ag9.le
  letI : CompactSpace (F.slice (F.event T hT).kQ).carrier :=
    isCompact_univ_iff.mp (F.aLV _ ht)
  exact (isOpen_interior.isClosed_compl.inter
    (aafA F T hT P).isClosed_compl).isCompact
theorem aafw :
    f5l F T hT P ⊆ (F.event T hT).acuᶜ := by
  intro x hx ana
  have cW : x ∈ frontier (F.event T hT).acu := by
    rw [(F.event T hT).bq8.isClosed.frontier_eq]
    exact ⟨ana, hx.1⟩
  rw [(F.event T hT).bm0] at cW
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp cW
  rw [← (P i).eA4] at hi
  obtain ⟨⟨z, s⟩, ⟨_, hs⟩, hmap⟩ := hi
  have hs0 : s = 0 := hs
  subst s
  apply hx.2
  exact Set.mem_iUnion.mpr ⟨i, (z, 0), ⟨Set.mem_univ _, by norm_num⟩, hmap⟩
theorem aafx {x : (F.slice (F.event T hT).kQ).carrier}
    (hx : x ∈ (F.event T hT).acuᶜ)
    (hnot : x ∉ f5l F T hT P) :
    ∃ i, ∃ z : aZ, ∃ s ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (P i).collar (z, s) = x := by
  have hW : x ∈ mBA F T hT P := by
    by_contra hW
    exact hnot ⟨fun h => hx (interior_subset h), hW⟩
  obtain ⟨i, ⟨z, s⟩, ⟨_, hs⟩, hmap⟩ := Set.mem_iUnion.mp hW
  have hpos : 0 < s := by
    rcases lt_trichotomy s 0 with hneg | hzero | hpos
    · exfalso
      apply hx
      rw [← hmap]
      apply interior_subset
      exact (P i).eZE ⟨(z, s),
        ⟨Set.mem_univ _, by linarith [hs.1], hneg⟩, rfl⟩
    · exfalso
      apply hx
      rw [← hmap, hzero]
      exact qJe F T hT i (P i).radius_pos
        (P i).width (P i).fsk z
    · exact hpos
  exact ⟨i, z, s, ⟨hpos, hs.2⟩, hmap⟩
end PoincareMT.M38
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.M38
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
def kal :
    Diffeomorph CylModel CylModel e8 e8 ∞ where
  toEquiv := (Equiv.refl aZ).prodCongr (Equiv.neg ℝ)
  contMDiff_toFun := contMDiff_fst.prodMk contMDiff_snd.neg
  contMDiff_invFun := contMDiff_fst.prodMk contMDiff_snd.neg
variable {Q : Type*} [Qe Q] [ChartedSpace cZ Q]
  (C : bhy Q)
noncomputable def aaeO : bhy Q := by
  let r := kal
  have hr {z : e8} (hz : z ∈ univ ×ˢ Ioo (-1 : ℝ) 1) :
      r z ∈ univ ×ˢ Ioo (-1 : ℝ) 1 := by
    change (z.1, -z.2) ∈ univ ×ˢ Ioo (-1 : ℝ) 1
    exact ⟨mem_univ _, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  have hi : (C.collar ∘ r) '' (univ ×ˢ Ioo (-1 : ℝ) 1) =
      C.collar '' (univ ×ˢ Ioo (-1 : ℝ) 1) := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨r z, hr hz, rfl⟩
    · rintro _ ⟨⟨z, s⟩, hz, rfl⟩
      refine ⟨(z, -s), hr hz, ?_⟩
      change C.collar (z, - -s) = C.collar (z, s)
      rw [neg_neg]
  refine {
    compact := C.compact
    connected := C.connected
    sphere := C.sphere
    ayh := C.aGn
    aGn := C.ayh
    bC6 := C.bAM
    bAM := C.bC6
    disjoint := C.disjoint.symm
    bTw := by simpa only [union_comm] using C.bTw
    cover := by simpa only [union_comm C.ayh C.aGn] using C.cover
    cI9 := C.dDd
    dDd := C.cI9
    cJa := C.fSg
    fSg := C.cJa
    collar := C.collar ∘ r
    dSY := ?_
    dck := fun _ hz _ hw h =>
      r.injective (C.dck (hr hz) (hr hw) h)
    bMk := hi.symm ▸ C.bMk
    c1S := ?_
    dSZ := ?_
    do5 := ?_ }
  · intro z
    exact (r.isLocalDiffeomorph z.val).comp (𝓡 3) Q
      (C.dSY ⟨r z.val, hr z.property⟩)
  · rw [← C.c1S]
    apply image_congr
    rintro ⟨z, s⟩ ⟨_, hs⟩
    have hs0 : s = 0 := hs
    subst s
    change C.collar (z, -(0 : ℝ)) = C.collar (z, 0)
    rw [neg_zero]
  · rintro _ ⟨⟨z, s⟩, ⟨_, hs⟩, rfl⟩
    exact C.do5 ⟨(z, -s),
      ⟨mem_univ _, by constructor <;> linarith [hs.1, hs.2]⟩, rfl⟩
  · rintro _ ⟨⟨z, s⟩, ⟨_, hs⟩, rfl⟩
    exact C.dSZ ⟨(z, -s),
      ⟨mem_univ _, by constructor <;> linarith [hs.1, hs.2]⟩, rfl⟩
end PoincareMT.M38
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier]
theorem aadp :
    (F.event T hT).abT.map '' frontier (F.event T hT).acu =
      ⋃ i, frontier ((F.event T hT).caps i).carrier := by
  rw [(F.event T hT).bm0, Set.image_iUnion]
  congr 1
  funext i
  exact (F.event T hT).cJp i
theorem aadq :
    (F.event T hT).at5 ∩ (⋃ i, ((F.event T hT).caps i).carrier) =
      ⋃ i, frontier ((F.event T hT).caps i).carrier := by
  rw [Set.inter_iUnion]
  congr 1
  funext i
  exact (F.event T hT).bTK i
theorem mA8 :
    (F.event T hT).at5 \ (⋃ i, frontier ((F.event T hT).caps i).carrier) =
      (⋃ i, ((F.event T hT).caps i).carrier)ᶜ := by
  rw [← aadq]
  ext y
  constructor
  · rintro ⟨hy, hnot⟩ hcap
    exact hnot ⟨hy, hcap⟩
  · intro hnot
    have hy : y ∈ (F.event T hT).at5 ∪ (⋃ i, ((F.event T hT).caps i).carrier) := by
      rw [(F.event T hT).b13]
      exact Set.mem_univ _
    exact ⟨hy.resolve_right hnot, fun h => hnot h.2⟩
theorem kaX :
    (F.event T hT).abT.map '' interior (F.event T hT).acu =
      (⋃ i, ((F.event T hT).caps i).carrier)ᶜ := by
  rw [← self_sdiff_frontier (F.event T hT).acu,
    (F.event T hT).abT.tA.injOn.image_sdiff_subset
      (F.event T hT).bq8.isClosed.frontier_subset,
    (F.event T hT).abT.aoi, aadp,
    mA8]
theorem qH6 :
    (F.event T hT).abT.inverse '' (⋃ i, ((F.event T hT).caps i).carrier)ᶜ =
      interior (F.event T hT).acu := by
  rw [← kaX]
  exact (F.event T hT).abT.tA.image_image' interior_subset
noncomputable def gP9 :
    ak4 (F.slice (F.event T hT).kQ) (F.slice T)
      (interior (F.event T hT).acu)
      ((⋃ i, ((F.event T hT).caps i).carrier)ᶜ) where
  map := (F.event T hT).abT.map
  inverse := (F.event T hT).abT.inverse
  aoi := kaX F T hT
  axZ := qH6 F T hT
  tA := (F.event T hT).abT.tA.mono interior_subset
  z7 := by
    intro y hy
    apply (F.event T hT).abT.z7
    rw [← mA8] at hy
    exact hy.1
  agA := (F.event T hT).abT.agA.mono interior_subset
  yF := (F.event T hT).abT.yF.mono (by
    intro y hy
    rw [← mA8] at hy
    exact hy.1)
end PoincareMT.M38
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Topology.czc
open PoincareMT.aOe
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {M : Type*} [Qe M]
  [ChartedSpace (Qb ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
private theorem zYw (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    decide (a * b < 0) = (decide (a < 0) ^^ decide (b < 0)) := by
  rcases lt_or_gt_of_ne ha with ha | ha <;>
    rcases lt_or_gt_of_ne hb with hb | hb
  · simp [ha, hb, not_lt_of_gt (mul_pos_of_neg_of_neg ha hb)]
  · simp [ha, not_lt_of_gt hb, mul_neg_of_neg_of_pos ha hb]
  · simp [not_lt_of_gt ha, hb, mul_neg_of_pos_of_neg ha hb]
  · simp [not_lt_of_gt ha, not_lt_of_gt hb, not_lt_of_gt (mul_pos ha hb)]
private theorem j8Q
    {A : Qb ℝ (Fin 3) →L[ℝ] Qb ℝ (Fin 3)}
    (hA : A.IsInvertible) : A.det ≠ 0 := by
  obtain ⟨e, rfl⟩ := hA
  exact e.toLinearEquiv.isUnit_det'.ne_zero
def j8R (q : ℝ → M)
    (P : ℝ → Qb ℝ (Fin 3) →L[ℝ] Qb ℝ (Fin 3))
    (t : ℝ) : TotalSpace M := ⟨q t, decide ((P t).det < 0)⟩
@[simp] theorem afvV (q : ℝ → M)
    (P : ℝ → Qb ℝ (Fin 3) →L[ℝ] Qb ℝ (Fin 3))
    (t : ℝ) : proj M (j8R q P t) = q t := rfl
theorem qAQ (q : ℝ → M)
    (P : ℝ → Qb ℝ (Fin 3) →L[ℝ] Qb ℝ (Fin 3))
    (i : atlas (Qb ℝ (Fin 3)) M) {t : ℝ}
    (ht : q t ∈ i.1.source) (hi : (P t).IsInvertible) :
    ((core M).localTriv i (j8R q P t)).2 =
      decide (((mfderiv (𝓡 3) (𝓡 3) i.1 (q t)).comp (P t)).det < 0) := by
  classical
  change (decide ((P t).det < 0) ^^
    decide (coy M ((core M).indexAt (q t)) i (q t) < 0)) = _
  have hd := iJH M ((core M).indexAt (q t)) i (q t)
    ⟨(core M).mem_baseSet_at _, ht⟩
  rw [zYl M i (q t) ht] at hd ⊢
  have hcomp : ((mfderiv (𝓡 3) (𝓡 3) i.1 (q t)).comp (P t)).det =
      (mfderiv (𝓡 3) (𝓡 3) i.1 (q t)).det * (P t).det := LinearMap.det_comp _ _
  rw [hcomp]
  rw [zYw _ _ hd (j8Q hi), Bool.xor_comm]
theorem zYx {q : ℝ → M} {I : Set ℝ}
    {P : ℝ → Qb ℝ (Fin 3) →L[ℝ] Qb ℝ (Fin 3)}
    (hq : Qf q I)
    (hi : ∀ t ∈ I, (P t).IsInvertible)
    (hP : ∀ t ∈ I, ∀ u,
      ContDiffAt ℝ ∞ (af5 q (q t) (fun s => P s u)) t) :
    Qf (j8R q P) I := by
  intro t ht
  apply (FiberBundle.continuousWithinAt_totalSpace Bool (j8R q P)).2
  refine ⟨hq t ht, ?_⟩
  let i := (core M).indexAt (q t)
  let Q := fun s => (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) (q t)) (q s)).comp (P s)
  have hQ : ContDiffAt ℝ ∞ Q t := eJD (hP t ht)
  have hQt : Q t = P t := by
    dsimp only [Q]
    rw [mfderiv_extChartAt_self, ContinuousLinearMap.id_comp]
  have hd : ContinuousAt (fun s => (Q s).det) t :=
    ContinuousLinearMap.continuous_det.continuousAt.comp hQ.continuousAt
  have b5n : (Q t).det ≠ 0 := by rw [hQt]; exact j8Q (hi t ht)
  have hc : ContinuousAt (fun s => decide ((Q s).det < 0)) t := by
    rcases lt_or_gt_of_ne b5n with hneg | hpos
    · apply (continuousAt_const (y := true)).congr_of_eventuallyEq
      filter_upwards [hd.eventually_lt_const hneg] with s hs
      simp [hs]
    · apply (continuousAt_const (y := false)).congr_of_eventuallyEq
      filter_upwards [hd.eventually_const_lt hpos] with s hs
      simp [not_lt_of_gt hs]
  apply hc.continuousWithinAt.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin, (hq t ht).eventually
      ((core M).isOpen_baseSet i |>.mem_nhds ((core M).mem_baseSet_at (q t)))] with s hs hsrc
    exact qAQ q P i hsrc (hi s hs)
  · exact qAQ q P i ((core M).mem_baseSet_at (q t)) (hi t ht)
theorem zYy {p q : TotalSpace M} (h : proj M p = proj M q) :
    p = q ∨ p = flip M q := by
  rcases p with ⟨x, b⟩
  rcases q with ⟨y, c⟩
  change x = y at h
  subst y
  cases b <;> cases c <;> simp [flip]
theorem zYz {c d : ℝ → TotalSpace M} {a b : ℝ}
    (hab : a ≤ b) (hc : Qf c (Icc a b)) (hd : Qf d (Icc a b))
    (r8 : ∀ t ∈ Icc a b, proj M (d t) = proj M (c t))
    (j6 : c b = flip M (c a)) : d b = flip M (d a) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  rcases zYy (r8 a ha) with aap | aCw
  · have he := (isCoveringMap M).eqOn_of_comp_eqOn isPreconnected_Icc hd hc r8 ha aap
    rw [he hb, he ha, j6]
  · have he := (isCoveringMap M).eqOn_of_comp_eqOn isPreconnected_Icc hd
      ((gO8 M).comp_continuousOn hc) r8 ha aCw
    simp only [he hb, he ha, Function.comp_apply, j6, flip_flip]
theorem zYA
    {q : ℝ → M} {c : ℝ → TotalSpace M} {a b : ℝ}
    {P : ℝ → Qb ℝ (Fin 3) →L[ℝ] Qb ℝ (Fin 3)}
    (hab : a ≤ b) (hc : Qf c (Icc a b))
    (r8 : ∀ t ∈ Icc a b, proj M (c t) = q t)
    (j6 : c b = flip M (c a))
    (hq : Qf q (Icc a b))
    (hi : ∀ t ∈ Icc a b, (P t).IsInvertible)
    (hP : ∀ t ∈ Icc a b, ∀ u,
      ContDiffAt ℝ ∞ (af5 q (q t) (fun s => P s u)) t) :
    ((P b).inverse.comp (P a)).det < 0 := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have he := zYz hab hc (zYx hq hi hP)
    (fun t ht => (r8 t ht).symm) j6
  have hs : decide ((P b).det < 0) = !decide ((P a).det < 0) :=
    congrArg (fun p : TotalSpace M => p.2) he
  have hmul : (P b).inverse.det * (P b).det = 1 := by
    have heq : (P b).inverse.comp (P b) = ContinuousLinearMap.id ℝ _ := by
      apply ContinuousLinearMap.ext
      intro v
      exact (hi b hb).inverse_apply_self v
    have hh := congrArg ContinuousLinearMap.det heq
    change LinearMap.det ((P b).inverse.toLinearMap.comp (P b).toLinearMap) = _ at hh
    simpa only [LinearMap.det_comp, ContinuousLinearMap.det, ContinuousLinearMap.coe_id,
      LinearMap.det_id] using hh
  have hcomp : ((P b).inverse.comp (P a)).det = (P b).inverse.det * (P a).det :=
    LinearMap.det_comp _ _
  rw [hcomp]
  rcases lt_or_gt_of_ne (j8Q (hi a ha)) with hna | hpa <;>
    rcases lt_or_gt_of_ne (j8Q (hi b hb)) with hnb | hpb
  · simp [hna, hnb] at hs
  · exact mul_neg_of_pos_of_neg (by nlinarith [hmul]) hna
  · exact mul_neg_of_neg_of_pos (by nlinarith [hmul]) hpa
  · simp [not_lt_of_gt hpa, not_lt_of_gt hpb] at hs
theorem tt9 :
    letI := chartedSpace M
    letI := isManifold M
    ∀ {c : ℝ → TotalSpace M} {a b : ℝ}
      {P : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)},
      a ≤ b →
      (∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ c t) →
      c b = flip M (c a) →
      (∀ t ∈ Icc a b, (P t).IsInvertible) →
      (∀ t ∈ Icc a b, ∀ u,
        ContDiffAt ℝ ∞ (af5 c (c t) (fun s => P s u)) t) →
      LinearMap.det (((P b).inverse.comp
        ((mfderiv (𝓡 3) (𝓡 3) (flip M) (c a)).comp (P a))).toLinearMap) < 0 := by
  let := chartedSpace M
  let := isManifold M
  intro c a b P hab hc j6 hi hP
  rw [zYv]
  change ((P b).inverse.comp ((ContinuousLinearMap.id ℝ _).comp (P a))).det < 0
  rw [ContinuousLinearMap.id_comp]
  apply zYA hab
    (fun t ht => (hc t ht).continuousAt.continuousWithinAt) (fun _ _ => rfl) j6
    ((isCoveringMap M).continuous.comp_continuousOn
      (fun t ht => (hc t ht).continuousAt.continuousWithinAt)) hi
  intro t ht u
  apply (hP t ht u).congr_of_eventuallyEq
  filter_upwards [(hc t ht).continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := 𝓡 3) (c t)).mem_nhds (mem_extChartAt_source _))]
    with s hs
  exact congrArg (fun L => L (P s u)) (zYu M (c t) (c s)
    (by simpa only [mem_preimage, extChartAt_source] using hs))
end Poincare.Topology.czc
end
end
section
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface.afO
universe u
variable {M : Type u} [Qe M] [T2Space M]
  [ChartedSpace (Qb ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  (D : afO (M := M))
  (chart : D.regions → D.centers) (cut : D.ajr → Bool → ℝ)
  (S : ∀ p : D.aoB,
    D.aGE p.1.2 p.1.1
      (chartAt (Qb ℝ (Fin 2)) (chart p.1.1 : M)).symm
      (cut p.1.2 false) (1 - cut p.1.2 true))
  {aWZ aVw : D.aoB → Qb ℝ (Fin 2)}
  (K : ∀ p, (S p).aPD (aWZ p) (aVw p)) {δ r : ℝ}
  (B : ∀ p i, ((S p).piece i).azF ((K p).atz i) δ r r)
  {P : ∀ p : D.vertices, aeO D.radius (p : M)}
  (region : D.vertices → Bool × Bool → D.regions)
  (caps : ∀ p, aeO.aqm (P p)
    (fun i => (chart (region p i) : M)))
  (L : ∀ p, D.aNz P region (fun R => (chart R : M)) caps p.1.2 p.1.1
    ((S p).piece (S p).asn) false (cut p.1.2 false))
  (T : ∀ p, D.aNz P region (fun R => (chart R : M)) caps p.1.2 p.1.1
    ((S p).piece (S p).asR) true (cut p.1.2 true))
include L T
theorem adJJ
    (aQl : ∀ p i, (B p i).faces.carrier ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ p.1.1))
    (adJ : ∀ p i, ((caps p).face i).carrier ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i)))
    {N : Set M} (hN : IsOpen N) (aeu : (D.vertices : Set M) ⊆ N)
    (hcover : N ⊆ ⋃ p, ⋃ i, ((caps p).face i).carrier)
    (R : D.regions) {J : Set M} (hJ : IsClosed J)
    (hJK : Disjoint J (acU D.centers D.radius))
    (cW : frontier (D.aZu chart cut S K B caps region R) ⊆
      acU D.centers D.radius ∪ J)
    {q : M} (hq : q ∈ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ R) ∩
        acU D.centers D.radius) :
    ∃ W : Set M, IsOpen W ∧ q ∈ W ∧ W ∩ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ R) ⊆
        D.aZu chart cut S K B caps region R := by
  classical
  by_cases hv : q ∈ D.vertices
  · refine ⟨N, hN, aeu hv, ?_⟩
    exact (D.r1U caps region adJ hN hcover R).trans
      subset_union_left
  have fq := hq.2
  rw [← D.cGI] at fq
  obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.mp fq
  have ht0 : t ≠ 0 := by
    intro h
    exact hv (h ▸ (D.g2D e).1)
  have ht1 : t ≠ 1 := by
    intro h
    exact hv (h ▸ (D.g2D e).2)
  exact D.adOo e R
    ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
    (D.nw0 chart cut S K B caps region R).isClosed
    (D.adPJ chart cut S K B caps region R)
    (D.r1X chart cut S K B caps region aQl adJ R)
    (D.adPW chart cut S K B
      region caps L T R hq) hJ
    (fun h => disjoint_left.mp hJK h hq.2) cW
end PoincareMT.Topology.Surface.afO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface.afO
universe u
variable {M : Type u} [Qe M] [T2Space M]
  [ChartedSpace (Qb ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  {D : afO (M := M)}
namespace aNz
variable
  {P : ∀ p : D.vertices, aeO D.radius (p : M)}
  {region : D.vertices → Bool × Bool → D.regions} {chart : D.regions → M}
  {B : ∀ p, aeO.aqm (P p)
    (fun s => chart (region p s))}
  {e : D.ajr} {R : D.regions} {a b trim : ℝ} {terminal : Bool}
  {g : D.aE6 e R (chartAt (Qb ℝ (Fin 2)) (chart R)).symm a b}
  (E : D.aNz P region chart B e R g terminal trim)
def be8 (r : ℝ) : Set M :=
  (fun u : ℝ => (chartAt (Qb ℝ (Fin 2)) (chart R)).symm
    (chartAt (Qb ℝ (Fin 2)) (chart R) (D.ahk e terminal trim) +
      u • E.direction)) '' Icc (0 : ℝ) r
theorem hoO {r : ℝ} (hr : r ≤ 1) :
    E.be8 r ⊆ ((B (D.afi e terminal)).face E.ab0).carrier := by
  rintro q ⟨u, hu, rfl⟩
  dsimp only
  rw [E.ckL]
  apply ((B (D.afi e terminal)).face E.ab0).aoL.frontier_subset
  apply ((B (D.afi e terminal)).face E.ab0).aPE 0
  refine ⟨if E.aZt = 1 then 1 - u else u, ?_, rfl⟩
  split_ifs <;> constructor <;> linarith [hu.1, hu.2]
theorem r4m {r : ℝ} (hr : r ≤ 1) :
    E.be8 r ⊆ D.aYG B region R := by
  intro q hq
  exact mem_iUnion.mpr
    ⟨⟨(D.afi e terminal, E.ab0), E.ab0_region⟩,
      E.hoO hr hq⟩
end aNz
namespace aE6.azF
variable
  {P : ∀ p : D.vertices, aeO D.radius (p : M)}
  {region : D.vertices → Bool × Bool → D.regions} {chart : D.regions → M}
  {B : ∀ p, aeO.aqm (P p)
    (fun s => chart (region p s))}
  {e : D.ajr} {R : D.regions} {a b δ ra rb ua wa ub wb : ℝ}
  {g : D.aE6 e R (chartAt (Qb ℝ (Fin 2)) (chart R)).symm a b}
  {Q : Poincare.Topology.Plane.Curves.aF9 g.lower
    (g.parameter a) (g.parameter b) ua wa ub wb}
  (F : g.azF Q δ ra rb)
omit [T2Space M] in
theorem kQW : F.faces.akV ⊆ F.faces.carrier := by
  intro q hq
  rw [← F.faces.cGN] at hq
  obtain ⟨z, hz, rfl⟩ := hq
  dsimp only
  rw [F.bLe, F.c8o]
  exact ⟨(0, z), ⟨by simp, hz⟩, rfl⟩
omit [T2Space M] in
theorem ho5 : F.faces.ajW ⊆ F.faces.carrier := by
  intro q hq
  rw [← F.faces.cyZ] at hq
  obtain ⟨z, hz, rfl⟩ := hq
  dsimp only
  rw [F.bLe, F.c8o]
  exact ⟨(1, z), ⟨by simp, hz⟩, rfl⟩
omit [T2Space M] in
theorem r4f
    (kO : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z : ℝ, |z| < δ →
      Q.coordinates g.parameter.open_target g.a9X (t, z) ∉
        D.cjP region chart B R g.frame) :
    F.faces.carrier ∩ D.aYG B region R ⊆ F.faces.akV ∪ F.faces.ajW := by
  rintro q ⟨hq, bpi⟩
  rw [F.c8o] at hq
  obtain ⟨⟨t, z⟩, ⟨ht, hz, ju⟩, rfl⟩ := hq
  by_cases ht0 : t = 0
  · subst t
    left
    rw [← F.faces.cGN]
    exact ⟨z, ⟨hz, ju⟩, F.bLe (0, z)⟩
  by_cases ht1 : t = 1
  · subst t
    right
    rw [← F.faces.cyZ]
    exact ⟨z, ⟨hz, ju⟩, F.bLe (1, z)⟩
  have htopen : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
  have hzδ : |z| < δ := by
    rw [abs_of_nonneg hz]
    exact ju.trans_lt (F.cxD ht).2
  apply False.elim
  apply kO t htopen z hzδ
  let c := chartAt (Qb ℝ (Fin 2)) (chart R)
  have hsource := (F.hp6 ⟨ht, hz, ju⟩).2
  change g.frame.symm (Q.coordinates g.parameter.open_target g.a9X (t, z)) ∈ c.target at hsource
  have heq : c (g.strip Q (t, z)) =
      g.frame.symm (Q.coordinates g.parameter.open_target g.a9X (t, z)) := c.right_inv hsource
  refine ⟨c (g.strip Q (t, z)), ⟨g.strip Q (t, z), bpi, rfl⟩, ?_⟩
  rw [heq, g.frame.apply_symm_apply]
end aE6.azF
section adO3
variable
  (P : ∀ p : D.vertices, aeO D.radius (p : M))
  (region : D.vertices → Bool × Bool → D.regions) (chart : D.regions → M)
  (B : ∀ p, aeO.aqm (P p)
    (fun s => chart (region p s)))
  (hdisjoint : ∀ p q, p ≠ q → Disjoint (P p).carrier (P q).carrier)
  (hlocal : ∀ p q, q ∈ (P p).carrier →
    (q ∈ acU D.centers D.radius ↔ q ∈ (P p).circles))
  (cut : D.ajr → Bool → ℝ)
  (j8 : ∀ a b, cut a b ∈ Ioo (0 : ℝ) (1 / 3))
  (hmatch : ∀ a b, ∃ d : Bool × Bool,
    (P (D.afi a b)).bKy d (B (D.afi a b)).scale =
      D.ahk a b '' Icc 0 (cut a b))
include hdisjoint hlocal j8 hmatch
theorem adO4 (e : D.ajr) (R : D.regions)
    {t : ℝ} (ht : t ∈ Ioo (cut e false) (1 - cut e true))
    (lC : (D.edge e.1 e.2).map t ∈
      (chartAt (Qb ℝ (Fin 2)) (chart R)).source)
    (d : Qb ℝ (Fin 2)) :
    ∃ ε > 0, ∀ u ∈ Icc (0 : ℝ) ε,
      chartAt (Qb ℝ (Fin 2)) (chart R) ((D.edge e.1 e.2).map t) + u • d ∈
        (chartAt (Qb ℝ (Fin 2)) (chart R)).target ∧
      (chartAt (Qb ℝ (Fin 2)) (chart R)).symm
        (chartAt (Qb ℝ (Fin 2)) (chart R) ((D.edge e.1 e.2).map t) + u • d) ∉
          D.aYG B region R := by
  let c := chartAt (Qb ℝ (Fin 2)) (chart R)
  let f : ℝ → Qb ℝ (Fin 2) := fun u => c ((D.edge e.1 e.2).map t) + u • d
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hf0 : f 0 ∈ c.target := by simpa [f] using c.map_source lC
  have hnot : (D.edge e.1 e.2).map t ∉ D.aYG B region R := by
    intro hq
    exact disjoint_left.mp
      (D.kAi P B hdisjoint hlocal cut j8 hmatch e)
      (D.nxN B region R hq) ⟨t, ht, rfl⟩
  have hzero : c.symm (f 0) = (D.edge e.1 e.2).map t := by
    simpa [f] using c.left_inv lC
  have abf : ContinuousAt (c.symm ∘ f) 0 :=
    (c.symm.continuousAt hf0).comp hf.continuousAt
  have hsource : ∀ᶠ u in 𝓝 (0 : ℝ), f u ∈ c.target :=
    hf.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds hf0)
  have kO : ∀ᶠ u in 𝓝 (0 : ℝ), c.symm (f u) ∉ D.aYG B region R :=
    abf.preimage_mem_nhds ((D.r4n B region R).isOpen_compl.mem_nhds
      (show (c.symm ∘ f) 0 ∉ D.aYG B region R by simpa [hzero] using hnot))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (hsource.and kO)
  refine ⟨ρ / 2, half_pos hρ, fun u hu => hball ?_⟩
  simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hu.1] using
    hu.2.trans_lt (half_lt_self hρ)
namespace aGE
variable {e : D.ajr} {R : D.regions}
  {S : D.aGE e R
    (chartAt (Qb ℝ (Fin 2)) (chart R)).symm (cut e false) (1 - cut e true)}
  {aWZ aVw : Qb ℝ (Fin 2)} (K : S.aPD aWZ aVw)
theorem aPD.adO5 (j : Fin (S.count + 1))
    (hj0 : j ≠ 0) (bIF : j ≠ Fin.last S.count) :
    ∃ ε > 0, ∀ u ∈ Icc (0 : ℝ) ε,
      chartAt (Qb ℝ (Fin 2)) (chart R) ((D.edge e.1 e.2).map (S.cut j)) +
          u • K.direction j ∈ (chartAt (Qb ℝ (Fin 2)) (chart R)).target ∧
      (chartAt (Qb ℝ (Fin 2)) (chart R)).symm
        (chartAt (Qb ℝ (Fin 2)) (chart R) ((D.edge e.1 e.2).map (S.cut j)) +
          u • K.direction j) ∉ D.aYG B region R := by
  have hjpos : 0 < j := lt_of_le_of_ne (Fin.zero_le j) (Ne.symm hj0)
  have hjlt : j < Fin.last S.count := lt_of_le_of_ne (Fin.le_last j) bIF
  let i : Fin S.count := ⟨j.val, hjlt⟩
  have hij : i.castSucc = j := Fin.ext rfl
  have ht : S.cut j ∈ Ioo (cut e false) (1 - cut e true) := by
    constructor
    · simpa only [S.aJ7] using S.aof hjpos
    · simpa only [S.aId] using S.aof hjlt
  have hs := (S.piece i).ghJ ((S.piece i).bEW ⟨le_rfl, (S.aAR i).le⟩)
  rw [hij] at hs
  exact adO4 P region chart B hdisjoint hlocal cut j8 hmatch e R
    ht hs (K.direction j)
theorem aPD.adJy :
    ∃ ε > 0, ∀ j : Fin (S.count + 1), j ≠ 0 → j ≠ Fin.last S.count →
      ∀ u ∈ Icc (0 : ℝ) ε,
        (chartAt (Qb ℝ (Fin 2)) (chart R)).symm
          (chartAt (Qb ℝ (Fin 2)) (chart R) ((D.edge e.1 e.2).map (S.cut j)) +
            u • K.direction j) ∉ D.aYG B region R := by
  classical
  have hex (j : Fin (S.count + 1)) : ∃ ε > 0,
      j ≠ 0 → j ≠ Fin.last S.count → ∀ u ∈ Icc (0 : ℝ) ε,
        (chartAt (Qb ℝ (Fin 2)) (chart R)).symm
          (chartAt (Qb ℝ (Fin 2)) (chart R) ((D.edge e.1 e.2).map (S.cut j)) +
            u • K.direction j) ∉ D.aYG B region R := by
    by_cases hj0 : j = 0
    · exact ⟨1, zero_lt_one, fun h => False.elim (h hj0)⟩
    by_cases bIF : j = Fin.last S.count
    · exact ⟨1, zero_lt_one, fun _ h => False.elim (h bIF)⟩
    obtain ⟨ε, hε, hfree⟩ := K.adO5 P region chart B hdisjoint hlocal
      cut j8 hmatch j hj0 bIF
    exact ⟨ε, hε, fun _ _ u hu => (hfree u hu).2⟩
  choose ε hε hfree using hex
  let ρ := Finset.univ.inf' Finset.univ_nonempty ε
  have hρ : 0 < ρ := by simpa [ρ] using hε
  refine ⟨ρ, hρ, fun j hj0 bIF u hu => hfree j hj0 bIF u ?_⟩
  exact ⟨hu.1, hu.2.trans (Finset.inf'_le ε (Finset.mem_univ j))⟩
end aGE
end adO3
namespace aGE
section adO6
variable
  {P : ∀ p : D.vertices, aeO D.radius (p : M)}
  {region : D.vertices → Bool × Bool → D.regions} {chart : D.regions → M}
  {B : ∀ p, aeO.aqm (P p)
    (fun s => chart (region p s))}
  {cut : D.ajr → Bool → ℝ} {e : D.ajr} {R : D.regions}
  {S : D.aGE e R
    (chartAt (Qb ℝ (Fin 2)) (chart R)).symm (cut e false) (1 - cut e true)}
  (L : D.aNz P region chart B e R (S.piece S.asn) false (cut e false))
  (T : D.aNz P region chart B e R (S.piece S.asR) true (cut e true))
  (K : S.aPD L.direction T.direction)
theorem aPD.adJB {r δ : ℝ} (hr : r ≤ 1)
    (hfree : ∀ j : Fin (S.count + 1), j ≠ 0 → j ≠ Fin.last S.count →
      ∀ u ∈ Icc (0 : ℝ) r,
        (chartAt (Qb ℝ (Fin 2)) (chart R)).symm
          (chartAt (Qb ℝ (Fin 2)) (chart R) ((D.edge e.1 e.2).map (S.cut j)) +
            u • K.direction j) ∉ D.aYG B region R)
    (i : Fin S.count) (F : (S.piece i).azF (K.atz i) δ r r)
    (kO : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z : ℝ, |z| < δ →
      (K.atz i).coordinates (S.piece i).parameter.open_target
        (S.piece i).a9X (t, z) ∉ D.cjP region chart B R (S.piece i).frame) :
    F.faces.carrier ∩ D.aYG B region R =
      (if i = S.asn then L.be8 r else ∅) ∪
        (if i = S.asR then T.be8 r else ∅) := by
  have r4o : F.faces.akV =
      (fun u : ℝ => (chartAt (Qb ℝ (Fin 2)) (chart R)).symm
        (chartAt (Qb ℝ (Fin 2)) (chart R) ((D.edge e.1 e.2).map (S.cut i.castSucc)) +
          u • K.direction i.castSucc)) '' Icc (0 : ℝ) r := by
    simpa only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply,
      OpenPartialHomeomorph.symm_symm] using F.gpq (S.aAR i).le
  have r4p : F.faces.ajW =
      (fun u : ℝ => (chartAt (Qb ℝ (Fin 2)) (chart R)).symm
        (chartAt (Qb ℝ (Fin 2)) (chart R) ((D.edge e.1 e.2).map (S.cut i.succ)) +
          u • K.direction i.succ)) '' Icc (0 : ℝ) r := by
    simpa only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply,
      OpenPartialHomeomorph.symm_symm] using F.gpr (S.aAR i).le
  have hleft : F.faces.akV ∩ D.aYG B region R =
      if i = S.asn then L.be8 r else ∅ := by
    by_cases hi : i = S.asn
    · subst i
      have heq : F.faces.akV = L.be8 r := by
        simpa only [S.ceY, S.aJ7, K.first, aNz.be8,
          ahk, Bool.false_eq_true, ite_false] using r4o
      rw [heq, if_pos rfl, inter_eq_left.mpr (L.r4m hr)]
    · rw [if_neg hi, r4o]
      apply eq_empty_iff_forall_notMem.mpr
      rintro q ⟨⟨u, hu, rfl⟩, hq⟩
      have hj0 : i.castSucc ≠ 0 := by
        intro he
        have hv : i.val = 0 := congrArg (fun j : Fin (S.count + 1) => j.val) he
        exact hi (Fin.ext hv)
      exact hfree i.castSucc hj0 (ne_of_lt (Fin.castSucc_lt_last i)) u hu hq
  have hright : F.faces.ajW ∩ D.aYG B region R =
      if i = S.asR then T.be8 r else ∅ := by
    by_cases hi : i = S.asR
    · subst i
      have heq : F.faces.ajW = T.be8 r := by
        simpa only [S.b9r, S.aId, K.last, aNz.be8,
          ahk, ite_true] using r4p
      rw [heq, if_pos rfl, inter_eq_left.mpr (T.r4m hr)]
    · rw [if_neg hi, r4p]
      apply eq_empty_iff_forall_notMem.mpr
      rintro q ⟨⟨u, hu, rfl⟩, hq⟩
      have hj0 : i.succ ≠ 0 := by intro he; have hv := congrArg Fin.val he; simp at hv
      have bIF : i.succ ≠ Fin.last S.count := by
        intro he
        apply hi
        apply Fin.ext
        have hv := congrArg Fin.val he
        change i.val + 1 = S.count at hv
        change i.val = S.count - 1
        omega
      exact hfree i.succ hj0 bIF u hu hq
  calc
    F.faces.carrier ∩ D.aYG B region R =
        (F.faces.akV ∪ F.faces.ajW) ∩ D.aYG B region R := by
      apply subset_antisymm
      · intro q hq
        exact ⟨F.r4f kO hq, hq.2⟩
      · rintro q ⟨hq | hq, bpi⟩
        · exact ⟨F.kQW hq, bpi⟩
        · exact ⟨F.ho5 hq, bpi⟩
    _ = _ := by rw [union_inter_distrib_right, hleft, hright]
end adO6
end aGE
end PoincareMT.Topology.Surface.afO
end
