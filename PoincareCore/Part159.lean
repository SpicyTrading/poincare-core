/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Connected.Clopen
import PoincareCore.Part153
import PoincareCore.Part154
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => NormedSpace
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => AddCircle
local notation:max "Qf" => Continuous
local notation:max "Qg" => DecidableEq
local notation:max "Qh" => IsCompact
local notation:max "Qi" => FundamentalGroup
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
open Poincare.Geometry.Euclidean
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem qyv {v y : E3}
    (hy : y ∈ ah3 v) : -y ∈ ah3 (-v) := by
  obtain ⟨p, hp, rfl⟩ := hy
  let q : S2 := ⟨-(p : E3), by simpa only [mem_sphere, dist_zero_right, norm_neg]
    using p.property⟩
  refine ⟨q, ?_, ?_⟩
  · change 0 ≤ inner Real (-v) (-(p : E3))
    simpa only [inner_neg_neg] using (show 0 ≤ inner Real v (p : E3) from hp)
  · simp only [q, aKu, inner_neg_neg, smul_neg]
theorem zQ8 (v : E3) :
    Neg.neg '' ah3 v = ah3 (-v) := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact qyv hx
  · intro y hy
    refine ⟨-y, ?_, neg_neg y⟩
    simpa only [neg_neg] using qyv hy
theorem zNR {v : E3} (hv : ‖v‖ = 1)
    (c s : Real) (hs : s ≠ 0) (A : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v)) :
    agE (by simpa using hv : ‖-v‖ = 1)
        (-c) (-s) (neg_ne_zero.mpr hs) (eHz v A) ''
          ah3 (-v) =
      agE hv c s hs A '' ah3 v := by
  rw [← zQ8, image_image]
  exact image_congr (fun x _ => szO v hv c s hs A x)
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
def b7o (t : Real) (z : E2) : E2 :=
  WithLp.toLp 2 ![z 0, (2 * z 1 - 1) * Real.sqrt (t + (z 0)^2)]
def bcQ (t : Real) (z : E2) : E2 :=
  b2L (b7o t z)
@[simp] theorem zLJ (t : Real) (z : E2) :
    b7o t z 0 = z 0 := rfl
@[simp] theorem zLK (t : Real) (z : E2) :
    b7o t z 1 = (2 * z 1 - 1) * Real.sqrt (t + (z 0)^2) := rfl
@[simp] theorem afvk (t s : Real) :
    b7o t (WithLp.toLp 2 ![0, s]) = eYX t s := by
  ext i
  fin_cases i <;> simp [b7o, eYX]
@[simp] theorem afvl (t x : Real) :
    b7o t (WithLp.toLp 2 ![x, 0]) = a9v t 1 x := by
  ext i
  fin_cases i <;> norm_num [b7o, a9v]
@[simp] theorem afvm (t x : Real) :
    b7o t (WithLp.toLp 2 ![x, 1]) = a9v t 0 x := by
  ext i
  fin_cases i <;> norm_num [b7o, a9v]
@[simp] theorem afvn (t s : Real) :
    bcQ t (WithLp.toLp 2 ![0, s]) = gOM t s := by
  simp [bcQ, gOM]
@[simp] theorem afvo (t x : Real) :
    bcQ t (WithLp.toLp 2 ![x, 0]) = aUW t 1 x := by
  simp [bcQ, aUW]
@[simp] theorem afvp (t x : Real) :
    bcQ t (WithLp.toLp 2 ![x, 1]) = aUW t 0 x := by
  simp [bcQ, aUW]
theorem zLL {t : Real} (ht : 0 < t) :
    ContDiff Real ∞ (b7o t) := by
  have h0 : ContDiff Real ∞ (fun x : E2 => x 0) :=
    (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff
  have h1 : ContDiff Real ∞ (fun x : E2 => x 1) :=
    (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · exact h0
  · exact ((contDiff_const.mul h1).sub contDiff_const).mul
      ((contDiff_const.add (h0.pow 2)).sqrt (fun z => ne_of_gt (by positivity)))
def qvY {t : Real} (ht : 0 < t) :
    Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞ where
  toFun := b7o t
  invFun y := WithLp.toLp 2 ![y 0, (y 1 / Real.sqrt (t + (y 0)^2) + 1) / 2]
  left_inv z := by
    have hp : Real.sqrt (t + (z 0)^2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
    ext i
    fin_cases i
    · rfl
    · simp [b7o, hp]
  right_inv z := by
    have hp : Real.sqrt (t + (z 0)^2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
    ext i
    fin_cases i
    · rfl
    · simp [b7o]
      field_simp
      ring
  contMDiff_toFun := (zLL ht).contMDiff
  contMDiff_invFun := by
    apply ContDiff.contMDiff
    have h0 : ContDiff Real ∞ (fun x : E2 => x 0) :=
      (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff
    have h1 : ContDiff Real ∞ (fun x : E2 => x 1) :=
      (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact h0
    · exact ((h1.div
        ((contDiff_const.add (h0.pow 2)).sqrt (fun z => ne_of_gt (by positivity)))
        (fun z => ne_of_gt (Real.sqrt_pos.2 (by positivity)))).add contDiff_const).div_const 2
def iHf {t : Real} (ht : 0 < t) :
    Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞ :=
  (qvY ht).trans {
    toFun := b2L
    invFun := b2L
    left_inv := j7A
    right_inv := j7A
    contMDiff_toFun := muE.contMDiff
    contMDiff_invFun := muE.contMDiff }
@[simp] theorem afvq {t : Real} (ht : 0 < t) (z : E2) :
    qvY ht z = b7o t z := rfl
@[simp] theorem afvr {t : Real} (ht : 0 < t) (z : E2) :
    iHf ht z = bcQ t z := rfl
theorem zLM {r t : Real}
    (hr : 0 < r) (ht : 0 < t) (htr : t < r^2) {z : E2}
    (hz0 : z 0 ∈ Ioo (-aFW r t) (aFW r t))
    (hz1 : z 1 ∈ Icc 0 1) : b7o t z ∈ aiU r := by
  have afn := (qvQ hr ht htr (0 : Fin 2) (z 0)).mpr hz0
  have hroot : Real.sqrt (t + (z 0)^2) < r := by
    simpa [aiU, a9v, abs_of_nonneg (Real.sqrt_nonneg _)] using afn.2
  have hmul : |(2 * z 1 - 1) * Real.sqrt (t + (z 0)^2)| ≤
      Real.sqrt (t + (z 0)^2) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h : |2 * z 1 - 1| ≤ 1 := abs_le.mpr (by constructor <;> linarith [hz1.1, hz1.2])
    simpa using mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)
  exact ⟨afn.1, hmul.trans_lt hroot⟩
theorem qpK {r t : Real}
    (hr : 0 < r) (ht : 0 < t) (htr : t < r^2) {z : E2}
    (hz0 : z 0 ∈ Ioo (-aFW r t) (aFW r t))
    (hz1 : z 1 ∈ Icc 0 1) : bcQ t z ∈ aiU r :=
  (qvS r _).mpr
    (zLM hr ht htr hz0 hz1)
theorem zLN {t : Real} (ht : 0 < t) {z : E2}
    (hz : z 1 ∈ Ioo 0 1) :
    -(b7o t z 0)^2 + (b7o t z 1)^2 < t := by
  have hroot := Real.sq_sqrt (show 0 ≤ t + (z 0)^2 by positivity)
  have hsq : (2 * z 1 - 1)^2 < 1 := by nlinarith [hz.1, hz.2]
  have hp : 0 < t + (z 0)^2 := by positivity
  have hmul := mul_lt_mul_of_pos_right hsq hp
  simp only [zLJ, zLK, mul_pow, hroot]
  nlinarith
theorem qpL {t : Real} (ht : 0 < t) {z : E2}
    (hz : z 1 ∈ Ioo 0 1) :
    -t < -(bcQ t z 0)^2 + (bcQ t z 1)^2 := by
  have hh := zLN ht hz
  change -t < -(b7o t z 1)^2 + (b7o t z 0)^2
  linarith
end Poincare.Manifold.kG.ahp
end
end
section
open Set Geometry
namespace Geometry.SimplicialComplex.azB
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qg E] (T : azB E)
open Classical in
theorem fwR (p : (T.marked 2).vertices)
    (ah0 : (p : E) ∈ (T.marked 1).space)
    (x : E) :
    x ∈ (T.aCI {(p : E)} ∩ (T.marked 1).space) ∩
        ((T.aiQ p).link p).space ↔
      ∃ s : Finset (E), s ∈ (T.marked 2).faces ∧
        s ∈ (T.marked 1).faces ∧ (p : E) ∈ s ∧
        s.card = 2 ∧ s.centroid ℝ id = x := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
  let : Fintype (T.marked 3).faces := (T.aDd 3).fintype
  let N := T.aiQ p
  let M := (T.marked 3).m6 {(p : E)}
  have hpQ : {(p : E)} ∈ (T.marked 3).faces :=
    (T.iWE p).mpr ah0
  have hM : T.aCI {(p : E)} ∩ (T.marked 1).space = M.space := by
    change (T.ad3 {(p : E)} ∩ (T.marked 2).space) ∩
      (T.marked 1).space = M.space
    rw [T.fwQ, T.kmh]
  have ab8 : M.jZ p = M := by
    simpa only [Finset.centroid_singleton, id_eq] using
      (T.marked 3).bpt hpQ
  have ace : (M.link p).space = M.space ∩ (N.link p).space :=
    SimplicialComplex.cEv N M
      (T.ambient.bG0
        (T.marked 3) (T.arG 3) {(p : E)}) p ab8
  rw [hM, ← ace]
  constructor
  · intro hx
    obtain ⟨f, hf, hxf⟩ := SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨a, ha, q7, hchain, hfa⟩ :=
      ((T.marked 3).bD8 f).mp hf.1.1
    have z4 (u : Finset (E)) (hu : u ∈ a) :
        (p : E) ∈ u ∧ u.card = 2 := by
      have hcu : u.centroid ℝ id ∈ f := by
        rw [hfa]
        exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
      obtain ⟨v, hv, hpv, hvu⟩ := hf.1.2 _ hcu
      have he : (⟨v, hv⟩ : (T.marked 3).faces) = ⟨u, q7 u hu⟩ :=
        (T.marked 3).aGt hvu
      have bW7 : v = u := congrArg Subtype.val he
      have hpu : (p : E) ∈ u :=
        bW7 ▸ hpv (Finset.mem_singleton_self _)
      have hne : {(p : E)} ≠ u := by
        intro hueq
        apply hf.2.1
        simpa only [← hueq, Finset.centroid_singleton, id_eq] using hcu
      have hlt := Finset.card_lt_card
        ((Finset.singleton_subset_iff.mpr hpu).ssubset_of_ne hne)
      have hle := T.m1e (q7 u hu)
      rw [Finset.card_singleton] at hlt
      exact ⟨hpu, by omega⟩
    obtain ⟨s, hs⟩ := ha
    have aap (u : Finset (E)) (hu : u ∈ a) : u = s := by
      rcases hchain u hu s hs with h | h
      · exact Finset.eq_of_subset_of_card_le h (by rw [(z4 u hu).2, (z4 s hs).2])
      · exact (Finset.eq_of_subset_of_card_le h
          (by rw [(z4 u hu).2, (z4 s hs).2])).symm
    have hsub : (f : Set (E)) ⊆ {s.centroid ℝ id} := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (hfa ▸ hy)
      exact congrArg (fun v : Finset (E) => v.centroid ℝ id) (aap u hu)
    have hxs : x = s.centroid ℝ id := by
      simpa only [convexHull_singleton, mem_singleton_iff] using convexHull_mono hsub hxf
    exact ⟨s, T.gWw (q7 s hs), T.eD2 (q7 s hs),
      (z4 s hs).1, (z4 s hs).2, hxs.symm⟩
  · rintro ⟨s, hsD, hsB, hps, hcard, rfl⟩
    have hsQ := (T.iWv hsD).mp hsB
    have hstrict : {(p : E)} ≠ s := by
      intro heq
      have hc := congrArg Finset.card heq
      simp only [Finset.card_singleton, hcard] at hc
      omega
    simpa only [Finset.centroid_singleton, id_eq] using
      (T.marked 3).gWx hpQ hsQ
        (Finset.singleton_subset_iff.mpr hps) hstrict
end Geometry.SimplicialComplex.azB
end
section
open Set Geometry
namespace Geometry.SimplicialComplex.azB
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (-1 : ℝ) 1
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qg E] (T : azB E)
theorem iWH
    {s : Finset E} (hs : s ∈ (T.marked 2).faces)
    (hcard : s.card = 2) (hsB : s ∈ (T.marked 1).faces) :
    ∃ F : ℝ → E, fF F I ∧ InjOn F I ∧
      F '' I = T.ad3 s ∩ (T.marked 1).space ∧ F 0 = s.centroid ℝ id ∧
      (∀ p : (T.marked 2).vertices, (p : E) ∈ s → ∀ r ∈ I,
        0 ≤ T.height p (F r) ↔ 0 ≤ r) ∧
      ∀ p : (T.marked 2).vertices, (p : E) ∈ s → ∀ r ∈ I,
        T.height p (F r) ≤ 0 ↔ r ≤ 0 := by
  classical
  let : Fintype (T.marked 1).faces := (T.aDd 1).fintype
  obtain ⟨p0, hp0⟩ := (T.marked 2).nonempty_of_mem_faces hs
  let p : (T.marked 2).vertices := ⟨p0, (T.marked 2).ala hs hp0⟩
  have hps : (p : E) ∈ s := hp0
  have bMe : (p : E) ∈ (T.marked 1).space :=
    (T.marked 1).subset_space hsB hps
  obtain ⟨f, hf, hfi, _, aeh⟩ := T.reN p bMe
  obtain ⟨t, ht, u, hu, hst, hsu, htc, huc, htu, hpair, _⟩ :=
    T.reO hs hsB hcard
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
  let ell : P2 →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro he
    have hz := congrArg (fun m : P2 →ₗ[ℝ] ℝ ↦ m (0, 1)) he
    norm_num [ell] at hz
  have heval (x : E) : ell (f x) = T.height p x := by
    rw [aeh]
    rfl
  have ab8 {v : Finset E} (hv : v ∈ (T.marked 1).faces)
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
      (T.eD1 hxD)).mpr hxD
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
    PoincareMT.aY.kmd (hNF.symm ▸ hpair) (T.height p)
      ((T.dZP p hps).mono inter_subset_left) hzero hsign
  refine ⟨F, hF, hi, him, h0, ?_, ?_⟩
  · intro q hqs r hr
    have hx : F r ∈ T.ad3 s := (him.subset (mem_image_of_mem F hr)).1
    have heq := (T.eiR p q hps hqs).1
    have he : 0 ≤ T.height q (F r) ↔ 0 ≤ T.height p (F r) :=
      ⟨fun h ↦ (heq.symm.subset ⟨hx, h⟩).2, fun h ↦ (heq.subset ⟨hx, h⟩).2⟩
    exact he.trans (hpos r hr)
  · intro q hqs r hr
    have hx : F r ∈ T.ad3 s := (him.subset (mem_image_of_mem F hr)).1
    have heq := (T.eiR p q hps hqs).2
    have he : T.height q (F r) ≤ 0 ↔ T.height p (F r) ≤ 0 :=
      ⟨fun h ↦ (heq.symm.subset ⟨hx, h⟩).2, fun h ↦ (heq.subset ⟨hx, h⟩).2⟩
    exact he.trans (hneg r hr)
end Geometry.SimplicialComplex.azB
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
local notation "I" => Icc (-1 : ℝ) 1
structure kmf (T : azB E)
    (s : Finset E) where
  map : E × ℝ → E
  afd : fF map
    ((T.ad3 s ∩ (T.marked 2).space) ×ˢ I)
  injective : InjOn map ((T.ad3 s ∩ (T.marked 2).space) ×ˢ I)
  image_eq : map '' ((T.ad3 s ∩ (T.marked 2).space) ×ˢ I) = T.ad3 s
  central : ∀ x ∈ T.ad3 s ∩ (T.marked 2).space, map (x, 0) = x
  proper : ∀ x ∈ (T.ad3 s ∩ (T.marked 2).space) ×ˢ I,
    map x ∈ (T.marked 1).space ↔ x.1 ∈ (T.marked 1).space
  rim : ∀ x ∈ (T.ad3 s ∩ (T.marked 2).space) ×ˢ I,
    map x ∈ T.ak6 s ↔ x.1 ∈ T.ak6 s ∩ (T.marked 2).space ∨
      x.2 ∈ ({-1, 1} : Set ℝ)
  positive : ∀ p : (T.marked 2).vertices, (p : E) ∈ s →
    ∀ x ∈ (T.ad3 s ∩ (T.marked 2).space) ×ˢ I,
      0 ≤ T.height p (map x) ↔ 0 ≤ x.2
  negative : ∀ p : (T.marked 2).vertices, (p : E) ∈ s →
    ∀ x ∈ (T.ad3 s ∩ (T.marked 2).space) ×ˢ I,
      T.height p (map x) ≤ 0 ↔ x.2 ≤ 0
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex.azB
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qg E] (T : azB E)
local notation "I" => Icc (-1 : ℝ) 1
open Classical in
theorem iXk (p : (T.marked 2).vertices) :
    T.aCI {(p : E)} ∩ ((T.aiQ p).link p).space =
      ⋃ s ∈ (T.marked 2).faces, ⋃ (_ : s.card = 2),
        ⋃ (_ : (p : E) ∈ s), T.aCI s := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
  let N := T.aiQ p
  let L := (T.marked 2).m6 {(p : E)}
  have hLN : L ≤ N := T.ambient.bG0
    (T.marked 2) (T.arG 2) {(p : E)}
  have ab8 : L.jZ p = L := by
    simpa only [L, Finset.centroid_singleton, id_eq] using
      (T.marked 2).bpt p.property
  have ace : (L.link p).space = L.space ∩ (N.link p).space :=
    N.cEv L hLN p ab8
  have hbase : T.aCI {(p : E)} = L.space :=
    T.fwQ {(p : E)}
  ext x
  constructor
  · intro hx
    have hxL : x ∈ (L.link p).space := ace.symm.subset ⟨hbase.subset hx.1, hx.2⟩
    obtain ⟨f, hf, hxf⟩ := SimplicialComplex.mem_space_iff.mp hxL
    obtain ⟨a, ha, q7, hchain, hfa⟩ :=
      ((T.marked 2).bD8 f).mp hf.1.1
    have z4 (u : Finset E) (hu : u ∈ a) :
        (p : E) ∈ u ∧ u ≠ {(p : E)} := by
      have hcu : u.centroid ℝ id ∈ f := by
        rw [hfa]
        exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
      obtain ⟨v, hv, hpv, hvu⟩ := hf.1.2 _ hcu
      have he : (⟨v, hv⟩ : (T.marked 2).faces) = ⟨u, q7 u hu⟩ :=
        (T.marked 2).aGt hvu
      have bW7 : v = u := congrArg Subtype.val he
      refine ⟨bW7 ▸ hpv (Finset.mem_singleton_self _), ?_⟩
      intro hueq
      apply hf.2.1
      simpa only [hueq, Finset.centroid_singleton, id_eq] using hcu
    obtain ⟨v, hv, aFM⟩ := a.exists_min_image Finset.card ha
    have asM (u : Finset E) (hu : u ∈ a) : v ⊆ u := by
      rcases hchain v hv u hu with h | h
      · exact h
      · exact (Finset.eq_of_subset_of_card_le h (aFM u hu)).symm.subset
    have hnot : ¬ v ⊆ {(p : E)} := fun h => (z4 v hv).2
      (Finset.Subset.antisymm h (Finset.singleton_subset_iff.mpr (z4 v hv).1))
    obtain ⟨q, hqv, bEZ⟩ := Finset.not_subset.mp hnot
    have hqp : q ≠ (p : E) := by
      simpa only [Finset.mem_singleton] using bEZ
    let s : Finset E := {(p : E), q}
    have hps : (p : E) ∈ s := Finset.mem_insert_self _ _
    have hsv : s ⊆ v := Finset.insert_subset_iff.mpr
      ⟨(z4 v hv).1, Finset.singleton_subset_iff.mpr hqv⟩
    have hs : s ∈ (T.marked 2).faces :=
      (T.marked 2).down_closed (q7 v hv) hsv ⟨p, hps⟩
    have hcard : s.card = 2 := by simp only [s, Finset.card_pair (Ne.symm hqp)]
    have cKU : f ∈ ((T.marked 2).m6 s).faces := by
      refine ⟨hf.1.1, ?_⟩
      intro y hy
      obtain ⟨u, hu, huy⟩ := Finset.mem_image.mp (hfa ▸ hy)
      exact ⟨u, q7 u hu, hsv.trans (asM u hu), huy⟩
    have brx : x ∈ T.aCI s :=
      (T.fwQ s).symm.subset
        (((T.marked 2).m6 s).convexHull_subset_space cKU hxf)
    exact mem_iUnion₂.mpr ⟨s, hs, mem_iUnion₂.mpr ⟨hcard, hps, brx⟩⟩
  · intro hx
    obtain ⟨s, hs, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨hcard, hps, hx⟩ := mem_iUnion₂.mp hx
    have hxN : x ∈ N.space := SimplicialComplex.zV
      (T.ambient.a04 (Finset.singleton_subset_iff.mpr hps)) hx.1.1
    exact ⟨(T.cpR p).symm.subset ⟨hxN, hx.2⟩,
      T.e3W p hs hcard hps hx.1.1⟩
open Classical in
theorem iXd (p : (T.marked 2).vertices) :
    T.ak6 {(p : E)} ∩ (T.marked 2).space =
      (⋃ s ∈ (T.marked 2).faces, ⋃ (_ : s.card = 2),
        ⋃ (_ : (p : E) ∈ s), T.aCI s) ∪
          (T.aCI {(p : E)} ∩ (T.marked 1).space) := by
  rw [T.cWy, T.iXk]
end Geometry.SimplicialComplex.azB
end
section
open Set
namespace Geometry
variable {E F X : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
  [FiniteDimensional ℝ F] [Qd X]
theorem abB7
    (b : Module.Basis (Fin 3) ℝ F)
    (H J : Qb X F)
    (hPL : H.symm.trans J ∈ jz F)
    (N : Set X) (ell m : F →ᴬ[ℝ] ℝ) (n n' : F)
    (hn : ell.contLinear n = 1) (hn' : m.contLinear n' = 1)
    (hH : ∀ y ∈ H.source, y ∈ N ↔ 0 ≤ ell (H y))
    (hJ : ∀ y ∈ J.source, y ∈ N ↔ 0 ≤ m (J y))
    (p : Fin 3 → E) (hp : AffineIndependent ℝ p)
    (g : E → X) (hi : InjOn g (convexHull ℝ (range p)))
    (hgH : MapsTo g (convexHull ℝ (range p)) H.source)
    (hgJ : MapsTo g (convexHull ℝ (range p)) J.source)
    (hgN : MapsTo g (convexHull ℝ (range p)) (frontier N))
    (A D : E →ᴬ[ℝ] F)
    (hA : EqOn (H ∘ g) A (convexHull ℝ (range p)))
    (hD : EqOn (J ∘ g) D (convexHull ℝ (range p)))
    (x : (H.symm.trans J).source)
    (hx : (x : F) ∈ intrinsicInterior ℝ (convexHull ℝ (range (A ∘ p)))) :
    aIV (H.symm.trans J) hPL x *
        SignType.sign (b.det ![A (p 1) - A (p 0), A (p 2) - A (p 0), n]) =
      SignType.sign (b.det ![D (p 1) - D (p 0), D (p 2) - D (p 0), n']) := by
  let r := H.symm.trans J
  have hAi : InjOn A (convexHull ℝ (range p)) := by
    intro y hy z hz heq
    apply hi hy hz
    exact H.injOn (hgH hy) (hgH hz)
      ((hA hy).trans (heq.trans (hA hz).symm))
  have oA (z : E) (hz : z ∈ convexHull ℝ (range p)) : r (A z) = D z := by
    change J (H.symm (A z)) = D z
    rw [← hA hz]
    change J (H.symm (H (g z))) = D z
    rw [H.left_inv (hgH hz)]
    exact hD hz
  obtain ⟨hpA, B, hB⟩ := abB0 p hp A D hAi r oA
  have himage : convexHull ℝ (range (A ∘ p)) = A '' convexHull ℝ (range p) := by
    simpa only [range_comp, ContinuousAffineMap.coe_toAffineMap] using
      (A.toAffineMap.image_convexHull (range p)).symm
  have hsource : convexHull ℝ (range (A ∘ p)) ⊆ r.source := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := himage ▸ hy
    rw [← hA hz]
    exact ⟨H.map_source (hgH hz), by
      change H.symm (H (g z)) ∈ J.source
      rw [H.left_inv (hgH hz)]
      exact hgJ hz⟩
  have kH (y : F) (hy : y ∈ r.source) : 0 ≤ m (r y) ↔ 0 ≤ ell y := by
    have hleft := hH (H.symm y) (H.map_target hy.1)
    rw [H.right_inv hy.1] at hleft
    exact (hJ (H.symm y) hy.2).symm.trans hleft
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro he
    have hz : ell.contLinear n = 0 := congrArg (fun L : F →ₗ[ℝ] ℝ => L n) he
    rw [hn] at hz
    norm_num at hz
  have cW := H.aN7 ell hell hH
  have hz (i : Fin 3) : ell ((A ∘ p) i) = 0 := by
    have hpi := subset_convexHull ℝ (range p) (mem_range_self i)
    change ell (A (p i)) = 0
    rw [← hA hpi]
    exact (cW.apply_mem_iff (hgH hpi)).mpr (hgN hpi)
  have hsign := abB4 b r hPL ell m n n' B hn hn'
    (A ∘ p) hpA hz hsource kH hB x hx
  have aeu (i : Fin 3) : B (A (p i)) = D (p i) :=
    (hB (subset_convexHull ℝ _ (mem_range_self i))).symm.trans
      (oA (p i) (subset_convexHull ℝ _ (mem_range_self i)))
  simpa only [Function.comp_apply, aeu] using hsign
end Geometry
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem abCo
    (ell : E →ᴬ[ℝ] ℝ) (n o : E) (hn : ell.contLinear n = 1) (ho : ell o = 0) :
    ∃ P : E →ᴬ[ℝ] LinearMap.ker ell.toAffineMap.linear,
      (∀ x, (P x : E) = (x - o) - ell x • n) ∧
      (∀ x, ell x = 0 → (P x : E) = x - o) ∧
      InjOn P {x | ell x = 0} ∧
      Module.finrank ℝ (LinearMap.ker ell.toAffineMap.linear) + 1 = Module.finrank ℝ E := by
  let L : E →ₗ[ℝ] E := LinearMap.id - ell.toAffineMap.linear.smulRight n
  have hL (x : E) : ell.toAffineMap.linear (L x) = 0 := by
    change ell.contLinear (x - ell.contLinear x • n) = 0
    simp only [map_sub, map_smul, hn, smul_eq_mul, mul_one, sub_self]
  let R : E →ₗ[ℝ] LinearMap.ker ell.toAffineMap.linear :=
    L.codRestrict _ hL
  let Q : E →L[ℝ] LinearMap.ker ell.toAffineMap.linear :=
    ⟨R, R.continuous_of_finiteDimensional⟩
  let P : E →ᴬ[ℝ] LinearMap.ker ell.toAffineMap.linear :=
    Q.toContinuousAffineMap.comp (ContinuousAffineMap.id ℝ E - ContinuousAffineMap.const ℝ E o)
  have oA (x : E) : (P x : E) = (x - o) - ell x • n := by
    change (x - o) - ell.contLinear (x -ᵥ o) • n = _
    rw [ell.contLinear_map_vsub]
    simp [ho]
  have hon (x : E) (hx : ell x = 0) : (P x : E) = x - o := by
    rw [oA, hx, zero_smul, sub_zero]
  have hi : InjOn P {x | ell x = 0} := by
    intro x hx y hy he
    have he' := congrArg (fun z : LinearMap.ker ell.toAffineMap.linear => (z : E)) he
    rw [hon x hx, hon y hy, sub_left_inj] at he'
    exact he'
  have hs : Function.Surjective ell.toAffineMap.linear := by
    intro r
    refine ⟨r • n, ?_⟩
    change ell.contLinear (r • n) = r
    simp [hn]
  have hdim := ell.toAffineMap.linear.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at hdim
  refine ⟨P, oA, hon, hi, ?_⟩
  simpa [add_comm] using hdim
end Geometry
end
section
open Set Geometry aoI
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem abxx
    {S₀ S₁ H T d₀ q₀ d₁ q₁ : Set E}
    (e₀ : S₀ ≃ₜ frontier (aqr 1)) (he₀ : e₀.f8)
    (e₁ : S₁ ≃ₜ frontier (aqr 1)) (he₁ : e₁.f8)
    (hH : c8 ((ℝ × ℝ) × ℝ) H T)
    (hd₀ : c8 (ℝ × ℝ) d₀ q₀)
    (hd₁ : c8 (ℝ × ℝ) d₁ q₁)
    (aWG : H ∩ S₀ = d₀) (a4L : H ∩ S₁ = d₁)
    (kmx : d₀ ⊆ T) (iXq : d₁ ⊆ T)
    (hdisj : Disjoint S₀ S₁)
    (de6 : (S₀ \ d₀).Nonempty) (dsg : (S₁ \ d₁).Nonempty) :
    ∃ G : (((S₀ \ (d₀ \ q₀)) ∪ (S₁ \ (d₁ \ q₁))) ∪
      (T \ ((d₀ \ q₀) ∪ (d₁ \ q₁))) : Set E) ≃ₜ frontier (aqr 1),
      G.f8 := by
  have hC : Qh (aqr 1) := cMf (Or.inl rfl)
  have hcv : Convex ℝ (aqr 1) := by
    rw [cMe]
    simp only [ofPred_forall]
    exact convex_iInter fun i => (convex_Iic 0).affine_preimage (ci2 1 i)
  have hne := c43 (h := 1) (Or.inl rfl)
  have hdim : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = 3 := by
    simp [Module.finrank_prod]
  have fsU : d₀ ⊆ S₀ := fun _ hx => (aWG.symm.subset hx).2
  have egj : d₁ ⊆ S₁ := fun _ hx => (a4L.symm.subset hx).2
  have bnG : Disjoint d₀ d₁ := hdisj.mono fsU egj
  have hT₀ : T ∩ S₀ = d₀ := by
    apply Subset.antisymm
    · exact fun _ hx => aWG.subset ⟨hH.1 hx.1, hx.2⟩
    · exact fun _ hx => ⟨kmx hx, fsU hx⟩
  have hT₁ : T ∩ S₁ = d₁ := by
    apply Subset.antisymm
    · exact fun _ hx => a4L.subset ⟨hH.1 hx.1, hx.2⟩
    · exact fun _ hx => ⟨iXq hx, egj hx⟩
  let A₀ := S₀ \ (d₀ \ q₀)
  let A₁ := S₁ \ (d₁ \ q₁)
  let B₀ := T \ (d₀ \ q₀)
  have hA₀ : c8 (ℝ × ℝ) A₀ q₀ :=
    he₀.iTE hC hcv hne hdim hd₀ fsU de6
  have hA₁ : c8 (ℝ × ℝ) A₁ q₁ :=
    he₁.iTE hC hcv hne hdim hd₁ egj dsg
  have bpp : (T \ d₀).Nonempty := by
    obtain ⟨x, hx, _⟩ := hd₁.sdiff_nonempty
    exact ⟨x, iXq hx, fun h => disjoint_left.mp bnG h hx⟩
  have hB₀ : c8 (ℝ × ℝ) B₀ q₀ :=
    hH.cc1 hdim hd₀ kmx bpp
  have duE : A₀ ∩ B₀ = q₀ := by
    apply Subset.antisymm
    · intro x hx
      have hxd : x ∈ d₀ := hT₀.subset ⟨hx.2.1, hx.1.1⟩
      by_contra hxq
      exact hx.1.2 ⟨hxd, hxq⟩
    · exact fun _ hx => ⟨hA₀.1 hx, hB₀.1 hx⟩
  obtain ⟨eP, heP, _, _⟩ := hA₀.ehc hB₀ duE
  let P := A₀ ∪ B₀
  have re2 : d₁ ⊆ P := by
    intro x hx
    exact Or.inr ⟨iXq hx, fun h => disjoint_left.mp bnG h.1 hx⟩
  have kLy : (P \ d₁).Nonempty := by
    obtain ⟨x, hxS, hxd⟩ := de6
    refine ⟨x, Or.inl ⟨hxS, fun h => hxd h.1⟩, ?_⟩
    exact fun hx => disjoint_left.mp hdisj hxS (egj hx)
  let D := P \ (d₁ \ q₁)
  have hD : c8 (ℝ × ℝ) D q₁ :=
    heP.iTE hC hcv hne hdim hd₁ re2 kLy
  have hP₁ : P ∩ S₁ = d₁ := by
    apply Subset.antisymm
    · rintro x ⟨hx | hx, hxS⟩
      · exact False.elim (disjoint_left.mp hdisj hx.1 hxS)
      · exact hT₁.subset ⟨hx.1, hxS⟩
    · exact fun _ hx => ⟨re2 hx, egj hx⟩
  have gbw : D ∩ A₁ = q₁ := by
    apply Subset.antisymm
    · intro x hx
      have hxd : x ∈ d₁ := hP₁.subset ⟨hx.1.1, hx.2.1⟩
      by_contra hxq
      exact hx.1.2 ⟨hxd, hxq⟩
    · exact fun _ hx => ⟨hD.1 hx, hA₁.1 hx⟩
  obtain ⟨G, hG, _, _⟩ := hD.ehc hA₁ gbw
  have o7 : D ∪ A₁ =
      (A₀ ∪ A₁) ∪ (T \ ((d₀ \ q₀) ∪ (d₁ \ q₁))) := by
    apply Subset.antisymm
    · rintro x (hx | hx)
      · rcases hx.1 with hA | hB
        · exact Or.inl (Or.inl hA)
        · exact Or.inr ⟨hB.1, fun h => h.elim hB.2 hx.2⟩
      · exact Or.inl (Or.inr hx)
    · rintro x ((hx | hx) | hx)
      · refine Or.inl ⟨Or.inl hx, ?_⟩
        exact fun h => disjoint_left.mp hdisj hx.1 (egj h.1)
      · exact Or.inr hx
      · exact Or.inl ⟨Or.inr ⟨hx.1, fun h => hx.2 (Or.inl h)⟩,
          fun h => hx.2 (Or.inr h)⟩
  exact ⟨(Homeomorph.setCongr o7.symm).trans G, hG.setCongr o7 rfl⟩
end Set
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U M ι : Type*} [Qa U] [Qc ℝ U]
  [Qd M] {e : ι → Qb M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C}
structure dZe (step : Step s t) (R : Set M) (x : t.Carrier) where
  upper : Qb t.Carrier V3
  lower : Qb s.Carrier V3
  radius : ℝ
  support : SimplicialComplex ℝ V3
  point : x ∈ upper.source
  abfG : InjOn (step.projection ∘ step.inclusion) upper.source
  fuQ : ∀ k, (t.charts k).symm.trans upper ∈ jz V3
  gTI : ∀ k, (s.charts k).symm.trans lower ∈ jz V3
  targets : upper.target = lower.target
  gVc : ∀ y, upper y = lower (step.projection (step.inclusion y))
  kj6 : MapsTo (step.projection ∘ step.inclusion) upper.source lower.source
  afzx : EqOn ((step.projection ∘ step.inclusion) ∘ upper.symm)
    lower.symm lower.target
  radius_pos : 0 < radius
  finite_support : support.faces.Finite
  abfH : support.space = closedBall (upper x) (3 * radius)
  aTZ : support.space ⊆ upper.target
  abfI : closure (ball (upper x) radius) ⊆ ball (upper x) (2 * radius)
  abfJ : closure (ball (upper x) (2 * radius)) ⊆ interior support.space
  abfK : x ∈ interior (t.projection ⁻¹' R) →
    upper.source ⊆ interior (t.projection ⁻¹' R)
theorem Step.abfL (step : Step s t) {R : Set M}
    (he : PoincareMT.aY.j3 e R) {x : t.Carrier}
    (hxR : x ∈ t.projection ⁻¹' R) : Nonempty (dZe step R x) := by
  classical
  let W : Set t.Carrier := if x ∈ interior (t.projection ⁻¹' R)
    then interior (t.projection ⁻¹' R) else univ
  have hW : IsOpen W := by
    dsimp only [W]
    split_ifs
    · exact isOpen_interior
    · exact isOpen_univ
  have hxW : x ∈ W := by
    dsimp only [W]
    split_ifs with hx
    · exact hx
    · exact mem_univ x
  obtain ⟨Q, B, hxQ, hQW, hinj, hQ, hB, htarget, hval, hmaps, hinv, _⟩ :=
    step.q7v he hxR hW hxW
  obtain ⟨a, J, ha, hJ, hJs, hJQ, cQ, abo⟩ :=
    SimplicialComplex.ef5 Q.open_target (Q.map_source hxQ)
  refine ⟨⟨Q, B, a, J, hxQ, hinj, hQ, hB, htarget, hval, hmaps, hinv,
    ha, hJ, hJs, hJQ, cQ, abo, ?_⟩⟩
  intro hx
  simpa only [W, if_pos hx] using hQW
namespace dZe
variable {step : Step s t} {R : Set M} {x : t.Carrier}
def neighborhood (b : dZe step R x) : Set t.Carrier :=
  b.upper.source ∩ b.upper ⁻¹' ball (b.upper x) (2 * b.radius)
theorem a5x (b : dZe step R x) : IsOpen b.neighborhood :=
  b.upper.continuousOn.isOpen_inter_preimage b.upper.open_source isOpen_ball
theorem q7o (b : dZe step R x) :
    InjOn (step.projection ∘ step.inclusion) b.neighborhood :=
  b.abfG.mono inter_subset_left
theorem iTW (b : dZe step R x) :
    b.neighborhood ⊆ b.upper.source ∩ b.upper ⁻¹' interior b.support.space :=
  fun _ hy ↦ ⟨hy.1, b.abfJ (subset_closure hy.2)⟩
theorem abfF (b : dZe step R x) : Convex ℝ b.support.space := by
  rw [b.abfH]
  exact convex_closedBall _ _
end dZe
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology Metric
open PoincareMT.aY.dO
namespace Geometry.SimplicialComplex
theorem abeX
    {V : Type*} [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    {Q W : Set V} (hQ : Qh Q) (hQK : Q ⊆ K.space)
    (hW : IsOpen W) (hQW : Q ⊆ W) :
    ∃ P K' A : SimplicialComplex ℝ V,
      P.faces.Finite ∧ K'.faces.Finite ∧ K'.aqi K ∧ A ≤ K' ∧
      A.space = K.space ∩ P.space ∧ Q ⊆ interior P.space ∧ P.space ⊆ W ∧
      Q ⊆ A.space ∧
      ∀ a ∈ K'.faces, (∀ v ∈ a, v ∈ A.vertices) → a ∈ A.faces := by
  obtain ⟨P, hP, hQP, hPW⟩ := a3s hQ hW hQW
  obtain ⟨A₀, hA₀, duw⟩ := K.a2f P hK hP
  obtain ⟨K', A, hK', mV2, hA⟩ := K.b27 hK
    (fun _ : Unit ↦ A₀) (fun _ ↦ hA₀) (fun _ ↦ duw.subset.trans inter_subset_left)
  have hAs : (A ()).space = K.space ∩ P.space := (hA ()).2.1.trans duw
  exact ⟨P, K', A (), hP, hK', mV2, (hA ()).1, hAs, hQP, hPW,
    fun x hx ↦ hAs.symm.subset ⟨hQK hx, interior_subset (hQP hx)⟩, (hA ()).2.2⟩
end Geometry.SimplicialComplex
namespace Geometry.aaU
variable {U E V M ι : Type*}
  [Qa U] [Qc ℝ U]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
  [Qd M]
  {e : ι → Qb M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C}
theorem Step.abeY (step : Step s t)
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    {j : V → t.Carrier} (hj : e5 t.charts j K.space)
    (hji : IsEmbedding (fun x : K.space ↦ j x))
    (Q : Set V) (hQ : IsCompact Q) (hQK : Q ⊆ K.space) (R : Set M)
    (kZ : ∀ x ∈ K.space, j x ∈ frontier (t.projection ⁻¹' R) ↔ x ∈ Q)
    (lW : InjOn (t.projection ∘ j) Q) :
    let p := (step.projection ∘ step.inclusion) ∘ j
    ∃ P K' A : SimplicialComplex ℝ V,
      P.faces.Finite ∧ K'.faces.Finite ∧ K'.aqi K ∧ A ≤ K' ∧
      A.space = K.space ∩ P.space ∧ Q ⊆ interior P.space ∧ Q ⊆ A.space ∧
      (∀ a ∈ K'.faces, (∀ v ∈ a, v ∈ A.vertices) → a ∈ A.faces) ∧
      Disjoint A.space (aac p K.space) ∧
      (∀ x ∈ A.space, ∀ y ∈ K.space, p x = p y → x = y) := by
  dsimp only
  obtain ⟨D, _, _, _, hDs, hDc, _, hDQ, _⟩ :=
    step.mV3 K hK hj hji Q hQ hQK R kZ lW
  obtain ⟨P, K', A, hP, hK', mV2, evu, hAs, hQP, hPD, hQA, kL⟩ :=
    K.abeX hK hQ hQK hDc.isClosed.isOpen_compl
      (fun _ hx hxD ↦ disjoint_left.mp hDQ hxD hx)
  refine ⟨P, K', A, hP, hK', mV2, evu, hAs, hQP, hQA, kL, ?_, ?_⟩
  · exact disjoint_left.mpr fun _ hx hxd ↦ hPD (hAs.subset hx).2 (hDs.symm.subset hxd)
  · intro x hx y hy hxy
    by_contra hne
    exact hPD (hAs.subset hx).2
      (hDs.symm.subset ⟨(hAs.subset hx).1, y, hy, hxy, hne⟩)
end Geometry.aaU
end
section
set_option backward.isDefEq.respectTransparency false
open Set Geometry wZ
namespace PoincareMT.aY.dO
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem aa9X {L d u : ℝ}
    (hL : 0 < L) (hd : 0 < d) (oT : 4 * d < L) (hu : u ∈ Ioo (-d) d)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) {q : E → ℝ}
    (hq : ContinuousOn q K.space)
    (hf : fF
      (fun x ↦ aen L hL ((q x : Qe (4 * L)), u)) K.space) :
    fF q K.space := by
  let : Fact (0 < 4 * L) := ⟨mul_pos (by norm_num) hL⟩
  obtain ⟨e, heS, heval, cdb⟩ := iSx hL hd oT
  apply K.duf hK
  intro x
  let a := q x - 2 * L
  let Q := (AddCircle.openPartialHomeomorphCoe (4 * L) a).prod
    (OpenPartialHomeomorph.refl ℝ)
  let C := Q.trans e
  let r : K.space → ℝ × ℝ := fun y ↦ (q y, u)
  have hr : Qf r := hq.domRestrict.prodMk continuous_const
  have hxC : r x ∈ C.source := by
    change ((q x ∈ Ioo a (a + 4 * L)) ∧ u ∈ univ) ∧ Q (q x, u) ∈ e.source
    refine ⟨⟨⟨?_, ?_⟩, mem_univ _⟩, ?_⟩
    · dsimp [a]; linarith
    · dsimp [a]; linarith
    · rw [heS]
      exact ⟨mem_univ _, hu⟩
  obtain ⟨N, W, hN, hNK, hW, hxW, hWN, hNW⟩ :=
    K.a7f hK x (C.open_source.preimage hr) hxC
  have blh (y : E) (hy : y ∈ N.space) : (q y, u) ∈ C.source :=
    hNW (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy)
  have hCv (y : E) : C (q y, u) = aen L hL ((q y : Qe (4 * L)), u) := by
    change e (Q (q y, u)) = _
    rw [heval]
    rfl
  have aXy : C ∈ jz (ℝ × ℝ) := cdb a
  have hInv := ((aTW (ℝ × ℝ) C).mp aXy).2
  have hlocal := hInv.afH (hf.restrict N hN hNK) (by
    intro y hy
    dsimp only
    rw [← hCv]
    exact C.mapsTo (blh y hy))
  have hqN : fF q N.space :=
    (hlocal.postcomp (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap).congr (by
      intro y hy
      change (C.symm (aen L hL ((q y : AddCircle (4 * L)), u))).1 = q y
      rw [← hCv, C.left_inv (blh y hy)])
  obtain ⟨J, hJ, hJs, hqJ⟩ := hqN
  exact ⟨J, W, hJ, hW, hxW, fun y hy ↦ hJs.symm.subset (hWN hy), hqJ⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
variable {E X ι : Type*} [Qd E] [Qd X]
  {e : ι → Qb X (Fin 3 → ℝ)} {f : E → X}
  {S : Set E} {R : Set X} {a b : E}
theorem arZ.gUZ (C : arZ e f S R a b)
    (hR : MapsTo f S R) {x : E} (hx : x ∈ S) (hxT : f x ∈ C.chart.source) :
    x ∈ aac f S ↔ C.chart (f x) 0 = 0 ∧ C.chart (f x) 1 = 0 := by
  have hxB := C.aS1.subset ⟨hx, hxT⟩
  constructor
  · rintro ⟨_, y, hy, hxy, hne⟩
    have hyB := C.aS1.subset ⟨hy, (show f y ∈ C.chart.source from hxy ▸ hxT)⟩
    have hboth : f x ∈ f '' C.left ∧ f x ∈ f '' C.right := by
      rcases hxB with hxL | hxU <;> rcases hyB with hyL | hyU
      · exact (hne (congrArg Subtype.val (C.brY.injective
          (a₁ := ⟨x, hxL⟩) (a₂ := ⟨y, hyL⟩) hxy))).elim
      · exact ⟨⟨x, hxL, rfl⟩, ⟨y, hyU, hxy.symm⟩⟩
      · exact ⟨⟨y, hyL, hxy.symm⟩, ⟨x, hxU, rfl⟩⟩
      · exact (hne (congrArg Subtype.val (C.brZ.injective
          (a₁ := ⟨x, hxU⟩) (a₂ := ⟨y, hyU⟩) hxy))).elim
    exact ⟨((C.blR _ hxT).mp hboth.1).1, ((C.blS _ hxT).mp hboth.2).1⟩
  · rintro ⟨h0, h1⟩
    obtain ⟨u, hu, hux⟩ := (C.blR _ hxT).mpr ⟨h0, hR hx⟩
    obtain ⟨v, hv, hvx⟩ := (C.blS _ hxT).mpr ⟨h1, hR hx⟩
    by_cases hxu : x = u
    · exact ⟨hx, v, C.b70 hv, hvx.symm,
        fun hxv ↦ disjoint_left.mp C.disjoint hu (hxu ▸ hxv.symm ▸ hv)⟩
    · exact ⟨hx, u, C.b7Z hu, hux.symm, hxu⟩
theorem arZ.q6t (C : arZ e f S R a b)
    (side : Bool) : MapsTo f (if side then C.right else C.left) C.chart.source := by
  intro x hx
  apply (C.aS1.symm.subset ?_).2
  cases side
  · exact Or.inl hx
  · exact Or.inr hx
theorem arZ.q6u (C : arZ e f S R a b)
    (side : Bool) {z : Fin 3 → ℝ} (hz : z ∈ C.chart.target)
    (h0 : z 0 = 0) (h1 : z 1 = 0) (hR : C.chart.symm z ∈ R) :
    ∃ x ∈ (if side then C.right else C.left), C.chart (f x) = z := by
  have hsrc := C.chart.map_target hz
  have hi := C.chart.right_inv hz
  have him : C.chart.symm z ∈ f '' (if side then C.right else C.left) := by
    cases side
    · exact (C.blR _ hsrc).mpr ⟨by rw [hi]; exact h0, hR⟩
    · exact (C.blS _ hsrc).mpr ⟨by rw [hi]; exact h1, hR⟩
  obtain ⟨x, hx, hfx⟩ := him
  exact ⟨x, hx, (congrArg C.chart hfx).trans hi⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
theorem q6v
    {E X ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qd X] [T2Space X]
    {e : ι → Qb X (Fin 3 → ℝ)} {f : E → X} {R : Set X}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz (Fin 3 → ℝ))
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hf : e5 e f K.space)
    (hclosed : IsClosed (aac f K.space))
    (mD : ∀ x ∈ K.space, ∀ y ∈ K.space, x ≠ y → f x = f y →
      Nonempty (arZ e f K.space R x y))
    (hunique : ∀ x ∈ K.space, ∀ y ∈ K.space, ∀ z ∈ K.space,
      x ≠ y → x ≠ z → f x = f y → f x = f z → y = z) :
    ∃ (G : SimplicialComplex ℝ E) (ae4 : G.space ≃ₜ G.space),
      G.faces.Finite ∧ G.space = aac f K.space ∧
      ae4.f8 ∧ ae4.symm.f8 ∧ Function.Involutive ae4 ∧
      (∀ x : G.space, (ae4 x : E) ≠ x) ∧
      (∀ x : G.space, f (ae4 x) = f x) ∧
      ∀ (x : G.space) (y : E), y ∈ K.space → (x : E) ≠ y →
        f x = f y → y = (ae4 x : E) := by
  obtain ⟨L, hL, hLs⟩ := hf.mVn he K hK
    (iSM hclosed mD)
  have fO : InjOn Prod.fst L.space := by
    intro z hz w hw heq
    rw [hLs] at hz hw
    apply Prod.ext heq
    exact hunique z.1 hz.1 z.2 hz.2.1 w.2 hw.2.1 hz.2.2.2
      (heq.symm ▸ hw.2.2.2) hz.2.2.1 ((congrArg f heq).trans hw.2.2.1)
  let first : E × E →ᴬ[ℝ] E := (ContinuousLinearMap.fst ℝ E E).toContinuousAffineMap
  have q7 := L.wY first
  let G := q7.afc fO
  have hG : G.faces.Finite := q7.apx fO hL
  have hGs : G.space = Prod.fst '' L.space := q7.akX fO
  obtain ⟨H₀, hH₀, f9D⟩ := (q7.afb hL).akI fO
  let H : L.space ≃ₜ G.space := H₀.trans (Homeomorph.setCongr hGs.symm)
  have hH : H.f8 := hH₀.trans (Homeomorph.cD4 hGs.symm G hG hGs)
  have anh (z : L.space) : (H z : E) = z.val.1 := f9D z
  have abds : G.space = aac f K.space := by
    rw [hGs, hLs]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz.1, z.2, hz.2.1, hz.2.2.1, hz.2.2.2⟩
    · rintro ⟨hx, y, hy, heq, hne⟩
      exact ⟨(x, y), ⟨hx, hy, heq, hne⟩, rfl⟩
  have hswap (z : L.space) : z.val.swap ∈ L.space := by
    have hz := hLs.subset z.property
    exact hLs.symm.subset ⟨hz.2.1, hz.1, hz.2.2.1.symm, hz.2.2.2.symm⟩
  let swap : L.space ≃ₜ L.space := {
    toFun := fun z ↦ ⟨z.val.swap, hswap z⟩
    invFun := fun z ↦ ⟨z.val.swap, hswap z⟩
    left_inv := fun z ↦ Subtype.ext (Prod.swap_swap z.val)
    right_inv := fun z ↦ Subtype.ext (Prod.swap_swap z.val)
    continuous_toFun :=
      (continuous_subtype_val.snd.prodMk continuous_subtype_val.fst).subtype_mk _
    continuous_invFun :=
      (continuous_subtype_val.snd.prodMk continuous_subtype_val.fst).subtype_mk _ }
  have mVo : swap.f8 :=
    ⟨Prod.swap, ⟨L, hL, rfl, L.wY
      (ContinuousLinearEquiv.prodComm ℝ E E).toContinuousLinearMap.toContinuousAffineMap⟩,
      fun _ ↦ rfl⟩
  let ae4 := H.symm.trans (swap.trans H)
  have hp : ae4.f8 := hH.symm.trans (mVo.trans hH)
  have wL (x : G.space) : (H.symm x).val.1 = (x : E) := by
    rw [← anh, H.apply_symm_apply]
  have hvalue (x : G.space) : (ae4 x : E) = (H.symm x).val.2 :=
    anh (swap (H.symm x))
  refine ⟨G, ae4, hG, abds, hp, hp.symm, ?_, ?_, ?_, ?_⟩
  · intro x
    apply H.symm.injective
    change H.symm (H (swap (H.symm (H (swap (H.symm x)))))) = H.symm x
    simp only [H.symm_apply_apply]
    exact Subtype.ext (Prod.swap_swap (H.symm x).val)
  · intro x hx
    have hz := hLs.subset (H.symm x).property
    exact hz.2.2.2 ((wL x).trans (hx.symm.trans (hvalue x)))
  · intro x
    have hz := (hLs.subset (H.symm x).property).2.2.1
    rw [wL, ← hvalue] at hz
    exact hz.symm
  · intro x y hy hne heq
    have hz := hLs.subset (H.symm x).property
    simp only [mem_ofPred_eq] at hz
    rw [wL, ← hvalue] at hz
    exact hunique x hz.1 y hy (ae4 x) hz.2.1 hne hz.2.2.2 heq hz.2.2.1
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO PoincareMT.aY.dO.afx
namespace Geometry.aaU.Stage
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
variable {M F ι : Type*} [Qd M]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
  {e : ι → Qb M F}
  {S : SimplicialComplex ℝ (V1 × V2)} {f : (V1 × V2) → M}
  {r : M → ℝ} {C : Set M} (s : Stage e S f r C)
def ehT (b : Bool) (u : V2) : s.Carrier := s.af8 (afx.endpoint b, u)
theorem ki0 (hS : S.space = afx.source) (b : Bool) :
    e5 s.charts (s.ehT b) Q2 := by
  let K := aK2.aSn a7i
  have hK := aK2.bew a7i
  have hKs : K.space = Q2 :=
    (aK2.a69 a7i).trans
      bD9
  let g : V2 →ᴬ[ℝ] (V1 × V2) :=
    (ContinuousAffineMap.const ℝ V2 (afx.endpoint b)).prod (ContinuousAffineMap.id ℝ V2)
  have hg : fF g K.space :=
    (K.wY g).afb hK
  have hmap : MapsTo g K.space S.space := by
    intro u hu
    apply hS.symm.subset
    exact ⟨sphere_subset_closedBall (aOb b), hKs.subset hu⟩
  have h := s.dYG.afH K hK hg hmap
  rw [hKs] at h
  exact h
def aRB (hS : S.space = afx.source) (b : Bool) : C(Q2, s.Carrier) :=
  ⟨fun u ↦ s.ehT b u, (s.ki0 hS b).continuousOn.domRestrict⟩
theorem e2L (hS : S.space = afx.source)
    (b : Bool) (u : Q2) : s.projection (s.aRB hS b u) = f (afx.endpoint b, u) :=
  s.source_eq _ (hS.symm.subset
    ⟨sphere_subset_closedBall (aOb b), u.property⟩)
theorem fvw (hS : S.space = afx.source) (b : Bool) :
    range (s.aRB hS b) ⊆ s.af8 '' S.space := by
  rintro x ⟨u, rfl⟩
  exact ⟨(afx.endpoint b, u), hS.symm.subset
    ⟨sphere_subset_closedBall (aOb b), u.property⟩, rfl⟩
theorem q4J (hS : S.space = afx.source)
    (b : Bool) (hinj : Function.Injective (fun u : Q2 ↦ f (afx.endpoint b, u))) :
    IsClosedEmbedding (s.aRB hS b) := by
  let : CompactSpace Q2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : V2) 1)
  apply (s.aRB hS b).continuous.isClosedEmbedding
  intro u v huv
  apply hinj
  simpa only [s.e2L hS] using congrArg s.projection huv
theorem abaf (hS : S.space = afx.source)
    (hdis : Disjoint (range (fun u : Q2 ↦ f (afx.endpoint false, u)))
      (range (fun u : Q2 ↦ f (afx.endpoint true, u)))) :
    Disjoint (range (s.aRB hS false)) (range (s.aRB hS true)) := by
  apply disjoint_left.mpr
  rintro x ⟨u, rfl⟩ ⟨v, hv⟩
  have hp := congrArg s.projection hv
  rw [s.e2L hS, s.e2L hS] at hp
  exact disjoint_left.mp hdis ⟨u, rfl⟩ ⟨v, hp⟩
end Geometry.aaU.Stage
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
variable (L : Submodule ℤ V2) {α : Type*}
  {e : α → Qb (lY (Fin 1) (Fin 2) L) V3}
  {h : Qb (V1 × V2) V3}
  (retained : aQR (Fin 1) (Fin 2) L e h)
theorem mTs
    (hsource : closedBall (0 : V1) 1 ×ˢ (univ : Set V2) ⊆ h.source)
    {f : (V1 × V2) → aIU L retained}
    (ae5 : ∀ x ∈ sphere (0 : V1) 1 ×ˢ Q2, (f x : V3) = h (coordinates x))
    (b : Bool) : Function.Injective (fun u : Q2 ↦ f (endpoint b, u)) := by
  intro u v huv
  apply (aa0y h hsource b).injective
  apply Subtype.ext
  have hv := congrArg (Subtype.val : aIU L retained → V3) huv
  rw [ae5 _ ⟨aOb b, u.property⟩,
    ae5 _ ⟨aOb b, v.property⟩] at hv
  exact hv
theorem q4K
    (hsource : closedBall (0 : V1) 1 ×ˢ (univ : Set V2) ⊆ h.source)
    {f : (V1 × V2) → aIU L retained}
    (ae5 : ∀ x ∈ sphere (0 : V1) 1 ×ˢ Q2, (f x : V3) = h (coordinates x)) :
    Disjoint (range (fun u : Q2 ↦ f (endpoint false, u)))
      (range (fun u : Q2 ↦ f (endpoint true, u))) := by
  apply disjoint_left.mpr
  rintro x ⟨u, rfl⟩ ⟨v, hv⟩
  have heq : rim h hsource true v = rim h hsource false u := by
    apply Subtype.ext
    have hh := congrArg (Subtype.val : aIU L retained → V3) hv
    rw [ae5 _ ⟨aOb true, v.property⟩,
      ae5 _ ⟨aOb false, u.property⟩] at hh
    exact hh
  exact disjoint_left.mp (aa0z h hsource)
    ⟨u, rfl⟩ ⟨v, heq⟩
variable {S : SimplicialComplex ℝ (V1 × V2)}
  {f : (V1 × V2) → aIU L retained}
  {r : aIU L retained → ℝ} {C : Set (aIU L retained)}
  (s : Geometry.aaU.Stage (fun _ : Unit ↦
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe
      (aIU L retained) (b7R L retained)) S f r C)
theorem mTt (hS : S.space = source)
    (ae5 : ∀ x ∈ sphere (0 : V1) 1 ×ˢ Q2, (f x : V3) = h (coordinates x))
    (b : Bool) (u : Q2) :
    eDe L retained (s.projection (s.aRB hS b u)) = u := by
  rw [s.e2L hS]
  exact abag L retained b u
    (ae5 _ ⟨aOb b, u.property⟩)
end PoincareMT.aY.dO.afx
end
section
open Set Geometry wZ
open PoincareMT.aY.dO.aef
namespace dO
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
def aeU (L d : ℝ) : Set C3 :=
  (Icc (-d) d ×ˢ Icc (-d) d) ×ˢ Icc 0 (4 * L)
def iU0 (L d : ℝ) : Set C3 :=
  {z | z ∈ aeU L d ∧ (|z.1.1| = d ∨ |z.1.2| = d)}
def q9f (L d : ℝ) : Set C3 :=
  {z | z ∈ aeU L d ∧ z.1 = (0, 0)}
private theorem mXJ (b : ℝ) (positive : Bool) (u : ℝ) :
    |bEe b positive u| = max |u| b := by
  cases positive <;> simp only [bEe, Bool.false_eq_true, if_false,
    if_true, height, abs_neg,
    abs_of_nonneg (le_max_of_le_left (abs_nonneg u))]
theorem iUP {L d b : ℝ} (hbd : b ≤ d) (positive : Bool) :
    MapsTo (strip b positive) (rectangle (4 * L) d) (aeU L d) := by
  intro p hp
  refine ⟨⟨hp.2, ?_⟩, hp.1⟩
  apply abs_le.mp
  change |bEe b positive p.2| ≤ d
  rw [mXJ]
  exact max_le (abs_le.mpr hp.2) hbd
private theorem abiT {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    (b : ℝ) (positive : Bool) :
    fF (strip b positive) (rectangle (4 * L) d) := by
  have afm := (aa2 (show (0 : ℝ) < 4 * L by linarith)).prod
    (aa2 (show -d < d by linarith))
  obtain ⟨_, _, _, _, _, c, hc, _⟩ := afm
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := hc
  have ht := (K.wY
    (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap).afb hK
  have hu := (K.wY
    (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap).afb hK
  have hn := (K.wY
    (-ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap).afb hK
  have habs : fF (fun p : P2 => |p.2|) K.space :=
    (hu.max hn).congr (fun p _ => (abs_eq_max_neg (a := p.2)).symm)
  have hb := (K.wY
    (ContinuousAffineMap.const ℝ P2 b)).afb hK
  have hh : fF (fun p : P2 => bEe b positive p.2) K.space := by
    cases positive
    · exact (habs.max hb).postcomp (-ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap
    · exact habs.max hb
  have h := (hu.prod_mk hh).prod_mk ht
  change fF (strip b positive) K.space at h
  simpa only [hKs, rectangle] using h
theorem mUf
    {F X ι : Type*} [Qa F] [Qc ℝ F]
    [FiniteDimensional ℝ F] [Qd X] [T2Space X]
    (e : ι → Qb X F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {L d b : ℝ} (hd : 0 < d) (oT : 4 * d < L) (hb : 0 < b) (hbd : b < d)
    (positive : Bool) (τ : C3 → X) (hτ : e5 e τ (aeU L d))
    (abD : ∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
      τ z = τ w ↔
        z.1 = w.1 ∧ (z.2 : Qe (4 * L)) = (w.2 : Qe (4 * L))) :
    ∃ (a : Qe (4 * L) × Icc (-d) d → X)
      (E : (Qe (4 * L) × Icc (-d) d) ≃ₜ m9 L d)
      (g : P2 → X),
      Topology.IsEmbedding a ∧
      Topology.IsEmbedding (fun x : m9 L d => g x) ∧
      e5 e g (m9 L d) ∧
      (∀ p, (E p : P2) = aen L (by linarith) (p.1, p.2)) ∧
      (∀ p, g (E p) = a p) ∧
      (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        a ((s : Qe (4 * L)), u) = τ ((u, bEe b positive u), s)) ∧
      g '' m9 L d = τ '' (strip b positive '' rectangle (4 * L) d) ∧
      g '' m9 L d ⊆ τ '' aeU L d ∧
      (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)),
        g (aen L (by linarith) ((s : Qe (4 * L)), -d)) =
          τ ((-d, if positive then d else -d), s) ∧
        g (aen L (by linarith) ((s : Qe (4 * L)), d)) =
          τ ((d, if positive then d else -d), s)) ∧
      (∀ x ∈ m9 L d, g x ∈ τ '' iU0 L d ↔ |depth L x| = d) ∧
      Disjoint (g '' m9 L d) (τ '' q9f L d) ∧
      m9 L d ∩ g ⁻¹' (τ '' iU0 L d) =
        frontier (m9 L d) := by
  classical
  have hL : 0 < L := by linarith
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  have hmap := iUP (L := L) hbd.le positive
  have aa9 := abiT hL hd b positive
  have iUT := aa9
  obtain ⟨K, hK, hKs, _⟩ := iUT
  have a0V : fF (strip b positive) K.space := by
    simpa only [hKs] using aa9
  have hφ : e5 e (τ ∘ strip b positive) (rectangle (4 * L) d) := by
    have h := hτ.afH K hK a0V (fun _ hx => hmap (hKs.subset hx))
    simpa only [hKs] using h
  have j6 (u : Icc (-d) d) :
      τ (strip b positive (0, u)) = τ (strip b positive (4 * L, u)) := by
    apply (abD _ (hmap ⟨⟨le_rfl, by positivity⟩, u.property⟩)
      _ (hmap ⟨⟨by positivity, le_rfl⟩, u.property⟩)).mpr
    exact ⟨rfl, by simp only [strip, AddCircle.coe_zero, AddCircle.coe_period]⟩
  let a : Qe (4 * L) × Icc (-d) d → X := fun p =>
    AddCircle.liftIco (4 * L) 0 (fun s => τ (strip b positive (s, p.2))) p.1
  have ha (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d) :
      a ((s : Qe (4 * L)), u) = τ (strip b positive (s, u)) :=
    AddCircle.gak (j6 u) hs
  have hac : Qf a := by
    apply AddCircle.gVx
      (fun p : ℝ × Icc (-d) d => τ (strip b positive (p.1, p.2)))
    exacts [hφ.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) (fun p => ⟨p.1.property, p.2.property⟩), j6]
  have hrep (z : Qe (4 * L)) :
      ∃ s ∈ Icc 0 (4 * L), (s : Qe (4 * L)) = z := by
    exact ⟨AddCircle.equivIco (4 * L) 0 z,
      ⟨(AddCircle.equivIco (4 * L) 0 z).property.1,
        by simpa only [zero_add] using (AddCircle.equivIco (4 * L) 0 z).property.2.le⟩,
      AddCircle.coe_equivIco⟩
  have hai : Function.Injective a := by
    rintro ⟨z, u⟩ ⟨w, v⟩ heq
    obtain ⟨s, hs, rfl⟩ := hrep z
    obtain ⟨t, ht, rfl⟩ := hrep w
    rw [ha s hs u, ha t ht v] at heq
    have h := (abD _ (hmap ⟨hs, u.property⟩) _ (hmap ⟨ht, v.property⟩)).mp heq
    exact Prod.ext h.2 (Subtype.ext (congrArg Prod.fst h.1))
  have iUU : Topology.IsEmbedding a := hac.isClosedEmbedding hai |>.isEmbedding
  obtain ⟨E, g, hE, hg, hgE, dJw, bDG⟩ :=
    gah lV hd oT (τ ∘ strip b positive) hφ a ha
  have kH (p : Qe (4 * L) × Icc (-d) d) :
      a p ∈ τ '' iU0 L d ↔ |(p.2 : ℝ)| = d := by
    obtain ⟨s, hs, hz⟩ := hrep p.1
    obtain ⟨z, u⟩ := p
    dsimp at hz ⊢
    subst z
    rw [ha s hs u]
    constructor
    · rintro ⟨w, ⟨hw, mXF⟩, heq⟩
      have hc := ((abD _ (hmap ⟨hs, u.property⟩) w hw).mp heq.symm).1
      have hx := congrArg (fun v : P2 => |v.1|) hc
      have hy := congrArg (fun v : P2 => |v.2|) hc
      change |(u : ℝ)| = |w.1.1| at hx
      change |bEe b positive u| = |w.1.2| at hy
      rw [mXJ] at hy
      rcases mXF with hwx | hwy
      · exact hx.trans hwx
      · have hh := hy.trans hwy
        rcases max_cases |(u : ℝ)| b with h | h
        · exact h.1.symm.trans hh
        · exact (ne_of_lt hbd (h.1.symm.trans hh)).elim
    · intro hu
      exact ⟨strip b positive (s, u), ⟨hmap ⟨hs, u.property⟩, Or.inl hu⟩, rfl⟩
  have eDE (x : P2) (hx : x ∈ m9 L d) :
      g x ∈ τ '' iU0 L d ↔ |depth L x| = d := by
    let p := E.symm ⟨x, hx⟩
    have hp : E p = ⟨x, hx⟩ := E.apply_symm_apply _
    have hv := hgE p
    rw [hp] at hv
    have ahb : depth L x = (p.2 : ℝ) := by
      have h := bpu hL
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr p.2.property) (by norm_num)) oT) p.1
      rw [← hE p, hp] at h
      exact h
    rw [hv, ahb]
    exact kH p
  have ax9 : g '' m9 L d = τ '' (strip b positive '' rectangle (4 * L) d) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      let p := E.symm ⟨x, hx⟩
      obtain ⟨s, hs, hz⟩ := hrep p.1
      have hp : E p = ⟨x, hx⟩ := E.apply_symm_apply _
      refine ⟨strip b positive (s, p.2), ⟨(s, p.2), ⟨hs, p.2.property⟩, rfl⟩, ?_⟩
      have he := hgE p
      rw [hp] at he
      rw [he]
      exact (ha s hs p.2).symm.trans (congrArg a (Prod.ext hz rfl))
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      let q : Qe (4 * L) × Icc (-d) d := ((p.1 : Qe (4 * L)), ⟨p.2, hp.2⟩)
      exact ⟨E q, (E q).property, (hgE q).trans (ha p.1 hp.1 q.2)⟩
  refine ⟨a, E, g, iUU, bDG iUU, hg, hE, hgE, ha, ax9, ?_, ?_, eDE, ?_, ?_⟩
  · rw [ax9]
    exact image_mono (image_subset_iff.mpr hmap)
  · intro s hs
    have hm := dJw s hs ⟨-d, ⟨le_rfl, by linarith⟩⟩
    have hp := dJw s hs ⟨d, ⟨by linarith, le_rfl⟩⟩
    simpa only [Function.comp_apply, strip, bEe, height,
      abs_neg, abs_of_pos hd, max_eq_left hbd.le] using And.intro hm hp
  · apply Set.disjoint_left.mpr
    intro y hy mJ
    rw [ax9] at hy
    rcases hy with ⟨_, ⟨p, hp, rfl⟩, hpy⟩
    rcases mJ with ⟨z, ⟨hz, hzero⟩, hzy⟩
    have hc := ((abD _ (hmap hp) z hz).mp (hpy.trans hzy.symm)).1
    have hh := congrArg (fun v : P2 => |v.2|) (hc.trans hzero)
    change |bEe b positive p.2| = |(0 : ℝ)| at hh
    rw [mXJ, abs_zero] at hh
    linarith [le_max_right |p.2| b]
  · have hclosed : IsClosed (m9 L d) :=
      (isClosed_Icc.prod isClosed_Icc).sdiff (isOpen_Ioo.prod isOpen_Ioo)
    ext x
    constructor
    · rintro ⟨hx, ht⟩
      exact (dhg hd (by linarith) hx).mpr ((eDE x hx).mp ht)
    · intro hx
      have ha := hclosed.closure_eq ▸ frontier_subset_closure hx
      exact ⟨ha, (eDE x ha).mpr ((dhg hd (by linarith) ha).mp hx)⟩
end dO
end
section
open Set Metric Geometry wZ
open PoincareMT.aY.dO.aef
namespace dO
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
def cWj (L d : ℝ) : Set C3 :=
  (Icc (-d) d ×ˢ Icc (-d) d) ×ˢ Icc 0 (4 * L)
def gVu (L d : ℝ) : Set C3 :=
  {z | z ∈ cWj L d ∧ (|z.1.1| = d ∨ |z.1.2| = d)}
private theorem abiz {L d : ℝ} (hL : 0 < L) (hd : 0 < d) (b : ℝ) :
    fF (strip b true) (rectangle (4 * L) d) := by
  have afm := (aa2 (show (0 : ℝ) < 4 * L by linarith)).prod
    (aa2 (show -d < d by linarith))
  obtain ⟨_, _, _, _, _, e, he, _⟩ := afm
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := he
  have ht := (K.wY
    (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap).afb hK
  have hu := (K.wY
    (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap).afb hK
  have hn := (K.wY
    (-ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap).afb hK
  have habs : fF (fun p : P2 => |p.2|) K.space :=
    (hu.max hn).congr (fun p _ => (abs_eq_max_neg (a := p.2)).symm)
  have hb := (K.wY
    (ContinuousAffineMap.const ℝ P2 b)).afb hK
  have hh : fF (fun p : P2 => max |p.2| b) K.space := habs.max hb
  have h := (hu.prod_mk hh).prod_mk ht
  change fF (strip b true) K.space at h
  simpa only [hKs, rectangle] using h
theorem abiA
    {F X ι : Type*} [Qa F] [Qc ℝ F]
    [FiniteDimensional ℝ F] [Qd X] [T2Space X]
    (e : ι → Qb X F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {L d b : ℝ} (hd : 0 < d) (oT : 4 * d < L) (hb : 0 < b) (hbd : b < d)
    (τ : C3 → X) (hτ : e5 e τ (cWj L d))
    (abD : ∀ z ∈ cWj L d, ∀ w ∈ cWj L d,
      τ z = τ w ↔
        (z.1 = w.1 ∧ (z.2 : Qe (4 * L)) = (w.2 : Qe (4 * L))) ∨
        (z.1 = (w.1.1, -w.1.2) ∧
          (z.2 : Qe (4 * L)) = ((w.2 + 2 * L : ℝ) : Qe (4 * L)))) :
    ∃ (a : Qe (4 * L) × Icc (-d) d → X)
      (E : (Qe (4 * L) × Icc (-d) d) ≃ₜ m9 L d)
      (g : P2 → X),
      Topology.IsEmbedding a ∧
      Topology.IsEmbedding (fun x : m9 L d => g x) ∧
      e5 e g (m9 L d) ∧
      (∀ p, (E p : P2) = aen L (by linarith) (p.1, p.2)) ∧
      (∀ p, g (E p) = a p) ∧
      (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        a ((s : Qe (4 * L)), u) = τ ((u, max |(u : ℝ)| b), s)) ∧
      g '' m9 L d = τ '' (strip b true '' rectangle (4 * L) d) ∧
      (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)),
        g (aen L (by linarith) ((s : Qe (4 * L)), -d)) = τ ((-d, d), s) ∧
        g (aen L (by linarith) ((s : Qe (4 * L)), d)) = τ ((d, d), s)) ∧
      (∀ p : Qe (4 * L) × Icc (-d) d,
        a p ∈ τ '' gVu L d ↔ |(p.2 : ℝ)| = d) ∧
      (∀ x ∈ m9 L d, g x ∈ τ '' gVu L d ↔ |depth L x| = d) ∧
      m9 L d ∩ g ⁻¹' (τ '' gVu L d) =
        frontier (m9 L d) := by
  classical
  have hL : 0 < L := by linarith
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  have hmap : MapsTo (strip b true) (rectangle (4 * L) d) (cWj L d) := by
    intro p hp
    change ((p.2 ∈ Icc (-d) d) ∧ max |p.2| b ∈ Icc (-d) d) ∧ p.1 ∈ Icc 0 (4 * L)
    exact ⟨⟨hp.2, ⟨by linarith [le_max_right |p.2| b],
      max_le (abs_le.mpr hp.2) hbd.le⟩⟩, hp.1⟩
  have aa9 := abiz hL hd b
  have iUT := aa9
  obtain ⟨K, hK, hKs, _⟩ := iUT
  have a0V : fF (strip b true) K.space := by
    simpa only [hKs] using aa9
  have hφ : e5 e (τ ∘ strip b true) (rectangle (4 * L) d) := by
    have h := hτ.afH K hK a0V (fun _ hx => hmap (hKs.subset hx))
    simpa only [hKs] using h
  have j6 (u : Icc (-d) d) : τ (strip b true (0, u)) = τ (strip b true (4 * L, u)) := by
    apply (abD _ (hmap ⟨⟨le_rfl, by positivity⟩, u.property⟩)
      _ (hmap ⟨⟨by positivity, le_rfl⟩, u.property⟩)).mpr
    exact Or.inl ⟨rfl, by simp only [strip, AddCircle.coe_zero, AddCircle.coe_period]⟩
  let a : Qe (4 * L) × Icc (-d) d → X := fun p =>
    AddCircle.liftIco (4 * L) 0 (fun s => τ (strip b true (s, p.2))) p.1
  have ha (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d) :
      a ((s : Qe (4 * L)), u) = τ (strip b true (s, u)) :=
    AddCircle.gak (j6 u) hs
  have hac : Qf a := by
    apply AddCircle.gVx
      (fun p : ℝ × Icc (-d) d => τ (strip b true (p.1, p.2)))
    exacts [hφ.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) (fun p => ⟨p.1.property, p.2.property⟩), j6]
  have hrep (z : Qe (4 * L)) :
      ∃ s ∈ Icc 0 (4 * L), (s : Qe (4 * L)) = z := by
    exact ⟨AddCircle.equivIco (4 * L) 0 z,
      ⟨(AddCircle.equivIco (4 * L) 0 z).property.1,
        by simpa only [zero_add] using (AddCircle.equivIco (4 * L) 0 z).property.2.le⟩,
      AddCircle.coe_equivIco⟩
  have hai : Function.Injective a := by
    rintro ⟨z, u⟩ ⟨w, v⟩ heq
    obtain ⟨s, hs, rfl⟩ := hrep z
    obtain ⟨t, ht, rfl⟩ := hrep w
    rw [ha s hs u, ha t ht v] at heq
    rcases (abD _ (hmap ⟨hs, u.property⟩) _ (hmap ⟨ht, v.property⟩)).mp heq with h | h
    · exact Prod.ext h.2 (Subtype.ext (congrArg Prod.fst h.1))
    · have he := congrArg Prod.snd h.1
      change max |(u : ℝ)| b = -max |(v : ℝ)| b at he
      linarith [le_max_right |(u : ℝ)| b, le_max_right |(v : ℝ)| b]
  have iUU : Topology.IsEmbedding a := hac.isClosedEmbedding hai |>.isEmbedding
  obtain ⟨E, g, hE, hg, hgE, dJw, bDG⟩ :=
    gah lV hd oT (τ ∘ strip b true) hφ a ha
  have kH (p : Qe (4 * L) × Icc (-d) d) :
      a p ∈ τ '' gVu L d ↔ |(p.2 : ℝ)| = d := by
    obtain ⟨s, hs, hz⟩ := hrep p.1
    obtain ⟨z, u⟩ := p
    dsimp at hz ⊢
    subst z
    rw [ha s hs u]
    constructor
    · rintro ⟨w, ⟨hw, mXF⟩, heq⟩
      have aae : |(u : ℝ)| = |w.1.1| ∧ max |(u : ℝ)| b = |w.1.2| := by
        rcases (abD _ (hmap ⟨hs, u.property⟩) w hw).mp heq.symm with h | h
        · have hx := congrArg Prod.fst h.1
          have hy := congrArg Prod.snd h.1
          change (u : ℝ) = w.1.1 at hx
          change max |(u : ℝ)| b = w.1.2 at hy
          exact ⟨congrArg abs hx, by rw [← hy, abs_of_nonneg (le_max_of_le_left (abs_nonneg _))]⟩
        · have hx := congrArg Prod.fst h.1
          have hy := congrArg Prod.snd h.1
          change (u : ℝ) = w.1.1 at hx
          change max |(u : ℝ)| b = -w.1.2 at hy
          exact ⟨congrArg abs hx, by
            have h := congrArg abs hy
            simpa only [abs_neg, abs_of_nonneg (le_max_of_le_left (abs_nonneg (u : ℝ)))] using h⟩
      rcases mXF with hx | hy
      · exact aae.1.trans hx
      · have hh := aae.2.trans hy
        rcases max_cases |(u : ℝ)| b with h | h
        · exact h.1.symm.trans hh
        · exact (ne_of_lt hbd (h.1.symm.trans hh)).elim
    · intro hu
      exact ⟨strip b true (s, u), ⟨hmap ⟨hs, u.property⟩, Or.inl hu⟩, rfl⟩
  have eDE (x : P2) (hx : x ∈ m9 L d) :
      g x ∈ τ '' gVu L d ↔ |depth L x| = d := by
    let p := E.symm ⟨x, hx⟩
    have hp : E p = ⟨x, hx⟩ := E.apply_symm_apply _
    have hv := hgE p
    rw [hp] at hv
    have ahb : depth L x = (p.2 : ℝ) := by
      have h := bpu hL
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr p.2.property) (by norm_num)) oT) p.1
      rw [← hE p, hp] at h
      exact h
    rw [hv, ahb]
    exact kH p
  refine ⟨a, E, g, iUU, bDG iUU, hg, hE, hgE, ha, ?_, ?_, kH, eDE, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      let p := E.symm ⟨x, hx⟩
      obtain ⟨s, hs, hz⟩ := hrep p.1
      have hp : E p = ⟨x, hx⟩ := E.apply_symm_apply _
      refine ⟨strip b true (s, p.2), ⟨(s, p.2), ⟨hs, p.2.property⟩, rfl⟩, ?_⟩
      have he := hgE p
      rw [hp] at he
      rw [he]
      exact (ha s hs p.2).symm.trans (congrArg a (Prod.ext hz rfl))
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      let q : Qe (4 * L) × Icc (-d) d := ((p.1 : Qe (4 * L)), ⟨p.2, hp.2⟩)
      exact ⟨E q, (E q).property, (hgE q).trans (ha p.1 hp.1 q.2)⟩
  · intro s hs
    have hm := dJw s hs ⟨-d, ⟨le_rfl, by linarith⟩⟩
    have hp := dJw s hs ⟨d, ⟨by linarith, le_rfl⟩⟩
    simpa only [Function.comp_apply, strip, bEe, Bool.true_eq, if_true, height,
      abs_neg, abs_of_pos hd, max_eq_left hbd.le] using And.intro hm hp
  · have hclosed : IsClosed (m9 L d) :=
      (isClosed_Icc.prod isClosed_Icc).sdiff (isOpen_Ioo.prod isOpen_Ioo)
    ext x
    constructor
    · rintro ⟨hx, ht⟩
      exact (dhg hd (by linarith) hx).mpr ((eDE x hx).mp ht)
    · intro hx
      have ha := hclosed.closure_eq ▸ frontier_subset_closure hx
      exact ⟨ha, (eDE x ha).mpr ((dhg hd (by linarith) ha).mp hx)⟩
end dO
end
section
open Set Geometry wZ
namespace dO
theorem c4T {L d : ℝ}
    (hd : 0 < d) (oT : 4 * d < L) :
    ∃ K : SimplicialComplex ℝ (ℝ × ℝ), K.faces.Finite ∧ K.space = m9 L d := by
  have aqP (i : Fin 4) : ∃ K : SimplicialComplex ℝ (ℝ × ℝ),
      K.faces.Finite ∧ K.space = bnF L d i := by
    obtain ⟨c, hc, _⟩ := gai hd oT i
    obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := hc.symm
    exact ⟨K, hK, hKs⟩
  choose K hK hKs using aqP
  obtain ⟨A, hA, hAs, _⟩ := SimplicialComplex.bcW K hK
  refine ⟨A, hA, hAs.trans ?_⟩
  simp only [hKs]
  rw [← gaj hd.le (show 2 * d < L by linarith)]
  ext x
  simp [Fin.exists_fin_succ, or_assoc, bnF]
theorem ax1 {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L)
    (s : Qe (4 * L)) (u : Icc (-d) d) :
    aen L (by linarith) (s, u) ∈ m9 L d := by
  apply arO.mpr
  rw [bpu (by linarith)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr u.property) (by norm_num)) oT)]
  exact u.property
theorem df9
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L)
    (φ : (ℝ × ℝ) → E) (hφ : fF φ (rectangle (4 * L) d))
    (abD : ∀ x ∈ rectangle (4 * L) d, ∀ y ∈ rectangle (4 * L) d,
      φ x = φ y ↔ x.2 = y.2 ∧
        (x.1 : Qe (4 * L)) = (y.1 : Qe (4 * L))) :
    ∃ c : m9 L d ≃ₜ (φ '' rectangle (4 * L) d),
      c.f8 ∧ c.symm.f8 ∧
      (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        (c ⟨aen L (by linarith) ((s : Qe (4 * L)), u),
          ax1 hd oT _ u⟩ : E) = φ (s, u)) ∧
      ∀ p : m9 L d, ∀ s ∈ Icc 0 (4 * L),
        (p : ℝ × ℝ) = aen L (by linarith)
          ((s : Qe (4 * L)), depth L p) →
        (c p : E) = φ (s, depth L p) := by
  classical
  have hL : 0 < L := by linarith
  let : Fact (0 < 4 * L) := ⟨by positivity⟩
  have j6 (u : Icc (-d) d) : φ (0, u) = φ (4 * L, u) :=
    (abD _ ⟨⟨le_rfl, by positivity⟩, u.property⟩
      _ ⟨⟨by positivity, le_rfl⟩, u.property⟩).mpr
        ⟨rfl, by simp only [AddCircle.coe_zero, AddCircle.coe_period]⟩
  let a : Qe (4 * L) × Icc (-d) d → E := fun p ↦
    AddCircle.liftIco (4 * L) 0 (fun s ↦ φ (s, p.2)) p.1
  have ha (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d) :
      a ((s : Qe (4 * L)), u) = φ (s, u) :=
    AddCircle.gak (j6 u) hs
  have hac : Qf a := by
    apply AddCircle.gVx
      (fun p : ℝ × Icc (-d) d ↦ φ (p.1, p.2))
    exacts [hφ.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) (fun p ↦ ⟨p.1.property, p.2.property⟩), j6]
  have hrep (z : Qe (4 * L)) : ∃ s ∈ Icc 0 (4 * L), (s : Qe (4 * L)) = z := by
    exact ⟨AddCircle.equivIco (4 * L) 0 z,
      ⟨(AddCircle.equivIco (4 * L) 0 z).property.1,
        by simpa only [zero_add] using (AddCircle.equivIco (4 * L) 0 z).property.2.le⟩,
      AddCircle.coe_equivIco⟩
  have hai : Function.Injective a := by
    rintro ⟨z, u⟩ ⟨w, v⟩ h
    obtain ⟨s, hs, rfl⟩ := hrep z
    obtain ⟨t, ht, rfl⟩ := hrep w
    rw [ha s hs u, ha t ht v] at h
    obtain ⟨huv, hst⟩ := (abD _ ⟨hs, u.property⟩ _ ⟨ht, v.property⟩).mp h
    exact Prod.ext hst (Subtype.ext huv)
  let e : Unit → Qb E E := fun _ ↦ OpenPartialHomeomorph.refl E
  have lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E := by
    intro i j
    exact StructureGroupoid.trans _ (StructureGroupoid.symm _
      (StructureGroupoid.id_mem _)) (StructureGroupoid.id_mem _)
  obtain ⟨K, hK, hKs, bG5⟩ := hφ
  have hφPL : e5 e φ (rectangle (4 * L) d) := by
    have hh := cwN (e := e) K hK
      (show fF φ K.space from ⟨K, hK, rfl, bG5⟩) ()
      (fun _ _ ↦ mem_univ _)
    simpa only [e, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply,
      Function.id_comp, hKs] using hh
  obtain ⟨A, g, hA, abw, hgA, dJw, bDG⟩ :=
    gah lV hd oT φ hφPL a ha
  have abiW := bDG ((hac.isClosedEmbedding hai).isEmbedding)
  obtain ⟨J, hJ, hJs⟩ := c4T hd oT
  have hg : fF g (m9 L d) := by
    have hh := (hJs.symm ▸ abw).dIF lV J hJ ()
      (fun _ _ ↦ mem_univ _)
    simpa only [e, OpenPartialHomeomorph.refl_apply, Function.id_comp, hJs] using hh
  have hgi : InjOn g (m9 L d) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (abiW.injective (show
      (fun p : m9 L d ↦ g p) ⟨x, hx⟩ =
        (fun p : m9 L d ↦ g p) ⟨y, hy⟩ from hxy))
  have himage : g '' m9 L d = φ '' rectangle (4 * L) d := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨s, hs, hxval⟩ := a4R hd oT ⟨x, hx⟩
      have hu := arO.mp hx
      exact ⟨(s, depth L x), ⟨hs, hu⟩,
        (dJw s hs ⟨depth L x, hu⟩).symm.trans (congrArg g hxval.symm)⟩
    · rintro ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
      exact ⟨A ((s : Qe (4 * L)), ⟨u, hu⟩),
        (A ((s : Qe (4 * L)), ⟨u, hu⟩)).property,
        (hgA _).trans (ha s hs ⟨u, hu⟩)⟩
  obtain ⟨c, hc, azf⟩ := hg.akI hgi
  let c' := c.trans (Homeomorph.setCongr himage)
  have hc' : c'.f8 := by
    obtain ⟨f, hf, aeh⟩ := hc
    exact ⟨f, hf, aeh⟩
  refine ⟨c', hc', hc'.symm, ?_, ?_⟩
  · intro s hs u
    exact (azf _).trans (dJw s hs u)
  · intro p s hs hp
    exact (azf p).trans ((congrArg g hp).trans
      (dJw s hs ⟨depth L p, arO.mp p.property⟩))
end dO
end
section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem q9p
    {Y : Type} [Qa Y] [Qc ℝ Y] [FiniteDimensional ℝ Y]
    {α β : Type} [Fintype α] [Fintype β]
    (C0 : Set V3) (hC : Qh C0) (hcv : Convex ℝ C0)
    (hC0 : (0 : V3) ∈ interior C0) (L : β → V3 →ₗ[ℝ] ℝ)
    (hrep : C0 = {x | ∀ j, L j x ≤ 1})
    (a : Y →ᴬ[ℝ] V3) (r : V3 →ᴬ[ℝ] Y) (hleft : Function.LeftInverse r a)
    (ha0 : a 0 = 0) (cuts : α → Y →ₗ[ℝ] ℝ)
    (hpos : ∃ v : Y, ∀ i, 0 < cuts i v) :
    c8 Y {w | a w ∈ C0 ∧ ∀ i, 0 ≤ cuts i w}
      {w | (a w ∈ C0 ∧ ∀ i, 0 ≤ cuts i w) ∧
        (a w ∈ frontier C0 ∨ ∃ i, cuts i w = 0)} := by
  classical
  have hright : LeftInvOn a r (range a) := by rintro _ ⟨w, rfl⟩; rw [hleft w]
  have hrange : range a = {x | a (r x) = x} :=
    Set.ext fun x => ⟨fun hx => hright hx, fun hx => ⟨r x, hx⟩⟩
  have hclosed : IsClosed (range a) := by
    rw [hrange]
    exact isClosed_eq (a.continuous.comp r.continuous) continuous_id
  have him : r '' (C0 ∩ range a) = a ⁻¹' C0 := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      change a (r x) ∈ C0
      rw [hright hx.2]
      exact hx.1
    · exact fun hw => ⟨a w, ⟨hw, mem_range_self w⟩, hleft w⟩
  have bxj : Qh (a ⁻¹' C0) := him ▸ (hC.inter_right hclosed).image r.continuous
  have hz : (0 : Y) ∈ interior (a ⁻¹' C0) := by
    apply preimage_interior_subset_interior_preimage a.continuous
    change a 0 ∈ interior C0
    rw [ha0]
    exact hC0
  obtain ⟨v, hv⟩ := hpos
  have hnonzero (i : α) : cuts i ≠ 0 := by
    intro he
    have h := hv i
    rw [he, LinearMap.zero_apply] at h
    exact (lt_irrefl _ h)
  let Q : Set Y := {w | ∀ i, 0 ≤ cuts i w}
  have hQc : IsClosed Q := by
    simp only [Q, ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le continuous_const (cuts i).continuous_of_finiteDimensional
  have hQi : interior Q = {w | ∀ i, 0 < cuts i w} := by
    have h := eCy (fun i => -(cuts i).toAffineMap)
      (fun i => by simpa using hnonzero i)
    simpa only [Q, AffineMap.coe_neg, Pi.neg_apply, LinearMap.coe_toAffineMap,
      neg_nonpos, neg_lt_zero] using h
  let T0 := a ⁻¹' C0 ∩ Q
  have hTc : Qh T0 := bxj.inter_right hQc
  have hTi : interior T0 = a ⁻¹' interior C0 ∩ {w | ∀ i, 0 < cuts i w} := by
    change interior (a ⁻¹' C0 ∩ Q) = _
    rw [interior_inter, a.mXN hcv ⟨0, ha0.symm ▸ hC0⟩, hQi]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hz
  let t := ε / (‖v‖ + 1)
  have ht : 0 < t := div_pos hε (by positivity)
  have htv : t * ‖v‖ < ε := by
    change ε / (‖v‖ + 1) * ‖v‖ < ε
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  have hw : t • v ∈ interior (a ⁻¹' C0) := by
    apply hball
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact htv
  have hne : (interior T0).Nonempty := by
    refine ⟨t • v, ?_⟩
    change t • v ∈ interior (a ⁻¹' C0 ∩ Q)
    rw [interior_inter, hQi]
    exact ⟨hw, fun i => by simpa only [map_smul, smul_eq_mul] using mul_pos ht (hv i)⟩
  let forms : Finset (Y →ᵃ[ℝ] ℝ) :=
    Finset.univ.image (fun i => (L i).toAffineMap.comp a.toAffineMap - AffineMap.const ℝ Y 1) ∪
      Finset.univ.image (fun i => -(cuts i).toAffineMap)
  have cmr : T0 = {w | ∀ A ∈ forms, A w ≤ 0} := by
    ext w
    simp only [T0, mem_inter_iff, mem_preimage, hrep, Q, mem_ofPred_eq, forms,
      Finset.forall_mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, AffineMap.coe_sub, Pi.sub_apply,
      AffineMap.comp_apply, AffineMap.const_apply, LinearMap.coe_toAffineMap,
      AffineMap.coe_neg, Pi.neg_apply, sub_nonpos, neg_nonpos]
    rfl
  have hb := e11 hTc forms cmr hne
  have cW : frontier T0 = {w | w ∈ T0 ∧
      (a w ∈ frontier C0 ∨ ∃ i, cuts i w = 0)} := by
    rw [frontier, hTc.isClosed.closure_eq, hTi]
    ext w
    constructor
    · rintro ⟨hwT, hn⟩
      refine ⟨hwT, ?_⟩
      by_cases hi : a w ∈ interior C0
      · obtain ⟨i, hni⟩ := not_forall.mp (fun h => hn ⟨hi, h⟩)
        exact Or.inr ⟨i, le_antisymm (not_lt.mp hni) (hwT.2 i)⟩
      · exact Or.inl ⟨hC.isClosed.closure_eq.symm ▸ hwT.1, hi⟩
    · rintro ⟨hwT, hb | ⟨i, hi⟩⟩
      · exact ⟨hwT, fun h => hb.2 h.1⟩
      · exact ⟨hwT, fun h => (lt_irrefl (0 : ℝ)) (hi ▸ h.2 i)⟩
  rw [cW] at hb
  convert hb using 1 <;> ext w <;>
    simp only [T0, Q, mem_inter_iff, mem_preimage, mem_ofPred_eq]
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {M ι : Type*} [Qd M]
  {e : ι → Qb M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
theorem bBs.iUG
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V2} (hK₀ : K₀ ≤ K)
    {face : Finset V2} (n8 : face ∈ K.faces)
    (hsucc : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V2))
    {j ajg : V2 → t.Carrier} (hji : InjOn j K.space)
    {Q : Qb t.Carrier V3}
    (hjQ : MapsTo j (convexHull ℝ (face : Set V2)) Q.source)
    {B : Qb s.Carrier V3}
    (hval : ∀ z, Q z = B (step.projection (step.inclusion z)))
    (hmaps : MapsTo (step.projection ∘ step.inclusion) Q.source B.source)
    {J : SimplicialComplex ℝ V3} {U : K.faces → Set t.Carrier}
    {R wS : Set M} {boundary : Bool}
    (motion : bBs step K K₀ K₁ j Q B J U R wS boundary)
    (hold : EqOn ajg j K₀.space)
    (hnext : EqOn ajg (motion.ambient 1 ∘ j) K₁.space)
    (old : K₀.faces) {x y : V2}
    (hx : x ∈ convexHull ℝ (face : Set V2)) (ajL : x ∉ K₀.space)
    (hy : y ∈ convexHull ℝ (old.val : Set V2))
    (hpair : step.projection (step.inclusion (ajg x)) =
      step.projection (step.inclusion (ajg y))) :
    ajg x ∈ Q.source ∧ step.projection (step.inclusion (ajg y)) ∈ B.source ∧
      Q (ajg x) = B (step.projection (step.inclusion (ajg y))) ∧
      Q (ajg x) ∈ motion.support.space ∧
      Q (ajg x) ∈ motion.coordinates.map 1 '' motion.source.space ∧
      Q (ajg x) ∉ motion.bQZ.space ∧
      Q (ajg x) ∈ (motion.targets old).space := by
  have aPb : x ∈ K₁.space := hsucc.symm.subset (Or.inr hx)
  have hxQ := hjQ hx
  have hxC : Q (j x) ∈ motion.support.space :=
    interior_subset (motion.ehh x aPb ajL)
  have hvalue : Q (ajg x) = motion.coordinates.map 1 (Q (j x)) :=
    motion.c48 hnext aPb hxQ hxC
  have hwC : Q (ajg x) ∈ motion.support.space := by
    rw [hvalue]
    exact (motion.coordinates.carrier 1).subset
      (mem_image_of_mem (motion.coordinates.map 1) hxC)
  have dIG : ajg x = Q.symm (motion.coordinates.map 1 (Q (j x))) :=
    (hnext aPb).trans (motion.dgU 1 hxQ)
  have cVN : ajg x ∈ Q.source := by
    rw [dIG]
    apply Q.map_target
    apply motion.cVO
    rwa [← hvalue]
  have hyB : step.projection (step.inclusion (ajg y)) ∈ B.source := by
    rw [← hpair]
    exact hmaps cVN
  have agh : Q (ajg x) = B (step.projection (step.inclusion (ajg y))) := by
    rw [hval, hpair]
  refine ⟨cVN, hyB, agh, hwC, ?_, ?_, ?_⟩
  · refine ⟨Q (j x), ?_, hvalue.symm⟩
    rw [motion.ayU]
    exact ⟨⟨j x, ⟨mem_image_of_mem j aPb, hxQ⟩, rfl⟩, hxC⟩
  · intro aZh
    have hfix : motion.coordinates.map 1 (Q (ajg x)) = Q (ajg x) :=
      motion.coordinates.a4Q 1 (Q (ajg x)) aZh
    have aap : Q (j x) = Q (ajg x) := (motion.coordinates.map 1).injective
      (hvalue.symm.trans hfix.symm)
    rw [motion.ci5] at aZh
    obtain ⟨⟨v, ⟨⟨cwP, iUH, rfl⟩, dIH⟩, jU⟩, _⟩ := aZh
    have hjx : j x = j cwP := Q.injOn hxQ dIH (aap.trans jU.symm)
    have hxx : x = cwP := hji (K.convexHull_subset_space n8 hx)
      (SimplicialComplex.zV hK₀ iUH) hjx
    exact ajL (hxx.symm ▸ iUH)
  · rw [motion.dII hold old]
    exact ⟨⟨step.projection (step.inclusion (ajg y)),
      ⟨mem_image_of_mem ((step.projection ∘ step.inclusion) ∘ ajg) hy, hyB⟩,
      agh.symm⟩, hwC⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {M ι : Type*} [Qd M]
  {e : ι → Qb M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
theorem bBs.iQM
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V2} (hK : K.faces.Finite) (hK₀ : K₀ ≤ K)
    {face : Finset V2} (n8 : face ∈ K.faces)
    (hsucc : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V2))
    {j : V2 → t.Carrier} (hj : e5 t.charts j K.space)
    {Q : Qb t.Carrier V3}
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ jz V3)
    {B : Qb s.Carrier V3} {J : SimplicialComplex ℝ V3}
    {U : K.faces → Set t.Carrier} {R wS : Set M} {boundary : Bool}
    (motion : bBs step K K₀ K₁ j Q B J U R wS boundary)
    (A : SimplicialComplex ℝ V2) (hA : A.space = Metric.sphere (0 : V2) 1)
    (old : K₀.faces)
    (hmarked : boundary = true → face ∈ A.faces ∧ old.val ∈ A.faces) :
    ∃ T : Finset (AffineSubspace ℝ V3),
      (∀ L ∈ T,
        (∃ a b : Finset V3, a ∈ motion.aJV.faces ∧
          b ∈ (motion.targets old).faces ∧
          L = affineSpan ℝ (motion.coordinates.map 1 '' (a : Set V3)) ⊓
            affineSpan ℝ (b : Set V3)) ∧
        Module.finrank ℝ L.direction ≤ 1 ∧
        (boundary = true → Module.finrank ℝ L.direction = 0) ∧
        ((face.card ≤ 2 ∨ old.val.card ≤ 2) → Module.finrank ℝ L.direction = 0)) ∧
      ∀ w ∈ motion.coordinates.map 1 '' motion.source.space,
        w ∉ motion.bQZ.space → w ∈ (motion.targets old).space →
        ∃ L ∈ T, w ∈ L := by
  classical
  let candidates : Set (Finset V3 × Finset V3) :=
    motion.aJV.faces ×ˢ (motion.targets old).faces
  let overlap (p : Finset V3 × Finset V3) : AffineSubspace ℝ V3 :=
    affineSpan ℝ (motion.coordinates.map 1 '' (p.1 : Set V3)) ⊓
      affineSpan ℝ (p.2 : Set V3)
  let good : Set (Finset V3 × Finset V3) := candidates ∩
    {p | Module.finrank ℝ (overlap p).direction ≤ 1 ∧
      (boundary = true → Module.finrank ℝ (overlap p).direction = 0) ∧
      ((face.card ≤ 2 ∨ old.val.card ≤ 2) →
        Module.finrank ℝ (overlap p).direction = 0)}
  have hfinite : candidates.Finite :=
    (motion.duy.subset motion.cw6).prod (motion.cMA old)
  have adX : good.Finite := hfinite.subset inter_subset_left
  let T := (adX.image overlap).toFinset
  refine ⟨T, ?_, ?_⟩
  · intro L hL
    obtain ⟨p, hp, rfl⟩ := (adX.image overlap).mem_toFinset.mp hL
    exact ⟨⟨p.1, p.2, hp.1.1, hp.1.2, rfl⟩, hp.2⟩
  · intro w hsource hfree htarget
    obtain ⟨a, b, ha, ha0, hb, hwa, hwb, _, cpK, hrank⟩ :=
      motion.f9L old hsource hfree htarget
    obtain ⟨_, _, _, _, hbound⟩ :=
      motion.e3a hK n8 hsucc hj hQ
    have e3H := motion.aa1T A hA n8
      (hK₀ old.property) hmarked (hbound a ha ha0).2 cpK hrank
    have mZP : (a, b) ∈ good :=
      ⟨⟨ha, hb⟩, e3H.2.2.1, e3H.2.2.2.1, e3H.2.2.2.2.1⟩
    refine ⟨overlap (a, b), (adX.image overlap).mem_toFinset.mpr
      (mem_image_of_mem overlap mZP), ?_⟩
    exact ⟨convexHull_subset_affineSpan
      (s := motion.coordinates.map 1 '' (a : Set V3)) (intrinsicInterior_subset hwa),
      convexHull_subset_affineSpan (s := (b : Set V3)) (intrinsicInterior_subset hwb)⟩
end Geometry.aaU
end
section
open Set Geometry aDv
namespace PoincareMT.aY.dO.c5c
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range atV)
local notation "TL" => convexHull ℝ (range aON)
local notation "T" => (TR ∪ TL : Set P2)
variable {EA EM EC X : Type*}
  [Qa EA] [Qc ℝ EA]
  [Qa EM] [Qc ℝ EM]
  [Qa EC] [Qc ℝ EC]
  {SA : Set EA} {SM : Set EM} {SC : Set EC} {a4V : Set P2}
  {pA : I01 → EA} {pL pR : I01 → EM} {pC : I01 → EC}
  {bgp bc3 : I01 → a4V}
  {fA : EA → X} {fL : P2 → X} {fM : EM → X} {fR : P2 → X} {fC : EC → X}
  {g : V2 → X}
  (s : c5c SA SM SC a4V pA pL pR pC bgp bc3
    fA fL fM fR fC g)
theorem iRK (x : SA) (y : a4V) :
    s.jA x = s.jL y ↔ ∃! t : I01, (x : EA) = pA t ∧ y = bc3 t := by
  have heq : s.jA x = s.jL y ↔ (s.nA x : P2) = s.nL y := by
    constructor
    · intro h
      have h1 := s.H.symm.injective (Subtype.ext h)
      have h2 := (bh5 s.mR).injective h1
      have h3 := (bh5 s.aPn).injective h2
      exact congrArg Subtype.val ((bh5 s.mL).injective h3)
    · intro h
      exact congrArg (fun z : T ↦ (s.H.symm (aBs s.mR
        (aBs s.aPn (aBs s.mL z))) : V2)) (Subtype.ext h)
  exact heq.trans (s.gT3 x y)
theorem f8T (x : a4V) (y : SM) :
    s.jL x = s.jM y ↔ ∃! t : I01, x = bgp t ∧ (y : EM) = pL t := by
  have heq : s.jL x = s.jM y ↔ (s.mL (a2i s.nL x) : P2) = s.nM y := by
    constructor
    · intro h
      have h1 := s.H.symm.injective (Subtype.ext h)
      have h2 := (bh5 s.mR).injective h1
      exact congrArg Subtype.val ((bh5 s.aPn).injective h2)
    · intro h
      exact congrArg (fun z : T ↦ (s.H.symm (aBs s.mR
        (aBs s.aPn z)) : V2)) (Subtype.ext h)
  rw [heq, s.f8P]
  apply existsUnique_congr
  intro t
  constructor
  · rintro ⟨h, hy⟩
    exact ⟨s.nL.injective (Subtype.ext h), hy⟩
  · rintro ⟨rfl, hy⟩
    exact ⟨rfl, hy⟩
theorem f8U (x : SM) (y : a4V) :
    s.jM x = s.jR y ↔ ∃! t : I01, (x : EM) = pR t ∧ y = bgp t := by
  have heq : s.jM x = s.jR y ↔ (s.aPn (a2i s.nM x) : P2) = s.nR y := by
    constructor
    · intro h
      have h1 := s.H.symm.injective (Subtype.ext h)
      exact congrArg Subtype.val ((bh5 s.mR).injective h1)
    · intro h
      exact congrArg (fun z : T ↦ (s.H.symm (aBs s.mR z) : V2)) (Subtype.ext h)
  rw [heq, s.ehB]
  apply existsUnique_congr
  intro t
  constructor
  · rintro ⟨h, hy⟩
    exact ⟨congrArg Subtype.val (s.nM.injective (Subtype.ext h)), hy⟩
  · rintro ⟨h, hy⟩
    exact ⟨congrArg (fun z : SM ↦ (s.nM z : P2)) (Subtype.ext h), hy⟩
theorem iRL (x : a4V) (y : SC) :
    s.jR x = s.jC y ↔ ∃! t : I01, x = bc3 t ∧ (y : EC) = pC t := by
  have heq : s.jR x = s.jC y ↔ (s.mR (a2i s.nR x) : P2) = s.nC y := by
    constructor
    · intro h
      exact congrArg Subtype.val (s.H.symm.injective (Subtype.ext h))
    · intro h
      exact congrArg (fun z : T ↦ (s.H.symm z : V2)) (Subtype.ext h)
  rw [heq, s.dYR]
  apply existsUnique_congr
  intro t
  constructor
  · rintro ⟨h, hy⟩
    exact ⟨s.nR.injective (Subtype.ext h), hy⟩
  · rintro ⟨rfl, hy⟩
    exact ⟨rfl, hy⟩
theorem aa47 (amI : Disjoint (range bgp) (range bc3)) :
    Disjoint (range s.jA) (range s.jM) := by
  apply disjoint_left.mpr
  rintro z ⟨x, rfl⟩ ⟨y, hy⟩
  have h1 := s.H.symm.injective (Subtype.ext hy.symm)
  have h2 := (bh5 s.mR).injective h1
  have h3 := congrArg Subtype.val ((bh5 s.aPn).injective h2)
  obtain ⟨t, ht, _⟩ := (s.f8P (aBs s.nA x) y).mp h3
  obtain ⟨u, hu, _⟩ := (s.gT3 x (bgp t)).mp ht.1
  exact disjoint_left.mp amI ⟨t, rfl⟩ ⟨u, hu.2.symm⟩
theorem aa48 (amI : Disjoint (range bgp) (range bc3)) :
    Disjoint (range s.jA) (range s.jC) := by
  apply disjoint_left.mpr
  rintro z ⟨x, rfl⟩ ⟨y, hy⟩
  have h1 := congrArg Subtype.val (s.H.symm.injective (Subtype.ext hy.symm))
  obtain ⟨t, ht, _⟩ := (s.dYR
    (aBs s.aPn (aBs s.mL (aBs s.nA x))) y).mp h1
  obtain ⟨u, hu, _⟩ := (s.ehB
    (aBs s.mL (aBs s.nA x)) (bc3 t)).mp ht.1
  exact disjoint_left.mp amI ⟨u, hu.2.symm⟩ ⟨t, rfl⟩
theorem aa49 (amI : Disjoint (range bgp) (range bc3)) :
    Disjoint (range s.jM) (range s.jC) := by
  apply disjoint_left.mpr
  rintro z ⟨x, rfl⟩ ⟨y, hy⟩
  have h1 := congrArg Subtype.val (s.H.symm.injective (Subtype.ext hy.symm))
  obtain ⟨t, ht, _⟩ := (s.dYR (aBs s.aPn (a2i s.nM x)) y).mp h1
  obtain ⟨u, hu, _⟩ := (s.ehB (a2i s.nM x) (bc3 t)).mp ht.1
  exact disjoint_left.mp amI ⟨u, hu.2.symm⟩ ⟨t, rfl⟩
end PoincareMT.aY.dO.c5c
end
section
open Set Geometry
namespace PoincareMT.aY.dO
theorem eCZ
    {E Y : Type*} [Qd E] [Qd Y] {A B : Set E}
    (hAB : Disjoint A B) (hA : IsClosed A) (hB : IsClosed B)
    {jA : A → Y} {jB : B → Y} (hcA : Qf jA) (hcB : Qf jB) :
    Qf (bBt hAB jA jB) := by
  let A' : Set (A ∪ B : Set E) := Subtype.val ⁻¹' A
  let B' : Set (A ∪ B : Set E) := Subtype.val ⁻¹' B
  have hA' : IsClosed A' := hA.preimage continuous_subtype_val
  have hB' : IsClosed B' := hB.preimage continuous_subtype_val
  have hcA' : ContinuousOn (bBt hAB jA jB) A' := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Qf (fun x : A' ↦ jA ⟨x.val.val, x.property⟩) :=
      hcA.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    apply hc.congr
    intro x
    exact (cja hAB jA jB x.val x.property).symm
  have hcB' : ContinuousOn (bBt hAB jA jB) B' := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Qf (fun x : B' ↦ jB ⟨x.val.val, x.property⟩) :=
      hcB.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    apply hc.congr
    intro x
    exact (cwS hAB jA jB x.val x.property).symm
  have hcover : A' ∪ B' = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    exact x.property
  have hc := hcA'.union_of_isClosed hcB' hA' hB'
  rw [hcover] at hc
  exact continuousOn_univ.mp hc
theorem dgZ.mRq
    {E X : Type*} [Qa E] [Qc ℝ E]
    {A QA C QC : Set E} {a4V : Set (ℝ × ℝ)}
    {pA pC : Icc (0 : ℝ) 1 → E} {bgp bc3 : Icc (0 : ℝ) 1 → a4V}
    {fA fC : E → X} {fS : (ℝ × ℝ) → X} {g : (Fin 2 → ℝ) → X}
    (s : dgZ A C a4V pA pC bgp bc3 fA fS fC g)
    (hA : c8 (ℝ × ℝ) A QA) (hC : c8 (ℝ × ℝ) C QC)
    (hAC : Disjoint A C) : Qf (bBt hAC s.jA s.jC) :=
  eCZ hAC hA.isCompact.isClosed hC.isCompact.isClosed
    s.embeddings.1.continuous s.embeddings.2.2.continuous
theorem c5c.mRq
    {E X : Type*} [Qa E] [Qc ℝ E]
    {A QA M QM C QC : Set E} {a4V : Set (ℝ × ℝ)}
    {pA pL pR pC : Icc (0 : ℝ) 1 → E} {bgp bc3 : Icc (0 : ℝ) 1 → a4V}
    {fA fM fC : E → X} {fL fR : (ℝ × ℝ) → X} {g : (Fin 2 → ℝ) → X}
    (s : c5c A M C a4V pA pL pR pC bgp bc3 fA fL fM fR fC g)
    (hA : c8 (ℝ × ℝ) A QA) (hM : c8 (ℝ × ℝ) M QM)
    (hC : c8 (ℝ × ℝ) C QC)
    (hAM : Disjoint A M) (hAC : Disjoint A C) (hMC : Disjoint M C) :
    Qf (bBt (disjoint_union_left.mpr ⟨hAC, hMC⟩)
      (bBt hAM s.jA s.jM) s.jC) :=
  eCZ (disjoint_union_left.mpr ⟨hAC, hMC⟩)
    (hA.isCompact.isClosed.union hM.isCompact.isClosed) hC.isCompact.isClosed
    (eCZ hAM hA.isCompact.isClosed hM.isCompact.isClosed
      s.embeddings.1.continuous s.embeddings.2.2.1.continuous)
    s.embeddings.2.2.2.2.continuous
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
theorem q2h
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M QM Q : Set E} (hM : c8 P2 M QM)
    (c : Bool → P2 → E) (positive : Bool → Bool)
    (apZ : ∀ i, fF (c i) source)
    (hci : ∀ i, InjOn (c i) source)
    (hcQ : ∀ i x, x ∈ source → (c i x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1))
    (iRS : ∀ i, c i '' aow (positive i) ⊆ M)
    (hdisj : Disjoint (c false '' source) (c true '' source))
    (hQM : QM = ((M ∩ Q) ∪ c false '' arm 0) ∪ c true '' arm 0) :
    let H := fun i => c i '' aow (positive i)
    let W := fun i => c i '' arm (adl (positive i))
    let C := M \ ((H false \ W false) ∪ (H true \ W true))
    c8 P2 C (((C ∩ Q) ∪ W false) ∪ W true) ∧
      (H false ∪ H true) ∪ C = M ∧
      (∀ i, H i ∩ C = W i) ∧
      (∀ i, c8 ℝ (W i)
        {c i (0, adl (positive i)), c i (1, adl (positive i))}) ∧
      Disjoint C ((c false '' arm 0) ∪ (c true '' arm 0)) := by
  let H := fun i => c i '' aow (positive i)
  let W := fun i => c i '' arm (adl (positive i))
  let C := M \ ((H false \ W false) ∪ (H true \ W true))
  have cVl : arm 0 ⊆ source :=
    (cVX false).trans (bNo false)
  have q2i (i : Bool) : c i '' arm 0 ⊆ M :=
    (image_mono (cVX (positive i))).trans (iRS i)
  have aa5e (i : Bool) : Disjoint (c i '' source) (c (!i) '' source) := by
    cases i
    · exact hdisj
    · exact hdisj.symm
  have aa5f (i : Bool) (x : P2) (hx : x ∈ source) :
      c i x ∈ Q ∪ c (!i) '' arm 0 ↔ x.1 = 0 ∨ x.1 = 1 := by
    constructor
    · rintro (hxQ | hxC)
      · exact (hcQ i x hx).mp hxQ
      · exact False.elim (Set.disjoint_left.mp (aa5e i)
          (mem_image_of_mem (c i) hx) ((image_mono cVl) hxC))
    · exact fun h => Or.inl ((hcQ i x hx).mpr h)
  have hQA (i : Bool) : QM = (M ∩ (Q ∪ c (!i) '' arm 0)) ∪ c i '' arm 0 := by
    rw [hQM]
    cases i <;> ext x <;>
      have h0 := q2i false (a := x) <;>
      have h1 := q2i true (a := x) <;>
      simp only [Bool.not_false, Bool.not_true, mem_union, mem_inter_iff] <;> tauto
  choose U hH hU hUQM hW hab kZ using fun i =>
    kh9 (c i) (positive i) (apZ i) (hci i)
      (aa5f i) (iRS i) (hQA i)
  have aa5h : Disjoint (H false) (H true) := hdisj.mono
    (image_mono (bNo (positive false)))
    (image_mono (bNo (positive true)))
  obtain ⟨hC, hcover, kS⟩ := aa5i hM H U W
    (fun i => c i (0, adl (positive i)))
    (fun i => c i (1, adl (positive i)))
    hH iRS hU hUQM hW hab kZ aa5h
  have aa5j (i : Bool) : Disjoint (c i '' arm 0) (W i) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have dMk : y.2 = adl (positive i) := hy.2
    have hyS : y ∈ source := by
      refine ⟨hy.1, ?_⟩
      rw [dMk]
      cases positive i <;> norm_num [adl]
    have heq := hci i hyS (cVl hx) hyx
    have hx0 : x.2 = 0 := hx.2
    exact q2j (positive i)
      (dMk.symm.trans ((congrArg Prod.snd heq).trans hx0))
  have dYT (i : Bool) : Disjoint C (c i '' arm 0) := by
    apply Set.disjoint_left.mpr
    intro x hxC cm1
    have hxH : x ∈ H i := (image_mono (cVX (positive i))) cm1
    exact Set.disjoint_left.mp (aa5j i) cm1
      ((kS i).subset ⟨hxH, hxC⟩)
  have hCQ : C ∩ QM = C ∩ Q := by
    rw [hQM]
    ext x
    constructor
    · rintro ⟨hxC, (⟨_, hxQ⟩ | hx0) | hx1⟩
      · exact ⟨hxC, hxQ⟩
      · exact False.elim (Set.disjoint_left.mp (dYT false) hxC hx0)
      · exact False.elim (Set.disjoint_left.mp (dYT true) hxC hx1)
    · rintro ⟨hxC, hxQ⟩
      exact ⟨hxC, Or.inl (Or.inl ⟨hxC.1, hxQ⟩)⟩
  rw [hCQ] at hC
  refine ⟨hC, hcover, kS, hW, ?_⟩
  exact Set.disjoint_union_right.mpr ⟨dYT false, dYT true⟩
end PoincareMT.aY.dO.aef
end
section
open Set Metric Geometry aDv
open scoped unitInterval
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
local notation "i0" => (0 : unitInterval)
local notation "i1" => (1 : unitInterval)
local notation "TR" => convexHull ℝ (range atV)
local notation "TL" => convexHull ℝ (range aON)
local notation "T" => (TR ∪ TL : Set P2)
local notation "TE" => segment ℝ ((0, 1) : P2) (0, 0)
theorem q2G
    {E X : Type*} {S C W B P : Set E} {Z : Set X} {f : E → X}
    (hWS : W ⊆ S) (hWB : W ∪ B = C) (hi : W ∩ B = P)
    (hQ : C = (S ∩ f ⁻¹' Z) ∪ W) (hmark : W ∩ f ⁻¹' Z = P) :
    B = S ∩ f ⁻¹' Z := by
  ext x
  have h1 := congrArg (fun A : Set E ↦ x ∈ A) hWB
  have h2 := congrArg (fun A : Set E ↦ x ∈ A) hi
  have h3 := congrArg (fun A : Set E ↦ x ∈ A) hQ
  have h4 := congrArg (fun A : Set E ↦ x ∈ A) hmark
  have hs : x ∈ W → x ∈ S := fun hx ↦ hWS hx
  simp only [mem_union, mem_inter_iff, mem_preimage] at h1 h2 h3 h4 ⊢
  tauto
theorem q2v
    {E0 E1 F X ι : Type*}
    [NormedAddCommGroup E0] [NormedSpace ℝ E0] [FiniteDimensional ℝ E0]
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] (e : ι → OpenPartialHomeomorph X F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {S0 Q0 W0 : Set E0} {S1 Q1 W1 : Set E1} {a0 b0 : E0} {a1 b1 : E1}
    (hS0 : c8 P2 S0 Q0) (hS1 : c8 P2 S1 Q1)
    (hW0 : c8 ℝ W0 {a0, b0}) (hW1 : c8 ℝ W1 {a1, b1})
    (bzj : W0 ⊆ Q0) (bNx : W1 ⊆ Q1) (hab0 : a0 ≠ b0) (hab1 : a1 ≠ b1)
    (p0 : I01 ≃ₜ W0) (p1 : I01 ≃ₜ W1)
    (hp0 : p0.f8) (hp1 : p1.f8)
    (bBu : (p0 i0 : E0) = a0) (bvx : (p0 i1 : E0) = b0)
    (bwh : (p1 i0 : E1) = a1) (bGo : (p1 i1 : E1) = b1)
    {f0 : E0 → X} {f1 : E1 → X}
    (hf0 : e5 e f0 S0) (hf1 : e5 e f1 S1)
    (hagree : ∀ t : I01, f0 (p0 t) = f1 (p1 t))
    (Z : Set X) (hQ0 : Q0 = (S0 ∩ f0 ⁻¹' Z) ∪ W0)
    (hQ1 : Q1 = (S1 ∩ f1 ⁻¹' Z) ∪ W1)
    (cpc : W0 ∩ f0 ⁻¹' Z = {a0, b0})
    (cLV : W1 ∩ f1 ⁻¹' Z = {a1, b1})
    (P0 : Path a0 b0) (P1 : Path a1 b1)
    (hP0S : ∀ t : I01, P0 t ∈ S0) (hP1S : ∀ t : I01, P1 t ∈ S1)
    (hP0Z : ∀ t : I01, f0 (P0 t) ∈ Z) (hP1Z : ∀ t : I01, f1 (P1 t) ∈ Z)
    (x y : Z) (U V : Path x y)
    (hU : ∀ t : I01, (U t : X) = f0 (P0 t))
    (hV : ∀ t : I01, (V t : X) = f1 (P1 t)) :
    ∃ (g : V2 → X) (R : Path x x),
      e5 e g D ∧ g '' D = f0 '' S0 ∪ f1 '' S1 ∧
      (∀ z ∈ D, g z ∈ Z ↔ z ∈ Q) ∧
      (∀ t : I01, (R t : X) = g (acZ t)) ∧
      R.Homotopic (U.trans V.symm) ∧
      ∃ (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL) (H : D ≃ₜ T) (p : I01 ≃ₜ TE),
        let j0 := fun z : S0 ↦ (H.symm ⟨n0 z, Or.inl (n0 z).property⟩ : V2)
        let j1 := fun z : S1 ↦ (H.symm ⟨n1 z, Or.inr (n1 z).property⟩ : V2)
        n0.f8 ∧ n1.f8 ∧ H.f8 ∧ p.f8 ∧
        (∀ t : I01, (n0 ⟨p0 t, hS0.1 (bzj (p0 t).property)⟩ : P2) = p t) ∧
        (∀ t : I01, (n1 ⟨p1 t, hS1.1 (bNx (p1 t).property)⟩ : P2) = p t) ∧
        Topology.IsEmbedding j0 ∧ Topology.IsEmbedding j1 ∧ range j0 ∪ range j1 = D ∧
        (∀ z : S0, g (j0 z) = f0 z) ∧ (∀ z : S1, g (j1 z) = f1 z) ∧
        (∀ (z : S0) (w : S1), j0 z = j1 w ↔
          ∃! t : I01, (z : E0) = p0 t ∧ (w : E1) = p1 t) ∧
        ∀ A : Set X, D ∩ g ⁻¹' A =
          j0 '' {z : S0 | f0 z ∈ A} ∪ j1 '' {z : S1 | f1 z ∈ A} := by
  obtain ⟨B0, B1, afzo, afzp, n0, n1, p, f, q0, q1, d, z4⟩ :=
    aa5o e lV hS0 hS1 hW0 hW1
      bzj bNx hab0 hab1 p0 p1 hp0 hp1 bBu bvx bwh bGo hf0 hf1 hagree
  dsimp only at z4
  obtain ⟨_, _, dt7, dIP, hi0, hi1, hn0, hn1, hp, _, _, cwT, cwU,
    _, _, dg6, cEI, eC1, dX7, _, _, _, aa6m, aa6n, _, hpre,
    hd, mRF, fLG, hdiff, _, _, hg, himage, _, _,
    r0, r1, hcont, hbase, hr0, hr1, aM0⟩ := z4
  let g := f ∘ d
  have lW := khP (fun z : S0 ↦ (n0 z : P2))
    (fun z : S1 ↦ (n1 z : P2)) (bzj.trans hS0.1) (bNx.trans hS1.1)
    dt7 dIP hi0 hi1 hQ0
    (show Q1 = ((S1 ∩ f1 ⁻¹' Z) ∪ (∅ : Set E1)) ∪ W1 by
      simpa only [union_empty] using hQ1)
    cpc cLV (inter_empty W1) (hpre Z)
  simp only [preimage_empty, image_empty, union_empty] at lW
  have afW (z : V2) (hz : z ∈ D) : g z ∈ Z ↔ z ∈ Q := by
    have hdT : d z ∈ T := fLG.subset ⟨z, hz, rfl⟩
    have h := hdiff ⟨z, hz⟩
    rw [lW] at h
    simpa only [g, mem_inter_iff, mem_preimage, hdT, true_and, Function.comp_apply] using h
  obtain ⟨H, hH, anh⟩ := aa6o hd mRF fLG
  have hsource := aa6p
    (bzj.trans hS0.1) (bNx.trans hS1.1) n0 n1 H p0 p1 p cwT cwU
    (g := g) (fun z ↦ congrArg f (anh z).symm) aa6m aa6n
  have mRW := q2G
    (bzj.trans hS0.1) dt7 hi0 hQ0 cpc
  have mRX := q2G
    (bNx.trans hS1.1) dIP hi1 hQ1 cLV
  have c5j : B0 ⊆ S0 := mRW.subset.trans inter_subset_left
  have c5k : B1 ⊆ S1 := mRX.subset.trans inter_subset_left
  have q2H : MapsTo f0 B0 Z := fun _ hx ↦ (mRW.subset hx).2
  have q2I : MapsTo f1 B1 Z := fun _ hx ↦ (mRX.subset hx).2
  have hx0 : (x : X) = f0 a0 := by simpa only [U.source, P0.source] using hU i0
  have hy0 : (y : X) = f0 b0 := by simpa only [U.target, P0.target] using hU i1
  have hx1 : (x : X) = f1 a1 := by simpa only [V.source, P1.source] using hV i0
  have hy1 : (y : X) = f1 b1 := by simpa only [V.target, P1.target] using hV i1
  let C0 : Path x y :=
    { toFun t := ⟨f0 (q0 t), q2H (q0 t).property⟩
      continuous_toFun := (hf0.continuousOn.comp_continuous
        (continuous_subtype_val.comp q0.continuous)
        (fun t ↦ c5j (q0 t).property)).subtype_mk _
      source' := Subtype.ext ((congrArg f0 dg6).trans hx0.symm)
      target' := Subtype.ext ((congrArg f0 cEI).trans hy0.symm) }
  let C1 : Path x y :=
    { toFun t := ⟨f1 (q1 t), q2I (q1 t).property⟩
      continuous_toFun := (hf1.continuousOn.comp_continuous
        (continuous_subtype_val.comp q1.continuous)
        (fun t ↦ c5k (q1 t).property)).subtype_mk _
      source' := Subtype.ext ((congrArg f1 eC1).trans hx1.symm)
      target' := Subtype.ext ((congrArg f1 dX7).trans hy1.symm) }
  have hC0 (t : I01) : (C0 t : X) = f0 (q0 t) := rfl
  have hC1 (t : I01) : (C1 t : X) = f1 (q1 t) := rfl
  have aa6q : C0.Homotopic U := by
    apply kih q0 f0 (hf0.continuousOn.mono c5j) q2H
      ((cwV q0).cast dg6.symm cEI.symm) P0
      (fun t ↦ (q0 t).property) _ C0 U (fun t ↦ hC0 t) hU
    intro t
    exact mRW.symm.subset ⟨hP0S t, hP0Z t⟩
  have aa6r : C1.Homotopic V := by
    apply kih q1 f1 (hf1.continuousOn.mono c5k) q2I
      ((cwV q1).cast eC1.symm dX7.symm) P1
      (fun t ↦ (q1 t).property) _ C1 V (fun t ↦ hC1 t) hV
    intro t
    exact mRX.symm.subset ⟨hP1S t, hP1Z t⟩
  have aa6s (t : I01) : g (acZ t) = (r0.trans r1.symm) t :=
    congrArg (fun p : Path (f0 a0) (f0 a0) ↦ p t) aM0
  have hval (t : I01) : ((C0.trans C1.symm) t : X) = (r0.trans r1.symm) t := by
    simp only [Path.trans_apply, Path.symm_apply]
    split_ifs
    · exact (hC0 _).trans (hr0 _).symm
    · exact (hC1 _).trans (hr1 _).symm
  exact ⟨g, C0.trans C1.symm, hg, himage, afW,
    fun t ↦ (hval t).trans (aa6s t).symm, aa6q.hcomp aa6r.symm₂,
    n0, n1, H, p, hn0, hn1, hH, hp, cwT, cwU, hsource⟩
end PoincareMT.aY.dO
end
section
open Set Metric Geometry aDv
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range atV)
local notation "TL" => convexHull ℝ (range aON)
local notation "T" => (TR ∪ TL : Set P2)
theorem dYO
    {E F G : Type*} [Qa E] [Qc ℝ E]
    [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
    [Qa G] [Qc ℝ G]
    {S : Set E} {U V : Set F} (n : S ≃ₜ U) (hn : n.f8) (hUV : U ⊆ V)
    {j : V → G} (hj : ∃ J : F → G, fF J V ∧ ∀ x : V, J x = j x) :
    ∃ J : E → G, fF J S ∧
      ∀ x : S, J x = j ⟨n x, hUV (n x).property⟩ := by
  obtain ⟨f, hf, hfn⟩ := hn
  obtain ⟨J, hJ, aPL⟩ := hj
  have hmaps : MapsTo f S V := by
    intro x hx
    rw [← hfn ⟨x, hx⟩]
    exact hUV (n ⟨x, hx⟩).property
  refine ⟨J ∘ f, hJ.comp hf hmaps, ?_⟩
  intro x
  change J (f x) = j _
  rw [← hfn x]
  exact aPL ⟨n x, hUV (n x).property⟩
theorem dgZ.mQE
    {EA EC X : Type*}
    [Qa EA] [Qc ℝ EA]
    [Qa EC] [Qc ℝ EC]
    {SA : Set EA} {SC : Set EC} {a4V : Set P2}
    {pA : I01 → EA} {pC : I01 → EC} {bgp bc3 : I01 → a4V}
    {fA : EA → X} {fS : P2 → X} {fC : EC → X} {g : V2 → X}
    (s : dgZ SA SC a4V pA pC bgp bc3 fA fS fC g) :
    ∃ (jA : EA → V2) (jS : P2 → V2) (jC : EC → V2),
      fF jA SA ∧ fF jS a4V ∧
      fF jC SC ∧
      (∀ x : SA, jA x = s.jA x) ∧ (∀ x : a4V, jS x = s.jS x) ∧
      (∀ x : SC, jC x = s.jC x) := by
  obtain ⟨H, hH, anh⟩ := s.mQF.symm
  have hbase : ∃ J : P2 → V2, fF J T ∧
      ∀ x : T, J x = (s.H.symm x : V2) := ⟨H, hH, fun x ↦ (anh x).symm⟩
  have hm := dYO s.m s.pl_m subset_union_left hbase
  obtain ⟨jA, hjA, mQG⟩ :=
    dYO s.nA s.iRm subset_union_left hm
  obtain ⟨jS, hjS, aa3N⟩ :=
    dYO s.nS s.aa3O subset_union_right hm
  obtain ⟨jC, hjC, mQH⟩ :=
    dYO s.nC s.iRn subset_union_right hbase
  exact ⟨jA, jS, jC, hjA, hjS, hjC, mQG, aa3N, mQH⟩
theorem c5c.mQE
    {EA EM EC X : Type*}
    [Qa EA] [Qc ℝ EA]
    [Qa EM] [Qc ℝ EM]
    [Qa EC] [Qc ℝ EC]
    {SA : Set EA} {SM : Set EM} {SC : Set EC} {a4V : Set P2}
    {pA : I01 → EA} {pL pR : I01 → EM} {pC : I01 → EC}
    {bgp bc3 : I01 → a4V}
    {fA : EA → X} {fL : P2 → X} {fM : EM → X} {fR : P2 → X} {fC : EC → X}
    {g : V2 → X}
    (s : c5c SA SM SC a4V pA pL pR pC bgp bc3
      fA fL fM fR fC g) :
    ∃ (jA : EA → V2) (jL : P2 → V2) (jM : EM → V2) (jR : P2 → V2) (jC : EC → V2),
      fF jA SA ∧ fF jL a4V ∧
      fF jM SM ∧ fF jR a4V ∧
      fF jC SC ∧
      (∀ x : SA, jA x = s.jA x) ∧ (∀ x : a4V, jL x = s.jL x) ∧
      (∀ x : SM, jM x = s.jM x) ∧ (∀ x : a4V, jR x = s.jR x) ∧
      (∀ x : SC, jC x = s.jC x) := by
  obtain ⟨H, hH, anh⟩ := s.mQF.symm
  have hbase : ∃ J : P2 → V2, fF J T ∧
      ∀ x : T, J x = (s.H.symm x : V2) := ⟨H, hH, fun x ↦ (anh x).symm⟩
  have hmR := dYO s.mR s.gTU subset_union_left hbase
  have q1D := dYO s.aPn s.iRo subset_union_left hmR
  have hmL := dYO s.mL s.khM subset_union_left q1D
  obtain ⟨jA, hjA, mQG⟩ :=
    dYO s.nA s.iRm subset_union_left hmL
  obtain ⟨jL, hjL, aa3P⟩ :=
    dYO s.nL s.mQI subset_union_right hmL
  obtain ⟨jM, hjM, aa3Q⟩ :=
    dYO s.nM s.mQJ subset_union_right q1D
  obtain ⟨jR, hjR, aa3R⟩ :=
    dYO s.nR s.mQK subset_union_right hmR
  obtain ⟨jC, hjC, mQH⟩ :=
    dYO s.nC s.iRn subset_union_right hbase
  exact ⟨jA, jL, jM, jR, jC, hjA, hjL, hjM, hjR, hjC,
    mQG, aa3P, aa3Q, aa3R, mQH⟩
theorem aa3S
    {E F W : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
    [Qa W] [Qc ℝ W]
    {S U B : Set E} {j : S → F}
    (hPL : ∃ J : E → F, fF J S ∧ ∀ x : S, J x = j x)
    (hj : Function.Injective j) (hU : c8 W U B) (hUS : U ⊆ S) :
    c8 W (j '' (Subtype.val ⁻¹' U)) (j '' (Subtype.val ⁻¹' B)) := by
  obtain ⟨J, hJ, aPL⟩ := hPL
  have hinj : InjOn J S := by
    intro x hx y hy heq
    apply congrArg Subtype.val (hj (show j ⟨x, hx⟩ = j ⟨y, hy⟩ from
      (aPL ⟨x, hx⟩).symm.trans (heq.trans (aPL ⟨y, hy⟩))))
  have himage {K : Set E} (hKS : K ⊆ S) : J '' K = j '' (Subtype.val ⁻¹' K) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hKS hx⟩, hx, (aPL ⟨x, hKS hx⟩).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, aPL x⟩
  rw [← himage hUS, ← himage (hU.1.trans hUS)]
  exact hU.aqT hJ hUS hinj
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
theorem c5l
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (c : P2 → E) (apZ : fF c source) (hci : InjOn c source)
    (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) :
    c8 ℝ (c '' arm u) {c (0, u), c (1, u)} ∧
      c (0, u) ≠ c (1, u) ∧
      ∃ p : I01 ≃ₜ (c '' arm u), p.f8 ∧
        ∀ t : I01, (p t : E) = c ((t : ℝ), u) := by
  have hsub : arm u ⊆ source := fun x hx => ⟨hx.1, hx.2.symm ▸ hu⟩
  obtain ⟨hW, q, hq, abR⟩ := cVw u
  have hball : c8 ℝ (c '' arm u) {c (0, u), c (1, u)} := by
    simpa only [image_pair] using hW.aqT apZ hsub hci
  have rP : c (0, u) ≠ c (1, u) := by
    intro h
    have heq := hci (show (0, u) ∈ source from ⟨by norm_num, hu⟩)
      (show (1, u) ∈ source from ⟨by norm_num, hu⟩) h
    have h01 := congrArg Prod.fst heq
    norm_num at h01
  have hcopy := hW
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hcopy
  have hcW : fF c (arm u) := by
    rw [← hKs]
    exact apZ.restrict K hK (hKs.subset.trans hsub)
  obtain ⟨j, hj, aOM⟩ := hcW.akI (hci.mono hsub)
  refine ⟨hball, rP, q.trans j, hq.trans hj, ?_⟩
  intro t
  exact (aOM (q t)).trans (congrArg c (abR t))
theorem fu4
    {E : Type*} {Q : Set E} (c : P2 → E)
    (hcQ : ∀ x ∈ source, c x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1)
    (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) :
    (c '' arm u) ∩ Q = {c (0, u), c (1, u)} := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hxQ⟩
    have hxS : x ∈ source := ⟨hx.1, hx.2.symm ▸ hu⟩
    rcases (hcQ x hxS).mp hxQ with h0 | h1
    · exact Or.inl (congrArg c (Prod.ext h0 hx.2))
    · exact Or.inr (congrArg c (Prod.ext h1 hx.2))
  · rintro (rfl | rfl)
    · exact ⟨⟨(0, u), ⟨by norm_num, rfl⟩, rfl⟩,
        (hcQ (0, u) ⟨by norm_num, hu⟩).mpr (Or.inl rfl)⟩
    · exact ⟨⟨(1, u), ⟨by norm_num, rfl⟩, rfl⟩,
        (hcQ (1, u) ⟨by norm_num, hu⟩).mpr (Or.inr rfl)⟩
theorem f8Q
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {A Q W : Set E} {a b : E}
    (hA : c8 P2 A ((A ∩ Q) ∪ W))
    (hW : c8 ℝ W {a, b}) (hab : a ≠ b)
    (hWQ : W ∩ Q = {a, b}) :
    c8 ℝ (A ∩ Q) {a, b} := by
  obtain ⟨V, hV, hcover, hinter⟩ :=
    hA.bG2 hW subset_union_right hab
  have hVA : V ⊆ A := (subset_union_right.trans hcover.subset).trans hA.1
  have hVeq : V = A ∩ Q := by
    apply Subset.antisymm
    · intro x hxV
      rcases hcover.subset (Or.inr hxV) with hxQ | hxW
      · exact hxQ
      · exact ⟨hVA hxV, (hWQ.symm.subset (hinter.subset ⟨hxW, hxV⟩)).2⟩
    · intro x hxQ
      rcases hcover.symm.subset (Or.inl hxQ) with hxW | hxV
      · exact (hinter.symm.subset (hWQ.subset ⟨hxW, hxQ.2⟩)).2
      · exact hxV
  exact hVeq ▸ hV
end PoincareMT.aY.dO.aef
end
section
open Set Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
theorem aa5u
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S Q : Set E} (hS : c8 P2 S Q) (c0 c1 : P2 → E)
    (mR4 : fF c0 source)
    (mR5 : fF c1 source)
    (eC4 : InjOn c0 source) (q2Q : InjOn c1 source)
    (q2R : MapsTo c0 source S) (q2S : MapsTo c1 source S)
    (hc0Q : ∀ x ∈ source, c0 x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1)
    (hc1Q : ∀ x ∈ source, c1 x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1)
    (hdisj : Disjoint (c0 '' source) (c1 '' source)) :
    let W := c0 '' arm 0
    let Z := c1 '' arm 0
    ∃ (A M C : Set E) (s0 s1 : Bool),
      c8 P2 A ((A ∩ Q) ∪ W) ∧
      c8 P2 M (((M ∩ Q) ∪ W) ∪ Z) ∧
      c8 P2 C ((C ∩ Q) ∪ Z) ∧
      (A ∪ M) ∪ C = S ∧ A ∩ M = W ∧ M ∩ C = Z ∧ Disjoint A C ∧
      c0 '' aow s0 ⊆ M ∧ c0 '' aow (!s0) ⊆ A ∧
      c1 '' aow s1 ⊆ M ∧ c1 '' aow (!s1) ⊆ C := by
  have cVl : arm 0 ⊆ source :=
    (cVX false).trans (bNo false)
  have kii : ((0, 0) : P2) ∈ arm 0 := by norm_num [arm]
  have cZu := cVl kii
  obtain ⟨hW, ha, hb, hab, bNl⟩ :=
    q2k c0 mR4 eC4 q2R hc0Q
  obtain ⟨hZ, hc, hd, hcd, ci0⟩ :=
    q2k c1 mR5 q2Q q2S hc1Q
  have akf : Disjoint (c0 '' arm 0) (c1 '' arm 0) :=
    hdisj.mono (image_mono cVl) (image_mono cVl)
  obtain ⟨A, M, C, hA, hM, hC, hcover, hAM, hMC, hAC, hB⟩ :=
    aa5a hS hW hZ ha hb hc hd hab hcd
      akf bNl ci0
  have hAB : A ∩ (M ∪ C) = c0 '' arm 0 := by
    rw [inter_union_distrib_left, hAM, hAC.inter_eq, union_empty]
  have asK : A ∪ (M ∪ C) = S := by rwa [← union_assoc]
  have lgv : c0 '' source ⊆ A ∪ (M ∪ C) := by
    rw [asK]
    exact image_subset_iff.mpr q2R
  have lgw : c1 '' source ⊆ A ∪ (M ∪ C) := by
    rw [asK]
    exact image_subset_iff.mpr q2S
  obtain aa6U := mRl hA hB c0 mR4 eC4
    lgv hAB subset_union_right subset_union_right
  obtain ⟨s0, aa6V, iRV⟩ : ∃ s0 : Bool,
      c0 '' aow s0 ⊆ M ∪ C ∧ c0 '' aow (!s0) ⊆ A := by
    rcases aa6U with ⟨hL, hU⟩ | ⟨hL, hU⟩
    · exact ⟨true, hU, hL⟩
    · exact ⟨false, hL, hU⟩
  have aa9 : c8 P2 source bKc :=
    (aa2 (show (0 : ℝ) < 1 by norm_num)).prod
      (aa2 (show (-1 : ℝ) < 1 by norm_num))
  have h1B : c1 '' source ⊆ M ∪ C := by
    have aa6W := aa9.isConnected.isPreconnected.image c1 mR5.continuousOn
    rcases bUP aa6W hA.isCompact.isClosed
        hB.isCompact.isClosed lgw hAB
        (hdisj.symm.mono Subset.rfl (image_mono cVl)) with h1A | h1B
    · have hxZ : c1 (0, 0) ∈ c1 '' arm 0 := mem_image_of_mem c1 kii
      have hxM : c1 (0, 0) ∈ M := (hMC.symm.subset hxZ).1
      have hxW := hAM.subset ⟨h1A (mem_image_of_mem c1 cZu), hxM⟩
      exact False.elim (Set.disjoint_left.mp akf hxW hxZ)
    · exact h1B
  obtain aa6X := mRl hM hC c1 mR5 q2Q
    h1B hMC subset_union_right subset_union_right
  obtain ⟨s1, iRW, ehH⟩ : ∃ s1 : Bool,
      c1 '' aow s1 ⊆ M ∧ c1 '' aow (!s1) ⊆ C := by
    rcases aa6X with ⟨hL, hU⟩ | ⟨hL, hU⟩
    · exact ⟨false, hL, hU⟩
    · exact ⟨true, hU, hL⟩
  have iRU : c0 '' aow s0 ⊆ M := by
    have aa6Y : IsPreconnected (aow s0) := by
      cases s0
      · exact ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 0)).isPreconnected
      · exact ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).isPreconnected
    have hconnected := aa6Y.image c0
      (mR4.continuousOn.mono (bNo s0))
    rcases bUP hconnected hM.isCompact.isClosed
        hC.isCompact.isClosed aa6V hMC
        (hdisj.mono (image_mono (bNo s0))
          (image_mono cVl)) with h0M | h0C
    · exact h0M
    · have hxW := mem_image_of_mem c0 kii
      have hxA := (hAM.symm.subset hxW).1
      have hxC := h0C (mem_image_of_mem c0 (cVX s0 kii))
      exact False.elim (Set.disjoint_left.mp hAC hxA hxC)
  exact ⟨A, M, C, s0, s1, hA, hM, hC, hcover, hAM, hMC, hAC,
    iRU, iRV, iRW, ehH⟩
end PoincareMT.aY.dO.aef
end
section
open Set Metric Geometry aDv
namespace PoincareMT.aY.dO.dgZ
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "I01" => Icc (0 : ℝ) 1
variable {EA EC X : Type*}
  [Qa EA] [Qc ℝ EA]
  [Qa EC] [Qc ℝ EC]
  {SA : Set EA} {SC : Set EC} {a4V : Set P2}
  {pA : I01 → EA} {pC : I01 → EC} {bgp bc3 : I01 → a4V}
  {fA : EA → X} {fS : P2 → X} {fC : EC → X} {g : V2 → X}
  (s : dgZ SA SC a4V pA pC bgp bc3 fA fS fC g)
theorem f8T (x : SA) (y : a4V) :
    s.jA x = s.jS y ↔ ∃! t : I01, (x : EA) = pA t ∧ y = bgp t := by
  have heq : s.jA x = s.jS y ↔ (s.nA x : P2) = s.nS y := by
    constructor
    · intro h
      have h1 := s.H.symm.injective (Subtype.ext h)
      have h2 := (bh5 s.m).injective h1
      exact congrArg Subtype.val h2
    · intro h
      have h1 : aBs s.nA x = a2i s.nS y := Subtype.ext h
      exact congrArg (fun z ↦ (s.H.symm (aBs s.m z) : V2)) h1
  exact heq.trans (s.q2m x y)
theorem f8U (y : a4V) (z : SC) :
    s.jS y = s.jC z ↔ ∃! t : I01, y = bc3 t ∧ (z : EC) = pC t := by
  have heq : s.jS y = s.jC z ↔
      (s.m (a2i s.nS y) : P2) = s.nC z := by
    constructor
    · intro h
      exact congrArg Subtype.val (s.H.symm.injective (Subtype.ext h))
    · intro h
      exact congrArg (fun z ↦ (s.H.symm z : V2)) (Subtype.ext h)
  rw [heq, s.dYR]
  apply existsUnique_congr
  intro t
  constructor
  · rintro ⟨h, hz⟩
    exact ⟨s.nS.injective (Subtype.ext h), hz⟩
  · rintro ⟨rfl, hz⟩
    exact ⟨rfl, hz⟩
theorem aa3U (amI : Disjoint (range bgp) (range bc3)) :
    Disjoint (range s.jA) (range s.jC) := by
  apply Set.disjoint_left.mpr
  rintro w ⟨x, rfl⟩ ⟨z, hz⟩
  have o9 : (s.m (aBs s.nA x) : P2) = s.nC z :=
    congrArg Subtype.val (s.H.symm.injective (Subtype.ext hz.symm))
  obtain ⟨t, ht, _⟩ := (s.dYR (aBs s.nA x) z).mp o9
  obtain ⟨u, hu, _⟩ := (s.q2m x (bc3 t)).mp ht.1
  exact Set.disjoint_left.mp amI ⟨u, hu.2.symm⟩ ⟨t, rfl⟩
end PoincareMT.aY.dO.dgZ
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem gaF
    {E X κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] {R A : Set X}
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (g : E → X) (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K) (reg arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ g z ∈ R)
    (afn : ∀ z ∈ K.space, z ∈ (M arc).space ↔ g z ∈ A)
    (aer : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ g z ∈ S i))
    (v : (M arc).vertices) (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo g (K.jZ v).space B.source)
    (mJ : ∀ y ∈ B.source, y ∈ A ↔ y ∈ R ∧ B y 0 = 0 ∧ B y 1 = 0)
    (blK : ∀ i y, y ∈ B.source → (y ∈ S i ↔ y ∈ R ∧ B y i.castSucc = 0)) :
    let V := K.m6 {(v : E)}
    let D := (M reg).m6 {(v : E)}
    (∀ i z, z ∈ D.space → (z ∈ (M (sheet i)).space ↔ B (g z) i.castSucc = 0)) ∧
    {z | z ∈ D.space ∧ B (g z) 0 = 0 ∧ B (g z) 1 = 0} = V.space ∩ (M arc).space := by
  classical
  let V := K.m6 {(v : E)}
  let D := (M reg).m6 {(v : E)}
  have hvK : (v : E) ∈ K.vertices := hMK arc v.property
  have hVK : V.space ⊆ K.space :=
    (zV (K.bbp {(v : E)})).trans
      K.azA.aaN.subset
  have hVB : MapsTo g V.space B.source := by
    intro z hz
    obtain ⟨s, hs, hzs⟩ := mem_space_iff.mp hz
    obtain ⟨t, ht, hst⟩ := K.bHa hvK hs
    exact hsource ((K.jZ v).convexHull_subset_space ht (hst hzs))
  have hD : D.space = V.space ∩ (M reg).space :=
    (K.aQO (M reg) (hMK reg) {(v : E)}).symm
  have hDV : D.space ⊆ V.space := hD.subset.trans inter_subset_left
  have hDR {z : E} (hz : z ∈ D.space) : g z ∈ R :=
    (hreg z (hVK (hDV hz))).mp (hD.subset hz).2
  refine ⟨?_, ?_⟩
  · intro i z hz
    rw [aer i z (hVK (hDV hz)), blK i (g z) (hVB (hDV hz))]
    exact and_iff_right (hDR hz)
  · ext z
    constructor
    · rintro ⟨hz, h0, h1⟩
      exact ⟨hDV hz, (afn z (hVK (hDV hz))).mpr
        ((mJ (g z) (hVB (hDV hz))).mpr ⟨hDR hz, h0, h1⟩)⟩
    · rintro ⟨hzV, hzA⟩
      have h := (mJ (g z) (hVB hzV)).mp ((afn z (hVK hzV)).mp hzA)
      exact ⟨hD.superset ⟨hzV, (hreg z (hVK hzV)).mpr h.1⟩, h.2⟩
end PoincareMT.aY.dO
end
section
open Set Geometry unitInterval
namespace PoincareMT.aY.dO
private theorem ral
    {E : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qg E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {q : E → ℝ × ℝ} (hq : K.n9 q) (hi : InjOn q K.space)
    {v : E} (hv : v ∈ K.vertices) (hint : q v ∈ interior (q '' K.space)) :
    ∃ (n : ℕ) (P : Polygon E (n + 3)), Function.Injective P ∧
      P.vH ∧ P.boundary ℝ = (K.link v).space := by
  classical
  let L := hq.afc hi
  have hL : L.faces.Finite := hq.apx hi hK
  have hvL : q v ∈ L.vertices := by
    rw [hq.aTS hi]
    exact ⟨v, hv, rfl⟩
  have iRd : q v ∈ interior L.space := by
    rw [hq.akX hi]
    exact hint
  have hball := L.f8D hL hvL iRd
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  obtain ⟨n, P, hPi, hP, hPb⟩ := hball.bIv
  let u := Function.invFunOn q K.space
  have hu : fF u L.space :=
    (hq.f70 hi).afb hL
  have hui : InjOn u L.space := by
    rw [hq.akX hi]
    exact Function.invFunOn_injOn_image q K.space
  have hsub : P.boundary ℝ ⊆ L.space := by
    rw [hPb]
    exact SimplicialComplex.zV
      (show L.link (q v) ≤ L from fun _ hs => hs.1)
  obtain ⟨m, Q, hQi, hQ, hQb⟩ :=
    P.brO hP hPi hu hsub (hui.mono hsub)
  have ace : (L.link (q v)).space = q '' (K.link v).space :=
    hq.blI hi hv
  have bc1 : (K.link v).space ⊆ K.space :=
    SimplicialComplex.zV (show K.link v ≤ K from fun _ hs => hs.1)
  refine ⟨m, Q, hQi, hQ, ?_⟩
  rw [hQb, hPb, ace]
  exact hi.invFunOn_image bc1
theorem mWu
    {E : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qg E]
    (J P P₀ : SimplicialComplex ℝ E)
    (hJ : J.faces.Finite) (hP : P.faces.Finite) (hP₀ : P₀.faces.Finite)
    (hcv : Convex ℝ J.space) (aGq : P₀.space ⊆ P.space)
    (hPJ : P.space ⊆ J.space)
    (cW : P.space ∩ frontier J.space ⊆ P₀.space)
    (q : E → ℝ × ℝ) (hq : fF q P.space)
    (hqi : InjOn q P.space)
    (ell : E →L[ℝ] ℝ) (hell : ell ≠ 0) :
    ∃ R K K₀ L : SimplicialComplex ℝ E,
      R.faces.Finite ∧ R.aqi J ∧ K ≤ R ∧ K.space = P.space ∧
      K.n9 q ∧ K₀ ≤ K ∧ K₀.space = P₀.space ∧
      (∀ s ∈ K.faces, (∀ v ∈ s, v ∈ K₀.vertices) → s ∈ K₀.faces) ∧
      L.faces.Finite ∧ L.space = J.space ∩ {x | ell x = 0} ∧
      (∀ v ∈ K.vertices, q v ∈ interior (q '' P.space) →
        ∃ (n : ℕ) (Q : Polygon E (n + 3)), Function.Injective Q ∧
          Q.vH ∧ Q.boundary ℝ = (K.link v).space) ∧
      ∃ δ : ℝ, 0 < δ ∧
        (∀ v ∈ R.vertices, ell v ≠ 0 → δ ≤ |ell v|) ∧
        ∀ ε : ℝ, 0 < ε → ∃ H : aCl J.space P₀.space ε,
          R.n9 (H.map 1) ∧
          (∀ v ∈ R.vertices, ell v ≠ 0 → ∀ t,
            |ell (H.map t v) - ell v| < |ell v| / 2 ∧
              (0 < ell (H.map t v) ↔ 0 < ell v) ∧
              (ell (H.map t v) < 0 ↔ ell v < 0)) ∧
          (∀ v ∈ K.vertices,
            ell (H.map 1 v) = 0 ↔ v ∈ K₀.vertices ∧ ell v = 0) ∧
          (∀ s ∈ K.faces, (∀ v ∈ s, ell (H.map 1 v) = 0) ↔
            s ∈ K₀.faces ∧ ∀ v ∈ s, ell v = 0) ∧
          (∀ s ∈ K.faces, s ∉ K₀.faces → ∀ t ∈ L.faces,
            affineSpan ℝ (H.map 1 '' (s : Set E) ∪ (t : Set E)) = ⊤ ∨
              Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (s : Set E))))
                (convexHull ℝ (t : Set E))) ∧
          ∃ B A : SimplicialComplex ℝ E,
            B.faces.Finite ∧ B.space = J.space ∧ A ≤ B ∧
            A.space = H.map 1 '' P.space ∧ K₀ ≤ A ∧
            A.n9 (q ∘ (H.map 1).symm) ∧
            InjOn (q ∘ (H.map 1).symm) A.space ∧
            (∀ v ∈ K.vertices,
              (A.link (H.map 1 v)).space = H.map 1 '' (K.link v).space ∧
              (A.jZ (H.map 1 v)).space = H.map 1 '' (K.jZ v).space) ∧
            ∀ v ∈ K.vertices, q v ∈ interior (q '' P.space) →
              ∃ (n : ℕ) (Q : Polygon E (n + 3)), Function.Injective Q ∧
                Q.vH ∧ Q.boundary ℝ = (A.link (H.map 1 v)).space := by
  classical
  obtain ⟨u, ⟨T, hT, hTJ, huT⟩, huq, _, _⟩ :=
    hq.ds8 J hJ hPJ isOpen_univ (subset_univ _)
  obtain ⟨N, hN, hNJ, hNT⟩ := J.dgp T hJ hT hTJ.symm
  have huN : N.n9 u := hNT.a50 huT
  have hNs : N.space = J.space := hNJ.aaN
  have cvy := ablW N P P₀ hN hP hP₀
    (hNs.symm ▸ hcv) aGq (fun x hx => hNs.symm.subset (hPJ hx))
    (by simpa only [hNs] using cW) ell hell
  rw [hNs] at cvy
  obtain ⟨R, K, K₀, L, hR, hRN, hKR, hKs, brl, aw5, kL,
    hL, hLs, δ, hδ, aby, cpz⟩ := cvy
  have hK : K.faces.Finite := hR.subset hKR
  have hqK : K.n9 q :=
    (show K.n9 u from fun s hs =>
      (hRN.a50 huN) s (hKR hs)).congr
        (fun x hx => huq (hKs.subset hx))
  have ram : InjOn q K.space := hqi.mono hKs.subset
  have abz (v : E) (hv : v ∈ K.vertices)
      (hvint : q v ∈ interior (q '' P.space)) :
      ∃ (n : ℕ) (Q : Polygon E (n + 3)), Function.Injective Q ∧
        Q.vH ∧ Q.boundary ℝ = (K.link v).space :=
    ral K hK hqK ram hv (by rwa [hKs])
  refine ⟨R, K, K₀, L, hR, hRN.trans hNJ, hKR, hKs, hqK, brl,
    aw5, kL, hL, hLs, abz, δ, hδ, aby, ?_⟩
  intro ε hε
  obtain ⟨H, hH, ajv, aUI, q7, _, arx⟩ := cpz ε hε
  have hHK : K.n9 (H.map 1) := fun s hs => hH s (hKR hs)
  have iVm : InjOn (H.map 1) R.space := (H.map 1).injective.injOn
  have eDN : InjOn (H.map 1) K.space := (H.map 1).injective.injOn
  let B := hH.afc iVm
  let A := hHK.afc eDN
  have hB : B.faces.Finite := hH.apx iVm hR
  have hBs : B.space = J.space := by
    rw [hH.akX iVm, (hRN.trans hNJ).aaN, H.carrier 1]
  have hAB : A ≤ B := by
    intro s hs
    change s ∈ (hHK.afc eDN).faces at hs
    change s ∈ (hH.afc iVm).faces
    rw [hHK.aq0 eDN] at hs
    rw [hH.aq0 iVm]
    obtain ⟨t, ht, rfl⟩ := hs
    exact ⟨t, hKR ht, rfl⟩
  have hAs : A.space = H.map 1 '' P.space := by
    rw [hHK.akX eDN, hKs]
  have auI : K₀ ≤ A := hHK.f96 eDN brl
    (fun x hx => H.a4Q 1 x (aw5.subset hx))
  have hleft : LeftInvOn (H.map 1).symm (H.map 1) K.space :=
    fun x _ => (H.map 1).symm_apply_apply x
  have u7 : A.n9 (q ∘ (H.map 1).symm) :=
    hHK.fuV hqK eDN hleft
  have dYK : InjOn (q ∘ (H.map 1).symm) A.space :=
    hHK.gTO eDN ram hleft
  have ablX : (q ∘ (H.map 1).symm) '' A.space = q '' P.space := by
    rw [hAs, image_image]
    congr 1
    funext x
    exact congrArg q ((H.map 1).symm_apply_apply x)
  refine ⟨H, hH, ajv, aUI, q7, arx, B, A,
    hB, hBs, hAB, hAs, auI, u7, dYK, ?_, ?_⟩
  · intro v hv
    exact ⟨hHK.blI eDN hv,
      hHK.df7 eDN hv⟩
  · intro v hv hvint
    have hvA : H.map 1 v ∈ A.vertices := by
      rw [hHK.aTS eDN]
      exact ⟨v, hv, rfl⟩
    apply ral A (hB.subset hAB) u7 dYK hvA
    change q ((H.map 1).symm (H.map 1 v)) ∈ interior ((q ∘ (H.map 1).symm) '' A.space)
    rw [(H.map 1).symm_apply_apply, ablX]
    exact hvint
end PoincareMT.aY.dO
end
section
open Set Metric Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem abod
    {E X κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {R C A : Set X} (hAC : A ⊆ interior C) (S : Fin 2 → Set X)
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (H : C ≃ₜ K.space) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K) (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (afn : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (aer : ∀ i z, z ∈ K.space →
      (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (v : (M arc).vertices) (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ v).space B.source)
    (n8 : (K.jZ v).n9 (fun z => B (g z)))
    (mJ : ∀ y ∈ B.source, y ∈ A ↔ y ∈ R ∧ B y 0 = 0 ∧ B y 1 = 0)
    (blK : ∀ i y, y ∈ B.source →
      (y ∈ S i ↔ y ∈ R ∧ B y i.castSucc = 0))
    (wD : B.source ⊆ interior R ∨
      (∀ y ∈ B.source, y ∈ R ↔ 0 ≤ B y 2) ∧
      ∀ y ∈ B.source, y ∈ frontier R ↔ B y 2 = 0)
    (bc5 : (g v : X) ∈ frontier R) (signs : Fin 2 → Bool) :
    let V := K.m6 {(v : E)}
    let D := (M reg).m6 {(v : E)}
    let cuts := {z | ∀ i : Fin 2,
      if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0}
    c8 V3 (D.space ∩ cuts)
      {z | z ∈ D.space ∧ z ∈ cuts ∧
        (z ∈ (V.link v).space ∨ z ∈ (M fr).space ∨ ∃ i, z ∈ (M (sheet i)).space)} := by
  classical
  let V := K.m6 {(v : E)}
  let D := (M reg).m6 {(v : E)}
  let J := K.aaB
  have hJs : J.space = K.space := K.azA.aaN
  let H' : C ≃ₜ J.space := H.trans (Homeomorph.setCongr hJs.symm)
  have hg' (z : J.space) : (g z : X) = (H'.symm z : X) :=
    hg ⟨z, hJs.subset z.property⟩
  have hvK : (v : E) ∈ K.vertices := hMK arc v.property
  have hvJ : (v : E) ∈ J.vertices := K.azA.c4S hvK
  have hvA : (g v : X) ∈ A := (afn v (K.vertices_subset_space hvK)).mp
    ((M arc).vertices_subset_space v.property)
  have hVeq : V = J.jZ v := K.bNp hvK
  have d4G : V.faces.Finite := K.cwl {(v : E)}
  have hVK : V.space ⊆ K.space :=
    (zV (K.bbp {(v : E)})).trans hJs.subset
  have aor : ∀ s ∈ V.faces, ∃ t ∈ (K.jZ v).faces,
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) :=
    fun _ hs => K.bHa hvK hs
  have e1o : V.space ⊆ (K.jZ v).space := by
    intro z hz
    obtain ⟨s, hs, hzs⟩ := mem_space_iff.mp hz
    obtain ⟨t, ht, hst⟩ := aor s hs
    exact (K.jZ v).convexHull_subset_space ht (hst hzs)
  have hvV : (v : E) ∈ V.vertices := by
    rw [hVeq]
    change {(v : E)} ∈ J.faces ∧ insert (v : E) {(v : E)} ∈ J.faces
    exact ⟨hvJ, by simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self (v : E))]
      using (show {(v : E)} ∈ J.faces from hvJ)⟩
  have d5b : V.jZ v = V := by
    rw [hVeq]
    ext s
    change ((s ∈ J.faces ∧ insert (v : E) s ∈ J.faces) ∧
      insert (v : E) s ∈ J.faces ∧ insert (v : E) (insert (v : E) s) ∈ J.faces) ↔
      s ∈ J.faces ∧ insert (v : E) s ∈ J.faces
    simp only [Finset.insert_idem, and_self, and_assoc]
  have hVB : MapsTo (fun z => (g z : X)) V.space B.source := fun _ hz => hsource (e1o hz)
  have aboe : V.n9 (fun z => B (g z)) := n8.cVI aor
  have hnb := J.dgd
    K.buk H' g hg' hvJ (hAC hvA) B (hVeq ▸ hVB)
  rw [← hVeq] at hnb
  obtain ⟨hinj, _, hint⟩ := hnb
  have hvB : (g v : X) ∈ B.source := hVB (V.vertices_subset_space hvV)
  obtain ⟨kF, cW⟩ := wD.resolve_left
    (fun h => disjoint_left.mp disjoint_interior_frontier (h hvB) bc5)
  have aQp : B (g v) = (0 : V3) := by
    have hz := ((mJ (g v) hvB).mp hvA).2
    ext j
    fin_cases j
    · exact hz.1
    · exact hz.2
    · exact (cW (g v) hvB).mp bc5
  have hD : D.space = V.space ∩ (M reg).space :=
    (K.aQO (M reg) (hMK reg) {(v : E)}).symm
  have hDV : D.space ⊆ V.space := hD.subset.trans inter_subset_left
  have hDR (z : E) (hz : z ∈ V.space) : z ∈ D.space ↔ (g z : X) ∈ R := by
    rw [hD]
    exact ⟨fun h => (hreg z (hVK hz)).mp h.2,
      fun h => ⟨hz, (hreg z (hVK hz)).mpr h⟩⟩
  have hDs (i : Fin 2) (z : E) (hz : z ∈ D.space) :
      z ∈ (M (sheet i)).space ↔ B (g z) i.castSucc = 0 := by
    rw [aer i z (hVK (hDV hz)), blK i (g z) (hVB (hDV hz))]
    exact and_iff_right ((hDR z (hDV hz)).mp hz)
  have hFr (z : E) (hz : z ∈ V.space) : z ∈ (M fr).space ↔ B (g z) 2 = 0 :=
    (hfr z (hVK hz)).trans (cW (g z) (hVB hz))
  let cuts : (Fin 2 ⊕ Unit) → V3 →ₗ[ℝ] ℝ := Sum.elim
    (fun i => if signs i then LinearMap.proj i.castSucc else -(LinearMap.proj i.castSucc))
    (fun _ => LinearMap.proj 2)
  have mo : ∃ w : V3, ∀ j, 0 < cuts j w := by
    let w : V3 := ![if signs 0 then 1 else -1, if signs 1 then 1 else -1, 1]
    refine ⟨w, ?_⟩
    rintro (i | u)
    · fin_cases i
      · cases hs : signs 0 <;> norm_num [cuts, w, hs]
      · cases hs : signs 1 <;> norm_num [cuts, w, hs]
    · change (0 : ℝ) < 1
      exact zero_lt_one
  have fZm (z : E) : (∀ j, 0 ≤ cuts j (B (g z))) ↔
      0 ≤ B (g z) 2 ∧ ∀ i : Fin 2,
        if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0 := by
    constructor
    · intro h
      refine ⟨h (Sum.inr ()), ?_⟩
      intro i
      cases hs : signs i <;> simpa [cuts, hs] using h (Sum.inl i)
    · rintro ⟨h2, hi⟩ (i | u)
      · cases hs : signs i <;> simpa [cuts, hs] using hi i
      · exact h2
  have eDK (z : E) : (∃ j, cuts j (B (g z)) = 0) ↔
      B (g z) 2 = 0 ∨ ∃ i : Fin 2, B (g z) i.castSucc = 0 := by
    have hi (i : Fin 2) : cuts (Sum.inl i) (B (g z)) = 0 ↔ B (g z) i.castSucc = 0 := by
      cases hs : signs i <;> simp [cuts, hs]
    simp only [Sum.exists, hi, cuts, Sum.elim_inr, LinearMap.proj_apply, exists_const, or_comm]
  have hbody : V.space ∩ {z | ∀ j, 0 ≤ cuts j (B (g z))} =
      D.space ∩ {z | ∀ i : Fin 2,
        if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0} := by
    ext z
    constructor
    · rintro ⟨hz, hc⟩
      exact ⟨(hDR z hz).mpr ((kF (g z) (hVB hz)).mpr ((fZm z).mp hc).1),
        ((fZm z).mp hc).2⟩
    · rintro ⟨hz, hc⟩
      exact ⟨hDV hz, (fZm z).mpr
        ⟨(kF (g z) (hVB (hDV hz))).mp ((hDR z (hDV hz)).mp hz), hc⟩⟩
  have lW : {z | z ∈ V.space ∧ (∀ j, 0 ≤ cuts j (B (g z))) ∧
      (z ∈ (V.link v).space ∨ ∃ j, cuts j (B (g z)) = 0)} =
      {z | z ∈ D.space ∧ (∀ i : Fin 2,
        if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0) ∧
        (z ∈ (V.link v).space ∨ z ∈ (M fr).space ∨ ∃ i, z ∈ (M (sheet i)).space)} := by
    ext z
    constructor
    · rintro ⟨hz, hc, hr⟩
      have hd := hbody.subset ⟨hz, hc⟩
      refine ⟨hd.1, hd.2, ?_⟩
      rcases hr with hl | hh
      · exact Or.inl hl
      · rcases (eDK z).mp hh with hf | ⟨i, hi⟩
        · exact Or.inr (Or.inl ((hFr z hz).mpr hf))
        · exact Or.inr (Or.inr ⟨i, (hDs i z hd.1).mpr hi⟩)
    · rintro ⟨hz, hc, hr⟩
      have hv := hbody.superset ⟨hz, hc⟩
      refine ⟨hv.1, hv.2, ?_⟩
      rcases hr with hl | hf | ⟨i, hi⟩
      · exact Or.inl hl
      · exact Or.inr ((eDK z).mpr (Or.inl ((hFr z hv.1).mp hf)))
      · exact Or.inr ((eDK z).mpr (Or.inr ⟨i, (hDs i z hz).mp hi⟩))
  have hball := aboe.gTn d4G hinj hvV d5b
    aQp (aQp ▸ hint) (ContinuousLinearEquiv.refl ℝ V3) cuts mo
  simpa only [hbody, lW, mem_setOf_eq] using hball
end PoincareMT.aY.dO
end
section
open Set Metric Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem abm4
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (S : Fin 2 → Set X)
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (H : C ≃ₜ K.space) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (abw : e5 e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K) (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (afn : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (aer : ∀ i z, z ∈ K.space →
      (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (p : (M arc).vertices) (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ p).space B.source)
    (n8 : (K.jZ p).n9 (fun z => B (g z)))
    (mJ : ∀ y ∈ B.source, y ∈ A ↔ y ∈ R ∧ B y 0 = 0 ∧ B y 1 = 0)
    (blK : ∀ i y, y ∈ B.source →
      (y ∈ S i ↔ y ∈ R ∧ B y i.castSucc = 0))
    (wD : B.source ⊆ interior R ∨
      (∀ y ∈ B.source, y ∈ R ↔ 0 ≤ B y 2) ∧
      ∀ y ∈ B.source, y ∈ frontier R ↔ B y 2 = 0)
    (dZz : (g p : X) ∈ frontier R) :
    let V := K.m6 {(p : E)}
    let D := (M reg).m6 {(p : E)}
    let Lp := (V.link p).space
    let Z := V.space ∩ (M arc).space
    let bZ := {z | z ∈ Z ∧ (z ∈ Lp ∨ z ∈ (M fr).space)}
    let rad := fun (i : Fin 2) (sign : Bool) =>
      {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ z ∈ (M (sheet i)).space ∧
        if sign then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
    let foot := fun signs : Fin 2 → Bool =>
      {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ ∀ i : Fin 2,
        if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0}
    ∃ (C0 : Set V3) (L : (Fin 3 ⊕ Fin 3) → V3 →ₗ[ℝ] ℝ)
      (theta : V.space ≃ₜ C0) (a : Fin 2 → Bool → E),
      IsCompact C0 ∧ Convex ℝ C0 ∧ (0 : V3) ∈ interior C0 ∧
      (∀ j, L j ≠ 0) ∧ C0 = {x | ∀ j, L j x ≤ 1} ∧
      theta.f8 ∧ theta.symm.f8 ∧
      (∀ z : V.space, (z : E) ∈ Lp ↔ (theta z : V3) ∈ frontier C0) ∧
      (∀ j (z : V.space),
        ((theta z : V3) j = 0 ↔ (B (g z) - B (g p)) j = 0) ∧
        (0 ≤ (theta z : V3) j ↔ 0 ≤ (B (g z) - B (g p)) j)) ∧
      c8 ℝ Z bZ ∧
      (∀ (i : Fin 2) (sign : Bool),
        let F := {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
          if sign then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
        let O := {z | z ∈ F ∧ (z ∈ Lp ∨ z ∈ (M fr).space)}
        c8 P2 F (Z ∪ O) ∧ c8 ℝ O bZ) ∧
      (∀ (i : Fin 2) (sign : Bool),
        a i sign ≠ (p : E) ∧ c8 ℝ (rad i sign) {(p : E), a i sign} ∧
        rad i sign ∩ Lp = {a i sign} ∧
        B (g (a i sign)) i.castSucc = 0 ∧
        if sign then 0 < B (g (a i sign)) i.rev.castSucc
          else B (g (a i sign)) i.rev.castSucc < 0) ∧
      (∀ i, rad i false ∩ rad i true = {(p : E)}) ∧
      (∀ (eps delta : Bool), rad 0 eps ∩ rad 1 delta = {(p : E)}) ∧
      (∀ signs : Fin 2 → Bool,
        let U := rad 0 (signs 1) ∪ rad 1 (signs 0)
        let O := foot signs ∩ Lp
        c8 P2 (foot signs) (O ∪ U) ∧
        c8 ℝ U {a 0 (signs 1), a 1 (signs 0)} ∧
        c8 ℝ O {a 0 (signs 1), a 1 (signs 0)} ∧
        U ∩ O = {a 0 (signs 1), a 1 (signs 0)} ∧
        ∀ i, foot signs ∩ (M (sheet i)).space = rad i (signs i.rev)) ∧
      (⋃ signs : Fin 2 → Bool, foot signs) = V.space ∩ (M fr).space := by
  classical
  let V := K.m6 {(p : E)}
  let Lp := (V.link p).space
  let rad := fun (i : Fin 2) (sign : Bool) =>
    {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ z ∈ (M (sheet i)).space ∧
      if sign then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
  let foot := fun signs : Fin 2 → Bool =>
    {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ ∀ i : Fin 2,
      if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0}
  obtain ⟨C0, L, theta, hC, hcv, h0, hL, hrep, lX, eiH,
    ace, hmarks, hZ, q7, bnG⟩ := kk1
      hAC hAR S K H g hg abw M hMK reg fr arc sheet hreg hfr afn aer
      p B hsource n8 mJ blK wD
  have hpK : (p : E) ∈ K.vertices := hMK arc p.property
  have hpA : (g p : X) ∈ A :=
    (afn p (K.vertices_subset_space hpK)).mp ((M arc).vertices_subset_space p.property)
  have aJo : (p : E) ∈ (K.jZ p).space := by
    apply (K.jZ p).vertices_subset_space
    change {(p : E)} ∈ K.faces ∧ insert (p : E) {(p : E)} ∈ K.faces
    simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self (p : E)), and_self]
      using (show {(p : E)} ∈ K.faces from hpK)
  have hpV : (p : E) ∈ V.space := by
    apply V.vertices_subset_space
    simpa only [Finset.centroid_singleton, id_eq] using
      K.blJ (show {(p : E)} ∈ K.faces from hpK)
  have hVK : V.space ⊆ K.space :=
    (zV (K.bbp {(p : E)})).trans
      K.azA.aaN.subset
  have hVB : MapsTo (fun z => (g z : X)) V.space B.source := by
    intro z hz
    obtain ⟨v, hv, hzv⟩ := mem_space_iff.mp hz
    obtain ⟨t, ht, hvt⟩ := K.bHa hpK hv
    exact hsource ((K.jZ p).convexHull_subset_space ht (hvt hzv))
  obtain ⟨kF, cW⟩ := wD.resolve_left
    (fun h => disjoint_left.mp disjoint_interior_frontier (h (hsource aJo)) dZz)
  have aQp : B (g p) = (0 : V3) := by
    have hz := ((mJ (g p) (hsource aJo)).mp hpA).2
    ext j
    fin_cases j
    · exact hz.1
    · exact hz.2
    · exact (cW (g p) (hsource aJo)).mp dZz
  have hmark (j : Fin 3) (z : V.space) :
      ((theta z : V3) j = 0 ↔ B (g z) j = 0) ∧
      (0 ≤ (theta z : V3) j ↔ 0 ≤ B (g z) j) := by
    simpa only [aQp, sub_zero] using hmarks j z
  have kle (z : V.space) : (z : E) ∈ (M fr).space ↔ (theta z : V3) 2 = 0 :=
    (hfr z (hVK z.property)).trans
      ((cW (g z) (hVB z.property)).trans (hmark 2 z).1.symm)
  have gaO (i : Fin 2) (z : V.space) (e3y : (z : E) ∈ (M fr).space) :
      (z : E) ∈ (M (sheet i)).space ↔ (theta z : V3) i.castSucc = 0 := by
    have hzR : (g z : X) ∈ R := (kF (g z) (hVB z.property)).mpr
      ((cW (g z) (hVB z.property)).mp ((hfr z (hVK z.property)).mp e3y)).ge
    rw [aer i z (hVK z.property), blK i (g z) (hVB z.property)]
    simp only [hzR, true_and, (hmark i.castSucc z).1]
  have kH (sign : Bool) (j : Fin 3) (z : V.space) :
      (if sign then 0 ≤ (theta z : V3) j else (theta z : V3) j ≤ 0) ↔
        if sign then 0 ≤ B (g z) j else B (g z) j ≤ 0 := by
    cases sign
    · change (theta z : V3) j ≤ 0 ↔ B (g z) j ≤ 0
      constructor
      · intro hn
        by_contra hp
        have hp' := lt_of_not_ge hp
        exact hp'.ne' ((hmark j z).1.mp
          (le_antisymm hn ((hmark j z).2.mpr hp'.le)))
      · intro hn
        by_contra hp
        have hp' := lt_of_not_ge hp
        exact hp'.ne' ((hmark j z).1.mpr
          (le_antisymm hn ((hmark j z).2.mp hp'.le)))
    · exact (hmark j z).2
  have aWv : (theta ⟨p, hpV⟩ : V3) = 0 := by
    ext j
    apply (hmark j ⟨p, hpV⟩).1.mpr
    rw [aQp]
    rfl
  obtain ⟨q, hq, abR⟩ := eiH
  have bkF (x : V3) (hx : x ∈ C0) : q x ∈ V.space := by
    rw [← abR ⟨x, hx⟩]
    exact (theta.symm ⟨x, hx⟩).property
  have yI (x : V3) (hx : x ∈ C0) : (theta ⟨q x, bkF x hx⟩ : V3) = x := by
    have he : (⟨q x, bkF x hx⟩ : V.space) = theta.symm ⟨x, hx⟩ :=
      Subtype.ext (abR ⟨x, hx⟩).symm
    rw [he, theta.apply_symm_apply]
  have wL (z : V.space) : q (theta z) = z := by
    rw [← abR (theta z), theta.symm_apply_apply]
  have hq0 : q 0 = (p : E) := by rw [← aWv]; exact wL ⟨p, hpV⟩
  have hqi : InjOn q C0 := by
    intro x hx y hy he
    have he' : (⟨q x, bkF x hx⟩ : V.space) = ⟨q y, bkF y hy⟩ := Subtype.ext he
    have h := congrArg (fun z : V.space => (theta z : V3)) he'
    exact (yI x hx).symm.trans (h.trans (yI y hy))
  have aCe (x : V3) (hx : x ∈ C0) : q x ∈ Lp ↔ x ∈ frontier C0 := by
    rw [ace ⟨q x, bkF x hx⟩, yI x hx]
  have acX (i : Fin 2) (sign : Bool) : ∃ b : V3,
      b ∈ frontier C0 ∧ b ≠ 0 ∧
      c8 ℝ (segment ℝ 0 b) {0, b} ∧
      segment ℝ 0 b = {x | x ∈ C0 ∧ x i.castSucc = 0 ∧ x 2 = 0 ∧
        if sign then 0 ≤ x i.rev.castSucc else x i.rev.castSucc ≤ 0} ∧
      segment ℝ 0 b ∩ frontier C0 = {b} := by
    let a : ℝ →ᴬ[ℝ] V3 := (ContinuousLinearMap.pi fun j : Fin 3 =>
      if j = i.rev.castSucc then
        (if sign then 1 else -1 : ℝ) • ContinuousLinearMap.id ℝ ℝ else 0).toContinuousAffineMap
    let r : V3 →ᴬ[ℝ] ℝ :=
      ((if sign then 1 else -1 : ℝ) • ContinuousLinearMap.proj i.rev.castSucc).toContinuousAffineMap
    have hleft (t : ℝ) : r (a t) = t := by cases sign <;> simp [a, r]
    have ha0 : a 0 = 0 := by ext j; simp [a]
    have har (x : V3) : a (r x) = x ↔ x i.castSucc = 0 ∧ x 2 = 0 := by
      fin_cases i <;> cases sign <;> simp [a, r, funext_iff, Fin.forall_fin_succ, eq_comm]
    have hrpos (x : V3) : 0 ≤ r x ↔
        if sign then 0 ≤ x i.rev.castSucc else x i.rev.castSucc ≤ 0 := by
      cases sign <;> simp [r]
    have hclosed : IsClosed (range a) := by
      have he : range a = {x | a (r x) = x} := by
        ext x
        exact ⟨fun ⟨t, ht⟩ => by
          change a (r x) = x
          rw [← ht, hleft t], fun h => ⟨r x, h⟩⟩
      rw [he]
      exact isClosed_eq (a.continuous.comp r.continuous) continuous_id
    have him : r '' (C0 ∩ range a) = a ⁻¹' C0 := by
      ext t
      constructor
      · rintro ⟨x, ⟨hx, u, rfl⟩, rfl⟩
        change a (r (a u)) ∈ C0
        rwa [hleft]
      · exact fun ht => ⟨a t, ⟨ht, mem_range_self t⟩, hleft t⟩
    have hc : IsCompact (a ⁻¹' C0) := him ▸ (hC.inter_right hclosed).image r.continuous
    have fEu : Convex ℝ (a ⁻¹' C0) := hcv.affine_preimage a.toAffineMap
    have h0' : (0 : ℝ) ∈ interior (a ⁻¹' C0) := by
      apply preimage_interior_subset_interior_preimage a.continuous
      change a 0 ∈ interior C0
      rwa [ha0]
    let lo := sInf (a ⁻¹' C0)
    let hi := sSup (a ⁻¹' C0)
    have hI : a ⁻¹' C0 = Icc lo hi :=
      eq_Icc_of_connected_compact (fEu.isConnected ⟨0, interior_subset h0'⟩) hc
    have hh : lo < 0 ∧ 0 < hi := by
      rw [hI, interior_Icc] at h0'
      exact h0'
    have acW : a '' Icc 0 hi = segment ℝ 0 (a hi) := by
      rw [← segment_eq_Icc hh.2.le]
      have he : a '' segment ℝ 0 hi = segment ℝ (a 0) (a hi) :=
        image_segment ℝ a.toAffineMap 0 hi
      simpa only [ha0] using he
    have hbody : segment ℝ 0 (a hi) = {x | x ∈ C0 ∧ x i.castSucc = 0 ∧ x 2 = 0 ∧
        if sign then 0 ≤ x i.rev.castSucc else x i.rev.castSucc ≤ 0} := by
      rw [← acW]
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        have haC : a t ∈ C0 := hI.symm.subset ⟨hh.1.le.trans ht.1, ht.2⟩
        have haz := (har (a t)).mp (by rw [hleft])
        exact ⟨haC, haz.1, haz.2, (hrpos (a t)).mp (by
          simpa only [hleft t] using ht.1)⟩
      · rintro ⟨hx, hz, hz2, hs⟩
        have ra9 := (har x).mpr ⟨hz, hz2⟩
        refine ⟨r x, ⟨(hrpos x).mpr hs, ?_⟩, ra9⟩
        have ht : r x ∈ a ⁻¹' C0 := by change a (r x) ∈ C0; rwa [ra9]
        exact (hI.subset ht).2
    have cW : a ⁻¹' frontier C0 = ({lo, hi} : Set ℝ) := by
      rw [← a.gRQ hC.isClosed hcv ⟨0, ha0.symm ▸ h0⟩,
        hI, frontier_Icc (hh.1.trans hh.2).le]
    have hhi : a hi ∈ frontier C0 := cW.symm.subset (Or.inr rfl)
    have hne : a hi ≠ 0 := by
      intro he
      have ht := congrArg r he
      rw [← ha0, hleft, hleft] at ht
      exact hh.2.ne' ht
    have hb := bNe hh.2 a
      (show Function.LeftInverse r a from hleft).injective.injOn
    refine ⟨a hi, hhi, hne, ?_, hbody, ?_⟩
    · simpa only [acW, ha0] using hb
    · apply Subset.antisymm
      · rintro x ⟨hx, hxf⟩
        obtain ⟨t, ht, rfl⟩ := acW.symm.subset hx
        rcases cW.subset hxf with bya | bPg
        · exact (not_le_of_gt hh.1 (bya ▸ ht.1)).elim
        · exact congrArg a bPg
      · rintro x rfl
        exact ⟨right_mem_segment ℝ _ _, hhi⟩
  choose b hb using acX
  let a : Fin 2 → Bool → E := fun i sign => q (b i sign)
  have hbC (i : Fin 2) (sign : Bool) : b i sign ∈ C0 :=
    hC.isClosed.closure_eq.subset (hb i sign).1.1
  have klf (i : Fin 2) (sign : Bool) : segment ℝ 0 (b i sign) ⊆ C0 :=
    fun _ hx => ((hb i sign).2.2.2.1.subset hx).1
  have himage (i : Fin 2) (sign : Bool) : q '' segment ℝ 0 (b i sign) = rad i sign := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hxC, hxi, hx2, hxs⟩ := (hb i sign).2.2.2.1.subset hx
      have e3y : q x ∈ (M fr).space := (kle ⟨q x, bkF x hxC⟩).mpr
        (by rwa [yI x hxC])
      refine ⟨bkF x hxC, e3y, (gaO i ⟨q x, bkF x hxC⟩ e3y).mpr ?_, ?_⟩
      · rwa [yI x hxC]
      · apply (kH sign i.rev.castSucc ⟨q x, bkF x hxC⟩).mp
        rwa [yI x hxC]
    · rintro ⟨hzV, e3y, hzS, hzs⟩
      refine ⟨theta ⟨z, hzV⟩, (hb i sign).2.2.2.1.symm.subset ?_, wL ⟨z, hzV⟩⟩
      exact ⟨(theta ⟨z, hzV⟩).property, (gaO i ⟨z, hzV⟩ e3y).mp hzS,
        (kle ⟨z, hzV⟩).mp e3y, (kH sign i.rev.castSucc ⟨z, hzV⟩).mpr hzs⟩
  have hrad (i : Fin 2) (sign : Bool) :
      a i sign ≠ (p : E) ∧ c8 ℝ (rad i sign) {(p : E), a i sign} ∧
      rad i sign ∩ Lp = {a i sign} ∧
      B (g (a i sign)) i.castSucc = 0 ∧
      if sign then 0 < B (g (a i sign)) i.rev.castSucc
        else B (g (a i sign)) i.rev.castSucc < 0 := by
    have han : a i sign ≠ (p : E) := fun he => (hb i sign).2.1
      (hqi (hbC i sign) (interior_subset h0) (he.trans hq0.symm))
    have hball := (hb i sign).2.2.1.aqT hq (klf i sign) hqi
    have bkM : c8 ℝ (rad i sign) {(p : E), a i sign} := by
      simpa only [himage, image_pair, hq0] using hball
    have haR : a i sign ∈ rad i sign := bkM.1 (Or.inr rfl)
    have haV : a i sign ∈ V.space := haR.1
    have hazi : B (g (a i sign)) i.castSucc = 0 :=
      (hmark i.castSucc ⟨a i sign, haV⟩).1.mp
        ((gaO i ⟨a i sign, haV⟩ haR.2.1).mp haR.2.2.1)
    have haz2 : B (g (a i sign)) 2 = 0 :=
      (hmark 2 ⟨a i sign, haV⟩).1.mp ((kle ⟨a i sign, haV⟩).mp haR.2.1)
    have abZ : B (g (a i sign)) i.rev.castSucc ≠ 0 := by
      intro hz
      have he : (theta ⟨a i sign, haV⟩ : V3) = 0 := by
        ext j
        apply (hmark j ⟨a i sign, haV⟩).1.mpr
        fin_cases i <;> fin_cases j <;> assumption
      have he' : theta ⟨a i sign, haV⟩ = theta ⟨p, hpV⟩ := Subtype.ext (he.trans aWv.symm)
      exact han (congrArg Subtype.val (theta.injective he'))
    refine ⟨han, bkM, ?_, hazi, ?_⟩
    · apply Subset.antisymm
      · rintro z ⟨hz, hzL⟩
        obtain ⟨x, hx, rfl⟩ := (himage i sign).symm.subset hz
        have he := (hb i sign).2.2.2.2.subset
          ⟨hx, (aCe x (klf i sign hx)).mp hzL⟩
        exact congrArg q he
      · rintro z rfl
        exact ⟨haR, (aCe _ (hbC i sign)).mpr (hb i sign).1⟩
    · cases sign
      · exact lt_of_le_of_ne haR.2.2.2 abZ
      · exact lt_of_le_of_ne haR.2.2.2 abZ.symm
  have klg (i : Fin 2) (sign : Bool) : (p : E) ∈ rad i sign :=
    (hrad i sign).2.1.1 (Or.inl rfl)
  have hcenter {z : E} (hz : z ∈ V.space) (hzF : z ∈ (M fr).space)
      (hz0 : z ∈ (M (sheet 0)).space) (hz1 : z ∈ (M (sheet 1)).space) : z = p := by
    have he : (theta ⟨z, hz⟩ : V3) = 0 := by
      ext j
      fin_cases j
      · exact (gaO 0 ⟨z, hz⟩ hzF).mp hz0
      · exact (gaO 1 ⟨z, hz⟩ hzF).mp hz1
      · exact (kle ⟨z, hz⟩).mp hzF
    exact congrArg Subtype.val (theta.injective (Subtype.ext (he.trans aWv.symm)))
  have mD (eps delta : Bool) : rad 0 eps ∩ rad 1 delta = {(p : E)} := by
    apply Subset.antisymm
    · exact fun z hz => hcenter hz.1.1 hz.1.2.1 hz.1.2.2.1 hz.2.2.2.1
    · rintro z rfl
      exact ⟨klg 0 eps, klg 1 delta⟩
  have a7r (i : Fin 2) : rad i false ∩ rad i true = {(p : E)} := by
    apply Subset.antisymm
    · rintro z ⟨hn, hp⟩
      have ho : B (g z) i.rev.castSucc = 0 := le_antisymm hn.2.2.2 hp.2.2.2
      have abZ : z ∈ (M (sheet i.rev)).space :=
        (gaO i.rev ⟨z, hn.1⟩ hn.2.1).mpr ((hmark _ ⟨z, hn.1⟩).1.mpr ho)
      fin_cases i
      · exact hcenter hn.1 hn.2.1 hn.2.2.1 abZ
      · exact hcenter hn.1 hn.2.1 abZ hn.2.2.1
    · rintro z rfl
      exact ⟨klg i false, klg i true⟩
  have e06 (signs : Fin 2 → Bool) (i : Fin 2) :
      foot signs ∩ (M (sheet i)).space = rad i (signs i.rev) := by
    apply Subset.antisymm
    · exact fun z hz => ⟨hz.1.1, hz.1.2.1, hz.2, hz.1.2.2 i.rev⟩
    · rintro z ⟨hz, hzF, hzS, hzs⟩
      have hzi : B (g z) i.castSucc = 0 :=
        (hmark _ ⟨z, hz⟩).1.mp ((gaO i ⟨z, hz⟩ hzF).mp hzS)
      refine ⟨⟨hz, hzF, ?_⟩, hzS⟩
      intro j
      by_cases hj : j = i
      · subst j
        cases signs i <;> simp [hzi]
      · have hj' : j = i.rev := by
          fin_cases i <;> fin_cases j <;> first | rfl | exact (hj rfl).elim
        simpa only [hj'] using hzs
  refine ⟨C0, L, theta, a, hC, hcv, h0, hL, hrep, lX, lX.symm,
    ace, hmarks, hZ, q7, hrad, a7r, mD, ?_, ?_⟩
  · intro signs
    let U := rad 0 (signs 1) ∪ rad 1 (signs 0)
    let O := foot signs ∩ Lp
    have hUQ : U ⊆ foot signs := by
      rintro z (hz | hz)
      · exact ((e06 signs 0).symm.subset hz).1
      · exact ((e06 signs 1).symm.subset hz).1
    have hQ : c8 P2 (foot signs) (O ∪ U) := by
      convert bnG dZz signs using 1
      ext z
      constructor
      · rintro (hz | hz)
        · exact ⟨hz.1, Or.inl hz.2⟩
        · rcases hz with hz | hz
          · have h := (e06 signs 0).symm.subset hz
            exact ⟨h.1, Or.inr (Or.inl h.2)⟩
          · have h := (e06 signs 1).symm.subset hz
            exact ⟨h.1, Or.inr (Or.inr h.2)⟩
      · rintro ⟨hz, hzL | hzS | hzS⟩
        · exact Or.inl ⟨hz, hzL⟩
        · exact Or.inr (Or.inl ((e06 signs 0).subset ⟨hz, hzS⟩))
        · exact Or.inr (Or.inr ((e06 signs 1).subset ⟨hz, hzS⟩))
    have abm6 : segment ℝ (b 0 (signs 1)) 0 ∩
        segment ℝ 0 (b 1 (signs 0)) = ({0} : Set V3) := by
      apply Subset.antisymm
      · intro x hx
        have hx0 := (hb 0 (signs 1)).2.2.2.1.subset (by
          simpa only [segment_symm (𝕜 := ℝ) (b 0 (signs 1)) 0] using hx.1)
        have hx1 := (hb 1 (signs 0)).2.2.2.1.subset hx.2
        change x = 0
        ext j
        fin_cases j
        · exact hx0.2.1
        · exact hx1.2.1
        · exact hx0.2.2.1
      · rintro x rfl
        exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
    have abm7 := e3t
      (hb 0 (signs 1)).2.1 (hb 1 (signs 0)).2.1.symm abm6
    have bCl : c8 ℝ U {a 0 (signs 1), a 1 (signs 0)} := by
      have hsub : segment ℝ (b 0 (signs 1)) 0 ∪ segment ℝ 0 (b 1 (signs 0)) ⊆ C0 := by
        rintro x (hx | hx)
        · exact klf 0 _ (by rwa [segment_symm] at hx)
        · exact klf 1 _ hx
      have hb' := abm7.aqT hq hsub hqi
      simpa only [image_union, segment_symm (𝕜 := ℝ) (b 0 (signs 1)) 0,
        himage, image_pair] using hb'
    have rP : a 0 (signs 1) ≠ a 1 (signs 0) := by
      intro he
      have hx : a 0 (signs 1) ∈ rad 0 (signs 1) ∩ rad 1 (signs 0) :=
        ⟨(hrad 0 _).2.1.1 (Or.inr rfl), he.symm ▸ (hrad 1 _).2.1.1 (Or.inr rfl)⟩
      exact (hrad 0 _).1 ((mD _ _).subset hx)
    have hUO : U ∩ O = {a 0 (signs 1), a 1 (signs 0)} := by
      apply Subset.antisymm
      · rintro z ⟨hz | hz, _, hzL⟩
        · exact Or.inl ((hrad 0 _).2.2.1.subset ⟨hz, hzL⟩)
        · exact Or.inr ((hrad 1 _).2.2.1.subset ⟨hz, hzL⟩)
      · rintro z (rfl | rfl)
        · have hz := (hrad 0 (signs 1)).2.2.1.symm.subset (mem_singleton _)
          exact ⟨Or.inl hz.1, hUQ (Or.inl hz.1), hz.2⟩
        · have hz := (hrad 1 (signs 0)).2.2.1.symm.subset (mem_singleton _)
          exact ⟨Or.inr hz.1, hUQ (Or.inr hz.1), hz.2⟩
    obtain ⟨O', hO', oL, hinter⟩ :=
      hQ.bG2 bCl subset_union_right rP
    have bnl : O' = O := by
      apply Subset.antisymm
      · intro z hz
        by_cases hzU : z ∈ U
        · exact (hUO.symm.subset (hinter.subset ⟨hzU, hz⟩)).2
        · exact (oL.subset (Or.inr hz)).resolve_right hzU
      · intro z hz
        by_cases hzU : z ∈ U
        · exact hO'.1 (hUO.subset ⟨hzU, hz⟩)
        · exact (oL.symm.subset (Or.inl hz)).resolve_left hzU
    exact ⟨hQ, bCl, by simpa only [bnl] using hO', hUO, e06 signs⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨signs, hz⟩ := mem_iUnion.mp hz
      exact ⟨hz.1, hz.2.1⟩
    · rintro ⟨hz, hzF⟩
      let signs : Fin 2 → Bool := fun i => decide (0 ≤ B (g z) i.castSucc)
      refine mem_iUnion.mpr ⟨signs, hz, hzF, ?_⟩
      intro i
      by_cases hi : 0 ≤ B (g z) i.castSucc
      · simp [signs, hi]
      · simp [signs, hi, (lt_of_not_ge hi).le]
end PoincareMT.aY.dO
end
section
open Set Metric Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem abow
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Continuous F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (abw : e5 e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (kL : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (afn : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (aer : ∀ i z, z ∈ K.space →
      (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.jZ p).space (B p).source ∧
      (K.jZ p).n9 (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source → (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (s : Finset E) (hs : s ∈ (M arc).faces) (hcard : s.card = 2) :
    let J := K.m6 s
    let m := s.centroid ℝ id
    let q := (J.link m).space
    let I := fun i : Fin 2 => ((M (sheet i)).m6 s).space
    ∃ (p : (M arc).vertices) (T : Fin 2 → Bool → Finset E),
      let a := fun i sign => (T i sign).centroid ℝ id
      let rad := fun i sign => segment ℝ m (a i sign)
      let Q := fun eps delta : Bool => {z | z ∈ J.space ∧
        (if eps then 0 ≤ B p (g z) 0 else B p (g z) 0 ≤ 0) ∧
        if delta then 0 ≤ B p (g z) 1 else B p (g z) 1 ≤ 0}
      (p : E) ∈ s ∧ (g p : X) ∈ interior R ∧
      c8 P2 J.space q ∧
      MapsTo (fun z => (g z : X)) J.space (interior R) ∧
      J.space = ((M reg).m6 s).space ∧
      Disjoint J.space (M fr).space ∧ J.space ∩ (M arc).space = {m} ∧
      (∀ v ∈ s, J.space ⊆ ((K.m6 {v}).link v).space) ∧
      I 0 ∩ I 1 = {m} ∧
      (∀ i : Fin 2,
        I i = J.space ∩ (M (sheet i)).space ∧
        c8 ℝ (I i) {a i false, a i true} ∧
        I i = rad i false ∪ rad i true ∧
        (∀ v ∈ (M (sheet i)).faces, s ⊆ v → v.card = 3 →
          v = T i false ∨ v = T i true) ∧
        ∀ sign : Bool,
          T i sign ∈ (M (sheet i)).faces ∧ s ⊆ T i sign ∧ (T i sign).card = 3 ∧
          a i sign ≠ m ∧ c8 ℝ (rad i sign) {m, a i sign} ∧
          rad i sign ∩ q = {a i sign} ∧
          rad i sign = I i ∩ {z | if sign then 0 ≤ B p (g z) i.rev.castSucc
            else B p (g z) i.rev.castSucc ≤ 0} ∧
          if sign then 0 < B p (g (a i sign)) i.rev.castSucc
            else B p (g (a i sign)) i.rev.castSucc < 0) ∧
      (∀ eps delta : Bool,
        let U := rad 0 delta ∪ rad 1 eps
        let O := Q eps delta ∩ q
        c8 P2 (Q eps delta) (O ∪ U) ∧
        c8 ℝ U {a 0 delta, a 1 eps} ∧
        c8 ℝ O {a 0 delta, a 1 eps} ∧ U ∩ O = {a 0 delta, a 1 eps} ∧
        Q eps delta ∩ (M (sheet 0)).space = rad 0 delta ∧
        Q eps delta ∩ (M (sheet 1)).space = rad 1 eps ∧
        rad 0 delta ∩ rad 1 eps = {m}) ∧
      (∀ eps delta : Bool,
        Q eps delta ∩ Q eps (!delta) = rad 1 eps ∧
        Q eps delta ∩ Q (!eps) delta = rad 0 delta ∧
        Q eps delta ∩ Q (!eps) (!delta) = {m}) ∧
      (⋃ eps : Bool, ⋃ delta : Bool, Q eps delta) = J.space ∧
      ∀ v : (M arc).vertices, (v : E) ∈ s → ∃ eta : Fin 2 → Bool,
        (∀ i : Fin 2,
          if eta i then
            B v (g (a i.rev false)) i.castSucc < 0 ∧
              0 < B v (g (a i.rev true)) i.castSucc
          else
            0 < B v (g (a i.rev false)) i.castSucc ∧
              B v (g (a i.rev true)) i.castSucc < 0) ∧
        ∀ (i : Fin 2) (sign : Bool) z, z ∈ J.space →
          ((if sign then 0 ≤ B p (g z) i.castSucc else B p (g z) i.castSucc ≤ 0) ↔
            if (if eta i then sign else !sign) then 0 ≤ B v (g z) i.castSucc
              else B v (g z) i.castSucc ≤ 0) := by
  classical
  let J := K.m6 s
  let m := s.centroid ℝ id
  let q := (J.link m).space
  let I := fun i : Fin 2 => ((M (sheet i)).m6 s).space
  obtain ⟨p, hps, hpR, hJ, hJR, dYm, aso, cUm, abz, t, u, ht⟩ :=
    raI hAC hAR hAF S K F hF H hH g hg abw
      M hMK kL reg fr arc sheet hreg hfr afn aer B hB s hs hcard
  let T : Fin 2 → Bool → Finset E := fun i sign => if sign then u i else t i
  let a : Fin 2 → Bool → E := fun i sign => (T i sign).centroid ℝ id
  let rad : Fin 2 → Bool → Set E := fun i sign => segment ℝ m (a i sign)
  let lam : Fin 2 → E → ℝ := fun i z => B p (g z) i.castSucc
  let side : Bool → ℝ → Prop := fun sign x => if sign then 0 ≤ x else x ≤ 0
  let Q : Bool → Bool → Set E := fun eps delta =>
    {z | z ∈ J.space ∧ side eps (lam 0 z) ∧ side delta (lam 1 z)}
  have hJK : J.space ⊆ K.space :=
    (zV (K.bbp s)).trans
      K.azA.aaN.subset
  have hpK : (p : E) ∈ K.vertices := hMK arc p.property
  have bpr : J.space ⊆ (K.jZ p).space := by
    intro z hz
    have hV := zV (K.a04
      (Finset.singleton_subset_iff.mpr hps)) hz
    obtain ⟨v, hv, hzv⟩ := mem_space_iff.mp hV
    obtain ⟨w, hw, hvw⟩ := K.bHa hpK hv
    exact (K.jZ p).convexHull_subset_space hw (hvw hzv)
  have hcont (i : Fin 2) : ContinuousOn (lam i) J.space :=
    (continuous_apply i.castSucc).comp_continuousOn
      ((B p).continuousOn.comp (abw.continuousOn.mono hJK)
        (fun _ hz => (hB p).1 (bpr hz)))
  have hIs (i : Fin 2) : I i = J.space ∩ (M (sheet i)).space := by
    obtain ⟨_, _, _, _, _, _, _, _, hIs, _⟩ := ht i
    exact hIs
  have fuj (i : Fin 2) : c8 ℝ (I i) {a i false, a i true} := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hI, _⟩ := ht i
    exact hI
  have hmI (i : Fin 2) : m ∈ I i \ {a i false, a i true} := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hm, _⟩ := ht i
    exact hm
  have hIq (i : Fin 2) : I i ∩ q = {a i false, a i true} := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, heq, _⟩ := ht i
    exact heq
  have hzero (i : Fin 2) : J.space ∩ {z | lam i z = 0} = I i := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, heq, _⟩ := ht i
    exact heq
  have ajO (i : Fin 2) : q ∩ {z | lam i z = 0} = {a i false, a i true} := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, heq, _⟩ := ht i
    exact heq
  have hstrict (i : Fin 2) (sign : Bool) :
      if sign then 0 < lam i.rev (a i sign) else lam i.rev (a i sign) < 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hn, hp⟩ := ht i
    cases sign
    · exact hn
    · exact hp
  have aEF (i : Fin 2) (sign : Bool) :
      T i sign ∈ (M (sheet i)).faces ∧ s ⊆ T i sign ∧ (T i sign).card = 3 := by
    obtain ⟨htf, huf, hst, hsu, htc, huc, _⟩ := ht i
    cases sign
    · exact ⟨htf, hst, htc⟩
    · exact ⟨huf, hsu, huc⟩
  have gV1 (i : Fin 2) : I i ⊆ J.space := (hIs i).subset.trans inter_subset_left
  have hmzero (i : Fin 2) : lam i m = 0 := ((hzero i).symm.subset (hmI i).1).2
  have gaQ : I 0 ∩ I 1 = {m} := by
    apply Subset.antisymm
    · intro z hz
      have hz0 := (hzero 0).symm.subset hz.1
      have hz1 := (hzero 1).symm.subset hz.2
      exact cUm.subset ⟨hz0.1, (afn z (hJK hz0.1)).mpr
        (((hB p).2.2.1 (g z) ((hB p).1 (bpr hz0.1))).mpr
          ⟨interior_subset (hJR hz0.1), hz0.2, hz1.2⟩)⟩
    · rintro z rfl
      exact ⟨(hmI 0).1, (hmI 1).1⟩
  have hane (i : Fin 2) (sign : Bool) : a i sign ≠ m := by
    intro he
    apply (hmI i).2
    cases sign
    · exact Or.inl he.symm
    · exact Or.inr he.symm
  have hab (i : Fin 2) : a i false ≠ a i true := by
    intro he
    have hn := hstrict i false
    have hp := hstrict i true
    change lam i.rev (a i false) < 0 at hn
    change 0 < lam i.rev (a i true) at hp
    rw [he] at hn
    exact (not_lt_of_gt hp) hn
  have haq (i : Fin 2) (sign : Bool) : a i sign ∈ q := by
    apply ((hIq i).symm.subset ?_).2
    cases sign
    · exact Or.inl rfl
    · exact Or.inr rfl
  have aJ4 (i : Fin 2) (sign : Bool) : rad i sign ⊆ I i := by
    let N := M (sheet i)
    obtain ⟨hTf, hsT, _⟩ := aEF i sign
    have hsN : s ∈ N.faces := N.down_closed hTf hsT ((M arc).nonempty_of_mem_faces hs)
    have u6 : ({m, a i sign} : Finset E) ∈ (N.m6 s).faces := by
      refine ⟨(N.gVC ⟨s, hsN⟩ ⟨T i sign, hTf⟩).mpr
        (Or.inl hsT), ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with hz | hz
      · exact ⟨s, hsN, Subset.rfl, hz.symm⟩
      · exact ⟨T i sign, hTf, hsT, (Finset.mem_singleton.mp hz).symm⟩
    simpa only [Finset.coe_pair, convexHull_pair] using
      (N.m6 s).convexHull_subset_space u6
  have dWb (i : Fin 2) (sign : Bool) :
      c8 ℝ (rad i sign) {m, a i sign} := by
    have hb := (aa2 (show (0 : ℝ) < 1 from zero_lt_one)).affine_image
      (ContinuousAffineMap.lineMap m (a i sign))
      (AffineMap.lineMap_injective ℝ (hane i sign).symm).injOn
    change c8 ℝ ((AffineMap.lineMap m (a i sign)) '' Icc (0 : ℝ) 1)
      ((AffineMap.lineMap m (a i sign)) '' ({0, 1} : Set ℝ)) at hb
    rw [← segment_eq_image_lineMap, image_pair, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one] at hb
    exact hb
  have hmR (i : Fin 2) (sign : Bool) : m ∈ rad i sign := left_mem_segment ℝ _ _
  have haR (i : Fin 2) (sign : Bool) : a i sign ∈ rad i sign := right_mem_segment ℝ _ _
  have aFu (i : Fin 2) (sign : Bool) :
      rad i sign ∩ {z | lam i.rev z = 0} ⊆ ({m} : Set E) := by
    intro z hz
    have hzI := aJ4 i sign hz.1
    have hzr := (hzero i.rev).subset ⟨gV1 i hzI, hz.2⟩
    fin_cases i
    · exact gaQ.subset ⟨hzI, hzr⟩
    · exact gaQ.subset ⟨hzr, hzI⟩
  have e3D (i : Fin 2) (sign : Bool) :
      ∀ z ∈ rad i sign, side sign (lam i.rev z) := by
    have hz : rad i sign ∩ {z | lam i.rev z = 0} ⊆ {m, a i sign} :=
      fun z hz => Or.inl (aFu i sign hz)
    cases sign
    · exact (dWb i false).eiE (lam i.rev)
        ((hcont i.rev).mono ((aJ4 i false).trans (gV1 i))) hz
        ⟨a i false, haR i false, hstrict i false⟩
    · exact (dWb i true).eDH (lam i.rev)
        ((hcont i.rev).mono ((aJ4 i true).trans (gV1 i))) hz
        ⟨a i true, haR i true, hstrict i true⟩
  have aboQ (i : Fin 2) : rad i false ∩ rad i true = {m} := by
    apply Subset.antisymm
    · exact fun z hz => aFu i false
        ⟨hz.1, le_antisymm (e3D i false z hz.1) (e3D i true z hz.2)⟩
    · rintro z rfl
      exact ⟨hmR i false, hmR i true⟩
  have kjl (i : Fin 2) : I i = rad i false ∪ rad i true := by
    have hinter : segment ℝ (a i false) m ∩ segment ℝ m (a i true) = {m} := by
      simpa only [rad, segment_symm (𝕜 := ℝ) (a i false) m] using aboQ i
    have hb := e3t (hane i false) (hane i true).symm hinter
    have hb' : c8 ℝ (rad i false ∪ rad i true) {a i false, a i true} := by
      simpa only [rad, segment_symm (𝕜 := ℝ) (a i false) m] using hb
    exact (hb'.ftW (fuj i)
      (union_subset (aJ4 i false) (aJ4 i true)) (hab i)).symm
  have eNP (i : Fin 2) (sign : Bool) :
      rad i sign = I i ∩ {z | side sign (lam i.rev z)} := by
    apply Subset.antisymm
    · exact fun z hz => ⟨aJ4 i sign hz, e3D i sign z hz⟩
    · rintro z ⟨hz, hzs⟩
      rcases (kjl i).subset hz with hn | hp
      · cases sign
        · exact hn
        · have he : z = m := aFu i false
            ⟨hn, le_antisymm (e3D i false z hn) hzs⟩
          exact he.symm ▸ hmR i true
      · cases sign
        · have he : z = m := aFu i true
            ⟨hp, le_antisymm hzs (e3D i true z hp)⟩
          exact he.symm ▸ hmR i false
        · exact hp
  have gSV (i : Fin 2) (sign : Bool) : rad i sign ∩ q = {a i sign} := by
    apply Subset.antisymm
    · rintro z ⟨hz, hzq⟩
      rcases (hIq i).subset ⟨aJ4 i sign hz, hzq⟩ with hn | hp
      · cases sign
        · exact hn
        · have hs := e3D i true z hz
          rw [hn] at hs
          exact (not_le_of_gt (hstrict i false) hs).elim
      · cases sign
        · have hs := e3D i false z hz
          rw [hp] at hs
          exact (not_le_of_gt (hstrict i true) hs).elim
        · exact hp
    · rintro z rfl
      exact ⟨haR i sign, haq i sign⟩
  have mZb (eps delta : Bool) : rad 0 delta ∩ rad 1 eps = {m} := by
    apply Subset.antisymm
    · exact fun z hz => gaQ.subset ⟨aJ4 0 delta hz.1, aJ4 1 eps hz.2⟩
    · rintro z rfl
      exact ⟨hmR 0 delta, hmR 1 eps⟩
  let D := fun eps : Bool => J.space ∩ {z | side eps (lam 0 z)}
  let bD := fun eps : Bool => (q ∩ {z | side eps (lam 0 z)}) ∪ I 0
  have hD (eps : Bool) : c8 P2 (D eps) (bD eps) := by
    have hh := hJ.eiy (lam 0) (hcont 0) (fuj 0) (hab 0)
      (hzero 0) (ajO 0) ⟨a 1 false, haq 1 false, hstrict 1 false⟩
      ⟨a 1 true, haq 1 true, hstrict 1 true⟩
    cases eps
    · exact hh.1
    · change c8 P2 (J.space ∩ {z | 0 ≤ lam 0 z})
        ((q ∩ {z | 0 ≤ lam 0 z}) ∪ I 0)
      rw [union_comm]
      exact hh.2
  have asP (eps : Bool) : D eps ∩ {z | lam 1 z = 0} = rad 1 eps := by
    rw [eNP 1 eps]
    ext z
    exact ⟨fun h => ⟨(hzero 1).subset ⟨h.1.1, h.2⟩, h.1.2⟩,
      fun h => ⟨⟨((hzero 1).symm.subset h.1).1, h.2⟩, ((hzero 1).symm.subset h.1).2⟩⟩
  have aboR (eps : Bool) : bD eps ∩ {z | lam 1 z = 0} = {m, a 1 eps} := by
    apply Subset.antisymm
    · rintro z ⟨(hz | hz), hz1⟩
      · have hzR := (eNP 1 eps).symm.subset
          ⟨(hzero 1).subset ⟨hJ.1 hz.1, hz1⟩, hz.2⟩
        exact Or.inr ((gSV 1 eps).subset ⟨hzR, hz.1⟩)
      · exact Or.inl (gaQ.subset ⟨hz, (hzero 1).subset ⟨gV1 0 hz, hz1⟩⟩)
    · rintro z (rfl | rfl)
      · exact ⟨Or.inr (hmI 0).1, hmzero 1⟩
      · exact ⟨Or.inl ⟨haq 1 eps, e3D 1 eps _ (haR 1 eps)⟩,
          ((hzero 1).symm.subset (aJ4 1 eps (haR 1 eps))).2⟩
  have bt4 (eps delta : Bool) : c8 P2 (Q eps delta)
      ((Q eps delta ∩ q) ∪ (rad 0 delta ∪ rad 1 eps)) := by
    have hh := (hD eps).eiy (lam 1)
      ((hcont 1).mono inter_subset_left) (dWb 1 eps) (hane 1 eps).symm
      (asP eps) (aboR eps)
      ⟨a 0 false, Or.inr (aJ4 0 false (haR 0 false)), hstrict 0 false⟩
      ⟨a 0 true, Or.inr (aJ4 0 true (haR 0 true)), hstrict 0 true⟩
    have hb : c8 P2 (D eps ∩ {z | side delta (lam 1 z)})
        ((bD eps ∩ {z | side delta (lam 1 z)}) ∪ rad 1 eps) := by
      cases delta
      · exact hh.1
      · change c8 P2 (D eps ∩ {z | 0 ≤ lam 1 z})
          ((bD eps ∩ {z | 0 ≤ lam 1 z}) ∪ rad 1 eps)
        rw [union_comm]
        exact hh.2
    have o7 : D eps ∩ {z | side delta (lam 1 z)} = Q eps delta := by
      ext z
      exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
    have o9 : (q ∩ {z | side eps (lam 0 z)}) ∩ {z | side delta (lam 1 z)} =
        Q eps delta ∩ q := by
      ext z
      exact ⟨fun h => ⟨⟨hJ.1 h.1.1, h.1.2, h.2⟩, h.1.1⟩,
        fun h => ⟨⟨h.2, h.1.2.1⟩, h.1.2.2⟩⟩
    have lW : (bD eps ∩ {z | side delta (lam 1 z)}) ∪ rad 1 eps =
        (Q eps delta ∩ q) ∪ (rad 0 delta ∪ rad 1 eps) := by
      have hrad : rad 0 delta = I 0 ∩ {z | side delta (lam 1 z)} := eNP 0 delta
      change (((q ∩ {z | side eps (lam 0 z)}) ∪ I 0) ∩
        {z | side delta (lam 1 z)}) ∪ rad 1 eps = _
      rw [union_inter_distrib_right, o9, ← hrad, union_assoc]
    simpa only [o7, lW] using hb
  have gaR (eps delta : Bool) : Q eps delta ∩ (M (sheet 0)).space = rad 0 delta := by
    rw [eNP 0 delta, hIs 0]
    ext z
    constructor
    · exact fun h => ⟨⟨h.1.1, h.2⟩, h.1.2.2⟩
    · intro h
      have hz0 : lam 0 z = 0 := ((hzero 0).symm.subset ((hIs 0).symm.subset h.1)).2
      refine ⟨⟨h.1.1, ?_, h.2⟩, h.1.2⟩
      cases eps <;> simp [side, hz0]
  have gaS (eps delta : Bool) : Q eps delta ∩ (M (sheet 1)).space = rad 1 eps := by
    rw [eNP 1 eps, hIs 1]
    ext z
    constructor
    · exact fun h => ⟨⟨h.1.1, h.2⟩, h.1.2.1⟩
    · intro h
      have hz1 : lam 1 z = 0 := ((hzero 1).symm.subset ((hIs 1).symm.subset h.1)).2
      refine ⟨⟨h.1.1, h.2, ?_⟩, h.1.2⟩
      cases delta <;> simp [side, hz1]
  have klu (eps delta : Bool) : rad 0 delta ⊆ Q eps delta :=
    fun _ hz => ((gaR eps delta).symm.subset hz).1
  have eCY (eps delta : Bool) : rad 1 eps ⊆ Q eps delta :=
    fun _ hz => ((gaS eps delta).symm.subset hz).1
  have acM (v : (M arc).vertices) (hvs : (v : E) ∈ s) :
      ∃ eta : Fin 2 → Bool,
        (∀ i : Fin 2,
          if eta i then
            B v (g (a i.rev false)) i.castSucc < 0 ∧
              0 < B v (g (a i.rev true)) i.castSucc
          else
            0 < B v (g (a i.rev false)) i.castSucc ∧
              B v (g (a i.rev true)) i.castSucc < 0) ∧
        ∀ (i : Fin 2) (sign : Bool) z, z ∈ J.space →
          (side sign (lam i z) ↔
            side (if eta i then sign else !sign) (B v (g z) i.castSucc)) := by
    let mu : Fin 2 → E → ℝ := fun i z => B v (g z) i.castSucc
    have hvK : (v : E) ∈ K.vertices := hMK arc v.property
    have cMg : (K.jZ v).space ⊆ K.space := zV (fun _ ht => ht.1)
    have mZc : J.space ⊆ (K.jZ v).space := by
      intro z hz
      have hV := zV (K.a04
        (Finset.singleton_subset_iff.mpr hvs)) hz
      obtain ⟨w, hw, hzw⟩ := mem_space_iff.mp hV
      obtain ⟨t, ht, hwt⟩ := K.bHa hvK hw
      exact (K.jZ v).convexHull_subset_space ht (hwt hzw)
    have hFg (z : E) (hz : z ∈ K.space) : F (g z) = z := by
      rw [← hH (g z)]
      have he : g z = H.symm ⟨z, hz⟩ := Subtype.ext (hg ⟨z, hz⟩)
      rw [he, H.apply_symm_apply]
    have cLA : InjOn (fun z => B v (g z)) (K.jZ v).space := by
      intro x hx y hy he
      have hxy : (g x : X) = (g y : X) := (B v).injOn ((hB v).1 hx) ((hB v).1 hy) he
      exact (hFg x (cMg hx)).symm.trans ((congrArg F hxy).trans (hFg y (cMg hy)))
    have bHN (i : Fin 2) : ContinuousOn (mu i) J.space :=
      (continuous_apply i.castSucc).comp_continuousOn
        ((B v).continuousOn.comp (abw.continuousOn.mono hJK)
          (fun _ hz => (hB v).1 (mZc hz)))
    have aom (i : Fin 2) : J.space ∩ {z | mu i z = 0} = I i := by
      rw [hIs]
      ext z
      constructor
      · rintro ⟨hz, hzi⟩
        exact ⟨hz, (aer i z (hJK hz)).mpr
          (((hB v).2.2.2 i (g z) ((hB v).1 (mZc hz))).mpr
            ⟨interior_subset (hJR hz), hzi⟩)⟩
      · rintro ⟨hz, hzi⟩
        exact ⟨hz, (((hB v).2.2.2 i (g z) ((hB v).1 (mZc hz))).mp
          ((aer i z (hJK hz)).mp hzi)).2⟩
    have ajv (i : Fin 2) : ∃ eta : Bool,
        if eta then mu i (a i.rev false) < 0 ∧ 0 < mu i (a i.rev true)
          else 0 < mu i (a i.rev false) ∧ mu i (a i.rev true) < 0 := by
      let N := (M (sheet i.rev)).jZ v
      let r : V3 →ᴬ[ℝ] P2 := ((ContinuousLinearMap.proj i.castSucc).prod
        (ContinuousLinearMap.proj (2 : Fin 3))).toContinuousAffineMap
      let ell : E → P2 := fun z => r (B v (g z))
      have hNK : N ≤ K.jZ v := fun _ hw =>
        ⟨hMK (sheet i.rev) hw.1, hMK (sheet i.rev) hw.2⟩
      have hNz (z : E) (hz : z ∈ N.space) : B v (g z) i.rev.castSucc = 0 := by
        have cje := zV hNK hz
        have hzS := zV (show N ≤ M (sheet i.rev) from fun _ hw => hw.1) hz
        exact (((hB v).2.2.2 i.rev (g z) ((hB v).1 cje)).mp
          ((aer i.rev z (cMg cje)).mp hzS)).2
      have hell : N.n9 ell :=
        (show N.n9 (fun z => B v (g z)) from
          fun w hw => (hB v).2.1 w (hNK hw)).postcomp r
      have ccn : InjOn ell N.space := by
        intro x hx y hy he
        apply cLA (zV hNK hx) (zV hNK hy)
        have hf0 := congrArg Prod.fst he
        have hf1 := congrArg Prod.snd he
        ext j
        fin_cases i <;> fin_cases j
        · exact hf0
        · exact (hNz x hx).trans (hNz y hy).symm
        · exact hf1
        · exact (hNz x hx).trans (hNz y hy).symm
        · exact hf0
        · exact hf1
      obtain ⟨htf, hst, htc⟩ := aEF i.rev false
      obtain ⟨huf, hsu, huc⟩ := aEF i.rev true
      have hsf : s ∈ (M (sheet i.rev)).faces :=
        (M (sheet i.rev)).down_closed htf hst ((M arc).nonempty_of_mem_faces hs)
      have hsN : s ∈ N.faces :=
        ⟨hsf, by simpa only [Finset.insert_eq_of_mem hvs] using hsf⟩
      have htN : T i.rev false ∈ N.faces :=
        ⟨htf, by simpa only [Finset.insert_eq_of_mem (hst hvs)] using htf⟩
      have huN : T i.rev true ∈ N.faces :=
        ⟨huf, by simpa only [Finset.insert_eq_of_mem (hsu hvs)] using huf⟩
      have htu : T i.rev false ≠ T i.rev true :=
        fun he => hab i.rev (congrArg (fun w : Finset E => w.centroid ℝ id) he)
      have hsign := hell.cWc ccn hsN htN huN
        (by simpa using hcard) (by simpa using htc) (by simpa using huc)
        hst hsu htu (LinearMap.fst ℝ ℝ ℝ).toAffineMap
        (by intro hz; have h := congrArg (fun L : P2 →ₗ[ℝ] ℝ => L (1, 0)) hz; norm_num at h)
        (by
          intro z hzs
          have cje : z ∈ (K.jZ v).space :=
            (K.jZ v).subset_space
              ⟨hMK arc hs, by simpa only [Finset.insert_eq_of_mem hvs] using hMK arc hs⟩ hzs
          have hzA := (afn z (cMg cje)).mp ((M arc).subset_space hs hzs)
          have hz0 := (((hB v).2.2.1 (g z) ((hB v).1 cje)).mp hzA).2
          change B v (g z) i.castSucc = 0
          fin_cases i
          · exact hz0.1
          · exact hz0.2)
      change (mu i (a i.rev false) < 0 ∧ 0 < mu i (a i.rev true)) ∨
        (0 < mu i (a i.rev false) ∧ mu i (a i.rev true) < 0) at hsign
      exact hsign.elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩)
    choose eta jh using ajv
    have rb2 (i : Fin 2) (sign : Bool) :
        MapsTo (mu i) (J.space ∩ {z | side sign (lam i z)})
          {y | side (if eta i then sign else !sign) y} := by
      have hh := hJ.eiy (lam i) (hcont i) (fuj i) (hab i)
        (hzero i) (ajO i)
        ⟨a i.rev false, haq i.rev false, by
          simpa only [Fin.rev_rev, Bool.false_eq_true, if_false] using hstrict i.rev false⟩
        ⟨a i.rev true, haq i.rev true, by
          simpa only [Fin.rev_rev, if_true] using hstrict i.rev true⟩
      have hd : c8 P2 (J.space ∩ {z | side sign (lam i z)})
          ((q ∩ {z | side sign (lam i z)}) ∪ I i) := by
        cases sign
        · exact hh.1
        · change c8 P2 (J.space ∩ {z | 0 ≤ lam i z})
            ((q ∩ {z | 0 ≤ lam i z}) ∪ I i)
          rw [union_comm]
          exact hh.2
      have hz : (J.space ∩ {z | side sign (lam i z)}) ∩ {z | mu i z = 0} ⊆
          (q ∩ {z | side sign (lam i z)}) ∪ I i :=
        fun z hz => Or.inr ((aom i).subset ⟨hz.1.1, hz.2⟩)
      have hw : a i.rev sign ∈ J.space ∩ {z | side sign (lam i z)} :=
        ⟨gV1 i.rev (aJ4 i.rev sign (haR i.rev sign)), by
          change side sign (lam i (a i.rev sign))
          simpa only [Fin.rev_rev] using e3D i.rev sign _ (haR i.rev sign)⟩
      have hi := jh i
      cases he : eta i <;> cases sign
      · change MapsTo (mu i) _ (Ici 0)
        exact hd.eDH (mu i) ((bHN i).mono inter_subset_left)
          hz ⟨a i.rev false, hw, (show 0 < mu i (a i.rev false) ∧
            mu i (a i.rev true) < 0 from by
              simpa only [he, Bool.false_eq_true, if_false] using hi).1⟩
      · change MapsTo (mu i) _ (Iic 0)
        exact hd.eiE (mu i) ((bHN i).mono inter_subset_left)
          hz ⟨a i.rev true, hw, (show 0 < mu i (a i.rev false) ∧
            mu i (a i.rev true) < 0 from by
              simpa only [he, Bool.false_eq_true, if_false] using hi).2⟩
      · change MapsTo (mu i) _ (Iic 0)
        exact hd.eiE (mu i) ((bHN i).mono inter_subset_left)
          hz ⟨a i.rev false, hw, (show mu i (a i.rev false) < 0 ∧
            0 < mu i (a i.rev true) from by simpa only [he, if_true] using hi).1⟩
      · change MapsTo (mu i) _ (Ici 0)
        exact hd.eDH (mu i) ((bHN i).mono inter_subset_left)
          hz ⟨a i.rev true, hw, (show mu i (a i.rev false) < 0 ∧
            0 < mu i (a i.rev true) from by simpa only [he, if_true] using hi).2⟩
    refine ⟨eta, jh, ?_⟩
    intro i sign z hz
    refine ⟨fun h => rb2 i sign ⟨hz, h⟩, ?_⟩
    intro h
    by_cases kH : side sign (lam i z)
    · exact kH
    have abZ : side (!sign) (lam i z) := by
      cases sign
      · exact le_of_lt (lt_of_not_ge kH)
      · exact le_of_lt (lt_of_not_ge kH)
    have hw : side (if eta i then !sign else !(!sign)) (mu i z) :=
      rb2 i (!sign) ⟨hz, abZ⟩
    have hnot : (if eta i then !sign else !(!sign)) = !(if eta i then sign else !sign) := by
      cases eta i <;> rfl
    rw [hnot] at hw
    have hboth (d : Bool) (x : ℝ) (ha : side d x) (hb : side (!d) x) : x = 0 := by
      cases d
      · exact le_antisymm ha hb
      · exact le_antisymm hb ha
    have hmu := hboth (if eta i then sign else !sign) (mu i z) h hw
    have hz0 : lam i z = 0 := ((hzero i).symm.subset ((aom i).subset ⟨hz, hmu⟩)).2
    cases sign <;> simp only [side, hz0, le_rfl, if_true, Bool.false_eq_true, if_false]
  refine ⟨p, T, hps, hpR, hJ, hJR, dYm, aso, cUm, abz, gaQ,
    ?_, ?_, ?_, ?_, acM⟩
  · intro i
    refine ⟨hIs i, fuj i, kjl i, ?_, ?_⟩
    · obtain ⟨_, _, _, _, _, _, _, hco, _⟩ := ht i
      exact hco
    · intro sign
      exact ⟨(aEF i sign).1, (aEF i sign).2.1, (aEF i sign).2.2,
        hane i sign, dWb i sign, gSV i sign, eNP i sign, hstrict i sign⟩
  · intro eps delta
    let U := rad 0 delta ∪ rad 1 eps
    let O := Q eps delta ∩ q
    have hUQ : U ⊆ Q eps delta := union_subset (klu eps delta) (eCY eps delta)
    have bCl : c8 ℝ U {a 0 delta, a 1 eps} := by
      have hinter : segment ℝ (a 0 delta) m ∩ segment ℝ m (a 1 eps) = {m} := by
        simpa only [rad, segment_symm (𝕜 := ℝ) (a 0 delta) m] using mZb eps delta
      have hb := e3t (hane 0 delta) (hane 1 eps).symm hinter
      simpa only [rad, segment_symm (𝕜 := ℝ) (a 0 delta) m] using hb
    have rP : a 0 delta ≠ a 1 eps := by
      intro he
      exact hane 0 delta ((mZb eps delta).subset
        ⟨haR 0 delta, he.symm ▸ haR 1 eps⟩)
    have hUO : U ∩ O = {a 0 delta, a 1 eps} := by
      apply Subset.antisymm
      · rintro z ⟨hz | hz, _, hzq⟩
        · exact Or.inl ((gSV 0 delta).subset ⟨hz, hzq⟩)
        · exact Or.inr ((gSV 1 eps).subset ⟨hz, hzq⟩)
      · rintro z (rfl | rfl)
        · exact ⟨Or.inl (haR 0 delta), klu eps delta (haR 0 delta), haq 0 delta⟩
        · exact ⟨Or.inr (haR 1 eps), eCY eps delta (haR 1 eps), haq 1 eps⟩
    obtain ⟨O', hO', oL, hinter⟩ := (bt4 eps delta).bG2
      bCl subset_union_right rP
    have bnl : O' = O := by
      apply Subset.antisymm
      · intro z hz
        by_cases hzU : z ∈ U
        · exact (hUO.symm.subset (hinter.subset ⟨hzU, hz⟩)).2
        · exact (oL.subset (Or.inr hz)).resolve_right hzU
      · intro z hz
        by_cases hzU : z ∈ U
        · exact hO'.1 (hUO.subset ⟨hzU, hz⟩)
        · exact (oL.symm.subset (Or.inl hz)).resolve_left hzU
    have fTy : c8 ℝ O {a 0 delta, a 1 eps} := by
      rw [← bnl]
      exact hO'
    exact ⟨bt4 eps delta, bCl, fTy, hUO,
      gaR eps delta, gaS eps delta, mZb eps delta⟩
  · intro eps delta
    have hboth (sign : Bool) {x : ℝ} (hs : side sign x) (ht : side (!sign) x) : x = 0 := by
      cases sign
      · exact le_antisymm hs ht
      · exact le_antisymm ht hs
    have rb3 (ep de : Bool) : m ∈ Q ep de := by
      refine ⟨gV1 0 (hmI 0).1, ?_, ?_⟩
      · cases ep <;> simp [side, hmzero]
      · cases de <;> simp [side, hmzero]
    refine ⟨?_, ?_, ?_⟩
    · apply Subset.antisymm
      · intro z hz
        have hz1 := hboth delta hz.1.2.2 hz.2.2.2
        apply (gaS eps delta).subset
        exact ⟨hz.1, ((hIs 1).subset ((hzero 1).subset ⟨hz.1.1, hz1⟩)).2⟩
      · exact fun z hz => ⟨eCY eps delta hz, eCY eps (!delta) hz⟩
    · apply Subset.antisymm
      · intro z hz
        have hz0 := hboth eps hz.1.2.1 hz.2.2.1
        apply (gaR eps delta).subset
        exact ⟨hz.1, ((hIs 0).subset ((hzero 0).subset ⟨hz.1.1, hz0⟩)).2⟩
      · exact fun z hz => ⟨klu eps delta hz, klu (!eps) delta hz⟩
    · apply Subset.antisymm
      · intro z hz
        exact gaQ.subset ⟨(hzero 0).subset ⟨hz.1.1, hboth eps hz.1.2.1 hz.2.2.1⟩,
          (hzero 1).subset ⟨hz.1.1, hboth delta hz.1.2.2 hz.2.2.2⟩⟩
      · rintro z rfl
        exact ⟨rb3 eps delta, rb3 (!eps) (!delta)⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨eps, hz⟩ := mem_iUnion.mp hz
      obtain ⟨delta, hz⟩ := mem_iUnion.mp hz
      exact hz.1
    · intro hz
      have hsign (x : ℝ) : ∃ sign : Bool, side sign x := by
        rcases le_total x 0 with hx | hx
        · exact ⟨false, hx⟩
        · exact ⟨true, hx⟩
      obtain ⟨eps, oQ⟩ := hsign (lam 0 z)
      obtain ⟨delta, hdelta⟩ := hsign (lam 1 z)
      exact mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, hz, oQ, hdelta⟩⟩
end PoincareMT.aY.dO
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem mUR
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] {C : Set X}
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (H : C ≃ₜ K.space) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (v : E) (hvK : v ∈ K.vertices) (hvC : (g v : X) ∈ interior C)
    (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ v).space B.source)
    (n8 : (K.jZ v).n9 (fun z => B (g z)))
    (aom : ∀ i : Fin 2, B (g v) i.castSucc = 0) (signs : Fin 2 → Bool) :
    let V := K.m6 {v}
    let cuts := {z | ∀ i : Fin 2,
      if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0}
    c8 V3 (V.space ∩ cuts)
      {z | z ∈ V.space ∧ z ∈ cuts ∧
        (z ∈ (V.link v).space ∨ ∃ i : Fin 2, B (g z) i.castSucc = 0)} := by
  classical
  let V := K.m6 {v}
  let J := K.aaB
  have hJs : J.space = K.space := K.azA.aaN
  let H' : C ≃ₜ J.space := H.trans (Homeomorph.setCongr hJs.symm)
  have hg' (z : J.space) : (g z : X) = (H'.symm z : X) := hg ⟨z, hJs.subset z.property⟩
  have hvJ : v ∈ J.vertices := K.azA.c4S hvK
  have hVeq : V = J.jZ v := K.bNp hvK
  have aor : ∀ s ∈ V.faces, ∃ t ∈ (K.jZ v).faces,
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) :=
    fun _ hs => K.bHa hvK hs
  have hVB : MapsTo (fun z => (g z : X)) V.space B.source := by
    intro z hz
    obtain ⟨s, hs, hzs⟩ := mem_space_iff.mp hz
    obtain ⟨t, ht, hst⟩ := aor s hs
    exact hsource ((K.jZ v).convexHull_subset_space ht (hst hzs))
  have hvV : v ∈ V.vertices := by
    rw [hVeq]
    change {v} ∈ J.faces ∧ insert v {v} ∈ J.faces
    exact ⟨hvJ, by simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self v)]
      using (show {v} ∈ J.faces from hvJ)⟩
  have d5b : V.jZ v = V := by
    rw [hVeq]
    ext s
    change ((s ∈ J.faces ∧ insert v s ∈ J.faces) ∧
      insert v s ∈ J.faces ∧ insert v (insert v s) ∈ J.faces) ↔
      s ∈ J.faces ∧ insert v s ∈ J.faces
    simp only [Finset.insert_idem, and_self, and_assoc]
  have hnb := J.dgd
    K.buk H' g hg' hvJ hvC B (hVeq ▸ hVB)
  rw [← hVeq] at hnb
  obtain ⟨hinj, _, hint⟩ := hnb
  let f : E → V3 := fun z => B (g z) - B (g v)
  let shift : V3 →ᴬ[ℝ] V3 :=
    ContinuousAffineMap.id ℝ V3 - ContinuousAffineMap.const ℝ V3 (B (g v))
  have hf : V.n9 f := (n8.cVI aor).postcomp shift
  have hfi : InjOn f V.space := by
    intro x hx y hy hxy
    exact hinj hx hy (sub_left_inj.mp hxy)
  have hfp : f v = 0 := sub_self _
  have hfint : (0 : V3) ∈ interior (f '' V.space) := by
    have himage : f '' V.space = (Homeomorph.subRight (B (g v))) ''
        ((fun z => B (g z)) '' V.space) := by rw [image_image]; rfl
    rw [himage, ← Homeomorph.image_interior]
    exact ⟨B (g v), hint, sub_self _⟩
  have jU (z : E) (i : Fin 2) : f z i.castSucc = B (g z) i.castSucc := by
    simp only [f, Pi.sub_apply, aom i, sub_zero]
  let cuts : Fin 2 → V3 →ₗ[ℝ] ℝ := fun i =>
    if signs i then LinearMap.proj i.castSucc else -(LinearMap.proj i.castSucc)
  have mo : ∃ w : V3, ∀ i, 0 < cuts i w := by
    refine ⟨![if signs 0 then 1 else -1, if signs 1 then 1 else -1, 0], ?_⟩
    intro i
    fin_cases i
    · cases hs : signs 0 <;> norm_num [cuts, hs]
    · cases hs : signs 1 <;> norm_num [cuts, hs]
  have fZm (z : E) : (∀ i, 0 ≤ cuts i (f z)) ↔ ∀ i : Fin 2,
      if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0 := by
    apply forall_congr'
    intro i
    cases hi : signs i <;> simp only [cuts, hi, Bool.false_eq_true, ↓reduceIte,
      LinearMap.neg_apply, LinearMap.proj_apply, jU, neg_nonneg]
  have eDK (z : E) : (∃ i, cuts i (f z) = 0) ↔
      ∃ i : Fin 2, B (g z) i.castSucc = 0 := by
    apply exists_congr
    intro i
    cases hi : signs i <;> simp only [cuts, hi, Bool.false_eq_true, ↓reduceIte,
      LinearMap.neg_apply, LinearMap.proj_apply, jU, neg_eq_zero]
  have hball := hf.gTn (K.cwl {v})
    hfi hvV d5b hfp hfint (ContinuousLinearEquiv.refl ℝ V3) cuts mo
  simpa only [fZm, eDK, mem_setOf_eq] using hball
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem aU6.mZK
    {X ι : Type*} [Qd X]
    {e : ι → Qb X V3} {f : V2 → X} {R : Set X} {x y : V2}
    (C : aU6 e f R x y) :
    ∃ D : aU6 e f R x y, x ∈ D.left ∧ y ∈ D.right := by
  rcases C.labels with h | h
  · exact ⟨C, h⟩
  let L : V3 ≃L[ℝ] V3 :=
    ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin 3 ↦ ℝ) (Equiv.swap 0 1)
  have hL0 (z : V3) : L z 0 = z 1 := by
    simp [L, ContinuousLinearEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  have hL1 (z : V3) : L z 1 = z 0 := by
    simp [L, ContinuousLinearEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  have hL2 (z : V3) : L z 2 = z 2 := by
    simp [L, ContinuousLinearEquiv.piCongrLeft, Equiv.piCongrLeft_apply,
      Equiv.swap_apply_def, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  let T := C.chart.trans L.toHomeomorph.toOpenPartialHomeomorph
  have hTs : T.source = C.chart.source := by
    ext z
    simp [T]
  have hTv (z : X) : T z = L (C.chart z) := rfl
  have hPL (k : ι) : (e k).symm.trans T ∈ jz V3 := by
    let W := (e k).symm.trans C.chart
    have hW : k7 W W.source :=
      (amL _).mp (C.compatible k)
    have hcomp := (adV
      L.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp hW
    apply (amL _).mpr
    exact hcomp.mono ((e k).symm.trans T).open_source
      (fun z hz ↦ ⟨⟨hz.1, hTs.subset hz.2⟩, mem_univ _⟩)
  refine ⟨{
    chart := T
    left := C.right
    right := C.left
    b7Z := C.b70
    b70 := C.b7Z
    bEg := C.bEh
    bEh := C.bEg
    disjoint := C.disjoint.symm
    labels := Or.inl h
    point := hTs.symm ▸ C.point
    brY := C.brZ
    brZ := C.brY
    aS1 := by rw [hTs, C.aS1, union_comm]
    compatible := hPL
    blR := by
      intro z hz
      rw [hTv, hL0]
      exact C.blS z (hTs.subset hz)
    blS := by
      intro z hz
      rw [hTv, hL1]
      exact C.blR z (hTs.subset hz)
    region := by
      rcases C.region with hin | hout
      · exact Or.inl (hTs.subset.trans hin)
      · right
        constructor <;> intro z hz <;> rw [hTv, hL2]
        · exact hout.1 z (hTs.subset hz)
        · exact hout.2 z (hTs.subset hz)
  }, h⟩
end PoincareMT.aY.dO
end
section
open Set
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
def aIu (i : Bool) (p : P2) : C3 :=
  ((p.2, if i then -p.2 else p.2), p.1)
theorem brU (i : Bool) {p : P2} (hp : p ∈ source) :
    aIu i p ∈ iG := by
  cases i
  · exact ⟨⟨hp.2, hp.2⟩, hp.1⟩
  · refine ⟨⟨hp.2, ?_⟩, hp.1⟩
    change -1 ≤ -p.2 ∧ -p.2 ≤ 1
    constructor <;> linarith [hp.2.1, hp.2.2]
theorem rch (i j : Bool) (p q : P2) :
    aIu i p = aIu j q ↔ p = q ∧ (i = j ∨ p.2 = 0) := by
  constructor
  · intro h
    have hpq : p = q := congrArg (fun z : C3 ↦ (z.2, z.1.1)) h
    refine ⟨hpq, ?_⟩
    subst q
    by_cases hij : i = j
    · exact Or.inl hij
    · right
      have hu := congrArg (fun z : C3 ↦ z.1.2) h
      cases i <;> cases j
      · exact False.elim (hij rfl)
      · change p.2 = -p.2 at hu
        linarith
      · change -p.2 = p.2 at hu
        linarith
      · exact False.elim (hij rfl)
  · rintro ⟨rfl, hij | hp⟩
    · rw [hij]
    · cases i <;> cases j <;> simp [aIu, hp]
theorem rck
    {E X : Type*} {S : Set E} (c : Bool → P2 → E) {f : E → X} {τ : C3 → X}
    (hdisj : Disjoint (c false '' source) (c true '' source)) (hτ : InjOn τ iG)
    (kL : S ∩ f ⁻¹' (τ '' iG) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (i : Bool) (p : source) {x : E} (hx : x ∈ S) :
    (x ≠ c i p ∧ f x = f (c i p)) ↔ p.val.2 = 0 ∧ x = c (!i) (p.val.1, 0) := by
  have aer (j : Bool) (q : P2) (hq : q ∈ source) :
      f (c j q) = τ (aIu j q) := by
    cases j
    · exact h0 q hq
    · exact h1 q hq
  have mD (j : Bool) {p q : P2} (hp : p ∈ source) (hq : q ∈ source) :
      c (!j) q ≠ c j p := by
    cases j
    · intro h
      exact disjoint_left.mp hdisj ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    · intro h
      exact disjoint_left.mp hdisj ⟨q, hq, h⟩ ⟨p, hp, rfl⟩
  constructor
  · rintro ⟨hne, heq⟩
    have mF8 : x ∈ S ∩ f ⁻¹' (τ '' iG) :=
      ⟨hx, ⟨aIu i p, brU i p.property,
        ((aer i p p.property).symm.trans heq.symm)⟩⟩
    have mIM : ∃ j q, q ∈ source ∧ c j q = x := by
      rcases kL.subset mF8 with ⟨q, hq, hqx⟩ | ⟨q, hq, hqx⟩
      · exact ⟨false, q, hq, hqx⟩
      · exact ⟨true, q, hq, hqx⟩
    obtain ⟨j, q, hq, rfl⟩ := mIM
    have jU := hτ (brU j hq)
      (brU i p.property)
      ((aer j q hq).symm.trans (heq.trans (aer i p p.property)))
    obtain ⟨hqp, hji | hzero⟩ := (rch j i q p).mp jU
    · exact False.elim (hne (by rw [hji, hqp]))
    · have hji : j ≠ i := by
        intro hji
        exact hne (by rw [hji, hqp])
      have hj : j = !i := by cases i <;> cases j <;> simp_all
      have hp0 : p.val.2 = 0 := (congrArg Prod.snd hqp).symm.trans hzero
      refine ⟨hp0, ?_⟩
      rw [hj, hqp]
      exact congrArg (c (!i)) (Prod.ext rfl hp0)
  · rintro ⟨hp0, rfl⟩
    have hcenter : (p.val.1, (0 : ℝ)) ∈ source := ⟨p.property.1, by norm_num⟩
    refine ⟨mD i p.property hcenter, ?_⟩
    rw [aer (!i) _ hcenter, aer i p p.property]
    apply congrArg τ
    apply (rch (!i) i (p.val.1, 0) p).mpr
    exact ⟨Prod.ext rfl hp0.symm, Or.inr rfl⟩
theorem rcl
    {E X : Type*} {S : Set E} (c : Bool → P2 → E) {f : E → X} {τ : C3 → X}
    (hcS : ∀ i, MapsTo (c i) source S)
    (hdisj : Disjoint (c false '' source) (c true '' source)) (hτ : InjOn τ iG)
    (kL : S ∩ f ⁻¹' (τ '' iG) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (i : Bool) (p : source) :
    (∃ x ∈ S, x ≠ c i p ∧ f x = f (c i p)) ↔ p.val.2 = 0 := by
  constructor
  · rintro ⟨x, hx, avi⟩
    exact ((rck c hdisj hτ kL h0 h1 i p hx).mp avi).1
  · intro hp0
    have hcenter : (p.val.1, (0 : ℝ)) ∈ source := ⟨p.property.1, by norm_num⟩
    refine ⟨c (!i) (p.val.1, 0), hcS (!i) hcenter, ?_⟩
    exact (rck c hdisj hτ kL h0 h1 i p
      (hcS (!i) hcenter)).mpr ⟨hp0, rfl⟩
theorem mZo
    {E X : Type*} {S : Set E} (c : Bool → P2 → E) {f : E → X} {τ : C3 → X}
    (hcS : ∀ i, MapsTo (c i) source S)
    (hdisj : Disjoint (c false '' source) (c true '' source)) (hτ : InjOn τ iG)
    (kL : S ∩ f ⁻¹' (τ '' iG) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1)) :
    {x : E | x ∈ S ∧ ∃ y ∈ S, f x = f y ∧ x ≠ y} ∩
      ((c false '' source) ∪ (c true '' source)) =
        (c false '' arm 0) ∪ (c true '' arm 0) := by
  have hpoint (i : Bool) (p : P2) (hp : p ∈ source) :
      (c i p ∈ S ∧ ∃ y ∈ S, f (c i p) = f y ∧ c i p ≠ y) ↔ p.2 = 0 := by
    constructor
    · rintro ⟨_, y, hy, heq, hne⟩
      exact (rcl c hcS hdisj hτ kL h0 h1 i ⟨p, hp⟩).mp
        ⟨y, hy, Ne.symm hne, heq.symm⟩
    · intro hp0
      obtain ⟨y, hy, hne, heq⟩ :=
        (rcl c hcS hdisj hτ kL h0 h1 i ⟨p, hp⟩).mpr hp0
      exact ⟨hcS i hp, y, hy, heq.symm, Ne.symm hne⟩
  have hcenter : arm 0 ⊆ source :=
    (cVX false).trans (bNo false)
  ext x
  constructor
  · rintro ⟨hx, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩⟩
    · exact Or.inl ⟨p, ⟨hp.1, (hpoint false p hp).mp hx⟩, rfl⟩
    · exact Or.inr ⟨p, ⟨hp.1, (hpoint true p hp).mp hx⟩, rfl⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨(hpoint false p (hcenter hp)).mpr hp.2, Or.inl ⟨p, hcenter hp, rfl⟩⟩
    · exact ⟨(hpoint true p (hcenter hp)).mpr hp.2, Or.inr ⟨p, hcenter hp, rfl⟩⟩
theorem kly
    {E : Type*} (c : P2 → E) (hci : InjOn c source) (positive : Bool)
    {A : Set E} (kS : A ∩ c '' source = c '' arm (adl positive)) :
    Disjoint (c '' arm 0) A := by
  have hcenter : arm 0 ⊆ source :=
    (cVX false).trans (bNo false)
  apply disjoint_left.mpr
  intro x hx hxA
  exact disjoint_left.mp (eC6 c hci positive) hx
    (kS.subset ⟨hxA, image_mono hcenter hx⟩)
theorem rcm
    {E : Type*} (c : P2 → E) {A : Set E} (kS : A ∩ c '' source = ∅) :
    Disjoint (c '' arm 0) A := by
  have hcenter : arm 0 ⊆ source :=
    (cVX false).trans (bNo false)
  apply disjoint_left.mpr
  intro x hx hxA
  exact Set.notMem_empty x (kS.subset ⟨hxA, image_mono hcenter hx⟩)
theorem mZp
    {E : Type*} (c : Bool → P2 → E) (hci : ∀ i, InjOn (c i) source)
    {A M C : Set E} (s0 s1 : Bool)
    (hA0 : A ∩ c false '' source = c false '' arm (adl (!s0)))
    (hA1 : A ∩ c true '' source = ∅)
    (hM0 : M ∩ c false '' source = c false '' arm (adl s0))
    (hM1 : M ∩ c true '' source = c true '' arm (adl s1))
    (hC0 : C ∩ c false '' source = ∅)
    (hC1 : C ∩ c true '' source = c true '' arm (adl (!s1))) :
    Disjoint (c false '' arm 0) ((A ∪ M) ∪ C) ∧
      Disjoint (c true '' arm 0) ((A ∪ M) ∪ C) := by
  constructor
  · exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨kly (c false) (hci false) (!s0) hA0,
        kly (c false) (hci false) s0 hM0⟩,
      rcm (c false) hC0⟩
  · exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨rcm (c true) hA1,
        kly (c true) (hci true) s1 hM1⟩,
      kly (c true) (hci true) (!s1) hC1⟩
end PoincareMT.aY.dO.aef
end
section
open Set Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
noncomputable def aBL (s0 s1 : Bool) : C3 →ᴬ[ℝ] C3 :=
  let xy := ContinuousLinearMap.fst ℝ P2 ℝ
  let x := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp xy).toContinuousAffineMap
  let y := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp xy).toContinuousAffineMap
  let t := (ContinuousLinearMap.snd ℝ P2 ℝ).toContinuousAffineMap
  if s0 then
    if s1 then ((-y).prod x).prod t else (x.prod (-y)).prod t
  else
    if s1 then ((-x).prod y).prod t else (y.prod (-x)).prod t
theorem eCg (s0 s1 : Bool) (z : C3) :
    (aBL s0 s1 z).2 = z.2 := by
  cases s0 <;> cases s1 <;> rfl
theorem iVG (s0 s1 : Bool) (z : C3) :
    aBL s0 s1 (aBL (!s1) (!s0) z) = z := by
  cases s0 <;> cases s1 <;> simp [aBL]
theorem iRG (s0 s1 : Bool) :
    Function.Injective (aBL s0 s1) := by
  intro x y h
  have h' := congrArg (aBL (!s1) (!s0)) h
  have hx := iVG (!s1) (!s0) x
  have hy := iVG (!s1) (!s0) y
  simp only [Bool.not_not] at hx hy
  exact hx.symm.trans (h'.trans hy)
theorem brR (s0 s1 : Bool) (z : C3) :
    aBL s0 s1 z ∈ iG ↔ z ∈ iG := by
  rcases z with ⟨⟨x, y⟩, t⟩
  cases s0 <;> cases s1 <;>
    simp [aBL, iG, Prod.le_def, neg_le, and_comm, and_left_comm, and_assoc]
theorem abpz (s0 s1 : Bool) :
    aBL s0 s1 '' iG = iG := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact (brR s0 s1 z).mpr hz
  · intro z hz
    exact ⟨aBL (!s1) (!s0) z,
      (brR (!s1) (!s0) z).mpr hz,
      iVG s0 s1 z⟩
noncomputable def abpA (s0 s1 : Bool) : iG ≃ₜ iG where
  toFun z := ⟨aBL s0 s1 z,
    (brR s0 s1 z).mpr z.property⟩
  invFun z := ⟨aBL (!s1) (!s0) z,
    (brR (!s1) (!s0) z).mpr z.property⟩
  left_inv z := by
    apply Subtype.ext
    have h := iVG (!s1) (!s0) (z : C3)
    simpa only [Bool.not_not] using h
  right_inv z := Subtype.ext (iVG s0 s1 z)
  continuous_toFun := ((aBL s0 s1).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((aBL (!s1) (!s0)).continuous.comp continuous_subtype_val).subtype_mk _
theorem qSX {X : Type*} [Qd X]
    (τ : C3 → X) (hτ : Topology.IsEmbedding (fun z : iG => τ z)) (s0 s1 : Bool) :
    Topology.IsEmbedding (fun z : iG => (τ ∘ aBL s0 s1) z) :=
  hτ.comp (abpA s0 s1).isEmbedding
theorem iOQ
    {F X ι : Type*} [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
    [Qd X] (e : ι → Qb X F)
    {τ : C3 → X} (hτ : e5 e τ iG) (s0 s1 : Bool) :
    e5 e (τ ∘ aBL s0 s1) iG := by
  have agg := ((aa2 (show (-1 : ℝ) < 1 by norm_num)).prod
    (aa2 (show (-1 : ℝ) < 1 by norm_num))).prod
    (aa2 (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := agg
  have hPL : fF (aBL s0 s1) K.space :=
    ⟨K, hK, rfl, K.wY (aBL s0 s1)⟩
  have hmaps : MapsTo (aBL s0 s1) K.space iG := fun z hz =>
    (brR s0 s1 z).mpr (hKs.subset hz)
  simpa only [hKs, iG] using hτ.afH K hK hPL hmaps
theorem mZs (s0 s1 : Bool) (t : ℝ) :
    aBL s0 s1 ((-1, 1), t) =
      ((adl (!s0), adl (!s0)), t) ∧
    aBL s0 s1 ((-1, -1), t) =
      ((adl s1, -adl s1), t) ∧
    aBL s0 s1 ((1, -1), t) =
      ((adl s0, adl s0), t) ∧
    aBL s0 s1 ((1, 1), t) =
      ((adl (!s1), -adl (!s1)), t) := by
  cases s0 <;> cases s1 <;> norm_num [aBL, adl]
theorem iOR {X : Type*} (τ : C3 → X) (s0 s1 : Bool) :
    (τ ∘ aBL s0 s1) '' iG = τ '' iG := by
  rw [image_comp, abpz]
theorem iRH
    {E X : Type*} (f : E → X) (c0 c1 : P2 → E) (τ : C3 → X)
    (h0 : ∀ p ∈ source, f (c0 p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c1 p) = τ ((p.2, -p.2), p.1))
    (s0 s1 : Bool) (t : Icc (0 : ℝ) 1) :
    f (c0 (t, adl (!s0))) = (τ ∘ aBL s0 s1) ((-1, 1), t) ∧
    f (c1 (t, adl s1)) = (τ ∘ aBL s0 s1) ((-1, -1), t) ∧
    f (c0 (t, adl s0)) = (τ ∘ aBL s0 s1) ((1, -1), t) ∧
    f (c1 (t, adl (!s1))) = (τ ∘ aBL s0 s1) ((1, 1), t) := by
  have hmem (s : Bool) : ((t : ℝ), adl s) ∈ source :=
    b7L s ⟨t.property, rfl⟩
  obtain ⟨hA, hL, hR, hC⟩ := mZs s0 s1 (t : ℝ)
  dsimp only [Function.comp_apply]
  rw [hA, hL, hR, hC]
  exact ⟨h0 _ (hmem (!s0)), h1 _ (hmem s1), h0 _ (hmem s0), h1 _ (hmem (!s1))⟩
end PoincareMT.aY.dO.aef
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open Filter
open scoped Topology
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
variable {M ι : Type*} [Qd M]
  {e : ι → Qb M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
theorem Step.abpg
    {s t : Stage e S f r C} (step : Step s t) {R wS : Set M}
    {base : wS} {aEH : Subgroup (Qi wS base)}
    (new : aSq t R wS base aEH) :
    ∃ (L : SimplicialComplex ℝ (V2 × V2)) (G : SimplicialComplex ℝ V2)
      (first : L.space ≃ₜ G.space) (ae4 : G.space ≃ₜ G.space),
      L.faces.Finite ∧ G.faces.Finite ∧
      L.space = {z | z.1 ∈ D ∧ z.2 ∈ D ∧
        step.projection (step.inclusion (new.map z.1)) =
          step.projection (step.inclusion (new.map z.2)) ∧ z.1 ≠ z.2} ∧
      G.space = {x | x ∈ D ∧ ∃ y ∈ D, x ≠ y ∧
        step.projection (step.inclusion (new.map x)) =
          step.projection (step.inclusion (new.map y))} ∧
      first.f8 ∧ first.symm.f8 ∧
      (∀ z : L.space, (first z : V2) = z.val.1) ∧
      ae4.f8 ∧ ae4.symm.f8 ∧
      (∀ x : G.space, (ae4 x : V2) = (first.symm x).val.2) ∧
      Function.Involutive ae4 ∧ (∀ x : G.space, ae4 x ≠ x) ∧
      (∀ x : G.space,
        step.projection (step.inclusion (new.map x)) =
          step.projection (step.inclusion (new.map (ae4 x)))) ∧
      (∀ (x : G.space) (y : V2), y ∈ D → (x : V2) ≠ y →
        step.projection (step.inclusion (new.map x)) =
          step.projection (step.inclusion (new.map y)) → y = (ae4 x : V2)) ∧
      ∀ x : G.space, (ae4 x : V2) ∈ Rim ↔ (x : V2) ∈ Rim := by
  classical
  obtain ⟨K, hK, hKs⟩ := SimplicialComplex.eBB
    (0 : V2) (r := 1) zero_le_one
  have hj : e5 t.charts new.map K.space := by
    simpa only [hKs] using new.afd
  have hji : IsEmbedding (fun x : K.space => new.map x) :=
    new.embedding.comp (Homeomorph.setCongr hKs).isEmbedding
  obtain ⟨L, G, first, hL, hG, hLs, hGs, fO, eCN, dt2⟩ :=
    step.kkZ K hK hj hji
  simp only [hKs] at hLs hGs
  have hswap (z : L.space) : z.val.swap ∈ L.space := by
    have hz := hLs.subset z.property
    exact hLs.symm.subset ⟨hz.2.1, hz.1, hz.2.2.1.symm, Ne.symm hz.2.2.2⟩
  let swap : L.space ≃ₜ L.space := {
    toFun := fun z => ⟨z.val.swap, hswap z⟩
    invFun := fun z => ⟨z.val.swap, hswap z⟩
    left_inv := fun z => Subtype.ext (Prod.swap_swap z.val)
    right_inv := fun z => Subtype.ext (Prod.swap_swap z.val)
    continuous_toFun :=
      (continuous_subtype_val.snd.prodMk continuous_subtype_val.fst).subtype_mk _
    continuous_invFun :=
      (continuous_subtype_val.snd.prodMk continuous_subtype_val.fst).subtype_mk _ }
  have mVo : swap.f8 := by
    let A := (ContinuousLinearEquiv.prodComm ℝ V2 V2).toContinuousLinearMap.toContinuousAffineMap
    exact ⟨Prod.swap, ⟨L, hL, rfl, L.wY A⟩, fun _ => rfl⟩
  let ae4 := first.symm.trans (swap.trans first)
  have rb7 : ae4.f8 := eCN.trans (mVo.trans fO)
  have rb8 (x : G.space) : (first.symm x).val.1 = (x : V2) := by
    rw [← dt2, first.apply_symm_apply]
  have klx (x : G.space) :
      (ae4 x : V2) = (first.symm x).val.2 := by
    exact dt2 (swap (first.symm x))
  have gzr : Function.Involutive ae4 := by
    intro x
    apply first.symm.injective
    change first.symm (first (swap (first.symm (first (swap (first.symm x)))))) =
      first.symm x
    simp only [first.symm_apply_apply]
    exact Subtype.ext (Prod.swap_swap (first.symm x).val)
  have mZm (x : G.space) : ae4 x ≠ x := by
    intro heq
    have hz := hLs.subset (first.symm x).property
    apply hz.2.2.2
    exact (rb8 x).trans ((congrArg Subtype.val heq).symm.trans (klx x))
  have hvalue (x : G.space) :
      step.projection (step.inclusion (new.map x)) =
        step.projection (step.inclusion (new.map (ae4 x))) := by
    have hz := (hLs.subset (first.symm x).property).2.2.1
    rwa [rb8, ← klx] at hz
  refine ⟨L, G, first, ae4, hL, hG, hLs, hGs, fO, eCN,
    dt2, rb7, rb7.symm, klx, gzr, mZm,
    hvalue, ?_, ?_⟩
  · intro x y hy hne heq
    let z : L.space := ⟨((x : V2), y),
      hLs.symm.subset ⟨(hGs.subset x.property).1, hy, heq, hne⟩⟩
    have hz : first z = x := Subtype.ext (dt2 z)
    have hinv : first.symm x = z := by rw [← hz, first.symm_apply_apply]
    rw [klx, hinv]
  · intro x
    have hxD := (hGs.subset x.property).1
    have hyD := (hGs.subset (ae4 x).property).1
    rw [← new.bYU ⟨ae4 x, hyD⟩,
      ← new.bYU ⟨x, hxD⟩, step.frontier_preimage R]
    change step.projection (step.inclusion (new.map (ae4 x))) ∈
        frontier (s.projection ⁻¹' R) ↔
      step.projection (step.inclusion (new.map x)) ∈ frontier (s.projection ⁻¹' R)
    rw [← hvalue x]
open Classical in
theorem Step.abnT
    {s t : Stage e S f r C} (step : Step s t) {R wS : Set M}
    {base : wS} {aEH : Subgroup (Qi wS base)}
    (new : aSq t R wS base aEH)
    (hD2 : ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
      step.projection (step.inclusion (new.map x)) =
        step.projection (step.inclusion (new.map y)) →
      ∃ (w : a3z (step.projection ∘ step.inclusion))
        (T : Qb s.Carrier V3),
        ((new.map x ∈ w.left.source ∧ new.map y ∈ w.right.source) ∨
          (new.map x ∈ w.right.source ∧ new.map y ∈ w.left.source)) ∧
        step.projection (step.inclusion (new.map x)) ∈ T.source ∧
        T.source ⊆ w.target ∧
        (∀ k, (s.charts k).symm.trans T ∈ jz V3) ∧
        (∀ z ∈ T.source,
          z ∈ (step.projection ∘ step.inclusion) '' (new.map '' D ∩ w.left.source) ↔
            T z 0 = 0 ∧ z ∈ s.projection ⁻¹' R) ∧
        (∀ z ∈ T.source,
          z ∈ (step.projection ∘ step.inclusion) '' (new.map '' D ∩ w.right.source) ↔
            T z 1 = 0 ∧ z ∈ s.projection ⁻¹' R) ∧
        (T.source ⊆ interior (s.projection ⁻¹' R) ∨
          ((∀ z ∈ T.source, z ∈ s.projection ⁻¹' R ↔ 0 ≤ T z 2) ∧
            ∀ z ∈ T.source, z ∈ frontier (s.projection ⁻¹' R) ↔ T z 2 = 0))) :
    ∃ (G : SimplicialComplex ℝ V2) (ae4 : G.space ≃ₜ G.space),
      G.faces.Finite ∧
      G.space = {x | x ∈ D ∧ ∃ y ∈ D, x ≠ y ∧
        step.projection (step.inclusion (new.map x)) =
          step.projection (step.inclusion (new.map y))} ∧
      ae4.f8 ∧ ae4.symm.f8 ∧
      Function.Involutive ae4 ∧ (∀ x : G.space, ae4 x ≠ x) ∧
      (∀ x : G.space,
        step.projection (step.inclusion (new.map x)) =
          step.projection (step.inclusion (new.map (ae4 x)))) ∧
      (∀ (x : G.space) (y : V2), y ∈ D → (x : V2) ≠ y →
        step.projection (step.inclusion (new.map x)) =
          step.projection (step.inclusion (new.map y)) → y = (ae4 x : V2)) ∧
      (∀ x : G.space, (ae4 x : V2) ∈ Rim ↔ (x : V2) ∈ Rim) ∧
      (∀ x ∈ G.space, ∃ u v : V2, u ≠ x ∧ v ≠ x ∧
        (x ∈ Rim → u = v) ∧
        (x ∉ Rim → segment ℝ x u ∩ segment ℝ x v ⊆ {x}) ∧
        ∀ᶠ z in 𝓝 x, z ∈ G.space ↔ z ∈ segment ℝ x u ∪ segment ℝ x v) ∧
      (∀ a ∈ G.faces, a.card ≤ 2) ∧
      (∀ v : G.vertices, (G.lJ.pZ.neighborSet v).ncard =
        if (v : V2) ∈ Rim then 1 else 2) ∧
      G.space ∩ Rim = (Subtype.val : G.vertices → V2) ''
        {v | (G.lJ.pZ.neighborSet v).ncard = 1} := by
  classical
  obtain ⟨_L, G, _first, ae4, _hL, hG, _hLs, hGs, _hfirst, _hfirstinv,
    _hfirstval, bYS, abph, _hpartnerval, gzr, mZm,
    hvalue, hunique, lW⟩ := step.abpg new
  suffices btA : ∀ x ∈ G.space, ∃ u v : V2, u ≠ x ∧ v ≠ x ∧
      (x ∈ Rim → u = v) ∧
      (x ∉ Rim → segment ℝ x u ∩ segment ℝ x v ⊆ {x}) ∧
      ∀ᶠ z in 𝓝 x, z ∈ G.space ↔ z ∈ segment ℝ x u ∪ segment ℝ x v by
    have hlocal (x : G.space) : ∃ U : Set V2, IsOpen U ∧ (x : V2) ∈ U ∧
        ∃ F : Finset (AffineSubspace ℝ V2),
          (∀ A ∈ F, Module.finrank ℝ A.direction ≤ 1) ∧
          ∀ z ∈ G.space ∩ U, ∃ A ∈ F, z ∈ A := by
      obtain ⟨u, v, _hu, _hv, _hboundary, _hinter, iJ⟩ := btA x x.property
      obtain ⟨U, hUsub, hU, hxU⟩ := _root_.mem_nhds_iff.mp iJ
      refine ⟨U, hU, hxU, {affineSpan ℝ ({(x : V2), u} : Set V2),
        affineSpan ℝ ({(x : V2), v} : Set V2)}, ?_, ?_⟩
      · intro A hA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl <;> rw [direction_affineSpan]
        · exact (collinear_pair ℝ (x : V2) u).finrank_le_one
        · exact (collinear_pair ℝ (x : V2) v).finrank_le_one
      · intro z hz
        rcases (hUsub hz.2).mp hz.1 with hzu | hzv
        · exact ⟨_, Finset.mem_insert_self _ _,
            convexHull_subset_affineSpan _ (by simpa only [convexHull_pair] using hzu)⟩
        · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            convexHull_subset_affineSpan _ (by simpa only [convexHull_pair] using hzv)⟩
    choose U hU hxU F iTx c14 using hlocal
    obtain ⟨I, hI⟩ := (G.adC hG).elim_finite_subcover U hU
      (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
    let cover := I.biUnion F
    have hdim : ∀ A ∈ cover, Module.finrank ℝ A.direction ≤ 1 := by
      intro A hA
      obtain ⟨x, _hx, hAF⟩ := Finset.mem_biUnion.mp hA
      exact iTx x A hAF
    have hcover : ∀ x ∈ G.space, ∃ A ∈ cover, x ∈ A := by
      intro x hx
      obtain ⟨z, hzI, hxU⟩ := mem_iUnion₂.mp (hI hx)
      obtain ⟨A, hA, hxA⟩ := c14 z x ⟨hx, hxU⟩
      exact ⟨A, Finset.mem_biUnion.mpr ⟨z, hzI, hA⟩, hxA⟩
    have hcard : ∀ a ∈ G.faces, a.card ≤ 2 :=
      fun _ ha => G.cLB cover hdim hcover ha
    have f75 (v : G.vertices) : (G.link (v : V2)).space =
        (G.aaQ {(v : V2)}).vertices := by
      rw [← G.aYo]
      apply subset_antisymm
      · intro z hz
        obtain ⟨a, ha, hza⟩ := SimplicialComplex.mem_space_iff.mp hz
        have hbound := G.gU0 hcard {(v : V2)} ha
        have hpos := Finset.card_pos.mpr ((G.aaQ {(v : V2)}).nonempty_of_mem_faces ha)
        simp only [Finset.card_singleton] at hbound
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (show a.card = 1 by omega)
        have hza' : z = a := by
          simpa only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] using hza
        exact hza'.symm ▸ ha
      · exact (G.aaQ {(v : V2)}).vertices_subset_space
    have hdegree (v : G.vertices) :
        (G.lJ.pZ.neighborSet v).ncard =
          if (v : V2) ∈ Rim then 1 else 2 := by
      obtain ⟨u, w, hu, hw, fq, hinter, iJ⟩ :=
        btA v (G.vertices_subset_space v.property)
      let e : V2 ≃ᴬ[ℝ] V2 := ContinuousAffineEquiv.constVAdd ℝ V2 (-(v : V2))
      have he0 : e v = 0 := by change -(v : V2) + v = 0; exact neg_add_cancel _
      have dAo : e.symm 0 = (v : V2) := e.injective (by rw [e.apply_symm_apply, he0])
      let hf := G.wY e.toContinuousAffineMap
      let J := hf.afc e.injective.injOn
      have hJ := hf.apx e.injective.injOn hG
      have hJs : J.space = e '' G.space := hf.akX e.injective.injOn
      have hJv : (0 : V2) ∈ J.vertices := by
        rw [hf.aTS e.injective.injOn]
        exact ⟨v, v.property, he0⟩
      have hJl : (J.link 0).space = e '' (G.link (v : V2)).space := by
        have h := hf.blI e.injective.injOn v.property
        change (J.link (e v)).space = e '' (G.link (v : V2)).space at h
        simpa only [he0] using h
      have hcount : (J.link 0).space.ncard =
          (G.lJ.pZ.neighborSet v).ncard := by
        rw [hJl, ncard_image_of_injective _ e.injective, f75,
          G.cpl]
      have acW (a : V2) : e '' segment ℝ (v : V2) a = segment ℝ 0 (e a) := by
        have h := image_segment ℝ e.toAffineEquiv.toAffineMap (v : V2) a
        change e '' segment ℝ (v : V2) a = segment ℝ (e v) (e a) at h
        simpa only [he0] using h
      have hpre (S : Set V2) (z : V2) : e.symm z ∈ S ↔ z ∈ e '' S := by
        constructor
        · intro hz
          exact ⟨e.symm z, hz, e.apply_symm_apply z⟩
        · rintro ⟨a, ha, rfl⟩
          simpa only [e.symm_apply_apply] using ha
      have d6o : ∀ᶠ z in 𝓝 (0 : V2),
          z ∈ J.space ∩ {a | (0 : V2 →ₗ[ℝ] ℝ) a = 0} ↔
            z ∈ segment ℝ 0 (e u) ∪ segment ℝ 0 (e w) := by
        have htend : Tendsto e.symm (𝓝 (0 : V2)) (𝓝 (v : V2)) := by
          simpa only [dAo] using e.symm.continuous.tendsto 0
        have h := htend.eventually iJ
        filter_upwards [h] with z hz
        simp only [LinearMap.zero_apply, Set.ofPred_true, inter_univ]
        rw [hJs, ← acW u, ← acW w, ← image_union, ← hpre, ← hpre]
        exact hz
      have heu : e u ≠ 0 := fun h => hu (e.injective (h.trans he0.symm))
      have hew : e w ≠ 0 := fun h => hw (e.injective (h.trans he0.symm))
      by_cases hvR : (v : V2) ∈ Rim
      · rw [if_pos hvR, ← hcount]
        have hn := J.iPp hJ hJv
          (0 : V2 →ₗ[ℝ] ℝ) heu hew d6o
        simp only [LinearMap.zero_apply, Set.ofPred_true, inter_univ, fq hvR,
          Set.pair_eq_singleton] at hn
        rw [← J.ciF.ncard_image, hn, ncard_singleton]
      · rw [if_neg hvR, ← hcount]
        have iTy : segment ℝ 0 (e u) ∩ segment ℝ 0 (e w) ⊆ {0} := by
          rw [← acW u, ← acW w, ← image_inter e.injective]
          rintro z ⟨a, ha, rfl⟩
          exact (congrArg e (hinter hvR ha)).trans he0
        simpa only [LinearMap.zero_apply, Set.ofPred_true, inter_univ] using
          J.ftd hJ hJv (0 : V2 →ₗ[ℝ] ℝ)
            heu hew iTy d6o
    have mZn : G.space ∩ Rim ⊆ G.vertices := by
      intro x hx
      by_contra hxv
      obtain ⟨a, ha, hxa⟩ := G.aYl hG hx.1
      have ha2 : a.card = 2 := by
        have hpos := Finset.card_pos.mpr (G.nonempty_of_mem_faces ha)
        have hbound := hcard a ha
        by_contra hn
        have hone : a.card = 1 := by omega
        obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hone
        have hxq : x = q := by
          simpa only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff]
            using intrinsicInterior_subset hxa
        exact hxv (hxq.symm ▸ ha)
      have hmax : ∀ b ∈ G.faces, a ⊆ b → b = a := by
        intro b hb hab
        exact (Finset.eq_of_subset_of_card_le hab (by rw [ha2]; exact hcard b hb)).symm
      obtain ⟨U, hU, hxU, hUg⟩ := G.eZ0 hG ha hmax hxa
      obtain ⟨u, v, hu, _hv, fq, _hinter, iJ⟩ := btA x hx.1
      rw [← fq hx.2, union_self] at iJ
      obtain ⟨q, hqa⟩ := G.nonempty_of_mem_faces ha
      have hqx : q ≠ x := fun h => hxv (h ▸ G.ala ha hqa)
      have cEa : x ∈ affineSpan ℝ (a : Set V2) :=
        convexHull_subset_affineSpan _ (intrinsicInterior_subset hxa)
      have iVF : q ∈ affineSpan ℝ (a : Set V2) := subset_affineSpan ℝ _ hqa
      let A : ℝ →ᴬ[ℝ] V2 := ContinuousAffineMap.lineMap x q
      have hA0 : A 0 = x := AffineMap.lineMap_apply_zero _ _
      have hn : {r : ℝ | A r ∈ U ∧ (A r ∈ G.space ↔ A r ∈ segment ℝ x u) ∧
          A (-r) ∈ U ∧ (A (-r) ∈ G.space ↔ A (-r) ∈ segment ℝ x u)} ∈ 𝓝 0 := by
        have b0m : ∀ᶠ z in 𝓝 x, z ∈ U ∧
            (z ∈ G.space ↔ z ∈ segment ℝ x u) := by
          filter_upwards [hU.mem_nhds hxU, iJ] with z hzU hz
          exact ⟨hzU, hz⟩
        have hp : Tendsto A (𝓝 (0 : ℝ)) (𝓝 x) := by
          simpa only [hA0] using A.continuous.tendsto 0
        have hm : Tendsto (fun r : ℝ => A (-r)) (𝓝 0) (𝓝 x) := by
          change Tendsto (A ∘ fun r : ℝ => -r) (𝓝 0) (𝓝 x)
          exact hp.comp (by simpa only [neg_zero] using
            (continuous_neg  : Qf (fun r : ℝ => -r)).tendsto 0)
        filter_upwards [hp.eventually b0m, hm.eventually b0m] with r hr hr'
        exact ⟨hr.1, hr.2, hr'.1, hr'.2⟩
      obtain ⟨r, hr, hn⟩ := Set.eBU hn (1 : ℝ)
      simp only [smul_eq_mul, mul_one] at hn
      have b7h := hn.2.1.mp ((hUg _ hn.1).mpr (AffineMap.lineMap_mem r cEa iVF))
      have gV3 := hn.2.2.2.mp ((hUg _ hn.2.2.1).mpr
        (AffineMap.lineMap_mem (-r) cEa iVF))
      obtain ⟨α, β, _hα, hβ, hab, heq⟩ := b7h
      obtain ⟨γ, δ, _hγ, hδ, hgd, heq'⟩ := gV3
      have hp : β • (u - x) = r • (q - x) := by
        change α • x + β • u = AffineMap.lineMap x q r at heq
        rw [AffineMap.lineMap_apply_module'] at heq
        ext i
        have hi := congrFun heq i
        have hsum := congrArg (fun t : ℝ => t * x i) hab
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi ⊢
        nlinarith
      have hm : δ • (u - x) = (-r) • (q - x) := by
        change γ • x + δ • u = AffineMap.lineMap x q (-r) at heq'
        rw [AffineMap.lineMap_apply_module'] at heq'
        ext i
        have hi := congrFun heq' i
        have hsum := congrArg (fun t : ℝ => t * x i) hgd
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi ⊢
        nlinarith
      have hsum : (β + δ) • (u - x) = 0 := by rw [add_smul, hp, hm]; module
      have hcoef := (smul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr hu)
      have hβ0 : β = 0 := by linarith
      exact (smul_ne_zero hr.1.ne' (sub_ne_zero.mpr hqx))
        (by simpa only [hβ0, zero_smul] using hp.symm)
    refine ⟨G, ae4, hG, hGs, bYS, abph, gzr, mZm,
      hvalue, hunique, lW, btA, hcard, hdegree, ?_⟩
    ext x
    constructor
    · intro hx
      let v : G.vertices := ⟨x, mZn hx⟩
      refine ⟨v, ?_, rfl⟩
      change (G.lJ.pZ.neighborSet v).ncard = 1
      rw [hdegree, if_pos hx.2]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨G.vertices_subset_space v.property, ?_⟩
      by_contra hn
      change (G.lJ.pZ.neighborSet v).ncard = 1 at hv
      rw [hdegree, if_neg hn] at hv
      omega
  intro x hxG
  obtain ⟨hxD, y, hyD, hxy, abpi⟩ := hGs.subset hxG
  obtain ⟨w, T, _hlabels, hxT, hTw, aw1, hleft, hright, wD⟩ :=
    hD2 x hxD y hyD hxy abpi
  let p := step.projection ∘ step.inclusion
  let lower := p ∘ new.map
  have lU {z : V2} (hz : z ∈ D) : lower z ∈ s.projection ⁻¹' R :=
    (step.c5z R).subset (new.inside hz)
  have kZ {z : V2} (hz : z ∈ D) :
      lower z ∈ frontier (s.projection ⁻¹' R) ↔ z ∈ Rim := by
    have h := new.bYU ⟨z, hz⟩
    rw [step.frontier_preimage R] at h
    exact h
  have hinj : InjOn new.map D := by
    intro a ha b hb hab
    have h : (⟨a, ha⟩ : D) = ⟨b, hb⟩ := new.embedding.injective hab
    exact congrArg Subtype.val h
  have mD {a b : V2} (ha : a ∈ D) (hb : b ∈ D) (hne : a ≠ b)
      (heq : lower a = lower b) (haT : lower a ∈ T.source) :
      lower a ∈ p '' (new.map '' D ∩ w.left.source) ∧
        lower a ∈ p '' (new.map '' D ∩ w.right.source) := by
    have haW := w.aS1.subset (hTw haT)
    have hbW := w.aS1.subset (heq ▸ hTw haT)
    rcases haW with haL | haR <;> rcases hbW with hbL | hbR
    · exact (hne (hinj ha hb (w.left.injOn haL hbL (by
        simpa only [w.aU2, lower, p, Function.comp_apply] using heq)))).elim
    · exact ⟨⟨new.map a, ⟨mem_image_of_mem _ ha, haL⟩, rfl⟩,
        ⟨new.map b, ⟨mem_image_of_mem _ hb, hbR⟩, heq.symm⟩⟩
    · exact ⟨⟨new.map b, ⟨mem_image_of_mem _ hb, hbL⟩, heq.symm⟩,
        ⟨new.map a, ⟨mem_image_of_mem _ ha, haR⟩, rfl⟩⟩
    · exact (hne (hinj ha hb (w.right.injOn haR hbR (by
        simpa only [w.arF, lower, p, Function.comp_apply] using heq)))).elim
  have kL {z : V2} (hzD : z ∈ D) (hzT : lower z ∈ T.source) :
      z ∈ G.space ↔ T (lower z) 0 = 0 ∧ T (lower z) 1 = 0 := by
    constructor
    · intro hzG
      obtain ⟨_, v, hvD, hzv, aap⟩ := hGs.subset hzG
      have hboth := mD hzD hvD hzv aap hzT
      exact ⟨((hleft _ hzT).mp hboth.1).1, ((hright _ hzT).mp hboth.2).1⟩
    · rintro ⟨hz0, hz1⟩
      obtain ⟨a, ⟨⟨u, hu, rfl⟩, huL⟩, aw6⟩ :=
        (hleft _ hzT).mpr ⟨hz0, lU hzD⟩
      obtain ⟨b, ⟨⟨v, hv, rfl⟩, hvR⟩, atL⟩ :=
        (hright _ hzT).mpr ⟨hz1, lU hzD⟩
      by_cases hzu : z = u
      · apply hGs.symm.subset
        refine ⟨hzD, v, hv, ?_, atL.symm⟩
        intro hzv
        exact w.disjoint.ne_of_mem huL hvR (congrArg new.map (hzu.symm.trans hzv))
      · exact hGs.symm.subset ⟨hzD, u, hu, hzu, aw6.symm⟩
  have bSi := (kL hxD hxT).mp hxG
  obtain ⟨B, hBx, hBp, hBt, cpN⟩ :
      ∃ B : Qb t.Carrier s.Carrier,
        new.map x ∈ B.source ∧ (B : t.Carrier → s.Carrier) = p ∧ B.target = w.target ∧
        ∀ z ∈ T.source, T z 0 = 0 → T z 1 = 0 → z ∈ s.projection ⁻¹' R →
          z ∈ p '' (new.map '' D ∩ B.source) := by
    rcases w.aS1.subset (hTw hxT) with hxL | hxR
    · exact ⟨w.left, hxL, w.aU2, w.dIL,
        fun z hz h0 _ hR => (hleft z hz).mpr ⟨h0, hR⟩⟩
    · exact ⟨w.right, hxR, w.arF, w.bG6,
        fun z hz _ h1 hR => (hright z hz).mpr ⟨h1, hR⟩⟩
  let Q := B.trans T
  have bwP (z : t.Carrier) : Q z = T (p z) := congrArg T (congrFun hBp z)
  have b1h (z : t.Carrier) :
      z ∈ Q.source ↔ z ∈ B.source ∧ p z ∈ T.source := by
    change (z ∈ B.source ∧ B z ∈ T.source) ↔ _
    rw [congrFun hBp z]
  have hxQ : new.map x ∈ Q.source := (b1h _).mpr ⟨hBx, hxT⟩
  have hQt : Q.target = T.target := by
    apply subset_antisymm inter_subset_left
    intro z hz
    exact ⟨hz, hBt.symm.subset (hTw (T.map_target hz))⟩
  have akn (k : t.Index) : (t.charts k).symm.trans Q ∈ jz V3 := by
    apply (amL _).mpr
    intro z hz
    obtain ⟨l, hl⟩ := s.cover (B ((t.charts k).symm z))
    let F := (t.charts k).symm.trans (B.trans (s.charts l))
    let H := (s.charts l).symm.trans T
    have hF : F ∈ jz V3 := step.e2l B
      (fun a _ => congrFun hBp a) k l
    have hzF : z ∈ F.source := ⟨hz.1, hz.2.1, hl⟩
    have hzH : F z ∈ H.source := by
      refine ⟨(s.charts l).map_source hl, ?_⟩
      change (s.charts l).symm ((s.charts l) (B ((t.charts k).symm z))) ∈ T.source
      rw [(s.charts l).left_inv hl]
      exact hz.2.2
    obtain ⟨U, hU, hzU, hUF, hUH⟩ := (aw1 l).1.comp hF.1 z ⟨hzF, hzH⟩
    refine ⟨U, hU, hzU, ?_, ?_⟩
    · intro a ha
      have hf := (hUF ha).1
      exact ⟨hf.1, hf.2.1,
        (congrArg (fun b => b ∈ T.source) ((s.charts l).left_inv hf.2.2)).mp (hUF ha).2.2⟩
    · apply hUH.congr
      intro a ha
      exact congrArg T ((s.charts l).left_inv (hUF ha).1.2.2)
  obtain ⟨K, hK, hKs⟩ := SimplicialComplex.eBB
    (0 : V2) (r := 1) zero_le_one
  obtain ⟨r₀, J, hr₀, hJ, hJs, hJQ, _hsmall, _hmargin⟩ :=
    SimplicialComplex.ef5 Q.open_target (Q.map_source hxQ)
  have hxJ : Q (new.map x) ∈ interior J.space := by
    rw [hJs]
    exact ball_subset_interior_closedBall (mem_ball_self (by positivity))
  have hj : e5 t.charts new.map K.space := by
    simpa only [hKs] using new.afd
  obtain ⟨N, q, _hN, hNs, hq, hqD, dhv, cph⟩ :=
    hj.egd K hK (by simpa only [hKs] using hinj)
      Q akn J hJ hJQ
  let axis : ℝ →ᴬ[ℝ] V3 := (ContinuousLinearMap.pi fun i : Fin 3 =>
    if i = 2 then ContinuousLinearMap.id ℝ ℝ else 0).toContinuousAffineMap
  have mJ (u : ℝ) (i : Fin 3) : axis u i = if i = 2 then u else 0 := by
    by_cases hi : i = 2 <;> simp [axis, hi]
  have dZb {z : V3} (hz0 : z 0 = 0) (hz1 : z 1 = 0) : axis (z 2) = z := by
    ext i
    fin_cases i <;> simp [mJ, hz0, hz1]
  let t₀ := T (lower x) 2
  have hat : axis t₀ = Q (new.map x) := by rw [bwP]; exact dZb bSi.1 bSi.2
  have jyv : x ∉ Rim → lower x ∈ interior (s.projection ⁻¹' R) := by
    intro aLw
    by_contra hout
    exact aLw ((kZ hxD).mp ⟨subset_closure (lU hxD), hout⟩)
  have fq : x ∈ Rim → t₀ = 0 ∧
      ∀ z ∈ T.source, z ∈ s.projection ⁻¹' R ↔ 0 ≤ T z 2 := by
    intro aLw
    rcases wD with hI | ⟨hR, hF⟩
    · exact False.elim (((kZ hxD).mpr aLw).2 (hI hxT))
    · exact ⟨(hF _ hxT).mp ((kZ hxD).mpr aLw), hR⟩
  let O : Set V3 := interior J.space ∩
    (if x ∈ Rim then univ else T.target ∩ T.symm ⁻¹' interior (s.projection ⁻¹' R))
  have hO : IsOpen O := isOpen_interior.inter (by
    split_ifs
    · exact isOpen_univ
    · exact T.isOpen_inter_preimage_symm isOpen_interior)
  have hatO : axis t₀ ∈ O := by
    refine ⟨hat.symm ▸ hxJ, ?_⟩
    by_cases aLw : x ∈ Rim
    · simp only [aLw, if_pos, mem_univ]
    · simp only [if_neg aLw]
      rw [hat, bwP]
      refine ⟨T.map_source hxT, ?_⟩
      change T.symm (T (lower x)) ∈ interior (s.projection ⁻¹' R)
      have hinv : T.symm (T (lower x)) = lower x :=
        T.left_inv (show lower x ∈ T.source from hxT)
      rw [hinv]
      exact jyv aLw
  obtain ⟨ε₀, hε₀, hεO⟩ := Metric.isOpen_iff.mp (hO.preimage axis.continuous) t₀ hatO
  let ε := ε₀ / 2
  have hε : 0 < ε := half_pos hε₀
  let dir : Bool → ℝ := fun b => if b = true ∧ x ∉ Rim then -1 else 1
  have hdir (b : Bool) : |dir b| = 1 := by
    dsimp only [dir]
    split_ifs <;> norm_num
  have rb9 : dir false = 1 := by
    simp only [dir, Bool.false_eq_true, false_and, if_false]
  let a : Bool → ℝ →ᴬ[ℝ] V3 := fun b => axis.comp
    (ContinuousAffineMap.const ℝ ℝ t₀ + (dir b * ε) • ContinuousAffineMap.id ℝ ℝ)
  have ha (b : Bool) (u : ℝ) : a b u = axis (t₀ + dir b * ε * u) := rfl
  have ha0 (b : Bool) : a b 0 = Q (new.map x) := by rw [ha]; simpa using hat
  have haO (b : Bool) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : a b u ∈ O := by
    apply hεO
    change dist (t₀ + dir b * ε * u) t₀ < ε₀
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_mul, hdir,
      abs_of_pos hε, abs_of_nonneg hu.1, one_mul]
    have : ε * u ≤ ε := by nlinarith [hu.2]
    exact this.trans_lt (by dsimp only [ε]; linarith)
  have haN (b : Bool) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : a b u ∈ N.space := by
    have b0o := interior_subset (haO b hu).1
    have ht : a b u ∈ T.target := hQt.subset (hJQ b0o)
    have hsource := T.map_target ht
    have hR : T.symm (a b u) ∈ s.projection ⁻¹' R := by
      by_cases aLw : x ∈ Rim
      · apply ((fq aLw).2 _ hsource).mpr
        rw [T.right_inv ht, ha, mJ]
        simp only [ite_true, dir, aLw, not_true_eq_false, and_false, if_false,
          (fq aLw).1, zero_add, one_mul]
        exact mul_nonneg hε.le hu.1
      · have hz := (haO b hu).2
        simp only [if_neg aLw] at hz
        exact interior_subset hz.2
    have hz0 : T (T.symm (a b u)) 0 = 0 := by
      rw [T.right_inv ht, ha, mJ, if_neg (by decide : (0 : Fin 3) ≠ 2)]
    have hz1 : T (T.symm (a b u)) 1 = 0 := by
      rw [T.right_inv ht, ha, mJ, if_neg (by decide : (1 : Fin 3) ≠ 2)]
    obtain ⟨v, ⟨⟨z, hzD, rfl⟩, hzB⟩, hval⟩ := cpN _ hsource hz0 hz1 hR
    have hzQ : new.map z ∈ Q.source := (b1h _).mpr
      ⟨hzB, (congrArg (fun v => v ∈ T.source) hval).mpr hsource⟩
    rw [hNs]
    refine ⟨⟨new.map z, ⟨mem_image_of_mem _ (hKs.symm.subset hzD), hzQ⟩, ?_⟩, b0o⟩
    rw [bwP, hval, T.right_inv ht]
  have biv (b : Bool) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
      Q (new.map (q (a b u))) = a b u := (dhv _ (haN b hu)).2
  have hqG (b : Bool) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : q (a b u) ∈ G.space := by
    have hzQ := (dhv _ (haN b hu)).1
    apply (kL (hKs.subset (hqD (haN b hu))) ?_).mpr
    · change T (p (new.map (q (a b u)))) 0 = 0 ∧
        T (p (new.map (q (a b u)))) 1 = 0
      rw [← bwP, biv b hu, ha]
      constructor
      · rw [mJ, if_neg (by decide : (0 : Fin 3) ≠ 2)]
      · rw [mJ, if_neg (by decide : (1 : Fin 3) ≠ 2)]
    · exact ((b1h _).mp hzQ).2
  have hq0 (b : Bool) : q (a b 0) = x := by
    rw [ha0]
    exact cph x (hKs.symm.subset hxD) hxQ (interior_subset hxJ)
  choose ρ hρ A hA₀ using fun b : Bool =>
    hq.khH (a b) (fun _ hu => haN b hu)
  let δ : Bool → ℝ := fun _ => min (ρ false) (ρ true)
  have hδρ (b : Bool) : δ b ≤ ρ b := by
    cases b
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hδ (b : Bool) : δ b ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_min (hρ false).1 (hρ true).1, (hδρ b).trans (hρ b).2⟩
  have hA (b : Bool) : EqOn (q ∘ a b) (A b) (Icc 0 (δ b)) := by
    intro u hu
    exact hA₀ b (show u ∈ Icc 0 (ρ b) from ⟨hu.1, hu.2.trans (hδρ b)⟩)
  let endpoint (b : Bool) := q (a b (δ b))
  have acW (b : Bool) : (q ∘ a b) '' Icc 0 (δ b) = segment ℝ x (endpoint b) := by
    calc
      (q ∘ a b) '' Icc 0 (δ b) = A b '' Icc 0 (δ b) := image_congr (hA b)
      _ = segment ℝ (A b 0) (A b (δ b)) := by
        rw [← segment_eq_Icc (hδ b).1.le]
        exact image_segment ℝ (A b).toAffineMap 0 (δ b)
      _ = segment ℝ x (endpoint b) := by
        rw [← hA b ⟨le_rfl, (hδ b).1.le⟩, ← hA b ⟨(hδ b).1.le, le_rfl⟩]
        change segment ℝ (q (a b 0)) (endpoint b) = segment ℝ x (endpoint b)
        rw [hq0]
  have hnonzero (b : Bool) : endpoint b ≠ x := by
    intro heq
    have jU := biv b ⟨(hδ b).1.le, (hδ b).2⟩
    change Q (new.map (endpoint b)) = a b (δ b) at jU
    rw [heq, ← ha0 b] at jU
    have hscalar := congrArg (fun z : V3 => z 2) jU
    simp only [ha, mJ, ite_true, mul_zero, add_zero] at hscalar
    have hd : dir b ≠ 0 := by
      intro hd
      have abpk : (0 : ℝ) = 1 := by simpa only [hd, abs_zero] using hdir b
      exact zero_ne_one abpk
    exact (mul_ne_zero (mul_ne_zero hd hε.ne') (hδ b).1.ne') (by linarith)
  have aDQ (b : Bool) : segment ℝ x (endpoint b) ⊆ G.space := by
    rw [← acW]
    rintro z ⟨u, hu, rfl⟩
    exact hqG b ⟨hu.1, hu.2.trans (hδ b).2⟩
  refine ⟨endpoint false, endpoint true, hnonzero false, hnonzero true, ?_, ?_, ?_⟩
  · intro aLw
    have bgS : a true = a false := by
      ext u i
      simp only [ha, dir, aLw, not_true_eq_false, and_false, if_false]
    change q (a false (δ false)) = q (a true (δ true))
    rw [bgS]
  · intro aLw z hz
    obtain ⟨u, hu, hzu⟩ := (acW false).symm.subset hz.1
    obtain ⟨v, hv, hzv⟩ := (acW true).symm.subset hz.2
    dsimp only [Function.comp_apply] at hzu hzv
    have aae := congrArg (fun z => Q (new.map z)) (hzu.trans hzv.symm)
    rw [biv false ⟨hu.1, hu.2.trans (hδ false).2⟩,
      biv true ⟨hv.1, hv.2.trans (hδ true).2⟩] at aae
    have hscalar := congrArg (fun z : V3 => z 2) aae
    have abpl : dir true = -1 := if_pos ⟨rfl, aLw⟩
    simp only [ha, mJ, ite_true, rb9, abpl, one_mul, neg_one_mul] at hscalar
    have hu0 : u = 0 := by nlinarith [hε, hu.1, hv.1]
    exact (hzu.symm.trans (hu0 ▸ hq0 false) : z = x)
  · let η := ε * min (δ false) (δ true)
    have hη : 0 < η := mul_pos hε (lt_min (hδ false).1 (hδ true).1)
    let V := Q.source ∩ Q ⁻¹' (interior J.space ∩
      {z : V3 | |z 2 - t₀| < η})
    have hV : IsOpen V := Q.isOpen_inter_preimage (isOpen_interior.inter
      (isOpen_lt (by fun_prop) continuous_const))
    have hxV : new.map x ∈ V := by
      refine ⟨hxQ, hxJ, ?_⟩
      change |Q (new.map x) 2 - t₀| < η
      rw [bwP]
      change |t₀ - t₀| < η
      simpa only [sub_self, abs_zero] using hη
    have hDV : IsOpen ((fun z : D => new.map z) ⁻¹' V) := hV.preimage new.embedding.continuous
    obtain ⟨U, hU, hUD⟩ := isOpen_induced_iff.mp hDV
    have hxU : x ∈ U := by
      have : (⟨x, hxD⟩ : D) ∈ (Subtype.val : D → V2) ⁻¹' U := hUD.symm.subset hxV
      exact this
    filter_upwards [hU.mem_nhds hxU] with z hzU
    constructor
    · intro hzG
      have hzD := (hGs.subset hzG).1
      have hzV : new.map z ∈ V := hUD.subset (show (⟨z, hzD⟩ : D) ∈
        (Subtype.val : D → V2) ⁻¹' U from hzU)
      have hzT : lower z ∈ T.source := ((b1h _).mp hzV.1).2
      have cmo := (kL hzD hzT).mp hzG
      let u := (Q (new.map z) 2 - t₀) / ε
      have habs : |Q (new.map z) 2 - t₀| < ε * min (δ false) (δ true) := hzV.2.2
      have yQ : q (Q (new.map z)) = z :=
        cph z (hKs.symm.subset hzD) hzV.1 (interior_subset hzV.2.1)
      have rce : axis (Q (new.map z) 2) = Q (new.map z) := by
        rw [bwP]
        exact dZb cmo.1 cmo.2
      by_cases hu : 0 ≤ u
      · apply Or.inl
        rw [← acW false]
        have huδ : u ≤ δ false := by
          dsimp only [u]
          apply (div_le_iff₀ hε).mpr
          have := (le_abs_self (Q (new.map z) 2 - t₀)).trans habs.le
          nlinarith [min_le_left (δ false) (δ true)]
        refine ⟨u, ⟨hu, huδ⟩, ?_⟩
        change q (a false u) = z
        rw [ha]
        have heq : t₀ + dir false * ε * u = Q (new.map z) 2 := by
          rw [rb9, one_mul]
          dsimp only [u]
          field_simp [hε.ne']
          ring
        rw [heq, rce, yQ]
      · have aLw : x ∉ Rim := by
          intro aLw
          have hn := ((fq aLw).2 _ hzT).mp (lU hzD)
          apply hu
          dsimp only [u]
          rw [bwP, (fq aLw).1, sub_zero]
          exact div_nonneg hn hε.le
        apply Or.inr
        rw [← acW true]
        have huδ : -u ≤ δ true := by
          dsimp only [u]
          rw [← neg_div]
          apply (div_le_iff₀ hε).mpr
          have := (neg_le_abs (Q (new.map z) 2 - t₀)).trans habs.le
          nlinarith [min_le_right (δ false) (δ true)]
        refine ⟨-u, ⟨neg_nonneg.mpr (le_of_not_ge hu), huδ⟩, ?_⟩
        change q (a true (-u)) = z
        rw [ha]
        have heq : t₀ + dir true * ε * (-u) = Q (new.map z) 2 := by
          rw [show dir true = -1 from if_pos ⟨rfl, aLw⟩]
          dsimp only [u]
          field_simp [hε.ne']
          ring
        rw [heq, rce, yQ]
    · intro hz
      exact hz.elim (fun h => aDQ false h) (fun h => aDQ true h)
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
structure dYH {X Y ι : Type*} [Qd X] [Qd Y]
    (e : ι → Qb Y V3) (p : X → Y) (d : V2 → X)
    (R : Set Y) (x y : V2) where
  window : a3z p
  chart : Qb Y V3
  labels : (d x ∈ window.left.source ∧ d y ∈ window.right.source) ∨
    (d x ∈ window.right.source ∧ d y ∈ window.left.source)
  point : p (d x) ∈ chart.source
  source : chart.source ⊆ window.target
  compatible : ∀ k, (e k).symm.trans chart ∈ jz V3
  blR : ∀ z ∈ chart.source, z ∈ p '' (d '' D2 ∩ window.left.source) ↔
    chart z 0 = 0 ∧ z ∈ R
  blS : ∀ z ∈ chart.source, z ∈ p '' (d '' D2 ∩ window.right.source) ↔
    chart z 1 = 0 ∧ z ∈ R
  region : chart.source ⊆ interior R ∨
    ((∀ z ∈ chart.source, z ∈ R ↔ 0 ≤ chart z 2) ∧
      ∀ z ∈ chart.source, z ∈ frontier R ↔ chart z 2 = 0)
def dYH.transport
    {X Y ι : Type*} [Qd X] [Qd Y]
    {e : ι → Qb Y V3} {p : X → Y} {d g : V2 → X}
    {R : Set Y} {x y : V2} (B : dYH e p d R x y)
    (hx : g x = d x) (hy : g y = d y)
    (himage : ∀ A : Set X, ∀ z ∈ B.chart.source,
      z ∈ p '' (g '' D2 ∩ A) ↔ z ∈ p '' (d '' D2 ∩ A)) :
    dYH e p g R x y where
  window := B.window
  chart := B.chart
  labels := by simpa only [hx, hy] using B.labels
  point := hx.symm ▸ B.point
  source := B.source
  compatible := B.compatible
  blR := fun z hz ↦ (himage B.window.left.source z hz).trans (B.blR z hz)
  blS := fun z hz ↦ (himage B.window.right.source z hz).trans (B.blS z hz)
  region := B.region
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO.aef
local notation "C3" => ((ℝ × ℝ) × ℝ)
structure fvr {X : Type*} [Qd X]
    {wS : Set X} {τ : C3 → X} {b : ℝ} {t : unitInterval}
    (d : b7V wS τ b t) where
  AR : Path d.a d.r
  CL : Path d.c d.l
  q4k : ∀ s : unitInterval, (AR s : X) =
    τ ((-1 + 2 * (s : ℝ), 1 - 2 * (s : ℝ)), (t : ℝ))
  q4l : ∀ s : unitInterval, (CL s : X) =
    τ ((1 - 2 * (s : ℝ), 1 - 2 * (s : ℝ)), (t : ℝ))
  iSu : AR.Homotopic (d.ra.symm.trans d.rr)
  iSv : CL.Homotopic (d.rc.symm.trans d.rl)
theorem q30
    {X : Type*} [Qd X] {wS : Set X} (τ : C3 → X)
    (hτ : ContinuousOn τ iG)
    (bQ4 : ∀ z ∈ iG, z.2 = 0 ∨ z.2 = 1 → τ z ∈ wS)
    {b : ℝ} (t : unitInterval) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1)
    (d : b7V wS τ b t) :
    Nonempty (fvr d) := by
  have hconv : Convex ℝ (a7l (t : ℝ)) :=
    ((convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).prod
      (convex_singleton (t : ℝ))
  have ajU (x : a7l (t : ℝ)) : (x : C3) ∈ iG := by
    refine ⟨x.property.1, ?_⟩
    have hx : (x : C3).2 = (t : ℝ) := x.property.2
    rw [hx]
    exact t.property
  let f : C(a7l (t : ℝ), wS) :=
    { toFun := fun x ↦ ⟨τ x, bQ4 x (ajU x) (by
        have hx : (x : C3).2 = (t : ℝ) := x.property.2
        rwa [hx])⟩
      continuous_toFun :=
        (hτ.comp_continuous continuous_subtype_val ajU).subtype_mk _ }
  let a : a7l (t : ℝ) := ⟨((-1, 1), (t : ℝ)), by norm_num [a7l]⟩
  let c : a7l (t : ℝ) := ⟨((1, 1), (t : ℝ)), by norm_num [a7l]⟩
  let l : a7l (t : ℝ) := ⟨((-1, -1), (t : ℝ)), by norm_num [a7l]⟩
  let r : a7l (t : ℝ) := ⟨((1, -1), (t : ℝ)), by norm_num [a7l]⟩
  let seg (x y : a7l (t : ℝ)) : Path x y :=
    Path.cU9 (a7l (t : ℝ)) x y
      (hconv.segment_subset x.property y.property)
  have hz : d.z = f (bYY t) := Subtype.ext d.q4m
  have ha : d.a = f a := Subtype.ext d.fvb
  have hc : d.c = f c := Subtype.ext d.fvc
  have hl : d.l = f l := Subtype.ext d.fvd
  have hr : d.r = f r := Subtype.ext d.gUd
  have hdiag (x y : a7l (t : ℝ)) {u v : wS}
      (hu : u = f x) (hv : v = f y)
      (rx : Path d.z u) (ry : Path d.z v)
      (hrx : ∀ s : unitInterval, (rx s : X) =
        τ (AffineMap.lineMap ((0, 0), (t : ℝ)) (x : C3) (s : ℝ)))
      (hry : ∀ s : unitInterval, (ry s : X) =
        τ (AffineMap.lineMap ((0, 0), (t : ℝ)) (y : C3) (s : ℝ))) :
      (((seg x y).map f.continuous).cast hu hv).Homotopic (rx.symm.trans ry) := by
    have h := (Path.e2J hconv Subset.rfl (seg x y)
      ((seg (bYY t) x).symm.trans (seg (bYY t) y))
      (fun s ↦ ((seg x y) s).property)
      (fun s ↦ (((seg (bYY t) x).symm.trans (seg (bYY t) y)) s).property)).map f
    have hx : ((seg (bYY t) x).map f.continuous).cast hz hu = rx := by
      apply Path.ext
      funext s
      exact Subtype.ext (hrx s).symm
    have hy : ((seg (bYY t) y).map f.continuous).cast hz hv = ry := by
      apply Path.ext
      funext s
      exact Subtype.ext (hry s).symm
    have H := h.pathCast hu hv
    simpa only [Path.map_trans, ← Path.map_symm, Path.cast_trans _ _ hu hz hv,
      Path.cast_symm, hx, hy] using H
  let AR := ((seg a r).map f.continuous).cast ha hr
  let CL := ((seg c l).map f.continuous).cast hc hl
  refine ⟨{
    AR := AR
    CL := CL
    q4k := ?_
    q4l := ?_
    iSu := hdiag a r ha hr d.ra d.rr d.q4n d.q4q
    iSv := hdiag c l hc hl d.rc d.rl d.q4o d.q4p }⟩
  · intro s
    change τ (AffineMap.lineMap ((-1, 1), (t : ℝ)) ((1, -1), (t : ℝ)) (s : ℝ)) = _
    congr 1
    ext <;> simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul] <;> ring
  · intro s
    change τ (AffineMap.lineMap ((1, 1), (t : ℝ)) ((-1, -1), (t : ℝ)) (s : ℝ)) = _
    congr 1
    ext <;> simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul] <;> ring
theorem aa85
    {X : Type*} [TopologicalSpace X] {wS : Set X} {τ : C3 → X} {b : ℝ}
    (E0 : b7V wS τ b 0)
    (E1 : b7V wS τ b 1)
    (D0 : fvr E0) (D1 : fvr E1)
    (base : wS) (p : Path base E0.z) (q : Path base E1.z)
    (a : Path E0.a E1.a) (β : Path E1.r E1.l)
    (c : Path E1.c E0.c) (d : Path E0.l E0.r) :
    let A := awt (p.trans E0.ra) (q.trans E1.ra) a
    let B := awt (q.trans E1.rr) (q.trans E1.rl) β
    let C := awt (q.trans E1.rc) (p.trans E0.rc) c
    let D := awt (p.trans E0.rl) (p.trans E0.rr) d
    awt (p.trans E0.ra) (p.trans E0.ra)
      (((((((a.trans D1.AR).trans β).trans D1.CL.symm).trans c).trans D0.CL).trans d).trans
        D0.AR.symm) = A * B * C * D := by
  dsimp only
  have eqG := bEd p E0.ra E0.rr D0.AR D0.iSu
  have eNa := bEd p E0.rc E0.rl D0.CL D0.iSv
  have har1 := bEd q E1.ra E1.rr D1.AR D1.iSu
  have eNb := bEd q E1.rc E1.rl D1.CL D1.iSv
  rw [aV0 (p.trans E0.ra) (p.trans E0.rr) (p.trans E0.ra),
    aV0 (p.trans E0.ra) (p.trans E0.rl) (p.trans E0.rr),
    aV0 (p.trans E0.ra) (p.trans E0.rc) (p.trans E0.rl),
    aV0 (p.trans E0.ra) (q.trans E1.rc) (p.trans E0.rc),
    aV0 (p.trans E0.ra) (q.trans E1.rl) (q.trans E1.rc),
    aV0 (p.trans E0.ra) (q.trans E1.rr) (q.trans E1.rl),
    aV0 (p.trans E0.ra) (q.trans E1.ra) (q.trans E1.rr)]
  simp only [dg4, eqG, eNa, har1, eNb, inv_one, mul_one]
theorem aa86
    {X : Type*} [TopologicalSpace X] {wS : Set X} {τ : C3 → X} {b : ℝ}
    (E0 : b7V wS τ b 0)
    (E1 : b7V wS τ b 1)
    (D0 : fvr E0) (D1 : fvr E1)
    (base : wS) (p : Path base E0.z) (q : Path base E1.z)
    (a : Path E1.a E0.a) (β : Path E0.r E1.l)
    (c : Path E1.c E0.c) (d : Path E0.l E1.r) :
    let A := awt (q.trans E1.ra) (p.trans E0.ra) a
    let B := awt (p.trans E0.rr) (q.trans E1.rl) β
    let C := awt (q.trans E1.rc) (p.trans E0.rc) c
    let D := awt (p.trans E0.rl) (q.trans E1.rr) d
    awt (q.trans E1.ra) (q.trans E1.ra)
      (((((((a.trans D0.AR).trans β).trans D1.CL.symm).trans c).trans D0.CL).trans d).trans
        D1.AR.symm) = A * B * C * D := by
  dsimp only
  have eqG := bEd p E0.ra E0.rr D0.AR D0.iSu
  have eNa := bEd p E0.rc E0.rl D0.CL D0.iSv
  have har1 := bEd q E1.ra E1.rr D1.AR D1.iSu
  have eNb := bEd q E1.rc E1.rl D1.CL D1.iSv
  rw [aV0 (q.trans E1.ra) (q.trans E1.rr) (q.trans E1.ra),
    aV0 (q.trans E1.ra) (p.trans E0.rl) (q.trans E1.rr),
    aV0 (q.trans E1.ra) (p.trans E0.rc) (p.trans E0.rl),
    aV0 (q.trans E1.ra) (q.trans E1.rc) (p.trans E0.rc),
    aV0 (q.trans E1.ra) (q.trans E1.rl) (q.trans E1.rc),
    aV0 (q.trans E1.ra) (p.trans E0.rr) (q.trans E1.rl),
    aV0 (q.trans E1.ra) (p.trans E0.ra) (p.trans E0.rr)]
  simp only [dg4, eqG, eNa, har1, eNb, inv_one, mul_one]
end PoincareMT.aY.dO.aef
end
section
open Set
namespace PoincareMT.aY.dO.aef
variable {X : Type*} [Qd X] {Z : Set X} {τ : ((ℝ × ℝ) × ℝ) → X}
  {b : ℝ} (d0 : b7V Z τ b 0) (d1 : b7V Z τ b 1)
  {base : Z} (J : Subgroup (Qi Z base)) [J.Normal]
  (p : Path base d0.z) (q : Path base d1.z)
theorem aa9A
    (a : Path d0.a d1.a) (β : Path d1.r d1.l)
    (c : Path d1.c d0.c) (d : Path d0.l d0.r)
    (RU RV : Path d0.c d0.c)
    (hU : RU.Homotopic (((d0.U.symm.trans a).trans d1.U).trans c))
    (hV : RV.Homotopic (((((((d0.R.symm.trans d.symm).trans d0.L).trans a).trans
      d1.L.symm).trans β.symm).trans d1.R).trans c))
    (hout : awt (p.trans d0.ra) (q.trans d1.ra) a *
      awt (q.trans d1.rr) (q.trans d1.rl) β *
      awt (q.trans d1.rc) (p.trans d0.rc) c *
      awt (p.trans d0.rl) (p.trans d0.rr) d ∉ J) :
    (p.trans d0.rc).auX RU ∉ J ∨
      (p.trans d0.rc).auX RV ∉ J := by
  obtain ⟨mTa, mTb⟩ := aa9k p q
    d0.ra d0.rc d0.rl d0.rr d1.ra d1.rc d1.rl d1.rr
    d0.U d0.L d0.R d1.U d1.L d1.R d0.e2G d0.e2H d0.e2I
    d1.e2G d1.e2H d1.e2I a β c d
  by_contra h
  push Not at h
  have hu : awt (p.trans d0.rc) (p.trans d0.rc) RU ∈ J := J.inv_mem h.1
  have hv : awt (p.trans d0.rc) (p.trans d0.rc) RV ∈ J := J.inv_mem h.2
  rw [fu5 _ _ hU, mTa] at hu
  rw [fu5 _ _ hV, mTb] at hv
  apply hout
  apply aa2O J hu
  have alH := (Subgroup.Normal.mem_comm_iff ‹J.Normal›).mp
    (show (awt (p.trans d0.rl) (p.trans d0.rr) d)⁻¹ *
      (awt (p.trans d0.ra) (q.trans d1.ra) a *
        (awt (q.trans d1.rr) (q.trans d1.rl) β)⁻¹ *
        awt (q.trans d1.rc) (p.trans d0.rc) c) ∈ J by
      simpa only [mul_assoc] using hv)
  exact alH
theorem aa9B
    (a : Path d1.a d0.a) (β : Path d0.r d1.l)
    (c : Path d1.c d0.c) (d : Path d0.l d1.r)
    (RU RV : Path d0.c d0.c)
    (hU : RU.Homotopic (((d0.U.symm.trans a.symm).trans d1.U).trans c))
    (hV : RV.Homotopic (((((((d0.R.symm.trans β).trans d1.L).trans a).trans
      d0.L.symm).trans d).trans d1.R).trans c))
    (hout : awt (q.trans d1.ra) (p.trans d0.ra) a *
      awt (p.trans d0.rr) (q.trans d1.rl) β *
      awt (q.trans d1.rc) (p.trans d0.rc) c *
      awt (p.trans d0.rl) (q.trans d1.rr) d ∉ J) :
    (p.trans d0.rc).auX RU ∉ J ∨
      (p.trans d0.rc).auX RV ∉ J := by
  obtain ⟨mTa, mTb⟩ := aa9l p q
    d0.ra d0.rc d0.rl d0.rr d1.ra d1.rc d1.rl d1.rr
    d0.U d0.L d0.R d1.U d1.L d1.R d0.e2G d0.e2H d0.e2I
    d1.e2G d1.e2H d1.e2I a β c d
  by_contra h
  push Not at h
  have hu : awt (p.trans d0.rc) (p.trans d0.rc) RU ∈ J := J.inv_mem h.1
  have hv : awt (p.trans d0.rc) (p.trans d0.rc) RV ∈ J := J.inv_mem h.2
  rw [fu5 _ _ hV, mTb] at hv
  have mTc := J.inv_mem hu
  rw [← dg4] at mTc
  have hUi : RU.symm.Homotopic (((c.symm.trans d1.U.symm).trans a).trans d0.U) := by
    apply hU.symm₂.trans
    apply Path.Homotopic.Quotient.eq.mp
    simp only [Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc]
  rw [fu5 _ _ hUi, mTa] at mTc
  apply hout
  apply aa2P J
  · exact (Subgroup.Normal.mem_comm_iff ‹J.Normal›).mp mTc
  · have alH := (Subgroup.Normal.mem_comm_iff ‹J.Normal›).mp
      (show awt (p.trans d0.rr) (q.trans d1.rl) β *
        (awt (q.trans d1.ra) (p.trans d0.ra) a *
          awt (p.trans d0.rl) (q.trans d1.rr) d *
          awt (q.trans d1.rc) (p.trans d0.rc) c) ∈ J by
        simpa only [mul_assoc] using hv)
    exact alH
end PoincareMT.aY.dO.aef
end
section
noncomputable section
open Set Metric Geometry
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V2) 1
def mS9 : Q ≃ₜ auS :=
  afP.av8.symm.trans
    ((AddCircle.homeomorphCircle (by norm_num : 4 * (2 : ℝ) ≠ 0)).trans
      dLX.toHomeomorph)
variable {X : Type*} [Qd X]
theorem aa9C
    (h : Q ≃ₜ Q) (f : C(Q, X)) {b : X}
    (J : Subgroup (Qi X b)) [J.Normal]
    (p : Path b (f ajf)) (q : Path b (f (h ajf))) :
    q.auX ((acZ.map h.continuous).map f.continuous) ∈ J ↔
      p.auX (acZ.map f.continuous) ∈ J :=
  aa9v mS9 acZ h f J p q
theorem aa9z
    (h : Q ≃ₜ Q) (f : C(Q, X)) {b : X}
    (J : Subgroup (Qi X b)) [J.Normal]
    (p : Path b (f ajf)) (q : Path b (f (h ajf)))
    (hout : p.auX (acZ.map f.continuous) ∉ J) :
    q.auX ((acZ.map h.continuous).map f.continuous) ∉ J :=
  fun hin => hout ((aa9C h f J p q).mp hin)
end PoincareMT.aY.dO
end
end
section
open Set Geometry PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {E X : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qg E] [Qd X]
theorem q7J
    (K A : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hAK : A ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ A.vertices) → s ∈ A.faces)
    {R : Set X} (hFR : frontier R ⊆ R) (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (fq : ∀ z ∈ K.space, (g z : X) ∈ frontier R ↔ z ∈ A.space)
    (ac6 : ∀ p ∈ K.vertices, ∃ B : Qb X V3,
      MapsTo (fun z => (g z : X)) (K.jZ p).space B.source ∧
      (K.jZ p).n9 (fun z => B (g z)) ∧
      (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))) :
    (2 * Nat.card (K.acf 2) + 4 * Nat.card (K.acf 4) +
        Nat.card A.vertices =
      3 * Nat.card (K.acf 3) + 2 * Nat.card K.vertices) ∧
    (4 * Nat.card (K.acf 4) + Nat.card (A.acf 3) =
      2 * Nat.card (K.acf 3)) ∧
    (3 * Nat.card (A.acf 3) = 2 * Nat.card (A.acf 2)) ∧
    (2 * Nat.card K.vertices + 2 * Nat.card (K.acf 3) +
        Nat.card (A.acf 2) =
      2 * Nat.card (K.acf 2) + 2 * Nat.card (K.acf 4) +
        Nat.card A.vertices + Nat.card (A.acf 3)) := by
  classical
  let : Fintype K.vertices := (K.asy hK).fintype
  let : Finite (K.acf 3) := K.bwK hK 3
  let : Fintype (K.acf 3) := Fintype.ofFinite _
  have hA : A.faces.Finite := hK.subset hAK
  let : Finite (A.acf 2) := A.bwK hA 2
  let : Fintype (A.acf 2) := Fintype.ofFinite _
  have hlocal (p : K.vertices) :
      Nat.card (K.aaQ {p.val}).vertices +
          Nat.card ((K.aaQ {p.val}).acf 3) =
        Nat.card ((K.aaQ {p.val}).acf 2) +
          if p.val ∈ A.vertices then 1 else 2 := by
    let Q := K.aaQ {p.val}
    let L := Q.lJ.toPreAbstractSimplicialComplex
    have hQ : Q.faces.Finite := SimplicialComplex.cwM hK _
    let : Fintype Q.vertices := (Q.asy hQ).fintype
    have hcount := (aa01 K A hK hAK kL
      hFR H g hg fq ac6 p.property).2
    have b3D : Nat.card (Triangle L) = Nat.card (Q.acf 3) :=
      Nat.card_congr (Q.aFD 3)
    have alO : Nat.card (Edge L) = Nat.card (Q.acf 2) :=
      Nat.card_congr (Q.aFD 2)
    rw [b3D, alO] at hcount
    exact hcount
  have hsum := K.abpD A hAK hK hlocal
  have hpure := gQW K hK H g hg ac6
  have bGX := iNW
    K hK A hAK kL H g hg fq hpure ac6
  have abqt :
      4 * Nat.card (K.acf 4) + Nat.card (A.acf 3) =
        2 * Nat.card (K.acf 3) := by
    apply K.abpI A hAK hK (by decide : 0 < 3)
    intro s
    have ace :
        {t : Finset E | t ∈ K.faces ∧ t.card = 4 ∧ s.val ⊆ t}.ncard =
          (K.aaQ s.val).vertices.ncard := by
      simpa only [s.property.2] using (K.a7d s.val).symm
    rw [ace]
    by_cases hsA : s.val ∈ A.faces
    · rw [if_pos hsA]
      exact (bGX s.val s.property.1 s.property.2).1 hsA
    · rw [if_neg hsA]
      exact (bGX s.val s.property.1 s.property.2).2 hsA
  have awY := dtL K A hK hAK
    hFR H g hg fq ac6
  have gaB :
      3 * Nat.card (A.acf 3) = 2 * Nat.card (A.acf 2) := by
    apply A.abpJ hA (by decide : 0 < 2)
    intro s
    have ace :
        {t : Finset E | t ∈ A.faces ∧ t.card = 3 ∧ s.val ⊆ t}.ncard =
          (A.aaQ s.val).vertices.ncard := by
      simpa only [s.property.2] using (A.a7d s.val).symm
    rw [ace]
    exact awY.2.1 s.val s.property.1 s.property.2
  exact ⟨hsum, abqt, gaB, by omega⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Qrim" => sphere (0 : V2) 1
variable {M ι : Type*} [Qd M]
  {e : ι → Qb M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
theorem Step.abgM
    {s t : Stage e S f r C} (step : Step s t)
    {K : SimplicialComplex ℝ V2} (hKD : K.space = D)
    {n : ℕ} {P : ℕ → SimplicialComplex ℝ V2}
    {boundary : Fin n → Bool}
    {Q : Fin n → Qb t.Carrier V3}
    {B : Fin n → Qb s.Carrier V3}
    {support : Fin n → SimplicialComplex ℝ V3}
    {U : K.faces → Set t.Carrier} {R wS : Set M}
    (states : ℕ → e2h t K U R wS)
    (bPs : ∀ i (hi : i < n),
      ∃ motion : bBs step K (P i) (P (i + 1)) (states i).map
        (Q ⟨i, hi⟩) (B ⟨i, hi⟩) (support ⟨i, hi⟩) U R wS (boundary ⟨i, hi⟩),
        (states (i + 1)).map = motion.ambient 1 ∘ (states i).map)
    (rim : C(Qrim, wS))
    (lW : ∀ x : Qrim, t.projection ((states 0).map x) = (rim x : M))
    {base : wS} (q : Path base (rim ajf))
    (J : Subgroup (Qi wS base))
    (hout : q.auX (acZ.map rim.continuous) ∉ J) :
    ∃ (G : I → t.Carrier ≃ₜ t.Carrier) (aWJ : C(Qrim, wS))
      (eta : rim.Homotopy aWJ),
      Qf (fun z : I × t.Carrier => G z.1 z.2) ∧
      Qf (fun z : I × t.Carrier => (G z.1).symm z.2) ∧
      (∀ x, G 0 x = x) ∧
      (∀ a, (G a) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R ∧
        (G a) ⁻¹' (t.projection ⁻¹' wS) = t.projection ⁻¹' wS) ∧
      (states n).map = G 1 ∘ (states 0).map ∧
      (∀ a x, (eta (a, x) : M) = t.projection (G a ((states 0).map x))) ∧
      (∀ x : Qrim, t.projection ((states n).map x) = (aWJ x : M)) ∧
      (q.trans (eta.evalAt ajf)).auX
        (acZ.map aWJ.continuous) ∉ J := by
  classical
  choose motion aNA using fun i : Fin n => bPs i.val i.isLt
  obtain ⟨G, hG, hGi, hzero, aKF, hfinal⟩ :=
    Homeomorph.q1h
      (fun i => (motion i).ambient) (fun i => (motion i).kkm)
      (fun i => (motion i).bp3) (fun i => (motion i).zero)
      (fun i => (motion i).region) (fun i => (motion i).mark)
      (fun k => (states k).map) (fun i hi => aNA ⟨i, hi⟩)
  have afe (k : ℕ) : Qf (fun x : Qrim => (states k).map x) :=
    (states k).bnz.continuousOn.comp_continuous continuous_subtype_val
      (fun x => hKD.symm.subset (sphere_subset_closedBall x.property))
  have hmark (a : I) (x : Qrim) :
      t.projection (G a ((states 0).map x)) ∈ wS := by
    change (states 0).map x ∈ (G a) ⁻¹' (t.projection ⁻¹' wS)
    rw [(aKF a).2]
    exact (states 0).mark x.property
  let aWJ : C(Qrim, wS) :=
    ⟨fun x => ⟨t.projection ((states n).map x), (states n).mark x.property⟩,
      (t.projection.continuous.comp (afe n)).subtype_mk _⟩
  let eta : rim.Homotopy aWJ :=
    { toFun := fun z => ⟨t.projection (G z.1 ((states 0).map z.2)), hmark z.1 z.2⟩
      continuous_toFun := (t.projection.continuous.comp
        (hG.comp (continuous_fst.prodMk ((afe 0).comp continuous_snd)))).subtype_mk _
      map_zero_left := by
        intro x
        apply Subtype.ext
        change t.projection (G 0 ((states 0).map x)) = (rim x : M)
        rw [hzero, lW x]
      map_one_left := by
        intro x
        apply Subtype.ext
        change t.projection (G 1 ((states 0).map x)) = t.projection ((states n).map x)
        rw [hfinal]
        rfl }
  refine ⟨G, aWJ, eta, hG, hGi, hzero, aKF, hfinal,
    fun _ _ => rfl, fun _ => rfl, ?_⟩
  rw [← eta.mOX q acZ]
  exact hout
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {M ι : Type*} [Qd M]
  {e : ι → Qb M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
theorem bBs.iTV
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V2} (hK : K.faces.Finite) (hK₀ : K₀ ≤ K)
    {face : Finset V2} (n8 : face ∈ K.faces)
    (hsucc : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V2))
    {j ajg : V2 → t.Carrier} (hj : e5 t.charts j K.space)
    (hji : InjOn j K.space)
    {Q : Qb t.Carrier V3}
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ jz V3)
    {B : Qb s.Carrier V3}
    (hval : ∀ z, Q z = B (step.projection (step.inclusion z)))
    (hmaps : MapsTo (step.projection ∘ step.inclusion) Q.source B.source)
    {J : SimplicialComplex ℝ V3} {U : K.faces → Set t.Carrier}
    {R wS : Set M} {boundary : Bool}
    (motion : bBs step K K₀ K₁ j Q B J U R wS boundary)
    (hold : EqOn ajg j K₀.space)
    (hnext : EqOn ajg (motion.ambient 1 ∘ j) K₁.space)
    {x y : V2} (hx : x ∈ convexHull ℝ (face : Set V2)) (ajL : x ∉ K₀.space)
    (hxQ : j x ∈ Q.source)
    (old : K₀.faces) (hy : y ∈ convexHull ℝ (old.val : Set V2))
    (hxy : step.projection (step.inclusion (ajg x)) =
      step.projection (step.inclusion (ajg y))) :
    ∃ a b : Finset V3,
      a ∈ motion.aJV.faces ∧ a ∉ motion.aH3.faces ∧
      b ∈ (motion.targets old).faces ∧
      Q (ajg x) ∈ intrinsicInterior ℝ
        (convexHull ℝ (motion.coordinates.map 1 '' (a : Set V3))) ∧
      B (step.projection (step.inclusion (ajg y))) ∈
        intrinsicInterior ℝ (convexHull ℝ (b : Set V3)) ∧
      a.card ≤ face.card ∧ b.card ≤ old.val.card ∧
      affineSpan ℝ (motion.coordinates.map 1 '' (a : Set V3) ∪ (b : Set V3)) =
        motion.plane ∧
      Module.finrank ℝ ((affineSpan ℝ (motion.coordinates.map 1 '' (a : Set V3)) ⊓
        affineSpan ℝ (b : Set V3)).direction) + Module.finrank ℝ motion.plane.direction =
        (a.card - 1) + (b.card - 1) := by
  have aPb : x ∈ K₁.space := hsucc.symm.subset (Or.inr hx)
  have hxC : Q (j x) ∈ motion.support.space :=
    interior_subset (motion.ehh x aPb ajL)
  have hxK : x ∈ K.space := K.convexHull_subset_space n8 hx
  let w := Q (ajg x)
  have c35 : w = motion.coordinates.map 1 (Q (j x)) :=
    motion.c48 hnext aPb hxQ hxC
  have hwC : w ∈ motion.support.space := by
    rw [c35]
    exact (motion.coordinates.carrier 1).subset
      (mem_image_of_mem (motion.coordinates.map 1) hxC)
  have dIG : ajg x = Q.symm (motion.coordinates.map 1 (Q (j x))) :=
    (hnext aPb).trans (motion.dgU 1 hxQ)
  have cVN : ajg x ∈ Q.source := by
    rw [dIG]
    apply Q.map_target
    apply motion.cVO
    rw [← c35]
    exact hwC
  have hsource : w ∈ motion.coordinates.map 1 '' motion.source.space := by
    refine ⟨Q (j x), ?_, c35.symm⟩
    rw [motion.ayU]
    exact ⟨⟨j x, ⟨mem_image_of_mem j aPb, hxQ⟩, rfl⟩, hxC⟩
  have hfree : w ∉ motion.bQZ.space := by
    intro aZh
    have nT : motion.coordinates.map 1 w = w :=
      motion.coordinates.a4Q 1 w aZh
    have aap : Q (j x) = w := (motion.coordinates.map 1).injective
      (c35.symm.trans nT.symm)
    rw [motion.ci5] at aZh
    obtain ⟨⟨z, ⟨⟨cwP, fvT, rfl⟩, dIH⟩, hvalue⟩, _⟩ := aZh
    have hjx : j x = j cwP := Q.injOn hxQ dIH (aap.trans hvalue.symm)
    have hxx : x = cwP := hji hxK
      (SimplicialComplex.zV hK₀ fvT) hjx
    exact ajL (hxx.symm ▸ fvT)
  have agh : w = B (step.projection (step.inclusion (ajg y))) := by
    change Q (ajg x) = B (step.projection (step.inclusion (ajg y)))
    rw [hval, hxy]
  have htarget : w ∈ (motion.targets old).space := by
    rw [motion.dII hold old]
    refine ⟨⟨step.projection (step.inclusion (ajg y)), ?_, agh.symm⟩, hwC⟩
    refine ⟨mem_image_of_mem ((step.projection ∘ step.inclusion) ∘ ajg) hy, ?_⟩
    have hyB := hmaps cVN
    change step.projection (step.inclusion (ajg x)) ∈ B.source at hyB
    rwa [hxy] at hyB
  obtain ⟨a, b, ha, ha0, hb, hwa, hwb, hspan, cpK, hrank⟩ :=
    motion.f9L old hsource hfree htarget
  obtain ⟨L, _, _, _, hbound⟩ :=
    motion.e3a hK n8 hsucc hj hQ
  refine ⟨a, b, ha, ha0, hb, hwa, ?_, (hbound a ha ha0).2, cpK, hspan, hrank⟩
  rw [← agh]
  exact hwb
end Geometry.aaU
end
section
open Set PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
  (K : SimplicialComplex ℝ E) [Finite K.faces]
theorem aa8Z
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    (T : SimpleGraph K.vertices) (hT : T ≤ K.lJ.pZ)
    (dg9 : T.IsTree)
    (ays : (ayq
      K.lJ.toPreAbstractSimplicialComplex T).IsTree) :
    ∃ D₀ D₁ Q : Set E, D₀ ∪ D₁ = K.space ∧ D₀ ∩ D₁ = Q ∧
      c8 (ℝ × ℝ) D₀ Q ∧ c8 (ℝ × ℝ) D₁ Q := by
  classical
  let : Fintype K.faces := Fintype.ofFinite K.faces
  have hbound (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ 3 := by
    obtain ⟨t, _, ht, hst⟩ := hpure s hs
    exact (Finset.card_le_card hst).trans_eq ht
  obtain ⟨S, hS, hSc⟩ := K.aa80
    hbound k9 T hT dg9 ays
  let : Fintype K.aaB.faces := K.buk.fintype
  obtain ⟨D₀, D₁, Q, hcover, hinter, hD₀, hD₁⟩ :=
    K.aaB.aa46
      (K.eCS hpure)
      (K.fuY hbound k9)
      (fun _ hp => K.khN hpure abz hp)
      S hS hSc
  exact ⟨D₀, D₁, Q, hcover.trans K.azA.aaN,
    hinter, hD₀, hD₁⟩
theorem q3R
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    (T : SimpleGraph K.vertices) (hT : T ≤ K.lJ.pZ)
    (dg9 : T.IsTree)
    (ays : (ayq
      K.lJ.toPreAbstractSimplicialComplex T).IsTree) :
    ∃ H : K.space ≃ₜ frontier (aoI.aqr 1), H.f8 := by
  obtain ⟨D₀, D₁, Q, hcover, hinter, hD₀, hD₁⟩ :=
    K.aa8Z hpure k9 abz T hT dg9 ays
  obtain ⟨H, hH, _, _⟩ := hD₀.ehc hD₁ hinter
  exact ⟨(Homeomorph.setCongr hcover.symm).trans H, hH.setCongr hcover rfl⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Set
theorem rMZ {X : Type*}
    {S R d u w v g : Set X} (hS : S ∩ g = R) (hds : d ⊆ S)
    (hd : d ∩ g = u) (hwd : w ⊆ d) (huw : u ∩ w = v) :
    u ⊆ R ∧ w \ v ⊆ S \ R := by
  refine ⟨?_, ?_⟩
  · intro x hx
    have h := hd.symm.subset hx
    exact hS.subset ⟨hds h.1, h.2⟩
  · intro x hx
    refine ⟨hds (hwd hx.1), ?_⟩
    intro hxR
    have hxg := (hS.symm.subset hxR).2
    exact hx.2 (huw.subset ⟨hd.subset ⟨hwd hx.1, hxg⟩, hx.1⟩)
variable {E F : Type*}
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem abPy {ι : Type*} [Finite ι]
    (S R : ι → Set E) (T Q : ι → Set F)
    (hS : ∀ i, c8 (ℝ × ℝ) (S i) (R i))
    (hT : ∀ i, c8 (ℝ × ℝ) (T i) (Q i))
    {g : Set E} {h : Set F}
    (b3V : ∀ i, S i ∩ g = R i) (cKQ : ∀ i, T i ∩ h = Q i)
    (e50 : Pairwise (fun i j => S i ∩ S j ⊆ g))
    (bTd : Pairwise (fun i j => T i ∩ T j ⊆ h))
    (ekz : g ⊆ ⋃ i, S i) (e51 : h ⊆ ⋃ i, T i)
    (G : g ≃ₜ h) (hG : G.f8)
    (a7G : ∀ i (x : g), (x : E) ∈ R i ↔ (G x : F) ∈ Q i)
    (d u w : ι → Bool → Set E) (a b : ι → Bool → E)
    (L : Bool → E ≃L[ℝ] F)
    (hd : ∀ i j, c8 (ℝ × ℝ) (d i j) (u i j ∪ w i j))
    (hds : ∀ i j, d i j ⊆ S i)
    (hDt : ∀ i j, L j '' d i j ⊆ T i)
    (hu : ∀ i j, c8 ℝ (u i j) {a i j, b i j})
    (hw : ∀ i j, c8 ℝ (w i j) {a i j, b i j})
    (hab : ∀ i j, a i j ≠ b i j)
    (aij : ∀ i j, u i j ∩ w i j = {a i j, b i j})
    (ejf : ∀ i j, d i j ∩ g = u i j)
    (eYf : ∀ i j, (L j '' d i j) ∩ h = L j '' u i j)
    (hdis : ∀ i, Disjoint (d i false) (d i true))
    (bc2 : ∀ i, Disjoint (L false '' d i false) (L true '' d i true))
    (hGL : ∀ i j (x : u i j),
      (G ⟨x, ((ejf i j).symm.subset x.property).2⟩ : F) = L j x) :
    ∃ H : (⋃ i, S i) ≃ₜ (⋃ i, T i), H.f8 ∧
      (∀ i j (x : d i j),
        (H ⟨x, mem_iUnion.mpr ⟨i, hds i j x.property⟩⟩ : F) = L j x) ∧
      (∀ x : g, H ⟨x, ekz x.property⟩ = ⟨G x, e51 (G x).property⟩) ∧
      (∀ i (x : ⋃ i, S i), (x : E) ∈ S i ↔ (H x : F) ∈ T i) ∧
      ∀ i j (x : ⋃ i, S i), (x : E) ∈ d i j ↔ (H x : F) ∈ L j '' d i j := by
  let D : ι → Bool → Set F := fun i j => L j '' d i j
  let U : ι → Bool → Set F := fun i j => L j '' u i j
  let W : ι → Bool → Set F := fun i j => L j '' w i j
  let A : ι → Bool → F := fun i j => L j (a i j)
  let B : ι → Bool → F := fun i j => L j (b i j)
  let e : ∀ i j, d i j ≃ₜ D i j := fun i j => (L j).toHomeomorph.image (d i j)
  have hD (i : ι) (j : Bool) : c8 (ℝ × ℝ) (D i j) (U i j ∪ W i j) := by
    simpa only [D, U, W, image_union] using ((hd i j).dKG (L j)).1
  have hU (i : ι) (j : Bool) : c8 ℝ (U i j) {A i j, B i j} := by
    simpa only [U, A, B, image_pair] using ((hu i j).dKG (L j)).1
  have hW (i : ι) (j : Bool) : c8 ℝ (W i j) {A i j, B i j} := by
    simpa only [W, A, B, image_pair] using ((hw i j).dKG (L j)).1
  have hAB (i : ι) (j : Bool) : A i j ≠ B i j := fun h => hab i j ((L j).injective h)
  have he (i : ι) (j : Bool) : (e i j).f8 :=
    ((hd i j).dKG (L j)).2.1
  have hwd (i : ι) (j : Bool) : w i j ⊆ d i j := fun _ hx => (hd i j).1 (Or.inr hx)
  have rM0 (i : ι) (j : Bool) :
      u i j ⊆ R i ∧ w i j \ {a i j, b i j} ⊆ S i \ R i :=
    rMZ (b3V i) (hds i j)
      (ejf i j) (hwd i j) (aij i j)
  have ac1F (i : ι) (j : Bool) : U i j ∩ W i j = {A i j, B i j} := by
    dsimp only [U, W, A, B]
    rw [← image_inter (L j).injective, aij i j, image_pair]
  have rM1 (i : ι) (j : Bool) :
      U i j ⊆ Q i ∧ W i j \ {A i j, B i j} ⊆ T i \ Q i :=
    rMZ (cKQ i) (hDt i j)
      (eYf i j) (image_mono (hwd i j)) (ac1F i j)
  have dvy (i : ι) (j : Bool) (x : d i j) :
      (x : E) ∈ u i j ↔ (e i j x : F) ∈ U i j :=
    ((hd i j).dKG (L j)).2.2.2.1 (u i j) x
  have c56 (i : ι) (j : Bool) (x : d i j) :
      (x : E) ∈ w i j ↔ (e i j x : F) ∈ W i j :=
    ((hd i j).dKG (L j)).2.2.2.1 (w i j) x
  obtain ⟨H, hH, aas, r7, aMn, nfs⟩ :=
    ac1G S R T Q hS hT b3V cKQ
      e50 bTd ekz e51 G hG a7G d u w D U W a b A B
      hd hds hD hDt hu (fun i j => (rM0 i j).1) hw hab
      (fun i j => (rM0 i j).2) hU (fun i j => (rM1 i j).1)
      hW hAB (fun i j => (rM1 i j).2)
      hdis bc2 e he dvy c56 hGL
  exact ⟨H, hH, aas, r7, aMn, nfs⟩
end Set
end
section
open Set Geometry
namespace Set
local notation "I" => Icc (0 : ℝ) 1
local notation "P2" => (ℝ × ℝ)
local notation "V" => ((ℝ × ℝ) × ℝ)
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.fuq
    {N S B q : Set E} (hN : c8 V N S)
    (hB : c8 P2 B q) (hBS : B ⊆ S) (hout : (S \ B).Nonempty)
    (F : E × ℝ → E) (hF : fF F (q ×ˢ I))
    (hi : InjOn F (q ×ˢ I)) (lU : MapsTo F (q ×ˢ I) S)
    (hzero : ∀ x ∈ q, F (x, 0) = x)
    (kS : ∀ x ∈ q ×ˢ I, F x ∈ B ↔ x.2 = 0) :
    ∃ H : (B ×ˢ I : Set (E × ℝ)) ≃ₜ N, H.f8 ∧
      (∀ (x : E) (hx : x ∈ B),
        (H ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩⟩ : E) = x) ∧
      (∀ (x : E × ℝ) (hx : x ∈ q ×ˢ I),
        (H ⟨x, ⟨hB.1 hx.1, hx.2⟩⟩ : E) = F x) ∧
      (∀ x : (B ×ˢ I : Set (E × ℝ)),
        (H x : E) ∈ B ↔ (x : E × ℝ).2 = 0) ∧
      ∀ x : (B ×ˢ I : Set (E × ℝ)),
        (H x : E) ∈ S ↔
          (x : E × ℝ).1 ∈ q ∨ (x : E × ℝ).2 ∈ ({0, 1} : Set ℝ) := by
  classical
  let U := S \ (B \ q)
  let rE := F '' (q ×ˢ I)
  let top := F '' (q ×ˢ ({1} : Set ℝ))
  let cap := U \ (rE \ top)
  let A : Set (E × ℝ) := (B ×ˢ {(0 : ℝ)}) ∪ (q ×ˢ I)
  have hU : c8 P2 U q :=
    hN.cc1 (by simp [Module.finrank_prod]) hB hBS hout
  have eBO : MapsTo F (q ×ˢ I) U := by
    intro x hx
    refine ⟨lU hx, ?_⟩
    rintro ⟨hxB, hxq⟩
    have ht : x.2 = 0 := (kS x hx).mp hxB
    have he : x = (x.1, (0 : ℝ)) := Prod.ext rfl ht
    apply hxq
    rw [he, hzero x.1 hx.1]
    exact hx.1
  have kZ : ∀ x ∈ q ×ˢ I, F x ∈ q ↔ x.2 = 0 := by
    intro x hx
    constructor
    · exact fun hq => (kS x hx).mp (hB.1 hq)
    · intro ht
      have he : x = (x.1, (0 : ℝ)) := Prod.ext rfl ht
      rw [he, hzero x.1 hx.1]
      exact hx.1
  obtain ⟨n, P, hPi, _, hPq⟩ := hB.bIv
  have ha : P 0 ∈ q := hPq ▸ P.aWK 0
  have hb : P 1 ∈ q := hPq ▸ P.aWK 1
  have hab : P 0 ≠ P 1 := by
    intro he
    have h := congrArg Fin.val (hPi he)
    norm_num at h
  have hcap : c8 P2 cap top :=
    hU.acP5 ha hb hab F hF hi eBO hzero kZ
  have nkw : q ×ˢ ({1} : Set ℝ) ⊆ q ×ˢ I := by
    intro x hx
    exact ⟨hx.1, by rw [show x.2 = 1 from hx.2]; exact ⟨zero_le_one, le_rfl⟩⟩
  have acP6 : top ⊆ rE := image_mono nkw
  have acP7 : top ⊆ U := by
    rintro x ⟨y, hy, rfl⟩
    exact eBO (nkw hy)
  have bGH : q ⊆ rE := by
    intro x hx
    exact ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩, hzero x hx⟩
  have iNk : rE ⊆ S := by rintro x ⟨y, hy, rfl⟩; exact lU hy
  have oL : cap ∪ (B ∪ rE) = S := by
    apply Subset.antisymm
    · rintro x (hx | hx | hx)
      · exact hx.1.1
      · exact hBS hx
      · exact iNk hx
    · intro x hx
      by_cases hxB : x ∈ B
      · exact Or.inr (Or.inl hxB)
      by_cases aYU : x ∈ rE
      · exact Or.inr (Or.inr aYU)
      exact Or.inl ⟨⟨hx, fun h => hxB h.1⟩, fun h => aYU h.1⟩
  have nZ : cap ∩ (B ∪ rE) = top := by
    apply Subset.antisymm
    · rintro x ⟨hxC, hxB | aYU⟩
      · have hxq : x ∈ q := by
          by_contra hn
          exact hxC.1.2 ⟨hxB, hn⟩
        by_contra hn
        exact hxC.2 ⟨bGH hxq, hn⟩
      · by_contra hn
        exact hxC.2 ⟨aYU, hn⟩
    · intro x hx
      exact ⟨⟨acP7 hx, fun h => h.2 hx⟩, Or.inr (acP6 hx)⟩
  obtain ⟨e, he, as4, iVS, acP8⟩ :=
    hB.acPp F hF hi hzero kS
  have bmh := hB.prod (aa2 (show (0 : ℝ) < 1 from zero_lt_one))
  have rJe : (q ×ˢ I) ∪ (B ×ˢ ({0, 1} : Set ℝ)) =
      (B ×ˢ ({1} : Set ℝ)) ∪ A := by
    ext x
    simp only [A, mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
    tauto
  have hsource : c8 V (B ×ˢ I)
      ((B ×ˢ ({1} : Set ℝ)) ∪ A) := by rwa [rJe] at bmh
  have htarget : c8 V N (cap ∪ (B ∪ rE)) := oL.symm ▸ hN
  have acP9 : (B ×ˢ ({1} : Set ℝ)) ∩ A = q ×ˢ ({1} : Set ℝ) := by
    ext x
    constructor
    · rintro ⟨hx, hy | hy⟩
      · exact False.elim (zero_ne_one (hy.2.symm.trans hx.2))
      · exact ⟨hy.1, hx.2⟩
    · intro hx
      exact ⟨⟨hB.1 hx.1, hx.2⟩, Or.inr (nkw hx)⟩
  obtain ⟨H, hH, aas, o9, aaD⟩ := hsource.c42
    htarget (hB.prod_singleton (1 : ℝ)) hcap acP9 nZ e he acP8
  have acR (x : E) (hx : x ∈ B) :
      (H ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩⟩ : E) = x :=
    (congrArg Subtype.val (aas ⟨(x, 0), Or.inl ⟨hx, rfl⟩⟩)).trans (as4 x hx)
  have kH (x : E × ℝ) (hx : x ∈ q ×ˢ I) :
      (H ⟨x, ⟨hB.1 hx.1, hx.2⟩⟩ : E) = F x :=
    (congrArg Subtype.val (aas ⟨x, Or.inr hx⟩)).trans (iVS x hx)
  have acQa (x : (B ×ˢ I : Set (E × ℝ))) :
      (H x : E) ∈ B ↔ (x : E × ℝ).2 = 0 := by
    constructor
    · intro hxB
      have heq : H ⟨((H x : E), 0), ⟨hxB, le_rfl, zero_le_one⟩⟩ = H x :=
        Subtype.ext (acR (H x) hxB)
      exact (congrArg (fun z : (B ×ˢ I : Set (E × ℝ)) => (z : E × ℝ).2)
        (H.injective heq)).symm
    · intro ht
      have heq : x = ⟨((x : E × ℝ).1, 0), ⟨x.property.1, le_rfl, zero_le_one⟩⟩ :=
        Subtype.ext (Prod.ext rfl ht)
      have hv : (H x : E) = (x : E × ℝ).1 := by
        rw [heq]
        exact acR _ x.property.1
      exact hv.symm ▸ x.property.1
  refine ⟨H, hH, acR, kH, acQa, ?_⟩
  intro x
  have aRy : (x : E × ℝ) ∈ ((B ×ˢ ({1} : Set ℝ)) ∪ A) ↔ (H x : E) ∈ S := by
    rw [← oL]
    exact (o9 x).or (aaD x)
  rw [← aRy, ← rJe]
  simp only [mem_union, mem_prod, x.property.1, x.property.2, and_true, true_and]
end Set
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
theorem n9.acI5
    {K : SimplicialComplex ℝ E} {f : E → ((ℝ × ℝ) × ℝ)}
    (hf : K.n9 f) (hK : K.faces.Finite) (hinj : InjOn f K.space)
    {p : E} (hp : p ∈ K.vertices) (hfp : f p = 0)
    (hint : (0 : (ℝ × ℝ) × ℝ) ∈ interior (f '' K.space))
    (c : ((ℝ × ℝ) × ℝ) ≃L[ℝ] (Fin 3 → ℝ)) :
    (∀ j : Bool, c8 (ℝ × ℝ)
      ((K.link p).space ∩ {x | if j then (f x).2 ≤ 0 else 0 ≤ (f x).2})
      ((K.link p).space ∩ {x | (f x).2 = 0})) ∧
    ∀ i j : Bool, c8 (ℝ × ℝ)
      ((K.link p).space ∩ {x | (if i then (f x).1.1 ≤ 0 else 0 ≤ (f x).1.1) ∧
        (if j then (f x).2 ≤ 0 else 0 ≤ (f x).2)})
      (((K.link p).space ∩ {x | (f x).1.1 = 0 ∧
        (if j then (f x).2 ≤ 0 else 0 ≤ (f x).2)}) ∪
        ((K.link p).space ∩ {x | (f x).2 = 0 ∧
          (if i then (f x).1.1 ≤ 0 else 0 ≤ (f x).1.1)})) := by
  classical
  let J := hf.afc hinj
  have hJ : J.faces.Finite := hf.apx hinj hK
  have hJs : J.space = f '' K.space := hf.akX hinj
  have a2e : (J.link 0).space = f '' (K.link p).space := by
    have h := hf.blI hinj hp
    change (J.link (f p)).space = f '' (K.link p).space at h
    simpa only [hfp] using h
  have hzJ : (0 : (ℝ × ℝ) × ℝ) ∈ J.vertices := by
    rw [hf.aTS hinj]
    exact ⟨p, hp, hfp⟩
  obtain ⟨adJ, niW⟩ := J.acKF
    hJ hzJ (hJs.symm ▸ hint) c
  let g : ((ℝ × ℝ) × ℝ) → E := Function.invFunOn f K.space
  have hleft : LeftInvOn g f K.space := hinj.leftInvOn_invFunOn
  have wL (x : (ℝ × ℝ) × ℝ) (hx : x ∈ J.space) :
      g x ∈ K.space ∧ f (g x) = x := by
    obtain ⟨y, hy, rfl⟩ := hJs.subset hx
    rw [hleft hy]
    exact ⟨hy, rfl⟩
  have hg : fF g J.space :=
    (hf.f70 hinj).afb hJ
  have hginj : InjOn g J.space := by
    intro x hx y hy hxy
    exact (wL x hx).2.symm.trans ((congrArg f hxy).trans (wL y hy).2)
  have bc1 : (K.link p).space ⊆ K.space :=
    zV (fun _ hs => hs.1)
  have rGS : (J.link 0).space ⊆ J.space :=
    zV (fun _ hs => hs.1)
  have himage (P : ((ℝ × ℝ) × ℝ) → Prop) :
      g '' ((J.link 0).space ∩ {x | P x}) =
        (K.link p).space ∩ {x | P (f x)} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hzy⟩ := a2e.subset hy.1
      refine ⟨?_, ?_⟩
      · rw [← hzy, hleft (bc1 hz)]
        exact hz
      · change P (f (g y))
        rw [(wL y (rGS hy.1)).2]
        exact hy.2
    · intro hx
      exact ⟨f x, ⟨a2e.symm.subset (mem_image_of_mem f hx.1), hx.2⟩,
        hleft (bc1 hx.1)⟩
  have hpull (P Q : ((ℝ × ℝ) × ℝ) → Prop)
      (hb : c8 (ℝ × ℝ)
        ((J.link 0).space ∩ {x | P x}) ((J.link 0).space ∩ {x | Q x})) :
      c8 (ℝ × ℝ)
        ((K.link p).space ∩ {x | P (f x)})
        ((K.link p).space ∩ {x | Q (f x)}) := by
    have hr := hb.aqT hg
      (show (J.link 0).space ∩ {x | P x} ⊆ J.space from
        fun _ hx => rGS hx.1) hginj
    simpa only [himage P, himage Q] using hr
  refine ⟨fun j => hpull _ _ (adJ j), ?_⟩
  intro i j
  let P : ((ℝ × ℝ) × ℝ) → Prop := fun x =>
    (if i then x.1.1 ≤ 0 else 0 ≤ x.1.1) ∧ (if j then x.2 ≤ 0 else 0 ≤ x.2)
  let Q : ((ℝ × ℝ) × ℝ) → Prop := fun x =>
    (x.1.1 = 0 ∧ (if j then x.2 ≤ 0 else 0 ≤ x.2)) ∨
      (x.2 = 0 ∧ (if i then x.1.1 ≤ 0 else 0 ≤ x.1.1))
  have hq := niW i j
  have lW :
      ((J.link 0).space ∩ {x | x.1.1 = 0 ∧ (if j then x.2 ≤ 0 else 0 ≤ x.2)}) ∪
        ((J.link 0).space ∩ {x | x.2 = 0 ∧ (if i then x.1.1 ≤ 0 else 0 ≤ x.1.1)}) =
        (J.link 0).space ∩ {x | Q x} := by
    ext x
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, Q]
    tauto
  rw [lW] at hq
  have htarget :
      ((K.link p).space ∩ {x | (f x).1.1 = 0 ∧
        (if j then (f x).2 ≤ 0 else 0 ≤ (f x).2)}) ∪
        ((K.link p).space ∩ {x | (f x).2 = 0 ∧
          (if i then (f x).1.1 ≤ 0 else 0 ≤ (f x).1.1)}) =
        (K.link p).space ∩ {x | Q (f x)} := by
    ext x
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, Q]
    tauto
  rw [htarget]
  exact hpull P Q hq
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Homeomorph
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem f8.acN0
    {S B T d b U R s₀ s₁ : Set E} {upper : E → ℝ}
    (j4 : ∀ x ∈ B, 0 ≤ upper x)
    {C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T}
    (hC : C.f8) (A : E →ᵃ[ℝ] ℝ) {β : ℝ} (hβ : 0 < β)
    (abC : T ∪ R = S ∩ {x | A x ∈ Icc 0 β})
    (ju : ∀ p, A (C p) = (p : E × ℝ).2)
    (acR : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).2 = 0 → (C p : E) = (p : E × ℝ).1)
    (hd : c8 (ℝ × ℝ) d b) (aiW : d ⊆ {x | A x = 0})
    (q : E) (hqd : q ∉ d) (ajO : upper q = 0)
    (hpos : ∀ x ∈ B, x ≠ q → 0 < upper x) (hcap : d ∩ T = b)
    (hs₀ : c8 (ℝ × ℝ) s₀ b) (hs₁ : IsClosed s₁)
    (hsS : s₀ ⊆ S) (gfb : d ∩ s₀ ⊆ b)
    (hcover : T ⊆ s₀ ∪ s₁) (hinter : s₀ ∩ s₁ ⊆ b)
    (cxe : IsConnected (b \ {q}))
    (aeG : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).1 ∈ b → (C p : E) ∈ s₀)
    (v : E) (hv : A.linear v = 1)
    (N : SimplicialComplex ℝ E) (hN : N.faces.Finite)
    (hB : B = b ∪ N.space) (hdN : d ∩ N.space ⊆ {q})
    (aUI : (s₀ ∩ {x | A x = 0}) \ b ⊆ N.space)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hJR : J.space = R)
    (aFu : R ∩ {x | A x = 0} ⊆ {q})
    (aVp : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (C p : E) ∈ R ↔ (p : E × ℝ).2 = upper (p : E × ℝ).1)
    (hU : IsOpen U) (hdU : d ⊆ U) :
    ∃ (r g : E → ℝ) (p : E), fF r d ∧
      p ∈ d \ b ∧ r p = 2 / 3 ∧
      (∀ x ∈ d, r x ∈ Icc (2 / 3) 1 ∧ (r x = 1 ↔ x ∈ b)) ∧
      (∀ x ∈ d, r x = 2 / 3 ↔ x = p) ∧
      EqOn g r d ∧ (∀ x ∈ N.space, g x = 0) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∃ H : Icc (-ε) ε → E ≃ₜ E,
        (∀ (t : Icc (-ε) ε) (L : SimplicialComplex ℝ E), L.faces.Finite →
          fF (H t : E → E) L.space) ∧
        Qf (fun p : Icc (-ε) ε × E => H p.1 p.2) ∧
        Qf (fun p : Icc (-ε) ε × E => (H p.1).symm p.2) ∧
        (∀ (t : Icc (-ε) ε) (x : E), H t x = x + ((t : ℝ) * g x) • v) ∧
        ∀ t : Icc (-ε) ε,
          (∀ x ∈ R, H t x = x) ∧
          (∀ x ∈ (s₀ ∪ d) ∩ {x | A x < 0}, H t x = x) ∧
          (∀ x, x ∉ U → H t x = x) ∧ (∀ x, β ≤ A x → H t x = x) ∧
          c8 (ℝ × ℝ) (H t '' d) (H t '' b) ∧
          ∀ _ht : 0 < (t : ℝ),
            (∀ x, A x ≤ A (H t x)) ∧
            (H t '' (s₀ ∪ d)) ∩ {x | A x = 0} =
              (((s₀ ∪ d) ∩ {x | A x = 0}) \ d) ∧
            (H t '' d) ∩ {x | A x = (t : ℝ) * (2 / 3)} = {H t p} ∧
            (∀ c : ℝ, c < (t : ℝ) * (2 / 3) ∨ (t : ℝ) < c →
              (H t '' d) ∩ {x | A x = c} = ∅) ∧
            (∀ a : ℝ, a ∈ Ioc (2 / 3) 1 →
              c8 (ℝ × ℝ) ((H t '' d) ∩ {x | A x ≤ (t : ℝ) * a})
                ((H t '' d) ∩ {x | A x = (t : ℝ) * a})) ∧
            (∀ c ∈ Ioo (0 : ℝ) β, (t : ℝ) ≤ c →
              ∃ F : (s₀ ∩ {x | A x = c} : Set E) ≃ₜ
                  ((H t '' (s₀ ∪ d)) ∩ {x | A x = c} : Set E), F.f8 ∧
                ∀ x : ((R ∩ s₀) ∩ {x | A x = c} : Set E),
                  ∃ y : (s₀ ∩ {x | A x = c} : Set E), (y : E) = x ∧ (F y : E) = x) ∧
            ∀ c ∈ Ioo (0 : ℝ) β, c < (t : ℝ) → (∀ x ∈ b, c < upper x) →
              ∃ (f : E → E) (X Y : Set E),
                fF f {x | x ∈ B ∧ c ≤ upper x} ∧
                InjOn f {x | x ∈ B ∧ c ≤ upper x} ∧
                b ⊆ {x | x ∈ B ∧ c ≤ upper x} ∧
                s₀ ∩ {x | A x = c} = (f '' b) ∪ X ∧ Disjoint (f '' b) X ∧
                (H t '' (s₀ ∪ d)) ∩ {x | A x = c} =
                  ((H t '' d) ∩ {x | A x = c}) ∪ Y ∧
                Disjoint ((H t '' d) ∩ {x | A x = c}) Y ∧
                ∃ F : X ≃ₜ Y, F.f8 ∧
                  ∀ x : ((R ∩ s₀) ∩ {x | A x = c} : Set E),
                    ∃ y : X, (y : E) = x ∧ (F y : E) = x := by
  have hbB : b ⊆ B := subset_union_left.trans hB.symm.subset
  have hbN : b ∩ N.space ⊆ {q} := fun _ hx => hdN ⟨hd.1 hx.1, hx.2⟩
  have kH := hs₀.rHM C ju acR hbB hd.1
    A.continuous_of_finiteDimensional.continuousOn aiW gfb q cxe
    (N.adC hN).isClosed hbN aUI
    (fun x hx => hpos x (hbB hx)) aeG
  obtain ⟨Q, hQ, hQs, hdQ, bog, frA⟩ :=
    hs₀.rGk hd A q N hN kH hdN aUI
  have bQP : Disjoint d Q.space := by
    apply disjoint_left.mpr
    intro x hxd hxQ
    have hxq : x = q := hdQ ⟨hxd, hxQ⟩
    exact hqd (hxq ▸ hxd)
  have eWR : Disjoint d R := by
    apply disjoint_left.mpr
    intro x hxd hxR
    have hxq : x = q := aFu ⟨hxR, aiW hxd⟩
    exact hqd (hxq ▸ hxd)
  let V := U ∩ {x | A x < β}
  have hV : IsOpen V := hU.inter (isOpen_lt A.continuous_of_finiteDimensional continuous_const)
  have hdV : d ⊆ V := fun x hx =>
    ⟨hdU hx, by change A x < β; rwa [aiW hx]⟩
  obtain ⟨r, p, hr, hp, hmin, hpmin, bFW, g, _, hgn, hgr,
      hgQ, _, hgV, _, ε, hε, H, ahv, hcont, hinv, oA, hall⟩ :=
    hC.acYL j4 A ju acR hd aiW
      hcap v hv Q hQ bQP J hJ hJR eWR aVp hV hdV
  have hgN (x : E) (hx : x ∈ N.space) : g x = 0 :=
    hgQ x (hQs.symm.subset (Or.inr hx))
  have hgb (x : E) (hx : x ∈ b) : g x = 1 :=
    (hgr (hd.1 hx)).trans ((hmin x (hd.1 hx)).2.mpr hx)
  have hgB (x : E) (hx : x ∈ B) : g x ≤ 1 := by
    rcases hB.subset hx with hxb | hxN
    · rw [hgr (hd.1 hxb), (hmin x (hd.1 hxb)).2.mpr hxb]
    · rw [hgN x hxN]
      norm_num
  have geY (t : Icc (-ε) ε) (x : E) (hx : g x = 0) : H t x = x := by
    rw [oA, hx, mul_zero, zero_smul, add_zero]
  have a16 (t : Icc (-ε) ε) (x : E) (hx : x ∈ Q.space) : H t x = x :=
    geY t x (hgQ x hx)
  have tW (t : Icc (-ε) ε) (x : E) (hx : β ≤ A x) : H t x = x :=
    geY t x (hgV x (fun h => (not_lt_of_ge hx) h.2))
  refine ⟨r, g, p, hr, hp, hpmin, hmin, bFW, hgr, hgN,
    ε, hε, H, ahv, hcont, hinv, oA, fun t => ?_⟩
  obtain ⟨hfix, _, _, e5K, hball, eky, _, ao2⟩ := hall t
  have hneg (x : E) (hx : x ∈ (s₀ ∪ d) ∩ {x | A x < 0}) : H t x = x :=
    a16 t x (bog hx)
  refine ⟨hfix, hneg, fun x hx => geY t x (hgV x (fun h => hx h.1)),
    tW t, hball, fun ht => ?_⟩
  have aD3 (x : E) : A x ≤ A (H t x) := by
    rw [oA, add_comm x]
    change A x ≤ A (((t : ℝ) * g x) • v +ᵥ x)
    rw [A.map_vadd, map_smul, hv]
    change A x ≤ (t : ℝ) * g x * 1 + A x
    simpa only [mul_one] using le_add_of_nonneg_left (mul_nonneg ht.le (hgn x))
  refine ⟨aD3, ?_, (eky ht).2.1, (eky ht).1,
    (eky ht).2.2.2, ?_, ?_⟩
  · have bV4 (x : E) (hx : x ∈ d) : g x = 0 ↔ x = q := by
      rw [hgr hx]
      have hrpos : 0 < r x := (by norm_num : (0 : ℝ) < 2 / 3).trans_le (hmin x hx).1.1
      exact iff_of_false hrpos.ne' (fun hxq => hqd (hxq ▸ hx))
    have hzero := A.rGl
      (S := s₀ ∪ d) subset_union_right aiW q v hv g (fun x _ => hgn x) bV4
      (fun x hx hxA => hgQ x (bog ⟨hx, hxA⟩))
      (fun x hx hxA hxd => hgQ x (frA ⟨⟨hx, hxA⟩, hxd⟩)) ht (H t)
      (fun x _ => oA t x)
    have hempty : d ∩ {q} = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun x hx => hqd ((show x = q from hx.2) ▸ hx.1))
    simpa only [hempty, union_empty] using hzero
  · intro c hc htc
    obtain ⟨L, hL, cjF, hLp⟩ := ao2 c
    obtain ⟨F, hF, hFR⟩ := hC.rJK A ju acR
      aiW hcap aVp hs₀ hs₁ hcover hinter aeG (H t) hfix
      hB hbN ajO hgN ht hc.1 (by simpa only [mul_one] using htc)
      (fun x hx => (hmin x hx).1.2) (fun x hx => (hmin x hx).2.mp)
      hgB e5K J hJ hJR hL cjF
      (fun x => by obtain ⟨p, hbase, hval, _, htop⟩ := hLp x; exact ⟨p, hbase, hval, htop⟩)
    have hsource := i3H hsS abC ⟨hc.1.le, hc.2.le⟩
    have htarget := gZZ (d := d) hsS abC (H t)
      (fun x _ => aD3 x) (fun x hx hxA => hneg x ⟨Or.inl hx, hxA⟩) hfix
      ⟨hc.1, hc.2.le⟩
    let G := (Homeomorph.setCongr hsource.symm).trans
      (F.trans (Homeomorph.setCongr htarget.symm))
    exact ⟨G, hF.setCongr hsource htarget.symm, fun x =>
      ⟨⟨x, x.property.1.2, x.property.2⟩, rfl, hFR x⟩⟩
  · intro c hc hct aZf
    obtain ⟨L, hL, cjF, hLp⟩ := ao2 c
    have hbk : Disjoint b N.space := by
      apply disjoint_left.mpr
      intro x hxb hxN
      exact hqd ((show x = q from hbN ⟨hxb, hxN⟩) ▸ hd.1 hxb)
    have hHb (x : E) (hx : x ∈ b) : A (H t x) = (t : ℝ) := by
      rw [e5K x (hd.1 hx), (hmin x (hd.1 hx)).2.mpr hx, mul_one]
    exact hC.acSf A abC hsS ju acR
      hcap eWR aVp hs₀ hs₁ hcover hinter (fun _ hx => aiW (hd.1 hx))
      aeG (H t) hfix (fun x _ => aD3 x)
      (fun x hx hxA => hneg x ⟨Or.inl hx, hxA⟩)
      hB hbk hgb hgN N hN rfl J hJ hJR ⟨hc.1, hc.2.le⟩ hct aZf hHb hL cjF
      (fun x => by obtain ⟨p, hbase, hval, _, htop⟩ := hLp x; exact ⟨p, hbase, hval, htop⟩)
end Homeomorph
end
section
open Set Geometry
namespace Homeomorph
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem f8.acYN
    {B T d b U R : Set E} {upper : E → ℝ} (j4 : ∀ x ∈ B, 0 ≤ upper x)
    (du3 : fF upper B)
    {C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T}
    (hC : C.f8) (A : E →ᵃ[ℝ] ℝ)
    (ju : ∀ p, A (C p) = (p : E × ℝ).2)
    (acR : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).2 = 0 → (C p : E) = (p : E × ℝ).1)
    (hd : c8 (ℝ × ℝ) d b) (aiW : d ⊆ {x | A x = 0})
    (q : b) (hqB : (q : E) ∈ B) (ajO : upper q = 0)
    (hpos : ∀ x ∈ B, x ≠ q → 0 < upper x)
    (hcap : d ∩ T = b) (v : E) (hv : A.linear v = 1)
    (Q : SimplicialComplex ℝ E) (hQ : Q.faces.Finite)
    (hQd : d ∩ Q.space ⊆ {(q : E)})
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hJR : J.space = R)
    (aFu : R ∩ {x | A x = 0} ⊆ {(q : E)})
    (aVp : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (C p : E) ∈ R ↔ (p : E × ℝ).2 = upper (p : E × ℝ).1)
    (hU : IsOpen U) (hdU : d ⊆ U) :
    ∃ r g : E → ℝ, fF r d ∧
      (∀ x ∈ d, r x ∈ Icc 0 2 ∧ (r x = 0 ↔ x = q)) ∧
      (∃ p ∈ b, r p = 2 ∧ ∀ x ∈ d, r x = 2 ↔ x = p) ∧
      (∀ x ∈ d,
        (0 < r x → x ∈ closure (d ∩ {y | r y < r x})) ∧
          (r x < 2 → x ∈ closure (d ∩ {y | r x < r y}))) ∧
      fF g T ∧ (∀ x, 0 ≤ g x) ∧ EqOn g r d ∧
      (∀ x ∈ Q.space, g x = 0) ∧ (∀ x ∈ R, g x = 0) ∧
      (∀ x, x ∉ U → g x = 0) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∃ H : Icc (-ε) ε → E ≃ₜ E,
        (∀ (t : Icc (-ε) ε) (L : SimplicialComplex ℝ E), L.faces.Finite →
          fF (H t : E → E) L.space) ∧
        Qf (fun p : Icc (-ε) ε × E => H p.1 p.2) ∧
        Qf (fun p : Icc (-ε) ε × E => (H p.1).symm p.2) ∧
        (∀ (t : Icc (-ε) ε) (x : E), H t x = x + ((t : ℝ) * g x) • v) ∧
        ∀ t : Icc (-ε) ε,
          (∀ x ∈ R, H t x = x) ∧
          fF (H t : E → E) d ∧
          fF (H t : E → E) T ∧
          (∀ c : ℝ,
            ∃ L : {x : E | x ∈ B ∧ c ∈ Icc ((t : ℝ) * g x) (upper x)} ≃ₜ
                ((H t '' T) ∩ {x | A x = c} : Set E), L.f8 ∧
              (∀ x : {x : E | x ∈ B ∧ c ∈ Icc ((t : ℝ) * g x) (upper x)},
                (L x : E) ∈ R ↔ upper x = c) ∧
              ∀ x : {x : E | x ∈ B ∧ c ∈ Icc ((t : ℝ) * g x) (upper x)},
                ∃ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
                  (p : E × ℝ).1 = (x : E) ∧ (L x : E) = H t (C p) ∧
                  ((t : ℝ) * g x = c ↔ (p : E × ℝ).2 = 0) ∧
                  (upper x = c ↔ (p : E × ℝ).2 = upper x)) ∧
          ∀ _ht : 0 < (t : ℝ), ∀ a ∈ Ioo (0 : ℝ) 2,
            ∃ L : {x : E | x ∈ B ∧ (t : ℝ) * a ∈ Icc ((t : ℝ) * g x) (upper x)} ≃ₜ
                ((H t '' T) ∩ {x | A x = (t : ℝ) * a} : Set E), L.f8 ∧
              (∀ x ∈ b, a ≤ r x → (t : ℝ) * a < upper x) ∧
              c8 ℝ (b ∩ {x | (t : ℝ) * a ≤ upper x})
                (b ∩ {x | upper x = (t : ℝ) * a}) ∧
              (∀ x : {x : E | x ∈ B ∧ (t : ℝ) * a ∈ Icc ((t : ℝ) * g x) (upper x)},
                (L x : E) ∈ R ↔ upper x = (t : ℝ) * a) ∧
              (∀ x : {x : E | x ∈ B ∧ (t : ℝ) * a ∈ Icc ((t : ℝ) * g x) (upper x)},
                ∃ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
                  (p : E × ℝ).1 = (x : E) ∧ (L x : E) = H t (C p) ∧
                  ((t : ℝ) * g x = (t : ℝ) * a ↔ (p : E × ℝ).2 = 0) ∧
                  (upper x = (t : ℝ) * a ↔ (p : E × ℝ).2 = upper x)) ∧
              ∃ f : E → E, (∀ x, (L x : E) = f x) ∧
                fF f
                  ((b ∩ {x | r x ≤ a}) ∩ {x | (t : ℝ) * a ≤ upper x}) ∧
                c8 ℝ
                  (((H t '' d) ∩ {x | A x = (t : ℝ) * a}) ∪
                    f '' ((b ∩ {x | r x ≤ a}) ∩ {x | (t : ℝ) * a ≤ upper x}))
                  (f '' (b ∩ {x | upper x = (t : ℝ) * a})) ∧
                ((((H t '' d) ∩ {x | A x = (t : ℝ) * a}) ∪
                    f '' ((b ∩ {x | r x ≤ a}) ∩ {x | (t : ℝ) * a ≤ upper x})) ∩ R =
                  f '' (b ∩ {x | upper x = (t : ℝ) * a})) ∧
                (∀ x ∈ b ∩ {x | r x = a}, f x = H t x) ∧
                ∀ x ∈ b ∩ {x | upper x = (t : ℝ) * a},
                  ∃ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
                    (p : E × ℝ).1 = x ∧ (p : E × ℝ).2 = upper x ∧ f x = C p := by
  obtain ⟨r, hr, hmin, hmax, ajv, aQe, fzl, g, hgT, hgn, hgr, hgQ, hgR, hgU, _,
      ε₀, hε₀, H₀, ahv, hc₀, cUH, oA, hall⟩ :=
    hC.acYP
      j4 du3
      A ju acR hd aiW q hqB ajO hpos hcap v hv Q hQ hQd
      J hJ hJR aFu aVp hU hdU
  have hbB : b ⊆ B := by
    intro x hx
    have hxT : x ∈ T := (hcap.symm.subset hx).2
    let p := C.symm ⟨x, hxT⟩
    have hCp : (C p : E) = x := congrArg Subtype.val (C.apply_symm_apply _)
    have hp0 : (p : E × ℝ).2 = 0 :=
      (ju p).symm.trans ((congrArg A hCp).trans (aiW (hd.1 hx)))
    have hpx : (p : E × ℝ).1 = x := (acR p hp0).symm.trans hCp
    exact hpx ▸ p.property.1
  have hone : (1 : ℝ) ∈ Ioo 0 2 := by constructor <;> norm_num
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K₀, hK₀, aw5, _⟩, _⟩, _⟩ := aQe 1 hone
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K₁, hK₁, ehk, _⟩, _⟩, _⟩ := fzl 1 hone
  obtain ⟨K, hK, hKs⟩ := K₀.a8k K₁ hK₀ hK₁
  have hKb : K.space = b := by
    rw [hKs, aw5, ehk]
    ext x
    constructor
    · rintro (hx | hx) <;> exact hx.1
    · intro hx
      rcases le_total (r x) 1 with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hurb : fF upper b := by
    rw [← hKb]
    exact du3.restrict K hK (hKb.subset.trans hbB)
  obtain ⟨δ, hδ, ahw⟩ := hd.acYW hr hurb q
    ((hmin q (hd.1 q.property)).2.mpr rfl) ajO (fun x hx => hpos x (hbB hx))
  let ε := min ε₀ δ
  have hε : 0 < ε := lt_min hε₀ hδ
  have hεle : ε ≤ ε₀ := min_le_left _ _
  let embed : Icc (-ε) ε → Icc (-ε₀) ε₀ := fun t =>
    ⟨t, (neg_le_neg hεle).trans t.property.1, t.property.2.trans hεle⟩
  have aQ8 : Qf embed := continuous_subtype_val.subtype_mk _
  let H : Icc (-ε) ε → E ≃ₜ E := fun t => H₀ (embed t)
  have anh (t : Icc (-ε) ε) (x : E) : H t x = x + ((t : ℝ) * g x) • v :=
    oA (embed t) x
  refine ⟨r, g, hr, hmin, hmax, ajv, hgT, hgn, hgr, hgQ, hgR, hgU, ε, hε, H,
    (fun t => ahv (embed t)),
    hc₀.comp ((aQ8.comp continuous_fst).prodMk continuous_snd),
    cUH.comp ((aQ8.comp continuous_fst).prodMk continuous_snd), anh, fun t => ?_⟩
  obtain ⟨hfix, hHd, hHT, _, eky, _, ao2⟩ := hall (embed t)
  refine ⟨hfix, hHd, hHT, ao2, fun ht a ha => ?_⟩
  have htδ : (t : ℝ) ∈ Ioc 0 δ :=
    ⟨ht, t.property.2.trans (min_le_right _ _)⟩
  obtain ⟨tW, oT⟩ := ahw t htδ a ha
  obtain ⟨L, hL, cjF, hLp⟩ := ao2 ((t : ℝ) * a)
  have bqD (x : E) (hx : x ∈ d) : A (H t x) = (t : ℝ) * r x := by
    rw [anh, hgr hx, add_comm x]
    change A (((t : ℝ) * r x) • v +ᵥ x) = (t : ℝ) * r x
    rw [A.map_vadd, map_smul, hv]
    change (t : ℝ) * r x * 1 + A x = (t : ℝ) * r x
    rw [aiW hx, mul_one, add_zero]
  obtain ⟨f, aeh, hfJ, hball, nW⟩ :=
    hL.acRL A ju acR aiW hcap (H t) ht
      hgr bqD tW (aQe a ha) (fzl a ha) oT
      (eky ht.ne' a ha) hLp
  have hJS : (b ∩ {x | r x ≤ a}) ∩ {x | (t : ℝ) * a ≤ upper x} ⊆
      {x : E | x ∈ B ∧ (t : ℝ) * a ∈ Icc ((t : ℝ) * g x) (upper x)} := by
    intro x hx
    refine ⟨hbB hx.1.1, ?_, hx.2⟩
    rw [hgr (hd.1 hx.1.1)]
    exact mul_le_mul_of_nonneg_left hx.1.2 ht.le
  have kS (x : E)
      (hx : x ∈ (b ∩ {x | r x ≤ a}) ∩ {x | (t : ℝ) * a ≤ upper x}) :
      f x ∈ R ↔ upper x = (t : ℝ) * a := by
    rw [← aeh ⟨x, hJS hx⟩]
    exact cjF _
  refine ⟨L, hL, tW, oT, cjF, hLp, f, aeh, hfJ, hball,
    (H t).acYX aiW (mul_pos ht ha.1)
      hfix tW kS, nW, ?_⟩
  intro x hx
  obtain ⟨_, _, o9⟩ := i4z tW
  obtain ⟨p, aVK, anH, _, jw⟩ := hLp ⟨x, hJS (o9 hx)⟩
  have hptop : (p : E × ℝ).2 = upper x := jw.mp hx.2
  have hpR : (C p : E) ∈ R := (aVp p).mpr (hptop.trans (congrArg upper aVK).symm)
  refine ⟨p, aVK, hptop, ?_⟩
  exact (aeh _).symm.trans (anH.trans (hfix _ hpR))
end Homeomorph
end
section
open Set Geometry
namespace wZ
noncomputable def cFo (L : ℝ) (hL : 0 < L)
    (p : Qe (4 * L) × ℝ) : ℝ × ℝ :=
  let q := aen L hL ((((L / 2 : ℝ) : Qe (4 * L)) + p.1), p.2)
  (q.1 - L / 2, q.2)
theorem niU {L d s t : ℝ}
    (hL : 0 < L) (oT : 4 * d < L) (lP : 6 * d ≤ L)
    (hs : |s| ≤ d) (ht : |t| ≤ d) :
    cFo L hL ((s : Qe (4 * L)), t) = (s, t) := by
  have cQ : 4 * |t| < L :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht (by norm_num)) oT
  have hleft : 2 * |t| ≤ L / 2 + s := by
    linarith [(abs_le.mp hs).1]
  have hright : 2 * |t| ≤ L - (L / 2 + s) := by
    linarith [(abs_le.mp hs).2]
  unfold cFo
  rw [← AddCircle.coe_add, rFH hL cQ hleft hright]
  exact Prod.ext (by dsimp; ring) rfl
theorem rFV {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (oT : 4 * d < L) :
    k7
      (fun p : ℝ × ℝ => cFo L hL ((p.1 : Qe (4 * L)), p.2))
      (univ ×ˢ Ioo (-d) d) := by
  let U : Set (ℝ × ℝ) := univ ×ˢ Ioo (-d) d
  let A : (ℝ × ℝ) ≃ᴬ[ℝ] (ℝ × ℝ) :=
    ContinuousAffineEquiv.constVAdd ℝ (ℝ × ℝ) (L / 2, 0)
  let B : (ℝ × ℝ) ≃ᴬ[ℝ] (ℝ × ℝ) :=
    ContinuousAffineEquiv.constVAdd ℝ (ℝ × ℝ) (-(L / 2), 0)
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hA := adV A.toContinuousAffineMap hU
  have hcomp := (gce hL hd oT).comp hA
  have hsource : U ⊆ U ∩ A ⁻¹' U := by
    intro p hp
    refine ⟨hp, mem_univ _, ?_⟩
    change 0 + p.2 ∈ Ioo (-d) d
    simpa only [zero_add] using hp.2
  have hcomp' := hcomp.mono hU hsource
  have hB := adV B.toContinuousAffineMap isOpen_univ
  have hfinal := (hB.comp hcomp').mono hU (fun p hp => ⟨hp, mem_univ _⟩)
  apply hfinal.congr
  intro p _
  change (-(L / 2) +
      (aen L hL ((((L / 2 + p.1 : ℝ) : Qe (4 * L))), 0 + p.2)).1,
      0 + (aen L hL ((((L / 2 + p.1 : ℝ) : Qe (4 * L))), 0 + p.2)).2) = _
  simp only [AddCircle.coe_add, zero_add, add_zero, cFo,
    sub_eq_add_neg, add_comm]
end wZ
end
section
open Set Geometry
namespace Set
local notation "P2" => (ℝ × ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem c8.aaZn
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {A a D d rE : Set E}
    (hA : c8 P2 A a) (hD : c8 P2 D d)
    (hcover : D ∪ rE = A) (nZ : D ∩ rE = d)
    (ha : a ⊆ rE) (hdis : Disjoint a D) :
    ∃ C : Set (E × ℝ),
      C = ((a ×ˢ I) ∪ (A ×ˢ ({0, 1} : Set ℝ))) \
        ((A ×ˢ {(1 : ℝ)}) \ (a ×ˢ {(1 : ℝ)})) ∧
      c8 P2 C (a ×ˢ {(1 : ℝ)}) ∧
      c8 P2 (D ×ˢ {(1 : ℝ)}) (d ×ˢ {(1 : ℝ)}) ∧
      c8 P3 (A ×ˢ I)
        ((rE ×ˢ {(1 : ℝ)}) ∪ (C ∪ (D ×ˢ {(1 : ℝ)}))) ∧
      C ∩ (rE ×ˢ {(1 : ℝ)}) = a ×ˢ {(1 : ℝ)} ∧
      (D ×ˢ {(1 : ℝ)}) ∩ (rE ×ˢ {(1 : ℝ)}) = d ×ˢ {(1 : ℝ)} ∧
      Disjoint (D ×ˢ {(1 : ℝ)}) C := by
  let S := (a ×ˢ I) ∪ (A ×ˢ ({0, 1} : Set ℝ))
  let C := S \ ((A ×ˢ {(1 : ℝ)}) \ (a ×ˢ {(1 : ℝ)}))
  have hprod : c8 P3 (A ×ˢ I) S :=
    hA.prod (aa2 (by norm_num : (0 : ℝ) < 1))
  have htop : A ×ˢ {(1 : ℝ)} ⊆ S := by
    rintro z ⟨hzA,hz1⟩
    exact Or.inr ⟨hzA,Or.inr hz1⟩
  obtain ⟨x,hx,_⟩ := hA.sdiff_nonempty
  have hout : (S \ (A ×ˢ {(1 : ℝ)})).Nonempty := by
    refine ⟨(x,0),Or.inr ⟨hx,Or.inl rfl⟩,?_⟩
    norm_num
  have hC : c8 P2 C (a ×ˢ {(1 : ℝ)}) :=
    hprod.cc1 (by simp [Module.finrank_prod])
      (hA.prod_singleton 1) htop hout
  have hDA : D ⊆ A := subset_union_left.trans hcover.subset
  have kgQ : rE ⊆ A := subset_union_right.trans hcover.subset
  have eWy (z : E × ℝ) (hz1 : z.2 = 1) (hzA : z.1 ∈ A) :
      z ∈ C ↔ z.1 ∈ a := by
    constructor
    · intro hz
      by_contra hza
      exact hz.2 ⟨⟨hzA,hz1⟩,fun h => hza h.1⟩
    · intro hza
      exact ⟨htop ⟨hzA,hz1⟩,fun h => h.2 ⟨hza,hz1⟩⟩
  have hbound : (rE ×ˢ {(1 : ℝ)}) ∪ (C ∪ (D ×ˢ {(1 : ℝ)})) = S := by
    apply Subset.antisymm
    · rintro z (hz | hz | hz)
      · exact htop ⟨kgQ hz.1,hz.2⟩
      · exact hz.1
      · exact htop ⟨hDA hz.1,hz.2⟩
    · intro z hz
      by_cases hzC : z ∈ C
      · exact Or.inr (Or.inl hzC)
      have mOa : z ∈ A ×ˢ {(1 : ℝ)} := by
        by_contra hn
        exact hzC ⟨hz,fun h => hn h.1⟩
      rcases hcover.symm.subset mOa.1 with hD | sW
      · exact Or.inr (Or.inr ⟨hD,mOa.2⟩)
      · exact Or.inl ⟨sW,mOa.2⟩
  refine ⟨C,rfl,hC,hD.prod_singleton 1,hbound.symm ▸ hprod,?_,?_,?_⟩
  · ext z
    constructor
    · intro hz
      exact ⟨(eWy z hz.2.2 (kgQ hz.2.1)).mp hz.1,hz.2.2⟩
    · intro hz
      exact ⟨(eWy z hz.2 (hA.1 hz.1)).mpr hz.1,ha hz.1,hz.2⟩
  · ext z
    constructor
    · exact fun hz => ⟨nZ.subset ⟨hz.1.1,hz.2.1⟩,hz.1.2⟩
    · exact fun hz => ⟨⟨(nZ.symm.subset hz.1).1,hz.2⟩,
        (nZ.symm.subset hz.1).2,hz.2⟩
  · apply disjoint_left.mpr
    intro z hzD hzC
    exact disjoint_left.mp hdis ((eWy z hzD.2 (hDA hzD.1)).mp hzC) hzD.1
end Set
end
section
open Set Filter Geometry
open scoped Topology
namespace Geometry.SimplicialComplex
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem aayG
    (K L : SimplicialComplex ℝ C3) (hK : K.faces.Finite) (hLK : L ≤ K)
    (hbound : ∀ a ∈ L.faces, a.card ≤ 3)
    (hp : (0 : C3) ∈ L.vertices) (hint : (0 : C3) ∈ interior K.space)
    {d rim : Set C3} (hd : c8 (Fin 2 → ℝ) d rim)
    (hdL : d ⊆ L.space) (hpd : (0 : C3) ∈ d \ rim)
    (hopen : IsOpen ((Subtype.val : L.space → C3) ⁻¹' (d \ rim)))
    {u v : C3} (hu : u ≠ 0) (hv : v ≠ 0)
    (hinter : segment ℝ 0 u ∩ segment ℝ 0 v ⊆ {0})
    (hlocal : ∀ᶠ x in 𝓝 (0 : C3),
      x ∈ L.space ∩ {x | x.2 = 0} ↔ x ∈ segment ℝ 0 u ∪ segment ℝ 0 v)
    (hneg : (0 : C3) ∈ closure (L.space ∩ {x | x.2 < 0}))
    (hpos : (0 : C3) ∈ closure (L.space ∩ {x | 0 < x.2}))
    {O : Set C3} (hO : IsOpen O) (hpO : (0 : C3) ∈ O) :
    ∃ H : Qb C3 C3,
      (0 : C3) ∈ H.source ∧ H.source ⊆ O ∧ H 0 = 0 ∧
      H ∈ jz C3 ∧
      (∀ x ∈ H.source, x ∈ L.space ↔ (H x).2 = 0) ∧
      (∀ x ∈ H.source, x.2 = 0 ↔ (H x).1.1 = 0) ∧
      ∀ x ∈ H.source, 0 ≤ x.2 ↔ 0 ≤ (H x).1.1 := by
  classical
  have hL : L.faces.Finite := hK.subset hLK
  have hpK : (0 : C3) ∈ K.vertices := hLK hp
  let A : C3 →ᵃ[ℝ] ℝ := (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap
  obtain ⟨n, P, hPi, hP, hPs, hcount, _, _, _, _, hn, mo⟩ :=
    L.qP7 hL hbound hp hd hdL hpd hopen
      A hu hv hinter hlocal hneg hpos
  have ace : (L.link 0) ≤ K.link 0 :=
    fun a ha => ⟨hLK ha.1, ha.2.1, hLK ha.2.2⟩
  obtain ⟨a, b, hab, hzero⟩ := Set.ncard_eq_two.mp hcount
  have hPK : P.boundary ℝ ⊆ (K.link 0).space :=
    hPs.subset.trans (zV ace)
  have hPn : ∃ x ∈ P.boundary ℝ, x.2 < 0 := by
    obtain ⟨x, hx, hn⟩ := hn
    exact ⟨x, hPs.symm.subset ((L.link 0).vertices_subset_space hx), hn⟩
  have hPp : ∃ x ∈ P.boundary ℝ, 0 < x.2 := by
    obtain ⟨x, hx, hn⟩ := mo
    exact ⟨x, hPs.symm.subset ((L.link 0).vertices_subset_space hx), hn⟩
  have haP : a ∈ P.boundary ℝ := hPs.symm.subset (hzero.symm.subset (by simp)).1
  obtain ⟨C, g, F, _, _, _, _, hF, _, hFg, hg0, _, _, _, avB, bxp, e06⟩ :=
    PoincareMT.aY.dO.mHJ K hK hpK hint P hP hPi hPK hab
      (by simpa [hPs, A] using hzero) hPn hPp
  have hcone : (L.jZ 0).space = convexJoin ℝ {0} (P.boundary ℝ) := by
    apply Subset.antisymm
    · intro x hx
      by_cases hx0 : x = 0
      · exact (aTU _ _).mpr
          ⟨a, haP, 0, by simp, by simpa only [zero_smul] using hx0⟩
      · obtain ⟨z, hz, r, hr, hxr⟩ := dts hx hx0
        exact (aTU _ _).mpr
          ⟨z, hPs.symm.subset hz, r, ⟨hr.1.le, hr.2⟩, hxr⟩
    · intro x hx
      obtain ⟨z, hz, r, hr, rfl⟩ := (aTU _ _).mp hx
      exact L.kdP
        (zV (L.c4x 0) (hPs.subset hz)) hr
  obtain ⟨δ, hδ, aay8⟩ := L.b3e hL hp
  obtain ⟨η, hη, c2b⟩ := K.b3e hK hpK
  have dXS : (0 : C3) ∈ interior (K.jZ 0).space := by
    apply interior_maximal
      (show interior K.space ∩ Metric.ball 0 η ⊆ (K.jZ 0).space from
        fun _ hx => c2b ⟨interior_subset hx.1, hx.2⟩)
      (isOpen_interior.inter Metric.isOpen_ball)
    exact ⟨hint, Metric.mem_ball_self hη⟩
  obtain ⟨B, hBs, _, hB, aVs, _, _, hBF, _⟩ := hF.ftn rfl
  let U := O ∩ Metric.ball (0 : C3) δ
  have hU : IsOpen U := hO.inter Metric.isOpen_ball
  let H := B.restrOpen U hU
  have b6E : H.source = B.source ∩ U := rfl
  have afyd (x : C3) : H x = B x := rfl
  have oL (x : C3) (hx : x ∈ H.source) : x ∈ L.space ↔
      x ∈ convexJoin ℝ {0} (P.boundary ℝ) := by
    rw [← hcone]
    exact ⟨fun h => aay8 ⟨h, hx.2.2⟩,
      fun h => zV (show L.jZ 0 ≤ L from fun _ hs => hs.1) h⟩
  have hval (x : C3) (hx : x ∈ H.source) :
      H x = (F ⟨x, interior_subset (hBs.subset hx.1)⟩ : C3) :=
    hBF ⟨x, interior_subset (hBs.subset hx.1)⟩
  refine ⟨H, ⟨hBs.symm.subset dXS, hpO, Metric.mem_ball_self hδ⟩,
    fun _ hx => hx.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · change B 0 = 0
    rw [hBF ⟨0, interior_subset dXS⟩, hFg, hg0]
  · exact ⟨hB.mono H.open_source inter_subset_left,
      aVs.mono H.open_target inter_subset_left⟩
  · intro x hx
    rw [hval x hx]
    exact (oL x hx).trans (e06 ⟨x, interior_subset (hBs.subset hx.1)⟩)
  · intro x hx
    rw [hval x hx]
    exact avB ⟨x, interior_subset (hBs.subset hx.1)⟩
  · intro x hx
    rw [hval x hx]
    exact bxp ⟨x, interior_subset (hBs.subset hx.1)⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
local notation "V3" => (Fin 3 → ℝ)
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
  {K L : SimplicialComplex ℝ E} [Fintype K.faces] [Fintype L.faces] {p : E}
theorem cD2.qMY (H : cD2 K L p) :
    c8 (ℝ × ℝ) ((K.m6 {p}).link p).space
        (((K.m6 {p}).link p).space ∩ (L.m6 {p}).space) ∧
      c8 (ℝ × ℝ) (L.m6 {p}).space
        (((K.m6 {p}).link p).space ∩ (L.m6 {p}).space) := by
  classical
  let N := K.m6 {p}
  let B := (N.link p).space
  let W := (L.m6 {p}).space
  let U := frontier H.body ∩ {x | 0 ≤ H.height x}
  let Z := H.body ∩ {x | H.height x = 0}
  obtain ⟨J, hJ, hJC⟩ := H.polyhedral
  obtain ⟨hU, hZ⟩ := J.aapw
    hJ H.compact H.convex H.center hJC H.height H.normal H.normalized
    (F := ℝ × ℝ) (by simp [Module.finrank_prod])
  have hBN : B ⊆ N.space := fun _ hx => H.ball.1 (Or.inl hx)
  have hWN : W ⊆ N.space := fun _ hx => H.ball.1 (Or.inr hx)
  have hUT : U ⊆ H.body ∩ {x | 0 ≤ H.height x} :=
    fun _ hx => ⟨H.compact.isClosed.frontier_subset hx.1, hx.2⟩
  have hZT : Z ⊆ H.body ∩ {x | 0 ≤ H.height x} :=
    fun _ hx => ⟨hx.1, hx.2.ge⟩
  have fnz (x : N.space) : (x : E) ∈ B ↔ (H.chart x : V3) ∈ U := by
    exact (H.link x).trans (and_iff_left (H.chart x).property.2).symm
  have qMZ (x : N.space) : (x : E) ∈ W ↔ (H.chart x : V3) ∈ Z := by
    constructor
    · intro hx
      exact ⟨(H.chart x).property.1, (H.boundary x).mpr hx⟩
    · intro hx
      exact (H.boundary x).mp hx.2
  let GB := H.chart.aqz hBN hUT fnz
  let GW := H.chart.aqz hWN hZT qMZ
  have hGB : GB.f8 := H.afd.aqz hBN hUT fnz
    (N.link p) (bGT (K.cwl {p}) p) rfl
  have hGW : GW.f8 := H.afd.aqz hWN hZT qMZ
    (L.m6 {p}) (L.cwl {p}) rfl
  constructor
  · apply hU.bnm inter_subset_left GB hGB
    intro x
    change ((x : E) ∈ B ∧ (x : E) ∈ W) ↔
      (H.chart ⟨x, hBN x.property⟩ : V3) ∈ frontier H.body ∧
        H.height (H.chart ⟨x, hBN x.property⟩ : V3) = 0
    rw [and_iff_right x.property,
      and_iff_right ((H.link ⟨x, hBN x.property⟩).mp x.property)]
    exact (H.boundary ⟨x, hBN x.property⟩).symm
  · apply hZ.bnm inter_subset_right GW hGW
    intro x
    change ((x : E) ∈ B ∧ (x : E) ∈ W) ↔
      (H.chart ⟨x, hWN x.property⟩ : V3) ∈ frontier H.body ∧
        H.height (H.chart ⟨x, hWN x.property⟩ : V3) = 0
    rw [and_iff_left x.property,
      and_iff_left ((H.boundary ⟨x, hWN x.property⟩).mpr x.property)]
    exact H.link ⟨x, hWN x.property⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry Filter Module
open scoped Topology
namespace Geometry.SimplicialComplex
local notation "V3" => (Fin 3 → ℝ)
theorem aaoG
    (J P T : SimplicialComplex ℝ V3)
    (hJ : J.faces.Finite) (hP : P.faces.Finite) (hT : T.faces.Finite)
    (hcv : Convex ℝ J.space) (hPJ : P.space ⊆ J.space)
    (hcard : ∀ s ∈ P.faces, s.card ≤ 3)
    (aeu : Disjoint P.space T.vertices)
    (alO : ∀ a ∈ T.faces, a.card = 2 →
      (P.space ∩ convexHull ℝ (a : Set V3)).Finite)
    {t : Finset V3} (ht : t ∈ T.faces) (ht3 : t.card = 3)
    (htJ : convexHull ℝ (t : Set V3) ⊆ interior J.space)
    {Z : Set V3} (hZ : IsClosed Z) (cW : frontier J.space ⊆ Z)
    {Ω : Set V3} (hΩ : IsOpen Ω)
    (hZΩ : P.space ∩ Z ∩ convexHull ℝ (t : Set V3) ⊆ Ω)
    (height : V3 →ᵃ[ℝ] ℝ)
    (ju : ∀ x, height x = 0 ↔ x ∈ affineSpan ℝ (t : Set V3))
    (hlocal : ∀ x ∈ P.space ∩ Z ∩ convexHull ℝ (t : Set V3),
      ∃ U : Set V3, IsOpen U ∧ x ∈ U ∧
        ∃ Q : Finset (AffineSubspace ℝ V3),
          (∀ L ∈ Q, finrank ℝ L.direction ≤ 1) ∧
          ∀ y ∈ P.space ∩ convexHull ℝ (t : Set V3) ∩ U, ∃ L ∈ Q, y ∈ L)
    (a5d : ∀ w ∈ P.space, w ∈ interior J.space →
      ∃ d rim : Set V3, c8 (Fin 2 → ℝ) d rim ∧ d ⊆ P.space ∧
        w ∈ d \ rim ∧ IsOpen ((Subtype.val : P.space → V3) ⁻¹' (d \ rim)))
    (l7 : ∀ w ∈ (P.space ∩ intrinsicInterior ℝ (convexHull ℝ (t : Set V3))) ∩ Ω,
      (∃ u v : V3, u ≠ w ∧ v ≠ w ∧ segment ℝ w u ∩ segment ℝ w v ⊆ {w} ∧
        ∀ᶠ x in 𝓝 w, x ∈ P.space ∩ {x | height x = 0} ↔
          x ∈ segment ℝ w u ∪ segment ℝ w v) ∧
      w ∈ closure (P.space ∩ {x | height x < 0}) ∧
      w ∈ closure (P.space ∩ {x | 0 < height x}))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (P₀ : SimplicialComplex ℝ V3) (H : aCl J.space P₀.space ε)
      (A G : SimplicialComplex ℝ V3) (W : Set V3),
      P₀.faces.Finite ∧ P₀.space ⊆ P.space ∧
      A.faces.Finite ∧ A.space = H.map 1 '' P.space ∧
      (∀ a ∈ A.faces, a.card ≤ 3) ∧
      G.faces.Finite ∧ G.space = A.space ∩ convexHull ℝ (t : Set V3) ∧
      (∀ a ∈ G.faces, a.card ≤ 2) ∧
      IsOpen W ∧ Z ⊆ W ∧
      (∀ τ, EqOn (H.map τ) id W) ∧
      (∀ τ, H.map τ '' P.space ∩ W = P.space ∩ W) ∧
      Disjoint A.space T.vertices ∧
      (∀ a ∈ T.faces, a.card ≤ 2 →
        (A.space ∩ convexHull ℝ (a : Set V3)).Finite) ∧
      (∀ a ∈ A.faces,
        convexHull ℝ (a : Set V3) ⊆ P₀.space ∨
          affineSpan ℝ ((a : Set V3) ∪ (t : Set V3)) = ⊤ ∨
            Disjoint (intrinsicInterior ℝ (convexHull ℝ (a : Set V3)))
              (convexHull ℝ (t : Set V3))) ∧
      (∀ w (hwG : w ∈ G.vertices),
        w ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set V3)) →
          (G.lJ.pZ.neighborSet ⟨w, hwG⟩).ncard = 2) ∧
      ∀ w ∈ A.space ∩ intrinsicInterior ℝ (convexHull ℝ (t : Set V3)),
        w ∈ closure (A.space ∩ {x | height x < 0}) ∧
          w ∈ closure (A.space ∩ {x | 0 < height x}) := by
  classical
  obtain ⟨P₀, K, K₀, H, A, G, W, hP₀, aGq, kca,
      hK, hKs, ciH, brl, aw5, _, hHK, hsign,
      hA, hAs, hAc, hG, hGs, hGc, hW, hZW, nT, acP, hAv, hAe, hpos⟩ :=
    aaoH (by simp) J P T hJ hP hT hcv hPJ
      hcard aeu alO ht ht3.le hZ cW hΩ hZΩ height hlocal hε
  have hAK : A.space = H.map 1 '' K.space := by rw [hKs]; exact hAs
  have qMG : ∀ w ∈ K.space, w ∈ interior J.space →
      ∃ d rim : Set V3, c8 (Fin 2 → ℝ) d rim ∧ d ⊆ K.space ∧
        w ∈ d \ rim ∧ IsOpen ((Subtype.val : K.space → V3) ⁻¹' (d \ rim)) := by
    intro w hw hwJ
    obtain ⟨d, rim, hd, hdP, hwd, hopen⟩ := a5d w (hKs.subset hw) hwJ
    refine ⟨d, rim, hd, hdP.trans hKs.symm.subset, hwd, ?_⟩
    obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp hopen
    apply isOpen_induced_iff.mpr
    refine ⟨U, hU, ?_⟩
    ext x
    exact Set.ext_iff.mp hUeq ⟨x, hKs.subset x.property⟩
  have aaoI : ∀ w ∈ A.space, w ∈ interior J.space →
      ∃ d rim : Set V3, c8 (Fin 2 → ℝ) d rim ∧ d ⊆ A.space ∧
        w ∈ d \ rim ∧ IsOpen ((Subtype.val : A.space → V3) ⁻¹' (d \ rim)) := by
    intro w hw hwJ
    have aaoJ : (H.map 1).symm w ∈ K.space := by
      obtain ⟨x, hx, rfl⟩ := hAK.subset hw
      simpa only [Homeomorph.symm_apply_apply] using hx
    have aaoK : (H.map 1).symm w ∈ interior J.space := by
      by_contra hn
      have hfix := H.outside 1 ((H.map 1).symm w) hn
      rw [(H.map 1).apply_symm_apply] at hfix
      exact hn (hfix ▸ hwJ)
    obtain ⟨d, rim, hd, hdK, hpd, hopen⟩ := qMG _ aaoJ aaoK
    obtain ⟨d', aWJ, hd', hd'A, hwd', hopen'⟩ :=
      K.qMH A hK (H.map 1) hHK hAK hd hdK hpd hopen
    exact ⟨d', aWJ, hd', hd'A, by simpa only [Homeomorph.apply_symm_apply] using hwd', hopen'⟩
  refine ⟨P₀, H, A, G, W, hP₀, aGq, hA, hAs, hAc, hG, hGs, hGc,
    hW, hZW, nT, acP, hAv, hAe, hpos, ?_, ?_⟩
  · intro w hwG hwt
    have hwJ : w ∈ interior J.space := htJ (intrinsicInterior_subset hwt)
    by_cases hw₀ : w ∈ P₀.space
    · have hwP : w ∈ P.space := aGq hw₀
      have hwΩ : w ∈ Ω := kca ⟨hw₀, intrinsicInterior_subset hwt⟩
      obtain ⟨⟨u, v, hu, hv, hinter, adi⟩, hneg, mo⟩ :=
        l7 w ⟨⟨hwP, hwt⟩, hwΩ⟩
      obtain ⟨d, rim, hd, hdK, hwd, hopen⟩ := qMG w (hKs.symm.subset hwP) hwJ
      have htarget : ∀ᶠ x in 𝓝 w, x ∈ convexHull ℝ (t : Set V3) ↔ height x = 0 := by
        filter_upwards [Set.fsL hwt] with x hx
        rw [affineSpan_convexHull] at hx
        exact hx.trans (ju x).symm
      have clx : ∀ᶠ x in 𝓝 w,
          x ∈ G.space ↔ x ∈ H.map 1 '' K.space ∩ {x | height x = 0} := by
        filter_upwards [htarget] with x hx
        rw [hGs, hAK, mem_inter_iff, hx]
        rfl
      apply K.aaoN K₀ G
        hK ciH brl hG hGc (aw5.symm.subset hw₀) hwG hd hdK hwd hopen
        height hu hv hinter (by simpa only [hKs] using adi)
        (by simpa only [hKs] using hneg) (by simpa only [hKs] using mo)
        (H.map 1) hHK (fun x hx => H.a4Q 1 x (aw5.subset hx))
        (fun x hx => (hsign 1 x hx).2) (fun x hx => (hsign 1 x hx).1) clx
    · exact A.aaoO J T G hA hAc
        aaoI ht ht3 hG hGs hGc hpos hwG hwJ hw₀ hwt
  · rintro w ⟨hwA, hwt⟩
    have ara : height w = 0 :=
      (ju w).mpr (convexHull_subset_affineSpan _ (intrinsicInterior_subset hwt))
    by_cases hw₀ : w ∈ P₀.space
    · have hwP : w ∈ P.space := aGq hw₀
      have hwΩ : w ∈ Ω := kca ⟨hw₀, intrinsicInterior_subset hwt⟩
      have ajv := (l7 w ⟨⟨hwP, hwt⟩, hwΩ⟩).2
      have hfw : H.map 1 w = w := H.a4Q 1 w hw₀
      have hnew := hHK.aaoP hK height height
        (fun x hx => (hsign 1 x hx).2) (fun x hx => (hsign 1 x hx).1)
        (by simpa only [hKs] using ajv) (by rw [hfw]; exact ara)
      simpa only [hfw, ← hAK] using hnew
    · obtain ⟨a, ha, hwa⟩ := A.aYl hA hwA
      have hspan : affineSpan ℝ ((a : Set V3) ∪ (t : Set V3)) = ⊤ := by
        rcases hpos a ha with auI | hspan | hdisjoint
        · exact False.elim (hw₀ (auI (intrinsicInterior_subset hwa)))
        · exact hspan
        · exact False.elim (disjoint_left.mp hdisjoint hwa (intrinsicInterior_subset hwt))
      let V := affineSpan ℝ (t : Set V3)
      have ds6 : finrank ℝ V.direction = 2 := T.bzb ht ht3
      have eBA : V ≠ ⊤ := by
        intro heq
        rw [heq, AffineSubspace.direction_top, finrank_top] at ds6
        norm_num at ds6
      have hne : ∃ v ∈ a, height v ≠ 0 :=
        V.kcb eBA height ju
          (subset_affineSpan ℝ _) hspan
      have ajv := Set.qMI
        a height hwa ara hne
      exact ⟨closure_mono (inter_subset_inter_left _ (A.convexHull_subset_space ha)) ajv.1,
        closure_mono (inter_subset_inter_left _ (A.convexHull_subset_space ha)) ajv.2⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
private theorem qSG
    {c : P2 → P2} (hc : fF c source) (hci : InjOn c source) :
    c (1/2,0) ∈ interior (c '' source) := by
  have aa9 : c8 P2 source bKc :=
    (aa2 (show (0:ℝ)<1 by norm_num)).prod
      (aa2 (show (-1:ℝ)<1 by norm_num))
  have hpair := aa9.image hc hci
  rw [hpair.aYn rfl]
  refine ⟨⟨(1/2,0),by norm_num [source],rfl⟩,?_⟩
  rintro ⟨p,hp,a5m⟩
  have hpx := hci (aa9.1 hp) (by norm_num [source]) a5m
  rw [hpx] at hp
  norm_num [bKc] at hp
private theorem aaFm
    {A Q : Set P2} (hA : c8 P2 A Q) (c : P2 → P2)
    (hc : fF c source) (hci : InjOn c source)
    (hcenter : c '' arm 0 ⊆ Q) : ¬c '' source ⊆ A := by
  intro hsub
  have hx := interior_mono hsub (qSG hc hci)
  have hq := hcenter (mem_image_of_mem c (by norm_num [arm] : ((1/2,0):P2)∈arm 0))
  rw [hA.aYn rfl] at hx
  exact hx.2 hq
private theorem aaFn
    {A B Q : Set P2} (hA : c8 P2 A Q) (c : P2 → P2)
    (hc : fF c source) (hci : InjOn c source)
    (hinter : A ∩ B = c '' arm 0) (hcenter : c '' arm 0 ⊆ Q) :
    ¬c '' source ⊆ B := by
  intro hsub
  have hx := qSG hc hci
  have hq := hcenter (mem_image_of_mem c (by norm_num [arm] : ((1/2,0):P2)∈arm 0))
  have hcl : c (1/2,0) ∈ closure (interior A) :=
    (hA.bJ9 rfl).superset (hA.1 hq)
  obtain ⟨z,hzU,hzA⟩ := mem_closure_iff.mp hcl _ isOpen_interior hx
  have hzq := hcenter (hinter.subset ⟨interior_subset hzA,hsub (interior_subset hzU)⟩)
  exact (hA.aYn rfl).subset hzA |>.2 hzq
theorem aaFo
    {A B QA : Set P2}
    (hA : c8 P2 A QA) (hB : IsClosed B)
    (c : P2 → P2) (apZ : fF c source) (hci : InjOn c source)
    (dtA : c '' source ⊆ A ∪ B) (hinter : A ∩ B = c '' arm 0)
    (eda : c '' arm 0 ⊆ QA) :
    (c '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0) ⊆ A ∧
      c '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ⊆ B) ∨
    (c '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0) ⊆ B ∧
      c '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ⊆ A) := by
  let L := Icc (0 : ℝ) 1 ×ˢ Ico (-1 : ℝ) 0
  let U := Icc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1
  have hLS : L ⊆ source := fun _ hx => ⟨hx.1, hx.2.1, le_trans hx.2.2.le (by norm_num)⟩
  have hUS : U ⊆ source := fun _ hx => ⟨hx.1, le_trans (by norm_num) hx.2.1.le, hx.2.2⟩
  have cVl : arm 0 ⊆ source := by
    rintro x ⟨hx, hx0⟩
    exact ⟨hx, by change x.2 = 0 at hx0; rw [hx0]; norm_num⟩
  have mJb : Disjoint (c '' L) (c '' arm 0) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    have hxy := hci (cVl hy) (hLS hx) heq
    have hx0 : x.2 = 0 := hxy ▸ hy.2
    exact (ne_of_lt hx.2.2) hx0
  have eeC : Disjoint (c '' U) (c '' arm 0) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    have hxy := hci (cVl hy) (hUS hx) heq
    have hx0 : x.2 = 0 := hxy ▸ hy.2
    exact (ne_of_gt hx.2.1) hx0
  have efw := bUP
    (((convex_Icc (0 : ℝ) 1).prod (convex_Ico (-1 : ℝ) 0)).isPreconnected.image
      c (apZ.continuousOn.mono hLS)) hA.isCompact.isClosed hB
      ((image_mono hLS).trans dtA) hinter mJb
  have iOG := bUP
    (((convex_Icc (0 : ℝ) 1).prod (convex_Ioc (0 : ℝ) 1)).isPreconnected.image
      c (apZ.continuousOn.mono hUS)) hA.isCompact.isClosed hB
      ((image_mono hUS).trans dtA) hinter eeC
  have oL {T : Set P2} (hL : c '' L ⊆ T) (hU : c '' U ⊆ T)
      (hC : c '' arm 0 ⊆ T) : c '' source ⊆ T := by
    rintro z ⟨x, hx, rfl⟩
    rcases lt_trichotomy x.2 0 with hneg | hzero | hpos
    · exact hL ⟨x, ⟨hx.1, hx.2.1, hneg⟩, rfl⟩
    · exact hC ⟨x, ⟨hx.1, hzero⟩, rfl⟩
    · exact hU ⟨x, ⟨hx.1, hpos, hx.2.2⟩, rfl⟩
  have cok {T : Set P2} (hL : c '' L ⊆ T) (hC : c '' arm 0 ⊆ T) :
      c '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0) ⊆ T := by
    rintro z ⟨x, hx, rfl⟩
    rcases hx.2.2.eq_or_lt with hzero | hneg
    · exact hC ⟨x, ⟨hx.1, hzero⟩, rfl⟩
    · exact hL ⟨x, ⟨hx.1, hx.2.1, hneg⟩, rfl⟩
  have dVP {T : Set P2} (hU : c '' U ⊆ T) (hC : c '' arm 0 ⊆ T) :
      c '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ⊆ T := by
    rintro z ⟨x, hx, rfl⟩
    rcases hx.2.1.eq_or_lt with hzero | hpos
    · exact hC ⟨x, ⟨hx.1, hzero.symm⟩, rfl⟩
    · exact hU ⟨x, ⟨hx.1, hpos, hx.2.2⟩, rfl⟩
  have hCA := eda.trans hA.1
  have hCB : c '' arm 0 ⊆ B := hinter.symm.subset.trans inter_subset_right
  rcases efw with hLA | hLB <;> rcases iOG with hUA | hUB
  · exact False.elim (aaFm hA c apZ hci
      eda (oL hLA hUA hCA))
  · exact Or.inl ⟨cok hLA hCA, dVP hUB hCB⟩
  · exact Or.inr ⟨cok hLB hCB, dVP hUA hCA⟩
  · exact False.elim (aaFn hA c apZ hci
      hinter eda (oL hLB hUB hCB))
end PoincareMT.aY.dO.aef
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
private theorem aaBD
    (P : SimplicialComplex ℝ V3) (hP : P.faces.Finite)
    (A : V3 →ᵃ[ℝ] ℝ) (hreg : ∀ v ∈ P.vertices, A v ≠ 0)
    {s : Finset V3} (hs : s ∈ P.faces) (hs2 : s.card = 2)
    {x : V3} (hx : x ∈ convexHull ℝ (s : Set V3)) (hAx : A x = 0) :
    x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set V3)) := by
  obtain ⟨t,ht,hxt⟩ := P.aYl hP
    (P.convexHull_subset_space hs hx)
  have hts := P.aIr ht hs hxt hx
  have htpos := Finset.card_pos.mpr (P.nonempty_of_mem_faces ht)
  have a0p := Finset.card_le_card hts
  have htne : t.card ≠ 1 := by
    intro ht1
    obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp ht1
    have hxv : x = v := by
      simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using
        intrinsicInterior_subset hxt
    exact hreg v ht (hxv ▸ hAx)
  have hteq : t = s := Finset.eq_of_subset_of_card_le hts (by omega)
  exact hteq ▸ hxt
private theorem aaBE
    (P : SimplicialComplex ℝ V3) (hP : P.faces.Finite)
    (A : V3 →ᵃ[ℝ] ℝ) (hreg : ∀ v ∈ P.vertices, A v ≠ 0)
    (hbound : ∀ s ∈ P.faces, s.card ≤ 3)
    (k9 : ∀ s ∈ P.faces,
      s.cwz (fun v => decide (0 < A v)) →
      {t : Finset V3 | t ∈ P.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2) :
    asa (P.space ∩ {x | A x = 0}) := by
  classical
  let : Finite (P.cpa A) := (P.mIu A hP).to_subtype
  have hdegree (s : P.cpa A) :
      ((P.dtv A).neighborSet s).ncard = 2 :=
    P.toPreAbstractSimplicialComplex.qRl _ k9 s
  obtain ⟨n,L,hL,hcover,hdis⟩ :=
    (P.dtv A).f6X
      (P.cpb A hreg) hdegree (P.qRm A hreg)
      (fun {_ _ _ _} hef hgk => P.qRn A hreg hef hgk)
  have o7 : P.space ∩ {x | A x = 0} =
      {x | ∃ e f : P.cpa A, (P.dtv A).Adj e f ∧
        x ∈ segment ℝ (P.cpb A hreg e) (P.cpb A hreg f)} := by
    ext x
    constructor
    · rintro ⟨hx,hAx⟩
      obtain ⟨s,hs,hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
      have agR := Finset.card_pos.mpr (P.nonempty_of_mem_faces hs)
      have ca2 := hbound s hs
      have hsne : s.card ≠ 1 := by
        intro hs1
        obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp hs1
        have hxv : x = v := by
          simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using hxs
        exact hreg v hs (hxv ▸ hAx)
      have hex : ∃ t ∈ P.faces, t.card = 3 ∧ s ⊆ t := by
        by_cases hs3 : s.card = 3
        · exact ⟨s,hs,hs3,Finset.Subset.rfl⟩
        have hs2 : s.card = 2 := by omega
        have gRZ : ∀ v ∈ s, A v ≠ 0 := fun v hv => hreg v (P.ala hs hv)
        have mD := (A.dtw s gRZ).mp
          (A.mIv hs2 gRZ hxs hAx)
        have hn : {t : Finset V3 | t ∈ P.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard ≠ 0 := by
          rw [k9 s hs mD]
          norm_num
        exact Set.nonempty_of_ncard_ne_zero hn
      obtain ⟨t,ht,ht3,hst⟩ := hex
      have hxt := convexHull_mono hst hxs
      have eB6 : ∀ v ∈ t, A v ≠ 0 := fun v hv => hreg v (P.ala ht hv)
      obtain ⟨e,f,he,hf,het,hft,hne,sO⟩ :=
        A.iOh ht3 eB6 ⟨x,hxt,hAx⟩
      have heP : e ∈ P.faces := P.down_closed ht het
        (Finset.card_pos.mp (by rw [AffineMap.aJR.card A he]; decide))
      have hfP : f ∈ P.faces := P.down_closed ht hft
        (Finset.card_pos.mp (by rw [AffineMap.aJR.card A hf]; decide))
      let e' : P.cpa A := ⟨e,heP,
        (A.dtw e (fun v hv => eB6 v (het hv))).mp he⟩
      let f' : P.cpa A := ⟨f,hfP,
        (A.dtw f (fun v hv => eB6 v (hft hv))).mp hf⟩
      refine ⟨e',f',⟨fun h => hne (congrArg Subtype.val h),t,ht,ht3,het,hft⟩,?_⟩
      change x ∈ segment ℝ (A.bum e he) (A.bum f hf)
      rw [← sO]
      exact ⟨hxt,hAx⟩
    · rintro ⟨e,f,hef,hx⟩
      obtain ⟨t,ht,_,_,_,sO⟩ := P.kec A hreg hef
      rw [sO] at hx
      exact ⟨P.convexHull_subset_space ht hx.1,hx.2⟩
  exact egz n L
    (fun C => ⟨(hL C).1,(hL C).2.1⟩) (o7.trans hcover) hdis
theorem oG.aaBF
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qb X V3} {S : Set X}
    (s : oG e S) (Q : Qb X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (J P : SimplicialComplex ℝ V3) (hJ : J.faces.Finite) (hJQ : J.space ⊆ Q.target)
    (hP : P.faces.Finite) (hPs : P.space = Q '' (S ∩ Q.source) ∩ J.space)
    (hbound : ∀ f ∈ P.faces, f.card ≤ 3)
    (A : V3 →ᵃ[ℝ] ℝ) (t : ℝ) (l7 : ∀ v ∈ P.vertices, A v ≠ t)
    (lU : P.space ∩ {x | A x = t} ⊆ interior J.space) :
    asa (P.space ∩ {x | A x = t}) := by
  classical
  let B : V3 →ᵃ[ℝ] ℝ := A - AffineMap.const ℝ V3 t
  have hreg : ∀ v ∈ P.vertices, B v ≠ 0 :=
    fun v hv hzero => l7 v hv (sub_eq_zero.mp hzero)
  have k9 : ∀ f ∈ P.faces,
      f.cwz (fun v => decide (0 < B v)) →
      {u : Finset V3 | u ∈ P.faces ∧ u.card = 3 ∧ f ⊆ u}.ncard = 2 := by
    intro edge u6 mD
    let mIw : P.cpa B := ⟨edge,u6,mD⟩
    let x := P.cpb B hreg mIw
    have hx := P.mIx B hreg mIw
    have qRo := AffineMap.aJR.card B
      (P.iOi B hreg mIw)
    have aga := aaBD P hP B hreg u6 qRo hx.1 hx.2
    have hxP := P.convexHull_subset_space u6 hx.1
    exact s.aarq Q hQ J P hJ hJQ hP hPs
      u6 qRo aga (lU ⟨hxP,sub_eq_zero.mp hx.2⟩)
  have hh := aaBE P hP B hreg hbound k9
  change asa (P.space ∩ {x | A x - t = 0}) at hh
  simpa only [sub_eq_zero] using hh
theorem aaBG
    {T U Z : Set V3} (h : asa ((T ∩ U) ∩ Z))
    (hU : Convex ℝ U) (lU : (T ∩ U) ∩ Z ⊆ interior U)
    (a : (ℝ × ℝ) →ᴬ[ℝ] V3) (r : V3 →ᴬ[ℝ] (ℝ × ℝ))
    (hleft : Function.LeftInverse r a) (hright : LeftInvOn a r Z)
    (ha : MapsTo a univ Z) (hne : ((T ∩ U) ∩ Z).Nonempty) :
    ∃ (n : ℕ) (L : Polygon V3 (n + 3)) (B : Set V3),
      Function.Injective L ∧ L.vH ∧
      c8 (ℝ × ℝ) B (L.boundary ℝ) ∧
      B ⊆ interior U ∩ Z ∧ B ∩ T = L.boundary ℝ ∧
      Qh (((T ∩ U) ∩ Z) \ L.boundary ℝ) := by
  classical
  obtain ⟨m,n,P,hP,hcover,hdis⟩ := h
  have hbd (i : Fin m) : (P i).boundary ℝ ⊆ (T ∩ U) ∩ Z := by
    rw [hcover]
    exact fun _ hx => mem_iUnion.mpr ⟨i,hx⟩
  let Q := fun i => (P i).aUZ r.toAffineMap
  have hQ (i : Fin m) : Function.Injective (Q i) ∧ (Q i).vH ∧
      a '' (Q i).boundary ℝ = (P i).boundary ℝ :=
    (P i).cLE (hP i).2 (hP i).1 r.toAffineMap a.toAffineMap
      (fun _ hx => hright (hbd i hx).2)
  have adi : a ⁻¹' (T ∩ U) = ⋃ i, (Q i).boundary ℝ := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover ▸ (show a y ∈ (T ∩ U) ∩ Z from
        ⟨hy,ha (mem_univ y)⟩))
      rw [← (hQ i).2.2] at hi
      exact mem_iUnion.mpr ⟨i,hleft.injective.mem_set_image.mp hi⟩
    · intro hy
      obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      exact (hbd i ((hQ i).2.2 ▸ mem_image_of_mem a hi)).1
  have bQP : Pairwise fun i j : Fin m => Disjoint ((Q i).boundary ℝ) ((Q j).boundary ℝ) := by
    intro i j hij
    apply disjoint_left.mpr
    intro y hyi hyj
    exact disjoint_left.mp (hdis hij) ((hQ i).2.2 ▸ mem_image_of_mem a hyi)
      ((hQ j).2.2 ▸ mem_image_of_mem a hyj)
  obtain ⟨x,hx⟩ := hne
  obtain ⟨i,_⟩ := mem_iUnion.mp (hcover ▸ hx)
  let : Nonempty (Fin m) := ⟨i⟩
  obtain ⟨j,hB,hBT,_⟩ := Polygon.aaBH n Q
    (fun i => (hQ i).2.1) (fun i => (hQ i).1) bQP a hleft.injective (T ∩ U) adi
  rw [(hQ j).2.2] at hB hBT
  have ccC : closure (Q j).inside ⊆ a ⁻¹' interior U := by
    apply (Q j).c4B (hQ j).2.1 (hQ j).1
      (hU.interior.affine_preimage a.toAffineMap)
    rintro _ ⟨k,rfl⟩
    exact lU (hbd j ((hQ j).2.2 ▸ mem_image_of_mem a ((Q j).aWK k)))
  refine ⟨n j,P j,a '' closure (Q j).inside,(hP j).1,(hP j).2,hB,?_,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨ccC hy,ha (mem_univ y)⟩
  · rw [← hBT]
    ext y
    constructor
    · rintro ⟨hyB,hyT⟩
      refine ⟨hyB,hyT,?_⟩
      obtain ⟨z,hz,rfl⟩ := hyB
      exact interior_subset (ccC hz)
    · rintro ⟨hyB,hyT,_⟩
      exact ⟨hyB,hyT⟩
  · have heq : ((T ∩ U) ∩ Z) \ (P j).boundary ℝ =
        ⋃ i : {i : Fin m // i ≠ j}, (P i).boundary ℝ := by
      ext x
      constructor
      · rintro ⟨hx,hxj⟩
        obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover ▸ hx)
        have hij : i ≠ j := fun heq => hxj (heq ▸ hi)
        exact mem_iUnion.mpr ⟨⟨i,hij⟩,hi⟩
      · intro hx
        obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact ⟨hcover.symm.subset (mem_iUnion.mpr ⟨i,hi⟩),
          fun hj => disjoint_left.mp (hdis i.property) hi hj⟩
    rw [heq]
    exact isCompact_iUnion fun i => (P i).bJ6
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  {K L : SimplicialComplex ℝ E} [Fintype K.faces] [Fintype L.faces]
  {T : cwo K L}
local notation "I" => Icc (0 : ℝ) 1
omit [Fintype K.faces] [Fintype L.faces] in
theorem qZr [Qg E]
    (aIs : ∀ u ∈ L.faces, u.card ≤ 3)
    (kL : ∀ u ∈ K.faces, (∀ p ∈ u, p ∈ L.vertices) → u ∈ L.faces)
    {s t : Finset E} (hs : s ∈ L.faces) (ht : t ∈ L.faces)
    (hsc : s.card = 2) (htc : t.card = 2) (hne : s ≠ t)
    (hu : s ∪ t ∈ K.faces) : s ∪ t ∈ L.faces ∧ (s ∪ t).card = 3 := by
  have huL := kL _ hu (fun p hp => (Finset.mem_union.mp hp).elim
    (fun hp => L.ala hs hp) (fun hp => L.ala ht hp))
  have hlo : 2 < (s ∪ t).card := by
    by_contra hn
    have hueq : s ∪ t = s := (Finset.eq_of_subset_of_card_le
      Finset.subset_union_left (by omega)).symm
    have hts : t ⊆ s := hueq ▸ Finset.subset_union_right
    exact hne (Finset.eq_of_subset_of_card_le hts (by omega)).symm
  exact ⟨huL, by have := aIs _ huL; omega⟩
theorem qZs
    (aIs : ∀ u ∈ L.faces, u.card ≤ 3) {u : Finset E}
    (hu : u ∈ L.faces) (huc : u.card = 3) :
    (L.m6 u).space = {u.centroid ℝ id} := by
  apply L.e12 hu
  intro v hv huv
  exact (Finset.eq_of_subset_of_card_le huv (by rw [huc]; exact aIs v hv)).symm
theorem cLH.agrees (P : cLH T)
    (hLK : L ≤ K) (aIs : ∀ u ∈ L.faces, u.card ≤ 3)
    (kL : ∀ u ∈ K.faces, (∀ p ∈ u, p ∈ L.vertices) → u ∈ L.faces)
    {s t : Finset E} (hs : s ∈ L.faces) (ht : t ∈ L.faces)
    (hsc : s.card = 2) (htc : t.card = 2)
    (x : E × ℝ) (hx : x ∈
      ((L.m6 s).space ∩ (L.m6 t).space) ×ˢ I) :
    P.map s x = P.map t x := by
  classical
  by_cases hst : s = t
  · rw [hst]
  have hxU : x.1 ∈ (L.m6 (s ∪ t)).space :=
    (L.bYL s t).subset hx.1
  have huL : s ∪ t ∈ L.faces := by
    by_contra hn
    rw [L.bh1
      ((L.nonempty_of_mem_faces hs).mono Finset.subset_union_left) hn] at hxU
    exact hxU
  obtain ⟨_, huc⟩ := qZr aIs kL hs ht hsc htc hst (hLK huL)
  have hxc : x.1 = (s ∪ t).centroid ℝ id :=
    (qZs aIs huL huc).subset hxU
  have heq : x = ((s ∪ t).centroid ℝ id, x.2) := Prod.ext hxc rfl
  rw [heq, P.kgJ s hs hsc _ huL Finset.subset_union_left huc _ hx.2,
    P.kgJ t ht htc _ huL Finset.subset_union_right huc _ hx.2]
theorem cLH.cEu (P : cLH T)
    (hLK : L ≤ K) (aIs : ∀ u ∈ L.faces, u.card ≤ 3)
    (kL : ∀ u ∈ K.faces, (∀ p ∈ u, p ∈ L.vertices) → u ∈ L.faces)
    {s t : Finset E} (hs : s ∈ L.faces) (ht : t ∈ L.faces)
    (hsc : s.card = 2) (htc : t.card = 2) :
    P.map s '' (((L.m6 s).space ∩
      (L.m6 t).space) ×ˢ I) =
        (K.m6 s).space ∩ (K.m6 t).space := by
  classical
  by_cases hst : s = t
  · subst t
    simpa only [inter_self] using P.image_eq s hs hsc
  rw [L.bYL, K.bYL]
  by_cases hu : s ∪ t ∈ K.faces
  · obtain ⟨huL, huc⟩ := qZr aIs kL hs ht hsc htc hst hu
    rw [qZs aIs huL huc, ← T.image_eq _ huL huc]
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have hxc : x.1 = (s ∪ t).centroid ℝ id := hx.1
      refine ⟨x.2, hx.2, ?_⟩
      have heq : x = ((s ∪ t).centroid ℝ id, x.2) := Prod.ext hxc rfl
      rw [heq]
      exact (P.kgJ s hs hsc _ huL Finset.subset_union_left huc _ hx.2).symm
    · rintro _ ⟨r, hr, rfl⟩
      exact ⟨((s ∪ t).centroid ℝ id, r), ⟨rfl, hr⟩,
        P.kgJ s hs hsc _ huL Finset.subset_union_left huc r hr⟩
  · have hne : (s ∪ t).Nonempty :=
      (L.nonempty_of_mem_faces hs).mono Finset.subset_union_left
    have huL : s ∪ t ∉ L.faces := fun h => hu (hLK h)
    rw [L.bh1 hne huL,
      K.bh1 hne hu]
    simp only [empty_prod, image_empty]
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaKy
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R D : Set X}
    (hR : IsCompact R) (he : j3 e R) (hDR : D ⊆ R)
    (b : adW e D (frontier D)) :
    ∃ (s : Finset R) (F : X → (s → ℝ × V3))
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 3 → SimplicialComplex ℝ (s → ℝ × V3))
      (H : R ≃ₜ K.space) (g : (s → ℝ × V3) → R)
      (HB : (A 0).space ≃ₜ frontier R) (hK : K.faces.Finite),
      let : Fintype K.faces := hK.fintype
      Continuous F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      (∀ a, A a ≤ K ∧ (A a).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (A a).vertices) → t ∈ (A a).faces) ∧
      K.space = F '' R ∧ (A 0).space = F '' frontier R ∧
      (A 1).space = F '' D ∧ (A 2).space = F '' frontier D ∧
      (∀ x : R, (H x : s → ℝ × V3) = F x) ∧
      ContinuousOn g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      e5 e (fun z => (g z : X)) K.space ∧
      (∀ t ∈ K.faces, ∃ u ∈ K.faces, t ⊆ u ∧ u.card = 4) ∧
      (∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph X V3,
        MapsTo (fun z => (g z : X)) (K.jZ p).space B.source ∧
        (∀ i, (e i).symm.trans B ∈ jz V3) ∧
        (K.jZ p).n9 (fun z => B (g z)) ∧
        (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
          ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))) ∧
      (∀ t ∈ K.faces, t.card = 3 →
        (t ∈ (A 0).faces →
          {u | u ∈ K.faces ∧ u.card = 4 ∧ t ⊆ u}.ncard = 1) ∧
        (t ∉ (A 0).faces →
          {u | u ∈ K.faces ∧ u.card = 4 ∧ t ⊆ u}.ncard = 2)) ∧
      (∀ z : (A 0).space, (HB z : X) = (g z : X)) ∧
      (∀ t ∈ (A 0).faces, ∃ u ∈ (A 0).faces, t ⊆ u ∧ u.card = 3) ∧
      (∀ t ∈ (A 0).faces, t.card = 2 → ((A 0).aaQ t).vertices.ncard = 2) ∧
      (∀ p ∈ (A 0).vertices, IsConnected ((A 0).aaQ {p}).space) ∧
      (∀ t ∈ (A 0).faces, t.card = 3 →
        ∃ u ∈ K.faces, t ⊆ u ∧ u.card = 4 ∧
          ∃ J : Icc (0 : ℝ) 1 ≃ₜ (K.m6 t).space,
            J.f8 ∧
            (∀ x, (J x : s → ℝ × V3) =
              AffineMap.lineMap (t.centroid ℝ id) (u.centroid ℝ id) (x : ℝ)) ∧
            ∀ x, (J x : s → ℝ × V3) ∈ (A 0).space ↔ (x : ℝ) = 0) ∧
      ∀ t ∈ (A 0).faces, t.card = 2 →
        c8 ℝ (K.aaQ t).space ((A 0).aaQ t).space := by
  classical
  obtain ⟨s, F, K, A, H, g, HB, hK, hFc, hF, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, abw, hpure, ac6, bGX, hHB, dH2, clK, cDu, adp⟩ :=
    aaxd hR he hDR b
  let : Fintype K.faces := hK.fintype
  have fq : ∀ z ∈ K.space, (g z : X) ∈ frontier R ↔ z ∈ (A 0).space := by
    intro z hz
    rw [hBs]
    exact bUK H F g hHF hg
      (frontier_subset_closure.trans he.closed.closure_subset) ⟨z, hz⟩
  have hlocal : ∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph X V3,
      MapsTo (fun z => (g z : X)) (K.jZ p).space B.source ∧
      (K.jZ p).n9 (fun z => B (g z)) ∧
      (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) := by
    intro p hp
    obtain ⟨B, hsource, _, n8, wD⟩ := ac6 p hp
    exact ⟨B, hsource, n8, wD⟩
  have aKZ := iNW K hK (A 0) (hA 0).1
    (hA 0).2.2 H g hg fq hpure hlocal
  have abz := mNz K hK (A 0) (hA 0).1
    (hA 0).2.2 H g hg fq hlocal
  have mKS : ∀ t ∈ (A 0).faces, t.card ≤ 3 := by
    intro t ht
    obtain ⟨u, _, htu, hucard⟩ := dH2 t ht
    exact (Finset.card_le_card htu).trans (le_of_eq hucard)
  refine ⟨s, F, K, A, H, g, HB, hK, hFc, hF, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, abw, hpure, ac6, bGX, hHB, dH2, clK, cDu,
    adp, ?_⟩
  intro t ht htcard
  exact K.aaXw (A 0) hK (hA 0).1 hpure mKS
    aKZ ht htcard (clK t ht htcard)
    (abz t ((hA 0).1 ht) (by omega))
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
theorem qOh
    (K P N : SimplicialComplex ℝ E)
    [Fintype K.faces] [Fintype P.faces] [Fintype N.faces]
    (hPK : P ≤ K) (hNP : N ≤ P) {p : E} (hp : p ∈ N.vertices)
    {f : E → (Fin 3 → ℝ)}
    (hf : (K.jZ p).n9 f)
    (hinj : InjOn f (K.jZ p).space)
    (hzero : f p 0 = 0)
    (hint : f p ∈ interior (f '' (K.jZ p).space))
    (kH : (P.jZ p).space = (K.jZ p).space ∩ {x | 0 ≤ f x 0})
    (fq : ∀ x ∈ (K.jZ p).space, x ∈ N.space ↔ f x 0 = 0) :
    Nonempty (cD2 P N p) := by
  classical
  have hpP : p ∈ P.vertices := hNP hp
  have hpK : p ∈ K.vertices := hPK hpP
  have hKb := K.bNp hpK
  have hPb := P.bNp hpP
  have mNB := K.mGX hpK
  have aaXG : (K.aaB.jZ p).n9 f :=
    hf.cVI (K.qPT hpK)
  have aaXH : InjOn f (K.aaB.jZ p).space := hinj.mono mNB
  have aaXI := K.aaxu hpK hf hinj hint
  have qZu : (P.aaB.jZ p).space =
      (K.aaB.jZ p).space ∩ {x | 0 ≤ f x 0} := by
    have hinter := K.aQO P hPK {p}
    rw [hKb, hPb] at hinter
    apply Subset.antisymm
    · intro x hx
      have hxK := (hinter.symm.subset hx).1
      have mNC := P.mGX hpP hx
      exact ⟨hxK, (kH.subset mNC).2⟩
    · rintro x ⟨hx, a7N⟩
      apply hinter.subset
      refine ⟨hx, ?_⟩
      have mNC := kH.symm.subset ⟨mNB hx, a7N⟩
      exact zV (K := P.jZ p) (L := P) (fun _ hs => hs.1) mNC
  have qZv : (P.m6 {p}).space ∩ {x | f x 0 = 0} =
      (N.m6 {p}).space := by
    have hinter := P.aQO N hNP {p}
    calc
      (P.m6 {p}).space ∩ {x | f x 0 = 0} =
          (P.m6 {p}).space ∩ N.space := by
        ext x
        apply and_congr_right
        intro hx
        have aaXJ : x ∈ (P.aaB.jZ p).space := hPb ▸ hx
        exact (fq x (mNB (qZu.subset aaXJ).1)).symm
      _ = (N.m6 {p}).space := hinter
  obtain ⟨C, v, H, hv, hC, hcv, hC0, am5, hball, hH, ace, ju⟩ :=
    K.aaB.qPU P.aaB
      K.buk (P.c44 hPK)
      (K.gRC hpK) aaXG aaXH
      hzero aaXI qZu
  have qZw : (P.aaB.jZ p).link p =
      P.aaB.link p := by
    ext s
    change ((s ∈ P.aaB.faces ∧ insert p s ∈ P.aaB.faces) ∧
      p ∉ s ∧ insert p s ∈ P.aaB.faces ∧
      insert p (insert p s) ∈ P.aaB.faces) ↔
      s ∈ P.aaB.faces ∧ p ∉ s ∧ insert p s ∈ P.aaB.faces
    simp only [Finset.insert_idem]
    tauto
  have hsource : (P.m6 {p}).space =
      (P.aaB.jZ p).space := congrArg SimplicialComplex.space hPb
  have f75 : ((P.m6 {p}).link p).space =
      (P.aaB.link p).space := by rw [hPb, qZw]
  let G := (Homeomorph.setCongr hsource).trans H
  have hG : G.f8 := hH.setCongr hsource.symm rfl
  refine ⟨{
    body := C
    height := LinearMap.proj 0
    normal := v
    chart := G
    normalized := hv
    compact := hC
    convex := hcv
    center := hC0
    polyhedral := am5
    ball := ?_
    afd := hG
    link := ?_
    boundary := ?_ }⟩
  · rw [← qZv, hPb, qZw]
    exact hball
  · intro x
    change (x : E) ∈ ((P.m6 {p}).link p).space ↔
      (H ⟨x, hsource.subset x.property⟩ : Fin 3 → ℝ) ∈ frontier C
    rw [f75]
    exact ace ⟨x, hsource.subset x.property⟩
  · intro x
    change (H ⟨x, hsource.subset x.property⟩ : Fin 3 → ℝ) 0 = 0 ↔
      (x : E) ∈ (N.m6 {p}).space
    rw [← qZv]
    exact (ju ⟨x, hsource.subset x.property⟩).trans (and_iff_right x.property).symm
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
private theorem aaXa
    (K : SimplicialComplex ℝ (Fin 3 → ℝ)) (hK : K.faces.Finite)
    (hz : (0 : Fin 3 → ℝ) ∈ K.vertices)
    (hint : (0 : Fin 3 → ℝ) ∈ interior K.space) :
    c8 (ℝ × ℝ)
      ((K.jZ 0).space ∩ {x | x 0 = 0})
      ((K.link 0).space ∩ {x | x 0 = 0}) := by
  classical
  let A : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  obtain ⟨C, _, H, hC, hcv, hC0, _, _, hH, fq, hmarks⟩ :=
    K.fuw hK hz hint
      (ContinuousLinearEquiv.refl ℝ _) (fun _ : Unit => A)
  obtain ⟨g, ⟨J, hJ, hJC, hg⟩, hginv⟩ := hH.symm
  have fdV : fF g C := ⟨J, hJ, hJC, hg⟩
  have aEK (x : Fin 3 → ℝ) (hx : x ∈ C) : g x ∈ (K.jZ 0).space := by
    rw [← hginv ⟨x, hx⟩]
    exact (H.symm ⟨x, hx⟩).property
  have yI (x : Fin 3 → ℝ) (hx : x ∈ C) :
      (H ⟨g x, aEK x hx⟩ : Fin 3 → ℝ) = x := by
    have he : (⟨g x, aEK x hx⟩ : (K.jZ 0).space) = H.symm ⟨x, hx⟩ :=
      Subtype.ext (hginv ⟨x, hx⟩).symm
    rw [he, H.apply_symm_apply]
  have wL (x : (K.jZ 0).space) : g (H x) = x := by
    rw [← hginv (H x), H.symm_apply_apply]
  have hginj : InjOn g C := by
    intro x hx y hy hxy
    have he : H.symm ⟨x, hx⟩ = H.symm ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [hginv] using hxy
    exact congrArg Subtype.val (H.symm.injective he)
  have hzero (x : Fin 3 → ℝ) (hx : x ∈ C) : x 0 = 0 ↔ g x 0 = 0 := by
    have h := (hmarks () ⟨g x, aEK x hx⟩).1
    change ((H ⟨g x, aEK x hx⟩ : Fin 3 → ℝ) 0 = 0 ↔ g x 0 = 0) at h
    rwa [yI x hx] at h
  have himage : g '' (C ∩ {x | x 0 = 0}) =
      (K.jZ 0).space ∩ {x | x 0 = 0} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨aEK x hx.1, (hzero x hx.1).mp hx.2⟩
    · intro hy
      let z : (K.jZ 0).space := ⟨y, hy.1⟩
      refine ⟨H z, ⟨(H z).property, ?_⟩, wL z⟩
      apply (hzero (H z) (H z).property).mpr
      rw [wL z]
      exact hy.2
  have bc1 : (K.link 0).space ⊆ (K.jZ 0).space :=
    zV (K.c4x 0)
  have lW : g '' (frontier C ∩ {x | x 0 = 0}) =
      (K.link 0).space ∩ {x | x 0 = 0} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxC := hC.isClosed.frontier_subset hx.1
      refine ⟨(fq ⟨g x, aEK x hxC⟩).mpr ?_, (hzero x hxC).mp hx.2⟩
      rw [yI x hxC]
      exact hx.1
    · intro hy
      let z : (K.jZ 0).space := ⟨y, bc1 hy.1⟩
      refine ⟨H z, ⟨(fq z).mp hy.1, ?_⟩, wL z⟩
      apply (hzero (H z) (H z).property).mpr
      rw [wL z]
      exact hy.2
  have hA : A.toAffineMap.linear ≠ 0 := by
    intro h
    have he := LinearMap.congr_fun h (fun _ => (1 : ℝ))
    norm_num [A] at he
  have hball := J.qQI hJ hC hcv hJC
    A.toAffineMap hA ⟨0, hC0, A.map_zero⟩
    (show Module.finrank ℝ (Fin 3 → ℝ) = Module.finrank ℝ (ℝ × ℝ) + 1 by
      simp [Module.finrank_prod])
  have akj := hball.aqT fdV inter_subset_left hginj
  change c8 (ℝ × ℝ)
    (g '' (C ∩ {x | x 0 = 0})) (g '' (frontier C ∩ {x | x 0 = 0})) at akj
  simpa only [himage, lW] using akj
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
theorem aarV
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {p : E} (hp : p ∈ K.vertices) {f : E → (Fin 3 → ℝ)}
    (hf : (K.jZ p).n9 f)
    (hinj : InjOn f (K.jZ p).space)
    (hzero : f p 0 = 0)
    (hint : f p ∈ interior (f '' (K.jZ p).space)) :
    c8 (ℝ × ℝ)
      ((K.jZ p).space ∩ {x | f x 0 = 0})
      ((K.link p).space ∩ {x | f x 0 = 0}) := by
  classical
  let a : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ) :=
    ContinuousAffineEquiv.constVAdd ℝ (Fin 3 → ℝ) (-f p)
  let g : E → (Fin 3 → ℝ) := fun x => a (f x)
  have hg : (K.jZ p).n9 g := hf.postcomp a.toContinuousAffineMap
  have hginj : InjOn g (K.jZ p).space := fun _ hx _ hy h =>
    hinj hx hy (a.injective h)
  have hgp : g p = 0 := by
    change -f p + f p = 0
    exact neg_add_cancel _
  have b7m (x : E) : g x 0 = f x 0 := by
    change -(f p 0) + f x 0 = f x 0
    rw [hzero, neg_zero, zero_add]
  have aJo : p ∈ (K.jZ p).vertices := by
    change {p} ∈ K.faces ∧ insert p {p} ∈ K.faces
    exact ⟨hp, by
      rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self p)]
      exact hp⟩
  have ab8 : (K.jZ p).jZ p = K.jZ p := by
    ext s
    change ((s ∈ K.faces ∧ insert p s ∈ K.faces) ∧
      insert p s ∈ K.faces ∧ insert p (insert p s) ∈ K.faces) ↔
      s ∈ K.faces ∧ insert p s ∈ K.faces
    simp only [Finset.insert_idem, and_self, and_assoc]
  have ace : (K.jZ p).link p = K.link p := by
    ext s
    change ((s ∈ K.faces ∧ insert p s ∈ K.faces) ∧ p ∉ s ∧
      insert p s ∈ K.faces ∧ insert p (insert p s) ∈ K.faces) ↔
      s ∈ K.faces ∧ p ∉ s ∧ insert p s ∈ K.faces
    simp only [Finset.insert_idem]
    tauto
  let J := hg.afc hginj
  have hJ : J.faces.Finite := hg.apx hginj (bnr hK p)
  have hJs : J.space = g '' (K.jZ p).space := hg.akX hginj
  have bpr : (J.jZ 0).space = J.space := by
    have h := hg.df7 hginj aJo
    change (J.jZ (g p)).space = g '' ((K.jZ p).jZ p).space at h
    simpa only [hgp, ab8, ← hJs] using h
  have a2e : (J.link 0).space = g '' (K.link p).space := by
    have h := hg.blI hginj aJo
    change (J.link (g p)).space = g '' ((K.jZ p).link p).space at h
    simpa only [hgp, ace] using h
  have hzJ : (0 : Fin 3 → ℝ) ∈ J.vertices := by
    rw [hg.aTS hginj]
    exact ⟨p, aJo, hgp⟩
  have dmh : (0 : Fin 3 → ℝ) ∈ interior J.space := by
    rw [hJs]
    change (0 : Fin 3 → ℝ) ∈ interior ((a ∘ f) '' (K.jZ p).space)
    rw [image_comp]
    change (0 : Fin 3 → ℝ) ∈ interior (a.toHomeomorph '' (f '' (K.jZ p).space))
    rw [← a.toHomeomorph.image_interior]
    exact ⟨f p, hint, hgp⟩
  have hball := aaXa J hJ hzJ dmh
  rw [bpr] at hball
  let b : (Fin 3 → ℝ) → E := Function.invFunOn g (K.jZ p).space
  have hleft : LeftInvOn b g (K.jZ p).space := hginj.leftInvOn_invFunOn
  have wL (x : Fin 3 → ℝ) (hx : x ∈ J.space) :
      b x ∈ (K.jZ p).space ∧ g (b x) = x := by
    obtain ⟨y, hy, rfl⟩ := hJs.subset hx
    rw [hleft hy]
    exact ⟨hy, rfl⟩
  have hb : fF b J.space :=
    (hg.f70 hginj).afb hJ
  have f4v : InjOn b J.space := by
    intro x hx y hy hxy
    exact (wL x hx).2.symm.trans ((congrArg g hxy).trans (wL y hy).2)
  have bc1 : (K.link p).space ⊆ (K.jZ p).space :=
    zV (K.c4x p)
  have himage (T : Set E) (hT : T ⊆ (K.jZ p).space) :
      b '' ((g '' T) ∩ {x | x 0 = 0}) = T ∩ {x | f x 0 = 0} := by
    ext x
    constructor
    · rintro ⟨y, ⟨⟨z, hz, rfl⟩, he⟩, rfl⟩
      rw [hleft (hT hz)]
      exact ⟨hz, (b7m z).symm.trans he⟩
    · intro hx
      exact ⟨g x, ⟨mem_image_of_mem g hx.1, (b7m x).trans hx.2⟩, hleft (hT hx.1)⟩
  have akj := hball.aqT hb inter_subset_left f4v
  simpa only [hJs, a2e, himage _ Subset.rfl, himage _ bc1] using akj
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
theorem aasG
    {X ι κ : Type*} [Qd X] [T2Space X] [Finite κ]
    {e : ι → Qb X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdisjoint : Pairwise fun i j => Disjoint (S i) (S j))
    (Q : Qb X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (J P A : SimplicialComplex ℝ V3) (hJ : J.faces.Finite)
    (hJQ : J.space ⊆ Q.target)
    (hPs : P.space = Q '' ((⋃ i, S i) ∩ Q.source) ∩ J.space)
    {Z : Set V3} {ε : ℝ} (H : aCl J.space Z ε)
    (hAs : A.space = H.map 1 '' P.space)
    {w : V3} (hw : w ∈ A.space) (hwJ : w ∈ interior J.space) :
    ∃ d q : Set V3, c8 V2 d q ∧ d ⊆ A.space ∧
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
    qOt S sS hdisjoint Q hQ J P hJ hJQ
      hPs (wL w hw) iMY
  obtain ⟨F, hF, aos⟩ := H.bno 1
  obtain ⟨f, hf, aeh⟩ := hF
  have apQ : fF (H.map 1) J.space := hf.congr
    (fun x hx => (aeh ⟨x, hx⟩).symm.trans (aos ⟨x, hx⟩))
  have hdJ : d ⊆ J.space := hdP.trans (hPs.subset.trans inter_subset_right)
  have himage := hd.aqT apQ hdJ (H.map 1).injective.injOn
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
  have e0s : Qf back :=
    ((H.map 1).symm.continuous.comp continuous_subtype_val).subtype_mk _
  have heq : (Subtype.val : A.space → V3) ⁻¹' (H.map 1 '' d \ H.map 1 '' q) =
      back ⁻¹' ((Subtype.val : P.space → V3) ⁻¹' (d \ q)) := by
    ext y
    change ((y : V3) ∈ H.map 1 '' d ∧ (y : V3) ∉ H.map 1 '' q) ↔
      ((H.map 1).symm y ∈ d ∧ (H.map 1).symm y ∉ q)
    rw [hmem, hmem]
  rw [heq]
  exact hopen.preimage e0s
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaQ0
    {E ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Finite ι] [Nonempty ι]
    {B R : Set E} (hB : c8 V3 B R)
    (M : SimplicialComplex ℝ E) (hM : M.faces.Finite) (hMB : M.space ⊆ B)
    (n : ι → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hP : ∀ i, (P i).vH) (hi : ∀ i, Function.Injective (P i))
    (hsub : ∀ i, (P i).boundary ℝ ⊆ R)
    (hdis : Pairwise fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ))
    (fq : R ∩ M.space = ⋃ i, (P i).boundary ℝ) :
    ∃ i d, c8 (ℝ × ℝ) d ((P i).boundary ℝ) ∧
      d ⊆ B ∧ d ∩ R = (P i).boundary ℝ ∧ d ∩ M.space = (P i).boundary ℝ := by
  obtain ⟨i,d,hd,hdR,hdP⟩ := hB.aaQ9 n P hP hi hsub hdis
  have kS : d ∩ M.space = (P i).boundary ℝ := by
    rw [←hdP,←fq]
    ext x
    constructor
    · intro hx
      exact ⟨hx.1,hdR hx.1,hx.2⟩
    · intro hx
      exact ⟨hx.1,hx.2.2⟩
  obtain ⟨k,_,_,hkB,_,hkd,hkM,hkR⟩ :=
    aaRa hB hd hdR M hM hMB kS
  exact ⟨i,k '' d,hkd,hkB.image_subset,hkR,hkM⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aeQ
variable {E V : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
theorem aaTM
    {B R N n C c : Set E} (hB : c8 V B R)
    (hdim : Module.finrank ℝ V = 3)
    (hN : c8 (ℝ × ℝ) N n) (hC : c8 (ℝ × ℝ) C c)
    (hNR : N ⊆ R) (hCR : C ⊆ R) (kS : N ∩ C ⊆ c) : N ∩ C ⊆ n := by
  obtain ⟨p,hpC,hpc⟩ := hC.sdiff_nonempty
  have hpN : p ∉ N := fun hp => hpc (kS ⟨hp,hpC⟩)
  have hcomp := hB.cc1 hdim hN hNR ⟨p,hCR hpC,hpN⟩
  have lP : C \ c ⊆ R \ (N \ n) := by
    intro x hx
    refine ⟨hCR hx.1,?_⟩
    intro hxN
    exact hx.2 (kS ⟨hxN.1,hx.1⟩)
  have hsub : C ⊆ R \ (N \ n) := by
    rw [←hC.closure_sdiff]
    exact closure_minimal lP hcomp.isCompact.isClosed
  intro x hx
  by_contra hxn
  exact (hsub hx.2).2 ⟨hx.1,hxn⟩
theorem aaTF
    {B R A a C c D d W : Set E} {p q : E}
    (hB : c8 V B R) (hdim : Module.finrank ℝ V = 3)
    (hA : c8 (ℝ × ℝ) A a)
    (hC : c8 (ℝ × ℝ) C c)
    (hD : c8 (ℝ × ℝ) D d)
    (hW : c8 ℝ W {p,q}) (hpq : p ≠ q)
    (hWa : W ⊆ a) (hWc : W ⊆ c) (hAC : A ∩ C = W)
    (hAR : A ⊆ R) (hCR : C ⊆ R) (hDR : D ⊆ R)
    (kS : (A ∪ C) ∩ D ⊆ d) (hWD : W ⊆ D) : False := by
  have hUnion := hA.fum hC hW hWa hWc hpq hAC
  have fq := aaTM hB hdim hUnion hD
    (union_subset hAR hCR) hDR kS
  obtain ⟨x,hxW,b29⟩ := hW.sdiff_nonempty
  have hxA := hA.1 (hWa hxW)
  have hxN := fq ⟨Or.inl hxA,hWD hxW⟩
  exact hxN.2 ⟨hxW,b29⟩
end PoincareMT.aY.aeQ
end
section
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (-(1 / 8 : ℝ)) (1 / 8)
local notation "Ann" => m9 1 (1 / 8 : ℝ)
private noncomputable def achJ : J ≃ₜ I where
  toFun := fun t => ⟨8 * (t : ℝ), by constructor <;> linarith [t.property.1, t.property.2]⟩
  invFun := fun t => ⟨(t : ℝ) / 8, by constructor <;> linarith [t.property.1, t.property.2]⟩
  left_inv := by intro t; apply Subtype.ext; dsimp; ring
  right_inv := by intro t; apply Subtype.ext; dsimp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
theorem gU3 :
    ∃ C : Ann ≃ₜ (Q ×ˢ I), C.f8 ∧
      ∀ p : Ann, (C p : V2 × ℝ).2 = 8 * depth 1 p := by
  classical
  obtain ⟨a, ha⟩ := cEp
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1 / 8)
    (by norm_num : 4 * (1 / 8 : ℝ) < 1)
  let s : Qe (4 * (1 : ℝ)) ≃ₜ Q :=
    (AddCircle.homeomorphAddCircle (4 * (1 : ℝ)) (4 * (2 : ℝ))
      (by norm_num) (by norm_num)).trans afP.av8
  let C : Ann ≃ₜ (Q ×ˢ I) :=
    (a.symm.trans (s.prodCongr achJ)).trans (Homeomorph.Set.prod Q I).symm
  have hC (p : Qe (4 * (1 : ℝ)) × J) :
      (C (a p) : V2 × ℝ) = ((s p.1 : V2), 8 * (p.2 : ℝ)) := by
    simp only [C, Homeomorph.trans_apply, a.symm_apply_apply]
    rfl
  let f : P2 → V2 × ℝ := fun p => if h : p ∈ Ann then C ⟨p, h⟩ else 0
  have hf (p : Ann) : f p = (C p : V2 × ℝ) := dif_pos p.property
  have hcover : (⋃ i : Fin 4, bnF 1 (1 / 8) i) = Ann := by
    rw [← gaj (by norm_num : (0 : ℝ) ≤ 1 / 8)
      (by norm_num : 2 * (1 / 8 : ℝ) < 1)]
    ext p
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (Or.inl (Or.inl hi))
      · exact Or.inl (Or.inl (Or.inr hi))
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    · rintro (((hp | hp) | hp) | hp)
      · exact ⟨0, hp⟩
      · exact ⟨1, hp⟩
      · exact ⟨2, hp⟩
      · exact ⟨3, hp⟩
  have hSi (i : Fin 4) : bnF 1 (1 / 8) i ⊆ Ann :=
    fun _ hx => hcover ▸ mem_iUnion.mpr ⟨i, hx⟩
  have hfi (i : Fin 4) : fF f (bnF 1 (1 / 8) i) := by
    obtain ⟨b, hb, atC⟩ := gai
      (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : 4 * (1 / 8 : ℝ) < 1) i
    have eiV := hb
    obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := eiV
    let angle : P2 →ᴬ[ℝ] ℝ := (2 : ℝ) •
      (ContinuousAffineMap.const ℝ P2 (i.val : ℝ) +
        (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap)
    let height : P2 →ᴬ[ℝ] ℝ :=
      (8 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
    have hang : fF angle (rectangle 1 (1 / 8)) :=
      hKs ▸ (K.wY angle).afb hK
    have ju : fF height (rectangle 1 (1 / 8)) :=
      hKs ▸ (K.wY height).afb hK
    let g : P2 → V2 × ℝ := fun p =>
      ((afP.av8 ((angle p : ℝ) : Qe (4 * (2 : ℝ))) : V2), height p)
    have hg : fF g (rectangle 1 (1 / 8)) :=
      (afP.iYQ hang).prod_mk ju
    have hfb (p : rectangle 1 (1 / 8)) :
        f (b p) = g p := by
      let q : Qe (4 * (1 : ℝ)) × J :=
        (((i.val : ℝ) + (p : P2).1 : ℝ), ⟨(p : P2).2, p.property.2⟩)
      have haq : (a q : P2) = (b p : P2) := by
        rw [ha, atC]
        have ht : 4 * |(p : P2).2| < (1 : ℝ) := by
          have h := abs_le.mpr p.property.2
          linarith
        rw [bBr (by norm_num : (0 : ℝ) < 1) ht (by
          fin_cases i <;> constructor <;> norm_num <;>
            linarith [p.property.1.1, p.property.1.2])]
        simpa only [mul_one, add_comm, Prod.mk.eta] using dZo ht p.property.1 i
      have hfp : f (b p) = (C (a q) : V2 × ℝ) := by rw [← haq, hf]
      rw [hfp, hC]
      apply Prod.ext
      · change (afP.av8
          (AddCircle.homeomorphAddCircle (4 * (1 : ℝ)) (4 * (2 : ℝ))
            (by norm_num) (by norm_num) (((i.val : ℝ) + (p : P2).1 : ℝ))) : V2) = _
        rw [AddCircle.homeomorphAddCircle_apply_mk]
        congr 2
        apply congrArg (fun t : ℝ => (t : Qe (4 * (2 : ℝ))))
        change ((i.val : ℝ) + (p : P2).1) * ((4 * 1)⁻¹ * (4 * 2)) =
          2 * ((i.val : ℝ) + (p : P2).1)
        norm_num
        ring
      · rfl
    obtain ⟨v, hv, atL⟩ := hb.symm
    have aBr : MapsTo v (bnF 1 (1 / 8) i) (rectangle 1 (1 / 8)) := by
      intro x hx
      rw [← atL ⟨x, hx⟩]
      exact (b.symm ⟨x, hx⟩).property
    apply (hg.comp hv aBr).congr
    intro x hx
    rw [Function.comp_apply, ← atL ⟨x, hx⟩, ← hfb, b.apply_symm_apply]
  have asx : fF f Ann := by
    rw [← hcover]
    exact fF.iUnion hfi
  refine ⟨C, ⟨f, asx, fun p => (hf p).symm⟩, ?_⟩
  intro p
  obtain ⟨q, rfl⟩ := a.surjective p
  rw [hC, ha]
  rw [bpu (by norm_num : (0 : ℝ) < 1) (by
    have h := abs_le.mpr q.2.property
    linarith)]
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem ab5c
    (f : V2 → V2) (hf : fF f Q)
    (hmap : MapsTo f Q Q) (hinj : InjOn f Q) :
    ∃ H : D ≃ₜ D, H.f8 ∧
      ∀ z : Q, (H ⟨z, sphere_subset_closedBall z.property⟩ : V2) = f z := by
  let r : C(Q, Q) := ⟨fun z => ⟨f z, hmap z.property⟩,
    hf.continuousOn.domRestrict.subtype_mk _⟩
  have hri : Function.Injective r := by
    intro x y hxy
    exact Subtype.ext (hinj x.property y.property (congrArg Subtype.val hxy))
  let c := afP.av8
  let : Fact (0 < 4 * (2 : ℝ)) := ⟨by norm_num⟩
  let g : Qe (4 * (2 : ℝ)) → Qe (4 * (2 : ℝ)) := fun z => c.symm (r (c z))
  have hg : Qf g := c.symm.continuous.comp (r.continuous.comp c.continuous)
  have hgi : Function.Injective g := c.symm.injective.comp (hri.comp c.injective)
  have hgs := AddCircle.qRU hg hgi
  have hrs : Function.Surjective r := by
    intro y
    obtain ⟨x, hx⟩ := hgs (c.symm y)
    exact ⟨c x, c.symm.injective hx⟩
  have himage : f '' Q = Q := by
    apply subset_antisymm (image_subset_iff.mpr hmap)
    intro y hy
    obtain ⟨x, hx⟩ := hrs ⟨y, hy⟩
    exact ⟨x, x.property, congrArg Subtype.val hx⟩
  obtain ⟨B, hB, a2K⟩ := hf.akI hinj
  let E : Q ≃ₜ Q := B.trans (Homeomorph.setCongr himage)
  have hE : E.f8 := ⟨f, hf, fun z => a2K z⟩
  obtain ⟨H, hH, hHE, _⟩ := (arl (ι := Fin 2)).exists_extension
    (arl (ι := Fin 2)) E hE
  refine ⟨H, hH, fun z => ?_⟩
  exact (congrArg Subtype.val (hHE z)).trans (a2K z)
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY.dO
theorem aczB
    {E X : Type*} [Qa E] [Qc ℝ E]
    [Qd X] {K : Set E} (hK : Convex ℝ K)
    (τ : C(K, X)) {a b a' b' : K}
    (D₀ : Path a a') (D₁ : Path b b') (Q₀ : Path a b) (Q₁ : Path a' b')
    (A : Path (τ a) (τ b)) (B : Path (τ a') (τ b'))
    (hold : ¬ (A.trans ((D₀.map τ.continuous).trans
      (B.trans (D₁.map τ.continuous).symm)).symm).Homotopic (Path.refl (τ a))) :
    ¬ (A.trans (Q₀.map τ.continuous).symm).Homotopic (Path.refl (τ a)) ∨
      ¬ (B.trans (Q₁.map τ.continuous).symm).Homotopic (Path.refl (τ a')) := by
  by_contra h
  push Not at h
  have hA := Path.Homotopic.ksP h.1
  have hB := Path.Homotopic.ksP h.2
  have bxN := hA.hcomp ((Path.Homotopic.refl (D₀.map τ.continuous)).hcomp
    (hB.hcomp (Path.Homotopic.refl (D₁.map τ.continuous).symm))).symm₂
  let P := Q₀.trans (D₀.trans (Q₁.trans D₁.symm)).symm
  have hP : P.Homotopic (Path.refl a) :=
    Path.e2J hK Subset.rfl P (Path.refl a)
      (fun t ↦ (P t).property) (fun _ ↦ a.property)
  have hmap := hP.map τ
  simp only [P, Path.map_trans, ← Path.map_symm] at hmap
  exact hold (bxN.trans hmap)
end PoincareMT.aY.dO
end
section
open Set Geometry aDv
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range atV)
local notation "TL" => convexHull ℝ (range aON)
local notation "T" => (TR ∪ TL : Set P2)
local notation "Strip" => aef.source
open aef
structure ksU
    {SA SM SC : Set P2} (pA pL pR pC : I01 → P2)
    (nA : SA ≃ₜ TR) (nL : Strip ≃ₜ TL) (mL : T ≃ₜ TR) (nM : SM ≃ₜ TL)
    (aPn : T ≃ₜ TR) (nR : Strip ≃ₜ TL) (mR : T ≃ₜ TR) (nC : SC ≃ₜ TL)
    (eCV : ∀ t, pR t ∈ SM) where
  ngz : Set P2
  ngA : Set P2
  ngB : Set P2
  ngC : Set P2
  ngD : Set P2
  ngE : Set P2
  ngF : Set P2
  ngG : Set P2
  i2S : Set P2
  i2U : Set P2
  i2W : Set P2
  i2T : I01 → P2
  i2V : I01 → P2
  i2X : I01 → P2
  rCu : range pA ∪ ngz = frontier SA
  acAK : range pA ∩ ngz = {pA 0, pA 1}
  acAJ : arm 1 ∪ ngA = bKc
  acAL : arm 1 ∩ ngA = {(0, 1), (1, 1)}
  rCx : i2S =
    (fun x : Strip => (nL x : P2)) '' (Subtype.val ⁻¹' arm (-1))
  rCy : ∀ t, i2T t = nL ⟨((t : ℝ), -1), t.property, by norm_num⟩
  acAM : i2S ∪ ngB =
    (fun x : SA => (nA x : P2)) '' (Subtype.val ⁻¹' ngz) ∪
      (fun x : Strip => (nL x : P2)) '' (Subtype.val ⁻¹' ngA)
  rCz : i2S ∩ ngB =
    {i2T 0, i2T 1}
  rCv : range pL ∪ ngC = frontier SM
  acAR : range pL ∩ ngC = {pL 0, pL 1}
  rCB : i2U =
    (fun x : SM => (nM x : P2)) '' (Subtype.val ⁻¹' range pR)
  rCD : ∀ t, i2V t = nM ⟨pR t, eCV t⟩
  acAS : i2U ∪ ngD =
    (fun x : T => (mL x : P2)) '' (Subtype.val ⁻¹' ngB) ∪
      (fun x : SM => (nM x : P2)) '' (Subtype.val ⁻¹' ngC)
  rCE : i2U ∩ ngD =
    {i2V 0, i2V 1}
  acAV : arm (-1) ∪ ngE = bKc
  acAW : arm (-1) ∩ ngE = {(0, -1), (1, -1)}
  rCF : i2W =
    (fun x : Strip => (nR x : P2)) '' (Subtype.val ⁻¹' arm 1)
  rCG : ∀ t, i2X t = nR ⟨((t : ℝ), 1), t.property, by norm_num⟩
  acAX : i2W ∪ ngF =
    (fun x : T => (aPn x : P2)) '' (Subtype.val ⁻¹' ngD) ∪
      (fun x : Strip => (nR x : P2)) '' (Subtype.val ⁻¹' ngE)
  rCH : i2W ∩ ngF =
    {i2X 0, i2X 1}
  rCw : range pC ∪ ngG = frontier SC
  acA1 : range pC ∩ ngG = {pC 0, pC 1}
  geB : frontier T =
    (fun x : T => (mR x : P2)) '' (Subtype.val ⁻¹' ngF) ∪
      (fun x : SC => (nC x : P2)) '' (Subtype.val ⁻¹' ngG)
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
open aef
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem ngd
    {X : Type*} [Qd X] {R W : Set X}
    (mark : Bool → Set X)
    (hopen : ∀ b, IsOpen ((Subtype.val : frontier R → X) ⁻¹' mark b))
    (hdis : Disjoint (mark false) (mark true))
    (τ : C3 → X) (hτ : ContinuousOn τ iG) (hW : MapsTo τ iG W)
    (htrace : W ∩ frontier R ⊆ mark false ∪ mark true)
    (cW : ∀ z ∈ iG, τ z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1)
    (b : Bool) (t : I) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1)
    (hcenter : τ ((0, 0), t) ∈ mark b) :
    ∀ z ∈ iG, z.2 = t → τ z ∈ mark b := by
  have hKt : a7l t ⊆ iG := fun z hz ↦ ⟨hz.1, hz.2.symm ▸ t.property⟩
  have aUt (z : a7l t) : τ z ∈ frontier R :=
    (cW z (hKt z.property)).mpr (z.property.2.symm ▸ ht)
  let p : C(a7l t, frontier R) :=
    ⟨fun z ↦ ⟨τ z, aUt z⟩,
      ((hτ.mono hKt).domRestrict).subtype_mk _⟩
  let F (i : Bool) : Set (a7l t) := p ⁻¹' ((Subtype.val : frontier R → X) ⁻¹' mark i)
  have aRc (i : Bool) : IsOpen (F i) := (hopen i).preimage p.continuous
  have hFd : Disjoint (F false) (F true) := by
    refine disjoint_left.mpr ?_
    intro z h0 h1
    exact disjoint_left.mp hdis h0 h1
  have hFc : (univ : Set (a7l t)) ⊆ F false ∪ F true :=
    fun z _ ↦ htrace ⟨hW (hKt z.property), aUt z⟩
  let : PreconnectedSpace (a7l t) := isPreconnected_iff_preconnectedSpace.mp
    ((((convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).prod
      (convex_singleton (t : ℝ))).isPreconnected)
  have kH : (univ : Set (a7l t)) ⊆ F b := by
    have hstart : (bYY t : a7l t) ∈ F b := hcenter
    rcases isPreconnected_univ.subset_or_subset (aRc false) (aRc true) hFd hFc with h | h
    · cases b
      · exact h
      · exact (disjoint_left.mp hFd (h (mem_univ _)) hstart).elim
    · cases b
      · exact (disjoint_left.mp hFd hstart (h (mem_univ _))).elim
      · exact h
  intro z hz he
  exact kH (a := ⟨z, hz.1, he⟩) (mem_univ _)
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
private def gZx (i : Bool) (p : P2) : C3 :=
  ((p.2, if i then -p.2 else p.2), p.1)
private theorem ngJ (i : Bool) {p : P2} (hp : p ∈ source) : gZx i p ∈ iG := by
  cases i
  · exact ⟨⟨hp.2, hp.2⟩, hp.1⟩
  · refine ⟨⟨hp.2, ?_⟩, hp.1⟩
    change -1 ≤ -p.2 ∧ -p.2 ≤ 1
    constructor <;> linarith [hp.2.1, hp.2.2]
theorem ksQ
    {A X : Type*} {S : Set A} {f : A → X} {τ : C3 → X}
    (c : Bool → P2 → A) (hcS : ∀ i, MapsTo (c i) source S)
    (hdis : Disjoint (c false '' source) (c true '' source))
    (hτ : InjOn τ iG)
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (kL : S ∩ f ⁻¹' (τ '' iG) = c false '' source ∪ c true '' source) (i : Bool) :
    (c i '' source) ∩ aac f S = c i '' arm 0 := by
  have aer (k : Bool) (p : P2) (hp : p ∈ source) : f (c k p) = τ (gZx k p) := by
    cases k
    · exact h0 p hp
    · exact h1 p hp
  apply Subset.antisymm
  · rintro x ⟨⟨p, hp, rfl⟩, _, y, hy, hxy, hne⟩
    have hyU : y ∈ f ⁻¹' (τ '' iG) :=
      ⟨gZx i p, ngJ i hp, (aer i p hp).symm.trans hxy⟩
    have hyc : ∃ (k : Bool) (q : P2), q ∈ source ∧ c k q = y := by
      rcases kL.subset ⟨hy, hyU⟩ with ⟨q, hq, he⟩ | ⟨q, hq, he⟩
      · exact ⟨false, q, hq, he⟩
      · exact ⟨true, q, hq, he⟩
    obtain ⟨k, q, hq, rfl⟩ := hyc
    have he : gZx i p = gZx k q := hτ (ngJ i hp) (ngJ k hq)
      ((aer i p hp).symm.trans (hxy.trans (aer k q hq)))
    have ht := congrArg Prod.snd he
    have hx := congrArg (fun z : C3 ↦ z.1.1) he
    have hv := congrArg (fun z : C3 ↦ z.1.2) he
    change p.1 = q.1 at ht
    change p.2 = q.2 at hx
    have hp0 : p.2 = 0 := by
      cases i <;> cases k
      · exact (hne (congrArg (c false) (Prod.ext ht hx))).elim
      · change p.2 = -q.2 at hv
        linarith
      · change -p.2 = q.2 at hv
        linarith
      · exact (hne (congrArg (c true) (Prod.ext ht hx))).elim
    exact ⟨p, ⟨hp.1, hp0⟩, rfl⟩
  · rintro x ⟨p, hp, rfl⟩
    have hpS : p ∈ source := ⟨hp.1, by rw [hp.2]; norm_num⟩
    refine ⟨⟨p, hpS, rfl⟩, hcS i hpS, c (!i) p, hcS (!i) hpS, ?_, ?_⟩
    · rw [aer i p hpS, aer (!i) p hpS]
      congr 1
      have hp0 : p.2 = 0 := hp.2
      cases i <;> simp [gZx, hp0]
    · intro he
      cases i
      · exact disjoint_left.mp hdis ⟨p, hpS, rfl⟩ ⟨p, hpS, he.symm⟩
      · exact disjoint_left.mp hdis ⟨p, hpS, he.symm⟩ ⟨p, hpS, rfl⟩
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
private theorem rCJ
    {A Q : Set P2} (hA : c8 P2 A Q) (c : P2 → P2)
    (apZ : fF c source) (hci : InjOn c source)
    (hcenter : c '' arm 0 ⊆ Q) : ¬ c '' source ⊆ A := by
  intro hsub
  have aa9 : c8 P2 source bKc :=
    (aa2 (show (0 : ℝ) < 1 by norm_num)).prod
      (aa2 (show (-1 : ℝ) < 1 by norm_num))
  have himage := aa9.image apZ hci
  have hx : ((1 / 2, 0) : P2) ∈ source := by norm_num [source]
  have cm1 : ((1 / 2, 0) : P2) ∈ arm 0 := by norm_num [arm]
  have hn : c (1 / 2, 0) ∉ c '' bKc := by
    rintro ⟨z, hz, heq⟩
    have he := hci (aa9.1 hz) hx heq
    rw [he] at hz
    norm_num [bKc] at hz
  have hi : c (1 / 2, 0) ∈ interior (c '' source) := by
    rw [himage.aYn rfl]
    exact ⟨mem_image_of_mem c hx, hn⟩
  have hf : c (1 / 2, 0) ∈ frontier A := by
    rw [hA.aGR rfl]
    exact hcenter (mem_image_of_mem c cm1)
  exact hf.2 (interior_mono hsub hi)
theorem acA6
    {A B QA QB : Set P2}
    (hA : c8 P2 A QA) (hB : c8 P2 B QB)
    (c : P2 → P2) (apZ : fF c source) (hci : InjOn c source)
    (dtA : c '' source ⊆ A ∪ B)
    (htrace : (c '' source) ∩ (A ∩ B) = c '' arm 0)
    (eda : c '' arm 0 ⊆ QA) (dnT : c '' arm 0 ⊆ QB) :
    ∃ positive : Bool, c '' aow positive ⊆ A ∧
      c '' aow (!positive) ⊆ B := by
  let L := Icc (0 : ℝ) 1 ×ˢ Ico (-1 : ℝ) 0
  let U := Icc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1
  have hLS : L ⊆ source := fun _ hx ↦ ⟨hx.1, hx.2.1, hx.2.2.le.trans (by norm_num)⟩
  have hUS : U ⊆ source := fun _ hx ↦ ⟨hx.1, le_trans (by norm_num) hx.2.1.le, hx.2.2⟩
  have cVl : arm 0 ⊆ source :=
    (cVX false).trans (bNo false)
  have cpg : Disjoint (c '' L) (A ∩ B) := by
    refine disjoint_left.mpr ?_
    rintro z ⟨x, hx, rfl⟩ hAB
    obtain ⟨y, hy, heq⟩ := htrace.subset ⟨mem_image_of_mem c (hLS hx), hAB⟩
    have hxy := hci (cVl hy) (hLS hx) heq
    have hx0 : x.2 = 0 := hxy ▸ hy.2
    exact (ne_of_lt hx.2.2) hx0
  have dIz : Disjoint (c '' U) (A ∩ B) := by
    refine disjoint_left.mpr ?_
    rintro z ⟨x, hx, rfl⟩ hAB
    obtain ⟨y, hy, heq⟩ := htrace.subset ⟨mem_image_of_mem c (hUS hx), hAB⟩
    have hxy := hci (cVl hy) (hUS hx) heq
    have hx0 : x.2 = 0 := hxy ▸ hy.2
    exact (ne_of_gt hx.2.1) hx0
  have efw := bUP
    (((convex_Icc (0 : ℝ) 1).prod (convex_Ico (-1 : ℝ) 0)).isPreconnected.image
      c (apZ.continuousOn.mono hLS)) hA.isCompact.isClosed hB.isCompact.isClosed
      ((image_mono hLS).trans dtA) rfl cpg
  have iOG := bUP
    (((convex_Icc (0 : ℝ) 1).prod (convex_Ioc (0 : ℝ) 1)).isPreconnected.image
      c (apZ.continuousOn.mono hUS)) hA.isCompact.isClosed hB.isCompact.isClosed
      ((image_mono hUS).trans dtA) rfl dIz
  have oL {T : Set P2} (hL : c '' L ⊆ T) (hU : c '' U ⊆ T)
      (hC : c '' arm 0 ⊆ T) : c '' source ⊆ T := by
    rintro z ⟨x, hx, rfl⟩
    rcases lt_trichotomy x.2 0 with hneg | hzero | hpos
    · exact hL ⟨x, ⟨hx.1, hx.2.1, hneg⟩, rfl⟩
    · exact hC ⟨x, ⟨hx.1, hzero⟩, rfl⟩
    · exact hU ⟨x, ⟨hx.1, hpos, hx.2.2⟩, rfl⟩
  have cok {T : Set P2} (hL : c '' L ⊆ T) (hC : c '' arm 0 ⊆ T) :
      c '' aow false ⊆ T := by
    rintro z ⟨x, hx, rfl⟩
    rcases hx.2.2.eq_or_lt with hzero | hneg
    · exact hC ⟨x, ⟨hx.1, hzero⟩, rfl⟩
    · exact hL ⟨x, ⟨hx.1, hx.2.1, hneg⟩, rfl⟩
  have dVP {T : Set P2} (hU : c '' U ⊆ T) (hC : c '' arm 0 ⊆ T) :
      c '' aow true ⊆ T := by
    rintro z ⟨x, hx, rfl⟩
    rcases hx.2.1.eq_or_lt with hzero | hpos
    · exact hC ⟨x, ⟨hx.1, hzero.symm⟩, rfl⟩
    · exact hU ⟨x, ⟨hx.1, hpos, hx.2.2⟩, rfl⟩
  have hCA := eda.trans hA.1
  have hCB := dnT.trans hB.1
  rcases efw with hLA | hLB <;> rcases iOG with hUA | hUB
  · exact False.elim (rCJ hA c apZ hci
      eda (oL hLA hUA hCA))
  · exact ⟨false, cok hLA hCA, dVP hUB hCB⟩
  · exact ⟨true, dVP hUA hCA, cok hLB hCB⟩
  · exact False.elim (rCJ hB c apZ hci
      dnT (oL hLB hUB hCB))
end PoincareMT.aY.dO.aef
end
section
open Set Geometry Topology wZ
namespace PoincareMT.aY.dO
local notation "V" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem acxT {x : V} (hx : x ∈ Ann) :
    ∃ H : Qb V V,
      x ∈ H.source ∧ H x = 0 ∧
      k7 H H.source ∧
      k7 H.symm H.target ∧
      ∀ y ∈ H.source, (H y).2 = depth 8 y - depth 8 x := by
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨e, hes, hev, cdb⟩ := iSx
    (L := (8 : ℝ)) (d := (3 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have da1 := (gXs (L := (8 : ℝ)) (d := (1 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)).symm.subset hx
  obtain ⟨⟨z, t⟩, hxt⟩ := da1
  obtain ⟨b, hb⟩ := AddCircle.m6a (4 * (8 : ℝ)) z
  let a : ℝ := if b then 0 else (4 * (8 : ℝ)) / 2
  let Q := (AddCircle.openPartialHomeomorphCoe (4 * (8 : ℝ)) a).prod
    (OpenPartialHomeomorph.refl ℝ)
  let E := Q.trans e
  let p : V := ((AddCircle.openPartialHomeomorphCoe (4 * (8 : ℝ)) a).symm z, t)
  have hpQ : p ∈ Q.source :=
    ⟨(AddCircle.openPartialHomeomorphCoe (4 * (8 : ℝ)) a).map_target hb, mem_univ _⟩
  have hQp : Q p = (z, (t : ℝ)) := by
    apply Prod.ext
    · exact (AddCircle.openPartialHomeomorphCoe (4 * (8 : ℝ)) a).right_inv hb
    · rfl
  have hpE : p ∈ E.source := by
    refine ⟨hpQ, ?_⟩
    change Q p ∈ e.source
    rw [hQp, hes]
    exact ⟨mem_univ _, by constructor <;> linarith [t.property.1, t.property.2]⟩
  have hEp : E p = x := by
    change e (Q p) = x
    rw [hQp, hev]
    exact hxt
  have hxE : x ∈ E.target := hEp ▸ E.map_source hpE
  have rBI : E ∈ jz V := cdb a
  have ahb (y : V) (hy : y ∈ E.target) : (E.symm y).2 = depth 8 y := by
    have hp := E.map_target hy
    have ht : (E.symm y).2 ∈ Ioo (-(3 / 2 : ℝ)) (3 / 2 : ℝ) := by
      have hh := hp.2
      rw [hes] at hh
      exact hh.2
    have oT : 4 * |(E.symm y).2| < (8 : ℝ) := by
      have hh := abs_lt.mpr ht
      linarith
    have hvalue : E (E.symm y) =
        aen 8 (by norm_num)
          (((E.symm y).1 : Qe (4 * (8 : ℝ))), (E.symm y).2) := by
      change e (Q (E.symm y)) = _
      rw [hev]
      rfl
    calc
      (E.symm y).2 = depth 8 (E (E.symm y)) := by
        rw [hvalue, bpu (by norm_num) oT]
      _ = depth 8 y := congrArg (depth 8) (E.right_inv hy)
  let A := ContinuousAffineEquiv.constVAdd ℝ V (-(E.symm x))
  let H := E.symm.trans A.toHomeomorph.toOpenPartialHomeomorph
  have hHs : H.source = E.target := by
    change E.target ∩ E.symm ⁻¹' (univ : Set V) = E.target
    rw [preimage_univ, inter_univ]
  refine ⟨H, hHs.symm.subset hxE, ?_,
    (adV A.toContinuousAffineMap isOpen_univ).comp rBI.2,
    rBI.1.comp (adV A.symm.toContinuousAffineMap isOpen_univ), ?_⟩
  · change -E.symm x + E.symm x = 0
    exact neg_add_cancel _
  · intro y hy
    change -(E.symm x).2 + (E.symm y).2 = _
    rw [ahb x hxE, ahb y (hHs.subset hy)]
    ring
theorem rBH {x : V} (hx : x ∈ Ann)
    (lW : depth 8 x = -1 ∨ depth 8 x = 1) :
    ∃ (H : Qb V V) (B : V →ₗ[ℝ] ℝ),
      x ∈ H.source ∧ H x = 0 ∧ B ≠ 0 ∧
      k7 H H.source ∧
      k7 H.symm H.target ∧
      (∀ y ∈ H.source, y ∈ Ann ↔ 0 ≤ B (H y)) ∧
      ∀ y ∈ H.source, (depth 8 y = -1 ∨ depth 8 y = 1) ↔ B (H y) = 0 := by
  obtain ⟨G, hxG, hGx, hG, hGi, ahb⟩ := acxT hx
  rcases lW with hxneg | hxpos
  · let U : Set V := {y | depth 8 y < 0}
    have hU : IsOpen U := isOpen_lt (f87 8) continuous_const
    let H := G.restrOpen U hU
    let B : V →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ
    have hxU : x ∈ U := by change depth 8 x < 0; rw [hxneg]; norm_num
    refine ⟨H, B, ⟨hxG, hxU⟩, hGx, ?_,
      hG.mono H.open_source (fun _ hy => hy.1),
      hGi.mono H.open_target (fun _ hy => hy.1), ?_, ?_⟩
    · intro hB
      have h := LinearMap.congr_fun hB ((0 : ℝ), 1)
      norm_num [B] at h
    · intro y hy
      rw [arO]
      have hv : B (H y) = depth 8 y + 1 := by
        change (G y).2 = _
        rw [ahb y hy.1, hxneg]
        ring
      rw [hv]
      have hyU : depth 8 y < 0 := hy.2
      constructor
      · intro hh; linarith [hh.1]
      · intro hh; constructor <;> linarith
    · intro y hy
      have hv : B (H y) = depth 8 y + 1 := by
        change (G y).2 = _
        rw [ahb y hy.1, hxneg]
        ring
      rw [hv]
      have hyU : depth 8 y < 0 := hy.2
      constructor
      · rintro (hh | hh) <;> linarith
      · intro hh; left; linarith
  · let U : Set V := {y | 0 < depth 8 y}
    have hU : IsOpen U := isOpen_lt continuous_const (f87 8)
    let H := G.restrOpen U hU
    let B : V →ₗ[ℝ] ℝ := -(LinearMap.snd ℝ ℝ ℝ)
    have hxU : x ∈ U := by change 0 < depth 8 x; rw [hxpos]; norm_num
    refine ⟨H, B, ⟨hxG, hxU⟩, hGx, ?_,
      hG.mono H.open_source (fun _ hy => hy.1),
      hGi.mono H.open_target (fun _ hy => hy.1), ?_, ?_⟩
    · intro hB
      have h := LinearMap.congr_fun hB ((0 : ℝ), 1)
      norm_num [B] at h
    · intro y hy
      rw [arO]
      have hv : B (H y) = 1 - depth 8 y := by
        change -(G y).2 = _
        rw [ahb y hy.1, hxpos]
        ring
      rw [hv]
      have hyU : 0 < depth 8 y := hy.2
      constructor
      · intro hh; linarith [hh.2]
      · intro hh; constructor <;> linarith
    · intro y hy
      have hv : B (H y) = 1 - depth 8 y := by
        change -(G y).2 = _
        rw [ahb y hy.1, hxpos]
        ring
      rw [hv]
      have hyU : 0 < depth 8 y := hy.2
      constructor
      · rintro (hh | hh) <;> linarith
      · intro hh; right; linarith
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U M ι : Type*} [Qa U] [Qc ℝ U]
  [Qd M]
  {e : ι → Qb M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem Step.acw4
    {s t : Stage e S f r C} (step : Step s t) {R : Set M}
    (he : PoincareMT.aY.j3 e R) {W : Set M} (hW : IsOpen W)
    {x : t.Carrier} (hxR : x ∈ t.projection ⁻¹' R)
    (hxW : x ∈ frontier (t.projection ⁻¹' R) → t.projection x ∈ W) :
    ∃ (Q : Qb t.Carrier V3)
      (B : Qb s.Carrier V3)
      (a : ℝ) (J : SimplicialComplex ℝ V3),
      x ∈ Q.source ∧ InjOn (step.projection ∘ step.inclusion) Q.source ∧
      (∀ k, (t.charts k).symm.trans Q ∈ jz V3) ∧
      (∀ l, (s.charts l).symm.trans B ∈ jz V3) ∧
      Q.target = B.target ∧
      (∀ y, Q y = B (step.projection (step.inclusion y))) ∧
      MapsTo (step.projection ∘ step.inclusion) Q.source B.source ∧
      EqOn ((step.projection ∘ step.inclusion) ∘ Q.symm) B.symm B.target ∧
      0 < a ∧ J.faces.Finite ∧ J.space = closedBall (Q x) (3 * a) ∧
      J.space ⊆ Q.target ∧ closure (ball (Q x) a) ⊆ ball (Q x) (2 * a) ∧
      closure (ball (Q x) (2 * a)) ⊆ interior J.space ∧
      (x ∈ interior (t.projection ⁻¹' R) →
        Q.source ⊆ interior (t.projection ⁻¹' R)) ∧
      (x ∈ frontier (t.projection ⁻¹' R) → Q.source ⊆ t.projection ⁻¹' W) ∧
      (B.source ⊆ interior (s.projection ⁻¹' R) ∨
        ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
          ell.contLinear v = 1 ∧ ell (Q x) = 0 ∧
          (∀ y ∈ B.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ ell (B y)) ∧
          ∀ y ∈ B.source, y ∈ frontier (s.projection ⁻¹' R) ↔ ell (B y) = 0) := by
  classical
  let V : Set t.Carrier := if x ∈ interior (t.projection ⁻¹' R)
    then interior (t.projection ⁻¹' R) else t.projection ⁻¹' W
  have hV : IsOpen V := by
    dsimp only [V]
    split_ifs
    · exact isOpen_interior
    · exact hW.preimage t.projection.continuous
  have hxV : x ∈ V := by
    dsimp only [V]
    split_ifs with hx
    · exact hx
    · exact hxW ⟨subset_closure hxR, hx⟩
  obtain ⟨Q, B, hxQ, hQV, hinj, hQ, hB, htarget, hval, hmaps, hinv, oq⟩ :=
    step.q7v he hxR hV hxV
  obtain ⟨a, J, ha, hJ, hJs, hJQ, cQ, abo⟩ :=
    SimplicialComplex.ef5 Q.open_target (Q.map_source hxQ)
  refine ⟨Q, B, a, J, hxQ, hinj, hQ, hB, htarget, hval, hmaps, hinv,
    ha, hJ, hJs, hJQ, cQ, abo, ?_, ?_, oq⟩
  · intro hx
    simpa only [V, if_pos hx] using hQV
  · intro hx
    simpa only [V, if_neg hx.2] using hQV
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
variable {U E V M ι : Type*}
  [Qa U] [Qc ℝ U]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
  [Qd M]
  {e : ι → Qb M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem Step.acxA
    {s t : Stage e S f r C} (step : Step s t)
    {K : SimplicialComplex ℝ V} (hK : K.faces.Finite)
    {n : ℕ} (order : Fin n → K.faces) (horder : Function.Bijective order)
    (aeP : ∀ i k, (order k).val ⊂ (order i).val → k < i)
    (P : ℕ → SimplicialComplex ℝ V)
    (hP : ∀ k, P k ≤ K ∧
      (P k).faces = {a | ∃ i : Fin n, i.val < k ∧ (order i).val = a})
    (hsucc : ∀ i : Fin n, (P (i.val + 1)).space = (P i.val).space ∪
      convexHull ℝ ((order i).val : Set V))
    (boundary : Fin n → Bool)
    (Q : Fin n → Qb t.Carrier E)
    (B : Fin n → Qb s.Carrier E)
    (J : Fin n → SimplicialComplex ℝ E)
    (hQ : ∀ i k, (t.charts k).symm.trans (Q i) ∈ jz E)
    (hval : ∀ i z, Q i z = B i (step.projection (step.inclusion z)))
    (hmaps : ∀ i, MapsTo (step.projection ∘ step.inclusion) (Q i).source (B i).source)
    (U : K.faces → Set t.Carrier) (hUQ : ∀ i, U (order i) ⊆ (Q i).source)
    {R wS : Set M} {a3C : Set V}
    (states : ℕ → c5B t K U R wS a3C)
    (motions : ∀ i : Fin n,
      bjO step K (P i.val) (P (i.val + 1)) (states i.val).map
        (Q i) (B i) (J i) U R wS (boundary i))
    (bW0 : ∀ i : Fin n,
      (states (i.val + 1)).map = (motions i).ambient 1 ∘ (states i.val).map)
    (aBd : ∀ i k, i ≤ k → k ≤ n →
      EqOn (states k).map (states i).map (P i).space)
    (hcell : ∀ a : K.faces, InjOn ((step.projection ∘ step.inclusion) ∘ (states n).map)
      (convexHull ℝ (a.val : Set V)))
    {x y : V} (hx : x ∈ K.space) (hy : y ∈ K.space) (hne : x ≠ y)
    (hxy : step.projection (step.inclusion ((states n).map x)) =
      step.projection (step.inclusion ((states n).map y))) :
    ∃ (i k : Fin n) (x' y' : V) (old : (P i.val).faces) (a b : Finset E),
      k < i ∧ ((x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x)) ∧
      x' ∈ intrinsicInterior ℝ (convexHull ℝ ((order i).val : Set V)) ∧
      y' ∈ intrinsicInterior ℝ (convexHull ℝ ((order k).val : Set V)) ∧
      old.val = (order k).val ∧
      (states (i.val + 1)).map = (motions i).ambient 1 ∘ (states i.val).map ∧
      a ∈ (motions i).aJV.faces ∧ a ∉ (motions i).aH3.faces ∧
      b ∈ ((motions i).targets old).faces ∧
      Q i ((states n).map x') ∈ intrinsicInterior ℝ
        (convexHull ℝ ((motions i).coordinates.map 1 '' (a : Set E))) ∧
      B i (step.projection (step.inclusion ((states n).map y'))) ∈
        intrinsicInterior ℝ (convexHull ℝ (b : Set E)) ∧
      a.card ≤ (order i).val.card ∧ b.card ≤ (order k).val.card ∧
      affineSpan ℝ ((motions i).coordinates.map 1 '' (a : Set E) ∪ (b : Set E)) =
        (motions i).plane ∧
      Module.finrank ℝ ((affineSpan ℝ ((motions i).coordinates.map 1 '' (a : Set E)) ⊓
        affineSpan ℝ (b : Set E)).direction) + Module.finrank ℝ (motions i).plane.direction =
        (a.card - 1) + (b.card - 1) := by
  obtain ⟨i, k, x', y', hki, hswap, aGG, bzl, ajL, dFk, hpair⟩ :=
    SimplicialComplex.gTF hK order horder aeP P
      (fun k => (hP k).2) hcell hx hy hne hxy
  let motion := motions i
  have aNA := bW0 i
  let old : (P i.val).faces := ⟨(order k).val, dFk⟩
  have hinj : InjOn (states i.val).map K.space := by
    intro z hz w hw hzw
    have heq : (⟨z, hz⟩ : K.space) = ⟨w, hw⟩ :=
      (states i.val).embedding.injective hzw
    exact congrArg Subtype.val heq
  have hold := aBd i.val n i.isLt.le le_rfl
  have hnext : EqOn (states n).map (motion.ambient 1 ∘ (states i.val).map)
      (P (i.val + 1)).space := by
    intro z hz
    exact (aBd (i.val + 1) n (by omega) le_rfl hz).trans (congrFun aNA z)
  have hxQ : (states i.val).map x' ∈ (Q i).source :=
    hUQ i ((states i.val).retained (order i) (intrinsicInterior_subset aGG))
  obtain ⟨a, b, ha, ha0, hb, hxa, hyb, cLP, cpK, hspan, hrank⟩ :=
    motion.iTV hK (hP i.val).1 (order i).property (hsucc i)
      (states i.val).bnz hinj (hQ i) (hval i) (hmaps i) hold hnext
      (intrinsicInterior_subset aGG) ajL hxQ old (intrinsicInterior_subset bzl) hpair
  exact ⟨i, k, x', y', old, a, b, hki, hswap, aGG, bzl, rfl,
    aNA, ha, ha0, hb, hxa, hyb, cLP, cpK, hspan, hrank⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*}
  [Qa U] [Qc ℝ U]
  [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
  [Qd M]
  {e : ι → Qb M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem bjO.mXs
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V} (hK : K.faces.Finite) (hK₀ : K₀ ≤ K)
    {face : Finset V} (n8 : face ∈ K.faces)
    (hsucc : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V))
    {j ajg : V → t.Carrier} (hj : e5 t.charts j K.space)
    (hji : InjOn j K.space) (gaa : e5 t.charts ajg K.space)
    (hfinal : InjOn ajg K.space)
    {Q : Qb t.Carrier V3}
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ jz V3)
    (hjQ : MapsTo j (convexHull ℝ (face : Set V)) Q.source)
    {B : Qb s.Carrier V3}
    (hB : ∀ k, (s.charts k).symm.trans B ∈ jz V3)
    (hval : ∀ z, Q z = B (step.projection (step.inclusion z)))
    (hmaps : MapsTo (step.projection ∘ step.inclusion) Q.source B.source)
    {J : SimplicialComplex ℝ V3} {U : K.faces → Set t.Carrier}
    {R wS : Set M} {boundary : Bool}
    (motion : bjO step K K₀ K₁ j Q B J U R wS boundary)
    (hold : EqOn ajg j K₀.space)
    (hnext : EqOn ajg (motion.ambient 1 ∘ j) K₁.space)
    (cwQ : ∀ c ∈ K.faces, c.card ≤ 3)
    (A : SimplicialComplex ℝ V) (bXi : ∀ c ∈ A.faces, c.card ≤ 2)
    (old : K₀.faces)
    (hmarked : boundary = true → face ∈ A.faces ∧ old.val ∈ A.faces)
    (hcell : InjOn ((step.projection ∘ step.inclusion) ∘ ajg)
      (convexHull ℝ (old.val : Set V))) :
    ∃ T : Finset (AffineSubspace ℝ (V × V)),
      (∀ L ∈ T, Module.finrank ℝ L.direction ≤ 1) ∧
      ∀ z : V × V, z.1 ∈ convexHull ℝ (face : Set V) → z.1 ∉ K₀.space →
        z.2 ∈ convexHull ℝ (old.val : Set V) →
        step.projection (step.inclusion (ajg z.1)) =
          step.projection (step.inclusion (ajg z.2)) →
        ∃ L ∈ T, z ∈ L := by
  classical
  let p : V → s.Carrier := (step.projection ∘ step.inclusion) ∘ ajg
  have hp : e5 s.charts p K.space :=
    gaa.project step.bbv (step.projection.continuous.comp step.inclusion.continuous)
      step.bxG (fun k x _ => congrFun (step.ci8 k) x)
  let c5C := K.ayT (face : Set V)
  let bZC := K.ayT (old.val : Set V)
  have e3o : c5C.faces.Finite := K.bUR (face : Set V) hK
  have cbP : bZC.faces.Finite := K.bUR (old.val : Set V) hK
  have dWP : c5C.space = convexHull ℝ (face : Set V) :=
    K.fv9 n8
  have fwe : bZC.space = convexHull ℝ (old.val : Set V) :=
    K.fv9 (hK₀ old.property)
  have iUI : c5C.space ⊆ K.space :=
    SimplicialComplex.zV (K.ciX (face : Set V))
  have iUJ : bZC.space ⊆ K.space :=
    SimplicialComplex.zV (K.ciX (old.val : Set V))
  have hpi : InjOn p bZC.space := hcell.mono fwe.subset
  let common : Set V3 :=
    (motion.coordinates.map 1 '' motion.source.space \ motion.bQZ.space) ∩
      (motion.targets old).space
  have agh : common ⊆ motion.support.space := by
    intro w hw
    exact ((motion.e3b old).subset hw.2).2
  obtain ⟨T, hT, hcover⟩ :=
    motion.iQM hK hK₀ n8 hsucc hj hQ cwQ A bXi old hmarked
  obtain ⟨Z, hZ, iMs⟩ :=
    (gaa.restrict_finite c5C e3o iUI).q8L
      c5C e3o bZC cbP (hfinal.mono iUI)
      (hp.restrict_finite bZC cbP iUJ) hpi Q hQ B hB motion.support
      motion.duA motion.cVO motion.gac
      agh T (fun L hL => (hT L hL).2.1)
      (fun w hw => hcover w hw.1.1 hw.1.2 hw.2)
  refine ⟨Z, hZ, ?_⟩
  intro z hx ajL hy hpair
  obtain ⟨hxQ, hyB, heq, _, hsource, hfree, htarget⟩ :=
    motion.iUG hK₀ n8 hsucc hji hjQ hval hmaps
      hold hnext old hx ajL hy hpair
  exact iMs z.1 (dWP.symm.subset hx) z.2 (fwe.symm.subset hy)
    hxQ hyB heq ⟨⟨hsource, hfree⟩, htarget⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
theorem rBO
    {E : Type*} [Qd E] {aqs P L : Set E}
    (hP : Qh P) (hPD : P ⊆ aqs)
    (hL : IsOpen ((Subtype.val : aqs → E) ⁻¹' L)) : Qh (P \ L) := by
  have : CompactSpace P := isCompact_iff_compactSpace.mp hP
  have ho : IsOpen ((Subtype.val : P → E) ⁻¹' L) :=
    hL.preimage (continuous_subtype_val.subtype_mk (fun x ↦ hPD x.property))
  have heq : (Subtype.val : P → E) '' ((Subtype.val : P → E) ⁻¹' L)ᶜ = P \ L := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hn⟩
      exact ⟨⟨x, hx⟩, hn, rfl⟩
  rw [← heq]
  exact ho.isClosed_compl.isCompact.image continuous_subtype_val
theorem arZ.mZJ
    {E X ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qd X] {aqs : Set E} [T2Space X]
    {e : ι → Qb X V3} {f : E → X} {R : Set X} {x y : E}
    (C : arZ e f aqs R x y) (hf : e5 e f aqs)
    {P Q : Set E} (hP : Qh P) (hQ : Qh Q)
    (hPD : P ⊆ aqs) (hQD : Q ⊆ aqs)
    (hiP : InjOn f P) (hiQ : InjOn f Q) (hx : x ∈ P) (hy : y ∈ Q)
    (hxy : f x = f y) {O A : Set X} (hO : IsOpen O) (xQ : f x ∈ O)
    (kL : ∀ z ∈ aqs, f z ∈ O → z ∈ P ∪ Q)
    (hinter : O ∩ (f '' P ∩ f '' Q) = A) :
    ∃ T : Qb X V3,
      f x ∈ T.source ∧ T.source ⊆ O ∧
      (∀ k, (e k).symm.trans T ∈ jz V3) ∧
      (∀ z ∈ T.source, z ∈ f '' P ↔ T z 0 = 0 ∧ z ∈ R) ∧
      (∀ z ∈ T.source, z ∈ f '' Q ↔ T z 1 = 0 ∧ z ∈ R) ∧
      (∀ z ∈ T.source, z ∈ A ↔ z ∈ R ∧ T z 0 = 0 ∧ T z 1 = 0) ∧
      (T.source ⊆ interior R ∨
        ((∀ z ∈ T.source, z ∈ R ↔ 0 ≤ T z 2) ∧
          ∀ z ∈ T.source, z ∈ frontier R ↔ T z 2 = 0)) ∧
      ∃ D : arZ e f aqs R x y, x ∈ D.left ∧ y ∈ D.right ∧
        (T : X → V3) = D.chart ∧ T.source ⊆ D.chart.source := by
  obtain ⟨D, hxL, hyR⟩ := C.mZK
  have hPc : IsClosed (f '' (P \ D.left)) :=
    ((rBO hP hPD D.bEg).image_of_continuousOn
      (hf.continuousOn.mono (sdiff_subset.trans hPD))).isClosed
  have hQc : IsClosed (f '' (Q \ D.right)) :=
    ((rBO hQ hQD D.bEh).image_of_continuousOn
      (hf.continuousOn.mono (sdiff_subset.trans hQD))).isClosed
  let W := O \ (f '' (P \ D.left) ∪ f '' (Q \ D.right))
  have hW : IsOpen W := hO.sdiff (hPc.union hQc)
  have hxW : f x ∈ W := by
    refine ⟨xQ, ?_⟩
    rintro (⟨a, ha, hfa⟩ | ⟨a, ha, hfa⟩)
    · exact ha.2 ((hiP ha.1 hx hfa).symm ▸ hxL)
    · exact ha.2 ((hiQ ha.1 hy (hfa.trans hxy)).symm ▸ hyR)
  have gS5 (z : E) (hz : z ∈ P) (hzW : f z ∈ W) : z ∈ D.left := by
    by_contra hn
    exact hzW.2 (Or.inl ⟨z, ⟨hz, hn⟩, rfl⟩)
  have eY5 (z : E) (hz : z ∈ Q) (hzW : f z ∈ W) : z ∈ D.right := by
    by_contra hn
    exact hzW.2 (Or.inr ⟨z, ⟨hz, hn⟩, rfl⟩)
  have eMu (z : X) (hz : z ∈ W) : z ∈ f '' P ↔ z ∈ f '' D.left := by
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, gS5 a ha hz, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      rcases kL a (D.b7Z ha) hz.1 with hp | hq
      · exact ⟨a, hp, rfl⟩
      · exact (disjoint_left.mp D.disjoint ha (eY5 a hq hz)).elim
  have bgg (z : X) (hz : z ∈ W) : z ∈ f '' Q ↔ z ∈ f '' D.right := by
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, eY5 a ha hz, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      rcases kL a (D.b70 ha) hz.1 with hp | hq
      · exact (disjoint_left.mp D.disjoint (gS5 a hp hz) ha).elim
      · exact ⟨a, hq, rfl⟩
  let T := D.chart.restrOpen W hW
  have hleft (z : X) (hz : z ∈ T.source) :
      z ∈ f '' P ↔ T z 0 = 0 ∧ z ∈ R :=
    (eMu z hz.2).trans (D.blR z hz.1)
  have hright (z : X) (hz : z ∈ T.source) :
      z ∈ f '' Q ↔ T z 1 = 0 ∧ z ∈ R :=
    (bgg z hz.2).trans (D.blS z hz.1)
  refine ⟨T, ⟨D.point, hxW⟩, fun _ hz ↦ hz.2.1, ?_, hleft, hright, ?_, ?_,
    D, hxL, hyR, rfl, fun _ hz ↦ hz.1⟩
  · intro k
    apply (amL _).mpr
    exact ((amL _).mp (D.compatible k)).mono
      ((e k).symm.trans T).open_source (fun _ hz ↦ ⟨hz.1, hz.2.1⟩)
  · intro z hz
    rw [← hinter, mem_inter_iff, mem_inter_iff, hleft z hz, hright z hz]
    exact ⟨fun h ↦ ⟨h.2.1.2, h.2.1.1, h.2.2.1⟩,
      fun h ↦ ⟨hz.2.1, ⟨h.2.1, h.1⟩, h.2.2, h.1⟩⟩
  · rcases D.region with hin | ⟨hr, hfr⟩
    · exact Or.inl (fun _ hz ↦ hin hz.1)
    · exact Or.inr ⟨fun z hz ↦ hr z hz.1, fun z hz ↦ hfr z hz.1⟩
end PoincareMT.aY.dO.Annuli
end
section
set_option maxHeartbeats 800000
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "Circle" => AddCircle (4 * (8 : ℝ))
noncomputable def bjU (x : P2) : P2 :=
  aen 8 (by norm_num) ((x.2 : Circle), x.1)
end PoincareMT.aY.dO
end
section
open Set Geometry aoI
namespace Geometry
variable {E F ι : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
  [FiniteDimensional ℝ F] [Finite ι] [Nonempty ι]
theorem aml.m4G
    {S : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ}
    (M : aml S A q β) (hdim : Module.finrank ℝ E = 3)
    (n : ι → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hP : ∀ i, Function.Injective (P i) ∧ (P i).vH)
    (hpair : Pairwise (fun i j =>
      (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ {q}))
    (adi : S ∩ {x | A x = 0} = ⋃ i, (P i).boundary ℝ)
    {C : Set F} (hC : Qh C) (hcv : Convex ℝ C)
    (hne : (interior C).Nonempty) (fvM : Module.finrank ℝ F = 3)
    (e : S ≃ₜ frontier C) (he : e.f8) :
    ∃ (j : ι) (d s₀ s₁ : Set E) (N : SimplicialComplex ℝ E),
      c8 (ℝ × ℝ) d ((P j).boundary ℝ) ∧
      c8 (ℝ × ℝ) s₀ ((P j).boundary ℝ) ∧
      c8 (ℝ × ℝ) s₁ ((P j).boundary ℝ) ∧
      d ⊆ {x | A x = 0} ∧ d ∩ S = (P j).boundary ℝ ∧
      s₀ ∪ s₁ = S ∧ s₀ ∩ s₁ = (P j).boundary ℝ ∧
      s₀ ∩ d = (P j).boundary ℝ ∧ s₁ ∩ d = (P j).boundary ℝ ∧
      N.faces.Finite ∧ S ∩ {x | A x = 0} = (P j).boundary ℝ ∪ N.space ∧
      d ∩ N.space ⊆ {q} ∧
      N.space = ⋃ i : {i : ι // i ≠ j}, (P i.val).boundary ℝ ∧
      ∃ (e₀ : (s₀ ∪ d : Set E) ≃ₜ frontier (aqr 1))
        (e₁ : (s₁ ∪ d : Set E) ≃ₜ frontier (aqr 1)),
        e₀.f8 ∧ e₁.f8 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨ec⟩ := (P i).blL (hP i).2 (hP i).1
  obtain ⟨x, hxP, hxq⟩ :=
    (dZ1 ((P i).boundary ℝ) ec q).nonempty
  have hx : x ∈ S ∩ {x | A x = 0} :=
    adi.symm.subset (mem_iUnion.mpr ⟨i, hxP⟩)
  have aF3 : x ≠ q := fun h => hxq (mem_singleton_iff.mpr h)
  obtain ⟨v, hv⟩ := M.knD hx aF3
  have hA : A.linear ≠ 0 := by
    intro hz
    rw [hz, LinearMap.zero_apply] at hv
    exact zero_ne_one hv
  let p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
      p.2 ∈ Icc 0 (M.upper p.1)} :=
    ⟨(x, M.upper x), hx, (M.bzr x hx).1, le_rfl⟩
  have hpS : (M.chart p : E) ∈ S :=
    (M.cover.subset (Or.inl (M.chart p).property)).1
  have hpos : 0 < A (M.chart p) := by
    rw [M.height]
    exact M.bVb x hx aF3
  exact Polygon.m4G hdim A hA n P hP q hpair S adi
    ⟨M.chart p, hpS, hpos.ne'⟩ hC hcv hne fvM e he
end Geometry
end
