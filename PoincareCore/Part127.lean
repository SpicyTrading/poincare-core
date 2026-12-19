/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Module.Connected
import PoincareCore.Part119
import PoincareCore.Part120
import PoincareCore.Part121
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => EuclideanSpace
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => NormedSpace
local notation:max "Qf" => IsCompact
local notation:max "Qg" => AddCircle
local notation:max "Qh" => ChartedSpace
local notation:max "Qi" => IsManifold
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
private abbrev E2 := Qc Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private instance : Fact (Module.finrank Real E2 = 1 + 1) := ⟨by simp⟩
theorem zGt
    {a b : Real} (hab : a ≤ b)
    {U : Set (Qc Real (Fin 2))} (hU : IsOpen U)
    (f : Real × sphere (0 : Qc Real (Fin 2)) 1 ->
      Qc Real (Fin 2))
    (hf : ContMDiff (𝓘(Real, Real).prod (𝓡 1)) (𝓡 2) ∞ f)
    (hemb : ∀ t ∈ Icc a b, _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞
      (fun p : sphere (0 : Qc Real (Fin 2)) 1 => f (t, p)))
    (htrace : ∀ t ∈ Icc a b, ∀ p : sphere (0 : Qc Real (Fin 2)) 1,
      f (t, p) ∈ U) :
    ∃ S : Set (Qc Real (Fin 2)), Qf S ∧ S ⊆ U ∧
      ∃ dQ : Real -> Diffeomorph (𝓡 2) (𝓡 2)
        (Qc Real (Fin 2)) (Qc Real (Fin 2)) ∞,
      (∀ x, dQ a x = x) ∧
      ContDiff Real ∞ (fun z : Real × Qc Real (Fin 2) => dQ z.1 z.2) ∧
      (∀ t x, x ∉ S -> dQ t x = x) ∧
      ∀ t ∈ Icc a b, ∀ p : sphere (0 : Qc Real (Fin 2)) 1,
        dQ t (f (a, p)) = f (t, p) := by
  obtain ⟨G, hG, heq⟩ := msM
    (T := Icc a b) isCompact_Icc f hf
  have iIt : ∀ t ∈ Icc a b, _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞
      (fun p : S1 => G (t, p)) := by
    intro t ht
    simpa only [funext (heq t ht)] using hemb t ht
  obtain ⟨e, he, _, _, hei, _, hagree⟩ :=
    msN isCompact_Icc G hG iIt
  obtain ⟨S, hS, hSU, dQ, hi, hs, hfix, aR1⟩ :=
    iIr (isCompact_sphere 0 1) hU
      G hG e he hei (fun t ht x hx => hagree t ht ⟨x, hx⟩) (by
        intro t ht x hx
        simpa only [heq t ht ⟨x, hx⟩] using htrace t ht ⟨x, hx⟩)
  refine ⟨S, hS, hSU, dQ, hi, hs, hfix, fun t ht p => ?_⟩
  simpa only [heq a ⟨le_rfl, hab⟩ p, heq t ht p] using aR1 t ht p p.property
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E3 := Qc Real (Fin 3)
theorem qt5
    {v : E3} (hv : ‖v‖ = 1) (c s : Real) (hs : s ≠ 0)
    (A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞) :
    ∃ g : Hemisphere.Plane v -> E3,
      ContDiff Real ∞ g ∧ Function.Injective g ∧
      (∀ x, Function.Injective (fderiv Real g x)) ∧
      (∀ x, ‖x‖ = 1 -> g x = c • v + (A x : E3)) ∧
      (∀ x, ‖x‖ < 1 -> 0 < (inner Real v (g x) - c) / s) ∧
      (∀ q : Hemisphere.Plane v, ‖q‖ = 1 -> ∀ ρ : Real,
        3 / 4 ≤ ρ -> ρ ≤ 4 / 3 ->
        g (ρ • q) = (c + s * ((1 - ρ ^ 2) / (2 * ρ))) • v + (A q : E3)) ∧
      (∀ x, (Hemisphere.Plane v).orthogonalProjectionOnto (g x) ∈
        A '' closedBall 0 1 ∧ |inner Real v (g x) - c| ≤ 2 * |s|) ∧
      g '' closedBall (0 : Hemisphere.Plane v) 1 =
        Poincare.Geometry.Euclidean.agE hv c s hs A ''
          ((fun p : sphere (0 : E3) 1 => aKu v p • (p : E3)) ''
            {p : sphere (0 : E3) 1 | 0 ≤ inner Real v (p : E3)}) := by
  obtain ⟨k, hk, hki, iIJ, hkb, hkh, hkc, bV5, eAd⟩ :=
    zIY v hv
  let F := Poincare.Geometry.Euclidean.agE hv c s hs A
  let g : Hemisphere.Plane v -> E3 := F ∘ k
  have ju (x : Hemisphere.Plane v) : inner Real v (g x) =
      c + s * inner Real v (k x) :=
    Poincare.Geometry.Euclidean.bKP hv c s hs A (k x)
  have aAt (x : Hemisphere.Plane v) :
      (Hemisphere.Plane v).orthogonalProjectionOnto (g x) =
        A ((Hemisphere.Plane v).orthogonalProjectionOnto (k x)) :=
    Poincare.Geometry.Euclidean.dxg hv c s hs A (k x)
  refine ⟨g, F.contMDiff.contDiff.comp hk, F.injective.comp hki, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hFd : Function.Injective (fderiv Real F (k x)) := by
      have h := (F.mfderivToContinuousLinearEquiv (by simp) (k x)).injective
      change Function.Injective (mfderiv (𝓡 3) (𝓡 3) F (k x)) at h
      simpa only [mfderiv_eq_fderiv, TangentSpace] using h
    rw [show g = F ∘ k from rfl, fderiv_comp x
      (F.contMDiff.contDiff.differentiable (by simp) (k x))
      (hk.differentiable (by simp) x)]
    exact hFd.comp (iIJ x)
  · intro x hx
    change F (k x) = _
    rw [hkb x hx, Poincare.Geometry.Euclidean.bgG]
    simp [Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property]
  · intro x hx
    rw [ju]
    simpa only [add_sub_cancel_left, mul_div_cancel_left₀ _ hs] using hkh x hx
  · intro q hq ρ hρ hρ1
    change F (k (ρ • q)) = _
    rw [hkc q hq ρ hρ hρ1, Poincare.Geometry.Euclidean.bgG]
    simp [inner_add_right, inner_smul_right, hv,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp q.property]
  · intro x
    constructor
    · rw [aAt]
      exact mem_image_of_mem A (mem_closedBall_zero_iff.mpr (bV5 x).1)
    · rw [ju, add_sub_cancel_left, abs_mul]
      calc
        |s| * |inner Real v (k x)| ≤ |s| * 2 :=
          mul_le_mul_of_nonneg_left (bV5 x).2 (abs_nonneg s)
        _ = 2 * |s| := mul_comm _ _
  · change (F ∘ k) '' closedBall (0 : Hemisphere.Plane v) 1 = _
    rw [image_comp, eAd]
end Poincare.Manifold.kG
end
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aa8.ab6v
    {X Y ι κ : Type*} [Qb X] [Qb Y]
    {e : ι → Qa X V3}
    {d : κ → Qa Y V3} {R : Set X} {T : Set Y}
    {f : C(R, T)} (hf : aa8 e d f)
    (hinj : IsLocallyInjective f) (x : R) (hx : (x : X) ∈ interior R) :
    (f x : Y) ∈ interior (range (fun y : R => (f y : Y))) := by
  classical
  obtain ⟨W, hW, hxW, hiW⟩ := hinj x
  obtain ⟨i, j, K, V, F, _, hV, hxV, _, hVi, hVK, _, _, hF, hvalue⟩ :=
    hf.coordinates x (mem_univ _)
  obtain ⟨A, hA, hAV⟩ := isOpen_induced_iff.mp (hV.inter hW)
  let O := interior R ∩ A
  have hO : IsOpen O := isOpen_interior.inter hA
  have hsource (y : X) (hy : y ∈ O) : y ∈ (e i).source := by
    have i1U : (⟨y, interior_subset hy.1⟩ : R) ∈ V ∩ W := by
      rw [← hAV]
      exact hy.2
    exact hVi i1U.1
  have b0w : O ⊆ (e i).source := fun y hy => hsource y hy
  let U := (e i) '' O
  have hU : IsOpen U := (e i).isOpen_image_of_subset_source hO b0w
  have zF (y : X) (hy : y ∈ O) :
      (f ⟨y, interior_subset hy.1⟩ : Y) ∈ (d j).source ∧
        F (e i y) = d j (f ⟨y, interior_subset hy.1⟩) := by
    have i1U : (⟨y, interior_subset hy.1⟩ : R) ∈ V ∩ W := by
      rw [← hAV]
      exact hy.2
    exact hvalue ⟨y, interior_subset hy.1⟩ (hsource y hy)
      (hVK ⟨⟨y, interior_subset hy.1⟩, i1U.1, rfl⟩)
  have hUK : U ⊆ K.space := by
    rintro z ⟨y, hy, rfl⟩
    have i1U : (⟨y, interior_subset hy.1⟩ : R) ∈ V ∩ W := by
      rw [← hAV]
      exact hy.2
    exact hVK ⟨⟨y, interior_subset hy.1⟩, i1U.1, rfl⟩
  have awv : InjOn F U := by
    rintro z ⟨y, hy, rfl⟩ w ⟨v, hv, rfl⟩ heq
    have hfy : (f ⟨y, interior_subset hy.1⟩ : Y) = f ⟨v, interior_subset hv.1⟩ :=
      (d j).injOn (zF y hy).1 (zF v hv).1
        ((zF y hy).2.symm.trans (heq.trans (zF v hv).2))
    have hyW : (⟨y, interior_subset hy.1⟩ : R) ∈ W := by
      have h : (⟨y, interior_subset hy.1⟩ : R) ∈ V ∩ W := by
        rw [← hAV]
        exact hy.2
      exact h.2
    have hvW : (⟨v, interior_subset hv.1⟩ : R) ∈ W := by
      have h : (⟨v, interior_subset hv.1⟩ : R) ∈ V ∩ W := by
        rw [← hAV]
        exact hv.2
      exact h.2
    exact congrArg (fun y : R => e i y) (hiW hyW hvW (Subtype.ext hfy))
  have duP : IsOpen (F '' U) :=
    (hF.c4Q hU
      (hU.subset_interior_iff.mpr hUK)).nb2 rfl awv
  have hFt : F '' U ⊆ (d j).target := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [(zF y hy).2]
    exact (d j).map_source (zF y hy).1
  have hopen : IsOpen ((d j).symm '' (F '' U)) :=
    (d j).symm.isOpen_image_of_subset_source duP hFt
  have hsub : (d j).symm '' (F '' U) ⊆ range (fun y : R => (f y : Y)) := by
    rintro _ ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    rw [(zF y hy).2, (d j).left_inv (zF y hy).1]
    exact mem_range_self _
  have xQ : (x : X) ∈ O := ⟨hx, by
    have h : x ∈ V ∩ W := ⟨hxV, hxW⟩
    rw [← hAV] at h
    exact h⟩
  apply (interior_mono hsub)
  rw [hopen.interior_eq]
  refine ⟨F (e i x), ⟨e i x, ⟨x, xQ, rfl⟩, rfl⟩, ?_⟩
  rw [(zF x xQ).2, (d j).left_inv (zF x xQ).1]
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.acr
theorem abUP
    {X E ι : Type*} [Qb X]
    [Qd E] [Qe ℝ E] [FiniteDimensional ℝ E]
    (e : ι → Qa X E)
    (p : ℝ) [Fact (0 < p)] {R : Set X} (q : R → Qg p)
    {a b theta d : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (lX : theta = a ∨ theta = b) (hd : (d : Qg p) = (theta : Qg p))
    (psi ell : E →ᴬ[ℝ] ℝ) (u v : E) (T : Qa X E)
    (hpu : psi.contLinear u = 1) (hlv : ell.contLinear v = 1)
    (hpv : psi.contLinear v = 0) {x : X} (hx : x ∈ T.source)
    (hpx : psi (T x) = 0) (hlx : ell (T x) = 0)
    (hT : ∀ i, (e i).symm.trans T ∈ jz E)
    (hR : ∀ y ∈ T.source, y ∈ R ↔ 0 ≤ psi (T y))
    (hB : ∀ y ∈ T.source, y ∈ frontier R ↔ psi (T y) = 0)
    (hq : ∀ y : R, (y : X) ∈ T.source → q y = ((ell (T y) + d : ℝ) : Qg p)) :
    ∃ (lambda : E →ᴬ[ℝ] ℝ) (v' : E) (G : Qa X E),
      psi.contLinear v' = 0 ∧ lambda.contLinear v' = 1 ∧
      x ∈ G.source ∧ G.source ⊆ T.source ∧ psi (G x) = 0 ∧
      (∀ i, (e i).symm.trans G ∈ jz E) ∧
      (∀ y ∈ G.source, psi (T y) = 0 → ell (T y) = 0 → G y = T y) ∧
      (∀ y ∈ G.source,
        (∃ hy : y ∈ R, q ⟨y, hy⟩ ∈ AddCircle.nV p a b) ↔
          0 ≤ psi (G y)) ∧
      (∀ y ∈ G.source,
        (y ∈ frontier R ∧ ∃ hy : y ∈ R, q ⟨y, hy⟩ ∈ AddCircle.nV p a b) ↔
          psi (G y) = 0 ∧ 0 ≤ lambda (G y)) ∧
      ∀ y ∈ G.source,
        (∃ hy : y ∈ R, q ⟨y, hy⟩ = (theta : Qg p)) ↔
          psi (G y) = 0 ∧ lambda (G y) ≤ 0 := by
  classical
  let m := min a (min (p - b) (b - a))
  let eta := m / 2
  have hm : 0 < m := lt_min ha (lt_min (sub_pos.mpr hb) (sub_pos.mpr hab))
  have jh : 0 < eta := half_pos hm
  have dEX : eta < m := half_lt_self hm
  have hea : eta < a := dEX.trans_le (min_le_left _ _)
  have heb : eta < p - b :=
    dEX.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have rny : eta < b - a :=
    dEX.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let W : Set E := ell ⁻¹' Ioo (-eta) eta
  have hW : IsOpen W := isOpen_Ioo.preimage ell.continuous
  let I := OpenPartialHomeomorph.ofSet W hW
  let T' := T.trans I
  have hxT : x ∈ T'.source := by
    refine ⟨hx, ?_⟩
    change ell (T x) ∈ Ioo (-eta) eta
    rw [hlx]
    exact ⟨neg_neg_of_pos jh, jh⟩
  have hI : I ∈ jz E :=
    ⟨adV (ContinuousAffineMap.id ℝ E) hW,
      adV (ContinuousAffineMap.id ℝ E) hW⟩
  have hT' (i : ι) : (e i).symm.trans T' ∈ jz E := by
    simpa only [T', OpenPartialHomeomorph.trans_assoc] using
      (jz E).trans (hT i) hI
  let eps : ℝ := if theta = a then 1 else -1
  have oQ : eps = 1 ∨ eps = -1 := by unfold eps; split_ifs <;> simp
  have jYF : eps * eps = 1 := by rcases oQ with h | h <;> rw [h] <;> norm_num
  have m7T : eps ≠ 0 := by rcases oQ with h | h <;> rw [h] <;> norm_num
  let lambda : E →ᴬ[ℝ] ℝ := eps • ell
  have gcN (z : E) : lambda z = 0 ↔ ell z = 0 := by
    change eps * ell z = 0 ↔ _
    simp only [mul_eq_zero, m7T, false_or]
  have koZ : lambda.contLinear (eps • v) = 1 := by
    change eps * ell.contLinear (eps • v) = 1
    rw [map_smul, smul_eq_mul, hlv, mul_one, jYF]
  have c4G : psi.contLinear (eps • v) = 0 := by rw [map_smul, hpv, smul_zero]
  have hrep (y : X) (hy : y ∈ T'.source) : ell (T' y) + theta ∈ Ico (0 : ℝ) p := by
    have hyW : ell (T' y) ∈ Ioo (-eta) eta := hy.2
    rcases lX with rfl | rfl
    · constructor <;> linarith [hyW.1, hyW.2]
    · constructor <;> linarith [hyW.1, hyW.2]
  have hq' (y : R) (hy : (y : X) ∈ T'.source) :
      q y = ((ell (T' y) + theta : ℝ) : Qg p) := by
    change q y = ((ell (T y) + theta : ℝ) : AddCircle p)
    rw [hq y hy.1, AddCircle.coe_add, hd, ← AddCircle.coe_add]
  have cYQ (y : R) (hy : (y : X) ∈ T'.source) :
      q y ∈ AddCircle.nV p a b ↔ 0 ≤ lambda (T' y) := by
    rw [hq' y hy, AddCircle.dve p ha.le hb (hrep y hy)]
    have hyW : ell (T' y) ∈ Ioo (-eta) eta := hy.2
    change (a ≤ ell (T' y) + theta ∧ ell (T' y) + theta ≤ b) ↔ 0 ≤ eps * ell (T' y)
    rcases lX with rfl | rfl
    · simp only [eps, if_true, one_mul]
      constructor
      · intro h; linarith [h.1]
      · intro h; constructor <;> linarith [hyW.2]
    · have hne : theta ≠ a := ne_of_gt hab
      simp only [eps, if_neg hne, neg_one_mul]
      constructor
      · intro h; linarith [h.2]
      · intro h; constructor <;> linarith [hyW.1]
  have ajO (y : R) (hy : (y : X) ∈ T'.source) :
      q y = (theta : Qg p) ↔ lambda (T' y) = 0 := by
    have m7U : theta ∈ Ico (0 : ℝ) (0 + p) := by
      rcases lX with rfl | rfl <;> constructor <;> linarith
    have hyI : ell (T' y) + theta ∈ Ico (0 : ℝ) (0 + p) := by
      simpa only [zero_add] using hrep y hy
    rw [hq' y hy, AddCircle.coe_eq_coe_iff_of_mem_Ico hyI m7U, gcN]
    exact add_eq_right
  obtain ⟨G, hGs, hG, hfix, afR, hold, hnew⟩ :=
    rnz e T' hT' psi lambda u (eps • v) hpu koZ c4G
  have cgl : G.source ⊆ T.source := fun _ hy => (hGs.subset hy).1
  have dZZ : psi (T' x) = 0 := hpx
  have iZx : lambda (T' x) = 0 := (gcN _).mpr hlx
  have hdomain (y : X) (hy : y ∈ T'.source) :
      (∃ hyR : y ∈ R, q ⟨y, hyR⟩ ∈ AddCircle.nV p a b) ↔
        0 ≤ psi (T' y) ∧ 0 ≤ lambda (T' y) := by
    constructor
    · rintro ⟨hyR, hqR⟩
      exact ⟨(hR y hy.1).mp hyR, (cYQ ⟨y, hyR⟩ hy).mp hqR⟩
    · rintro ⟨hp, hl⟩
      have hyR := (hR y hy.1).mpr hp
      exact ⟨hyR, (cYQ ⟨y, hyR⟩ hy).mpr hl⟩
  refine ⟨lambda, eps • v, G, c4G, koZ, hGs.symm.subset hxT, cgl, ?_, hG, ?_, ?_, ?_, ?_⟩
  · rw [hfix x dZZ iZx]
    exact dZZ
  · intro y _ hp hl
    exact hfix y hp ((gcN _).mpr hl)
  · intro y hy
    exact (hdomain y (hGs.subset hy)).trans (afR y)
  · intro y hy
    have hy' := hGs.subset hy
    rw [hB y hy'.1, hdomain y hy']
    have aap : psi (T y) = psi (T' y) := rfl
    rw [aap]
    exact (show (psi (T' y) = 0 ∧ 0 ≤ psi (T' y) ∧ 0 ≤ lambda (T' y)) ↔
      psi (T' y) = 0 ∧ 0 ≤ lambda (T' y) from
        ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.ge, h.2⟩⟩).trans (hold y)
  · intro y hy
    have hy' := hGs.subset hy
    apply Iff.trans _ (hnew y)
    constructor
    · rintro ⟨hyR, hqR⟩
      exact ⟨(ajO ⟨y, hyR⟩ hy').mp hqR, (hR y hy'.1).mp hyR⟩
    · rintro ⟨hl, hp⟩
      have hyR := (hR y hy'.1).mpr hp
      exact ⟨hyR, (ajO ⟨y, hyR⟩ hy').mpr hl⟩
theorem m7V
    {X E ι : Type*} [Qb X]
    [Qd E] [Qe ℝ E] [FiniteDimensional ℝ E]
    (e : ι → Qa X E)
    (p : ℝ) [Fact (0 < p)] {R : Set X} (q : R → Qg p)
    {c a b theta d : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (lX : theta = a ∨ theta = b) (hd : (d : Qg p) = (theta : Qg p))
    (psi ell : E →ᴬ[ℝ] ℝ) (u v : E) (T : Qa X E)
    (hpu : psi.contLinear u = 1) (hlv : ell.contLinear v = 1)
    (hpv : psi.contLinear v = 0) {x : X} (hx : x ∈ T.source)
    (hpx : psi (T x) = 0) (hlx : ell (T x) = 0)
    (hT : ∀ i, (e i).symm.trans T ∈ jz E)
    (hR : ∀ y ∈ T.source, y ∈ R ↔ 0 ≤ psi (T y))
    (hB : ∀ y ∈ T.source, y ∈ frontier R ↔ psi (T y) = 0)
    (hq : ∀ y : R, (y : X) ∈ T.source → q y = ((ell (T y) + d : ℝ) : Qg p)) :
    ∃ (lambda : E →ᴬ[ℝ] ℝ) (v' : E) (G : Qa X E),
      psi.contLinear v' = 0 ∧ lambda.contLinear v' = 1 ∧
      x ∈ G.source ∧ G.source ⊆ T.source ∧ psi (G x) = 0 ∧
      (∀ i, (e i).symm.trans G ∈ jz E) ∧
      (∀ y ∈ G.source, psi (T y) = 0 → ell (T y) = 0 → G y = T y) ∧
      (∀ y ∈ G.source,
        (∃ hy : y ∈ R, q ⟨y, hy⟩ ∈ AddCircle.nV p a b) ↔
          0 ≤ psi (G y)) ∧
      (∀ y ∈ G.source,
        (y ∈ frontier R ∧ ∃ hy : y ∈ R, q ⟨y, hy⟩ ∈ AddCircle.nV p a b) ↔
          psi (G y) = 0 ∧ 0 ≤ lambda (G y)) ∧
      ∀ y ∈ G.source,
        (∃ hy : y ∈ R, q ⟨y, hy⟩ = (theta : Qg p)) ↔
          psi (G y) = 0 ∧ lambda (G y) ≤ 0 := by
  let q' : R → Qg p := fun y => q y - (c : Qg p)
  have zW (y : R) (t : ℝ) : q' y = ((t - c : ℝ) : Qg p) ↔
      q y = (t : Qg p) := by
    change q y - (c : AddCircle p) = ((t - c : ℝ) : AddCircle p) ↔ _
    rw [AddCircle.coe_sub, sub_left_inj]
  have afn (y : R) : q' y ∈ AddCircle.nV p (a - c) (b - c) ↔
      q y ∈ AddCircle.nV p a b := by
    constructor
    · rintro ⟨t, ht, hty⟩
      refine ⟨t + c, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      exact ((zW y (t + c)).mp (by simpa only [add_sub_cancel_right] using hty.symm)).symm
    · rintro ⟨t, ht, hty⟩
      exact ⟨t - c, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        ((zW y t).mpr hty.symm).symm⟩
  have fKG : theta - c = a - c ∨ theta - c = b - c :=
    lX.imp (fun h => congrArg (fun t => t - c) h)
      (fun h => congrArg (fun t => t - c) h)
  have hd' : ((d - c : ℝ) : Qg p) = ((theta - c : ℝ) : Qg p) := by
    simp only [AddCircle.coe_sub, hd]
  have hq' (y : R) (hy : (y : X) ∈ T.source) :
      q' y = ((ell (T y) + (d - c) : ℝ) : Qg p) := by
    change q y - (c : AddCircle p) = _
    rw [hq y hy, ← AddCircle.coe_sub]
    congr 1
    ring
  obtain ⟨lambda, v', G, c4G, gcO, hxG, hGT, iZy, hG, hfix, hGN, hGB, hGS⟩ :=
    abUP e p q'
      (by linarith : 0 < a - c) (by linarith : a - c < b - c)
      (by linarith : b - c < p) fKG hd' psi ell u v T
      hpu hlv hpv hx hpx hlx hT hR hB hq'
  refine ⟨lambda, v', G, c4G, gcO, hxG, hGT, iZy, hG, hfix, ?_, ?_, ?_⟩
  · intro y hy
    simpa only [afn] using hGN y hy
  · intro y hy
    simpa only [afn] using hGB y hy
  · intro y hy
    simpa only [zW] using hGS y hy
theorem rnA
    {X : Type*} [Qb X] {N S O : Set X}
    (G : Qa X (Fin 3 → ℝ))
    (psi lambda : (Fin 3 → ℝ) →ᴬ[ℝ] ℝ) (u v : Fin 3 → ℝ)
    (hpu : psi.contLinear u = 1) (hpv : psi.contLinear v = 0)
    (hlv : lambda.contLinear v = 1)
    (hN : ∀ y ∈ G.source, y ∈ N ↔ 0 ≤ psi (G y))
    (hS : ∀ y ∈ G.source, y ∈ S ↔ psi (G y) = 0 ∧ lambda (G y) ≤ 0)
    (hO : ∀ y ∈ G.source, y ∈ O ↔ psi (G y) = 0 ∧ 0 ≤ lambda (G y))
    (x : frontier N) (hx : (x : X) ∈ G.source) :
    ∃ T : Qa (frontier N) (ℝ × ℝ),
      x ∈ T.source ∧
      (∀ y ∈ T.source, (y : X) ∈ S ↔ 0 ≤ (T y).2) ∧
      (∀ y ∈ T.source, (y : X) ∈ O ↔ (T y).2 ≤ 0) ∧
      ∀ y ∈ T.source, (y : X) ∈ S ∩ O ↔ (T y).2 = 0 := by
  have hpne : psi.toAffineMap.linear ≠ 0 := by
    intro h
    have hv : psi.toAffineMap.linear u = 1 := hpu
    rw [h] at hv
    norm_num at hv
  obtain ⟨a, r, hra, har, ha⟩ :=
    psi.toAffineMap.ccX (F := Fin 2 → ℝ) hpne (by simp)
  let Q : Set (Fin 3 → ℝ) := {z | psi z = 0}
  let H : Q ≃ₜ (Fin 2 → ℝ) :=
    { toFun := fun z => r z
      invFun := fun z => ⟨a z, ha z⟩
      left_inv := fun z => Subtype.ext (har z.property)
      right_inv := hra
      continuous_toFun := r.continuous.comp continuous_subtype_val
      continuous_invFun := a.continuous.subtype_mk _ }
  have himage : G.IsImage (frontier N) Q :=
    G.aN7 psi hpne hN
  obtain ⟨T0, ko0, _, hT0, _⟩ := himage.kfd x hx
  let ell : (Fin 2 → ℝ) →ᴬ[ℝ] ℝ := -(lambda.comp a)
  let z : Fin 3 → ℝ := G x
  have hz : psi z = 0 := (himage.apply_mem_iff hx).mpr x.property
  have hzv : psi (z + v) = 0 := by
    simpa only [vadd_eq_add, hpv, hz, add_zero, add_comm] using psi.map_vadd z v
  let w : Fin 2 → ℝ := r (z + v) - r z
  have hw : ell.contLinear (-w) = 1 := by
    have hdiff : ell (r (z + v)) - ell (r z) = -1 := by
      change -lambda (a (r (z + v))) - -lambda (a (r z)) = -1
      rw [har hzv, har hz]
      have hval : lambda (z + v) = lambda z + 1 := by
        simpa only [vadd_eq_add, hlv, add_comm] using lambda.map_vadd z v
      rw [hval]
      ring
    have aj7 : ell.contLinear w = -1 := by
      have h := ell.map_vadd (r z) w
      have hsum : w + r z = r (z + v) := sub_add_cancel _ _
      rw [vadd_eq_add, vadd_eq_add, hsum] at h
      linarith
    rw [map_neg, aj7]
    norm_num
  obtain ⟨J, hJ⟩ := ell.m03 (F := ℝ) (-w) hw (by simp)
  let T := (T0.transHomeomorph H).transHomeomorph J
  have hTs : T.source = T0.source := rfl
  have ju (y : frontier N) (hy : y ∈ T.source) :
      (T y).2 = -lambda (G y) := by
    change (J (r (T0 y))).2 = _
    rw [hJ]
    change -lambda (a (r (T0 y))) = _
    rw [har (T0 y).property, hT0 y hy]
  have hzero (y : frontier N) (hy : y ∈ T.source) : psi (G y) = 0 := by
    have hyG : (y : X) ∈ G.source := by simpa only [hTs, ko0, mem_preimage] using hy
    exact (himage.apply_mem_iff hyG).mpr y.property
  have zW (y : frontier N) (hy : y ∈ T.source) : (y : X) ∈ S ↔ 0 ≤ (T y).2 := by
    have hyG : (y : X) ∈ G.source := by simpa only [hTs, ko0, mem_preimage] using hy
    rw [hS y hyG, hzero y hy, ju y hy]
    simp only [true_and, neg_nonneg]
  have hold (y : frontier N) (hy : y ∈ T.source) : (y : X) ∈ O ↔ (T y).2 ≤ 0 := by
    have hyG : (y : X) ∈ G.source := by simpa only [hTs, ko0, mem_preimage] using hy
    rw [hO y hyG, hzero y hy, ju y hy]
    simp only [true_and, neg_nonpos]
  refine ⟨T, ?_, zW, hold, ?_⟩
  · simpa only [hTs, ko0, mem_preimage] using hx
  · intro y hy
    change ((y : X) ∈ S ∧ (y : X) ∈ O) ↔ _
    rw [zW y hy, hold y hy]
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
end PoincareMT.aY.acr
end
section
open Set Geometry Topology
open Poincare.Topology.Orientation.ProjectivePlane
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem rAR
    {X E ι : Type*} [Qb X]
    [Qd E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {R N : Set X}
    (hRN : R ⊆ N) (d : ι × N → Qa N V3)
    (hcenter : ∀ i x, x ∈ (d (i, x)).source ↔ (x : X) ∈ (e i).source)
    (hval : ∀ k, (d k : N → V3) = (e k.1) ∘ Subtype.val)
    (cW : frontier ((Subtype.val : N → X) ⁻¹' R) =
      (Subtype.val : N → X) ⁻¹' frontier R)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (x₀ : K.space)
    (f : E → X) (hf : e5 e f K.space)
    (hfi : InjOn f K.space) (hfR : MapsTo f K.space R) :
    ∃ g : E → N, e5 d g K.space ∧ InjOn g K.space ∧
      MapsTo g K.space ((Subtype.val : N → X) ⁻¹' R) ∧
      EqOn ((Subtype.val : N → X) ∘ g) f K.space ∧
      g '' K.space = (Subtype.val : N → X) ⁻¹' (f '' K.space) ∧
      ∀ x ∈ K.space, g x ∈ frontier ((Subtype.val : N → X) ⁻¹' R) ↔
        f x ∈ frontier R := by
  classical
  let g (x : E) : N := if hx : x ∈ K.space then ⟨f x, hRN (hfR hx)⟩
    else ⟨f x₀, hRN (hfR x₀.property)⟩
  have hgf : EqOn ((Subtype.val : N → X) ∘ g) f K.space := by
    intro x hx
    simp only [Function.comp_apply, g, dif_pos hx]
  have hgc : ContinuousOn g K.space := by
    apply IsEmbedding.subtypeVal.continuousOn_iff.mpr
    exact hf.continuousOn.congr (fun x hx => hgf hx)
  have hg : e5 d g K.space := hf.lift d
    (fun i x => (hcenter i x).mpr) (fun k x _ => congrFun (hval k) x)
    K hK hgc hgf
  refine ⟨g, hg, ?_, ?_, hgf, ?_, ?_⟩
  · intro x hx y hy hxy
    apply hfi hx hy
    exact (hgf hx).symm.trans ((congrArg Subtype.val hxy).trans (hgf hy))
  · intro x hx
    change (Subtype.val ∘ g) x ∈ R
    rw [hgf hx]
    exact hfR hx
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hgf hx).symm⟩
    · rintro ⟨x, hx, hxz⟩
      exact ⟨x, hx, Subtype.ext ((hgf hx).trans hxz)⟩
  · intro x hx
    rw [cW]
    change (Subtype.val ∘ g) x ∈ frontier R ↔ f x ∈ frontier R
    rw [hgf hx]
end PoincareMT.aY
end
section
open Set Geometry Topology
open Poincare.Topology.Orientation.ProjectivePlane
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.acvg
    {X : Type*} {ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X}
    (he : j3 e R) (hR : Qf R) :
    ∃ N : Set X, IsOpen N ∧ R ⊆ N ∧ TopologicalSpace.MetrizableSpace N ∧
      ∃ d : ι × N → Qa N V3,
        j3 d ((Subtype.val : N → X) ⁻¹' R) ∧
        (∀ i x, x ∈ (d (i, x)).source ↔ (x : X) ∈ (e i).source) ∧
        (∀ k, MapsTo (Subtype.val : N → X) (d k).source (e k.1).source) ∧
        (∀ k, (d k).target ⊆ (e k.1).target) ∧
        (∀ k, (d k : N → V3) = (e k.1) ∘ Subtype.val) ∧
        (∀ k, EqOn ((Subtype.val : N → X) ∘ (d k).symm)
          (e k.1).symm (d k).target) ∧
        frontier ((Subtype.val : N → X) ⁻¹' R) =
          (Subtype.val : N → X) ⁻¹' frontier R ∧
        interior ((Subtype.val : N → X) ⁻¹' R) =
          (Subtype.val : N → X) ⁻¹' interior R ∧
        Qf ((Subtype.val : N → X) ⁻¹' R) := by
  obtain ⟨N, hN, hRN, _, d7⟩ :=
    OpenPartialHomeomorph.rd7 e he.cover he.compatible
      hR isOpen_univ (subset_univ R)
  have hv : IsLocalHomeomorph (Subtype.val : N → X) :=
    hN.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  obtain ⟨d, ch3, cy7, a8z, bQl, aSG, bzI, c5a⟩ :=
    hv.iQZ e he.cover he.compatible
  have hd : j3 d ((Subtype.val : N → X) ⁻¹' R) :=
    ⟨ch3, c5a, he.closed.preimage hv.continuous,
      hv.khz e d Prod.fst bQl bzI he.halfspace⟩
  have cW : frontier ((Subtype.val : N → X) ⁻¹' R) =
      (Subtype.val : N → X) ⁻¹' frontier R :=
    (hv.isOpenMap.preimage_frontier_eq_frontier_preimage hv.continuous R).symm
  have hint : interior ((Subtype.val : N → X) ⁻¹' R) =
      (Subtype.val : N → X) ⁻¹' interior R :=
    (hv.isOpenMap.preimage_interior_eq_interior_preimage hv.continuous R).symm
  have hcompact : Qf ((Subtype.val : N → X) ⁻¹' R) :=
    IsInducing.subtypeVal.isCompact_preimage' hR (by simpa only [Subtype.range_coe] using hRN)
  exact ⟨N, hN, hRN, d7, d, hd, cy7, a8z, bQl,
    aSG, bzI, cW, hint, hcompact⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
private def rAO : C3 ≃L[ℝ] C3 where
  toFun z := ((z.1.1, z.2), z.1.2)
  invFun z := ((z.1.1, z.2), z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
theorem acuD
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {S T R : Set X} {y : X}
    (B : Qa X V3)
    (hB : ∀ i, (e i).symm.trans B ∈ jz V3)
    (L : V3 ≃ᴬ[ℝ] C3) (hL0 : L 0 = 0) (hy : y ∈ B.source) (hzero : B y = 0)
    (hSR : S ⊆ R) (hTR : T ⊆ R)
    (hR : ∀ z ∈ B.target, B.symm z ∈ R ↔ 0 ≤ (L z).2)
    {A : Set P2} {r : ℝ} (hr : 0 < r) (hA : (0 : P2) ∈ interior A)
    (f : C3 → C3) (hf : fF f (A ×ˢ Icc (0 : ℝ) r))
    (hfi : InjOn f (A ×ˢ Icc (0 : ℝ) r)) (hf0 : f 0 = 0)
    (hfpos : ∀ z ∈ A ×ˢ Icc (0 : ℝ) r, 0 ≤ (f z).2)
    (hfzero : ∀ z ∈ A ×ˢ Icc (0 : ℝ) r, (f z).2 = 0 ↔ z.2 = 0)
    (hfS : ∀ z ∈ A ×ˢ Icc (0 : ℝ) r, B.symm (L.symm (f z)) ∈ S ↔ z.1.2 = 0)
    (hfT : ∀ z ∈ A ×ˢ Icc (0 : ℝ) r, B.symm (L.symm (f z)) ∈ T ↔ z.1.1 = 0) :
    ∃ C : aes e S T y true,
      (∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2) ∧
      ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ frontier R ↔ (C.coordinates z).1.2 = 0 := by
  obtain ⟨D, hDs, hD0, hDz, _, hDi, _, mI0, aNG⟩ :=
    qSh hr hA hf hfi hf0 hfpos hfzero
  let Q := (L.toHomeomorph.toOpenPartialHomeomorph.trans D.symm).trans
    rAO.toHomeomorph.toOpenPartialHomeomorph
  let H := Q.restrOpen B.target B.open_target
  have hHt (z : V3) (hz : z ∈ H.source) : L z ∈ D.target := hz.1.1.2
  have hHw (z : V3) (hz : z ∈ H.source) : D.symm (L z) ∈ D.source := D.map_target (hHt z hz)
  have hvalue (z : V3) : H z =
      (((D.symm (L z)).1.1, (D.symm (L z)).2), (D.symm (L z)).1.2) := rfl
  have kF (z : V3) (hz : z ∈ H.source) : B.symm z ∈ R ↔ 0 ≤ (H z).1.2 := by
    have hh := mI0 (D.symm (L z)) (hHw z hz)
    rw [D.right_inv (hHt z hz)] at hh
    exact (hR z hz.2).trans hh
  have u7 (z : V3) (hz : z ∈ H.source) (hn : 0 ≤ (H z).1.2) :
      D.symm (L z) ∈ A ×ˢ Icc (0 : ℝ) r ∧ f (D.symm (L z)) = L z := by
    have hm := interior_subset (hDs.subset (hHw z hz))
    refine ⟨⟨hm.1, hn, hm.2.2⟩, ?_⟩
    exact (aNG _ (hHw z hz) hn).symm.trans (D.right_inv (hHt z hz))
  have hS (z : V3) (hz : z ∈ H.source) :
      B.symm z ∈ S ↔ (H z).2 = 0 ∧ 0 ≤ (H z).1.2 := by
    constructor
    · intro hs
      have hn := (kF z hz).mp (hSR hs)
      obtain ⟨hm, hfv⟩ := u7 z hz hn
      have hs' := hfS _ hm
      rw [hfv, L.symm_apply_apply] at hs'
      exact ⟨hs'.mp hs, hn⟩
    · rintro ⟨hs, hn⟩
      obtain ⟨hm, hfv⟩ := u7 z hz hn
      have hs' := (hfS _ hm).mpr hs
      simpa only [hfv, L.symm_apply_apply] using hs'
  have hT (z : V3) (hz : z ∈ H.source) :
      B.symm z ∈ T ↔ (H z).1.1 = 0 ∧ 0 ≤ (H z).1.2 := by
    constructor
    · intro ht
      have hn := (kF z hz).mp (hTR ht)
      obtain ⟨hm, hfv⟩ := u7 z hz hn
      have ht' := hfT _ hm
      rw [hfv, L.symm_apply_apply] at ht'
      exact ⟨ht'.mp ht, hn⟩
    · rintro ⟨ht, hn⟩
      obtain ⟨hm, hfv⟩ := u7 z hz hn
      have ht' := (hfT _ hm).mpr ht
      simpa only [hfv, L.symm_apply_apply] using ht'
  have apQ : k7 H H.source := by
    have h0 := hDi.comp (adV L.toContinuousAffineMap isOpen_univ)
    have h1 := (adV
      rAO.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp h0
    exact h1.mono H.open_source (fun _ hz => hz.1)
  have hcenter : B y ∈ H.source := by
    refine ⟨⟨⟨mem_univ _, ?_⟩, mem_univ _⟩, B.map_source hy⟩
    change L (B y) ∈ D.target
    rw [hzero, hL0, ← hDz]
    exact D.map_source hD0
  have c1c : H (B y) = 0 := by
    have hi0 : D.symm 0 = 0 := (congrArg D.symm hDz.symm).trans (D.left_inv hD0)
    rw [hvalue, hzero, hL0, hi0]
    rfl
  let C : aes e S T y true := {
    chart := B
    coordinates := H
    compatible := hB
    a3y := hy
    bnt := hcenter
    center_zero := c1c
    ayI := fun _ hz => hz.2
    bwO := apQ
    bQR := H.ftI apQ
    bnu := by simpa only [true_implies] using hS
    bpz := by simpa only [true_implies] using hT }
  exact ⟨C, kF, C.f60 kF⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem acsC
    {E X ι : Type*} [Qd E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qb X] [T2Space X]
    {e : ι → Qa X (Fin 3 → ℝ)}
    (K G : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hG : G.faces.Finite)
    {g : E → X} (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (S : Set X) (rim : Set E) (lW : Qf rim) (bw5 : rim ⊆ K.space)
    (hGs : G.space = {z | z ∈ K.space ∧ g z ∈ S})
    (fq : ∀ x ∈ G.space ∩ rim,
      Nonempty (aes e S (g '' K.space) (g x) true))
    {z : E → ℝ} (hz : fF z K.space)
    (iJR : ∀ x ∈ K.space, 0 ≤ z x)
    (cUF : ∀ x ∈ K.space, z x = 0 ↔ x ∈ rim)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ε : ℝ) (M H : SimplicialComplex ℝ E),
      0 < ε ∧ ε < δ ∧ M.faces.Finite ∧ H.faces.Finite ∧
      M.space = K.space ∩ {x | z x ≤ ε} ∧
      H.space = G.space ∩ M.space ∧
      rim ⊆ M.space ∧
      (∀ a ∈ H.faces, a.card ≤ 2) ∧
      fF z H.space ∧
      ∃ lines : Finset (AffineSubspace ℝ E),
        (∀ A ∈ lines, Module.finrank ℝ A.direction ≤ 1) ∧
        ∀ x ∈ H.space, ∃ A ∈ lines, x ∈ A := by
  obtain ⟨U, lines, hU, efb, hdim, w8⟩ :=
    acsD K G hK hG hg hgi S rim lW hGs fq
  have hcompact := (K.adC hK).diff hU
  obtain ⟨b, hb, hbound⟩ := hcompact.exists_forall_le'
    (hz.continuousOn.mono sdiff_subset) (by
      intro x hx
      exact lt_of_le_of_ne (iJR x hx.1)
        (fun h => hx.2 (efb ((cUF x hx.1).mp h.symm))))
  let ε := min b δ / 2
  have hε : 0 < ε := half_pos (lt_min hb hδ)
  have hεb : ε < b := (half_lt_self (lt_min hb hδ)).trans_le (min_le_left b δ)
  have hεδ : ε < δ := (half_lt_self (lt_min hb hδ)).trans_le (min_le_right b δ)
  obtain ⟨M, hM, hMs⟩ := hz.mHd ε
  obtain ⟨H, hH, hHs⟩ := G.a2f M hG hM
  have hMU : M.space ⊆ U := by
    intro x hx
    by_contra hn
    obtain ⟨hxK, hxε⟩ := hMs.subset hx
    exact (hεb.trans_le (hbound x ⟨hxK, hn⟩)).not_ge hxε
  have hMK : M.space ⊆ K.space := hMs.subset.trans inter_subset_left
  refine ⟨ε, M, H, hε, hεδ, hM, hH, hMs, hHs, ?_, ?_,
    hz.restrict H hH (hHs.subset.trans (inter_subset_right.trans hMK)),
    lines, hdim, fun x hx => w8 x ⟨(hHs.subset hx).1, hMU (hHs.subset hx).2⟩⟩
  · intro x hx
    exact hMs.symm.subset ⟨bw5 hx, by
      change z x ≤ ε
      rw [(cUF x (bw5 hx)).mpr hx]
      exact hε.le⟩
  · intro a ha
    apply H.cLB lines hdim (fun x hx => ?_) ha
    exact w8 x ⟨(hHs.subset hx).1, hMU (hHs.subset hx).2⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry
theorem e5.rAb
    {E F X ι : Type*} [Qd E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qd F] [Qe ℝ F]
    [FiniteDimensional ℝ F] [Qb X] [T2Space X]
    {e : ι → Qa X F}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : e5 e f K.space) (hinj : InjOn f K.space)
    (Q : Qa X F)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz F)
    (J P : SimplicialComplex ℝ F) (hJ : J.faces.Finite)
    (hJQ : J.space ⊆ Q.target) (hP : P.faces.Finite)
    (hPs : P.space = Q '' (f '' K.space ∩ Q.source) ∩ J.space)
    (hinterior : ∀ x ∈ K.space, f x ∈ Q.source →
      Q (f x) ∈ interior J.space → x ∈ interior K.space)
    {w : F} (hw : w ∈ P.space) (hwJ : w ∈ interior J.space) :
    ∃ d rim : Set F, c8 E d rim ∧ d ⊆ P.space ∧
      w ∈ d \ rim ∧ IsOpen ((Subtype.val : P.space → F) ⁻¹' (d \ rim)) := by
  obtain ⟨g, hg, hgK, hgi, hright, _, himage⟩ :=
    hf.acrX K hK hinj Q hQ J P hJ hJQ hP hPs
  obtain ⟨H, hH, anh⟩ := hg.akI hgi
  let O : Set K.space := (fun x => f x) ⁻¹' (Q.source ∩ Q ⁻¹' interior J.space)
  have hO : IsOpen O := (Q.isOpen_inter_preimage isOpen_interior).preimage
    hf.continuousOn.domRestrict
  have iMV : (⟨g w, hgK hw⟩ : K.space) ∈ O := by
    change f (g w) ∈ Q.source ∧ Q (f (g w)) ∈ interior J.space
    rw [hright w hw]
    exact ⟨Q.map_target (hJQ (interior_subset hwJ)),
      (Q.right_inv (hJQ (interior_subset hwJ))).symm ▸ hwJ⟩
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp hO
  have mEx : g w ∈ U := (Set.ext_iff.mp hUeq ⟨g w, hgK hw⟩).mpr iMV
  have acrY : g w ∈ interior K.space := hinterior _ (hgK hw) iMV.1 iMV.2
  obtain ⟨B, hB, f6Y, rAc, hBU⟩ :=
    (isOpen_interior.inter hU).bYC ⟨acrY, mEx⟩
  have hpair : c8 E B.space (frontier B.space) :=
    dtb (B.adC hB)
      f6Y ⟨g w, rAc⟩ B hB rfl
  have a8c : B.space ⊆ g '' P.space := by
    intro x hx
    have hxK := interior_subset (hBU hx).1
    have xQ : (⟨x, hxK⟩ : K.space) ∈ O :=
      (Set.ext_iff.mp hUeq ⟨x, hxK⟩).mp (hBU hx).2
    exact himage.symm.subset ⟨hxK, xQ.1, interior_subset xQ.2⟩
  let d := P.space ∩ g ⁻¹' B.space
  let rim := P.space ∩ g ⁻¹' frontier B.space
  have hball : c8 E d rim := hH.dHT hpair a8c anh
  have heq : d \ rim = P.space ∩ g ⁻¹' interior B.space := by
    rw [← self_sdiff_frontier B.space]
    ext x
    simp only [d, rim, mem_sdiff, mem_inter_iff, mem_preimage]
    tauto
  refine ⟨d, rim, hball, inter_subset_left, ?_, ?_⟩
  · rw [heq]
    exact ⟨hw, rAc⟩
  · have hpull : (Subtype.val : P.space → F) ⁻¹' (d \ rim) =
        (fun x : P.space => g x) ⁻¹' interior B.space := by
      rw [heq]
      ext x
      simp only [mem_preimage, mem_inter_iff, x.property, true_and]
    rw [hpull]
    exact isOpen_interior.preimage hg.continuousOn.domRestrict
end Geometry
end
section
open Set
namespace Geometry
theorem e5.rzY
    {E F V X ι : Type*} [Qd E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qd F] [Qe ℝ F]
    [FiniteDimensional ℝ F] [Qd V] [Qe ℝ V]
    [FiniteDimensional ℝ V] [Qb X] [T2Space X]
    {e : ι → Qa X V}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    (K : SimplicialComplex ℝ E) (L : SimplicialComplex ℝ F)
    (hK : K.faces.Finite) (hL : L.faces.Finite)
    {f : E → X} {g : F → X}
    (hf : e5 e f K.space) (hg : e5 e g L.space)
    (hfi : InjOn f K.space) (hgi : InjOn g L.space) :
    ∃ (A : SimplicialComplex ℝ E) (B : SimplicialComplex ℝ F) (H : A.space ≃ₜ B.space),
      A.faces.Finite ∧ B.faces.Finite ∧
      A.space = {x | x ∈ K.space ∧ f x ∈ g '' L.space} ∧
      B.space = {y | y ∈ L.space ∧ g y ∈ f '' K.space} ∧
      H.f8 ∧ H.symm.f8 ∧ (∀ x : A.space, f x = g (H x)) ∧
      f '' A.space = f '' K.space ∩ g '' L.space ∧
      g '' B.space = f '' K.space ∩ g '' L.space := by
  classical
  obtain ⟨R, hR, hRs⟩ := hf.acqY he K L hK hL hg
  have fO : InjOn Prod.fst R.space := by
    intro z hz w hw hzw
    obtain ⟨hzK, hzL, hzg⟩ := hRs.subset hz
    obtain ⟨hwK, hwL, hwg⟩ := hRs.subset hw
    exact Prod.ext hzw (hgi hzL hwL (hzg.symm.trans ((congrArg f hzw).trans hwg)))
  have kJ : InjOn Prod.snd R.space := by
    intro z hz w hw hzw
    obtain ⟨hzK, hzL, hzg⟩ := hRs.subset hz
    obtain ⟨hwK, hwL, hwg⟩ := hRs.subset hw
    exact Prod.ext (hfi hzK hwK (hzg.trans ((congrArg g hzw).trans hwg.symm))) hzw
  let first : E × F →ᴬ[ℝ] E := (ContinuousLinearMap.fst ℝ E F).toContinuousAffineMap
  let second : E × F →ᴬ[ℝ] F := (ContinuousLinearMap.snd ℝ E F).toContinuousAffineMap
  have kr6 := R.wY first
  have kr7 := R.wY second
  let A := kr6.afc fO
  let B := kr7.afc kJ
  have hA : A.faces.Finite := kr6.apx fO hR
  have hB : B.faces.Finite := kr7.apx kJ hR
  have hAs : A.space = Prod.fst '' R.space := kr6.akX fO
  have hBs : B.space = Prod.snd '' R.space := kr7.akX kJ
  obtain ⟨H₀, hH₀, f9D⟩ := (kr6.afb hR).akI fO
  obtain ⟨H₁, hH₁, acqZ⟩ := (kr7.afb hR).akI kJ
  let A₀ : R.space ≃ₜ A.space := H₀.trans (Homeomorph.setCongr hAs.symm)
  let B₀ : R.space ≃ₜ B.space := H₁.trans (Homeomorph.setCongr hBs.symm)
  have hA₀ : A₀.f8 := hH₀.trans (Homeomorph.cD4 hAs.symm A hA hAs)
  have hB₀ : B₀.f8 := hH₁.trans (Homeomorph.cD4 hBs.symm B hB hBs)
  have a53 (z : R.space) : (A₀ z : E) = z.val.1 := f9D z
  have a2K (z : R.space) : (B₀ z : F) = z.val.2 := acqZ z
  let H := A₀.symm.trans B₀
  have hH : H.f8 := hA₀.symm.trans hB₀
  have gdh : A.space = {x | x ∈ K.space ∧ f x ∈ g '' L.space} := by
    rw [hAs, hRs]
    ext x
    constructor
    · rintro ⟨z, ⟨hzK, hzL, heq⟩, rfl⟩
      exact ⟨hzK, z.2, hzL, heq.symm⟩
    · rintro ⟨hxK, y, hyL, heq⟩
      exact ⟨(x, y), ⟨hxK, hyL, heq.symm⟩, rfl⟩
  have dHZ : B.space = {y | y ∈ L.space ∧ g y ∈ f '' K.space} := by
    rw [hBs, hRs]
    ext y
    constructor
    · rintro ⟨z, ⟨hzK, hzL, heq⟩, rfl⟩
      exact ⟨hzL, z.1, hzK, heq⟩
    · rintro ⟨hyL, x, hxK, heq⟩
      exact ⟨(x, y), ⟨hxK, hyL, heq⟩, rfl⟩
  refine ⟨A, B, H, hA, hB, gdh, dHZ, hH, hH.symm, ?_, ?_, ?_⟩
  · intro x
    have heq := (hRs.subset (A₀.symm x).property).2.2
    have hx : (A₀.symm x).val.1 = (x : E) :=
      (a53 (A₀.symm x)).symm.trans (congrArg Subtype.val (A₀.apply_symm_apply x))
    change f x = g (B₀ (A₀.symm x))
    rw [a2K, ← hx]
    exact heq
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨mem_image_of_mem f (gdh.subset hy).1, (gdh.subset hy).2⟩
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      exact ⟨y, gdh.symm.subset ⟨hy, hx⟩, rfl⟩
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(dHZ.subset hy).2, mem_image_of_mem g (dHZ.subset hy).1⟩
    · rintro ⟨hx, y, hy, rfl⟩
      exact ⟨y, dHZ.symm.subset ⟨hy, hx⟩, rfl⟩
end Geometry
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
theorem acrk
    {E X : Type*} [Qd E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qb X] [T2Space X]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {g : E → X} (hgc : ContinuousOn g K.space) (hgi : InjOn g K.space)
    {s : Finset E} (hs : s ∈ K.faces)
    (hmax : ∀ t ∈ K.faces, s ⊆ t → t = s)
    {x : E} (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) :
    ∃ W : Set X, IsOpen W ∧ g x ∈ W ∧
      ∀ y ∈ W, y ∈ g '' K.space ↔ y ∈ g '' convexHull ℝ (s : Set E) := by
  obtain ⟨U, hU, fLH, q7, _⟩ :=
    K.rz2 hK hs hmax
  have hxK : x ∈ K.space := K.convexHull_subset_space hs (intrinsicInterior_subset hx)
  have hcompact : Qf (g '' (K.space \ U)) :=
    ((K.adC hK).diff hU).image_of_continuousOn
      (hgc.mono sdiff_subset)
  refine ⟨(g '' (K.space \ U))ᶜ, hcompact.isClosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨z, hz, heq⟩
    exact hz.2 ((hgi hz.1 hxK heq).symm ▸ fLH hx)
  · intro y hy
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzU : z ∈ U := by
        by_contra hn
        exact hy ⟨z, ⟨hz, hn⟩, rfl⟩
      obtain ⟨t, ht, hzt⟩ := mem_space_iff.mp hz
      exact ⟨z, q7 t ht ⟨z, hzt, hzU⟩ ▸ hzt, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact mem_image_of_mem g (K.convexHull_subset_space hs hz)
end Geometry.SimplicialComplex
end
section
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bRq
private theorem ry8
    {X Y : Type*} [Qb X] [Qb Y] [T2Space Y]
    {A : Set X} (hA : Qf A) (f : X → Y) (hf : Continuous f)
    (hi : InjOn f A) :
    ∃ H : A ≃ₜ f '' A, ∀ x : A, (H x : Y) = f x := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  have he := (hf.comp continuous_subtype_val).isClosedEmbedding
    (fun x y hxy => Subtype.ext (hi x.property y.property hxy))
  have himage : range (fun x : A => f x) = f '' A := by
    change range (f ∘ (Subtype.val : A → X)) = _
    rw [range_comp, Subtype.range_coe]
  exact ⟨he.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr himage), fun _ => rfl⟩
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem acnK
    {X ι κ : Type*} [Qb X] [T2Space X] [Finite κ]
    {E : κ → Type*} [∀ i, Qd (E i)]
    [∀ i, Qe ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {e : ι → Qa X V3} {R S : Set X}
    (he : j3 e R) (hR : Qf R)
    (K : ∀ i, SimplicialComplex ℝ (E i)) (hK : ∀ i, (K i).faces.Finite)
    (p : ∀ i, E i × ℝ → X)
    (hp : ∀ i, e5 e (p i) ((K i).space ×ˢ I))
    (hpi : ∀ i, InjOn (p i) ((K i).space ×ˢ I))
    (hcover : (⋃ i, p i '' ((K i).space ×ˢ {0})) = S)
    (H : S × I ≃ₜ R)
    (hvalue : ∀ i (x : (K i).space) (t : I),
      (H (⟨p i (x, 0), hcover ▸ mem_iUnion.mpr
        ⟨i, ⟨(x, 0), ⟨x.property, rfl⟩, rfl⟩⟩⟩, t) : X) = p i (x, t)) :
    ∃ (a : Finset R) (F : X → (a → ℝ × V3))
      (HG : ((F '' S) ×ˢ I) ≃ₜ (F '' R)),
      Continuous F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      (∀ x ∈ R, ∀ y : X, F x = F y → x = y) ∧
      HG.f8 ∧ HG.symm.f8 ∧
      (∀ (x : S) (t : I),
        (HG ⟨(F x, t), ⟨mem_image_of_mem F x.property, t.property⟩⟩ : a → ℝ × V3) =
          F (H (x, t))) ∧
      ∀ x ∈ R, ∃ (i : ι) (V : Set X) (b : (a → ℝ × V3) →ᴬ[ℝ] V3),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (b ∘ F) (e i) V := by
  classical
  let : LocallyCompactSpace X := he.locallyCompactSpace
  obtain ⟨a, c, Q, F, _, hQe, hRQ, hFc, akw, r8, hsep⟩ :=
    OpenPartialHomeomorph.mY0
      e he.compatible he.cover hR isOpen_univ (subset_univ _)
  have aDB : ∀ x ∈ R, ∀ y : X, F x = F y → x = y := by
    intro x hx y hxy
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hRQ hx)
    exact hsep x (mem_iUnion.mpr ⟨i, interior_subset hxi⟩) y hxy
  have acR (i : κ) {x : E i} (hx : x ∈ (K i).space) : p i (x, 0) ∈ S :=
    hcover ▸ mem_iUnion.mpr ⟨i, ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩⟩
  have hpR (i : κ) : MapsTo (p i) ((K i).space ×ˢ I) R := by
    intro z hz
    rw [← hvalue i ⟨z.1, hz.1⟩ ⟨z.2, hz.2⟩]
    exact (H _).property
  have hSR : S ⊆ R := by
    intro x hx
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp (hcover.symm ▸ hx)
    exact hpR i ⟨hz.1, by simpa only [mem_singleton_iff.mp hz.2] using
      (show                (0 : ℝ) ∈ I from ⟨le_rfl, zero_le_one⟩)⟩
  have hS : Qf S := by
    rw [← hcover]
    apply isCompact_iUnion
    intro i
    apply (((K i).adC (hK i)).prod isCompact_singleton).image_of_continuousOn
    exact (hp i).continuousOn.mono (prod_mono Subset.rfl (by
      intro t ht
      rw [mem_singleton_iff.mp ht]
      exact ⟨le_rfl, zero_le_one⟩))
  obtain ⟨HS, hHS⟩ := ry8 hS F hFc
    (fun x hx y _ hxy => aDB x (hSR hx) y hxy)
  obtain ⟨HR, hHR⟩ := ry8 hR F hFc
    (fun x hx y _ hxy => aDB x hx y hxy)
  let HG : ((F '' S) ×ˢ I) ≃ₜ (F '' R) :=
    (Homeomorph.Set.prod (F '' S) I).trans
      ((HS.symm.prodCongr (Homeomorph.refl I)).trans (H.trans HR))
  have hHG (x : S) (t : I) :
      (HG ⟨(F x, t), ⟨mem_image_of_mem F x.property, t.property⟩⟩ : a → ℝ × V3) =
        F (H (x, t)) := by
    have hx : (⟨F x, mem_image_of_mem F x.property⟩ : F '' S) = HS x :=
      Subtype.ext (hHS x).symm
    change (HR (H (HS.symm ⟨F x, _⟩, t)) : a → ℝ × V3) = _
    rw [hx, HS.symm_apply_apply, hHR]
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJI, _⟩, _⟩, _⟩ :=
    aa2 (show (0 : ℝ) < 1 by norm_num)
  have hid : fF (id : ℝ → ℝ) I :=
    ⟨J, hJ, hJI, J.wY (ContinuousAffineMap.id ℝ ℝ)⟩
  have hFp (i : κ) : fF (F ∘ p i) ((K i).space ×ˢ I) := by
    obtain ⟨L, hL, hLs, _⟩ := (K i).bwJ J (hK i) hJ
    rw [hJI] at hLs
    have h := ((hLs.symm ▸ hp i) : e5 e (p i) L.space)
    simpa only [hLs] using h.aQN L hL akw
  let bottom (i : κ) : E i → (a → ℝ × V3) := fun x => F (p i (x, 0))
  have iQk (i : κ) : fF (bottom i) (K i).space := by
    let z : E i →ᴬ[ℝ] (E i × ℝ) :=
      (ContinuousAffineMap.id ℝ (E i)).prod (ContinuousAffineMap.const ℝ (E i) 0)
    have hz : fF z (K i).space :=
      ⟨K i, hK i, rfl, (K i).wY z⟩
    exact (hFp i).comp hz (fun x hx => ⟨hx, le_rfl, zero_le_one⟩)
  let q (i : κ) : E i × ℝ → (a → ℝ × V3) × ℝ := Prod.map (bottom i) id
  have hq (i : κ) : fF (q i) ((K i).space ×ˢ I) :=
    (iQk i).prodMap hid
  have hqi (i : κ) : InjOn (q i) ((K i).space ×ˢ I) := by
    intro x hx y hy hxy
    have dYl : F (p i (x.1, 0)) = F (p i (y.1, 0)) := congrArg Prod.fst hxy
    have hx0 : (x.1, (0 : ℝ)) ∈ (K i).space ×ˢ I := ⟨hx.1, le_rfl, zero_le_one⟩
    have hy0 : (y.1, (0 : ℝ)) ∈ (K i).space ×ˢ I := ⟨hy.1, le_rfl, zero_le_one⟩
    have hp0 := hpi i hx0 hy0 (aDB _ (hpR i hx0) _ dYl)
    apply Prod.ext
    · exact (Prod.mk.inj hp0).1
    · exact congrArg (fun z : (a → ℝ × V3) × ℝ => z.2) hxy
  have eZi : (⋃ i, q i '' ((K i).space ×ˢ I)) = (F '' S) ×ˢ I := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp hz
      exact ⟨mem_image_of_mem F (acR i hx.1), hx.2⟩
    · rintro ⟨⟨x, hx, hFx⟩, ht⟩
      obtain ⟨i, y, hy, hpy⟩ := mem_iUnion.mp (hcover.symm ▸ hx)
      refine mem_iUnion.mpr ⟨i, ⟨(y.1, z.2), ⟨hy.1, ht⟩, ?_⟩⟩
      apply Prod.ext
      · change F (p i (y.1, 0)) = z.1
        have hy0 : y.2 = 0 := hy.2
        rw [← hy0]
        exact (congrArg F hpy).trans hFx
      · rfl
  have ry9 : HG.f8 := by
    apply Homeomorph.acnL HG q
      (fun i => (K i).space ×ˢ I) hq hqi eZi (fun i => F ∘ p i) hFp
    intro i x
    exact (hHG ⟨p i ((x : E i × ℝ).1, 0), acR i x.property.1⟩
      ⟨(x : E i × ℝ).2, x.property.2⟩).trans
      (congrArg F (hvalue i ⟨(x : E i × ℝ).1, x.property.1⟩
        ⟨(x : E i × ℝ).2, x.property.2⟩))
  refine ⟨a, F, HG, hFc, akw, aDB, ry9, ry9.symm, hHG, ?_⟩
  intro x hx
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hRQ hx)
  let b : (a → ℝ × V3) →ᴬ[ℝ] V3 :=
    ((ContinuousLinearMap.snd ℝ ℝ V3).comp (ContinuousLinearMap.proj i)).toContinuousAffineMap
  exact ⟨c i, interior (Q i), b, isOpen_interior, hxi,
    fun y hy => (hQe i (interior_subset hy)).1,
    fun y hy => congrArg Prod.snd (r8 i (interior_subset hy))⟩
end PoincareMT.aY.dO.Annuli.bRq
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qd E] [Qe ℝ E]
  [DecidableEq E] (K : SimplicialComplex ℝ E) [Fintype K.faces]
theorem bHa
    {p : E} (hp : p ∈ K.vertices) {s : Finset E}
    (hs : s ∈ (K.m6 {p}).faces) :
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
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY.ash
open dO.Annuli
variable {E : Type*} [Qd E] [Qe ℝ E]
def d0N (x : E) : ℝ →ᴬ[ℝ] E × ℝ :=
  ContinuousAffineMap.lineMap (0, 1) (x, 0)
@[simp] theorem i3a (x : E) (t : ℝ) :
    d0N x t = (t • x, 1 - t) := by
  simp [d0N, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_module,
    Prod.smul_mk, Prod.mk_add_mk]
theorem rCX (x y : E) (u v : ℝ) :
    d0N x u = d0N y v ↔ u = v ∧ (u = 0 ∨ x = y) := by
  rw [i3a, i3a, Prod.mk.injEq]
  constructor
  · rintro ⟨hxy, huv⟩
    have huv' : u = v := by linarith
    refine ⟨huv', ?_⟩
    by_cases hu : u = 0
    · exact Or.inl hu
    · right
      rw [← huv'] at hxy
      exact (smul_right_injective E hu) hxy
  · rintro ⟨rfl, h | rfl⟩
    · simp [h]
    · exact ⟨rfl, rfl⟩
theorem acB2 (x : E) :
    fF (d0N x) (Icc (0 : ℝ) 1) := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJs, _⟩, _⟩, _⟩ :=
    aa2 (show (0 : ℝ) < 1 by norm_num)
  exact ⟨J, hJ, hJs, J.wY (d0N x)⟩
end PoincareMT.aY.ash
end
section
open Set Geometry unitInterval
namespace PoincareMT.aY.dO
theorem acf2 {q : ℝ → ℝ × ℝ}
    (hq : fF q (Icc 0 1))
    (H : I → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (F : (ℝ × (ℝ × ℝ)) → ℝ × ℝ)
    (hF : ∀ K : SimplicialComplex ℝ (ℝ × ℝ), K.faces.Finite →
      fF F (Icc (0 : ℝ) 1 ×ˢ K.space))
    (hv : ∀ t : I, ∀ x : ℝ × ℝ, F ((t : ℝ), x) = H t x) (t : I) :
    fF (fun x => H t (q x)) (Icc 0 1) := by
  obtain ⟨K, hK, hKs⟩ := hq.a9z
  have acf3 := hq
  obtain ⟨L, hL, hLs, _⟩ := acf3
  have ht : fF (fun _ : ℝ => (t : ℝ)) (Icc 0 1) :=
    ⟨L, hL, hLs, L.wY (ContinuousAffineMap.const ℝ ℝ (t : ℝ))⟩
  have hc := (hF K hK).comp (ht.prod_mk hq) (show MapsTo (fun x => ((t : ℝ), q x))
      (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ K.space) from fun x hx =>
    ⟨t.property, hKs.symm ▸ mem_image_of_mem q hx⟩)
  simpa only [Function.comp_def, hv] using hc
end PoincareMT.aY.dO
end
section
open Set Geometry Topology unitInterval
namespace PoincareMT.aY.br8
theorem acdV
    {E X : Type*}
    [Qd E] [Qe ℝ E] [FiniteDimensional ℝ E]
    [Qb X]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {R : Set X} {eps delta : ℝ} (oQ : 0 < eps) (hed : eps ≤ delta)
    (c : E × ℝ → X)
    (hemb : IsEmbedding (fun z : (K.space ×ˢ Icc (0 : ℝ) delta) => c z))
    (hmap : MapsTo c (K.space ×ˢ Icc (0 : ℝ) delta) R)
    (G : C(R, R))
    (m : (K.space ×ˢ Icc (0 : ℝ) eps) ≃ₜ (K.space ×ˢ Icc (0 : ℝ) eps))
    (hm : m.f8)
    (cQ : ∀ z : (K.space ×ˢ Icc (0 : ℝ) eps),
      (G ⟨c z, hmap ⟨z.property.1, z.property.2.1, z.property.2.2.trans hed⟩⟩ : X) = c (m z))
    (hout : ∀ x : R, (x : X) ∉ c '' (K.space ×ˢ Icc (0 : ℝ) eps) → G x = x) :
    ∃ f : E × ℝ → E × ℝ,
      fF f (K.space ×ˢ Icc (0 : ℝ) delta) ∧
      MapsTo f (K.space ×ˢ Icc (0 : ℝ) delta) (K.space ×ˢ Icc (0 : ℝ) delta) ∧
      ∀ z : (K.space ×ˢ Icc (0 : ℝ) delta),
        c (f z) = (G ⟨c z, hmap z.property⟩ : X) := by
  classical
  let P := K.space ×ˢ Icc (0 : ℝ) eps
  let B := K.space ×ˢ Icc (0 : ℝ) delta
  have hPB : P ⊆ B := fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans hed⟩
  let f (z : E × ℝ) := if hz : z ∈ P then (m ⟨z, hz⟩ : E × ℝ) else z
  have hfP (z : P) : f z = (m z : E × ℝ) := by
    simp only [f, dif_pos z.property]
    rfl
  have bpa (z : E × ℝ) (hz : z ∉ P) : f z = z := by simp only [f, dif_neg hz]
  have hmaps : MapsTo f B B := by
    intro z hz
    by_cases hp : z ∈ P
    · rw [hfP ⟨z, hp⟩]
      exact hPB (m ⟨z, hp⟩).property
    · rw [bpa z hp]
      exact hz
  have oA (z : B) : c (f z) = (G ⟨c z, hmap z.property⟩ : X) := by
    by_cases hp : (z : E × ℝ) ∈ P
    · rw [hfP ⟨z, hp⟩]
      exact (cQ ⟨z, hp⟩).symm
    · have hn : c z ∉ c '' P := by
        rintro ⟨w, hw, heq⟩
        have he : (⟨w, hPB hw⟩ : B) = z := hemb.injective heq
        exact hp ((congrArg Subtype.val he) ▸ hw)
      rw [bpa z hp, hout _ hn]
  let fB : B → B := fun z => ⟨f z, hmaps z.property⟩
  have mJd : Continuous fB := by
    apply hemb.continuous_iff.mpr
    have hcR : Continuous (fun z : B => (⟨c z, hmap z.property⟩ : R)) :=
      hemb.continuous.subtype_mk _
    exact ((continuous_subtype_val.comp G.continuous).comp hcR).congr
      (fun z => (oA z).symm)
  have hfc : ContinuousOn f B := continuousOn_iff_continuous_domRestrict.mpr
    (continuous_subtype_val.comp mJd)
  obtain ⟨J, hJ, hJs⟩ := K.bJ0 hK (oQ.trans_le hed)
  obtain ⟨fm, hfm, hfmv⟩ := hm
  have hid : fF (id : E × ℝ → E × ℝ) J.space :=
    (J.wY (ContinuousAffineMap.id ℝ (E × ℝ))).afb hJ
  have a98 : IsClosed P := (K.adC hK).isClosed.prod isClosed_Icc
  have hf : fF f J.space :=
    hid.rvn J hJ a98 hfm (hJs.symm ▸ hfc)
      (fun z hz => (hfP ⟨z, hz.2⟩).trans (hfmv ⟨z, hz.2⟩))
      (fun z hz => bpa z hz.2)
  exact ⟨f, hJs ▸ hf, hmaps, oA⟩
end PoincareMT.aY.br8
end
section
open Set Metric
namespace PoincareMT.aY.adW
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X (Fin 3 → ℝ)} {D S R M : Set X}
omit [T2Space X] in
theorem contractibleSpace (b : adW e D S) : ContractibleSpace D := by
  let : ContractibleSpace (closedBall (0 : Fin 3 → ℝ) 1) :=
    (convex_closedBall (0 : Fin 3 → ℝ) 1).contractibleSpace
      ⟨0, mem_closedBall_self (by norm_num)⟩
  exact b.parametrization.symm.contractibleSpace
theorem acbg (b : adW e D S)
    (hDR : D ⊆ R) (hMR : M ⊆ R) (hM : IsPreconnected M)
    (hMS : Disjoint M S)
    (hpi : ∀ x : M, Nontrivial (FundamentalGroup M x) ∧
      Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hMR) x)) :
    Disjoint D M := by
  classical
  rw [Set.disjoint_left]
  intro x hxD hxM
  have hxS : x ∉ S := fun hx => Set.disjoint_left.mp hMS hxM hx
  have aga : x ∈ interior D := by
    rw [b.dH8]
    exact ⟨hxD, hxS⟩
  have gb4 : M ⊆ interior D := by
    apply hM.subset_of_closure_inter_subset isOpen_interior ⟨x, hxM, aga⟩
    rw [b.aJn, b.dH8]
    exact fun y hy => ⟨hy.1, fun hyS => Set.disjoint_left.mp hMS hy.2 hyS⟩
  have hMD : M ⊆ D := gb4.trans interior_subset
  let q : C(M, D) := ContinuousMap.inclusion hMD
  let r : C(D, R) := ContinuousMap.inclusion hDR
  let : ContractibleSpace D := b.contractibleSpace
  let xM : M := ⟨x, hxM⟩
  let : Nontrivial (FundamentalGroup M xM) := (hpi xM).1
  obtain ⟨a, c, hac⟩ := exists_pair_ne (FundamentalGroup M xM)
  apply hac
  apply (hpi xM).2
  have hcomp := FundamentalGroup.map_comp_apply q r xM
  exact (hcomp a).trans
    ((congrArg (FundamentalGroup.map r (q xM))
      (Subsingleton.elim (FundamentalGroup.map q xM a)
        (FundamentalGroup.map q xM c))).trans (hcomp c).symm)
end PoincareMT.aY.adW
end
section
open Set Geometry
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.aY
variable {M : Type u} [Qb M] [T2Space M]
  [SecondCountableTopology M] [CompactSpace M]
  [Qh (Qc ℝ (Fin 3)) M]
  {E : Type v} [Qd E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
theorem abS6
    (P : dsW (M := M)) (K : SimplicialComplex ℝ E)
    (hK : AffineIndependent ℝ ((↑) : K.vertices → E)) (hfinite : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
    (alO : ∀ t ∈ K.faces, t.card = 2 → IsConnected (K.aaQ t).space)
    (b3D : ∀ t ∈ K.faces, t.card = 3 → (K.aaQ t).vertices.ncard = 2)
    (gcB : ∀ p : E, {p} ∈ K.faces →
      ∃ f : E → Qc ℝ (Fin 3),
        (K.ags {p}).n9 f ∧
        InjOn f (K.ags {p}).space ∧
        (interior (f '' (K.ags {p}).space)).Nonempty)
    (e : M ≃ₜ K.space) : gQy P := by
  obtain ⟨atlas, bIQ⟩ := Smoothing.abS1
    K hK hfinite hpure alO b3D gcB
  let := atlas
  let := bIQ
  apply (aakt P).mpr
  exact ⟨e.dHE, e.qK7 (𝓡 3) ∞⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.a3B
variable {E V : Type*} [Qd E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qd V] [Qe ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ}
theorem abHF
    (P : Polygon V (n + 3)) (hP : P.vH)
    (bOZ : Function.Injective P) (hdim : Module.finrank ℝ E = 2)
    {r tau : ℝ} (hr : 0 < r) (kB : 0 < tau)
    (F : V × (ℝ × ℝ) → E × ℝ)
    (hF : fF F
      (P.boundary ℝ ×ˢ (Icc (-r) r ×ˢ Icc (-r) r)))
    (awv : InjOn F (P.boundary ℝ ×ˢ (Icc (-r) r ×ˢ Icc (-r) r)))
    (ju : ∀ p ∈ P.boundary ℝ ×ˢ (Icc (-r) r ×ˢ Icc (-r) r),
      (F p).2 = p.2.1) {d : Set E} (hd : Qf d) :
    ∃ epsilon : ℝ, epsilon ∈ Ioo 0 (min r tau) ∧
      ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ Convex ℝ K.space ∧
        d ⊆ interior K.space ∧
        (∀ v ∈ P.boundary ℝ, (F (v, (0, 0))).1 ∈ interior K.space) ∧
        ∃ e : (K.space ×ˢ Icc (-epsilon) epsilon : Set (E × ℝ)) ≃ₜ
            (K.space ×ˢ Icc (-epsilon) epsilon),
          e.f8 ∧
          (∀ p : (K.space ×ˢ Icc (-epsilon) epsilon : Set (E × ℝ)),
            (e p : E × ℝ).2 = (p : E × ℝ).2) ∧
          (∀ p : (K.space ×ˢ Icc (-epsilon) epsilon : Set (E × ℝ)),
            (p : E × ℝ).2 = 0 → e p = p) ∧
          ∀ (p : (K.space ×ˢ Icc (-epsilon) epsilon : Set (E × ℝ)))
            (v : V), v ∈ P.boundary ℝ → (p : E × ℝ).1 = (F (v, (0, 0))).1 →
              (e p : E × ℝ) = F (v, ((p : E × ℝ).2, 0)) := by
  classical
  let B := P.boundary ℝ
  let I : ℝ → Set ℝ := fun s => Icc (-s) s
  let f : V × ℝ → E := fun p => (F (p.1, (0, p.2))).1
  have hzero : (0 : ℝ) ∈ I r := ⟨neg_nonpos.mpr hr.le, hr.le⟩
  have hidB : fF (id : V → V) B :=
    ⟨P.aSn hP, P.bew hP,
      P.a69 hP,
      (P.aSn hP).wY (ContinuousAffineMap.id ℝ V)⟩
  have abHH (s : ℝ) (hs : 0 < s) :
      fF (id : V × ℝ → V × ℝ) (B ×ˢ I s) := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJI, _⟩, _⟩, _⟩ :=
      aa2 (show -s < s by linarith)
    have m4x : fF (id : ℝ → ℝ) (I s) :=
      ⟨J, hJ, hJI, J.wY (ContinuousAffineMap.id ℝ ℝ)⟩
    exact hidB.prodMap m4x
  let a : (V × ℝ) →ᴬ[ℝ] (V × (ℝ × ℝ)) :=
    (ContinuousLinearMap.fst ℝ V ℝ).toContinuousAffineMap.prod
      ((ContinuousAffineMap.const ℝ (V × ℝ) (0 : ℝ)).prod
        (ContinuousLinearMap.snd ℝ V ℝ).toContinuousAffineMap)
  have hf (s : ℝ) (hs : 0 < s) (hsr : s ≤ r) :
      fF f (B ×ˢ I s) := by
    have hmap : MapsTo a (B ×ˢ I s) (B ×ˢ (I r ×ˢ I r)) := by
      intro p hp
      exact ⟨hp.1, hzero, (neg_le_neg hsr).trans hp.2.1, hp.2.2.trans hsr⟩
    exact (hF.comp ((abHH s hs).postcomp a) hmap).postcomp
      (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap
  have hfi : InjOn f (B ×ˢ I r) := by
    intro p hp q hq heq
    have hp' : (p.1, (0, p.2)) ∈ B ×ˢ (I r ×ˢ I r) := ⟨hp.1, hzero, hp.2⟩
    have hq' : (q.1, (0, q.2)) ∈ B ×ˢ (I r ×ˢ I r) := ⟨hq.1, hzero, hq.2⟩
    have kL : F (p.1, (0, p.2)) = F (q.1, (0, q.2)) :=
      Prod.ext heq ((ju _ hp').trans (ju _ hq').symm)
    have hsource := awv hp' hq' kL
    exact Prod.ext (congrArg (fun u : V × (ℝ × ℝ) => u.1) hsource)
      (congrArg (fun u : V × (ℝ × ℝ) => u.2.2) hsource)
  obtain ⟨G, hG, axV⟩ := hF.akI awv
  obtain ⟨g, hg, ag6⟩ := hG.symm
  have gMM (p : V × (ℝ × ℝ)) (hp : p ∈ B ×ˢ (I r ×ˢ I r)) :
      g (F p) = p := by
    rw [← axV ⟨p, hp⟩, ← ag6, G.symm_apply_apply]
  let Z : E × ℝ → ℝ := fun p => (g p).2.2
  have hZ : fF Z (F '' (B ×ˢ (I r ×ˢ I r))) :=
    hg.postcomp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ V (ℝ × ℝ))).toContinuousAffineMap
  obtain ⟨L, hL, biT⟩ := abG7 hZ
  have adx : ∀ p ∈ B ×ˢ (I r ×ˢ I r), ∀ q ∈ B ×ˢ (I r ×ˢ I r),
      |p.2.2 - q.2.2| ≤ L * ‖F p - F q‖ := by
    intro p hp q hq
    have h := biT (F p) (mem_image_of_mem _ hp) (F q) (mem_image_of_mem _ hq)
    simpa only [Z, gMM p hp, gMM q hq] using h
  let R := r / 4
  let W := r / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  have hRW : R < W := by dsimp [R, W]; linarith
  have hWr : W < r := by dsimp [W]; linarith
  have hRr : R < r := hRW.trans hWr
  let N := f '' (B ×ˢ I W)
  let T := f '' (B ×ˢ I R)
  obtain ⟨iYJ, m4y, afAb, ri4⟩ :=
    abE3 P hP bOZ hdim hW hWr (hf r hr le_rfl) hfi
  change IsCompact N at iYJ
  change IsConnected (interior N) at ri4
  have ctR : Qf T :=
    (P.bJ6.prod isCompact_Icc).image_of_continuousOn (hf R hR hRr.le).continuousOn
  have hTN : T ⊆ interior N := by
    rw [m4y]
    rintro _ ⟨⟨v, z⟩, ⟨hv, hz⟩, rfl⟩
    exact ⟨(v, z), ⟨hv, by linarith [hz.1], by linarith [hz.2]⟩, rfl⟩
  have aMf : B ×ˢ I W ⊆ B ×ˢ I r :=
    prod_mono Subset.rfl (fun _ hz => ⟨(neg_le_neg hWr.le).trans hz.1,
      hz.2.trans hWr.le⟩)
  obtain ⟨b, hb, atC⟩ := (hf W hW hWr.le).akI (hfi.mono aMf)
  obtain ⟨j, hj, aOM⟩ := hb.symm
  change fF j N at hj
  have gXb (p : V × ℝ) (hp : p ∈ B ×ˢ I W) : j (f p) = p := by
    rw [← atC ⟨p, hp⟩, ← aOM, b.symm_apply_apply]
  have bXT : MapsTo j N (B ×ˢ I W) := by
    intro x hx
    rw [← aOM ⟨x, hx⟩]
    exact (b.symm ⟨x, hx⟩).property
  have ri5 : MapsTo j N (B ×ˢ I r) := fun x hx => aMf (bXT hx)
  have e3z (x : E) (hx : x ∈ N) : f (j x) = x := by
    rw [← aOM ⟨x, hx⟩, ← atC, b.apply_symm_apply]
  have hji : InjOn j N := by
    intro x hx y hy heq
    rw [← e3z x hx, ← e3z y hy, heq]
  have hNid : fF (id : E → E) N := by
    obtain ⟨Q, hQ, hQN, _⟩ := hj
    exact ⟨Q, hQ, hQN, Q.wY (ContinuousAffineMap.id ℝ E)⟩
  let epsilon := min (min (r / 2) (tau / 2)) (R / (2 * (L + 1)))
  have hepsilon : 0 < epsilon := by dsimp [epsilon]; positivity
  have bxZ : epsilon < r :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have gWS : epsilon < tau :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have zYS : epsilon * (2 * (L + 1)) ≤ R :=
    (le_div_iff₀ (by positivity : 0 < 2 * (L + 1))).mp (min_le_right _ _)
  have cQ : L * ‖((0 : E), (1 : ℝ))‖ * (epsilon / R) < 1 := by
    have hstrict : L * epsilon < R := by nlinarith
    have hdiv : L * epsilon / R < 1 := (div_lt_one hR).mpr hstrict
    simpa only [Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_one,
      max_eq_right zero_le_one, mul_one, mul_div_assoc] using hdiv
  let H := gWT F j R epsilon
  have hH : fF H (N ×ˢ I epsilon) :=
    abEN hF hj ri5 hR hepsilon bxZ.le
  have ri6 (t : ℝ) : InjOn (fun x => H (x, t)) N :=
    abET awv hji ri5 ju hL adx
      hR hepsilon.le bxZ.le cQ t
  have ri7 (x : E) (hx : x ∈ N) : H (x, 0) = x :=
    abEP hR hepsilon.le e3z hx
  have eKW (x : E) (hx : x ∈ N) (hxt : x ∉ T) (t : ℝ) : H (x, t) = x := by
    have hz : R ≤ |(j x).2| := by
      by_contra h
      have hzi : (j x).2 ∈ I R := abs_le.mp (lt_of_not_ge h).le
      exact hxt ⟨j x, ⟨(bXT hx).1, hzi⟩, e3z x hx⟩
    exact abER hR hepsilon.le e3z hx hz t
  have auH (t : ℝ) : EqOn (fun x => H (x, t)) id (frontier N) := by
    intro x hx
    exact eKW x (iYJ.isClosed.frontier_subset hx) (fun h => hx.2 (hTN h)) t
  have bUh : ∀ t ∈ I epsilon, (fun x => H (x, t)) '' N = N :=
    abEM hNid ri4 hepsilon.le H hH
      (fun t _ => ri6 t) (fun t _ => auH t) (fun x hx => ri7 x hx)
  obtain ⟨K, hK, m4z, ri8⟩ :=
    (iYJ.union hd).bYC
  have ri9 : N ⊆ interior K.space := fun x hx => ri8 (Or.inl hx)
  have hNK : N ⊆ K.space := ri9.trans interior_subset
  have hdK : d ⊆ interior K.space := fun x hx => ri8 (Or.inr hx)
  have aTp : (0 : ℝ) ∈ I W := ⟨neg_nonpos.mpr hW.le, hW.le⟩
  have cIz (v : V) (hv : v ∈ B) : (F (v, (0, 0))).1 ∈ N :=
    ⟨(v, 0), ⟨hv, aTp⟩, rfl⟩
  obtain ⟨e, he, a5D, heN, _, iYK⟩ :=
    abHJ K hK hNK ctR hTN
      (show -epsilon < epsilon by linarith) H hH
      (fun p hp hpt => eKW p.1 hp.1 hpt p.2)
      (fun t _ => ri6 t) bUh 0 ri7
  refine ⟨epsilon, ⟨hepsilon, lt_min bxZ gWS⟩,
    K, hK, m4z, hdK, (fun v hv => ri9 (cIz v hv)),
    e, he, a5D, iYK, ?_⟩
  intro p v hv hpv
  have hpN : (p : E × ℝ).1 ∈ N := hpv.symm ▸ cIz v hv
  have hjp : j (p : E × ℝ).1 = (v, 0) := by
    rw [hpv]
    exact gXb (v, 0) ⟨hv, aTp⟩
  rw [heN p hpN]
  apply Prod.ext
  · change (F ((j (p : E × ℝ).1).1,
      (c5N R epsilon (p : E × ℝ).2 (j (p : E × ℝ).1).2,
        (j (p : E × ℝ).1).2))).1 = (F (v, ((p : E × ℝ).2, 0))).1
    rw [hjp, abHd hR hepsilon.le p.property.2]
  · exact (ju (v, ((p : E × ℝ).2, 0))
      ⟨hv, ⟨(neg_le_neg bxZ.le).trans p.property.2.1,
      p.property.2.2.trans bxZ.le⟩, hzero⟩).symm
end PoincareMT.aY.a3B
end
section
open Set Geometry
open scoped BigOperators
namespace Geometry
variable {ι : Type*} [Fintype ι] [Nonempty ι]
  {F : Type*} [Qd F] [Qe ℝ F] [FiniteDimensional ℝ F]
theorem qZY {r : ℝ}
    (cIB : -(Fintype.card ι : ℝ) < r) (cIC : r < Fintype.card ι)
    (hdim : Fintype.card ι = Module.finrank ℝ F + 1) :
    c8 F
      (frontier (Metric.closedBall (0 : ι → ℝ) 1) ∩ {x | ∑ i, x i ≤ r})
      (frontier (Metric.closedBall (0 : ι → ℝ) 1) ∩ {x | ∑ i, x i = r}) := by
  classical
  let T := Metric.closedBall (0 : ι → ℝ) 1
  have hT : Qf T := isCompact_closedBall _ _
  let B (i : ι ⊕ ι) : (ι → ℝ) →ᵃ[ℝ] ℝ :=
    (bwR i).toAffineMap - AffineMap.const ℝ _ 1
  let H := Finset.univ.image B
  have hrep : T = {x | ∀ A ∈ H, A x ≤ 0} := by
    change Metric.closedBall (0 : ι → ℝ) 1 = _
    rw [gb5]
    ext x
    constructor
    · intro hx A hA
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
      exact sub_nonpos.mpr (hx i)
    · intro hx i
      exact sub_nonpos.mp (hx (B i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  obtain ⟨K, hK, hKT⟩ := hT.b3f H hrep
  let L : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
  let A : (ι → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ r - L.toAffineMap
  have heval (x : ι → ℝ) : A x = r - ∑ i, x i := by simp [A, L]
  have hconst (t : ℝ) : A (fun _ => t) = r - (Fintype.card ι : ℝ) * t := by
    simp [heval]
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let z := r / (Fintype.card ι : ℝ)
  have kb3 : -1 < z := (lt_div_iff₀ hcard).mpr (by linarith)
  have mDy : z < 1 := (div_lt_iff₀ hcard).mpr (by linarith)
  have frM : (Fintype.card ι : ℝ) * z = r := by
    dsimp [z]
    field_simp
  have hint (t : ℝ) (bya : -1 < t) (bPg : t < 1) : (fun _ : ι => t) ∈ interior T := by
    apply Metric.ball_subset_interior_closedBall
    simpa only [Metric.mem_ball, dist_zero_right, pi_norm_const, Real.norm_eq_abs,
      abs_lt] using And.intro bya bPg
  have hneg : ∃ q ∈ interior T, A q < 0 := by
    refine ⟨fun _ => (z + 1) / 2, hint _ (by linarith) (by linarith), ?_⟩
    rw [hconst]
    nlinarith
  have adH : ∃ w ∈ interior T, A w = 0 :=
    ⟨fun _ => z, hint z kb3 mDy, by rw [hconst, frM, sub_self]⟩
  have hpair := K.ciR hK hT
    (convex_closedBall _ _) hKT A hneg adH (by simpa using hdim)
  simpa only [heval, sub_nonneg, sub_eq_zero, eq_comm] using hpair
theorem abGQ {s : Set (ι → ℝ)}
    (hs : Qf s) (hsub : s ⊆ frontier (Metric.closedBall (0 : ι → ℝ) 1))
    (hp : (fun _ : ι => (1 : ℝ)) ∉ s)
    (hdim : Fintype.card ι = Module.finrank ℝ F + 1) :
    ∃ d q : Set (ι → ℝ), c8 F d q ∧
      d ⊆ frontier (Metric.closedBall (0 : ι → ℝ) 1) ∧ s ⊆ d \ q ∧
      (fun _ : ι => (1 : ℝ)) ∉ d ∧
      IsOpen ((Subtype.val : frontier (Metric.closedBall (0 : ι → ℝ) 1) → (ι → ℝ)) ⁻¹'
        (d \ q)) := by
  obtain ⟨r, cIB, cIC, hsr⟩ := abGR hs
    (hsub.trans (isCompact_closedBall (0 : ι → ℝ) 1).isClosed.frontier_subset) hp
  refine ⟨_, _, qZY cIB cIC hdim,
    inter_subset_left, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨hsub hx, (hsr x hx).le⟩, fun hq => (hsr x hx).ne hq.2⟩
  · intro hp
    have h := hp.2
    simp only [mem_ofPred_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    exact cIC.not_ge h
  · have heq : (Subtype.val : frontier (Metric.closedBall (0 : ι → ℝ) 1) → (ι → ℝ)) ⁻¹'
        ((frontier (Metric.closedBall (0 : ι → ℝ) 1) ∩ {x | ∑ i, x i ≤ r}) \
          (frontier (Metric.closedBall (0 : ι → ℝ) 1) ∩ {x | ∑ i, x i = r})) =
        {x : frontier (Metric.closedBall (0 : ι → ℝ) 1) | ∑ i, (x : ι → ℝ) i < r} := by
      ext x
      simp only [mem_preimage, mem_sdiff, mem_inter_iff, mem_ofPred_eq, x.property,
        true_and, lt_iff_le_and_ne]
    rw [heq]
    exact isOpen_lt (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp continuous_subtype_val) continuous_const
end Geometry
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
private theorem riU
    {E F ι : Type*} [Qd E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qd F] [Qe ℝ F]
    [FiniteDimensional ℝ F] [Finite ι]
    {C : Set E} (hC : Qf C) (hcv : Convex ℝ C)
    (hzero : (0 : E) ∈ interior C) (L : ι → E →ₗ[ℝ] ℝ)
    (hrep : C = {x | ∀ i, L i x ≤ 1})
    (a : F →ᴬ[ℝ] E) (r : E →ᴬ[ℝ] F)
    (hleft : Function.LeftInverse r a) (ha0 : a 0 = 0) :
    Qf (a ⁻¹' C) ∧ Convex ℝ (a ⁻¹' C) ∧
      (0 : F) ∈ interior (a ⁻¹' C) ∧
      (∃ K : SimplicialComplex ℝ F, K.faces.Finite ∧ K.space = a ⁻¹' C) ∧
      c8 F (C ∩ range a) (frontier C ∩ range a) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hright : LeftInvOn a r (range a) := by
    rintro x ⟨y, rfl⟩
    rw [hleft y]
  have hrange : range a = {x | a (r x) = x} := by
    ext x
    exact ⟨fun hx => hright hx, fun hx => ⟨r x, hx⟩⟩
  have hclosed : IsClosed (range a) := by
    rw [hrange]
    exact isClosed_eq (a.continuous.comp r.continuous) continuous_id
  have himage : r '' (C ∩ range a) = a ⁻¹' C := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change a (r x) ∈ C
      rw [hright hx.2]
      exact hx.1
    · intro hy
      exact ⟨a y, ⟨hy, mem_range_self y⟩, hleft y⟩
  have hCp : Qf (a ⁻¹' C) := himage ▸ (hC.inter_right hclosed).image r.continuous
  have gW6 : Convex ℝ (a ⁻¹' C) := hcv.affine_preimage a.toAffineMap
  have hz : (0 : F) ∈ interior (a ⁻¹' C) := by
    apply preimage_interior_subset_interior_preimage a.continuous
    change a 0 ∈ interior C
    rwa [ha0]
  let forms : Finset (F →ᵃ[ℝ] ℝ) := Finset.univ.image
    (fun i => (L i).toAffineMap.comp a.toAffineMap - AffineMap.const ℝ F 1)
  have cmr : a ⁻¹' C = {x | ∀ A ∈ forms, A x ≤ 0} := by
    ext x
    simp only [mem_preimage, hrep, mem_ofPred_eq, forms, Finset.mem_image,
      Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff,
      AffineMap.coe_sub, Pi.sub_apply, AffineMap.comp_apply, AffineMap.const_apply,
      LinearMap.coe_toAffineMap, sub_nonpos]
    rfl
  obtain ⟨K, hK, hKs⟩ := hCp.b3f forms cmr
  have hball := dtb hCp gW6 ⟨0, hz⟩ K hK hKs
  have h := hball.affine_image a hleft.injective.injOn
  rw [a.gRQ hC.isClosed hcv ⟨0, ha0.symm ▸ hzero⟩,
    image_preimage_eq_inter_range, image_preimage_eq_inter_range] at h
  exact ⟨hCp, gW6, hz, ⟨K, hK, hKs⟩, h⟩
local notation "P2" => (ℝ × ℝ)
local notation "V" => ((ℝ × ℝ) × ℝ)
theorem m1v {ι : Type*} [Finite ι]
    {C : Set V} (hC : Qf C) (hcv : Convex ℝ C)
    (hzero : (0 : V) ∈ interior C) (L : ι → V →ₗ[ℝ] ℝ)
    (hrep : C = {x | ∀ i, L i x ≤ 1}) :
    c8 P2 (C ∩ {x | x.2 = 0})
      (frontier C ∩ {x | x.2 = 0}) ∧
    c8 P2 (C ∩ {x | x.2 = 0 ∧ 0 ≤ x.1.1})
      ((frontier C ∩ {x | x.2 = 0 ∧ 0 ≤ x.1.1}) ∪
        (C ∩ {x | x.2 = 0 ∧ x.1.1 = 0})) ∧
    ∃ q0 q1 : V, q0 ≠ q1 ∧
      c8 ℝ (C ∩ {x | x.2 = 0 ∧ x.1.1 = 0}) {q0, q1} ∧
      c8 ℝ (frontier C ∩ {x | x.2 = 0 ∧ 0 ≤ x.1.1}) {q0, q1} ∧
      (C ∩ {x | x.2 = 0 ∧ x.1.1 = 0}) ∩
        (frontier C ∩ {x | x.2 = 0 ∧ 0 ≤ x.1.1}) = {q0, q1} := by
  classical
  let a : P2 →ᴬ[ℝ] V :=
    ((ContinuousLinearMap.id ℝ P2).prod (0 : P2 →L[ℝ] ℝ)).toContinuousAffineMap
  let r := (ContinuousLinearMap.fst ℝ P2 ℝ).toContinuousAffineMap
  have hleft : Function.LeftInverse r a := fun _ => rfl
  have ha0 : a 0 = 0 := rfl
  have bzQ : range a = {x : V | x.2 = 0} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rfl
    · intro hx
      exact ⟨x.1, Prod.ext rfl hx.symm⟩
  let C0 := a ⁻¹' C
  obtain ⟨hC0, knr, hz0, ⟨K, hK, hKs⟩, kL⟩ :=
    riU hC hcv hzero L hrep a r hleft ha0
  rw [bzQ] at kL
  have boM : frontier C0 = a ⁻¹' frontier C :=
    a.gRQ hC.isClosed hcv ⟨0, ha0.symm ▸ hzero⟩
  let A : P2 →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
  have bz7 : A ≠ 0 := by
    intro he
    have h := congrArg (fun f : P2 →ₗ[ℝ] ℝ => f (1, 0)) he
    exact one_ne_zero h
  have abGZ : interior {x : P2 | 0 ≤ x.1} = {x | 0 < x.1} := by
    have h := (-A.toAffineMap).gTm (by simpa using bz7)
    simpa only [AffineMap.coe_neg, Pi.neg_apply, LinearMap.coe_toAffineMap,
      A, LinearMap.fst_apply, neg_nonpos, neg_lt_zero] using h
  obtain ⟨epsilon, hepsilon, cQ⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hz0
  have hpos : (epsilon / 2, 0) ∈ interior C0 := by
    apply cQ
    rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    exact ⟨by simpa only [Real.norm_eq_abs, abs_of_pos (half_pos hepsilon)] using
      half_lt_self hepsilon, by simpa using hepsilon⟩
  have hneg : (-epsilon / 2, 0) ∈ interior C0 := by
    apply cQ
    rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    constructor
    · rw [Real.norm_eq_abs, neg_div, abs_neg, abs_of_pos (half_pos hepsilon)]
      exact half_lt_self hepsilon
    · simpa using hepsilon
  let d8d : Set P2 := C0 ∩ {x | 0 ≤ x.1}
  have hCp : Qf d8d := hC0.inter_right
    (isClosed_le continuous_const continuous_fst)
  have gW6 : Convex ℝ d8d := knr.inter ((convex_Ici (0 : ℝ)).linear_preimage A)
  have riV : interior d8d = interior C0 ∩ {x | 0 < x.1} := by
    change interior (C0 ∩ {x | 0 ≤ x.1}) = _
    rw [interior_inter, abGZ]
  have abG0 : (interior d8d).Nonempty :=
    ⟨(epsilon / 2, 0), riV.symm.subset ⟨hpos, half_pos hepsilon⟩⟩
  obtain ⟨bkl, gLL, abG1⟩ :=
    K.bKa hK {(-A).toAffineMap}
  have hKp : bkl.space = d8d := by
    rw [abG1, hKs]
    ext x
    simp only [d8d, C0, mem_inter_iff, mem_ofPred_eq, Finset.mem_singleton,
      forall_eq, LinearMap.coe_toAffineMap, LinearMap.neg_apply, A,
      LinearMap.fst_apply, neg_nonpos]
  have aeB := dtb hCp gW6 abG0 bkl gLL hKp
  have ltj : frontier d8d = (frontier C0 ∩ {x | 0 ≤ x.1}) ∪
      (C0 ∩ {x | x.1 = 0}) := by
    rw [frontier, hCp.isClosed.closure_eq, riV]
    ext x
    constructor
    · rintro ⟨hx, hn⟩
      by_cases hi : x ∈ interior C0
      · right
        exact ⟨hx.1, le_antisymm (not_lt.mp (fun h => hn ⟨hi, h⟩)) hx.2⟩
      · exact Or.inl ⟨⟨hC0.isClosed.closure_eq.symm.subset hx.1, hi⟩, hx.2⟩
    · rintro (hx | hx)
      · exact ⟨⟨hC0.isClosed.frontier_subset hx.1, hx.2⟩, fun hi => hx.1.2 hi.1⟩
      · exact ⟨⟨hx.1, hx.2.ge⟩, fun hi => (lt_irrefl (0 : ℝ)) (hx.2 ▸ hi.2)⟩
  have abG2 : a '' d8d = C ∩ {x | x.2 = 0 ∧ 0 ≤ x.1.1} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy.1, rfl, hy.2⟩
    · intro hx
      refine ⟨x.1, ⟨?_, hx.2.2⟩, Prod.ext rfl hx.2.1.symm⟩
      change (x.1, 0) ∈ C
      rw [show ((x.1, 0) : V) = x from Prod.ext rfl hx.2.1.symm]
      exact hx.1
  have keN : a '' (frontier C0 ∩ {x | 0 ≤ x.1}) =
      frontier C ∩ {x | x.2 = 0 ∧ 0 ≤ x.1.1} := by
    rw [boM]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy.1, rfl, hy.2⟩
    · intro hx
      refine ⟨x.1, ⟨?_, hx.2.2⟩, Prod.ext rfl hx.2.1.symm⟩
      change (x.1, 0) ∈ frontier C
      rw [show ((x.1, 0) : V) = x from Prod.ext rfl hx.2.1.symm]
      exact hx.1
  have cpJ : a '' (C0 ∩ {x | x.1 = 0}) =
      C ∩ {x | x.2 = 0 ∧ x.1.1 = 0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy.1, rfl, hy.2⟩
    · intro hx
      refine ⟨x.1, ⟨?_, hx.2.2⟩, Prod.ext rfl hx.2.1.symm⟩
      change (x.1, 0) ∈ C
      rw [show ((x.1, 0) : V) = x from Prod.ext rfl hx.2.1.symm]
      exact hx.1
  have abG3 : a '' (frontier C0 ∩ {x | x.1 = 0}) =
      frontier C ∩ {x | x.2 = 0 ∧ x.1.1 = 0} := by
    rw [boM]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy.1, rfl, hy.2⟩
    · intro hx
      refine ⟨x.1, ⟨?_, hx.2.2⟩, Prod.ext rfl hx.2.1.symm⟩
      change (x.1, 0) ∈ frontier C
      rw [show ((x.1, 0) : V) = x from Prod.ext rfl hx.2.1.symm]
      exact hx.1
  have kns := aeB.affine_image a hleft.injective.injOn
  rw [abG2, ltj, image_union, keN, cpJ] at kns
  have hcap := K.ciR (F := ℝ) hK hC0 knr
    hKs A.toAffineMap ⟨(-epsilon / 2, 0), hneg, by change -epsilon / 2 < 0; linarith⟩
      ⟨0, hz0, rfl⟩ (by simp [Module.finrank_prod])
  have m4f := hcap.affine_image a hleft.injective.injOn
  change c8 ℝ (a '' (frontier C0 ∩ {x | 0 ≤ x.1}))
    (a '' (frontier C0 ∩ {x | x.1 = 0})) at m4f
  rw [keN, abG3] at m4f
  let axis : ℝ →ᴬ[ℝ] V :=
    (((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)).prod
      (0 : ℝ →L[ℝ] ℝ)).toContinuousAffineMap
  let abG4 : V →ᴬ[ℝ] ℝ := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ P2 ℝ)).toContinuousAffineMap
  have abG5 : range axis = {x : V | x.2 = 0 ∧ x.1.1 = 0} := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨rfl, rfl⟩
    · intro hx
      exact ⟨x.1.2, Prod.ext (Prod.ext hx.2.symm rfl) hx.1.symm⟩
  obtain ⟨_, _, _, _, mJ⟩ := riU hC hcv hzero L hrep axis abG4
    (fun _ => rfl) rfl
  rw [abG5] at mJ
  obtain ⟨q0, q1, hq, fq⟩ := mJ.brT
  refine ⟨kL, kns, q0, q1, hq, ?_, ?_, ?_⟩
  · rwa [fq] at mJ
  · rwa [fq] at m4f
  · rw [← fq]
    ext x
    constructor
    · intro hx
      exact ⟨hx.2.1, hx.1.2⟩
    · intro hx
      exact ⟨⟨hC.isClosed.frontier_subset hx.1, hx.2⟩, hx.1, hx.2.1, hx.2.2.ge⟩
end PoincareMT.aY.afP
end
section
open Set Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "B" => (closedBall (0 : V3) 1)
local notation "S0" => (sphere (0 : V3) 1)
variable {X : Type*} [Qb X] {D S : Set X}
theorem abJI
    (phi : B ≃ₜ D) (cW : frontier D = S)
    (fq : ∀ z : B, (z : V3) ∈ S0 ↔ (phi z : X) ∈ S) :
    ∃ C : Qa X V3,
      C.source = interior D ∧ C.target = ball (0 : V3) 1 ∧
      (∀ x : D, C (x : X) = (phi.symm x : V3)) ∧
      ∀ z : B, C.symm (z : V3) = (phi z : X) := by
  classical
  have hiff (x : D) : (x : X) ∈ interior D ↔
      (phi.symm x : V3) ∈ ball (0 : V3) 1 := by
    rw [← self_sdiff_frontier D, cW, mem_ball_zero_iff]
    change ((x : X) ∈ D ∧ (x : X) ∉ S) ↔ ‖(phi.symm x : V3)‖ < 1
    simp only [x.property, true_and]
    have hb := fq (phi.symm x)
    rw [phi.apply_symm_apply] at hb
    rw [← hb, mem_sphere_zero_iff_norm]
    have hle := mem_closedBall_zero_iff.mp (phi.symm x).property
    exact ⟨fun h => lt_of_le_of_ne hle h, fun h => ne_of_lt h⟩
  let f : X → V3 := fun x => if hx : x ∈ D then (phi.symm ⟨x, hx⟩ : V3) else 0
  let g : V3 → X := fun z => if hz : z ∈ B then (phi ⟨z, hz⟩ : X)
    else (phi ⟨0, mem_closedBall_self zero_le_one⟩ : X)
  have aeh (x : D) : f x = (phi.symm x : V3) := by
    simp only [f, dif_pos x.property]
  have ag6 (z : B) : g z = (phi z : X) := by
    simp only [g, dif_pos z.property]
  have aEP : MapsTo f (interior D) (ball (0 : V3) 1) := by
    intro x hx
    rw [aeh ⟨x, interior_subset hx⟩]
    exact (hiff ⟨x, interior_subset hx⟩).mp hx
  have aQG : MapsTo g (ball (0 : V3) 1) (interior D) := by
    intro z hz
    let zB : B := ⟨z, ball_subset_closedBall hz⟩
    rw [ag6 zB]
    apply (hiff (phi zB)).mpr
    rw [phi.symm_apply_apply]
    exact hz
  have hleft : LeftInvOn g f (interior D) := by
    intro x hx
    let xD : D := ⟨x, interior_subset hx⟩
    rw [aeh xD, ag6 (phi.symm xD), phi.apply_symm_apply]
  have hright : LeftInvOn f g (ball (0 : V3) 1) := by
    intro z hz
    let zB : B := ⟨z, ball_subset_closedBall hz⟩
    rw [ag6 zB, aeh (phi zB), phi.symm_apply_apply]
  have hf : ContinuousOn f (interior D) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let q : interior D → D := fun x => ⟨x, interior_subset x.property⟩
    have hq : Continuous q := continuous_subtype_val.subtype_mk _
    exact (continuous_subtype_val.comp (phi.symm.continuous.comp hq)).congr
      (fun x => (aeh (q x)).symm)
  have hg : ContinuousOn g (ball (0 : V3) 1) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let q : ball (0 : V3) 1 → B := fun z => ⟨z, ball_subset_closedBall z.property⟩
    have hq : Continuous q := continuous_subtype_val.subtype_mk _
    exact (continuous_subtype_val.comp (phi.continuous.comp hq)).congr
      (fun z => (ag6 (q z)).symm)
  let C : Qa X V3 := {
    toFun := f
    invFun := g
    source := interior D
    target := ball (0 : V3) 1
    map_source' := aEP
    map_target' := aQG
    left_inv' := hleft
    right_inv' := hright
    open_source := isOpen_interior
    open_target := isOpen_ball
    continuousOn_toFun := hf
    continuousOn_invFun := hg }
  exact ⟨C, rfl, rfl, aeh, ag6⟩
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
variable {X E : Type*} [Qb X] [Qb E]
private def abMY (r : ℝ) :
    Ioc (-r) (0 : ℝ) ≃ₜ Ico (0 : ℝ) r where
  toFun x := ⟨-x, by constructor <;> linarith [x.property.1, x.property.2]⟩
  invFun x := ⟨-x, by constructor <;> linarith [x.property.1, x.property.2]⟩
  left_inv x := Subtype.ext (neg_neg (x : ℝ))
  right_inv x := Subtype.ext (neg_neg (x : ℝ))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
theorem abJ2
    {K D S : Set X} (hK : IsClosed K) (hD : IsClosed D)
    (hcover : K ∪ D = univ) (hS : S = K ∩ D)
    (B : OpenPartialHomeomorph X (ℝ × E))
    (hBK : ∀ x ∈ B.source, x ∈ K ↔ 0 ≤ (B x).1)
    (hBD : ∀ x ∈ B.source, x ∈ D ↔ (B x).1 ≤ 0)
    (b : OpenPartialHomeomorph S E)
    (hbt : b.target = {z | (0, z) ∈ B.target})
    (hbi : ∀ z ∈ b.target, (b.symm z : X) = B.symm (0, z))
    {eps r : ℝ} (hr : 0 < r) (hre : r ≤ eps)
    {O : Set E} (hO : IsOpen O) (hne : O.Nonempty)
    (afm : Set.prod (Ioo (-r) r) O ⊆ B.target)
    {U : Set D} (hU : IsOpen U) (g : (S × Ico (0 : ℝ) eps) ≃ₜ U)
    (aLD : ∀ p : S × Ico (0 : ℝ) eps,
      (p.2 : ℝ) = 0 → ((g p : D) : X) = (p.1 : X))
    (hgS : ∀ p : S × Ico (0 : ℝ) eps,
      ((g p : D) : X) ∈ S ↔ (p.2 : ℝ) = 0) :
    let j : Set.prod (Ioc (-r) (0 : ℝ)) O → S × Ico (0 : ℝ) eps :=
      fun p => (b.symm (p : ℝ × E).2,
        ⟨-(p : ℝ × E).1, by
          constructor <;> linarith [p.property.1.1, p.property.1.2]⟩)
    ∃ H : OpenPartialHomeomorph X (ℝ × E),
      H.target = Set.prod (Ioo (-r) r) O ∧
      H.source = B.symm '' Set.prod (Ico (0 : ℝ) r) O ∪
        range (fun p => ((g (j p) : D) : X)) ∧
      (∀ p : Set.prod (Ico (0 : ℝ) r) O,
        H (B.symm (p : ℝ × E)) = (p : ℝ × E)) ∧
      ∀ p, H ((g (j p) : D) : X) = (p : ℝ × E) := by
  dsimp only
  let P := Set.prod (Ico (0 : ℝ) r) O
  let N := Set.prod (Ioc (-r) (0 : ℝ)) O
  let T := Set.prod (Ioo (-r) r) O
  let I := Ico (0 : ℝ) eps
  have hPT : P ⊆ T := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2⟩
  have hPB : P ⊆ B.target := hPT.trans afm
  have hOb : O ⊆ b.target := by
    intro z hz
    rw [hbt]
    exact afm ⟨⟨neg_lt_zero.mpr hr, hr⟩, hz⟩
  let e : P → K := fun p => ⟨B.symm p, by
    apply (hBK _ (B.map_target (hPB p.property))).mpr
    rw [B.right_inv (hPB p.property)]
    exact p.property.1.1⟩
  have hemb : Topology.IsEmbedding (fun p : P => B.symm (p : ℝ × E)) :=
    B.symm.isEmbedding_restrict.comp (Topology.IsEmbedding.inclusion hPB)
  have he : Topology.IsOpenEmbedding e := by
    refine ⟨hemb.codRestrict K _, ?_⟩
    have heq : range e =
        (Subtype.val : K → X) ⁻¹' (B.source ∩ B ⁻¹' T) := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        refine ⟨B.map_target (hPB p.property), ?_⟩
        change B (B.symm (p : ℝ × E)) ∈ T
        rw [B.right_inv (hPB p.property)]
        exact hPT p.property
      · intro hx
        let p : P := ⟨B x, ⟨⟨(hBK x hx.1).mp x.property, hx.2.1.2⟩, hx.2.2⟩⟩
        exact ⟨p, Subtype.ext (B.left_inv hx.1)⟩
    rw [heq]
    exact (B.continuousOn_toFun.isOpen_inter_preimage B.open_source
      (isOpen_Ioo.prod hO)).preimage continuous_subtype_val
  let ib : Ico (0 : ℝ) r → I := Set.inclusion
    (fun _ ht => ⟨ht.1, ht.2.trans_le hre⟩)
  have hib : Topology.IsOpenEmbedding ib := by
    apply Topology.IsOpenEmbedding.inclusion
    have heq : (Subtype.val : I → ℝ) ⁻¹' Ico (0 : ℝ) r =
        {t : I | (t : ℝ) < r} := by
      ext t
      exact ⟨fun h => h.2, fun h => ⟨t.property.1, h⟩⟩
    rw [heq]
    exact isOpen_lt continuous_subtype_val continuous_const
  let bs : O → S := fun z => b.symm z
  have hbs : Topology.IsOpenEmbedding bs :=
    b.symm.isOpenEmbedding_restrict.comp (Topology.IsOpenEmbedding.inclusion hOb
      (hO.preimage continuous_subtype_val))
  let q : N ≃ₜ O × Ioc (-r) (0 : ℝ) :=
    (Homeomorph.Set.prod _ _).trans (Homeomorph.prodComm _ _)
  let j : N → S × I := fun p => (b.symm (p : ℝ × E).2,
    ⟨-(p : ℝ × E).1, by
      constructor <;> linarith [p.property.1.1, p.property.1.2]⟩)
  have hj : Topology.IsOpenEmbedding j :=
    (hbs.prodMap (hib.comp (abMY r).isOpenEmbedding)).comp q.isOpenEmbedding
  let f : N → D := fun p => g (j p)
  have hf : Topology.IsOpenEmbedding f :=
    hU.isOpenEmbedding_subtypeVal.comp (g.isOpenEmbedding.comp hj)
  have heD (p : P) : (e p : X) ∈ D ↔ (p : ℝ × E).1 = 0 := by
    change B.symm (p : ℝ × E) ∈ D ↔ _
    rw [hBD _ (B.map_target (hPB p.property)), B.right_inv (hPB p.property)]
    exact ⟨fun h => le_antisymm h p.property.1.1, fun h => h.le⟩
  have hfK (p : N) : (f p : X) ∈ K ↔ (p : ℝ × E).1 = 0 := by
    have hs : (f p : X) ∈ K ↔ (f p : X) ∈ S := by
      rw [hS]
      exact ⟨fun h => ⟨h, (f p).property⟩, fun h => h.1⟩
    rw [hs, hgS (j p)]
    exact neg_eq_zero
  have hzero (p : P) (q0 : N) (hpq : (p : ℝ × E) = (q0 : ℝ × E)) :
      (e p : X) = (f q0 : X) := by
    have hq0 : (q0 : ℝ × E).1 = 0 :=
      le_antisymm q0.property.1.2 (by simpa only [hpq] using p.property.1.1)
    have hg := aLD (j q0) (by change -(q0 : ℝ × E).1 = 0; rw [hq0, neg_zero])
    change B.symm (p : ℝ × E) = ((g (j q0) : D) : X)
    rw [hg, hbi _ (hOb q0.property.2)]
    apply congrArg B.symm
    exact hpq.trans (Prod.ext hq0 rfl)
  obtain ⟨H, hHs, hHt, hHe, hHf⟩ := abMZ
    hK hD hcover hO hne hr e he f hf heD hfK hzero
  have hrange : range (fun p : P => (e p : X)) = B.symm '' P := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p, p.property, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
  refine ⟨H, hHt, ?_, hHe, hHf⟩
  rw [hrange] at hHs
  exact hHs
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace Set
variable {V E : Type*}
  [Qd V] [Qe ℝ V] [FiniteDimensional ℝ V]
  [Qd E] [Qe ℝ E] [FiniteDimensional ℝ E]
theorem c8.abLL
    {C S : Set E} (hC : c8 V C S) (hdim : Module.finrank ℝ V = 3)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hJS : J.space ⊆ S) :
    ∃ f : E → E, fF f C ∧ InjOn f C ∧ MapsTo f C C ∧
      EqOn f id J.space ∧ ∀ x ∈ C, f x ∈ S ↔ x ∈ J.space := by
  let a : V ≃L[ℝ] (Fin 3 → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim)
  obtain ⟨e, he, heb⟩ := hC.aXz a
  have heb' (x : C) : (x : E) ∈ S ↔ (e x : Fin 3 → ℝ) ∈ sphere 0 1 := by
    simpa only [frontier_closedBall _ one_ne_zero] using heb x
  have bjN := he
  obtain ⟨u, hu, heu⟩ := bjN
  obtain ⟨v, hv, hev⟩ := he.symm
  have hum : MapsTo u C (closedBall (0 : Fin 3 → ℝ) 1) := by
    intro x hx
    rw [← heu ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  have hvm : MapsTo v (closedBall (0 : Fin 3 → ℝ) 1) C := by
    intro x hx
    rw [← hev ⟨x, hx⟩]
    exact (e.symm ⟨x, hx⟩).property
  have hvu : LeftInvOn v u C := by
    intro x hx
    rw [← heu ⟨x, hx⟩, ← hev, e.symm_apply_apply]
  have huv : LeftInvOn u v (closedBall (0 : Fin 3 → ℝ) 1) := by
    intro x hx
    rw [← hev ⟨x, hx⟩, ← heu, e.apply_symm_apply]
  have hub (x : E) (hx : x ∈ C) : x ∈ S ↔ u x ∈ sphere (0 : Fin 3 → ℝ) 1 := by
    rw [← heu ⟨x, hx⟩]
    exact heb' ⟨x, hx⟩
  have hvb (x : Fin 3 → ℝ) (hx : x ∈ closedBall (0 : Fin 3 → ℝ) 1) :
      v x ∈ S ↔ x ∈ sphere (0 : Fin 3 → ℝ) 1 := by
    rw [hub _ (hvm hx), huv hx]
  have hJC : J.space ⊆ C := hJS.trans hC.1
  obtain ⟨K, hK, hKJ, huK⟩ := hu.restrict J hJ hJC
  have m5F : InjOn u K.space := hvu.injOn.mono (hKJ.subset.trans hJC)
  let L := huK.afc m5F
  have hL : L.faces.Finite := huK.apx m5F hK
  have hLs : L.space = u '' J.space := by
    rw [huK.akX m5F, hKJ]
  have hLS : L.space ⊆ sphere (0 : Fin 3 → ℝ) 1 := by
    rw [hLs]
    rintro _ ⟨x, hx, rfl⟩
    exact (hub x (hJC hx)).mp (hJS hx)
  obtain ⟨p, hp, hpi, hpm, bM6, bMe⟩ :=
    PoincareMT.aY.abLM L hL hLS
  let f : E → E := v ∘ p ∘ u
  have asx : fF f C :=
    hv.comp (hp.comp hu hum) (fun x hx => hpm (hum hx))
  refine ⟨f, asx, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    exact hvu.injOn hx hy (hpi (hum hx) (hum hy)
      (huv.injOn (hpm (hum hx)) (hpm (hum hy)) hxy))
  · intro x hx
    exact hvm (hpm (hum hx))
  · intro x hx
    have hux : u x ∈ L.space := hLs.symm ▸ mem_image_of_mem u hx
    change v (p (u x)) = x
    rw [bM6 hux]
    exact hvu (hJC hx)
  · intro x hx
    change v (p (u x)) ∈ S ↔ x ∈ J.space
    rw [hvb _ (hpm (hum hx)), bMe _ (hum hx), hLs]
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact hvu.injOn (hJC hy) hx hxy ▸ hy
    · exact fun h => mem_image_of_mem u h
end Set
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "I" => Icc (-(1 / 4 : ℝ)) (1 / 4)
local notation "Io" => Ioo (-(1 / 4 : ℝ)) (1 / 4)
variable {E : Type*} [Qd E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
private theorem abM2 {R D : Set E} {b : D2 ≃ₜ D}
    (P : bRe R b)
    (F : (V2 × ℝ) → E) (hF : fF F (Q2 ×ˢ I))
    (awv : InjOn F (Q2 ×ˢ I))
    (hcenter : ∀ x ∈ Q2, F (x, 0) = P.map (x, 0))
    (hopen : IsOpen ((Subtype.val : frontier R → E) ⁻¹' (F '' (Q2 ×ˢ Io))))
    {w : ℝ} (hw : 0 < w)
    (j : E → (V2 × ℝ))
    (hjP : ∀ p ∈ D2 ×ˢ Icc (-1 : ℝ) 1, j (P.map p) = p) :
    (∃ p ∈ Q2 ×ˢ Icc (-w) w, 0 < (j (F p)).2) ∧
      ∃ p ∈ Q2 ×ˢ Icc (-w) w, (j (F p)).2 < 0 := by
  let Z := F '' (Q2 ×ˢ (I \ Ioo (-w) w))
  have hZ : Qf Z :=
    ((isCompact_sphere (0 : V2) 1).prod (isCompact_Icc.diff isOpen_Ioo)).image_of_continuousOn
      (hF.continuousOn.mono (fun _ hp => ⟨hp.1, hp.2.1⟩))
  let V := ((Subtype.val : frontier R → E) ⁻¹' (F '' (Q2 ×ˢ Io))) \
    (Subtype.val : frontier R → E) ⁻¹' Z
  have hV : IsOpen V := hopen.sdiff (hZ.isClosed.preimage continuous_subtype_val)
  let x0 : V2 := 1
  have hx0 : x0 ∈ Q2 := mem_sphere_zero_iff_norm.mpr norm_one
  let curve : Icc (-1 : ℝ) 1 → frontier R := fun t =>
    ⟨P.map (x0, (t : ℝ)),
      (P.proper _ ⟨sphere_subset_closedBall hx0, t.property⟩).mpr hx0⟩
  have aak : Continuous curve := by
    apply Continuous.subtype_mk
    exact P.afd.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_subtype_val)
      (fun t => ⟨sphere_subset_closedBall hx0, t.property⟩)
  let t0 : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  have h0 : curve t0 ∈ V := by
    constructor
    · change P.map (x0, 0) ∈ F '' (Q2 ×ˢ Io)
      exact ⟨(x0, 0), ⟨hx0, by norm_num⟩, hcenter x0 hx0⟩
    · rintro ⟨p, hp, hp0⟩
      change F p = P.map (x0, 0) at hp0
      have hpq : p = (x0, (0 : ℝ)) := awv ⟨hp.1, hp.2.1⟩
        ⟨hx0, by norm_num⟩ (hp0.trans (hcenter x0 hx0).symm)
      have ht : p.2 = 0 := congrArg Prod.snd hpq
      apply hp.2.2
      rw [ht]
      exact ⟨neg_lt_zero.mpr hw, hw⟩
  obtain ⟨r, hr, hrv⟩ := Metric.isOpen_iff.mp (hV.preimage aak) t0 h0
  have hex (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) (htr : |t| < r) :
      ∃ p ∈ Q2 ×ˢ Icc (-w) w, (j (F p)).2 = t := by
    have hv : curve ⟨t, ht⟩ ∈ V := hrv (by
      change dist t (0 : ℝ) < r
      rwa [Real.dist_eq, sub_zero])
    obtain ⟨p, hp, hpt⟩ := hv.1
    change F p = P.map (x0, t) at hpt
    have hpw : p.2 ∈ Ioo (-w) w := by
      by_contra hn
      exact hv.2 ⟨p, ⟨hp.1, Ioo_subset_Icc_self hp.2, hn⟩, hpt⟩
    refine ⟨p, ⟨hp.1, Ioo_subset_Icc_self hpw⟩, ?_⟩
    rw [hpt, hjP _ ⟨sphere_subset_closedBall hx0, ht⟩]
  let s := min (r / 2) (1 / 2 : ℝ)
  have hs : 0 < s := lt_min (half_pos hr) (by norm_num)
  have hs1 : s ≤ (1 / 2 : ℝ) := min_le_right _ _
  have hsr : s < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  obtain ⟨p, hp, hpv⟩ := hex s ⟨by linarith, by linarith⟩
    (by rw [abs_of_pos hs]; exact hsr)
  obtain ⟨q, hq, hqv⟩ := hex (-s) ⟨by linarith, by linarith⟩
    (by rw [abs_neg, abs_of_pos hs]; exact hsr)
  refine ⟨⟨p, hp, ?_⟩, ⟨q, hq, ?_⟩⟩
  · rw [hpv]
    exact hs
  · rw [hqv]
    exact neg_neg_of_pos hs
theorem abLF {R D : Set E} {b : D2 ≃ₜ D}
    (P : bRe R b)
    (F : (V2 × ℝ) → E) (hF : fF F (Q2 ×ˢ I))
    (awv : InjOn F (Q2 ×ˢ I))
    (bDQ : MapsTo F (Q2 ×ˢ I) (frontier R))
    (hcenter : ∀ x ∈ Q2, F (x, 0) = P.map (x, 0))
    (hopen : IsOpen ((Subtype.val : frontier R → E) ⁻¹' (F '' (Q2 ×ˢ Io))))
    {w : ℝ} (hw : 0 < w) (biW : w ≤ 1 / 4)
    (sW : MapsTo F (Q2 ×ˢ Icc (-w) w)
      (P.map '' (D2 ×ˢ Ioo (-1 : ℝ) 1))) :
    ∃ j : E → (V2 × ℝ),
      fF j (P.map '' (D2 ×ˢ Icc (-1 : ℝ) 1)) ∧
      (∀ p ∈ D2 ×ˢ Icc (-1 : ℝ) 1, j (P.map p) = p) ∧
      (∀ y ∈ P.map '' (D2 ×ˢ Icc (-1 : ℝ) 1), P.map (j y) = y) ∧
      (∀ p ∈ Q2 ×ˢ Icc (-w) w, j (F p) ∈ Q2 ×ˢ Ioo (-1 : ℝ) 1) ∧
      (∀ x ∈ Q2, j (F (x, 0)) = (x, 0)) ∧
      (((∀ p ∈ Q2 ×ˢ Ioc 0 w, 0 < (j (F p)).2) ∧
        (∀ p ∈ Q2 ×ˢ Ico (-w) 0, (j (F p)).2 < 0)) ∨
       ((∀ p ∈ Q2 ×ˢ Ioc 0 w, (j (F p)).2 < 0) ∧
        (∀ p ∈ Q2 ×ˢ Ico (-w) 0, 0 < (j (F p)).2))) := by
  obtain ⟨j, hj, hjP, hPj, jU, abM3, hzero⟩ :=
    knU P F awv bDQ hcenter biW sW
  let t : (V2 × ℝ) → ℝ := fun p => (j (F p)).2
  have cQ : Q2 ×ˢ Icc (-w) w ⊆ Q2 ×ˢ I := fun p hp =>
    ⟨hp.1, by constructor <;> linarith [hp.2.1, hp.2.2]⟩
  have hFP : MapsTo F (Q2 ×ˢ Icc (-w) w)
      (P.map '' (D2 ×ˢ Icc (-1 : ℝ) 1)) := fun p hp =>
    image_mono (prod_mono Subset.rfl Ioo_subset_Icc_self) (sW hp)
  have ht : ContinuousOn t (Q2 ×ˢ Icc (-w) w) :=
    continuous_snd.comp_continuousOn (hj.continuousOn.comp
      (hF.continuousOn.mono cQ) hFP)
  have hrank : 1 < Module.rank ℝ V2 := by
    rw [← Module.finrank_eq_rank]
    norm_num
  have hQ : IsPreconnected Q2 := isPreconnected_sphere hrank (0 : V2) 1
  have hpos : Q2 ×ˢ Ioc 0 w ⊆ Q2 ×ˢ Icc (-w) w := fun p hp =>
    ⟨hp.1, by constructor <;> linarith [hp.2.1, hp.2.2]⟩
  have hneg : Q2 ×ˢ Ico (-w) 0 ⊆ Q2 ×ˢ Icc (-w) w := fun p hp =>
    ⟨hp.1, by constructor <;> linarith [hp.2.1, hp.2.2]⟩
  have hpzero (p : V2 × ℝ) (hp : p ∈ Q2 ×ˢ Ioc 0 w) : t p ≠ 0 := by
    intro he
    exact (ne_of_gt hp.2.1) ((hzero p (hpos hp)).mp he)
  have hnzero (p : V2 × ℝ) (hp : p ∈ Q2 ×ˢ Ico (-w) 0) : t p ≠ 0 := by
    intro he
    exact (ne_of_lt hp.2.2) ((hzero p (hneg hp)).mp he)
  have hp := (hQ.prod isPreconnected_Ioc).mapsTo_Ioi_or_Iio (ht.mono hpos) hpzero
  have hn := (hQ.prod isPreconnected_Ico).mapsTo_Ioi_or_Iio (ht.mono hneg) hnzero
  obtain ⟨⟨p, hpw, hpv⟩, ⟨q, hqw, hqv⟩⟩ :=
    abM2 P F hF awv hcenter hopen hw j hjP
  have hneq (p : V2 × ℝ) (hp : p ∈ Q2 ×ˢ Icc (-w) w) (htp : t p ≠ 0) :
      p.2 ≠ 0 := fun he => htp ((hzero p hp).mpr he)
  refine ⟨j, hj, hjP, hPj, jU, abM3, ?_⟩
  rcases hp with hp | hp <;> rcases hn with hn | hn
  · exfalso
    rcases lt_or_gt_of_ne (hneq q hqw (ne_of_lt hqv)) with hqt | hqt
    · have h := hn ⟨hqw.1, hqw.2.1, hqt⟩
      exact (not_lt_of_ge (le_of_lt hqv)) h
    · have h := hp ⟨hqw.1, hqt, hqw.2.2⟩
      exact (not_lt_of_ge (le_of_lt hqv)) h
  · exact Or.inl ⟨fun _ h => hp h, fun _ h => hn h⟩
  · exact Or.inr ⟨fun _ h => hp h, fun _ h => hn h⟩
  · exfalso
    rcases lt_or_gt_of_ne (hneq p hpw (ne_of_gt hpv)) with hpt | hpt
    · have h := hn ⟨hpw.1, hpw.2.1, hpt⟩
      exact (not_lt_of_ge (le_of_lt hpv)) h
    · have h := hp ⟨hpw.1, hpt, hpw.2.2⟩
      exact (not_lt_of_ge (le_of_lt hpv)) h
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [IsEmpty ι]
  {L : Submodule ℤ (κ → ℝ)}
  {E α β : Type*} [Qd E] [Qe ℝ E]
local notation "V" => ((ι ⊕ κ) → ℝ)
local notation "J" => Finset.univ.map (Function.Embedding.inl : ι ↪ ι ⊕ κ)
local notation "D" => ap1 J
local notation "C" => closedBall (0 : V) 1
theorem abIC
    (h : V → E)
    (e : α → Qa (lY ι κ L) (Fin 3 → ℝ))
    (d : β → Qa (lY ι κ L) (Fin 3 → ℝ))
    (hd : aex ι κ L d)
    (p : Qa V V) (hps : p.source = univ)
    (bX1 : ∀ y, ‖y‖ ≤ 1 → p y = y)
    (dJQ : k7 p.symm p.target)
    (A : V ≃ₜ V) (G : D ≃ₜ D) (hA : ∀ y : D, A (p y) = p (G y))
    (bJS : ∀ x, 2 ≤ ‖x‖ → A x = x)
    (P : Set V) (hPC : P ⊆ C) (hP0 : (0 : V) ∈ interior P)
    (i : α) (b : (Fin 3 → ℝ) →ᴬ[ℝ] E)
    (lC : ∀ y ∈ P, aU8 ι κ L y ∈ (e i).source)
    (oA : ∀ y ∈ P, h y = b (e i (aU8 ι κ L y))) :
    ∃ data : m5i ι κ L h e d p A,
      data.ei8 = P := by
  have hD : D = univ := by
    ext x
    constructor
    · exact fun _ => mem_univ x
    · intro _ j hj
      obtain ⟨i, _, _⟩ := Finset.mem_map.mp hj
      exact isEmptyElim i
  obtain ⟨Q, akn, cMV, bBh⟩ := abJQ A bJS P hP0
  apply m5j h e d hd p hps dJQ
    A G hA P (fun y hy => bX1 y (mem_closedBall_zero_iff.mp (hPC hy)))
    (by rw [hD]; exact subset_univ P) i b lC oA Q akn cMV ?_ bBh
  intro x hx
  simp only [hD, compl_univ, frontier_univ, union_self, mem_empty_iff_false] at hx
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
local notation "T" => ((bjR.Circle × bjR.Circle) × bjR.Circle)
theorem abKc :
    letI : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
    let p := AddCircle.bRf (4 * (16 : ℝ)) 0
    IsConnected ({p}ᶜ : Set T) := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  let a : bjR.Circle := (32 : ℝ)
  let C : Set bjR.Circle := {a}ᶜ
  let Q := AddCircle.openPartialHomeomorphCoe (4 * (16 : ℝ)) 32
  have hsource : IsConnected Q.source := by
    change IsConnected (Ioo (32 : ℝ) (32 + 4 * 16))
    exact isConnected_Ioo (by norm_num)
  have hC : IsConnected C := by
    have h := hsource.image Q Q.continuousOn
    rw [Q.image_source_eq_target] at h
    exact h
  have oL : IsConnected (univ : Set bjR.Circle) := isConnected_univ
  let S0 : Set T := (C ×ˢ univ) ×ˢ univ
  let S1 : Set T := (univ ×ˢ C) ×ˢ univ
  let S2 : Set T := univ ×ˢ C
  have hS0 : IsConnected S0 := (hC.prod oL).prod oL
  have hS1 : IsConnected S1 := (oL.prod hC).prod oL
  have hS2 : IsConnected S2 := isConnected_univ.prod hC
  obtain ⟨b, hb⟩ := hC.nonempty
  have h01 : (S0 ∩ S1).Nonempty :=
    ⟨((b, b), b), ⟨⟨⟨hb, mem_univ _⟩, mem_univ _⟩,
      ⟨⟨mem_univ _, hb⟩, mem_univ _⟩⟩⟩
  have h012 : ((S0 ∪ S1) ∩ S2).Nonempty :=
    ⟨((b, b), b), ⟨Or.inl ⟨⟨hb, mem_univ _⟩, mem_univ _⟩,
      ⟨mem_univ _, hb⟩⟩⟩
  have hconn : IsConnected ((S0 ∪ S1) ∪ S2) :=
    (hS0.union h01 hS1).union h012 hS2
  have hunion : (S0 ∪ S1) ∪ S2 = ({((a, a), a)}ᶜ : Set T) := by
    ext z
    simp only [S0, S1, S2, C, mem_union, mem_prod, mem_compl_iff,
      mem_singleton_iff, mem_univ, and_true, true_and]
    change ((z.1.1 ≠ a ∨ z.1.2 ≠ a) ∨ z.2 ≠ a) ↔ z ≠ ((a, a), a)
    rcases z with ⟨⟨x, y⟩, z⟩
    constructor
    · rintro ((hx | hy) | hz) heq
      · exact hx (congrArg (fun w : T => w.1.1) heq)
      · exact hy (congrArg (fun w : T => w.1.2) heq)
      · exact hz (congrArg (fun w : T => w.2) heq)
    · intro h
      by_contra hn
      push Not at hn
      exact h (Prod.ext (Prod.ext hn.1.1 hn.1.2) hn.2)
  rw [hunion] at hconn
  have hp : AddCircle.bRf (4 * (16 : ℝ)) 0 = ((a, a), a) := by
    rw [AddCircle.m4R]
    norm_num [a]
  simpa only [hp] using hconn
theorem abKd :
    letI : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
    let p := AddCircle.bRf (4 * (16 : ℝ)) 0
    let Y := ({p}ᶜ : Set T)
    IsConnected (univ : Set Y) := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  let p := AddCircle.bRf (4 * (16 : ℝ)) 0
  let Y := ({p}ᶜ : Set T)
  have : ConnectedSpace Y :=
    isConnected_iff_connectedSpace.mp abKc
  exact isConnected_univ
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
noncomputable def m6O (J : Finset (Fin 3)) :
    (Fin 3 → ℝ) ≃L[ℝ] ((J → ℝ) × ({i : Fin 3 // i ∉ J} → ℝ)) := by
  classical
  let e : (Fin 3 → ℝ) ≃ₗ[ℝ] ((J → ℝ) × ({i : Fin 3 // i ∉ J} → ℝ)) := {
    toFun := fun x => (fun i => x i, fun i => x i)
    invFun := fun z i => if hi : i ∈ J then z.1 ⟨i, hi⟩ else z.2 ⟨i, hi⟩
    left_inv := by intro x; funext i; dsimp only; split <;> rfl
    right_inv := by
      intro z
      apply Prod.ext
      · funext i
        simp only [dif_pos i.property]
      · funext i
        simp only [dif_neg i.property]
    map_add' := by intro x y; rfl
    map_smul' := by intro r x; rfl }
  exact e.toContinuousLinearEquiv
theorem abQa (J : Finset (Fin 3)) (x : Fin 3 → ℝ) :
    ‖m6O J x‖ = ‖x‖ := by
  classical
  let e := m6O J
  have ht : ‖(e x).1‖ ≤ ‖x‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro i
    exact norm_le_pi_norm x i
  have hn : ‖(e x).2‖ ≤ ‖x‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro i
    exact norm_le_pi_norm x i
  change ‖e x‖ = ‖x‖
  rw [Prod.norm_def]
  apply le_antisymm (max_le ht hn)
  apply (pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _) (le_max_left _ _))).mpr
  intro i
  by_cases hi : i ∈ J
  · exact (norm_le_pi_norm (e x).1 ⟨i, hi⟩).trans (le_max_left _ _)
  · exact (norm_le_pi_norm (e x).2 ⟨i, hi⟩).trans (le_max_right _ _)
theorem abQb
    (J : Finset (Fin 3)) {D : Set (J → ℝ)}
    (h : closedBall (0 : J → ℝ) 1 ≃ₜ D) (hh : h.f8)
    (dQ : ((J → ℝ) × ({i : Fin 3 // i ∉ J} → ℝ)) ≃ᴬ[ℝ] (Fin 3 → ℝ))
    {U V P : Set (Fin 3 → ℝ)} (hU : IsOpen U) (hV : IsOpen V) (hP : IsClosed P)
    (hDV : ∀ x ∈ D, dQ (x, 0) ∈ V)
    (hDP : ∀ x ∈ interior D, dQ (x, 0) ∉ P)
    (cW : ∀ x : closedBall (0 : J → ℝ) 1,
      ‖(x : J → ℝ)‖ = 1 → dQ ((h x : J → ℝ), 0) ∈ U) :
    ∃ (p : Qa (Fin 3 → ℝ) (Fin 3 → ℝ))
      (N : Set (Fin 3 → ℝ)),
      ap1 J ⊆ p.source ∧
      k7 p p.source ∧
      k7 p.symm p.target ∧
      p.target ⊆ V \ P ∧ IsOpen N ∧
      N = p.source ∩ p ⁻¹' U ∧ frontier (ap1 J) ⊆ N ∧
      dQ '' (D ×ˢ ({0} : Set ({i : Fin 3 // i ∉ J} → ℝ))) ⊆
        (U \ (p '' (ap1 J ∩ closedBall (0 : Fin 3 → ℝ) 2))) ∪
          p '' (ball (0 : Fin 3 → ℝ) 1 ∪ (N ∩ e4x J)) := by
  classical
  let T := J → ℝ
  let Z := {i : Fin 3 // i ∉ J} → ℝ
  let split := m6O J
  obtain ⟨H, a, b, delta, hHs, _hHt, hH, _hHi, anh, hab, hb1, hd,
      kov, m6M, m6N⟩ :=
    abP6 h hh dQ hU hV hP hDV hDP cW
  have ha : 0 < a := hab.1
  have ha1 : a < 1 := hab.2.trans hb1
  let sa : T ≃ᴬ[ℝ] T :=
    (LinearEquiv.smulOfNeZero ℝ T a ha.ne').toContinuousLinearEquiv.toContinuousAffineEquiv
  let sd : Z ≃ᴬ[ℝ] Z :=
    (LinearEquiv.smulOfNeZero ℝ Z delta hd.ne').toContinuousLinearEquiv.toContinuousAffineEquiv
  let Hb := H.restrOpen (ball (0 : T) b) isOpen_ball
  let q := sa.toHomeomorph.transOpenPartialHomeomorph Hb
  obtain ⟨c, hcs, hct, iVQ, hc, _hci⟩ := abD5 {i : Fin 3 // i ∉ J}
  let cd := c.trans sd.toHomeomorph.toOpenPartialHomeomorph
  let R := (q.prod cd).trans dQ.toHomeomorph.toOpenPartialHomeomorph
  let p := split.toHomeomorph.transOpenPartialHomeomorph R
  have kow (x : Fin 3 → ℝ) :
      p x = dQ (H (a • (split x).1), delta • c (split x).2) := rfl
  have hsource (x : Fin 3 → ℝ) : x ∈ p.source ↔ a • (split x).1 ∈ ball (0 : T) b := by
    change ((sa (split x).1 ∈ H.source ∧ sa (split x).1 ∈ ball (0 : T) b) ∧
      (split x).2 ∈ c.source ∧ sd (c (split x).2) ∈ univ) ∧
      dQ (q (split x).1, cd (split x).2) ∈ univ ↔ _
    rw [hcs]
    simp only [mem_univ, and_true]
    constructor
    · exact fun hx => hx.2
    · intro hx
      refine ⟨?_, hx⟩
      rw [hHs, mem_ball_zero_iff]
      exact (mem_ball_zero_iff.mp hx).trans hb1
  have aks (x : Fin 3 → ℝ) (hx : x ∈ ap1 J) : ‖(split x).1‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    change ‖x i‖ ≤ 1
    simpa only [Real.norm_eq_abs] using hx i i.property
  have abK (x : Fin 3 → ℝ) (hx : x ∈ ap1 J) :
      ‖a • (split x).1‖ ≤ a := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    exact mul_le_of_le_one_right ha.le (aks x hx)
  have cTv : ap1 J ⊆ p.source := by
    intro x hx
    apply (hsource x).mpr
    rw [mem_ball_zero_iff]
    exact (abK x hx).trans_lt hab.2
  have hnormal (x : Z) : delta • c x ∈ closedBall (0 : Z) (2 * delta) := by
    have hx : x ∈ c.source := hcs.symm ▸ mem_univ x
    have afAi : ‖c x‖ < 2 := mem_ball_zero_iff.mp (hct ▸ c.map_source hx)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hd]
    nlinarith
  have htarget : p.target ⊆ V \ P := by
    intro y hy
    have hx := p.map_target hy
    have hxb := (hsource (p.symm y)).mp hx
    rw [← p.right_inv hy, kow]
    apply m6M
    exact ⟨_, ⟨⟨_, ball_subset_closedBall hxb, rfl⟩, hnormal _⟩, rfl⟩
  have abQc : k7 sa univ :=
    adV sa.toContinuousAffineMap isOpen_univ
  have abQd : k7 Hb Hb.source :=
    (hH.mono Hb.open_source inter_subset_left).congr (fun _ _ => rfl)
  have akv : k7 q q.source := by
    exact ((abQd.comp abQc).mono q.open_source
      (fun _ hx => ⟨mem_univ _, hx⟩)).congr (fun _ _ => rfl)
  have abQe : k7 sd univ :=
    adV sd.toContinuousAffineMap isOpen_univ
  have abQf : k7 cd cd.source := by
    exact ((abQe.comp hc).mono cd.open_source
      (fun _ hx => ⟨hx.1, mem_univ _⟩)).congr (fun _ _ => rfl)
  have b28 : k7 dQ univ :=
    adV dQ.toContinuousAffineMap isOpen_univ
  have aZc : k7 R R.source := by
    exact ((b28.comp (akv.prodMap abQf)).mono R.open_source
      (fun _ hx => ⟨hx.1, mem_univ _⟩)).congr (fun _ _ => rfl)
  have abQg : k7 split univ :=
    adV
      split.toContinuousLinearMap.toContinuousAffineMap isOpen_univ
  have bG1 : k7 p p.source := by
    exact ((aZc.comp abQg).mono p.open_source
      (fun _ hx => ⟨mem_univ _, hx⟩)).congr (fun _ _ => rfl)
  let m6P := p.source ∩ p ⁻¹' U
  have b7c : IsOpen m6P := p.isOpen_inter_preimage hU
  have abQh (x : Fin 3 → ℝ) (hx : x ∈ frontier (ap1 J)) :
      ‖(split x).1‖ = 1 := by
    have ejc : x ∈ ap1 J :=
      (fxK J).frontier_subset hx
    apply (aks x ejc).antisymm
    by_contra hn
    have hlt : ‖(split x).1‖ < 1 := lt_of_not_ge hn
    let O : Set (Fin 3 → ℝ) := {y | ‖(split y).1‖ < 1}
    have hO : IsOpen O := isOpen_lt (continuous_norm.comp
      (continuous_fst.comp split.continuous)) continuous_const
    have hOC : O ⊆ ap1 J := by
      intro y hy i hi
      have hv := (norm_le_pi_norm (split y).1 ⟨i, hi⟩).trans hy.le
      change ‖y i‖ ≤ 1 at hv
      simpa only [Real.norm_eq_abs] using hv
    exact hx.2 (hO.subset_interior_iff.mpr hOC hlt)
  have aXc : frontier (ap1 J) ⊆ m6P := by
    intro x hx
    have ejc := (fxK J).frontier_subset hx
    refine ⟨cTv ejc, ?_⟩
    change p x ∈ U
    rw [kow]
    apply m6N
    refine ⟨_, ⟨⟨a • (split x).1, ?_, rfl⟩, hnormal _⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos ha, abQh x hx, mul_one]
  refine ⟨p, m6P, cTv, bG1, p.ftI bG1,
    htarget, b7c, rfl, aXc, ?_⟩
  rintro _ ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
  have hz0 : z = 0 := mem_singleton_iff.mp hz
  subst z
  obtain ⟨v, hv⟩ := h.surjective ⟨y, hy⟩
  have hvy : (h v : T) = y := congrArg Subtype.val hv
  have hvU (hav : a ≤ ‖(v : T)‖) : dQ (y, 0) ∈ U := by
    rw [← hvy, ← anh v]
    exact kov v v.property hav
  by_cases hva : ‖(v : T)‖ ≤ a
  · let x := split.symm (a⁻¹ • (v : T), (0 : Z))
    have kox : split x = (a⁻¹ • (v : T), (0 : Z)) := split.apply_symm_apply _
    have jg : a • (split x).1 = (v : T) := by
      rw [kox, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    have hxp : x ∈ p.source := by
      apply (hsource x).mpr
      rw [jg, mem_ball_zero_iff]
      exact hva.trans_lt hab.2
    have hc0 : c (0 : Z) = 0 := iVQ 0 (by simp)
    have hpx : p x = dQ (y, 0) := by
      rw [kow, jg, kox, hc0, smul_zero, anh v, hvy]
    apply Or.inr
    refine ⟨x, ?_, hpx⟩
    rcases lt_or_eq_of_le hva with hlt | heq
    · apply Or.inl
      rw [mem_ball_zero_iff, ← abQa J x]
      change ‖split x‖ < 1
      rw [kox, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
      exact (inv_mul_lt_iff₀ ha).mpr (by simpa using hlt)
    · apply Or.inr
      refine ⟨⟨hxp, ?_⟩, ?_⟩
      · change p x ∈ U
        rw [hpx]
        exact hvU heq.ge
      · intro i hi
        have hv0 := congrFun (congrArg Prod.snd kox) ⟨i, hi⟩
        change |x i| < 1
        change x i = 0 at hv0
        rw [hv0, abs_zero]
        exact zero_lt_one
  · have hav : a < ‖(v : T)‖ := lt_of_not_ge hva
    apply Or.inl
    refine ⟨hvU hav.le, ?_⟩
    rintro ⟨x, hx, hxy⟩
    rw [kow] at hxy
    have fO := congrArg Prod.fst (dQ.injective hxy)
    have hunit : a • (split x).1 ∈ closedBall (0 : T) 1 :=
      mem_closedBall_zero_iff.mpr ((abK x hx.1).trans ha1.le)
    have hhEq : h ⟨a • (split x).1, hunit⟩ = h v := by
      apply Subtype.ext
      rw [← anh ⟨_, hunit⟩, hvy]
      exact fO
    have jU : a • (split x).1 = (v : T) := congrArg Subtype.val (h.injective hhEq)
    exact (not_lt_of_ge (jU ▸ abK x hx.1)) hav
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
section Carrier
variable {X V : Type*} [Qb X] [Qb V]
def dJS {D : Set V} {C : Set X} (G : D ≃ₜ C) (B : Set V) : Set X :=
  (fun y : D => (G y : X)) '' (Subtype.val ⁻¹' B)
theorem abKV {D : Set V} {C : Set X} (G : D ≃ₜ C)
    {B Q : Set V} (hBQ : B ⊆ Q) : dJS G B ⊆ dJS G Q :=
  image_mono (preimage_mono hBQ)
theorem abKU {D : Set V} {C : Set X} (G : D ≃ₜ C)
    {B : Set V} (hB : Qf B) (hBD : B ⊆ D) : Qf (dJS G B) := by
  have hBsub : Qf ((Subtype.val : D → V) ⁻¹' B) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hB
      (by simpa only [Subtype.range_coe] using hBD)
  exact hBsub.image (continuous_subtype_val.comp G.continuous)
theorem abKW {D : Set V} {C : Set X} (G : D ≃ₜ C)
    {B Q : Set V} (hBQ : Disjoint B Q) :
    Disjoint (dJS G B) (dJS G Q) := by
  apply disjoint_left.mpr
  rintro x ⟨y, hy, rfl⟩ ⟨z, hz, heq⟩
  have hzy : z = y := G.injective (Subtype.ext heq)
  subst z
  exact disjoint_left.mp hBQ hy hz
end Carrier
variable {X V E : Type*} [Qb X]
  [Qd V] [Qe ℝ V] [FiniteDimensional ℝ V]
  [Qd E] [Qe ℝ E] [DecidableEq E]
theorem abKT
    {C : Set X} (K : SimplicialComplex ℝ V) (G : K.space ≃ₜ C)
    {s : Finset V} (hs : s ∈ K.faces) (c : Qa X E)
    (a : V →ᴬ[ℝ] E)
    (oA : ∀ y : K.space, (y : V) ∈ convexHull ℝ (s : Set V) →
      (G y : X) ∈ c.source ∧ c (G y) = a y)
    (hinj : InjOn a (convexHull ℝ (s : Set V))) :
    (s.image a).Nonempty ∧
    AffineIndependent ℝ ((↑) : s.image a → E) ∧
    convexHull ℝ (s.image a : Set E) ⊆ c.target ∧
    dJS G (convexHull ℝ (s : Set V)) =
      c.symm '' convexHull ℝ (s.image a : Set E) ∧
    dJS G (intrinsicFrontier ℝ (convexHull ℝ (s : Set V))) =
      c.symm '' intrinsicFrontier ℝ (convexHull ℝ (s.image a : Set E)) ∧
    dJS G (intrinsicInterior ℝ (convexHull ℝ (s : Set V))) =
      c.symm '' intrinsicInterior ℝ (convexHull ℝ (s.image a : Set E)) := by
  classical
  let D : Set V := convexHull ℝ (s : Set V)
  let T : Set E := convexHull ℝ (s.image a : Set E)
  have hD : Qf D := s.finite_toSet.isCompact_convexHull ℝ
  have hT : Qf T := (s.image a).finite_toSet.isCompact_convexHull ℝ
  have a90 : D.Nonempty := (Finset.coe_nonempty.mpr (K.nonempty_of_mem_faces hs)).convexHull
  have hDK : D ⊆ K.space := K.convexHull_subset_space hs
  have himage : a '' D = T := by
    change a.toAffineMap '' convexHull ℝ (s : Set V) =
      convexHull ℝ (s.image a : Set E)
    rw [Finset.coe_image]
    exact a.toAffineMap.image_convexHull (s : Set V)
  have aar {B : Set V} (hBD : B ⊆ D) :
      dJS G B = c.symm '' (a '' B) := by
    have wL (y : K.space) (hy : (y : V) ∈ B) : c.symm (a y) = (G y : X) := by
      obtain ⟨hyc, hya⟩ := oA y (hBD hy)
      rw [← hya, c.left_inv hyc]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨a y, ⟨y, hy, rfl⟩, wL y hy⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      let y' : K.space := ⟨y, hDK (hBD hy)⟩
      exact ⟨y', hy, (wL y' hy).symm⟩
  have htarget : T ⊆ c.target := by
    rw [← himage]
    rintro _ ⟨y, hy, rfl⟩
    let y' : K.space := ⟨y, hDK hy⟩
    obtain ⟨hys, a0u⟩ := oA y' hy
    rw [← a0u]
    exact c.map_source hys
  have hspan : InjOn a.toAffineMap (affineSpan ℝ D) :=
    a.toAffineMap.bYI (convex_convexHull ℝ _) a90 hinj
  have cW : intrinsicFrontier ℝ T = a '' intrinsicFrontier ℝ D := by
    rw [← himage]
    exact a.toAffineMap.dtp D hspan
  have m6R : intrinsicClosure ℝ D = D :=
    (hD.isClosed.preimage continuous_subtype_val).intrinsicClosure
  have j6W : intrinsicClosure ℝ T = T :=
    (hT.isClosed.preimage continuous_subtype_val).intrinsicClosure
  have abQm : D \ intrinsicFrontier ℝ D = intrinsicInterior ℝ D := by
    simpa only [m6R] using (intrinsicClosure_sdiff_intrinsicFrontier (𝕜 := ℝ) D)
  have lH8 : T \ intrinsicFrontier ℝ T = intrinsicInterior ℝ T := by
    simpa only [j6W] using (intrinsicClosure_sdiff_intrinsicFrontier (𝕜 := ℝ) T)
  have hinterior : intrinsicInterior ℝ T = a '' intrinsicInterior ℝ D := by
    calc
      intrinsicInterior ℝ T = T \ intrinsicFrontier ℝ T := lH8.symm
      _ = a '' D \ a '' intrinsicFrontier ℝ D := by rw [himage, cW]
      _ = a '' (D \ intrinsicFrontier ℝ D) :=
        (hinj.image_sdiff_subset (intrinsicFrontier_subset hD.isClosed)).symm
      _ = a '' intrinsicInterior ℝ D := congrArg (fun B => a '' B) abQm
  have hindep : AffineIndependent ℝ (fun y : s => a y) := by
    apply a.toAffineMap.c4o (K.indep hs)
    change InjOn a (convexHull ℝ (range ((↑) : s → V)))
    rw [show range ((↑) : s → V) = (s : Set V) from Subtype.range_coe]
    exact hinj
  have abQn : AffineIndependent ℝ ((↑) : s.image a → E) := by
    have hrange : range (fun y : s => a y) = (s.image a : Set E) := by
      ext y
      simp
    have h := hindep.range
    change AffineIndependent ℝ ((↑) : ↥(range (fun y : s => a y)) → E) at h
    rw [hrange] at h
    exact h
  refine ⟨(K.nonempty_of_mem_faces hs).image a, abQn, htarget, ?_, ?_, ?_⟩
  · rw [aar (Subset.rfl : D ⊆ D), himage]
  · rw [aar (intrinsicFrontier_subset hD.isClosed), cW]
  · rw [aar (intrinsicInterior_subset : intrinsicInterior ℝ D ⊆ D), hinterior]
end PoincareMT.aY
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qd E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem abO6 {b c d q U V C : Set E}
    (hb : c8 (ℝ × ℝ) b q)
    (hc : c8 (ℝ × ℝ) c q)
    (hd : c8 (ℝ × ℝ) d q)
    (hbc : b ∩ c = q) (hbd : b ∩ d = q) (hcd : c ∩ d = q)
    (hV : IsOpen V) (hUV : U ⊆ V) (hUC : closure U ⊆ C)
    (hUf : frontier U = b ∪ d) (hVf : frontier V = c ∪ d)
    (hUB : c8 ((ℝ × ℝ) × ℝ) (closure U) (b ∪ d))
    (hVE : c8 ((ℝ × ℝ) × ℝ)
      (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ V ×ˢ {1}) ((c ∪ d) ×ˢ {1})) :
    c8 ((ℝ × ℝ) × ℝ)
      ((closure U ×ˢ {(1 : ℝ)}) ∪
        (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ V ×ˢ {1})) ((b ∪ c) ×ˢ {1}) := by
  have hUb := hUB.prod_singleton (1 : ℝ)
  have hVb := hVE
  rw [union_prod] at hUb hVb
  have dYp : (b ×ˢ {(1 : ℝ)}) ∩ (d ×ˢ {1}) = q ×ˢ {1} := by
    ext x
    have hx := Set.ext_iff.mp hbd x.1
    simp only [mem_inter_iff, mem_prod] at *
    tauto
  have e1R : (c ×ˢ {(1 : ℝ)}) ∩ (d ×ˢ {1}) = q ×ˢ {1} := by
    ext x
    have hx := Set.ext_iff.mp hcd x.1
    simp only [mem_inter_iff, mem_prod] at *
    tauto
  have hinter := rlY
    hV hUV hUC hUf hVf hbc hd.1
  have hball := hUb.gbU hVb (hb.prod_singleton (1 : ℝ))
    (hc.prod_singleton (1 : ℝ)) (hd.prod_singleton (1 : ℝ)) dYp e1R hinter
  simpa only [union_prod] using hball
end Set
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier]
structure auV (i : Fin (F.event T hT).w6) where
  radius : ℝ
  width : ℝ
  radius_pos : 0 < radius
  anr : 0 < width
  bQE : width < radius
  fsk : F.n5.metric.ball 0
    (F.n5.s9.radius + 4) = Metric.ball 0 radius
  kbd : Metric.ball (0 : cZ) (radius + width) ⊆
    F.n5.metric.ball 0 (F.n5.s9.radius + 5)
  ccL : {x : cZ | radius - width < ‖x‖ ∧ ‖x‖ < radius + width} ⊆
    F.n5.metric.ball 0 (F.n5.s9.radius + 5) ∩
      ((F.event T hT).ah7 i).at6 ⁻¹'
        (((F.event T hT).ah7 i).collapse ''
          ((F.event T hT).vP i).b9.region (-((F.event T hT).vP i).b9.epsilon⁻¹) 1)
  aahj : (F.event T hT).atJ i ''
    (((F.event T hT).ah7 i).at6 '' Metric.closedBall 0 radius) =
      ((F.event T hT).caps i).carrier
theorem qEW (i : Fin (F.event T hT).w6) :
    Nonempty (auV F T hT i) := by
  obtain ⟨r, hr, hball, hcap⟩ := aady F T hT i
  obtain ⟨c, hc, hcr, hdom, cax⟩ :=
    aahk ((F.event T hT).ah7 i) hr hball
  exact ⟨⟨r, c, hr, hc, hcr, hball, hdom, cax, hcap⟩⟩
namespace auV
variable {F T hT} {i : Fin (F.event T hT).w6}
  (P : auV F T hT i)
noncomputable def ball : ahm (F.slice T) :=
  iLy F T hT i P.radius P.width P.anr P.bQE P.kbd
theorem mBH : P.ball.closedBall = ((F.event T hT).caps i).carrier :=
  aahl F T hT i P.radius P.width P.anr P.bQE
    P.kbd P.aahj
noncomputable def collar : e8 → (F.slice (F.event T hT).kQ).carrier :=
  cUW F T hT i P.radius P.width
noncomputable def cwa : (F.slice (F.event T hT).kQ).carrier → e8 :=
  iLE F T hT i P.radius P.width
noncomputable def b7v :
    Qa e8 (F.slice (F.event T hT).kQ).carrier where
  toFun := P.collar
  invFun := P.cwa
  source := Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1
  target := P.collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)
  map_source' := fun z hz => Set.mem_image_of_mem _ hz
  map_target' := by
    rintro x ⟨z, hz, rfl⟩
    change iLE F T hT i P.radius P.width
      (cUW F T hT i P.radius P.width z) ∈ _
    rw [mB5 F T hT i P.anr P.bQE P.ccL hz]
    exact hz
  left_inv' := mB5 F T hT i P.anr P.bQE P.ccL
  right_inv' := aahm F T hT i P.anr P.bQE P.ccL
  continuousOn_toFun :=
    (fr5 F T hT i P.anr P.bQE P.ccL).continuousOn
  continuousOn_invFun :=
    (iKy F T hT i P.anr P.bQE P.ccL).continuousOn
  open_source := isOpen_univ.prod isOpen_Ioo
  open_target := aahn F T hT i P.anr P.bQE P.ccL
theorem iKz {U : Set e8} (hU : IsOpen U)
    (hsub : U ⊆ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) : IsOpen (P.collar '' U) :=
  P.b7v.isOpen_image_of_subset_source hU hsub
theorem qJ0 : P.collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) ⊆
    (F.event T hT).aaA.inverse '' ((F.event T hT).vP i).b9.carrier := by
  rintro x ⟨z, hz, rfl⟩
  exact ⟨cwe ((F.event T hT).ah7 i) P.radius P.width z,
    (qHG _ P.anr P.bQE P.ccL hz).1, rfl⟩
theorem f4P {j : Fin (F.event T hT).w6}
    (Q : auV F T hT j) (hij : i ≠ j) :
    Disjoint (P.collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1))
      (Q.collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)) :=
  ((Set.disjoint_image_iff (aaho F T hT)).mpr
    ((F.event T hT).dD0 i j hij)).mono
      P.qJ0 Q.qJ0
theorem eA4 : P.collar '' (Set.univ ×ˢ ({0} : Set ℝ)) =
    (F.event T hT).aaA.inverse '' ((F.event T hT).vP i).b9.lK :=
  qJ1 F T hT i P.radius_pos P.width P.fsk
theorem cKM (z : aZ) (s : ℝ) (hs : s ∈ Set.Ioo (-1 : ℝ) 0) :
    P.collar (z, s) = (F.event T hT).abT.inverse (P.ball.map ((1 - s) • z.val)) :=
  aahp F T hT i P.anr P.bQE P.ccL
    P.fsk P.kbd z s hs
theorem eZE : P.collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0) ⊆
    interior (F.event T hT).acu := by
  have hsub : (Set.univ : Set aZ) ×ˢ Set.Ioo (-1 : ℝ) 0 ⊆
      Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 := by
    intro z hz
    exact ⟨hz.1, hz.2.1, hz.2.2.trans zero_lt_one⟩
  apply (P.iKz (isOpen_univ.prod isOpen_Ioo) hsub).subset_interior_iff.mpr
  rintro x ⟨⟨z, s⟩, hs, rfl⟩
  exact qJ2 F T hT i P.anr P.bQE
    P.ccL hs.2 P.fsk
theorem mAk :
    Disjoint (P.collar '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1)) (F.event T hT).acu :=
  aahq F T hT i P.anr P.bQE P.ccL
    P.fsk
theorem aahr :
    IsClosed {q : Metric.ball (0 : cZ) 2 × ↥((F.event T hT).acuᶜ) |
      1 < ‖q.1.val‖ ∧ P.collar (bud q.1.val) = q.2.val} :=
  aahs F T hT i P.anr P.bQE P.ccL
    P.fsk
end auV
end PoincareMT.M38
end
section
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
namespace PoincareMT.M38
variable {Q : Type*} [Qb Q] [Qh cZ Q]
  (C : bhy Q)
theorem iLo (z : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) : C.collar (z, s) ∈ C.sphere ↔ s = 0 := by
  constructor
  · intro h
    obtain ⟨⟨w, t⟩, ⟨_, ht⟩, hwt⟩ := C.c1S.symm.subset h
    have ht0 : t = 0 := ht
    subst t
    exact congrArg Prod.snd (C.dck ⟨mem_univ _, hs⟩
      (by simp) hwt.symm)
  · rintro rfl
    exact C.c1S.subset ⟨(z, 0), ⟨mem_univ _, rfl⟩, rfl⟩
theorem ka3 (z : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) : C.collar (z, s) ∈ C.ayh ↔ s < 0 := by
  constructor
  · intro h
    by_contra hn
    rcases eq_or_lt_of_le (le_of_not_gt hn) with hzero | hpos
    · exact disjoint_left.mp C.bTw
        ((iLo C z hs).mpr hzero.symm) (Or.inl h)
    · exact disjoint_left.mp C.disjoint h
        (C.do5 ⟨(z, s), ⟨mem_univ _, hpos, hs.2⟩, rfl⟩)
  · intro h
    exact C.dSZ ⟨(z, s), ⟨mem_univ _, hs.1, h⟩, rfl⟩
theorem aad4 (z : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) :
    C.collar (z, s) ∈ closure C.ayh ↔ s ≤ 0 := by
  rw [(gQc C).1, mem_union,
    ka3 C z hs,
    iLo C z hs]
  exact le_iff_lt_or_eq.symm
theorem aad5 {O : Set Q}
    (hO : IsOpen O) (hSO : C.sphere ⊆ O) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧
      C.collar '' (univ ×ˢ Icc (-R) R) ⊆ O := by
  let c := gQd C
  let W := c.source ∩ c ⁻¹' O
  have hW : IsOpen W := c.toOpenPartialHomeomorph.isOpen_inter_preimage hO
  have hzero : (univ : Set aZ) ×ˢ ({0} : Set ℝ) ⊆ W := by
    rintro ⟨z, s⟩ ⟨_, hs⟩
    have hs0 : s = 0 := hs
    subst s
    exact ⟨by simp [c, gQd],
      hSO ((iLo C z (by norm_num)).mpr rfl)⟩
  obtain ⟨U, V, _, hV, hU, hV0, hUV⟩ := generalized_tube_lemma
    (isCompact_univ : Qf (univ : Set aZ)) isCompact_singleton hW hzero
  obtain ⟨r, hr, hrv⟩ := Metric.isOpen_iff.mp hV 0 (hV0 (by simp))
  let R := min (r / 2) (1 / 2)
  have hR : 0 < R := lt_min (by positivity) (by norm_num)
  refine ⟨R, hR, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  rintro _ ⟨⟨z, s⟩, ⟨_, hs⟩, rfl⟩
  have hsr : |s| < r := (abs_le.mpr hs).trans_lt
    ((min_le_left _ _).trans_lt (by linarith))
  exact (hUV ⟨hU (mem_univ z), hrv (by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hsr)⟩).2
variable [T2Space Q]
theorem aad6 {O : Set Q}
    (hO : IsOpen O) (hSO : C.sphere ⊆ O) :
    ∃ (e : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞)
      (H : Diffeomorph (𝓡 3) (𝓡 3) Q Q ∞),
      StrictMono e ∧ e 0 ∈ Ioo (-1 : ℝ) 0 ∧
      (∀ (z : aZ) (s : ℝ), s ∈ Ioo (-1 : ℝ) 1 →
        H (C.collar (z, s)) = C.collar (z, e s)) ∧
      H '' closure C.ayh ⊆ C.ayh ∧
      ∀ x : Q, x ∉ O → H x = x := by
  obtain ⟨R, hR, hR1, hRO⟩ := aad5 C hO hSO
  let c := gQd C
  obtain ⟨e, H, he, he0, heR, a4o, hH, auH⟩ :=
    aad7 c hR hR1 rfl
  change ∀ (z : aZ) (s : ℝ), s ∈ Ioo (-1 : ℝ) 1 →
    H (C.collar (z, s)) = C.collar (z, e s) at hH
  have fg3 : e (-1) = -1 := a4o (-1) (by simpa using hR1.le)
  have dMU : C.collar '' (univ ×ˢ Icc (-R) R) ⊆ c.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact c.map_source ⟨mem_univ _, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  refine ⟨e, H, he, ⟨by linarith, he0⟩, hH, ?_,
    fun x hx => auH x (fun h => hx (hRO h))⟩
  rintro _ ⟨x, hx, rfl⟩
  by_cases hxc : x ∈ c.target
  · let z := c.symm x
    have hz : z ∈ univ ×ˢ Ioo (-1 : ℝ) 1 := c.map_target hxc
    have hcx : C.collar z = x := c.toPartialEquiv.right_inv hxc
    have hs : z.2 ≤ 0 :=
      (aad4 C z.1 hz.2).mp (hcx.symm ▸ hx)
    have hes : e z.2 ∈ Ioo (-1 : ℝ) 1 :=
      ⟨by simpa only [fg3] using he hz.2.1, (he.monotone hs).trans_lt (he0.trans
        (by norm_num))⟩
    rw [← hcx, hH z.1 z.2 hz.2]
    exact (ka3 C z.1 hes).mpr
      ((he.monotone hs).trans_lt he0)
  · rw [auH x (fun h => hxc (dMU h))]
    rcases (gQc C).1.subset hx with fO | aaW
    · exact fO
    · obtain ⟨z, rfl⟩ := (mBe C).symm.subset aaW
      exact (hxc (c.map_source (by simp [c, gQd]))).elim
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qb M] [T2Space M]
  [Qh (Qc ℝ (Fin 2)) M] [Qi (𝓡 2) ∞ M]
namespace aeO.aqm
variable {r : M → ℝ} {p : M} {P : aeO r p}
  {x : Bool × Bool → M} (B : aqm P x)
noncomputable def dkU (i : Bool × Bool) : Set Plane :=
  affineSegment ℝ
    (chartAt Plane (x i) (P.aBb i (B.scale, 0)))
    (chartAt Plane (x i) (P.aBb i (0, B.scale)))
noncomputable def bma (i : Bool × Bool) : Plane →ᵃ[ℝ] ℝ :=
  Classical.choose (Poincare.Topology.Plane.dQE
    (chartAt Plane (x i) (P.aBb i (B.scale, 0)))
    (chartAt Plane (x i) (P.aBb i (0, B.scale))))
omit [T2Space M] in
theorem ceX (i : Bool × Bool) :
    Function.Surjective (B.bma i) ∧
      B.dkU i ⊆ {z | B.bma i z = 0} := by
  simpa only [dkU, bma, affineSegment_eq_segment] using
    Classical.choose_spec (Poincare.Topology.Plane.dQE
      (chartAt Plane (x i) (P.aBb i (B.scale, 0)))
      (chartAt Plane (x i) (P.aBb i (0, B.scale))))
private theorem adPZ (T : vE) (i : Bool × Bool)
    (hsource : T.tobzA.support ⊆ (chartAt Plane (x i)).target)
    (kS : ((chartAt Plane (x i)).symm '' T.tobzA.support) ∩
      (B.face i).carrier ⊆ ((B.face i).boundary 0).map '' Icc (0 : ℝ) 1)
    (hmono : T.aFJ (B.bma i)) (t : T.Triangle) :
    aqX (chartAt Plane (x i)).symm (B.coordinates i)
      (acE T t) (afS B.iO) := by
  let C := (chartAt Plane (x i)).symm
  let K := convexHull ℝ (range (acE T t))
  have hK : K ⊆ C.source := (aMZ T t).trans hsource
  have hA : B.dkU i ⊆ C.source := B.jlP i
  have hconvex : Convex ℝ (B.dkU i) := by
    change Convex ℝ (affineSegment ℝ _ _)
    rw [affineSegment_eq_segment]
    exact convex_segment _ _
  have ahd : C '' B.dkU i = ((B.face i).boundary 0).map '' Icc (0 : ℝ) 1 :=
    (B.gpu i).symm
  have hAP : C '' B.dkU i ⊆ (B.face i).carrier :=
    ahd.subset.trans (((B.face i).aPE 0).trans
      (B.face i).aoL.frontier_subset)
  have hbound : (C '' K) ∩ (B.face i).carrier ⊆ C '' B.dkU i := by
    rw [ahd]
    exact (inter_subset_inter_left _ (image_mono (aMZ T t))).trans
      kS
  have heq : (C '' K) ∩ (B.face i).carrier = C '' (K ∩ B.dkU i) := by
    apply subset_antisymm
    · rintro y ⟨⟨z, hz, rfl⟩, hp⟩
      obtain ⟨w, hw, hwz⟩ := hbound ⟨mem_image_of_mem C hz, hp⟩
      have e0q := C.injOn (hA hw) (hK hz) hwz
      subst w
      exact ⟨z, ⟨hz, hw⟩, rfl⟩
    · rintro y ⟨z, ⟨hz, ha⟩, rfl⟩
      exact ⟨mem_image_of_mem C hz, hAP (mem_image_of_mem C ha)⟩
  have kH : (∀ k, 0 ≤ B.bma i (acE T t k)) ∨
      (∀ k, B.bma i (acE T t k) ≤ 0) := by
    have aeu (k : Fin 3) : acE T t k ∈ T.azs t.1 := by
      change _ ∈ convexHull ℝ (T.position '' (t.1 : Set T.Vertex))
      rw [← aJD]
      exact subset_convexHull ℝ _ (mem_range_self _)
    rcases hmono.d4w T t with hpos | hneg
    · exact Or.inl (fun k => hpos _ (aeu k))
    · exact Or.inr (fun k => hneg _ (aeu k))
  apply aqX.jym C (B.coordinates i)
    (acE T t) (afS B.iO) hK
    (B.aVt i) (B.dkU i) hconvex
    (by simpa only [← B.aCZ i] using heq) (B.bma i)
    (B.ceX i).1 kH (B.ceX i).2 0
  rw [← B.aCZ i]
  apply hbound.trans
  rw [ahd, B.amf]
  have himage (p q : Plane) : adz p q '' Icc (0 : ℝ) 1 =
      affineSegment ℝ p q := by
    unfold affineSegment
    congr 1
    funext u
    simp [adz, AffineMap.lineMap_apply, add_comm]
  rw [← himage, image_image]
  exact Subset.rfl
end aeO.aqm
namespace afO
variable (D : afO (M := M))
  {P : ∀ p : D.vertices, aeO D.radius (p : M)}
  {x : D.vertices → Bool × Bool → M}
  (caps : ∀ p, aeO.aqm (P p) (x p))
  (region : D.vertices → Bool × Bool → D.regions)
noncomputable def kAo (R : D.regions) : List (Plane →ᵃ[ℝ] ℝ) := by
  classical
  exact (Finset.univ : Finset {a : D.vertices × (Bool × Bool) // region a.1 a.2 = R}).toList.map
    (fun a => (caps a.1.1).bma a.1.2)
omit [T2Space M] in
theorem eoD {R : D.regions}
    {p : D.vertices} {i : Bool × Bool} (hassign : region p i = R) :
    (caps p).bma i ∈ D.kAo caps region R := by
  classical
  exact List.mem_map.mpr ⟨⟨(p, i), hassign⟩, by simp, rfl⟩
theorem adP0
    (chart : D.regions → D.centers)
    (hx : ∀ p i, x p i = (chart (region p i) : M))
    (wD : ∀ p i, ((caps p).face i).carrier ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i)))
    {R : D.regions} {p : D.vertices} {i : Bool × Bool} (hassign : region p i = R)
    (T : vE)
    (hsource : T.tobzA.support ⊆ (chartAt Plane (chart R : M)).target)
    {collar : Set M} (ad6 : D.aYG caps region R ⊆ collar)
    (hinterior : Disjoint ((chartAt Plane (chart R : M)).symm '' T.tobzA.support)
      (interior collar))
    (nx9 : Disjoint ((chartAt Plane (chart R : M)).symm '' T.tobzA.support)
      (acU D.centers D.radius))
    (hmono : T.aFJ ((caps p).bma i)) (t : T.Triangle) :
    aqX (chartAt Plane (chart R : M)).symm
      ((caps p).coordinates i) (acE T t) (afS (caps p).iO) := by
  have hxR : x p i = (chart R : M) := by rw [hx p i, hassign]
  have kS := D.adMv caps region
    wD hassign ad6 hinterior nx9
  simpa only [hxR] using (caps p).adPZ T i
    (by simpa only [hxR] using hsource) (by simpa only [hxR] using kS) hmono t
theorem adPA
    (chart : D.regions → D.centers)
    (hx : ∀ p i, x p i = (chart (region p i) : M))
    (wD : ∀ p i, ((caps p).face i).carrier ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i)))
    (R : D.regions) (T : vE)
    (hsource : T.tobzA.support ⊆ (chartAt Plane (chart R : M)).target)
    {collar : Set M} (ad6 : D.aYG caps region R ⊆ collar)
    (hinterior : Disjoint ((chartAt Plane (chart R : M)).symm '' T.tobzA.support)
      (interior collar))
    (nx9 : Disjoint ((chartAt Plane (chart R : M)).symm '' T.tobzA.support)
      (acU D.centers D.radius))
    (hmono : ∀ l ∈ D.kAo caps region R, T.aFJ l) :
    ∀ p i, region p i = R → ∀ t : T.Triangle,
      aqX (chartAt Plane (chart R : M)).symm
        ((caps p).coordinates i) (acE T t) (afS (caps p).iO) := by
  intro p i hassign t
  exact D.adP0 caps region chart hx wD hassign T hsource ad6
    hinterior nx9
    (hmono _ (D.eoD caps region hassign)) t
end afO
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface.afO
universe u
variable {M : Type u} [Qb M] [T2Space M]
  [Qh (Qc ℝ (Fin 2)) M] [Qi (𝓡 2) ∞ M]
  (D : afO (M := M))
  (chart : D.regions → D.centers) (cut : D.ajr → Bool → ℝ)
  (S : ∀ p : D.aoB,
    D.aGE p.1.2 p.1.1
      (chartAt (Qc ℝ (Fin 2)) (chart p.1.1 : M)).symm
      (cut p.1.2 false) (1 - cut p.1.2 true))
  {aWZ aVw : D.aoB → Qc ℝ (Fin 2)}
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
omit [T2Space M] in
theorem adPU (p : D.aoB) :
    D.ele cut p.1.2 ⊆ D.aZu chart cut S K B caps region p.1.1 := by
  rw [← D.adOQ chart cut S p]
  apply iUnion_subset
  intro i q hq
  apply Or.inr
  exact mem_iUnion.mpr ⟨⟨⟨p, i⟩, rfl⟩,
    (B p i).r4g ((S p).aAR i) hq⟩
include L T
theorem adPV (p : D.aoB) :
    (D.edge p.1.2.1 p.1.2.2).map '' Icc (0 : ℝ) 1 ⊆
      D.aZu chart cut S K B caps region p.1.1 := by
  intro q hq
  rcases D.adN1 (cut := cut) p.1.2 hq with
    (hleft | agG) | hright
  · apply Or.inl
    exact mem_iUnion.mpr ⟨⟨(D.afi p.1.2 false, (L p).ab0), (L p).ab0_region⟩,
      ((caps (D.afi p.1.2 false)).face (L p).ab0).aoL.frontier_subset
        ((((caps (D.afi p.1.2 false)).face (L p).ab0).aPE
          (L p).aZt) ((L p).jlb.symm ▸ hleft))⟩
  · exact D.adPU chart cut S K B region caps p agG
  · apply Or.inl
    exact mem_iUnion.mpr ⟨⟨(D.afi p.1.2 true, (T p).ab0), (T p).ab0_region⟩,
      ((caps (D.afi p.1.2 true)).face (T p).ab0).aoL.frontier_subset
        ((((caps (D.afi p.1.2 true)).face (T p).ab0).aPE
          (T p).aZt) ((T p).jlb.symm ▸ hright))⟩
theorem adPW (R : D.regions) :
    closure (connectedComponentIn (acU D.centers D.radius)ᶜ R) ∩
      acU D.centers D.radius ⊆
        D.aZu chart cut S K B caps region R := by
  rintro q ⟨hq, hK⟩
  have cW : q ∈ frontier (connectedComponentIn
      (acU D.centers D.radius)ᶜ R) :=
    ⟨hq, fun hi => (connectedComponentIn_subset _ _ (interior_subset hi)) hK⟩
  rw [D.nxD R] at cW
  obtain ⟨e, he⟩ := mem_iUnion.mp cW
  exact D.adPV chart cut S K B region caps L T
    ⟨(R, e.1), e.2⟩ he
end PoincareMT.Topology.Surface.afO
end
section
open Set
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.anf
open Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface.afO
universe u
variable {M : Type u} [Qb M] [T2Space M]
  [Qh (Qc ℝ (Fin 2)) M] [Qi (𝓡 2) ∞ M]
  (D : afO (M := M))
  (chart : D.regions → D.centers) (cut : D.ajr → Bool → ℝ)
  (S : ∀ p : D.aoB,
    D.aGE p.1.2 p.1.1
      (chartAt (Qc ℝ (Fin 2)) (chart p.1.1 : M)).symm
      (cut p.1.2 false) (1 - cut p.1.2 true))
  {aWZ aVw : D.aoB → Qc ℝ (Fin 2)}
  (K : ∀ p, (S p).aPD (aWZ p) (aVw p)) {δ r : ℝ}
  (B : ∀ p i, ((S p).piece i).azF ((K p).atz i) δ r r)
  (cores : D.regions → vE)
abbrev e65 :=
  (D.vertices × (Bool × Bool)) ⊕
    ((Σ a : D.aGD chart cut S,
      Fin (B a.1 a.2).faces.interface.count × Bool) ⊕
      (Σ R : D.regions, (cores R).Triangle))
variable {P : ∀ p : D.vertices, aeO D.radius (p : M)}
  {x : D.vertices → Bool × Bool → M}
  (caps : ∀ p, aeO.aqm (P p) (x p))
noncomputable def dyt
    (i : D.e65 chart cut S K B cores) :
    Qa (Qc ℝ (Fin 2)) M :=
  Sum.elim (fun a => (caps a.1).coordinates a.2)
    (Sum.elim (fun a => (B a.1.1 a.1.2).faces.adI a.2)
      (fun a => (chartAt (Qc ℝ (Fin 2)) (chart a.1 : M)).symm)) i
noncomputable def fAk
    (i : D.e65 chart cut S K B cores) :
    AffineBasis (Fin 3) ℝ (Qc ℝ (Fin 2)) :=
  Sum.elim (fun a => afS (caps a.1).iO)
    (Sum.elim (fun a => (B a.1.1 a.1.2).faces.aa5 a.2)
      (fun a => acE (cores a.1) a.2)) i
noncomputable def r16
    (i : D.e65 chart cut S K B cores) : M :=
  Sum.elim (fun a => x a.1 a.2)
    (Sum.elim (fun a => ((B a.1.1 a.1.2).faces.face a.2).chart)
      (fun a => (chart a.1 : M))) i
omit [T2Space M] in
theorem r13
    (i : D.e65 chart cut S K B cores) :
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ (D.dyt chart cut S K B cores caps i)
      (D.dyt chart cut S K B cores caps i).source := by
  rcases i with a | (a | a)
  · exact (caps a.1).bLd a.2
  · exact (B a.1.1 a.1.2).faces.ce5
      (bH0 _ _
        (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞))
        (contMDiffOn_chart (I := 𝓡 2) (n := ∞))).1 a.2
  · exact contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞)
omit [T2Space M] in
theorem r14
    (i : D.e65 chart cut S K B cores) :
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ (D.dyt chart cut S K B cores caps i).symm
      (D.dyt chart cut S K B cores caps i).target := by
  rcases i with a | (a | a)
  · exact (caps a.1).cYR a.2
  · exact (B a.1.1 a.1.2).faces.ckO
      (bH0 _ _
        (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞))
        (contMDiffOn_chart (I := 𝓡 2) (n := ∞))).2 a.2
  · exact contMDiffOn_chart (I := 𝓡 2) (n := ∞)
omit [T2Space M] in
theorem r15
    (bgX : ∀ R, (cores R).tobzA.support ⊆
      (chartAt (Qc ℝ (Fin 2)) (chart R : M)).target)
    (i : D.e65 chart cut S K B cores) :
    convexHull ℝ (range (D.fAk chart cut S K B cores caps i)) ⊆
      (D.dyt chart cut S K B cores caps i).source := by
  rcases i with a | (a | a)
  · exact (caps a.1).aVt a.2
  · exact (B a.1.1 a.1.2).faces.bdy a.2
  · exact (aMZ (cores a.1) a.2).trans (bgX a.1)
omit [T2Space M] in
theorem adJ8
    (bgX : ∀ R, (cores R).tobzA.support ⊆
      (chartAt (Qc ℝ (Fin 2)) (chart R : M)).target)
    (i : D.e65 chart cut S K B cores) :
    D.dyt chart cut S K B cores caps i ''
        convexHull ℝ (range (D.fAk chart cut S K B cores caps i)) ⊆
      (chartAt (Qc ℝ (Fin 2))
        (D.r16 chart cut S K B cores (x := x) i)).source := by
  rcases i with a | (a | a)
  · rintro q ⟨z, hz, rfl⟩
    exact (caps a.1).eoP a.2
      (((caps a.1).coordinates a.2).mapsTo ((caps a.1).aVt a.2 hz))
  · exact (B a.1.1 a.1.2).faces.nxl a.2
  · rintro q ⟨z, hz, rfl⟩
    exact (chartAt (Qc ℝ (Fin 2)) (chart a.1 : M)).symm.mapsTo
      (bgX a.1 (aMZ (cores a.1) a.2 hz))
omit [T2Space M] in
theorem adJ9
    (region : D.vertices → Bool × Bool → D.regions)
    (hcover : ∀ R : D.regions, closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ R) =
        D.aZu chart cut S K B caps region R ∪
          (chartAt (Qc ℝ (Fin 2)) (chart R : M)).symm ''
            (cores R).tobzA.support) :
    (⋃ i : D.e65 chart cut S K B cores,
      D.dyt chart cut S K B cores caps i ''
        convexHull ℝ (range (D.fAk chart cut S K B cores caps i))) = univ := by
  apply eq_univ_of_forall
  intro q
  have hq : q ∈ ⋃ R ∈ D.regions, closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ R) := by
    rw [D.hoF]
    trivial
  obtain ⟨R, hR, hq⟩ := mem_iUnion₂.mp hq
  rw [hcover ⟨R, hR⟩] at hq
  rcases hq with (hq | hq) | hq
  · obtain ⟨a, ha⟩ := mem_iUnion.mp hq
    refine mem_iUnion.mpr ⟨.inl a.1, ?_⟩
    exact (caps a.1.1).aCZ a.1.2 ▸ ha
  · obtain ⟨a, ha⟩ := mem_iUnion.mp hq
    obtain ⟨j, hj⟩ := mem_iUnion.mp ha
    refine mem_iUnion.mpr ⟨.inr (.inl ⟨a.1, j⟩), ?_⟩
    exact (B a.1.1 a.1.2).faces.aLP j ▸ hj
  · rw [← dNN, image_iUnion] at hq
    obtain ⟨t, ht⟩ := mem_iUnion.mp hq
    exact mem_iUnion.mpr ⟨.inr (.inr ⟨⟨R, hR⟩, t⟩), ht⟩
end PoincareMT.Topology.Surface.afO
end
section
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface.afO
universe u
variable {M : Type u} [Qb M] [T2Space M]
  [Qh (Qc ℝ (Fin 2)) M] [Qi (𝓡 2) ∞ M]
  (D : afO (M := M))
  (chart : D.regions → D.centers) (cut : D.ajr → Bool → ℝ)
  (S : ∀ p : D.aoB,
    D.aGE p.1.2 p.1.1
      (chartAt (Qc ℝ (Fin 2)) (chart p.1.1 : M)).symm
      (cut p.1.2 false) (1 - cut p.1.2 true))
  {aWZ aVw : D.aoB → Qc ℝ (Fin 2)}
  (K : ∀ p, (S p).aPD (aWZ p) (aVw p)) {δ r : ℝ}
  (B : ∀ p i, ((S p).piece i).azF ((K p).atz i) δ r r)
def ghK (R : D.regions) : Set M :=
  ⋃ a : {a : D.aGD chart cut S // a.1.1.1 = R},
    (B a.1.1 a.1.2).faces.bqG
omit [T2Space M] in
theorem adP5 (R : D.regions) :
    Qf (D.ghK chart cut S K B R) :=
  isCompact_iUnion (fun a => (B a.1.1 a.1.2).faces.eNT)
omit [T2Space M] in
theorem adP6
    (mo : ∀ p i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, 0 < z → z < δ →
      ((S p).piece i).strip ((K p).atz i) (t, z) ∈ connectedComponentIn
        (acU D.centers D.radius)ᶜ p.1.1) (R : D.regions) :
    D.ghK chart cut S K B R ⊆ connectedComponentIn
      (acU D.centers D.radius)ᶜ R := by
  intro q hq
  obtain ⟨a, ha⟩ := mem_iUnion.mp hq
  rw [← (B a.1.1 a.1.2).faces.dNJ] at ha
  obtain ⟨t, ht, rfl⟩ := ha
  change (B a.1.1 a.1.2).faces.coordinates
    (m8.symm (t, (B a.1.1 a.1.2).faces.height t)) ∈ _
  rw [(B a.1.1 a.1.2).bLe]
  simpa only [a.property] using mo a.1.1 a.1.2 t ht _
    ((B a.1.1 a.1.2).cxD ht).1 ((B a.1.1 a.1.2).cxD ht).2
variable {P : ∀ p : D.vertices, aeO D.radius (p : M)}
  {x : D.vertices → Bool × Bool → M}
  (caps : ∀ p, aeO.aqm (P p) (x p))
  (region : D.vertices → Bool × Bool → D.regions)
def g2H (R : D.regions) : Set M :=
  D.i8V caps region R r ∪ D.ghK chart cut S K B R
omit [T2Space M] in
theorem adJK (hr : 0 ≤ r) (R : D.regions) :
    Qf (D.g2H chart cut S K B caps region R) :=
  (D.adP7 caps region R hr).union
    (D.adP5 chart cut S K B R)
theorem adP8
    (hlocal : ∀ p q, q ∈ (P p).carrier →
      (q ∈ acU D.centers D.radius ↔ q ∈ (P p).circles))
    (dv3 : ∀ p i, ((caps p).face i).carrier ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i)))
    (mo : ∀ p i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, 0 < z → z < δ →
      ((S p).piece i).strip ((K p).atz i) (t, z) ∈ connectedComponentIn
        (acU D.centers D.radius)ᶜ p.1.1)
    (hr : 0 < r) (R : D.regions) :
    D.g2H chart cut S K B caps region R ⊆ connectedComponentIn
      (acU D.centers D.radius)ᶜ R :=
  union_subset (D.adP9 caps region hlocal dv3 R hr)
    (D.adP6 chart cut S K B mo R)
theorem adJH
    (hlocal : ∀ p q, q ∈ (P p).carrier →
      (q ∈ acU D.centers D.radius ↔ q ∈ (P p).circles))
    (dv3 : ∀ p i, ((caps p).face i).carrier ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i)))
    (mo : ∀ p i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, 0 < z → z < δ →
      ((S p).piece i).strip ((K p).atz i) (t, z) ∈ connectedComponentIn
        (acU D.centers D.radius)ᶜ p.1.1)
    (hr : 0 < r) (R : D.regions) :
    Disjoint (D.g2H chart cut S K B caps region R)
      (acU D.centers D.radius) := by
  apply disjoint_left.mpr
  intro q hq hK
  exact connectedComponentIn_subset _ _
    (D.adP8 chart cut S K B caps region
      hlocal dv3 mo hr R hq) hK
end PoincareMT.Topology.Surface.afO
namespace PoincareMT.Topology.Surface
open Poincare.Topology.Plane
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
namespace afO.aE6.azF
open Poincare.Topology.Plane.Curves
universe u
variable {M : Type u} [Qb M] [T2Space M]
  [Qh (Qc ℝ (Fin 2)) M] [Qi (𝓡 2) ∞ M]
  {D : afO (M := M)} {e : D.ajr} {R : D.regions}
  {C : Qa Plane M} {a b : ℝ}
  {G : D.aE6 e R C a b} {ua wa ub wb : ℝ}
  {P : aF9 G.lower (G.parameter a) (G.parameter b) ua wa ub wb}
  {δ ra rb : ℝ} (B : G.azF P δ ra rb)
omit [T2Space M] in
private theorem adQa {q : ℝ × ℝ}
    (hq : m8.symm q ∈ B.faces.rE) :
    C.symm (B.faces.coordinates (m8.symm q)) =
      G.frame.symm (B.faces.cuts.coordinates B.faces.acq B.faces.ajT q) := by
  have hs := B.faces.a2C hq
  have hsC : G.frame.symm
      (B.faces.cuts.coordinates B.faces.acq B.faces.ajT q) ∈ C.source := by
    have h := hs.2.2
    change G.frame.symm (m8 (m8.symm
      (B.faces.cuts.coordinates B.faces.acq B.faces.ajT
        (m8 (m8.symm q))))) ∈ C.source at h
    simpa only [m8.apply_symm_apply] using h
  rw [B.faces.eJ7, d4B,
    m8.apply_symm_apply, C.left_inv hsC]
omit [T2Space M] in
theorem adQb :
    ∃ lines : List (Plane →ᵃ[ℝ] ℝ), (∀ l ∈ lines, Function.Surjective l) ∧
      C.symm '' B.faces.bqG ⊆ ⋃ l ∈ lines, {z | l z = 0} := by
  let v := fun k : Fin (B.faces.interface.count + 1) => G.frame.symm
    (B.faces.interface.cut k, G.lower (B.faces.interface.cut k) + B.faces.interface.height k)
  apply jw8
    (fun i : Fin B.faces.interface.count => v i.castSucc) (fun i => v i.succ)
  rintro z ⟨y, hy, rfl⟩
  rw [← B.faces.dNJ] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  have ht' := ht
  rw [← B.faces.dkT] at ht'
  obtain ⟨i, hi⟩ := mem_iUnion.mp ht'
  refine mem_iUnion.mpr ⟨i, ?_⟩
  have sW : m8.symm (t, B.faces.height t) ∈ B.faces.rE := by
    rw [B.faces.a7A]
    simpa only [mem_ofPred_eq, m8.apply_symm_apply] using
      And.intro ht (And.intro (B.faces.height_pos ht).le (le_refl (B.faces.height t)))
  change C.symm (B.faces.coordinates (m8.symm (t, B.faces.height t))) ∈ _
  rw [B.adQa sW]
  have ahG := (B.faces.interface.aKJ B.faces.acq
    B.faces.ajT i).kzl
      B.faces.acq B.faces.ajT
  have hmem : B.faces.cuts.coordinates B.faces.acq B.faces.ajT
      (t, B.faces.height t) ∈ segment ℝ
        (B.faces.interface.cut i.castSucc,
          G.lower (B.faces.interface.cut i.castSucc) + B.faces.interface.height i.castSucc)
        (B.faces.interface.cut i.succ,
          G.lower (B.faces.interface.cut i.succ) + B.faces.interface.height i.succ) := by
    rw [← ahG]
    refine ⟨t, hi, ?_⟩
    rw [B.faces.ce4 hi]
  have hmap := mem_image_of_mem G.frame.symm hmem
  change G.frame.symm.toLinearMap.toAffineMap _ ∈
    G.frame.symm.toLinearMap.toAffineMap '' _ at hmap
  rw [image_segment] at hmap
  exact hmap
end afO.aE6.azF
namespace aeO.aqm
universe u
variable {M : Type u} [Qb M]
  [Qh (Qc ℝ (Fin 2)) M] [Qi (𝓡 2) ∞ M]
  {r : M → ℝ} {p : M} {P : aeO r p}
  {x : Bool × Bool → M} (B : aqm P x)
theorem adQc (i : Bool × Bool) :
    ∃ l : Plane →ᵃ[ℝ] ℝ, Function.Surjective l ∧
      (chartAt Plane (x i)) '' (((B.face i).boundary 0).map '' Icc (0 : ℝ) 1) ⊆ {z | l z = 0} := by
  rw [B.adMs i, affineSegment_eq_segment]
  exact dQE _ _
end aeO.aqm
namespace afO
universe u
variable {M : Type u} [Qb M] [T2Space M]
  [Qh (Qc ℝ (Fin 2)) M] [Qi (𝓡 2) ∞ M]
  (D : afO (M := M))
  (chart : D.regions → D.centers) (cut : D.ajr → Bool → ℝ)
  (S : ∀ p : D.aoB,
    D.aGE p.1.2 p.1.1
      (chartAt Plane (chart p.1.1 : M)).symm (cut p.1.2 false) (1 - cut p.1.2 true))
  {aWZ aVw : D.aoB → Plane}
  (K : ∀ p, (S p).aPD (aWZ p) (aVw p)) {δ r : ℝ}
  (B : ∀ p i, ((S p).piece i).azF ((K p).atz i) δ r r)
omit [T2Space M] in
theorem adQd (R : D.regions) :
    ∃ lines : List (Plane →ᵃ[ℝ] ℝ), (∀ l ∈ lines, Function.Surjective l) ∧
      (chartAt Plane (chart R : M)) '' D.ghK chart cut S K B R ⊆
        ⋃ l ∈ lines, {z | l z = 0} := by
  rw [ghK, image_iUnion]
  apply gvZ
  intro a
  simpa only [OpenPartialHomeomorph.symm_symm, a.property] using
    (B a.1.1 a.1.2).adQb
variable {P : ∀ p : D.vertices, aeO D.radius (p : M)}
  {x : D.vertices → Bool × Bool → M}
  (caps : ∀ p, aeO.aqm (P p) (x p))
  (region : D.vertices → Bool × Bool → D.regions)
omit [T2Space M] in
theorem adQe
    (hx : ∀ p i, x p i = (chart (region p i) : M)) (R : D.regions) :
    ∃ lines : List (Plane →ᵃ[ℝ] ℝ), (∀ l ∈ lines, Function.Surjective l) ∧
      (chartAt Plane (chart R : M)) '' D.g2G caps region R ⊆
        ⋃ l ∈ lines, {z | l z = 0} := by
  rw [g2G, image_iUnion]
  apply gvZ
  intro a
  obtain ⟨l, hl, hcover⟩ := (caps a.1.1).adQc a.1.2
  refine ⟨[l], by simpa using hl, ?_⟩
  simp only [List.mem_singleton, iUnion_iUnion_eq_left]
  simpa only [hx, a.property] using hcover
omit [T2Space M] in
theorem adJN
    (hx : ∀ p i, x p i = (chart (region p i) : M)) (hr : 0 ≤ r) (R : D.regions) :
    ∃ lines : List (Plane →ᵃ[ℝ] ℝ), (∀ l ∈ lines, Function.Surjective l) ∧
      (chartAt Plane (chart R : M)) '' D.g2H chart cut S K B caps region R ⊆
        ⋃ l ∈ lines, {z | l z = 0} := by
  obtain ⟨lc, hc, hcap⟩ := D.adQe chart caps region hx R
  obtain ⟨lb, hb, sW⟩ := D.adQd chart cut S K B R
  refine ⟨lc ++ lb, ?_, ?_⟩
  · intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · exact hc l hl
    · exact hb l hl
  · have awd : D.i8V caps region R r ⊆
        D.g2G caps region R :=
      iUnion_mono (fun a => (caps a.1.1).r4R _ a.1.2 hr)
    rw [g2H, image_union]
    apply union_subset
    · intro z hz
      obtain ⟨l, hl⟩ := mem_iUnion.mp (hcap (image_mono awd hz))
      obtain ⟨hl, hz⟩ := mem_iUnion.mp hl
      exact mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨List.mem_append_left _ hl, hz⟩⟩
    · intro z hz
      obtain ⟨l, hl⟩ := mem_iUnion.mp (sW hz)
      obtain ⟨hl, hz⟩ := mem_iUnion.mp hl
      exact mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨List.mem_append_right _ hl, hz⟩⟩
end afO
end PoincareMT.Topology.Surface
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface.afO
namespace aGE
universe u
variable {M : Type u} [Qb M] [T2Space M]
  [Qh (Qc ℝ (Fin 2)) M] [Qi (𝓡 2) ∞ M]
  {D : afO (M := M)}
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
  {e : D.ajr} {R : D.regions}
  {S : D.aGE e R
    (chartAt (Qc ℝ (Fin 2)) (chart R)).symm (cut e false) (1 - cut e true)}
  (L : D.aNz P region chart B e R (S.piece S.asn) false (cut e false))
  (T : D.aNz P region chart B e R (S.piece S.asR) true (cut e true))
  (K : S.aPD L.direction T.direction)
include hdisjoint hlocal j8 hmatch
theorem aPD.adO2 (i : Fin S.count) :
    ∃ (ℓa ℓb : (ℝ × ℝ) →L[ℝ] ℝ) (Wa Wb : Set (ℝ × ℝ)),
      IsOpen Wa ∧ IsOpen Wb ∧
      ((S.piece i).parameter (S.cut i.castSucc),
        (S.piece i).lower ((S.piece i).parameter (S.cut i.castSucc))) ∈ Wa ∧
      ((S.piece i).parameter (S.cut i.succ),
        (S.piece i).lower ((S.piece i).parameter (S.cut i.succ))) ∈ Wb ∧
      ℓa ((S.piece i).frame (K.direction i.castSucc)) = 0 ∧
      ℓb ((S.piece i).frame (K.direction i.succ)) = 0 ∧
      0 < ℓa (1, deriv (S.piece i).lower ((S.piece i).parameter (S.cut i.castSucc))) ∧
      ℓb (1, deriv (S.piece i).lower ((S.piece i).parameter (S.cut i.succ))) < 0 ∧
      (∀ q ∈ D.cjP region chart B R (S.piece i).frame ∩ Wa,
        ℓa (q - ((S.piece i).parameter (S.cut i.castSucc),
          (S.piece i).lower ((S.piece i).parameter (S.cut i.castSucc)))) ≤ 0) ∧
      ∀ q ∈ D.cjP region chart B R (S.piece i).frame ∩ Wb,
        ℓb (q - ((S.piece i).parameter (S.cut i.succ),
          (S.piece i).lower ((S.piece i).parameter (S.cut i.succ)))) ≤ 0 := by
  have kO := D.kAi P B hdisjoint hlocal cut j8 hmatch e
  have hleft : ∃ (ℓ : (ℝ × ℝ) →L[ℝ] ℝ) (W : Set (ℝ × ℝ)),
      IsOpen W ∧
      ((S.piece i).parameter (S.cut i.castSucc),
        (S.piece i).lower ((S.piece i).parameter (S.cut i.castSucc))) ∈ W ∧
      ℓ ((S.piece i).frame (K.direction i.castSucc)) = 0 ∧
      0 < ℓ (1, deriv (S.piece i).lower ((S.piece i).parameter (S.cut i.castSucc))) ∧
      ∀ q ∈ D.cjP region chart B R (S.piece i).frame ∩ W,
        ℓ (q - ((S.piece i).parameter (S.cut i.castSucc),
          (S.piece i).lower ((S.piece i).parameter (S.cut i.castSucc)))) ≤ 0 := by
    by_cases hi : i = S.asn
    · subst i
      refine ⟨L.normal, L.neighborhood, L.a5x, ?_, ?_, ?_, ?_⟩
      · simpa only [S.ceY, S.aJ7, Bool.false_eq_true, ite_false] using
          L.nxX
      · simpa only [S.ceY, K.first] using L.nxY
      · simpa only [S.ceY, S.aJ7, Bool.false_eq_true, ite_false] using
          L.nxZ
      · simpa only [S.ceY, S.aJ7, Bool.false_eq_true, ite_false] using
          L.nx0
    · have fO : 0 < i.castSucc := by
        have hne : i.val ≠ 0 := fun hv => hi (Fin.ext hv)
        change 0 < i.val
        omega
      have civ : S.cut i.castSucc ∈ Ioo (cut e false) (1 - cut e true) := by
        constructor
        · simpa only [S.aJ7] using S.aof fO
        · simpa only [S.aId] using S.aof (Fin.castSucc_lt_last i)
      obtain ⟨ℓ, W, hW, hmem, hker, hsign, hsep⟩ :=
        D.r34 region chart B R (S.piece i).frame e cut kO
          (S.piece i).parameter (S.piece i).ghJ (S.piece i).cYV
          ((S.piece i).bEW ⟨le_rfl, (S.aAR i).le⟩) civ (K.jmu i) false
      exact ⟨ℓ, W, hW, hmem, hker, hsign, hsep⟩
  have hright : ∃ (ℓ : (ℝ × ℝ) →L[ℝ] ℝ) (W : Set (ℝ × ℝ)),
      IsOpen W ∧
      ((S.piece i).parameter (S.cut i.succ),
        (S.piece i).lower ((S.piece i).parameter (S.cut i.succ))) ∈ W ∧
      ℓ ((S.piece i).frame (K.direction i.succ)) = 0 ∧
      ℓ (1, deriv (S.piece i).lower ((S.piece i).parameter (S.cut i.succ))) < 0 ∧
      ∀ q ∈ D.cjP region chart B R (S.piece i).frame ∩ W,
        ℓ (q - ((S.piece i).parameter (S.cut i.succ),
          (S.piece i).lower ((S.piece i).parameter (S.cut i.succ)))) ≤ 0 := by
    by_cases hi : i = S.asR
    · subst i
      refine ⟨T.normal, T.neighborhood, T.a5x, ?_, ?_, ?_, ?_⟩
      · simpa only [S.b9r, S.aId, ite_true] using T.nxX
      · simpa only [S.b9r, K.last] using T.nxY
      · simpa only [S.b9r, S.aId, ite_true] using T.nxZ
      · simpa only [S.b9r, S.aId, ite_true] using T.nx0
    · have hlast : i.succ < Fin.last S.count := by
        have hne : i.succ ≠ Fin.last S.count := by
          intro he
          apply hi
          apply Fin.ext
          have hv := congrArg Fin.val he
          change i.val = S.count - 1
          change i.val + 1 = S.count at hv
          omega
        exact lt_of_le_of_ne (Fin.le_last i.succ) hne
      have civ : S.cut i.succ ∈ Ioo (cut e false) (1 - cut e true) := by
        constructor
        · have hzero : 0 < i.succ := by change 0 < i.val + 1; omega
          simpa only [S.aJ7] using S.aof hzero
        · simpa only [S.aId] using S.aof hlast
      obtain ⟨ℓ, W, hW, hmem, hker, hsign, hsep⟩ :=
        D.r34 region chart B R (S.piece i).frame e cut kO
          (S.piece i).parameter (S.piece i).ghJ (S.piece i).cYV
          ((S.piece i).bEW ⟨(S.aAR i).le, le_rfl⟩) civ (K.nxS i) true
      exact ⟨ℓ, W, hW, hmem, hker, hsign, hsep⟩
  obtain ⟨ℓa, Wa, hWa, ha, hka, hta, hsa⟩ := hleft
  obtain ⟨ℓb, Wb, hWb, hb, hkb, htb, hsb⟩ := hright
  exact ⟨ℓa, ℓb, Wa, Wb, hWa, hWb, ha, hb, hka, hkb, hta, htb, hsa, hsb⟩
theorem aPD.adJs (i : Fin S.count) :
    ∃ δ > 0, δ ≤ (K.atz i).radius ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, |z| < δ →
        (t, z) ∈ ((K.atz i).coordinates
          (S.piece i).parameter.open_target (S.piece i).a9X).source) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z : ℝ, |z| < δ →
        (K.atz i).coordinates (S.piece i).parameter.open_target (S.piece i).a9X (t, z) ∉
          D.cjP region chart B R (S.piece i).frame := by
  obtain ⟨ℓa, ℓb, Wa, Wb, hWa, hWb, ha, hb, hka, hkb, hta, htb, hsa, hsb⟩ :=
    K.adO2 P region chart B hdisjoint hlocal cut j8 hmatch L T i
  obtain ⟨δ, hδ, hδP, hsource, kO, _⟩ :=
    D.adOh region chart B R (S.piece i).frame
      hdisjoint hlocal cut j8 hmatch e
      (S.g2E i.castSucc).1 (S.g2E i.succ).2
      (S.piece i).parameter (S.piece i).a9X (S.piece i).bEW
      (S.piece i).ghJ (S.piece i).kAn (S.piece i).cYV
      ((S.piece i).dyo (S.aAR i)) (K.atz i)
      ℓa ℓb hka hkb hta htb hWa hWb ha hb hsa hsb
  exact ⟨δ, hδ, hδP, hsource, kO⟩
end aGE
end PoincareMT.Topology.Surface.afO
end
