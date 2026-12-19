/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Connected.LocallyConnected
import PoincareCore.Part286
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => NormedAddCommGroup
local notation:max "Qc" => NormedSpace
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => FundamentalGroup
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology Pointwise
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open Poincare.Geometry.Euclidean
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
theorem zOu
    {f : S2 → E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {v : E3} (hv : ‖v‖ = 1)
    (d : Qa E2 S2) (hds : closedBall 0 1 ⊆ d.source)
    {p : S2} (hp : p ∈ d '' closedBall 0 1) {b : Real}
    (hpb : inner Real v (f p) < b)
    (fq : ∀ x ∈ sphere (0 : E2) 1, inner Real v (f (d x)) = b)
    (hunique : ∀ x ∈ d '' closedBall 0 1,
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (f q)) x = 0 → x = p)
    (seed : S2)
    (xO : d '' closedBall 0 1 =
      closure (connectedComponentIn ((fun q => inner Real v (f q)) ⁻¹' Iio b) seed))
    (l7 : ∀ q, inner Real v (f q) = b →
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (f q)) q ≠ 0)
    (e : Qa E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, inner Real v (f (e x)) = inner Real v (f p) + ‖x‖ ^ 2)
    {ε : Real} (hε : 0 < ε) (T : Qa (S1 × Real) S2)
    (hTs : T.source = univ ×ˢ Ioo (-ε) ε)
    (γ : S1 → Hemisphere.Plane v)
    (cUA : ∀ q t, t ∈ Ioo (-ε) ε →
      f (T (q, t)) = (b + t) • v + (γ q : E3))
    (hTc : range (fun q : S1 => T (q, 0)) = d '' sphere (0 : E2) 1)
    (bwA : ∀ q : S1, ∀ t ∈ Ioo (-ε) 0, T (q, t) ∈ d '' ball 0 1) :
    ∃ l s : Real, ∃ hs : s < 0, l < b ∧
      ∃ B : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v),
      ∃ K : Set E3, IsCompact K ∧
      ∃ N : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        B '' sphere (0 : Hemisphere.Plane v) 1 = range γ ∧
        (∀ y ∉ K, N y = y) ∧
        (∃ δ : Real, 0 < δ ∧ ∀ y, b - δ ≤ inner Real v y → N y = y) ∧
        N '' (f '' (d '' closedBall 0 1)) =
          (agE hv l s hs.ne B '' ah3 v) ∪
          (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
            (Icc l b ×ˢ range γ) := by
  obtain ⟨r, hr, hrb, A, D, axY, ⟨δ, hδ, dfm⟩, oL⟩ :=
    zOv hf hv d hds hp hpb fq hunique
      seed xO l7 e he0 hep he hei zF hε T hTs γ cUA hTc bwA
      (show (0 : Real) < 1 by norm_num)
  let c := inner Real v (f p)
  let l := c + 2 * r ^ 2
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr.1
  have hab : c + (7 * r / 8) ^ 2 < b := by dsimp [c]; nlinarith
  have hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ (fun q => inner Real v (f q)) :=
    (innerSL Real v).contMDiff.comp hf.contMDiff
  have hstrict := (eAs hh d hds hp hpb fq hunique).2.2.2
  have htop := qxj d (fun q => inner Real v (f q)) b fq hstrict
  have mvk := qxk hv hr.1 hab f (d '' closedBall 0 1)
    (d '' sphere (0 : E2) 1) htop D axY oL
  let π := (Hemisphere.Plane v).orthogonalProjectionOnto
  have mvl : (fun q : S1 => π (D (f (T (q, 0))))) = fun q : S1 => A (γ q) := by
    funext q
    rw [cUA q 0 ⟨by linarith, hε⟩, add_zero, dfm b (γ q) (by linarith)]
    exact congrArg Prod.snd ((aDg hv).symm_apply_apply (b, A (γ q)))
  have mvm : π '' (D '' (f '' (d '' sphere (0 : E2) 1))) = range (fun q => A (γ q)) := by
    rw [← hTc]
    simp only [← range_comp, Function.comp_def]
    exact congrArg Set.range mvl
  have mvn : π '' ((fun q : Hemisphere.Plane v => b • v + (q : E3)) ''
      sphere (0 : Hemisphere.Plane v) r) = sphere (0 : Hemisphere.Plane v) r := by
    rw [image_image]
    have heq : (fun q : Hemisphere.Plane v => π (b • v + (q : E3))) = id := by
      funext q
      exact congrArg Prod.snd ((aDg hv).symm_apply_apply (b, q))
    rw [heq, image_id]
  have zOw : A '' range γ = sphere (0 : Hemisphere.Plane v) r := by
    rw [← range_comp]
    exact mvm.symm.trans ((congrArg (fun W : Set E3 => π '' W) mvk).trans mvn)
  have cJ3 : A.symm '' sphere (0 : Hemisphere.Plane v) r = range γ := by
    rw [← zOw, image_image]
    simp only [A.symm_apply_apply, image_id']
  let J : Hemisphere.Plane v ≃ₗᵢ[Real] E2 :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2 (by intro hv0; simp [hv0] at hv)).repr
  obtain ⟨C, hC, η, hη, P, ba3, _, aZv⟩ :=
    zN6 hv J c hr.1 hrb
  let B := C.trans A.symm
  have zOx : C '' sphere (0 : Hemisphere.Plane v) 1 = sphere 0 r := by
    rw [show (C : Hemisphere.Plane v → Hemisphere.Plane v) = (fun x => r • x) from funext hC]
    change r • sphere (0 : Hemisphere.Plane v) 1 = _
    rw [smul_sphere' hr.1.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hr.1, mul_one]
  have mvo : B '' sphere (0 : Hemisphere.Plane v) 1 = range γ := by
    change (A.symm ∘ C) '' sphere (0 : Hemisphere.Plane v) 1 = _
    rw [image_comp, zOx, cJ3]
  let L := agE hv 0 1 one_ne_zero A.symm
  have bUD (t : Real) (x : Hemisphere.Plane v) :
      L (t • v + (x : E3)) = t • v + (A.symm x : E3) := by
    have aae := (aDg hv).symm_apply_apply (t, x)
    have ht : inner Real v (t • v + (x : E3)) = t := congrArg Prod.fst aae
    have hx : (Hemisphere.Plane v).orthogonalProjectionOnto (t • v + (x : E3)) = x :=
      congrArg Prod.snd aae
    simp only [L, bgG, ht, hx, one_mul, zero_add]
  have igv : L '' (agE hv l (-(r ^ 2)) (neg_ne_zero.mpr hr2.ne') C ''
      ah3 v) =
      agE hv l (-(r ^ 2)) (neg_ne_zero.mpr hr2.ne') B ''
        ah3 v := by
    rw [← image_comp]
    apply image_congr
    intro z _
    change L (agE hv l (-(r ^ 2)) (neg_ne_zero.mpr hr2.ne') C z) = _
    rw [bgG hv l (-(r ^ 2)) (neg_ne_zero.mpr hr2.ne') C,
      bUD, bgG]
    rfl
  have zOy : L '' ((fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
      (Icc l b ×ˢ sphere (0 : Hemisphere.Plane v) r)) =
      (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) '' (Icc l b ×ˢ range γ) := by
    rw [← cJ3, image_image]
    ext y
    constructor
    · rintro ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
      exact ⟨(t, A.symm x), ⟨ht, mem_image_of_mem A.symm hx⟩, (bUD t x).symm⟩
    · rintro ⟨⟨t, _⟩, ⟨ht, x, hx, rfl⟩, rfl⟩
      exact ⟨(t, x), ⟨ht, hx⟩, bUD t x⟩
  let H := (D.trans P).trans L
  let w := min δ ((b - l) / 2)
  have hw : 0 < w := lt_min hδ (by dsimp [l, c]; linarith)
  have hwδ : w ≤ δ := min_le_left _ _
  have hwl : w ≤ (b - l) / 2 := min_le_right _ _
  have auH (y : E3) (hy : b - w ≤ inner Real v y) : H y = y := by
    change L (P (D y)) = y
    rw [ba3 _ (by rw [axY]; dsimp [l, c] at hwl; dsimp [c]; linarith)]
    have aae := (aDg hv).apply_symm_apply y
    change (inner Real v y) • v + ((Hemisphere.Plane v).orthogonalProjectionOnto y : E3) = y at aae
    conv_lhs => rw [← aae]
    rw [dfm _ _ (by linarith), bUD, A.symm_apply_apply]
    exact aae
  have bUh : H '' (f '' (d '' closedBall 0 1)) =
      (agE hv l (-(r ^ 2)) (neg_ne_zero.mpr hr2.ne') B '' ah3 v) ∪
      (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) '' (Icc l b ×ˢ range γ) := by
    simp only [H, Diffeomorph.coe_trans, image_comp]
    rw [oL, aZv, image_union, igv, zOy]
  have hcompact : IsCompact (f '' (d '' closedBall 0 1)) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn
      (d.continuousOn.mono hds)).image hf.contMDiff.continuous
  have hunit : (innerSL Real v) v = 1 := by
    simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq, hv, one_pow]
  obtain ⟨K, hK, N, hsupport, nT, hagree⟩ :=
    j63 (innerSL Real v) v hunit (b - w) H auH hcompact
  exact ⟨l, -(r ^ 2), neg_neg_of_pos hr2, hrb, B, K, hK, N, mvo,
    hsupport, ⟨w, hw, nT⟩, (image_congr hagree).trans bUh⟩
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Polygon
theorem qM4 {n : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (hP : P.vH)
    (amM : Function.Injective P) {r a b : ℝ} (hr : 0 < r) (hab : a < b)
    {f : (ℝ × ℝ) → (ℝ × ℝ)}
    (hf : fF f (Icc (-r) r ×ˢ Icc a b))
    (hinj : InjOn f (Ioo (-r) r ×ˢ Ioo a b))
    (mJ : ∀ x ∈ Icc (-r) r ×ˢ Icc a b, f x ∈ P.boundary ℝ ↔ x.1 = 0) :
    (f '' (Ioc 0 r ×ˢ Icc a b) ⊆ P.inside ∧
      f '' (Ico (-r) 0 ×ˢ Icc a b) ⊆ P.outside) ∨
    (f '' (Ico (-r) 0 ×ˢ Icc a b) ⊆ P.inside ∧
      f '' (Ioc 0 r ×ˢ Icc a b) ⊆ P.outside) := by
  let S := Icc (-r) r ×ˢ Icc a b
  let A := Ioc 0 r ×ˢ Icc a b
  let B := Ico (-r) 0 ×ˢ Icc a b
  have hAS : A ⊆ S := fun x hx ↦
    ⟨⟨(neg_nonpos.mpr hr.le).trans hx.1.1.le, hx.1.2⟩, hx.2⟩
  have hBS : B ⊆ S := fun x hx ↦
    ⟨⟨hx.1.1, hx.1.2.le.trans hr.le⟩, hx.2⟩
  have hA : IsPreconnected (f '' A) :=
    (isPreconnected_Ioc.prod isPreconnected_Icc).image f (hf.continuousOn.mono hAS)
  have hB : IsPreconnected (f '' B) :=
    (isPreconnected_Ico.prod isPreconnected_Icc).image f (hf.continuousOn.mono hBS)
  have hcomp : f '' A ∪ f '' B ⊆ (P.boundary ℝ)ᶜ := by
    rintro y (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) hy
    · exact hx.1.1.ne' ((mJ x (hAS hx)).mp hy)
    · exact hx.1.2.ne ((mJ x (hBS hx)).mp hy)
  let q : ℝ × ℝ := (0, (a + b) / 2)
  have hq : q ∈ Ioo (-r) r ×ˢ Ioo a b := by
    dsimp [q]
    constructor <;> constructor <;> linarith
  obtain ⟨K, hK, hconv, hqK, hKsub⟩ :=
    (isOpen_Ioo.prod isOpen_Ioo).bYC hq
  have hKS : K.space ⊆ S := fun x hx ↦
    ⟨⟨(hKsub hx).1.1.le, (hKsub hx).1.2.le⟩,
      (hKsub hx).2.1.le, (hKsub hx).2.2.le⟩
  have hqU : f q ∈ interior (f '' K.space) :=
    (hf.restrict K hK hKS).kkG hconv rfl
      (hinj.mono hKsub) hqK
  have hqP : f q ∈ P.boundary ℝ :=
    (mJ q (hKS (interior_subset hqK))).mpr rfl
  have hcover : interior (f '' K.space) \ P.boundary ℝ ⊆ f '' A ∪ f '' B := by
    rintro y ⟨hy, hyP⟩
    obtain ⟨x, hxK, rfl⟩ := interior_subset hy
    have hx := hKS hxK
    have hx0 : x.1 ≠ 0 := fun heq ↦ hyP ((mJ x hx).mpr heq)
    rcases lt_or_gt_of_ne hx0 with hn | hp
    · exact Or.inr ⟨x, ⟨⟨hx.1.1, hn⟩, hx.2⟩, rfl⟩
    · exact Or.inl ⟨x, ⟨⟨hp, hx.1.2⟩, hx.2⟩, rfl⟩
  have dai := hA.subset_or_subset (P.aP6 hP amM)
    (P.c4H hP amM) P.bjK
    ((subset_union_left.trans hcomp).trans P.cwy.subset)
  have dmO := hB.subset_or_subset (P.aP6 hP amM)
    (P.c4H hP amM) P.bjK
    ((subset_union_right.trans hcomp).trans P.cwy.subset)
  rcases dai with hAi | hAo <;> rcases dmO with hBi | hBo
  · have bH5 : f q ∈ closure P.outside :=
      frontier_subset_closure ((P.iU3 hP amM).symm ▸ hqP)
    obtain ⟨z, hzU, hzO⟩ := mem_closure_iff.mp bH5 _ isOpen_interior hqU
    exact False.elim (Set.disjoint_left.mp P.bjK
      ((hcover ⟨hzU, hzO.1⟩).elim (fun h ↦ hAi h) (fun h ↦ hBi h)) hzO)
  · exact Or.inl ⟨hAi, hBo⟩
  · exact Or.inr ⟨hBi, hAo⟩
  · have bH5 : f q ∈ closure P.inside :=
      frontier_subset_closure ((P.aDc hP amM).symm ▸ hqP)
    obtain ⟨z, hzU, hzI⟩ := mem_closure_iff.mp bH5 _ isOpen_interior hqU
    exact False.elim (Set.disjoint_left.mp P.bjK hzI
      ((hcover ⟨hzU, hzI.1⟩).elim (fun h ↦ hAo h) (fun h ↦ hBo h)))
theorem q6r {n : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (hP : P.vH)
    (amM : Function.Injective P) {r a b : ℝ} (hr : 0 < r) (hab : a < b)
    (phi : Fin 2 → (ℝ × ℝ) → (ℝ × ℝ))
    (hPL : ∀ j, fF (phi j) (Icc (-r) r ×ˢ Icc a b))
    (hinj : InjOn (phi 0) (Ioo (-r) r ×ˢ Ioo a b))
    (mJ : ∀ j x, x ∈ Icc (-r) r ×ˢ Icc a b →
      (phi j x ∈ P.boundary ℝ ↔ x.1 = 0))
    (sign : Fin 2 → Bool)
    (lZ : ∀ (j : Fin 2) u, u ∈ Icc (-r) r →
      phi j (u, a) = phi j.rev ((if sign j.rev then u else -u), b)) :
    sign 0 = sign 1 := by
  let A := phi 0 '' (Ioc 0 r ×ˢ Icc a b)
  let B := phi 0 '' (Ico (-r) 0 ×ˢ Icc a b)
  let Z := phi 1 '' (Ioc 0 r ×ˢ Icc a b)
  have kF : Ioc 0 r ×ˢ Icc a b ⊆ Icc (-r) r ×ˢ Icc a b := by
    intro x hx
    exact ⟨⟨(neg_nonpos.mpr hr.le).trans hx.1.1.le, hx.1.2⟩, hx.2⟩
  have hZ : IsPreconnected Z :=
    (isPreconnected_Ioc.prod isPreconnected_Icc).image (phi 1)
      ((hPL 1).continuousOn.mono kF)
  have abjc : Z ⊆ (P.boundary ℝ)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ h
    exact hx.1.1.ne' ((mJ 1 x (kF hx)).mp h)
  have abjd := hZ.subset_or_subset (P.aP6 hP amM)
    (P.c4H hP amM) P.bjK
    (abjc.trans P.cwy.subset)
  have ao6 := P.qM4 hP amM hr hab (hPL 0) hinj (mJ 0)
  have hno (p q : ℝ × ℝ) (hpA : p ∈ A) (hpZ : p ∈ Z)
      (hqB : q ∈ B) (hqZ : q ∈ Z) : False := by
    rcases ao6 with ⟨hAi, hBo⟩ | ⟨hBi, hAo⟩ <;> rcases abjd with hZi | hZo
    · exact Set.disjoint_left.mp P.bjK (hZi hqZ) (hBo hqB)
    · exact Set.disjoint_left.mp P.bjK (hAi hpA) (hZo hpZ)
    · exact Set.disjoint_left.mp P.bjK (hZi hpZ) (hAo hpA)
    · exact Set.disjoint_left.mp P.bjK (hBi hqB) (hZo hqZ)
  have hrI : r ∈ Icc (-r) r := ⟨by linarith, le_rfl⟩
  have hnrI : -r ∈ Icc (-r) r := ⟨le_rfl, by linarith⟩
  have hAa : phi 0 (r, a) ∈ A := ⟨(r, a), ⟨⟨hr, le_rfl⟩, le_rfl, hab.le⟩, rfl⟩
  have hAb : phi 0 (r, b) ∈ A := ⟨(r, b), ⟨⟨hr, le_rfl⟩, hab.le, le_rfl⟩, rfl⟩
  have hBa : phi 0 (-r, a) ∈ B :=
    ⟨(-r, a), ⟨⟨le_rfl, neg_lt_zero.mpr hr⟩, le_rfl, hab.le⟩, rfl⟩
  have hBb : phi 0 (-r, b) ∈ B :=
    ⟨(-r, b), ⟨⟨le_rfl, neg_lt_zero.mpr hr⟩, hab.le, le_rfl⟩, rfl⟩
  have hZa : phi 1 (r, a) ∈ Z := ⟨(r, a), ⟨⟨hr, le_rfl⟩, le_rfl, hab.le⟩, rfl⟩
  have hZb : phi 1 (r, b) ∈ Z := ⟨(r, b), ⟨⟨hr, le_rfl⟩, hab.le, le_rfl⟩, rfl⟩
  cases h0 : sign 0 <;> cases h1 : sign 1
  · rfl
  · have hc0 : phi 0 (r, a) = phi 1 (r, b) := by
      simpa [Fin.rev, h1] using lZ 0 r hrI
    have hc1 : phi 1 (r, a) = phi 0 (-r, b) := by
      simpa [Fin.rev, h0] using lZ 1 r hrI
    exact (hno _ _ hAa (hc0.symm ▸ hZb) hBb (hc1 ▸ hZa)).elim
  · have hc0 : phi 0 (-r, a) = phi 1 (r, b) := by
      simpa [Fin.rev, h1] using lZ 0 (-r) hnrI
    have hc1 : phi 1 (r, a) = phi 0 (r, b) := by
      simpa [Fin.rev, h0] using lZ 1 r hrI
    exact (hno _ _ hAb (hc1 ▸ hZa) hBa (hc0.symm ▸ hZb)).elim
  · rfl
end Polygon
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
theorem q6s
    {X : Type*} [Qd X] [T2Space X]
    (closing : anl) {a b : ℝ} (hab : a < b)
    (axis : Fin 2 → ℝ → X) (mJ : ∀ j, ContinuousOn (axis j) (Icc a b))
    (C : Set X) (hC : IsPreconnected C)
    (hcover : C = axis 0 '' Icc a b ∪ axis 1 '' Icc a b)
    (abD : ∀ (j k : Fin 2) s, s ∈ Icc a b → ∀ t, t ∈ Icc a b →
      (axis j s = axis k t ↔ (j = k ∧ s = t) ∨
        (s = a ∧ t = b ∧ k = closing.index j) ∨
        (t = a ∧ s = b ∧ j = closing.index k))) :
    closing.swap = true := by
  cases hs : closing.swap with
  | true => rfl
  | false =>
    have hcompact (j : Fin 2) := isCompact_Icc.image_of_continuousOn (mJ j)
    have h0 : axis 0 a ∈ axis 0 '' Icc a b := ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩
    have h1 : axis 1 a ∈ axis 1 '' Icc a b := ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩
    obtain ⟨x, _, ⟨s, hsI, hsx⟩, ⟨t, htI, htx⟩⟩ :=
      isPreconnected_closed_iff.mp hC _ _ (hcompact 0).isClosed (hcompact 1).isClosed
        hcover.subset ⟨axis 0 a, hcover.symm ▸ Or.inl h0, h0⟩
        ⟨axis 1 a, hcover.symm ▸ Or.inr h1, h1⟩
    have h := (abD 0 1 s hsI t htI).mp (hsx.trans htx.symm)
    simp [anl.index, aGw, hs] at h
theorem abjf {n : ℕ}
    (P : Polygon V2 (n + 3)) (hP : P.vH)
    (amM : Function.Injective P) {r a b : ℝ} (hr : 0 < r) (hab : a < b)
    (phi : Fin 2 → P2 → V2)
    (hPL : ∀ j, fF (phi j) (Icc (-r) r ×ˢ Icc a b))
    (hinj : InjOn (phi 0) (Ioo (-r) r ×ˢ Ioo a b))
    (mJ : ∀ j x, x ∈ Icc (-r) r ×ˢ Icc a b →
      (phi j x ∈ P.boundary ℝ ↔ x.1 = 0))
    (sign : Fin 2 → Bool)
    (lZ : ∀ (j : Fin 2) u, u ∈ Icc (-r) r →
      phi j (u, a) = phi j.rev ((if sign j.rev then u else -u), b)) :
    sign 0 = sign 1 := by
  let e := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let Q := P.aUZ e.toLinearEquiv.toAffineEquiv.toAffineMap
  have hQ := P.cLE hP amM
    e.toLinearEquiv.toAffineEquiv.toAffineMap
    e.symm.toLinearEquiv.toAffineEquiv.toAffineMap (fun _ _ ↦ e.symm_apply_apply _)
  apply Q.q6r hQ.2.1 hQ.1 hr hab (fun j ↦ e ∘ phi j)
    (fun j ↦ (hPL j).postcomp e.toContinuousLinearMap.toContinuousAffineMap)
    (fun _ hx _ hy hxy ↦ hinj hx hy (e.injective hxy)) ?_ sign
    (fun j u hu ↦ congrArg e (lZ j u hu))
  intro j x hx
  change e (phi j x) ∈ (P.aUZ _).boundary ℝ ↔ x.1 = 0
  rw [P.bYD]
  exact e.injective.mem_set_image.trans (mJ j x hx)
theorem abjg {n : ℕ}
    (P : Polygon V2 (n + 3)) (hP : P.vH)
    (amM : Function.Injective P) {r a b : ℝ} (hr : 0 < r) (hab : a < b)
    (phi : Fin 2 → P2 → V2)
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
      P.q9q (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
        hP amM hr hab (hPL j) (hinj j) (mJ j) (closing.sign j.rev)
        (by simpa [anl.index, aGw, hs] using
          lZ j r ⟨by linarith, le_rfl⟩)
    refine Or.inl (anl.ext hs ?_)
    funext j
    simpa [anl.refl] using hsign j.rev
  | true =>
    refine Or.inr ⟨rfl, abjf P hP amM hr hab
      phi hPL (hinj 0) mJ closing.sign ?_⟩
    intro j u hu
    simpa [anl.index, aGw, hs] using lZ j u hu
namespace anl
def fwh (a : anl) : anl :=
  ⟨false, ![true, a.sign 0]⟩
theorem abjh (a : anl)
    (hswap : a.swap = true) (hsign : a.sign 0 = a.sign 1) (x : P2) :
    a.linear (a.fwh.linear x) = a.fwh.linear (x.2, x.1) := by
  cases h0 : a.sign 0 <;>
    simp [ddV, fwh, hswap, ← hsign, h0]
noncomputable def gVy (a : anl) : P2 ≃L[ℝ] P2 :=
  cLG.trans a.fwh.linear
theorem abi7 (a : anl)
    (hswap : a.swap = true) (hsign : a.sign 0 = a.sign 1) (x : P2) :
    a.linear (a.gVy x) = a.gVy (x.1, -x.2) := by
  change a.linear (a.fwh.linear (cLG x)) =
    a.fwh.linear (cLG (x.1, -x.2))
  rw [a.abjh hswap hsign]
  congr 1
  ext <;> simp [gVz, sub_eq_add_neg]
theorem abi5 (a : anl) (x : P2) :
    a.gVy x ∈ oN ↔
      x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
  (a.fwh.e2W (cLG x)).symm.trans
    (gQ4 x)
end anl
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
theorem q6q (closing : anl)
    (j : Fin 2) (u a b : ℝ) :
    avw (closing.index j) ((if closing.sign j.rev then u else -u), b) =
      (closing.linear (avw j (u, a)).1, b) := by
  rcases closing with ⟨swap, sign⟩
  cases swap <;> fin_cases j <;> cases h0 : sign 0 <;> cases h1 : sign 1 <;>
    simp [aVY, anl.index, aGw,
      anl.ddV, h0, h1, Fin.rev]
theorem kjI (closing : anl)
    (j k : Fin 2) (u v : ℝ) :
    closing.linear (avw j (u, 0)).1 =
        (avw k (v, 0)).1 ↔
      (k = closing.index j ∧ v = (if closing.sign j.rev then u else -u)) ∨
        (u = 0 ∧ v = 0) := by
  rcases closing with ⟨swap, sign⟩
  cases swap <;> fin_cases j <;> fin_cases k <;>
    cases h0 : sign 0 <;> cases h1 : sign 1 <;>
    simp [aVY, anl.index, aGw,
      anl.ddV, h0, h1, Fin.rev] <;> aesop
theorem kjL
    {X E F : Type*} [Qb F] [Qc ℝ F]
    [FiniteDimensional ℝ F] {S : Set F} (f : F → X) (inverse : E → X) (sigma : P2 × ℝ → E)
    {a b : ℝ} (hab : a < b) (closing : anl)
    (bzc : ∀ x ∈ oN, sigma (x, a) = sigma (closing.linear x, b))
    (phi : Fin 2 → P2 → F)
    (hPL : ∀ j, fF (phi j) (Icc (-1 : ℝ) 1 ×ˢ Icc a b))
    (hD : ∀ j, MapsTo (phi j) (Icc (-1 : ℝ) 1 ×ˢ Icc a b) S)
    (hvalue : ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      f (phi j z) = inverse (sigma (avw j z)))
    (hunique : ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b → z.1 ≠ 0 →
      ∀ w ∈ S, f w = inverse (sigma (avw j z)) → w = phi j z) :
    ∀ j u, u ∈ Icc (-1 : ℝ) 1 →
      phi j (u, a) = phi (closing.index j) ((if closing.sign j.rev then u else -u), b) := by
  intro j
  let negated : ℝ → ℝ := fun u => if closing.sign j.rev then u else -u
  have hneg : Continuous negated := by
    dsimp only [negated]
    split <;> fun_prop
  have bS9 (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) : negated u ∈ Icc (-1 : ℝ) 1 := by
    dsimp only [negated]
    split
    · exact hu
    · constructor <;> linarith [hu.1, hu.2]
  have hleft (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) :
      (u, a) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b := ⟨hu, le_rfl, hab.le⟩
  have hright (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) :
      (negated u, b) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b := ⟨bS9 u hu, hab.le, le_rfl⟩
  apply kjJ (by norm_num : (0 : ℝ) < 1)
    ((hPL j).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hleft)
    ((hPL (closing.index j)).continuousOn.comp (hneg.prodMk continuous_const).continuousOn hright)
  intro u hu hne
  apply (hunique j (u, a) (hleft u hu) hne _ (hD _ (hright u hu)) ?_).symm
  rw [hvalue _ _ (hright u hu)]
  change inverse (sigma (avw (closing.index j)
    ((if closing.sign j.rev then u else -u), b))) = _
  rw [q6q closing j u a b]
  simpa only [aVY] using
    congrArg inverse (bzc _ (aXB j (hleft u hu)).1).symm
theorem mVg
    {E F : Type*} (sigma : P2 × ℝ → E) {a b : ℝ} (hab : a < b)
    (closing : anl)
    (abD : ∀ x y : ↥(oN ×ˢ Icc a b),
      sigma x = sigma y ↔ x = y ∨
        ((x : P2 × ℝ).2 = a ∧ (y : P2 × ℝ).2 = b ∧
          closing.linear (x : P2 × ℝ).1 = (y : P2 × ℝ).1) ∨
        ((y : P2 × ℝ).2 = a ∧ (x : P2 × ℝ).2 = b ∧
          closing.linear (y : P2 × ℝ).1 = (x : P2 × ℝ).1))
    (phi : Fin 2 → P2 → F) (graph : F → E)
    (r7 : ∀ j s, s ∈ Icc a b → graph (phi j (0, s)) = sigma ((0, 0), s))
    (hsep : ∀ j s, s ∈ Icc a b → phi j (0, s) ≠ phi j.rev (0, s))
    (lZ : ∀ j, phi j (0, a) = phi (closing.index j) (0, b)) :
    ∀ j k (s t : Icc a b),
      phi j (0, s) = phi k (0, t) ↔
        (j = k ∧ s = t) ∨
        ((s : ℝ) = a ∧ (t : ℝ) = b ∧ k = closing.index j) ∨
        ((t : ℝ) = a ∧ (s : ℝ) = b ∧ j = closing.index k) := by
  have hindex (j k : Fin 2) (s : ℝ) (hs : s ∈ Icc a b)
      (heq : phi j (0, s) = phi k (0, s)) : j = k := by
    by_contra hne
    have hk : k = j.rev := by fin_cases j <;> fin_cases k <;> simp_all [Fin.rev]
    exact hsep j s hs (hk ▸ heq)
  have hzero : (0, 0) ∈ oN := by
    rw [bQK]
    norm_num
  intro j k s t
  constructor
  · intro heq
    have aar : sigma ((0, 0), (s : ℝ)) = sigma ((0, 0), (t : ℝ)) :=
      (r7 j s s.property).symm.trans ((congrArg graph heq).trans (r7 k t t.property))
    rcases (abD ⟨((0, 0), s), hzero, s.property⟩
      ⟨((0, 0), t), hzero, t.property⟩).mp aar with h | h | h
    · have hst : s = t := Subtype.ext (congrArg
        (fun z : ↥(oN ×ˢ Icc a b) => (z : P2 × ℝ).2) h)
      subst t
      exact Or.inl ⟨hindex j k s s.property heq, rfl⟩
    · change (s : ℝ) = a ∧ (t : ℝ) = b ∧ _ at h
      have heq' : phi (closing.index j) (0, b) = phi k (0, b) := by
        rw [h.1, h.2.1] at heq
        exact (lZ j).symm.trans heq
      exact Or.inr (Or.inl ⟨h.1, h.2.1, (hindex _ _ b ⟨hab.le, le_rfl⟩ heq').symm⟩)
    · change (t : ℝ) = a ∧ (s : ℝ) = b ∧ _ at h
      have heq' : phi (closing.index k) (0, b) = phi j (0, b) := by
        rw [h.1, h.2.1] at heq
        exact (lZ k).symm.trans heq.symm
      exact Or.inr (Or.inr ⟨h.1, h.2.1, (hindex _ _ b ⟨hab.le, le_rfl⟩ heq').symm⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨hs, ht, rfl⟩ | ⟨ht, hs, rfl⟩)
    · rfl
    · rw [hs, ht]
      exact lZ j
    · rw [hs, ht]
      exact (lZ k).symm
theorem kjM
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
      graph (phi j z) = sigma (avw j z)) :
    ∀ j, InjOn (phi j) (Ioo (-1 : ℝ) 1 ×ˢ Ioo a b) := by
  intro j z hz w hw heq
  have hz' : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b :=
    ⟨⟨hz.1.1.le, hz.1.2.le⟩, hz.2.1.le, hz.2.2.le⟩
  have hw' : w ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b :=
    ⟨⟨hw.1.1.le, hw.1.2.le⟩, hw.2.1.le, hw.2.2.le⟩
  have heq' := (r7 j z hz').symm.trans ((congrArg graph heq).trans (r7 j w hw'))
  rcases (abD ⟨_, aXB j hz'⟩
    ⟨_, aXB j hw'⟩).mp heq' with h | h | h
  · have hv := congrArg Subtype.val h
    apply Prod.ext
    · have jU := congrArg (fun q : P2 × ℝ => if j = 0 then q.1.2 else q.1.1) hv
      fin_cases j <;> simpa [aVY] using jU
    · simpa only [aVY] using congrArg Prod.snd hv
  · exact (hz.2.1.ne' (by simpa only [aVY] using h.1)).elim
  · exact (hw.2.1.ne' (by simpa only [aVY] using h.1)).elim
end PoincareMT.aY.dO
end
section
universe u
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem qWL
    {E : Type u} {X ι κ : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qd X] [T2Space X] [Finite κ]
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
    {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4) :
    ∃ γ δ : Type u, Finite γ ∧ Finite δ ∧
      ∃ (C : γ → SimplicialComplex ℝ E) (P : γ → Set X)
        (n : δ → ℕ) (L : ∀ i, Polygon E (n i + 3)) (owner : δ → γ),
        (∀ c, (C c).faces.Finite ∧ IsConnected (C c).space ∧
          (C c).space ⊆ convexHull ℝ (t : Set E) ∧
          P c = g '' (C c).space ∧ e5 e g (C c).space ∧
          IsCompact (P c) ∧ IsConnected (P c)) ∧
        Pairwise (fun c d => Disjoint (P c) (P d)) ∧
        (⋃ c, P c) = (g '' convexHull ℝ (t : Set E)) ∩ (⋃ i, S i) ∧
        (∀ i, Function.Injective (L i) ∧ (L i).vH ∧
          (L i).boundary ℝ ⊆ intrinsicFrontier ℝ (convexHull ℝ (t : Set E))) ∧
        Pairwise (fun i j => Disjoint (g '' (L i).boundary ℝ) (g '' (L j).boundary ℝ)) ∧
        (∀ i c, g '' (L i).boundary ℝ ⊆ P c ↔ owner i = c) ∧
        (∀ c, P c ∩ g '' intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) =
          ⋃ i : {i : δ // owner i = c}, g '' (L i).boundary ℝ) ∧
        ∀ c x, x ∈ P c →
          connectedComponentIn ((g '' convexHull ℝ (t : Set E)) ∩ (⋃ i, S i)) x = P c := by
  classical
  obtain ⟨γ,hγ,C,P,hC,_,aLv,_,a38,d9e,_⟩ :=
    mLX he K hK g hg hgi S sS hS hdis ht
  let : Finite γ := hγ
  obtain ⟨δ,hδ,n,L,hL,_,cpg,b7P⟩ :=
    qWD K hK g hgi Q A hmap hA
      kO arx ht ht4
  let : Finite δ := hδ
  have cW : intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) ⊆
      convexHull ℝ (t : Set E) :=
    intrinsicFrontier_subset (t.finite_toSet.isCompact_convexHull ℝ).isClosed
  have bQU (i : δ) : IsConnected (g '' (L i).boundary ℝ) := by
    obtain ⟨H⟩ := (L i).blL (hL i).2.1 (hL i).1
    have hc : IsConnected ((L i).boundary ℝ) :=
      isConnected_iff_connectedSpace.mpr (H.connectedSpace_iff.mpr inferInstance)
    exact hc.image g (hg.continuousOn.mono
      (((hL i).2.2.trans cW).trans (K.convexHull_subset_space ht)))
  have hsub (i : δ) : g '' (L i).boundary ℝ ⊆ ⋃ c, P c := by
    intro x hx
    have hh := b7P.subset (mem_iUnion.mpr ⟨i,hx⟩)
    exact a38.symm.subset ⟨image_mono cW hh.2,hh.1⟩
  choose owner ayR huniq using fun i =>
    (bQU i).cDW P
      (fun c => (hC c).2.2.2.2.2.1.isClosed) aLv (hsub i)
  have agN (i : δ) (c : γ) : g '' (L i).boundary ℝ ⊆ P c ↔ owner i = c := by
    constructor
    · intro h
      exact (huniq i c h).symm
    · rintro rfl
      exact ayR i
  refine ⟨γ,δ,hγ,hδ,C,P,n,L,owner,hC,aLv,a38,hL,cpg,agN,?_,d9e⟩
  intro c
  apply Subset.antisymm
  · rintro x ⟨hxP,ag8⟩
    have hxS := (a38.subset (mem_iUnion.mpr ⟨c,hxP⟩)).2
    obtain ⟨i,hi⟩ := mem_iUnion.mp (b7P.symm.subset ⟨hxS,ag8⟩)
    have hic : owner i = c := by
      by_contra hn
      exact disjoint_left.mp (aLv hn) (ayR i hi) hxP
    exact mem_iUnion.mpr ⟨⟨i,hic⟩,hi⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact ⟨(agN i c).mpr i.property hi,
      (b7P.subset (mem_iUnion.mpr ⟨i,hi⟩)).2⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem aaS1
    {E X : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qd X]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : E → X)
    (hgi : InjOn g K.space) {T : Set X}
    (alO : ∀ a ∈ K.faces, a.card = 2 →
      (T ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    {n : ℕ} (P : Polygon E (n + 3)) (hPi : Function.Injective P)
    (aFO : P.boundary ℝ ⊆ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)))
    (hPT : g '' P.boundary ℝ ⊆ T) :
    ∃ x ∈ P.boundary ℝ, ∃ s : K.acf 3,
      s.1 ⊆ t ∧ x ∈ intrinsicInterior ℝ (convexHull ℝ (s.1 : Set E)) := by
  classical
  let := K.bwK hK 2
  have hPK : P.boundary ℝ ⊆ K.space := aFO.trans
    ((intrinsicFrontier_subset (t.finite_toSet.isCompact_convexHull ℝ).isClosed).trans
      (K.convexHull_subset_space ht))
  have hne : P 0 ≠ P (finRotate (n + 3) 0) := by
    apply hPi.ne
    intro h
    have hh := congrArg Fin.val h
    simp [finRotate_apply] at hh
  have aaS5 : (P.boundary ℝ).Infinite := by
    have w8 := (Set.Icc_infinite (show (0 : ℝ) < 1 by norm_num)).image
      (AffineMap.lineMap_injective ℝ hne).injOn
    apply w8.mono
    rintro z ⟨u,hu,huz⟩
    exact mem_iUnion.mpr ⟨0,u,hu,huz⟩
  have hbad : (T ∩ ⋃ a : K.acf 2, g '' convexHull ℝ (a.1 : Set E)).Finite := by
    rw [inter_iUnion]
    exact Set.finite_iUnion fun a => alO a.1 a.2.1 a.2.2
  obtain ⟨y,⟨x,hx,rfl⟩,csQ⟩ :=
    (aaS5.image (hgi.mono hPK)).exists_notMem_finite hbad
  have biI (a : K.acf 2) : x ∉ convexHull ℝ (a.1 : Set E) := by
    intro h
    exact csQ ⟨hPT ⟨x,hx,rfl⟩,mem_iUnion.mpr ⟨a,x,h,rfl⟩⟩
  obtain ⟨v,hv,hxv⟩ := ((K.indep ht).bYE
    (K.nonempty_of_mem_faces ht) x).mp (aFO hx)
  have hc : (t.erase v).card = 3 := by rw [Finset.card_erase_of_mem hv,ht4]
  have hs := K.down_closed ht (Finset.erase_subset v t)
    (Finset.card_pos.mp (show 0 < (t.erase v).card by omega))
  refine ⟨x,hx,⟨t.erase v,hs,hc⟩,Finset.erase_subset v t,?_⟩
  rw [←intrinsicClosure_sdiff_intrinsicFrontier]
  refine ⟨subset_intrinsicClosure hxv,?_⟩
  intro hxf
  obtain ⟨w,hw,hxw⟩ := ((K.indep hs).bYE
    (K.nonempty_of_mem_faces hs) x).mp hxf
  have dgL : ((t.erase v).erase w).card = 2 := by rw [Finset.card_erase_of_mem hw,hc]
  have cEo := K.down_closed hs (Finset.erase_subset w (t.erase v))
    (Finset.card_pos.mp (show 0 < ((t.erase v).erase w).card by omega))
  exact biI ⟨(t.erase v).erase w,cEo,dgL⟩ hxw
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry AbstractSimplicialComplex wZ
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY
open Classical in
theorem ab7U
    {E β : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Fintype β] [Nonempty β]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hconn : IsConnected K.space)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (L : β → SimplicialComplex ℝ E) (hLK : ∀ i, L i ≤ K)
    (hdis : Pairwise (fun i j => Disjoint (L i).space (L j).space))
    (gamma : ∀ i, sphere (0 : Fin 2 → ℝ) 1 ≃ₜ (L i).space)
    (kN : ∀ i, (gamma i).f8)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
        if ∃ i, s ∈ (L i).faces then 1 else 2)
    (number : E → ℕ) (aBt : InjOn number K.vertices)
    (sign : Finset E → ZMod 2)
    (hcancel : ∀ t ∈ K.faces, t.card = 3 → ∀ u ∈ K.faces, u.card = 3 → t ≠ u →
      ∀ s : Finset E, s.card = 2 → s ⊆ t → s ⊆ u →
        (sign t + aqM number t s) +
          (sign u + aqM number u s) = 1)
    (x : K.space) [IsCyclic (Qe K.space x)]
    [Nontrivial (Qe K.space x)] : Nat.card β = 2 := by
  have hle := ab7K K hK hpure hconn abz
    L hLK hdis gamma kN k9 x
  have hpos := Nat.card_pos (α := β)
  suffices hne : Nat.card β ≠ 1 by omega
  intro hone
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.mp
    (show Fintype.card β = 1 by simpa only [Nat.card_eq_fintype_card] using hone)
  have fq (s : Finset E) (hs : s ∈ K.faces) (hsc : s.card = 2) :
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
        if s ∈ (L i).faces then 1 else 2 := by
    have he : (∃ j, s ∈ (L j).faces) ↔ s ∈ (L i).faces := by
      constructor
      · rintro ⟨j, hj⟩
        simpa only [hi j] using hj
      · exact fun h => ⟨i, h⟩
    simpa only [he] using k9 s hs hsc
  obtain ⟨_, C, _, hC, aYC, H, _, _⟩ :=
    ab7B K (L i) hK hpure
      abz hconn (hLK i) (gamma i) (kN i) fq number aBt sign hcancel x
  let : ContractibleSpace C := hC.contractibleSpace (aYC.mono interior_subset)
  let : ContractibleSpace K.space := H.contractibleSpace
  obtain ⟨a, b, hab⟩ := exists_pair_ne (Qe K.space x)
  exact hab (Subsingleton.elim a b)
open Classical in
theorem ab7Q
    {E β : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Fintype β] [Nonempty β]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hconn : IsConnected K.space)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (L : β → SimplicialComplex ℝ E) (hLK : ∀ i, L i ≤ K)
    (hdis : Pairwise (fun i j => Disjoint (L i).space (L j).space))
    (gamma : ∀ i, sphere (0 : Fin 2 → ℝ) 1 ≃ₜ (L i).space)
    (kN : ∀ i, (gamma i).f8)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
        if ∃ i, s ∈ (L i).faces then 1 else 2)
    (number : E → ℕ) (aBt : InjOn number K.vertices)
    (sign : Finset E → ZMod 2)
    (hcancel : ∀ t ∈ K.faces, t.card = 3 → ∀ u ∈ K.faces, u.card = 3 → t ≠ u →
      ∀ s : Finset E, s.card = 2 → s ⊆ t → s ⊆ u →
        (sign t + aqM number t s) +
          (sign u + aqM number u s) = 1)
    (x : K.space) [IsCyclic (Qe K.space x)]
    [Nontrivial (Qe K.space x)] :
    ∃ order : Bool ≃ β, ∃ A : m9 8 1 ≃ₜ K.space, A.f8 ∧
      (∀ p : m9 8 1, depth 8 (p : ℝ × ℝ) = -1 ↔
        (A p : E) ∈ (L (order false)).space) ∧
      (∀ p : m9 8 1, depth 8 (p : ℝ × ℝ) = 1 ↔
        (A p : E) ∈ (L (order true)).space) := by
  have hcount := ab7U
    K hK hpure hconn abz L hLK hdis gamma kN k9
    number aBt sign hcancel x
  let order : Bool ≃ β := Fintype.equivOfCardEq (by
    simpa only [Fintype.card_bool, Nat.card_eq_fintype_card] using hcount.symm)
  refine ⟨order, ?_⟩
  apply ab7L K hK hpure abz hconn
    (L ∘ order) (fun b => hLK (order b)) (fun b => gamma (order b))
    (fun b => kN (order b))
    (hdis (fun h => Bool.false_ne_true (order.injective h))) ?_ x
  intro s hs hsc
  have he : (∃ b : Bool, s ∈ (L (order b)).faces) ↔ ∃ i, s ∈ (L i).faces := by
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨order b, hb⟩
    · rintro ⟨i, hi⟩
      exact ⟨order.symm i, by simpa using hi⟩
  simpa only [Function.comp_apply, he] using k9 s hs hsc
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace Polygon
theorem mLr
    {E : Type*} [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (P : Polygon E (n + 3)) (hP : P.vH)
    (hi : Function.Injective P) :
    ∃ gamma : sphere (0 : Fin 2 → ℝ) 1 ≃ₜ P.boundary ℝ, gamma.f8 := by
  have hball : c8 (ℝ × ℝ)
      (closedBall (0 : Fin 2 → ℝ) 1) (sphere (0 : Fin 2 → ℝ) 1) :=
    (arl (ι := Fin 2)).blH
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  obtain ⟨m, Q, hQi, hQ, hQs⟩ := hball.bIv
  obtain ⟨A, hA, _⟩ := P.gVK hP hi
    (dh6 0) (gdE 0)
  obtain ⟨B, hB, _⟩ := Q.gVK hQ hQi
    (dh6 0) (gdE 0)
  exact ⟨(Homeomorph.setCongr hQs.symm).trans (B.trans A.symm),
    (hB.setCongr hQs rfl).trans hA.symm⟩
end Polygon
namespace Geometry.SimplicialComplex
theorem rru
    {E : Type*} [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (h : asa K.space) :
    ∃ (m : ℕ) (J : Fin m → SimplicialComplex ℝ E)
      (gamma : ∀ i, sphere (0 : Fin 2 → ℝ) 1 ≃ₜ (J i).space),
      (∀ i, J i ≤ K ∧ (J i).faces.Finite ∧ (gamma i).f8) ∧
      Pairwise (fun i j => Disjoint (J i).space (J j).space) ∧
      (⋃ i, (J i).space) = K.space ∧
      ∀ t, t ∈ K.faces ↔ ∃ i, t ∈ (J i).faces := by
  classical
  obtain ⟨m, n, P, hP, hcover, hdis⟩ := h
  have hclosed (i : Fin m) : IsClosed ((P i).boundary ℝ) :=
    (P i).bJ6.isClosed
  obtain ⟨J, hJK, hJs, q7⟩ :=
    PoincareMT.aY.dO.Annuli.kfH K hK
      (fun i => (P i).boundary ℝ) hclosed hdis hcover.symm
  have hex (i : Fin m) : ∃ gamma : sphere (0 : Fin 2 → ℝ) 1 ≃ₜ (J i).space,
      gamma.f8 := by
    obtain ⟨gamma, hg⟩ := (P i).mLr (hP i).2 (hP i).1
    exact ⟨gamma.trans (Homeomorph.setCongr (hJs i).symm), hg.setCongr rfl (hJs i).symm⟩
  choose gamma hg using hex
  refine ⟨m, J, gamma, fun i => ⟨hJK i, hK.subset (hJK i), hg i⟩, ?_, ?_, q7⟩
  · intro i j hij
    simpa only [hJs] using hdis hij
  · simpa only [hJs] using hcover.symm
end Geometry.SimplicialComplex
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
open scoped Topology
namespace PoincareMT.aY
theorem naG
    {X : Type*} [Qd X] {T F G S : Set X}
    [LocallyConnectedSpace T] (hF : IsClosed F) (hG : IsClosed G)
    (hT : T = F ∪ G) (hS : S ⊆ F)
    (xO : ∀ x ∈ S, connectedComponentIn F x = S)
    (hdis : Disjoint S G) :
    ∀ x ∈ S, connectedComponentIn T x = S := by
  intro x hx
  have hFT : F ⊆ T := hT.symm ▸ subset_union_left
  have hST : S ⊆ T := hS.trans hFT
  have hSc : IsClosed S := by
    rw [← xO x hx, connectedComponentIn_eq_image (hS hx)]
    exact hF.isClosedMap_subtype_val _ isClosed_connectedComponent
  let V : Set T := (Subtype.val : T → X) ⁻¹' Gᶜ
  have hV : IsOpen V := hG.isOpen_compl.preimage continuous_subtype_val
  have hSo : IsOpen ((Subtype.val : T → X) ⁻¹' S) := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hyV : y ∈ V := fun hyG => disjoint_left.mp hdis hy hyG
    have hCC : connectedComponentIn V y ⊆ (Subtype.val : T → X) ⁻¹' S := by
      have hi : IsPreconnected
          ((Subtype.val : T → X) '' connectedComponentIn V y) :=
        isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn
      have hsub := hi.subset_connectedComponentIn
        (mem_image_of_mem Subtype.val (mem_connectedComponentIn hyV)) (by
          rintro z ⟨w, hw, rfl⟩
          have hwG : (w : X) ∉ G := connectedComponentIn_subset V y hw
          exact (hT.subset w.property).resolve_right hwG)
      rw [xO y hy] at hsub
      exact fun z hz => hsub (mem_image_of_mem _ hz)
    exact Filter.mem_of_superset
      ((hV.connectedComponentIn).mem_nhds (mem_connectedComponentIn hyV)) hCC
  have hclopen : IsClopen ((Subtype.val : T → X) ⁻¹' S) :=
    ⟨hSc.preimage continuous_subtype_val, hSo⟩
  apply Subset.antisymm
  · rw [connectedComponentIn_eq_image (hST hx)]
    rintro y ⟨z, hz, rfl⟩
    exact hclopen.connectedComponent_subset hx hz
  · rw [← xO x hx]
    exact connectedComponentIn_mono x hFT
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "Q0" => afz.trans ahg
theorem ab8i
    {ι : Type*} (e : ι → Qa X0 V3)
    {N R F U S : Set X0} (he : j3 e N) (hN : IsCompact N)
    (hF : IsClosed F) (hU : IsClosed U)
    (cW : frontier N = (N ∩ frontier R) ∪ (F ∪ U))
    (hFU : Disjoint F U) (hSne : S.Nonempty) (hS : S ⊆ F)
    (xO : ∀ x ∈ S, connectedComponentIn F x = S)
    (lW : Disjoint S (frontier R))
    (bFz : ∀ x : F, IsCyclic (Qe F x)) :
    Nonempty (oG e S) := by
  classical
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  have hSF : S ⊆ frontier N := fun x hx => cW.symm.subset (Or.inr (Or.inl (hS hx)))
  have bg0 : N.Nonempty := by
    obtain ⟨x, hx⟩ := hSne
    exact ⟨x, he.closed.frontier_subset (hSF hx)⟩
  obtain ⟨s, f, K, A, aHC, g, HB, _, _, _, _, hA, _⟩ :=
    he.eiY hN bg0
  let : LocallyPathConnectedSpace A.space := A.locallyPathConnectedSpace_of_finite hA
  let : LocallyPathConnectedSpace (frontier N) := HB.isQuotientMap.locallyPathConnectedSpace
  let G := (N ∩ frontier R) ∪ U
  have hG : IsClosed G := (he.closed.inter isClosed_frontier).union hU
  have hsplit : frontier N = F ∪ G := by
    rw [cW]
    ext x
    simp only [G, mem_union]
    tauto
  have hdis : Disjoint S G := by
    apply disjoint_left.mpr
    intro x hx hxG
    rcases hxG with ajL | hxU
    · exact disjoint_left.mp lW hx ajL.2
    · exact disjoint_left.mp hFU (hS hx) hxU
  have oL := naG hF hG hsplit hS xO hdis
  apply ab8j e he hN hSne hSF oL
  intro x
  let : IsCyclic (Qe F (ContinuousMap.inclusion hS x)) := bFz _
  exact isCyclic_of_injective (FundamentalGroup.map (ContinuousMap.inclusion hS) x)
    (FundamentalGroup.e4S hS xO x)
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
theorem ab8h
    {ι : Type*} (e : ι → Qa X0 V3) (phi : C(H0, H0))
    {R S : Set X0} (hR : IsCompact R) {a b : ℝ} {theta theta' : C0}
    (he : j3 e (R ∩ wM phi ⁻¹'
      AddCircle.nV p a b))
    (cW : frontier (R ∩ wM phi ⁻¹'
      AddCircle.nV p a b) =
      ((R ∩ wM phi ⁻¹' AddCircle.nV p a b) ∩
        frontier R) ∪
      ((R ∩ wM phi ⁻¹' {theta}) ∪
        (R ∩ wM phi ⁻¹' {theta'})))
    (hne : theta ≠ theta') (hSne : S.Nonempty)
    (hS : S ⊆ R ∩ wM phi ⁻¹' {theta})
    (xO : ∀ x ∈ S,
      connectedComponentIn (R ∩ wM phi ⁻¹' {theta}) x = S)
    (lW : Disjoint S (frontier R))
    (bFz : ∀ x : ↥(R ∩ wM phi ⁻¹' {theta}),
      IsCyclic (Qe ↥(R ∩ wM phi ⁻¹' {theta}) x)) :
    Nonempty (oG e S) := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let : Fact (0 < p) := ⟨by norm_num⟩
  have hN := hR.inter_right ((AddCircle.br5 p a b).isClosed.preimage
    (wM phi).continuous)
  have hclosed (t : C0) : IsClosed (R ∩ wM phi ⁻¹' {t}) :=
    hR.isClosed.inter (isClosed_singleton.preimage (wM phi).continuous)
  apply ab8i e he hN
    (hclosed theta) (hclosed theta') cW _ hSne hS xO lW bFz
  exact disjoint_left.mpr (fun x hx hy => hne (hx.2.symm.trans hy.2))
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
theorem abZw
    {E : Type*} [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (phi : C(H, H)) (theta : C) (F : (ContinuousMap.id H).HomotopyRel phi B)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (G : ↥(v7 phi theta ∩ frontier R) ≃ₜ K.space) :
    ∃ J : Bool → SimplicialComplex ℝ E,
      (∀ side, J side ≤ K) ∧
      Pairwise (fun a b => Disjoint (J a).space (J b).space) ∧
      (⋃ side, (J side).space) = K.space ∧
      (∀ s, s ∈ K.faces ↔ ∃ side, s ∈ (J side).faces) ∧
      ∃ gamma : ∀ side, C ≃ₜ (J side).space,
        ∀ side c, (gamma side c : E) =
          (G ((eEl phi theta F (aQb side)
            (beK side) c).val) : E) := by
  classical
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp (K.adC hK)
  let S : Bool → Set E := fun side => Subtype.val ''
    (G.symm ⁻¹' cp4 phi theta F (aQb side))
  have hSc (side : Bool) : IsClosed (S side) :=
    (((rnN phi theta F (aQb side)).isClosed.preimage
      G.symm.continuous).isCompact.image continuous_subtype_val).isClosed
  have hdis : Pairwise (fun a b => Disjoint (S a) (S b)) := by
    intro a b hab
    apply disjoint_left.mpr
    rintro x ⟨y, hy, rfl⟩ ⟨z, hz, heq⟩
    have hzy : z = y := Subtype.ext heq
    subst z
    exact disjoint_left.mp (abZx phi theta F hab) hy hz
  have hcover : (⋃ side, S side) = K.space := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨side, y, _, rfl⟩ := mem_iUnion.mp hx
      exact y.property
    · intro x hx
      have hz : G.symm ⟨x, hx⟩ ∈
          ⋃ side, cp4 phi theta F (aQb side) := by
        rw [rpw]
        trivial
      obtain ⟨side, kH⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨side, ⟨⟨x, hx⟩, kH, rfl⟩⟩
  obtain ⟨J, hJK, hJS, q7⟩ :=
    dO.Annuli.kfH K hK S hSc hdis hcover
  have hg (side : Bool) : ∃ gamma : C ≃ₜ (J side).space,
      ∀ c, (gamma c : E) =
        (G ((eEl phi theta F (aQb side)
          (beK side) c).val) : E) := by
    let A := eEl phi theta F (aQb side)
      (beK side)
    let f : C → (J side).space := fun c => ⟨G (A c).val, by
      rw [hJS side]
      exact ⟨G (A c).val, by simpa only [mem_preimage, Homeomorph.symm_apply_apply]
        using (A c).property, rfl⟩⟩
    have hc : Continuous f := by fun_prop
    have hi : Function.Injective f := by
      intro c d h
      apply A.injective
      apply Subtype.ext
      apply G.injective
      exact Subtype.ext (congrArg (fun z : (J side).space => (z : E)) h)
    have hs : Function.Surjective f := by
      intro x
      obtain ⟨y, hy, hyx⟩ := (hJS side).subset x.property
      obtain ⟨c, hc⟩ := A.surjective ⟨G.symm y, hy⟩
      refine ⟨c, Subtype.ext ?_⟩
      change (G (A c).val : E) = x.val
      rw [hc]
      simpa only [Homeomorph.apply_symm_apply] using hyx
    exact ⟨hc.isClosedEmbedding hi |>.isEmbedding.toHomeomorphOfSurjective hs, fun _ => rfl⟩
  choose gamma kN using hg
  refine ⟨J, hJK, ?_, ?_, q7, gamma, kN⟩
  · intro a b hab
    simpa only [hJS] using hdis hab
  · simpa only [hJS] using hcover
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
local notation "A" => (ℝ × ℝ)
variable {U M ι : Type*} [Qb U] [Qc ℝ U]
  [Qd M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K₀ A₀ : SimplicialComplex ℝ A} {j : A → t.Carrier} {R wS : Set M}
  {D : aLz step K₀ A₀ j R wS}
  {a b : wZ.m9 8 1} {W : Set s.Carrier} {ε : ℝ}
theorem bbC.iTZ
    (N : bbC step D.endpoint R wS a b W ε)
    (aq5 : D.K.space = wZ.m9 8 1)
    (bgg : A₀.space = Set.ofPred (fun z : A => wZ.depth 8 z = -1 ∨
      wZ.depth 8 z = 1))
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
  classical
  obtain ⟨B, K, _hB, _hK, _hKB, hBs, _hKs, a0F, mD⟩ :=
    D.acx9 aq5 bgg N hW
  obtain ⟨Small, biS, aFL, hinner, _hSmallW, hfix, _hout, hcenter⟩ :=
    N.acx6
  let p := step.projection ∘ step.inclusion
  let d := N.ambient 1 ∘ D.endpoint
  have dhk : Small ∪ N.ambient 1 '' Small ⊆ p ⁻¹' W :=
    hinner.trans ((image_mono interior_subset).trans
      (khh N.window N.chart N.aTZ
        (fun _ hz ↦ (N.bc4 hz).2) (fun _ hz ↦ (N.bc4 hz).1)))
  have f8q : d '' wZ.m9 8 1 ∩ N.window.left.source =
      D.endpoint '' wZ.m9 8 1 ∩ N.window.left.source := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, hyx⟩, hx⟩
      have he : N.ambient 1 (D.endpoint y) = x := hyx
      have hold : D.endpoint y = x :=
        (N.ambient 1).injective (he.trans (N.dhn 1 hx).symm)
      exact ⟨⟨y, hy, hold⟩, hx⟩
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      exact ⟨⟨y, hy, N.dhn 1 hx⟩, hx⟩
  have hHK : N.arP.n9 (N.motion.map 1) :=
    fun face hf ↦ N.bQ6 face (N.bQ7 hf)
  let B' := hHK.afc (N.motion.map 1).injective.injOn
  have eAZ : B'.space = B.space := by
    rw [hHK.akX, N.bKl, hBs, N.e2Z 1]
  refine ⟨Small, biS, aFL, dhk, hcenter, ?_, ?_⟩
  · simpa only [aq5] using hfix
  intro x y hxy hpair dFw
  have hne : d x ≠ d y := fun h ↦
    hxy ((D.states D.length).embedding.injective ((N.ambient 1).injective h))
  obtain ⟨v, hv, hvp⟩ := dFw
  obtain ⟨z, hzJ, hzs⟩ := hinner hv
  have b7T := N.aTZ (interior_subset hzJ)
  have iT1 : N.chart.symm z ∈ N.window.right.target :=
    N.window.bG6.symm.subset ((N.bc4 (N.chart.map_target b7T)).2)
  have hpoint : p (d x) = N.chart.symm z := by
    change p v = p (d x) at hvp
    rw [← hvp, ← hzs]
    change p (N.window.right.symm (N.chart.symm z)) = N.chart.symm z
    exact (congrFun N.window.arF _).symm.trans (N.window.right.right_inv iT1)
  have hxQ : p (d x) ∈ N.chart.source := hpoint.symm ▸ N.chart.map_target b7T
  obtain ⟨fuK, eSO⟩ := iQP N.window
    (mem_image_of_mem d (aq5.subset x.property)) (mem_image_of_mem d (aq5.subset y.property))
    hne hpair ((N.bc4 hxQ).2)
  have cly : N.chart (p (d x)) = z := by rw [hpoint, N.chart.right_inv b7T]
  have c15 : 0 ≤ (N.coordinates z).1.1 ∧ (N.coordinates z).2 = 0 := by
    rw [f8q] at fuK
    have h := (N.ges _ hxQ).mp fuK
    rwa [cly] at h
  have hzB : z ∈ B.space := by
    rw [hBs]
    obtain ⟨v, ⟨hvD, hvR⟩, hvp⟩ := eSO
    refine ⟨⟨v, ⟨hvD, hvR, ?_⟩, ?_⟩, interior_subset hzJ⟩
    · change N.window.right v ∈ N.chart.source
      rw [congrFun N.window.arF v, hvp]
      exact hxQ
    · change N.chart (N.window.right v) = z
      rw [congrFun N.window.arF v, hvp]
      exact cly
  have hzW : N.chart.symm z ∈ W := (N.bc4 (N.chart.map_target b7T)).1
  by_cases hz0 : (N.coordinates z).1.1 = 0
  · have hzK : z ∈ K.space := a0F.symm ▸ ⟨hzB, hz0⟩
    obtain ⟨T, hzT, _hT0, hTW, aw1, _hpre, hreg, cW, hleft, hright⟩ :=
      mD z hzK hzJ c15.2 W amu hzW
    obtain ⟨Cross, hCs⟩ := b3w.kka
      s.charts p d D.K.space (s.projection ⁻¹' R) x y N.window T
      (N.coordinates.trans q0F) hne hpair (hpoint.symm ▸ hzT)
      (fun _ hz ↦ (N.bc4 (hTW hz).2).2) aw1
      (fun v hv ↦ (by
        rw [aq5]
        exact (hleft v hv).trans (by
          change (0 ≤ (N.coordinates (T v)).2 ∧ (N.coordinates (T v)).1.1 = 0) ↔
            (N.coordinates (T v)).1.1 = 0 ∧ v ∈ s.projection ⁻¹' R
          rw [hreg v hv]
          exact and_comm)))
      (fun v hv ↦ (by
        rw [aq5]
        exact (hright v hv).trans (by
          change (0 ≤ (N.coordinates (T v)).2 ∧ (N.coordinates (T v)).1.2 = 0) ↔
            (N.coordinates (T v)).1.2 = 0 ∧ v ∈ s.projection ⁻¹' R
          rw [hreg v hv]
          exact and_comm))) (Or.inr ⟨hreg, cW⟩)
    exact ⟨Cross, fun v hv ↦ (hTW (hCs ▸ hv)).1⟩
  · have hzpos : 0 < (N.coordinates z).1.1 := lt_of_le_of_ne c15.1 (Ne.symm hz0)
    obtain ⟨T, hzT, _hT0, hTW, aw1, _hpre, hleft, hright⟩ :=
      N.acyj aq5 hW B' (hHK.aq0 _)
        (eAZ.symm.subset hzB) hzJ hzpos c15.2 W amu hzW
    have bt2 : T.source ⊆ interior (s.projection ⁻¹' R) := fun _ hv ↦ (hTW hv).2.2
    obtain ⟨Cross, hCs⟩ := b3w.kka
      s.charts p d D.K.space (s.projection ⁻¹' R) x y N.window T
      (N.coordinates.trans khi) hne hpair (hpoint.symm ▸ hzT)
      (fun _ hz ↦ (N.bc4 (hTW hz).2.1).2) aw1
      (fun v hv ↦ (by
        rw [aq5]
        exact (hleft v hv).trans
          ⟨fun h ↦ ⟨h, interior_subset (bt2 hv)⟩, And.left⟩))
      (fun v hv ↦ (by
        rw [aq5]
        exact (hright v hv).trans
          ⟨fun h ↦ ⟨h, interior_subset (bt2 hv)⟩, And.left⟩))
      (Or.inl bt2)
    exact ⟨Cross, fun v hv ↦ (hTW (hCs ▸ hv)).1⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU.cjy
local notation "V3" => (Fin 3 → ℝ)
local notation "A" => (ℝ × ℝ)
variable {U M ι : Type*} [Qb U] [Qc ℝ U]
  [Qd M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K₀ A₀ : SimplicialComplex ℝ A} {j : A → t.Carrier} {R wS : Set M}
  {D : aLz step K₀ A₀ j R wS}
  {a b : D.K.space} {W : Set s.Carrier} {ε : ℝ}
  (N : cjy step D.K D.endpoint R a b W ε)
theorem mWi
    (hW : W ∩ ((fun z : A × A => D.projected z.1) '' D.bnM) ⊆ {D.projected a})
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
        ((N.ambient 1 ∘ D.endpoint) '' D.K.space ∩ N.window.left.source) ↔
          (N.coordinates (T y)).1.1 = 0) ∧
      ∀ y ∈ T.source, y ∈ (step.projection ∘ step.inclusion) ''
        ((N.ambient 1 ∘ D.endpoint) '' D.K.space ∩ N.window.right.source) ↔
          (N.coordinates (T y)).2 = 0 := by
  let O := interior N.support.space ∩ (N.chart.target ∩ N.chart.symm ⁻¹' V)
  have hO : IsOpen O := isOpen_interior.inter
    (N.chart.symm.isOpen_inter_preimage hV)
  have hzO : z ∈ O := ⟨hzJ, N.aTZ (interior_subset hzJ), hzV⟩
  obtain ⟨H, hzH, hHO, hH0, apQ, hflat, ajQ⟩ :=
    N.mWk hW hz hzJ hz0 O hO hzO
  apply khl s.charts
    (step.projection ∘ step.inclusion) N.window
    ((N.ambient 1 ∘ D.endpoint) '' D.K.space) N.chart N.coordinates
    N.support.space N.bnE.space (interior (s.projection ⁻¹' R)) V
    (fun y hy ↦ (N.bc4 hy).2.2) N.dZf N.aTZ
    N.iT3 hzJ H hzH hH0 hHO apQ
    (fun y hy _ ↦ (N.bc4 hy).2.1) ?_ ajQ
  intro y hy hyH
  rw [N.iT2]
  exact (N.eih y hy).trans (hflat (N.chart y) hyH)
end Geometry.aaU.cjy
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
theorem acpP
    {X ι E : Type*} [Qd X] [T2Space X]
    [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (J : SimplicialComplex ℝ P2) (hJ : J.faces.Finite)
    {n : ℕ} (P : Polygon P2 (n + 3))
    (hP : P.vH) (hPi : Function.Injective P)
    (hsub : closure P.inside ⊆ interior J.space)
    {f : P2 → X} (hf : e5 e f J.space) (hfi : InjOn f J.space)
    {c q : Set E} {g : E → X}
    (hc : c8 P2 c q)
    (hg : e5 e g c) (hgi : InjOn g c)
    (lW : f '' P.boundary ℝ = g '' q)
    (kS : (g '' c) ∩ (f '' (J.space \ P.inside)) = f '' P.boundary ℝ) :
    ∃ k : P2 → X, e5 e k J.space ∧ InjOn k J.space ∧
      EqOn k f (J.space \ P.inside) ∧ EqOn k f (frontier J.space) ∧
      k '' closure P.inside = g '' c ∧
      k '' J.space = (f '' (J.space \ P.inside)) ∪ (g '' c) := by
  classical
  have hd := P.aK1 hP hPi
  have hdJ : closure P.inside ⊆ J.space := hsub.trans interior_subset
  have cDY := hd
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨D, hD, hDs, _⟩, _⟩, _⟩ := cDY
  obtain ⟨O, hO, hOs, _, _⟩ := _root_.dO.iSS
    J D hJ hD (hDs.subset.trans hsub)
  rw [hDs, P.bF3 hP hPi] at hOs
  have hfD : e5 e f (closure P.inside) :=
    hDs ▸ hf.restrict_finite D hD (hDs.subset.trans hdJ)
  obtain ⟨er, her, f6u⟩ := rzE he hd hc
    hfD hg (hfi.mono hdJ) hgi lW
  obtain ⟨H, hH, aRy, _⟩ := hd.exists_extension hc er her
  obtain ⟨v, hv, atL⟩ := hH
  have aBr : MapsTo v (closure P.inside) c := by
    intro x hx
    rw [← atL ⟨x, hx⟩]
    exact (H ⟨x, hx⟩).property
  have hvi : InjOn v (closure P.inside) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((atL ⟨x, hx⟩).trans (hxy.trans (atL ⟨y, hy⟩).symm))))
  have bJC : v '' closure P.inside = c := by
    apply Subset.antisymm (image_subset_iff.mpr aBr)
    intro y hy
    obtain ⟨x, hx⟩ := H.surjective ⟨y, hy⟩
    exact ⟨x, x.property, (atL x).symm.trans (congrArg Subtype.val hx)⟩
  have fq : EqOn (g ∘ v) f (P.boundary ℝ) := by
    intro x hx
    have hvx : v x = (er ⟨x, hx⟩ : E) :=
      (atL ⟨x, hd.1 hx⟩).symm.trans (congrArg Subtype.val (aRy ⟨x, hx⟩))
    exact (congrArg g hvx).trans (f6u ⟨x, hx⟩).symm
  have hgv : e5 e (g ∘ v) D.space :=
    hg.afH D hD (hDs.symm ▸ hv)
      (fun _ hx => aBr (hDs.subset hx))
  have ajN : closure P.inside ∩ (J.space \ P.inside) = P.boundary ℝ := by
    rw [← P.aDc hP hPi, frontier, (P.aP6 hP hPi).interior_eq]
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hdJ hx.1, hx.2⟩⟩
  obtain ⟨k, hk, hkd, hko⟩ := _root_.dO.bJ8 he D O hD hO
    hgv (hf.restrict_finite O hO (hOs.subset.trans sdiff_subset))
    (fun _ hx hy => fq (ajN.subset ⟨hDs.subset hx, hOs.subset hy⟩))
  have by6 : EqOn k (g ∘ v) (closure P.inside) := hDs ▸ hkd
  have e1p : EqOn k f (J.space \ P.inside) := hOs ▸ hko
  have oL : closure P.inside ∪ (J.space \ P.inside) = J.space := by
    apply Subset.antisymm (union_subset hdJ sdiff_subset)
    intro x hx
    by_cases hi : x ∈ P.inside
    · exact Or.inl (subset_closure hi)
    · exact Or.inr ⟨hx, hi⟩
  have aPp (x y : P2) (hx : x ∈ closure P.inside) (hy : y ∈ J.space \ P.inside)
      (hxy : g (v x) = f y) : x = y := by
    obtain ⟨z, hz, hzy⟩ := kS.subset
      ⟨⟨v x, aBr hx, hxy⟩, ⟨y, hy, rfl⟩⟩
    have eaB : z = y := hfi (hdJ (hd.1 hz)) hy.1 hzy
    have eiv : y ∈ P.boundary ℝ := eaB ▸ hz
    exact hvi hx (hd.1 eiv) (hgi (aBr hx) (aBr (hd.1 eiv))
      (hxy.trans (fq eiv).symm))
  have hki : InjOn k J.space := by
    intro x hx y hy hxy
    rcases oL.symm.subset hx with hx | hx <;>
      rcases oL.symm.subset hy with hy | hy
    · exact hvi hx hy (hgi (aBr hx) (aBr hy)
        ((by6 hx).symm.trans (hxy.trans (by6 hy))))
    · exact aPp x y hx hy ((by6 hx).symm.trans (hxy.trans (e1p hy)))
    · exact (aPp y x hy hx ((by6 hy).symm.trans (hxy.symm.trans (e1p hx)))).symm
    · exact hfi hx.1 hy.1 ((e1p hx).symm.trans (hxy.trans (e1p hy)))
  have aMM : k '' closure P.inside = g '' c := by
    rw [image_congr by6, image_comp, bJC]
  refine ⟨k, ?_, hki, e1p, ?_, aMM, ?_⟩
  · simpa only [hDs, hOs, oL] using hk
  · intro x hx
    exact e1p ⟨(J.adC hJ).isClosed.frontier_subset hx,
      fun hi => hx.2 (hsub (subset_closure hi))⟩
  · conv_lhs => rw [← oL, image_union, aMM, image_congr e1p]
    exact union_comm _ _
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Geometry.SimplicialComplex
open PreAbstractSimplicialComplex.afK PoincareMT.aY.dO
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
omit [FiniteDimensional ℝ E] [DecidableEq E] in
private theorem acmS
    (A L J : SimplicialComplex ℝ E)
    (a85 : ∀ s ∈ J.faces, s.card = 2 → s ∉ L.faces →
      ∀ t ∈ A.faces, t.card = 3 → s ⊆ t → t ∈ J.faces)
    (q : Triangle A.toPreAbstractSimplicialComplex) (hq : q.val ∈ J.faces) :
    A.dJl L ((A.e28 L).connectedComponentMk q) ≤ J := by
  intro s hs
  obtain ⟨t,ht,hst⟩ := hs.2
  have hr := ((A.e28 L).connectedComponentMk q).reachable_of_mem_supp
    ht (by simp : q ∈ ((A.e28 L).connectedComponentMk q).supp)
  have hrt := (SimpleGraph.reachable_iff_reflTransGen t q).mp hr
  have wL : ∀ {u}, Relation.ReflTransGen (A.e28 L).Adj u q →
      u.val ∈ J.faces := by
    intro u hu
    induction hu using Relation.ReflTransGen.head_induction_on with
    | refl => exact hq
    | @head a b hab _ ih =>
      obtain ⟨_,u,_,huc,huL,hua,hub⟩ := hab
      exact a85 u (J.down_closed ih hub (Finset.card_pos.mp (by omega)))
        huc huL a.val a.property.1 a.property.2 hua
  exact J.down_closed (wL hrt) hst (A.nonempty_of_mem_faces hs.1)
private theorem acmT
    (A L K : SimplicialComplex ℝ E) [Fintype A.faces]
    (hKA : K ≤ A)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (a85 : ∀ s ∈ K.faces, s.card = 2 → s ∉ L.faces →
      ∀ t ∈ A.faces, t.card = 3 → s ⊆ t → t ∈ K.faces)
    {v a b : E} (hvK : v ∈ K.vertices)
    (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (ha : {v,a} ∈ A.faces) (hb : {v,b} ∈ A.faces)
    (hmarked : ∀ s ∈ L.faces, v ∈ s → s.card = 2 → s = {v,a} ∨ s = {v,b})
    (arc : Bool → Set E)
    (aPM : ∀ i, c8 ℝ (arc i)
      {({v,a} : Finset E).centroid ℝ id,({v,b} : Finset E).centroid ℝ id})
    (hcover : arc false ∪ arc true = (A.aaB.link v).space)
    (hinter : arc false ∩ arc true =
      {({v,a} : Finset E).centroid ℝ id,({v,b} : Finset E).centroid ℝ id}) :
    IsConnected (K.link v).space := by
  classical
  let J := K.link v
  have hvA : v ∈ A.vertices := hKA hvK
  obtain ⟨e,_,he⟩ := mSY A hvA
  have f9B (t : Finset E) (ht : t ∈ A.faces) (htc : t.card = 3) (hvt : v ∈ t) :
      t.centroid ℝ id ∈ (A.aaB.link v).space := by
    have d9g : (t.erase v).card = 2 := by simp [Finset.card_erase_of_mem hvt,htc]
    have hs : t.erase v ∈ (A.link v).faces := by
      refine ⟨A.down_closed ht (Finset.erase_subset _ _) (Finset.card_pos.mp (by omega)),
        Finset.notMem_erase _ _,?_⟩
      simpa only [Finset.insert_erase hvt] using ht
    have hval := he (t.erase v) hs
    rw [Finset.insert_erase hvt] at hval
    exact hval ▸ (e _).property
  have hreach (x : J.vertices) : ∃ haJ : a ∈ J.vertices,
      J.lJ.pZ.Reachable x ⟨a,haJ⟩ := by
    have hxs : insert v ({(x : E)} : Finset E) ∈ K.faces := x.property.2.2
    obtain ⟨t,ht,htc,hst⟩ := hpure _ hxs
    have hvt : v ∈ t := hst (Finset.mem_insert_self _ _)
    have hxt : (x : E) ∈ t := hst (by simp)
    have hct : t.centroid ℝ id ∈ arc false ∪ arc true :=
      hcover.symm ▸ f9B t (hKA ht) htc hvt
    obtain ⟨side,kH⟩ : ∃ side : Bool, t.centroid ℝ id ∈ arc side := by
      rcases hct with hct | hct
      · exact ⟨false,hct⟩
      · exact ⟨true,hct⟩
    have asK : arc side ∪ arc (!side) = (A.aaB.link v).space := by
      cases side
      · exact hcover
      · simpa only [Bool.not_true,union_comm] using hcover
    have bSM : arc side ∩ arc (!side) ⊆
        {({v,a} : Finset E).centroid ℝ id,({v,b} : Finset E).centroid ℝ id} := by
      cases side
      · exact hinter.subset
      · simpa only [Bool.not_true,inter_comm] using hinter.subset
    obtain ⟨n,p,hn,hp0,hpn,_,hvp,htri,oL⟩ :=
      q6H A hva hvb hab ha hb (arc side) (arc (!side))
        (aPM side) (aPM (!side)).isCompact.isClosed asK bSM
    let q : Triangle A.toPreAbstractSimplicialComplex := ⟨t,hKA ht,htc⟩
    let C := (A.e28 L).connectedComponentMk q
    have htC : t ∈ (A.dJl L C).faces :=
      (A.q6K L C q).mpr (by simp [C])
    have hCK := acmS A L K a85 q ht
    have ana (k : ℕ) (hk : k < n) : {v,p k,p (k+1)} ∈ K.faces :=
      hCK ((abdC A L hva hvb hab ha hb hmarked
        (arc side) (arc (!side)) (aPM side) (aPM (!side)).isCompact.isClosed asK bSM
        C (htri k hk).2.1 (htri k hk).2.2.1 (by simp) (htri k hk).2.2.2
        (hKA ht) htc hvt kH).mpr htC)
    have u6 (k : ℕ) (hk : k < n) : {p k,p (k+1)} ∈ J.faces := by
      refine ⟨K.down_closed (ana k hk) (by simp) (by simp),?_,ana k hk⟩
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨hvp k hk.le,hvp (k+1) (by omega)⟩
    have hpJ (k : ℕ) (hk : k ≤ n) : p k ∈ J.vertices := by
      by_cases hk' : k < n
      · exact J.down_closed (u6 k hk') (by simp) (by simp)
      · have hkn : k = n := by omega
        have hlast := J.down_closed (u6 (n-1) (by omega))
          (show ({p (n-1+1)} : Finset E) ⊆ {p (n-1),p (n-1+1)} by simp)
          (Finset.singleton_nonempty _)
        change {p k} ∈ J.faces
        simpa only [Nat.sub_add_cancel hn,hkn] using hlast
    have hr (k : ℕ) (hk : k ≤ n) :
        J.lJ.pZ.Reachable ⟨p 0,hpJ 0 hn.le⟩ ⟨p k,hpJ k hk⟩ := by
      induction k with
      | zero => exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        exact (ih (by omega)).trans (J.fvP (u6 k (by omega))
          ⟨p k,hpJ k (by omega)⟩ ⟨p (k+1),hpJ (k+1) hk⟩ (by simp) (by simp))
    obtain ⟨k,hk,htk⟩ := oL t (hKA ht) htc hvt kH
    rw [htk] at hxt
    simp only [Finset.mem_insert,Finset.mem_singleton] at hxt
    have hxa : ∃ k ≤ n, (x : E) = p k := by
      rcases hxt with hxv | hxk | hxk
      · exact False.elim (x.property.2.1 (Finset.mem_singleton.mpr hxv.symm))
      · exact ⟨k,hk.le,hxk⟩
      · exact ⟨k+1,by omega,hxk⟩
    obtain ⟨k,hk,hxk⟩ := hxa
    have haJ : a ∈ J.vertices := hp0 ▸ hpJ 0 hn.le
    refine ⟨haJ,?_⟩
    have hx : x = ⟨p k,hpJ k hk⟩ := Subtype.ext hxk
    have h0 : (⟨p 0,hpJ 0 hn.le⟩ : J.vertices) = ⟨a,haJ⟩ := Subtype.ext hp0
    rw [hx,← h0]
    exact (hr k hk).symm
  have hnonempty : Nonempty J.vertices := by
    obtain ⟨t,ht,htc,hvt⟩ := hpure {v} hvK
    have hvt' : v ∈ t := hvt (Finset.mem_singleton_self _)
    have hc : (t.erase v).card = 2 := by simp [Finset.card_erase_of_mem hvt',htc]
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (t.erase v).card by omega)
    have hxt := Finset.mem_erase.mp hx
    refine ⟨⟨x,K.down_closed ht (Finset.singleton_subset_iff.mpr hxt.2)
      (Finset.singleton_nonempty _),?_,?_⟩⟩
    · simpa only [Finset.mem_singleton] using hxt.1.symm
    · exact K.down_closed ht
        (by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
          using And.intro hvt' hxt.2) (by simp)
  let : Nonempty J.vertices := hnonempty
  have r7 : J.lJ.pZ.Connected := by
    refine ⟨?_⟩
    intro x y
    obtain ⟨haJ,hx⟩ := hreach x
    obtain ⟨_,hy⟩ := hreach y
    exact hx.trans hy.symm
  exact (J.f8K r7).isConnected
omit [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E] in
private theorem ryC {s : Finset E} {v : E}
    (hsc : s.card = 2) (hv : v ∈ s) : ∃ a, v ≠ a ∧ s = {v,a} := by
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hsc
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact ⟨b,hab,rfl⟩
  · have he := Finset.mem_singleton.mp hv
    subst v
    exact ⟨a,hab.symm,Finset.pair_comm _ _⟩
theorem acmU
    (K N : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hNK : N ≤ K)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (gamma : Metric.sphere (0 : Fin 2 → ℝ) 1 ≃ₜ
      (N ⊓ K.auK N).space) (kN : gamma.f8) :
    ∀ v ∈ (K.auK N).vertices,
      IsConnected ((K.auK N).link v).space := by
  classical
  let C := K.auK N
  let L := N ⊓ C
  have hCK : C ≤ K := K.egW N
  have hLK : L ≤ K := fun _ hs ↦ hNK hs.1
  let : Fintype K.faces := hK.fintype
  let : Fintype L.faces := (hK.subset hLK).fintype
  have hinc := Annuli.cVz L (hK.subset hLK) gamma kN
  have a85 : ∀ s ∈ C.faces, s.card = 2 → s ∉ L.faces →
      ∀ t ∈ K.faces, t.card = 3 → s ⊆ t → t ∈ C.faces := by
    intro s hs _ hsL t ht _ hst
    have hsN : s ∉ N.faces := fun hsN ↦ hsL ⟨hsN,hs⟩
    exact ⟨ht,t,ht,fun htN ↦ hsN (N.down_closed htN hst
      (C.nonempty_of_mem_faces hs)),subset_rfl⟩
  intro v hvC
  by_cases hvL : v ∈ L.vertices
  · obtain ⟨s₀,s₁,hsne,iM6⟩ := Set.ncard_eq_two.mp (hinc.2.2.2.1 v hvL)
    have hs₀ : s₀ ∈ L.faces ∧ s₀.card = 2 ∧ v ∈ s₀ := by
      exact iM6.symm.subset (Set.mem_insert _ _)
    have hs₁ : s₁ ∈ L.faces ∧ s₁.card = 2 ∧ v ∈ s₁ := by
      exact iM6.symm.subset (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    obtain ⟨a,hva,bgS⟩ := ryC hs₀.2.1 hs₀.2.2
    obtain ⟨b,hvb,hbeq⟩ := ryC hs₁.2.1 hs₁.2.2
    have hab : a ≠ b := by intro he; exact hsne (bgS.trans (he ▸ hbeq.symm))
    have ha : {v,a} ∈ L.faces := bgS ▸ hs₀.1
    have hb : {v,b} ∈ L.faces := hbeq ▸ hs₁.1
    have hmarked : ∀ s ∈ L.faces, v ∈ s → s.card = 2 → s = {v,a} ∨ s = {v,b} := by
      intro s hs hvs hsc
      have hm : s ∈ ({s₀,s₁} : Set (Finset E)) := iM6 ▸ ⟨hs,hsc,hvs⟩
      rcases hm with rfl | rfl
      · exact Or.inl bgS
      · exact Or.inr hbeq
    let edge : Bool → Finset E := fun j ↦ if j then {v,b} else {v,a}
    have u6 (j : Bool) : edge j ∈ L.faces := by cases j; exact ha; exact hb
    have hcard (j : Bool) : (edge j).card = 2 := by
      cases j
      · exact Finset.card_pair hva
      · exact Finset.card_pair hvb
    have hv (j : Bool) : v ∈ edge j := by cases j <;> simp [edge]
    have hne : edge false ≠ edge true := by
      intro he
      have hm : a ∈ edge true := he ▸ (show a ∈ edge false by simp [edge])
      rcases Finset.mem_insert.mp hm with he | he
      · exact hva he.symm
      · exact hab (Finset.mem_singleton.mp he)
    obtain ⟨_,_,_,_,_,U₀,U₁,_,_,hU₀,hU₁,hcover,hinter,_⟩ :=
      q3z K L hLK hpure k9 hinc.1 hvL
        (abz v (hCK hvC)) edge u6 hcard hv hne hmarked
    let arc : Bool → Set E := fun j ↦ if j then U₁ else U₀
    have aPM (j : Bool) : c8 ℝ (arc j)
        {({v,a} : Finset E).centroid ℝ id,({v,b} : Finset E).centroid ℝ id} := by
      cases j
      · exact hU₀
      · exact hU₁
    exact acmT K L C hCK
      (K.f7v N hpure) a85 hvC hva hvb hab
      (hLK ha) (hLK hb) hmarked arc aPM hcover hinter
  · have hvN : v ∉ N.vertices := fun hvN ↦ hvL ⟨hvN,hvC⟩
    have heq : C.link v = K.link v := by
      apply SimplicialComplex.ext
      ext s
      constructor
      · exact fun hs ↦ ⟨hCK hs.1,hs.2.1,hCK hs.2.2⟩
      · intro hs
        have hiN : insert v s ∉ N.faces := fun hi ↦ hvN
          (N.down_closed hi (by simp) (by simp))
        have hiC : insert v s ∈ C.faces :=
          ⟨hs.2.2,insert v s,hs.2.2,hiN,subset_rfl⟩
        exact ⟨C.down_closed hiC (Finset.subset_insert _ _)
          (K.nonempty_of_mem_faces hs.1),hs.2.1,hiC⟩
    rw [heq]
    exact abz v (hCK hvC)
open Classical in
theorem acmO
    (K N : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hNK : N ≤ K)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (dtd : ∀ s ∈ N.faces, ∃ t ∈ N.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (gamma : Metric.sphere (0 : Fin 2 → ℝ) 1 ≃ₜ
      (N ⊓ K.auK N).space) (kN : gamma.f8) :
    (K.auK N).faces.Finite ∧
    (∀ s ∈ (K.auK N).faces,
      ∃ t ∈ (K.auK N).faces, t.card = 3 ∧ s ⊆ t) ∧
    (∀ v ∈ (K.auK N).vertices,
      IsConnected ((K.auK N).link v).space) ∧
    (∀ s ∈ (K.auK N).faces, s.card = 2 →
      {t : Finset E | t ∈ (K.auK N).faces ∧
        t.card = 3 ∧ s ⊆ t}.ncard =
        if s ∈ (N ⊓ K.auK N).faces then 1 else 2) := by
  classical
  refine ⟨K.gSJ N hK,K.f7v N hpure,
    K.acmU N hK hNK hpure k9 abz
      gamma kN,?_⟩
  intro s hs hsc
  have hm : s ∈ (N ⊓ K.auK N).faces ↔ s ∈ N.faces :=
    ⟨fun h ↦ h.1,fun h ↦ ⟨h,hs⟩⟩
  simpa only [hm] using
    K.mLh N hK hNK hpure dtd k9 hs hsc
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
variable {M ι : Type*} [Qd M]
  {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ (V1 × V2)} {g : (V1 × V2) → M}
  {r : M → ℝ} {C R : Set M} {st : Stage e S g r C}
def originalProjection (P : bY0 st R) : C(P.boundary.space, R) where
  toFun z := ⟨st.projection (P.homeomorph.symm
    ⟨z, SimplicialComplex.zV P.boundary_le z.property⟩),
    P.fvz (P.homeomorph.symm _).property⟩
  continuous_toFun :=
    (st.projection.continuous.comp (continuous_subtype_val.comp
      (P.homeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _)))).subtype_mk _
theorem rw1 (P : bY0 st R)
    (hS : S.space = afx.source)
    (cW : ∀ (b : Bool) (u : Q2), g (afx.endpoint b, u) ∈ frontier R)
    (b : Bool) (u : Q2) : P.graph (st.aRB hS b u) ∈ P.boundary.space := by
  rw [P.bM0]
  refine ⟨st.aRB hS b u, ?_, rfl⟩
  exact P.ki2 (afx.endpoint b, u)
    (hS.symm.subset ⟨sphere_subset_closedBall (afx.aOb b),
      u.property⟩) (cW b u)
noncomputable def ejV (P : bY0 st R)
    (hS : S.space = afx.source)
    (cW : ∀ (b : Bool) (u : Q2), g (afx.endpoint b, u) ∈ frontier R)
    (b : Bool) : C(Q2, P.boundary.space) where
  toFun u := ⟨P.graph (st.aRB hS b u), P.rw1 hS cW b u⟩
  continuous_toFun := (P.b7Y.comp (st.aRB hS b).continuous).subtype_mk _
theorem krc (P : bY0 st R)
    (hS : S.space = afx.source)
    (cW : ∀ (b : Bool) (u : Q2), g (afx.endpoint b, u) ∈ frontier R)
    (b : Bool) (u : Q2) :
    (P.originalProjection (P.ejV hS cW b u) : M) =
      g (afx.endpoint b, u) := by
  let x : P.region := ⟨st.aRB hS b u,
    P.ayI (st.fvw hS b (mem_range_self u))⟩
  have heq : (⟨P.ejV hS cW b u,
      SimplicialComplex.zV P.boundary_le
        (P.ejV hS cW b u).property⟩ : P.complex.space) =
      P.homeomorph x := Subtype.ext (P.bnB x).symm
  change st.projection (P.homeomorph.symm _) = _
  rw [heq, P.homeomorph.symm_apply_apply]
  exact st.e2L hS b u
theorem aciF (P : bY0 st R)
    (hS : S.space = afx.source)
    (cW : ∀ (b : Bool) (u : Q2), g (afx.endpoint b, u) ∈ frontier R)
    (F : Bool → Set M) (hF : Disjoint (F false) (F true))
    (hmark : ∀ (b : Bool) (u : Q2), g (afx.endpoint b, u) ∈ F b) :
    Disjoint (range (P.ejV hS cW false))
      (range (P.ejV hS cW true)) := by
  apply disjoint_left.mpr
  rintro x ⟨u, rfl⟩ ⟨v, hv⟩
  have hp := congrArg (fun z => (P.originalProjection z : M)) hv
  rw [P.krc,
    P.krc] at hp
  exact disjoint_left.mp hF (hmark false u) (hp ▸ hmark true v)
theorem aciG (P : bY0 st R) :
    (∀ s ∈ P.boundary.faces, ∃ t ∈ P.boundary.faces, s ⊆ t ∧ t.card = 3) ∧
    (∀ s ∈ P.boundary.faces, s.card = 2 → (P.boundary.aaQ s).vertices.ncard = 2) ∧
    ∀ p ∈ P.boundary.vertices, IsConnected (P.boundary.aaQ {p}).space := by
  classical
  apply dtL P.complex P.boundary P.finite P.boundary_le
    P.compact.isClosed.frontier_subset P.homeomorph P.inverse P.aU4 ?_ ?_
  · intro z hz
    rw [P.bM0]
    exact bUK P.homeomorph P.graph P.inverse
      P.bnB P.aU4 P.compact.isClosed.frontier_subset ⟨z, hz⟩
  · intro p hp
    obtain ⟨B, hB, _, hPL, wD⟩ := P.stars p hp
    exact ⟨B, hB, hPL, wD⟩
end Geometry.aaU.bY0
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qd X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  {T : aoJ e R j}
theorem d0l.iWW
    (P : d0l T)
    (F : ∀ p : (T.marked 2).vertices, kpE P p) :
    Nonempty (gdR T) := by
  classical
  let E := T.index → ℝ × V3
  choose H hH hcenter kH kZ using fun p => (F p).iW0
  choose f hf hvalue using hH
  have hinj (p : (T.marked 2).vertices) :
      InjOn (f p) (T.apH {(p : E)} ×ˢ I) := by
    intro x hx y hy he
    have hxy : H p ⟨x, hx⟩ = H p ⟨y, hy⟩ :=
      Subtype.ext ((hvalue p ⟨x, hx⟩).trans (he.trans (hvalue p ⟨y, hy⟩).symm))
    exact congrArg Subtype.val ((H p).injective hxy)
  have himage (p : (T.marked 2).vertices) :
      f p '' (T.apH {(p : E)} ×ˢ I) = T.ad3 {(p : E)} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← hvalue p ⟨y, hy⟩]
      exact (H p ⟨y, hy⟩).property
    · intro hx
      let y := (H p).symm ⟨x, hx⟩
      refine ⟨y, y.property, ?_⟩
      rw [← hvalue p y]
      exact congrArg Subtype.val ((H p).apply_symm_apply ⟨x, hx⟩)
  have aas (p : (T.marked 2).vertices) {s : Finset E}
      (hs : s ∈ (T.marked 2).faces) (hcard : s.card = 2) (hps : (p : E) ∈ s)
      (x : E × ℝ) (hx : x ∈ T.apH s ×ˢ I) : f p x = P.map s x := by
    have af9 : {(p : E)} ∈ (T.marked 2).faces := p.property
    have hstrict : ({(p : E)} : Finset E) ⊂ s := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.singleton_subset_iff.mpr hps, ?_⟩
      intro he
      have hc : 1 = 2 := by
        simpa only [Finset.card_singleton, hcard] using congrArg Finset.card he
      omega
    have hxq : x ∈ (T.ak6 {(p : E)} ∩ (T.marked 2).space) ×ˢ I :=
      ⟨⟨T.eiS af9 hstrict hx.1.1, hx.1.2⟩, hx.2⟩
    have hxB : x ∈ T.apH {(p : E)} ×ˢ I :=
      ⟨(T.duV p).1 hxq.1, hx.2⟩
    exact (hvalue p ⟨x, hxB⟩).symm.trans
      ((kH p x hxq).trans ((F p).fwX s hs hcard.ge hps x hx))
  have aqI (p q : (T.marked 2).vertices) :
      T.apH {(p : E)} ∩ T.apH {(q : E)} =
        T.apH {(p : E), (q : E)} ∧
      T.ad3 {(p : E)} ∩ T.ad3 {(q : E)} =
        T.ad3 {(p : E), (q : E)} := by
    have he : T.ad3 {(p : E)} ∩ T.ad3 {(q : E)} =
        T.ad3 {(p : E), (q : E)} := by
      simpa only [Finset.singleton_union] using T.duU {(p : E)} {(q : E)}
    refine ⟨?_, he⟩
    change (T.ad3 {(p : E)} ∩ (T.marked 2).space) ∩
      (T.ad3 {(q : E)} ∩ (T.marked 2).space) =
        T.ad3 {(p : E), (q : E)} ∩ (T.marked 2).space
    rw [← he]
    ext x
    simp only [mem_inter_iff]
    tauto
  have hempty (p q : (T.marked 2).vertices)
      (hs : ({(p : E), (q : E)} : Finset E) ∉ (T.marked 2).faces) :
      T.ad3 {(p : E), (q : E)} = ∅ := by
    apply T.gbY
      ⟨p, Finset.mem_insert_self _ _⟩ ?_ hs
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact p.property
    · exact q.property
  refine ⟨{
    map := f
    afd := hf
    injective := hinj
    image_eq := himage
    central := ?_
    proper := ?_
    agrees := ?_
    cEu := ?_ }⟩
  · intro p x hx
    exact (hvalue p ⟨(x, 0), ⟨hx, by norm_num⟩⟩).symm.trans (hcenter p x hx)
  · intro p x hx
    rw [← hvalue p ⟨x, hx⟩]
    exact kZ p ⟨x, hx⟩
  · intro p q x hx
    by_cases hpq : p = q
    · subst q
      rfl
    have hpq' : (p : E) ≠ (q : E) := fun he => hpq (Subtype.ext he)
    have hcard : ({(p : E), (q : E)} : Finset E).card = 2 := Finset.card_pair hpq'
    by_cases hs : ({(p : E), (q : E)} : Finset E) ∈ (T.marked 2).faces
    · have hxs : x ∈ T.apH {(p : E), (q : E)} ×ˢ I :=
        ⟨(aqI p q).1.subset hx.1, hx.2⟩
      exact (aas p hs hcard (Finset.mem_insert_self _ _) x hxs).trans
        (aas q hs hcard (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) x hxs).symm
    · have hxs := (aqI p q).1.subset hx.1
      have hxN : x.1 ∈ T.ad3 {(p : E), (q : E)} := hxs.1
      rw [hempty p q hs] at hxN
      exact False.elim hxN
  · intro p q
    by_cases hpq : p = q
    · subst q
      simpa only [inter_self] using himage p
    have hpq' : (p : E) ≠ (q : E) := fun he => hpq (Subtype.ext he)
    have hcard : ({(p : E), (q : E)} : Finset E).card = 2 := Finset.card_pair hpq'
    rw [(aqI p q).1, (aqI p q).2]
    by_cases hs : ({(p : E), (q : E)} : Finset E) ∈ (T.marked 2).faces
    · rw [← P.image_eq _ hs hcard.ge]
      exact image_congr (fun x hx => aas p hs hcard (Finset.mem_insert_self _ _) x hx)
    · have iW1 : T.apH {(p : E), (q : E)} = ∅ := by
        change T.ad3 {(p : E), (q : E)} ∩ (T.marked 2).space = ∅
        rw [hempty p q hs, empty_inter]
      rw [iW1, empty_prod, image_empty, hempty p q hs]
theorem d0l.e3Z (P : d0l T) :
    Nonempty (gdR T) := by
  classical
  exact P.iWW
    (fun p => Classical.choice (P.f7X p))
theorem aoJ.e3Z
    (T : aoJ e R j) : Nonempty (gdR T) := by
  classical
  exact (Classical.choice T.iWM).e3Z
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Classical AbstractSimplicialComplex
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash
end PoincareMT.aY.ash
namespace PoincareMT.aY.ash.aLA
variable {E : Type*} [Qb E] [Qc ℝ E]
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
local notation "CutSpace" => (E × (aDK K P D → ℝ)) × (Fin 4 → ℝ)
local notation "sm" => A.af8 K P D hD k9 hP labels
local notation "Sq" => aqa.aMN 1
theorem acBL
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (L : SimplicialComplex ℝ (ℝ × ℝ)) (hL : L.faces.Finite) (hLs : L.space = Sq)
    (f : (ℝ × ℝ) → CutSpace) (hf : L.n9 f)
    (hF : L.n9 (sm ∘ f)) (hmap : MapsTo f L.space A.carrier)
    (q7 : ∀ t ∈ L.faces, InjOn (sm ∘ f) (convexHull ℝ (t : Set (ℝ × ℝ))))
    {number : E → ℕ} {a1a : Finset E → ZMod 2} {bgw : (ℝ × ℝ) → ℕ}
    (O : d0M K number a1a L bgw (sm ∘ f))
    (i : Fin 4) (α β : ℝ) (hα : 0 < α) (hαβ : α < β) (hβ : β < 1)
    (bix : ∀ q ∈ Ioo α β,
      f (atX i q) ∈ A.bNM i \ {A.a8v i, A.bdb i}) :
    ∃ (q r s : ℝ) (t : {t : Finset (ℝ × ℝ) // t ∈ L.faces ∧ t.card = 3}),
      q ∈ Ioo α β ∧ q ∈ Ioo r s ∧ r < s ∧
      {atX i r, atX i s} ∈ (L.aVZ L.space).faces ∧
      {atX i r, atX i s} ⊆ t.val ∧
      (O.owner t).val =
        ((A.bands (A.aIw i).1).coface (A.aIw i).2).val ∧
      sm (f (atX i r)) ∈ segment ℝ
        ((A.bands (A.aIw i).1).ends 0).val
        ((A.bands (A.aIw i).1).ends 1).val ∧
      sm (f (atX i s)) ∈ segment ℝ
        ((A.bands (A.aIw i).1).ends 0).val
        ((A.bands (A.aIw i).1).ends 1).val := by
  have hbad : ((atX i) ⁻¹' L.vertices).Finite :=
    (L.asy hL).preimage (i28 i).injOn
  obtain ⟨q, hq, hqv⟩ := ((Set.Ioo_infinite hαβ).sdiff hbad).nonempty
  have cEI : q ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have aCe : atX i q ∈ frontier L.space :=
    hLs.symm ▸ acBM i cEI
  obtain ⟨r, s, t, _, _, hrs, he, hqt, ht, htc, het⟩ :=
    acBN L hL hLs aCe hqv i q rfl
  let t' : {t : Finset (ℝ × ℝ) // t ∈ L.faces ∧ t.card = 3} := ⟨t, ht, htc⟩
  have acBO : atX i q ∈ convexHull ℝ (t : Set (ℝ × ℝ)) :=
    (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (het (by simp))) (subset_convexHull ℝ _ (het (by simp)))
      (openSegment_subset_segment ℝ _ _ hqt)
  have ho := A.acBP hpure L f hf hmap ht htc (q7 t ht)
    (O.owner t').property.1 (O.owner t').property.2 (O.ngO t') acBO i
    (bix q hq).1 (fun h ↦ (bix q hq).2 (Or.inl h))
    (fun h ↦ (bix q hq).2 (Or.inr h))
  let B := A.bands (A.aIw i).1
  let v : E := (B.ends 0).val
  let w : E := (B.ends 1).val
  have heT : ({v, w} : Finset E) ⊆ (O.owner t').val := by
    rw [ho]
    simpa [v, w, B.bEn] using B.cdA (A.aIw i).2
  have acBQ : sm (f (atX i q)) ∈ A.fyR i :=
    (A.i29 i).subset (mem_image_of_mem _ (bix q hq).1)
  have hqe : sm (f (atX i q)) ∈ convexHull ℝ (({v, w} : Finset E) : Set E) := by
    have h := openSegment_subset_segment ℝ v w
      (rCT K _ B.bEn acBQ)
    simpa only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair] using h
  have j6 := acBR K L (sm ∘ f) hF ht
    (O.owner t').property.1 heT (O.ngO t')
    (het (by simp)) (het (by simp)) hqt hqe
  refine ⟨q, r, s, t', hq, (acBS i q r s hrs).mp hqt,
    hrs, he, het, ho, ?_, ?_⟩
  · simpa only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair,
      Function.comp_apply, v, w, B] using j6.1
  · simpa only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair,
      Function.comp_apply, v, w, B] using j6.2
theorem rCU
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (C : Sq ≃ₜ A.carrier) (f : (ℝ × ℝ) → CutSpace)
    (L : SimplicialComplex ℝ (ℝ × ℝ)) (hL : L.faces.Finite) (hLs : L.space = Sq)
    (hf : L.n9 f) (hF : L.n9 (sm ∘ f))
    (q7 : ∀ t ∈ L.faces, InjOn (sm ∘ f) (convexHull ℝ (t : Set (ℝ × ℝ))))
    (hval : ∀ x : Sq, f x.val = (C x).val)
    (hmark : ∀ (i : Fin 4) (x : Sq), (C x).val ∈ A.aIx i ↔
      ![x.val.2 = 0, x.val.1 = 1, x.val.2 = 1, x.val.1 = 0] i)
    {number : E → ℕ} {a1a : Finset E → ZMod 2} {bgw : (ℝ × ℝ) → ℕ}
    (O : d0M K number a1a L bgw (sm ∘ f))
    (eps : ZMod 2)
    (hsign : ∀ t i r s,
      {atX i r, atX i s} ∈ (L.aVZ L.space).faces →
      {atX i r, atX i s} ⊆ t.val → r < s →
      O.sign t + dO.aSr bgw t.val
        (atX i r) (atX i s) = eps)
    (i : Fin 4) (ell : E →L[ℝ] ℝ)
    (hell : ell (((A.bands (A.aIw i).1).ends 1).val -
      ((A.bands (A.aIw i).1).ends 0).val) = 1)
    (ccn : InjOn ell (range (AffineMap.lineMap
      ((A.bands (A.aIw i).1).ends 0).val
      ((A.bands (A.aIw i).1).ends 1).val : ℝ → E))) :
    ell (sm (A.bdb i)) - ell (sm (A.a8v i)) ≠ 0 ∧
      (a1a ((A.bands (A.aIw i).1).coface (A.aIw i).2).val +
        dO.aSr number
          ((A.bands (A.aIw i).1).coface (A.aIw i).2).val
          ((A.bands (A.aIw i).1).ends 0).val
          ((A.bands (A.aIw i).1).ends 1).val) +
        aS3 (SignType.sign
          (ell (sm (A.bdb i)) - ell (sm (A.a8v i)))) = eps := by
  have hbound : ∀ t ∈ K.faces, t.card ≤ 3 := by
    intro t ht
    obtain ⟨u, _, htu, huc⟩ := hpure t ht
    exact (Finset.card_le_card htu).trans_eq huc
  have asx : fF f Sq := ⟨L, hL, hLs, hf⟩
  have hmap : MapsTo f L.space A.carrier := by
    intro x hx
    rw [hval ⟨x, hLs ▸ hx⟩]
    exact (C ⟨x, hLs ▸ hx⟩).property
  obtain ⟨α, β, hα, hαβ, hβ, hstart, ax8, himage, ngP, hinterior⟩ :=
    A.acBT hbound C f asx hval hmark i
  have bix : ∀ q ∈ Ioo α β,
      f (atX i q) ∈ A.bNM i \ {A.a8v i, A.bdb i} := by
    intro q hq
    exact (hinterior q ⟨by linarith [hq.1], by linarith [hq.2]⟩).mpr hq
  obtain ⟨q, r, s, t, hq, hqrs, hrs, he, het, ho, hra, hsb⟩ :=
    A.acBL hpure L hL hLs f hf hF hmap q7 O
      i α β hα hαβ hβ bix
  let B := A.bands (A.aIw i).1
  let v : E := (B.ends 0).val
  let w : E := (B.ends 1).val
  let a := atX i r
  let b := atX i s
  have hab : a ≠ b := fun h ↦ hrs.ne (i28 i h)
  have hvw : v ≠ w := fun h ↦ B.dIx (Subtype.ext h)
  have heT : ({v, w} : Finset E) ⊆ (O.owner t).val := by
    rw [ho]
    simpa [v, w, B.bEn] using B.cdA (A.aIw i).2
  obtain ⟨c, hc, hct⟩ := Finset.exists_eq_insert_iff.mpr
    ⟨heT, by simp [hvw, (O.owner t).property.2]⟩
  have hcne : c ≠ v ∧ c ≠ w := by simpa using hc
  have ayR : (O.owner t).val = {v, w, c} := by
    rw [← hct]
    ext z
    simp [or_comm, or_left_comm]
  obtain ⟨x, hx, hxt⟩ := Finset.exists_eq_insert_iff.mpr
    ⟨het, by change ({a, b} : Finset (ℝ × ℝ)).card + 1 = t.val.card
             simp [hab, t.property.2]⟩
  have aF3 : x ≠ a ∧ x ≠ b := by simpa only [a, b, Finset.mem_insert,
    Finset.mem_singleton, not_or] using hx
  have hxm : x ∈ t.val := hxt ▸ Finset.mem_insert_self _ _
  obtain ⟨r₀, r₁, hr₀, hr₁⟩ := rCV v w
    (sm (f a)) (sm (f b)) hra hsb
  have hpar := O.acBV t a b x (het (by simp [a]))
    (het (by simp [b])) hxm hab aF3.1.symm aF3.2.symm
    v w c ayR hvw hcne.1.symm hcne.2.symm r₀ r₁ hr₀ hr₁
  have fd7 : ell (w - v) = 1 := hell
  have aDn : ell (sm (f a)) - ell v = r₀ := by
    have h := congrArg ell hr₀
    simpa only [map_sub, map_smul, smul_eq_mul, fd7, mul_one] using h
  have b56 : ell (sm (f b)) - ell v = r₁ := by
    have h := congrArg ell hr₁
    simpa only [map_sub, map_smul, smul_eq_mul, fd7, mul_one] using h
  let g : ℝ → ℝ := fun u ↦ ell (sm (f (atX i u)))
  have hdiff : g s - g r = r₁ - r₀ := by dsimp [g, a, b] at *; linarith
  obtain ⟨hgc, hgi⟩ := A.acBW i f asx α β hα hαβ hβ
    himage ngP ell ccn
  obtain ⟨G, hG⟩ := hF t.val t.property.1
  let side : ℝ →ᴬ[ℝ] (ℝ × ℝ) :=
    ContinuousAffineMap.lineMap (atX i 0) (atX i 1)
  have kH (u : ℝ) : side u = atX i u := by
    change AffineMap.lineMap (atX i 0) (atX i 1) u = _
    simpa only [AffineMap.lineMap_apply_ring, sub_zero, mul_zero, mul_one, zero_add] using
      (ngQ i 0 1 u).symm
  have c02 : MapsTo side (Icc r s) (convexHull ℝ (t.val : Set (ℝ × ℝ))) := by
    intro u hu
    apply ((convex_convexHull ℝ (t.val : Set (ℝ × ℝ))).affine_preimage
      side.toAffineMap).segment_subset
        (show side r ∈ convexHull ℝ (t.val : Set (ℝ × ℝ)) from
          (kH r).symm ▸ subset_convexHull ℝ _ (het (by simp)))
        (show side s ∈ convexHull ℝ (t.val : Set (ℝ × ℝ)) from
          (kH s).symm ▸ subset_convexHull ℝ _ (het (by simp)))
    exact Icc_subset_segment hu
  let H : ℝ →ᵃ[ℝ] ℝ := ell.toLinearMap.toAffineMap.comp
    (G.toAffineMap.comp side.toAffineMap)
  have hEq : EqOn g H (Icc r s) := by
    intro u hu
    change ell (sm (f (atX i u))) = ell (G (side u))
    apply congrArg ell
    rw [kH]
    exact hG (by simpa only [kH] using c02 hu)
  have hsgn := acBY H hgc hgi hEq hq hqrs
  have rP : SignType.sign (ell (sm (A.bdb i)) - ell (sm (A.a8v i))) =
      SignType.sign (r₁ - r₀) := by
    have hgα : g α = ell (sm (A.a8v i)) := by simp only [g, hstart]
    have hgβ : g β = ell (sm (A.bdb i)) := by simp only [g, ax8]
    rw [← hgα, ← hgβ, hsgn, ← hEq (right_mem_Icc.mpr hrs.le),
      ← hEq (left_mem_Icc.mpr hrs.le), hdiff]
  refine ⟨?_, ?_⟩
  · intro hz
    have heq : g β = g α := by
      change ell (sm (f (atX i β))) = ell (sm (f (atX i α)))
      rw [hstart, ax8]
      exact sub_eq_zero.mp hz
    exact hαβ.ne' (hgi (right_mem_Icc.mpr hαβ.le) (left_mem_Icc.mpr hαβ.le) heq)
  · rw [rP]
    have h := hpar.2.symm.trans (hsign t i r s he het hrs)
    simpa only [ho, v, w, B] using h
end PoincareMT.aY.ash.aLA
end
section
open Set Metric Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ahm
open M74 M25.abJ
variable {A : l5.{u}} (B : ahm A)
  (d : Diffeomorph (𝓡 3) (𝓡 3) A.carrier aBi ∞)
theorem z5Z
    (D : aY1 (B.bpm d) (1 / 4))
    (Ψ : cZ → cZ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hleft : ∀ x ∈ ball 0 D.radius, Ψ (D.chart x) = x) (q : aZ) :
    ∃ (f : Qa ℝ ℝ) (k a ε : ℝ),
      0 < k ∧ 0 < a ∧ a < D.radial (1 / 2) ∧ 0 < ε ∧ ε < 1 / 16 ∧
      f.source = Ioo 0 (D.radial (1 / 2)) ∧ f.target = Ioi 0 ∧
      ContDiffOn ℝ ∞ f f.source ∧ ContDiffOn ℝ ∞ f.symm f.target ∧
      (∀ r ∈ Ioo (0 : ℝ) a, f r = k * r) ∧
      (∀ s ∈ Ioo (0 : ℝ) ε, f (B.bUF d D s) = 1 / s) := by
  let ρ := B.bUF d D
  let e := B.dW0 d D Ψ hΨ hleft q
  let R := D.radial (1 / 2)
  let a0 := ρ (1 / 16)
  have hρ0 : ρ 0 = R := B.myN d D
  have hm : StrictAntiOn ρ (Ioo (-1 / 8 : ℝ) (1 / 8)) :=
    B.j9K d D
  have ha0 : 0 < a0 := (B.frU d D (by norm_num)).1
  have j9A : a0 < R := by
    rw [← hρ0]
    exact hm (by norm_num) (by norm_num) (by norm_num)
  have b1x : R < ρ (-1 / 16) := by
    rw [← hρ0]
    exact hm (by norm_num) (by norm_num) (by norm_num)
  have hRt : R ∈ e.target := ⟨j9A, b1x⟩
  have hsub : Ioo a0 R ⊆ e.target := fun _ hr => ⟨hr.1, hr.2.trans b1x⟩
  have hσ : ContDiffOn ℝ ∞ e.symm (Ioo a0 R) :=
    (B.z5E d D Ψ hΨ hleft q).mono hsub
  have hpos : ∀ r ∈ Ioo a0 R, 0 < e.symm r := by
    intro r hr
    have hx : e.symm r ∈ Ioo (-1 / 16 : ℝ) (1 / 16) := e.map_target (hsub hr)
    by_contra h
    have hle := hm.antitoneOn
      (show e.symm r ∈ Ioo (-1 / 8 : ℝ) (1 / 8) by
        constructor <;> linarith [hx.1, hx.2])
      (by norm_num : (0 : ℝ) ∈ Ioo (-1 / 8 : ℝ) (1 / 8)) (le_of_not_gt h)
    change ρ 0 ≤ e (e.symm r) at hle
    rw [e.right_inv (hsub hr), hρ0] at hle
    exact (not_le_of_gt hr.2) hle
  have hder : ∀ r ∈ Ioo a0 R, deriv e.symm r < 0 := fun r hr =>
    B.z5F d D Ψ hΨ hleft q (hsub hr)
  have hzero : e.symm R = 0 := B.z5G d D Ψ hΨ hleft q
  let a := (2 * a0 + R) / 3
  let b := (a0 + 2 * R) / 3
  have ha : a0 < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hbR : b < R := by dsimp [b]; linarith
  obtain ⟨k, f, hk, hfs, hft, hff, hfi, myR, bpa⟩ :=
    z47 e.symm ha0 ha hab hbR hσ hpos hder
      (e.symm.continuousAt hRt) hzero
  have iKh : ContinuousAt ρ 0 :=
    (B.gPx d D Ψ hΨ hleft q (by norm_num)).continuousAt
  have z61 : ∀ᶠ s in 𝓝 (0 : ℝ), b < ρ s :=
    iKh.eventually (isOpen_Ioi.mem_nhds (hρ0.symm ▸ hbR))
  obtain ⟨δ, hδ, bxD⟩ := Metric.mem_nhds_iff.mp z61
  let ε := min δ (1 / 32 : ℝ)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  have au7 : ε < 1 / 16 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨f, k, a, ε, hk, ha0.trans ha, hab.trans hbR, hε, au7,
    hfs, hft, hff, hfi, myR, ?_⟩
  intro s hs
  have hsJ : s ∈ Ioo (-1 / 16 : ℝ) (1 / 16) :=
    ⟨by linarith [hs.1], hs.2.trans au7⟩
  have hsI : s ∈ Ioo (-1 / 8 : ℝ) (1 / 8) := by
    constructor <;> linarith [hsJ.1, hsJ.2]
  have hbs : b < ρ s := by
    apply bxD
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hs.1]
    exact hs.2.trans_le (min_le_left _ _)
  have hsR : ρ s < R := by
    rw [← hρ0]
    exact hm (by norm_num) hsI hs.1
  rw [bpa _ ⟨hbs, hsR⟩]
  change 1 / e.symm (e s) = 1 / s
  rw [e.left_inv hsJ]
end PoincareMT.ahm
end
