/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Analysis.Convex.Join
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Topology.Algebra.Group.Quotient
import PoincareCore.Part113
import PoincareCore.Part114
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => NormedSpace
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => EuclideanSpace
local notation:max "Qf" => IsCompact
local notation:max "Qg" => Continuous
local notation:max "Qh" => DiscreteTopology
local notation:max "Qi" => ChartedSpace
local notation:max "Qj" => DecidableEq
local notation:max "Qk" => ContinuousOn
local notation:max "Ql" => IsManifold
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*}
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem f8.ac2H
    {S : Set E} {T : Set F} {e : S ≃ₜ T} (he : e.f8)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hcv : Convex ℝ S) (hzero : (0 : E) ∈ interior S)
    {Q : Set E} {p a : E} (hpS : p ∈ S) (hpQ : p ∈ Q)
    {ρ : ℝ} (hρ : 1 < ρ) (hpa : p = ρ • a)
    (L : E →ₗ[ℝ] F)
    (aas : ∀ x : S, (x : E) ∈ convexJoin ℝ {0} Q → (e x : F) = L x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t • L a ∈ interior T := by
  have aLe : 0 < ρ := zero_lt_one.trans hρ
  let c : ℝ := t / ρ
  have hc0 : 0 ≤ c := div_nonneg ht.1 aLe.le
  have hc1 : c < 1 := (div_lt_one aLe).mpr (ht.2.trans_lt hρ)
  have aga : c • p ∈ interior S := by
    simpa only [smul_zero, zero_add] using
      hcv.combo_interior_self_mem_interior hzero hpS
        (sub_pos.mpr hc1) hc0 (sub_add_cancel 1 c)
  have dpp : c • p ∈ convexJoin ℝ {0} Q := by
    apply segment_subset_convexJoin (mem_singleton (0 : E)) hpQ
    exact ⟨1 - c, c, sub_nonneg.mpr hc1.le, hc0, sub_add_cancel 1 c, by simp⟩
  have hxval : c • p = t • a := by
    change (t / ρ) • p = t • a
    rw [hpa, smul_smul, div_mul_cancel₀ _ aLe.ne']
  have hmap : (e ⟨c • p, interior_subset aga⟩ : F) = t • L a :=
    (aas _ dpp).trans (by
      change L (c • p) = t • L a
      rw [hxval, map_smul])
  exact hmap ▸ he.mem_interior hdim aga
theorem f8.abHp
    {S : Set E} {T : Set ((ℝ × ℝ) × ℝ)} {e : S ≃ₜ T} (he : e.f8)
    (hdim : Module.finrank ℝ E = 3)
    (hcv : Convex ℝ S) (hzero : (0 : E) ∈ interior S)
    (Q : Bool → Set E) (p a : Bool → E)
    (hpS : ∀ j, p j ∈ S) (hpQ : ∀ j, p j ∈ Q j)
    (ρ : Bool → ℝ) (hρ : ∀ j, 1 < ρ j) (hpa : ∀ j, p j = ρ j • a j)
    (L : Bool → E ≃L[ℝ] ((ℝ × ℝ) × ℝ))
    (aas : ∀ j (x : S), (x : E) ∈ convexJoin ℝ {0} (Q j) →
      (e x : (ℝ × ℝ) × ℝ) = L j x)
    (σ : Bool → ℝ) (bKs : σ false < 0) (a6u : 0 < σ true)
    (hLa : ∀ j, L j (a j) = ((0, σ j), 0)) :
    ∀ s ∈ Icc (σ false) (σ true), ((0, s), 0) ∈ interior T := by
  have ci4 : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = 3 := by
    simp [Module.finrank_prod]
  have ahG (j : Bool) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ((0, t * σ j), 0) ∈ interior T := by
    have h := he.ac2H (hdim.trans ci4.symm)
      hcv hzero (hpS j) (hpQ j) (hρ j) (hpa j) (L j).toLinearMap (aas j) ht
    change t • L j (a j) ∈ interior T at h
    simpa only [hLa j, Prod.smul_mk, smul_eq_mul, mul_zero] using h
  intro s hs
  by_cases hs0 : s ≤ 0
  · have ht : s / σ false ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg_of_nonpos hs0 bKs.le, (div_le_one_of_neg bKs).mpr hs.1⟩
    simpa only [div_mul_cancel₀ s bKs.ne] using ahG false (s / σ false) ht
  · have ht : s / σ true ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (le_of_not_ge hs0) a6u.le, (div_le_one₀ a6u).mpr hs.2⟩
    simpa only [div_mul_cancel₀ s a6u.ne'] using ahG true (s / σ true) ht
end Homeomorph
namespace IsOpen
theorem ac2I
    {U : Set ((ℝ × ℝ) × ℝ)} (hU : IsOpen U) {a b : ℝ}
    (mJ : ∀ s ∈ Icc a b, ((0, s), 0) ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, δ ∈ Ioo 0 ε ∧ (Icc (-δ) δ ×ˢ Icc a b) ×ˢ Icc (-δ) δ ⊆ U := by
  let K : Set ((ℝ × ℝ) × ℝ) := (fun s : ℝ => ((0, s), 0)) '' Icc a b
  have hK : Qf K :=
    isCompact_Icc.image ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  have hKU : K ⊆ U := by
    rintro _ ⟨s, hs, rfl⟩
    exact mJ s hs
  obtain ⟨r, hr, hthick⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨δ, hδpos, aqC⟩ := exists_between (lt_min hε hr)
  have hδε : δ < ε := aqC.trans_le (min_le_left _ _)
  have hδr : δ < r := aqC.trans_le (min_le_right _ _)
  refine ⟨δ, ⟨hδpos, hδε⟩, ?_⟩
  intro x hx
  apply hthick
  apply Metric.mem_cthickening_of_dist_le x ((0, x.1.2), 0) r K
    ⟨x.1.2, hx.1.2, rfl⟩
  simp only [Prod.dist_eq, dist_self, dist_zero_right, Real.norm_eq_abs]
  exact max_le (max_le ((abs_le.mpr hx.1.1).trans hδr.le) hr.le)
    ((abs_le.mpr hx.2).trans hδr.le)
end IsOpen
end
section
open Set Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem LinearMap.i3q (L : E →ₗ[ℝ] ℝ)
    {s b : Set E} (hb : b ⊆ s) (hbne : b.Nonempty)
    (hL : ∀ x ∈ s, L x = 1) {y : E} (hy : y ∈ s)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    r • y ∈ s ∪ convexJoin ℝ {0} b ↔ r = 0 ∨ r = 1 ∨ y ∈ b := by
  constructor
  · rintro (hs | hs)
    · right
      left
      have h := hL (r • y) hs
      simpa only [map_smul, hL y hy, smul_eq_mul, mul_one] using h
    · obtain ⟨z, hz, t, _, hrt⟩ := (aTU b _).mp hs
      by_cases hr0 : r = 0
      · exact Or.inl hr0
      · have hrt' : r = t := by
          have h := congrArg L hrt
          simpa only [map_smul, hL y hy, hL z (hb hz), smul_eq_mul, mul_one] using h
        subst t
        exact Or.inr (Or.inr ((smul_right_injective E hr0 hrt).symm ▸ hz))
  · rintro (hr0 | hr1 | hyb)
    · right
      obtain ⟨z, hz⟩ := hbne
      exact (aTU b _).mpr
        ⟨z, hz, 0, ⟨le_rfl, zero_le_one⟩, by simp [hr0]⟩
    · left
      simpa only [hr1, one_smul] using hy
    · right
      exact (aTU b _).mpr ⟨y, hyb, r, hr, rfl⟩
namespace Set
variable [FiniteDimensional ℝ E]
theorem c8.ac0X {d q : Set E}
    (hd : c8 (ℝ × ℝ) d q) (L : E →ₗ[ℝ] ℝ)
    (hL : ∀ x ∈ d, L x = 1) :
    c8 ((ℝ × ℝ) × ℝ) (convexJoin ℝ {0} d)
      (d ∪ convexJoin ℝ {0} q) := by
  obtain ⟨e, he, heb⟩ := hd.buh cjD.fza
  have b5n : d.Nonempty := hd.sdiff_nonempty.mono sdiff_subset
  have a7I : q.Nonempty := by
    obtain ⟨z, hz⟩ := cjD.i36
    let w : cjD.top :=
      ⟨z, cjD.fza.1 hz⟩
    refine ⟨e.symm w, (heb (e.symm w)).mpr ?_⟩
    simpa only [e.apply_symm_apply] using hz
  let M := LinearMap.snd ℝ (ℝ × ℝ) ℝ
  have hM (z : ((ℝ × ℝ) × ℝ)) (hz : z ∈ cjD.top) : M z = 1 :=
    cjD.height_top z hz
  obtain ⟨H, hH, hHr⟩ := he.rDx b5n L M hL hM
  have hbd : d ∪ convexJoin ℝ {0} q ⊆ convexJoin ℝ {0} d := by
    apply union_subset
    · exact subset_convexJoin_right (singleton_nonempty (0 : E))
    · exact convexJoin_mono_right hd.1
  apply cjD.kcj.bnm hbd H hH
  intro x
  obtain ⟨y, hy, r, hr, hxy⟩ := (aTU d _).mp x.property
  have hval : (H x : (ℝ × ℝ) × ℝ) = r • (e ⟨y, hy⟩ : (ℝ × ℝ) × ℝ) := by
    have hx : x = ⟨r • y, (aTU d _).mpr ⟨y, hy, r, hr, rfl⟩⟩ :=
      Subtype.ext hxy
    rw [hx]
    exact hHr ⟨y, hy⟩ r hr
  rw [hval, hxy, L.i3q hd.1 a7I hL hy hr,
    M.i3q cjD.fza.1
      cjD.i36 hM (e ⟨y, hy⟩).property hr,
    heb ⟨y, hy⟩]
end Set
end
section
open Set Geometry
namespace Set
theorem abSB
    {X : Type*} [Qd X] {B s : Set X}
    (hB : IsClosed B) (hs : closure (interior s) = s) :
    interior (closure (B \ s)) = interior B \ s := by
  have hclosed : IsClosed s := hs ▸ isClosed_closure
  have hCB : closure (B \ s) ⊆ B := closure_minimal sdiff_subset hB
  have kO : closure (B \ s) ⊆ (interior s)ᶜ :=
    closure_minimal (fun _ hx hxi => hx.2 (interior_subset hxi))
      isOpen_interior.isClosed_compl
  have hinter := interior_mono kO
  rw [interior_compl, hs] at hinter
  apply Subset.antisymm
  · exact fun _ hx => ⟨interior_mono hCB hx, hinter hx⟩
  · exact interior_maximal
      (fun _ hx => subset_closure ⟨interior_subset hx.1, hx.2⟩)
      (isOpen_interior.sdiff hclosed)
variable {V E F : Type*} [Qa V] [Qc ℝ V]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem c8.abSA {s b : Set E} {z : F}
    (hs : c8 V (s ×ˢ {z}) (b ×ˢ {z})) :
    c8 V s b := by
  let a : E × F →ᴬ[ℝ] E := (ContinuousLinearMap.fst ℝ E F).toContinuousAffineMap
  have ha : InjOn a (s ×ˢ {z}) := by
    intro x hx y hy hxy
    exact Prod.ext hxy ((mem_singleton_iff.mp hx.2).trans
      (mem_singleton_iff.mp hy.2).symm)
  have hball := hs.affine_image a ha
  change c8 V (Prod.fst '' (s ×ˢ {z}))
    (Prod.fst '' (b ×ˢ {z})) at hball
  simpa only [fst_image_prod _ (singleton_nonempty z)] using hball
end Set
end
section
open Set Geometry
namespace Set
variable {V E : Type*} [Qa V] [Qc ℝ V]
  [FiniteDimensional ℝ V] [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.nkQ
    {s b t c : Set E} (hs : c8 V s b)
    (ht : c8 V t c) (hst : s ⊆ t)
    {x : E} (hxb : x ∈ b) (hxc : x ∉ c) : x ∈ closure (t \ s) := by
  have hxt : x ∈ t := hst (hs.1 hxb)
  obtain ⟨_, C, hC, _, _, e, he, heb⟩ := ht
  have bjN := he
  obtain ⟨f, hf, aeh⟩ := bjN
  obtain ⟨g, hg, ag6⟩ := he.symm
  have aEP (z : E) (hz : z ∈ t) : f z ∈ C :=
    aeh ⟨z, hz⟩ ▸ (e ⟨z, hz⟩).property
  have hinj : InjOn f t := by
    intro z hz w hw hzw
    exact congrArg Subtype.val (e.injective (Subtype.ext
      ((aeh ⟨z, hz⟩).trans (hzw.trans (aeh ⟨w, hw⟩).symm))))
  have aQG (y : V) (hy : y ∈ C) : g y ∈ t :=
    ag6 ⟨y, hy⟩ ▸ (e.symm ⟨y, hy⟩).property
  have hfg (y : V) (hy : y ∈ C) : f (g y) = y := by
    rw [← ag6 ⟨y, hy⟩, ← aeh (e.symm ⟨y, hy⟩), e.apply_symm_apply]
  have hgf (z : E) (hz : z ∈ t) : g (f z) = z := by
    rw [← aeh ⟨z, hz⟩, ← ag6 (e ⟨z, hz⟩), e.symm_apply_apply]
  have cQ := hs.aqT hf hst hinj
  have ag8 : f x ∈ frontier (f '' s) := by
    rw [cQ.aGR rfl]
    exact mem_image_of_mem f hxb
  have aga : f x ∈ interior C := by
    by_contra hn
    have qE0 : f x ∈ frontier C := ⟨subset_closure (aEP x hxt), hn⟩
    exact hxc ((heb ⟨x, hxt⟩).mpr (by rwa [aeh]))
  have e0O : f x ∈ closure (f '' s)ᶜ := by
    rw [closure_compl]
    exact ag8.2
  have an3 : f x ∈ closure (C \ f '' s) :=
    closure_mono (inter_subset_inter_left _ interior_subset)
      (isOpen_interior.inter_closure ⟨aga, e0O⟩)
  have hmap : MapsTo g (C \ f '' s) (t \ s) := by
    intro y hy
    refine ⟨aQG y hy.1, ?_⟩
    intro hys
    exact hy.2 ⟨g y, hys, hfg y hy.1⟩
  have afe : Qk g (closure (C \ f '' s)) :=
    hg.continuousOn.mono (closure_minimal sdiff_subset hC.isClosed)
  have akj := hmap.closure_of_continuousOn afe an3
  rwa [hgf x hxt] at akj
theorem c8.fus
    {s b c : Set E} (hb : c8 V s b)
    (hc : c8 V s c) : b = c := by
  apply Subset.antisymm
  · intro x hx
    by_contra hn
    have h := hb.nkQ hc Subset.rfl hx hn
    simp only [sdiff_self, closure_empty, mem_empty_iff_false] at h
  · intro x hx
    by_contra hn
    have h := hc.nkQ hb Subset.rfl hx hn
    simp only [sdiff_self, closure_empty, mem_empty_iff_false] at h
end Set
end
section
open Set Geometry
namespace Set
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
  [FiniteDimensional ℝ F]
theorem c8.abRt {a b d q : Set E}
    (hd : c8 F d q) (ha : c8 F a b)
    (had : a ⊆ d \ q) :
    interior ((Subtype.val : d → E) ⁻¹' a) = (Subtype.val : d → E) ⁻¹' (a \ b) := by
  obtain ⟨_, C, _, _, _, e, he, heb⟩ := hd
  obtain ⟨f, hf, hef⟩ := he
  have has : a ⊆ d := had.trans sdiff_subset
  have hfinj : InjOn f d := by
    intro x hx y hy hxy
    have h : e ⟨x, hx⟩ = e ⟨y, hy⟩ :=
      Subtype.ext ((hef ⟨x, hx⟩).trans (hxy.trans (hef ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (e.injective h)
  have hfa : c8 F (f '' a) (f '' b) :=
    ha.aqT hf has hfinj
  have lU : f '' a ⊆ interior C := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra hnot
    have cW : (e ⟨x, has hx⟩ : F) ∈ frontier C := by
      refine ⟨subset_closure (e ⟨x, has hx⟩).property, ?_⟩
      rwa [hef]
    exact (had hx).2 ((heb ⟨x, has hx⟩).mpr cW)
  have hpre (s : Set E) (hs : s ⊆ d) :
      (Subtype.val : d → E) ⁻¹' s =
        e ⁻¹' ((Subtype.val : C → F) ⁻¹' (f '' s)) := by
    ext x
    constructor
    · intro hx
      exact ⟨x, hx, (hef x).symm⟩
    · rintro ⟨y, hy, hyx⟩
      have heq : y = (x : E) := hfinj (hs hy) x.property (hyx.trans (hef x))
      change (x : E) ∈ s
      exact heq ▸ hy
  calc
    interior ((Subtype.val : d → E) ⁻¹' a) =
        e ⁻¹' ((Subtype.val : C → F) ⁻¹' interior (f '' a)) := by
      rw [hpre a has, ← e.preimage_interior,
        niZ lU]
    _ = e ⁻¹' ((Subtype.val : C → F) ⁻¹' (f '' (a \ b))) := by
      rw [hfa.aYn rfl, (hfinj.mono has).image_sdiff_subset ha.1]
    _ = (Subtype.val : d → E) ⁻¹' (a \ b) :=
      (hpre (a \ b) (sdiff_subset.trans has)).symm
end Set
end
section
open Set Geometry alF
namespace Geometry
theorem ac5b
    {f : (ℝ × ℝ) → (ℝ × ℝ)} {r : ℝ} (hr : 0 < r)
    (hf : Qk f (base r))
    (hopen : IsOpen (f '' (Ioo (-r) r ×ˢ Ioo (-r) r)))
    {D : Set (ℝ × ℝ)} (hD : IsClosed D) (hreg : closure (interior D) = D)
    (cW : ∀ x ∈ base r, f x ∈ frontier D ↔ x.2 = 0) :
    D ∩ (f '' base r) = f '' (Icc (-r) r ×ˢ Icc (-r) 0) ∨
      D ∩ (f '' base r) = f '' (Icc (-r) r ×ˢ Icc 0 r) := by
  let U₀ : Set (ℝ × ℝ) := Ioo (-r) r ×ˢ Ioo (-r) r
  let L₀ : Set (ℝ × ℝ) := Ioo (-r) r ×ˢ Ioo (-r) 0
  let R₀ : Set (ℝ × ℝ) := Ioo (-r) r ×ˢ Ioo 0 r
  let LC : Set (ℝ × ℝ) := Icc (-r) r ×ˢ Icc (-r) 0
  let RC : Set (ℝ × ℝ) := Icc (-r) r ×ˢ Icc 0 r
  have hLC : LC ⊆ base r := fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.trans hr.le⟩
  have hRC : RC ⊆ base r :=
    fun _ hx => ⟨hx.1, (neg_nonpos.mpr hr.le).trans hx.2.1, hx.2.2⟩
  have hU₀ : U₀ ⊆ base r := fun _ hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩,
    hx.2.1.le, hx.2.2.le⟩
  have hL₀ : L₀ ⊆ LC := fun _ hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩,
    hx.2.1.le, hx.2.2.le⟩
  have hR₀ : R₀ ⊆ RC := fun _ hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩,
    hx.2.1.le, hx.2.2.le⟩
  have rOh : closure L₀ = LC := by
    exact (closure_prod_eq).trans (by rw [closure_Ioo (by linarith : -r ≠ r),
      closure_Ioo (neg_ne_zero.mpr hr.ne')])
  have rOi : closure R₀ = RC := by
    exact (closure_prod_eq).trans (by rw [closure_Ioo (by linarith : -r ≠ r),
      closure_Ioo hr.ne])
  have nfw : IsClosed (f '' LC) :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hf.mono hLC)).isClosed
  have nfx : IsClosed (f '' RC) :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hf.mono hRC)).isClosed
  have dXg : closure (f '' L₀) = f '' LC := by
    apply Subset.antisymm (closure_minimal (image_mono hL₀) nfw)
    rw [← rOh]
    exact (hf.mono (rOh.subset.trans hLC)).image_closure
  have cU6 : closure (f '' R₀) = f '' RC := by
    apply Subset.antisymm (closure_minimal (image_mono hR₀) nfx)
    rw [← rOi]
    exact (hf.mono (rOi.subset.trans hRC)).image_closure
  have hL : IsPreconnected (f '' L₀) :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image f (hf.mono (hL₀.trans hLC))
  have hR : IsPreconnected (f '' R₀) :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image f (hf.mono (hR₀.trans hRC))
  have hcover : (f '' U₀) \ frontier D = (f '' L₀) ∪ (f '' R₀) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hxD⟩
      have hx0 : x.2 ≠ 0 := fun h => hxD ((cW x (hU₀ hx)).mpr h)
      rcases lt_or_gt_of_ne hx0 with hn | hp
      · exact Or.inl ⟨x, ⟨hx.1, hx.2.1, hn⟩, rfl⟩
      · exact Or.inr ⟨x, ⟨hx.1, hp, hx.2.2⟩, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · refine ⟨⟨x, ⟨hx.1, hx.2.1, hx.2.2.trans hr⟩, rfl⟩, ?_⟩
        exact fun h => hx.2.2.ne ((cW x (hLC (hL₀ hx))).mp h)
      · refine ⟨⟨x, ⟨hx.1, (neg_lt_zero.mpr hr).trans hx.2.1, hx.2.2⟩, rfl⟩, ?_⟩
        exact fun h => hx.2.1.ne' ((cW x (hRC (hR₀ hx))).mp h)
  have aO7 : (0 : ℝ × ℝ) ∈ U₀ := by
    exact ⟨⟨neg_lt_zero.mpr hr, hr⟩, neg_lt_zero.mpr hr, hr⟩
  have c9z : f 0 ∈ frontier D := (cW 0 (hU₀ aO7)).mpr rfl
  have hunion : LC ∪ RC = base r := by
    change (Icc (-r) r ×ˢ Icc (-r) 0) ∪ (Icc (-r) r ×ˢ Icc 0 r) = base r
    rw [← prod_union, Icc_union_Icc_eq_Icc (neg_nonpos.mpr hr.le) hr.le]
    rfl
  have himage : closure (f '' L₀) ∪ closure (f '' R₀) = f '' base r := by
    rw [dXg, cU6, ← image_union, hunion]
  have hRL : closure (f '' R₀) ∩ frontier D ⊆ closure (f '' L₀) := by
    rw [cU6, dXg]
    rintro y ⟨⟨x, hx, rfl⟩, hxD⟩
    have hx0 := (cW x (hRC hx)).mp hxD
    refine ⟨x, ⟨hx.1, ?_, hx0.le⟩, rfl⟩
    simpa only [hx0] using neg_nonpos.mpr hr.le
  have hLR : closure (f '' L₀) ∩ frontier D ⊆ closure (f '' R₀) := by
    rw [dXg, cU6]
    rintro y ⟨⟨x, hx, rfl⟩, hxD⟩
    have hx0 := (cW x (hLC hx)).mp hxD
    refine ⟨x, ⟨hx.1, hx0.ge, ?_⟩, rfl⟩
    simpa only [hx0] using hr.le
  rcases hD.kdL hreg c9z hopen
      (mem_image_of_mem f aO7) hL hR hcover with h | h
  · have akj := hD.rOg h.1 h.2 hRL
    rw [himage, dXg] at akj
    exact Or.inl akj
  · have akj := hD.rOg h.1 h.2 hLR
    rw [union_comm (closure (f '' R₀)), himage, cU6] at akj
    exact Or.inr akj
theorem fF.ac1K
    {f : (ℝ × ℝ) → (ℝ × ℝ)} {r : ℝ} (hr : 0 < r)
    (hf : fF f (base r)) (hinj : InjOn f (base r))
    {D : Set (ℝ × ℝ)} (hD : IsClosed D) (hreg : closure (interior D) = D)
    (cW : ∀ x ∈ base r, f x ∈ frontier D ↔ x.2 = 0) :
    D ∩ (f '' base r) = f '' (Icc (-r) r ×ˢ Icc (-r) 0) ∨
      D ∩ (f '' base r) = f '' (Icc (-r) r ×ˢ Icc 0 r) := by
  obtain ⟨e, he, hef⟩ := hf.akI hinj
  have hint : interior (base r) = Ioo (-r) r ×ˢ Ioo (-r) r := by
    rw [base, interior_prod_eq, interior_Icc]
  have himage : f '' interior (base r) = interior (f '' base r) := by
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      exact hf.ciM rfl hinj hx
    · intro y hy
      let x := e.symm ⟨y, interior_subset hy⟩
      have hex : (e x : ℝ × ℝ) = y := congrArg Subtype.val (e.apply_symm_apply _)
      have hx : (x : ℝ × ℝ) ∈ interior (base r) :=
        (he.mem_interior_iff rfl x).mp (hex.symm ▸ hy)
      exact ⟨x, hx, (hef x).symm.trans hex⟩
  apply ac5b hr hf.continuousOn ?_ hD hreg cW
  rw [← hint, himage]
  exact isOpen_interior
end Geometry
end
section
open Set Geometry alF
namespace alF
noncomputable def nmH (σ : ℝ) (hσ : σ ≠ 0) :
    ((ℝ × ℝ) × ℝ) ≃L[ℝ] ((ℝ × ℝ) × ℝ) :=
  (((LinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).trans
    (((LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.prodComm ℝ ℝ ℝ)).trans
      (LinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm)).trans
    (((LinearEquiv.refl ℝ ℝ).prodCongr
      (LinearEquiv.smulOfNeZero ℝ ℝ σ hσ)).prodCongr
        (LinearEquiv.refl ℝ ℝ))).toContinuousLinearEquiv
theorem ac4I (σ : ℝ) (hσ : σ ≠ 0) (x : (ℝ × ℝ) × ℝ) :
    nmH σ hσ x = ((x.1.1, σ * x.2), x.1.2) := rfl
end alF
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem acVW
    {C S : Set E} (H : Finset (E →ₗ[ℝ] ℝ))
    (hC : C = {x | ∀ A ∈ H, A x ≤ 1})
    (e : E ≃L[ℝ] ((ℝ × ℝ) × ℝ)) (A : E →ₗ[ℝ] ℝ)
    (ju : ∀ x : E, (e x).1.1 = A x)
    {p : E} (hp : p ∈ frontier C) {σ : ℝ} (hσ : σ ≠ 0)
    (hep : e p = ((0, σ), 0))
    {U : Set E} (hU : IsOpen U) (hpU : p ∈ U)
    (hS : ∀ x ∈ U, x ∈ S ↔ (e x).2 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : (ℝ × ℝ) → ℝ) (ψ : (ℝ × ℝ) → E) (V : Set E) (r : ℝ),
      Qg f ∧ f 0 = 1 ∧ Qg ψ ∧ Function.Injective ψ ∧
      ψ 0 = p ∧ IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ r ∈ Ioo 0 ε ∧
      fF ψ (base r) ∧ ψ '' base r ⊆ frontier C ∩ V ∧
      (∀ x, e (ψ x) = ((x.1, σ * f x), x.2)) ∧
      (∀ x, A (ψ x) = x.1) ∧
      (∀ x ∈ base r, ψ x ∈ S ↔ x.2 = 0) ∧
      c8 (ℝ × ℝ) (ψ '' base r) (ψ '' bgk r) ∧
      (∀ T ⊆ base r,
        (frontier C ∩ V) ∩ (fun x => ((e x).1.1, (e x).2)) ⁻¹' T = ψ '' T) ∧
      ∃ O : Set E, IsOpen O ∧ p ∈ O ∧ frontier C ∩ O ⊆ ψ '' base r := by
  classical
  let L := (nmH σ hσ).trans e.symm
  have nmI (q : (ℝ × ℝ) × ℝ) : e (L q) = ((q.1.1, σ * q.2), q.1.2) := by
    change e (e.symm (nmH σ hσ q)) = _
    rw [e.apply_symm_apply, ac4I]
  have i47 : L ((0 : ℝ × ℝ), (1 : ℝ)) = p := by
    apply e.injective
    rw [nmI, hep]
    change ((0, σ * 1), 0) = ((0, σ), 0)
    rw [mul_one]
  have aAx (q : (ℝ × ℝ) × ℝ) :
      ((e (L q)).1.1, (e (L q)).2) = q.1 := by
    rw [nmI]
  let G := H.image fun B => B.comp L.toLinearMap
  have hbody : L ⁻¹' C = {q | ∀ B ∈ G, B q ≤ 1} := by
    ext q
    rw [hC]
    change (∀ B ∈ H, B (L q) ≤ 1) ↔ ∀ B ∈ G, B q ≤ 1
    constructor
    · intro h B hB
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hB
      exact h D hD
    · intro h B hB
      exact h (B.comp L.toLinearMap) (Finset.mem_image.mpr ⟨B, hB, rfl⟩)
  have gJQ : frontier {q | ∀ B ∈ G, B q ≤ 1} = L ⁻¹' frontier C := by
    rw [← hbody]
    exact (L.toHomeomorph.preimage_frontier C).symm
  have hpG : ((0 : ℝ × ℝ), (1 : ℝ)) ∈ frontier {q | ∀ B ∈ G, B q ≤ 1} := by
    rw [gJQ]
    change L ((0 : ℝ × ℝ), (1 : ℝ)) ∈ frontier C
    rw [i47]
    exact hp
  have hG := nl9 G hpG
  have hpLU : ((0 : ℝ × ℝ), (1 : ℝ)) ∈ L ⁻¹' U := by
    change L ((0 : ℝ × ℝ), (1 : ℝ)) ∈ U
    rw [i47]
    exact hpU
  obtain ⟨f, V₀, r, hf, hf0, hV₀, hpV₀, kHp, hr, asx, ac4L, _,
    adD, ⟨O₀, hO₀, hpO₀, gQN⟩, _⟩ :=
    acPS G hG.1 hG.2
      (hU.preimage L.continuous) hpLU hε
  let ψ : (ℝ × ℝ) → E := fun x => L (x, f x)
  let V := L '' V₀
  have nmJ (x : ℝ × ℝ) : e (ψ x) = ((x.1, σ * f x), x.2) :=
    nmI (x, f x)
  have nmK (x : ℝ × ℝ) : ((e (ψ x)).1.1, (e (ψ x)).2) = x :=
    aAx (x, f x)
  have hψi : Function.Injective ψ := by
    intro x y hxy
    exact (nmK x).symm.trans
      ((congrArg (fun z : E => ((e z).1.1, (e z).2)) hxy).trans (nmK y))
  have hψ0 : ψ 0 = p := by
    change L (0, f 0) = p
    rw [hf0, i47]
  have hV : IsOpen V := L.toHomeomorph.isOpenMap V₀ hV₀
  have hpV : p ∈ V := ⟨((0 : ℝ × ℝ), (1 : ℝ)), hpV₀, i47⟩
  have hVU : V ⊆ U := by
    rintro _ ⟨q, hq, rfl⟩
    exact kHp hq
  have i4M : fF ψ (base r) :=
    asx.graph.postcomp L.toContinuousLinearMap.toContinuousAffineMap
  have gfx : ψ '' base r ⊆ frontier C ∩ V := by
    rintro _ ⟨x, hx, rfl⟩
    have bTk : (x, f x) ∈ (fun y => (y, f y)) '' base r := ⟨x, hx, rfl⟩
    have ag8 := (adD (base r) Subset.rfl).symm.subset bTk
    exact ⟨gJQ.subset ag8.1.1, ⟨(x, f x), ac4L bTk, rfl⟩⟩
  refine ⟨f, ψ, V, r, hf, hf0, L.continuous.comp (continuous_id.prodMk hf),
    hψi, hψ0, hV, hpV, hVU, hr, i4M, gfx, nmJ, ?_, ?_,
    (b22 hr.1).image i4M hψi.injOn, ?_, ?_⟩
  · intro x
    exact (ju (ψ x)).symm.trans
      (congrArg (fun q : (ℝ × ℝ) × ℝ => q.1.1) (nmJ x))
  · intro x hx
    have hxU := hVU (gfx ⟨x, hx, rfl⟩).2
    rw [hS (ψ x) hxU, nmJ]
  · intro T hT
    apply Subset.antisymm
    · rintro x ⟨⟨hxC, ⟨q, hqV, rfl⟩⟩, hxT⟩
      have hqF := gJQ.symm.subset hxC
      have hqT : q.1 ∈ T := by
        change ((e (L q)).1.1, (e (L q)).2) ∈ T at hxT
        rwa [aAx] at hxT
      obtain ⟨y, hy, hyq⟩ := (adD T hT).subset ⟨⟨hqF, hqV⟩, hqT⟩
      exact ⟨y, hy, congrArg L hyq⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨gfx ⟨x, hT hx, rfl⟩, ?_⟩
      change ((e (ψ x)).1.1, (e (ψ x)).2) ∈ T
      rwa [nmK]
  · refine ⟨L '' O₀, L.toHomeomorph.isOpenMap O₀ hO₀,
      ⟨((0 : ℝ × ℝ), (1 : ℝ)), hpO₀, i47⟩, ?_⟩
    rintro x ⟨hxC, ⟨q, hqO, rfl⟩⟩
    obtain ⟨y, hy, hyq⟩ := gQN ⟨gJQ.symm.subset hxC, hqO⟩
    exact ⟨y, hy, congrArg L hyq⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace OpenPartialHomeomorph
theorem dfX
    {M E ι : Type*} [Qd M] [T2Space M] [LocallyCompactSpace M]
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (e : ι → Qb M E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {A W : Set M} (hA : Qf A) (hW : IsOpen W) (hAW : A ⊆ W) :
    ∃ K : Set M, Qf K ∧ A ⊆ interior K ∧ K ⊆ W ∧
      ∀ x ∈ frontier K,
        ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (H : Qb M E),
          ell.contLinear v = 1 ∧ x ∈ H.source ∧ ell (H x) = 0 ∧
          (∀ i, (e i).symm.trans H ∈ jz E) ∧
          ∀ y ∈ H.source, y ∈ K ↔ 0 ≤ ell (H y) := by
  obtain ⟨w, C, V, hC, hCW, _, hAV, hw, _, cl4, ara, blT⟩ :=
    gUe e lV hcover hA hW hAW
  obtain ⟨t, ht, hK, abp⟩ := rJB
    e lV hcover hw blT hC ara
    (a := (1 / 3 : ℝ)) (b := (2 / 3 : ℝ)) (by norm_num) (by norm_num)
  have ht0 : 0 < t := lt_trans (by norm_num) ht.1
  have ht1 : t < 1 := lt_trans ht.2 (by norm_num)
  have lP := acRc hw hC hCW ara
    (cl4.mono hAV) ht0 ht1
  let K : Set M := {x | t ≤ w x}
  have hclosed : IsClosed K := isClosed_le continuous_const hw
  refine ⟨K, hK, lP.2.1, lP.2.2, ?_⟩
  intro x hx
  have hxt : w x = t := by
    have htx : t ≤ w x := hclosed.closure_subset hx.1
    apply le_antisymm _ htx
    apply le_of_not_gt
    intro hstrict
    have hopen : IsOpen {y | t < w y} := isOpen_lt continuous_const hw
    have hsub : {y | t < w y} ⊆ K := fun y hy => (show t < w y from hy).le
    have aJB : x ∈ interior K := interior_mono hsub
      (hopen.interior_eq.symm ▸ (show x ∈ {y | t < w y} from hstrict))
    exact hx.2 aJB
  obtain ⟨ell, v, H, hell, hxH, apQ, ju⟩ := abp x hxt
  let a0C := ell - ContinuousAffineMap.const ℝ E t
  refine ⟨a0C, v, H, ?_, hxH, ?_, apQ, ?_⟩
  · simpa only [a0C, ContinuousAffineMap.sub_contLinear,
      ContinuousAffineMap.const_contLinear, sub_zero] using hell
  · change ell (H x) - t = 0
    rw [ju x hxH, hxt, sub_self]
  · intro y hy
    change t ≤ w y ↔ 0 ≤ ell (H y) - t
    rw [ju y hy]
    exact sub_nonneg.symm
end OpenPartialHomeomorph
end
section
open Set Geometry
namespace OpenPartialHomeomorph
variable {M E ι : Type*} [Qd M] [T2Space M]
  [LocallyCompactSpace M] [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem dgH
    (e : ι → Qb M E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {A W : Set M} (hA : Qf A) (hW : IsOpen W) (hAW : A ⊆ W) :
    ∃ (s : Finset A) (F : M → (s → ℝ × E)) (C : Set M)
      (K : SimplicialComplex ℝ (s → ℝ × E)) (H : C ≃ₜ K.space),
      Qf C ∧ A ⊆ interior C ∧ C ⊆ W ∧ K.faces.Finite ∧
      Qg F ∧ (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      (∀ x : C, (H x : s → ℝ × E) = F x) ∧
      ∀ x ∈ C, ∃ (i : ι) (V : Set M) (a : (s → ℝ × E) →ᴬ[ℝ] E),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ F) (e i) V := by
  classical
  obtain ⟨s, c, Q, F, _, hQe, hAQ, hFc, akw, r8, hsep⟩ :=
    mY0 e lV hcover hA hW hAW
  let V : Set M := ⋃ i, interior (Q i)
  have hV : IsOpen V := isOpen_iUnion (fun _ => isOpen_interior)
  have hVQ : V ⊆ ⋃ i, Q i := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, interior_subset hxi⟩
  have hVW : V ⊆ W := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hVQ hx)
    exact (hQe i hxi).2
  have hinj : InjOn F V := fun x hx _ _ hxy => hsep x (hVQ hx) _ hxy
  obtain ⟨C, K, H, hC, hAC, hCV, hK, _, hHF⟩ :=
    mY1 e F hFc hcover akw hA hV hAQ hinj
  refine ⟨s, F, C, K, H, hC, hAC, hCV.trans hVW, hK, hFc, akw, hHF, ?_⟩
  intro x hx
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hCV hx)
  let a : (s → ℝ × E) →ᴬ[ℝ] E :=
    ((ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.proj i)).toContinuousAffineMap
  refine ⟨c i, interior (Q i), a, isOpen_interior, hxi,
    fun y hy => (hQe i (interior_subset hy)).1, ?_⟩
  intro y hy
  exact congrArg Prod.snd (r8 i (interior_subset hy))
end OpenPartialHomeomorph
end
section
open Set
namespace Homeomorph
variable {X : Type*} [Qd X]
theorem qYf
    {α β : ℝ} (hαβ : α ≤ β) {T S : Set X}
    (G : (Icc (0 : ℝ) 1 ×ˢ Icc α β : Set (ℝ × ℝ)) ≃ₜ T)
    (d : Icc α β ≃ₜ S) (hST : S ⊆ T) (A : X → ℝ)
    (hG : ∀ p, A (G p) = (p : ℝ × ℝ).2)
    (hd : ∀ t, A (d t) = (t : ℝ))
    (kH : ∀ t,
      (G.symm ⟨d t, hST (d t).property⟩ : ℝ × ℝ).1 = 0 ∨
      (G.symm ⟨d t, hST (d t).property⟩ : ℝ × ℝ).1 = 1) :
    ∃ k : Icc (0 : ℝ) 1, ((k : ℝ) = 0 ∨ (k : ℝ) = 1) ∧
      ∀ t : Icc α β,
        (G ⟨(k, t), ⟨k.property, t.property⟩⟩ : X) = d t := by
  let : PreconnectedSpace (Icc α β) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let f : Icc α β → ℝ := fun t =>
    (G.symm ⟨d t, hST (d t).property⟩ : ℝ × ℝ).1
  have hf : Qg f :=
    continuous_fst.comp (continuous_subtype_val.comp
      (G.symm.continuous.comp
        ((continuous_subtype_val.comp d.continuous).subtype_mk _)))
  have hmaps : MapsTo f univ ({0, 1} : Set ℝ) := fun t _ => kH t
  let a : Icc α β := ⟨α, le_rfl, hαβ⟩
  let p₀ := G.symm ⟨d a, hST (d a).property⟩
  let k : Icc (0 : ℝ) 1 := ⟨(p₀ : ℝ × ℝ).1, p₀.property.1⟩
  have hconst (t : Icc α β) : f t = f a :=
    isPreconnected_univ.constant_of_mapsTo (Set.toFinite ({0, 1} : Set ℝ)).isDiscrete
      hf.continuousOn hmaps (mem_univ t) (mem_univ a)
  refine ⟨k, kH a, ?_⟩
  intro t
  let p := G.symm ⟨d t, hST (d t).property⟩
  have hp : (G p : X) = d t := congrArg Subtype.val (G.apply_symm_apply _)
  have aVM : (p : ℝ × ℝ).2 = (t : ℝ) :=
    (hG p).symm.trans ((congrArg A hp).trans (hd t))
  have heq : p = ⟨(k, t), ⟨k.property, t.property⟩⟩ :=
    Subtype.ext (Prod.ext (hconst t) aVM)
  rwa [heq] at hp
end Homeomorph
namespace Homeomorph
variable {E ι : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem f8.aaUK
    {α β : ℝ} (hαβ : α < β) {T : Set E}
    {G : (Icc (0 : ℝ) 1 ×ˢ Icc α β : Set (ℝ × ℝ)) ≃ₜ T}
    (hG : G.f8) (A : E → ℝ)
    (ju : ∀ p, A (G p) = (p : ℝ × ℝ).2)
    (S : ι → Set E)
    (hover : ∀ i, (T ∩ S i).Nonempty →
      ∃ d : Icc α β ≃ₜ (T ∩ S i : Set E), ∀ t, A (d t) = (t : ℝ))
    (fq : ∀ i p, (G p : E) ∈ S i →
      (p : ℝ × ℝ).1 = 0 ∨ (p : ℝ × ℝ).1 = 1) :
    ∃ C : ((T ∩ {x | A x = α}) ×ˢ Icc α β : Set (E × ℝ)) ≃ₜ T,
      C.f8 ∧ (∀ p, A (C p) = (p : E × ℝ).2) ∧
      (∀ (x : E) (hx : x ∈ T ∩ {x | A x = α}),
        (C ⟨(x, α), ⟨hx, ⟨le_rfl, hαβ.le⟩⟩⟩ : E) = x) ∧
      ∀ i (p : ((T ∩ {x | A x = α}) ×ˢ Icc α β : Set (E × ℝ))),
        (C p : E) ∈ S i ↔ (p : E × ℝ).1 ∈ S i := by
  classical
  let J := {i : ι // (T ∩ S i).Nonempty}
  have hex (j : J) : ∃ d : Icc α β ≃ₜ (T ∩ S j.val : Set E),
      ∀ t, A (d t) = (t : ℝ) := hover j.val j.property
  choose d hd using hex
  have kH (j : J) : ∃ k : Icc (0 : ℝ) 1,
      ((k : ℝ) = 0 ∨ (k : ℝ) = 1) ∧ ∀ t : Icc α β,
        (G ⟨(k, t), ⟨k.property, t.property⟩⟩ : E) = d j t := by
    apply qYf hαβ.le G (d j)
      inter_subset_left A ju (hd j)
    intro t
    apply fq j.val
    simpa only [G.apply_symm_apply] using (d j t).property.2
  choose k _ hk using kH
  obtain ⟨C, hC, hCA, hbase, hmem⟩ :=
    hG.acTa
      hαβ A ju (fun j : J => T ∩ S j.val) k d hk
  refine ⟨C, hC, hCA, hbase, ?_⟩
  intro i p
  constructor
  · intro hp
    let j : J := ⟨i, ⟨C p, (C p).property, hp⟩⟩
    exact ((hmem j p).mp ⟨(C p).property, hp⟩).2
  · intro hp
    let j : J := ⟨i, ⟨(p : E × ℝ).1, p.property.1.1, hp⟩⟩
    exact ((hmem j p).mpr ⟨p.property.1.1, hp⟩).2
end Homeomorph
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qj E]
theorem qQh
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    (hdegree : ∀ v, (J.lJ.pZ.neighborSet v).ncard ≤ 2)
    (C : J.lJ.pZ.ConnectedComponent)
    (aSm : ∃ v : C, (J.lJ.pZ.neighborSet v.val).ncard = 1) :
    ∃ (n : ℕ) (e : Fin (n + 2) ≃ C),
      C.toSimpleGraph.akK (fun v => (v.val : E)) =
        Polygon.auJ (fun i => ((e i).val : E)) ∧
      c8 ℝ (C.toSimpleGraph.akK (fun v => (v.val : E)))
        {((e 0).val : E), ((e (Fin.last (n + 1))).val : E)} ∧
      (Subtype.val '' {v : J.vertices | v ∈ C.supp ∧
        (J.lJ.pZ.neighborSet v).ncard = 1}) =
        {((e 0).val : E), ((e (Fin.last (n + 1))).val : E)} ∧
      ∀ v w : C, C.toSimpleGraph.Adj v w ↔ ∃ i : Fin (n + 1),
        (e i.castSucc = v ∧ e i.succ = w) ∨
        (e i.castSucc = w ∧ e i.succ = v) := by
  classical
  let : Finite J.vertices := (J.asy hJ).to_subtype
  let G := J.lJ.pZ
  obtain ⟨a, ha⟩ := aSm
  obtain ⟨n, e, _, he, rP⟩ :=
    C.toSimpleGraph.qQi C.connected_toSimpleGraph
      (fun v => (C.co0 G v).le.trans (hdegree v.val))
      ((C.co0 G a).trans ha)
  let p : C → E := fun v => (v.val : E)
  have hpi : Function.Injective p := Subtype.val_injective.comp Subtype.val_injective
  have hadj (i : Fin (n + 1)) : C.toSimpleGraph.Adj (e i.castSucc) (e i.succ) :=
    (he _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  have hinter (i j : Fin (n + 1)) :
      segment ℝ (p (e i.castSucc)) (p (e i.succ)) ∩
          segment ℝ (p (e j.castSucc)) (p (e j.succ)) ⊆
        convexHull ℝ (({p (e i.castSucc), p (e i.succ)} : Set E) ∩
          {p (e j.castSucc), p (e j.succ)}) :=
    J.ftf (hadj i) (hadj j)
  have o7 := C.toSimpleGraph.qQj p e he
  have hball := Set.ftg (p ∘ e) (hpi.comp e.injective) hinter
  have bkM : c8 ℝ (C.toSimpleGraph.akK p)
      {p (e 0), p (e (Fin.last (n + 1)))} := by
    rw [o7]
    exact hball
  refine ⟨n, e, o7, bkM, ?_, he⟩
  ext x
  constructor
  · rintro ⟨v, ⟨hvC, hv⟩, rfl⟩
    have h := (rP ⟨v, hvC⟩).mp ((C.co0 G ⟨v, hvC⟩).trans hv)
    rcases h with h | h
    · exact Or.inl (congrArg (fun z : C => (z.val : E)) h)
    · exact Or.inr (congrArg (fun z : C => (z.val : E)) h)
  · rintro (hx | hx)
    · refine ⟨(e 0).val, ⟨(e 0).property, ?_⟩, hx.symm⟩
      exact (C.co0 G (e 0)).symm.trans
        ((rP (e 0)).mpr (Or.inl rfl))
    · refine ⟨(e (Fin.last (n + 1))).val, ⟨(e (Fin.last (n + 1))).property, ?_⟩, hx.symm⟩
      exact (C.co0 G (e (Fin.last (n + 1)))).symm.trans
        ((rP (e (Fin.last (n + 1)))).mpr (Or.inr rfl))
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry
namespace Set
local notation "V3" => (Fin 3 → ℝ)
variable {E W : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa W] [Qc ℝ W]
  [FiniteDimensional ℝ W]
theorem c8.iPl {A B T : Set E}
    (hA : c8 W A B) (c : W ≃L[ℝ] V3) (hAT : A ⊆ T)
    (hopen : IsOpen ((Subtype.val : T → E) ⁻¹' (A \ B))) :
    ∃ (e : Qb T V3) (f : E → V3) (g : V3 → E),
      e.source = (Subtype.val : T → E) ⁻¹' (A \ B) ∧
      e.target = interior (closedBall (0 : V3) 1) ∧
      fF f A ∧
      fF g (closedBall (0 : V3) 1) ∧
      (∀ x : T, e x = f x) ∧
      (∀ y ∈ closedBall (0 : V3) 1, (e.symm y : E) = g y) ∧
      MapsTo g (closedBall (0 : V3) 1) A ∧
      LeftInvOn g f A ∧ RightInvOn g f (closedBall (0 : V3) 1) := by
  classical
  obtain ⟨d, hd, hdb⟩ := hA.aXz c
  have hdi := hd.symm
  obtain ⟨f, hf, hdf⟩ := hd
  obtain ⟨g, hg, hdg⟩ := hdi
  have hfm : MapsTo f A (closedBall (0 : V3) 1) := by
    intro x hx
    rw [← hdf ⟨x, hx⟩]
    exact (d ⟨x, hx⟩).property
  have hgm : MapsTo g (closedBall (0 : V3) 1) A := by
    intro y hy
    rw [← hdg ⟨y, hy⟩]
    exact (d.symm ⟨y, hy⟩).property
  have hgf : LeftInvOn g f A := by
    intro x hx
    rw [← hdf ⟨x, hx⟩, ← hdg, d.symm_apply_apply]
  have hfg : RightInvOn g f (closedBall (0 : V3) 1) := by
    intro y hy
    rw [← hdg ⟨y, hy⟩, ← hdf, d.apply_symm_apply]
  have hb (x : E) (hx : x ∈ A) :
      x ∈ B ↔ f x ∈ frontier (closedBall (0 : V3) 1) := by
    rw [← hdf ⟨x, hx⟩]
    exact hdb ⟨x, hx⟩
  have hzero : (0 : V3) ∈ closedBall (0 : V3) 1 := mem_closedBall_self zero_le_one
  let x0 : T := ⟨g 0, hAT (hgm hzero)⟩
  let v : V3 → T := fun y =>
    if hy : y ∈ closedBall (0 : V3) 1 then ⟨g y, hAT (hgm hy)⟩ else x0
  have hv (y : V3) (hy : y ∈ closedBall (0 : V3) 1) : (v y : E) = g y := by
    dsimp only [v]
    rw [dif_pos hy]
  have hsource {x : T} (hx : x ∈ (Subtype.val : T → E) ⁻¹' (A \ B)) :
      f x ∈ interior (closedBall (0 : V3) 1) := by
    rw [← self_sdiff_frontier]
    exact ⟨hfm hx.1, fun h => hx.2 ((hb x hx.1).mpr h)⟩
  have htarget {y : V3} (hy : y ∈ interior (closedBall (0 : V3) 1)) :
      v y ∈ (Subtype.val : T → E) ⁻¹' (A \ B) := by
    change (v y : E) ∈ A \ B
    rw [hv y (interior_subset hy)]
    refine ⟨hgm (interior_subset hy), ?_⟩
    intro hB
    have cW := (hb (g y) (hgm (interior_subset hy))).mp hB
    rw [hfg (interior_subset hy)] at cW
    rw [← self_sdiff_frontier (closedBall (0 : V3) 1)] at hy
    exact hy.2 cW
  let e : Qb T V3 := {
    toFun := fun x => f x
    invFun := v
    source := (Subtype.val : T → E) ⁻¹' (A \ B)
    target := interior (closedBall (0 : V3) 1)
    map_source' := fun _ hx => hsource hx
    map_target' := fun _ hy => htarget hy
    left_inv' := by
      intro x hx
      apply Subtype.ext
      rw [hv _ (hfm hx.1), hgf hx.1]
    right_inv' := by
      intro y hy
      rw [hv _ (interior_subset hy), hfg (interior_subset hy)]
    continuousOn_toFun := hf.continuousOn.comp continuous_subtype_val.continuousOn
      (fun _ hx => hx.1)
    continuousOn_invFun := Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      ((hg.continuousOn.mono interior_subset).congr (fun y hy => hv y (interior_subset hy)))
    open_source := hopen
    open_target := isOpen_interior }
  exact ⟨e, f, g, rfl, rfl, hf, hg, fun _ => rfl, hv, hgm, hgf, hfg⟩
end Set
end
section
open Set
namespace PoincareMT.aY
theorem aaKS
    {X Y : Type*} [Qd X] [Qd Y]
    {R U : Set X} {P C : Set Y}
    (H : R ≃ₜ P) (f : X → Y) (hH : ∀ x : R, (H x : Y) = f x)
    (hUR : U ⊆ R) (hU : IsOpen U) (hP : IsClosed P) (hC : IsClosed C)
    (hdis : Disjoint (f '' U) C) :
    ∃ G : U ≃ₜ f '' U,
      (∀ x : U, (G x : Y) = f x) ∧ f '' U ⊆ P ∪ C ∧
      IsOpen ((Subtype.val : (P ∪ C : Set Y) → Y) ⁻¹' (f '' U)) := by
  have hUP : f '' U ⊆ P := by
    rintro _ ⟨x, hx, rfl⟩
    exact hH ⟨x, hUR hx⟩ ▸ (H ⟨x, hUR hx⟩).property
  have hmem (x : R) : (x : X) ∈ U ↔ (H x : Y) ∈ f '' U := by
    constructor
    · intro hx
      exact ⟨x, hx, (hH x).symm⟩
    · rintro ⟨y, hy, hyx⟩
      have heq : H ⟨y, hUR hy⟩ = H x := Subtype.ext ((hH _).trans hyx)
      exact (congrArg Subtype.val (H.injective heq)) ▸ hy
  let G := H.aqz hUR hUP hmem
  have hopen : IsOpen ((Subtype.val : P → Y) ⁻¹' (f '' U)) :=
    mEf H f hH hUR (hU.preimage continuous_subtype_val)
  have hclosed : IsClosed (P \ f '' U) := by
    have h := hP.isClosedMap_subtype_val _ hopen.isClosed_compl
    convert h using 1
    ext y
    simp
  have heq : (P ∪ C) \ f '' U = (P \ f '' U) ∪ C := by
    ext y
    constructor
    · rintro ⟨hy | hy, hn⟩
      · exact Or.inl ⟨hy, hn⟩
      · exact Or.inr hy
    · rintro (hy | hy)
      · exact ⟨Or.inl hy.1, hy.2⟩
      · exact ⟨Or.inr hy, fun hx => disjoint_left.mp hdis hx hy⟩
  have aaKT := ((heq ▸ hclosed.union hC).preimage
    (continuous_subtype_val : Qg (Subtype.val : (P ∪ C : Set Y) → Y))).isOpen_compl
  refine ⟨G, fun x => hH ⟨x, hUR x.property⟩, hUP.trans subset_union_left, ?_⟩
  convert aaKT using 1
  ext y
  change (y : Y) ∈ f '' U ↔ ¬((y : Y) ∈ P ∪ C ∧ (y : Y) ∉ f '' U)
  simp only [y.property, true_and, not_not]
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace Set
local notation "V3" => (Fin 3 → ℝ)
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.mMW
    {D B : Set E} (hD : c8 V3 D B) : IsConnected B := by
  obtain ⟨d, _, hdb⟩ := hD.aXz (ContinuousLinearEquiv.refl ℝ V3)
  let db := d.aqz hD.1 isClosed_closedBall.frontier_subset hdb
  exact db.eBv
    (isCompact_closedBall _ _) (convex_closedBall _ _)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ (by simp)
theorem c8.aaYG
    {P D B : Set E} (hD : c8 V3 D B)
    (hP : IsClosed P) (aph : P ∩ D = B) :
    ∃ H : ConnectedComponents P ≃ₜ ConnectedComponents (P ∪ D : Set E),
      ∀ x : P, H (ConnectedComponents.mk x) =
        ConnectedComponents.mk (⟨x, Or.inl x.property⟩ : (P ∪ D : Set E)) := by
  exact Topology.kgm
    hP hD.isCompact.isClosed hD.isConnected
    (aph.symm ▸ hD.mMW)
end Set
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem iNI
    {E X ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qd X]
    (e : ι → Qb X V3) (Q : Qb X V3)
    (hcover : ∀ y ∈ Q.source, ∃ i, y ∈ (e i).source)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (c : E ≃L[ℝ] V3) {D bd : Set V3}
    (hD : c8 E D bd) (hDQ : D ⊆ Q.target) :
    Nonempty (adW e (Q.symm '' D) (Q.symm '' bd)) := by
  obtain ⟨b, hb, fq⟩ := hD.aXz c
  obtain ⟨f, hf, hfeq⟩ := hb.symm
  let q : D ≃ₜ Q.symm '' D :=
    Q.symm.homeomorphOfImageSubsetSource hDQ rfl
  have ebm : MapsTo f (closedBall (0 : V3) 1) Q.target := by
    intro x hx
    rw [← hfeq ⟨x, hx⟩]
    exact hDQ (b.symm ⟨x, hx⟩).property
  have hPL : e5 e (Q.symm ∘ f) (closedBall (0 : V3) 1) := by
    have e05 := hf
    obtain ⟨K, hK, hKs, _⟩ := e05
    rw [← hKs]
    exact f6s e Q hcover hQ K hK
      (hKs.symm ▸ hf) (hKs.symm ▸ ebm)
  have gRJ (y : D) : Q.symm y ∈ Q.symm '' bd ↔ (y : V3) ∈ bd := by
    constructor
    · rintro ⟨x, hx, heq⟩
      exact Q.symm.injOn (hDQ (hD.1 hx)) (hDQ y.property) heq ▸ hx
    · exact fun hy => ⟨y, hy, rfl⟩
  refine ⟨{
    aoY := image_mono hD.1
    parametrization := b.symm.trans q
    map := Q.symm ∘ f
    map_eq := ?_
    afd := hPL
    aBy := ?_
  }⟩
  · intro x
    change Q.symm (f x) = Q.symm (b.symm x)
    exact congrArg Q.symm (hfeq x).symm
  · intro x
    change Q.symm (b.symm x) ∈ Q.symm '' bd ↔ (x : V3) ∈ sphere (0 : V3) 1
    rw [gRJ, fq, b.apply_symm_apply, frontier_closedBall _ one_ne_zero]
end PoincareMT.aY
end
section
open Set
namespace Geometry
theorem e5.qOg
    {E F X ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
    [FiniteDimensional ℝ F] [Qd X] [T2Space X]
    {e : ι → Qb X F}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : e5 e f K.space)
    {d : ℕ} (hcard : ∀ σ ∈ K.faces, σ.card ≤ d + 1)
    (Q : Qb X F)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz F)
    (J : SimplicialComplex ℝ F) (hJ : J.faces.Finite)
    (hJQ : J.space ⊆ Q.target) :
    ∃ L : SimplicialComplex ℝ F, L.faces.Finite ∧
      L.space = Q '' (f '' K.space ∩ Q.source) ∩ J.space ∧
      ∀ τ ∈ L.faces, τ.card ≤ d + 1 := by
  classical
  obtain ⟨L, hL, hLs⟩ := hf.gRM K hK Q hQ J hJ hJQ
  have q7 (σ : K.faces) :=
    hf.gRN K hK σ.property Q hQ J hJ hJQ
  choose A hA hAs hAc using q7
  let : Fintype K.faces := hK.fintype
  let T : Finset (AffineSubspace ℝ F) := Finset.univ.biUnion fun σ : K.faces =>
    (hA σ).toFinset.image fun τ : Finset F => affineSpan ℝ (τ : Set F)
  have hdim : ∀ B ∈ T, Module.finrank ℝ B.direction ≤ d := by
    intro B hB
    obtain ⟨σ, _, hσ⟩ := Finset.mem_biUnion.mp hB
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hσ
    have hτA : τ ∈ (A σ).faces := (hA σ).mem_toFinset.mp hτ
    exact cUY ((A σ).nonempty_of_mem_faces hτA)
      ((hAc σ τ hτA).trans (hcard σ σ.property))
  have hcover : ∀ z ∈ L.space, ∃ B ∈ T, z ∈ B := by
    intro z hz
    obtain ⟨⟨y, ⟨⟨x, hx, hxy⟩, hyQ⟩, hyz⟩, hzJ⟩ := hLs.subset hz
    obtain ⟨σ, hσ, hxσ⟩ := SimplicialComplex.mem_space_iff.mp hx
    let a : K.faces := ⟨σ, hσ⟩
    have hzA : z ∈ (A a).space := (hAs a).symm.subset
      ⟨⟨y, ⟨⟨x, hxσ, hxy⟩, hyQ⟩, hyz⟩, hzJ⟩
    obtain ⟨τ, hτ, hzτ⟩ := SimplicialComplex.mem_space_iff.mp hzA
    refine ⟨affineSpan ℝ (τ : Set F), ?_, convexHull_subset_affineSpan _ hzτ⟩
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨τ, (hA a).mem_toFinset.mpr hτ, rfl⟩⟩
  exact ⟨L, hL, hLs, fun _ hτ => L.cLB T hdim hcover hτ⟩
end Geometry
end
section
open Set Geometry Module
namespace PoincareMT.aY
private theorem aayI {l u r : ℝ}
    (hlu : l < u) (hr : 0 < r) :
    ∃ K : SimplicialComplex ℝ ((ℝ × ℝ) × ℝ),
      K.faces.Finite ∧ K.space = ciQ l u r := by
  have hrr : -r < r := neg_lt_self hr
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨I, hI, hIs, _⟩, _⟩, _⟩ :=
    aa2 hrr
  obtain ⟨L, hL, hLs⟩ := I.bJ0 hI hrr
  obtain ⟨K, hK, hKs⟩ := L.bJ0 hL hlu
  exact ⟨K, hK, by simpa only [hLs, hIs, ciQ] using hKs⟩
theorem kdc
    {E X : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qd X]
    (hdim : finrank ℝ E = 3) (B : Qb X E)
    {S U : Set X} (hS : IsClosed S) (hU : IsOpen U)
    (p q : E) (hpq : p ≠ q)
    (htarget : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap p q t ∈ B.target)
    (hpS : B.symm p ∉ S) (hqS : B.symm q ∉ S)
    (mJ : ∀ t ∈ Ioo (0 : ℝ) 1, B.symm (AffineMap.lineMap p q t) ∈ U) :
    ∃ (F : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E) (l u r : ℝ)
      (J : SimplicialComplex ℝ E),
      (∀ t : ℝ, F ((0, 0), t) = AffineMap.lineMap p q t) ∧
      0 < l ∧ l < u ∧ u < 1 ∧ r ∈ Ioo (0 : ℝ) 1 ∧
      J.faces.Finite ∧ J.space = F '' ciQ l u r ∧
      Convex ℝ J.space ∧ J.space ⊆ B.target ∧ B.symm '' J.space ⊆ U ∧
      (∀ t ∈ Icc (0 : ℝ) 1, B.symm (AffineMap.lineMap p q t) ∈ S →
        t ∈ Ioo l u ∧ AffineMap.lineMap p q t ∈ interior J.space) ∧
      (∀ z ∈ ciQ l u r, z.2 = l ∨ z.2 = u →
        B.symm (F z) ∉ S) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        AffineMap.lineMap p q t ∈ frontier J.space ↔ t = l ∨ t = u) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        AffineMap.lineMap p q t ∈ frontier J.space →
          B.symm (AffineMap.lineMap p q t) ∉ S := by
  obtain ⟨F, hF⟩ := ContinuousAffineEquiv.aayJ hdim p q hpq
  obtain ⟨C, hC, hCe⟩ := continuousOn_iff_isClosed.mp B.symm.continuousOn S hS
  have kdJ {x : E} (hx : x ∈ B.target) : x ∈ C ↔ B.symm x ∈ S := by
    constructor
    · intro h
      exact (hCe.symm.subset ⟨h, hx⟩).1
    · intro h
      exact (hCe.subset ⟨h, hx⟩).1
  let Z := F ⁻¹' C
  let W := F ⁻¹' (B.target ∩ B.symm ⁻¹' U)
  have hZ : IsClosed Z := hC.preimage F.continuous
  have hW : IsOpen W := (B.isOpen_inter_preimage_symm hU).preimage F.continuous
  have hzero : ((0, 0), (0 : ℝ)) ∉ Z := by
    intro h
    have hc : B.symm (AffineMap.lineMap p q (0 : ℝ)) ∈ S :=
      (kdJ (htarget 0 (by simp))).mp (by simpa only [Z, mem_preimage, hF] using h)
    exact hpS (by simpa using hc)
  have hone : ((0, 0), (1 : ℝ)) ∉ Z := by
    intro h
    have hc : B.symm (AffineMap.lineMap p q (1 : ℝ)) ∈ S :=
      (kdJ (htarget 1 (by simp))).mp (by simpa only [Z, mem_preimage, hF] using h)
    exact hqS (by simpa using hc)
  have hWa (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : ((0, 0), t) ∈ W := by
    change F ((0, 0), t) ∈ B.target ∩ B.symm ⁻¹' U
    rw [hF]
    exact ⟨htarget t ⟨ht.1.le, ht.2.le⟩, mJ t ht⟩
  obtain ⟨l, u, r, hl, hlu, hu, hr, hKW, axW, adJ, hint, cW⟩ :=
    aayK hZ hW hzero hone hWa
  obtain ⟨K, hK, hKs⟩ := aayI hlu hr.1
  obtain ⟨J, hJ, hJs, _⟩ :=
    (K.wY F.toContinuousAffineMap).a9z hK
  have oL : J.space = F '' ciQ l u r := by
    change J.space = F '' K.space at hJs
    simpa only [hKs] using hJs
  have hconv : Convex ℝ (ciQ l u r) :=
    ((convex_Icc (-r) r).prod (convex_Icc (-r) r)).prod (convex_Icc l u)
  have hJB : J.space ⊆ B.target := by
    rintro x hx
    obtain ⟨z, hz, rfl⟩ := oL.subset hx
    exact (hKW hz).1
  have aayL : F '' frontier (ciQ l u r) =
      frontier (F '' ciQ l u r) := F.toHomeomorph.image_frontier _
  have lhf : F '' interior (ciQ l u r) =
      interior (F '' ciQ l u r) := F.toHomeomorph.image_interior _
  have c0l (z : (ℝ × ℝ) × ℝ) :
      F z ∈ frontier J.space ↔ z ∈ frontier (ciQ l u r) := by
    rw [oL, ← aayL]
    exact F.injective.mem_set_image
  have qQu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (htS : B.symm (AffineMap.lineMap p q t) ∈ S) : ((0, 0), t) ∈ Z := by
    change F ((0, 0), t) ∈ C
    rw [hF]
    exact (kdJ (htarget t ht)).mpr htS
  refine ⟨F, l, u, r, J, hF, hl, hlu, hu, hr, hJ, oL, ?_, hJB, ?_, ?_, ?_, ?_, ?_⟩
  · rw [oL]
    exact Convex.affine_image F.toAffineEquiv.toAffineMap hconv
  · rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := oL.subset hy
    exact (hKW hz).2
  · intro t ht htS
    have hz := qQu t ht htS
    refine ⟨axW t ht hz, ?_⟩
    rw [oL, ← lhf, ← hF t]
    exact mem_image_of_mem F (hint t ht hz)
  · intro z hz hcap hzS
    apply disjoint_left.mp adJ ⟨hz, hcap⟩
    exact (kdJ (hKW hz).1).mpr hzS
  · intro t ht
    rw [← hF t, c0l]
    exact cW t ht
  · intro t ht dbF htS
    have hlt := axW t ht (qQu t ht htS)
    have hb : t = l ∨ t = u :=
      (cW t ht).mp ((c0l ((0, 0), t)).mp (by simpa only [hF] using dbF))
    rcases hb with rfl | rfl
    · exact (lt_irrefl _) hlt.1
    · exact (lt_irrefl _) hlt.2
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
open PoincareMT.aY.qM3
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qj E]
theorem aapG
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hzero : (0 : E) ∈ K.vertices) {a b : E}
    (hI : c8 ℝ (K.link 0).space {a, b}) :
    c8 (ℝ × ℝ) (K.jZ 0).space
      ((K.link 0).space ∪ convexJoin ℝ {0} {a, b}) := by
  classical
  obtain ⟨e, he, heb⟩ := hI.buh eBF.bNf
  have hne : (K.link 0).space.Nonempty := ⟨a, hI.1 (by simp)⟩
  obtain ⟨f, ⟨J, hJ, hJs, hf⟩, hef⟩ := he
  obtain ⟨R, hR, hRJ, hRK⟩ := J.iLY
    (K.link 0) hJ (bGT hK 0) hJs.subset
  have hRs : R.space = (K.link 0).space := hRJ.aaN.trans hJs
  have hfR := hRJ.a50 hf
  have hinj : InjOn f R.space := by
    intro x hx y hy hxy
    have hexy : e ⟨x, hRs ▸ hx⟩ = e ⟨y, hRs ▸ hy⟩ := by
      apply Subtype.ext
      simpa only [hef] using hxy
    exact congrArg Subtype.val (e.injective hexy)
  let L := hfR.afc hinj
  have hLs : L.space = eBF.base := by
    rw [hfR.akX, hRs]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hef ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hef, e.apply_symm_apply]
  have cLs := R.kbH (K.link 0)
    (fun _ hs => cLt hs) hRK
  have bGQ : InjOn (NormedSpace.normalize : E → E) R.space :=
    hRs.symm ▸ K.ciF
  let M := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ
  have hM (x : ℝ × ℝ) (hx : x ∈ eBF.base) : M x = 1 :=
    eBF.aapH hx
  have hML (x : ℝ × ℝ) (hx : x ∈ L.space) : M x = 1 := hM x (hLs.subset hx)
  have a51 := L.iMz M one_ne_zero hML
  have bGU := M.gQ0 one_ne_zero hML
  have ab8 : (K.jZ 0).space = convexJoin ℝ {0} (K.link 0).space := by
    rw [← fsy K hzero]
    exact (K.link 0).coL _ _ hne
  have efU : (R.aNl cLs bGQ).space = (K.jZ 0).space := by
    rw [R.coL cLs bGQ (hRs.symm ▸ hne), hRs, ab8]
  have eS3 : L.space.Nonempty :=
    ⟨(1, 0), hLs.symm.subset (eBF.bNf.1 (by simp))⟩
  have cU1 : (L.aNl a51 bGU).space = convexJoin ℝ {0} eBF.base := by
    rw [L.coL a51 bGU eS3, hLs]
  obtain ⟨g, H, hg, hg0, hbase, hH⟩ :=
    hfR.fsz hinj hR cLs bGQ a51 bGU
  have apQ : H.f8 :=
    ⟨g, hg.afb (cU2 hR cLs bGQ), hH⟩
  let G := (Homeomorph.setCongr efU.symm).trans
    (H.trans (Homeomorph.setCongr cU1))
  have hbd : (K.link 0).space ∪ convexJoin ℝ {0} {a, b} ⊆ (K.jZ 0).space := by
    rw [ab8]
    exact union_subset (subset_convexJoin_right (singleton_nonempty (0 : E)))
      (convexJoin_mono_right hI.1)
  apply eBF.kcj.bnm
    hbd G (apQ.setCongr efU cU1)
  intro x
  obtain ⟨y, hy, r, hr, hxy⟩ := (aTU (K.link 0).space _).mp
    (ab8.subset x.property)
  have hval : (G x : ℝ × ℝ) = r • (e ⟨y, hy⟩ : ℝ × ℝ) := by
    change (H ⟨x, efU.symm ▸ x.property⟩ : ℝ × ℝ) = _
    rw [hH, hxy, hg.iLZ hg0 hbase (hRs.symm ▸ hy) hr, hef ⟨y, hy⟩]
  have hb0 : (0 : ℝ × ℝ) ∉ eBF.base := by
    intro hz
    have h := hM 0 hz
    exact zero_ne_one (by simpa only [map_zero] using h)
  rw [hval, hxy,
    mD3 hI.1 (by simp) K.fsN
      K.ciF hy hr,
    mD3 eBF.bNf.1
      (by simp) hb0 (M.gQ0 one_ne_zero hM) (e ⟨y, hy⟩).property hr,
    heb ⟨y, hy⟩]
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E] [Qj E]
    (G : SimplicialComplex ℝ E)
def buj (C : G.lJ.pZ.ConnectedComponent) :
    SimplicialComplex ℝ E := G.ayT (Subtype.val '' C.supp)ᶜ
theorem f6h
    (C : G.lJ.pZ.ConnectedComponent) :
    G.buj C ≤ G := G.ciX _
theorem qUN
    (C : G.lJ.pZ.ConnectedComponent) (hG : G.faces.Finite) :
    (G.buj C).faces.Finite :=
  G.bUR _ hG
theorem qUO
    (C : G.lJ.pZ.ConnectedComponent) (v : G.vertices) :
    v.val ∈ (G.buj C).vertices ↔ v ∉ C.supp := by
  rw [buj, G.mK1]
  simp only [mem_inter_iff, v.property, true_and, mem_compl_iff,
    Subtype.val_injective.mem_set_image]
theorem qUP
    (C : G.lJ.pZ.ConnectedComponent)
    {s t : Finset E} (hs : s ∈ (G.buj C).faces)
    (ht : t ∈ G.faces) (hst : s ⊆ t) : t ∈ (G.buj C).faces := by
  obtain ⟨p, hps⟩ := G.nonempty_of_mem_faces hs.1
  have hpG : p ∈ G.vertices := G.ala hs.1 hps
  refine ⟨ht, ?_⟩
  intro q hqt hqC
  obtain ⟨q0, hq0, rfl⟩ := hqC
  have hpC : (⟨p, hpG⟩ : G.vertices) ∈ C.supp :=
    G.qUQ C ht hqt (hst hps) hq0
  exact hs.2 p hps ⟨⟨p, hpG⟩, hpC, rfl⟩
theorem qUR
    (C : G.lJ.pZ.ConnectedComponent)
    {p : E} (hp : p ∈ (G.buj C).vertices) :
    (G.buj C).aaQ {p} = G.aaQ {p} := by
  apply SimplicialComplex.ext
  ext t
  change (t ∈ (G.buj C).faces ∧ Disjoint {p} t ∧
      {p} ∪ t ∈ (G.buj C).faces) ↔
    (t ∈ G.faces ∧ Disjoint {p} t ∧ {p} ∪ t ∈ G.faces)
  constructor
  · exact fun ht => ⟨ht.1.1, ht.2.1, ht.2.2.1⟩
  · intro ht
    have aEF := G.qUP C hp ht.2.2 Finset.subset_union_left
    exact ⟨(G.buj C).down_closed aEF Finset.subset_union_right
      (G.nonempty_of_mem_faces ht.1), ht.2.1, aEF⟩
theorem aaL9
    (C : G.lJ.pZ.ConnectedComponent)
    (v : (G.buj C).vertices) :
    Subtype.val '' (G.buj C).lJ.pZ.neighborSet v =
      Subtype.val '' G.lJ.pZ.neighborSet
        ⟨v.val, G.f6h C v.property⟩ := by
  rw [(G.buj C).iPn, G.iPn,
    G.qUR C v.property]
theorem qUS
    (C : G.lJ.pZ.ConnectedComponent)
    (v : (G.buj C).vertices) :
    ((G.buj C).lJ.pZ.neighborSet v).ncard =
      (G.lJ.pZ.neighborSet
        ⟨v.val, G.f6h C v.property⟩).ncard := by
  rw [(G.buj C).cpl, G.cpl,
    G.qUR C v.property]
theorem aaMa
    (C : G.lJ.pZ.ConnectedComponent)
    (hne : ∀ v : G.vertices, (G.lJ.pZ.neighborSet v).Nonempty) :
    ∀ v : (G.buj C).vertices,
      ((G.buj C).lJ.pZ.neighborSet v).Nonempty := by
  intro v
  have h := (hne ⟨v.val, G.f6h C v.property⟩).image Subtype.val
  rw [← G.aaL9 C v] at h
  exact h.of_image
theorem aaMb
    (C : G.lJ.pZ.ConnectedComponent)
    (hdim : ∀ s ∈ G.faces, s.card ≤ 2) :
    ∀ s ∈ (G.buj C).faces, s.card ≤ 2 :=
  fun s hs => hdim s hs.1
theorem qUT
    (C : G.lJ.pZ.ConnectedComponent)
    (hdim : ∀ s ∈ G.faces, s.card ≤ 2)
    (hne : ∀ v : G.vertices, (G.lJ.pZ.neighborSet v).Nonempty) :
    (G.buj C).space =
      G.space \ C.toSimpleGraph.akK (fun v => (v.val : E)) := by
  have u6 {v w : G.vertices} (h : G.lJ.pZ.Adj v w) :
      ({v.val, w.val} : Finset E) ∈ G.faces := by
    have hh := h.2
    change ({v, w} : Finset G.vertices).map (Function.Embedding.subtype _) ∈ G.faces at hh
    simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
      using hh
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    refine ⟨G.convexHull_subset_space hs.1 hxs, ?_⟩
    rintro ⟨v, w, hvw, kfl⟩
    have hempty : (s : Set E) ∩ {(v.val : E), (w.val : E)} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      rcases hy.2 with hv | hw
      · exact hs.2 y hy.1 ⟨v.val, v.property, hv.symm⟩
      · exact hs.2 y hy.1 ⟨w.val, w.property, hw.symm⟩
    have n8 : ({(v.val : E), (w.val : E)} : Finset E) ∈ G.faces :=
      u6 (v := v.val) (w := w.val) hvw
    have hinter := G.inter_subset_convexHull hs.1 n8 ⟨hxs, by
      simpa only [Finset.coe_pair, convexHull_pair] using kfl⟩
    simp only [Finset.coe_pair, hempty, convexHull_empty, notMem_empty] at hinter
  · rintro x ⟨hxG, hxC⟩
    obtain ⟨v, w, hvw, kfl⟩ :=
      (G.fsP hdim hne).symm.subset hxG
    have hvC : v ∉ C.supp := by
      intro hv
      exact hxC ⟨⟨v, hv⟩, ⟨w, C.mem_supp_of_adj_mem_supp hv hvw⟩, hvw, kfl⟩
    have aaMc : v.val ∈ (G.buj C).vertices :=
      (G.qUO C v).mpr hvC
    have aas : ({v.val, w.val} : Finset E) ∈ (G.buj C).faces :=
      G.qUP C aaMc (u6 hvw)
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
    apply (G.buj C).convexHull_subset_space aas
    simpa only [Finset.coe_pair, convexHull_pair] using kfl
theorem qUU
    (C : G.lJ.pZ.ConnectedComponent) (hG : G.faces.Finite) :
    (G.buj C).faces.ncard < G.faces.ncard := by
  obtain ⟨v, hv⟩ := C.nonempty_supp
  apply Set.ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨G.f6h C, ?_⟩) hG
  intro heq
  change (G.buj C).faces = G.faces at heq
  have aas : v.val ∈ (G.buj C).vertices := by
    change {v.val} ∈ (G.buj C).faces
    rw [heq]
    exact v.property
  exact (G.qUO C v).mp aas hv
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X G ι : Type*} [Qd X]
  [Qa G] [Qc ℝ G] [FiniteDimensional ℝ G]
theorem adW.aaoF
    {e : ι → Qb X V3} {D S : Set X}
    (b : adW e D S) (F : X → G)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target) :
    ∃ P Q : SimplicialComplex ℝ G,
      P.faces.Finite ∧ Q.faces.Finite ∧ P.space = F '' D ∧ Q.space = F '' S := by
  have gEK : b.map '' closedBall (0 : V3) 1 = D := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [b.map_eq ⟨x, hx⟩]
      exact (b.parametrization ⟨x, hx⟩).property
    · intro x hx
      obtain ⟨z, hz⟩ := b.parametrization.surjective ⟨x, hx⟩
      refine ⟨z, z.property, ?_⟩
      rw [b.map_eq z, hz]
  have cLN : b.map '' sphere (0 : V3) 1 = S := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      let z : closedBall (0 : V3) 1 := ⟨x, sphere_subset_closedBall hx⟩
      rw [b.map_eq z]
      exact (b.aBy z).mpr hx
    · intro x hx
      obtain ⟨z, hz⟩ := b.parametrization.surjective ⟨x, b.aoY hx⟩
      have hzS : (b.parametrization z : X) ∈ S := by rw [hz]; exact hx
      refine ⟨z, (b.aBy z).mp hzS, ?_⟩
      rw [b.map_eq z, hz]
  obtain ⟨_, C, _, _, _, c, hc, _⟩ := arl (ι := Fin 3)
  obtain ⟨f, ⟨K, hK, hKD, _⟩, _⟩ := hc
  let J := K.aVZ (closedBall (0 : V3) 1)
  have hJ : J.faces.Finite := K.a8i _ hK
  have hJS : J.space = sphere (0 : V3) 1 := by
    rw [K.a8j isClosed_closedBall (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hKD,
      frontier_closedBall _ one_ne_zero]
  have hbK : e5 e b.map K.space := hKD.symm ▸ b.afd
  have hbJ : e5 e b.map J.space :=
    b.afd.restrict_finite J hJ (hJS.subset.trans sphere_subset_closedBall)
  obtain ⟨P, hP, hPs⟩ :=
    (hbK.aQN K hK hF).a9z
  obtain ⟨Q, hQ, hQs⟩ :=
    (hbJ.aQN J hJ hF).a9z
  refine ⟨P, Q, hP, hQ, ?_, ?_⟩
  · rw [hPs, hKD, image_comp, gEK]
  · rw [hQs, hJS, image_comp, cLN]
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aiV.qUw
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [Qh L]
    {e : α → Qb (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D) (hpos : 0 < Fintype.card ι) :
    ∃ H : closedBall (0 : κ → ℝ) (3/2) ≃ₜ
        ((QuotientAddGroup.mk : (κ→ℝ) → (κ→ℝ) ⧸ L.toAddSubgroup) ''
          closedBall (0 : κ→ℝ) (3/2)),
      (∀ x, (H x : (κ→ℝ) ⧸ L.toAddSubgroup) = QuotientAddGroup.mk x.val) ∧
      (∀ x, (QuotientAddGroup.mk (H.symm x).val : (κ→ℝ) ⧸ L.toAddSubgroup) = x.val) ∧
      ∀ x, (H x : (κ→ℝ) ⧸ L.toAddSubgroup) ∈
        (QuotientAddGroup.mk : (κ→ℝ) → (κ→ℝ) ⧸ L.toAddSubgroup) ''
          sphere (0 : κ→ℝ) (3/2) ↔ x.val ∈ sphere (0 : κ→ℝ) (3/2) := by
  let C := closedBall (0 : κ→ℝ) (3/2)
  let q : (κ→ℝ) → (κ→ℝ) ⧸ L.toAddSubgroup := QuotientAddGroup.mk
  let f : C → q '' C := fun x => ⟨q x,⟨x,x.property,rfl⟩⟩
  have : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hc : Qg f :=
    (QuotientAddGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
  have hi : Function.Injective f := by
    intro x y hh
    exact Subtype.ext (b.dIf hpos x.property y.property
      (congrArg Subtype.val hh))
  have hs : Function.Surjective f := by
    rintro ⟨x,y,hy,rfl⟩
    exact ⟨⟨y,hy⟩,rfl⟩
  let H := (hc.isClosedEmbedding hi).isEmbedding.toHomeomorphOfSurjective hs
  refine ⟨H,fun _ => rfl,?_,?_⟩
  · intro x
    exact congrArg Subtype.val (H.apply_symm_apply x)
  · intro x
    constructor
    · rintro ⟨y,hy,hyx⟩
      have hyx' := b.dIf hpos (sphere_subset_closedBall hy)
        x.property hyx
      exact hyx' ▸ hy
    · intro hx
      exact ⟨x,hx,rfl⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
theorem qVn
    {E : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qj E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hdim : ∀ s ∈ K.faces, s.card ≤ 2) (H : K.space ≃ₜ Circle) :
    ∃ (n : ℕ) (P : Polygon E (n + 3)), Function.Injective P ∧
      P.vH ∧ P.boundary ℝ = K.space := by
  classical
  let : Nontrivial Circle := ⟨1,-1,by
    intro h
    have := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at this⟩
  let : Nontrivial K.space := H.toEquiv.nontrivial
  let : ConnectedSpace K.space := H.connectedSpace_iff.mpr inferInstance
  have hc := K.bns hK
    (isConnected_iff_connectedSpace.mpr inferInstance)
  let : Nonempty K.vertices := hc.nonempty
  let : Finite K.vertices := (K.asy hK).to_subtype
  let : Nontrivial K.vertices := by
    by_contra hn
    let : Subsingleton K.vertices := not_nontrivial_iff_subsingleton.mp hn
    let v : K.vertices := Classical.choice hc.nonempty
    have heq (x : K.space) : (x : E) = v := by
      obtain ⟨s,hs,hxs⟩ := mem_space_iff.mp x.property
      have hsub : (s : Set E) ⊆ {(v : E)} := by
        intro a ha
        have haK : a ∈ K.vertices := K.down_closed hs
          (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_nonempty a)
        exact congrArg Subtype.val (Subsingleton.elim (⟨a,haK⟩ : K.vertices) v)
      have := convexHull_mono hsub hxs
      simpa only [convexHull_singleton, mem_singleton_iff] using this
    obtain ⟨x,y,hxy⟩ := exists_pair_ne K.space
    exact hxy (Subtype.ext ((heq x).trans (heq y).symm))
  have hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 2 ∧ s ⊆ t := by
    intro s hs
    by_cases htwo : s.card = 2
    · exact ⟨s,hs,htwo,Finset.Subset.refl _⟩
    have hone : s.card = 1 := by
      have := hdim s hs
      have := Finset.card_pos.mpr (K.nonempty_of_mem_faces hs)
      omega
    obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp hone
    let v : K.vertices := ⟨a,hs⟩
    obtain ⟨w,hw⟩ := hc.preconnected.exists_adj_of_nontrivial v
    have hne : a ≠ (w : E) := fun h => hw.1 (Subtype.ext h)
    have u6 := hw.2
    change ({v,w} : Finset K.vertices).map (Function.Embedding.subtype _) ∈ K.faces at u6
    have gwg : ({a,(w : E)} : Finset E) ∈ K.faces := by
      simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype] using u6
    exact ⟨{a,(w : E)},gwg,by simp [hne],by simp⟩
  have hdegree := K.aaNq hK H
  have aaNr : ¬ ∃ v, (K.lJ.pZ.neighborSet v).ncard = 1 := by
    intro aSm
    obtain ⟨_,C,_,hC,aYC,e,_,_⟩ :=
      K.qQe hK hpure hc hdegree aSm
    let : ContractibleSpace C := hC.contractibleSpace (aYC.mono interior_subset)
    let : ContractibleSpace K.space := e.contractibleSpace
    let : SimplyConnectedSpace K.space := inferInstance
    let : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    let a := H.trans (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 by norm_num)).symm
    have hSC : SimplyConnectedSpace (AddCircle (1 : ℝ)) := a.symm.toHomotopyEquiv.simplyConnectedSpace
    exact AddCircle.f55 1
      ((simply_connected_iff_loops_nullhomotopic.mp hSC).2 0 (AddCircle.bGW 1))
  apply K.iNZ hK hpure hc
  intro v
  have hle := hdegree v
  obtain ⟨w,hw⟩ := hc.preconnected.exists_adj_of_nontrivial v
  have hpos : 0 < (K.lJ.pZ.neighborSet v).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨w,hw⟩
  have hne : (K.lJ.pZ.neighborSet v).ncard ≠ 1 :=
    fun h => aaNr ⟨v,h⟩
  omega
end Geometry.SimplicialComplex
end
section
open Set Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aiV.kfz
    {ι κ α E : Type*} [Fintype ι] [Fintype κ]
    [Qd E] [T2Space E]
    {L : Submodule ℤ (κ → ℝ)} [Qh L]
    {e : α → Qb (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D) (hpos : 0 < Fintype.card ι)
    (F : lY ι κ L → E) (hF : Qg F)
    (hinj : InjOn F (p7 ι κ L))
    (C : Set ((ι → ℝ) × (κ → ℝ))) (hC : Qf C)
    (mLq : C ⊆ sphere (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) (3 / 2))
    (T : Set E) (hT : T = F '' (awr ι κ L '' C)) :
    ∃ H : C ≃ₜ T,
      ∀ x, (H x : E) = F (awr ι κ L x) := by
  have hmark : D ∩ frontier (p7 ι κ L) =
      aCn ι κ L (3 / 2) := by
    rcases b.position with ⟨hzero, _⟩ | ⟨_, _, _, _, _, hmark⟩
    · omega
    · exact hmark
  have hm (x) (hx : x ∈ C) :
      awr ι κ L x ∈ p7 ι κ L :=
    b.a0c (hmark.symm.subset ⟨x, mLq hx, rfl⟩).1
  let f : C → T := fun x =>
    ⟨F (awr ι κ L x), hT.symm.subset ⟨_, ⟨x, x.property, rfl⟩, rfl⟩⟩
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have hf : Qg f := by
    apply Continuous.subtype_mk
    exact hF.comp ((continuous_fst.prodMk
      (QuotientAddGroup.continuous_mk.comp continuous_snd)).comp continuous_subtype_val)
  have hfi : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    exact b.aaOj hpos (mLq x.property)
      (mLq y.property) (hinj (hm x x.property) (hm y y.property)
        (congrArg Subtype.val hxy))
  have hfs : Function.Surjective f := by
    rintro ⟨z, hz⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hT.subset hz
    exact ⟨⟨x, hx⟩, rfl⟩
  exact ⟨(hf.isClosedEmbedding hfi).isEmbedding.toHomeomorphOfSurjective hfs, fun _ => rfl⟩
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aiV.qVE
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [Qh L]
    {e : α → Qb (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D) (hpos : 0 < Fintype.card ι) :
    ∃ g : C(D, (ι → ℝ) × (κ → ℝ)),
      Function.Injective g ∧
      (∀ x : D, awr ι κ L (g x) = x) ∧
      (∀ (x : D) (z : (ι → ℝ) × (κ → ℝ)),
        z ∈ closedBall 0 1 ×ˢ closedBall 0 1 →
        awr ι κ L z = x → g x = z) ∧
      (∀ (x : D) (z : (ι → ℝ) × (κ → ℝ)),
        z ∈ sphere 0 1 ×ˢ closedBall 0 (3 / 2) →
        awr ι κ L z = x → g x = z) ∧
      g '' ((Subtype.val : D → lY ι κ L) ⁻¹'
          frontier (p7 ι κ L)) =
        sphere 0 1 ×ˢ closedBall 0 (3 / 2) := by
  rcases b.position with ⟨hzero, _⟩ | ⟨_, lP, _, _, _, hmark⟩
  · omega
  let p : ((ι → ℝ) × (κ → ℝ)) → lY ι κ L :=
    awr ι κ L
  have hp : IsCoveringMap p :=
    (L.toAddSubgroup.isAddQuotientCoveringMap_of_comm
      DiscreteTopology.isDiscrete).isCoveringMap.id_prod
  have : ContractibleSpace (closedBall (0 : V3) 1) :=
    (convex_closedBall (0 : V3) 1).contractibleSpace
      ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace D := b.ball.parametrization.symm.contractibleSpace
  have : LocallyPathConnectedSpace (closedBall (0 : V3) 1) :=
    (convex_closedBall (0 : V3) 1).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace D :=
    b.ball.parametrization.symm.isOpenEmbedding.locallyPathConnectedSpace
  let C := closedBall (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) 1
  have hCD : MapsTo p C D := fun z hz => lP ⟨z, hz, rfl⟩
  have h0 : (0 : (ι → ℝ) × (κ → ℝ)) ∈ C :=
    ⟨mem_closedBall_self zero_le_one, mem_closedBall_self zero_le_one⟩
  obtain ⟨g, ⟨hg0, hg⟩, _⟩ := hp.existsUnique_continuousMap_lifts
    (⟨Subtype.val, continuous_subtype_val⟩ : C(D, lY ι κ L))
    ⟨p 0, hCD h0⟩ 0 rfl
  have adi (x : D) : p (g x) = x := congrFun hg x
  have hgi : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    exact (adi x).symm.trans ((congrArg p hxy).trans (adi y))
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp
    ((convex_closedBall (0 : ι → ℝ) 1).prod
      (convex_closedBall (0 : κ → ℝ) 1)).isPreconnected
  have aaOZ : (fun z : C => g ⟨p z, hCD z.property⟩) =
      (Subtype.val : C → (ι → ℝ) × (κ → ℝ)) := by
    have hpc := hp.continuous
    apply hp.eq_of_comp_eq (by fun_prop) continuous_subtype_val (a := ⟨0, h0⟩)
    · funext z
      exact adi ⟨p z, hCD z.property⟩
    · exact hg0
  have f7u (x : D) (z : (ι → ℝ) × (κ → ℝ))
      (hz : z ∈ C) (heq : p z = x) : g x = z := by
    have hx : (⟨p z, hCD hz⟩ : D) = x := Subtype.ext heq
    exact hx ▸ congrFun aaOZ ⟨z, hz⟩
  have aaO0 : MapsTo p (sphere 0 1 ×ˢ closedBall 0 (3 / 2)) D := by
    intro z hz
    exact (hmark.symm.subset ⟨z, hz, rfl⟩).1
  have dYn (x : D) (z : (ι → ℝ) × (κ → ℝ))
      (hz : z ∈ sphere 0 1 ×ˢ closedBall 0 (3 / 2)) (heq : p z = x) : g x = z := by
    let K := closedBall (0 : κ → ℝ) (3 / 2)
    have : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp
      (convex_closedBall (0 : κ → ℝ) (3 / 2)).isPreconnected
    have hKD (u : K) : p (z.1, u) ∈ D := aaO0 ⟨hz.1, u.property⟩
    have hK0 : (0 : κ → ℝ) ∈ K := mem_closedBall_self (by norm_num)
    have aaO1 : (fun u : K => g ⟨p (z.1, u), hKD u⟩) =
        (fun u : K => (z.1, (u : κ → ℝ))) := by
      have hpc := hp.continuous
      apply hp.eq_of_comp_eq (by fun_prop) (by fun_prop) (a := ⟨0, hK0⟩)
      · exact f7u ⟨p (z.1, 0), hKD ⟨0, hK0⟩⟩ (z.1, 0)
          ⟨sphere_subset_closedBall hz.1, mem_closedBall_self zero_le_one⟩ rfl
      · funext u
        exact adi ⟨p (z.1, u), hKD u⟩
    have hx : (⟨p (z.1, z.2), hKD ⟨z.2, hz.2⟩⟩ : D) = x := Subtype.ext heq
    exact hx ▸ congrFun aaO1 ⟨z.2, hz.2⟩
  refine ⟨g, hgi, adi, f7u, dYn, ?_⟩
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    obtain ⟨z, hz, heq⟩ := hmark.subset ⟨x.property, hx⟩
    exact (dYn x z hz heq).symm ▸ hz
  · intro z hz
    have hx : p z ∈ D ∩ frontier (p7 ι κ L) :=
      hmark.symm.subset ⟨z, hz, rfl⟩
    exact ⟨⟨p z, hx.1⟩, hx.2, dYn ⟨p z, hx.1⟩ z hz rfl⟩
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aiV.aaNU
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [Qh L]
    {e : α → Qb (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D) (hpos : 0 < Fintype.card ι)
    {v : κ→ℝ} (hv : v∈L) (hv0 : v≠0) : 3 < ‖v‖ := by
  by_contra hn
  have hn := le_of_not_gt hn
  have hx : (1/2:ℝ) • v ∈ closedBall (0:κ→ℝ) (3/2) := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs]
    norm_num
    linarith
  have hy : -((1/2:ℝ) • v) ∈ closedBall (0:κ→ℝ) (3/2) := by
    simpa only [mem_closedBall_zero_iff,norm_neg] using hx
  have heq : (QuotientAddGroup.mk ((1/2:ℝ) • v) : (κ→ℝ) ⧸ L.toAddSubgroup) =
      QuotientAddGroup.mk (-((1/2:ℝ) • v)) := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    have hsub : (1/2:ℝ) • v - -((1/2:ℝ) • v) = v := by module
    rw [hsub]
    exact hv
  have hh := b.dIf hpos hx hy heq
  have hz : v = 0 := by
    have hzero : (1/2:ℝ) • v + (1/2:ℝ) • v = 0 := eq_neg_iff_add_eq_zero.mp hh
    simpa [←add_smul] using hzero
  exact hv0 hz
theorem aaNV
    {κ : Type*} [Fintype κ] (L : Submodule ℤ (κ→ℝ))
    [Qh L] [IsZLattice ℝ L] (hk : 0 < Fintype.card κ) :
    ∃ v : κ→ℝ, v∈L ∧ v≠0 ∧ ∀ w : κ→ℝ, w∈L → w≠0 → ‖v‖≤‖w‖ := by
  classical
  let : Nonempty κ := Fintype.card_pos_iff.mp hk
  let j : κ := Classical.arbitrary κ
  let w : L := IsZLattice.basis L j
  have hw0 : (w:κ→ℝ) ≠ 0 := by
    intro hh
    exact (IsZLattice.basis L).ne_zero j (Subtype.ext hh)
  let S : Set (κ→ℝ) := (closedBall 0 ‖(w:κ→ℝ)‖ ∩ (L:Set (κ→ℝ))) \ {0}
  have hfinite : S.Finite := by
    apply Set.Finite.sdiff
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      (isBounded_closedBall : Bornology.IsBounded (closedBall (0:κ→ℝ) ‖(w:κ→ℝ)‖))
      L.toAddSubgroup.isClosed_of_discrete
  obtain ⟨v,hv,hmin⟩ := Set.exists_min_image S norm hfinite
    ⟨w,⟨⟨mem_closedBall_zero_iff.mpr le_rfl,w.property⟩,hw0⟩⟩
  refine ⟨v,hv.1.2,hv.2,?_⟩
  intro z hz hz0
  by_cases hzn : ‖z‖ ≤ ‖(w:κ→ℝ)‖
  · exact hmin z ⟨⟨mem_closedBall_zero_iff.mpr hzn,hz⟩,hz0⟩
  · exact (mem_closedBall_zero_iff.mp hv.1.1).trans (le_of_not_ge hzn)
theorem mLj
    {κ : Type*} [Fintype κ] (L : Submodule ℤ (κ→ℝ))
    {v : κ→ℝ} (hv : v∈L) (hv0 : v≠0)
    (hmin : ∀ w : κ→ℝ, w∈L → w≠0 → ‖v‖≤‖w‖)
    {r t : ℝ} (hr : 0<r) (_hvlen : 2*r < ‖v‖)
    (ht : r/‖v‖ ≤ t ∧ t ≤ 1-r/‖v‖) :
    ∀ w : κ→ℝ, w∈L → r ≤ ‖t • v-w‖ := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have htr : r ≤ t*‖v‖ := (div_le_iff₀ hn).mp ht.1
  have htr' : r ≤ (1-t)*‖v‖ := by
    have hh := (div_le_iff₀ hn).mp (show r/‖v‖ ≤ 1-t by linarith)
    nlinarith
  have ht0 : 0 ≤ t := le_trans (div_pos hr hn).le ht.1
  have ht1 : t ≤ 1 := le_trans ht.2 (by linarith [div_pos hr hn])
  intro w hw
  by_cases hw0 : w=0
  · rw [hw0,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht0]
    exact htr
  by_cases hwv : w=v
  · have hsub : t • v-v=(t-1) • v := by module
    rw [hwv,hsub,norm_smul,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
    nlinarith
  have dRv := hmin w hw hw0
  have hwm : v-w ∈ L := L.sub_mem hv hw
  have hwm0 : v-w ≠0 := sub_ne_zero.mpr (Ne.symm hwv)
  have afyI := hmin (v-w) hwm hwm0
  have hleft : ‖w‖ ≤ ‖t • v-w‖ + t*‖v‖ := by
    have hh := norm_sub_le (t • v) (t • v-w)
    simpa [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht0,add_comm] using hh
  have hright : ‖v-w‖ ≤ ‖t • v-w‖ + (1-t)*‖v‖ := by
    have hh := norm_add_le (t • v-w) ((1-t) • v)
    have heq : (t • v-w) + (1-t) • v = v-w := by module
    rw [heq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith)] at hh
    exact hh
  linarith
theorem aaNX
    {κ : Type*} [Fintype κ] (L : Submodule ℤ (κ→ℝ))
    {v : κ→ℝ} (hv0 : v≠0)
    (hmin : ∀ w : κ→ℝ, w∈L → w≠0 → ‖v‖≤‖w‖)
    {r : ℝ} (hr : 0<r) :
    InjOn (fun t:ℝ => (QuotientAddGroup.mk (t • v) : (κ→ℝ) ⧸ L.toAddSubgroup))
      (Icc (r/‖v‖) (1-r/‖v‖)) := by
  intro t ht u hu heq
  have hn : 0<‖v‖ := norm_pos_iff.mpr hv0
  have hw : t • v-u • v ∈ L := QuotientAddGroup.eq_iff_sub_mem.mp heq
  by_contra htu
  have hw0 : t • v-u • v ≠0 := by
    intro hh
    exact htu (smul_left_injective ℝ hv0 (sub_eq_zero.mp hh))
  have hmin' := hmin _ hw hw0
  rw [←sub_smul,norm_smul,Real.norm_eq_abs] at hmin'
  have cL4 : |t-u|<1 := abs_lt.mpr (by
    have hh := div_pos hr hn
    constructor <;> linarith [ht.1,ht.2,hu.1,hu.2])
  nlinarith
theorem aiV.aaNY
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [Qh L] [IsZLattice ℝ L]
    {e : α → Qb (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1) :
    ∃ v : κ→ℝ, v∈L ∧ v≠0 ∧ 3<‖v‖ ∧
      (∀ w : κ→ℝ, w∈L → w≠0 → ‖v‖≤‖w‖) ∧
      InjOn (fun t:ℝ => (QuotientAddGroup.mk (t • v) : (κ→ℝ) ⧸ L.toAddSubgroup))
        (Icc ((3/2)/‖v‖) (1-(3/2)/‖v‖)) ∧
      ∀ t∈Icc ((3/2)/‖v‖) (1-(3/2)/‖v‖),
        (QuotientAddGroup.mk (t • v) : (κ→ℝ) ⧸ L.toAddSubgroup) ∉
          (QuotientAddGroup.mk : (κ→ℝ) → (κ→ℝ) ⧸ L.toAddSubgroup) ''
            Metric.ball (0:κ→ℝ) (3/2) := by
  obtain ⟨v,hv,hv0,hmin⟩ := aaNV L (by omega)
  have hnorm := b.aaNU (by omega) hv hv0
  refine ⟨v,hv,hv0,hnorm,hmin,
    aaNX L hv0 hmin (by norm_num),?_⟩
  intro t ht hbad
  obtain ⟨z,hz,hzeq⟩ := hbad
  have hw : t • v-z ∈ L := QuotientAddGroup.eq_iff_sub_mem.mp hzeq.symm
  have hh := mLj L hv hv0 hmin
    (r:=3/2) (by norm_num) (by linarith) ht _ hw
  have eYQ := mem_ball_zero_iff.mp hz
  simp only [sub_sub_cancel] at hh
  linarith
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY
theorem mKO
    {κ Y : Type*} [Fintype κ] [Qd Y] [PreconnectedSpace Y]
    (L : Submodule ℤ (κ→ℝ)) [Qh L]
    (f g : C(Y,κ→ℝ))
    (h : ∀ y, (QuotientAddGroup.mk (f y) : (κ→ℝ) ⧸ L.toAddSubgroup) =
      QuotientAddGroup.mk (g y)) (x y : Y) :
    f y - f x = g y - g x := by
  have hp := (L.toAddSubgroup.isAddQuotientCoveringMap_of_comm
    DiscreteTopology.isDiscrete).isCoveringMap
  have heq : (fun z => g z + (f x - g x)) = f := by
    apply hp.eq_of_comp_eq (g.continuous.add continuous_const) f.continuous (a := x)
    · funext z
      change (QuotientAddGroup.mk' L.toAddSubgroup) (g z + (f x - g x)) =
        (QuotientAddGroup.mk' L.toAddSubgroup) (f z)
      rw [map_add,map_sub]
      change QuotientAddGroup.mk (g z) +
        ((QuotientAddGroup.mk (f x) : (κ→ℝ) ⧸ L.toAddSubgroup) - QuotientAddGroup.mk (g x)) =
          QuotientAddGroup.mk (f z)
      rw [h x,sub_self,add_zero,h z]
    · dsimp
      abel
  have hy := congrFun heq y
  rw [←hy]
  abel
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
private theorem kfx (z : V2) :
    z ∈ Q ↔ -1 ≤ z 0 ∧ z 0 ≤ 1 ∧ -1 ≤ z 1 ∧ z 1 ≤ 1 ∧
      (z 0 = -1 ∨ z 0 = 1 ∨ z 1 = -1 ∨ z 1 = 1) := by
  rw [mem_sphere_zero_iff_norm]
  constructor
  · intro hz
    have h0 : |z 0| ≤ 1 := by simpa only [Real.norm_eq_abs,hz] using norm_le_pi_norm z 0
    have h1 : |z 1| ≤ 1 := by simpa only [Real.norm_eq_abs,hz] using norm_le_pi_norm z 1
    rcases abs_le.mp h0 with ⟨h0l,h0u⟩
    rcases abs_le.mp h1 with ⟨h1l,h1u⟩
    refine ⟨h0l,h0u,h1l,h1u,?_⟩
    by_contra hn
    push Not at hn
    have hh : ‖z‖ < 1 := (pi_norm_lt_iff (by norm_num : (0:ℝ) < 1)).mpr (by
      intro i
      fin_cases i
      · exact Real.norm_eq_abs (z 0) ▸ abs_lt.mpr
          ⟨lt_of_le_of_ne h0l hn.1.symm,lt_of_le_of_ne h0u hn.2.1⟩
      · exact Real.norm_eq_abs (z 1) ▸ abs_lt.mpr
          ⟨lt_of_le_of_ne h1l hn.2.2.1.symm,lt_of_le_of_ne h1u hn.2.2.2⟩)
    exact (ne_of_lt hh) hz
  · rintro ⟨h0l,h0u,h1l,h1u,n8⟩
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      fin_cases i
      · exact Real.norm_eq_abs (z 0) ▸ abs_le.mpr ⟨h0l,h0u⟩
      · exact Real.norm_eq_abs (z 1) ▸ abs_le.mpr ⟨h1l,h1u⟩
    · rcases n8 with h | h | h | h
      · simpa only [h,norm_neg,norm_one] using norm_le_pi_norm z 0
      · simpa only [h,norm_one] using norm_le_pi_norm z 0
      · simpa only [h,norm_neg,norm_one] using norm_le_pi_norm z 1
      · simpa only [h,norm_one] using norm_le_pi_norm z 1
theorem aaNl
    {a b : ℝ} (ha : -1 < a) (hab : a < b) (hb : b < 1) :
    IsPreconnected (Q \ {z : V2 | z 0 = -1 ∧ a < z 1 ∧ z 1 < b}) := by
  let left : ℝ → V2 := fun t => ![-1,t]
  let bottom : ℝ → V2 := fun t => ![t,-1]
  let right : ℝ → V2 := fun t => ![1,t]
  let top : ℝ → V2 := fun t => ![t,1]
  have hl : Continuous left := by fun_prop
  have aaNm : Continuous bottom := by fun_prop
  have hr : Continuous right := by fun_prop
  have ht : Continuous top := by fun_prop
  let E0 := left '' Icc (-1) a
  let E1 := bottom '' Icc (-1) 1
  let E2 := right '' Icc (-1) 1
  let E3 := top '' Icc (-1) 1
  let E4 := left '' Icc b 1
  have hc0 : IsPreconnected E0 := isPreconnected_Icc.image _ hl.continuousOn
  have hc1 : IsPreconnected E1 := isPreconnected_Icc.image _ aaNm.continuousOn
  have hc2 : IsPreconnected E2 := isPreconnected_Icc.image _ hr.continuousOn
  have hc3 : IsPreconnected E3 := isPreconnected_Icc.image _ ht.continuousOn
  have hc4 : IsPreconnected E4 := isPreconnected_Icc.image _ hl.continuousOn
  have h01 : IsPreconnected (E0 ∪ E1) := hc0.union ![-1,-1]
    ⟨-1,⟨le_rfl,ha.le⟩,rfl⟩ ⟨-1,⟨le_rfl,by norm_num⟩,rfl⟩ hc1
  have h012 : IsPreconnected (E0 ∪ E1 ∪ E2) := h01.union ![1,-1]
    (Or.inr ⟨1,⟨by norm_num,le_rfl⟩,rfl⟩) ⟨-1,⟨le_rfl,by norm_num⟩,rfl⟩ hc2
  have aaNn : IsPreconnected (E0 ∪ E1 ∪ E2 ∪ E3) := h012.union ![1,1]
    (Or.inr ⟨1,⟨by norm_num,le_rfl⟩,rfl⟩) ⟨1,⟨by norm_num,le_rfl⟩,rfl⟩ hc3
  have hconn : IsPreconnected (E0 ∪ E1 ∪ E2 ∪ E3 ∪ E4) := aaNn.union ![-1,1]
    (Or.inr ⟨-1,⟨le_rfl,by norm_num⟩,rfl⟩) ⟨1,⟨hb.le,le_rfl⟩,rfl⟩ hc4
  have hEq : Q \ {z : V2 | z 0 = -1 ∧ a < z 1 ∧ z 1 < b} =
      E0 ∪ E1 ∪ E2 ∪ E3 ∪ E4 := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨h0l,h0u,h1l,h1u,n8⟩ := (kfx z).mp hz.1
      have hvec : ![z 0,z 1] = z := by ext i; fin_cases i <;> rfl
      rcases n8 with h | h | h | h
      · by_cases hh : z 1 ≤ a
        · exact Or.inl (Or.inl (Or.inl (Or.inl
            ⟨z 1,⟨h1l,hh⟩,by dsimp only [left]; rw [←h]; exact hvec⟩)))
        · have hh' : b ≤ z 1 := le_of_not_gt (fun hn => hz.2 ⟨h,lt_of_not_ge hh,hn⟩)
          exact Or.inr ⟨z 1,⟨hh',h1u⟩,by dsimp only [left]; rw [←h]; exact hvec⟩
      · exact Or.inl (Or.inl (Or.inr
          ⟨z 1,⟨h1l,h1u⟩,by dsimp only [right]; rw [←h]; exact hvec⟩))
      · exact Or.inl (Or.inl (Or.inl (Or.inr
          ⟨z 0,⟨h0l,h0u⟩,by dsimp only [bottom]; rw [←h]; exact hvec⟩)))
      · exact Or.inl (Or.inr
          ⟨z 0,⟨h0l,h0u⟩,by dsimp only [top]; rw [←h]; exact hvec⟩)
    · rintro z ((((hz|hz)|hz)|hz)|hz)
      all_goals obtain ⟨t,ht,rfl⟩ := hz
      all_goals
        constructor
        · apply (kfx _).mpr
          dsimp only [left,bottom,right,top,Matrix.cons_val_zero,Matrix.cons_val_one,
            Matrix.head_cons]
          constructor <;> try norm_num
          all_goals first | exact ht.1 | exact ht.2 | omega |
            (constructor <;> linarith [ht.1,ht.2])
        · dsimp only [left,bottom,right,top,mem_ofPred_eq,Matrix.cons_val_zero,
            Matrix.cons_val_one,Matrix.head_cons]
          intro hh
          rcases hh with ⟨h,hlo,hhi⟩
          all_goals linarith [ht.1,ht.2]
  rw [hEq]
  exact hconn
theorem aaNo
    {a b : ℝ} (ha : -1 < a) (hab : a < b) (hb : b < 1) :
    ![-1,a] ∈ Q \ {z : V2 | z 0 = -1 ∧ a < z 1 ∧ z 1 < b} ∧
    ![-1,b] ∈ Q \ {z : V2 | z 0 = -1 ∧ a < z 1 ∧ z 1 < b} := by
  constructor
  · refine ⟨(kfx _).mpr ?_,?_⟩
    · simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
      exact ⟨le_rfl,by norm_num,ha.le,(hab.trans hb).le,Or.inl trivial⟩
    · simp
  · refine ⟨(kfx _).mpr ?_,?_⟩
    · simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
      exact ⟨le_rfl,by norm_num,(ha.trans hab).le,hb.le,Or.inl trivial⟩
    · simp
end PoincareMT.aY
end
section
noncomputable section
open Set Geometry
namespace PoincareMT.aY.qVQ
def dIq (L w : ℝ) : ℝ := (2 - L⁻¹) * w
def value (L w t : ℝ) : ℝ :=
  aPj.value 2 (dIq L w)
    (aPj.value (2 * L)⁻¹ w (L * t))
private theorem qVR (d w t : ℝ) (hw : 0 ≤ w) :
    aPj.value d w (-t) = -aPj.value d w t := by
  by_cases ht : t ≤ -w
  · rw [aPj.ef2 hw ht,
      aPj.df2 hw (by linarith)]
    ring
  · by_cases ht' : t ≤ w
    · rw [aPj.c4r ⟨by linarith, ht'⟩,
        aPj.c4r ⟨by linarith, by linarith⟩]
    · rw [aPj.ef2 hw (show -t ≤ -w by linarith),
        aPj.df2 hw (show w ≤ t by linarith)]
      ring
theorem f7y {L w : ℝ} (hL : 1 < L) (hw : 0 ≤ w) :
    w ≤ dIq L w := by
  have hi : L⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr hL.le
  unfold dIq
  nlinarith
theorem mLx {L w : ℝ} (hL : 1 < L) (hw : 0 ≤ w) (t : ℝ) :
    value L w (-t) = -value L w t := by
  simp only [value, mul_neg]
  rw [qVR _ _ _ hw,
    qVR _ _ _ (hw.trans (f7y hL hw))]
theorem f5M {L w : ℝ} (hL : 1 < L) (hw : 0 ≤ w) :
    StrictMono (value L w) := by
  exact (aPj.f5M (by norm_num : (0 : ℝ) < 2)
    (hw.trans (f7y hL hw))).comp
      ((aPj.f5M (by positivity : 0 < (2 * L)⁻¹) hw).comp
        (strictMono_id.const_mul (by linarith : 0 < L)))
theorem qVS {L w t : ℝ} (hL : 1 < L) (hw : 0 ≤ w)
    (ht : dIq L w ≤ t) : value L w t = t := by
  have hLp : 0 < L := by linarith
  have hL0 : L ≠ 0 := ne_of_gt hLp
  have hwt : w ≤ t := (f7y hL hw).trans ht
  have hLt : w ≤ L * t := by nlinarith
  have hm : aPj.value (2 * L)⁻¹ w (L * t) =
      t / 2 + (1 - (2 * L)⁻¹) * w := by
    rw [aPj.df2 hw hLt]
    field_simp
  have hmge : dIq L w ≤ t / 2 + (1 - (2 * L)⁻¹) * w := by
    have hid : (2 * L)⁻¹ = L⁻¹ / 2 := by field_simp
    rw [hid]
    unfold dIq at ht ⊢
    nlinarith
  rw [value, hm, aPj.df2
    (hw.trans (f7y hL hw)) hmge]
  unfold dIq
  field_simp
  ring
theorem qVT {L w t : ℝ} (hL : 1 < L) (hw : 0 ≤ w)
    (ht : dIq L w ≤ |t|) : value L w t = t := by
  by_cases ht0 : 0 ≤ t
  · exact qVS hL hw (by simpa only [abs_of_nonneg ht0] using ht)
  · have hn := qVS hL hw
      (show dIq L w ≤ -t by simpa only [abs_of_neg (lt_of_not_ge ht0)] using ht)
    rw [mLx hL hw] at hn
    linarith
theorem iPB {L : ℝ} (hL : 1 < L) (t : ℝ) : value L 0 t = t :=
  qVT hL le_rfl (by simp [dIq])
theorem aaOK {L w : ℝ} (hL : 1 < L) (hw : 0 ≤ w) : value L w 0 = 0 := by
  have h := mLx hL hw 0
  simp only [neg_zero] at h
  linarith
theorem aaOL {L w : ℝ} (hL : 1 < L) (hw : 0 ≤ w) :
    value L w (w / L) = w := by
  have hL0 : L ≠ 0 := ne_of_gt (show 0 < L by linarith)
  have he : L * (w / L) = w := by field_simp
  rw [value, he, aPj.c4r ⟨by linarith, le_rfl⟩,
    aPj.c4r ⟨by
      have := f7y hL hw
      linarith, f7y hL hw⟩]
theorem aaOM {L w t : ℝ} (hL : 1 < L) (hw : 0 ≤ w)
    (ht : w / L < |t|) : w < |value L w t| := by
  have hpos : w < value L w |t| := by
    calc
      w = value L w (w / L) := (aaOL hL hw).symm
      _ < value L w |t| := f5M hL hw ht
  by_cases ht0 : 0 ≤ t
  · rw [abs_of_nonneg ht0] at hpos
    exact hpos.trans_le (le_abs_self _)
  · rw [abs_of_neg (lt_of_not_ge ht0), mLx hL hw] at hpos
    exact hpos.trans_le (neg_le_abs _)
def homeomorph {E : Type*} [Qd E]
    (L : ℝ) (hL : 1 < L) (w : E → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hc : Qg w) : (E × ℝ) ≃ₜ (E × ℝ) :=
  ((aPj.homeomorph L (by linarith) (fun _ => 0)
    (fun _ => le_rfl) continuous_const).trans
      (aPj.homeomorph (2 * L)⁻¹ (by positivity) w hw hc)).trans
    (aPj.homeomorph 2 (by norm_num)
      (fun x => dIq L (w x))
      (fun x => (hw x).trans (f7y hL (hw x)))
      (continuous_const.mul hc))
theorem homeomorph_apply {E : Type*} [Qd E]
    (L : ℝ) (hL : 1 < L) (w : E → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hc : Qg w) (z : E × ℝ) :
    homeomorph L hL w hw hc z = (z.1, value L (w z.1) z.2) := by
  change (_, aPj.value 2 _
    (aPj.value (2 * L)⁻¹ _ (aPj.value L 0 _))) = _
  rw [aPj.iPB]
  rfl
theorem gSP {E : Type*}
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (L : ℝ) (hL : 1 < L) (w : E → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hc : Qg w) (hPL : k7 w univ) :
    (homeomorph L hL w hw hc).toOpenPartialHomeomorph ∈
      jz (E × ℝ) := by
  have hz : k7 (fun _ : E => (0 : ℝ)) univ :=
    adV (ContinuousAffineMap.const ℝ E 0) isOpen_univ
  have hb : k7 (fun x => dIq L (w x)) univ := by
    exact ((adV
      ((2 - L⁻¹) • ContinuousAffineMap.id ℝ ℝ) isOpen_univ).comp hPL).mono
        isOpen_univ (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
  unfold homeomorph
  rw [Homeomorph.trans_toOpenPartialHomeomorph, Homeomorph.trans_toOpenPartialHomeomorph]
  exact (jz (E × ℝ)).trans
    ((jz (E × ℝ)).trans
      (aPj.gSP _ _ _ _ _ hz)
      (aPj.gSP _ _ _ _ _ hPL))
    (aPj.gSP _ _ _ _ _ hb)
def egZ (r s : ℝ) (x : ℝ × ℝ) : ℝ :=
  min 1 (max 0 ((s - r)⁻¹ * (s - ‖x‖)))
theorem aaON {r s : ℝ} (hrs : r < s) :
    Qg (egZ r s) ∧
    (∀ x, egZ r s x ∈ Icc (0 : ℝ) 1) ∧
    (∀ x, ‖x‖ ≤ r → egZ r s x = 1) ∧
    (∀ x, s ≤ ‖x‖ → egZ r s x = 0) := by
  refine ⟨by unfold egZ; fun_prop, ?_, ?_, ?_⟩
  · intro x
    exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  · intro x hx
    have h : 1 ≤ (s - r)⁻¹ * (s - ‖x‖) := by
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ (sub_pos.mpr hrs)).mpr (by linarith)
    exact min_eq_left (h.trans (le_max_right _ _))
  · intro x hx
    have h : (s - r)⁻¹ * (s - ‖x‖) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (sub_nonneg.mpr hrs.le))
        (sub_nonpos.mpr hx)
    simp only [egZ, max_eq_left h, min_eq_right (show (0 : ℝ) ≤ 1 by norm_num)]
theorem aaOO (r s : ℝ) :
    k7 (egZ r s) univ := by
  have hfst := adV
    (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap isOpen_univ
  have hsnd := adV
    (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap isOpen_univ
  have hn : k7 (norm : (ℝ × ℝ) → ℝ) univ := by
    exact ((hfst.max hfst.neg).max (hsnd.max hsnd.neg)).congr
      (fun x _ => by simp only [Prod.norm_def, Real.norm_eq_abs, abs_eq_max_neg]; rfl)
  have ha := adV
    (((s - r)⁻¹ : ℝ) •
      (ContinuousAffineMap.const ℝ ℝ s - ContinuousAffineMap.id ℝ ℝ)) isOpen_univ
  have hh : k7 (fun x : ℝ × ℝ =>
      (s - r)⁻¹ * (s - ‖x‖)) univ := by
    exact (ha.comp hn).mono isOpen_univ (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
  exact (adV
    (ContinuousAffineMap.const ℝ (ℝ × ℝ) 1) isOpen_univ).min
    ((adV
      (ContinuousAffineMap.const ℝ (ℝ × ℝ) 0) isOpen_univ).max hh)
theorem aaOP {r s η : ℝ}
    (hrs : r < s) (hη : 0 < η) :
    ∃ v : ℝ, 0 < v ∧ v < 2 ∧
      ∃ H : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ),
      H.toOpenPartialHomeomorph ∈ jz ((ℝ × ℝ) × ℝ) ∧
      (∀ z, (H z).1 = z.1) ∧
      (∀ x, H (x, 0) = (x, 0)) ∧
      (∀ z, s ≤ ‖z.1‖ ∨ v ≤ |z.2| → H z = z) ∧
      ∀ z, ‖z.1‖ ≤ r → η ≤ |z.2| → 1 < |(H z).2| := by
  let L : ℝ := 2 + η⁻¹
  have hL : 1 < L := by
    have := inv_pos.mpr hη
    dsimp [L]
    linarith
  have hLη : L⁻¹ < η := by
    have hp : 0 < L := by linarith
    rw [inv_eq_one_div]
    apply (div_lt_iff₀ hp).mpr
    dsimp [L]
    rw [mul_add, mul_inv_cancel₀ (ne_of_gt hη)]
    linarith
  obtain ⟨hc, hw, lP, hout⟩ := aaON hrs
  let H := homeomorph L hL (egZ r s) (fun x => (hw x).1) hc
  have hval := homeomorph_apply L hL (egZ r s) (fun x => (hw x).1) hc
  have hi : 0 < L⁻¹ := inv_pos.mpr (by linarith)
  have hi1 : L⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr hL.le
  refine ⟨2 - L⁻¹, by linarith, by linarith, H,
    gSP L hL _ _ hc
    (aaOO r s), ?_, ?_, ?_, ?_⟩
  · intro z
    change (homeomorph L hL (egZ r s) (fun x => (hw x).1) hc z).1 = z.1
    rw [hval]
  · intro x
    rw [show H (x, 0) = _ from hval _, aaOK hL (hw x).1]
  · intro z hz
    rw [show H z = _ from hval _]
    apply Prod.ext
    · rfl
    change value L (egZ r s z.1) z.2 = z.2
    rcases hz with hz | hz
    · rw [hout _ hz, iPB hL]
    · apply qVT hL (hw z.1).1
      have hw0 := (hw z.1).1
      have hw1 := (hw z.1).2
      unfold dIq
      nlinarith
  · intro z hz ht
    rw [show H z = _ from hval _, lP _ hz]
    exact aaOM hL (by norm_num) (by simpa only [one_div] using hLη.trans_le ht)
theorem aaOQ
    {C : Set ((ℝ × ℝ) × ℝ)} (hC : Qf C)
    (hCr : ∀ z ∈ C, ‖z.1‖ < 1) (hC0 : ∀ z ∈ C, z.2 ≠ 0) :
    ∃ s v : ℝ, 0 < s ∧ s < 1 ∧ 0 < v ∧ v < 2 ∧
      ∃ H : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ),
        H.toOpenPartialHomeomorph ∈ jz ((ℝ × ℝ) × ℝ) ∧
        (∀ z, (H z).1 = z.1) ∧
        (∀ x, H (x, 0) = (x, 0)) ∧
        (∀ z, s ≤ ‖z.1‖ ∨ v ≤ |z.2| → H z = z) ∧
        ∀ z ∈ C, 1 < |(H z).2| := by
  obtain ⟨ε, hε, hr⟩ := hC.exists_forall_le'
    (show ContinuousOn (fun z : (ℝ × ℝ) × ℝ => 1 - ‖z.1‖) C by fun_prop)
    (fun z hz => sub_pos.mpr (hCr z hz))
  obtain ⟨η, hη, ht⟩ := hC.exists_forall_le'
    (show ContinuousOn (fun z : (ℝ × ℝ) × ℝ => |z.2|) C by fun_prop)
    (fun z hz => abs_pos.mpr (hC0 z hz))
  let r := max 0 (1 - ε)
  let s := (r + 1) / 2
  have hr0 : 0 ≤ r := le_max_left _ _
  have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
  have hrs : r < s := by dsimp [s]; linarith
  obtain ⟨v, hv0, hv2, H, hH, hfst, hzero, hfix, aJy⟩ :=
    aaOP hrs hη
  refine ⟨s, v, by dsimp [s]; linarith, by dsimp [s]; linarith, hv0, hv2,
    H, hH, hfst, hzero, hfix, ?_⟩
  intro z hz
  apply aJy z ?_ (ht z hz)
  exact (show ‖z.1‖ ≤ 1 - ε by linarith [hr z hz]).trans (le_max_right _ _)
end PoincareMT.aY.qVQ
end
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "Q2" => sphere (0 : Fin 2 → ℝ) 1
theorem aaFI
    {X : Type*} [Qd X] [T2Space X]
    {U : Set P2} {a b c d : P2} (hU : c8 ℝ U {a,b})
    (hab : a ≠ b) {n : ℕ} (P : Polygon P2 (n+3))
    (hP : P.vH) (hPi : Function.Injective P)
    (hc : c ∈ P.boundary ℝ) (hd : d ∈ P.boundary ℝ) (hcd : c ≠ d)
    {f g : P2 → X} (hf : Qk f U) (hg : Qk g (P.boundary ℝ))
    (hfi : InjOn f U) (hgi : InjOn g (P.boundary ℝ))
    (h0 : f a = g c) (h1 : f b = g d)
    (hinter : f '' U ∩ g '' P.boundary ℝ = {f a,f b}) :
    ∃ V W : Set P2, c8 ℝ V {c,d} ∧ c8 ℝ W {c,d} ∧
      V ∪ W = P.boundary ℝ ∧ V ∩ W = {c,d} ∧
      ∃ gamma delta : C(Q2,X), Function.Injective gamma ∧ Function.Injective delta ∧
        range gamma = f '' U ∪ g '' V ∧ range delta = f '' U ∪ g '' W ∧
        range gamma ∩ range delta = f '' U := by
  obtain ⟨V,W,hV,hW,hcover,hVW⟩ := P.e1m hP hPi hc hd hcd
  have hVP : V ⊆ P.boundary ℝ := subset_union_left.trans hcover.subset
  have hWP : W ⊆ P.boundary ℝ := subset_union_right.trans hcover.subset
  have j8 {T : Set P2} (hT : c8 ℝ T {c,d}) (hTP : T ⊆ P.boundary ℝ) :
      f '' U ∩ g '' T = {f a,f b} := by
    apply Subset.antisymm
    · exact (inter_subset_inter_right _ (image_mono hTP)).trans hinter.subset
    · rintro x (rfl | rfl)
      · exact ⟨mem_image_of_mem f (hU.1 (Or.inl rfl)),⟨c,hT.1 (Or.inl rfl),h0.symm⟩⟩
      · exact ⟨mem_image_of_mem f (hU.1 (Or.inr rfl)),⟨d,hT.1 (Or.inr rfl),h1.symm⟩⟩
  obtain ⟨gamma,kN,hrange⟩ := qSN hU hV hab hcd
    hf (hg.mono hVP) hfi (hgi.mono hVP) h0 h1 (j8 hV hVP)
  obtain ⟨delta,hdelta,ht8⟩ := qSN hU hW hab hcd
    hf (hg.mono hWP) hfi (hgi.mono hWP) h0 h1 (j8 hW hWP)
  refine ⟨V,W,hV,hW,hcover,hVW,gamma,delta,kN,hdelta,hrange,ht8,?_⟩
  rw [hrange,ht8]
  apply Subset.antisymm
  · rintro x ⟨hx | hx,hx' | hx'⟩
    · exact hx
    · exact hx
    · exact hx'
    · obtain ⟨v,hv,hvx⟩ := hx
      obtain ⟨w,hw,hwx⟩ := hx'
      have hvw := hgi (hVP hv) (hWP hw) (hvx.trans hwx.symm)
      have j6 := hVW.subset ⟨hv,hvw ▸ hw⟩
      rcases j6 with hv | hv
      · exact ⟨a,hU.1 (Or.inl rfl),h0.trans ((congrArg g hv.symm).trans hvx)⟩
      · exact ⟨b,hU.1 (Or.inr rfl),h1.trans ((congrArg g hv.symm).trans hvx)⟩
  · exact fun x hx => ⟨Or.inl hx,Or.inl hx⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace Set
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
  [FiniteDimensional ℝ F]
theorem c8.aay7
    {C bd : Set E} (hC : c8 F C bd)
    (hdim : Module.finrank ℝ F = Module.finrank ℝ E)
    (e : C ≃ₜ C) (he : e.f8)
    (hfix : ∀ x : C, (x : E) ∈ bd → e x = x) :
    ∃ G : E ≃ₜ E,
      (∀ x : C, G x = (e x : E)) ∧
      (∀ x ∉ interior C, G x = x) ∧
      (∀ (K : SimplicialComplex ℝ E), K.faces.Finite →
        fF (G : E → E) K.space) ∧
      G.toOpenPartialHomeomorph ∈ jz E := by
  have cW : frontier C = bd := hC.aGR hdim
  have hclosed := hC.isCompact.isClosed
  have dYA : ∀ x : C, (x : E) ∈ frontier C → e x = x := by
    intro x hx
    exact hfix x (cW ▸ hx)
  let G := e.aY7 hclosed dYA
  have hfinite (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) :
      fF (G : E → E) K.space :=
    he.kcB hclosed dYA K hK
  refine ⟨G, ?_, ?_, hfinite, ?_⟩
  · intro x
    exact e.bBo hclosed dYA x.property
  · intro x hx
    exact e.kgE hclosed dYA hx
  · apply G.toOpenPartialHomeomorph.iMM
    intro x _
    obtain ⟨K, hK, hxK, _⟩ :=
      SimplicialComplex.a3s
        isCompact_singleton isOpen_univ (singleton_subset_iff.mpr (mem_univ x))
    exact ⟨K.space, hxK (mem_singleton x), hfinite K hK⟩
end Set
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qj E]
theorem qZh
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hLK : L ≤ K)
    (hpure : ∀ t ∈ K.faces, ∃ u ∈ K.faces, t ⊆ u ∧ u.card = 4)
    (aIs : ∀ t ∈ L.faces, t.card ≤ 3)
    {s : Finset E}
    (bGX : ∀ t ∈ K.faces, s ⊆ t → t.card = 3 →
      (t ∈ L.faces → (K.aaQ t).vertices.ncard = 1) ∧
      (t ∉ L.faces → (K.aaQ t).vertices.ncard = 2))
    (_hs : s ∈ L.faces) (hscard : s.card = 2)
    (rP : (L.aaQ s).vertices.ncard = 2)
    (hconn : IsConnected (K.aaQ s).space) :
    c8 ℝ (K.aaQ s).space (L.aaQ s).space := by
  classical
  let J := K.aaQ s
  have hJ : J.faces.Finite := cwM hK s
  have iMy : L.aaQ s ≤ J := fun _ ht =>
    ⟨hLK ht.1, ht.2.1, hLK ht.2.2⟩
  have dgF : ∀ t ∈ J.faces, ∃ u ∈ J.faces, u.card = 2 ∧ t ⊆ u := by
    intro t ht
    obtain ⟨u, hu, hstu, hucard⟩ := hpure (s ∪ t) ht.2.2
    have hsu : s ⊆ u := Finset.subset_union_left.trans hstu
    have hcard : (u \ s).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsu, hucard, hscard]
    refine ⟨u \ s, ⟨K.down_closed hu Finset.sdiff_subset
      (Finset.card_pos.mp (by omega)), ?_, ?_⟩, hcard, ?_⟩
    · exact Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx)
    · simpa only [Finset.union_sdiff_of_subset hsu] using hu
    · intro x hx
      exact Finset.mem_sdiff.mpr ⟨hstu (Finset.mem_union_right s hx),
        fun hxs => Finset.disjoint_left.mp ht.2.1 hxs hx⟩
  have hdegree (v : J.vertices) :
      (J.lJ.pZ.neighborSet v).ncard =
        if s ∪ {v.val} ∈ L.faces then 1 else 2 := by
    rw [K.mNv]
    have hv : v.val ∉ s := (K.cwm s v.property).2
    have htri : (s ∪ {v.val}).card = 3 := by
      rw [Finset.union_singleton, Finset.card_insert_of_notMem hv, hscard]
    by_cases h : s ∪ {v.val} ∈ L.faces
    · rw [if_pos h]
      exact (bGX _ v.property.2.2 Finset.subset_union_left htri).1 h
    · rw [if_neg h]
      exact (bGX _ v.property.2.2 Finset.subset_union_left htri).2 h
  have aSm (v : J.vertices) :
      (J.lJ.pZ.neighborSet v).ncard = 1 ↔
        v.val ∈ (L.aaQ s).vertices := by
    rw [hdegree]
    by_cases h : s ∪ {v.val} ∈ L.faces
    · rw [if_pos h]
      exact iff_of_true rfl ⟨L.down_closed h Finset.subset_union_right
        (Finset.singleton_nonempty _), v.property.2.1, h⟩
    · rw [if_neg h]
      exact iff_of_false (by omega) (fun hv => h hv.2.2)
  have mNw : (L.aaQ s).vertices.Nonempty := by
    by_contra hn
    have hzero := Set.not_nonempty_iff_eq_empty.mp hn
    rw [hzero, Set.ncard_empty] at rP
    omega
  have hsome : ∃ v : J.vertices,
      (J.lJ.pZ.neighborSet v).ncard = 1 := by
    obtain ⟨v, hv⟩ := mNw
    let w : J.vertices := ⟨v, iMy hv⟩
    exact ⟨w, (aSm w).mpr hv⟩
  have fq : Subtype.val '' {v : J.vertices |
      (J.lJ.pZ.neighborSet v).ncard = 1} =
        (L.aaQ s).vertices := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (aSm v).mp hv
    · intro hx
      let v : J.vertices := ⟨x, iMy hx⟩
      exact ⟨v, (aSm v).mpr hx, rfl⟩
  have bQL : (L.aaQ s).space = (L.aaQ s).vertices := by
    apply subset_antisymm
    · intro x hx
      obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
      have hcard := aIs _ ht.2.2
      rw [Finset.card_union_of_disjoint ht.2.1, hscard] at hcard
      have hpos := Finset.card_pos.mpr (L.nonempty_of_mem_faces ht.1)
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (show t.card = 1 by omega)
      have hxv : x = v := by
        simpa only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] using hxt
      subst x
      exact ht
    · exact (L.aaQ s).vertices_subset_space
  have hball := J.qQe hJ dgF
    (J.bns hJ hconn)
    (fun v => by rw [hdegree]; split_ifs <;> omega) hsome
  rwa [fq, ← bQL] at hball
theorem aaXw
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hLK : L ≤ K)
    (hpure : ∀ t ∈ K.faces, ∃ u ∈ K.faces, t ⊆ u ∧ u.card = 4)
    (aIs : ∀ t ∈ L.faces, t.card ≤ 3)
    (bGX : ∀ t ∈ K.faces, t.card = 3 →
      (t ∈ L.faces → (K.aaQ t).vertices.ncard = 1) ∧
      (t ∉ L.faces → (K.aaQ t).vertices.ncard = 2))
    {s : Finset E} (_hs : s ∈ L.faces) (hscard : s.card = 2)
    (rP : (L.aaQ s).vertices.ncard = 2)
    (hconn : IsConnected (K.aaQ s).space) :
    c8 ℝ (K.aaQ s).space (L.aaQ s).space :=
  K.qZh L hK hLK hpure aIs
    (fun t ht _ => bGX t ht) _hs hscard rP hconn
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem qNg
    {κ : Type*} [Finite κ] {A O R : Set V3}
    (hA : Qf A) (hO : IsOpen O) (hAO : A ⊆ O)
    (abp : ∀ x ∈ O, ∃ Q : Qb V3 V3,
      x ∈ Q.source ∧ k7 Q Q.source ∧
      (Q.source ⊆ interior R ∨
        ∃ (ell : V3 →ᴬ[ℝ] ℝ), ell.toAffineMap.linear ≠ 0 ∧
          ∀ y ∈ Q.source, y ∈ R ↔ 0 ≤ ell (Q y)))
    (P : κ → SimplicialComplex ℝ V3) (hP : ∀ i, (P i).faces.Finite) :
    ∃ (K : SimplicialComplex ℝ V3)
      (M : Sum Bool κ → SimplicialComplex ℝ V3),
      K.faces.Finite ∧ A ⊆ interior K.space ∧ K.space ⊆ O ∧
      (∀ i, M i ≤ K ∧ (M i).faces.Finite ∧
        ∀ f ∈ K.faces, (∀ v ∈ f, v ∈ (M i).vertices) → f ∈ (M i).faces) ∧
      (M (.inl false)).space = K.space ∩ R ∧
      (M (.inl true)).space = K.space ∩ frontier R ∧
      ∀ i, (M (.inr i)).space = K.space ∩ R ∩ (P i).space := by
  classical
  obtain ⟨C, hC, hAC, hCO⟩ :=
    SimplicialComplex.a3s hA hO hAO
  obtain ⟨reg, fr, hreg, hfr, gRZ, hfrs⟩ :=
    aaW6 C hC (fun x hx => abp x (hCO hx))
  have aKo (i : κ) : ∃ L : SimplicialComplex ℝ V3,
      L.faces.Finite ∧ L.space = C.space ∩ R ∩ (P i).space := by
    obtain ⟨L, hL, hLs⟩ := reg.a2f (P i) hreg (hP i)
    exact ⟨L, hL, hLs.trans (by rw [gRZ])⟩
  choose L hL hLs using aKo
  let N : Sum Bool κ → SimplicialComplex ℝ V3 := fun i =>
    match i with
    | .inl false => reg
    | .inl true => fr
    | .inr j => L j
  have hN (i : Sum Bool κ) : (N i).faces.Finite := by
    rcases i with b | j
    · cases b
      · exact hreg
      · exact hfr
    · exact hL j
  have hNC (i : Sum Bool κ) : (N i).space ⊆ C.space := by
    rcases i with b | j
    · cases b
      · exact gRZ.subset.trans inter_subset_left
      · exact hfrs.subset.trans inter_subset_left
    · exact (hLs j).subset.trans (inter_subset_left.trans inter_subset_left)
  obtain ⟨K, M, hK, hKC, hM⟩ :=
    C.b27 hC N hN hNC
  refine ⟨K, M, hK, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hKC.aaN] using hAC
  · exact hKC.aaN.subset.trans hCO
  · intro i
    exact ⟨(hM i).1, hK.subset (hM i).1, (hM i).2.2⟩
  · exact (hM (.inl false)).2.1.trans (gRZ.trans (by rw [hKC.aaN]))
  · exact (hM (.inl true)).2.1.trans (hfrs.trans (by rw [hKC.aaN]))
  · intro i
    exact (hM (.inr i)).2.1.trans ((hLs i).trans (by rw [hKC.aaN]))
end PoincareMT.aY
end
section
open Set Geometry
namespace Set
theorem c8.aN8
    {V X : Type*} [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
    [Qa X] [Qc ℝ X] [FiniteDimensional ℝ X]
    {a r : Set X} (ha : c8 V a r) :
    ∃ K L : SimplicialComplex ℝ X,
      K.faces.Finite ∧ K.space = a ∧ L.faces.Finite ∧ L.space = r := by
  obtain ⟨hra, c, hc, hcv, hne, e, he, hr⟩ := ha
  have bjN := he
  obtain ⟨f, ⟨K, hK, hKa, hf⟩, heval⟩ := bjN
  have hi := he.symm
  have mNx := hi
  obtain ⟨g, ⟨J, hJ, hJc, hg⟩, dtV⟩ := mNx
  have cW := J.a8j hc.isClosed hcv hne hJc
  have hmem (y : c) : (y : V) ∈ frontier c ↔ (e.symm y : X) ∈ r := by
    simpa only [e.apply_symm_apply] using (hr (e.symm y)).symm
  have hR := hi.aqz hc.isClosed.frontier_subset hra hmem
    (J.aVZ c) (J.a8i c hJ) cW
  obtain ⟨_, ⟨L, hL, hLr, _⟩, _⟩ := hR.symm
  exact ⟨K, L, hK, hKa, hL, hLr⟩
end Set
namespace Geometry.SimplicialComplex
theorem aaXx
    {V X ι : Type*} [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
    [Qa X] [Qc ℝ X] [FiniteDimensional ℝ X] [Finite ι]
    (K : SimplicialComplex ℝ X) (hK : K.faces.Finite)
    (a r : ι → Set X) (ha : ∀ i, c8 V (a i) (r i))
    (haK : ∀ i, a i ⊆ K.space) :
    ∃ (R : SimplicialComplex ℝ X) (A B : ι → SimplicialComplex ℝ X),
      R.faces.Finite ∧ R.aqi K ∧ R.space = K.space ∧
      ∀ i, A i ≤ R ∧ B i ≤ A i ∧
        (A i).faces.Finite ∧ (B i).faces.Finite ∧
        (A i).space = a i ∧ (B i).space = r i ∧
        (∀ s ∈ R.faces, (∀ v ∈ s, v ∈ (A i).vertices) → s ∈ (A i).faces) ∧
        (∀ s ∈ R.faces, (∀ v ∈ s, v ∈ (B i).vertices) → s ∈ (B i).faces) := by
  classical
  choose J L hJ hJa hL hLr using fun i => (ha i).aN8
  let T : ι × Bool → SimplicialComplex ℝ X := fun j => if j.2 then J j.1 else L j.1
  have hT (j : ι × Bool) : (T j).faces.Finite := by
    rcases j with ⟨i, b⟩
    cases b
    · exact hL i
    · exact hJ i
  have hTK (j : ι × Bool) : (T j).space ⊆ K.space := by
    rcases j with ⟨i, b⟩
    cases b
    · exact (hLr i).subset.trans ((ha i).1.trans (haK i))
    · exact (hJa i).subset.trans (haK i)
  obtain ⟨R, C, hR, hRK, hC⟩ :=
    K.b27 hK T hT hTK
  have hCa (i : ι) : (C (i, true)).space = a i :=
    (hC (i, true)).2.1.trans (hJa i)
  have hCr (i : ι) : (C (i, false)).space = r i :=
    (hC (i, false)).2.1.trans (hLr i)
  refine ⟨R, (fun i => C (i, true)), (fun i => C (i, false)), hR, hRK,
    hRK.aaN, ?_⟩
  intro i
  have hBA : C (i, false) ≤ C (i, true) :=
    R.bYR _ _ (hC (i, false)).1 (hC (i, true)).1
      ((hCr i).subset.trans ((ha i).1.trans (hCa i).symm.subset))
  exact ⟨(hC (i, true)).1, hBA, hR.subset (hC (i, true)).1,
    hR.subset (hC (i, false)).1, hCa i, hCr i,
    (hC (i, true)).2.2, (hC (i, false)).2.2⟩
theorem mNy
    {V X ι : Type*} [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
    [Qa X] [Qc ℝ X] [FiniteDimensional ℝ X] [Finite ι]
    (K : SimplicialComplex ℝ X) (hK : K.faces.Finite)
    (a r : ι → Set X) (ha : ∀ i, c8 V (a i) (r i))
    (haK : ∀ i, a i ⊆ K.space)
    (hdis : Pairwise fun i j => Disjoint (a i) (a j))
    (hclosed : IsClosed (K.space \ ⋃ i, a i \ r i)) :
    ∃ (R P : SimplicialComplex ℝ X) (A B : ι → SimplicialComplex ℝ X),
      R.faces.Finite ∧ R.aqi K ∧ P ≤ R ∧ P.faces.Finite ∧
      P.space = K.space \ ⋃ i, a i \ r i ∧
      (∀ i, A i ≤ R ∧ B i ≤ A i ∧ B i ≤ P ∧
        (A i).space = a i ∧ (B i).space = r i) ∧
      ∀ J : SimplicialComplex ℝ X, J ≤ R →
        J.space ⊆ K.space \ ⋃ i, a i \ r i → J ≤ P := by
  obtain ⟨R, A, B, hR, hRK, hRs, hAB⟩ :=
    K.aaXx hK a r ha haK
  have awd : R.space \ ⋃ i, (A i).space \ (B i).space =
      K.space \ ⋃ i, a i \ r i := by
    simp only [hRs, fun i => (hAB i).2.2.2.2.1, fun i => (hAB i).2.2.2.2.2.1]
  obtain ⟨P, hPR, hP, hPs, aas⟩ :=
    R.aaXy hR A B (fun i => (hAB i).1)
      (fun i => (hAB i).2.1.trans (hAB i).1) (awd.symm ▸ hclosed)
  have f74 (i : ι) : r i ⊆ K.space \ ⋃ j, a j \ r j := by
    intro x hx
    refine ⟨haK i ((ha i).1 hx), ?_⟩
    intro eCz
    obtain ⟨j, hxj, hxr⟩ := mem_iUnion.mp eCz
    by_cases hij : i = j
    · exact hxr (hij ▸ hx)
    · exact disjoint_left.mp (hdis hij) ((ha i).1 hx) hxj
  refine ⟨R, P, A, B, hR, hRK, hPR, hP, hPs.trans awd, ?_, ?_⟩
  · intro i
    refine ⟨(hAB i).1, (hAB i).2.1, ?_,
      (hAB i).2.2.2.2.1, (hAB i).2.2.2.2.2.1⟩
    exact aas (B i) ((hAB i).2.1.trans (hAB i).1)
      (((hAB i).2.2.2.2.2.1.subset.trans (f74 i)).trans awd.symm.subset)
  · intro J hJR hJp
    exact aas J hJR (hJp.trans awd.symm.subset)
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
  [FiniteDimensional ℝ F]
theorem aaxA
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {b : Set E} (hball : c8 F K.space b)
    {f : E → F} (hf : K.n9 f) (hinj : InjOn f K.space)
    {s : Finset E} (hs : s ∈ K.faces) :
    ∃ t ∈ K.faces, s ⊆ t ∧ t.card = Module.finrank ℝ F + 1 := by
  classical
  let J := hf.afc hinj
  have hJ : J.faces.Finite := hf.apx hinj hK
  have hJs : J.space = f '' K.space := hf.akX hinj
  have bmC : c8 F J.space (f '' b) := by
    rw [hJs]
    exact hball.image (hf.afb hK) hinj
  have hreg : closure (interior J.space) = J.space :=
    bmC.bJ9 rfl
  have hsJ : s.image f ∈ J.faces :=
    (hf.aNm hinj (K.subset_space hs)).mpr hs
  have hsne : (convexHull ℝ (s.image f : Set F)).Nonempty :=
    (Finset.coe_nonempty.mpr (J.nonempty_of_mem_faces hsJ)).convexHull
  obtain ⟨x, hx⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _) hsne
  obtain ⟨t, ht, htcard, hxt⟩ := J.ftb hJ
    (hreg.symm.subset (J.convexHull_subset_space hsJ (intrinsicInterior_subset hx)))
  have hst := J.aIr hsJ ht hx hxt
  rw [hf.aq0 hinj] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  refine ⟨u, hu, ?_, ?_⟩
  · intro v hvs
    obtain ⟨w, hwu, hwv⟩ := Finset.mem_image.mp
      (hst (Finset.mem_image.mpr ⟨v, hvs, rfl⟩))
    exact hinj (K.subset_space hu hwu) (K.subset_space hs hvs) hwv ▸ hwu
  · exact (Finset.card_image_iff.mpr (hinj.mono (K.subset_space hu))).symm.trans htcard
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem oG.cDU
    {X ι : Type*} [Qd X]
    {e : ι → Qb X V3} {S : Set X}
    (s : oG e S) (G : X ≃ₜ X)
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (hG : ∀ i j, (e i).symm.trans (G.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3) :
    Nonempty (oG e (G '' S)) := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨B, hB, hBs, _⟩, _⟩, _⟩ :=
    (arl : c8 V3
      (closedBall (0 : V3) 1) (sphere (0 : V3) 1))
  let K := B.aVZ (closedBall (0 : V3) 1)
  have hK : K.faces.Finite := B.a8i _ hB
  have hKs : K.space = sphere (0 : V3) 1 := by
    rw [B.a8j isClosed_closedBall (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hBs,
      frontier_closedBall _ one_ne_zero]
  have hf : e5 e s.map K.space := hKs.symm ▸ s.afd
  refine ⟨{
    parametrization := s.parametrization.trans (G.image S)
    map := G ∘ s.map
    map_eq := ?_
    afd := ?_ }⟩
  · intro x
    change G (s.map x) = G (s.parametrization x)
    rw [s.map_eq x]
  · simpa only [hKs] using hf.cwp K hK G hcover hG
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem mGC
    {X κ : Type*} [Qd X] [Finite κ]
    (S : κ → Set X) (hclosed : ∀ i, IsClosed (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    {C : Set X} (hne : C.Nonempty) (hC : IsPreconnected C)
    (hsub : C ⊆ ⋃ i, S i) : ∃! i, C ⊆ S i := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hsub hx)
  let R : Set X := ⋃ j : {j : κ // j ≠ i}, S j.val
  have hR : IsClosed R := isClosed_iUnion_of_finite (fun j => hclosed j.val)
  have gPq : Disjoint (S i) R := by
    apply disjoint_left.mpr
    intro y hyi hyr
    obtain ⟨j, hyj⟩ := mem_iUnion.mp hyr
    exact disjoint_left.mp (hdis (Ne.symm j.property)) hyi hyj
  have hcover : C ⊆ S i ∪ R := by
    intro y hy
    obtain ⟨j, hyj⟩ := mem_iUnion.mp (hsub hy)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hyj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, hyj⟩)
  have hinter : C ∩ (S i ∩ R) = ∅ := by rw [gPq.inter_eq, inter_empty]
  have kH := isPreconnected_iff_subset_of_disjoint_closed.mp hC
    (S i) R (hclosed i) hR hcover hinter
  have hCi : C ⊆ S i := kH.resolve_right
    (fun h => disjoint_left.mp gPq hxi (h hx))
  refine ⟨i, hCi, ?_⟩
  intro j hj
  by_contra hji
  exact disjoint_left.mp (hdis hji) (hj hx) hxi
theorem qPu
    {X ι κ : Type*} [Qd X] [T2Space X] [Finite κ]
    {e : ι → Qb X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    {C : Set X} (hne : C.Nonempty) (hC : IsPreconnected C)
    (hsub : C ⊆ ⋃ i, S i) : ∃! i, C ⊆ S i :=
  mGC S
    (fun i => (sS i).isCompact.isClosed) hdis hne hC hsub
theorem aavE
    {X Y κ : Type*} [Qd X] [Qd Y] [Finite κ]
    (S : κ → Set Y) (hclosed : ∀ i, IsClosed (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (f : X → Y) (hf : Qg f) (x : X) (hx : f x ∈ ⋃ i, S i) :
    ∃! i, f x ∈ S i ∧
      connectedComponentIn (f ⁻¹' ⋃ j, S j) x = connectedComponentIn (f ⁻¹' S i) x := by
  have hconn := isConnected_connectedComponentIn_iff.mpr
    (show x ∈ f ⁻¹' ⋃ i, S i from hx)
  obtain ⟨i,hi,_⟩ := mGC S hclosed hdis
    (hconn.nonempty.image f) (hconn.isPreconnected.image f hf.continuousOn)
    (by rintro _ ⟨y,hy,rfl⟩; exact connectedComponentIn_subset (f ⁻¹' ⋃ i, S i) x hy)
  have hxi : f x ∈ S i := hi (mem_image_of_mem f (mem_connectedComponentIn hx))
  refine ⟨i,⟨hxi,Subset.antisymm ?_ ?_⟩,?_⟩
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx) (fun y hy => hi (mem_image_of_mem f hy))
  · exact connectedComponentIn_mono x (preimage_mono (subset_iUnion S i))
  · intro j hj
    by_contra hji
    exact disjoint_left.mp (hdis hji) hj.1 hxi
theorem aavF
    {X ι κ : Type*} [Qd X] [T2Space X] [Finite κ]
    {e : ι → Qb X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j)) (dQ : X ≃ₜ X)
    {C : Set X} (hne : C.Nonempty) (hC : IsPreconnected C)
    (hsub : C ⊆ dQ '' (⋃ i, S i)) : ∃! i, C ⊆ dQ '' S i := by
  have aKY : Pairwise fun i j => Disjoint (dQ '' S i) (dQ '' S j) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ ⟨z, hz, heq⟩
    exact disjoint_left.mp (hdis hij) hx ((dQ.injective heq) ▸ hz)
  apply mGC (fun i => dQ '' S i)
    (fun i => ((sS i).isCompact.image dQ.continuous).isClosed) aKY hne hC
  simpa only [image_iUnion] using hsub
private theorem aavG
    {E V : Type*} [Qa E] [Qc ℝ E]
    (H : SimpleGraph V) (p : V → E) (hH : H.Connected)
    (hne : ∀ v, (H.neighborSet v).Nonempty) : IsConnected (H.akK p) := by
  have agu (v : V) : p v ∈ H.akK p := by
    obtain ⟨w, hvw⟩ := hne v
    exact ⟨v, w, hvw, left_mem_segment ℝ _ _⟩
  have u6 (u v : V) (huv : H.Adj u v) : JoinedIn (H.akK p) (p u) (p v) :=
    JoinedIn.of_segment_subset (fun x hx => ⟨u, v, huv, hx⟩)
  have coW (u v : V) (w : H.Walk u v) : JoinedIn (H.akK p) (p u) (p v) := by
    induction w with
    | nil => exact JoinedIn.refl (agu _)
    | cons huv w ih => exact (u6 _ _ huv).trans ih
  obtain ⟨u⟩ := hH.nonempty
  have abf : IsPathConnected (H.akK p) := by
    refine ⟨p u, agu u, ?_⟩
    rintro x ⟨v, w, hvw, hx⟩
    obtain ⟨walk⟩ := hH u v
    refine (coW u v walk).trans (JoinedIn.of_segment_subset ?_)
    intro y hy
    exact ⟨v, w, hvw, (convex_segment (p v) (p w)).segment_subset
      (left_mem_segment ℝ _ _) hx hy⟩
  exact abf.isConnected
theorem aavH
    {E : Type*} [Qa E] [Qc ℝ E] [Qj E]
    (G : SimplicialComplex ℝ E)
    (hne : ∀ v : G.vertices, (G.lJ.pZ.neighborSet v).Nonempty)
    (C : G.lJ.pZ.ConnectedComponent) :
    IsConnected (C.toSimpleGraph.akK (fun v => (v.val : E))) := by
  apply aavG C.toSimpleGraph (fun v => (v.val : E))
    C.connected_toSimpleGraph
  intro v
  obtain ⟨w, hvw⟩ := hne v.val
  exact ⟨⟨w, C.mem_supp_of_adj_mem_supp v.property hvw⟩, hvw⟩
theorem qPd
    {X ι κ : Type*} [Qd X] [T2Space X] [Finite κ]
    {e : ι → Qb X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j)) (dQ : X ≃ₜ X)
    (Q : Qb X V3) (G : SimplicialComplex ℝ V3)
    (hGQ : G.space ⊆ Q.target)
    (hsub : Q.symm '' G.space ⊆ dQ '' (⋃ i, S i))
    (hne : ∀ v : G.vertices, (G.lJ.pZ.neighborSet v).Nonempty)
    (C : G.lJ.pZ.ConnectedComponent) :
    ∃! i, Q.symm '' C.toSimpleGraph.akK (fun v => (v.val : V3)) ⊆ dQ '' S i := by
  classical
  have hCG : C.toSimpleGraph.akK (fun v => (v.val : V3)) ⊆ G.space := by
    rintro x ⟨v, w, hvw, hx⟩
    have hs : ({(v.val : V3), (w.val : V3)} : Finset V3) ∈ G.faces := by
      have hh := hvw.2
      change ({v.val, w.val} : Finset G.vertices).map (Function.Embedding.subtype _) ∈ G.faces at hh
      simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype] using hh
    apply G.convexHull_subset_space hs
    simpa only [Finset.coe_pair, convexHull_pair] using hx
  have hconn := aavH G hne C
  have himage := hconn.image Q.symm (Q.symm.continuousOn.mono (hCG.trans hGQ))
  exact aavF S sS hdis dQ
    himage.nonempty himage.isPreconnected ((image_mono hCG).trans hsub)
end PoincareMT.aY
end
section
open Set Geometry
namespace Set
theorem c8.aaQo
    {E ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Finite ι] [Nonempty ι]
    {D R : Set E} (hD : c8 (ℝ × ℝ) D R)
    (n : ι → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hP : ∀ i, (P i).vH) (hinj : ∀ i, Function.Injective (P i))
    (hsub : ∀ i, (P i).boundary ℝ ⊆ D \ R)
    (hdis : Pairwise fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ)) :
    ∃ (i : ι) (d : Set E), c8 (ℝ × ℝ) d ((P i).boundary ℝ) ∧
      d ⊆ D \ R ∧ d ∩ (⋃ j, (P j).boundary ℝ) = (P i).boundary ℝ := by
  classical
  obtain ⟨hRD, C, hC, hcv, hne, e, he, fq⟩ := hD
  have bjN := he
  obtain ⟨f, hf, hef⟩ := bjN
  obtain ⟨g, hg, heg⟩ := he.symm
  have hgf : LeftInvOn g f D := by
    intro x hx
    rw [← hef ⟨x, hx⟩, ← heg, e.symm_apply_apply]
  have hfg : LeftInvOn f g C := by
    intro x hx
    rw [← heg ⟨x, hx⟩, ← hef, e.apply_symm_apply]
  have hfint {x : E} (hx : x ∈ D \ R) : f x ∈ interior C := by
    rw [← hef ⟨x, hx.1⟩]
    by_contra hn
    exact hx.2 ((fq ⟨x, hx.1⟩).mpr ⟨subset_closure (e ⟨x, hx.1⟩).property, hn⟩)
  have hgint {x : ℝ × ℝ} (hx : x ∈ interior C) : g x ∈ D \ R := by
    rw [← heg ⟨x, interior_subset hx⟩]
    refine ⟨(e.symm ⟨x, interior_subset hx⟩).property, ?_⟩
    intro hr
    have hh := (fq (e.symm ⟨x, interior_subset hx⟩)).mp hr
    rw [e.apply_symm_apply] at hh
    exact hh.2 hx
  choose m Q hQi hQ hQB using fun i =>
    (P i).brO (hP i) (hinj i) hf
      ((hsub i).trans sdiff_subset) (hgf.injOn.mono ((hsub i).trans sdiff_subset))
  have a1B (i) : (Q i).boundary ℝ ⊆ interior C := by
    rw [hQB i]
    rintro _ ⟨x, hx, rfl⟩
    exact hfint (hsub i hx)
  have bQP : Pairwise fun i j => Disjoint ((Q i).boundary ℝ) ((Q j).boundary ℝ) := by
    intro i j hij
    rw [hQB i, hQB j]
    exact (hdis hij).image hgf.injOn ((hsub i).trans sdiff_subset)
      ((hsub j).trans sdiff_subset)
  obtain ⟨i, hball, hinter, _⟩ := Polygon.iNo m Q hQ hQi bQP
  have hdC : closure (Q i).inside ⊆ interior C :=
    (Q i).c4B (hQ i) (hQi i) hcv.interior
      (by rintro _ ⟨v, rfl⟩; exact a1B i (mem_iUnion.mpr ⟨v, left_mem_affineSegment ℝ _ _⟩))
  have wL (j) : g '' (Q j).boundary ℝ = (P j).boundary ℝ := by
    rw [hQB j, image_image]
    exact (image_congr (hgf.mono ((hsub j).trans sdiff_subset))).trans (image_id _)
  have hd := hball.aqT hg (hdC.trans interior_subset) hfg.injOn
  rw [wL i] at hd
  refine ⟨i, g '' closure (Q i).inside, hd, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hgint (hdC hx)
  · apply Subset.antisymm
    · rintro x ⟨⟨y, hy, hyx⟩, hx⟩
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
      have hfy : f x = y := by rw [← hyx, hfg (interior_subset (hdC hy))]
      have hqj : y ∈ (Q j).boundary ℝ :=
        hfy ▸ (hQB j).symm.subset (mem_image_of_mem f hxj)
      have hyi := hinter.subset ⟨hy, mem_iUnion.mpr ⟨j, hqj⟩⟩
      exact (wL i).subset ⟨y, hyi, hyx⟩
    · intro x hx
      exact ⟨hd.1 hx, mem_iUnion.mpr ⟨i, hx⟩⟩
end Set
end
section
open Set Filter Geometry
open scoped Topology
namespace PoincareMT.aY
private theorem aaQt
    {E : Type*} [Qa E] [Qc ℝ E]
    {p u v : E}
    (h : ∀ᶠ x in 𝓝 p, x ∈ segment ℝ p u ∩ segment ℝ p v → x = p) :
    segment ℝ p u ∩ segment ℝ p v ⊆ {p} := by
  intro x hx
  by_contra hxp
  have hpx : p ≠ x := Ne.symm hxp
  have hc : Tendsto (AffineMap.lineMap p x) (𝓝 (0 : ℝ)) (𝓝 p) := by
    simpa using (AffineMap.lineMap_continuous (R := ℝ) (p := p) (q := x)).tendsto 0
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      AffineMap.lineMap p x t ∈ segment ℝ p u ∩ segment ℝ p v →
        AffineMap.lineMap p x t = p :=
    (hc.eventually h).filter_mono nhdsWithin_le_nhds
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, hte, ht1, ht0⟩ := (he.and (ht.and self_mem_nhdsWithin)).exists
  have acW : AffineMap.lineMap p x t ∈ segment ℝ p x :=
    lineMap_mem_segment ℝ p x ⟨le_of_lt ht0, le_of_lt ht1⟩
  have hmem : AffineMap.lineMap p x t ∈ segment ℝ p u ∩ segment ℝ p v :=
    ⟨(convex_segment p u).segment_subset (left_mem_segment ℝ p u) hx.1 acW,
      (convex_segment p v).segment_subset (left_mem_segment ℝ p v) hx.2 acW⟩
  have hz := (AffineMap.lineMap_injective ℝ hpx)
    ((hte hmem).trans (AffineMap.lineMap_apply_zero p x).symm)
  exact (ne_of_gt ht0) hz
theorem aaQu
    {E ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Finite ι]
    (D R : ι → Set E) (hD : ∀ i, c8 ℝ (D i) (R i))
    (hinter : ∀ i j, i ≠ j → D i ∩ D j ⊆ R i ∩ R j)
    (j6 : ∀ p ∈ ⋃ i, R i, {i | p ∈ R i}.ncard = 2)
    {p : E} (hp : p ∈ ⋃ i, D i) :
    ∃ u v : E, u ≠ p ∧ v ≠ p ∧
      segment ℝ p u ∩ segment ℝ p v ⊆ {p} ∧
      ∀ᶠ x in 𝓝 p, x ∈ ⋃ i, D i ↔ x ∈ segment ℝ p u ∪ segment ℝ p v := by
  classical
  have hlocal : ∀ᶠ x in 𝓝 p, ∀ i, p ∉ D i → x ∉ D i := by
    apply eventually_all.mpr
    intro i
    by_cases hi : p ∈ D i
    · exact Eventually.of_forall (fun _ hn => (hn hi).elim)
    · have he : ∀ᶠ x in 𝓝 p, x ∉ D i :=
        (hD i).isCompact.isClosed.isOpen_compl.mem_nhds hi
      exact he.mono (fun _ hx _ => hx)
  by_cases hr : p ∈ ⋃ i, R i
  · obtain ⟨i, j, hij, hpair⟩ := ncard_eq_two.mp (j6 p hr)
    have hpi : p ∈ R i := hpair.symm.subset (Or.inl rfl)
    have hpj : p ∈ R j := hpair.symm.subset (Or.inr rfl)
    have cwI (k : ι) (hk : p ∈ D k) : k = i ∨ k = j := by
      by_cases hki : k = i
      · exact Or.inl hki
      · exact hpair.subset ((hinter k i hki ⟨hk, (hD i).1 hpi⟩).1)
    obtain ⟨u, hu, hlu⟩ := (hD i).gSE hpi
    obtain ⟨v, hv, hlv⟩ := (hD j).gSE hpj
    obtain ⟨a, b, hab, lW⟩ := (hD i).brT
    have hfinite : (R i \ {p}).Finite := (lW.symm ▸ (finite_singleton b).insert a).sdiff
    have aHg : ∀ᶠ x in 𝓝 p, x ∉ R i \ {p} :=
      hfinite.isClosed.isOpen_compl.mem_nhds (by simp)
    refine ⟨u, v, hu, hv, aaQt ?_, ?_⟩
    · filter_upwards [hlu, hlv, aHg] with x hxu hxv hxa hx
      have hxr := (hinter i j hij ⟨hxu.mpr hx.1, hxv.mpr hx.2⟩).1
      by_contra hxp
      exact hxa ⟨hxr, hxp⟩
    · filter_upwards [hlocal, hlu, hlv] with x hx hxu hxv
      constructor
      · intro hxD
        obtain ⟨k, hk⟩ := mem_iUnion.mp hxD
        have hpk : p ∈ D k := by by_contra hn; exact hx k hn hk
        rcases cwI k hpk with rfl | rfl
        · exact Or.inl (hxu.mp hk)
        · exact Or.inr (hxv.mp hk)
      · exact fun h => h.elim
          (fun hi => mem_iUnion.mpr ⟨i, hxu.mpr hi⟩)
          (fun hj => mem_iUnion.mpr ⟨j, hxv.mpr hj⟩)
  · obtain ⟨i, hpi⟩ := mem_iUnion.mp hp
    have hpri : p ∉ R i := fun h => hr (mem_iUnion.mpr ⟨i, h⟩)
    have ayR (j : ι) (hpj : p ∈ D j) : j = i := by
      by_contra hji
      exact hpri ((hinter j i hji ⟨hpj, hpi⟩).2)
    obtain ⟨u, v, hu, hv, hi, hl⟩ := (hD i).kfp ⟨hpi, hpri⟩
    refine ⟨u, v, hu, hv, hi, ?_⟩
    filter_upwards [hlocal, hl] with x hx hxl
    refine Iff.trans ?_ hxl
    constructor
    · intro hxD
      obtain ⟨j, hj⟩ := mem_iUnion.mp hxD
      have hpj : p ∈ D j := by by_contra hn; exact hx j hn hj
      exact ayR j hpj ▸ hj
    · exact fun hi => mem_iUnion.mpr ⟨i, hi⟩
theorem mKo
    {E ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Finite ι] [Qj E]
    (D R : ι → Set E) (hD : ∀ i, c8 ℝ (D i) (R i))
    (hinter : ∀ i j, i ≠ j → D i ∩ D j ⊆ R i ∩ R j)
    (j6 : ∀ p ∈ ⋃ i, R i, {i | p ∈ R i}.ncard = 2)
    (G : SimplicialComplex ℝ E) (hG : G.faces.Finite)
    (hbound : ∀ a ∈ G.faces, a.card ≤ 2) (oD : G.space = ⋃ i, D i)
    (p : G.vertices) : (G.lJ.pZ.neighborSet p).ncard = 2 := by
  obtain ⟨u, v, hu, hv, hi, hl⟩ := aaQu D R hD
    hinter j6 (oD.subset (G.vertices_subset_space p.property))
  exact G.f7q hG hbound p.property hu hv hi
    (by simpa only [oD] using hl)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
variable {X Y E ι κ : Type*} [Qd X] [Qd Y]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  {R C : Set X} {T : Set Y}
theorem abtG
    (e : ι → Qb X (Fin 3 → ℝ))
    (d : κ → Qb Y (Fin 3 → ℝ))
    (he : j3 e R) (hd : j3 d T)
    (g : C(R, T)) (hCR : C ⊆ R)
    (K : SimplicialComplex ℝ E) (H : C ≃ₜ K.space)
    (F : X → E) (hF : Qg F)
    (akw : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hHF : ∀ x : C, (H x : E) = F x)
    (q : E → Y) (hq : e5 d q K.space)
    (hg : ∀ x : R, (x : X) ∈ C → (g x : Y) = q (F x)) :
    aIT e d g ((Subtype.val : R → X) ⁻¹' interior C) := by
  classical
  refine ⟨he, hd, isOpen_interior.preimage continuous_subtype_val, ?_⟩
  intro x hx
  obtain ⟨i, hxi⟩ := he.cover x
  have hFx : F x ∈ K.space := by
    rw [← hHF ⟨x, interior_subset hx⟩]
    exact (H ⟨x, interior_subset hx⟩).property
  obtain ⟨j, J, W, _, hJK, hW, hxW, hWJ, hqJ, akv⟩ :=
    hq.coordinates ⟨F x, hFx⟩
  obtain ⟨O, hO, hWO⟩ := isOpen_induced_iff.mp hW
  let B : Set (Fin 3 → ℝ) :=
    (e i).target ∩ (e i).symm ⁻¹' (interior C ∩ F ⁻¹' O)
  have hB : IsOpen B :=
    (e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target
      (isOpen_interior.inter (hO.preimage hF))
  have hxB : e i x ∈ B := by
    refine ⟨(e i).map_source hxi, ?_⟩
    change (e i).symm (e i x) ∈ interior C ∩ F ⁻¹' O
    rw [(e i).left_inv hxi]
    refine ⟨hx, ?_⟩
    rw [← hWO] at hxW
    exact hxW
  obtain ⟨P, hP, hxP, hPB, hFP⟩ :=
    (akw i).mono hB inter_subset_left (e i x) hxB
  have hPK (z : Fin 3 → ℝ) (hz : z ∈ P.space) : F ((e i).symm z) ∈ K.space := by
    rw [← hHF ⟨(e i).symm z, interior_subset (hPB hz).2.1⟩]
    exact (H ⟨(e i).symm z, interior_subset (hPB hz).2.1⟩).property
  have hPJ : MapsTo (F ∘ (e i).symm) P.space J.space := by
    intro z hz
    apply hWJ
    refine ⟨⟨F ((e i).symm z), hPK z hz⟩, ?_, rfl⟩
    rw [← hWO]
    exact (hPB hz).2.2
  have oA : fF
      (((d j) ∘ q) ∘ (F ∘ (e i).symm)) P.space :=
    akv.comp (hFP.afb hP) hPJ
  let V : Set R :=
    (Subtype.val : R → X) ⁻¹' ((e i).source ∩ (e i) ⁻¹' interior P.space)
  have hV : IsOpen V :=
    ((e i).continuousOn.isOpen_inter_preimage (e i).open_source
      isOpen_interior).preimage continuous_subtype_val
  have hVP (y : R) (hy : y ∈ V) : e i y ∈ P.space := interior_subset hy.2
  refine ⟨i, j, P, V, ((d j) ∘ q) ∘ (F ∘ (e i).symm), hP, hV,
    ⟨hxi, hxP⟩, ?_, fun y hy => hy.1, ?_,
    fun z hz => (hPB hz).1, ?_, oA, ?_⟩
  · intro y hy
    have h := (hPB (hVP y hy)).2.1
    rwa [(e i).left_inv hy.1] at h
  · rintro z ⟨y, hy, rfl⟩
    exact hVP y hy
  · intro z hz
    exact ⟨⟨(e i).symm z, hCR (interior_subset (hPB hz).2.1)⟩,
      (hPB hz).2.1, rfl⟩
  · intro y hy hyP
    have hyC : (y : X) ∈ C := by
      have h := interior_subset (hPB hyP).2.1
      rwa [(e i).left_inv hy] at h
    have aWh := hqJ (hPJ hyP)
    rw [Function.comp_apply, (e i).left_inv hy] at aWh
    refine ⟨?_, ?_⟩
    · rwa [hg y hyC]
    · change d j (q (F ((e i).symm (e i y)))) = d j (g y)
      rw [(e i).left_inv hy, hg y hyC]
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace Geometry
theorem kmC
    {X E ι : Type*} [Qd X]
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (e : ι → Qb X E) (H : Qb X E)
    (lV : ∀ i, (e i).symm.trans H ∈ jz E)
    (x : X) (ell : E →ᴬ[ℝ] ℝ) (hzero : ell (H x) = 0) :
    ∃ G : Qb X E,
      G.source = H.source ∧ G x = 0 ∧
      (∀ i, (e i).symm.trans G ∈ jz E) ∧
      ∀ y, ell.toAffineMap.linear (G y) = ell (H y) := by
  let a : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-(H x))
  let G := H.trans a.toHomeomorph.toOpenPartialHomeomorph
  have hGs : G.source = H.source := by
    change H.source ∩ H ⁻¹' (univ : Set E) = H.source
    rw [preimage_univ, inter_univ]
  have ha : a.toHomeomorph.toOpenPartialHomeomorph ∈ jz E :=
    ⟨adV a.toContinuousAffineMap isOpen_univ,
      adV a.symm.toContinuousAffineMap isOpen_univ⟩
  refine ⟨G, hGs, ?_, ?_, ?_⟩
  · change -H x + H x = 0
    exact neg_add_cancel _
  · intro i
    simpa only [G, ← OpenPartialHomeomorph.trans_assoc] using
      (jz E).trans (lV i) ha
  · intro y
    change ell.toAffineMap.linear (-H x + H y) = ell (H y)
    rw [show -H x + H y = H y - H x by abel]
    have h := ell.toAffineMap.linearMap_vsub (H y) (H x)
    change ell.toAffineMap.linear (H y - H x) = ell (H y) - ell (H x) at h
    rwa [hzero, sub_zero] at h
end Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem j3.gSf
    {X ι : Type*} [Qd X]
    {e : ι → Qb X V3} {R : Set X}
    (he : j3 e R) {x : X} (hx : x ∈ frontier R) :
    ∃ (G : Qb X V3) (A : V3 →ₗ[ℝ] ℝ),
      x ∈ G.source ∧ G x = 0 ∧ A ≠ 0 ∧
      (∀ i, (e i).symm.trans G ∈ jz V3) ∧
      (∀ y ∈ G.source, y ∈ R ↔ 0 ≤ A (G y)) ∧
      ∀ y ∈ G.source, y ∈ frontier R ↔ A (G y) = 0 := by
  obtain ⟨ell, v, H, hv, hxH, hzero, lV, kF⟩ := he.halfspace x hx
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro h
    have hval : ell.toAffineMap.linear v = 1 := hv
    rw [h] at hval
    norm_num at hval
  obtain ⟨G, hGs, hGx, dXR, hvalue⟩ :=
    kmC e H lV x ell hzero
  have cW := H.aN7 ell hell kF
  refine ⟨G, ell.toAffineMap.linear, hGs.symm.subset hxH, hGx, hell, dXR, ?_, ?_⟩
  · intro y hy
    rw [hvalue]
    exact kF y (hGs.subset hy)
  · intro y hy
    rw [hvalue]
    exact (cW.apply_mem_iff (hGs.subset hy)).symm
theorem keL {z : V2} (hz : z ∈ sphere (0 : V2) 1) :
    ∃ (H : Qb V2 V2) (B : V2 →ₗ[ℝ] ℝ),
      z ∈ H.source ∧ H z = 0 ∧ B ≠ 0 ∧
      k7 H H.source ∧
      k7 H.symm H.target ∧
      (∀ x ∈ H.source, x ∈ closedBall (0 : V2) 1 ↔ 0 ≤ B (H x)) ∧
      ∀ x ∈ H.source, x ∈ sphere (0 : V2) 1 ↔ B (H x) = 0 := by
  have bav : ap1 (Finset.univ : Finset (Fin 2)) =
      closedBall (0 : V2) 1 := by
    ext x
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    simp only [ap1, mem_ofPred_eq, Finset.mem_univ, forall_const,
      Real.norm_eq_abs]
  have avH : z ∈ frontier (ap1 (Finset.univ : Finset (Fin 2))) := by
    rw [bav, frontier_closedBall _ one_ne_zero]
    exact hz
  obtain ⟨ell, v, H0, hv, m3M, m3N, m3O, hH0, kF⟩ :=
    knl Finset.univ avH
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro h
    have hval : ell.toAffineMap.linear v = 1 := hv
    rw [h] at hval
    norm_num at hval
  have hzero : ell (H0 z) = 0 := by rw [m3N]; exact m3O
  let e : Unit → Qb V2 V2 := fun _ => OpenPartialHomeomorph.refl V2
  have lV : ∀ i, (e i).symm.trans H0 ∈ jz V2 := by
    intro i
    simpa only [e, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans]
      using hH0
  obtain ⟨H, hHs, hHz, gdc, hvalue⟩ :=
    kmC e H0 lV z ell hzero
  have hH : H ∈ jz V2 := by
    simpa only [e, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans]
      using gdc ()
  have cW := H0.aN7 ell hell kF
  refine ⟨H, ell.toAffineMap.linear, hHs.symm.subset m3M, hHz, hell, hH.1, hH.2, ?_, ?_⟩
  · intro x hx
    rw [hvalue, ← bav]
    exact kF x (hHs.subset hx)
  · intro x hx
    rw [hvalue, ← frontier_closedBall (0 : V2) one_ne_zero, ← bav]
    exact (cW.apply_mem_iff (hHs.subset hx)).symm
end PoincareMT.aY
end
section
open Set
namespace Geometry
variable {E V W X ι κ : Type*}
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E] [Qj E]
  [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
  [Qa W] [Qc ℝ W] [FiniteDimensional ℝ W]
  [Qd X] [Finite κ] {e : ι → Qb X V}
theorem e5.mEB
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : e5 e f K.space)
    {S : Set E} (hS : Qf S) (hSK : S ⊆ K.space)
    (G : S → Qb X W)
    (lV : ∀ q i, k7
      ((e i).symm.trans (G q)) ((e i).symm.trans (G q)).source)
    (hpoint : ∀ q : S, f q ∈ (G q).source)
    (U : S → Set K.space) (hU : ∀ q, IsOpen (U q))
    (hxU : ∀ q : S, (⟨q, hSK q.property⟩ : K.space) ∈ U q)
    (J : κ → SimplicialComplex ℝ E) (hJ : ∀ a, (J a).faces.Finite)
    (hJK : ∀ a, (J a).space ⊆ K.space) :
    ∃ (R : SimplicialComplex ℝ E) (L : κ → SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.aqi K ∧
      (∀ a, L a ≤ R ∧ (L a).space = (J a).space ∧
        ∀ t ∈ R.faces, (∀ v ∈ t, v ∈ (L a).vertices) → t ∈ (L a).faces) ∧
      ∀ p ∈ R.vertices, p ∈ S → ∃ q : S,
        (∀ x : K.space, (x : E) ∈ (R.jZ p).space → x ∈ U q) ∧
        MapsTo f (R.jZ p).space (G q).source ∧
        (R.jZ p).n9 (G q ∘ f) := by
  classical
  let k : S → K.space := fun x => ⟨x, hSK x.property⟩
  have hk : Qg k := continuous_subtype_val.subtype_mk _
  choose N W0 _ hNK hW0 m6l hWN hNG aae using fun q : S =>
    hf.ndh K hK (G q) (lV q) (k q) (hpoint q)
  let W1 (q : S) : Set K.space := W0 q ∩ U q
  have hW1 (q : S) : IsOpen (W1 q) := (hW0 q).inter (hU q)
  have hxW1 (q : S) : k q ∈ W1 q := ⟨m6l q, hxU q⟩
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun q => k ⁻¹' W1 q)
    (fun q => (hW1 q).preimage hk) (fun q _ => mem_iUnion.mpr ⟨q, hxW1 q⟩)
  obtain ⟨R, L, hR, hRK, hL, ac6⟩ :=
    K.achF hK J hJ hJK hS.isClosed
      (fun q : t => N q) (fun q => hNK q) (fun q : t => W1 q) (fun q => hW1 q)
      (by
        intro x hx
        obtain ⟨q, hqt, hq⟩ := mem_iUnion₂.mp (ht (mem_univ (⟨x, hx⟩ : S)))
        exact ⟨⟨q, hqt⟩, hq⟩)
      (by
        intro q y hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact hWN q ⟨x, hx.1, rfl⟩)
      (fun q : t => G q ∘ f) (fun q => aae q)
  refine ⟨R, L, hR, hRK, hL, ?_⟩
  intro p hp hpS
  obtain ⟨q, hqW, hqN, hqf⟩ := ac6 p hp hpS
  exact ⟨q, fun x hx => (hqW x hx).2, fun _ hx => hNG q (hqN hx), hqf⟩
end Geometry
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem rwC (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    ∃ F : C3 ≃ₜ C3,
      F.toOpenPartialHomeomorph ∈ jz C3 ∧ F 0 = 0 ∧
      (∀ y : C3, (0 ≤ y.1.1 ∧ 0 ≤ ε * y.2) ↔ 0 ≤ (F y).1.1) ∧
      (∀ y : C3, (y.1.1 = 0 ∧ 0 ≤ ε * y.2) ↔
        (F y).1.1 = 0 ∧ 0 ≤ ε * (F y).2) ∧
      ∀ y : C3, (y.2 = 0 ∧ 0 ≤ y.1.1) ↔
        (F y).1.1 = 0 ∧ ε * (F y).2 ≤ 0 := by
  let a : C3 →ᴬ[ℝ] ℝ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).toContinuousAffineMap
  let b : C3 →ᴬ[ℝ] ℝ :=
    ε • (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap
  let v : C3 := ((1, 0), 0)
  let w : C3 := ((0, 0), ε)
  have h4P : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have ndi : ε ≠ 0 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hav : a.contLinear v = 1 := rfl
  have hbv : b.contLinear v = 0 := by
    change ε * 0 = 0
    exact mul_zero ε
  have haw : a.contLinear w = 0 := rfl
  have hbw : b.contLinear w = 1 := h4P
  obtain ⟨F, hF, _, _, hfix, afR, hold, hcap⟩ :=
    a.gWF b v w hav hbv haw hbw
  have hzero : F 0 = 0 := hfix 0 rfl (by
    change ε * 0 = 0
    exact mul_zero ε)
  refine ⟨F, hF, hzero, afR, hold, ?_⟩
  intro y
  have h := hcap y
  change (ε * y.2 = 0 ∧ 0 ≤ y.1.1) ↔
    (F y).1.1 = 0 ∧ ε * (F y).2 ≤ 0 at h
  simpa only [mul_eq_zero, ndi, false_or] using h
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qd X] [T2Space X]
  {e : ι → Qb X V3}
theorem acht (i : ι) (x : X) (hx : x ∈ (e i).source)
    {U : Set X} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ D : Set X, Qf D ∧ x ∈ D ∧ D ⊆ U ∧
      Nonempty (adW e D (frontier D)) := by
  let c := (e i).restrOpen U hU
  have hxc : x ∈ c.source := ⟨hx, hxU⟩
  let z : V3 := c x
  obtain ⟨eps, oQ, htarget⟩ := Metric.isOpen_iff.mp c.open_target z (c.map_source hxc)
  let r : ℝ := eps / 2
  have hr : 0 < r := half_pos oQ
  let a : V3 ≃ₜ V3 := (Homeomorph.smulOfNeZero r hr.ne').trans
    (ContinuousAffineEquiv.constVAdd ℝ V3 z).toHomeomorph
  let f : V3 →ᴬ[ℝ] V3 :=
    ContinuousAffineMap.const ℝ V3 z + r • ContinuousAffineMap.id ℝ V3
  have ha (u : V3) : a u = z + r • u := rfl
  have hf (u : V3) : f u = a u := rfl
  let C : Set V3 := closedBall 0 1
  let B : Set V3 := a '' C
  have hBC : B ⊆ c.target := by
    rintro y ⟨u, hu, rfl⟩
    apply htarget
    rw [mem_ball, dist_eq_norm, ha, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr]
    have hu' : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
    have hbound : r * ‖u‖ ≤ r := by nlinarith
    exact hbound.trans_lt (by dsimp [r]; linarith)
  let D : Set X := c.symm '' B
  have hB : Qf B := (isCompact_closedBall (0 : V3) 1).image a.continuous
  have hD : Qf D := hB.image_of_continuousOn (c.symm.continuousOn.mono hBC)
  have hDU : D ⊆ U := by
    rintro y ⟨v, hv, rfl⟩
    exact (c.map_target (hBC hv)).2
  let b : C ≃ₜ D := (a.image C).trans (c.symm.homeomorphOfImageSubsetSource hBC rfl)
  have hb (u : C) : (b u : X) = c.symm (a u) := rfl
  have hBD : c.symm.IsImage B D := by
    intro u hu
    constructor
    · rintro ⟨v, hv, heq⟩
      exact c.symm.injOn (hBC hv) hu heq ▸ hv
    · exact fun hv => mem_image_of_mem _ hv
  have a6D : frontier B = a '' sphere (0 : V3) 1 := by
    change frontier (a '' closedBall (0 : V3) 1) = _
    rw [← a.image_frontier, frontier_closedBall _ one_ne_zero]
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKC, _⟩, _⟩, _⟩ :=
    (arl : c8 V3 C (sphere (0 : V3) 1))
  have asx : fF f K.space :=
    ⟨K, hK, rfl, K.wY f⟩
  have oA : e5 e (c.symm ∘ f) C := by
    change e5 e ((e i).symm ∘ f) (closedBall (0 : V3) 1)
    rw [← hKC]
    apply cwN K hK asx i
    intro u hu
    rw [hf]
    exact (hBC ⟨u, hKC.subset hu, rfl⟩).1
  have hball : adW e D (frontier D) := {
    aoY := hD.isClosed.frontier_subset
    parametrization := b
    map := c.symm ∘ f
    map_eq := fun u => congrArg c.symm (hf u)
    afd := oA
    aBy := by
      intro u
      rw [hb, hBD.frontier.apply_mem_iff (hBC ⟨u, u.property, rfl⟩), a6D]
      exact a.injective.mem_set_image
  }
  have hxD : x ∈ D := by
    refine ⟨z, ?_, c.left_inv hxc⟩
    exact ⟨0, mem_closedBall_self zero_le_one, by simp only [ha, smul_zero, add_zero]⟩
  exact ⟨D, hD, hxD, hDU, ⟨hball⟩⟩
theorem j3.iRl {R : Set X} (he : j3 e R)
    (hne : (interior R).Nonempty) :
    ∃ D : Set X, Qf D ∧ D ⊆ interior R ∧
      Nonempty (adW e D (frontier D)) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hxi⟩ := he.cover x
  obtain ⟨D, hD, _, hDR, hb⟩ := acht i x hxi isOpen_interior hx
  exact ⟨D, hD, hDR, hb⟩
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem aex.achG
    {ι ι' κ κ' α : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    {L : Submodule ℤ (κ → ℝ)} {L' : Submodule ℤ (κ' → ℝ)}
    {d : α → Qb (lY ι' κ' L') (Fin 3 → ℝ)}
    (hd : aex ι' κ' L' d)
    (h : lY ι κ L ≃ₜ lY ι' κ' L')
    (A : ((ι → ℝ) × (κ → ℝ)) ≃L[ℝ] ((ι' → ℝ) × (κ' → ℝ)))
    (hR : h ⁻¹' p7 ι' κ' L' = p7 ι κ L)
    (hA : ∀ x, h (x.1, QuotientAddGroup.mk x.2) =
      ((A x).1, QuotientAddGroup.mk (A x).2)) :
    aex ι κ L (fun i => h.transOpenPartialHomeomorph (d i)) := by
  refine ⟨?_, ?_⟩
  · simpa only [hR] using hd.domain.df5 h
  · intro i
    obtain ⟨a, ha⟩ := hd.cMT i
    refine ⟨a.trans A.symm.toContinuousAffineEquiv, ?_⟩
    intro z hz
    change h.symm ((d i).symm z) =
      ((A.symm (a z)).1, QuotientAddGroup.mk (A.symm (a z)).2)
    apply h.injective
    rw [h.apply_symm_apply, hA, A.apply_symm_apply]
    exact ha z hz
theorem achH
    {ι ι' κ κ' α : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    (τ : ι ≃ ι') (σ : κ ≃ κ')
    (L : Submodule ℤ (κ → ℝ)) (L' : Submodule ℤ (κ' → ℝ))
    [Qh L] [IsZLattice ℝ L]
    [Qh L'] [IsZLattice ℝ L']
    (d : α → Qb (lY ι' κ' L') (Fin 3 → ℝ))
    (hd : aex ι' κ' L' d) :
    ∃ (h : lY ι κ L ≃ₜ lY ι' κ' L')
      (g : abh ι κ L ≃ₜ abh ι' κ' L'),
      h ⁻¹' p7 ι' κ' L' = p7 ι κ L ∧
      (∀ x, ((g x).1.val, (g x).2) = h (x.1.val, x.2)) ∧
      g ⁻¹' agD ι' κ' L' = agD ι κ L ∧
      aex ι κ L
        (fun i => h.transOpenPartialHomeomorph (d i)) := by
  obtain ⟨A, q, h, g, _, hq, hh, hR, hg, hB⟩ :=
    achI τ σ L L'
  let E := (LinearEquiv.piCongrLeft' ℝ (fun _ : ι => ℝ) τ).toContinuousLinearEquiv
  let F := E.prodCongr A
  refine ⟨h, g, hR, hg, hB, hd.achG h F hR ?_⟩
  intro x
  rw [hh, hq]
  rfl
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qj E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
theorem m0F
    {s : Finset E} (hs : s ∈ K.faces) {n : ℕ} (P : Polygon E (n + 3))
    (hPi : Function.Injective P) (hP : P.vH)
    (hPs : P.boundary ℝ = (K.aaQ s).space) :
    c8 (ℝ × ℝ) (K.m6 s).space
      ((K.m6 s).link (s.centroid ℝ id)).space := by
  obtain ⟨_, e, ⟨g, hg, heg⟩, _, _⟩ := K.kgL hs
  have hginj : InjOn g (K.aaQ s).space := by
    intro x hx y hy hxy
    have hexy : e ⟨x, hx⟩ = e ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [heg] using hxy
    exact congrArg Subtype.val (e.injective hexy)
  have hgs : g '' (K.aaQ s).space =
      ((K.m6 s).link (s.centroid ℝ id)).space := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← heg ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
      rw [← heg, e.apply_symm_apply]
  obtain ⟨m, Q, hQi, hQ, hQb⟩ := P.brO hP hPi hg
    hPs.subset (hginj.mono hPs.subset)
  have hQs : Q.boundary ℝ =
      ((K.m6 s).link (s.centroid ℝ id)).space := by
    rw [hQb, hPs, hgs]
  have hball := (K.m6 s).khO
    (K.cwl s) (K.blJ hs)
    Q hQ hQi hQs
  simpa only [K.bpt hs] using hball
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry
variable {E V X ι κ : Type*}
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qj E] [Qa V] [Qc ℝ V]
  [FiniteDimensional ℝ V] [Qd X] [Finite κ]
  {e : ι → Qb X V}
theorem e5.ab7N
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : e5 e f K.space)
    (G H : K.space → Qb X V)
    (hG : ∀ q i, (e i).symm.trans (G q) ∈ jz V)
    (hH : ∀ q i, (e i).symm.trans (H q) ∈ jz V)
    (hpG : ∀ q : K.space, f q ∈ (G q).source)
    (hpH : ∀ q : K.space, f q ∈ (H q).source)
    (J : κ → SimplicialComplex ℝ E) (hJ : ∀ a, (J a).faces.Finite)
    (hJK : ∀ a, (J a).space ⊆ K.space) :
    ∃ (R : SimplicialComplex ℝ E) (L : κ → SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.aqi K ∧
      (∀ a, L a ≤ R ∧ (L a).space = (J a).space ∧
        ∀ s ∈ R.faces, (∀ v ∈ s, v ∈ (L a).vertices) → s ∈ (L a).faces) ∧
      ∀ p ∈ R.vertices, ∃ q : K.space,
        MapsTo f (R.jZ p).space (G q).source ∧
        (R.jZ p).n9 (G q ∘ f) ∧
        MapsTo f (R.jZ p).space (H q).source ∧
        (R.jZ p).n9 (H q ∘ f) := by
  classical
  choose NG WG hNG hNGK hWG hxWG ab7Z hNGG ab71 using fun q : K.space =>
    hf.eBY K hK (G q) (hG q) q (hpG q)
  choose NH WH hNH hNHK hWH hxWH ab73 hNHH ab75 using fun q : K.space =>
    hf.eBY K hK (H q) (hH q) q (hpH q)
  choose N W hN hNK hW hxW hWN hNO using fun q : K.space =>
    K.a7f hK q ((hWG q).inter (hWH q))
      ⟨hxWG q, hxWH q⟩
  have eIW (q : K.space) : (N q).space ⊆ (NG q).space := by
    intro y hy
    exact ab7Z q ⟨⟨y, hNK q hy⟩, (hNO q hy).1, rfl⟩
  have faN (q : K.space) : (N q).space ⊆ (NH q).space := by
    intro y hy
    exact ab73 q ⟨⟨y, hNK q hy⟩, (hNO q hy).2, rfl⟩
  have aae (q : K.space) :
      fF (fun y => ((G q) (f y), (H q) (f y))) (N q).space :=
    ((ab71 q).restrict (N q) (hN q) (eIW q)).prod_mk
      ((ab75 q).restrict (N q) (hN q) (faN q))
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp (K.adC hK)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hW
    (fun q _ => mem_iUnion.mpr ⟨q, hxW q⟩)
  obtain ⟨R, L, hR, hRK, hL, ac6⟩ :=
    K.mHy hK J hJ hJK
      (fun q : t => N q) (fun q => hNK q) (fun q : t => W q) (fun q => hW q)
      (by
        intro x
        obtain ⟨q, hqt, hq⟩ := mem_iUnion₂.mp (ht (mem_univ x))
        exact ⟨⟨q, hqt⟩, hq⟩)
      (fun q => hWN q) (fun q : t => fun y => ((G q) (f y), (H q) (f y)))
      (fun q => aae q)
  refine ⟨R, L, hR, hRK, hL, ?_⟩
  intro p hp
  obtain ⟨q, _, hsub, n8⟩ := ac6 p hp
  exact ⟨q, fun _ hx => hNGG q (eIW q (hsub hx)),
    n8.postcomp (ContinuousLinearMap.fst ℝ V V).toContinuousAffineMap,
    fun _ hx => hNHH q (faN q (hsub hx)),
    n8.postcomp (ContinuousLinearMap.snd ℝ V V).toContinuousAffineMap⟩
end Geometry
end
section
open Set Geometry Topology
namespace PoincareMT.aY
private theorem ab5F
    {X Y : Type*} [Qd X] [Qd Y]
    {P : Set X} (hP : IsClosed P) (old : C(X, Y)) (f : C(P, Y))
    (fq : ∀ x : P, (x : X) ∈ frontier P → f x = old x) :
    ∃ g : C(X, Y), (∀ x : P, g x = f x) ∧ ∀ x ∉ P, g x = old x := by
  classical
  let g (x : X) := if hx : x ∈ P then f ⟨x, hx⟩ else old x
  have aEK (x : P) : g x = f x := by simp [g, x.property]
  have cpx (x : X) (hx : x ∉ P) : g x = old x := by simp [g, hx]
  have hgc : Qk g P := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact f.continuous.congr (fun x => (aEK x).symm)
  have hgc' : Qg (P.piecewise g old) := continuous_piecewise
    (fun x hx => (aEK ⟨x, hP.frontier_subset hx⟩).trans
      (fq ⟨x, hP.frontier_subset hx⟩ hx))
    (hP.closure_eq.symm ▸ hgc) old.continuous.continuousOn
  have heq : P.piecewise g old = g := by
    funext x
    by_cases hx : x ∈ P
    · simp [hx]
    · simp [hx, cpx x hx]
  exact ⟨⟨g, heq ▸ hgc'⟩, aEK, cpx⟩
local notation "V3" => (Fin 3 → ℝ)
theorem rsn
    {X Y ι κ η : Type*} [Qd X] [Qd Y] [T2Space Y]
    [Fintype η]
    {e : ι → Qb X V3}
    {d : κ → Qb Y V3}
    (old : C(X, Y))
    (hold : aa8 e d
      (⟨fun x : (univ : Set X) => (⟨old x, mem_univ _⟩ : (univ : Set Y)),
        by fun_prop⟩ : C((univ : Set X), (univ : Set Y))))
    (P : η → Set X) (hP : ∀ i, IsClosed (P i))
    (adq : ∀ i j, i ≠ j → P i ∩ P j ⊆ frontier (P i))
    (f : ∀ i, C(P i, Y))
    (hf : ∀ i, aa8 e d
      (⟨fun x : P i => (⟨f i x, mem_univ _⟩ : (univ : Set Y)),
        by fun_prop⟩ : C(P i, (univ : Set Y))))
    (H : ∀ i, (⟨fun x : P i => old x, by fun_prop⟩ : C(P i, Y)).HomotopyRel
      (f i) ((Subtype.val : P i → X) ⁻¹' frontier (P i))) :
    ∃ g : C(X, Y),
      aa8 e d
        (⟨fun x : (univ : Set X) => (⟨g x, mem_univ _⟩ : (univ : Set Y)),
          by fun_prop⟩ : C((univ : Set X), (univ : Set Y))) ∧
      (∀ i (x : P i), g x = f i x) ∧
      (∀ x ∉ ⋃ i, P i, g x = old x) ∧
      ∃ G : old.HomotopyRel g (⋃ i, interior (P i))ᶜ,
        ∀ i t (x : P i), G (t, (x : X)) = H i (t, x) := by
  classical
  have hex (s : Finset η) : ∃ g : C(X, Y),
      aa8 e d
        (⟨fun x : (univ : Set X) => (⟨g x, mem_univ _⟩ : (univ : Set Y)),
          by fun_prop⟩ : C((univ : Set X), (univ : Set Y))) ∧
      ∃ G : old.HomotopyRel g (⋃ i ∈ s, interior (P i))ᶜ,
        ∀ i ∈ s, ∀ t (x : P i), G (t, (x : X)) = H i (t, x) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨old, hold, ContinuousMap.HomotopyRel.refl old _, by simp⟩
    | @insert i s his ih =>
      obtain ⟨g, hg, G, hG⟩ := ih
      have ab5G (x : P i) : (x : X) ∉ ⋃ j ∈ s, interior (P j) := by
        intro hx
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
        have hji : j ≠ i := fun heq => his (heq ▸ hj)
        exact disjoint_left.mp disjoint_interior_frontier hxj
          (adq j i hji ⟨interior_subset hxj, x.property⟩)
      let Q : Set (unitInterval × X) := Prod.snd ⁻¹' P i
      let ab5H : C(Q, Y) :=
        ⟨fun z => H i (z.val.1, ⟨z.val.2, z.property⟩), by fun_prop⟩
      obtain ⟨J, hJin, naU⟩ := ab5F
        ((hP i).preimage continuous_snd) G.toContinuousMap ab5H (by
          intro z hz
          have hx : z.val.2 ∈ frontier (P i) :=
            continuous_snd.frontier_preimage_subset (P i) hz
          exact ((H i).prop z.val.1 ⟨z.val.2, z.property⟩ hx).trans
            (G.prop z.val.1 z.val.2 (ab5G ⟨z.val.2, z.property⟩)).symm)
      let g' : C(X, Y) := ⟨fun x => J (1, x), by fun_prop⟩
      have dPC (t : unitInterval) (x : P i) : J (t, (x : X)) = H i (t, x) :=
        hJin ⟨(t, x), x.property⟩
      have gI9 (t : unitInterval) (x : X) (hx : x ∉ P i) : J (t, x) = G (t, x) :=
        naU (t, x) hx
      have gdv : aa8 e d
          (⟨fun x : (univ : Set X) => (⟨g' x, mem_univ _⟩ : (univ : Set Y)),
            by fun_prop⟩ : C((univ : Set X), (univ : Set Y))) := by
        apply hg.ab5J (hP i) (hf i)
        · intro x
          exact Subtype.ext ((dPC 1 x).trans ((H i).map_one_left x))
        · intro x hx
          exact Subtype.ext ((gI9 1 x hx).trans (G.map_one_left x))
      let G' : old.HomotopyRel g' (⋃ j ∈ insert i s, interior (P j))ᶜ :=
        { toContinuousMap := J
          map_zero_left := by
            intro x
            by_cases hx : x ∈ P i
            · exact (dPC 0 ⟨x, hx⟩).trans ((H i).map_zero_left ⟨x, hx⟩)
            · exact (gI9 0 x hx).trans (G.map_zero_left x)
          map_one_left := fun _ => rfl
          prop' := by
            intro t x hx
            by_cases hxi : x ∈ P i
            · apply (dPC t ⟨x, hxi⟩).trans
              apply (H i).prop
              exact (mem_frontier_iff_notMem_interior hxi).mpr (fun hi => hx (mem_iUnion₂.mpr
                ⟨i, Finset.mem_insert_self _ _, hi⟩))
            · apply (gI9 t x hxi).trans
              exact G.prop t x (fun hs => hx (by
                obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hs
                exact mem_iUnion₂.mpr ⟨j, Finset.mem_insert_of_mem hj, hxj⟩)) }
      refine ⟨g', gdv, G', ?_⟩
      intro j hj t x
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact dPC t x
      · by_cases hxi : (x : X) ∈ P i
        · have hji : j ≠ i := fun heq => his (heq ▸ hj)
          exact (dPC t ⟨x, hxi⟩).trans
            (((H i).prop t ⟨x, hxi⟩ (adq i j hji.symm ⟨hxi, x.property⟩)).trans
              ((H j).prop t x (adq j i hji ⟨x.property, hxi⟩)).symm)
        · exact (gI9 t x hxi).trans (hG j hj t x)
  obtain ⟨g, hg, G, hG⟩ := hex Finset.univ
  have hset : (⋃ i ∈ (Finset.univ : Finset η), interior (P i))ᶜ =
      (⋃ i, interior (P i))ᶜ := by simp
  let G' : old.HomotopyRel g (⋃ i, interior (P i))ᶜ :=
    { G.toHomotopy with prop' := by intro t x hx; exact G.prop t x (hset.symm ▸ hx) }
  refine ⟨g, hg, ?_, ?_, G', ?_⟩
  · intro i x
    exact (G.map_one_left x).symm.trans ((hG i (Finset.mem_univ _) 1 x).trans
      ((H i).map_one_left x))
  · intro x hx
    exact (G.map_one_left x).symm.trans (G.prop 1 x (by
      intro hi
      obtain ⟨i, _, hxi⟩ := mem_iUnion₂.mp hi
      exact hx (mem_iUnion.mpr ⟨i, interior_subset hxi⟩)))
  · intro i t x
    exact hG i (Finset.mem_univ _) t x
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.acr
theorem rnz
    {X E ι : Type*} [Qd X]
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (e : ι → Qb X E)
    (T : Qb X E)
    (hT : ∀ i, (e i).symm.trans T ∈ jz E)
    (psi ell : E →ᴬ[ℝ] ℝ) (u v : E)
    (hpu : psi.contLinear u = 1) (hlv : ell.contLinear v = 1)
    (hpv : psi.contLinear v = 0) :
    ∃ G : Qb X E,
      G.source = T.source ∧
      (∀ i, (e i).symm.trans G ∈ jz E) ∧
      (∀ x, psi (T x) = 0 → ell (T x) = 0 → G x = T x) ∧
      (∀ x, (0 ≤ psi (T x) ∧ 0 ≤ ell (T x)) ↔ 0 ≤ psi (G x)) ∧
      (∀ x, (psi (T x) = 0 ∧ 0 ≤ ell (T x)) ↔
        psi (G x) = 0 ∧ 0 ≤ ell (G x)) ∧
      ∀ x, (ell (T x) = 0 ∧ 0 ≤ psi (T x)) ↔
        psi (G x) = 0 ∧ ell (G x) ≤ 0 := by
  let u' := u - ell.contLinear u • v
  have hpu' : psi.contLinear u' = 1 := by
    simp only [u', map_sub, map_smul, hpv, smul_zero, sub_zero, hpu]
  have hlu' : ell.contLinear u' = 0 := by
    simp only [u', map_sub, map_smul, hlv, smul_eq_mul, mul_one, sub_self]
  obtain ⟨H, hH, _, _, hfix, afR, hold, hnew⟩ :=
    psi.gWF ell u' v hpu' hlu' hpv hlv
  let G := T.trans H.toOpenPartialHomeomorph
  have hGs : G.source = T.source := by
    change T.source ∩ T ⁻¹' univ = T.source
    rw [preimage_univ, inter_univ]
  refine ⟨G, hGs, ?_, fun x hx hy => hfix (T x) hx hy,
    fun x => afR (T x), fun x => hold (T x), fun x => hnew (T x)⟩
  intro i
  simpa only [G, OpenPartialHomeomorph.trans_assoc] using
    (jz E).trans (hT i) hH
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
variable {E X ι : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qj E] [Qd X]
open Classical in
theorem abZH
    (e : ι → Qb X V3)
    (K0 B0 : SimplicialComplex ℝ E) (hK0 : K0.faces.Finite) (hB0 : B0.faces.Finite)
    (dty : B0.space ⊆ K0.space)
    {S M : Set X} (H0 : K0.space ≃ₜ S) (g : E → X)
    (hH0 : ∀ z : K0.space, (H0 z : X) = g z)
    (abw : e5 e g K0.space)
    (f7A : ∀ z ∈ K0.space, g z ∈ M ↔ z ∈ B0.space)
    (hlocal : ∀ x ∈ S, ∃ T : Qb X V3,
      x ∈ T.source ∧ (∀ i, (e i).symm.trans T ∈ jz V3) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0) ∧ Disjoint T.source M) ∨
        ∃ (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          psi.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0 ∧ 0 ≤ psi (T y)) ∧
          ∀ y ∈ T.source, y ∈ S → (y ∈ M ↔ psi (T y) = 0))) :
    ∃ K B : SimplicialComplex ℝ E,
      K.faces.Finite ∧ K.aqi K0 ∧ B ≤ K ∧ B.space = B0.space ∧
      (∀ t ∈ K.faces, (∀ v ∈ t, v ∈ B.vertices) → t ∈ B.faces) ∧
      (∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 3) ∧
      (∀ t ∈ K.faces, t.card = 2 →
        {q : Finset E | q ∈ K.faces ∧ q.card = 3 ∧ t ⊆ q}.ncard =
          if t ∈ B.faces then 1 else 2) ∧
      ∀ v ∈ K.vertices, IsConnected (K.link v).space := by
  classical
  have hgS (z : K0.space) : g z ∈ S := by
    rw [← hH0 z]
    exact (H0 z).property
  choose T hpoint lV ayi using fun z : K0.space => hlocal (g z) (hgS z)
  obtain ⟨K, marks, hK, asp, hmarks, ac6⟩ :=
    abw.egu K0 hK0 T lV hpoint
      (fun _ : Unit => B0) (fun _ => hB0) (fun _ => dty)
  let B := marks ()
  let H : K.space ≃ₜ S := (Homeomorph.setCongr asp.aaN).trans H0
  have hH (z : K.space) : (H z : X) = g z := hH0 ⟨z, asp.aaN ▸ z.property⟩
  have hBM (z : E) (hz : z ∈ K.space) : g z ∈ M ↔ z ∈ B.space := by
    rw [(hmarks ()).2.1]
    exact f7A z (asp.aaN ▸ hz)
  have abp : ∀ p ∈ K.vertices, ∃ C : Qb X V3,
      MapsTo g (K.jZ p).space C.source ∧
      (K.jZ p).n9 (fun z => C (g z)) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ C.source, y ∈ S ↔ ell (C y) = 0) ∧ Disjoint C.source M) ∨
        ∃ (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          psi.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (∀ y ∈ C.source, y ∈ S ↔ ell (C y) = 0 ∧ 0 ≤ psi (C y)) ∧
          ∀ y ∈ C.source, y ∈ S → (y ∈ M ↔ psi (C y) = 0)) := by
    intro p hp
    obtain ⟨z, hsource, n8⟩ := ac6 p hp
    exact ⟨T z, hsource, n8, ayi z⟩
  obtain ⟨hpure, aKZ, abz⟩ :=
    K.kfL B hK (hmarks ()).1
      (hmarks ()).2.2 (abZL K B hK H g hH hBM abp)
  refine ⟨K, B, hK, asp, (hmarks ()).1, (hmarks ()).2.1,
    (hmarks ()).2.2, hpure, ?_, ?_⟩
  · intro t ht htc
    have hc : (K.aaQ t).vertices.ncard =
        {q : Finset E | q ∈ K.faces ∧ q.card = 3 ∧ t ⊆ q}.ncard := by
      simpa only [htc] using K.a7d t
    exact hc.symm.trans (aKZ t ht htc)
  · intro v hv
    simpa only [K.aYo] using abz v hv
end PoincareMT.aY.acr
end
section
open Set
namespace PoincareMT.aY
variable (ι κ : Type*) [Fintype ι] [Fintype κ]
  (L : Submodule ℤ (κ → ℝ))
local notation "H" => abh ι κ L
local notation "R" => p7 ι κ L
local notation "B" => agD ι κ L
local notation "BR" =>
  (Subtype.val : R → lY ι κ L) ⁻¹' frontier R
def iZA
    (phi : C(H, H)) (F : (ContinuousMap.id H).HomotopyRel phi B) :
    (ContinuousMap.id R).HomotopyRel
      (acD ι κ L phi) BR := by
  let q := aoO ι κ L
  refine {
    toFun := fun z => q.symm (F (z.1, q z.2))
    continuous_toFun := q.symm.continuous.comp
      (F.continuous.comp (continuous_fst.prodMk (q.continuous.comp continuous_snd)))
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_
  }
  · intro x
    rw [F.apply_zero]
    exact q.symm_apply_apply x
  · intro x
    rw [F.apply_one]
    rfl
  · intro t x hx
    have hxB : q x ∈ B :=
      (Set.ext_iff.mp (eja ι κ L) x).mpr hx
    change q.symm (F (t, q x)) = x
    rw [F.eq_fst t hxB]
    exact q.symm_apply_apply x
end PoincareMT.aY
end
section
open Set Geometry Filter
open scoped Topology
namespace OpenPartialHomeomorph
variable {X E ι : Type*} [Qd X] [T2Space X] [LocallyCompactSpace X]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
theorem m85
    (e : ι → Qb X E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    {A U : Set X} (hA : Qf A) (hU : IsOpen U) (hAU : A ⊆ U)
    {f : X → ℝ} (hf : Qk f U)
    (asx : ∀ i, k7 (f ∘ (e i).symm)
      ((e i).target ∩ (e i).symm ⁻¹' U))
    {r : ℝ} (hr : 0 < r) (hbound : ∀ x ∈ A, |f x| ≤ r) :
    ∃ (g : X → ℝ) (C : Set X), Qf C ∧ C ⊆ U ∧ Qg g ∧
      (∀ i, k7 (g ∘ (e i).symm) (e i).target) ∧
      EqOn g f A ∧ (∀ x, |g x| ≤ r) ∧ (∀ x, x ∉ C → g x = 0) := by
  classical
  obtain ⟨w, C, V, hC, hCU, _, hAV, hwc, hwu, cl4, ara, blT⟩ :=
    gUe e lV hcover hA hU hAU
  let b := fun x => r * w x
  let g := U.indicator (fun x => Max.max (-b x) (Min.min (b x) (f x)))
  have hbc : Qg b := continuous_const.mul hwc
  have cGP (x : X) : 0 ≤ b x := mul_nonneg hr.le (hwu x).1
  have cY6 (x : X) : b x ≤ r := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hwu x).2 hr.le
  have bU9 (x : X) (hx : x ∈ U) :
      g x = Max.max (-b x) (Min.min (b x) (f x)) := indicator_of_mem hx _
  have b3C (x : X) (hx : x ∉ C) : g x = 0 := by
    by_cases hxU : x ∈ U
    · rw [bU9 x hxU]
      have hb : b x = 0 := by simp only [b, ara x hx, mul_zero]
      rw [hb, neg_zero]
      exact max_eq_left (min_le_left _ _)
    · exact indicator_of_notMem hxU _
  have hgc : Qg g := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxU : x ∈ U
    · apply ContinuousAt.congr
        (hbc.continuousAt.neg.max (hbc.continuousAt.min (hf.continuousAt (hU.mem_nhds hxU))))
      filter_upwards [hU.mem_nhds hxU] with y hy
      exact (bU9 y hy).symm
    · apply (continuousAt_const : ContinuousAt (fun _ : X => (0 : ℝ)) x).congr_of_eventuallyEq
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds
        (show x ∉ C from fun hx => hxU (hCU hx))] with y hy
      exact b3C y hy
  refine ⟨g, C, hC, hCU, hgc, ?_, ?_, ?_, b3C⟩
  · intro i
    let T := (e i).target ∩ (e i).symm ⁻¹' U
    have hT : IsOpen T := (e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hU
    have coX : k7 (b ∘ (e i).symm) (e i).target := by
      let a := (r • ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap
      have h := (adV a isOpen_univ).comp (blT i)
      rw [preimage_univ, inter_univ] at h
      exact h.congr (fun _ _ => rfl)
    have hbT := coX.mono hT inter_subset_left
    have hgT : k7 (g ∘ (e i).symm) T := by
      apply (hbT.neg.max (hbT.min (asx i))).congr
      intro y hy
      exact (bU9 ((e i).symm y) hy.2).symm
    let W := (e i).target ∩ (e i).symm ⁻¹' Cᶜ
    have hW : IsOpen W := (e i).symm.continuousOn.isOpen_inter_preimage
      (e i).open_target hC.isClosed.isOpen_compl
    have hgW : k7 (g ∘ (e i).symm) W := by
      apply (adV (ContinuousAffineMap.const ℝ E (0 : ℝ)) hW).congr
      intro y hy
      exact (b3C ((e i).symm y) hy.2).symm
    apply k7.locality
    intro y hy
    by_cases hyU : (e i).symm y ∈ U
    · exact ⟨T, ⟨hy, hyU⟩, hgT.mono ((e i).open_target.inter hT) inter_subset_right⟩
    · exact ⟨W, ⟨hy, fun h => hyU (hCU h)⟩,
        hgW.mono ((e i).open_target.inter hW) inter_subset_right⟩
  · intro x hx
    rw [bU9 x (hAU hx)]
    have hb : b x = r := by simp only [b, cl4 (hAV hx), mul_one]
    rw [hb, min_eq_right (abs_le.mp (hbound x hx)).2,
      max_eq_right (abs_le.mp (hbound x hx)).1]
  · intro x
    by_cases hxU : x ∈ U
    · rw [bU9 x hxU]
      apply abs_le.mpr
      exact ⟨(neg_le_neg (cY6 x)).trans (le_max_left _ _),
        max_le ((neg_nonpos.mpr (cGP x)).trans hr.le)
          ((min_le_left _ _).trans (cY6 x))⟩
    · rw [show g x = 0 from indicator_of_notMem hxU _, abs_zero]
      exact hr.le
end OpenPartialHomeomorph
end
section
open Set
namespace Geometry
variable {E F X ι : Type*}
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
  [Qd X]
  {e : ι → Qb X F} {f : E → X} {S : Set E}
theorem e5.f6y
    (hf : e5 e f S)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hemb : Topology.IsEmbedding (fun z : S => f z)) (x : S) :
    f x ∈ interior (f '' S) ↔ (x : E) ∈ interior S := by
  obtain ⟨i, J, V, _, hJS, hV, hxV, hVJ, hfJ, aae⟩ := hf.coordinates x
  have hxJ : (x : E) ∈ J.space := hVJ ⟨x, hxV, rfl⟩
  have hxG : f x ∈ (e i).source := hfJ hxJ
  have hinj : InjOn ((e i) ∘ f) J.space := by
    intro y hy z hz hyz
    have iB1 : f y = f z := (e i).injOn (hfJ hy) (hfJ hz) hyz
    have hsub : (⟨y, hJS hy⟩ : S) = ⟨z, hJS hz⟩ := hemb.injective iB1
    exact congrArg Subtype.val hsub
  obtain ⟨H, hH, anh⟩ := aae.akI hinj
  have hfinite : (e i) (f x) ∈ interior (((e i) ∘ f) '' J.space) ↔
      (x : E) ∈ interior J.space := by
    simpa only [anh, Function.comp_apply] using hH.mem_interior_iff hdim ⟨x, hxJ⟩
  constructor
  · intro hx
    obtain ⟨O, hO, xQ, _, kL⟩ :=
      hemb.kke (e i) hJS hfJ x V hV hxV hVJ
    let W : Set F := ((e i) '' (interior (f '' S) ∩ (e i).source)) ∩ O
    have hW : IsOpen W :=
      ((e i).isOpen_image_of_subset_source
        (isOpen_interior.inter (e i).open_source) inter_subset_right).inter hO
    have hxW : (e i) (f x) ∈ W := ⟨⟨f x, ⟨hx, hxG⟩, rfl⟩, xQ⟩
    have hWJ : W ⊆ ((e i) ∘ f) '' J.space := by
      rintro y ⟨⟨z, hz, rfl⟩, hyO⟩
      exact (kL.subset
        ⟨⟨z, ⟨interior_subset hz.1, hz.2⟩, rfl⟩, hyO⟩).1
    exact interior_mono hJS (hfinite.mp ((hW.subset_interior_iff.mpr hWJ) hxW))
  · intro hx
    have aca7 : (x : E) ∈ interior J.space := by
      obtain ⟨A, hA, hAV⟩ := isOpen_induced_iff.mp hV
      have hxA : (x : E) ∈ A := by
        change x ∈ (Subtype.val : S → E) ⁻¹' A
        rwa [hAV]
      have hAJ : A ∩ interior S ⊆ J.space := by
        intro y hy
        have hyV : (⟨y, interior_subset hy.2⟩ : S) ∈ V := by
          rw [← hAV]
          exact hy.1
        exact hVJ ⟨⟨y, interior_subset hy.2⟩, hyV, rfl⟩
      exact ((hA.inter isOpen_interior).subset_interior_iff.mpr hAJ) ⟨hxA, hx⟩
    have ht : interior (((e i) ∘ f) '' J.space) ⊆ (e i).target := by
      rintro y hy
      obtain ⟨z, hz, rfl⟩ := interior_subset hy
      exact (e i).map_source (hfJ hz)
    let W : Set X := (e i).symm '' interior (((e i) ∘ f) '' J.space)
    have hW : IsOpen W := (e i).symm.isOpen_image_of_subset_source isOpen_interior ht
    have hWS : W ⊆ f '' S := by
      rintro y ⟨z, hz, rfl⟩
      obtain ⟨w, hw, rfl⟩ := interior_subset hz
      change (e i).symm ((e i) (f w)) ∈ f '' S
      rw [(e i).left_inv (hfJ hw)]
      exact mem_image_of_mem f (hJS hw)
    exact (hW.subset_interior_iff.mpr hWS)
      ⟨(e i) (f x), hfinite.mpr aca7, (e i).left_inv hxG⟩
end Geometry
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem aczR
    {S T D : Set P2} (e : S ≃ₜ T) (he : e.f8)
    (hD : c8 P2 D (frontier D)) (hDS : D ⊆ interior S) :
    ∃ (P : Set P2) (q : D ≃ₜ P),
      q.f8 ∧ c8 P2 P (frontier P) ∧ P ⊆ interior T ∧
      (∀ x : D, (q x : P2) = e ⟨x, interior_subset (hDS x.property)⟩) ∧
      (∀ x : S, (e x : P2) ∈ P ↔ (x : P2) ∈ D) ∧
      (∀ x : S, (e x : P2) ∈ interior P ↔ (x : P2) ∈ interior D) ∧
      ∀ x : S, (e x : P2) ∈ frontier P ↔ (x : P2) ∈ frontier D := by
  obtain ⟨f, hf, hval⟩ := he
  have hfi : InjOn f S := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (e.injective (show e ⟨x, hx⟩ = e ⟨y, hy⟩ from
      Subtype.ext ((hval ⟨x, hx⟩).trans (hxy.trans (hval ⟨y, hy⟩).symm))))
  have hsub : D ⊆ S := hDS.trans interior_subset
  have ehd := hD
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := ehd
  have hfD : fF f D := by
    rw [← hKs]
    exact hf.restrict K hK (hKs.subset.trans hsub)
  obtain ⟨q, hq, abR⟩ := hfD.akI (hfi.mono hsub)
  have hP := hD.image hfD (hfi.mono hsub)
  have hPf : c8 P2 (f '' D) (frontier (f '' D)) :=
    (hP.aGR rfl).symm ▸ hP
  have hmem (B : Set P2) (hBS : B ⊆ S) (x : S) :
      (e x : P2) ∈ f '' B ↔ (x : P2) ∈ B := by
    rw [hval]
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact hfi (hBS hy) x.property hxy ▸ hy
    · intro hx
      exact mem_image_of_mem f hx
  have cW (x : S) :
      (e x : P2) ∈ frontier (f '' D) ↔ (x : P2) ∈ frontier D := by
    rw [hP.aGR rfl]
    exact hmem (frontier D) (hD.1.trans hsub) x
  refine ⟨f '' D, q, hq, hPf, ?_, ?_, hmem D hsub, ?_, cW⟩
  · rintro z ⟨x, hx, rfl⟩
    rw [← hval ⟨x, hsub hx⟩]
    exact (show e.f8 from ⟨f, hf, hval⟩).mem_interior rfl (hDS hx)
  · intro x
    exact (abR x).trans (hval ⟨x, hsub x.property⟩).symm
  · intro x
    rw [hPf.aYn rfl, hD.aYn rfl]
    exact and_congr (hmem D hsub x) (not_congr (cW x))
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY
theorem acsq
    {E X ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qj E] [Qd X] [T2Space X]
    {e : ι → Qb X (Fin 3 → ℝ)}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz (Fin 3 → ℝ))
    (K M : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hM : M.faces.Finite)
    {g : E → X} (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (mark : Set X) (hmark : IsClosed mark)
    {z : E → ℝ} (hz : Qg z) {c : ℝ} (hc : 0 < c)
    (hMs : M.space = K.space ∩ {x | z x ≤ c})
    (hzero : ∀ x ∈ K.space, g x ∈ mark → z x = 0) :
    ∃ (R L : SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.aqi K ∧ L ≤ R ∧ L.space = M.space ∧
      (∀ s ∈ R.faces, (∀ v ∈ s, v ∈ L.vertices) → s ∈ L.faces) ∧
      (∀ p ∈ R.vertices, ∃ B : Qb X (Fin 3 → ℝ),
        MapsTo g (R.jZ p).space B.source ∧
        (∀ i, (e i).symm.trans B ∈ jz (Fin 3 → ℝ)) ∧
        (R.jZ p).n9 (B ∘ g)) ∧
      ∀ s ∈ R.faces, s ∉ L.faces →
        ∃ (B : Qb X (Fin 3 → ℝ)) (A : E →ᴬ[ℝ] (Fin 3 → ℝ)),
          (∀ i, (e i).symm.trans B ∈ jz (Fin 3 → ℝ)) ∧
          Disjoint B.source mark ∧ MapsTo g (convexHull ℝ (s : Set E)) B.source ∧
          EqOn (B ∘ g) A (convexHull ℝ (s : Set E)) := by
  classical
  let core : Set E := K.space ∩ {x | c ≤ z x}
  have lP : Qf core :=
    (K.adC hK).inter_right (isClosed_Ici.preimage hz)
  have acsI : IsClosed (g '' core) :=
    (lP.image_of_continuousOn (hg.continuousOn.mono inter_subset_left)).isClosed
  have hpoint (q : K.space) : ∃ i, g q ∈ (e i).source := by
    obtain ⟨i, P, U, _, _, _, hqU, hUP, hPe, _⟩ := hg.coordinates q
    exact ⟨i, hPe (hUP (mem_image_of_mem Subtype.val hqU))⟩
  choose index hindex using hpoint
  let O (q : K.space) : Set X := if g q ∈ mark then (g '' core)ᶜ else markᶜ
  have hO (q : K.space) : IsOpen (O q) := by
    unfold O
    split_ifs
    · exact acsI.isOpen_compl
    · exact hmark.isOpen_compl
  have hqO (q : K.space) : g q ∈ O q := by
    unfold O
    split_ifs with hq
    · rintro ⟨x, hx, heq⟩
      have hxq : x = q := hgi hx.1 q.property heq
      have hzc := hxq ▸ hx.2
      change c ≤ z q at hzc
      rw [hzero q q.property hq] at hzc
      exact hc.not_ge hzc
    · exact hq
  let B (q : K.space) := (e (index q)).restrOpen (O q) (hO q)
  have hB (q : K.space) (i : ι) : (e i).symm.trans (B q) ∈
      jz (Fin 3 → ℝ) := by
    apply (amL _).mpr
    exact (he i (index q)).1.mono ((e i).symm.trans (B q)).open_source
      (fun x hx => ⟨hx.1, hx.2.1⟩)
  obtain ⟨R, L, hR, hRK, hL, ac6⟩ :=
    hg.egu K hK B hB
      (fun q => ⟨hindex q, hqO q⟩) (fun _ : Unit => M) (fun _ => hM)
      (fun _ => hMs.subset.trans inter_subset_left)
  obtain ⟨hLR, hLs, kL⟩ := hL ()
  refine ⟨R, L (), hR, hRK, hLR, hLs, kL, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hmap, n8⟩ := ac6 p hp
    exact ⟨B q, hmap, hB q, n8⟩
  · intro s hs hsL
    obtain ⟨p, hp, hpL⟩ : ∃ p ∈ s, p ∉ (L ()).vertices := by
      by_contra hn
      push Not at hn
      exact hsL (kL s hs hn)
    obtain ⟨q, hmap, n8⟩ := ac6 p (R.ala hs hp)
    have bb5 : s ∈ (R.jZ p).faces := ⟨hs, by simpa only [Finset.insert_eq_of_mem hp] using hs⟩
    obtain ⟨A, hA⟩ := n8 s bb5
    have cLN := hmap.mono_left ((R.jZ p).convexHull_subset_space bb5)
    have bEZ : g q ∉ mark := by
      intro hq
      have hpK : p ∈ K.space := hRK.aaN.subset
        (R.vertices_subset_space (R.ala hs hp))
      have hpM : p ∉ M.space := by
        intro hpM
        have acsJ : p ∈ (L ()).space := hLs.symm.subset hpM
        obtain ⟨t, ht, hpt⟩ := SimplicialComplex.mem_space_iff.mp acsJ
        have acsK : ({p} : Finset E) ⊆ t :=
          R.aIr (R.ala hs hp) (hLR ht)
            (by simp) hpt
        exact hpL ((L ()).down_closed ht acsK (Finset.singleton_nonempty p))
      have hpc : c < z p := lt_of_not_ge (fun h => hpM (hMs.symm.subset ⟨hpK, h⟩))
      have hpB := cLN (subset_convexHull ℝ _ hp)
      have hpn : g p ∉ g '' core := by
        have hh : g p ∈ O q := hpB.2
        simpa only [O, if_pos hq, mem_compl_iff] using hh
      exact hpn ⟨p, ⟨hpK, hpc.le⟩, rfl⟩
    refine ⟨B q, A, hB q, ?_, cLN, hA⟩
    apply disjoint_left.mpr
    intro x hx cD9
    have hh : x ∈ O q := hx.2
    exact (show x ∉ mark by simpa only [O, if_neg bEZ, mem_compl_iff] using hh) cD9
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.bh9
theorem acs2
    {D E V X ι : Type*}
    [Qa D] [Qc ℝ D] [FiniteDimensional ℝ D]
    [Qa E] [Qc ℝ E]
    [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
    [Qd X] [T2Space X]
    {e : ι → Qb X V}
    (K : SimplicialComplex ℝ D) (hK : K.faces.Finite)
    {g : D → X} (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (Q : Qb X E)
    (hQ : ∀ i, k7 ((e i).symm.trans Q) ((e i).symm.trans Q).source)
    (x : K.space) (hxQ : g x ∈ Q.source)
    {U : Set X} (hU : IsOpen U) (hxU : g x ∈ U) :
    ∃ (f : D → E) (O : Set X),
      fF f K.space ∧ IsOpen O ∧ g x ∈ O ∧
      O ⊆ U ∩ Q.source ∧ ∀ z ∈ K.space, g z ∈ O → f z = Q (g z) := by
  classical
  obtain ⟨N, W, hN, hNK, hW, hxW, hWN, _, aae⟩ :=
    hg.ndh K hK Q hQ x hxQ
  obtain ⟨f, hf, hfQ, _, _⟩ := aae.ds8 K hK hNK
    isOpen_univ (subset_univ _)
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp
    (K.adC hK)
  let bad := (fun z : K.space => g z) '' Wᶜ
  have hbad : Qf bad := hW.isClosed_compl.isCompact.image hg.continuousOn.domRestrict
  let O := (U ∩ Q.source) ∩ badᶜ
  have exP : g x ∉ bad := by
    rintro ⟨z, hz, heq⟩
    have hzx : z = x := Subtype.ext (hgi z.property x.property heq)
    exact hz (hzx.symm ▸ hxW)
  refine ⟨f, O, hf, (hU.inter Q.open_source).inter hbad.isClosed.isOpen_compl,
    ⟨⟨hxU, hxQ⟩, exP⟩, inter_subset_left, ?_⟩
  intro z hz hzO
  have hzW : (⟨z, hz⟩ : K.space) ∈ W := by
    by_contra hn
    exact hzO.2 ⟨⟨z, hz⟩, hn, rfl⟩
  exact hfQ (hWN ⟨⟨z, hz⟩, hzW, rfl⟩)
end PoincareMT.aY.bh9
end
section
open Set Metric Geometry Topology Filter
open scoped Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem rz0
    {E X ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qd X] [T2Space X]
    {e : ι → Qb X V3}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {g : E → X} (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (B : Qb X V3)
    (hB : ∀ i, (e i).symm.trans B ∈ jz V3)
    (H : Qb V3 C3) (hH : k7 H H.source)
    {S : Set X}
    (hS : ∀ z ∈ H.source, B.symm z ∈ S ↔ (H z).2 = 0 ∧ 0 ≤ (H z).1.2)
    (oL : ∀ z ∈ H.source, B.symm z ∈ g '' K.space ↔ (H z).1.1 = 0 ∧ 0 ≤ (H z).1.2)
    (x : K.space) (hxB : g x ∈ B.source) (hxH : B (g x) ∈ H.source)
    (hzero : H (B (g x)) = 0) :
    ∃ d rim : Set E, c8 ℝ d rim ∧ (x : E) ∈ rim ∧
      d ⊆ {z | z ∈ K.space ∧ g z ∈ S} ∧
      ∀ᶠ z in 𝓝 (x : E), (z ∈ K.space ∧ g z ∈ S) ↔ z ∈ d := by
  obtain ⟨N, U, hN, hNK, hU, hxU, hUN, lC, aae, J, hJ, cU0, aPL, ne9⟩ :=
    hg.rzZ K hK hgi B hB H hH x hxB hxH
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp (K.adC hK)
  have hge : IsEmbedding (fun z : K.space => g z) :=
    (hg.continuousOn.domRestrict.isClosedEmbedding
      (fun a b hab => Subtype.ext (hgi a.property b.property hab))).isEmbedding
  obtain ⟨W, hW, hWU⟩ := hge.isInducing.isOpen_iff.mp hU
  have hxW : g x ∈ W := hWU.symm.subset hxU
  let O := H.target ∩ H.symm ⁻¹' (B.target ∩ B.symm ⁻¹' W)
  have hO : IsOpen O := H.symm.isOpen_inter_preimage (B.symm.isOpen_inter_preimage hW)
  have hH0 : H.symm 0 = B (g x) := by rw [← hzero, H.left_inv hxH]
  have dgP : (0 : C3) ∈ O := by
    refine ⟨hzero ▸ H.map_source hxH, ?_⟩
    change H.symm 0 ∈ B.target ∩ B.symm ⁻¹' W
    rw [hH0]
    exact ⟨B.map_source hxB, by simpa only [mem_preimage, B.left_inv hxB] using hxW⟩
  let axis : ℝ →ᴬ[ℝ] C3 :=
    ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)).prod
      (0 : ℝ →L[ℝ] ℝ) |>.toContinuousAffineMap
  have mJ (t : ℝ) : axis t = ((0, t), 0) := rfl
  have hai : Function.Injective axis := fun u v h => congrArg (fun z : C3 => z.1.2) h
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.mp (hO.preimage axis.continuous) 0
    (show axis 0 ∈ O from dgP)
  let ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have huO {u : ℝ} (hu : u ∈ Icc 0 ε) : axis u ∈ O := by
    apply hδO
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> dsimp only [ε] at * <;> linarith [hu.1, hu.2]
  have bpE {u : ℝ} (hu : u ∈ Icc 0 ε) :
      axis u ∈ (H ∘ B ∘ g) '' N.space := by
    have hwo := huO hu
    have hwH : H.symm (axis u) ∈ H.source := H.map_target hwo.1
    have hwK : B.symm (H.symm (axis u)) ∈ g '' K.space :=
      (oL _ hwH).mpr (by rw [H.right_inv hwo.1]; exact ⟨rfl, hu.1⟩)
    obtain ⟨z, hzK, heq⟩ := hwK
    have hzB : g z ∈ B.source := heq.symm ▸ B.map_target hwo.2.1
    have bwr : H (B (g z)) = axis u := by
      rw [heq, B.right_inv hwo.2.1, H.right_inv hwo.1]
    have hzU : (⟨z, hzK⟩ : K.space) ∈ U := hWU.subset
      (show g z ∈ W from heq.symm ▸ hwo.2.2)
    exact ⟨z, hUN ⟨⟨z, hzK⟩, hzU, rfl⟩, bwr⟩
  obtain ⟨q, hq, abR⟩ := cU0
  have hqi : InjOn q ((H ∘ B ∘ g) '' N.space) := by
    intro u hu v hv heq
    exact congrArg Subtype.val (J.symm.injective (Subtype.ext
      ((abR ⟨u, hu⟩).trans (heq.trans (abR ⟨v, hv⟩).symm))))
  have hqN {z : C3} (hz : z ∈ (H ∘ B ∘ g) '' N.space) : q z ∈ N.space := by
    rw [← abR ⟨z, hz⟩]
    exact (J.symm ⟨z, hz⟩).property
  have dJk {z : C3} (hz : z ∈ (H ∘ B ∘ g) '' N.space) : H (B (g (q z))) = z := by
    rw [← abR ⟨z, hz⟩]
    exact ne9 ⟨z, hz⟩
  have h0 : (0 : ℝ) ∈ Icc 0 ε := ⟨le_rfl, hε.le⟩
  have hxN : (x : E) ∈ N.space := hUN ⟨x, hxU, rfl⟩
  have ajO : q (axis 0) = x := by
    have heq : (⟨axis 0, bpE h0⟩ : (H ∘ B ∘ g) '' N.space) = J ⟨x, hxN⟩ :=
      Subtype.ext (hzero.symm.trans (aPL ⟨x, hxN⟩).symm)
    rw [← abR ⟨axis 0, bpE h0⟩, heq, J.symm_apply_apply]
  let segment := axis '' Icc 0 ε
  have nfa : segment ⊆ (H ∘ B ∘ g) '' N.space := by
    rintro _ ⟨u, hu, rfl⟩
    exact bpE hu
  have hball := (bNe hε
    axis hai.injOn).aqT hq nfa hqi
  have hsubset : q '' segment ⊆ {z | z ∈ K.space ∧ g z ∈ S} := by
    rintro z ⟨w, ⟨u, hu, rfl⟩, rfl⟩
    have hzN := hqN (bpE hu)
    have hc := lC _ hzN
    refine ⟨hNK hzN, ?_⟩
    have hh := (hS _ hc.2).mpr (by rw [dJk (bpE hu)]; exact ⟨rfl, hu.1⟩)
    rwa [B.left_inv hc.1] at hh
  have hcenter : (x : E) ∈ q '' {axis 0, axis ε} :=
    ⟨axis 0, Or.inl rfl, ajO⟩
  let Near : Set K.space := (fun z => g z) ⁻¹'
    (B.source ∩ B ⁻¹' (H.source ∩ H ⁻¹' {z : C3 | |z.1.2| < ε}))
  have nfb : IsOpen Near := (B.isOpen_inter_preimage (H.isOpen_inter_preimage
    (isOpen_lt (by fun_prop) continuous_const))).preimage hg.continuousOn.domRestrict
  have nfc : x ∈ Near := by
    refine ⟨hxB, hxH, ?_⟩
    change |(H (B (g x))).1.2| < ε
    rw [hzero]
    simpa using hε
  obtain ⟨T, hT, i2D⟩ := isOpen_induced_iff.mp nfb
  have hxT : (x : E) ∈ T := i2D.symm.subset nfc
  refine ⟨q '' segment, q '' {axis 0, axis ε}, hball, hcenter, hsubset, ?_⟩
  filter_upwards [hT.mem_nhds hxT] with z hzT
  constructor
  · rintro ⟨hzK, hzS⟩
    have hc := i2D.subset (show (⟨z, hzK⟩ : K.space) ∈ Subtype.val ⁻¹' T from hzT)
    have htarget : (H (B (g z))).1.1 = 0 ∧ 0 ≤ (H (B (g z))).1.2 :=
      (oL _ hc.2.1).mp (by
      rw [B.left_inv hc.1]
      exact mem_image_of_mem g hzK)
    have fO := htarget.1
    have hlast : (H (B (g z))).2 = 0 := ((hS _ hc.2.1).mp (by
      rwa [B.left_inv hc.1])).1
    let u := (H (B (g z))).1.2
    have hu : u ∈ Icc 0 ε := by
      have hh := abs_lt.mp (show |u| < ε from hc.2.2)
      exact ⟨htarget.2, hh.2.le⟩
    have dZb : axis u = H (B (g z)) :=
      Prod.ext (Prod.ext fO.symm rfl) hlast.symm
    have gef := lC _ (hqN (bpE hu))
    refine ⟨axis u, ⟨u, hu, rfl⟩, ?_⟩
    apply hgi (hNK (hqN (bpE hu))) hzK
    exact B.injOn gef.1 hc.1 (H.injOn gef.2 hc.2.1
      ((dJk (bpE hu)).trans dZb))
  · exact fun hz => hsubset hz
end PoincareMT.aY
end
section
open Set Geometry Topology
namespace Geometry
theorem e5.ack9
    {E V W X ι : Type*}
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
    [Qa W] [Qc ℝ W]
    [Qd X] {e : ι → Qb X V}
    {j : E → X} {K : SimplicialComplex ℝ E}
    (hj : e5 e j K.space) (hK : K.faces.Finite)
    (Q : Qb X W)
    (lV : ∀ i, k7
      ((e i).symm.trans Q) ((e i).symm.trans Q).source) :
    k7 (Q ∘ j) (interior K.space ∩ j ⁻¹' Q.source) := by
  have hopen : IsOpen (interior K.space ∩ j ⁻¹' Q.source) :=
    (hj.continuousOn.mono interior_subset).isOpen_inter_preimage
      isOpen_interior Q.open_source
  intro x hx
  obtain ⟨N, U, _, _, hU, hxU, hUN, _, hfinite⟩ :=
    hj.ndh K hK Q lV ⟨x, interior_subset hx.1⟩ hx.2
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.mp hU
  have xQ : x ∈ O := by
    have h := hxU
    rw [← hOU] at h
    exact h
  have hxN : x ∈ interior N.space := by
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset ((hO.inter isOpen_interior).mem_nhds ⟨xQ, hx.1⟩)
    intro y hy
    apply hUN
    refine ⟨⟨y, interior_subset hy.2⟩, ?_, rfl⟩
    rw [← hOU]
    exact hy.1
  obtain ⟨L, hL, hLN, aM4⟩ := hfinite
  have hxL : x ∈ interior L.space := hLN.symm ▸ hxN
  obtain ⟨T, hT, hxT, hTU, aae⟩ := aM4.e3k hL
    isCompact_singleton hopen (singleton_subset_iff.mpr ⟨hxL, hx⟩)
  exact ⟨T, hT, hxT (mem_singleton x), fun _ hy => (hTU hy).2, aae⟩
theorem e5.ackH
    {E V X ι : Type*}
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
    [Qd X] {e : ι → Qb X V}
    {j : E → X} {K : SimplicialComplex ℝ E}
    (hj : e5 e j K.space) (hK : K.faces.Finite)
    (Q : Qb X ((ℝ × ℝ) × ℝ))
    (lV : ∀ i, k7
      ((e i).symm.trans Q) ((e i).symm.trans Q).source) :
    k7 (Prod.fst ∘ Q ∘ j)
      (interior K.space ∩ j ⁻¹' Q.source) := by
  have aae := hj.ack9 hK Q lV
  have aAx := adV
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap isOpen_univ
  simpa using aAx.comp aae
end Geometry
end
section
open Set Metric Geometry
open scoped Pointwise
namespace Set
theorem rpV {ι : Type*} [Fintype ι]
    {r : ℝ} (hr : 0 < r) :
    c8 (ι → ℝ) (closedBall (0 : ι → ℝ) r)
      (sphere (0 : ι → ℝ) r) := by
  let A : (ι → ℝ) →ᴬ[ℝ] (ι → ℝ) :=
    (r • ContinuousLinearMap.id ℝ (ι → ℝ)).toContinuousAffineMap
  have hA : Function.Injective A := smul_right_injective (ι → ℝ) hr.ne'
  have h := (arl (ι := ι)).affine_image A hA.injOn
  have hball : A '' closedBall (0 : ι → ℝ) 1 = closedBall (0 : ι → ℝ) r := by
    change r • closedBall (0 : ι → ℝ) 1 = _
    rw [smul_closedBall' hr.ne']
    simp only [smul_zero, Real.norm_eq_abs, abs_of_pos hr, mul_one]
  have aaW : A '' sphere (0 : ι → ℝ) 1 = sphere (0 : ι → ℝ) r := by
    change r • sphere (0 : ι → ℝ) 1 = _
    rw [smul_sphere' hr.ne']
    simp only [smul_zero, Real.norm_eq_abs, abs_of_pos hr, mul_one]
  rwa [hball, aaW] at h
end Set
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
theorem e12
    {s : Finset E} (hs : s ∈ K.faces)
    (hmax : ∀ t ∈ K.faces, s ⊆ t → t = s) :
    (K.m6 s).space = {s.centroid ℝ id} := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_space_iff.mp hx
    have am4 : (a : Set E) ⊆ {s.centroid ℝ id} := by
      intro y hy
      obtain ⟨t, ht, hst, hty⟩ := ha.2 y hy
      exact hty.symm.trans (congrArg (fun v : Finset E => v.centroid ℝ id)
        (hmax t ht hst))
    simpa only [convexHull_singleton] using convexHull_mono am4 hxa
  · rintro x rfl
    exact (K.m6 s).vertices_subset_space
      (K.blJ hs)
end Geometry.SimplicialComplex
end
section
open Set Geometry Topology
namespace PoincareMT.aY
theorem acGh
    {X : Type*} [Qd X] {S T F : Set X}
    (hS : IsClosed S) (hT : IsClosed T) (hdis : Disjoint S T)
    (hF : F = S ∪ T) {x : X} (hx : x ∈ S) :
    connectedComponentIn S x = connectedComponentIn F x := by
  have hSF : S ⊆ F := hF.symm ▸ subset_union_left
  have hcompl : ((Subtype.val : F → X) ⁻¹' S)ᶜ =
      (Subtype.val : F → X) ⁻¹' T := by
    ext y
    have hy := hF.subset y.property
    exact ⟨fun h => hy.resolve_left h, fun hT hS => disjoint_left.mp hdis hS hT⟩
  have hclopen : IsClopen ((Subtype.val : F → X) ⁻¹' S) :=
    ⟨hS.preimage continuous_subtype_val,
      isClosed_compl_iff.mp (hcompl ▸ hT.preimage continuous_subtype_val)⟩
  have hsub : connectedComponentIn F x ⊆ S := by
    rw [connectedComponentIn_eq_image (hSF hx)]
    rintro y ⟨z, hz, rfl⟩
    exact isPreconnected_connectedComponent.subset_isClopen hclopen
      ⟨⟨x, hSF hx⟩, mem_connectedComponent, hx⟩ hz
  exact (connectedComponentIn_mono x hSF).antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (hSF hx)) hsub)
open Classical in
theorem acGf
    {E X : Type*} [Qa E] [Qc ℝ E]
    [Qj E] [Qd X] (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {S : Set X} (H : K.space ≃ₜ S)
    (D : K.lJ.pZ.ConnectedComponent) :
    ∃ (T : Set X) (G : (K.abX D).space ≃ₜ T),
      T ⊆ S ∧ (∀ x ∈ T, connectedComponentIn S x = T) ∧
      ∀ z, (G z : X) = (H (Set.inclusion
        (SimplicialComplex.zV (K.aqj D)) z) : X) := by
  classical
  let P := K.abX D
  have hPK : P.space ⊆ K.space :=
    SimplicialComplex.zV (K.aqj D)
  let j : P.space → X := fun z => H (Set.inclusion hPK z)
  have hj : IsEmbedding j :=
    IsEmbedding.subtypeVal.comp (H.isEmbedding.comp (IsEmbedding.inclusion hPK))
  let T := Set.range j
  let G : P.space ≃ₜ T := hj.toHomeomorph
  obtain ⟨z, hz⟩ := (K.bD4 D).nonempty
  let zK : K.space := ⟨z, hPK hz⟩
  have hP : (Subtype.val : K.space → E) ⁻¹' P.space = connectedComponent zK := by
    rw [← acr.iZ9 K hK D hz,
      connectedComponentIn_eq_image (hPK hz)]
    exact preimage_image_eq _ Subtype.val_injective
  have hH : H '' connectedComponent zK = connectedComponent (H zK) := by
    simpa only [connectedComponentIn_univ, image_univ, H.surjective.range_eq] using
      H.image_connectedComponentIn (mem_univ zK)
  have hT : T = connectedComponentIn S (H zK : X) := by
    rw [connectedComponentIn_eq_image (H zK).property, ← hH, ← hP]
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨H (Set.inclusion hPK w), ⟨Set.inclusion hPK w, w.property, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
  refine ⟨T, G, ?_, ?_, fun _ => rfl⟩
  · rintro x ⟨w, rfl⟩
    exact (H (Set.inclusion hPK w)).property
  · intro x hx
    rw [hT] at hx ⊢
    exact (connectedComponentIn_eq hx).symm
end PoincareMT.aY
end
section
open Set Geometry Topology unitInterval
namespace PoincareMT.aY.br8
theorem acew
    {E V X ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [T2Space X]
    (e : ι → OpenPartialHomeomorph X V)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {eps : ℝ} (oQ : 0 < eps)
    (c : E × ℝ → X)
    (apZ : e5 e c (K.space ×ˢ Icc (0 : ℝ) eps))
    (hemb : IsEmbedding (fun z : (K.space ×ˢ Icc (0 : ℝ) eps) => c z))
    (H : I → K.space ≃ₜ K.space)
    (hc : Continuous (fun z : I × K.space => H z.1 z.2))
    (hci : Continuous (fun z : I × K.space => (H z.1).symm z.2))
    (hzero : ∀ x, H 0 x = x)
    (track : (ℝ × E) → E)
    (bnK : fF track (Icc (0 : ℝ) 1 ×ˢ K.space))
    (hvalue : ∀ t : I, ∀ x : K.space, track ((t : ℝ), x) = (H t x : E)) :
    let P := K.space ×ˢ Icc (0 : ℝ) eps
    let D := c '' P
    ∃ (C : P ≃ₜ D) (Q : I → D ≃ₜ D),
      (∀ z : P, (C z : X) = c z) ∧ IsCompact D ∧ IsClosed D ∧
      Continuous (fun z : I × D => Q z.1 z.2) ∧
      Continuous (fun z : I × D => (Q z.1).symm z.2) ∧
      Q 0 = Homeomorph.refl D ∧
      (∀ t : I, ∀ z : P, Q t (C z) = C (cM4 oQ H hc hci t z)) ∧
      (∀ t : I, ∀ x : K.space,
        (Q t (C ⟨(x, 0), x.property, le_rfl, oQ.le⟩) : X) = c (H t x, 0)) ∧
      (∀ t : I, ∀ x : K.space,
        Q t (C ⟨(x, eps), x.property, oQ.le, le_rfl⟩) =
          C ⟨(x, eps), x.property, oQ.le, le_rfl⟩) ∧
      ∀ t : I,
        (∃ g : E × ℝ → X, e5 e g P ∧
          ∀ z : P, g z = (Q t (C z) : X)) ∧
        (∃ g : E × ℝ → X, e5 e g P ∧
          ∀ z : P, g z = ((Q t).symm (C z) : X)) := by
  let P := K.space ×ˢ Icc (0 : ℝ) eps
  let D := c '' P
  have hrange : range (fun z : P => c z) = D := by
    ext x
    simp only [mem_range, D, mem_image, Subtype.exists, exists_prop]
  obtain ⟨C, hCv⟩ : ∃ C : P ≃ₜ D, ∀ z : P, (C z : X) = c z :=
    ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr hrange), fun _ => rfl⟩
  let M (t : I) := cM4 oQ H hc hci t
  let Q (t : I) := C.symm.trans ((M t).trans C)
  have hQ (t : I) (z : P) : Q t (C z) = C (M t z) := by
    change C (M t (C.symm (C z))) = _
    rw [C.symm_apply_apply]
  have hcompact : IsCompact D :=
    ((K.adC hK).prod isCompact_Icc).image_of_continuousOn apZ.continuousOn
  have aeF (m : P ≃ₜ P) (hm : m.f8) :
      ∃ g : E × ℝ → X, e5 e g P ∧
        ∀ z : P, g z = (C (m z) : X) := by
    obtain ⟨f, hf, hfv⟩ := hm
    have hmaps : MapsTo f P P := by
      intro z hz
      rw [← hfv ⟨z, hz⟩]
      exact (m ⟨z, hz⟩).property
    have e05 := hf
    obtain ⟨J, hJ, hJs, _⟩ := e05
    have hg := apZ.afH J hJ
      (hJs.symm ▸ hf) (hJs.symm ▸ hmaps)
    refine ⟨c ∘ f, hJs ▸ hg, ?_⟩
    intro z
    change c (f z) = _
    rw [← hfv z]
    exact (hCv (m z)).symm
  refine ⟨C, Q, hCv, hcompact, hcompact.isClosed, ?_, ?_, ?_, hQ, ?_, ?_, ?_⟩
  · change Continuous (fun z : I × D => C (M z.1 (C.symm z.2)))
    have hin : Continuous (fun z : I × D => (z.1, C.symm z.2)) :=
      continuous_fst.prodMk (C.symm.continuous.comp continuous_snd)
    have hM : Continuous (fun z : I × P => M z.1 z.2) :=
      acer oQ H hc hci
    exact C.continuous.comp (f := fun z : I × D => M z.1 (C.symm z.2))
      (hM.comp (f := fun z : I × D => (z.1, C.symm z.2)) hin)
  · change Continuous (fun z : I × D => C ((M z.1).symm (C.symm z.2)))
    have hin : Continuous (fun z : I × D => (z.1, C.symm z.2)) :=
      continuous_fst.prodMk (C.symm.continuous.comp continuous_snd)
    have hM : Continuous (fun z : I × P => (M z.1).symm z.2) :=
      acet oQ H hc hci
    exact C.continuous.comp (f := fun z : I × D => (M z.1).symm (C.symm z.2))
      (hM.comp (f := fun z : I × D => (z.1, C.symm z.2)) hin)
  · apply Homeomorph.ext
    intro y
    obtain ⟨z, rfl⟩ := C.surjective y
    rw [hQ]
    change C (cM4 oQ H hc hci 0 z) = C z
    rw [aceq oQ H hc hci hzero]
    rfl
  · intro t x
    rw [hQ, rvk]
    exact hCv _
  · intro t x
    rw [hQ, rvm oQ H hc hci hzero]
  · intro t
    have hm := rvd oQ H hc hci track bnK hvalue t
    obtain ⟨g, hg, hgv⟩ := aeF (M t) hm
    obtain ⟨g', hg', cFh⟩ := aeF (M t).symm hm.symm
    refine ⟨⟨g, hg, fun z => (hgv z).trans (congrArg Subtype.val (hQ t z)).symm⟩,
      g', hg', ?_⟩
    intro z
    change g' z = (C ((M t).symm (C.symm (C z))) : X)
    rw [C.symm_apply_apply]
    exact cFh z
end PoincareMT.aY.br8
end
section
open Set Geometry Topology unitInterval
namespace PoincareMT.aY.br8
theorem ruO
    {E : Type*} [Qa E] [Qc ℝ E]
    {S : Set E} (H : I → S ≃ₜ S) (f : (ℝ × E) → E)
    (hf : fF f (Icc (0 : ℝ) 1 ×ˢ S))
    (hvalue : ∀ t : I, ∀ x : S, f ((t : ℝ), x) = (H t x : E)) :
    Qg (fun z : I × S => H z.1 z.2) := by
  apply IsEmbedding.subtypeVal.continuous_iff.mpr
  have h := hf.continuousOn.domRestrict.comp
    (Homeomorph.Set.prod (Icc (0 : ℝ) 1) S).symm.continuous
  exact h.congr (fun z => hvalue z.1 z.2)
end PoincareMT.aY.br8
namespace Set
theorem c8.acdf
    {V E : Type*}
    [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {S Q : Set E} (hs : c8 V S Q)
    (e : S ≃ₜ S) (he : e.f8)
    (hfix : ∀ x : S, (x : E) ∈ Q → e x = x) :
    ∃ (H : I → S ≃ₜ S) (F Fi : (ℝ × E) → E),
      H 0 = Homeomorph.refl S ∧ H 1 = e ∧
      (∀ t : I, ∀ x : S, (x : E) ∈ Q → H t x = x) ∧
      Qg (fun z : I × S => H z.1 z.2) ∧
      Qg (fun z : I × S => (H z.1).symm z.2) ∧
      fF F (Icc (0 : ℝ) 1 ×ˢ S) ∧
      fF Fi (Icc (0 : ℝ) 1 ×ˢ S) ∧
      (∀ t : I, ∀ x : S, F ((t : ℝ), x) = (H t x : E)) ∧
      (∀ t : I, ∀ x : S, Fi ((t : ℝ), x) = ((H t).symm x : E)) := by
  let n := Module.finrank ℝ V
  have hn : 0 < n := Module.finrank_pos
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let c : V ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  obtain ⟨q, hq, hqb⟩ := hs.aXz c
  let C := Metric.closedBall (0 : Fin n → ℝ) 1
  let ec : C ≃ₜ C := q.symm.trans (e.trans q)
  have hec : ec.f8 := hq.symm.trans (he.trans hq)
  have ncn (x : C) (hx : (x : Fin n → ℝ) ∈ frontier C) : ec x = x := by
    change q (e (q.symm x)) = x
    have hbd : (q.symm x : E) ∈ Q := (hqb (q.symm x)).mpr (by
      simpa only [q.apply_symm_apply] using hx)
    rw [hfix _ hbd, q.apply_symm_apply]
  obtain ⟨J, f, fi, hzero, hone, nT, hf, hfi, hfv, nco⟩ :=
    hec.ruP ncn
      bwR gYE gb5
  let H : I → S ≃ₜ S := fun t => q.trans ((J t).trans q.symm)
  obtain ⟨F, hF, hFv⟩ := PoincareMT.aY.br8.i1z
    q.symm hq.symm J f hf hfv
  obtain ⟨Fi, hFi, b3O⟩ := PoincareMT.aY.br8.i1z
    q.symm hq.symm (fun t => (J t).symm) fi hfi nco
  have hval (t : I) (x : S) : F ((t : ℝ), x) = (H t x : E) := hFv t x
  have dtV (t : I) (x : S) : Fi ((t : ℝ), x) = ((H t).symm x : E) := b3O t x
  refine ⟨H, F, Fi, ?_, ?_, ?_,
    PoincareMT.aY.br8.ruO H F hF hval,
    PoincareMT.aY.br8.ruO
      (fun t => (H t).symm) Fi hFi dtV, hF, hFi, hval, dtV⟩
  · apply Homeomorph.ext
    intro x
    change q.symm (J 0 (q x)) = x
    rw [hzero]
    exact q.symm_apply_apply x
  · apply Homeomorph.ext
    intro x
    change q.symm (J 1 (q x)) = e x
    rw [hone]
    change q.symm (q (e (q.symm (q x)))) = e x
    rw [q.symm_apply_apply, q.symm_apply_apply]
  · intro t x hx
    change q.symm (J t (q x)) = x
    rw [nT t (q x) ((hqb x).mp hx), q.symm_apply_apply]
end Set
end
section
open Set Topology
namespace Geometry
variable {E F : Type*}
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
  {f : E → F} {U : Set E}
theorem k7.nb2
    (hf : k7 f U)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (hinj : InjOn f U) :
    IsOpen (f '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨K, hK, hxK, hKU, hfK⟩ := hf x hx
  have hfinite : fF f K.space := ⟨K, hK, rfl, hfK⟩
  exact Filter.mem_of_superset
    (mem_interior_iff_mem_nhds.mp (hfinite.ciM hdim (hinj.mono hKU) hxK))
    (image_mono hKU)
set_option backward.isDefEq.respectTransparency false in
theorem k7.acb8
    (hf : k7 f U)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (hinj : InjOn f U) :
    IsOpenEmbedding (U.domRestrict f) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap hf.continuousOn.domRestrict
    (injOn_iff_injective.mp hinj)
  intro V hV
  have hW : IsOpen ((Subtype.val : U → E) '' V) := hf.isOpen.isOpenMap_subtype_val V hV
  have hWU : (Subtype.val : U → E) '' V ⊆ U := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have h := (hf.mono hW hWU).nb2 hdim (hinj.mono hWU)
  simpa only [image_image, Function.comp_def, Set.domRestrict] using h
theorem k7.rsR
    (hf : k7 f U)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hinj : IsLocallyInjective (U.domRestrict f)) :
    IsLocalHomeomorphOn f U := by
  apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict U).mpr
  intro x hx
  obtain ⟨V, hV, hxV, iRJ⟩ := hinj ⟨x, hx⟩
  let W := (Subtype.val : U → E) '' V
  have hW : IsOpen W := hf.isOpen.isOpenMap_subtype_val V hV
  have hWU : W ⊆ U := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  have hfW : InjOn f W := by
    rintro y ⟨y', hy, rfl⟩ z ⟨z', hz, rfl⟩ heq
    exact congrArg Subtype.val (iRJ hy hz heq)
  exact ⟨W, hW.mem_nhds ⟨⟨x, hx⟩, hxV, rfl⟩,
    (hf.mono hW hWU).acb8 hdim hfW⟩
end Geometry
end
section
open Set
namespace Geometry
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
  [FiniteDimensional ℝ F]
theorem fF.e1V
    {f : E → F} {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    (hf : fF f K.space)
    (hK : K.faces.Finite) (hL : L.faces.Finite)
    (e1U : ∀ s ∈ K.faces, s.card ≤ 3) (dw5 : ∀ s ∈ L.faces, s.card ≤ 3)
    (hinj : InjOn f K.space) (himage : f '' K.space = L.space) :
    K.aiu = L.aiu := by
  classical
  obtain ⟨J, hJ, hJs, hfJ⟩ := hf
  let : Finite J.faces := hJ.to_subtype
  have hcover : ∀ x ∈ K.space, ∃ s : J.faces,
      x ∈ convexHull ℝ (s.val : Set E) := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp (hJs.symm ▸ hx)
    exact ⟨⟨s, hs⟩, hxs⟩
  obtain ⟨R, hR, hRK, rui, href⟩ := K.i1t
    hK (N := 2) e1U ((↑) : J.faces → Finset E) (fun s => J.indep s.property) hcover
  have hfR : R.n9 f := hfJ.cVI (by
    intro s hs
    obtain ⟨t, ht⟩ := href s hs
    exact ⟨t.val, t.property, ht⟩)
  have a2j : InjOn f R.space := hRK.aaN ▸ hinj
  let Q := hfR.afc a2j
  have hQ : Q.faces.Finite := hfR.apx a2j hR
  have acbI : ∀ s ∈ Q.faces, s.card ≤ 3 := by
    intro s hs
    rw [show Q.faces = _ from hfR.aq0 a2j] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact Finset.card_image_le.trans (rui t ht)
  have hQs : Q.space = L.space := by
    rw [show Q.space = _ from hfR.akX a2j, hRK.aaN, himage]
  exact (K.gS9 R hK hR e1U rui hRK.aaN.symm).trans
    ((hfR.f9E a2j).symm.trans
      (Q.gS9 L hQ hL acbI dw5 hQs))
end Geometry
end
section
open Set Geometry
namespace PoincareMT.aY.Smoothing
variable {E : Type*} [Qa E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Qj E]
theorem abSS (K : SimplicialComplex ℝ E)
    (hK : AffineIndependent ℝ ((↑) : K.vertices → E)) (hfinite : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
    (alO : ∀ t ∈ K.faces, t.card = 2 → IsConnected (K.aaQ t).space)
    (b3D : ∀ t ∈ K.faces, t.card = 3 → (K.aaQ t).vertices.ncard = 2)
    (aeu : ∀ s ∈ K.faces, s.card = 1 →
      Nonempty (c5T 3 (K.ags s).space)) :
    ∃ U : Set E, IsOpen U ∧ K.space ⊆ U ∧
      ∃ P : E → aLx E, aLx.a9G P U ∧
        (∀ x ∈ U, Module.finrank ℝ (P x).subspace + 3 = Module.finrank ℝ E) ∧
        ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E),
          (P x).subspace.aHD (K.ags s).space := by
  have hbound : ∀ s ∈ K.faces, s.card ≤ 4 := by
    intro s hs
    obtain ⟨t, _, hst, hcard⟩ := hpure s hs
    exact hcard ▸ Finset.card_le_card hst
  exact K.abST hfinite 3 hpure aeu
    (fun _ hs hpos => abSU K hK hfinite hbound
      alO b3D hs hpos)
theorem abSV (K : SimplicialComplex ℝ E)
    (hK : AffineIndependent ℝ ((↑) : K.vertices → E)) (hfinite : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
    (alO : ∀ t ∈ K.faces, t.card = 2 → IsConnected (K.aaQ t).space)
    (b3D : ∀ t ∈ K.faces, t.card = 3 → (K.aaQ t).vertices.ncard = 2)
    (gcB : ∀ p : E, {p} ∈ K.faces →
      ∃ f : E → Qe ℝ (Fin 3),
        (K.ags {p}).n9 f ∧
        InjOn f (K.ags {p}).space ∧
        (interior (f '' (K.ags {p}).space)).Nonempty) :
    ∃ U : Set E, IsOpen U ∧ K.space ⊆ U ∧
      ∃ P : E → aLx E, aLx.a9G P U ∧
        (∀ x ∈ U, Module.finrank ℝ (P x).subspace + 3 = Module.finrank ℝ E) ∧
        ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E),
          (P x).subspace.aHD (K.ags s).space := by
  apply abSS K hK hfinite hpure alO b3D
  intro s hs hcard
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard
  obtain ⟨f, hf, hinj, kL⟩ := gcB p hs
  simpa using K.abSW hK hs f hf hinj kL
end PoincareMT.aY.Smoothing
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
  [FiniteDimensional ℝ F]
theorem abQT (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {s : Set E} (hs : Qf s) (hcv : Convex ℝ s)
    (hs0 : (0 : E) ∈ interior s) (oD : K.space = s)
    (L : E →ₗ[ℝ] ℝ) (hL : L ≠ 0)
    (hne : (interior s ∩ {x | L x = 1}).Nonempty)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1) :
    c8 F (frontier s ∩ {x | 1 ≤ L x}) (frontier s ∩ {x | L x = 1}) := by
  obtain ⟨H, hH, _, hHb⟩ :=
    K.abQU hK hs hcv hs0 oD L
  have hcopy := hH.symm
  obtain ⟨_, ⟨J, hJ, a1w, _⟩, _⟩ := hcopy
  let A : E →ᵃ[ℝ] ℝ := L.toAffineMap - AffineMap.const ℝ E 1
  have hA : A.linear ≠ 0 := by simpa [A] using hL
  obtain ⟨a, r, hleft, hright, ha⟩ := A.ccX (F := F) hA hdim
  have hr : LeftInvOn a r {x | L x = 1} := by
    intro x hx
    apply hright
    exact sub_eq_zero.mpr hx
  have hai (y : F) : L (a y) = 1 := sub_eq_zero.mp (ha y)
  have hT := hs.rmv hcv L a r hleft hr hai hne J hJ a1w
  have hq : frontier s ∩ {x | L x = 1} ⊆ frontier s ∩ {x | 1 ≤ L x} :=
    fun x hx => ⟨hx.1, hx.2.ge⟩
  apply hT.bnm hq H hH
  intro x
  simpa only [mem_inter_iff, mem_ofPred_eq, x.property.1, true_and,
    (H x).property.2, and_true] using hHb x
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) (1 / 8)
local notation "S" => sphere (0 : V3) 1
local notation "C" => (S ×ˢ I)
local notation "T" => (norm : V3 → ℝ) ⁻¹' Icc (7 / 8) 1
noncomputable def cjm (p : V3 × ℝ) : V3 :=
  fun i => wZ.coordinate 2 (p.1 i + 1) p.2 - 1
private theorem gXe {t : ℝ} (ht : t ∈ I) : 4 * |t| < 2 := by
  rw [abs_of_nonneg ht.1]
  linarith [ht.2]
private theorem rje (x : V3) : ∃ i, |x i| = ‖x‖ := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image
    (fun j : Fin 3 => |x j|) Finset.univ_nonempty
  refine ⟨i, le_antisymm (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i) ?_⟩
  apply (pi_norm_le_iff_of_nonempty x).mpr
  intro j
  simpa only [Real.norm_eq_abs] using hi j (Finset.mem_univ j)
private theorem abIg {u t : ℝ} (hu : |u| ≤ 1) (ht : t ∈ I) :
    |wZ.coordinate 2 (u + 1) t - 1| ≤ 1 - t := by
  have hu' : u + 1 ∈ Icc (0 : ℝ) 2 := by
    constructor <;> linarith [(abs_le.mp hu).1, (abs_le.mp hu).2]
  have hmem : wZ.coordinate 2 (u + 1) t ∈ Icc t (2 - t) := by
    rw [← wZ.fxE (gXe ht)]
    exact mem_image_of_mem _ hu'
  exact abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
private theorem abIh {u t : ℝ} (hu : |u| = 1) (ht : t ∈ I) :
    |wZ.coordinate 2 (u + 1) t - 1| = 1 - t := by
  have he := wZ.bHg (gXe ht)
  rcases (abs_eq (show (0 : ℝ) ≤ 1 by norm_num)).mp hu with hu | hu
  · rw [hu]
    rw [show (1 : ℝ) + 1 = 2 by norm_num]
    rw [he.2, abs_of_nonneg (by linarith [ht.2])]
    ring
  · rw [hu]
    rw [neg_add_cancel]
    rw [he.1, abs_of_nonpos (by linarith [ht.2])]
    ring
private theorem knB {p : V3 × ℝ} (hp : p ∈ C) :
    ‖cjm p‖ = 1 - p.2 := by
  have hnorm : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp hp.1
  have j4 : ‖cjm p‖ ≤ 1 - p.2 := by
    apply (pi_norm_le_iff_of_nonempty _).mpr
    intro i
    change |wZ.coordinate 2 (p.1 i + 1) p.2 - 1| ≤ 1 - p.2
    apply abIg _ hp.2
    simpa only [Real.norm_eq_abs, hnorm] using norm_le_pi_norm p.1 i
  obtain ⟨i, hi⟩ := rje p.1
  have u6 := abIh (hi.trans hnorm) hp.2
  have hle := norm_le_pi_norm (cjm p) i
  change |wZ.coordinate 2 (p.1 i + 1) p.2 - 1| ≤ _ at hle
  exact le_antisymm j4 (u6 ▸ hle)
private theorem abIi : InjOn cjm C := by
  intro p hp q hq hpq
  have ht : p.2 = q.2 := by
    have hnorm := congrArg norm hpq
    rw [knB hp, knB hq] at hnorm
    linarith
  apply Prod.ext _ ht
  funext i
  have d3Y : |p.1 i| ≤ 1 := by
    simpa only [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp hp.1]
      using norm_le_pi_norm p.1 i
  have bj8 : |q.1 i| ≤ 1 := by
    simpa only [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp hq.1]
      using norm_le_pi_norm q.1 i
  have hpi : p.1 i + 1 ∈ Icc (0 : ℝ) 2 := by
    constructor <;> linarith [(abs_le.mp d3Y).1, (abs_le.mp d3Y).2]
  have hqi : q.1 i + 1 ∈ Icc (0 : ℝ) 2 := by
    constructor <;> linarith [(abs_le.mp bj8).1, (abs_le.mp bj8).2]
  have jU := congrFun hpq i
  change wZ.coordinate 2 (p.1 i + 1) p.2 - 1 =
    wZ.coordinate 2 (q.1 i + 1) q.2 - 1 at jU
  rw [← ht] at jU
  have heq := (wZ.gcb (gXe hp.2)).injOn
    hpi hqi (by linarith)
  linarith
private theorem abIj : cjm '' C = T := by
  classical
  apply Subset.antisymm
  · rintro x ⟨p, hp, rfl⟩
    change ‖cjm p‖ ∈ Icc (7 / 8 : ℝ) 1
    rw [knB hp]
    constructor <;> linarith [hp.2.1, hp.2.2]
  · intro x hx
    let t := 1 - ‖x‖
    have ht : t ∈ I := ⟨by dsimp [t]; linarith [hx.2],
      by dsimp [t]; linarith [hx.1]⟩
    have hex : ∀ i : Fin 3, ∃ u ∈ Icc (0 : ℝ) 2,
        wZ.coordinate 2 u t = x i + 1 := by
      intro i
      have hbound : |x i| ≤ ‖x‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
      have hxi : x i + 1 ∈ Icc t (2 - t) := by
        constructor <;> dsimp [t] <;>
          linarith [(abs_le.mp hbound).1, (abs_le.mp hbound).2]
      rw [← wZ.fxE (gXe ht)] at hxi
      exact hxi
    choose u hu he using hex
    let s : V3 := fun i => u i - 1
    have hsu : ‖s‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonempty _).mpr
      intro i
      change |u i - 1| ≤ 1
      exact abs_le.mpr ⟨by linarith [(hu i).1], by linarith [(hu i).2]⟩
    have hmap : cjm (s, t) = x := by
      funext i
      change wZ.coordinate 2 (u i - 1 + 1) t - 1 = x i
      rw [sub_add_cancel, he i]
      ring
    obtain ⟨i, hi⟩ := rje x
    have aaW : ‖s‖ = 1 := by
      have hxi : x i = -‖x‖ ∨ x i = ‖x‖ :=
        ((abs_eq (norm_nonneg x)).mp hi).symm
      have j6 := wZ.bHg (gXe ht)
      have hstrict := (wZ.gcb (gXe ht)).injOn
      have hui : u i = 0 ∨ u i = 2 := by
        rcases hxi with hxi | hxi
        · left
          apply hstrict (hu i) (by norm_num)
          change wZ.coordinate 2 (u i) t = wZ.coordinate 2 0 t
          rw [he i, j6.1, hxi]
          dsimp [t]
          ring
        · right
          apply hstrict (hu i) (by norm_num)
          change wZ.coordinate 2 (u i) t = wZ.coordinate 2 2 t
          rw [he i, j6.2, hxi]
          dsimp [t]
          ring
      have hsi : |s i| = 1 := by rcases hui with hui | hui <;> norm_num [s, hui]
      have hle : |s i| ≤ ‖s‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm s i
      exact le_antisymm hsu (hsi ▸ hle)
    exact ⟨(s, t), ⟨mem_sphere_zero_iff_norm.mpr aaW, ht⟩, hmap⟩
private theorem rjf (K : SimplicialComplex ℝ (V3 × ℝ))
    (hK : K.faces.Finite) : fF cjm K.space := by
  apply fF.f6J K hK
  intro i
  let a : (V3 × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ V3 ℝ)
  let s : (V3 × ℝ) →ᴬ[ℝ] ℝ :=
    a.toContinuousAffineMap + ContinuousAffineMap.const ℝ (V3 × ℝ) 1
  let t : (V3 × ℝ) →ᴬ[ℝ] ℝ := (ContinuousLinearMap.snd ℝ V3 ℝ).toContinuousAffineMap
  let c : (V3 × ℝ) →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ (V3 × ℝ) 2 - s
  have hs := (K.wY s).afb hK
  have h₁ := wZ.knC K hK s t
  have h₂ := wZ.knC K hK c t
  have hone := (K.wY
    (ContinuousAffineMap.const ℝ (V3 × ℝ) (1 : ℝ))).afb hK
  convert ((hs.add h₁).sub h₂).sub hone using 1
  rfl
theorem abIk :
    k7 cjm univ := by
  intro x _
  obtain ⟨K, hK, hxK, hKU⟩ :=
    SimplicialComplex.a3s isCompact_singleton
      isOpen_univ (singleton_subset_iff.mpr (mem_univ x))
  obtain ⟨J, hJ, hJs, hmap⟩ := rjf K hK
  exact ⟨J, hJ, hJs.symm ▸ hxK (mem_singleton x), hJs.subset.trans hKU, hmap⟩
theorem f6l :
    ∃ e : C ≃ₜ T, e.f8 ∧
      (∀ p : C, (e p : V3) = cjm p) ∧
      (∀ p : C, ‖(e p : V3)‖ = 1 - (p : V3 × ℝ).2) ∧
      ∀ p : C, (p : V3 × ℝ).2 = 0 → (e p : V3) = (p : V3 × ℝ).1 := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨B, hB, hBs, _⟩, _⟩, _⟩ :=
    (arl : c8 V3 (closedBall (0 : V3) 1) S)
  let K := B.aVZ (closedBall (0 : V3) 1)
  have hK : K.faces.Finite := B.a8i _ hB
  have hKs : K.space = S := by
    rw [B.a8j isClosed_closedBall (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hBs,
      frontier_closedBall _ one_ne_zero]
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJs, _⟩, _⟩, _⟩ :=
    aa2 (show (0 : ℝ) < 1 / 8 by norm_num)
  obtain ⟨L, hL, hLs, _⟩ := K.bwJ J hK hJ
  have hLC : L.space = C := by simpa only [hKs, hJs] using hLs
  have hPL : fF cjm C := by
    rw [← hLC]
    exact rjf L hL
  obtain ⟨e, he, hval⟩ := hPL.akI abIi
  let f := e.trans (Homeomorph.setCongr abIj)
  have aeh (p : C) : (f p : V3) = cjm p := hval p
  refine ⟨f, ⟨cjm, hPL, aeh⟩, aeh,
    fun p => ?_, ?_⟩
  · rw [aeh]
    exact knB p.property
  · intro p ht
    rw [aeh]
    funext i
    change wZ.coordinate 2 ((p : V3 × ℝ).1 i + 1)
      (p : V3 × ℝ).2 - 1 = (p : V3 × ℝ).1 i
    rw [ht]
    have hb : |(p : V3 × ℝ).1 i| ≤ 1 := by
      simpa only [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp p.property.1]
        using norm_le_pi_norm (p : V3 × ℝ).1 i
    rw [wZ.rjg (by simp; linarith [(abs_le.mp hb).1])
      (by simp; linarith [(abs_le.mp hb).2])]
    ring
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {L : Submodule ℤ (κ → ℝ)} [Qh L]
  {E α β γ : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
local notation "V" => ((ι ⊕ κ) → ℝ)
local notation "J" => Finset.univ.map (Function.Embedding.inl : ι ↪ ι ⊕ κ)
local notation "D" => ap1 J
local notation "R" => p7 ι κ L
local notation "W" => lY ι κ L
theorem abSG
    (e : α → Qb W (Fin 3 → ℝ))
    (e' : γ → Qb W (Fin 3 → ℝ))
    (d : β → Qb W (Fin 3 → ℝ))
    (hd : aex ι κ L d)
    (N : Set R) (aro : aIT e e' (ContinuousMap.id R) N)
    (g : abh ι κ L ≃ₜ abh ι κ L)
    (hg : bbz e' d (bjS ι κ L g))
    (G : D ≃ₜ D)
    (hG : ∀ y, ((bgs ι κ (G y)).1,
        QuotientAddGroup.mk (bgs ι κ (G y)).2) =
      g ((bgs ι κ y).1,
        QuotientAddGroup.mk (bgs ι κ y).2))
    (p : Qb V V) (hps : p.source = univ)
    (hp : k7 p p.source)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (param : E → D) (u7 : Qk param K.space)
    (e4F : e5 e
      (fun x => (dhL ι κ L (param x) : W)) K.space)
    (m7o : MapsTo (fun x => dhL ι κ L (param x)) K.space N) :
    fF (fun x => p (G (param x))) K.space := by
  let q : E → R := fun x => dhL ι κ L (param x)
  have hq : Qk q K.space :=
    Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr e4F.continuousOn
  have hprime : e5 e' (fun x => (q x : W)) K.space :=
    aro.duM K hK q hq e4F m7o
  let r := bjS ι κ L g
  have aPF : e5 d (fun x => (r (q x) : W)) K.space :=
    hg.1.duM K hK q hq hprime (mapsTo_univ _ _)
  have hquot (y : D) : r (dhL ι κ L y) =
      dhL ι κ L (G y) := by
    apply (aoO ι κ L).injective
    exact (hG y).symm
  let c := (ContinuousLinearEquiv.sumPiEquivProdPi ℝ ι κ
    (fun _ => ℝ)).toContinuousAffineEquiv
  have hcont : Qk (fun x => c (G (param x))) K.space :=
    (c.continuous.comp (continuous_subtype_val.comp G.continuous)).comp_continuousOn u7
  have ad7 : fF (fun x => c (G (param x))) K.space := by
    apply hd.a4T K hK (fun x => (r (q x) : W))
      aPF (fun x => c (G (param x))) hcont
    intro x _
    rw [show r (q x) = dhL ι κ L (G (param x)) from hquot (param x)]
    rfl
  have hlift : fF (fun x => (G (param x) : V)) K.space :=
    (ad7.postcomp c.symm.toContinuousAffineMap).congr (by
      intro x _
      exact c.symm_apply_apply (G (param x)))
  exact hp.afH hlift (by
    intro x _
    rw [hps]
    exact mem_univ _)
end PoincareMT.aY
end
section
open Set Geometry alF
namespace PoincareMT.aY.afP
local notation "V" => ((ℝ × ℝ) × ℝ)
theorem abGo {E : Type*}
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (H : Qb E V)
    (hH : k7 H.symm H.target)
    (hS : ∀ x ∈ H.source, x ∈ S ↔ (H x).2 = 0)
    {p : E} (hp : p ∈ S) (hpH : p ∈ H.source) :
    ∃ d q : Set E, c8 (ℝ × ℝ) d q ∧ d ⊆ S ∧ p ∈ d \ q ∧
      IsOpen ((Subtype.val : S → E) ⁻¹' (d \ q)) := by
  let u : ℝ × ℝ := (H p).1
  let a : (ℝ × ℝ) →ᴬ[ℝ] V :=
    ((ContinuousAffineEquiv.constVAdd ℝ (ℝ × ℝ) u).toContinuousAffineMap).prod
      (ContinuousAffineMap.const ℝ (ℝ × ℝ) (0 : ℝ))
  have ha (x : ℝ × ℝ) : a x = (u + x, 0) := rfl
  have adH : (H p).2 = 0 := (hS p hpH).mp hp
  have ha0 : a 0 = H p := by
    rw [ha, add_zero]
    exact Prod.ext rfl adH.symm
  have hzero : (0 : ℝ × ℝ) ∈ a ⁻¹' H.target := by
    change a 0 ∈ H.target
    rw [ha0]
    exact H.map_source hpH
  obtain ⟨ε, hε, b4e⟩ := Metric.isOpen_iff.mp
    (H.open_target.preimage a.continuous) 0 hzero
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hbase := b22 hr
  have fxx : base r = Metric.closedBall (0 : ℝ × ℝ) r := by
    ext x
    simp only [base, mem_prod, mem_Icc, Metric.mem_closedBall, dist_zero_right,
      Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
  have haT : MapsTo a (base r) H.target := by
    intro x hx
    apply b4e
    rw [fxx] at hx
    exact Metric.closedBall_subset_ball (half_lt_self hε) hx
  have hcopy := hbase
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hcopy
  have a3w : fF a (base r) :=
    ⟨K, hK, hKs, K.wY a⟩
  let f : (ℝ × ℝ) → E := H.symm ∘ a
  have asx : fF f (base r) :=
    hH.afH a3w haT
  have hfi : InjOn f (base r) := by
    intro x hx y hy hxy
    have haxy := congrArg H hxy
    change H (H.symm (a x)) = H (H.symm (a y)) at haxy
    rw [H.right_inv (haT hx), H.right_inv (haT hy), ha, ha] at haxy
    exact add_left_cancel (congrArg Prod.fst haxy)
  have hfs (x : ℝ × ℝ) (hx : x ∈ base r) : f x ∈ H.source :=
    H.map_target (haT hx)
  have hfS (x : ℝ × ℝ) (hx : x ∈ base r) : f x ∈ S := by
    apply (hS _ (hfs x hx)).mpr
    change (H (H.symm (a x))).2 = 0
    rw [H.right_inv (haT hx), ha]
  have hfr : frontier (base r) = bgk r :=
    hbase.aGR rfl
  have hint : base r \ bgk r = interior (base r) := by
    rw [← hfr, frontier, hbase.isCompact.isClosed.closure_eq]
    ext x
    simp only [mem_sdiff]
    have hx : x ∈ interior (base r) → x ∈ base r := fun h => interior_subset h
    tauto
  have himage : f '' base r \ f '' bgk r = f '' interior (base r) := by
    rw [← hfi.image_sdiff_subset hbase.1, hint]
  have m3i : (0 : ℝ × ℝ) ∈ interior (base r) := by
    rw [fxx]
    exact Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr)
  have hfp : f 0 = p := by
    change H.symm (a 0) = p
    rw [ha0, H.left_inv hpH]
  refine ⟨f '' base r, f '' bgk r, hbase.image asx hfi, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hfS x hx
  · rw [himage]
    exact ⟨0, m3i, hfp⟩
  · let b : E → (ℝ × ℝ) := fun x => (H x).1 - u
    let U : Set E := H.source ∩ b ⁻¹' interior (base r)
    have csB : Qk b H.source :=
      (continuous_fst.comp_continuousOn H.continuousOn).sub continuousOn_const
    have hU : IsOpen U := csB.isOpen_inter_preimage H.open_source isOpen_interior
    have heq : (Subtype.val : S → E) ⁻¹' (f '' interior (base r)) =
        (Subtype.val : S → E) ⁻¹' U := by
      ext x
      constructor
      · rintro ⟨y, hy, hxy⟩
        have hyb := interior_subset hy
        have hxval : (x : E) = f y := hxy.symm
        change (x : E) ∈ U
        rw [hxval]
        refine ⟨hfs y hyb, ?_⟩
        change (H (H.symm (a y))).1 - u ∈ interior (base r)
        rw [H.right_inv (haT hyb), ha]
        simpa only [add_sub_cancel_left] using hy
      · rintro ⟨hxH, hxb⟩
        refine ⟨b x, hxb, ?_⟩
        change H.symm (a (b x)) = (x : E)
        have hax : a (b x) = H x := by
          rw [ha]
          apply Prod.ext
          · change u + ((H x).1 - u) = (H x).1
            abel
          · exact ((hS x hxH).mp x.property).symm
        rw [hax, H.left_inv hxH]
    rw [himage, heq]
    exact hU.preimage continuous_subtype_val
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => (V2 × ℝ)
local notation "Cube" => closedBall (0 : V2) 1
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qj E]
  {R D : Set E} {b : Cube ≃ₜ D}
private theorem riu {X : Type*}
    [Qa X] [Qc ℝ X] [FiniteDimensional ℝ X]
    {S U : Set X} (hspan : affineSpan ℝ S = ⊤) (hU : IsOpen U)
    {x : X} (hxS : x ∈ convexHull ℝ S) (hxU : x ∈ U) :
    (interior (convexHull ℝ S) ∩ U).Nonempty := by
  have hne : (interior (convexHull ℝ S)).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hspan
  have an3 : x ∈ closure (interior (convexHull ℝ S)) := by
    rw [(convex_convexHull ℝ S).closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure hxS
  obtain ⟨y, hyU, hyS⟩ := mem_closure_iff.mp an3 U hU hxU
  exact ⟨y, hyS, hyU⟩
omit [FiniteDimensional ℝ E] in
private theorem abFW
    (T : aqk R D b)
    {s : Finset E} (hs : s ∈ T.disk.faces) (hcard : s.card = 3)
    (P : V2 →ᴬ[ℝ] E)
    (hP : ∀ x ∈ convexHull ℝ (s : Set E), P (T.inverse x) = x) :
    affineSpan ℝ (T.inverse '' (s : Set E)) = ⊤ := by
  have hcomp : P.toAffineMap ∘ (T.inverse ∘ ((↑) : s → E)) = ((↑) : s → E) := by
    funext x
    exact hP x (subset_convexHull ℝ _ x.property)
  have hind : AffineIndependent ℝ (T.inverse ∘ ((↑) : s → E)) :=
    AffineIndependent.of_comp P.toAffineMap (by rw [hcomp]; exact T.disk.indep hs)
  have hrange : range (T.inverse ∘ ((↑) : s → E)) = T.inverse '' (s : Set E) := by
    ext x
    simp only [mem_range, mem_image, Function.comp_apply]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, y.property, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  rw [← hrange]
  exact hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [hcard])
omit [FiniteDimensional ℝ E] in
private theorem abFX
    (T : aqk R D b)
    {s : Finset E} (hs : s ∈ T.disk.faces)
    (P : V2 →ᴬ[ℝ] E)
    (hP : ∀ x ∈ convexHull ℝ (s : Set E), P (T.inverse x) = x)
    (F : V2 → E) (hF : ∀ x : Cube, F x = (b x : E)) :
    convexHull ℝ (T.inverse '' (s : Set E)) ⊆ Cube ∧
      ∀ x ∈ convexHull ℝ (T.inverse '' (s : Set E)),
        P x = F x ∧ P x ∈ convexHull ℝ (s : Set E) := by
  have hvalue (y : E) (hy : y ∈ convexHull ℝ (s : Set E)) :
      T.inverse y ∈ Cube ∧ F (T.inverse y) = y := by
    have hyD : y ∈ D := T.beI.subset (T.disk.convexHull_subset_space hs hy)
    have hinv := T.inverse_eq ⟨y, hyD⟩
    constructor
    · rw [hinv]
      exact (b.symm ⟨y, hyD⟩).property
    · rw [hinv, hF (b.symm ⟨y, hyD⟩)]
      exact congrArg Subtype.val (b.apply_symm_apply ⟨y, hyD⟩)
  constructor
  · intro x hx
    rw [← T.bzs.image_convexHull hs] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact (hvalue y hy).1
  · intro x hx
    rw [← T.bzs.image_convexHull hs] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨(hP y hy).trans (hvalue y hy).2.symm, by rwa [hP y hy]⟩
theorem aqk.riv
    (T : aqk R D b) (hb : b.f8)
    (p : T.disk.vertices) (c : E ≃ᴬ[ℝ] V)
    {s t u v : Finset E} (hs : s ∈ T.disk.faces) (ht : t ∈ T.disk.faces)
    (hscard : s.card = 3) (htcard : t.card = 3)
    (hps : (p : E) ∈ s) (hpt : (p : E) ∈ t)
    (hu : u ∈ T.ambient.faces) (hv : v ∈ T.ambient.faces)
    (hucard : u.card = 4) (hvcard : v.card = 4) (hsu : s ⊆ u) (htv : t ⊆ v)
    (P Q : V2 →ᴬ[ℝ] E) (hPi : Function.Injective P) (hQi : Function.Injective Q)
    (hP : ∀ x ∈ convexHull ℝ (s : Set E), P (T.inverse x) = x)
    (hQ : ∀ x ∈ convexHull ℝ (t : Set E), Q (T.inverse x) = x)
    {w z : E} (hw : w ∈ convexHull ℝ (u : Set E))
    (hz : z ∈ convexHull ℝ (v : Set E)) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      (dhI (c.toAffineEquiv.toAffineMap.comp P.toAffineMap) (c w) *
        dhI (c.toAffineEquiv.toAffineMap.comp Q.toAffineMap) (c z)) * α =
      β * (((T.aB3 p).chart w).2 * ((T.aB3 p).chart z).2) := by
  classical
  let H := (T.aB3 p).chart
  obtain ⟨F, K, N, L, hFb, hK, dXD, hpK, bn8, brP, hKi,
    hN, hNcv, hpN, hL, hLs, iYt, fdv, j0Y, iUB, hLi⟩ :=
    T.abFY hb p c
  obtain ⟨A, B, hA, hAB⟩ :=
    T.m3J p c hs hscard hps hu hucard hsu P hPi hP
  obtain ⟨C, G, hC, hCG⟩ :=
    T.m3J p c ht htcard hpt hv hvcard htv Q hQi hQ
  have riw {r : Finset E} (hr : r ∈ T.ambient.faces)
      (cv7 : r.card = 4) (hpr : (p : E) ∈ r)
      (A0 : V ≃ᵃ[ℝ] V)
      (hA0 : ∀ x ∈ convexHull ℝ (r : Set E), A0 (c x) = bVc (H x)) :
      ∃ U : Set V, IsOpen U ∧ U.Nonempty ∧ U ⊆ K.space ∧
        EqOn A0 (fun x => bVc (H (c.symm x))) U := by
    let S : Set V := c '' (r : Set E)
    have hind := (T.ambient.indep hr).map' c.toAffineEquiv.toAffineMap c.injective
    have hrange : range (c.toAffineEquiv.toAffineMap ∘ ((↑) : r → E)) = S := by
      ext x
      simp only [S, mem_range, mem_image, Function.comp_apply]
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨y, y.property, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hy⟩, rfl⟩
    have hspan : affineSpan ℝ S = ⊤ := by
      rw [← hrange]
      exact hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
        (by simp [Module.finrank_prod, cv7])
    have abFZ : c p ∈ convexHull ℝ S := subset_convexHull ℝ _
      (mem_image_of_mem c hpr)
    have hne := riu hspan isOpen_interior abFZ hpK
    refine ⟨interior (convexHull ℝ S) ∩ interior K.space,
      isOpen_interior.inter isOpen_interior, hne,
      fun x hx => interior_subset hx.2, ?_⟩
    intro x hx
    have hx' : x ∈ c '' convexHull ℝ (r : Set E) := by
      change x ∈ c.toAffineEquiv.toAffineMap '' convexHull ℝ (r : Set E)
      rw [c.toAffineEquiv.toAffineMap.image_convexHull]
      exact interior_subset hx.1
    obtain ⟨y, hy, rfl⟩ := hx'
    simpa only [c.symm_apply_apply] using hA0 y hy
  have rix {r : Finset E} (hr : r ∈ T.disk.faces)
      (cv7 : r.card = 3) (hpr : (p : E) ∈ r)
      (P0 : V2 →ᴬ[ℝ] E)
      (hP0 : ∀ x ∈ convexHull ℝ (r : Set E), P0 (T.inverse x) = x)
      (A0 : V ≃ᵃ[ℝ] V) (B0 : V2 ≃ᵃ[ℝ] V2)
      (hA0 : ∀ x ∈ convexHull ℝ (r : Set E), A0 (c x) = bVc (H x))
      (msI : ∀ x : V2, A0 (c (P0 x)) = (B0 x, 0)) :
      ∃ U : Set V2, IsOpen U ∧ U.Nonempty ∧ U ⊆ L.space ∧
        EqOn B0 (fun x => (bVc (H (F x))).1) U := by
    let S : Set V2 := T.inverse '' (r : Set E)
    have hspan := abFW T hr cv7 P0 hP0
    have hpS : T.inverse p ∈ convexHull ℝ S := subset_convexHull ℝ _
      (mem_image_of_mem T.inverse hpr)
    have hne := riu hspan isOpen_interior hpS hpN
    obtain ⟨abF0, hval⟩ := abFX T hr P0 hP0 F hFb
    refine ⟨interior (convexHull ℝ S) ∩ interior N.space,
      isOpen_interior.inter isOpen_interior, hne, ?_, ?_⟩
    · intro x hx
      rw [hLs]
      exact ⟨interior_subset hx.2, abF0 (interior_subset hx.1)⟩
    · intro x hx
      have hvalue := hval x (interior_subset hx.1)
      calc
        B0 x = (A0 (c (P0 x))).1 := (congrArg Prod.fst (msI x)).symm
        _ = (bVc (H (P0 x))).1 := congrArg Prod.fst (hA0 _ hvalue.2)
        _ = (bVc (H (F x))).1 := by rw [hvalue.1]
  obtain ⟨UA, hUA, abF1, hUAK, iYu⟩ := riw hu hucard (hsu hps) A hA
  obtain ⟨UC, hUC, abF3, hUCK, abF5⟩ := riw hv hvcard (htv hpt) C hC
  obtain ⟨UB, hUB, abF6, hUBL, abF8⟩ := rix hs hscard hps P hP A B
    (fun x hx => hA x (convexHull_mono hsu hx)) hAB
  obtain ⟨UG, hUG, abF9, hUGL, kni⟩ := rix ht htcard hpt Q hQ C G
    (fun x hx => hC x (convexHull_mono htv hx)) hCG
  have kmA := rig K hK
    (by simp [Module.finrank_prod]) dXD ⟨c p, hpK⟩ brP hKi
    hUA abF1 hUAK hUC abF3 hUCK A C iYu abF5
  have dcg := rig L hL
    (by simp) iYt fdv iUB hLi
    hUB abF6 hUBL hUG abF9 hUGL B G abF8 kni
  have h1 := rii
    (c.toAffineEquiv.toAffineMap.comp P.toAffineMap)
    A B hAB (c w)
  have h2 := rii
    (c.toAffineEquiv.toAffineMap.comp Q.toAffineMap)
    C G hCG (c z)
  refine ⟨_, _, kmA, dcg, ?_⟩
  calc
    _ = (dhI (c.toAffineEquiv.toAffineMap.comp P.toAffineMap) (c w) *
        LinearMap.det (A.linear : V →ₗ[ℝ] V)) *
      (dhI (c.toAffineEquiv.toAffineMap.comp Q.toAffineMap) (c z) *
        LinearMap.det (C.linear : V →ₗ[ℝ] V)) := by ring
    _ = (LinearMap.det (B.linear : V2 →ₗ[ℝ] V2) *
        LinearMap.det (G.linear : V2 →ₗ[ℝ] V2)) * ((A (c w)).2 * (C (c z)).2) := by
      rw [h1, h2]
      ring
    _ = _ := by rw [hA w hw, hC z hz]; rfl
theorem aqk.abGb
    (T : aqk R D b) (hb : b.f8)
    (p : T.disk.vertices) (c : E ≃ᴬ[ℝ] V)
    {s t u v : Finset E} (hs : s ∈ T.disk.faces) (ht : t ∈ T.disk.faces)
    (hscard : s.card = 3) (htcard : t.card = 3)
    (hps : (p : E) ∈ s) (hpt : (p : E) ∈ t)
    (hu : u ∈ T.ambient.faces) (hv : v ∈ T.ambient.faces)
    (hucard : u.card = 4) (hvcard : v.card = 4) (hsu : s ⊆ u) (htv : t ⊆ v)
    (P Q : V2 →ᴬ[ℝ] E) (hPi : Function.Injective P) (hQi : Function.Injective Q)
    (hP : ∀ x ∈ convexHull ℝ (s : Set E), P (T.inverse x) = x)
    (hQ : ∀ x ∈ convexHull ℝ (t : Set E), Q (T.inverse x) = x)
    {w z : E} (hw : w ∈ convexHull ℝ (u : Set E))
    (hz : z ∈ convexHull ℝ (v : Set E))
    (kH : 0 < ((T.aB3 p).chart w).2 * ((T.aB3 p).chart z).2) :
    0 < dhI (c.toAffineEquiv.toAffineMap.comp P.toAffineMap) (c w) *
      dhI (c.toAffineEquiv.toAffineMap.comp Q.toAffineMap) (c z) := by
  obtain ⟨α, β, hα, hβ, he⟩ := T.riv hb p c
    hs ht hscard htcard hps hpt hu hv hucard hvcard hsu htv P Q hPi hQi hP hQ hw hz
  apply (mul_pos_iff_of_pos_right hα).mp
  rw [he]
  exact mul_pos hβ kH
end PoincareMT.aY.afP
end
section
open Set Geometry
namespace PoincareMT.aY.a3B
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
  [FiniteDimensional ℝ F] {n : ℕ}
theorem abE3
    (P : Polygon E (n + 3)) (hP : P.vH)
    (bOZ : Function.Injective P) (hdim : Module.finrank ℝ F = 2)
    {f : E × ℝ → F} {r R : ℝ} (hR : 0 < R) (hRr : R < r)
    (hf : fF f (P.boundary ℝ ×ˢ Icc (-r) r))
    (hinj : InjOn f (P.boundary ℝ ×ˢ Icc (-r) r)) :
    Qf (f '' (P.boundary ℝ ×ˢ Icc (-R) R)) ∧
      interior (f '' (P.boundary ℝ ×ˢ Icc (-R) R)) =
        f '' (P.boundary ℝ ×ˢ Ioo (-R) R) ∧
      frontier (f '' (P.boundary ℝ ×ˢ Icc (-R) R)) =
        f '' (P.boundary ℝ ×ˢ ({-R, R} : Set ℝ)) ∧
      IsConnected (interior (f '' (P.boundary ℝ ×ˢ Icc (-R) R))) := by
  let N := f '' (P.boundary ℝ ×ˢ Icc (-R) R)
  have hsub : P.boundary ℝ ×ˢ Icc (-R) R ⊆ P.boundary ℝ ×ˢ Icc (-r) r :=
    prod_mono Subset.rfl (fun _ hz => ⟨(by linarith [hz.1]), by linarith [hz.2]⟩)
  have hNc : Qf N := (P.bJ6.prod isCompact_Icc).image_of_continuousOn
    (hf.continuousOn.mono hsub)
  have oq : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ F := by
    simp [Module.finrank_prod, hdim]
  have lU : f '' (P.boundary ℝ ×ˢ Ioo (-R) R) ⊆ interior N := by
    rintro _ ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩
    obtain ⟨u, v, hux, hvx, huv, hUsub, _⟩ := P.fwl hP bOZ hx
    let U := segment ℝ x u ∪ segment ℝ x v
    have hU : c8 ℝ U {u, v} := by
      have h := e3t hux hvx.symm
        (by simpa only [segment_symm ℝ u x] using huv)
      simpa only [segment_symm ℝ u x] using h
    have hxU : x ∈ U := Or.inl (left_mem_segment ℝ x u)
    have hprod := hU.prod (aa2 (by linarith : -R < R))
    have hUS : U ×ˢ Icc (-R) R ⊆ P.boundary ℝ ×ˢ Icc (-r) r :=
      (prod_mono hUsub Subset.rfl).trans hsub
    have hb := hprod.aqT hf hUS hinj
    have hpoint : f (x, z) ∈ interior (f '' (U ×ˢ Icc (-R) R)) := by
      rw [hb.aYn oq]
      refine ⟨⟨(x, z), ⟨hxU, hz.1.le, hz.2.le⟩, rfl⟩, ?_⟩
      rintro ⟨p, hp, heq⟩
      have hpU := hprod.1 hp
      have hpx : p = (x, z) := hinj (hUS hpU) (hUS ⟨hxU, hz.1.le, hz.2.le⟩) heq
      subst p
      rcases hp with hp | hp
      · rcases hp.1 with hx | hx
        · exact hux hx.symm
        · exact hvx hx.symm
      · rcases hp.2 with hz' | hz'
        · exact hz.1.ne hz'.symm
        · exact hz.2.ne hz'
    exact interior_mono (image_mono (prod_mono hUsub Subset.rfl)) hpoint
  have abY (x : E) (hx : x ∈ P.boundary ℝ) (z : ℝ)
      (hz : z ∈ Icc (-r) r) (hzR : z ∉ Icc (-R) R) : f (x, z) ∉ N := by
    rintro ⟨p, hp, heq⟩
    have hpz : p = (x, z) := hinj (hsub hp) ⟨hx, hz⟩ heq
    exact hzR (hpz ▸ hp).2
  have lW (x : E) (hx : x ∈ P.boundary ℝ) (z : ℝ)
      (hz : z ∈ ({-R, R} : Set ℝ)) : f (x, z) ∉ interior N := by
    have hnot : f (x, z) ∈ closure Nᶜ := by
      rcases hz with hz | hz
      · subst z
        have cQ : P.boundary ℝ ×ˢ Ioo (-r) (-R) ⊆ P.boundary ℝ ×ˢ Icc (-r) r := by
          rintro ⟨y, t⟩ ⟨hy, ht⟩
          exact ⟨hy, ht.1.le, by linarith [ht.2]⟩
        have hc := (hf.continuousOn (x, -R) (show (x, -R) ∈ P.boundary ℝ ×ˢ Icc (-r) r
          from ⟨hx, by constructor <;> linarith⟩)).mono cQ
        apply hc.mem_closure
        · rw [closure_prod_eq, closure_Ioo (by linarith : -r ≠ -R)]
          exact ⟨subset_closure hx, by constructor <;> linarith⟩
        · rintro ⟨y, t⟩ ⟨hy, ht⟩
          exact abY y hy t (cQ ⟨hy, ht⟩).2 (fun h => (not_lt_of_ge h.1) ht.2)
      · subst z
        have cQ : P.boundary ℝ ×ˢ Ioo R r ⊆ P.boundary ℝ ×ˢ Icc (-r) r := by
          rintro ⟨y, t⟩ ⟨hy, ht⟩
          exact ⟨hy, by linarith [ht.1], ht.2.le⟩
        have hc := (hf.continuousOn (x, R) (show (x, R) ∈ P.boundary ℝ ×ˢ Icc (-r) r
          from ⟨hx, by constructor <;> linarith⟩)).mono cQ
        apply hc.mem_closure
        · rw [closure_prod_eq, closure_Ioo hRr.ne]
          exact ⟨subset_closure hx, le_rfl, hRr.le⟩
        · rintro ⟨y, t⟩ ⟨hy, ht⟩
          exact abY y hy t (cQ ⟨hy, ht⟩).2 (fun h => (not_lt_of_ge h.2) ht.1)
    simpa only [closure_compl, mem_compl_iff] using hnot
  have hint : interior N = f '' (P.boundary ℝ ×ˢ Ioo (-R) R) := by
    apply Subset.antisymm _ lU
    intro y hy
    obtain ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩ := interior_subset hy
    refine ⟨(x, z), ⟨hx, ?_⟩, rfl⟩
    have brL : z ∉ ({-R, R} : Set ℝ) := fun h => lW x hx z h hy
    have hzn : z ≠ -R := fun h => brL (Or.inl h)
    have hzp : z ≠ R := fun h => brL (Or.inr h)
    exact ⟨lt_of_le_of_ne hz.1 hzn.symm, lt_of_le_of_ne hz.2 hzp⟩
  have cW : frontier N = f '' (P.boundary ℝ ×ˢ ({-R, R} : Set ℝ)) := by
    rw [frontier, hNc.isClosed.closure_eq]
    apply Subset.antisymm
    · rintro y ⟨hy, hyn⟩
      obtain ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩ := hy
      refine ⟨(x, z), ⟨hx, ?_⟩, rfl⟩
      by_contra h
      have hzn : z ≠ -R := fun he => h (Or.inl he)
      have hzp : z ≠ R := fun he => h (Or.inr he)
      exact hyn (lU ⟨(x, z), ⟨hx, lt_of_le_of_ne hz.1 hzn.symm,
        lt_of_le_of_ne hz.2 hzp⟩, rfl⟩)
    · rintro y ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩
      refine ⟨⟨(x, z), ⟨hx, ?_⟩, rfl⟩, lW x hx z hz⟩
      change z = -R ∨ z = R at hz
      rcases hz with hz | hz <;> subst z <;> constructor <;> linarith
  have hconn : IsConnected (P.boundary ℝ) := by
    obtain ⟨e⟩ := P.blL hP bOZ
    exact isConnected_iff_connectedSpace.mpr (e.connectedSpace_iff.mpr inferInstance)
  refine ⟨hNc, hint, cW, ?_⟩
  rw [hint]
  exact (hconn.prod (isConnected_Ioo (by linarith : -R < R))).image f
    (hf.continuousOn.mono ((prod_mono Subset.rfl Ioo_subset_Icc_self).trans hsub))
end PoincareMT.aY.a3B
end
section
open Set Geometry Metric
namespace Homeomorph
variable {ι : Type*} [Fintype ι]
  {E F : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem abII {t b : Set E}
    (h : closedBall (0 : ι → ℝ) 1 ≃ₜ t) (ht : c8 F t b)
    (eb : sphere (0 : ι → ℝ) 1 ≃ₜ b) (heb : eb.f8)
    (fq : ∀ x : sphere (0 : ι → ℝ) 1,
      h ⟨x, sphere_subset_closedBall x.property⟩ = ⟨eb x, ht.1 (eb x).property⟩) :
    ∃ g : closedBall (0 : ι → ℝ) 1 ≃ₜ t, g.f8 ∧
      (∀ x : sphere (0 : ι → ℝ) 1,
        g ⟨x, sphere_subset_closedBall x.property⟩ =
          h ⟨x, sphere_subset_closedBall x.property⟩) ∧
      ∃ C : (ι → ℝ) ≃ₜ (ι → ℝ),
        (∀ x : closedBall (0 : ι → ℝ) 1, C x = (h.symm (g x) : ι → ℝ)) ∧
        (∀ x, 1 ≤ ‖x‖ → C x = x) ∧
        Nonempty (ContinuousMap.HomotopyWith (ContinuousMap.id (ι → ℝ))
          ⟨C, C.continuous⟩ (fun f => IsHomeomorph f ∧ ∀ x, 1 ≤ ‖x‖ → f x = x)) := by
  obtain ⟨g, hg, hgb, _⟩ := arl.exists_extension ht eb heb
  have hgh (x : sphere (0 : ι → ℝ) 1) :
      g ⟨x, sphere_subset_closedBall x.property⟩ =
        h ⟨x, sphere_subset_closedBall x.property⟩ :=
    (hgb x).trans (fq x).symm
  let e := g.trans h.symm
  have he (x : closedBall (0 : ι → ℝ) 1) (hx : ‖(x : ι → ℝ)‖ = 1) : e x = x := by
    let xb : sphere (0 : ι → ℝ) 1 := ⟨x, by simpa only [mem_sphere, dist_zero_right] using hx⟩
    have hxg : g x = h x := hgh xb
    change h.symm (g x) = x
    rw [hxg, h.symm_apply_apply]
  let C := e.fxL he
  refine ⟨g, hg, hgh, C, ?_, e.m5H he, ?_⟩
  · intro x
    exact e.kn1 he x.property
  · exact ⟨e.abL6 zero_le_one he⟩
end Homeomorph
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem abFc (hdim : Module.finrank ℝ E = 3)
    {R : Set E} (hR : IsClosed R) (c : (V2 × ℝ) → E)
    {eps : ℝ} (oQ : 0 < eps)
    (hc : fF c (D2 ×ˢ Icc (-eps) eps))
    (hinj : InjOn c (D2 ×ˢ Icc (-eps) eps))
    (az2 : MapsTo c (D2 ×ˢ Icc (-eps) eps) R)
    (hopen : IsOpen ((Subtype.val : R → E) ⁻¹'
      (c '' (D2 ×ˢ Ioo (-eps) eps)))) :
    let C := c '' (D2 ×ˢ Icc (-(eps / 2)) (eps / 2))
    let U := c '' (D2 ×ˢ Ioo (-(eps / 2)) (eps / 2))
    let ends := c '' (D2 ×ˢ ({-(eps / 2), eps / 2} : Set ℝ))
    IsClosed (R \ U) ∧ interior (R \ U) = interior R \ C ∧
      frontier (R \ U) = (frontier R \ U) ∪ ends ∧
      C ∩ (R \ U) = ends ∧ C ∪ (R \ U) = R ∧
      (interior (R \ U)).Nonempty := by
  let P := D2 ×ˢ Icc (-eps) eps
  let small := D2 ×ˢ Icc (-(eps / 2)) (eps / 2)
  let middle := D2 ×ˢ Ioo (-(eps / 2)) (eps / 2)
  let full := D2 ×ˢ Ioo (-eps) eps
  let edge := D2 ×ˢ ({-(eps / 2), eps / 2} : Set ℝ)
  let outer := (D2 ×ˢ Icc (-eps) (-(eps / 2))) ∪
    (D2 ×ˢ Icc (eps / 2) eps)
  have etS : small ⊆ P := by
    intro x hx
    exact ⟨hx.1, by constructor <;> linarith [hx.2.1, hx.2.2]⟩
  have m5k : middle ⊆ small :=
    prod_mono subset_rfl Ioo_subset_Icc_self
  have iM1 : full ⊆ P := prod_mono subset_rfl Ioo_subset_Icc_self
  have abJR : middle ⊆ full := by
    intro x hx
    exact ⟨hx.1, by constructor <;> linarith [hx.2.1, hx.2.2]⟩
  have rj8 : outer ⊆ P := by
    intro x hx
    rcases hx with hx | hx
    · exact ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩
    · exact ⟨hx.1, by linarith [hx.2.1], hx.2.2⟩
  have rj9 : edge ⊆ small := by
    intro x hx
    have ht : x.2 = -(eps / 2) ∨ x.2 = eps / 2 := by
      simpa only [mem_insert_iff, mem_singleton_iff] using hx.2
    refine ⟨hx.1, ?_⟩
    rcases ht with ht | ht <;> rw [ht] <;> constructor <;> linarith
  have abJS : IsCompact outer :=
    ((isCompact_closedBall (0 : V2) 1).prod isCompact_Icc).union
      ((isCompact_closedBall (0 : V2) 1).prod isCompact_Icc)
  have abJT : IsClosed (c '' outer) :=
    (abJS.image_of_continuousOn (hc.continuousOn.mono rj8)).isClosed
  have lxD : c '' middle = (c '' full) \ (c '' outer) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, abJR hx, rfl⟩, ?_⟩
      rintro ⟨z, hz, heq⟩
      have hzx := hinj (rj8 hz) (etS (m5k hx)) heq
      subst z
      rcases hz with hz | hz
      · exact (not_lt_of_ge hz.2.2) hx.2.1
      · exact (not_lt_of_ge hz.2.1) hx.2.2
    · rintro ⟨⟨x, hx, rfl⟩, hout⟩
      refine ⟨x, ⟨hx.1, ?_, ?_⟩, rfl⟩
      · by_contra h
        exact hout ⟨x, Or.inl ⟨hx.1, hx.2.1.le, le_of_not_gt h⟩, rfl⟩
      · by_contra h
        exact hout ⟨x, Or.inr ⟨hx.1, le_of_not_gt h, hx.2.2.le⟩, rfl⟩
  have abJU : IsOpen ((Subtype.val : R → E) ⁻¹' (c '' middle)) := by
    rw [lxD, preimage_sdiff]
    exact hopen.sdiff (abJT.preimage continuous_subtype_val)
  have eKJ := (arl (ι := Fin 2)).prod
    (aa2 (show -(eps / 2) < eps / 2 by linarith))
  have bqH := eKJ.aqT hc etS hinj
  have bsr : Module.finrank ℝ (V2 × ℝ) = Module.finrank ℝ E := by
    simp [Module.finrank_prod, hdim]
  have hCU : interior (c '' small) ⊆ c '' middle := by
    intro y hy
    have hys := (bqH.aYn bsr).subset hy
    obtain ⟨x, hx, rfl⟩ := hys.1
    have abJV : x.2 ∉ ({-(eps / 2), eps / 2} : Set ℝ) := by
      intro he
      exact hys.2 ⟨x, Or.inr ⟨hx.1, he⟩, rfl⟩
    have hne : x.2 ≠ -(eps / 2) ∧ x.2 ≠ eps / 2 := by
      simpa only [mem_insert_iff, mem_singleton_iff, not_or] using abJV
    exact ⟨x, ⟨hx.1, lt_of_le_of_ne hx.2.1 hne.1.symm,
      lt_of_le_of_ne hx.2.2 hne.2⟩, rfl⟩
  have htrace : (c '' small) \ (c '' middle) = c '' edge := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hnot⟩
      refine ⟨x, ⟨hx.1, ?_⟩, rfl⟩
      have ht : x.2 = -(eps / 2) ∨ x.2 = eps / 2 := by
        by_contra hn
        push Not at hn
        exact hnot ⟨x, ⟨hx.1, lt_of_le_of_ne hx.2.1 hn.1.symm,
          lt_of_le_of_ne hx.2.2 hn.2⟩, rfl⟩
      simpa only [mem_insert_iff, mem_singleton_iff] using ht
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, rj9 hx, rfl⟩, ?_⟩
      rintro ⟨z, hz, heq⟩
      have hzx := hinj (etS (m5k hz)) (etS (rj9 hx)) heq
      subst z
      have ht : x.2 = -(eps / 2) ∨ x.2 = eps / 2 := by
        simpa only [mem_insert_iff, mem_singleton_iff] using hx.2
      rcases ht with ht | ht <;> linarith [hz.2.1, hz.2.2]
  have hCR : c '' small ⊆ R := by
    rintro _ ⟨x, hx, rfl⟩
    exact az2 (etS hx)
  obtain ⟨hclosed, hint, cW, adq, hcover⟩ :=
    rka hR bqH.isCompact.isClosed hCR
      (image_mono m5k) hCU
      (bqH.bJ9 bsr) abJU htrace
  refine ⟨hclosed, hint, cW, adq, hcover, ?_⟩
  rw [hint]
  let x : V2 × ℝ := (0, 3 * eps / 4)
  have aga : x ∈ interior P := by
    rw [interior_prod_eq, interior_closedBall _ one_ne_zero, interior_Icc]
    exact ⟨mem_ball_self zero_lt_one, by constructor <;> dsimp [x] <;> linarith⟩
  have hPR : c '' P ⊆ R := by
    rintro _ ⟨z, hz, rfl⟩
    exact az2 hz
  have hxR : c x ∈ interior R :=
    interior_mono hPR (hc.ciM bsr hinj aga)
  refine ⟨c x, hxR, ?_⟩
  rintro ⟨z, hz, heq⟩
  have hzx := hinj (etS hz) (interior_subset aga) heq
  subst z
  have hbound := hz.2.2
  change 3 * eps / 4 ≤ eps / 2 at hbound
  linarith
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
private theorem mDY {R B Z : Set V3}
    (bLL : closure (interior B) = B) (hBR : B ⊆ R) (hZ : IsClosed Z)
    (cW : frontier B ⊆ frontier R ∪ Z)
    {x : V3} (hxB : x ∈ B) (hxZ : x ∉ Z)
    (H : Qb V3 V3) (hxH : x ∈ H.source)
    (ell : V3 →ᴬ[ℝ] ℝ) (hell : ell.toAffineMap.linear ≠ 0)
    (kF : ∀ y ∈ H.source, y ∈ R ↔ 0 ≤ ell (H y)) :
    ∃ U : Set V3, IsOpen U ∧ x ∈ U ∧ U ∩ R ⊆ B \ Z := by
  let V := H.target ∩ H.symm ⁻¹' Zᶜ
  have hV : IsOpen V := H.isOpen_inter_preimage_symm hZ.isOpen_compl
  have hxV : H x ∈ V := ⟨H.map_source hxH, by
    change H.symm (H x) ∉ Z
    rwa [H.left_inv hxH]⟩
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV (H x) hxV
  let U := H.source ∩ H ⁻¹' ball (H x) r
  have hU : IsOpen U := H.isOpen_inter_preimage isOpen_ball
  have hxU : x ∈ U := ⟨hxH, mem_ball_self hr⟩
  have hUZ (y : V3) (hy : y ∈ U) : y ∉ Z := by
    have h := (hrV hy.2).2
    change H.symm (H y) ∉ Z at h
    rwa [H.left_inv hy.1] at h
  have bex := H.aN7 ell hell kF
  let P := ball (H x) r ∩ {z | 0 < ell z}
  have iMv : Convex ℝ P := (convex_ball _ _).inter
    ((convex_Ioi (0 : ℝ)).affine_preimage ell.toAffineMap)
  have bFN : P ⊆ H.target := fun _ hz => (hrV hz.1).1
  have hpre : IsPreconnected (H.symm '' P) := iMv.isPreconnected.image H.symm
    (H.continuousOn_invFun.mono bFN)
  have kO : Disjoint (frontier (interior B)) (H.symm '' P) := by
    apply disjoint_left.mpr
    rintro y hy ⟨z, hz, rfl⟩
    have hzT := bFN hz
    have hzU : H.symm z ∈ U := ⟨H.map_target hzT, by
      change H (H.symm z) ∈ ball (H x) r
      rw [H.right_inv hzT]
      exact hz.1⟩
    have hyR : H.symm z ∈ frontier R := by
      rcases cW (frontier_interior_subset hy) with h | h
      · exact h
      · exact False.elim (hUZ _ hzU h)
    have hzero := (bex.apply_mem_iff (H.map_target hzT)).mpr hyR
    rw [H.right_inv hzT] at hzero
    exact (ne_of_gt hz.2) hzero
  have an3 : x ∈ closure (interior B) := bLL.symm.subset hxB
  obtain ⟨z, hzU, hzB⟩ := mem_closure_iff.mp an3 U hU hxU
  have hzR : z ∈ interior R := interior_mono hBR hzB
  have hzpos : 0 < ell (H z) := by
    have hle := (kF z hzU.1).mp (interior_subset hzR)
    have hne : ell (H z) ≠ 0 := fun h =>
      ((bex.apply_mem_iff hzU.1).mp h).2 hzR
    exact lt_of_le_of_ne hle (Ne.symm hne)
  have nZ : ((H.symm '' P) ∩ interior B).Nonempty :=
    ⟨z, ⟨H z, ⟨hzU.2, hzpos⟩, H.left_inv hzU.1⟩, hzB⟩
  have hsub := hpre.aTT isOpen_interior kO nZ
  have mDZ : IsOpenMap (ell : V3 → ℝ) :=
    ell.toAffineMap.isOpenMap ell.continuous
      (ell.toAffineMap.linear_surjective_iff.mp (LinearMap.surjective hell))
  have mD0 : closure {z : V3 | 0 < ell z} = {z : V3 | 0 ≤ ell z} := by
    change closure ((ell : V3 → ℝ) ⁻¹' Ioi 0) = (ell : V3 → ℝ) ⁻¹' Ici 0
    rw [← mDZ.preimage_closure_eq_closure_preimage ell.continuous, closure_Ioi]
  refine ⟨U, hU, hxU, ?_⟩
  rintro y ⟨hyU, hyR⟩
  have cl5 : H y ∈ closure P := isOpen_ball.inter_closure
    ⟨hyU.2, mD0.symm.subset ((kF y hyU.1).mp hyR)⟩
  have caD : H.symm (H y) ∈ closure (H.symm '' P) :=
    mem_closure_image
      (H.continuousOn_invFun.continuousAt (H.open_target.mem_nhds (H.map_source hyU.1)))
      cl5
  rw [H.left_inv hyU.1] at caD
  exact ⟨bLL.subset (closure_mono hsub caD), hUZ y hyU⟩
private theorem gQI {R B Z : Set V3}
    (hR : j3
      (fun _ : Unit => (Homeomorph.refl V3).toOpenPartialHomeomorph) R)
    (bLL : closure (interior B) = B) (hBR : B ⊆ R) (hZ : IsClosed Z)
    (cW : frontier B ⊆ frontier R ∪ Z) :
    IsOpen ((Subtype.val : R → V3) ⁻¹' (B \ Z)) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  change (x : V3) ∈ B \ Z at hx
  by_cases hxf : (x : V3) ∈ frontier R
  · obtain ⟨ell, v, H, hv, hxH, _, _, kF⟩ := hR.halfspace x hxf
    have hell : ell.toAffineMap.linear ≠ 0 := by
      intro he
      have hv' : ell.toAffineMap.linear v = 1 := hv
      rw [he] at hv'
      norm_num at hv'
    obtain ⟨U, hU, hxU, hUR⟩ :=
      mDY bLL hBR hZ cW hx.1 hx.2 H hxH ell hell kF
    apply Filter.mem_of_superset ((hU.preimage continuous_subtype_val).mem_nhds hxU)
    intro y hy
    exact hUR ⟨hy, y.property⟩
  · have aga : (x : V3) ∈ interior B := by
      by_contra hn
      rcases cW ⟨subset_closure hx.1, hn⟩ with h | h
      · exact hxf h
      · exact hx.2 h
    have hU : IsOpen (interior B \ Z) := isOpen_interior.sdiff hZ
    apply Filter.mem_of_superset
      ((hU.preimage continuous_subtype_val).mem_nhds ⟨aga, hx.2⟩)
    intro y hy
    exact ⟨interior_subset hy.1, hy.2⟩
private theorem abLg {R : Set V3} {w : ℝ}
    (hR : j3
      (fun _ : Unit => (Homeomorph.refl V3).toOpenPartialHomeomorph) R)
    (hw : 0 < w) (f : (V2 × ℝ) → V3)
    (hf : fF f (D2 ×ˢ Icc (-w) w))
    (hinj : InjOn f (D2 ×ˢ Icc (-w) w))
    (lU : MapsTo f (D2 ×ˢ Icc (-w) w) R)
    (kZ : ∀ x ∈ D2 ×ˢ Icc (-w) w,
      f x ∈ frontier R ↔ x.1 ∈ Q2) :
    IsOpen ((Subtype.val : R → V3) ⁻¹' (f '' (D2 ×ˢ Ioo (-w) w))) := by
  let C : Set (V2 × ℝ) := D2 ×ˢ Icc (-w) w
  let T : Set (V2 × ℝ) := D2 ×ˢ Ioo (-w) w
  let Z0 : Set (V2 × ℝ) := D2 ×ˢ ({-w, w} : Set ℝ)
  let B := f '' C
  let Z := f '' Z0
  have oT : -w < w := by linarith
  have hTC : T ⊆ C := fun _ hx => ⟨hx.1, hx.2.1.le, hx.2.2.le⟩
  have hZC : Z0 ⊆ C := by
    rintro x ⟨hx, ht⟩
    change x.2 = -w ∨ x.2 = w at ht
    rcases ht with ht | ht
    · refine ⟨hx, ?_⟩
      rw [ht]
      exact left_mem_Icc.mpr oT.le
    · refine ⟨hx, ?_⟩
      rw [ht]
      exact right_mem_Icc.mpr oT.le
  have hC : Qf C := (isCompact_closedBall (0 : V2) 1).prod isCompact_Icc
  have hcv : Convex ℝ C := (convex_closedBall (0 : V2) 1).prod (convex_Icc (-w) w)
  have enT : (interior C).Nonempty := by
    refine ⟨(0, 0), ?_⟩
    rw [show C = D2 ×ˢ Icc (-w) w from rfl, interior_prod_eq,
      interior_closedBall (0 : V2) one_ne_zero, interior_Icc]
    exact ⟨mem_ball_self zero_lt_one, by simpa using hw, hw⟩
  have hcopy := hf
  obtain ⟨K, hK, hKC, _⟩ := hcopy
  have bqH : c8 (V2 × ℝ) C (frontier C) :=
    dtb hC hcv enT K hK hKC
  have dWT := bqH.image hf hinj
  have hdim : Module.finrank ℝ (V2 × ℝ) = Module.finrank ℝ V3 := by
    simp [Module.finrank_prod]
  have aCk : frontier B = f '' frontier C := dWT.aGR hdim
  have bLL : closure (interior B) = B := dWT.bJ9 hdim
  have hZ : Qf Z :=
    ((isCompact_closedBall (0 : V2) 1).prod
      (isCompact_singleton.insert (-w))).image_of_continuousOn
      (hf.continuousOn.mono hZC)
  have bao : frontier C = (Q2 ×ˢ Icc (-w) w) ∪ Z0 := by
    change frontier (D2 ×ˢ Icc (-w) w) = _
    rw [frontier_prod_eq, isClosed_closedBall.closure_eq, isClosed_Icc.closure_eq,
      frontier_closedBall _ one_ne_zero, frontier_Icc oT.le, union_comm]
  have cW : frontier B ⊆ frontier R ∪ Z := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := aCk.subset hy
    rcases bao.subset hx with hx | hx
    · exact Or.inl ((kZ x ⟨sphere_subset_closedBall hx.1, hx.2⟩).mpr hx.1)
    · exact Or.inr (mem_image_of_mem f hx)
  have bL2 : f '' T = B \ Z := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨mem_image_of_mem f (hTC hx), ?_⟩
      rintro ⟨z, hz, hzx⟩
      have he : z = x := hinj (hZC hz) (hTC hx) hzx
      subst z
      have ht := hz.2
      change x.2 = -w ∨ x.2 = w at ht
      rcases ht with he | he
      · exact (ne_of_gt hx.2.1) he
      · exact (ne_of_lt hx.2.2) he
    · rintro ⟨⟨x, hx, rfl⟩, hn⟩
      refine ⟨x, ⟨hx.1, ?_, ?_⟩, rfl⟩
      · by_contra h
        have he : x.2 = -w := le_antisymm (not_lt.mp h) hx.2.1
        exact hn (mem_image_of_mem f (show x ∈ Z0 from ⟨hx.1, Or.inl he⟩))
      · by_contra h
        have he : x.2 = w := le_antisymm hx.2.2 (not_lt.mp h)
        exact hn (mem_image_of_mem f (show x ∈ Z0 from ⟨hx.1, Or.inr he⟩))
  have hBR : B ⊆ R := by
    rintro _ ⟨x, hx, rfl⟩
    exact lU hx
  have hopen := gQI hR bLL hBR hZ.isClosed cW
  rwa [← bL2] at hopen
theorem m5b {E : Type*}
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {R : Set E} (a : E ≃ᴬ[ℝ] V3)
    (hR : j3
      (fun _ : Unit => (Homeomorph.refl V3).toOpenPartialHomeomorph) (a '' R))
    {w : ℝ} (hw : 0 < w) (f : (V2 × ℝ) → E)
    (hf : fF f (D2 ×ˢ Icc (-w) w))
    (hinj : InjOn f (D2 ×ˢ Icc (-w) w))
    (lU : MapsTo f (D2 ×ˢ Icc (-w) w) R)
    (kZ : ∀ x ∈ D2 ×ˢ Icc (-w) w,
      f x ∈ frontier R ↔ x.1 ∈ Q2) :
    IsOpen ((Subtype.val : R → E) ⁻¹' (f '' (D2 ×ˢ Ioo (-w) w))) := by
  let g : (V2 × ℝ) → V3 := a ∘ f
  have hg : fF g (D2 ×ˢ Icc (-w) w) :=
    hf.postcomp a.toContinuousAffineMap
  have hginj : InjOn g (D2 ×ˢ Icc (-w) w) := fun x hx y hy h =>
    hinj hx hy (a.injective h)
  have abLh : MapsTo g (D2 ×ˢ Icc (-w) w) (a '' R) :=
    fun x hx => mem_image_of_mem a (lU hx)
  have cW : a '' frontier R = frontier (a '' R) :=
    a.toHomeomorph.image_frontier R
  have aQQ (x : V2 × ℝ) (hx : x ∈ D2 ×ˢ Icc (-w) w) :
      g x ∈ frontier (a '' R) ↔ x.1 ∈ Q2 := by
    rw [← cW]
    change a (f x) ∈ a '' frontier R ↔ _
    constructor
    · rintro ⟨y, hy, he⟩
      exact (kZ x hx).mp (a.injective he ▸ hy)
    · intro h
      exact mem_image_of_mem a ((kZ x hx).mpr h)
  have hopen := abLg hR hw g hg hginj abLh aQQ
  let j := a.toHomeomorph.image R
  have hpull := hopen.preimage j.continuous
  have aKF : (Subtype.val : R → E) ⁻¹' (f '' (D2 ×ˢ Ioo (-w) w)) =
      j ⁻¹' ((Subtype.val : (a '' R) → V3) ⁻¹' (g '' (D2 ×ˢ Ioo (-w) w))) := by
    ext x
    change (x : E) ∈ f '' (D2 ×ˢ Ioo (-w) w) ↔
      a (x : E) ∈ g '' (D2 ×ˢ Ioo (-w) w)
    constructor
    · rintro ⟨y, hy, he⟩
      exact ⟨y, hy, congrArg a he⟩
    · rintro ⟨y, hy, he⟩
      exact ⟨y, hy, a.injective he⟩
  exact aKF.symm ▸ hpull
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {L : Submodule ℤ (κ → ℝ)}
  {E α β γ : Type*} [Qa E] [Qc ℝ E]
local notation "V" => ((ι ⊕ κ) → ℝ)
local notation "J" => Finset.univ.map (Function.Embedding.inl : ι ↪ ι ⊕ κ)
local notation "D" => ap1 J
local notation "C" => closedBall (0 : V) 1
local notation "R" => p7 ι κ L
theorem m4I
    (h : V → E)
    (e : α → Qb (lY ι κ L) (Fin 3 → ℝ))
    (e' : γ → Qb (lY ι κ L) (Fin 3 → ℝ))
    (d : β → Qb (lY ι κ L) (Fin 3 → ℝ))
    (U : Set R) (aro : aIT e' e (ContinuousMap.id R) U)
    (g : abh ι κ L ≃ₜ abh ι κ L)
    (abw : bbz e' d (bjS ι κ L g))
    (G : D ≃ₜ D)
    (hG : ∀ y, ((bgs ι κ (G y)).1,
        QuotientAddGroup.mk (bgs ι κ (G y)).2) =
      g ((bgs ι κ y).1,
        QuotientAddGroup.mk (bgs ι κ y).2))
    (p : Qb V V) (hps : p.source = univ)
    (A : V ≃ₜ V) (hA : ∀ y : D, A (p y) = p (G y))
    (abLs : ∀ x, 2 ≤ ‖x‖ → A x = x)
    (abLt : ∀ x ∈ Dᶜ ∪ frontier D, A x = x)
    (data : m5i ι κ L h e d p A)
    (auI : ∀ (y : V) (hy : y ∈ data.ei8),
      dhL ι κ L ⟨y, data.knS hy⟩ ∈ U) :
    ∃ B : V ≃ₜ V,
      (∀ x, B x = A.symm (data.normalization x)) ∧
      fF (h ∘ B) C ∧
      Nonempty (ContinuousMap.HomotopyWith (ContinuousMap.id V) ⟨B, B.continuous⟩
        (fun f => IsHomeomorph f ∧ (∀ x, 2 ≤ ‖x‖ → f x = x) ∧
          ∀ x ∈ Dᶜ ∪ frontier D, f x = x)) := by
  let r := bjS ι κ L g
  have hpre : MapsTo (A.symm ∘ data.normalization) C data.ei8 := by
    intro x hx
    obtain ⟨y, hy, heq⟩ := data.placement hx
    change A.symm (data.normalization x) ∈ data.ei8
    rw [← heq, A.symm_apply_apply]
    exact hy
  have hquot (y : D) :
      r (dhL ι κ L y) = dhL ι κ L (G y) := by
    apply (aoO ι κ L).injective
    exact (hG y).symm
  have hpoint (x : V) (hx : x ∈ C) :
      r.symm (data.quotient x) = dhL ι κ L
        ⟨A.symm (data.normalization x), data.knS (hpre hx)⟩ := by
    let y : D := ⟨A.symm (data.normalization x), data.knS (hpre hx)⟩
    have hpy : p y = (y : V) := data.eio (hpre hx)
    have hpGy : p (G y) = data.normalization x := by
      rw [← hA y, hpy]
      exact A.apply_symm_apply _
    have bO3 : p.symm (data.normalization x) = (G y : V) := by
      rw [← hpGy]
      exact p.left_inv (hps.symm ▸ mem_univ (G y : V))
    have hqy : data.quotient x = dhL ι κ L (G y) := by
      apply Subtype.ext
      rw [data.rkt x hx, bO3]
      rfl
    rw [hqy, ← hquot y, r.symm_apply_apply]
  obtain ⟨K, hK, hKC, _⟩ := data.rkq
  let q' : V → R := fun x => r.symm (data.quotient x)
  have hq' : Qk q' K.space :=
    r.symm.continuous.comp_continuousOn (by simpa only [hKC] using data.m5t)
  have abLv : e5 e'
      (fun x => (q' x : lY ι κ L)) K.space :=
    abw.2.duM K hK data.quotient
      (by simpa only [hKC] using data.m5t)
      (by simpa only [hKC] using data.rku) (mapsTo_univ _ _)
  have hq'U : MapsTo q' K.space U := by
    intro x hx
    dsimp only [q']
    rw [hpoint x (hKC ▸ hx)]
    exact auI _ (hpre (hKC ▸ hx))
  have oA : fF
      (fun x => e data.bfP (r.symm (data.quotient x))) C := by
    rw [← hKC]
    apply aro.dIF K hK q' hq' abLv hq'U
      data.bfP
    intro x hx
    change (r.symm (data.quotient x) : lY ι κ L) ∈
      (e data.bfP).source
    rw [hpoint x (hKC ▸ hx)]
    exact data.rko _ (hpre (hKC ▸ hx))
  let B := data.normalization.trans A.symm
  have aXD : fF (h ∘ B) C :=
    (oA.postcomp data.knT).congr (by
      intro x hx
      change data.knT (e data.bfP (r.symm (data.quotient x))) =
        h (A.symm (data.normalization x))
      rw [hpoint x hx]
      exact (data.rkp _ (hpre hx)).symm)
  have de3 (x : V) (hx : 2 ≤ ‖x‖) : B x = x := by
    apply A.injective
    change A (A.symm (data.normalization x)) = A x
    rw [A.apply_symm_apply, data.rkr x hx, abLs x hx]
  have kFV (x : V) (hx : x ∈ Dᶜ ∪ frontier D) : B x = x := by
    apply A.injective
    change A (A.symm (data.normalization x)) = A x
    rw [A.apply_symm_apply, data.rks x hx, abLt x hx]
  have ab8 : StarConvex ℝ (0 : V) D :=
    (gXl J).starConvex (by intro i _; simp)
  exact ⟨B, fun _ => rfl, aXD,
    ⟨B.iYY (by norm_num) de3 ab8
      (fun x hx => kFV x (Or.inl hx))⟩⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
theorem abKu
    (ι : Type*) [Fintype ι] (J : Finset ι) {r : ℝ} (hr : 1 < r) (hr2 : r < 2) :
    ∃ p : Qb (ι → ℝ) (ι → ℝ),
      p.source = univ ∧ p.target = ball 0 2 ∧
      (∀ x, ‖x‖ ≤ 1 → p x = x) ∧
      (∀ x ∈ ap1 J, ‖x‖ ≤ r → p x = x) ∧
      k7 p p.source ∧
      k7 p.symm p.target ∧
      ∀ (G : ap1 J ≃ₜ ap1 J) (C : ℝ),
        0 ≤ C → (∀ x : ap1 J, ‖(G x : ι → ℝ) - x‖ ≤ C) →
        (∀ x : ap1 J,
          (x : ι → ℝ) ∈ frontier (ap1 J) → G x = x) →
        ∃ A : (ι → ℝ) ≃ₜ (ι → ℝ),
          (∀ x : ap1 J, A (p x) = p (G x)) ∧
          Nonempty (ContinuousMap.HomotopyWith (ContinuousMap.id (ι → ℝ))
            ⟨A, A.continuous⟩
            (fun f => IsHomeomorph f ∧ (∀ x, 2 ≤ ‖x‖ → f x = x) ∧
              ∀ x ∈ (ap1 J)ᶜ ∪ frontier (ap1 J),
                f x = x)) := by
  obtain ⟨F, akw, hFJ, bpQ, dMp, fxF⟩ :=
    abKv ι J hr hr2
  obtain ⟨p0, iX1, mQz, abKw, m5p, m5q, hcompact⟩ :=
    abKx ι J
  have hFmem (x : ι → ℝ) : x ∈ ap1 J ↔ F x ∈ ap1 J := by
    constructor
    · intro hx i hi
      rw [hFJ x i hi]
      exact hx i hi
    · intro hx i hi
      rw [← hFJ x i hi]
      exact hx i hi
  have iWl : F ⁻¹' ap1 J = ap1 J :=
    Set.ext (fun x => (hFmem x).symm)
  have bDQ : F ⁻¹' frontier (ap1 J) =
      frontier (ap1 J) := by
    rw [F.preimage_frontier, iWl]
  have abKy (x : ι → ℝ) : ‖F.symm x - x‖ ≤ 4 := by
    have h := dMp (F.symm x)
    rw [F.apply_symm_apply] at h
    exact (norm_sub_rev _ _).trans_le h
  let FD : ap1 J ≃ₜ ap1 J := F.subtype hFmem
  let p := F.symm.toOpenPartialHomeomorph.trans (p0.trans F.toOpenPartialHomeomorph)
  have hps : p.source = univ := by
    change univ ∩ F.symm ⁻¹' (p0.source ∩ p0 ⁻¹' univ) = univ
    rw [iX1, preimage_univ, inter_self, preimage_univ, inter_self]
  have hpt : p.target = ball 0 2 := by
    change (univ ∩ F.symm ⁻¹' p0.target) ∩ _ ⁻¹' univ = ball 0 2
    rw [preimage_univ, inter_univ, univ_inter, mQz]
    ext x
    simp only [mem_preimage, mem_ball_zero_iff]
    simpa only [F.apply_symm_apply] using (bpQ (F.symm x)).symm
  have bG1 : p ∈ jz (ι → ℝ) :=
    (jz (ι → ℝ)).trans
      ((jz (ι → ℝ)).symm akw)
      ((jz (ι → ℝ)).trans ⟨m5p, m5q⟩ akw)
  have bX1 (x : ι → ℝ) (hx : x ∈ ap1 J) (hxr : ‖x‖ ≤ r) : p x = x := by
    change F (p0 (F.symm x)) = x
    rw [abKw _ (fxF x hx hxr), F.apply_symm_apply]
  refine ⟨p, hps, hpt, ?_, bX1, bG1.1, bG1.2, ?_⟩
  · intro x hx
    apply bX1 x _ (hx.trans hr.le)
    intro i _
    have hxi := (pi_norm_le_iff_of_nonneg zero_le_one).mp hx i
    simpa only [Real.norm_eq_abs] using hxi
  · intro G C hC a1t bpx
    let G0 := FD.trans (G.trans FD.symm)
    have abKz (x : ap1 J) : ‖(G0 x : ι → ℝ) - x‖ ≤ C + 8 := by
      change ‖F.symm (G (FD x)) - (x : ι → ℝ)‖ ≤ C + 8
      calc
        _ ≤ ‖F.symm (G (FD x)) - (G (FD x) : ι → ℝ)‖ +
            ‖(G (FD x) : ι → ℝ) - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 4 + (‖(G (FD x) : ι → ℝ) - F x‖ + ‖F x - (x : ι → ℝ)‖) :=
          add_le_add (abKy _) (norm_sub_le_norm_sub_add_norm_sub _ _ _)
        _ ≤ 4 + (C + 4) := add_le_add le_rfl (add_le_add (a1t (FD x)) (dMp x))
        _ = C + 8 := by ring
    have abKA (x : ap1 J)
        (hx : (x : ι → ℝ) ∈ frontier (ap1 J)) : G0 x = x := by
      have hFx : (FD x : ι → ℝ) ∈ frontier (ap1 J) := by
        change (x : ι → ℝ) ∈ F ⁻¹' frontier (ap1 J)
        rwa [bDQ]
      change FD.symm (G (FD x)) = x
      rw [bpx (FD x) hFx, FD.symm_apply_apply]
    obtain ⟨A0, hA0, ⟨H0⟩⟩ :=
      hcompact G0 (C + 8) (by linarith) abKz abKA
    have abKB (x : ι → ℝ) (hx : 2 ≤ ‖x‖) : A0 x = x := by
      simpa using (H0.prop 1).2.1 x hx
    have abKC (x : ι → ℝ)
        (hx : x ∈ (ap1 J)ᶜ ∪ frontier (ap1 J)) : A0 x = x := by
      simpa using (H0.prop 1).2.2 x hx
    let A := F.symm.trans (A0.trans F)
    have hA (x : ap1 J) : A (p x) = p (G x) := by
      change F (A0 (F.symm (F (p0 (F.symm x))))) = F (p0 (F.symm (G x)))
      rw [F.symm_apply_apply]
      apply congrArg F
      have h := hA0 (FD.symm x)
      change A0 (p0 (F.symm x)) = p0 (F.symm (G (FD (FD.symm x)))) at h
      simpa only [FD.apply_symm_apply] using h
    have bJS (x : ι → ℝ) (hx : 2 ≤ ‖x‖) : A x = x := by
      have hnorm : 2 ≤ ‖F.symm x‖ := by
        apply le_of_not_gt
        intro h
        have bLi := (bpQ (F.symm x)).mpr h
        rw [F.apply_symm_apply] at bLi
        exact (not_lt_of_ge hx) bLi
      change F (A0 (F.symm x)) = x
      rw [abKB _ hnorm, F.apply_symm_apply]
    have mtn (x : ι → ℝ) (hx : x ∉ ap1 J) : A x = x := by
      have hFx : F.symm x ∉ ap1 J := by
        intro h
        apply hx
        simpa only [F.apply_symm_apply] using (hFmem (F.symm x)).mp h
      change F (A0 (F.symm x)) = x
      rw [abKC _ (Or.inl hFx), F.apply_symm_apply]
    have ab8 : StarConvex ℝ (0 : ι → ℝ) (ap1 J) :=
      (gXl J).starConvex (by intro i _; simp)
    exact ⟨A, hA, ⟨A.iYY (by norm_num) bJS ab8 mtn⟩⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
variable (ι κ : Type*) [Fintype ι] [Fintype κ]
  (L : Submodule ℤ (κ → ℝ))
local notation "V" => ((ι ⊕ κ) → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "J" => Finset.univ.map (Function.Embedding.inl : ι ↪ ι ⊕ κ)
omit [Fintype κ] in
theorem abLY
    [Finite κ]
    {α : Type*}
    (d : α → Qb (lY ι κ L) V3)
    (hcover : ∀ x, ∃ j, x ∈ (d j).source)
    (lV : ∀ i j, (d i).symm.trans (d j) ∈ jz V3)
    (oA : ∀ j, ∃ a : V3 ≃ᴬ[ℝ] ((ι → ℝ) × (κ → ℝ)),
      ∀ z ∈ (d j).target, (d j).symm z = ((a z).1, QuotientAddGroup.mk (a z).2)) :
    aex ι κ L d := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  refine ⟨⟨hcover, lV, isClosed_closedBall.prod isClosed_univ, ?_⟩, oA⟩
  intro x hx
  obtain ⟨j, hjx⟩ := hcover x
  obtain ⟨a, ha⟩ := oA j
  let c := (ContinuousLinearEquiv.sumPiEquivProdPi ℝ ι κ
    (fun _ => ℝ)).toContinuousAffineEquiv
  let A : V3 ≃ᴬ[ℝ] V := a.trans c.symm
  let q := (d j).transHomeomorph A.toHomeomorph
  have biv (y : lY ι κ L) (hy : y ∈ q.source) :
      (fun i : ι => q y (Sum.inl i)) = y.1 := by
    change (a (d j y)).1 = y.1
    exact congrArg Prod.fst ((ha _ ((d j).mapsTo hy)).symm.trans ((d j).left_inv hy))
  have himage : q.IsImage (p7 ι κ L) (ap1 J) := by
    intro y hy
    constructor
    · intro hyD
      refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_univ _⟩
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
      intro i
      have h := hyD (Sum.inl i) (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      have jU := congrFun (biv y hy) i
      simpa only [jU, Real.norm_eq_abs] using h
    · intro hyR t ht
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ht
      have hnorm := mem_closedBall_zero_iff.mp hyR.1
      have hi := (norm_le_pi_norm y.1 i).trans hnorm
      have jU := congrFun (biv y hy) i
      change |q y (Sum.inl i)| ≤ 1
      rw [jU]
      simpa only [Real.norm_eq_abs] using hi
  have hqx : q x ∈ frontier (ap1 J) :=
    (himage.frontier.apply_mem_iff hjx).mpr hx
  obtain ⟨ell, w, H, hw, hxH, hHx, hzero, apQ, kF⟩ :=
    knl J hqx
  let T : Qb V3 V3 :=
    (A.toHomeomorph.transOpenPartialHomeomorph H).transHomeomorph A.symm.toHomeomorph
  have aw1 : T ∈ jz V3 := by
    apply (amL _).mpr
    have hpre := apQ.1.comp
      (adV A.toContinuousAffineMap isOpen_univ)
    have hpost := (adV
      A.symm.toContinuousAffineMap isOpen_univ).comp hpre
    change k7 (fun z => A.symm (H (A z))) (A ⁻¹' H.source)
    simpa only [preimage_univ, inter_univ, univ_inter, Function.comp_def,
      ContinuousAffineEquiv.coe_toContinuousAffineMap] using hpost
  let B := (d j).trans T
  let eMA := ell.comp A.toContinuousAffineMap
  have hell (y : lY ι κ L) : eMA (B y) = ell (H (q y)) := by
    change ell (A (A.symm (H (A (d j y))))) = ell (H (A (d j y)))
    rw [A.apply_symm_apply]
  refine ⟨eMA, A.linear.symm w, B, ?_, ⟨hjx, hxH⟩, ?_, ?_, ?_⟩
  · change ell.contLinear (A.linear (A.linear.symm w)) = 1
    rw [A.linear.apply_symm_apply, hw]
  · rw [hell, hHx, hzero]
  · intro i
    change (d i).symm.trans ((d j).trans T) ∈ jz V3
    rw [← OpenPartialHomeomorph.trans_assoc]
    exact (jz V3).trans (lV i j) aw1
  · intro y hy
    rw [hell]
    exact (himage.apply_mem_iff hy.1).symm.trans (kF (q y) hy.2)
theorem abLZ [Qh L]
    (hdim : Fintype.card ι + Fintype.card κ = 3) :
    ∃ d : ((ι → ℝ) × (κ → ℝ)) →
        Qb (lY ι κ L) V3,
      aex ι κ L d := by
  obtain ⟨d, hcover, lV, oA⟩ :=
    m5N ι κ L hdim
  exact ⟨d, abLY ι κ L d hcover lV oA⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
variable (ι κ : Type*) [Fintype ι] [Fintype κ]
  (L : Submodule ℤ (κ → ℝ))
local notation "V" => ((ι ⊕ κ) → ℝ)
local notation "pi" => aU8 ι κ L
private def abNP : V →+ lY ι κ L where
  toFun := pi
  map_zero' := rfl
  map_add' _ _ := rfl
omit [Fintype ι] [Fintype κ] in
private theorem abNQ : Qg pi := by
  exact (continuous_pi fun i => continuous_apply (Sum.inl i)).prodMk
    (QuotientAddGroup.continuous_mk.comp
      (continuous_pi fun i => continuous_apply (Sum.inr i)))
variable {ι κ L} {β : Type*}
omit [Fintype κ] in
private theorem aex.abNR
    {d : β → Qb (lY ι κ L) (Fin 3 → ℝ)}
    (hd : aex ι κ L d) (x : V) :
    ∃ (i : β) (a : V ≃ᴬ[ℝ] (Fin 3 → ℝ)) (U : Set V),
      IsOpen U ∧ x ∈ U ∧ MapsTo pi U (d i).source ∧
      EqOn ((d i) ∘ pi) a U := by
  obtain ⟨i, hi⟩ := hd.domain.cover (pi x)
  obtain ⟨a0, ha0⟩ := hd.cMT i
  let c := (ContinuousLinearEquiv.sumPiEquivProdPi ℝ ι κ
    (fun _ => ℝ)).toContinuousAffineEquiv
  let a := a0.trans c.symm
  have ha (z : Fin 3 → ℝ) (hz : z ∈ (d i).target) : pi (a z) = (d i).symm z := by
    rw [ha0 z hz]
    rfl
  let z0 := d i (pi x)
  have hz0 : z0 ∈ (d i).target := (d i).mapsTo hi
  have hcenter : pi (a z0) = pi x := (ha z0 hz0).trans ((d i).left_inv hi)
  let b := a.trans (ContinuousAffineEquiv.constVAdd ℝ V (x - a z0))
  have hb (z : Fin 3 → ℝ) (hz : z ∈ (d i).target) : pi (b z) = (d i).symm z := by
    change abNP ι κ L ((x - a z0) + a z) = (d i).symm z
    rw [map_add, map_sub]
    change pi x - pi (a z0) + pi (a z) = (d i).symm z
    rw [hcenter, sub_self, zero_add, ha z hz]
  refine ⟨i, b.symm, b '' (d i).target,
    b.toHomeomorph.isOpenMap _ (d i).open_target, ?_, ?_, ?_⟩
  · refine ⟨z0, hz0, ?_⟩
    change (x - a z0) + a z0 = x
    abel
  · rintro _ ⟨z, hz, rfl⟩
    rw [hb z hz]
    exact (d i).mapsTo_symm hz
  · rintro _ ⟨z, hz, rfl⟩
    change d i (pi (b z)) = b.symm (b z)
    rw [hb z hz, (d i).right_inv hz, b.symm_apply_apply]
theorem aex.cxg
    {W : Type*} [Qa W] [Qc ℝ W] [FiniteDimensional ℝ W]
    {d : β → Qb (lY ι κ L) (Fin 3 → ℝ)}
    (hd : aex ι κ L d)
    {v : W → V} {S : Set W} (hv : fF v S) :
    e5 d (pi ∘ v) S := by
  obtain ⟨K, hK, rfl, hvK⟩ := hv
  have hv := hvK.afb hK
  refine ⟨(abNQ ι κ L).comp_continuousOn hv.continuousOn, ?_⟩
  intro x
  obtain ⟨i, a, U, hU, hxU, hUs, aae⟩ := hd.abNR (v x)
  let O : Set K.space := (fun y : K.space => v y) ⁻¹' U
  have hO : IsOpen O := hU.preimage
    (hv.continuousOn.comp_continuous continuous_subtype_val (fun y => y.property))
  obtain ⟨N, W0, hN, hNK, hW0, m6l, hWN, hNO⟩ :=
    K.a7f hK x hO hxU
  have hNU (y : W) (hy : y ∈ N.space) : v y ∈ U :=
    hNO (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy)
  refine ⟨i, N, W0, hN, hNK, hW0, m6l, hWN, ?_, ?_⟩
  · intro y hy
    exact hUs (hNU y hy)
  · apply ((hv.restrict N hN hNK).postcomp a.toContinuousAffineMap).congr
    intro y hy
    exact (aae (hNU y hy)).symm
theorem aex.abK0
    {d : β → Qb (lY ι κ L) (Fin 3 → ℝ)}
    (hd : aex ι κ L d)
    (p : Qb V V)
    (hp : k7 p.symm p.target)
    (Q : V ≃ₜ V) (hQ : fF Q (closedBall (0 : V) 1))
    (hQt : MapsTo Q (closedBall (0 : V) 1) p.target) :
    e5 d (pi ∘ p.symm ∘ Q) (closedBall (0 : V) 1) := by
  exact hd.cxg (hp.afH hQ hQt)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
noncomputable def a9F : (V2 × ℝ) ≃L[ℝ] (V2 × ℝ) :=
  (ContinuousLinearEquiv.refl ℝ V2).prodCongr
    (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ)
private theorem abK1 :
    a9F.symm '' (D2 ×ˢ Icc (-1 : ℝ) 1) = D2 ×ˢ Icc (-1 : ℝ) 1 := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    change q.1 ∈ D2 ∧ -q.2 ∈ Icc (-1 : ℝ) 1
    exact ⟨hq.1, by constructor <;> linarith [hq.2.1, hq.2.2]⟩
  · intro hp
    refine ⟨(p.1, -p.2), ⟨hp.1, ?_⟩, ?_⟩
    · constructor <;> linarith [hp.2.1, hp.2.2]
    · change (p.1, - -p.2) = p
      simp only [neg_neg, Prod.eta]
variable {E : Type*} [Qa E] [Qc ℝ E]
  {R D : Set E} {b : D2 ≃ₜ D}
namespace bRe
noncomputable def reflected (P : bRe R b) :
    bRe R b where
  map := P.map ∘ a9F
  afd := by
    have h := P.afd.b72 a9F.toContinuousAffineEquiv
    change fF (P.map ∘ a9F)
      (a9F.symm '' (D2 ×ˢ Icc (-1 : ℝ) 1)) at h
    rwa [abK1] at h
  injective := by
    intro p hp q hq he
    apply a9F.injective
    apply P.injective _ _ he
    · exact ⟨hp.1, by change -p.2 ∈ Icc (-1 : ℝ) 1; constructor <;> linarith [hp.2.1, hp.2.2]⟩
    · exact ⟨hq.1, by change -q.2 ∈ Icc (-1 : ℝ) 1; constructor <;> linarith [hq.2.1, hq.2.2]⟩
  inside := by
    intro p hp
    exact P.inside ⟨hp.1,
      by change -p.2 ∈ Icc (-1 : ℝ) 1; constructor <;> linarith [hp.2.1, hp.2.2]⟩
  proper := by
    intro p hp
    exact P.proper (a9F p) ⟨hp.1,
      by change -p.2 ∈ Icc (-1 : ℝ) 1; constructor <;> linarith [hp.2.1, hp.2.2]⟩
  central := by
    intro x
    change P.map ((x : V2), -(0 : ℝ)) = b x
    rw [neg_zero]
    exact P.central x
theorem rjW (P : bRe R b) :
    P.reflected.map '' (D2 ×ˢ Icc (0 : ℝ) 1) =
      P.map '' (D2 ×ˢ Icc (-1 : ℝ) 0) := by
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨(p.1, -p.2), ⟨hp.1, by constructor <;> linarith [hp.2.1, hp.2.2]⟩, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨(p.1, -p.2), ⟨hp.1, ?_⟩, ?_⟩
    · constructor <;> linarith [hp.2.1, hp.2.2]
    · change P.map (p.1, - -p.2) = P.map p
      simp only [neg_neg, Prod.eta]
theorem rjY (P : bRe R b) :
    P.reflected.map '' (D2 ×ˢ Ioo (-1 : ℝ) 1) =
      P.map '' (D2 ×ˢ Ioo (-1 : ℝ) 1) := by
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨(p.1, -p.2), ⟨hp.1, by constructor <;> linarith [hp.2.1, hp.2.2]⟩, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨(p.1, -p.2), ⟨hp.1, ?_⟩, ?_⟩
    · constructor <;> linarith [hp.2.1, hp.2.2]
    · change P.map (p.1, - -p.2) = P.map p
      simp only [neg_neg, Prod.eta]
theorem m5u (P : bRe R b) :
    P.map '' (D2 ×ˢ ({0} : Set ℝ)) = D := by
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    have ht : p.2 = 0 := hp.2
    have he : p = (p.1, (0 : ℝ)) := Prod.ext rfl ht
    rw [he, P.central ⟨p.1, hp.1⟩]
    exact (b ⟨p.1, hp.1⟩).property
  · intro y hy
    let x := b.symm ⟨y, hy⟩
    refine ⟨((x : V2), 0), ⟨x.property, rfl⟩, ?_⟩
    rw [P.central]
    exact congrArg Subtype.val (b.apply_symm_apply ⟨y, hy⟩)
theorem mLV (P : bRe R b) :
    (P.map '' (D2 ×ˢ Icc (0 : ℝ) 1)) ∩
      (P.map '' (D2 ×ˢ Icc (-1 : ℝ) 0)) = D := by
  have hp : D2 ×ˢ Icc (0 : ℝ) 1 ⊆ D2 ×ˢ Icc (-1 : ℝ) 1 := by
    intro p hp
    exact ⟨hp.1, by linarith [hp.2.1], hp.2.2⟩
  have hn : D2 ×ˢ Icc (-1 : ℝ) 0 ⊆ D2 ×ˢ Icc (-1 : ℝ) 1 := by
    intro p hp
    exact ⟨hp.1, hp.2.1, by linarith [hp.2.2]⟩
  rw [← P.injective.image_inter hp hn]
  have hset : (D2 ×ˢ Icc (0 : ℝ) 1) ∩ (D2 ×ˢ Icc (-1 : ℝ) 0) =
      D2 ×ˢ ({0} : Set ℝ) := by
    ext p
    constructor
    · intro hp
      exact ⟨hp.1.1, le_antisymm hp.2.2.2 hp.1.2.1⟩
    · rintro ⟨hp, ht⟩
      change p.2 = 0 at ht
      simp only [mem_inter_iff, mem_prod, mem_Icc, ht]
      exact ⟨⟨hp, by norm_num⟩, ⟨hp, by norm_num⟩⟩
  rw [hset, P.m5u]
variable [FiniteDimensional ℝ E]
theorem abK2 (P : bRe R b)
    {u v : ℝ} (huv : u < v) (hu : -1 ≤ u) (hv : v ≤ 1) :
    c8 (V2 × ℝ) (P.map '' (D2 ×ˢ Icc u v))
      (P.map '' ((Q2 ×ˢ Icc u v) ∪ (D2 ×ˢ {u, v}))) := by
  have hball := (arl (ι := Fin 2)).prod (aa2 huv)
  exact hball.aqT P.afd
    (fun p hp => ⟨hp.1, hu.trans hp.2.1, hp.2.2.trans hv⟩) P.injective
omit [FiniteDimensional ℝ E] in
theorem abK3 (P : bRe R b)
    {u v : ℝ} (hu : -1 ≤ u) (hv : v ≤ 1) :
    (P.map '' (D2 ×ˢ Icc u v)) ∩ frontier R ⊆
      P.map '' ((Q2 ×ˢ Icc u v) ∪ (D2 ×ˢ {u, v})) := by
  rintro y ⟨⟨p, hp, rfl⟩, hy⟩
  have hpc : p ∈ D2 ×ˢ Icc (-1 : ℝ) 1 := ⟨hp.1, hu.trans hp.2.1, hp.2.2.trans hv⟩
  exact ⟨p, Or.inl ⟨(P.proper p hpc).mp hy, hp.2⟩, rfl⟩
end bRe
theorem abK4 {w : ℝ} (hw : 0 < w) :
    c8 (V2 × ℝ) (D2 ×ˢ Icc 0 w)
      ((D2 ×ˢ ({w} : Set ℝ)) ∪ ((D2 ×ˢ {0}) ∪ (Q2 ×ˢ Icc 0 w))) := by
  have h := (arl (ι := Fin 2)).prod (aa2 hw)
  have he : (Q2 ×ˢ Icc 0 w) ∪ (D2 ×ˢ ({0, w} : Set ℝ)) =
      (D2 ×ˢ ({w} : Set ℝ)) ∪ ((D2 ×ˢ {0}) ∪ (Q2 ×ˢ Icc 0 w)) := by
    ext p
    simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
    tauto
  rwa [he] at h
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY
theorem abJQ {ι : Type*} [Fintype ι]
    (A : (ι → ℝ) ≃ₜ (ι → ℝ))
    (hA : ∀ x, 2 ≤ ‖x‖ → A x = x)
    (P : Set (ι → ℝ)) (hP : (0 : ι → ℝ) ∈ interior P) :
    ∃ Q : (ι → ℝ) ≃ₜ (ι → ℝ),
      fF Q (closedBall (0 : ι → ℝ) 1) ∧
      (∀ x, 2 ≤ ‖x‖ → Q x = x) ∧
      MapsTo Q (closedBall (0 : ι → ℝ) 1) (A '' P) := by
  have hA0 : ‖A (0 : ι → ℝ)‖ < 2 := by
    by_contra h
    have hn : 2 ≤ ‖A (0 : ι → ℝ)‖ := le_of_not_gt h
    have heq : A (0 : ι → ℝ) = 0 := A.injective (hA _ hn)
    simp only [heq, norm_zero] at hn
    norm_num at hn
  obtain ⟨M, cEZ, hM0, iQn⟩ := qNG (A 0) hA0
  let U : Set (ι → ℝ) := M ⁻¹' (A '' interior P)
  have hU : IsOpen U := (A.isOpenMap _ isOpen_interior).preimage M.continuous
  have h0U : (0 : ι → ℝ) ∈ U := by
    change M 0 ∈ A '' interior P
    rw [hM0]
    exact mem_image_of_mem A hP
  obtain ⟨epsilon, hepsilon, hball⟩ := Metric.isOpen_iff.mp hU 0 h0U
  obtain ⟨r, H, hr, enj, byH, bk8, cAH⟩ :=
    abKG (ι := ι) epsilon hepsilon
  let Q := H.trans M
  have hHr (x : ι → ℝ) (hx : x ∈ closedBall (0 : ι → ℝ) 1) : ‖H x‖ ≤ r := by
    rw [bk8 x (mem_closedBall_zero_iff.mp hx), norm_smul, Real.norm_eq_abs,
      abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hx)
  have bBh : MapsTo Q (closedBall (0 : ι → ℝ) 1) (A '' P) := by
    intro x hx
    have hmem : H x ∈ U := hball (mem_ball_zero_iff.mpr ((hHr x hx).trans_lt byH))
    change M (H x) ∈ A '' P
    exact image_mono interior_subset hmem
  obtain ⟨_, S, _, _, _, e, ⟨f, ⟨K, hK, hKC, _⟩, _⟩, _⟩ :=
    (arl (ι := ι))
  let a : (ι → ℝ) →ᴬ[ℝ] (ι → ℝ) := r • ContinuousAffineMap.id ℝ (ι → ℝ)
  have ha : fF a (closedBall (0 : ι → ℝ) 1) := by
    rw [← hKC]
    exact (K.wY a).afb hK
  have hmap : MapsTo a (closedBall (0 : ι → ℝ) 1) (closedBall (0 : ι → ℝ) 2) := by
    intro x hx
    apply mem_closedBall_zero_iff.mpr
    change ‖r • x‖ ≤ 2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hx)).trans
      (enj.trans (by norm_num))
  have akn : fF Q (closedBall (0 : ι → ℝ) 1) :=
    (cEZ.comp ha hmap).congr (by
      intro x hx
      change M (r • x) = M (H x)
      rw [bk8 x (mem_closedBall_zero_iff.mp hx)])
  refine ⟨Q, akn, ?_, bBh⟩
  intro x hx
  change M (H x) = x
  rw [cAH x hx, iQn x hx]
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.a3B
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem abHJ
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {N T : Set E} (hNK : N ⊆ K.space) (hT : Qf T)
    (hTN : T ⊆ interior N) {a b : ℝ} (hab : a < b)
    (H : E × ℝ → E) (hH : fF H (N ×ˢ Icc a b))
    (hsupport : ∀ p ∈ N ×ˢ Icc a b, p.1 ∉ T → H p = p.1)
    (hinj : ∀ t ∈ Icc a b, InjOn (fun x => H (x, t)) N)
    (himage : ∀ t ∈ Icc a b, (fun x => H (x, t)) '' N = N)
    (t₀ : ℝ) (hstart : ∀ x ∈ N, H (x, t₀) = x) :
    ∃ e : (K.space ×ˢ Icc a b : Set (E × ℝ)) ≃ₜ (K.space ×ˢ Icc a b),
      e.f8 ∧
      (∀ p : (K.space ×ˢ Icc a b : Set (E × ℝ)),
        (e p : E × ℝ).2 = (p : E × ℝ).2) ∧
      (∀ p : (K.space ×ˢ Icc a b : Set (E × ℝ)), (p : E × ℝ).1 ∈ N →
        (e p : E × ℝ) = (H p, (p : E × ℝ).2)) ∧
      (∀ p : (K.space ×ˢ Icc a b : Set (E × ℝ)), (p : E × ℝ).1 ∉ T → e p = p) ∧
      ∀ p : (K.space ×ˢ Icc a b : Set (E × ℝ)), (p : E × ℝ).2 = t₀ → e p = p := by
  classical
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJI, _⟩, _⟩, _⟩ :=
    aa2 hab
  obtain ⟨R, hR, m3j, _⟩ := K.bwJ J hK hJ
  have hRC : R.space = K.space ×ˢ Icc a b := by rw [m3j, hJI]
  let rmR := (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap
  let sndA := (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap
  have abRW : fF (fun p : E × ℝ => p.1) (N ×ˢ Icc a b) := by
    obtain ⟨Q, hQ, hQN, _⟩ := hH
    exact ⟨Q, hQ, hQN, Q.wY rmR⟩
  have aWY := hH.sub abRW
  have hsub : N ×ˢ Icc a b ⊆ R.space := by
    rw [hRC]
    exact prod_mono hNK Subset.rfl
  have abRX (p : E × ℝ) (hp : p ∈ N ×ˢ Icc a b)
      (abY : p ∉ T ×ˢ Icc a b) : H p - p.1 = 0 := by
    rw [hsupport p hp (fun hx => abY ⟨hx, hp.2⟩), sub_self]
  obtain ⟨g, hg, hgeq, aLD, _⟩ :=
    aWY.iZn R hR hsub
      (hT.prod isCompact_Icc) abRX (isOpen_interior.prod isOpen_univ)
      (prod_mono hTN (subset_univ _))
  let F : E × ℝ → E × ℝ := fun p => (p.1 + g p, p.2)
  have hF : fF F (K.space ×ˢ Icc a b) := by
    rw [← hRC]
    exact (((R.wY rmR).afb hR).add hg).prod_mk
      ((R.wY sndA).afb hR)
  have fxW (p : E × ℝ) (hp : p ∈ K.space ×ˢ Icc a b) (hx : p.1 ∈ N) :
      F p = (H p, p.2) := by
    change (p.1 + g p, p.2) = (H p, p.2)
    rw [hgeq ⟨hx, hp.2⟩]
    change (p.1 + (H p - p.1), p.2) = (H p, p.2)
    have hsum : p.1 + (H p - p.1) = H p := by abel
    exact congrArg (fun x : E => (x, p.2)) hsum
  have dsw (p : E × ℝ) (hp : p ∈ K.space ×ˢ Icc a b) (hx : p.1 ∉ T) :
      F p = p := by
    have hg0 : g p = 0 := by
      by_cases hxN : p.1 ∈ N
      · rw [hgeq ⟨hxN, hp.2⟩]
        change H p - p.1 = 0
        rw [hsupport p ⟨hxN, hp.2⟩ hx, sub_self]
      · exact aLD p (fun hu => hxN (interior_subset hu.1))
    simp only [F, hg0, add_zero, Prod.mk.eta]
  have c4v {x : E} (hx : x ∉ N) : x ∉ T :=
    fun h => hx (interior_subset (hTN h))
  have awv : InjOn F (K.space ×ˢ Icc a b) := by
    rintro ⟨x, t⟩ hp ⟨y, s⟩ hq heq
    have hts : t = s := congrArg Prod.snd heq
    subst s
    by_cases hxN : x ∈ N
    · by_cases hyN : y ∈ N
      · rw [fxW _ hp hxN, fxW _ hq hyN] at heq
        exact congrArg (fun x : E => (x, t)) (hinj t hp.2 hxN hyN (congrArg Prod.fst heq))
      · rw [fxW _ hp hxN, dsw _ hq (c4v hyN)] at heq
        exact (hyN ((himage t hp.2).subset ⟨x, hxN, congrArg Prod.fst heq⟩)).elim
    · by_cases hyN : y ∈ N
      · rw [dsw _ hp (c4v hxN), fxW _ hq hyN] at heq
        exact (hxN ((himage t hq.2).subset ⟨y, hyN, (congrArg Prod.fst heq).symm⟩)).elim
      · rw [dsw _ hp (c4v hxN), dsw _ hq (c4v hyN)] at heq
        exact heq
  have bhU : F '' (K.space ×ˢ Icc a b) = K.space ×ˢ Icc a b := by
    apply Subset.antisymm
    · rintro p ⟨⟨x, t⟩, hp, rfl⟩
      by_cases hxN : x ∈ N
      · rw [fxW _ hp hxN]
        exact ⟨hNK ((himage t hp.2).subset ⟨x, hxN, rfl⟩), hp.2⟩
      · rwa [dsw _ hp (c4v hxN)]
    · rintro ⟨y, t⟩ hp
      by_cases hyN : y ∈ N
      · obtain ⟨x, hx, hxy⟩ := (himage t hp.2).symm.subset hyN
        change H (x, t) = y at hxy
        have hxp : (x, t) ∈ K.space ×ˢ Icc a b := ⟨hNK hx, hp.2⟩
        refine ⟨(x, t), hxp, ?_⟩
        rw [fxW _ hxp hx, hxy]
      · exact ⟨(y, t), hp, dsw _ hp (c4v hyN)⟩
  obtain ⟨e, he, heval⟩ := hF.akI awv
  let E' := e.trans (Homeomorph.setCongr bhU)
  have hE : E'.f8 := he.setCongr rfl bhU
  have aZA (p : (K.space ×ˢ Icc a b : Set (E × ℝ))) :
      (E' p : E × ℝ) = F p := heval p
  refine ⟨E', hE, ?_, ?_, ?_, ?_⟩
  · intro p
    simpa only [F] using congrArg Prod.snd (aZA p)
  · intro p hp
    exact (aZA p).trans (fxW p p.property hp)
  · intro p hp
    exact Subtype.ext ((aZA p).trans (dsw p p.property hp))
  · intro p hp
    apply Subtype.ext
    rw [aZA]
    by_cases hxN : (p : E × ℝ).1 ∈ N
    · rw [fxW p p.property hxN]
      have hHp : H (p : E × ℝ) = (p : E × ℝ).1 := by
        have hpair : (p : E × ℝ) = ((p : E × ℝ).1, t₀) := Prod.ext rfl hp
        rw [hpair]
        exact hstart _ hxN
      rw [hHp]
    · exact dsw p p.property (c4v hxN)
end PoincareMT.aY.a3B
end
section
open Set Geometry aoI
namespace Set
variable {X : Type*} [Qa X] [Qc ℝ X]
  [FiniteDimensional ℝ X]
theorem c8.abFd {s u b c d q : Set X}
    (hs : c8 ((ℝ × ℝ) × ℝ) s (b ∪ d))
    (hu : c8 ((ℝ × ℝ) × ℝ) u (c ∪ d))
    (hb : c8 (ℝ × ℝ) b q) (hc : c8 (ℝ × ℝ) c q)
    (hbd : b ∩ d = q) (hcd : c ∩ d = q) (hsu : s ∩ u = d)
    (e : d ≃ₜ disk) (he : e.f8)
    (hq : ∀ x : d, (x : X) ∈ q ↔ (e x : (ℝ × ℝ) × ℝ) ∈ rim) :
    c8 ((ℝ × ℝ) × ℝ) (s ∪ u) (b ∪ c) := by
  have hpos := eBN (h := 1) (Or.inl rfl)
  have hneg := eBN (h := -1) (Or.inr rfl)
  have hpi : cap 1 ∩ disk = rim := e4i one_ne_zero
  have hni : cap (-1) ∩ disk = rim := e4i (by norm_num)
  obtain ⟨H, hH, hHd, hHb, hHD⟩ := hs.c42 hpos
    hb (dtJ 1) hbd hpi e he hq
  obtain ⟨G, hG, hGd, hGc, _⟩ := hu.c42 hneg
    hc (dtJ (-1)) hcd hni e he hq
  have adq (x : s) : (x : X) ∈ u ↔
      (H x : (ℝ × ℝ) × ℝ) ∈ aqr (-1) := by
    have hx : (x : X) ∈ u ↔ (x : X) ∈ d := by
      rw [← hsu]
      simp only [mem_inter_iff, x.property, true_and]
    have hy : (H x : (ℝ × ℝ) × ℝ) ∈ disk ↔
        (H x : (ℝ × ℝ) × ℝ) ∈ aqr (-1) := by
      rw [← m7k]
      simp only [mem_inter_iff, (H x).property, true_and]
    exact hx.trans ((hHD x).trans hy)
  have hagree (x : X) (hxs : x ∈ s) (hxu : x ∈ u) :
      (H ⟨x, hxs⟩ : (ℝ × ℝ) × ℝ) = G ⟨x, hxu⟩ := by
    have hxd : x ∈ d := hsu ▸ And.intro hxs hxu
    exact (congrArg (fun y : aqr 1 => (y : (ℝ × ℝ) × ℝ)) (hHd ⟨x, hxd⟩)).trans
      (congrArg (fun y : aqr (-1) => (y : (ℝ × ℝ) × ℝ)) (hGd ⟨x, hxd⟩)).symm
  obtain ⟨E, hE, hEH, hEG⟩ := Homeomorph.a8h H G hH hG adq hagree
  have ht : c8 ((ℝ × ℝ) × ℝ)
      (aqr 1 ∪ aqr (-1)) (cap 1 ∪ cap (-1)) := by
    rw [← rmU]
    exact abSn
  have hbs : b ⊆ s := fun _ hx => hs.1 (Or.inl hx)
  have hcu : c ⊆ u := fun _ hx => hu.1 (Or.inl hx)
  have hP : cap 1 ⊆ aqr 1 := fun _ hx => hpos.1 (Or.inl hx)
  have hN : cap (-1) ⊆ aqr (-1) := fun _ hx => hneg.1 (Or.inl hx)
  apply ht.bnm (union_subset_union hbs hcu) E hE
  intro x
  rcases x.property with hxs | hxu
  · have hval : (E x : (ℝ × ℝ) × ℝ) = H ⟨x, hxs⟩ := hEH ⟨x, hxs⟩
    rw [hval]
    exact (fuZ hcu hb.1 hsu hcd hxs).trans
      ((hHb ⟨x, hxs⟩).trans
        (fuZ hN (dtJ 1).1
          m7k hni (H ⟨x, hxs⟩).property).symm)
  · have hval : (E x : (ℝ × ℝ) × ℝ) = G ⟨x, hxu⟩ := hEG ⟨x, hxu⟩
    rw [hval, union_comm b c, union_comm (cap 1) (cap (-1))]
    have hus : u ∩ s = d := by rwa [inter_comm]
    have hnp : aqr (-1) ∩ aqr 1 = disk := by rw [inter_comm, m7k]
    exact (fuZ hbs hc.1 hus hbd hxu).trans
      ((hGc ⟨x, hxu⟩).trans
        (fuZ hP (dtJ (-1)).1
          hnp hpi (G ⟨x, hxu⟩).property).symm)
end Set
end
section
open Set Metric Geometry
namespace PoincareMT.aY
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {L : Submodule ℤ (κ → ℝ)} [Qh L]
  {α : Type*}
  {d : α → Qb (lY ι κ L) (Fin 3 → ℝ)}
  {S : Set (lY ι κ L)}
theorem oG.abO5
    (s : oG d S) (hd : aex ι κ L d) :
    ∃ (T : Set ((ι → ℝ) × (κ → ℝ)))
      (l : sphere (0 : Fin 3 → ℝ) 1 ≃ₜ T),
      l.f8 ∧ ∀ x,
        ((l x : (ι → ℝ) × (κ → ℝ)).1,
          QuotientAddGroup.mk (l x : (ι → ℝ) × (κ → ℝ)).2) =
            (s.parametrization x : lY ι κ L) := by
  classical
  obtain ⟨l, gXt, hl⟩ := s.iMS ι κ L
  let : CompactSpace (sphere (0 : Fin 3 → ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let h := (l.continuous.isClosedEmbedding gXt).isEmbedding.toHomeomorph
  let g : (Fin 3 → ℝ) → ((ι → ℝ) × (κ → ℝ)) := fun x =>
    if hx : x ∈ sphere (0 : Fin 3 → ℝ) 1 then l ⟨x, hx⟩ else 0
  have hg (x : sphere (0 : Fin 3 → ℝ) 1) : g x = l x := by
    simp only [g, dif_pos x.property]
  have bK4 : Qk g (sphere (0 : Fin 3 → ℝ) 1) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun x : sphere (0 : Fin 3 → ℝ) 1 => g x)
    rw [show (fun x : sphere (0 : Fin 3 → ℝ) 1 => g x) = l from funext hg]
    exact l.continuous
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨B, hB, hBs, _⟩, _⟩, _⟩ :=
    (arl : c8 (Fin 3 → ℝ)
      (closedBall (0 : Fin 3 → ℝ) 1) (sphere (0 : Fin 3 → ℝ) 1))
  let K := B.aVZ (closedBall (0 : Fin 3 → ℝ) 1)
  have hK : K.faces.Finite := B.a8i _ hB
  have hKs : K.space = sphere (0 : Fin 3 → ℝ) 1 := by
    rw [B.a8j isClosed_closedBall (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hBs,
      frontier_closedBall _ one_ne_zero]
  have abw : fF g (sphere (0 : Fin 3 → ℝ) 1) := by
    rw [← hKs]
    apply hd.a4T K hK s.map
      (by simpa only [hKs] using s.afd) g
      (by simpa only [hKs] using bK4)
    intro x hx
    have hxs : x ∈ sphere (0 : Fin 3 → ℝ) 1 := hKs ▸ hx
    rw [hg ⟨x, hxs⟩]
    exact (hl ⟨x, hxs⟩).trans (s.map_eq ⟨x, hxs⟩).symm
  refine ⟨range l, h, ⟨g, abw, fun x => (hg x).symm⟩, ?_⟩
  exact fun x => hl x
end PoincareMT.aY
end
section
open Set Geometry aoI
namespace Homeomorph
variable {E F : Type*}
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem f8.reY
    {S : Set E} {D : Set F} {e : S ≃ₜ frontier D} (he : e.f8)
    (hD : Qf D) (hcv : Convex ℝ D) (hne : (interior D).Nonempty)
    (hdim : Module.finrank ℝ F = 3) :
    ∃ f : S ≃ₜ frontier (aqr 1), f.f8 := by
  let : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨p, hp⟩ := (NormedSpace.sphere_nonempty (E := F) (x := (0 : F))).mpr
    (show (0 : ℝ) ≤ 1 from zero_le_one)
  obtain ⟨_, m1M, _⟩ := hD.gUs hcv hne
  let pD : frontier D := m1M.symm ⟨p, hp⟩
  have bjN := he.symm
  obtain ⟨_, ⟨KD, hKD, abPe, _⟩, _⟩ := bjN
  let cD : F ≃L[ℝ] (Fin 3 → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [hdim])
  obtain ⟨fD, hfD, _⟩ := KD.iXr
    hKD hD hcv hne abPe cD pD
  have hB := eBN (h := 1) (Or.inl rfl)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨KB, hKB, abPf, _⟩, _⟩, _⟩ := hB
  have hBcompact := cMf (h := 1) (Or.inl rfl)
  have koo := c43 (h := 1) (Or.inl rfl)
  have kcc : Convex ℝ (aqr 1) := by
    rw [cMe]
    simp only [ofPred_forall]
    exact convex_iInter fun i => (convex_Iic 0).affine_preimage (ci2 1 i)
  have hzero : (0 : (ℝ × ℝ) × ℝ) ∈ frontier (aqr 1) := by
    rw [fsS (Or.inl rfl)]
    apply Or.inr
    apply (gXu 0).mpr
    refine ⟨(b76 _).mp ?_, rfl⟩
    norm_num [avx]
  let cB : ((ℝ × ℝ) × ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  obtain ⟨fB, hfB, _⟩ :=
    (KB.aVZ (aqr 1)).iXr
      (KB.a8i _ hKB) hBcompact kcc koo
      (KB.a8j hBcompact.isClosed kcc koo abPf)
      cB ⟨0, hzero⟩
  exact ⟨e.trans (fD.trans fB.symm), he.trans (hfD.trans hfB.symm)⟩
end Homeomorph
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M38
theorem aaih {r : ℝ} (hr : 0 < r) (c : ℝ) :
    bM8 r c '' (Set.univ ×ˢ ({0} : Set ℝ)) = Metric.sphere 0 r := by
  ext x
  constructor
  · rintro ⟨⟨z, s⟩, ⟨_, hs⟩, rfl⟩
    have hs0 : s = 0 := hs
    simp [bM8, hs0, norm_smul, abs_of_pos hr]
  · intro hx
    have hnorm : ‖x‖ = r := by simpa only [Metric.mem_sphere, dist_zero_right] using hx
    refine ⟨(aAq x, 0), ⟨Set.mem_univ _, Set.mem_singleton _⟩, ?_⟩
    simpa [bM8, hnorm] using cLi x
variable {M : Type u} [Qd M]
  [Qi (Qe ℝ (Fin 3)) M]
  [Ql (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem aaii (N : d9 g) {x : M}
    (hx : x ∈ N.carrier) (hzero : (N.dD x).2 = 0) :
    x ∈ N.lK := by
  rw [N.amF]
  exact ⟨N.dD x, ⟨Set.mem_univ _, hzero⟩,
    aaij N hx⟩
variable {g₀ : k5} {K : agd}
  {I : aPV K g} (R : aCQ g₀ I)
theorem aaik {r : ℝ} (hr : 0 < r) (c : ℝ)
    (hball : g₀.metric.ball 0 (g₀.s9.radius + 4) = Metric.ball 0 r) :
    cwe R r c '' (Set.univ ×ˢ ({0} : Set ℝ)) = I.b9.lK := by
  change (R.bm5 ∘ R.at6 ∘ bM8 r c) '' _ = _
  rw [Set.image_comp, Set.image_comp, aaih hr c,
    qHE R hr hball (gQm _ hr hball)]
  exact R.b6U.image_image' (qHA I.b9)
theorem aail {r : ℝ} (hr : 0 < r)
    (hball : g₀.metric.ball 0 (g₀.s9.radius + 4) = Metric.ball 0 r)
    {y : R.output.carrier}
    (hy : y ∈ R.at6 '' Metric.ball 0 r)
    (ad6 : y ∈ R.collapse '' I.b9.region (-I.b9.epsilon⁻¹) 1) :
    R.bm5 y ∈ I.b9.region 0 I.b9.epsilon⁻¹ := by
  have hq := mAX R ad6
  have hmap : R.collapse (R.bm5 y) = y := by
    apply R.eUC
    obtain ⟨q, _, hq⟩ := ad6
    exact ⟨q, hq⟩
  have lU : y ∈ R.at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4) := by
    rwa [hball]
  have dPn : ¬ (I.b9.dD (R.bm5 y)).2 < 0 := by
    intro hneg
    have hout : y ∈ (closure (R.at6 ''
        g₀.metric.ball 0 (g₀.s9.radius + 4)))ᶜ := by
      rw [R.dqp]
      exact ⟨R.bm5 y, ⟨hq.1, hq.2.1, hneg⟩, hmap⟩
    exact hout (subset_closure lU)
  have hnzero : (I.b9.dD (R.bm5 y)).2 ≠ 0 := by
    intro hzero
    have agO := aaii I.b9 hq.1 hzero
    have cW : y ∈ frontier (R.at6 '' Metric.ball 0 r) := by
      rw [← hball, ← R.bTK]
      exact ⟨R.bm5 y, agO, hmap⟩
    have hopen := mAY R Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans (gQm _ hr hball))
    rw [hopen.frontier_eq] at cW
    exact cW.2 hy
  exact ⟨hq.1, lt_of_le_of_ne (le_of_not_gt dPn) (Ne.symm hnzero),
    (I.b9.aa3 _ hq.1).2.2⟩
theorem aaim {r c : ℝ} (hc : 0 < c) (hcr : c < r)
    (hdom : {x : cZ | r - c < ‖x‖ ∧ ‖x‖ < r + c} ⊆
      g₀.metric.ball 0 (g₀.s9.radius + 5) ∩
        R.at6 ⁻¹' (R.collapse '' I.b9.region (-I.b9.epsilon⁻¹) 1))
    (hball : g₀.metric.ball 0 (g₀.s9.radius + 4) = Metric.ball 0 r)
    {z : aZ} {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    cwe R r c (z, s) ∈ I.b9.region 0 I.b9.epsilon⁻¹ := by
  have hz : (z, s) ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 :=
    ⟨Set.mem_univ _, neg_one_lt_zero.trans hs.1, hs.2⟩
  apply aail R (hc.trans hcr) hball ?_
    (hdom (dXc hc hcr hz)).2
  refine Set.mem_image_of_mem R.at6 ?_
  rw [Metric.mem_ball, dist_zero_right, mAr hc hcr hz]
  have hcs : 0 < c * s := mul_pos hc hs.1
  linarith
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (i : Fin (F.event T hT).w6)
theorem qJ1 {r : ℝ} (hr : 0 < r) (c : ℝ)
    (hball : F.n5.metric.ball 0
      (F.n5.s9.radius + 4) = Metric.ball 0 r) :
    cUW F T hT i r c '' (Set.univ ×ˢ ({0} : Set ℝ)) =
      (F.event T hT).aaA.inverse '' ((F.event T hT).vP i).b9.lK := by
  change ((F.event T hT).aaA.inverse ∘ cwe _ r c) '' _ = _
  rw [Set.image_comp, aaik _ hr c hball]
theorem aahq {r c : ℝ} (hc : 0 < c) (hcr : c < r)
    (hdom : {x : cZ | r - c < ‖x‖ ∧ ‖x‖ < r + c} ⊆
      F.n5.metric.ball 0 (F.n5.s9.radius + 5) ∩
        ((F.event T hT).ah7 i).at6 ⁻¹'
          (((F.event T hT).ah7 i).collapse ''
            ((F.event T hT).vP i).b9.region
              (-((F.event T hT).vP i).b9.epsilon⁻¹) 1))
    (hball : F.n5.metric.ball 0
      (F.n5.s9.radius + 4) = Metric.ball 0 r) :
    Disjoint (cUW F T hT i r c '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1))
      (F.event T hT).acu := by
  apply Set.disjoint_left.mpr
  rintro x ⟨⟨z, s⟩, hs, rfl⟩ hx
  have hpos := aaim ((F.event T hT).ah7 i)
    hc hcr hdom hball (z := z) hs.2
  apply Set.disjoint_left.mp ((F.event T hT).dD1 i) hpos
  exact ⟨cUW F T hT i r c (z, s), hx,
    (F.event T hT).aaA.z7 (Set.mem_univ _)⟩
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
namespace PoincareMT.M38
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem aaj9
    {Q : Type*} [Qd Q] [Qi cZ Q] [T2Space Q]
    (c : PartialDiffeomorph CylModel (𝓡 3) e8 Q ∞)
    {δ R : ℝ} (hRδ : R < δ)
    (hc : c.source = univ ×ˢ Ioo (-δ) δ)
    (e : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞)
    (hfix : ∀ s : ℝ, R ≤ |s| → e s = s) :
    ∃ H : Diffeomorph (𝓡 3) (𝓡 3) Q Q ∞,
      (∀ (z : aZ) (s : ℝ), s ∈ Ioo (-δ) δ →
        H (c (z, s)) = c (z, e s)) ∧
      ∀ x : Q, x ∉ c '' (univ ×ˢ Icc (-R) R) → H x = x := by
  have dNg {z : e8} (hz : z ∈ c.source) : c.symm (c z) = z :=
    c.toPartialEquiv.left_inv hz
  have d39 {x : Q} (hx : x ∈ c.target) : c (c.symm x) = x :=
    c.toPartialEquiv.right_inv hx
  have ahM (s : ℝ) : e s ∈ Ioo (-δ) δ ↔ s ∈ Ioo (-δ) δ :=
    e.jKn
      (S := Ioo (-R) R) (U := Ioo (-δ) δ)
      (fun _ hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (fun t ht => hfix t (le_of_not_gt (fun h => ht (abs_lt.mp h)))) s
  let d := (Diffeomorph.refl (𝓡 2) aZ ∞).prodCongr e
  have hpres (z : e8) : d z ∈ c.source ↔ z ∈ c.source := by
    rw [hc]
    exact and_congr_right (fun _ => ahM z.2)
  have mCB {z : e8} (hz : z ∈ c.source) : d.symm z ∈ c.source := by
    apply (hpres (d.symm z)).mp
    rwa [d.apply_symm_apply]
  let V : Opens Q := ⟨c.target, c.open_target⟩
  let f : V → V := fun x =>
    ⟨c (d (c.symm x)), c.map_source ((hpres _).mpr (c.map_target x.property))⟩
  let g : V → V := fun x =>
    ⟨c (d.symm (c.symm x)), c.map_source (mCB (c.map_target x.property))⟩
  have hleft (x : V) : g (f x) = x := by
    apply Subtype.ext
    change c (d.symm (c.symm (c (d (c.symm x))))) = x.val
    rw [dNg (z := d (c.symm x)) ((hpres _).mpr (c.map_target x.property)),
      d.symm_apply_apply, d39 x.property]
  have hright (x : V) : f (g x) = x := by
    apply Subtype.ext
    change c (d (c.symm (c (d.symm (c.symm x))))) = x.val
    rw [dNg (z := d.symm (c.symm x)) (mCB (c.map_target x.property)),
      d.apply_symm_apply, d39 x.property]
  have hsmooth
      (D : Diffeomorph CylModel CylModel e8 e8 ∞)
      (hD : MapsTo D c.source c.source) :
      ContMDiff (𝓡 3) (𝓡 3) ∞
        (fun x : V => c (D (c.symm x))) := by
    intro x
    have hxs := c.map_target x.property
    have hi := (c.contMDiffOn_invFun.contMDiffAt
      (c.open_target.mem_nhds x.property)).comp x contMDiff_subtype_val.contMDiffAt
    exact (c.contMDiffOn_toFun.contMDiffAt (c.open_source.mem_nhds (hD hxs))).comp x
      (D.contMDiff.contMDiffAt.comp x hi)
  let F : Diffeomorph (𝓡 3) (𝓡 3) V V ∞ := {
    toFun := f
    invFun := g
    left_inv := hleft
    right_inv := hright
    contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff V f).mp
      (hsmooth d (fun _ hz => (hpres _).mpr hz))
    contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff V g).mp
      (hsmooth d.symm (fun _ hz => mCB hz)) }
  let K := c '' (univ ×ˢ Icc (-R) R)
  have aa9 : univ ×ˢ Icc (-R) R ⊆ c.source := by
    rw [hc]
    intro z hz
    exact ⟨mem_univ _, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hK : Qf K :=
    (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
      (c.contMDiffOn_toFun.continuousOn.mono aa9)
  have hKV : K ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact c.map_source (aa9 hz)
  have arE (x : V) (hx : x.val ∉ K) : F x = x := by
    have hout : R ≤ |(c.symm x).2| := by
      apply le_of_not_gt
      intro ht
      exact hx ⟨c.symm x, ⟨mem_univ _, (abs_le.mp ht.le)⟩,
        c.toPartialEquiv.right_inv x.property⟩
    apply Subtype.ext
    change c ((c.symm x).1, e (c.symm x).2) = x.val
    rw [hfix _ hout, Prod.eta, d39 x.property]
  obtain ⟨H, hH, auH⟩ := Diffeomorph.fZg V F hK hKV arE
  refine ⟨H, ?_, auH⟩
  intro z s hs
  have hzs : (z, s) ∈ c.source := hc.symm ▸ ⟨mem_univ _, hs⟩
  let x : V := ⟨c (z, s), c.map_source hzs⟩
  have h := hH x
  change H (c (z, s)) = c (d (c.symm (c (z, s)))) at h
  rwa [dNg hzs] at h
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
private instance cDL :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
attribute [local instance] gQa ka2
theorem aadO :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
      (Quotient.mk' : vG → akp) := by
  intro x
  let s := bJX.localInverseAt x
  refine ⟨{
    toPartialEquiv := s.symm.toPartialEquiv
    open_source := s.open_target
    open_target := s.open_source
    contMDiffOn_toFun := ?_
    contMDiffOn_invFun := qIh x }, ?_, ?_⟩
  · simpa only [s, OpenPartialHomeomorph.coe_toPartialEquiv,
      OpenPartialHomeomorph.symm_source,
      bJX.localInverseAt_symm]
      using qIi.contMDiffOn
        (s := (bJX.localInverseAt x).target)
  · exact bJX.self_mem_localInverseAt_target
  · intro y _
    exact (congrFun (bJX.localInverseAt_symm x) y).symm
@[instance_reducible]
noncomputable def f5e :
    Qi (Qe ℝ (Fin 3)) (ULift.{u} akp) where
  atlas := Set.range (fun p : akp =>
    (Homeomorph.toOpenPartialHomeomorph
      (Homeomorph.ulift : ULift.{u} akp ≃ₜ akp)).trans
        (chartAt (Qe ℝ (Fin 3)) p))
  chartAt p := (Homeomorph.toOpenPartialHomeomorph
    (Homeomorph.ulift : ULift.{u} akp ≃ₜ akp)).trans
      (chartAt (Qe ℝ (Fin 3)) p.down)
  mem_chart_source p := by
    refine ⟨Set.mem_univ p, ?_⟩
    change p.down ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) p.down).source
    exact mem_chart_source _ p.down
  chart_mem_atlas p := ⟨p.down, rfl⟩
theorem iLm :
    letI := f5e.{u}
    IsManifold (𝓡 3) ∞ (ULift.{u} akp) := by
  letI := f5e.{u}
  apply isManifold_of_contDiffOn (𝓡 3) ∞ (ULift.{u} akp)
  intro e e' he he'
  obtain ⟨p, rfl⟩ := he
  obtain ⟨p', rfl⟩ := he'
  have hc : ContMDiffOn (𝓡 3) (𝓡 3) ∞
      (chartAt (EuclideanSpace ℝ (Fin 3)) p')
      (chartAt (EuclideanSpace ℝ (Fin 3)) p').source := contMDiffOn_chart
  have hcs : ContMDiffOn (𝓡 3) (𝓡 3) ∞
      (chartAt (EuclideanSpace ℝ (Fin 3)) p).symm
      (chartAt (EuclideanSpace ℝ (Fin 3)) p).target := contMDiffOn_chart_symm
  simpa only [mfld_simps, Set.preimage_preimage, Function.comp_def,
    Homeomorph.apply_symm_apply] using (hc.comp' hcs).contDiffOn
attribute [local instance] f5e iLm
theorem qIj :
    ContMDiff (𝓡 3) (𝓡 3) ∞
      (ULift.down : ULift.{u} akp → akp) := by
  intro p
  apply contMDiffAt_iff_target.mpr
  refine ⟨continuous_uliftDown.continuousAt, ?_⟩
  exact contMDiffAt_extChartAt (I := 𝓡 3) (x := p)
theorem qIk :
    ContMDiff (𝓡 3) (𝓡 3) ∞
      (ULift.up : akp → ULift.{u} akp) := by
  intro p
  apply contMDiffAt_iff_target.mpr
  refine ⟨continuous_uliftUp.continuousAt, ?_⟩
  exact contMDiffAt_extChartAt (I := 𝓡 3) (x := p)
noncomputable def aadP :
    (ULift.{u} akp) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ akp where
  toEquiv := Equiv.ulift
  contMDiff_toFun := qIj
  contMDiff_invFun := qIk
noncomputable def cDQ :
    bMj (ULift.{u} akp) where
  cover := fun x => ULift.up (Quotient.mk' x)
  surjective := by
    intro p
    obtain ⟨x, hx⟩ := Quotient.mk_surjective p.down
    refine ⟨x, ?_⟩
    apply ULift.ext
    exact hx
  fibers := by
    intro x y
    change ULift.up (Quotient.mk' x : akp) = ULift.up (Quotient.mk' y) ↔ _
    rw [ULift.up.injEq]
    exact Quotient.eq
  aHq := by
    intro x
    exact (aadO x).comp
      (𝓡 3) (ULift.{u} akp)
      (aadP.symm.isLocalDiffeomorph (Quotient.mk' x))
theorem aadQ : CompactSpace akp := by
  infer_instance
theorem aadR : ConnectedSpace akp := by
  letI : ConnectedSpace vG := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ zero_le_one)
  infer_instance
theorem aadS : SecondCountableTopology akp :=
  isQuotientMap_quotient_mk'.secondCountableTopology iLn.isOpenMap
attribute [local instance] gQb aadQ aadR
  aadS
noncomputable def aTR : l5.{u} := by
  letI : MeasurableSpace (ULift.{u} akp) :=
    borel (ULift.{u} akp)
  exact {
    carrier := ULift.{u} akp
    topologicalSpace := inferInstance
    measurableSpace := inferInstance
    borelSpace := ⟨rfl⟩
    chartedSpace := f5e
    isManifold := iLm
    t2Space := inferInstance
    t3Space := inferInstance
    abd := Homeomorph.ulift.secondCountableTopology }
noncomputable def eBc : a4J aTR.{u} where
  metric := eBa cDQ
  connection := mAH cDQ
  compact := by
    letI : CompactSpace (ULift.{u} akp) :=
      Homeomorph.ulift.symm.surjective.compactSpace Homeomorph.ulift.symm.continuous
    change IsCompact (Set.univ : Set (ULift.{u} akp))
    exact isCompact_univ
  connected := by
    letI : ConnectedSpace (ULift.{u} akp) :=
      Homeomorph.ulift.symm.surjective.connectedSpace Homeomorph.ulift.symm.continuous
    change IsConnected (Set.univ : Set (ULift.{u} akp))
    exact isConnected_univ
  round := qG8 _ _
end PoincareMT.M38
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M38
variable {M : Type u} [Qd M]
  [Qi (Qe ℝ (Fin 3)) M]
  [Ql (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem aadB (x : M)
    (hx : Qf (connectedComponent x))
    (R : fhY g (connectedComponent x)) :
    (∃ kind, Nonempty (aDp kind (connectedComponent x))) ∨
      ∃ Q : bW5 g (connectedComponent x),
        Q.carrier = connectedComponent x := by
  cases R with
  | cRN kind as9 azi C _ an4 =>
    have heq := Set.Subset.antisymm
      (C.connected.subset_connectedComponent (an4 mem_connectedComponent)) an4
    exact Or.inl ⟨kind, ⟨heq ▸ C⟩⟩
  | cRO certificate kind C an4 =>
    have heq := Set.Subset.antisymm
      (C.connected.subset_connectedComponent (an4 mem_connectedComponent)) an4
    exact Or.inl ⟨kind, ⟨heq ▸ C⟩⟩
  | dCc C an4 =>
    exact (aadC x hx C an4).elim
  | dRQ C an4 =>
    exact (aadD x hx C an4).elim
  | iG C =>
    exact ((aadE x hx).false C).elim
  | fibration Q =>
    exact Or.inr ⟨Q, Set.Subset.antisymm
      (Q.connected.subset_connectedComponent (Q.aCA mem_connectedComponent))
      Q.aCA⟩
theorem aadA
    (N : aKf.{u}) (F : kW.{u}) (t : ℝ)
    (x : (F.slice t).carrier) (hx : Qf (connectedComponent x))
    (adh : ∀ y ∈ connectedComponent x,
      ajR F t y F.parameters.epsilon F.parameters.C)
    (hepsilon : F.parameters.epsilon ≤ N.l8) :
    (∃ kind, Nonempty (aDp kind (connectedComponent x))) ∨
    (∃ Q : bW5 (F.metric t) (connectedComponent x),
      Q.carrier = connectedComponent x) ∨
    (∃ Q : amn (F.metric t) F.parameters.epsilon,
      Q.carrier = connectedComponent x) := by
  rcases qGw N F t isConnected_connectedComponent adh hepsilon with
    ⟨H, hX, _, _, _, ⟨D⟩⟩ | ⟨Q, an4⟩ | ⟨Q, an4⟩
  · rcases aadB x hx (hX ▸ D.region) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have hconnected : IsConnected Q.carrier := by
      rw [Q.arX]
      exact isConnected_connectedComponent
    have heq := Set.Subset.antisymm
      (hconnected.subset_connectedComponent (an4 mem_connectedComponent)) an4
    rcases Q.topology with C | C
    · exact Or.inl ⟨.bFK, heq ▸ C⟩
    · exact Or.inl ⟨.boG, heq ▸ C⟩
  · have hconnected : IsConnected Q.carrier := by
      rw [Q.arX]
      exact isConnected_connectedComponent
    exact Or.inr (Or.inr ⟨Q, Set.Subset.antisymm
      (hconnected.subset_connectedComponent (an4 mem_connectedComponent)) an4⟩)
end PoincareMT.M38
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
variable {M : Type u} [Qd M] [MeasurableSpace M] [BorelSpace M]
  [Qi (Qe ℝ (Fin 3)) M]
  [Ql (𝓡 3) ∞ M] [T2Space M] [T3Space M]
  [SecondCountableTopology M]
  {N : aPs (M := M)}
noncomputable def z4h (I : bf9 N) :
    f2y I := by
  let L := z4d I
  let qCY := z4i I L
  let e := Classical.choose qCY
  have fO : ∀ e' : bpg I L, e.1 ≤ e'.1 :=
    Classical.choose_spec qCY
  let z4j := Classical.choice (z4k I L e)
  let R := z4l I L e fO z4j
  exact
    { cil := L
      gNv := R.count
      cim := R.index
      zun := R.index.bijective
      pieces := fun j => iKa I L (R.index j)
      gNz := fun _ => rfl
      qni := fun j => (R.index j).2.2
      moM := qCZ I L
      zuo := fun e' i hi =>
        z4e I L e' i (qCZ I L e' i hi)
      assembly := R.assembly
      j46 := I.global.certificate.flow.daV
      iGF := z4m I }
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT.Topology.Surface.afO
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [Qi (Qe ℝ (Fin 2)) M] [Ql (𝓡 2) ∞ M]
  (D : afO (M := M))
  (chart : D.regions → D.centers) (cut : D.ajr → Bool → ℝ)
  (S : ∀ p : D.aoB,
    D.aGE p.1.2 p.1.1
      (chartAt (Qe ℝ (Fin 2)) (chart p.1.1 : M)).symm
      (cut p.1.2 false) (1 - cut p.1.2 true))
abbrev aGD := Σ p : D.aoB, Fin (S p).count
def elg (i j : D.aGD chart cut S) : Prop :=
  i.1.1.2 ≠ j.1.1.2 ∨ (i.1 = j.1 ∧
    (i.2.val + 1 < j.2.val ∨ j.2.val + 1 < i.2.val))
omit [T2Space M] in
theorem adO7
    (j8 : ∀ e t, cut e t ∈ Ioo (0 : ℝ) (1 / 3))
    (i j : D.aGD chart cut S)
    (hij : D.elg chart cut S i j) :
    Disjoint ((S i.1).c8s i.2) ((S j.1).c8s j.2) := by
  rcases i with ⟨p, i⟩
  rcases j with ⟨q, j⟩
  rcases hij with hne | ⟨hpq, o8⟩
  · exact D.r4i chart j8 S hne i j
  · dsimp at hpq
    subst q
    rcases o8 with o8 | o8
    · exact (S p).r4h o8
    · exact ((S p).r4h o8).symm
theorem adJt
    (j8 : ∀ e t, cut e t ∈ Ioo (0 : ℝ) (1 / 3))
    (aWZ aVw : D.aoB → Qe ℝ (Fin 2))
    (K : ∀ p, (S p).aPD (aWZ p) (aVw p))
    (bound : ∀ p, Fin (S p).count → ℝ) (hbound : ∀ p i, 0 < bound p i) :
    ∃ δ > 0,
      (∀ p i, δ ≤ bound p i ∧ δ ≤ ((K p).atz i).radius ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, |z| < δ →
          (t, z) ∈ (((S p).piece i).strip ((K p).atz i)).source ∧
          (((S p).piece i).strip ((K p).atz i) (t, z) ∈
            acU D.centers D.radius ↔ z = 0) ∧
          (((S p).piece i).strip ((K p).atz i) (t, z) ∈ connectedComponentIn
            (acU D.centers D.radius)ᶜ p.1.1 ↔ 0 < z) ∧
          (0 ≤ z → ((S p).piece i).strip ((K p).atz i) (t, z) ∈ closure (connectedComponentIn
            (acU D.centers D.radius)ᶜ p.1.1))) ∧
      (∀ p (i j : Fin (S p).count), i.succ = j.castSucc →
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
          ∀ z w : ℝ, |z| < δ → |w| < δ →
            ((S p).piece i).strip ((K p).atz i) (t, z) =
              ((S p).piece j).strip ((K p).atz j) (s, w) → t = 1 ∧ s = 0) ∧
      ∀ i j : D.aGD chart cut S,
        D.elg chart cut S i j →
          Disjoint
            (((S i.1).piece i.2).strip ((K i.1).atz i.2) '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-δ) δ))
            (((S j.1).piece j.2).strip ((K j.1).atz j.2) '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-δ) δ)) := by
  classical
  choose width hpos wD fAo using
    fun p => (K p).adOV (bound p) (hbound p)
  let F := fun i : D.aGD chart cut S =>
    ((S i.1).piece i.2).strip ((K i.1).atz i.2)
  have mJ (i : D.aGD chart cut S) :
      ∀ t ∈ Icc (0 : ℝ) 1, (t, (0 : ℝ)) ∈ (F i).source :=
    fun _ ht => ((S i.1).piece i.2).kQ2
      ((K i.1).atz i.2) ((S i.1).aAR i.2) ht
  have hbase (i j : D.aGD chart cut S)
      (hij : D.elg chart cut S i j) :
      Disjoint ((fun t => F i (t, 0)) '' Icc (0 : ℝ) 1)
        ((fun t => F j (t, 0)) '' Icc (0 : ℝ) 1) := by
    rw [show (fun t => F i (t, 0)) '' Icc (0 : ℝ) 1 = (S i.1).c8s i.2 from
      ((S i.1).piece i.2).gps ((K i.1).atz i.2) ((S i.1).aAR i.2)]
    rw [show (fun t => F j (t, 0)) '' Icc (0 : ℝ) 1 = (S j.1).c8s j.2 from
      ((S j.1).piece j.2).gps ((K j.1).atz j.2) ((S j.1).aAR j.2)]
    exact D.adO7 chart cut S j8 i j hij
  obtain ⟨δ, hδ, hle, _, aDB⟩ := oDq F mJ
    (D.elg chart cut S) hbase
    (fun i => width i.1) (fun i => hpos i.1)
  have hδp (p : D.aoB) : δ ≤ width p := hle ⟨p, (S p).asn⟩
  refine ⟨δ, hδ, ?_, ?_, aDB⟩
  · intro p i
    refine ⟨(hδp p).trans (wD p i).1, (hδp p).trans (wD p i).2.1, ?_⟩
    exact fun t ht z hz => (wD p i).2.2 t ht z (hz.trans_le (hδp p))
  · intro p i j hij t ht s hs z w hz hw heq
    exact fAo p i j hij t ht s hs z w
      (hz.trans_le (hδp p)) (hw.trans_le (hδp p)) heq
end PoincareMT.Topology.Surface.afO
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT.Topology.Surface.afO
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [Qi (Qe ℝ (Fin 2)) M] [Ql (𝓡 2) ∞ M]
  {D : afO (M := M)} {e : D.ajr} {R : D.regions}
  {C : Qb (Qe ℝ (Fin 2)) M} {a b : ℝ}
omit [T2Space M] [Qi (Qe ℝ (Fin 2)) M] [Ql (𝓡 2) ∞ M] in
private theorem r4j
    (L : Qe ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ)) (q v : ℝ × ℝ) (r : ℝ) :
    (fun z : ℝ × ℝ => cy1 C L (m8.symm z)) ''
      segment ℝ q (q + r • v) = C '' segment ℝ (L.symm q) (L.symm q + r • L.symm v) := by
  have he : (fun z : ℝ × ℝ => cy1 C L (m8.symm z)) =
      C ∘ L.symm := by
    funext z
    rw [d4B, m8.apply_symm_apply]
    rfl
  rw [he]
  change (fun z => C (L.symm z)) '' segment ℝ q (q + r • v) = _
  rw [← image_image (g := C) (f := L.symm)]
  apply congrArg (fun s => C '' s)
  change L.symm.toLinearMap.toAffineMap '' segment ℝ q (q + r • v) = _
  rw [image_segment]
  simp only [LinearMap.coe_toAffineMap, map_add, map_smul]
  rfl
omit [T2Space M] [Qi (Qe ℝ (Fin 2)) M] [Ql (𝓡 2) ∞ M] in
private theorem r4k (p d : Qe ℝ (Fin 2))
    {r : ℝ} (hr : 0 ≤ r) :
    C '' segment ℝ p (p + r • d) = (fun t : ℝ => C (p + t • d)) '' Icc (0 : ℝ) r := by
  have hs : (fun t : ℝ => p + t • d) '' Icc (0 : ℝ) r = segment ℝ p (p + r • d) := by
    calc
      _ = (AffineMap.lineMap p (p + d)) '' segment ℝ (0 : ℝ) r := by
        rw [segment_eq_Icc hr]
        congr 1
        funext t
        simp [AffineMap.lineMap_apply, add_comm]
      _ = _ := by
        rw [image_segment]
        simp [AffineMap.lineMap_apply, add_comm]
  rw [← hs, image_image]
namespace aE6.azF
variable {G : D.aE6 e R C a b} {ua wa ub wb : ℝ}
  {P : aF9 G.lower (G.parameter a) (G.parameter b) ua wa ub wb}
  {δ ra rb : ℝ} (B : G.azF P δ ra rb)
omit [T2Space M] in
theorem cGN (hab : a ≤ b) :
    (fun z => G.strip P (0, z)) '' Icc (0 : ℝ) (B.faces.height 0) =
      C '' segment ℝ (C.symm ((D.edge e.1 e.2).map a))
        (C.symm ((D.edge e.1 e.2).map a) + ra • G.frame.symm (ua, wa)) := by
  have hmap : (fun z => G.strip P (0, z)) =
      fun z => B.faces.coordinates (m8.symm (0, z)) :=
    funext (fun z => (B.bLe (0, z)).symm)
  have hbase : G.frame.symm (G.parameter a, G.lower (G.parameter a)) =
      C.symm ((D.edge e.1 e.2).map a) := by
    have h := congrArg G.frame.symm (G.cYV a
      (G.bEW (left_mem_Icc.mpr hab)))
    simpa only [G.frame.symm_apply_apply] using h.symm
  rw [hmap, B.faces.cGN, ajc.akV]
  have he : (G.parameter a + ra * ua, G.lower (G.parameter a) + ra * wa) =
      (G.parameter a, G.lower (G.parameter a)) + ra • (ua, wa) := by
    ext <;> simp [smul_eq_mul]
  rw [he, r4j, hbase]
omit [T2Space M] in
theorem ho7 (hab : a ≤ b) :
    B.faces.akV = C '' segment ℝ (C.symm ((D.edge e.1 e.2).map a))
      (C.symm ((D.edge e.1 e.2).map a) + ra • G.frame.symm (ua, wa)) := by
  rw [← B.cGN hab, ← B.faces.cGN]
  exact image_congr (fun z _ => B.bLe (0, z))
omit [T2Space M] in
theorem gpq (hab : a ≤ b) :
    B.faces.akV = (fun t : ℝ =>
      C (C.symm ((D.edge e.1 e.2).map a) + t • G.frame.symm (ua, wa))) '' Icc (0 : ℝ) ra := by
  rw [B.ho7 hab, r4k _ _ B.faces.dNY.le]
omit [T2Space M] in
theorem cyZ (hab : a ≤ b) :
    (fun z => G.strip P (1, z)) '' Icc (0 : ℝ) (B.faces.height 1) =
      C '' segment ℝ (C.symm ((D.edge e.1 e.2).map b))
        (C.symm ((D.edge e.1 e.2).map b) + rb • G.frame.symm (ub, wb)) := by
  have hmap : (fun z => G.strip P (1, z)) =
      fun z => B.faces.coordinates (m8.symm (1, z)) :=
    funext (fun z => (B.bLe (1, z)).symm)
  have hbase : G.frame.symm (G.parameter b, G.lower (G.parameter b)) =
      C.symm ((D.edge e.1 e.2).map b) := by
    have h := congrArg G.frame.symm (G.cYV b
      (G.bEW (right_mem_Icc.mpr hab)))
    simpa only [G.frame.symm_apply_apply] using h.symm
  rw [hmap, B.faces.cyZ, ajc.ajW]
  have he : (G.parameter b + rb * ub, G.lower (G.parameter b) + rb * wb) =
      (G.parameter b, G.lower (G.parameter b)) + rb • (ub, wb) := by
    ext <;> simp [smul_eq_mul]
  rw [he, r4j, hbase]
omit [T2Space M] in
theorem ho6 (hab : a ≤ b) :
    B.faces.ajW = C '' segment ℝ (C.symm ((D.edge e.1 e.2).map b))
      (C.symm ((D.edge e.1 e.2).map b) + rb • G.frame.symm (ub, wb)) := by
  rw [← B.cyZ hab, ← B.faces.cyZ]
  exact image_congr (fun z _ => B.bLe (1, z))
omit [T2Space M] in
theorem gpr (hab : a ≤ b) :
    B.faces.ajW = (fun t : ℝ =>
      C (C.symm ((D.edge e.1 e.2).map b) + t • G.frame.symm (ub, wb))) '' Icc (0 : ℝ) rb := by
  rw [B.ho6 hab, r4k _ _ B.faces.erL.le]
omit [T2Space M] in
theorem kAm :
    B.faces.carrier ⊆ G.strip P '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-δ) δ) := by
  have hδ : 0 < δ := (B.cxD (by simp : (0 : ℝ) ∈ Icc 0 1)).1.trans
    (B.cxD (by simp : (0 : ℝ) ∈ Icc 0 1)).2
  refine B.adOR.trans (image_mono ?_)
  intro q hq
  exact ⟨hq.1, (neg_neg_of_pos hδ).trans_le hq.2.1, hq.2.2⟩
end aE6.azF
omit [Qd M] [T2Space M] [Qi (Qe ℝ (Fin 2)) M]
  [Ql (𝓡 2) ∞ M] in
private theorem i8n (F : ℝ × ℝ → M) (h : ℝ → ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    F '' ({q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ h q.1} ∩
      {q | q.1 = t}) = (fun z => F (t, z)) '' Icc (0 : ℝ) (h t) := by
  ext p
  constructor
  · rintro ⟨⟨s, z⟩, ⟨⟨_, hz⟩, hst⟩, rfl⟩
    dsimp at hst hz
    subst s
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(t, z), ⟨⟨ht, hz⟩, rfl⟩, rfl⟩
namespace aGE.aPD
variable {S : D.aGE e R C a b}
  {aWZ aVw : Qe ℝ (Fin 2)} (K : S.aPD aWZ aVw)
  {δ r : ℝ}
  (B : ∀ i : Fin S.count, (S.piece i).azF (K.atz i) δ r r)
omit [T2Space M] in
theorem nwX (i j : Fin S.count) (hij : i.succ = j.castSucc)
    (aDB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ z w : ℝ, |z| < δ → |w| < δ →
        (S.piece i).strip (K.atz i) (t, z) =
          (S.piece j).strip (K.atz j) (s, w) → t = 1 ∧ s = 0) :
    (B i).faces.carrier ∩ (B j).faces.carrier =
      C '' segment ℝ (C.symm ((D.edge e.1 e.2).map (S.cut i.succ)))
        (C.symm ((D.edge e.1 e.2).map (S.cut i.succ)) + r • K.direction i.succ) := by
  rw [(B i).c8o, (B j).c8o]
  apply jwU
  · intro q hq v hv heq
    have a9a : |q.2| < δ := by
      rw [abs_of_nonneg hq.2.1]
      exact hq.2.2.trans_lt ((B i).cxD hq.1).2
    have iIV : |v.2| < δ := by
      rw [abs_of_nonneg hv.2.1]
      exact hv.2.2.trans_lt ((B j).cxD hv.1).2
    exact aDB q.1 hq.1 v.1 hv.1 q.2 v.2 a9a iIV heq
  · rw [i8n _ _ (by simp), (B i).cyZ (S.aAR i).le]
    simp only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply]
  · rw [i8n _ _ (by simp), (B j).cGN (S.aAR j).le]
    simp only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply, hij]
end aGE.aPD
end PoincareMT.Topology.Surface.afO
end
section
open Set
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT.Topology.Surface.afO.aE6
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [Qi (Qe ℝ (Fin 2)) M] [Ql (𝓡 2) ∞ M]
  {D : afO (M := M)} {e : D.ajr} {R : D.regions}
  {C : Qb (Qe ℝ (Fin 2)) M} {a b : ℝ}
  {G : D.aE6 e R C a b}
  {ua wa ub wb δ ra rb : ℝ}
  {P : aF9 G.lower (G.parameter a) (G.parameter b) ua wa ub wb}
  (B : G.azF P δ ra rb)
omit [T2Space M]
theorem azF.r4g (hab : a < b) :
    (D.edge e.1 e.2).map '' Icc a b ⊆ B.faces.carrier := by
  rw [← G.gps P hab, B.c8o]
  rintro p ⟨t, ht, rfl⟩
  exact ⟨(t, 0), ⟨ht, le_rfl, (B.cxD ht).1.le⟩, rfl⟩
theorem azF.adJD
    (wD : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, 0 ≤ z → z < δ →
      G.strip P (t, z) ∈ closure (connectedComponentIn
        (acU D.centers D.radius)ᶜ R)) :
    B.faces.carrier ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ R) := by
  rw [B.c8o]
  rintro p ⟨⟨t, z⟩, ⟨ht, hz, hzh⟩, rfl⟩
  exact wD t ht z hz (hzh.trans_lt (B.cxD ht).2)
theorem azF.kzK (hab : a < b)
    (hzero : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, 0 ≤ z → z < δ →
      (G.strip P (t, z) ∈ acU D.centers D.radius ↔ z = 0)) :
    B.faces.carrier ∩ acU D.centers D.radius =
      (D.edge e.1 e.2).map '' Icc a b := by
  apply Subset.antisymm
  · rintro p ⟨hp, hK⟩
    rw [B.c8o] at hp
    obtain ⟨⟨t, z⟩, ⟨ht, hz, hzh⟩, rfl⟩ := hp
    have hz0 := (hzero t ht z hz (hzh.trans_lt (B.cxD ht).2)).mp hK
    subst z
    rw [← G.gps P hab]
    exact ⟨t, ht, rfl⟩
  · intro p hp
    refine ⟨B.r4g hab hp, ?_⟩
    rw [← G.gps P hab] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    exact (hzero t ht 0 le_rfl ((B.cxD ht).1.trans (B.cxD ht).2)).mpr rfl
end PoincareMT.Topology.Surface.afO.aE6
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology Manifold
open Poincare.Topology.Plane.Curves
namespace PoincareMT.Topology.Surface
private theorem adQt
    {d : ℝ × ℝ} {h' : ℝ} (hd : d ≠ 0)
    (ℓ : (ℝ × ℝ) →L[ℝ] ℝ) (hℓ : ℓ (1, h') ≠ 0) (hker : ℓ d = 0) :
    d.2 - h' * d.1 ≠ 0 := by
  intro he
  have dyS : d = d.1 • ((1 : ℝ), h') := by
    ext <;> simp only [Prod.smul_mk, smul_eq_mul, mul_one]
    linarith
  have hmul : d.1 * ℓ (1, h') = 0 := by
    rw [← smul_eq_mul, ← map_smul, ← dyS]
    exact hker
  have hd1 : d.1 = 0 := (mul_eq_zero.mp hmul).resolve_right hℓ
  apply hd
  rw [dyS, hd1, zero_smul]
namespace aeO.aqm
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [Qi (Qe ℝ (Fin 2)) M] [Ql (𝓡 2) ∞ M]
  {r : M → ℝ} {p : M} {P : aeO r p}
  {x : Bool × Bool → M} (B : aqm P x)
noncomputable def bzZ (s : Bool × Bool) (vertical : Bool) :
    Qe ℝ (Fin 2) :=
  if vertical then B.aC0 s (0, B.scale)
  else B.aC0 s (B.scale, 0)
noncomputable def bsH (s : Bool × Bool) (vertical : Bool) :
    Qe ℝ (Fin 2) :=
  if vertical then B.aC0 s (B.scale, 0) - B.aC0 s (0, B.scale)
  else B.aC0 s (0, B.scale) - B.aC0 s (B.scale, 0)
omit [T2Space M] in
theorem adQu (s : Bool × Bool) (vertical : Bool) :
    B.bzZ s vertical = chartAt (Qe ℝ (Fin 2)) (x s)
      (P.aBb s (if vertical then (0, B.scale) else (B.scale, 0))) := by
  cases vertical
  · exact B.dyp s B.scale ⟨B.iO.le, le_rfl⟩
  · exact B.dyq s B.scale ⟨B.iO.le, le_rfl⟩
omit [T2Space M] in
theorem r4Y (s : Bool × Bool) (vertical : Bool) :
    B.bsH s vertical ≠ 0 := by
  have fO : (B.scale, (0 : ℝ)) ∈ (B.aC0 s).source :=
    B.crE s ⟨B.iO.le, le_rfl, by simp⟩
  have kJ : ((0 : ℝ), B.scale) ∈ (B.aC0 s).source :=
    B.crE s ⟨le_rfl, B.iO.le, by simp⟩
  have hne : B.aC0 s (B.scale, 0) ≠ B.aC0 s (0, B.scale) := by
    intro he
    exact B.iO.ne' (congrArg Prod.fst ((B.aC0 s).injOn fO kJ he))
  cases vertical
  · exact sub_ne_zero.mpr hne.symm
  · exact sub_ne_zero.mpr hne
omit [T2Space M] in
theorem jlI (s : Bool × Bool) (vertical : Bool) (t : ℝ) :
    B.bzZ s vertical + t • B.bsH s vertical =
      (1 - (if vertical then 1 - t else t)) • B.aC0 s (B.scale, 0) +
        (if vertical then 1 - t else t) • B.aC0 s (0, B.scale) := by
  cases vertical <;> dsimp [bzZ, bsH] <;> module
omit [T2Space M] in
theorem eJV (s : Bool × Bool) (vertical : Bool) (t : ℝ) :
    (chartAt (Qe ℝ (Fin 2)) (x s)).symm
      (B.bzZ s vertical + t • B.bsH s vertical) =
        ((B.face s).boundary 0).map (if vertical then 1 - t else t) := by
  rw [B.ckL, B.jlI]
  rw [B.dyp s B.scale ⟨B.iO.le, le_rfl⟩,
    B.dyq s B.scale ⟨B.iO.le, le_rfl⟩]
omit [T2Space M] in
theorem jlH (s : Bool × Bool) (vertical : Bool)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    B.bzZ s vertical + t • B.bsH s vertical ∈
      (chartAt (Qe ℝ (Fin 2)) (x s)).target := by
  let a := if vertical then 1 - t else t
  have ha : a ∈ Icc (0 : ℝ) 1 := by cases vertical <;> dsimp [a] <;> constructor <;> linarith [ht.1, ht.2]
  rw [B.jlI, ← B.fbs]
  exact B.fbt s ((B.aC0 s).map_source (B.crE s
    ⟨mul_nonneg (sub_nonneg.mpr ha.2) B.iO.le,
      mul_nonneg ha.1 B.iO.le, by dsimp [a] at *; nlinarith⟩))
omit [T2Space M] in
theorem nyb (s : Bool × Bool) (vertical : Bool)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (chartAt (Qe ℝ (Fin 2)) (x s)).symm
      (B.bzZ s vertical + t • B.bsH s vertical) ∈ P.ab0 s := by
  let c := chartAt (Qe ℝ (Fin 2)) (x s)
  let F := B.aC0 s
  let a := if vertical then 1 - t else t
  let q : ℝ × ℝ := ((1 - a) * B.scale, a * B.scale)
  have ha : a ∈ Ioo (0 : ℝ) 1 := by cases vertical <;> dsimp [a] <;> constructor <;> linarith [ht.1, ht.2]
  have hq : 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ B.scale := by
    dsimp [q]
    exact ⟨(mul_pos (sub_pos.mpr ha.2) B.iO).le,
      (mul_pos ha.1 B.iO).le, by nlinarith⟩
  have aWh : q ∈ F.source := B.crE s hq
  have cfz : F q ∈ c.target := B.fbt s (F.map_source aWh)
  have bpi : c.symm (F q) ∈ (B.face s).carrier := by
    rw [B.jlJ]
    exact ⟨F q, ⟨q, hq, rfl⟩, rfl⟩
  have heq : B.bzZ s vertical + t • B.bsH s vertical = F q := by
    rw [B.jlI, ← B.fbs]
  rw [heq]
  rcases B.c1g_sector_sides s bpi with aus | fO | kJ
  · exact aus
  · obtain ⟨u, hu, he⟩ := fO
    change P.aBb s (u, 0) = c.symm (F q) at he
    have mJ : (u, (0 : ℝ)) ∈ F.source := B.crE s ⟨hu.1, le_rfl, by simpa using hu.2⟩
    have jU : F (u, 0) = F q := by
      rw [B.dyp s u hu, he]
      exact c.right_inv cfz
    have hzero := congrArg Prod.snd (F.injOn mJ aWh jU)
    exact False.elim ((mul_pos ha.1 B.iO).ne' hzero.symm)
  · obtain ⟨u, hu, he⟩ := kJ
    change P.aBb s (0, u) = c.symm (F q) at he
    have mJ : ((0 : ℝ), u) ∈ F.source := B.crE s ⟨le_rfl, hu.1, by simpa using hu.2⟩
    have jU : F (0, u) = F q := by
      rw [B.dyq s u hu, he]
      exact c.right_inv cfz
    have hzero := congrArg Prod.fst (F.injOn mJ aWh jU)
    exact False.elim ((mul_pos (sub_pos.mpr ha.2) B.iO).ne' hzero.symm)
omit [T2Space M] in
theorem adQv (s : Bool × Bool) (vertical : Bool) :
    (fun t : ℝ => (chartAt (Qe ℝ (Fin 2)) (x s)).symm
      (B.bzZ s vertical + t • B.bsH s vertical)) '' Icc (0 : ℝ) 1 =
        ((B.face s).boundary 0).map '' Icc (0 : ℝ) 1 := by
  ext q
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨if vertical then 1 - t else t, ?_, (B.eJV s vertical t).symm⟩
    cases vertical <;> dsimp <;> constructor <;> linarith [ht.1, ht.2]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨if vertical then 1 - t else t, ?_, ?_⟩
    · cases vertical <;> dsimp <;> constructor <;> linarith [ht.1, ht.2]
    · dsimp only
      rw [B.eJV]
      cases vertical <;> simp
omit [T2Space M] in
theorem adQw
    (s : Bool × Bool) (vertical : Bool) {S : Set M} (aus : P.ab0 s ⊆ S)
    (A : Qe ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ))
    {h : ℝ → ℝ} {a α β δ : ℝ}
    (ha : a ∈ Ioo α β) (hδ : 0 < δ) (hh : DifferentiableAt ℝ h a)
    (hbase : A (B.bzZ s vertical) = (a, h a))
    (ajU : ∀ y ∈ Ioo α β, ∀ z : ℝ, |z| < δ →
      ((chartAt (Qe ℝ (Fin 2)) (x s)).symm (A.symm (y, h y + z)) ∈ S ↔ 0 < z))
    (ℓ : (ℝ × ℝ) →L[ℝ] ℝ) (hℓ : ℓ (1, deriv h a) ≠ 0)
    (hker : ℓ (A (B.bsH s vertical)) = 0) :
    0 < (A (B.bsH s vertical)).2 -
      deriv h a * (A (B.bsH s vertical)).1 := by
  let p := B.bzZ s vertical
  let d := B.bsH s vertical
  have hd : A d ≠ 0 := fun he => B.r4Y s vertical
    (A.injective (he.trans A.map_zero.symm))
  have hnonzero := adQt hd ℓ hℓ hker
  let y : ℝ → ℝ := fun r => (A (p + r • d)).1
  let z : ℝ → ℝ := fun r => (A (p + r • d)).2 - h (y r)
  have hy : ContinuousAt y 0 := by dsimp [y]; fun_prop
  have hyzero : y 0 = a := by simpa [y] using congrArg Prod.fst hbase
  have hz : ContinuousAt z 0 := by
    have hhc : ContinuousAt h (y 0) := hyzero.symm ▸ hh.continuousAt
    exact (by fun_prop : ContinuousAt (fun r : ℝ => (A (p + r • d)).2) 0).sub
      (hhc.comp (f := y) hy)
  have cUF : z 0 = 0 := by simp only [z, y, zero_smul, add_zero]; rw [hbase]; simp
  have e1J : ∀ᶠ r in 𝓝 (0 : ℝ), y r ∈ Ioo α β :=
    hy.preimage_mem_nhds (isOpen_Ioo.mem_nhds (hyzero.symm ▸ ha))
  have cd4 : ∀ᶠ r in 𝓝 (0 : ℝ), z r ∈ Ioo (-δ) δ :=
    hz.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rw [cUF]; exact ⟨by linarith, hδ⟩))
  have aA8 (r : ℝ) : p + r • d = A.symm (y r, h (y r) + z r) := by
    apply A.injective
    rw [A.apply_symm_apply]
    apply Prod.ext
    · rfl
    · dsimp [z]
      ring
  have hbelow : ∀ᶠ r in 𝓝 (0 : ℝ), r < 1 := Iio_mem_nhds (by norm_num)
  have kH : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < z r := by
    filter_upwards [e1J.filter_mono nhdsWithin_le_nhds,
      cd4.filter_mono nhdsWithin_le_nhds,
      hbelow.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with r hyr hzr hr1 hr0
    apply (ajU (y r) hyr (z r) (abs_lt.mpr hzr)).mp
    rw [← aA8]
    exact aus (B.nyb s vertical ⟨hr0, hr1⟩)
  have hAv : A (A.symm (1, deriv h a)) = (1 : ℝ) • ((1 : ℝ), deriv h a) := by simp
  have kiX : A (A.symm (1, deriv h a)) = (1 : ℝ) •
      ((1 : ℝ), deriv h (A p).1) := by rw [hbase]; exact hAv
  have hhp : DifferentiableAt ℝ h (A p).1 := by rw [hbase]; exact hh
  have hp : (A p).2 = h (A p).1 := by rw [hbase]
  have h := r0b A A one_ne_zero hAv kiX
    hnonzero hhp hp kH
  have hp1 : (A p).1 = a := congrArg Prod.fst hbase
  rw [hp1] at h
  exact h
omit [T2Space M] in
theorem adQx
    (s : Bool × Bool) (vertical : Bool)
    (A : Qe ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ))
    {h : ℝ → ℝ} {a α β δ : ℝ}
    (ha : a ∈ Ioo α β) (hδ : 0 < δ) (hh : ContinuousAt h a)
    (hbase : A (B.bzZ s vertical) = (a, h a)) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) ρ,
      (A (B.bzZ s vertical + t • B.bsH s vertical)).1 ∈ Ioo α β ∧
      |(A (B.bzZ s vertical + t • B.bsH s vertical)).2 -
        h (A (B.bzZ s vertical + t • B.bsH s vertical)).1| < δ := by
  let y : ℝ → ℝ := fun t => (A (B.bzZ s vertical + t • B.bsH s vertical)).1
  let z : ℝ → ℝ := fun t => (A (B.bzZ s vertical + t • B.bsH s vertical)).2 - h (y t)
  have hy : ContinuousAt y 0 := by dsimp [y]; fun_prop
  have hyzero : y 0 = a := by simpa [y] using congrArg Prod.fst hbase
  have hz : ContinuousAt z 0 := by
    have hhc : ContinuousAt h (y 0) := hyzero.symm ▸ hh
    exact (by fun_prop : ContinuousAt
      (fun t : ℝ => (A (B.bzZ s vertical + t • B.bsH s vertical)).2) 0).sub
        (hhc.comp (f := y) hy)
  have cUF : z 0 = 0 := by simp only [z, y, zero_smul, add_zero]; rw [hbase]; simp
  have e1J : ∀ᶠ t in 𝓝 (0 : ℝ), y t ∈ Ioo α β :=
    hy.preimage_mem_nhds (isOpen_Ioo.mem_nhds (hyzero.symm ▸ ha))
  have cd4 : ∀ᶠ t in 𝓝 (0 : ℝ), z t ∈ Ioo (-δ) δ :=
    hz.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rw [cUF]; exact ⟨by linarith, hδ⟩))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (e1J.and cd4)
  let ρ := min (ε / 2) (1 / 2)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρε : ρ < ε := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨ρ, ⟨hρ, (min_le_right _ _).trans_lt (by norm_num)⟩, ?_⟩
  intro t ht
  have htb : t ∈ Metric.ball (0 : ℝ) ε := by
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1] using
      ht.2.trans_lt hρε
  exact ⟨(hball htb).1, abs_lt.mpr (hball htb).2⟩
end aeO.aqm
namespace afO
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [Qi (Qe ℝ (Fin 2)) M] [Ql (𝓡 2) ∞ M]
variable (D : afO (M := M))
theorem adPe
    (P : ∀ p : D.vertices, aeO D.radius (p : M))
    (region : D.vertices → Bool × Bool → D.regions) (chart : D.regions → M)
    (B : ∀ p, aeO.aqm (P p)
      (fun s => chart (region p s)))
    (hdisjoint : ∀ p q, p ≠ q → Disjoint (P p).carrier (P q).carrier)
    (aus : ∀ p i, (P p).ab0 i ⊆ connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i))
    (hclosed : ∀ p i, (P p).a3F i ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i)))
    (p : D.vertices) (e : D.ajr) (terminal : Bool) {cut : ℝ}
    (j8 : cut ∈ Ioo (0 : ℝ) 1) {i j : Bool × Bool} (hij : i ≠ j)
    (k : Fin 3) (hk : k = 1 ∨ k = 2)
    (j6 : ∀ s, s = i ∨ s = j →
      (((B p).face s).boundary k).map 1 = D.ahk e terminal cut)
    (biy : ∀ s, s = i ∨ s = j → ∃ J : OpenPartialHomeomorph ℝ ℝ,
      J (B p).scale = cut ∧ Icc 0 (B p).scale ⊆ J.source ∧
      StrictMonoOn J J.source ∧ ContDiffOn ℝ ∞ J J.source ∧
      ∀ u ∈ Icc 0 (B p).scale, D.ahk e terminal (J u) =
        (P p).aBb s (if k = 1 then (0, u) else (u, 0)))
    (R : D.regions) (hR : R = D.biG e ∨ R = D.biH e)
    (A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ))
    (G : OpenPartialHomeomorph ℝ ℝ) {h : ℝ → ℝ}
    (hG : ContDiffOn ℝ ∞ G G.source) (hh : ContDiffOn ℝ ∞ h G.target)
    (hsource : G.source ⊆ (D.edge e.1 e.2).map ⁻¹'
      (chartAt (EuclideanSpace ℝ (Fin 2)) (chart R)).source)
    (r7 : ∀ t ∈ G.source,
      A (chartAt (EuclideanSpace ℝ (Fin 2)) (chart R) ((D.edge e.1 e.2).map t)) =
        (G t, h (G t)))
    (ht : (if terminal then 1 - cut else cut) ∈ G.source)
    (aAx : 0 < (A (deriv
      (chartAt (EuclideanSpace ℝ (Fin 2)) (chart R) ∘ (D.edge e.1 e.2).map)
        (if terminal then 1 - cut else cut))).1)
    {α β δ : ℝ} (r4Z : G (if terminal then 1 - cut else cut) ∈ Ioo α β)
    (hδ : 0 < δ)
    (ajU : ∀ y ∈ Ioo α β, ∀ z : ℝ, |z| < δ →
      ((chartAt (EuclideanSpace ℝ (Fin 2)) (chart R)).symm (A.symm (y, h y + z)) ∈
        connectedComponentIn (acU D.centers D.radius)ᶜ R ↔ 0 < z)) :
    let c := chartAt (EuclideanSpace ℝ (Fin 2)) (chart R)
    let t := if terminal then 1 - cut else cut
    ∃ (s : Bool × Bool) (d : EuclideanSpace ℝ (Fin 2))
      (ℓ : (ℝ × ℝ) →L[ℝ] ℝ) (W : Set (ℝ × ℝ)) (ρ : ℝ),
      (s = i ∨ s = j) ∧ region p s = R ∧
      d = (B p).bsH s (decide (k = 1)) ∧ d ≠ 0 ∧
      (B p).bzZ s (decide (k = 1)) = c (D.ahk e terminal cut) ∧
      0 < (A d).2 - deriv h (G t) * (A d).1 ∧
      ℓ (A d) = 0 ∧
      (if terminal then ℓ (1, deriv h (G t)) < 0 else 0 < ℓ (1, deriv h (G t))) ∧
      IsOpen W ∧ (G t, h (G t)) ∈ W ∧
      (∀ q ∈ D.cjP region chart B R A ∩ W,
        ℓ (q - (G t, h (G t))) ≤ 0) ∧
      ρ ∈ Ioo (0 : ℝ) 1 ∧
      (∀ u : ℝ, c.symm (c (D.ahk e terminal cut) + u • d) =
        (((B p).face s).boundary 0).map (if k = 1 then 1 - u else u)) ∧
      (fun u : ℝ => c.symm (c (D.ahk e terminal cut) + u • d)) '' Icc (0 : ℝ) 1 =
        (((B p).face s).boundary 0).map '' Icc (0 : ℝ) 1 ∧
      ∀ u ∈ Icc (0 : ℝ) ρ,
        c (D.ahk e terminal cut) + u • d ∈ c.target ∧
        (A (c (D.ahk e terminal cut) + u • d)).1 ∈ Ioo α β ∧
        |(A (c (D.ahk e terminal cut) + u • d)).2 -
          h (A (c (D.ahk e terminal cut) + u • d)).1| < δ ∧
        (0 < u → c.symm (c (D.ahk e terminal cut) + u • d) ∈
          connectedComponentIn (acU D.centers D.radius)ᶜ R) := by
  let c := chartAt (EuclideanSpace ℝ (Fin 2)) (chart R)
  let t := if terminal then 1 - cut else cut
  let vertical := decide (k = 1)
  obtain ⟨s, ℓ, W, hs, hsR, hW, gWA, hsign, aNB, _, hsep⟩ :=
    D.adOe region chart B R A hdisjoint aus hclosed
      p e terminal j8 hij k hk j6 biy hR G hG hh hsource r7 ht aAx
  let d := (B p).bsH s vertical
  have ads : D.ahk e terminal cut =
      (P p).aBb s (if k = 1 then (0, (B p).scale) else ((B p).scale, 0)) := by
    obtain ⟨J, hJ, _, _, _, aak⟩ := biy s hs
    rw [← hJ]
    exact aak _ ⟨(B p).iO.le, le_rfl⟩
  have hbase : (B p).bzZ s vertical = c (D.ahk e terminal cut) := by
    rw [(B p).adQu, ads]
    simp only [vertical, decide_eq_true_eq, hsR, c]
  have aM6 : A ((B p).bzZ s vertical) = (G t, h (G t)) := by
    rw [hbase]
    cases terminal <;> exact r7 _ ht
  have hker : ℓ (A d) = 0 := by
    by_cases hk1 : k = 1
    · have hd : d = -((B p).aC0 s (0, (B p).scale) -
          (B p).aC0 s ((B p).scale, 0)) := by
        dsimp [d, aeO.aqm.bsH, vertical]
        simp only [hk1, decide_true, ite_true]
        module
      rw [hd, map_neg, map_neg, aNB, neg_zero]
    · simpa only [d, aeO.aqm.bsH,
        vertical, hk1, decide_false, Bool.false_eq_true, ite_false] using aNB
  have hℓ : ℓ (1, deriv h (G t)) ≠ 0 := by
    cases terminal
    · exact ne_of_gt hsign
    · exact ne_of_lt hsign
  have hhd : DifferentiableAt ℝ h (G t) :=
    ((hh _ (G.map_source ht)).contDiffAt
      (G.open_target.mem_nhds (G.map_source ht))).differentiableAt (by simp)
  have r40 : (P p).ab0 s ⊆ connectedComponentIn
      (acU D.centers D.radius)ᶜ R := by
    simpa only [hsR] using aus p s
  have ghH : ∀ y ∈ Ioo α β, ∀ z : ℝ, |z| < δ →
      ((chartAt (EuclideanSpace ℝ (Fin 2)) (chart (region p s))).symm (A.symm (y, h y + z)) ∈
        connectedComponentIn (acU D.centers D.radius)ᶜ R ↔ 0 < z) := by
    simpa only [hsR] using ajU
  have mo := (B p).adQw s vertical r40
    A r4Z hδ hhd aM6 ghH ℓ hℓ hker
  obtain ⟨ρ, hρ, uj⟩ := (B p).adQx s vertical A
    r4Z hδ hhd.continuousAt aM6
  refine ⟨s, d, ℓ, W, ρ, hs, hsR, rfl, (B p).r4Y s vertical,
    hbase, mo, hker, hsign, hW, gWA, hsep, hρ, ?_, ?_, ?_⟩
  · intro u
    have he := (B p).eJV s vertical u
    simpa only [hsR, hbase, vertical, decide_eq_true_eq] using he
  · have he := (B p).adQv s vertical
    simpa only [hsR, hbase] using he
  · intro u hu
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hρ.2.le⟩
    have htarget := (B p).jlH s vertical hu1
    have hbounds := uj u hu
    simp only [hsR, hbase] at htarget hbounds
    refine ⟨htarget, hbounds.1, hbounds.2, ?_⟩
    intro hu0
    have wD := r40 ((B p).nyb s vertical
      ⟨hu0, hu.2.trans_lt hρ.2⟩)
    simpa only [hsR, hbase] using wD
end afO
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface.afO
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [Qi (Qe ℝ (Fin 2)) M] [Ql (𝓡 2) ∞ M]
  (D : afO (M := M))
  {P : ∀ p : D.vertices, aeO D.radius (p : M)}
  {x : D.vertices → Bool × Bool → M}
  (B : ∀ p, aeO.aqm (P p) (x p))
  (region : D.vertices → Bool × Bool → D.regions)
def g2G (R : D.regions) : Set M :=
  ⋃ a : {a : D.vertices × (Bool × Bool) // region a.1 a.2 = R},
    (((B a.1.1).face a.1.2).boundary 0).map '' Icc (0 : ℝ) 1
theorem adPK (R : D.regions) :
    closure (interior (D.aYG B region R)) = D.aYG B region R := by
  apply Poincare.Topology.fF7
    (fun a : {a : D.vertices × (Bool × Bool) // region a.1 a.2 = R} =>
      ((B a.1.1).face a.1.2).carrier)
    (fun a => ((B a.1.1).face a.1.2).aoL)
  intro a
  rw [(B a.1.1).aCZ a.1.2]
  exact ckN _ _ ((B a.1.1).aVt a.1.2)
omit [T2Space M] in
theorem r4L
    (wD : ∀ p i, ((B p).face i).carrier ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i))) (R : D.regions) :
    D.aYG B region R ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ R) := by
  apply iUnion_subset
  intro a
  simpa only [a.2] using wD a.1.1 a.1.2
theorem adP3
    (wD : ∀ p i, ((B p).face i).carrier ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i))) (R : D.regions) :
    frontier (D.aYG B region R) ⊆
      acU D.centers D.radius ∪ D.g2G B region R := by
  have aeG := D.r3g
    (fun a : D.vertices × (Bool × Bool) => region a.1 a.2)
    (fun a => ((B a.1).face a.2).carrier)
    (fun a => ((B a.1).face a.2).aoL) (fun a => wD a.1 a.2) R
  have ajC : frontier (⋃ a : D.vertices × (Bool × Bool), ((B a.1).face a.2).carrier) ⊆
      ⋃ p, ⋃ i, (((B p).face i).boundary 0).map '' Icc (0 : ℝ) 1 := by
    rw [iUnion_prod']
    exact (Poincare.Topology.jyr
      (fun p => ⋃ i, ((B p).face i).carrier)
      (fun p => isClosed_iUnion_of_finite (fun i => ((B p).face i).aoL))).trans
        (iUnion_mono (fun p => (B p).jlC))
  intro q hq
  by_cases hqK : q ∈ acU D.centers D.radius
  · exact Or.inl hqK
  have adQU := (aeG hq).resolve_left hqK
  obtain ⟨p, hp⟩ := mem_iUnion.mp (ajC adQU)
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  have adQV : q ∈ ((B p).face i).carrier :=
    ((B p).face i).aoL.frontier_subset
      (((B p).face i).aPE 0 hi)
  have hqR := D.d4r R
    ⟨D.r4L B region wD R
      ((D.r4n B region R).frontier_subset hq), hqK⟩
  have hqI := D.d4r (region p i) ⟨wD p i adQV, hqK⟩
  have hpi : region p i = R := by
    by_contra hne
    exact disjoint_left.mp (D.b2H hne) hqI hqR
  exact Or.inr (mem_iUnion.mpr ⟨⟨(p, i), hpi⟩, hi⟩)
end PoincareMT.Topology.Surface.afO
end
