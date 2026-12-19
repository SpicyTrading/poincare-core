/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Analysis.Normed.Affine.Convex
import PoincareCore.Part158
import PoincareCore.Part160
import PoincareCore.Part159
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => NormedSpace
local notation:max "Qc" => OpenPartialHomeomorph
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => Continuous
local notation:max "Qf" => IsCompact
local notation:max "Qg" => EuclideanSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qd M]
  [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]
  [T3Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
local notation "G" => aza (I := I) (F := F) R
private local instance {K : Set ℝ} {L : akC.{u} K} :
    Qd L.carrier.carrier := L.carrier.topologicalSpace
private local instance {K : Set ℝ} {L : akC.{u} K} :
    ChartedSpace E₃ L.carrier.carrier := L.carrier.chartedSpace
private local instance {K : Set ℝ} {L : akC.{u} K} :
    IsManifold (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
theorem wOH
    (p : ℕ → (G).point) (mo : ∀ k, 0 < (G).scalar (p k))
    (aG4 : Tendsto (fun k => (G).scalar (p k)) atTop atTop) {J : Set ℝ}
    (C : ab9
      (bo4 (G) p mo aG4) J)
    (hJ : UniqueDiffOn ℝ J) (hJI : Icc (-1 : ℝ) 0 ⊆ J)
    (N : d9 (C.limit.flow.metric 0))
    {radius : ℝ} (aao : radius < N.epsilon⁻¹)
    (m : ℕ) (rho : ℝ) (jD : 0 < rho) :
    ∀ᶠ k : ℕ in atTop, ∀ z : e8, z.2 ∈ Icc (-radius) radius →
      ∀ s ∈ Icc (-1 : ℝ) 0, ∀ j ≤ m, ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh
            (avJ (C.embedding k) N.cO s)
            (chartAt E₂ z.1) y a b -
          vh
            (oP (C.limit.flow.metric s) N.cO)
            (chartAt E₂ z.1) y a b) (0, z.2)‖ < rho := by
  classical
  let K : Set e8 := univ ×ˢ Icc (-radius) radius
  have hK : Qf K := isCompact_univ.prod isCompact_Icc
  let P := fun (k : ℕ) (z : e8) (s : ℝ) (j : ℕ) (a b : Fin 3) =>
    ‖iteratedFDeriv ℝ j (fun y =>
    vh
      (avJ (C.embedding k) N.cO s)
      (chartAt E₂ z.1) y a b -
    vh (oP (C.limit.flow.metric s) N.cO)
      (chartAt E₂ z.1) y a b) (0, z.2)‖ < rho
  have hlocal (q : e8) : ∃ V : Set e8,
      V ∈ 𝓝 q ∧ ∀ᶠ k : ℕ in atTop, ∀ z ∈ K, z ∈ V →
        ∀ s ∈ Icc (-1 : ℝ) 0, ∀ j ≤ m, ∀ a b : Fin 3, P k z s j a b := by
    by_cases hq : q ∈ K
    · have lq4 : q.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
        ⟨(neg_lt_neg aao).trans_le hq.2.1, hq.2.2.trans_lt aao⟩
      obtain ⟨V, hV, hbound⟩ := wP4
        R p mo aG4 C hJ hJI N q lq4 radius m rho jD
      refine ⟨V, hV, ?_⟩
      filter_upwards [hbound] with k hk z hz hzV
      exact hk z hzV hz.2
    · refine ⟨Kᶜ, hK.isClosed.isOpen_compl.mem_nhds hq, ?_⟩
      filter_upwards [] with k z hz hzV
      exact False.elim (hzV hz)
  choose V hV hbound using hlocal
  obtain ⟨cover, _, hcover⟩ := hK.elim_nhds_subcover V (fun q _ => hV q)
  filter_upwards [cover.eventually_all.mpr (fun q _ => hbound q)] with k hk z hz
  have hzK : z ∈ K := ⟨mem_univ _, hz⟩
  obtain ⟨q, hq, hzq⟩ : ∃ q ∈ cover, z ∈ V q := by
    simpa only [mem_iUnion, exists_prop] using hcover hzK
  exact hk q hq z hzK hzq
end PoincareMT.nD
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
open Poincare.Geometry.Euclidean
private abbrev E3 := Qg Real (Fin 3)
theorem gOX
    {v y : E3} (hv : ‖v‖ = 1) (hy : inner Real v y < 1) :
    y ∈ ah3 v ↔
      0 ≤ inner Real v y ∧ ‖(Hemisphere.Plane v).orthogonalProjectionOnto y‖ = 1 := by
  rw [qyD hv]
  constructor
  · rintro (⟨hn, ht⟩ | ⟨hn, ht⟩)
    · exact ⟨ht.1, hn⟩
    · have hsq : ‖(Hemisphere.Plane v).orthogonalProjectionOnto y‖ ^ 2 < 1 := by
        nlinarith [norm_nonneg ((Hemisphere.Plane v).orthogonalProjectionOnto y)]
      have ju := j8a
        (sq_nonneg ‖(Hemisphere.Plane v).orthogonalProjectionOnto y‖) hsq
      rw [← ht] at ju
      linarith
  · rintro ⟨ht, hn⟩
    exact Or.inl ⟨hn, ht, hy.le⟩
theorem eY7
    {v : E3} (hv : ‖v‖ = 1) (c s : Real) (hs : s ≠ 0)
    (A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    {t : Real} (ht : t ∈ Ico (0 : Real) 1) :
    (agE hv c s hs A '' ah3 v) ∩
      {y : E3 | inner Real v y = c + s * t} =
        (fun x : Hemisphere.Plane v => (c + s * t) • v + (A x : E3)) ''
          sphere (0 : Hemisphere.Plane v) 1 := by
  let L := agE hv c s hs A
  ext y
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hh⟩
    have hzt : inner Real v z = t := by
      change inner Real v (agE hv c s hs A z) = c + s * t at hh
      rw [bKP] at hh
      exact mul_left_cancel₀ hs (add_left_cancel hh)
    have hp := (gOX hv
      (by rw [hzt]; exact ht.2)).mp hz
    refine ⟨(Hemisphere.Plane v).orthogonalProjectionOnto z,
      mem_sphere_zero_iff_norm.mpr hp.2, ?_⟩
    rw [bgG, hzt]
  · rintro ⟨x, hx, rfl⟩
    let z := aDg hv (t, x)
    have hzh : inner Real v z = t := cF8 hv (t, x)
    have hzp : (Hemisphere.Plane v).orthogonalProjectionOnto z = x :=
      congrArg Prod.snd ((aDg hv).symm_apply_apply (t, x))
    have hz : z ∈ ah3 v :=
      (gOX hv
        (by rw [hzh]; exact ht.2)).mpr ⟨by rw [hzh]; exact ht.1,
        by rw [hzp]; exact mem_sphere_zero_iff_norm.mp hx⟩
    have hLz : L z = (c + s * t) • v + (A x : E3) := by
      change agE hv c s hs A z = _
      rw [bgG, hzh, hzp]
    refine ⟨⟨z, hz, hLz⟩, ?_⟩
    change inner Real v ((c + s * t) • v + (A x : E3)) = c + s * t
    rw [← hLz]
    exact (bKP hv c s hs A z).trans (by rw [hzh])
end Poincare.Manifold.kG
end
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem aml.acND
    {S s s' d U : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ}
    (M : aml S A q β)
    {n : ℕ} (P : Polygon E (n + 3))
    (hPe : P.vH) (hPi : Function.Injective P)
    (hqd : q ∉ d)
    (hd : c8 (ℝ × ℝ) d (P.boundary ℝ))
    (hs : c8 (ℝ × ℝ) s (P.boundary ℝ)) (hs' : IsClosed s')
    (hunion : s ∪ s' = S) (hinter : s ∩ s' ⊆ P.boundary ℝ)
    (aiW : d ⊆ {x | A x = 0}) (hcap : d ∩ S = P.boundary ℝ)
    (N : SimplicialComplex ℝ E) (hN : N.faces.Finite)
    (adi : S ∩ {x | A x = 0} = P.boundary ℝ ∪ N.space)
    (hdN : d ∩ N.space ⊆ {q})
    (aeG : ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (M.upper p.1)},
      (p : E × ℝ).1 ∈ P.boundary ℝ → (M.chart p : E) ∈ s)
    (v : E) (hv : A.linear v = 1) (hU : IsOpen U) (hdU : d ⊆ U) :
    ∃ g : E → ℝ, fF g M.collar ∧
      (∀ x ∈ N.space, g x = 0) ∧ (∀ x ∈ M.residual, g x = 0) ∧
      (∀ x ∈ P.boundary ℝ, g x = 1) ∧
      ∃ p : E, p ∈ d \ P.boundary ℝ ∧
      ∃ ε : ℝ, ε ∈ Ioo 0 β ∧ (∀ x ∈ P.boundary ℝ, ε < M.upper x) ∧
        ∃ H : Icc (-ε) ε → E ≃ₜ E,
        (∀ (t : Icc (-ε) ε) (L : SimplicialComplex ℝ E), L.faces.Finite →
          fF (H t : E → E) L.space) ∧
        Qe (fun z : Icc (-ε) ε × E => H z.1 z.2) ∧
        Qe (fun z : Icc (-ε) ε × E => (H z.1).symm z.2) ∧
        (∀ (t : Icc (-ε) ε) (x : E), H t x = x + ((t : ℝ) * g x) • v) ∧
        ∀ t : Icc (-ε) ε,
          (∀ x ∈ M.residual, H t x = x) ∧
          (∀ x ∈ (s ∪ d) ∩ {x | A x < 0}, H t x = x) ∧
          (∀ x, x ∉ U → H t x = x) ∧ (∀ x, β ≤ A x → H t x = x) ∧
          c8 (ℝ × ℝ) (H t '' d) (H t '' P.boundary ℝ) ∧
          ∀ _ht : 0 < (t : ℝ),
            (∀ x, A x ≤ A (H t x)) ∧
            (H t '' (s ∪ d)) ∩ {x | A x = 0} = (((s ∪ d) ∩ {x | A x = 0}) \ d) ∧
            (H t '' d) ∩ {x | A x = (t : ℝ) * (2 / 3)} = {H t p} ∧
            (∀ c : ℝ, c < (t : ℝ) * (2 / 3) ∨ (t : ℝ) < c →
              (H t '' d) ∩ {x | A x = c} = ∅) ∧
            (∀ a : ℝ, a ∈ Ioc (2 / 3) 1 →
              c8 (ℝ × ℝ) ((H t '' d) ∩ {x | A x ≤ (t : ℝ) * a})
                ((H t '' d) ∩ {x | A x = (t : ℝ) * a})) ∧
            (∀ c : ℝ, c < 0 ∨ (t : ℝ) ≤ c →
              ∃ F : (s ∩ {x | A x = c} : Set E) ≃ₜ
                ((H t '' (s ∪ d)) ∩ {x | A x = c} : Set E), F.f8) ∧
            ∀ c ∈ Ioo (0 : ℝ) (t : ℝ),
              ∃ (Z : Set E) (f : E → E) (X Y : Set E),
                fF f Z ∧ InjOn f Z ∧ P.boundary ℝ ⊆ Z ∧
                s ∩ {x | A x = c} = (f '' P.boundary ℝ) ∪ X ∧
                Disjoint (f '' P.boundary ℝ) X ∧
                (H t '' (s ∪ d)) ∩ {x | A x = c} =
                  ((H t '' d) ∩ {x | A x = c}) ∪ Y ∧
                Disjoint ((H t '' d) ∩ {x | A x = c}) Y ∧
                ∃ F : X ≃ₜ Y, F.f8 := by
  have hP : P.boundary ℝ ⊆ S ∩ {x | A x = 0} :=
    subset_union_left.trans adi.symm.subset
  have hsS : s ⊆ S := subset_union_left.trans hunion.subset
  have hTS : M.collar ⊆ S :=
    (subset_union_left.trans M.cover.subset).trans inter_subset_left
  have coU : d ∩ M.collar = P.boundary ℝ := by
    apply Subset.antisymm
    · exact (inter_subset_inter_right _ hTS).trans hcap.subset
    · exact fun _ hx => ⟨hd.1 hx, M.du4 (hP hx)⟩
  have gfb : d ∩ s ⊆ P.boundary ℝ :=
    (inter_subset_inter_right _ hsS).trans hcap.subset
  have aUI : (s ∩ {x | A x = 0}) \ P.boundary ℝ ⊆ N.space := by
    rintro x ⟨hx, dfa⟩
    exact (adi.subset ⟨hsS hx.1, hx.2⟩).resolve_left dfa
  obtain ⟨ec⟩ := P.blL hPe hPi
  have cxe := dZ1 (P.boundary ℝ) ec q
  obtain ⟨r, g, p, _, hp, _, hmin, _, hgr, hgN, ε₀, hε₀, H₀,
      ahv, hcont, hinv, oA, hall⟩ :=
    M.bG9.acN0
      (fun x hx => (M.bzr x hx).1) A M.anr M.cover M.height M.bottom
      hd aiW q hqd M.cpY M.bVb coU hs hs'
      hsS gfb (hTS.trans hunion.symm.subset) hinter cxe aeG v hv
      N hN adi hdN aUI M.b3I M.cpW M.cpX
      M.cWF M.avx_contact hU hdU
  have hgb (x : E) (hx : x ∈ P.boundary ℝ) : g x = 1 :=
    (hgr (hd.1 hx)).trans ((hmin x (hd.1 hx)).2.mpr hx)
  let t₀ : Icc (-ε₀) ε₀ := ⟨ε₀, (neg_le_self hε₀.le), le_rfl⟩
  have hgR (x : E) (hx : x ∈ M.residual) : g x = 0 :=
    A.acKM hv hε₀.ne'
      ((oA t₀ x).symm.trans ((hall t₀).1 x hx))
  have hg : fF g M.collar := by
    obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := M.bG9.symm
    have hHt : fF (H₀ t₀ : E → E) M.collar :=
      hKs ▸ ahv t₀ K hK
    exact hHt.acKN A hv hε₀.ne' (fun x _ => oA t₀ x)
  obtain ⟨η, hη, rIk⟩ := P.bJ6.exists_forall_le'
    (M.cE1.continuousOn.mono hP)
    (fun x hx => M.bVb x (hP hx) (fun hxq => hqd (hxq ▸ hd.1 hx)))
  let ε := min ε₀ (min η β) / 2
  have cQ : 0 < min ε₀ (min η β) := lt_min hε₀ (lt_min hη M.anr)
  have hε : 0 < ε := half_pos cQ
  have au7 : ε < min ε₀ (min η β) := half_lt_self cQ
  have rIl : ε < ε₀ := au7.trans_le (min_le_left _ _)
  have hεη : ε < η := au7.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεβ : ε < β := au7.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let embed : Icc (-ε) ε → Icc (-ε₀) ε₀ := fun t =>
    ⟨t, (neg_le_neg rIl.le).trans t.property.1, t.property.2.trans rIl.le⟩
  have aQ8 : Qe embed := continuous_subtype_val.subtype_mk _
  let H : Icc (-ε) ε → E ≃ₜ E := fun t => H₀ (embed t)
  refine ⟨g, hg, hgN, hgR, hgb, p, hp, ε, ⟨hε, hεβ⟩,
    (fun x hx => hεη.trans_le (rIk x hx)), H,
    (fun t L hL => ahv (embed t) L hL), ?_, ?_,
    (fun t x => oA (embed t) x), fun t => ?_⟩
  · exact hcont.comp ((aQ8.comp continuous_fst).prodMk continuous_snd)
  · exact hinv.comp ((aQ8.comp continuous_fst).prodMk continuous_snd)
  · obtain ⟨hres, abH, hfix, tW, hball, mo⟩ := hall (embed t)
    refine ⟨hres, abH, hfix, tW, hball, fun ht => ?_⟩
    obtain ⟨aD3, hzero, ai4, hempty, a5d, yP, nW⟩ := mo ht
    refine ⟨aD3, hzero, ai4, hempty, a5d, ?_, ?_⟩
    · apply hs.acN1 A aiW ht (H t)
        aD3 abH tW
      intro c hc htc
      obtain ⟨F, hF, _⟩ := yP c hc htc
      exact ⟨F, hF⟩
    · intro c hc
      obtain ⟨f, X, Y, hf, hinj, hb, hsrc, hsep, aKg, e5R, F, hF, _⟩ :=
        nW c ⟨hc.1, hc.2.trans (t.property.2.trans_lt hεβ)⟩ hc.2
          (fun x hx => hc.2.trans ((t.property.2.trans_lt hεη).trans_le (rIk x hx)))
      exact ⟨_, f, X, Y, hf, hinj, hb, hsrc, hsep, aKg, e5R, F, hF⟩
end Geometry
end
section
open Set Geometry
namespace Homeomorph
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem f8.acJq
    {B T d b k U R s₀ s₁ : Set E} {upper : E → ℝ} (j4 : ∀ x ∈ B, 0 ≤ upper x)
    (du3 : fF upper B)
    {C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T}
    (hC : C.f8) (A : E →ᵃ[ℝ] ℝ)
    (ju : ∀ p, A (C p) = (p : E × ℝ).2)
    (acR : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).2 = 0 → (C p : E) = (p : E × ℝ).1)
    (hd : c8 (ℝ × ℝ) d b) (aiW : d ⊆ {x | A x = 0})
    (q : b) (hqB : (q : E) ∈ B) (ajO : upper q = 0)
    (hpos : ∀ x ∈ B, x ≠ q → 0 < upper x) (hcap : d ∩ T = b)
    (hs₀ : c8 (ℝ × ℝ) s₀ b) (hs₁ : IsClosed s₁)
    (hcover : T ⊆ s₀ ∪ s₁) (hinter : s₀ ∩ s₁ ⊆ b)
    (aeG : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).1 ∈ b → (C p : E) ∈ s₀)
    (v : E) (hv : A.linear v = 1)
    (Q : SimplicialComplex ℝ E) (hQ : Q.faces.Finite)
    (hQd : d ∩ Q.space ⊆ {(q : E)})
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hKk : K.space = k)
    (hB : B = b ∪ k) (ayF : b ∩ k ⊆ {(q : E)})
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hJR : J.space = R)
    (aFu : R ∩ {x | A x = 0} ⊆ {(q : E)})
    (aVp : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (C p : E) ∈ R ↔ (p : E × ℝ).2 = upper (p : E × ℝ).1)
    (hU : IsOpen U) (hdU : d ⊆ U) :
    ∃ g : E → ℝ, fF g T ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x ∈ d, g x ∈ Icc 0 2 ∧ (g x = 0 ↔ x = q)) ∧
      (∀ x ∈ d, g x = 2 → x ∈ b) ∧
      (∀ x ∈ d,
        (0 < g x → x ∈ closure (d ∩ {y | g y < g x})) ∧
          (g x < 2 → x ∈ closure (d ∩ {y | g x < g y}))) ∧
      (∀ x ∈ Q.space, g x = 0) ∧ (∀ x ∈ k, g x = 0) ∧
      (∀ x ∈ R, g x = 0) ∧ (∀ x, x ∉ U → g x = 0) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∃ H : Icc (-ε) ε → E ≃ₜ E,
        (∀ (t : Icc (-ε) ε) (L : SimplicialComplex ℝ E), L.faces.Finite →
          fF (H t : E → E) L.space) ∧
        Qe (fun p : Icc (-ε) ε × E => H p.1 p.2) ∧
        Qe (fun p : Icc (-ε) ε × E => (H p.1).symm p.2) ∧
        (∀ (t : Icc (-ε) ε) (x : E), H t x = x + ((t : ℝ) * g x) • v) ∧
        ∀ t : Icc (-ε) ε,
          (∀ x ∈ R, H t x = x) ∧
          fF (H t : E → E) d ∧
          fF (H t : E → E) T ∧
          c8 (ℝ × ℝ) (H t '' d) (H t '' b) ∧
          ∀ _ht : 0 < (t : ℝ), ∀ c : ℝ, 0 < c →
            ∃ F : (((T ∩ s₀) ∪ (R ∩ s₀)) ∩ {x | A x = c} : Set E) ≃ₜ
                (((H t '' (d ∪ (T ∩ s₀))) ∪ (R ∩ s₀)) ∩ {x | A x = c} : Set E),
              F.f8 ∧ ∀ x : ((R ∩ s₀) ∩ {x | A x = c} : Set E),
                (F ⟨x, ⟨Or.inr x.property.1, x.property.2⟩⟩ : E) = x := by
  have hkB : k ⊆ B := subset_union_right.trans hB.symm.subset
  have hdK : d ∩ K.space ⊆ {(q : E)} := by
    intro x hx
    have hxk : x ∈ k := hKk.subset hx.2
    let p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} :=
      ⟨(x, 0), hkB hxk, le_rfl, j4 x (hkB hxk)⟩
    have hCp : (C p : E) = x := acR p rfl
    exact ayF ⟨hcap.subset ⟨hx.1, hCp ▸ (C p).property⟩, hxk⟩
  obtain ⟨P, hP, hPs⟩ := Q.a8k K hQ hK
  have hdP : d ∩ P.space ⊆ {(q : E)} := by
    intro x hx
    rcases hPs.subset hx.2 with hxQ | hxK
    · exact hQd ⟨hx.1, hxQ⟩
    · exact hdK ⟨hx.1, hxK⟩
  obtain ⟨r, g, _, hmin, hmax, ajv, hgT, hgn, hgr, hgP, hgR, hgU,
      ε, hε, H, ahv, hcont, hinv, oA, hall⟩ :=
    hC.acYN
      j4 du3 A ju acR
      hd aiW q hqB ajO hpos hcap v hv P hP hdP J hJ hJR aFu aVp hU hdU
  have hgQ (x : E) (hx : x ∈ Q.space) : g x = 0 :=
    hgP x (hPs.symm.subset (Or.inl hx))
  have hgk (x : E) (hx : x ∈ k) : g x = 0 :=
    hgP x (hPs.symm.subset (Or.inr (hKk.symm.subset hx)))
  have fzt (x : E) (hx : x ∈ d) : g x ∈ Icc 0 2 ∧ (g x = 0 ↔ x = q) := by
    rw [hgr hx]
    exact hmin x hx
  have hgB (x : E) (hx : x ∈ B) : g x ≤ 2 := by
    rcases hB.subset hx with hxb | hxk
    · exact (fzt x (hd.1 hxb)).1.2
    · rw [hgk x hxk]
      norm_num
  have ck0 (x : E) (hx : x ∈ d) (hrx : r x = 2) : x ∈ b := by
    obtain ⟨p, hpb, _, hp⟩ := hmax
    exact ((hp x hx).mp hrx).symm ▸ hpb
  have geX (x : E) (hx : x ∈ d) (h : g x = 2) : x ∈ b :=
    ck0 x hx (by simpa only [hgr hx] using h)
  have gZY (x : E) (hx : x ∈ d) :
      (0 < g x → x ∈ closure (d ∩ {y | g y < g x})) ∧
        (g x < 2 → x ∈ closure (d ∩ {y | g x < g y})) := by
    constructor
    · intro hpos
      have h := (ajv x hx).1 (by simpa only [hgr hx] using hpos)
      apply closure_mono ?_ h
      rintro y ⟨hyd, hy⟩
      exact ⟨hyd, by simpa only [mem_ofPred_eq, hgr hyd, hgr hx] using hy⟩
    · intro hlt
      have h := (ajv x hx).2 (by simpa only [hgr hx] using hlt)
      apply closure_mono ?_ h
      rintro y ⟨hyd, hy⟩
      exact ⟨hyd, by simpa only [mem_ofPred_eq, hgr hyd, hgr hx] using hy⟩
  refine ⟨g, hgT, hgn, fzt, geX, gZY, hgQ, hgk, hgR, hgU,
    ε, hε, H, ahv, hcont, hinv, oA, fun t => ?_⟩
  obtain ⟨hfix, hHd, hHT, abp, ao2⟩ := hall t
  refine ⟨hfix, hHd, hHT, hd.image hHd (H t).injective.injOn, fun ht c hc => ?_⟩
  by_cases cQ : c < (t : ℝ) * 2
  · let a := c / (t : ℝ)
    have ha : a ∈ Ioo (0 : ℝ) 2 :=
      ⟨div_pos hc ht, (div_lt_iff₀ ht).mpr (by simpa only [mul_comm] using cQ)⟩
    have hca : (t : ℝ) * a = c := by dsimp [a]; field_simp [ht.ne']
    obtain ⟨L, hL, tW, oT, cjF, hLp, f, aeh, _, hball, i4v, _, _⟩ :=
      ao2 ht a ha
    rw [← hca]
    exact hC.acRu A ju acR aiW hcap aVp
      hs₀ hs₁ hcover hinter aeG (H t) hfix hB ayF ajO
      (fun x hx => hgr (hd.1 hx)) hgk K hK hKk J hJ hJR ht (mul_pos ht ha.1)
      tW oT hL cjF hLp aeh hball i4v
  · have bqD (x : E) (hx : x ∈ d) : A (H t x) = (t : ℝ) * r x := by
      rw [oA, hgr hx, add_comm x]
      change A (((t : ℝ) * r x) • v +ᵥ x) = (t : ℝ) * r x
      rw [A.map_vadd, map_smul, hv]
      change (t : ℝ) * r x * 1 + A x = (t : ℝ) * r x
      rw [aiW hx, mul_one, add_zero]
    obtain ⟨L, hL, cjF, hLp⟩ := abp c
    exact hC.rJK A ju acR aiW hcap aVp
      hs₀ hs₁ hcover hinter aeG (H t) hfix hB ayF ajO hgk
      ht hc (le_of_not_gt cQ) (fun x hx => (hmin x hx).1.2) ck0 hgB bqD
      J hJ hJR hL cjF (fun x => by
        obtain ⟨p, hbase, hval, _, htop⟩ := hLp x
        exact ⟨p, hbase, hval, htop⟩)
end Homeomorph
end
section
open Set Metric Geometry Geometry.aSp
namespace Set
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.aaXV
    {ι : Type*} [Finite ι] {B U S T d q : Set E}
    (hB : c8 P3 B S) (hU : c8 P3 U T)
    (hd : c8 (ℝ × ℝ) d q) (hdS : d ⊆ S) (hdT : d ⊆ T)
    (bYQ : (S \ d).Nonempty) (bpp : (T \ d).Nonempty)
    (hBU : B ∩ U = d) (a r : ι → Set E)
    (ha : ∀ i, c8 V3 (a i) (r i))
    (kH : ∀ i, a i ⊆ B \ S ∨ a i ⊆ U \ T)
    (hdis : Pairwise fun i j => Disjoint (a i) (a j)) :
    let outer := (S \ (d \ q)) ∪ (T \ (d \ q))
    c8 V3 (B ∪ U) outer ∧
    ∃ (f : E → Fin 4 → ℝ) (H : (B ∪ U : Set E) ≃ₜ lower), H.f8 ∧
      (∀ x : (B ∪ U : Set E), (H x : Fin 4 → ℝ) = f x) ∧
      (∀ x : (B ∪ U : Set E), (x : E) ∈ outer ↔ (H x : Fin 4 → ℝ) ∈ aAh) ∧
      (∀ i, c8 V3 (f '' a i) (f '' r i)) ∧
      (∀ i, f '' a i ⊆ lower \ aAh) ∧
      (∀ i, Disjoint upper (f '' a i)) ∧
      Pairwise (fun i j => Disjoint (f '' a i) (f '' a j)) ∧
      let p := (B ∪ U) \ ⋃ i, a i \ r i
      let P := sphere \ ((upper \ aAh) ∪ ⋃ i, (f '' a i) \ (f '' r i))
      ∃ (L : SimplicialComplex ℝ E) (F : p ≃ₜ P),
        L.faces.Finite ∧ L.space = p ∧ F.f8 ∧
        (∀ x : p, (F x : Fin 4 → ℝ) = f x) ∧
        (∀ i (x : p), (x : E) ∈ r i ↔ (F x : Fin 4 → ℝ) ∈ f '' r i) ∧
        (∀ i, (fun x : p => (F x : Fin 4 → ℝ)) ''
          ((Subtype.val : p → E) ⁻¹' r i) = f '' r i) ∧
        ((fun x : p => (F x : Fin 4 → ℝ)) ''
          ((Subtype.val : p → E) ⁻¹' outer) = aAh) := by
  let outer := (S \ (d \ q)) ∪ (T \ (d \ q))
  have hj : c8 P3 (B ∪ U) outer :=
    hB.f7j hU hd hdS hdT bYQ bpp hBU
  let coord : P3 ≃L[ℝ] V3 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  obtain ⟨e, he, heb⟩ := hj.aXz coord
  have hj3 : c8 V3 (B ∪ U) outer :=
    ⟨hj.1, closedBall (0 : V3) 1, isCompact_closedBall _ _, convex_closedBall _ _,
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩, e, he, heb⟩
  have aaXW (i : ι) : a i ⊆ (B ∪ U) \ outer := by
    intro x hx
    rcases kH i with h | h
    · have hxB := h hx
      refine ⟨Or.inl hxB.1, ?_⟩
      rintro (hxS | hxT)
      · exact hxB.2 hxS.1
      · exact hxB.2 (hdS (hBU ▸ And.intro hxB.1 (hU.1 hxT.1)))
    · have hxU := h hx
      refine ⟨Or.inr hxU.1, ?_⟩
      rintro (hxS | hxT)
      · exact hxU.2 (hdT (hBU ▸ And.intro (hB.1 hxS.1) hxU.1))
      · exact hxU.2 hxT.1
  exact ⟨hj3, hj3.aaXX a r ha aaXW hdis⟩
end Set
end
section
open Set Filter Geometry
open scoped Topology
namespace Geometry.SimplicialComplex
local notation "V3" => (Fin 3 → ℝ)
local notation "V2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
private theorem aayD
    (A : V3 →ᵃ[ℝ] ℝ) {p a : V3} (hp : A p = 0) (ha : 0 < A a) :
    ∃ F : C3 ≃ᴬ[ℝ] V3, F 0 = p ∧ ∀ z, A (F z) = z.2 := by
  let ell := A.linear
  let d : V3 := (A a)⁻¹ • (a - p)
  have hd : ell d = 1 := by
    change A.linear ((A a)⁻¹ • (a - p)) = 1
    have hsub : A.linear (a - p) = A a - A p := A.linearMap_vsub a p
    rw [map_smul, hsub, hp, sub_zero]
    exact inv_mul_cancel₀ ha.ne'
  have hell : ell ≠ 0 := by
    intro h
    have hzero : ell d = 0 := by rw [h]; rfl
    linarith
  have hker : Module.finrank ℝ ell.ker = 2 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hell
    have hdim : Module.finrank ℝ V3 = 3 := by simp
    omega
  let e : V2 ≃ₗ[ℝ] ell.ker := LinearEquiv.ofFinrankEq _ _ (by
    simp [Module.finrank_prod, hker])
  let L : C3 →ₗ[ℝ] V3 :=
    (ell.ker.subtype.comp e.toLinearMap).comp (LinearMap.fst ℝ V2 ℝ) +
      (LinearMap.snd ℝ V2 ℝ).smulRight d
  have hL (z : C3) : L z = (e z.1 : V3) + z.2 • d := rfl
  have ju (z : C3) : ell (L z) = z.2 := by
    have he0 : ell (e z.1 : V3) = 0 := (e z.1).property
    rw [hL, map_add, map_smul, he0, hd]
    simp
  have hi : Function.Injective L := by
    intro x y hxy
    have hlast : x.2 = y.2 := (ju x).symm.trans ((congrArg ell hxy).trans (ju y))
    have fO : (e x.1 : V3) = e y.1 := by
      have heq : (e x.1 : V3) + y.2 • d = (e y.1 : V3) + y.2 • d := by
        simpa only [hL, hlast] using hxy
      exact add_right_cancel heq
    exact Prod.ext (e.injective (Subtype.ext fO)) hlast
  have hsurj : Function.Surjective L := by
    intro x
    let y : ell.ker := ⟨x - ell x • d, by
      change ell (x - ell x • d) = 0
      rw [map_sub, map_smul, hd]
      simp⟩
    refine ⟨(e.symm y, ell x), ?_⟩
    rw [hL, e.apply_symm_apply]
    change x - ell x • d + ell x • d = x
    abel
  let B := (LinearEquiv.ofBijective L ⟨hi, hsurj⟩).toContinuousLinearEquiv
  let F := B.toLinearEquiv.toAffineEquiv.toContinuousAffineEquiv.trans
    (ContinuousAffineEquiv.constVAdd ℝ V3 p)
  have hF (z : C3) : F z = L z + p := add_comm _ _
  refine ⟨F, by rw [hF, map_zero, zero_add], ?_⟩
  intro z
  rw [hF]
  change A (L z +ᵥ p) = z.2
  rw [A.map_vadd, hp]
  exact (add_zero _).trans (ju z)
theorem qQt
    (K L : SimplicialComplex ℝ V3) (hK : K.faces.Finite) (hLK : L ≤ K)
    (hbound : ∀ a ∈ L.faces, a.card ≤ 3)
    {p : V3} (hp : p ∈ L.vertices) (hint : p ∈ interior K.space)
    {d rim : Set V3} (hd : c8 (Fin 2 → ℝ) d rim)
    (hdL : d ⊆ L.space) (hpd : p ∈ d \ rim)
    (hopen : IsOpen ((Subtype.val : L.space → V3) ⁻¹' (d \ rim)))
    (A : V3 →ᵃ[ℝ] ℝ) {u v : V3} (hu : u ≠ p) (hv : v ≠ p)
    (hinter : segment ℝ p u ∩ segment ℝ p v ⊆ {p})
    (hlocal : ∀ᶠ x in 𝓝 p,
      x ∈ L.space ∩ {x | A x = 0} ↔ x ∈ segment ℝ p u ∪ segment ℝ p v)
    (hneg : p ∈ closure (L.space ∩ {x | A x < 0}))
    (hpos : p ∈ closure (L.space ∩ {x | 0 < A x}))
    {O : Set V3} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ H : Qc V3 C3,
      p ∈ H.source ∧ H.source ⊆ O ∧ H p = 0 ∧
      k7 H H.source ∧
      k7 H.symm H.target ∧
      (∀ x ∈ H.source, x ∈ L.space ↔ (H x).2 = 0) ∧
      (∀ x ∈ H.source, A x = 0 ↔ (H x).1.1 = 0) ∧
      ∀ x ∈ H.source, 0 ≤ A x ↔ 0 ≤ (H x).1.1 := by
  classical
  have hpzero : A p = 0 :=
    ((mem_of_mem_nhds hlocal).mpr (Or.inl (left_mem_segment ℝ p u))).2
  obtain ⟨a, _, _, ha⟩ := mem_closure_iff.mp hpos univ isOpen_univ (mem_univ p)
  obtain ⟨F, avB, bph⟩ := aayD A hpzero ha
  have hFp : F.symm p = 0 := by rw [← avB, F.symm_apply_apply]
  have ju (x : V3) : A x = (F.symm x).2 := by
    simpa only [F.apply_symm_apply] using bph (F.symm x)
  let hKF := K.wY F.symm.toContinuousAffineMap
  let hLF := L.wY F.symm.toContinuousAffineMap
  let K' := hKF.afc F.symm.injective.injOn
  let L' := hLF.afc F.symm.injective.injOn
  have hKs : K'.space = F.symm '' K.space := hKF.akX _
  have hLs : L'.space = F.symm '' L.space := hLF.akX _
  have dWP : K'.faces = (fun s : Finset V3 => s.image F.symm) '' K.faces :=
    hKF.aq0 _
  have f6I : L'.faces = (fun s : Finset V3 => s.image F.symm) '' L.faces :=
    hLF.aq0 _
  have hLmem (x : C3) : x ∈ L'.space ↔ F x ∈ L.space := by
    rw [hLs]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [F.apply_symm_apply] using hy
    · intro hx
      exact ⟨F x, hx, F.symm_apply_apply x⟩
  have kdI : L' ≤ K' := by
    intro t ht
    change t ∈ L'.faces at ht
    change t ∈ K'.faces
    rw [f6I] at ht
    rw [dWP]
    obtain ⟨s, hs, rfl⟩ := ht
    exact ⟨s, hLK hs, rfl⟩
  have aWT (t : Finset C3) (ht : t ∈ L'.faces) : t.card ≤ 3 := by
    rw [f6I] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    exact Finset.card_image_le.trans (hbound s hs)
  have hp' : (0 : C3) ∈ L'.vertices := by
    have am4 : L'.vertices = F.symm '' L.vertices := hLF.aTS _
    rw [am4]
    exact ⟨p, hp, hFp⟩
  have hint' : (0 : C3) ∈ interior K'.space := by
    have hi : F.symm '' interior K.space = interior (F.symm '' K.space) :=
      F.symm.toHomeomorph.image_interior K.space
    rw [hKs, ← hi]
    exact ⟨p, hint, hFp⟩
  have hmem (S : Set V3) (x : C3) : x ∈ F.symm '' S ↔ F x ∈ S := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [F.apply_symm_apply] using hy
    · intro hx
      exact ⟨F x, hx, F.symm_apply_apply x⟩
  have hd' := hd.affine_image F.symm.toContinuousAffineMap F.symm.injective.injOn
  have hdL' : F.symm '' d ⊆ L'.space := by rw [hLs]; exact image_mono hdL
  have mHw : (0 : C3) ∈ F.symm '' d \ F.symm '' rim := by
    rw [Set.mem_sdiff, hmem, hmem, avB]
    exact hpd
  let back : L'.space → L.space := fun y => ⟨F y, (hLmem y).mp y.property⟩
  have e0s : Qe back :=
    (F.continuous.comp continuous_subtype_val).subtype_mk _
  have hopen' : IsOpen ((Subtype.val : L'.space → C3) ⁻¹'
      (F.symm '' d \ F.symm '' rim)) := by
    have heq : (Subtype.val : L'.space → C3) ⁻¹' (F.symm '' d \ F.symm '' rim) =
        back ⁻¹' ((Subtype.val : L.space → V3) ⁻¹' (d \ rim)) := by
      ext y
      change ((y : C3) ∈ F.symm '' d ∧ (y : C3) ∉ F.symm '' rim) ↔
        (F y ∈ d ∧ F y ∉ rim)
      rw [hmem, hmem]
    rw [heq]
    exact hopen.preimage e0s
  have acW (w : V3) : F.symm '' segment ℝ p w = segment ℝ 0 (F.symm w) := by
    have h : F.symm '' segment ℝ p w = segment ℝ (F.symm p) (F.symm w) :=
      image_segment ℝ F.symm.toAffineEquiv.toAffineMap p w
    rw [h, hFp]
  have mHx (w : V3) (x : C3) :
      x ∈ segment ℝ 0 (F.symm w) ↔ F x ∈ segment ℝ p w := by
    rw [← acW, hmem]
  have hu' : F.symm u ≠ 0 := fun h => hu (F.symm.injective (h.trans hFp.symm))
  have hv' : F.symm v ≠ 0 := fun h => hv (F.symm.injective (h.trans hFp.symm))
  have bSM : segment ℝ 0 (F.symm u) ∩ segment ℝ 0 (F.symm v) ⊆ {0} := by
    intro x hx
    have he := hinter ⟨(mHx u x).mp hx.1, (mHx v x).mp hx.2⟩
    have hx : F x = p := he
    change x = 0
    simpa only [F.symm_apply_apply, hFp] using congrArg F.symm hx
  have bbJ : ∀ᶠ x in 𝓝 (0 : C3),
      x ∈ L'.space ∩ {x | x.2 = 0} ↔
        x ∈ segment ℝ 0 (F.symm u) ∪ segment ℝ 0 (F.symm v) := by
    have ht : Tendsto F (𝓝 0) (𝓝 p) := avB ▸ F.continuous.tendsto 0
    filter_upwards [ht.eventually hlocal] with x hx
    simpa only [mem_inter_iff, mem_ofPred_eq, mem_union, hLmem, mHx, bph] using hx
  have hsign (q : ℝ → Prop) (hq : p ∈ closure (L.space ∩ {x | q (A x)})) :
      (0 : C3) ∈ closure (L'.space ∩ {x | q x.2}) := by
    have heq : F.symm '' (L.space ∩ {x | q (A x)}) = L'.space ∩ {x | q x.2} := by
      ext x
      rw [hmem, mem_inter_iff, mem_inter_iff, hLmem]
      simp only [mem_ofPred_eq, bph]
    have hc : F.symm '' closure (L.space ∩ {x | q (A x)}) =
        closure (F.symm '' (L.space ∩ {x | q (A x)})) :=
      F.symm.toHomeomorph.image_closure _
    rw [← heq, ← hc]
    exact ⟨p, hq, hFp⟩
  obtain ⟨T, aGz, hTO, hT0, aw1, eBX, aayF, aIi⟩ :=
    K'.aayG L' (hKF.apx _ hK)
      kdI aWT hp' hint' hd' hdL' mHw hopen' hu' hv' bSM bbJ
      (hsign (fun t => t < 0) hneg) (hsign (fun t => 0 < t) hpos)
      (hO.preimage F.continuous) (by simpa only [mem_preimage, avB] using hpO)
  let H := F.symm.toHomeomorph.toOpenPartialHomeomorph.trans T
  have hsource (x : V3) : x ∈ H.source ↔ F.symm x ∈ T.source := by
    change x ∈ univ ∩ F.symm ⁻¹' T.source ↔ _
    exact and_iff_right (mem_univ x)
  have hPL : k7 T T.source ∧
      k7 T.symm T.target := aw1
  refine ⟨H, (hsource p).mpr (hFp.symm ▸ aGz), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h := hTO ((hsource x).mp hx)
    simpa only [mem_preimage, F.apply_symm_apply] using h
  · change T (F.symm p) = 0
    rw [hFp, hT0]
  · exact hPL.1.comp
      (adV F.symm.toContinuousAffineMap isOpen_univ)
  · exact ((adV F.toContinuousAffineMap isOpen_univ).comp
      hPL.2).mono H.open_target (fun _ hx => ⟨hx.1, mem_univ _⟩)
  · intro x hx
    change x ∈ L.space ↔ (T (F.symm x)).2 = 0
    have h := eBX (F.symm x) ((hsource x).mp hx)
    simpa only [hLmem, F.apply_symm_apply] using h
  · intro x hx
    exact (ju x ▸ aayF (F.symm x) ((hsource x).mp hx))
  · intro x hx
    exact (ju x ▸ aIi (F.symm x) ((hsource x).mp hx))
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E] [DecidableEq E]
  (K L : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype L.faces]
omit [Fintype L.faces] in
open Classical in
theorem mNn (hLK : L ≤ K)
    {p : E} (hp : p ∈ L.vertices) {s : Finset E} (hsc : s.card = 2) (hps : p ∈ s) :
    (K.m6 s).space ⊆
      ((K.m6 {p}).link p).space := by
  classical
  have hstrict : ({p} : Finset E) ⊂ s := by
    apply (Finset.singleton_subset_iff.mpr hps).ssubset_of_ne
    intro he
    have hc := congrArg Finset.card he
    simp only [Finset.card_singleton, hsc] at hc
    omega
  simpa only [Finset.centroid_singleton, id_eq] using
    zV (K.eg9 (hLK hp) hstrict)
open Classical in
theorem aaW7 (hLK : L ≤ K)
    {p : E} (hp : p ∈ L.vertices) :
    (L.m6 {p}).space ∩
        ((K.m6 {p}).link p).space =
      ⋃ s ∈ L.faces, ⋃ (_ : s.card = 2), ⋃ (_ : p ∈ s),
        (L.m6 s).space := by
  classical
  let N := K.m6 {p}
  let M := L.m6 {p}
  have hMN : M ≤ N := K.bG0 L hLK {p}
  have ab8 : M.jZ p = M := by
    simpa only [M, Finset.centroid_singleton, id_eq] using
      L.bpt hp
  have ace : (M.link p).space = M.space ∩ (N.link p).space :=
    N.cEv M hMN p ab8
  ext x
  constructor
  · intro hx
    have hxM : x ∈ (M.link p).space := ace.symm.subset hx
    obtain ⟨f, hf, hxf⟩ := SimplicialComplex.mem_space_iff.mp hxM
    obtain ⟨a, ha, q7, hchain, hfa⟩ :=
      (L.bD8 f).mp hf.1.1
    have z4 (u : Finset E) (hu : u ∈ a) : p ∈ u ∧ u ≠ {p} := by
      have hcu : u.centroid ℝ id ∈ f := by
        rw [hfa]
        exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
      obtain ⟨v, hv, hpv, hvu⟩ := hf.1.2 _ hcu
      have he : (⟨v, hv⟩ : L.faces) = ⟨u, q7 u hu⟩ :=
        L.aGt hvu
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
    have hnot : ¬ v ⊆ {p} := fun h => (z4 v hv).2
      (Finset.Subset.antisymm h (Finset.singleton_subset_iff.mpr (z4 v hv).1))
    obtain ⟨q, hqv, bEZ⟩ := Finset.not_subset.mp hnot
    have hqp : q ≠ p := by simpa only [Finset.mem_singleton] using bEZ
    let s : Finset E := {p, q}
    have hps : p ∈ s := Finset.mem_insert_self _ _
    have hsv : s ⊆ v := Finset.insert_subset_iff.mpr
      ⟨(z4 v hv).1, Finset.singleton_subset_iff.mpr hqv⟩
    have hs : s ∈ L.faces := L.down_closed (q7 v hv) hsv ⟨p, hps⟩
    have hcard : s.card = 2 := by simp only [s, Finset.card_pair (Ne.symm hqp)]
    have cKU : f ∈ (L.m6 s).faces := by
      refine ⟨hf.1.1, ?_⟩
      intro y hy
      obtain ⟨u, hu, huy⟩ := Finset.mem_image.mp (hfa ▸ hy)
      exact ⟨u, q7 u hu, hsv.trans (asM u hu), huy⟩
    exact mem_iUnion₂.mpr ⟨s, hs, mem_iUnion₂.mpr
      ⟨hcard, hps, (L.m6 s).convexHull_subset_space cKU hxf⟩⟩
  · intro hx
    obtain ⟨s, hs, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨hcard, hps, hx⟩ := mem_iUnion₂.mp hx
    refine ⟨zV
      (L.a04 (Finset.singleton_subset_iff.mpr hps)) hx, ?_⟩
    exact K.mNn L hLK hp hcard hps
      (zV (K.bG0 L hLK s) hx)
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem aaKx
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R D : Set X}
    (hR : IsCompact R) (he : j3 e R) (hDR : D ⊆ R)
    (b : adW e D (frontier D)) :
    ∃ (s : Finset R) (F : X → (s → ℝ × V3))
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 3 → SimplicialComplex ℝ (s → ℝ × V3))
      (H : R ≃ₜ K.space) (g : (s → ℝ × V3) → R)
      (HB : (A 0).space ≃ₜ frontier R) (hK : K.faces.Finite)
      (hL : (A 0).faces.Finite),
      let : Fintype K.faces := hK.fintype
      let : Fintype (A 0).faces := hL.fintype
      ∃ T : SimplicialComplex.cwo K (A 0),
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
      (∀ t ∈ (A 0).faces, t.card = 2 →
        c8 ℝ (K.aaQ t).space ((A 0).aaQ t).space) ∧
      ∀ t ∈ (A 0).faces, t.card = 2 → ∃ P : (s → ℝ × V3) × ℝ → (s → ℝ × V3),
        fF P (((A 0).m6 t).space ×ˢ I) ∧
        InjOn P (((A 0).m6 t).space ×ˢ I) ∧
        P '' (((A 0).m6 t).space ×ˢ I) = (K.m6 t).space ∧
        (∀ x ∈ ((A 0).m6 t).space, P (x, 0) = x) ∧
        (∀ u ∈ (A 0).faces, t ⊆ u → u.card = 3 → ∀ r ∈ I,
          P (u.centroid ℝ id, r) = T.map u r) ∧
        (∀ x ∈ ((A 0).m6 t).space ×ˢ I,
          P x ∈ (A 0).space ↔ x.2 = 0) ∧
        ∀ x ∈ ((A 0).m6 t).space ×ˢ I,
          P x ∈ ((K.m6 t).link (t.centroid ℝ id)).space ↔
            x.1 ∈ ((A 0).m6 t).space ∩
              ((K.m6 t).link (t.centroid ℝ id)).space ∨ x.2 = 1 := by
  classical
  obtain ⟨s, F, K, A, H, g, HB, hK, hFc, hF, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, abw, hpure, ac6, bGX, hHB, dH2, clK, cDu,
    _, u6⟩ := aaKy hR he hDR b
  let : Fintype K.faces := hK.fintype
  let hL := (hA 0).2.1
  let : Fintype (A 0).faces := hL.fintype
  obtain ⟨T⟩ := K.mEJ (A 0) (hA 0).1 hpure dH2
    (fun t ht htc => (bGX t ((hA 0).1 ht) htc).1 ht)
  have mKS : ∀ t ∈ (A 0).faces, t.card ≤ 3 := by
    intro t ht
    obtain ⟨u, _, htu, huc⟩ := dH2 t ht
    exact (Finset.card_le_card htu).trans (le_of_eq huc)
  refine ⟨s, F, K, A, H, g, HB, hK, hL, T, hFc, hF, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, abw, hpure, ac6, bGX, hHB, dH2, clK, cDu,
    u6, ?_⟩
  intro t ht htc
  exact T.ft4 (hA 0).1 mKS (hA 0).2.2 ht htc
    (clK t ht htc) (u6 t ht htc)
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem qRF
    {E : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : asa S) :
    Nat.card (ConnectedComponents S) = 0 ↔ S = ∅ := by
  obtain ⟨m,k,P,hP,hcover,hdis⟩ := hS
  have hconn (i : Fin m) : IsConnected ((P i).boundary ℝ) := by
    obtain ⟨e⟩ := (P i).blL (hP i).2 (hP i).1
    exact isConnected_iff_connectedSpace.mpr (e.connectedSpace_iff.mpr inferInstance)
  have hcount := Poincare.Topology.eAG
    (fun i => (P i).boundary ℝ) (fun i => (P i).isClosed_boundary) hconn hdis hcover.symm
  have hcm : Nat.card (ConnectedComponents S) = m := by simpa using hcount
  constructor
  · intro hz
    have hm : m = 0 := hcm.symm.trans hz
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨i,_⟩ := mem_iUnion.mp (hcover.subset hx)
    have := i.isLt
    omega
  · intro hzero
    by_contra hne
    have hm : 0 < m := by omega
    obtain ⟨x,hx⟩ := (hconn ⟨0,hm⟩).nonempty
    have hxS := hcover.symm.subset (mem_iUnion_of_mem ⟨0,hm⟩ hx)
    simp only [hzero,mem_empty_iff_false] at hxS
theorem aaCF
    {X I : Type*} [Qd X] [Finite I]
    (C : I → Set X) (hclosed : ∀ i, IsClosed (C i))
    (hconn : ∀ i, IsConnected (C i))
    (hdis : Pairwise fun i j => Disjoint (C i) (C j))
    {S L : Set X} (hcover : (⋃ i, C i) = S)
    (hLS : L ⊆ S) (hL : IsConnected L) (hLc : IsClosed L)
    (awd : IsClosed (S \ L)) :
    Nat.card (ConnectedComponents ↥(S \ L)) + 1 =
      Nat.card (ConnectedComponents S) := by
  classical
  obtain ⟨x,hx⟩ := hL.nonempty
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hcover.superset (hLS hx))
  have xO := Poincare.Topology.eeQ
    C hclosed (fun i => (hconn i).isPreconnected) hdis hcover hj
  have hLC : L ⊆ C j := xO ▸ hL.isPreconnected.subset_connectedComponentIn hx hLS
  have hCjS : C j ⊆ S := fun _ hz => hcover.subset (mem_iUnion_of_mem j hz)
  have hCL : C j ⊆ L := by
    have hsplit := isPreconnected_iff_subset_of_disjoint_closed.mp
      (hconn j).isPreconnected L (S \ L) hLc awd
      (fun z hz => by
        by_cases hzL : z ∈ L
        · exact Or.inl hzL
        · exact Or.inr ⟨hCjS hz,hzL⟩)
      (by simp only [inter_sdiff_self, inter_empty])
    rcases hsplit with h | h
    · exact h
    · exact False.elim ((h hj).2 hx)
  have hLj : L = C j := Subset.antisymm hLC hCL
  have hrest : (⋃ i : {i : I // i ≠ j}, C i) = S \ L := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      refine ⟨hcover.subset (mem_iUnion_of_mem i.val hi),?_⟩
      rw [hLj]
      exact fun h => disjoint_left.mp (hdis i.property) hi h
    · rintro ⟨hz,hzL⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover.superset hz)
      have hij : i ≠ j := by
        intro he
        exact hzL (hLj.symm ▸ (he ▸ hi))
      exact mem_iUnion_of_mem ⟨i,hij⟩ hi
  rw [Poincare.Topology.eAG
    (fun i : {i : I // i ≠ j} => C i) (fun i => hclosed i) (fun i => hconn i)
    (fun i k hik => hdis (fun h => hik (Subtype.ext h))) hrest,
    Poincare.Topology.eAG C hclosed hconn hdis hcover]
  let _ := Fintype.ofFinite I
  have hcount : Nat.card {i : I // i ≠ j} = Nat.card I - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    simpa only [Fintype.card_subtype_eq] using
      Fintype.card_subtype_compl (fun i : I => i = j)
  have hpos : 0 < Nat.card I := Finite.card_pos_iff.mpr ⟨j⟩
  omega
theorem aaCH
    {E : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : asa S)
    {n : ℕ} (L : Polygon E (n + 3))
    (hinj : Function.Injective L) (alO : L.vH)
    (hLS : L.boundary ℝ ⊆ S) (awd : Qf (S \ L.boundary ℝ)) :
    Nat.card (ConnectedComponents ↥(S \ L.boundary ℝ)) + 1 =
      Nat.card (ConnectedComponents S) := by
  obtain ⟨m,k,P,hP,hcover,hdis⟩ := hS
  have hconn (i : Fin m) : IsConnected ((P i).boundary ℝ) := by
    obtain ⟨e⟩ := (P i).blL (hP i).2 (hP i).1
    exact isConnected_iff_connectedSpace.mpr (e.connectedSpace_iff.mpr inferInstance)
  have hL : IsConnected (L.boundary ℝ) := by
    obtain ⟨e⟩ := L.blL alO hinj
    exact isConnected_iff_connectedSpace.mpr (e.connectedSpace_iff.mpr inferInstance)
  exact aaCF (fun i => (P i).boundary ℝ)
    (fun i => (P i).isClosed_boundary) hconn hdis hcover.symm hLS hL
    L.isClosed_boundary awd.isClosed
theorem qRG
    {E : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    {S A B : Set E} (hS : asa S)
    (hA : IsClosed A) (hB : IsClosed B) (hdis : Disjoint A B) (hcover : A ∪ B = S) :
    Nat.card (ConnectedComponents A) + Nat.card (ConnectedComponents B) =
      Nat.card (ConnectedComponents S) := by
  classical
  obtain ⟨m,k,P,hP,cwA,aLv⟩ := hS
  obtain ⟨I,hI,hIc,mIE,aaCI⟩ := Polygon.mIF
    k P (fun i => (hP i).2) (fun i => (hP i).1) aLv hA hB hdis
    (hcover.trans cwA)
  have hconn (i : Fin m) : IsConnected ((P i).boundary ℝ) := by
    obtain ⟨e⟩ := (P i).blL (hP i).2 (hP i).1
    exact isConnected_iff_connectedSpace.mpr (e.connectedSpace_iff.mpr inferInstance)
  rw [Poincare.Topology.eAG
    (fun i : I => (P i).boundary ℝ) (fun i => (P i).isClosed_boundary)
    (fun i => hconn i) mIE hI.symm,
    Poincare.Topology.eAG
    (fun i : (Iᶜ : Set (Fin m)) => (P i).boundary ℝ) (fun i => (P i).isClosed_boundary)
    (fun i => hconn i) aaCI hIc.symm,
    Poincare.Topology.eAG
    (fun i => (P i).boundary ℝ) (fun i => (P i).isClosed_boundary)
    hconn aLv cwA.symm, ← Nat.card_sum]
  exact Nat.card_congr (Equiv.Set.sumCompl I)
theorem aaCD
    {E : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    {S A B : Set E} (hS : asa S)
    {n : ℕ} (L : Polygon E (n + 3))
    (hinj : Function.Injective L) (alO : L.vH)
    (hLS : L.boundary ℝ ⊆ S) (awd : Qf (S \ L.boundary ℝ))
    (hA : IsClosed A) (hB : IsClosed B) (hdis : Disjoint A B)
    (hcover : A ∪ B = S \ L.boundary ℝ) :
    Nat.card (ConnectedComponents A) + Nat.card (ConnectedComponents B) + 1 =
        Nat.card (ConnectedComponents S) ∧
      Nat.card (ConnectedComponents A) < Nat.card (ConnectedComponents S) ∧
      Nat.card (ConnectedComponents B) < Nat.card (ConnectedComponents S) := by
  have oL : L.boundary ℝ ∪ (S \ L.boundary ℝ) = S := union_sdiff_cancel hLS
  have hp := (oL.symm ▸ hS).iOm L.isClosed_boundary awd.isClosed
    disjoint_sdiff_right
  have blA := aaCH hS L hinj alO hLS awd
  have asY := qRG hp.2 hA hB hdis hcover
  omega
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "ClosedCube" => Set.prod (Set.prod (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1)) (Icc (-1 : ℝ) 1)
local notation "OpenCube" => Set.prod (Set.prod (Ioo (-1 : ℝ) 1) (Ioo (-1 : ℝ) 1)) (Ioo (-1 : ℝ) 1)
theorem aaB4
    {X : Type*} [Qd X] [T2Space X] {S R : Set X}
    (hS : IsClosed S) (hSR : S ⊆ interior R)
    (p : P3 → X) (hp : ContinuousOn p ClosedCube)
    (ahi : ∀ z ∈ ClosedCube,
      (|z.1.1| = 1 ∨ |z.1.2| = 1) → p z ∈ frontier R)
    (hinner : MapsTo p OpenCube (interior R))
    (Q : Qc X V3) (H : V3 ≃ᴬ[ℝ] P3)
    (hQT : Q.target = H ⁻¹' OpenCube)
    (ae5 : ∀ z ∈ OpenCube, Q.symm (H.symm z) = p z) :
    ∃ J : SimplicialComplex ℝ V3,
      J.faces.Finite ∧ J.space ⊆ Q.target ∧ Convex ℝ J.space ∧
      MapsTo Q.symm J.space (interior R) ∧
      (∀ x ∈ Q '' (S ∩ Q.source) ∩ J.space,
        (H x).2 ∈ Ioo (-(1/2 : ℝ)) (1/2) → x ∈ interior J.space) ∧
      ∀ z ∈ ClosedCube, z.2 ∈ Ioo (-(1/2 : ℝ)) (1/2) → p z ∈ S →
        H.symm z ∈ interior J.space := by
  let C : Set P3 := (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ Icc (-(3/4 : ℝ)) (3/4)
  have hC : Qf C := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have mII : C ⊆ ClosedCube := by
    intro z hz
    exact ⟨hz.1,by constructor <;> linarith [hz.2.1,hz.2.2]⟩
  let T : Set P3 := C ∩ p ⁻¹' S
  have hT : Qf T := hC.of_isClosed_subset
    ((hp.mono mII).preimage_isClosed_of_isClosed hC.isClosed hS) inter_subset_left
  let f : P3 → ℝ := fun z => max |z.1.1| |z.1.2|
  have hf : Qe f := (continuous_abs.comp (continuous_fst.comp continuous_fst)).max
    (continuous_abs.comp (continuous_snd.comp continuous_fst))
  have hflt : ∀ z ∈ T, f z < 1 := by
    intro z hz
    have hz0 : |z.1.1| ≤ 1 := abs_le.mpr hz.1.1.1
    have hz1 : |z.1.2| ≤ 1 := abs_le.mpr hz.1.1.2
    have cGU : |z.1.1| ≠ 1 := fun heq =>
      (ahi z (mII hz.1) (Or.inl heq)).2 (hSR hz.2)
    have hne1 : |z.1.2| ≠ 1 := fun heq =>
      (ahi z (mII hz.1) (Or.inr heq)).2 (hSR hz.2)
    exact max_lt (lt_of_le_of_ne hz0 cGU) (lt_of_le_of_ne hz1 hne1)
  obtain ⟨r,hr0,hr1,hfr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z ∈ T, f z < r := by
    rcases T.eq_empty_or_nonempty with hTe | bqc
    · exact ⟨1/2,by norm_num,by norm_num,fun z hz => (hTe ▸ hz).elim⟩
    · obtain ⟨z,hz,hmax⟩ := hT.exists_isMaxOn bqc hf.continuousOn
      have hpos : 0 ≤ f z := le_trans (abs_nonneg _) (le_max_left _ _)
      refine ⟨(f z+1)/2,by linarith,by linarith [hflt z hz],?_⟩
      intro w hw
      have hle : f w ≤ f z := hmax hw
      linarith [hflt z hz]
  let B : Set P3 := (Icc (-r) r ×ˢ Icc (-r) r) ×ˢ Icc (-(3/4 : ℝ)) (3/4)
  have keg : B ⊆ OpenCube := by
    intro z hz
    exact ⟨⟨⟨by linarith [hz.1.1.1],by linarith [hz.1.1.2]⟩,
      ⟨by linarith [hz.1.2.1],by linarith [hz.1.2.2]⟩⟩,
      ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩
  have f6Y : Convex ℝ B := (convex_Icc (-r) r).prod (convex_Icc (-r) r) |>.prod
    (convex_Icc (-(3/4 : ℝ)) (3/4))
  have jyX := ((aa2 (show -r < r by linarith)).prod
    (aa2 (show -r < r by linarith))).prod
    (aa2 (show -(3/4 : ℝ) < 3/4 by norm_num))
  have himage := jyX.affine_image H.symm.toContinuousAffineMap H.symm.injective.injOn
  obtain ⟨J,_,hJ,hJs,_⟩ := himage.aN8
  have a1w : J.space = H ⁻¹' B := by
    rw [hJs]
    exact congrFun H.toHomeomorph.image_symm B
  have hBint : interior B = (Ioo (-r) r ×ˢ Ioo (-r) r) ×ˢ Ioo (-(3/4 : ℝ)) (3/4) := by
    simp only [B, interior_prod_eq, interior_Icc]
  have kS : ∀ z ∈ ClosedCube, z.2 ∈ Ioo (-(1/2 : ℝ)) (1/2) → p z ∈ S →
      z ∈ interior B := by
    intro z hz hzt hzS
    have hzT : z ∈ T := ⟨⟨hz.1,by constructor <;> linarith [hzt.1,hzt.2]⟩,hzS⟩
    have hfz := hfr z hzT
    have hz0 : |z.1.1| < r := (le_max_left _ _).trans_lt hfz
    have hz1 : |z.1.2| < r := (le_max_right _ _).trans_lt hfz
    rw [hBint]
    exact ⟨⟨abs_lt.mp hz0,abs_lt.mp hz1⟩,by constructor <;> linarith [hzt.1,hzt.2]⟩
  have dmh : interior J.space = H ⁻¹' interior B := by
    rw [a1w]
    exact (H.toHomeomorph.preimage_interior B).symm
  refine ⟨J,hJ,?_,?_,?_,?_,?_⟩
  · rw [a1w,hQT]
    exact preimage_mono keg
  · rw [a1w]
    exact f6Y.affine_preimage H.toAffineEquiv.toAffineMap
  · intro x hx
    have hxB := a1w.subset hx
    have hv := ae5 (H x) (keg hxB)
    rw [H.symm_apply_apply] at hv
    rw [hv]
    exact hinner (keg hxB)
  · intro x hx hxt
    rw [dmh]
    obtain ⟨y,⟨hyS,hyQ⟩,hyx⟩ := hx.1
    have hxB := a1w.subset hx.2
    have hxo := keg hxB
    have hxc : H x ∈ ClosedCube :=
      ⟨⟨⟨hxo.1.1.1.le,hxo.1.1.2.le⟩,⟨hxo.1.2.1.le,hxo.1.2.2.le⟩⟩,
        ⟨hxo.2.1.le,hxo.2.2.le⟩⟩
    apply kS (H x) hxc hxt
    rw [← ae5 (H x) hxo,H.symm_apply_apply,← hyx,Q.left_inv hyQ]
    exact hyS
  · intro z hz hzt hzS
    rw [dmh]
    change H (H.symm z) ∈ interior B
    rw [H.apply_symm_apply]
    exact kS z hz hzt hzS
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
private noncomputable def aaCO : P3 ≃ᴬ[ℝ] P3 :=
  let L : P3 ≃ₗ[ℝ] P3 :=
    { toFun := fun z => ((z.2,z.1.2),z.1.1)
      invFun := fun z => ((z.2,z.1.2),z.1.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  L.toContinuousLinearEquiv.toContinuousAffineEquiv
theorem oG.aaBP
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qc X V3} {S : Set X}
    (s : oG e S) (Q : Qc X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (J P : SimplicialComplex ℝ V3) (hJ : J.faces.Finite)
    (hJQ : J.space ⊆ Q.target) (hP : P.faces.Finite)
    (hPs : P.space = Q '' (S ∩ Q.source) ∩ J.space)
    (A : V3 →ᵃ[ℝ] ℝ) (hreg : ∀ v ∈ P.vertices, A v ≠ 0)
    {w : V3} (hwP : w ∈ P.space) (hwJ : w ∈ interior J.space) (hwA : A w = 0)
    {O : Set V3} (hO : IsOpen O) (hwO : w ∈ O) :
    ∃ B : Qc V3 P3,
      w ∈ B.source ∧ B.source ⊆ O ∩ interior J.space ∧ B w = 0 ∧
      k7 B B.source ∧
      k7 B.symm B.target ∧
      (∀ x ∈ B.source, Q.symm x ∈ S ↔ (B x).2 = 0) ∧
      ∀ x ∈ B.source, A x = (B x).1.1 := by
  classical
  have hbound : ∀ a ∈ P.faces, a.card ≤ 3 :=
    fun a ha => s.qN1 Q hQ J P hJ hJQ hPs ha
  have aar (x : V3) (hx : x ∈ interior J.space) :
      Q.symm x ∈ S ↔ x ∈ P.space := by
    rw [hPs]
    have hxQ := hJQ (interior_subset hx)
    constructor
    · intro h
      exact ⟨⟨Q.symm x,⟨h,Q.map_target hxQ⟩,Q.right_inv hxQ⟩,interior_subset hx⟩
    · rintro ⟨⟨y,⟨hy,hyQ⟩,hxy⟩,_⟩
      rw [← hxy,Q.left_inv hyQ]
      exact hy
  obtain ⟨a,ha,hwa⟩ := P.aYl hP hwP
  have hapos := Finset.card_pos.mpr (P.nonempty_of_mem_faces ha)
  have hahi := hbound a ha
  have hane : a.card ≠ 1 := by
    intro h
    obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp h
    have hwv : w = v := by
      simpa only [Finset.coe_singleton,convexHull_singleton,mem_singleton_iff] using
        intrinsicInterior_subset hwa
    exact hreg v ha (hwv ▸ hwA)
  obtain ⟨v,hv⟩ := P.nonempty_of_mem_faces ha
  have hvA := hreg v (P.ala ha hv)
  by_cases ha2 : a.card = 2
  · obtain ⟨d,r,hd,hdP,hwd,hopen⟩ :=
      s.f56 Q hQ J P hJ hJQ hP hPs hwP hwJ
    obtain ⟨B,hwB,hBO,hBw,hB,hBi,hBP,hBA⟩ :=
      P.qQE hP hbound ha ha2 A hwa hwA
        ⟨v,hv,hvA⟩ hd hdP hwd hopen (hO.inter isOpen_interior) ⟨hwO,hwJ⟩
    let E := aaCO
    let G := B.trans E.toHomeomorph.toOpenPartialHomeomorph
    have hsource : G.source = B.source := by
      change B.source ∩ B ⁻¹' univ = B.source
      simp
    refine ⟨G,hsource.symm.subset hwB,hsource.subset.trans hBO,?_,?_,?_,?_,?_⟩
    · change E (B w) = 0
      rw [hBw]
      rfl
    · exact (adV E.toContinuousAffineMap isOpen_univ).comp hB
    · exact hBi.comp (adV E.symm.toContinuousAffineMap isOpen_univ)
    · intro x hx
      exact (aar x (hBO (hsource.subset hx)).2).trans (hBP x (hsource.subset hx))
    · intro x hx
      exact hBA x (hsource.subset hx)
  · have ha3 : a.card = 3 := by omega
    have hmax : ∀ b ∈ P.faces, a ⊆ b → b = a := by
      intro b hb hab
      exact (Finset.eq_of_subset_of_card_le hab (by have := hbound b hb; omega)).symm
    obtain ⟨U,hU,hwU,hPU⟩ := P.eZ0 hP ha hmax hwa
    have eB7 : w ∈ affineSpan ℝ (a : Set V3) :=
      convexHull_subset_affineSpan (s := (a : Set V3)) (intrinsicInterior_subset hwa)
    have iOn : v ∈ affineSpan ℝ (a : Set V3) := subset_affineSpan ℝ _ hv
    obtain ⟨F,avB,hFA,hFP⟩ := (affineSpan ℝ (a : Set V3)).eBV
      (by simp) (P.bzb ha ha3) A
      ⟨v,iOn,w,eB7,by simpa only [hwA] using hvA⟩ eB7
    let V := (O ∩ interior J.space) ∩ U
    let B := F.symm.toHomeomorph.toOpenPartialHomeomorphOfImageEq V
      ((hO.inter isOpen_interior).inter hU) (F.symm '' V) rfl
    refine ⟨B,⟨⟨hwO,hwJ⟩,hwU⟩,inter_subset_left,?_,?_,?_,?_,?_⟩
    · change F.symm w = 0
      rw [← avB,F.symm_apply_apply]
    · exact adV F.symm.toContinuousAffineMap B.open_source
    · exact adV F.toContinuousAffineMap B.open_target
    · intro x hx
      have h := hFP (F.symm x)
      rw [F.apply_symm_apply] at h
      exact (aar x hx.1.2).trans ((hPU x hx.2).trans h)
    · intro x _
      change A x = (F.symm x).1.1
      have h := hFA (F.symm x)
      simpa only [F.apply_symm_apply,hwA,zero_add] using h
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aeQ
theorem aaUp
    {E F : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
    (K : SimplicialComplex ℝ E) {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    {B R D r C : Set F} (hB : c8 (Fin 3 → ℝ) B R)
    (hD : c8 (ℝ × ℝ) D r) (hDR : D ⊆ R)
    (hC : IsClosed C) (hcover : R ⊆ D ∪ C) : r ⊆ C := by
  have abY : (R \ D).Nonempty := by
    by_contra hne
    have hRD : R ⊆ D := by
      intro x hx
      by_contra hxd
      exact hne ⟨x,hx,hxd⟩
    have heq : D = R := Subset.antisymm hDR hRD
    obtain ⟨J,_,hJ,hJs,_,_⟩ := hD.aN8
    have hc1 := (gS7 hD (by simp [Module.finrank_prod])
      J hJ hJs).2
    have hc2 := (qX2 K ht ht4 hB J hJ
      (hJs.trans heq)).2
    omega
  have hN := hB.cc1 (by simp) hD hDR abY
  have hNC : R \ (D \ r) ⊆ C := by
    rw [←hN.closure_sdiff]
    apply closure_minimal ?_ hC
    intro x hx
    rcases hcover hx.1.1 with hxD | hxC
    · exact (hx.1.2 ⟨hxD,hx.2⟩).elim
    · exact hxC
  exact hN.1.trans hNC
theorem qX1
    {E F ι : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F] [Finite ι]
    (K : SimplicialComplex ℝ E) {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    {B R U : Set F} (hB : c8 (Fin 3 → ℝ) B R)
    (A r : ι → Set F) (hA : ∀ i, c8 (ℝ × ℝ) (A i) (r i))
    (hAR : ∀ i, A i ⊆ R) (hdis : Pairwise fun i j => Disjoint (A i) (A j))
    (hU : IsClosed U) (hcover : R ⊆ (⋃ i, A i) ∪ U)
    (kS : ∀ i, A i ∩ U ⊆ r i) : ∀ i, A i ∩ U = r i := by
  classical
  intro i
  have hrest : IsClosed ((⋃ j : {j // j ≠ i}, A j) ∪ U) :=
    (isClosed_iUnion_of_finite fun j : {j // j ≠ i} => (hA j).isCompact.isClosed).union hU
  have hcov : R ⊆ A i ∪ ((⋃ j : {j // j ≠ i}, A j) ∪ U) := by
    intro x hx
    rcases hcover hx with hxA | hxU
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hxA
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hj)
      · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩))
    · exact Or.inr (Or.inr hxU)
  have hr := aaUp K ht ht4 hB (hA i)
    (hAR i) hrest hcov
  apply Subset.antisymm (kS i)
  intro x hx
  refine ⟨(hA i).1 hx,?_⟩
  rcases hr hx with bcD | hxU
  · obtain ⟨j,hj⟩ := mem_iUnion.mp bcD
    exact (disjoint_left.mp (hdis j.2.symm) ((hA i).1 hx) hj).elim
  · exact hxU
end PoincareMT.aY.aeQ
end
section
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
theorem aaT4
    {E : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    {N S B C T q r : Set E}
    (hN : c8 ((ℝ × ℝ) × ℝ) N S)
    (hB : c8 (ℝ × ℝ) B q)
    (hcover : (B ∪ C) ∪ T = S) (hBC : Disjoint B C)
    (hBT : B ∩ T = q) (hCT : C ∩ T = r)
    (J : (q ×ˢ I : Set (E × ℝ)) ≃ₜ T) (hJ : J.f8)
    (bCu : ∀ (x : E) (hx : x ∈ q), (J ⟨(x, 0), hx, le_rfl, zero_le_one⟩ : E) = x)
    (kgk : ∀ x, (J x : E) ∈ q ↔ (x : E × ℝ).2 = 0)
    (fuo : ∀ x, (J x : E) ∈ r ↔ (x : E × ℝ).2 = 1) :
    ∃ H : (B ×ˢ I : Set (E × ℝ)) ≃ₜ N, H.f8 ∧
      (∀ (x : E) (hx : x ∈ B), (H ⟨(x, 0), hx, le_rfl, zero_le_one⟩ : E) = x) ∧
      (∀ x : (q ×ˢ I : Set (E × ℝ)),
        (H ⟨x, hB.1 x.property.1, x.property.2⟩ : E) = J x) ∧
      (∀ x, (H x : E) ∈ B ↔ (x : E × ℝ).2 = 0) ∧
      (∀ x, (H x : E) ∈ C ↔ (x : E × ℝ).2 = 1) ∧
      (∀ x, (H x : E) ∈ T ↔ (x : E × ℝ).1 ∈ q) := by
  classical
  have hBS : B ⊆ S := fun x hx => hcover.subset (Or.inl (Or.inl hx))
  have hCS : C ⊆ S := fun x hx => hcover.subset (Or.inl (Or.inr hx))
  have hTS : T ⊆ S := fun x hx => hcover.subset (Or.inr hx)
  have hJB (x : (q ×ˢ I : Set (E × ℝ))) : (J x : E) ∈ B ↔ (x : E × ℝ).2 = 0 := by
    constructor
    · exact fun hx => (kgk x).mp (hBT.subset ⟨hx, (J x).property⟩)
    · exact fun hx => hB.1 ((kgk x).mpr hx)
  have hout : (S \ B).Nonempty := by
    obtain ⟨n, P, _, _, hPq⟩ := hB.bIv
    have hp : P 0 ∈ q := hPq ▸ P.aWK 0
    let x : (q ×ˢ I : Set (E × ℝ)) := ⟨(P 0, 1), hp, zero_le_one, le_rfl⟩
    exact ⟨J x, hTS (J x).property, fun h => one_ne_zero ((hJB x).mp h)⟩
  obtain ⟨f, hf, hval⟩ := hJ
  have hfi : InjOn f (q ×ˢ I) := by
    intro x hx y hy he
    have hJe : J ⟨x, hx⟩ = J ⟨y, hy⟩ := Subtype.ext
      ((hval ⟨x, hx⟩).trans (he.trans (hval ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (J.injective hJe)
  obtain ⟨H, hH, a92, eg4, hHB, hHS⟩ := hN.fuq hB hBS hout f hf hfi
    (fun x hx => hval ⟨x, hx⟩ ▸ hTS (J ⟨x, hx⟩).property)
    (fun x hx => (hval ⟨(x, 0), hx, le_rfl, zero_le_one⟩).symm.trans (bCu x hx))
    (fun x hx => (congrArg (fun y => y ∈ B) (hval ⟨x, hx⟩).symm).to_iff.trans (hJB ⟨x, hx⟩))
  have kH (x : (q ×ˢ I : Set (E × ℝ))) :
      (H ⟨x, hB.1 x.property.1, x.property.2⟩ : E) = J x :=
    (eg4 x x.property).trans (hval x).symm
  have hHT (x : (B ×ˢ I : Set (E × ℝ))) : (H x : E) ∈ T ↔ (x : E × ℝ).1 ∈ q := by
    constructor
    · intro hx
      let y := J.symm ⟨H x, hx⟩
      have he : H ⟨y, hB.1 y.property.1, y.property.2⟩ = H x := Subtype.ext
        ((kH y).trans (congrArg Subtype.val (J.apply_symm_apply _)))
      have hxy := congrArg (fun z : (B ×ˢ I : Set (E × ℝ)) => (z : E × ℝ).1) (H.injective he)
      exact hxy ▸ y.property.1
    · intro hx
      let y : (q ×ˢ I : Set (E × ℝ)) := ⟨x, hx, x.property.2⟩
      exact (kH y).symm ▸ (J y).property
  have hHC (x : (B ×ˢ I : Set (E × ℝ))) : (H x : E) ∈ C ↔ (x : E × ℝ).2 = 1 := by
    constructor
    · intro hx
      rcases (hHS x).mp (hCS hx) with hxq | ht
      · let y : (q ×ˢ I : Set (E × ℝ)) := ⟨x, hxq, x.property.2⟩
        have hxr : (H x : E) ∈ r := hCT.subset ⟨hx, (hHT x).mpr hxq⟩
        exact (fuo y).mp ((kH y) ▸ hxr)
      · rcases ht with ht | ht
        · exact False.elim (disjoint_left.mp hBC ((hHB x).mpr ht) hx)
        · exact ht
    · intro ht
      have hxS : (H x : E) ∈ S := (hHS x).mpr (Or.inr (Or.inr ht))
      rcases hcover.symm.subset hxS with (hxB | hxC) | hxT
      · exact False.elim (zero_ne_one (((hHB x).mp hxB).symm.trans ht))
      · exact hxC
      · let y : (q ×ˢ I : Set (E × ℝ)) := ⟨x, (hHT x).mp hxT, x.property.2⟩
        have hyr := (fuo y).mpr ht
        exact (hCT.symm.subset ((kH y).symm ▸ hyr)).1
  exact ⟨H, hH, a92, kH, hHB, hHC, hHT⟩
end PoincareMT.aY.aeQ
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
private theorem rr2 {l u x : ℝ} (h : l < u) :
    (2 * x - l - u) / (u - l) ∈ Icc (-1 : ℝ) 1 ↔ x ∈ Icc l u := by
  rw [mem_Icc, le_div_iff₀ (sub_pos.mpr h), div_le_iff₀ (sub_pos.mpr h)]
  constructor <;> rintro ⟨h₀, h₁⟩ <;> constructor <;> linarith
theorem ab4M
    (f : V2 → ℝ × ℝ) (hf : fF f D)
    {alpha beta a b : ℝ} (hab : alpha < beta) (horder : a < b)
    (hrange : MapsTo f D (Icc alpha beta ×ˢ Icc a b))
    (alO : ∀ z ∈ Q, (f z).1 ∈ ({alpha, beta} : Set ℝ) ∨
      (f z).2 ∈ ({a, b} : Set ℝ)) (hinj : InjOn f Q) :
    ∃ H : D ≃ₜ (Icc alpha beta ×ˢ Icc a b), H.f8 ∧
      ∀ z : Q, (H ⟨z, sphere_subset_closedBall z.property⟩ : ℝ × ℝ) = f z := by
  let A : (ℝ × ℝ) →ᴬ[ℝ] V2 :=
    (ContinuousLinearMap.pi ![(2 / (beta - alpha)) • ContinuousLinearMap.fst ℝ ℝ ℝ,
      (2 / (b - a)) • ContinuousLinearMap.snd ℝ ℝ ℝ]).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ (ℝ × ℝ)
        ![-(alpha + beta) / (beta - alpha), -(a + b) / (b - a)]
  let B : V2 →ᴬ[ℝ] (ℝ × ℝ) :=
    ((((beta - alpha) / 2) • (ContinuousLinearMap.proj (0 : Fin 2) : V2 →L[ℝ] ℝ)).prod
      (((b - a) / 2) • (ContinuousLinearMap.proj (1 : Fin 2) : V2 →L[ℝ] ℝ))).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ V2 ((alpha + beta) / 2, (a + b) / 2)
  have hA (x : ℝ × ℝ) : A x =
      ![(2 * x.1 - alpha - beta) / (beta - alpha), (2 * x.2 - a - b) / (b - a)] := by
    ext i
    fin_cases i <;> dsimp [A] <;> simp only [smul_apply, smul_eq_mul] <;> dsimp <;> ring
  have hB (z : V2) : B z =
      (((beta - alpha) * z 0 + alpha + beta) / 2, ((b - a) * z 1 + a + b) / 2) := by
    dsimp [B]
    simp only [smul_apply, smul_eq_mul]
    apply Prod.ext <;> dsimp <;> ring
  have hBA (x : ℝ × ℝ) : B (A x) = x := by
    rw [hB, hA]
    apply Prod.ext <;> dsimp <;>
      field_simp [ne_of_gt (sub_pos.mpr hab), ne_of_gt (sub_pos.mpr horder)] <;> ring
  have hAB (z : V2) : A (B z) = z := by
    rw [hA, hB]
    ext i
    fin_cases i <;> dsimp <;>
      field_simp [ne_of_gt (sub_pos.mpr hab), ne_of_gt (sub_pos.mpr horder)] <;> ring
  have bso (x : ℝ × ℝ) : A x ∈ D ↔ x ∈ Icc alpha beta ×ˢ Icc a b := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, hA]
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, abs_le, ← mem_Icc]
    exact and_congr (rr2 hab) (rr2 horder)
  have a5y (z : V2) : B z ∈ Icc alpha beta ×ˢ Icc a b ↔ z ∈ D := by
    rw [← bso, hAB]
  have hAi : Function.Injective A := Function.LeftInverse.injective hBA
  have hBi : Function.Injective B := Function.RightInverse.injective hAB
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKD, _⟩, _⟩, _⟩ :=
    arl (ι := Fin 2)
  let L := K.aVZ D
  have hL : L.faces.Finite := K.a8i _ hK
  have hLQ : L.space = Q := by
    rw [K.a8j isClosed_closedBall (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hKD,
      frontier_closedBall _ one_ne_zero]
  have abw : fF (A ∘ f) Q := by
    rw [← hLQ]
    exact (hf.postcomp A).restrict L hL (hLQ.subset.trans sphere_subset_closedBall)
  have aQG : MapsTo (A ∘ f) Q Q := by
    intro z hz
    have hle : ‖A (f z)‖ ≤ 1 := (mem_closedBall_zero_iff.mp
      ((bso _).mpr (hrange (sphere_subset_closedBall hz))))
    rw [mem_sphere_zero_iff_norm]
    apply le_antisymm hle
    by_contra hge
    have hlt := (pi_norm_lt_iff zero_lt_one).mp (lt_of_not_ge hge)
    have h0 := hlt 0
    have h1 := hlt 1
    rw [hA] at h0 h1
    rcases alO z hz with he | he <;>
      simp only [mem_insert_iff, mem_singleton_iff] at he
    · rcases he with he | he
      · simp only [Matrix.cons_val_zero, he, Real.norm_eq_abs] at h0
        have : (2 * alpha - alpha - beta) / (beta - alpha) = -1 := by
          apply (div_eq_iff (ne_of_gt (sub_pos.mpr hab))).mpr
          ring
        rw [this] at h0
        norm_num at h0
      · simp only [Matrix.cons_val_zero, he, Real.norm_eq_abs] at h0
        have : (2 * beta - alpha - beta) / (beta - alpha) = 1 := by
          apply (div_eq_iff (ne_of_gt (sub_pos.mpr hab))).mpr
          ring
        rw [this] at h0
        norm_num at h0
    · rcases he with he | he
      · simp only [Matrix.cons_val_one, he, Real.norm_eq_abs] at h1
        have : (2 * a - a - b) / (b - a) = -1 := by
          apply (div_eq_iff (ne_of_gt (sub_pos.mpr horder))).mpr
          ring
        rw [this] at h1
        norm_num at h1
      · simp only [Matrix.cons_val_one, he, Real.norm_eq_abs] at h1
        have : (2 * b - a - b) / (b - a) = 1 := by
          apply (div_eq_iff (ne_of_gt (sub_pos.mpr horder))).mpr
          ring
        rw [this] at h1
        norm_num at h1
  obtain ⟨H, hH, aRy⟩ := ab5c
    (A ∘ f) abw aQG (fun _ hx _ hy heq => hinj hx hy (hAi heq))
  have aXD : fF B D :=
    ⟨K, hK, hKD, K.wY B⟩
  obtain ⟨J, hJ, aPL⟩ := aXD.akI hBi.injOn
  have himage : B '' D = Icc alpha beta ×ˢ Icc a b := by
    apply subset_antisymm
    · rintro y ⟨z, hz, rfl⟩
      exact (a5y z).mpr hz
    · intro y hy
      exact ⟨A y, (bso y).mpr hy, hBA y⟩
  let J' : D ≃ₜ (Icc alpha beta ×ˢ Icc a b) := J.trans (Homeomorph.setCongr himage)
  have hJ' : J'.f8 := ⟨B, aXD, aPL⟩
  refine ⟨H.trans J', hH.trans hJ', fun z => ?_⟩
  change (J' (H ⟨z, sphere_subset_closedBall z.property⟩) : ℝ × ℝ) = f z
  rw [show ∀ x : D, (J' x : ℝ × ℝ) = B x from aPL, aRy]
  exact hBA (f z)
end PoincareMT.aY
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
structure bBA (SA SM SC : Set P2)
    (pA pL pR pC : I01 → P2) where
  nA : SA ≃ₜ TR
  nL : Strip ≃ₜ TL
  mL : T ≃ₜ TR
  nM : SM ≃ₜ TL
  aPn : T ≃ₜ TR
  nR : Strip ≃ₜ TL
  mR : T ≃ₜ TR
  nC : SC ≃ₜ TL
  iRm : nA.f8
  mQI : nL.f8
  khM : mL.f8
  mQJ : nM.f8
  iRo : aPn.f8
  mQK : nR.f8
  gTU : mR.f8
  iRn : nC.f8
  eCV : ∀ t : I01, pR t ∈ SM
  gT3 : ∀ (x : SA) (y : Strip), (nA x : P2) = nL y ↔
    ∃ t : I01, (x : P2) = pA t ∧ (y : P2) = ((t : ℝ), 1)
  f8P : ∀ (x : T) (y : SM), (mL x : P2) = nM y ↔
    ∃ t : I01, (x : P2) = nL ⟨((t : ℝ), -1), t.property, by norm_num⟩ ∧
      (y : P2) = pL t
  ehB : ∀ (x : T) (y : Strip), (aPn x : P2) = nR y ↔
    ∃ t : I01, (x : P2) = nM ⟨pR t, eCV t⟩ ∧
      (y : P2) = ((t : ℝ), -1)
  dYR : ∀ (x : T) (y : SC), (mR x : P2) = nC y ↔
    ∃ t : I01, (x : P2) = nR ⟨((t : ℝ), 1), t.property, by norm_num⟩ ∧
      (y : P2) = pC t
  boundary : ksU pA pL pR pC nA nL mL nM aPn nR mR nC eCV
private theorem rCi
    {E : Type*} [Qa E] [Qb ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) :
    e5 (fun _ : Unit => OpenPartialHomeomorph.refl ℝ)
      (fun _ : E => (0 : ℝ)) K.space := by
  refine ⟨continuousOn_const, fun x => ?_⟩
  refine ⟨(), K, univ, hK, Subset.rfl, isOpen_univ, mem_univ x, ?_, ?_, ?_⟩
  · rintro y ⟨z, _, rfl⟩
    exact z.property
  · exact fun _ _ => mem_univ _
  · exact ⟨K, hK, rfl, K.wY (ContinuousAffineMap.const ℝ E 0)⟩
theorem acAe
    {SA QA WA SM QM LM RM SC QC WC : Set P2}
    {aA bA aL bL aR bR aC bC : P2}
    (hSA : c8 P2 SA QA) (hSM : c8 P2 SM QM)
    (hSC : c8 P2 SC QC)
    (hWA : c8 ℝ WA {aA, bA})
    (hLM : c8 ℝ LM {aL, bL})
    (hRM : c8 ℝ RM {aR, bR})
    (hWC : c8 ℝ WC {aC, bC})
    (cVV : WA ⊆ QA) (fu1 : LM ⊆ QM) (dt8 : RM ⊆ QM) (dIQ : WC ⊆ QC)
    (hdisj : Disjoint LM RM) (c5f : aA ≠ bA) (c2i : aL ≠ bL) (bnf : aC ≠ bC)
    (pA : I01 ≃ₜ WA) (pL : I01 ≃ₜ LM) (pR : I01 ≃ₜ RM) (pC : I01 ≃ₜ WC)
    (hpA : pA.f8) (hpL : pL.f8)
    (hpR : pR.f8) (hpC : pC.f8)
    (cpD : (pA (0 : unitInterval) : P2) = aA)
    (cMn : (pA (1 : unitInterval) : P2) = bA)
    (dIR : (pL (0 : unitInterval) : P2) = aL)
    (dIS : (pL (1 : unitInterval) : P2) = bL)
    (ehz : (pR (0 : unitInterval) : P2) = aR)
    (ehA : (pR (1 : unitInterval) : P2) = bR)
    (dIT : (pC (0 : unitInterval) : P2) = aC)
    (czo : (pC (1 : unitInterval) : P2) = bC) :
    Nonempty (bBA SA SM SC
      (fun t => pA t) (fun t => pL t) (fun t => pR t) (fun t => pC t)) := by
  let e := fun _ : Unit => OpenPartialHomeomorph.refl ℝ
  have he : ∀ i j, (e i).symm.trans (e j) ∈ jz ℝ := by
    intro i j
    change (OpenPartialHomeomorph.refl ℝ).trans (OpenPartialHomeomorph.refl ℝ) ∈ _
    simpa only [OpenPartialHomeomorph.refl_trans]
      using (jz ℝ).id_mem
  have hconst {S Q : Set P2} (hS : c8 P2 S Q) :
      e5 e (fun _ : P2 => (0 : ℝ)) S := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hS
    exact hKs ▸ rCi K hK
  have agg := ((aa2 (show (-1 : ℝ) < 1 by norm_num)).prod
    (aa2 (show (-1 : ℝ) < 1 by norm_num))).prod
    (aa2 (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := agg
  have hτ : e5 e (fun _ : (P2 × ℝ) => (0 : ℝ))
      aef.iG := by
    simpa only [hKs, aef.iG] using rCi K hK
  obtain ⟨D, BC, nA, nL, mL, nM, aPn, nR, mR, nC, g,
    hnA, hnL, hmL, hnM, iRA, hnR, hmR, hnC,
    _, mRf, mRg, _, _, _, _, _, _, _, _, _, _, _, oL, _, h8i⟩ :=
    aef.aa4q e he
      hSA hSM hSC hWA hLM hRM hWC cVV fu1 dt8 dIQ hdisj c5f c2i bnf
      pA pL pR pC hpA hpL hpR hpC cpD cMn dIR dIS ehz ehA dIT czo
      (hconst hSA) (hconst hSM) (hconst hSC) hτ
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨BA, BL, D1, f8O, BR, V1, V, V2, BM, q1, q, q2,
    _, _, _, mQY, mQZ, mQ0, mQ1, hV1, hq1, mQ2, mQ3,
    khW, mQ4, hV, hq, mQ9, mRa, mRb, mRc, hV2, hq2, mRd, mRe,
    hfAL, hfM, _, hfR, hfC, _⟩ := h8i
  refine ⟨⟨nA, nL, mL, nM, aPn, nR, mR, nC,
    hnA, hnL, hmL, hnM, iRA, hnR, hmR, hnC,
    fun t => hSM.1 (dt8 (pR t).property), hfAL, ?_, ?_, ?_, ?_⟩⟩
  · intro x y
    simpa only [hq1] using hfM x y
  · intro x y
    simpa only [hq] using hfR x y
  · intro x y
    simpa only [hq2] using hfC x y
  · have hrange {W : Set P2} (p : I01 ≃ₜ W) : range (fun t => (p t : P2)) = W := by
      ext x
      exact ⟨fun ⟨t, ht⟩ => ht ▸ (p t).property,
        fun hx => ⟨p.symm ⟨x, hx⟩, congrArg Subtype.val (p.apply_symm_apply _)⟩⟩
    refine ⟨BA, BL, D1, BM, f8O, BR, D, BC, V1, V, V2,
      (fun t => q1 t), (fun t => q t), (fun t => q2 t), ?_, ?_, mQ0, mQ1,
      hV1, hq1, mQ2, mQ3, ?_, ?_, ?_, hq, mQ9, mRa,
      mRb, mRc, hV2, hq2, mRd, mRe, ?_, ?_, ?_⟩
    · simpa only [hrange, hSA.aGR rfl] using mQY
    · simpa only [hrange, cpD, cMn] using mQZ
    · simpa only [hrange, hSM.aGR rfl] using khW
    · simpa only [hrange, dIR, dIS] using mQ4
    · simpa only [hrange] using hV
    · simpa only [hrange, hSC.aGR rfl] using mRf
    · simpa only [hrange, dIT, czo] using mRg
    · exact oL.aGR rfl
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
open aef
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Sq" => (I ×ˢ I : Set P2)
theorem aczx
    {E : Set P2} (H : Sq ≃ₜ E) (hH : H.f8) {k : ℝ} (hk : k ∈ I) :
    ∃ q : I ≃ₜ range (fun t : I ↦ (H ⟨(t, k), t.property, hk⟩ : P2)),
      q.f8 ∧ ∀ t : I, (q t : P2) = H ⟨(t, k), t.property, hk⟩ := by
  obtain ⟨p, hp, anH⟩ := hH
  have hsub : arm k ⊆ Sq := by
    intro z hz
    exact ⟨hz.1, hz.2.symm ▸ hk⟩
  have hpi : InjOn p Sq := by
    intro x hx y hy hxy
    have he : H ⟨x, hx⟩ = H ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [anH] using hxy
    exact congrArg Subtype.val (H.injective he)
  obtain ⟨hW, q, hq, abR⟩ := cVw k
  have hcopy := hW
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hcopy
  have hpW : fF p (arm k) := by
    rw [← hKs]
    exact hp.restrict K hK (hKs.subset.trans hsub)
  obtain ⟨j, hj, aOM⟩ := hpW.akI (hpi.mono hsub)
  have him : p '' arm k = range (fun t : I ↦ (H ⟨(t, k), t.property, hk⟩ : P2)) := by
    apply Subset.antisymm
    · rintro x ⟨z, hz, rfl⟩
      refine ⟨⟨z.1, hz.1⟩, ?_⟩
      exact (anH ⟨(z.1, k), hz.1, hk⟩).trans
        (congrArg p (show (z.1, k) = z from Prod.ext rfl hz.2.symm))
    · rintro x ⟨t, rfl⟩
      exact ⟨(t, k), ⟨t.property, rfl⟩, (anH ⟨(t, k), t.property, hk⟩).symm⟩
  let Q := (q.trans j).trans (Homeomorph.setCongr him)
  refine ⟨Q, (hq.trans hj).setCongr rfl him, ?_⟩
  intro t
  change (j (q t) : P2) = H ⟨(t, k), t.property, hk⟩
  rw [aOM, abR, anH]
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
open aef
local notation "P2" => (ℝ × ℝ)
theorem acA5
    {S T : Set P2}
    (hS : c8 P2 S (frontier S))
    (hT : c8 P2 T (frontier T)) (hST : S ⊆ interior T)
    (c : Bool → P2 → P2)
    (apZ : ∀ i, fF (c i) source)
    (hci : ∀ i, InjOn (c i) source)
    (hcin : ∀ i, MapsTo (c i) source (T \ interior S))
    (o9 : ∀ i z, z ∈ source → (c i z ∈ frontier T ↔ z.1 = 0))
    (hinner : ∀ i z, z ∈ source → (c i z ∈ frontier S ↔ z.1 = 1))
    (hdis : Disjoint (c false '' source) (c true '' source)) :
    ∃ (D : dYY S T) (positive : Bool → Bool),
      D.left = c false '' arm 0 ∧ D.right = c true '' arm 0 ∧
      D.x = c false (0, 0) ∧ D.y = c true (0, 0) ∧
      D.a = c false (1, 0) ∧ D.b = c true (1, 0) ∧
      (∀ i, c i '' aow (positive i) ⊆ D.disk 0) ∧
      (∀ i, c i '' aow (!(positive i)) ⊆ D.disk 1) := by
  have hcenter : arm 0 ⊆ source :=
    (cVX false).trans (bNo false)
  have h0 : ((0, 0) : P2) ∈ source := by norm_num [source]
  have h1 : ((1, 0) : P2) ∈ source := by norm_num [source]
  have hball (i : Bool) : c8 ℝ (c i '' arm 0)
      {c i (0, 0), c i (1, 0)} := by
    have h := (cVw 0).1.aqT (apZ i) hcenter (hci i)
    simpa only [image_pair] using h
  have hin (i : Bool) : c i '' arm 0 ∩ S = {c i (1, 0)} := by
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hzS⟩
      have cW : c i z ∈ frontier S :=
        ⟨subset_closure hzS, (hcin i (hcenter hz)).2⟩
      have he : z = (1, 0) := Prod.ext ((hinner i z (hcenter hz)).mp cW) hz.2
      exact congrArg (c i) he
    · rintro rfl
      exact ⟨mem_image_of_mem (c i) (by norm_num [arm]),
        hS.1 ((hinner i (1, 0) h1).mpr rfl)⟩
  have kZ (i : Bool) : (c i '' arm 0) \ {c i (0, 0)} ⊆ interior T := by
    rintro x ⟨⟨z, hz, rfl⟩, hn⟩
    by_contra hnot
    have cW : c i z ∈ frontier T :=
      ⟨subset_closure (hcin i (hcenter hz)).1, hnot⟩
    have he : z = (0, 0) := Prod.ext ((o9 i z (hcenter hz)).mp cW) hz.2
    exact hn (congrArg (c i) he)
  obtain ⟨D, hx, hy, ha, hb, hL, hR⟩ := acyZ
    hS hT hST (hball false) (by simpa only [pair_comm] using hball true)
    ((hinner false (1, 0) h1).mpr rfl) ((hinner true (1, 0) h1).mpr rfl)
    ((o9 false (0, 0) h0).mpr rfl) ((o9 true (0, 0) h0).mpr rfl)
    (hin false) (hin true) (kZ false) (kZ true)
    (hdis.mono (image_mono hcenter) (image_mono hcenter))
  have dZy (i : Bool) : c i '' arm 0 ⊆ D.left ∪ D.right := by
    rw [hL, hR]
    cases i
    · exact subset_union_left
    · exact subset_union_right
  have oL (i : Bool) : c i '' source ⊆ D.disk 0 ∪ D.disk 1 := by
    rw [D.cMr]
    exact image_subset_iff.mpr (hcin i)
  have htrace (i : Bool) : (c i '' source) ∩ (D.disk 0 ∩ D.disk 1) = c i '' arm 0 := by
    rw [D.ehK, hL, hR]
    cases i
    · ext x
      constructor
      · rintro ⟨hx, hxC | hxC⟩
        · exact hxC
        · exact (disjoint_left.mp hdis hx ((image_mono hcenter) hxC)).elim
      · intro hx
        exact ⟨(image_mono hcenter) hx, Or.inl hx⟩
    · ext x
      constructor
      · rintro ⟨hx, hxC | hxC⟩
        · exact (disjoint_left.mp hdis ((image_mono hcenter) hxC) hx).elim
        · exact hxC
      · intro hx
        exact ⟨(image_mono hcenter) hx, Or.inr hx⟩
  have ao6 (i : Bool) : ∃ b : Bool,
      c i '' aow b ⊆ D.disk 0 ∧ c i '' aow (!b) ⊆ D.disk 1 :=
    acA6 (D.cV1 0) (D.cV1 1)
      (c i) (apZ i) (hci i) (oL i) (htrace i)
      ((dZy i).trans subset_union_right) ((dZy i).trans subset_union_right)
  choose positive hpos hneg using ao6
  exact ⟨D, positive, hL, hR, hx, hy, ha, hb, hpos, hneg⟩
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "Sq" => (Set.prod (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) : Set P2)
theorem aczL
    {X J : Type*} {S : Set P2} {f : P2 → X} {τ : C3 → X}
    (c : Bool → P2 → P2) (hcS : ∀ i, MapsTo (c i) source S)
    (hci : ∀ i, InjOn (c i) source)
    (hdis : Disjoint (c false '' source) (c true '' source))
    (hτ : InjOn τ iG)
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (kL : S ∩ f ⁻¹' (τ '' iG) = c false '' source ∪ c true '' source)
    (E : Fin 2 → Set P2) (H : ∀ j, Sq ≃ₜ E j) (sign : Fin 2 → Bool → Bool)
    (hEdis : Disjoint (E 0) (E 1))
    (hcover : (c false '' source ∪ c true '' source) ∪ (E 0 ∪ E 1) = S)
    (kS : ∀ j i, E j ∩ (c i '' source) = c i '' arm (adl (sign j i)))
    (U : J → Set P2) (hU : ∀ k, U k ⊆ aac f S)
    (hconnected : ∀ k, IsConnected (U k))
    (hdisjoint : Pairwise (fun k l ↦ Disjoint (U k) (U l)))
    (selected : Bool → J) (hcenter : ∀ i, c i '' arm 0 = U (selected i)) :
    (∀ j k, U k ⊆ E j ∨ Disjoint (U k) (E j)) ∧
      ∀ j i, Disjoint (U (selected i)) (E j) ∧ ¬ U (selected i) ⊆ E j := by
  classical
  have dG5 (j : Fin 2) : IsClosed (E j) := by
    let : CompactSpace Sq := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
    have hrange : range (fun z : Sq ↦ (H j z : P2)) = E j := by
      apply Subset.antisymm
      · rintro x ⟨z, rfl⟩
        exact (H j z).property
      · intro x hx
        exact ⟨(H j).symm ⟨x, hx⟩, congrArg Subtype.val ((H j).apply_symm_apply ⟨x, hx⟩)⟩
    rw [← hrange]
    exact (isCompact_range (continuous_subtype_val.comp (H j).continuous)).isClosed
  have a3i (j : Fin 2) (i : Bool) : Disjoint (U (selected i)) (E j) := by
    rw [← hcenter i]
    refine disjoint_left.mpr ?_
    intro x hx hxE
    have hxS : x ∈ c i '' source := image_mono
      ((cVX false).trans (bNo false)) hx
    exact disjoint_left.mp (eC6 (c i) (hci i) (sign j i)) hx
      ((kS j i).subset ⟨hxE, hxS⟩)
  refine ⟨?_, ?_⟩
  · intro j k
    by_cases bOz : ∃ i, k = selected i
    · obtain ⟨i, rfl⟩ := bOz
      exact Or.inr (a3i j i)
    have aa9 (i : Bool) : Disjoint (U k) (c i '' source) := by
      refine disjoint_left.mpr ?_
      intro x hx hxS
      have hxC := (ksQ c hcS hdis hτ h0 h1 kL i).subset
        ⟨hxS, hU k hx⟩
      rw [hcenter i] at hxC
      exact disjoint_left.mp (hdisjoint (fun h ↦ bOz ⟨i, h⟩)) hx hxC
    have hUE : U k ⊆ E 0 ∪ E 1 := by
      intro x hx
      rcases hcover.symm.subset (hU k hx).1 with (hx₀ | hx₁) | hxE
      · exact (disjoint_left.mp (aa9 false) hx hx₀).elim
      · exact (disjoint_left.mp (aa9 true) hx hx₁).elim
      · exact hxE
    rcases bUP (hconnected k).isPreconnected
      (dG5 0) (dG5 1) hUE hEdis.inter_eq (disjoint_empty _) with h | h
    · fin_cases j
      · exact Or.inl h
      · exact Or.inr (hEdis.mono_left h)
    · fin_cases j
      · exact Or.inr (hEdis.symm.mono_left h)
      · exact Or.inl h
  · intro j i
    refine ⟨a3i j i, ?_⟩
    intro hsub
    have hx : c i (0, 0) ∈ U (selected i) := (hcenter i).subset
      ⟨(0, 0), ⟨by norm_num, rfl⟩, rfl⟩
    exact disjoint_left.mp (a3i j i) hx (hsub hx)
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Filter
open scoped Topology
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
theorem arZ.acyC
    {E X ι : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qd X] {S : Set E}
    {e : ι → Qc X V3} {f : E → X} {R : Set X} {a b : E}
    (C : arZ e f S R a b) (hf : e5 e f S)
    (hR : MapsTo f S R) (side : Bool) (x : S)
    (hx : (x : E) ∈ if side then C.right else C.left)
    (hxG : (x : E) ∈ aac f S) (ag8 : f x ∈ frontier R) :
    ∃ D Q : Set E, c8 ℝ D Q ∧ (x : E) ∈ Q ∧
      D ⊆ aac f S ∧ ∀ᶠ z in 𝓝 (x : E), z ∈ aac f S ↔ z ∈ D := by
  let B := if side then C.right else C.left
  have hBS : B ⊆ S := by cases side <;> first | exact C.b7Z | exact C.b70
  have hBo : IsOpen ((Subtype.val : S → E) ⁻¹' B) := by
    cases side <;> first | exact C.bEg | exact C.bEh
  have hBe : IsEmbedding (fun z : B ↦ f z) := by
    cases side <;> first | exact C.brY | exact C.brZ
  have hBT := C.q6t side
  have hxT : f x ∈ C.chart.source := hBT hx
  have bSi := (C.gUZ hR x.property hxT).mp hxG
  obtain ⟨N, V, hN, hNB, hV, hxV, hVN, _, H, _, hHi, anh, mVj⟩ :=
    C.q6x hf side x hx
  have hNS : N.space ⊆ S := hNB.trans hBS
  have iTz : IsEmbedding (fun z : B ↦ C.chart (f z)) :=
    C.chart.isEmbedding_restrict.comp (hBe.codRestrict _ (fun z ↦ hBT z.property))
  have hVo : IsOpen ((fun z : B ↦ (⟨z, hBS z.property⟩ : S)) ⁻¹' V) :=
    hV.preimage (continuous_subtype_val.subtype_mk _)
  obtain ⟨W, hW, hWV⟩ := iTz.isInducing.isOpen_iff.mp hVo
  have hxW : C.chart (f x) ∈ W := hWV.symm.subset
    (show (⟨x, hx⟩ : B) ∈ (fun z : B ↦ (⟨z, hBS z.property⟩ : S)) ⁻¹' V from hxV)
  have fq := C.region.resolve_left (fun h => ag8.2 (h hxT))
  have ju : C.chart (f x) 2 = 0 := (fq.2 _ hxT).mp ag8
  let O := W ∩ C.chart.target
  have hO : IsOpen O := hW.inter C.chart.open_target
  have xQ : C.chart (f x) ∈ O := ⟨hxW, C.chart.map_source hxT⟩
  let axis : ℝ →ᴬ[ℝ] V3 := (ContinuousLinearMap.pi fun i : Fin 3 ↦
    if i = 2 then ContinuousLinearMap.id ℝ ℝ else 0).toContinuousAffineMap
  have mJ (t : ℝ) (i : Fin 3) : axis t i = if i = 2 then t else 0 := by
    by_cases hi : i = 2 <;> simp [axis, hi]
  have hinj : Function.Injective axis := fun u v h ↦ by
    have hh := congrArg (fun z : V3 ↦ z 2) h
    simpa only [mJ, if_true] using hh
  have dZb {z : V3} (h0 : z 0 = 0) (h1 : z 1 = 0) : axis (z 2) = z := by
    ext i
    fin_cases i <;> simp [mJ, h0, h1]
  have hat : axis 0 = C.chart (f x) := by simpa only [ju] using dZb bSi.1 bSi.2
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.mp (hO.preimage axis.continuous) 0
    (show axis 0 ∈ O from hat.symm ▸ xQ)
  let ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hεO {u : ℝ} (hu : u ∈ Icc (0 : ℝ) ε) : axis u ∈ O := by
    apply hδO
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> dsimp only [ε] at * <;> linarith [hu.1, hu.2]
  have bpE {u : ℝ} (hu : u ∈ Icc (0 : ℝ) ε) :
      axis u ∈ (C.chart ∘ f) '' N.space := by
    have huO := hεO hu
    have wD : C.chart.symm (axis u) ∈ R := (fq.1 _ (C.chart.map_target huO.2)).mpr (by
      rw [C.chart.right_inv huO.2, mJ]
      exact hu.1)
    obtain ⟨z, hzB, hzeq⟩ := C.q6u side huO.2
      (by simp [mJ]) (by simp [mJ]) wD
    have hzV : (⟨z, hBS hzB⟩ : S) ∈ V :=
      hWV.subset (show (⟨z, hzB⟩ : B) ∈ (fun z : B ↦ C.chart (f z)) ⁻¹' W from
        (show C.chart (f z) ∈ W from hzeq.symm ▸ huO.1))
    exact ⟨z, hVN ⟨⟨z, hBS hzB⟩, hzV, rfl⟩, hzeq⟩
  obtain ⟨q, hq, abR⟩ := hHi
  have bMZ : InjOn q ((C.chart ∘ f) '' N.space) := by
    intro u hu v hv huv
    exact congrArg Subtype.val (H.symm.injective (Subtype.ext
      ((abR ⟨u, hu⟩).trans (huv.trans (abR ⟨v, hv⟩).symm))))
  have hqN {z : V3} (hz : z ∈ (C.chart ∘ f) '' N.space) : q z ∈ N.space := by
    rw [← abR ⟨z, hz⟩]
    exact (H.symm ⟨z, hz⟩).property
  have dJk {z : V3} (hz : z ∈ (C.chart ∘ f) '' N.space) : C.chart (f (q z)) = z := by
    rw [← abR ⟨z, hz⟩]
    exact mVj ⟨z, hz⟩
  have hxN : (x : E) ∈ N.space := hVN ⟨x, hxV, rfl⟩
  have hqt : q (axis 0) = x := by
    have hxH := anh ⟨x, hxN⟩
    have htN := bpE (show (0 : ℝ) ∈ Icc 0 ε by exact ⟨le_rfl, hε.le⟩)
    have heq : (⟨axis 0, htN⟩ : (C.chart ∘ f) '' N.space) = H ⟨x, hxN⟩ :=
      Subtype.ext (hat.trans hxH.symm)
    rw [← abR ⟨axis 0, htN⟩, heq, H.symm_apply_apply]
  let J := axis '' Icc (0 : ℝ) ε
  have hJ : J ⊆ (C.chart ∘ f) '' N.space := by rintro z ⟨u, hu, rfl⟩; exact bpE hu
  have ahM := (bNe hε
    axis hinj.injOn).aqT hq hJ bMZ
  have hJG : q '' J ⊆ aac f S := by
    rintro z ⟨w, ⟨u, hu, rfl⟩, rfl⟩
    have hqB := hNB (hqN (bpE hu))
    apply (C.gUZ hR (hBS hqB) (hBT hqB)).mpr
    rw [dJk (bpE hu)]
    constructor <;> simp [mJ]
  have hxI : (x : E) ∈ q '' {axis 0, axis ε} := ⟨axis 0, Or.inl rfl, hqt⟩
  let iTA : Set S := (Subtype.val ⁻¹' B) ∩ (fun z : S ↦ f z) ⁻¹'
    (C.chart.source ∩ C.chart ⁻¹' {z : V3 | |z 2| < ε})
  have dkB : IsOpen iTA := hBo.inter
    ((C.chart.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const)).preimage
      hf.continuousOn.domRestrict)
  have iqC : x ∈ iTA := ⟨hx, hxT, by
    change |C.chart (f x) 2| < ε
    simpa only [ju, abs_zero] using hε⟩
  obtain ⟨U, hU, hUV⟩ := isOpen_induced_iff.mp dkB
  have hxU : (x : E) ∈ U := hUV.symm.subset iqC
  refine ⟨q '' J, q '' {axis 0, axis ε}, ahM, hxI, hJG, ?_⟩
  filter_upwards [hU.mem_nhds hxU] with z hzU
  constructor
  · intro hzG
    have dm9 := hUV.subset (show (⟨z, hzG.1⟩ : S) ∈ Subtype.val ⁻¹' U from hzU)
    have cmo := (C.gUZ hR hzG.1 dm9.2.1).mp hzG
    let u := C.chart (f z) 2
    have hu : u ∈ Icc (0 : ℝ) ε := by
      have hh := abs_lt.mp (show |C.chart (f z) 2| < ε from dm9.2.2)
      exact ⟨(fq.1 _ dm9.2.1).mp (hR hzG.1), hh.2.le⟩
    have hqB := hNB (hqN (bpE hu))
    refine ⟨axis u, ⟨u, hu, rfl⟩, ?_⟩
    exact congrArg Subtype.val (iTz.injective
      (a₁ := ⟨q (axis u), hqB⟩) (a₂ := ⟨z, dm9.1⟩)
      ((dJk (bpE hu)).trans (dZb cmo.1 cmo.2)))
  · exact fun hz ↦ hJG hz
theorem arZ.acyA
    {E X ι : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qd X] {S : Set E}
    {e : ι → Qc X V3} {f : E → X} {R : Set X} {a b : E}
    (C : arZ e f S R a b) (hf : e5 e f S)
    (hR : MapsTo f S R) (side : Bool) (x : S)
    (hx : (x : E) ∈ if side then C.right else C.left)
    (hxG : (x : E) ∈ aac f S) (ag8 : f x ∈ frontier R) :
    ∃ u : E, u ≠ x ∧
      ∀ᶠ z in 𝓝 (x : E), z ∈ aac f S ↔ z ∈ segment ℝ (x : E) u := by
  obtain ⟨D, Q, hD, hxQ, _, iJ⟩ := C.acyC hf hR side x hx hxG ag8
  obtain ⟨u, hu, acP⟩ := hD.gSE hxQ
  refine ⟨u, hu, ?_⟩
  filter_upwards [iJ, acP] with z hz hz'
  exact hz.trans hz'
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*}
  [Qa U] [Qb ℝ U]
  [Qa V] [Qb ℝ V] [FiniteDimensional ℝ V]
  [Qd M]
  {e : ι → Qc M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem Step.acxC
    {s t : Stage e S f r C} (step : Step s t)
    {K : SimplicialComplex ℝ V} (hK : K.faces.Finite)
    (cwQ : ∀ c ∈ K.faces, c.card ≤ 3)
    (A : SimplicialComplex ℝ V) (bXi : ∀ c ∈ A.faces, c.card ≤ 2)
    {n : ℕ} (order : Fin n → K.faces) (horder : Function.Bijective order)
    (aeP : ∀ i k, (order k).val ⊂ (order i).val → k < i)
    (zW : ∀ i k, k < i → (order i).val ∈ A.faces → (order k).val ∈ A.faces)
    (P : ℕ → SimplicialComplex ℝ V)
    (hP : ∀ k, P k ≤ K ∧
      (P k).faces = {a | ∃ i : Fin n, i.val < k ∧ (order i).val = a})
    (hsucc : ∀ i : Fin n, (P (i.val + 1)).space = (P i.val).space ∪
      convexHull ℝ ((order i).val : Set V))
    (boundary : Fin n → Bool)
    (fq : ∀ i, boundary i = true ↔ (order i).val ∈ A.faces)
    (Q : Fin n → Qc t.Carrier V3)
    (B : Fin n → Qc s.Carrier V3)
    (J : Fin n → SimplicialComplex ℝ V3)
    (hQ : ∀ i k, (t.charts k).symm.trans (Q i) ∈ jz V3)
    (hB : ∀ i k, (s.charts k).symm.trans (B i) ∈ jz V3)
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
      (convexHull ℝ (a.val : Set V))) :
    ∃ T : Finset (AffineSubspace ℝ (V × V)),
      (∀ L ∈ T, Module.finrank ℝ L.direction ≤ 1) ∧
      ∀ z : V × V, z.1 ∈ K.space → z.2 ∈ K.space → z.1 ≠ z.2 →
        step.projection (step.inclusion ((states n).map z.1)) =
          step.projection (step.inclusion ((states n).map z.2)) →
        ∃ L ∈ T, z ∈ L := by
  classical
  let p : V → s.Carrier := (step.projection ∘ step.inclusion) ∘ (states n).map
  let ordered (i k : Fin n) : Set (V × V) :=
    {z | k < i ∧ z.1 ∈ convexHull ℝ ((order i).val : Set V) ∧
      z.1 ∉ (P i.val).space ∧
      z.2 ∈ convexHull ℝ ((order k).val : Set V) ∧ p z.1 = p z.2}
  have hinj (l : ℕ) : InjOn (states l).map K.space := by
    intro x hx y hy hxy
    have heq : (⟨x, hx⟩ : K.space) = ⟨y, hy⟩ := (states l).embedding.injective hxy
    exact congrArg Subtype.val heq
  have aj4 (i k : Fin n) : ∃ T : Finset (AffineSubspace ℝ (V × V)),
      (∀ L ∈ T, Module.finrank ℝ L.direction ≤ 1) ∧
      ∀ z ∈ ordered i k, ∃ L ∈ T, z ∈ L := by
    by_cases hki : k < i
    · have dFk : (order k).val ∈ (P i.val).faces :=
        (hP i.val).2.symm.subset ⟨k, hki, rfl⟩
      let old : (P i.val).faces := ⟨(order k).val, dFk⟩
      have hmarked : boundary i = true →
          (order i).val ∈ A.faces ∧ old.val ∈ A.faces := by
        intro hb
        have hiA := (fq i).mp hb
        exact ⟨hiA, zW i k hki hiA⟩
      have hnext : EqOn (states n).map ((motions i).ambient 1 ∘ (states i.val).map)
          (P (i.val + 1)).space := by
        intro x hx
        exact (aBd (i.val + 1) n (by omega) le_rfl hx).trans
          (congrFun (bW0 i) x)
      obtain ⟨T, hT, hTc⟩ := (motions i).mXs
        hK (hP i.val).1 (order i).property (hsucc i) (states i.val).bnz
        (hinj i.val) (states n).bnz (hinj n) (hQ i)
        (fun x hx => hUQ i ((states i.val).retained (order i) hx)) (hB i)
        (hval i) (hmaps i) (aBd i.val n i.isLt.le le_rfl) hnext
        cwQ A bXi old hmarked (hcell (order k))
      exact ⟨T, hT, fun z hz => hTc z hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2⟩
    · exact ⟨∅, by simp, fun z hz => False.elim (hki hz.1)⟩
  choose covers hdim hcover using aj4
  let swap : V × V →ᵃ[ℝ] V × V :=
    (LinearEquiv.prodComm ℝ V V).toAffineEquiv.toAffineMap
  let pool : Set (AffineSubspace ℝ (V × V)) :=
    ⋃ i, ⋃ k, (covers i k : Set (AffineSubspace ℝ (V × V))) ∪
      (fun L => L.map swap) '' (covers i k : Set (AffineSubspace ℝ (V × V)))
  have dJu : pool.Finite := Set.finite_iUnion fun i => Set.finite_iUnion fun k =>
    (covers i k).finite_toSet.union ((covers i k).finite_toSet.image (fun L => L.map swap))
  let T := dJu.toFinset
  refine ⟨T, ?_, ?_⟩
  · intro L hL
    obtain ⟨i, k, hL⟩ := mem_iUnion₂.mp (dJu.mem_toFinset.mp hL)
    rcases hL with hL | ⟨A', hA', rfl⟩
    · exact hdim i k L hL
    · rw [AffineSubspace.map_direction]
      exact (Submodule.finrank_map_le _ _).trans (hdim i k A' hA')
  · intro z hx hy hne hpair
    obtain ⟨i, k, x, y, hki, hswap, aGG, bzl, ajL, _, hxy⟩ :=
      SimplicialComplex.gTF hK order horder aeP P
        (fun l => (hP l).2) hcell hx hy hne hpair
    have hmem : (x, y) ∈ ordered i k :=
      ⟨hki, intrinsicInterior_subset aGG, ajL, intrinsicInterior_subset bzl, hxy⟩
    obtain ⟨L, hL, iUK⟩ := hcover i k (x, y) hmem
    rcases hswap with ⟨hxz, hyz⟩ | ⟨hxz, hyz⟩
    · refine ⟨L, dJu.mem_toFinset.mpr (mem_iUnion₂.mpr ⟨i, k, Or.inl hL⟩), ?_⟩
      exact (show (x, y) = z from Prod.ext hxz hyz) ▸ iUK
    · refine ⟨L.map swap, dJu.mem_toFinset.mpr
        (mem_iUnion₂.mpr ⟨i, k, Or.inr (mem_image_of_mem (fun A' => A'.map swap) hL)⟩), ?_⟩
      exact ⟨(x, y), iUK, Prod.ext hyz hxz⟩
end Geometry.aaU
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
noncomputable def b3S (d ε : ℝ) (p : P2) : C3 :=
  (((1 - ε / (2 * d)) * p.2 - ε / 2, d), p.1)
theorem acqc {L d ε : ℝ} (hd : 0 < d) (hε : 0 ≤ ε)
    (hεd : ε < 2 * d) {p : P2} (hp : p ∈ rectangle (4 * L) d) :
    -d ≤ (b3S d ε p).1.1 ∧ (b3S d ε p).1.1 ≤ d - ε := by
  have hcoef : 0 < 1 - ε / (2 * d) := by
    have hh := (div_lt_one (by positivity : 0 < 2 * d)).mpr hεd
    linarith
  have hmul : (ε / (2 * d)) * d = ε / 2 := by field_simp
  change -d ≤ (1 - ε / (2 * d)) * p.2 - ε / 2 ∧
    (1 - ε / (2 * d)) * p.2 - ε / 2 ≤ d - ε
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hp.2.1 hcoef.le,
    mul_le_mul_of_nonneg_left hp.2.2 hcoef.le]
theorem acp7 {L d ε : ℝ} (hd : 0 < d) (hε : 0 ≤ ε) (hεd : ε < 2 * d) :
    MapsTo (b3S d ε) (rectangle (4 * L) d) (_root_.dO.aeU L d) := by
  intro p hp
  have h := acqc hd hε hεd hp
  exact ⟨⟨⟨h.1, by linarith [h.2]⟩, ⟨by change -d ≤ d; linarith, le_rfl⟩⟩, hp.1⟩
theorem acqa (d ε t : ℝ) (hd : d ≠ 0) :
    b3S d ε (t, -d) = ((-d, d), t) := by
  simp only [b3S, Prod.mk.injEq, and_true]
  field_simp
  ring
theorem acqb (d ε t : ℝ) (hd : d ≠ 0) :
    b3S d ε (t, d) = ((d - ε, d), t) := by
  simp only [b3S, Prod.mk.injEq, and_true]
  field_simp
  ring
theorem acp9 {d ε : ℝ} (hd : 0 < d) (hεd : ε < 2 * d)
    {p q : P2} (h : (b3S d ε p).1 = (b3S d ε q).1) : p.2 = q.2 := by
  have hcoef : 0 < 1 - ε / (2 * d) := by
    have hh := (div_lt_one (by positivity : 0 < 2 * d)).mpr hεd
    linarith
  have hh := congrArg Prod.fst h
  change (1 - ε / (2 * d)) * p.2 - ε / 2 =
    (1 - ε / (2 * d)) * q.2 - ε / 2 at hh
  exact mul_left_cancel₀ hcoef.ne' (sub_left_injective hh)
theorem acp8 {L d : ℝ} (hd : 0 < d) (hL : 0 < L) (ε : ℝ) :
    fF (b3S d ε) (rectangle (4 * L) d) := by
  have afm := (aa2 (show (0 : ℝ) < 4 * L by linarith)).prod
    (aa2 (show -d < d by linarith))
  obtain ⟨_, _, _, _, _, c, hc, _⟩ := afm
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := hc
  let a : P2 →ᴬ[ℝ] ℝ :=
    (1 - ε / (2 * d)) • (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ P2 (ε / 2)
  let b : P2 →ᴬ[ℝ] C3 :=
    (a.prod (ContinuousAffineMap.const ℝ P2 d)).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  exact ⟨K, hK, hKs, K.wY b⟩
end PoincareMT.aY.dO.Annuli.aH2
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.aqN
local notation "P2" => (ℝ × ℝ)
variable {X ι : Type*} [Qd X] {S : Set X} [Nonempty S]
omit [Nonempty S] in
private theorem rxH (A : amA.bBp P2 S ι)
    (i : ι) (z : P2) (hz : (z, (0 : ℝ)) ∈ (A.chart i).target) :
    (A.chart i).symm (z, 0) ∈ S := by
  apply (A.pair i _ ((A.chart i).map_target hz)).mpr
  rw [(A.chart i).right_inv hz]
noncomputable def bVj (A : amA.bBp P2 S ι)
    (i : ι) : Qc S P2 := by
  classical
  let inv : P2 → S := fun z =>
    if hz : (z, (0 : ℝ)) ∈ (A.chart i).target then
      ⟨(A.chart i).symm (z, 0), rxH A i z hz⟩
    else Classical.choice inferInstance
  have hinv (z : P2) (hz : (z, (0 : ℝ)) ∈ (A.chart i).target) :
      (inv z : X) = (A.chart i).symm (z, 0) := by simp [inv, hz]
  refine {
    toFun := A.coordinate i
    invFun := inv
    source := A.baseSet i
    target := (fun z : P2 => (z, (0 : ℝ))) ⁻¹' (A.chart i).target
    map_source' := ?_
    map_target' := ?_
    left_inv' := ?_
    right_inv' := ?_
    open_source := A.isOpen_baseSet i
    open_target := (A.chart i).open_target.preimage (continuous_id.prodMk continuous_const)
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_ }
  · intro x hx
    change (A.coordinate i x, (0 : ℝ)) ∈ (A.chart i).target
    rw [A.fsO i x hx]
    exact (A.chart i).map_source hx
  · intro z hz
    change (inv z : X) ∈ (A.chart i).source
    rw [hinv z hz]
    exact (A.chart i).map_target hz
  · intro x hx
    apply Subtype.ext
    rw [hinv _ (by
      rw [A.fsO i x hx]
      exact (A.chart i).map_source hx), A.fsO i x hx]
    exact (A.chart i).left_inv hx
  · intro z hz
    change (A.chart i (inv z : X)).1 = z
    rw [hinv z hz, (A.chart i).right_inv hz]
  · exact ((A.chart i).continuousOn.comp continuous_subtype_val.continuousOn
      (fun x hx => hx)).fst
  · rw [continuousOn_iff_continuous_domRestrict]
    apply Continuous.subtype_mk
    change Continuous (fun z : {z : P2 | (z, (0 : ℝ)) ∈ (A.chart i).target} =>
      (inv z : X))
    have he : (fun z : {z : P2 | (z, (0 : ℝ)) ∈ (A.chart i).target} =>
        (inv z : X)) = fun z => (A.chart i).symm (z.val, 0) := by
      funext z
      exact hinv z z.property
    rw [he]
    exact (A.chart i).symm.continuousOn.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) (fun z => z.property)
theorem ndO (A : amA.bBp P2 S ι)
    (i : ι) (z : P2) (hz : z ∈ (bVj A i).target) :
    ((bVj A i).symm z : X) = (A.chart i).symm (z, 0) := by
  classical
  change (↑(if hz' : (z, (0 : ℝ)) ∈ (A.chart i).target then
    (⟨(A.chart i).symm (z, 0), rxH A i z hz'⟩ : S)
    else Classical.choice (inferInstance : Nonempty S)) : X) = _
  rw [dif_pos (show (z, (0 : ℝ)) ∈ (A.chart i).target from hz)]
theorem rxI
    (A : amA.bBp P2 S ι) (i j : ι) :
    (bVj A i).symm.trans (bVj A j) ≈
      dKr A i j := by
  have hsource : ((bVj A i).symm.trans
      (bVj A j)).source = (dKr A i j).source := by
    ext z
    constructor
    · intro hz
      change (z, (0 : ℝ)) ∈ (A.chart i).target ∧
        (A.chart i).symm (z, 0) ∈ (A.chart j).source
      refine ⟨hz.1, ?_⟩
      have hzj := hz.2
      change ((bVj A i).symm z : X) ∈ (A.chart j).source at hzj
      rwa [ndO A i z hz.1] at hzj
    · intro hz
      have hzt : z ∈ (bVj A i).target := hz.1
      refine ⟨hzt, ?_⟩
      change ((bVj A i).symm z : X) ∈ (A.chart j).source
      rw [ndO A i z hzt]
      exact hz.2
  refine ⟨hsource, ?_⟩
  intro z hz
  change (A.chart j ((bVj A i).symm z : X)).1 =
    (A.chart j ((A.chart i).symm (z, 0))).1
  rw [ndO A i z hz.1]
theorem ndJ
    (A : amA.bBp P2 S ι) (i j : ι)
    (hPL : A.transition i j ∈ jz (P2 × ℝ)) :
    (bVj A i).symm.trans (bVj A j) ∈
      jz P2 :=
  (jz P2).mem_of_eqOnSource
    (d0z _ hPL _)
    (rxI A i j)
theorem ackN
    (A : amA.bBp P2 S ι)
    (hPL : ∀ i j, A.transition i j ∈ jz (P2 × ℝ))
    (i j : ι) (x : S) (hx : x ∈ A.baseSet i ∩ A.baseSet j) :
    a8o (bVj A)
      (fun i j => ndJ A i j (hPL i j)) i j ⟨x, hx⟩ =
      aIV (dKr A i j)
        (d0z _ (hPL i j) _)
        ⟨A.coordinate i x, A.cEY i j x hx⟩ := by
  let H := (bVj A i).symm.trans (bVj A j)
  have he := rxI A i j
  have jU : A.coordinate i x ∈ H.source := by
    refine ⟨(bVj A i).map_source hx.1, ?_⟩
    change (bVj A i).symm (bVj A i x) ∈
      (bVj A j).source
    rw [(bVj A i).left_inv hx.1]
    exact hx.2
  exact e3h H (dKr A i j)
    (ndJ A i j (hPL i j))
    (d0z _ (hPL i j) _)
    jU (A.cEY i j x hx) H.open_source jU he.eqOn
end PoincareMT.aY.dO.Annuli.aqN
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.aqN
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
theorem ackC
    {X ι : Type*} [Qd X] {S : Set X}
    (A : amA.bBp P2 S ι)
    (hPL : ∀ i j, A.transition i j ∈ jz C3)
    (ambient tangent : ∀ i, LocallyConstant (A.baseSet i) SignTypeˣ)
    (bpR : ∀ i j (x : S) (hi : x ∈ A.baseSet i) (hj : x ∈ A.baseSet j),
      (ambient j ⟨x, hj⟩ : SignType) =
        aIV (A.transition i j) (hPL i j)
          ⟨(A.coordinate i x, 0), A.cEY i j x ⟨hi, hj⟩⟩ *
            (ambient i ⟨x, hi⟩ : SignType))
    (aks : ∀ i j (x : S) (hi : x ∈ A.baseSet i) (hj : x ∈ A.baseSet j),
      (tangent j ⟨x, hj⟩ : SignType) =
        aIV (dKr A i j)
          (d0z _ (hPL i j) _)
          ⟨A.coordinate i x, A.cEY i j x ⟨hi, hj⟩⟩ *
            (tangent i ⟨x, hi⟩ : SignType)) :
    ∃ a : ι → S → SignTypeˣ,
      (∀ i, ContinuousOn (a i) (A.baseSet i)) ∧
      (∀ i (x : A.baseSet i), a i x = ambient i x * tangent i x) ∧
      ∀ i j x, x ∈ A.baseSet i ∩ A.baseSet j →
        a j x = A.dtc i j x * a i x := by
  classical
  let a (i : ι) (x : S) : SignTypeˣ :=
    if hx : x ∈ A.baseSet i then ambient i ⟨x, hx⟩ * tangent i ⟨x, hx⟩ else 1
  have ha (i : ι) (x : A.baseSet i) :
      a i x = ambient i x * tangent i x := dif_pos x.property
  refine ⟨a, ?_, ha, ?_⟩
  · intro i
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (A.baseSet i).domRestrict (a i) =
        fun x => ambient i x * tangent i x := funext (ha i)
    rw [he]
    exact (ambient i).continuous.mul (tangent i).continuous
  · intro i j x hx
    rw [show a i x = ambient i ⟨x, hx.1⟩ * tangent i ⟨x, hx.1⟩ from ha i ⟨x, hx.1⟩,
      show a j x = ambient j ⟨x, hx.2⟩ * tangent j ⟨x, hx.2⟩ from ha j ⟨x, hx.2⟩]
    apply Units.ext
    simp only [Units.val_mul, amA.bBp.dtc, Units.val_mk0]
    rw [bpR i j x hx.1 hx.2, aks i j x hx.1 hx.2,
      ackD A i j (hPL i j) x hx]
    have hn := iWe (dKr A i j)
      (d0z _ (hPL i j) _)
      ⟨A.coordinate i x, A.cEY i j x hx⟩
    have hs :
        aIV (dKr A i j)
          (d0z _ (hPL i j) _)
          ⟨A.coordinate i x, A.cEY i j x hx⟩ *
        aIV (dKr A i j)
          (d0z _ (hPL i j) _)
          ⟨A.coordinate i x, A.cEY i j x hx⟩ = 1 :=
      mul_inv_cancel₀ hn
    calc
      _ = (aIV (dKr A i j)
          (d0z _ (hPL i j) _)
          ⟨A.coordinate i x, A.cEY i j x hx⟩ *
        aIV (dKr A i j)
          (d0z _ (hPL i j) _)
          ⟨A.coordinate i x, A.cEY i j x hx⟩) *
        (A.b3c i j x *
          ((ambient i ⟨x, hx.1⟩ : SignType) * (tangent i ⟨x, hx.1⟩ : SignType))) := by
            ac_rfl
      _ = _ := by rw [hs, one_mul]
end PoincareMT.aY.dO.Annuli.aqN
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem rvI {L d : ℝ}
    (hd : 0 < d) (oT : 4 * d < L)
    (F g : (ℝ × (ℝ × ℝ)) → E)
    (hF : fF F (Icc (0 : ℝ) 1 ×ˢ rectangle (4 * L) d))
    (p8 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 (4 * L),
      ∀ u : Icc (-d) d,
        g (t, aen L (by linarith) ((s : AddCircle (4 * L)), u)) = F (t, (s, u))) :
    fF g (Icc (0 : ℝ) 1 ×ˢ m9 L d) := by
  classical
  have hL : 0 < L := by linarith
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨KI, hKI, aXA, _⟩, _⟩, _⟩ :=
    aa2 zero_lt_one
  have hid : fF (id : ℝ → ℝ) (Icc (0 : ℝ) 1) := by
    rw [← aXA]
    exact (KI.wY (ContinuousAffineMap.id ℝ ℝ)).afb hKI
  have aiE (i : Fin 4) :
      fF g (Icc (0 : ℝ) 1 ×ˢ bnF L d i) := by
    obtain ⟨c, hc, hcv⟩ := gai hd oT i
    obtain ⟨r, hr, hrv⟩ := hc.symm
    let A : (ℝ × ℝ) ≃ᴬ[ℝ] (ℝ × ℝ) :=
      ContinuousAffineEquiv.constVAdd ℝ (ℝ × ℝ) ((i.val : ℝ) * L, 0)
    have hAr : fF (A ∘ r) (bnF L d i) :=
      hr.postcomp A.toContinuousAffineMap
    have hmap : MapsTo (A ∘ r) (bnF L d i) (rectangle (4 * L) d) := by
      intro x hx
      have hp : r x ∈ rectangle L d := by
        rw [← hrv ⟨x, hx⟩]
        exact (c.symm ⟨x, hx⟩).property
      change ((i.val : ℝ) * L + (r x).1 ∈ Icc 0 (4 * L)) ∧
        0 + (r x).2 ∈ Icc (-d) d
      refine ⟨?_, by simpa only [zero_add] using hp.2⟩
      fin_cases i <;> norm_num <;> constructor <;> linarith [hp.1.1, hp.1.2]
    have hcomp := hF.comp (hid.prodMap hAr) (by
      intro p hp
      exact ⟨hp.1, hmap hp.2⟩)
    apply hcomp.congr
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    let p : rectangle L d := c.symm ⟨x, hx⟩
    have hrp : r x = p := (hrv ⟨x, hx⟩).symm
    have hcp : (c p : ℝ × ℝ) = x := congrArg Subtype.val (c.apply_symm_apply _)
    have cQ : 4 * |(p : ℝ × ℝ).2| < L :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr p.property.2) (by norm_num)) oT
    have hs : (p : ℝ × ℝ).1 + (i.val : ℝ) * L ∈ Icc 0 (4 * L) := by
      have h := (hmap hx).1
      change (i.val : ℝ) * L + (r x).1 ∈ Icc 0 (4 * L) at h
      simpa only [hrp, add_comm] using h
    have hpoint : aen L hL
        ((((p : ℝ × ℝ).1 + (i.val : ℝ) * L : ℝ) : AddCircle (4 * L)),
          (p : ℝ × ℝ).2) = x := by
      rw [bBr hL cQ hs, dZo cQ p.property.1 i,
        ← hcv p, hcp]
    have hval := p8 t ht _ hs ⟨(p : ℝ × ℝ).2, p.property.2⟩
    rw [hpoint] at hval
    change F (t, ((i.val : ℝ) * L + (r x).1, 0 + (r x).2)) = g (t, x)
    simpa only [hrp, zero_add, add_comm] using hval.symm
  have hall := fF.iUnion aiE
  have hcover : (⋃ i : Fin 4, Icc (0 : ℝ) 1 ×ˢ bnF L d i) =
      Icc (0 : ℝ) 1 ×ˢ m9 L d := by
    rw [← gaj hd.le (show 2 * d < L by linarith)]
    ext x
    simp only [mem_iUnion, mem_prod, mem_union]
    simp [Fin.exists_fin_succ, bnF]
    tauto
  rwa [hcover] at hall
end PoincareMT.aY.dO
end
section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "Circle" => AddCircle (4 * (8 : ℝ))
noncomputable def aXF (c : ℝ) (x : P2) : P2 :=
  aen 8 (by norm_num) (((c + x.2 : ℝ) : Circle), x.1)
@[simp] theorem afA1 : aXF 0 = bjU := by
  funext x
  simp [aXF, bjU]
theorem rvr (c : ℝ) (x : P2) (k : ℤ) :
    aXF c (x + (0, 32 * (k : ℝ))) = aXF c x := by
  have hp : ((32 * (k : ℝ) : ℝ) : Circle) = 0 :=
    (AddCircle.coe_eq_zero_iff (4 * (8 : ℝ))).mpr ⟨k, by simp [zsmul_eq_mul]; ring⟩
  simp only [aXF, Prod.fst_add, Prod.snd_add, add_zero,
    ← add_assoc, AddCircle.coe_add, hp]
theorem ace2 (c : ℝ)
    (K : SimplicialComplex ℝ P2) (hK : K.faces.Finite)
    (ju : ∀ x ∈ K.space, x.1 ∈ Ioo (-1 : ℝ) 1) :
    fF (aXF c) K.space := by
  let s : P2 →ᴬ[ℝ] P2 :=
    ((ContinuousAffineMap.const ℝ P2 c) + (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  have hswap : fF s K.space := by
    exact (K.wY s).afb hK
  have hs (x : P2) : s x = (c + x.2, x.1) := rfl
  have hcomp :=
    (gce (L := 8) (d := 1)
      (by norm_num) (by norm_num) (by norm_num)).afH hswap
      (by
        intro x hx
        rw [hs]
        exact ⟨mem_univ _, ju x hx⟩)
  apply hcomp.congr
  intro x hx
  change aen 8 (by norm_num) (((s x).1 : Circle), (s x).2) =
    aen 8 (by norm_num) (((c + x.2 : ℝ) : Circle), x.1)
  rw [hs]
theorem rvB (c : ℝ) {a b : ℝ}
    (oT : b - a < 32) :
    InjOn (aXF c) (Icc (-1 : ℝ) 1 ×ˢ Icc a b) := by
    let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
    intro x hx' y hy' heq
    have h := cVJ (L := 8) (d := 1) (by norm_num) (by norm_num)
      (a₁ := (((c + x.2 : ℝ) : Circle), ⟨x.1, hx'.1⟩))
      (a₂ := (((c + y.2 : ℝ) : Circle), ⟨y.1, hy'.1⟩)) heq
    have ju := congrArg (fun z : Circle × Icc (-1 : ℝ) 1 => (z.2 : ℝ)) h
    have zW : (x.2 : Circle) = (y.2 : Circle) := by
      have hh := congrArg Prod.fst h
      change ((c + x.2 : ℝ) : Circle) = ((c + y.2 : ℝ) : Circle) at hh
      simpa only [AddCircle.coe_add, add_left_cancel_iff] using hh
    exact Prod.ext ju ((AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show x.2 ∈ Ico a (a + 4 * (8 : ℝ)) from ⟨hx'.2.1, by linarith [hx'.2.2]⟩)
      (show y.2 ∈ Ico a (a + 4 * (8 : ℝ)) from ⟨hy'.2.1, by linarith [hy'.2.2]⟩)).mp zW)
theorem ace3 (c : ℝ) {x y : P2}
    (hx : x.1 ∈ Icc (-1 : ℝ) 1) (hy : y.1 ∈ Icc (-1 : ℝ) 1) :
    aXF c x = aXF c y ↔
      ∃ k : ℤ, x = y + (0, 32 * (k : ℝ)) := by
  constructor
  · intro heq
    have h := cVJ (L := 8) (d := 1) (by norm_num) (by norm_num)
      (a₁ := (((c + x.2 : ℝ) : Circle), ⟨x.1, hx⟩))
      (a₂ := (((c + y.2 : ℝ) : Circle), ⟨y.1, hy⟩)) heq
    have hh := congrArg (fun z : Circle × Icc (-1 : ℝ) 1 => (z.2 : ℝ)) h
    have hp : (x.2 : Circle) = (y.2 : Circle) := by
      have h' := congrArg Prod.fst h
      change ((c + x.2 : ℝ) : Circle) = ((c + y.2 : ℝ) : Circle) at h'
      simpa only [AddCircle.coe_add, add_left_cancel_iff] using h'
    have hz : ((x.2 - y.2 : ℝ) : Circle) = 0 := by rw [AddCircle.coe_sub, hp, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (4 * (8 : ℝ))).mp hz
    refine ⟨k, Prod.ext ?_ ?_⟩
    · simpa only [Prod.fst_add, add_zero] using hh
    · change x.2 = y.2 + 32 * (k : ℝ)
      simp only [zsmul_eq_mul] at hk
      linarith
  · rintro ⟨k, rfl⟩
    exact rvr c y k
theorem aceL (c : ℝ)
    {D : Set P2} {a b : ℝ}
    (hD : c8 P2 D (frontier D)) (oT : b - a < 32)
    (aa9 : D ⊆ Ioo (-1 : ℝ) 1 ×ˢ Icc a b) :
    fF (aXF c) D ∧ InjOn (aXF c) D ∧
    c8 P2 (aXF c '' D) (frontier (aXF c '' D)) ∧
    aXF c '' frontier D = frontier (aXF c '' D) ∧
    aXF c '' D ⊆ depth 8 ⁻¹' Ioo (-1 : ℝ) 1 ∧
    ∃ Q : D ≃ₜ (aXF c '' D), Q.f8 ∧
      ∀ x : D, (Q x : P2) = aXF c x := by
  have ehd := hD
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := ehd
  have hp : fF (aXF c) D := hKs ▸
    ace2 c K hK (fun x hx => (aa9 (hKs ▸ hx)).1)
  have hi : InjOn (aXF c) D := by
    apply (rvB c oT).mono
    intro x hx
    exact ⟨⟨(aa9 hx).1.1.le, (aa9 hx).1.2.le⟩, (aa9 hx).2⟩
  have himage := hD.image hp hi
  have cW := himage.aGR rfl
  obtain ⟨Q, hQ, hQv⟩ := hp.akI hi
  refine ⟨hp, hi, cW.symm ▸ himage, cW.symm, ?_, Q, hQ, hQv⟩
  rintro _ ⟨x, hx, rfl⟩
  change depth 8 (aen 8 _ (((c + x.2 : ℝ) : Circle), x.1)) ∈ Ioo (-1 : ℝ) 1
  rw [bpu (by norm_num) (by
    have hh := abs_le.mpr ⟨(aa9 hx).1.1.le, (aa9 hx).1.2.le⟩
    linarith)]
  exact (aa9 hx).1
end PoincareMT.aY.dO
end
section
open Set Geometry wZ Topology unitInterval
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem rvZ
    {S : Set P2} (hS : c8 P2 S (frontier S)) (d0t : S ⊆ Ann)
    (bNk : ∀ x ∈ S, depth 8 x = -1 ∨ depth 8 x = 1 → x ∈ frontier S)
    (e : S ≃ₜ S) (he : e.f8)
    (a4o : ∀ x : S, (x : P2) ∈ frontier S → e x = x) :
    ∃ (H : I → Ann ≃ₜ Ann) (F Fi : (ℝ × P2) → P2),
      H 0 = Homeomorph.refl Ann ∧
      (∀ t : I, ∀ x : Ann, depth 8 (x : P2) = -1 ∨ depth 8 (x : P2) = 1 → H t x = x) ∧
      (∀ t : I, ∀ x : Ann, (x : P2) ∉ interior S → H t x = x) ∧
      Qe (fun z : I × Ann => H z.1 z.2) ∧
      Qe (fun z : I × Ann => (H z.1).symm z.2) ∧
      fF F (Icc (0 : ℝ) 1 ×ˢ Ann) ∧
      fF Fi (Icc (0 : ℝ) 1 ×ˢ Ann) ∧
      (∀ t : I, ∀ x : Ann, F ((t : ℝ), x) = (H t x : P2)) ∧
      (∀ t : I, ∀ x : Ann, Fi ((t : ℝ), x) = ((H t).symm x : P2)) ∧
      ∀ x : S, H 1 ⟨x, d0t x.property⟩ = ⟨e x, d0t (e x).property⟩ := by
  obtain ⟨G, F, Fi, aoQ, dKa, hc, hci, nT, hFv, b3O, hPL⟩ :=
    hS.ruS e he a4o
  have gdN (t : I) (x : P2) (hx : x ∉ S) : G t x = x :=
    nT t x (fun h => hx (interior_subset h))
  have ncJ (t : I) : MapsTo (G t) S S := by
    intro x hx
    by_contra hn
    have heq : G t x = x := (G t).injective (gdN t (G t x) hn)
    exact hn (heq.symm ▸ hx)
  have aq5 (t : I) (x : P2) : x ∈ Ann ↔ G t x ∈ Ann := by
    by_cases hx : x ∈ S
    · exact ⟨fun _ => d0t (ncJ t hx), fun _ => d0t hx⟩
    · rw [gdN t x hx]
  let H : I → Ann ≃ₜ Ann := fun t => (G t).subtype (aq5 t)
  have hHv (t : I) (x : Ann) : (H t x : P2) = G t x := rfl
  obtain ⟨K, hK, hKs⟩ := _root_.dO.c4T
    (by norm_num : (0 : ℝ) < 1) (by norm_num : 4 * (1 : ℝ) < 8)
  have dd3 := hPL K hK
  rw [hKs] at dd3
  refine ⟨H, F, Fi, ?_, ?_, ?_, ?_, ?_, dd3.1, dd3.2,
    fun t x => hFv t x, fun t x => b3O t x, ?_⟩
  · apply Homeomorph.ext
    intro x
    apply Subtype.ext
    rw [hHv, aoQ]
    rfl
  · intro t x hx
    apply Subtype.ext
    rw [hHv]
    apply nT
    intro hxi
    exact (bNk x (interior_subset hxi) hx).2 hxi
  · intro t x hx
    exact Subtype.ext (nT t x hx)
  · apply IsEmbedding.subtypeVal.continuous_iff.mpr
    exact hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  · apply IsEmbedding.subtypeVal.continuous_iff.mpr
    exact hci.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  · intro x
    apply Subtype.ext
    rw [hHv, dKa, e.bBo hS.isCompact.isClosed a4o x.property]
end PoincareMT.aY.dO
end
section
set_option maxHeartbeats 800000
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
local notation "p₀" => ((-1, 0) : P2)
local notation "p₁" => ((1, 0) : P2)
theorem rvV
    {W : Set P2} {a b : ℝ}
    (hW : c8 ℝ W {p₀, p₁}) (oT : b - a < 32)
    (aa9 : W ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc a b)
    (kZ : W \ {p₀, p₁} ⊆ Ioo (-1 : ℝ) 1 ×ˢ univ) :
    ∃ S : Set P2, c8 P2 S (frontier S) ∧ S ⊆ Ann ∧
      bjU p₀ ∈ frontier S ∧ bjU p₁ ∈ frontier S ∧
      bjU p₀ ≠ bjU p₁ ∧
      c8 ℝ (bjU '' W)
        {bjU p₀, bjU p₁} ∧
      c8 ℝ (bjU '' segment ℝ p₀ p₁)
        {bjU p₀, bjU p₁} ∧
      (bjU '' W) \ {bjU p₀, bjU p₁}
        ⊆ S \ frontier S ∧
      (bjU '' segment ℝ p₀ p₁) \
        {bjU p₀, bjU p₁} ⊆ S \ frontier S ∧
      ∀ x ∈ S, depth 8 x = -1 ∨ depth 8 x = 1 → x ∈ frontier S := by
  classical
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  have hzero := (aa9 (hW.1 (show p₀ ∈ ({p₀, p₁} : Set P2) by simp))).2
  have hab : a ≤ b := hzero.1.trans hzero.2
  let eps := (32 - (b - a)) / 4
  have oQ : 0 < eps := by dsimp [eps]; linarith
  let D : Set P2 := Icc (-1 : ℝ) 1 ×ˢ Icc (a - eps) (b + eps)
  have rvW : b + eps < a - eps + 32 := by dsimp [eps]; linarith
  have fN1 := (aa2 (by norm_num : (-1 : ℝ) < 1)).prod
    (aa2 (show a - eps < b + eps by linarith))
  have hD : c8 P2 D (frontier D) :=
    fN1.aGR rfl ▸ fN1
  have hDi : interior D = Ioo (-1 : ℝ) 1 ×ˢ Ioo (a - eps) (b + eps) := by
    simp only [D, interior_prod_eq, interior_Icc]
  have hWD : W ⊆ D := fun x hx =>
    ⟨(aa9 hx).1, ⟨by linarith [(aa9 hx).2.1], by linarith [(aa9 hx).2.2]⟩⟩
  have hsD : segment ℝ p₀ p₁ ⊆ D :=
    ((convex_Icc _ _).prod (convex_Icc _ _)).segment_subset
      (hWD (hW.1 (by simp))) (hWD (hW.1 (by simp)))
  have hWi : W \ {p₀, p₁} ⊆ interior D := by
    intro x hx
    rw [hDi]
    exact ⟨(kZ hx).1, ⟨by linarith [(aa9 hx.1).2.1],
      by linarith [(aa9 hx.1).2.2]⟩⟩
  have hsi : segment ℝ p₀ p₁ \ {p₀, p₁} ⊆ interior D := by
    intro x hx
    have hh := hsD hx.1
    have amE : x.2 = 0 := by
      have hz := ((convex_univ : Convex ℝ (univ : Set ℝ)).prod (convex_singleton (0 : ℝ))).segment_subset
        (show p₀ ∈ (univ ×ˢ ({0} : Set ℝ)) by simp)
        (show p₁ ∈ (univ ×ˢ ({0} : Set ℝ)) by simp) hx.1
      exact hz.2
    rw [hDi]
    refine ⟨⟨lt_of_le_of_ne hh.1.1 ?_, lt_of_le_of_ne hh.1.2 ?_⟩, ?_⟩
    · intro h
      exact hx.2 (Or.inl (Prod.ext h.symm amE))
    · intro h
      exact hx.2 (Or.inr (Prod.ext h amE))
    · rw [amE]
      constructor <;> linarith [hzero.1, hzero.2]
  have ehd := hD
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := ehd
  have hswap : fF (Prod.swap : P2 → P2) D := by
    rw [← hKs]
    exact (K.wY
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousAffineEquiv.toContinuousAffineMap).afb hK
  have r8 : fF bjU D :=
    (gce (L := 8) (d := 3 / 2)
      (by norm_num) (by norm_num) (by norm_num)).afH hswap (by
        intro x hx
        refine ⟨mem_univ _, ?_⟩
        change -(3 / 2 : ℝ) < x.1 ∧ x.1 < 3 / 2
        constructor <;> linarith only [hx.1.1, hx.1.2])
  have ahb (x : P2) (hx : x ∈ D) : depth 8 (bjU x) = x.1 := by
    exact bpu (by norm_num) (by
      have h := abs_le.mpr hx.1
      linarith) _
  have hinj : InjOn bjU D := by
    intro x hx y hy heq
    have h := cVJ (L := 8) (d := 1) (by norm_num) (by norm_num)
      (a₁ := ((x.2 : Circle), ⟨x.1, hx.1⟩)) (a₂ := ((y.2 : Circle), ⟨y.1, hy.1⟩)) heq
    have hh := congrArg (fun z : Circle × Icc (-1 : ℝ) 1 => (z.2 : ℝ)) h
    have hc := congrArg Prod.fst h
    exact Prod.ext hh ((AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show x.2 ∈ Ico (a - eps) (a - eps + 4 * (8 : ℝ)) from
        ⟨hx.2.1, by linarith only [hx.2.2, rvW]⟩)
      (show y.2 ∈ Ico (a - eps) (a - eps + 4 * (8 : ℝ)) from
        ⟨hy.2.1, by linarith only [hy.2.2, rvW]⟩)).mp hc)
  let S := bjU '' D
  have dbh := hD.image r8 hinj
  have cW : frontier S = bjU '' frontier D :=
    dbh.aGR rfl
  have hS : c8 P2 S (frontier S) := cW.symm ▸ dbh
  have nc0 (x : P2) (hx : x ∈ D) (he : x.1 = -1 ∨ x.1 = 1) : x ∈ frontier D := by
    refine ⟨subset_closure hx, ?_⟩
    rw [hDi]
    intro hi
    rcases he with he | he <;> linarith [hi.1.1, hi.1.2]
  have acW : c8 ℝ (segment ℝ p₀ p₁) {p₀, p₁} := by
    have h := bNe zero_lt_one
      (ContinuousAffineMap.lineMap p₀ p₁)
      (AffineMap.lineMap_injective ℝ (show p₀ ≠ p₁ by
        intro h
        have := congrArg Prod.fst h
        norm_num at this)).injOn
    simpa only [ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one, ← segment_eq_image_lineMap] using h
  refine ⟨S, hS, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact arO.mpr (ahb x hx ▸ hx.1)
  · rw [cW]
    exact mem_image_of_mem _ (nc0 p₀ (hWD (hW.1 (by simp))) (Or.inl rfl))
  · rw [cW]
    exact mem_image_of_mem _ (nc0 p₁ (hWD (hW.1 (by simp))) (Or.inr rfl))
  · intro h
    have := hinj (hWD (hW.1 (by simp))) (hWD (hW.1 (by simp))) h
    norm_num at this
  · simpa only [image_pair] using hW.aqT r8 hWD hinj
  · simpa only [image_pair] using acW.aqT r8 hsD hinj
  · rintro x ⟨⟨y, hy, rfl⟩, hn⟩
    have gXp : y ∉ ({p₀, p₁} : Set P2) := by
      rintro (rfl | rfl) <;> exact hn (by simp)
    exact (hS.aYn rfl).subset
      (r8.ciM rfl hinj (hWi ⟨hy, gXp⟩))
  · rintro x ⟨⟨y, hy, rfl⟩, hn⟩
    have gXp : y ∉ ({p₀, p₁} : Set P2) := by
      rintro (rfl | rfl) <;> exact hn (by simp)
    exact (hS.aYn rfl).subset
      (r8.ciM rfl hinj (hsi ⟨hy, gXp⟩))
  · rintro x ⟨y, hy, rfl⟩ he
    rw [ahb y hy] at he
    rw [cW]
    exact mem_image_of_mem _ (nc0 y hy he)
end PoincareMT.aY.dO
end
section
open Set Geometry unitInterval
namespace PoincareMT.aY.dO
local notation "V" => (ℝ × ℝ)
theorem acdA
    {q : ℝ → V} (hq : fF q (Icc (0 : ℝ) 1))
    (hi : InjOn q (Icc (0 : ℝ) 1))
    {l t c : ℝ} (hl : 0 ≤ l) (hlt : l < t) (ht : t ≤ 1) (hc : c < 0)
    (hql : (q l).2 = c) (hqt : (q t).2 = c)
    (hpos : ∀ x ∈ Ioo l t, c < (q x).2)
    {C U E : Set V} (hC : Convex ℝ C) (az2 : q '' Icc l t ⊆ C)
    (hU : IsOpen U) (hCU : C ⊆ U) (hE : IsClosed E) (hCE : Disjoint C E)
    (T : SimplicialComplex ℝ V) (hT : T.faces.Finite)
    (jG : ∀ x ∈ T.space, x.2 ≤ c)
    (edW : ∀ x ∈ T.space, x.2 = c → x = q l ∨ x = q t)
    (aVp : ∀ x ∈ Icc (0 : ℝ) 1 \ Icc l t, q x ∈ T.space ∪ E) :
    ∃ (D : Set V) (H : I → V ≃ₜ V) (F Fi : (ℝ × V) → V),
      c8 V D (frontier D) ∧ D ⊆ U ∧
      H 0 = Homeomorph.refl V ∧
      Qe (fun z : I × V => H z.1 z.2) ∧
      Qe (fun z : I × V => (H z.1).symm z.2) ∧
      (∀ s : I, ∀ x : V, x ∉ interior D → H s x = x) ∧
      (∀ s : I, ∀ x ∈ T.space ∪ E, H s x = x) ∧
      H 1 '' (q '' Icc l t) = segment ℝ (q l) (q t) ∧
      {x ∈ Icc (0 : ℝ) 1 | (H 1 (q x)).2 = 0} =
        {x ∈ Icc (0 : ℝ) 1 | (q x).2 = 0} \ Icc l t ∧
      (∀ s : I, ∀ x : V, F ((s : ℝ), x) = H s x) ∧
      (∀ s : I, ∀ x : V, Fi ((s : ℝ), x) = (H s).symm x) ∧
      ∀ K : SimplicialComplex ℝ V, K.faces.Finite →
        fF F (Icc (0 : ℝ) 1 ×ˢ K.space) ∧
        fF Fi (Icc (0 : ℝ) 1 ×ˢ K.space) := by
  have hsub : Icc l t ⊆ Icc (0 : ℝ) 1 :=
    fun x hx => ⟨hl.trans hx.1, hx.2.trans ht⟩
  have hpair : c8 ℝ (q '' Icc l t) {q l, q t} := by
    simpa only [image_pair] using (aa2 hlt).aqT hq hsub hi
  have hne : q l ≠ q t := fun h => hlt.ne (hi (hsub ⟨le_rfl, hlt.le⟩)
    (hsub ⟨hlt.le, le_rfl⟩) h)
  have hge (x : ℝ) (hx : x ∈ Icc l t) : c ≤ (q x).2 := by
    rcases hx.1.eq_or_lt with h | h
    · simp only [← h, hql, le_refl]
    rcases hx.2.eq_or_lt with he | he
    · simp only [he, hqt, le_refl]
    exact (hpos x ⟨h, he⟩).le
  have mJ : (q '' Icc l t) ∩ {x : V | x.2 = c} = {q l, q t} := by
    apply Subset.antisymm
    · rintro x ⟨⟨s, hs, rfl⟩, hsc⟩
      by_cases hsl : s = l
      · simp [hsl]
      by_cases hst : s = t
      · simp [hst]
      exact (not_lt_of_ge (le_of_eq hsc)
        (hpos s ⟨lt_of_le_of_ne hs.1 (Ne.symm hsl), lt_of_le_of_ne hs.2 hst⟩)).elim
    · rintro x (rfl | rfl)
      · exact ⟨mem_image_of_mem q ⟨le_rfl, hlt.le⟩, hql⟩
      · exact ⟨mem_image_of_mem q ⟨hlt.le, le_rfl⟩, hqt⟩
  obtain ⟨B, hB, _, hBC, _⟩ := acdB hpair hne
    (by rintro _ ⟨x, hx, rfl⟩; exact hge x hx) mJ hC az2
  obtain ⟨D, H, F, Fi, hD, hDU, hzero, hcont, ncr, nT, hres, j6,
      hF, hFi, hPL⟩ := acdC
    hpair hne hql hqt (by rintro _ ⟨x, hx, rfl⟩; exact hge x hx) mJ
    (by simpa only [union_comm] using hB) hU (hBC.trans hCU) hE
    (hCE.mono_left hBC) T hT jG edW
  have abH (x : ℝ) (hx : x ∈ Icc l t) : (H 1 (q x)).2 = c := by
    have hm := j6.subset (mem_image_of_mem (H 1) (mem_image_of_mem q hx))
    have hconv : Convex ℝ {x : V | x.2 = c} :=
      (convex_singleton c).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
    exact hconv.segment_subset hql hqt hm
  refine ⟨D, H, F, Fi, hD, hDU, hzero, hcont, ncr, nT, hres, j6,
    ?_, hF, hFi, hPL⟩
  ext x
  constructor
  · rintro ⟨hx, amE⟩
    have hout : x ∉ Icc l t := fun hh => hc.ne ((abH x hh).symm.trans amE)
    refine ⟨⟨hx, ?_⟩, hout⟩
    rwa [hres 1 (q x) (aVp x ⟨hx, hout⟩)] at amE
  · rintro ⟨⟨hx, amE⟩, hout⟩
    exact ⟨hx, (congrArg Prod.snd (hres 1 (q x) (aVp x ⟨hx, hout⟩))).trans amE⟩
theorem acdD
    {r f : ℝ → V}
    (hsub : {x ∈ Icc (0 : ℝ) 1 | (f x).2 = 0} ⊆
      {x ∈ Icc (0 : ℝ) 1 | (r x).2 = 0})
    (l7 : ∀ x ∈ Icc (0 : ℝ) 1, (r x).2 = 0 →
      ∃ a b m : ℝ, 0 ≤ a ∧ a < x ∧ x < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
        ∀ y ∈ Icc a b, (r y).2 = m * (y - x))
    (hlocal : ∀ x ∈ Icc (0 : ℝ) 1, (f x).2 = 0 →
      ∃ η : ℝ, 0 < η ∧ ∀ y ∈ Icc (0 : ℝ) 1, |y - x| < η → f y = r y) :
    ∀ x ∈ Icc (0 : ℝ) 1, (f x).2 = 0 →
      ∃ a b m : ℝ, 0 ≤ a ∧ a < x ∧ x < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
        ∀ y ∈ Icc a b, (f y).2 = m * (y - x) := by
  intro x hx hz
  obtain ⟨a, b, m, ha, hax, hxb, hb, hm, oA⟩ := l7 x hx (hsub ⟨hx, hz⟩).2
  obtain ⟨η, hη, heq⟩ := hlocal x hx hz
  refine ⟨max a (x - η / 2), min b (x + η / 2), m,
    ha.trans (le_max_left _ _), max_lt hax (by linarith),
    lt_min hxb (by linarith), (min_le_left _ _).trans hb, hm, ?_⟩
  intro y hy
  have hya : a ≤ y := (le_max_left _ _).trans hy.1
  have hyb : y ≤ b := hy.2.trans (min_le_left _ _)
  rw [heq y ⟨ha.trans hya, hyb.trans hb⟩ ?_]
  · exact oA y ⟨hya, hyb⟩
  · apply abs_lt.mpr
    have hlo := (le_max_right a (x - η / 2)).trans hy.1
    have hhi := hy.2.trans (min_le_right b (x + η / 2))
    constructor <;> linarith
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem abEv
    (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ) (hK : K.faces.Finite)
    (hA : InjOn A K.vertices)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2) :
    ∃ W : aIv E,
      W.carrier = K.space ∧ W.height = A ∧
      Function.support W.aDx ⊆ A '' K.vertices ∧
      (A '' K.vertices).Finite ∧
      (∀ x ∈ W.carrier, A x ∉ A '' K.vertices →
        x ∈ closure (W.carrier ∩ {y | A y < A x}) ∧
          x ∈ closure (W.carrier ∩ {y | A x < A y})) ∧
      W.bRc := by
  obtain ⟨W, hWK, hWA, hsupport, hfinite, ajv, apj⟩ :=
    K.abEa A hK hA hpure k9
  refine ⟨W, hWK, hWA, hsupport, hfinite, ajv, ?_⟩
  intro c hc
  obtain ⟨m, n, P, q, hm, _, _, hP, kL, hpair, ajQ, hcount, hacc, aMH⟩ :=
    apj c hc
  refine ⟨m, n, P, q, hm, hP, ?_, hpair, ajQ, hcount, ?_, ?_⟩
  · simpa only [hWK, hWA] using kL
  · simpa only [hWK, hWA] using hacc
  · intro ε hε
    obtain ⟨β, hβ, γ, hγ, ⟨M⟩, ⟨bby⟩⟩ := aMH ε hε
    refine ⟨β, hβ, γ, hγ, ?_, ?_⟩
    · simpa only [hWK, hWA] using Nonempty.intro M.toCollarSlab
    · simpa only [hWK, hWA] using Nonempty.intro bby.toCollarSlab
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
private theorem ril {E : Type*}
    [Qa E] [Qb ℝ E]
    {C : Set E} (h0 : (0 : E) ∈ interior C)
    (A : E →ₗ[ℝ] ℝ) (hA : A ≠ 0) :
    (∃ x ∈ interior C, A x < 0) ∧ ∃ x ∈ interior C, 0 < A x := by
  obtain ⟨v, hv⟩ := LinearMap.surjective hA (1 : ℝ)
  let U : Set ℝ := (fun t : ℝ => t • v) ⁻¹' interior C
  have hU : IsOpen U := isOpen_interior.preimage (continuous_id.smul continuous_const)
  have h0U : (0 : ℝ) ∈ U := by
    change (0 : ℝ) • v ∈ interior C
    simpa only [zero_smul] using h0
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU 0 h0U
  have hp : ε / 2 ∈ ball (0 : ℝ) ε := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hn : -(ε / 2) ∈ ball (0 : ℝ) ε := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  refine ⟨⟨-(ε / 2) • v, hεU hn, ?_⟩, ⟨(ε / 2) • v, hεU hp, ?_⟩⟩
  · rw [map_smul, hv, smul_eq_mul, mul_one]
    exact neg_neg_of_pos (half_pos hε)
  · rw [map_smul, hv, smul_eq_mul, mul_one]
    exact half_pos hε
private theorem rio {E : Type*}
    [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Finite ι] {C : Set E} (hC : Qf C)
    (L : ι → E →ₗ[ℝ] ℝ) (hrep : C = {x | ∀ i, L i x ≤ 1}) :
    ∃ J : SimplicialComplex ℝ E, J.faces.Finite ∧ J.space = C := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let A : ι → E →ᵃ[ℝ] ℝ := fun i =>
    (L i).toAffineMap - AffineMap.const ℝ E 1
  let H := Finset.univ.image A
  apply hC.b3f H
  rw [hrep]
  ext x
  simp only [H, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, A, AffineMap.coe_sub, Pi.sub_apply,
    LinearMap.coe_toAffineMap, AffineMap.const_apply, sub_nonpos]
theorem abFT {E : Type*}
    [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E] (hdim : Module.finrank ℝ E = 2)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (h0K : (0 : E) ∈ K.vertices)
    (B : E →ₗ[ℝ] ℝ) (hB : B ≠ 0)
    (mo : ∀ x ∈ K.space, 0 ≤ B x)
    {U : Set E} (hU : IsOpen U) (h0U : (0 : E) ∈ U)
    (hlocal : ∀ x ∈ U, x ∈ K.space ↔ 0 ≤ B x) :
    c8 ℝ (K.link 0).space
      ((K.link 0).space ∩ {x | B x = 0}) := by
  classical
  let coords : E ≃L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim)
  obtain ⟨C, L, _, hC, hcv, h0C, hCU, hdisj, ab8, hL, hrep, _, _⟩ :=
    K.fuz hK h0K hU h0U coords
  obtain ⟨J, hJ, hJC⟩ := rio hC L hrep
  obtain ⟨abH, _⟩ := ril h0C B hB
  have hcap := J.ciR (F := ℝ)
    hJ hC hcv hJC B.toAffineMap abH ⟨0, h0C, B.map_zero⟩
      (by simpa using hdim)
  have adi : (K.jZ 0).space ∩ frontier C =
      frontier C ∩ {x | 0 ≤ B x} := by
    ext x
    constructor
    · rintro ⟨hx, hxC⟩
      exact ⟨hxC, mo x (SimplicialComplex.zV
        (show K.jZ 0 ≤ K from fun _ hs => hs.1) hx)⟩
    · rintro ⟨hxC, hxB⟩
      have hxC' := hC.isClosed.frontier_subset hxC
      exact ⟨(ab8.subset ⟨(hlocal x (hCU hxC')).mpr hxB, hxC'⟩).1, hxC⟩
  have eWQ : (K.link 0).aTV B.toAffineMap := by
    intro s hs
    exact Or.inr (fun x hx => mo x (K.convexHull_subset_space hs.1 hx))
  obtain ⟨e, he, as4⟩ :=
    K.rip hK B eWQ
      hC hcv h0C hdisj L hL hrep
  let d := e.trans (Homeomorph.setCongr adi)
  have hd : d.f8 := he.setCongr rfl adi
  apply hcap.bnm inter_subset_left d hd
  intro x
  change ((x : E) ∈ (K.link 0).space ∧ B x = 0) ↔
    ((d x : E) ∈ frontier C ∧ B (d x : E) = 0)
  exact ⟨fun hx => ⟨(d x).property.1, (as4 x).mpr hx.2⟩,
    fun hx => ⟨x.property, (as4 x).mp hx.2⟩⟩
theorem riq {E : Type*}
    [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3)
    {Q : Set (Fin 2 → ℝ)} {S V : Set E}
    {f : (Fin 2 → ℝ) → E} (hf : fF f Q)
    (hinj : InjOn f Q) (hf0 : f 0 = 0) (h0Q : (0 : Fin 2 → ℝ) ∈ Q)
    (B : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (hB : B ≠ 0)
    (fXh : ∀ x ∈ Q, 0 ≤ B x)
    {U : Set (Fin 2 → ℝ)} (hU : IsOpen U) (h0U : (0 : Fin 2 → ℝ) ∈ U)
    (gpJ : ∀ x ∈ U, x ∈ Q ↔ 0 ≤ B x)
    (A : E →ₗ[ℝ] ℝ) (hA : A ≠ 0)
    (iYs : ∀ x ∈ Q, 0 ≤ A (f x))
    (hfzero : ∀ x ∈ Q, A (f x) = 0 ↔ B x = 0)
    (hV : IsOpen V) (h0V : (0 : E) ∈ V)
    (kL : S ∩ V = (f '' Q) ∩ V) :
    ∃ H : Qc E ((ℝ × ℝ) × ℝ),
      (0 : E) ∈ H.source ∧ H.source ⊆ V ∧
      H.target = interior (alF.box 1) ∧
      k7 H H.source ∧
      k7 H.symm H.target ∧ H 0 = 0 ∧
      (∀ x ∈ H.source, 0 ≤ A x ↔ 0 ≤ (H x).1.1) ∧
      ∀ x ∈ H.source, x ∈ S ↔ 0 ≤ (H x).1.1 ∧ (H x).2 = 0 := by
  classical
  obtain ⟨K, hK, hKQ, hfK⟩ := hf
  obtain ⟨D, hD, hDK, h0D⟩ := K.e1E hK {0}
    (by simpa only [Finset.coe_singleton, singleton_subset_iff, hKQ] using h0Q)
  have hDs : D.space = Q := hDK.aaN.trans hKQ
  have agu : (0 : Fin 2 → ℝ) ∈ D.vertices := h0D (by simp)
  have hfD : D.n9 f := hDK.a50 hfK
  have knh : InjOn f D.space := hinj.mono hDs.subset
  have hsource := abFT (by simp) D hD
    agu B hB (fun x hx => fXh x (hDs.subset hx)) hU h0U
      (fun x hx => by rw [hDs]; exact gpJ x hx)
  let M := hfD.afc knh
  have hM : M.faces.Finite := hfD.apx knh hD
  have hMs : M.space = f '' Q := by rw [hfD.akX, hDs]
  have h0M : (0 : E) ∈ M.vertices := by
    rw [hfD.aTS]
    exact ⟨0, agu, hf0⟩
  have rir (x : E) (hx : x ∈ M.space) : 0 ≤ A x := by
    rw [hMs] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact iYs y hy
  have ace : (M.link 0).space = f '' (D.link 0).space := by
    simpa only [hf0] using hfD.blI knh agu
  have bc1 : (D.link 0).space ⊆ D.space :=
    SimplicialComplex.zV (fun _ hs => hs.1)
  have rit : (D.link 0).n9 f := fun s hs => hfD s hs.1
  let d := (rit.homeomorphImage (SimplicialComplex.bGT hD 0)
    (knh.mono bc1)).trans (Homeomorph.setCongr ace.symm)
  have hd : d.f8 :=
    ⟨f, ⟨D.link 0, SimplicialComplex.bGT hD 0, rfl, rit⟩,
      fun _ => rfl⟩
  have htarget : c8 ℝ (M.link 0).space
      ((M.link 0).space ∩ {x | A x = 0}) := by
    apply hsource.bnm inter_subset_left d.symm hd.symm
    intro x
    have hfx : f (d.symm x) = (x : E) := congrArg Subtype.val (d.apply_symm_apply x)
    have hz := hfzero (d.symm x) (hDs.subset (bc1 (d.symm x).property))
    rw [hfx] at hz
    exact ⟨fun hx => ⟨(d.symm x).property, hz.mp hx.2⟩,
      fun hx => ⟨x.property, hz.mpr hx.2⟩⟩
  let coords : E ≃L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim)
  obtain ⟨C, L, _, hC, hcv, h0C, hCV, hdisj, ab8, hL, hrep, _, _⟩ :=
    M.fuz hM h0M hV h0V coords
  obtain ⟨J, hJ, hJC⟩ := rio hC L hrep
  have eWQ : (M.link 0).aTV A.toAffineMap := by
    intro s hs
    exact Or.inr (fun x hx => rir x (M.convexHull_subset_space hs.1 hx))
  obtain ⟨e, he, as4⟩ :=
    M.rip hM A eWQ
      hC hcv h0C hdisj L hL hrep
  let w := (M.jZ 0).space ∩ frontier C
  have hw : c8 ℝ w (w ∩ {x | A x = 0}) := by
    apply htarget.bnm inter_subset_left e.symm he.symm
    intro x
    have hz := as4 (e.symm x)
    rw [e.apply_symm_apply] at hz
    exact ⟨fun hx => ⟨(e.symm x).property, hz.mp hx.2⟩,
      fun hx => ⟨x.property, hz.mpr hx.2⟩⟩
  obtain ⟨a, b, hab, fq⟩ := hw.brT
  have ha : a ∈ w ∩ {x | A x = 0} := fq.symm.subset (Or.inl rfl)
  have hb : b ∈ w ∩ {x | A x = 0} := fq.symm.subset (Or.inr rfl)
  have hwab : c8 ℝ w {a, b} := fq ▸ hw
  have kZ : w \ {a, b} ⊆
      (frontier C ∩ {x | 0 ≤ A x}) \ (frontier C ∩ {x | A x = 0}) := by
    intro x hx
    refine ⟨⟨hx.1.2, rir x (SimplicialComplex.zV
      (show M.jZ 0 ≤ M from fun _ hs => hs.1) hx.1.1)⟩, ?_⟩
    exact fun hz => hx.2 (fq.subset ⟨hx.1, hz.2⟩)
  have hSC : S ∩ C = M.space ∩ C := by
    ext x
    constructor
    · rintro ⟨hx, hxC⟩
      exact ⟨hMs.symm.subset (kL.subset ⟨hx, hCV hxC⟩).1, hxC⟩
    · rintro ⟨hx, hxC⟩
      exact ⟨(kL.symm.subset ⟨hMs.subset hx, hCV hxC⟩).1, hxC⟩
  have hcone : S ∩ C = convexJoin ℝ {0} w := by
    rw [hSC, ab8]
    exact (M.gQA hC hcv h0C hdisj
      ⟨a, ha.1⟩).symm
  obtain ⟨abH, mo⟩ := ril h0C A hA
  obtain ⟨H, hHs, hHt, hH, hHi, hH0, hHA, hHS⟩ :=
    abFV hdim J hJ hC hcv hJC h0C A
      abH mo hab ha.1.2 hb.1.2 ha.2 hb.2 hwab kZ hcone
  exact ⟨H, hHs.symm.subset h0C, fun _ hx => hCV (interior_subset (hHs.subset hx)),
    hHt, hH, hHi, hH0, hHA, hHS⟩
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => (V2 × ℝ)
local notation "Cube" => closedBall (0 : V2) 1
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {R D : Set E} {b : Cube ≃ₜ D}
  {T : aqk R D b} {c : E ≃ᴬ[ℝ] V}
theorem cjl.abE4
    (O : cjl T c)
    (kZ : ∀ x : Cube, (b x : E) ∈ frontier R ↔ (x : V2) ∈ sphere 0 1)
    (p q : T.disk.vertices) {s : Finset E} (hs : s ∈ T.disk.faces)
    (hsc : s.card = 2) (hps : (p : E) ∈ s) (hqs : (q : E) ∈ s) :
    T.ad3 s ∩ {x | 0 ≤ O.height p x} =
      T.ad3 s ∩ {x | 0 ≤ O.height q x} := by
  have h3 : Module.finrank ℝ E = 3 := by
    simpa [Module.finrank_prod] using c.toAffineEquiv.linear.finrank_eq
  let f : E → ℝ := fun x => ((T.aB3 p).chart x).2
  obtain ⟨hn, hp, t, ht, u, hu, v, hv, hst, htc, htu, htv,
      huc, hvc, hum, hvm, hun, hvp⟩ :=
    T.abE5 h3 kZ p hps hs hsc
  have hball := T.e3Y h3 p hps hs hsc
  have hpS := T.ei2 p hps
  have hqS := T.ei2 q hqs
  have huZ := hball.1 hum
  have hvZ := hball.1 hvm
  have knd : u.centroid ℝ id ∈ convexHull ℝ (u : Set E) :=
    u.centroid_mem_convexHull (T.ambient.nonempty_of_mem_faces hu)
  have eEa : v.centroid ℝ id ∈ convexHull ℝ (v : Set E) :=
    v.centroid_mem_convexHull (T.ambient.nonempty_of_mem_faces hv)
  have asP (x : E) (hx : x ∈ T.ad3 s) (hxD : x ∈ D) : f x = 0 := by
    have hz : O.weight p * f x = 0 :=
      (O.height_eq_zero_iff p (hpS hx) hx.2).mpr hxD
    exact (mul_eq_zero.mp hz).resolve_left (O.nonzero p)
  have huD : u.centroid ℝ id ∉ D := fun hx =>
    (ne_of_lt hun) (asP _ huZ hx)
  have hvD : v.centroid ℝ id ∉ D := fun hx =>
    (ne_of_gt hvp) (asP _ hvZ hx)
  by_cases aiL : 0 < O.weight p
  · have hqpos := O.rhO p q hp
      (fun _ hx => hx.1.2) (fun _ hx => hqS hx.1)
      (fun _ hx => Or.inl ⟨hx.1.1, hx.2⟩)
      ht htc (hst hps) (hst hqs) hv hvc htv ⟨hvZ, hvp.le⟩ eEa
      (show 0 < O.height p (v.centroid ℝ id) from mul_pos aiL hvp) hvD
    have dxX := O.rhP p q hn
      (fun _ hx => hx.1.2) (fun _ hx => hqS hx.1)
      (fun _ hx => Or.inr ⟨hx.1.1, hx.2⟩)
      ht htc (hst hps) (hst hqs) hu huc htu ⟨huZ, hun.le⟩ knd
      (show O.height p (u.centroid ℝ id) < 0 from mul_neg_of_pos_of_neg aiL hun) huD
    apply O.m3u p q (fun _ hx => hx.2) hpS hqS
    · intro x hx
      have z8 : 0 ≤ f x := by
        by_contra h
        exact (not_lt_of_ge (show 0 ≤ O.weight p * f x from hx.2))
          (mul_neg_of_pos_of_neg aiL (lt_of_not_ge h))
      exact hqpos ⟨hx.1, z8⟩
    · intro x hx
      have z8 : f x ≤ 0 := by
        by_contra h
        exact (not_lt_of_ge (show O.weight p * f x ≤ 0 from hx.2))
          (mul_pos aiL (lt_of_not_ge h))
      exact dxX ⟨hx.1, z8⟩
  · have fIL : O.weight p < 0 :=
      lt_of_le_of_ne (le_of_not_gt aiL) (O.nonzero p)
    have hqpos := O.rhO p q hn
      (fun _ hx => hx.1.2) (fun _ hx => hqS hx.1)
      (fun _ hx => Or.inr ⟨hx.1.1, hx.2⟩)
      ht htc (hst hps) (hst hqs) hu huc htu ⟨huZ, hun.le⟩ knd
      (show 0 < O.height p (u.centroid ℝ id) from mul_pos_of_neg_of_neg fIL hun) huD
    have dxX := O.rhP p q hp
      (fun _ hx => hx.1.2) (fun _ hx => hqS hx.1)
      (fun _ hx => Or.inl ⟨hx.1.1, hx.2⟩)
      ht htc (hst hps) (hst hqs) hv hvc htv ⟨hvZ, hvp.le⟩ eEa
      (show O.height p (v.centroid ℝ id) < 0 from mul_neg_of_neg_of_pos fIL hvp) hvD
    apply O.m3u p q (fun _ hx => hx.2) hpS hqS
    · intro x hx
      have z8 : f x ≤ 0 := by
        by_contra h
        exact (not_lt_of_ge (show 0 ≤ O.weight p * f x from hx.2))
          (mul_neg_of_neg_of_pos fIL (lt_of_not_ge h))
      exact hqpos ⟨hx.1, z8⟩
    · intro x hx
      have z8 : 0 ≤ f x := by
        by_contra h
        exact (not_lt_of_ge (show O.weight p * f x ≤ 0 from hx.2))
          (mul_pos_of_neg_of_neg fIL (lt_of_not_ge h))
      exact dxX ⟨hx.1, z8⟩
end PoincareMT.aY.afP
end
section
open Set Geometry alF
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem abEW
    (F₀ F₁ : ((ℝ × ℝ) × ℝ) → E)
    (f : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E) {r : ℝ} (hr : 0 < r)
    (hF₀ : fF F₀ (box r))
    (hF₁ : fF F₁ (box r))
    (b2m : InjOn F₀ (box r)) (b5E : InjOn F₁ (box r))
    (e4g : ∀ t z, t ∈ Icc (-r) r → z ∈ Icc (-r) r →
      F₀ ((t, r), z) = f ((t, 0), z))
    (fxq : ∀ t z, t ∈ Icc (-r) r → z ∈ Icc (-r) r →
      F₁ ((t, -r), z) = f ((t, 0), z))
    (kS : (F₀ '' box r) ∩ (F₁ '' box r) =
      f '' ((Icc (-r) r ×ˢ {0}) ×ˢ Icc (-r) r)) :
    let d := f '' ((Icc (-r) r ×ˢ {0}) ×ˢ Icc (-r) r)
    let q := f '' ((({-r, r} ×ˢ {0}) ×ˢ Icc (-r) r) ∪
      ((Icc (-r) r ×ˢ {0}) ×ˢ {-r, r}))
    c8 ((ℝ × ℝ) × ℝ) ((F₀ '' box r) ∪ (F₁ '' box r))
      (((F₀ '' cpZ r) \ (d \ q)) ∪
        ((F₁ '' cpZ r) \ (d \ q))) := by
  let D : Set ((ℝ × ℝ) × ℝ) := (Icc (-r) r ×ˢ {0}) ×ˢ Icc (-r) r
  let Q : Set ((ℝ × ℝ) × ℝ) :=
    (({-r, r} ×ˢ {0}) ×ˢ Icc (-r) r) ∪ ((Icc (-r) r ×ˢ {0}) ×ˢ {-r, r})
  have hI : c8 ℝ (Icc (-r) r) {-r, r} :=
    aa2 (by linarith)
  have hD : c8 (ℝ × ℝ) D Q := (hI.prod_singleton (0 : ℝ)).prod hI
  have hd : c8 (ℝ × ℝ) (f '' D) (f '' Q) :=
    hD.affine_image f.toContinuousAffineMap f.injective.injOn
  have hzero : (0 : ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr.le, hr.le⟩
  have hneg : -r ∈ Icc (-r) r := ⟨le_rfl, by linarith⟩
  have hpos : r ∈ Icc (-r) r := ⟨by linarith, le_rfl⟩
  have hleft (t z : ℝ) (ht : t ∈ Icc (-r) r) (hz : z ∈ Icc (-r) r) :
      ((t, -r), z) ∈ cpZ r :=
    Or.inl ⟨Or.inr ⟨ht, Or.inl rfl⟩, hz⟩
  have hright (t z : ℝ) (ht : t ∈ Icc (-r) r) (hz : z ∈ Icc (-r) r) :
      ((t, r), z) ∈ cpZ r :=
    Or.inl ⟨Or.inr ⟨ht, Or.inr rfl⟩, hz⟩
  have hd₀ : f '' D ⊆ F₀ '' cpZ r := by
    rintro _ ⟨⟨⟨t, s⟩, z⟩, ⟨⟨ht, hs⟩, hz⟩, rfl⟩
    have hs0 : s = 0 := hs
    subst s
    exact ⟨((t, r), z), hright t z ht hz, e4g t z ht hz⟩
  have hd₁ : f '' D ⊆ F₁ '' cpZ r := by
    rintro _ ⟨⟨⟨t, s⟩, z⟩, ⟨⟨ht, hs⟩, hz⟩, rfl⟩
    have hs0 : s = 0 := hs
    subst s
    exact ⟨((t, -r), z), hleft t z ht hz, fxq t z ht hz⟩
  have de6 : ((F₀ '' cpZ r) \ (f '' D)).Nonempty := by
    refine ⟨F₀ ((0, -r), 0), ⟨_, hleft 0 0 hzero hzero, rfl⟩, ?_⟩
    rintro ⟨⟨⟨t, s⟩, z⟩, ⟨⟨ht, hs⟩, hz⟩, heq⟩
    have hs0 : s = 0 := hs
    subst s
    have aAW : ((0, -r), 0) = ((t, r), z) :=
      b2m ⟨⟨hzero, hneg⟩, hzero⟩ ⟨⟨ht, hpos⟩, hz⟩
        (heq.symm.trans (e4g t z ht hz).symm)
    have hbad : -r = r := congrArg (fun x : (ℝ × ℝ) × ℝ => x.1.2) aAW
    linarith
  have dsg : ((F₁ '' cpZ r) \ (f '' D)).Nonempty := by
    refine ⟨F₁ ((0, r), 0), ⟨_, hright 0 0 hzero hzero, rfl⟩, ?_⟩
    rintro ⟨⟨⟨t, s⟩, z⟩, ⟨⟨ht, hs⟩, hz⟩, heq⟩
    have hs0 : s = 0 := hs
    subst s
    have aAW : ((0, r), 0) = ((t, -r), z) :=
      b5E ⟨⟨hzero, hpos⟩, hzero⟩ ⟨⟨ht, hneg⟩, hz⟩
        (heq.symm.trans (fxq t z ht hz).symm)
    have hbad : r = -r := congrArg (fun x : (ℝ × ℝ) × ℝ => x.1.2) aAW
    linarith
  exact ((ei1 hr).image hF₀ b2m).f7j
    ((ei1 hr).image hF₁ b5E) hd hd₀ hd₁ de6 dsg kS
end Geometry
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "J" => Icc (-1 : ℝ) 1
local notation "W" => (ℝ × V2)
local notation "C8" => AddCircle (4 * (2 : ℝ))
theorem abNN (alpha : ℝ →ᴬ[ℝ] ℝ)
    (aec : ((alpha (-1) : ℝ) : C8) = 0)
    (aeB : ((alpha 1 : ℝ) : C8) = 0) :
    ∃ e : (J ×ˢ Q) ≃ₜ (J ×ˢ Q), e.f8 ∧
      (∀ x : (J ×ˢ Q : Set W), (e x : W) =
        ((x : W).1, (av8
          (av8.symm ⟨(x : W).2, x.property.2⟩ +
            ((alpha (x : W).1 : ℝ) : C8)) : V2))) ∧
      ∀ x : (J ×ˢ Q : Set W), (x : W).1 = -1 ∨ (x : W).1 = 1 → e x = x := by
  classical
  let : Fact (0 < 4 * (2 : ℝ)) := ⟨by norm_num⟩
  let D : (J × Q) ≃ₜ (J × Q) :=
    { toFun := fun x => (x.1, av8
        (av8.symm x.2 + ((alpha (x.1 : ℝ) : ℝ) : C8)))
      invFun := fun x => (x.1, av8
        (av8.symm x.2 - ((alpha (x.1 : ℝ) : ℝ) : C8)))
      left_inv := by intro x; simp
      right_inv := by intro x; simp
      continuous_toFun := continuous_fst.prodMk
        (av8.continuous.comp
          ((av8.symm.continuous.comp continuous_snd).add
            ((AddCircle.continuous_mk' _).comp
              (alpha.continuous.comp continuous_fst.subtype_val))))
      continuous_invFun := continuous_fst.prodMk
        (av8.continuous.comp
          ((av8.symm.continuous.comp continuous_snd).sub
            ((AddCircle.continuous_mk' _).comp
              (alpha.continuous.comp continuous_fst.subtype_val)))) }
  let e := (Homeomorph.Set.prod J Q).trans (D.trans (Homeomorph.Set.prod J Q).symm)
  have heval (x : (J ×ˢ Q : Set W)) : (e x : W) =
      ((x : W).1, (av8 (av8.symm ⟨(x : W).2, x.property.2⟩ +
        ((alpha (x : W).1 : ℝ) : C8)) : V2)) := rfl
  let F : W → W := fun p => if hp : p ∈ J ×ˢ Q then e ⟨p, hp⟩ else p
  have hF (p : W) (hp : p ∈ J ×ˢ Q) : F p =
      (p.1, (av8 (av8.symm ⟨p.2, hp.2⟩ +
        ((alpha p.1 : ℝ) : C8)) : V2)) := by
    simp only [F, dif_pos hp]
    exact heval ⟨p, hp⟩
  let b : (ℝ × ℝ) → W := fun p => (p.1, (av8 ((p.2 : ℝ) : C8) : V2))
  let rect (c : ℝ) : Set (ℝ × ℝ) := J ×ˢ Icc c (c + 4)
  have afm (c : ℝ) : c8 (ℝ × ℝ) (rect c)
      ((({-1, 1} : Set ℝ) ×ˢ Icc c (c + 4)) ∪ (J ×ˢ {c, c + 4})) :=
    (aa2 (by norm_num : (-1 : ℝ) < 1)).prod
      (aa2 (by linarith : c < c + 4))
  have hb (c : ℝ) : fF b (rect c) := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := afm c
    have hs : fF Prod.fst (rect c) :=
      ⟨K, hK, hKs, K.wY
        (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap⟩
    have ht : fF Prod.snd (rect c) :=
      ⟨K, hK, hKs, K.wY
        (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap⟩
    exact hs.prod_mk (iYQ ht)
  have f4v (c : ℝ) : InjOn b (rect c) := by
    intro x hx y hy hxy
    have hs : x.1 = y.1 := by
      simpa only [b] using congrArg (Prod.fst : W → ℝ) hxy
    have ht : (x.2 : C8) = (y.2 : C8) := by
      apply av8.injective
      apply Subtype.ext
      exact congrArg (Prod.snd : W → V2) hxy
    have hxi : x.2 ∈ Ico c (c + 4 * (2 : ℝ)) :=
      ⟨hx.2.1, by linarith [hx.2.2]⟩
    have hyi : y.2 ∈ Ico c (c + 4 * (2 : ℝ)) :=
      ⟨hy.2.1, by linarith [hy.2.2]⟩
    exact Prod.ext hs ((AddCircle.coe_eq_coe_iff_of_mem_Ico hxi hyi).mp ht)
  have hbmem (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ rect c) : b p ∈ J ×ˢ Q :=
    ⟨hp.1, (av8 _).property⟩
  have hFb (c : ℝ) : fF (F ∘ b) (rect c) := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := afm c
    let s : (ℝ × ℝ) →ᴬ[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
    let t : (ℝ × ℝ) →ᴬ[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
    have hs : fF s (rect c) :=
      ⟨K, hK, hKs, K.wY s⟩
    have hang : fF (t + alpha.comp s) (rect c) :=
      ⟨K, hK, hKs, K.wY (t + alpha.comp s)⟩
    apply (hs.prod_mk (iYQ hang)).congr
    intro p hp
    change (p.1, (av8 (((p.2 + alpha p.1 : ℝ)) : C8) : V2)) = F (b p)
    rw [hF _ (hbmem c hp)]
    simp only [b, av8.symm_apply_apply, AddCircle.coe_add]
  have bhU (c : ℝ) : fF F (b '' rect c) := by
    obtain ⟨g, hg, hgeq⟩ := (hb c).akI (f4v c)
    obtain ⟨r, hr, hreq⟩ := hg.symm
    have hrmem {x : W} (hx : x ∈ b '' rect c) : r x ∈ rect c := by
      rw [← hreq ⟨x, hx⟩]
      exact (g.symm ⟨x, hx⟩).property
    have hbr {x : W} (hx : x ∈ b '' rect c) : b (r x) = x := by
      rw [← hreq ⟨x, hx⟩, ← hgeq, g.apply_symm_apply]
    apply ((hFb c).comp hr (fun _ hx => hrmem hx)).congr
    intro x hx
    change F (b (r x)) = F x
    rw [hbr hx]
  have hcover : (b '' rect 0) ∪ (b '' rect 4) = J ×ˢ Q := by
    ext x
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact hbmem 0 hp
      · exact hbmem 4 hp
    · intro hx
      let q : Q := ⟨x.2, hx.2⟩
      let t : ℝ := AddCircle.equivIco (4 * (2 : ℝ)) 0 (av8.symm q)
      have ht : t ∈ Ico (0 : ℝ) 8 := by
        have ht0 : t ∈ Ico (0 : ℝ) (4 * (2 : ℝ)) := by
          simpa only [zero_add] using
            (AddCircle.equivIco (4 * (2 : ℝ)) 0 (av8.symm q)).property
        norm_num at ht0
        exact ht0
      have htq : av8 ((t : ℝ) : C8) = q := by
        rw [AddCircle.coe_equivIco, av8.apply_symm_apply]
      have hbx : b (x.1, t) = x := by
        apply Prod.ext
        · rfl
        · exact congrArg Subtype.val htq
      by_cases ht4 : t ≤ 4
      · exact Or.inl ⟨(x.1, t), ⟨hx.1, ht.1, by simpa using ht4⟩, hbx⟩
      · exact Or.inr ⟨(x.1, t), ⟨hx.1, (lt_of_not_ge ht4).le,
          by linarith [ht.2]⟩, hbx⟩
  have akw : fF F (J ×ˢ Q) :=
    hcover ▸ bJZ (bhU 0) (bhU 4)
  refine ⟨e, ⟨F, akw, ?_⟩, heval, ?_⟩
  · intro x
    simp only [F, dif_pos x.property]
  · intro x hx
    apply Subtype.ext
    rw [heval]
    have ha : ((alpha (x : W).1 : ℝ) : C8) = 0 := by
      rcases hx with hx | hx
      · rw [hx, aec]
      · rw [hx, aeB]
    rw [ha, add_zero, av8.apply_symm_apply]
theorem abJ8
    {E : Type*} [Qa E] [Qb ℝ E]
    {T : Set E} (tau : (J ×ˢ Q) ≃ₜ T) (kB : tau.f8)
    (rho : C(J × Q, Q))
    (aec : ∀ u : Q, rho (⟨-1, by norm_num⟩, u) = u)
    (aeB : ∀ u : Q, rho (⟨1, by norm_num⟩, u) = u) :
    ∃ (m : ℤ) (marked : (J ×ˢ Q) ≃ₜ T) (f : ℝ → E) (ell : C(J, ℝ)),
      marked.f8 ∧ fF f J ∧ InjOn f J ∧
      (∀ s : J, f s = marked ⟨((s : ℝ), (av8 (0 : C8) : V2)),
        s.property, (av8 _).property⟩) ∧
      (∀ s : J, f s = tau ⟨((s : ℝ),
        (av8 ((-4 * (m : ℝ) * ((s : ℝ) + 1) : ℝ) : C8) : V2)),
          s.property, (av8 _).property⟩) ∧
      (∀ x : (J ×ˢ Q : Set W), (x : W).1 = -1 ∨ (x : W).1 = 1 → marked x = tau x) ∧
      f (-1) = tau ⟨(-1, (av8 (0 : C8) : V2)),
        by norm_num, (av8 _).property⟩ ∧
      f 1 = tau ⟨(1, (av8 (0 : C8) : V2)),
        by norm_num, (av8 _).property⟩ ∧
      ell ⟨-1, by norm_num⟩ = 0 ∧ ell ⟨1, by norm_num⟩ = 0 ∧
      ∀ s : J,
        rho (s, av8 ((-4 * (m : ℝ) * ((s : ℝ) + 1) : ℝ) : C8)) =
          av8 ((ell s : ℝ) : C8) := by
  obtain ⟨m, f, ell, hf, hfinj, aeh, hfm, hfp, iYU, help, hangle⟩ :=
    abNO tau kB rho aec aeB
  let alpha : ℝ →ᴬ[ℝ] ℝ := (-4 * (m : ℝ)) •
    (ContinuousAffineMap.id ℝ ℝ + ContinuousAffineMap.const ℝ ℝ 1)
  have ha (s : ℝ) : alpha s = -4 * (m : ℝ) * (s + 1) := rfl
  have ham : ((alpha (-1) : ℝ) : C8) = 0 := by simp [ha]
  have hap : ((alpha 1 : ℝ) : C8) = 0 := by
    apply (AddCircle.coe_eq_zero_iff (4 * (2 : ℝ))).mpr
    refine ⟨-m, ?_⟩
    rw [ha, zsmul_eq_mul, Int.cast_neg]
    ring
  obtain ⟨e, he, heval, hef⟩ := abNN alpha ham hap
  let marked := e.trans tau
  refine ⟨m, marked, f, ell, he.trans kB, hf, hfinj, ?_, aeh, ?_,
    hfm, hfp, iYU, help, hangle⟩
  · intro s
    rw [aeh s]
    change (tau _ : E) = (tau (e _): E)
    apply congrArg (fun x : (J ×ˢ Q : Set W) => (tau x : E))
    apply Subtype.ext
    rw [heval]
    simp only [av8.symm_apply_apply, zero_add, ha]
  · intro x hx
    change tau (e x) = tau x
    rw [hef x hx]
end PoincareMT.aY.afP
end
section
open Set Geometry
namespace PoincareMT.aY.afP
local notation "V" => ((ℝ × ℝ) × ℝ)
private theorem m6q :
    a57.dZY 0 1 ∪
      a57.dhJ (-1) 0 =
        frontier (alF.box 1) := by
  have hb := alF.ei1 (by norm_num : (0 : ℝ) < 1)
  have hfr := hb.aGR rfl
  rw [hfr]
  ext x
  change (((x.1 ∈ alF.bgk 1 ∧ x.2 ∈ Icc 0 1) ∨
      (x.1 ∈ alF.base 1 ∧ x.2 = 1)) ∨
    ((x.1 ∈ alF.bgk 1 ∧ x.2 ∈ Icc (-1) 0) ∨
      (x.1 ∈ alF.base 1 ∧ x.2 = -1))) ↔
    (x.1 ∈ alF.bgk 1 ∧ x.2 ∈ Icc (-1) 1) ∨
      (x.1 ∈ alF.base 1 ∧ x.2 ∈ ({-1, 1} : Set ℝ))
  constructor
  · rintro ((h | h) | (h | h))
    · exact Or.inl ⟨h.1, by linarith [h.2.1], h.2.2⟩
    · exact Or.inr ⟨h.1, Or.inr h.2⟩
    · exact Or.inl ⟨h.1, h.2.1, by linarith [h.2.2]⟩
    · exact Or.inr ⟨h.1, Or.inl h.2⟩
  · rintro (h | h)
    · rcases le_total 0 x.2 with hx | hx
      · exact Or.inl (Or.inl ⟨h.1, hx, h.2.2⟩)
      · exact Or.inr (Or.inl ⟨h.1, h.2.1, hx⟩)
    · rcases h.2 with hx | hx
      · exact Or.inr (Or.inr ⟨h.1, hx⟩)
      · exact Or.inl (Or.inr ⟨h.1, hx⟩)
private theorem rlB :
    a57.dZY 0 1 ∩
      a57.dhJ (-1) 0 =
        a57.bzh 0 := by
  ext x
  change (((x.1 ∈ alF.bgk 1 ∧ x.2 ∈ Icc 0 1) ∨
      (x.1 ∈ alF.base 1 ∧ x.2 = 1)) ∧
    ((x.1 ∈ alF.bgk 1 ∧ x.2 ∈ Icc (-1) 0) ∨
      (x.1 ∈ alF.base 1 ∧ x.2 = -1))) ↔
    x.1 ∈ alF.bgk 1 ∧ x.2 = 0
  constructor
  · rintro ⟨h | h, k | k⟩
    · exact ⟨h.1, le_antisymm k.2.2 h.2.1⟩
    · linarith [h.2.1, k.2]
    · linarith [h.2, k.2.2]
    · linarith [h.2, k.2]
  · rintro ⟨hx, ht⟩
    rw [ht]
    exact ⟨Or.inl ⟨hx, le_rfl, zero_le_one⟩,
      Or.inl ⟨hx, by norm_num, le_rfl⟩⟩
theorem abOf {E : Type*}
    [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    {C d₀ d₁ q : Set E}
    (h₀ : c8 (ℝ × ℝ) d₀ q)
    (h₁ : c8 (ℝ × ℝ) d₁ q)
    (hcover : d₀ ∪ d₁ = frontier C) (hinter : d₀ ∩ d₁ = q) :
    ∃ e : frontier C ≃ₜ frontier (alF.box 1),
      e.f8 ∧ ∀ x : frontier C,
        (x : E) ∈ q ↔ (e x : V) ∈ alF.rim 1 := by
  obtain ⟨e₁, he₁, gTt⟩ := h₁.buh
    (a57.m4U (by norm_num : (-1 : ℝ) < 0))
  obtain ⟨H, hH, _, hH₀, hH₁⟩ := h₀.dgR
    (a57.m4V (by norm_num : (0 : ℝ) < 1))
    hinter rlB e₁ he₁ gTt
  let e := (Homeomorph.setCongr hcover.symm).trans
    (H.trans (Homeomorph.setCongr m6q))
  refine ⟨e, hH.setCongr hcover m6q, ?_⟩
  intro x
  change (x : E) ∈ q ↔
    (H ⟨x, hcover.symm ▸ x.property⟩ : V) ∈ a57.bzh 0
  rw [← hinter, ← rlB, mem_inter_iff, mem_inter_iff,
    hH₀ ⟨x, hcover.symm ▸ x.property⟩, hH₁ ⟨x, hcover.symm ▸ x.property⟩]
private theorem abOg :
    convexJoin ℝ {(0 : V)} (alF.rim 1) =
      alF.disk 1 := by
  have hb := alF.b22 (by norm_num : (0 : ℝ) < 1)
  have hfr := hb.aGR rfl
  have hcv : Convex ℝ (alF.base 1) :=
    (convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)
  have hzero : (0 : ℝ × ℝ) ∈ interior (alF.base 1) := by
    have dTd : alF.base 1 = Metric.closedBall (0 : ℝ × ℝ) 1 := by
      ext x
      simp only [alF.base, mem_prod, mem_Icc, Metric.mem_closedBall,
        dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
    rw [dTd]
    exact Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (by norm_num))
  have hne : (frontier (alF.base 1)).Nonempty := by
    rw [hfr]
    exact ⟨(1, 0), by norm_num [alF.bgk]⟩
  have hcone := hb.isCompact.rlC hcv hzero hne
  rw [hfr] at hcone
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, t, ht, rfl⟩ := (aTU _ x).mp hx
    have hy' : y.1 ∈ alF.bgk 1 ∧ y.2 = 0 := hy
    refine ⟨?_, ?_⟩
    · rw [← hcone]
      exact (aTU _ _).mpr ⟨y.1, hy'.1, t, ht, rfl⟩
    · change t • y.2 = 0
      rw [hy'.2, smul_zero]
  · rintro ⟨hx, ht⟩
    change x.2 = 0 at ht
    have hx' : x.1 ∈ convexJoin ℝ {(0 : ℝ × ℝ)}
        (alF.bgk 1) := hcone.symm ▸ hx
    obtain ⟨y, hy, t, ht', hxy⟩ := (aTU _ _).mp hx'
    refine (aTU _ _).mpr ⟨(y, 0), ⟨hy, rfl⟩, t, ht', ?_⟩
    apply Prod.ext
    · exact hxy
    · simpa only [Prod.smul_snd, smul_zero] using ht
theorem m39 {E : Type*}
    [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3)
    {C S d₀ d₁ q : Set E} (hC : Qf C) (hcv : Convex ℝ C)
    (hzero : (0 : E) ∈ interior C)
    (h₀ : c8 (ℝ × ℝ) d₀ q)
    (h₁ : c8 (ℝ × ℝ) d₁ q)
    (hcover : d₀ ∪ d₁ = frontier C) (hinter : d₀ ∩ d₁ = q)
    (adi : S ∩ C = convexJoin ℝ {0} q) :
    ∃ H : Qc E V,
      H.source = interior C ∧ H.target = interior (alF.box 1) ∧
      k7 H H.source ∧
      k7 H.symm H.target ∧ H 0 = 0 ∧
      ∀ x ∈ H.source, x ∈ S ↔ (H x).2 = 0 := by
  obtain ⟨e, he, heq⟩ := abOf h₀ h₁ hcover hinter
  have agg := alF.ei1 (by norm_num : (0 : ℝ) < 1)
  have abOh : Convex ℝ (alF.box 1) := by
    rw [alF.bUT]
    exact convex_closedBall (0 : V) 1
  obtain ⟨g, G, hG, hGg, hg0, hrad⟩ := rkl
    he hC agg.isCompact hcv abOh hzero
    (alF.fxO (by norm_num : (0 : ℝ) < 1))
  have hq : q ⊆ frontier C := fun x hx => hcover ▸ Or.inl (h₀.1 hx)
  have caG : (fun x : frontier C => (e x : V)) ''
      ((Subtype.val : frontier C → E) ⁻¹' q) = alF.rim 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (heq x).mp hx
    · intro hy
      have rlD : y ∈ frontier (alF.box 1) := by
        rw [← m6q]
        exact Or.inl ((a57.m4V
          (by norm_num : (0 : ℝ) < 1)).1 hy)
      refine ⟨e.symm ⟨y, rlD⟩, ?_, ?_⟩
      · exact (heq _).mpr (by simpa only [e.apply_symm_apply] using hy)
      · exact congrArg Subtype.val (e.apply_symm_apply ⟨y, rlD⟩)
  have himage : g '' (S ∩ C) = alF.disk 1 := by
    rw [adi, rkm e g hrad hq,
      caG, abOg]
  obtain ⟨H, hHs, hHt, apQ, iY8, _, _, hHG, _⟩ :=
    hG.ftn (by simpa [Module.finrank_prod] using hdim)
  have hHg (x : E) (hx : x ∈ C) : H x = g x :=
    (hHG ⟨x, hx⟩).trans (hGg ⟨x, hx⟩)
  refine ⟨H, hHs, hHt, apQ, iY8, (hHg 0 (interior_subset hzero)).trans hg0, ?_⟩
  intro x hx
  have hxC : x ∈ C := interior_subset (hHs ▸ hx)
  have hHx : H x ∈ alF.box 1 :=
    interior_subset (hHt ▸ H.map_source hx)
  have adH : H x ∈ alF.disk 1 ↔ (H x).2 = 0 := by
    rw [← alF.abOi (by norm_num : (0 : ℝ) ≤ 1)]
    exact ⟨fun h => h.2, fun h => ⟨hHx, h⟩⟩
  rw [← adH]
  constructor
  · intro hxS
    rw [← himage, hHg x hxC]
    exact mem_image_of_mem g ⟨hxS, hxC⟩
  · intro hxs
    have hxs' : g x ∈ g '' (S ∩ C) := by
      rw [himage, ← hHg x hxC]
      exact hxs
    obtain ⟨y, hy, hyx⟩ := hxs'
    have hyx' : G ⟨y, hy.2⟩ = G ⟨x, hxC⟩ := by
      apply Subtype.ext
      simpa only [hGg] using hyx
    have m52 : y = x := congrArg Subtype.val (G.injective hyx')
    exact m52 ▸ hy.1
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => (ℝ × V2)
local notation "Q" => sphere (0 : V2) 1
local notation "J" => Icc (-1 : ℝ) 1
private noncomputable def edge (vertical : Bool) (c : ℝ) : ℝ →ᴬ[ℝ] V2 :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.toContinuousAffineEquiv.toContinuousAffineMap.comp
    (if vertical then (ContinuousAffineMap.const ℝ ℝ c).prod (ContinuousAffineMap.id ℝ ℝ)
     else (ContinuousAffineMap.id ℝ ℝ).prod (ContinuousAffineMap.const ℝ ℝ c))
private theorem bzX (vertical : Bool) (c : ℝ) :
    Function.Injective (edge vertical c) := by
  intro s t h
  cases vertical
  · exact congrFun h 0
  · exact congrFun h 1
private theorem dZ3 (x : Q) (i : Fin 2) : (x : V2) i ∈ J := by
  have h := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mp
    (mem_sphere_zero_iff_norm.mp x.property).le i
  exact abs_le.mp (by simpa only [Real.norm_eq_abs] using h)
private theorem abL0 (x : Q) :
    (x : V2) 0 = -1 ∨ (x : V2) 0 = 1 ∨ (x : V2) 1 = -1 ∨ (x : V2) 1 = 1 := by
  by_contra hx
  push Not at hx
  have cQ : ‖(x : V2)‖ < 1 := by
    rw [pi_norm_lt_iff (by norm_num)]
    intro i
    rw [Real.norm_eq_abs, abs_lt]
    have hb := dZ3 x i
    fin_cases i
    · exact ⟨lt_of_le_of_ne hb.1 (Ne.symm hx.1), lt_of_le_of_ne hb.2 hx.2.1⟩
    · exact ⟨lt_of_le_of_ne hb.1 (Ne.symm hx.2.2.1),
        lt_of_le_of_ne hb.2 hx.2.2.2⟩
  rw [mem_sphere_zero_iff_norm.mp x.property] at cQ
  exact (lt_irrefl (1 : ℝ)) cQ
private theorem kn3 (vertical : Bool) {c : ℝ}
    (hc : c = -1 ∨ c = 1) (s : J) : edge vertical c s ∈ Q := by
  have hs := abs_le.mpr s.property
  have hnorm : ‖edge vertical c s‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    cases vertical <;> fin_cases i
    · simpa [edge, Real.norm_eq_abs] using hs
    · rcases hc with rfl | rfl <;> norm_num [edge]
    · rcases hc with rfl | rfl <;> norm_num [edge]
    · simpa [edge, Real.norm_eq_abs] using hs
  apply mem_sphere_zero_iff_norm.mpr
  apply le_antisymm hnorm
  cases vertical
  · have h := norm_le_pi_norm (edge false c (s : ℝ)) 1
    rcases hc with rfl | rfl <;> simpa [edge] using h
  · have h := norm_le_pi_norm (edge true c (s : ℝ)) 0
    rcases hc with rfl | rfl <;> simpa [edge] using h
theorem abL1
    (u0 : Q) (f : ℝ → V) (hf : fF f J) (hinj : InjOn f J)
    (c2O : f (-1) = (-1, (3 / 2 : ℝ) • (u0 : V2)))
    (dfP : f 1 = (1, (3 / 2 : ℝ) • (u0 : V2)))
    (aec : ∀ s ∈ J, (f s).1 = -1 → s = -1)
    (aeB : ∀ s ∈ J, (f s).1 = 1 → s = 1)
    (o9 : ∀ s ∈ J, ‖(f s).2‖ < 2)
    (e4y : C(J, ℝ))
    (abL2 : e4y ⟨-1, by norm_num⟩ = 0)
    (abL3 : e4y ⟨1, by norm_num⟩ = 0) :
    ∃ (S : Set V) (gamma : Q ≃ₜ S) (ell : C(Q, ℝ)),
      gamma.f8 ∧
      (∀ x : Q, (x : V2) 1 = -1 → (gamma x : V) = f ((x : V2) 0)) ∧
      (∀ x : Q, (x : V2) 1 ≠ -1 →
        (gamma x : V) = ((x : V2) 0, ((1 / 4 : ℝ) * ((x : V2) 1 + 7)) • (u0 : V2))) ∧
      (∀ (x : Q) (s : J), (s : ℝ) = (x : V2) 0 →
        (x : V2) 1 = -1 → ell x = e4y s) ∧
      ∀ x : Q, (x : V2) 1 ≠ -1 → ell x = 0 := by
  classical
  let B : Set V2 := edge false (-1) '' J
  let R : Set V2 := (edge true 1 '' J ∪ edge false 1 '' J) ∪ edge true (-1) '' J
  have hBR : B ∪ R = Q := by
    ext x
    constructor
    · rintro (hx | ((hx | hx) | hx)) <;> obtain ⟨s, hs, rfl⟩ := hx
      · exact kn3 false (Or.inl rfl) ⟨s, hs⟩
      · exact kn3 true (Or.inr rfl) ⟨s, hs⟩
      · exact kn3 false (Or.inr rfl) ⟨s, hs⟩
      · exact kn3 true (Or.inl rfl) ⟨s, hs⟩
    · intro hx
      rcases abL0 ⟨x, hx⟩ with hm | hp | hm | hp
      · right; right
        refine ⟨x 1, dZ3 ⟨x, hx⟩ 1, ?_⟩
        ext i
        fin_cases i
        · exact hm.symm
        · rfl
      · right; left; left
        refine ⟨x 1, dZ3 ⟨x, hx⟩ 1, ?_⟩
        ext i
        fin_cases i
        · exact hp.symm
        · rfl
      · left
        refine ⟨x 0, dZ3 ⟨x, hx⟩ 0, ?_⟩
        ext i
        fin_cases i
        · rfl
        · exact hm.symm
      · right; left; right
        refine ⟨x 0, dZ3 ⟨x, hx⟩ 0, ?_⟩
        ext i
        fin_cases i
        · rfl
        · exact hp.symm
  have hB (x : Q) : (x : V2) ∈ B ↔ (x : V2) 1 = -1 := by
    constructor
    · rintro ⟨s, _, hs⟩
      exact (congrFun hs 1).symm
    · intro hx
      refine ⟨(x : V2) 0, dZ3 x 0, ?_⟩
      ext i; fin_cases i <;> simp [edge, hx]
  have rkL (s : J) : edge false (-1) s ∈ R ↔ (s : ℝ) = -1 ∨ (s : ℝ) = 1 := by
    constructor
    · rintro ((⟨t, _, ht⟩ | ⟨t, _, ht⟩) | ⟨t, _, ht⟩)
      · exact Or.inr (congrFun ht 0).symm
      · have h := congrFun ht 1
        change (1 : ℝ) = -1 at h
        norm_num at h
      · exact Or.inl (congrFun ht 0).symm
    · rintro (hs | hs)
      · right
        refine ⟨-1, by norm_num, ?_⟩
        ext i; fin_cases i <;> simp [edge, hs]
      · left; left
        refine ⟨-1, by norm_num, ?_⟩
        ext i; fin_cases i <;> simp [edge, hs]
  let p0 : V2 →ᴬ[ℝ] ℝ := (ContinuousLinearMap.proj 0 : V2 →L[ℝ] ℝ).toContinuousAffineMap
  let p1 : V2 →ᴬ[ℝ] ℝ := (ContinuousLinearMap.proj 1 : V2 →L[ℝ] ℝ).toContinuousAffineMap
  let radial : V2 →ᴬ[ℝ] ℝ := (1 / 4 : ℝ) •
    (p1 + ContinuousAffineMap.const ℝ V2 7)
  let out : V2 →ᴬ[ℝ] V := p0.prod
    (((ContinuousLinearMap.id ℝ ℝ).smulRight (u0 : V2)).toContinuousAffineMap.comp radial)
  have hout (x : V2) : out x = (x 0, ((1 / 4 : ℝ) * (x 1 + 7)) • (u0 : V2)) := rfl
  have hu0 : ‖(u0 : V2)‖ = 1 := mem_sphere_zero_iff_norm.mp u0.property
  have abL4 : (u0 : V2) ≠ 0 := by intro h; rw [h, norm_zero] at hu0; norm_num at hu0
  have m5P : Function.Injective out := by
    intro x y h
    have h0 : x 0 = y 0 := congrArg Prod.fst h
    have h1 := smul_left_injective ℝ abL4 (congrArg Prod.snd h)
    change (1 / 4 : ℝ) * (x 1 + 7) = (1 / 4 : ℝ) * (y 1 + 7) at h1
    ext i
    fin_cases i
    · exact h0
    · change x 1 = y 1
      linarith
  have aij (s : J) (hs : (s : ℝ) = -1 ∨ (s : ℝ) = 1) :
      f s = out (edge false (-1) s) := by
    rcases hs with hs | hs
    · rw [hs, c2O, hout]
      change (-1, (3 / 2 : ℝ) • (u0 : V2)) =
        (-1, ((1 / 4 : ℝ) * (-1 + 7)) • (u0 : V2))
      norm_num
    · rw [hs, dfP, hout]
      change (1, (3 / 2 : ℝ) • (u0 : V2)) =
        (1, ((1 / 4 : ℝ) * (-1 + 7)) • (u0 : V2))
      norm_num
  have kS (s : J) (hs : f s ∈ out '' R) : (s : ℝ) = -1 ∨ (s : ℝ) = 1 := by
    obtain ⟨y, ((hy | hy) | hy), hys⟩ := hs
    · obtain ⟨t, ht, rfl⟩ := hy
      exact Or.inr (aeB s s.property (congrArg Prod.fst hys).symm)
    · obtain ⟨t, ht, rfl⟩ := hy
      have hnorm : ‖(f s).2‖ = 2 := by
        rw [← hys, hout]
        change ‖((1 / 4 : ℝ) * (1 + 7)) • (u0 : V2)‖ = 2
        norm_num [norm_smul, hu0]
      exact False.elim (by have h := o9 s s.property; linarith)
    · obtain ⟨t, ht, rfl⟩ := hy
      exact Or.inl (aec s s.property (congrArg Prod.fst hys).symm)
  let G : V2 → V := fun x => if x 1 = -1 then f (x 0) else out x
  have eeH (x : V2) (hx : x ∈ B) : G x = f (x 0) := by
    obtain ⟨s, hs, rfl⟩ := hx
    exact if_pos rfl
  have eDC (x : V2) (hx : x ∈ R) : G x = out x := by
    by_cases hb : x 1 = -1
    · have hxq : x ∈ Q := hBR ▸ Or.inr hx
      let s : J := ⟨x 0, dZ3 ⟨x, hxq⟩ 0⟩
      have hxe : edge false (-1) s = x := by ext i; fin_cases i <;> simp [edge, s, hb]
      have hs : (s : ℝ) = -1 ∨ (s : ℝ) = 1 := (rkL s).mp (hxe.symm ▸ hx)
      change (if x 1 = -1 then f (x 0) else out x) = out x
      rw [if_pos hb]
      exact (aij s hs).trans (congrArg out hxe)
    · exact if_neg hb
  have kn4 (vertical : Bool) (c : ℝ) (a : V2 →ᴬ[ℝ] V) :
      fF a (edge vertical c '' J) := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKS, _⟩, _⟩, _⟩ :=
      bNe (by norm_num : (-1 : ℝ) < 1)
        (edge vertical c) (bzX vertical c).injOn
    exact ⟨K, hK, hKS, K.wY a⟩
  have hGB : fF G B := by
    obtain ⟨K, hK, hKB, _⟩ := kn4 false (-1) out
    have hp0 : fF p0 B :=
      ⟨K, hK, hKB, K.wY p0⟩
    have hfcomp := hf.comp hp0 (by rintro x ⟨s, hs, rfl⟩; exact hs)
    exact hfcomp.congr (fun x hx => (eeH x hx).symm)
  have iVi : fF out R :=
    bJZ
      (bJZ (kn4 true 1 out) (kn4 false 1 out))
      (kn4 true (-1) out)
  have hGR : fF G R := iVi.congr (fun x hx => (eDC x hx).symm)
  have hG : fF G Q := hBR ▸ bJZ hGB hGR
  have bqU : InjOn G Q := by
    intro x hx y hy hxy
    by_cases hxb : x 1 = -1 <;> by_cases hyb : y 1 = -1
    · have hfst := hinj (dZ3 ⟨x, hx⟩ 0) (dZ3 ⟨y, hy⟩ 0)
        (by simpa only [G, if_pos hxb, if_pos hyb] using hxy)
      ext i; fin_cases i
      · exact hfst
      · exact hxb.trans hyb.symm
    · have hyR : y ∈ R := (hBR.symm ▸ hy).resolve_left
        (fun hb => hyb ((hB ⟨y, hy⟩).mp hb))
      let s : J := ⟨x 0, dZ3 ⟨x, hx⟩ 0⟩
      have bpa : f s = out y := by simpa only [G, if_pos hxb, if_neg hyb] using hxy
      have hc := aij s (kS s ⟨y, hyR, bpa.symm⟩)
      have hxe : edge false (-1) s = x := by ext i; fin_cases i <;> simp [edge, s, hxb]
      exact m5P ((congrArg out hxe).symm.trans (hc.symm.trans bpa))
    · have hxR : x ∈ R := (hBR.symm ▸ hx).resolve_left
        (fun hb => hxb ((hB ⟨x, hx⟩).mp hb))
      let s : J := ⟨y 0, dZ3 ⟨y, hy⟩ 0⟩
      have bpa : f s = out x := by simpa only [G, if_neg hxb, if_pos hyb] using hxy.symm
      have hc := aij s (kS s ⟨x, hxR, bpa.symm⟩)
      have hye : edge false (-1) s = y := by ext i; fin_cases i <;> simp [edge, s, hyb]
      exact (m5P ((congrArg out hye).symm.trans (hc.symm.trans bpa))).symm
    · apply m5P
      simpa only [G, if_neg hxb, if_neg hyb] using hxy
  obtain ⟨gamma, kN, kn5⟩ := hG.akI bqU
  let BQ : Set Q := Subtype.val ⁻¹' B
  let RQ : Set Q := Subtype.val ⁻¹' R
  let pr : C(Q, J) := ⟨fun x => ⟨(x : V2) 0, dZ3 x 0⟩,
    ((continuous_apply 0).comp continuous_subtype_val).subtype_mk _⟩
  let low : C(BQ, ℝ) := e4y.comp (pr.comp ⟨Subtype.val, continuous_subtype_val⟩)
  let high : C(RQ, ℝ) := ⟨fun _ => 0, continuous_const⟩
  have hcover : BQ ∪ RQ = univ := by
    ext x
    exact iff_true_intro (hBR.symm.subset x.property)
  obtain ⟨ell, dGa, abL5⟩ := e1k BQ RQ
    (hGB.isCompact.isClosed.preimage continuous_subtype_val)
    (hGR.isCompact.isClosed.preimage continuous_subtype_val) hcover low high (by
      intro x hxB hxR
      obtain ⟨s, hs, hse⟩ := hxB
      have hsend := (rkL ⟨s, hs⟩).mp (hse.symm ▸ hxR)
      have hp : pr x = ⟨s, hs⟩ := Subtype.ext (congrFun hse 0).symm
      change e4y (pr x) = 0
      rw [hp]
      rcases hsend with hs' | hs'
      · have he : (⟨s, hs⟩ : J) = ⟨-1, by norm_num⟩ := Subtype.ext hs'
        rw [he, abL2]
      · have he : (⟨s, hs⟩ : J) = ⟨1, by norm_num⟩ := Subtype.ext hs'
        rw [he, abL3])
  refine ⟨G '' Q, gamma, ell, kN, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [kn5]
    exact if_pos hx
  · intro x hx
    rw [kn5]
    exact if_neg hx
  · intro x s hs hx
    have hxB : x ∈ BQ := (hB x).mpr hx
    rw [dGa ⟨x, hxB⟩]
    change e4y (pr x) = e4y s
    congr 1
    exact Subtype.ext hs.symm
  · intro x hx
    have hxR : x ∈ RQ := (hBR.symm.subset x.property).resolve_left
      (fun hb => hx ((hB x).mp hb))
    exact abL5 ⟨x, hxR⟩
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "I" => Icc (-(1 / 4 : ℝ)) (1 / 4)
theorem rk8 {w : ℝ} (hw : 0 < w) :
    c8 (ℝ × ℝ)
      ((D2 ×ˢ {(0 : ℝ)}) ∪ (Q2 ×ˢ Icc 0 w)) (Q2 ×ˢ {w}) ∧
      fF (id : V2 × ℝ → V2 × ℝ) (Q2 ×ˢ Icc 0 w) ∧
      c8 (ℝ × ℝ) (D2 ×ˢ {w}) (Q2 ×ˢ {w}) := by
  let cL := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  let c := cL.toContinuousAffineEquiv
  let a := (cL.prodCongr
    (ContinuousLinearEquiv.refl ℝ ℝ)).toContinuousAffineEquiv
  have b7N : c '' alF.base 1 = D2 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      fin_cases i
      · change ‖y.1‖ ≤ 1
        rw [Real.norm_eq_abs]
        exact abs_le.mpr hy.1
      · change ‖y.2‖ ≤ 1
        rw [Real.norm_eq_abs]
        exact abs_le.mpr hy.2
    · intro hx
      refine ⟨c.symm x, ?_, c.apply_symm_apply x⟩
      have hn := (pi_norm_le_iff_of_nonneg zero_le_one).mp
        (mem_closedBall_zero_iff.mp hx)
      change x 0 ∈ Icc (-1 : ℝ) 1 ∧ x 1 ∈ Icc (-1 : ℝ) 1
      exact ⟨abs_le.mp (by simpa only [Real.norm_eq_abs] using hn 0),
        abs_le.mp (by simpa only [Real.norm_eq_abs] using hn 1)⟩
  have bJs : c '' alF.bgk 1 = Q2 := by
    rw [← (alF.b22 zero_lt_one).aGR rfl]
    calc
      c '' frontier (alF.base 1) =
          frontier (c '' alF.base 1) := c.toHomeomorph.image_frontier _
      _ = Q2 := by rw [b7N, frontier_closedBall _ one_ne_zero]
  have iZc (S : Set (ℝ × ℝ)) (T : Set ℝ) : a '' (S ×ˢ T) = (c '' S) ×ˢ T := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨mem_image_of_mem c hy.1, hy.2⟩
    · rintro ⟨⟨y, hy, he⟩, ht⟩
      exact ⟨(y, x.2), ⟨hy, ht⟩, Prod.ext he rfl⟩
  have hsource : a '' a57.dhJ 0 w =
      (D2 ×ˢ {(0 : ℝ)}) ∪ (Q2 ×ˢ Icc 0 w) := by
    rw [a57.dhJ, a57.rE,
      a57.aA7, image_union, iZc, iZc,
      bJs, b7N, union_comm]
  have lW : a '' a57.bzh w = Q2 ×ˢ {w} := by
    rw [a57.bzh, iZc, bJs]
  have hball := (a57.m4U hw).affine_image
    a.toContinuousAffineMap a.injective.injOn
  have kH := (a57.rjH hw).b72
    a.symm
  have bCC := kH.postcomp a.toContinuousAffineMap
  have abN0 : a '' a57.rE 0 w = Q2 ×ˢ Icc 0 w := by
    rw [a57.rE, iZc, bJs]
  have abN1 : a '' a57.aA7 w = D2 ×ˢ {w} := by
    rw [a57.aA7, iZc, b7N]
  refine ⟨?_, ?_, ?_⟩
  · change c8 (ℝ × ℝ) (a '' a57.dhJ 0 w)
      (a '' a57.bzh w) at hball
    rwa [hsource, lW] at hball
  · change fF (fun x => a (a.symm x))
      (a '' a57.rE 0 w) at bCC
    rw [abN0] at bCC
    exact bCC.congr (fun x _ => a.apply_symm_apply x)
  · have h := (a57.e13 w).affine_image
      a.toContinuousAffineMap a.injective.injOn
    change c8 (ℝ × ℝ) (a '' a57.aA7 w)
      (a '' a57.bzh w) at h
    rwa [abN1, lW] at h
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem abMX {R D : Set E} {b : D2 ≃ₜ D}
    (P : bRe R b) (hb : b.f8)
    (F : (V2 × ℝ) → E) (hF : fF F (Q2 ×ˢ I))
    (awv : InjOn F (Q2 ×ˢ I))
    (bDQ : MapsTo F (Q2 ×ˢ I) (frontier R))
    (hcenter : ∀ x ∈ Q2, F (x, 0) = P.map (x, 0))
    {w : ℝ} (hw : 0 < w) (biW : w ≤ 1 / 4)
    (sW : MapsTo F (Q2 ×ˢ Icc (-w) w)
      (P.map '' (D2 ×ˢ Ioo (-1 : ℝ) 1))) :
    ∃ H : (((D2 ×ˢ {(0 : ℝ)}) ∪ (Q2 ×ˢ Icc 0 w)) : Set (V2 × ℝ)) ≃ₜ
        (D ∪ F '' (Q2 ×ˢ Icc 0 w) : Set E), H.f8 ∧
      (∀ (x : D2) (hx : ((x : V2), (0 : ℝ)) ∈
          (D2 ×ˢ {(0 : ℝ)}) ∪ (Q2 ×ˢ Icc 0 w)),
        (H ⟨((x : V2), 0), hx⟩ : E) = b x) ∧
      (∀ (p : V2 × ℝ) (hp : p ∈ Q2 ×ˢ Icc 0 w),
        (H ⟨p, Or.inr hp⟩ : E) = F p) ∧
      (∀ x : ((D2 ×ˢ {(0 : ℝ)}) ∪ (Q2 ×ˢ Icc 0 w) : Set (V2 × ℝ)),
        (x : V2 × ℝ) ∈ Q2 ×ˢ {w} ↔ (H x : E) ∈ F '' (Q2 ×ˢ {w})) ∧
      c8 (ℝ × ℝ) (D ∪ F '' (Q2 ×ˢ Icc 0 w))
        (F '' (Q2 ×ˢ {w})) := by
  classical
  let base : Set (V2 × ℝ) := D2 ×ˢ {(0 : ℝ)}
  let side : Set (V2 × ℝ) := Q2 ×ˢ Icc 0 w
  let rim : Set (V2 × ℝ) := Q2 ×ˢ {w}
  let G := D ∪ F '' side
  obtain ⟨hsource, abN2, _⟩ := rk8 hw
  obtain ⟨j, _, hjP, _, jU, _, _⟩ :=
    knU P F awv bDQ hcenter biW sW
  have koh : side ⊆ Q2 ×ˢ I := fun p hp =>
    ⟨hp.1, by constructor <;> linarith [hp.2.1, hp.2.2]⟩
  have abN3 : side ⊆ Q2 ×ˢ Icc (-w) w := fun p hp =>
    ⟨hp.1, by constructor <;> linarith [hp.2.1, hp.2.2]⟩
  have abN4 (x : D2) : j (b x) = ((x : V2), (0 : ℝ)) := by
    rw [← P.central x]
    exact hjP _ ⟨x.property, by norm_num⟩
  have kS (x : D2) : (b x : E) ∈ F '' side ↔ (x : V2) ∈ Q2 := by
    constructor
    · rintro ⟨p, hp, hpv⟩
      have h := (jU p (abN3 hp)).1
      rw [hpv, abN4] at h
      exact h
    · intro hx
      refine ⟨((x : V2), 0), ⟨hx, le_rfl, hw.le⟩, ?_⟩
      exact (hcenter x hx).trans (P.central x)
  obtain ⟨u, hu, huv⟩ := hb
  let f : (V2 × ℝ) → E := fun p => if p.2 = 0 then u p.1 else F p
  have bo8 (p : V2 × ℝ) (hp : p ∈ base) : f p = b ⟨p.1, hp.1⟩ := by
    have ht : p.2 = 0 := hp.2
    rw [show f p = u p.1 by exact if_pos ht]
    exact (huv ⟨p.1, hp.1⟩).symm
  have bKu (p : V2 × ℝ) (hp : p ∈ side) : f p = F p := by
    by_cases ht : p.2 = 0
    · change (if p.2 = 0 then u p.1 else F p) = F p
      rw [if_pos ht]
      have he : p = (p.1, (0 : ℝ)) := Prod.ext rfl ht
      rw [he, hcenter p.1 hp.1, P.central ⟨p.1, sphere_subset_closedBall hp.1⟩]
      exact (huv ⟨p.1, sphere_subset_closedBall hp.1⟩).symm
    · exact if_neg ht
  have fxx := (arl (ι := Fin 2)).prod_singleton (0 : ℝ)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKb, _⟩, _⟩, _⟩ := fxx
  have hfst : fF (Prod.fst : V2 × ℝ → V2) base :=
    ⟨K, hK, hKb, K.wY
      (ContinuousLinearMap.fst ℝ V2 ℝ).toContinuousAffineMap⟩
  have abN5 : fF f base :=
    (hu.comp hfst (fun _ hp => hp.1)).congr (fun p hp => by
      rw [bo8 p hp]
      exact (huv ⟨p.1, hp.1⟩).symm)
  obtain ⟨J, hJ, hJs, _⟩ := abN2
  have abN6 : fF f side := by
    have h := hF.restrict J hJ (hJs.subset.trans koh)
    rw [hJs] at h
    exact h.congr (fun p hp => (bKu p hp).symm)
  have asx : fF f (base ∪ side) :=
    bJZ abN5 abN6
  have mD (p q : V2 × ℝ) (hp : p ∈ base) (hq : q ∈ side)
      (he : f p = f q) : p = q := by
    have hpq : p.1 ∈ Q2 := (kS ⟨p.1, hp.1⟩).mp
      ⟨q, hq, (bKu q hq).symm.trans (he.symm.trans (bo8 p hp))⟩
    have eOa : p ∈ Q2 ×ˢ I := ⟨hpq, by
      have ht : p.2 = 0 := hp.2
      rw [ht]
      norm_num⟩
    have c5S : p ∈ side := ⟨hpq, by
      have ht : p.2 = 0 := hp.2
      rw [ht]
      exact ⟨le_rfl, hw.le⟩⟩
    exact awv eOa (koh hq)
      ((bKu p c5S).symm.trans (he.trans (bKu q hq)))
  have hfi : InjOn f (base ∪ side) := by
    intro p hp q hq he
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · have he' := b.injective (Subtype.ext
        ((bo8 p hp).symm.trans (he.trans (bo8 q hq))))
      exact Prod.ext (congrArg Subtype.val he') (hp.2.trans hq.2.symm)
    · exact mD p q hp hq he
    · exact (mD q p hq hp he.symm).symm
    · exact awv (koh hp) (koh hq)
        ((bKu p hp).symm.trans (he.trans (bKu q hq)))
  have himage : f '' (base ∪ side) = G := by
    ext y
    constructor
    · rintro ⟨p, hp | hp, rfl⟩
      · rw [bo8 p hp]
        exact Or.inl (b ⟨p.1, hp.1⟩).property
      · exact Or.inr ⟨p, hp, (bKu p hp).symm⟩
    · rintro (hy | ⟨p, hp, rfl⟩)
      · let x := b.symm ⟨y, hy⟩
        have brx : ((x : V2), (0 : ℝ)) ∈ base := ⟨x.property, rfl⟩
        refine ⟨((x : V2), 0), Or.inl brx, ?_⟩
        rw [bo8 ((x : V2), (0 : ℝ)) brx]
        exact congrArg Subtype.val (b.apply_symm_apply ⟨y, hy⟩)
      · exact ⟨p, Or.inr hp, bKu p hp⟩
  have cVC : rim ⊆ side := fun p hp => ⟨hp.1, by
    have ht : p.2 = w := hp.2
    rw [ht]
    exact ⟨hw.le, le_rfl⟩⟩
  have eCM : f '' rim = F '' rim := image_congr (fun p hp => bKu p (cVC hp))
  obtain ⟨H0, _, hH0v⟩ := asx.akI hfi
  let H := H0.trans (Homeomorph.setCongr himage)
  have hHv (x : (base ∪ side : Set (V2 × ℝ))) : (H x : E) = f x := hH0v x
  have hH : H.f8 := ⟨f, asx, hHv⟩
  have abN8 : rim ⊆ base ∪ side := cVC.trans subset_union_right
  refine ⟨H, hH, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (hHv ⟨((x : V2), 0), hx⟩).trans
      (bo8 ((x : V2), (0 : ℝ)) (show ((x : V2), (0 : ℝ)) ∈ base from ⟨x.property, rfl⟩))
  · intro p hp
    exact (hHv ⟨p, Or.inr hp⟩).trans (bKu p hp)
  · intro x
    rw [hHv, ← eCM]
    constructor
    · exact mem_image_of_mem f
    · rintro ⟨y, hy, hyx⟩
      exact hfi (abN8 hy) x.property hyx ▸ hy
  · have h := hsource.image asx hfi
    rwa [himage, eCM] at h
end PoincareMT.aY.afP
end
section
open Set Geometry alF cwG
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem abPj
    {F S : Set E} {T : Set ((ℝ × ℝ) × ℝ)}
    (a08 disk : Bool × Bool → Set E) (p : Bool → E)
    (ψ : Bool → (ℝ × ℝ) → E) (r : Bool → ℝ) (hr : ∀ j, 0 < r j)
    (L : Bool → E ≃L[ℝ] ((ℝ × ℝ) × ℝ)) (A : E →ₗ[ℝ] ℝ)
    (hp : p false ≠ p true) (hLp : L false (p false) ≠ L true (p true))
    (aPM : ∀ i, c8 ℝ (a08 i) {p false, p true})
    (cxh : Pairwise (fun i j => a08 i ∩ a08 j = {p false, p true}))
    (aSZ : ∀ i, c8 (ℝ × ℝ) (disk i)
      (a08 (false, i.2) ∪ a08 (true, i.1)))
    (kS : ∀ i, disk i ∩ (⋃ k, a08 k) =
      a08 (false, i.2) ∪ a08 (true, i.1))
    (hpair : Pairwise (fun i j => disk i ∩ disk j ⊆ ⋃ k, a08 k))
    (oL : (⋃ i, disk i) = F)
    (ace : ∀ i : Bool, a08 (true, i) =
      (F ∩ S) ∩ {x | if i then A x ≤ 0 else 0 ≤ A x})
    (iZe : ∀ i : Bool, disk (i, false) ∪ disk (i, true) =
      F ∩ {x | bc6.bHh i (A x)})
    (m6D : ∀ i, c8 ℝ (bc6.arc T i)
      {L false (p false), L true (p true)})
    (m6E : Pairwise (fun i j =>
      bc6.arc T i ∩ bc6.arc T j =
        {L false (p false), L true (p true)}))
    (kop : ∀ i, c8 (ℝ × ℝ) (bc6.region T i)
      (bc6.arc T (false, i.2) ∪ bc6.arc T (true, i.1)))
    (ju : ∀ j (x : ℝ × ℝ), A (ψ j x) = x.1)
    (axH : ∀ (i : Bool × Bool) (j : Bool),
      cjn (ψ j) F S (⋃ k, a08 k) (p j) (p (!j)) A
        (if i.1 then -r j else r j) (if i.2 then -r j else r j))
    (bGD : ∀ (i : Bool × Bool) (j : Bool),
      m6F (ψ j) (L j) T (p j)
        (if i.1 then -r j else r j) (if i.2 then -r j else r j) i)
    (aJ1 : ∀ (i j : Bool),
      ψ j '' ({0} ×ˢ uIcc 0 (if i then -r j else r j)) ⊆ a08 (false, i))
    (hdis : Disjoint (ψ false '' base (r false)) (ψ true '' base (r true)))
    (bc2 : Disjoint (L false '' (ψ false '' base (r false)))
      (L true '' (ψ true '' base (r true)))) :
    ∃ H : F ≃ₜ T, H.f8 ∧
      (∀ i j (x : F), (x : E) ∈ ψ j '' c5P (r j) i →
        (H x : (ℝ × ℝ) × ℝ) = L j x) ∧
      (∀ i (x : F), (x : E) ∈ disk i ↔
        (H x : (ℝ × ℝ) × ℝ) ∈ bc6.region T i) ∧
      (∀ i (x : F), (x : E) ∈ a08 i ↔
        (H x : (ℝ × ℝ) × ℝ) ∈ bc6.arc T i) ∧
      (∀ x : F, 0 ≤ A x ↔ 0 ≤ (H x : (ℝ × ℝ) × ℝ).1.1) ∧
      (∀ x : F, A x ≤ 0 ↔ (H x : (ℝ × ℝ) × ℝ).1.1 ≤ 0) ∧
      ∀ x : F, (x : E) ∈ S ↔ (H x : (ℝ × ℝ) × ℝ).2 = 0 := by
  classical
  let a : Bool → (ℝ × ℝ) × ℝ := fun j => L j (p j)
  let ends : (Bool × Bool) → Bool → Set E := fun i j =>
    ψ j '' dZ6 i.1 (if i.2 then -r j else r j)
  let tip : (Bool × Bool) → Bool → E := fun i j => ψ j
    (if i.1 then (if i.2 then -r j else r j, 0)
      else (0, if i.2 then -r j else r j))
  have hsign (i j : Bool) :
      if i then (if i then -r j else r j) ≤ 0 else 0 ≤ (if i then -r j else r j) := by
    cases i
    · exact (hr j).le
    · exact neg_nonpos.mpr (hr j).le
  have abPk (i : Bool × Bool) (j : Bool) :
      c8 ℝ (ends i j) {p j, tip i j} := by
    rcases i with ⟨k, b⟩
    cases k
    · exact (axH (false, b) j).vertical
    · exact (axH (b, false) j).horizontal
  have abPl (i : Bool × Bool) (j : Bool) : ends i j ⊆ a08 i := by
    rcases i with ⟨k, b⟩
    cases k
    · exact aJ1 b j
    · exact (axH (b, false) j).abPm
        a08 ace (ju j) b (hsign b j)
  have abPn (i : Bool × Bool) (j : Bool) :
      L j '' ends i j ⊆ bc6.arc T i := by
    rcases i with ⟨k, b⟩
    cases k
    · exact (bGD (false, b) j).rl3
    · exact (bGD (b, false) j).rl4
  have abPo (i : Bool × Bool) (j : Bool) : p j ≠ tip i j := by
    rcases i with ⟨k, b⟩
    cases k
    · intro heq
      exact (axH (false, b) j).iZf.2 (Or.inl heq.symm)
    · intro heq
      exact (axH (b, false) j).koq.2 (Or.inl heq.symm)
  have kor (i : Bool × Bool) (j : Bool) : ends i j ⊆ ψ j '' base (r j) := by
    apply image_mono
    apply m6G i.1 (hr j).le
    cases i.2 <;> simp [abs_of_pos (hr j)]
  have abPp (i : Bool × Bool) : Disjoint (ends i false) (ends i true) :=
    hdis.mono (kor i false) (kor i true)
  have abPq (i : Bool × Bool) :
      Disjoint (L false '' ends i false) (L true '' ends i true) :=
    bc2.mono (image_mono (kor i false)) (image_mono (kor i true))
  obtain ⟨G, hG, cDx, m6H, _, _, _⟩ :=
    abPr a08 (bc6.arc T)
      ends p a tip L aPM m6D cxh m6E abPk abPl
      abPn hp hLp abPo abPp abPq (fun _ => rfl)
  let d : (Bool × Bool) → Bool → Set E := fun i j => ψ j '' c5P (r j) i
  let u : (Bool × Bool) → Bool → Set E := fun i j =>
    ψ j '' aZg 0 (if i.1 then -r j else r j) 0 (if i.2 then -r j else r j)
  let w : (Bool × Bool) → Bool → Set E := fun i j =>
    ψ j '' aZg (if i.1 then -r j else r j) 0 (if i.2 then -r j else r j) 0
  let b : (Bool × Bool) → Bool → E := fun i j => ψ j (0, if i.2 then -r j else r j)
  let c : (Bool × Bool) → Bool → E := fun i j => ψ j (if i.1 then -r j else r j, 0)
  have abPs (j : Bool) : Pairwise (fun k l =>
      a08 k ∩ a08 l = {p j, p (!j)}) := by
    intro k l hkl
    rw [cxh hkl]
    cases j
    · rfl
    · exact pair_comm _ _
  have abPt (i : Bool × Bool) (j : Bool) : d i j ⊆ disk i := by
    apply ((axH i j).abPu a08 disk (abPs j) aSZ
      oL.symm.subset rfl hpair kS ace
      (ju j (if i.1 then -r j else r j, 0)) i (hsign i.1 j) ?_).1
    exact aJ1 i.2 j
      ⟨(0, if i.2 then -r j else r j), ⟨rfl, right_mem_uIcc⟩, rfl⟩
  have kos (i : Bool × Bool) (j : Bool) : d i j ⊆ ψ j '' base (r j) := by
    apply image_mono
    rw [m6I (hr j).le]
    exact subset_iUnion (c5P (r j)) i
  have abPv (i : Bool × Bool) : Disjoint (d i false) (d i true) :=
    hdis.mono (kos i false) (kos i true)
  have abPw (i : Bool × Bool) :
      Disjoint (L false '' d i false) (L true '' d i true) :=
    bc2.mono (image_mono (kos i false)) (image_mono (kos i true))
  have rl5 : (⋃ k, a08 k) ⊆ ⋃ i, disk i := by
    intro x hx
    obtain ⟨⟨k, l⟩, hxl⟩ := mem_iUnion.mp hx
    cases k
    · exact mem_iUnion.mpr ⟨(false, l), (aSZ (false, l)).1 (Or.inl hxl)⟩
    · exact mem_iUnion.mpr ⟨(l, false), (aSZ (l, false)).1 (Or.inr hxl)⟩
  obtain ⟨abPx, bTd, bdn⟩ := kot
    (bc6.arc T) (bc6.region T)
    (fun i => (kop i).1) (bc6.mY5 T)
  have a7G (i : Bool × Bool) (x : ⋃ k, a08 k) :
      (x : E) ∈ a08 (false, i.2) ∪ a08 (true, i.1) ↔
        (G x : (ℝ × ℝ) × ℝ) ∈ bc6.arc T (false, i.2) ∪
          bc6.arc T (true, i.1) :=
    or_congr (m6H (false, i.2) x) (m6H (true, i.1) x)
  have ejf (i : Bool × Bool) (j : Bool) : d i j ∩ (⋃ k, a08 k) = u i j :=
    (axH i j).gXv
  have eYf (i : Bool × Bool) (j : Bool) :
      (L j '' d i j) ∩ (⋃ k, bc6.arc T k) = L j '' u i j := by
    rw [bc6.rl6]
    exact (bGD i j).gXv
  have hGL (i : Bool × Bool) (j : Bool) (x : u i j) :
      (G ⟨x, ((ejf i j).symm.subset x.property).2⟩ : (ℝ × ℝ) × ℝ) = L j x := by
    rcases x with ⟨x, ⟨v, hv, rfl⟩⟩
    rcases hv with hv | hv
    · exact cDx (false, i.2) j ⟨ψ j v, ⟨v, hv, rfl⟩⟩
    · exact cDx (true, i.1) j ⟨ψ j v, ⟨v, hv, rfl⟩⟩
  obtain ⟨H₀, hH₀, aas, r7, aMn, _⟩ :=
    abPy disk
      (fun i => a08 (false, i.2) ∪ a08 (true, i.1))
      (bc6.region T)
      (fun i => bc6.arc T (false, i.2) ∪ bc6.arc T (true, i.1))
      aSZ kop kS abPx hpair bTd rl5 bdn G hG a7G
      d u w b c L (fun i j => (axH i j).disk) abPt
      (fun i j => (bGD i j).dnt) (fun i j => (axH i j).inner)
      (fun i j => (axH i j).outer) (fun i j => (axH i j).rl7)
      (fun i j => (axH i j).kou) ejf eYf abPv abPw hGL
  have m6J := H₀.abPz G rl5 bdn r7
    a08 (bc6.arc T) (subset_iUnion a08)
    (subset_iUnion (bc6.arc T)) m6H
  let H : F ≃ₜ T := (Homeomorph.setCongr oL.symm).trans
    (H₀.trans (Homeomorph.setCongr (bc6.klr T)))
  have hH : H.f8 := hH₀.setCongr oL (bc6.klr T)
  have rl8 (i : Bool × Bool) (x : F) :
      (x : E) ∈ disk i ↔ (H x : (ℝ × ℝ) × ℝ) ∈ bc6.region T i :=
    aMn i ⟨x, oL.symm.subset x.property⟩
  have rl9 (i : Bool × Bool) (x : F) :
      (x : E) ∈ a08 i ↔ (H x : (ℝ × ℝ) × ℝ) ∈ bc6.arc T i :=
    m6J i ⟨x, oL.symm.subset x.property⟩
  have abPA : a08 (true, false) ∪ a08 (true, true) = F ∩ S := by
    rw [ace false, ace true]
    ext x
    constructor
    · exact fun hx => hx.elim (fun h => h.1) (fun h => h.1)
    · intro hx
      exact (le_total 0 (A x)).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)
  obtain ⟨mo, abH, adH⟩ := H.abPB
    disk a08 A iZe abPA rl8 rl9
  refine ⟨H, hH, ?_, rl8, rl9, mo, abH, ?_⟩
  · intro i j x hx
    exact aas i j ⟨x, hx⟩
  · intro x
    exact ⟨fun hx => (adH x).mp ⟨x.property, hx⟩,
      fun hx => ((adH x).mpr hx).2⟩
end Geometry
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem abSa {b c d q U V D : Set E}
    (hdim : Module.finrank ℝ E = 3)
    (hb : c8 (ℝ × ℝ) b q)
    (hc : c8 (ℝ × ℝ) c q)
    (hd : c8 (ℝ × ℝ) d q)
    (hbc : b ∩ c = q) (hbd : b ∩ d = q) (hcd : c ∩ d = q)
    (A : E →ᵃ[ℝ] ℝ) (v : E) (hv : 0 < A.linear v) {a : ℝ}
    (aiW : d ⊆ {x | A x = a})
    (H G : E ≃ₜ E)
    (hH : ∀ (L : SimplicialComplex ℝ E), L.faces.Finite →
      fF (H : E → E) L.space)
    (hG : ∀ (L : SimplicialComplex ℝ E), L.faces.Finite →
      fF (G : E → E) L.space)
    (hHD : H '' D = D) (hGD : G '' D = D)
    (hU : IsOpen U) (hV : IsOpen V)
    (hUD : closure U ⊆ interior D) (hVD : closure V ⊆ interior D)
    (hUf : frontier U = H '' (b ∪ d)) (hVf : frontier V = G '' (c ∪ d))
    (hUB : c8 ((ℝ × ℝ) × ℝ) (closure U) (H '' (b ∪ d)))
    (hVB : c8 ((ℝ × ℝ) × ℝ) (closure V) (G '' (c ∪ d)))
    (hUE : c8 ((ℝ × ℝ) × ℝ)
      (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1}) ((H '' (b ∪ d)) ×ˢ {1}))
    (hVE : c8 ((ℝ × ℝ) × ℝ)
      (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ V ×ˢ {1}) ((G '' (c ∪ d)) ×ˢ {1}))
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hD : Qf D) (hcv : Convex ℝ D) (hne : (interior D).Nonempty)
    (hKD : K.space = D) :
    ∃ W : Set E, IsOpen W ∧ IsConnected W ∧ frontier W = b ∪ c ∧
      closure W ⊆ interior D ∧
      c8 ((ℝ × ℝ) × ℝ) (closure W) (b ∪ c) ∧
      c8 ((ℝ × ℝ) × ℝ)
        (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ W ×ˢ {1}) ((b ∪ c) ×ˢ {1}) := by
  obtain ⟨hU', hUf', gba, mKs, hUE'⟩ :=
    H.rmT hH hHD hU hUD hUf hUB hUE
  obtain ⟨hV', hVf', eDW, hVB', hVE'⟩ :=
    G.rmT hG hGD hV hVD hVf hVB hVE
  exact abSg hdim hb hc hd hbc hbd hcd
    A v hv aiW hU' hV' gba eDW hUf' hVf' mKs hVB' hUE' hVE'
    K hK hD hcv hne hKD
end Set
end
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*}
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
  [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
theorem f8.abO7
    {s : Set E} {T : Set F} {e : s ≃ₜ frontier T} (he : e.f8)
    (hT : Qf T) (bun : Convex ℝ T) (bqc : (interior T).Nonempty)
    (ci4 : Module.finrank ℝ F = 3) (ciK : Module.finrank ℝ E = 3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {C : Set E} (hC : Qf C) (a3t : Convex ℝ C)
    (hKC : K.space = C) (hC0 : (0 : E) ∈ interior C)
    (h0s : (0 : E) ∈ s) (A : E →ₗ[ℝ] ℝ) (hA : A ≠ 0)
    (hmin : ∀ x ∈ s, 0 ≤ A x) (hzero : s ∩ {x | A x = 0} = {0})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ β ∈ Ioo (0 : ℝ) ε, ∃ d : Set E,
      c8 (ℝ × ℝ) d (s ∩ {x | A x = β}) ∧
      (∀ x ∈ d, A x = β) ∧ d ∩ s = s ∩ {x | A x = β} ∧
      c8 ((ℝ × ℝ) × ℝ) (convexJoin ℝ {0} d)
        (d ∪ (s ∩ {x | A x ≤ β})) ∧
      convexJoin ℝ {0} d ∩ s = s ∩ {x | A x ≤ β} ∧
      convexJoin ℝ {0} d ⊆ {x | A x ∈ Icc 0 β} ∧
      d ⊆ interior C ∧ convexJoin ℝ {0} d ⊆ interior C ∧
      c8 ((ℝ × ℝ) × ℝ)
        (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ interior (convexJoin ℝ {0} d) ×ˢ {1})
        ((d ∪ (s ∩ {x | A x ≤ β})) ×ˢ {(1 : ℝ)}) := by
  let c : E ≃L[ℝ] (Fin 3 → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [ciK])
  obtain ⟨Q0, L, _, hQ0, rlZ, lOm, m6B, hL, kYE, _, _⟩ :=
    isOpen_interior.knq hC0 c
  obtain ⟨β, hβ, d, hd, aiW, cnE, hball, kS, ju, rl2, abO8⟩ :=
    he.abOO hT bun bqc ci4 ciK h0s A.toAffineMap
      (map_zero A) hmin hzero isOpen_interior rlZ.interior lOm hε
  simp only [LinearMap.coe_toAffineMap] at hd aiW cnE hball kS ju
  obtain ⟨M, J, hM, iYC, hQ, bNr, hQzero, hJ, hJQ, htop, p, hpQ, hpA⟩ :=
    hQ0.abO9 rlZ L hL kYE A hA hβ.1
  let Q := Q0 ∩ {x | A x ≤ β}
  have hdQ : d ⊆ frontier Q := by
    intro x hx
    exact htop ⟨interior_subset (rl2 hx), aiW x hx⟩
  have aKQ : p ∉ d := by
    intro hp
    rw [aiW p hp] at hpA
    exact hβ.1.not_gt hpA
  have hQC : Q ⊆ interior C := inter_subset_left.trans m6B
  have ayC := K.abPa
    J hK hJ hQ hC bNr a3t hQzero hQC hKC hJQ ciK M hM iYC hd hdQ
      ⟨p, hpQ, aKQ⟩
  have abPb := hd.m6C bNr hQzero hdQ
  have eEg : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = Module.finrank ℝ E := by
    simp [Module.finrank_prod, ciK]
  have fq : d ∪ convexJoin ℝ {0} (s ∩ {x | A x = β}) =
      d ∪ (s ∩ {x | A x ≤ β}) :=
    (abPb.aGR eEg).symm.trans
      (hball.aGR eEg)
  rw [fq] at ayC
  exact ⟨β, hβ, d, hd, aiW, cnE, hball, kS, ju,
    rl2.trans (interior_subset.trans m6B),
    abO8.trans (interior_subset.trans m6B), ayC⟩
end Homeomorph
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E F : Type*}
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
  [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
theorem abOU
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    {C : Set F} {e : K.space ≃ₜ frontier C} (he : e.f8)
    (hC : Qf C) (hcv : Convex ℝ C) (hne : (interior C).Nonempty)
    (hdim : Module.finrank ℝ F = 3)
    (A : E →ᵃ[ℝ] ℝ)
    (hpres : ∀ c, aP9 (K.space ∩ {x | A x = c}) 0)
    (ajv : ∀ x ∈ K.space,
      x ∈ closure ((K.space ∩ {y | A y = A x}) \ {x}) →
        x ∈ closure (K.space ∩ {y | A y < A x}) ∧
          x ∈ closure (K.space ∩ {y | A x < A y})) :
    ∃ (B : E →ᵃ[ℝ] ℝ) (p q : E),
      B.linear ≠ 0 ∧ InjOn B K.vertices ∧ p ∈ K.vertices ∧ q ∈ K.vertices ∧
      B p < B q ∧
      (∀ x ∈ K.space, B p ≤ B x ∧ B x ≤ B q) ∧
      K.space ∩ {x | B x = B p} = {p} ∧
      K.space ∩ {x | B x = B q} = {q} ∧
      (∀ c, aP9 (K.space ∩ {x | B x = c}) 0) ∧
      (∀ c ∈ Ioo (B p) (B q), ∃ n : ℕ, ∃ P : Polygon E (n + 3),
        Function.Injective P ∧ P.vH ∧
          P.boundary ℝ = K.space ∩ {x | B x = c}) ∧
      (∀ x ∈ K.space, B p < B x → B x < B q →
        x ∈ closure (K.space ∩ {y | B y < B x}) ∧
          x ∈ closure (K.space ∩ {y | B x < B y})) ∧
      ∀ v ∈ K.vertices,
        ((K.link v).lJ.pZ.induce
          {w : (K.link v).vertices | B (w : E) < B v}).Preconnected ∧
          ((K.link v).lJ.pZ.induce
            {w : (K.link v).vertices | B v < B (w : E)}).Preconnected := by
  have hconn := e.eBv hC hcv hne (by omega)
  have hnontrivial := e.abOV hC hcv hne (by omega)
  obtain ⟨B, hB, _, m6y⟩ :=
    K.abOW hK hpure k9 abz A hpres ajv
  obtain ⟨p, q, hp, hq, hpq, hbound, hmin, hmax⟩ :=
    K.abOX hK hnontrivial B hB
  have gcq : B.linear ≠ 0 := by
    intro hz
    have h := B.linearMap_vsub q p
    change B.linear (q - p) = B q - B p at h
    rw [hz, LinearMap.zero_apply] at h
    exact hpq.ne' (sub_eq_zero.mp h.symm)
  have ao2 : ∀ c ∈ Ioo (B p) (B q), ∃ n : ℕ, ∃ P : Polygon E (n + 3),
      Function.Injective P ∧ P.vH ∧
        P.boundary ℝ = K.space ∩ {x | B x = c} := by
    intro c hc
    exact K.abOY hK
      hconn.isPreconnected hpure k9 abz he hC hcv hne hdim B hB m6y
        hp hq hc.1 hc.2
  have abOZ : ∀ c, aP9 (K.space ∩ {x | B x = c}) 0 := by
    intro c
    rcases lt_trichotomy c (B p) with hc | hc | hc
    · have hempty : K.space ∩ {x | B x = c} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hx, hxc⟩
        exact (not_lt_of_ge (hbound x hx).1) (hxc.trans_lt hc)
      rw [hempty]
      exact subsingleton_empty.dIe
    · rw [hc, hmin]
      exact (show ({p} : Set E).Subsingleton from
        subsingleton_singleton).dIe
    · rcases lt_trichotomy c (B q) with hcq | hcq | hcq
      · obtain ⟨n, P, hPi, hPe, hPs⟩ := ao2 c ⟨hc, hcq⟩
        rw [← hPs]
        exact P.dIe hPi hPe
      · rw [hcq, hmax]
        exact (show ({q} : Set E).Subsingleton from
          subsingleton_singleton).dIe
      · have hempty : K.space ∩ {x | B x = c} = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          rintro x ⟨hx, hxc⟩
          exact (not_lt_of_ge (hbound x hx).2) (hcq.trans_eq hxc.symm)
        rw [hempty]
        exact subsingleton_empty.dIe
  have bdH := K.rlT hK
    (K.kiP hK hconn.isPreconnected) B hB m6y
  exact ⟨B, p, q, gcq, hB, hp, hq, hpq, hbound, hmin, hmax, abOZ,
    ao2, fun x hx hpx hxq =>
      K.rlU hK B hB bdH hx hp hq hpx hxq,
    m6y⟩
end Geometry.SimplicialComplex
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
noncomputable def f5i : auW :=
  ⟨(3 / 2 : ℝ) • (aAq (0 : cZ)).val, by
    change dist ((3 / 2 : ℝ) • (aAq (0 : cZ)).val) 0 < 2
    rw [dist_zero_right, norm_smul]
    norm_num⟩
theorem qI0 : ‖f5i.val‖ = (3 / 2 : ℝ) := by
  dsimp only [f5i]
  rw [norm_smul]
  norm_num
theorem qG6 : ConnectedSpace auW :=
  isConnected_iff_connectedSpace.mp (Metric.isConnected_ball (by norm_num : (0 : ℝ) < 2))
variable {F : kW.{u}} {T : ℝ} {hT : T ∈ F.lG}
  [Nonempty (F.slice T).carrier]
namespace auV
variable {i : Fin (F.event T hT).w6} (P : auV F T hT i)
theorem aafo : f5i ∈ P.aL8.source := by
  rw [P.eZN]
  change 1 < ‖f5i.val‖
  rw [qI0]
  norm_num
noncomputable def bDM : azS F T hT :=
  P.aL8 f5i
theorem qHb : P.bDM ∈ P.aL8.target :=
  P.aL8.map_source P.aafo
theorem qHa : IsConnected P.aL8.target := by
  let : ConnectedSpace aZ :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ zero_le_one)
  let : ConnectedSpace (Set.Ioo (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_Ioo zero_lt_one)
  let f : aZ × Set.Ioo (0 : ℝ) 1 → azS F T hT :=
    fun z => ⟨P.collar (z.1, z.2.val), P.gPY
      ⟨(z.1, z.2.val), ⟨Set.mem_univ _, z.2.property⟩, rfl⟩⟩
  have hf : Qe f := by
    have hg : Qe (fun z : aZ × Set.Ioo (0 : ℝ) 1 =>
        (z.1, z.2.val)) := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have hc := (fr5 F T hT i P.anr P.bQE
      P.ccL).continuousOn
    exact (hc.comp_continuous hg (fun z => coB
      ⟨Set.mem_univ _, z.2.property⟩)).subtype_mk _
  have hrange : Set.range f = P.aL8.target := by
    rw [P.f48]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(z.1, z.2.val), ⟨Set.mem_univ _, z.2.property⟩, rfl⟩
    · rintro ⟨⟨z, s⟩, ⟨_, hs⟩, hxs⟩
      exact ⟨(z, ⟨s, hs⟩), Subtype.ext hxs⟩
  rw [← hrange]
  exact isConnected_range hf
theorem kaG {x : azS F T hT}
    (hx : x ∈ P.aL8.target) :
    ConnectedComponents.mk x = ConnectedComponents.mk P.bDM :=
  ConnectedComponents.coe_eq_coe'.mpr
    (P.qHa.subset_connectedComponent P.qHb hx)
end auV
variable (F T hT) (P : ∀ i, auV F T hT i)
noncomputable def f5k :
    (j : ciE F T hT) → a9x F T hT j →
      ConnectedComponents (azS F T hT)
  | .inl x, z => ConnectedComponents.mk (a8g F T hT P (.inl x) z)
  | .inr i, _ => ConnectedComponents.mk (P i).bDM
theorem qI3 (j : ciE F T hT)
    {x : a9x F T hT j}
    (hx : x ∈ (a8g F T hT P j).source) :
    f5k F T hT P j x =
      ConnectedComponents.mk (a8g F T hT P j x) := by
  cases j with
  | inl y => rfl
  | inr i =>
      exact ((P i).kaG ((P i).aL8.map_source hx)).symm
theorem qI4
    (a b : Sigma (fun j => a9x F T hT j))
    (hab : (dXh F T hT P).Rel a b) :
    f5k F T hT P a.1 a.2 =
      f5k F T hT P b.1 b.2 := by
  rcases a with ⟨j, x⟩
  rcases b with ⟨k, y⟩
  by_cases hjk : j = k
  · subst k
    have hxy : x = y := by
      simpa only [Poincare.Gluing.avO.Rel, dXh,
        dXb, iKU, OpenPartialHomeomorph.refl_apply,
        id_eq] using hab.2
    exact congrArg (f5k F T hT P j) hxy
  · have h := (c4h (a8g F T hT P) hjk x y).mp hab
    rw [qI3 F T hT P j h.1,
      qI3 F T hT P k h.2.1, h.2.2]
noncomputable def mBy :
    bDO F T hT P → ConnectedComponents (azS F T hT) :=
  Quotient.lift (fun a => f5k F T hT P a.1 a.2)
    (qI4 F T hT P)
theorem aafp (j : ciE F T hT)
    (x : a9x F T hT j) :
    mBy F T hT P (bue F T hT P j x) =
      f5k F T hT P j x := rfl
theorem aafq (j : ciE F T hT) :
    Qe (f5k F T hT P j) := by
  cases j with
  | inl x =>
      exact ConnectedComponents.continuous_coe.comp
        (f5j F T hT P x).continuous
  | inr i => exact continuous_const
theorem qI1 : Qe (mBy F T hT P) :=
  (continuous_sigma (aafq F T hT P)).quotient_lift
    (qI4 F T hT P)
theorem aafm (x : azS F T hT) :
    mBy F T hT P (azT F T hT P x) =
      ConnectedComponents.mk x := by
  let z : a9x F T hT (.inl x) :=
    ⟨chartAt cZ x x,
      (chartAt cZ x).map_source (mem_chart_source _ x)⟩
  have h := dHC F T hT P x z
  rw [eBg] at h
  rw [h, aafp]
  change ConnectedComponents.mk (a8g F T hT P (.inl x) z) = _
  rw [eBg]
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
  (S : Set (Fin (F.event T hT).w6))
theorem z9T :
    Qf ((Subtype.val : aEE F T hT P S →
      (F.slice (F.event T hT).kQ).carrier) ⁻¹' f4Y F T hT P S) := by
  apply IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    (z9U F T hT P S)
  intro x hx
  exact ⟨⟨x, z9V F T hT P S hx⟩, rfl⟩
theorem qF7 (y : aEE F T hT P S) :
    aNk F T hT P S y ∈
      aNk F T hT P S '' (Subtype.val ⁻¹' f4Y F T hT P S) ∪
        ⋃ a : S × Bool, a5Z F T hT P S (.inr a) ''
          {x : auW | ‖x.val‖ ≤ (3 / 2 : ℝ)} := by
  by_cases hy : y.val ∈ f4Y F T hT P S
  · exact Or.inl ⟨y, hy, rfl⟩
  obtain ⟨i, positive, z, s, hs, hmap⟩ :=
    z9W F T hT P S y.property hy
  have hz : (z, s) ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) 1 :=
    ⟨Set.mem_univ _, hs.1, by linarith [hs.2]⟩
  have hnorm : ‖a02 (z, s)‖ = 1 + s := by
    simp [a02, norm_smul, abs_of_pos (by linarith [hs.1] : 0 < 1 + s)]
  let x : auW := ⟨a02 (z, s), by
    change dist (a02 (z, s)) 0 < 2
    rw [dist_zero_right, hnorm]
    linarith [hs.2]⟩
  have hx : 1 < ‖x.val‖ := by dsimp [x]; rw [hnorm]; linarith [hs.1]
  have aph : aL9 F T hT P S (i, positive) x = y := by
    apply Subtype.ext
    rw [eZD F T hT P S (i, positive) hx]
    change (P i.val).collar
      (bpn positive (bud (a02 (z, s)))) = y.val
    rw [gPL hz]
    exact hmap
  apply Or.inr
  refine Set.mem_iUnion.mpr ⟨(i, positive), x, ?_, ?_⟩
  · change ‖a02 (z, s)‖ ≤ 3 / 2
    rw [hnorm]
    linarith [hs.2]
  · rw [← gPQ F T hT P S (i, positive) x hx, aph]
theorem z9X :
    aNk F T hT P S '' (Subtype.val ⁻¹' f4Y F T hT P S) ∪
        (⋃ a : S × Bool, a5Z F T hT P S (.inr a) ''
          {x : auW | ‖x.val‖ ≤ (3 / 2 : ℝ)}) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro q
  induction q using Quotient.inductionOn with
  | h a =>
      rcases a with ⟨j, x⟩
      cases j with
      | inl y =>
          have h := qF7 F T hT P S
            (a9w F T hT P S (.inl y) x)
          rw [cLk] at h
          exact h
      | inr a =>
          by_cases hx : ‖x.val‖ ≤ (3 / 2 : ℝ)
          · exact Or.inr (Set.mem_iUnion.mpr ⟨a, x, hx, rfl⟩)
          · have hpos : 1 < ‖x.val‖ := by linarith [lt_of_not_ge hx]
            have h := qF7 F T hT P S
              (aL9 F T hT P S a x)
            rw [gPQ F T hT P S a x hpos] at h
            exact h
theorem z9Y : CompactSpace (by9 F T hT P S) := by
  apply isCompact_univ_iff.mp
  rw [← z9X F T hT P S]
  exact ((z9T F T hT P S).image
    (dHr F T hT P S).continuous).union
      (isCompact_iUnion fun a => qF8.image
        (f4Z F T hT P S (.inr a)).continuous)
noncomputable def aN5 : l5.{u} := by
  letI := fr9 F T hT P S
  letI := qF9 F T hT P S
  letI := z9Z F T hT P S
  letI := z9Y F T hT P S
  letI : MeasurableSpace (by9 F T hT P S) :=
    borel (by9 F T hT P S)
  exact {
    carrier := by9 F T hT P S
    topologicalSpace := inferInstance
    measurableSpace := inferInstance
    borelSpace := ⟨rfl⟩
    chartedSpace := fr9 F T hT P S
    isManifold := inferInstance
    t2Space := inferInstance
    t3Space := inferInstance
    abd := ChartedSpace.secondCountable_of_sigmaCompact cZ _ }
end PoincareMT.M38
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [ChartedSpace (Qg ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]
theorem jhQ
    [CompactSpace M] :
    Nonempty (awe (M := M)) := by
  classical
  obtain ⟨decomposition⟩ := adJl (M := M)
  obtain ⟨chart, patches, region, caps, cut, lC, akf, hdisjoint, kO,
    hlocal, eAa, kzI, dv3, afEQ, hmatch,
    afER, afES, bV1⟩ :=
    decomposition.adJm
  obtain ⟨graphs⟩ := decomposition.adJn
    chart lC cut (fun e t => (hmatch e t).1)
  have adJo := fun p : decomposition.aoB =>
    decomposition.adJp patches region (fun R => (chart R : M))
      caps hdisjoint eAa kzI p.1.2 p.1.1 p.2
      (cut p.1.2) (hmatch p.1.2) (graphs p)
  choose aRS aRT fjW using adJo
  let chains := fun p => Classical.choice (fjW p)
  have j8 := fun e t => (hmatch e t).1
  have ads (e : decomposition.ajr) (t : Bool) : ∃ d : Bool × Bool,
      (patches (decomposition.afi e t)).bKy d
          (caps (decomposition.afi e t)).scale =
        decomposition.ahk e t '' Icc 0 (cut e t) := by
    obtain ⟨i, j, k, _, hk, hi, _⟩ := (hmatch e t).2
    exact (caps (decomposition.afi e t)).nwU i k hk hi
  choose adJq adJr afET afEU r1N using
    fun p i => (chains p).adJs patches region (fun R => (chart R : M))
      caps hdisjoint hlocal cut j8 ads (aRS p) (aRT p) i
  obtain ⟨width, oT, fAj, g2o, kzJ⟩ :=
    decomposition.adJt chart cut graphs j8
      (fun p => (aRS p).direction) (fun p => (aRT p).direction)
      chains adJq adJr
  choose r1O adJu sW using
    fun (p : decomposition.aoB) (i : Fin (graphs p).count) =>
      ((graphs p).piece i).adJv ((chains p).atz i)
        (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞))
        (contMDiffOn_chart (I := 𝓡 2) (n := ∞)) ((graphs p).aAR i)
        oT (fAj p i).2.1 (chart p.1.1 : M) Subset.rfl
  choose r1P adJw adJx using fun p =>
    (chains p).adJy patches region (fun R => (chart R : M))
      caps hdisjoint hlocal cut j8 ads
  let bound := fun j : decomposition.aGD chart cut graphs =>
    min (r1O j.1 j.2)
      (min (aRS j.1).length (min (aRT j.1).length (r1P j.1)))
  have hbound : ∀ j, 0 < bound j := fun j =>
    lt_min (adJu j.1 j.2)
      (lt_min (aRS j.1).nwV.1
        (lt_min (aRT j.1).nwV.1 (adJw j.1)))
  obtain ⟨r, hr, hbounds⟩ := Poincare.Topology.Plane.Curves.d6M bound hbound
  let length := min (r / 2) (1 / 4)
  have uj : 0 < length := lt_min (half_pos hr) (by norm_num)
  have r1Q : length < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have r1R (p : decomposition.aoB) (i : Fin (graphs p).count) :
      length ∈ Ioo (0 : ℝ) (r1O p i) :=
    ⟨uj, r1Q.trans_le ((hbounds ⟨p, i⟩).trans (min_le_left _ _))⟩
  let bands := fun (p : decomposition.aoB) (i : Fin (graphs p).count) =>
    Classical.choice (sW p i length (r1R p i) length (r1R p i))
  have nwW : length ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have adJz : length < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have adJA (p : decomposition.aoB) : length ≤ r1P p :=
    r1Q.le.trans ((hbounds ⟨p, (graphs p).asn⟩).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have g2p := fun p i => (chains p).adJB
    (aRS p) (aRT p) nwW
    (fun j hj0 bIF u hu => adJx p j hj0 bIF u
      ⟨hu.1, hu.2.trans (adJA p)⟩) i (bands p i)
    (fun t ht z hz => r1N p i t ht z (hz.trans_le (fAj p i).1))
  have adJC := fun p i j hij => (chains p).nwX
    (bands p) i j hij (g2o p i j hij)
  have g2q := fun p i => (bands p i).adJD
    (fun t ht z hz hzw => ((fAj p i).2.2 t ht z
      (by rwa [abs_of_nonneg hz])).2.2.2 hz)
  have adJE := fun p i => (bands p i).kzK ((graphs p).aAR i)
    (fun t ht z hz hzw => ((fAj p i).2.2 t ht z
      (by rwa [abs_of_nonneg hz])).2.1)
  obtain ⟨afEV, r1S, aeu, r1T⟩ := bV1
  have afEW := fun R => decomposition.r1U
    caps region dv3 r1S r1T R
  have r1V (a : decomposition.ajr) (b : Bool) :
      ∃ (i j : Bool × Bool) (k : Fin 3), i ≠ j ∧ (k = 1 ∨ k = 2) ∧
        (((caps (decomposition.afi a b)).face i).boundary k).map '' Icc (0 : ℝ) 1 =
          decomposition.ahk a b '' Icc 0 (cut a b) ∧
        ∀ s, s = i ∨ s = j → (((caps (decomposition.afi a b)).face s).boundary k).map 1 =
          decomposition.ahk a b (cut a b) := by
    obtain ⟨i, j, k, hij, hk, hi, _, j6⟩ := (hmatch a b).2
    exact ⟨i, j, k, hij, hk, hi, fun s hs => (j6 s hs).2.1⟩
  have r1W := fun R => decomposition.adJF
    chart cut graphs region caps aRS aRT chains bands g2o dv3
    (fun p i t ht z hz => r1N p i t ht z (hz.trans_le (fAj p i).1))
    hdisjoint hlocal eAa kzI
    (fun a b => ⟨(j8 a b).1, (j8 a b).2.trans (by norm_num)⟩)
    r1V nwW R
  have mo := fun p i t ht z (hz : 0 < z) (hzw : z < width) =>
    (((fAj p i).2.2 t ht z (by rwa [abs_of_pos hz])).2.2.1).2 hz
  have adJG := fun R => decomposition.adJH
    chart cut graphs chains bands caps region hlocal dv3 mo uj R
  have adJI := fun R q => decomposition.adJJ
    chart cut graphs chains bands region caps aRS aRT g2q dv3
    r1S aeu r1T R
    (decomposition.adJK chart cut graphs chains bands caps region
      uj.le R).isClosed (adJG R) (r1W R) (q := q)
  choose adJL adJM nj3 using fun R =>
    decomposition.adJN chart cut graphs chains bands
      caps region (fun _ _ => rfl) uj.le R
  let : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (Qg ℝ (Fin 2)) M
  have mIK (R : decomposition.regions) : Qf (closure (connectedComponentIn
      (acU decomposition.centers decomposition.radius)ᶜ R)) := by
    obtain ⟨_, _, _, _, hcompact, _⟩ :=
      decomposition.nwY R (decomposition.nwZ R R.property)
    exact hcompact
  have bgX := fun R => iaA (chart R : M)
    (d4p decomposition.centers decomposition.radius).isOpen_compl.connectedComponentIn
    (mIK R) (lC R)
    (fun _ : Unit => decomposition.aZu chart cut graphs chains bands caps region R)
    (fun _ => (decomposition.nw0 chart cut graphs chains bands caps region R).isClosed)
    (fun _ => decomposition.r1X
      chart cut graphs chains bands caps region g2q dv3 R)
    (decomposition.nw1 R) (adJL R) (adJM R)
    (fun _ _ hq => (r1W R hq).elim Or.inl
      (fun h => Or.inr (nj3 R (mem_image_of_mem _ h))))
    (fun q hq => by simpa only [iUnion_const] using adJI R q hq)
  simp only [iUnion_const] at bgX
  choose ce1 adJO adJP adJQ adJR adJS r1Y
    adJT adJU adJV adJW using bgX
  have h9Y (e : decomposition.ajr) (t : Bool) : cut e t ∈ Ioo (0 : ℝ) 1 :=
    ⟨(j8 e t).1, (j8 e t).2.trans (by norm_num)⟩
  have adJX (e : decomposition.ajr) (t : Bool) :
      ∃ i j : Bool × Bool, ∃ k : Fin 3, i ≠ j ∧ (k = 1 ∨ k = 2) ∧
        ∀ s, s = i ∨ s = j → (((caps (decomposition.afi e t)).face s).boundary k).map 1 =
          decomposition.ahk e t (cut e t) := by
    obtain ⟨i, j, k, hij, hk, _, j6⟩ := r1V e t
    exact ⟨i, j, k, hij, hk, j6⟩
  have r1Z (v : decomposition.vertices) (s : Bool × Bool)
      (p : decomposition.aoB) (i : Fin (graphs p).count)
      (j : Fin (bands p i).faces.interface.count × Bool) :
      aqX ((caps v).coordinates s)
        ((bands p i).faces.adI j)
        (Poincare.Topology.Plane.Triangles.afS (caps v).iO)
        ((bands p i).faces.aa5 j) := by
    by_cases hs : region v s = p.1.1
    · exact (chains p).adJY (aRS p) (aRT p) i
        (bands p i) ((min_le_right _ _).trans_lt (by norm_num))
        hdisjoint eAa kzI (h9Y p.1.2) (adJX p.1.2)
        (g2p p i) v s hs j
    · exact decomposition.adJZ patches caps
        hdisjoint hlocal cut j8 ads region kzI ((graphs p).piece i)
        (bands p i) ((graphs p).aAR i) ((graphs p).jlz i)
        (fun t ht z hz hzw => ((fAj p i).2.2 t ht z
          (by rwa [abs_of_nonneg hz])).2.1) (g2q p i) v s hs j
  obtain ⟨refined⟩ := decomposition.adJ0 chart cut graphs chains bands
    caps region (fun _ _ => rfl) dv3 ce1 adJP adJR adJS
    (fun R q hq => (r1Y R () hq).1)
  have r10 (R : decomposition.regions) (t : (refined.mesh R).Triangle)
      (v : decomposition.vertices) (s : Bool × Bool) :
      aqX
        (chartAt (Qg ℝ (Fin 2)) (chart R : M)).symm ((caps v).coordinates s)
        (acE (refined.mesh R) t)
        (Poincare.Topology.Plane.Triangles.afS (caps v).iO) := by
    by_cases hR : R = region v s
    · subst R
      exact refined.dAG v s t
    · exact decomposition.adJ1 hR (refined.mesh R)
        _ (caps v) s (refined.cYP R) (dv3 v s) t
  have r11 (R : decomposition.regions) (t : (refined.mesh R).Triangle)
      (p : decomposition.aoB) (i : Fin (graphs p).count)
      (j : Fin (bands p i).faces.interface.count × Bool) :
      aqX
        (chartAt (Qg ℝ (Fin 2)) (chart R : M)).symm
        ((bands p i).faces.adI j) (acE (refined.mesh R) t)
        ((bands p i).faces.aa5 j) := by
    by_cases hR : R = p.1.1
    · subst R
      exact refined.rE_contact p i t j
    · exact decomposition.adJ2 hR (refined.mesh R)
        _ _ (bands p i).faces (refined.cYP R) (g2q p i) t j
  have adJ3 (a b : Σ R : decomposition.regions, (refined.mesh R).Triangle) (hab : a ≠ b) :
      aqX
        (chartAt (Qg ℝ (Fin 2)) (chart a.1 : M)).symm
        (chartAt (Qg ℝ (Fin 2)) (chart b.1 : M)).symm
        (acE (refined.mesh a.1) a.2) (acE (refined.mesh b.1) b.2) := by
    rcases a with ⟨R, t⟩
    rcases b with ⟨S, v⟩
    by_cases hR : R = S
    · subst S
      exact jys (refined.mesh R) _ (refined.source R) t v
        (fun h => hab (h ▸ rfl))
    · exact decomposition.adJ4 hR
        (refined.mesh R) (refined.mesh S) _ _ (refined.cYP R) (refined.cYP S) t v
  have aXV : ∀ a b, a ≠ b →
      aqX
        (decomposition.dyt chart cut graphs chains bands refined.mesh caps a)
        (decomposition.dyt chart cut graphs chains bands refined.mesh caps b)
        (decomposition.fAk chart cut graphs chains bands refined.mesh caps a)
        (decomposition.fAk chart cut graphs chains bands refined.mesh caps b) := by
    intro a b hab
    rcases a with a | (a | a) <;> rcases b with b | (b | b)
    · exact decomposition.adJ5 caps hdisjoint
        (fun h => hab (h ▸ rfl))
    · exact r1Z a.1 a.2 b.1.1 b.1.2 b.2
    · exact (r10 b.1 b.2 a.1 a.2).symm
    · exact (r1Z b.1 b.2 a.1.1 a.1.2 a.2).symm
    · exact decomposition.adJ6 chart cut graphs chains bands
        j8 g2o kzJ g2q
        (fun p i t ht z hz hzw => ((fAj p i).2.2 t ht z
          (by rwa [abs_of_nonneg hz])).2.1) a b (fun h => hab (h ▸ rfl))
    · exact (r11 b.1 b.2 a.1.1 a.1.2 a.2).symm
    · exact r10 a.1 a.2 b.1 b.2
    · exact r11 a.1 a.2 b.1.1 b.1.2 b.2
    · exact adJ3 a b (fun h => hab (h ▸ rfl))
  let a7z := decomposition.dyt chart cut graphs chains bands refined.mesh caps
  let nw2 := decomposition.fAk chart cut graphs chains bands refined.mesh caps
  obtain ⟨refinement⟩ := adJ7
    a7z nw2
    (fun a => decomposition.r13 chart cut graphs chains bands refined.mesh caps a)
    (fun a => decomposition.r14 chart cut graphs chains bands refined.mesh caps a)
    (fun a => decomposition.r15 chart cut graphs chains bands refined.mesh caps refined.source a)
    (decomposition.r16 chart cut graphs chains bands refined.mesh)
    (fun a => decomposition.adJ8 chart cut graphs chains bands refined.mesh caps refined.source a)
    aXV (decomposition.adJ9 chart cut graphs chains bands refined.mesh caps region refined.cover)
  refine ⟨{
    decomposition := decomposition
    chart := chart
    patches := patches
    region := region
    caps := caps
    cut := cut
    graphs := graphs
    aRS := aRS
    aRT := aRT
    chains := chains
    width := width
    length := length
    anr := oT
    length_pos := uj
    bands := bands
    ce1 := ce1
    hoG := fun R => ⟨adJT R, adJU R, adJV R,
      adJW R⟩
    refined := refined
    refinement := refinement
    bxG := lC
    r17 := hdisjoint
    fbr := dv3
    ceZ := j8
    d4m := nwW
    length_lt_one := adJz
    n2Q := g2o
    r18 := kzJ
    rE_regions := g2q
    rE_boundary := adJE
    rE_adjacent := adJC
    rE_caps := g2p
    adKa := adJO
    r19 := adJQ
    r2a := fun R q hq => (r1Y R () hq).1 }⟩
end PoincareMT.Topology.Surface
end
