/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import PoincareCore.Part303
import PoincareCore.Part306
import PoincareCore.Part307
import PoincareCore.Part308
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => FundamentalGroup
local notation:max "Qe" => NormedSpace
local notation:max "Qf" => IsCompact
local notation:max "Qg" => Continuous
local notation:max "Qh" => AddCircle
local notation:max "Qi" => EuclideanSpace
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
private abbrev E2 := Qi Real (Fin 2)
private abbrev E3 := Qi Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
open ahp
private theorem zNM
    {ι : Type*} [Finite ι]
    (s : S2 → E3) (hs : Qg s) (hsi : Injective s)
    (m : ι → Qa E2 S2)
    (hsource : ∀ i, closedBall 0 1 ⊆ (m i).source)
    (hm : ∀ i, ContinuousOn (m i) (m i).source)
    (rE : Set E3) (C : ι → Set E3)
    (hcap : ∀ i, (s ∘ m i) '' closedBall 0 1 = C i)
    (hdecomp : range s = rE ∪ ⋃ i, C i)
    (fq : ∀ i, (s ∘ m i) '' sphere (0 : E2) 1 ⊆ rE)
    (hdis : Pairwise (fun i j => Disjoint (C i) (C j))) (i : ι) :
    ∃ r : Real, 1 < r ∧ closedBall 0 r ⊆ (m i).source ∧
      (s ∘ m i) '' (closedBall (0 : E2) r \ ball 0 1) ⊆ rE := by
  classical
  have hclosed (j : ι) : IsClosed (C j) := by
    rw [← hcap j]
    exact ((isCompact_closedBall (0 : E2) 1).image_of_continuousOn
      ((hs.comp_continuousOn (hm j)).mono (hsource j))).isClosed
  let D : Set E3 := ⋃ j : {j : ι // j ≠ i}, C j
  have hD : IsClosed D := isClosed_iUnion_of_finite (fun j => hclosed j)
  let V : Set E2 := (m i).source ∩ (s ∘ m i) ⁻¹' Dᶜ
  have hV : IsOpen V := (hs.comp_continuousOn (hm i)).isOpen_inter_preimage
    (m i).open_source hD.isOpen_compl
  have hunit : closedBall (0 : E2) 1 ⊆ V := by
    intro x hx
    refine ⟨hsource i hx, ?_⟩
    intro hxD
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxD
    exact disjoint_left.mp (hdis (Ne.symm j.property))
      (hcap i ▸ mem_image_of_mem (s ∘ m i) hx) hj
  obtain ⟨δ, hδ, hδV⟩ := (isCompact_closedBall (0 : E2) 1).exists_cthickening_subset_open
    hV hunit
  rw [cthickening_closedBall hδ.le (by norm_num : (0 : Real) ≤ 1)] at hδV
  refine ⟨δ + 1, by linarith, hδV.trans inter_subset_left, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  have hxV := hδV hx.1
  have hxS : (s ∘ m i) x ∈ range s := ⟨m i x, rfl⟩
  rw [hdecomp] at hxS
  rcases hxS with aYU | aLX
  · exact aYU
  · obtain ⟨j, hj⟩ := mem_iUnion.mp aLX
    have hji : j = i := by
      by_contra hji
      exact hxV.2 (mem_iUnion_of_mem ⟨j, hji⟩ hj)
    subst j
    obtain ⟨z, hz, hzx⟩ := (hcap i).symm ▸ hj
    have bcz : z = x := (m i).injOn (hsource i hz) hxV.1 (hsi hzx)
    have eSe : x ∈ sphere (0 : E2) 1 := by
      rw [← closedBall_sdiff_ball]
      exact ⟨bcz ▸ hz, hx.2⟩
    exact fq i (mem_image_of_mem (s ∘ m i) eSe)
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qa E2 S2}
theorem zNN
    (data : ayn M P p e) (hg : g ∈ M.tree.leaves) (i : Fin 3) :
    ∃ r : Real, 1 < r ∧ closedBall 0 r ⊆ (data.aUY i).source ∧
      (data.toalJ.flatten ∘ g ∘ data.aUY i) ''
        (closedBall (0 : E2) r \ ball 0 1) ⊆ data.toalJ.aKX := by
  let s : S2 → E3 := data.toalJ.flatten ∘ g
  have hs : Qg s := data.toalJ.flatten.continuous.comp
    (M.tree.bhS hg).contMDiff.continuous
  have hsi : Injective s := data.toalJ.flatten.injective.comp
    (M.tree.bhS hg).isEmbedding.injective
  apply zNM s hs hsi data.aUY
    data.dGS (fun j => (data.dWk j).continuousOn)
    data.toalJ.aKX data.toalJ.C
    ?_ ?_ ?_ data.dWm i
  · intro j
    simp only [s, image_comp, data.ezV, alJ.C]
  · change range (data.toalJ.flatten ∘ g) = _
    rw [range_comp, data.dGT]
  · intro j
    change (data.toalJ.flatten ∘ g ∘ data.aUY j) ''
      sphere (0 : E2) 1 ⊆ _
    rw [← data.ezW j]
    exact inter_subset_right
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := Qi Real (Fin 2)
private abbrev E3 := Qi Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qa E2 S2}
theorem zzu
    (hg : g ∈ M.tree.leaves) (d : alJ M P p e)
    {ρ : Real} (hρ : 0 < ρ) (hsource : agC ρ ⊆ e.source)
    (zB5 : 2 * ρ < Real.sqrt d.scale * d.aPi)
    (V : Set E2) (hV : IsOpen V)
    (aFj : ∀ x ∈ agC ρ,
      (d.flatten (g (e x))) 2 = inner Real (M.v : E3) (g p) →
        Saddle.toE2 (d.flatten (g (e x))) ∈ V) :
    ∃ δ : Real, 0 < δ ∧
      ∃ N : Set E2, IsOpen N ∧ Qf (closure N) ∧ closure N ⊆ V ∧
        (∀ z ∈ Icc (inner Real (M.v : E3) (g p) - δ)
          (inner Real (M.v : E3) (g p) + δ), d.A z ∩ closure N = d.B z ∩ closure N) ∧
        (∀ x ∈ agC ρ,
          (d.flatten (g (e x))) 2 ∈ Icc (inner Real (M.v : E3) (g p) - δ)
            (inner Real (M.v : E3) (g p) + δ) →
          Saddle.toE2 (d.flatten (g (e x))) ∈ N) := by
  have hge := M.tree.bhS hg
  let c := inner Real (M.v : E3) (g p)
  obtain ⟨U, hU, hQU, agh⟩ := Saddle.Nested.mpC
    hge.contMDiff.continuous hge.isEmbedding.injective d.aa7 d.flatten d.iO hρ.le
    zB5 d.eeR d.dsa d.matching
  let Q : Set E3 := (fun x => d.flatten (g (e x))) '' agC ρ
  have hQ : Qf Q := (gNM hρ.le).image_of_continuousOn
    (d.flatten.continuous.comp_continuousOn
      (hge.contMDiff.continuous.comp_continuousOn (e.continuousOn.mono hsource)))
  have hz : Qg (fun y : E3 => y 2) :=
    (EuclideanSpace.proj (𝕜 := Real) (2 : Fin 3)).continuous
  have r8 : Qg Saddle.toE2 := by
    apply ContDiff.continuous (n := ∞) (𝕜 := Real)
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 3)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 3)).contDiff
  have hlift : Qg (fun z : Real × E2 => Saddle.toE3 z.2 z.1) := by
    apply ContDiff.continuous (n := ∞) (𝕜 := Real)
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff.comp contDiff_snd
    · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff.comp contDiff_snd
    · exact contDiff_fst
  let C := Saddle.toE2 '' (Q ∩ {y : E3 | y 2 = c})
  have hC : Qf C := (hQ.inter_right (isClosed_eq hz continuous_const)).image r8
  let O : Set E2 := (fun x => Saddle.toE3 x c) ⁻¹' U
  have hO : IsOpen O := hU.preimage
    (hlift.comp (continuous_const.prodMk continuous_id))
  have hCO : C ⊆ O := by
    rintro _ ⟨y, ⟨hyQ, hyc⟩, rfl⟩
    change Saddle.toE3 (Saddle.toE2 y) c ∈ U
    have heq : Saddle.toE3 (Saddle.toE2 y) c = y := by
      ext i
      fin_cases i <;> simp_all [Saddle.toE2, Saddle.toE3]
    rw [heq]
    exact hQU hyQ
  have hCV : C ⊆ V := by
    rintro _ ⟨y, ⟨⟨x, hx, rfl⟩, hyc⟩, rfl⟩
    exact aFj x hx hyc
  obtain ⟨N, hN, hCN, qra, hNc⟩ :=
    exists_open_between_and_isCompact_closure hC (hO.inter hV) (subset_inter hCO hCV)
  have hNO : closure N ⊆ O := qra.trans inter_subset_left
  have hNV : closure N ⊆ V := qra.trans inter_subset_right
  obtain ⟨T, Z, hT, _, hcT, hNZ, hTZ⟩ := generalized_tube_lemma
    (isCompact_singleton : Qf ({c} : Set Real)) hNc (hU.preimage hlift)
    (by rintro ⟨t, x⟩ ⟨ht, hx⟩; have ht' : t = c := ht; subst t; exact hNO hx)
  obtain ⟨ε, hε, hεT⟩ := Metric.mem_nhds_iff.mp (hT.mem_nhds (hcT rfl))
  let : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  obtain ⟨a, ha, sW⟩ := Poincare.Topology.f2Q
    (h := fun q : Q => (q : E3) 2) (hz.comp continuous_subtype_val)
    (hN.preimage (r8.comp continuous_subtype_val)) (c := c)
    (by intro y hy; exact hCN ⟨y, ⟨y.property, hy⟩, rfl⟩)
  let δ := min a (ε / 2)
  have hδ : 0 < δ := lt_min ha (half_pos hε)
  refine ⟨δ, hδ, N, hN, hNc, hNV, ?_, ?_⟩
  · intro z hzc
    have lU (x : E2) (hx : x ∈ closure N) : Saddle.toE3 x z ∈ U := by
      apply hTZ (a := (z, x)) ⟨hεT ?_, hNZ hx⟩
      rw [mem_ball, Real.dist_eq]
      apply abs_lt.mpr
      have := min_le_right a (ε / 2)
      change c - δ ≤ z ∧ z ≤ c + δ at hzc
      constructor <;> dsimp [δ] at * <;> linarith [hzc.1, hzc.2]
    ext x
    constructor
    · rintro ⟨hx, hxN⟩
      have hm : Saddle.toE3 x z ∈ (d.flatten '' range g) ∩ U := ⟨hx, lU x hxN⟩
      rw [agh] at hm
      exact ⟨by simpa only [alJ.B, Diffeomorph.coe_trans,
        image_comp, mem_ofPred_eq] using hm.1, hxN⟩
    · rintro ⟨hx, hxN⟩
      have hm : Saddle.toE3 x z ∈ ((d.aa7.trans d.flatten) '' sphere (0 : E3) 1) ∩ U :=
        ⟨by simpa only [alJ.B, Diffeomorph.coe_trans,
          image_comp, mem_ofPred_eq] using hx, lU x hxN⟩
      rw [← agh] at hm
      exact ⟨hm.1, hxN⟩
  · intro x hx hz'
    apply sW (a := ⟨d.flatten (g (e x)), mem_image_of_mem _ hx⟩)
    have := min_le_left a (ε / 2)
    change c - δ ≤ _ ∧ _ ≤ c + δ at hz'
    constructor <;> dsimp [δ] at * <;> linarith [hz'.1, hz'.2]
end Poincare.Manifold.kG.akl.Terminal
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ama
open Poincare.Geometry.Euclidean
open akl.Terminal.Reflection
private abbrev E3 := Qi Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3}
def bjG (M : ama f) : S2 → E3 :=
  fun q => M.D.symm (arS (mem_sphere_zero_iff_norm.mp M.v.property) (M.D (f q)))
@[simp] theorem mrX (M : ama f) (q : S2) :
    M.D (M.bjG q) =
      arS (mem_sphere_zero_iff_norm.mp M.v.property) (M.D (f q)) :=
  M.D.apply_symm_apply _
theorem j6I (M : ama f) :
    ∃ R : ama M.bjG,
      R.v = M.v ∧ R.D = M.D ∧ R.cuts = M.cuts.image Neg.neg ∧
      (∀ q, R.D (M.bjG q) =
        arS (mem_sphere_zero_iff_norm.mp M.v.property) (M.D (f q))) ∧
      ∀ g ∈ M.tree.leaves,
        arS (mem_sphere_zero_iff_norm.mp M.v.property) ∘ g ∈ R.tree.leaves := by
  classical
  let hv : ‖(M.v : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp M.v.property
  let J := arS hv
  let H : S2 → Real := fun q => inner Real (M.v : E3) (M.D (f q))
  let HR : S2 → Real := fun q => inner Real (M.v : E3) (M.D (M.bjG q))
  have hi : (fun q => M.D (M.bjG q)) = J ∘ (fun q => M.D (f q)) := by
    funext q
    exact M.mrX q
  have hh (q) : HR q = -H q := by
    dsimp [HR, H]
    rw [M.mrX, aWU]
  have aqb (q) : mfderiv (𝓡 2) 𝓘(Real, Real) HR q = 0 ↔
      mfderiv (𝓡 2) 𝓘(Real, Real) H q = 0 := by
    rw [show HR = -H from funext hh, mfderiv_neg, neg_eq_zero]
  have aFj : {q | mfderiv (𝓡 2) 𝓘(Real, Real) HR q = 0} =
      {q | mfderiv (𝓡 2) 𝓘(Real, Real) H q = 0} := Set.ext aqb
  have ae5 : HR '' {q | mfderiv (𝓡 2) 𝓘(Real, Real) HR q = 0} =
      Neg.neg '' (H '' {q | mfderiv (𝓡 2) 𝓘(Real, Real) H q = 0}) := by
    rw [aFj, image_image]
    exact image_congr (fun q _ => hh q)
  have ht : ∃ T : beu M.v (M.cuts.image Neg.neg)
      (fun q => M.D (M.bjG q)),
      T.aIS (HR '' {q | mfderiv (𝓡 2) 𝓘(Real, Real) HR q = 0}) ∧
      T.a4M ∧ ∀ g ∈ M.tree.leaves, J ∘ g ∈ T.leaves := by
    rw [hi, ae5]
    exact ⟨M.tree.reflected hv, M.j6J.reflected hv,
      M.eYG.reflected hv, fun _ hg => M.tree.zDU hv hg⟩
  obtain ⟨T, aHb, adJ, dWn⟩ := ht
  let R : ama M.bjG := {
    v := M.v
    D := M.D
    cDk := M.cDk
    embedding := by
      rw [hi]
      exact aAp.gN8 J M.embedding
    mrY := aFj ▸ M.mrY
    mrZ := by
      intro p hp q hq heq
      exact M.mrZ ((aqb p).mp hp) ((aqb q).mp hq)
        (neg_injective ((hh p).symm.trans (heq.trans (hh q))))
    coordinates := by
      intro p hp
      obtain ⟨e, σ, hσ, he0, hep, he, hei, zF⟩ := M.coordinates p ((aqb p).mp hp)
      refine ⟨e, -σ, ?_, he0, hep, he, hei, ?_⟩
      · intro i
        rcases hσ i with hn | hp
        · exact Or.inr (by simp only [Pi.neg_apply, hn, neg_neg])
        · exact Or.inl (by simp only [Pi.neg_apply, hp])
      · intro x hx
        change HR (e x) = HR p + ∑ i : Fin 2, (-σ) i * x i ^ 2
        rw [hh, hh]
        change -(inner Real (M.v : E3) (M.D (f (e x)))) = _
        rw [zF x hx]
        simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_add_rev, H]
        ring
    cuts := M.cuts.image Neg.neg
    regular := by
      intro c hc q hq hzero
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc
      apply M.regular k hk q _ ((aqb q).mp hzero)
      exact neg_injective ((hh q).symm.trans hq)
    j6K := by
      intro p q hp hq hcomp
      apply M.j6K p q ((aqb p).mp hp) ((aqb q).mp hq)
      have aKQ : HR p ∈ (↑(M.cuts.image Neg.neg) : Set Real)ᶜ := by
        intro hpm
        obtain ⟨k, hk, hkp⟩ := Finset.mem_image.mp hpm
        exact M.regular k hk p (neg_injective ((hh p).symm.trans hkp.symm))
          ((aqb p).mp hp)
      have himage : Neg.neg '' (↑(M.cuts.image Neg.neg) : Set Real)ᶜ =
          (↑M.cuts : Set Real)ᶜ := by
        ext x
        simp only [mem_image, mem_compl_iff, Finset.mem_coe, Finset.mem_image]
        constructor
        · rintro ⟨y, hy, rfl⟩ hx
          exact hy ⟨-y, hx, neg_neg y⟩
        · intro hx
          refine ⟨-x, ?_, neg_neg x⟩
          rintro ⟨y, hy, heq⟩
          exact hx (neg_injective heq ▸ hy)
      have hm := continuous_neg.continuousOn.image_connectedComponentIn_subset aKQ
        (mem_image_of_mem Neg.neg hcomp)
      rw [himage] at hm
      change -HR q ∈ connectedComponentIn (↑M.cuts : Set Real)ᶜ (-HR p) at hm
      rw [hh, hh, neg_neg, neg_neg] at hm
      exact hm
    tree := T
    j6J := aHb
    eYG := adJ }
  exact ⟨R, rfl, rfl, rfl, M.mrX, dWn⟩
end Poincare.Manifold.kG.ama
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.amr
open Poincare.Geometry.Euclidean
private abbrev E3 := Qi Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {v : E3} {f g : S2 → E3}
def reflected (hv : ‖v‖ = 1) (P : amr v f g) :
    amr v (arS hv ∘ f) (arS hv ∘ g) := by
  induction P with
  | refl f => exact .refl (arS hv ∘ f)
  | minus S next ih => exact .plus S.reflected ih
  | plus S next ih => exact .minus S.reflected ih
@[simp] theorem qrM (hv : ‖v‖ = 1) (P : amr v f g) :
    (P.reflected hv).core = P.core := by
  induction P with
  | refl => rfl
  | minus S next ih => exact congrArg (fun U => U ∩ S.ap9 '' closedBall 0 1) ih
  | plus S next ih => exact congrArg (fun U => U ∩ S.apw '' closedBall 0 1) ih
@[simp] theorem afuL (hv : ‖v‖ = 1) (P : amr v f g) :
    (P.reflected hv).dGV = Neg.neg '' P.dGV := by
  induction P with
  | refl => simp only [reflected, dGV, image_empty]
  | @minus f g c R S next ih =>
    change insert (-c + S.a) (next.reflected hv).dGV =
      Neg.neg '' insert (c - S.a) next.dGV
    rw [ih]
    simp only [Set.image_insert_eq, neg_sub]
    congr 1
    ring
  | @plus f g c R S next ih =>
    change insert (-c - S.a) (next.reflected hv).dGV =
      Neg.neg '' insert (c + S.a) next.dGV
    rw [ih]
    simp only [Set.image_insert_eq, neg_add_rev]
    congr 1
    ring
theorem aIS.reflected (hv : ‖v‖ = 1) {P : amr v f g} {B : Set Real}
    (hP : P.aIS B) : (P.reflected hv).aIS (Neg.neg '' B) := by
  induction P with
  | refl => trivial
  | minus S next ih =>
    refine ⟨?_, ih hP.2⟩
    rintro k ⟨j, hj, rfl⟩
    simpa only [neg_sub_neg, abs_sub_comm] using hP.1 j hj
  | plus S next ih =>
    refine ⟨?_, ih hP.2⟩
    rintro k ⟨j, hj, rfl⟩
    simpa only [neg_sub_neg, abs_sub_comm] using hP.1 j hj
theorem a4M.reflected (hv : ‖v‖ = 1) {P : amr v f g}
    (hP : P.a4M) : (P.reflected hv).a4M := by
  induction P with
  | refl => trivial
  | minus S next ih =>
    refine ⟨?_, ih hP.2⟩
    change (next.reflected hv).aIS S.reflected.dGW
    rw [S.qrN]
    exact hP.1.reflected hv
  | plus S next ih =>
    refine ⟨?_, ih hP.2⟩
    change (next.reflected hv).aIS S.reflected.dGX
    rw [S.qrO]
    exact hP.1.reflected hv
end Poincare.Manifold.kG.amr
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "A" => (V1 × V2)
local notation "Rim" => Set.prod (sphere (0 : V1) 1) (sphere (0 : V2) 1)
variable {U M ι : Type*} [Qc U] [Qe ℝ U]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K : SimplicialComplex ℝ A} {j : A → t.Carrier} {R : Set M}
structure f9O (D : a9E step K j R Rim) where
  size : ℕ
  window : Fin size → Set s.Carrier
  motion : Fin size → I → t.Carrier ≃ₜ t.Carrier
  small : Fin size → Set t.Carrier
  disjoint : Pairwise (fun k l ↦ Disjoint (window k) (window l))
  continuous : ∀ k, Qg (fun z : I × t.Carrier ↦ motion k z.1 z.2)
  b6b : ∀ k, Qg (fun z : I × t.Carrier ↦ (motion k z.1).symm z.2)
  zero : ∀ k x, motion k 0 x = x
  afd : ∀ k u i j, (t.charts i).symm.trans
    ((motion k u).toOpenPartialHomeomorph.trans (t.charts j)) ∈ jz V3
  region : ∀ k u, (motion k u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R
  eid : ∀ k u, EqOn (motion k u) id (frontier (t.projection ⁻¹' R))
  outside : ∀ k u, EqOn (motion k u) id
    ((step.projection ∘ step.inclusion) ⁻¹' window k)ᶜ
  compact : ∀ k, Qf (small k)
  dhj : ∀ k, small k ⊆ (step.projection ∘ step.inclusion) ⁻¹' window k
  eie : ∀ k u, EqOn (motion k u) id (D.endpoint '' K.space \ small k)
  cover : D.cMB ⊆ ⋃ k, (step.projection ∘ step.inclusion) '' small k
  crossings : ∀ k, ∀ x y : K.space, x ≠ y →
    (step.projection ∘ step.inclusion) (motion k 1 (D.endpoint x)) =
      (step.projection ∘ step.inclusion) (motion k 1 (D.endpoint y)) →
    (step.projection ∘ step.inclusion) (motion k 1 (D.endpoint x)) ∈
      (step.projection ∘ step.inclusion) '' (small k ∪ motion k 1 '' small k) →
    ∃ B : b3w s.charts (step.projection ∘ step.inclusion)
      (motion k 1 ∘ D.endpoint) K.space (s.projection ⁻¹' R) x y,
      B.chart.source ⊆ window k
theorem a9E.abe2
    (D : a9E step K j R Rim)
    (hK : K.faces.Finite) (hKs : K.space = afx.source)
    (hcard : ∀ q ∈ K.faces, q.card ≤ 3) : Nonempty (f9O D) := by
  classical
  obtain ⟨n, q, _w, W, hW, hdis, _, _, _⟩ := D.iQW
  have aqI (k : Fin n) : ∃ a b : K.space,
      a ≠ b ∧ D.projected a = (q k : s.Carrier) ∧
        D.projected b = (q k : s.Carrier) := by
    obtain ⟨a, b, hab, ha, hb, _, _⟩ := (hW k).2.2.2.2.2
    exact ⟨a, b, hab, ha, hb⟩
  choose a b hab ha hb using aqI
  have hN (k : Fin n) : Nonempty (cjg D (a k) (b k) (W k) 1) :=
    D.abfd hK hKs (a k) (b k) (hab k)
      ((ha k).trans (hb k).symm) (hW k).1 ((ha k).symm ▸ (hW k).2.1) 1 zero_lt_one
  let N (k : Fin n) := Classical.choice (hN k)
  have af9 (k : Fin n) : W k ∩ D.cMB ⊆ {D.projected (a k)} := by
    intro z hz
    have hmem := (hW k).2.2.2.2.1.subset ⟨hz.2, subset_closure hz.1⟩
    exact hmem.trans (ha k).symm
  have cQ (k : Fin n) :=
    (N k).iTZ hcard (hW k).1 (af9 k)
  choose Small hcompact aFL dhk hcenter hfix mD using cQ
  refine ⟨{
    size := n
    window := W
    motion := fun k ↦ (N k).ambient
    small := Small
    disjoint := fun k l hkl ↦ (hdis hkl).mono subset_closure subset_closure
    continuous := fun k ↦ (N k).continuous
    b6b := fun k ↦ (N k).bp3
    zero := fun k ↦ (N k).zero
    afd := fun k ↦ (N k).fvX
    region := fun k ↦ (N k).region
    eid := fun k ↦ (N k).eid
    outside := ?_
    compact := hcompact
    dhj := fun k ↦ subset_union_left.trans (dhk k)
    eie := hfix
    cover := ?_
    crossings := mD }⟩
  · intro k u
    exact gTB (N k).window (N k).chart
      (N k).aTZ (fun _ hz ↦ ((N k).bc4 hz).2.2)
      (fun _ hz ↦ ((N k).bc4 hz).1) ((N k).outside u)
  · intro z hz
    obtain ⟨k, hk⟩ := q.surjective ⟨z, hz⟩
    have hq : (q k : s.Carrier) = z := congrArg Subtype.val hk
    exact mem_iUnion.mpr ⟨k, ((ha k).trans hq) ▸ hcenter k⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO.Annuli
local notation "Band" => m9 1 (1 / 8)
local notation "Ann" => m9 8 1
open Classical in
theorem q5c
    {E : Type*} [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (N M : Bool → Set E)
    (c : ∀ b, Band ≃ₜ N b) (hc : ∀ b, (c b).f8)
    (iTF : Disjoint (N false) (N true)) (hMN : ∀ b, M b ⊆ N b)
    (lP : ∀ b x, (c b x : E) ∈ M b ↔ depth 1 x = 0)
    (j8 : ∀ b x, (c b x : E) ∈ K.space ↔
      depth 1 x = -(1 / 8 : ℝ) ∨ depth 1 x = 1 / 8)
    (B : Bool × Bool → SimplicialComplex ℝ E)
    (hBN : ∀ i, (B i).space ⊆ N i.1)
    (oW : ∀ i x, (c i.1 x : E) ∈ (B i).space ↔
      depth 1 x = if i.2 then (1 / 8 : ℝ) else -(1 / 8 : ℝ))
    (r : Bool → Bool → K.lJ.pZ.ConnectedComponent)
    (D : K.lJ.pZ.ConnectedComponent) (s t : Bool)
    (hr : ∀ b u, B (b, u) ≤ K.abX (r b u))
    (aeG : cjf r D = {(false, s), (true, t)})
    (H : Ann ≃ₜ (K.abX D).space) (hH : H.f8)
    (hH0 : ∀ x, (H x : E) ∈ (B (false, s)).space ↔ depth 8 x = -1)
    (hH1 : ∀ x, (H x : E) ∈ (B (true, t)).space ↔ depth 8 x = 1) :
    ∃ (T : Set E) (F : Ann ≃ₜ T), F.f8 ∧
      T ⊆ (N false ∪ K.space) ∪ N true ∧
      M false ⊆ T ∧ M true ⊆ T ∧
      (∀ x, (F x : E) ∈ M false ↔ depth 8 x = -1) ∧
      ∀ x, (F x : E) ∈ M true ↔ depth 8 x = 1 := by
  classical
  let side : Bool → Bool := fun b ↦ if b then t else s
  have hri (b u : Bool) : r b u = D ↔ u = side b := by
    have H : r b u = D ↔ (b, u) = (false, s) ∨ (b, u) = (true, t) := by
      have hm : (b, u) ∈ cjf r D ↔
          (b, u) = (false, s) ∨ (b, u) = (true, t) := by
        rw [aeG, Finset.mem_insert, Finset.mem_singleton]
      simpa only [cjf, Finset.mem_filter, Finset.mem_univ, true_and] using hm
    cases b <;> simpa [side] using H
  have hcin (b : Bool) (x : Band) :
      (c b x : E) ∈ (K.abX D).space ↔
        depth 1 x = if side b then (1 / 8 : ℝ) else -(1 / 8 : ℝ) := by
    constructor
    · intro hx
      have hxK := SimplicialComplex.zV (K.aqj D) hx
      have H (u : Bool) (hu : depth 1 x = if u then (1 / 8 : ℝ) else -(1 / 8 : ℝ)) :
          depth 1 x = if side b then (1 / 8 : ℝ) else -(1 / 8 : ℝ) := by
        have hxB := (oW (b, u) x).mpr hu
        have hrD := (f9I K (B (b, u)) (r b u) D
          (hr b u) hxB).mp hx
        exact (hri b u).mp hrD ▸ hu
      exact ((j8 b x).mp hxK).elim (H false) (H true)
    · intro hd
      have hxB := (oW (b, side b) x).mpr hd
      exact (f9I K (B (b, side b)) (r b (side b)) D
        (hr b (side b)) hxB).mpr ((hri b (side b)).mpr rfl)
  have bfl (b : Bool) (x : Ann) :
      (H x : E) ∈ N b ↔ (H x : E) ∈ (B (b, side b)).space := by
    constructor
    · intro hx
      let p := (c b).symm ⟨H x, hx⟩
      have hp : (c b p : E) = H x := congrArg Subtype.val ((c b).apply_symm_apply _)
      have hd := (hcin b p).mp (hp ▸ (H x).property)
      exact hp ▸ (oW (b, side b) p).mpr hd
    · exact fun hx ↦ hBN (b, side b) hx
  let σ : ℝ := if s then 1 else -1
  let τ : ℝ := if t then 1 else -1
  obtain ⟨T, F, hF, _, hFT, hM0, hM1, hF0, hF1⟩ :=
    abei (c false) H (c true)
      (hc false) hH (hc true) iTF σ τ
      (by cases s <;> simp [σ]) (by cases t <;> simp [τ])
      (by intro x; simpa only [side, Bool.false_eq_true, ite_false, σ, ite_div, neg_div] using hcin false x)
      (fun x ↦ (bfl false x).trans (hH0 x))
      (fun x ↦ (bfl true x).trans (hH1 x))
      (by intro x; simpa only [side, ite_true, τ, ite_div, neg_div] using hcin true x)
      (hMN false) (hMN true) (lP false) (lP true)
  refine ⟨T, F, hF, hFT.trans ?_, hM0, hM1, hF0, hF1⟩
  exact union_subset_union_left _ (union_subset_union_right _
    (SimplicialComplex.zV (K.aqj D)))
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
theorem abb3
    {X ι : Type*} [Qb X] [T2Space X]
    (e : ι → Qa X V3)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (J : SimplicialComplex ℝ P2) (hJ : J.faces.Finite)
    {A : Fin 2 → Set P2} {L d b : ℝ} (B : ∀ k, azb L d (A k))
    (ate : ∀ k, closure (B k).outer.inside ⊆ interior J.space)
    (hdis : Disjoint (closure (B 0).outer.inside) (closure (B 1).outer.inside))
    (hd : 0 < d) (oT : 4 * d < L) (hb : 0 < b) (hbd : b < d)
    (f : P2 → X) (hf : e5 e f J.space)
    (R : Set X) (hin : MapsTo f J.space R)
    (cW : ∀ x ∈ J.space, f x ∈ frontier R ↔ x ∈ frontier J.space)
    (τ : C3 → X) (hτ : e5 e τ (aeU L d))
    (hτR : τ '' aeU L d ⊆ interior R)
    (abD : ∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : Qh (4 * L)) = (w.2 : Qh (4 * L)))
    (hvalue : ∀ (k : Fin 2) (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
      f ((B k).chart ⟨aen L (by linarith) ((s : Qh (4 * L)), u),
        ax1 hd oT _ u⟩) = τ (a05 k u, s))
    (aHl : J.space ∩ f ⁻¹' (τ '' aeU L d) = A 0 ∪ A 1) :
    ∃ (H : closure (B 0).inner.inside ≃ₜ closure (B 1).inner.inside)
      (a : Fin 2 → P2 → X) (g : P2 → X),
      H.f8 ∧
      (∀ x : closure (B 0).inner.inside,
        (H x : P2) ∈ (B 1).inner.boundary ℝ ↔ (x : P2) ∈ (B 0).inner.boundary ℝ) ∧
      (∀ k, Topology.IsEmbedding (fun p : m9 L d ↦ a k p)) ∧
      (∀ k, e5 e (a k) (m9 L d)) ∧
      (∀ k, a k '' m9 L d ⊆ τ '' aeU L d) ∧
      Disjoint (a 0 '' m9 L d) (a 1 '' m9 L d) ∧
      e5 e g J.space ∧ MapsTo g J.space R ∧
      (∀ x ∈ J.space, g x ∈ frontier R ↔ x ∈ frontier J.space) ∧
      (∀ x : closure (B 0).inner.inside, g (H x) = f x) ∧
      (∀ x : closure (B 1).inner.inside, g (H.symm x) = f x) ∧
      EqOn g f (J.space \ ((B 0).outer.inside ∪ (B 1).outer.inside)) ∧
      EqOn g f (frontier J.space) ∧
      (∀ k (p : m9 L d), g ((B k).chart p) = a k p) ∧
      (∀ z ∈ A 0 ∪ A 1, ∀ w ∈ J.space, g w = g z → w = z) ∧
      g '' J.space = ((f '' closure (B 0).inner.inside ∪ f '' closure (B 1).inner.inside) ∪
        f '' (J.space \ ((B 0).outer.inside ∪ (B 1).outer.inside))) ∪
          (a 0 '' m9 L d ∪ a 1 '' m9 L d) := by
  obtain ⟨H, a, g, hH, hHb, b3x, a3w, cw0, cpw, hg, aYq, aWN,
    hout, lW, ad6, himage⟩ := abbR e lV J hJ B
      ate hdis hd oT hb hbd f hf τ hτ abD hvalue
  obtain ⟨af9, aEK, blU⟩ := abb8 J hJ B ate hdis
    H hHb f g a (τ '' aeU L d) R (fun k ↦ (b3x k).injective)
    cw0 cpw aYq aWN hout ad6 aHl hin cW hτR
  exact ⟨H, a, g, hH, hHb, b3x, a3w, cw0, cpw, hg, aEK, blU,
    aYq, aWN, hout, lW, ad6, af9, himage⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli.cwZ
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "Cyl" => Set.prod Q (Icc (-1 : ℝ) 1)
local notation "Left" => Set.prod Q (Icc (-1 : ℝ) (-(1 / 2 : ℝ)))
local notation "Right" => Set.prod Q (Icc (0 : ℝ) 1)
theorem q5g
    {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X F} {l r L d : ℝ} {A : Fin 2 → Set P2}
    {B : ∀ k, azb l r (A k)} {j : Fin 2}
    {f : P2 → X} {τ : (P2 × ℝ) → X}
    (D : cwZ (L := L) (d := d) e B j f τ)
    (hr : 0 < r) (aF5 : closure (B j.rev).outer.inside ⊆ (B j).inner.inside)
    (htrace : ∀ k (p : m9 l r),
      ((B k).chart p : P2) ∈ aac f (m9 L d) → depth l p = 0) :
    let O := aeD L (-d) \ (B j).outer.inside
    let I := closure (B j.rev).inner.inside \ interior (aeD L d)
    let K := O ∪ I
    ∃ (c : K → V2 × ℝ) (U : Set P2) (V : Set (V2 × ℝ)) (H : U ≃ₜ V),
      Function.Injective c ∧ Continuous c ∧
      (∃ J : P2 → V2 × ℝ, fF J K ∧ ∀ x : K, J x = c x) ∧
      (∀ x, D.map (c x) = f x) ∧
      (∀ x : O, c ⟨x, Or.inl x.property⟩ = (D.a0e x : V2 × ℝ)) ∧
      (∀ x : I, c ⟨x, Or.inr x.property⟩ = (D.a59 x : V2 × ℝ)) ∧
      range c = Left ∪ Right ∧ (∀ x, c x ∈ Cyl) ∧
      {v : (V2 × ℝ) × (V2 × ℝ) |
        v.1 ∈ Cyl ∧ v.2 ∈ Cyl ∧ D.map v.1 = D.map v.2 ∧ v.1 ≠ v.2} =
        (fun v : K × K ↦ (c v.1, c v.2)) ''
          {v | f v.1 = f v.2 ∧ (v.1 : P2) ≠ v.2} ∧
      aac D.map Cyl =
        c '' {x : K | ∃ y : K, f x = f y ∧ (x : P2) ≠ y} ∧
      U ⊆ K ∧ V ⊆ Cyl ∧
      IsOpen ((Subtype.val : m9 L d → P2) ⁻¹' U) ∧
      IsOpen ((Subtype.val : Cyl → V2 × ℝ) ⁻¹' V) ∧
      (∀ x : U, ∃ hx : (x : P2) ∈ K, (H x : V2 × ℝ) = c ⟨x, hx⟩) ∧
      (∀ x : U, D.map (H x) = f x) ∧
      (∀ x : K, (x : P2) ∈ aac f (m9 L d) → (x : P2) ∈ U) ∧
      aac D.map Cyl ⊆ V := by
  have hleft : Left = Set.prod Q (Icc (-1 : ℝ) (-1 / 2)) := by
    congr 2
    ring
  let a0e := D.a0e.trans (Homeomorph.setCongr hleft)
  have fvE : a0e.f8 := D.iSY.setCongr rfl hleft
  have af9 : ∀ z ∈ Set.prod Q (Icc (-1 / 2 : ℝ) 0),
      ∀ w ∈ Cyl, D.map w = D.map z → w = z := by
    have heq : Set.prod Q (Icc (-1 / 2 : ℝ) 0) =
        Set.prod Q (Icc (-(1 / 2 : ℝ)) 0) := by
      congr 2
      ring
    simpa only [heq] using D.q5G
  have h := abbC (B j) (B j.rev) hr hr aF5
    (htrace j) (htrace j.rev) D.outer D.inner a0e D.a59 fvE D.iSZ
    D.e2P D.e2Q D.q5E D.q5F
    D.kjr D.kjs D.kjp D.kjq af9
  have iSR (x) : (a0e x : V2 × ℝ) = D.a0e x := rfl
  simpa only [← hleft, iSR] using h
end PoincareMT.aY.dO.Annuli.cwZ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli.cwZ
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "Cyl" => Set.prod Q (Icc (-1 : ℝ) 1)
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
theorem q5N
    {F X ι : Type*} [Qc F] [Qe ℝ F] [Qb X]
    {e : ι → Qa X F} {l r : ℝ} {A : Fin 2 → Set P2}
    {B : ∀ k, azb l r (A k)} {j : Fin 2}
    {f : P2 → X} {τ : (P2 × ℝ) → X}
    (D : cwZ (L := 8) (d := 1) e B j f τ)
    (hA : ∀ k, A k ⊆ {p : P2 | -1 < depth 8 p ∧ depth 8 p < 1})
    (aZe : aeD 8 1 ⊆ (B j.rev).outer.inside) :
    ∃ gamma : ∀ b, Circle ≃ₜ dY6 b,
      (∀ b, fF
        (fun t : ℝ ↦ (gamma b ((32 * t : ℝ) : Circle) : V2 × ℝ)) (Icc 0 1)) ∧
      (∀ b z, D.map (gamma b z) = f (ab3 b z)) ∧
      (∀ z, ∃ hz, (gamma false z : V2 × ℝ) =
        D.a0e ⟨ab3 false z, hz⟩) ∧
      ∀ z, ∃ hz, (gamma true z : V2 × ℝ) =
        D.a59 ⟨ab3 true z, hz⟩ := by
  have kjw (z : Circle) : (ab3 false z : P2) ∈
      aeD 8 (-1) \ (B j).outer.inside := by
    have hz : depth 8 (ab3 false z : P2) = -1 := bcZ false z
    refine ⟨(a0d 8 (-1) _).mpr hz.ge, ?_⟩
    intro hh
    have h := (ehW (B j) (hA j)).2.2.1 (subset_closure hh)
    have hlt := (bgn 8 (-1) _).mp h
    linarith
  have ki1 (z : Circle) : (ab3 true z : P2) ∈
      closure (B j.rev).inner.inside \ interior (aeD 8 1) := by
    have hz : depth 8 (ab3 true z : P2) = 1 := bcZ true z
    refine ⟨subset_closure (((mTN (B j.rev) (hA j.rev)).mp
      aZe) ((a0d 8 1 _).mpr hz.ge)), ?_⟩
    intro hh
    have hlt := (bgn 8 1 _).mp hh
    linarith
  have eAI (x) : (D.a0e x).val.2 = -1 ↔ depth 8 x = -1 := by
    rw [D.kjr]
    have h := D.mT7 (D.outer.symm x)
    rw [D.outer.apply_symm_apply] at h
    exact (show ((D.outer.symm x).val.2 - 3) / 4 = -1 ↔
      (D.outer.symm x).val.2 = -1 by constructor <;> intro hh <;> linarith).trans h
  have cV4 (x) : (D.a59 x).val.2 = 1 ↔ depth 8 x = 1 := by
    rw [D.kjs]
    have h := D.mT8 (D.inner.symm x)
    rw [D.inner.apply_symm_apply] at h
    exact (show ((D.inner.symm x).val.2 + 1) / 2 = 1 ↔
      (D.inner.symm x).val.2 = 1 by constructor <;> intro hh <;> linarith).trans h
  obtain ⟨q5Q, q5R, abc0⟩ := q5O false
    D.a0e D.iSY D.e2P kjw
    (fun x hx ↦ ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩)
    (fun x hx ↦ ⟨hx.1.1, hx.1.2.1, by
      have hh : x.2 = -1 := hx.2
      change x.2 ≤ -(1 / 2 : ℝ)
      linarith⟩)
    eAI
  obtain ⟨q5S, q5T, abc1⟩ := q5O true
    D.a59 D.iSZ D.e2Q ki1
    (fun x hx ↦ ⟨hx.1, by linarith [hx.2.1], hx.2.2⟩)
    (fun x hx ↦ ⟨hx.1.1, by
      have hh : x.2 = 1 := hx.2
      change (0 : ℝ) ≤ x.2
      linarith, hx.1.2.2⟩)
    cV4
  let gamma : ∀ b, Circle ≃ₜ dY6 b := fun b ↦
    match b with
    | false => q5Q
    | true => q5S
  refine ⟨gamma, ?_, ?_, fun z ↦ ⟨kjw z, q5R z⟩,
    fun z ↦ ⟨ki1 z, q5T z⟩⟩
  · intro b
    cases b
    · exact abc0
    · exact abc1
  · intro b z
    cases b
    · change D.map (q5Q z) = _
      rw [q5R]
      exact D.kjp _
    · change D.map (q5S z) = _
      rw [q5T]
      exact D.kjq _
end PoincareMT.aY.dO.Annuli.cwZ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
theorem abbB
    {X : Type*} (J : SimplicialComplex ℝ P2) (hJ : J.faces.Finite)
    {A₀ A₁ : Set P2} {L d : ℝ}
    (B₀ : azb L d A₀) (B₁ : azb L d A₁)
    (ate : closure B₀.outer.inside ⊆ interior J.space)
    (ake : closure B₁.outer.inside ⊆ B₀.inner.inside) (hd : 0 < d)
    (H : closure B₁.inner.inside ≃ₜ closure B₀.inner.inside) (hH : H.f8)
    (f g : P2 → X) (aas : ∀ x : closure B₁.inner.inside, g (H x) = f x)
    (hout : EqOn g f (J.space \ B₀.outer.inside))
    (af9 : ∀ z ∈ A₀, ∀ w ∈ J.space, g w = g z → w = z)
    (M : asJ f J.space) (i k : M.Index)
    (cEL : (fun p : m9 L d ↦ (B₀.chart p : P2)) ''
      {p | depth L p = 0} = M.pieces i)
    (cEM : (fun p : m9 L d ↦ (B₁.chart p : P2)) ''
      {p | depth L p = 0} = M.pieces k)
    (ba4 : ∀ x ∈ A₀, x ∈ aac f J.space → x ∈ M.pieces i)
    (a5v : ∀ x ∈ A₁, x ∈ aac f J.space → x ∈ M.pieces k) :
    Nat.card (ConnectedComponents (aac g J.space)) <
      Nat.card (ConnectedComponents (aac f J.space)) := by
  obtain ⟨oL, _, a3i, _⟩ := M.abbw i k
    B₀ B₁ hd hd ake cEL cEM ba4 a5v
  obtain ⟨copy, hKS, hci, hcc, _, _, _, _, _, _, _, hnew, _⟩ :=
    q5i J hJ B₀ B₁ ate ake H hH f g
      aas hout af9
  exact M.kjc hKS oL copy hci hcc hnew i a3i
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
theorem abbq
    {X : Type*} (J : SimplicialComplex ℝ P2) (hJ : J.faces.Finite)
    {A₀ A₁ : Set P2} {L d : ℝ}
    (B₀ : azb L d A₀) (B₁ : azb L d A₁)
    (ate : closure B₀.outer.inside ⊆ interior J.space)
    (ake : closure B₁.outer.inside ⊆ B₀.inner.inside) (hd : 0 < d)
    (H : closure B₁.inner.inside ≃ₜ closure B₀.inner.inside) (hH : H.f8)
    (f g : P2 → X) (aas : ∀ x : closure B₁.inner.inside, g (H x) = f x)
    (hout : EqOn g f (J.space \ B₀.outer.inside))
    (af9 : ∀ z ∈ A₀, ∀ w ∈ J.space, g w = g z → w = z)
    (iG : Set X) (hpre : J.space ∩ f ⁻¹' iG = A₀ ∪ A₁)
    (hgA : g '' A₀ ⊆ iG)
    (ba4 : ∀ p : m9 L d,
      (B₀.chart p : P2) ∈ aac f J.space → depth L p = 0)
    (a5v : ∀ p : m9 L d,
      (B₁.chart p : P2) ∈ aac f J.space → depth L p = 0) :
    let K := closure B₁.inner.inside ∪ (J.space \ B₀.outer.inside)
    ∃ (copy : K → P2) (U V : Set P2) (F : U ≃ₜ V),
      K ⊆ J.space ∧ Function.Injective copy ∧ Continuous copy ∧
      (∃ p : P2 → P2, fF p K ∧ ∀ x : K, p x = copy x) ∧
      (∀ x, copy x ∈ J.space) ∧ (∀ x, g (copy x) = f x) ∧
      (∀ x, copy x ∈ frontier J.space ↔ (x : P2) ∈ frontier J.space) ∧
      {v : P2 × P2 | v.1 ∈ J.space ∧ v.2 ∈ J.space ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} =
        (fun v : K × K ↦ (copy v.1, copy v.2)) ''
          {v | f v.1 = f v.2 ∧ (v.1 : P2) ≠ v.2} ∧
      aac g J.space =
        copy '' {x : K | ∃ y : K, f x = f y ∧ (x : P2) ≠ y} ∧
      U ⊆ K ∧ V ⊆ J.space ∧
      IsOpen ((Subtype.val : J.space → P2) ⁻¹' U) ∧
      IsOpen ((Subtype.val : J.space → P2) ⁻¹' V) ∧
      (∀ x : U, ∃ hx : (x : P2) ∈ K, (F x : P2) = copy ⟨x, hx⟩) ∧
      (∀ x : U, g (F x) = f x) ∧
      (∀ x : K, (x : P2) ∈ aac f J.space → (x : P2) ∈ U) ∧
      aac g J.space ⊆ V := by
  dsimp only
  let K := closure B₁.inner.inside ∪ (J.space \ B₀.outer.inside)
  let Band := closure B₀.outer.inside \ B₁.inner.inside
  obtain ⟨copy, hKS, hci, hcc, gUM, duh, bJs, _, _, hcover, hrel, hnew, hPL⟩ :=
    q5i J hJ B₀ B₁ ate ake H hH f g
      aas hout af9
  have hK : IsCompact K := hPL.choose_spec.1.isCompact
  have hA : IsClosed A₀ := B₀.bwT.symm.choose_spec.1.isCompact.isClosed
  obtain ⟨abbr, e2R, kO⟩ := abbs
    (S := J.space) B₀ B₁ hd hd ba4 a5v
  have hAB : A₀ ∪ A₁ ⊆ Band := by
    intro x hx
    rcases hx with hx | hx
    · refine ⟨(B₀.carrier.subset hx).1, ?_⟩
      intro hh
      exact (B₀.carrier.subset hx).2
        (ake (subset_closure (B₁.nested (subset_closure hh))))
    · exact ⟨subset_closure (B₀.nested (subset_closure (ake (B₁.carrier.subset hx).1))),
        (B₁.carrier.subset hx).2⟩
  have kS : ∀ x : K, copy x ∈ A₀ → (x : P2) ∈ Band := by
    intro x hx
    have abbt : f x ∈ iG := (duh x) ▸ hgA (mem_image_of_mem g hx)
    exact hAB (hpre.subset ⟨hKS x.property, abbt⟩)
  obtain ⟨U, V, F, hUK, hVS, hU, hV, hF, eDf, an4, dr5⟩ :=
    iSI hKS hK abbr hA copy hci hcc gUM duh
      e2R hcover.symm.subset kS
      (fun x hx hb ↦ disjoint_left.mp kO ⟨x.property, hx⟩ hb) hnew
  exact ⟨copy, U, V, F, hKS, hci, hcc, hPL, gUM, duh, bJs, hrel, hnew,
    hUK, hVS, hU, hV, hF, eDf, an4, dr5⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem anD.f9r
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qb X] {S : Set E}
    {e : ι → Qa X V3} {f : E → X} {R : Set X}
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) (p : D.sample → ℝ × V3) (hp : p ∈ D.axis.vertices) :
    (D.inverse p : X) ∈ interior D.core := by
  apply D.bEi
  obtain ⟨a, ha, hap⟩ := D.cw2.subset (D.axis.vertices_subset_space hp)
  refine ⟨a, ha, ?_⟩
  exact (D.bgq _ (D.inverse p).property _
    ((D.aTX p (D.complex.vertices_subset_space (D.aKw hp))).trans hap.symm)).symm
theorem anD.cV5
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qb X] {S : Set E}
    {e : ι → Qa X V3} {f : E → X} {R : Set X}
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) [Fintype D.complex.faces]
    (p : D.sample → ℝ × V3) (hp : p ∈ D.axis.vertices) :
    (D.complex.m6 {p}).space ⊆ (D.complex.jZ p).space := by
  intro z hz
  obtain ⟨s, hs, hzs⟩ := mem_space_iff.mp hz
  obtain ⟨t, ht, hst⟩ := D.complex.bHa (D.aKw hp) hs
  exact (D.complex.jZ p).convexHull_subset_space ht (hst hzs)
open Classical in
set_option maxHeartbeats 800000 in
theorem anD.f9n
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] {S : Set E}
    {e : ι → OpenPartialHomeomorph X V3} {f : E → X} {R : Set X}
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) [Fintype D.complex.faces]
    (lP : D.core ⊆ interior R)
    (p : D.sample → ℝ × V3) (hp : p ∈ D.axis.vertices)
    {x y : E} (C : arZ e f S R x y)
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ p).space C.chart.source)
    (n8 : (D.complex.jZ p).n9 (fun z ↦ C.chart (D.inverse z)))
    (mJ : ∀ z ∈ (D.complex.jZ p).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0) :
    let V := D.complex.m6 {p}
    let Z := V.space ∩ D.axis.space
    let bZ := Z ∩ (V.link p).space
    c8 ℝ Z bZ ∧
      ∀ (j : Fin 2) (b : Bool),
        let F := {z | z ∈ V.space ∧ C.chart (D.inverse z) j.castSucc = 0 ∧
          if b then 0 ≤ C.chart (D.inverse z) j.rev.castSucc
          else C.chart (D.inverse z) j.rev.castSucc ≤ 0}
        let O := F ∩ (V.link p).space
        c8 P2 F (Z ∪ O) ∧ c8 ℝ O bZ := by
  classical
  let V := D.complex.m6 {p}
  have aJo : p ∈ (D.complex.jZ p).space := by
    apply (D.complex.jZ p).vertices_subset_space
    exact ⟨D.aKw hp, by simpa using (show {p} ∈ D.complex.faces from D.aKw hp)⟩
  have hpzero := (mJ p aJo).mp (D.axis.vertices_subset_space hp)
  have aom : ∀ j : Fin 2, C.chart (D.inverse p) j.castSucc = 0 := by
    intro j
    fin_cases j
    · exact hpzero.2.1
    · exact hpzero.2.2
  have ad5 := q56 D.complex D.homeomorph D.inverse
    D.aU4 p (D.aKw hp) (D.f9r p hp) C.chart
    (by convert hC using 1; congr 3; exact Subsingleton.elim _ _)
    (by convert n8 using 1; congr 2; exact Subsingleton.elim _ _) aom
  have hZ : {z | z ∈ V.space ∧ C.chart (D.inverse z) 0 = 0 ∧
      C.chart (D.inverse z) 1 = 0} = V.space ∩ D.axis.space := by
    ext z
    constructor
    · rintro ⟨hz, hz0, hz1⟩
      exact ⟨hz, (mJ z (D.cV5 p hp hz)).mpr
        ⟨interior_subset (lP (D.inverse z).property), hz0, hz1⟩⟩
    · rintro ⟨hz, ha⟩
      exact ⟨hz, ((mJ z (D.cV5 p hp hz)).mp ha).2⟩
  dsimp only at ad5 ⊢
  dsimp only [V] at hZ
  convert ad5 using 1 <;> simp only [← hZ]
  · apply Iff.of_eq
    congr 12
    exact Subsingleton.elim _ _
  · apply forall_congr'
    intro j
    apply forall_congr'
    intro b
    apply Iff.of_eq
    congr 12 <;> exact Subsingleton.elim _ _
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem anD.mU0
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f : P2 → X} {R : Set X}
    {S : Set P2} {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) (hself : old.mate i = i) (lP : D.core ⊆ interior R)
    {n : ℕ} (t : Fin (n + 3) → ℝ) (ht : StrictMono t)
    (L : Fin (n + 2) → SimplicialComplex ℝ (D.sample → ℝ × V3))
    (hL : ∀ k, (L k).faces.Finite) (hLK : ∀ k, (L k).space ⊆ D.complex.space)
    (x y : Fin (n + 2) → P2) (C : ∀ k, arZ e f S R (x k) (y k))
    (hLC : ∀ k, MapsTo (fun z ↦ (D.inverse z : X)) (L k).space (C k).chart.source)
    (sigma : P2 × ℝ → (D.sample → ℝ × V3))
    (oO : ∀ k : Fin (n + 2), fF sigma
      (oN ×ˢ Icc (t k.castSucc) (t k.succ)))
    (himage : ∀ k, MapsTo sigma
      (oN ×ˢ Icc (t k.castSucc) (t k.succ)) (L k).space)
    (label : Fin (n + 2) → Equiv.Perm (Fin 2))
    (aae : ∀ k j z, z ∈ oN ×ˢ Icc (t k.castSucc) (t k.succ) →
      ((C k).chart (D.inverse (sigma z)) (label k j).castSucc = 0 ↔
        z.1 ∈ alP j))
    (closing : anl)
    (abD : ∀ z w : ↥(oN ×ˢ Icc (t 0) (t (Fin.last (n + 2)))),
      sigma z = sigma w ↔ z = w ∨
        ((z : P2 × ℝ).2 = t 0 ∧ (w : P2 × ℝ).2 = t (Fin.last (n + 2)) ∧
          closing.linear (z : P2 × ℝ).1 = (w : P2 × ℝ).1) ∨
        ((w : P2 × ℝ).2 = t 0 ∧ (z : P2 × ℝ).2 = t (Fin.last (n + 2)) ∧
          closing.linear (w : P2 × ℝ).1 = (z : P2 × ℝ).1))
    (mJ : ∀ z ∈ oN ×ˢ Icc (t 0) (t (Fin.last (n + 2))),
      sigma z ∈ D.axis.space ↔ z.1 = (0, 0))
    (cpJ : (fun s => sigma ((0, 0), s)) '' Icc (t 0) (t (Fin.last (n + 2))) = D.axis.space)
    {m : ℕ} (P : Polygon P2 (m + 3)) (hP : P.vH)
    (amM : Function.Injective P) (hPs : P.boundary ℝ = old.pieces i) :
    closing.swap = true ∧ closing.sign 0 = closing.sign 1 ∧
    ∃ phi : Fin 2 → P2 → P2,
      (∀ j, fF (phi j)
        (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))))) ∧
      (∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) →
        phi j z ∈ S ∧ f (phi j z) = (D.inverse (sigma (avw j z)) : X) ∧
          D.graph (f (phi j z)) = sigma (avw j z)) ∧
      (S ∩ f ⁻¹' ((fun z => (D.inverse (sigma z) : X)) ''
        (oN ×ˢ Icc (t 0) (t (Fin.last (n + 2))))) =
        ⋃ j, phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))))) ∧
      (∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) →
        (phi j z ∈ old.pieces i ↔ z.1 = 0)) ∧
      (∀ j u, u ∈ Icc (-1 : ℝ) 1 →
        phi j (u, t 0) = phi (closing.index j)
          ((if closing.sign j.rev then u else -u), t (Fin.last (n + 2)))) ∧
      (∀ j k z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) →
        ∀ w, w ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) →
        (phi j z = phi k w ↔ (j = k ∧ z = w) ∨
          (z.2 = t 0 ∧ w.2 = t (Fin.last (n + 2)) ∧ k = closing.index j ∧
            w.1 = (if closing.sign j.rev then z.1 else -z.1)) ∨
          (w.2 = t 0 ∧ z.2 = t (Fin.last (n + 2)) ∧ j = closing.index k ∧
            z.1 = (if closing.sign k.rev then w.1 else -w.1)))) ∧
      ((⋃ j, phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))))) ∩
        aac f S) = old.pieces i := by
  obtain ⟨phi, hPL, hvalue, _hbranch, hsep, oL, hunique⟩ :=
    D.kjK lP t ht L hL hLK x y C hLC sigma oO himage label aae
  have hab : t 0 < t (Fin.last (n + 2)) := ht (by change 0 < n + 2; omega)
  have bzc (z : P2) (hz : z ∈ oN) :
      sigma (z, t 0) = sigma (closing.linear z, t (Fin.last (n + 2))) :=
    (abD ⟨(z, t 0), hz, le_rfl, hab.le⟩
      ⟨(closing.linear z, t (Fin.last (n + 2))), (closing.e2W z).mp hz, hab.le, le_rfl⟩).mpr
        (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  have lZ := kjL f
    (fun z => (D.inverse z : X)) sigma hab closing bzc phi hPL
      (fun j z hz => (hvalue j z hz).1) (fun j z hz => (hvalue j z hz).2.1) hunique
  have aeG := D.iTv hself sigma mJ phi hvalue
  have hcover := D.mVf hself sigma mJ cpJ phi hvalue oL
  have hzero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have mVi := mVg sigma hab closing abD phi (D.graph ∘ f)
    (fun j s hs => by simpa [aVY] using (hvalue j (0, s) ⟨hzero, hs⟩).2.2)
    (fun j s hs => hsep j (0, s) ⟨hzero, hs⟩)
    (fun j => by simpa using lZ j 0 hzero)
  have hswap : closing.swap = true := q6s closing hab
    (fun j s => phi j (0, s))
    (fun j => (hPL j).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs => ⟨hzero, hs⟩))
    (old.pieces i) (old.cwY i).isPreconnected
    (by simpa [Set.iUnion_fin_add_one_eq_iUnion_succ] using hcover.symm)
    (fun j k s hs v hv => by simpa only [Subtype.mk.injEq] using mVi j k ⟨s, hs⟩ ⟨v, hv⟩)
  have hinj := kjM sigma closing abD phi (D.graph ∘ f)
    (fun j z hz => (hvalue j z hz).2.2)
  have hsign : closing.sign 0 = closing.sign 1 := by
    rcases abdd P hP amM (by norm_num) hab
      phi hPL hinj (by simpa only [hPs] using aeG) closing lZ with h | h
    · have hh := congrArg anl.swap h
      rw [hswap] at hh
      cases hh
    · exact h.2
  have htrace : ((⋃ j, phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))))) ∩
      aac f S) = old.pieces i := by
    ext w
    constructor
    · rintro ⟨hw, iTw⟩
      obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp hw
      by_cases hzero : z.1 = 0
      · exact (aeG j z hz).mpr hzero
      · obtain ⟨_, v, hv, hfv, hne⟩ := iTw
        have heq := hunique j z hz hzero v hv (hfv.symm.trans (hvalue j z hz).2.1)
        exact (hne heq.symm).elim
    · intro hw
      obtain ⟨j, s, hs, hsw⟩ := mem_iUnion.mp (hcover.symm.subset hw)
      exact ⟨mem_iUnion.mpr ⟨j, (0, s), ⟨hzero, hs⟩, hsw⟩, old.aDw i hw⟩
  exact ⟨hswap, hsign, phi, hPL, hvalue, oL, aeG, lZ,
    kjH sigma closing abD phi (D.graph ∘ f)
      (fun j z hz => (hvalue j z hz).2.2) hsep lZ, htrace⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
private theorem abdb
    {E : Type*} [Qb E] {U V A B : Set E}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (f2w : A.Nonempty) (eX5 : B.Nonempty)
    (hU : IsConnected U) (hV : IsPreconnected V) (hcover : U ∪ V = A ∪ B) :
    (U = A ∧ V = B) ∨ (U = B ∧ V = A) := by
  have hcase {A B : Set E} (hA : IsClosed A) (hB : IsClosed B)
      (hAB : Disjoint A B) (eX5 : B.Nonempty) (hc : U ∪ V = A ∪ B)
      (hUA : (U ∩ A).Nonempty) : U = A ∧ V = B := by
    have hsub := gUY hA hB hAB hU.isPreconnected
      (subset_union_left.trans hc.subset) hUA
    obtain ⟨y, hy⟩ := eX5
    have hyV : y ∈ V := by
      rcases hc.symm.subset (Or.inr hy) with h | h
      · exact (disjoint_left.mp hAB (hsub h) hy).elim
      · exact h
    exact q6p hA hB hAB hU.isPreconnected hV hc
      hUA ⟨y, hyV, hy⟩
  obtain ⟨x, hx⟩ := hU.nonempty
  rcases hcover.subset (Or.inl hx) with hxA | hxB
  · exact Or.inl (hcase hA hB hAB eX5 hcover ⟨x, hx, hxA⟩)
  · exact Or.inr (hcase hB hA hAB.symm f2w
      (hcover.trans (union_comm _ _)) ⟨x, hx, hxB⟩)
theorem asJ.abdc
    {E X : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] {f : E → X} {S : Set E}
    (old : asJ f S) (i : old.Index) (avi : old.mate i ≠ i)
    {a b : ℝ} (hab : a < b) (phi : Fin 2 → (ℝ × ℝ) → E)
    (hcont : ∀ j, ContinuousOn (fun s ↦ phi j (0, s)) (Icc a b))
    (hcover : (⋃ j, (fun s ↦ phi j (0, s)) '' Icc a b) =
      old.pieces i ∪ old.pieces (old.mate i))
    (aeG : ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      (phi j z ∈ old.pieces i ∪ old.pieces (old.mate i) ↔ z.1 = 0))
    (closing : anl)
    (lZ : ∀ j, phi j (0, a) = phi (closing.index j) (0, b)) :
    closing.swap = false ∧ ∃ label : Equiv.Perm (Fin 2),
      (∀ j, (fun s ↦ phi j (0, s)) '' Icc a b =
        if label j = 0 then old.pieces i else old.pieces (old.mate i)) ∧
      ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
        (phi j z ∈ (if label j = 0 then old.pieces i else old.pieces (old.mate i)) ↔
          z.1 = 0) := by
  classical
  let U := fun j ↦ (fun s ↦ phi j (0, s)) '' Icc a b
  have hdis : Disjoint (old.pieces i) (old.pieces (old.mate i)) :=
    old.disjoint avi.symm
  have hconn (j : Fin 2) : IsConnected (U j) :=
    (isConnected_Icc hab.le).image _ (hcont j)
  have hc : U 0 ∪ U 1 = old.pieces i ∪ old.pieces (old.mate i) := by
    have hu : U 0 ∪ U 1 = ⋃ j, U j := by
      ext x
      constructor
      · rintro (hx | hx)
        · exact mem_iUnion.mpr ⟨0, hx⟩
        · exact mem_iUnion.mpr ⟨1, hx⟩
      · intro hx
        obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        fin_cases j
        · exact Or.inl hj
        · exact Or.inr hj
    exact hu.trans hcover
  have hcases := abdb
    (old.f9f i).isClosed (old.f9f (old.mate i)).isClosed
    hdis (old.cwY i).nonempty (old.cwY (old.mate i)).nonempty
    (hconn 0) (hconn 1).isPreconnected hc
  have dIz : Disjoint (U 0) (U 1) := by
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simpa only [h0, h1] using hdis
    · simpa only [h0, h1] using hdis.symm
  have hswap : closing.swap = false := by
    cases hs : closing.swap with
    | false => rfl
    | true =>
      have heq : phi 0 (0, a) = phi 1 (0, b) := by
        simpa [anl.index, aGw, hs] using lZ 0
      exact (disjoint_left.mp dIz ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩
        ⟨b, ⟨hab.le, le_rfl⟩, heq.symm⟩).elim
  have agN : ∃ label : Equiv.Perm (Fin 2), ∀ j,
      U j = if label j = 0 then old.pieces i else old.pieces (old.mate i) := by
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · refine ⟨Equiv.refl _, ?_⟩
      intro j
      fin_cases j
      · simpa using h0
      · simpa using h1
    · refine ⟨Equiv.swap 0 1, ?_⟩
      intro j
      fin_cases j <;> simp_all
  obtain ⟨label, hl⟩ := agN
  refine ⟨hswap, label, hl, ?_⟩
  intro j z hz
  constructor
  · intro h
    apply (aeG j z hz).mp
    split_ifs at h with he
    · exact Or.inl h
    · exact Or.inr h
  · intro hz0
    rw [← hl j]
    exact ⟨z.2, hz.2, congrArg (phi j) (Prod.ext hz0.symm rfl)⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem anM.aa7D
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
    (old : anM e f R) (hf : e5 e f D2)
    (he : j3 e R) (hin : MapsTo f D2 R)
    (cW : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2) :
    ∃ (g : V2 → X) (model : anM e g R),
      e5 e g D2 ∧ MapsTo g D2 R ∧ EqOn g f Q2 ∧
      (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
      aQS g D2 Q2 ≤ aQS f D2 Q2 ∧
      aTY g D2 Q2 ≤ aTY f D2 Q2 ∧
      ∀ i, Disjoint (model.pieces i) Q2 → model.mate i = i := by
  classical
  generalize hn : aTY f D2 Q2 = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hself : ∀ i, Disjoint (old.pieces i) Q2 → old.mate i = i
    · exact ⟨f, old, hf, hin, fun _ _ => rfl, cW, le_rfl, hn.le, hself⟩
    push Not at hself
    obtain ⟨i, hQ, hi⟩ := hself
    have am5 : ∃ (m : ℕ) (P : Polygon V2 (m + 3)), Function.Injective P ∧
        P.vH ∧ P.boundary ℝ = old.pieces i := by
      rcases old.models i with hb | ⟨m, P, hPi, hP, hPs, _⟩
      · obtain ⟨x, hx, hxQ⟩ := (old.fwn i).mp hb
        exact (disjoint_left.mp hQ hx hxQ).elim
      · exact ⟨m, P, hPi, hP, hPs⟩
    obtain ⟨m, P, hPi, hP, hPs⟩ := am5
    obtain ⟨g, hg, hgR, hgr, blU, fq, clG, ⟨model⟩⟩ :=
      old.q9U hf he hin cW i hi P hP hPi hPs hQ
    obtain ⟨g', iR2, hg', iR0, mSd, iR1, bFu, h5t, abke⟩ :=
      ih (aTY g D2 Q2) (hn ▸ clG) model hg hgR blU rfl
    exact ⟨g', iR2, hg', iR0, mSd.trans hgr, iR1,
      bFu.trans fq, h5t.trans (hn ▸ clG.le), abke⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.ax3
local notation "P2" => (ℝ × ℝ)
variable {E : Type*} [Qc E] [Qe ℝ E]
  [FiniteDimensional ℝ E] (J : ax3 E)
theorem abjj :
    ∃ H : oN ≃ₜ J.disk, H.f8 ∧
      (∀ b c (x : oN),
        (x : P2) ∈ ahI b c ↔ (H x : E) ∈ J.quarter b c) ∧
      (∀ j (x : oN), (x : P2) ∈ alP j ↔ (H x : E) ∈ J.axis j) ∧
      (H ⟨(0, 0), mem_iUnion.mpr ⟨false, mem_iUnion.mpr ⟨false, dJa⟩⟩⟩ : E) =
        J.center ∧
      ∀ j b, (H ⟨aoj j b,
        axu j b (right_mem_segment ℝ _ _)⟩ : E) = J.endpoint j b := by
  classical
  obtain ⟨er, f, her, hf, eiz, gax, aYq, aWN⟩ := J.abjA
  have dhp (b c : Bool) : afy 0 c ⊆ ahI b c :=
    fun _ hx => (bgr b c).1 (Or.inr (Or.inl hx))
  have dZs (b c : Bool) : afy 1 b ⊆ ahI b c :=
    fun _ hx => (bgr b c).1 (Or.inr (Or.inr hx))
  have e3u (b c : Bool) : J.radius 0 c ⊆ J.quarter b c :=
    fun _ hx => (J.iU8 b c).1 (Or.inr (Or.inl hx))
  have e3v (b c : Bool) : J.radius 1 b ⊆ J.quarter b c :=
    fun _ hx => (J.iU8 b c).1 (Or.inr (Or.inr hx))
  have gay (b c : Bool) (x : ahI b c) :
      (x : P2) ∈ afy 0 c ↔ (f b c x : E) ∈ J.radius 0 c :=
    (f b c).aH0 (er 0 c) (dhp b c) (e3u b c)
      (fun z => Subtype.ext (aYq b c z)) x
  have gaz (b c : Bool) (x : ahI b c) :
      (x : P2) ∈ afy 1 b ↔ (f b c x : E) ∈ J.radius 1 b :=
    (f b c).aH0 (er 1 b) (dZs b c) (e3v b c)
      (fun z => Subtype.ext (aWN b c z)) x
  have dzJ (b c : Bool) : (0, 0) ∈ ahI b c :=
    dhp b c (left_mem_segment ℝ _ _)
  have dZu (b c : Bool) : (f b c ⟨(0, 0), dzJ b c⟩ : E) = J.center :=
    (aYq b c ⟨(0, 0), left_mem_segment ℝ _ _⟩).trans
      ((eiz 0 c ⟨(0, 0), left_mem_segment ℝ _ _⟩).mpr rfl)
  have eiA (b c : Bool) (x : ahI b c) :
      (x : P2) = (0, 0) ↔ (f b c x : E) = J.center := by
    constructor
    · intro hx
      exact (congrArg (fun z : ahI b c => (f b c z : E))
        (show x = ⟨(0, 0), dzJ b c⟩ from Subtype.ext hx)).trans (dZu b c)
    · intro hx
      exact congrArg Subtype.val ((f b c).injective (Subtype.ext (hx.trans (dZu b c).symm)))
  have adq (u v : Bool × Bool) (x : ahI u.1 u.2) :
      (x : P2) ∈ ahI v.1 v.2 ↔ (f u.1 u.2 x : E) ∈ J.quarter v.1 v.2 := by
    rcases u with ⟨b, c⟩
    rcases v with ⟨b', c'⟩
    dsimp only at x ⊢
    by_cases hb : b = b'
    · subst b'
      by_cases hc : c = c'
      · subst c'
        exact iff_of_true x.property (f b c x).property
      · have hn : c' = !c := Bool.eq_not_of_ne (Ne.symm hc)
        subst c'
        have hs : (x : P2) ∈ ahI b (!c) ↔ (x : P2) ∈ afy 1 b := by
          rw [← eiB b c]
          simp only [mem_inter_iff, x.property, true_and]
        have ht : (f b c x : E) ∈ J.quarter b (!c) ↔ (f b c x : E) ∈ J.radius 1 b := by
          rw [← (J.mXV b c).1]
          simp only [mem_inter_iff, (f b c x).property, true_and]
        exact hs.trans ((gaz b c x).trans ht.symm)
    · have hn : b' = !b := Bool.eq_not_of_ne (Ne.symm hb)
      subst b'
      by_cases hc : c = c'
      · subst c'
        have hs : (x : P2) ∈ ahI (!b) c ↔ (x : P2) ∈ afy 0 c := by
          rw [← eiC b c]
          simp only [mem_inter_iff, x.property, true_and]
        have ht : (f b c x : E) ∈ J.quarter (!b) c ↔ (f b c x : E) ∈ J.radius 0 c := by
          rw [← (J.mXV b c).2.1]
          simp only [mem_inter_iff, (f b c x).property, true_and]
        exact hs.trans ((gay b c x).trans ht.symm)
      · have hn : c' = !c := Bool.eq_not_of_ne (Ne.symm hc)
        subst c'
        have hs : (x : P2) ∈ ahI (!b) (!c) ↔ (x : P2) = (0, 0) := by
          rw [← mem_singleton_iff, ← e3w b c]
          simp only [mem_inter_iff, x.property, true_and]
        have ht : (f b c x : E) ∈ J.quarter (!b) (!c) ↔ (f b c x : E) = J.center := by
          rw [← mem_singleton_iff, ← (J.mXV b c).2.2]
          simp only [mem_inter_iff, (f b c x).property, true_and]
        exact hs.trans ((eiA b c x).trans ht.symm)
  have hagree (u v : Bool × Bool) (x : P2)
      (hx : x ∈ ahI u.1 u.2) (hy : x ∈ ahI v.1 v.2) :
      (f u.1 u.2 ⟨x, hx⟩ : E) = f v.1 v.2 ⟨x, hy⟩ := by
    rcases u with ⟨b, c⟩
    rcases v with ⟨b', c'⟩
    dsimp only at hx hy ⊢
    by_cases hb : b = b'
    · subst b'
      by_cases hc : c = c'
      · subst c'
        rfl
      · have hn : c' = !c := Bool.eq_not_of_ne (Ne.symm hc)
        subst c'
        have hr : x ∈ afy 1 b := (eiB b c).subset ⟨hx, hy⟩
        exact (aWN b c ⟨x, hr⟩).trans (aWN b (!c) ⟨x, hr⟩).symm
    · have hn : b' = !b := Bool.eq_not_of_ne (Ne.symm hb)
      subst b'
      by_cases hc : c = c'
      · subst c'
        have hr : x ∈ afy 0 c := (eiC b c).subset ⟨hx, hy⟩
        exact (aYq b c ⟨x, hr⟩).trans (aYq (!b) c ⟨x, hr⟩).symm
      · have hn : c' = !c := Bool.eq_not_of_ne (Ne.symm hc)
        subst c'
        have hz : x = (0, 0) := (e3w b c).subset ⟨hx, hy⟩
        exact ((eiA b c ⟨x, hx⟩).mp hz).trans
          ((eiA (!b) (!c) ⟨x, hy⟩).mp hz).symm
  obtain ⟨G, hG, cDx⟩ := Homeomorph.cwF
    (fun u : Bool × Bool => ahI u.1 u.2)
    (fun u : Bool × Bool => J.quarter u.1 u.2)
    (fun u => f u.1 u.2) (fun u => hf u.1 u.2) adq hagree
  have axH : (⋃ u : Bool × Bool, ahI u.1 u.2) = oN := by
    ext x
    simp only [oN, mem_iUnion, Prod.exists]
  have bGD : (⋃ u : Bool × Bool, J.quarter u.1 u.2) = J.disk := by
    calc
      (⋃ u : Bool × Bool, J.quarter u.1 u.2) = ⋃ b, ⋃ c, J.quarter b c := by
        ext x
        simp only [mem_iUnion, Prod.exists]
      _ = J.disk := J.abjz
  let H : oN ≃ₜ J.disk :=
    (Homeomorph.setCongr axH.symm).trans (G.trans (Homeomorph.setCongr bGD))
  have hH : H.f8 := hG.setCongr axH bGD
  have br1 (b c : Bool) (x : ahI b c) :
      (H ⟨x, mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨c, x.property⟩⟩⟩ : E) = f b c x := cDx (b, c) x
  have czB (j : Fin 2) (b : Bool) (x : afy j b) :
      (H ⟨x, axu j b x.property⟩ : E) = er j b x := by
    fin_cases j
    · exact (br1 false b ⟨x, dhp false b x.property⟩).trans (aYq false b x)
    · exact (br1 b false ⟨x, dZs b false x.property⟩).trans (aWN b false x)
  have q9C (j : Fin 2) (b : Bool) (x : oN) :
      (x : P2) ∈ afy j b ↔ (H x : E) ∈ J.radius j b :=
    H.aH0 (er j b) (axu j b)
      (fun _ hz => (J.dZa j b hz).1) (fun z => Subtype.ext (czB j b z)) x
  refine ⟨H, hH, ?_, ?_, ?_, ?_⟩
  · intro b c x
    exact H.aH0 (f b c)
      (fun _ hz => mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨c, hz⟩⟩)
      (fun _ hz => hz.1) (fun z => Subtype.ext (br1 b c z)) x
  · intro j x
    change (x : P2) ∈ afy j false ∪ afy j true ↔ (H x : E) ∈ J.axis j
    rw [show J.axis j = J.radius j false ∪ J.radius j true from J.iTr j]
    exact or_congr (q9C j false x) (q9C j true x)
  · exact (br1 false false ⟨(0, 0), dJa⟩).trans (dZu false false)
  · intro j b
    exact (czB j b ⟨aoj j b, right_mem_segment ℝ _ _⟩).trans
      ((gax j b ⟨aoj j b, right_mem_segment ℝ _ _⟩).mpr rfl)
end PoincareMT.aY.dO.ax3
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology wZ dO
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
theorem kjD (closing : anl)
    (a b L d : ℝ) (hab : a < b) (hL : 0 < L) (hd : 0 < d)
    (j : Fin 2) (u s : ℝ) :
    c5w closing a b L d hab hL hd
        ((u, if j = 0 then u else -u), s) =
      avw j
        ((if j = 0 then (if closing.sign 0 then u / d else -(u / d)) else u / d),
          a + (b - a) / (2 * L) * s) := by
  fin_cases j <;> cases hs : closing.sign 0 <;>
    ext <;> simp [mXL, kkF,
      anl.gVy, anl.fwh,
      anl.ddV, gVz,
      aVY, hs, smul_eq_mul, div_eq_inv_mul] <;> ring
theorem mUV
    {X E : Type*} (f : V2 → X) (inverse : E → X) (sigma : P2 × ℝ → E)
    (closing : anl) (hswap : closing.swap = true)
    (hsign : closing.sign 0 = closing.sign 1)
    {a b L d : ℝ} (hab : a < b) (hd : 0 < d) (oT : 4 * d < L)
    (phi : Fin 2 → P2 → V2)
    (hPL : ∀ j, fF (phi j) (Icc (-1 : ℝ) 1 ×ˢ Icc a b))
    (hvalue : ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      f (phi j z) = inverse (sigma (avw j z)))
    (lZ : ∀ j u, u ∈ Icc (-1 : ℝ) 1 → phi j (u, a) = phi (closing.index j)
      ((if closing.sign j.rev then u else -u), b))
    (abD : ∀ j k z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      ∀ w, w ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      (phi j z = phi k w ↔ (j = k ∧ z = w) ∨
        (z.2 = a ∧ w.2 = b ∧ k = closing.index j ∧
          w.1 = (if closing.sign j.rev then z.1 else -z.1)) ∨
        (w.2 = a ∧ z.2 = b ∧ j = closing.index k ∧
          z.1 = (if closing.sign k.rev then w.1 else -w.1))))
    (A : Set V2)
    (mJ : ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b → (phi j z ∈ A ↔ z.1 = 0)) :
    ∃ c : m9 L d ≃ₜ (⋃ j, phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b)),
      c.f8 ∧ c.symm.f8 ∧
      (∀ s ∈ Icc 0 (4 * L), ∀ u : Icc (-d) d,
        f (c ⟨aen L (by linarith) ((s : Qh (4 * L)), u),
          _root_.dO.ax1 hd oT _ u⟩) =
        if s ≤ 2 * L then
          dJg closing a b L d hab (by linarith) hd (inverse ∘ sigma) ((u, u), s)
        else
          dJg closing a b L d hab (by linarith) hd (inverse ∘ sigma)
            ((u, -u), s - 2 * L)) ∧
      ∀ p : m9 L d, (c p : V2) ∈ A ↔ depth L p = 0 := by
  have hL : 0 < L := by linarith
  have hab2 : a < 2 * b - a := by linarith
  have ajv (j : Fin 2) : closing.sign j = closing.sign 0 := by
    fin_cases j
    · rfl
    · exact hsign.symm
  have iTm : ∀ u ∈ Icc (-1 : ℝ) 1,
      phi 1 (u, a) = phi 0 ((if closing.sign 0 then u else -u), b) := by
    intro u hu
    simpa [anl.index, aGw, hswap, Fin.rev] using lZ 1 u hu
  have bPQ := abD
  simp only [anl.index, aGw, hswap, if_true, ajv] at bPQ
  let psi := cEQ (closing.sign 0) a b phi
  have aad : fF psi (Icc (-1 : ℝ) 1 ×ˢ Icc a (2 * b - a)) :=
    q59 (closing.sign 0) hab phi hPL iTm
  obtain ⟨c, hc, _hci, ccw⟩ := kjC hd oT hab2 psi aad
    (q6a (closing.sign 0) hab phi bPQ)
  have himage : psi '' (Icc (-1 : ℝ) 1 ×ˢ Icc a (2 * b - a)) =
      ⋃ j, phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b) := by
    rw [q6b (closing.sign 0) hab phi iTm]
    simp [Set.iUnion_fin_add_one_eq_iUnion_succ]
  let c' := c.trans (Homeomorph.setCongr himage)
  have hc' : c'.f8 := hc.setCongr rfl himage
  have hratio : (2 * b - a - a) / (4 * L) = (b - a) / (2 * L) := by
    field_simp
    ring
  have hval (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d) :
      (c' ⟨aen L hL ((s : Qh (4 * L)), u),
        _root_.dO.ax1 hd oT _ u⟩ : V2) =
      psi (u / d, a + (b - a) / (2 * L) * s) := by
    change (c ⟨aen L hL ((s : AddCircle (4 * L)), u),
      _root_.dO.ax1 hd oT _ u⟩ : V2) = _
    simpa only [hratio] using ccw s hs u
  have hz (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d) :
      (u / d, a + (b - a) / (2 * L) * s) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a (2 * b - a) := by
    simpa only [dhd, hratio] using
      eh4 hL hd hab2 (show (s, (u : ℝ)) ∈ rectangle (4 * L) d from ⟨hs, u.property⟩)
  have htime (s : ℝ) : a + (b - a) / (2 * L) * s ≤ b ↔ s ≤ 2 * L := by
    have hp : 0 < (b - a) / (2 * L) := div_pos (sub_pos.mpr hab) (by positivity)
    have j6 : (b - a) / (2 * L) * (2 * L) = b - a := div_mul_cancel₀ _ (by positivity)
    constructor <;> intro h <;> nlinarith
  refine ⟨c', hc', hc'.symm, ?_, ?_⟩
  · intro s hs u
    rw [hval s hs u]
    dsimp only [psi, cEQ]
    simp only [htime]
    by_cases h : s ≤ 2 * L
    · simp only [if_pos h]
      rw [hvalue 0 ((if closing.sign 0 then u / d else -(u / d)),
        a + (b - a) / (2 * L) * s) ⟨?_, (hz s hs u).2.1, (htime s).mpr h⟩]
      · change _ = inverse (sigma (c5w closing a b L d hab hL hd ((u, u), s)))
        have he := kjD closing a b L d hab hL hd 0 u s
        simp only [ite_true] at he
        rw [he]
      · have hu := (hz s hs u).1
        cases hh : closing.sign 0
        · change -(u / d) ∈ Icc (-1 : ℝ) 1
          constructor <;> linarith [hu.1, hu.2]
        · exact hu
    · simp only [if_neg h]
      rw [hvalue 1 (u / d, a + (b - a) / (2 * L) * s - (b - a)) ⟨(hz s hs u).1, ?_⟩]
      · change _ = inverse (sigma (c5w closing a b L d hab hL hd ((u, -u), s - 2 * L)))
        have he := kjD closing a b L d hab hL hd 1 u (s - 2 * L)
        simp only [if_neg (by decide : (1 : Fin 2) ≠ 0)] at he
        rw [he]
        have j6 : (b - a) / (2 * L) * (2 * L) = b - a := div_mul_cancel₀ _ (by positivity)
        have ht : a + (b - a) / (2 * L) * s - (b - a) =
            a + (b - a) / (2 * L) * (s - 2 * L) := by nlinarith
        rw [ht]
      · have ht := (hz s hs u).2
        have hs' := mt (htime s).mp h
        constructor <;> linarith [ht.1, ht.2]
  · intro p
    obtain ⟨s, hs, hsp⟩ := a4R hd oT p
    let u : Icc (-d) d := ⟨depth L p, arO.mp p.property⟩
    have zF : (⟨aen L hL ((s : Qh (4 * L)), u),
        _root_.dO.ax1 hd oT _ u⟩ : m9 L d) = p :=
      Subtype.ext hsp.symm
    have azf := hval s hs u
    rw [zF] at azf
    rw [azf, q6c (closing.sign 0) phi A mJ _ (hz s hs u)]
    simp [u, hd.ne']
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY
open PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
private noncomputable def mD1 (β : ℝ) (positive : Bool) : P2 →ᴬ[ℝ] P2 :=
  let x : P2 →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ P2 (1 / 4) -
    ((1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  (if positive then -x else x).prod
    ((β / 32) • ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
private theorem aapC (β : ℝ) (positive : Bool) (z : P2) :
    mD1 β positive z =
      (if positive then -(1 - z.2) / 4 else (1 - z.2) / 4, β / 32 * z.1) := by
  cases positive <;> ext <;> simp [mD1] <;> ring
theorem aapD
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
      f x ∈ P.boundary ℝ ↔ x.1 = 0)
    (bQM : (fun t : ℝ => f (0, t)) '' Icc 0 β = P.boundary ℝ) :
    ∃ (positive : Bool) (ef7 f5Q : Set P2),
      c8 P2 ef7 f5Q ∧ D ⊆ interior ef7 ∧
      ef7 ⊆ D ∪ f '' (Icc (-1 : ℝ) 1 ×ˢ Icc 0 β) ∧
      f5Q = (fun t => f (if positive then -1 / 2 else 1 / 2, t)) '' Icc 0 β := by
  classical
  obtain ⟨positive, _, hout, _⟩ :=
    qM2 P hP hPi hD hβ f hf abD mJ
  let C := mD1 β positive
  have hC : ∀ z, C z =
      (if positive then -(1 - z.2) / 4 else (1 - z.2) / 4, β / 32 * z.1) :=
    aapC β positive
  have bvz : MapsTo C (Icc 0 (4 * 8) ×ˢ Icc (-1 : ℝ) 1)
      (Icc (-1 : ℝ) 1 ×ˢ Icc 0 β) := by
    rintro ⟨s, u⟩ ⟨hs, hu⟩
    rw [hC]
    refine ⟨?_, mul_nonneg (by positivity) hs.1, ?_⟩
    · cases positive <;> simp only [Bool.false_eq_true, ↓reduceIte]
      all_goals constructor <;> linarith [hu.1, hu.2]
    · nlinarith [hs.2]
  have agg := (aa2 (by norm_num : (0 : ℝ) < 4 * 8)).prod
    (aa2 (by norm_num : (-1 : ℝ) < 1))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := agg
  have aXy : fF C (Icc 0 (4 * 8) ×ˢ Icc (-1 : ℝ) 1) :=
    ⟨K, hK, hKs, K.wY C⟩
  have hCf := hf.comp aXy bvz
  have aapE : ∀ x ∈ Icc 0 (4 * 8) ×ˢ Icc (-1 : ℝ) 1,
      ∀ y ∈ Icc 0 (4 * 8) ×ˢ Icc (-1 : ℝ) 1,
      (f ∘ C) x = (f ∘ C) y ↔ x.2 = y.2 ∧
        (x.1 : Qh (4 * 8 : ℝ)) = (y.1 : Qh (4 * 8 : ℝ)) := by
    intro x hx y hy
    let : Fact (0 < (4 * 8 : ℝ)) := ⟨by norm_num⟩
    have fO : (C x).1 = (C y).1 ↔ x.2 = y.2 := by
      rw [hC, hC]
      cases positive <;> simp only [Bool.false_eq_true, ↓reduceIte]
      all_goals constructor <;> intro h <;> linarith
    have ht (s t : ℝ) : β / 32 * s = β / 32 * t ↔ s = t :=
      mul_right_inj' (by positivity)
    have hz (s : ℝ) : β / 32 * s = 0 ↔ s = 0 := by
      simpa only [mul_zero] using ht s 0
    have j6 (s : ℝ) : β / 32 * s = β ↔ s = 4 * 8 := by
      have hv : β / 32 * (4 * 8) = β := by ring
      simpa only [hv] using ht s (4 * 8)
    rw [Function.comp_apply, Function.comp_apply, abD _ (bvz hx) _ (bvz hy),
      fO, AddCircle.coR hx.1 hy.1]
    simp only [hC, ht, hz, j6]
    tauto
  obtain ⟨c, hc, _, p8, _⟩ := _root_.dO.df9
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (4 : ℝ) * 1 < 8)
    (f ∘ C) hCf aapE
  let B := (f ∘ C) '' (Icc 0 (4 * 8) ×ˢ Icc (-1 : ℝ) 1)
  let q := (fun t => f (if positive then -1 / 2 else 1 / 2, t)) '' Icc 0 β
  have htime (a : ℝ) :
      (fun s : ℝ => f (a, β / 32 * s)) '' Icc 0 (4 * 8) =
        (fun t : ℝ => f (a, t)) '' Icc 0 β := by
    apply Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨β / 32 * s, ⟨mul_nonneg (by positivity) hs.1, by nlinarith [hs.2]⟩, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨32 * (t / β), ⟨mul_nonneg (by norm_num) (div_nonneg ht.1 hβ.le), ?_⟩, ?_⟩
      · have := (div_le_one hβ).mpr ht.2
        nlinarith
      · ext <;> simp <;> field_simp
  have hinner : (fun s => (f ∘ C) (s, 1)) '' Icc 0 (4 * 8) = P.boundary ℝ := by
    have hv (s : ℝ) : C (s, 1) = (0, β / 32 * s) := by
      rw [hC]; cases positive <;> norm_num
    simpa only [Function.comp_apply, hv] using (htime 0).trans bQM
  have o9 : (fun s => (f ∘ C) (s, -1)) '' Icc 0 (4 * 8) = q := by
    have hv (s : ℝ) : C (s, -1) =
        (if positive then -1 / 2 else 1 / 2, β / 32 * s) := by
      rw [hC]; cases positive <;> norm_num
    simpa only [Function.comp_apply, hv] using htime (if positive then -1 / 2 else 1 / 2)
  have hDB : D ∩ B = P.boundary ℝ := by
    apply Subset.antisymm
    · rintro _ ⟨hxD, ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩⟩
      have ht : β / 32 * s ∈ Icc 0 β := (bvz ⟨hs, hu⟩).2
      by_cases hu1 : u = 1
      · subst u
        apply (mJ _ (bvz ⟨hs, hu⟩)).mpr
        rw [hC]; cases positive <;> norm_num
      · have hpos : (1 - u) / 4 ∈ Ioc (0 : ℝ) 1 := by
          have huLt : u < 1 := lt_of_le_of_ne hu.2 hu1
          constructor <;> linarith [hu.1, huLt]
        have hn := hout ((1 - u) / 4) hpos (β / 32 * s) ht
        apply False.elim
        apply hn
        simpa only [Function.comp_apply, hC, neg_div] using hxD
    · intro x hx
      refine ⟨hD.1 hx, ?_⟩
      obtain ⟨s, hs, hsx⟩ := hinner.symm.subset hx
      exact ⟨(s, 1), ⟨hs, by norm_num⟩, hsx⟩
  have hqD : Disjoint q D := by
    apply disjoint_left.mpr
    rintro _ ⟨t, ht, rfl⟩ hx
    have hn : f (if positive then -1 / 2 else 1 / 2, t) ∉ D := by
      simpa only [neg_div] using hout (1 / 2) (by norm_num) t ht
    exact hn hx
  have hball : c8 P2 (D ∪ B) q :=
    mD2 hD hDB c hc (f ∘ C) p8 hinner o9
  refine ⟨positive, D ∪ B, q, hball, ?_, ?_, rfl⟩
  · rw [hball.aYn rfl]
    exact fun x hx => ⟨Or.inl hx, disjoint_right.mp hqD hx⟩
  · apply union_subset_union_right
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨C z, bvz hz, rfl⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
open dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
theorem qMU
    {n : ℕ} (L : Polygon V3 (n + 3)) (hL : L.vH)
    (hLi : Function.Injective L) {D T : Set V3}
    (hD : c8 P2 D (L.boundary ℝ)) (hDT : D ⊆ T)
    (F : P2 →ᴬ[ℝ] V3) (R : V3 →ᴬ[ℝ] P2)
    (hRF : Function.LeftInverse R F) (hFR : EqOn (F ∘ R) id T)
    (M : SimplicialComplex ℝ V3) (hM : M.faces.Finite)
    (hDM : D ∩ M.space = L.boundary ℝ)
    {O : Set V3} (hO : IsOpen O) (hDO : D ⊆ O)
    {β : ℝ} (hβ : 0 < β) (sigma : C3 → V3)
    (aUT : fF sigma (oN ×ˢ Icc 0 β))
    (aapq : MapsTo sigma (oN ×ˢ Icc 0 β) O)
    (adp : ∀ x ∈ oN ×ˢ Icc 0 β,
      sigma x ∈ T ↔ x.1 ∈ alP 0)
    (aaW : ∀ x ∈ oN ×ˢ Icc 0 β,
      sigma x ∈ M.space ↔ x.1 ∈ alP 1)
    (mJ : ∀ x ∈ oN ×ˢ Icc 0 β,
      sigma x ∈ L.boundary ℝ ↔ x.1 = (0, 0))
    (abD : ∀ x ∈ oN ×ˢ Icc 0 β,
      ∀ y ∈ oN ×ˢ Icc 0 β,
      sigma x = sigma y ↔ x.1 = y.1 ∧
        (x.2 = y.2 ∨ (x.2 = 0 ∧ y.2 = β) ∨ (y.2 = 0 ∧ x.2 = β)))
    (A : V3 →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0) (hAT : ∀ x ∈ T, A x = 0)
    (hzero : ∀ x ∈ oN ×ˢ Icc 0 β, A (sigma x) = 0 ↔ x.1.1 = 0)
    (ao6 :
      ((∀ x ∈ oN ×ˢ Icc 0 β, 0 < x.1.1 → 0 < A (sigma x)) ∧
        (∀ x ∈ oN ×ˢ Icc 0 β, x.1.1 < 0 → A (sigma x) < 0)) ∨
      ((∀ x ∈ oN ×ˢ Icc 0 β, 0 < x.1.1 → A (sigma x) < 0) ∧
        (∀ x ∈ oN ×ˢ Icc 0 β, x.1.1 < 0 → 0 < A (sigma x)))) :
    ∃ caps : Bool → Set V3,
      (∀ b, c8 P2 (caps b)
        ((fun t => sigma ((if b then 1 / 4 else -1 / 4, 0), t)) '' Icc 0 β) ∧
        caps b ⊆ O ∧
        caps b ∩ M.space =
          (fun t => sigma ((if b then 1 / 4 else -1 / 4, 0), t)) '' Icc 0 β ∧
        Disjoint (caps b) T) ∧
      Disjoint (caps true) (caps false) := by
  classical
  obtain ⟨side, m, P, inner, hPi, hP, hPr, hinner, hsub, hin, hout, z8, hinter⟩ :=
    aapr L hL hLi hD hDT F R hRF hFR hβ sigma aUT
      adp mJ abD
  let raw : Bool → Set V3 := fun b => inner ∪
    (sigma ∘ bBm β side b) '' (Icc 0 (4 * 8) ×ˢ Icc (-1) 1)
  let rim : Bool → Set V3 := fun b =>
    (fun t => sigma ((if b then 1 / 4 else -1 / 4, 0), t)) '' Icc 0 β
  have qMV (b : Bool) : c8 P2 (raw b) (rim b) := (z8 b).1
  have qMW : Disjoint inner M.space := by
    apply disjoint_left.mpr
    intro x hx hxM
    exact (hsub hx).2 (hDM.subset ⟨(hsub hx).1, hxM⟩)
  have bPQ : ∀ x ∈ oN ×ˢ Icc 0 β,
      ∀ y ∈ oN ×ˢ Icc 0 β,
      sigma x = sigma y ↔ x.1 = y.1 ∧
        (x.2 = y.2 ∨ (x.2 = 0 ∧ y.2 = β) ∨ (x.2 = β ∧ y.2 = 0)) := by
    intro x hx y hy
    simpa only [and_comm] using abD x hx y hy
  have j36 (b : Bool) : raw b ∩ M.space = rim b :=
    aaps hβ sigma aUT bPQ side qMW aaW b
  have aapt (b : Bool) : raw b ⊆ O := by
    intro x hx
    rcases (z8 b).2.2 hx with hx | hx
    · exact hDO (hsub hx).1
    · obtain ⟨y, hy, rfl⟩ := hx
      exact aapq hy
  obtain ⟨B, hB, hBA, hpos, hneg, apm⟩ :=
    aapu hβ sigma side A hA
      (fun x hx => hAT x (hDT (hsub hx).1))
      (hPr ▸ hinner.1) hzero ao6
  have hfinite (b : Bool) : ∃ K : SimplicialComplex ℝ V3,
      K.faces.Finite ∧ K.space = raw b := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := qMV b
    exact ⟨K, hK, hKs⟩
  choose J hJ hJs using hfinite
  obtain ⟨K, hK, hKs, _⟩ := SimplicialComplex.bcW J hJ
  have qMX (b : Bool) : raw b ⊆ K.space := by
    rw [hKs]
    exact fun _ hx => mem_iUnion.mpr ⟨b, (hJs b).symm ▸ hx⟩
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨I, hI, hIs, _⟩, _⟩, _⟩ := hinner
  have hIK : I.space ⊆ K.space := fun x hx => qMX true (Or.inl (hIs.subset hx))
  obtain ⟨U, G, hU, hIU, hUO, hUM, hG, hdis⟩ :=
    aapv I K M hI hK hM hIK
      (hIs.symm ▸ qMW) hO (fun x hx => hDO (hsub (hIs.subset hx)).1)
      B hB raw rim qMV qMX aapt j36 hpos hneg
      (fun b x hx hz => hIs.symm.subset (apm b x hx hz))
  refine ⟨fun b => G b '' raw b, ?_, hdis⟩
  intro b
  obtain ⟨hfix, kch, afxH, eYi, afxI, hball, hGO, hGM, hsign⟩ := hG b
  refine ⟨hball, hGO, hGM, disjoint_left.mpr ?_⟩
  rintro x ⟨y, hy, rfl⟩ hxT
  have hz : B (G b y) = 0 := (hBA _).mpr (hAT _ hxT)
  have hs := hsign y hy
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hs <;> linarith
end PoincareMT.aY
end
section
open Set Geometry aoI
namespace PoincareMT.aY.bc0
theorem aaQf (c : Fin 3) {r : Set (ℝ × ℝ)}
    (hr : r ⊆ base)
    (hleft : ¬ r ⊆ {0} ×ˢ Icc (0 : ℝ) 1)
    (acR : ¬ r ⊆ Icc (0 : ℝ) 1 ×ˢ {0})
    (hdiagonal : ¬ r ⊆ {x ∈ base | x.1 + x.2 = 1}) :
    (¬ asg c '' r ⊆ {0} ×ˢ Icc (0 : ℝ) 1) ∧
      (¬ asg c '' r ⊆ Icc (0 : ℝ) 1 ×ˢ {0}) := by
  have hb (x : ℝ × ℝ) (hx : x ∈ r) :
      x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2 ∈ Icc (0 : ℝ) 1 := by
    have h := hr hx
    rw [bD3, aDv.b7C] at h
    exact ⟨⟨h.1, by linarith [h.2.1, h.2.2]⟩, h.2.1, by linarith [h.1, h.2.2]⟩
  fin_cases c
  · constructor
    · intro h
      exact hleft (fun x hx => h ⟨x, hx, rfl⟩)
    · intro h
      exact acR (fun x hx => h ⟨x, hx, rfl⟩)
  · constructor
    · intro hbad
      apply hdiagonal
      intro x hx
      have h := hbad (mem_image_of_mem (asg 1) hx)
      change (1 - x.1 - x.2 = 0 ∧ _) at h
      exact ⟨hr hx, by linarith [h.1]⟩
    · intro hbad
      apply acR
      intro x hx
      have h := hbad (mem_image_of_mem (asg 1) hx)
      exact ⟨(hb x hx).1, h.2⟩
  · constructor
    · intro hbad
      apply hleft
      intro x hx
      have h := hbad (mem_image_of_mem (asg 2) hx)
      exact ⟨h.1, (hb x hx).2⟩
    · intro hbad
      apply hdiagonal
      intro x hx
      have h := hbad (mem_image_of_mem (asg 2) hx)
      change (_ ∧ 1 - x.1 - x.2 = 0) at h
      exact ⟨hr hx, by linarith [h.2]⟩
theorem aaP6
    {ι : Type*} (c : Fin 3) (D : ι → Set (ℝ × ℝ)) (p q : ι → ℝ × ℝ)
    (hD : ∀ k, c8 ℝ (D k) {p k, q k})
    (hsub : ∀ k, D k ⊆ base)
    (lW : ∀ k, ({p k, q k} : Set (ℝ × ℝ)) = D k ∩ frontier base)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (hleft : ∀ k, ¬ ({p k, q k} : Set (ℝ × ℝ)) ⊆ {0} ×ˢ Icc (0 : ℝ) 1)
    (acR : ∀ k, ¬ ({p k, q k} : Set (ℝ × ℝ)) ⊆ Icc (0 : ℝ) 1 ×ˢ {0})
    (hdiagonal : ∀ k, ¬ ({p k, q k} : Set (ℝ × ℝ)) ⊆ {x ∈ base | x.1 + x.2 = 1}) :
    (∀ k, c8 ℝ (asg c '' D k) {asg c (p k), asg c (q k)}) ∧
      (∀ k, asg c '' D k ⊆ base) ∧
      (∀ k, ({asg c (p k), asg c (q k)} : Set (ℝ × ℝ)) =
        (asg c '' D k) ∩ frontier base) ∧
      Pairwise (fun i j => Disjoint (asg c '' D i) (asg c '' D j)) ∧
      (∀ k, ¬ ({asg c (p k), asg c (q k)} : Set (ℝ × ℝ)) ⊆
        {0} ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ k, ¬ ({asg c (p k), asg c (q k)} : Set (ℝ × ℝ)) ⊆
        Icc (0 : ℝ) 1 ×ˢ {0}) := by
  have hinj := (cwH c).injective
  have hnr (k : ι) := aaQf c
    ((hD k).1.trans (hsub k)) (hleft k) (acR k) (hdiagonal k)
  simp only [image_insert_eq, image_singleton] at hnr
  refine ⟨?_, ?_, ?_, ?_, fun k => (hnr k).1, fun k => (hnr k).2⟩
  · intro k
    simpa only [image_insert_eq, image_singleton] using (hD k).affine_image (asg c) hinj.injOn
  · intro k x hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact (mLR c y).mpr (hsub k hy)
  · intro k
    have aqI : asg c '' ({p k, q k} : Set (ℝ × ℝ)) =
        {asg c (p k), asg c (q k)} := by simp only [image_insert_eq, image_singleton]
    rw [← aqI, lW k]
    ext x
    constructor
    · rintro ⟨y, ⟨hyD, hyB⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hyD, (mLP c y).mpr hyB⟩
    · rintro ⟨⟨y, hy, rfl⟩, hxB⟩
      exact ⟨y, ⟨hy, (mLP c y).mp hxB⟩, rfl⟩
  · intro i j hij
    apply disjoint_left.mpr
    rintro x ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩
    exact disjoint_left.mp (hdis hij) hy ((hinj (hyx.trans hzx.symm)).symm ▸ hz)
end PoincareMT.aY.bc0
end
section
open Set
namespace PoincareMT.aY.bc0
theorem aaQh
    {ι : Type*} [Finite ι] (c : ι → Fin 3) (a : ι → ℝ)
    (hinj : ∀ i j, c i = c j → a i = a j → i = j) :
    Nat.card {i : ι // ∃ j, c j = c i ∧ a i < a j} + Nat.card (range c) = Nat.card ι ∧
      Nat.card (range c) ≤ 3 := by
  classical
  let := Fintype.ofFinite ι
  let Good : Set ι := {i | ∃ j, c j = c i ∧ a i < a j}
  let f : (Goodᶜ : Set ι) → range c := fun i => ⟨c i, mem_range_self _⟩
  have hmax (i : (Goodᶜ : Set ι)) (j : ι) (hji : c j = c i) : a j ≤ a i := by
    by_contra hn
    exact i.property ⟨j, hji, lt_of_not_ge hn⟩
  have hfinj : Function.Injective f := by
    intro i j he
    have hc : c i = c j := congrArg Subtype.val he
    apply Subtype.ext
    exact hinj i j hc (le_antisymm (hmax j i hc) (hmax i j hc.symm))
  have hfsurj : Function.Surjective f := by
    rintro ⟨d, hd⟩
    obtain ⟨i, hi⟩ := hd
    let s := Finset.univ.filter fun k => c k = d
    have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    obtain ⟨j, hj, aaQi⟩ := s.exists_max_image a hs
    have hjc : c j = d := (Finset.mem_filter.mp hj).2
    have ilw : j ∈ Goodᶜ := by
      rintro ⟨k, hk, hjk⟩
      exact (not_le_of_gt hjk) (aaQi k (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hk.trans hjc⟩))
    exact ⟨⟨j, ilw⟩, Subtype.ext hjc⟩
  have hcard : Nat.card (Goodᶜ : Set ι) = Nat.card (range c) := Nat.card_congr
    (Equiv.ofBijective f ⟨hfinj, hfsurj⟩)
  have hsum := ncard_add_ncard_compl Good
  change Nat.card Good + Nat.card (Goodᶜ : Set ι) = Nat.card ι at hsum
  rw [hcard] at hsum
  refine ⟨hsum, ?_⟩
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective
    (Subtype.val : range c → Fin 3) Subtype.val_injective
end PoincareMT.aY.bc0
end
section
open Set Geometry aoI
namespace PoincareMT.aY.bc0
theorem aaPX
    {ι : Type*} [Finite ι] (D : ι → Set (ℝ × ℝ)) (p q : ι → ℝ × ℝ)
    (hD : ∀ k, c8 ℝ (D k) {p k, q k})
    (hsub : ∀ k, D k ⊆ base)
    (lW : ∀ k, ({p k, q k} : Set (ℝ × ℝ)) = D k ∩ frontier base)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (hleft : ∀ k, ¬ ({p k, q k} : Set (ℝ × ℝ)) ⊆ {0} ×ˢ Icc (0 : ℝ) 1)
    (acR : ∀ k, ¬ ({p k, q k} : Set (ℝ × ℝ)) ⊆ Icc (0 : ℝ) 1 ×ˢ {0})
    (i : ι) {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hi : ({p i, q i} : Set (ℝ × ℝ)) = {(0, b), (a, 0)})
    (hnext : ∃ k, ∃ x ∈ Ioo (0 : ℝ) 1, ∃ y ∈ Ioo (0 : ℝ) 1,
      ({p k, q k} : Set (ℝ × ℝ)) = {(0, y), (x, 0)} ∧ a < x) :
    ∃ j, ∃ c ∈ Ioo (0 : ℝ) 1, ∃ d ∈ Ioo (0 : ℝ) 1,
      i ≠ j ∧ ({p j, q j} : Set (ℝ × ℝ)) = {(0, d), (c, 0)} ∧ a < c ∧
      ∃ M : Set (ℝ × ℝ),
        c8 (ℝ × ℝ) M (D i ∪ (D j ∪ bKf a b c d)) ∧
        M ∩ frontier base = bKf a b c d ∧
        (∀ k, k ≠ i → k ≠ j → Disjoint (D k) M) ∧
        (∀ x ∈ M \ (D i ∪ D j),
          connectedComponentIn (base \ ⋃ k, D k) x = M \ (D i ∪ D j) ∧
          closure (connectedComponentIn (base \ ⋃ k, D k) x) = M) ∧
        ∃ C : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) ≃ₜ M,
          C.f8 ∧
          (∀ x, (C x : ℝ × ℝ) ∈ D i ↔ (x : ℝ × ℝ).2 = 0) ∧
          (∀ x, (C x : ℝ × ℝ) ∈ D j ↔ (x : ℝ × ℝ).2 = 1) ∧
          (∀ x, (C x : ℝ × ℝ) ∈ ({0} ×ˢ Icc b d) ↔ (x : ℝ × ℝ).1 = 0) ∧
          (∀ x, (C x : ℝ × ℝ) ∈ (Icc a c ×ˢ {0}) ↔ (x : ℝ × ℝ).1 = 1) := by
  obtain ⟨j, c, hc, d, hd, hj, hac, hadj⟩ := aaPY p q a hnext
  have hne : i ≠ j := by
    intro eg0
    have hec := kfN hd.1.ne' hj
    rw [← eg0, kfN hb.1.ne' hi] at hec
    exact hac.ne hec
  have fq := aaPZ D p q
    (fun k => (hD k).1) hdis hleft acR i j ha hb hc hd hi hj hadj
  obtain ⟨M, hM, hMB, abZ, xO, C, hC, hCW, hCZ, hCL, hCR⟩ :=
    aaPO D (fun k => {p k, q k}) hD
      hsub lW hdis i j hne ha hb hc hd hi hj hac fq
  refine ⟨j, c, hc, d, hd, hne, hj, hac, M, hM, hMB, abZ, ?_, C, hC,
    hCW, hCZ, hCL, hCR⟩
  intro x hx
  refine ⟨xO x hx, ?_⟩
  rw [xO x hx]
  apply hM.kfP
  exact union_subset subset_union_left (subset_union_left.trans subset_union_right)
end PoincareMT.aY.bc0
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
open Set Metric Geometry amA wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem aiV.aaNP
    {ι κ α E : Type*} [Fintype ι] [Fintype κ] [Unique κ]
    [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L]
    {e : α → Qa (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D) (hi : Fintype.card ι = 2)
    (F : lY ι κ L → E) (hF : Qg F)
    (hfi : InjOn F (p7 ι κ L))
    (J B : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hBJ : B ≤ J)
    (hB : B.faces.Finite) (cLZ : ∀ t ∈ B.faces, t.card ≤ 2)
    (a5X : J.space = F '' aCn ι κ L (3 / 2))
    (bBg : B.space = F '' (awr ι κ L ''
      (sphere (0 : ι → ℝ) 1 ×ˢ sphere (0 : κ → ℝ) (3 / 2))))
    (hpure : ∀ t ∈ J.faces, ∃ u ∈ J.faces, u.card = 3 ∧ t ⊆ u)
    (aKZ : ∀ t ∈ J.faces, t.card = 2 →
      {u : Finset E | u ∈ J.faces ∧ u.card = 3 ∧ t ⊆ u}.ncard =
        if t ∈ B.faces then 1 else 2) :
    ∃ A : m9 8 1 ≃ₜ J.space, A.f8 ∧
      (∀ p : m9 8 1, depth 8 (p : ℝ × ℝ) = -1 ↔
        (A p : E) ∈ F '' (awr ι κ L ''
          (sphere (0 : ι → ℝ) 1 ×ˢ {fun _ : κ => -(3 / 2 : ℝ)}))) ∧
      (∀ p : m9 8 1, depth 8 (p : ℝ × ℝ) = 1 ↔
        (A p : E) ∈ F '' (awr ι κ L ''
          (sphere (0 : ι → ℝ) 1 ×ˢ {fun _ : κ => (3 / 2 : ℝ)}))) := by
  classical
  obtain ⟨P, hP⟩ := b.kfz (by omega) F hF hfi
    (sphere (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) (3 / 2))
    ((isCompact_sphere _ _).prod (isCompact_closedBall _ _)) subset_rfl J.space a5X
  obtain ⟨C, gamma, hC, q7⟩ := b.aaNQ hi
    F hF hfi J B hB cLZ a5X bBg
  have hmark (i : Bool) : (C i).space = range (fun x : sphere (0 : ι → ℝ) 1 =>
      (P ⟨((x : ι → ℝ), fun _ : κ => if i then (3 / 2 : ℝ) else -(3 / 2 : ℝ)),
        x.property, by
          rw [mem_closedBall_zero_iff, pi_norm_const, Real.norm_eq_abs]
          cases i <;> norm_num⟩ : E)) := by
    rw [(hC i).2.2.2]
    simp only [hP]
    apply Subset.antisymm
    · rintro y ⟨_, ⟨x, ⟨hx, j6⟩, rfl⟩, rfl⟩
      refine ⟨⟨x.1, hx⟩, ?_⟩
      apply congrArg (F ∘ awr ι κ L)
      exact Prod.ext rfl j6.symm
    · rintro y ⟨x, rfl⟩
      exact ⟨_, ⟨((x : ι → ℝ), fun _ : κ => if i then (3 / 2 : ℝ) else -(3 / 2 : ℝ)),
        ⟨x.property, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨A, hA, hlo, hhi⟩ := aaNh J hJ hi P hpure C
    (fun i => (hC i).1.trans hBJ) gamma (fun i => (hC i).2.2.1) hmark
    (fun t ht htc => by simpa only [q7] using aKZ t ht htc)
  refine ⟨A, hA, ?_, ?_⟩
  · simpa only [(hC false).2.2.2, Bool.false_eq_true, if_false] using hlo
  · simpa only [(hC true).2.2.2, if_true] using hhi
theorem aiV.aaNR
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → Qa (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 2) :
    ∃ (s : Finset (p7 ι κ L))
      (F : lY ι κ L → (s → ℝ × V3))
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 3 → SimplicialComplex ℝ (s → ℝ × V3))
      (H : p7 ι κ L ≃ₜ K.space)
      (g : (s → ℝ × V3) → p7 ι κ L)
      (J B : SimplicialComplex ℝ (s → ℝ × V3))
      (ann : m9 8 1 ≃ₜ J.space),
      Qg F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      InjOn F (p7 ι κ L) ∧ K.faces.Finite ∧
      (∀ i, A i ≤ K ∧ (A i).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (A i).vertices) → t ∈ (A i).faces) ∧
      K.space = F '' p7 ι κ L ∧
      (A 0).space = F '' frontier (p7 ι κ L) ∧
      (A 1).space = F '' D ∧ (A 2).space = F '' frontier D ∧
      (∀ x, (H x : s → ℝ × V3) = F x) ∧ ContinuousOn g K.space ∧
      (∀ z : K.space, (g z : lY ι κ L) = (H.symm z : _)) ∧
      e5 e (fun z => (g z : lY ι κ L)) K.space ∧
      c8 V3 (A 1).space (A 2).space ∧
      J = A 0 ⊓ A 2 ∧ J ≤ A 0 ∧ J ≤ A 2 ∧ J.faces.Finite ∧
      (∀ t ∈ K.faces, (∀ v ∈ t, v ∈ J.vertices) → t ∈ J.faces) ∧
      J.space = F '' (D ∩ frontier (p7 ι κ L)) ∧
      J.space = F '' aCn ι κ L (3 / 2) ∧
      B = J ⊓ (A 0).auK J ∧ B ≤ J ∧ B.faces.Finite ∧
      B.space = F '' (awr ι κ L ''
        (sphere (0 : ι → ℝ) 1 ×ˢ sphere (0 : κ → ℝ) (3 / 2))) ∧
      ann.f8 ∧
      (∀ p : m9 8 1, depth 8 (p : ℝ × ℝ) = -1 ↔
        (ann p : s → ℝ × V3) ∈ F '' (awr ι κ L ''
          (sphere (0 : ι → ℝ) 1 ×ˢ {fun _ : κ => -(3 / 2 : ℝ)}))) ∧
      (∀ p : m9 8 1, depth 8 (p : ℝ × ℝ) = 1 ↔
        (ann p : s → ℝ × V3) ∈ F '' (awr ι κ L ''
          (sphere (0 : ι → ℝ) 1 ×ˢ {fun _ : κ => (3 / 2 : ℝ)}))) := by
  classical
  obtain ⟨hκ⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp
    (show Fintype.card κ = 1 by omega)
  letI : Unique κ := hκ
  obtain ⟨s, F, K, A, H, g, J, B, hFc, hF, hfi, hK, hA, hKs, hA0, hA1, hA2,
      hH, hgc, hg, abw, hball, _, _, _, kVa, kfA, mLi,
      hJ, aaNS, hJs, a5X, dgF, aaNT, hBdef, hBJ, hB, cLZ, bBg⟩ :=
    b.qVv he (by omega)
  obtain ⟨ann, aT9, hlo, hhi⟩ := b.aaNP hi
    F hFc hfi J B hJ hBJ hB cLZ a5X bBg dgF aaNT
  exact ⟨s, F, K, A, H, g, J, B, ann, hFc, hF, hfi, hK, hA, hKs, hA0, hA1, hA2,
    hH, hgc, hg, abw, hball, kVa, kfA, mLi, hJ, aaNS, hJs, a5X,
    hBdef, hBJ, hB, bBg, aT9, hlo, hhi⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem aiV.aaOu
    {ι κ α E : Type*} [Fintype ι] [Unique ι] [Fintype κ]
    [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L]
    {e : α → Qa (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D) (hdim : Fintype.card κ = 2)
    (F : lY ι κ L → E) (hF : Qg F)
    (hfi : InjOn F (p7 ι κ L))
    (J B : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hBJ : B ≤ J)
    (cLZ : ∀ t ∈ B.faces, t.card ≤ 2)
    (hpure : ∀ t ∈ J.faces, ∃ u ∈ J.faces, u.card = 3 ∧ t ⊆ u)
    (k9 : ∀ t ∈ J.faces, t.card = 2 →
      {u : Finset E | u ∈ J.faces ∧ u.card = 3 ∧ t ⊆ u}.ncard =
        if t ∈ B.faces then 1 else 2)
    (a5X : J.space = F '' aCn ι κ L (3 / 2))
    (bBg : B.space = F '' (awr ι κ L ''
      (sphere (0 : ι → ℝ) 1 ×ˢ sphere (0 : κ → ℝ) (3 / 2)))) :
    ∃ d r : Bool → Set E,
      (∀ side, c8 (ℝ × ℝ) (d side) (r side) ∧
        d side = F '' (awr ι κ L ''
          ({fun _ : ι => if side then (1 : ℝ) else -1} ×ˢ
            closedBall (0 : κ → ℝ) (3 / 2))) ∧
        r side = F '' (awr ι κ L ''
          ({fun _ : ι => if side then (1 : ℝ) else -1} ×ˢ
            sphere (0 : κ → ℝ) (3 / 2)))) ∧
      Disjoint (d false) (d true) ∧ d false ∪ d true = J.space := by
  classical
  obtain ⟨P, hP⟩ := b.kfz (by simp) F hF hfi
    (sphere (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) (3 / 2))
    ((isCompact_sphere _ _).prod (isCompact_closedBall _ _)) subset_rfl J.space a5X
  obtain ⟨A, H, hA, hH, hdis, hcover, alI, _⟩ :=
    aaM1 J hJ P
  obtain ⟨C, gamma, hC, q7⟩ := b.aaOv hdim F hF hfi
    J B (hJ.subset hBJ) cLZ a5X bBg
  have hval (side) (x : closedBall (0 : κ → ℝ) (3 / 2)) :
      (H side x : E) = F (awr ι κ L
        ((ciZ (ι := ι) side : ι → ℝ), (x : κ → ℝ))) :=
    (hH side x).trans (hP _)
  have hAm (side) : (A side).space = F '' (awr ι κ L ''
      ({fun _ : ι => if side then (1 : ℝ) else -1} ×ˢ
        closedBall (0 : κ → ℝ) (3 / 2))) := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨x, hx⟩ := (H side).surjective ⟨z, hz⟩
      refine ⟨_, ⟨((ciZ (ι := ι) side : ι → ℝ), (x : κ → ℝ)),
        ⟨f7s side, x.property⟩, rfl⟩, ?_⟩
      exact (hval side x).symm.trans (congrArg Subtype.val hx)
    · rintro z ⟨_, ⟨x, ⟨hx, apn⟩, rfl⟩, rfl⟩
      have hh : (H side ⟨x.2, apn⟩ : E) = F (awr ι κ L x) := by
        rw [hval]
        apply congrArg (F ∘ awr ι κ L)
        exact Prod.ext ((f7s (ι := ι) side).trans hx.symm) rfl
      exact hh ▸ (H side ⟨x.2, apn⟩).property
  have hCA (side) : C side ≤ A side := by
    apply J.bYR _ _ ((hC side).1.trans hBJ) (hA side).2.1
    rw [(hC side).2.2.2, hAm side]
    exact image_mono (image_mono (prod_mono subset_rfl sphere_subset_closedBall))
  have aaOw : Pairwise fun i j => Disjoint (A i).space (A j).space := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hdis
    · exact hdis.symm
    · exact (hij rfl).elim
  have fq (side) (t : Finset E) (ht : t ∈ (A side).faces) :
      t ∈ B.faces ↔ t ∈ (C side).faces := by
    constructor
    · intro htB
      obtain ⟨other, ho⟩ := (q7 t).mp htB
      by_cases heq : other = side
      · exact heq ▸ ho
      · obtain ⟨v, hv⟩ := (A side).nonempty_of_mem_faces ht
        exact (disjoint_left.mp (aaOw heq)
          (SimplicialComplex.subset_space (hCA other ho) hv)
          (SimplicialComplex.subset_space ht hv)).elim
    · exact fun htC => (hC side).1 htC
  have aKZ (side) (t : Finset E) (ht : t ∈ (A side).faces) (htc : t.card = 2) :
      {u : Finset E | u ∈ (A side).faces ∧ u.card = 3 ∧ t ⊆ u}.ncard =
        if t ∈ (C side).faces then 1 else 2 := by
    have heq : {u : Finset E | u ∈ (A side).faces ∧ u.card = 3 ∧ t ⊆ u} =
        {u : Finset E | u ∈ J.faces ∧ u.card = 3 ∧ t ⊆ u} := by
      ext u
      exact ⟨fun h => ⟨(hA side).2.1 h.1, h.2⟩,
        fun h => ⟨alI side t u ht h.1 h.2.2, h.2⟩⟩
    rw [heq, k9 t ((hA side).2.1 ht) htc, fq side t ht]
  refine ⟨fun side => (A side).space, fun side => (C side).space, ?_, hdis, hcover⟩
  intro side
  refine ⟨?_, hAm side, (hC side).2.2.2⟩
  let : ContractibleSpace (A side).space := (hA side).2.2
  have abz := aaOx (A side) (hA side).1
    hdim (by norm_num : (0 : ℝ) < 3 / 2) (H side)
  obtain ⟨g⟩ := iPs (by simp : Fintype.card (Fin 2) = 2)
  obtain ⟨n, Q, hQi, hQ, hQs⟩ := (C side).qVn
    (hC side).2.1 (fun t ht => cLZ t ((hC side).1 ht)) ((gamma side).symm.trans g)
  have am5 : asa (C side).space :=
    hQs ▸ Q.qVI hQi hQ
  have hinc := dO.Annuli.cVz (C side) (hC side).2.1
    (gamma side) (hC side).2.2.1
  apply mLs (A side) (C side)
    (hA side).1 (hCA side) _ abz (aKZ side) am5 hinc.2.2.1.nonempty
  intro t ht
  obtain ⟨u, hu, huc, htu⟩ := hpure t ((hA side).2.1 ht)
  exact ⟨u, alI side t u ht hu htu, huc, htu⟩
end PoincareMT.aY
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem j3.aaIs
    {X ι : Type*} [MetricSpace X] [Nonempty X]
    {e : ι → Qa X V3} {R : Set X} (he : j3 e R)
    [PreconnectedSpace (frontier R)]
    {O : Set (frontier R)} (hO : IsOpen O) (hK : Qf (closure O))
    (hsc : IsSimplyConnected O) (kZ : closure O ≠ univ)
    (hconn : IsConnected (frontier O))
    (abp : ∀ x ∈ (Subtype.val : frontier R → X) '' frontier O,
      ∃ (T : Qa X V3) (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
        x ∈ T.source ∧ T x = 0 ∧
        (∀ i,(e i).symm.trans T ∈ jz V3) ∧
        ell.contLinear u = 0 ∧ psi.contLinear u = 1 ∧
        ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
        (∀ y ∈ T.source,y ∈ frontier R ↔ ell (T y) = 0) ∧
        ∀ y ∈ T.source,y ∈ Subtype.val '' frontier O ↔
          ell (T y) = 0 ∧ psi (T y) = 0) :
    ∃ (H : closedBall (0 : V2) 1 ≃ₜ ((Subtype.val : frontier R → X) '' closure O))
      (j : V2 → X), e5 e j (closedBall 0 1) ∧
      Topology.IsEmbedding (fun z : closedBall (0 : V2) 1 => j z) ∧
      (∀ z : closedBall (0 : V2) 1,j z = (H z : X)) ∧
      j '' closedBall 0 1 = Subtype.val '' closure O ∧
      ∀ z : closedBall (0 : V2) 1,j z ∈ Subtype.val '' frontier O ↔
        (z : V2) ∈ sphere 0 1 := by
  classical
  let K : Set X := Subtype.val '' closure O
  let M : Set X := Subtype.val '' frontier O
  have hM (y : frontier R) : (y : X) ∈ M ↔ y ∈ frontier O :=
    Subtype.val_injective.mem_set_image
  have hKI (y : frontier R) : (y : X) ∈ K ↔ y ∈ closure O :=
    Subtype.val_injective.mem_set_image
  have hcompact : Qf (frontier O) := hK.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have aaIt : ∀ x ∈ frontier O,∃ q : Qa (frontier R) (ℝ × ℝ),
      x ∈ q.source ∧ ∃ (m : (ℝ × ℝ) →L[ℝ] ℝ) (w : ℝ × ℝ),m w = 1 ∧
        Convex ℝ q.target ∧ ∀ y ∈ q.source,y ∈ frontier O ↔ m (q y) = 0 := by
    intro x hx
    obtain ⟨T,ell,psi,u,v,hxT,hTx,hTc,hu,hpu,hv,hpv,hF,hL⟩ :=
      abp x (mem_image_of_mem Subtype.val hx)
    obtain ⟨q,a,r,m,w,ε,hε,hxq,hqs,hqx,hqt,hcv,hra,hm,hqf,hqi,hql,bIj⟩ :=
      qTF T ell psi u v hu hpu hv hF hL
        x hxT hTx (mem_image_of_mem Subtype.val hx)
    exact ⟨q,hxq,m,w,hm,hcv,fun y hy => (hM y).symm.trans (hql y hy)⟩
  obtain ⟨cW,aaIu⟩ := aaET
    hO hsc kZ hcompact hconn aaIt
  let : SimplyConnectedSpace K := Topology.IsEmbedding.subtypeVal.isSimplyConnected_image.mpr aaIu
  have arT (T : Qa X V3)
      (hc : ∀ i,(e i).symm.trans T ∈ jz V3)
      (V : Set X) (hV : IsOpen V) :
      ∀ i,(e i).symm.trans (T.restrOpen V hV) ∈ jz V3 := by
    intro i
    apply (amL _).mpr
    exact ((amL _).mp (hc i)).mono
      ((e i).symm.trans (T.restrOpen V hV)).open_source (fun y hy => ⟨hy.1,hy.2.1⟩)
  apply aaIv e he (hK.image continuous_subtype_val) ?_ ?_
  · rintro x ⟨z,hz,rfl⟩
    by_cases hzr : z ∈ frontier O
    · obtain ⟨T,ell,psi,u,v,hzT,hTz,hTc,hu,hpu,hv,hpv,hF,hL⟩ :=
        abp z (mem_image_of_mem Subtype.val hzr)
      obtain ⟨q,a,r,m,w,ε,hε,hzq,hqs,hqz,hqt,hcv,hra,hm,hqf,hqi,hql,bIj⟩ :=
        qTF T ell psi u v hu hpu hv hF hL
          z hzT hTz (mem_image_of_mem Subtype.val hzr)
      obtain ⟨V,hV,hVs⟩ := isOpen_induced_iff.mp q.open_source
      have hzV : (z : X) ∈ V := hVs.symm.subset hzq
      have hreg : closure (interior (closure O)) = closure O := by
        apply Subset.antisymm
        · exact closure_minimal interior_subset isClosed_closure
        · exact closure_mono hO.subset_interior_closure
      have hsign := dXw isClosed_closure hreg
        (cW.symm ▸ hzr) q hzq m hcv (by
          intro y hy
          rw [cW]
          exact (hM y).symm.trans (hql y hy))
      have ftV (y : frontier R) (hy : (y : X) ∈ V) : y ∈ q.source := hVs.symm ▸ hy
      have kH : (∀ y ∈ (T.restrOpen V hV).source,y ∈ K ↔
          ell (T y) = 0 ∧ 0 ≤ psi (T y)) ∨
          (∀ y ∈ (T.restrOpen V hV).source,y ∈ K ↔
          ell (T y) = 0 ∧ psi (T y) ≤ 0) := by
        rcases hsign with hp | hn
        · left
          intro y hy
          constructor
          · rintro ⟨yy,hyy,rfl⟩
            exact ⟨(hF yy hy.1).mp yy.property,by
              rw [←bIj yy (ftV yy hy.2)]
              exact (hp yy (ftV yy hy.2)).mp hyy⟩
          · rintro ⟨hyF,hyp⟩
            let yy : frontier R := ⟨y,(hF y hy.1).mpr hyF⟩
            exact (hKI yy).mpr ((hp yy (ftV yy hy.2)).mpr (by
              rw [bIj yy (ftV yy hy.2)]; exact hyp))
        · right
          intro y hy
          constructor
          · rintro ⟨yy,hyy,rfl⟩
            exact ⟨(hF yy hy.1).mp yy.property,by
              rw [←bIj yy (ftV yy hy.2)]
              exact (hn yy (ftV yy hy.2)).mp hyy⟩
          · rintro ⟨hyF,hyp⟩
            let yy : frontier R := ⟨y,(hF y hy.1).mpr hyF⟩
            exact (hKI yy).mpr ((hn yy (ftV yy hy.2)).mpr (by
              rw [bIj yy (ftV yy hy.2)]; exact hyp))
      refine ⟨T.restrOpen V hV,⟨hzT,hzV⟩,arT T hTc V hV,Or.inr ?_⟩
      rcases kH with hp | hn
      · exact ⟨ell,psi,u,v,hpu,hv,hpv,hp,fun y hy => hL y hy.1⟩
      · refine ⟨ell,-psi,-u,v,?_,hv,?_,?_,?_⟩
        · simpa using hpu
        · simpa using hpv
        · intro y hy
          change y ∈ K ↔ ell (T y) = 0 ∧ 0 ≤ -psi (T y)
          simpa only [neg_nonneg] using hn y hy
        · intro y hy; simpa using hL y hy.1
    · have hzO : z ∈ O := by
        have hh : z ∈ closure O \ frontier O := ⟨hz,hzr⟩
        rwa [closure_sdiff_frontier,hO.interior_eq] at hh
      obtain ⟨V,hV,hVO⟩ := isOpen_induced_iff.mp hO
      have hzV : (z : X) ∈ V := hVO.symm.subset hzO
      obtain ⟨ell,v,T,hv,hzT,hzero,hTc,kF⟩ := he.halfspace z z.property
      have hell : ell.toAffineMap.linear ≠ 0 := by
        intro hh
        have hv' : ell.toAffineMap.linear v = 1 := hv
        rw [hh] at hv'
        exact zero_ne_one hv'
      have hTF := T.aN7 ell hell kF
      refine ⟨T.restrOpen V hV,⟨hzT,hzV⟩,arT T hTc V hV,Or.inl
        ⟨ell,v,hv,?_,?_⟩⟩
      · intro y hy
        constructor
        · rintro ⟨yy,hyy,rfl⟩
          exact (hTF.apply_mem_iff hy.1).mpr yy.property
        · intro hy0
          let yy : frontier R := ⟨y,(hTF.apply_mem_iff hy.1).mp hy0⟩
          exact (hKI yy).mpr (subset_closure (hVO.symm ▸ hy.2))
      · apply disjoint_left.mpr
        rintro y hy ⟨yy,hyy,rfl⟩
        exact hyy.2 (hO.interior_eq.symm ▸ (hVO.symm ▸ hy.2))
  · obtain ⟨x,hx⟩ := hconn.nonempty
    exact ⟨x,⟨x,frontier_subset_closure hx,rfl⟩,mem_image_of_mem Subtype.val hx⟩
theorem j3.aaFP
    {X ι E F : Type*} [MetricSpace X] [Nonempty X]
    [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    [Qc F] [Qe ℝ F] [FiniteDimensional ℝ F]
    {e : ι → Qa X V3} {R : Set X} (he : j3 e R)
    [PreconnectedSpace (frontier R)]
    {U : Set E} {V : Set F} {a b : E} {c d : F}
    (hU : c8 ℝ U {a,b}) (hV : c8 ℝ V {c,d})
    (hab : a ≠ b) (hcd : c ≠ d) {f : E → X} {g : F → X}
    (hf : e5 e f U) (hg : e5 e g V)
    (hfi : InjOn f U) (hgi : InjOn g V)
    (h0 : f a = g c) (h1 : f b = g d)
    (hinter : f '' U ∩ g '' V = {f a,f b})
    {O : Set (frontier R)} (hO : IsOpen O) (hK : Qf (closure O))
    (hsc : IsSimplyConnected O) (kZ : closure O ≠ univ)
    (lW : (Subtype.val : frontier R → X) '' frontier O = f '' U ∪ g '' V) :
    ∃ (H : closedBall (0 : V2) 1 ≃ₜ ((Subtype.val : frontier R → X) '' closure O))
      (j : V2 → X), e5 e j (closedBall 0 1) ∧
      Topology.IsEmbedding (fun z : closedBall (0 : V2) 1 => j z) ∧
      (∀ z : closedBall (0 : V2) 1,j z = (H z : X)) ∧
      j '' closedBall 0 1 = Subtype.val '' closure O ∧
      ∀ z : closedBall (0 : V2) 1,j z ∈ f '' U ∪ g '' V ↔
        (z : V2) ∈ sphere 0 1 := by
  have haU : a ∈ U := hU.1 (by simp)
  have hcV : c ∈ V := hV.1 (by simp)
  have hconn : IsConnected (f '' U ∪ g '' V) :=
    (hU.isConnected.image f hf.continuousOn).union
      ⟨f a,mem_image_of_mem f haU,⟨c,hcV,h0.symm⟩⟩
      (hV.isConnected.image g hg.continuousOn)
  have aaIw : IsConnected (frontier O) := by
    have c7w : IsConnected ((Subtype.val : frontier R → X) '' frontier O) := lW.symm ▸ hconn
    exact ⟨Set.image_nonempty.mp c7w.nonempty,
      Topology.IsInducing.subtypeVal.isPreconnected_image.mp c7w.isPreconnected⟩
  have cW : f '' U ∪ g '' V ⊆ frontier R := by
    rw [←lW]
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  obtain ⟨H,j,hj,hji,hjH,himage,blP⟩ :=
    he.aaIs hO hK hsc kZ aaIw (by
      intro x hx
      obtain ⟨T,ell,psi,u,v,hxT,_,hTx,hTc,hu,hpu,hv,hpv,hF,hL⟩ :=
        he.aaGh hU hV hab hcd hf hg hfi hgi
          h0 h1 hinter cW (lW.subset hx) isOpen_univ (mem_univ x)
      exact ⟨T,ell,psi,u,v,hxT,hTx,hTc,hu,hpu,hv,hpv,hF,fun y hy =>
        by rw [lW]; exact hL y hy⟩)
  exact ⟨H,j,hj,hji,hjH,himage,by simpa only [lW] using blP⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY
open PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
private noncomputable def mNu (β : ℝ) : P2 →ᴬ[ℝ] C3 :=
  (((1/4:ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap.prod
    (ContinuousAffineMap.const ℝ P2 0)).prod
      ((β/32) • ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
private theorem aaXv (β : ℝ) (z : P2) :
    mNu β z = ((z.2/4,0),β/32*z.1) := by
  ext <;> simp [mNu] <;> ring
theorem qZt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {β : ℝ} (hβ : 0 < β) (τ : C3 → E)
    (hτ : fF τ (oN ×ˢ Icc 0 β))
    (abD : ∀ x ∈ oN ×ˢ Icc 0 β,
      ∀ y ∈ oN ×ˢ Icc 0 β,
      τ x = τ y ↔ x.1 = y.1 ∧
        (x.2 = y.2 ∨ (x.2 = 0 ∧ y.2 = β) ∨ (x.2 = β ∧ y.2 = 0))) :
    let rE := (fun z : P2 => τ ((z.1,0),z.2)) ''
      (Icc (-1/4:ℝ) (1/4) ×ˢ Icc 0 β)
    ∃ c : m9 8 1 ≃ₜ rE,
      c.f8 ∧ c.symm.f8 ∧
      ∀ (s : ℝ) (_hs : s ∈ Icc 0 (4*8)) (u : Icc (-1:ℝ) 1),
        (c ⟨aen 8 (by norm_num) ((s:AddCircle (4*8:ℝ)),u),
          _root_.dO.ax1 (by norm_num) (by norm_num) _ u⟩ : E) =
            τ ((u/4,0),β/32*s) := by
  classical
  dsimp only
  let : Fact (0 < (4*8:ℝ)) := ⟨by norm_num⟩
  let C := mNu β
  have aMK (z : P2) : C z = ((z.2/4,0),β/32*z.1) :=
    aaXv β z
  have bvz : MapsTo C (Icc 0 (4*8) ×ˢ Icc (-1:ℝ) 1)
      (oN ×ˢ Icc 0 β) := by
    rintro ⟨s,u⟩ ⟨hs,hu⟩
    rw [aMK]
    refine ⟨(bQK _).mpr ?_,?_,?_⟩
    · simp only [abs_zero,add_zero,abs_div]
      norm_num
      have := abs_le.mpr hu
      linarith
    · exact mul_nonneg (by positivity) hs.1
    · dsimp
      nlinarith [hs.2]
  have hC : fF C (Icc 0 (4*8) ×ˢ Icc (-1:ℝ) 1) := by
    have agg := (aa2 (by norm_num : (0:ℝ)<4*8)).prod
      (aa2 (by norm_num : (-1:ℝ)<1))
    obtain ⟨_,_,_,_,_,_,⟨_,⟨J,hJ,hJs,_⟩,_⟩,_⟩ := agg
    exact ⟨J,hJ,hJs,J.wY C⟩
  have hψ := hτ.comp hC bvz
  have bPQ : ∀ x ∈ Icc 0 (4*8) ×ˢ Icc (-1:ℝ) 1,
      ∀ y ∈ Icc 0 (4*8) ×ˢ Icc (-1:ℝ) 1,
      (τ ∘ C) x = (τ ∘ C) y ↔ x.2 = y.2 ∧
        (x.1:AddCircle (4*8:ℝ)) = (y.1:AddCircle (4*8:ℝ)) := by
    intro x hx y hy
    have ht (s t : ℝ) : β/32*s = β/32*t ↔ s=t :=
      mul_right_inj' (by positivity)
    have hzero (s : ℝ) : β/32*s=0 ↔ s=0 := by
      simpa only [mul_zero] using ht s 0
    have j6 (s : ℝ) : β/32*s=β ↔ s=4*8 := by
      have hv : β/32*(4*8)=β := by ring
      simpa only [hv] using ht s (4*8)
    rw [Function.comp_apply,Function.comp_apply,abD _ (bvz hx) _ (bvz hy),
      aMK,aMK,AddCircle.coR hx.1 hy.1]
    simp only [Prod.mk.injEq,and_true]
    rw [div_left_inj' (by norm_num : (4:ℝ)≠0),ht,hzero,j6,j6,hzero]
  obtain ⟨c,hc,hci,p8,_⟩ := _root_.dO.df9
    (by norm_num : (0:ℝ)<1) (by norm_num : (4:ℝ)*1<8) (τ ∘ C) hψ bPQ
  have himage : (τ ∘ C) '' (Icc 0 (4*8) ×ˢ Icc (-1:ℝ) 1) =
      (fun z : P2 => τ ((z.1,0),z.2)) ''
        (Icc (-1/4:ℝ) (1/4) ×ˢ Icc 0 β) := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      refine ⟨(z.2/4,β/32*z.1),⟨⟨?_,?_⟩,(bvz hz).2⟩,?_⟩
      · dsimp
        linarith [hz.2.1]
      · dsimp
        linarith [hz.2.2]
      · exact congrArg τ (aMK z).symm
    · rintro _ ⟨⟨u,t⟩,⟨hu,ht⟩,rfl⟩
      refine ⟨(32*(t/β),4*u),⟨⟨mul_nonneg (by norm_num) (div_nonneg ht.1 hβ.le),?_⟩,
        ⟨by dsimp; linarith [hu.1],by dsimp; linarith [hu.2]⟩⟩,?_⟩
      · have := (div_le_one hβ).mpr ht.2
        dsimp
        nlinarith
      · change τ (C _) = _
        rw [aMK]
        congr 1
        ext <;> dsimp <;> field_simp
  let c' := c.trans (Homeomorph.setCongr himage)
  refine ⟨c',hc.setCongr rfl himage,(hc.setCongr rfl himage).symm,?_⟩
  intro s hs u
  exact (p8 s hs u).trans (congrArg τ (aMK (s,u)))
theorem aaXl
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {β : ℝ} (hβ : 0 < β) (τ : C3 → E)
    (hτ : fF τ (oN ×ˢ Icc 0 β))
    (abD : ∀ x ∈ oN ×ˢ Icc 0 β,
      ∀ y ∈ oN ×ˢ Icc 0 β,
      τ x = τ y ↔ x.1 = y.1 ∧
        (x.2 = y.2 ∨ (x.2 = 0 ∧ y.2 = β) ∨ (x.2 = β ∧ y.2 = 0)))
    {M : Set E}
    (aaW : ∀ z ∈ oN ×ˢ Icc 0 β, τ z ∈ M ↔ z.1.2 = 0)
    (caps : Bool → Set E)
    (adJ : ∀ b, c8 P2 (caps b)
      ((fun t => τ ((if b then 1/4 else -1/4,0),t)) '' Icc 0 β))
    (b2Q : ∀ b, caps b ∩ M =
      (fun t => τ ((if b then 1/4 else -1/4,0),t)) '' Icc 0 β)
    (hdis : Disjoint (caps true) (caps false)) :
    let rE := (fun z : P2 => τ ((z.1,0),z.2)) ''
      (Icc (-1/4:ℝ) (1/4) ×ˢ Icc 0 β)
    let boundary := rE ∪ (caps true ∪ caps false)
    c8 P2 (caps true ∪ rE)
        ((fun t => τ ((-1/4,0),t)) '' Icc 0 β) ∧
      (caps true ∪ rE) ∩ caps false =
        (fun t => τ ((-1/4,0),t)) '' Icc 0 β ∧
      boundary ∩ M = rE ∧
      ∃ H : boundary ≃ₜ frontier (aoI.aqr 1),
        H.f8 ∧
        (∀ x : boundary, (x:E) ∈ caps true ∪ rE ↔ (H x:C3) ∈ aoI.cap 1) ∧
        (∀ x : boundary, (x:E) ∈ caps false ↔ (H x:C3) ∈ aoI.disk) := by
  classical
  dsimp only
  let rE := (fun z : P2 => τ ((z.1,0),z.2)) ''
    (Icc (-1/4:ℝ) (1/4) ×ˢ Icc 0 β)
  let q : Bool → Set E := fun b =>
    (fun t => τ ((if b then 1/4 else -1/4,0),t)) '' Icc 0 β
  have kgK : rE ⊆ M := by
    rintro _ ⟨z,hz,rfl⟩
    apply (aaW _ ⟨(bQK _).mpr ?_,hz.2⟩).mpr rfl
    rw [abs_zero,add_zero,abs_le]
    constructor <;> linarith [hz.1.1,hz.1.2]
  have bGH (b : Bool) : q b ⊆ rE := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨(if b then 1/4 else -1/4,t),⟨by cases b <;> norm_num,ht⟩,rfl⟩
  have nZ (b : Bool) : caps b ∩ rE = q b := by
    apply Subset.antisymm
    · exact fun _ hy => (b2Q b).subset ⟨hy.1,kgK hy.2⟩
    · exact fun _ hy => ⟨(adJ b).1 hy,bGH b hy⟩
  obtain ⟨c,hc,hci,p8⟩ := qZt hβ τ hτ abD
  have kF : c8 P2 (caps true ∪ rE) (q false) := by
    apply mD2 (adJ true) (nZ true) c hc
      (fun z : P2 => τ ((z.2/4,0),β/32*z.1)) p8
    · simpa using f5O hβ τ ((1/4:ℝ),0)
    · simpa [q] using f5O hβ τ ((-1/4:ℝ),0)
  have aAb : (caps true ∪ rE) ∩ caps false = q false := by
    rw [union_inter_distrib_right,hdis.inter_eq,empty_union,inter_comm]
    exact nZ false
  obtain ⟨H,hH,hHb,hHd⟩ := kF.ehc (adJ false) aAb
  have hunion : (caps true ∪ rE) ∪ caps false = rE ∪ (caps true ∪ caps false) := by
    rw [union_comm (caps true) rE,union_assoc]
  refine ⟨kF,aAb,?_,(Homeomorph.setCongr hunion.symm).trans H,
    hH.setCongr hunion rfl,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨hx,hxM⟩
      rcases hx with hx | hx | hx
      · exact hx
      · exact bGH true ((b2Q true).subset ⟨hx,hxM⟩)
      · exact bGH false ((b2Q false).subset ⟨hx,hxM⟩)
    · exact fun hx => ⟨Or.inl hx,kgK hx⟩
  · intro x
    exact hHb ⟨x,hunion.symm.subset x.property⟩
  · intro x
    exact hHd ⟨x,hunion.symm.subset x.property⟩
end PoincareMT.aY
end
section
universe u
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaRA
    {E : Type u} {X ι κ : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X] [T2Space X] [Finite κ]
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
    (alO : ∀ a ∈ K.faces, a.card = 2 →
      ((⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (arx : ∀ s,
      a4S (Q s) (⋃ i, S i) g s.1 (A s))
    {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    (hzero : b3m (⋃ i, S i) (g '' convexHull ℝ (t : Set E))
      (g '' intrinsicFrontier ℝ (convexHull ℝ (t : Set E))) = 0) :
    ∃ γ : Type u, Finite γ ∧ ∃ C : γ → SimplicialComplex ℝ E,
      (∀ c, (C c).faces.Finite ∧ IsConnected (C c).space ∧
        (C c).space ⊆ convexHull ℝ (t : Set E)) ∧
      Pairwise (fun c d => Disjoint (C c).space (C d).space) ∧
      (⋃ c, (C c).space) = convexHull ℝ (t : Set E) ∩ g ⁻¹' (⋃ i, S i) ∧
      ∀ c, ((C c).space ∩ intrinsicFrontier ℝ (convexHull ℝ (t : Set E))).Nonempty →
        c8 (ℝ × ℝ) (C c).space
          ((C c).space ∩ intrinsicFrontier ℝ (convexHull ℝ (t : Set E))) := by
  classical
  obtain ⟨γ,δ,hγ,hδ,C,P,n,L,owner,hC,aLv,a38,hL,cpg,ayR,cW,hcomp⟩ :=
    qWL he K hK g hg hgi Q A hmap hA
      S sS hS hdis kO arx ht ht4
  let : Finite γ := hγ
  let : Finite δ := hδ
  let F := intrinsicFrontier ℝ (convexHull ℝ (t : Set E))
  let rim := fun j => g '' (L j).boundary ℝ
  have hFT : F ⊆ convexHull ℝ (t : Set E) :=
    intrinsicFrontier_subset (t.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hFK := hFT.trans (K.convexHull_subset_space ht)
  have hCK (c) : (C c).space ⊆ K.space := (hC c).2.2.1.trans (K.convexHull_subset_space ht)
  have hPc (c) : P c = g '' (C c).space := (hC c).2.2.2.1
  have a98 (c) : IsClosed (P c) := (hC c).2.2.2.2.2.1.isClosed
  have bUU (c) : IsConnected (P c) := (hC c).2.2.2.2.2.2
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
  have oA := kf3
    (S := ⋃ i, S i) (B := g '' convexHull ℝ (t : Set E)) (F := g '' F)
    P rim owner a98 bUU aLv (by simpa only [inter_comm] using a38)
    dtO cwJ cpg bG3 gSX
  have hcard : (Set.range owner).ncard = Nat.card δ := by
    have hle : (Set.range owner).ncard ≤ Nat.card δ := by
      simpa only [image_univ,ncard_univ] using ncard_image_le (f := owner) (s := (univ : Set δ))
    rw [oA] at hzero
    omega
  have aaRB : Function.Injective owner := by
    have hi : InjOn owner univ := injOn_of_ncard_image_eq (by simp only [image_univ,ncard_univ,hcard])
    exact fun j k h => hi (mem_univ _) (mem_univ _) h
  have bgc : Pairwise fun c d => Disjoint (C c).space (C d).space := by
    intro c d hcd
    apply disjoint_left.mpr
    intro x hxc hxd
    exact disjoint_left.mp (aLv hcd) ((hPc c).symm ▸ mem_image_of_mem g hxc)
      ((hPc d).symm ▸ mem_image_of_mem g hxd)
  have btb : (⋃ c, (C c).space) = convexHull ℝ (t : Set E) ∩ g ⁻¹' (⋃ i, S i) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨c,hc⟩ := mem_iUnion.mp hx
      exact ⟨(hC c).2.2.1 hc,aFO c ((hPc c).symm ▸ mem_image_of_mem g hc)⟩
    · rintro x ⟨hxT,hxS⟩
      obtain ⟨c,hc⟩ := mem_iUnion.mp (a38.symm.subset ⟨mem_image_of_mem g hxT,hxS⟩)
      obtain ⟨y,hy,hyx⟩ := (hPc c).subset hc
      exact mem_iUnion.mpr ⟨c,hgi (hCK c hy) (K.convexHull_subset_space ht hxT) hyx ▸ hy⟩
  refine ⟨γ,hγ,C,fun c => ⟨(hC c).1,(hC c).2.1,(hC c).2.2.1⟩,bgc,btb,?_⟩
  intro c hc
  obtain ⟨x,hxc,hxF⟩ := hc
  have mL7 : g x ∈ P c := (hPc c).symm ▸ mem_image_of_mem g hxc
  obtain ⟨j,hj⟩ := mem_iUnion.mp ((cW c).subset ⟨mL7,mem_image_of_mem g hxF⟩)
  have af9 : P c ∩ g '' F = rim j.val := by
    rw [cW c]
    apply Subset.antisymm
    · intro y hy
      obtain ⟨k,hk⟩ := mem_iUnion.mp hy
      have heq : k.val = j.val := aaRB (k.property.trans j.property.symm)
      exact heq ▸ hk
    · exact fun y hy => mem_iUnion.mpr ⟨j,hy⟩
  obtain ⟨i,hci,_⟩ := (bUU c).cDW
    S (fun i => (sS i).isCompact.isClosed) hdis (aFO c)
  have aj9 := qWz he K hK g hg hgi Q A hmap hA
    S sS hdis alO arx ht ht4 P a98 aLv
    (by simpa only [inter_comm] using a38.symm.subset) c i hci
    (hC c).2.2.1 (hPc c) (L j.val) (hL j.val).1 (hL j.val).2.1 (hL j.val).2.2 af9
  have hsource : (C c).space ∩ F = (L j.val).boundary ℝ := by
    apply Subset.antisymm
    · rintro y ⟨hy,hyF⟩
      obtain ⟨z,hz,hzy⟩ := af9.subset ⟨(hPc c).symm ▸ mem_image_of_mem g hy,mem_image_of_mem g hyF⟩
      exact hgi (hFK ((hL j.val).2.2 hz)) (hCK c hy) hzy ▸ hz
    · intro y hy
      have hyP := gSX j.val (mem_image_of_mem g hy)
      rw [j.property,hPc c] at hyP
      obtain ⟨z,hz,hzy⟩ := hyP
      exact ⟨hgi (hCK c hz) (hFK ((hL j.val).2.2 hy)) hzy ▸ hz,(hL j.val).2.2 hy⟩
  exact hsource.symm ▸ aj9
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaSG
    {E X ι κ : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (Q : K.acf 3 → Qa X V3)
    (hQ : ∀ s j, (e j).symm.trans (Q s) ∈ jz V3)
    (A : K.acf 3 → E →ᴬ[ℝ] V3)
    (hmap : ∀ s, MapsTo g (convexHull ℝ (s.1 : Set E)) (Q s).source)
    (hA : ∀ s, EqOn ((Q s) ∘ g) (A s) (convexHull ℝ (s.1 : Set E)))
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hSV : Disjoint (⋃ i, S i) (g '' K.vertices))
    (u6 : ∀ i a, a ∈ K.faces → a.card = 2 → apP e (S i) K g a)
    (arx : ∀ s,
      a4S (Q s) (⋃ i, S i) g s.1 (A s))
    {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    {r O : Set X} (hr : Qf r)
    (hrS : r ⊆ ⋃ i, S i)
    (hrT : r ⊆ g '' intrinsicFrontier ℝ (convexHull ℝ (t : Set E)))
    (hO : IsOpen O) (hrO : r ⊆ O) :
    ∃ H : X ≃ₜ X,
      (∀ i j, (e i).symm.trans (H.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (H.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      EqOn H id Oᶜ ∧ (∀ j x, H x ∈ S j ↔ x ∈ S j) ∧
      (∀ x ∈ g '' convexHull ℝ (t : Set E),
        H x ∈ interior (g '' convexHull ℝ (t : Set E)) ∨ H x = x) ∧
      H '' r ⊆ interior (g '' convexHull ℝ (t : Set E)) := by
  classical
  apply aaSf e he hcover hr
    (hrT.trans (image_mono (intrinsicFrontier_subset (t.finite_toSet.isCompact_convexHull ℝ).isClosed))) S
  intro y hyr
  obtain ⟨i,hyi⟩ := mem_iUnion.mp (hrS hyr)
  obtain ⟨N,hN,hSN,_,hNS⟩ := eZ1 S sS hdis i
  obtain ⟨x,hx,rfl⟩ := hrT hyr
  obtain ⟨v,hv,hxv⟩ := ((K.indep ht).bYE
    (K.nonempty_of_mem_faces ht) x).mp hx
  have hc : (t.erase v).card = 3 := by rw [Finset.card_erase_of_mem hv,ht4]
  have hs := K.down_closed ht (Finset.erase_subset v t)
    (Finset.card_pos.mp (show 0 < (t.erase v).card by omega))
  let s : K.acf 3 := ⟨t.erase v,hs,hc⟩
  have hex : ∃ H : X ≃ₜ X,
      (∀ i j, (e i).symm.trans (H.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (H.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      EqOn H id (O ∩ N)ᶜ ∧ (∀ y, H y ∈ S i ↔ y ∈ S i) ∧
      (∀ y ∈ g '' convexHull ℝ (t : Set E),
        H y ∈ interior (g '' convexHull ℝ (t : Set E)) ∨ H y = y) ∧
      H (g x) ∈ interior (g '' convexHull ℝ (t : Set E)) := by
    by_cases hxs : x ∈ intrinsicInterior ℝ (convexHull ℝ (s.1 : Set E))
    · exact aaSH he K hK g hg hgi Q hQ A hmap hA
        S sS hdis arx ht ht4 s (Finset.erase_subset v t) hxs i hyi
        (hO.inter hN) ⟨hrO hyr,hSN hyi⟩
    · have hxf : x ∈ intrinsicFrontier ℝ (convexHull ℝ (s.1 : Set E)) := by
        rw [←intrinsicClosure_sdiff_intrinsicInterior]
        exact ⟨subset_intrinsicClosure hxv,hxs⟩
      obtain ⟨w,hw,hxw⟩ := ((K.indep hs).bYE
        (K.nonempty_of_mem_faces hs) x).mp hxf
      have dgL : ((t.erase v).erase w).card = 2 := by rw [Finset.card_erase_of_mem hw,hc]
      have cEo := K.down_closed hs (Finset.erase_subset w (t.erase v))
        (Finset.card_pos.mp (show 0 < ((t.erase v).erase w).card by omega))
      obtain ⟨p,q,hpq,kgb⟩ := Finset.card_eq_two.mp dgL
      have aaSN : ({p,q} : Finset E) ∈ K.faces := kgb ▸ cEo
      have hpqt : ({p,q} : Finset E) ⊆ t := by
        rw [←kgb]
        exact (Finset.erase_subset w _).trans (Finset.erase_subset v _)
      have aPP : x ∈ segment ℝ p q := by
        simpa only [kgb,Finset.coe_pair,convexHull_pair] using hxw
      exact (u6 i {p,q} aaSN (kgb ▸ dgL)).aaSP
        he hgi (hSV.mono_left (subset_iUnion S i)) hpq ht ht4 hpqt ⟨hyi,x,aPP,rfl⟩
        (hO.inter hN) ⟨hrO hyr,hSN hyi⟩
  obtain ⟨H,apQ,_,auH,hHi,dIs,hHx⟩ := hex
  refine ⟨H,apQ,fun y hy => auH (fun h => hy h.1),?_,dIs,hHx⟩
  intro j y
  by_cases hji : j = i
  · subst j
    exact hHi y
  · have hfix (z : X) (hz : z ∈ S j) : H z = z := by
      apply auH
      intro hzN
      exact disjoint_left.mp (hNS j hji) hzN.2 hz
    constructor
    · intro hy
      have heq : H y = y := H.injective (hfix (H y) hy)
      exact heq ▸ hy
    · intro hy
      exact (hfix y hy).symm ▸ hy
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
theorem aoJ.ab1A
    (T : aoJ e R j) {U : Set X}
    (hU : IsOpen U) (hDU : j '' D ⊆ U) :
    ∃ P : uY e R j, MapsTo P.map (D ×ˢ I) U ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        IsOpen ((Subtype.val : R → X) ⁻¹' (P.map '' (D ×ˢ Ioo (-ε) ε))) ∧
        IsOpen ((Subtype.val : frontier R → X) ⁻¹' (P.map '' (Q ×ˢ Ioo (-ε) ε))) := by
  obtain ⟨P, W, hW, hcenter, cCD⟩ := T.ab1B
  let V : Set R := W ∩ (Subtype.val : R → X) ⁻¹' U
  have hV : IsOpen V := hW.inter (hU.preimage continuous_subtype_val)
  have hzero (z : D) :
      (⟨P.map ((z : V2), 0), P.inside ⟨z.property, by norm_num⟩⟩ : R) ∈ V := by
    have heq : (⟨P.map ((z : V2), 0), P.inside ⟨z.property, by norm_num⟩⟩ : R) =
        ⟨j z, T.dKe z.property⟩ := Subtype.ext (P.central z z.property)
    rw [heq]
    exact ⟨hcenter z z.property, hDU ⟨z, z.property, rfl⟩⟩
  have esZ : (Subtype.val : R → X) '' V ⊆ P.map '' (D ×ˢ I) :=
    (image_mono inter_subset_left).trans cCD
  obtain ⟨δ, hδ, aqC, aG1, hopen⟩ := P.ab1C hV hzero esZ
  obtain ⟨P', hP'⟩ := P.mKK hδ (by linarith)
  have hclosed : P'.map '' (D ×ˢ I) = P.map '' (D ×ˢ Icc (-δ) δ) := by
    calc
      P'.map '' (D ×ˢ I) = (P.map ∘ Prod.map id (fun t : ℝ => δ * t)) '' (D ×ˢ I) :=
        image_congr (fun x _ => hP' x)
      _ = P.map '' (D ×ˢ Icc (-δ) δ) := by
        rw [Set.image_comp, prodMap_image_prod, image_id, image_mul_left_Icc' hδ]
        simp only [mul_neg, mul_one]
  have m9y : (Subtype.val : R → X) '' V ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact hy.2
  have lU : MapsTo P'.map (D ×ˢ I) U := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hclosed.subset ⟨x, hx, rfl⟩
    rw [← hxy]
    exact m9y (aG1 hy)
  refine ⟨P', lU, ?_⟩
  intro ε hε au7
  have hopen' : IsOpen ((Subtype.val : R → X) ⁻¹' (P'.map '' (D ×ˢ Ioo (-ε) ε))) := by
    have heq : P'.map '' (D ×ˢ Ioo (-ε) ε) =
        P.map '' (D ×ˢ Ioo (-(δ * ε)) (δ * ε)) := by
      calc
        P'.map '' (D ×ˢ Ioo (-ε) ε) =
            (P.map ∘ Prod.map id (fun t : ℝ => δ * t)) '' (D ×ˢ Ioo (-ε) ε) :=
          image_congr (fun x _ => hP' x)
        _ = P.map '' (D ×ˢ Ioo (-(δ * ε)) (δ * ε)) := by
          rw [Set.image_comp, prodMap_image_prod, image_id, image_mul_left_Ioo hδ, mul_neg]
    rw [heq]
    exact hopen (δ * ε) (mul_pos hδ hε) (by nlinarith)
  exact ⟨hopen', P'.f5G T.rqi au7 hopen'⟩
theorem f7m
    (hR : Qf R) (he : j3 e R)
    (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hDR : MapsTo j D R)
    (kZ : ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q)
    {U : Set X} (hU : IsOpen U) (hDU : j '' D ⊆ U) :
    ∃ P : uY e R j, MapsTo P.map (D ×ˢ I) U ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        IsOpen ((Subtype.val : R → X) ⁻¹' (P.map '' (D ×ˢ Ioo (-ε) ε))) ∧
        IsOpen ((Subtype.val : frontier R → X) ⁻¹' (P.map '' (Q ×ˢ Ioo (-ε) ε))) := by
  obtain ⟨T⟩ := ab1D hR he hj hemb hDR kZ
  exact T.ab1A hU hDU
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Topology Geometry wZ
namespace PoincareMT.aY.dO
local notation "C32" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
local instance : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
noncomputable def nbw
    {X : Type*} [Qb X] {P B S : Set X}
    (hS : S ⊆ P) (H : Ann ≃ₜ S)
    (hmark : ∀ z : Ann, depth 8 (z : ℝ × ℝ) = -1 ∨ depth 8 (z : ℝ × ℝ) = 1 ↔
      (H z : X) ∈ B) (b : Bool) : C(C32, ↥(B ∩ P)) where
  toFun z := ⟨H (ab3 b z), by
    refine ⟨(hmark _).mp ?_, hS (H _).property⟩
    cases b <;> simp [bcZ]⟩
  continuous_toFun :=
    ((continuous_subtype_val.comp H.continuous).comp (b3t b)).subtype_mk _
theorem ab9c
    {X : Type*} [Qb X] [T2Space X] {P B S : Set X}
    [LocallyConnectedSpace P] (hS : S ⊆ P)
    (xO : ∀ x ∈ S, connectedComponentIn P x = S)
    (H : Ann ≃ₜ S)
    (hmark : ∀ z : Ann, depth 8 (z : ℝ × ℝ) = -1 ∨ depth 8 (z : ℝ × ℝ) = 1 ↔
      (H z : X) ∈ B) (b : Bool) :
    IsOpenEmbedding (nbw hS H hmark b) := by
  let i := nbw hS H hmark
  have hi (s : Bool) : Function.Injective (i s) := by
    intro x y hxy
    apply fvv s
    apply H.injective
    exact Subtype.ext (congrArg (fun z : ↥(B ∩ P) => (z : X)) hxy)
  have hdis : Disjoint (range (i b)) (range (i (!b))) := by
    apply disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have heq : ab3 (!b) y = ab3 b x :=
      H.injective (Subtype.ext (congrArg (fun z : ↥(B ∩ P) => (z : X)) hy))
    have hd := congrArg (fun z : Ann => depth 8 (z : ℝ × ℝ)) heq
    cases b <;> norm_num [bcZ] at hd
  let incl : C(↥(B ∩ P), P) := ContinuousMap.inclusion inter_subset_right
  have hSopen : IsOpen (Subtype.val ⁻¹' S : Set P) := by
    let x : S := H (ab3 b 0)
    rw [← xO x x.property, connectedComponentIn_eq_image (hS x.property),
      preimage_image_eq _ Subtype.val_injective]
    exact isOpen_connectedComponent
  have hrange : range (i b) =
      incl ⁻¹' (Subtype.val ⁻¹' S : Set P) ∩ (range (i (!b)))ᶜ := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(H _).property, fun hx => disjoint_left.mp hdis ⟨z, rfl⟩ hx⟩
    · rintro ⟨hxS, bcD⟩
      let y : S := ⟨x, hxS⟩
      have hy : (H (H.symm y) : X) ∈ B := by simpa using x.property.1
      have lW := (hmark (H.symm y)).mpr hy
      have hb : depth 8 (H.symm y : ℝ × ℝ) = if b then 1 else -1 := by
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          Bool.not_true] at *
        · rcases lW with h | h
          · exact h
          · exfalso
            obtain ⟨z, hz⟩ := (beC true).symm.subset h
            apply bcD
            refine ⟨z, Subtype.ext ?_⟩
            change (H (ab3 true z) : X) = x
            rw [hz, H.apply_symm_apply]
        · rcases lW with h | h
          · exfalso
            obtain ⟨z, hz⟩ := (beC false).symm.subset h
            apply bcD
            refine ⟨z, Subtype.ext ?_⟩
            change (H (ab3 false z) : X) = x
            rw [hz, H.apply_symm_apply]
          · exact h
      obtain ⟨z, hz⟩ := (beC b).symm.subset hb
      refine ⟨z, Subtype.ext ?_⟩
      change (H (ab3 b z) : X) = x
      rw [hz, H.apply_symm_apply]
  exact ⟨((i b).continuous.isClosedEmbedding (hi b)).isEmbedding, hrange ▸
    (hSopen.preimage incl.continuous).inter
      (isCompact_range (i (!b)).continuous).isClosed.isOpen_compl⟩
theorem ab9d
    {X Y : Type*} [Qb X] [T2Space X] [Qb Y] [T2Space Y]
    {P B S : Set X} [LocallyConnectedSpace P] (hS : S ⊆ P)
    (xO : ∀ x ∈ S, connectedComponentIn P x = S)
    (H : Ann ≃ₜ S)
    (hmark : ∀ z : Ann, depth 8 (z : ℝ × ℝ) = -1 ∨ depth 8 (z : ℝ × ℝ) = 1 ↔
      (H z : X) ∈ B)
    (q : C(↥(B ∩ P), Y)) (hq : IsCoveringMap q) (b : Bool) :
    IsCoveringMap (q.comp (nbw hS H hmark b)) := by
  exact isLocalHomeomorph_iff_isCoveringMap.mp
    (hq.isLocalHomeomorph.comp
      (ab9c hS xO H hmark b).isLocalHomeomorph)
end PoincareMT.aY.dO
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "C32" => AddCircle (4 * (8 : ℝ))
local notation "Q0" => afz.trans ahg
theorem ab81
    {ι : Type*} (e : ι → Qa X0 V3)
    (phi psi : C(H0, H0)) {R A : Set X0}
    (heR : j3 e R) (hA : Qf A) (hAR : A ⊆ interior R)
    (nT : ∀ x ∉ A, q5 psi x = q5 phi x)
    {theta other : C0} (hne : theta ≠ other)
    (hreg : bEk e R phi theta)
    {a b : ℝ}
    (hN : j3 e (R ∩ wM psi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (R ∩ wM psi ⁻¹' AddCircle.nV p a b) =
      ((R ∩ wM psi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ wM psi ⁻¹' {theta}) ∪
          (R ∩ wM psi ⁻¹' {other})))
    (hcover : IsCoveringMap (bnJ phi (frontier R) theta))
    {S : Set X0} (hS : S ⊆ R ∩ wM psi ⁻¹' {theta})
    (xO : ∀ x ∈ S, connectedComponentIn
      (R ∩ wM psi ⁻¹' {theta}) x = S)
    (H : m9 8 1 ≃ₜ S)
    (hmark : ∀ z : m9 8 1,
      depth 8 (z : ℝ × ℝ) = -1 ∨ depth 8 (z : ℝ × ℝ) = 1 ↔
        (H z : X0) ∈ frontier R)
    (side : Bool) :
    IsCoveringMap (fun z : C32 =>
      (Q0 (q5 psi (H (dO.ab3 side z)))).1.1) := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let P := R ∩ wM psi ⁻¹' {theta}
  obtain ⟨s, F, K, B, g, hFc, hFi, _, hK, _, _, hKs, _, abw, _, hFg, hgP, _⟩ :=
    kqh e phi psi heR hA hAR nT hne hreg hN cW
  have hFK (x : X0) (hx : x ∈ P) : F x ∈ K.space := hKs.symm.subset ⟨x, hx, rfl⟩
  have hgF (x : X0) (hx : x ∈ P) : g (F x) = x := hFi (hFg (F x) (hFK x hx))
  let HK : K.space ≃ₜ P := Homeomorph.gPr g F K.space P
    abw.continuousOn hFc.continuousOn
    (fun z hz => hgP.subset ⟨z, hz, rfl⟩) hFK hFg hgF
  let : LocallyPathConnectedSpace K.space := K.locallyPathConnectedSpace_of_finite hK
  let : LocallyPathConnectedSpace P := HK.isQuotientMap.locallyPathConnectedSpace
  have hset : frontier R ∩ P = frontier R ∩ wM psi ⁻¹' {theta} := by
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.2.2⟩,
      fun hx => ⟨hx.1, heR.closed.frontier_subset hx.1, hx.2⟩⟩
  let T := Homeomorph.setCongr hset
  let q := (bnJ psi (frontier R) theta).comp ⟨T, T.continuous⟩
  have hq : IsCoveringMap q :=
    (rto phi psi hAR nT theta hcover).comp_homeomorph T
  have h := dO.ab9d hS xO H hmark q hq side
  convert h using 1
  funext z
  rfl
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
open Classical in
theorem rs9
    {ι : Type*} (e : ι → Qa X0 V3)
    (phi psi : C(H0, H0)) {R A : Set X0}
    (heR : j3 e R) (hA : Qf A) (hAR : A ⊆ interior R)
    (nT : ∀ x ∉ A, q5 psi x = q5 phi x)
    {theta other : C0} (hne : theta ≠ other)
    (hreg : bEk e R phi theta)
    {a b : ℝ}
    (hN : j3 e (R ∩ wM psi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (R ∩ wM psi ⁻¹' AddCircle.nV p a b) =
      ((R ∩ wM psi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ wM psi ⁻¹' {theta}) ∪
          (R ∩ wM psi ⁻¹' {other})))
    (T : Set X0) (hT : T ⊆ R ∩ wM psi ⁻¹' {theta})
    (xO : ∀ x ∈ T, connectedComponentIn
      (R ∩ wM psi ⁻¹' {theta}) x = T)
    (lW : (T ∩ frontier R).Nonempty) (x : T)
    [IsCyclic (Qd T x)] [Nontrivial (Qd T x)] :
    ∃ H : m9 8 1 ≃ₜ T, ∃ f : (ℝ × ℝ) → X0,
      e5 e f (m9 8 1) ∧
      (∀ z : m9 8 1, f z = (H z : X0)) ∧
      ∀ z : m9 8 1,
        depth 8 (z : ℝ × ℝ) = -1 ∨ depth 8 (z : ℝ × ℝ) = 1 ↔
          (H z : X0) ∈ frontier R := by
  classical
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let S := R ∩ wM psi ⁻¹' {theta}
  obtain ⟨s, F, K, B, g, hFc, hFi, _, hK, hBK, _, hKs, hBs,
    abw, hgi, hFg, hgS, hpure, k9, abz,
    m, J, gamma, hJ, hdis, hcover, q7⟩ :=
    kqh e phi psi heR hA hAR nT hne hreg hN cW
  let : DecidableEq (s → ℝ × V3) := Classical.decEq _
  have hFK (y : X0) (hy : y ∈ S) : F y ∈ K.space := hKs.symm.subset ⟨y, hy, rfl⟩
  have hgF (y : X0) (hy : y ∈ S) : g (F y) = y := hFi (hFg (F y) (hFK y hy))
  have cYL : IsConnected T := by
    rw [← xO x x.property]
    exact isConnected_connectedComponentIn_iff.mpr (hT x.property)
  obtain ⟨D, hD⟩ := K.fvN hK
    (cYL.image F hFc.continuousOn) (by
      rintro _ ⟨y, hy, rfl⟩
      exact hFK y (hT hy))
  let P := K.abX D
  have hPK : P.space ⊆ K.space := SimplicialComplex.zV (K.aqj D)
  have hPg : g '' P.space = T := by
    apply Subset.antisymm
    · rw [← xO x x.property]
      apply ((K.bD4 D).isConnected.image g
        (abw.continuousOn.mono hPK)).isPreconnected.subset_connectedComponentIn
      · exact ⟨F x, hD ⟨x, x.property, rfl⟩, hgF x (hT x.property)⟩
      · rintro _ ⟨z, hz, rfl⟩
        exact hgS.subset ⟨z, hPK hz, rfl⟩
    · intro y hy
      exact ⟨F y, hD ⟨y, hy, rfl⟩, hgF y (hT hy)⟩
  have hFT : F '' T = P.space := by
    apply Subset.antisymm hD
    intro z hz
    exact ⟨g z, hPg.subset ⟨z, hz, rfl⟩, hFg z (hPK hz)⟩
  let HC : P.space ≃ₜ T := Homeomorph.gPr g F P.space T
    (abw.continuousOn.mono hPK) hFc.continuousOn
    (fun z hz => hPg.subset ⟨z, hz, rfl⟩)
    (fun y hy => hFT.subset ⟨y, hy, rfl⟩)
    (fun z hz => hFg z (hPK hz)) (fun y hy => hgF y (hT hy))
  have hHC (z : P.space) : (HC z : X0) = g z := rfl
  have a5y (z : s → ℝ × V3) (hz : z ∈ K.space) : g z ∈ frontier R ↔ z ∈ B.space := by
    rw [hBs]
    constructor
    · intro hzr
      exact ⟨g z, ⟨hgS.subset ⟨z, hz, rfl⟩, hzr⟩, hFg z hz⟩
    · rintro ⟨y, hy, heq⟩
      have hgy : g z = y := hFi ((hFg z hz).trans heq.symm)
      exact hgy.symm ▸ hy.2
  obtain ⟨r, _, aqt⟩ := K.ab7F B hK hpure
    (by intro v hv; convert! abz v hv) k9
    J gamma hJ hdis (hcover.trans hBs.symm) q7
  obtain ⟨hP, _, _, bUU, _, hJd, ab7G, nbl, _, _⟩ := aqt D
  let β := {i : Fin m // r i = D}
  let : Fintype β := Fintype.ofFinite β
  have hβ : Nonempty β := by
    obtain ⟨y, hyT, hyr⟩ := lW
    have hyP : F y ∈ P.space := hFT.subset ⟨y, hyT, rfl⟩
    have hyB : F y ∈ B.space := (a5y (F y) (hPK hyP)).mp
      ((hgF y (hT hyT)).symm ▸ hyr)
    obtain ⟨i, _⟩ := mem_iUnion.mp (nbl.symm.subset ⟨hyP, hyB⟩)
    exact ⟨i⟩
  let : Nonempty β := hβ
  let BP := P ⊓ B
  have kcz : BP.space = P.space ∩ B.space :=
    K.c4R P B (K.aqj D) hBK
  have hBPM (z : s → ℝ × V3) (hz : z ∈ P.space) : g z ∈ frontier R ↔ z ∈ BP.space := by
    rw [kcz, mem_inter_iff, and_iff_right hz]
    exact a5y z (hPK hz)
  obtain ⟨U, hU, hUP⟩ := rrm K hK D
  have hTU : T = S ∩ F ⁻¹' U := by
    ext y
    constructor
    · intro hy
      have hyP := hFT.subset ⟨y, hy, rfl⟩
      exact ⟨hT hy, (hUP.symm.subset hyP).2⟩
    · rintro ⟨hyS, hyU⟩
      have hyP := hUP.subset ⟨hFK y hyS, hyU⟩
      exact (hgF y hyS) ▸ hPg.subset ⟨F y, hyP, rfl⟩
  have hlocal := rrz e (hU.preimage hFc) hTU
    (rta e phi psi heR hA hAR nT hne hreg hN cW)
  let xP := HC.symm x
  let nbn := HC.symm.bjn x
  let : IsCyclic (Qd P.space xP) := isCyclic_of_surjective nbn nbn.surjective
  let : Nontrivial (Qd P.space xP) := nbn.injective.nontrivial
  obtain ⟨order, fyu, afAE, hlo, hhi, f, hf, hfeq⟩ :=
    ab7I e hN
      (by intro y hy; rw [cW]; exact Or.inr (Or.inl (hT hy)))
      P BP hP inf_le_left HC g hHC (abw.restrict_finite P hP hPK) hBPM hlocal
      (fun i : β => J i.val) (fun i => le_inf (hJd i).1 (hJd i).2.1)
      ab7G (nbl.trans kcz.symm) (fun i => gamma i.val) (fun i => (hJd i).2.2.2)
      bUU.isConnected xP
  refine ⟨fyu.trans HC, f, hf, fun z => (hfeq z).trans (hHC (fyu z)).symm, ?_⟩
  intro z
  change depth 8 (z : ℝ × ℝ) = -1 ∨ depth 8 (z : ℝ × ℝ) = 1 ↔ g (fyu z) ∈ frontier R
  rw [hlo z, hhi z, a5y (fyu z) (hPK (fyu z).property)]
  have hm : (fyu z : s → ℝ × V3) ∈ B.space ↔
      ∃ i : β, (fyu z : s → ℝ × V3) ∈ (J i.val).space := by
    rw [← mem_iUnion, nbl, mem_inter_iff, and_iff_right (fyu z).property]
  rw [hm]
  constructor
  · rintro (hl | hr)
    · exact ⟨order false, hl⟩
    · exact ⟨order true, hr⟩
  · rintro ⟨i, hi⟩
    obtain ⟨b, rfl⟩ := order.surjective i
    cases b
    · exact Or.inl hi
    · exact Or.inr hi
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.SimplicialComplex
theorem rsa
    {E X : Type*} [Qc E] [Qe ℝ E] [Qb X]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : E → X)
    (hg : ContinuousOn g K.space) :
    ∃ (n : ℕ) (T : Fin n → Set X), (⋃ i, T i) = g '' K.space ∧
      ∀ i, IsConnected (T i) := by
  classical
  let : Fintype K.faces := hK.fintype
  let index : Fin (Fintype.card K.faces) ≃ K.faces := (Fintype.equivFin K.faces).symm
  let T (i : Fin (Fintype.card K.faces)) := g '' convexHull ℝ ((index i).val : Set E)
  refine ⟨Fintype.card K.faces, T, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
      exact mem_image_of_mem g (K.convexHull_subset_space (index i).property hy)
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨s, hs, hys⟩ := mem_space_iff.mp hy
      refine mem_iUnion.mpr ⟨index.symm ⟨s, hs⟩, ?_⟩
      change g y ∈ g '' convexHull ℝ ((index (index.symm ⟨s, hs⟩)).val : Set E)
      rw [index.apply_symm_apply]
      exact mem_image_of_mem g hys
  · intro i
    apply IsConnected.image _ g (hg.mono (K.convexHull_subset_space (index i).property))
    apply (convex_convexHull ℝ _).isConnected
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces (index i).property
    exact ⟨v, subset_convexHull ℝ _ hv⟩
end Geometry.SimplicialComplex
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
theorem rtj
    {ι : Type*} (e : ι → Qa X0 V3)
    (phi psi : C(H0, H0)) {R A : Set X0}
    (heR : j3 e R) (hA : Qf A) (hAR : A ⊆ interior R)
    (nT : ∀ x ∉ A, q5 psi x = q5 phi x)
    {theta other : C0} (hne : theta ≠ other)
    (hreg : bEk e R phi theta)
    {a b : ℝ}
    (hN : j3 e (R ∩ wM psi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (R ∩ wM psi ⁻¹' AddCircle.nV p a b) =
      ((R ∩ wM psi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ wM psi ⁻¹' {theta}) ∪
          (R ∩ wM psi ⁻¹' {other}))) :
    ∃ (n : ℕ) (T : Fin n → Set X0),
      (⋃ i, T i) = R ∩ wM psi ⁻¹' {theta} ∧
      ∀ i, IsConnected (T i) := by
  obtain ⟨s, F, K, B, g, _, _, _, hK, _, _, _, _, hg, _, _, hgs, _⟩ :=
    kqh e phi psi heR hA hAR nT hne hreg hN cW
  obtain ⟨n, T, hT, hc⟩ := K.rsa hK g hg.continuousOn
  exact ⟨n, T, hT.trans hgs, hc⟩
theorem ab8r
    {ι : Type*} (e : ι → Qa X0 V3)
    (phi psi : C(H0, H0)) {R A : Set X0}
    (heR : j3 e R) (hA : Qf A) (hAR : A ⊆ interior R)
    (nT : ∀ x ∉ A, q5 psi x = q5 phi x)
    {a b : ℝ} (hne : (a : C0) ≠ (b : C0))
    (hreg : ∀ theta ∈ ({a, b} : Set ℝ), bEk e R phi (theta : C0))
    (hN : j3 e (R ∩ wM psi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (R ∩ wM psi ⁻¹' AddCircle.nV p a b) =
      ((R ∩ wM psi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ wM psi ⁻¹' {(a : C0)}) ∪
          (R ∩ wM psi ⁻¹' {(b : C0)}))) :
    ∃ (n : ℕ) (T : Fin n → Set X0),
      (⋃ i, T i) = (R ∩ wM psi ⁻¹' {(a : C0)}) ∪
        (R ∩ wM psi ⁻¹' {(b : C0)}) ∧
      ∀ i, IsConnected (T i) := by
  obtain ⟨n, T, hT, hcT⟩ := rtj
    e phi psi heR hA hAR nT hne (hreg a (Or.inl rfl)) hN cW
  obtain ⟨m, U, hU, hcU⟩ := rtj
    e phi psi heR hA hAR nT hne.symm (hreg b (Or.inr rfl)) hN
      (by simpa only [union_comm] using cW)
  let index : Fin (n + m) ≃ Fin n ⊕ Fin m := finSumFinEquiv.symm
  let V : Fin (n + m) → Set X0 := fun i => Sum.elim T U (index i)
  refine ⟨n + m, V, ?_, ?_⟩
  · rw [← hT, ← hU]
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      cases h : index i with
      | inl j => exact Or.inl (mem_iUnion.mpr ⟨j, by simpa [V, h] using hi⟩)
      | inr j => exact Or.inr (mem_iUnion.mpr ⟨j, by simpa [V, h] using hi⟩)
    · rintro (hx | hx)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨index.symm (Sum.inl i), by simpa [V] using hi⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨index.symm (Sum.inr i), by simpa [V] using hi⟩
  · intro i
    cases h : index i with
    | inl j => simpa [V, h] using hcT j
    | inr j => simpa [V, h] using hcU j
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
theorem ab3u
    {ι : Type*} (e : ι → Qa X0 V3)
    (phi : C(H0, H0)) (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R S : Set X0} (he : j3 e R) (hS : Qf S) (hSR : S ⊆ R)
    {c alpha beta d a b : ℝ}
    (aal : c < alpha) (aam : beta < c + p)
    (ha : d < a) (hb : b < d + p)
    (fO : R ⊆ rG phi ⁻¹' AddCircle.nV p alpha beta)
    (kJ : R ⊆ wM phi ⁻¹' AddCircle.nV p a b)
    (theta : C0) (apq : S ⊆ aau phi ⁻¹' {theta})
    (hconn : IsPathConnected S)
    (hinj : ∀ x : S, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X0)) x))
    (fq : (S ∩ frontier R).Nonempty)
    (hlocal : ∀ x ∈ S, ∃ T : Qa X0 V3,
      x ∈ T.source ∧ (∀ i, (e i).symm.trans T ∈ jz V3) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0) ∧ Disjoint T.source (frontier R)) ∨
        ∃ (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          psi.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0 ∧ 0 ≤ psi (T y)) ∧
          ∀ y ∈ T.source, y ∈ frontier R ↔ psi (T y) = 0)) :
    ∃ (H : D ≃ₜ S) (j : V2 → X0), e5 e j D ∧
      Topology.IsEmbedding (fun z : D => j z) ∧ MapsTo j D R ∧
      (∀ z : D, j z = (H z : X0)) ∧ j '' D = S ∧
      ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q := by
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  let : SimplyConnectedSpace S := rre
    phi F aal aam ha hb (hSR.trans fO) (hSR.trans kJ)
    theta apq hconn hinj
  obtain ⟨H, j, hj, hji, hjH, hjS, lW⟩ :=
    ab3v e a09
      he hS hlocal fq
  refine ⟨H, j, hj, hji, ?_, hjH, hjS, lW⟩
  intro z hz
  exact hSR (hjS.subset (mem_image_of_mem j hz))
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry amA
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
open Classical in
theorem abZs
    {α β : Type*} (e : α → Qa X V3)
    (d : β → Qa X V3)
    (hd : aex (Fin 1) (Fin 2) L d) (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F0 : (ContinuousMap.id H).HomotopyRel phi B)
    {u v : ℝ} {theta theta' : C}
    (heN : j3 e (wQ phi u v))
    (cW : frontier (wQ phi u v) = (wQ phi u v ∩ frontier R) ∪
      (v7 phi theta ∪ v7 phi theta'))
    (hAB : Disjoint (v7 phi theta) (v7 phi theta'))
    (aij : ∀ x ∈ v7 phi theta ∩ frontier R,
      ∃ (psi lambda : V3 →ᴬ[ℝ] ℝ) (w z : V3) (G : Qa X V3),
        psi.contLinear w = 1 ∧ psi.contLinear z = 0 ∧ lambda.contLinear z = 1 ∧
        x ∈ G.source ∧ psi (G x) = 0 ∧
        (∀ i, (e i).symm.trans G ∈ jz V3) ∧
        (∀ y ∈ G.source, y ∈ wQ phi u v ↔ 0 ≤ psi (G y)) ∧
        (∀ y ∈ G.source, y ∈ wQ phi u v ∩ frontier R ↔
          psi (G y) = 0 ∧ 0 ≤ lambda (G y)) ∧
        ∀ y ∈ G.source, y ∈ v7 phi theta ↔
          psi (G y) = 0 ∧ lambda (G y) ≤ 0)
    (hinj : ∀ x : v7 phi theta, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(v7 phi theta, X)) x)) :
    ∃ (s : Finset R) (F : X → (s → ℝ × V3)) (S : Set X)
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (J : Bool → SimplicialComplex ℝ (s → ℝ × V3))
      (G : K.space ≃ₜ S) (g : (s → ℝ × V3) → X)
      (gamma : ∀ side, Q2 ≃ₜ (J side).space)
      (delta : ∀ side, C ≃ₜ (J side).space)
      (hJK : ∀ side, J side ≤ K),
      Qg F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      InjOn F R ∧ S ⊆ v7 phi theta ∧
      (∀ x ∈ S, connectedComponentIn (v7 phi theta) x = S) ∧
      K.faces.Finite ∧ K.space = F '' S ∧
      (∀ x : S, (G.symm x : s → ℝ × V3) = F x) ∧
      (∀ z : K.space, (G z : X) = g z) ∧
      e5 e g K.space ∧
      (∀ t ∈ K.faces, ∃ q ∈ K.faces, q.card = 3 ∧ t ⊆ q) ∧
      (∀ w ∈ K.vertices, IsConnected (K.link w).space) ∧ IsPathConnected K.space ∧
      (∀ t ∈ K.faces, t.card = 2 →
        {q : Finset (s → ℝ × V3) | q ∈ K.faces ∧ q.card = 3 ∧ t ⊆ q}.ncard =
          if ∃ side, t ∈ (J side).faces then 1 else 2) ∧
      Pairwise (fun a b => Disjoint (J a).space (J b).space) ∧
      (∀ side, (gamma side).f8) ∧
      (∀ side c, (delta side c : s → ℝ × V3) = F (aU9 phi theta F0
        (aQb side) (beK side) c : X)) ∧
      (∀ side c, (aU9 phi theta F0 (aQb side)
        (beK side) c : X) ∈ S) ∧
      ∀ side, Function.Bijective (FundamentalGroup.map
        (ContinuousMap.inclusion (SimplicialComplex.zV (hJK side))) (delta side 0)) ∧
        ∀ x : (J side).space,
          ∃ c : Qa ((J side).space × Ico (0 : ℝ) 1) K.space,
            aeM x ∈ c.source ∧ ∀ a, aeM a ∈ c.source →
              c (aeM a) = Set.inclusion (SimplicialComplex.zV (hJK side)) a := by
  classical
  obtain ⟨s, F, K0, A, J, aHC, g, j, gamma, hFc, hF, hFi, hK0, _, _,
    _, _, hHF, hHg, abw, _, _, hpure, k9, abz, _, hJA, hdis, _, _, _,
    kN, hval⟩ :=
    abZJ
      e d hd phi jw F0 heN cW hAB aij
  let : DecidableEq (s → ℝ × V3) := Classical.decEq _
  let delta (side : Bool) : C ≃ₜ (J side).space :=
    (eEl phi theta F0 (aQb side)
      (beK side)).trans ((j side).symm.trans (gamma side))
  have hdelta (side : Bool) (c : C) : (delta side c : s → ℝ × V3) =
      F (aU9 phi theta F0 (aQb side)
        (beK side) c : X) := by
    change (gamma side ((j side).symm
      (eEl phi theta F0 (aQb side)
        (beK side) c)) : s → ℝ × V3) = _
    rw [hval, (j side).apply_symm_apply]
    rfl
  obtain ⟨U, hU, collar, hbase⟩ := abVx e phi F0 heN cW hAB (by
    intro x hx
    obtain ⟨psi, lambda, w, z, T, hw, hz, hlz, hxT, _, _, abC, hold, zW⟩ := aij x hx
    exact ⟨psi, lambda, w, z, T, hw, hz, hlz, hxT, abC, hold, zW⟩)
  obtain ⟨D, hJD, hP, hpP, hlP, hcP, heP, lW⟩ :=
    abZM phi theta F0 K0 hK0 aHC F hFc hHF
      (fun t ht => by
        obtain ⟨q, hq, htq, hqc⟩ := hpure t ht
        exact ⟨q, hq, hqc, htq⟩)
      (by intro w hw; convert! abz w hw) J (fun side => (hJA side).2.1)
      gamma (fun side => (kN side).1)
      k9 delta hdelta hinj hU collar hbase
  obtain ⟨S, G, hSF, xO, hG, hGF⟩ :=
    m9e K0 hK0 aHC F hFc hHF D
  have hPS : (K0.abX D).space = F '' S := by
    ext z
    constructor
    · intro hz
      exact ⟨G ⟨z, hz⟩, (G ⟨z, hz⟩).property, by rw [← hGF, G.symm_apply_apply]⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← hGF ⟨x, hx⟩]
      exact (G.symm ⟨x, hx⟩).property
  have hpoint (side : Bool) (c : C) :
      (G (Set.inclusion (SimplicialComplex.zV (hJD side)) (delta side c)) : X) =
        (aU9 phi theta F0 (aQb side)
          (beK side) c : X) := by
    rw [hG]
    apply congrArg Subtype.val
    apply aHC.symm.injective
    apply Subtype.ext
    rw [aHC.symm_apply_apply, hHF]
    exact hdelta side c
  refine ⟨s, F, S, K0.abX D, J, G, g, gamma, delta, hJD,
    hFc, hF, hFi, hSF, xO, hP, hPS, hGF, ?_, ?_, hpP, ?_, hcP,
    heP, hdis, fun side => (kN side).1, hdelta, ?_, lW⟩
  · intro z
    rw [hG, hHg]
  · exact abw.restrict_finite _ hP
      (SimplicialComplex.zV (K0.aqj D))
  · intro w hw
    convert! hlP w hw
  · intro side c
    rw [← hpoint side c]
    exact (G _).property
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
theorem abYr
    {ι : Type*} (e : ι → Qa X V3) {N S : Set X}
    (he : j3 e N) (hN : Qf N) (hSne : S.Nonempty)
    (hSF : S ⊆ frontier N)
    (xO : ∀ x ∈ S, connectedComponentIn (frontier N) x = S)
    (bFz : ∀ x : S, IsCyclic (Qd S x)) :
    Nonempty (oG e S) := by
  classical
  let h := (Homeomorph.refl (Fin 1 → ℝ)).prodCongr
    (aHc (Fin 2))
  let : T2Space X := h.isEmbedding.t2Space
  obtain ⟨x, hx⟩ := hSne
  have bg0 : N.Nonempty := ⟨x, he.closed.frontier_subset (hSF hx)⟩
  obtain ⟨s, F, K, A, aHC, g, HB, hFc, _, hK, hAK, hA, _, _, hAs,
    hH, _, hg, abw, _, _, fq, ac6, hpure, k9, abz⟩ :=
    he.eiY hN bg0
  let q : (s → ℝ × V3) → X := fun z => g z
  have hqi : InjOn q K.space := by
    intro z hz w hw hzw
    have hh : aHC.symm ⟨z, hz⟩ = aHC.symm ⟨w, hw⟩ :=
      Subtype.ext ((hg ⟨z, hz⟩).symm.trans (hzw.trans (hg ⟨w, hw⟩)))
    exact congrArg Subtype.val (aHC.symm.injective hh)
  have hqF (y : X) (hy : y ∈ N) : q (F y) = y := by
    rw [← hH ⟨y, hy⟩]
    exact (hg (aHC ⟨y, hy⟩)).trans
      (congrArg Subtype.val (aHC.symm_apply_apply ⟨y, hy⟩))
  have b6w : IsConnected S := by
    rw [← xO x hx]
    exact isConnected_connectedComponentIn_iff.mpr (hSF hx)
  have hFA : F '' S ⊆ A.space := by
    rw [hAs]
    exact image_mono hSF
  obtain ⟨D, hD⟩ := A.fvN hA
    (b6w.image F hFc.continuousOn) hFA
  let J := A.abX D
  have hJA : J ≤ A := A.aqj D
  have hJK : J ≤ K := hJA.trans hAK
  have hJs : J.space ⊆ K.space := SimplicialComplex.zV hJK
  have aCe : MapsTo q A.space (frontier N) := fun z hz =>
    (fq z (SimplicialComplex.zV hAK hz)).mpr hz
  have hxJ : F x ∈ J.space := hD (mem_image_of_mem F hx)
  have hqS : q '' J.space = S := by
    apply Subset.antisymm
    · rw [← xO x hx]
      apply ((A.bD4 D).isConnected.image q
        (abw.continuousOn.mono hJs)).isPreconnected.subset_connectedComponentIn
      · exact ⟨F x, hxJ, hqF x (he.closed.frontier_subset (hSF hx))⟩
      · rintro _ ⟨z, hz, rfl⟩
        exact aCe (SimplicialComplex.zV hJA hz)
    · intro y hy
      exact ⟨F y, hD (mem_image_of_mem F hy), hqF y (he.closed.frontier_subset (hSF hy))⟩
  have hJ : J.faces.Finite := hA.subset hJA
  let : CompactSpace J.space := isCompact_iff_compactSpace.mp
    (J.adC hJ)
  let HC0 : J.space ≃ q '' J.space := Equiv.Set.imageOfInjOn q J.space (hqi.mono hJs)
  have fxm : Qg HC0 := (abw.continuousOn.mono hJs).domRestrict.subtype_mk _
  let HC : J.space ≃ₜ S :=
    (HC0.toHomeomorphOfContinuousClosed fxm fxm.isClosedMap).trans (Homeomorph.setCongr hqS)
  let z : J.space := ⟨F x, hxJ⟩
  let : IsCyclic (Qd S (HC z)) := bFz (HC z)
  let : IsCyclic (Qd J.space z) :=
    isCyclic_of_injective (FundamentalGroup.map ⟨HC, HC.continuous⟩ z)
      (FundamentalGroup.dJ2 ⟨HC, HC.continuous⟩
        ⟨HC.symm, HC.symm.continuous⟩ HC.left_inv z)
  have aaW := abYq e
    he.cover he.compatible K A hK hAK q N abw hqi aCe
    (by intro p hp; convert! ac6 p hp)
    hpure k9 (by intro p hp; convert! abz p hp) D z
  change Nonempty (oG e (q '' J.space)) at aaW
  rw [hqS] at aaW
  exact aaW
theorem m8S
    {α β : Type*} (e : α → Qa X V3)
    (d : β → Qa X V3) (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F0 : (ContinuousMap.id H).HomotopyRel phi B)
    {u v : ℝ} {theta theta' : C}
    (heN : j3 e (wQ phi u v))
    (cW : frontier (wQ phi u v) = (wQ phi u v ∩ frontier R) ∪
      (v7 phi theta ∪ v7 phi theta'))
    (hAB : Disjoint (v7 phi theta) (v7 phi theta'))
    (aij : ∀ x ∈ v7 phi theta ∩ frontier R,
      ∃ (psi lambda : V3 →ᴬ[ℝ] ℝ) (w z : V3) (G : Qa X V3),
        psi.contLinear w = 1 ∧ psi.contLinear z = 0 ∧ lambda.contLinear z = 1 ∧
        x ∈ G.source ∧ psi (G x) = 0 ∧
        (∀ i, (e i).symm.trans G ∈ jz V3) ∧
        (∀ y ∈ G.source, y ∈ wQ phi u v ↔ 0 ≤ psi (G y)) ∧
        (∀ y ∈ G.source, y ∈ wQ phi u v ∩ frontier R ↔
          psi (G y) = 0 ∧ 0 ≤ lambda (G y)) ∧
        ∀ y ∈ G.source, y ∈ v7 phi theta ↔
          psi (G y) = 0 ∧ lambda (G y) ≤ 0)
    (hinj : ∀ x : v7 phi theta, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(v7 phi theta, X)) x))
    {S : Set X} (hSne : S.Nonempty) (hS : S ⊆ v7 phi theta)
    (xO : ∀ x ∈ S, connectedComponentIn (v7 phi theta) x = S)
    (lW : Disjoint S (frontier R)) :
    Nonempty (oG e S) := by
  let h := (Homeomorph.refl (Fin 1 → ℝ)).prodCongr
    (aHc (Fin 2))
  let : T2Space X := h.isEmbedding.t2Space
  obtain ⟨s, F, K, A, aHC, g, _, _, _, hK, _⟩ :=
    gXT e d phi jw F0 heN cW hAB aij
  have hSF : S ⊆ frontier (wQ phi u v) := by
    intro x hx
    rw [cW]
    exact Or.inr (Or.inl (hS hx))
  have oL := abYs phi theta theta' K hK aHC
    heN.closed cW hAB hS xO lW
  apply abYr e heN (bRh phi u v)
    hSne hSF oL
  intro x
  let : IsCyclic (Qd (v7 phi theta) ((ContinuousMap.inclusion hS) x)) :=
    abYi phi theta F0 _ (hinj _)
  exact isCyclic_of_injective (FundamentalGroup.map (ContinuousMap.inclusion hS) x)
    (FundamentalGroup.e4S hS xO x)
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry AbstractSimplicialComplex
open PoincareMT.aY PoincareMT.aY.dO
open Poincare.Topology.Orientation.ProjectivePlane
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type} [Qb X] {e : ι → Qa X V3}
  {S : SimplicialComplex ℝ (V1 × V2)} {g : (V1 × V2) → X}
  {r : X → ℝ} {C R : Set X} {st : Stage e S g r C} {F : Bool → Set X}
theorem bw9.ks0 (P : bw9 st R F) :
    P.mark.vertices = (P.aia false).vertices ∪ (P.aia true).vertices := by
  ext v
  change {v} ∈ P.mark.faces ↔ {v} ∈ (P.aia false).faces ∨ {v} ∈ (P.aia true).faces
  rw [P.cV3]
  rfl
theorem bw9.rCM (P : bw9 st R F) (b : Bool) :
    ∀ s ∈ P.model.boundary.faces,
      (∀ v ∈ s, v ∈ (P.aia b).vertices) → s ∈ (P.aia b).faces := by
  intro s hs hv
  have hmark : s ∈ P.mark.faces := P.e2M s (P.model.boundary_le hs) (by
    intro v hvs
    rw [P.ks0]
    cases b
    · exact Or.inl (hv v hvs)
    · exact Or.inr (hv v hvs))
  rw [P.cV3] at hmark
  obtain ⟨v, hvs⟩ := P.model.boundary.nonempty_of_mem_faces hs
  cases b
  · rcases hmark with hm | hm
    · exact hm
    · exact (disjoint_left.mp P.disjoint
        ((P.aia false).subset_space (hv v hvs) (Finset.mem_singleton_self _))
        ((P.aia true).subset_space hm hvs)).elim
  · rcases hmark with hm | hm
    · exact (disjoint_left.mp P.disjoint ((P.aia false).subset_space hm hvs)
        ((P.aia true).subset_space (hv v hvs) (Finset.mem_singleton_self _))).elim
    · exact hm
theorem bw9.gZy (P : bw9 st R F) :
    letI : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
    Disjoint (P.model.boundary.ai9 (P.aia false)).space
      (P.model.boundary.ai9 (P.aia true)).space := by
  classical
  let : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
  apply P.model.boundary.q5a
    (P.aia false) (P.aia true) ?_ P.disjoint
  intro s hs hv
  have hm := P.e2M s (P.model.boundary_le hs)
    (fun v hvs ↦ P.ks0.symm.subset (hv v hvs))
  exact P.cV3.subset hm
theorem bw9.acBk
    (P : bw9 st R F) (O : aqA st.Carrier) :
    letI : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
    ∃ (n : Bool → ℕ) (p : ∀ b, Fin (n b + 3) → (P.model.sample → ℝ × V3)),
      (∀ b, Function.Injective (p b)) ∧
      (∀ b, range (p b) = (P.aia b).vertices) ∧
      (∀ b s, s ∈ (P.aia b).faces ↔ s.Nonempty ∧
        ∃ j : Fin (n b + 3), s ⊆ {p b j, p b (finRotate (n b + 3) j)}) ∧
      ∀ b, Nonempty (cEJ P.model.boundary (P.aia b) (p b)) := by
  classical
  let : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
  have hR (b : Bool) : (P.aia b).faces.Finite :=
    P.model.finite.subset ((P.bwS b).trans P.model.boundary_le)
  let (b : Bool) : Fintype (P.aia b).faces := (hR b).fintype
  have d7s := fun b ↦ kiJ (P.parametrization b)
    (P.gUG b) (P.aia b) (hR b) rfl
  choose n p hpi _ hpv _ hpf _ using fun b ↦ (d7s b).2
  obtain ⟨hpure, k9, abz⟩ := P.i24
  have cjc : ∀ s ∈ P.model.boundary.faces,
      ∃ t ∈ P.model.boundary.faces, t.card = 3 ∧ s ⊆ t := by
    intro s hs
    obtain ⟨t, ht, hst, htc⟩ := hpure s hs
    exact ⟨t, ht, htc, hst⟩
  have bQO (s) (hs) (hsc : s.card = 2) := k9 s hs hsc
  simp only [SimplicialComplex.a7d] at bQO
  obtain ⟨number, sign, aBt, hcancel⟩ := P.ks1 O
  refine ⟨n, fun b ↦ p b, hpi, hpv, hpf, ?_⟩
  intro b
  apply mSS P.model.boundary (P.aia b) (P.bwS b)
    cjc ?_ (P.rCM b) (d7s b).1 ?_ number sign aBt hcancel
    (p b) (hpi b) (hpv b) (hpf b)
  · intro s hs hsc
    simpa only [hsc] using bQO s hs hsc
  · intro v hv
    simpa only [SimplicialComplex.aYo] using abz v (P.bwS b hv)
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
open PoincareMT.aY PoincareMT.aY.dO
open Poincare.Topology.Orientation.ProjectivePlane
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 1 (1 / 8 : ℝ)
variable {X ι : Type} [Qb X] {e : ι → Qa X V3}
  {S : SimplicialComplex ℝ (V1 × V2)} {g : (V1 × V2) → X}
  {r : X → ℝ} {C R : Set X} {st : Stage e S g r C} {F : Bool → Set X}
theorem bw9.acBl
    (P : bw9 st R F) [Fintype P.model.boundary.faces]
    (b side : Bool)
    (c : Ann ≃ₜ (P.model.boundary.ai9 (P.aia b)).space)
    (lP : ∀ x : Ann, (c x : P.model.sample → ℝ × V3) ∈ (P.aia b).space ↔
      depth 1 x = 0)
    {B : Set (P.model.sample → ℝ × V3)}
    (hBN : B ⊆ (P.model.boundary.ai9 (P.aia b)).space)
    (oW : ∀ x : Ann, (c x : P.model.sample → ℝ × V3) ∈ B ↔
      depth 1 x = if side then (1 / 8 : ℝ) else -(1 / 8 : ℝ))
    {T : Set (P.model.sample → ℝ × V3)} (hTW : T ⊆ P.model.boundary.space) :
    ¬ c8 (ℝ × ℝ) T B := by
  intro aj9
  let : Fintype (P.aia b).faces :=
    (P.model.finite.subset ((P.bwS b).trans P.model.boundary_le)).fintype
  have hSN := P.model.boundary.c4t (P.bwS b)
  have hNW : (P.model.boundary.ai9 (P.aia b)).space ⊆
      P.model.boundary.space := by
    intro x hx
    exact P.model.boundary.azA.aaN.subset
      (SimplicialComplex.zV
        (P.model.boundary.bJ4 (P.aia b)) hx)
  exact Annuli.acBh c (P.parametrization b)
    hSN hNW lP side hBN oW P.model.originalProjection (P.essential b) hTW aj9.1 aj9
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
variable {U M ι : Type*} [Qc U] [Qe ℝ U]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K₀ A₀ : SimplicialComplex ℝ P2} {j : P2 → t.Carrier} {R wS : Set M}
structure nfZ
    (D : aLz step K₀ A₀ j R wS)
    (a : D.K.space) (W : Set s.Carrier) where
  motion : I → t.Carrier ≃ₜ t.Carrier
  small : Set t.Carrier
  continuous : Qg (fun z : I × t.Carrier => motion z.1 z.2)
  b6b : Qg (fun z : I × t.Carrier => (motion z.1).symm z.2)
  zero : ∀ x, motion 0 x = x
  afd : ∀ u i j, (t.charts i).symm.trans
    ((motion u).toOpenPartialHomeomorph.trans (t.charts j)) ∈ jz V3
  region : ∀ u, (motion u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R
  mark : ∀ u, (motion u) ⁻¹' (t.projection ⁻¹' wS) = t.projection ⁻¹' wS
  outside : ∀ u, EqOn (motion u) id ((step.projection ∘ step.inclusion) ⁻¹' W)ᶜ
  compact : Qf small
  dhj : small ⊆ (step.projection ∘ step.inclusion) ⁻¹' W
  eie : ∀ u, EqOn (motion u) id (D.endpoint '' D.K.space \ small)
  center : D.projected a ∈ (step.projection ∘ step.inclusion) '' small
  crossings : ∀ x y : D.K.space, x ≠ y →
    (step.projection ∘ step.inclusion) (motion 1 (D.endpoint x)) =
      (step.projection ∘ step.inclusion) (motion 1 (D.endpoint y)) →
    (step.projection ∘ step.inclusion) (motion 1 (D.endpoint x)) ∈
      (step.projection ∘ step.inclusion) '' (small ∪ motion 1 '' small) →
    ∃ B : b3w s.charts (step.projection ∘ step.inclusion)
      (motion 1 ∘ D.endpoint) D.K.space (s.projection ⁻¹' R) x y,
      B.chart.source ⊆ W
theorem aLz.acxv
    (D : aLz step K₀ A₀ j R wS)
    (fq : A₀.space = frontier K₀.space) (hF : wS ⊆ frontier R)
    (a b : D.K.space) (hab : a ≠ b) (hpair : D.projected a = D.projected b)
    (aRV : D.projected a ∈ interior (s.projection ⁻¹' R))
    {W : Set s.Carrier} (amu : IsOpen W) (haW : D.projected a ∈ W)
    (hW : W ∩ ((fun z : P2 × P2 => D.projected z.1) '' D.bnM) ⊆ {D.projected a}) :
    Nonempty (nfZ D a W) := by
  obtain ⟨N, Small, biS, _, dhk, hcenter, hfix, mD⟩ :=
    D.mOY fq a b hab hpair aRV amu haW hW
      1 zero_lt_one
  refine ⟨{
    motion := N.ambient
    small := Small
    continuous := N.continuous
    b6b := N.bp3
    zero := N.zero
    afd := N.fvX
    region := N.region
    mark := ?_
    outside := ?_
    compact := biS
    dhj := subset_union_left.trans dhk
    eie := hfix
    center := hcenter
    crossings := mD }⟩
  · intro u
    have nT : EqOn (N.ambient u) id (t.projection ⁻¹' wS) := by
      intro x hx
      apply N.eid u
      rw [t.bNu]
      exact hF hx
    ext x
    constructor
    · intro hx
      have he : N.ambient u x = x := (N.ambient u).injective (nT hx)
      exact he ▸ hx
    · intro hx
      change N.ambient u x ∈ t.projection ⁻¹' wS
      rw [nT hx]
      exact hx
  · intro u
    exact gTB N.window N.chart
      N.aTZ (fun _ hz => (N.bc4 hz).2.2)
      (fun _ hz => (N.bc4 hz).1) (N.outside u)
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem acpZ
    {X ι : Type*} [Qb X] [T2Space X]
    (e : ι → Qa X V3)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {A₀ A₁ : Set P2} {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L)
    (B₀ : azb L d A₀) (B₁ : azb L d A₁)
    (f₀ f₁ : P2 → X)
    (hf : e5 e f₁ (closure B₁.inner.inside))
    (hfi : InjOn f₁ (closure B₁.inner.inside))
    (τ : C3 → X) (hτ : e5 e τ (_root_.dO.aeU L d))
    (abD : ∀ z ∈ _root_.dO.aeU L d, ∀ w ∈ _root_.dO.aeU L d,
      τ z = τ w ↔ z.1 = w.1 ∧ (z.2 : Qh (4 * L)) = (w.2 : Qh (4 * L)))
    {A B : Set X} (rzN : f₁ '' closure B₁.inner.inside ⊆ A)
    (gZc : Disjoint (f₁ '' closure B₁.inner.inside) B)
    (hA : ∀ z ∈ _root_.dO.aeU L d, τ z ∈ A ↔ z.1.2 = z.1.1)
    (hB : ∀ z ∈ _root_.dO.aeU L d, τ z ∈ B ↔ z.1.2 = -z.1.1)
    (o9 : ∀ p : m9 L d, depth L p = -d →
      ∀ s ∈ Icc 0 (4 * L), (p : P2) = aen L (by linarith) ((s : Qh (4 * L)), -d) →
        f₀ (B₀.chart p) = τ ((-d, d), s))
    (hinner : ∀ p : m9 L d, depth L p = d →
      ∀ s ∈ Icc 0 (4 * L), (p : P2) = aen L (by linarith) ((s : Qh (4 * L)), d) →
        f₁ (B₁.chart p) = τ ((d, d), s)) :
    ∃ v : P2 → X,
      e5 e v (closure B₀.outer.inside) ∧
      IsEmbedding (fun x : closure B₀.outer.inside ↦ v x) ∧
      EqOn v f₀ (B₀.outer.boundary ℝ) ∧
      (v '' closure B₀.outer.inside) ∩ A = f₁ '' closure B₁.inner.inside ∧
      (v '' closure B₀.outer.inside) ∩ B = f₀ '' B₀.outer.boundary ℝ ∧
      v '' closure B₀.outer.inside = f₁ '' closure B₁.inner.inside ∪
        τ '' ((Icc (-d) d ×ˢ {d}) ×ˢ Icc 0 (4 * L)) := by
  obtain ⟨a, hai, ha, p8, aM5, haA, haB⟩ :=
    acp3 e lV hd oT τ hτ abD hA hB
  have eDi (p : m9 L d) (hp : depth L p = -d) : a p = f₀ (B₀.chart p) := by
    obtain ⟨s, hs, hv⟩ := a4R hd oT p
    rw [hp] at hv
    have hh := p8 s hs ⟨-d, le_rfl, by linarith⟩
    rw [← hv] at hh
    exact hh.trans (o9 p hp s hs hv).symm
  have duk (p : m9 L d) (hp : depth L p = d) : a p = f₁ (B₁.chart p) := by
    obtain ⟨s, hs, hv⟩ := a4R hd oT p
    rw [hp] at hv
    have hh := p8 s hs ⟨d, by linarith, le_rfl⟩
    rw [← hv] at hh
    exact hh.trans (hinner p hp s hs hv).symm
  obtain ⟨H, v, _, hv, hvi, hva, mTZ, himage⟩ :=
    acp4 e lV B₀ B₁ f₁ a hf ha duk
  have cLA := acp5 B₀ B₁ H hfi hai.injective hvi hva mTZ duk
    (fun p hp ↦ (haA p p.property).mp (rzN hp))
  let : CompactSpace (closure B₀.outer.inside) := isCompact_iff_compactSpace.mp
    (B₀.outer.aK1 B₀.aN9 B₀.aOa).isCompact
  have aas : EqOn v f₀ (B₀.outer.boundary ℝ) := by
    intro x hx
    have hxA := (b3v B₀).1 hx
    let p := B₀.chart.symm ⟨x, hxA⟩
    have hp : (B₀.chart p : P2) = x := congrArg Subtype.val (B₀.chart.apply_symm_apply _)
    rw [← hp, hva]
    exact eDi p ((B₀.dug p).mp (hp.symm ▸ hx))
  have bFC : (v '' closure B₀.outer.inside) ∩ A = f₁ '' closure B₁.inner.inside := by
    rw [himage, union_inter_distrib_right, inter_eq_left.mpr rzN]
    apply union_eq_left.mpr
    rintro _ ⟨⟨p, hp, rfl⟩, hpA⟩
    have hpd := (haA p hp).mp hpA
    exact ⟨B₁.chart ⟨p, hp⟩,
      (B₁.inner.aK1 B₁.aGu B₁.aGv).1
        ((B₁.beE _).mpr hpd), (duk ⟨p, hp⟩ hpd).symm⟩
  have b5G : (v '' closure B₀.outer.inside) ∩ B = f₀ '' B₀.outer.boundary ℝ := by
    rw [himage, union_inter_distrib_right, gZc.inter_eq, empty_union]
    ext y
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hpB⟩
      have hpd := (haB p hp).mp hpB
      exact ⟨B₀.chart ⟨p, hp⟩, (B₀.dug _).mpr hpd, (eDi ⟨p, hp⟩ hpd).symm⟩
    · rintro ⟨x, hx, rfl⟩
      have hxA := (b3v B₀).1 hx
      let p := B₀.chart.symm ⟨x, hxA⟩
      have hp : (B₀.chart p : P2) = x := congrArg Subtype.val (B₀.chart.apply_symm_apply _)
      have hpd := (B₀.dug p).mp (hp.symm ▸ hx)
      have hpv : a p = f₀ x := (eDi p hpd).trans (congrArg f₀ hp)
      exact ⟨⟨p, p.property, hpv⟩, hpv ▸ (haB p p.property).mpr hpd⟩
  exact ⟨v, hv, (hv.continuousOn.domRestrict.isClosedEmbedding
    (fun x y hh ↦ Subtype.ext (cLA x.property y.property hh))).isEmbedding,
      aas, bFC, b5G, himage.trans (congrArg _ aM5)⟩
end PoincareMT.aY.dO.Annuli.aH2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry AbstractSimplicialComplex
open PreAbstractSimplicialComplex.afK
open Poincare.Topology.Orientation.ProjectivePlane
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.acns
    {X ι : Type} [Qb X] [T2Space X] [LocallyCompactSpace X]
    {e : ι → Qa X V3} {R S : Set X}
    (he : j3 e R) (hR : Qf R) (hS : S ⊆ frontier R) (x : S)
    (xO : _root_.connectedComponentIn (frontier R) (x : X) = S)
    (O : aqA X) :
    ∃ (s : Finset R) (phi : X → (s → ℝ × V3))
      (J : SimplicialComplex ℝ (s → ℝ × V3)) (g : (s → ℝ × V3) → X)
      (H : J.space ≃ₜ S)
      (number : J.vertices ↪ ℕ)
      (sign : Triangle J.lJ.toPreAbstractSimplicialComplex → ZMod 2),
      Qg phi ∧
      (∀ i, k7 (phi ∘ (e i).symm) (e i).target) ∧
      J.faces.Finite ∧ IsConnected J.space ∧
      (∀ t ∈ J.faces, ∃ u ∈ J.faces, t ⊆ u ∧ u.card = 3) ∧
      (∀ t ∈ J.faces, t.card = 2 →
        {u : Finset (s → ℝ × V3) | u ∈ J.faces ∧ u.card = 3 ∧ t ⊆ u}.ncard = 2) ∧
      (∀ p ∈ J.vertices, IsConnected (J.aaQ {p}).space) ∧
      e5 e g J.space ∧
      (∀ z : J.space, g z = (H z : X)) ∧
      (∀ z ∈ J.space, phi (g z) = z) ∧
      (∀ t u : Triangle J.lJ.toPreAbstractSimplicialComplex, t ≠ u →
        ∀ a : Edge J.lJ.toPreAbstractSimplicialComplex,
          a.val ⊆ t.val → a.val ⊆ u.val →
          (sign t + aqM number t.val a.val) +
            (sign u + aqM number u.val a.val) = 1) := by
  classical
  have hx : (x : X) ∈ frontier R := hS x.property
  obtain ⟨s, phi, K, A, HK, g, HB, n, pick, T,
      jw, aDI, hK, hAK, hA, _, _, _, hHK, _, hg, abw, _, _, fq,
      ac6, hpure, k9, abz, _, _, hunion, _, aqt, _⟩ :=
    he.gbK hR
      ⟨x, he.closed.frontier_subset hx⟩ isClosed_empty isClosed_frontier
      (by simp) (empty_union _).symm ⟨x, hx⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hunion.symm ▸ hx)
  have hTi : T i = S := ((aqt i).2.2.2.1 x hi).symm.trans xO
  let J := A.abX (pick i)
  have hJA : J ≤ A := A.aqj (pick i)
  have hJK : J ≤ K := hJA.trans hAK
  have hJS : J.space ⊆ K.space := SimplicialComplex.zV hJK
  obtain ⟨HC, hHC⟩ := (aqt i).2.2.2.2.2
  have hgi : InjOn (fun z => (g z : X)) K.space := by
    intro u hu v hv huv
    have hh : HK.symm ⟨u, hu⟩ = HK.symm ⟨v, hv⟩ :=
      Subtype.ext ((hg ⟨u, hu⟩).symm.trans (huv.trans (hg ⟨v, hv⟩)))
    exact congrArg Subtype.val (HK.symm.injective hh)
  have cW : MapsTo (fun z => (g z : X)) J.space (frontier R) := by
    intro z hz
    exact (fq z (hJS hz)).mpr (SimplicialComplex.zV hJA hz)
  obtain ⟨number, sign, hsign⟩ :=
    acup O e he.cover he.compatible K J hJK
      (hA.subset hJA) (fun z => (g z : X)) R hgi
      (abw.continuousOn.mono hJS) cW ac6
  refine ⟨s, phi, J, fun z => g z, HC.trans (Homeomorph.setCongr hTi), number, sign,
    jw, aDI, hA.subset hJA,
    (A.bD4 (pick i)).isConnected,
    A.ehs (pick i) hpure, ?_, ?_,
    (aqt i).2.2.2.2.1, (fun z => (hHC z).symm), ?_, hsign⟩
  · intro t ht htc
    rw [A.cEA (pick i) ht 3]
    exact k9 t (hJA ht) htc
  · intro p hp
    rw [A.cVQ (pick i) hp]
    exact abz p (hJA hp)
  · intro z hz
    change phi (g z) = z
    rw [hg ⟨z, hJS hz⟩, ← hHK (HK.symm ⟨z, hJS hz⟩), HK.apply_symm_apply]
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Poincare.Topology.Orientation.ProjectivePlane
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
theorem ackF
    {X : Type} {ι : Type*} [Qb X] [T2Space X] [LocallyCompactSpace X]
    (O : aqA X)
    (e : ι → Qa X V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ V2) (hK : K.faces.Finite)
    (j : V2 → X) (hj : e5 e j K.space)
    (hi : IsEmbedding (fun z : K.space => j z))
    (hne : (interior K.space).Nonempty) :
    ∃ E : (j '' interior K.space) → Qa X C3,
      (∀ x : j '' interior K.space, (x : X) ∈ (E x).source) ∧
      (∀ i y, y ∈ (E i).source → (y ∈ j '' interior K.space ↔ (E i y).2 = 0)) ∧
      ∀ i k (x : j '' interior K.space), (x : X) ∈ (E i).source ∩ (E k).source →
        ∃ V : Set X, IsOpen V ∧ (x : X) ∈ V ∧
          EqOn (fun y => SignType.sign (E i y).2) (fun y => SignType.sign (E k y).2) V := by
  classical
  let S := j '' interior K.space
  let : Nonempty S := ⟨⟨j hne.choose, mem_image_of_mem j hne.choose_spec⟩⟩
  obtain ⟨A, _, _, hA, b23⟩ :=
    ackG e hcover he K hK j hj hi
  have hi₀ : IsEmbedding (fun z : interior K.space => j z) :=
    hi.comp (IsEmbedding.inclusion interior_subset)
  have hrange : range (fun z : interior K.space => j z) = S := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact mem_image_of_mem j z.property
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  let J₀ : interior K.space ≃ₜ S := hi₀.toHomeomorph.trans (Homeomorph.setCongr hrange)
  let L : V2 ≃L[ℝ] P2 := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let Q := L '' interior K.space
  have hQ : IsOpen Q := L.toHomeomorph.isOpenMap _ isOpen_interior
  let J : Q ≃ₜ S := (L.toHomeomorph.image (interior K.space)).symm.trans J₀
  have hJ (z : Q) : (J z : X) = j (L.symm z) := rfl
  let f := fun i z => (A.chart i (j (L.symm z))).1
  have hf (i : S) (z : Q) : f i z = bVj A i (J z) := by
    change (A.chart i (j (L.symm z))).1 = (A.chart i (J z : X)).1
    rw [hJ]
  have hdomain (i : S) :
      (Subtype.val : Q → P2) '' (J ⁻¹' (bVj A i).source) =
        L.symm ⁻¹' (interior K.space ∩ j ⁻¹' (A.chart i).source) := by
    ext z
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzQ : L.symm z ∈ interior K.space := by
        obtain ⟨w, hw, hwz⟩ := z.property
        rw [← hwz, L.symm_apply_apply]
        exact hw
      change (J z : X) ∈ (A.chart i).source at hz
      rw [hJ] at hz
      exact ⟨hzQ, hz⟩
    · rintro ⟨hz, hzi⟩
      have hzQ : z ∈ Q := ⟨L.symm z, hz, L.apply_symm_apply z⟩
      refine ⟨⟨z, hzQ⟩, ?_, rfl⟩
      change (J ⟨z, hzQ⟩ : X) ∈ (A.chart i).source
      rw [hJ]
      exact hzi
  have asx (i : S) : k7 (f i)
      ((Subtype.val : Q → P2) '' (J ⁻¹' (bVj A i).source)) := by
    rw [hdomain]
    have h := hj.ackH hK
      (A.chart i) (fun a => (hA a i).1)
    have hL := adV L.symm.toContinuousAffineEquiv.toContinuousAffineMap
      isOpen_univ
    have hh := h.comp hL
    simp only [univ_inter] at hh
    exact hh
  obtain ⟨b, hb, _, _, _, coX⟩ := ackI hQ J
    (bVj A) f hf asx
  exact ackJ O A b23 b hb coX
theorem ackK
    {X : Type} {ι : Type*} [Qb X] [T2Space X] [LocallyCompactSpace X]
    (O : aqA X)
    (e : ι → Qa X V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ V2) (hK : K.faces.Finite)
    (j : V2 → X) (hj : e5 e j K.space)
    (hi : IsEmbedding (fun z : K.space => j z))
    (hne : (interior K.space).Nonempty) (R : Set X)
    (kZ : ∀ z ∈ K.space, j z ∈ frontier R ↔ z ∈ frontier K.space) :
    ∃ E : (j '' K.space \ frontier R : Set X) → Qa X C3,
      (∀ x : (j '' K.space \ frontier R : Set X), (x : X) ∈ (E x).source) ∧
      (∀ i y, y ∈ (E i).source → (y ∈ j '' K.space \ frontier R ↔ (E i y).2 = 0)) ∧
      ∀ i k (x : (j '' K.space \ frontier R : Set X)), (x : X) ∈ (E i).source ∩ (E k).source →
        ∃ V : Set X, IsOpen V ∧ (x : X) ∈ V ∧
          EqOn (fun y => SignType.sign (E i y).2) (fun y => SignType.sign (E k y).2) V := by
  have hS : j '' interior K.space = j '' K.space \ frontier R := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨mem_image_of_mem j (interior_subset hz), ?_⟩
      intro cW
      exact ((kZ z (interior_subset hz)).mp cW).2 hz
    · rintro ⟨⟨z, hz, rfl⟩, hnot⟩
      refine ⟨z, ?_, rfl⟩
      by_contra hn
      exact hnot ((kZ z hz).mpr ⟨subset_closure hz, hn⟩)
  exact hS ▸ ackF O e hcover he K hK j hj hi hne
end PoincareMT.aY.dO.Annuli.aqN
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set
namespace PoincareMT.aY
variable {E X : Type*} [Qb E] [Qb X]
  {D : Set E} {S : Set X}
def fy3 (g : E → X) (H : D ≃ₜ S)
    (hH : ∀ z : D, (H z : X) = g z) : C(D, X) where
  toFun z := g z
  continuous_toFun := (continuous_subtype_val.comp H.continuous).congr hH
@[simp] theorem afBC
    (g : E → X) (H : D ≃ₜ S) (hH : ∀ z : D, (H z : X) = g z) (z : D) :
    fy3 g H hH z = g z := rfl
theorem acFX
    (g : E → X) (H : D ≃ₜ S) (hH : ∀ z : D, (H z : X) = g z) :
    fy3 g H hH =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)).comp (H : C(D, S)) := by
  ext z
  exact (hH z).symm
theorem acFY
    (g : E → X) (H : D ≃ₜ S) (hH : ∀ z : D, (H z : X) = g z) (z : D)
    (hinj : Function.Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)) (H z))) :
    Function.Injective (FundamentalGroup.map (fy3 g H hH) z) := by
  have hmap : Function.Injective (FundamentalGroup.map
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)).comp (H : C(D, S))) z) := by
    rw [FundamentalGroup.map_comp]
    exact hinj.comp (H.bjn z).injective
  exact Eq.mpr (congrArg (fun f : C(D, X) ↦ Function.Injective (FundamentalGroup.map f z))
    (acFX g H hH)) hmap
theorem acFZ
    (H : D ≃ₜ S) (z : D) (hnt : Nontrivial (Qd S (H z))) :
    Nontrivial (Qd D z) := by
  let := hnt
  exact (H.bjn z).symm.injective.nontrivial
theorem rEQ
    (g : E → X) (H : D ≃ₜ S) (hH : ∀ z : D, (H z : X) = g z)
    (x : S) (hnt : Nontrivial (Qd S x))
    (hinj : Function.Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)) x)) :
    H (H.symm x) = x ∧ g (H.symm x) = (x : X) ∧
      Nontrivial (Qd D (H.symm x)) ∧
      Function.Injective
        (FundamentalGroup.map (fy3 g H hH) (H.symm x)) := by
  refine ⟨H.apply_symm_apply x, ?_, ?_, ?_⟩
  · exact (hH (H.symm x)).symm.trans (congrArg Subtype.val (H.apply_symm_apply x))
  · apply acFZ H (H.symm x)
    simpa only [H.apply_symm_apply] using hnt
  · apply acFY g H hH (H.symm x)
    exact Eq.mpr (congrArg (fun y : S ↦ Function.Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)) y))
      (H.apply_symm_apply x)) hinj
end PoincareMT.aY
end
