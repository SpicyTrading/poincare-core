/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Homotopy.Equiv
import PoincareCore.Part240
import PoincareCore.Part244
import PoincareCore.Part242
import PoincareCore.Part243
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => IsCompact
local notation:max "Qe" => NormedSpace
local notation:max "Qf" => ContinuousOn
local notation:max "Qg" => Continuous
local notation:max "Qh" => EuclideanSpace
local notation:max "Qi" => FundamentalGroup
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.adw
private abbrev E2 := Qh Real (Fin 2)
private abbrev E3 := Qh Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
theorem qAe
    {v : E3} {g : S2 -> E3} {B : Set Real}
    (L : List (adw v g B)) (hL : L ≠ [])
    (hpair : L.Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)))
    {C : Set S2} (lP : C = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ)
    (hC : IsPreconnected C) (hcompact : Qd C)
    {h : S2 -> Real} (hh : Qf h C)
    (adD : EqOn h (fun p => inner Real v (g p)) C)
    (e : Qa E2 S2) {r c a b δ : Real}
    (hr : 0 < r) (hrs : closedBall (0 : E2) r ⊆ e.source)
    (zF : ∀ x ∈ e.source, h (e x) = c + ‖x‖ ^ 2)
    (ha : a = c + r ^ 2) (hab : a < b) (hδ : 0 < δ)
    (aj9 : e '' closedBall (0 : E2) r ⊆ interior C)
    (F : Qa (S1 × Real) S2)
    (hFs : F.source = univ ×ˢ Ioo (a - δ) (b + δ))
    (hF : ContMDiffOn Iprod (𝓡 2) ∞ F F.source)
    (hFi : ContMDiffOn (𝓡 2) Iprod ∞ F.symm F.target)
    (ju : ∀ q t, t ∈ Ioo (a - δ) (b + δ) -> h (F (q, t)) = t)
    (acR : range (fun q : S1 => F (q, a)) = e '' sphere (0 : E2) r)
    (hcover : C ⊆ e '' closedBall (0 : E2) r ∪ F '' (univ ×ˢ Icc a b)) :
    ∃ D ∈ L, ∀ A ∈ L, A = D := by
  classical
  let : ConnectedSpace S1 := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (E := E2) (by rw [← Module.finrank_eq_rank]; norm_num)
      0 zero_le_one)
  let K := e '' closedBall (0 : E2) r
  have hKC : K ⊆ C := aj9.trans interior_subset
  have hKh : ∀ p ∈ K, h p ≤ a := by
    rintro p ⟨x, hx, rfl⟩
    rw [zF x (hrs hx), ha]
    exact add_le_add le_rfl ((sq_le_sq₀ (norm_nonneg _) hr.le).mpr
      (mem_closedBall_zero_iff.mp hx))
  have sW : Icc a b ⊆ Ioo (a - δ) (b + δ) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have fq (A : adw v g B) (hA : A ∈ L) :
      A.chart '' sphere (0 : E2) 1 ⊆ C := fun p hp =>
    ((dr8 L hpair lP A hA).superset hp).1
  have cW (A : adw v g B) (hA : A ∈ L) :
      A.chart '' sphere (0 : E2) 1 ⊆ frontier C := by
    rw [eZh L hpair lP]
    exact fun p hp => mem_iUnion_of_mem A (mem_iUnion_of_mem hA hp)
  have b5H (A : adw v g B) (hA : A ∈ L) :
      ∀ p ∈ A.chart '' sphere (0 : E2) 1, h p = A.center := by
    intro p hp
    exact (adD (fq A hA hp)).trans (A.cv4 p hp)
  have qAg (A : adw v g B) (hA : A ∈ L) :
      A.chart '' sphere (0 : E2) 1 ⊆ F '' (univ ×ˢ Icc a b) := by
    intro p hp
    exact (hcover (fq A hA hp)).resolve_left
      (fun hpK => (cW A hA hp).2 (aj9 hpK))
  have bzP (A : adw v g B) (hA : A ∈ L) :
      A.chart '' sphere (0 : E2) 1 ⊆ F.target := by
    intro p hp
    obtain ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩ := qAg A hA hp
    exact F.map_source (hFs ▸ ⟨mem_univ _, sW ht⟩)
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (E := E2)).mpr zero_le_one
  have ao2 (A : adw v g B) (hA : A ∈ L) :
      A.center ∈ Ioc a b := by
    have hp : A.chart x ∈ A.chart '' sphere (0 : E2) 1 := mem_image_of_mem _ hx
    obtain ⟨⟨q, t⟩, ⟨_, ht⟩, hqp⟩ := qAg A hA hp
    have hct : A.center = t := (b5H A hA _ hp).symm.trans
      ((congrArg h hqp).symm.trans (ju q t (sW ht)))
    refine ⟨?_, hct ▸ ht.2⟩
    apply lt_of_le_of_ne (hct ▸ ht.1)
    intro hac
    have hta : t = a := hct.symm.trans hac.symm
    have hpK : A.chart x ∈ K := by
      apply image_mono sphere_subset_closedBall
      rw [← acR]
      exact ⟨q, hta ▸ hqp⟩
    exact (cW A hA hp).2 (aj9 hpK)
  have a8Y (A : adw v g B) (hA : A ∈ L) :
      A.chart '' sphere (0 : E2) 1 = range (fun q : S1 => F (q, A.center)) :=
    A.iJC F hFs hF hFi ju
      (sW ⟨(ao2 A hA).1.le, (ao2 A hA).2⟩)
      (bzP A hA) (b5H A hA)
  obtain ⟨D, hD⟩ := List.exists_mem_of_ne_nil L hL
  obtain ⟨p, hp, hmax⟩ := hcompact.exists_isMaxOn
    ⟨D.chart x, fq D hD (mem_image_of_mem _ hx)⟩ hh
  let m := h p
  have hmD : D.center ≤ m := by
    rw [← b5H D hD (D.chart x) (mem_image_of_mem _ hx)]
    exact hmax (fq D hD (mem_image_of_mem _ hx))
  have ham : a < m := (ao2 D hD).1.trans_le hmD
  have hmb : m ≤ b := by
    rcases hcover hp with hpK | ⟨⟨q, t⟩, ⟨_, ht⟩, hqp⟩
    · exact (hKh p hpK).trans hab.le
    · change h p ≤ b
      rw [← hqp, ju q t (sW ht)]
      exact ht.2
  have cQ : Icc a m ⊆ Icc a b := fun _ ht => ⟨ht.1, ht.2.trans hmb⟩
  have asK : C ⊆ K ∪ F '' (univ ×ˢ Icc a m) := by
    intro z hz
    rcases hcover hz with hzK | ⟨⟨q, t⟩, ⟨_, ht⟩, hqz⟩
    · exact Or.inl hzK
    · right
      have htm : t ≤ m := by
        rw [← ju q t (sW ht), hqz]
        exact hmax hz
      exact ⟨(q, t), ⟨mem_univ _, ⟨ht.1, htm⟩⟩, hqz⟩
  have haC : a ∈ h '' C := by
    obtain ⟨y, hy⟩ := (NormedSpace.sphere_nonempty (E := E2)).mpr hr.le
    refine ⟨e y, hKC (mem_image_of_mem _ (sphere_subset_closedBall hy)), ?_⟩
    rw [zF y (hrs (sphere_subset_closedBall hy)), mem_sphere_zero_iff_norm.mp hy, ha]
  have aLJ : C = K ∪ F '' (univ ×ˢ Icc a m) := by
    apply Poincare.Topology.zWt F
      (fun t ht => hF.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        (fun q => hFs ▸ ⟨mem_univ q, sW (cQ ht)⟩)) hC hh
      (fun q t ht => ju q t (sW (cQ ht))) hKC hKh
      (acR ▸ image_mono sphere_subset_closedBall) asK haC ⟨p, hp, rfl⟩
    intro t ht q hq
    rw [eZh L hpair lP] at hq
    simp only [mem_iUnion] at hq
    obtain ⟨A, hA, hqA⟩ := hq
    have hct : A.center = t := (b5H A hA _ hqA).symm.trans
      (ju q t (sW (cQ ht)))
    rw [← hct, ← a8Y A hA]
    exact fq A hA
  have hopen : F '' (univ ×ˢ Ioo a m) ⊆ interior C := by
    apply interior_maximal ?_
      (F.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_Ioo) ?_)
    · rw [aLJ]
      exact (image_mono (prod_mono Subset.rfl Ioo_subset_Icc_self)).trans subset_union_right
    · rintro ⟨q, t⟩ ⟨_, ht⟩
      rw [hFs]
      exact ⟨mem_univ _, sW (cQ ⟨ht.1.le, ht.2.le⟩)⟩
  have htop (A : adw v g B) (hA : A ∈ L) : A.center = m := by
    have hpA : A.chart x ∈ A.chart '' sphere (0 : E2) 1 := mem_image_of_mem _ hx
    have hcm : A.center ≤ m := by
      rw [← b5H A hA _ hpA]
      exact hmax (fq A hA hpA)
    apply le_antisymm hcm
    by_contra hnot
    have ln9 : A.center < m := lt_of_not_ge hnot
    obtain ⟨q, hqp⟩ := a8Y A hA ▸ hpA
    exact (cW A hA hpA).2 (hopen
      ⟨(q, A.center), ⟨mem_univ _, (ao2 A hA).1, ln9⟩, hqp⟩)
  refine ⟨D, hD, ?_⟩
  intro A hA
  by_contra hne
  have heq : A.chart '' sphere (0 : E2) 1 = D.chart '' sphere (0 : E2) 1 := by
    rw [a8Y A hA, a8Y D hD, htop A hA, htop D hD]
  have hpA : A.chart x ∈ A.chart '' sphere (0 : E2) 1 := mem_image_of_mem _ hx
  exact Set.disjoint_left.mp (hpair.forall hA hD hne)
    (image_mono sphere_subset_closedBall hpA)
    (image_mono sphere_subset_closedBall (heq ▸ hpA))
end Poincare.Manifold.kG.adw
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Reverse
private abbrev E2 := Qh Real (Fin 2)
private abbrev E3 := Qh Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
open Poincare.Geometry.Euclidean
theorem zUz
    {v : E3} (hv : ‖v‖ = 1) (b s d : Real) (hs : s ≠ 0) (hd : d ≠ 0)
    (atY : s * d < 0)
    (A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    (γ : S1 → Hemisphere.Plane v)
    (fq : A '' sphere (0 : Hemisphere.Plane v) 1 = range γ)
    (g : E2 → E3) (hgi : Injective g)
    (lP : g '' closedBall (0 : E2) 1 =
      agE hv b s hs A '' ah3 v)
    {η : Real} (hη : 0 < η)
    (ad6 : ∀ q : S1, ∀ ρ : Real, |ρ - 1| < η →
      g (ρ • (q : E2)) = (b + s * brB ρ) • v + (γ q : E3)) :
    ((agE hv b d hd A '' ah3 v) ∪
        (g '' closedBall (0 : E2) 1)) \ (g '' ball (0 : E2) 1) =
      agE hv b d hd A '' ah3 v := by
  have agL := mwP g γ b s hη ad6
  have zUB : g '' sphere (0 : E2) 1 ⊆
      agE hv b d hd A '' ah3 v := by
    rw [agL]
    rintro _ ⟨q, rfl⟩
    obtain ⟨z, hz, he⟩ := fq.symm ▸ mem_range_self q
    dsimp only
    rw [← he]
    simpa only [eZf] using
      (j8E hv b d hd A z
        (mem_sphere_zero_iff_norm.mp hz) b).mpr (by simp)
  have zUC {y : E3}
      (hy : y ∈ agE hv b d hd A '' ah3 v)
      (hyg : y ∈ g '' closedBall (0 : E2) 1) : y ∈ g '' sphere (0 : E2) 1 := by
    have nW := (dWF hv b d hd A hy).1
    have tW := (dWF hv b s hs A (lP ▸ hyg)).1
    have hzero : inner Real v y = b := by
      rcases lt_or_gt_of_ne hs with bLj | agR
      · have akF : 0 < d := by nlinarith
        have h₁ := (le_div_iff_of_neg bLj).mp tW
        have h₂ := (le_div_iff₀ akF).mp nW
        linarith
      · have cmm : d < 0 := by nlinarith
        have h₁ := (le_div_iff₀ agR).mp tW
        have h₂ := (le_div_iff_of_neg cmm).mp nW
        linarith
    have r8 := zUA hv b d hd A hy hzero
    obtain ⟨q, hq⟩ := fq ▸ r8
    rw [agL]
    refine ⟨q, ?_⟩
    have he := (aDg hv).apply_symm_apply y
    change inner Real v y • v +
      ((Hemisphere.Plane v).orthogonalProjectionOnto y : E3) = y at he
    rwa [hzero, ← hq] at he
  rw [iJt g hgi]
  apply Subset.antisymm
  · rintro y ⟨hy | hyg, hn⟩
    · exact hy
    · apply zUB
      by_contra he
      exact hn ⟨hyg, he⟩
  · intro y hy
    exact ⟨Or.inl hy, fun h => h.2 (zUC hy h.1)⟩
end Poincare.Manifold.kG.Reverse
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal.Reflection
open Poincare.Geometry.Euclidean
private abbrev E2 := Qh Real (Fin 2)
private abbrev E3 := Qh Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
def a5V : E2 ≃L[Real] E2 :=
  let C : E2 ≃L[Real] Real × Real := (EuclideanSpace.equiv (Fin 2) Real).trans
    (LinearEquiv.finTwoArrow Real Real).toContinuousLinearEquiv
  (C.trans (ContinuousLinearEquiv.prodComm Real Real Real)).trans C.symm
@[simp] theorem qrP (x : E2) : a5V x 0 = x 1 := rfl
@[simp] theorem qrQ (x : E2) : a5V x 1 = x 0 := rfl
def bGL (e : Qa E2 S2) : Qa E2 S2 :=
  a5V.toHomeomorph.toOpenPartialHomeomorph.trans e
@[simp] theorem zDM (e : OpenPartialHomeomorph E2 S2) :
    (bGL e).target = e.target := by
  ext q
  change (q ∈ e.target ∧ e.symm q ∈ univ) ↔ q ∈ e.target
  simp only [mem_univ, and_true]
theorem iHQ (e : Qa E2 S2)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target) :
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ (bGL e) (bGL e).source ∧
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ (bGL e).symm (bGL e).target := by
  exact ⟨he.comp a5V.contDiff.contMDiff.contMDiffOn (fun x hx => hx.2),
    a5V.symm.contDiff.contMDiff.comp_contMDiffOn
      (hei.mono (fun x hx => hx.1))⟩
theorem iHR (e : Qa E2 S2) (he0 : 0 ∈ e.source) :
    0 ∈ (bGL e).source ∧ bGL e 0 = e 0 := by
  refine ⟨⟨mem_univ _, ?_⟩, ?_⟩
  · change a5V 0 ∈ e.source
    simpa only [map_zero] using he0
  · change e (a5V 0) = e 0
    rw [map_zero]
theorem zDN {v : E3} (hv : ‖v‖ = 1) {g : S2 → E3} {p : S2}
    (e : Qa E2 S2)
    (zF : ∀ x ∈ e.source, inner Real v (g (e x)) =
      inner Real v (g p) - x 0 ^ 2 + x 1 ^ 2) :
    ∀ x ∈ (bGL e).source,
      inner Real v (arS hv (g (bGL e x))) =
        inner Real v (arS hv (g p)) - x 0 ^ 2 + x 1 ^ 2 := by
  intro x hx
  change inner Real v (arS hv (g (e (a5V x)))) = _
  rw [aWU, aWU, zF (a5V x) hx.2,
    qrP, qrQ]
  ring
theorem mrN {v : E3} (hv : ‖v‖ = 1) (g : S2 → E3) (p : S2) :
    mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real v (arS hv (g q))) p = 0 ↔
    mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (g q)) p = 0 := by
  have hh : (fun q : S2 => inner Real v (arS hv (g q))) =
      -(fun q : S2 => inner Real v (g q)) := by
    funext q
    exact aWU hv _
  rw [hh, mfderiv_neg, neg_eq_zero]
end Poincare.Manifold.kG.akl.Terminal.Reflection
end
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem j3.abvb
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {K Y F : Set X}
    (hK : j3 e K) (hY : IsOpen Y) (j8 : Y ∩ frontier K = F)
    (f : C(D, Y)) (rim : C(Q, F))
    (lW : ∀ u : Q, (f ⟨u, sphere_subset_closedBall u.property⟩ : X) = (rim u : X))
    (kZ : ∀ x : D, (f x : X) ∈ F ↔ (x : V2) ∈ Q)
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) ≠ 1) :
    ∃ (d : ι × Y → Qa Y V3) (P : Set Y),
      j3 d P ∧
      (P = (Subtype.val : Y → X) ⁻¹' K ∨
        P = (Subtype.val : Y → X) ⁻¹' (interior K)ᶜ) ∧
      frontier P = (Subtype.val : Y → X) ⁻¹' F ∧
      (∀ k, MapsTo (Subtype.val : Y → X) (d k).source (e k.1).source) ∧
      (∀ k, (d k : Y → V3) = (e k.1) ∘ Subtype.val) ∧
      ∃ (g : V2 → Y) (gamma : C(Q, ((Subtype.val : Y → X) ⁻¹' F))),
        e5 d g D ∧ MapsTo g D P ∧
        (∀ u : Q, g u = (gamma u : Y)) ∧
        FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (dO.acZ.map gamma.continuous)) ≠ 1 := by
  classical
  let x0 : D := ⟨0, mem_closedBall_self zero_le_one⟩
  let g0 : V2 → X := fun x => if hx : x ∈ D then (f ⟨x, hx⟩ : X) else (f x0 : X)
  have hg0 (x : D) : g0 x = (f x : X) := by simp only [g0, dif_pos x.property]
  have afe : Qf g0 D := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hfun : Set.domRestrict D g0 = fun x : D => (f x : X) := funext hg0
    rw [hfun]
    exact continuous_subtype_val.comp f.continuous
  have hgY : MapsTo g0 D Y := by
    intro x hx
    rw [hg0 ⟨x, hx⟩]
    exact (f ⟨x, hx⟩).property
  have abvc (x : D) : g0 x ∈ F ↔ (x : V2) ∈ Q := by
    rw [hg0]
    exact kZ x
  have fv7 (u : Q) : g0 u = (rim u : X) :=
    (hg0 ⟨u, sphere_subset_closedBall u.property⟩).trans (lW u)
  obtain ⟨d, P, hP, kH, cW, hsource, hval, abvd, m0W,
    _, _, hpair, _, hout⟩ := hK.abve hY j8
      afe hgY abvc rim fv7 anv
  have hmark : (Subtype.val : Y → X) ⁻¹' F ⊆ frontier P := cW.symm.subset
  have abvf : IsOpen ((Subtype.val : frontier P → Y) ⁻¹'
      ((Subtype.val : Y → X) ⁻¹' F)) := by
    have heq : (Subtype.val : frontier P → Y) ⁻¹'
        ((Subtype.val : Y → X) ⁻¹' F) = univ := by
      ext x
      simp only [mem_preimage, mem_univ, iff_true]
      exact cW.subset x.property
    rw [heq]
    exact isOpen_univ
  have dEL : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (dO.acZ.map m0W.continuous)) ∉
      (⊥ : Subgroup (Qi ((Subtype.val : Y → X) ⁻¹' F)
        (m0W dO.ajf))) := fun h => hout (Subgroup.mem_bot.mp h)
  obtain ⟨g, gamma, hg, hgP, kN, H, abY⟩ :=
    dO.q0w hP _ hmark abvf abvd m0W hpair ⊥ dEL
  refine ⟨d, P, hP, kH, cW, hsource, hval, g, gamma, hg, hgP, kN, ?_⟩
  intro cii
  apply abY
  apply Subgroup.mem_bot.mpr
  exact ((H.evalAt dO.ajf).f8I
    (dO.acZ.map gamma.continuous)).mpr cii
theorem j3.abvg
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {N F R C : Set X}
    (he : j3 e N) (hN : Qd N)
    (hF : Qd F) (hFne : F.Nonempty) (hFR : F ⊆ R)
    (hBF : Disjoint (frontier R) F) (cW : frontier N = frontier R ∪ F)
    (hC : Qd C) (hBC : frontier R ⊆ C)
    (aHb : (Subtype.val : R → X) ⁻¹' C ⊆
      interior ((Subtype.val : R → X) ⁻¹' N))
    (hrel : frontier ((Subtype.val : R → X) ⁻¹' N) =
      (Subtype.val : R → X) ⁻¹' F)
    (hloops : ∀ (x : R) (p : Path x x),
      (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' F) →
      ∃ H : p.Homotopy (Path.refl x),
        ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C) :
    ∃ (n : ℕ) (S : Fin n → Set X), 0 < n ∧ (⋃ i, S i) = F ∧
      (Pairwise fun i j => Disjoint (S i) (S j)) ∧
      (∀ i, Qd (S i) ∧ IsConnected (S i) ∧ S i ⊆ F ∧
        ∀ x ∈ S i, _root_.connectedComponentIn F x = S i) ∧
      ∀ i, Nonempty (oG e (S i)) ∨
        ∃ (d : ι × ↥(R \ C) → Qa ↥(R \ C) V3) (P : Set ↥(R \ C)),
          j3 d P ∧
          (P = (Subtype.val : ↥(R \ C) → X) ⁻¹' N ∨
            P = (Subtype.val : ↥(R \ C) → X) ⁻¹' (interior N)ᶜ) ∧
          frontier P = (Subtype.val : ↥(R \ C) → X) ⁻¹' F ∧
          (∀ k, MapsTo (Subtype.val : ↥(R \ C) → X) (d k).source (e k.1).source) ∧
          (∀ k, (d k : ↥(R \ C) → V3) = (e k.1) ∘ Subtype.val) ∧
          ∃ (g : V2 → ↥(R \ C))
            (gamma : C(Q, ((Subtype.val : ↥(R \ C) → X) ⁻¹' F))),
            e5 d g D ∧ MapsTo g D P ∧
            (∀ u : Q, g u = (gamma u : ↥(R \ C))) ∧
            FundamentalGroup.fromPath
              (Path.Homotopic.Quotient.mk (dO.acZ.map gamma.continuous)) ≠ 1 := by
  obtain ⟨hY, _, j8⟩ :=
    Set.eiM hC.isClosed hBC hFR aHb hrel cW
  obtain ⟨n, S, hn, hcover, hdisj, aqt, halt⟩ :=
    he.abvh hN hF hFne hFR
      hBF cW hC hBC aHb hrel hloops
  refine ⟨n, S, hn, hcover, hdisj, aqt, ?_⟩
  intro i
  rcases halt i with aaW | ⟨f, rim, lW, kZ, anv⟩
  · exact Or.inl aaW
  · exact Or.inr (he.abvb hY j8 f rim lW kZ anv)
end PoincareMT.aY
end
section
open Set Metric Geometry PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
open Classical in
theorem uY.abzy
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {L U N F anW R C : Set X}
    {j : V2 → X}
    (P : uY e L j) (hF : Qd F)
    (j8 : U ∩ frontier L = F) (hUY : U ⊆ R \ C)
    (cQ : MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1) U)
    (ahi : IsOpen ((Subtype.val : frontier L → X) ⁻¹'
      (P.map '' (Q ×ˢ Ioo (-(3 / 4 : ℝ)) (3 / 4)))))
    (hloops : ∀ (x : R) (p : Path x x),
      (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' F) →
      ∃ H : p.Homotopy (Path.refl x),
        ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C)
    (hBC : frontier R ⊆ C)
    (he : j3 e N) (hN : Qd N) (bRb : Qd anW)
    (cW : frontier N = frontier R ∪ anW)
    (hnew : anW = (F \ P.acw) ∪ P.agy)
    (hne : anW.Nonempty) :
    anW ⊆ R \ C ∧
    (∀ (x : R) (p : Path x x),
      (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' anW) →
      ∃ H : p.Homotopy (Path.refl x),
        ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C) ∧
    ∃ (s : Finset N) (phi : X → (s → ℝ × V3))
      (K A : SimplicialComplex ℝ (s → ℝ × V3))
      (g : (s → ℝ × V3) → N)
      (n : ℕ) (pick : Fin n ↪ A.lJ.pZ.ConnectedComponent)
      (S : Fin n → Set X) (aAI : Fin n → ℕ),
      Qg phi ∧ InjOn phi N ∧
      (∀ i, k7 (phi ∘ (e i).symm) (e i).target) ∧
      (∀ z ∈ K.space, phi (g z) = z) ∧
      K.faces.Finite ∧ A ≤ K ∧ A.faces.Finite ∧
      e5 e (fun z => (g z : X)) K.space ∧
      InjOn (fun z => (g z : X)) K.space ∧
      (∀ t ∈ A.faces, ∃ u ∈ A.faces, t ⊆ u ∧ u.card = 3) ∧
      (∀ t ∈ A.faces, t.card = 2 →
        {u : Finset (s → ℝ × V3) | u ∈ A.faces ∧ u.card = 3 ∧ t ⊆ u}.ncard = 2) ∧
      (∀ p ∈ A.vertices, IsConnected (A.aaQ {p}).space) ∧
      0 < n ∧
      (∀ i, S i = (fun z => (g z : X)) '' (A.abX (pick i)).space) ∧
      (⋃ i, S i) = anW ∧ (Pairwise fun i j => Disjoint (S i) (S j)) ∧
      (∀ i, Qd (S i) ∧ IsConnected (S i) ∧ S i ⊆ anW ∧
        (∀ x ∈ S i, connectedComponentIn anW x = S i) ∧
        ∃ HC : (A.abX (pick i)).space ≃ₜ S i,
          ∀ z, (HC z : X) = (g z : X)) ∧
      (∀ i, Nat.card (A.abX (pick i)).vertices +
        Nat.card (Triangle
          (A.abX (pick i)).lJ.toPreAbstractSimplicialComplex) +
        2 * aAI i = Nat.card (Edge
          (A.abX (pick i)).lJ.toPreAbstractSimplicialComplex) + 2) ∧
      (∀ i, aAI i = 0 → Nonempty (oG e (S i))) ∧
      ∀ gamma : C(Q, anW),
        FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (dO.acZ.map gamma.continuous)) ≠ 1 →
        ∃ (i : Fin n) (cWA : C(Q, S i)),
          (∀ u, (gamma u : X) ∈ S i) ∧
          (∀ u, (cWA u : X) = (gamma u : X)) ∧
          FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (dO.acZ.map cWA.continuous)) ≠ 1 ∧
          0 < aAI i := by
  have hFY : F ⊆ R \ C := (j8.symm.subset.trans inter_subset_left).trans hUY
  have hPY : MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1) (R \ C) :=
    fun z hz => hUY (cQ hz)
  have iXB : anW ⊆ R \ C := hnew.subset.trans
    (P.rfS.trans (P.iXD hFY hPY))
  have kmG : ∀ (x : R) (p : Path x x),
      (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' anW) →
      ∃ H : p.Homotopy (Path.refl x),
        ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C := by
    rw [hnew]
    exact P.m2c hF j8 hUY cQ ahi hloops
  have hBF : Disjoint (frontier R) anW := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (iXB hy).2 (hBC hx)
  have bg0 : N.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    have ag8 : x ∈ frontier N := cW.symm ▸ Or.inr hx
    exact ⟨x, hN.isClosed.closure_eq ▸ frontier_subset_closure ag8⟩
  exact ⟨iXB, kmG, he.rdP hN bg0
    isClosed_frontier bRb.isClosed hBF cW hne iXB kmG⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace Geometry.SimplicialComplex
theorem abAc
    {E : Type*} [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    (U A B : SimplicialComplex ℝ E) (hA : A.faces.Finite) (hB : B.faces.Finite)
    (hAU : A ≤ U) (hBU : B ≤ U) (oD : U.space = A.space ∪ B.space)
    (hdisj : Disjoint A.space B.space) :
    U.aiu = A.aiu + B.aiu := by
  let C : Bool → SimplicialComplex ℝ E := fun b => if b then B else A
  have hCU : ∀ b, C b ≤ U := by intro b; cases b <;> assumption
  have hcover : U.space = ⋃ b ∈ (Finset.univ : Finset Bool), (C b).space := by
    rw [oD]
    ext x
    simp [C, Bool.exists_bool, or_comm]
  have q7 : U.faces = A.faces ∪ B.faces := by
    rw [U.kmH C hCU Finset.univ hcover]
    ext s
    simp [C, Bool.exists_bool, or_comm]
  have hempty : (A ⊓ B).space = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact disjoint_left.mp hdisj (A.convexHull_subset_space hs.1 hxs)
      (B.convexHull_subset_space hs.2 hxs)
  have h := A.dgO B U hA hB q7
  rw [(A ⊓ B).kmK hempty, add_zero] at h
  exact h
end Geometry.SimplicialComplex
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
variable {E X ι : Type*} [Qc E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qb X]
  {e : ι → Qa X V3} {L N : Set X} {j : V2 → X}
private theorem kmL (P : uY e L j) (b : Bool) :
    P.adB b ⊆ P.wR := by
  intro y hy
  apply P.b7y
  rw [P.aZb]
  cases b with
  | false => exact Or.inl hy
  | true => exact Or.inr hy
theorem rf7
    (P : uY e L j) (phi : X → E)
    (aDI : ∀ i, k7 (phi ∘ (e i).symm) (e i).target)
    (jw : InjOn phi N) (aa9 : P.wR ⊆ N) (b : Bool)
    (Cap : SimplicialComplex ℝ E) (exm : Cap.faces.Finite)
    (oD : Cap.space = phi '' P.adB b) :
    Cap.aiu = 1 := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨Disk, aSZ, eD6, _⟩, _⟩, _⟩ :=
    arl (ι := Fin 2)
  have hPL : e5 e (P.b7B b) Disk.space :=
    eD6.symm ▸ P.f5N b
  have hf := hPL.aQN Disk aSZ aDI
  have hcap (z : V2) (hz : z ∈ Disk.space) : P.b7B b z ∈ P.adB b := by
    rw [← P.cDX b]
    exact mem_image_of_mem _ (eD6.subset hz)
  have hinj : InjOn (phi ∘ P.b7B b) Disk.space := by
    intro x hx y hy heq
    have hxy := jw (aa9 (kmL P b (hcap x hx)))
      (aa9 (kmL P b (hcap y hy))) heq
    exact congrArg Subtype.val ((P.kb5 b).injective
      (show (fun z : D => P.b7B b z) ⟨x, eD6.subset hx⟩ =
        (fun z : D => P.b7B b z) ⟨y, eD6.subset hy⟩ from hxy))
  have himage : (phi ∘ P.b7B b) '' Disk.space = Cap.space := by
    rw [oD, eD6, ← P.cDX b, image_image]
    rfl
  have cMd : ∀ s ∈ Disk.faces, s.card ≤ 3 := by
    intro s hs
    have h := (Disk.indep hs).card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa using h
  have hcount : Disk.aiu = 1 := by
    have hc : Convex ℝ Disk.space := eD6.symm ▸ convex_closedBall (0 : V2) 1
    have hne : Disk.space.Nonempty := eD6.symm ▸ ⟨0, mem_closedBall_self zero_le_one⟩
    letI : ContractibleSpace Disk.space := hc.contractibleSpace hne
    exact Disk.rf8 (by simp) aSZ
  have hdim := hf.f7O aSZ cMd Cap himage.symm.subset
  exact (hf.e1V aSZ exm cMd hdim hinj himage).symm.trans hcount
theorem abAd
    (P : uY e L j) (phi : X → E)
    (aDI : ∀ i, k7 (phi ∘ (e i).symm) (e i).target)
    (jw : InjOn phi N) (aa9 : P.wR ⊆ N)
    (af4 : Bool → SimplicialComplex ℝ E) (Union : SimplicialComplex ℝ E)
    (bnx : ∀ b, (af4 b).faces.Finite)
    (oD : ∀ b, (af4 b).space = phi '' P.adB b)
    (hsub : ∀ b, af4 b ≤ Union)
    (hUnion : Union.space = (af4 false).space ∪ (af4 true).space) :
    Union.aiu = 2 := by
  have hdisj : Disjoint (af4 false).space (af4 true).space := by
    rw [oD false, oD true]
    apply disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    have hxy := jw (aa9 (kmL P false hx))
      (aa9 (kmL P true hy)) heq.symm
    exact disjoint_left.mp (P.dXq false) hx (hxy.symm ▸ hy)
  rw [Union.abAc
    (af4 false) (af4 true) (bnx false) (bnx true) (hsub false) (hsub true) hUnion hdisj,
    P.rf7 phi aDI jw aa9 false
      (af4 false) (bnx false) (oD false),
    P.rf7 phi aDI jw aa9 true
      (af4 true) (bnx true) (oD true)]
  norm_num
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
theorem abAe
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qb X]
    {e : ι → Qa X V3} {L : Set X} {j : V2 → X}
    (P : uY e L j) (phi : X → E)
    (aDI : ∀ i, k7 (phi ∘ (e i).symm) (e i).target) :
    ∃ (Block Annulus : SimplicialComplex ℝ E)
      (af4 Rims : Bool → SimplicialComplex ℝ E),
      Block.faces.Finite ∧ Block.space = phi '' P.wR ∧
      Annulus.faces.Finite ∧ Annulus.space = phi '' (P.map '' (Q ×ˢ J)) ∧
      (∀ b, (af4 b).faces.Finite ∧ (af4 b).space = phi '' P.adB b) ∧
      ∀ b, (Rims b).faces.Finite ∧ (Rims b).space = phi '' P.aw0 b := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    iXO (by norm_num : -(1 / 2 : ℝ) < 1 / 2)
  have abAf : K.space ⊆ D ×ˢ Icc (-1 : ℝ) 1 := by
    rw [hKs]
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  obtain ⟨Block, rf9, kmM⟩ :=
    ((P.polyhedral.restrict_finite K hK abAf).aQN
      K hK aDI).a9z
  have abAg : Block.space = phi '' P.wR := by
    rw [kmM, hKs, wR, image_image]
    rfl
  obtain ⟨Square, bPh, eh8⟩ := a2d (ι := Fin 2)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨Interval, dq8, abAh, _⟩, _⟩, _⟩ :=
    aa2 (by norm_num : -(1 / 2 : ℝ) < 1 / 2)
  obtain ⟨Cylinder, ewp, m2x, _⟩ :=
    Square.bwJ Interval bPh dq8
  have fxd : Cylinder.space = Q ×ˢ J := by
    rw [m2x, eh8, abAh]
  have abAi : Cylinder.space ⊆ D ×ˢ Icc (-1 : ℝ) 1 := by
    rw [fxd]
    intro z hz
    exact ⟨sphere_subset_closedBall hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  obtain ⟨Annulus, fY2, abAj⟩ :=
    ((P.polyhedral.restrict_finite Cylinder ewp abAi).aQN
      Cylinder ewp aDI).a9z
  have abAk : Annulus.space = phi '' (P.map '' (Q ×ˢ J)) := by
    rw [abAj, fxd, image_image]
    rfl
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨Disk, aSZ, eD6, _⟩, _⟩, _⟩ :=
    arl (ι := Fin 2)
  have exm (b : Bool) : ∃ Cap : SimplicialComplex ℝ E,
      Cap.faces.Finite ∧ Cap.space = phi '' P.adB b := by
    have hPL : e5 e (P.b7B b) Disk.space :=
      eD6.symm ▸ P.f5N b
    obtain ⟨Cap, exm, bnx⟩ :=
      (hPL.aQN Disk aSZ aDI).a9z
    refine ⟨Cap, exm, ?_⟩
    rw [bnx, eD6, ← P.cDX, image_image]
    rfl
  have bgg (b : Bool) : ∃ Rim : SimplicialComplex ℝ E,
      Rim.faces.Finite ∧ Rim.space = phi '' P.aw0 b := by
    have hPL := (P.f5N b).restrict_finite Square bPh
      (eh8.subset.trans sphere_subset_closedBall)
    obtain ⟨Rim, bgg, dJH⟩ :=
      (hPL.aQN Square bPh aDI).a9z
    refine ⟨Rim, bgg, ?_⟩
    rw [dJH, eh8, ← P.iMh, image_image]
    rfl
  choose af4 bnx abAl using exm
  choose Rims dJH abAm using bgg
  exact ⟨Block, Annulus, af4, Rims, rf9, abAg, fY2, abAk,
    fun b => ⟨bnx b, abAl b⟩, fun b => ⟨dJH b, abAm b⟩⟩
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem rfM
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qb X]
    {e : ι → Qa X V3} {L U F anW S : Set X} {j : V2 → X}
    (P : uY e L j) (j8 : U ∩ frontier L = F)
    (cQ : MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1) U)
    (hnew : anW = (F \ P.acw) ∪ P.agy)
    (hS : S ⊆ anW) (xO : ∀ x ∈ S, connectedComponentIn anW x = S)
    (b : Bool) (hcap : P.adB b ⊆ S) (atY : Disjoint S (P.adB (!b)))
    (rim : C(Q, F)) (lW : ∀ u : Q, (rim u : X) = j u)
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) ≠ 1)
    (phi : X → E) (jw : Qg phi) (d7e : InjOn phi S)
    (aDI : ∀ i, k7 (phi ∘ (e i).symm) (e i).target) :
    ¬ Nonempty (oG e S) := by
  rintro ⟨abzh⟩
  have hvS : MapsTo (P.b7B b) D S := by
    intro z hz
    exact hcap ((P.cDX b).subset ⟨z, hz, rfl⟩)
  have abzi : InjOn (P.b7B b) D := by
    intro x hx y hy hxy
    exact congrArg Subtype.val ((P.kb5 b).injective
      (show P.b7B b (⟨x, hx⟩ : D) = P.b7B b (⟨y, hy⟩ : D) from hxy))
  have hout : (S \ P.b7B b '' D).Nonempty := by
    rw [P.cDX]
    exact P.abzj j8 cQ hnew xO b hcap
  obtain ⟨a, ha, ate, r7⟩ := abzh.abvm
    phi jw d7e aDI (P.b7B b) (P.f5N b) abzi hvS hout
  rw [P.cDX, P.iMh] at ate
  let T := S \ (P.adB b \ P.aw0 b)
  have hTF : T ⊆ F := P.abzk j8 cQ hnew hS b atY
  obtain ⟨bUW, H, ae5, _, abzl⟩ :=
    P.abzm j8 cQ rim lW anv
      (if b then (1 / 2 : ℝ) else -(1 / 2)) (by cases b <;> norm_num)
  have rfN (u : Q) : (bUW u : X) ∈ P.aw0 b := by
    rw [ae5]
    exact ⟨(u, if b then (1 / 2 : ℝ) else -(1 / 2)), ⟨u.property, rfl⟩, rfl⟩
  let rfO : C(Q, T) :=
    ⟨fun u => ⟨bUW u, hcap (P.cwi b (rfN u)),
      fun h => h.2 (rfN u)⟩,
      (continuous_subtype_val.comp bUW.continuous).subtype_mk _⟩
  let : ContractibleSpace T := ate
  have aag := SimplyConnectedSpace.paths_homotopic
    (dO.acZ.map rfO.continuous) (Path.refl (rfO dO.ajf))
  have iXs : (dO.acZ.map bUW.continuous).Homotopic
      (Path.refl (bUW dO.ajf)) := aag.map (ContinuousMap.inclusion hTF)
  exact abzl (Path.Homotopic.Quotient.eq.mpr iXs)
end PoincareMT.aY.uY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
variable {U V M ι : Type*} [Qc U] [Qe ℝ U]
  [Qc V] [Qe ℝ V] [FiniteDimensional ℝ V]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K : SimplicialComplex ℝ V} {j : V → t.Carrier} {R : Set M} {boundary : Set V}
namespace a9E
variable (D : a9E step K j R boundary)
theorem mWF
    (hcard : ∀ a ∈ K.faces, a.card ≤ 3)
    {x y : V} (hx : x ∈ K.space) (hy : y ∈ K.space) (hne : x ≠ y)
    (hxy : D.projected x = D.projected y) (hex : D.projected x ∉ D.cw7) :
    ∃ (i : Fin D.length) (x' y' : V) (old : (D.prior i.val).faces)
      (H : Qa V3 C3),
      ((x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x)) ∧
      x' ∈ intrinsicInterior ℝ (convexHull ℝ (D.face i : Set V)) ∧
      y' ∈ intrinsicInterior ℝ (convexHull ℝ (old.val : Set V)) ∧
      (D.face i).card = 3 ∧ old.val.card = 3 ∧
      D.endpoint x' ∈ (D.aP8 i).upper.source ∧
      D.projected y' ∈ (D.aP8 i).lower.source ∧
      (D.aP8 i).upper (D.endpoint x') = (D.aP8 i).lower (D.projected y') ∧
      (D.aP8 i).upper (D.endpoint x') ∈ H.source ∧
      H.source ⊆ (D.aP8 i).lower.target ∧
      H ((D.aP8 i).upper (D.endpoint x')) = 0 ∧
      k7 H H.source ∧ k7 H.symm H.target ∧
      (∀ z ∈ H.source, z ∈ (D.aP8 i).lower ''
        (D.projected '' convexHull ℝ (D.face i : Set V) ∩ (D.aP8 i).lower.source) ↔
          (H z).2 = 0) ∧
      ∀ z ∈ H.source, z ∈ (D.aP8 i).lower ''
        (D.projected '' convexHull ℝ (old.val : Set V) ∩ (D.aP8 i).lower.source) ↔
          (H z).1.1 = 0 := by
  obtain ⟨i, x', y', old, a, b, hswap, aGG, ajL, bzl,
    ha, ha0, hb, ha3, hb3, dgV, e3d, hpa, hpb, hspan⟩ :=
    D.kj9 hcard hx hy hne hxy hex
  have hpair : D.projected x' = D.projected y' := by
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxy
    · exact hxy.symm
  have hxQ : D.endpoint x' ∈ (D.aP8 i).upper.source :=
    ((D.states D.length).retained
      ⟨D.face i, (D.cMC.subset ⟨i, rfl⟩).1⟩ aGG).1
  have hyB : D.projected y' ∈ (D.aP8 i).lower.source :=
    hpair ▸ (D.aP8 i).kj6 hxQ
  have agh : (D.aP8 i).upper (D.endpoint x') =
      (D.aP8 i).lower (D.projected y') :=
    ((D.aP8 i).gVc (D.endpoint x')).trans
      (congrArg (D.aP8 i).lower hpair)
  have f65 : (D.aP8 i).upper (D.endpoint x') ∈
      intrinsicInterior ℝ (convexHull ℝ (b : Set V3)) := agh.symm ▸ hpb
  obtain ⟨H, hpH, hHO, hH0, apQ, dgK, hHA, hHB⟩ :=
    D.mWC hcard i old ha ha0 hb ha3 hb3 hspan hpa f65
      (D.mWG i) (D.abfo i aGG ajL)
  refine ⟨i, x', y', old, H, hswap, D.abfp i aGG ajL,
    bzl, dgV, e3d, hxQ, hyB, agh, hpH, ?_, hH0, apQ, dgK, ?_, ?_⟩
  · intro z hz
    exact (D.aP8 i).targets.subset
      ((D.aP8 i).aTZ (interior_subset (hHO hz).1))
  · intro z hz
    exact (D.mWH i (hHO hz)).symm.trans (hHA z hz)
  · intro z hz
    exact (D.mWI i old (hHO hz)).symm.trans (hHB z hz)
end a9E
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem abdw
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {f : P2 → X} {R : Set X}
    (J : SimplicialComplex ℝ P2) (hJ : J.faces.Finite)
    (hf : e5 e f J.space) (he : j3 e R)
    (hin : MapsTo f J.space R)
    (cW : ∀ x ∈ J.space, f x ∈ frontier R ↔ x ∈ frontier J.space)
    (biL : Disjoint (aac f J.space) (frontier J.space))
    (mD : ∀ x ∈ J.space, ∀ y ∈ J.space, x ≠ y → f x = f y →
      Nonempty (arZ e f J.space R x y))
    {L d b : ℝ} (hd : 0 < d) (oT : 4 * d < L) (hb : 0 < b) (hbd : b < d)
    (τ : (P2 × ℝ) → X) (hτ : e5 e τ (aSs L d))
    (abD : ∀ z ∈ aSs L d, ∀ w ∈ aSs L d,
      τ z = τ w ↔ z = w ∨
        (z.1 = (w.1.1, -w.1.2) ∧
          ((z.2 = 0 ∧ w.2 = 2 * L) ∨ (z.2 = 2 * L ∧ w.2 = 0))))
    (hτR : τ '' aSs L d ⊆ interior R)
    {T : Set P2} (hT : T ⊆ interior J.space)
    (c : m9 L d ≃ₜ T) (hc : c.f8)
    (hsource : ∀ s ∈ Icc 0 (4 * L), ∀ u : Icc (-d) d,
      f (c ⟨aen L (by linarith) ((s : AddCircle (4 * L)), u),
        ax1 hd oT _ u⟩) =
        if s ≤ 2 * L then τ ((u, u), s) else τ ((u, -u), s - 2 * L))
    (aHl : J.space ∩ f ⁻¹' (τ '' aSs L d) = T)
    (M : asJ f J.space) (i : M.Index)
    (agG : (fun p : m9 L d ↦ (c p : P2)) ''
      {p | depth L p = 0} = M.pieces i)
    (htrace : aac f J.space ∩ T = M.pieces i) :
    ∃ g : P2 → X, e5 e g J.space ∧ MapsTo g J.space R ∧
      EqOn g f (frontier J.space) ∧
      (∀ x ∈ J.space, g x ∈ frontier R ↔ x ∈ frontier J.space) ∧
      Disjoint (aac g J.space) (frontier J.space) ∧
      Qd (aac g J.space) ∧
      (∀ x ∈ J.space, ∀ y ∈ J.space, x ≠ y → g x = g y →
        Nonempty (arZ e g J.space R x y)) ∧
      IsLocallyInjective (fun x : J.space ↦ g x) ∧
      Nonempty (asJ g J.space) ∧
      Nat.card (ConnectedComponents (aac g J.space)) <
        Nat.card (ConnectedComponents (aac f J.space)) := by
  obtain ⟨K, g, hK, hKs, hcover, _, hg, aas, aEK, lW, blU,
    _, _, hrel, hnew, _⟩ :=
    mVr J hJ hf he hin cW hd oT hb hbd τ hτ abD hτR
      hT c hc hsource aHl
  have hKS : K.space ⊆ J.space := fun x hx ↦ hcover.subset (Or.inl hx)
  have hTC : IsClosed T := hc.symm.choose_spec.1.isCompact.isClosed
  have lU : M.pieces i ⊆ interior T := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := agG.symm.subset hx
    by_contra hn
    have hfT : (c p : P2) ∈ frontier T := ⟨subset_closure (c p).property, hn⟩
    have hfp := (hc.mVs rfl p).mp hfT
    have habs := (dhg hd (by linarith) p.property).mp hfp
    rw [hp, abs_zero] at habs
    linarith
  have dI4 : EqOn g f (J.space \ interior T) := by simpa only [hKs] using aas
  have dUJ : aac g J.space = aac f (J.space \ interior T) := by
    simpa only [hKs] using hnew
  obtain ⟨hopen, abdx, an4⟩ :=
    abbl hTC htrace lU dI4 dUJ
  let j : K.space → P2 := Subtype.val
  have iSK : {v : P2 × P2 | v.1 ∈ J.space ∧ v.2 ∈ J.space ∧
      g v.1 = g v.2 ∧ v.1 ≠ v.2} =
      (fun v : K.space × K.space ↦ (j v.1, j v.2)) ''
        {v | f v.1 = f v.2 ∧ (v.1 : P2) ≠ v.2} := by
    rw [hrel]
    ext v
    constructor
    · rintro ⟨hx, hy, heq, hne⟩
      exact ⟨(⟨v.1, hx⟩, ⟨v.2, hy⟩), ⟨heq, hne⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨heq, hne⟩, rfl⟩
      exact ⟨x.property, y.property, heq, hne⟩
  have e88 : aac g J.space =
      j '' {x : K.space | ∃ y : K.space, f x = f y ∧ (x : P2) ≠ y} := by
    rw [hnew]
    ext x
    constructor
    · rintro ⟨hx, y, hy, heq, hne⟩
      exact ⟨⟨x, hx⟩, ⟨⟨y, hy⟩, heq, hne⟩, rfl⟩
    · rintro ⟨x, ⟨y, heq, hne⟩, rfl⟩
      exact ⟨x.property, y, y.property, heq, hne⟩
  let E := Homeomorph.setCongr M.space
  let p := E.symm.trans (M.ae4.trans E)
  have bGc (x : aac f J.space) : f (p x) = f x := M.value (E.symm x)
  have c5r (x : aac f J.space) : (p x : P2) ≠ x := M.free (E.symm x)
  have bFW (x : aac f J.space) (y : P2) (hy : y ∈ J.space)
      (hxy : f x = f y) (hne : (x : P2) ≠ y) : y = (p x : P2) :=
    M.unique (E.symm x) y hy hne hxy
  have hG : Qd (aac f J.space) := by
    rw [← M.space]
    exact M.graph.adC M.finite
  have hS := J.adC hJ
  obtain ⟨iST, f7M, egp, iSU, fvG, hlocal⟩ :=
    iSL hKS (K.adC hK).isClosed
      hS hS hG p p.continuous bGc c5r bFW
      (eDk hin cW biL) mD
      j Subtype.val_injective continuous_subtype_val (fun x ↦ aas x.property)
      iSK e88 sdiff_subset sdiff_subset hopen hopen hf.continuousOn hg.continuousOn
      (Homeomorph.refl ↥(J.space \ T)) (fun x ↦ abdx x.property) an4
  have iSV : Disjoint (aac g J.space) (frontier J.space) := by
    apply disjoint_left.mpr
    intro x hx ag8
    obtain ⟨hxK, y, hyK, hxy, hne⟩ := hnew.subset hx
    exact disjoint_left.mp biL ⟨hKS hxK, y, hKS hyK, hxy, hne⟩ ag8
  have oq := e2T he.compatible J hJ hg aEK f7M
    egp fvG iSU
  exact ⟨g, hg, aEK, lW, blU, iSV, iST, fvG, hlocal, oq,
    abbk M i htrace lU dUJ⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
theorem arZ.iS8
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    [Qb X] {S : Set E}
    {e : ι → Qa X V3} {f : E → X} {R : Set X} {x y : E}
    (C : arZ e f S R x y) (K : SimplicialComplex ℝ E)
    (hKD : K.space ⊆ S) (hKC : MapsTo f K.space C.chart.source)
    (s : Finset E) (hs : s ∈ K.faces) :
    convexHull ℝ (s : Set E) ⊆ C.left ∨ convexHull ℝ (s : Set E) ⊆ C.right := by
  let A := convexHull ℝ (s : Set E)
  have hAD : A ⊆ S := (K.convexHull_subset_space hs).trans hKD
  have hAi : (Subtype.val : S → E) '' (Subtype.val ⁻¹' A) = A := by
    ext z
    exact ⟨fun ⟨u, hu, heq⟩ => heq ▸ hu, fun hz => ⟨⟨z, hAD hz⟩, hz, rfl⟩⟩
  have hconn : IsPreconnected ((Subtype.val : S → E) ⁻¹' A) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [hAi]
    exact (convex_convexHull ℝ _).isPreconnected
  have hcover : (Subtype.val : S → E) ⁻¹' A ⊆
      Subtype.val ⁻¹' C.left ∪ Subtype.val ⁻¹' C.right := by
    intro z hz
    exact C.aS1.subset ⟨z.property, hKC (K.convexHull_subset_space hs hz)⟩
  have hdis : Disjoint ((Subtype.val : S → E) ⁻¹' C.left) (Subtype.val ⁻¹' C.right) :=
    C.disjoint.preimage Subtype.val
  rcases hconn.subset_or_subset C.bEg C.bEh hdis hcover with hL | hR
  · exact Or.inl (fun z hz => hL (a := ⟨z, hAD hz⟩) hz)
  · exact Or.inr (fun z hz => hR (a := ⟨z, hAD hz⟩) hz)
theorem arZ.mUj
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    [Qb X] {S : Set E}
    {e : ι → Qa X V3} {f : E → X} {R : Set X} {x y : E}
    (C : arZ e f S R x y) (K : SimplicialComplex ℝ E)
    (hKD : K.space ⊆ S) (hKC : MapsTo f K.space C.chart.source) :
    (K.ayT C.left).space = K.space ∩ C.left ∧
    (K.ayT C.right).space = K.space ∩ C.right := by
  have kH (A B : Set E) (hdis : Disjoint A B)
      (q7 : ∀ s ∈ K.faces, convexHull ℝ (s : Set E) ⊆ A ∨
        convexHull ℝ (s : Set E) ⊆ B) : (K.ayT A).space = K.space ∩ A := by
    ext z
    constructor
    · intro hz
      obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.mp hz
      refine ⟨K.convexHull_subset_space hs.1 hzs, ?_⟩
      rcases q7 s hs.1 with hA | hB
      · exact hA hzs
      · obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs.1
        exact (disjoint_left.mp hdis (hs.2 v hv) (hB (subset_convexHull ℝ _ hv))).elim
    · rintro ⟨hz, hzA⟩
      obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.mp hz
      have hsA : convexHull ℝ (s : Set E) ⊆ A :=
        (q7 s hs).resolve_right (fun hB => disjoint_left.mp hdis hzA (hB hzs))
      exact SimplicialComplex.mem_space_iff.mpr ⟨s,
        ⟨hs, fun v hv => hsA (subset_convexHull ℝ _ hv)⟩, hzs⟩
  exact ⟨kH C.left C.right C.disjoint (C.iS8 K hKD hKC),
    kH C.right C.left C.disjoint.symm (fun s hs => (C.iS8 K hKD hKC s hs).symm)⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
theorem anD.iTb
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : anM e f R} {i : old.Index}
    (D : anD old i)
    (L : SimplicialComplex ℝ (D.sample → ℝ × V3)) (hL : L.faces.Finite)
    (hLK : L.space ⊆ D.complex.space)
    {x y : V2} (C : aU6 e f R x y)
    (hLC : MapsTo (fun z ↦ (D.inverse z : X)) L.space C.chart.source) :
    let branch (j : Bool) := if j then C.right else C.left
    let sheet (j : Bool) := L.space ∩
      {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) (if j then 1 else 0) = 0}
    ∃ (P : Bool → SimplicialComplex ℝ V2) (u : ∀ j, sheet j ≃ₜ (P j).space),
      (∀ j, (P j).faces.Finite) ∧
      (∀ j, (P j).space = (D2 ∩ (D.graph ∘ f) ⁻¹' L.space) ∩ branch j) ∧
      (∀ j, (u j).f8 ∧ (u j).symm.f8) ∧
      (∀ j (z : sheet j), f (u j z) = (D.inverse z : X) ∧ D.graph (f (u j z)) = z) ∧
      (∀ j (a : (P j).space), ((u j).symm a : D.sample → ℝ × V3) = D.graph (f a)) ∧
      (P false).space ∪ (P true).space = D2 ∩ (D.graph ∘ f) ⁻¹' L.space := by
  classical
  dsimp only
  let branch (j : Bool) := if j then C.right else C.left
  let sheet (j : Bool) := L.space ∩
    {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) (if j then 1 else 0) = 0}
  obtain ⟨T, hT, hTs⟩ := q50 D.dY8 L hL
  have bdQ : T.space = D2 ∩ (D.graph ∘ f) ⁻¹' L.space := by
    rw [hTs, D.ayU]
    apply Subset.antisymm
    · intro a ha
      exact ⟨ha.1.1, ha.2⟩
    intro a ha
    have oq := D.aTX ((D.graph ∘ f) a) (hLK ha.2)
    have hfx : (D.inverse ((D.graph ∘ f) a) : X) = f a :=
      D.bgq _ (D.inverse _).property _ oq
    exact ⟨⟨ha.1, show f a ∈ D.core from hfx ▸ (D.inverse _).property⟩, ha.2⟩
  have hTD : T.space ⊆ D2 := bdQ.subset.trans inter_subset_left
  have hTC : MapsTo f T.space C.chart.source := by
    intro a ha
    have haL := (bdQ.subset ha).2
    have oq := D.aTX ((D.graph ∘ f) a) (hLK haL)
    have hfx : (D.inverse ((D.graph ∘ f) a) : X) = f a :=
      D.bgq _ (D.inverse _).property _ oq
    exact hfx ▸ hLC haL
  have iTc := C.mUj T hTD hTC
  let P (j : Bool) := T.ayT (branch j)
  have hP (j : Bool) : (P j).faces.Finite := T.bUR _ hT
  have hPs (j : Bool) : (P j).space = T.space ∩ branch j := by
    cases j
    · exact iTc.1
    · exact iTc.2
  have bam (j : Bool) : (P j).space ⊆ D.source.space :=
    ((hPs j).subset.trans inter_subset_left).trans (hTs.subset.trans inter_subset_left)
  have bpB (j : Bool) : fF (D.graph ∘ f) (P j).space :=
    D.dY8.restrict (P j) (hP j) (bam j)
  have mUp (j : Bool) : InjOn f (branch j) := by
    cases j
    · intro a ha b hb hab
      exact congrArg Subtype.val (C.brY.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)
    · intro a ha b hb hab
      exact congrArg Subtype.val (C.brZ.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)
  have h4M (j : Bool) : InjOn (D.graph ∘ f) (P j).space := by
    intro a ha b hb hab
    exact mUp j ((hPs j).subset ha).2 ((hPs j).subset hb).2
      (D.bgq (f a) (D.ayU.subset (bam j ha)).2 (f b) hab)
  have iTd (j : Bool) (z : X) (hz : z ∈ C.chart.source) :
      z ∈ f '' branch j ↔ z ∈ R ∧ C.chart z (if j then 1 else 0) = 0 := by
    cases j
    · exact (C.blR z hz).trans and_comm
    · exact (C.blS z hz).trans and_comm
  have eYu (j : Bool) : branch j ⊆ D2 := by
    cases j
    · exact C.b7Z
    · exact C.b70
  have aZv (j : Bool) : (D.graph ∘ f) '' (P j).space = sheet j := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      have haT := ((hPs j).subset ha).1
      have haL := (bdQ.subset haT).2
      have hfx : (D.inverse ((D.graph ∘ f) a) : X) = f a :=
        D.bgq _ (D.inverse _).property _ (D.aTX _ (hLK haL))
      refine ⟨haL, (iTd j _ (hLC haL)).mp ?_⟩
      exact ⟨a, ((hPs j).subset ha).2, hfx.symm⟩
    · rintro ⟨hzL, hz⟩
      obtain ⟨a, ha, haf⟩ := (iTd j _ (hLC hzL)).mpr hz
      have r7 : D.graph (f a) = z := (congrArg D.graph haf).trans (D.aTX z (hLK hzL))
      exact ⟨a, (hPs j).symm.subset ⟨bdQ.symm.subset
        ⟨eYu j ha, show D.graph (f a) ∈ L.space from r7.symm ▸ hzL⟩, ha⟩, r7⟩
  have hex (j : Bool) : ∃ q : (P j).space ≃ₜ sheet j,
      q.f8 ∧ ∀ a : (P j).space, (q a : D.sample → ℝ × V3) = D.graph (f a) := by
    obtain ⟨q, hq, abR⟩ := (bpB j).akI (h4M j)
    exact ⟨q.trans (Homeomorph.setCongr (aZv j)),
      hq.setCongr rfl (aZv j), abR⟩
  choose q hq abR using hex
  let u (j : Bool) := (q j).symm
  refine ⟨P, u, hP, fun j => (hPs j).trans (congrArg (fun s => s ∩ branch j) bdQ),
    fun j => ⟨(hq j).symm, hq j⟩, ?_, abR, ?_⟩
  · intro j z
    have r7 : D.graph (f (u j z)) = z := by
      rw [← abR j, Homeomorph.apply_symm_apply]
    refine ⟨?_, r7⟩
    exact (D.bgq (D.inverse z) (D.inverse z).property (f (u j z))
      ((D.aTX z (hLK z.property.1)).trans r7.symm)).symm
  · rw [hPs false, hPs true, ← inter_union_distrib_left]
    apply Subset.antisymm
    · exact fun a ha => bdQ.subset ha.1
    · intro a ha
      have haT := bdQ.symm.subset ha
      exact ⟨haT, C.aS1.subset ⟨hTD haT, hTC haT⟩⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
  {old : anM e f R} {i : old.Index}
theorem aT0.q9E
    (D : aT0 old i) :
    fF (D.graph ∘ f) (old.pieces i) ∧
      InjOn (D.graph ∘ f) (old.pieces i) ∧
      (D.graph ∘ f) '' old.pieces i = (D.marks (.inr 2)).space := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [D.e3s] using (D.bbw 2).2.2.1
  · intro x hx y hy hxy
    exact old.ehY i D.gam hx hy
      (D.bgq (f x) (interior_subset (D.bEi ⟨x, hx, rfl⟩))
        (f y) hxy)
  · simpa only [D.e3s] using (D.bbw 2).2.2.2
theorem aT0.abjL
    (D : aT0 old i) {n : ℕ} (P : Polygon V2 (n + 3))
    (hP : P.vH) (hPi : Function.Injective P)
    (hPs : P.boundary ℝ = old.pieces i) :
    ∃ (m : ℕ) (Q : Polygon (D.sample → ℝ × V3) (m + 3)), Function.Injective Q ∧
      Q.vH ∧ Q.boundary ℝ = (D.marks (.inr 2)).space := by
  obtain ⟨hPL, hinj, himage⟩ := D.q9E
  obtain ⟨m, Q, hQi, hQ, hQs⟩ := P.brO hP hPi hPL hPs.subset
    (hinj.mono hPs.subset)
  exact ⟨m, Q, hQi, hQ, hQs.trans (by rw [hPs, himage])⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
noncomputable def dJh (L d a b : ℝ) : P2 →ᴬ[ℝ] P2 :=
  ((d⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap).prod
    (ContinuousAffineMap.const ℝ P2 a +
      (((b - a) / (4 * L)) • ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap)
theorem dhd (L d a b : ℝ) (x : P2) :
    dJh L d a b x =
      (x.2 / d, a + ((b - a) / (4 * L)) * x.1) := by
  simp [dJh, div_eq_inv_mul]
theorem eh4 {L d a b : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hab : a < b) :
    MapsTo (dJh L d a b) (rectangle (4 * L) d)
      (Icc (-1 : ℝ) 1 ×ˢ Icc a b) := by
  intro x hx
  have hp : 0 < 4 * L := by positivity
  have hc : 0 < (b - a) / (4 * L) := div_pos (sub_pos.mpr hab) hp
  rw [dhd]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [mem_Icc, le_div_iff₀ hd, div_le_iff₀ hd, neg_one_mul, one_mul] using hx.2
  · nlinarith [mul_nonneg hc.le hx.1.1]
  · have hh := mul_le_mul_of_nonneg_left hx.1.2 hc.le
    rw [div_mul_cancel₀ _ hp.ne'] at hh
    linarith
theorem abjO {L d a b : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hab : a < b) :
    dJh L d a b '' rectangle (4 * L) d =
      Icc (-1 : ℝ) 1 ×ˢ Icc a b := by
  apply Subset.antisymm (eh4 hL hd hab).image_subset
  rintro ⟨u, t⟩ ⟨hu, ht⟩
  have hp : 0 < 4 * L := by positivity
  have hdiff : 0 < b - a := sub_pos.mpr hab
  refine ⟨((4 * L) * ((t - a) / (b - a)), d * u), ?_, ?_⟩
  · refine ⟨⟨mul_nonneg hp.le (div_nonneg (sub_nonneg.mpr ht.1) hdiff.le), ?_⟩, ?_⟩
    · have hh : (t - a) / (b - a) ≤ 1 := (div_le_one hdiff).mpr (by linarith [ht.2])
      nlinarith
    · constructor <;> nlinarith [hu.1, hu.2]
  · rw [dhd]
    apply Prod.ext
    · dsimp
      field_simp
    · dsimp
      field_simp
      ring
theorem abjP {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    (a b : ℝ) : fF (dJh L d a b)
      (rectangle (4 * L) d) := by
  have agg := (aa2 (show (0 : ℝ) < 4 * L by positivity)).prod
    (aa2 (show -d < d by linarith))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := agg
  exact ⟨K, hK, hKs, K.wY (dJh L d a b)⟩
theorem abjQ {E : Type*} {L d a b : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hab : a < b) (phi : P2 → E)
    (abD : ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
      phi x = phi y ↔ x.1 = y.1 ∧
        (x.2 = y.2 ∨ (x.2 = a ∧ y.2 = b) ∨ (y.2 = a ∧ x.2 = b))) :
    ∀ x ∈ rectangle (4 * L) d, ∀ y ∈ rectangle (4 * L) d,
      (phi ∘ dJh L d a b) x =
        (phi ∘ dJh L d a b) y ↔
      x.2 = y.2 ∧ (x.1 : AddCircle (4 * L)) = (y.1 : AddCircle (4 * L)) := by
  intro x hx y hy
  let : Fact (0 < 4 * L) := ⟨by positivity⟩
  have hp : 0 < 4 * L := by positivity
  have hc : 0 < (b - a) / (4 * L) := div_pos (sub_pos.mpr hab) hp
  have hcp : ((b - a) / (4 * L)) * (4 * L) = b - a := div_mul_cancel₀ _ hp.ne'
  have htime (s t : ℝ) :
      a + ((b - a) / (4 * L)) * s = a + ((b - a) / (4 * L)) * t ↔ s = t :=
    add_left_cancel_iff.trans (mul_right_inj' hc.ne')
  have hstart (s : ℝ) : a + ((b - a) / (4 * L)) * s = a ↔ s = 0 := by
    simpa only [mul_zero, add_zero] using htime s 0
  have j6 (s : ℝ) : a + ((b - a) / (4 * L)) * s = b ↔ s = 4 * L := by
    simpa only [hcp, add_sub_cancel] using htime s (4 * L)
  rw [Function.comp_apply, Function.comp_apply,
    abD _ (eh4 hL hd hab hx)
      _ (eh4 hL hd hab hy),
    dhd, dhd,
    AddCircle.coR hx.1 hy.1]
  simp only [div_left_inj' hd.ne', htime, hstart, j6]
  tauto
theorem kjC
    {E : Type*} [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {L d a b : ℝ} (hd : 0 < d) (oT : 4 * d < L) (hab : a < b)
    (phi : P2 → E) (jw : fF phi (Icc (-1 : ℝ) 1 ×ˢ Icc a b))
    (abD : ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
      phi x = phi y ↔ x.1 = y.1 ∧
        (x.2 = y.2 ∨ (x.2 = a ∧ y.2 = b) ∨ (y.2 = a ∧ x.2 = b))) :
    ∃ c : m9 L d ≃ₜ (phi '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b)),
      c.f8 ∧ c.symm.f8 ∧
      (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        (c ⟨aen L (by linarith) ((s : AddCircle (4 * L)), u),
          _root_.dO.ax1 hd oT _ u⟩ : E) =
        phi (u / d, a + ((b - a) / (4 * L)) * s)) := by
  have hL : 0 < L := by linarith
  let psi := phi ∘ dJh L d a b
  have aad : fF psi (rectangle (4 * L) d) :=
    jw.comp (abjP hL hd a b)
      (eh4 hL hd hab)
  obtain ⟨c, hc, hci, hval, _⟩ := _root_.dO.df9
    hd oT psi aad (abjQ hL hd hab phi abD)
  have himage : psi '' rectangle (4 * L) d = phi '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b) := by
    change (phi ∘ dJh L d a b) '' rectangle (4 * L) d = _
    rw [image_comp, abjO hL hd hab]
  let c' := c.trans (Homeomorph.setCongr himage)
  have hc' : c'.f8 := by
    obtain ⟨g, hg, ag6⟩ := hc
    exact ⟨g, hg, ag6⟩
  refine ⟨c', hc', hc'.symm, ?_⟩
  intro s hs u
  exact (hval s hs u).trans (congrArg phi (dhd L d a b (s, u)))
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
local notation "tubeSet" => aef.iG
theorem anM.mSh
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    (old : anM e f R) (hf : e5 e f D2)
    (he : j3 e R) (i : old.Index)
    (hball : c8 ℝ (old.pieces i) (old.pieces i ∩ Q2))
    (hin : MapsTo f D2 R) (cW : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2) :
    ∃ D : aT0 old i,
      letI : ∀ j, Fintype (D.marks j).faces := fun j ↦ (D.bh6 j).2.1.fintype
      ∃ (a : I01 ≃ₜ old.pieces i) (b : I01 ≃ₜ (D.marks (.inr 2)).space)
        (sigma : C3 → (D.sample → ℝ × V3)) (τ : C3 → X),
        a.f8 ∧ b.f8 ∧
        (∀ t : I01, (b t : D.sample → ℝ × V3) = D.graph (f (a t))) ∧
        τ = (fun z ↦ (D.inverse z : X)) ∘ sigma ∧
        fF sigma tubeSet ∧ InjOn sigma tubeSet ∧
        sigma '' tubeSet = ((D.marks (.inl false)).ai9
          (D.marks (.inr 2))).space ∧
        MapsTo sigma tubeSet D.complex.space ∧
        (∀ t : I01, sigma ((0, 0), t) = b t) ∧
        (∀ j : Fin 2, ∀ z ∈ tubeSet,
          sigma z ∈ (D.marks (.inr j.castSucc)).space ↔
            z.1.2 = if j = 0 then z.1.1 else -z.1.1) ∧
        (∀ z ∈ tubeSet, sigma z ∈ (D.marks (.inl true)).space ↔ z.2 = 0 ∨ z.2 = 1) ∧
        e5 e τ tubeSet ∧ InjOn τ tubeSet ∧ MapsTo τ tubeSet R ∧
        τ '' tubeSet = (fun z ↦ (D.inverse z : X)) ''
          ((D.marks (.inl false)).ai9 (D.marks (.inr 2))).space ∧
        (∀ t : I01, τ ((0, 0), t) = f (a t)) ∧
        (∀ j : Fin 2, ∀ z ∈ tubeSet,
          τ z ∈ f '' (D.source j.castSucc).space ↔
            z.1.2 = if j = 0 then z.1.1 else -z.1.1) ∧
        (∀ j : Fin 2, ∀ z ∈ tubeSet,
          τ z ∈ f '' (D.clips j.castSucc).space ↔
            z.1.2 = if j = 0 then z.1.1 else -z.1.1) ∧
        (∀ z ∈ tubeSet, τ z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1) ∧
        τ '' tubeSet ⊆ D.core ∧
        (∀ x ∈ D2, f x ∈ τ '' tubeSet →
          x ∈ (D.source 0).space ∪ (D.source 1).space) ∧
        ∀ x ∈ D2, f x ∈ τ '' tubeSet →
          x ∈ (D.clips 0).space ∪ (D.clips 1).space := by
  classical
  obtain ⟨D, hD⟩ := old.mZv hf he i hball hin cW
  let _ : ∀ j, Fintype (D.marks j).faces := fun j ↦ (D.bh6 j).2.1.fintype
  obtain ⟨a, b, iG, ha, hb, ajU, atC, hgb, mJ, aer, rP⟩ := hD
  obtain ⟨sigma, oO, e2B, gaX, e2C, e2D, iVH⟩ :=
    rbQ
      (fun j : Fin 2 ↦ (D.marks (.inr j.castSucc)).space)
      iG ajU (fun t ↦ (b t : D.sample → ℝ × V3)) mJ aer rP
  let τ : C3 → X := (fun z ↦ (D.inverse z : X)) ∘ sigma
  have hNR : ((D.marks (.inl false)).ai9
      (D.marks (.inr 2))).space ⊆ (D.marks (.inl false)).space := by
    intro z hz
    have h := SimplicialComplex.zV
      ((D.marks (.inl false)).bJ4 (D.marks (.inr 2))) hz
    rwa [(D.marks (.inl false)).azA.aaN] at h
  have dxW : MapsTo sigma tubeSet (D.marks (.inl false)).space :=
    fun z hz ↦ hNR (gaX.subset (mem_image_of_mem sigma hz))
  have b3r : MapsTo sigma tubeSet D.complex.space := fun z hz ↦
    SimplicialComplex.zV (D.bh6 (.inl false)).1 (dxW hz)
  have f82 : e5 e τ tubeSet := by
    obtain ⟨L, hL, hLs, mZy⟩ := oO
    have h := D.bbs.afH L hL
      (show fF sigma L.space from ⟨L, hL, rfl, mZy⟩)
      (show MapsTo sigma L.space D.complex.space from hLs.symm ▸ b3r)
    exact hLs ▸ h
  have hτi : InjOn τ tubeSet := by
    intro x hx y hy hxy
    apply e2B hx hy
    have h := congrArg D.graph hxy
    change D.graph (D.inverse (sigma x)) = D.graph (D.inverse (sigma y)) at h
    rwa [D.aTX _ (b3r hx), D.aTX _ (b3r hy)] at h
  have hτR : MapsTo τ tubeSet R := fun z hz ↦
    (D.bRa D.duF (sigma z) (b3r hz)).mp (dxW hz)
  have iVI : τ '' tubeSet = (fun z ↦ (D.inverse z : X)) ''
      ((D.marks (.inl false)).ai9 (D.marks (.inr 2))).space := by
    rw [← gaX, ← image_comp]
  have hτC : τ '' tubeSet ⊆ D.core := by
    rintro _ ⟨z, _, rfl⟩
    exact (D.inverse (sigma z)).property
  have iVJ (j : Fin 2) (z : C3) (hz : z ∈ tubeSet) :
      τ z ∈ f '' (D.source j.castSucc).space ↔
        z.1.2 = if j = 0 then z.1.1 else -z.1.1 :=
    (D.bRa (D.cWk j.castSucc) (sigma z) (b3r hz)).symm.trans
      (e2D j z hz)
  have mZz (j : Fin 2) (z : C3) (hz : z ∈ tubeSet) :
      τ z ∈ f '' (D.clips j.castSucc).space ↔
        z.1.2 = if j = 0 then z.1.1 else -z.1.1 := by
    rw [← iVJ j z hz, (D.bbw j.castSucc).2.1]
    constructor
    · exact fun h ↦ image_mono inter_subset_left h
    · rintro ⟨x, hx, hfx⟩
      have hxC : f x ∈ D.core := hfx.symm ▸
        (show τ z ∈ D.core from (D.inverse (sigma z)).property)
      exact ⟨x, ⟨hx, hxC⟩, hfx⟩
  have bzf (z : C3) (hz : z ∈ tubeSet) :
      τ z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1 :=
    (D.bRa D.dJy (sigma z) (b3r hz)).symm.trans (iVH z hz)
  have hpre (x : V2) (hx : x ∈ D2) (hfx : f x ∈ τ '' tubeSet) :
      x ∈ (D.source 0).space ∪ (D.source 1).space :=
    D.b3s x hx (D.bem (hτC hfx))
  refine ⟨D, a, b, sigma, τ, ha, hb, atC, rfl, oO, e2B, gaX, b3r,
    e2C, e2D, iVH, f82, hτi, hτR, iVI, ?_, iVJ, mZz,
    bzf, hτC, hpre, ?_⟩
  · intro t
    change (D.inverse (sigma ((0, 0), t)) : X) = f (a t)
    rw [e2C]
    exact hgb t
  · intro x hx hfx
    rw [(D.bbw 0).2.1, (D.bbw 1).2.1]
    exact (hpre x hx hfx).elim (fun h ↦ Or.inl ⟨h, hτC hfx⟩)
      (fun h ↦ Or.inr ⟨h, hτC hfx⟩)
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Geometry.SimplicialComplex Topology
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
variable {M ι : Type*} [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
set_option maxHeartbeats 800000 in
theorem bny.q0u
    {s t : Stage e S f r C} (step : Step s t) {R wS : Set M}
    {base : wS} {aEH : Subgroup (Qi wS base)}
    {old : aSq t R wS base aEH}
    (data : bny step old)
    (a : D) (w : a3z (step.projection ∘ step.inclusion))
    (c : V3 ≃L[ℝ] C3) (Q : Qa s.Carrier V3)
    (J K : SimplicialComplex ℝ V3)
    (hJQ : J.space ⊆ Q.target)
    (akn : ∀ k, (s.charts k).symm.trans Q ∈ jz V3)
    (hQzero : Q (step.projection (step.inclusion (data.initial.map a))) = 0)
    (hKs : K.space = (w.right.trans Q) ''
      (data.initial.map '' D ∩ (w.right.trans Q).source) ∩ J.space)
    (adH : ∀ y ∈ Q.source,
      y ∈ (step.projection ∘ step.inclusion) '' (data.initial.map '' D ∩ w.left.source) ↔
        0 ≤ (c (Q y)).1.1 ∧ (c (Q y)).2 = 0)
    (hbad : ∀ y ∈ Q.source,
      y ∈ (fun z : V2 × V2 ↦
        step.projection (step.inclusion (data.initial.map z.1))) '' data.exceptional →
      y = step.projection (step.inclusion (data.initial.map a)))
    (v : V3) (hvK : v ∈ K.space) (hvJ : v ∈ interior J.space)
    (dOQ : 0 < (c v).1.1) (aom : (c v).2 = 0) :
    v ∈ closure (K.space ∩ {z | 0 < (c z).2}) ∧
    v ∈ closure (K.space ∩ {z | (c z).2 < 0}) := by
  classical
  obtain ⟨H, a6S, bkv, _hHinv, aer, hflat⟩ :=
    data.q0v step a w c Q J K hJQ akn hQzero hKs
      adH hbad v hvK hvJ dOQ aom
  let shift : V3 ≃ᴬ[ℝ] V3 := ContinuousAffineEquiv.constVAdd ℝ V3 (-v)
  have hshift : shift v = 0 := by change -v + v = 0; exact neg_add_cancel v
  have a58 := K.wY shift.toContinuousAffineMap
  let aDF := a58.afc shift.injective.injOn
  have bKh : aDF.space = shift '' K.space :=
    a58.akX shift.injective.injOn
  let height : V3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap
  have ju (z : V3) : height (shift z) = (c z).2 := by
    change (c (-v + z)).2 = (c z).2
    rw [map_add, map_neg]
    change -(c v).2 + (c z).2 = (c z).2
    rw [aom, neg_zero, zero_add]
  have ajv := eCH aDF height
    (c.symm ((0, 0), 1)) (by change (c (c.symm ((0, 0), 1))).2 = 1; rw [c.apply_symm_apply])
    H a6S bkv hflat (fun z hz ↦ by rw [bKh]; exact aer z hz)
  have pull (test : ℝ → Prop)
      (hcl : (0 : V3) ∈ closure (aDF.space ∩ {x | test (height x)})) :
      v ∈ closure (K.space ∩ {x | test ((c x).2)}) := by
    apply _root_.mem_closure_iff.mpr
    intro O hO hvO
    obtain ⟨z, hzO, hzK, hzt⟩ := _root_.mem_closure_iff.mp hcl (shift '' O)
      (shift.toHomeomorph.isOpenMap _ hO) ⟨v, hvO, hshift⟩
    obtain ⟨x, xQ, rfl⟩ := hzO
    have hxK : x ∈ K.space := shift.injective.mem_set_image.mp (bKh.subset hzK)
    have e2c : test ((c x).2) := by
      rw [← ju x]
      exact hzt
    exact ⟨x, xQ, hxK, e2c⟩
  exact ⟨pull (fun x ↦ 0 < x) ajv.1, pull (fun x ↦ x < 0) ajv.2⟩
set_option maxHeartbeats 800000 in
theorem bny.aa1e
    {s t : Stage e S f r C} (step : Step s t) {R wS : Set M}
    {base : wS} {aEH : Subgroup (Qi wS base)}
    {old : aSq t R wS base aEH}
    (data : bny step old)
    (a : D) (w : a3z (step.projection ∘ step.inclusion))
    (c : V3 ≃L[ℝ] C3) (Q : Qa s.Carrier V3)
    (J K : SimplicialComplex ℝ V3)
    (hJQ : J.space ⊆ Q.target)
    (akn : ∀ k, (s.charts k).symm.trans Q ∈ jz V3)
    (hQzero : Q (step.projection (step.inclusion (data.initial.map a))) = 0)
    (hKs : K.space = (w.right.trans Q) ''
      (data.initial.map '' D ∩ (w.right.trans Q).source) ∩ J.space)
    (adH : ∀ y ∈ Q.source,
      y ∈ (step.projection ∘ step.inclusion) '' (data.initial.map '' D ∩ w.left.source) ↔
        0 ≤ (c (Q y)).1.1 ∧ (c (Q y)).2 = 0)
    (hbad : ∀ y ∈ Q.source,
      y ∈ (fun z : V2 × V2 ↦
        step.projection (step.inclusion (data.initial.map z.1))) '' data.exceptional →
      y = step.projection (step.inclusion (data.initial.map a)))
    (hK : K.faces.Finite)
    (v : V3) (hvK : v ∈ K.vertices) (hvJ : v ∈ interior J.space)
    (dOQ : 0 < (c v).1.1) (aom : (c v).2 = 0) :
    ((K.link v).space ∩ {z | (c z).2 = 0}).ncard = 2 ∧
    (∃ z ∈ (K.link v).space, 0 < (c z).2) ∧
    ∃ z ∈ (K.link v).space, (c z).2 < 0 := by
  classical
  obtain ⟨H, a6S, bkv, aNc, aer, hflat⟩ :=
    data.q0v step a w c Q J K hJQ akn hQzero hKs
      adH hbad v (K.vertices_subset_space hvK) hvJ dOQ aom
  let shift : V3 ≃ᴬ[ℝ] V3 := ContinuousAffineEquiv.constVAdd ℝ V3 (-v)
  have hshift : shift v = 0 := by change -v + v = 0; exact neg_add_cancel v
  have a58 := K.wY shift.toContinuousAffineMap
  let aDF := a58.afc shift.injective.injOn
  have cIJ : aDF.faces.Finite := a58.apx shift.injective.injOn hK
  have bKh : aDF.space = shift '' K.space :=
    a58.akX shift.injective.injOn
  have dt1 : (0 : V3) ∈ aDF.vertices := by
    rw [a58.aTS shift.injective.injOn]
    exact ⟨v, hvK, hshift⟩
  let height : V3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap
  have ju (z : V3) : height (shift z) = (c z).2 := by
    change (c (-v + z)).2 = (c z).2
    rw [map_add, map_neg]
    change -(c v).2 + (c z).2 = (c z).2
    rw [aom, neg_zero, zero_add]
  have aqU (z : V3) (hz : z ∈ H.source) :
      (z ∈ aDF.space ↔ (H z).1.1 = 0) ∧ (height z = 0 ↔ (H z).2 = 0) := by
    refine ⟨?_, hflat z hz⟩
    rw [bKh]
    exact aer z hz
  have cEx := iQL aDF cIJ dt1
    height.toLinearMap
    H a6S bkv aNc (fun z hz ↦ and_congr (aqU z hz).1 (aqU z hz).2)
  have awY := eCH aDF height
    (c.symm ((0, 0), 1)) (by change (c (c.symm ((0, 0), 1))).2 = 1; rw [c.apply_symm_apply])
    H a6S bkv (fun z hz ↦ (aqU z hz).2) (fun z hz ↦ (aqU z hz).1)
  have ajv := aDF.f8f
    cIJ dt1 height.toLinearMap awY.1 awY.2
  have ace : (aDF.link 0).space = shift '' (K.link v).space := by
    have h := a58.blI shift.injective.injOn hvK
    change (aDF.link (shift v)).space = shift '' (K.link v).space at h
    simpa only [hshift] using h
  have aUI : shift '' ((K.link v).space ∩ {z | (c z).2 = 0}) =
      (aDF.link 0).space ∩ {z | height z = 0} := by
    rw [ace]
    ext x
    constructor
    · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
      exact ⟨mem_image_of_mem shift hz, (ju z).trans hz0⟩
    · rintro ⟨⟨z, hz, rfl⟩, hz0⟩
      exact ⟨z, ⟨hz, (ju z).symm.trans hz0⟩, rfl⟩
  change ((aDF.link 0).space ∩ {z | height z = 0}).ncard = 2 at cEx
  rw [← aUI, shift.injective.injOn.ncard_image] at cEx
  obtain ⟨⟨u, hu, hupos⟩, v', hv', ceM⟩ := ajv
  obtain ⟨u', hu', rfl⟩ := ace.subset hu
  obtain ⟨v'', hv'', rfl⟩ := ace.subset hv'
  exact ⟨cEx, ⟨u', hu', by
    calc
      0 < height (shift u') := hupos
      _ = (c u').2 := ju u'⟩,
    v'', hv'', by
      calc
        (c v'').2 = height (shift v'') := (ju v'').symm
        _ < 0 := ceM⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Geometry.SimplicialComplex Topology unitInterval
open scoped Topology
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
variable {M ι : Type*} [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
set_option maxHeartbeats 1600000 in
theorem bny.aa1s
    {s t : Stage e S f r C} {step : Step s t} {R wS : Set M}
    {base : wS} {aEH : Subgroup (Qi wS base)}
    {old : aSq t R wS base aEH}
    (data : bny step old)
    (he : PoincareMT.aY.j3 e R) (hF : wS ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' wS)) :
  ∀ a b : D, a ≠ b → (a : V2) ∉ Rim →
    step.projection (step.inclusion (data.initial.map a)) =
      step.projection (step.inclusion (data.initial.map b)) →
    ∀ U : Set s.Carrier, IsOpen U →
      step.projection (step.inclusion (data.initial.map a)) ∈ U →
      ∃ (w : a3z (step.projection ∘ step.inclusion))
        (c : V3 ≃L[ℝ] C3) (Q : Qa s.Carrier V3)
        (J P P₀ R₀ K K₀ L : SimplicialComplex ℝ V3)
        (q : V3 → ℝ × ℝ) (ρ δ : ℝ),
        data.initial.map a ∈ w.left.source ∧ data.initial.map b ∈ w.right.source ∧
        step.projection (step.inclusion (data.initial.map a)) ∈ Q.source ∧
        Q (step.projection (step.inclusion (data.initial.map a))) = 0 ∧
        Q.source ⊆ U ∩ interior (s.projection ⁻¹' R) ∧ Q.source ⊆ w.target ∧
        (∀ k, (s.charts k).symm.trans Q ∈ jz V3) ∧
        (∀ k, (t.charts k).symm.trans (w.left.trans Q) ∈ jz V3 ∧
          (t.charts k).symm.trans (w.right.trans Q) ∈ jz V3) ∧
        (∀ y ∈ Q.source,
          y ∈ (step.projection ∘ step.inclusion) '' (data.initial.map '' D ∩ w.left.source) ↔
            (c (Q y)).2 = 0) ∧
        J.faces.Finite ∧ J.space ⊆ Q.target ∧ (0 : V3) ∈ interior J.space ∧
        0 < ρ ∧ ball (0 : V3) ρ ⊆ interior J.space ∧
        closedBall (0 : V3) ρ ⊆ interior J.space ∧
        P.space = (w.right.trans Q) ''
          (data.initial.map '' D ∩ (w.right.trans Q).source) ∩ J.space ∧
        P₀.space = P.space \ ball (0 : V3) ρ ∧
        R₀.faces.Finite ∧ R₀.aqi J ∧ K ≤ R₀ ∧ K.space = P.space ∧
        K.n9 q ∧ InjOn q K.space ∧ K₀ ≤ K ∧ K₀.space = P₀.space ∧
        (∀ z ∈ P.space, z ∈ interior J.space → q z ∈ interior (q '' P.space)) ∧
        (step.projection ∘ step.inclusion) ⁻¹' (Q.symm '' J.space) =
          (w.left.trans Q).symm '' J.space ∪ (w.right.trans Q).symm '' J.space ∧
        (∀ v ∈ P₀.space, v ∈ interior J.space → (c v).2 = 0 →
          ∃ T : Qa V3 C3,
            (0 : V3) ∈ T.source ∧ T 0 = 0 ∧
            k7 T.symm T.target ∧
            (∀ z ∈ T.source, z ∈ (fun x : V3 => -v + x) '' K.space ↔
              (T z).1.1 = 0) ∧
            ∀ z ∈ T.source, (c z).2 = 0 ↔ (T z).2 = 0) ∧
        (∀ v ∈ P₀.space, v ∈ interior J.space → (c v).2 = 0 →
          v ∈ closure (K.space ∩ {z | 0 < (c z).2}) ∧
          v ∈ closure (K.space ∩ {z | (c z).2 < 0})) ∧
        (∀ v ∈ K₀.vertices, v ∈ interior J.space → (c v).2 = 0 →
          ((K.link v).space ∩ {z | (c z).2 = 0}).ncard = 2 ∧
          (∃ z ∈ (K.link v).space, 0 < (c z).2) ∧
          ∃ z ∈ (K.link v).space, (c z).2 < 0) ∧
        (∀ v ∈ K.vertices, v ∈ interior J.space →
          ∃ (n : ℕ) (T : Polygon V3 (n + 3)), Function.Injective T ∧
            T.vH ∧ T.boundary ℝ = (K.link v).space) ∧
        L.faces.Finite ∧ L.space = J.space ∩ {z | (c z).2 = 0} ∧
        0 < δ ∧ (∀ v ∈ R₀.vertices, (c v).2 ≠ 0 → δ ≤ |(c v).2|) ∧
        ∀ ε : ℝ, 0 < ε → ∃ H : aCl J.space P₀.space ε,
          R₀.n9 (H.map 1) ∧
          (∀ v ∈ R₀.vertices, (c v).2 ≠ 0 → ∀ u,
            (0 < (c (H.map u v)).2 ↔ 0 < (c v).2) ∧
            ((c (H.map u v)).2 < 0 ↔ (c v).2 < 0)) ∧
          (∀ v ∈ K.vertices,
            (c (H.map 1 v)).2 = 0 ↔ v ∈ K₀.vertices ∧ (c v).2 = 0) ∧
          (∀ face ∈ K.faces, (∀ v ∈ face, (c (H.map 1 v)).2 = 0) ↔
            face ∈ K₀.faces ∧ ∀ v ∈ face, (c v).2 = 0) ∧
          (∀ face ∈ K.faces, face ∉ K₀.faces → ∀ other ∈ L.faces,
            affineSpan ℝ (H.map 1 '' (face : Set V3) ∪ (other : Set V3)) = ⊤ ∨
              Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (face : Set V3))))
                (convexHull ℝ (other : Set V3))) ∧
          ∃ brX aFk : SimplicialComplex ℝ V3,
            brX.faces.Finite ∧ brX.space = J.space ∧ aFk ≤ brX ∧
            aFk.space = H.map 1 '' P.space ∧ K₀ ≤ aFk ∧
            aFk.n9 (q ∘ (H.map 1).symm) ∧
            InjOn (q ∘ (H.map 1).symm) aFk.space ∧
            (∀ v ∈ K.vertices,
              (aFk.link (H.map 1 v)).space = H.map 1 '' (K.link v).space ∧
              (aFk.jZ (H.map 1 v)).space = H.map 1 '' (K.jZ v).space) ∧
            (∀ v ∈ K.vertices, v ∈ interior J.space →
              ∃ (n : ℕ) (T : Polygon V3 (n + 3)), Function.Injective T ∧
                T.vH ∧ T.boundary ℝ = (aFk.link (H.map 1 v)).space) ∧
          ∃ (G : I → t.Carrier ≃ₜ t.Carrier)
            (new : aSq t R wS base aEH),
          Qg (fun z : I × t.Carrier => G z.1 z.2) ∧
          Qg (fun z : I × t.Carrier => (G z.1).symm z.2) ∧
          (∀ x, G 0 x = x) ∧
          (∀ u, EqOn (G u)
            ((w.right.trans Q).symm ∘ H.map u ∘ (w.right.trans Q))
              (w.right.trans Q).source) ∧
          (∀ u, EqOn (G u) id ((w.right.trans Q).symm '' J.space)ᶜ) ∧
          (∀ u, EqOn (G u) id ((w.right.trans Q).symm '' P₀.space)) ∧
          (∀ u, EqOn (G u) id w.left.source) ∧
          (∀ u, EqOn (G u) id (frontier (t.projection ⁻¹' R))) ∧
          (∀ u, (G u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R) ∧
          (∀ u k l, (t.charts k).symm.trans
            ((G u).toOpenPartialHomeomorph.trans (t.charts l)) ∈ jz V3) ∧
          (∀ x, new.map x = G 1 (data.initial.map x)) ∧ new.rim = data.initial.rim ∧
          HEq new.aFh data.initial.aFh ∧
          (∀ x : Rim, new.map x = data.initial.map x) ∧
          (w.right.trans Q) '' (new.map '' D ∩ (w.right.trans Q).source) ∩ J.space =
            H.map 1 '' P.space ∧
          (∀ v ∈ K₀.vertices, v ∈ interior J.space → (c v).2 = 0 →
            ∀ W : Set s.Carrier, IsOpen W → Q.symm v ∈ W →
              ∃ T : Qa s.Carrier V3,
                Q.symm v ∈ T.source ∧ T (Q.symm v) = 0 ∧
                T.source ⊆ W ∩ (Q.source ∩ interior (s.projection ⁻¹' R)) ∧
                (∀ k, (s.charts k).symm.trans T ∈ jz V3) ∧
                (step.projection ∘ step.inclusion) ⁻¹' T.source =
                  (w.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∪
                    (w.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∧
                (∀ y ∈ T.source,
                  y ∈ (step.projection ∘ step.inclusion) ''
                    (new.map '' D ∩ w.left.source) ↔ (c (T y)).1.1 = 0) ∧
                ∀ y ∈ T.source,
                  y ∈ (step.projection ∘ step.inclusion) ''
                    (new.map '' D ∩ w.right.source) ↔ (c (T y)).2 = 0) ∧
          ∃ (Z : SimplicialComplex ℝ (V2 × V2)) (E : SimplicialComplex ℝ V2)
            (first : Z.space ≃ₜ E.space),
            Z.faces.Finite ∧ E.faces.Finite ∧
            Z.space = {z | z.1 ∈ D ∧ z.2 ∈ D ∧
              step.projection (step.inclusion (new.map z.1)) =
                step.projection (step.inclusion (new.map z.2)) ∧ z.1 ≠ z.2} ∧
            E.space = {x | x ∈ D ∧ ∃ y ∈ D, x ≠ y ∧
              step.projection (step.inclusion (new.map x)) =
                step.projection (step.inclusion (new.map y))} ∧
            first.f8 ∧ first.symm.f8 ∧
            ∀ z : Z.space, (first z : V2) = z.val.1 := by
  classical
  let initial := data.initial
  have hop := data.aa1c he hF hopen
  intro a b hab aRV hpair U hU haU
  obtain ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ,
    ha, hb, haQ, hQzero, hQU, hQw, akn, _hbranches, adH,
    hJ, hJQ, bQY, hρ, hball, hclosed, hPs, a55, hR₀, _hR₀J, hKR, hKs,
    _hqK, _hqi, brl, aw5, _hqint, oL, mO2, bt7, c2M, abz,
    _hL, _hLs, _hδ, _hmargin, cpz⟩ := hop a b hab aRV hpair U hU haU
  refine ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ,
    ha, hb, haQ, hQzero, hQU, hQw, akn, _hbranches, adH,
    hJ, hJQ, bQY, hρ, hball, hclosed, hPs, a55, hR₀, _hR₀J, hKR, hKs,
    _hqK, _hqi, brl, aw5, _hqint, oL, mO2, bt7, c2M, abz,
    _hL, _hLs, _hδ, _hmargin, ?_⟩
  intro ε hε
  obtain ⟨H, hH, ajv, _hzero, _hfaces, _hposition,
    brX, aFk, eCJ, gTC, hKN, fuL, fn6, _hqnew, _hqin,
    bcq, _hnewlinks, G, new, hG, apS, aoQ, _hformula,
    anQ, _hGprotected, bU0, bpx, bEa, _hGPL, b3n,
    lW, iQD, _hrimpoint, eCG, relation⟩ := cpz ε hε
  have hK : K.faces.Finite := hR₀.subset hKR
  have f8g : aFk.faces.Finite := eCJ.subset hKN
  let p := step.projection ∘ step.inclusion
  have hleft (y : s.Carrier) (hy : y ∈ Q.source) :
      y ∈ p '' (new.map '' D ∩ w.left.source) ↔ (c (Q y)).2 = 0 := by
    rw [← adH y hy]
    constructor
    · rintro ⟨z, ⟨⟨x, hx, rfl⟩, hxl⟩, hxy⟩
      have hfix : G 1 (new.map x) = new.map x := bU0 1 hxl
      have heq : new.map x = initial.map x := (G 1).injective (hfix.trans (b3n x))
      exact ⟨initial.map x, ⟨mem_image_of_mem initial.map hx, heq ▸ hxl⟩, heq ▸ hxy⟩
    · rintro ⟨z, ⟨⟨x, hx, rfl⟩, hxl⟩, hxy⟩
      have heq : new.map x = initial.map x := (b3n x).trans (bU0 1 hxl)
      exact ⟨new.map x, ⟨mem_image_of_mem new.map hx, heq.symm ▸ hxl⟩, heq.symm ▸ hxy⟩
  refine ⟨H, hH, ajv, _hzero, _hfaces, _hposition,
    brX, aFk, eCJ, gTC, hKN, fuL, fn6, _hqnew, _hqin,
    bcq, _hnewlinks, G, new, hG, apS, aoQ, _hformula,
    anQ, _hGprotected, bU0, bpx, bEa, _hGPL, b3n,
    lW, iQD, _hrimpoint, eCG, ?_, relation⟩
  intro v hv hvJ aom W hW hvW
  have hvK : v ∈ K.vertices := brl hv
  have fuI : v ∈ P₀.space := aw5.subset (K₀.vertices_subset_space hv)
  have hfix : H.map 1 v = v := H.a4Q 1 v fuI
  have hvN : v ∈ aFk.vertices := fn6 hv
  have hvA : v ∈ brX.vertices := hKN hvN
  have mO3 : (aFk.link v).space = H.map 1 '' (K.link v).space := by
    simpa only [hfix] using (bcq v hvK).1
  obtain ⟨n, gTD, mO4, mO5, mO6⟩ := abz v hvK hvJ
  obtain ⟨aUI, hpos, hneg⟩ := c2M v hv hvJ aom
  let E : V3 ≃ᴬ[ℝ] C3 :=
    c.toLinearEquiv.toAffineEquiv.toContinuousAffineEquiv.trans
      (ContinuousAffineEquiv.constVAdd ℝ C3 (-c v))
  have hEv : E v = 0 := by change -c v + c v = 0; exact neg_add_cancel _
  have aRv (x : V3) : (E x).2 = (c x).2 := by
    change -(c v).2 + (c x).2 = (c x).2
    rw [aom, neg_zero, zero_add]
  let A : V3 →ᵃ[ℝ] ℝ := ((LinearMap.snd ℝ (ℝ × ℝ) ℝ).comp c.toLinearMap).toAffineMap
  let B : C3 →ᵃ[ℝ] ℝ := (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap
  let f₁ : V3 → C3 := E ∘ H.map 1
  have hf₁ : (K.link v).n9 f₁ := by
    intro face n8
    obtain ⟨a, ha⟩ := hH face (hKR n8.1)
    exact ⟨E.toContinuousAffineMap.comp a, fun x hx => congrArg E (ha hx)⟩
  have hfi : Function.Injective f₁ := E.injective.comp (H.map 1).injective
  have mo (x : V3) (hx : x ∈ (K.link v).vertices) (hp : 0 < A x) :
      0 < B (f₁ x) := by
    change 0 < (E (H.map 1 x)).2
    rw [aRv]
    exact ((ajv x (hKR hx.1) hp.ne' 1).1).mpr hp
  have abH (x : V3) (hx : x ∈ (K.link v).vertices) (hn : A x < 0) :
      B (f₁ x) < 0 := by
    change (E (H.map 1 x)).2 < 0
    rw [aRv]
    exact ((ajv x (hKR hx.1) hn.ne 1).2).mpr hn
  obtain ⟨m, bi7, a₀, b₀, hPi, hP, aZv, hab₀, a35, _, _, _⟩ :=
    q0H (K.link v) (bGT hK v)
      gTD mO5 mO4 mO6 hf₁ hfi.injOn A B mo abH aUI hneg hpos
  have iQS (A : V3 →ᵃ[ℝ] ℝ) (B : C3 →ᵃ[ℝ] ℝ)
      (hsign : ∀ x ∈ (K.link v).vertices, 0 < A x → 0 < B (f₁ x))
      (hpoint : ∃ x ∈ (K.link v).space, 0 < A x) :
      ∃ y ∈ bi7.boundary ℝ, 0 < B y := by
    obtain ⟨x, hx, hxpos⟩ := hpoint
    obtain ⟨face, n8, aGG⟩ := mem_space_iff.mp hx
    have hex : ∃ u ∈ face, 0 < A u := by
      by_contra h
      push Not at h
      have hbound : convexHull ℝ (face : Set V3) ⊆ {z | A z ≤ 0} :=
        convexHull_min h ((convex_Iic (0 : ℝ)).affine_preimage A)
      exact hxpos.not_ge (hbound aGG)
    obtain ⟨u, hu, hupos⟩ := hex
    have huK := (K.link v).ala n8 hu
    refine ⟨f₁ u, aZv.symm.subset ?_, hsign u huK hupos⟩
    exact mem_image_of_mem f₁ ((K.link v).vertices_subset_space huK)
  have hPpos : ∃ x ∈ bi7.boundary ℝ, x.2 > 0 := iQS A B mo hpos
  have mO7 : ∃ x ∈ bi7.boundary ℝ, x.2 < 0 := by
    have bW3 : ∃ x ∈ (K.link v).space, A x < 0 := hneg
    obtain ⟨x, hx, hxn⟩ := iQS (-A) (-B)
      (fun x hx hp => neg_pos.mpr (abH x hx (neg_pos.mp hp)))
      (by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using bW3)
    refine ⟨x, hx, ?_⟩
    change 0 < -x.2 at hxn
    exact neg_pos.mp hxn
  have hEA := brX.wY E.toContinuousAffineMap
  have hEN := aFk.wY E.toContinuousAffineMap
  let Ambient := hEA.afc E.injective.injOn
  let Branch := hEN.afc E.injective.injOn
  have iQT : Ambient.faces.Finite := hEA.apx E.injective.injOn eCJ
  have mO8 : Branch.faces.Finite := hEN.apx E.injective.injOn f8g
  have mO9 : Ambient.space = E '' brX.space := hEA.akX _
  have mPa : Branch.space = E '' aFk.space := hEN.akX _
  have hBA : Branch ≤ Ambient := by
    have mPb : Branch.faces = (fun face => face.image E) '' aFk.faces :=
      hEN.aq0 E.injective.injOn
    have mPc : Ambient.faces = (fun face => face.image E) '' brX.faces :=
      hEA.aq0 E.injective.injOn
    intro face n8
    change face ∈ Branch.faces at n8
    change face ∈ Ambient.faces
    rw [mPb] at n8
    rw [mPc]
    obtain ⟨u, hu, rfl⟩ := n8
    exact ⟨u, hKN hu, rfl⟩
  have f8h : (0 : C3) ∈ Ambient.vertices := by
    have heq : Ambient.vertices = E '' brX.vertices :=
      hEA.aTS E.injective.injOn
    exact heq.symm.subset ⟨v, hvA, hEv⟩
  have bx7 : (0 : C3) ∈ Branch.vertices := by
    have heq : Branch.vertices = E '' aFk.vertices :=
      hEN.aTS E.injective.injOn
    exact heq.symm.subset ⟨v, hvN, hEv⟩
  have hintA : (0 : C3) ∈ interior Ambient.space := by
    rw [mO9, gTC]
    change (0 : C3) ∈ interior (E.toHomeomorph '' J.space)
    rw [← E.toHomeomorph.image_interior]
    exact ⟨v, hvJ, hEv⟩
  have ccS : bi7.boundary ℝ = (Branch.link 0).space := by
    have h := hEN.blI E.injective.injOn hvN
    change (Branch.link (E v)).space = E '' (aFk.link v).space at h
    rw [hEv, mO3, image_image] at h
    exact aZv.trans h.symm
  have mPd : bi7.boundary ℝ ⊆ (Ambient.link 0).space := by
    rw [ccS]
    apply zV
    intro face n8
    exact ⟨hBA n8.1, n8.2.1, hBA n8.2.2⟩
  obtain ⟨C, g, h, boundary, _hC, _hcv, _hC0, hh, _hboundary,
    hhg, aLD, _hbase, _hray, _hrim, hflat, _hside, hcone⟩ :=
    mHJ Ambient iQT f8h hintA bi7 hP hPi
      mPd hab₀ a35 mO7 hPpos
  obtain ⟨χ, iQU, _hχtarget, hχ, _hχinv, _hχfinite, _hχifinite, iQV, _hχival⟩ :=
    hh.ftn rfl
  have dXS : (0 : C3) ∈ interior (Ambient.jZ 0).space := by
    obtain ⟨d, hd, iJ⟩ := Ambient.b3e iQT f8h
    apply interior_maximal (fun x hx => iJ ⟨interior_subset hx.1, hx.2⟩)
      (isOpen_interior.inter isOpen_ball)
    exact ⟨hintA, mem_ball_self hd⟩
  have bsI : (0 : C3) ∈ χ.source := iQU.symm.subset dXS
  have fPT : χ 0 = 0 :=
    (iQV ⟨0, interior_subset dXS⟩).trans ((hhg _).trans aLD)
  obtain ⟨d, hd, iJ⟩ := Branch.b3e mO8 bx7
  have mPe : (Branch.jZ 0).space = convexJoin ℝ {0} (bi7.boundary ℝ) := by
    have hne : (Branch.link 0).space.Nonempty :=
      ⟨a₀, ccS.subset (a35.symm.subset (by simp)).1⟩
    rw [ccS, ← fsy Branch bx7]
    exact (Branch.link 0).coL
      (fun _ hs => cLt hs) Branch.ciF hne
  let V := interior J.space ∩ (Q.target ∩ Q.symm ⁻¹' W)
  have hV : IsOpen V := isOpen_interior.inter (Q.symm.isOpen_inter_preimage hW)
  have hvV : v ∈ V := ⟨hvJ, hJQ (interior_subset hvJ), hvW⟩
  let O := ball (0 : C3) d ∩ E '' V
  have hO : IsOpen O := isOpen_ball.inter (E.toHomeomorph.isOpenMap _ hV)
  let a8y := E.toHomeomorph.toOpenPartialHomeomorph.trans (χ.restrOpen O hO)
  have mPf : v ∈ a8y.source := by
    refine ⟨mem_univ _, ?_, ?_, mem_image_of_mem E hvV⟩
    · change E v ∈ χ.source
      rw [hEv]
      exact bsI
    · change E v ∈ ball 0 d
      rw [hEv]
      exact mem_ball_self hd
  have mPg : k7 a8y a8y.source :=
    (hχ.comp (adV E.toContinuousAffineMap isOpen_univ)).mono
      a8y.open_source (fun _ hx => ⟨hx.1, hx.2.1⟩)
  have hlocal (x : V3) (hx : x ∈ a8y.source) :
      x ∈ V ∧ ((c x).2 = 0 ↔ (a8y x).1.1 = 0) ∧
        (x ∈ aFk.space ↔ (a8y x).2 = 0) := by
    have hxV : x ∈ V := by
      obtain ⟨y, hy, heq⟩ := hx.2.2.2
      exact E.injective heq ▸ hy
    have ciO : E x ∈ (Ambient.jZ 0).space :=
      interior_subset (iQU.subset hx.2.1)
    have hvalue : a8y x = h ⟨E x, ciO⟩ := iQV ⟨E x, ciO⟩
    have a5y : E x ∈ Branch.space ↔ x ∈ aFk.space := by
      rw [mPa]
      exact E.injective.mem_set_image
    have egr : E x ∈ Branch.space ↔ E x ∈ (Branch.jZ 0).space :=
      ⟨fun h => iJ ⟨h, hx.2.2.1⟩,
        fun h => zV
          (show Branch.jZ 0 ≤ Branch from fun _ hs => hs.1) h⟩
    refine ⟨hxV, ?_, ?_⟩
    · rw [← aRv, hvalue]
      exact hflat ⟨E x, ciO⟩
    · rw [← a5y, egr, mPe, hvalue]
      exact hcone ⟨E x, ciO⟩
  let coord := a8y.trans c.symm.toHomeomorph.toOpenPartialHomeomorph
  let T := Q.trans coord
  have hvT : Q.symm v ∈ T.source := by
    refine ⟨Q.map_target (hJQ (interior_subset hvJ)), ?_, mem_univ _⟩
    change Q (Q.symm v) ∈ a8y.source
    rw [Q.right_inv (hJQ (interior_subset hvJ))]
    exact mPf
  have hvalue (y : s.Carrier) : c (T y) = a8y (Q y) := c.apply_symm_apply _
  have aw1 (k : s.Index) : (s.charts k).symm.trans T ∈ jz V3 := by
    apply (amL _).mpr
    have hf := (adV
      c.symm.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp mPg
    exact (hf.comp (akn k).1).mono ((s.charts k).symm.trans T).open_source
      (fun z hz => ⟨⟨hz.1, hz.2.1⟩, hz.2.2.1, mem_univ _⟩)
  have hsource (y : s.Carrier) (hy : y ∈ T.source) :
      y ∈ W ∩ (Q.source ∩ interior (s.projection ⁻¹' R)) := by
    have hV := (hlocal (Q y) hy.2.1).1
    have hyW : y ∈ W := by
      have h := hV.2.2
      change Q.symm (Q y) ∈ W at h
      rwa [Q.left_inv hy.1] at h
    exact ⟨hyW, hy.1, (hQU hy.1).2⟩
  refine ⟨T, hvT, ?_, hsource, aw1, ?_, ?_, ?_⟩
  · change c.symm (χ (E (Q (Q.symm v)))) = 0
    rw [Q.right_inv (hJQ (interior_subset hvJ)), hEv, fPT, map_zero]
  · ext x
    constructor
    · intro hx
      rcases w.aS1.subset (hQw (hsource _ hx).2.1) with hl | hr
      · exact Or.inl ⟨hl, hx⟩
      · exact Or.inr ⟨hr, hx⟩
    · exact fun hx => hx.elim And.right And.right
  · intro y hy
    rw [hleft y hy.1, hvalue]
    exact (hlocal (Q y) hy.2.1).2.1
  · intro y hy
    have hyJ := interior_subset (hlocal (Q y) hy.2.1).1.1
    have hright : y ∈ p '' (new.map '' D ∩ w.right.source) ↔ Q y ∈ aFk.space := by
      rw [fuL, ← eCG]
      constructor
      · rintro ⟨x, ⟨hxD, hxw⟩, hxy⟩
        refine ⟨⟨x, ⟨hxD, hxw, ?_⟩, ?_⟩, hyJ⟩
        · change w.right x ∈ Q.source
          rw [congrFun w.arF x]
          change p x ∈ Q.source
          rw [hxy]
          exact hy.1
        · change Q (w.right x) = Q y
          rw [congrFun w.arF x]
          exact congrArg Q hxy
      · rintro ⟨⟨x, ⟨hxD, hxT⟩, hxy⟩, _⟩
        refine ⟨x, ⟨hxD, hxT.1⟩, ?_⟩
        have hxQ : w.right x ∈ Q.source := hxT.2
        rw [congrFun w.arF x] at hxQ
        apply Q.injOn hxQ hy.1
        change Q (w.right x) = Q y at hxy
        rw [congrFun w.arF x] at hxy
        exact hxy
    rw [hright, hvalue]
    exact (hlocal (Q y) hy.2.1).2.2
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
variable {M ι α : Type*} [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t} {R wS : Set M}
  {base : wS} {aEH : Subgroup (Qi wS base)}
  {old : aSq t R wS base aEH}
theorem bny.aa1K
    (data : bny step old)
    (F : α → I → t.Carrier ≃ₜ t.Carrier) (V : α → Set s.Carrier)
    (hfix : ∀ k u, EqOn (F k u) id ((step.projection ∘ step.inclusion) ⁻¹' V k)ᶜ)
    (hdis : Pairwise (fun k j ↦ Disjoint (V k) (V j)))
    (Small : α → Set t.Carrier) (biS : ∀ k, Qd (Small k))
    (hSV : ∀ k, Small k ⊆ (step.projection ∘ step.inclusion) ⁻¹' V k)
    (aj9 : ∀ k u, EqOn (F k u) id (data.initial.map '' D2 \ Small k))
    (l : List α) (hl : l.Nodup)
    (hcover : ∀ z ∈ data.exceptional,
      step.projection (step.inclusion (data.initial.map z.1)) ∈
        ⋃ k ∈ l, (step.projection ∘ step.inclusion) '' Small k)
    (cvy : ∀ k ∈ l, ∀ a b : D2, a ≠ b →
      step.projection (step.inclusion (F k 1 (data.initial.map a))) =
        step.projection (step.inclusion (F k 1 (data.initial.map b))) →
      step.projection (step.inclusion (F k 1 (data.initial.map a))) ∈
        (step.projection ∘ step.inclusion) '' (Small k ∪ F k 1 '' Small k) →
      ∃ B : dYH s.charts (step.projection ∘ step.inclusion)
        (F k 1 ∘ data.initial.map) (s.projection ⁻¹' R) a b,
        B.chart.source ⊆ V k)
    (a b : D2) (hab : a ≠ b)
    (hpair : step.projection (step.inclusion (a7j F l 1 (data.initial.map a))) =
      step.projection (step.inclusion (a7j F l 1 (data.initial.map b)))) :
    Nonempty (dYH s.charts (step.projection ∘ step.inclusion)
      (a7j F l 1 ∘ data.initial.map) (s.projection ⁻¹' R) a b) := by
  classical
  let p := step.projection ∘ step.inclusion
  let H := a7j F l 1
  let Changed := ⋃ k ∈ l, p '' (Small k ∪ F k 1 '' Small k)
  have himage (G : t.Carrier ≃ₜ t.Carrier) :
      (G ∘ data.initial.map) '' D2 = G '' (data.initial.map '' D2) :=
    (image_image G data.initial.map D2).symm
  change p (H (data.initial.map a)) = p (H (data.initial.map b)) at hpair
  have hPV (k : α) : p '' (Small k ∪ F k 1 '' Small k) ⊆ V k := by
    rintro y ⟨x, hx | ⟨z, hz, rfl⟩, rfl⟩
    · exact hSV k hx
    · exact gTK (F k 1) (hfix k 1) (hSV k hz)
  by_cases hy : p (H (data.initial.map a)) ∈ Changed
  · obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.mp hy
    have hyV := hPV k hyk
    have hval (x : t.Carrier) (hx : p (F k 1 x) ∈ V k ∨ p (H x) ∈ V k) :
        H x = F k 1 x :=
      mPu p F V hfix hdis l hl 1 hk hx
    have ha := hval (data.initial.map a) (Or.inr hyV)
    have hb := hval (data.initial.map b) (Or.inr (hpair ▸ hyV))
    have iQ2 : p (F k 1 (data.initial.map a)) = p (F k 1 (data.initial.map b)) := by
      simpa only [ha, hb] using hpair
    obtain ⟨B, hBV⟩ := cvy k hk a b hab iQ2 (ha ▸ hyk)
    refine ⟨B.transport ha hb ?_⟩
    intro A z hz
    change z ∈ p '' ((H ∘ data.initial.map) '' D2 ∩ A) ↔
      z ∈ p '' ((F k 1 ∘ data.initial.map) '' D2 ∩ A)
    rw [himage H, himage (F k 1)]
    exact mPv p F V hfix hdis l hl 1 hk
      (data.initial.map '' D2) A (hBV hz)
  · have hclosed : IsClosed Changed := mPw p
      (step.projection.continuous.comp step.inclusion.continuous) F Small biS l 1
    have hval (x : V2) (hx : x ∈ D2)
        (hz : p (data.initial.map x) ∉ Changed ∨ p (H (data.initial.map x)) ∉ Changed) :
        H (data.initial.map x) = data.initial.map x :=
      mPx p F V hfix hdis
        (data.initial.map '' D2) Small hSV aj9 l hl 1
        (mem_image_of_mem data.initial.map hx) hz
    have ha := hval a a.property (Or.inr hy)
    have hb := hval b b.property (Or.inr (hpair ▸ hy))
    have ea2 : p (data.initial.map a) = p (data.initial.map b) := by
      simpa only [ha, hb] using hpair
    have bjy : p (data.initial.map a) ∉ Changed := ha ▸ hy
    have hex : ((a : V2), (b : V2)) ∉ data.exceptional := by
      intro he
      obtain ⟨k, hk, x, hx, hval⟩ := mem_iUnion₂.mp (hcover _ he)
      exact bjy (mem_iUnion₂.mpr ⟨k, hk, x, Or.inl hx, hval⟩)
    obtain ⟨B, hB⟩ := data.aa1y a b hab ea2 hex
      Changedᶜ hclosed.isOpen_compl bjy
    refine ⟨B.transport ha hb ?_⟩
    intro A z hz
    have hzC := hB hz
    change z ∉ ⋃ k ∈ l, p '' (Small k ∪ F k 1 '' Small k) at hzC
    have heq := mPy p F V hfix hdis
      (data.initial.map '' D2) Small hSV aj9 l hl 1 A
    have hm := congrArg (fun Z : Set s.Carrier ↦ z ∈ Z) heq
    change z ∈ p '' ((H ∘ data.initial.map) '' D2 ∩ A) ↔
      z ∈ p '' (data.initial.map '' D2 ∩ A)
    rw [himage H]
    exact Eq.to_iff (by simpa only [mem_sdiff, hzC, not_false_eq_true, and_true] using hm)
theorem bny.aa1v
    (data : bny step old)
    (F : α → I → t.Carrier ≃ₜ t.Carrier)
    (hF : ∀ k, Qg (fun z : I × t.Carrier ↦ F k z.1 z.2))
    (hzero : ∀ k x, F k 0 x = x)
    (hPL : ∀ k i j, (t.charts i).symm.trans
      ((F k 1).toOpenPartialHomeomorph.trans (t.charts j)) ∈ jz V3)
    (wD : ∀ k u, (F k u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R)
    (hmark : ∀ k u, (F k u) ⁻¹' (t.projection ⁻¹' wS) = t.projection ⁻¹' wS)
    (V : α → Set s.Carrier)
    (hfix : ∀ k u, EqOn (F k u) id ((step.projection ∘ step.inclusion) ⁻¹' V k)ᶜ)
    (hdis : Pairwise (fun k j ↦ Disjoint (V k) (V j)))
    (Small : α → Set t.Carrier) (biS : ∀ k, Qd (Small k))
    (hSV : ∀ k, Small k ⊆ (step.projection ∘ step.inclusion) ⁻¹' V k)
    (aj9 : ∀ k u, EqOn (F k u) id (data.initial.map '' D2 \ Small k))
    (l : List α) (hl : l.Nodup)
    (hcover : ∀ z ∈ data.exceptional,
      step.projection (step.inclusion (data.initial.map z.1)) ∈
        ⋃ k ∈ l, (step.projection ∘ step.inclusion) '' Small k)
    (cvy : ∀ k ∈ l, ∀ a b : D2, a ≠ b →
      step.projection (step.inclusion (F k 1 (data.initial.map a))) =
        step.projection (step.inclusion (F k 1 (data.initial.map b))) →
      step.projection (step.inclusion (F k 1 (data.initial.map a))) ∈
        (step.projection ∘ step.inclusion) '' (Small k ∪ F k 1 '' Small k) →
      ∃ B : dYH s.charts (step.projection ∘ step.inclusion)
        (F k 1 ∘ data.initial.map) (s.projection ⁻¹' R) a b,
        B.chart.source ⊆ V k) :
    ∃ (new : aSq t R wS base aEH)
      (eta : data.initial.rim.Homotopy new.rim),
      new.map = a7j F l 1 ∘ data.initial.map ∧
      (∀ u x, (eta (u, x) : M) =
        t.projection (a7j F l u (data.initial.map x))) ∧
      new.aFh = data.initial.aFh.trans (eta.evalAt ajf) ∧
      ∀ a b : D2, a ≠ b →
        step.projection (step.inclusion (new.map a)) =
          step.projection (step.inclusion (new.map b)) →
        Nonempty (dYH s.charts (step.projection ∘ step.inclusion)
          new.map (s.projection ⁻¹' R) a b) := by
  obtain ⟨new, eta, hmap, ae5, hbase⟩ :=
    data.initial.aa1l F hF hzero hPL wD hmark l
  refine ⟨new, eta, hmap, ae5, hbase, ?_⟩
  intro a b hab hpair
  rw [hmap] at hpair ⊢
  exact data.aa1K F V hfix hdis Small biS hSV
    aj9 l hl hcover cvy a b hab hpair
end Geometry.aaU
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaK0
    {E ι κ : Type*} [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    [Finite κ] {W R Z : Set E} (e : ι → Qa W V3)
    (he : j3 e ((Subtype.val : W → E) ⁻¹' R))
    (hR : Qd ((Subtype.val : W → E) ⁻¹' R))
    (cW : frontier ((Subtype.val : W → E) ⁻¹' R) = (Subtype.val : W → E) ⁻¹' Z)
    (hrep : ∀ i, ∃ (A : Set E) (g : E → V3), fF g A ∧
      ∀ x ∈ (e i).source, (x : E) ∈ A ∧ e i x = g x)
    (D B : κ → Set E) (hD : ∀ j, c8 V3 (D j) (B j))
    (hDW : ∀ j, D j ⊆ W) (hDR : ∀ j, D j ⊆ R)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (hDZ : Disjoint (⋃ j,D j) Z) :
    (∀ j, Nonempty (adW e ((Subtype.val : W → E) ⁻¹' D j)
      ((Subtype.val : W → E) ⁻¹' B j))) ∧
    (∀ j, (Subtype.val : W → E) ⁻¹' D j ⊆ interior ((Subtype.val : W → E) ⁻¹' R)) ∧
    ∀ (S : Set W), oG e S → ∃ (F : W ≃ₜ W) (C : Set W),
      Qd C ∧ C ⊆ interior ((Subtype.val : W → E) ⁻¹' R) ∧ EqOn F id Cᶜ ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      Nonempty (oG e (F '' S)) ∧
      Disjoint (F '' S) ((Subtype.val : W → E) ⁻¹' ⋃ j,D j) := by
  classical
  have ahJ (j : κ) := mKV e he.cover hrep (hD j) (hDW j)
  have lU (j : κ) :
      (Subtype.val : W → E) ⁻¹' D j ⊆ interior ((Subtype.val : W → E) ⁻¹' R) := by
    intro x hx
    by_contra hn
    have hxR : x ∈ (Subtype.val : W → E) ⁻¹' R := hDR j hx
    have ag8 : x ∈ frontier ((Subtype.val : W → E) ⁻¹' R) := ⟨subset_closure hxR,hn⟩
    rw [cW] at ag8
    exact disjoint_left.mp hDZ (mem_iUnion.mpr ⟨j,hx⟩) ag8
  refine ⟨ahJ,lU,?_⟩
  intro S s
  obtain ⟨F,C,hC,hCR,hfix,hPL,hinv,sF,aSe⟩ :=
    s.aaK1
      (fun j => (Subtype.val : W → E) ⁻¹' D j)
      (fun j => (Subtype.val : W → E) ⁻¹' B j)
      (fun j => Classical.choice (ahJ j))
      (fun i j hij => (hdis hij).preimage Subtype.val) hR he lU isOpen_interior lU
  refine ⟨F,C,hC,hCR.trans inter_subset_left,hfix,hPL,hinv,sF,?_⟩
  simpa only [preimage_iUnion] using aSe
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
private theorem aaKE
    {E F α : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qc F] [Qe ℝ F]
    [FiniteDimensional ℝ F] {W : Set F}
    (atlas : α → Qa W V3)
    (hcover : ∀ x, ∃ i, x ∈ (atlas i).source)
    (hrep : ∀ i, ∃ (B : Set F) (g : F → V3), fF g B ∧
      ∀ x ∈ (atlas i).source, (x : F) ∈ B ∧ atlas i x = g x)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (f : E → W) (g : E → F) (hg : fF g K.space)
    (hval : ∀ x ∈ K.space, (f x : F) = g x) :
    e5 atlas f K.space := by
  have hfc : Qg (fun x : K.space => f x) := by
    apply continuous_induced_rng.mpr
    convert hg.continuousOn.domRestrict using 1
    funext x
    exact hval x x.property
  refine ⟨continuousOn_iff_continuous_domRestrict.mpr hfc, ?_⟩
  intro x
  obtain ⟨i, hi⟩ := hcover (f x)
  obtain ⟨J, V, hJ, hJK, hV, hxV, hVJ, hJO⟩ :=
    K.a7f hK x
      ((atlas i).open_source.preimage hfc) hi
  have hmap : MapsTo f J.space (atlas i).source :=
    fun y hy => hJO (show (⟨y, hJK hy⟩ : K.space) ∈ Subtype.val ⁻¹' J.space from hy)
  obtain ⟨B, q, hq, abR⟩ := hrep i
  refine ⟨i, J, V, hJ, hJK, hV, hxV, hVJ, hmap, ?_⟩
  have hgB : MapsTo g J.space B := by
    intro y hy
    rw [← hval y (hJK hy)]
    exact (abR (f y) (hmap hy)).1
  apply (hq.comp (hg.restrict J hJ hJK) hgB).congr
  intro y hy
  change q (g y) = atlas i (f y)
  rw [(abR (f y) (hmap hy)).2, hval y (hJK hy)]
theorem eBo.aaKF
    {X F ι α : Type*} [Qb X]
    [Qc F] [Qe ℝ F] [FiniteDimensional ℝ F]
    {e : ι → Qa X V3} {R S O : Set X} {B : Bool → Set X}
    (C : eBo e R S O B)
    (phi : X → F) (jw : Qg phi)
    (aDI : ∀ i, k7 (phi ∘ (e i).symm) (e i).target)
    (bfy : InjOn phi R) {D W A : Set F}
    (hRD : phi '' R ⊆ D) (hDW : D ⊆ W)
    (atlas : α → Qa W V3)
    (hcover : ∀ x, ∃ i, x ∈ (atlas i).source)
    (lV : ∀ i j, (atlas i).symm.trans (atlas j) ∈ jz V3)
    (hrep : ∀ i, ∃ (Q : Set F) (g : F → V3), fF g Q ∧
      ∀ x ∈ (atlas i).source, (x : F) ∈ Q ∧ atlas i x = g x)
    (side : Bool) (hA : c8 V3 A (phi '' B side))
    (hAD : A ⊆ D) (kS : A ∩ phi '' closure O = phi '' B side) :
    ∃ A' : Set W, A' ⊆ (Subtype.val : W → F) ⁻¹' D ∧
      Nonempty (adW atlas A' ((Subtype.val : W → F) ⁻¹' (phi '' S))) ∧
      (Subtype.val : W → F) ⁻¹' A ⊆ interior A' ∧
      A' ⊆ (Subtype.val : W → F) ⁻¹' (A ∪ phi '' closure O) := by
  classical
  let E := C.parameters → ℝ × V3
  let scale : E × ℝ →ᴬ[ℝ] E × ℝ :=
    (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap.prod
      (C.width • (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap)
  have jg (z : E × ℝ) : scale z = (z.1, C.width * z.2) := rfl
  let P : Set (E × ℝ) := C.complex.space ×ˢ Icc (-1 : ℝ) 1
  have ft5 : MapsTo scale P (C.complex.space ×ˢ Icc (-C.width) C.width) := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    change -C.width ≤ C.width * z.2 ∧ C.width * z.2 ≤ C.width
    constructor <;> nlinarith [hz.2.1, hz.2.2, C.anr]
  have mKU : C.complex.space ×ˢ Icc (-C.width) C.width ⊆ P := by
    intro z hz
    exact ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2, C.dXv]⟩
  have hcR (z : E × ℝ) (hz : z ∈ P) : C.map (scale z) ∈ R :=
    interior_subset (C.closedInterior (mem_image_of_mem C.map (ft5 hz)))
  obtain ⟨K, hK, hKP⟩ := C.complex.bJ0 C.finite
    (by norm_num : (-1 : ℝ) < 1)
  have z8 : e5 e (C.map ∘ scale) K.space :=
    C.pl.afH K hK
      ((K.wY scale).afb hK)
      (fun z hz => mKU (ft5 (hKP.subset hz)))
  let q : E × ℝ → F := phi ∘ C.map ∘ scale
  have hq : fF q K.space :=
    z8.aQN K hK aDI
  obtain ⟨p, hp, _⟩ := hA.sdiff_nonempty
  let v : E × ℝ → W := fun z => if hz : q z ∈ W then ⟨q z, hz⟩ else ⟨p, hDW (hAD hp)⟩
  have atL (z : E × ℝ) (hz : z ∈ P) : (v z : F) = q z := by
    have : q z ∈ W := hDW (hRD (mem_image_of_mem phi (hcR z hz)))
    simp only [v, dif_pos this]
  have hv : e5 atlas v P := by
    change e5 atlas v (C.complex.space ×ˢ Icc (-1 : ℝ) 1)
    rw [← hKP]
    exact aaKE atlas hcover hrep K hK
      v q hq (fun z hz => atL z (hKP.subset hz))
  have cLA : InjOn v P := by
    intro z hz w hw heq
    have hqeq := congrArg Subtype.val heq
    rw [atL z hz, atL w hw] at hqeq
    have hc := bfy (hcR z hz) (hcR w hw) hqeq
    have hs : scale z = scale w := congrArg Subtype.val
      (C.embedding.injective (a₁ := ⟨scale z, mKU (ft5 hz)⟩)
        (a₂ := ⟨scale w, mKU (ft5 hw)⟩) hc)
    have hfst := congrArg Prod.fst hs
    have hsnd := congrArg Prod.snd hs
    exact Prod.ext hfst (mul_left_cancel₀ C.anr.ne' hsnd)
  let : CompactSpace P := isCompact_iff_compactSpace.mp
    ((C.complex.adC C.finite).prod isCompact_Icc)
  let aaKG : P ≃ₜ v '' P := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn v P cLA) (hv.continuousOn.domRestrict.subtype_mk _)
  have iMj : Topology.IsEmbedding (fun z : P => v z) :=
    Topology.IsEmbedding.subtypeVal.comp aaKG.isEmbedding
  have hzero (x : C.complex.space) :
      (v ((x : E), 0) : F) = phi (C.parametrization x) := by
    rw [atL _ ⟨x.property, by norm_num⟩]
    change phi (C.map ((x : E), C.width * 0)) = _
    rw [mul_zero, C.center]
  have hSR : S ⊆ R := by
    intro x hx
    have hz := hcR (((C.parametrization.symm ⟨x, hx⟩ : C.complex.space) : E), 0)
      ⟨(C.parametrization.symm ⟨x, hx⟩).property, by norm_num⟩
    simpa only [jg, mul_zero, C.center, C.parametrization.apply_symm_apply] using hz
  let kfg : C.complex.space → ((Subtype.val : W → F) ⁻¹' (phi '' S)) :=
    fun x => ⟨v ((x : E), 0), by rw [mem_preimage, hzero]; exact mem_image_of_mem phi (C.parametrization x).property⟩
  have aaKH : Function.Bijective kfg := by
    constructor
    · intro x y hxy
      apply C.parametrization.injective
      apply Subtype.ext
      apply bfy (hSR (C.parametrization x).property) (hSR (C.parametrization y).property)
      have h := congrArg (fun z : ((Subtype.val : W → F) ⁻¹' (phi '' S)) =>
        ((z : W) : F)) hxy
      simpa only [kfg, hzero] using h
    · intro y
      obtain ⟨x, hx, heq⟩ := y.property
      refine ⟨C.parametrization.symm ⟨x, hx⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      change (v ((C.parametrization.symm ⟨x,hx⟩ : C.complex.space), 0) : F) = (y : W)
      rw [hzero, C.parametrization.apply_symm_apply]
      exact heq
  have aaKI : Qg kfg := by
    apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    convert jw.comp (continuous_subtype_val.comp C.parametrization.continuous) using 1
    funext x
    exact hzero x
  let : CompactSpace C.complex.space :=
    isCompact_iff_compactSpace.mp (C.complex.adC C.finite)
  let HB : C.complex.space ≃ₜ ((Subtype.val : W → F) ⁻¹' (phi '' S)) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective kfg aaKH) aaKI
  have l2e (x : C.complex.space) : v ((x : E), 0) = HB x := rfl
  have oW : v '' (C.complex.space ×ˢ {if side then (1 : ℝ) else -1}) =
      (Subtype.val : W → F) ⁻¹' (phi '' B side) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzp : z ∈ P := ⟨hz.1, by rw [hz.2]; cases side <;> norm_num⟩
      rw [mem_preimage, atL z hzp, C.iL7]
      refine mem_image_of_mem phi (mem_image_of_mem C.map ⟨hz.1, ?_⟩)
      change C.width * z.2 = if side then C.width else -C.width
      rw [hz.2]
      cases side <;> simp
    · rintro ⟨x, hx, heq⟩
      rw [C.iL7] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      let u : E × ℝ := (z.1, if side then 1 else -1)
      have hup : u ∈ P := ⟨hz.1, by cases side <;> norm_num [u]⟩
      refine ⟨u, ⟨hz.1, rfl⟩, Subtype.ext ?_⟩
      rw [atL u hup]
      change phi (C.map (scale u)) = y
      convert heq using 1
      congr 2
      refine Prod.ext ?_ ?_
      · rfl
      change C.width * (if side then 1 else -1) = z.2
      rw [hz.2]
      cases side <;> simp
  have hclosed (z : E × ℝ) (hz : z ∈ P) : (v z : F) ∈ phi '' closure O := by
    rw [atL z hz, C.mDk]
    exact mem_image_of_mem phi (mem_image_of_mem C.map (ft5 hz))
  have aaKJ : (Subtype.val : W → F) ⁻¹' A ⊆
      (Subtype.val : W → F) ⁻¹' D \ v '' (C.complex.space ×ˢ Ioo (-1 : ℝ) 1) := by
    intro y hy
    refine ⟨hAD hy, ?_⟩
    rintro ⟨z, hz, rfl⟩
    have hzp : z ∈ P := ⟨hz.1, ⟨hz.2.1.le, hz.2.2.le⟩⟩
    have hb := kS.subset ⟨hy, hclosed z hzp⟩
    have hb' : v z ∈ v '' (C.complex.space ×ˢ {if side then (1 : ℝ) else -1}) :=
      oW.symm.subset hb
    obtain ⟨w, hw, heq⟩ := hb'
    have hwp : w ∈ P := ⟨hw.1, by rw [hw.2]; cases side <;> norm_num⟩
    have hwz := cLA hwp hzp heq
    have ht : z.2 = if side then (1 : ℝ) else -1 := hwz ▸ hw.2
    cases side <;> simp_all only [Bool.false_eq_true, ↓reduceIte] <;> linarith [hz.2.1, hz.2.2]
  obtain ⟨ball⟩ := mKV atlas hcover hrep hA (hAD.trans hDW)
  have aaKK : adW atlas ((Subtype.val : W → F) ⁻¹' A)
      (v '' (C.complex.space ×ˢ {if side then (1 : ℝ) else -1})) := oW.symm ▸ ball
  obtain ⟨hnew, hinterior, aaKL⟩ := aaKK.qLN
    hcover lV C.complex C.finite HB v hv iMj l2e
    (by norm_num : (0 : ℝ) < 1) le_rfl side aaKJ
    (by
      rintro _ ⟨z, hz, rfl⟩
      change (v z : F) ∈ D
      rw [atL z hz]
      exact hRD (mem_image_of_mem phi (hcR z hz)))
  refine ⟨_, aaKL, hnew, hinterior, union_subset ?_ ?_⟩
  · exact fun _ hx => Or.inl hx
  · rintro _ ⟨z, hz, rfl⟩
    apply Or.inr
    apply hclosed
    refine ⟨hz.1, ?_⟩
    cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc] at hz ⊢ <;>
      constructor <;> linarith [hz.2.1, hz.2.2]
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem adW.cDU
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {D S : Set X}
    (b : adW e D S) (G : X ≃ₜ X)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (hG : ∀ i j, (e i).symm.trans (G.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3) :
    Nonempty (adW e (G '' D) (G '' S)) := by
  obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ :=
    (arl : c8 V3
      (closedBall (0 : V3) 1) (sphere (0 : V3) 1))
  have hf : e5 e b.map K.space := hKs.symm ▸ b.afd
  refine ⟨{
    aoY := image_mono b.aoY
    parametrization := b.parametrization.trans (G.image D)
    map := G ∘ b.map
    map_eq := ?_
    afd := ?_
    aBy := ?_ }⟩
  · intro x
    change G (b.map x) = G (b.parametrization x)
    rw [b.map_eq]
  · simpa only [hKs] using hf.cwp K hK G hcover hG
  · intro x
    change G (b.parametrization x) ∈ G '' S ↔ _
    rw [G.injective.mem_set_image]
    exact b.aBy x
theorem adW.mJ2
    {X α : Type*} [Qb X]
    {atlas : α → Qa X V3} {A D V S : Set X}
    (G : X ≃ₜ X) (b : adW atlas A (G '' S))
    (hAD : A ⊆ D) (hVD : V ⊆ D) (hfix : EqOn G id Vᶜ)
    (hcover : ∀ x, ∃ i, x ∈ (atlas i).source)
    (hG : ∀ i j, (atlas i).symm.trans (G.symm.toOpenPartialHomeomorph.trans (atlas j)) ∈
      jz V3) :
    ∃ A' : Set X, A' ⊆ D ∧ Nonempty (adW atlas A' S) := by
  have hball := b.cDU G.symm hcover hG
  rw [image_image] at hball
  have bkM : Nonempty (adW atlas (G.symm '' A) S) := by
    simpa only [Function.comp_def,G.symm_apply_apply,image_id'] using hball
  refine ⟨G.symm '' A,?_,bkM⟩
  rintro _ ⟨x,hx,rfl⟩
  by_contra hn
  have nT : G (G.symm x) = G.symm x := hfix (fun h => hn (hVD h))
  rw [G.apply_symm_apply] at nT
  exact hn (nT ▸ hAD hx)
theorem aaKY
    {E α : Type*}
    [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {A T W D : Set E} (hA : c8 V3 A T)
    (hAD : A ⊆ D) (hDW : D ⊆ W)
    (atlas : α → Qa W V3)
    (hcover : ∀ x, ∃ i, x ∈ (atlas i).source)
    (hrep : ∀ i, ∃ (B : Set E) (g : E → V3), fF g B ∧
      ∀ x ∈ (atlas i).source, (x : E) ∈ B ∧ atlas i x = g x)
    (G : W ≃ₜ W)
    (hG : ∀ i j, (atlas i).symm.trans (G.symm.toOpenPartialHomeomorph.trans (atlas j)) ∈
      jz V3)
    {V S : Set W} (hVD : V ⊆ (Subtype.val : W → E) ⁻¹' D)
    (hfix : EqOn G id Vᶜ)
    (himage : T = (Subtype.val : W → E) '' (G '' S)) :
    ∃ A' : Set W, A' ⊆ (Subtype.val : W → E) ⁻¹' D ∧
      Nonempty (adW atlas A' S) := by
  obtain ⟨b'⟩ := mKV atlas hcover hrep
    hA (hAD.trans hDW)
  have fq : (Subtype.val : W → E) ⁻¹' T = G '' S := by
    rw [himage,preimage_image_eq _ Subtype.val_injective]
  rw [fq] at b'
  exact b'.mJ2 G (preimage_mono hAD) hVD hfix hcover hG
theorem aaKZ
    {X E ι α : Type*} [Qb X]
    [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {Q A T : Set X}
    (b : adW e A T) (hAQ : A ⊆ Q) (F : X → E)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hFi : InjOn F Q) {W D : Set E} (hQD : F '' Q ⊆ D) (hDW : D ⊆ W)
    (atlas : α → Qa W V3)
    (hcover : ∀ x, ∃ i, x ∈ (atlas i).source)
    (hrep : ∀ i, ∃ (B : Set E) (g : E → V3), fF g B ∧
      ∀ x ∈ (atlas i).source, (x : E) ∈ B ∧ atlas i x = g x)
    (G : W ≃ₜ W)
    (hG : ∀ i j, (atlas i).symm.trans (G.symm.toOpenPartialHomeomorph.trans (atlas j)) ∈
      jz V3)
    {V S : Set W} (hVD : V ⊆ (Subtype.val : W → E) ⁻¹' D)
    (hfix : EqOn G id Vᶜ)
    (himage : F '' T = (Subtype.val : W → E) '' (G '' S)) :
    ∃ A' : Set W, A' ⊆ (Subtype.val : W → E) ⁻¹' D ∧
      Nonempty (adW atlas A' S) := by
  exact aaKY (b.e0b hAQ F hF hFi)
    ((image_mono hAQ).trans hQD) hDW atlas hcover hrep G hG hVD hfix himage
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => (P2 × ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem aapU
    (t a : Finset V3) (ht : AffineIndependent ℝ ((↑) : t → V3))
    (ht3 : t.card = 3) (hat : a ⊆ t) (ha2 : a.card = 2)
    {d : Set V3}
    (kS : d ∩ intrinsicFrontier ℝ (convexHull ℝ (t : Set V3)) ⊆
      intrinsicInterior ℝ (convexHull ℝ (a : Set V3))) :
    ∃ U : Set V3, IsOpen U ∧ d ⊆ U ∧
      ∀ x ∈ U, x ∈ intrinsicFrontier ℝ (convexHull ℝ (t : Set V3)) ↔
        x ∈ convexHull ℝ (a : Set V3) := by
  classical
  let bad := t.powerset.filter (fun b => b.card = 2 ∧ b ≠ a)
  let D := ⋃ b ∈ bad, convexHull ℝ (b : Set V3)
  have hD : IsClosed D := bad.finite_toSet.isClosed_biUnion
    (fun b _ => (b.finite_toSet.isCompact_convexHull ℝ).isClosed)
  have kZ {b : Finset V3} (hbt : b ⊆ t) (hb2 : b.card = 2) : b ⊂ t :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hbt, fun he => by
      have := congrArg Finset.card he
      omega⟩
  have hdD : Disjoint d D := by
    apply disjoint_left.mpr
    intro x hxd hxD
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hxD
    obtain ⟨hbt, hb2, hba⟩ : b ⊆ t ∧ b.card = 2 ∧ b ≠ a := by
      simpa [bad] using hb
    have hxa := kS ⟨hxd, ht.bGV (kZ hbt hb2) hxb⟩
    have hab : a ⊆ b := by
      by_contra hab
      have a3J : a ∩ b ⊂ a := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_left, fun he => hab (he ▸ Finset.inter_subset_right)⟩
      have hxab : x ∈ convexHull ℝ ((a ∩ b : Finset V3) : Set V3) := by
        rw [Finset.coe_inter, ht.convexHull_inter hat hbt]
        exact ⟨intrinsicInterior_subset hxa, hxb⟩
      have hf := (ht.mono (show (a : Set V3) ⊆ (t : Set V3) from hat)).bGV
        a3J hxab
      rw [← intrinsicClosure_sdiff_intrinsicInterior] at hf
      exact hf.2 hxa
    exact hba (Finset.eq_of_subset_of_card_le hab (by omega)).symm
  refine ⟨Dᶜ, hD.isOpen_compl, fun x hx hxD => disjoint_left.mp hdD hx hxD, ?_⟩
  intro x hx
  constructor
  · intro hf
    obtain ⟨v, hvt, hxv⟩ :=
      (ht.bYE (by apply Finset.card_pos.mp; omega) x).mp hf
    have bgi : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvt, ht3]
    by_cases he : t.erase v = a
    · simpa only [he] using hxv
    · have aapV : t.erase v ∈ bad := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.erase_subset _ _), bgi, he⟩
      exact (hx (mem_iUnion₂.mpr ⟨t.erase v, aapV, hxv⟩)).elim
  · exact fun hxa => ht.bGV (kZ hat ha2) hxa
section Tube
variable (t : Finset V3) (ht : AffineIndependent ℝ ((↑) : t → V3))
  (ht3 : t.card = 3) {T R : Set V3}
  (iG : ↥(dO.oN ×ˢ I) ≃ₜ T)
  (E : Fin 2 → Qa V3 V3)
  (hE : ∀ i, E i ∈ jz V3)
  (adp : ∀ i y, y ∈ (E i).source →
    (y ∈ convexHull ℝ (t : Set V3) ↔ E i y 0 = 0 ∧ 0 ≤ E i y 2))
  (V : Fin 2 → Set V3) (hVE : ∀ i, V i ⊆ (E i).source)
  (hcover : T ⊆ (⋃ i, V i) ∪ interior R)
  (hfr : ∀ i y, y ∈ V i → (y ∈ frontier R ↔ E i y 2 = 0))
  (cW : ∀ z : ↥(dO.oN ×ˢ I),
    (iG z : V3) ∈ frontier R ↔ (z : P3).2 = 0 ∨ (z : P3).2 = 1)
include ht ht3 hE adp hVE hcover hfr cW
theorem aapX
    (z : ↥(dO.oN ×ˢ I))
    (hz : (z : P3).2 = 0 ∨ (z : P3).2 = 1)
    (hzt : (iG z : V3) ∈ convexHull ℝ (t : Set V3)) :
    (iG z : V3) ∈ intrinsicFrontier ℝ (convexHull ℝ (t : Set V3)) := by
  have f5S := (cW z).mpr hz
  obtain hcap | hin := hcover (iG z).property
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hcap
    apply ((E i).aapY (hE i) t ht ht3
      (adp i) (hVE i hi)).mpr
    exact ⟨((adp i _ (hVE i hi)).mp hzt).1, (hfr i _ hi).mp f5S⟩
  · exact (disjoint_left.mp disjoint_interior_frontier hin f5S).elim
end Tube
end PoincareMT.aY
end
section
open Set Metric Geometry aoI
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-(1/2 : ℝ)) (1/2)
theorem aaYl
    {X ι E : Type*} [Qb X] [T2Space X]
    [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {R N V : Set X} {j : V2 → X}
    (P : uY e R j) (hN : Qd N) (he : j3 e N)
    (hPN : MapsTo P.map (Disk ×ˢ Icc (-1 : ℝ) 1) N) (hVN : V ⊆ N)
    {Z : Set E} (f : E → X) (hf : e5 e f Z) (hfi : InjOn f Z)
    (C q : Bool → Set E)
    (hC : ∀ s, c8 P2 (C s) (q s)) (hCZ : ∀ s, C s ⊆ Z)
    (b : adW e V
      ((P.map '' (Rim ×ˢ J)) ∪ ((f '' C false) ∪ (f '' C true))))
    (lW : ∀ s, f '' q s =
      P.map '' (Rim ×ˢ {if s then (1/2 : ℝ) else -(1/2)}))
    (nZ : ∀ s, (f '' C s) ∩ (P.map '' (Rim ×ˢ J)) =
      P.map '' (Rim ×ˢ {if s then (1/2 : ℝ) else -(1/2)}))
    (hdis : Disjoint (f '' C true) (f '' C false))
    (kS : V ∩ P.wR = P.map '' (Rim ×ˢ J)) :
    ∃ (H : (V ∪ P.wR : Set X) ≃ₜ
        (frontier (aqr 1) ×ˢ I : Set (P3 × ℝ)))
      (σ : P3 × ℝ → X),
      e5 e σ (frontier (aqr 1) ×ˢ I) ∧
      (∀ z : (frontier (aqr 1) ×ˢ I : Set (P3 × ℝ)), σ z = (H.symm z : X)) ∧
      ∀ s (x : (V ∪ P.wR : Set X)),
        (x : X) ∈ (f '' C s) ∪
          (P.map '' (Disk ×ˢ {if s then (1/2 : ℝ) else -(1/2)})) ↔
          (H x : P3 × ℝ).2 = if s then (1 : ℝ) else 0 := by
  classical
  let : LocallyCompactSpace X := he.locallyCompactSpace
  obtain ⟨T,F,K,L,G,hFc,hF,hK,_,_,hKs,_,hGF,_,r8⟩ :=
    OpenPartialHomeomorph.dXB
      e he.compatible he.cover hN he.halfspace
  have hFi : InjOn F N := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (G.injective (Subtype.ext
      ((hGF ⟨x,hx⟩).trans (hxy.trans (hGF ⟨y,hy⟩).symm))))
  let rE := P.map '' (Rim ×ˢ J)
  let cap : Bool → Set X := fun s => P.map '' (Disk ×ˢ {if s then (1/2 : ℝ) else -(1/2)})
  let rim : Bool → Set X := fun s => P.map '' (Rim ×ˢ {if s then (1/2 : ℝ) else -(1/2)})
  have dqX (s : Bool) : f '' C s ⊆ V := by
    apply subset_trans _ b.aoY
    cases s
    · exact subset_union_left.trans subset_union_right
    · exact subset_union_right.trans subset_union_right
  have eCA : P.wR ⊆ N := by
    rintro _ ⟨z,hz,rfl⟩
    exact hPN ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
  have qZ1 : rE ⊆ P.wR :=
    image_mono (prod_mono sphere_subset_closedBall subset_rfl)
  have coM (s : Bool) : cap s ⊆ P.wR := by
    apply image_mono
    intro z hz
    refine ⟨hz.1,?_⟩
    have ht : z.2 = if s then (1/2 : ℝ) else -(1/2) := hz.2
    rw [ht]
    cases s <;> norm_num
  have mNO (s : Bool) : cap s ∩ rE = rim s := by
    ext x
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,⟨w,hw,hwz⟩⟩
      have hzJ := coM s ⟨z,hz,rfl⟩
      have aP5 : z ∈ Disk ×ˢ Icc (-1 : ℝ) 1 := by
        refine ⟨hz.1,?_⟩
        have ht : z.2 = if s then (1/2 : ℝ) else -(1/2) := hz.2
        rw [ht]
        cases s <;> norm_num
      have bYA : w ∈ Disk ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨sphere_subset_closedBall hw.1,by linarith [hw.2.1],by linarith [hw.2.2]⟩
      have e0q := P.injective bYA aP5 hwz
      exact ⟨z,⟨(congrArg Prod.fst e0q) ▸ hw.1,hz.2⟩,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      refine ⟨⟨z,⟨sphere_subset_closedBall hz.1,hz.2⟩,rfl⟩,⟨z,⟨hz.1,?_⟩,rfl⟩⟩
      have ht : z.2 = if s then (1/2 : ℝ) else -(1/2) := hz.2
      rw [ht]
      cases s <;> norm_num
  have mNP : Disjoint (cap true) (cap false) := by
    apply disjoint_left.mpr
    rintro x ⟨z,hz,hzx⟩ ⟨w,hw,hwx⟩
    have hzt : z.2 = (1/2 : ℝ) := hz.2
    have hwt : w.2 = -(1/2 : ℝ) := hw.2
    have hzi : z ∈ Disk ×ˢ Icc (-1 : ℝ) 1 := ⟨hz.1,by rw [hzt]; norm_num⟩
    have hwi : w ∈ Disk ×ˢ Icc (-1 : ℝ) 1 := ⟨hw.1,by rw [hwt]; norm_num⟩
    have hh := congrArg Prod.snd (P.injective hzi hwi (hzx.trans hwx.symm))
    rw [hzt,hwt] at hh
    norm_num at hh
  have ftL {A B : Set X} (hAN : A ⊆ N) (hBN : B ⊆ N) :
      F '' A ∩ F '' B = F '' (A ∩ B) :=
    (image_inter_on (fun _ hx _ hy hxy => hFi (hBN hx) (hAN hy) hxy)).symm
  have gTr {A B : Set X} (hAN : A ⊆ N) (hBN : B ⊆ N)
      (hAB : Disjoint A B) : Disjoint (F '' A) (F '' B) := by
    rw [disjoint_iff_inter_eq_empty,ftL hAN hBN,hAB.inter_eq,image_empty]
  let balls : Bool → Set (T → ℝ × V3) := fun a => if a then F '' P.wR else F '' V
  let caps : Bool → Bool → Set (T → ℝ × V3) := fun a s =>
    if a then F '' cap s else F '' (f '' C s)
  let aia : Bool → Set (T → ℝ × V3) := fun s => F '' rim s
  have ahJ (a : Bool) : c8 V3 (balls a)
      ((F '' rE) ∪ (caps a false ∪ caps a true)) := by
    cases a
    · simpa only [balls,caps,Bool.false_eq_true,↓reduceIte,image_union,rE] using
        b.e0b hVN F hF hFi
    · obtain ⟨bp⟩ := P.gQL
      have hb := bp.e0b eCA F hF hFi
      have j6 : P.agy = cap false ∪ cap true := by
        change P.map '' (Disk ×ˢ {-(1/2 : ℝ),1/2}) = _
        have rP : ({-(1/2 : ℝ),1/2} : Set ℝ) = {-(1/2 : ℝ)} ∪ {1/2} := by
          ext x
          simp [or_comm]
        rw [rP,prod_union,image_union]
        rfl
      simpa only [balls,caps,↓reduceIte,j6,image_union,rE] using hb
  have adJ (a s : Bool) : c8 P2 (caps a s) (aia s) := by
    cases a
    · have h := iMg (hC s) hf (hCZ s) hfi
        (fun x hx => hVN (dqX s ⟨x,hx,rfl⟩)) hF hFi
      simpa only [caps,aia,Bool.false_eq_true,↓reduceIte,lW,rim] using h
    · let t : ℝ := if s then 1/2 else -(1/2)
      have hd : c8 P2 Disk Rim :=
        (arl (ι := Fin 2)).blH
          (ContinuousLinearEquiv.ofFinrankEq (by simp) : V2 ≃L[ℝ] P2)
      have hsub : Disk ×ˢ {t} ⊆ Disk ×ˢ Icc (-1 : ℝ) 1 := by
        intro z hz
        refine ⟨hz.1,?_⟩
        rw [show z.2=t from hz.2]
        cases s <;> norm_num [t]
      have h := iMg (hd.prod_singleton t) P.polyhedral hsub
        P.injective (fun z hz => hPN (hsub hz)) hF hFi
      exact h
  have iK4 (a s : Bool) : caps a s ∩ (F '' rE) = aia s := by
    cases a
    · change F '' (f '' C s) ∩ F '' rE = F '' rim s
      rw [ftL ((dqX s).trans hVN) (qZ1.trans eCA),nZ s]
    · change F '' cap s ∩ F '' rE = F '' rim s
      rw [ftL ((coM s).trans eCA) (qZ1.trans eCA),mNO s]
  have dXN (a : Bool) : Disjoint (caps a true) (caps a false) := by
    cases a
    · exact gTr ((dqX true).trans hVN) ((dqX false).trans hVN) hdis
    · exact gTr ((coM true).trans eCA) ((coM false).trans eCA) mNP
  have aaZp : balls false ∩ balls true = F '' rE := by
    change F '' V ∩ F '' P.wR = F '' rE
    rw [ftL hVN eCA,kS]
  obtain ⟨a,ha,iPz⟩ := P.aaYi F hF hFi hPN
  obtain ⟨M,hM,mN7⟩ := aaYE
    balls caps aia ahJ adJ iK4 dXN aaZp a ha iPz
  have hU : V ∪ P.wR ⊆ N := union_subset hVN eCA
  let : CompactSpace (V ∪ P.wR : Set X) :=
    isCompact_iff_compactSpace.mp
      (b.isCompact.union (Classical.choice P.gQL).isCompact)
  let U : (V ∪ P.wR : Set X) ≃ₜ (balls false ∪ balls true : Set (T → ℝ × V3)) :=
    (Continuous.homeoOfEquivCompactToT2
      (f := Equiv.Set.imageOfInjOn F (V ∪ P.wR) (hFi.mono hU))
      ((hFc.comp continuous_subtype_val).subtype_mk _)).trans
        (Homeomorph.setCongr (image_union F V P.wR))
  let H := U.trans M
  obtain ⟨g,_,hg,abw⟩ := c4w e K hK G F subset_rfl
    ⟨P.map (0,0),hPN ⟨by simp,by norm_num⟩⟩ hGF r8
  obtain ⟨m,hm,dIB⟩ := hM.symm
  have hmK : MapsTo m (frontier (aqr 1) ×ˢ I) K.space := by
    intro x hx
    rw [←dIB ⟨x,hx⟩,hKs]
    rcases (M.symm ⟨x,hx⟩).property with h | h
    · exact image_mono hVN h
    · exact image_mono eCA h
  let σ : P3 × ℝ → X := fun x => g (m x)
  have hσ : e5 e σ (frontier (aqr 1) ×ˢ I) := by
    obtain ⟨JJ,hJ,hJs,q7⟩ := hm
    rw [←hJs]
    exact abw.afH JJ hJ ⟨JJ,hJ,rfl,q7⟩
      (fun z hz => hmK (hJs.subset hz))
  have gTo (x : (V ∪ P.wR : Set X)) : (U x : T → ℝ × V3) = F x := rfl
  have aBp (z : (frontier (aqr 1) ×ˢ I : Set (P3 × ℝ))) : σ z = (H.symm z : X) := by
    have hmz : m z = (M.symm z : T → ℝ × V3) := (dIB z).symm
    change (g (m z) : X) = _
    rw [hg ⟨m z,hmK z.property⟩]
    apply hFi (G.symm ⟨m z,hmK z.property⟩).property (hU (H.symm z).property)
    rw [←hGF,G.apply_symm_apply]
    change m z = F (H.symm z)
    rw [hmz]
    exact (congrArg Subtype.val (U.apply_symm_apply _)).symm.trans
      (gTo (U.symm (M.symm z)))
  refine ⟨H,σ,hσ,aBp,?_⟩
  intro s x
  have hmem : (x : X) ∈ (f '' C s) ∪ cap s ↔
      (U x : T → ℝ × V3) ∈ caps false s ∪ caps true s := by
    change _ ↔ F x ∈ F '' (f '' C s) ∪ F '' cap s
    rw [←image_union]
    constructor
    · exact fun hx => ⟨x,hx,rfl⟩
    · rintro ⟨y,hy,hyx⟩
      have hyN : y ∈ N := by
        rcases hy with hy | hy
        · exact hVN (dqX s hy)
        · exact eCA (coM s hy)
      exact hFi hyN (hU x.property) hyx ▸ hy
  exact hmem.trans (mN7 s (U x))
end PoincareMT.aY.uY
end
section
open Set Geometry Geometry.aSp
namespace Set
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => (P2 × ℝ)
open PoincareMT.aY.a57
theorem aaZE
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Bool → Type*}
    (R : Bool → Set E) (a r : ∀ b, ι b → Set V4)
    (ha : ∀ b j, c8 V3 (a b j) (r b j))
    (haS : ∀ b j, a b j ⊆ sphere)
    (hopen : ∀ b j, IsOpen ((Subtype.val : sphere → V4) ⁻¹' (a b j \ r b j)))
    (hdis : ∀ b, Pairwise fun j k => Disjoint (a b j) (a b k)) (i : ∀ b, ι b)
    (C : ∀ b, R b ≃ₜ (sphere \ ⋃ j, a b j \ r b j : Set V4))
    (hC : ∀ b, (C b).f8)
    {d q : Set E} (hd : c8 P2 d q)
    (kS : R false ∩ R true = d)
    (bza : ∀ b (x : R b), (x : E) ∈ d → (C b x : V4) ∈ r b (i b))
    (hout : ∀ b, ∃ x : R b, (C b x : V4) ∈ r b (i b) ∧ (x : E) ∉ d) :
    let B := fun b => sphere \ (a b (i b) \ r b (i b))
    let P := fun b : Bool => if b then bUX 0 1 else bUX (-1) 0
    let S := fun b : Bool => if b then (rE 0 1 ∪ aA7 0) ∪ aA7 1
      else (rE (-1) 0 ∪ aA7 (-1)) ∪ aA7 0
    ∃ (f : Bool → E → V4) (n : Bool → V4 → P3) (N : ∀ b, B b ≃ₜ P b),
      (∀ b, fF (f b) (R b) ∧ InjOn (f b) (R b) ∧
        ∀ x : R b, (C b x : V4) = f b x) ∧
      (∀ b, (N b).f8 ∧ fF (n b) (B b) ∧
        InjOn (n b) (B b) ∧ (∀ x : B b, (N b x : P3) = n b x) ∧
        ∀ x : B b, (x : V4) ∈ r b (i b) ↔ (N b x : P3) ∈ S b) ∧
      EqOn (n false ∘ f false) (n true ∘ f true) d ∧
      (∀ b (x : R b), (x : E) ∈ d ↔ n b (f b x) ∈ aA7 0) ∧
      ∀ b (x : R b), (x : E) ∈ q ↔ n b (f b x) ∈ bzh 0 := by
  dsimp only
  classical
  let B := fun b => sphere \ (a b (i b) \ r b (i b))
  let P := fun b : Bool => if b then bUX 0 1 else bUX (-1) 0
  let S := fun b : Bool => if b then (rE 0 1 ∪ aA7 0) ∪ aA7 1
    else (rE (-1) 0 ∪ aA7 (-1)) ∪ aA7 0
  have aaZF (b : Bool) : ∃ f : E → V4,
      fF f (R b) ∧ InjOn f (R b) ∧
      ∀ x : R b, (C b x : V4) = f x := by
    obtain ⟨f,hf,hval⟩ := hC b
    refine ⟨f,hf,?_,hval⟩
    intro x hx y hy hxy
    exact congrArg Subtype.val ((C b).injective
      (Subtype.ext ((hval ⟨x,hx⟩).trans (hxy.trans (hval ⟨y,hy⟩).symm))))
  choose f hf hfi hval using aaZF
  have hdR (b : Bool) : d ⊆ R b := by
    cases b
    · exact fun _ hx => (kS.symm.subset hx).1
    · exact fun _ hx => (kS.symm.subset hx).2
  let D := fun b => f b '' d
  let Q := fun b => f b '' q
  have hD (b : Bool) : c8 P2 (D b) (Q b) :=
    hd.aqT (hf b) (hdR b) (hfi b)
  have hDp (b : Bool) : D b ⊆ sphere \ ⋃ j, a b j \ r b j := by
    rintro _ ⟨x,hx,rfl⟩
    exact hval b ⟨x,hdR b hx⟩ ▸ (C b ⟨x,hdR b hx⟩).property
  have dWJ (b : Bool) (x : R b) : (x : E) ∈ d ↔ (C b x : V4) ∈ D b := by
    rw [hval]
    constructor
    · exact fun hx => ⟨x,hx,rfl⟩
    · rintro ⟨y,hy,hyx⟩
      exact hfi b (hdR b hy) x.property hyx ▸ hy
  let ed (b : Bool) := (C b).aqz (hdR b) (hDp b) (dWJ b)
  have cDY := hd
  obtain ⟨_,_,_,_,_,_,⟨_,⟨Kd,hKd,hKdd,_⟩,_⟩,_⟩ := cDY
  have hed (b : Bool) : (ed b).f8 :=
    (hC b).aqz (hdR b) (hDp b) (dWJ b) Kd hKd hKdd
  have kg1 (b : Bool) (x : d) : (ed b x : V4) = f b x := hval b ⟨x,hdR b x.property⟩
  have kg2 (b : Bool) (x : d) : (x : E) ∈ q ↔ (ed b x : V4) ∈ Q b := by
    rw [kg1]
    constructor
    · exact fun hx => ⟨x,hx,rfl⟩
    · rintro ⟨y,hy,hyx⟩
      exact hfi b (hdR b (hd.1 hy)) (hdR b x.property) hyx ▸ hy
  have hDr (b : Bool) : D b ⊆ r b (i b) := by
    rintro _ ⟨x,hx,rfl⟩
    exact hval b ⟨x,hdR b hx⟩ ▸ bza b ⟨x,hdR b hx⟩ hx
  have bDS (b : Bool) : (r b (i b) \ D b).Nonempty := by
    obtain ⟨x,hxr,hxd⟩ := hout b
    exact ⟨C b x,hxr,fun hx => hxd ((dWJ b x).mpr hx)⟩
  have hB (b : Bool) := kgT
    (a b) (r b) (ha b) (haS b) (hopen b) (hdis b) (i b)
  obtain ⟨n₀,N₀,hN₀,hn₀,hni₀,mOc,hS₀,hd₀,_,_,_,_,hq₀⟩ :=
    aaYD (a false) (r false) (ha false)
      (haS false) (hopen false) (hdis false) (i false) (hD false) (hDr false) (bDS false)
  have iQs := (hDr false).trans (hB false).1.1
  have qZ5 : aA7 0 ⊆ bUX (-1) 0 :=
    subset_union_right.trans (dIA (by norm_num : (-1 : ℝ) < 0)).1
  let e₀ := N₀.aqz iQs qZ5 hd₀
  have ehd := hD false
  obtain ⟨_,_,_,_,_,_,⟨_,⟨K₀,hK₀,hK₀D,_⟩,_⟩,_⟩ := ehd
  have he₀ : e₀.f8 := hN₀.aqz iQs qZ5 hd₀ K₀ hK₀ hK₀D
  let e₁ := (ed true).symm.trans ((ed false).trans e₀)
  have he₁ : e₁.f8 := (hed true).symm.trans ((hed false).trans he₀)
  have gTt (x : D true) : (x : V4) ∈ Q true ↔ (e₁ x : P3) ∈ bzh 0 := by
    have hq := (kg2 true ((ed true).symm x)).symm
    rw [(ed true).apply_symm_apply] at hq
    exact hq.trans ((kg2 false ((ed true).symm x)).trans
      (hq₀ ⟨ed false ((ed true).symm x),iQs (ed false ((ed true).symm x)).property⟩))
  have hT := dIA (by norm_num : (0 : ℝ) < 1)
  have hdP₁ : aA7 0 ⊆ (rE 0 1 ∪ aA7 0) ∪ aA7 1 :=
    subset_union_right.trans subset_union_left
  have hOut : (((rE 0 1 ∪ aA7 0) ∪ aA7 1) \ aA7 0).Nonempty := by
    refine ⟨((0,0),1),Or.inr ?_,?_⟩
    · norm_num [aA7,alF.base]
    · intro hx
      have hh : (1 : ℝ) = 0 := hx.2
      norm_num at hh
  obtain ⟨N₁,hN₁,beD,hS₁,hd₁⟩ := qZT (hB true).1 hT
    (by simp) (by simp [Module.finrank_prod]) (hD true) (e13 0)
    (hDr true) hdP₁ (bDS true) hOut e₁ he₁ gTt
  have aaZK := hN₁
  obtain ⟨n₁,hn₁,iQt⟩ := aaZK
  have hni₁ : InjOn n₁ (B true) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (N₁.injective
      (Subtype.ext ((iQt ⟨x,hx⟩).trans (hxy.trans (iQt ⟨y,hy⟩).symm))))
  let n := fun b : Bool => if b then n₁ else n₀
  let N : ∀ b, B b ≃ₜ P b := fun b => by cases b; exact N₀; exact N₁
  have hnorm (b : Bool) :
      (N b).f8 ∧ fF (n b) (B b) ∧
      InjOn (n b) (B b) ∧ (∀ x : B b, (N b x : P3) = n b x) ∧
      ∀ x : B b, (x : V4) ∈ r b (i b) ↔ (N b x : P3) ∈ S b := by
    cases b
    · exact ⟨hN₀,hn₀,hni₀,mOc,hS₀⟩
    · exact ⟨hN₁,hn₁,hni₁,iQt,hS₁⟩
  have kg3 (b : Bool) (x : B b) : (x : V4) ∈ D b ↔ (N b x : P3) ∈ aA7 0 := by
    cases b
    · exact hd₀ x
    · exact hd₁ x
  have qZ6 (b : Bool) (x : R b) :
      (x : E) ∈ d ↔ n b (f b x) ∈ aA7 0 := by
    have mOd : (C b x : V4) ∈ B b :=
      ⟨(C b x).property.1,fun hh => (C b x).property.2 (mem_iUnion.mpr ⟨i b,hh⟩)⟩
    have hh := (dWJ b x).trans (kg3 b ⟨C b x,mOd⟩)
    rwa [(hnorm b).2.2.2.1,hval] at hh
  have qZ7 (b : Bool) (x : d) :
      (x : E) ∈ q ↔ n b (f b x) ∈ bzh 0 := by
    cases b
    · have hh := (kg2 false x).trans
        (hq₀ ⟨ed false x,iQs (ed false x).property⟩)
      simpa only [mOc,kg1,n,Bool.false_eq_true,if_false] using hh
    · have hh := (kg2 true x).trans (gTt (ed true x))
      have hp := beD (ed true x)
      have hv := iQt ⟨ed true x,(hB true).1.1 (hDr true (ed true x).property)⟩
      rw [← hp,hv,kg1] at hh
      simpa only [n,if_true] using hh
  refine ⟨f,n,N,(fun b => ⟨hf b,hfi b,hval b⟩),hnorm,?_,qZ6,?_⟩
  · intro x hx
    have hp := beD (ed true ⟨x,hx⟩)
    have heq : e₁ (ed true ⟨x,hx⟩) = e₀ (ed false ⟨x,hx⟩) := by
      simp only [e₁,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
    rw [heq] at hp
    have hn0 := mOc ⟨ed false ⟨x,hx⟩,iQs (ed false ⟨x,hx⟩).property⟩
    have hn1 := iQt ⟨ed true ⟨x,hx⟩,(hB true).1.1 (hDr true (ed true ⟨x,hx⟩).property)⟩
    have hh := hn0.symm.trans (hp.symm.trans hn1)
    simpa only [kg1,Function.comp_apply,n,Bool.false_eq_true,if_false,if_true] using hh
  · intro b x
    constructor
    · intro hx
      exact (qZ7 b ⟨x,hd.1 hx⟩).mp hx
    · intro hx
      have hxd := (qZ6 b x).mpr ((e13 0).1 hx)
      exact (qZ7 b ⟨x,hxd⟩).mpr hx
end Set
end
section
open CategoryTheory
universe u
namespace PoincareMT.aY.a2b
variable {V I X : Type u} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  [Qb X]
noncomputable def kd6 (ends : I → Bool → V) :
    LinearMap.ker (ccY (K := ZMod 2) ends) →ₗ[ZMod 2]
      ↑((TopCat.toSSet.obj (TopCat.of (carrier ends))).homology
        (ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))) 1) :=
  (eB4 (ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2)))
    ⟨(f5y ends).symm, (f5y ends).symm.continuous⟩ 1).hom.comp
      (qQT ends)
theorem aaA1 (ends : I → Bool → V) :
    Function.Injective (kd6 ends) := by
  apply Function.Injective.comp _ (aazN ends)
  let e := f5y ends
  apply qQX _ ⟨e, e.continuous⟩
    ⟨e.symm, e.symm.continuous⟩
  have h : (⟨e, e.continuous⟩ : C(carrier ends, _)).comp
      ⟨e.symm, e.symm.continuous⟩ =
        ContinuousMap.id (dHI ends).asf := by
    apply ContinuousMap.ext
    intro x
    exact (f5y ends).apply_symm_apply x
  rw [h]
noncomputable def kd7 (ends : I → Bool → V)
    (s : C(carrier ends, X)) :
    LinearMap.ker (ccY (K := ZMod 2) ends) →ₗ[ZMod 2]
      ↑((TopCat.toSSet.obj (TopCat.of X)).homology
        (ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))) 1) :=
  (eB4 (ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))) s 1).hom.comp
    (kd6 ends)
end PoincareMT.aY.a2b
end
section
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Limits HomologicalComplex
universe u v w
namespace PoincareMT.aY
open a3x
theorem aaAm
    {X : Type u} {κ : Type v} {ι : Type w}
    [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X (Fin 3 → ℝ)} {S : κ → Set X}
    (sS : ∀ i, oG e (S i))
    (R Q : Set X) (O : κ → Set X) (B : κ × Bool → Set X)
    (W : ∀ i, (S i × unitInterval) ≃ₜ closure (O i))
    (H : ∀ i b, S i ≃ₜ B (i, b))
    (hQ : Q = R \ ⋃ i, O i) (hcQ : IsClosed Q)
    (ho : ∀ i, IsOpen (O i))
    (hCR : ∀ i, closure (O i) ⊆ R)
    (hdis : Pairwise fun i j => Disjoint (closure (O i)) (closure (O j)))
    (hinc : ∀ i, closure (O i) ∩ Q = B (i, false) ∪ B (i, true))
    (hW : ∀ i a, (W i (a, 0) : X) = H i false a ∧
      (W i (a, 1) : X) = H i true a) :
    Function.Injective (a9A
      (⟨Set.inclusion (hQ ▸ sdiff_subset), continuous_inclusion _⟩ : C(Q, R)) 1) := by
  have aae := mC3 R Q O B W H hQ hCR hdis hinc hW
  let : CompactSpace (Metric.sphere (0 : Fin 3 → ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : ∀ i, CompactSpace (S i) := fun i => (sS i).parametrization.compactSpace
  obtain ⟨hA, hB, hcover⟩ := aalS R O W ho aae
  have hz := gQE.aaAu sS R Q O B W H
    hQ hCR hdis hinc hW
  have hsum := aazE
    (b21 R W) (dfW R O) hA hB hcover hz
  let a : C(b21 R W, R) := ⟨Subtype.val, continuous_subtype_val⟩
  have ha : Function.Injective (a9A a 1) := by
    have hm : Mono (sum (b21 R W) (dfW R O) 1) :=
      (ModuleCat.mono_iff_injective _).mpr hsum
    have he : biprod.inl ≫ sum (b21 R W) (dfW R O) 1 =
        a9A a 1 := biprod.inl_desc _ _
    have : Mono (a9A a 1) := he ▸ (inferInstance : Mono
      (biprod.inl ≫ sum (b21 R W) (dfW R O) 1))
    exact (ModuleCat.mono_iff_injective _).mp this
  obtain ⟨E, hE⟩ := aamV R Q O W
    hQ hcQ hCR hdis aae
  have he : Function.Injective (a9A E.invFun 1) :=
    a2b.qQX coefficient E.toFun E.invFun E.right_inv 1
  have hmap : a.comp E.invFun =
      (⟨Set.inclusion (hQ ▸ sdiff_subset), continuous_inclusion _⟩ : C(Q, R)) := by
    apply ContinuousMap.ext
    intro x
    exact Subtype.ext (hE x)
  have hcomp : a9A E.invFun 1 ≫ a9A a 1 =
      a9A (a.comp E.invFun) 1 := by
    unfold a9A f6N
    rw [← homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    rfl
  rw [← hmap, ← hcomp]
  exact ha.comp he
end PoincareMT.aY
end
section
open Set
open scoped Topology
namespace PoincareMT.aY
theorem aaAq
    {X : Type*} [Qb X] (U Q : Set X) (hQU : Q ⊆ U)
    (F : C(unitInterval × U, U)) (hF0 : ∀x, F (0,x) = x)
    (hF1 : ∀x, (F (1,x) : X) ∈ Q)
    (hfix : ∀t (x : U), (x : X) ∈ Q → F (t,x) = x) (x : U) :
    ∃ q : Q, (q : X) ∈ connectedComponentIn U x ∧
      connectedComponentIn Q q = connectedComponentIn U x ∩ Q ∧
      ∃ e : ContinuousMap.HomotopyEquiv (connectedComponentIn U x) (connectedComponentIn Q q),
        ∀y, (e.invFun y : X) = y := by
  classical
  have abf (t : unitInterval) (y : U) :
      (F (t,y) : X) ∈ connectedComponentIn U y := by
    let p : unitInterval → X := fun t => F (t,y)
    have hp : Qg p := continuous_subtype_val.comp
      (F.continuous.comp (continuous_id.prodMk continuous_const))
    have hsub := (isConnected_range hp).isPreconnected.subset_connectedComponentIn
      (show (y : X) ∈ range p from ⟨0,congrArg Subtype.val (hF0 y)⟩)
      (show range p ⊆ U by rintro _ ⟨t,rfl⟩; exact (F (t,y)).property)
    exact hsub ⟨t,rfl⟩
  let r : X → X := fun y => if hy : y ∈ U then (F (1,⟨y,hy⟩) : X) else y
  have hr (y : U) : r y = (F (1,y) : X) := by simp only [r,dif_pos y.property]
  have hrc : Qf r U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : U.domRestrict r = fun y : U => (F (1,y) : X) := funext hr
    rw [he]
    exact continuous_subtype_val.comp (F.continuous.comp (continuous_const.prodMk continuous_id))
  have hrQ : MapsTo r U Q := fun y hy => (hr ⟨y,hy⟩).symm ▸ hF1 ⟨y,hy⟩
  have a2N : EqOn r id Q := by
    intro y hy
    rw [hr ⟨y,hQU hy⟩,hfix 1 _ hy]
    rfl
  let q : Q := ⟨F (1,x),hF1 x⟩
  have hqx : (q : X) ∈ connectedComponentIn U x := abf 1 x
  have xO : connectedComponentIn Q q = connectedComponentIn U x ∩ Q := by
    apply Subset.antisymm
    · have hh := connectedComponentIn_mono (q : X) hQU
      rw [← connectedComponentIn_eq hqx] at hh
      exact subset_inter hh (connectedComponentIn_subset _ _)
    · rintro y ⟨hy,hyQ⟩
      have him := hrc.mapsTo_connectedComponentIn x.property hy
      have hh := connectedComponentIn_mono (r x) (mapsTo_iff_image_subset.mp hrQ) him
      simpa only [hr x,a2N hyQ,id_eq,q] using hh
  have b8U (t : unitInterval) (y : connectedComponentIn U (x : X)) :
      (F (t,⟨y,connectedComponentIn_subset _ _ y.property⟩) : X) ∈ connectedComponentIn U x := by
    have hh := abf t ⟨y,connectedComponentIn_subset _ _ y.property⟩
    rwa [← connectedComponentIn_eq y.property] at hh
  let inc : C(connectedComponentIn Q (q : X),connectedComponentIn U (x : X)) :=
    ⟨fun y => ⟨y,(xO.subset y.property).1⟩,continuous_subtype_val.subtype_mk _⟩
  let ret : C(connectedComponentIn U (x : X),connectedComponentIn Q (q : X)) :=
    ⟨fun y => ⟨F (1,⟨y,connectedComponentIn_subset _ _ y.property⟩),
      xO.symm.subset ⟨b8U 1 y,hF1 _⟩⟩,
      (continuous_subtype_val.comp (F.continuous.comp
        (continuous_const.prodMk (continuous_subtype_val.subtype_mk _)))).subtype_mk _⟩
  have H : (ContinuousMap.id (connectedComponentIn U (x : X))).Homotopy (inc.comp ret) :=
    { toFun := fun z => ⟨F (z.1,⟨z.2,connectedComponentIn_subset _ _ z.2.property⟩),b8U z.1 z.2⟩
      continuous_toFun := (continuous_subtype_val.comp (F.continuous.comp
        (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))).subtype_mk _
      map_zero_left := fun y => Subtype.ext (congrArg (fun z : U => (z : X))
        (hF0 ⟨y,connectedComponentIn_subset _ _ y.property⟩))
      map_one_left := fun _ => rfl }
  have he : ret.comp inc = ContinuousMap.id (connectedComponentIn Q (q : X)) := by
    apply ContinuousMap.ext
    intro y
    apply Subtype.ext
    exact congrArg (fun z : U => (z : X)) (hfix 1
      ⟨y,hQU (connectedComponentIn_subset _ _ y.property)⟩
      (connectedComponentIn_subset _ _ y.property))
  refine ⟨q,hqx,xO,{toFun := ret, invFun := inc,left_inv := ⟨H.symm⟩,right_inv := ?_},fun _ => rfl⟩
  rw [he]
theorem aazQ
    {X κ : Type*} [Qb X] [Finite κ]
    {A : κ → Type*} [∀i,Qb (A i)]
    (R Q : Set X) (O S : κ → Set X)
    (W : ∀i,(A i × unitInterval) ≃ₜ closure (O i))
    (hQ : Q = R \ ⋃i,O i) (hcQ : IsClosed Q)
    (hCR : ∀i,closure (O i) ⊆ R)
    (hdis : Pairwise fun i j => Disjoint (closure (O i)) (closure (O j)))
    (hO : ∀i z,(W i z : X) ∈ O i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (hS : ∀i z,(W i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2)
    (hSC : ∀i,S i ⊆ closure (O i)) (x : (R \ ⋃i,S i : Set X)) :
    ∃ q : Q, (q : X) ∈ connectedComponentIn (R \ ⋃i,S i) x ∧
      connectedComponentIn Q q = connectedComponentIn (R \ ⋃i,S i) x ∩ Q ∧
      ∃ e : ContinuousMap.HomotopyEquiv
        (connectedComponentIn (R \ ⋃i,S i) x) (connectedComponentIn Q q),
        ∀y, (e.invFun y : X) = y := by
  have hQU : Q ⊆ R \ ⋃i,S i := by
    intro y hy
    have hy' := hQ.subset hy
    refine ⟨hy'.1,?_⟩
    intro hs
    obtain ⟨i,hi⟩ := mem_iUnion.mp hs
    let z := (W i).symm ⟨y,hSC i hi⟩
    have hWz : (W i z : X) = y := congrArg Subtype.val ((W i).apply_symm_apply _)
    have ht : (z.2 : ℝ) = 1/2 := (hS i z).mp (hWz.symm ▸ hi)
    exact hy'.2 (mem_iUnion.mpr ⟨i,hWz ▸ (hO i z).mpr (by rw [ht]; norm_num)⟩)
  obtain ⟨F,hF0,hF1,hfix⟩ := qLv R Q O S W hQ hcQ hCR hdis hO hS hSC
  exact aaAq _ Q hQU F hF0 hF1 hfix x
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
structure aA6 {X ι : Type*} [Qb X]
    (e : ι → Qa X V3) (R : Set X) (κ : Type*) where
  spheres : κ → Set X
  dHG : ∀ i,oG e (spheres i)
  fsC : ∀ i,spheres i ⊆ interior R
  fsB : Pairwise fun i j => Disjoint (spheres i) (spheres j)
  collar : κ → Set X
  product : ∀ i,(spheres i × unitInterval) ≃ₜ closure (collar i)
  dXo : ∀ i,IsOpen (collar i)
  cwh : ∀ i,closure (collar i) ⊆ interior R
  dXn : Pairwise fun i j => Disjoint (closure (collar i)) (closure (collar j))
  dfU : ∀ i z,(product i z : X) ∈ collar i ↔
    (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1
  dXp : ∀ i z,(product i z : X) ∈ spheres i ↔ (z.2 : ℝ) = 1/2
  dsZ : ∀ i,spheres i ⊆ closure (collar i)
  ports : κ × Bool → Set X
  dHF : ∀ b,spheres b.1 ≃ₜ ports b
  bDP : ∀ b,oG e (ports b)
  cU3 : Pairwise fun b d => Disjoint (ports b) (ports d)
  ciG : ∀ b,ports b ⊆ closure (collar b.1)
  dHH : ∀ i,closure (collar i) ∩ (R \ ⋃ j,collar j) =
    ports (i,false) ∪ ports (i,true)
  endpoints : ∀ i x,(product i (x,0) : X) = dHF (i,false) x ∧
    (product i (x,1) : X) = dHF (i,true) x
  center : ∀ i x,(product i (x,⟨(1/2 : ℝ),by norm_num⟩) : X) = x
  dfT : Qd (R \ ⋃ i,collar i)
  b2Y : j3 e (R \ ⋃ i,collar i)
  cLv : frontier (R \ ⋃ i,collar i) = frontier R ∪ ⋃ b,ports b
def aA6.carrier {X ι κ : Type*} [Qb X]
    {e : ι → Qa X V3} {R : Set X}
    (c : aA6 e R κ) : Set X := R \ ⋃ i,c.collar i
theorem qLA
    {X ι κ : Type*} [MetricSpace X] [Finite κ]
    {e : ι → Qa X V3} {R U : Set X}
    (S : κ → Set X) (sS : ∀ i,oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hR : Qd R) (he : j3 e R)
    (hSR : ∀ i,S i ⊆ interior R) (hU : IsOpen U) (hSU : ∀ i,S i ⊆ U) :
    ∃ c : aA6 e R κ,c.spheres = S ∧ ∀ i,closure (c.collar i) ⊆ U := by
  obtain ⟨Q,B,H,sB,O,W,_,aoW,hQ,hPL,hO,hCC,kS,hBB,cW,hW,hcenter,
      hopen,hS,hSC,_⟩ := qLK S sS hdis hR he hSR hU hSU
  have bLN (b : κ × Bool) : B b ⊆ closure (O b.1) := by
    rcases b with ⟨i,b⟩
    intro x hx
    obtain ⟨z,hz⟩ := (H (i,b)).surjective ⟨x,hx⟩
    have hval : (H (i,b) z : X) = x := congrArg Subtype.val hz
    cases b
    · have hh := (W i (z,0)).property
      rwa [(hW i z).1,hval] at hh
    · have hh := (W i (z,1)).property
      rwa [(hW i z).2,hval] at hh
  refine ⟨{
    spheres := S
    dHG := sS
    fsC := hSR
    fsB := hdis
    collar := O
    product := W
    dXo := fun i => (hO i).1
    cwh := fun i => (hO i).2.2.2.trans inter_subset_right
    dXn := hCC
    dfU := hopen
    dXp := hS
    dsZ := hSC
    ports := B
    dHF := H
    bDP := sB
    cU3 := hBB
    ciG := bLN
    dHH := aoW ▸ kS
    endpoints := hW
    center := hcenter
    dfT := aoW ▸ hQ
    b2Y := aoW ▸ hPL
    cLv := aoW ▸ cW },rfl,?_⟩
  exact fun i => (hO i).2.2.2.trans inter_subset_left
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem oG.iMU
    {X α : Type*} [Qb X] [T2Space X]
    {e : α → Qa X V3} {Q S : Set X}
    (s : oG e S) (hQ : Qd Q)
    (cW : frontier Q = S) (hpair : aPk V3 Q S)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source) : j3 e Q := by
  have hreg := (qNW hQ cW hpair).2
  refine ⟨hcover, lV, hQ.isClosed, ?_⟩
  intro x hx
  exact s.eBt (A := ∅) hQ.isClosed hreg
    isClosed_empty lV hcover (by simpa only [empty_union] using cW)
    (cW ▸ hx) (notMem_empty x)
theorem oG.aard
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L]
    {e : α → Qa (lY ι κ L) V3}
    {S : Set (lY ι κ L)}
    (s : oG e S)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3)
    (hSR : S ⊆ interior (p7 ι κ L)) :
    ∃ Q : Set (lY ι κ L), Qd Q ∧ frontier Q = S ∧
      aPk V3 Q S ∧ j3 e Q ∧ j3 e (interior Q)ᶜ ∧
      Q ⊆ interior (p7 ι κ L) := by
  obtain ⟨Q,hQ,cW,hpair,lU⟩ := s.aare L he hdim hSR
  have hdomain := s.iMU hQ cW hpair he.compatible he.cover
  exact ⟨Q,hQ,cW,hpair,hdomain,hdomain.dHL,lU⟩
end PoincareMT.aY
end
section
noncomputable section
open Set Metric Geometry
namespace PoincareMT.aY
variable {X : Type*} [Qb X]
theorem e1f
    {Q S : Set X} (hQ : IsClosed Q) (hS : IsPreconnected S)
    (kO : Disjoint S (frontier Q)) :
    S ⊆ interior Q ∨ S ⊆ Qᶜ := by
  have hcover : S ⊆ interior Q ∪ Qᶜ := by
    intro x hx
    by_cases hi : x ∈ interior Q
    · exact Or.inl hi
    · refine Or.inr (fun hq => ?_)
      exact disjoint_left.mp kO hx ⟨hQ.closure_eq.symm ▸ hq, hi⟩
  exact hS.subset_or_subset isOpen_interior hQ.isOpen_compl
    (disjoint_left.mpr (fun _ hi hc => hc (interior_subset hi))) hcover
local notation "V3" => (Fin 3 → ℝ)
end PoincareMT.aY
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Sphere" => sphere (0 : V3) 1
local notation "Square" => closedBall (0 : P2) 1
local notation "Cube" => Set.prod (Set.prod (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1)) (Icc (-1 : ℝ) 1)
local notation "OpenCube" => Set.prod (Set.prod (Ioo (-1 : ℝ) 1) (Ioo (-1 : ℝ) 1)) (Ioo (-1 : ℝ) 1)
theorem oG.qRK
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qa X V3} {R S K : Set X}
    (s : oG e S) (hR : Qd R) (he : j3 e R)
    (hSR : S ⊆ interior R) (hK : Qd K) (hKS : K ⊆ S)
    (p : X) (hpS : p ∈ S) (hpK : p ∉ K) :
    ∃ Q : Qa X V3,
      K ⊆ Q.source ∧ Q.source ⊆ interior R ∧
      (∀ i, (e i).symm.trans Q ∈ jz V3) ∧
      (∀ x ∈ Q.source, x ∈ S ↔ Q x 2 = 0) ∧
      Q.target = ball (0 : V3) 1 := by
  classical
  let A0 := (Subtype.val : S → X) ⁻¹' K
  have hA0 : Qd A0 := Topology.IsInducing.subtypeVal.isCompact_preimage'
    hK (by simpa only [Subtype.range_coe] using hKS)
  let A1 := (Subtype.val : Sphere → V3) '' (s.parametrization.symm '' A0)
  have hA1 : Qd A1 := (hA0.image s.parametrization.symm.continuous).image
    continuous_subtype_val
  have iOp : A1 ⊆ Sphere := by rintro _ ⟨x, _, rfl⟩; exact x.property
  let pole := s.parametrization.symm ⟨p, hpS⟩
  have bdt : (pole : V3) ∉ A1 := by
    rintro ⟨x, ⟨y, hy, hyx⟩, hx⟩
    have hxp : x = pole := Subtype.ext hx
    have hyp : y = (⟨p, hpS⟩ : S) := s.parametrization.symm.injective (hyx.trans hxp)
    apply hpK
    simpa only [A0, hyp, mem_preimage, Subtype.coe_mk] using hy
  obtain ⟨C, hC, hCs⟩ := a2d (ι := Fin 3)
  have aaW : Sphere = frontier (closedBall (0 : V3) 1) := by
    rw [frontier_closedBall _ one_ne_zero]
  obtain ⟨A, q, hA, hAS, hA1A, _, _⟩ :=
    C.egh hC
      (isCompact_closedBall (0 : V3) 1) (convex_closedBall (0 : V3) 1)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
      (hCs.trans aaW) (F := P2) (by simp [Module.finrank_prod])
      ⟨pole, aaW.subset pole.property⟩ hA1 (iOp.trans aaW.subset) bdt
  rw [← aaW] at hAS
  have bPh : c8 P2 Square (sphere (0 : P2) 1) := by
    have h := alF.b22 (show (0 : ℝ) < 1 by norm_num)
    have hbase : alF.base 1 = Square := by
      ext x
      simp only [alF.base, mem_prod, mem_Icc, mem_closedBall,
        dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
    have cW := h.aGR rfl
    rw [hbase, frontier_closedBall _ one_ne_zero] at cW
    rwa [hbase, ← cW] at h
  obtain ⟨H, hH, aRy⟩ := bPh.buh hA
  obtain ⟨g, hg, hHg⟩ := hH
  have hgA : MapsTo g Square A := by
    intro x hx
    rw [← hHg ⟨x, hx⟩]
    exact (H ⟨x, hx⟩).property
  have hgi : InjOn g Square := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((hHg ⟨x, hx⟩).trans (hxy.trans (hHg ⟨y, hy⟩).symm))))
  let j := s.map ∘ g
  have hj : e5 e j Square := by
    obtain ⟨L, hL, hLs, q7⟩ := hg
    rw [← hLs]
    exact s.afd.afH L hL
      ⟨L, hL, rfl, q7⟩ (fun x hx => hAS (hgA (hLs.subset hx)))
  have hsmi : InjOn s.map Sphere := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (s.parametrization.injective
      (Subtype.ext ((s.map_eq ⟨x, hx⟩).symm.trans
        (hxy.trans (s.map_eq ⟨y, hy⟩)))))
  have hjS : MapsTo j Square S := by
    intro x hx
    change s.map (g x) ∈ S
    rw [s.map_eq ⟨g x, hAS (hgA hx)⟩]
    exact (s.parametrization _).property
  obtain ⟨b, hb, hbi, hbR, hb0, hbS, _, dmK⟩ :=
    s.qRM hR he hSR isOpen_univ (subset_univ S)
      j hj (hsmi.comp hgi (fun _ hx => hAS (hgA hx))) hjS
  have aek : Square = Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    ext x
    simp only [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
      max_le_iff, abs_le, mem_prod, mem_Icc]
  have qRN : ball (0 : P2) 1 = Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
    rw [← interior_closedBall _ one_ne_zero, aek, interior_prod_eq, interior_Icc]
  rw [aek] at hb hbi hbR hb0 hbS dmK
  rw [qRN] at dmK
  change interior (b '' Cube) = b '' OpenCube at dmK
  have bGO : IsClosed (b '' Cube) :=
    (((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).image_of_continuousOn
      hb.continuousOn).isClosed
  have aaCW : IsClosed Cube := (isClosed_Icc.prod isClosed_Icc).prod isClosed_Icc
  have aaCX : interior Cube = OpenCube := by
    change interior ((Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ Icc (-1 : ℝ) 1) = _
    simp only [interior_prod_eq, interior_Icc]
    rfl
  have fq (z) (hz : z ∈ Cube) : b z ∈ frontier (b '' Cube) ↔ z ∈ frontier Cube := by
    rw [frontier, bGO.closure_eq, dmK, frontier,
      aaCW.closure_eq, aaCX]
    simp only [mem_sdiff, mem_image_of_mem b hz,
      hz, true_and]
    exact not_congr (hbi.mem_image_iff
      (by exact prod_mono (prod_mono Ioo_subset_Icc_self
        Ioo_subset_Icc_self) Ioo_subset_Icc_self) hz)
  obtain ⟨Q, hQs, hQt, bs3, hQ⟩ := mIz
    he.compatible b hb hbi rfl fq
  refine ⟨Q, ?_, ?_, hQ, ?_, hQt.trans qRz⟩
  · intro x hx
    let u := s.parametrization.symm ⟨x, hKS hx⟩
    have huA : (u : V3) ∈ A \ q := hA1A ⟨u, ⟨⟨x, hKS hx⟩, hx, rfl⟩, rfl⟩
    let v := H.symm ⟨u, huA.1⟩
    have hvint : (v : P2) ∈ ball (0 : P2) 1 := by
      rw [← interior_closedBall _ one_ne_zero, bPh.aYn rfl]
      refine ⟨v.property, fun hv => huA.2 ?_⟩
      have h := (aRy v).mp hv
      simpa only [v, H.apply_symm_apply] using h
    have hgv : g v = (u : V3) := (hHg v).symm.trans
      (congrArg Subtype.val (H.apply_symm_apply ⟨u, huA.1⟩))
    rw [hQs, dmK]
    refine ⟨((v : P2), 0), ⟨qRN.subset hvint, by norm_num⟩, ?_⟩
    rw [hb0 v (aek.subset v.property)]
    change s.map (g v) = x
    rw [hgv, s.map_eq u]
    exact congrArg Subtype.val (s.parametrization.apply_symm_apply ⟨x, hKS hx⟩)
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := interior_subset (hQs.subset hx)
    exact (hbR hz).2
  · intro x hx
    have hyt := Q.map_source hx
    rw [hQt] at hyt
    have hy : bbq (Q x) ∈ Cube :=
      prod_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
        Ioo_subset_Icc_self hyt
    have hval : b (bbq (Q x)) = x :=
      (bs3 (Q x)).symm.trans (Q.left_inv hx)
    exact (show x ∈ S ↔ b (bbq (Q x)) ∈ S by rw [hval]).trans
      ((hbS _ hy).trans Iff.rfl)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Sphere" => sphere (0 : V3) 1
local notation "Cube" => closedBall (0 : V3) 1
theorem oG.aaCS
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S) (Q : Qa X V3)
    (hcover : ∀ x ∈ Q.source, ∃ i, x ∈ (e i).source)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (hsource : S ⊆ Q.source) (htarget : Q.target = ball (0 : V3) 1) :
    ∃ B : Set X, B ⊆ Q.source ∧ Nonempty (adW e B S) := by
  obtain ⟨A,hA,hAS⟩ := a2d (ι := Fin 3)
  have hmap (x : V3) (hx : x ∈ Sphere) : s.map x ∈ S := by
    rw [s.map_eq ⟨x,hx⟩]
    exact (s.parametrization ⟨x,hx⟩).property
  have hf : fF (Q ∘ s.map) Sphere := by
    rw [←hAS]
    exact (hAS.symm ▸ s.afd).c4F
      A hA Q hQ (fun x hx => hsource (hmap x (hAS.subset hx)))
  have hfi : InjOn (Q ∘ s.map) Sphere := by
    intro x hx y hy hxy
    have hm := Q.injOn (hsource (hmap x hx)) (hsource (hmap y hy)) hxy
    rw [s.map_eq ⟨x,hx⟩,s.map_eq ⟨y,hy⟩] at hm
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hm))
  have himage : (Q ∘ s.map) '' Sphere = Q '' S := by
    rw [image_comp]
    congr 1
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact hmap x hx
    · intro x hx
      let y := s.parametrization.symm ⟨x,hx⟩
      refine ⟨y,y.property,?_⟩
      rw [s.map_eq y]
      exact congrArg Subtype.val (s.parametrization.apply_symm_apply ⟨x,hx⟩)
  obtain ⟨H,hH,_⟩ := hf.akI hfi
  have lC : ∃ G : (Q '' S) ≃ₜ frontier Cube, G.f8 := by
    rw [←himage,frontier_closedBall _ one_ne_zero]
    exact ⟨H.symm,hH.symm⟩
  obtain ⟨G,hG⟩ := lC
  obtain ⟨K,_,hK,hKC,_,_⟩ :=
    (arl (ι := Fin 3)).aN8
  have lU : Q '' S ⊆ interior Cube := by
    rintro _ ⟨x,hx,rfl⟩
    exact ball_subset_interior_closedBall (htarget ▸ Q.map_source (hsource hx))
  obtain ⟨U,_,_,_,hUC,hUB,_⟩ := hG.egB
    (isCompact_closedBall _ _) (convex_closedBall _ _)
    ⟨0,ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ (by simp) (by simp)
    (isCompact_closedBall _ _) (convex_closedBall _ _)
    ⟨0,ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ lU K hK hKC
  have hUQ : closure U ⊆ Q.target := by
    rw [htarget,←interior_closedBall _ one_ne_zero]
    exact hUC
  have hball := iNI e Q hcover hQ
    (ContinuousLinearEquiv.ofFinrankEq (by simp)) hUB hUQ
  have wL : Q.symm '' (Q '' S) = S := Q.symm_image_image_of_subset_source hsource
  rw [wL] at hball
  refine ⟨Q.symm '' closure U,?_,hball⟩
  rintro _ ⟨x,hx,rfl⟩
  exact Q.map_target (hUQ hx)
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
private theorem qS5
    {E : Type*} [Qc E] [Qe ℝ E]
    {V : Set E} (hV : Convex ℝ V) (ell : E →L[ℝ] ℝ)
    {x y : E} (hx : x ∈ V) (hy : y ∈ V) (hx0 : ell x = 0) (hypos : 0 < ell y) :
    x ∈ closure (V ∩ ell ⁻¹' Ioi 0) := by
  have acW : openSegment ℝ x y ⊆ V ∩ ell ⁻¹' Ioi 0 := by
    rintro z ⟨a,b,ha,hb,hab,rfl⟩
    refine ⟨hV hx hy ha.le hb.le hab,?_⟩
    change 0 < ell (a • x + b • y)
    rw [map_add,map_smul,map_smul,hx0,smul_zero,zero_add]
    exact mul_pos hb hypos
  exact closure_mono acW (segment_subset_closure_openSegment (left_mem_segment ℝ x y))
theorem aaGP
    {X E : Type*} [Qb X] [Qc E] [Qe ℝ E]
    {O : Set X} (hO : IsOpen O) (H : Qa X E)
    (ell : E →L[ℝ] ℝ) (hcv : Convex ℝ H.target)
    (cW : ∀ x ∈ H.source, x ∈ frontier O ↔ ell (H x) = 0)
    {p : X} (hp : p ∈ frontier (closure O)) (hpH : p ∈ H.source) :
    ∀ x ∈ H.source, x ∈ frontier O → x ∈ frontier (closure O) := by
  let P := H.symm '' (H.target ∩ ell ⁻¹' Ioi 0)
  let N := H.symm '' (H.target ∩ ell ⁻¹' Iio 0)
  have hP : IsPreconnected P :=
    (hcv.inter ((convex_Ioi (0 : ℝ)).linear_preimage ell.toLinearMap)).isPreconnected.image
      H.symm (H.continuousOn_symm.mono inter_subset_left)
  have hN : IsPreconnected N :=
    (hcv.inter ((convex_Iio (0 : ℝ)).linear_preimage ell.toLinearMap)).isPreconnected.image
      H.symm (H.continuousOn_symm.mono inter_subset_left)
  have hPm (x : X) (hx : x ∈ H.source) : x ∈ P ↔ 0 < ell (H x) := by
    constructor
    · rintro ⟨y,hy,rfl⟩; rw [H.right_inv hy.1]; exact hy.2
    · intro ht; exact ⟨H x,⟨H.map_source hx,ht⟩,H.left_inv hx⟩
  have hNm (x : X) (hx : x ∈ H.source) : x ∈ N ↔ ell (H x) < 0 := by
    constructor
    · rintro ⟨y,hy,rfl⟩; rw [H.right_inv hy.1]; exact hy.2
    · intro ht; exact ⟨H x,⟨H.map_source hx,ht⟩,H.left_inv hx⟩
  have aLv : Disjoint (frontier O) P := by
    apply disjoint_left.mpr
    rintro x hx ⟨y,hy,rfl⟩
    have hh := (cW _ (H.map_target hy.1)).mp hx
    rw [H.right_inv hy.1] at hh
    exact (ne_of_gt hy.2) hh
  have coO : Disjoint (frontier O) N := by
    apply disjoint_left.mpr
    rintro x hx ⟨y,hy,rfl⟩
    have hh := (cW _ (H.map_target hy.1)).mp hx
    rw [H.right_inv hy.1] at hh
    exact (ne_of_lt hy.2) hh
  have hpO : p ∈ closure O := by simpa only [closure_closure] using hp.1
  have aKQ : p ∈ closure (closure O)ᶜ := by
    rw [closure_compl]
    exact hp.2
  obtain ⟨a,haH,haO⟩ := mem_closure_iff.mp hpO H.source H.open_source hpH
  obtain ⟨b,hbH,bLM⟩ := mem_closure_iff.mp aKQ H.source H.open_source hpH
  have hane : ell (H a) ≠ 0 := fun hh =>
    ((cW a haH).mpr hh).2 (hO.interior_eq.symm ▸ haO)
  have hbne : ell (H b) ≠ 0 := fun hh => bLM (frontier_subset_closure ((cW b hbH).mpr hh))
  have hout {T : Set X} (hc : IsPreconnected T) (hd : Disjoint (frontier O) T)
      (hb : b ∈ T) : T ⊆ (closure O)ᶜ := by
    apply hc.aTT isClosed_closure.isOpen_compl ?_ ⟨b,hb,bLM⟩
    rw [frontier_compl]
    exact hd.mono_left frontier_closure_subset
  have agN : (P ⊆ O ∧ N ⊆ (closure O)ᶜ) ∨ (N ⊆ O ∧ P ⊆ (closure O)ᶜ) := by
    rcases lt_or_gt_of_ne hane with ha | ha
    · have hNO := hN.aTT hO coO ⟨a,(hNm a haH).mpr ha,haO⟩
      have hbpos : 0 < ell (H b) := lt_of_le_of_ne (by
        by_contra hh
        exact bLM (subset_closure (hNO ((hNm b hbH).mpr (lt_of_not_ge hh))))) (Ne.symm hbne)
      exact Or.inr ⟨hNO,hout hP aLv ((hPm b hbH).mpr hbpos)⟩
    · have hPO := hP.aTT hO aLv ⟨a,(hPm a haH).mpr ha,haO⟩
      have bl4 : ell (H b) < 0 := lt_of_le_of_ne (by
        by_contra hh
        exact bLM (subset_closure (hPO ((hPm b hbH).mpr (lt_of_not_ge hh))))) hbne
      exact Or.inl ⟨hPO,hout hN coO ((hNm b hbH).mpr bl4)⟩
  have bIh : P.Nonempty := by
    rcases lt_or_gt_of_ne hane with ha | ha
    · rcases lt_or_gt_of_ne hbne with hb | hb
      · exact False.elim (bLM (subset_closure
          (hN.aTT hO coO ⟨a,(hNm a haH).mpr ha,haO⟩
            ((hNm b hbH).mpr hb))))
      · exact ⟨b,(hPm b hbH).mpr hb⟩
    · exact ⟨a,(hPm a haH).mpr ha⟩
  have bg0 : N.Nonempty := by
    rcases lt_or_gt_of_ne hane with ha | ha
    · exact ⟨a,(hNm a haH).mpr ha⟩
    · rcases lt_or_gt_of_ne hbne with hb | hb
      · exact ⟨b,(hNm b hbH).mpr hb⟩
      · exact False.elim (bLM (subset_closure
          (hP.aTT hO aLv ⟨a,(hPm a haH).mpr ha,haO⟩
            ((hPm b hbH).mpr hb))))
  intro x hx hf
  have hx0 := (cW x hx).mp hf
  have hxP : x ∈ closure P := by
    obtain ⟨_,y,hy,rfl⟩ := bIh
    have hh := qS5 hcv ell (H.map_source hx) hy.1 hx0 hy.2
    have hh' := mem_closure_image
      (H.continuousOn_symm.continuousAt (H.open_target.mem_nhds (H.map_source hx))) hh
    simpa only [H.left_inv hx] using hh'
  have hxN : x ∈ closure N := by
    obtain ⟨_,y,hy,rfl⟩ := bg0
    have hh := qS5 hcv (-ell) (H.map_source hx) hy.1
      (by simpa using hx0) (by exact neg_pos.mpr (show ell y < 0 from hy.2))
    have hh' := mem_closure_image
      (H.continuousOn_symm.continuousAt (H.open_target.mem_nhds (H.map_source hx))) hh
    have heq : H.target ∩ (-ell) ⁻¹' Ioi 0 = H.target ∩ ell ⁻¹' Iio 0 := by
      ext z
      simp
    rw [heq] at hh'
    simpa only [H.left_inv hx] using hh'
  rcases agN with h | h
  · exact ⟨subset_closure (closure_mono h.1 hxP),by
      have hh := closure_mono h.2 hxN
      rwa [closure_compl] at hh⟩
  · exact ⟨subset_closure (closure_mono h.1 hxN),by
      have hh := closure_mono h.2 hxP
      rwa [closure_compl] at hh⟩
theorem aaEU
    {X E : Type*} [Qb X] [PreconnectedSpace X]
    [Qc E] [Qe ℝ E]
    {O : Set X} (hO : IsOpen O) (hne : O.Nonempty) (kZ : closure O ≠ univ)
    (hconn : IsConnected (frontier O))
    (abp : ∀ x ∈ frontier O, ∃ H : Qa X E,
      x ∈ H.source ∧ ∃ ell : E →L[ℝ] ℝ, Convex ℝ H.target ∧
        ∀ y ∈ H.source, y ∈ frontier O ↔ ell (H y) = 0) :
    frontier (closure O) = frontier O := by
  let : ConnectedSpace (frontier O) := isConnected_iff_connectedSpace.mp hconn
  let F : Set (frontier O) := Subtype.val ⁻¹' frontier (closure O)
  have hFc : IsClosed F := isClosed_frontier.preimage continuous_subtype_val
  have hFo : IsOpen F := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨H,hxH,ell,hcv,cW⟩ := abp x x.property
    have hopen : IsOpen ((Subtype.val : frontier O → X) ⁻¹' H.source) :=
      H.open_source.preimage continuous_subtype_val
    apply Filter.mem_of_superset (hopen.mem_nhds hxH)
    intro y hy
    exact aaGP hO H ell hcv cW hx hxH y hy y.property
  have hFn : F.Nonempty := by
    obtain ⟨x,hx⟩ := nonempty_frontier_iff.mpr ⟨hne.mono subset_closure,kZ⟩
    exact ⟨⟨x,frontier_closure_subset hx⟩,hx⟩
  have hFu : F = univ := (isClopen_iff.mp ⟨hFc,hFo⟩).resolve_left hFn.ne_empty
  apply Subset.antisymm frontier_closure_subset
  intro x hx
  exact hFu.symm.subset (mem_univ (⟨x,hx⟩ : frontier O))
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "CY" => sphere (0 : Fin 2 → ℝ) 1
theorem oG.aaDq
    {X α κ : Type*} [MetricSpace X] [Fintype κ]
    {e : α → Qa X V3} {S : Set X}
    (s : oG e S)
    (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L] (hk : Fintype.card κ = 2)
    {A qA W : Set P2} {f : P2 → X}
    (hA : c8 P2 A qA)
    (hf : Qf f A) (hfi : InjOn f A)
    (hWA : W ⊆ A) (hW : IsConnected W)
    (kS : f '' A ∩ S = f '' W)
    (q : C(X,(κ → ℝ) ⧸ L.toAddSubgroup))
    {End Z B : Set X} (aFL : Qd End)
    (F : C(End,(κ → ℝ) ⧸ L.toAddSubgroup)) (hFi : Function.Injective F)
    (dgv : F.Homotopic (q.comp ⟨Subtype.val,continuous_subtype_val⟩))
    (dbD : range F = ((QuotientAddGroup.mk : (κ → ℝ) → (κ → ℝ) ⧸ L.toAddSubgroup) ''
      ball 0 (3/4))ᶜ)
    (hZE : Z ⊆ End) (hZS : Z ⊆ S ∪ f '' A)
    (H : (CY × unitInterval) ≃ₜ B) (hBE : B ⊆ End)
    (lP : ∀ y, (H (y,1) : X) ∈ Z)
    (v : C(CY,κ → ℝ)) (hvn : ∀ y, ‖v y‖ = (3/2 : ℝ))
    (hFB : ∀ z, F ⟨H z,hBE (H z).property⟩ =
      QuotientAddGroup.mk ((1 - (z.2 : ℝ)/2) • v z.1))
    (gamma delta : C(CY,Z))
    (kN : Function.Injective gamma) (hdelta : Function.Injective delta)
    {W' C0 C1 : Set Z} (hg : range gamma = W' ∪ C0) (hd : range delta = W' ∪ C1)
    (hC0 : C0 ⊆ range (fun y => (⟨H (y,1),lP y⟩ : Z)))
    (hC1 : C1 ⊆ range (fun y => (⟨H (y,1),lP y⟩ : Z)))
    (cGU : C0.Nonempty) (hne1 : C1.Nonempty)
    (hdiff : range gamma ≠ range delta) :
    ∃ O : Set End, IsOpen O ∧ Qd (closure O) ∧ IsSimplyConnected O ∧
      (frontier O = range (fun y => (⟨gamma y,hZE (gamma y).property⟩ : End)) ∨
       frontier O = range (fun y => (⟨delta y,hZE (delta y).property⟩ : End))) ∧
      Disjoint O (range (fun y => (⟨H (y,1),hBE (H (y,1)).property⟩ : End))) := by
  let : CompactSpace End := isCompact_iff_compactSpace.mp aFL
  obtain ⟨J,hJi,hJ,afyn,qRV⟩ := s.aaDr L
    hA hf hfi hWA hW kS q F hFi dgv hZE hZS H hBE lP v hvn hFB
  let inc : C(Z,End) := ⟨Set.inclusion hZE,continuous_inclusion _⟩
  let FZ := F.comp inc
  have hFZi : Function.Injective FZ := hFi.comp (Set.inclusion_injective hZE)
  have bz3 (z : Z) (hz : z ∈ C0) : ‖J z‖ = (3/4 : ℝ) := by
    obtain ⟨y,rfl⟩ := hC0 hz
    exact qRV y
  have eMP (z : Z) (hz : z ∈ C1) : ‖J z‖ = (3/4 : ℝ) := by
    obtain ⟨y,rfl⟩ := hC1 hz
    exact qRV y
  have kO (z : Z) : FZ z ∉
      (QuotientAddGroup.mk : (κ → ℝ) → (κ → ℝ) ⧸ L.toAddSubgroup) '' ball 0 (3/4) :=
    dbD.subset (mem_range_self (inc z))
  obtain ⟨U,hU,hK,hsc,cW,hdis⟩ := aaDt
    hk L FZ hFZi J hJi hJ gamma delta kN hdelta hg hd bz3 eMP cGU hne1 hdiff kO
  have hsub : closure U ⊆ range F := by
    rw [dbD]
    exact fun x hx => disjoint_left.mp hdis hx
  obtain ⟨O,ho,hko,f6Z,himage,hcl,hfo,_⟩ :=
    aaDu F hFi hU hsc hsub
  refine ⟨O,ho,hko,f6Z,?_,?_⟩
  · have hr (g : C(CY,Z)) : F '' range (fun y => (⟨g y,hZE (g y).property⟩ : End)) =
        range (FZ.comp g) := by
      rw [←Set.range_comp]
      rfl
    rcases cW with hh | hh
    · exact Or.inl (Set.image_injective.mpr hFi (hfo.trans (hh.trans (hr gamma).symm)))
    · exact Or.inr (Set.image_injective.mpr hFi (hfo.trans (hh.trans (hr delta).symm)))
  · have mIR : closure
        ((QuotientAddGroup.mk : (κ → ℝ) → (κ → ℝ) ⧸ L.toAddSubgroup) '' ball 0 (3/4)) ⊆ Uᶜ :=
      closure_minimal (fun x hx hu => disjoint_left.mp hdis (subset_closure hu) hx) hU.isClosed_compl
    apply disjoint_left.mpr
    rintro z hz ⟨y,rfl⟩
    have hval := hFB (y,1)
    norm_num at hval
    have hin : F ⟨H (y,1),hBE (H (y,1)).property⟩ ∈ U :=
      himage.subset (mem_image_of_mem F hz)
    rw [hval] at hin
    apply mIR ?_ hin
    apply mem_closure_image QuotientAddGroup.continuous_mk.continuousAt
    rw [closure_ball _ (by norm_num : (3/4 : ℝ) ≠ 0),mem_closedBall_zero_iff,
      norm_smul,Real.norm_eq_abs,hvn]
    norm_num
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY
theorem aaXS
    {E : Type*} [Qc E] [Qe ℝ E]
    {U : Set E} (hU : Qd (closure U)) {r : ℝ} (hr : 0 ≤ r)
    (cW : frontier U ⊆ closedBall (0 : E) r) :
    closure U ⊆ closedBall (0 : E) r := by
  intro x hx
  obtain ⟨y,hy,hmax⟩ := hU.exists_isMaxOn ⟨x,hx⟩ continuous_norm.continuousOn
  suffices bgC : ‖y‖ ≤ r by
    exact mem_closedBall_zero_iff.mpr ((hmax hx).trans bgC)
  by_contra hn
  have hry : r < ‖y‖ := lt_of_not_ge hn
  have hyn : 0 < ‖y‖ := hr.trans_lt hry
  have aB5 : y ∈ interior U := by
    by_contra h
    exact (not_le_of_gt hry) (mem_closedBall_zero_iff.mp (cW ⟨hy,h⟩))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp aB5)
  let δ : ℝ := ε / (2 * ‖y‖)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hyn)
  have aaXT : δ * ‖y‖ = ε / 2 := by
    dsimp [δ]
    field_simp
  have iJ : y + δ • y ∈ ball y ε := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos hδ,aaXT]
    linarith
  have hle := hmax (subset_closure (hball iJ))
  change ‖y + δ • y‖ ≤ ‖y‖ at hle
  have heq : y + δ • y = (1 + δ) • y := by rw [add_smul,one_smul]
  rw [heq,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < 1 + δ)] at hle
  nlinarith [mul_pos hδ hyn]
open Geometry
local notation "V3" => (Fin 3 → ℝ)
local notation "Sphere" => sphere (0 : V3) 1
local notation "Cube" => closedBall (0 : V3) 1
private theorem aaXU :
    c8 V3 (closedBall (0 : V3) 2) (frontier (closedBall (0 : V3) 2)) := by
  classical
  let A : Fin 3 ⊕ Fin 3 → V3 →ᵃ[ℝ] ℝ := fun i =>
    (bwR i).toAffineMap - AffineMap.const ℝ V3 2
  let H := Finset.univ.image A
  have hrep : closedBall (0 : V3) 2 = {x | ∀ a ∈ H, a x ≤ 0} := by
    ext x
    constructor
    · intro hx a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact sub_nonpos.mpr ((eg8 i x).trans
        (mem_closedBall_zero_iff.mp hx))
    · intro hx
      have hs (i : Fin 3 ⊕ Fin 3) : bwR i x ≤ 2 :=
        sub_nonpos.mp (hx (A i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩))
      apply mem_closedBall_zero_iff.mpr
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mpr
      intro i
      rw [Real.norm_eq_abs,abs_le]
      exact ⟨neg_le.mp (hs (Sum.inr i)),hs (Sum.inl i)⟩
  exact e11 (isCompact_closedBall _ _) H hrep
    ⟨0,ball_subset_interior_closedBall (mem_ball_self (by norm_num : (0 : ℝ) < 2))⟩
theorem oG.qSp
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {S B R : Set X} (s : oG e S) (b : adW e B R)
    (hSB : S ⊆ B) :
    ∃ D : Set X, D ⊆ B ∧ Nonempty (adW e D S) := by
  classical
  have hsS (x : V3) (hx : x ∈ Sphere) : s.map x ∈ S := by
    rw [s.map_eq ⟨x,hx⟩]
    exact (s.parametrization ⟨x,hx⟩).property
  have hbi : InjOn b.map Cube := by
    intro x hx y hy hxy
    rw [b.map_eq ⟨x,hx⟩,b.map_eq ⟨y,hy⟩] at hxy
    exact congrArg Subtype.val (b.parametrization.injective (Subtype.ext hxy))
  let q : V3 → V3 := fun x => if hx : x ∈ Sphere then
    b.parametrization.symm ⟨s.map x,hSB (hsS x hx)⟩ else 0
  have abR (x : Sphere) : q x =
      (b.parametrization.symm ⟨s.map x,hSB (hsS x x.property)⟩ : V3) := by
    simp only [q,dif_pos x.property]
  have dYr : MapsTo q Sphere Cube := by
    intro x hx
    rw [abR ⟨x,hx⟩]
    exact (b.parametrization.symm ⟨s.map x,hSB (hsS x hx)⟩).property
  have hvalue (x : V3) (hx : x ∈ Sphere) : b.map (q x) = s.map x := by
    rw [abR ⟨x,hx⟩,b.map_eq]
    exact congrArg Subtype.val (b.parametrization.apply_symm_apply _)
  have hqc : Qf q Sphere := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h := continuous_subtype_val.comp (b.parametrization.symm.continuous.comp
      (s.afd.continuousOn.domRestrict.subtype_mk
        (fun x => hSB (hsS x x.property))))
    convert h using 1
    funext x
    exact abR x
  obtain ⟨A,hA,hAS⟩ := a2d (ι := Fin 3)
  have hq : fF q Sphere := by
    rw [←hAS]
    exact b.afd.a4T he hbi A hA
      (hqc.mono hAS.subset) (fun x hx => dYr (hAS.subset hx))
      ((s.afd.restrict_finite A hA hAS.subset).congr
        (fun x hx => (hvalue x (hAS.subset hx)).symm))
  have hqi : InjOn q Sphere := by
    intro x hx y hy hxy
    have heq := congrArg b.map hxy
    rw [hvalue x hx,hvalue y hy,s.map_eq ⟨x,hx⟩,s.map_eq ⟨y,hy⟩] at heq
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext heq))
  have aEo : q '' Sphere ⊆ interior (closedBall (0 : V3) 2) := by
    rintro _ ⟨x,hx,rfl⟩
    apply ball_subset_interior_closedBall
    exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp (dYr hx)).trans_lt (by norm_num))
  obtain ⟨H,hH,_⟩ := hq.akI hqi
  have lC : ∃ G : (q '' Sphere) ≃ₜ frontier Cube, G.f8 := by
    rw [frontier_closedBall _ one_ne_zero]
    exact ⟨H.symm,hH.symm⟩
  obtain ⟨G,hG⟩ := lC
  obtain ⟨K,_,hK,hKC,_,_⟩ :=
    Set.c8.aN8
      aaXU
  obtain ⟨U,_,_,cW,hUC,hUB,_⟩ := hG.egB
    (isCompact_closedBall _ _) (convex_closedBall _ _)
    ⟨0,ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ (by simp) (by simp)
    (isCompact_closedBall _ _) (convex_closedBall _ _)
    ⟨0,ball_subset_interior_closedBall (mem_ball_self (by norm_num : (0 : ℝ) < 2))⟩
    aEo K hK hKC
  have mNJ : closure U ⊆ Cube :=
    aaXS
      ((isCompact_closedBall (0 : V3) 2).of_isClosed_subset isClosed_closure
        (hUC.trans interior_subset)) zero_le_one (by
          rw [cW]
          rintro _ ⟨x,hx,rfl⟩
          exact dYr hx)
  have wL : b.map '' (q '' Sphere) = S := by
    apply Subset.antisymm
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      rw [hvalue x hx]
      exact hsS x hx
    · intro x hx
      let y := s.parametrization.symm ⟨x,hx⟩
      refine ⟨q y,⟨y,y.property,rfl⟩,?_⟩
      rw [hvalue y y.property,s.map_eq y]
      exact congrArg Subtype.val (s.parametrization.apply_symm_apply ⟨x,hx⟩)
  have hball := bUI hUB
    (ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]))
    b.afd mNJ hbi
  rw [wL] at hball
  refine ⟨b.map '' closure U,?_,hball⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [b.map_eq ⟨x,mNJ hx⟩]
  exact (b.parametrization ⟨x,mNJ hx⟩).property
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Sphere" => sphere (0 : V3) 1
local notation "Annulus" => m9 8 1
theorem mFj
    {B : Set V3} (c : Annulus ≃ₜ B) (hc : c.f8)
    (hBS : B ⊆ Sphere) (p : Sphere) (hpB : (p : V3) ∉ B) :
    ∃ k : Bool → Set V3,
      (∀ b, c8 P2 (k b)
          ((fun z : Annulus => (c z : V3)) '' {z | depth 8 z = if b then 1 else -1}) ∧
        k b ⊆ Sphere ∧ k b ∩ B =
          (fun z : Annulus => (c z : V3)) '' {z | depth 8 z = if b then 1 else -1}) ∧
      Disjoint (k true) (k false) ∧ (k true ∪ k false) ∪ B = Sphere := by
  classical
  obtain ⟨h, hh, hch⟩ := hc
  have hBc : Qd B := by
    have him : h '' Annulus = B := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [← hch ⟨x, hx⟩]
        exact (c ⟨x, hx⟩).property
      · intro hy
        exact ⟨c.symm ⟨y, hy⟩, (c.symm ⟨y, hy⟩).property,
          (hch _).symm.trans (congrArg Subtype.val (c.apply_symm_apply _))⟩
    rw [← him]
    exact hh.isCompact.image_of_continuousOn hh.continuousOn
  obtain ⟨K, hK, hKs⟩ := a2d (ι := Fin 3)
  have aaW : Sphere = frontier (closedBall (0 : V3) 1) := by
    rw [frontier_closedBall _ one_ne_zero]
  obtain ⟨A, qA, hA, hAS, hBA, hpA, hopen⟩ :=
    K.egh hK
      (isCompact_closedBall (0 : V3) 1) (convex_closedBall (0 : V3) 1)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
      (hKs.trans aaW) (F := P2) (by simp [Module.finrank_prod])
      ⟨p, aaW.subset p.property⟩ hBc (hBS.trans aaW.subset) hpB
  rw [← aaW] at hAS
  obtain ⟨_, C, _, a3t, _, F, hF, frd⟩ := hA
  obtain ⟨f, hf, hFf⟩ := hF
  obtain ⟨g, hg, hGg⟩ := (show F.f8 from ⟨f, hf, hFf⟩).symm
  have hgf : LeftInvOn g f A := by
    intro x hx
    rw [← hFf ⟨x, hx⟩, ← hGg, F.symm_apply_apply]
  have hfg : LeftInvOn f g C := by
    intro x hx
    rw [← hGg ⟨x, hx⟩, ← hFf, F.apply_symm_apply]
  have hfC (x : V3) (hx : x ∈ A) : f x ∈ C := by
    rw [← hFf ⟨x, hx⟩]
    exact (F ⟨x, hx⟩).property
  have hgA (x : P2) (hx : x ∈ C) : g x ∈ A := by
    rw [← hGg ⟨x, hx⟩]
    exact (F.symm ⟨x, hx⟩).property
  have hhB (z : P2) (hz : z ∈ Annulus) : h z ∈ B := by
    rw [← hch ⟨z, hz⟩]
    exact (c ⟨z, hz⟩).property
  have hfh : fF (f ∘ h) Annulus :=
    hf.comp hh (fun x hx => (hBA (hhB x hx)).1)
  have iqE : InjOn (f ∘ h) Annulus := by
    intro x hx y hy hxy
    have hxy' := hgf.injOn (hBA (hhB x hx)).1 (hBA (hhB y hy)).1 hxy
    exact congrArg Subtype.val (c.injective (Subtype.ext
      ((hch ⟨x, hx⟩).trans (hxy'.trans (hch ⟨y, hy⟩).symm))))
  obtain ⟨e, he, heval⟩ := hfh.akI iqE
  have aas0 : (f ∘ h) '' Annulus = f '' B := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨h z, hhB z hz, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨c.symm ⟨x, hx⟩, (c.symm ⟨x, hx⟩).property, ?_⟩
      rw [Function.comp_apply, ← hch, c.apply_symm_apply]
  let e' := e.trans (Homeomorph.setCongr aas0)
  have he' : e'.f8 := by
    obtain ⟨z, hz, hev⟩ := he
    exact ⟨z, hz, hev⟩
  have kcY (z : Annulus) : (e' z : P2) = f (c z) :=
    (heval z).trans (congrArg f (hch z).symm)
  obtain ⟨m, n, P, I, reverse, hP, hPi, hI, hIi, ake, wD, o9, hinner, _⟩ :=
    _root_.dO.qOw
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (4 : ℝ) * 1 < 8) e' he'
  have hPB : P.boundary ℝ ⊆ f '' B := by
    rw [wD]
    intro x hx
    refine ⟨(P.aK1 hP hPi).1 hx, ?_⟩
    intro hxI
    exact (ake (subset_closure hxI)).1 hx
  have hBint : f '' B ⊆ interior C := by
    rintro _ ⟨x, hx, rfl⟩
    have hxA := hBA hx
    by_contra hn
    have hfr : f x ∈ frontier C := ⟨subset_closure (hfC x hxA.1), hn⟩
    apply hxA.2
    exact (frd ⟨x, hxA.1⟩).mpr (by rwa [hFf])
  have hPC : closure P.inside ⊆ interior C := P.c4B hP hPi
    a3t.interior (by
      rintro _ ⟨i, rfl⟩
      exact hBint (hPB (mem_iUnion.mpr ⟨i, left_mem_affineSegment ℝ _ _⟩)))
  have hIC : closure I.inside ⊆ C :=
    (ake.trans subset_closure).trans (hPC.trans interior_subset)
  have dXJ : closure P.inside ⊆ C := hPC.trans interior_subset
  let di : Set V3 := g '' closure I.inside
  let ri : Set V3 := g '' I.boundary ℝ
  let do' : Set V3 := g '' closure P.inside
  let ro : Set V3 := g '' P.boundary ℝ
  have hdi : c8 P2 di ri := by
    obtain ⟨J, hJ⟩ := I.d7h hI hIi
    have hgd : fF g (closure I.inside) := by
      rw [← hJ.aaN]
      exact hg.restrict J hJ.e0D (hJ.aaN.subset.trans hIC)
    exact (I.aK1 hI hIi).image hgd (hfg.injOn.mono hIC)
  have hdo : c8 P2 do' ro := by
    obtain ⟨J, hJ⟩ := P.d7h hP hPi
    have hgd : fF g (closure P.inside) := by
      rw [← hJ.aaN]
      exact hg.restrict J hJ.e0D (hJ.aaN.subset.trans dXJ)
    exact (P.aK1 hP hPi).image hgd (hfg.injOn.mono dXJ)
  have qOx : di ⊆ Sphere := by
    rintro _ ⟨x, hx, rfl⟩
    exact hAS (hgA x (hIC hx))
  have qOy : do' ⊆ A := by
    rintro _ ⟨x, hx, rfl⟩
    exact hgA x (dXJ hx)
  have mFk : do' ⊆ Sphere := qOy.trans hAS
  have aas1 (Q : Polygon P2 (n + 3)) (hQ : Q.vH)
      (hQi : Function.Injective Q) : closure Q.inside \ Q.boundary ℝ = Q.inside := by
    rw [closure_eq_self_union_frontier, Q.aDc hQ hQi]
    ext x
    simp only [mem_sdiff, mem_union]
    have hnot := fun hx : x ∈ Q.inside => hx.1
    tauto
  have lwH : di \ ri = g '' I.inside := by
    change g '' closure I.inside \ g '' I.boundary ℝ = _
    rw [← Set.InjOn.image_sdiff_subset (hfg.injOn.mono hIC)
      (I.aK1 hI hIi).1, aas1 I hI hIi]
  have hino : do' \ ro = g '' P.inside := by
    change g '' closure P.inside \ g '' P.boundary ℝ = _
    rw [← Set.InjOn.image_sdiff_subset (hfg.injOn.mono dXJ)
      (P.aK1 hP hPi).1]
    rw [closure_eq_self_union_frontier, P.aDc hP hPi]
    congr 1
    ext x
    have hnot := fun hx : x ∈ P.inside => hx.1
    simp only [mem_sdiff, mem_union]
    tauto
  have iNf : di ⊆ do' \ ro := by
    rw [hino]
    exact image_mono ake
  have hB : B = do' \ (di \ ri) := by
    have hgfB : g '' (f '' B) = B := by
      rw [image_image]
      exact (image_congr (fun x hx => hgf (hBA hx).1)).trans (image_id B)
    rw [← hgfB, wD, lwH]
    exact Set.InjOn.image_sdiff_subset (hfg.injOn.mono dXJ)
      (fun x hx => subset_closure (ake (subset_closure hx)))
  let e0E : Set V3 := Sphere \ (do' \ ro)
  have hext : c8 P2 e0E ro := by
    have h := K.gRf hK
      (isCompact_closedBall (0 : V3) 1) (convex_closedBall (0 : V3) 1)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
      (hKs.trans aaW) (by simp) hdo (mFk.trans aaW.subset)
      ⟨p, aaW.subset p.property, fun hx => hpA (qOy hx)⟩
    simpa only [← aaW, e0E] using h
  have hriB : ri ⊆ B := by
    rw [hB]
    intro x hx
    exact ⟨(iNf (hdi.1 hx)).1, fun h => h.2 hx⟩
  have hroB : ro ⊆ B := by
    rw [hB]
    intro x hx
    refine ⟨hdo.1 hx, ?_⟩
    intro h
    exact (iNf h.1).2 hx
  have hdiB : di ∩ B = ri := by
    rw [hB]
    ext x
    have hir := @hdi.1 x
    have hid := fun hx : x ∈ di => (iNf hx).1
    simp only [mem_inter_iff, mem_sdiff]
    tauto
  have aas7 : e0E ∩ B = ro := by
    rw [hB]
    ext x
    have hro := @hdo.1 x
    have hroS := fun hx : x ∈ ro => mFk (hdo.1 hx)
    have hri := fun hx : x ∈ di => (iNf hx).2
    simp only [e0E, mem_inter_iff, mem_sdiff]
    tauto
  have hdisjoint : Disjoint di e0E :=
    Set.disjoint_left.mpr (fun _ hx hy => hy.2 (iNf hx))
  have oL : (di ∪ e0E) ∪ B = Sphere := by
    rw [hB]
    ext x
    have hi := @qOx x
    have ho := @mFk x
    simp only [e0E, mem_union, mem_sdiff]
    tauto
  have qOz : ri = (fun z : Annulus => (c z : V3)) ''
      {z | depth 8 z = if reverse then -1 else 1} := by
    ext x
    constructor
    · intro hx
      let z := c.symm ⟨x, hriB hx⟩
      have hcz : (c z : V3) = x := congrArg Subtype.val (c.apply_symm_apply _)
      refine ⟨z, ?_, hcz⟩
      apply (hinner z).mp
      obtain ⟨y, hy, hyx⟩ := hx
      rw [kcY, hcz, ← hyx, hfg (hIC ((I.aK1 hI hIi).1 hy))]
      exact hy
    · rintro ⟨z, hz, rfl⟩
      have hi := (hinner z).mpr hz
      rw [kcY] at hi
      exact ⟨f (c z), hi, hgf (hBA (c z).property).1⟩
  have qOA : ro = (fun z : Annulus => (c z : V3)) ''
      {z | depth 8 z = if reverse then 1 else -1} := by
    ext x
    constructor
    · intro hx
      let z := c.symm ⟨x, hroB hx⟩
      have hcz : (c z : V3) = x := congrArg Subtype.val (c.apply_symm_apply _)
      refine ⟨z, ?_, hcz⟩
      apply (o9 z).mp
      obtain ⟨y, hy, hyx⟩ := hx
      rw [kcY, hcz, ← hyx, hfg (dXJ ((P.aK1 hP hPi).1 hy))]
      exact hy
    · rintro ⟨z, hz, rfl⟩
      have ho := (o9 z).mpr hz
      rw [kcY] at ho
      exact ⟨f (c z), ho, hgf (hBA (c z).property).1⟩
  let k : Bool → Set V3 := fun b => if b = reverse then e0E else di
  refine ⟨k, ?_, ?_, ?_⟩
  · intro b
    cases reverse <;> cases b <;> simp only [k, Bool.false_eq_true, Bool.true_eq_false,
      if_false, if_true] at * <;>
      first | exact ⟨qOA ▸ hext, sdiff_subset, aas7.trans qOA⟩ |
        exact ⟨qOz ▸ hdi, qOx, hdiB.trans qOz⟩
  · cases reverse <;> simp only [k, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true]
    · exact hdisjoint
    · exact hdisjoint.symm
  · cases reverse <;> simp only [k, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true]
    · exact oL
    · simpa only [union_comm e0E di] using oL
private noncomputable def mFl (β : ℝ) : P2 →ᴬ[ℝ] P2 :=
  (((1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap).prod
    ((β / 32) • ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
private theorem aas8 (β : ℝ) (z : P2) :
    mFl β z = (z.2 / 4, β / 32 * z.1) := by
  ext <;> simp [mFl] <;> ring
theorem aas9 {β : ℝ} (hβ : 0 < β)
    (φ : P2 → V3)
    (hφ : fF φ (Icc (-1 : ℝ) 1 ×ˢ Icc 0 β))
    (hφS : MapsTo φ (Icc (-1 : ℝ) 1 ×ˢ Icc 0 β) Sphere)
    (abD : ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 β,
      ∀ y ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 β,
      φ x = φ y ↔ x.1 = y.1 ∧
        (x.2 = y.2 ∨ (x.2 = 0 ∧ y.2 = β) ∨ (x.2 = β ∧ y.2 = 0))) :
    ∃ k : Bool → Set V3,
      (∀ b, c8 P2 (k b)
          ((fun t : ℝ => φ (if b then 1 / 4 else -1 / 4, t)) '' Icc 0 β) ∧
        k b ⊆ Sphere ∧
        k b ∩ (φ '' (Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc 0 β)) =
          (fun t : ℝ => φ (if b then 1 / 4 else -1 / 4, t)) '' Icc 0 β ∧
        Disjoint (k b) ((fun t : ℝ => φ (0, t)) '' Icc 0 β)) ∧
      Disjoint (k true) (k false) ∧
      (k true ∪ k false) ∪ (φ '' (Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc 0 β)) = Sphere := by
  classical
  let : Fact (0 < (4 * 8 : ℝ)) := ⟨by norm_num⟩
  let Cβ := mFl β
  have aMK (z : P2) : Cβ z = (z.2 / 4, β / 32 * z.1) :=
    aas8 β z
  have bvz : MapsTo Cβ (Icc 0 (4 * 8) ×ˢ Icc (-1) 1)
      (Icc (-1 : ℝ) 1 ×ˢ Icc 0 β) := by
    rintro ⟨s, u⟩ ⟨hs, hu⟩
    rw [aMK]
    refine ⟨⟨by dsimp; linarith [hu.1], by dsimp; linarith [hu.2]⟩,
      mul_nonneg (by positivity) hs.1, ?_⟩
    dsimp
    nlinarith [hs.2]
  have hC : fF Cβ (Icc 0 (4 * 8) ×ˢ Icc (-1) 1) := by
    have agg := (aa2 (by norm_num : (0 : ℝ) < 4 * 8)).prod
      (aa2 (by norm_num : (-1 : ℝ) < 1))
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJs, _⟩, _⟩, _⟩ := agg
    exact ⟨J, hJ, hJs, J.wY Cβ⟩
  have hψ : fF (φ ∘ Cβ) (Icc 0 (4 * 8) ×ˢ Icc (-1) 1) :=
    hφ.comp hC bvz
  have bPQ : ∀ x ∈ Icc 0 (4 * 8) ×ˢ Icc (-1) 1,
      ∀ y ∈ Icc 0 (4 * 8) ×ˢ Icc (-1) 1,
      (φ ∘ Cβ) x = (φ ∘ Cβ) y ↔ x.2 = y.2 ∧
        (x.1 : AddCircle (4 * 8 : ℝ)) = (y.1 : AddCircle (4 * 8 : ℝ)) := by
    intro x hx y hy
    have ht (s t : ℝ) : β / 32 * s = β / 32 * t ↔ s = t :=
      mul_right_inj' (by positivity)
    have hzero (s : ℝ) : β / 32 * s = 0 ↔ s = 0 := by
      simpa only [mul_zero] using ht s 0
    have j6 (s : ℝ) : β / 32 * s = β ↔ s = 4 * 8 := by
      have heq : β / 32 * (4 * 8) = β := by ring
      simpa only [heq] using ht s (4 * 8)
    rw [Function.comp_apply, Function.comp_apply, abD _ (bvz hx) _ (bvz hy),
      aMK, aMK, AddCircle.coR hx.1 hy.1]
    change x.2 / 4 = y.2 / 4 ∧
      (β / 32 * x.1 = β / 32 * y.1 ∨
        (β / 32 * x.1 = 0 ∧ β / 32 * y.1 = β) ∨
        (β / 32 * x.1 = β ∧ β / 32 * y.1 = 0)) ↔ _
    rw [div_left_inj' (by norm_num : (4 : ℝ) ≠ 0), ht, hzero, j6, j6, hzero]
  obtain ⟨c, hc, hci, p8, ahb⟩ :=
    _root_.dO.df9
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (4 : ℝ) * 1 < 8)
      (φ ∘ Cβ) hψ bPQ
  have hBS : (φ ∘ Cβ) '' (Icc 0 (4 * 8) ×ˢ Icc (-1) 1) ⊆ Sphere := by
    rintro _ ⟨z, hz, rfl⟩
    exact hφS (bvz hz)
  let p : Sphere := ⟨φ (1 / 2, 0), hφS ⟨by norm_num, ⟨le_rfl, hβ.le⟩⟩⟩
  have hpB : (p : V3) ∉ (φ ∘ Cβ) '' (Icc 0 (4 * 8) ×ˢ Icc (-1) 1) := by
    rintro ⟨z, hz, heq⟩
    have fO := ((abD _ (bvz hz) (1 / 2, 0)
      ⟨by norm_num, ⟨le_rfl, hβ.le⟩⟩).mp heq).1
    rw [aMK] at fO
    change z.2 / 4 = 1 / 2 at fO
    linarith [hz.2.2]
  obtain ⟨k, hk, hdisjoint, oL⟩ :=
    mFj c hc hBS p hpB
  have a8c : (φ ∘ Cβ) '' (Icc 0 (4 * 8) ×ˢ Icc (-1) 1) =
      φ '' (Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc 0 β) := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨Cβ z, ?_, rfl⟩
      rw [aMK]
      exact ⟨⟨by dsimp; linarith [hz.2.1], by dsimp; linarith [hz.2.2]⟩, (bvz hz).2⟩
    · rintro _ ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
      refine ⟨(32 * (t / β), 4 * u), ⟨⟨mul_nonneg (by norm_num) (div_nonneg ht.1 hβ.le), ?_⟩,
        ⟨by dsimp; linarith [hu.1], by dsimp; linarith [hu.2]⟩⟩, ?_⟩
      · have hb : t / β ≤ 1 := (div_le_one hβ).mpr ht.2
        dsimp
        nlinarith
      · change φ (Cβ _) = _
        rw [aMK]
        congr 1
        ext <;> dsimp <;> field_simp
  have agN (b : Bool) :
      (fun z : Annulus => (c z : V3)) '' {z | depth 8 z = if b then 1 else -1} =
        (fun t : ℝ => φ (if b then 1 / 4 else -1 / 4, t)) '' Icc 0 β := by
    have gvb := f5O hβ
      (fun z : P2 × ℝ => φ (z.1.1, z.2)) ((if b then 1 / 4 else -1 / 4), 0)
    change (fun s : ℝ => φ ((if b then 1 / 4 else -1 / 4), β / 32 * s)) '' Icc 0 (4 * 8) = _ at gvb
    rw [← gvb]
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨s, hs, hsz⟩ := a4R
        (by norm_num : (0 : ℝ) < 1) (by norm_num : (4 : ℝ) * 1 < 8) z
      refine ⟨s, hs, ?_⟩
      have hv := ahb z s hs hsz
      rw [Function.comp_apply, aMK] at hv
      change (c z : V3) = φ (depth 8 z / 4, β / 32 * s) at hv
      rw [hz] at hv
      cases b <;> norm_num at hv ⊢ <;> exact hv.symm
    · rintro _ ⟨s, hs, rfl⟩
      let u : Icc (-1 : ℝ) 1 := ⟨if b then 1 else -1, by cases b <;> norm_num⟩
      let z : Annulus := ⟨aen 8 (by norm_num) ((s : AddCircle (4 * 8 : ℝ)), u),
        _root_.dO.ax1 (by norm_num) (by norm_num) _ u⟩
      refine ⟨z, ?_, ?_⟩
      · change depth 8 (aen 8 (by norm_num) ((s : AddCircle (4 * 8 : ℝ)), (u : ℝ))) = _
        rw [bpu (by norm_num) (by cases b <;> norm_num [u])]
      · have hv := p8 s hs u
        rw [Function.comp_apply, aMK] at hv
        change (c z : V3) = φ ((u : ℝ) / 4, β / 32 * s) at hv
        cases b <;> norm_num [u] at hv ⊢ <;> exact hv
  refine ⟨k, ?_, hdisjoint, ?_⟩
  · intro b
    obtain ⟨hkb, hkS, hkB⟩ := hk b
    change k b ∩ ((φ ∘ Cβ) '' (Icc 0 (4 * 8) ×ˢ Icc (-1) 1)) = _ at hkB
    rw [agN] at hkb hkB
    rw [a8c] at hkB
    refine ⟨hkb, hkS, hkB, ?_⟩
    apply Set.disjoint_left.mpr
    rintro x hx ⟨t, ht, htx⟩
    have hxB : x ∈ φ '' (Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc 0 β) :=
      ⟨(0, t), ⟨by norm_num, ht⟩, htx⟩
    obtain ⟨s, hs, hsx⟩ := hkB.subset ⟨hx, hxB⟩
    have he := ((abD (if b then 1 / 4 else -1 / 4, s)
      ⟨by cases b <;> norm_num, hs⟩ (0, t) ⟨by norm_num, ht⟩).mp (hsx.trans htx.symm)).1
    cases b <;> norm_num at he
  · change (k true ∪ k false) ∪ ((φ ∘ Cβ) '' (Icc 0 (4 * 8) ×ˢ Icc (-1) 1)) = _ at oL
    rwa [a8c] at oL
theorem oG.aata
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {S : Set X}
    (s : oG e S) (Q : OpenPartialHomeomorph X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (J : SimplicialComplex ℝ V3) (hJ : J.faces.Finite) (hJQ : J.space ⊆ Q.target)
    {β : ℝ} (hβ : 0 < β) (σ : P2 × ℝ → V3)
    (hσ : fF σ (PoincareMT.aY.dO.oN ×ˢ Icc 0 β))
    (hσJ : MapsTo σ (PoincareMT.aY.dO.oN ×ˢ Icc 0 β) J.space)
    (hσS : ∀ z ∈ PoincareMT.aY.dO.oN ×ˢ Icc 0 β,
      z.1.2 = 0 → Q.symm (σ z) ∈ S)
    (abD : ∀ x ∈ PoincareMT.aY.dO.oN ×ˢ Icc 0 β,
      ∀ y ∈ PoincareMT.aY.dO.oN ×ˢ Icc 0 β,
      σ x = σ y ↔ x.1 = y.1 ∧
        (x.2 = y.2 ∨ (x.2 = 0 ∧ y.2 = β) ∨ (x.2 = β ∧ y.2 = 0))) :
    ∃ (φ : P2 → V3) (k : Bool → Set V3),
      fF φ (Icc (-1 : ℝ) 1 ×ˢ Icc 0 β) ∧
      MapsTo φ (Icc (-1 : ℝ) 1 ×ˢ Icc 0 β) Sphere ∧
      (∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 β, s.map (φ z) = Q.symm (σ ((z.1, 0), z.2))) ∧
      (∀ b,
        let r := (fun t : ℝ => φ (if b then 1 / 4 else -1 / 4, t)) '' Icc 0 β
        c8 P2 (k b) r ∧ k b ⊆ Sphere ∧
        c8 P2 (Sphere \ (k b \ r)) r ∧
        e5 e s.map (k b) ∧
        e5 e s.map (Sphere \ (k b \ r)) ∧
        s.map '' r = (fun t : ℝ => Q.symm (σ ((if b then 1 / 4 else -1 / 4, 0), t))) '' Icc 0 β ∧
        k b ∩ (φ '' (Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc 0 β)) = r ∧
        Disjoint (k b) ((fun t : ℝ => φ (0, t)) '' Icc 0 β)) ∧
      Disjoint (k true) (k false) ∧
      (k true ∪ k false) ∪ (φ '' (Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc 0 β)) = Sphere := by
  classical
  obtain ⟨P, hP, hPs, _, baD⟩ := s.dHM Q hQ J hJ hJQ
  obtain ⟨g, hg, hgS, hgi, hright, _, _⟩ :=
    s.kcy Q hQ J P hJ hJQ hP hPs
  let F := PoincareMT.aY.dO.avw (1 : Fin 2)
  have aos (z : P2) : F z = ((z.1, 0), z.2) := by
    simp [F, PoincareMT.aY.dO.aVY]
  have cfj : MapsTo F (Icc (-1 : ℝ) 1 ×ˢ Icc 0 β)
      (PoincareMT.aY.dO.oN ×ˢ Icc 0 β) :=
    fun _ hz => PoincareMT.aY.dO.aXB (1 : Fin 2) hz
  have iNg (z : P2) (hz : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 β) : σ (F z) ∈ P.space := by
    apply (baD _ (hσJ (cfj hz))).mp
    exact hσS _ (cfj hz) (by rw [aos])
  let φ : P2 → V3 := g ∘ σ ∘ F
  have hφ : fF φ (Icc (-1 : ℝ) 1 ×ˢ Icc 0 β) :=
    hg.comp (hσ.comp (PoincareMT.aY.dO.f5R hβ 1) cfj) iNg
  have hφS : MapsTo φ (Icc (-1 : ℝ) 1 ×ˢ Icc 0 β) Sphere :=
    fun _ hz => hgS (iNg _ hz)
  have egi (z : P2) (hz : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 β) :
      s.map (φ z) = Q.symm (σ ((z.1, 0), z.2)) := by
    change s.map (g (σ (F z))) = _
    rw [hright _ (iNg z hz), aos]
  have iNh : ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 β,
      ∀ y ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 β,
      φ x = φ y ↔ x.1 = y.1 ∧
        (x.2 = y.2 ∨ (x.2 = 0 ∧ y.2 = β) ∨ (x.2 = β ∧ y.2 = 0)) := by
    intro x hx y hy
    change g (σ (F x)) = g (σ (F y)) ↔ _
    rw [hgi.eq_iff (iNg x hx) (iNg y hy), abD _ (cfj hx) _ (cfj hy), aos, aos]
    simp only [Prod.mk.injEq, and_true]
  obtain ⟨k, hk, hdisjoint, oL⟩ := aas9 hβ φ hφ hφS iNh
  obtain ⟨K, hK, hKs⟩ := a2d (ι := Fin 3)
  have aaW : Sphere = frontier (closedBall (0 : V3) 1) := by
    rw [frontier_closedBall _ one_ne_zero]
  have hPL {d q : Set V3} (hd : c8 P2 d q) (hdS : d ⊆ Sphere) :
      e5 e s.map d := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨L, hL, hLs, _⟩, _⟩, _⟩ := hd
    rw [← hLs]
    exact s.afd.restrict_finite L hL (hLs.subset.trans hdS)
  refine ⟨φ, k, hφ, hφS, egi, ?_, hdisjoint, oL⟩
  intro b
  obtain ⟨hkb, hkS, hkB, gRg⟩ := hk b
  let r := (fun t : ℝ => φ (if b then 1 / 4 else -1 / 4, t)) '' Icc 0 β
  have hcomp : c8 P2 (Sphere \ (k b \ r)) r := by
    have h := K.gRf hK
      (isCompact_closedBall (0 : V3) 1) (convex_closedBall (0 : V3) 1)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
      (hKs.trans aaW) (by simp) hkb (hkS.trans aaW.subset)
      ⟨φ (0, 0), aaW.subset (hφS ⟨by norm_num, ⟨le_rfl, hβ.le⟩⟩), ?_⟩
    · simpa only [← aaW, r] using h
    · intro hx
      exact Set.disjoint_left.mp gRg hx ⟨0, ⟨le_rfl, hβ.le⟩, rfl⟩
  refine ⟨hkb, hkS, hcomp, hPL hkb hkS, hPL hcomp sdiff_subset, ?_, hkB, gRg⟩
  rw [image_image]
  apply image_congr
  intro t ht
  exact egi (if b then 1 / 4 else -1 / 4, t) ⟨by cases b <;> norm_num, ht⟩
end PoincareMT.aY
end
section
open Set Geometry Module
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aatF
    {E X ι κ : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdisjoint : Pairwise fun i j => Disjoint (S i) (S j))
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hgc : Qf g K.space)
    (hgi : InjOn g K.space) (hSV : Disjoint (⋃ i, S i) (g '' K.vertices))
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (alO : ∀ a ∈ K.faces, a.card = 2 →
      ((⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (k9 : ∀ i, ∀ a ∈ K.faces, a.card = 2 →
      apP e (S i) K g a)
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3) (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    {D : Set X} (hD : IsClosed D) (hSD : Disjoint (⋃ i, S i) D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (J P P₀ : SimplicialComplex ℝ V3)
      (H : aCl J.space P₀.space ε)
      (M G : SimplicialComplex ℝ V3) (dQ : X ≃ₜ X) (W : Set X),
      J.faces.Finite ∧ Convex ℝ J.space ∧
      convexHull ℝ (A '' (s : Set E)) ⊆ interior J.space ∧ J.space ⊆ Q.target ∧
      P.faces.Finite ∧ P.space = Q '' ((⋃ i, S i) ∩ Q.source) ∩ J.space ∧
      P₀.faces.Finite ∧ P₀.space ⊆ P.space ∧
      M.faces.Finite ∧ M.space = H.map 1 '' P.space ∧ M.space ⊆ J.space ∧
      (∀ a ∈ M.faces, a.card ≤ 3) ∧
      (∀ a ∈ M.faces,
        convexHull ℝ (a : Set V3) ⊆ P₀.space ∨
          affineSpan ℝ ((a : Set V3) ∪ A '' (s : Set E)) = ⊤ ∨
            Disjoint (intrinsicInterior ℝ (convexHull ℝ (a : Set V3)))
              (convexHull ℝ (A '' (s : Set E)))) ∧
      G.faces.Finite ∧ G.space = M.space ∩ convexHull ℝ (A '' (s : Set E)) ∧
      (∀ a ∈ G.faces, a.card ≤ 2) ∧
      Q.symm '' G.space = dQ '' (⋃ i, S i) ∩ (g '' convexHull ℝ (s : Set E)) ∧
      (∀ x ∈ Q.target, dQ (Q.symm x) = Q.symm (H.map 1 x)) ∧
      EqOn dQ id (Q.symm '' J.space)ᶜ ∧
      (∀ i j, (e i).symm.trans (dQ.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (dQ.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ x ∈ J.space, Q.symm x ∈ dQ '' (⋃ i, S i) ↔ x ∈ M.space) ∧
      IsOpen W ∧ D ⊆ W ∧
      (∀ a ∈ K.faces, a.card ≤ 3 → a ≠ s →
        g '' convexHull ℝ (a : Set E) ⊆ W) ∧
      EqOn dQ id W ∧ dQ '' (⋃ i, S i) ∩ W = (⋃ i, S i) ∩ W ∧
      (∀ i, ∀ a ∈ K.faces, a.card = 2 →
        apP e (dQ '' S i) K g a) ∧
      (Pairwise fun i j => Disjoint (dQ '' S i) (dQ '' S j)) ∧
      (∀ w (hwG : w ∈ G.vertices),
        w ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet ⟨w, hwG⟩).ncard = 2) ∧
      ∀ w ∈ M.space ∩ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))),
        ∀ O : Set V3, IsOpen O → w ∈ O →
          ∃ B : Qa V3 ((ℝ × ℝ) × ℝ),
            w ∈ B.source ∧ B.source ⊆ O ∧ B w = 0 ∧
            k7 B B.source ∧
            k7 B.symm B.target ∧
            (∀ x ∈ B.source, x ∈ M.space ↔ (B x).2 = 0) ∧
            ∀ x ∈ B.source,
              x ∈ convexHull ℝ (A '' (s : Set E)) ↔ (B x).1.1 = 0 := by
  classical
  obtain ⟨t, T, J, P, Z, Ω, L, bAn, ht3, hT, ht, hTs, hJ, hcv, hTJ, hJQ,
      hP, hPs, hPc, hPv, hPe, b9l, hZ, cW, hcover, _, bUD,
      hΩ, _, hZΩ, l7⟩ :=
    aasY S sS hdisjoint K g hgi hSV hs hs3
      (fun a ha _ ha2 => alO a ha ha2) (fun i a ha _ ha2 => k9 i a ha ha2)
      Q hQ A hmap hA
  have hPJ : P.space ⊆ J.space := by rw [hPs]; exact inter_subset_right
  have hlocal : ∀ x ∈ J.space, Q.symm x ∈ ⋃ i, S i ↔ x ∈ P.space := by
    intro x hxJ
    rw [hPs]
    constructor
    · intro hx
      exact ⟨⟨Q.symm x, ⟨hx, Q.map_target (hJQ hxJ)⟩,
        Q.right_inv (hJQ hxJ)⟩, hxJ⟩
    · rintro ⟨⟨y, hy, rfl⟩, _⟩
      simpa only [Q.left_inv hy.2] using hy.1
  have fq : intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E))) ⊆ Z := by
    intro x hx
    have hxt : x ∈ intrinsicFrontier ℝ (convexHull ℝ (t : Set V3)) := by
      simpa only [bAn, Finset.coe_image] using hx
    obtain ⟨v, hv, hxv⟩ := (T.indep ht).bYE
      (T.nonempty_of_mem_faces ht) x |>.mp hxt
    have hcard : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv, ht3]
    have n8 : t.erase v ∈ T.faces := T.down_closed ht (Finset.erase_subset _ _)
      (Finset.card_pos.mp (by omega))
    rw [b9l]
    exact Or.inl (mem_iUnion₂.mpr ⟨t.erase v, n8, mem_iUnion.mpr ⟨hcard, hxv⟩⟩)
  obtain ⟨C, hC, hZC, dA3, mFA, e0H⟩ :=
    qOO K hK g hgc hgi hs hs3
      Q A hmap hA J hJ hJQ hZ cW fq
  have iNq {x : V3} (hxC : x ∈ C) (hxt : x ∈ convexHull ℝ (t : Set V3)) : x ∈ Z := by
    have hxt' : x ∈ convexHull ℝ (A '' (s : Set E)) := by
      simpa only [bAn, Finset.coe_image] using hxt
    exact (e0H.subset ⟨hxC, hxt'⟩).1
  have aJM : ∀ x ∈ P.space ∩ C ∩ convexHull ℝ (t : Set V3),
      ∃ U : Set V3, IsOpen U ∧ x ∈ U ∧
        ∃ B : Finset (AffineSubspace ℝ V3),
          (∀ L ∈ B, finrank ℝ L.direction ≤ 1) ∧
          ∀ y ∈ P.space ∩ convexHull ℝ (t : Set V3) ∩ U, ∃ L ∈ B, y ∈ L :=
    fun x hx => hcover x ⟨⟨hx.1.1, iNq hx.1.2 hx.2⟩, hx.2⟩
  have hCΩ : P.space ∩ C ∩ convexHull ℝ (t : Set V3) ⊆ Ω :=
    fun x hx => hZΩ ⟨⟨hx.1.1, iNq hx.1.2 hx.2⟩, hx.2⟩
  obtain ⟨P₀, H, M, G, dQ, W₀, W₁, hP₀, aGq, hM, hMs, hMJ, hMc,
      hG, hGs, hGc, hW₀, gQY, bYJ, _, _, _, hpos, fsV, dHN, _,
      b28, bYB, ciI, hW₁, mFB, mFC, _, hdegree, ajv⟩ :=
    qMO e he Q hQ J P T hJ hP hT
      hcv hPJ hJQ hPc hPv hPe ht ht3 (by rw [← hTs]; exact hTJ)
      (⋃ i, S i) hlocal hD hSD hC dA3 aJM hΩ hCΩ L bUD
      (fun w hw hwJ => qOt S sS hdisjoint Q hQ J P hJ hJQ hPs hw hwJ)
      l7 hε
  have dH0 : convexHull ℝ (t : Set V3) = convexHull ℝ (A '' (s : Set E)) := by
    rw [bAn, Finset.coe_image]
  have adp : convexHull ℝ (A '' (s : Set E)) =
      (Q ∘ g) '' convexHull ℝ (s : Set E) :=
    (A.toAffineMap.image_convexHull _).symm.trans (image_congr hA).symm
  have dtf : convexHull ℝ (A '' (s : Set E)) ⊆ interior J.space := by
    rw [← dH0, ← hTs]
    exact hTJ
  have hGs' : G.space = M.space ∩ convexHull ℝ (A '' (s : Set E)) := by
    rw [hGs, dH0]
  have hpos' : ∀ a ∈ M.faces,
      convexHull ℝ (a : Set V3) ⊆ P₀.space ∨
        affineSpan ℝ ((a : Set V3) ∪ A '' (s : Set E)) = ⊤ ∨
          Disjoint (intrinsicInterior ℝ (convexHull ℝ (a : Set V3)))
            (convexHull ℝ (A '' (s : Set E))) := by
    simpa only [bAn, Finset.coe_image] using hpos
  have aar : Q.symm '' G.space = dQ '' (⋃ i, S i) ∩ (g '' convexHull ℝ (s : Set E)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hxM, hxt⟩ := hGs'.subset hx
      obtain ⟨z, hz, hzx⟩ := adp.subset hxt
      have hsymm : Q.symm x = g z := by
        rw [← hzx]
        exact Q.left_inv (hmap hz)
      exact ⟨(ciI x (hMJ hxM)).mpr hxM, ⟨z, hz, hsymm.symm⟩⟩
    · rintro ⟨hyS, z, hz, rfl⟩
      have hzt : Q (g z) ∈ convexHull ℝ (A '' (s : Set E)) :=
        adp.symm.subset ⟨z, hz, rfl⟩
      have hzJ := interior_subset (dtf hzt)
      refine ⟨Q (g z), hGs'.symm.subset ⟨?_, hzt⟩, Q.left_inv (hmap hz)⟩
      exact (ciI _ hzJ).mp (by simpa only [Q.left_inv (hmap hz)] using hyS)
  let W := (W₁ ∪ (Q.source ∩ Q ⁻¹' W₀)) ∪ (Q.symm '' J.space)ᶜ
  have mFD : IsClosed (Q.symm '' J.space) :=
    ((J.adC hJ).image_of_continuousOn
      (Q.symm.continuousOn.mono hJQ)).isClosed
  have hW : IsOpen W := (hW₁.union (Q.isOpen_inter_preimage hW₀)).union mFD.isOpen_compl
  have cD1 : EqOn dQ id W := by
    intro y hy
    rcases hy with (hy | ⟨hyQ, iMt⟩) | aoF
    · exact mFC hy
    · have h := fsV (Q y) (Q.map_source hyQ)
      simpa only [Q.left_inv hyQ, bYJ 1 iMt, id_eq] using h
    · exact dHN aoF
  have c4E : ∀ a ∈ K.faces, a.card ≤ 3 → a ≠ s →
      g '' convexHull ℝ (a : Set E) ⊆ W := by
    intro a ha ha3 hne y hy
    by_cases hyJ : y ∈ Q.symm '' J.space
    · obtain ⟨x, hxJ, rfl⟩ := hyJ
      refine Or.inl (Or.inr ⟨Q.map_target (hJQ hxJ), ?_⟩)
      change Q (Q.symm x) ∈ W₀
      rw [Q.right_inv (hJQ hxJ)]
      exact gQY (mFA ⟨hxJ, mem_iUnion₂.mpr ⟨a, ha, mem_iUnion.mpr ⟨ha3, mem_iUnion.mpr ⟨hne, hy⟩⟩⟩⟩)
    · exact Or.inr hyJ
  have heW : ∀ a ∈ K.faces, a.card ≤ 2 →
      g '' convexHull ℝ (a : Set E) ⊆ W := by
    intro a ha ha2
    exact c4E a ha (by omega) (fun heq => by subst a; omega)
  refine ⟨J, P, P₀, H, M, G, dQ, W, hJ, hcv, dtf, hJQ, hP, hPs,
    hP₀, aGq, hM, hMs, hMJ, hMc, hpos', hG, hGs', hGc, aar, fsV,
    dHN, b28, bYB, ciI, hW, mFB.trans (subset_union_left.trans subset_union_left),
    c4E, cD1, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨⟨y, hy, hyx⟩, hxW⟩
      have hyx' : y = x := dQ.injective (hyx.trans (cD1 hxW).symm)
      exact ⟨hyx' ▸ hy, hxW⟩
    · rintro ⟨hx, hxW⟩
      exact ⟨⟨x, hx, cD1 hxW⟩, hxW⟩
  · intro i a ha ha2
    apply (k9 i a ha ha2).eBn dQ hW.isClosed_compl
    · exact disjoint_left.mpr (fun x hx biI => hx (heW a ha ha2.le biI))
    · simpa only [compl_compl] using cD1
  · intro i j hij
    exact (hdisjoint hij).image dQ.injective.injOn (subset_univ _) (subset_univ _)
  · simpa only [dH0] using hdegree
  · rintro w ⟨hwM, hwt⟩ O hO hwO
    have egk : w ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set V3)) := by
      simpa only [dH0] using hwt
    obtain ⟨d, rim, hd, hdM, hwd, hopen⟩ :=
      aasG S sS hdisjoint
        Q hQ J P M hJ hJQ hPs H hMs hwM
        (dtf (intrinsicInterior_subset hwt))
    have h := J.qOP M G hJ hM hMJ hMc hG hGc hGs
      (by rw [dH0]; exact dtf) L bUD hwM egk
      (fun hwG => hdegree w hwG egk) hd hdM hwd hopen
      (ajv w ⟨hwM, egk⟩).1 (ajv w ⟨hwM, egk⟩).2 hO hwO
    simpa only [dH0] using h
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aasb
    {E X ι κ : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdisjoint : Pairwise fun i j => Disjoint (S i) (S j))
    (K : SimplicialComplex ℝ E) (g : E → X)
    (hgi : InjOn g K.space) (hSV : Disjoint (⋃ i, S i) (g '' K.vertices))
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (k9 : ∀ i, ∀ a ∈ K.faces, a ⊆ s → a.card = 2 →
      apP e (S i) K g a)
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3) (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    (J M G : SimplicialComplex ℝ V3)
    (hTJ : convexHull ℝ (A '' (s : Set E)) ⊆ interior J.space)
    (hJQ : J.space ⊆ Q.target)
    (hGs : G.space = M.space ∩ convexHull ℝ (A '' (s : Set E)))
    (dQ : X ≃ₜ X)
    (ciI : ∀ x ∈ J.space, Q.symm x ∈ dQ '' (⋃ i, S i) ↔ x ∈ M.space)
    {W : Set X} (hW : IsOpen W)
    (cLK : ∀ a ∈ K.faces, a ⊆ s → a.card = 2 →
      g '' convexHull ℝ (a : Set E) ⊆ W)
    (hagree : dQ '' (⋃ i, S i) ∩ W = (⋃ i, S i) ∩ W)
    {w : V3} (hw : w ∈ G.space ∩ intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E))))
    {O : Set V3} (hO : IsOpen O) (hwO : w ∈ O) :
    ∃ H : Qa V3 V3,
      H ∈ jz V3 ∧ w ∈ H.source ∧
      H.source ⊆ O ∩ interior J.space ∧ H w = 0 ∧
      (∀ x ∈ H.source, x ∈ M.space ↔ H x 1 = 0) ∧
      (∀ x ∈ H.source, x ∈ convexHull ℝ (A '' (s : Set E)) ↔
        H x 0 = 0 ∧ 0 ≤ H x 2) ∧
      ∀ x ∈ H.source, x ∈ G.space ↔ H x 0 = 0 ∧ H x 1 = 0 ∧ 0 ≤ H x 2 := by
  classical
  have hwM := (hGs.subset hw.1).1
  have hwt := (hGs.subset hw.1).2
  have hwJ : w ∈ interior J.space := hTJ hwt
  obtain ⟨a, ha, has, ha2, _, hwQ, dHW⟩ :=
    kcK K g hgi hs hs3 Q A hmap hA hw.2
  have hyW : Q.symm w ∈ W := cLK a ha has ha2 dHW
  have f59 : Q.symm w ∈ dQ '' (⋃ i, S i) := (ciI w (interior_subset hwJ)).mpr hwM
  have hyS : Q.symm w ∈ ⋃ i, S i := (hagree.subset ⟨f59, hyW⟩).1
  have kcP : Q.symm w ∉ g '' K.vertices := fun hv => disjoint_left.mp hSV hyS hv
  have caS : ∃ i, Q.symm w ∈ (e i).source := by
    obtain ⟨i, hyi⟩ := mem_iUnion.mp hyS
    let v := (sS i).parametrization.symm ⟨Q.symm w, hyi⟩
    have hvy : (sS i).map v = Q.symm w := by
      rw [(sS i).map_eq v]
      exact congrArg Subtype.val ((sS i).parametrization.apply_symm_apply ⟨Q.symm w, hyi⟩)
    obtain ⟨i, P, V, _, _, _, hvV, hVP, hPe, _⟩ := (sS i).afd.coordinates v
    exact ⟨i, hvy ▸ hPe (hVP (mem_image_of_mem Subtype.val hvV))⟩
  let U := O ∩ (interior J.space ∩ (Q.target ∩ Q.symm ⁻¹' W))
  have hU : IsOpen U := hO.inter (isOpen_interior.inter (Q.symm.isOpen_inter_preimage hW))
  have hwU : w ∈ U := ⟨hwO, hwJ, hwQ, hyW⟩
  obtain ⟨p, q, hpq, bgS⟩ := Finset.card_eq_two.mp ha2
  have hpqs : ({p, q} : Finset E) ⊆ s := bgS ▸ has
  obtain ⟨r, hr, hseq⟩ := Finset.exists_eq_insert_iff.mpr
    ⟨hpqs, by rw [Finset.card_pair hpq, hs3]⟩
  have hrp : r ≠ p := fun he => hr (he.symm ▸ Finset.mem_insert_self _ _)
  have hrq : r ≠ q := fun he => hr (he.symm ▸ Finset.mem_insert_of_mem
    (Finset.mem_singleton_self _))
  have n8 : ({r, p, q} : Finset E) ∈ K.faces := hseq ▸ hs
  have iM6 : (s : Set E) = {r, p, q} := by
    rw [← hseq, Finset.coe_insert, Finset.coe_pair]
  have hco : apP e (⋃ i, S i) K g {p, q} := by
    have h := qLc S sS hdisjoint K g a
      (fun i => k9 i a ha has ha2)
    exact bgS ▸ h
  have aasd : Q.symm w ∈ (⋃ i, S i) ∩ (g '' segment ℝ p q) := by
    refine ⟨hyS, ?_⟩
    simpa only [bgS, Finset.coe_pair, convexHull_pair] using dHW
  obtain ⟨H, hH, hwH, hHU, a92, hHS, hHT, _, _⟩ :=
    hco.aase hgi kcP hpq hrp hrq n8
      aasd caS Q hQ (Q.map_target hwQ) hU (by rwa [Q.right_inv hwQ])
  have ars (x : V3) (hx : x ∈ H.source) : x ∈ U := (hHU hx).1
  have aar (x : V3) (hx : x ∈ Q.target) :
      Q.symm x ∈ g '' convexHull ℝ (s : Set E) ↔
        x ∈ convexHull ℝ (A '' (s : Set E)) := by
    have himage : convexHull ℝ (A '' (s : Set E)) =
        (Q ∘ g) '' convexHull ℝ (s : Set E) :=
      (A.toAffineMap.image_convexHull _).symm.trans (image_congr hA).symm
    rw [himage]
    constructor
    · rintro ⟨z, hz, hzx⟩
      exact ⟨z, hz, by change Q (g z) = x; rw [hzx, Q.right_inv hx]⟩
    · rintro ⟨z, hz, hzx⟩
      exact ⟨z, hz, by rw [← hzx]; exact (Q.left_inv (hmap hz)).symm⟩
  have qOl (x : V3) (hx : x ∈ H.source) : x ∈ M.space ↔ H x 1 = 0 := by
    have hxU := ars x hx
    have hloc : Q.symm x ∈ dQ '' (⋃ i, S i) ↔ Q.symm x ∈ ⋃ i, S i := by
      exact ⟨fun h => (hagree.subset ⟨h, hxU.2.2.2⟩).1,
        fun h => (hagree.symm.subset ⟨h, hxU.2.2.2⟩).1⟩
    exact (ciI x (interior_subset hxU.2.1)).symm.trans (hloc.trans (hHS x hx))
  have adp (x : V3) (hx : x ∈ H.source) :
      x ∈ convexHull ℝ (A '' (s : Set E)) ↔ H x 0 = 0 ∧ 0 ≤ H x 2 := by
    rw [← aar x (hJQ (interior_subset (ars x hx).2.1)), iM6]
    exact hHT x hx
  refine ⟨H, hH, by simpa only [Q.right_inv hwQ] using hwH,
    fun x hx => ⟨(ars x hx).1, (ars x hx).2.1⟩,
    by simpa only [Q.right_inv hwQ] using a92, qOl, adp, ?_⟩
  intro x hx
  rw [hGs, mem_inter_iff, qOl x hx, adp x hx]
  tauto
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem aaQ4
    {X γ : Type*} [Qb X] [Finite γ]
    {B S : Set X} (hB : IsClosed B) (hS : IsClosed S) (hconn : IsConnected S)
    (P : γ → Set X) (hP : ∀ c, IsClosed (P c))
    (hdis : Pairwise fun c d => Disjoint (P c) (P d))
    (hcover : S ∩ B ⊆ ⋃ c, P c)
    (c : γ) (hne : (P c).Nonempty) (hcS : P c ⊆ S) (hcB : P c ⊆ B)
    (cW : Disjoint (P c) (frontier B)) :
    P c = S ∧ S ⊆ interior B := by
  classical
  have ey5 : P c ⊆ interior B := by
    intro x hx
    by_contra hn
    exact disjoint_left.mp cW hx ⟨hB.closure_eq.symm ▸ hcB hx,hn⟩
  let O := (S \ interior B) ∪ ⋃ d : {d : γ // d ≠ c}, P d
  have hO : IsClosed O :=
    (hS.sdiff isOpen_interior).union (isClosed_iUnion_of_finite fun d => hP d)
  have hsep : Disjoint (P c) O := by
    apply disjoint_left.mpr
    intro x hxc hxo
    rcases hxo with hxo | hxo
    · exact hxo.2 (ey5 hxc)
    · obtain ⟨d,hxd⟩ := mem_iUnion.mp hxo
      exact disjoint_left.mp (hdis d.property) hxd hxc
  have hSO : S ⊆ P c ∪ O := by
    intro x hx
    by_cases hxi : x ∈ interior B
    · obtain ⟨d,hxd⟩ := mem_iUnion.mp (hcover ⟨hx,interior_subset hxi⟩)
      by_cases hdc : d = c
      · exact Or.inl (hdc ▸ hxd)
      · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨d,hdc⟩,hxd⟩))
    · exact Or.inr (Or.inl ⟨hx,hxi⟩)
  have hSC : S ⊆ P c := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn.isPreconnected
      (P c) O (hP c) hO hSO
      (by rw [disjoint_iff_inter_eq_empty.mp hsep]; exact inter_empty S) with h | h
    · exact h
    · obtain ⟨x,hx⟩ := hne
      exact (disjoint_left.mp hsep hx (h (hcS hx))).elim
  exact ⟨Subset.antisymm hcS hSC,hSC.trans ey5⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaQL
    {X ι κ : Type*} [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    {B R : Set X} (b : adW e B R)
    (lU : ∃ i, S i ⊆ interior B) :
    ∃ i D, D ⊆ interior B ∧ Nonempty (adW e D (S i)) ∧
      Disjoint (interior D) (⋃ j, S j) ∧
      (interior D).Nonempty ∧
      ∀ x ∈ interior D,
        connectedComponentIn (⋃ j, S j)ᶜ x = interior D ∧
        closure (connectedComponentIn (⋃ j, S j)ᶜ x) = D := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  let inside (D : Set X) := Finset.univ.filter (fun i => S i ⊆ interior D)
  have hconn (i : κ) : IsConnected (S i) := isConnected_iff_connectedSpace.mpr
    ((sS i).parametrization.connectedSpace_iff.mp (isConnected_iff_connectedSpace.mp
      (isConnected_sphere (by simp) (0 : V3) zero_le_one)))
  have hex : ∃ m : ℕ, ∃ i D, Nonempty (adW e D (S i)) ∧
      D ⊆ interior B ∧ (inside D).card = m := by
    obtain ⟨i,hi⟩ := lU
    obtain ⟨D,hDB,hD⟩ := (sS i).mJ1 he b hi
    exact ⟨(inside D).card,i,D,hD,hDB,rfl⟩
  obtain ⟨i,D,⟨d⟩,hDB,hm⟩ := Nat.find_spec hex
  have aso : Disjoint (interior D) (⋃ j, S j) := by
    apply disjoint_left.mpr
    intro x hxD hxS
    obtain ⟨j,hxj⟩ := mem_iUnion.mp hxS
    have hji : j ≠ i := by
      rintro rfl
      exact (d.dH8.subset hxD).2 hxj
    have hjD : S j ⊆ interior D := (hconn j).isPreconnected.eBI
      (by rw [d.frontier_eq]; exact hdis hji) ⟨x,hxj,hxD⟩
    obtain ⟨D',qWJ,⟨d'⟩⟩ := (sS j).mJ1 he d hjD
    have hsub : inside D' ⊆ inside D := by
      intro k hk
      simp only [inside,Finset.mem_filter,Finset.mem_univ,true_and] at hk ⊢
      exact hk.trans (interior_subset.trans qWJ)
    have djN : j ∈ inside D := by simp [inside,hjD]
    have e88 : j ∉ inside D' := by
      simp only [inside,Finset.mem_filter,Finset.mem_univ,true_and]
      intro h
      obtain ⟨y,hy⟩ := (hconn j).nonempty
      exact (d'.dH8.subset (h hy)).2 hy
    have hlt : (inside D').card < (inside D).card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun h => e88 (h.symm ▸ djN)⟩)
    have hmin := Nat.find_min' hex
      (show ∃ k E, Nonempty (adW e E (S k)) ∧ E ⊆ interior B ∧
        (inside E).card = (inside D').card from
        ⟨j,D',⟨d'⟩,qWJ.trans (interior_subset.trans hDB),rfl⟩)
    omega
  have cfZ := d.cDZ
  refine ⟨i,D,hDB,⟨d⟩,aso,cfZ.nonempty,?_⟩
  intro x hx
  have atQ : x ∈ (⋃ j, S j)ᶜ := fun h => disjoint_left.mp aso hx h
  have hcc := isConnected_connectedComponentIn_iff.mpr atQ
  have aaQM : Disjoint (connectedComponentIn (⋃ j, S j)ᶜ x) (frontier D) := by
    rw [d.frontier_eq]
    apply disjoint_left.mpr
    intro y hy hyS
    exact (connectedComponentIn_subset _ _ hy) (mem_iUnion.mpr ⟨i,hyS⟩)
  have hccD : connectedComponentIn (⋃ j, S j)ᶜ x ⊆ interior D :=
    hcc.isPreconnected.eBI aaQM
      ⟨x,mem_connectedComponentIn atQ,hx⟩
  have hEq : connectedComponentIn (⋃ j, S j)ᶜ x = interior D :=
    Subset.antisymm hccD (cfZ.isPreconnected.subset_connectedComponentIn hx
      (fun y hy h => disjoint_left.mp aso hy h))
  exact ⟨hEq,by rw [hEq,d.aJn]⟩
end PoincareMT.aY
end
section
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem aaSC
    {X : Type*} [Qb X] [T2Space X]
    {S q : Set X} (D : Fin 2 → Set X)
    (hD : ∀ b, IsClosed (D b)) (oL : D 0 ∪ D 1 = S)
    (hinter : D 0 ∩ D 1 = q)
    {a : P2 → X} (ha : Qf a Ann) (haS : a '' Ann ⊆ S)
    (hnew : ∀ x ∈ Ann, a x ∈ q ↔ depth 8 x = 1) (hqA : q ⊆ a '' Ann) :
    ∃ b : Fin 2, a '' Ann ⊆ D b ∧
      (a '' Ann) ∩ D b.rev = q ∧
      (a '' Ann) \ q ⊆ D b \ q := by
  have himage : a '' (Ann \ {x | depth 8 x = 1}) = (a '' Ann) \ q := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx.1,rfl⟩,fun h => hx.2 ((hnew x hx.1).mp h)⟩
    · rintro ⟨⟨x,hx,rfl⟩,hn⟩
      exact ⟨x,⟨hx,fun h => hn ((hnew x hx).mpr h)⟩,rfl⟩
  have hconn : IsPreconnected ((a '' Ann) \ q) := by
    rw [←himage]
    have h := _root_.dO.qXi
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (4 : ℝ) * 1 < 8) true
    have h' : IsPreconnected (Ann \ {x | depth 8 x = 1}) := by simpa using h
    exact h'.image a (ha.mono sdiff_subset)
  have hcover : (a '' Ann) \ q ⊆ D 0 ∪ D 1 :=
    sdiff_subset.trans (haS.trans oL.symm.subset)
  have kO : ((a '' Ann) \ q) ∩ (D 0 ∩ D 1) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx,hx0,hx1⟩
    exact hx.2 (hinter.subset ⟨hx0,hx1⟩)
  have kH := isPreconnected_iff_subset_of_disjoint_closed.mp hconn
    (D 0) (D 1) (hD 0) (hD 1) hcover kO
  have hex : ∃ b : Fin 2, (a '' Ann) \ q ⊆ D b := by
    rcases kH with h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  obtain ⟨b,hb⟩ := hex
  have hint : D b ∩ D b.rev = q := by
    fin_cases b
    · simpa using hinter
    · simpa [inter_comm] using hinter
  have hqD : q ⊆ D b := hint.symm.subset.trans inter_subset_left
  have hA : a '' Ann ⊆ D b := by
    intro x hx
    by_cases hq : x ∈ q
    · exact hqD hq
    · exact hb ⟨hx,hq⟩
  refine ⟨b,hA,?_,fun x hx => ⟨hb hx,hx.2⟩⟩
  apply Subset.antisymm
  · exact fun x hx => hint.subset ⟨hA hx.1,hx.2⟩
  · exact fun x hx => ⟨hqA hx,(hint.symm.subset hx).2⟩
theorem oG.aaRr
    {X E F ι : Type*} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {e : ι → OpenPartialHomeomorph X V3} {S : Set X}
    (s : oG e S)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {g : E → X} (hg : e5 e g K.space) (hgi : InjOn g K.space)
    {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    {r : Set E} (hrT : r ⊆ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)))
    (d : Fin 2 → Set V3) {u : Set V3}
    (hd : ∀ b, c8 P2 (d b) u)
    (oL : d 0 ∪ d 1 = sphere (0 : V3) 1) (hinter : d 0 ∩ d 1 = u)
    {c q : Set F} {p : F → X} (hc : c8 P2 c q)
    (hp : e5 e p c) (hpi : InjOn p c)
    (bqY : (p '' c) ∩ S = p '' q) (lW : s.map '' u = p '' q)
    {a : P2 → X} (ha : e5 e a Ann) (hai : InjOn a Ann)
    (haS : a '' Ann ⊆ S)
    (hcap : p '' c ⊆ interior (g '' convexHull ℝ (t : Set E)))
    (haT : a '' Ann ⊆ g '' convexHull ℝ (t : Set E))
    (dfr : (a '' Ann) \ (g '' r) ⊆ interior (g '' convexHull ℝ (t : Set E)))
    (kS : (p '' c) ∩ (a '' Ann) = p '' q)
    (hinner : ∀ x ∈ Ann, a x ∈ p '' q ↔ depth 8 x = 1)
    (hrA : g '' r ⊆ a '' Ann) (hqA : p '' q ⊆ a '' Ann)
    (o9 : ∀ x ∈ Ann, a x ∈ g '' r ↔ depth 8 x = -1) :
    let C := (convexHull ℝ (t : Set E)) ∩ g ⁻¹' ((p '' c) ∪ (a '' Ann))
    ∃ (b : Fin 2) (raw : ∀ k, oG e ((s.map '' d k) ∪ (p '' c))),
      (∀ k, EqOn (raw k).map s.map (d k)) ∧
      (∀ k, (raw k).map '' d k.rev = p '' c) ∧
      a '' Ann ⊆ s.map '' d b ∧
      (a '' Ann) ∩ (s.map '' d b.rev) = p '' q ∧
      g '' r ⊆ s.map '' d b ∧ Disjoint (g '' r) (s.map '' d b.rev) ∧
      c8 P2 C r ∧
      C ∩ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) = r ∧
      g '' C = (p '' c) ∪ (a '' Ann) ∧
      g '' C ⊆ (s.map '' d b) ∪ (p '' c) ∧
      (g '' C) ∩ ((s.map '' d b.rev) ∪ (p '' c)) = p '' c := by
  obtain ⟨raw,z8,kfZ,aar,e0J,_,_,_,_⟩ :=
    s.qXj he d hd oL hinter hc hp hpi bqY lW
  have hdS (b : Fin 2) : d b ⊆ sphere (0 : V3) 1 := by
    fin_cases b
    · exact subset_union_left.trans oL.subset
    · exact subset_union_right.trans oL.subset
  have hclosed (b : Fin 2) : IsClosed (s.map '' d b) :=
    ((hd b).isCompact.image_of_continuousOn (s.afd.continuousOn.mono (hdS b))).isClosed
  obtain ⟨b,hA,abZ,_⟩ := aaSC
    (fun b => s.map '' d b) hclosed aar e0J ha.continuousOn haS hinner hqA
  have f7K : Disjoint (g '' r) (p '' q) := by
    apply disjoint_left.mpr
    intro x ajL aUm
    obtain ⟨y,hy,hxy⟩ := hrA ajL
    have h1 := (hinner y hy).mp (hxy.symm ▸ aUm)
    have hm1 := (o9 y hy).mp (hxy.symm ▸ ajL)
    linarith
  obtain ⟨hball,kZ,himage⟩ := aaSD
    he K hK hg hgi ht ht4 hrT hc hp hpi ha hai hcap haT dfr kS hinner hrA o9
  refine ⟨b,raw,z8,kfZ,hA,abZ,hrA.trans hA,?_,hball,kZ,himage,?_,?_⟩
  · apply disjoint_left.mpr
    intro x ajL bcD
    exact disjoint_left.mp f7K ajL (abZ.subset ⟨hrA ajL,bcD⟩)
  · rw [himage]
    intro x hx
    exact hx.elim Or.inr (fun h => Or.inl (hA h))
  · rw [himage]
    apply Subset.antisymm
    · rintro x ⟨hxc | hxa,hxo | mL7⟩
      · exact hxc
      · exact hxc
      · exact image_mono hc.1 (abZ.subset ⟨hxa,hxo⟩)
      · exact mL7
    · intro x hx
      exact ⟨Or.inl hx,Or.inr hx⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "Source" => SProd.sprod Disk (Icc (-1 : ℝ) 1)
theorem aaSz
    {X E ι : Type*} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {e : ι → OpenPartialHomeomorph X V3} {R S : Set X} {j : V2 → X}
    (P : uY e R j) (s : oG e S)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {g : E → X} (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hP : MapsTo P.map Source (g '' K.space)) (hS : S ⊆ g '' K.space)
    (k q : Bool → Set V3)
    (hk : ∀ b, c8 (ℝ × ℝ) (k b) (q b) ∧ k b ⊆ Sphere ∧
      s.map '' q b = P.aw0 b ∧ (s.map '' k b) ∩ P.wR = s.map '' q b) :
    ∃ f : V2 × ℝ → E, fF f Source ∧ InjOn f Source ∧
      MapsTo f Source K.space ∧ (∀ z ∈ Source, g (f z) = P.map z) ∧
      (∀ A : Set (V2 × ℝ), A ⊆ Source → f '' A = K.space ∩ g ⁻¹' (P.map '' A)) ∧
      ∀ b : Bool,
        let D := K.space ∩ g ⁻¹' (s.map '' k b)
        let r := K.space ∩ g ⁻¹' (s.map '' q b)
        let I := if b then Icc (0 : ℝ) (1/2) else Icc (-(1/2 : ℝ)) 0
        let t := if b then (1/2 : ℝ) else -(1/2)
        let C := (Disk ×ˢ {(0 : ℝ)}) ∪ (Rim ×ˢ I)
        c8 V2 D r ∧ g '' D = s.map '' k b ∧ g '' r = P.aw0 b ∧
          ∃ H : (D ∪ f '' C : Set E) ≃ₜ (D ∪ f '' (Disk ×ˢ {t}) : Set E),
            H.f8 ∧ (∀ x : D, (H ⟨x,Or.inl x.property⟩ : E) = x) ∧
              (∀ x : (D ∪ f '' C : Set E), (H x : E) ∈ D ↔ (x : E) ∈ D) := by
  obtain ⟨f,hf,hfi,hfK,hfg,o7,bxN⟩ :=
    P.aaTc he K hK hg hgi hP
  refine ⟨f,hf,hfi,hfK,hfg,o7,?_⟩
  intro b
  let D := K.space ∩ g ⁻¹' (s.map '' k b)
  let r := K.space ∩ g ⁻¹' (s.map '' q b)
  have hsi : InjOn s.map Sphere := by
    intro x hx y hy hxy
    rw [s.map_eq ⟨x,hx⟩,s.map_eq ⟨y,hy⟩] at hxy
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hxy))
  have himage (a : Set V3) (ha : a ⊆ Sphere) :
      g '' (K.space ∩ g ⁻¹' (s.map '' a)) = s.map '' a := by
    rw [image_inter_preimage]
    apply inter_eq_right.mpr
    rintro _ ⟨x,hx,rfl⟩
    apply hS
    rw [s.map_eq ⟨x,ha hx⟩]
    exact (s.parametrization ⟨x,ha hx⟩).property
  have egc : g '' D = s.map '' k b := himage _ (hk b).2.1
  have aNN : g '' r = s.map '' q b := himage _ ((hk b).1.1.trans (hk b).2.1)
  have bhZ : e5 e s.map (k b) := by
    obtain ⟨A,_,hA,hAs,_,_⟩ := (hk b).1.aN8
    rw [←hAs]
    exact s.afd.restrict_finite A hA (hAs.subset.trans (hk b).2.1)
  have hD : c8 V2 D r :=
    mLU he K hK hg hgi inter_subset_left
      inter_subset_left ((hk b).1.blH (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm)
      bhZ (hsi.mono (hk b).2.1) egc.symm aNN.symm
  refine ⟨hD,egc,aNN.trans (hk b).2.2.1,?_⟩
  apply bxN b D r hD inter_subset_left
  rw [egc,(hk b).2.2.2,(hk b).2.2.1]
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem uY.achv
    (P : uY e R j) (hR : Qd R) (he : j3 e R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw))
    {t : ℝ} (ht : t ∈ ({-(1 / 2 : ℝ), 1 / 2} : Set ℝ)) (z : D) :
    ∃ (H : Qa X C3) (ε : ℝ),
      (ε = 1 ∨ ε = -1) ∧ P.slice t z ∈ H.source ∧ H (P.slice t z) = 0 ∧
      (∀ i,
        k7 ((e i).symm.trans H) ((e i).symm.trans H).source ∧
        k7 (H.symm.trans (e i)) (H.symm.trans (e i)).source) ∧
      ((H.source ⊆ interior R ∧
        (∀ x ∈ H.source, x ∈ P.vY ↔ 0 ≤ ε * (H x).2) ∧
        ∀ x ∈ H.source, x ∈ P.slice t '' D ↔ (H x).2 = 0) ∨
       ((∀ x ∈ H.source, x ∈ R ↔ 0 ≤ (H x).1.1) ∧
        (∀ x ∈ H.source, x ∈ P.vY ↔
          0 ≤ (H x).1.1 ∧ 0 ≤ ε * (H x).2) ∧
        ∀ x ∈ H.source, x ∈ P.slice t '' D ↔ 0 ≤ (H x).1.1 ∧ (H x).2 = 0)) := by
  have ht' : t = -(1 / 2 : ℝ) ∨ t = 1 / 2 := ht
  have htI : t ∈ I := by rcases ht' with h | h <;> rw [h] <;> norm_num
  have huI : -t ∈ I := by rcases ht' with h | h <;> rw [h] <;> norm_num
  have htu : t ≠ -t := by rcases ht' with h | h <;> rw [h] <;> norm_num
  obtain ⟨H, hzH, hHz, hcv, hdis, lV, hpair⟩ :=
    P.achw he htI huI htu z
  have hmarks : ({-(1 / 2 : ℝ), 1 / 2} : Set ℝ) = {t} ∪ {-t} := by
    rcases ht' with h | h <;> rw [h] <;> ext r <;> norm_num [or_comm]
  have rP : P.agy = (P.slice t '' D) ∪ (P.slice (-t) '' D) := by
    change P.map '' (D ×ˢ ({-(1 / 2 : ℝ), 1 / 2} : Set ℝ)) = _
    rw [hmarks, prod_union, image_union, ← P.d6S t, ← P.d6S (-t)]
  have hlocal (x : X) (hx : x ∈ H.source) :
      x ∈ P.agy ↔ x ∈ P.slice t '' D := by
    rw [rP]
    exact or_iff_left (fun hy => disjoint_left.mp hdis hx hy)
  have hpR : P.slice t z ∈ R := P.ke4 htI z.property
  have ah0 : (⟨P.slice t z, hpR⟩ : R) ∈
      frontier ((Subtype.val : R → X) ⁻¹' P.vY) := by
    rw [P.ndd hopen]
    exact rP.symm.subset (Or.inl ⟨z, z.property, rfl⟩)
  have hK : IsClosed ((Subtype.val : R → X) ⁻¹' P.vY) :=
    (P.a9y hR hopen).1.isClosed.preimage continuous_subtype_val
  have ao3 (M : Set C3) (himage : H.IsImage R M)
      (hconvex : Convex ℝ (H.target ∩ M))
      (cW : ∀ x : R, (x : X) ∈ H.source →
        (x ∈ frontier ((Subtype.val : R → X) ⁻¹' P.vY) ↔ (H x).2 = 0)) :
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        ∀ x ∈ H.source, x ∈ P.vY ↔ x ∈ R ∧ 0 ≤ ε * (H x).2 := by
    rcases mLf sdiff_subset hK
        (P.achx hR he hopen) ah0 H hzH
        himage hconvex cW with h | h
    · exact ⟨1, Or.inl rfl, by simpa only [one_mul, uY.vY] using h⟩
    · exact ⟨-1, Or.inr rfl, by
        simpa only [neg_one_mul, neg_nonneg, uY.vY] using h⟩
  rcases hpair with ⟨lU, hcap⟩ | ⟨wD, hcap⟩
  · have himage : H.IsImage R univ := by
      intro x hx
      exact ⟨fun _ => interior_subset (lU hx), fun _ => mem_univ _⟩
    have hconvex : Convex ℝ (H.target ∩ (univ : Set C3)) := by
      simpa only [inter_univ] using hcv
    have cW : ∀ x : R, (x : X) ∈ H.source →
        (x ∈ frontier ((Subtype.val : R → X) ⁻¹' P.vY) ↔ (H x).2 = 0) := by
      intro x hx
      rw [P.ndd hopen]
      exact (hlocal x hx).trans (hcap x hx)
    obtain ⟨ε, hε, kH⟩ := ao3 univ himage hconvex cW
    refine ⟨H, ε, hε, hzH, hHz, lV, Or.inl ⟨lU, ?_, hcap⟩⟩
    intro x hx
    exact (kH x hx).trans (and_iff_right (interior_subset (lU hx)))
  · let a : C3 →ₗ[ℝ] ℝ :=
      (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)
    let M : Set C3 := {y | 0 ≤ y.1.1}
    have himage : H.IsImage R M := fun _ hx => (wD _ hx).symm
    have hconvex : Convex ℝ (H.target ∩ M) :=
      hcv.inter ((convex_Ici (0 : ℝ)).linear_preimage a)
    have cW : ∀ x : R, (x : X) ∈ H.source →
        (x ∈ frontier ((Subtype.val : R → X) ⁻¹' P.vY) ↔ (H x).2 = 0) := by
      intro x hx
      rw [P.ndd hopen]
      exact ((hlocal x hx).trans (hcap x hx)).trans
        (and_iff_right ((wD x hx).mp x.property))
    obtain ⟨ε, hε, kH⟩ := ao3 M himage hconvex cW
    refine ⟨H, ε, hε, hzH, hHz, lV, Or.inr ⟨wD, ?_, hcap⟩⟩
    intro x hx
    exact (kH x hx).trans ((wD x hx).and Iff.rfl)
end PoincareMT.aY
end
section
open Set Geometry
open scoped Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "R0" => p7 (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
theorem abZZ {ι κ : Type*}
    {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (w : C(X0, ℝ))
    (hw : ∀ i, k7 (w ∘ (e i).symm) (e i).target) :
    let g : C(X0, X0) := ⟨fun x => bzv (w x, q5 phi x),
      bzv.continuous.comp (w.continuous.prodMk
        (q5 phi).continuous)⟩
    aa8 e d (bNH g) := by
  intro g
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  have hempty : aIT e d (bNH g) ∅ :=
    jw.congr_mono isOpen_empty (empty_subset _) (fun _ hx => hx.elim)
  apply ejj (E := V3) e d
    (bNH g) hempty
  intro x _
  obtain ⟨i, j, K, V, f, hK, hV, hxV, _, hVi, hVK, hKt, _, _, _⟩ :=
    jw.coordinates x (mem_univ x)
  let q : V3 → R0 := fun z =>
    ⟨(e i).symm z, br7.symm.subset (mem_univ _)⟩
  have hq : ContinuousOn q K.space :=
    Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
      ((e i).symm.continuousOn.mono hKt)
  have hi : Topology.IsEmbedding (fun z : K.space => (e i).symm z) :=
    (e i).symm.isEmbedding_restrict.comp (Topology.IsEmbedding.inclusion hKt)
  have hiq : Topology.IsEmbedding (fun z : K.space => q z) :=
    hi.codRestrict R0 (fun _ => br7.symm.subset (mem_univ _))
  have hxK : e i x ∈ K.space := hVK ⟨x, hxV, rfl⟩
  let z : K.space := ⟨e i x, hxK⟩
  have hqz : q z = x := Subtype.ext ((e i).left_inv (hVi hxV))
  have cpi : V ⊆ range (fun z : K.space => q z) := by
    intro y hy
    exact ⟨⟨e i y, hVK ⟨y, hy, rfl⟩⟩, Subtype.ext ((e i).left_inv (hVi hy))⟩
  have akv : e5 e (fun z => (q z : X0)) K.space :=
    cwN K hK
      ((K.wY (ContinuousAffineMap.id ℝ V3)).afb hK) i hKt
  have h₀ := jw.cWY K hK akv
  have hwq := akv.aQN K hK hw
  have hg : e5 d (fun z => g (q z)) K.space :=
    hd.m9q h₀ hwq
  exact ⟨K, q, z, hK, hq, hiq, hqz,
    Filter.mem_of_superset (hV.mem_nhds hxV) cpi, akv, hg⟩
end PoincareMT.aY
end
section
open Set Geometry SignType
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
theorem ab0y
    (p q : (T.marked 2).vertices) {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) (hscard : s.card = 2)
    (hps : (p : T.index → ℝ × V3) ∈ s) (hqs : (q : T.index → ℝ × V3) ∈ s) :
    EqOn (fun x => sign (T.height p x)) (fun x => sign (T.height q x))
      (T.ad3 s) := by
  obtain ⟨hn, hp, t, ht, u, hu, v, hv, hst, htc, htu, htv,
    huc, hvc, gbZ, gb0, hun, hvp⟩ := T.ab0z p hps hs hscard
  have hball := T.e3Y p hps hs hscard
  have knd : u.centroid ℝ id ∈ convexHull ℝ (u : Set (T.index → ℝ × V3)) :=
    u.centroid_mem_convexHull (T.ambient.nonempty_of_mem_faces hu)
  have eEa : v.centroid ℝ id ∈ convexHull ℝ (v : Set (T.index → ℝ × V3)) :=
    v.centroid_mem_convexHull (T.ambient.nonempty_of_mem_faces hv)
  have heu : sign (T.height p (u.centroid ℝ id)) =
      sign (T.height q (u.centroid ℝ id)) :=
    T.m9o p q ht htc (hst hps) (hst hqs) hu huc htu knd
  have hev : sign (T.height p (v.centroid ℝ id)) =
      sign (T.height q (v.centroid ℝ id)) :=
    T.m9o p q ht htc (hst hps) (hst hqs) hv hvc htv eEa
  have hqu : T.height q (u.centroid ℝ id) < 0 :=
    sign_eq_neg_one_iff.mp (heu.symm.trans (sign_eq_neg_one_iff.mpr hun))
  have hqv : 0 < T.height q (v.centroid ℝ id) :=
    sign_eq_one_iff.mp (hev.symm.trans (sign_eq_one_iff.mpr hvp))
  have hpos : MapsTo (T.height q)
      (T.ad3 s ∩ {x | 0 ≤ T.height p x}) (Ici 0) := by
    apply hp.eDH (T.height q)
      ((T.dZP q hqs).mono inter_subset_left)
    · intro x hx
      exact Or.inl ⟨hx.1.1,
        (T.cpQ q hqs hx.1.1).mp hx.2⟩
    · exact ⟨v.centroid ℝ id, ⟨hball.1 gb0, hvp.le⟩, hqv⟩
  have hneg : MapsTo (T.height q)
      (T.ad3 s ∩ {x | T.height p x ≤ 0}) (Iic 0) := by
    apply hn.eiE (T.height q)
      ((T.dZP q hqs).mono inter_subset_left)
    · intro x hx
      exact Or.inr ⟨hx.1.1,
        (T.cpQ q hqs hx.1.1).mp hx.2⟩
    · exact ⟨u.centroid ℝ id, ⟨hball.1 gbZ, hun.le⟩, hqu⟩
  intro x hx
  change sign (T.height p x) = sign (T.height q x)
  have hzero : T.height p x = 0 ↔ T.height q x = 0 :=
    (T.cpQ p hps hx).trans
      (T.cpQ q hqs hx).symm
  rcases lt_trichotomy (T.height p x) 0 with hlt | heq | hgt
  · have a7I : T.height q x ≠ 0 := fun h => (ne_of_lt hlt) (hzero.mpr h)
    have rp4 : T.height q x < 0 := lt_of_le_of_ne (hneg ⟨hx, hlt.le⟩) a7I
    exact (sign_eq_neg_one_iff.mpr hlt).trans (sign_eq_neg_one_iff.mpr rp4).symm
  · rw [heq, hzero.mp heq]
  · have a7I : T.height q x ≠ 0 := fun h => (ne_of_gt hgt) (hzero.mpr h)
    have hqgt : 0 < T.height q x :=
      lt_of_le_of_ne (hpos ⟨hx, hgt.le⟩) (Ne.symm a7I)
    exact (sign_eq_one_iff.mpr hgt).trans (sign_eq_one_iff.mpr hqgt).symm
end PoincareMT.aY.aoJ
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "L" => afI (Fin 1)
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "R" => p7 (Fin 2) (Fin 1) L
local notation "H0" => abh (Fin 2) (Fin 1) L
local notation "B0" => agD (Fin 2) (Fin 1) L
local notation "p" => (4 * (128 : ℝ))
theorem ab0q {α β : Type*}
    {e : α → Qa X V3}
    {d : β → Qa X V3} {j : V2 → X}
    (P : uY e R j)
    (hd : aex (Fin 2) (Fin 1) L d) (he : j3 e R)
    {a : ℝ} (ha : 0 < a) (o8 : a / 2 < p - a / 2)
    (H : (D ×ˢ Icc (a / 2) (p - a / 2) : Set E) ≃ₜ P.vY)
    (u : E → X) (hu : e5 e u (D ×ˢ Icc (a / 2) (p - a / 2)))
    (hvalue : ∀ z : (D ×ˢ Icc (a / 2) (p - a / 2) : Set E), u z = (H z : X))
    (jG : ∀ z ∈ D, u (z, a / 2) = P.map (z, 1 / 2))
    (j4 : ∀ z ∈ D, u (z, p - a / 2) = P.map (z, -(1 / 2)))
    (hmark : ∀ z ∈ Q, ∀ t ∈ I,
      P.map (z, t) = aFE (z, a * t))
    (ahi : ∀ z ∈ Q, ∀ t ∈ Icc (a / 2) (p - a / 2),
      u (z, t) = aFE (z, t))
    (hcover : P.wR ∪ P.vY = R)
    (phi : C(H0, H0)) (F : (ContinuousMap.id H0).HomotopyRel phi B0) :
    ∃ g : H0 ≃ₜ H0,
      bbz e d (bjS (Fin 2) (Fin 1) L g) ∧
      Nonempty (phi.HomotopyRel ⟨g, g.continuous⟩ B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel ⟨g, g.continuous⟩ B0) := by
  have hPL := P.roz he ha o8 u hu jG j4
  have himage := P.roA ha o8 H u hvalue jG j4 hcover
  obtain ⟨r, hr, abD, fq, f7V⟩ :=
    ab0P (P.b78 a p u) hPL.continuousOn himage
      (fun z hz w hw => P.roB ha o8 H u hvalue jG j4 hz hw)
      (by
        intro z hz
        exact P.ab0F ha o8 u jG j4 hmark ahi hz)
  exact ab0B hd he r hr abD fq
    (P.b78 a p u) hPL f7V phi F
end PoincareMT.aY.uY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
theorem rsT
    {ι : Type*} (e : ι → OpenPartialHomeomorph X0 V3) (phi : C(H0, H0))
    {R : Set X0} (he : j3 e R) {cut a b : ℝ}
    (ha : cut < a) (hab : a < b) (hb : b < cut + p)
    (hreg : ∀ theta ∈ ({a, b} : Set ℝ), bEk e R phi (theta : C0)) :
    let q := wM phi
    let N := R ∩ q ⁻¹' AddCircle.nV p a b
    j3 e N ∧ frontier N = (N ∩ frontier R) ∪
      ((R ∩ q ⁻¹' {(a : C0)}) ∪ (R ∩ q ⁻¹' {(b : C0)})) := by
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  let : Fact (0 < p) := ⟨by norm_num⟩
  let q : C(R, C0) := (wM phi).comp
    ⟨Subtype.val, continuous_subtype_val⟩
  have hR : IsCompact R :=
    a09.of_isClosed_subset he.closed (subset_univ _)
  obtain ⟨hPL, cW⟩ := acr.m7S
    e he hR p q ha hab hb (fun theta ht x hx => by
      obtain ⟨d, ell, v, T, hd, hv, hxT, hz, hT, hq, _⟩ := (hreg theta ht).1 x hx
      exact ⟨d, ell, v, T, hd, hv, hxT, hz, hT, hq⟩)
    (fun theta ht x hxB hx => by
      obtain ⟨d, psi, ell, u, v, T, hd, hu, hv, huv, hxT, hlx, hpx, hT, hR, hB, hq, _⟩ :=
        (hreg theta ht).2 x hxB hx
      exact ⟨d, psi, ell, u, v, T, hd, hu, hv, huv, hxT, hlx, hpx, hT, hR, hB, hq⟩)
  have himage (S : Set C0) : Subtype.val '' (q ⁻¹' S) =
      R ∩ wM phi ⁻¹' S := by
    ext x
    exact ⟨fun ⟨y, hy, heq⟩ => heq ▸ ⟨y.property, hy⟩,
      fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩⟩
  rw [himage] at hPL
  rw [himage, himage] at cW
  refine ⟨hPL, cW.trans ?_⟩
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_insert_iff, mem_singleton_iff, mem_union]
  tauto
theorem ab6Q
    {ι κ : Type*} (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    {R : Set X0} (he : j3 e R) :
    ∃ a ∈ Ioo (p / 4) (p / 3), ∃ b ∈ Ioo (2 * p / 3) (3 * p / 4),
      (∀ theta ∈ ({a, b} : Set ℝ), bEk e R phi (theta : C0)) ∧
      ∀ uv ∈ ({(a, b), (b, a + p)} : Set (ℝ × ℝ)),
        let q := wM phi
        let N := R ∩ q ⁻¹' AddCircle.nV p uv.1 uv.2
        j3 e N ∧ frontier N = (N ∩ frontier R) ∪
          ((R ∩ q ⁻¹' {(a : C0)}) ∪ (R ∩ q ⁻¹' {(b : C0)})) := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  obtain ⟨a, ha, b, hb, _, _, _, _, hreg⟩ :=
    ab6R e d hd phi jw he
  have ha0 : 0 < a := by linarith [ha.1]
  have hab : a < b := by linarith [ha.2, hb.1]
  have hbp : b < p := by linarith [hb.2]
  refine ⟨a, ha, b, hb, hreg, ?_⟩
  intro uv huv
  rcases huv with huv | huv
  · rw [show uv = (a, b) from huv]
    exact rsT e phi he ha0 hab (by simpa using hbp) hreg
  · rw [show uv = (b, a + p) from huv]
    have a2v (theta : ℝ) (ht : theta ∈ ({b, a + p} : Set ℝ)) :
        bEk e R phi (theta : C0) := by
      rcases ht with ht | ht
      · rw [show theta = b from ht]
        exact hreg b (Or.inr rfl)
      · rw [show theta = a + p from ht, AddCircle.coe_add_period]
        exact hreg a (Or.inl rfl)
    have h := rsT e phi he
      (show (a + b) / 2 < b by linarith) (show b < a + p by linarith)
      (show a + p < (a + b) / 2 + p by linarith) a2v
    simpa only [AddCircle.coe_add_period, union_comm] using h
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem kp7
    {ι κ : Type*} (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (c : ℝ) (i : ι) :
    let A := AddCircle.openPartialHomeomorphCoe p c
    let q := wM phi
    k7 ((A.symm ∘ q) ∘ (e i).symm)
      ((e i).target ∩ (e i).symm ⁻¹' (q ⁻¹' A.target)) := by
  intro A q
  let U := (e i).target ∩ (e i).symm ⁻¹' (q ⁻¹' A.target)
  have hU : IsOpen U := (e i).symm.continuousOn.isOpen_inter_preimage
    (e i).open_target (A.open_target.preimage q.continuous)
  let B : Set ℝ := ((↑) : ℝ → C0) ⁻¹' {(c : C0)}ᶜ
  have hB : IsOpen B := isClosed_singleton.isOpen_compl.preimage (AddCircle.continuous_mk' _)
  have hmod : k7 (toIcoMod (by norm_num : 0 < p) c) B :=
    gcM                         _ c hB (fun _ h => h)
  apply k7.locality
  intro z hz
  obtain ⟨K, w, hK, hxK, _, hw, hlift⟩ :=
    rsV e d hd phi jw
      ((e i).symm z) (e i) (fun j => jw.bh2.compatible j i)
        ((e i).map_target hz.1)
  have hzK : z ∈ interior K.space := by rwa [(e i).right_inv hz.1] at hxK
  let V := interior K.space ∩ U
  have hV : IsOpen V := isOpen_interior.inter hU
  have hwV : k7 w V :=
    (hw.afb hK).c4Q hV inter_subset_left
  have ejg (y : V3) (hy : y ∈ V) : q ((e i).symm y) = (w y : C0) := by
    have hyi : e i ((e i).symm y) = y := (e i).right_inv hy.2.1
    have h := hlift ((e i).symm y) ((e i).map_target hy.2.1)
      (hyi.symm ▸ interior_subset hy.1)
    rwa [hyi] at h
  have hwB : MapsTo w V B := by
    intro y hy
    change (w y : C0) ≠ (c : C0)
    rw [← ejg y hy]
    exact hy.2.2
  have hlocal : k7 ((A.symm ∘ q) ∘ (e i).symm) V := by
    apply ((hmod.comp hwV).mono hV (fun y hy => ⟨hy, hwB hy⟩)).congr
    intro y hy
    change toIcoMod (by norm_num : 0 < p) c (w y) = A.symm (q ((e i).symm y))
    rw [ejg y hy]
    rfl
  exact ⟨V, ⟨hzK, hz⟩, hlocal.mono (hU.inter hV) inter_subset_right⟩
theorem ab8A
    {ι κ : Type*} (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    {R : Set X0} {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (cW : frontier (R ∩ wM phi ⁻¹'
        AddCircle.nV p a b) =
      ((R ∩ wM phi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        (R ∩ wM phi ⁻¹' {(a : C0), (b : C0)})) :
    let q := wM phi
    let N := R ∩ q ⁻¹' AddCircle.nV p a b
    ∃ (f : X0 → ℝ) (U : Set X0), IsOpen U ∧ U ⊆ interior R ∧ ContinuousOn f U ∧
      (∀ i, k7 (f ∘ (e i).symm) ((e i).target ∩ (e i).symm ⁻¹' U)) ∧
      (∀ x ∈ U, q x = (a : C0) + (f x : C0)) ∧
      (∀ x ∈ U, x ∈ interior N ↔ 0 < f x) ∧
      (∀ x ∈ U, x ∈ frontier N ↔ f x = 0) ∧
      (∀ x ∈ U, |f x| < b - a) ∧
      ∀ x ∈ N, x ∉ frontier R → q x ≠ (b : C0) → x ∈ U := by
  intro q N
  let A := AddCircle.openPartialHomeomorphCoe p c
  let W := interior R ∩ q ⁻¹' A.target
  let f := fun x => A.symm (q x) - a
  have hW : IsOpen W := isOpen_interior.inter (A.open_target.preimage q.continuous)
  have hfc : ContinuousOn f W :=
    (A.symm.continuousOn.comp q.continuous.continuousOn (fun _ hx => hx.2)).sub continuousOn_const
  let U := W ∩ f ⁻¹' Ioo (-(b - a)) (b - a)
  have hU : IsOpen U := hfc.isOpen_inter_preimage hW isOpen_Ioo
  have hrep (x : X0) (hx : x ∈ W) : A.symm (q x) ∈ Ioo c (c + p) := by
    simpa only [A, AddCircle.openPartialHomeomorphCoe_source] using A.map_target hx.2
  have bvm (x : X0) (hx : x ∈ W) : ((A.symm (q x) : ℝ) : C0) = q x := A.right_inv hx.2
  have haI : a ∈ Ico c (c + p) := ⟨ha.le, by linarith⟩
  have hbI : b ∈ Ico c (c + p) := ⟨by linarith, by linarith⟩
  have hsign (x : X0) (hx : x ∈ U) :
      (x ∈ N ↔ 0 ≤ f x) ∧ (x ∈ frontier N ↔ f x = 0) := by
    have hxR : x ∈ R := interior_subset hx.1.1
    have hs := hrep x hx.1
    have hsI : A.symm (q x) ∈ Ico c (c + p) := ⟨hs.1.le, hs.2⟩
    have hsb : A.symm (q x) < b := by
      have h := hx.2.2
      change A.symm (q x) - a < b - a at h
      linarith
    have hmem : x ∈ N ↔ q x ∈ AddCircle.nV p a b := and_iff_right hxR
    have gdy : x ∈ N ↔ 0 ≤ f x := by
      rw [hmem, ← bvm x hx.1, (AddCircle.ejx p) ha.le hb hsI]
      exact ⟨fun h => sub_nonneg.mpr h.1, fun h => ⟨sub_nonneg.mp h, hsb.le⟩⟩
    have ejy : x ∉ frontier R :=
      fun h => disjoint_left.mp disjoint_interior_frontier hx.1.1 h
    refine ⟨gdy, ?_⟩
    change x ∈ frontier (R ∩ q ⁻¹' AddCircle.nV p a b) ↔ f x = 0
    rw [cW]
    simp only [mem_union, mem_inter_iff, mem_preimage, mem_insert_iff, mem_singleton_iff,
      ejy, hxR, and_false, false_or, true_and]
    rw [← bvm x hx.1, AddCircle.coe_eq_coe_iff_of_mem_Ico hsI haI,
      AddCircle.coe_eq_coe_iff_of_mem_Ico hsI hbI]
    exact ⟨fun h => sub_eq_zero.mpr (h.resolve_right hsb.ne),
      fun h => Or.inl (sub_eq_zero.mp h)⟩
  refine ⟨f, U, hU, fun _ hx => hx.1.1, hfc.mono inter_subset_left, ?_, ?_, ?_,
    fun x hx => (hsign x hx).2, fun x hx => abs_lt.mpr hx.2, ?_⟩
  · intro i
    have hlocal := kp7 e d hd phi jw c i
    let ell : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ a
    have h := (adV ell isOpen_univ).comp hlocal
    rw [preimage_univ, inter_univ] at h
    have hUi : IsOpen ((e i).target ∩ (e i).symm ⁻¹' U) :=
      (e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hU
    exact (h.mono hUi (fun _ hx => ⟨hx.1, hx.2.1.2⟩)).congr (fun _ _ => rfl)
  · intro x hx
    rw [← bvm x hx.1]
    change ((A.symm (q x) : ℝ) : C0) = (a : C0) + ((A.symm (q x) - a : ℝ) : C0)
    rw [AddCircle.coe_sub]
    abel
  · intro x hx
    constructor
    · intro hi
      have hnonneg := (hsign x hx).1.mp (interior_subset hi)
      apply lt_of_le_of_ne hnonneg
      intro hz
      exact disjoint_left.mp disjoint_interior_frontier hi ((hsign x hx).2.mpr hz.symm)
    · intro hp
      apply (mem_interior_iff_notMem_frontier ((hsign x hx).1.mpr hp.le)).mpr
      exact fun hf => hp.ne' ((hsign x hx).2.mp hf)
  · intro x hx ajL hxb
    have aga : x ∈ interior R := (mem_interior_iff_notMem_frontier hx.1).mpr ajL
    obtain ⟨t, ht, htq⟩ := hx.2
    have htA : t ∈ A.source := by
      change c < t ∧ t < c + p
      constructor <;> linarith [ht.1, ht.2]
    have hxW : x ∈ W := by
      refine ⟨aga, ?_⟩
      change q x ∈ A.target
      rw [← htq]
      exact A.map_source htA
    have hft : f x = t - a := by
      change A.symm (q x) - a = t - a
      rw [← htq]
      exact congrArg (fun t : ℝ => t - a) (A.left_inv htA)
    have htb : t < b := lt_of_le_of_ne ht.2
      (fun h => hxb (htq.symm.trans (congrArg (fun t : ℝ => (t : C0)) h)))
    refine ⟨hxW, ?_⟩
    change f x ∈ Ioo (-(b - a)) (b - a)
    rw [hft]
    constructor <;> linarith [ht.1]
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
theorem ab20
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {D : Set X0} (hD : IsClosed D)
    {cut a b lambda : ℝ} (ha : cut < a) (hb : b < cut + p)
    (aaY : lambda ∈ Icc a b)
    (hrange : D ⊆ rG phi ⁻¹' AddCircle.nV p a b)
    (cW : ∀ x ∈ frontier D, rG phi x = (lambda : C0)) :
    ∃ psi : C(H0, H0),
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      (∀ x ∈ D, q5 psi x =
        cp6 lambda (q5 phi x)) ∧
      (∀ theta : C0, theta ≠ (lambda : C0) →
        rG psi ⁻¹' {theta} = (rG phi ⁻¹' {theta}) \ D) ∧
      (∀ A : Set C0, IsClosed A → (lambda : C0) ∉ frontier A →
        j3 e (rG phi ⁻¹' A) →
        frontier (rG phi ⁻¹' A) = rG phi ⁻¹' frontier A →
        j3 e (rG psi ⁻¹' A) ∧
          frontier (rG psi ⁻¹' A) = rG psi ⁻¹' frontier A) ∧
      ∃ G : (q5 phi).HomotopyRel
          (q5 psi) (interior D)ᶜ,
        (∀ t x, (Q0 (G (t, x))).1 = (Q0 (q5 phi x)).1) ∧
        ∀ t x, x ∈ D → (Q0 (G (t, x))).2 ∈ AddCircle.nV p a b := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  let u : C(D, X0) := (q5 phi).comp ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(D, (C0 × C0) × C0) := ⟨fun x => Q0 (u x), (Q0).continuous.comp u.continuous⟩
  obtain ⟨T, hT⟩ := AddCircle.kpR p
    ha hb aaY f (fun x => hrange x.property)
  let H : C(unitInterval × D, X0) := ⟨fun z => (Q0).symm (T z), by fun_prop⟩
  have a92 (x : D) : H (0, x) = q5 phi x := by
    change (Q0).symm (T (0, x)) = _
    rw [T.apply_zero]
    exact (Q0).symm_apply_apply _
  have ePz (x : D) : H (1, x) =
      cp6 lambda (q5 phi x) := by
    change (Q0).symm (T (1, x)) = _
    rw [T.apply_one]
    rfl
  let outer : C(unitInterval × X0, X0) :=
    (q5 phi).comp ⟨Prod.snd, continuous_snd⟩
  obtain ⟨G, aWl, anQ⟩ := ContinuousMap.e4J hD H outer (by
    intro t x hx
    change (Q0).symm (T (t, x)) = q5 phi x
    rw [T.eq_fst t (cW x hx)]
    exact (Q0).symm_apply_apply _)
  have hzero (x : X0) : G (0, x) = q5 phi x := by
    by_cases hx : x ∈ D
    · exact (aWl 0 ⟨x, hx⟩).trans (a92 ⟨x, hx⟩)
    · exact anQ 0 x (fun h => hx (interior_subset h))
  let g : C(X0, X0) := ⟨fun x => G (1, x),
    G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let psi := bda g
  have hg (x : X0) : q5 psi x = g x := by
    rw [bRj]
  have hone (x : X0) (hx : x ∈ D) : q5 psi x =
      cp6 lambda (q5 phi x) :=
    (hg x).trans ((aWl 1 ⟨x, hx⟩).trans (ePz ⟨x, hx⟩))
  have hout (x : X0) (hx : x ∉ interior D) :
      q5 psi x = q5 phi x :=
    (hg x).trans (anQ 1 x hx)
  have hnormal (x : X0) (hx : x ∈ D) : rG psi x = (lambda : C0) := by
    rw [← bw3, hone x hx,
      gdb]
  refine ⟨psi, ?_, ⟨cdv phi G hzero⟩,
    ⟨F.trans (cdv phi G hzero)⟩, hone, ?_, ?_, ?_⟩
  · rw [dKb]
    apply rqU hd jw lambda g
    intro x
    by_cases hx : x ∈ D
    · exact Or.inr ((hg x).symm.trans (hone x hx))
    · exact Or.inl ((hg x).symm.trans (hout x (fun h => hx (interior_subset h))))
  · intro theta lX
    ext x
    by_cases hx : x ∈ D
    · simp only [mem_preimage, mem_singleton_iff, hnormal x hx,
        lX.symm, mem_sdiff, hx, not_true_eq_false, and_false]
    · have heq : rG psi x = rG phi x := by
        rw [← bw3, hout x (fun h => hx (interior_subset h)),
          bw3]
      simp only [mem_preimage, mem_singleton_iff, heq, mem_sdiff, hx,
        not_false_eq_true, and_true]
  · intro A hA hlA he bej
    apply he.rqV (rG phi)
      (rG psi) hA bej hD
    · intro x hx
      rw [← bw3, hout x (fun h => hx (interior_subset h)),
        bw3]
    · apply disjoint_left.mpr
      intro x hx hxD
      exact hlA (hnormal x hxD ▸ hx)
  · refine ⟨{
      toFun := G
      continuous_toFun := G.continuous
      map_zero_left := hzero
      map_one_left := fun x => (hg x).symm
      prop' := anQ }, ?_, ?_⟩
    · intro t x
      by_cases hx : x ∈ D
      · change (Q0 (G (t, x))).1 = _
        rw [aWl t ⟨x, hx⟩]
        change (Q0 ((Q0).symm (T (t, ⟨x, hx⟩)))).1 = _
        rw [(Q0).apply_symm_apply]
        exact (hT t ⟨x, hx⟩).1
      · change (Q0 (G (t, x))).1 = _
        rw [anQ t x (fun h => hx (interior_subset h))]
        rfl
    · intro t x hx
      change (Q0 (G (t, x))).2 ∈ _
      rw [aWl t ⟨x, hx⟩]
      change (Q0 ((Q0).symm (T (t, ⟨x, hx⟩)))).2 ∈ _
      rw [(Q0).apply_symm_apply]
      exact (hT t ⟨x, hx⟩).2.1
end PoincareMT.aY
end
section
open Set Metric Geometry aoI
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem ab3H
    {X ι : Type*} [Qb X] [T2Space X] [Nonempty X]
    (e : ι → Qa X V3) (hX : Qd (univ : Set X))
    {R S M : Set X} (he : j3 e R) (hS : Qd S)
    (hlocal : ∀ x ∈ S, ∃ T : Qa X V3,
      x ∈ T.source ∧ (∀ i, (e i).symm.trans T ∈ jz V3) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0) ∧ Disjoint T.source M) ∨
        ∃ (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          psi.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0 ∧ 0 ≤ psi (T y)) ∧
          ∀ y ∈ T.source, y ∈ M ↔ psi (T y) = 0))
    (lW : Disjoint S M) [SimplyConnectedSpace S] :
    Nonempty (oG e S) := by
  classical
  obtain ⟨s, F, K, B, g, hFc, hFi, _, hK, _, _, hKs, hBs,
      abw, hgi, _, hgS, hpure, k9, abz, _⟩ :=
    kpX
      e hX he hS hlocal
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let HS : S ≃ₜ K.space :=
    (Continuous.homeoOfEquivCompactToT2
      (f := Equiv.Set.imageOfInjOn F S hFi.injOn)
      ((hFc.comp continuous_subtype_val).subtype_mk _)).trans
        (Homeomorph.setCongr hKs.symm)
  let : SimplyConnectedSpace K.space := HS.symm.toHomotopyEquiv.simplyConnectedSpace
  have gPj : B.space = ∅ := by
    rw [hBs, disjoint_iff_inter_eq_empty.mp lW, image_empty]
  have ab3I (t : Finset (s → ℝ × V3)) : t ∉ B.faces := by
    intro ht
    obtain ⟨x, hx⟩ := B.nonempty_of_mem_faces ht
    have hxB := B.convexHull_subset_space ht (subset_convexHull ℝ _ hx)
    simp only [gPj, mem_empty_iff_false] at hxB
  have htwo (t : Finset (s → ℝ × V3)) (ht : t ∈ K.faces) (htc : t.card = 2) :
      {u : Finset (s → ℝ × V3) | u ∈ K.faces ∧ u.card = 3 ∧ t ⊆ u}.ncard = 2 := by
    simpa only [if_neg (ab3I t)] using k9 t ht htc
  have hcount := acr.rps
    K hK hpure htwo (by convert! abz)
  obtain ⟨H, hH⟩ := K.iTJ hK hpure htwo
    (by convert! abz) (isConnected_iff_connectedSpace.mpr inferInstance) hcount
  have hcv : Convex ℝ (aqr 1) := by
    rw [cMe]
    simp only [ofPred_forall]
    exact convex_iInter fun i => (convex_Iic 0).affine_preimage (ci2 1 i)
  obtain ⟨b, hb⟩ := hH.gU5 (cMf (Or.inl rfl)) hcv
    (c43 (h := 1) (Or.inl rfl)) (by simp [Module.finrank_prod])
  have aaW := eBz K abw hgi (Subset.refl K.space) b hb
  rwa [hgS] at aaW
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
theorem kpm
    (phi psi : C(H, H)) {K : Set X}
    (nT : ∀ z : H,
      ((aoO (Fin 1) (Fin 2) L).symm z : X) ∉ K → psi z = phi z)
    (theta : C) : ∀ x ∈ Kᶜ, x ∈ v7 psi theta ↔ x ∈ v7 phi theta := by
  intro x hx
  by_cases hxR : x ∈ R
  · let xR : R := ⟨x, hxR⟩
    have hf := nT (aoO (Fin 1) (Fin 2) L xR)
      (by simpa only [Homeomorph.symm_apply_apply, xR, mem_compl_iff] using hx)
    rw [beJ psi theta xR, beJ phi theta xR]
    change (aKy (psi _)).2 = theta ↔
      (aKy (phi _)).2 = theta
    rw [hf]
  · exact iff_of_false (fun h => hxR (bw0 psi theta h))
      (fun h => hxR (bw0 phi theta h))
theorem rpn
    (phi psi : C(H, H)) {K : Set X}
    (nT : ∀ z : H,
      ((aoO (Fin 1) (Fin 2) L).symm z : X) ∉ K → psi z = phi z)
    (u v : ℝ) : ∀ x ∈ Kᶜ, x ∈ wQ psi u v ↔ x ∈ wQ phi u v := by
  intro x hx
  by_cases hxR : x ∈ R
  · let xR : R := ⟨x, hxR⟩
    have hf := nT (aoO (Fin 1) (Fin 2) L xR)
      (by simpa only [Homeomorph.symm_apply_apply, xR, mem_compl_iff] using hx)
    rw [bw1 psi u v xR, bw1 phi u v xR]
    change (aKy (psi _)).2 ∈ _ ↔
      (aKy (phi _)).2 ∈ _
    rw [hf]
  · exact iff_of_false (fun h => hxR (a7n psi u v h))
      (fun h => hxR (a7n phi u v h))
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem abYR
    {α β : Type*} (e : α → Qa X V3)
    (d : β → Qa X V3)
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (cW : frontier (wQ phi a b) = (wQ phi a b ∩ frontier R) ∪
      (v7 phi (a : C) ∪ v7 phi (b : C))) :
    ∃ (f : X → ℝ) (U : Set X), IsOpen U ∧ U ⊆ interior R ∧ Qf f U ∧
      (∀ i, k7 (f ∘ (e i).symm) ((e i).target ∩ (e i).symm ⁻¹' U)) ∧
      (∀ x ∈ U, aT3 phi x = (a : C) + (f x : C)) ∧
      (∀ x ∈ U, x ∈ interior (wQ phi a b) ↔ 0 < f x) ∧
      (∀ x ∈ U, x ∈ frontier (wQ phi a b) ↔ f x = 0) ∧
      (∀ x ∈ U, |f x| < b - a) ∧
      ∀ x ∈ wQ phi a b, x ∉ frontier R →
        aT3 phi x ≠ (b : C) → x ∈ U := by
  let q := aT3 phi
  let A := AddCircle.openPartialHomeomorphCoe p c
  let W := interior R ∩ q ⁻¹' A.target
  let f := fun x => A.symm (q x) - a
  have hW : IsOpen W :=
    ((gcL phi).mono interior_subset).isOpen_inter_preimage
      isOpen_interior A.open_target
  have hfc : Qf f W :=
    (A.symm.continuousOn.comp ((gcL phi).mono
      (inter_subset_left.trans interior_subset)) (fun _ hx => hx.2)).sub continuousOn_const
  let U := W ∩ f ⁻¹' Ioo (-(b - a)) (b - a)
  have hU : IsOpen U := hfc.isOpen_inter_preimage hW isOpen_Ioo
  have hrep (x : X) (hx : x ∈ W) : A.symm (q x) ∈ Ioo c (c + p) := by
    simpa only [A, AddCircle.openPartialHomeomorphCoe_source] using A.map_target hx.2
  have bvm (x : X) (hx : x ∈ W) : ((A.symm (q x) : ℝ) : C) = q x := A.right_inv hx.2
  have haI : a ∈ Ico c (c + p) := ⟨ha.le, by linarith⟩
  have hbI : b ∈ Ico c (c + p) := ⟨by linarith, by linarith⟩
  have hsign (x : X) (hx : x ∈ U) :
      (x ∈ wQ phi a b ↔ 0 ≤ f x) ∧
      (x ∈ frontier (wQ phi a b) ↔ f x = 0) := by
    let xR : R := ⟨x, interior_subset hx.1.1⟩
    have hs := hrep x hx.1
    have hsI : A.symm (q x) ∈ Ico c (c + p) := ⟨hs.1.le, by linarith [hs.2]⟩
    have hsb : A.symm (q x) < b := by
      have h := hx.2.2
      change A.symm (q x) - a < b - a at h
      linarith
    have hmem : x ∈ wQ phi a b ↔ q x ∈ AddCircle.nV p a b :=
      (bw1 phi a b xR).trans (by rw [← dhQ phi xR])
    have dGK : x ∈ wQ phi a b ↔ 0 ≤ f x := by
      rw [hmem, ← bvm x hx.1,
        (AddCircle.ejx p) ha.le hb ⟨hs.1.le, hs.2⟩]
      exact ⟨fun h => sub_nonneg.mpr h.1, fun h => ⟨sub_nonneg.mp h, hsb.le⟩⟩
    have ejy : x ∉ frontier R :=
      fun h => disjoint_left.mp disjoint_interior_frontier hx.1.1 h
    have awY (t : C) : x ∈ v7 phi t ↔ q x = t :=
      (beJ phi t xR).trans (by rw [← dhQ phi xR])
    refine ⟨dGK, ?_⟩
    rw [cW]
    change ((x ∈ wQ phi a b ∧ x ∈ frontier R) ∨
      x ∈ v7 phi (a : C) ∨ x ∈ v7 phi (b : C)) ↔ f x = 0
    simp only [ejy, and_false, false_or, awY]
    rw [← bvm x hx.1, AddCircle.coe_eq_coe_iff_of_mem_Ico hsI haI,
      AddCircle.coe_eq_coe_iff_of_mem_Ico hsI hbI]
    exact ⟨fun h => sub_eq_zero.mpr (h.resolve_right hsb.ne),
      fun h => Or.inl (sub_eq_zero.mp h)⟩
  refine ⟨f, U, hU, fun _ hx => hx.1.1, hfc.mono inter_subset_left, ?_, ?_, ?_,
    fun x hx => (hsign x hx).2, fun x hx => abs_lt.mpr hx.2, ?_⟩
  · intro i
    have hlocal := rnw e d hd phi jw c i
    let ell : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ a
    have h := (adV ell isOpen_univ).comp hlocal
    rw [preimage_univ, inter_univ] at h
    have hUi : IsOpen ((e i).target ∩ (e i).symm ⁻¹' U) :=
      (e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hU
    exact (h.mono hUi (fun _ hx => ⟨hx.1, hx.2.1⟩)).congr (fun _ _ => rfl)
  · intro x hx
    change q x = (a : C) + (f x : C)
    rw [← bvm x hx.1]
    change ((A.symm (q x) : ℝ) : C) = (a : C) + ((A.symm (q x) - a : ℝ) : C)
    rw [AddCircle.coe_sub]
    abel
  · intro x hx
    constructor
    · intro hi
      have hnonneg := (hsign x hx).1.mp (interior_subset hi)
      apply lt_of_le_of_ne hnonneg
      intro hz
      exact disjoint_left.mp disjoint_interior_frontier hi ((hsign x hx).2.mpr hz.symm)
    · intro hp
      apply (mem_interior_iff_notMem_frontier ((hsign x hx).1.mpr hp.le)).mpr
      exact fun hf => hp.ne' ((hsign x hx).2.mp hf)
  · intro x hx ajL hxb
    let xR : R := ⟨x, a7n phi a b hx⟩
    have aga : x ∈ interior R := (mem_interior_iff_notMem_frontier xR.property).mpr ajL
    obtain ⟨t, ht, htq⟩ := (bw1 phi a b xR).mp hx
    have htq' : (t : C) = q x := htq.trans (dhQ phi xR).symm
    have htA : t ∈ A.source := by
      change c < t ∧ t < c + p
      constructor <;> linarith [ht.1, ht.2]
    have hxW : x ∈ W := by
      refine ⟨aga, ?_⟩
      change q x ∈ A.target
      rw [← htq']
      exact A.map_source htA
    have hft : f x = t - a := by
      change A.symm (q x) - a = t - a
      rw [← htq']
      exact congrArg (fun t : ℝ => t - a) (A.left_inv htA)
    have htb : t < b := lt_of_le_of_ne ht.2
      (fun h => hxb (htq'.symm.trans (congrArg (fun t : ℝ => (t : C)) h)))
    refine ⟨hxW, ?_⟩
    change f x ∈ Ioo (-(b - a)) (b - a)
    rw [hft]
    constructor <;> linarith [ht.1]
end PoincareMT.aY.acr
end
section
open Set Geometry amA
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
theorem m74
    {X ι : Type*} [MetricSpace X] (e : ι → Qa X V3)
    {R N M O A B : Set X}
    (hNR : N ⊆ R) (hMR : M ⊆ R) (hcover : N ∪ M = R)
    (nZ : N ∩ M = A ∪ B) (hne : (A ∪ B).Nonempty)
    (hO : IsClosed O) (hA : IsClosed A) (hB : IsClosed B) (hdis : Disjoint A B)
    (z4 : ∀ T ∈ ({N, M} : Set (Set X)), Qd T ∧ ∃ _he : j3 e T,
      frontier T = (T ∩ O) ∪ (A ∪ B) ∧
      ∀ P ∈ ({A, B} : Set (Set X)),
        (∃ hPT : P ⊆ T, ∀ x : P, Function.Injective
          (FundamentalGroup.map (ContinuousMap.inclusion hPT) x)) ∧
        ∀ x ∈ P ∩ O,
          ∃ (psi lambda : V3 →ᴬ[ℝ] ℝ) (w v : V3) (G : Qa X V3),
            psi.contLinear w = 1 ∧ psi.contLinear v = 0 ∧ lambda.contLinear v = 1 ∧
            x ∈ G.source ∧
            (∀ y ∈ G.source, y ∈ T ↔ 0 ≤ psi (G y)) ∧
            ∀ y ∈ G.source, y ∈ P ↔ psi (G y) = 0 ∧ lambda (G y) ≤ 0) :
    ∀ P ∈ ({A, B} : Set (Set X)), ∃ hPR : P ⊆ R, ∀ x : P,
      Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hPR) x) := by
  have dTT (T : Set X) (hT : T ∈ ({N, M} : Set (Set X))) :
      Qd T ∧ ∃ hST : A ∪ B ⊆ T,
        (∀ x : ↥(A ∪ B),
          ∃ c : Qa (↥(A ∪ B) × Ico (0 : ℝ) 1) T,
            aeM x ∈ c.source ∧
              ∀ y, aeM y ∈ c.source → c (aeM y) = Set.inclusion hST y) ∧
        ∀ x : ↥(A ∪ B), Function.Injective
          (FundamentalGroup.map (ContinuousMap.inclusion hST) x) := by
    obtain ⟨hTc, he, hf, hp⟩ := z4 T hT
    obtain ⟨hST, hlocal⟩ := m72 he (he.closed.inter hO)
      hA hB hf hdis (by
        intro P hP x hx
        obtain ⟨psi, lambda, w, v, G, hpw, hpv, hlv, hxG, hGN, hGP⟩ :=
          (hp P hP).2 x ⟨hx.1, hx.2.2⟩
        exact ⟨G, psi, lambda, w, v, hpw, hpv, hlv, hxG, hGN, hGP⟩)
    refine ⟨hTc, hST, hlocal, ?_⟩
    obtain ⟨hAT, m75⟩ := (hp A (Or.inl rfl)).1
    obtain ⟨hBT, m76⟩ := (hp B (Or.inr rfl)).1
    exact FundamentalGroup.ko4 hA hB hdis rfl
      hST (fun _ => m75) (fun _ => m76)
  obtain ⟨hN, hSN, hcN, hpN⟩ := dTT N (Or.inl rfl)
  obtain ⟨hM, hSM, hcM, hpM⟩ := dTT M (Or.inr rfl)
  have cE8 : ∀ x : ↥(N ∩ M),
      ∃ c : Qa (↥(N ∩ M) × Ico (0 : ℝ) 1) N,
        aeM x ∈ c.source ∧
          ∀ y, aeM y ∈ c.source → c (aeM y) = Set.inclusion inter_subset_left y := by
    generalize_proofs hNM
    revert hNM
    rw [nZ]
    intro _
    exact hcN
  have cWQ : ∀ x : ↥(N ∩ M),
      ∃ c : Qa (↥(N ∩ M) × Ico (0 : ℝ) 1) M,
        aeM x ∈ c.source ∧
          ∀ y, aeM y ∈ c.source → c (aeM y) = Set.inclusion inter_subset_right y := by
    generalize_proofs hNM
    revert hNM
    rw [nZ]
    intro _
    exact hcM
  have dvg : ∀ x : ↥(N ∩ M), Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) x) := by
    generalize_proofs hNM
    revert hNM
    rw [nZ]
    intro _
    exact hpN
  have d0a : ∀ x : ↥(N ∩ M), Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) x) := by
    generalize_proofs hNM
    revert hNM
    rw [nZ]
    intro _
    exact hpM
  obtain ⟨abVh, _⟩ := m77 hN hM hNR hMR hcover
    (nZ.symm ▸ hne) cE8 cWQ dvg d0a
  intro P hP
  obtain ⟨hPN, hpi⟩ := ((z4 N (Or.inl rfl)).2.choose_spec.2 P hP).1
  exact ⟨hPN.trans hNR, fun x =>
    FundamentalGroup.rnK hPN hNR x (hpi x) (abVh _)⟩
end PoincareMT.aY.acr
end
