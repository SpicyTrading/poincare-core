/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part443
local notation:max "Qa" => Diffeomorph
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => ContMDiffOn
local notation:max "Qd" => IsLocalDiffeomorphOn
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
open aht aht.aAr aef
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "Rect" => (I ×ˢ I : Set P2)
def a2l (b : Bool) (t : ℝ) : V2 := ![sign b,2*t-1]
theorem i1Y {b : Bool} {t : ℝ} (ht : t ∈ I) : a2l b t ∈ Rim := by
  rw [← aBM.toRectangle_rim_iff]
  have hq : aBM.toRectangle (a2l b t) = (if b then 0 else 1,t) := by
    cases b <;> simp [a2l,sign]
  rw [hq,cji zero_le_one zero_le_one]
  cases b
  · exact Or.inr (Or.inr ⟨rfl,ht⟩)
  · exact Or.inr (Or.inl ⟨rfl,ht⟩)
variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → Qb X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X}
theorem acjr
    (U : af0 e R W S T C D f₀ f₁)
    (hR : IsCompact R) (he : j3 e R) {r δ t₀ t₁ : ℝ}
    (hδ : 0 < δ) (hδr : δ < r) (hr1 : r ≤ 1)
    (horder : (t₀=0 ∧ t₁=1) ∨ (t₀=1 ∧ t₁=0)) (j b : Bool)
    {p : P2} (hp : p ∈ parameter 1) :
    aIW U r δ t₀ t₁ j b p ∈ (if j then f₁ '' T else f₀ '' S) ↔ p.1=0 := by
  have hbij := kri hδ horder b
  obtain ⟨_,_,_,fO,kJ,_,_⟩ :=
    rxm U hR he hδ hδr hr1 (b,if j then !b else b)
  cases j
  · change a2n U r (b,b) (dvw δ t₀ t₁ b p) ∈ f₀ '' S ↔ _
    simp only [Bool.false_eq_true,if_false] at fO
    rw [fO _ (hbij.1 hp),cM5]
    cases b <;> simp [sign,hδ.ne']
  · change a2n U r (b,!b) (dvw δ t₀ t₁ b p) ∈ f₁ '' T ↔ _
    simp only [if_true] at kJ
    rw [kJ _ (hbij.1 hp),cM5]
    cases b <;> simp [sign,hδ.ne']
theorem acjs
    (U : af0 e R W S T C D f₀ f₁)
    (hR : IsCompact R) (he : j3 e R) {r δ t₀ t₁ : ℝ}
    (hδ : 0 < δ) (hδr : δ < r) (hr1 : r < 1)
    (horder : (t₀=0 ∧ t₁=1) ∨ (t₀=1 ∧ t₁=0)) (j b : Bool)
    {k : P2 → X}
    (himage : k '' Rect = (if j then f₁ '' T else f₀ '' S) ∩ (R \ U.map '' akT r))
    {p : P2} (hp : p ∈ parameter 1) :
    aIW U r δ t₀ t₁ j b p ∈ (k ∘ aBM.toRectangle) '' Disk ↔
      p.1=0 := by
  have hQ := aht.af0.i1Z U hR he (hδ.trans hδr) hr1
  have sW := (krj U hR he hδ hδr hr1.le horder j b).2.2.1 hp
  have hmaps := hQ.closed.frontier_subset sW
  rw [Set.image_comp,aBM.toRectangle_image,himage]
  exact (and_iff_left hmaps).trans
    (acjr U hR he hδ hδr hr1.le horder j b hp)
omit [T2Space X] in
theorem acjt
    (U : af0 e R W S T C D f₀ f₁)
    {r δ t₀ t₁ : ℝ} (j : Bool) {k : P2 → X}
    (hleft : ∀ t ∈ I, k (0,t) = a2n U r (true,if j then false else true)
      (0,(1-t)*t₀+t*t₁))
    (hright : ∀ t ∈ I, k (1,t) = a2n U r (false,if j then true else false)
      (0,(1-t)*t₀+t*t₁)) (b : Bool) {t : ℝ} (ht : t ∈ I) :
    aIW U r δ t₀ t₁ j b (0,t) =
      (k ∘ aBM.toRectangle) (a2l b t) := by
  have hcenter : aIW U r δ t₀ t₁ j b (0,t) =
      a2n U r (b,if j then !b else b) (0,(1-t)*t₀+t*t₁) := by
    simp only [aIW,Function.comp_apply,cM5,mul_zero]
  rw [hcenter]
  cases b
  · simpa [a2l,sign] using (hright t ht).symm
  · simpa [a2l,sign] using (hleft t ht).symm
end PoincareMT.aY.dO.Annuli.aqN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem z7E
    {A Q : l5.{u}}
    (T : Qa CylModel (𝓡 3) e8 A.carrier ∞)
    {G : Type*} [Group G] [MulAction G A.carrier]
    (q : A.carrier → Q.carrier)
    (hq : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ q)
    (hcover : IsQuotientCoveringMap q G)
    (c : Qb e8 Q.carrier)
    (hc : Qc CylModel (𝓡 3) ∞ c c.source)
    (hci : Qc (𝓡 3) CylModel ∞ c.symm c.target)
    {δ : ℝ} (hδ : 0 < δ) (hsource : c.source = univ ×ˢ Ioo (-δ) δ) :
    (∃ B : ahm Q,
      frontier B.closedBall = range (fun z : aZ => c (z, 0))) ∨
    (∃ η : ℝ, 0 < η ∧ η < δ ∧
      ∃ D : Qa CylModel (𝓡 3) e8 A.carrier ∞,
        ∀ p : e8, |p.2| < η → q (D p) = c p) := by
  classical
  let z₀ : aZ := Classical.choice inferInstance
  obtain ⟨a₀, ha₀⟩ := hcover.surjective (c (z₀, 0))
  obtain ⟨C, hCs, _, hC, hCi, hqC⟩ :=
    z7F q hq hcover.isCoveringMap c hc hci hδ hsource z₀ a₀ ha₀
  rcases z7G A T C hC hCi
    hδ (hCs.trans hsource) with ⟨B, hB⟩ | ⟨η, hη, hηδ, D, hD⟩
  · have hA : IsPreconnected (univ : Set A.carrier) := by
      have heq : T '' (univ : Set e8) = univ :=
        image_univ_of_surjective T.surjective
      rw [← heq]
      exact isPreconnected_univ.image T T.contMDiff.continuous.continuousOn
    have amp : ¬ IsCompact (univ : Set A.carrier) := by
      intro hcompact
      apply noncompact_univ e8
      have heq : T.symm '' (univ : Set A.carrier) = univ :=
        image_univ_of_surjective T.symm.surjective
      rw [← heq]
      exact hcompact.image T.symm.contMDiff.continuous
    have hzero (z : aZ) : (z, (0 : ℝ)) ∈ c.source := by
      rw [hsource]
      exact ⟨mem_univ _, neg_lt_zero.mpr hδ, hδ⟩
    have hinj : Function.Injective (fun z : aZ => c (z, 0)) := by
      intro z w hzw
      exact congrArg Prod.fst (c.injOn (hzero z) (hzero w) hzw)
    obtain ⟨B', _, _, hB'⟩ := z7H hA amp
      q hq hcover (fun z : aZ => c (z, 0)) hinj
      (fun z : aZ => C (z, 0)) (fun z => hqC _ (hzero z)) B hB
    exact Or.inl ⟨B', hB'⟩
  · right
    refine ⟨η, hη, hηδ, D, fun p hp => ?_⟩
    rw [hD p hp]
    apply hqC p
    rw [hsource]
    exact ⟨mem_univ _, abs_lt.mp (hp.trans hηδ)⟩
theorem qEQ
    {A Q : l5.{u}}
    (T : Qa CylModel (𝓡 3) e8 A.carrier ∞)
    {G : Type*} [Group G] [MulAction G A.carrier]
    (q : A.carrier → Q.carrier)
    (hq : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ q)
    (hcover : IsQuotientCoveringMap q G)
    (c : Qb e8 Q.carrier)
    (hc : Qc CylModel (𝓡 3) ∞ c c.source)
    (hci : Qc (𝓡 3) CylModel ∞ c.symm c.target)
    {δ : ℝ} (hδ : 0 < δ) (hsource : univ ×ˢ Ioo (-δ) δ ⊆ c.source) :
    (∃ B : ahm Q,
      frontier B.closedBall = range (fun z : aZ => c (z, 0))) ∨
    (∃ η : ℝ, 0 < η ∧ η < δ ∧
      ∃ D : Qa CylModel (𝓡 3) e8 A.carrier ∞,
        ∀ p : e8, |p.2| < η → q (D p) = c p) := by
  let V : Set e8 := univ ×ˢ Ioo (-δ) δ
  let d := c.restr V
  have hV : IsOpen V := isOpen_univ.prod isOpen_Ioo
  have hds : d.source = V :=
    (c.restr_source' V hV).trans (inter_eq_right.mpr hsource)
  exact z7E T q hq hcover d
    (hc.mono (fun _ h => h.1)) (hci.mono (fun _ h => h.1)) hδ hds
end PoincareMT.M38
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
theorem aaec
    (A : l5.{u}) (C : bhy A.carrier) :
    ∃ (r : ℝ) (f g : e8 → A.carrier),
      0 < r ∧ r < 1 / 32 ∧
      Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
        (univ ×ˢ Ioo (-1 : ℝ) 1) ∧
      Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ g
        (univ ×ˢ Ioo (-1 : ℝ) 1) ∧
      f '' (univ ×ˢ Ioo (-1 : ℝ) 1) = C.ayh ∧
      g '' (univ ×ˢ Ioo (-1 : ℝ) 1) = C.aGn ∧
      (∀ p, f (-p.1, -p.2) = f p) ∧ (∀ p, g (-p.1, -p.2) = g p) ∧
      (∀ x ∈ univ ×ˢ Ioo (-1 : ℝ) 1, ∀ y ∈ univ ×ˢ Ioo (-1 : ℝ) 1,
        f x = f y ↔ x = y ∨ x = (-y.1, -y.2)) ∧
      (∀ x ∈ univ ×ˢ Ioo (-1 : ℝ) 1, ∀ y ∈ univ ×ˢ Ioo (-1 : ℝ) 1,
        g x = g y ↔ x = y ∨ x = (-y.1, -y.2)) ∧
      (∀ (z : aZ) (t : ℝ), t ∈ Ioo (1 - r) 1 →
        f (z, t) = C.collar (z, 2 * (t - 1))) ∧
      (∀ (z : aZ) (t : ℝ), t ∈ Ioo (1 - r) 1 →
        g (z, t) = C.collar (z, 2 * (1 - t))) := by
  obtain ⟨r₀, B₀, E₀, hr₀, _, h₀⟩ := mBi A C
  obtain ⟨r₁, B₁, E₁, hr₁, _, h₁⟩ := qIF A C
  obtain ⟨q₀, hq₀, hf₀, _, hi₀, hg₀⟩ := qIC B₀
  obtain ⟨q₁, hq₁, hf₁, _, hi₁, hg₁⟩ := qIC B₁
  let r := min (min (r₀ / 2) (r₁ / 2)) (1 / 64)
  have hr : 0 < r := lt_min (lt_min (half_pos hr₀) (half_pos hr₁)) (by norm_num)
  have cru : r ≤ r₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hrr₁ : r ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have dsP : r ≤ 1 / 64 := min_le_right _ _
  let f := E₀.map ∘ q₀
  let g := E₁.map ∘ q₁
  have mBj (p : e8) (hp : p ∈ univ ×ˢ Ioo (-1 : ℝ) 1) :
      q₀ p ∈ B₀.closedBallᶜ := hi₀.subset (mem_image_of_mem _ hp)
  have dx5 (p : e8) (hp : p ∈ univ ×ˢ Ioo (-1 : ℝ) 1) :
      q₁ p ∈ B₁.closedBallᶜ := hi₁.subset (mem_image_of_mem _ hp)
  have hl₀ : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
      (univ ×ˢ Ioo (-1 : ℝ) 1) := by
    rintro ⟨p, hp⟩
    let e := bM7 E₀
      (bGR B₀ 1 (by norm_num)).isClosed.isOpen_compl
      C.bC6
    exact (hq₀ p).comp (𝓡 3) A.carrier
      (e.isLocalDiffeomorphAt _ _ _ (mBj p hp))
  have hl₁ : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ g
      (univ ×ˢ Ioo (-1 : ℝ) 1) := by
    rintro ⟨p, hp⟩
    let e := bM7 E₁
      (bGR B₁ 1 (by norm_num)).isClosed.isOpen_compl
      C.bAM
    exact (hq₁ p).comp (𝓡 3) A.carrier
      (e.isLocalDiffeomorphAt _ _ _ (dx5 p hp))
  refine ⟨r, f, g, hr, by linarith, hl₀, hl₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [image_comp, hi₀, E₀.aoi]
  · rw [image_comp, hi₁, E₁.aoi]
  · intro p
    exact congrArg E₀.map ((hf₀ _ _).mpr (Or.inr rfl))
  · intro p
    exact congrArg E₁.map ((hf₁ _ _).mpr (Or.inr rfl))
  · intro x hx y hy
    change E₀.map (q₀ x) = E₀.map (q₀ y) ↔ _
    exact (E₀.tA.injOn.eq_iff (mBj x hx) (mBj y hy)).trans (hf₀ x y)
  · intro x hx y hy
    change E₁.map (q₁ x) = E₁.map (q₁ y) ↔ _
    exact (E₁.tA.injOn.eq_iff (dx5 x hx) (dx5 y hy)).trans (hf₁ x y)
  · intro z t ht
    have hs : |2 * (1 - t)| ≤ 1 / 16 := by
      rw [abs_of_pos (by linarith [ht.2])]
      linarith [ht.1, ht.2]
    have ht' : 1 - 2 * (1 - t) / 2 = t := by ring
    have he := hg₀ z (2 * (1 - t)) hs
    rw [ht'] at he
    change E₀.map (q₀ (z, t)) = _
    rw [he, h₀ z (2 * (t - 1)) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    rw [show 1 + 2 * (1 - t) = 1 - 2 * (t - 1) by ring]
  · intro z t ht
    have hs : |2 * (1 - t)| ≤ 1 / 16 := by
      rw [abs_of_pos (by linarith [ht.2])]
      linarith [ht.1, ht.2]
    have ht' : 1 - 2 * (1 - t) / 2 = t := by ring
    have he := hg₁ z (2 * (1 - t)) hs
    rw [ht'] at he
    change E₁.map (q₁ (z, t)) = _
    rw [he, h₁ z (2 * (1 - t)) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
end PoincareMT.M38
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
attribute [local instance] dfE dHm
theorem qFu
    (A : l5.{u})
    (D : Qa ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e8 A.carrier ∞) :
    ∃ e : Qb A.carrier aqG.{u}.carrier,
      e.source = univ ∧ Qc (𝓡 3) (𝓡 3) ∞ e e.source ∧
      Qc (𝓡 3) (𝓡 3) ∞ e.symm e.target := by
  let l : Qa (𝓡 3) (𝓡 3) cZ aQM.{u}.carrier ∞ := {
    toEquiv := (Homeomorph.ulift : aQM.{u}.carrier ≃ₜ cZ).symm.toEquiv
    contMDiff_toFun := dfF cZ
    contMDiff_invFun := dfG cZ }
  let j := (D.symm.toPartialDiffeomorph.trans Poincare.bDJ).trans
    l.toPartialDiffeomorph
  have hjs : j.source = univ := by
    simp [j, PartialDiffeomorph.trans, Diffeomorph.toPartialDiffeomorph]
  obtain ⟨e, he, hs, hi⟩ := kax
    (mzC j.toOpenPartialHomeomorph
      j.contMDiffOn_toFun j.contMDiffOn_invFun) j.open_source j.open_target
  exact ⟨e, he.trans hjs, hs, hi⟩
theorem aacW
    (Q : l5.{u}) [CompactSpace Q.carrier] (B : aYj Q)
    (D : Qa ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e8
      (c4g Q B.projection B.a12).carrier ∞)
    {K : Set Q.carrier} (hK : IsConnected K)
    (kO : Disjoint K (range (fun z : aZ =>
      dsK Q B.projection B.a12 (D (z, 0))))) :
    ∃ e : Qb Q.carrier aqG.{u}.carrier,
      K ⊆ e.source ∧ Qc (𝓡 3) (𝓡 3) ∞ e e.source ∧
      Qc (𝓡 3) (𝓡 3) ∞ e.symm e.target := by
  let A := c4g Q B.projection B.a12
  let q := dsK Q B.projection B.a12
  let U := (range (fun z : aZ => q (D (z, 0))))ᶜ
  have hq := gPO Q B.projection B.a12
  obtain ⟨b, hb⟩ := hK.nonempty
  obtain ⟨a, ha⟩ := a03.dGF B.projection b
  change q a = b at ha
  have hU : IsOpen U := (isCompact_range
    (hq.contMDiff.continuous.comp (D.contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const)))).isClosed.isOpen_compl
  have hKU : K ⊆ U := disjoint_left.mp kO
  have hKa : q a ∈ K := ha.symm ▸ hb
  let C := connectedComponentIn (q ⁻¹' U) a
  let : Nonempty A.carrier := ⟨a⟩
  let : LocallyConnectedSpace A.carrier := ChartedSpace.locallyConnectedSpace cZ _
  have hcompact : IsCompact (closure C) := qHQ Q B D a
  have hKC : K ⊆ q '' C := mz0 q
    hq.contMDiff.continuous hq.isLocalHomeomorph.isOpenMap hU (hKU hKa)
    hcompact hK.isPreconnected hKU hKa
  obtain ⟨d, hds, hdt, _⟩ := aacX q hq
    (hU.preimage hq.contMDiff.continuous).connectedComponentIn
    (aacY Q B D a)
  obtain ⟨s, hss, hs, hi⟩ := qFu A D
  let s' : PartialDiffeomorph (𝓡 3) (𝓡 3) A.carrier aqG.{u}.carrier ∞ := {
    toPartialEquiv := s.toPartialEquiv
    open_source := s.open_source
    open_target := s.open_target
    contMDiffOn_toFun := hs
    contMDiffOn_invFun := hi }
  let e := d.symm.trans s'
  refine ⟨e.toOpenPartialHomeomorph, ?_, e.contMDiffOn_toFun, e.contMDiffOn_invFun⟩
  intro y hy
  refine ⟨hdt.symm ▸ hKC hy, ?_⟩
  change d.symm y ∈ s.source
  rw [hss]
  exact mem_univ _
end PoincareMT.M38
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M38
theorem aaaA
    (Q : l5.{u})
    {G : Type*} [Group G] [Finite G] [MulAction G vG]
    (q : vG → Q.carrier)
    (hq : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ q)
    (hsurj : Function.Surjective q)
    (e : G → Qa (𝓡 3) (𝓡 3) vG vG ∞)
    (he : ∀ (g : G) (x : vG), e g x = g • x)
    (av3 : ∀ (g : G) (x : vG), q (g • x) = q x)
    (hfree : ∀ (g : G) (x : vG), g • x = x → g = 1)
    (hfibers : ∀ x y : vG, q x = q y → ∃ g : G, y = g • x)
    (f : aZ → Q.carrier)
    (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (p : Q.carrier) (hp : p ∉ range f) :
    ∃ B : ahm Q, frontier B.closedBall = range f := by
  classical
  obtain ⟨L, hL, hqL, hmul, hdisj, _⟩ :=
    aaau q hq hsurj e he av3 hfree hfibers f hf
  obtain ⟨p₀, hp₀⟩ := hsurj p
  let d : Qa (𝓡 3) (𝓡 3) vG aqG.{u}.carrier ∞ := {
    toEquiv := (Homeomorph.ulift : aqG.{u}.carrier ≃ₜ vG).symm.toEquiv
    contMDiff_toFun := dfF vG
    contMDiff_invFun := dfG vG }
  let F : G → aZ → aqG.{u}.carrier := fun g => d ∘ L g
  have hF (g : G) : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (F g) :=
    (hL g).emA d.isLocalDiffeomorph
      (d.injective.comp (hL g).isEmbedding.injective)
  have hpF (g : G) : d p₀ ∉ range (F g) := by
    rintro ⟨z, hz⟩
    have hz' : L g z = p₀ := d.injective hz
    exact hp ⟨z, (hqL g z).symm.trans (by rw [hz', hp₀])⟩
  choose B hB hpB using fun g => qGq
    (F g) (hF g) (d p₀) (hpF g)
  let E : G → Qa (𝓡 3) (𝓡 3)
      aqG.{u}.carrier aqG.{u}.carrier ∞ :=
    fun g => d.symm.trans ((e g).trans d)
  have hE (g : G) (x : aqG.{u}.carrier) :
      E g x = d (g • d.symm x) := by
    change d (e g (d.symm x)) = _
    rw [he]
  have fTX (x) : E 1 x = x := by rw [hE, one_smul, d.apply_symm_apply]
  have fjU (g) : (E g).symm = E g⁻¹ := by
    apply Diffeomorph.ext
    intro x
    apply (E g).injective
    change (E g) ((E g).symm x) = (E g) ((E g⁻¹) x)
    rw [(E g).apply_symm_apply, hE, hE, d.symm_apply_apply, smul_inv_smul,
      d.apply_symm_apply]
  let π : aqG.{u}.carrier → Q.carrier := q ∘ d.symm
  have hπ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ π :=
    fun x => (d.symm.isLocalDiffeomorph x).comp (𝓡 3) Q.carrier (hq (d.symm x))
  have aaaB (x y) (hxy : π x = π y) : ∃ g : G, y = E g x := by
    obtain ⟨g, hg⟩ := hfibers (d.symm x) (d.symm y) hxy
    exact ⟨g, by rw [hE, ← hg, d.apply_symm_apply]⟩
  have fq (g i : G) : frontier (B (g • i)).closedBall =
      E g '' frontier (B i).closedBall := by
    rw [hB, hB, ← range_comp]
    apply congrArg range
    funext z
    change d (L (g * i) z) = E g (d (L i z))
    rw [hmul, hE, d.symm_apply_apply]
  have hdisjoint (i j : G) (hij : i ≠ j) :
      Disjoint (frontier (B i).closedBall) (frontier (B j).closedBall) := by
    rw [hB, hB]
    apply disjoint_left.mpr
    rintro x ⟨a, ha⟩ ⟨b, hb⟩
    exact disjoint_left.mp (hdisj i j hij) (mem_range_self a)
      ⟨b, d.injective (hb.trans ha.symm)⟩
  obtain ⟨i, D, _, hD⟩ := aaaC π hπ E fTX fjU
    aaaB (fun g i hi => by
      change g * i = i at hi
      exact mul_right_cancel (hi.trans (one_mul i).symm))
    B fq hdisjoint (d p₀) hpB
  refine ⟨D, hD.trans ?_⟩
  rw [hB, ← range_comp]
  apply congrArg range
  funext z
  change q (d.symm (d (L i z))) = f z
  rw [d.symm_apply_apply, hqL]
end PoincareMT.M38
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
theorem aaaz
    {ι : Type*} [Finite ι] {U : Set aqG.{u}.carrier}
    (hU : IsOpen U) (hconnected : IsConnected U)
    (f : ι → aZ → aqG.{u}.carrier)
    (hf : ∀ i, Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (f i))
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (range (f i)) (range (f j)))
    (afW : frontier U = ⋃ i, range (f i)) :
    ∃ B : ι → ahm aqG.{u},
      (∀ i, frontier (B i).closedBall = range (f i)) ∧
      (∀ i j, i ≠ j → Disjoint (B i).closedBall (B j).closedBall) ∧
      U = (⋃ i, (B i).closedBall)ᶜ := by
  classical
  obtain ⟨p, hp⟩ := hconnected.nonempty
  have hUf (i : ι) : Disjoint U (range (f i)) := by
    apply disjoint_left.mpr
    intro y hy hyf
    have auv : y ∈ frontier U := afW.symm ▸ mem_iUnion.mpr ⟨i, hyf⟩
    exact auv.2 (hU.interior_eq.symm ▸ hy)
  have hpf (i : ι) : p ∉ range (f i) := fun h => disjoint_left.mp (hUf i) hp h
  choose B hB hpB using fun i => qGq (f i) (hf i) p (hpf i)
  have hclosed (i) : IsClosed (B i).closedBall :=
    (bGR (B i) 1 (by norm_num)).isClosed
  have hUB (i) : U ⊆ (B i).closedBallᶜ := by
    rcases f4M (hclosed i) hconnected.isPreconnected
        ((hB i).symm ▸ hUf i) with hin | hout
    · exact (hpB i (interior_subset (hin hp))).elim
    · exact hout
  have mAw (i) : frontier (B i).closedBall ⊆ closure U := by
    intro y hy
    exact frontier_subset_closure (afW.symm ▸ mem_iUnion.mpr ⟨i, hB i ▸ hy⟩)
  have mAx (i) : closure U ⊆ (interior (B i).closedBall)ᶜ :=
    closure_minimal (fun y hy h => hUB i hy (interior_subset h)) isOpen_interior.isClosed_compl
  have hsep (i j : ι) (hij : i ≠ j) : Disjoint (B i).closedBall (B j).closedBall := by
    have cW : Disjoint (frontier (B i).closedBall) (frontier (B j).closedBall) := by
      rw [hB, hB]
      exact hdisjoint i j hij
    have aF5 (k l : ι)
        (hkl : Disjoint (frontier (B k).closedBall) (frontier (B l).closedBall))
        (hsub : (B k).closedBall ⊆ (B l).closedBall) : False := by
      obtain ⟨y, hy⟩ := (f4V (B k)).nonempty
      exact mAx l (mAw k hy)
        (iKv (hclosed k) hsub hkl
          ((hclosed k).frontier_subset hy))
    rcases qGr (B i) (B j) cW p (hpB i) (hpB j) with
      h | h | h
    · exact h
    · exact (aF5 i j cW h).elim
    · exact (aF5 j i cW.symm h).elim
  refine ⟨B, hB, hsep, Subset.antisymm ?_ ?_⟩
  · intro y hy hunion
    obtain ⟨i, hi⟩ := mem_iUnion.mp hunion
    exact hUB i hy hi
  · let : ConnectedSpace vG := isConnected_iff_connectedSpace.mp
      (isConnected_sphere
        (Module.one_lt_rank_of_one_lt_finrank (by simp))
        (0 : EuclideanSpace ℝ (Fin 4)) zero_le_one)
    let : ConnectedSpace aqG.{u}.carrier :=
      (Homeomorph.ulift : aqG.{u}.carrier ≃ₜ vG).connectedSpace_iff.mpr
        inferInstance
    have hc := mAy
      (show IsPreconnected (univ : Set aqG.{u}.carrier) from isPreconnected_univ)
      B hsep p hpB
    apply hc.isPreconnected.subset_of_closure_inter_subset hU
      ⟨p, by simpa only [mem_compl_iff, mem_iUnion, not_exists] using hpB, hp⟩
    rintro y ⟨a3k, aoF⟩
    by_contra hyU
    have auv : y ∈ frontier U := ⟨a3k, by simpa only [hU.interior_eq] using hyU⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (afW ▸ auv)
    exact aoF (mem_iUnion.mpr ⟨i, (hclosed i).frontier_subset ((hB i).symm ▸ hi)⟩)
end PoincareMT.M38
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M38
attribute [local instance] bvX.az6
  bvX.aEV bvX.aKT
noncomputable def qH7 (A : l5.{u})
    (x : A.carrier) {kind : bay}
    (C : bvX kind (connectedComponent x)) :
    l5.{u} := by
  let e := (iKw A x C).toHomeomorph
  letI : MeasurableSpace C.model := borel C.model
  exact {
    carrier := C.model
    topologicalSpace := inferInstance
    measurableSpace := inferInstance
    borelSpace := ⟨rfl⟩
    chartedSpace := inferInstance
    isManifold := inferInstance
    t2Space := e.t2Space
    t3Space := e.t3Space
    abd := e.symm.secondCountableTopology }
theorem qIb
    (A : l5.{u}) (C : bhy A.carrier) :
    Nonempty (aAG
      ![aTR.{u}, aTR.{u}] A) := by
  obtain ⟨S⟩ := aadF A C
  have hnon : Nonempty aTR.{u}.carrier :=
    ⟨S.aP1.map 0⟩
  let U := qFH aTR.{u} aTR.{u} hnon hnon
  exact ⟨U.toAssembly.tail ⟨aTR, aTR, ⟨U⟩, ⟨S⟩⟩⟩
theorem aadG
    (A : l5.{u}) (x : A.carrier)
    (C : aDp .cmQ
      (connectedComponent x)) :
    Nonempty (aAG
      ![aTR.{u}, aTR.{u}] (av7 A x)) := by
  let Q := qH7 A x C.bI9
  obtain ⟨S⟩ := qIb Q
    (Classical.choice C.bI9.aZO)
  exact eZC S (iKw A x C.bI9).symm
theorem qIc
    (N : aKf.{u}) (F : kW.{u}) (t : ℝ)
    (x : (F.slice t).carrier) (hx : IsCompact (connectedComponent x))
    (adh : ∀ y ∈ connectedComponent x,
      ajR F t y F.parameters.epsilon F.parameters.C)
    (hepsilon : F.parameters.epsilon ≤ N.l8) :
    ∃ n : ℕ, ∃ D : Fin n → l5.{u},
      (∀ j, IsCompact (univ : Set (D j).carrier)) ∧
      (∀ j, IsConnected (univ : Set (D j).carrier)) ∧
      (∀ j, Nonempty (aYj (D j)) ∨
        Nonempty (a4J (D j))) ∧
      Nonempty (aAG D (av7 (F.slice t) x)) := by
  have hcompact : IsCompact (univ : Set (av7 (F.slice t) x).carrier) :=
    isCompact_univ_iff.mpr (isCompact_iff_compactSpace.mp hx)
  rcases aadz N F t x hx adh hepsilon with hb | hp | hd
  · exact ⟨1, fun _ => av7 (F.slice t) x, fun _ => hcompact,
      fun _ => eA1 _ _, fun _ => Or.inl hb,
      ⟨(fsb (av7 (F.slice t) x)).toAssembly⟩⟩
  · exact ⟨1, fun _ => av7 (F.slice t) x, fun _ => hcompact,
      fun _ => eA1 _ _, fun _ => Or.inr hp,
      ⟨(fsb (av7 (F.slice t) x)).toAssembly⟩⟩
  · refine ⟨2, ![aTR, aTR], ?_, ?_, ?_,
      aadG (F.slice t) x (Classical.choice hd)⟩
    · intro j
      fin_cases j <;> exact eBc.compact
    · intro j
      fin_cases j <;> exact eBc.connected
    · intro j
      fin_cases j <;> exact Or.inr ⟨eBc⟩
end PoincareMT.M38
end
