/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Homeomorph.Lemmas
import PoincareCore.Part318
import PoincareCore.Part316
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => AddCircle
local notation:max "Qe" => NormedSpace
local notation:max "Qf" => Continuous
local notation:max "Qg" => IsCompact
local notation:max "Qh" => FundamentalGroup
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zDm
    {f : S2 → E3} {M : ama f} {g : S2 → E3}
    {p : S2} {e : Qa E2 S2}
    (hg : g ∈ M.tree.leaves)
    (J : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hJ : ∀ y, J y 2 = inner Real (M.v : E3) y)
    (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (hc : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (M.v : E3) (g q)) p = 0)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2)
    (F : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    {d : Qa E2 S2} {s u : Real} (hs : 0 < s) (hu : 0 < u)
    (hd : closedBall (0 : E2) u ⊆ d.source)
    (hea : ∀ x ∈ closedBall (0 : E2) u, Real.sqrt s • x ∈ e.source)
    (hmatch : ∀ x ∈ closedBall (0 : E2) u,
      F (d x) = g (e (Real.sqrt s • x))) :
    ∃ r δ : Real, 0 < r ∧ 0 < δ ∧ agC r ⊆ e.source ∧
      ∃ R : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ x ∈ agC r, R x = Saddle.toE2 (J (g (e x)))) ∧
        ∀ x ∈ agC r, ∀ t ∈ Icc (-δ) δ,
          (Saddle.toE3 (R x) (inner Real (M.v : E3) (g p) + t) ∈ J '' range g ↔
            -x 0 ^ 2 + x 1 ^ 2 = t) ∧
          (Saddle.toE3 (R x) (inner Real (M.v : E3) (g p) + t) ∈
            J '' (F '' sphere (0 : E3) 1) ↔ -x 0 ^ 2 + x 1 ^ 2 = t) := by
  obtain ⟨a, b, ha, hb, has, R, hR, oW⟩ :=
    zC9 hg J hJ he0 hep he hei hc zF
  have hge := M.tree.bhS hg
  obtain ⟨U, hU, hpoint, agh⟩ := Saddle.Nested.mpC
    hge.contMDiff.continuous hge.isEmbedding.injective F J hs (le_refl (0 : Real))
    (by simpa using mul_pos (Real.sqrt_pos.mpr hs) hu) hd hea hmatch
  have hpU : J (g p) ∈ U := by
    apply hpoint
    exact ⟨0, by simp [agC], by simp only [hep]⟩
  let c := inner Real (M.v : E3) (g p)
  let L : E2 × Real → E3 := fun z => Saddle.toE3 (R z.1) (c + z.2)
  have hL : Qf L := by
    apply ContDiff.continuous (n := ∞) (𝕜 := Real)
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff.comp
        (R.contMDiff.contDiff.comp contDiff_fst)
    · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff.comp
        (R.contMDiff.contDiff.comp contDiff_fst)
    · exact contDiff_const.add contDiff_snd
  have hL0 : L (0, 0) = J (g p) := by
    have hR0 := hR 0 (by simp [agC, ha.le])
    rw [hep] at hR0
    ext i
    fin_cases i
    · exact congrArg (fun x : E2 => x 0) hR0
    · exact congrArg (fun x : E2 => x 1) hR0
    · simpa [L, Saddle.toE3, c] using (hJ (g p)).symm
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp
    ((hU.preimage hL).mem_nhds (show (0, 0) ∈ L ⁻¹' U by
      change L (0, 0) ∈ U
      rwa [hL0]))
  let r := min a ε / 4
  let δ := min b ε / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hra : r ≤ a := by dsimp [r]; linarith [min_le_left a ε]
  have hrε : 2 * r < ε := by dsimp [r] at hr ⊢; linarith [min_le_right a ε]
  have hδb : δ ≤ b := by dsimp [δ]; linarith [min_le_left b ε]
  have hδε : δ < ε := by dsimp [δ] at hδ ⊢; linarith [min_le_right b ε]
  have hsub : agC r ⊆ agC a := fun x hx =>
    ⟨hx.1.trans hra, hx.2.trans hra⟩
  refine ⟨r, δ, hr, hδ, hsub.trans has, R, fun x hx => hR x (hsub hx), ?_⟩
  intro x hx t ht
  have ht' : t ∈ Icc (-b) b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have adD := oW x (hsub hx) t ht'
  have lU : L (x, t) ∈ U := by
    apply hεU
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, Real.dist_eq, sub_zero]
    exact ⟨(mem_closedBall_zero_iff.mp (eeB hr.le hx)).trans_lt hrε,
      (abs_le.mpr ht).trans_lt hδε⟩
  refine ⟨adD, ?_⟩
  have heq : L (x, t) ∈ J '' range g ↔
      L (x, t) ∈ (F.trans J) '' sphere (0 : E3) 1 := by
    have hm := Set.ext_iff.mp agh (L (x, t))
    simpa only [mem_inter_iff, lU, and_true] using hm
  have himage : (F.trans J) '' sphere (0 : E3) 1 =
      J '' (F '' sphere (0 : E3) 1) := by
    rw [image_image]
    rfl
  rw [himage] at heq
  exact heq.symm.trans adD
end Poincare.Manifold.kG.akl.Terminal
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
  {D : a9E step K j R Rim}
namespace f9O
variable (F : f9O D)
noncomputable def composite : I → t.Carrier ≃ₜ t.Carrier :=
  a7j F.motion (List.finRange F.size)
theorem mV8
    (hcard : ∀ q ∈ K.faces, q.card ≤ 3)
    (a b : K.space) (hab : a ≠ b)
    (hpair : (step.projection ∘ step.inclusion) (F.composite 1 (D.endpoint a)) =
      (step.projection ∘ step.inclusion) (F.composite 1 (D.endpoint b))) :
    Nonempty (b3w s.charts (step.projection ∘ step.inclusion)
      (F.composite 1 ∘ D.endpoint) K.space (s.projection ⁻¹' R) a b) := by
  classical
  let p := step.projection ∘ step.inclusion
  let l := List.finRange F.size
  have hl : l.Nodup := List.nodup_finRange _
  let H := F.composite 1
  let Changed := ⋃ k ∈ l, p '' (F.small k ∪ F.motion k 1 '' F.small k)
  have himage (G : t.Carrier ≃ₜ t.Carrier) :
      (G ∘ D.endpoint) '' K.space = G '' (D.endpoint '' K.space) :=
    (image_image G D.endpoint K.space).symm
  change p (H (D.endpoint a)) = p (H (D.endpoint b)) at hpair
  have hPV (k : Fin F.size) : p '' (F.small k ∪ F.motion k 1 '' F.small k) ⊆ F.window k := by
    rintro y ⟨x, hx | ⟨z, hz, rfl⟩, rfl⟩
    · exact F.dhj k hx
    · exact gTK (F.motion k 1) (F.outside k 1) (F.dhj k hz)
  by_cases hy : p (H (D.endpoint a)) ∈ Changed
  · obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.mp hy
    have hyV := hPV k hyk
    have hval (x : t.Carrier) (hx : p (F.motion k 1 x) ∈ F.window k ∨ p (H x) ∈ F.window k) :
        H x = F.motion k 1 x :=
      mPu p F.motion F.window F.outside F.disjoint
        l hl 1 hk hx
    have ha := hval (D.endpoint a) (Or.inr hyV)
    have hb := hval (D.endpoint b) (Or.inr (hpair ▸ hyV))
    have iQ2 : p (F.motion k 1 (D.endpoint a)) = p (F.motion k 1 (D.endpoint b)) := by
      simpa only [ha, hb] using hpair
    obtain ⟨B, hBV⟩ := F.crossings k a b hab iQ2 (ha ▸ hyk)
    refine ⟨B.transport ha hb ?_⟩
    intro A₀ z hz
    change z ∈ p '' ((H ∘ D.endpoint) '' K.space ∩ A₀) ↔
      z ∈ p '' ((F.motion k 1 ∘ D.endpoint) '' K.space ∩ A₀)
    rw [himage H, himage (F.motion k 1)]
    exact mPv p F.motion F.window F.outside F.disjoint
      l hl 1 hk (D.endpoint '' K.space) A₀ (hBV hz)
  · have hclosed : IsClosed Changed := mPw p
      (step.projection.continuous.comp step.inclusion.continuous)
        F.motion F.small F.compact l 1
    have hval (x : A) (hx : x ∈ K.space)
        (hz : p (D.endpoint x) ∉ Changed ∨ p (H (D.endpoint x)) ∉ Changed) :
        H (D.endpoint x) = D.endpoint x :=
      mPx p F.motion F.window F.outside F.disjoint
        (D.endpoint '' K.space) F.small F.dhj F.eie l hl 1
        (mem_image_of_mem D.endpoint hx) hz
    have ha := hval a a.property (Or.inr hy)
    have hb := hval b b.property (Or.inr (hpair ▸ hy))
    have ea2 : D.projected a = D.projected b := by
      change p (D.endpoint a) = p (D.endpoint b)
      simpa only [ha, hb] using hpair
    have bjy : p (D.endpoint a) ∉ Changed := ha ▸ hy
    have hex : D.projected a ∉ D.cw7 := by
      intro he
      have heD : D.projected a ∈ D.cMB := ⟨he, a,
        ⟨a.property, b, b.property, ea2, fun h ↦ hab (Subtype.ext h)⟩, rfl⟩
      obtain ⟨k, x, hx, hval⟩ := mem_iUnion.mp (F.cover heD)
      exact bjy (mem_iUnion₂.mpr ⟨k, List.mem_finRange _, x, Or.inl hx, hval⟩)
    obtain ⟨w, T, ae0, hpoint, hsource, _, hPL, _, _, hleft, hright⟩ :=
      D.gVd hcard a.property b.property
        (fun h ↦ hab (Subtype.ext h)) ea2 hex Changedᶜ hclosed.isOpen_compl bjy
    let B : b3w s.charts p D.endpoint K.space
        (s.projection ⁻¹' R) a b := {
      window := w
      chart := T
      labels := ae0
      point := hpoint
      source := fun _ hz ↦ (hsource hz).2.2
      compatible := hPL
      blR := fun z hz ↦ (hleft z hz).trans
        ⟨fun h ↦ ⟨h, interior_subset (hsource hz).2.1⟩, And.left⟩
      blS := fun z hz ↦ (hright z hz).trans
        ⟨fun h ↦ ⟨h, interior_subset (hsource hz).2.1⟩, And.left⟩
      region := Or.inl (fun _ hz ↦ (hsource hz).2.1) }
    refine ⟨B.transport ha hb ?_⟩
    intro A₀ z hz
    have hzC := (hsource hz).1
    change z ∉ ⋃ k ∈ l, p '' (F.small k ∪ F.motion k 1 '' F.small k) at hzC
    have heq := mPy p F.motion F.window
      F.outside F.disjoint (D.endpoint '' K.space) F.small F.dhj F.eie
      l hl 1 A₀
    have hm := congrArg (fun Z : Set s.Carrier ↦ z ∈ Z) heq
    change z ∈ p '' ((H ∘ D.endpoint) '' K.space ∩ A₀) ↔
      z ∈ p '' (D.endpoint '' K.space ∩ A₀)
    rw [himage H]
    change z ∈ p '' (a7j F.motion l 1 '' D.endpoint '' K.space ∩ A₀) ↔ _
    exact Eq.to_iff (by simpa only [mem_sdiff, hzC, not_false_eq_true, and_true] using hm)
end f9O
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem abbM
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
    (biL : Disjoint (aac f J.space) (frontier J.space))
    (mD : ∀ x ∈ J.space, ∀ y ∈ J.space, x ≠ y → f x = f y →
      Nonempty (arZ e f J.space R x y))
    (τ : C3 → X) (hτ : e5 e τ (aeU L d))
    (hτR : τ '' aeU L d ⊆ interior R)
    (abD : ∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : Qd (4 * L)) = (w.2 : Qd (4 * L)))
    (hvalue : ∀ (k : Fin 2) (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
      f ((B k).chart ⟨aen L (by linarith) ((s : Qd (4 * L)), u),
        ax1 hd oT _ u⟩) = τ (a05 k u, s))
    (aHl : J.space ∩ f ⁻¹' (τ '' aeU L d) = A 0 ∪ A 1)
    (M : asJ f J.space) (i k : M.Index)
    (cEL : (fun p : m9 L d ↦ ((B 0).chart p : P2)) ''
      {p | depth L p = 0} = M.pieces i)
    (cEM : (fun p : m9 L d ↦ ((B 1).chart p : P2)) ''
      {p | depth L p = 0} = M.pieces k)
    (ba4 : ∀ x ∈ A 0, x ∈ aac f J.space → x ∈ M.pieces i)
    (a5v : ∀ x ∈ A 1, x ∈ aac f J.space → x ∈ M.pieces k) :
    ∃ g : P2 → X, e5 e g J.space ∧ MapsTo g J.space R ∧
      EqOn g f (frontier J.space) ∧
      (∀ x ∈ J.space, g x ∈ frontier R ↔ x ∈ frontier J.space) ∧
      Disjoint (aac g J.space) (frontier J.space) ∧
      Qg (aac g J.space) ∧
      (∀ x ∈ J.space, ∀ y ∈ J.space, x ≠ y → g x = g y →
        Nonempty (arZ e g J.space R x y)) ∧
      IsLocallyInjective (fun x : J.space ↦ g x) ∧
      Nonempty (asJ g J.space) ∧
      Nat.card (ConnectedComponents (aac g J.space)) <
        Nat.card (ConnectedComponents (aac f J.space)) := by
  obtain ⟨H, a, g, hH, _, _, _, cw0, _, hg, aEK, blU,
    aYq, aWN, hout, lW, ad6, af9, _⟩ :=
    abb3 e lV J hJ B ate hdis
      hd oT hb hbd f hf R hin cW τ hτ hτR abD hvalue aHl
  have hgA : g '' (A 0 ∪ A 1) ⊆ τ '' aeU L d := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨l, hl⟩ : ∃ l : Fin 2, x ∈ A l := hx.elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩)
    let p := (B l).chart.symm ⟨x, hl⟩
    have hp : ((B l).chart p : P2) = x := congrArg Subtype.val ((B l).chart.apply_symm_apply _)
    rw [← hp, ad6]
    exact cw0 l (mem_image_of_mem (a l) p.property)
  obtain ⟨j, U, V, F, hKS, hji, hjc, _, bJ1, eDh, cLj, hrel, hnew,
    hUK, hVS, hU, hV, _, eDf, _, an4⟩ :=
    abb4 J hJ (B 0) (B 1) (ate 0) (ate 1)
      hdis hd H hH f g aYq aWN hout af9 (τ '' aeU L d) aHl hgA
      M i k cEL cEM ba4 a5v
  let E := Homeomorph.setCongr M.space
  let p := E.symm.trans (M.ae4.trans E)
  have bGc (x : aac f J.space) : f (p x) = f x := M.value (E.symm x)
  have c5r (x : aac f J.space) : (p x : P2) ≠ x := M.free (E.symm x)
  have bFW (x : aac f J.space) (y : P2) (hy : y ∈ J.space)
      (hxy : f x = f y) (hne : (x : P2) ≠ y) : y = (p x : P2) :=
    M.unique (E.symm x) y hy hne hxy
  have hG : Qg (aac f J.space) := by
    rw [← M.space]
    exact M.graph.adC M.finite
  have hS := J.adC hJ
  obtain ⟨iST, f7M, egp, iSU, fvG, hlocal⟩ :=
    iSL hKS bJ1.choose_spec.1.isCompact.isClosed
      hS hS hG p p.continuous bGc c5r bFW
      (eDk hin cW biL) mD
      j hji hjc eDh hrel hnew (hUK.trans hKS) hVS hU hV
      hf.continuousOn hg.continuousOn F eDf an4
  have iSV : Disjoint (aac g J.space) (frontier J.space) := by
    apply disjoint_left.mpr
    intro x hx ag8
    obtain ⟨a, ⟨b, hab, hne⟩, rfl⟩ := hnew.subset hx
    exact disjoint_left.mp biL ⟨hKS a.property, b, hKS b.property, hab, hne⟩
      ((cLj a).mp ag8)
  have oq := e2T lV J hJ hg aEK f7M
    egp fvG iSU
  obtain ⟨_, oL, _, a3i, _⟩ := M.q5p i k (B 0) (B 1)
    hd hd hdis cEL cEM ba4 a5v
  exact ⟨g, hg, aEK, lW, blU, iSV, iST, fvG, hlocal, oq,
    M.kjc hKS oL j hji hjc hnew i a3i⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem q5v
    {X ι : Type*} [Qb X] [T2Space X]
    (e : ι → Qa X V3)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (J : SimplicialComplex ℝ P2) (hJ : J.faces.Finite)
    {A : Fin 2 → Set P2} {L d b : ℝ} (B : ∀ k, azb L d (A k))
    (ate : closure (B 0).outer.inside ⊆ interior J.space)
    (ake : closure (B 1).outer.inside ⊆ (B 0).inner.inside)
    (hd : 0 < d) (oT : 4 * d < L) (hb : 0 < b) (hbd : b < d)
    (f : P2 → X) (hf : e5 e f J.space)
    (R : Set X) (hin : MapsTo f J.space R)
    (cW : ∀ x ∈ J.space, f x ∈ frontier R ↔ x ∈ frontier J.space)
    (biL : Disjoint (aac f J.space) (frontier J.space))
    (mD : ∀ x ∈ J.space, ∀ y ∈ J.space, x ≠ y → f x = f y →
      Nonempty (arZ e f J.space R x y))
    (τ : C3 → X) (hτ : e5 e τ (aeU L d))
    (hτR : τ '' aeU L d ⊆ interior R)
    (abD : ∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : Qd (4 * L)) = (w.2 : Qd (4 * L)))
    (hvalue : ∀ (k : Fin 2) (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
      f ((B k).chart ⟨aen L (by linarith) ((s : Qd (4 * L)), u),
        ax1 hd oT _ u⟩) = τ (a05 k u, s))
    (aHl : J.space ∩ f ⁻¹' (τ '' aeU L d) = A 0 ∪ A 1)
    (M : asJ f J.space) (i k : M.Index)
    (cEL : (fun p : m9 L d ↦ ((B 0).chart p : P2)) ''
      {p | depth L p = 0} = M.pieces i)
    (cEM : (fun p : m9 L d ↦ ((B 1).chart p : P2)) ''
      {p | depth L p = 0} = M.pieces k)
    (ba4 : ∀ x ∈ A 0, x ∈ aac f J.space → x ∈ M.pieces i)
    (a5v : ∀ x ∈ A 1, x ∈ aac f J.space → x ∈ M.pieces k) :
    ∃ g : P2 → X, e5 e g J.space ∧ MapsTo g J.space R ∧
      EqOn g f (frontier J.space) ∧
      (∀ x ∈ J.space, g x ∈ frontier R ↔ x ∈ frontier J.space) ∧
      Disjoint (aac g J.space) (frontier J.space) ∧
      Qg (aac g J.space) ∧
      (∀ x ∈ J.space, ∀ y ∈ J.space, x ≠ y → g x = g y →
        Nonempty (arZ e g J.space R x y)) ∧
      IsLocallyInjective (fun x : J.space ↦ g x) ∧
      Nonempty (asJ g J.space) ∧
      Nat.card (ConnectedComponents (aac g J.space)) <
        Nat.card (ConnectedComponents (aac f J.space)) := by
  obtain ⟨H, copy, a, g, hH, _, fvF, _, _, _, cw0, hg, aEK, blU,
    abbN, hout, lW, ad6, af9, _⟩ :=
    abbI e lV J hJ B ate ake
      hd oT hb hbd f hf R hin cW τ hτ abD hτR hvalue aHl
  have aas (x : closure (B 1).inner.inside) : g (H x) = f x := by
    rw [← fvF x]
    exact abbN x
  have hgA : g '' A 0 ⊆ τ '' aeU L d := by
    rintro _ ⟨x, hx, rfl⟩
    let p := (B 0).chart.symm ⟨x, hx⟩
    have hp : ((B 0).chart p : P2) = x := congrArg Subtype.val ((B 0).chart.apply_symm_apply _)
    rw [← hp, ad6]
    exact cw0 (mem_image_of_mem a p.property)
  have abbO (p : m9 L d)
      (hp : ((B 0).chart p : P2) ∈ aac f J.space) : depth L p = 0 := by
    obtain ⟨q, hq, hqp⟩ := cEL.symm.subset (ba4 _ ((B 0).chart p).property hp)
    have he : q = p := (B 0).chart.injective (Subtype.ext hqp)
    exact he ▸ hq
  have abbP (p : m9 L d)
      (hp : ((B 1).chart p : P2) ∈ aac f J.space) : depth L p = 0 := by
    obtain ⟨q, hq, hqp⟩ := cEM.symm.subset (a5v _ ((B 1).chart p).property hp)
    have he : q = p := (B 1).chart.injective (Subtype.ext hqp)
    exact he ▸ hq
  obtain ⟨j, U, V, F, hKS, hji, hjc, bJ1, _, eDh, cLj, hrel, hnew,
    hUK, hVS, hU, hV, _, eDf, _, an4⟩ :=
    abbq J hJ (B 0) (B 1) ate ake hd H hH f g
      aas hout af9 (τ '' aeU L d) aHl hgA abbO abbP
  let E := Homeomorph.setCongr M.space
  let p := E.symm.trans (M.ae4.trans E)
  have bGc (x : aac f J.space) : f (p x) = f x := M.value (E.symm x)
  have c5r (x : aac f J.space) : (p x : P2) ≠ x := M.free (E.symm x)
  have bFW (x : aac f J.space) (y : P2) (hy : y ∈ J.space)
      (hxy : f x = f y) (hne : (x : P2) ≠ y) : y = (p x : P2) :=
    M.unique (E.symm x) y hy hne hxy
  have hG : Qg (aac f J.space) := by
    rw [← M.space]
    exact M.graph.adC M.finite
  have hS := J.adC hJ
  obtain ⟨iST, f7M, egp, iSU, fvG, hlocal⟩ :=
    iSL hKS bJ1.choose_spec.1.isCompact.isClosed
      hS hS hG p p.continuous bGc c5r bFW
      (eDk hin cW biL) mD
      j hji hjc eDh hrel hnew (hUK.trans hKS) hVS hU hV
      hf.continuousOn hg.continuousOn F eDf an4
  have iSV : Disjoint (aac g J.space) (frontier J.space) := by
    apply disjoint_left.mpr
    intro x hx ag8
    obtain ⟨a, ⟨b, hab, hne⟩, rfl⟩ := hnew.subset hx
    exact disjoint_left.mp biL ⟨hKS a.property, b, hKS b.property, hab, hne⟩
      ((cLj a).mp ag8)
  have oq := e2T lV J hJ hg aEK f7M
    egp fvG iSU
  exact ⟨g, hg, aEK, lW, blU, iSV, iST, fvG, hlocal, oq,
    abbB J hJ (B 0) (B 1) ate ake hd H hH
      f g aas hout af9 M i k cEL cEM ba4 a5v⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
theorem kju
    {E Y X : Type*} [Qb E] [Qb Y]
    {S : Set E} {T : Set Y} (H : S ≃ₜ T) {f : E → X} {g : Y → X}
    (hvalue : ∀ x : S, f x = g (H x)) (x : S) :
    (x : E) ∈ aac f S ↔ (H x : Y) ∈ aac g T := by
  constructor
  · rintro ⟨_, y, hy, hxy, hne⟩
    refine ⟨(H x).property, H ⟨y, hy⟩, (H ⟨y, hy⟩).property, ?_, ?_⟩
    · rw [← hvalue, ← hvalue]
      exact hxy
    · intro heq
      exact hne (congrArg Subtype.val (H.injective (Subtype.ext heq)))
  · rintro ⟨_, y, hy, hxy, hne⟩
    refine ⟨x.property, H.symm ⟨y, hy⟩, (H.symm ⟨y, hy⟩).property, ?_, ?_⟩
    · rw [hvalue, hvalue, H.apply_symm_apply]
      exact hxy
    · intro heq
      have hh := congrArg (fun z : S ↦ (H z : Y)) (Subtype.ext heq)
      exact hne (by simpa only [H.apply_symm_apply] using hh)
def kjv
    {E Y X : Type*} [Qb E] [Qb Y]
    {S : Set E} {T : Set Y} (H : S ≃ₜ T) {f : E → X} {g : Y → X}
    (hvalue : ∀ x : S, f x = g (H x)) :
    aac f S ≃ₜ aac g T where
  toFun x := ⟨H ⟨x, x.property.1⟩,
    (kju H hvalue _).mp x.property⟩
  invFun y := ⟨H.symm ⟨y, y.property.1⟩,
    (kju H hvalue _).mpr
      (by simpa only [H.apply_symm_apply] using y.property)⟩
  left_inv x := Subtype.ext (congrArg (fun z : S ↦ (z : E))
    (H.symm_apply_apply ⟨x, x.property.1⟩))
  right_inv y := Subtype.ext (congrArg (fun z : T ↦ (z : Y))
    (H.apply_symm_apply ⟨y, y.property.1⟩))
  continuous_toFun := (continuous_subtype_val.comp
    (H.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp
    (H.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
theorem mUi
    {E Y X : Type*} [Qb E] [Qb Y]
    {S : Set E} {T : Set Y} (H : S ≃ₜ T) {f : E → X} {g : Y → X}
    (hvalue : ∀ x : S, f x = g (H x)) :
    Nat.card (ConnectedComponents (aac f S)) =
      Nat.card (ConnectedComponents (aac g T)) := by
  let D := kjv H hvalue
  let C := D.isQuotientMap.isCoinducing.connectedComponentsHomeomorph fun y ↦ by
    have aiS : D ⁻¹' {y} = {D.symm y} := by
      ext x
      exact D.toEquiv.eq_symm_apply.symm
    rw [aiS]
    exact isConnected_singleton
  exact Nat.card_congr C.toEquiv
theorem abcZ
    {E Y Z X : Type*}
    [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    [Qc Y] [Qe ℝ Y] [FiniteDimensional ℝ Y]
    [Qc Z] [Qe ℝ Z] [FiniteDimensional ℝ Z]
    {K S U : Set E} {T V : Set Y} {R : Set Z}
    {f : E → X} {g : Y → X} {G : Z → X}
    (H : R ≃ₜ T) (hH : H.f8) (hG : ∀ x : R, G x = g (H x))
    (j : K → Y) (hji : Function.Injective j) (hjc : Qf j)
    (bJ1 : ∃ J : E → Y, fF J K ∧ ∀ x : K, J x = j x)
    (eDg : ∀ x, j x ∈ T) (eDh : ∀ x, g (j x) = f x)
    (iSK : {v : Y × Y | v.1 ∈ T ∧ v.2 ∈ T ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} =
      (fun v : K × K ↦ (j v.1, j v.2)) '' {v | f v.1 = f v.2 ∧ (v.1 : E) ≠ v.2})
    (H₀ : U ≃ₜ V) (hVT : V ⊆ T)
    (hU : IsOpen ((Subtype.val : S → E) ⁻¹' U))
    (hV : IsOpen ((Subtype.val : T → Y) ⁻¹' V))
    (hHj : ∀ x : U, ∃ hx : (x : E) ∈ K, (H₀ x : Y) = j ⟨x, hx⟩)
    (hnew : aac g T ⊆ V) :
    ∃ (c : K → Z) (W : Set Z) (H₁ : U ≃ₜ W),
      (∀ x, c x = (H.symm ⟨j x, eDg x⟩ : Z)) ∧
      Function.Injective c ∧ Qf c ∧
      (∃ J : E → Z, fF J K ∧ ∀ x : K, J x = c x) ∧
      (∀ x, c x ∈ R) ∧ (∀ x, G (c x) = f x) ∧
      {v : Z × Z | v.1 ∈ R ∧ v.2 ∈ R ∧ G v.1 = G v.2 ∧ v.1 ≠ v.2} =
        (fun v : K × K ↦ (c v.1, c v.2)) '' {v | f v.1 = f v.2 ∧ (v.1 : E) ≠ v.2} ∧
      aac G R = c '' {x : K | ∃ y : K, f x = f y ∧ (x : E) ≠ y} ∧
      W ⊆ R ∧ IsOpen ((Subtype.val : R → Z) ⁻¹' W) ∧
      IsOpen ((Subtype.val : S → E) ⁻¹' U) ∧
      (∀ x : U, ∃ hx : (x : E) ∈ K, (H₁ x : Z) = c ⟨x, hx⟩) ∧
      (∀ x : U, G (H₁ x) = f x) ∧ aac G R ⊆ W := by
  let c : K → Z := fun x ↦ H.symm ⟨j x, eDg x⟩
  have hcR (x : K) : c x ∈ R := (H.symm ⟨j x, eDg x⟩).property
  have hcH (x : K) : (H ⟨c x, hcR x⟩ : Y) = j x :=
    congrArg Subtype.val (H.apply_symm_apply ⟨j x, eDg x⟩)
  have hci : Function.Injective c := by
    intro x y hxy
    apply hji
    exact (hcH x).symm.trans ((congrArg (fun z : R ↦ (H z : Y))
      (Subtype.ext hxy)).trans (hcH y))
  have hcc : Qf c := continuous_subtype_val.comp
    (H.symm.continuous.comp (hjc.subtype_mk eDg))
  have duh (x : K) : G (c x) = f x := by
    rw [hG ⟨c x, hcR x⟩, hcH, eDh]
  obtain ⟨J, hJ, hJv⟩ := bJ1
  obtain ⟨P, hP, hPv⟩ := hH.symm
  have apZ : ∃ J' : E → Z, fF J' K ∧ ∀ x : K, J' x = c x := by
    refine ⟨P ∘ J, hP.comp hJ (fun x hx ↦ ?_), ?_⟩
    · rw [hJv ⟨x, hx⟩]
      exact eDg _
    · intro x
      change P (J x) = _
      rw [hJv]
      exact (hPv ⟨j x, eDg x⟩).symm
  have hrel : {v : Z × Z | v.1 ∈ R ∧ v.2 ∈ R ∧ G v.1 = G v.2 ∧ v.1 ≠ v.2} =
      (fun v : K × K ↦ (c v.1, c v.2)) '' {v | f v.1 = f v.2 ∧ (v.1 : E) ≠ v.2} := by
    ext v
    constructor
    · rintro ⟨hv, hw, hval, hne⟩
      have hold : ((H ⟨v.1, hv⟩ : Y), (H ⟨v.2, hw⟩ : Y)) ∈
          {w : Y × Y | w.1 ∈ T ∧ w.2 ∈ T ∧ g w.1 = g w.2 ∧ w.1 ≠ w.2} := by
        refine ⟨(H _).property, (H _).property, ?_, ?_⟩
        · simpa only [← hG] using hval
        · intro hh
          exact hne (congrArg Subtype.val (H.injective (Subtype.ext hh)))
      obtain ⟨w, hw', heq⟩ := iSK.subset hold
      refine ⟨w, hw', Prod.ext ?_ ?_⟩
      · exact (congrArg (fun y : T ↦ (H.symm y : Z))
          (Subtype.ext (congrArg Prod.fst heq))).trans
            (congrArg Subtype.val (H.symm_apply_apply ⟨v.1, hv⟩))
      · exact (congrArg (fun y : T ↦ (H.symm y : Z))
          (Subtype.ext (congrArg Prod.snd heq))).trans
            (congrArg Subtype.val (H.symm_apply_apply ⟨v.2, hw⟩))
    · rintro ⟨v, ⟨hv, hne⟩, rfl⟩
      refine ⟨hcR _, hcR _, ?_, ?_⟩
      · rw [duh, duh]
        exact hv
      · intro hh
        exact hne (congrArg Subtype.val (hci hh))
  have aEM : aac G R =
      c '' {x : K | ∃ y : K, f x = f y ∧ (x : E) ≠ y} := by
    ext z
    constructor
    · rintro ⟨hz, w, hw, hval, hne⟩
      obtain ⟨v, ⟨hv, hne'⟩, heq⟩ := hrel.subset
        (show (z, w) ∈ {v : Z × Z |
          v.1 ∈ R ∧ v.2 ∈ R ∧ G v.1 = G v.2 ∧ v.1 ≠ v.2} from ⟨hz, hw, hval, hne⟩)
      exact ⟨v.1, ⟨v.2, hv, hne'⟩, congrArg Prod.fst heq⟩
    · rintro ⟨x, ⟨y, hval, hne⟩, rfl⟩
      have hh := hrel.symm.subset ⟨(x, y), ⟨hval, hne⟩, rfl⟩
      exact ⟨hh.1, c y, hh.2⟩
  let k : V → Z := fun y ↦ H.symm ⟨y, hVT y.property⟩
  have hk : IsEmbedding k := IsEmbedding.subtypeVal.comp
    (H.symm.isEmbedding.comp (IsEmbedding.inclusion hVT))
  let W := range k
  let H₁ : U ≃ₜ W := H₀.trans hk.toHomeomorph
  have hWR : W ⊆ R := by
    rintro x ⟨y, rfl⟩
    exact (H.symm ⟨y, hVT y.property⟩).property
  have hW : (Subtype.val : R → Z) ⁻¹' W = H ⁻¹' ((Subtype.val : T → Y) ⁻¹' V) := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      have hh : H.symm ⟨y, hVT y.property⟩ = x := Subtype.ext hy
      have heq := congrArg H hh
      rw [H.apply_symm_apply] at heq
      exact (congrArg (fun z : T ↦ (z : Y) ∈ V) heq).mp y.property
    · intro hx
      refine ⟨⟨H x, hx⟩, ?_⟩
      exact congrArg Subtype.val (H.symm_apply_apply x)
  have hH₁ (x : U) : ∃ hx : (x : E) ∈ K, (H₁ x : Z) = c ⟨x, hx⟩ := by
    obtain ⟨hx, hh⟩ := hHj x
    refine ⟨hx, ?_⟩
    exact congrArg (fun y : T ↦ (H.symm y : Z)) (Subtype.ext hh)
  refine ⟨c, W, H₁, fun _ ↦ rfl, hci, hcc, apZ, hcR, duh, hrel, aEM,
    hWR, ?_, hU, hH₁, ?_, ?_⟩
  · rw [hW]
    exact hV.preimage H.continuous
  · intro x
    obtain ⟨hx, hh⟩ := hH₁ x
    rw [hh, duh]
  · intro x hx
    have hh := hnew ((kju H hG ⟨x, hx.1⟩).mp hx)
    exact hW.symm.subset hh
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli.cwZ
local notation "P2" => (ℝ × ℝ)
local notation "Cyl" => Set.prod (sphere (0 : Fin 2 → ℝ) 1) (Icc (-1 : ℝ) 1)
theorem q5f
    {F X ι : Type*} [Qc F] [Qe ℝ F] [Qb X]
    {e : ι → Qa X F} {l r L d : ℝ} {A : Fin 2 → Set P2}
    {B : ∀ k, azb l r (A k)} {j : Fin 2}
    {f : P2 → X} {τ : (P2 × ℝ) → X}
    (D : cwZ (L := L) (d := d) e B j f τ)
    (M : asJ f (m9 L d)) (i : Fin 2 → M.Index)
    (hr : 0 < r) (aF5 : closure (B j.rev).outer.inside ⊆ (B j).inner.inside)
    (agG : ∀ k, (fun p : m9 l r ↦ ((B k).chart p : P2)) ''
      {p | depth l p = 0} = M.pieces (i k))
    (htrace : ∀ k x, x ∈ A k → x ∈ aac f (m9 L d) →
      x ∈ M.pieces (i k)) :
    Nat.card (ConnectedComponents (aac D.map Cyl)) <
      Nat.card (ConnectedComponents (aac f (m9 L d))) := by
  have ahb : ∀ k (p : m9 l r),
      ((B k).chart p : P2) ∈ aac f (m9 L d) → depth l p = 0 := by
    intro k p hx
    obtain ⟨q, hq, heq⟩ := (agG k).symm.subset
      (htrace k ((B k).chart p) ((B k).chart p).property hx)
    have hqp : q = p := (B k).chart.injective (Subtype.ext heq)
    exact hqp ▸ hq
  obtain ⟨oL, _, a3i, _⟩ := M.abbj (i j) (i j.rev)
    (B j) (B j.rev) hr hr aF5 (agG j) (agG j.rev) (htrace j) (htrace j.rev)
  obtain ⟨c, U, V, H, hci, hcc, _, _, _, _, _, _, _, hnew, _⟩ :=
    D.q5g hr aF5 ahb
  exact M.kjc (union_subset D.e2P D.e2Q)
    oL c hci hcc hnew (i j) a3i
end PoincareMT.aY.dO.Annuli.cwZ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem anD.kjE
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f : P2 → X} {R : Set X}
    {S : Set P2} {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) (avi : old.mate i ≠ i) (lP : D.core ⊆ interior R)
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
    (cpJ : (fun s => sigma ((0, 0), s)) '' Icc (t 0) (t (Fin.last (n + 2))) = D.axis.space) :
    closing = anl.refl ∧
    ∃ (label : Equiv.Perm (Fin 2)) (phi : Fin 2 → P2 → P2),
      (∀ j, fF (phi j)
        (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))))) ∧
      (∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) →
        phi j z ∈ S ∧ f (phi j z) = (D.inverse (sigma (avw j z)) : X) ∧
          D.graph (f (phi j z)) = sigma (avw j z)) ∧
      (S ∩ f ⁻¹' ((fun z ↦ (D.inverse (sigma z) : X)) ''
        (oN ×ˢ Icc (t 0) (t (Fin.last (n + 2))))) =
        ⋃ j, phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))))) ∧
      (∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) →
        (phi j z ∈ (if label j = 0 then old.pieces i else old.pieces (old.mate i)) ↔
          z.1 = 0)) ∧
      (∀ j, (fun s ↦ phi j (0, s)) '' Icc (t 0) (t (Fin.last (n + 2))) =
        if label j = 0 then old.pieces i else old.pieces (old.mate i)) ∧
      (∀ j k z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) →
        ∀ w, w ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) →
        (phi j z = phi k w ↔ j = k ∧ z.1 = w.1 ∧
          (z.2 = w.2 ∨ (z.2 = t 0 ∧ w.2 = t (Fin.last (n + 2))) ∨
            (w.2 = t 0 ∧ z.2 = t (Fin.last (n + 2)))))) ∧
      ((⋃ j, phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))))) ∩
        aac f S) = old.pieces i ∪ old.pieces (old.mate i) := by
  classical
  obtain ⟨phi, hPL, hvalue, _hbranch, hsep, oL, hunique⟩ :=
    D.kjK lP t ht L hL hLK x y C hLC sigma oO himage label aae
  have hab : t 0 < t (Fin.last (n + 2)) := ht (by change 0 < n + 2; omega)
  have bzc (z : P2) (hz : z ∈ oN) :
      sigma (z, t 0) = sigma (closing.linear z, t (Fin.last (n + 2))) :=
    (abD ⟨(z, t 0), hz, le_rfl, hab.le⟩
      ⟨(closing.linear z, t (Fin.last (n + 2))), (closing.e2W z).mp hz, hab.le, le_rfl⟩).mpr
        (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  have lZ := kjL f
    (fun z ↦ (D.inverse z : X)) sigma hab closing bzc phi hPL
      (fun j z hz ↦ (hvalue j z hz).1) (fun j z hz ↦ (hvalue j z hz).2.1) hunique
  have aeG := D.q6n sigma mJ phi hvalue
  have hcover := D.abda sigma mJ cpJ phi hvalue oL
  have hzero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨hswap, labels, ae0, agG⟩ := old.abdc i avi hab phi
    (fun j ↦ (hPL j).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs ↦ ⟨hzero, hs⟩)) hcover aeG closing
    (fun j ↦ by simpa using lZ j 0 hzero)
  have hinj := kjM sigma closing abD phi (D.graph ∘ f)
    (fun j z hz ↦ (hvalue j z hz).2.2)
  let idx : Fin 2 → old.Index := fun j ↦ if labels j = 0 then i else old.mate i
  have hmid (j : Fin 2) (z : P2)
      (hz : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) :
      phi j z ∈ (old.polygon (idx j)).boundary ℝ ↔ z.1 = 0 := by
    have h := agG j z hz
    change phi j z ∈ old.pieces (idx j) ↔ z.1 = 0
    by_cases hj : labels j = 0
    · rw [show idx j = i from if_pos hj]
      simpa only [if_pos hj] using h
    · rw [show idx j = old.mate i from if_neg hj]
      simpa only [if_neg hj] using h
  have hid : closing = anl.refl :=
    abde (fun j ↦ old.n (idx j))
      (fun j ↦ old.polygon (idx j)) (fun j ↦ (old.model (idx j)).2.1)
      (fun j ↦ (old.model (idx j)).1) (by norm_num) hab phi hPL hinj hmid closing hswap lZ
  have abdf := kjH sigma closing abD phi (D.graph ∘ f)
    (fun j z hz ↦ (hvalue j z hz).2.2) hsep lZ
  refine ⟨hid, labels, phi, hPL, hvalue, oL, agG, ae0, ?_, ?_⟩
  · intro j k z hz w hw
    have h := abdf j k z hz w hw
    simp only [hid, anl.refl, anl.index,
      aGw, if_true] at h
    rw [h]
    constructor
    · rintro (⟨hjk, hzw⟩ | ⟨hz0, hwb, hkj, hwu⟩ | ⟨hw0, hzb, hjk, hzu⟩)
      · exact ⟨hjk, congrArg Prod.fst hzw, Or.inl (congrArg Prod.snd hzw)⟩
      · exact ⟨hkj.symm, hwu.symm, Or.inr (Or.inl ⟨hz0, hwb⟩)⟩
      · exact ⟨hjk, hzu, Or.inr (Or.inr ⟨hw0, hzb⟩)⟩
    · rintro ⟨hjk, hzu, ht | ht | ht⟩
      · exact Or.inl ⟨hjk, Prod.ext hzu ht⟩
      · exact Or.inr (Or.inl ⟨ht.1, ht.2, hjk.symm, hzu.symm⟩)
      · exact Or.inr (Or.inr ⟨ht.1, ht.2, hjk, hzu⟩)
  · ext w
    constructor
    · rintro ⟨hw, iTw⟩
      obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp hw
      by_cases hz0 : z.1 = 0
      · exact (aeG j z hz).mpr hz0
      · obtain ⟨_, v, hv, hfv, hne⟩ := iTw
        have heq := hunique j z hz hz0 v hv (hfv.symm.trans (hvalue j z hz).2.1)
        exact (hne heq.symm).elim
    · intro hw
      obtain ⟨j, s, hs, hsw⟩ := mem_iUnion.mp (hcover.symm.subset hw)
      refine ⟨mem_iUnion.mpr ⟨j, (0, s), ⟨hzero, hs⟩, hsw⟩, ?_⟩
      exact hw.elim (fun h ↦ old.aDw i h)
        (fun h ↦ old.aDw (old.mate i) h)
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology wZ dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
theorem mUV
    {X E : Type*} (f : P2 → X) (inverse : E → X) (sigma : P2 × ℝ → E)
    (closing : anl) (hswap : closing.swap = true)
    (hsign : closing.sign 0 = closing.sign 1)
    {a b L d : ℝ} (hab : a < b) (hd : 0 < d) (oT : 4 * d < L)
    (phi : Fin 2 → P2 → P2)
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
    (A : Set P2)
    (mJ : ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b → (phi j z ∈ A ↔ z.1 = 0)) :
    ∃ c : m9 L d ≃ₜ (⋃ j, phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b)),
      c.f8 ∧ c.symm.f8 ∧
      (∀ s ∈ Icc 0 (4 * L), ∀ u : Icc (-d) d,
        f (c ⟨aen L (by linarith) ((s : Qd (4 * L)), u),
          _root_.dO.ax1 hd oT _ u⟩) =
        if s ≤ 2 * L then
          dJg closing a b L d hab (by linarith) hd (inverse ∘ sigma) ((u, u), s)
        else
          dJg closing a b L d hab (by linarith) hd (inverse ∘ sigma)
            ((u, -u), s - 2 * L)) ∧
      ∀ p : m9 L d, (c p : P2) ∈ A ↔ depth L p = 0 := by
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
      (c' ⟨aen L hL ((s : Qd (4 * L)), u),
        _root_.dO.ax1 hd oT _ u⟩ : P2) =
      psi (u / d, a + (b - a) / (2 * L) * s) := by
    change (c ⟨aen L hL ((s : AddCircle (4 * L)), u),
      _root_.dO.ax1 hd oT _ u⟩ : P2) = _
    simpa only [hratio] using ccw s hs u
  have hz (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d) :
      (u / d, a + (b - a) / (2 * L) * s) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a (2 * b - a) := by
    simpa only [dhd, hratio] using
      eh4 hL hd hab2
        (show (s, (u : ℝ)) ∈ rectangle (4 * L) d from ⟨hs, u.property⟩)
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
    have zF : (⟨aen L hL ((s : Qd (4 * L)), u),
        _root_.dO.ax1 hd oT _ u⟩ : m9 L d) = p :=
      Subtype.ext hsp.symm
    have azf := hval s hs u
    rw [zF] at azf
    rw [azf, q6c (closing.sign 0) phi A mJ _ (hz s hs u)]
    simp [u, hd.ne']
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "Ann" => m9 8 1
variable {L : Submodule ℤ V2} {α : Type*}
  {e : α → Qa (lY (Fin 1) (Fin 2) L) V3}
  {h : Qa (V1 × V2) V3}
  {retained : aQR (Fin 1) (Fin 2) L e h}
  {d : cEK L retained}
set_option maxHeartbeats 1600000 in
theorem bnC.aba5
    (P : bnC L retained d) :
    ∃ (T : Set (P.model.sample → ℝ × V3)) (F : Ann ≃ₜ T),
      T ⊆ P.model.boundary.space ∧ F.f8 ∧
      (∀ b, (P.aia b).space ⊆ T) ∧
      ∀ (b : Bool) (x : Ann),
        depth 8 x = (if b then 1 else -1) ↔
          (F x : P.model.sample → ℝ × V3) ∈ (P.aia b).space := by
  classical
  let : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
  obtain ⟨C₀, hzero, lW, hC, hpure, abz, hconn, c, B, gamma,
    hc, lP, j8, hBK, kN, hdis, q7, k9, hBN, oW⟩ :=
    P.aba4
  let A := P.model.boundary.abX C₀
  let : Fintype A.faces :=
    (P.model.finite.subset ((P.model.boundary.aqj C₀).trans
      P.model.boundary_le)).fintype
  let N := A.ai9 P.mark
  let C := A.aaB.auK N
  let ccP := fun b ↦ (P.model.boundary.ai9 (P.aia b)).space
  have hcount : C.aiu = 0 :=
    (P.aba2 C₀ lW c hc B gamma kN hdis q7).trans hzero
  have e2N : C.space ⊆ P.model.boundary.space := by
    intro x hx
    exact SimplicialComplex.zV (P.model.boundary.aqj C₀)
      (A.azA.aaN.subset
        (SimplicialComplex.zV (A.aaB.egW N) hx))
  have iSE (b : Bool) : ccP b ⊆ P.model.boundary.space := by
    intro x hx
    exact P.model.boundary.azA.aaN.subset
      (SimplicialComplex.zV (P.model.boundary.bJ4 (P.aia b)) hx)
  have hclosed (b : Bool) : IsClosed (ccP b) :=
    ((P.model.boundary.ai9 (P.aia b)).adC
      (P.model.boundary.kiK (P.aia b))).isClosed
  have iSF (i : Bool × Bool) (T : Set (P.model.sample → ℝ × V3))
      (hT : T ⊆ C.space) : ¬ c8 (ℝ × ℝ) T (B i).space :=
    P.abaY i.1 i.2 (c i.1) (lP i.1) (hBN i) (oW i)
      (hT.trans (e2N.trans (SimplicialComplex.zV P.model.boundary_le)))
  have hdec : (fun a b : P.model.sample → ℝ × V3 ↦ Fintype.decidablePiFintype a b) =
      (fun a b ↦ Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  change ∀ v ∈ C.vertices, IsConnected (C.link v).space at abz
  rw [hdec] at abz
  obtain ⟨r, D, s, t, H, hr, aeG, hH, hH0, hH1⟩ :=
    Annuli.q5b C hC hpure abz ccP hclosed
      P.gUH hconn c j8 B hBK gamma kN hdis k9 oW
      (by rw [hcount]) iSF
  have hMN (b : Bool) : (P.aia b).space ⊆ ccP b := by
    let : Fintype (P.aia b).faces :=
      (P.model.finite.subset ((P.bwS b).trans P.model.boundary_le)).fintype
    exact P.model.boundary.c4t (P.bwS b)
  obtain ⟨T, F, hF, hT, hT0, hT1, hF0, hF1⟩ := Annuli.q5c
    C ccP (fun b ↦ (P.aia b).space) c hc P.gUH hMN lP j8
    B hBN oW r D s t hr aeG H hH hH0 hH1
  refine ⟨T, F, hT.trans ?_, hF, ?_, ?_⟩
  · exact union_subset (union_subset (iSE false) e2N) (iSE true)
  · intro b
    cases b
    · exact hT0
    · exact hT1
  · intro b x
    cases b
    · exact (hF0 x).symm
    · exact (hF1 x).symm
theorem bnC.aba6
    (P : bnC L retained d) :
    ∃ k : (V1 × V2) → d.stage.Carrier,
      e5 d.stage.charts k source ∧
      Topology.IsEmbedding (fun x : source ↦ k x) ∧
      MapsTo k source (d.stage.projection ⁻¹' aNW L retained) ∧
      (∀ (b : Bool) (u : Q2), k (endpoint b, u) = d.stage.aRB d.ayU b u) ∧
      ∀ x : source,
        k x ∈ frontier (d.stage.projection ⁻¹' aNW L retained) ↔
          (x : V1 × V2).1 ∈ sphere (0 : V1) 1 := by
  obtain ⟨T, F, hT, hF, hBT, fq⟩ := P.aba5
  exact P.abaN hT hBT F hF fq
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology wZ dO
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
structure gUW
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
    (old : anM e f R) (i : old.Index) (L d : ℝ) where
  depth_pos : 0 < d
  a7g : 4 * d < L
  iG : P2 × ℝ → X
  source : Set V2
  chart : m9 L d ≃ₜ source
  iG_PL : e5 e iG (aSs L d)
  iG_fibers : ∀ z ∈ aSs L d, ∀ w ∈ aSs L d,
    iG z = iG w ↔ z = w ∨
      (z.1 = (w.1.1, -w.1.2) ∧ ((z.2 = 0 ∧ w.2 = 2 * L) ∨ (z.2 = 2 * L ∧ w.2 = 0)))
  iG_interior : iG '' aSs L d ⊆ interior R
  dhe : source ⊆ interior D2
  bwT : chart.f8
  gUV : chart.symm.f8
  cWb : ∀ s ∈ Icc 0 (4 * L), ∀ u : Icc (-d) d,
    f (chart ⟨aen L (by linarith [depth_pos, a7g]) ((s : Qd (4 * L)), u),
      _root_.dO.ax1 depth_pos a7g _ u⟩) =
      if s ≤ 2 * L then iG ((u, u), s) else iG ((u, -u), s - 2 * L)
  b3s : D2 ∩ f ⁻¹' (iG '' aSs L d) = source
  eDq : source ∩ aac f D2 = old.pieces i
  middle : ∀ p : m9 L d, (chart p : V2) ∈ old.pieces i ↔ depth L p = 0
theorem anD.mUZ
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
    {old : anM e f R} {i : old.Index}
    (D : anD old i) (hself : old.mate i = i) (lP : D.core ⊆ interior R)
    (cW : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    {n : ℕ} (t : Fin (n + 3) → ℝ) (ht : StrictMono t)
    (K : Fin (n + 2) → SimplicialComplex ℝ (D.sample → ℝ × V3))
    (hK : ∀ k, (K k).faces.Finite) (hKK : ∀ k, (K k).space ⊆ D.complex.space)
    (x y : Fin (n + 2) → V2) (C : ∀ k, aU6 e f R (x k) (y k))
    (hKC : ∀ k, MapsTo (fun z ↦ (D.inverse z : X)) (K k).space (C k).chart.source)
    (sigma : P2 × ℝ → (D.sample → ℝ × V3))
    (oO : ∀ k : Fin (n + 2), fF sigma
      (oN ×ˢ Icc (t k.castSucc) (t k.succ)))
    (himage : ∀ k, MapsTo sigma
      (oN ×ˢ Icc (t k.castSucc) (t k.succ)) (K k).space)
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
    {m : ℕ} (P : Polygon V2 (m + 3)) (hP : P.vH)
    (amM : Function.Injective P) (hPs : P.boundary ℝ = old.pieces i)
    {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L) :
    Nonempty (gUW old i L d) := by
  obtain ⟨hswap, hsign, phi, hPL, hvalue, oL, aeG, lZ, f9w, htrace⟩ :=
    D.mU0 hself lP t ht K hK hKK x y C hKC sigma oO himage
      label aae closing abD mJ cpJ P hP amM hPs
  have hab : t 0 < t (Fin.last (n + 2)) := ht (by change 0 < n + 2; omega)
  have hL : 0 < L := by linarith
  let physical : P2 × ℝ → X := fun z => (D.inverse (sigma z) : X)
  let tau := dJg closing (t 0) (t (Fin.last (n + 2))) L d hab hL hd physical
  obtain ⟨c, hc, hci, p8, agG⟩ := mUV f
    (fun z => (D.inverse z : X)) sigma closing hswap hsign hab hd oT phi hPL
      (fun j z hz => (hvalue j z hz).2.1) lZ f9w (old.pieces i) aeG
  have hmaps : MapsTo sigma (oN ×ˢ Icc (t 0) (t (Fin.last (n + 2))))
      D.complex.space := by
    intro z hz
    obtain ⟨k, hk⟩ := ht.monotone.bpv hz.2
    exact hKK k (himage k ⟨hz.1, hk⟩)
  have hsource : (⋃ k : Fin (n + 2), oN ×ˢ Icc (t k.castSucc) (t k.succ)) =
      oN ×ˢ Icc (t 0) (t (Fin.last (n + 2))) := by
    ext z
    constructor
    · intro hz
      obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      exact ⟨hk.1, (ht.monotone (Fin.zero_le _)).trans hk.2.1,
        hk.2.2.trans (ht.monotone (Fin.le_last _))⟩
    · intro hz
      obtain ⟨k, hk⟩ := ht.monotone.bpv hz.2
      exact mem_iUnion.mpr ⟨k, hz.1, hk⟩
  have f9y : fF sigma
      (oN ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) :=
    hsource ▸ fF.iUnion oO
  have aar : e5 e physical
      (oN ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) := by
    obtain ⟨J, hJ, hJs, n8⟩ := f9y
    have h := D.bbs.afH J hJ ⟨J, hJ, rfl, n8⟩
      (fun z hz => hmaps (hJs.subset hz))
    rwa [hJs] at h
  have f9z : ∀ z ∈ oN ×ˢ Icc (t 0) (t (Fin.last (n + 2))),
      ∀ w ∈ oN ×ˢ Icc (t 0) (t (Fin.last (n + 2))),
      physical z = physical w ↔ z = w ∨
        (z.2 = t 0 ∧ w.2 = t (Fin.last (n + 2)) ∧ closing.linear z.1 = w.1) ∨
        (w.2 = t 0 ∧ z.2 = t (Fin.last (n + 2)) ∧ closing.linear w.1 = z.1) := by
    intro z hz w hw
    have heq : physical z = physical w ↔ sigma z = sigma w := by
      constructor
      · intro h
        exact (D.aTX _ (hmaps hz)).symm.trans
          ((congrArg D.graph h).trans (D.aTX _ (hmaps hw)))
      · exact congrArg (fun q => (D.inverse q : X))
    rw [heq]
    simpa only [Subtype.mk.injEq] using abD ⟨z, hz⟩ ⟨w, hw⟩
  refine ⟨{
    depth_pos := hd, a7g := oT, iG := tau,
    source := ⋃ j, phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2)))), chart := c,
    iG_PL := q6e e closing (t 0) (t (Fin.last (n + 2)))
      L d hab hL hd physical aar,
    iG_fibers := q6f closing hswap hsign (t 0)
      (t (Fin.last (n + 2))) L d hab hL hd physical f9z,
    iG_interior := ?_, dhe := ?_, bwT := hc, gUV := hci,
    cWb := p8, b3s := ?_, eDq := htrace, middle := agG }⟩
  · rintro q ⟨z, _hz, rfl⟩
    exact lP (D.inverse _).property
  · intro w hw
    obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp hw
    have hv := hvalue j z hz
    have hint : f (phi j z) ∈ interior R := hv.2.1.symm ▸ lP (D.inverse _).property
    have hnot : phi j z ∉ Q2 := fun h =>
      disjoint_interior_frontier.notMem_of_mem_left hint ((cW _ hv.1).mpr h)
    rw [interior_closedBall _ one_ne_zero, mem_ball]
    exact lt_of_le_of_ne (mem_closedBall.mp hv.1) (fun h => hnot (mem_sphere.mpr h))
  · change D2 ∩ f ⁻¹' (dJg closing (t 0) (t (Fin.last (n + 2)))
      L d hab hL hd physical '' aSs L d) = _
    rw [q6g]
    exact oL
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.ax3
local notation "P2" => (ℝ × ℝ)
variable {E : Type*} [Qc E] [Qe ℝ E]
  [FiniteDimensional ℝ E] (J : ax3 E)
theorem q57
    (mu : Fin 2 → E → ℝ) (swap : Bool) (eta signs : Fin 2 → Bool)
    (hzero : ∀ j z, z ∈ J.disk →
      (J.coordinate j z = 0 ↔ mu (aGw swap j) z = 0))
    (kH : ∀ j b z, z ∈ J.disk →
      (side b (J.coordinate j z) ↔
        side (if eta j then b else !b) (mu (aGw swap j) z))) :
    let Q := {z | z ∈ J.disk ∧ ∀ j, side (signs j) (mu j z)}
    let U := (Q ∩ {z | mu 0 z = 0}) ∪ (Q ∩ {z | mu 1 z = 0})
    let O := Q ∩ J.rim
    ∃ a b : E, a ≠ b ∧ c8 P2 Q (O ∪ U) ∧
      c8 ℝ U {a, b} ∧ c8 ℝ O {a, b} ∧ U ∩ O = {a, b} := by
  let Q := {z | z ∈ J.disk ∧ ∀ j, side (signs j) (mu j z)}
  let U := (Q ∩ {z | mu 0 z = 0}) ∪ (Q ∩ {z | mu 1 z = 0})
  let O := Q ∩ J.rim
  let ss (j : Fin 2) := if eta j then signs (aGw swap j) else
    !(signs (aGw swap j))
  have hidx (j : Fin 2) : aGw swap (aGw swap j) = j := by
    cases swap <;> simp [aGw]
  have hsign (j : Fin 2) (z : E) (hz : z ∈ J.disk) :
      side (ss j) (J.coordinate j z) ↔ side (signs (aGw swap j))
        (mu (aGw swap j) z) := by
    have h := kH j (ss j) z hz
    cases he : eta j <;> simpa only [ss, he, Bool.false_eq_true, if_false, if_true,
      Bool.not_not] using h
  have hQ : Q = J.quarter (ss 0) (ss 1) := by
    ext z
    constructor
    · rintro ⟨hz, h⟩
      exact ⟨hz, (hsign 0 z hz).mpr (h _), (hsign 1 z hz).mpr (h _)⟩
    · rintro ⟨hz, h0, h1⟩
      refine ⟨hz, ?_⟩
      intro k
      have hj : ∀ j, side (ss j) (J.coordinate j z) := by
        intro j
        fin_cases j
        · exact h0
        · exact h1
      simpa only [hidx] using (hsign (aGw swap k) z hz).mp (hj _)
  have aUI (z : E) (hz : z ∈ J.disk) :
      (mu 0 z = 0 ∨ mu 1 z = 0) ↔ (J.coordinate 0 z = 0 ∨ J.coordinate 1 z = 0) := by
    have h0 := hzero 0 z hz
    have h1 := hzero 1 z hz
    cases swap
    · exact (or_congr h0 h1).symm
    · exact or_comm.trans (or_congr h0 h1).symm
  have hU : U = J.radius 0 (ss 1) ∪ J.radius 1 (ss 0) := by
    rw [← J.iU6 (ss 0) (ss 1), ← J.iU7 (ss 0) (ss 1)]
    ext z
    change ((z ∈ Q ∧ mu 0 z = 0) ∨ (z ∈ Q ∧ mu 1 z = 0)) ↔ _
    constructor
    · intro hz
      have hzQ : z ∈ Q := hz.elim And.left And.left
      have hz0 := (aUI z hzQ.1).mp (hz.elim (Or.inl ∘ And.right) (Or.inr ∘ And.right))
      exact hz0.elim (fun h => Or.inl ⟨hQ.subset hzQ, hzQ.1, h⟩)
        (fun h => Or.inr ⟨hQ.subset hzQ, hzQ.1, h⟩)
    · intro hz
      have hzQ : z ∈ Q := hQ.symm.subset (hz.elim And.left And.left)
      have hz0 := (aUI z hzQ.1).mpr
        (hz.elim (fun h => Or.inl h.2.2) (fun h => Or.inr h.2.2))
      exact hz0.elim (fun h => Or.inl ⟨hzQ, h⟩) (fun h => Or.inr ⟨hzQ, h⟩)
  have hO : O = J.quarter (ss 0) (ss 1) ∩ J.rim := congrArg (fun A => A ∩ J.rim) hQ
  have hab : J.endpoint 0 (ss 1) ≠ J.endpoint 1 (ss 0) := by
    intro he
    exact J.gat 0 (ss 1) ((J.kkJ (ss 0) (ss 1)).subset
      ⟨right_mem_segment ℝ _ _, he ▸ right_mem_segment ℝ _ _⟩)
  have hg := J.mXR (ss 0) (ss 1)
  change ∃ a b : E, a ≠ b ∧ c8 P2 Q (O ∪ U) ∧
    c8 ℝ U {a, b} ∧ c8 ℝ O {a, b} ∧ U ∩ O = {a, b}
  refine ⟨J.endpoint 0 (ss 1), J.endpoint 1 (ss 0), hab, ?_, ?_, ?_, ?_⟩
  · simpa only [hQ, hU, hO] using J.iU8 (ss 0) (ss 1)
  · simpa only [hU] using hg.1
  · simpa only [hO] using hg.2.1
  · simpa only [hU, hO] using hg.2.2
end PoincareMT.aY.dO.ax3
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem iU4 (b c : Bool) (x : oN) :
    (x : P2) ∈ ahI b c ↔
      ax3.side b x.val.1 ∧ ax3.side c x.val.2 := by
  have kH (b : Bool) (u : ℝ) :
      0 ≤ (if b then u else -u) ↔ ax3.side b u := by
    cases b <;> simp [ax3.side]
  have hbound (b : Bool) (u : ℝ) : (if b then u else -u) ≤ |u| := by
    cases b
    exacts [neg_le_abs u, le_abs_self u]
  rw [gVB, kH, kH]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2,
    (add_le_add (hbound b x.val.1) (hbound c x.val.2)).trans
      ((bQK x).mp x.property)⟩⟩
namespace ax3
variable {E : Type*} [Qc E] [Qe ℝ E]
  [FiniteDimensional ℝ E] (J : ax3 E)
omit [FiniteDimensional ℝ E] in
theorem abji (G : oN ≃ₜ J.disk)
    (aiw : ∀ b c (x : oN),
      (x : P2) ∈ ahI b c ↔ (G x : E) ∈ J.quarter b c) :
    ∀ j b (x : oN),
      side b (anl.coordinate j x) ↔ side b (J.coordinate j (G x)) := by
  have hex (u : ℝ) : ∃ b, side b u := by
    rcases le_total 0 u with h | h
    exacts [⟨true, h⟩, ⟨false, h⟩]
  intro j b x
  fin_cases j
  · change side b x.val.1 ↔ side b (J.coordinate 0 (G x))
    constructor
    · intro h
      obtain ⟨c, hc⟩ := hex x.val.2
      exact ((aiw b c x).mp ((iU4 b c x).mpr ⟨h, hc⟩)).2.1
    · intro h
      obtain ⟨c, hc⟩ := hex (J.coordinate 1 (G x))
      exact ((iU4 b c x).mp
        ((aiw b c x).mpr ⟨(G x).property, h, hc⟩)).1
  · change side b x.val.2 ↔ side b (J.coordinate 1 (G x))
    constructor
    · intro h
      obtain ⟨c, hc⟩ := hex x.val.1
      exact ((aiw c b x).mp ((iU4 c b x).mpr ⟨hc, h⟩)).2.2
    · intro h
      obtain ⟨c, hc⟩ := hex (J.coordinate 0 (G x))
      exact ((iU4 c b x).mp
        ((aiw c b x).mpr ⟨(G x).property, hc, h⟩)).2
theorem q6i :
    ∃ G : oN ≃ₜ J.disk, G.f8 ∧
      (∀ j b (x : oN),
        side b (anl.coordinate j x) ↔ side b (J.coordinate j (G x))) ∧
      (∀ j (x : oN),
        (x : P2) ∈ alP j ↔ (G x : E) ∈ J.axis j) ∧
      (G ⟨(0, 0), mem_iUnion.mpr ⟨false, mem_iUnion.mpr ⟨false, dJa⟩⟩⟩ : E) =
        J.center ∧
      ∀ j b, (G ⟨aoj j b,
        axu j b (right_mem_segment ℝ _ _)⟩ : E) = J.endpoint j b := by
  obtain ⟨G, hG, aiw, aer, hcenter, aij⟩ := J.abjj
  exact ⟨G, hG, J.abji G aiw, aer, hcenter, aij⟩
end ax3
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem Step.aa7i
    {M ι : Type*} [Qb M]
    {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
    {f : V2 → M} {r : M → ℝ} {C : Set M}
    {s t : Stage e S f r C} (step : Step s t) {R wS : Set M}
    (he : PoincareMT.aY.j3 e R) (hF : wS ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' wS))
    {base : wS} {aEH : Subgroup (Qh wS base)} [aEH.Normal]
    (old : aSq t R wS base aEH) :
    ∃ (initial : aSq t R wS base aEH)
      (g : V2 → s.Carrier) (rim : C(Q2, wS))
      (aFh : Path base (rim ajf))
      (model : anM s.charts g (s.projection ⁻¹' R)),
      Nonempty (anM s.charts
        (step.projection ∘ step.inclusion ∘ initial.map) (s.projection ⁻¹' R)) ∧
      e5 s.charts g D2 ∧ MapsTo g D2 (s.projection ⁻¹' R) ∧
      (∀ x : Q2, s.projection (g x) = (rim x : M)) ∧
      (∀ x ∈ D2, s.projection (g x) ∈ wS ↔ x ∈ Q2) ∧
      (∀ x ∈ D2, g x ∈ frontier (s.projection ⁻¹' R) ↔ x ∈ Q2) ∧
      aFh.auX (acZ.map rim.continuous) ∉ aEH ∧
      aQS g D2 Q2 = 0 ∧
      aTY g D2 Q2 ≤
        aTY (step.projection ∘ step.inclusion ∘ initial.map) D2 Q2 ∧
      IsEmbedding (fun x : Q2 ↦ g x) ∧ ∀ i, model.mate i = i := by
  classical
  obtain ⟨initial, ⟨model⟩⟩ := step.aa1t he hF hopen old
  let d : V2 → s.Carrier := step.projection ∘ step.inclusion ∘ initial.map
  let Rs := s.projection ⁻¹' R
  let Fs := s.projection ⁻¹' wS
  have hd : e5 s.charts d D2 :=
    initial.afd.project step.bbv
      (step.projection.continuous.comp step.inclusion.continuous)
      step.bxG (fun k x _ ↦ congrFun (step.ci8 k) x)
  have bon (x : V2) : s.projection (d x) = t.projection (initial.map x) :=
    (step.bKi (initial.map x)).symm
  have hin : MapsTo d D2 Rs := by
    intro x hx
    change s.projection (d x) ∈ R
    rw [bon]
    exact initial.inside hx
  have cW : ∀ x ∈ D2, d x ∈ frontier Rs ↔ x ∈ Q2 := by
    intro x hx
    rw [show frontier Rs = s.projection ⁻¹' frontier R from s.bNu R]
    change s.projection (d x) ∈ frontier R ↔ x ∈ Q2
    rw [bon]
    have h := initial.bYU ⟨x, hx⟩
    rwa [t.bNu R] at h
  have heS : PoincareMT.aY.j3 s.charts Rs :=
    ⟨s.cover, s.compatible, he.closed.preimage s.projection.continuous,
      s.khy he.halfspace⟩
  have hFS : Fs ⊆ frontier Rs := by
    rw [show frontier Rs = s.projection ⁻¹' frontier R from s.bNu R]
    exact preimage_mono hF
  have aRc : IsOpen ((Subtype.val : frontier Rs → s.Carrier) ⁻¹' Fs) := by
    let q : frontier Rs → frontier R := fun x ↦
      ⟨s.projection x, (s.bNu R).subset x.property⟩
    have hq : Qf q :=
      (s.projection.continuous.comp continuous_subtype_val).subtype_mk _
    exact hopen.preimage hq
  have fq (x : Q2) : s.projection (d x) = (initial.rim x : M) :=
    (bon x).trans (initial.brW x)
  have kiq (x : Q2) : d x ∈ Fs := by
    change s.projection (d x) ∈ wS
    rw [fq x]
    exact (initial.rim x).property
  let c5p : C(Q2, Fs) :=
    ⟨fun x ↦ ⟨d x, kiq x⟩,
      (hd.continuousOn.comp_continuous continuous_subtype_val
        (fun x ↦ sphere_subset_closedBall x.property)).subtype_mk kiq⟩
  let projection : C(Fs, wS) :=
    ⟨fun x ↦ ⟨s.projection x, x.property⟩,
      (s.projection.continuous.comp continuous_subtype_val).subtype_mk
        (fun x : Fs ↦ x.property)⟩
  have aAx (x : Q2) : projection (c5p x) = initial.rim x :=
    Subtype.ext (fq x)
  let gUg : Fs := c5p ajf
  have hbase : projection gUg = initial.rim ajf := aAx ajf
  let q : Path base (projection gUg) := initial.aFh.cast rfl hbase
  let Φ := iRk projection q
  let Js : Subgroup (Qh Fs gUg) := aEH.comap Φ
  let : Js.Normal := Subgroup.normal_comap Φ
  have hout : (Path.refl gUg).auX
      (acZ.map c5p.continuous) ∉ Js := by
    intro h
    change Φ ((Path.refl gUg).auX (acZ.map c5p.continuous)) ∈ aEH at h
    rw [aa7t] at h
    have aM0 : (acZ.map c5p.continuous).map projection.continuous =
        (acZ.map initial.rim.continuous).cast hbase hbase := by
      ext u
      exact congrArg Subtype.val (aAx (acZ u))
    rw [aM0] at h
    change (initial.aFh.cast rfl hbase).auX
      ((acZ.map initial.rim.continuous).cast hbase hbase) ∈ aEH at h
    rw [aa7u] at h
    exact initial.outside h
  obtain ⟨a, iR5, mSn, ha, haR, bG7, _haF, exQ, aa7z,
    jUw, aa7A, ⟨mSb⟩, _haEmbedding⟩ :=
    model.aa7m hd heS hFS aRc c5p
      (fun _ ↦ rfl) (Path.refl gUg) hout hin cW
  obtain ⟨g, kir, hg, hgR, f81, gUf, iR6, aa7B, aa7C⟩ :=
    mSb.aa7D ha heS haR exQ
  have ehJ : aQS g D2 Q2 = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact iR6.trans_eq jUw
  have q29 (x : Q2) : g x = (iR5 x : s.Carrier) :=
    (f81 x.property).trans (bG7 x)
  let rim : C(Q2, wS) := projection.comp iR5
  let path : Path base (rim ajf) := q.trans (mSn.map projection.continuous)
  have c1Q : Φ (mSn.auX (acZ.map iR5.continuous)) =
      path.auX (acZ.map rim.continuous) := by
    rw [q1u]
    rfl
  have aa7E : path.auX (acZ.map rim.continuous) ∉ aEH := by
    intro h
    apply aa7z
    change Φ (mSn.auX (acZ.map iR5.continuous)) ∈ aEH
    rwa [c1Q]
  refine ⟨initial, g, rim, path, kir, ⟨model⟩, hg, hgR, ?_, ?_, gUf,
    aa7E, ehJ, aa7B.trans aa7A,
    kir.q24 hg.continuousOn ehJ, ?_⟩
  · intro x
    rw [q29 x]
    rfl
  · intro x hx
    constructor
    · intro h
      exact (gUf x hx).mp (hFS h)
    · intro hq
      have hv := q29 ⟨x, hq⟩
      change g x ∈ Fs
      rw [hv]
      exact (iR5 ⟨x, hq⟩).property
  · intro i
    apply aa7C i
    apply (kir.q23 ehJ).mono_left
    intro x hx
    exact kir.cover.subset (mem_iUnion.mpr ⟨i, hx⟩)
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY
open PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
private theorem qZZ {F : Type*}
    [Qc F] [Qe ℝ F] (A : P2 →ᴬ[ℝ] F) :
    fF A (rectangle (4 * 8) 1) := by
  have agg := (aa2 (by norm_num : (0 : ℝ) < 4 * 8)).prod
    (aa2 (by norm_num : (-1 : ℝ) < 1))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := agg
  exact ⟨K, hK, hKs, K.wY A⟩
private noncomputable def iQq (p : P2) : C3 :=
  (aRz 8 (p.1, 0), p.2)
private theorem aaZc :
    fF iQq (rectangle (4 * 8) 1) := by
  let A : P2 →ᴬ[ℝ] P2 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap.prod
      (ContinuousAffineMap.const ℝ P2 0)
  have hA := qZZ A
  have hw := cpr
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (4 : ℝ) * 1 < 8)
  have hmap : MapsTo A (rectangle (4 * 8) 1) (rectangle (4 * 8) 1) := by
    intro p hp
    exact ⟨hp.1, by norm_num [A]⟩
  exact (hw.comp hA hmap).prod_mk
    (qZZ (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap)
private theorem aaZd
    (x : P2) (hx : x ∈ rectangle (4 * 8) 1)
    (y : P2) (hy : y ∈ rectangle (4 * 8) 1) :
    iQq x = iQq y ↔ x.2 = y.2 ∧
      (x.1 : Qd (4 * 8 : ℝ)) = (y.1 : Qd (4 * 8 : ℝ)) := by
  have hxval := bBr (by norm_num : (0 : ℝ) < 8)
    (by norm_num : (4 : ℝ) * |(0 : ℝ)| < 8) hx.1
  have bx2 := bBr (by norm_num : (0 : ℝ) < 8)
    (by norm_num : (4 : ℝ) * |(0 : ℝ)| < 8) hy.1
  constructor
  · intro h
    have heq := congrArg Prod.fst h
    change aRz 8 (x.1, 0) = aRz 8 (y.1, 0) at heq
    rw [← hxval, ← bx2] at heq
    have hi := cVJ (d := (0 : ℝ))
      (by norm_num : (0 : ℝ) < 8) (by norm_num : (4 : ℝ) * 0 < 8)
    have hp := hi (a₁ := ((x.1 : AddCircle (4 * 8 : ℝ)), ⟨0, by norm_num⟩))
      (a₂ := ((y.1 : AddCircle (4 * 8 : ℝ)), ⟨0, by norm_num⟩)) heq
    have hpc : (x.1 : Qd (4 * 8 : ℝ)) =
        (y.1 : Qd (4 * 8 : ℝ)) := congrArg Prod.fst hp
    exact ⟨congrArg (fun z : C3 => z.2) h, hpc⟩
  · rintro ⟨ht, hs⟩
    apply Prod.ext
    · change aRz 8 (x.1, 0) = aRz 8 (y.1, 0)
      rw [← hxval, ← bx2, hs]
    · exact ht
private theorem mN0 :
    m9 8 0 = frontier (_root_.dO.aeD 8 0) := by
  ext p
  rw [arO, _root_.dO.bey]
  simp only [neg_zero, mem_Icc]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => by simp [h]⟩
private theorem qZ0 :
    iQq '' rectangle (4 * 8) 1 =
      frontier (_root_.dO.aeD 8 0) ×ˢ Icc (-1 : ℝ) 1 := by
  have himage := mN1 (L := (8 : ℝ)) (d := (0 : ℝ))
    (by norm_num) (by norm_num)
  rw [mN0] at himage
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨himage.subset ⟨(p.1, 0), ⟨hp.1, by norm_num⟩, rfl⟩, hp.2⟩
  · intro hz
    obtain ⟨p, hp, hval⟩ := himage.symm.subset hz.1
    have hp0 : p.2 = 0 := le_antisymm hp.2.2 (by simpa using hp.2.1)
    refine ⟨(p.1, z.2), ⟨hp.1, hz.2⟩, ?_⟩
    apply Prod.ext
    · change aRz 8 (p.1, 0) = z.1
      simpa only [← hp0] using hval
    · rfl
theorem kgM :
    ∃ c : m9 8 1 ≃ₜ
        (frontier (_root_.dO.aeD 8 0) ×ˢ Icc (-1 : ℝ) 1 : Set C3),
      c.f8 ∧ ∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * 8)) (u : Icc (-1 : ℝ) 1),
        (c ⟨aen 8 (by norm_num) ((s : AddCircle (4 * 8 : ℝ)), u),
          _root_.dO.ax1 (by norm_num) (by norm_num) _ u⟩ : C3) =
            (aRz 8 (s, 0), (u : ℝ)) := by
  obtain ⟨c, hc, _, p8, _⟩ := _root_.dO.df9
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (4 : ℝ) * 1 < 8)
    iQq aaZc aaZd
  exact ⟨c.trans (Homeomorph.setCongr qZ0),
    hc.setCongr rfl qZ0, p8⟩
private theorem aaZe
    {E : Type*} [Qc E] [Qe ℝ E]
    {B q : Set E} (c : m9 8 1 ≃ₜ B) (φ : P2 → E)
    (p8 : ∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * 8)) (u : Icc (-1 : ℝ) 1),
      (c ⟨aen 8 (by norm_num) ((s : AddCircle (4 * 8 : ℝ)), u),
        _root_.dO.ax1 (by norm_num) (by norm_num) _ u⟩ : E) = φ (s,u))
    {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1)
    (hq : (fun s => φ (s,u)) '' Icc 0 (4 * 8) = q) (p : m9 8 1) :
    (c p : E) ∈ q ↔ depth 8 p = u := by
  constructor
  · intro hp
    obtain ⟨s, hs, hsp⟩ := hq.symm.subset hp
    let z : m9 8 1 :=
      ⟨aen 8 (by norm_num) ((s : AddCircle (4 * 8 : ℝ)), u),
        _root_.dO.ax1 (by norm_num) (by norm_num) _ ⟨u, hu⟩⟩
    have heq : z = p := c.injective (Subtype.ext ((p8 s hs ⟨u, hu⟩).trans hsp))
    rw [← heq]
    exact bpu (by norm_num) (by have := abs_le.mpr hu; linarith) _
  · intro hp
    obtain ⟨s, hs, hsp⟩ := a4R
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (4 : ℝ) * 1 < 8) p
    rw [hp] at hsp
    apply hq.subset
    refine ⟨s, hs, ?_⟩
    exact (p8 s hs ⟨u, hu⟩).symm.trans
      (congrArg (fun z : m9 8 1 => (c z : E)) (Subtype.ext hsp.symm))
theorem aaZf
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {β : ℝ} (hβ : 0 < β) (τ : C3 → E)
    (hτ : fF τ (oN ×ˢ Icc 0 β))
    (abD : ∀ x ∈ oN ×ˢ Icc 0 β,
      ∀ y ∈ oN ×ˢ Icc 0 β,
      τ x = τ y ↔ x.1 = y.1 ∧
        (x.2 = y.2 ∨ (x.2 = 0 ∧ y.2 = β) ∨ (x.2 = β ∧ y.2 = 0))) :
    let rE := (fun z : P2 => τ ((z.1,0),z.2)) ''
      (Icc (-1/4:ℝ) (1/4) ×ˢ Icc 0 β)
    ∃ e : rE ≃ₜ
        (frontier (_root_.dO.aeD 8 0) ×ˢ Icc (-1 : ℝ) 1 : Set C3),
      e.f8 ∧ ∀ (b : Bool) (x : rE),
        (x : E) ∈ (fun t => τ ((if b then 1/4 else -1/4,0),t)) '' Icc 0 β ↔
          (e x : C3) ∈ frontier (_root_.dO.aeD 8 0) ×ˢ
            {if b then (1 : ℝ) else -1} := by
  obtain ⟨c, hc, _, p8⟩ := qZt hβ τ hτ abD
  obtain ⟨d, hd, eK8⟩ := kgM
  have ewO (p : m9 8 1) : (d p : C3).2 = depth 8 p := by
    obtain ⟨s, hs, hsp⟩ := a4R
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (4 : ℝ) * 1 < 8) p
    let u : Icc (-1 : ℝ) 1 := ⟨depth 8 p, arO.mp p.property⟩
    have heq : (⟨aen 8 (by norm_num) ((s : AddCircle (4 * 8 : ℝ)), u),
        _root_.dO.ax1 (by norm_num) (by norm_num) _ u⟩ :
        m9 8 1) = p := Subtype.ext hsp.symm
    have h := congrArg (fun z : C3 => z.2) (eK8 s hs u)
    rwa [heq] at h
  refine ⟨c.symm.trans d, hc.symm.trans hd, ?_⟩
  intro b x
  have hu : (if b then (1 : ℝ) else -1) ∈ Icc (-1 : ℝ) 1 := by
    cases b <;> norm_num
  have hq : (fun s => τ (((if b then (1 : ℝ) else -1) / 4, 0), β/32*s)) ''
      Icc 0 (4*8) = (fun t => τ ((if b then 1/4 else -1/4,0),t)) '' Icc 0 β := by
    cases b <;> simpa using f5O hβ τ _
  have hmem := aaZe c
    (fun z : P2 => τ ((z.2/4,0),β/32*z.1)) p8 hu hq (c.symm x)
  rw [c.apply_symm_apply] at hmem
  rw [hmem]
  change depth 8 (c.symm x) = _ ↔
    (d (c.symm x) : C3).1 ∈ frontier (_root_.dO.aeD 8 0) ∧
      (d (c.symm x) : C3).2 = _
  rw [ewO]
  exact (and_iff_right (d (c.symm x)).property.1).symm
private theorem aaZg
    {E F : Type*} [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    [Qc F] [Qe ℝ F] [FiniteDimensional ℝ F]
    {rE : Set E} {Band : Set F} (caps q : Bool → Set E) (af4 Q : Bool → Set F)
    (adJ : ∀ b, c8 P2 (caps b) (q b))
    (bnx : ∀ b, c8 P2 (af4 b) (Q b))
    (nZ : ∀ b, caps b ∩ rE = q b) (cpv : ∀ b, af4 b ∩ Band = Q b)
    (hdis : Disjoint (caps true) (caps false)) (bc2 : Disjoint (af4 true) (af4 false))
    (e : rE ≃ₜ Band) (he : e.f8)
    (hmem : ∀ b (x : rE), (x : E) ∈ q b ↔ (e x : F) ∈ Q b) :
    ∃ H : (caps false ∪ (caps true ∪ rE) : Set E) ≃ₜ
        (af4 false ∪ (af4 true ∪ Band) : Set F), H.f8 ∧
      ∀ b (x : (caps false ∪ (caps true ∪ rE) : Set E)),
        (x : E) ∈ caps b ↔ (H x : F) ∈ af4 b := by
  obtain ⟨G, hG, aas, b0u, dWG⟩ :=
    (adJ true).dgR (bnx true)
      (nZ true) (cpv true) e he (hmem true)
  have bGH (b : Bool) : q b ⊆ rE := by rw [← nZ b]; exact inter_subset_right
  have igc (b : Bool) : Q b ⊆ Band := by rw [← cpv b]; exact inter_subset_right
  have hinter : caps false ∩ (caps true ∪ rE) = q false := by
    rw [inter_union_distrib_left, hdis.symm.inter_eq, empty_union, nZ false]
  have aDG : af4 false ∩ (af4 true ∪ Band) = Q false := by
    rw [inter_union_distrib_left, bc2.symm.inter_eq, empty_union, cpv false]
  have mN2 (x : (caps true ∪ rE : Set E)) :
      (x : E) ∈ q false ↔ (G x : F) ∈ Q false := by
    by_cases hx : (x : E) ∈ rE
    · have hv := congrArg (fun z : (af4 true ∪ Band : Set F) => (z : F))
        (aas ⟨x, hx⟩)
      change (G x : F) = e ⟨x, hx⟩ at hv
      rw [hv]
      exact hmem false ⟨x, hx⟩
    · exact iff_of_false (fun h => hx (bGH false h))
        (fun h => hx ((dWG x).mpr (igc false h)))
  obtain ⟨H, hH, bNs, mN3, _⟩ :=
    (adJ false).dgR (bnx false)
      hinter aDG G hG mN2
  let g := G.aqz subset_union_left subset_union_left b0u
  have mN4 (x : caps true) :
      H ⟨x, Or.inr (Or.inl x.property)⟩ =
        ⟨g x, Or.inr (Or.inl (g x).property)⟩ := by
    apply Subtype.ext
    exact congrArg (fun z : (af4 false ∪ (af4 true ∪ Band) : Set F) => (z : F))
      (bNs ⟨x, Or.inl x.property⟩)
  have mN5 := H.aH0 g
    (subset_union_left.trans subset_union_right)
    (subset_union_left.trans subset_union_right) mN4
  exact ⟨H, hH, fun b => by cases b; exact mN3; exact mN5⟩
theorem aaZh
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
    let D := _root_.dO.aeD 8 0
    ∃ H : (rE ∪ (caps true ∪ caps false) : Set E) ≃ₜ
        ((frontier D ×ˢ Icc (-1 : ℝ) 1) ∪ (D ×ˢ {(-1 : ℝ), 1}) : Set C3),
      H.f8 ∧ ∀ b (x : (rE ∪ (caps true ∪ caps false) : Set E)),
        (x : E) ∈ caps b ↔ (H x : C3) ∈ D ×ˢ {if b then (1 : ℝ) else -1} := by
  dsimp only
  let rE := (fun z : P2 => τ ((z.1,0),z.2)) ''
    (Icc (-1/4:ℝ) (1/4) ×ˢ Icc 0 β)
  let D := _root_.dO.aeD 8 0
  let Band : Set C3 := frontier D ×ˢ Icc (-1 : ℝ) 1
  let q : Bool → Set E := fun b =>
    (fun t => τ ((if b then 1/4 else -1/4,0),t)) '' Icc 0 β
  let af4 : Bool → Set C3 := fun b => D ×ˢ {if b then (1 : ℝ) else -1}
  let Q : Bool → Set C3 := fun b => frontier D ×ˢ {if b then (1 : ℝ) else -1}
  have hD : c8 P2 D (frontier D) :=
    _root_.dO.brN (by norm_num)
  have kgK : rE ⊆ M := by
    rintro _ ⟨z, hz, rfl⟩
    apply (aaW _ ⟨(bQK _).mpr ?_, hz.2⟩).mpr rfl
    rw [abs_zero, add_zero, abs_le]
    constructor <;> linarith [hz.1.1, hz.1.2]
  have nZ (b : Bool) : caps b ∩ rE = q b := by
    apply Subset.antisymm
    · exact fun _ hx => (b2Q b).subset ⟨hx.1, kgK hx.2⟩
    · rintro _ hx
      refine ⟨(adJ b).1 hx, ?_⟩
      obtain ⟨t, ht, rfl⟩ := hx
      exact ⟨(if b then 1/4 else -1/4,t), ⟨by cases b <;> norm_num, ht⟩, rfl⟩
  have cpv (b : Bool) : af4 b ∩ Band = Q b := by
    ext z
    constructor
    · intro hz
      exact ⟨hz.2.1, hz.1.2⟩
    · intro hz
      refine ⟨⟨hD.1 hz.1, hz.2⟩, hz.1, ?_⟩
      rw [show z.2 = if b then (1 : ℝ) else -1 from hz.2]
      cases b <;> norm_num
  have bc2 : Disjoint (af4 true) (af4 false) := by
    apply disjoint_left.mpr
    intro z hz ht
    have hz1 : z.2 = 1 := hz.2
    have hz0 : z.2 = -1 := ht.2
    linarith
  obtain ⟨e, he, hmem⟩ := aaZf hβ τ hτ abD
  obtain ⟨H, hH, gTq⟩ := aaZg caps q af4 Q adJ
    (fun b => hD.prod_singleton _) nZ cpv hdis bc2 e he hmem
  have hsrc : caps false ∪ (caps true ∪ rE) = rE ∪ (caps true ∪ caps false) := by
    ext x; simp only [mem_union]; tauto
  have aKg : af4 false ∪ (af4 true ∪ Band) =
      (frontier D ×ˢ Icc (-1 : ℝ) 1) ∪ (D ×ˢ {(-1 : ℝ), 1}) := by
    ext z
    simp only [af4, Band, Bool.false_eq_true, if_false, if_true,
      mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
    tauto
  exact ⟨(Homeomorph.setCongr hsrc.symm).trans (H.trans (Homeomorph.setCongr aKg)),
    hH.setCongr hsrc aKg, fun b x => gTq b ⟨x, hsrc.symm.subset x.property⟩⟩
theorem aaZi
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
    (hdis : Disjoint (caps true) (caps false))
    {R : Set E}
    (hR : c8 C3 R
      (((fun z : P2 => τ ((z.1,0),z.2)) ''
        (Icc (-1/4:ℝ) (1/4) ×ˢ Icc 0 β)) ∪ (caps true ∪ caps false))) :
    let D := _root_.dO.aeD 8 0
    ∃ H : R ≃ₜ (D ×ˢ Icc (-1 : ℝ) 1 : Set C3),
      H.f8 ∧ ∀ b (x : R),
        (x : E) ∈ caps b ↔ (H x : C3) ∈ D ×ˢ {if b then (1 : ℝ) else -1} := by
  dsimp only
  let D := _root_.dO.aeD 8 0
  let rE := (fun z : P2 => τ ((z.1,0),z.2)) ''
    (Icc (-1/4:ℝ) (1/4) ×ˢ Icc 0 β)
  let B := rE ∪ (caps true ∪ caps false)
  let Q := (frontier D ×ˢ Icc (-1 : ℝ) 1) ∪ (D ×ˢ {(-1 : ℝ), 1})
  have hD : c8 P2 D (frontier D) :=
    _root_.dO.brN (by norm_num)
  have hP : c8 C3 (D ×ˢ Icc (-1 : ℝ) 1) Q :=
    hD.prod (aa2 (by norm_num))
  obtain ⟨eb, heb, aaZj⟩ :=
    aaZh hβ τ hτ abD aaW caps adJ b2Q hdis
  obtain ⟨H, hH, aas, _⟩ := hR.exists_extension hP eb heb
  refine ⟨H, hH, fun b => ?_⟩
  have hcb : caps b ⊆ B := by
    intro x hx
    cases b
    · exact Or.inr (Or.inr hx)
    · exact Or.inr (Or.inl hx)
  have hCQ : D ×ˢ {if b then (1 : ℝ) else -1} ⊆ Q := by
    intro x hx
    apply Or.inr
    refine ⟨hx.1, ?_⟩
    cases b
    · exact Or.inl hx.2
    · exact Or.inr hx.2
  let ec := eb.aqz hcb hCQ (aaZj b)
  exact H.aH0 ec (hcb.trans hR.1) (hCQ.trans hP.1)
    (fun x => aas ⟨x, hcb x.property⟩)
theorem qPm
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
    (hdis : Disjoint (caps true) (caps false))
    {R : Set E}
    (hR : c8 C3 R
      (((fun z : P2 => τ ((z.1,0),z.2)) ''
        (Icc (-1/4:ℝ) (1/4) ×ˢ Icc 0 β)) ∪ (caps true ∪ caps false))) :
    let D := _root_.dO.aeD 8 0
    ∃ C : (↑D × unitInterval) ≃ₜ R,
      ((Homeomorph.Set.prod D (Icc (0 : ℝ) 1)).trans C).f8 ∧
      ∀ b z, (C z : E) ∈ caps b ↔ z.2 = if b then 1 else 0 := by
  dsimp only
  let D := _root_.dO.aeD 8 0
  obtain ⟨H, hH, gTq⟩ :=
    aaZi hβ τ hτ abD aaW caps adJ b2Q hdis hR
  obtain ⟨e, he, he0, he1⟩ :=
    (aa2 (show (-1 : ℝ) < 1 by norm_num)).aDH
      (by norm_num : (-1 : ℝ) ≠ 1)
  change (e (0 : unitInterval) : ℝ) = -1 at he0
  change (e (1 : unitInterval) : ℝ) = 1 at he1
  let C : (↑D × unitInterval) ≃ₜ R :=
    ((Homeomorph.refl D).prodCongr e).trans
      ((Homeomorph.Set.prod D (Icc (-1 : ℝ) 1)).symm.trans H.symm)
  have hDid : (Homeomorph.refl D).f8 := by
    have hD : c8 P2 D (frontier D) :=
      _root_.dO.brN (by norm_num)
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKD, _⟩, _⟩, _⟩ :=
      hD
    exact ⟨id, ⟨K, hK, hKD, K.wY
      (ContinuousAffineMap.id ℝ P2)⟩, fun _ => rfl⟩
  refine ⟨C, ?_, ?_⟩
  · exact (hDid.prod he).trans hH.symm
  · intro b z
    have h := gTq b (C z)
    change (C z : E) ∈ caps b ↔
      (H (H.symm ((Homeomorph.Set.prod D (Icc (-1 : ℝ) 1)).symm
        (((Homeomorph.refl D).prodCongr e) z))) : C3) ∈
        D ×ˢ {if b then (1 : ℝ) else -1} at h
    rw [H.apply_symm_apply] at h
    change (C z : E) ∈ caps b ↔ z.1.val ∈ D ∧
      (e z.2 : ℝ) = if b then 1 else -1 at h
    rw [h, and_iff_right z.1.property]
    have ao4 : (e (if b then (1 : unitInterval) else 0) : ℝ) =
        if b then 1 else -1 := by
      cases b <;> assumption
    constructor
    · intro hz
      apply e.injective
      exact Subtype.ext (hz.trans ao4.symm)
    · intro hz
      rw [hz]
      exact ao4
end PoincareMT.aY
end
section
open Set Geometry aoI
namespace PoincareMT.aY.bc0
theorem dYq (c : Fin 3) (s : Set (ℝ × ℝ)) (x : ℝ × ℝ) :
    x ∈ asg c '' s ↔ asg c x ∈ s := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [cwH]
  · intro hx
    exact ⟨asg c x, hx, cwH c x⟩
theorem kfS (c : Fin 3) (s : Set (ℝ × ℝ)) :
    asg c '' (asg c '' s) = s := by
  ext x
  rw [dYq, dYq, cwH]
theorem qWm (c : Fin 3) (s t : Set (ℝ × ℝ)) :
    asg c '' (s \ t) = (asg c '' s) \ (asg c '' t) := by
  ext x
  simp only [dYq, mem_sdiff]
theorem aaQg {ι : Type*} (c : Fin 3) (D : ι → Set (ℝ × ℝ)) :
    asg c '' (base \ ⋃ i, D i) = base \ ⋃ i, asg c '' D i := by
  rw [qWm, qWq, image_iUnion]
theorem qWl {ι : Type*} (c : Fin 3) (D : ι → Set (ℝ × ℝ))
    {x : ℝ × ℝ} (hx : x ∈ base \ ⋃ i, asg c '' D i) :
    asg c '' connectedComponentIn (base \ ⋃ i, asg c '' D i) x =
      connectedComponentIn (base \ ⋃ i, D i) (asg c x) := by
  have h := (mLQ c).image_connectedComponentIn hx
  change asg c '' connectedComponentIn (base \ ⋃ i, asg c '' D i) x =
    connectedComponentIn (asg c '' (base \ ⋃ i, asg c '' D i)) (asg c x) at h
  rw [aaQg] at h
  simpa only [kfS] using h
theorem aaP7 (c : Fin 3) {M : Set (ℝ × ℝ)}
    (C : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) ≃ₜ M)
    (hC : C.f8) :
    ∃ G : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) ≃ₜ (asg c '' M),
      G.f8 ∧ ∀ x, (G x : ℝ × ℝ) = asg c (C x) := by
  obtain ⟨_, ⟨K, hK, hKM, _⟩, _⟩ := hC.symm
  have hF : fF (asg c) M :=
    ⟨K, hK, hKM, K.wY (asg c)⟩
  obtain ⟨H, hH, anh⟩ := hF.akI (cwH c).injective.injOn
  exact ⟨C.trans H, hC.trans hH, fun x => anh (C x)⟩
end PoincareMT.aY.bc0
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "I" => Icc (0 : ℝ) 1
open Classical in
theorem aiV.aaOY
    {ι κ α E : Type*} [Fintype ι] [Unique ι] [Fintype κ]
    [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L]
    {e : α → Qa (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D) (hdim : Fintype.card κ = 2)
    (F : lY ι κ L → E) (hF : Qf F)
    (akw : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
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
    ∃ (d r : Bool → Set E)
      (H : Ann ≃ₜ (F '' frontier D \ (J.space \ B.space) : Set E))
      (C : P2 × ℝ → E),
      (∀ side, c8 P2 (d side) (r side) ∧
        d side = F '' (awr ι κ L ''
          ({fun _ : ι => if side then (1 : ℝ) else -1} ×ˢ
            closedBall (0 : κ → ℝ) (3 / 2))) ∧
        r side = F '' (awr ι κ L ''
          ({fun _ : ι => if side then (1 : ℝ) else -1} ×ˢ
            sphere (0 : κ → ℝ) (3 / 2)))) ∧
      Disjoint (d false) (d true) ∧
      d false ∪ d true = F '' aCn ι κ L (3 / 2) ∧
      r false ∪ r true = B.space ∧
      H.f8 ∧
      (∀ z : Ann, depth 8 (z : P2) = -1 ↔ (H z : E) ∈ r false) ∧
      (∀ z : Ann, depth 8 (z : P2) = 1 ↔ (H z : E) ∈ r true) ∧
      fF C (Ann ×ˢ I) ∧ InjOn C (Ann ×ˢ I) ∧
      MapsTo C (Ann ×ˢ I) (F '' D) ∧
      (∀ z : Ann, C (z, 0) = H z) ∧
      (∀ z ∈ Ann ×ˢ I, C z ∈ F '' frontier D ↔ z.2 = 0) ∧
      (C '' (Ann ×ˢ I)) ∩ (F '' aCn ι κ L (3 / 2)) =
        r false ∪ r true ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ δ →
          IsOpen ((Subtype.val : (F '' D) → E) ⁻¹'
            (C '' ((Ann \ {z | depth 8 z = -1 ∨ depth 8 z = 1}) ×ˢ Ico 0 ε))) := by
  obtain ⟨d, r, hd, hdis, hcover⟩ := b.aaOu hdim F hF hfi
    J B hJ hBJ cLZ hpure k9 a5X bBg
  have aaW : sphere (0 : ι → ℝ) 1 =
      ({fun _ : ι => (-1 : ℝ)} ∪ {fun _ : ι => (1 : ℝ)}) := by
    ext x
    constructor
    · intro hx
      obtain ⟨side, kH⟩ := (ciZ (ι := ι)).surjective ⟨x, hx⟩
      have hv := congrArg Subtype.val kH
      rw [f7s] at hv
      cases side
      · exact Or.inl hv.symm
      · exact Or.inr hv.symm
    · rintro (hx | hx)
      · rw [show x = fun _ => (-1 : ℝ) from hx]
        simpa only [f7s, Bool.false_eq_true, if_false] using
          (ciZ (ι := ι) false).property
      · rw [show x = fun _ => (1 : ℝ) from hx]
        simpa only [f7s, if_true] using
          (ciZ (ι := ι) true).property
  have cpn : r false ∪ r true = B.space := by
    rw [(hd false).2.2, (hd true).2.2, bBg, aaW, union_prod, image_union, image_union]
    rfl
  have hremove : (d false \ r false) ∪ (d true \ r true) = J.space \ B.space := by
    ext x
    constructor
    · rintro (⟨hxd, hxr⟩ | ⟨hxd, hxr⟩)
      · refine ⟨hcover.subset (Or.inl hxd), ?_⟩
        intro hxB
        rcases cpn.symm.subset hxB with hx | hx
        · exact hxr hx
        · exact disjoint_left.mp hdis hxd ((hd true).1.1 hx)
      · refine ⟨hcover.subset (Or.inr hxd), ?_⟩
        intro hxB
        rcases cpn.symm.subset hxB with hx | hx
        · exact disjoint_left.mp hdis ((hd false).1.1 hx) hxd
        · exact hxr hx
    · rintro ⟨hxJ, hxB⟩
      rcases hcover.symm.subset hxJ with hx | hx
      · exact Or.inl ⟨hx, fun hr => hxB (cpn.subset (Or.inl hr))⟩
      · exact Or.inr ⟨hx, fun hr => hxB (cpn.subset (Or.inr hr))⟩
  have hball : c8 V3 (F '' D) (F '' frontier D) :=
    b.ball.e0b b.a0c F akw hfi
  have hmark : D ∩ frontier (p7 ι κ L) =
      aCn ι κ L (3 / 2) := by
    rcases b.position with ⟨hzero, _⟩ | ⟨_, _, _, _, _, hmark⟩
    · simp at hzero
    · exact hmark
  have hJS : J.space ⊆ F '' frontier D := by
    rw [a5X, ← hmark]
    apply image_mono
    intro x hx
    exact ((b.ball.ftK b.a0c).symm.subset hx).1
  have hdS (side) : d side ⊆ F '' frontier D := by
    apply Subset.trans _ hJS
    rw [← hcover]
    cases side
    · exact subset_union_left
    · exact subset_union_right
  obtain ⟨H, C, hH, hzero, hone, hC, hCi, mLz, d5R, bao, mLA, hCopen⟩ :=
    aaN3 hball d r (fun side => (hd side).1) hdS hdis
  have heq : F '' frontier D \ ((d false \ r false) ∪ (d true \ r true)) =
      F '' frontier D \ (J.space \ B.space) := by rw [hremove]
  refine ⟨d, r, H.trans (Homeomorph.setCongr heq), C, hd, hdis, hcover.trans a5X,
    cpn, hH.setCongr rfl heq, hzero, hone,
    hC, hCi, mLz, d5R, bao, ?_, hCopen⟩
  simpa only [← hcover.trans a5X] using mLA
theorem aiV.mK7
    {ι κ α : Type*} [Fintype ι] [Unique ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → Qa (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L)) (hdim : Fintype.card κ = 2) :
    ∃ (s : Finset (p7 ι κ L))
      (F : lY ι κ L → (s → ℝ × V3))
      (K J B : SimplicialComplex ℝ (s → ℝ × V3))
      (Q : p7 ι κ L ≃ₜ K.space)
      (g : (s → ℝ × V3) → p7 ι κ L)
      (d r : Bool → Set (s → ℝ × V3))
      (H : Ann ≃ₜ (F '' frontier D \ (J.space \ B.space) : Set (s → ℝ × V3)))
      (C : P2 × ℝ → (s → ℝ × V3)),
      Qf F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      InjOn F (p7 ι κ L) ∧ K.faces.Finite ∧
      K.space = F '' p7 ι κ L ∧
      (∀ x, (Q x : s → ℝ × V3) = F x) ∧ ContinuousOn g K.space ∧
      (∀ z : K.space, (g z : lY ι κ L) = (Q.symm z : _)) ∧
      e5 e (fun z => (g z : lY ι κ L)) K.space ∧
      c8 V3 (F '' D) (F '' frontier D) ∧
      J ≤ K ∧ B ≤ J ∧ J.faces.Finite ∧ B.faces.Finite ∧
      J.space = F '' aCn ι κ L (3 / 2) ∧
      B.space = F '' (awr ι κ L ''
        (sphere (0 : ι → ℝ) 1 ×ˢ sphere (0 : κ → ℝ) (3 / 2))) ∧
      (∀ side, c8 P2 (d side) (r side) ∧
        d side = F '' (awr ι κ L ''
          ({fun _ : ι => if side then (1 : ℝ) else -1} ×ˢ
            closedBall (0 : κ → ℝ) (3 / 2))) ∧
        r side = F '' (awr ι κ L ''
          ({fun _ : ι => if side then (1 : ℝ) else -1} ×ˢ
            sphere (0 : κ → ℝ) (3 / 2)))) ∧
      Disjoint (d false) (d true) ∧
      d false ∪ d true = F '' aCn ι κ L (3 / 2) ∧
      r false ∪ r true = B.space ∧ H.f8 ∧
      (∀ z : Ann, depth 8 (z : P2) = -1 ↔ (H z : s → ℝ × V3) ∈ r false) ∧
      (∀ z : Ann, depth 8 (z : P2) = 1 ↔ (H z : s → ℝ × V3) ∈ r true) ∧
      fF C (Ann ×ˢ I) ∧ InjOn C (Ann ×ˢ I) ∧
      MapsTo C (Ann ×ˢ I) (F '' D) ∧
      (∀ z : Ann, C (z, 0) = H z) ∧
      (∀ z ∈ Ann ×ˢ I, C z ∈ F '' frontier D ↔ z.2 = 0) ∧
      (C '' (Ann ×ˢ I)) ∩ (F '' aCn ι κ L (3 / 2)) =
        r false ∪ r true ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ δ →
          IsOpen ((Subtype.val : (F '' D) → (s → ℝ × V3)) ⁻¹'
            (C '' ((Ann \ {z | depth 8 z = -1 ∨ depth 8 z = 1}) ×ˢ Ico 0 ε))) := by
  obtain ⟨s, F, K, A, Q, g, J, B, hFc, akw, hfi, hK, hA, hKs, _, hA1, hA2,
    hQ, hgc, hg, abw, hball, _, _, _, _, kfA, _, hJ, _, _, a5X,
    hpure, k9, _, hBJ, hB, cLZ, bBg⟩ :=
      b.qVv he (by simp)
  obtain ⟨d, r, H, C, hd, hdis, hcover, cpn, hH, hzero, hone,
    hC, hCi, mLz, d5R, bao, mLA, hCopen⟩ :=
      b.aaOY hdim F hFc akw hfi J B hJ hBJ cLZ
        hpure k9 a5X bBg
  have bkM : c8 V3 (F '' D) (F '' frontier D) := by
    rw [← hA1, ← hA2]
    exact hball
  exact ⟨s, F, K, J, B, Q, g, d, r, H, C, hFc, akw, hfi, hK, hKs, hQ, hgc,
    hg, abw, bkM, kfA.trans (hA 0).1, hBJ, hJ, hB, a5X, bBg,
    hd, hdis, hcover, cpn, hH, hzero, hone, hC, hCi, mLz, d5R,
    bao, mLA, hCopen⟩
end PoincareMT.aY
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
open PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
theorem qPy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3)
    {β : ℝ} (hβ : 0 < β) (τ : C3 → E)
    (hτ : fF τ (oN ×ˢ Icc 0 β))
    (abD : ∀ x ∈ oN ×ˢ Icc 0 β,
      ∀ y ∈ oN ×ˢ Icc 0 β,
      τ x = τ y ↔ x.1 = y.1 ∧
        (x.2 = y.2 ∨ (x.2 = 0 ∧ y.2 = β) ∨ (x.2 = β ∧ y.2 = 0)))
    {M : Set E}
    (aaW : ∀ z ∈ oN ×ˢ Icc 0 β, τ z ∈ M ↔ z.1.2 = 0)
    (caps : Bool → Set E)
    (adJ : ∀ c, c8 P2 (caps c)
      ((fun t => τ ((if c then 1/4 else -1/4,0),t)) '' Icc 0 β))
    (b2Q : ∀ c, caps c ∩ M =
      (fun t => τ ((if c then 1/4 else -1/4,0),t)) '' Icc 0 β)
    (hdis : Disjoint (caps true) (caps false))
    {B b : Set E} (hB : c8 C3 B b)
    (aaXk : τ '' (oN ×ˢ Icc 0 β) ⊆ interior B)
    (qZo : ∀ c, caps c ⊆ interior B) :
    let rE := (fun z : P2 => τ ((z.1,0),z.2)) ''
      (Icc (-1/4:ℝ) (1/4) ×ˢ Icc 0 β)
    let boundary := rE ∪ (caps true ∪ caps false)
    c8 P2 (caps true ∪ rE)
        ((fun t => τ ((-1/4,0),t)) '' Icc 0 β) ∧
      (caps true ∪ rE) ∩ caps false =
        (fun t => τ ((-1/4,0),t)) '' Icc 0 β ∧
      ∃ R : Set E, c8 C3 R boundary ∧
        R ⊆ interior B ∧ frontier R = boundary ∧ frontier R ∩ M = rE := by
  dsimp only
  obtain ⟨kF,nZ,fq,H,hH,_,_⟩ :=
    aaXl hβ τ hτ abD aaW caps adJ b2Q hdis
  have gQB : (fun z : P2 => τ ((z.1,0),z.2)) ''
      (Icc (-1/4:ℝ) (1/4) ×ˢ Icc 0 β) ⊆ interior B := by
    rintro _ ⟨z,hz,rfl⟩
    apply aaXk
    refine ⟨((z.1,0),z.2),⟨(bQK _).mpr ?_,hz.2⟩,rfl⟩
    rw [abs_zero,add_zero,abs_le]
    constructor <;> linarith [hz.1.1,hz.1.2]
  have hcv : Convex ℝ (aoI.aqr 1) := by
    rw [aoI.cMe]
    simp only [ofPred_forall]
    exact convex_iInter fun i => (convex_Iic 0).affine_preimage
      (aoI.ci2 1 i)
  obtain ⟨R,hR,hRB,hRf⟩ := aaXb hdim H hH
    (aoI.cMf (Or.inl rfl)) hcv
    (aoI.c43 (Or.inl rfl)) (by simp)
    hB (union_subset gQB (union_subset (qZo true) (qZo false)))
  exact ⟨kF,nZ,R,hR,hRB,hRf,by rw [hRf]; exact fq⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
open PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "P3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem aaXg
    {E : Type*} [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    (h3 : Module.finrank ℝ E = 3)
    {D ef7 f5Q : Set P2} (bDS : c8 P2 ef7 f5Q)
    (blO : D ⊆ interior ef7) (F : P2 →ᴬ[ℝ] E) (hFi : Function.Injective F)
    {O : Set E} (hO : IsOpen O) (hFO : F '' ef7 ⊆ O) :
    ∃ B bd : Set E, c8 P3 B bd ∧ F '' D ⊆ interior B ∧ B ⊆ O := by
  obtain ⟨T, hzero, _, _⟩ := F.qML hFi h3
  obtain ⟨ε, hε, ad7⟩ := bDS.isCompact.qP8
    (hO.preimage T.continuous) (by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      have ht0 : t = 0 := ht
      change T (x, t) ∈ O
      rw [ht0, hzero]
      exact hFO ⟨x, hx, rfl⟩)
  let B := T '' (ef7 ×ˢ Icc (-ε) ε)
  let bd := T '' ((f5Q ×ˢ Icc (-ε) ε) ∪ (ef7 ×ˢ {-ε, ε}))
  have hprod := bDS.prod (aa2 (show -ε < ε by linarith))
  have hball : c8 P3 B bd :=
    hprod.affine_image T.toContinuousAffineMap T.injective.injOn
  refine ⟨B, bd, hball, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have cVa : x ∈ ef7 \ f5Q := by
      rw [← bDS.aYn rfl]
      exact blO hx
    apply hball.qZl
      (by simp [Module.finrank_prod, h3])
    refine ⟨⟨(x, 0), ⟨cVa.1, by constructor <;> linarith⟩, hzero x⟩, ?_⟩
    rintro ⟨z, hz, hzx⟩
    have bcz : z = (x, 0) := T.injective (hzx.trans (hzero x).symm)
    subst z
    rcases hz with hz | hz
    · exact cVa.2 hz.1
    · have ht : (0 : ℝ) = -ε ∨ (0 : ℝ) = ε := by simpa using hz.2
      rcases ht with ht | ht <;> linarith
  · rintro _ ⟨z, hz, rfl⟩
    exact ad7 hz
theorem aaXh
    {E : Type*} [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    (h3 : Module.finrank ℝ E = 3)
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
    (bQM : (fun t : ℝ => f (0, t)) '' Icc 0 β = P.boundary ℝ)
    (F : P2 →ᴬ[ℝ] E) (hFi : Function.Injective F)
    {O : Set E} (hO : IsOpen O)
    (hFO : F '' (D ∪ f '' (Icc (-1 : ℝ) 1 ×ˢ Icc 0 β)) ⊆ O) :
    ∃ B bd : Set E, c8 P3 B bd ∧ F '' D ⊆ interior B ∧ B ⊆ O := by
  obtain ⟨_, ef7, f5Q, bDS, blO, aBz, _⟩ :=
    aapD P hP hPi hD hβ f hf abD mJ bQM
  exact aaXg h3 bDS blO F hFi hO
    ((image_mono aBz).trans hFO)
theorem qOs
    {n : ℕ} (L : Polygon V3 (n + 3)) (hL : L.vH)
    (hLi : Function.Injective L) {D T : Set V3}
    (hD : c8 P2 D (L.boundary ℝ)) (hDT : D ⊆ T)
    (F : P2 →ᴬ[ℝ] V3) (R : V3 →ᴬ[ℝ] P2)
    (hRF : Function.LeftInverse R F) (hFR : EqOn (F ∘ R) id T)
    {β : ℝ} (hβ : 0 < β) (sigma : P3 → V3)
    (aUT : fF sigma (oN ×ˢ Icc 0 β))
    (adp : ∀ x ∈ oN ×ˢ Icc 0 β,
      sigma x ∈ T ↔ x.1 ∈ alP 0)
    (mJ : ∀ x ∈ oN ×ˢ Icc 0 β,
      sigma x ∈ L.boundary ℝ ↔ x.1 = (0, 0))
    (bQM : (fun t : ℝ => sigma ((0, 0), t)) '' Icc 0 β = L.boundary ℝ)
    (abD : ∀ x ∈ oN ×ˢ Icc 0 β,
      ∀ y ∈ oN ×ˢ Icc 0 β,
      sigma x = sigma y ↔ x.1 = y.1 ∧
        (x.2 = y.2 ∨ (x.2 = 0 ∧ y.2 = β) ∨ (y.2 = 0 ∧ x.2 = β)))
    {V : Set V3} (hV : IsOpen V) (hDV : D ⊆ V)
    (gRx : sigma '' (oN ×ˢ Icc 0 β) ⊆ V) :
    ∃ B bd : Set V3, c8 P3 B bd ∧ D ⊆ interior B ∧ B ⊆ V := by
  have hRi : InjOn R T := by
    intro x hx y hy heq
    exact (hFR hx).symm.trans ((congrArg F heq).trans (hFR hy))
  have hLT : L.boundary ℝ ⊆ T := hD.1.trans hDT
  let P := L.aUZ R.toAffineMap
  have hPb : P.boundary ℝ = R '' L.boundary ℝ := L.bYD R.toAffineMap
  obtain ⟨hPi, hP, _⟩ := L.cLE hL hLi R.toAffineMap
    F.toAffineMap (hFR.mono hLT)
  have hDp : c8 P2 (R '' D) (P.boundary ℝ) := by
    rw [hPb]
    exact hD.affine_image R (hRi.mono hDT)
  let f : P2 → P2 := R ∘ sigma ∘ avw 0
  have aa9 (x : P2) (hx : x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 β) :
      sigma (avw 0 x) ∈ T :=
    (adp _ (aXB 0 hx)).mpr (gQ1 0 hx)
  have hf : fF f (Icc (-1 : ℝ) 1 ×ˢ Icc 0 β) :=
    (aUT.comp (f5R hβ 0)
      (fun _ hx => aXB 0 hx)).postcomp R
  have mD6 : ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 β,
      ∀ y ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 β,
      f x = f y ↔ x.1 = y.1 ∧
        (x.2 = y.2 ∨ (x.2 = 0 ∧ y.2 = β) ∨ (y.2 = 0 ∧ x.2 = β)) := by
    intro x hx y hy
    have heq : f x = f y ↔ sigma (avw 0 x) = sigma (avw 0 y) :=
      ⟨fun h => hRi (aa9 x hx) (aa9 y hy) h, fun h => congrArg R h⟩
    rw [heq, abD _ (aXB 0 hx) _ (aXB 0 hy)]
    simp only [aVY, ↓reduceIte, Prod.mk.injEq, true_and]
  have mD7 : ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 β,
      f x ∈ P.boundary ℝ ↔ x.1 = 0 := by
    intro x hx
    have hmem : f x ∈ P.boundary ℝ ↔ sigma (avw 0 x) ∈ L.boundary ℝ := by
      rw [hPb]
      constructor
      · rintro ⟨y, hy, heq⟩
        exact hRi (hLT hy) (aa9 x hx) heq ▸ hy
      · exact fun h => mem_image_of_mem R h
    rw [hmem, mJ _ (aXB 0 hx)]
    simp only [aVY, ↓reduceIte, Prod.mk.injEq, true_and]
  have aaXi : (fun t : ℝ => f (0, t)) '' Icc 0 β = P.boundary ℝ := by
    rw [hPb, ← bQM, image_image]
    rfl
  have hFD : F '' (R '' D) = D := by
    rw [image_image]
    calc
      _ = id '' D := image_congr (hFR.mono hDT)
      _ = D := image_id _
  have hFO : F '' ((R '' D) ∪ f '' (Icc (-1 : ℝ) 1 ×ˢ Icc 0 β)) ⊆ V := by
    rw [image_union, hFD]
    refine union_subset hDV ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    change F (R (sigma (avw 0 x))) ∈ V
    rw [show F (R (sigma (avw 0 x))) =
      sigma (avw 0 x) from hFR (aa9 x hx)]
    exact gRx ⟨avw 0 x, aXB 0 hx, rfl⟩
  obtain ⟨B, bd, hB, hDB, hBV⟩ := aaXh
    (by simp : Module.finrank ℝ V3 = 3) P hP hPi hDp hβ f hf mD6
    mD7 aaXi F hRF.injective hV hFO
  exact ⟨B, bd, hB, hFD ▸ hDB, hBV⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
open dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
theorem aasF
    {E X ι κ : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    (G : SimplicialComplex ℝ V3) (hG : G.faces.Finite)
    (hGT : G.space ⊆ convexHull ℝ (A '' (s : Set E)) ∩ Q.target)
    (ccT : Q.symm '' G.space = (⋃ i, S i) ∩
      (g '' convexHull ℝ (s : Set E)))
    (hdim : ∀ a ∈ G.faces, a.card ≤ 2)
    (hinterior : ∀ v : G.vertices,
      (v : V3) ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 2)
    (ayC : ∀ v : G.vertices,
      (v : V3) ∉ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 1)
    (bbo : ∀ w ∈ G.space ∩ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))),
      ∀ V : Set V3, IsOpen V → w ∈ V →
        ∃ B : Qa V3 C3,
          w ∈ B.source ∧ B.source ⊆ V ∧ B w = 0 ∧
          k7 B B.source ∧
          k7 B.symm B.target ∧
          (∀ x ∈ B.source, Q.symm x ∈ ⋃ i, S i ↔ (B x).2 = 0) ∧
          ∀ x ∈ B.source,
            x ∈ convexHull ℝ (A '' (s : Set E)) ↔ (B x).1.1 = 0)
    (C : G.lJ.pZ.ConnectedComponent)
    {n : ℕ} (L : Polygon V3 (n + 3))
    (hL : L.vH) (hLi : Function.Injective L)
    (hLC : L.boundary ℝ = C.toSimpleGraph.akK (fun v => (v.val : V3)))
    (cLL : L.boundary ℝ ⊆ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))))
    (i : κ) {m : ℕ} (R : Polygon V3 (m + 3))
    (hR : R.vH) (hRi : Function.Injective R)
    {d : Set V3} (hd : c8 P2 d (R.boundary ℝ))
    (hdS : d ⊆ sphere (0 : V3) 1)
    (aNN : (sS i).map '' R.boundary ℝ = Q.symm '' L.boundary ℝ)
    {O : Set X} (hO : IsOpen O) (hrO : Q.symm '' L.boundary ℝ ⊆ O)
    {D : Set V3} (hD : c8 P2 D (L.boundary ℝ))
    (hDT : D ⊆ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))))
    (eBM : (Q.symm '' D) ∩ (⋃ j, S j) = Q.symm '' L.boundary ℝ)
    (hDO : Q.symm '' D ⊆ O) :
    ∃ (H : V3 →ᴬ[ℝ] ℝ) (l : ℕ) (sigma : C3 → V3),
      H.linear ≠ 0 ∧
      (∀ x, H x = 0 ↔ x ∈ affineSpan ℝ (A '' (s : Set E))) ∧
      fF sigma (oN ×ˢ Icc (0 : ℝ) (l + 3)) ∧
      MapsTo sigma (oN ×ˢ Icc (0 : ℝ) (l + 3))
        (Q.target ∩ Q.symm ⁻¹' O) ∧
      L.boundary ℝ ⊆ interior (sigma '' (oN ×ˢ Icc (0 : ℝ) (l + 3))) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        sigma x ∈ convexHull ℝ (A '' (s : Set E)) ↔ (x : C3).1 ∈ alP 0) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        Q.symm (sigma x) ∈ ⋃ j, S j ↔ (x : C3).1 ∈ alP 1) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        Q.symm (sigma x) ∈ S i ↔ (x : C3).1 ∈ alP 1) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        sigma x ∈ L.boundary ℝ ↔ (x : C3).1 = (0, 0)) ∧
      (fun t : ℝ => sigma ((0, 0), t)) '' Icc (0 : ℝ) (l + 3) = L.boundary ℝ ∧
      (∀ x y : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        sigma x = sigma y ↔ (x : C3).1 = (y : C3).1 ∧
          ((x : C3).2 = (y : C3).2 ∨
            ((x : C3).2 = 0 ∧ (y : C3).2 = l + 3) ∨
            ((y : C3).2 = 0 ∧ (x : C3).2 = l + 3))) ∧
      (∀ j, j ≠ i → Disjoint
        (Q.symm '' (sigma '' (oN ×ˢ Icc (0 : ℝ) (l + 3)))) (S j)) ∧
      (∀ x ∈ oN ×ˢ Icc (0 : ℝ) (l + 3),
        H (sigma x) = 0 ↔ x.1.1 = 0) ∧
      (((∀ x ∈ oN ×ˢ Icc (0 : ℝ) (l + 3),
          0 < x.1.1 → 0 < H (sigma x)) ∧
        (∀ x ∈ oN ×ˢ Icc (0 : ℝ) (l + 3),
          x.1.1 < 0 → H (sigma x) < 0)) ∨
       ((∀ x ∈ oN ×ˢ Icc (0 : ℝ) (l + 3),
          0 < x.1.1 → H (sigma x) < 0) ∧
        (∀ x ∈ oN ×ˢ Icc (0 : ℝ) (l + 3),
          x.1.1 < 0 → 0 < H (sigma x)))) ∧
      ∃ caps : Bool → Set V3,
        (∀ b, c8 P2 (caps b)
          ((fun t => sigma ((if b then 1 / 4 else -1 / 4, 0), t)) '' Icc 0 (l + 3)) ∧
          caps b ⊆ Q.target ∧ Q.symm '' caps b ⊆ O ∧
          (Q.symm '' caps b) ∩ (⋃ j, S j) =
            Q.symm '' ((fun t => sigma ((if b then 1 / 4 else -1 / 4, 0), t)) ''
              Icc 0 (l + 3)) ∧
          Disjoint (caps b) (convexHull ℝ (A '' (s : Set E)))) ∧
        Disjoint (caps true) (caps false) ∧
        Disjoint (Q.symm '' caps true) (Q.symm '' caps false) := by
  classical
  have hTQ : convexHull ℝ (A '' (s : Set E)) ⊆ Q.target := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := (A.toAffineMap.image_convexHull (s : Set E)).symm.subset hx
    change A u ∈ Q.target
    rw [← hA hu]
    exact Q.map_source (hmap hu)
  have hDQ : D ⊆ Q.target := hDT.trans (intrinsicInterior_subset.trans hTQ)
  have hLQ := hD.1.trans hDQ
  obtain ⟨J, hJ, hDJ, hJQ⟩ :=
    SimplicialComplex.a3s hD.isCompact
      Q.open_target hDQ
  obtain ⟨M, hM, hMs, f6n, bYH, _⟩ :=
    f6k S sS hdis Q hQ J hJ hJQ
  let O' := O ∩ (Q.source ∩ Q ⁻¹' interior J.space)
  have hO' : IsOpen O' := hO.inter (Q.isOpen_inter_preimage isOpen_interior)
  have iM9 : Q.symm '' D ⊆ O' := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hDO ⟨x, hx, rfl⟩, Q.map_target (hDQ hx), ?_⟩
    change Q (Q.symm x) ∈ interior J.space
    rw [Q.right_inv (hDQ hx)]
    exact hDJ hx
  obtain ⟨H, l, sigma, hH, adH, aUT, bpw, hInt, dgf, a4l,
      dte, aIK, a5l, bYF, cDT, hzero, ao6⟩ :=
    qOr S sS hdis K g hgi hs hs3 Q hQ A
      hmap hA G hG hGT ccT hdim hinterior ayC bbo C L hL hLi
      hLC cLL i R hR hRi hd hdS aNN hO' (image_mono hD.1 |>.trans iM9)
  have kcA : MapsTo sigma (oN ×ˢ Icc (0 : ℝ) (l + 3)) J.space := by
    intro x hx
    have h := (bpw hx).2.2.2
    change Q (Q.symm (sigma x)) ∈ interior J.space at h
    rw [Q.right_inv (bpw hx).1] at h
    exact interior_subset h
  have hDM : D ∩ M.space = L.boundary ℝ := by
    apply Subset.antisymm
    · rintro x ⟨hxD, hxM⟩
      have hp := eBM.subset
        ⟨⟨x, hxD, rfl⟩, (bYH x (interior_subset (hDJ hxD))).mpr hxM⟩
      obtain ⟨y, hy, heq⟩ := hp
      exact (Q.symm.injOn (hLQ hy) (hDQ hxD) heq) ▸ hy
    · intro x hx
      refine ⟨hD.1 hx, (bYH x (interior_subset (hDJ (hD.1 hx)))).mp ?_⟩
      exact (eBM.symm.subset ⟨x, hx, rfl⟩).2
  obtain ⟨F, R₀, hRF, hFR⟩ := mE0 K g hgi hs hs3 Q A hmap hA
  let V := Q.target ∩ Q.symm ⁻¹' O'
  have hV : IsOpen V := Q.symm.isOpen_inter_preimage hO'
  have hDV : D ⊆ V := fun x hx => ⟨hDQ hx, iM9 ⟨x, hx, rfl⟩⟩
  obtain ⟨caps, adJ, qOR⟩ := qMU L hL hLi hD
    (hDT.trans intrinsicInterior_subset) F R₀ hRF
    (hFR.mono (convexHull_subset_affineSpan _)) M hM hDM hV hDV
    (by positivity : (0 : ℝ) < l + 3) sigma aUT bpw
    (fun x hx => dgf ⟨x, hx⟩)
    (fun x hx => (bYH (sigma x) (kcA hx)).symm.trans (a4l ⟨x, hx⟩))
    (fun x hx => aIK ⟨x, hx⟩)
    (fun x hx y hy => bYF ⟨x, hx⟩ ⟨y, hy⟩)
    H.toAffineMap hH (fun x hx => (adH x).mpr (convexHull_subset_affineSpan _ hx))
    hzero ao6
  refine ⟨H, l, sigma, hH, adH, aUT, ?_, hInt, dgf, a4l, dte,
    aIK, a5l, bYF, cDT, hzero, ao6, caps, ?_, qOR, ?_⟩
  · exact fun x hx => ⟨(bpw hx).1, (bpw hx).2.1⟩
  · intro b
    obtain ⟨hball, dqX, b2Q, coU⟩ := adJ b
    refine ⟨hball, fun x hx => (dqX hx).1, ?_, ?_, coU⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (dqX hx).2.1
    · apply Subset.antisymm
      · rintro y ⟨⟨x, hx, rfl⟩, hxS⟩
        have hxJ : x ∈ J.space := by
          have hh := (dqX hx).2.2.2
          change Q (Q.symm x) ∈ interior J.space at hh
          rw [Q.right_inv (dqX hx).1] at hh
          exact interior_subset hh
        exact ⟨x, b2Q.subset ⟨hx, (bYH x hxJ).mp hxS⟩, rfl⟩
      · rintro _ ⟨x, hx, rfl⟩
        have hxc := hball.1 hx
        have hxJ : x ∈ J.space := by
          have hh := (dqX hxc).2.2.2
          change Q (Q.symm x) ∈ interior J.space at hh
          rw [Q.right_inv (dqX hxc).1] at hh
          exact interior_subset hh
        exact ⟨⟨x, hxc, rfl⟩, (bYH x hxJ).mpr (b2Q.symm.subset hx).2⟩
  · apply disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ ⟨z, hz, heq⟩
    have hzx : z = x := Q.symm.injOn ((adJ false).2.1 hz).1
      ((adJ true).2.1 hx).1 heq
    exact disjoint_left.mp qOR hx (hzx ▸ hz)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaSF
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
    {d r : Set E} (hd : c8 (ℝ × ℝ) d r)
    (hdT : d ⊆ convexHull ℝ (t : Set E))
    (egm : d ∩ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) = r)
    (hdS : d ∩ g ⁻¹' (⋃ i, S i) = r)
    {O : Set X} (hO : IsOpen O) (hrO : g '' r ⊆ O) :
    ∃ H : X ≃ₜ X,
      (∀ i j, (e i).symm.trans (H.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (H.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      EqOn H id Oᶜ ∧ (∀ j x, H x ∈ S j ↔ x ∈ S j) ∧
      e5 e (H ∘ g) d ∧ InjOn (H ∘ g) d ∧
      (H ∘ g) '' d ⊆ interior (g '' convexHull ℝ (t : Set E)) ∧
      ((H ∘ g) '' d) ∩ (⋃ i, S i) = (H ∘ g) '' r ∧
      Qg ((H ∘ g) '' d) ∧
      Disjoint ((H ∘ g) '' r) (g '' r) ∧
      (∀ x ∈ g '' convexHull ℝ (t : Set E),
        H x ∈ interior (g '' convexHull ℝ (t : Set E)) ∨ H x = x) := by
  obtain ⟨J,L,hJ,hJs,hL,hLs⟩ := hd.aN8
  have hdK : d ⊆ K.space := hdT.trans (K.convexHull_subset_space ht)
  have hrK : r ⊆ K.space := hd.1.trans hdK
  have iuf : Qg (g '' r) :=
    (hLs ▸ L.adC hL).image_of_continuousOn (hg.continuousOn.mono hrK)
  have hrS : g '' r ⊆ ⋃ i, S i := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hdS.symm.subset hx).2
  have bx9 : g '' r ⊆ g '' intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) :=
    image_mono (fun _ hx => (egm.symm.subset hx).2)
  obtain ⟨H,apQ,dgK,auH,hHS,dIs,hHr⟩ := aaSG
    he hcover K hK g hg hgi Q hQ A hmap hA S sS hdis hSV u6 arx ht ht4
    iuf hrS bx9 hO hrO
  have hgJ : e5 e g J.space := hg.restrict_finite J hJ (hJs.subset.trans hdK)
  have hHg : e5 e (H ∘ g) d := hJs ▸ hgJ.cwp J hJ H hcover apQ
  obtain ⟨ball⟩ := bUI
    (dgI t (K.indep ht) ht4)
    (ContinuousLinearEquiv.refl ℝ V3) hg (K.convexHull_subset_space ht) hgi
  have lU : (H ∘ g) '' d ⊆ interior (g '' convexHull ℝ (t : Set E)) := by
    rintro _ ⟨x,hx,rfl⟩
    by_cases hxr : x ∈ r
    · exact hHr (mem_image_of_mem H (mem_image_of_mem g hxr))
    · have aga : g x ∈ interior (g '' convexHull ℝ (t : Set E)) := by
        apply (mem_interior_iff_notMem_frontier (mem_image_of_mem g (hdT hx))).mpr
        rw [ball.frontier_eq]
        rintro ⟨y,hy,hyx⟩
        have hyK := K.convexHull_subset_space ht
          (intrinsicFrontier_subset (t.finite_toSet.isCompact_convexHull ℝ).isClosed hy)
        have hyx' : y = x := hgi hyK (hdK hx) hyx
        exact hxr (egm.subset ⟨hx,hyx' ▸ hy⟩)
      rcases dIs (g x) (mem_image_of_mem g (hdT hx)) with hi | hf
      · exact hi
      · simpa only [Function.comp_apply,hf] using aga
  refine ⟨H,apQ,dgK,auH,hHS,hHg,H.injective.injOn.comp (hgi.mono hdK)
    (mapsTo_univ _ _),lU,?_,hd.isCompact.image_of_continuousOn hHg.continuousOn,?_,dIs⟩
  · ext y
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hys⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hys
      exact ⟨x,hdS.subset ⟨hx,mem_iUnion.mpr ⟨i,(hHS i (g x)).mp hi⟩⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp ((hdS.symm.subset hx).2)
      exact ⟨⟨x,hd.1 hx,rfl⟩,mem_iUnion.mpr ⟨i,(hHS i (g x)).mpr hi⟩⟩
  · apply disjoint_left.mpr
    intro y e0F aZ5
    have aB5 := lU (image_mono hd.1 e0F)
    have auv : y ∈ frontier (g '' convexHull ℝ (t : Set E)) :=
      ball.frontier_eq.symm ▸ bx9 aZ5
    exact auv.2 aB5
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
theorem ab1E
    (hR : Qg R) (he : j3 e R)
    (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hDR : MapsTo j D R)
    (kZ : ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q)
    {U : Set X} (hU : IsOpen U) (hDU : j '' D ⊆ U) :
    ∃ P : uY e R j,
      MapsTo P.map (D ×ˢ I) U ∧
      IsOpen ((Subtype.val : R → X) ⁻¹' P.acw) ∧
      Qg P.vY ∧
      interior P.vY = interior R \ P.wR ∧
      frontier P.vY = (frontier R \ P.acw) ∪ P.agy ∧
      P.wR ∩ P.vY = P.agy ∧
      P.wR ∪ P.vY = R ∧
      (interior P.vY).Nonempty := by
  obtain ⟨P, hP, hopen⟩ := f7m hR he hj hemb hDR kZ hU hDU
  have aa9 : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw) :=
    (hopen (1 / 2) (by norm_num) (by norm_num)).1
  exact ⟨P, hP, aa9, P.a9y hR aa9⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
private theorem abXR
    {X : Type*} [Qb X] {D P N U : Set X}
    (hD : IsClosed D) (l7 : closure (interior D) = D)
    (hne : (frontier D ∩ U).Nonempty) (hU : IsOpen U)
    (hcover : U ⊆ frontier D ∪ P ∪ N)
    (hP : IsPreconnected P) (hN : IsPreconnected N)
    (hPF : Disjoint P (frontier D)) (hNF : Disjoint N (frontier D)) :
    (P ⊆ interior D ∧ Disjoint N D) ∨ (N ⊆ interior D ∧ Disjoint P D) := by
  obtain ⟨x, hx, hxU⟩ := hne
  have an3 : x ∈ closure (interior D) := l7.symm ▸ hD.frontier_subset hx
  obtain ⟨y, hyU, aB5⟩ := mem_closure_iff.mp an3 U hU hxU
  have e0O : x ∈ closure Dᶜ := by
    rw [frontier_eq_closure_inter_closure] at hx
    exact hx.2
  obtain ⟨z, hzU, byN⟩ := mem_closure_iff.mp e0O U hU hxU
  have hy : y ∈ P ∪ N := by
    rcases hcover hyU with (hf | hp) | hn
    · exact (hf.2 aB5).elim
    · exact Or.inl hp
    · exact Or.inr hn
  have hz : z ∈ P ∪ N := by
    rcases hcover hzU with (hf | hp) | hn
    · exact (byN (hD.frontier_subset hf)).elim
    · exact Or.inl hp
    · exact Or.inr hn
  rcases Poincare.Topology.dXM hP hD hPF with
    hPi | hPo
  · rcases Poincare.Topology.dXM hN hD hNF with
      hNi | hNo
    · exact (byN (interior_subset (hz.elim (fun h => hPi h) (fun h => hNi h)))).elim
    · exact Or.inl ⟨hPi, hNo⟩
  · rcases Poincare.Topology.dXM hN hD hNF with
      hNi | hNo
    · exact Or.inr ⟨hNi, hPo⟩
    · exact (hy.elim (fun h => disjoint_left.mp hPo h (interior_subset aB5))
        (fun h => disjoint_left.mp hNo h (interior_subset aB5))).elim
theorem oG.abXS
    {E X ι : Type*} [Qb E] [Qb X]
    {e : ι → Qa X (Fin 3 → ℝ)} {N S : Set X}
    (sph : oG e S) (hN : IsClosed N)
    (l7 : closure (interior N) = N)
    (A : Set E) (HB : A ≃ₜ S) (c : E × ℝ → X)
    {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn c (A ×ˢ Icc (-r) r))
    (cW : ∀ z ∈ A ×ˢ Icc (-r) r, c z ∈ frontier N ↔ z.2 = 0)
    (hopen : IsOpen (c '' (A ×ˢ Ioo (-r) r))) :
    (c '' (A ×ˢ Ioc 0 r) ⊆ interior N ∧ Disjoint (c '' (A ×ˢ Ico (-r) 0)) N) ∨
      (c '' (A ×ˢ Ico (-r) 0) ⊆ interior N ∧ Disjoint (c '' (A ×ˢ Ioc 0 r)) N) := by
  have hA : IsConnected A := isConnected_iff_connectedSpace.mpr
    (HB.connectedSpace_iff.mpr (isConnected_iff_connectedSpace.mp sph.isConnected))
  have eH9 : A ×ˢ Ioc 0 r ⊆ A ×ˢ Icc (-r) r := by
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], hz.2.2⟩
  have eIY : A ×ˢ Ico (-r) 0 ⊆ A ×ˢ Icc (-r) r := by
    intro z hz
    exact ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩
  refine abXR hN l7 ?_ hopen ?_ ?_ ?_ ?_ ?_
  · obtain ⟨x, hx⟩ := hA.nonempty
    refine ⟨c (x, 0), (cW (x, 0) ⟨hx, by constructor <;> linarith⟩).mpr rfl,
      (x, 0), ⟨hx, by constructor <;> linarith⟩, rfl⟩
  · rintro x ⟨z, hz, rfl⟩
    rcases lt_trichotomy z.2 0 with hneg | hzero | hpos
    · exact Or.inr ⟨z, ⟨hz.1, hz.2.1.le, hneg⟩, rfl⟩
    · exact Or.inl (Or.inl ((cW z ⟨hz.1, hz.2.1.le, hz.2.2.le⟩).mpr hzero))
    · exact Or.inl (Or.inr ⟨z, ⟨hz.1, hpos, hz.2.2.le⟩, rfl⟩)
  · exact (hA.isPreconnected.prod isPreconnected_Ioc).image c (hc.mono eH9)
  · exact (hA.isPreconnected.prod isPreconnected_Ico).image c (hc.mono eIY)
  · apply disjoint_left.mpr
    rintro x ⟨z, hz, rfl⟩ hx
    exact hz.2.1.ne' ((cW z (eH9 hz)).mp hx)
  · apply disjoint_left.mpr
    rintro x ⟨z, hz, rfl⟩ hx
    exact hz.2.2.ne ((cW z (eIY hz)).mp hx)
namespace acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
theorem abXT
    {E : Type*} [Qc E] [Qe ℝ E]
    (phi : C(H, H)) (theta theta' : C)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (aHC : K.space ≃ₜ v7 phi theta)
    {N S U : Set X} (hN : IsClosed N)
    (cW : frontier N = (N ∩ frontier R) ∪
      (v7 phi theta ∪ v7 phi theta'))
    (hAB : Disjoint (v7 phi theta) (v7 phi theta'))
    (hSne : S.Nonempty) (hS : S ⊆ v7 phi theta)
    (xO : ∀ x ∈ S, connectedComponentIn (v7 phi theta) x = S)
    (lW : Disjoint S (frontier R)) (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ W : Set X, IsOpen W ∧ S ⊆ W ∧ W ⊆ U ∧
      (∀ y ∈ W, y ∈ frontier N ↔ y ∈ S) ∧
      Disjoint W (v7 phi theta \ S) ∧ Disjoint W (v7 phi theta') := by
  let : T2Space ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.t2Space
  let : LocallyPathConnectedSpace K.space := K.locallyPathConnectedSpace_of_finite hK
  let : LocallyPathConnectedSpace (v7 phi theta) :=
    aHC.isQuotientMap.locallyPathConnectedSpace
  obtain ⟨x, hx⟩ := hSne
  have hSo : IsOpen ((Subtype.val : v7 phi theta → X) ⁻¹' S) := by
    rw [← xO x hx, connectedComponentIn_eq_image (hS hx),
      preimage_image_eq _ Subtype.val_injective]
    exact isOpen_connectedComponent
  obtain ⟨V, hV, hVS⟩ := isOpen_induced_iff.mp hSo
  have d4H (y : X) (hy : y ∈ v7 phi theta) : y ∈ V ↔ y ∈ S := by
    exact Iff.of_eq (congrArg
      (fun A : Set (v7 phi theta) => (⟨y, hy⟩ : v7 phi theta) ∈ A) hVS)
  let G : Set X := (N ∩ frontier R) ∪ v7 phi theta'
  have hG : IsClosed G :=
    (hN.inter isClosed_frontier).union (b3K phi theta').isClosed
  let W : Set X := (V \ G) ∩ U
  have hSW : S ⊆ W := by
    intro y hy
    refine ⟨⟨(d4H y (hS hy)).mpr hy, ?_⟩, hSU hy⟩
    rintro (aZ5 | b7s)
    · exact disjoint_left.mp lW hy aZ5.2
    · exact disjoint_left.mp hAB (hS hy) b7s
  refine ⟨W, (hV.sdiff hG).inter hU, hSW, inter_subset_right, ?_, ?_, ?_⟩
  · intro y hy
    constructor
    · intro hyf
      rw [cW] at hyf
      rcases hyf with aZ5 | (kpr | b7s)
      · exact (hy.1.2 (Or.inl aZ5)).elim
      · exact (d4H y kpr).mp hy.1.1
      · exact (hy.1.2 (Or.inr b7s)).elim
    · intro hyS
      rw [cW]
      exact Or.inr (Or.inl (hS hyS))
  · exact disjoint_left.mpr fun y hy hz => hz.2 ((d4H y hz.1).mp hy.1.1)
  · exact disjoint_left.mpr fun y hy hz => hy.1.2 (Or.inr hz)
end acr
theorem oG.m8T
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qa X (Fin 3 → ℝ)} {R N S U : Set X}
    (sph : oG e S) (hR : Qg R) (heR : j3 e R)
    (heN : j3 e N) (aVG : S ⊆ interior R)
    (hU : IsOpen U) (hSU : S ⊆ U)
    (j8 : ∀ x ∈ U, x ∈ frontier N ↔ x ∈ S) :
    ∃ (t : Finset R) (K : SimplicialComplex ℝ (t → ℝ × (Fin 3 → ℝ)))
      (HB : K.space ≃ₜ S) (c : (t → ℝ × (Fin 3 → ℝ)) × ℝ → X) (r : ℝ),
      K.faces.Finite ∧ 0 < r ∧ r ≤ 1 / 2 ∧
      e5 e c (K.space ×ˢ Icc (-1 : ℝ) 1) ∧
      Topology.IsEmbedding (fun z : (K.space ×ˢ Icc (-1 : ℝ) 1 :
        Set ((t → ℝ × (Fin 3 → ℝ)) × ℝ)) => c z) ∧
      (∀ x : K.space, c ((x : t → ℝ × (Fin 3 → ℝ)), 0) = HB x) ∧
      MapsTo c (K.space ×ˢ Icc (-r) r) (U ∩ interior R) ∧
      (∀ z ∈ K.space ×ˢ Icc (-r) r, c z ∈ frontier N ↔ z.2 = 0) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ r → IsOpen (c '' (K.space ×ˢ Ioo (-ε) ε))) ∧
      ((c '' (K.space ×ˢ Ioc 0 r) ⊆ interior N ∧
          Disjoint (c '' (K.space ×ˢ Ico (-r) 0)) N) ∨
        (c '' (K.space ×ˢ Ico (-r) 0) ⊆ interior N ∧
          Disjoint (c '' (K.space ×ˢ Ioc 0 r)) N)) := by
  obtain ⟨t, K, HB, c, hK, hc, hi, _, hbase, hzero, r, hr, a9N, hmaps, hopen⟩ :=
    sph.qNj hR heR aVG hU hSU
  have hsub : K.space ×ˢ Icc (-r) r ⊆ K.space ×ˢ Icc (-1 : ℝ) 1 := by
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have cW (z) (hz : z ∈ K.space ×ˢ Icc (-r) r) :
      c z ∈ frontier N ↔ z.2 = 0 :=
    (j8 (c z) (hmaps hz).1).trans (hzero ⟨z, hsub hz⟩)
  refine ⟨t, K, HB, c, r, hK, hr, a9N, hc, hi, hbase, hmaps, cW, hopen, ?_⟩
  exact sph.abXS heN.closed heN.aJn K.space HB c hr
    (hc.continuousOn.mono hsub) cW (hopen r hr le_rfl)
namespace acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
theorem abXQ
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
    {S U : Set X} (hSne : S.Nonempty) (hS : S ⊆ v7 phi theta)
    (xO : ∀ x ∈ S, connectedComponentIn (v7 phi theta) x = S)
    (lW : Disjoint S (frontier R)) (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ (t : Finset R) (K : SimplicialComplex ℝ (t → ℝ × V3))
      (HB : K.space ≃ₜ S) (c : (t → ℝ × V3) × ℝ → X) (r : ℝ),
      K.faces.Finite ∧ 0 < r ∧ r ≤ 1 / 2 ∧
      e5 e c (K.space ×ˢ Icc (-1 : ℝ) 1) ∧
      Topology.IsEmbedding (fun z : (K.space ×ˢ Icc (-1 : ℝ) 1 :
        Set ((t → ℝ × V3) × ℝ)) => c z) ∧
      (∀ x : K.space, c ((x : t → ℝ × V3), 0) = HB x) ∧
      MapsTo c (K.space ×ˢ Icc (-r) r) (U ∩ interior R) ∧
      (∀ z ∈ K.space ×ˢ Icc (-r) r,
        c z ∈ frontier (wQ phi u v) ↔ z.2 = 0) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ r → IsOpen (c '' (K.space ×ˢ Ioo (-ε) ε))) ∧
      ((c '' (K.space ×ˢ Ioc 0 r) ⊆ interior (wQ phi u v) ∧
          Disjoint (c '' (K.space ×ˢ Ico (-r) 0)) (wQ phi u v)) ∨
        (c '' (K.space ×ˢ Ico (-r) 0) ⊆ interior (wQ phi u v) ∧
          Disjoint (c '' (K.space ×ˢ Ioc 0 r)) (wQ phi u v))) ∧
      Disjoint (c '' (K.space ×ˢ Icc (-r) r)) (v7 phi theta \ S) ∧
      Disjoint (c '' (K.space ×ˢ Icc (-r) r)) (v7 phi theta') := by
  let h := (Homeomorph.refl (Fin 1 → ℝ)).prodCongr
    (aHc (Fin 2))
  let : TopologicalSpace.MetrizableSpace X := h.isEmbedding.metrizableSpace
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨sph⟩ := m8S e d phi jw F0 heN cW
    hAB aij hinj hSne hS xO lW
  obtain ⟨s, F, K0, A, aHC, g, _, _, _, hK0, _⟩ :=
    gXT e d phi jw F0 heN cW hAB aij
  obtain ⟨W, hW, hSW, hWU, j8, hrest, abZ⟩ :=
    abXT phi theta theta' K0 hK0 aHC
      heN.closed cW hAB hSne hS xO lW hU hSU
  have aVG : S ⊆ interior R := by
    intro x hx
    by_contra hn
    apply disjoint_left.mp lW hx
    rw [jw.bh2.closed.frontier_eq]
    exact ⟨bw0 phi theta (hS hx), hn⟩
  obtain ⟨t, K, HB, c, r, hK, hr, a9N, hc, hi, hbase, hmaps, hf, hopen, ao6⟩ :=
    sph.m8T (bDR (Fin 1) (Fin 2) L)
      jw.bh2 heN aVG hW hSW j8
  refine ⟨t, K, HB, c, r, hK, hr, a9N, hc, hi, hbase,
    (fun z hz => ⟨hWU (hmaps hz).1, (hmaps hz).2⟩), hf, hopen, ao6, ?_, ?_⟩
  · exact disjoint_left.mpr fun _ ⟨z, hz, hzx⟩ hx =>
      disjoint_left.mp hrest (hzx ▸ (hmaps hz).1) hx
  · exact disjoint_left.mpr fun _ ⟨z, hz, hzx⟩ hx =>
      disjoint_left.mp abZ (hzx ▸ (hmaps hz).1) hx
end acr
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
theorem alo.kpq
    {X ι : Type*} [Qb X]
    {e : ι → Qa X (Fin 3 → ℝ)} {R S : Set X}
    (hI : alo e R) (hS : S ⊆ interior R)
    (aaW : Nonempty (oG e S)) :
    ∃ D : Set X, Qg D ∧ D ⊆ interior R ∧ Nonempty (adW e D S) := by
  obtain ⟨D, hDR, ⟨b⟩⟩ := hI.2 S hS aaW
  exact ⟨D, b.isCompact, b.subset_interior hDR hS, ⟨b⟩⟩
namespace acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
end acr
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
local notation "Ann" => m9 8 1
theorem abZr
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
    ∃ (S : Set X) (A : Ann ≃ₜ S) (q : ℝ × ℝ → X),
      S ⊆ v7 phi theta ∧
      (∀ x ∈ S, connectedComponentIn (v7 phi theta) x = S) ∧
      e5 e q Ann ∧
      (∀ x : Ann, (A x : X) = q x) ∧
      ∀ side z, (A (dO.ab3 side z) : X) =
        (aU9 phi theta F0 (aQb side)
          (beK side)
          (AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) (4 * (128 : ℝ))
            (by norm_num) (by norm_num) z) : X) := by
  classical
  obtain ⟨s, F, S, K, J, G, g, gamma, delta, hJK, hFc, hF, hFi, hSF,
    xO, hK, hKs, hGF, hGg, abw, hpure, abz, hconn, k9,
    hdis, kN, hdelta, hsource, lW⟩ :=
    abZs
      e d hd phi jw F0 heN cW hAB aij hinj
  obtain ⟨a, ha, aec, aeB⟩ := qVl
    K hK hpure (by intro w hw; convert! abz w hw) hconn J hJK gamma kN
      (hdis Bool.false_ne_true)
      k9 (delta false 0) (lW false).1.2 (lW false).2
  obtain ⟨A, hA, hAv⟩ := abZt
    hd phi jw theta F0 F hF hSF G hGF a ha (fun side => (J side).space)
      (fun side => SimplicialComplex.zV (hJK side))
      delta hdelta hsource (by intro side x; cases side; exact aec x; exact aeB x)
  obtain ⟨q, hq, hqv⟩ := abZu e A hA G g abw hGg
  refine ⟨S, A.trans G, q, hSF, xO, hq, hqv, ?_⟩
  intro side z
  let scale := AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) (4 * (128 : ℝ))
    (by norm_num) (by norm_num)
  let y : S := ⟨aU9 phi theta F0 (aQb side)
    (beK side) (scale z), hsource side (scale z)⟩
  have hy : G.symm y = A (dO.ab3 side z) := by
    apply Subtype.ext
    exact (hGF y).trans (hAv side z).symm
  change (G (A (dO.ab3 side z)) : X) = (y : X)
  rw [← hy, G.apply_symm_apply]
end PoincareMT.aY.acr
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
variable {X ι : Type} [Qb X] {e : ι → Qa X V3}
  {S : SimplicialComplex ℝ (V1 × V2)} {g : (V1 × V2) → X}
  {r : X → ℝ} {C R : Set X} {st : Stage e S g r C} {F : Bool → Set X}
theorem bw9.i23 (P : bw9 st R F) :
    letI : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
    (P.model.boundary.ai9 P.mark).faces =
      (P.model.boundary.ai9 (P.aia false)).faces ∪
      (P.model.boundary.ai9 (P.aia true)).faces := by
  classical
  let : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
  apply P.model.boundary.q42
    (P.aia false) (P.aia true) P.mark P.ks0 ?_ P.disjoint
  intro s hs hv
  exact P.cV3.subset (P.e2M s (P.model.boundary_le hs)
    (fun v hvs ↦ P.ks0.symm.subset (hv v hvs)))
set_option maxHeartbeats 800000 in
theorem bw9.acBj
    (P : bw9 st R F) (O : aqA st.Carrier) :
    letI : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
    ∃ c : ∀ b : Bool, m9 1 (1 / 8) ≃ₜ
        (P.model.boundary.ai9 (P.aia b)).space,
      (∀ b, (c b).f8) ∧ (∀ b, (c b).symm.f8) ∧
      (∀ b x, (c b x : P.model.sample → ℝ × V3) ∈ (P.aia b).space ↔ depth 1 x = 0) ∧
      ∀ b x, (c b x : P.model.sample → ℝ × V3) ∈
          (P.model.boundary.aaB.auK
            (P.model.boundary.ai9 P.mark)).space ↔
        depth 1 x = -(1 / 8 : ℝ) ∨ depth 1 x = 1 / 8 := by
  classical
  let : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
  obtain ⟨n, p, hpi, hpv, hpf, hD⟩ := P.acBk O
  let D := fun b ↦ Classical.choice (hD b)
  obtain ⟨hpure, k9, abz⟩ := P.i24
  have cjc : ∀ s ∈ P.model.boundary.faces,
      ∃ t ∈ P.model.boundary.faces, t.card = 3 ∧ s ⊆ t := by
    intro s hs
    obtain ⟨t, ht, hst, htc⟩ := hpure s hs
    exact ⟨t, ht, htc, hst⟩
  have bQO : ∀ s ∈ P.model.boundary.faces, s.card = 2 →
      {t | t ∈ P.model.boundary.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2 := by
    intro s hs hsc
    simpa only [SimplicialComplex.a7d, hsc] using k9 s hs hsc
  have hcard (b : Bool) : ∀ s ∈ (P.aia b).faces, s.card ≤ 2 := by
    intro s hs
    obtain ⟨_, j, hsj⟩ := (hpf b s).mp hs
    exact (Finset.card_le_card hsj).trans Finset.card_le_two
  have dIW (b : Bool) : ∀ v ∈ (P.aia b).vertices,
      IsConnected (P.model.boundary.link v).space := by
    intro v hv
    simpa only [SimplicialComplex.aYo] using abz v (P.bwS b hv)
  have H := fun b ↦ cEJ.q43
    (P.bwS b) cjc bQO (P.rCM b) (hcard b)
    (hpi b) (hpv b) (hpf b) (dIW b) (D b)
  choose c hc hci lP j8 using H
  refine ⟨c, hc, hci, lP, ?_⟩
  intro b x
  rw [← j8 b x]
  cases b
  · exact P.model.boundary.aaB.ki7
      _ _ _ P.i23 P.gZy (c false x).property
  · apply P.model.boundary.aaB.ki7
      _ _ _ ?_ P.gZy.symm (c true x).property
    rw [P.i23, union_comm]
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => wZ.m9 8 1
local notation "Rim" => Set.ofPred (fun z : P2 => wZ.depth 8 z = -1 ∨
  wZ.depth 8 z = 1)
variable {U M ι : Type*} [Qc U] [Qe ℝ U]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K₀ A₀ : SimplicialComplex ℝ P2} {j : P2 → t.Carrier} {R wS : Set M}
theorem aLz.acxu
    (D : aLz step K₀ A₀ j R wS)
    (aq5 : D.K.space = Ann) (bgg : A₀.space = Rim)
    (he : PoincareMT.aY.j3 e R) (hF : wS ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' wS))
    (a b : D.K.space) (hab : a ≠ b) (bG7 : (a : P2) ∈ A₀.space)
    (hpair : D.projected a = D.projected b)
    {W : Set s.Carrier} (amu : IsOpen W) (haW : D.projected a ∈ W)
    (hW : W ∩ ((fun z : P2 × P2 => D.projected z.1) '' D.bnM) ⊆ {D.projected a}) :
    Nonempty (nfZ D a W) := by
  let a' : Ann := ⟨a, aq5.subset a.property⟩
  let b' : Ann := ⟨b, aq5.subset b.property⟩
  have hab' : a' ≠ b' := by
    intro h
    apply hab
    apply Subtype.ext
    exact congrArg (fun x : Ann => (x : P2)) h
  obtain ⟨N, Small, biS, _, dhk, hcenter, hfix, mD⟩ :=
    D.acxz aq5 bgg he hF hopen
      a' b' hab' (bgg.subset bG7) hpair amu haW hW 1 zero_lt_one
  exact ⟨{
    motion := N.ambient
    small := Small
    continuous := N.continuous
    b6b := N.bp3
    zero := N.zero
    afd := N.fvX
    region := N.region
    mark := N.mark
    outside := fun u => gTB N.window N.chart
      N.aTZ (fun _ hz => (N.bc4 hz).2)
      (fun _ hz => (N.bc4 hz).1) (N.outside u)
    compact := biS
    dhj := subset_union_left.trans dhk
    eie := hfix
    center := hcenter
    crossings := mD }⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology unitInterval
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
variable {U M ι : Type*} [Qc U] [Qe ℝ U]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K₀ A₀ : SimplicialComplex ℝ P2} {j : P2 → t.Carrier} {R wS : Set M}
theorem aLz.acxq
    (D : aLz step K₀ A₀ j R wS)
    (repair : ∀ (a b : D.K.space), a ≠ b → D.projected a = D.projected b →
      ∀ W : Set s.Carrier, IsOpen W → D.projected a ∈ W →
        W ∩ ((fun z : P2 × P2 => D.projected z.1) '' D.bnM) ⊆ {D.projected a} →
        Nonempty (nfZ D a W)) :
    Nonempty (dvF D) := by
  classical
  obtain ⟨n, q, _, W, hW, hdis, _, _⟩ :=
    D.iQW D.acxo D.rBA
  have aqI (k : Fin n) : ∃ a b : D.K.space,
      a ≠ b ∧ D.projected a = (q k : s.Carrier) ∧
        D.projected b = (q k : s.Carrier) := by
    obtain ⟨a, b, hab, hpair, _, _, ha⟩ := (hW k).2.2.2.2.2
    have hz := D.e2e.subset (D.rBA hpair)
    have hxy : D.projected a = D.projected b := by
      simpa only [aLz.projected, aLz.endpoint,
        ← D.dYI, Function.comp_apply] using hz.2.2.1
    have ha' : D.projected a = (q k : s.Carrier) := by
      simpa only [aLz.projected, aLz.endpoint,
        ← D.dYI, Function.comp_apply] using ha
    exact ⟨a, b, hab, ha', hxy.symm.trans ha'⟩
  choose a b hab ha hb using aqI
  have af9 (k : Fin n) :
      W k ∩ ((fun z : P2 × P2 => D.projected z.1) '' D.bnM) ⊆
        {D.projected (a k)} := by
    intro z hz
    have hzB : z ∈ (fun z : P2 × P2 =>
        step.projection (step.inclusion (D.initial.map z.1))) '' D.bnM := by
      simpa only [aLz.projected, aLz.endpoint,
        ← D.dYI, Function.comp_apply] using hz.2
    have hm := (hW k).2.2.2.2.1.subset ⟨hzB, subset_closure hz.1⟩
    exact hm.trans (ha k).symm
  let N (k : Fin n) := Classical.choice
    (repair (a k) (b k) (hab k) ((ha k).trans (hb k).symm) (W k)
      (hW k).1 ((ha k).symm ▸ (hW k).2.1) (af9 k))
  refine ⟨{
    size := n
    window := W
    motion := fun k => (N k).motion
    small := fun k => (N k).small
    disjoint := fun k l hkl => (hdis hkl).mono subset_closure subset_closure
    continuous := fun k => (N k).continuous
    b6b := fun k => (N k).b6b
    zero := fun k => (N k).zero
    afd := fun k => (N k).afd
    region := fun k => (N k).region
    mark := fun k => (N k).mark
    outside := fun k => (N k).outside
    compact := fun k => (N k).compact
    dhj := fun k => (N k).dhj
    eie := fun k => (N k).eie
    cover := ?_
    crossings := fun k => (N k).crossings }⟩
  intro z hz
  have hzB : z ∈ (fun z : P2 × P2 =>
      step.projection (step.inclusion (D.initial.map z.1))) '' D.bnM := by
    simpa only [aLz.projected, aLz.endpoint,
      ← D.dYI, Function.comp_apply] using hz
  obtain ⟨k, hk⟩ := q.surjective ⟨z, hzB⟩
  have hq : (q k : s.Carrier) = z := congrArg Subtype.val hk
  exact mem_iUnion.mpr ⟨k, ((ha k).trans hq) ▸ (N k).center⟩
end Geometry.aaU
end
section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
theorem mJa
    {X ι B : Type*} [Qb X] [T2Space X]
    [Qb B] [CompactSpace B] [PreconnectedSpace B]
    {e : ι → Qa X V3} {R A Z O : Set X}
    (hR : Qg R) (he : j3 e R)
    {j : V2 → X} (hj : e5 e j Disk) (hji : InjOn j Disk)
    (hjR : MapsTo j Disk R) (brJ : ∀ x ∈ Disk, j x ∈ frontier R ↔ x ∈ Rim)
    (hO : IsOpen O) (hjO : j '' Disk ⊆ O)
    (p : B × J → X) (hp : Qf p) (hpR : ∀ z, p z ∈ R)
    (hp0 : ∀ b, p (b, ⟨0, by norm_num⟩) ∈ j '' Disk)
    (hpzero : ∀ z, p z ∈ j '' Disk ↔ (z.2 : ℝ) = 0)
    {Q : Set Disk} (hQ : Qg Q) (hZ : IsClosed Z)
    (hQZ : ∀ q ∈ Q, j q ∉ Z) (hcover : A ⊆ (j '' Disk) ∪ range p ∪ Z) :
    ∃ (P : uY e R j) (δ : ℝ) (positive : Bool),
      MapsTo P.map (Disk ×ˢ I) O ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ (q : Disk), q ∈ Q → ∀ t : I,
        (if positive then (t : ℝ) ∈ Ico (-δ) 0 else (t : ℝ) ∈ Ioc 0 δ) →
        P.map ((q : V2), (t : ℝ)) ∉ A := by
  let : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hje : IsEmbedding (fun x : Disk ↦ j x) :=
    (hj.continuousOn.domRestrict.isClosedEmbedding
      (fun x y hxy ↦ Subtype.ext (hji x.property y.property hxy))).isEmbedding
  obtain ⟨P, hPO, hopen⟩ := f7m hR he hj hje hjR
    (fun x ↦ brJ x x.property) hO hjO
  let f : Disk × I → R := fun z ↦ ⟨P.map ((z.1 : V2), (z.2 : ℝ)),
    P.inside ⟨z.1.property, z.2.property⟩⟩
  have hfc : Qf f :=
    (P.polyhedral.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      (fun z ↦ ⟨z.1.property, z.2.property⟩)).subtype_mk _
  have hfi : Function.Injective f := by
    intro z w hzw
    have h := P.injective ⟨z.1.property, z.2.property⟩ ⟨w.1.property, w.2.property⟩
      (congrArg Subtype.val hzw)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  let C := hfc.isClosedEmbedding hfi |>.isEmbedding.toHomeomorph
  let O' := (Subtype.val : R → X) ⁻¹' (P.map '' (Disk ×ˢ Ioo (-1 : ℝ) 1))
  have hO' : IsOpen O' := (hopen 1 (by norm_num) le_rfl).1
  have hOK : O' ⊆ range f := by
    rintro z ⟨⟨q, t⟩, ⟨hq, ht⟩, heq⟩
    exact ⟨(⟨q, hq⟩, ⟨t, ht.1.le, ht.2.le⟩), Subtype.ext heq⟩
  let S := (Subtype.val : R → X) ⁻¹' (j '' Disk)
  have hzero (z : Disk × I) : (C z : R) ∈ S ↔ (z.2 : ℝ) = 0 := by
    change P.map ((z.1 : V2), (z.2 : ℝ)) ∈ j '' Disk ↔ (z.2 : ℝ) = 0
    constructor
    · rintro ⟨q, hq, hqz⟩
      have hh := P.injective ⟨hq, by norm_num⟩ ⟨z.1.property, z.2.property⟩
        ((P.central q hq).trans hqz)
      exact (congrArg Prod.snd hh).symm
    · intro ht
      rw [ht, P.central _ z.1.property]
      exact mem_image_of_mem j z.1.property
  let pr : B × J → R := fun z ↦ ⟨p z, hpR z⟩
  have hpr : Qf pr := hp.subtype_mk _
  have hpr0 (b : B) : pr (b, ⟨0, by norm_num⟩) ∈ O' := by
    obtain ⟨q, hq, hqp⟩ := hp0 b
    exact ⟨(q, 0), ⟨hq, by norm_num⟩, (P.central q hq).trans hqp⟩
  have acwq (z : B × J) : pr z ∈ S ↔ (z.2 : ℝ) = 0 := hpzero z
  have hclosed : IsClosed ((Subtype.val : R → X) ⁻¹' Z) := hZ.preimage continuous_subtype_val
  have acwr (q : Disk) (hq : q ∈ Q) :
      (C (q, ⟨0, by norm_num⟩) : R) ∉ (Subtype.val : R → X) ⁻¹' Z := by
    change P.map ((q : V2), 0) ∉ Z
    rw [P.central q q.property]
    exact hQZ q hq
  have asK : (Subtype.val : R → X) ⁻¹' A ⊆
      S ∪ range pr ∪ (Subtype.val : R → X) ⁻¹' Z := by
    intro x hx
    rcases hcover hx with (hxS | hxp) | hxZ
    · exact Or.inl (Or.inl hxS)
    · obtain ⟨z, hzx⟩ := hxp
      exact Or.inl (Or.inr ⟨z, Subtype.ext hzx⟩)
    · exact Or.inr hxZ
  obtain ⟨δ, positive, hδ, aqE, kO⟩ :=
    rzI C hO' hOK hzero pr hpr hpr0 acwq
      hQ hclosed acwr asK
  exact ⟨P, δ, positive, hPO, hδ, aqE, kO⟩
end PoincareMT.aY.dO.Annuli
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
theorem aaFX
    {X ι E : Type*} [Qb X] [T2Space X]
    [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {R O : Set X}
    (hR : Qg R) (he : j3 e R)
    {d q : Set E} (hd : c8 P2 d q)
    {f : E → X} (hf : e5 e f d) (hfi : InjOn f d)
    (hfR : MapsTo f d R) (kZ : ∀ x ∈ d, f x ∈ frontier R ↔ x ∈ q)
    (hO : IsOpen O) (hfO : f '' d ⊆ O) :
    ∃ (H : Disk ≃ₜ d) (j : V2 → X) (P : uY e R j),
      H.f8 ∧ (∀ x : Disk, j x = f (H x)) ∧
      (∀ x : Disk, (x : V2) ∈ Rim ↔ (H x : E) ∈ q) ∧
      MapsTo P.map (Disk ×ˢ I) O ∧
      (∀ x : Disk, P.map ((x : V2), 0) = f (H x)) ∧
      P.map '' (Disk ×ˢ {(0 : ℝ)}) = f '' d ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        IsOpen ((Subtype.val : R → X) ⁻¹' (P.map '' (Disk ×ˢ Ioo (-ε) ε))) ∧
        IsOpen ((Subtype.val : frontier R → X) ⁻¹' (P.map '' (Rim ×ˢ Ioo (-ε) ε))) := by
  have aSZ : c8 P2 Disk Rim :=
    (arl (ι := Fin 2)).blH
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  obtain ⟨H, hH, aRy⟩ := aSZ.buh hd
  have cVx := hH
  obtain ⟨u, hu, aw6⟩ := cVx
  have azI : MapsTo u Disk d := by
    intro x hx
    rw [← aw6 ⟨x, hx⟩]
    exact (H ⟨x, hx⟩).property
  have hui : InjOn u Disk := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((aw6 ⟨x, hx⟩).trans (hxy.trans (aw6 ⟨y, hy⟩).symm))))
  have hju : e5 e (f ∘ u) Disk := by
    obtain ⟨K, hK, hKs, hKf⟩ := hu
    rw [← hKs]
    exact hf.afH K hK ⟨K, hK, rfl, hKf⟩
      (fun _ hx ↦ azI (hKs.subset hx))
  have hji : InjOn (f ∘ u) Disk := hfi.comp hui azI
  let : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hje : Topology.IsEmbedding (fun x : Disk ↦ (f ∘ u) x) :=
    (hju.continuousOn.domRestrict.isClosedEmbedding
      (fun x y hxy ↦ Subtype.ext (hji x.property y.property hxy))).isEmbedding
  have a3J (x : Disk) : (f ∘ u) x ∈ frontier R ↔ (x : V2) ∈ Rim := by
    rw [Function.comp_apply, kZ _ (azI x.property), ← aw6 x]
    exact (aRy x).symm
  obtain ⟨P, hPO, hopen⟩ := f7m hR he hju hje
    (fun x hx ↦ hfR (azI hx)) a3J hO
    (image_subset_iff.mpr (fun x hx ↦ hfO ⟨u x, azI hx, rfl⟩))
  have aOM (x : Disk) : (f ∘ u) x = f (H x) := congrArg f (aw6 x).symm
  have dkb (x : Disk) : P.map ((x : V2), 0) = f (H x) :=
    (P.central x x.property).trans (aOM x)
  refine ⟨H, f ∘ u, P, hH, aOM, aRy, hPO, dkb, ?_, hopen⟩
  apply Subset.antisymm
  · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    have ht0 : t = 0 := ht
    subst t
    rw [dkb ⟨x, hx⟩]
    exact ⟨H ⟨x, hx⟩, (H ⟨x, hx⟩).property, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy⟩ := H.surjective ⟨x, hx⟩
    exact ⟨((y : V2), 0), ⟨y.property, rfl⟩,
      (dkb y).trans (congrArg (fun z : d ↦ f z) hy)⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
theorem acp0
    {X : Type*} [Qb X] {A₁ : Set P2} {L d δ : ℝ}
    (hd : 0 < d) (oT : 4 * d < L) (hδ : 0 < δ) (hδd : δ < d)
    (B₁ : azb L d A₁) (f₁ : P2 → X)
    (hf : ContinuousOn f₁ (closure B₁.outer.inside))
    (hfi : InjOn f₁ (closure B₁.outer.inside))
    (τ : C3 → X) {A B Cup S : Set X}
    (hA : MapsTo f₁ (closure B₁.outer.inside) A)
    (hB : ∀ z ∈ _root_.dO.aeU L d, τ z ∈ B ↔ z.1.2 = -z.1.1)
    (hcap : Cup ∩ A = f₁ '' closure B₁.inner.inside)
    (hCS : Cup ⊆ S) (neM : S ⊆ Cup ∪ B)
    (p8 : ∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d)
      (p : m9 L d), (p : P2) = aen L (by linarith) ((s : Qd (4 * L)), u) →
        f₁ (B₁.chart p) = τ ((u, u), s)) :
    ∃ p : Qd (4 * L) × I01 → X,
      Qf p ∧
      (∀ z, p z ∈ S ↔ (z.2 : ℝ) = 0) ∧
      (range (fun z : Qd (4 * L) ↦ p (z, 0))) = f₁ '' B₁.inner.boundary ℝ ∧
      (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (t : I01),
        p ((s : Qd (4 * L)), t) = τ ((d - δ * t, d - δ * t), s)) ∧
      range p ⊆ f₁ '' A₁ := by
  classical
  have hL : 0 < L := by linarith
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  have ahb (t : I01) : d - δ * (t : ℝ) ∈ Icc (-d) d := by
    constructor <;> nlinarith [t.property.1, t.property.2]
  obtain ⟨E, hE⟩ := cEp hL hd.le oT
  let q (z : Qd (4 * L) × I01) : m9 L d :=
    E (z.1, ⟨d - δ * z.2, ahb z.2⟩)
  have hq : Qf q := E.continuous.comp (continuous_fst.prodMk
    ((continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_snd))).subtype_mk _))
  have hqd (z : Qd (4 * L) × I01) : depth L (q z : P2) = d - δ * z.2 := by
    rw [show (q z : P2) = aen L hL (z.1, d - δ * z.2) from hE _]
    exact bpu hL
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr (ahb z.2)) (by norm_num)) oT) _
  have hsub : A₁ ⊆ closure B₁.outer.inside := B₁.carrier.subset.trans sdiff_subset
  let p (z : Qd (4 * L) × I01) := f₁ (B₁.chart (q z))
  have hp : Qf p := hf.comp_continuous
    (continuous_subtype_val.comp (B₁.chart.continuous.comp hq))
    (fun z ↦ hsub (B₁.chart (q z)).property)
  have hpv (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) (t : I01) :
      p ((s : Qd (4 * L)), t) = τ ((d - δ * t, d - δ * t), s) :=
    p8 s hs ⟨d - δ * t, ahb t⟩ (q ((s : Qd (4 * L)), t)) (hE _)
  have hrep (z : Qd (4 * L)) :
      ∃ s ∈ Icc 0 (4 * L), (s : Qd (4 * L)) = z :=
    ⟨AddCircle.equivIco (4 * L) 0 z,
      ⟨(AddCircle.equivIco (4 * L) 0 z).property.1,
        by simpa only [zero_add] using (AddCircle.equivIco (4 * L) 0 z).property.2.le⟩,
      AddCircle.coe_equivIco⟩
  have b0E (z : Qd (4 * L) × I01) : p z ∈ A := hA (hsub (B₁.chart (q z)).property)
  have hpB (z : Qd (4 * L) × I01) : p z ∉ B := by
    obtain ⟨s, hs, hz⟩ := hrep z.1
    obtain ⟨w, t⟩ := z
    dsimp at hz ⊢
    subst w
    rw [hpv s hs t, hB _ ⟨⟨ahb t, ahb t⟩, hs⟩]
    have hv : 0 < d - δ * (t : ℝ) := by nlinarith [t.property.2]
    linarith
  have hpS (z : Qd (4 * L) × I01) : p z ∈ S ↔ (z.2 : ℝ) = 0 := by
    constructor
    · intro hz
      have neN := (neM hz).resolve_right (hpB z)
      obtain ⟨x, hx, hxeq⟩ := hcap.subset ⟨neN, b0E z⟩
      have atQ := B₁.nested.trans subset_closure hx
      have acqf := hfi atQ (hsub (B₁.chart (q z)).property) hxeq
      have hin : (B₁.chart (q z) : P2) ∈ closure B₁.inner.inside := acqf ▸ hx
      have ciq : (B₁.chart (q z) : P2) ∈ B₁.inner.boundary ℝ := by
        rw [← B₁.inner.aDc B₁.aGu B₁.aGv, frontier,
          (B₁.inner.aP6 B₁.aGu B₁.aGv).interior_eq]
        exact ⟨hin, (B₁.carrier.subset (B₁.chart (q z)).property).2⟩
      have hdpt := (B₁.beE (q z)).mp ciq
      rw [hqd] at hdpt
      exact (mul_eq_zero.mp (by linarith : δ * (z.2 : ℝ) = 0)).resolve_left hδ.ne'
    · intro hz
      apply hCS
      apply (hcap.symm.subset ?_).1
      refine ⟨B₁.chart (q z), ?_, rfl⟩
      apply (B₁.inner.aK1 B₁.aGu B₁.aGv).1
      apply (B₁.beE _).mpr
      rw [hqd, hz, mul_zero, sub_zero]
  refine ⟨p, hp, hpS, ?_, hpv, ?_⟩
  · ext y
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨B₁.chart (q (z, 0)), (B₁.beE _).mpr ?_, rfl⟩
      simpa using hqd (z, 0)
    · rintro ⟨x, hx, rfl⟩
      have hxA := (b3v B₁).2 hx
      let v := B₁.chart.symm ⟨x, hxA⟩
      have hcv : (B₁.chart v : P2) = x := congrArg Subtype.val (B₁.chart.apply_symm_apply _)
      have hdv := (B₁.beE v).mp (hcv.symm ▸ hx)
      obtain ⟨s, hs, hv⟩ := a4R hd oT v
      have heq : q ((s : Qd (4 * L)), 0) = v := by
        apply Subtype.ext
        rw [show (q ((s : AddCircle (4 * L)), 0) : P2) =
          aen L hL ((s : AddCircle (4 * L)), d - δ * (0 : I01)) from hE _]
        simpa [hdv] using hv.symm
      exact ⟨(s : AddCircle (4 * L)), by change f₁ (B₁.chart (q (_, 0))) = f₁ x; rw [heq, hcv]⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨B₁.chart (q z), (B₁.chart (q z)).property, rfl⟩
end PoincareMT.aY.dO.Annuli.aH2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Poincare.Topology.Orientation.ProjectivePlane
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => (P2 × ℝ)
theorem ackP
    {X : Type} {ι : Type*} [Qb X] [T2Space X] [LocallyCompactSpace X]
    (O : aqA X)
    (e : ι → Qa X V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ P2) (hK : K.faces.Finite)
    (f : P2 → X) (hf : e5 e f K.space)
    (hi : IsEmbedding (fun z : K.space => f z))
    (hne : (interior K.space).Nonempty) (R : Set X)
    (kZ : ∀ z ∈ K.space, f z ∈ frontier R ↔ z ∈ frontier K.space) :
    ∃ E : (f '' K.space \ frontier R : Set X) → Qa X C3,
      (∀ x : (f '' K.space \ frontier R : Set X), (x : X) ∈ (E x).source) ∧
      (∀ i y, y ∈ (E i).source → (y ∈ f '' K.space \ frontier R ↔ (E i y).2 = 0)) ∧
      ∀ i k (x : (f '' K.space \ frontier R : Set X)),
        (x : X) ∈ (E i).source ∩ (E k).source →
          ∃ V : Set X, IsOpen V ∧ (x : X) ∈ V ∧
            EqOn (fun y => SignType.sign (E i y).2) (fun y => SignType.sign (E k y).2) V := by
  let L : V2 ≃L[ℝ] P2 := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let a := L.symm.toContinuousAffineEquiv
  let hA := K.wY a.toContinuousAffineMap
  let K' := hA.afc a.injective.injOn
  have hK' : K'.faces.Finite := hA.apx _ hK
  have hKs : K'.space = a '' K.space := hA.akX _
  have hmap : MapsTo L K'.space K.space := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hKs ▸ hz
    simpa only [a, ContinuousLinearEquiv.coe_toContinuousAffineEquiv,
      L.apply_symm_apply] using hx
  have hf' : e5 e (f ∘ L) K'.space :=
    hf.afH K' hK'
      ⟨K', hK', rfl, K'.wY L.toContinuousAffineEquiv.toContinuousAffineMap⟩ hmap
  let J : K'.space ≃ₜ K.space :=
    (Homeomorph.setCongr hKs).trans (a.toHomeomorph.image K.space).symm
  have hi' : IsEmbedding (fun z : K'.space => (f ∘ L) z) := hi.comp J.isEmbedding
  have hne' : (interior K'.space).Nonempty := by
    rw [hKs]
    change (interior (a.toHomeomorph '' K.space)).Nonempty
    rw [← a.toHomeomorph.image_interior K.space]
    exact hne.image a
  have cW : frontier K'.space = L ⁻¹' frontier K.space := by
    rw [hKs]
    change frontier (a.toHomeomorph '' K.space) = _
    rw [← a.toHomeomorph.image_frontier K.space]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      change L (L.symm x) ∈ frontier K.space
      simpa only [L.apply_symm_apply] using hx
    · intro hz
      exact ⟨L z, hz, L.symm_apply_apply z⟩
  have a3J : ∀ z ∈ K'.space,
      (f ∘ L) z ∈ frontier R ↔ z ∈ frontier K'.space := by
    intro z hz
    rw [cW]
    exact kZ (L z) (hmap hz)
  have himage : (f ∘ L) '' K'.space = f '' K.space := by
    rw [hKs, image_image]
    apply image_congr
    intro z _
    change f (L (L.symm z)) = f z
    rw [L.apply_symm_apply]
  have h := ackK
    O e hcover he K' hK' (f ∘ L) hf' hi' hne' R a3J
  rw [himage] at h
  exact h
end PoincareMT.aY.dO.Annuli.aqN
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
open Poincare.Topology.Orientation.ProjectivePlane
namespace PoincareMT.aY.dO.Annuli.bw8
local notation "V3" => (Fin 3 → ℝ)
theorem acnr
    {X ι : Type} [Qb X] [T2Space X] [LocallyCompactSpace X]
    {e : ι → Qa X V3} {R S : Set X}
    (he : j3 e R) (hR : Qg R) (hS : S ⊆ frontier R) (x : S)
    (xO : connectedComponentIn (frontier R) (x : X) = S)
    (O : aqA X) {p : ℝ} (hp : 0 < p)
    (T : (Qd p × Qd p) ≃ₜ S) :
    ∃ (s : Finset R) (phi : X → (s → ℝ × V3))
      (J : SimplicialComplex ℝ (s → ℝ × V3)) (g : (s → ℝ × V3) → X)
      (H : J.space ≃ₜ S),
      Qf phi ∧
      (∀ i, k7 (phi ∘ (e i).symm) (e i).target) ∧
      J.faces.Finite ∧ IsConnected J.space ∧ J.aiu = 0 ∧
      (∀ t ∈ J.faces, ∃ u ∈ J.faces, u.card = 3 ∧ t ⊆ u) ∧
      (∀ t ∈ J.faces, t.card = 2 →
        {u : Finset (s → ℝ × V3) | u ∈ J.faces ∧ u.card = 3 ∧ t ⊆ u}.ncard = 2) ∧
      (∀ p ∈ J.vertices, IsConnected (J.link p).space) ∧
      e5 e g J.space ∧
      (∀ z : J.space, (H z : X) = g z) ∧
      ∀ z ∈ J.space, phi (g z) = z := by
  classical
  obtain ⟨s, phi, J, g, H, number, sign, jw, aDI, hJ, hconn,
    hpure, k9, abz, hg, hH, yQ, hsign⟩ :=
    he.acns hR hS x xO O
  obtain ⟨hnt, f, hf⟩ := acnt hp
    (H.trans T.symm) (H.symm x)
  let : Nontrivial (Qh J.space (H.symm x)) := hnt
  have hzero := nee
    J hJ hpure hconn (by intro z hz; convert! abz z hz) k9 number sign
      (by intro t u htu a hat hau; convert! hsign t u htu a hat hau) (H.symm x) f hf
  refine ⟨s, phi, J, g, H, jw, aDI, hJ, hconn, hzero, ?_, k9, ?_,
    hg, (fun z => (hH z).symm), yQ⟩
  · intro t ht
    obtain ⟨u, hu, htu, huc⟩ := hpure t ht
    exact ⟨u, hu, huc, htu⟩
  · intro z hz
    simpa only [J.aYo] using abz z hz
end PoincareMT.aY.dO.Annuli.bw8
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem ko9
    (hR : Qg R) (he : j3 e R)
    (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z)) (hDR : MapsTo j D R)
    (kZ : ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q)
    (F : E → X) (hF : e5 e F (Q ×ˢ I))
    (hFi : InjOn F (Q ×ˢ I)) (cW : MapsTo F (Q ×ˢ I) (frontier R))
    (hcenter : ∀ z ∈ Q, F (z, 0) = j z)
    (duP : IsOpen ((Subtype.val : frontier R → X) ⁻¹'
      (F '' (Q ×ˢ Ioo (-1 : ℝ) 1))))
    {U : Set X} (hU : IsOpen U) (hDU : j '' D ⊆ U) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ ∃ P : uY e R j,
      MapsTo P.map (D ×ˢ I) U ∧
      (∀ z ∈ Q, ∀ t ∈ I, P.map (z, t) = F (z, a * t)) ∧
      ∀ v : ℝ, 0 < v → v ≤ 1 →
        IsOpen ((Subtype.val : R → X) ⁻¹' (P.map '' (D ×ˢ Ioo (-v) v))) ∧
        IsOpen ((Subtype.val : frontier R → X) ⁻¹' (P.map '' (Q ×ˢ Ioo (-v) v))) := by
  obtain ⟨P, hPU, hPo⟩ := f7m hR he hj hemb hDR kZ hU hDU
  obtain ⟨a, ha, a8q, P', hsub, ayS, hopen⟩ :=
    P.rei he (fun v hv cbM => (hPo v hv cbM).1)
      F hF hFi cW hcenter duP
  refine ⟨a, ha, a8q, P', ?_, ayS, ?_⟩
  · intro z hz
    obtain ⟨w, hw, hwz⟩ := hsub ⟨z, hz, rfl⟩
    rw [← hwz]
    exact hPU hw
  · intro v hv cbM
    have ho := hopen v hv cbM
    exact ⟨ho, P'.f5G he.closed cbM ho⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry AbstractSimplicialComplex
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "X0" => lY (Fin 0) (Fin 3) afV
open Classical in
theorem j3.acF4
    {ι : Type*} (e : ι → Qa X0 V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {N : Set X0} (he : j3 e N) (hN : Qg N)
    (x : X0) (hx : x ∈ frontier N)
    (hnt : Nontrivial (Qh (_root_.connectedComponentIn (frontier N) x)
      ⟨x, mem_connectedComponentIn hx⟩))
    (hinj : Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(_root_.connectedComponentIn (frontier N) x, X0)) ⟨x, mem_connectedComponentIn hx⟩)) :
    ∃ (s : Finset N) (phi : X0 → (s → ℝ × V3))
      (J : SimplicialComplex ℝ (s → ℝ × V3)) (g : (s → ℝ × V3) → X0)
      (H : J.space ≃ₜ _root_.connectedComponentIn (frontier N) x),
      Qf phi ∧
      (∀ i, k7 (phi ∘ (e i).symm) (e i).target) ∧
      J.faces.Finite ∧ (∀ t ∈ J.faces, t.card ≤ 3) ∧
      e5 e g J.space ∧
      (∀ z : J.space, (H z : X0) = g z) ∧
      (∀ z ∈ J.space, phi (g z) = z) ∧ J.aiu = 0 := by
  obtain ⟨s, phi, J, g, H, jw, aDI, hJ, hconn, hpure, k9, abz,
    abw, hH, yQ, number, sign, hcancel⟩ :=
    he.rER e hcover lV hN x hx
  let b : _root_.connectedComponentIn (frontier N) x := ⟨x, mem_connectedComponentIn hx⟩
  obtain ⟨_, _, ejO, hinj'⟩ :=
    rEQ g H hH b hnt hinj
  let : Nontrivial (Qh J.space (H.symm b)) := ejO
  let f := (nij
    (fy3 g H hH (H.symm b))).comp
      (FundamentalGroup.map (fy3 g H hH) (H.symm b))
  have hf : Function.Injective f :=
    (rES _).comp hinj'
  have hzero := nee
    J hJ hpure hconn (by intro v hv; convert! abz v hv) k9 number sign
      (by intro t u htu a hat hau; convert! hcancel t u htu a hat hau) (H.symm b) f hf
  refine ⟨s, phi, J, g, H, jw, aDI, hJ, ?_, abw, hH, yQ, hzero⟩
  intro t ht
  obtain ⟨u, _, htu, hu⟩ := hpure t ht
  exact (Finset.card_le_card htu).trans_eq hu
end PoincareMT.aY
end
