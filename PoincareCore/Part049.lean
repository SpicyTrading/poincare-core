/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import PoincareCore.Part043
import PoincareCore.Part044
import PoincareCore.Part045
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => HasCompactSupport
local notation:max "Qd" => MeasurableSpace
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => OpenPartialHomeomorph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.d9
private theorem aduk
    {X : Type*} [Qb X] {C S V W : Set X}
    (hC : IsPreconnected C) (hT : IsOpen (C \ S)) (hV : IsOpen V)
    (hSV : S ⊆ V) (hVW : V \ S ⊆ W) (hWT : W ⊆ C \ S)
    (hW : IsPreconnected W) : IsPreconnected (C \ S) := by
  have ayH {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
      (hdis : Disjoint A B) (hcover : C \ S ⊆ A ∪ B)
      (hAT : A ⊆ C \ S) (hBT : B ⊆ C \ S)
      (bz7 : A.Nonempty) (bu2 : B.Nonempty) (hWA : W ⊆ A) : False := by
    have hVB : Disjoint V B := by
      apply Set.disjoint_left.mpr
      intro x hxV hxB
      exact Set.disjoint_left.mp hdis (hWA (hVW ⟨hxV, (hBT hxB).2⟩)) hxB
    have aKY : Disjoint (A ∪ V) B := disjoint_union_left.mpr ⟨hdis, hVB⟩
    have asK : C ⊆ (A ∪ V) ∪ B := by
      intro x hxC
      by_cases hxS : x ∈ S
      · exact Or.inl (Or.inr (hSV hxS))
      rcases hcover ⟨hxC, hxS⟩ with hxA | hxB
      · exact Or.inl (Or.inl hxA)
      · exact Or.inr hxB
    rcases hC.subset_or_subset (hA.union hV) hB aKY asK with hleft | hright
    · obtain ⟨x, hxB⟩ := bu2
      exact Set.disjoint_left.mp aKY (hleft (hBT hxB).1) hxB
    · obtain ⟨x, hxA⟩ := bz7
      exact Set.disjoint_left.mp hdis hxA (hright (hAT hxA).1)
  intro A B hA hB hcover bz7 bu2
  by_contra hnone
  have hAo : IsOpen ((C \ S) ∩ A) := hT.inter hA
  have hBo : IsOpen ((C \ S) ∩ B) := hT.inter hB
  have hdis : Disjoint ((C \ S) ∩ A) ((C \ S) ∩ B) := by
    apply Set.disjoint_left.mpr
    intro x hxA hxB
    exact hnone ⟨x, hxA.1, hxA.2, hxB.2⟩
  have asK : C \ S ⊆ ((C \ S) ∩ A) ∪ ((C \ S) ∩ B) := by
    intro x hx
    exact (hcover hx).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)
  rcases hW.subset_or_subset hAo hBo hdis (hWT.trans asK) with hleft | hright
  · exact ayH hAo hBo hdis asK inter_subset_left inter_subset_left bz7 bu2 hleft
  · exact ayH hBo hAo hdis.symm
      (fun x hx => (asK hx).symm) inter_subset_left inter_subset_left bu2 bz7 hright
variable {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [Qd M] [BorelSpace M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M} (N : d9 g)
theorem fnR (hN : N.IsSeparating)
    {U : Set M} (hU : IsPreconnected U)
    (xO : U ⊆ connectedComponent N.center)
    (kO : Disjoint U N.lK) :
    ¬ ((U ∩ N.region (-N.epsilon⁻¹) 0).Nonempty ∧
      (U ∩ N.region 0 N.epsilon⁻¹).Nonempty) := by
  rintro ⟨adul, adum⟩
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (Qa ℝ (Fin 3)) M
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  have hneg : IsConnected (N.region (-N.epsilon⁻¹) 0) := by
    rw [← N.gDr]
    exact Poincare.Topology.gxY (inv_pos.mpr N.epsilon_pos)
      N.coordinate
  have hpos : IsConnected (N.region 0 N.epsilon⁻¹) := by
    rw [← N.gDs]
    exact Poincare.Topology.gxZ (inv_pos.mpr N.epsilon_pos)
      N.coordinate
  let W := (U ∪ N.region (-N.epsilon⁻¹) 0) ∪ N.region 0 N.epsilon⁻¹
  have hW : IsPreconnected W := by
    apply (hU.union' adul hneg.isPreconnected).union' ?_ hpos.isPreconnected
    obtain ⟨x, hxU, hxpos⟩ := adum
    exact ⟨x, Or.inl hxU, hxpos⟩
  have hWT : W ⊆ connectedComponent N.center \ N.lK := by
    intro x hx
    rcases hx with (hxU | hxneg) | hxpos
    · exact ⟨xO hxU, fun hxS => Set.disjoint_left.mp kO hxU hxS⟩
    · exact ⟨N.bhJ hxneg.1,
        fun hxS => Set.disjoint_left.mp
          (N.ca3 (-N.epsilon⁻¹) 0 (Or.inl le_rfl)) hxS hxneg⟩
    · exact ⟨N.bhJ hxpos.1,
        fun hxS => Set.disjoint_left.mp
          (N.ca3 0 N.epsilon⁻¹ (Or.inr le_rfl)) hxS hxpos⟩
  have hVW : N.carrier \ N.lK ⊆ W := by
    intro x hx
    rcases N.c01 hx.1 with
      (hxneg | hxS) | hxpos
    · exact Or.inl (Or.inr hxneg)
    · exact False.elim (hx.2 hxS)
    · exact Or.inr hxpos
  apply hN.2
  refine ⟨hN.1, ?_⟩
  exact aduk isPreconnected_connectedComponent
    (isOpen_connectedComponent.sdiff N.cl2) N.rO
    N.abQ hVW hWT hW
end PoincareMT.d9
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff
namespace PoincareMT
theorem bev.pathConnectedSpace (p : akp) :
    PathConnectedSpace (bev p) := by
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective p
  have he : {q : vG | Quotient.mk' q ≠ Quotient.mk' a} = {a, -a}ᶜ := by
    ext q
    simp only [mem_ofPred_eq, mem_compl_iff, mem_insert_iff, mem_singleton_iff]
    exact not_congr Quotient.eq
  change PathConnectedSpace {q : vG | Quotient.mk' q ≠ Quotient.mk' a}
  rw [he]
  obtain ⟨e⟩ := Poincare.Topology.ns6
    (n := 2) a
  have hrank : 1 < Module.rank ℝ (Qa ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  let : PathConnectedSpace ({0}ᶜ : Set (Qa ℝ (Fin 3))) :=
    isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_compl_singleton_of_one_lt_rank hrank 0)
  exact e.symm.surjective.pathConnectedSpace e.symm.continuous
private def rWd {A : Type*} (x y : A) (hxy : x ≠ y)
    (hpair : ∀ z : A, z = x ∨ z = y) (k : ZMod 0) :
    Equiv.Perm A →* DihedralGroup 0 := by
  classical
  have hfix (σ : Equiv.Perm A) (hσ : σ x = x) : σ y = y := by
    apply (hpair (σ y)).resolve_left
    intro hy
    exact hxy (σ.injective (hσ.trans hy.symm))
  have hswap (σ : Equiv.Perm A) (hσ : σ x ≠ x) : σ x = y ∧ σ y = x := by
    have hx := (hpair (σ x)).resolve_left hσ
    refine ⟨hx, (hpair (σ y)).resolve_right ?_⟩
    intro hy
    exact hxy (σ.injective (hx.trans hy.symm))
  refine {
    toFun := fun σ => if σ x = x then 1 else DihedralGroup.sr k
    map_one' := by simp
    map_mul' := ?_ }
  intro σ τ
  by_cases hσ : σ x = x
  · by_cases hτ : τ x = x
    · have hστ : (σ * τ) x = x := by rw [Equiv.Perm.mul_apply, hτ, hσ]
      simp only [if_pos hστ, if_pos hσ, if_pos hτ, one_mul]
    · have hστ : (σ * τ) x ≠ x := by
        rw [Equiv.Perm.mul_apply, (hswap τ hτ).1, hfix σ hσ]
        exact hxy.symm
      simp only [if_neg hστ, if_pos hσ, if_neg hτ, one_mul]
  · by_cases hτ : τ x = x
    · have hστ : (σ * τ) x ≠ x := by rwa [Equiv.Perm.mul_apply, hτ]
      simp only [if_neg hστ, if_neg hσ, if_pos hτ, mul_one]
    · have hστ : (σ * τ) x = x := by
        rw [Equiv.Perm.mul_apply, (hswap τ hτ).1, (hswap σ hσ).2]
      simp only [if_pos hστ, if_neg hσ, if_neg hτ,
        DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.r_zero]
namespace ata
variable {Q : Type*} [Qb Q]
  [Qe (Qa ℝ (Fin 3)) Q]
  {p : akp} {U : Set Q}
theorem rWe
    (S : ata Q p U) (b : U) (k : ZMod 0) :
    ∃ f : FundamentalGroup U b →* DihedralGroup 0, DihedralGroup.sr k ∈ f.range := by
  classical
  let : PathConnectedSpace (bev p) :=
    bev.pathConnectedSpace p
  obtain ⟨a, rfl⟩ := S.e6i b
  let cov := S.i6B
  let x : S.a0h ⁻¹' {S.a0h a} := ⟨a, rfl⟩
  have hy : S.a0h (bev.antipode a) =
      S.a0h a := (S.i7v _ _).mpr (Or.inr rfl)
  let y : S.a0h ⁻¹' {S.a0h a} :=
    ⟨bev.antipode a, hy⟩
  have hxy : x ≠ y := by
    intro h
    exact bev.adrN a (congrArg Subtype.val h)
  have hpair (z : S.a0h ⁻¹' {S.a0h a}) : z = x ∨ z = y := by
    rcases (S.i7v z.val a).mp z.property with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  let φ := rWd x y hxy hpair k
  let Γ : Path.Homotopic.Quotient a (bev.antipode a) :=
    .mk (PathConnectedSpace.somePath _ _)
  let γ : FundamentalGroup U (S.a0h a) :=
    (Γ.map ⟨S.a0h, cov.continuous⟩).cast rfl hy.symm
  have hγ : cov.monodromy γ x = y := by
    apply cov.monodromy_eq_of_map_eq Γ
    simp [γ, x, y]
  refine ⟨φ.comp (cov.monodromyPerm (S.a0h a)), ⟨γ, ?_⟩⟩
  simp [MonoidHom.comp_apply, φ, rWd,
    IsCoveringMap.coe_monodromyPerm, hγ, hxy.symm]
end ata
end PoincareMT
end
end
section
open Poincare.Manifold.kG.Plane
open Set
namespace PoincareMT.M25.abJ
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {m : ℕ} {r : Polygon E m}
theorem amq.opposite_local_rays_regions (hr : amq r)
    (hdim : Module.finrank ℝ E = 2) (q a b : E) (ε : ℝ) (W A B : Set E)
    (hq : q ∈ r.boundary ℝ) (_hε : 0 < ε) (hW : IsOpen W) (hqW : q ∈ W)
    (hA : IsPreconnected A) (hB : IsPreconnected B) (hlocal : A ∪ B = W \ r.boundary ℝ)
    (hqa : ∀ t ∈ Ioo 0 ε, AffineMap.lineMap q a t ∈ A)
    (hqb : ∀ t ∈ Ioo 0 ε, AffineMap.lineMap q b t ∈ B) :
    ((∀ t ∈ Ioo 0 ε, AffineMap.lineMap q a t ∈ awZ r) ∧
      (∀ t ∈ Ioo 0 ε, AffineMap.lineMap q b t ∈ aHy r)) ∨
    ((∀ t ∈ Ioo 0 ε, AffineMap.lineMap q a t ∈ aHy r) ∧
      (∀ t ∈ Ioo 0 ε, AffineMap.lineMap q b t ∈ awZ r)) := by
  obtain ⟨hI, hO, _, _, hdis, hcover, _, _, hIf, hOf⟩ := hr.cK2 hdim
  have hqOf : q ∈ frontier (aHy r) := hOf.symm ▸ hq
  obtain ⟨y, hyW, hyO⟩ := mem_closure_iff.mp (frontier_subset_closure hqOf) W hW hqW
  have nsz : y ∈ A ∪ B :=
    hlocal.symm ▸ (show y ∈ W \ r.boundary ℝ from ⟨hyW, hyO.1⟩)
  rcases nsz with hyA | hyB
  · obtain ⟨hBI, hAO⟩ := iIo hI hO hdis hcover
      hW hqW (hIf.symm ▸ hq) hB hA ((union_comm B A).trans hlocal) ⟨y, hyA, hyO⟩
    exact Or.inr ⟨fun t ht => hAO (hqa t ht), fun t ht => hBI (hqb t ht)⟩
  · obtain ⟨hAI, hBO⟩ := iIo hI hO hdis hcover
      hW hqW (hIf.symm ▸ hq) hA hB hlocal ⟨y, hyB, hyO⟩
    exact Or.inl ⟨fun t ht => hAI (hqa t ht), fun t ht => hBO (hqb t ht)⟩
end PoincareMT.M25.abJ
end
section
open scoped ContDiff NNReal Manifold
namespace PoincareMT.M25.abJ
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem rVQ (V : ℝ × E → E) (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (bHm V) := contDiff_const.prodMk hV
omit [NormedSpace ℝ E] in
theorem rVR (V : ℝ × E → E) (hs : Qc V) :
    Qc (fun p => bHm V p - (1, (0 : E))) := by
  apply hs.mono
  intro p hp hz
  exact hp (by simp only [bHm, hz, sub_self])
theorem adp6 (V : ℝ × E → E) (hV : ContDiff ℝ ∞ V)
    (hs : Qc V) :
    ∃ K L : ℝ≥0, LipschitzWith K (bHm V) ∧ ∀ p, ‖bHm V p‖ ≤ L := by
  let c : ℝ × E := (1, 0)
  obtain ⟨K, L, hK, hL⟩ := adp7 (fun p => bHm V p - c)
    ((rVQ V hV).sub contDiff_const) (rVR V hs)
  refine ⟨K, L + ‖c‖₊, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro p q
    simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using hK.dist_le_mul p q
  · intro p
    change ‖bHm V p‖ ≤ (L : ℝ) + ‖c‖
    linarith [norm_le_norm_sub_add (bHm V p) c, hL p]
variable [FiniteDimensional ℝ E]
variable (V : ℝ × E → E) {K L : ℝ≥0}
variable (hK : LipschitzWith K (bHm V)) (hL : ∀ p, ‖bHm V p‖ ≤ L)
theorem adp8 (hV : ContDiff ℝ ∞ V) (hs : Qc V) :
    ContDiff ℝ ∞ (fun p : (ℝ × E) × ℝ => bxa (bHm V) hK hL p.1 p.2) :=
  adp9 (bHm V) hK hL
    (rVQ V hV) (1, 0) (rVR V hs)
theorem nsU (hV : ContDiff ℝ ∞ V) (hs : Qc V) :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × E => cjL V hK hL p.1.1 p.1.2 p.2) := by
  have u7 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × E =>
      ((p.1.1, p.2), p.1.2 - p.1.1)) :=
    (contDiff_fst.fst.prodMk contDiff_snd).prodMk (contDiff_fst.snd.sub contDiff_fst.fst)
  simpa only [cjL, Function.comp_def] using
    ((adp8 V hK hL hV hs).comp u7).snd
noncomputable def adqa (hV : ContDiff ℝ ∞ V)
    (hs : Qc V) (s t : ℝ) :
    Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ where
  toEquiv := adqb V hK hL s t
  contMDiff_toFun := by
    change ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x => cjL V hK hL s t x)
    exact ((nsU V hK hL hV hs).comp
      ((contDiff_const (c := (s, t))).prodMk contDiff_id)).contMDiff
  contMDiff_invFun := by
    change ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x => cjL V hK hL t s x)
    exact ((nsU V hK hL hV hs).comp
      ((contDiff_const (c := (t, s))).prodMk contDiff_id)).contMDiff
end PoincareMT.M25.abJ
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [Qd M] [BorelSpace M]
  [T2Space M] [T3Space M]
structure etJ (g : RiemannianMetric 3 M)
    (H : axp g) where
  iG : auu g H.X
  aaX : iG.epsilon = H.epsilon
  ayI : iG.chain.axq ⊆ H.vP
  fhU : ∀ i ∈ iG.chain.shape.active,
    (iG.chain.b9 i).center ∈ H.X
  aCA : H.X ⊆ iG.carrier
  fPF : ∀ N ∈ H.vP, N.IsSeparating
inductive moF (g : RiemannianMetric 3 M)
    (H : axp g)
  | iG (certificate : auu g H.X)
      (ayI : certificate.chain.axq ⊆ H.vP)
      (fhU : ∀ i ∈ certificate.chain.shape.active,
        (certificate.chain.b9 i).center ∈ H.X)
      (aaX : certificate.epsilon = H.epsilon)
      (aCZ_univ : certificate.carrier = Set.univ)
      (fPF : ∀ N ∈ H.vP, N.IsSeparating)
  | fibration (certificate : bW5 g H.X)
      (aCZ_univ : certificate.carrier = Set.univ)
      (aaX : certificate.epsilon = H.epsilon)
      (afCd : ∀ N ∈ H.vP, N.bAz)
def lrq (g : RiemannianMetric 3 M)
    (H : axp g)
    (_hsep : ∀ N ∈ H.vP, N.IsSeparating) : Prop :=
  Nonempty (etJ g H)
def rOF (g : RiemannianMetric 3 M)
    (H : axp g) (_hwhole : H.X = Set.univ) : Prop :=
  Nonempty (moF g H)
structure cIv
    (g : RiemannianMetric 3 M) (H : avV g) where
  region : fhY g H.X
  compatible : l4F g H region
structure aKf where
  l8 : ℝ
  dn2 : 0 < l8
  b2j : l8 ≤ 1 / 200
  a19 : ∀ {M : Type u} [Qb M]
    [Qe (Qa ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [Qd M] [BorelSpace M]
    [T2Space M] [T3Space M],
    ∀ g : RiemannianMetric 3 M,
      ∀ H : axp g, H.epsilon ≤ l8 →
        ∀ hsep, lrq g H hsep
  a20 : ∀ {M : Type u} [Qb M]
    [Qe (Qa ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [Qd M] [BorelSpace M]
    [T2Space M] [T3Space M],
    ∀ g : RiemannianMetric 3 M,
      ∀ H : axp g, H.epsilon ≤ l8 →
        ∀ oL : H.X = Set.univ, rOF g H oL
  a21 : ∀ {M : Type u} [Qb M]
    [Qe (Qa ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [Qd M] [BorelSpace M]
    [T2Space M] [T3Space M],
    ∀ g : RiemannianMetric 3 M,
      ∀ H : avV g, H.epsilon ≤ l8 →
        Nonempty (cIv g H)
  a25 : ∀ {M : Type u} [Qb M]
    [Qe (Qa ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [Qd M] [BorelSpace M]
    [T2Space M] [T3Space M],
    ∀ g : RiemannianMetric 3 M,
      ∀ H : avV g, H.epsilon ≤ l8 → H.jJI →
        Nonempty (fjI g H.epsilon H.aan)
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private abbrev P := E2 × Real
theorem qvM
    {h : S2 -> Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h)
    (e : Qf E2 S2)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (c : Real) (σ : Fin 2 -> Real) (hσ : ∀ i, σ i ≠ 0)
    (zF : ∀ x ∈ e.source, h (e x) = c + ∑ i : Fin 2, σ i * x i ^ 2)
    {x : E2} (hx : x ∈ e.source) :
    mfderiv (𝓡 2) 𝓘(Real, Real) h (e x) = 0 ↔ x = 0 := by
  rw [gN3 hh e he hei hx zF]
  exact Poincare.Analysis.Calculus.Morse.gNY c σ hσ x
theorem zSu
    {f : S2 -> E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (v p : S2)
    (e : Qf E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (σ : Fin 2 -> Real) (hσ : ∀ i, σ i = -1 ∨ σ i = 1)
    (zF : ∀ x ∈ e.source, inner Real (v : E3) (f (e x)) =
      inner Real (v : E3) (f p) + ∑ i : Fin 2, σ i * x i ^ 2)
    (F : Qf P E3) (hFs : F.source ⊆ e.source ×ˢ univ)
    (hFeq : ∀ z ∈ F.source, F z = f (e z.1) + z.2 • (v : E3))
    (adi : range f ∩ F.target = F '' (F.source ∩ {z : P | z.2 = 0}))
    (q : S2) (hq : f q ∈ F.target) :
    mfderiv (𝓡 2) 𝓘(Real, Real) (fun r => inner Real (v : E3) (f r)) q = 0 ↔
      q = p := by
  have zSv : f q ∈ F '' (F.source ∩ {z : P | z.2 = 0}) := by
    rw [← adi]
    exact ⟨⟨q, rfl⟩, hq⟩
  obtain ⟨z, ⟨hz, hzt⟩, hzq⟩ := zSv
  have heq : e z.1 = q := hf.isEmbedding.injective (by
    rw [hFeq z hz, hzt, zero_smul, add_zero] at hzq
    exact hzq)
  have hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞
      (fun r => inner Real (v : E3) (f r)) :=
    (innerSL Real (v : E3)).contMDiff.comp hf.contMDiff
  have dPy (i : Fin 2) : σ i ≠ 0 := by
    rcases hσ i with hi | hi <;> simp [hi]
  rw [← heq, qvM hh e he hei
    (inner Real (v : E3) (f p)) σ dPy zF (hFs hz).1]
  constructor
  · intro hz0
    rw [hz0, hep]
  · intro hp
    exact e.injOn (hFs hz).1 he0 (hp.trans hep.symm)
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.af4.Closing.Model
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2+1) := ⟨by simp⟩
def eY3 (k : Fin 3) : E3 ≃ₗᵢ[Real] E3 :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun i =>
    if i = k then LinearIsometryEquiv.neg Real else LinearIsometryEquiv.refl Real Real)
theorem qxm (k : Fin 3) (p : E3) (i : Fin 3) :
    eY3 k p i = if i = k then -p i else p i := by
  change (if i = k then LinearIsometryEquiv.neg Real else
    LinearIsometryEquiv.refl Real Real) (p i) = _
  split_ifs <;> rfl
private theorem qxn (k : Fin 3) (p : E3) :
    eY3 k (eY3 k p) = p := by
  ext i
  simp only [qxm]
  split_ifs <;> simp
private theorem j75 (k : Fin 3) (p : S2) :
    eY3 k p ∈ sphere (0 : E3) 1 := by
  rw [mem_sphere_zero_iff_norm, (eY3 k).norm_map]
  exact norm_eq_of_mem_sphere p
def ee9 (k : Fin 3) : Diffeomorph (𝓡 2) (𝓡 2) S2 S2 ∞ where
  toFun p := ⟨eY3 k p, j75 k p⟩
  invFun p := ⟨eY3 k p, j75 k p⟩
  left_inv p := Subtype.ext (qxn k p)
  right_inv p := Subtype.ext (qxn k p)
  contMDiff_toFun := ((eY3 k).contDiff.contMDiff.comp
    (contMDiff_coe_sphere (n := 2))).codRestrict_sphere (j75 k)
  contMDiff_invFun := ((eY3 k).contDiff.contMDiff.comp
    (contMDiff_coe_sphere (n := 2))).codRestrict_sphere (j75 k)
theorem j74 (k : Fin 3) (p : S2) (i : Fin 3) :
    (ee9 k p : E3) i = if i = k then -(p : E3) i else (p : E3) i :=
  qxm k p i
open Saddle.Nested
def dWD (positive : Bool) (z : Real) : Qf E2 S2 :=
  if positive then (cUz z).trans
    (ee9 0).toHomeomorph.toOpenPartialHomeomorph
  else cUz z
theorem mvj (positive : Bool) (z : Real) :
    (dWD positive z).source = bhL z := by
  cases positive
  · exact gOB z
  · simp [dWD, gOB]
theorem qxh (positive : Bool) (z : Real) :
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ (dWD positive z)
      (dWD positive z).source := by
  cases positive
  · exact mtS z
  · exact (ee9 0).contMDiff.comp_contMDiffOn
      ((mtS z).mono inter_subset_left)
theorem qxi (positive : Bool) (z : Real) :
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ (dWD positive z).symm
      (dWD positive z).target := by
  cases positive
  · exact (mtT z).contMDiffOn
  · exact ((mtT z).comp
      (ee9 0).symm.contMDiff).contMDiffOn
theorem mvp (positive : Bool) {z : Real} {q : E2}
    (hq : q ∈ bhL z) :
    (dWD positive z q : E3) =
      Saddle.vector (if positive then b2O z q else -b2O z q) (q 1) (z+q 0) := by
  have hqs : q ∈ (cUz z).source := gOB z ▸ hq
  cases positive
  · exact j7q hqs
  · change (ee9 0 (cUz z q) : E3) = _
    ext i
    rw [j74, j7q hqs]
    fin_cases i <;> simp
theorem qxg (positive : Bool) {z : Real} (hz : 0 < 1-z^2) :
    (dWD positive z 0 : E3) =
      Saddle.vector (if positive then a0b z else -a0b z) 0 z := by
  rw [mvp positive (by simpa [bhL] using hz)]
  simp [b2O, a0b]
theorem qxo (positive : Bool) {z : Real} {q : E2}
    (hq : q ∈ bhL z) :
    Saddle.Nested.height (dWD positive z q) =
      cv0 (if positive then 3/10 else -(3/10)) z q := by
  have hr : (b2O z q)^2 = 1-(z+q 0)^2-(q 1)^2 := Real.sq_sqrt hq.le
  rw [Saddle.Nested.bga, mvp positive hq]
  cases positive <;> simp only [Bool.false_eq_true, ↓reduceIte, Saddle.c3L,
    Saddle.drX, Saddle.cKR, neg_sq] <;>
    rw [hr] <;> dsimp [cv0] <;> ring
theorem zOt (positive : Bool) {z : Real} {q : E2}
    (hq : q ∈ bhL z) :
    Saddle.height (dWD positive z q) =
      -1+(z+q 0)+(z+q 0)^2+(q 1)^2 := by
  have hr : (b2O z q)^2 = 1-(z+q 0)^2-(q 1)^2 := Real.sq_sqrt hq.le
  rw [Saddle.bga, mvp positive hq]
  cases positive <;> simp only [Bool.false_eq_true, ↓reduceIte, Saddle.c3L,
    Saddle.cKR, neg_sq] <;> rw [hr] <;> ring
end Poincare.Manifold.kG.Saddle.af4.Closing.Model
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.Nested
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private theorem j7s {p : S2}
    (hp : mfderiv (𝓡 2) 𝓘(Real, Real) height p = 0) :
    ((p : E3) 0)^2 + ((p : E3) 2)^2 = 1 := by
  have hy := (c3K hp).1
  have hn := EuclideanSpace.norm_sq_eq (p : E3)
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, hy] at hn
  exact hn.symm
private theorem mug {p : S2}
    (hp : mfderiv (𝓡 2) 𝓘(Real, Real) height p = 0) :
    height p = 1 + (p : E3) 2 - ((p : E3) 2)^2 + (3 / 10) * (p : E3) 0 := by
  rw [bga, (c3K hp).1]
  nlinarith [j7s hp]
theorem zKL {z : Real}
    (hz : z ∈ Icc (5 / 8 : Real) (9 / 10)) : 0 < ciw z := by
  let t := (40 / 11 : Real) * (z - 5 / 8)
  have ht : 0 ≤ t := by dsimp [t]; linarith [hz.1]
  have htc : 0 ≤ 1 - t := by dsimp [t]; linarith [hz.2]
  have he : ciw z = (3 / 1024 : Real) +
      (737 / 6400) * t * (1 - t)^3 + (135597 / 320000) * t^2 * (1 - t)^2 +
      (60357 / 160000) * t^3 * (1 - t) + (29293 / 640000) * t^4 := by
    dsimp [ciw, t]
    ring
  rw [he]
  positivity
theorem zKM {z : Real}
    (hz : z ∈ Icc (1 / 2 : Real) (3 / 5)) : ciw z < 0 := by
  let t := (10 : Real) * (z - 1 / 2)
  have ht : 0 ≤ t := by dsimp [t]; linarith [hz.1]
  have htc : 0 ≤ 1 - t := by dsimp [t]; linarith [hz.2]
  have he : ciw z = -(17 / 2500 : Real) -
      (157 / 10000) * (1 - t)^4 - (359 / 5000) * t * (1 - t)^3 -
      (921 / 10000) * t^2 * (1 - t)^2 - (89 / 2500) * t^3 * (1 - t) := by
    dsimp [ciw, t]
    ring
  rw [he]
  have h₀ : 0 ≤ (157 / 10000 : Real) * (1 - t)^4 := by positivity
  have h₁ : 0 ≤ (359 / 5000 : Real) * t * (1 - t)^3 := by positivity
  have h₂ : 0 ≤ (921 / 10000 : Real) * t^2 * (1 - t)^2 := by positivity
  have h₃ : 0 ≤ (89 / 2500 : Real) * t^3 * (1 - t) := by positivity
  linarith
theorem zKN {p : S2}
    (hp : mfderiv (𝓡 2) 𝓘(Real, Real) height p = 0) (hz : (p : E3) 2 ≤ 0) :
    height p < 1 := by
  have hc := (c3K hp).2
  have hn := j7s hp
  have hx : (p : E3) 0 ≤ 0 := by
    by_contra hx
    have hx' : 0 < (p : E3) 0 := lt_of_not_ge hx
    have hm : (p : E3) 0 * (2 * (p : E3) 2 - 1) < 0 :=
      mul_neg_of_pos_of_neg hx' (by linarith)
    nlinarith
  have hz' : (p : E3) 2 < 0 := by
    by_contra hz'
    have he : (p : E3) 2 = 0 := le_antisymm hz (le_of_not_gt hz')
    rw [he] at hc hn
    norm_num at hc
    nlinarith
  rw [mug hp]
  nlinarith [sq_nonneg ((p : E3) 2)]
theorem zKO {p : S2}
    (hp : mfderiv (𝓡 2) 𝓘(Real, Real) height p = 0)
    (hz : 0 < (p : E3) 2) (hz' : (p : E3) 2 < 1 / 2) :
    (13 / 10 : Real) < height p := by
  have hc := (c3K hp).2
  have hn := j7s hp
  have hx : 0 < (p : E3) 0 := by
    by_contra hx
    have hmul : 0 ≤ (p : E3) 0 * (2 * (p : E3) 2 - 1) :=
      mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hx) (by linarith)
    nlinarith
  have hzz : 0 < (p : E3) 2 * (1 - (p : E3) 2) := mul_pos hz (by linarith)
  have hxb : 1 - (p : E3) 2 < (p : E3) 0 := by nlinarith
  have hzz' : 0 < (p : E3) 2 * (7 / 10 - (p : E3) 2) := mul_pos hz (by linarith)
  rw [mug hp]
  nlinarith
theorem zKP {p : S2}
    (hp : mfderiv (𝓡 2) 𝓘(Real, Real) height p = 0) (hz : (9 / 10 : Real) ≤ (p : E3) 2) :
    height p < 1 := by
  have hc := (c3K hp).2
  have hn := j7s hp
  have hzu : (p : E3) 2 ≤ 1 := by nlinarith [sq_nonneg ((p : E3) 0)]
  have hprod : 0 ≤ ((p : E3) 2 - 9 / 10) * (2 * (p : E3) 2 - 6 / 5) :=
    mul_nonneg (by linarith) (by linarith)
  have xg : (1 - (p : E3) 2) * (2 * (p : E3) 2 - 1) - 9 / 100 < 0 := by
    nlinarith
  have abH : (p : E3) 2 *
      ((1 - (p : E3) 2) * (2 * (p : E3) 2 - 1) - 9 / 100) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) xg
  rw [mug hp]
  by_contra hh
  have hnonneg : 0 ≤
      ((p : E3) 2 - ((p : E3) 2)^2 + (3 / 10) * (p : E3) 0) *
        (2 * (p : E3) 2 - 1) := mul_nonneg (by linarith) (by linarith)
  nlinarith
theorem qqM {p : S2}
    (hp : mfderiv (𝓡 2) 𝓘(Real, Real) height p = 0)
    (hh : height p ∈ Icc (1 : Real) (13 / 10)) :
    (p : E3) 2 ∈ Ioo (3 / 5 : Real) (5 / 8) := by
  have hzero := iIS hp
  have hz0 : 0 < (p : E3) 2 := by
    by_contra hz
    have := zKN hp (le_of_not_gt hz)
    linarith [hh.1]
  have hzh : (1 / 2 : Real) ≤ (p : E3) 2 := by
    by_contra hz
    have := zKO hp hz0 (lt_of_not_ge hz)
    linarith [hh.2]
  have hzl : (3 / 5 : Real) < (p : E3) 2 := by
    by_contra hz
    have := zKM ⟨hzh, le_of_not_gt hz⟩
    linarith
  have hzu : (p : E3) 2 < (9 / 10 : Real) := by
    by_contra hz
    have := zKP hp (le_of_not_gt hz)
    linarith [hh.1]
  refine ⟨hzl, ?_⟩
  by_contra hz
  have := zKL ⟨le_of_not_gt hz, hzu.le⟩
  linarith
end Poincare.Manifold.kG.Saddle.Nested
end
end
