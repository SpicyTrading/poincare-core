/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Order.Interval.Set.Infinite
import PoincareCore.Part240
import PoincareCore.Part242
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => AddCircle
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
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
theorem zWf
    {v : E3} {g : S2 -> E3} {B : Set Real}
    (L : List (adw v g B))
    (hpair : L.Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)))
    {C : Set S2} (lP : C = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ)
    (F : Qa (S1 × Real) S2) {a b δ : Real} (hδ : 0 < δ)
    (hFs : F.source = univ ×ˢ Ioo (a - δ) (b + δ))
    (hF : ContMDiffOn Iprod (𝓡 2) ∞ F F.source)
    (hFi : ContMDiffOn (𝓡 2) Iprod ∞ F.symm F.target)
    {h : S2 -> Real}
    (ju : ∀ q t, t ∈ Ioo (a - δ) (b + δ) -> h (F (q, t)) = t)
    (adD : EqOn h (fun p => inner Real v (g p)) C)
    (efl : C = F '' (univ ×ˢ Icc a b))
    (D E : adw v g B) (hD : D ∈ L) (hE : E ∈ L)
    (hDa : D.center = a) (hEb : E.center = b) :
    ∀ A ∈ L, A = D ∨ A = E := by
  classical
  obtain ⟨q₀, hq₀⟩ := (NormedSpace.sphere_nonempty (E := E2)).mpr zero_le_one
  let q : S1 := ⟨q₀, hq₀⟩
  have sW : Icc a b ⊆ Ioo (a - δ) (b + δ) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hsource : univ ×ˢ Ioo a b ⊆ F.source := by
    rintro ⟨z, t⟩ ⟨_, ht⟩
    rw [hFs]
    exact ⟨mem_univ z, sW ⟨ht.1.le, ht.2.le⟩⟩
  have hopen : IsOpen (F '' (univ ×ˢ Ioo a b)) :=
    F.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_Ioo) hsource
  have zWg : F '' (univ ×ˢ Ioo a b) ⊆ interior C := by
    apply interior_maximal ?_ hopen
    rw [efl]
    exact image_mono (prod_mono Subset.rfl Ioo_subset_Icc_self)
  have fq (A : adw v g B) (hA : A ∈ L) :
      A.chart '' sphere (0 : E2) 1 ⊆ C := fun p hp =>
    ((dr8 L hpair lP A hA).superset hp).1
  have cW (A : adw v g B) (hA : A ∈ L) :
      A.chart '' sphere (0 : E2) 1 ⊆ frontier C := by
    rw [eZh L hpair lP]
    exact fun p hp => mem_iUnion_of_mem A (mem_iUnion_of_mem hA hp)
  have htarget : C ⊆ F.target := by
    rw [efl]
    rintro p ⟨⟨z, t⟩, ⟨_, ht⟩, rfl⟩
    exact F.map_source (hFs ▸ ⟨mem_univ z, sW ht⟩)
  have axY (A : adw v g B) (hA : A ∈ L) :
      ∀ p ∈ A.chart '' sphere (0 : E2) 1, h p = A.center := by
    intro p hp
    exact (adD (fq A hA hp)).trans (A.cv4 p hp)
  have ao2 (A : adw v g B) (hA : A ∈ L) :
      A.center ∈ Icc a b ∧ (A.center = a ∨ A.center = b) := by
    have hp : A.chart q ∈ A.chart '' sphere (0 : E2) 1 := mem_image_of_mem _ q.property
    obtain ⟨⟨z, t⟩, ⟨_, ht⟩, hzp⟩ := efl ▸ fq A hA hp
    have hct : A.center = t :=
      (axY A hA _ hp).symm.trans ((congrArg h hzp).symm.trans (ju z t (sW ht)))
    refine ⟨hct ▸ ht, ?_⟩
    by_contra hnot
    have hca : A.center ≠ a := fun hh => hnot (Or.inl hh)
    have hcb : A.center ≠ b := fun hh => hnot (Or.inr hh)
    have hti : t ∈ Ioo a b :=
      ⟨lt_of_le_of_ne ht.1 (fun hh => hca (hct.trans hh.symm)),
        lt_of_le_of_ne ht.2 (fun hh => hcb (hct.trans hh))⟩
    exact (cW A hA hp).2 (zWg ⟨(z, t), ⟨mem_univ _, hti⟩, hzp⟩)
  have a8Y (A : adw v g B) (hA : A ∈ L) :
      A.chart '' sphere (0 : E2) 1 = range (fun z : S1 => F (z, A.center)) :=
    A.iJC F hFs hF hFi ju (sW (ao2 A hA).1)
      ((fq A hA).trans htarget) (axY A hA)
  have ayt (A A' : adw v g B) (hA : A ∈ L) (hA' : A' ∈ L)
      (hc : A.center = A'.center) : A = A' := by
    by_contra hne
    have heq : A.chart '' sphere (0 : E2) 1 = A'.chart '' sphere (0 : E2) 1 := by
      rw [a8Y A hA, a8Y A' hA', hc]
    have hp : A.chart q ∈ A.chart '' sphere (0 : E2) 1 := mem_image_of_mem _ q.property
    exact Set.disjoint_left.mp (hpair.forall hA hA' hne)
      (image_mono sphere_subset_closedBall hp)
      (image_mono sphere_subset_closedBall (heq ▸ hp))
  intro A hA
  rcases (ao2 A hA).2 with ha | hb
  · exact Or.inl (ayt A D hA hD (ha.trans hDa.symm))
  · exact Or.inr (ayt A E hA hE (hb.trans hEb.symm))
end Poincare.Manifold.kG.adw
end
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
def kpY {X ι : Type*} [TopologicalSpace X]
    (e : ι → Qa X V3) (R : Set X)
    {period : ℝ} (q : C(X, Qb period)) (theta : Qb period) : Prop :=
  (∀ x : R, q x = theta →
    ∃ (a : ℝ) (ell : V3 →ᴬ[ℝ] ℝ) (v : V3) (T : Qa X V3),
      (a : Qb period) = theta ∧ ell.contLinear v = 1 ∧
      (x : X) ∈ T.source ∧ ell (T x) = 0 ∧
      (∀ i, (e i).symm.trans T ∈ jz V3) ∧
      (∀ y : R, (y : X) ∈ T.source → q y = ((ell (T y) + a : ℝ) : Qb period)) ∧
      ∀ y : R, (y : X) ∈ T.source → (q y = theta ↔ ell (T y) = 0)) ∧
  ∀ x : R, (x : X) ∈ frontier R → q x = theta →
    ∃ (a : ℝ) (psi ell : V3 →ᴬ[ℝ] ℝ) (u v : V3) (T : Qa X V3),
      (a : Qb period) = theta ∧ psi.contLinear u = 1 ∧
      ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
      (x : X) ∈ T.source ∧ ell (T x) = 0 ∧ psi (T x) = 0 ∧
      (∀ i, (e i).symm.trans T ∈ jz V3) ∧
      (∀ y ∈ T.source, y ∈ R ↔ 0 ≤ psi (T y)) ∧
      (∀ y ∈ T.source, y ∈ frontier R ↔ psi (T y) = 0) ∧
      (∀ y : R, (y : X) ∈ T.source → q y = ((ell (T y) + a : ℝ) : Qb period)) ∧
      ∀ y : R, (y : X) ∈ T.source → (q y = theta ↔ ell (T y) = 0)
theorem ab3L
    {X ι : Type*} [TopologicalSpace X] (e : ι → Qa X V3)
    (period : ℝ) [Fact (0 < period)] (q : C(X, Qb period))
    (hX : IsCompact (univ : Set X)) {R : Set X} (he : j3 e R)
    (hloc : ∀ x : X, ∃ (i : ι) (K : SimplicialComplex ℝ V3) (w : V3 → ℝ),
      K.faces.Finite ∧ x ∈ (e i).source ∧ e i x ∈ interior K.space ∧
      K.space ⊆ (e i).target ∧ K.n9 w ∧
      ∀ z ∈ K.space, q ((e i).symm z) = (w z : Qb period)) :
    ∃ Z : Set (Qb period), Z.Finite ∧
      ∀ theta ∉ Z, kpY e R q theta := by
  classical
  let qR : C(R, Qb period) := q.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hlocal := hloc
  choose i K w hK hxG hxK hKt hw hlift using hloc
  let U : X → Set X := fun x => (e (i x)).source ∩ e (i x) ⁻¹' interior (K x).space
  have hU (x : X) : IsOpen (U x) :=
    (e (i x)).continuousOn.isOpen_inter_preimage (e (i x)).open_source isOpen_interior
  obtain ⟨s, hs⟩ := hX.elim_finite_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x, hxG x, hxK x⟩)
  choose G psi u KB wB hu m97 amE m98 hKB hKtB hwB aRQ hGB m99 fx0 using
    fun x : frontier R => ab3G e period q he x x.property (hlocal x)
  let UB : frontier R → Set X :=
    fun x => (G x).source ∩ G x ⁻¹' interior (KB x).space
  have hUB (x : frontier R) : IsOpen (UB x) :=
    (G x).continuousOn.isOpen_inter_preimage (G x).open_source isOpen_interior
  have cW : IsCompact (frontier R) :=
    hX.of_isClosed_subset isClosed_frontier (subset_univ _)
  obtain ⟨sB, hsB⟩ := cW.elim_finite_subcover UB hUB
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, m97 ⟨x, hx⟩, m98 ⟨x, hx⟩⟩)
  let Z : Set (Qb period) :=
    (⋃ j : s, (fun z => (w j z : Qb period)) '' (K j).vertices) ∪
    (⋃ j : sB, (fun z => (wB j z : Qb period)) '' (KB j).vertices)
  have hZ : Z.Finite :=
    (finite_iUnion fun j : s => ((K j).asy (hK j)).image _).union
      (finite_iUnion fun j : sB => ((KB j).asy (hKB j)).image _)
  refine ⟨Z, hZ, ?_⟩
  intro theta lX
  constructor
  · intro x hxt
    obtain ⟨j, hjs, hxj⟩ := mem_iUnion₂.mp (hs (mem_univ (x : X)))
    have hvalue : (w j (e (i j) x) : Qb period) = theta := by
      have h := hlift j (e (i j) x) (interior_subset hxj.2)
      rw [(e (i j)).left_inv hxj.1] at h
      exact h.symm.trans hxt
    have hreg : ∀ z ∈ (K j).vertices, w j z ≠ w j (e (i j) x) := by
      intro z hz heq
      apply lX
      exact Or.inl (mem_iUnion.mpr
        ⟨⟨j, hjs⟩, z, hz, (congrArg (fun r : ℝ => (r : Qb period)) heq).trans hvalue⟩)
    obtain ⟨a, ell, v, T, ha, hv, hxT, hzero, hT, oA, oW⟩ :=
      acr.m7I e period qR (e (i j))
        (fun k => he.compatible k (i j)) (K j) (hK j) (w j) (hw j)
        (fun y hy hyK => by
          have h := hlift j (e (i j) y) hyK
          rwa [(e (i j)).left_inv hy] at h)
        x hxj.1 hxj.2 hreg
    refine ⟨a, ell, v, T, ha.trans hxt, hv, hxT, hzero, hT, oA, ?_⟩
    intro y hy
    change qR y = theta ↔ ell (T y) = 0
    simpa only [show qR x = theta from hxt] using oW y hy
  · intro x hx hxt
    obtain ⟨j, hjs, hxj⟩ := mem_iUnion₂.mp (hsB hx)
    have hvalue : (wB j (G j x) : Qb period) = theta :=
      (fx0 j x hxj.1 (interior_subset hxj.2)).symm.trans hxt
    have hreg : ∀ z ∈ (KB j).vertices, wB j z ≠ wB j (G j x) := by
      intro z hz heq
      apply lX
      exact Or.inr (mem_iUnion.mpr
        ⟨⟨j, hjs⟩, z, hz, (congrArg (fun r : ℝ => (r : Qb period)) heq).trans hvalue⟩)
    obtain ⟨a, ell, v, T, ha, hv, hpv, hxT, hzero, aad, hT, hTR, hTB, oA, oW⟩ :=
      acr.m7J e period qR (G j) (hGB j)
        (psi j) (u j) (hu j) (m99 j) (KB j) (hKB j) (aRQ j) (wB j) (hwB j)
        (fun y hy hyK => fx0 j y hy hyK) x hx hxj.1 hxj.2 hreg
    refine ⟨a, psi j, ell, u j, v, T, ha.trans hxt, hu j, hv, hpv,
      hxT, hzero, aad, hT, hTR, hTB, oA, ?_⟩
    intro y hy
    change qR y = theta ↔ ell (T y) = 0
    simpa only [show qR x = theta from hxt] using oW y hy
abbrev bVg {ι : Type*}
    (e : ι → Qa X0 V3) (R : Set X0)
    (phi : C(H0, H0)) (theta : C0) : Prop :=
  kpY e R (aau phi) theta
theorem ab3N {ι κ : Type*}
    (e : ι → Qa X0 V3)
    (d : κ → Qa X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    {R : Set X0} (he : j3 e R) :
    ∃ Z : Set C0, Z.Finite ∧
      ∀ theta ∉ Z, bVg e R phi theta :=
  ab3L e p (aau phi)
    a09 he (rrh e d hd phi jw)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem abUV
    {α β : Type*} (e : α → Qa X V3)
    (d : β → Qa X V3)
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F : (ContinuousMap.id H).HomotopyRel phi B) :
    ∃ a ∈ Ioo (p / 4) (p / 3), ∃ b ∈ Ioo (2 * p / 3) (3 * p / 4),
      IsCompact (wQ phi a b) ∧ j3 e (wQ phi a b) ∧
      frontier (wQ phi a b) = (wQ phi a b ∩ frontier R) ∪
        (v7 phi (a : C) ∪ v7 phi (b : C)) ∧
      IsCompact (wQ phi b (a + p)) ∧ j3 e (wQ phi b (a + p)) ∧
      frontier (wQ phi b (a + p)) = (wQ phi b (a + p) ∩ frontier R) ∪
        (v7 phi (a : C) ∪ v7 phi (b : C)) ∧
      wQ phi a b ∪ wQ phi b (a + p) = R ∧
      wQ phi a b ∩ wQ phi b (a + p) =
        v7 phi (a : C) ∪ v7 phi (b : C) ∧
      Disjoint (v7 phi (a : C)) (v7 phi (b : C)) ∧
      (∀ theta ∈ ({a, b} : Set ℝ), IsCompact (v7 phi (theta : C)) ∧
        (v7 phi (theta : C)).Nonempty) ∧
      ∀ uv ∈ ({(a, b), (b, a + p)} : Set (ℝ × ℝ)),
        ∀ theta ∈ ({uv.1, uv.2} : Set ℝ),
          ∀ x ∈ v7 phi (theta : C) ∩ frontier R,
            ∃ (psi lambda : V3 →ᴬ[ℝ] ℝ) (w v : V3)
                (G : Qa X V3),
              psi.contLinear w = 1 ∧ psi.contLinear v = 0 ∧
              lambda.contLinear v = 1 ∧ x ∈ G.source ∧ psi (G x) = 0 ∧
              (∀ i, (e i).symm.trans G ∈ jz V3) ∧
              (∀ y ∈ G.source, y ∈ wQ phi uv.1 uv.2 ↔ 0 ≤ psi (G y)) ∧
              (∀ y ∈ G.source, y ∈ wQ phi uv.1 uv.2 ∩ frontier R ↔
                psi (G y) = 0 ∧ 0 ≤ lambda (G y)) ∧
              ∀ y ∈ G.source, y ∈ v7 phi (theta : C) ↔
                psi (G y) = 0 ∧ lambda (G y) ≤ 0 := by
  classical
  let : T2Space ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.t2Space
  let q : C(R, C) := (aZi phi).comp
    ⟨aoO (Fin 1) (Fin 2) L,
      (aoO (Fin 1) (Fin 2) L).continuous⟩
  obtain ⟨a, ha, hAc, bz7, hA, hAB⟩ :=
    rno e d hd phi jw F
      (p / 4) (p / 3) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨b, hb, hBc, bu2, hB, hBB⟩ :=
    rno e d hd phi jw F
      (2 * p / 3) (3 * p / 4) (by norm_num) (by norm_num) (by norm_num)
  have ha0 : 0 < a := by linarith [ha.1]
  have hab : a < b := by linarith [ha.2, hb.1]
  have hbp : b < p := by linarith [hb.2]
  have hreg (theta : ℝ) (lX : theta ∈ ({a, b} : Set ℝ)) (x : R)
      (hxt : q x = (theta : C)) :
      ∃ (d0 : ℝ) (ell : V3 →ᴬ[ℝ] ℝ) (v : V3) (T : Qa X V3),
        (d0 : C) = (theta : C) ∧ ell.contLinear v = 1 ∧
        (x : X) ∈ T.source ∧ ell (T x) = 0 ∧
        (∀ i, (e i).symm.trans T ∈ jz V3) ∧
        ∀ y : R, (y : X) ∈ T.source → q y = ((ell (T y) + d0 : ℝ) : C) := by
    rcases lX with rfl | rfl
    · obtain ⟨d0, ell, v, T, hd0, hv, hx, hz, hT, hq, _⟩ := hA x hxt
      exact ⟨d0, ell, v, T, hd0, hv, hx, hz, hT, hq⟩
    · obtain ⟨d0, ell, v, T, hd0, hv, hx, hz, hT, hq, _⟩ := hB x hxt
      exact ⟨d0, ell, v, T, hd0, hv, hx, hz, hT, hq⟩
  have bVF (theta : ℝ) (lX : theta ∈ ({a, b} : Set ℝ)) (x : R)
      (hxB : (x : X) ∈ frontier R) (hxt : q x = (theta : C)) :
      ∃ (d0 : ℝ) (psi ell : V3 →ᴬ[ℝ] ℝ) (u v : V3) (T : Qa X V3),
        (d0 : C) = (theta : C) ∧ psi.contLinear u = 1 ∧
        ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
        (x : X) ∈ T.source ∧ ell (T x) = 0 ∧ psi (T x) = 0 ∧
        (∀ i, (e i).symm.trans T ∈ jz V3) ∧
        (∀ y ∈ T.source, y ∈ R ↔ 0 ≤ psi (T y)) ∧
        (∀ y ∈ T.source, y ∈ frontier R ↔ psi (T y) = 0) ∧
        ∀ y : R, (y : X) ∈ T.source → q y = ((ell (T y) + d0 : ℝ) : C) := by
    rcases lX with rfl | rfl
    · obtain ⟨d0, psi, ell, u, v, T, hd0, hpu, hlv, hpv, hx, hl, hp,
          hT, hTR, hTB, hq, _⟩ := hAB x hxB hxt
      exact ⟨d0, psi, ell, u, v, T, hd0, hpu, hlv, hpv, hx, hl, hp, hT, hTR, hTB, hq⟩
    · obtain ⟨d0, psi, ell, u, v, T, hd0, hpu, hlv, hpv, hx, hl, hp,
          hT, hTR, hTB, hq, _⟩ := hBB x hxB hxt
      exact ⟨d0, psi, ell, u, v, T, hd0, hpu, hlv, hpv, hx, hl, hp, hT, hTR, hTB, hq⟩
  have hR := bDR (Fin 1) (Fin 2) L
  obtain ⟨hPL, cW⟩ := koY e jw.bh2 hR p q
    ha0 hab hbp hreg bVF
  have lX (t : ℝ) (ht : t ∈ ({b, a + p} : Set ℝ)) :
      ∃ s ∈ ({a, b} : Set ℝ), (s : C) = (t : C) := by
    rcases ht with rfl | rfl
    · exact ⟨t, Or.inr rfl, rfl⟩
    · exact ⟨a, Or.inl rfl, (AddCircle.coe_add_period p a).symm⟩
  obtain ⟨c4s, arA⟩ := m7S e jw.bh2 hR p q
    (by linarith : (a + b) / 2 < b) (by linarith : b < a + p)
    (by linarith : a + p < (a + b) / 2 + p)
    (fun theta ht x hx => by
      obtain ⟨s, hs, hst⟩ := lX theta ht
      simpa only [hst] using hreg s hs x (hx.trans hst.symm))
    (fun theta ht x hxB hx => by
      obtain ⟨s, hs, hst⟩ := lX theta ht
      simpa only [hst] using bVF s hs x hxB (hx.trans hst.symm))
  have aQt (u v : ℝ) : Subtype.val '' (q ⁻¹' {(u : C), (v : C)}) =
      v7 phi (u : C) ∪ v7 phi (v : C) := by
    rw [show ({(u : C), (v : C)} : Set C) = {(u : C)} ∪ {(v : C)} by
      ext; simp [or_comm], preimage_union, image_union]
    rfl
  have hcompact (u v : ℝ) : IsCompact (wQ phi u v) := by
    let : CompactSpace R := isCompact_iff_compactSpace.mp hR
    exact ((AddCircle.br5 p u v).isClosed.preimage q.continuous).isCompact.image
      continuous_subtype_val
  have asY : wQ phi a b ∪ wQ phi b (a + p) = R ∧
      wQ phi a b ∩ wQ phi b (a + p) =
        v7 phi (a : C) ∪ v7 phi (b : C) := by
    have hc := AddCircle.iZz p ha0 hab hbp
    have hf := AddCircle.dJZ p ha0 hab.le hbp
    have hclosed := (AddCircle.br5 p a b).isClosed
    constructor
    · apply Subset.antisymm
      · exact union_subset (a7n phi a b) (a7n phi b (a + p))
      · intro x hx
        let x' : R := ⟨x, hx⟩
        by_cases hq : q x' ∈ interior (AddCircle.nV p a b)
        · exact Or.inl ((bw1 phi a b x').mpr (interior_subset hq))
        · exact Or.inr ((bw1 phi b (a + p) x').mpr (hc ▸ hq))
    · ext x
      constructor
      · intro hx
        let x' : R := ⟨x, a7n phi a b hx.1⟩
        have hq := (bw1 phi a b x').mp hx.1
        have hqc := (bw1 phi b (a + p) x').mp hx.2
        have hqf : q x' ∈ frontier (AddCircle.nV p a b) := by
          rw [frontier, hclosed.closure_eq]
          exact ⟨hq, show q x' ∈ (interior (AddCircle.nV p a b))ᶜ from
            hc.symm ▸ hqc⟩
        rw [hf] at hqf
        rcases hqf with hqa | hqb
        · exact Or.inl ((beJ phi (a : C) x').mpr hqa)
        · exact Or.inr ((beJ phi (b : C) x').mpr hqb)
      · intro hx
        have hxR : x ∈ R := hx.elim (fun h => bw0 phi (a : C) h)
          (fun h => bw0 phi (b : C) h)
        let x' : R := ⟨x, hxR⟩
        have hqf : q x' ∈ frontier (AddCircle.nV p a b) := by
          rw [hf]
          rcases hx with hx | hx
          · exact Or.inl ((beJ phi (a : C) x').mp hx)
          · exact Or.inr ((beJ phi (b : C) x').mp hx)
        rw [frontier, hclosed.closure_eq] at hqf
        exact ⟨(bw1 phi a b x').mpr hqf.1,
          (bw1 phi b (a + p) x').mpr (hc ▸ hqf.2)⟩
  refine ⟨a, ha, b, hb, hcompact a b, hPL,
    cW.trans (by rw [aQt]; rfl),
    hcompact b (a + p), c4s, ?_, asY.1, asY.2, ?_, ?_, ?_⟩
  · exact arA.trans (by rw [aQt, AddCircle.coe_add_period,
      union_comm (v7 phi (b : C))]; rfl)
  · apply disjoint_left.mpr
    intro x hxA hxB
    let x' : R := ⟨x, bw0 phi (a : C) hxA⟩
    have heq : (a : C) = (b : C) :=
      ((beJ phi (a : C) x').mp hxA).symm.trans
        ((beJ phi (b : C) x').mp hxB)
    have haI : a ∈ Ico (0 : ℝ) (0 + p) := by constructor <;> linarith
    have hbI : b ∈ Ico (0 : ℝ) (0 + p) := by constructor <;> linarith
    exact (ne_of_lt hab) ((AddCircle.coe_eq_coe_iff_of_mem_Ico haI hbI).mp heq)
  · intro theta ht
    rcases ht with rfl | rfl
    · exact ⟨hAc.image continuous_subtype_val, bz7.image _⟩
    · exact ⟨hBc.image continuous_subtype_val, bu2.image _⟩
  · intro uv huv theta ht x hx
    have ajN : ∃ c : ℝ, c < uv.1 ∧ uv.1 < uv.2 ∧ uv.2 < c + p := by
      rcases huv with huv | huv
      · rw [huv]
        exact ⟨0, ha0, hab, by simpa only [zero_add] using hbp⟩
      · rw [huv]
        exact ⟨(a + b) / 2, by dsimp; linarith,
          by dsimp; linarith, by dsimp; linarith⟩
    obtain ⟨c, hc, e4H, hvc⟩ := ajN
    obtain ⟨s, hs, hst⟩ : ∃ s ∈ ({a, b} : Set ℝ), (s : C) = (theta : C) := by
      rcases huv with huv | huv
      · rw [huv] at ht
        exact ⟨theta, ht, rfl⟩
      · rw [huv] at ht
        exact lX theta ht
    let x' : R := ⟨x, bw0 phi (theta : C) hx.1⟩
    have hxt : q x' = (theta : C) := (beJ phi (theta : C) x').mp hx.1
    obtain ⟨d0, psi, ell, u, v, T, hd0, hpu, hlv, hpv, hxT, hlx, hpx,
        hT, hTR, hTB, hq⟩ := bVF s hs x' hx.2 (hxt.trans hst.symm)
    obtain ⟨lambda, v', G, c4G, gcO, hxG, _, iZy, hG, _, hGN, hGB, hGS⟩ :=
      m7V e p q hc e4H hvc ht
        (hd0.trans hst) psi ell u v T hpu hlv hpv hxT hpx hlx hT hTR hTB hq
    have cEf (y : X) : y ∈ wQ phi uv.1 uv.2 ↔
        ∃ hy : y ∈ R, q ⟨y, hy⟩ ∈ AddCircle.nV p uv.1 uv.2 := by
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨z.property, hz⟩
      · rintro ⟨hy, hq⟩; exact ⟨⟨y, hy⟩, hq, rfl⟩
    have bRJ (y : X) : y ∈ v7 phi (theta : C) ↔
        ∃ hy : y ∈ R, q ⟨y, hy⟩ = (theta : C) := by
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨z.property, hz⟩
      · rintro ⟨hy, hq⟩; exact ⟨⟨y, hy⟩, hq, rfl⟩
    refine ⟨psi, lambda, u, v', G, hpu, c4G, gcO, hxG, iZy, hG,
      fun y hy => (cEf y).trans (hGN y hy), ?_,
      fun y hy => (bRJ y).trans (hGS y hy)⟩
    intro y hy
    change (y ∈ wQ phi uv.1 uv.2 ∧ y ∈ frontier R) ↔ _
    rw [cEf, and_comm]
    exact hGB y hy
end PoincareMT.aY.acr
end
