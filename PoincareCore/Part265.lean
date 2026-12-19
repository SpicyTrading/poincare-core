/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.LocalAtTarget
import PoincareCore.Part260
import PoincareCore.Part261
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => NormedAddCommGroup
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => NormedSpace
local notation:max "Qe" => ContinuousOn
local notation:max "Qf" => DecidableEq
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.ama
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 -> E3} (M : ama f)
theorem zWu
    {g : S2 -> E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun p => M.D (f p)) g)
    (hP : P.aIS ((fun p => inner Real (M.v : E3) (M.D (f p))) ''
      {p | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun q => inner Real (M.v : E3) (M.D (f q))) p = 0}))
    (adJ : P.a4M) {p : S2} (hp : p ∈ P.core)
    (hmin : IsLocalMin (fun q => inner Real (M.v : E3) (g q)) p) :
    ∃ D : adw (M.v : E3) g
        ((fun q => inner Real (M.v : E3) (M.D (f q))) ''
          {q | mfderiv (𝓡 2) 𝓘(Real, Real)
            (fun y => inner Real (M.v : E3) (M.D (f y))) q = 0}),
      P.core = (D.chart '' ball (0 : E2) 1)ᶜ := by
  obtain ⟨L, hpair, lP, h, c, b, hh, _, acP, _, _,
      e, r, _, _, _, _, _, zF, hr, hrs, aj9, hab,
      δ, hδ, F, hFs, hF, hFi, ju, acR, hcover⟩ :=
    M.zWs hg P hP adJ hp hmin
  obtain ⟨D, hD, af9⟩ := adw.qAe
    L (M.qz6 hg P L lP) hpair lP
    (P.cKi adJ).isPreconnected P.dfq.isCompact hh.continuous.continuousOn
    (fun q hq => (acP q hq).eq_of_nhds) e hr hrs zF rfl hab hδ aj9
    F hFs hF hFi ju acR hcover
  refine ⟨D, lP.trans ?_⟩
  congr 1
  ext q
  simp only [mem_iUnion]
  constructor
  · rintro ⟨A, hA, hq⟩
    rwa [af9 A hA] at hq
  · exact fun hq => ⟨D, hD, hq⟩
theorem zVG
    {g : S2 -> E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun p => M.D (f p)) g)
    (hP : P.aIS ((fun p => inner Real (M.v : E3) (M.D (f p))) ''
      {p | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun q => inner Real (M.v : E3) (M.D (f q))) p = 0}))
    (adJ : P.a4M) {p : S2} (hp : p ∈ P.core)
    (hmin : IsLocalMin (fun q => inner Real (M.v : E3) (g q)) p) :
    ∃ F : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      F '' sphere (0 : E3) 1 = range g := by
  obtain ⟨D, lP⟩ := M.zWu hg P hP adJ hp hmin
  exact M.qAf hg P hP D lP
end Poincare.Manifold.kG.ama
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.adw
open Poincare.Geometry.Euclidean
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {v : E3} {g : S2 → E3} {B : Set Real}
def dsx (D : adw v g B) (c : Real) : Set E3 :=
  agE D.avY c D.scale D.aIq D.aBK ''
    ah3 v
private theorem zWm (D : adw v g B)
    (hs : D.scale < 0) (c : Real) {y : E3} (hy : y ∈ D.dsx c) :
    inner Real v y ≤ c := by
  obtain ⟨z, hz, rfl⟩ := hy
  rw [bKP]
  have hnonneg := cUy hz
  nlinarith
theorem zWk
    (D E : adw v g B)
    (hDE : D.center < E.center) (dTe : D.scale < 0) (efm : 0 < E.scale)
    {α β : Real} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (N : Set E3)
    (hN : ∀ y ∈ N, inner Real v y ∈
      Icc (D.center + D.scale * α) (E.center + E.scale * β)) :
    ∃ P : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      (∀ y ∈ N, P y = y) ∧
      P '' (D.dfk α ∪ N ∪ E.dfk β) =
        D.dsx (D.center + D.scale * α) ∪ N ∪
          E.dsx (E.center + E.scale * β) := by
  obtain ⟨_, _, _, _, L, _, _, cvR, _, ed1⟩ :=
    j7H D.avY D.center D.scale D.aIq
      D.aBK hα hα1
  obtain ⟨_, _, _, _, U, _, _, iHz, _, b7a⟩ :=
    j7H E.avY E.center E.scale E.aIq
      E.aBK hβ hβ1
  have igv : L '' D.dfk α = D.dsx (D.center + D.scale * α) := by
    simpa only [dfk, D.range_eq, dsx, ah3] using ed1
  have zWn : U '' E.dfk β = E.dsx (E.center + E.scale * β) := by
    simpa only [dfk, E.range_eq, dsx, ah3] using b7a
  have nW : D.center + D.scale * α < D.center := by nlinarith
  have apz : E.center < E.center + E.scale * β := by nlinarith
  have eVR (y : E3) (hy : D.center + D.scale * α ≤ inner Real v y) : L y = y := by
    apply cvR
    have hn : (inner Real v y - D.center) / D.scale ≤ α := by
      apply (div_le_iff_of_neg dTe).mpr
      linarith
    exact hn.trans (by linarith)
  have mxa (y : E3) (hy : inner Real v y ≤ E.center + E.scale * β) : U y = y := by
    apply iHz
    have hn : (inner Real v y - E.center) / E.scale ≤ β := by
      apply (div_le_iff₀ efm).mpr
      linarith
    exact hn.trans (by linarith)
  have hLN : L '' N = N := image_congr (fun y hy => eVR y (hN y hy).1) |>.trans (image_id _)
  have hUN : U '' N = N := image_congr (fun y hy => mxa y (hN y hy).2) |>.trans (image_id _)
  have hLE : L '' E.dfk β = E.dfk β := by
    apply (image_congr ?_).trans (image_id _)
    intro y hy
    apply eVR
    have hh := (le_div_iff₀ efm).mp hy.2
    linarith
  have hUD : U '' D.dsx (D.center + D.scale * α) =
      D.dsx (D.center + D.scale * α) := by
    apply (image_congr ?_).trans (image_id _)
    intro y hy
    apply mxa
    have hh := zWm D dTe _ hy
    linarith
  refine ⟨L.trans U, ?_, ?_⟩
  · intro y hy
    change U (L y) = y
    rw [eVR y (hN y hy).1, mxa y (hN y hy).2]
  · change (U ∘ L) '' _ = _
    simp only [image_comp, image_union, igv, hLN, hLE, hUD, hUN, zWn]
end Poincare.Manifold.kG.adw
end
end
section
open Set
namespace PoincareMT.aY
theorem aaRQ
    {X γ ρ η : Type*} [Qc X] [Finite γ] [Finite ρ] [Finite η]
    {S B F : Set X} (hFB : F ⊆ B)
    (P : γ → Set X) (rim : ρ → Set X) (old : ρ → γ)
    (a98 : ∀ c, IsClosed (P c)) (bUU : ∀ c, IsConnected (P c))
    (aLv : Pairwise fun c d => Disjoint (P c) (P d))
    (a38 : (⋃ c, P c) = S ∩ B)
    (dtO : ∀ i, IsClosed (rim i)) (cwJ : ∀ i, IsConnected (rim i))
    (cwK : Pairwise fun i j => Disjoint (rim i) (rim j))
    (bG3 : (⋃ i, rim i) = S ∩ F) (hold : ∀ i, rim i ⊆ P (old i))
    (N : η → Set X) (czr : ∀ k, IsClosed (N k))
    (coO : Pairwise fun k l => Disjoint (N k) (N l))
    (bNh : (⋃ k, N k) ∩ B = S ∩ B) (selected : Set η) :
    b3m (⋃ k ∈ selected, N k) B F ≤ b3m S B F := by
  classical
  let := Fintype.ofFinite ρ
  have bDX : (⋃ k, N k) ∩ F = S ∩ F := by
    ext x
    constructor
    · rintro ⟨hx,hxF⟩
      exact ⟨(bNh.subset ⟨hx,hFB hxF⟩).1,hxF⟩
    · rintro ⟨hx,hxF⟩
      exact ⟨(bNh.symm.subset ⟨hx,hFB hxF⟩).1,hxF⟩
  have mMg (i) : rim i ⊆ (⋃ k, N k) ∩ F :=
    (subset_iUnion rim i).trans (bG3.trans bDX.symm).subset
  have kH (i : ρ) : ∃ k, rim i ⊆ N k := by
    obtain ⟨k,hk,_⟩ := (cwJ i).cDW N czr coO
      ((mMg i).trans inter_subset_left)
    exact ⟨k,hk⟩
  choose side kH using kH
  choose point hpoint using fun i => (cwJ i).nonempty
  let C := fun i => connectedComponentIn (N (side i) ∩ B) (point i)
  let label := fun i => (side i,C i)
  let retained := Finset.univ.filter (fun i => side i ∈ selected)
  have f7L (i : ρ) : rim i ⊆ N (side i) ∩ B :=
    fun x hx => ⟨kH i hx,hFB (mMg i hx).2⟩
  have iPM (i : ρ) : C i ⊆ P (old i) := by
    have hconn : IsConnected (C i) := isConnected_connectedComponentIn_iff.mpr (f7L i (hpoint i))
    have hsub : C i ⊆ ⋃ c, P c := by
      intro x hx
      obtain ⟨hxN,hxB⟩ := connectedComponentIn_subset _ _ hx
      exact a38.symm.subset (bNh.subset ⟨mem_iUnion.mpr ⟨side i,hxN⟩,hxB⟩)
    obtain ⟨c,hc,_⟩ := hconn.cDW P a98 aLv hsub
    have heq : c = old i := by
      by_contra hn
      exact disjoint_left.mp (aLv hn) (hc (mem_connectedComponentIn (f7L i (hpoint i))))
        (hold i (hpoint i))
    simpa only [heq] using hc
  have dpR : ∀ i ∈ retained, ∀ j ∈ retained, label i = label j → old i = old j := by
    intro i hi j hj heq
    have hCC : C i = C j := congrArg Prod.snd heq
    by_contra hn
    exact disjoint_left.mp (aLv hn) (hold i (hpoint i))
      (iPM j (hCC ▸ mem_connectedComponentIn (f7L i (hpoint i))))
  have hle := aaR0 Finset.univ retained
    (Finset.filter_subset _ _) old label dpR
  have hret : (retained : Set ρ) = {i | side i ∈ selected} := by ext i; simp [retained]
  have himage : ((retained.image label : Finset (η × Set X)) : Set (η × Set X)) =
      label '' {i | side i ∈ selected} := by rw [Finset.coe_image,hret]
  have hrange : ((Finset.univ.image old : Finset γ) : Set γ) = Set.range old := by simp
  rw [←ncard_coe_finset retained,hret,←ncard_coe_finset (retained.image label),himage,
    Finset.card_univ,←ncard_coe_finset (Finset.univ.image old),hrange] at hle
  rw [qW3 N czr coO hFB rim side point
    dtO cwJ cwK (fun i x hx => ⟨kH i hx,(mMg i hx).2⟩)
    (bG3.trans bDX.symm) hpoint selected,
    kf3 P rim old a98 bUU aLv a38
      dtO cwJ cwK bG3 hold]
  simpa only [Nat.card_eq_fintype_card] using hle
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem aaR9
    (side : Bool → Fin 2) (hne : side false ≠ side true) : Function.Bijective side := by
  constructor
  · intro a b hab
    cases a <;> cases b
    · rfl
    · exact (hne hab).elim
    · exact (hne hab.symm).elim
    · rfl
  · intro a
    by_cases h : a = side false
    · exact ⟨false,h.symm⟩
    refine ⟨true,?_⟩
    have hn : (side false).val ≠ (side true).val := fun h => hne (Fin.ext h)
    have ha : a.val ≠ (side false).val := fun ha => h (Fin.ext ha)
    apply Fin.ext
    omega
theorem uY.qWZ
    {X ι κ : Type*} [Qc X]
    {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
    (P : uY e R j) (S : κ → Set X) (i : κ)
    (hS : Pairwise fun a b => Disjoint (S a) (S b))
    (ret : Bool → Set X) (hret : ∀ b, ret b ⊆ S i)
    (dXt : Disjoint (ret true) (ret false))
    (kS : ∀ b, ret b ∩ P.wR = P.aw0 b)
    (kO : MapsTo P.map (closedBall (0 : V2) 1 ×ˢ Icc (-1 : ℝ) 1)
      (⋃ k : {k : κ // k ≠ i}, S k.val)ᶜ) :
    Pairwise fun a b : ({k : κ // k ≠ i} ⊕ Bool) =>
      Disjoint (Sum.elim (fun k : {k : κ // k ≠ i} => S k.val)
        (fun b => ret b ∪ P.adB b) a)
        (Sum.elim (fun k : {k : κ // k ≠ i} => S k.val)
          (fun b => ret b ∪ P.adB b) b) := by
  have coM (b : Bool) : P.adB b ⊆ P.wR := by
    apply Subset.trans _ P.b7y
    rw [P.aZb]
    cases b
    · exact subset_union_left
    · exact subset_union_right
  have e1D : Disjoint (P.adB true) (P.adB false) := P.dXq true
  have qW7 (b : Bool) : Disjoint (ret b) (P.adB (!b)) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp (P.dXq b)
      (P.cwi b ((kS b).subset ⟨hx,coM (!b) hy⟩)) hy
  have f6d : Disjoint (ret true ∪ P.adB true) (ret false ∪ P.adB false) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨dXt,qW7 true⟩,
      disjoint_union_right.mpr ⟨(qW7 false).symm,e1D⟩⟩
  have abZ (a : {k : κ // k ≠ i}) (b : Bool) :
      Disjoint (S a.val) (ret b ∪ P.adB b) := by
    apply disjoint_union_right.mpr
    refine ⟨(hS a.property).mono_right (hret b),?_⟩
    apply disjoint_left.mpr
    rintro x hx ⟨z,hz,rfl⟩
    exact kO (uY.b7z b hz) (mem_iUnion.mpr ⟨a,hx⟩)
  intro a b hab
  cases a with
  | inl a =>
    cases b with
    | inl b => exact hS (fun h => hab (congrArg Sum.inl (Subtype.ext h)))
    | inr b => exact abZ a b
  | inr a =>
    cases b with
    | inl b => exact (abZ b a).symm
    | inr b =>
      cases a <;> cases b
      · exact (hab rfl).elim
      · exact f6d.symm
      · exact f6d
      · exact (hab rfl).elim
theorem uY.aaRK
    {X E ι κ ρ : Type*} [TopologicalSpace X] [T2Space X] [Finite κ] [Finite ρ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
    (P : uY e R j)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {g : E → X} (hg : e5 e g K.space) (hgi : InjOn g K.space)
    {T : Set E} (hTK : T ⊆ K.space) {F : Set X}
    (hFT : F ⊆ g '' T) (ayo : Disjoint F (interior (g '' T)))
    (S : κ → Set X) (i : κ) (aNE : ∀ k, IsClosed (S k))
    (aP4 : Pairwise fun a b => Disjoint (S a) (S b))
    (hSK : ∀ k, S k ⊆ g '' K.space)
    (V : Fin 2 → Set X)
    (ret : Bool → Set X) (hret : ∀ b, ret b ⊆ S i)
    (dXt : Disjoint (ret true) (ret false))
    (kS : ∀ b, ret b ∩ P.wR = P.aw0 b)
    (caps : ∀ b, oG e (ret b ∪ P.adB b))
    (bLk : MapsTo P.map (closedBall (0 : V2) 1 ×ˢ Icc (-1 : ℝ) 1) (interior (g '' T)))
    (bWL : MapsTo P.map (closedBall (0 : V2) 1 ×ˢ Icc (-1 : ℝ) 1)
      (⋃ k : {k : κ // k ≠ i}, S k.val)ᶜ)
    (side : Bool → Fin 2) (kH : side false ≠ side true)
    (aeF : ∀ b : Bool,
      let raw := V (side b) ∪ (j '' closedBall (0 : V2) 1)
      let separated := ret b ∪ P.adB b
      let A := K.space ∩ g ⁻¹' raw
      let B := K.space ∩ g ⁻¹' separated
      g '' A = raw ∧ g '' B = separated ∧
        ∃ h : E → E, EqOn h id (A \ g ⁻¹' interior (g '' T)) ∧
          ∃ G : (A ∩ T : Set E) ≃ₜ (B ∩ T : Set E),
            ∀ x : (A ∩ T : Set E), (G x : E) = h x)
    (rim : ρ → Set X) (cMa : ρ → ({k : κ // k ≠ i} ⊕ Fin 2)) (point : ρ → X)
    (dtO : ∀ a, IsClosed (rim a)) (cwJ : ∀ a, IsConnected (rim a))
    (cwK : Pairwise fun a b => Disjoint (rim a) (rim b))
    (bG3 : (⋃ a, rim a) = (⋃ k, S k) ∩ F)
    (cVC : ∀ a, rim a ⊆ Sum.elim (fun k : {k : κ // k ≠ i} => S k.val) V (cMa a))
    (hpoint : ∀ a, point a ∈ rim a)
    (aaSa : ∀ selected : Set ({k : κ // k ≠ i} ⊕ Fin 2),
      let raw := Sum.elim (fun k : {k : κ // k ≠ i} => S k.val)
        (fun a => V a ∪ (j '' closedBall (0 : V2) 1))
      {a | cMa a ∈ selected}.ncard -
        ((fun a => (cMa a,connectedComponentIn (raw (cMa a) ∩ (g '' T)) (point a))) ''
          {a | cMa a ∈ selected}).ncard < b3m (⋃ k, S k) (g '' T) F) :
    ∀ selected : Set ({k : κ // k ≠ i} ⊕ Bool),
      b3m
        (⋃ a ∈ selected, Sum.elim (fun k : {k : κ // k ≠ i} => S k.val)
          (fun b => ret b ∪ P.adB b) a) (g '' T) F <
        b3m (⋃ k, S k) (g '' T) F := by
  classical
  let τ : ({k : κ // k ≠ i} ⊕ Bool) ≃ ({k : κ // k ≠ i} ⊕ Fin 2) :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.ofBijective side (aaR9 side kH))
  let bcM := fun a => τ.symm (cMa a)
  let fXX := Sum.elim (fun k : {k : κ // k ≠ i} => S k.val)
    (fun a => V a ∪ (j '' closedBall (0 : V2) 1))
  let raw := Sum.elim (fun k : {k : κ // k ≠ i} => S k.val)
    (fun b => V (side b) ∪ (j '' closedBall (0 : V2) 1))
  let separated := Sum.elim (fun k : {k : κ // k ≠ i} => S k.val)
    (fun b => ret b ∪ P.adB b)
  let A := fun a => K.space ∩ g ⁻¹' raw a
  let B := fun a => K.space ∩ g ⁻¹' separated a
  have aaSb (a) : raw a = fXX (τ a) := by cases a <;> rfl
  have kf6 (a : ρ) : raw (bcM a) = fXX (cMa a) := by
    rw [aaSb]
    exact congrArg fXX (τ.apply_symm_apply _)
  have gnm (a : ρ) : rim a ⊆ F :=
    ((subset_iUnion rim a).trans bG3.subset).trans inter_subset_right
  have qW8 (a : ρ) : rim a ⊆ raw (bcM a) := by
    rw [kf6]
    intro x hx
    have h := cVC a hx
    cases hsa : cMa a with
    | inl k => simpa only [hsa,Sum.elim_inl,fXX] using h
    | inr b => exact Or.inl (by simpa only [hsa,Sum.elim_inr] using h)
  have dtE (a) : g '' A a = raw a := by
    cases a with
    | inl k =>
      change g '' (K.space ∩ g ⁻¹' S k.val) = S k.val
      rw [image_inter_preimage,inter_eq_right.mpr (hSK k.val)]
    | inr b => exact (aeF b).1
  have a8c (a) : g '' B a = separated a := by
    cases a with
    | inl k =>
      change g '' (K.space ∩ g ⁻¹' S k.val) = S k.val
      rw [image_inter_preimage,inter_eq_right.mpr (hSK k.val)]
    | inr b => exact (aeF b).2.1
  choose f hf G hG using fun b => (aeF b).2.2
  let maps := Sum.elim (fun _ : {k : κ // k ≠ i} => id) f
  let H : ∀ a, (A a ∩ T : Set E) ≃ₜ (B a ∩ T : Set E) := fun a => by
    cases a with
    | inl k => exact Homeomorph.refl _
    | inr b => exact G b
  have hH (a) (x : (A a ∩ T : Set E)) : (H a x : E) = maps a x := by
    cases a with
    | inl k => rfl
    | inr b => exact hG b x
  have hmaps (a) : EqOn (maps a) id (A a \ g ⁻¹' interior (g '' T)) := by
    cases a with
    | inl k => exact fun _ _ => rfl
    | inr b => exact hf b
  have aaSc (a) : raw a ∩ F ⊆ separated a := by
    rintro x ⟨hx,hxF⟩
    obtain ⟨z,hz,hzx⟩ := (dtE a).symm.subset hx
    obtain ⟨w,hw,hwx⟩ := hFT hxF
    have hzw : z = w := hgi hz.1 (hTK hw) (hzx.trans hwx.symm)
    have hzT : z ∈ T := hzw.symm ▸ hw
    have hfix : maps a z = z := hmaps a ⟨hz,fun hn => disjoint_left.mp ayo hxF (hzx ▸ hn)⟩
    have hzB := (H a ⟨z,hz,hzT⟩).property.1
    rw [hH,hfix] at hzB
    exact (a8c a).subset ⟨z,hzB,hzx⟩
  have mMi (a : ρ) : rim a ⊆ separated (bcM a) ∩ F := fun x hx =>
    ⟨aaSc _ ⟨qW8 a hx,gnm a hx⟩,gnm a hx⟩
  have aaSd : (⋃ a, rim a) = (⋃ a, separated a) ∩ F := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨a,ha⟩ := mem_iUnion.mp hx
      exact ⟨mem_iUnion.mpr ⟨bcM a,(mMi a ha).1⟩,(mMi a ha).2⟩
    · rintro x ⟨hx,hxF⟩
      obtain ⟨a,ha⟩ := mem_iUnion.mp hx
      apply bG3.symm.subset
      refine ⟨?_,hxF⟩
      cases a with
      | inl k => exact mem_iUnion.mpr ⟨k.val,ha⟩
      | inr b =>
        rcases ha with gFh | ⟨z,hz,hzx⟩
        · exact mem_iUnion.mpr ⟨i,hret b gFh⟩
        · exact (disjoint_left.mp ayo hxF
            (hzx ▸ bLk (uY.b7z b hz))).elim
  have f7M (a) : IsClosed (separated a) := by
    cases a with
    | inl k => exact aNE k.val
    | inr b => exact (caps b).isCompact.isClosed
  have f6d : Pairwise fun a b => Disjoint (separated a) (separated b) :=
    P.qWZ S i aP4 ret hret dXt kS bWL
  intro selected
  let kept : Set ρ := {a | bcM a ∈ selected}
  have qW9 := aaR4
    K hK hg hgi A B (fun _ => inter_subset_left) (fun _ => inter_subset_left) hTK H maps hH hmaps
    bcM point
    (fun a => ⟨(dtE _).symm.subset (qW8 a (hpoint a)),hFT (gnm a (hpoint a))⟩)
    (fun a => fun hn => disjoint_left.mp ayo (gnm a (hpoint a)) hn) selected
  simp only [dtE,a8c] at qW9
  have ae8 := qW3 separated f7M f6d hFT
    rim bcM point dtO cwJ cwK mMi aaSd hpoint selected
  have gSx : {a | cMa a ∈ τ '' selected} = kept := by
    ext a
    constructor
    · rintro ⟨b,hb,hba⟩
      change τ.symm (cMa a) ∈ selected
      rw [←hba,τ.symm_apply_apply]
      exact hb
    · intro ha
      exact ⟨bcM a,ha,τ.apply_symm_apply _⟩
  let kf7 := fun a => (bcM a,connectedComponentIn (raw (bcM a) ∩ (g '' T)) (point a))
  let bD5 := fun a => (cMa a,connectedComponentIn (fXX (cMa a) ∩ (g '' T)) (point a))
  let mMj : ({k : κ // k ≠ i} ⊕ Bool) × Set X → ({k : κ // k ≠ i} ⊕ Fin 2) × Set X :=
    fun z => (τ z.1,z.2)
  have aaSe : Function.Injective mMj := by
    intro x y hxy
    have hs : x.1 = y.1 := τ.injective (congrArg Prod.fst hxy)
    have hc : x.2 = y.2 := congrArg
      (fun z : ({k : κ // k ≠ i} ⊕ Fin 2) × Set X => z.2) hxy
    exact Prod.ext hs hc
  have apo (a : ρ) : mMj (kf7 a) = bD5 a := by
    apply Prod.ext (τ.apply_symm_apply _)
    exact congrArg (fun U => connectedComponentIn (U ∩ (g '' T)) (point a)) (kf6 a)
  have mMk : (bD5 '' kept).ncard = (kf7 '' kept).ncard := by
    have h := ncard_image_of_injective (kf7 '' kept) aaSe
    rw [←image_comp,show mMj ∘ kf7 = bD5 from funext apo] at h
    exact h
  have hstrict := aaSa (τ '' selected)
  dsimp only at hstrict
  rw [gSx] at hstrict
  change kept.ncard - (bD5 '' kept).ncard < _ at hstrict
  rw [mMk] at hstrict
  rw [ae8,←qW9]
  exact hstrict
end PoincareMT.aY
end
section
open Set Geometry Topology
namespace Geometry
theorem e5.acGY
    {E V X ι κ : Type*} [Qb E] [Qd ℝ E]
    [Qb V] [Qd ℝ V] [Qc X] [Finite ι]
    {d : κ → Qa X V} {f : E → X}
    (S : ι → Set E) (hclosed : ∀ i, IsClosed (S i))
    (hdisjoint : Pairwise fun i j => Disjoint (S i) (S j))
    (hf : ∀ i, e5 d f (S i)) :
    e5 d f (⋃ i, S i) := by
  classical
  refine ⟨(locallyFinite_of_finite S).continuousOn_iUnion hclosed
    (fun i => (hf i).continuousOn), ?_⟩
  intro x
  obtain ⟨i, hxi⟩ := mem_iUnion.mp x.property
  obtain ⟨j, K, V, hK, hKS, hV, hxV, hVK, htarget, oA⟩ :=
    (hf i).coordinates ⟨x, hxi⟩
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.mp hV
  let R : Set E := ⋃ k : {k : ι // k ≠ i}, S k
  have hR : IsClosed R := isClosed_iUnion_of_finite fun k => hclosed k
  have xQ : (x : E) ∈ O := by
    change (⟨x, hxi⟩ : S i) ∈ Subtype.val ⁻¹' O
    rw [hOV]
    exact hxV
  have hxR : (x : E) ∉ R := by
    intro hx
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
    exact Set.disjoint_left.mp (hdisjoint k.property) hxk hxi
  refine ⟨j, K, (Subtype.val : (⋃ i, S i) → E) ⁻¹' (O ∩ Rᶜ),
    hK, hKS.trans (subset_iUnion S i),
    (hO.inter hR.isOpen_compl).preimage continuous_subtype_val, ⟨xQ, hxR⟩,
    ?_, htarget, oA⟩
  rintro y ⟨z, hz, rfl⟩
  have hzi : (z : E) ∈ S i := by
    obtain ⟨k, hzk⟩ := mem_iUnion.mp z.property
    by_cases hki : k = i
    · simpa only [hki] using hzk
    · exact False.elim (hz.2 (mem_iUnion.mpr ⟨⟨k, hki⟩, hzk⟩))
  have hzV : (⟨z, hzi⟩ : S i) ∈ V := by
    rw [← hOV]
    exact hz.1
  exact hVK ⟨⟨z, hzi⟩, hzV, rfl⟩
end Geometry
namespace PoincareMT.aY.dKg
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
variable {E ι : Type*} [Qb E] [Qd ℝ E]
  [Finite ι]
  (J : SimplicialComplex ℝ E) (K : ι → SimplicialComplex ℝ E)
  (hcover : (⋃ i, (K i).space) = J.space)
def diq (i : ι) : C((K i).space, J.space) :=
  ⟨fun x => ⟨x, hcover ▸ mem_iUnion.mpr ⟨i, x.property⟩⟩,
    continuous_subtype_val.subtype_mk _⟩
omit [Finite ι] in
@[simp] theorem afBH (i : ι) (x : (K i).space) :
    (diq J K hcover i x : E) = x := rfl
theorem acGO
    (hJ : J.faces.Finite) (hK : ∀ i, (K i).faces.Finite)
    (hdisjoint : Pairwise fun i j => Disjoint (K i).space (K j).space)
    {κ : Type*} (d : κ → Qa X0 (Fin 3 → ℝ))
    (theta : C0) (f : C(J.space, C0 × C0))
    (g : ∀ i, C((K i).space, C0 × C0)) (hg : ∀ i, IsCoveringMap (g i))
    (H : ∀ i, (f.comp (diq J K hcover i)).Homotopy (g i))
    (hPL : ∀ i, e5 d
      (cM1 (K i) (g i) theta) (K i).space) :
    ∃ G : C(J.space, C0 × C0), IsCoveringMap G ∧
      e5 d (cM1 J G theta) J.space ∧
      (∀ i (x : (K i).space), G (diq J K hcover i x) = g i x) ∧
      ∃ L : f.Homotopy G, ∀ t i (x : (K i).space),
        L (t, diq J K hcover i x) = H i (t, x) := by
  classical
  let : CompactSpace J.space := isCompact_iff_compactSpace.mp (J.adC hJ)
  let S : ι → Set J.space := fun i => Subtype.val ⁻¹' (K i).space
  have aNE (i : ι) : IsClosed (S i) :=
    (K i).adC (hK i) |>.isClosed.preimage continuous_subtype_val
  have dZS : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    exact (hdisjoint hij).preimage Subtype.val
  have cwA : (⋃ i, S i) = univ := by
    apply eq_univ_of_forall
    intro x
    have hx : (x : E) ∈ ⋃ i, (K i).space := hcover.symm ▸ x.property
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, hi⟩
  let e (i : ι) : S i ≃ₜ (K i).space :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨diq J K hcover i x, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let g' (i : ι) : C(S i, C0 × C0) := (g i).comp ⟨e i, (e i).continuous⟩
  have hg' (i : ι) : IsCoveringMap (g' i) := (hg i).comp_homeomorph (e i)
  let H' (i : ι) : (f.restrict (S i)).Homotopy (g' i) :=
    (H i).compContinuousMap ⟨e i, (e i).continuous⟩
  obtain ⟨G, eAH, hG, L, hL⟩ :=
    acGT S aNE dZS cwA f g' hg' H'
  have axV (i : ι) (x : (K i).space) :
      G (diq J K hcover i x) = g i x := by
    have hv := hG i ((e i).symm x)
    change G (diq J K hcover i x) = g i (e i ((e i).symm x)) at hv
    simpa only [Homeomorph.apply_symm_apply] using hv
  have oL : e5 d (cM1 J G theta) J.space := by
    rw [← hcover]
    apply e5.acGY (fun i => (K i).space)
      (fun i => (K i).adC (hK i) |>.isClosed) hdisjoint
    intro i
    apply (hPL i).congr
    intro x hx
    have hxJ : x ∈ J.space := hcover ▸ mem_iUnion.mpr ⟨i, hx⟩
    simp only [cM1, dif_pos hx, dif_pos hxJ]
    exact congrArg (fun z => (afz.trans
      ahg).symm (z, theta)) (axV i ⟨x, hx⟩).symm
  refine ⟨G, eAH, oL, axV, L, ?_⟩
  intro t i x
  have hv := hL t i ((e i).symm x)
  change L (t, diq J K hcover i x) = H i (t, e i ((e i).symm x)) at hv
  simpa only [Homeomorph.apply_symm_apply] using hv
end PoincareMT.aY.dKg
end
section
open Geometry
namespace PoincareMT.aY
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "Q0" => afz.trans ahg
theorem acGN
    {E κ : Type*} [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {d : κ → Qa X0 (Fin 3 → ℝ)}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (J : SimplicialComplex ℝ E) (h : (C0 × C0) ≃ₜ J.space)
    (theta : C0) (f : C(J.space, C0 × C0))
    (hf : Function.Injective (FundamentalGroup.map f (h 0)))
    (u7 : e5 d
      (cM1 J ⟨h.symm, h.symm.continuous⟩ theta) J.space) :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℤ) (g : C(J.space, C0 × C0)),
      A.det ≠ 0 ∧ IsCoveringMap g ∧
      (∀ x, g x = buA.cFm (4 * (16 : ℝ)) A
        (f (h 0)) (h.symm x)) ∧
      Nonempty (f.HomotopyRel g {h 0}) ∧
      e5 d (cM1 J g theta) J.space := by
  classical
  obtain ⟨A, g, hA, hg, oA, H⟩ :=
    acGW (4 * (16 : ℝ)) (by norm_num) h f hf
  refine ⟨A, g, hA, hg, oA, H, ?_⟩
  apply (hd.acG2 A (f (h 0)) u7).congr
  intro x hx
  simp only [Function.comp_apply, cM1, dif_pos hx]
  apply (Q0).injective
  rw [buA.rE4]
  simp only [Homeomorph.apply_symm_apply]
  exact Prod.ext (oA ⟨x, hx⟩).symm rfl
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "p" => (4 * (16 : ℝ))
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
theorem ab2W
    {E κ : Type*} [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {d : κ → Qa X0 (Fin 3 → ℝ)}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    (u : ℝ × ℝ → E) (hu : fF u (Icc 0 p ×ˢ Icc 0 p))
    (himage : u '' (Icc 0 p ×ˢ Icc 0 p) = J.space)
    (abD : ∀ z w : aqa.Square p,
      u (z.1, z.2) = u (w.1, w.2) ↔
        aqa.projection p z = aqa.projection p w) :
    ∃ h : (C0 × C0) ≃ₜ J.space,
      (∀ z : aqa.Square p,
        (h (aqa.projection p z) : E) = u (z.1, z.2)) ∧
      ∀ theta : C0, e5 d
        (cM1 J ⟨h.symm, h.symm.continuous⟩ theta) J.space := by
  classical
  let v : aqa.Square p → ℝ × ℝ := fun z => (z.1, z.2)
  have hv : Continuous v := continuous_subtype_val.prodMap continuous_subtype_val
  have hvS (z : aqa.Square p) : v z ∈ Icc 0 p ×ˢ Icc 0 p :=
    ⟨z.1.property, z.2.property⟩
  let f : C(aqa.Square p, J.space) :=
    ⟨fun z => ⟨u (v z), himage.subset ⟨v z, hvS z, rfl⟩⟩,
      (hu.continuousOn.comp_continuous hv hvS).subtype_mk _⟩
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨z, hz, he⟩ := himage.symm.subset x.property
    exact ⟨(⟨z.1, hz.1⟩, ⟨z.2, hz.2⟩), Subtype.ext he⟩
  have acGU (z w : aqa.Square p) :
      f z = f w ↔ Relation.EqvGen (aqa.dvv p) z w := by
    rw [← aqa.eED]
    exact Subtype.ext_iff.trans (abD z w)
  obtain ⟨h, hval⟩ := aqa.rwA p f hsurj acGU
  refine ⟨h, fun z => congrArg Subtype.val (hval z), ?_⟩
  intro theta
  let F := cM1 J ⟨h.symm, h.symm.continuous⟩ theta
  have hF : Qe F J.space := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hh : Continuous (fun x : J.space => (Q0).symm (h.symm x, theta)) :=
      (Q0).symm.continuous.comp (h.symm.continuous.prodMk continuous_const)
    exact hh.congr (fun x => by simp [F, cM1])
  apply aqa.achD p d hd.domain.cover hd.domain.compatible J hJ
    u hu himage (fun z w he => (abD z w).mp he) F hF
  obtain ⟨t, ht, a2E⟩ := AddCircle.eq_coe_Ico theta
  have hball := (aa2 (by norm_num : (0 : ℝ) < p)).prod
    (aa2 (by norm_num : (0 : ℝ) < p))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hball
  let a : (ℝ × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ) :=
    (ContinuousAffineMap.id ℝ (ℝ × ℝ)).prod (ContinuousAffineMap.const ℝ (ℝ × ℝ) t)
  have ha : fF a K.space :=
    (K.wY a).afb hK
  have aFg : MapsTo a K.space ((Icc 0 p ×ˢ Icc 0 p) ×ˢ Icc 0 p) :=
    fun z hz => ⟨hKs.subset hz, ht.1, ht.2.le⟩
  have hPL := hd.ab0U.afH K hK ha aFg
  rw [← hKs]
  apply hPL.congr
  intro z hz
  have hzS := hKs.subset hz
  let w : aqa.Square p := (⟨z.1, hzS.1⟩, ⟨z.2, hzS.2⟩)
  have hzu : u z ∈ J.space := himage.subset ⟨z, hzS, rfl⟩
  have acGV : h.symm ⟨u z, hzu⟩ = aqa.projection p w := by
    apply h.injective
    rw [h.apply_symm_apply, hval]
    rfl
  simp only [Function.comp_apply, F, cM1, dif_pos hzu,
    ContinuousMap.coe_mk, acGV]
  apply (Q0).injective
  rw [Homeomorph.apply_symm_apply]
  change (((z.1 : C0), (z.2 : C0)), (t : C0)) = _
  exact Prod.ext rfl a2E
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qc X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  {T : aoJ e R j}
structure ab0x (F : fyj T)
    (s : Finset (T.index → ℝ × V3)) where
  endpoint : Bool → (T.index → ℝ × V3)
  distinct : endpoint false ≠ endpoint true
  base : c8 ℝ (T.ad3 s ∩ (T.marked 2).space)
    {endpoint false, endpoint true}
  fwT : T.ak6 s ∩ (T.marked 2).space = {endpoint false, endpoint true}
  fiber : Bool → ℝ → (T.index → ℝ × V3)
  afd : ∀ i, fF (fiber i) I
  injective : ∀ i, InjOn (fiber i) I
  central : ∀ i, fiber i 0 = endpoint i
  image_subset : ∀ i, fiber i '' I ⊆ T.ak6 s
  disjoint : Disjoint (fiber false '' I) (fiber true '' I)
  positive : ∀ i, ∀ p : (T.marked 2).vertices,
    (p : T.index → ℝ × V3) ∈ s → ∀ r ∈ I, 0 ≤ T.height p (fiber i r) ↔ 0 ≤ r
  negative : ∀ i, ∀ p : (T.marked 2).vertices,
    (p : T.index → ℝ × V3) ∈ s → ∀ r ∈ I, T.height p (fiber i r) ≤ 0 ↔ r ≤ 0
  coface : ∀ t ∈ (T.marked 2).faces, t.card = 3 → s ⊆ t →
    ∃ i, endpoint i = t.centroid ℝ id ∧ EqOn (fiber i) (F.map t) I
  boundary : s ∈ (T.marked 1).faces → ∃ i, endpoint i = s.centroid ℝ id ∧
    fiber i '' I = T.ad3 s ∩ (T.marked 1).space
private theorem rp3
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hcard : s.card = 2) {x y : T.index → ℝ × V3} (hxy : x ≠ y)
    (hx : x ∈ T.ak6 s ∩ (T.marked 2).space)
    (hy : y ∈ T.ak6 s ∩ (T.marked 2).space) :
    c8 ℝ (T.ad3 s ∩ (T.marked 2).space) {x, y} ∧
      T.ak6 s ∩ (T.marked 2).space = {x, y} := by
  obtain ⟨a, z, _, hB, hQ⟩ := T.gbp hs hcard
  have hx' := hQ.subset hx
  have hy' := hQ.subset hy
  have he : ({x, y} : Set (T.index → ℝ × V3)) = {a, z} := by
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact False.elim (hxy rfl)
    · rfl
    · exact pair_comm _ _
    · exact False.elim (hxy rfl)
  exact ⟨he.symm ▸ hB, hQ.trans he.symm⟩
theorem fyj.iWJ [T2Space X]
    (F : fyj T)
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hcard : s.card = 2) : Nonempty (ab0x F s) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
  have htri {t : Finset (T.index → ℝ × V3)} (_ht : t ∈ (T.marked 2).faces)
      (htc : t.card = 3) (hst : s ⊆ t) : T.ad3 t ⊆ T.ak6 s := by
    apply T.eiS hs
    refine hst.ssubset_of_ne ?_
    intro he
    have hc := congrArg Finset.card he
    omega
  have hcenter {t : Finset (T.index → ℝ × V3)} (ht : t ∈ (T.marked 2).faces)
      (htc : t.card = 3) (hst : s ⊆ t) :
      t.centroid ℝ id ∈ T.ak6 s ∩ (T.marked 2).space := by
    have hx := (T.duR ht htc).symm.subset
      (show t.centroid ℝ id ∈ ({t.centroid ℝ id} : Set (T.index → ℝ × V3)) from rfl)
    exact ⟨htri ht htc hst hx.1, hx.2⟩
  by_cases hsB : s ∈ (T.marked 1).faces
  · obtain ⟨t, ht, hst, htc, hunique⟩ := T.iWO hs hcard
      ((T.gX4 hs).mp hsB)
    obtain ⟨B, hB, hiB, cUu, h0B, cAe, gbq⟩ :=
      T.iWH hs hcard hsB
    have hcs : s.centroid ℝ id ∈
        (T.ad3 s ∩ (T.marked 2).space) ∩ (T.marked 1).space :=
      (T.duT hs hcard hsB).symm.subset rfl
    have iWP : s.centroid ℝ id ∈ T.ak6 s ∩ (T.marked 2).space :=
      ⟨Or.inr ⟨hcs.1.1.1, hcs.2⟩, hcs.1.2⟩
    have hne : s.centroid ℝ id ≠ t.centroid ℝ id := by
      intro he
      have heq : (⟨s, hs⟩ : (T.marked 2).faces) = ⟨t, ht⟩ :=
        (T.marked 2).aGt he
      have hc := congrArg (fun a : (T.marked 2).faces => a.val.card) heq
      change s.card = t.card at hc
      omega
    obtain ⟨hbase, lW⟩ := rp3 hs hcard hne
      iWP (hcenter ht htc hst)
    let a : Bool → (T.index → ℝ × V3) :=
      fun i => if i then t.centroid ℝ id else s.centroid ℝ id
    let g : Bool → ℝ → (T.index → ℝ × V3) := fun i => if i then F.map t else B
    refine ⟨⟨a, hne, hbase, lW, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro i
      cases i
      · exact hB
      · exact F.afd t ht htc
    · intro i
      cases i
      · exact hiB
      · exact F.injective t ht htc
    · intro i
      cases i
      · exact h0B
      · exact F.central t ht htc
    · intro i
      cases i
      · intro x hx
        have hxB := cUu.subset hx
        exact Or.inr ⟨hxB.1.1, hxB.2⟩
      · exact (F.image_eq t ht htc).subset.trans (htri ht htc hst)
    · change Disjoint (B '' I) (F.map t '' I)
      rw [cUu, F.image_eq t ht htc]
      exact disjoint_left.mpr (fun _ hx hy =>
        (T.iWw ht htc).subset ⟨hy, hx.2⟩)
    · intro i p hp r hr
      cases i
      · exact cAe p hp r hr
      · exact F.positive t ht htc p (hst hp) r hr
    · intro i p hp r hr
      cases i
      · exact gbq p hp r hr
      · exact F.negative t ht htc p (hst hp) r hr
    · intro u hu huc hsu
      have he := hunique u hu hsu huc
      subst u
      exact ⟨true, rfl, fun _ _ => rfl⟩
    · intro _
      exact ⟨false, rfl, cUu⟩
  · have hsQ : s ∉ (T.marked 3).faces :=
      fun h => hsB ((T.gX4 hs).mpr h)
    obtain ⟨t, ht, u, hu, hst, hsu, htc, huc, htu, k9⟩ :=
      T.iWQ hs hcard hsQ
    have hne : t.centroid ℝ id ≠ u.centroid ℝ id := by
      intro he
      have heq : (⟨t, ht⟩ : (T.marked 2).faces) = ⟨u, hu⟩ :=
        (T.marked 2).aGt he
      exact htu (congrArg Subtype.val heq)
    obtain ⟨hbase, lW⟩ := rp3 hs hcard hne
      (hcenter ht htc hst) (hcenter hu huc hsu)
    have iWR : t ∪ u ∉ (T.marked 2).faces := by
      intro n8
      have aq1 := T.cE2 n8
      have het : t = t ∪ u :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
      have heu : u = t ∪ u :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
      exact htu (het.trans heu.symm)
    have hdis : Disjoint (T.ad3 t) (T.ad3 u) := by
      apply disjoint_iff_inter_eq_empty.mpr
      rw [T.duU]
      apply T.gbY
        (((T.marked 2).nonempty_of_mem_faces ht).mono Finset.subset_union_left) ?_ iWR
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (T.marked 2).ala ht hx
      · exact (T.marked 2).ala hu hx
    let a : Bool → (T.index → ℝ × V3) :=
      fun i => if i then u.centroid ℝ id else t.centroid ℝ id
    let g : Bool → ℝ → (T.index → ℝ × V3) := fun i => if i then F.map u else F.map t
    refine ⟨⟨a, hne, hbase, lW, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro i
      cases i
      · exact F.afd t ht htc
      · exact F.afd u hu huc
    · intro i
      cases i
      · exact F.injective t ht htc
      · exact F.injective u hu huc
    · intro i
      cases i
      · exact F.central t ht htc
      · exact F.central u hu huc
    · intro i
      cases i
      · exact (F.image_eq t ht htc).subset.trans (htri ht htc hst)
      · exact (F.image_eq u hu huc).subset.trans (htri hu huc hsu)
    · change Disjoint (F.map t '' I) (F.map u '' I)
      rwa [F.image_eq t ht htc, F.image_eq u hu huc]
    · intro i p hp r hr
      cases i
      · exact F.positive t ht htc p (hst hp) r hr
      · exact F.positive u hu huc p (hsu hp) r hr
    · intro i p hp r hr
      cases i
      · exact F.negative t ht htc p (hst hp) r hr
      · exact F.negative u hu huc p (hsu hp) r hr
    · intro v hv hvc hsv
      rcases k9 v hv hsv hvc with rfl | rfl
      · exact ⟨false, rfl, fun _ _ => rfl⟩
      · exact ⟨true, rfl, fun _ _ => rfl⟩
    · exact fun h => False.elim (hsB h)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Vcoord" => ((Fin 0 ⊕ Fin 3) → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
private instance : Fact (0 < p) := ⟨by norm_num⟩
noncomputable def c54 (theta : ℝ) : C(X0, X0) :=
  ⟨fun y => (Q0).symm (((Q0 y).1.1, (theta : C0)), (Q0 y).2),
    (Q0).symm.continuous.comp
      (((Q0).continuous.fst.fst.prodMk continuous_const).prodMk (Q0).continuous.snd)⟩
theorem i1j (theta : ℝ) (y : X0) :
    Q0 (c54 theta y) =
      (((Q0 y).1.1, (theta : C0)), (Q0 y).2) :=
  (Q0).apply_symm_apply _
theorem aex.rth
    {E κ : Type*} [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (theta : ℝ) {Y : E → X0} {S : Set E} (hY : e5 d Y S) :
    e5 d (c54 theta ∘ Y) S := by
  classical
  let m : Vcoord →L[ℝ] Vcoord := ContinuousLinearMap.pi fun j =>
    if j = Sum.inr (1 : Fin 3) then 0 else ContinuousLinearMap.proj j
  let v : Vcoord := fun j => if j = Sum.inr (1 : Fin 3) then theta else 0
  let a : Vcoord →ᴬ[ℝ] Vcoord := m.toContinuousAffineMap + ContinuousAffineMap.const ℝ Vcoord v
  apply hd.naH
    (c54 theta) a _ hY
  intro z
  apply (Q0).injective
  rw [i1j]
  change (((z (Sum.inr 0) : C0), (theta : C0)), (z (Sum.inr 2) : C0)) =
    ((((a z) (Sum.inr 0) : C0), ((a z) (Sum.inr 1) : C0)), ((a z) (Sum.inr 2) : C0))
  simp [a, m, v]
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
theorem aa8.rsi
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    (w : C(X0, ℝ))
    (blT : ∀ i, k7 (w ∘ (e i).symm) (e i).target)
    {B : Set X0} (ara : ∀ x ∈ B, w x = 0) :
    ∃ psi : C(H0, H0),
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      rG psi = rG phi ∧
      wM psi = wM phi ∧
      (∀ x, aau psi x = aau phi x + (w x : C0)) ∧
      ∃ G : (q5 phi).HomotopyRel (q5 psi) B,
        ∀ t x, Q0 (G (t, x)) =
          (((Q0 (q5 phi x)).1.1 + (((t : ℝ) * w x : ℝ) : C0),
            (Q0 (q5 phi x)).1.2), (Q0 (q5 phi x)).2) := by
  let W : C(X0, V3) := ⟨fun x => ![w x, 0, 0], by
    apply continuous_pi
    intro k
    fin_cases k
    · exact w.continuous
    · exact continuous_const
    · exact continuous_const⟩
  have cU5 (i : ι) : k7 (W ∘ (e i).symm) (e i).target := by
    apply k7.pi (e i).open_target
    intro k
    fin_cases k
    · exact blT i
    · exact adV (ContinuousAffineMap.const ℝ V3 (0 : ℝ)) (e i).open_target
    · exact adV (ContinuousAffineMap.const ℝ V3 (0 : ℝ)) (e i).open_target
  have aRb (x : X0) (hx : x ∈ B) : W x = 0 := by
    change ![w x, 0, 0] = 0
    rw [ara x hx]
    ext k
    fin_cases k <;> rfl
  obtain ⟨psi, aad, aXE, auY, kJ, hvalue, _, _⟩ :=
    jw.rsj hd F W cU5 (fun _ => rfl) aRb
  let G : (q5 phi).HomotopyRel (q5 psi) B := {
    toFun := fun z => aOP
      ((z.1 : ℝ) • W z.2, q5 phi z.2)
    continuous_toFun := aOP.continuous.comp
      (((continuous_subtype_val.comp continuous_fst).smul
        (W.continuous.comp continuous_snd)).prodMk
        ((q5 phi).continuous.comp continuous_snd))
    map_zero_left := by intro x; change aOP ((0 : ℝ) • W x, _) = _
                        rw [zero_smul, d0m]
    map_one_left := by intro x; change aOP ((1 : ℝ) • W x, _) = _
                       rw [one_smul]; exact (hvalue x).symm
    prop' := by intro t x hx; change aOP ((t : ℝ) • W x, _) = _
                rw [aRb x hx, smul_zero, d0m] }
  have hG (t : unitInterval) (x : X0) : Q0 (G (t, x)) =
      (((Q0 (q5 phi x)).1.1 + (((t : ℝ) * w x : ℝ) : C0),
        (Q0 (q5 phi x)).1.2), (Q0 (q5 phi x)).2) := by
    change Q0 (aOP (_, _)) = _
    rw [c5Y]
    simp [W, Pi.smul_apply, smul_eq_mul]
  refine ⟨psi, aad, aXE, auY, ?_, kJ, ?_, G, hG⟩
  · apply ContinuousMap.ext
    intro x
    have h := congrArg Prod.snd (hG 1 x)
    rw [G.apply_one] at h
    exact h
  · intro x
    have h := congrArg (fun z : (C0 × C0) × C0 => z.1.1) (hG 1 x)
    rw [G.apply_one] at h
    change aau psi x =
      aau phi x + (((1 : ℝ) * w x : ℝ) : C0) at h
    simpa only [one_mul] using h
end PoincareMT.aY
end
section
open Set Metric Geometry
open scoped BigOperators
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
theorem ab4X
    {X ι η : Type*} [Qc X] [T2Space X] [CompactSpace X] [Fintype η]
    (e : ι → Qa X V3)
    {R : Set X} (heR : j3 e R)
    (j : η → V2 → X) (hj : ∀ i, e5 e (j i) Disk)
    (hji : ∀ i, Topology.IsEmbedding (fun z : Disk => j i z))
    (hjR : ∀ i, MapsTo (j i) Disk R)
    (lW : ∀ i, ∀ z : Disk,
      (z : V2) ∈ sphere (0 : V2) 1 ↔ j i z ∈ frontier R)
    (hdis : Pairwise (fun i k => Disjoint (j i '' Disk) (j k '' Disk)))
    (w : η → V2 → V3) (hw : ∀ i, fF (w i) Disk)
    (hw1 : ∀ i, ∀ x ∈ Disk, w i x 0 = 0)
    (ara : ∀ i, ∀ z : Disk,
      (z : V2) ∈ sphere (0 : V2) 1 → w i z = 0) :
    ∃ W : C(X, V3),
      (∀ i, k7 (W ∘ (e i).symm) (e i).target) ∧
      (∀ i, ∀ z : Disk, W (j i z) = w i z) ∧
      (∀ x ∉ interior R, W x = 0) ∧ (∀ x, W x 0 = 0) := by
  classical
  let S (i : η) := j i '' Disk
  have hS (i : η) : IsCompact (S i) :=
    (hw i).isCompact.image_of_continuousOn (hj i).continuousOn
  let U (i : η) := (⋃ k : {k : η // k ≠ i}, S k)ᶜ
  have hU (i : η) : IsOpen (U i) :=
    (isClosed_iUnion_of_finite (fun k : {k : η // k ≠ i} => (hS k).isClosed)).isOpen_compl
  have hjU (i : η) (z : Disk) : j i z ∈ U i := by
    intro hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    exact disjoint_left.mp (hdis k.property.symm) ⟨z, z.property, rfl⟩ hk
  have hex (i : η) := ab44
    e heR (hj i) (hji i) (hjR i) (lW i) (w i) (hw i) (hw1 i) (ara i)
    (U i) (hU i) (hjU i)
  choose V eEy gdr ctW hV1 cGu hVU using hex
  let W : C(X, V3) := ∑ i, V i
  have hW (x : X) : W x = ∑ i, V i x := by simp [W]
  have gOV (i k : η) (hik : k ≠ i) (z : Disk) : V k (j i z) = 0 := by
    apply hVU k
    intro hx
    exact hx (mem_iUnion.mpr ⟨⟨i, hik.symm⟩, ⟨z, z.property, rfl⟩⟩)
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro a
    apply k7.pi (e a).open_target
    intro k
    have jU (i : η) : k7
        (fun z => V i ((e a).symm z) k) (e a).target := by
      have h := (adV
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).toContinuousAffineMap
        isOpen_univ).comp (eEy i a)
      rw [preimage_univ, inter_univ] at h
      exact h.congr (fun _ _ => rfl)
    have hsum := mPZ Finset.univ (e a).open_target
      (fun i z => V i ((e a).symm z) k) (fun i _ => jU i)
    apply hsum.congr
    intro z _
    simp [W]
  · intro i z
    rw [hW, Finset.sum_eq_single i]
    · exact gdr i z
    · intro k _ hki
      exact gOV i k hki z
    · simp
  · intro x hx
    rw [hW]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hxR : x ∈ R
    · exact ctW i x ⟨subset_closure hxR, hx⟩
    · exact cGu i x hxR
  · intro x
    rw [hW]
    simp only [Finset.sum_apply, hV1, Finset.sum_const_zero]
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
theorem abUW
    {E V α β : Type*} [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qb V] [Qd ℝ V]
    {e : α → Qa X V3} {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F : (ContinuousMap.id H).HomotopyRel phi B)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (cW : frontier (wQ phi a b) =
      (wQ phi a b ∩ frontier R) ∪
        (v7 phi (a : C) ∪ v7 phi (b : C)))
    (G : frontier (wQ phi a b) → X)
    (hfix : ∀ x : frontier (wQ phi a b),
      (x : X) ∈ v7 phi (a : C) ∪ v7 phi (b : C) → G x = x)
    (aa9 : ∀ x : ↥(wQ phi a b ∩ frontier R),
      G ⟨x, cW.symm ▸ Or.inl x.property⟩ =
        fx1 phi a b F hab (by linarith) x)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (q : E → frontier (wQ phi a b)) (hq : Qe q K.space)
    (akv : e5 e (fun z => (q z : X)) K.space)
    (sigma : X → V)
    (oO : ∀ i, k7 (sigma ∘ (e i).symm) (e i).target) :
    fF (fun z => sigma (G (q z))) K.space := by
  classical
  let : T2Space ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.t2Space
  have hR := bDR (Fin 1) (Fin 2) L
  let : CompactSpace R := isCompact_iff_compactSpace.mp hR
  let phase : C(R, C) := (aZi phi).comp
    ⟨aoO (Fin 1) (Fin 2) L,
      (aoO (Fin 1) (Fin 2) L).continuous⟩
  have hNc : IsCompact (wQ phi a b) :=
    (((AddCircle.br5 p a b).isClosed.preimage phase.continuous).isCompact).image
      continuous_subtype_val
  have hqN (y : E) : (q y : X) ∈ wQ phi a b := hNc.isClosed.frontier_subset (q y).property
  let qR : E → R := fun y => ⟨q y, a7n phi a b (hqN y)⟩
  have hqR : Qe qR K.space := by
    apply Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
    change ContinuousOn (fun y => (q y : X)) K.space
    exact continuous_subtype_val.comp_continuousOn hq
  let A := AddCircle.openPartialHomeomorphCoe p 0
  let t := fun y => A.symm (phase (qR y))
  have ht (y : E) : t y ∈ Icc a b ∧ ((t y : ℝ) : C) = phase (qR y) := by
    obtain ⟨u, hu, huq⟩ := (bw1 phi a b (qR y)).mp (hqN y)
    have huA : u ∈ A.source := ⟨ha.trans_le hu.1, by simpa only [zero_add] using hu.2.trans_lt hb⟩
    have htu : t y = u := by
      change (u : C) = phase (qR y) at huq
      change A.symm (phase (qR y)) = u
      rw [← huq]
      exact A.left_inv huA
    rw [htu]
    exact ⟨hu, huq⟩
  have ef9 : fF t K.space :=
    ko1 hd phi jw K hK qR hqR akv 0
      (by
        intro y _ hy
        have hm := (bw1 phi a b (qR y)).mp (hqN y)
        rw [hy] at hm
        exact AddCircle.ko2 p ha hb hm)
  obtain ⟨J, hJ, hJK, htJ⟩ := ef9
  let : Finite J.faces := hJ.to_subtype
  have n8 (s : J.faces) :
      fF (fun z => sigma (G (q z))) (convexHull ℝ (s.val : Set E)) := by
    obtain ⟨l, hl⟩ := htJ s.val s.property
    have hsub : convexHull ℝ (s.val : Set E) ⊆ K.space :=
      (J.convexHull_subset_space s.property).trans hJK.subset
    have aAb (y : E) (hy : y ∈ convexHull ℝ (s.val : Set E))
        (hly : l y ∈ Ioo a b) : (q y : X) ∈ frontier R := by
      have hqy := cW.subset (q y).property
      rcases hqy with hqy | hqy
      · exact hqy.2
      · have htI : t y ∈ Ico (0 : ℝ) (0 + p) :=
          ⟨ha.le.trans (ht y).1.1, by linarith [(ht y).1.2]⟩
        have haI : a ∈ Ico (0 : ℝ) (0 + p) := ⟨ha.le, by linarith⟩
        have hbI : b ∈ Ico (0 : ℝ) (0 + p) := ⟨by linarith, by linarith⟩
        rcases hqy with hqa | hqb
        · have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico htI haI).mp
            ((ht y).2.trans ((beJ phi (a : C) (qR y)).mp hqa))
          exact False.elim (by rw [← hl hy, heq] at hly; exact lt_irrefl _ hly.1)
        · have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico htI hbI).mp
            ((ht y).2.trans ((beJ phi (b : C) (qR y)).mp hqb))
          exact False.elim (by rw [← hl hy, heq] at hly; exact lt_irrefl _ hly.2)
    obtain ⟨M, hM, hMs, _⟩ := SimplicialComplex.dtt
      (fun _ : Unit => s.val) (fun _ => J.indep s.property)
    have dgl : M.space = convexHull ℝ (s.val : Set E) := hMs.trans (by
      ext y
      simp only [mem_iUnion]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩)
    have hMK : M.space ⊆ K.space := dgl.subset.trans hsub
    have hqM := akv.restrict_finite M hM hMK
    have hcases := rnE
      (s.val.finite_toSet.isCompact_convexHull ℝ).isClosed (convex_convexHull ℝ _)
      (akv.continuousOn.mono hsub) isClosed_frontier l hab
      (fun y hy => (hl hy) ▸ (ht y).1) aAb
    rcases hcases with hold | hleft | hright
    · obtain ⟨y0, hy0⟩ := J.nonempty_of_mem_faces s.property
      have hy0S : y0 ∈ convexHull ℝ (s.val : Set E) := subset_convexHull ℝ _ hy0
      let qB : E → ↥(wQ phi a b ∩ frontier R) := fun y =>
        if hy : (q y : X) ∈ frontier R then ⟨q y, hqN y, hy⟩
        else ⟨q y0, hqN y0, hold hy0S⟩
      have m7Y (y : E) (hy : y ∈ M.space) : (qB y : X) = q y := by
        simp only [qB, dif_pos (hold (dgl.subset hy))]
      have hqBc : Qe qB M.space :=
        Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
          (hqM.continuousOn.congr m7Y)
      have abUZ : e5 e (fun y => (qB y : X)) M.space :=
        hqM.congr (fun y hy => (m7Y y hy).symm)
      have hrev := abU0 hd phi jw F ha hab hb
        M hM qB hqBc abUZ
      have hcomp := hrev.aQN M hM oO
      rw [← dgl]
      apply hcomp.congr
      intro y hy
      change sigma (fx1 phi a b F hab _ (qB y)) = sigma (G (q y))
      rw [← aa9]
      congr 2
      exact Subtype.ext (m7Y y hy)
    · have hcomp := hqM.aQN M hM oO
      rw [← dgl]
      apply hcomp.congr
      intro y hy
      change sigma (q y) = sigma (G (q y))
      rw [hfix (q y) (Or.inl ((beJ phi (a : C) (qR y)).mpr ?_))]
      exact (ht y).2.symm.trans (congrArg (fun r : ℝ => (r : C))
        ((hl (dgl.subset hy)).trans (hleft y (dgl.subset hy))))
    · have hcomp := hqM.aQN M hM oO
      rw [← dgl]
      apply hcomp.congr
      intro y hy
      change sigma (q y) = sigma (G (q y))
      rw [hfix (q y) (Or.inr ((beJ phi (b : C) (qR y)).mpr ?_))]
      exact (ht y).2.symm.trans (congrArg (fun r : ℝ => (r : C))
        ((hl (dgl.subset hy)).trans (hright y (dgl.subset hy))))
  have hcover : (⋃ s : J.faces, convexHull ℝ (s.val : Set E)) = K.space := by
    rw [← hJK]
    ext y
    simp only [mem_iUnion, SimplicialComplex.mem_space_iff]
    exact ⟨fun ⟨s, hs⟩ => ⟨s.val, s.property, hs⟩,
      fun ⟨s, hs, hy⟩ => ⟨⟨s, hs⟩, hy⟩⟩
  rw [← hcover]
  exact fF.iUnion n8
end PoincareMT.aY.acr
end
section
open Set Metric amA
namespace PoincareMT.aY.acr
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "D" => closedBall (0 : Fin 1 → ℝ) 1
local notation "C" => AddCircle (4 * (128 : ℝ))
theorem abVy
    (phi : C(H, H)) (theta : C) (F : (ContinuousMap.id H).HomotopyRel phi B)
    (b : D) (hb : ‖(b : Fin 1 → ℝ)‖ = 1) {S : Set X}
    (hSF : S ⊆ v7 phi theta)
    (xO : ∀ x ∈ S, connectedComponentIn (v7 phi theta) x = S)
    (hbase : (aU9 phi theta F b hb 0 : X) ∈ S)
    {U : Set (v7 phi theta)} (hU : IsOpen U)
    (c : (↥(v7 phi theta ∩ frontier R) × Ico (0 : ℝ) 1) ≃ₜ U)
    (b7N : ∀ x, (c (aeM x) : v7 phi theta) =
      Set.inclusion inter_subset_left x) :
    ∃ V : Set S, IsOpen V ∧
      ∃ d : (C × Ico (0 : ℝ) 1) ≃ₜ V,
        ∀ z, (d (aeM z) : S) =
          m8f phi theta F b hb xO hbase z := by
  let A := eEl phi theta F b hb
  let i : C → ↥(v7 phi theta ∩ frontier R) := fun z => (A z).val
  have hi : Topology.IsOpenEmbedding i :=
    (rnN phi theta F b).isOpen.isOpenEmbedding_subtypeVal.comp
      A.isOpenEmbedding
  let f : (C × Ico (0 : ℝ) 1) → v7 phi theta :=
    fun z => (c (i z.1, z.2)).val
  have hf : Topology.IsOpenEmbedding f :=
    hU.isOpenEmbedding_subtypeVal.comp
      (c.isOpenEmbedding.comp (hi.prodMap (Homeomorph.refl _).isOpenEmbedding))
  have bo8 (z : C) : f (aeM z) = aU9 phi theta F b hb z :=
    b7N (i z)
  let : PathConnectedSpace (Ico (0 : ℝ) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Ico (0 : ℝ) 1).isPathConnected ⟨0, by norm_num⟩)
  let fX : (C × Ico (0 : ℝ) 1) → X := fun z => (f z : X)
  have hfX : Continuous fX := continuous_subtype_val.comp hf.continuous
  have hrange : range fX ⊆ S := by
    have hr := (isPreconnected_range hfX).subset_connectedComponentIn
      (mem_range_self (f := fX) (aeM (0 : C)))
      (show range fX ⊆ v7 phi theta by
        rintro _ ⟨z, rfl⟩
        exact (f z).property)
    have hzero : fX (aeM (0 : C)) =
        (aU9 phi theta F b hb 0 : X) :=
      congrArg Subtype.val (bo8 0)
    rw [hzero, xO _ hbase] at hr
    exact hr
  let g : (C × Ico (0 : ℝ) 1) → S :=
    fun z => ⟨fX z, hrange (mem_range_self z)⟩
  have hg : Topology.IsEmbedding g :=
    (Topology.IsEmbedding.subtypeVal.comp hf.isEmbedding).codRestrict S
      (fun z => hrange (mem_range_self z))
  have hr : range g = (Set.inclusion hSF) ⁻¹' range f := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, rfl⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, Subtype.ext (congrArg (fun y : v7 phi theta => (y : X)) hz)⟩
  refine ⟨range g, ?_, hg.toHomeomorph, ?_⟩
  · rw [hr]
    exact hf.isOpen_range.preimage (continuous_subtype_val.subtype_mk _)
  · intro z
    apply Subtype.ext
    exact congrArg (fun y : v7 phi theta => (y : X)) (bo8 z)
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.acr
local notation "V1" => (Fin 1 → ℝ)
local notation "D1" => closedBall (0 : V1) 1
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
local notation "C32" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
local notation "E" => aoO (Fin 1) (Fin 2) L
local notation "Q" => aKy
noncomputable def gXP : Icc (-1 : ℝ) 1 ≃ₜ D1 where
  toFun t := ⟨fun _ => (t : ℝ), by
    simpa only [mem_closedBall_zero_iff, pi_norm_const, Real.norm_eq_abs, abs_le, mem_Icc] using t.property⟩
  invFun x := ⟨x.val 0, by
    have hn : |x.val 0| ≤ 1 := (norm_le_pi_norm x.val 0).trans
      (mem_closedBall_zero_iff.mp x.property)
    exact abs_le.mp hn⟩
  left_inv t := rfl
  right_inv x := Subtype.ext (by funext i; exact congrArg x.val (Subsingleton.elim 0 i))
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_apply 0).comp continuous_subtype_val
noncomputable def kpi (theta : C) :
    (D1 × C) ≃ₜ v7 (ContinuousMap.id H) theta where
  toFun z := ⟨(E).symm ((Q).symm (z, theta)), by
    apply (beJ (ContinuousMap.id H) theta ((E).symm ((Q).symm (z, theta)))).mpr
    change (Q ((E) ((E).symm ((Q).symm (z, theta))))).2 = theta
    rw [(E).apply_symm_apply, (Q).apply_symm_apply]⟩
  invFun x := (Q ((E) ⟨x, bw0 (ContinuousMap.id H) theta x.property⟩)).1
  left_inv z := by
    change (Q ((E) ((E).symm ((Q).symm (z, theta))))).1 = z
    rw [(E).apply_symm_apply, (Q).apply_symm_apply]
  right_inv x := by
    let xR : R := ⟨x, bw0 (ContinuousMap.id H) theta x.property⟩
    have hx : (Q ((E) xR)).2 = theta :=
      (beJ (ContinuousMap.id H) theta xR).mp x.property
    apply Subtype.ext
    change ((E).symm ((Q).symm ((Q ((E) xR)).1, theta)) : X) = x
    have hpair : ((Q ((E) xR)).1, theta) = Q ((E) xR) := Prod.ext rfl hx.symm
    rw [hpair, (Q).symm_apply_apply, (E).symm_apply_apply]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
noncomputable def gcX : (unitInterval × C32) ≃ₜ (D1 × C) :=
  ((iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm.trans gXP).prodCongr
    (AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) (4 * (128 : ℝ))
      (by norm_num) (by norm_num))
theorem m8I (side : Bool) (z : C32) :
    gcX ((if side then 1 else 0), z) =
      (aQb side,
        AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) (4 * (128 : ℝ))
          (by norm_num) (by norm_num) z) := by
  apply Prod.ext
  · apply Subtype.ext
    funext i
    cases side <;>
      simp [gcX, gXP,
        aQb, iccHomeoI_symm_apply_coe]
  · rfl
noncomputable def bw2 (theta : C) :
    Ann ≃ₜ v7 (ContinuousMap.id H) theta :=
  dO.axd.symm.trans
    (gcX.trans (kpi theta))
theorem abXz (theta : C) (side : Bool) (z : C32) :
    (bw2 theta (dO.ab3 side z) : X) =
      (aU9 (ContinuousMap.id H) theta (.refl _ _)
        (aQb side) (beK side)
        (AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) (4 * (128 : ℝ))
          (by norm_num) (by norm_num) z) : X) := by
  have hzero : dO.axd.symm (dO.ab3 false z) = (0, z) := by
    rw [← dO.dtM, Homeomorph.symm_apply_apply]
  have hone : dO.axd.symm (dO.ab3 true z) = (1, z) := by
    rw [← dO.dJ6, Homeomorph.symm_apply_apply]
  cases side
  · simp only [bw2, Homeomorph.trans_apply]
    rw [hzero, show gcX (0, z) = _ from
      m8I false z]
    rfl
  · simp only [bw2, Homeomorph.trans_apply]
    rw [hone, show gcX (1, z) = _ from
      m8I true z]
    rfl
end PoincareMT.aY.acr
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "W" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem abVI
    {X ι : Type*} [Qc X] [T2Space X] [PreconnectedSpace X]
    {e : ι → Qa X V3} {N : Set X} {j : V2 → X}
    (P : uY e N j) (hI : alo e N) (hN : IsCompact N)
    (hopen : IsOpen ((Subtype.val : N → X) ⁻¹' P.acw))
    (q : W → X) {l u : ℝ} (hlu : l < u)
    (jG : ∀ z ∈ Q, q (z, l) = P.map (z, (1 / 2 : ℝ)))
    (j4 : ∀ z ∈ Q, q (z, u) = P.map (z, -(1 / 2 : ℝ)))
    (hq : e5 e q (Q ×ˢ Icc l u))
    (hqi : InjOn q (Q ×ˢ Icc l u))
    (himage : q '' (Q ×ˢ Icc l u) = frontier N \ P.acw) :
    ∃ (H : (D ×ˢ Icc l u : Set W) ≃ₜ P.vY) (f : W → X),
      e5 e f (D ×ˢ Icc l u) ∧
      (∀ z : (D ×ˢ Icc l u : Set W), f z = (H z : X)) ∧
      EqOn f (P.cxj q l u) (aWM l u) ∧
      (∀ z : (D ×ˢ Icc l u : Set W),
        f z ∈ frontier P.vY ↔ (z : W) ∈ aWM l u) ∧
      (∀ z ∈ D, f (z, l) = P.map (z, (1 / 2 : ℝ))) ∧
      (∀ z ∈ D, f (z, u) = P.map (z, -(1 / 2 : ℝ))) ∧
      ∀ z ∈ Q, ∀ t ∈ Icc l u, f (z, t) = q (z, t) := by
  obtain ⟨b⟩ := P.abVJ hI hN hopen q hlu
    jG j4 hq hqi himage
  obtain ⟨Hb, iZE, _, _, _, abVK, _⟩ :=
    P.rnV hI.1 hN hopen q hlu jG j4 hq hqi himage
  obtain ⟨K, hK, hKB⟩ := fuG hlu
  obtain ⟨H, f, hf, hvalue, fq, hmem⟩ :=
    b.m8i hI.1.compatible
      (iXO hlu) K hK hKB Hb
      (P.cxj q l u) abVK iZE
  refine ⟨H, f, hf, hvalue, fq, hmem, ?_, ?_, ?_⟩
  · intro z hz
    have hb : (z, l) ∈ aWM l u := Or.inr ⟨hz, by simp⟩
    exact (fq hb).trans (P.ejl q l u z)
  · intro z hz
    have hb : (z, u) ∈ aWM l u := Or.inr ⟨hz, by simp⟩
    exact (fq hb).trans (P.ejm q hlu z)
  · intro z hz t ht
    have hb : (z, t) ∈ aWM l u := Or.inl ⟨hz, ht⟩
    exact (fq hb).trans (P.fx2 q hlu jG j4 (z, t) hz)
end PoincareMT.aY.uY
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
open Classical in
theorem gXT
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
          psi (G y) = 0 ∧ lambda (G y) ≤ 0) :
    ∃ (s : Finset R) (F : X → (s → ℝ × V3))
      (K J : SimplicialComplex ℝ (s → ℝ × V3))
      (aHC : K.space ≃ₜ v7 phi theta) (g : (s → ℝ × V3) → X),
      Continuous F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      InjOn F R ∧ K.faces.Finite ∧ J ≤ K ∧ J.faces.Finite ∧
      K.space = F '' v7 phi theta ∧
      J.space = F '' (v7 phi theta ∩ frontier R) ∧
      (∀ x : v7 phi theta, (aHC.symm x : s → ℝ × V3) = F x) ∧
      (∀ z : K.space, (aHC z : X) = g z) ∧
      e5 e g K.space ∧
      (∀ z ∈ K.space, g z ∈ frontier R ↔ z ∈ J.space) ∧
      (∀ t ∈ K.faces, (∀ w ∈ t, w ∈ J.vertices) → t ∈ J.faces) ∧
      (∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 3) ∧
      (∀ t ∈ K.faces, t.card = 2 →
        {q : Finset (s → ℝ × V3) | q ∈ K.faces ∧ q.card = 3 ∧ t ⊆ q}.ncard =
          if t ∈ J.faces then 1 else 2) ∧
      (∀ w ∈ K.vertices, IsConnected (K.link w).space) ∧
      (v7 phi theta).Nonempty := by
  classical
  obtain ⟨s, F, N, K0, A, G, gN, _, kpC, hFc, hF, _, hA, _,
    _, _, hA2, hA3, _, hGF, _, hgG, abw, hSne, _⟩ :=
    abZD e d phi jw F0 heN cW hAB aij
  have hRN : R ⊆ N := kpC.trans interior_subset
  have hSN : v7 phi theta ⊆ N := (bw0 phi theta).trans hRN
  have hFi : InjOn F N := by
    intro x hx y hy hxy
    have hh : G ⟨x, hx⟩ = G ⟨y, hy⟩ := by
      apply Subtype.ext
      rw [hGF, hGF]
      exact hxy
    exact congrArg Subtype.val (G.injective hh)
  let g : (s → ℝ × V3) → X := fun z => gN z
  have hgF (x : X) (hx : x ∈ N) : g (F x) = x := by
    have hh := hgG (G ⟨x, hx⟩)
    rw [G.symm_apply_apply] at hh
    simpa only [hGF] using hh
  let f : v7 phi theta → (A 2).space := fun x =>
    ⟨F x, hA2.symm ▸ mem_image_of_mem F x.property⟩
  have hf : Continuous f := (hFc.comp continuous_subtype_val).subtype_mk _
  have hfi : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext (hFi (hSN x.property) (hSN y.property) (congrArg Subtype.val hxy))
  have hfs : Function.Surjective f := by
    intro z
    obtain ⟨x, hx, hxz⟩ := hA2.subset z.property
    exact ⟨⟨x, hx⟩, Subtype.ext hxz⟩
  let : CompactSpace (v7 phi theta) :=
    isCompact_iff_compactSpace.mp (b3K phi theta)
  let H0 : (A 2).space ≃ₜ v7 phi theta :=
    (hf.isClosedEmbedding hfi |>.isEmbedding.toHomeomorphOfSurjective hfs).symm
  have kem (x : v7 phi theta) : (H0.symm x : s → ℝ × V3) = F x := rfl
  have rpz (z : (A 2).space) : F (H0 z) = z := by
    rw [← kem, H0.symm_apply_apply]
  have hH0 (z : (A 2).space) : (H0 z : X) = g z := by
    rw [← rpz z, hgF _ (hSN (H0 z).property)]
  have hgS (z : (A 2).space) : g z ∈ v7 phi theta := by
    rw [← hH0]
    exact (H0 z).property
  have hFg (z : (A 2).space) : F (g z) = z := by
    rw [← hH0]
    exact rpz z
  have hA32 : (A 3).space ⊆ (A 2).space := by
    rw [hA3, hA2]
    exact image_mono inter_subset_left
  have rpA : e5 e g (A 2).space :=
    abw.restrict_finite (A 2) (hA 2).2.1
      (SimplicialComplex.zV (hA 2).1)
  have hmark (z : s → ℝ × V3) (hz : z ∈ (A 2).space) :
      g z ∈ frontier R ↔ z ∈ (A 3).space := by
    rw [hA3]
    constructor
    · intro h
      exact ⟨g z, ⟨hgS ⟨z, hz⟩, h⟩, hFg ⟨z, hz⟩⟩
    · rintro ⟨x, hx, hxz⟩
      have hEq : x = g z := hFi (hSN hx.1) (hSN (hgS ⟨z, hz⟩))
        (hxz.trans (hFg ⟨z, hz⟩).symm)
      exact hEq ▸ hx.2
  obtain ⟨K, J, hK, hKK, hBK, hBB, kL, hpure, aKZ, abz⟩ :=
    abZH
      e (A 2) (A 3) (hA 2).2.1 (hA 3).2.1 hA32 H0 g hH0 rpA hmark
      (abZI e phi heN cW hAB aij)
  let aHC : K.space ≃ₜ v7 phi theta :=
    (Homeomorph.setCongr hKK.aaN).trans H0
  refine ⟨s, F, K, J, aHC, g, hFc, hF, hFi.mono hRN, hK, hBK,
    hK.subset hBK, hKK.aaN.trans hA2, hBB.trans hA3, ?_, ?_, ?_, ?_,
    kL, hpure, aKZ, abz, hSne⟩
  · exact kem
  · intro z
    exact hH0 ⟨z, hKK.aaN ▸ z.property⟩
  · exact hKK.aaN.symm ▸ rpA
  · intro z hz
    rw [hBB]
    exact hmark z (hKK.aaN ▸ hz)
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
theorem abZ2
    {E ι : Type*} [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X0 (Fin 3 → ℝ)}
    (phi : C(H0, H0)) (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    (J : SimplicialComplex ℝ E) {r : ℝ} (hr : 0 < r)
    (c : E × ℝ → X0) (hc : e5 e c (J.space ×ˢ Icc (-r) r))
    (theta : C0) (H : J.space ≃ₜ (rG phi ⁻¹' {theta} : Set X0))
    (hzero : ∀ x : J.space, c (x, 0) = H x)
    (hinj : ∀ x : rG phi ⁻¹' {theta},
      Function.Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C((rG phi ⁻¹' {theta} : Set X0), X0)) x))
    (x : J.space) :
    Function.Injective (FundamentalGroup.map
      (e4V phi J hr c hc) x) := by
  have heq : e4V phi J hr c hc =
      (i0a phi theta).comp ⟨H, H.continuous⟩ := by
    apply ContinuousMap.ext
    intro y
    change ((afz.trans ahg)
      (q5 phi (c (y, 0)))).1 = _
    rw [hzero y]
    change (ahg (afz
      (afz.symm (phi (afz (H y)))))).1 = _
    rw [afz.apply_symm_apply]
    rfl
  rw [heq, FundamentalGroup.map_comp]
  exact (m9g phi F theta (H x) (hinj (H x))).comp
    (H.bjn x).injective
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
variable {E ι : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
theorem aa8.abZ3
    {κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    {r : ℝ} (hr : 0 < r) (c : E × ℝ → X0)
    (hc : e5 e c (J.space ×ˢ Icc (-r) r))
    (hi : Topology.IsEmbedding (fun z : J.space ×ˢ Icc (-r) r => c z))
    (hopen : IsOpen (c '' (J.space ×ˢ Ioo (-(r / 2)) (r / 2))))
    (theta : C0) (sigma : ℝ)
    (ad7 : ∀ x : J.space, ∀ t ∈ Icc (-r) r,
      Q0 (q5 phi (c (x, t))) =
        ((Q0 (q5 phi (c (x, 0)))).1, theta + ((sigma * t : ℝ) : C0)))
    (g : C(J.space, C0 × C0))
    (H : (e4V phi J hr c hc).Homotopy g)
    (hg : e5 d (cM1 J g theta) J.space) :
    ∃ (psi : C(H0, H0)) (C : Set X0),
      IsCompact C ∧ C ⊆ c '' (J.space ×ˢ Ioo (-(r / 2)) (r / 2)) ∧
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      Nonempty (phi.HomotopyRel psi (afz '' C)ᶜ) ∧
      rG psi = rG phi ∧
      (∀ x, x ∉ C → q5 psi x = q5 phi x) ∧
      (∀ x : J.space, ∀ t ∈ Icc (-(r / 4)) (r / 4),
        Q0 (q5 psi (c (x, t))) = (g x, theta + ((sigma * t : ℝ) : C0))) := by
  classical
  let : Fact (0 < p) := ⟨by norm_num⟩
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let : CompactSpace X0 := isCompact_univ_iff.mp a09
  have zW (x : E) (hx : x ∈ J.space) :
      rG phi (c (x, 0)) = theta := by
    have h := congrArg Prod.snd (ad7 ⟨x, hx⟩ 0 ⟨by linarith, by linarith⟩)
    simpa only [mul_zero, AddCircle.coe_zero, add_zero, bw3] using h
  obtain ⟨W, hW⟩ := buA.abZ4 p H
  let w : E → ℝ × ℝ := fun x => if h : x ∈ J.space then W ⟨x, h⟩ else 0
  have a94 (x : J.space) : w x = W x := by
    simp only [w, dif_pos x.property]
  have hwc : Qe w J.space := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact W.continuous.congr (fun x => (a94 x).symm)
  have k53 (x : J.space) : buA.quotientMap p (w x) =
      g x - (Q0 (q5 phi (c (x, 0)))).1 := by
    rw [a94]
    exact hW x
  let v : E → V3 := fun x => ![(w x).1, (w x).2, 0]
  have hvc : Qe v J.space := by
    apply continuousOn_pi.mpr
    intro j
    fin_cases j
    · exact hwc.fst
    · exact hwc.snd
    · exact continuousOn_const
  have hc0 : e5 e (fun x => c (x, 0)) J.space := by
    let a : E →ᴬ[ℝ] E × ℝ :=
      (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ) |>.toContinuousAffineMap
    exact hc.afH J hJ
      ((J.wY a).afb hJ)
      (fun x hx => ⟨hx, by constructor <;> linarith⟩)
  have hsum (x : J.space) :
      ((Q0 (q5 phi (c (x, 0)))).1.1 + ((w x).1 : C0),
        (Q0 (q5 phi (c (x, 0)))).1.2 + ((w x).2 : C0)) = g x := by
    change (Q0 (q5 phi (c (x, 0)))).1 +
      buA.quotientMap p (w x) = g x
    rw [k53]
    abel
  have bY1 : fF v J.space := by
    apply hd.i0e J hJ
      (jw.cWY J hJ hc0) hg v hvc
    intro x hx
    apply (Q0).injective
    rw [c5Y]
    simp only [cM1, dif_pos hx, Homeomorph.apply_symm_apply]
    apply Prod.ext
    · exact hsum ⟨x, hx⟩
    · change (Q0 (q5 phi (c (x, 0)))).2 + ((0 : ℝ) : C0) = theta
      rw [AddCircle.coe_zero, add_zero, bw3, zW x hx]
  have blT : fF w J.space := by
    let a : V3 →ᴬ[ℝ] ℝ × ℝ :=
      ((ContinuousLinearMap.proj (0 : Fin 3)).prod
        (ContinuousLinearMap.proj (1 : Fin 3))).toContinuousAffineMap
    exact (bY1.postcomp a).congr (fun x hx => rfl)
  have hcover : ∀ x : X0, ∃ i, x ∈ (e i).source := fun x => jw.bh2.cover x
  obtain ⟨D, C, hC, hCU, bjI, b7F, iYr, asP⟩ :=
    abZ5 e jw.bh2.compatible
      hcover J hJ hr c hc hi hopen w blT
  obtain ⟨G, bsS, aoQ, a7m, j8l, abZ6,
    aad, aXE, auY, hnormal⟩ :=
    jw.rpL hd F D bjI iYr asP
  let endpoint : C(X0, X0) := ⟨fun x => G (1, x),
    G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let psi := bda endpoint
  refine ⟨psi, C, hC, hCU, aad, aXE, auY, ?_, hnormal, ?_, ?_⟩
  · refine ⟨{
      (cdv phi G aoQ).toHomotopy with
      prop' := ?_ }⟩
    intro t x hx
    exact abZ7 phi G aoQ a7m t x hx
  · intro x hx
    rw [bRj]
    exact a7m 1 x hx
  · intro x t ht
    have iaX : t ∈ Icc (-r) r := by constructor <;> linarith [ht.1, ht.2]
    rw [bRj]
    change Q0 (G (1, c (x, t))) = (g x, theta + ((sigma * t : ℝ) : C0))
    apply Prod.ext
    · rw [abZ6, b7F x x.property t ht]
      have aiS := congrArg Prod.fst (ad7 x t iaX)
      change ((Q0 (q5 phi (c (x, t)))).1.1 + ((w x).1 : C0),
        (Q0 (q5 phi (c (x, t)))).1.2 + ((w x).2 : C0)) = g x
      rw [aiS]
      exact hsum x
    · rw [j8l]
      rw [← bw3]
      simpa only using congrArg Prod.snd (ad7 x t iaX)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qc X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
structure kqw (T : aoJ e R j)
    (s : Finset (T.index → ℝ × V3)) where
  map : (T.index → ℝ × V3) × ℝ → (T.index → ℝ × V3)
  afd : fF map
    ((T.ad3 s ∩ (T.marked 2).space) ×ˢ I)
  injective : InjOn map ((T.ad3 s ∩ (T.marked 2).space) ×ˢ I)
  image_eq : map '' ((T.ad3 s ∩ (T.marked 2).space) ×ˢ I) = T.ad3 s
  central : ∀ x ∈ T.ad3 s ∩ (T.marked 2).space, map (x, 0) = x
  proper : ∀ x ∈ (T.ad3 s ∩ (T.marked 2).space) ×ˢ I,
    map x ∈ (T.marked 1).space ↔ x.1 ∈ (T.marked 1).space
  rim : ∀ x ∈ (T.ad3 s ∩ (T.marked 2).space) ×ˢ I,
    map x ∈ T.ak6 s ↔ x.1 ∈ T.ak6 s ∩ (T.marked 2).space ∨
      x.2 ∈ ({-1, 1} : Set ℝ)
  positive : ∀ p : (T.marked 2).vertices, (p : T.index → ℝ × V3) ∈ s →
    ∀ x ∈ (T.ad3 s ∩ (T.marked 2).space) ×ˢ I,
      0 ≤ T.height p (map x) ↔ 0 ≤ x.2
  negative : ∀ p : (T.marked 2).vertices, (p : T.index → ℝ × V3) ∈ s →
    ∀ x ∈ (T.ad3 s ∩ (T.marked 2).space) ×ˢ I,
      T.height p (map x) ≤ 0 ↔ x.2 ≤ 0
theorem fyj.iWz
    {T : aoJ e R j} (F : fyj T)
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hcard : s.card = 3) :
    ∃ P : kqw T s, ∀ x, P.map x = F.map s x.2 := by
  classical
  let B := T.ad3 s ∩ (T.marked 2).space
  have hbase : B = {s.centroid ℝ id} := T.duR hs hcard
  have hF := F.afd s hs hcard
  obtain ⟨K, hK, hKs, _⟩ := hF
  let a : ℝ →ᴬ[ℝ] (T.index → ℝ × V3) × ℝ :=
    (ContinuousAffineMap.const ℝ ℝ (s.centroid ℝ id)).prod (ContinuousAffineMap.id ℝ ℝ)
  have ha : InjOn a K.space := by
    intro x _ y _ h
    exact congrArg (fun z : (T.index → ℝ × V3) × ℝ => z.2) h
  let L := (K.wY a).afc ha
  have hL : L.faces.Finite := (K.wY a).apx ha hK
  have hLs : L.space = B ×ˢ I := by
    rw [(K.wY a).akX ha, hKs, hbase]
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨rfl, hr⟩
    · rintro ⟨hx, hr⟩
      exact ⟨x.2, hr, Prod.ext hx.symm rfl⟩
  have r8 : fF (Prod.snd : (T.index → ℝ × V3) × ℝ → ℝ)
      (B ×ˢ I) :=
    ⟨L, hL, hLs, L.wY
      (ContinuousLinearMap.snd ℝ (T.index → ℝ × V3) ℝ).toContinuousAffineMap⟩
  let g : (T.index → ℝ × V3) × ℝ → (T.index → ℝ × V3) := fun x => F.map s x.2
  have hg : fF g (B ×ˢ I) :=
    (F.afd s hs hcard).comp r8 (fun _ hx => hx.2)
  have hi : InjOn g (B ×ˢ I) := by
    intro x hx y hy he
    apply Prod.ext
    · exact (hbase.subset hx.1).trans (hbase.subset hy.1).symm
    · exact F.injective s hs hcard hx.2 hy.2 he
  have him : g '' (B ×ˢ I) = T.ad3 s := by
    rw [← F.image_eq s hs hcard]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, hx.2, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨(s.centroid ℝ id, r), ⟨hbase.symm.subset rfl, hr⟩, rfl⟩
  have agO : ∀ x ∈ B, g (x, 0) = x := by
    intro x hx
    exact (F.central s hs hcard).trans (hbase.subset hx).symm
  have fwL : s.centroid ℝ id ∉ T.ak6 s := by
    intro hx
    have hr := (F.rim s hs hcard 0 (by norm_num)).mp
      ((F.central s hs hcard).symm ▸ hx)
    norm_num at hr
  have fq := T.iWw hs hcard
  refine ⟨⟨g, hg, hi, him, agO, ?_, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro x hx
    exact iff_of_false
      (fun h => fq.subset ⟨him.subset (mem_image_of_mem g hx), h⟩)
      (fun h => fq.subset ⟨hx.1.1, h⟩)
  · intro x hx
    have hn : x.1 ∉ T.ak6 s ∩ (T.marked 2).space := by
      intro h
      exact fwL ((hbase.subset hx.1) ▸ h.1)
    simpa only [g, hn, false_or] using F.rim s hs hcard x.2 hx.2
  · intro p hp x hx
    exact F.positive s hs hcard p hp x.2 hx.2
  · intro p hp x hx
    exact F.negative s hs hcard p hp x.2 hx.2
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.cdw
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
open Classical in
theorem rCN {ι κ : Type*}
    (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 4 * 16)
    (he0 : j3 e ((rG phi) ⁻¹'
      AddCircle.nV (4 * 16) a b))
    (boM : frontier ((rG phi) ⁻¹'
      AddCircle.nV (4 * 16) a b) =
      (rG phi) ⁻¹' {(a : C0), (b : C0)}) :
        let f := q5 phi
        let Q := afz.trans ahg
        let q := rG phi
        let R := q ⁻¹' AddCircle.nV (4 * 16) a b
        let S := q ⁻¹' {(a : C0), (b : C0)}
        IsCompact (q ⁻¹' {(a : C0)}) ∧ (q ⁻¹' {(a : C0)}).Nonempty ∧
        IsCompact (q ⁻¹' {(b : C0)}) ∧ (q ⁻¹' {(b : C0)}).Nonempty ∧
        Disjoint (q ⁻¹' {(a : C0)}) (q ⁻¹' {(b : C0)}) ∧
        IsCompact R ∧ j3 e R ∧ frontier R = S ∧
        IsCompact (interior R)ᶜ ∧ j3 e (interior R)ᶜ ∧
        frontier (interior R)ᶜ = S ∧
        (interior R).Nonempty ∧ (interior (interior R)ᶜ).Nonempty ∧
        ∃ eta : ℝ, 0 < eta ∧ 0 < a - 2 * eta ∧
          a + 2 * eta < b - 2 * eta ∧ b + 2 * eta < 4 * 16 ∧
          ∀ U0 : Set X0, IsOpen U0 → S ⊆ U0 →
            ∃ (s : Finset R) (L : SimplicialComplex ℝ (s → ℝ × V3))
              (HB : L.space ≃ₜ frontier R) (c : (s → ℝ × V3) × ℝ → X0),
              L.faces.Finite ∧
              e5 e c (L.space ×ˢ Icc (-1 : ℝ) 1) ∧
              Topology.IsEmbedding
                (fun z : (L.space ×ˢ Icc (-1 : ℝ) 1 : Set ((s → ℝ × V3) × ℝ)) => c z) ∧
              (∀ x : L.space, c ((x : s → ℝ × V3), 0) = HB x) ∧
              (∀ z : (L.space ×ˢ Icc (-1 : ℝ) 1 : Set ((s → ℝ × V3) × ℝ)),
                (c z ∈ frontier R ↔ (z : (s → ℝ × V3) × ℝ).2 = 0) ∧
                (c z ∈ R ↔ 0 ≤ (z : (s → ℝ × V3) × ℝ).2) ∧
                (c z ∈ (interior R)ᶜ ↔ (z : (s → ℝ × V3) × ℝ).2 ≤ 0)) ∧
              ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 / 2 ∧
                MapsTo c (L.space ×ˢ Icc (-delta) delta) U0 ∧
                MapsTo (fun z => q (c z)) (L.space ×ˢ Icc (-delta) delta)
                  (AddCircle.bw6 (4 * 16) (a - eta) (a + eta) ∪
                    AddCircle.bw6 (4 * 16) (b - eta) (b + eta)) ∧
                (∀ eps : ℝ, 0 < eps → eps ≤ delta →
                  IsOpen (c '' (L.space ×ˢ Ioo (-eps) eps))) ∧
                ∃ v : (s → ℝ × V3) × ℝ → ℝ,
                  ContinuousOn v (L.space ×ˢ Icc (-delta) delta) ∧
                  (∀ z ∈ L.space ×ˢ Icc (-delta) delta, (v z : C0) = q (c z)) ∧
                  (∀ z ∈ L.space ×ˢ Icc (-delta) delta, v z ∈ Ioo (0 : ℝ) (4 * 16)) ∧
                  (∀ x ∈ L.space, q (c (x, 0)) ∈ ({(a : C0), (b : C0)} : Set C0)) ∧
                  (∀ x ∈ L.space,
                    (q (c (x, 0)) = (a : C0) → ∀ t ∈ Icc (-delta) delta,
                      |v (x, t) - a| < eta ∧ (v (x, t) = a ↔ t = 0) ∧
                      (a ≤ v (x, t) ↔ 0 ≤ t) ∧ (a < v (x, t) ↔ 0 < t) ∧
                      (v (x, t) < a ↔ t < 0)) ∧
                    (q (c (x, 0)) = (b : C0) → ∀ t ∈ Icc (-delta) delta,
                      |v (x, t) - b| < eta ∧ (v (x, t) = b ↔ t = 0) ∧
                      (v (x, t) ≤ b ↔ 0 ≤ t) ∧ (v (x, t) < b ↔ 0 < t) ∧
                      (b < v (x, t) ↔ t < 0))) ∧
                  ∃ r : ℝ, 0 < r ∧ 2 * r < delta ∧ r < eta / 4 ∧
                    ∃ (D : C(unitInterval × X0, X0)) (w : C(unitInterval × X0, ℝ))
                      (G : C(unitInterval × X0, X0)),
                      (∀ y : X0, D (0, y) = y) ∧
                      (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                        z ∈ L.space ×ˢ Icc (-delta) delta →
                        D (t, c z) = c (z.1, aH4.move r t z.2)) ∧
                      (∀ (t : unitInterval) (y : X0),
                        y ∉ c '' (L.space ×ˢ Ioo (-(2 * r)) (2 * r)) → D (t, y) = y) ∧
                      (∀ (t : unitInterval) (y : X0), y ∈ S → D (t, y) = y) ∧
                      (∀ (t : unitInterval) (y : X0), y ∉ U0 → D (t, y) = y) ∧
                      (∀ (t : unitInterval) (x : s → ℝ × V3), x ∈ L.space →
                        D (t, c (x, 0)) = c (x, 0)) ∧
                      (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                        z ∈ L.space ×ˢ ({-delta, delta} : Set ℝ) → D (t, c z) = c z) ∧
                      (∀ z : (s → ℝ × V3) × ℝ, z ∈ L.space ×ˢ Icc (-r) r →
                        D (1, c z) = c (z.1, 0)) ∧
                      (∀ y : X0, w (0, y) = 0) ∧
                      (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                        z ∈ L.space ×ˢ Icc (-delta) delta →
                        w (t, c z) = (t : ℝ) *
                          (if q (c (z.1, 0)) = (a : C0) then 1 else -1) *
                            aH4.displacement r z.2) ∧
                      (∀ (t : unitInterval) (y : X0),
                        y ∉ c '' (L.space ×ˢ Ioo (-(2 * r)) (2 * r)) → w (t, y) = 0) ∧
                      (∀ (t : unitInterval) (y : X0), y ∈ S → w (t, y) = 0) ∧
                      (∀ (t : unitInterval) (y : X0), y ∉ U0 → w (t, y) = 0) ∧
                      (∀ (t : unitInterval) (x : s → ℝ × V3), x ∈ L.space →
                        w (t, c (x, 0)) = 0) ∧
                      (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                        z ∈ L.space ×ˢ ({-delta, delta} : Set ℝ) → w (t, c z) = 0) ∧
                      (∀ (t : unitInterval) (y : X0), |w (t, y)| ≤ r) ∧
                      (∀ z : (s → ℝ × V3) × ℝ, z ∈ L.space ×ˢ Icc (-r) r →
                        (q (c (z.1, 0)) = (a : C0) → w (1, c z) = z.2) ∧
                        (q (c (z.1, 0)) = (b : C0) → w (1, c z) = -z.2)) ∧
                      (∀ (t : unitInterval) (y : X0),
                        G (t, y) = bzv (w (t, y), f (D (t, y)))) ∧
                      (∀ y : X0, G (0, y) = f y) ∧
                      (∀ (t : unitInterval) (y : X0), y ∈ S → G (t, y) = f y) ∧
                      (∀ (t : unitInterval) (y : X0), y ∉ U0 → G (t, y) = f y) ∧
                      (∀ (t : unitInterval) (y : X0),
                        y ∉ c '' (L.space ×ˢ Ioo (-(2 * r)) (2 * r)) → G (t, y) = f y) ∧
                      (∀ z : (s → ℝ × V3) × ℝ, z ∈ L.space ×ˢ Icc (-r) r →
                        Q (G (1, c z)) = ((Q (f (c (z.1, 0)))).1,
                          q (c (z.1, 0)) +
                            (((if q (c (z.1, 0)) = (a : C0) then 1 else -1) * z.2 : ℝ) : C0))) ∧
                      (∀ t : unitInterval,
                        (fun y => (Q (G (t, y))).2) ⁻¹' {(a : C0)} = q ⁻¹' {(a : C0)} ∧
                        (fun y => (Q (G (t, y))).2) ⁻¹' {(b : C0)} = q ⁻¹' {(b : C0)}) ∧
                      e5 d (fun z => G (1, c z))
                        (L.space ×ˢ Icc (-delta) delta) ∧
                      aa8 e d (bNH
                        ⟨fun y => G (1, y),
                          G.continuous.comp (continuous_const.prodMk continuous_id)⟩) ∧
                      ∃ rho : ℝ, 0 < rho ∧ rho < r ∧
                        (fun y => (Q (G (1, y))).2) ⁻¹'
                          (AddCircle.nV (4 * 16) (a - rho) (a + rho) ∪
                            AddCircle.nV (4 * 16) (b - rho) (b + rho)) ⊆
                          c '' (L.space ×ˢ Ioo (-r) r) ∧
                        (fun y => (Q (G (1, y))).2) ⁻¹'
                            AddCircle.nV (4 * 16) (a - rho) (a + rho) =
                          c '' ({x : s → ℝ × V3 | x ∈ L.space ∧ q (c (x, 0)) = (a : C0)} ×ˢ
                            Icc (-rho) rho) ∧
                        (fun y => (Q (G (1, y))).2) ⁻¹'
                            AddCircle.nV (4 * 16) (b - rho) (b + rho) =
                          c '' ({x : s → ℝ × V3 | x ∈ L.space ∧ q (c (x, 0)) = (b : C0)} ×ˢ
                            Icc (-rho) rho) ∧
                        ∀ t ∈ ({a, b} : Set ℝ),
                          ∃ (J : SimplicialComplex ℝ (s → ℝ × V3))
                            (H : J.space ≃ₜ (q ⁻¹' {(t : C0)} : Set X0))
                            (K : SimplicialComplex ℝ ((s → ℝ × V3) × ℝ)),
                            J.faces.Finite ∧ J ≤ L ∧
                            J.space = {x | x ∈ L.space ∧ q (c (x, 0)) = (t : C0)} ∧
                            (∀ x : J.space, (H x : X0) = c ((x : s → ℝ × V3), 0)) ∧
                            e5 e (fun x => c (x, 0)) J.space ∧
                            K.faces.Finite ∧ K.space = J.space ×ˢ Icc (-rho) rho ∧
                            e5 e c K.space ∧
                            Topology.IsEmbedding (fun z : K.space => c z) ∧
                            (∀ eps : ℝ, 0 < eps → eps ≤ delta →
                              IsOpen (c '' (J.space ×ˢ Ioo (-eps) eps))) ∧
                            (fun y => (Q (G (1, y))).2) ⁻¹'
                                AddCircle.nV (4 * 16) (t - rho) (t + rho) =
                              c '' K.space := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨hSa, hna, hSb, hnb,
    hdisjoint, hR, he, cW, aec, bNG, bTn,
    hne, bzw, eta, jh, din, csp, aam, acg⟩ :=
    acBC e d hd phi jw F a b ha hab hb he0 boM
  refine ⟨hSa, hna, hSb, hnb,
    hdisjoint, hR, he, cW, aec, bNG, bTn,
    hne, bzw, eta, jh, din, csp, aam, ?_⟩
  intro U0 hU0 dJF
  obtain ⟨s, L, HB, c, hL, hc, hi, hbase, hmarks,
    delta, hdelta, ct0, hcU, hcA, hopen,
    v, hvc, hval, p8, ae0, ajv,
    r, hr, oT, boA, D, w, G,
    asP, cFk, b2u, hDS, bDS, b7F, cXc, bIX,
    ara, cM9, aZh, hwS, b5C, cLD, cMH, a8M, cyn,
    bsS, aoQ, hGS, anQ, a7m, cBA, ao2, apA, ao4,
    rho, jD, bQk, hpre, duL, cWr⟩ := acg U0 hU0 dJF
  refine ⟨s, L, HB, c, hL, hc, hi, hbase, hmarks,
    delta, hdelta, ct0, hcU, hcA, hopen,
    v, hvc, hval, p8, ae0, ajv,
    r, hr, oT, boA, D, w, G,
    asP, cFk, b2u, hDS, bDS, b7F, cXc, bIX,
    ara, cM9, aZh, hwS, b5C, cLD, cMH, a8M, cyn,
    bsS, aoQ, hGS, anQ, a7m, cBA, ao2, apA, ao4,
    rho, jD, bQk, hpre, duL, cWr, ?_⟩
  intro t ht
  have acBD : (t : C0) ∈ ({(a : C0), (b : C0)} : Set C0) := by
    rcases ht with rfl | rfl <;> simp
  obtain ⟨J, H, hJ, hJL, hJs, hH, hzero, bJL, cRD⟩ :=
    L.acar hL HB (rG phi)
      ((finite_singleton (b : C0)).insert (a : C0)) cW hc hi hbase
      (show delta ≤ 1 by linarith) hopen acBD
  obtain ⟨K, hK, hKs, hcK, hiK⟩ := bJL rho jD (show rho ≤ delta by linarith)
  refine ⟨J, H, K, hJ, hJL, hJs, hH, hzero, hK, hKs, hcK, hiK, cRD, ?_⟩
  rw [hKs, hJs]
  rcases ht with rfl | rfl
  · exact duL
  · exact cWr
end PoincareMT.aY.cdw
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Metric Topology wZ
open PoincareMT.aY PoincareMT.aY.dO PoincareMT.aY.dO.afx
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
variable {U M ι : Type*} [Qb U] [Qd ℝ U]
  [Qc M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
theorem aci2
    {t : Stage e S f r C} {R : Set M} {F : Bool → Set M}
    (j : (V1 × V2) → t.Carrier) (original : C(source, R))
    (hj : e5 t.charts j source)
    (hemb : IsEmbedding (fun x : source => j x))
    (hvalue : ∀ x : source, (original x : M) = t.projection (j x))
    (hmark : ∀ b (z : sphere (0 : V2) 1), t.projection (j (endpoint b, z)) ∈ F b)
    (anv : ∀ b, ¬ (a8s original b).Nullhomotopic)
    (kZ : ∀ x : source, j x ∈ frontier (t.projection ⁻¹' R) ↔
      (x : V1 × V2).1 ∈ sphere (0 : V1) 1) :
    Nonempty (bVl t R F) := by
  obtain ⟨K, _, hKs⟩ := dIE
  have hjK : e5 t.charts j K.space := hKs.symm ▸ hj
  have e4Y : IsEmbedding (fun x : K.space => j x) :=
    hemb.comp (Homeomorph.setCongr hKs).isEmbedding
  have wD : MapsTo j K.space (t.projection ⁻¹' R) := by
    intro x hx
    change t.projection (j x) ∈ R
    rw [← hvalue ⟨x, hKs.subset hx⟩]
    exact (original ⟨x, hKs.subset hx⟩).property
  obtain ⟨period, H, g, _, _, clF, hHr, abw, hgi, _, hgp, hgm, _⟩ :=
    ruL (F := fun b => t.projection ⁻¹' F b)
      K hKs hjK e4Y wD
      (fun x => kZ ⟨x, hKs.subset x.property⟩) hmark
  let af8 : C(Ann, source) :=
    ⟨fun x => (Homeomorph.setCongr hKs) (H x),
      (Homeomorph.setCongr hKs).continuous.comp H.continuous⟩
  let d0u := original.comp af8
  refine ⟨{
    map := g
    original := d0u
    bKi := ?_
    afd := abw
    embedding := hgi
    proper := hgp
    mark := hgm
    essential := ?_ }⟩
  · intro x
    exact (hvalue (af8 x)).trans (congrArg t.projection (clF x).symm)
  · intro b hn
    apply anv b
    have hcomp : (a2h d0u b).comp ⟨period.symm, period.symm.continuous⟩ =
        a8s original b := by
      apply ContinuousMap.ext
      intro z
      apply congrArg original
      apply Subtype.ext
      change (H (ab3 b (period.symm z)) : V1 × V2) = _
      rw [hHr, period.apply_symm_apply]
      rfl
    exact hcomp ▸ hn.comp_left ⟨period.symm, period.symm.continuous⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
open PoincareMT.aY PoincareMT.aY.dO
namespace Geometry.aaU
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
theorem bVl.aci5
    {U M ι : Type*} [Qb U] [Qd ℝ U]
    [Qc M] {e : ι → Qa M V3}
    {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C R : Set M}
    {F : Bool → Set M} {s : Stage e S f r C}
    (A : bVl s R F) (hs : IsOpenEmbedding s.projection) :
    ∃ j : P2 → M, e5 e j Ann ∧
      IsEmbedding (fun x : Ann => j x) ∧ MapsTo j Ann R ∧
      (∀ x : Ann, j x = (A.original x : M)) ∧
      (∀ x : Ann, j x ∈ frontier R ↔ depth 8 (x : P2) = -1 ∨ depth 8 (x : P2) = 1) ∧
      (∀ b z, j (ab3 b z) ∈ F b) ∧
      ∀ b, ¬ (a2h A.original b).Nullhomotopic := by
  refine ⟨s.projection ∘ A.map, ?_, hs.isEmbedding.comp A.embedding,
    A.region, fun x => (A.bKi x).symm, ?_, A.mark, A.essential⟩
  · exact A.afd.project s.bbv s.projection.continuous s.bxG
      (fun k x _ => congrFun (s.ci8 k) x)
  · intro x
    have hh := A.proper x
    rwa [s.bNu] at hh
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
open PoincareMT.aY PoincareMT.aY.dO
namespace Geometry.aaU
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
variable {U M ι : Type*} [Qb U] [Qd ℝ U]
  [Qc M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
theorem bVl.acyN
    {t : Stage e S f r C} {R : Set M} {F : Bool → Set M}
    (A : bVl t R F)
    (x : Ann) (hx : depth 8 (x : P2) = -1 ∨ depth 8 (x : P2) = 1) :
    t.projection (A.map x) ∈ F false ∪ F true := by
  rcases hx with hx | hx
  · have hm : x ∈ range (ab3 false) := by
      rw [beC]
      exact hx
    obtain ⟨z, rfl⟩ := hm
    exact Or.inl (A.mark false z)
  · have hm : x ∈ range (ab3 true) := by
      rw [beC]
      exact hx
    obtain ⟨z, rfl⟩ := hm
    exact Or.inr (A.mark true z)
theorem bVl.acyL
    {s t : Stage e S f r C} (step : Step s t)
    {R : Set M} {F : Bool → Set M}
    (A : bVl t R F)
    (he : j3 e R) (hF : ∀ b, F b ⊆ frontier R)
    (hopen : ∀ b, IsOpen ((Subtype.val : frontier R → M) ⁻¹' F b)) :
    ∃ K B : SimplicialComplex ℝ P2,
      K.space = Ann ∧ B.space = {x | depth 8 x = -1 ∨ depth 8 x = 1} ∧
      Nonempty (aLz step K B A.map R (F false ∪ F true)) := by
  exact step.acxk he
    (union_subset (hF false) (hF true)) ((hopen false).union (hopen true))
    A.afd A.embedding A.region A.proper A.acyN
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "O" => (Set.ofPred (fun x : P2 ↦ x ∈ Ann ∧ depth 8 x = -1))
theorem aczb
    {X : Type*} [Qc X] (original : C(Ann, X))
    (rim : C(O, X)) (hval : ∀ z : O, rim z = original ⟨z, z.property.1⟩)
    (hnon : ¬ rim.Nullhomotopic) :
    ∀ b, ¬ (a2h original b).Nullhomotopic := by
  have o9 : ¬ (a2h original false).Nullhomotopic := by
    obtain ⟨H, anh⟩ := mTn false
    let q : C(O, Circle) :=
      { toFun z := H.symm ⟨⟨z, z.property.1⟩, z.property.2⟩
        continuous_toFun := H.symm.continuous.comp (by fun_prop) }
    have heq : (a2h original false).comp q = rim := by
      apply ContinuousMap.ext
      intro z
      have he : ab3 false (q z) = (⟨z, z.property.1⟩ : Ann) :=
        (anh (q z)).symm.trans (congrArg Subtype.val (H.apply_symm_apply _))
      change original (ab3 false (q z)) = rim z
      rw [he]
      exact (hval z).symm
    intro aag
    exact hnon (heq ▸ aag.comp_left q)
  have hom : (a2h original false).Homotopy (a2h original true) :=
    { toFun z := original (bYZ z)
      continuous_toFun := original.continuous.comp bYZ.continuous
      map_zero_left z := by rw [gUA]; rfl
      map_one_left z := by rw [gUB]; rfl }
  intro b
  cases b
  · exact o9
  · rintro ⟨x, hx⟩
    exact o9 ⟨x, (show (a2h original false).Homotopic
      (a2h original true) from ⟨hom⟩).trans hx⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "A" => (ℝ × ℝ)
variable {U M ι : Type*} [Qb U] [Qd ℝ U]
  [Qc M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K : SimplicialComplex ℝ A} {j : A → t.Carrier} {R : Set M}
theorem Step.acxJ
    (step : Step s t) (hK : K.faces.Finite)
    (hj : e5 t.charts j K.space)
    (hji : IsEmbedding (fun x : K.space => j x))
    (kZ : ∀ x ∈ K.space,
      j x ∈ frontier (t.projection ⁻¹' R) ↔ x ∈ frontier K.space)
    (a b : K.space) (hab : a ≠ b) (hpair : (step.projection ∘ step.inclusion ∘ j) a = (step.projection ∘ step.inclusion ∘ j) b)
    (aRV : (step.projection ∘ step.inclusion ∘ j) a ∈ interior (s.projection ⁻¹' R))
    {W : Set s.Carrier} (hW : IsOpen W) (haW : (step.projection ∘ step.inclusion ∘ j) a ∈ W) :
    ∃ (w : a3z (step.projection ∘ step.inclusion))
      (c : V3 ≃L[ℝ] C3) (Q : Qa s.Carrier V3),
      j a ∈ w.left.source ∧ j b ∈ w.right.source ∧
      (step.projection ∘ step.inclusion ∘ j) a ∈ Q.source ∧ Q ((step.projection ∘ step.inclusion ∘ j) a) = 0 ∧
      Q.source ⊆ W ∩ (interior (s.projection ⁻¹' R) ∩ w.target) ∧
      (∀ k, (s.charts k).symm.trans Q ∈ jz V3) ∧
      (∀ k, (t.charts k).symm.trans (w.left.trans Q) ∈ jz V3 ∧
        (t.charts k).symm.trans (w.right.trans Q) ∈ jz V3) ∧
      (step.projection ∘ step.inclusion) ⁻¹' Q.source =
        (w.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' Q.source) ∪
          (w.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' Q.source) ∧
      (∀ y ∈ Q.source, y ∈ (step.projection ∘ step.inclusion) ''
        (j '' K.space ∩ w.left.source) ↔ (c (Q y)).2 = 0) ∧
      ∀ J : SimplicialComplex ℝ V3, J.faces.Finite → J.space ⊆ Q.target →
        ∃ (P : SimplicialComplex ℝ V3) (g : V3 → A) (v : V3 → V2),
          P.faces.Finite ∧ P.space = (w.right.trans Q) ''
            (j '' K.space ∩ (w.right.trans Q).source) ∩ J.space ∧
          fF g P.space ∧ MapsTo g P.space K.space ∧
          (∀ z ∈ P.space, j (g z) ∈ (w.right.trans Q).source ∧
            (w.right.trans Q) (j (g z)) = z) ∧
          (∀ z ∈ K.space, j z ∈ (w.right.trans Q).source →
            (w.right.trans Q) (j z) ∈ J.space →
              g ((w.right.trans Q) (j z)) = z) ∧
          fF v P.space ∧ InjOn v P.space ∧
          ∀ z ∈ P.space, z ∈ interior J.space → v z ∈ interior (v '' P.space) := by
  obtain ⟨w, c, Q, hal, hbr, haQ, hQzero, hQW, akn, bfn, oL, adH, _⟩ :=
    step.acxK hK hj hji kZ a b hab hpair aRV hW haW
  obtain ⟨q, F, hqs, abR, hF, _⟩ := rBG K.space b
  have aSS (x : K.space) (hx : j x ∈ (w.right.trans Q).source) : x ∈ q.source := by
    rw [hqs]
    change (x : A) ∈ interior K.space
    by_contra hn
    have hf := (kZ x x.property).mpr ⟨subset_closure x.property, hn⟩
    rw [step.frontier_preimage R] at hf
    have hpQ : (step.projection ∘ step.inclusion) (j x) ∈ Q.source :=
      (congrFun w.arF (j x)) ▸ hx.2
    exact hf.2 (hQW hpQ).2.1
  refine ⟨w, c, Q, hal, hbr, haQ, hQzero, hQW, akn, bfn, oL, adH, ?_⟩
  intro J hJ hJQ
  have eig : J.space ⊆ (w.right.trans Q).target := by
    intro z hz
    refine ⟨hJQ hz, ?_⟩
    change Q.symm z ∈ w.right.target
    rw [w.bG6]
    exact (hQW (Q.map_target (hJQ hz))).2.2
  obtain ⟨P, g, v, hP, hPs, hg, hgK, hright, hleft, hv, hvi, _, hint⟩ :=
    q7q K hK hj
      (fun x hx y hy hxy => congrArg Subtype.val (hji.injective
        (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy))
      (w.right.trans Q) (fun k => (bfn k).2) q (interior K.space) F
      hqs abR hF aSS J hJ eig
  exact ⟨P, g, v, hP, hPs, hg, hgK, hright, hleft, hv, hvi, hint⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*}
  [Qb U] [Qd ℝ U]
  [Qb V] [Qd ℝ V]
  [Qc M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K₀ A₀ : SimplicialComplex ℝ V} {j : V → t.Carrier} {R wS : Set M}
namespace aLz
def bnM (D : aLz step K₀ A₀ j R wS) : Set (V × V) :=
  {z | z ∈ D.relation.space ∧ D.projected z.1 ∈ D.cw7}
theorem acxo (D : aLz step K₀ A₀ j R wS) :
    D.bnM.Finite := by
  apply D.acxp.subset
  intro z hz
  have h := D.e2e.subset hz.1
  refine ⟨D.ayU.symm.subset h.1, D.ayU.symm.subset h.2.1, ?_, hz.2⟩
  simpa only [projected, endpoint, ← D.dYI, Function.comp_apply] using h.2.2.1
theorem rBA (D : aLz step K₀ A₀ j R wS) :
    D.bnM ⊆ D.relation.space := fun _ hz => hz.1
theorem ksE
    (D : aLz step K₀ A₀ j R wS)
    {x y : V} (hx : x ∈ D.K.space) (hy : y ∈ D.K.space) (hne : x ≠ y)
    (hxy : D.projected x = D.projected y) :
    (x, y) ∈ D.bnM ↔ D.projected x ∈ D.cw7 := by
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  apply D.e2e.symm.subset
  refine ⟨D.ayU.subset hx, D.ayU.subset hy, ?_, hne⟩
  simpa only [projected, endpoint, ← D.dYI, Function.comp_apply] using hxy
end aLz
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
theorem acpv
    {X : Type*} [Qc X] (f : C(Ann, X))
    {n : ℕ} (P : Polygon P2 (n + 3))
    (hP : P.vH) (hi : Function.Injective P)
    (fq : ∀ x ∈ P.boundary ℝ, -1 < depth 8 x ∧ depth 8 x < 1)
    (aZe : aeD 8 1 ⊆ P.inside)
    (boundary : C(P.boundary ℝ, X))
    (hvalue : ∀ x : P.boundary ℝ, boundary x =
      f ⟨x, arO.mpr
        ⟨(fq x x.property).1.le, (fq x x.property).2.le⟩⟩)
    (aag : boundary.Nullhomotopic) :
    (a2h f false).Nullhomotopic := by
  obtain ⟨outer, _, _, _, ho0, ho1, _, _, hcover, _⟩ :=
    iSG P hP hi
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (2 : ℝ) * 1 < 8)
      fq aZe
  have hout : aeD 8 (-1) \ P.inside ⊆ Ann := by
    intro x hx
    rw [← hcover]
    exact Or.inl hx
  let inclusion : C((aeD 8 (-1) \ P.inside : Set P2), Ann) :=
    ContinuousMap.inclusion hout
  let F : C(Ann, X) := f.comp (inclusion.comp ⟨outer, outer.continuous⟩)
  let inner : C(Circle, P.boundary ℝ) :=
    ⟨fun z => ⟨outer (ab3 true z), (ho1 _).mp (bcZ true z)⟩,
      (continuous_subtype_val.comp (outer.continuous.comp
        (b3t true))).subtype_mk _⟩
  have hinner : boundary.comp inner = a2h F true := by
    apply ContinuousMap.ext
    intro z
    exact hvalue (inner z)
  have acpw : (a2h F true).Nullhomotopic :=
    hinner ▸ aag.comp_left inner
  have hom : (a2h F false).Homotopy (a2h F true) := {
    toFun := fun z => F (bYZ z)
    continuous_toFun := F.continuous.comp bYZ.continuous
    map_zero_left := fun z => by rw [gUA]; rfl
    map_one_left := fun z => by rw [gUB]; rfl }
  have acpx : (a2h F false).Nullhomotopic := by
    obtain ⟨x, hx⟩ := acpw
    exact ⟨x, (show (a2h F false).Homotopic
      (a2h F true) from ⟨hom⟩).trans hx⟩
  have lW (z : Circle) : (ab3 false z : P2) ∈
      aeD 8 (-1) \ P.inside := by
    have hd : depth 8 (ab3 false z : P2) = -1 := bcZ false z
    refine ⟨(a0d _ _ _).mpr hd.ge, ?_⟩
    intro hp
    have hh := (bgn _ _ _).mp
      ((dX3 P hP hi fq).2.1 (subset_closure hp))
    change -1 < depth 8 (ab3 false z : P2) at hh
    linarith
  let neH : C(Circle, (aeD 8 (-1) \ P.inside : Set P2)) :=
    ⟨fun z => ⟨ab3 false z, lW z⟩,
      (continuous_subtype_val.comp (b3t false)).subtype_mk _⟩
  obtain ⟨neI, hrv⟩ := mTn false
  let pullback : C(Circle, {x : Ann | depth 8 (x : P2) = -1}) :=
    ⟨fun z => ⟨outer.symm (neH z), (ho0 _).mpr (by
        rw [outer.apply_symm_apply]
        exact bcZ false z)⟩,
      (outer.symm.continuous.comp neH.continuous).subtype_mk _⟩
  let q : C(Circle, Circle) :=
    (⟨neI.symm, neI.symm.continuous⟩ : C(_, Circle)).comp pullback
  have hq (z : Circle) : ab3 false (q z) = outer.symm (neH z) :=
    (hrv (q z)).symm.trans (congrArg Subtype.val (neI.apply_symm_apply (pullback z)))
  have heq : (a2h F false).comp q = a2h f false := by
    apply ContinuousMap.ext
    intro z
    change f (inclusion (outer (ab3 false (q z)))) = f (ab3 false z)
    rw [hq, outer.apply_symm_apply]
    rfl
  exact heq ▸ acpx.comp_left q
theorem aaOr
    {X : Type*} [Qc X] (f : C(Ann, X))
    (anv : ¬ (a2h f false).Nullhomotopic)
    {n : ℕ} (P : Polygon P2 (n + 3))
    (hP : P.vH) (hi : Function.Injective P)
    (fq : ∀ x ∈ P.boundary ℝ, -1 < depth 8 x ∧ depth 8 x < 1)
    (boundary : C(P.boundary ℝ, X))
    (hvalue : ∀ x : P.boundary ℝ, boundary x =
      f ⟨x, arO.mpr
        ⟨(fq x x.property).1.le, (fq x x.property).2.le⟩⟩)
    (aag : boundary.Nullhomotopic) :
    c8 P2 (closure P.inside) (P.boundary ℝ) ∧
      closure P.inside ⊆ {x : P2 | -1 < depth 8 x ∧ depth 8 x < 1} := by
  obtain ⟨hball, _, aZe | lU⟩ := dX3 P hP hi fq
  · exact (anv (acpv f P hP hi
      fq aZe boundary hvalue aag)).elim
  · exact ⟨hball, lU⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ _root_.dO
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
theorem acqx
    {E F X ι : Type*} [Qb E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb F] [Qd ℝ F]
    [FiniteDimensional ℝ F] [Qc X]
    (a : E ≃L[ℝ] P2) (e : ι → Qa X F)
    {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L)
    (A : Fin 2 → Set E) (c : ∀ j, m9 L d ≃ₜ A j)
    (hc : ∀ j, (c j).f8) (f : Fin 2 → E → X) (τ : C3 → X)
    (hτ : e5 e τ (aeU L d))
    (abD : ∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L)))
    (hvalue : ∀ (j : Fin 2) (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
      f j (c j ⟨aen L (by linarith) ((s : AddCircle (4 * L)), u),
        ax1 hd oT _ u⟩) =
        τ (PoincareMT.aY.dO.a05 j u, s)) :
    ∃ (B : ∀ j, azb L d (A j)) (τ' : C3 → X),
      e5 e τ' (aeU L d) ∧
      τ' '' aeU L d = τ '' aeU L d ∧
      (∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
        τ' z = τ' w ↔ z.1 = w.1 ∧
          (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L))) ∧
      (∃ r₀ r₁ : Bool, τ' = τ ∘ cWm r₀ r₁) ∧
      (∀ j p, depth L ((c j).symm ((B j).chart p)) = 0 ↔ depth L p = 0) ∧
      ∀ (j : Fin 2) (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        f j ((B j).chart ⟨aen L (by linarith) ((s : AddCircle (4 * L)), u),
          ax1 hd oT _ u⟩) =
          τ' (PoincareMT.aY.dO.a05 j u, s) := by
  classical
  choose m n P I rev hP hPi hI hIi hn hreg r b hr hb hbi atC eDF hout hin p8
    using fun j ↦ q9V a hd oT (c j) (hc j)
  let b' (j : Fin 2) := (b j).trans (Homeomorph.setCongr (hreg j).symm)
  have hb' (j : Fin 2) : (b' j).f8 := by
    obtain ⟨g, hg, hbg⟩ := hb j
    exact ⟨g, hg, hbg⟩
  let B (j : Fin 2) : azb L d (A j) :=
    ⟨m j, n j, P j, I j, hP j, hPi j, hI j, hIi j, hn j, hreg j,
      b' j, hb' j, hout j, hin j⟩
  let τ' := τ ∘ cWm (rev 0) (rev 1)
  obtain ⟨hPL, him, bPQ⟩ := q9Q e (by linarith) hd
    (rev 0) (rev 1) τ hτ abD
  refine ⟨B, τ', hPL, him, bPQ, ⟨rev 0,rev 1,rfl⟩, ?_, ?_⟩
  · intro j p
    have hcp : (B j).chart p = c j (r j p) := Subtype.ext (atC j p)
    rw [hcp, (c j).symm_apply_apply, eDF]
    cases rev j <;> simp
  intro j s hs u
  let v : Icc (-d) d := ⟨if rev j then -(u : ℝ) else u, by
    split_ifs <;> constructor <;> linarith [u.property.1, u.property.2]⟩
  have heq : r j ⟨aen L (by linarith) ((s : AddCircle (4 * L)), u),
      ax1 hd oT _ u⟩ =
      ⟨aen L (by linarith) ((s : AddCircle (4 * L)), v),
        ax1 hd oT _ v⟩ := Subtype.ext (p8 j s hs u)
  change f j (b j _) = _
  rw [atC, heq, hvalue j s hs v]
  apply congrArg τ
  apply Prod.ext
  · change PoincareMT.aY.dO.a05 j v =
      cWl (rev 0) (rev 1) (PoincareMT.aY.dO.a05 j u)
    rw [q9P]
    fin_cases j <;> rfl
  · rfl
end PoincareMT.aY.dO.Annuli.aH2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Metric Topology
namespace PoincareMT.aY
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
open dO.afx
theorem actY
    {X ι : Type*} [Qc X]
    {e : ι → Qa X V3} {R S₀ : Set X}
    (M : R ≃ₜ R) (hM : aa8 e e (⟨M, M.continuous⟩ : C(R, R)))
    (cW : ∀ x : R, (M x : X) ∈ frontier R ↔ (x : X) ∈ frontier R)
    (hfix : ∀ x : R, (x : X) ∈ S₀ → M x = x)
    (f : Bool → V1 × V2 → X)
    (hf : ∀ b, e5 e (f b) source)
    (hi : ∀ b, InjOn (f b) source)
    (hR : ∀ b, MapsTo (f b) source R)
    (kZ : ∀ b x, x ∈ source →
      (f b x ∈ frontier R ↔ x.1 ∈ sphere (0 : V1) 1))
    (jG : ∀ b (u : Q2), f b (endpoint false, u) ∈ S₀) :
    ∃ j : Bool → V1 × V2 → X,
      j false = f false ∧
      j true = ej6 M ∘ f true ∧
      (∀ b, e5 e (j b) source) ∧
      (∀ b, InjOn (j b) source) ∧
      (∀ b, MapsTo (j b) source R) ∧
      (∀ b x, x ∈ source →
        (j b x ∈ frontier R ↔ x.1 ∈ sphere (0 : V1) 1)) ∧
      (∀ b (u : Q2), j b (endpoint false, u) = f b (endpoint false, u)) ∧
      (∀ u : Q2, j false (endpoint true, u) = f false (endpoint true, u)) ∧
      (∀ u : Q2, j true (endpoint true, u) =
        (M ⟨f true (endpoint true, u), hR true
          ⟨sphere_subset_closedBall (aOb true), u.property⟩⟩ : X)) := by
  classical
  let j : Bool → V1 × V2 → X := fun b =>
    if b then ej6 M ∘ f true else f false
  have hval (x : V1 × V2) (hx : x ∈ source) :
      j true x = (M ⟨f true x, hR true hx⟩ : X) := by
    exact nfv M ⟨f true x, hR true hx⟩
  have bJ1 : e5 e (j true) source := by
    obtain ⟨K, hK, hKs⟩ := dIE
    let u : Q2 := ⟨fun _ => 1, by simp⟩
    let x₀ : R := ⟨f true (endpoint false, u), hR true
      ⟨sphere_subset_closedBall (aOb false), u.property⟩⟩
    have hh := hM.rAA K hK x₀ (f true)
      (hKs.symm ▸ hf true) (hKs.symm ▸ hR true)
    exact hKs ▸ hh
  refine ⟨j, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    cases b
    · exact hf false
    · exact bJ1
  · intro b
    cases b
    · exact hi false
    · exact (rAB M.injective).injOn.comp (hi true)
        (mapsTo_univ _ _)
  · intro b x hx
    cases b
    · exact hR false hx
    · rw [hval x hx]
      exact (M ⟨f true x, hR true hx⟩).property
  · intro b x hx
    cases b
    · exact kZ false x hx
    · rw [hval x hx, cW]
      exact kZ true x hx
  · intro b u
    cases b
    · rfl
    · rw [hval _ ⟨sphere_subset_closedBall (aOb false), u.property⟩,
        hfix _ (jG true u)]
  · intro u
    rfl
  · intro u
    exact hval _ ⟨sphere_subset_closedBall (aOb true), u.property⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem acr6
    {E X ι : Type*} [Qb E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qf E] [Qc X] [T2Space X]
    {e : ι → Qa X V3}
    (Source : SimplicialComplex ℝ (ℝ × ℝ)) (axH : Source.faces.Finite)
    {f : (ℝ × ℝ) → X} (hf : e5 e f Source.space)
    (hfi : InjOn f Source.space)
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hgc : Qe g K.space) (hgi : InjOn g K.space)
    (hSV : Disjoint (f '' Source.space) (g '' K.vertices))
    (faces : Finset (K.acf 3))
    (alO : ∀ s ∈ faces, ∀ a ∈ K.faces, a ⊆ s.1 → a.card = 2 →
      (f '' Source.space ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (k9 : ∀ s ∈ faces, ∀ a ∈ K.faces, a ⊆ s.1 → a.card = 2 →
      apP e (f '' Source.space) K g a)
    (mark : Set X)
    (lW : ∀ x ∈ Source.space, x ∉ interior Source.space → f x ∈ mark)
    (Q : K.acf 3 → Qa X V3)
    (hQ : ∀ s ∈ faces, ∀ i, (e i).symm.trans (Q s) ∈ jz V3)
    (dWo : ∀ s ∈ faces, Disjoint (Q s).source mark)
    (A : K.acf 3 → E →ᴬ[ℝ] V3)
    (hmap : ∀ s ∈ faces, MapsTo g (convexHull ℝ (s.1 : Set E)) (Q s).source)
    (hA : ∀ s ∈ faces, EqOn ((Q s) ∘ g) (A s) (convexHull ℝ (s.1 : Set E))) :
    ∃ (F : X ≃ₜ X) (W : Set X),
      IsOpen W ∧ EqOn F id W ∧ EqOn F id mark ∧
      (∀ a ∈ K.faces, a.card ≤ 3 → (∀ s ∈ faces, s.1 ≠ a) →
        g '' convexHull ℝ (a : Set E) ⊆ W) ∧
      (∀ a ∈ K.faces, a.card ≤ 2 → g '' convexHull ℝ (a : Set E) ⊆ W) ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      e5 e (F ∘ f) Source.space ∧
      (∀ x ∈ Source.space, x ∉ interior Source.space → F (f x) = f x) ∧
      ∀ s ∈ faces, eBP (Q s) (F '' (f '' Source.space))
        (g '' convexHull ℝ (s.1 : Set E)) (convexHull ℝ ((A s) '' (s.1 : Set E))) := by
  classical
  let sk : Set X := ⋃ a ∈ K.faces, ⋃ (_ : a.card ≤ 2), g '' convexHull ℝ (a : Set E)
  have agu : g '' K.vertices ⊆ sk := by
    rintro _ ⟨v, hv, rfl⟩
    exact mem_iUnion₂.mpr ⟨{v}, hv, mem_iUnion.mpr ⟨by simp, by simp⟩⟩
  have u6 (a : Finset E) (ha : a ∈ K.faces) (ha2 : a.card ≤ 2) :
      g '' convexHull ℝ (a : Set E) ⊆ sk :=
    fun _ hx => mem_iUnion₂.mpr ⟨a, ha, mem_iUnion.mpr ⟨ha2, hx⟩⟩
  have hid : ∀ i j, (e i).symm.trans
      ((Homeomorph.refl X).toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3 := by
    intro i j
    change (e i).symm.trans ((OpenPartialHomeomorph.refl X).trans (e j)) ∈ _
    simpa only [OpenPartialHomeomorph.refl_trans] using he i j
  have agz : ∀ t : Finset (K.acf 3), t ⊆ faces →
      ∃ (F : X ≃ₜ X) (W : Set X),
        IsOpen W ∧ sk ⊆ W ∧ EqOn F id W ∧ EqOn F id mark ∧
        (∀ a ∈ K.faces, a.card ≤ 3 → (∀ s ∈ faces, s.1 ≠ a) →
          g '' convexHull ℝ (a : Set E) ⊆ W) ∧
        (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
          jz V3) ∧
        (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
          jz V3) ∧
        ∀ s ∈ t, eBP (Q s) (F '' (f '' Source.space))
          (g '' convexHull ℝ (s.1 : Set E)) (convexHull ℝ ((A s) '' (s.1 : Set E))) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨Homeomorph.refl X, univ, isOpen_univ, subset_univ _,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => subset_univ _, hid, hid, by simp⟩
    | @insert s t hst ih =>
      intro hsub
      have fyK := hsub (Finset.mem_insert_self s t)
      obtain ⟨F, W, hW, e5u, hfix, hmark, i2F, akw, auc, dgo⟩ :=
        ih (fun _ hx => hsub (Finset.mem_insert_of_mem hx))
      have hFW (x : X) (hx : x ∈ W) :
          x ∈ F '' (f '' Source.space) ↔ x ∈ f '' Source.space := by
        constructor
        · rintro ⟨y, hy, hyx⟩
          exact F.injective (hyx.trans (hfix hx).symm) ▸ hy
        · exact fun hxS => ⟨x, hxS, hfix hx⟩
      have bhU : (F ∘ f) '' Source.space = F '' (f '' Source.space) :=
        (image_image F f Source.space).symm
      have bLS := hf.cwp Source axH F hcover akw
      have acr8 : Disjoint ((F ∘ f) '' Source.space) (g '' K.vertices) := by
        rw [bhU]
        exact disjoint_left.mpr (fun x hx hv => disjoint_left.mp hSV
          ((hFW x (e5u (agu hv))).mp hx) hv)
      have iMm (a : Finset E) (ha : a ∈ K.faces) (has : a ⊆ s.1) (ha2 : a.card = 2) :
          ((F ∘ f) '' Source.space ∩ g '' convexHull ℝ (a : Set E)).Finite := by
        have hh : (F ∘ f) '' Source.space ∩ g '' convexHull ℝ (a : Set E) =
            f '' Source.space ∩ g '' convexHull ℝ (a : Set E) := by
          rw [bhU]
          ext x
          exact and_congr_left (fun hx => hFW x (e5u (u6 a ha ha2.le hx)))
        rw [hh]
        exact alO s fyK a ha has ha2
      have acr9 (a : Finset E) (ha : a ∈ K.faces) (has : a ⊆ s.1) (ha2 : a.card = 2) :
          apP e ((F ∘ f) '' Source.space) K g a := by
        rw [bhU]
        apply (k9 s fyK a ha has ha2).eBn F hW.isClosed_compl
        · exact disjoint_left.mpr (fun x hx hxe => hx (e5u (u6 a ha ha2.le hxe)))
        · simpa only [compl_compl] using hfix
      have d5s (x : ℝ × ℝ) (hx : x ∈ Source.space)
          (hxQ : (F ∘ f) x ∈ (Q s).source) : x ∈ interior Source.space := by
        by_contra hn
        have hxm := lW x hx hn
        change F (f x) ∈ (Q s).source at hxQ
        rw [hmark hxm] at hxQ
        exact disjoint_left.mp (dWo s fyK) hxQ hxm
      obtain ⟨dQ, V, hV, gRt, acsa, fs2, b28, dmJ, arx⟩ :=
        acsb Source axH bLS
          (fun x hx y hy hxy => hfi hx hy (F.injective hxy)) he
          K hK g hgc hgi acr8 s.2.1 s.2.2
          iMm acr9
          (Q s) (hQ s fyK) d5s (A s) (hmap s fyK) (hA s fyK)
      have hskV : sk ⊆ V := by
        intro x hx
        obtain ⟨a, ha, hx⟩ := mem_iUnion₂.mp hx
        obtain ⟨ha2, hx⟩ := mem_iUnion.mp hx
        exact fs2 a ha (by omega) (fun h => by rw [h, s.2.2] at ha2; omega) hx
      have acsd : EqOn dQ id mark := fun x hx =>
        acsa (fun hxQ => disjoint_left.mp (dWo s fyK) hxQ hx)
      let F' := F.trans dQ
      have himage (B : Set X) : F' '' B = dQ '' (F '' B) := by
        rw [image_image]
        rfl
      obtain ⟨mGT, acse⟩ := iNA
        e hcover F dQ akw auc b28 dmJ
      refine ⟨F', W ∩ V, hW.inter hV, subset_inter e5u hskV, ?_, ?_, ?_,
        mGT, acse, ?_⟩
      · intro x hx
        change dQ (F x) = x
        simpa only [hfix hx.1, id_eq] using gRt hx.2
      · intro x hx
        change dQ (F x) = x
        simpa only [hmark hx, id_eq] using acsd hx
      · intro a ha ha3 hnot
        exact subset_inter (i2F a ha ha3 hnot)
          (fs2 a ha ha3 (hnot s fyK).symm)
      · intro q hq
        rcases Finset.mem_insert.mp hq with hqs | hqt
        · subst q
          simpa only [himage, bhU] using arx
        · have hqs : q.1 ≠ s.1 := by
            intro hh
            exact hst (Subtype.ext hh ▸ hqt)
          have hh := (dgo q hqt).mFR dQ hV
            (fs2 q.1 q.2.1 q.2.2.le hqs) gRt
          simpa only [himage] using hh
  obtain ⟨F, W, hW, e5u, hfix, hmark, i2F, akw, auc, dgo⟩ :=
    agz faces (Subset.refl _)
  exact ⟨F, W, hW, hfix, hmark, i2F, fun a ha ha2 => (u6 a ha ha2).trans e5u,
    akw, auc, hf.cwp Source axH F hcover akw,
    fun x hx hn => hmark (lW x hx hn), dgo⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem acrq
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qa X V3} {S : Set X}
    (K M : SimplicialComplex ℝ V2) (hK : K.faces.Finite)
    {g : V2 → X} (hgc : Qe g K.space) (hgi : InjOn g K.space)
    (F : X ≃ₜ X) (W : Set X) (hW : IsOpen W) (hfix : EqOn F id W)
    (hMW : g '' M.space ⊆ W)
    (ad6 : ∀ x ∈ M.space, x ∈ interior K.space → g x ∈ S →
      Nonempty (aes e S (g '' K.space) (g x) false))
    (hSV : Disjoint (F '' S) (g '' K.vertices))
    (alO : ∀ a ∈ K.faces, a.card = 2 → a ∉ M.faces →
      apP e (F '' S) K g a)
    (faces : Finset (K.acf 3))
    (hcover : ∀ s : K.acf 3, s.1 ∉ M.faces → s ∈ faces)
    (Q : K.acf 3 → Qa X V3)
    (hQ : ∀ s ∈ faces, ∀ i, (e i).symm.trans (Q s) ∈ jz V3)
    (A : K.acf 3 → V2 →ᴬ[ℝ] V3)
    (hmap : ∀ s ∈ faces, MapsTo g (convexHull ℝ (s.1 : Set V2)) (Q s).source)
    (hA : ∀ s ∈ faces, EqOn ((Q s) ∘ g) (A s) (convexHull ℝ (s.1 : Set V2)))
    (arx : ∀ s ∈ faces, eBP (Q s) (F '' S)
      (g '' convexHull ℝ (s.1 : Set V2)) (convexHull ℝ ((A s) '' (s.1 : Set V2))))
    {x : V2} (hxK : x ∈ interior K.space) (hgx : g x ∈ F '' S) :
    Nonempty (aes e (F '' S) (g '' K.space) (g x) false) := by
  classical
  by_cases hxM : x ∈ M.space
  · have hxW := hMW (mem_image_of_mem g hxM)
    have hxS : g x ∈ S := by
      obtain ⟨y, hy, heq⟩ := hgx
      exact F.injective (heq.trans (hfix hxW).symm) ▸ hy
    obtain ⟨C⟩ := ad6 x hxM hxK hxS
    exact ⟨C.kr8 F hW hxW hfix⟩
  · have hbound (t : Finset V2) (ht : t ∈ K.faces) : t.card ≤ 3 := by
      have hc := (K.indep ht).card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      simpa only [Fintype.card_coe, Module.finrank_prod, Module.finrank_self, Nat.reduceAdd] using hc
    obtain ⟨s, hs, hxs⟩ := K.aYl hK (interior_subset hxK)
    have hpos : 0 < s.card := Finset.card_pos.mpr (K.nonempty_of_mem_faces hs)
    have hnotone : s.card ≠ 1 := by
      intro hone
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hone
      have hxv : x = v := by
        simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using
          intrinsicInterior_subset hxs
      exact disjoint_left.mp hSV hgx ⟨v, hs, congrArg g hxv.symm⟩
    rcases (show s.card = 2 ∨ s.card = 3 by have := hbound s hs; omega) with hs2 | hs3
    · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hs2
      obtain ⟨B, H, hB, hxB, hxH, hsource, hzero, hPL, hInv, hS, hT⟩ :=
        (alO {p, q} hs hs2 (fun hsM => hxM
          (M.convexHull_subset_space hsM (intrinsicInterior_subset hxs)))).acrr K hK hgc hgi hSV
          hpq hs (by simpa only [Finset.coe_pair] using hxs) hxK hgx isOpen_univ (mem_univ _)
      exact ⟨aes.mKk B H hB hxB hxH hzero
        (hsource.trans inter_subset_left) hPL hInv hS hT⟩
    · let t : K.acf 3 := ⟨s, hs, hs3⟩
      have ht : t ∈ faces := hcover t (fun hsM => hxM
        (M.convexHull_subset_space hsM (intrinsicInterior_subset hxs)))
      have hmax (u : Finset V2) (hu : u ∈ K.faces) (hsu : s ⊆ u) : u = s :=
        (Finset.eq_of_subset_of_card_le hsu (by rw [hs3]; exact hbound u hu)).symm
      have hxQ : g x ∈ (Q t).source := hmap t ht (intrinsicInterior_subset hxs)
      obtain ⟨H, hxH, hsource, hzero, hPL, hInv, hS, hT⟩ :=
        (arx t ht).acro K hK hgc hgi hs hmax
          (Q t) (A t) (hmap t ht) (hA t ht) hxs hgx isOpen_univ (mem_univ _)
      exact ⟨aes.mKk (Q t) H (hQ t ht)
        hxQ hxH hzero (hsource.trans inter_subset_right) hPL hInv hS hT⟩
theorem acrs
    {X ι : Type*} [Qc X]
    {e : ι → Qa X (Fin 3 → ℝ)} {S T : Set X} {y : X}
    (F : X ≃ₜ X) {W : Set X} (hW : IsOpen W) (hfix : EqOn F id W) (hyW : y ∈ W)
    (lC : y ∈ S → Nonempty (aes e S T y true))
    (hy : y ∈ F '' S) : Nonempty (aes e (F '' S) T y true) := by
  have hyS : y ∈ S := by
    obtain ⟨z, hz, heq⟩ := hy
    exact F.injective (heq.trans (hfix hyW).symm) ▸ hz
  obtain ⟨C⟩ := lC hyS
  exact ⟨C.kr8 F hW hyW hfix⟩
end PoincareMT.aY
end
section
open Set Geometry Classical Topology
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash.aLA
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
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
  (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
include hbound
theorem acEp : IsCompact A.gZJ := by
  have hr : IsCompact A.rim := by
    rw [← A.geG]
    exact isCompact_iUnion (fun i ↦ (A.geH hbound i).isCompact)
  rw [← A.nhg]
  exact hr.image_of_continuousOn (A.nhY.continuousOn.mono A.disk.1)
end PoincareMT.aY.ash.aLA
end
section
open Set Geometry Classical
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash.aLA
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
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
  (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
include hbound A
theorem acB8 :
    ∃ C : (aqa.aMN 1) ≃ₜ A.carrier, C.f8 ∧
      (∀ x, (C x).val ∈ A.aIx 0 ↔ x.val.2 = 0) ∧
      (∀ x, (C x).val ∈ A.aIx 2 ↔ x.val.2 = 1) ∧
      (∀ x, (C x).val ∈ A.aIx 3 ↔ x.val.1 = 0) ∧
      (∀ x, (C x).val ∈ A.aIx 1 ↔ x.val.1 = 1) := by
  have hcover : (A.aIx 0 ∪ A.aIx 2) ∪
      (A.aIx 3 ∪ A.aIx 1) = A.rim := by
    rw [← A.geG]
    ext p
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro ((h | h) | (h | h))
      · exact ⟨0, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
      · exact ⟨1, h⟩
    · rintro ⟨i, hi⟩
      fin_cases i <;> tauto
  have hM : c8 (ℝ × ℝ) A.carrier
      ((A.aIx 0 ∪ A.aIx 2) ∪
        (A.aIx 3 ∪ A.aIx 1)) := hcover.symm ▸ A.disk
  have hW := A.geH hbound 0
  have hZ := A.geH hbound 2
  have hL := A.geH hbound 3
  have hR := A.geH hbound 1
  have hWL := A.c6b hbound 3
  have hWR := A.c6b hbound 0
  have hZL := A.c6b hbound 2
  have hZR := A.c6b hbound 1
  have hWZ := A.i3c hbound 0
  have hLR := A.i3c hbound 3
  simp only [show (0 : Fin 4) - 1 = 3 from rfl,
    show (2 : Fin 4) - 1 = 1 from rfl, show (3 : Fin 4) - 1 = 2 from rfl,
    show (1 : Fin 4) - 1 = 0 from rfl, show (3 : Fin 4) + 1 = 0 from rfl,
    show (0 : Fin 4) + 1 = 1 from rfl, show (2 : Fin 4) + 1 = 3 from rfl,
    show (1 : Fin 4) + 1 = 2 from rfl, show (0 : Fin 4) + 2 = 2 from rfl,
    show (3 : Fin 4) + 2 = 1 from rfl] at hW hZ hL hR hWL hWR hZL hZR hWZ hLR
  have hp : A.bic 3 ≠ A.bic 0 := A.gZC.ne (by decide)
  have hq : A.bic 2 ≠ A.bic 1 := A.gZC.ne (by decide)
  have h₀ : A.bic 3 ≠ A.bic 2 := A.gZC.ne (by decide)
  have h₁ : A.bic 0 ≠ A.bic 1 := A.gZC.ne (by decide)
  exact qWd hM hW
    (by rw [Set.pair_comm]; exact hZ)
    (by rw [Set.pair_comm]; exact hL) hR hp hq h₀ h₁ hWZ hLR
    (by simpa only [inter_comm] using hWL) hWR hZL
    (by simpa only [inter_comm] using hZR)
end PoincareMT.aY.ash.aLA
end
section
open Set Geometry Classical
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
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
namespace aLA
variable (A : aLA K P D hD k9 hP labels)
noncomputable def aIw : Fin 4 ≃ aDK K P D :=
  A.gaps.cqd.trans (bnN K P D labels)
def ktv : aDK K P D ≃ aDK K P D where
  toFun i := (i.1, i.2 + 1)
  invFun i := (i.1, i.2 + 1)
  left_inv := by rintro ⟨s,j⟩; fin_cases j <;> rfl
  right_inv := by rintro ⟨s,j⟩; fin_cases j <;> rfl
noncomputable def aYt : Fin 4 ≃ Fin 4 :=
  A.aIw.trans (ktv.trans A.aIw.symm)
theorem fyZ (i : Fin 4) :
    A.aIw (A.aYt i) = ktv (A.aIw i) := by
  simp [aYt]
theorem nhP : Function.Involutive A.aYt := by
  intro i
  apply A.aIw.injective
  rw [A.fyZ,A.fyZ]
  obtain ⟨s,j⟩ := A.aIw i
  fin_cases j <;> simp [ktv]
theorem rDQ (i : Fin 4) : A.aYt i ≠ i := by
  intro he
  have hh := A.fyZ i
  rw [he] at hh
  have hj := congrArg Prod.snd hh
  change (A.aIw i).2 = (A.aIw i).2 + 1 at hj
  generalize (A.aIw i).2 = j at hj
  fin_cases j <;> contradiction
theorem acD3 (i : Fin 4) (x : E) : (A.af8 K P D hD k9 hP labels) (A.a6c i x) = x := rfl
theorem acD4 (i t : Fin 4) :
    (A.af8 K P D hD k9 hP labels) '' (A.a6c i '' A.ape.aHE t) = A.ape.aHE t := by
  rw [← image_comp]
  exact image_id _
noncomputable def fyR (i : Fin 4) : Set E :=
  buD K (aGU K P k9 (A.aIw i).1.val)
    ((A.bands (A.aIw i).1).ends 0) ((A.bands (A.aIw i).1).ends 1)
theorem i29 (i : Fin 4) :
    (A.af8 K P D hD k9 hP labels) '' A.bNM i = A.fyR i := by
  change (A.af8 K P D hD k9 hP labels) '' (aWP '' (a1b A.bjW
    (A.aIw i) '' A.fyR i)) = _
  rw [← image_comp,← image_comp]
  exact image_id _
theorem acD5 (i : Fin 4) : A.fyR (A.aYt i) = A.fyR i := by
  unfold fyR
  rw [A.fyZ]
  rfl
theorem ktj (i : Fin 4) :
    ({(A.af8 K P D hD k9 hP labels) (A.a8v i),(A.af8 K P D hD k9 hP labels) (A.bdb i)} : Set E) =
      {aK5 K (aGU K P k9 (A.aIw i).1.val)
        ((A.bands (A.aIw i).1).ends 0),
       aK5 K (aGU K P k9 (A.aIw i).1.val)
        ((A.bands (A.aIw i).1).ends 1)} := by
  have h := congrArg (fun S => Prod.fst '' S) (A.gaps.ktw i)
  simp only [image_pair] at h
  exact h
theorem rDR (i : Fin 4) :
    ({(A.af8 K P D hD k9 hP labels) (A.a8v (A.aYt i)),(A.af8 K P D hD k9 hP labels) (A.bdb (A.aYt i))} : Set E) =
      {(A.af8 K P D hD k9 hP labels) (A.a8v i),(A.af8 K P D hD k9 hP labels) (A.bdb i)} := by
  rw [A.ktj,A.ktj,A.fyZ]
  rfl
noncomputable def ktx (x : E) : Set E :=
  {z | ∃ t : Fin 4, bRt K P D k9 A.bands labels (A.ape.order t) = x ∧
    z ∈ A.ape.aHE t}
theorem acD6 (t : Fin 4) :
    A.ktx (bRt K P D k9 A.bands labels (A.ape.order t)) =
      A.ape.aHE t := by
  ext z
  constructor
  · rintro ⟨u,hu,hz⟩
    have h := A.ape.order.injective
      (i3m K P D k9 A.bands labels hu)
    exact h ▸ hz
  · exact fun hz => ⟨t,rfl,hz⟩
private theorem kty (i t : Fin 4) (ht : t = i ∨ t = i+1)
    (b : (E × (aDK K P D → ℝ)) × (Fin 4 → ℝ))
    (hb : (A.a6c i '' A.ape.aHE t) ∩ A.geO = {b}) :
    (A.af8 K P D hD k9 hP labels) '' (A.a6c i '' A.ape.aHE t) = A.ktx ((A.af8 K P D hD k9 hP labels) b) := by
  have he := singleton_injective ((A.ktz i t ht).symm.trans hb)
  rw [← he,A.acD3,A.acD6,A.acD4]
theorem ktA (i : Fin 4) :
    (A.af8 K P D hD k9 hP labels) '' (A.aHd i).left = A.ktx ((A.af8 K P D hD k9 hP labels) (A.bdb i)) := by
  rcases (A.aHd i).selection with ⟨hL,hR⟩ | ⟨hL,hR⟩
  · rw [hL]
    exact A.kty _ _ (Or.inl rfl) _
      (hL ▸ (A.aHd i).i3u)
  · rw [hL]
    exact A.kty _ _ (Or.inr rfl) _
      (hL ▸ (A.aHd i).i3u)
theorem ktB (i : Fin 4) :
    (A.af8 K P D hD k9 hP labels) '' (A.aHd i).right = A.ktx ((A.af8 K P D hD k9 hP labels) (A.a8v (i+1))) := by
  rcases (A.aHd i).selection with ⟨hL,hR⟩ | ⟨hL,hR⟩
  · rw [hR]
    exact A.kty _ _ (Or.inr rfl) _
      (hR ▸ (A.aHd i).i3v)
  · rw [hR]
    exact A.kty _ _ (Or.inl rfl) _
      (hR ▸ (A.aHd i).i3v)
omit [FiniteDimensional ℝ E] [Qf E] in
private theorem acD7 {X : Type*} [Qb X] [Qd ℝ X]
    {s b : Set X} (hs : c8 ℝ s b) (f : X →ᴬ[ℝ] E) :
    fF f s := by
  obtain ⟨_,c,_,_,_,e,⟨g,⟨J,hJ,hJs,_⟩,_⟩,_⟩ := hs
  exact ⟨J,hJ,hJs,J.wY f⟩
omit [Qf E] in
private theorem nhQ {X : Type*}
    [Qb X] [Qd ℝ X] [FiniteDimensional ℝ X]
    {s t : Set X} {f : X → E}
    (hs : fF f s) (ht : fF f t)
    (hsi : InjOn f s) (hti : InjOn f t) (himage : f '' s = f '' t) :
    ∃ H : s ≃ₜ t, H.f8 ∧ ∀ x : s, f (H x) = f x := by
  obtain ⟨e,he,heval⟩ := hs.akI hsi
  obtain ⟨d,hd,aSG⟩ := ht.akI hti
  obtain ⟨g,⟨J,hJ,hJs,_⟩,_⟩ := he.symm
  let H := (e.trans (Homeomorph.setCongr himage)).trans d.symm
  refine ⟨H,(he.trans (Homeomorph.cD4 himage J hJ hJs)).trans hd.symm,?_⟩
  intro x
  have h := aSG (H x)
  have h' : (d (H x) : E) = (e x : E) := by
    change (d (d.symm ((Homeomorph.setCongr himage) (e x))) : E) = _
    rw [d.apply_symm_apply]
    rfl
  exact h.symm.trans (h'.trans (heval x))
omit [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E] [Qf E] in
private theorem rDS {X : Type*}
    [Qb X] [Qd ℝ X] [FiniteDimensional ℝ X]
    {s u t v : Set X} {f : X → E} {p q : X}
    (e : s ≃ₜ t) (d : u ≃ₜ v) (he : e.f8) (hd : d.f8)
    (hep : ∀ x : s, f (e x) = f x) (hdp : ∀ x : u, f (d x) = f x)
    (hinter : s ∩ u = {p}) (bSM : t ∩ v = {q})
    (heq : ∀ hp : p ∈ s, (e ⟨p,hp⟩ : X) = q)
    (hdq : ∀ hp : p ∈ u, (d ⟨p,hp⟩ : X) = q) :
    ∃ H : (s ∪ u : Set X) ≃ₜ (t ∪ v : Set X), H.f8 ∧
      (∀ x : s, (H ⟨x,Or.inl x.property⟩ : X) = e x) ∧
      (∀ x : u, (H ⟨x,Or.inr x.property⟩ : X) = d x) ∧
      ∀ x : (s ∪ u : Set X), f (H x) = f x := by
  have hp := hinter.symm.subset (mem_singleton p)
  have hq := bSM.symm.subset (mem_singleton q)
  have adq (x : s) : (x : X) ∈ u ↔ (e x : X) ∈ v := by
    constructor
    · intro hx
      have hext : (x : X) = p := hinter.subset ⟨x.property,hx⟩
      have hxe : x = ⟨p,hp.1⟩ := Subtype.ext hext
      rw [hxe,heq hp.1]
      exact hq.2
    · intro hx
      have hext : (e x : X) = q := bSM.subset ⟨(e x).property,hx⟩
      have hxe : e x = e ⟨p,hp.1⟩ := Subtype.ext (hext.trans (heq hp.1).symm)
      have hxp : x = ⟨p,hp.1⟩ := e.injective hxe
      rw [hxp]
      exact hp.2
  have hagree (x : X) (hxs : x ∈ s) (hxu : x ∈ u) :
      (e ⟨x,hxs⟩ : X) = (d ⟨x,hxu⟩ : X) := by
    have hext : x = p := hinter.subset ⟨hxs,hxu⟩
    subst x
    exact (heq hxs).trans (hdq hxu).symm
  obtain ⟨H,hH,hHs,hHu⟩ := Homeomorph.a8h e d he hd adq hagree
  refine ⟨H,hH,hHs,hHu,?_⟩
  intro x
  rcases x.property with hx | hx
  · exact (congrArg f (hHs ⟨x,hx⟩)).trans (hep ⟨x,hx⟩)
  · exact (congrArg f (hHu ⟨x,hx⟩)).trans (hdp ⟨x,hx⟩)
omit [Qf E] in
private theorem rDT {X : Type*}
    [Qb X] [Qd ℝ X] [FiniteDimensional ℝ X]
    {s₀ s₁ s₂ t₀ t₁ t₂ : Set X} {f : X → E} {p₀ p₁ q₀ q₁ : X}
    (hs₀ : fF f s₀) (hs₁ : fF f s₁)
    (hs₂ : fF f s₂) (ht₀ : fF f t₀)
    (ht₁ : fF f t₁) (ht₂ : fF f t₂)
    (his₀ : InjOn f s₀) (his₁ : InjOn f s₁) (his₂ : InjOn f s₂)
    (rDU : InjOn f t₀) (nhR : InjOn f t₁) (rDV : InjOn f t₂)
    (hi₀ : f '' s₀ = f '' t₀) (hi₁ : f '' s₁ = f '' t₁) (hi₂ : f '' s₂ = f '' t₂)
    (hc₀ : s₀ ∩ s₁ = {p₀}) (hc₁ : s₁ ∩ s₂ = {p₁}) (i2c : Disjoint s₀ s₂)
    (hd₀ : t₀ ∩ t₁ = {q₀}) (hd₁ : t₁ ∩ t₂ = {q₁}) (cD7 : Disjoint t₀ t₂)
    (i3w : f p₀ = f q₀) (rDW : f p₁ = f q₁) :
    ∃ H : ((s₀∪s₁)∪s₂ : Set X) ≃ₜ ((t₀∪t₁)∪t₂ : Set X), H.f8 ∧
      (∀ x, f (H x) = f x) ∧
      (∀ x : s₀, (H ⟨x,Or.inl (Or.inl x.property)⟩ : X) ∈ t₀) ∧
      (∀ x : s₂, (H ⟨x,Or.inr x.property⟩ : X) ∈ t₂) := by
  obtain ⟨e₀,he₀,hv₀⟩ := nhQ hs₀ ht₀ his₀ rDU hi₀
  obtain ⟨e₁,he₁,hv₁⟩ := nhQ hs₁ ht₁ his₁ nhR hi₁
  obtain ⟨e₂,he₂,hv₂⟩ := nhQ hs₂ ht₂ his₂ rDV hi₂
  have hp₀ := hc₀.symm.subset (mem_singleton p₀)
  have hp₁ := hc₁.symm.subset (mem_singleton p₁)
  have hq₀ := hd₀.symm.subset (mem_singleton q₀)
  have hq₁ := hd₁.symm.subset (mem_singleton q₁)
  have he₀q : ∀ hp : p₀ ∈ s₀, (e₀ ⟨p₀,hp⟩ : X) = q₀ := fun hp =>
    rDU (e₀ ⟨p₀,hp⟩).property hq₀.1 ((hv₀ ⟨p₀,hp⟩).trans i3w)
  have gTt : ∀ hp : p₀ ∈ s₁, (e₁ ⟨p₀,hp⟩ : X) = q₀ := fun hp =>
    nhR (e₁ ⟨p₀,hp⟩).property hq₀.2 ((hv₁ ⟨p₀,hp⟩).trans i3w)
  obtain ⟨H,hH,hH₀,hH₁,hHv⟩ := rDS e₀ e₁ he₀ he₁ hv₀ hv₁ hc₀ hd₀ he₀q gTt
  have hc : (s₀∪s₁)∩s₂ = {p₁} := by
    rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp i2c,empty_union,hc₁]
  have hd : (t₀∪t₁)∩t₂ = {q₁} := by
    rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp cD7,empty_union,hd₁]
  have hHq : ∀ hp : p₁ ∈ s₀∪s₁, (H ⟨p₁,hp⟩ : X) = q₁ := by
    intro hp
    have h := hH₁ ⟨p₁,hp₁.1⟩
    exact h.trans (nhR (e₁ ⟨p₁,hp₁.1⟩).property hq₁.1 ((hv₁ ⟨p₁,hp₁.1⟩).trans rDW))
  have he₂q : ∀ hp : p₁ ∈ s₂, (e₂ ⟨p₁,hp⟩ : X) = q₁ := fun hp =>
    rDV (e₂ ⟨p₁,hp⟩).property hq₁.2 ((hv₂ ⟨p₁,hp⟩).trans rDW)
  obtain ⟨G,hG,hG₀,hG₂,hGv⟩ := rDS H e₂ hH he₂ hHv hv₂ hc hd hHq he₂q
  refine ⟨G,hG,hGv,?_,?_⟩
  · intro x
    rw [hG₀ ⟨x,Or.inl x.property⟩,hH₀ x]
    exact (e₀ x).property
  · intro x
    rw [hG₂ x]
    exact (e₂ x).property
theorem rDX (i t : Fin 4) :
    InjOn (A.af8 K P D hD k9 hP labels) (A.a6c i '' A.ape.aHE t) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
  exact congrArg (A.a6c i) he
theorem gZO (i : Fin 4) :
    InjOn (A.af8 K P D hD k9 hP labels) (A.aHd i).left := by
  rcases (A.aHd i).selection with ⟨hL,_⟩ | ⟨hL,_⟩ <;>
    rw [hL] <;> exact A.rDX _ _
theorem gZP (i : Fin 4) :
    InjOn (A.af8 K P D hD k9 hP labels) (A.aHd i).right := by
  rcases (A.aHd i).selection with ⟨_,hR⟩ | ⟨_,hR⟩ <;>
    rw [hR] <;> exact A.rDX _ _
theorem e5A (i : Fin 4) :
    InjOn (A.af8 K P D hD k9 hP labels) (A.bNM i) := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ _ ⟨_,⟨y,hy,rfl⟩,rfl⟩ he
  exact congrArg (fun x => aWP (ι := Fin 4)
    (a1b A.bjW (A.aIw i) x)) he
private theorem nhS
    {s b : Set ((E × (aDK K P D → ℝ)) × (Fin 4 → ℝ))}
    (hs : c8 ℝ s b) :
    fF (A.af8 K P D hD k9 hP labels) s :=
  acD7 hs
    (((ContinuousLinearMap.fst ℝ E (aDK K P D → ℝ)).comp
      (ContinuousLinearMap.fst ℝ (E × (aDK K P D → ℝ)) (Fin 4 → ℝ))).toContinuousAffineMap)
theorem ktC (hbound : ∀ s ∈ K.faces, s.card ≤ 3) (i : Fin 4) :
    (A.aHd (i-1)).right ∩ A.bNM i = {A.a8v i} := by
  ext x
  rw [A.gZQ hbound,sub_add_cancel]
  simp
theorem ktD (hbound : ∀ s ∈ K.faces, s.card ≤ 3) (i : Fin 4) :
    A.bNM i ∩ (A.aHd i).left = {A.bdb i} := by
  rw [inter_comm]
  ext x
  rw [A.gZR hbound]
  simp
theorem ktE (i : Fin 4) :
    Disjoint (A.aHd (i-1)).right (A.aHd i).left :=
  (A.eEU (by fin_cases i <;> decide)).mono
    subset_union_right subset_union_left
noncomputable def fy0 (i : Fin 4) : A.aIx i :=
  ⟨A.bic (i-1),Or.inl (Or.inl ((A.aHd (i-1)).dud.1 (Or.inl rfl)))⟩
noncomputable def fy1 (i : Fin 4) : A.aIx i :=
  ⟨A.bic i,Or.inr ((A.aHd i).duc.1 (Or.inl rfl))⟩
theorem acEb
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3) (i : Fin 4) :
    ∃ H : A.aIx i ≃ₜ A.aIx (A.aYt i), H.f8 ∧
      (∀ x, A.af8 K P D hD k9 hP labels (H x) =
        A.af8 K P D hD k9 hP labels x) ∧
      ((A.af8 K P D hD k9 hP labels (A.a8v (A.aYt i)) =
          A.af8 K P D hD k9 hP labels (A.a8v i) ∧
        H (A.fy0 i) = A.fy0 (A.aYt i) ∧
        H (A.fy1 i) = A.fy1 (A.aYt i)) ∨
       (A.af8 K P D hD k9 hP labels (A.a8v (A.aYt i)) =
          A.af8 K P D hD k9 hP labels (A.bdb i) ∧
        H (A.fy0 i) = A.fy1 (A.aYt i) ∧
        H (A.fy1 i) = A.fy0 (A.aYt i))) := by
  let j := A.aYt i
  have hR (k : Fin 4) := A.nhS (A.aHd (k-1)).dud
  have hL (k : Fin 4) := A.nhS (A.aHd k).duc
  have hB (k : Fin 4) := A.nhS (A.dKv k)
  have hBR : (A.af8 K P D hD k9 hP labels) '' A.bNM i =
      (A.af8 K P D hD k9 hP labels) '' A.bNM j := by
    rw [A.i29,A.i29,A.acD5]
  rcases pair_eq_pair_iff.mp (A.rDR i) with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · have hRR : (A.af8 K P D hD k9 hP labels) '' (A.aHd (i-1)).right =
        (A.af8 K P D hD k9 hP labels) '' (A.aHd (j-1)).right := by
      rw [A.ktB,A.ktB,sub_add_cancel,sub_add_cancel,h0]
    have hLL : (A.af8 K P D hD k9 hP labels) '' (A.aHd i).left =
        (A.af8 K P D hD k9 hP labels) '' (A.aHd j).left := by
      rw [A.ktA,A.ktA,h1]
    obtain ⟨H,hH,hHv,hH0,hH2⟩ := rDT (hR i) (hB i) (hL i) (hR j) (hB j) (hL j)
      (A.gZP _) (A.e5A _)
      (A.gZO _) (A.gZP _)
      (A.e5A _) (A.gZO _) hRR hBR hLL
      (A.ktC hbound i) (A.ktD hbound i)
      (A.ktE i)
      (A.ktC hbound j) (A.ktD hbound j)
      (A.ktE j) h0.symm h1.symm
    refine ⟨H,hH,hHv,Or.inl ⟨h0,?_,?_⟩⟩
    · apply Subtype.ext
      exact A.gZP (j-1)
        (hH0 ⟨A.bic (i-1),(A.aHd (i-1)).dud.1 (Or.inl rfl)⟩)
        ((A.aHd (j-1)).dud.1 (Or.inl rfl)) (hHv (A.fy0 i))
    · apply Subtype.ext
      exact A.gZO j
        (hH2 ⟨A.bic i,(A.aHd i).duc.1 (Or.inl rfl)⟩)
        ((A.aHd j).duc.1 (Or.inl rfl)) (hHv (A.fy1 i))
  · have hRL : (A.af8 K P D hD k9 hP labels) '' (A.aHd (i-1)).right =
        (A.af8 K P D hD k9 hP labels) '' (A.aHd j).left := by
      rw [A.ktB,A.ktA,sub_add_cancel,h1]
    have hLR : (A.af8 K P D hD k9 hP labels) '' (A.aHd i).left =
        (A.af8 K P D hD k9 hP labels) '' (A.aHd (j-1)).right := by
      rw [A.ktA,A.ktB,sub_add_cancel,h0]
    have hc0 : (A.aHd j).left ∩ A.bNM j = {A.bdb j} := by
      rw [inter_comm,A.ktD hbound]
    have hc1 : A.bNM j ∩ (A.aHd (j-1)).right = {A.a8v j} := by
      rw [inter_comm,A.ktC hbound]
    obtain ⟨H,hH,hHv,hH0,hH2⟩ := rDT (hR i) (hB i) (hL i) (hL j) (hB j) (hR j)
      (A.gZP _) (A.e5A _)
      (A.gZO _) (A.gZO _)
      (A.e5A _) (A.gZP _) hRL hBR hLR
      (A.ktC hbound i) (A.ktD hbound i)
      (A.ktE i) hc0 hc1
      (A.ktE j).symm h1.symm h0.symm
    have hrev : ((A.aHd j).left ∪ A.bNM j) ∪ (A.aHd (j-1)).right =
        A.aIx j := by unfold aIx; ac_rfl
    let G := H.trans (Homeomorph.setCongr hrev)
    obtain ⟨f,⟨J,hJ,hJs,_⟩,_⟩ := hH.symm
    have hG : G.f8 := hH.trans (Homeomorph.cD4 hrev J hJ hJs)
    refine ⟨G,hG,hHv,Or.inr ⟨h0,?_,?_⟩⟩
    · apply Subtype.ext
      exact A.gZO j
        (hH0 ⟨A.bic (i-1),(A.aHd (i-1)).dud.1 (Or.inl rfl)⟩)
        ((A.aHd j).duc.1 (Or.inl rfl)) (hHv (A.fy0 i))
    · apply Subtype.ext
      exact A.gZP (j-1)
        (hH2 ⟨A.bic i,(A.aHd i).duc.1 (Or.inl rfl)⟩)
        ((A.aHd (j-1)).dud.1 (Or.inl rfl)) (hHv (A.fy1 i))
theorem ktF (i t : Fin 4) (ht : t = i ∨ t = i+1)
    (b : (E × (aDK K P D → ℝ)) × (Fin 4 → ℝ))
    (hb : (A.a6c i '' A.ape.aHE t) ∩ A.geO = {b}) :
    A.a6c i (bRt K P D k9 A.bands labels (A.ape.order t)) = b :=
  singleton_injective ((A.ktz i t ht).symm.trans hb)
theorem acEc (i : Fin 4) :
    ∃ l r : Fin 4, ({l,r} : Set (Fin 4)) = {A.matching i,A.matching i+1} ∧
      (A.aHd i).left = A.a6c (A.matching i) '' A.ape.aHE l ∧
      (A.aHd i).right = A.a6c (A.matching i) '' A.ape.aHE r ∧
      bRt K P D k9 A.bands labels (A.ape.order l) =
        A.af8 K P D hD k9 hP labels (A.bdb i) ∧
      bRt K P D k9 A.bands labels (A.ape.order r) =
        A.af8 K P D hD k9 hP labels (A.a8v (i+1)) := by
  rcases (A.aHd i).selection with ⟨hL,hR⟩ | ⟨hL,hR⟩
  · refine ⟨A.matching i,A.matching i+1,rfl,hL,hR,?_,?_⟩
    · exact congrArg (A.af8 K P D hD k9 hP labels)
        (A.ktF _ _ (Or.inl rfl) _
          (hL ▸ (A.aHd i).i3u))
    · exact congrArg (A.af8 K P D hD k9 hP labels)
        (A.ktF _ _ (Or.inr rfl) _
          (hR ▸ (A.aHd i).i3v))
  · refine ⟨A.matching i+1,A.matching i,Set.pair_comm _ _,hL,hR,?_,?_⟩
    · exact congrArg (A.af8 K P D hD k9 hP labels)
        (A.ktF _ _ (Or.inr rfl) _
          (hL ▸ (A.aHd i).i3u))
    · exact congrArg (A.af8 K P D hD k9 hP labels)
        (A.ktF _ _ (Or.inl rfl) _
          (hR ▸ (A.aHd i).i3v))
end aLA
end PoincareMT.aY.ash
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Metric Topology wZ
namespace PoincareMT.aY.br8
open PoincareMT.aY.dO PoincareMT.aY.dO.afx
local notation "I" => unitInterval
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
theorem acee
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qa X V3} {R U B : Set X}
    (he : j3 e R) (hR : IsCompact R) (hne : (interior R).Nonempty)
    (hU : IsOpen U) (hBU : frontier R ⊆ U)
    (A : Ann ≃ₜ B) (hBS : B ⊆ frontier R) (hB : IsClosed B)
    (j : (ℝ × ℝ) → X) (hj : e5 e j Ann)
    (aOM : ∀ z : Ann, j z = (A z : X))
    (hopen : IsOpen ((Subtype.val : frontier R → X) ⁻¹' a6b A))
    (g : (V1 × V2) → X) (original : C(source, R))
    (hg : e5 e g source)
    (hemb : IsEmbedding (fun x : source => g x))
    (hvalue : ∀ x : source, g x = (original x : X))
    (kZ : ∀ x : source, g x ∈ frontier R ↔ (x : V1 × V2).1 ∈ sphere (0 : V1) 1)
    (anv : ∀ b, ¬ (a8s original b).Nullhomotopic)
    (hmark : ∀ z : Q2, g (endpoint false, z) ∈ a6b A)
    (abZ : ∀ z : Q2, g (endpoint true, z) ∉ a6b A) :
    ∃ (G : I → R ≃ₜ R) (q : Q2 ≃ₜ Circle)
        (g' : (V1 × V2) → X) (moved : C(source, R)),
      Continuous (fun z : I × R => G z.1 z.2) ∧
      Continuous (fun z : I × R => (G z.1).symm z.2) ∧ G 0 = Homeomorph.refl R ∧
      (∀ t : I, bbz e e (G t)) ∧
      (∀ (t : I) (x : R), (G t x : X) ∈ frontier R ↔ (x : X) ∈ frontier R) ∧
      e5 e g' source ∧ IsEmbedding (fun x : source => g' x) ∧
      moved = (⟨G 1, (G 1).continuous⟩ : C(R, R)).comp original ∧
      (∀ x : source, g' x = (moved x : X)) ∧
      (∀ x : source, g' x ∈ frontier R ↔ (x : V1 × V2).1 ∈ sphere (0 : V1) 1) ∧
      (∀ b, ¬ (a8s moved b).Nullhomotopic) ∧
      (∀ z : Q2, g' (endpoint false, z) = A (aU1 (q z))) ∧
      a8s moved true = a8s original true ∧
      (∀ (t : I) (z : Q2), G t (a8s original true z) =
        a8s original true z) ∧
      (∀ (t : I) (x : R), (x : X) ∉ U → G t x = x) ∧
      (∀ (t : I) (x : R), (x : X) ∈ frontier R →
        (x : X) ∉ a6b A → G t x = x) := by
  have lW (b : Bool) (z : Q2) :
      (a8s original b z : X) = g (endpoint b, z) :=
    (hvalue ⟨(endpoint b, z), sphere_subset_closedBall (aOb b), z.property⟩).symm
  let gamma : C(Q2, B) :=
    ⟨fun z => ⟨a8s original false z,
      cM3 A (by rw [lW]; exact hmark z)⟩,
      (continuous_subtype_val.comp (a8s original false).continuous).subtype_mk _⟩
  have bon : Function.Injective original := by
    intro x y hxy
    apply hemb.injective
    change g x = g y
    rw [hvalue x, hvalue y, hxy]
  have hinj : Function.Injective gamma := by
    intro x y hxy
    have h : a8s original false x = a8s original false y :=
      Subtype.ext (congrArg (fun z : B => (z : X)) hxy)
    exact Subtype.ext (congrArg (fun z : source => (z : V1 × V2).2) (bon h))
  let K := aK2.aSn a7i
  have hK : K.faces.Finite :=
    aK2.bew a7i
  have hKs : K.space = Q2 :=
    (aK2.a69 a7i).trans
      bD9
  let p : V2 →ᴬ[ℝ] (V1 × V2) :=
    (ContinuousAffineMap.const ℝ V2 (endpoint false)).prod (ContinuousAffineMap.id ℝ V2)
  have hp : fF p K.space :=
    (K.wY p).afb hK
  have hmaps : MapsTo p K.space source := by
    intro z hz
    exact ⟨sphere_subset_closedBall (aOb false), hKs ▸ hz⟩
  have hgr : e5 e (fun z : V2 => g (endpoint false, z)) Q2 := by
    have h := hg.afH K hK hp hmaps
    change e5 e (fun z => g (endpoint false, z)) K.space at h
    exact hKs ▸ h
  have rvj (z : Q2) : g (endpoint false, z) = (gamma z : X) := (lW false z).symm
  have iR9 : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map
        (((ContinuousMap.inclusion (hBS.trans he.closed.frontier_subset)).comp gamma).continuous))) ≠ 1 := by
    exact accZ
      (a8s original false) (anv false)
  obtain ⟨G, q, hGc, ejS, hG0, anu, cW, hpoint, _, hout, hoff⟩ :=
    acef he hR hne hU hBU
      A hBS hB j hj aOM hopen gamma hinj (fun z => g (endpoint false, z)) hgr rvj
      (fun z => (gdJ A (gamma z)).mp
        (by rw [← rvj]; exact hmark z)) iR9
  have aRU (t : I) (z : Q2) :
      G t (a8s original true z) = a8s original true z := by
    apply hoff
    · rw [lW]
      exact (kZ ⟨(endpoint true, z),
        sphere_subset_closedBall (aOb true), z.property⟩).mpr
          (aOb true)
    · rw [lW]
      exact abZ z
  obtain ⟨g', moved, hg', f5Y, c31, eXF, a3J, ncz, _, apy, hv⟩ :=
    acec (G 1) (anu 1) (cW 1)
      g original hg hemb hvalue kZ anv
  refine ⟨G, q, g', moved, hGc, ejS, hG0, anu, cW,
    hg', f5Y, c31, eXF, a3J, ncz, ?_, apy true (aRU 1),
    aRU, hout, hoff⟩
  intro z
  rw [hv]
  exact hpoint z
end PoincareMT.aY.br8
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V" => ((Fin 1 ⊕ Fin 2) → ℝ)
local notation "W" => (ℝ × (ℝ × ℝ))
local notation "J" => Finset.univ.map (Function.Embedding.inl : Fin 1 ↪ Fin 1 ⊕ Fin 2)
local notation "D" => ap1 J
theorem abIU
    (P : Set V) (A : V ≃ₜ V) (Q : W ≃ₜ W)
    (hQ : fF Q aoP)
    (bBh : Q '' bRd = ahR '' (A '' P))
    (hfix : EqOn Q id (interior aoP)ᶜ) :
    ∃ B : V ≃ₜ V,
      fF B (closedBall (0 : V) 1) ∧
      (∀ x : V, 2 ≤ ‖x‖ → B x = x) ∧
      EqOn B id (Dᶜ ∪ frontier D) ∧
      MapsTo B (closedBall (0 : V) 1) (A '' P) := by
  let B := ahR.toHomeomorph.trans
    (Q.trans ahR.symm.toHomeomorph)
  have hunit (x : V) (hx : x ∈ closedBall (0 : V) 1) :
      ahR x ∈ bRd := by
    have h := rli.subset (mem_image_of_mem ahR hx)
    exact ⟨h.1, mem_closedBall_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp h.2).trans (by norm_num))⟩
  have abSR (x : V) (hx : x ∈ closedBall (0 : V) 1) :
      ahR x ∈ aoP := by
    have h := hunit x hx
    exact ⟨h.1, mem_closedBall_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp h.2).trans (by norm_num))⟩
  have hpre : ahR.symm '' aoP =
      ahR ⁻¹' aoP := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change ahR (ahR.symm y) ∈ aoP
      rwa [ahR.apply_symm_apply]
    · intro hx
      exact ⟨ahR x, hx, ahR.symm_apply_apply x⟩
  have hC : ahR ⁻¹' aoP ⊆ D := by
    intro x hx i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    have hj : j = 0 := Subsingleton.elim _ _
    rw [hj]
    exact abs_le.mpr hx.1
  have hinterior (x : V) (hx : ahR x ∈ interior aoP) :
      x ∈ interior D := by
    apply interior_mono hC
    change x ∈ interior (ahR.toHomeomorph ⁻¹' aoP)
    rw [← ahR.toHomeomorph.preimage_interior]
    exact hx
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · have kL := (hQ.b72 ahR).postcomp
      ahR.symm.toContinuousAffineMap
    rw [hpre] at kL
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
      arl (ι := Fin 1 ⊕ Fin 2)
    have hh := kL.restrict K hK (fun x hx => abSR x (hKs.subset hx))
    rwa [hKs] at hh
  · intro x hx
    have hout : ahR x ∉ interior aoP := by
      intro hi
      rw [aoP, interior_prod_eq, interior_Icc,
        interior_closedBall _ (by norm_num)] at hi
      have hn : ‖ahR x‖ < 2 := by
        rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs]
        exact ⟨(abs_lt.mpr hi.1).trans (by norm_num), mem_ball_zero_iff.mp hi.2⟩
      rw [e4z] at hn
      exact (not_lt_of_ge hx) hn
    change ahR.symm (Q (ahR x)) = x
    rw [hfix hout, id_eq, ahR.symm_apply_apply]
  · intro x hx
    have hout : ahR x ∉ interior aoP := by
      intro hi
      rcases hx with hx | hx
      · exact hx (interior_subset (hinterior x hi))
      · exact hx.2 (hinterior x hi)
    change ahR.symm (Q (ahR x)) = x
    rw [hfix hout, id_eq, ahR.symm_apply_apply]
  · intro x hx
    have h : Q (ahR x) ∈ ahR '' (A '' P) :=
      bBh.subset (mem_image_of_mem Q (hunit x hx))
    obtain ⟨y, hy, heq⟩ := h
    change ahR.symm (Q (ahR x)) ∈ A '' P
    rw [← heq, ahR.symm_apply_apply]
    exact hy
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY
open a57
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "W" => ((Fin 2 ⊕ Fin 1) → ℝ)
local notation "J" => Finset.univ.map (Function.Embedding.inl : Fin 2 ↪ Fin 2 ⊕ Fin 1)
local notation "D" => ap1 J
local notation "D3" => ap1 ({0, 1} : Finset (Fin 3))
variable {L : Submodule ℤ V1} [DiscreteTopology L] {α γ β : Type*}
  {e : α → Qa (lY (Fin 2) (Fin 1) L) V3}
  {T : dYE L e}
  {region : dgT (Fin 2) (Fin 1) L e (⋃ b, T.surface b)}
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "R" => p7 (Fin 2) (Fin 1) L
theorem m3C.abMi
    (geometry : m3C L e T region)
    (ball : aiV (Fin 2) (Fin 1) L e region.region)
    (e' : γ → Qa X V3)
    (d : β → Qa X V3)
    (hd : aex (Fin 2) (Fin 1) L d)
    (N : Set X)
    (aro : aIT e e' (ContinuousMap.id R)
      ((Subtype.val : R → X) ⁻¹' N))
    (g : abh (Fin 2) (Fin 1) L ≃ₜ abh (Fin 2) (Fin 1) L)
    (hg : bbz e' d
      (bjS (Fin 2) (Fin 1) L g))
    (G : D ≃ₜ D)
    (hG : ∀ y, ((bgs (Fin 2) (Fin 1) (G y)).1,
        QuotientAddGroup.mk (bgs (Fin 2) (Fin 1) (G y)).2) =
      g ((bgs (Fin 2) (Fin 1) y).1,
        QuotientAddGroup.mk (bgs (Fin 2) (Fin 1) y).2))
    (p : Qa W W) (hps : p.source = univ)
    (hp : k7 p p.source)
    (A : W ≃ₜ W) (hA : ∀ y : D, A (p y) = p (G y))
    (ba3 : EqOn p id geometry.aFi)
    (hPN : ∀ y ∈ geometry.aFi, aU8 (Fin 2) (Fin 1) L y ∈ N)
    (bJS : ∀ x : W, 2 ≤ ‖x‖ → A x = x)
    (bKI : EqOn A id (Dᶜ ∪ frontier D)) :
    ∃ Q : W ≃ₜ W,
      fF Q (closedBall (0 : W) 1) ∧
      (∀ x : W, 2 ≤ ‖x‖ → Q x = x) ∧
      EqOn Q id (Dᶜ ∪ frontier D) ∧
      MapsTo Q (closedBall (0 : W) 1) (A '' geometry.aFi) := by
  classical
  let pi := aU8 (Fin 2) (Fin 1) L
  let P3 : Set V3 := ahR '' geometry.aFi
  let ejb (b : Bool) : Set V3 := ahR '' geometry.c5O b
  let B3 : Set V3 := (side ∪ ejb false) ∪ ejb true
  let A3 := ahR.symm.toHomeomorph.trans
    (A.trans ahR.toHomeomorph)
  obtain ⟨rkS, rkT, abMj⟩ :=
    abMk A bJS bKI geometry.aFi
  have abMl : EqOn A3 id (interior (Icc lowerBound upperBound))ᶜ :=
    rjB A3 rkS rkT
  have m5Y (x : V3) (hx : x ∈ side) : A3 x = x := by
    have cW : x ∈ frontier (Icc lowerBound upperBound) :=
      frame.frontier_eq.symm.subset (Or.inl (Or.inl hx))
    exact abMl cW.2
  have abMm : A3 '' side = side := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rwa [m5Y x hx]
    · intro x hx
      exact ⟨x, hx, m5Y x hx⟩
  have hBsub : B3 ⊆ P3 := by
    rintro x ((hx | hx) | hx)
    · exact (geometry.du5.symm.subset hx).1
    · exact image_mono (geometry.dIv false) hx
    · exact image_mono (geometry.dIv true) hx
  let u : closedBall (0 : V3) 1 ≃ₜ geometry.aFi :=
    ball.ball.parametrization.trans geometry.dJO.symm
  have iY7 (x : closedBall (0 : V3) 1) : ball.ball.map x = pi (u x) := by
    rw [ball.ball.map_eq]
    have hq := geometry.gbV (u x)
    rw [show geometry.dJO (u x) = ball.ball.parametrization x from
      geometry.dJO.apply_symm_apply (ball.ball.parametrization x)] at hq
    exact hq
  have cEn : (u.trans (A.image geometry.aFi)).f8 :=
    m5Z e e' d hd N aro g hg G hG p hps hp A hA
      geometry.aFi geometry.ei3 ba3 hPN u ball.ball.map
        ball.ball.afd iY7
  have rkU {n : ℕ} {B : Set W}
      (v : closedBall (0 : Fin n → ℝ) 1 ≃ₜ B)
      (hv : (v.trans (A.image B)).f8) :
      ((v.trans (ahR.toHomeomorph.image B)).trans
        (A3.image (ahR '' B))).f8 := by
    obtain ⟨f, hf, hval⟩ := hv
    refine ⟨fun x => ahR (f x),
      hf.postcomp ahR.toContinuousAffineMap, ?_⟩
    intro x
    change ahR (A (ahR.symm (ahR (v x)))) =
      ahR (f x)
    rw [ahR.symm_apply_apply]
    exact congrArg ahR (hval x)
  let u3 : closedBall (0 : V3) 1 ≃ₜ P3 :=
    u.trans (ahR.toHomeomorph.image geometry.aFi)
  have abMn (x : closedBall (0 : V3) 1) :
      (u3 x : V3) ∈ B3 ↔ (x : V3) ∈ sphere (0 : V3) 1 := by
    change ahR (u x) ∈ B3 ↔ _
    rw [← geometry.iYj (u x) (u x).property]
    change pi (u x) ∈ frontier region.region ↔ (x : V3) ∈ sphere (0 : V3) 1
    rw [← iY7, ball.ball.map_eq]
    exact ball.ball.aBy x
  have m0q : c8 ((ℝ × ℝ) × ℝ) (A3 '' P3)
      ((side ∪ A3 '' ejb false) ∪ A3 '' ejb true) := by
    have hh := abMo hBsub u3 abMn A3 (rkU u cEn)
    simpa only [B3, image_union, abMm] using hh
  have dXx (b : Bool) :
      ((geometry.e4j b).trans (A.image (geometry.c5O b))).f8 :=
    m5Z e e' d hd N aro g hg G hG p hps hp A hA
      (geometry.c5O b) ((geometry.dIv b).trans geometry.ei3)
      (ba3.mono (geometry.dIv b))
      (fun y hy => hPN y (geometry.dIv b hy)) (geometry.e4j b)
      (T.map b) (T.afd b) (geometry.rhZ b)
  let v3 (b : Bool) : closedBall (0 : V2) 1 ≃ₜ A3 '' ejb b :=
    ((geometry.e4j b).trans
      (ahR.toHomeomorph.image (geometry.c5O b))).trans
        (A3.image (ejb b))
  have hv3 (b : Bool) : (v3 b).f8 := rkU (geometry.e4j b) (dXx b)
  choose std hstd gW0 abMp using abFQ
  let bUY (b : Bool) : source.disk b ≃ₜ A3 '' ejb b :=
    (std b).symm.trans (v3 b)
  have rkV (b : Bool) : (bUY b).f8 := (hstd b).symm.trans (hv3 b)
  have rkW (b : Bool) (y : source.disk b) (hy : (y : V3) ∈ rim b) :
      (bUY b y : V3) = y := by
    let x := (std b).symm y
    have hxy : (std b x : V3) = y := congrArg Subtype.val ((std b).apply_symm_apply y)
    have hxs : (x : V2) ∈ sphere (0 : V2) 1 :=
      (abMp b x).mp (hxy.symm ▸ hy)
    have hpoint : ahR (geometry.e4j b x) = (y : V3) :=
      (geometry.rh0 b x hxs).trans ((gW0 b x).symm.trans hxy)
    change A3 (ahR (geometry.e4j b x)) = (y : V3)
    rw [hpoint]
    exact m5Y y ((source.du6 b).symm.subset hy).2
  have abMq (b : Bool) : c8 (ℝ × ℝ) (A3 '' ejb b) (rim b) :=
    abMr (source.gXn b) (bUY b) (rkV b) (rkW b)
  have hdis : Disjoint (ejb false) (ejb true) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    have hyx : y = x := ahR.injective heq
    exact Set.disjoint_left.mp geometry.rh1 hx (hyx ▸ hy)
  obtain ⟨Q, akn, cMV, ei7, bBh⟩ := abJb P3 ejb
    geometry.cMQ geometry.du5
    (fun b => image_mono (geometry.dIv b)) geometry.du6 hdis
    A3 rkS rkT m0q abMq bUY rkV rkW
  apply abMs geometry.aFi A Q akn cMV ei7
  intro x hx
  rw [← abMj]
  exact bBh hx
end PoincareMT.aY
end
