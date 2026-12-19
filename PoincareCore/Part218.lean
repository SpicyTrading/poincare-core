/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Topology.Covering.Quotient
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import PoincareCore.Part214
import PoincareCore.Part213
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => IsCompact
local notation:max "Qd" => EuclideanSpace
local notation:max "Qe" => ContinuousOn
local notation:max "Qf" => NormedAddCommGroup
local notation:max "Qg" => Diffeomorph
local notation:max "Qh" => Continuous
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E3 := Qd Real (Fin 3)
namespace Reverse
def eAx {v : E3} (hv : ‖v‖ = 1)
    (A : Qg 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞) :
    Qg 𝓘(Real, Hemisphere.Plane v × Real) (𝓡 3)
      (Hemisphere.Plane v × Real) E3 ∞ :=
  (((ContinuousLinearEquiv.prodComm Real (Hemisphere.Plane v) Real).trans
    (Poincare.Geometry.Euclidean.aDg hv)).toDiffeomorph).trans
      (Poincare.Geometry.Euclidean.agE hv 0 1 (by norm_num) A)
@[simp] theorem eZf {v : E3} (hv : ‖v‖ = 1)
    (A : Qg 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞) (p : Hemisphere.Plane v × Real) :
    eAx hv A p = p.2 • v + (A p.1 : E3) := by
  change Poincare.Geometry.Euclidean.agE hv 0 1 (by norm_num) A
    (p.2 • v + (p.1 : E3)) = _
  rw [Poincare.Geometry.Euclidean.bgG]
  simp [inner_add_right, inner_smul_right, hv,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp p.1.property]
@[simp] theorem zPo {v : E3} (hv : ‖v‖ = 1)
    (A : Qg 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞) (p : Hemisphere.Plane v × Real) :
    inner Real v (eAx hv A p) = p.2 := by
  rw [eZf]
  simp [inner_add_right, inner_smul_right, hv,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (A p.1).property]
@[simp] theorem zPp {v : E3} (hv : ‖v‖ = 1)
    (A : Qg 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞) (p : Hemisphere.Plane v × Real) :
    (Hemisphere.Plane v).orthogonalProjectionOnto (eAx hv A p) = A p.1 := by
  rw [eZf]
  simp
theorem zPn {v : E3} (hv : ‖v‖ = 1) (b s : Real) (hs : s ≠ 0)
    (A : Qg 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    (q : Hemisphere.Plane v) (hq : ‖q‖ ≤ 1 / 2) (t : Real) :
    eAx hv A (q, t) ∈
        Poincare.Geometry.Euclidean.agE hv b s hs A ''
          ah3 v ↔ t = b + s := by
  let x : E3 := ((t - b) / s) • v + (q : E3)
  have r8 : (Hemisphere.Plane v).orthogonalProjectionOnto x = q := by
    simp [x]
  have ju : inner Real v x = (t - b) / s := by
    simp [x, inner_add_right, inner_smul_right, hv,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp q.property]
  have hmap : Poincare.Geometry.Euclidean.agE hv b s hs A x =
      eAx hv A (q, t) := by
    rw [Poincare.Geometry.Euclidean.bgG, ju, r8,
      eZf]
    congr 2
    field_simp
    ring
  have hmem : Poincare.Geometry.Euclidean.agE hv b s hs A x ∈
      Poincare.Geometry.Euclidean.agE hv b s hs A ''
        ah3 v ↔ x ∈ ah3 v := by
    constructor
    · rintro ⟨z, hz, he⟩
      exact (Poincare.Geometry.Euclidean.agE hv b s hs A).injective he ▸ hz
    · intro hx
      exact mem_image_of_mem _ hx
  rw [← hmap, hmem,
    j79 hv (by rw [r8]; linarith),
    r8, ju, mwb (by nlinarith [norm_nonneg q]), div_eq_iff hs]
  constructor <;> intro h <;> linarith
end Reverse
namespace aAp
end aAp
end Poincare.Manifold.kG
end
end
section
open Set Geometry
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash
private theorem nhC
    {X : Type*} [Qb X] {S U V : Set X}
    (hS : IsPreconnected S) (hU : IsClosed U) (hV : IsClosed V)
    (hcover : S ⊆ U ∪ V) (kO : Disjoint S (U ∩ V)) :
    S ⊆ U ∨ S ⊆ V := by
  classical
  by_cases hSU : S ⊆ U
  · exact Or.inl hSU
  · right
    obtain ⟨x, hx, hxU⟩ := Set.not_subset.mp hSU
    have hxV : x ∈ V := (hcover hx).resolve_left hxU
    intro y hy
    by_contra hyV
    have hyU : y ∈ U := (hcover hy).resolve_right hyV
    obtain ⟨z, hzS, i3o⟩ := (isPreconnected_closed_iff.mp hS) U V hU hV hcover
      ⟨y, hy, hyU⟩ ⟨x, hx, hxV⟩
    exact disjoint_left.mp kO hzS i3o
theorem acDm
    {X : Type*} [Qb X] {U V Pa Pb T W : Set X} {a b : X}
    (hU : IsClosed U) (hV : IsClosed V)
    (hUc : IsPreconnected U) (hVc : IsPreconnected V)
    (hPa : IsClosed Pa) (hPb : IsClosed Pb) (acDn : Disjoint Pa Pb)
    (hT : IsPreconnected T) (hW : IsPreconnected W)
    (hcover : U ∪ V = ((Pa ∪ Pb) ∪ T) ∪ W) (hinter : U ∩ V = {a, b})
    (ha : a ∈ Pa) (hb : b ∈ Pb)
    (haT : a ∉ T) (hbT : b ∉ T) (haW : a ∉ W) (hbW : b ∉ W) :
    (T ⊆ U ∧ W ⊆ V) ∨ (T ⊆ V ∧ W ⊆ U) := by
  have bdn : T ⊆ U ∪ V := by
    rw [hcover]
    exact fun _ hx ↦ Or.inl (Or.inr hx)
  have b2P : W ⊆ U ∪ V := by
    rw [hcover]
    exact subset_union_right
  have i3p : Disjoint T (U ∩ V) := by
    rw [hinter]
    apply disjoint_left.mpr
    rintro x hx (rfl | hxb)
    · exact haT hx
    · exact hbT (hxb ▸ hx)
  have fr0 : Disjoint W (U ∩ V) := by
    rw [hinter]
    apply disjoint_left.mpr
    rintro x hx (rfl | hxb)
    · exact haW hx
    · exact hbW (hxb ▸ hx)
  have rDu : a ∈ U ∩ V := hinter.symm.subset (by simp)
  have rDv : b ∈ U ∩ V := hinter.symm.subset (by simp)
  have rDw (S : Set X) (hc : IsPreconnected S) (haS : a ∈ S)
      (hbS : b ∈ S) : ¬ S ⊆ Pa ∪ Pb := by
    intro hS
    obtain ⟨z, hzS, hzPa, hzPb⟩ := (isPreconnected_closed_iff.mp hc) Pa Pb hPa hPb
      hS ⟨a, haS, ha⟩ ⟨b, hbS, hb⟩
    exact disjoint_left.mp acDn hzPa hzPb
  have acDq (hTU : T ⊆ U) (hWU : W ⊆ U) : False := by
    apply rDw V hVc rDu.2 rDv.2
    intro x hxV
    have hx : x ∈ ((Pa ∪ Pb) ∪ T) ∪ W := hcover.subset (Or.inr hxV)
    rcases hx with (hx | hxT) | hxW
    · exact hx
    · exact (disjoint_left.mp i3p hxT ⟨hTU hxT, hxV⟩).elim
    · exact (disjoint_left.mp fr0 hxW ⟨hWU hxW, hxV⟩).elim
  have acDr (hTV : T ⊆ V) (hWV : W ⊆ V) : False := by
    apply rDw U hUc rDu.1 rDv.1
    intro x hxU
    have hx : x ∈ ((Pa ∪ Pb) ∪ T) ∪ W := hcover.subset (Or.inl hxU)
    rcases hx with (hx | hxT) | hxW
    · exact hx
    · exact (disjoint_left.mp i3p hxT ⟨hxU, hTV hxT⟩).elim
    · exact (disjoint_left.mp fr0 hxW ⟨hxU, hWV hxW⟩).elim
  rcases nhC hT hU hV bdn i3p with hTU | hTV
  · rcases nhC hW hU hV b2P fr0 with hWU | hWV
    · exact (acDq hTU hWU).elim
    · exact Or.inl ⟨hTU, hWV⟩
  · rcases nhC hW hU hV b2P fr0 with hWU | hWV
    · exact Or.inr ⟨hTV, hWU⟩
    · exact (acDr hTV hWV).elim
variable {E : Type*} [Qf E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
  [Fintype K.aaB.faces]
theorem acDs
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    {a b : K.vertices} (hab : a ≠ b) (heq : e.val = {a, b})
    {t u : Finset E} (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (htc : t.card = 3) (huc : u.card = 3) (htu : t ≠ u)
    (het : e.val.map (Function.Embedding.subtype _) ⊆ t)
    (heu : e.val.map (Function.Embedding.subtype _) ⊆ u)
    {U V : Set E}
    (hU : c8 ℝ U {aK5 K e a, aK5 K e b})
    (hV : c8 ℝ V {aK5 K e a, aK5 K e b})
    (hUV : U ∪ V = cdD K e)
    (hinter : U ∩ V = {aK5 K e a, aK5 K e b}) :
    (bVo K e t ⊆ U ∧ bVo K e u ⊆ V) ∨
      (bVo K e t ⊆ V ∧ bVo K e u ⊆ U) := by
  have hva : a ∈ e.val := by simp [heq]
  have hvb : b ∈ e.val := by simp [heq]
  have hPa := rC8 K hbound k9 e a hva ht hu htc huc htu het heu
  have hPb := rC8 K hbound k9 e b hvb ht hu htc huc htu het heu
  have hT := ngZ K hbound k9 e hab heq ht htc het
  have hW := ngZ K hbound k9 e hab heq hu huc heu
  have u6 : (e.val.map (Function.Embedding.subtype _)).card = 2 := by
    rw [Finset.card_map, e.property.2]
  have hinv : {s : Finset E | s ∈ K.faces ∧ s.card = 3 ∧
      e.val.map (Function.Embedding.subtype _) ⊆ s} = {t, u} := by
    symm
    apply Set.eq_of_subset_of_ncard_le
    · rintro s (rfl | hsu)
      · exact ⟨ht, htc, het⟩
      · exact hsu ▸ ⟨hu, huc, heu⟩
    · rw [Set.ncard_pair htu, k9 _ e.property.1 u6]
    · exact Set.toFinite _
  have hm : e.val.map (Function.Embedding.subtype _) = {a.val, b.val} := by
    simp only [heq, Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
  rw [hm] at hinv
  have hcover := hUV.trans (ngY K hbound e heq hinv)
  exact acDm hU.isCompact.isClosed hV.isCompact.isClosed
    hU.isConnected.isPreconnected hV.isConnected.isPreconnected
    hPa.isCompact.isClosed hPb.isCompact.isClosed
    (ngW K e e a b (Or.inr hab))
    hT.isConnected.isPreconnected hW.isConnected.isPreconnected hcover hinter
    (eES K e a hva) (eES K e b hvb)
    (gZH K hbound e a hva ht htc het)
    (gZH K hbound e b hvb ht htc het)
    (gZH K hbound e a hva hu huc heu)
    (gZH K hbound e b hvb hu huc heu)
theorem acDt
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.aaQ {p}).space)
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    {a b : K.vertices} (hab : a ≠ b) (heq : e.val = {a, b})
    {t u : Finset E} (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (htc : t.card = 3) (huc : u.card = 3) (htu : t ≠ u)
    (het : e.val.map (Function.Embedding.subtype _) ⊆ t)
    (heu : e.val.map (Function.Embedding.subtype _) ⊆ u) :
    ∃ U V d₀ d₁ : Set E,
      c8 ℝ U {aK5 K e a, aK5 K e b} ∧
      c8 ℝ V {aK5 K e a, aK5 K e b} ∧
      U ∪ V = cdD K e ∧
      U ∩ V = {aK5 K e a, aK5 K e b} ∧
      c8 (ℝ × ℝ) d₀ (U ∪ buD K e a b) ∧
      c8 (ℝ × ℝ) d₁ (buD K e a b ∪ V) ∧
      d₀ ∪ d₁ = cNa K e ∧ d₀ ∩ d₁ = buD K e a b ∧
      d₀ ∩ cdD K e = U ∧ d₁ ∩ cdD K e = V ∧
      bVo K e t ⊆ U ∧ bVo K e u ⊆ V := by
  have hbound : ∀ s ∈ K.faces, s.card ≤ 3 := by
    intro s hs
    obtain ⟨t, ht, hst, htc⟩ := hpure s hs
    exact (Finset.card_le_card hst).trans_eq htc
  obtain ⟨U, V, d₀, d₁, hU, hV, hUV, gbo, hd₀, hd₁, oL, agh, de6, dsg⟩ :=
    acDu K hpure k9 abz e hab heq
  rcases acDs K hbound k9 e hab heq
    ht hu htc huc htu het heu hU hV hUV gbo with ⟨hTU, hWV⟩ | ⟨hTV, hWU⟩
  · exact ⟨U, V, d₀, d₁, hU, hV, hUV, gbo, hd₀, hd₁,
      oL, agh, de6, dsg, hTU, hWV⟩
  · exact ⟨V, U, d₁, d₀, hV, hU, by rw [union_comm]; exact hUV,
      by rw [inter_comm]; exact gbo,
      by simpa only [union_comm] using hd₁, by simpa only [union_comm] using hd₀,
      by rw [union_comm]; exact oL, by rw [inter_comm]; exact agh,
      dsg, de6, hTV, hWU⟩
end PoincareMT.aY.ash
end
section
open Set
namespace PoincareMT.aY
local notation "H0" => abh (Fin 0) (Fin 3) afV
local notation "X0" => lY (Fin 0) (Fin 3) afV
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "G0" => Multiplicative (Fin 3 → ℤ)
private noncomputable def i3x (i : Fin 3) : C(H0, C0) := by
  let c0 : C(H0, C0) := ⟨fun z => (ahg z).1.1,
      continuous_fst.comp (continuous_fst.comp ahg.continuous)⟩
  let c1 : C(H0, C0) := ⟨fun z => (ahg z).1.2,
      continuous_snd.comp (continuous_fst.comp ahg.continuous)⟩
  let c2 : C(H0, C0) := ⟨fun z => (ahg z).2,
      continuous_snd.comp ahg.continuous⟩
  exact ![c0, c1, c2] i
private noncomputable def i3y (x : H0) (i : Fin 3) :
    FundamentalGroup H0 x →* Multiplicative ℤ :=
  (acr.gcR (4 * (16 : ℝ)) (by norm_num)
    ((i3x i) x)).toMonoidHom.comp
    (FundamentalGroup.map (i3x i) x)
private theorem acF0 (x : H0) :
    Function.Injective (MonoidHom.pi (i3y x)) := by
  intro a b hab
  obtain ⟨a, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Path.Homotopic.Quotient.mk_surjective b
  apply Path.Homotopic.Quotient.eq.mpr
  have jU (i : Fin 3) :
      (a.map (i3x i).continuous).Homotopic
          (b.map (i3x i).continuous) := by
    apply Path.Homotopic.Quotient.exact
    have hi : (i3y x i) (Path.Homotopic.Quotient.mk a) =
        (i3y x i) (Path.Homotopic.Quotient.mk b) := by
      exact congrArg (fun z : (∀ j : Fin 3, Multiplicative ℤ) => z i) hab
    simpa only [i3y, FundamentalGroup.map_apply,
      Path.Homotopic.Quotient.mk_map] using
      (acr.gcR (4 * (16 : ℝ)) (by norm_num)
        ((i3x i) x)).injective hi
  let Q := ahg
  obtain ⟨hzero⟩ := jU 0
  obtain ⟨hone⟩ := jU 1
  obtain ⟨htwo⟩ := jU 2
  refine ⟨{
    toFun := fun z => Q.symm ((hzero z, hone z), htwo z)
    continuous_toFun := Q.symm.continuous.comp
      ((hzero.continuous.prodMk hone.continuous).prodMk htwo.continuous)
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    rw [hzero.apply_zero, hone.apply_zero, htwo.apply_zero]
    exact Q.symm_apply_apply (a t)
  · intro t
    rw [hzero.apply_one, hone.apply_one, htwo.apply_one]
    exact Q.symm_apply_apply (b t)
  · intro t s hs
    change Q.symm ((hzero (t, s), hone (t, s)), htwo (t, s)) = a s
    rw [hzero.eq_fst t hs, hone.eq_fst t hs, htwo.eq_fst t hs]
    exact Q.symm_apply_apply (a s)
noncomputable def nfy (x : H0) :
    FundamentalGroup H0 x →* G0 :=
  (MulEquiv.funMultiplicative (Fin 3) ℤ).symm.toMonoidHom.comp
    (MonoidHom.pi (i3y x))
theorem rAG (x : H0) :
    Function.Injective (nfy x) := by
  exact (MulEquiv.funMultiplicative (Fin 3) ℤ).symm.injective.comp
    (acF0 x)
noncomputable def nij (x : X0) :
    FundamentalGroup X0 x →* G0 :=
  (nfy (afz x)).comp
    (afz.bjn x).toMonoidHom
theorem rES (x : X0) :
    Function.Injective (nij x) :=
  (rAG _).comp
    (afz.bjn x).injective
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ Topology
namespace PoincareMT.aY.dO
local notation "I" => unitInterval
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
theorem acfr {u v c : ℝ} {r s : ℝ → ℝ}
    (hr : Qe r (Icc u v)) (hs : Qe s (Icc u v))
    (r8 : ∀ t ∈ Icc u v, (r t : Circle) = ((c + s t : ℝ) : Circle))
    {x : ℝ} (hx : x ∈ Icc u v) :
    ∀ t ∈ Icc u v, r t - (c + s t) = r x - (c + s x) := by
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  have hz (t : ℝ) (ht : t ∈ Icc u v) : ((r t - (c + s t) : ℝ) : Circle) = 0 := by
    rw [AddCircle.coe_sub, r8 t ht, sub_self]
  intro t ht
  exact (AddCircle.isCoveringMap_coe (4 * (8 : ℝ))).constOn_of_comp
    isPreconnected_Icc (hr.sub (continuousOn_const.add hs))
    (fun y hy z hz' => (hz y hy).trans (hz z hz').symm) ht hx
theorem aceK
    {D E : Set P2} {a b c : ℝ} (ha : a < 0) (hb : 0 < b)
    (hD : D ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc a b)
    (hE : E ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc a b)
    (H J : P2 ≃ₜ P2)
    (hfix : ∀ y, y ∉ interior D → H y = y)
    (c55 : ∀ y, y ∉ interior E → J y = y)
    (G : Ann ≃ₜ Ann)
    (ko : ∀ (z : Ann) (y : P2), y ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      (z : P2) = aXF c y →
      (G z : P2) = aXF c (J (H y)))
    (gamma : C(I, Ann)) (r r' : ℝ → P2)
    (hr : Qe r (Icc 0 1)) (hr' : Qe r' (Icc 0 1))
    (ju : ∀ t : I, (r t).2 ∈ Icc (-1 : ℝ) 1)
    (c3Y : ∀ t : I, (r' t).2 ∈ Icc (-1 : ℝ) 1)
    (aAt : ∀ t : I, aen 8 (by norm_num) (((r t).1 : Circle), (r t).2) = gamma t)
    (acfs : ∀ t : I, aen 8 (by norm_num) (((r' t).1 : Circle), (r' t).2) = G (gamma t))
    (k : ℤ) {x u v m d : ℝ}
    (hu : 0 ≤ u) (hux : u < x) (hxv : x < v) (hv : v ≤ 1) (hm : m ≠ 0)
    (hzero : (J (H ((r x).2, (r x).1 - (c + 32 * (k : ℝ))))).2 = 0)
    (acP : ∀ y ∈ Icc u v,
      (J (H ((r y).2, (r y).1 - (c + 32 * (k : ℝ))))).2 = m * (y - x))
    (hx' : (r' x).1 = d) :
    ∃ u' v' m' : ℝ, 0 ≤ u' ∧ u' < x ∧ x < v' ∧ v' ≤ 1 ∧ m' ≠ 0 ∧
      ∀ y ∈ Icc u' v', (r' y).1 - d = m' * (y - x) := by
  let Q (t : ℝ) : P2 := ((r t).2, (r t).1 - (c + 32 * (k : ℝ)))
  let P (t : ℝ) : P2 := J (H (Q t))
  have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hu hux, lt_of_lt_of_le hxv hv⟩
  have hrc : ContinuousAt r x := (hr x (Ioo_subset_Icc_self hx01)).continuousAt
    (Icc_mem_nhds hx01.1 hx01.2)
  have hpc : ContinuousAt (fun t => (P t).2) x := by dsimp [P, Q]; fun_prop
  have iJ : {t | (P t).2 ∈ Ioo a b} ∩ Ioo u v ∈ 𝓝 x :=
    Filter.inter_mem (hpc.preimage_mem_nhds (Ioo_mem_nhds (by simpa [P, Q, hzero] using ha)
      (by simpa [P, Q, hzero] using hb))) (Ioo_mem_nhds hux hxv)
  obtain ⟨l, w, hxw, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp iJ
  let u' := (l + x) / 2
  let v' := (x + w) / 2
  have cQ : Icc u' v' ⊆ {t | (P t).2 ∈ Ioo a b} ∩ Ioo u v := by
    intro t ht
    apply hsub
    constructor <;> dsimp [u', v'] at ht ⊢ <;> linarith [hxw.1, hxw.2, ht.1, ht.2]
  have hu'x : u' < x := by dsimp [u']; linarith [hxw.1]
  have hxv' : x < v' := by dsimp [v']; linarith [hxw.2]
  have ahM : Icc u' v' ⊆ Icc u v := fun t ht => Ioo_subset_Icc_self (cQ ht).2
  have h01 : Icc u' v' ⊆ Icc (0 : ℝ) 1 :=
    ahM.trans (Icc_subset_Icc hu hv)
  have kes (t : ℝ) (ht : t ∈ Icc u' v') : (P t).1 ∈ Icc (-1 : ℝ) 1 :=
    (e5h (fun z hz => (hE hz).1) J c55 (H (Q t))).mp
      ((e5h (fun z hz => (hD hz).1) H hfix (Q t)).mp
        (ju ⟨t, h01 ht⟩))
  have zW (t : ℝ) (ht : t ∈ Icc u' v') :
      ((r' t).1 : Circle) = ((c + (P t).2 : ℝ) : Circle) := by
    have hPt : P t ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b :=
      ⟨kes t ht, Ioo_subset_Icc_self (cQ ht).1⟩
    have hQt := (e5h hD H hfix (Q t)).mpr
      ((e5h hE J c55 (H (Q t))).mpr hPt)
    have hq : (gamma ⟨t, h01 ht⟩ : P2) = aXF c (Q t) := by
      rw [← aAt]
      have hp : ((32 * (k : ℝ) : ℝ) : Circle) = 0 :=
        (AddCircle.coe_eq_zero_iff (4 * (8 : ℝ))).mpr ⟨k, by simp [zsmul_eq_mul]; ring⟩
      change aen 8 (by norm_num) (((r t).1 : Circle), (r t).2) =
        aen 8 (by norm_num) (((c + ((r t).1 - (c + 32 * (k : ℝ))) : ℝ) : Circle), (r t).2)
      rw [show c + ((r t).1 - (c + 32 * (k : ℝ))) = (r t).1 - 32 * (k : ℝ) by ring,
        AddCircle.coe_sub, hp, sub_zero]
    have heq := (acfs ⟨t, h01 ht⟩).trans (ko (gamma ⟨t, h01 ht⟩) (Q t) hQt hq)
    exact congrArg Prod.fst (cVJ (L := 8) (d := 1) (by norm_num) (by norm_num)
      (a₁ := (((r' t).1 : Circle), ⟨(r' t).2, c3Y ⟨t, h01 ht⟩⟩))
      (a₂ := (((c + (P t).2 : ℝ) : Circle), ⟨(P t).1, kes t ht⟩)) heq)
  have hPc : Qe (fun t => (P t).2) (Icc u' v') := by
    exact continuous_snd.comp_continuousOn (J.continuous.comp_continuousOn
      (H.continuous.comp_continuousOn ((hr.mono h01).snd.prodMk
        ((hr.mono h01).fst.sub continuousOn_const))))
  have hdiff := acfr ((hr'.mono h01).fst) hPc zW
    (show x ∈ Icc u' v' from ⟨hu'x.le, hxv'.le⟩)
  refine ⟨u', v', m, (h01 ⟨le_rfl, hu'x.le.trans hxv'.le⟩).1, hu'x, hxv',
    (h01 ⟨hu'x.le.trans hxv'.le, le_rfl⟩).2, hm, ?_⟩
  intro y hy
  have hd := hdiff y hy
  have hg := acP y (ahM hy)
  change (P y).2 = m * (y - x) at hg
  change (r' y).1 - (c + (P y).2) = (r' x).1 - (c + (P x).2) at hd
  have hp0 : (P x).2 = 0 := hzero
  rw [hx', hp0] at hd
  linarith
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "I" => unitInterval
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
theorem aceE (c : ℝ) {D E : Set P2} {a b : ℝ}
    (hD : c8 P2 D (frontier D))
    (hE : c8 P2 E (frontier E))
    (oT : b - a < 32) (ha : a ≤ 0) (hb : 0 ≤ b)
    (aa9 : D ∪ E ⊆ Ioo (-1 : ℝ) 1 ×ˢ Icc a b)
    (H J : I → P2 ≃ₜ P2)
    (hzero : H 0 = Homeomorph.refl P2) (i1L : J 0 = Homeomorph.refl P2)
    (hfix : ∀ t x, x ∉ interior D → H t x = x)
    (c55 : ∀ t x, x ∉ interior E → J t x = x)
    (hc : Qh (fun z : I × P2 => H z.1 z.2))
    (hci : Qh (fun z : I × P2 => (H z.1).symm z.2))
    (jc : Qh (fun z : I × P2 => J z.1 z.2))
    (jci : Qh (fun z : I × P2 => (J z.1).symm z.2))
    (f fi g gi : (ℝ × P2) → P2)
    (hf : fF f (Icc (0 : ℝ) 1 ×ˢ D))
    (hfi : fF fi (Icc (0 : ℝ) 1 ×ˢ D))
    (hg : fF g (Icc (0 : ℝ) 1 ×ˢ E))
    (hgi : fF gi (Icc (0 : ℝ) 1 ×ˢ E))
    (hv : ∀ t : I, ∀ x : D, f (t, x) = H t x)
    (hiv : ∀ t : I, ∀ x : D, fi (t, x) = (H t).symm x)
    (jv : ∀ t : I, ∀ x : E, g (t, x) = J t x)
    (jiv : ∀ t : I, ∀ x : E, gi (t, x) = (J t).symm x) :
    ∃ G : Ann ≃ₜ Ann, bHk G ∧
      (∀ (x : Ann) (y : P2), y ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
        (x : P2) = aXF c y →
        (G x : P2) = aXF c (J 1 (H 1 y))) ∧
      ∀ (x : Ann) (r : P2), r.2 ∈ Icc (-1 : ℝ) 1 →
        (x : P2) = aen 8 (by norm_num) ((r.1 : Circle), r.2) →
        (G x ∈ range (fun t : I => axd (t, (c : Circle))) ↔
          ∃ k : ℤ, (J 1 (H 1 (r.2, r.1 - (c + 32 * (k : ℝ))))).2 = 0) := by
  have hDS := fun x hx => aa9 (Or.inl hx : x ∈ D ∪ E)
  have hES := fun x hx => aa9 (Or.inr hx : x ∈ D ∪ E)
  have hDT : D ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc a b :=
    fun x hx => ⟨Ioo_subset_Icc_self (hDS x hx).1, (hDS x hx).2⟩
  have hET : E ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc a b :=
    fun x hx => ⟨Ioo_subset_Icc_self (hES x hx).1, (hES x hx).2⟩
  obtain ⟨A, F, Fi, hA0, hF, hFi, hFv, b3O, hAc, iRc, hAr, hAo, hAa, _⟩ :=
    rvq c hD oT hDS H hzero hfix hc hci
      f fi hf hfi hv hiv
  obtain ⟨B, Q, Qi, hB0, hQ, hQi, hQv, ncE, hBc, hBci, hBr, hBo, hBa, _⟩ :=
    rvq c hE oT hES J i1L c55 jc jci
      g gi hg hgi jv jiv
  have hA : bHk (A 1) :=
    ⟨A, F, Fi, hA0, rfl, hF, hFi, hFv, b3O, hAc, iRc, hAr⟩
  have hB : bHk (B 1) :=
    ⟨B, Q, Qi, hB0, rfl, hQ, hQi, hQv, ncE, hBc, hBci, hBr⟩
  refine ⟨(A 1).trans (B 1), hA.trans hB, ?_, ?_⟩
  · exact ncQ oT hDT hET (H 1) (J 1)
      (hfix 1) (c55 1) (A 1) (B 1) (hAo 1) (hBo 1) (hAa 1) (hBa 1)
  · exact acft oT ha hb hDT hET (H 1) (J 1)
      (hfix 1) (c55 1) (A 1) (B 1) (hAo 1) (hBo 1) (hAa 1) (hBa 1)
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "I" => unitInterval
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem acfl
    (G : Ann ≃ₜ Ann) (hG : G.f8)
    (apy : ∀ side z, G (ab3 side z) = ab3 side z)
    (hmem : ∀ x : Ann, x ∈ range (fun t : I => axd (t, 0)) ↔
      G x ∈ range (fun t : I => axd (t, 0))) :
    bHk G := by
  have hfix (x : Ann) (hx : depth 8 (x : P2) = -1 ∨ depth 8 (x : P2) = 1) : G x = x := by
    rcases hx with hx | hx
    · have hx' : x ∈ range (ab3 false) := by rw [beC]; exact hx
      obtain ⟨z, rfl⟩ := hx'
      exact apy false z
    · have hx' : x ∈ range (ab3 true) := by rw [beC]; exact hx
      obtain ⟨z, rfl⟩ := hx'
      exact apy true z
  obtain ⟨H, F, Fi, h0, nT, hc, hci, hF, hFi, hv, hiv, j8⟩ :=
    acfm G hG hfix hmem
  have hH : bHk (H 1) :=
    ⟨H, F, Fi, h0, rfl, hF, hFi, hv, hiv, hc, hci, fun t side z =>
      nT t _ (by rw [bcZ]; cases side <;> simp)⟩
  have cpG : bHk (G.trans (H 1)) :=
    aceY (G.trans (H 1))
      (hG.trans hH.ncG)
      (fun side z => by change H 1 (G (ab3 side z)) = _; rw [apy, hH.aia])
      j8
  have h := cpG.trans hH.symm
  have heq : (G.trans (H 1)).trans (H 1).symm = G := by
    apply Homeomorph.ext
    intro x
    exact (H 1).symm_apply_apply (G x)
  exact heq ▸ h
theorem acen
    (G : Ann ≃ₜ Ann) (hG : G.f8)
    (apy : ∀ side z, G (ab3 side z) = ab3 side z)
    (aQu : eEH
      ⟨fun t : I => G (axd (t, 0)), by fun_prop⟩) :
    bHk G := by
  obtain ⟨H, F, Fi, h0, nT, hc, hci, hF, hFi, hv, hiv, hmem⟩ := aQu
  have hH : bHk (H 1) :=
    ⟨H, F, Fi, h0, rfl, hF, hFi, hv, hiv, hc, hci, fun t side z =>
      nT t _ (by rw [bcZ]; cases side <;> simp)⟩
  have j8 (x : Ann) : x ∈ range (fun t : I => axd (t, 0)) ↔
      (G.trans (H 1)) x ∈ range (fun t : I => axd (t, 0)) := by
    change _ ↔ H 1 (G x) ∈ _
    rw [← hmem (G x)]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, G.injective ht⟩
  have cpG := acfl
    (G.trans (H 1)) (hG.trans hH.ncG)
    (fun side z => by change H 1 (G (ab3 side z)) = _; rw [apy, hH.aia]) j8
  have h := cpG.trans hH.symm
  have heq : (G.trans (H 1)).trans (H 1).symm = G := by
    apply Homeomorph.ext
    intro x
    exact (H 1).symm_apply_apply (G x)
  exact heq ▸ h
theorem eEH.acfn
    (gamma : C(I, Ann)) (G : Ann ≃ₜ Ann)
    (hG : bHk G)
    (aQu : eEH
      ⟨fun t => G (gamma t), G.continuous.comp gamma.continuous⟩) :
    eEH gamma := by
  obtain ⟨K, Q, Qi, k0, acfo, kc, kci, hQ, hQi, kv, kiv, hmem⟩ := aQu
  have hK : bHk (K 1) :=
    ⟨K, Q, Qi, k0, rfl, hQ, hQi, kv, kiv, kc, kci, fun t side z =>
      acfo t _ (by rw [bcZ]; cases side <;> simp)⟩
  obtain ⟨H, F, Fi, h0, h1, hF, hFi, hv, hiv, hc, hci, apy⟩ := hG.trans hK
  refine ⟨H, F, Fi, h0, ?_, hc, hci, hF, hFi, hv, hiv, ?_⟩
  · intro t x hx
    rcases hx with hx | hx
    · have hx' : x ∈ range (ab3 false) := by rw [beC]; exact hx
      obtain ⟨z, rfl⟩ := hx'
      exact apy t false z
    · have hx' : x ∈ range (ab3 true) := by rw [beC]; exact hx
      obtain ⟨z, rfl⟩ := hx'
      exact apy t true z
  · intro x
    rw [h1]
    change x ∈ range gamma ↔ K 1 (G x) ∈ _
    rw [← hmem (G x)]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, G.injective ht⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "Z" => ((Prod.snd : P2 → ℝ) ⁻¹' ({0} : Set ℝ))
theorem acf9 {r : ℝ → P2}
    (hr : fF r (Icc 0 1)) (hi : InjOn r (Icc 0 1))
    (ju : ∀ t ∈ Icc (0 : ℝ) 1, (r t).2 ∈ Icc (-1 : ℝ) 1)
    (kZ : ∀ t ∈ Ioo (0 : ℝ) 1, (r t).2 ∈ Ioo (-1 : ℝ) 1)
    (acR : (r 0).2 = -1) (htop : (r 1).2 = 1)
    (aXZ : ∀ (s t : ℝ), s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      ∀ k : ℤ, r s = r t + (32 * (k : ℝ), 0) → s = t ∧ k = 0)
    {c d : ℝ} (afA3 : (r 0).1 < c) (afA4 : (r 1).1 < c)
    (habove : ∃ t ∈ Icc (0 : ℝ) 1, c < (r t).1)
    (sW : ∀ t ∈ Icc (0 : ℝ) 1, (r t).1 - c ≤ d)
    (h0 : ∀ k : ℤ, (r 0).1 ≠ c + 32 * (k : ℝ))
    (h1 : ∀ k : ℤ, (r 1).1 ≠ c + 32 * (k : ℝ))
    (hfinite : ∀ k : ℤ, {t ∈ Icc (0 : ℝ) 1 | (r t).1 = c + 32 * (k : ℝ)}.Finite)
    (hreg : ∀ (k : ℤ) (x : ℝ), x ∈ Icc (0 : ℝ) 1 → (r x).1 = c + 32 * (k : ℝ) →
      ∃ u v m : ℝ, u < x ∧ x < v ∧ m ≠ 0 ∧
        ∀ y ∈ Icc u v, (r y).1 - (c + 32 * (k : ℝ)) = m * (y - x)) :
    ∃ (k : ℤ) (a b : ℝ) (u v : P2) (B : Set P2),
      0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ u.1 < v.1 ∧
      {u, v} = ({aEi r (c + 32 * (k : ℝ)) a,
        aEi r (c + 32 * (k : ℝ)) b} : Set P2) ∧
      c8 P2 B
        ((aEi r (c + 32 * (k : ℝ)) '' Icc a b) ∪ segment ℝ u v) ∧
      Qc B ∧ B ⊆ Ioo (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) d ∧
      B ∩ Z = segment ℝ u v ∧
      B ∩ (⋃ j : ℤ, aEi r (c + 32 * (j : ℝ)) '' Icc (0 : ℝ) 1) =
        aEi r (c + 32 * (k : ℝ)) '' Icc a b ∧
      (⋃ j : ℤ, aEi r (c + 32 * (j : ℝ)) '' Icc (0 : ℝ) 1) ∩
        segment ℝ u v = {u, v} := by
  classical
  choose J hJ hdis hcover using fun k => acgb hr hi
    ju kZ acR htop (h0 k) (h1 k) (hfinite k) (hreg k)
  let Q (k : ℤ) := aEi r (c + 32 * (k : ℝ))
  let C : Set P2 := Ioo (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) d
  let K := (i1O hr c d).toFinset
  let I := Σ k : {k : ℤ // k ∈ K}, {p : P2 // p ∈ J k.val}
  let W (i : I) : Set P2 := Q i.1.val '' Icc i.2.val.1 i.2.val.2
  let a (i : I) : P2 := Q i.1.val i.2.val.1
  let b (i : I) : P2 := Q i.1.val i.2.val.2
  have z4 (i : I) := hJ i.1.val i.2.val i.2.property
  have hsub (i : I) : Icc i.2.val.1 i.2.val.2 ⊆ Icc (0 : ℝ) 1 :=
    fun t ht => ⟨(z4 i).1.trans ht.1, ht.2.trans (z4 i).2.2.1⟩
  have bY3 : Pairwise fun i j : I => Disjoint (W i) (W j) := by
    intro i j hij
    by_cases hk : i.1 = j.1
    · have hp : i.2.val ≠ j.2.val := by
        intro hp
        apply hij
        exact Sigma.ext hk (by cases i; cases j; cases hk; exact heq_of_eq (Subtype.ext hp))
      simpa only [W, Q, hk] using hdis i.1.val i.2.val i.2.property j.2.val
        (by simpa only [hk] using j.2.property) hp
    · exact (ncZ aXZ c
        (fun h => hk (Subtype.ext h))).mono (image_mono (hsub i)) (image_mono (hsub j))
  obtain ⟨t, ht, hct⟩ := habove
  have htQ : Q 0 t ∈ ejU := by
    change ((r t).2 ∈ Icc (-1 : ℝ) 1) ∧ 0 ≤ (r t).1 - (c + 32 * ((0 : ℤ) : ℝ))
    exact ⟨ju t ht, by simp only [Int.cast_zero, mul_zero, add_zero]; linarith⟩
  obtain ⟨p, hp, s, hs, hst⟩ := mem_iUnion₂.mp
    ((hcover 0).subset ⟨mem_image_of_mem (Q 0) ht, htQ⟩)
  have hK0 : (0 : ℤ) ∈ K := (i1O hr c d).mem_toFinset.mpr
    ⟨t, ht, by simpa only [Int.cast_zero, mul_zero, add_zero] using
      (show     (r t).1 - c ∈ Icc 0 d from ⟨by linarith, sW t ht⟩)⟩
  let seed : I := ⟨⟨0, hK0⟩, ⟨p, hp⟩⟩
  have acgs {y : ℝ} (hy : y ∈ Icc p.1 p.2) : y ∈ Ioo (0 : ℝ) 1 := by
    have hyI := hsub seed hy
    have hyD := (z4 seed).2.2.2.2.2.1 (mem_image_of_mem (Q 0) hy)
    have hfy : c ≤ (r y).1 := by
      have hh := hyD.2
      change 0 ≤ (r y).1 - (c + 32 * ((0 : ℤ) : ℝ)) at hh
      simp only [Int.cast_zero, mul_zero, add_zero] at hh
      linarith
    constructor
    · exact lt_of_le_of_ne hyI.1 (by intro h; rw [← h] at hfy; linarith)
    · exact lt_of_le_of_ne hyI.2 (by intro h; rw [h] at hfy; linarith)
  have rv2 : W seed ⊆ C := by
    rintro _ ⟨y, hy, rfl⟩
    have hyD := (z4 seed).2.2.2.2.2.1 (mem_image_of_mem (Q 0) hy)
    refine ⟨kZ y (acgs hy), hyD.2, ?_⟩
    simpa only [Q, aEi, seed, Int.cast_zero, mul_zero, add_zero] using
      sW y (hsub seed hy)
  have ncq : a seed ∈ Z ∧ b seed ∈ Z := by
    have cW := (z4 seed).2.2.2.2.2.2
    have j6 (y : P2) (hy : y ∈ ({a seed, b seed} : Set P2)) : y ∈ Z := by
      have hyW := (z4 seed).2.2.2.1.1 hy
      have hyC := rv2 hyW
      have hyF := (cW.symm.subset hy).2
      rcases (i1N ((z4 seed).2.2.2.2.2.1 hyW)).mp hyF with h | h | h
      · exact (hyC.1.1.ne' h).elim
      · exact (hyC.1.2.ne h).elim
      · exact h
    exact ⟨j6 _ (by simp), j6 _ (by simp)⟩
  obtain ⟨i, u, v, B, huv, aqI, hB, hBc, hBC, cpN, dqb, hbase⟩ :=
    acdp W a b
      (fun i => (z4 i).2.2.2.1) (fun i => (z4 i).2.2.2.2.1)
      (fun i => (z4 i).2.2.2.2.2.2) (fun i => (z4 i).2.2.2.2.2.1)
      (fun _ hx => hx.2) (fun _ hx => (i1N hx.1).mpr
        (Or.inr (Or.inr hx.2))) bY3 seed ncq
      ((convex_Ioo _ _).prod (convex_Icc _ _)) rv2
      (fun _ hx => ⟨Ioo_subset_Icc_self hx.1, hx.2.1⟩)
  have w7 {z : P2} (hzC : z ∈ C)
      (hz : z ∈ ⋃ k : ℤ, Q k '' Icc (0 : ℝ) 1) : z ∈ ⋃ j : I, W j := by
    obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.mp hz
    have hk : k ∈ K := (i1O hr c d).mem_toFinset.mpr
      ⟨t, ht, hzC.2⟩
    have hzD : Q k t ∈ ejU := ⟨Ioo_subset_Icc_self hzC.1, hzC.2.1⟩
    obtain ⟨p, hp, hpz⟩ := mem_iUnion₂.mp ((hcover k).subset ⟨mem_image_of_mem (Q k) ht, hzD⟩)
    exact mem_iUnion.mpr ⟨⟨⟨k, hk⟩, ⟨p, hp⟩⟩, hpz⟩
  have oL : B ∩ (⋃ k : ℤ, Q k '' Icc (0 : ℝ) 1) = W i := by
    apply Subset.antisymm
    · exact fun z hz => dqb.subset ⟨hz.1, w7 (hBC hz.1) hz.2⟩
    · intro z hz
      exact ⟨hB.1 (Or.inl hz), mem_iUnion.mpr ⟨i.1.val, image_mono (hsub i) hz⟩⟩
  refine ⟨i.1.val, i.2.val.1, i.2.val.2, u, v, B, (z4 i).1,
    (z4 i).2.1, (z4 i).2.2.1, huv, aqI, hB, hBc, hBC, cpN, oL, ?_⟩
  apply Subset.antisymm
  · intro z hz
    exact hbase.subset ⟨w7 (hBC (hB.1 (Or.inr hz.2))) hz.1, hz.2⟩
  · intro z hz
    have hz' := hbase.symm.subset hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz'.1
    exact ⟨mem_iUnion.mpr ⟨j.1.val, image_mono (hsub j) hj⟩, hz'.2⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ Topology unitInterval
namespace PoincareMT.aY.dO
theorem acfU
    {f : ℝ → ℝ} (hf : Qe f (Icc (0 : ℝ) 1)) (hf0 : f 0 = 0)
    {period c : ℝ} (hc : 0 < c) (hcp : c < period)
    (kO : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k : ℤ, f t ≠ c + period * (k : ℝ)) :
    ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ Ioo (c - period) c := by
  intro t ht
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 :=
    fun x hx => ⟨hx.1, hx.2.trans ht.2⟩
  constructor
  · by_contra hn
    have hft : f t ≤ c - period := le_of_not_gt hn
    obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc' ht.1 (hf.mono hsub)
      (show c - period ∈ Icc (f t) (f 0) from ⟨hft, by rw [hf0]; linarith⟩)
    apply kO u (hsub hu) (-1)
    simpa only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, ← sub_eq_add_neg] using hfu
  · by_contra hn
    have hft : c ≤ f t := le_of_not_gt hn
    obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc ht.1 (hf.mono hsub)
      (show c ∈ Icc (f 0) (f t) from ⟨by rw [hf0]; exact hc.le, hft⟩)
    apply kO u (hsub hu) 0
    simpa only [Int.cast_zero, mul_zero, add_zero] using hfu
theorem acfV
    {f : ℝ → ℝ} (hf : Qe f (Icc (0 : ℝ) 1)) (hf0 : f 0 = 0)
    {period c : ℝ} (hc : 0 < c) (hcp : c < period)
    (kO : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k : ℤ, f t ≠ c + period * (k : ℝ)) :
    ∃ a b : ℝ, c - period < a ∧ a ≤ 0 ∧ 0 ≤ b ∧ b < c ∧ b - a < period ∧
      ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ Icc a b := by
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hf
  have hbounds := acfU hf hf0 hc hcp kO
  have g9E : f s ≤ 0 := by
    simpa only [hf0] using (show f s ≤ f 0 from hmin ⟨le_rfl, zero_le_one⟩)
  have cbd : 0 ≤ f t := by
    simpa only [hf0] using (show f 0 ≤ f t from hmax ⟨le_rfl, zero_le_one⟩)
  refine ⟨f s, f t, (hbounds s hs).1, g9E, cbd, (hbounds t ht).2, ?_, ?_⟩
  · linarith [(hbounds s hs).1, (hbounds t ht).2]
  · intro u hu
    exact ⟨hmin hu, hmax hu⟩
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
theorem acfW
    (gamma : C(I, Ann)) {r : ℝ → P2}
    (hr : fF r (Icc 0 1)) (hi : InjOn r (Icc 0 1))
    (hr0 : r 0 = (0, -1)) (hr1 : r 1 = (0, 1))
    (r8 : ∀ t : I, aen 8 (by norm_num) (((r t).1 : Circle), (r t).2) = gamma t)
    (ju : ∀ t : I, (r t).2 ∈ Icc (-1 : ℝ) 1)
    (kZ : ∀ t ∈ Ioo (0 : ℝ) 1, (r t).2 ∈ Ioo (-1 : ℝ) 1)
    {c : ℝ} (hc : 0 < c) (hc32 : c < 32)
    (kO : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k : ℤ, (r t).1 ≠ c + 32 * (k : ℝ)) :
    eEH gamma := by
  have hangle : Qe (fun t => (r t).1) (Icc (0 : ℝ) 1) :=
    continuous_fst.comp_continuousOn hr.continuousOn
  have hzero : (r 0).1 = 0 := congrArg Prod.fst hr0
  obtain ⟨a, b, _, _, _, _, oT, hbound⟩ :=
    acfV hangle hzero hc hc32 kO
  exact acfY gamma hr hi hr0 hr1 r8
    ju kZ oT (fun t => hbound t t.property)
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem acf0
    (Q : ℤ → ℝ → P2) (hQ : ∀ j, fF (Q j) (Icc 0 1))
    (hdis : Pairwise fun i j => Disjoint (Q i '' Icc (0 : ℝ) 1) (Q j '' Icc (0 : ℝ) 1))
    (k : ℤ) (hi : InjOn (Q k) (Icc 0 1))
    {u v : ℝ} (huv : u < v) (mo : ∀ x ∈ Ioo u v, 0 < (Q k x).2)
    (hleft : ∃ a b m : ℝ, 0 ≤ a ∧ a < u ∧ u < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
      ∀ x ∈ Icc a b, (Q k x).2 - 0 = m * (x - u))
    (hright : ∃ a b m : ℝ, 0 ≤ a ∧ a < v ∧ v < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
      ∀ x ∈ Icc a b, (Q k x).2 - 0 = m * (x - v))
    {B U : Set P2} (hB : B ∩ (⋃ j : ℤ, Q j '' Icc (0 : ℝ) 1) = Q k '' Icc u v)
    (K : Finset ℤ)
    (w7 : ∀ j s, s ∈ Icc (0 : ℝ) 1 → Q j s ∈ U → j ∈ K) :
    ∃ (l t : ℝ) (T : SimplicialComplex ℝ P2) (E : Set P2),
      0 < l ∧ l < u ∧ v < t ∧ t < 1 ∧ T.faces.Finite ∧
      T.space = Q k '' Icc l u ∪ Q k '' Icc v t ∧
      (∀ x ∈ T.space, x.2 ≤ 0) ∧
      (∀ x ∈ T.space, x.2 = 0 → x = Q k u ∨ x = Q k v) ∧
      (∃ m n : ℝ, 0 < m ∧ n < 0 ∧
        (∀ s ∈ Icc l u, (Q k s).2 = m * (s - u)) ∧
        (∀ s ∈ Icc v t, (Q k s).2 = n * (s - v))) ∧
      Qc E ∧ Disjoint B E ∧
      E = (Q k '' Icc 0 l ∪ Q k '' Icc t 1) ∪
        (⋃ j ∈ K.erase k, Q j '' Icc (0 : ℝ) 1) ∧
      E ⊆ (⋃ j : ℤ, Q j '' Icc (0 : ℝ) 1) \ (Q k '' Ioo u v) ∧
      ((⋃ j : ℤ, Q j '' Icc (0 : ℝ) 1) ∩ U) \ (Q k '' Ioo u v) ⊆ T.space ∪ E := by
  classical
  have hu : 0 < u := by obtain ⟨a, b, m, ha, hau, _⟩ := hleft; exact ha.trans_lt hau
  have hv : v < 1 := by
    obtain ⟨a, b, m, _, _, hvb, hb, _⟩ := hright
    exact hvb.trans_le hb
  have hsub : Icc u v ⊆ Icc (0 : ℝ) 1 :=
    fun y hy => ⟨hu.le.trans hy.1, hy.2.trans hv.le⟩
  have hBq : B ∩ (Q k '' Icc (0 : ℝ) 1) = Q k '' Icc u v := by
    apply Subset.antisymm
    · exact fun x hx => hB.subset ⟨hx.1, mem_iUnion.mpr ⟨k, hx.2⟩⟩
    · intro x hx
      exact ⟨(hB.symm.subset hx).1, image_mono hsub hx⟩
  obtain ⟨l, t, T, E₀, hl, hlu, hvt, ht, hT, hTs, jG, mJ, eI5,
    hE₀, hBE₀, khx, hcover⟩ := acf1
      (hQ k) hi huv mo hleft hright hBq
  let E₁ := ⋃ j ∈ K.erase k, Q j '' Icc (0 : ℝ) 1
  have hE₁ : Qc E₁ := (K.erase k).isCompact_biUnion fun j _ =>
    isCompact_Icc.image_of_continuousOn (hQ j).continuousOn
  have hBE₁ : Disjoint B E₁ := by
    apply disjoint_left.mpr
    intro x hxB hxE
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxE
    have hxk := hB.subset ⟨hxB, mem_iUnion.mpr ⟨j, hxj⟩⟩
    exact disjoint_left.mp (hdis (Finset.mem_erase.mp hj).1) hxj
      (image_mono hsub hxk)
  refine ⟨l, t, T, E₀ ∪ E₁, hl, hlu, hvt, ht, hT, hTs, jG, mJ,
    eI5, hE₀.union hE₁, disjoint_union_right.mpr ⟨hBE₀, hBE₁⟩,
    by rw [khx], ?_, ?_⟩
  · intro x hx
    rcases hx with hx | hx
    · rw [khx] at hx
      rcases hx with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (hlu.trans (huv.trans hv)).le⟩
        refine ⟨mem_iUnion.mpr ⟨k, mem_image_of_mem (Q k) hsI⟩, ?_⟩
        rintro ⟨y, hy, hys⟩
        have he := hi (hsub (Ioo_subset_Icc_self hy)) hsI hys
        linarith [hy.1, hs.2]
      · have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨(hu.trans (huv.trans hvt)).le.trans hs.1, hs.2⟩
        refine ⟨mem_iUnion.mpr ⟨k, mem_image_of_mem (Q k) hsI⟩, ?_⟩
        rintro ⟨y, hy, hys⟩
        have he := hi (hsub (Ioo_subset_Icc_self hy)) hsI hys
        linarith [hy.2, hs.1]
    · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
      refine ⟨mem_iUnion.mpr ⟨j, hxj⟩, ?_⟩
      intro hxk
      exact disjoint_left.mp (hdis (Finset.mem_erase.mp hj).1) hxj
        (image_mono (Ioo_subset_Icc_self.trans hsub) hxk)
  rintro x ⟨⟨hx, hxU⟩, atQ⟩
  obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.mp hx
  by_cases hj : j = k
  · subst j
    have eri : s ∉ Ioo u v := fun h => atQ (mem_image_of_mem (Q k) h)
    rcases hcover (mem_image_of_mem (Q k) ⟨hs, eri⟩) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (mem_iUnion₂.mpr
      ⟨j, Finset.mem_erase.mpr ⟨hj, w7 j s hs hxU⟩, mem_image_of_mem (Q j) hs⟩))
theorem acfZ {r : ℝ → P2}
    (hr : fF r (Icc 0 1)) {c d : ℝ} (hd : d < 32)
    {B : Set P2} (hB : B ⊆ Ioo (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) d) :
    ∃ (ε : ℝ) (K : Finset ℤ), 0 < ε ∧ d + 2 * ε < 32 ∧
      B ⊆ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-ε) (d + ε) ∧
      ∀ (j : ℤ) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
        aEi r (c + 32 * (j : ℝ)) s ∈
          Ioo (-1 : ℝ) 1 ×ˢ Ioo (-ε) (d + ε) → j ∈ K := by
  classical
  let ε := (32 - d) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  let K := (i1O hr (c - ε) (d + 2 * ε)).toFinset
  refine ⟨ε, K, hε, by dsimp [ε]; linarith, ?_, ?_⟩
  · intro x hx
    have hh := hB hx
    exact ⟨hh.1, by linarith [hh.2.1], by linarith [hh.2.2]⟩
  · intro j s hs hx
    apply (i1O hr (c - ε) (d + 2 * ε)).mem_toFinset.mpr
    refine ⟨s, hs, ?_⟩
    have hx := hx.2
    change -ε < (r s).1 - (c + 32 * (j : ℝ)) ∧
      (r s).1 - (c + 32 * (j : ℝ)) < d + ε at hx
    constructor <;> linarith [hx.1, hx.2]
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology wZ
namespace PoincareMT.aY.aqa
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
theorem aGT.accG
    {E V X ι : Type*}
    [Qf E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Qf V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Qb X] [T2Space X]
    {p : ℝ} [Fact (0 < p)] {K : SimplicialComplex ℝ E}
    (M : aGT p K)
    (e : ι → Qa X V)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    {S : Set X} (H : K.space ≃ₜ S) (F : E → X)
    (hF : e5 e F K.space) (aos : ∀ x : K.space, F x = (H x : X))
    {r : ℝ} (hr : 0 < r) (oT : r < p / 2) :
    ∃ (h : (AddCircle p × AddCircle p) ≃ₜ S)
      (B : Set X) (hBS : B ⊆ S) (A : Ann ≃ₜ B) (j : P2 → X),
      (∀ z : Square p, h (projection p z) = H (M.map z)) ∧
      Qc B ∧ IsClosed B ∧
      e5 e j Ann ∧ (∀ z : Ann, j z = (A z : X)) ∧
      IsOpen ((Subtype.val : S → X) ⁻¹' dO.a6b A) ∧
      (∀ z : Circle, (A (dO.aU1 z) : X) =
        (h (AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) p (by norm_num)
          (Fact.out : (0 : ℝ) < p).ne' z, ((p / 2 : ℝ) : AddCircle p)) : X)) ∧
      (∃ retract : C(S, AddCircle p), ∀ z : Circle,
        retract ⟨A (dO.aU1 z), hBS (A (dO.aU1 z)).property⟩ =
          AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) p (by norm_num)
            (Fact.out : (0 : ℝ) < p).ne' z) ∧
      ∀ {R : Set X} (hSR : S ⊆ R)
      (gamma : C(Q2, dO.a6b A)), Function.Injective gamma →
      ∀ (g : V2 → X), e5 e g Q2 →
      (∀ x : Q2, g x = (gamma x : X)) →
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (dO.acZ.map
        (((ContinuousMap.inclusion
          ((dO.cM3 A).trans
            (hBS.trans hSR))).comp gamma).continuous))) ≠ 1 →
      ∃ q : Q2 ≃ₜ Circle,
        Nonempty (((ContinuousMap.inclusion (dO.cM3 A)).comp gamma).Homotopy
          ((⟨A, A.continuous⟩ : C(Ann, B)).comp
            (dO.aU1.comp ⟨q, q.continuous⟩))) := by
  obtain ⟨h, b, B, hBS, A, j, N, hvalue, _, _, _, hcompact, hclosed,
    hj, ruJ, _, b7c, bqs, hmark, lP, _⟩ :=
    M.accP e H F hF aos hr oT
  have hN : (Subtype.val : S → X) ⁻¹' dO.a6b A = N := by
    ext x
    constructor
    · intro hx
      have hxB := dO.cM3 A hx
      let y : B := ⟨x, hxB⟩
      have hd := (dO.gdJ A y).mp hx
      have hm := (hmark (A.symm y)).mpr hd
      simpa only [A.apply_symm_apply] using hm
    · intro hx
      let y : B := ⟨x, bqs hx⟩
      apply (dO.gdJ A y).mpr
      apply (hmark (A.symm y)).mp
      simpa only [A.apply_symm_apply] using hx
  refine ⟨h, B, hBS, A, j, hvalue, hcompact, hclosed, hj, ruJ,
    hN.symm ▸ b7c, lP, ?_, ?_⟩
  · refine ⟨⟨fun x => (h.symm x).1, h.symm.continuous.fst⟩, ?_⟩
    intro z
    have heq : (⟨A (dO.aU1 z),
        hBS (A (dO.aU1 z)).property⟩ : S) =
        h (AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) p (by norm_num)
          (Fact.out : (0 : ℝ) < p).ne' z, ((p / 2 : ℝ) : AddCircle p)) :=
      Subtype.ext (lP z)
    change (h.symm _).1 = _
    rw [heq, h.symm_apply_apply]
  intro R hSR gamma hinj g hg clF anv
  exact dO.accQ e lV A j hj ruJ
    (dO.cM3 A) (hBS.trans hSR)
    (fun x => (dO.gdJ A
      ⟨x, dO.cM3 A x.property⟩).mp x.property)
    gamma hinj g hg clF anv
noncomputable def eEB {X : Type*} [Qb X]
    {B S : Set X} (A : Ann ≃ₜ B) (hBS : B ⊆ S) : C(Circle, S) :=
  (ContinuousMap.inclusion hBS).comp
    ((⟨A, A.continuous⟩ : C(Ann, B)).comp dO.aU1)
theorem accL {X : Type*} [Qb X]
    {B S : Set X} (A : Ann ≃ₜ B) (hBS : B ⊆ S) (z : Circle) :
    (eEB A hBS z : X) ∈ dO.a6b A :=
  dO.accR A z
theorem accJ
    {X : Type*} [Qb X] {p : ℝ} [Fact (0 < p)]
    {B S : Set X} (A : Ann ≃ₜ B) (hBS : B ⊆ S)
    (retract : C(S, AddCircle p))
    (hret : ∀ z : Circle,
      retract ⟨A (dO.aU1 z), hBS (A (dO.aU1 z)).property⟩ =
        AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) p (by norm_num)
          (Fact.out : (0 : ℝ) < p).ne' z) :
    ¬ IsOfFinOrder (G := FundamentalGroup S (eEB A hBS 0))
      (Path.Homotopic.Quotient.mk ((AddCircle.bGW (4 * (8 : ℝ))).map
        (eEB A hBS).continuous)) := by
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  let scale := AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) p (by norm_num)
    (Fact.out : (0 : ℝ) < p).ne'
  let r : C(S, Circle) := ⟨fun x => scale.symm (retract x),
    scale.symm.continuous.comp retract.continuous⟩
  apply accS (eEB A hBS) r
  intro z
  change scale.symm (retract _) = z
  exact (congrArg scale.symm (hret z)).trans (scale.symm_apply_apply z)
end PoincareMT.aY.aqa
end
section
open Set Metric
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "L" => afI (Fin 1)
local notation "H" => abh (Fin 2) (Fin 1) L
local notation "B" => agD (Fin 2) (Fin 1) L
local notation "p" => (4 * (128 : ℝ))
abbrev cp5 := D × Icc (0 : ℝ) p
noncomputable def dKd : C(cp5, H) :=
  ejH.comp
    ⟨fun z => (z.1, (z.2 : ℝ)),
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩
theorem rp9 :
    Function.Surjective dKd := by
  intro z
  have hz : z ∈ ejH '' (univ ×ˢ Icc (0 : ℝ) p) :=
    ab9h.symm.subset (mem_univ z)
  obtain ⟨⟨x, t⟩, ht, he⟩ := hz
  exact ⟨(x, ⟨t, ht.2⟩), he⟩
theorem ab0V :
    Topology.IsQuotientMap dKd := by
  let : T2Space H := ((Homeomorph.refl D).prodCongr
    a4X).isEmbedding.t2Space
  exact dKd.continuous.isClosedMap.isQuotientMap
    dKd.continuous rp9
theorem ab0W (a b : cp5) :
    dKd a = dKd b ↔
      a.1 = b.1 ∧ ((a.2 : ℝ) = b.2 ∨
        ((a.2 : ℝ) = 0 ∧ (b.2 : ℝ) = p) ∨
        ((a.2 : ℝ) = p ∧ (b.2 : ℝ) = 0)) :=
  ab9i a.1 b.1 a.2.property b.2.property
theorem ab0X (a : cp5) :
    dKd a ∈ B ↔ ‖(a.1 : V2)‖ = 1 := by
  change (‖(a.1 : V2)‖ = 1 ∧ True) ↔ ‖(a.1 : V2)‖ = 1
  exact ⟨And.left, fun h => ⟨h, trivial⟩⟩
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY.bh0
local notation "V3" => (Fin 3 → ℝ)
theorem iMT {S : Set V3}
    (hS : bh0 S) :
    ∃ U V : Set V3, IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧
      Disjoint U V ∧ U ∪ V = Sᶜ ∧ frontier U = S ∧ frontier V = S ∧
      Bornology.IsBounded U ∧ ¬ Bornology.IsBounded V ∧
      Qc (closure U) ∧ frontier (closure U) = S ∧
      ∀ x ∈ Sᶜ, connectedComponentIn Sᶜ x = U ∨ connectedComponentIn Sᶜ x = V := by
  let : CompactSpace (sphere (0 : V3) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : V3) 1)
  let : CompactSpace S := hS.parametrization.compactSpace
  have hcompact : Qc S := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨U, V, hU, hV, hUc, hVc, hdis, hunion, a6F, a80, alR⟩ :=
    hS.abq0
  have rdu (y : V3) (hy : y ∈ U) : connectedComponentIn Sᶜ y = U := by
    have aoF : y ∈ Sᶜ := hunion.subset (Or.inl hy)
    rcases alR y aoF with h | h
    · exact h
    · exact False.elim (Set.disjoint_left.mp hdis hy (h.subset (mem_connectedComponentIn aoF)))
  have rdv (y : V3) (hy : y ∈ V) : connectedComponentIn Sᶜ y = V := by
    have aoF : y ∈ Sᶜ := hunion.subset (Or.inr hy)
    rcases alR y aoF with h | h
    · exact False.elim (Set.disjoint_left.mp hdis (h.subset (mem_connectedComponentIn aoF)) hy)
    · exact h
  have rdw : U ≠ V := by
    intro heq
    obtain ⟨y, hy⟩ := hUc.nonempty
    exact Set.disjoint_left.mp hdis hy (heq.subset hy)
  have hdim : 1 < Module.rank ℝ V3 := Module.one_lt_rank_of_one_lt_finrank (by simp)
  obtain ⟨x, hx, m0v, abZ⟩ :=
    hcompact.isBounded.rdx hdim
  rcases alR x hx with hxU | hxV
  · have gn6 : Bornology.IsBounded V := by
      obtain ⟨y, hy⟩ := hVc.nonempty
      have m0w := abZ y (by rw [rdv y hy, hxU]; exact rdw.symm)
      rwa [rdv y hy] at m0w
    have mKt : ¬ Bornology.IsBounded U := by rwa [hxU] at m0v
    have gV8 : V ∪ U = Sᶜ := (union_comm V U).trans hunion
    exact ⟨V, U, hV, hU, hVc, hUc, hdis.symm, gV8, a80, a6F,
      gn6, mKt, gn6.isCompact_closure,
      amA.rdy hV hdis.symm gV8 a80 a6F,
      fun y hy => (alR y hy).symm⟩
  · have rdz : Bornology.IsBounded U := by
      obtain ⟨y, hy⟩ := hUc.nonempty
      have m0w := abZ y (by rw [rdu y hy, hxV]; exact rdw)
      rwa [rdu y hy] at m0w
    have mKu : ¬ Bornology.IsBounded V := by rwa [hxV] at m0v
    exact ⟨U, V, hU, hV, hUc, hVc, hdis, hunion, a6F, a80,
      rdz, mKu, rdz.isCompact_closure,
      amA.rdy hU hdis hunion a6F a80, alR⟩
end PoincareMT.aY.bh0
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => (ℝ × V2)
local notation "W" => (ℝ × (ℝ × ℝ))
local notation "Q" => sphere (0 : V2) 1
local notation "C8" => AddCircle (4 * (2 : ℝ))
local notation "Shell" => Set.prod (Icc (-1 : ℝ) 1)
  (Set.preimage (norm : V2 → ℝ) (Icc (1 : ℝ) 2))
noncomputable def rke : V ≃ᴬ[ℝ] W :=
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).toContinuousAffineEquiv
theorem gch : (av8 (0 : C8) : V2) = ![-1, -1] := by
  have hm : wZ.aen 2 (by norm_num) (0, 0) = (0, 0) := by
    change wZ.aen 2 (by norm_num)
      (((0 : ℝ) : C8), (0 : ℝ)) = (0, 0)
    rw [wZ.bBr (by norm_num : (0 : ℝ) < 2)
      (by norm_num : 4 * |(0 : ℝ)| < 2)
      (by norm_num : (0 : ℝ) ∈ Icc 0 (4 * 2))]
    have hb := wZ.dZo
      (by norm_num : 4 * |(0 : ℝ)| < 2)
      (by norm_num : (0 : ℝ) ∈ Icc 0 2) (0 : Fin 4)
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add] at hb
    rw [hb]
    change (wZ.coordinate 2 0 0, 0) = (0, 0)
    rw [(wZ.bHg
      (by norm_num : 4 * |(0 : ℝ)| < 2)).1]
  rw [rjN]
  change ![-1 + (wZ.aen 2 (by norm_num) (0, 0)).1,
    -1 + (wZ.aen 2 (by norm_num) (0, 0)).2] = ![-1, -1]
  rw [hm]
  norm_num
theorem abKh
    (A : W ≃ₜ W) (hAL : A '' aoP = aoP)
    (E1 : Set W) (hE1 : E1 ⊆ bwZ (A '' bVd))
    (r : C(bwZ (A '' bVd), E1))
    (hfix : ∀ x : bwZ (A '' bVd),
      (x : W) ∈ E1 → (r x : W) = x)
    (gamma : C(Q, E1)) (ell : C(Q, ℝ))
    (hangle : ∀ u : Q,
      (A.symm (gamma u : W)).2 = ‖(A.symm (gamma u : W)).2‖ •
        ((av8 ((ell u : ℝ) : C8) : V2) 0,
          (av8 ((ell u : ℝ) : C8) : V2) 1)) :
    ∃ F : C(closedBall (0 : V2) 1, E1),
      ∀ u : Q, F ⟨u, sphere_subset_closedBall u.property⟩ = gamma u := by
  let a := rke
  let c := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let A' := a.toHomeomorph.trans (A.trans a.symm.toHomeomorph)
  let D : Set V := a ⁻¹' E1
  have rkf (x : V) : a x ∈ gXk ↔ x ∈ Shell := by
    change (x.1 ∈ Icc (-1 : ℝ) 1 ∧ ‖(x.2 0, x.2 1)‖ ∈ Icc (1 : ℝ) 2) ↔ _
    rw [ei4]
    rfl
  have himage : a '' (A' '' Shell) = bwZ (A '' bVd) := by
    rw [rkg A hAL]
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨a x, (rkf x).mpr hx, ?_⟩
      change A (a x) = a (a.symm (A (a x)))
      rw [a.apply_symm_apply]
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨A' (a.symm x), ⟨a.symm x, ?_, rfl⟩, ?_⟩
      · exact (rkf _).mp ((a.apply_symm_apply x).symm ▸ hx)
      · change a (a.symm (A (a (a.symm x)))) = A x
        rw [a.apply_symm_apply, a.apply_symm_apply]
  let e0 : (A' '' Shell) ≃ₜ bwZ (A '' bVd) :=
    (a.toHomeomorph.image (A' '' Shell)).trans (Homeomorph.setCongr himage)
  let e1 : D ≃ₜ E1 := (a.toHomeomorph.image D).trans
    (Homeomorph.setCongr (a.toHomeomorph.image_preimage E1))
  have hD : D ⊆ A' '' Shell := by
    intro x hx
    have hy : a x ∈ a '' (A' '' Shell) := himage.symm ▸ hE1 hx
    exact a.injective.mem_set_image.mp hy
  let r' : C(A' '' Shell, D) :=
    (⟨e1.symm, e1.symm.continuous⟩ : C(E1, D)).comp
      (r.comp ⟨e0, e0.continuous⟩)
  have hr' (x : A' '' Shell) (hx : (x : V) ∈ D) : (r' x : V) = x := by
    apply a.injective
    change a (a.symm (r (e0 x) : W)) = a (x : V)
    rw [a.apply_symm_apply]
    exact hfix (e0 x) hx
  let gamma' : C(Q, D) := (⟨e1.symm, e1.symm.continuous⟩ : C(E1, D)).comp gamma
  let zeta : C(ℝ, Q) :=
    ⟨fun t => av8 ((t : ℝ) : C8),
      av8.continuous.comp (AddCircle.continuous_mk' _)⟩
  have hnorm (w : ℝ × ℝ) : ‖c.symm w‖ = ‖w‖ := by
    have h := ei4 (c.symm w)
    change ‖c (c.symm w)‖ = ‖c.symm w‖ at h
    rw [c.apply_symm_apply] at h
    exact h.symm
  have cJ3 (u : Q) : A'.symm (gamma' u : V) = a.symm (A.symm (gamma u : W)) := by
    change a.symm (A.symm (a (a.symm (gamma u : W)))) = _
    rw [a.apply_symm_apply]
  have aA8 (u : Q) : (A'.symm (gamma' u : V)).2 =
      ‖(A'.symm (gamma' u : V)).2‖ • (zeta (ell u) : V2) := by
    rw [cJ3]
    change c.symm (A.symm (gamma u : W)).2 =
      ‖c.symm (A.symm (gamma u : W)).2‖ • (av8 ((ell u : ℝ) : C8) : V2)
    rw [hnorm]
    have h := congrArg c.symm (hangle u)
    change c.symm (A.symm (gamma u : W)).2 =
      c.symm (‖(A.symm (gamma u : W)).2‖ •
        c (av8 ((ell u : ℝ) : C8) : V2)) at h
    simpa only [map_smul, c.symm_apply_apply] using h
  obtain ⟨F, hF⟩ := abKi
    A' D hD r' hr' gamma' zeta ell aA8
  refine ⟨(⟨e1, e1.continuous⟩ : C(D, E1)).comp F, ?_⟩
  intro u
  change e1 (F ⟨u, sphere_subset_closedBall u.property⟩) = gamma u
  rw [hF]
  exact e1.apply_symm_apply (gamma u)
end PoincareMT.aY.afP
end
section
open Set Metric Geometry aoI
namespace PoincareMT.aY
def m5Q (E : Type*)
    [Qf E] [NormedSpace ℝ E] : Prop :=
  ∀ C : Set E, Qc C → Convex ℝ C → (interior C).Nonempty →
    ∀ J : SimplicialComplex ℝ E, J.faces.Finite → J.space = C →
    ∀ W : aIv E,
      W.bwY → W.cxf →
      (∀ c, W.aDx c = 0) → W.carrier ⊆ interior C →
      (∃ f : W.carrier ≃ₜ frontier (aqr 1), f.f8) →
      bY7 W.carrier C
variable {E : Type*} [Qf E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem abL8
    (hdim : Module.finrank ℝ E = 3)
    (base : m5Q E)
    (e : Qa (Fin 3 → ℝ) E)
    (hsource : closedBall (0 : Fin 3 → ℝ) 1 ⊆ e.source)
    {N : Set (Fin 3 → ℝ)} (hPL : k7 e N)
    (hN : sphere (0 : Fin 3 → ℝ) 1 ⊆ N) :
    ∃ g : closedBall (0 : Fin 3 → ℝ) 1 ≃ₜ
        e '' closedBall (0 : Fin 3 → ℝ) 1,
      g.f8 ∧
      (∀ x : sphere (0 : Fin 3 → ℝ) 1,
        (g ⟨x, sphere_subset_closedBall x.property⟩ : E) = e x) ∧
      ∃ A : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ),
        (∀ x : closedBall (0 : Fin 3 → ℝ) 1, A x = e.symm (g x)) ∧
        fF (e ∘ A) (closedBall (0 : Fin 3 → ℝ) 1) ∧
        (∀ x, 1 ≤ ‖x‖ → A x = x) ∧
        Nonempty (ContinuousMap.HomotopyWith
          (ContinuousMap.id (Fin 3 → ℝ)) ⟨A, A.continuous⟩
          (fun f => IsHomeomorph f ∧ ∀ x, 1 ≤ ‖x‖ → f x = x)) := by
  have hcompact : Qc (e '' closedBall (0 : Fin 3 → ℝ) 1) :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn.mono hsource)
  obtain ⟨J, hJ, hcv, hJC⟩ := hcompact.bYC
  have hC : Qc J.space := J.adC hJ
  have hne : (interior J.space).Nonempty := by
    refine ⟨e 0, hJC ?_⟩
    exact mem_image_of_mem e (mem_closedBall_self zero_le_one)
  let eb := e.homeomorphOfImageSubsetSource
    (sphere_subset_closedBall.trans hsource) rfl
  have heb : eb.f8 := rjk e hsource hPL hN
  let d := eb.symm.trans (Homeomorph.setCongr
    (frontier_closedBall (0 : Fin 3 → ℝ) one_ne_zero).symm)
  have hd : d.f8 := heb.symm.setCongr rfl
    (frontier_closedBall (0 : Fin 3 → ℝ) one_ne_zero).symm
  have aMn := hd.kn6
    (isCompact_closedBall _ _) (convex_closedBall _ _)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
    (by simp : Module.finrank ℝ (Fin 3 → ℝ) = 3) hdim hC hcv hne
    ((image_mono sphere_subset_closedBall).trans hJC) J hJ rfl
    (base J.space hC hcv hne J hJ rfl)
  obtain ⟨g, hg, hgb, A, hA, hfix, hHt⟩ :=
    abIH
    e hsource hPL hN hJC aMn
  refine ⟨g, hg, hgb, A, hA, ?_, hfix, hHt⟩
  obtain ⟨f, hf, hfg⟩ := hg
  apply hf.congr
  intro x hx
  have htarget : (g ⟨x, hx⟩ : E) ∈ e.target := by
    obtain ⟨y, hy, hye⟩ := (g ⟨x, hx⟩).property
    exact hye ▸ e.map_source (hsource hy)
  change f x = e (A x)
  rw [hA ⟨x, hx⟩, e.right_inv htarget]
  exact (hfg ⟨x, hx⟩).symm
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
private theorem j3.abOt
    {X ι : Type*} [Qb X]
    {d : ι → Qa X V3} {R : Set X}
    (hd : j3 d R) (U : TopologicalSpace.Opens X) (hU : Nonempty U) :
    j3 (fun i => (d i).subtypeRestr hU) ((Subtype.val : U → X) ⁻¹' R) := by
  have lV (c e : Qa X V3)
      (hce : c.symm.trans e ∈ jz V3) :
      (c.subtypeRestr hU).symm.trans (e.subtypeRestr hU) ∈ jz V3 := by
    apply (jz V3).mem_of_eqOnSource
      (closedUnderRestriction' hce (c.isOpen_inter_preimage_symm U.isOpen))
    exact OpenPartialHomeomorph.subtypeRestr_symm_trans_subtypeRestr hU c e
  refine ⟨?_, fun i j => lV _ _ (hd.compatible i j),
    hd.closed.preimage continuous_subtype_val, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := hd.cover x
    exact ⟨i, by simpa only [OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hi⟩
  · intro x hx
    have hxR : (x : X) ∈ frontier R := by
      have hopen : IsOpenMap (Subtype.val : U → X) := U.isOpen.isOpenMap_subtype_val
      have heq := hopen.preimage_frontier_eq_frontier_preimage
        (continuous_subtype_val : Qh (Subtype.val : U → X)) R
      exact heq.symm.subset hx
    obtain ⟨ell, v, B, hv, hxB, hzero, hB, kF⟩ := hd.halfspace x hxR
    refine ⟨ell, v, B.subtypeRestr hU, hv, ?_, hzero,
      fun i => lV _ _ (hB i), ?_⟩
    · simpa only [OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hxB
    · intro y hy
      rw [OpenPartialHomeomorph.subtypeRestr_source] at hy
      exact kF y hy
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "V" => ((ι → ℝ) × (κ → ℝ))
local notation "W" => lY ι κ (afI κ)
theorem dJR.abOu
    (I : dJR κ)
    (hdim : Fintype.card ι + Fintype.card κ = 3)
    (h : Qa V V3)
    (hsource : closedBall (0 : ι → ℝ) 1 ×ˢ (univ : Set (κ → ℝ)) ⊆ h.source)
    {N : Set V} (hN : IsOpen N)
    (fq : sphere (0 : ι → ℝ) 1 ×ˢ (univ : Set (κ → ℝ)) ⊆ N)
    (hPL : k7 h (h.source ∩ N)) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧
      ∃ U : TopologicalSpace.Opens W,
        (U : Set W) =
          (ball (0 : ι → ℝ) b ×ˢ {bKt κ}ᶜ) ∪
            ({x : ι → ℝ | a < ‖x‖ ∧ ‖x‖ < b} ×ˢ univ) ∧
        ∃ (hU : Nonempty U)
          (d : V → Qa W V3)
          (charts : Set (Qa U V3))
          (c : Qa U V3),
          aex ι κ (afI κ) d ∧
          j3 (fun e : charts => (e : Qa U V3))
            ((Subtype.val : U → W) ⁻¹' p7 ι κ (afI κ)) ∧
          c ∈ charts ∧ EqOn c (fun z : U => h ((z : W).1, I.map (z : W).2)) c.source ∧
          (∀ x ∈ closedBall (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) 2,
            ∃ z : U, (z : W) = (x.1, QuotientAddGroup.mk x.2) ∧
              z ∈ c.source ∧ c z = h x) ∧
          ∀ (e : charts) i,
            (((d i).subtypeRestr hU).restr
              {z : U | a < ‖(z : W).1‖ ∧ ‖(z : W).1‖ < b}).symm.trans
              (e : Qa U V3) ∈ jz V3 := by
  classical
  let : Fact (0 < 4 * (128 : ℝ)) := ⟨by norm_num⟩
  let : T2Space ((κ → ℝ) ⧸ (afI κ).toAddSubgroup) :=
    (aHc κ).isEmbedding.t2Space
  obtain ⟨a, b, ha, ha1, hb, aPA, sW⟩ := abHX
    I.compact h.open_source hN
    (fun x hx => hsource ⟨hx.1, mem_univ _⟩)
    (fun x hx => fq ⟨hx.1, mem_univ _⟩)
  let A : Set W := ball (0 : ι → ℝ) b ×ˢ {bKt κ}ᶜ
  let B : Set W := {x : ι → ℝ | a < ‖x‖ ∧ ‖x‖ < b} ×ˢ univ
  have hA : IsOpen A := isOpen_ball.prod isClosed_singleton.isOpen_compl
  have hB : IsOpen B :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).prod isOpen_univ
  let U : TopologicalSpace.Opens W := ⟨A ∪ B, hA.union hB⟩
  have hU : Nonempty U := by
    have hz := (I.core 0 (by norm_num)).1
    refine ⟨⟨(0, QuotientAddGroup.mk (0 : κ → ℝ)), Or.inl ⟨?_, hz⟩⟩⟩
    exact mem_ball_zero_iff.mpr (by simpa using zero_lt_one.trans hb)
  let AU : Set U := (Subtype.val : U → W) ⁻¹' A
  let BU : Set U := (Subtype.val : U → W) ⁻¹' B
  have hAU : IsOpen AU := hA.preimage continuous_subtype_val
  have hBU : IsOpen BU := hB.preimage continuous_subtype_val
  have hcover : AU ∪ BU = univ := by
    ext x
    simp only [mem_union, mem_univ, iff_true]
    exact x.property
  obtain ⟨d, hd⟩ := abLZ ι κ
    (afI κ) hdim
  let dU : V → Qa U V3 := fun i => (d i).subtypeRestr hU
  let R : Set U := (Subtype.val : U → W) ⁻¹'
    p7 ι κ (afI κ)
  have hdU : j3 dU R := hd.domain.abOt U hU
  have gcp : frontier R ⊆ BU := by
    intro z hz
    have hopen : IsOpenMap (Subtype.val : U → W) := U.isOpen.isOpenMap_subtype_val
    have heq := hopen.preimage_frontier_eq_frontier_preimage
      (continuous_subtype_val : Qh (Subtype.val : U → W))
      (p7 ι κ (afI κ))
    have hz' : (z : W) ∈ frontier (p7 ι κ (afI κ)) :=
      heq.symm.subset hz
    have eYQ : ‖(z : W).1‖ = 1 := by
      change (z : W) ∈ frontier (closedBall (0 : ι → ℝ) 1 ×ˢ univ) at hz'
      rw [frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero] at hz'
      simpa only [mem_sphere, dist_zero_right] using hz'.1
    exact ⟨⟨by simpa only [eYQ] using ha1, by simpa only [eYQ] using hb⟩, mem_univ _⟩
  let F : W → V3 := fun z => h (z.1, I.map z.2)
  let FU : U → V3 := fun z => F z
  have hmap : IsLocalHomeomorphOn (fun z : W => (z.1, I.map z.2)) A := by
    apply IsLocalHomeomorphOn.mk
    intro z hz
    obtain ⟨e, hze, he⟩ := I.mCD z.2 hz.2
    refine ⟨(Homeomorph.refl (ι → ℝ)).toOpenPartialHomeomorph.prod e,
      ⟨mem_univ _, hze⟩, ?_⟩
    intro y _
    change (y.1, I.map y.2) = (y.1, e y.2)
    exact congrArg (Prod.mk y.1) (congrFun he y.2)
  have hF : IsLocalHomeomorphOn F A :=
    (IsLocalHomeomorphOn.OpenPartialHomeomorph.isLocalHomeomorphOn h).comp hmap
      (fun z hz => aPA ⟨hz.1, I.image_subset ⟨z.2, hz.2, rfl⟩⟩)
  have hFU : IsLocalHomeomorphOn FU AU :=
    hF.comp (U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn.mono
      (subset_univ AU)) (fun _ hx => hx)
  let π : V → W := fun x => (x.1, QuotientAddGroup.mk x.2)
  let g : V → V := fun x => (x.1, I.map (QuotientAddGroup.mk x.2))
  let D : Set V := univ ×ˢ
    (QuotientAddGroup.mk ⁻¹' {bKt κ}ᶜ)
  have hg : k7 g D :=
    (adV (ContinuousAffineMap.id ℝ (ι → ℝ))
      isOpen_univ).prodMap I.abJo
  have hFg := hPL.comp hg
  have akw (i : V) : k7 (FU ∘ (dU i).symm)
      ((dU i).target ∩ (dU i).symm ⁻¹' (AU ∩ BU)) := by
    obtain ⟨L, hL⟩ := hd.cMT i
    have jU (z : V3) (hz : z ∈ (dU i).target) :
        ((dU i).symm z : W) = π (L z) :=
      ((d i).subtypeRestr_symm_apply hU hz).trans
        (hL z ((d i).subtypeRestr_target_subset hU hz))
    have hcomp := hFg.comp
      (adV L.toContinuousAffineMap isOpen_univ)
    have hsub : (dU i).target ∩ (dU i).symm ⁻¹' (AU ∩ BU) ⊆
        univ ∩ L ⁻¹' (D ∩ g ⁻¹' (h.source ∩ N)) := by
      intro z hz
      have hzA : π (L z) ∈ A := by
        rw [← jU z hz.1]
        exact hz.2.1
      have hzB : π (L z) ∈ B := by
        rw [← jU z hz.1]
        exact hz.2.2
      have hzK : I.map (QuotientAddGroup.mk (L z).2) ∈ I.gXh :=
        I.image_subset ⟨QuotientAddGroup.mk (L z).2, hzA.2, rfl⟩
      have hzG : g (L z) ∈ {x : ι → ℝ | a < ‖x‖ ∧ ‖x‖ < b} ×ˢ I.gXh :=
        ⟨hzB.1, hzK⟩
      have hzN := sW hzG
      exact ⟨mem_univ _, ⟨mem_univ _, hzA.2⟩, hzN.2, hzN.1⟩
    have hopen := (dU i).continuousOn_invFun.isOpen_inter_preimage
      (dU i).open_target (hAU.inter hBU)
    apply (hcomp.mono hopen hsub).congr
    intro z hz
    change h ((L z).1, I.map (QuotientAddGroup.mk (L z).2)) =
      h ((((dU i).symm z : U) : W).1, I.map (((dU i).symm z : U) : W).2)
    rw [jU z hz.1]
  obtain ⟨charts, abp, bVI, _, ad6⟩ :=
    abKb dU hdU hAU hBU hcover
      gcp FU hFU akw
  obtain ⟨c0, ju2, hc0F, abOw⟩ := I.abOc h hb aPA
  let c := c0.subtypeRestr hU
  have bmz (z : U) (hz : z ∈ c.source) : (z : W) ∈ c0.source := by
    simpa only [c, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hz
  have hcA : c.source ⊆ AU := fun z hx => ju2 (bmz z hx)
  have hcF : EqOn c FU c.source := by
    intro z hz
    change c0 (z : W) = h ((z : W).1, I.map (z : W).2)
    exact hc0F (bmz z hz)
  refine ⟨a, b, ha, ha1, hb, U, rfl, hU, d, charts, c, hd, abp,
    bVI c hcA hcF, hcF, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxc, hval⟩ := abOw x hx
    let z : U := ⟨π x, Or.inl (ju2 hxc)⟩
    refine ⟨z, rfl, ?_, ?_⟩
    · simpa only [c, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hxc
    · change c0 (π x) = h x
      exact hval
  · intro e i
    have abOx : BU = {z : U | a < ‖(z : W).1‖ ∧ ‖(z : W).1‖ < b} := by
      ext z
      simp only [BU, B, mem_preimage, mem_prod, mem_ofPred_eq, mem_univ, and_true]
    rw [← abOx]
    exact ad6 e i
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
theorem kak
    (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
    (x : azS F T hT) (Q : l5.{u})
    {U : Set Q.carrier}
    (E : ak4 Q (av7 (dHs F T hT) x) U univ)
    (B : b2U F T hT P x → ahm Q)
    (f4W : ∀ i j, i ≠ j → Disjoint (B i).closedBall (B j).closedBall)
    (hUB : U = (⋃ i, (B i).closedBall)ᶜ)
    (c : b2U F T hT P x → e8 → Q.carrier)
    (r δ : b2U F T hT P x → ℝ)
    (hr : ∀ i, 0 < r i) (hδ : ∀ i, 0 < δ i)
    (mz8 : ∀ i (z : aZ) (s : ℝ), |s| < r i →
      (B i).map ((1 + s) • z.val) = c i (z, s))
    (acM : ∀ i (z : aZ) (s : ℝ), 0 < s → s < δ i →
      (E.map (c i (z, s))).val.val = (P i.val).collar (z, s)) :
    let A := av7 (aN6 F T hT P)
      (azT F T hT P x)
    ∃ d : Diffeomorph (𝓡 3) (𝓡 3) Q.carrier A.carrier ∞,
      (∀ y ∈ U, d y = fr7 F T hT P x (E.map y)) ∧
      ∀ i z, z ∈ Metric.closedBall 0 1 →
        d ((B i).map z) = (dW8 F T hT P x i).map z := by
  classical
  let E' : ak4 Q
      (av7 (dHs F T hT) x) (⋃ i, (B i).closedBall)ᶜ univ := {
    map := E.map
    inverse := E.inverse
    aoi := by simpa only [← hUB] using E.aoi
    axZ := by simpa only [← hUB] using E.axZ
    tA := by simpa only [← hUB] using E.tA
    z7 := E.z7
    agA := by simpa only [← hUB] using E.agA
    yF := E.yF }
  let C := dW8 F T hT P x
  let J := z9i F T hT P x Q B E'
  have mz9 (i j : b2U F T hT P x) (hij : i ≠ j) :
      Disjoint (C i).closedBall (C j).closedBall :=
    (z9j F T hT P x i j hij).mono
      (cwb (C i)) (cwb (C j))
  have hmatch (i : b2U F T hT P x) : ∃ a : ℝ, 0 < a ∧
      ∀ (z : aZ) (s : ℝ), 0 < s → s < a →
        J.map ((B i).map ((1 + s) • z.val)) = (C i).map ((1 + s) • z.val) := by
    refine ⟨min (r i) (min (δ i) 1), lt_min (hr i) (lt_min (hδ i) zero_lt_one), ?_⟩
    intro z s hs hsa
    have hsr : s < r i := hsa.trans_le (min_le_left _ _)
    have hsδ : s < δ i := hsa.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hs1 : s < 1 := hsa.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hz := eA5 (z := (z, s)) ⟨mem_univ _, hs, hs1⟩
    let w : auW := ⟨a02 (z, s),
      by
        change a02 (z, s) ∈ Metric.ball 0 2
        simpa only [Metric.mem_ball, dist_zero_right] using hz.2⟩
    have hw : E.map (c i (z, s)) = mAa F T hT P x i w hz.1 := by
      apply Subtype.ext
      apply Subtype.ext
      change (E.map (c i (z, s))).val.val = ((P i.val).aL8 w).val
      exact (acM i z s hs hsδ).trans
        ((congrArg (P i.val).collar
          (gPL (z := (z, s)) ⟨mem_univ _, hs, hs1⟩)).symm.trans
            ((P i.val).gPM (x := w) hz.1).symm)
    change (iKJ F T hT P x).map
      (E.map ((B i).map ((1 + s) • z.val))) = (C i).map ((1 + s) • z.val)
    exact (congrArg (fun y => (iKJ F T hT P x).map (E.map y))
      (mz8 i z s (by simpa only [abs_of_pos hs] using hsr))).trans
        ((congrArg (iKJ F T hT P x).map hw).trans
          (z9k F T hT P x i w hz.1))
  obtain ⟨d, hd, hball⟩ := z9l B C J f4W mz9 hmatch
  exact ⟨d, fun y hy => hd y (hUB ▸ hy), hball⟩
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
noncomputable def qEE (x : ULift.{u} e8) :
    aTR.{u}.carrier :=
  coz (LinearIsometryEquiv.refl ℝ (Qd ℝ (Fin 4))) x.down
theorem mzs :
    IsLocalHomeomorph qEE.{u} :=
  (iKq
    (LinearIsometryEquiv.refl ℝ (Qd ℝ (Fin 4)))).isLocalHomeomorph.comp
      (Homeomorph.ulift : ULift.{u} e8 ≃ₜ e8).isLocalHomeomorph
@[instance_reducible]
noncomputable def qEF :
    ChartedSpace cZ (ULift.{u} e8) :=
  Poincare.Manifold.cj1.chartedSpace
    (H := cZ) mzs
attribute [local instance] qEF
noncomputable def dW1 : l5.{u} := by
  let h := mzs.{u}
  let := Poincare.Manifold.cj1.isManifold h (𝓡 3) ∞
  let : MeasurableSpace (ULift.{u} e8) := borel _
  let : BorelSpace (ULift.{u} e8) := ⟨rfl⟩
  exact {
    carrier := ULift.{u} e8
    topologicalSpace := inferInstance
    measurableSpace := inferInstance
    borelSpace := inferInstance
    chartedSpace := inferInstance
    isManifold := inferInstance
    t2Space := inferInstance
    t3Space := inferInstance
    abd := Homeomorph.ulift.secondCountableTopology }
theorem qEG :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
      (qEE : dW1.{u}.carrier → aTR.carrier) :=
  Poincare.Manifold.cj1.isLocalDiffeomorph
    mzs (𝓡 3) ∞
theorem z7j : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
    (ULift.up : e8 → dW1.{u}.carrier) := by
  intro p
  let h := qEG (ULift.up p)
  have hp := (iKq
    (LinearIsometryEquiv.refl ℝ (Qd ℝ (Fin 4)))).contMDiff p
  have hs := h.localInverse_contMDiffAt.comp p hp
  apply hs.congr_of_eventuallyEq
  filter_upwards [continuous_uliftUp.continuousAt.preimage_mem_nhds
    (h.localInverse.open_target.mem_nhds h.localInverse_mem_target)] with x hx
  exact (h.localInverse_left_inv hx).symm
theorem z7k : ContMDiff (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
    (ULift.down : dW1.{u}.carrier → e8) := by
  intro p
  let h := iKq
    (LinearIsometryEquiv.refl ℝ (Qd ℝ (Fin 4))) p.down
  have hs := h.localInverse_contMDiffAt.comp p
    (qEG.contMDiff p)
  apply hs.congr_of_eventuallyEq
  filter_upwards [continuous_uliftDown.continuousAt.preimage_mem_nhds
    (h.localInverse.open_target.mem_nhds h.localInverse_mem_target)] with x hx
  exact (h.localInverse_left_inv hx).symm
noncomputable def gPB :
    Qg ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      e8 dW1.{u}.carrier ∞ where
  toEquiv := Equiv.ulift.symm
  contMDiff_toFun := z7j
  contMDiff_invFun := z7k
end PoincareMT.M38
end
section
open Set Topology
namespace PoincareMT.M38
def cUK (n : ℤ) : e8 ≃ₜ e8 where
  toFun p := (p.1, p.2 + n)
  invFun p := (p.1, p.2 - n)
  left_inv _p := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv _p := Prod.ext rfl (sub_add_cancel _ _)
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add continuous_const)
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub continuous_const)
noncomputable def bYs (n : ℤ) : e8 ≃ₜ e8 where
  toFun p := (-p.1, (n : ℝ) - p.2)
  invFun p := (-p.1, (n : ℝ) - p.2)
  left_inv _p := Prod.ext (neg_neg _) (sub_sub_cancel _ _)
  right_inv _p := Prod.ext (neg_neg _) (sub_sub_cancel _ _)
  continuous_toFun := (continuous_neg.comp continuous_fst).prodMk
    (continuous_const.sub continuous_snd)
  continuous_invFun := (continuous_neg.comp continuous_fst).prodMk
    (continuous_const.sub continuous_snd)
theorem qFt
    {A : Type*} [Qb A] {V : Set A} {a : A}
    (f : A → A) (hf : Qh f) (hV : MapsTo f V V)
    {x : A} (hx : x ∈ connectedComponentIn V a)
    (hfx : f x ∈ connectedComponentIn V a) :
    f '' connectedComponentIn V a ⊆ connectedComponentIn V a := by
  have hs : f '' connectedComponentIn V a ⊆ V := by
    rintro _ ⟨y, hy, rfl⟩
    exact hV (connectedComponentIn_subset V a hy)
  have hc : IsPreconnected (f '' connectedComponentIn V a) :=
    isPreconnected_connectedComponentIn.image f hf.continuousOn
  exact (hc.subset_connectedComponentIn (mem_image_of_mem f hx) hs).trans_eq
    (connectedComponentIn_eq hfx).symm
theorem z8E
    {C : Set e8} (hC : Qc (closure C)) (hne : C.Nonempty)
    (n : ℤ) (aBd : cUK n '' C ⊆ C) : n = 0 := by
  have hclosure : cUK n '' closure C ⊆ closure C :=
    (image_closure_subset_closure_image (cUK n).continuous).trans
      (closure_mono aBd)
  obtain ⟨a, ha⟩ := hne
  obtain ⟨p, hp, hmax⟩ := hC.exists_isMaxOn ⟨a, subset_closure ha⟩ continuous_snd.continuousOn
  obtain ⟨q, hq, hmin⟩ := hC.exists_isMinOn ⟨a, subset_closure ha⟩ continuous_snd.continuousOn
  have hle := hmax (hclosure (mem_image_of_mem _ hp))
  have hge := hmin (hclosure (mem_image_of_mem _ hq))
  change p.2 + (n : ℝ) ≤ p.2 at hle
  change q.2 ≤ q.2 + (n : ℝ) at hge
  have hn : (n : ℝ) = 0 := by linarith
  exact_mod_cast hn
theorem z8F
    {Q : Type*} (q : e8 → Q)
    (hfibers : ∀ x y, q x = q y ↔
      ∃ n : ℤ, x = cUK n y ∨ x = bYs n y)
    (U : Set Q) (a : e8)
    (hcompact : Qc (closure (connectedComponentIn (q ⁻¹' U) a))) :
    InjOn q (connectedComponentIn (q ⁻¹' U) a) ∨
      ∃ n : ℤ,
        bYs n '' connectedComponentIn (q ⁻¹' U) a =
          connectedComponentIn (q ⁻¹' U) a ∧
        ∀ x ∈ connectedComponentIn (q ⁻¹' U) a,
          ∀ y ∈ connectedComponentIn (q ⁻¹' U) a,
            q x = q y ↔ x = y ∨ x = bYs n y := by
  classical
  let C := connectedComponentIn (q ⁻¹' U) a
  have hτ (n : ℤ) (p : e8) : q (cUK n p) = q p :=
    (hfibers _ _).mpr ⟨n, Or.inl rfl⟩
  have hρ (n : ℤ) (p : e8) : q (bYs n p) = q p :=
    (hfibers _ _).mpr ⟨n, Or.inr rfl⟩
  have adx (n : ℤ) {p : e8} (hp : p ∈ C)
      (hpn : cUK n p ∈ C) : n = 0 := by
    apply z8E hcompact ⟨p, hp⟩ n
    exact qFt _ (cUK n).continuous
      (fun y hy => by change q (cUK n y) ∈ U; rw [hτ]; exact hy) hp hpn
  by_cases hinj : InjOn q C
  · exact Or.inl hinj
  · right
    simp only [InjOn] at hinj
    push Not at hinj
    obtain ⟨x, hx, y, hy, hxy, hne⟩ := hinj
    obtain ⟨n, hn | hn⟩ := (hfibers x y).mp hxy
    · have hn0 : n = 0 := adx n hy (hn ▸ hx)
      have he : x = y := by
        rw [hn0] at hn
        change x = (y.1, y.2 + ((0 : ℤ) : ℝ)) at hn
        simpa only [Int.cast_zero, add_zero] using hn
      exact False.elim (hne he)
    · have aBd : bYs n '' C ⊆ C :=
        qFt _ (bYs n).continuous
          (fun z hz => by change q (bYs n z) ∈ U; rw [hρ]; exact hz) hy (hn ▸ hx)
      have heq : bYs n '' C = C := by
        apply subset_antisymm aBd
        intro z hz
        refine ⟨bYs n z, aBd (mem_image_of_mem _ hz), ?_⟩
        exact (bYs n).apply_symm_apply z
      refine ⟨n, heq, ?_⟩
      intro z hz w hw
      constructor
      · intro hzw
        obtain ⟨m, hm | hm⟩ := (hfibers z w).mp hzw
        · have hm0 : m = 0 := adx m hw (hm ▸ hz)
          apply Or.inl
          rw [hm0] at hm
          change z = (w.1, w.2 + ((0 : ℤ) : ℝ)) at hm
          simpa only [Int.cast_zero, add_zero] using hm
        · have hρz : bYs n z ∈ C := aBd (mem_image_of_mem _ hz)
          have hcomp : bYs n z = cUK (n - m) w := by
            rw [hm]
            apply Prod.ext
            · exact neg_neg w.1
            · change (n : ℝ) - ((m : ℝ) - w.2) = w.2 + ((n - m : ℤ) : ℝ)
              rw [Int.cast_sub]
              ring
          have hnm : n - m = 0 := adx (n - m) hw (hcomp ▸ hρz)
          have hmn : m = n := (sub_eq_zero.mp hnm).symm
          exact Or.inr (hm.trans (congrArg (fun k => bYs k w) hmn))
      · rintro (rfl | rfl)
        · rfl
        · exact hρ n w
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
private instance cDL : Fact (Module.finrank ℝ cZ = 2 + 1) := ⟨by simp⟩
variable (L : cZ ≃L[ℝ] cZ)
theorem aadV (z : aZ) :
    a4P L (-z) = -a4P L z := by
  apply Subtype.ext
  rw [iKH]
  change ‖L (-z.val)‖⁻¹ • L (-z.val) = -(a4P L z).val
  rw [map_neg, norm_neg, smul_neg, iKH]
theorem qIo :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun z : aZ => ‖L z.val‖) := by
  intro z
  exact (contDiffAt_norm ℝ (cDJ L z)).contMDiffAt.comp z
    ((L.contDiff.contMDiff.comp contMDiff_coe_sphere) z)
noncomputable def eBe :
    Qg ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      e8 e8 ∞ where
  toFun p := (a4P L p.1, p.2 / ‖L p.1.val‖)
  invFun p := ((a4P L).symm p.1,
    p.2 * ‖L ((a4P L).symm p.1).val‖)
  left_inv p := by
    apply Prod.ext
    · exact (a4P L).symm_apply_apply p.1
    · change p.2 / ‖L p.1.val‖ *
        ‖L ((a4P L).symm (a4P L p.1)).val‖ = p.2
      rw [Diffeomorph.symm_apply_apply, div_mul_cancel₀ _
        (norm_ne_zero_iff.mpr (cDJ L p.1))]
  right_inv p := by
    apply Prod.ext
    · exact (a4P L).apply_symm_apply p.1
    · change p.2 * ‖L ((a4P L).symm p.1).val‖ /
        ‖L ((a4P L).symm p.1).val‖ = p.2
      exact mul_div_cancel_right₀ _
        (norm_ne_zero_iff.mpr (cDJ L _))
  contMDiff_toFun :=
    ((a4P L).contMDiff.comp contMDiff_fst).prodMk
      (contMDiff_snd.div₀ ((qIo L).comp contMDiff_fst)
        (fun p => norm_ne_zero_iff.mpr (cDJ L p.1)))
  contMDiff_invFun :=
    ((a4P L).symm.contMDiff.comp contMDiff_fst).prodMk
      (contMDiff_snd.mul ((qIo L).comp
        ((a4P L).symm.contMDiff.comp contMDiff_fst)))
theorem aadW (p : e8) :
    eBe L (-p.1, -p.2) =
      (-(eBe L p).1, -(eBe L p).2) := by
  apply Prod.ext
  · exact aadV L p.1
  · change -p.2 / ‖L (-p.1.val)‖ = -(p.2 / ‖L p.1.val‖)
    rw [map_neg, norm_neg, neg_div]
variable (R : Qd ℝ (Fin 4) ≃ₗᵢ[ℝ] Qd ℝ (Fin 4))
noncomputable def dXe (p : e8) : aTR.{u}.carrier :=
  coz R (eBe L p)
theorem qIp (x y : e8) :
    dXe.{u} L R x = dXe L R y ↔
      x = y ∨ x = (-y.1, -y.2) := by
  have hinj : Function.Injective (eBe L) := (eBe L).injective
  change coz R _ = coz R _ ↔ _
  rw [qIq, ← aadW, hinj.eq_iff, hinj.eq_iff]
theorem aadX :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (dXe.{u} L R) := by
  intro p
  exact ((eBe L).isLocalDiffeomorph p).comp
    (𝓡 3) aTR.carrier (iKq R _)
theorem qIr : range (dXe.{u} L R) =
    {ciA R 0}ᶜ := by
  have hsurj : Function.Surjective (eBe L) := (eBe L).surjective
  change range (coz R ∘ eBe L) = _
  rw [range_comp, hsurj.range_eq, image_univ, aadY]
theorem mBb (z : aZ) {t : ℝ} (ht : 0 < t) :
    dXe.{u} L R (z, t) = ciA R (L (t⁻¹ • z.val)) := by
  have hn : 0 < ‖L z.val‖ := norm_pos_iff.mpr (cDJ L z)
  change coz R (a4P L z, t / ‖L z.val‖) = _
  rw [aadZ R _ (div_pos ht hn), iKH,
    map_smul, smul_smul]
  congr 2
  field_simp
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
@[instance_reducible]
noncomputable def aaeA : AddAction (ZMod 2) e8 where
  vadd n p := if n = 0 then p else (-p.1, -p.2)
  zero_vadd p := if_pos rfl
  add_vadd n m p := by
    change (if n + m = 0 then p else (-p.1, -p.2)) =
      if n = 0 then (if m = 0 then p else (-p.1, -p.2))
      else (-((if m = 0 then p else (-p.1, -p.2)).1),
        -((if m = 0 then p else (-p.1, -p.2)).2))
    have htwo : (2 : ZMod 2) = 0 := rfl
    fin_cases n <;> fin_cases m <;> norm_num [htwo]
    intro h
    exact False.elim (h htwo)
attribute [local instance] aaeA
instance afxj : ContinuousConstVAdd (ZMod 2) e8 where
  continuous_const_vadd n := by
    change Continuous (fun p : e8 => if n = 0 then p else (-p.1, -p.2))
    by_cases hn : n = 0
    · simp only [if_pos hn]
      exact continuous_id
    · simpa only [if_neg hn, Function.comp_def] using
        ((continuous_neg.comp continuous_fst).prodMk (continuous_neg.comp continuous_snd) :
          Qh (fun p : e8 => (-p.1, -p.2)))
theorem z7g (p : e8) : (-p.1, -p.2) ≠ p := by
  intro h
  have he : -(p.1.val) = p.1.val := congrArg Subtype.val (congrArg Prod.fst h)
  have hz : p.1.val = 0 := by
    ext i
    have hi := congrArg (fun v : cZ => v i) he
    change -p.1.val i = p.1.val i at hi
    change p.1.val i = 0
    linarith
  exact ne_zero_of_mem_unit_sphere p.1 hz
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
theorem aah4
    {X G : Type*} [Qb X] [Group G] [MulAction G X]
    [ProperlyDiscontinuousSMul G X]
    {K : Set X} (hK : Qc K) (hne : K.Nonempty)
    (g : G) (hsub : (g • ·) '' K ⊆ K) : (g • ·) '' K = K := by
  have hpow (n : ℕ) : (g ^ n • ·) '' K ⊆ K := by
    induction n with
    | zero => simpa only [pow_zero, one_smul, image_id'] using (Subset.rfl : K ⊆ K)
    | succ n ih =>
        rintro _ ⟨x, hx, rfl⟩
        change g ^ (n + 1) • x ∈ K
        rw [pow_succ', mul_smul]
        exact hsub ⟨g ^ n • x, ih (mem_image_of_mem _ hx), rfl⟩
  have fGC : (Submonoid.powers g : Set G).Finite := by
    apply (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G) hK hK).subset
    intro a ha
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff a g).mp ha
    obtain ⟨x, hx⟩ := hne
    exact ⟨g ^ n • x, mem_image_of_mem _ hx, hpow n (mem_image_of_mem _ hx)⟩
  obtain ⟨n, hn, hgn⟩ := (finite_powers.mp fGC).exists_pow_eq_one
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  apply Subset.antisymm hsub
  intro x hx
  refine ⟨g ^ m • x, hpow m (mem_image_of_mem _ hx), ?_⟩
  change g • (g ^ m • x) = x
  rw [← mul_smul, ← pow_succ', hgn, one_smul]
theorem aah5
    {A : l5.{u}}
    (hA : IsPreconnected (univ : Set A.carrier))
    (amp : ¬ Qc (univ : Set A.carrier))
    {G : Type*} [Group G] [MulAction G A.carrier]
    [ContinuousConstSMul G A.carrier] [ProperlyDiscontinuousSMul G A.carrier]
    (B : ahm A)
    (cW : ∀ g : G, g ≠ 1 →
      Disjoint (frontier B.closedBall) ((g • ·) '' frontier B.closedBall)) :
    ∀ g : G, g ≠ 1 → Disjoint B.closedBall ((g • ·) '' B.closedBall) := by
  have hcompact := bGR B 1 (by norm_num)
  have hclosed : IsClosed B.closedBall := hcompact.isClosed
  have hconnected := iKI B
  have fq := f4V B
  have hout : IsPreconnected B.closedBallᶜ := by
    simpa only [Set.sdiff_eq, univ_inter] using qJM hA hclosed
      hconnected.nonempty (c4i B)
      (cwb B) (subset_univ _)
      (qJN B).isPreconnected
  have hstrict (g : G) (hg : g ≠ 1) : ¬ (g • ·) '' B.closedBall ⊆ B.closedBall := by
    intro hsub
    have heq := aah4 hcompact hconnected.nonempty g hsub
    have hf : (g • ·) '' frontier B.closedBall = frontier B.closedBall :=
      ((Homeomorph.smul g).image_frontier B.closedBall).trans (congrArg frontier heq)
    obtain ⟨x, hx⟩ := fq.nonempty
    exact disjoint_left.mp (cW g hg) hx (hf.symm ▸ hx)
  intro g hg
  have hgc := hcompact.image (continuous_const_smul g)
  have hgf : frontier ((g • ·) '' B.closedBall) = (g • ·) '' frontier B.closedBall :=
    ((Homeomorph.smul g).image_frontier B.closedBall).symm
  have afW : IsPreconnected (frontier ((g • ·) '' B.closedBall)) := by
    rw [hgf]
    exact fq.isPreconnected.image _ (continuous_const_smul g).continuousOn
  rcases qEY hclosed hgc.isClosed
    hconnected.isPreconnected hout afW (hgf.symm ▸ cW g hg) with
    hsep | hsub | hsub | hcover
  · exact hsep
  · apply (hstrict g⁻¹ (inv_ne_one.mpr hg) ?_).elim
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hsub hx
    change g • y = x at hxy
    change g⁻¹ • x ∈ B.closedBall
    rw [← hxy, inv_smul_smul]
    exact hy
  · exact (hstrict g hg hsub).elim
  · exact (amp (hcover ▸ hcompact.union hgc)).elim
theorem aah6
    {A Q : l5.{u}}
    (hA : IsPreconnected (univ : Set A.carrier))
    (amp : ¬ Qc (univ : Set A.carrier))
    {G : Type*} [Group G] [MulAction G A.carrier]
    [ContinuousConstSMul G A.carrier] [ProperlyDiscontinuousSMul G A.carrier]
    (q : A.carrier → Q.carrier)
    (hq : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ q)
    (hfibers : ∀ x y, q x = q y → ∃ g : G, y = g • x)
    (B : ahm A)
    (cW : ∀ g : G, g ≠ 1 →
      Disjoint (frontier B.closedBall) ((g • ·) '' frontier B.closedBall)) :
    ∃ D : ahm Q,
      D.closedBall = q '' B.closedBall ∧ D.map 0 = q (B.map 0) ∧
        frontier D.closedBall = q '' frontier B.closedBall :=
  aah3 q hq hfibers B
    (aah5 hA amp B cW)
theorem z7H
    {A Q : l5.{u}}
    (hA : IsPreconnected (univ : Set A.carrier))
    (amp : ¬ Qc (univ : Set A.carrier))
    {G : Type*} [Group G] [MulAction G A.carrier]
    (q : A.carrier → Q.carrier)
    (hq : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ q)
    (hcover : IsQuotientCoveringMap q G)
    (f : aZ → Q.carrier) (hf : Function.Injective f)
    (L : aZ → A.carrier) (hlift : ∀ z, q (L z) = f z)
    (B : ahm A) (hB : frontier B.closedBall = range L) :
    ∃ D : ahm Q,
      D.closedBall = q '' B.closedBall ∧ D.map 0 = q (B.map 0) ∧
        frontier D.closedBall = range f := by
  let := hcover.toContinuousConstSMul
  let := hcover.aah7
  let := hcover.isCancelSMul
  have cW (g : G) (hg : g ≠ 1) :
      Disjoint (frontier B.closedBall) ((g • ·) '' frontier B.closedBall) := by
    rw [hB]
    apply disjoint_left.mpr
    rintro _ ⟨z, rfl⟩ ⟨_, ⟨w, rfl⟩, hw⟩
    change g • L w = L z at hw
    have hwz : w = z := hf ((hlift w).symm.trans
      ((hcover.map_smul g).symm.trans ((congrArg q hw).trans (hlift z))))
    subst w
    exact hg (IsCancelSMul.right_cancel g 1 (L z) (hw.trans (one_smul G (L z)).symm))
  have hfibers (x y : A.carrier) (hxy : q x = q y) : ∃ g : G, y = g • x := by
    obtain ⟨g, hg⟩ := hcover.apply_eq_iff_mem_orbit.mp hxy.symm
    exact ⟨g, hg.symm⟩
  obtain ⟨D, hD, hc, hb⟩ := aah6
    hA amp q hq hfibers B cW
  refine ⟨D, hD, hc, hb.trans ?_⟩
  rw [hB, ← range_comp]
  exact congrArg range (funext hlift)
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
  (i : Fin (F.event T hT).w6)
noncomputable def qK3
    (B : ahm (aN5 F T hT P (insert i S)))
    (U : TopologicalSpace.Opens (aN5 F T hT P (insert i S)).carrier)
    (hBU : B.map '' Metric.ball (0 : cZ) 2 ⊆ U)
    (hW : (U : Set (aN5 F T hT P (insert i S)).carrier) ∩ B.closedBallᶜ ⊆
      bM9 F T hT P S (insert i S) (Set.subset_insert i S)) :
    ak4 (bcU (aN5 F T hT P (insert i S)) U)
      (aN5 F T hT P S) (efE B U hBU).closedBallᶜ
      ((cDS F T hT P S i).map ''
        ((U : Set (aN5 F T hT P (insert i S)).carrier) ∩ B.closedBallᶜ)) :=
  cDF (z8u B U hBU)
    (eA3 (cDS F T hT P S i) _ hW)
theorem qK4
    (B : ahm (aN5 F T hT P (insert i S)))
    (U : TopologicalSpace.Opens (aN5 F T hT P (insert i S)).carrier)
    (hW : (U : Set (aN5 F T hT P (insert i S)).carrier) ∩ B.closedBallᶜ ⊆
      bM9 F T hT P S (insert i S) (Set.subset_insert i S)) :
    IsOpen ((cDS F T hT P S i).map ''
      ((U : Set (aN5 F T hT P (insert i S)).carrier) ∩ B.closedBallᶜ)) := by
  let e := bM7 (cDS F T hT P S i)
    (bM9 F T hT P S (insert i S) (Set.subset_insert i S)).isOpen
    (dfQ F T hT P S (insert i S) (Set.subset_insert i S)).isOpen
  exact e.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (U.isOpen.inter (bGR B 1 (by norm_num)).isClosed.isOpen_compl) hW
variable (hi : i ∉ S)
theorem iLS (positive : Bool) (z : aZ)
    (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    bQF F T hT P S i hi (bpn positive (z, s)) =
      (cDS F T hT P S i).map
        ((aMa F T hT P S i positive).map (a02 (z, s))) := by
  have hz : (z, s) ∈ (Set.univ : Set aZ) ×ˢ Set.Ioo (0 : ℝ) 1 :=
    ⟨Set.mem_univ _, hs⟩
  have hnorm := eA5 hz
  let x : auW := ⟨a02 (z, s), by
    simpa only [auW, TopologicalSpace.Opens.mem_mk, Metric.mem_ball, dist_zero_right]
      using hnorm.2⟩
  have hx : 1 < ‖x.val‖ := hnorm.1
  change bQF F T hT P S i hi (bpn positive (z, s)) =
    (cDS F T hT P S i).map
      ((aMa F T hT P S i positive).map x.val)
  rw [aaj1 F T hT P S i positive x hx, mz5]
  apply congrArg (aNk F T hT P S)
  apply Subtype.ext
  rw [iKF F T hT P S i hi _
    ((dW5 positive (z, s)).mpr (coB hz))]
  change (P i).collar (bpn positive (z, s)) =
    (aL9 F T hT P (insert i S) (⟨i, Set.mem_insert i S⟩, positive) x).val
  rw [eZD F T hT P (insert i S) (⟨i, Set.mem_insert i S⟩, positive) hx]
  change (P i).collar (bpn positive (z, s)) =
    (P i).collar (bpn positive (bud (a02 (z, s))))
  rw [gPL hz]
include hi in
theorem aaja
    (hsep : ConnectedComponents.mk ((aMa F T hT P S i false).map 0) ≠
      ConnectedComponents.mk ((aMa F T hT P S i true).map 0)) :
    bhQ (aN5 F T hT P (insert i S))
      (aN5 F T hT P S) := by
  classical
  let A := aN5 F T hT P (insert i S)
  let B₀ := aMa F T hT P S i false
  let B₁ := aMa F T hT P S i true
  let U := bDL A (B₀.map 0)
  have hU : IsClosed (U : Set A.carrier) := isClosed_connectedComponent
  let V := kai A U hU
  have hB₀ : B₀.map '' Metric.ball (0 : cZ) 2 ⊆ U :=
    iKB B₀
  have hB₁ : B₁.map '' Metric.ball (0 : cZ) 2 ⊆ V :=
    z8w B₀ B₁ hsep
  have hb₀ : B₀.closedBall ⊆ U := (cwb B₀).trans hB₀
  have hb₁ : B₁.closedBall ⊆ V := (cwb B₁).trans hB₁
  let W₀ : Set A.carrier := (U : Set A.carrier) ∩ B₀.closedBallᶜ
  let W₁ : Set A.carrier := (V : Set A.carrier) ∩ B₁.closedBallᶜ
  let W := bM9 F T hT P S (insert i S) (Set.subset_insert i S)
  let K := dfQ F T hT P S (insert i S) (Set.subset_insert i S)
  let E := cDS F T hT P S i
  have hw₀ : W₀ ⊆ W := by
    intro y hy
    rw [eZZ F T hT P S i hi]
    intro hbad
    rcases hbad with hb | hb
    · exact hy.2 hb
    · exact (hb₁ hb) hy.1
  have hw₁ : W₁ ⊆ W := by
    intro y hy
    rw [eZZ F T hT P S i hi]
    intro hbad
    rcases hbad with hb | hb
    · exact hy.1 (hb₀ hb)
    · exact hy.2 hb
  have hw : W₀ ∪ W₁ = (W : Set A.carrier) := by
    apply Set.Subset.antisymm (Set.union_subset hw₀ hw₁)
    intro y hy
    have hnot : y ∉ B₀.closedBall ∪ B₁.closedBall := by
      change y ∈ (bM9 F T hT P S (insert i S) (Set.subset_insert i S) :
        Set (aN5 F T hT P (insert i S)).carrier) at hy
      rw [eZZ F T hT P S i hi] at hy
      exact hy
    by_cases hyU : y ∈ U
    · exact Or.inl ⟨hyU, fun h => hnot (Or.inl h)⟩
    · exact Or.inr ⟨hyU, fun h => hnot (Or.inr h)⟩
  let e₀ := qK3 F T hT P S i B₀ U hB₀ hw₀
  let e₁ := qK3 F T hT P S i B₁ V hB₁ hw₁
  have aMn : E.map '' W₀ ∪ E.map '' W₁ = (K : Set (aN5 F T hT P S).carrier) := by
    rw [← Set.image_union, hw]
    exact E.aoi
  let c := bQF F T hT P S i hi
  have hc : c.source = Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 := iKG F T hT P S i hi
  refine ⟨bcU A U, bcU A V,
    ⟨z8v A U hU (iKA B₀ U hB₀)
      (iKA B₁ V hB₁)⟩, ⟨{
    aP1 := efE B₀ U hB₀
    aYi := efE B₁ V hB₁
    ayh := E.map '' W₀
    aGn := E.map '' W₁
    bC6 := qK4 F T hT P S i B₀ U hw₀
    bAM := qK4 F T hT P S i B₁ V hw₁
    bet := e₀
    bbe := e₁
    b2H := ?_
    bMX := Diffeomorph.refl (𝓡 2) aZ ∞
    collar := c
    bYe := c.symm
    b7j := hc ▸ c.contMDiffOn_toFun
    b7k := ?_
    cC8 := fun _ hz => c.left_inv (hc.symm ▸ hz)
    drP := ?_
    bMk := z8Y F T hT P S i hi
    cKM := ?_
    deS := ?_
    b2I := ?_
    cover := ?_ }⟩⟩
  · apply Set.disjoint_left.mpr
    rintro y ⟨a, ha, rfl⟩ ⟨b, hb, heq⟩
    have hba : b = a := by
      calc
        b = E.inverse (E.map b) := (E.tA (hw₁ hb)).symm
        _ = E.inverse (E.map a) := congrArg E.inverse heq
        _ = a := E.tA (hw₀ ha)
    exact hb.1 (hba.symm ▸ ha.1)
  · rw [mz6]
    exact c.contMDiffOn_invFun
  · intro y hy
    exact c.right_inv ((mz6 F T hT P S i hi).subset hy)
  · intro z s hs
    have hs' : -s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hz : (z, -s) ∈ (Set.univ : Set aZ) ×ˢ Set.Ioo (0 : ℝ) 1 :=
      ⟨Set.mem_univ _, hs'⟩
    have hball : (1 - s) • z.val ∈ Metric.ball (0 : cZ) 2 := by
      simpa only [a02, sub_eq_add_neg, Metric.mem_ball, dist_zero_right]
        using (eA5 hz).2
    change c (z, s) = E.map (((efE B₀ U hB₀).map ((1 - s) • z.val)).val)
    rw [mzX B₀ U hB₀ hball]
    simpa only [dW4, Bool.false_eq_true, ↓reduceIte, neg_neg,
      a02, sub_eq_add_neg]
      using iLS F T hT P S i hi false z (-s) hs'
  · intro z s hs
    have hz : (z, s) ∈ (Set.univ : Set aZ) ×ˢ Set.Ioo (0 : ℝ) 1 :=
      ⟨Set.mem_univ _, hs⟩
    have hball : (1 + s) • z.val ∈ Metric.ball (0 : cZ) 2 := by
      simpa only [a02, Metric.mem_ball, dist_zero_right] using (eA5 hz).2
    change c (z, s) = E.map (((efE B₁ V hB₁).map ((1 + s) • z.val)).val)
    rw [mzX B₁ V hB₁ hball]
    simpa only [dW4, ↓reduceIte, a02]
      using iLS F T hT P S i hi true z s hs
  · rw [aMn]
    change Disjoint (bQF F T hT P S i hi '' (Set.univ ×ˢ ({0} : Set ℝ)))
      (dfQ F T hT P S (insert i S) (Set.subset_insert i S) :
        Set (aN5 F T hT P S).carrier)
    rw [gQu F T hT P S i hi]
    exact disjoint_compl_right
  · rw [aMn]
    change (dfQ F T hT P S (insert i S) (Set.subset_insert i S) :
        Set (aN5 F T hT P S).carrier) ∪
      (bQF F T hT P S i hi '' (Set.univ ×ˢ ({0} : Set ℝ))) = Set.univ
    rw [gQu F T hT P S i hi]
    exact Set.compl_union_self _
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
  (i : Fin (F.event T hT).w6)
theorem qJE :
    Disjoint ((aMa F T hT P S i false).map '' Metric.ball 0 2)
      ((aMa F T hT P S i true).map '' Metric.ball 0 2) := by
  have hsub (positive : Bool) :
      (aMa F T hT P S i positive).map '' Metric.ball 0 2 ⊆
        Set.range (a5Z F T hT P (insert i S)
          (.inr (⟨i, Set.mem_insert i S⟩, positive))) := by
    rintro y ⟨x, hx, rfl⟩
    let z : auW := ⟨x, hx⟩
    exact ⟨z, (iKR F T hT P (insert i S)
      (⟨i, Set.mem_insert i S⟩, positive) z).symm⟩
  exact (f41 F T hT P (insert i S)
    (⟨i, Set.mem_insert i S⟩, false) (⟨i, Set.mem_insert i S⟩, true)
    (by simp)).mono (hsub false) (hsub true)
theorem aagF
    (aap : ConnectedComponents.mk ((aMa F T hT P S i false).map 0) =
      ConnectedComponents.mk ((aMa F T hT P S i true).map 0)) :
    ∃ C : ahm (aN5 F T hT P (insert i S)),
      (aMa F T hT P S i false).map '' Metric.closedBall 0 (5 / 4) ∪
        (aMa F T hT P S i true).map '' Metric.closedBall 0 (5 / 4) ⊆
          C.map '' Metric.ball 0 1 :=
  aaff
    (aMa F T hT P S i false) (aMa F T hT P S i true)
    (qJE F T hT P S i)
    (ConnectedComponents.coe_eq_coe'.mp aap.symm)
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
private theorem aajN {a s : ℝ} (ha : 0 < a) (ha8 : a ≤ 1 / 8)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    1 < (3 / 2) * ((1 + a * s / 2) / (1 + a * s)) ∧
      (3 / 2) * ((1 + a * s / 2) / (1 + a * s)) < 3 / 2 := by
  have hv : 0 < a * s := mul_pos ha hs.1
  have hv8 : a * s < 1 / 8 := by
    have h := mul_lt_mul_of_pos_left hs.2 ha
    linarith
  have hden : 0 < 1 + a * s := by linarith
  have hlo : (2 / 3 : ℝ) < (1 + a * s / 2) / (1 + a * s) :=
    (lt_div_iff₀ hden).mpr (by nlinarith)
  have hhi : (1 + a * s / 2) / (1 + a * s) < 1 :=
    (div_lt_one hden).mpr (by linarith)
  constructor <;> nlinarith
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
  (S : Set (Fin (F.event T hT).w6))
  (i : Fin (F.event T hT).w6) (hi : i ∉ S)
local notation "A" => aN5 F T hT P (insert i S)
local notation "X" => aN5 F T hT P S
local notation "B₀" => aMa F T hT P S i false
local notation "B₁" => aMa F T hT P S i true
local notation "E" => cDS F T hT P S i
local notation "U" => bM9 F T hT P S (insert i S) (Set.subset_insert i S)
local notation "V" => dfQ F T hT P S (insert i S) (Set.subset_insert i S)
variable (C : ahm (aN5 F T hT P (insert i S)))
  {a : ℝ} (ha : 0 < a) (ha8 : a ≤ 1 / 8)
  (hB₀ : (aMa F T hT P S i false).map '' Metric.closedBall 0 (5 / 4) ⊆
    C.map '' Metric.ball 0 1)
  (hB₁ : (aMa F T hT P S i true).map '' Metric.closedBall 0 (5 / 4) ⊆
    C.map '' Metric.ball 0 1)
include hi hB₀ hB₁ in
theorem aajO {z : e8}
    (hz : z ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) :
    cLo C ha ha8 z ∈ U := by
  change cLo C ha ha8 z ∈ (U : Set (A).carrier)
  rw [eZZ F T hT P S i hi]
  intro hbad
  have kO := Set.disjoint_left.mp (aabl C ha ha8)
    (Set.mem_image_of_mem (cLo C ha ha8) hz)
  rcases hbad with hbad | hbad
  · exact kO (hB₀ ((Set.image_mono
      (Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 5 / 4))) hbad))
  · exact kO (hB₁ ((Set.image_mono
      (Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 5 / 4))) hbad))
noncomputable def gQq :
    PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e8 (X).carrier ∞ :=
  (cLo C ha ha8).trans
    (bM7 E (U).isOpen (V).isOpen)
theorem qKS (z : e8) :
    gQq F T hT P S i C ha ha8 z =
      (E).map (cLo C ha ha8 z) := rfl
include hi hB₀ hB₁ in
theorem aagJ :
    (gQq F T hT P S i C ha ha8).source =
      Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 := by
  change (cLo C ha ha8).source ∩
    (cLo C ha ha8) ⁻¹' (U : Set (A).carrier) = _
  rw [aabh]
  apply Set.inter_eq_left.mpr
  intro z hz
  exact aajO F T hT P S i hi C ha ha8 hB₀ hB₁ hz
theorem aagK :
    gQq F T hT P S i C ha ha8 '' (Set.univ ×ˢ ({0} : Set ℝ)) =
      (E).map '' (C.map '' Metric.sphere 0 (3 / 2)) := by
  change ((E).map ∘ cLo C ha ha8) ''
    (Set.univ ×ˢ ({0} : Set ℝ)) = _
  rw [Set.image_comp, kaB C ha ha8]
theorem aagL (z : aZ) {s : ℝ}
    (hs : s ∈ Set.Ioo (-1 : ℝ) 0) :
    gQq F T hT P S i C ha ha8 (z, s) =
      (E).map ((eZK C ha ha8).map ((1 - s) • z.val)) := by
  rw [qKS, aabi C ha ha8 z hs]
variable (p : aqG.{u}.carrier)
local notation "WS" => efN C p ha ha8 B₀ B₁ hB₀ hB₁
theorem aagN (z : aZ) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (cDK p ha ha8).map
      ((1 + s) • ((dHu p).symm z).val) ∈ WS := by
  let w := (dHu p).symm z
  have hball : (1 + s) • w.val ∈ Metric.ball (0 : cZ) 2 := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith [hs.1] : 0 < 1 + s), show ‖w.val‖ = 1 by simp, mul_one]
    linarith [hs.2]
  refine ⟨?_, kbi C p ha ha8 B₀ B₁ hB₀ hB₁
    ⟨(1 + s) • w.val, hball, rfl⟩⟩
  rw [qGT p ha ha8 z hs]
  let r : ℝ := (3 / 2) * ((1 + a * s / 2) / (1 + a * s))
  have hr : 1 < r ∧ r < 3 / 2 := aajN ha ha8 hs
  refine ⟨r • z.val, ?_, rfl⟩
  simpa only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (zero_lt_one.trans hr.1), show ‖z.val‖ = 1 by simp, mul_one] using hr.2
theorem aagO (z : aZ) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (E).map ((coI C p).inverse
      ((cDK p ha ha8).map
        ((1 + s) • ((dHu p).symm z).val))) =
          gQq F T hT P S i C ha ha8 (z, s) := by
  rw [qKS]
  apply congrArg (E).map
  have hz : (z, s) ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 :=
    ⟨Set.mem_univ _, by linarith [hs.1], hs.2⟩
  have cHM : cLo C ha ha8 (z, s) ∈ C.map '' Metric.ball 0 2 := by
    change cLn C a (z, s) ∈ C.map '' Metric.ball 0 2
    exact ⟨_, iK1 ha ha8 hz, rfl⟩
  have aae := cUV C cHM
  have hmatch := aabk C ha ha8 p z hs
  change C.map ((bBj p).inverse
    ((cDK p ha ha8).map
      ((1 + s) • ((dHu p).symm z).val))) =
        cLo C ha ha8 (z, s)
  rw [← hmatch, (bBj p).tA aae, C.z7 cHM]
end PoincareMT.M38
end
