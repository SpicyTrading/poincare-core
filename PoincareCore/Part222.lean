/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import PoincareCore.Part216
import PoincareCore.Part217
import PoincareCore.Part218
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => EuclideanSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => IsLocalDiffeomorph
local notation:max "Qe" => DihedralGroup
local notation:max "Qf" => IsCompact
local notation:max "Qg" => NormedSpace
local notation:max "Qh" => Continuous
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.Nested
private abbrev E3 := Qb Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private theorem mue
    {h : S2 → Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h)
    {U : Set S2} (hU : IsOpen U) (hne : U.Nonempty) {c : Real}
    (hbelow : ∀ p ∈ U, h p<c) (cW : ∀ p ∈ frontier U, h p=c) :
    ∃ p ∈ U, mfderiv (𝓡 2) 𝓘(Real, Real) h p=0 := by
  obtain ⟨q, hq⟩ := hne
  obtain ⟨p, hp, hmin⟩ := isClosed_closure.isCompact.exists_isMinOn
    ⟨q, subset_closure hq⟩ hh.continuous.continuousOn
  have hlt : h p<c := (hmin (subset_closure hq)).trans_lt (hbelow q hq)
  have hpU : p ∈ U := by
    by_contra hout
    have hpf : p ∈ frontier U := by
      rw [hU.frontier_eq]
      exact ⟨hp, hout⟩
    exact (ne_of_lt hlt) (cW p hpf)
  refine ⟨p, hpU, Poincare.Geometry.Manifold.b8N hh ?_⟩
  exact hmin.isLocalMin (Filter.mem_of_superset (hU.mem_nhds hpU) subset_closure)
theorem zKD (i : Fin 3) :
    ∃ p ∈ fq2 i, mfderiv (𝓡 2) 𝓘(Real, Real) height p=0 := by
  have o9 : dr2 ⊆ height ⁻¹' {(1 : Real)} := by
    rw [ezD]
    exact subset_union_left
  have hinner : dr3 ⊆ height ⁻¹' {(1 : Real)} := by
    rw [ezD]
    exact subset_union_right
  fin_cases i
  · exact mue bYb mq0
      qqE (fun p hp => hp.1) (fun p hp => o9 (qqF hp))
  · exact mue bYb mq1
      qqG (fun p hp => hp.1) (fun p hp => hinner (qqH hp))
  · obtain ⟨p, hp, hc⟩ := mue bYb.neg mq2
      qqI (c := -(13/10))
      (fun p hp => neg_lt_neg (show 13/10 < height p from hp))
      (fun p hp => congrArg Neg.neg (show height p=13/10 from qqJ hp))
    refine ⟨p, hp, ?_⟩
    change mfderiv (𝓡 2) 𝓘(Real, Real) (-height) p=0 at hc
    simpa only [mfderiv_neg, neg_eq_zero] using hc
end Poincare.Manifold.kG.Saddle.Nested
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E3 := Qb Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
inductive amr (v : E3) : (S2 -> E3) -> (S2 -> E3) -> Type
  | refl (f : S2 -> E3) : amr v f f
  | minus {f g : S2 -> E3} {c R : Real}
      (S : aAp f v c R) (next : amr v S.ayM g) :
      amr v f g
  | plus {f g : S2 -> E3} {c R : Real}
      (S : aAp f v c R) (next : amr v S.ay8 g) :
      amr v f g
namespace amr
variable {v : E3}
def core : {f g : S2 -> E3} -> amr v f g -> Set S2
  | _, _, .refl _ => univ
  | _, _, .minus S next => next.core ∩ (S.ap9 '' closedBall 0 1)
  | _, _, .plus S next => next.core ∩ (S.apw '' closedBall 0 1)
def dGV : {f g : S2 -> E3} -> amr v f g -> Set Real
  | _, _, .refl _ => ∅
  | _, _, .minus (c := c) S next => insert (c - S.a) next.dGV
  | _, _, .plus (c := c) S next => insert (c + S.a) next.dGV
def aIS (B : Set Real) : {f g : S2 -> E3} -> amr v f g -> Prop
  | _, _, .refl _ => True
  | _, _, .minus (c := c) (R := R) _ next =>
      (∀ k ∈ B, R < |k - c|) ∧ next.aIS B
  | _, _, .plus (c := c) (R := R) _ next =>
      (∀ k ∈ B, R < |k - c|) ∧ next.aIS B
variable {f g : S2 -> E3} (P : amr v f g)
theorem dfq : IsClosed P.core := by
  induction P with
  | refl => exact isClosed_univ
  | minus S next ih =>
    exact ih.inter ((isCompact_closedBall 0 1).image_of_continuousOn
      (S.ap9.continuousOn.mono S.cDi)).isClosed
  | plus S next ih =>
    exact ih.inter ((isCompact_closedBall 0 1).image_of_continuousOn
      (S.apw.continuousOn.mono S.cDj)).isClosed
theorem eZg : EqOn (fun p => inner Real v (g p))
    (fun p => inner Real v (f p)) P.core := by
  induction P with
  | refl => exact fun _ _ => rfl
  | minus S next ih =>
    intro p hp
    exact (ih hp.1).trans ((congrArg (inner Real v) (S.cKX p hp.2)).trans
      (S.ccF _))
  | plus S next ih =>
    intro p hp
    exact (ih hp.1).trans ((congrArg (inner Real v) (S.cKY p hp.2)).trans
      (S.ccF _))
theorem gO3 : ∀ p ∈ P.core,
    mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (g q)) p =
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (f q)) p := by
  induction P with
  | refl => exact fun _ _ => rfl
  | minus S next ih =>
    intro p hp
    rw [ih p hp.1]
    exact qyK
      ((innerSL Real v).contMDiff.comp S.fqX.contMDiff)
      ((innerSL Real v).contMDiff.comp S.f3q.contMDiff)
      S.ap9 S.cDi S.gN9 S.gOb
      (fun x hx => (congrArg (inner Real v) (S.cKX x hx)).trans
        (S.ccF _)) p hp.2
  | plus S next ih =>
    intro p hp
    rw [ih p hp.1]
    exact qyK
      ((innerSL Real v).contMDiff.comp S.fqY.contMDiff)
      ((innerSL Real v).contMDiff.comp S.f3q.contMDiff)
      S.apw S.cDj S.gOa S.gOc
      (fun x hx => (congrArg (inner Real v) (S.cKY x hx)).trans
        (S.ccF _)) p hp.2
theorem zVJ : ∀ p ∈ frontier P.core,
    inner Real v (g p) ∈ P.dGV := by
  induction P with
  | refl => simp [core]
  | minus S next ih =>
    intro p hp
    have hpC : p ∈ next.core ∩ S.ap9 '' closedBall 0 1 :=
      (dfq (.minus S next)).frontier_subset hp
    rcases frontier_inter_subset _ _ hp with hnext | hret
    · exact mem_insert_of_mem _ (ih p hnext.1)
    · have fq := hret.2
      rw [← S.ap9.bF5 S.cDi rfl,
        S.eYC] at fq
      obtain ⟨q, hq⟩ := fq
      have ht : -S.a ∈ Ioo (-S.ε) S.ε := by
        constructor <;> linarith [S.a_pos, S.ε_pos, S.bgd]
      have hh := next.eZg hpC.1
      dsimp only at hh
      rw [hh, S.cKX p hpC.2, S.ccF, ← hq,
        S.eZe q (-S.a) ht]
      simp [dGV, sub_eq_add_neg]
  | plus S next ih =>
    intro p hp
    have hpC : p ∈ next.core ∩ S.apw '' closedBall 0 1 :=
      (dfq (.plus S next)).frontier_subset hp
    rcases frontier_inter_subset _ _ hp with hnext | hret
    · exact mem_insert_of_mem _ (ih p hnext.1)
    · have fq := hret.2
      rw [← S.apw.bF5 S.cDj rfl,
        S.eYD] at fq
      obtain ⟨q, hq⟩ := fq
      have ht : S.a ∈ Ioo (-S.ε) S.ε := by
        constructor <;> linarith [S.a_pos, S.ε_pos, S.bgd]
      have hh := next.eZg hpC.1
      dsimp only at hh
      rw [hh, S.cKY p hpC.2, S.ccF, ← hq,
        S.eZe q S.a ht]
      exact mem_insert _ _
theorem zVI {B : Set Real} (hP : P.aIS B) :
    Disjoint P.dGV B := by
  induction P with
  | refl => simp [dGV]
  | minus S next ih =>
    apply Set.disjoint_left.mpr
    intro k hk hkB
    rcases hk with heq | hk
    · have acH := hP.1 k hkB
      rw [heq, sub_sub_cancel_left, abs_neg, abs_of_pos S.a_pos] at acH
      linarith [S.eeV, S.a_pos]
    · exact Set.disjoint_left.mp (ih hP.2) hk hkB
  | plus S next ih =>
    apply Set.disjoint_left.mpr
    intro k hk hkB
    rcases hk with heq | hk
    · have acH := hP.1 k hkB
      rw [heq, add_sub_cancel_left, abs_of_pos S.a_pos] at acH
      linarith [S.eeV, S.a_pos]
    · exact Set.disjoint_left.mp (ih hP.2) hk hkB
end amr
namespace beu
end beu
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Metric Function Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.aAp
private abbrev E2 := Qb Real (Fin 2)
private abbrev E3 := Qb Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 -> E3} {v : E3} {c R : Real} (S : aAp f v c R)
private theorem j8I
    (g : S2 -> E3) (e : Qa E2 S2)
    (hes : closedBall 0 1 ⊆ e.source)
    (heq : ∀ q ∈ e '' closedBall 0 1, g q = S.D (f q))
    {p : S2} (hp : p ∈ e '' ball 0 1) (acH : R < |inner Real v (f p) - c|) :
    g =ᶠ[𝓝 p] f := by
  have hopen := e.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans hes)
  have hcont : Qh (fun q => |inner Real v (f q) - c|) :=
    (((innerSL Real v).continuous.comp S.f3q.contMDiff.continuous).sub
      continuous_const).abs
  filter_upwards [hopen.mem_nhds hp, (isOpen_lt continuous_const hcont).mem_nhds acH]
    with q hq mwX
  rw [heq q (image_mono ball_subset_closedBall hq)]
  apply S.j6C
  intro hK
  exact (not_le_of_gt mwX) (S.support_subset hK)
theorem zVe {p : S2} (acH : R < |inner Real v (f p) - c|) :
    (p ∈ S.ap9 '' ball 0 1 ∧ S.ayM =ᶠ[𝓝 p] f) ∨
      (p ∈ S.apw '' ball 0 1 ∧ S.ay8 =ᶠ[𝓝 p] f) := by
  have hnot : p ∉ S.T '' (univ ×ˢ Icc (-S.a) S.a) := by
    rintro ⟨⟨q, t⟩, ⟨_, ht⟩, hqp⟩
    have htε : t ∈ Ioo (-S.ε) S.ε := by
      constructor <;> linarith [S.bgd, S.ε_pos, ht.1, ht.2]
    have ju := S.eZe q t htε
    rw [hqp] at ju
    have a0p : |t| ≤ S.a := abs_le.mpr ht
    rw [ju, add_sub_cancel_left] at acH
    linarith [S.eeV, S.a_pos]
  rw [S.f3r, mem_compl_iff, not_not] at hnot
  rcases hnot with hM | hP
  · exact Or.inl ⟨hM, S.j8I S.ayM S.ap9 S.cDi
      S.cKX hM acH⟩
  · exact Or.inr ⟨hP, S.j8I S.ay8 S.apw S.cDj
      S.cKY hP acH⟩
theorem zVf {p : S2}
    (acH : R < |inner Real v (S.ayM p) - c|) : S.ayM =ᶠ[𝓝 p] f := by
  have hp : p ∈ S.ap9 '' ball 0 1 := by
    by_contra hnot
    have hd : p ∈ S.aWH '' closedBall 0 1 := by rw [S.ez0]; exact hnot
    obtain ⟨x, hx, rfl⟩ := hd
    rw [S.dsd x hx] at acH
    exact (not_lt_of_ge acH.le) (S.qzQ x)
  have heq := S.cKX p (image_mono ball_subset_closedBall hp)
  have ju : inner Real v (S.ayM p) = inner Real v (f p) := by
    rw [heq, S.ccF]
  exact S.j8I S.ayM S.ap9 S.cDi
    S.cKX hp (ju ▸ acH)
theorem zVg {p : S2}
    (acH : R < |inner Real v (S.ay8 p) - c|) : S.ay8 =ᶠ[𝓝 p] f := by
  have hp : p ∈ S.apw '' ball 0 1 := by
    by_contra hnot
    have hd : p ∈ S.aWI '' closedBall 0 1 := by rw [S.ez1]; exact hnot
    obtain ⟨x, hx, rfl⟩ := hd
    rw [S.dsf x hx] at acH
    exact (not_lt_of_ge acH.le) (S.qzR x)
  have heq := S.cKY p (image_mono ball_subset_closedBall hp)
  have ju : inner Real v (S.ay8 p) = inner Real v (f p) := by
    rw [heq, S.ccF]
  exact S.j8I S.ay8 S.apw S.cDj
    S.cKY hp (ju ▸ acH)
end Poincare.Manifold.kG.aAp
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Geometry
open scoped Topology
namespace PoincareMT.aY.acr
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
local notation "torus" => aHc (Fin 2)
noncomputable def dhV (theta : ℝ) : C(X, X) where
  toFun x := (x.1, (torus).symm ![torus x.2 0, (theta : C)])
  continuous_toFun := by
    apply continuous_fst.prodMk
    apply (torus).symm.continuous.comp
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun x : X => torus x.2 0)
      exact (continuous_apply 0).comp ((torus).continuous.comp continuous_snd)
    · exact continuous_const
noncomputable def dJ7 (theta : ℝ) : C(H, H) where
  toFun x := (x.1, (torus).symm ![torus x.2 0, (theta : C)])
  continuous_toFun := by
    apply continuous_fst.prodMk
    apply (torus).symm.continuous.comp
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun x : H => torus x.2 0)
      exact (continuous_apply 0).comp ((torus).continuous.comp continuous_snd)
    · exact continuous_const
theorem roS (theta : ℝ) (x : X) :
    torus (dhV theta x).2 = ![torus x.2 0, (theta : C)] :=
  (torus).apply_symm_apply _
theorem roR (theta : ℝ) (x : H) :
    aKy (dJ7 theta x) =
      ((aKy x).1, (theta : C)) := by
  change ((x.1, torus ((torus).symm ![torus x.2 0, (theta : C)]) 0),
    torus ((torus).symm ![torus x.2 0, (theta : C)]) 1) = _
  rw [(torus).apply_symm_apply]
  rfl
theorem abXM (theta : ℝ) (x : V1) (v : V2) :
    dhV theta (x, QuotientAddGroup.mk v) =
      (x, QuotientAddGroup.mk ![v 0, theta]) := by
  apply Prod.ext
  · rfl
  apply (torus).injective
  rw [roS]
  funext j
  fin_cases j <;> rfl
theorem roT
    {E β : Type*} [Qc E] [Qg ℝ E] [FiniteDimensional ℝ E]
    {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    (theta : ℝ) {Y : E → X} {S : Set E}
    (hY : e5 d Y S) :
    e5 d (dhV theta ∘ Y) S := by
  classical
  let V := (Fin 1 ⊕ Fin 2) → ℝ
  let pi := aU8 (Fin 1) (Fin 2) L
  let m : V →L[ℝ] V := ContinuousLinearMap.pi fun j =>
    if j = Sum.inr (1 : Fin 2) then 0 else ContinuousLinearMap.proj j
  let b : V := fun j => if j = Sum.inr (1 : Fin 2) then theta else 0
  let a : V →ᴬ[ℝ] V := m.toContinuousAffineMap + ContinuousAffineMap.const ℝ V b
  have eLm (v : V) : dhV theta (pi v) = pi (a v) := by
    change dhV theta
      ((fun i => v (Sum.inl i)), QuotientAddGroup.mk (fun j => v (Sum.inr j))) = _
    rw [abXM]
    apply Prod.ext
    · funext i
      change v (Sum.inl i) = (a v) (Sum.inl i)
      simp [a, b, m, V]
    · apply congrArg QuotientAddGroup.mk
      funext j
      fin_cases j <;> simp [a, b, m, V]
  refine ⟨(dhV theta).continuous.comp_continuousOn hY.continuousOn, ?_⟩
  intro x
  obtain ⟨i, J, U, hJ, hJS, hU, hxU, hUJ, hYi, aae⟩ := hY.coordinates x
  obtain ⟨a0, ha0⟩ := hd.cMT i
  let split := (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin 1) (Fin 2)
    (fun _ => ℝ)).toContinuousAffineEquiv
  let lift := a0.trans split.symm
  have hlift (z : V3) (hz : z ∈ (d i).target) : pi (lift z) = (d i).symm z := by
    rw [ha0 z hz]
    rfl
  let v : E → V := lift ∘ (d i) ∘ Y
  have hv : fF v J.space := by
    simpa only [v, Function.comp_def, ContinuousAffineEquiv.coe_toContinuousAffineMap] using
      aae.postcomp lift.toContinuousAffineMap
  have aAx (y : E) (hy : y ∈ J.space) : pi (v y) = Y y := by
    change pi (lift (d i (Y y))) = Y y
    rw [hlift _ ((d i).map_source (hYi hy)), (d i).left_inv (hYi hy)]
  have hlocal : e5 d (dhV theta ∘ Y) J.space := by
    apply (hd.cxg (hv.postcomp a)).congr
    intro y hy
    change pi (a (v y)) = dhV theta (Y y)
    rw [← eLm, aAx y hy]
  have hxJ : (x : E) ∈ J.space := hUJ ⟨x, hxU, rfl⟩
  obtain ⟨j, N, W, hN, hNJ, hW, hxW, hWN, htarget, oA⟩ :=
    hlocal.coordinates ⟨x, hxJ⟩
  obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp hW
  have xQ : (x : E) ∈ O := by
    change (⟨x, hxJ⟩ : J.space) ∈ Subtype.val ⁻¹' O
    rw [hOW]
    exact hxW
  refine ⟨j, N, U ∩ (Subtype.val : S → E) ⁻¹' O,
    hN, hNJ.trans hJS, hU.inter (hO.preimage continuous_subtype_val),
    ⟨hxU, xQ⟩, ?_, htarget, oA⟩
  rintro y ⟨z, hz, rfl⟩
  have hzJ : (z : E) ∈ J.space := hUJ ⟨z, hz.1, rfl⟩
  have hzW : (⟨z, hzJ⟩ : J.space) ∈ W := by
    rw [← hOW]
    exact hz.2
  exact hWN ⟨⟨z, hzJ⟩, hzW, rfl⟩
theorem abXN {a b : ℝ} (hab : (a : C) = (b : C)) :
    dhV a = dhV b := by
  apply ContinuousMap.ext
  intro x
  change (x.1, (torus).symm ![torus x.2 0, (a : C)]) =
    (x.1, (torus).symm ![torus x.2 0, (b : C)])
  rw [hab]
theorem abXO (theta : ℝ) (x : X) :
    torus (dhV theta x).2 1 = (theta : C) := by
  rw [roS]
  rfl
private theorem fyb
    {E β : Type*} [Qc E] [Qg ℝ E] [FiniteDimensional ℝ E]
    {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f₀ f₁ f₂ g : E → X}
    (h₀ : e5 d f₀ K.space) (h₁ : e5 d f₁ K.space)
    (h₂ : ContinuousOn f₂ K.space) (hg : ContinuousOn g K.space)
    (ao3 : ∀ y ∈ K.space, g y = f₀ y ∨ g y = f₁ y ∨ g y = f₂ y)
    (x : K.space) (hx : g x ≠ f₂ x) :
    ∃ (i : β) (J : SimplicialComplex ℝ E) (W : Set K.space),
      J.faces.Finite ∧ J.space ⊆ K.space ∧ IsOpen W ∧ x ∈ W ∧
      Subtype.val '' W ⊆ J.space ∧ MapsTo g J.space (d i).source ∧
      fF ((d i) ∘ g) J.space := by
  let : T2Space X := ((Homeomorph.refl V1).prodCongr (torus)).isEmbedding.t2Space
  let U : Set K.space := {z | g z ≠ f₂ z}
  have hU : IsOpen U := (isClosed_eq hg.domRestrict h₂.domRestrict).isOpen_compl
  obtain ⟨N, V, hN, hNK, hV, hxV, hVN, hNU⟩ :=
    K.a7f hK x hU hx
  have hlocal : e5 d g N.space :=
    (h₀.restrict_finite N hN hNK).ejv hd.domain.cover hd.domain.compatible
      N hN (h₁.restrict_finite N hN hNK) (hg.mono hNK) (by
        intro y hy
        rcases ao3 y (hNK hy) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact ((hNU (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy)) h).elim)
  have hxN : (x : E) ∈ N.space := hVN ⟨x, hxV, rfl⟩
  obtain ⟨i, J, W, hJ, hJN, hW, hxW, hWJ, htarget, oA⟩ := hlocal.coordinates ⟨x, hxN⟩
  obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp hW
  have xQ : (x : E) ∈ O := by
    change (⟨x, hxN⟩ : N.space) ∈ Subtype.val ⁻¹' O
    rw [hOW]
    exact hxW
  refine ⟨i, J, V ∩ (Subtype.val : K.space → E) ⁻¹' O,
    hJ, hJN.trans hNK, hV.inter (hO.preimage continuous_subtype_val),
    ⟨hxV, xQ⟩, ?_, htarget, oA⟩
  rintro y ⟨z, hz, rfl⟩
  have hzN : (z : E) ∈ N.space := hVN ⟨z, hz.1, rfl⟩
  have hzW : (⟨z, hzN⟩ : N.space) ∈ W := by
    rw [← hOW]
    exact hz.2
  exact hWJ ⟨⟨z, hzN⟩, hzW, rfl⟩
theorem abXP
    {E β : Type*} [Qc E] [Qg ℝ E] [FiniteDimensional ℝ E]
    {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    (a b : ℝ) (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {Y g : E → X} (hY : e5 d Y K.space) (hg : ContinuousOn g K.space)
    (ao3 : ∀ x ∈ K.space, g x = Y x ∨
      g x = dhV a (Y x) ∨ g x = dhV b (Y x)) :
    e5 d g K.space := by
  let : T2Space X := ((Homeomorph.refl V1).prodCongr (torus)).isEmbedding.t2Space
  have ha := roT hd a hY
  have hb := roT hd b hY
  by_cases hab : (a : C) = (b : C)
  · apply hY.ejv hd.domain.cover hd.domain.compatible K hK ha hg
    intro x hx
    rcases ao3 x hx with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr (by rw [abXN hab]; exact h)
  · refine ⟨hg, ?_⟩
    intro x
    by_cases hx : g x = dhV b (Y x)
    · have hx' : g x ≠ dhV a (Y x) := by
        intro he
        have hh := congrArg (fun z : X => torus z.2 1) (he.symm.trans hx)
        exact hab (by simpa only [abXO] using hh)
      exact fyb hd K hK hY hb ha.continuousOn hg
        (fun y hy => by
          rcases ao3 y hy with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)) x hx'
    · exact fyb hd K hK hY ha hb.continuousOn hg ao3 x hx
private theorem m7R
    {α β : Type*} (e : α → Qa X V3)
    (d : β → Qa X V3) (f : C(R, R))
    (hf : aa8 e d f) (x : R) :
    ∃ (K : SimplicialComplex ℝ V3) (q : V3 → R) (z : K.space),
      K.faces.Finite ∧ ContinuousOn q K.space ∧
      Topology.IsEmbedding (fun u : K.space => q u) ∧ q z = x ∧
      range (fun u : K.space => q u) ∈ 𝓝 x ∧
      e5 e (fun u => (q u : X)) K.space := by
  classical
  obtain ⟨i, _, K, V, _, hK, hV, hxV, _, hVi, hVK, hKt, hKR, _, _⟩ :=
    hf.coordinates x (mem_univ x)
  have iZw (u : V3) (hu : u ∈ K.space) : (e i).symm u ∈ R := by
    obtain ⟨y, _, hy⟩ := hKR hu
    exact hy ▸ y.property
  let q : V3 → R := fun u => if hu : u ∈ K.space then ⟨(e i).symm u, iZw u hu⟩ else x
  have abR (u : V3) (hu : u ∈ K.space) : (q u : X) = (e i).symm u := by simp [q, hu]
  have hq : ContinuousOn q K.space :=
    Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
      (((e i).symm.continuousOn.mono hKt).congr abR)
  have hi : Topology.IsEmbedding (fun u : K.space => (q u : X)) := by
    have heq : (fun u : K.space => (q u : X)) = fun u : K.space => (e i).symm u :=
      funext (fun u => abR u u.property)
    rw [heq]
    exact (e i).symm.isEmbedding_restrict.comp (Topology.IsEmbedding.inclusion hKt)
  have hiq : Topology.IsEmbedding (fun u : K.space => q u) :=
    Topology.IsEmbedding.subtypeVal.of_comp_iff.mp hi
  have hxK : e i x ∈ K.space := hVK ⟨x, hxV, rfl⟩
  let z : K.space := ⟨e i x, hxK⟩
  have hqz : q z = x := Subtype.ext ((abR _ hxK).trans ((e i).left_inv (hVi hxV)))
  have cpi : V ⊆ range (fun u : K.space => q u) := by
    intro y hy
    have hyK := hVK ⟨y, hy, rfl⟩
    exact ⟨⟨e i y, hyK⟩, Subtype.ext ((abR _ hyK).trans ((e i).left_inv (hVi hy)))⟩
  have akv : e5 e (fun u => (q u : X)) K.space := by
    apply (cwN K hK
      ((K.wY (ContinuousAffineMap.id ℝ V3)).afb hK)
      i hKt).congr
    intro u hu
    exact (abR u hu).symm
  exact ⟨K, q, z, hK, hq, hiq, hqz, Filter.mem_of_superset (hV.mem_nhds hxV) cpi, akv⟩
theorem abXK
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    {phi : C(H, H)}
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (a b : ℝ) (psi : C(H, H))
    (ao3 : ∀ x : H, psi x = phi x ∨
      psi x = dJ7 a (phi x) ∨
      psi x = dJ7 b (phi x)) :
    aa8 e d (acD (Fin 1) (Fin 2) L psi) := by
  have hempty : aIT e d
      (acD (Fin 1) (Fin 2) L psi) ∅ :=
    jw.congr_mono isOpen_empty (empty_subset _) (fun _ hx => hx.elim)
  apply ejj (E := V3) e d _ hempty
  intro x _
  obtain ⟨K, q, z, hK, hq, hiq, hqz, hrange, akv⟩ :=
    m7R e d _ jw x
  have hY := jw.duM K hK q hq akv (fun _ _ => mem_univ _)
  refine ⟨K, q, z, hK, hq, hiq, hqz, hrange, akv, ?_⟩
  apply abXP hd a b K hK hY
  · exact (continuous_subtype_val.comp
      (acD (Fin 1) (Fin 2) L psi).continuous).comp_continuousOn hq
  · intro u _
    rcases ao3 (aoO (Fin 1) (Fin 2) L (q u)) with h | h | h
    · exact Or.inl (congrArg (fun y : H =>
        ((aoO (Fin 1) (Fin 2) L).symm y : X)) h)
    · exact Or.inr (Or.inl (congrArg (fun y : H =>
        ((aoO (Fin 1) (Fin 2) L).symm y : X)) h))
    · exact Or.inr (Or.inr (congrArg (fun y : H =>
        ((aoO (Fin 1) (Fin 2) L).symm y : X)) h))
theorem abXL {phi psi : C(H, H)} {a b : ℝ}
    (ao3 : ∀ x : H, psi x = phi x ∨
      psi x = dJ7 a (phi x) ∨
      psi x = dJ7 b (phi x)) (x : H) :
    psi x ∈ B ↔ phi x ∈ B := by
  rcases ao3 x with h | h | h <;> rw [h] <;> rfl
end PoincareMT.aY.acr
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "L" => afI (Fin 1)
local notation "T" => (Fin 1 → ℝ) ⧸ Submodule.toAddSubgroup (afI (Fin 1))
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "R" => p7 (Fin 2) (Fin 1) L
local notation "p" => (4 * (128 : ℝ))
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem rwT (J : Set ℝ) (x : X) :
    x ∈ aFE '' (Q ×ˢ J) ↔
      x.1 ∈ Q ∧ a4X x.2 ∈
        (fun t : ℝ => (t : AddCircle p)) '' J := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz.1, z.2, hz.2, rfl⟩
  · rintro ⟨hx, t, ht, htx⟩
    refine ⟨(x.1, t), ⟨hx, ht⟩, Prod.ext rfl ?_⟩
    exact a4X.injective htx
theorem ndn {a : ℝ} (ha : 0 < a) :
    InjOn aFE (Q ×ˢ Icc a (p - a)) := by
  intro z hz w hw heq
  have hfst : z.1 = w.1 := congrArg (fun x : X => x.1) heq
  have hsnd := congrArg (fun x : X => a4X x.2) heq
  change (z.2 : AddCircle p) = (w.2 : AddCircle p) at hsnd
  exact Prod.ext hfst (AddCircle.rnZ ha hz.2 hw.2 hsnd)
theorem nc7 {a : ℝ}
    (ha : 0 < a) (hap : a < p / 2) :
    aFE '' (Q ×ˢ Icc a (p - a)) =
      frontier R \ (aFE '' (Q ×ˢ Ioo (-a) a)) := by
  ext x
  have cW : x ∈ frontier R ↔ x.1 ∈ Q := by
    rw [p7, frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero]
    simp only [mem_prod, mem_univ, and_true]
  change x ∈ aFE '' (Q ×ˢ Icc a (p - a)) ↔
    x ∈ frontier R ∧ x ∉ aFE '' (Q ×ˢ Ioo (-a) a)
  rw [rwT, cW,
    rwT, AddCircle.rn0 ha hap]
  change (_ ∧ ¬ _) ↔ (_ ∧ ¬ (_ ∧ _))
  tauto
theorem acg0 (z : V2) (a : ℝ) :
    aFE (z, p - a) =
      aFE (z, -a) := by
  have hq : (QuotientAddGroup.mk (fun _ : Fin 1 => p - a) : T) =
      QuotientAddGroup.mk (fun _ : Fin 1 => -a) := by
    apply a4X.injective
    change ((p - a : ℝ) : AddCircle p) = ((-a : ℝ) : AddCircle p)
    exact AddCircle.rn1 a
  exact congrArg (fun q : T => (z, q)) hq
theorem ach7 {a : ℝ}
    (ha : 0 < a) (hap : a < p / 2) :
    ∃ h : (Q ×ˢ Icc a (p - a) : Set (V2 × ℝ)) ≃ₜ
        (frontier R \ (aFE '' (Q ×ˢ Ioo (-a) a)) : Set X),
      ∀ z, (h z : X) = aFE z := by
  let : T2Space T := a4X.isEmbedding.t2Space
  let S : Set (V2 × ℝ) := Q ×ˢ Icc a (p - a)
  let : CompactSpace S := isCompact_iff_compactSpace.mp
    (show IsCompact S from (isCompact_sphere (0 : V2) 1).prod isCompact_Icc)
  let H : S ≃ₜ aFE '' S :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.Set.imageOfInjOn aFE S
        (ndn ha))
      ((rpX.comp continuous_subtype_val).subtype_mk _)
  exact ⟨H.trans (Homeomorph.setCongr (nc7 ha hap)),
    fun _ => rfl⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO
theorem acf7 {f : ℝ → ℝ}
    (hf : fF f (Icc 0 1)) {c : ℝ}
    (hreg : ∀ (x : ℝ) (k : ℤ), x ∈ Icc (0 : ℝ) 1 → f x = c + 32 * (k : ℝ) →
      ∃ a b m : ℝ, 0 ≤ a ∧ a < x ∧ x < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
        ∀ y ∈ Icc a b, f y - (c + 32 * (k : ℝ)) = m * (y - x))
    (habove : ∃ t ∈ Icc (0 : ℝ) 1, c < f t) :
    ∃ (k : ℤ) (d : ℝ), 0 ≤ k ∧ 0 < d ∧ d < 32 ∧
      (∃ t ∈ Icc (0 : ℝ) 1, c + 32 * (k : ℝ) < f t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, f t - (c + 32 * (k : ℝ)) ≤ d := by
  have himage := isCompact_Icc.image_of_continuousOn hf.continuousOn
  obtain ⟨M, ⟨x, hx, hfx⟩, hmax⟩ := himage.exists_isGreatest
    ⟨f 0, mem_image_of_mem f ⟨le_rfl, zero_le_one⟩⟩
  have hbound (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : f y ≤ M :=
    hmax (mem_image_of_mem f hy)
  have hMc : c < M := by
    obtain ⟨t, ht, hct⟩ := habove
    exact hct.trans_le (hbound t ht)
  have dOj (k : ℤ) : M ≠ c + 32 * (k : ℝ) := by
    intro heq
    obtain ⟨a, b, m, ha, hax, hxb, hb, hm, oA⟩ := hreg x k hx (hfx.trans heq)
    rcases lt_or_gt_of_ne hm with hm | hm
    · have hfa := oA a ⟨le_rfl, (hax.trans hxb).le⟩
      have hba := hbound a ⟨ha, (hax.trans hxb).le.trans hb⟩
      have hp := mul_pos_of_neg_of_neg hm (sub_neg.mpr hax)
      rw [heq] at hba
      linarith
    · have hfb := oA b ⟨(hax.trans hxb).le, le_rfl⟩
      have hbb := hbound b ⟨ha.trans (hax.trans hxb).le, hb⟩
      have hp := mul_pos hm (sub_pos.mpr hxb)
      rw [heq] at hbb
      linarith
  let k : ℤ := ⌊(M - c) / 32⌋
  have hk0 : 0 ≤ k := Int.floor_nonneg.mpr (by linarith)
  have hlo := Int.floor_le ((M - c) / 32)
  have hhi := Int.lt_floor_add_one ((M - c) / 32)
  change (k : ℝ) ≤ (M - c) / 32 at hlo
  change (M - c) / 32 < (k : ℝ) + 1 at hhi
  have hstrict : c + 32 * (k : ℝ) < M :=
    lt_of_le_of_ne (by linarith) (Ne.symm (dOj k))
  refine ⟨k, M - (c + 32 * (k : ℝ)), hk0, by linarith, by linarith,
    ⟨x, hx, hfx.symm ▸ hstrict⟩, ?_⟩
  intro t ht
  linarith [hbound t ht]
theorem acfP {r : ℝ → ℝ × ℝ}
    (hr : fF r (Icc 0 1)) (hi : InjOn r (Icc 0 1))
    (ju : ∀ t ∈ Icc (0 : ℝ) 1, (r t).2 ∈ Icc (-1 : ℝ) 1)
    (kZ : ∀ t ∈ Ioo (0 : ℝ) 1, (r t).2 ∈ Ioo (-1 : ℝ) 1)
    (acR : (r 0).2 = -1) (htop : (r 1).2 = 1)
    (gYM : (r 0).1 = 0) (gYN : (r 1).1 = 0)
    (aXZ : ∀ (s t : ℝ), s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      ∀ k : ℤ, r s = r t + (32 * (k : ℝ), 0) → s = t ∧ k = 0)
    {c : ℝ} (hc : 0 < c)
    (hfinite : {x ∈ Icc (0 : ℝ) 1 | ∃ k : ℤ, (r x).1 = c + 32 * (k : ℝ)}.Finite)
    (hreg : ∀ (x : ℝ) (k : ℤ), x ∈ Icc (0 : ℝ) 1 → (r x).1 = c + 32 * (k : ℝ) →
      ∃ a b m : ℝ, 0 ≤ a ∧ a < x ∧ x < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
        ∀ y ∈ Icc a b, (r y).1 - (c + 32 * (k : ℝ)) = m * (y - x))
    (habove : ∃ t ∈ Icc (0 : ℝ) 1, c < (r t).1) :
    ∃ (c₀ d : ℝ) (k : ℤ) (a b : ℝ) (u v : ℝ × ℝ) (B : Set (ℝ × ℝ)),
      c ≤ c₀ ∧ (∃ n : ℤ, c₀ = c + 32 * (n : ℝ)) ∧
      0 < d ∧ d < 32 ∧ 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ u.1 < v.1 ∧
      {u, v} = ({aEi r (c₀ + 32 * (k : ℝ)) a,
        aEi r (c₀ + 32 * (k : ℝ)) b} : Set (ℝ × ℝ)) ∧
      c8 (ℝ × ℝ) B
        ((aEi r (c₀ + 32 * (k : ℝ)) '' Icc a b) ∪ segment ℝ u v) ∧
      Qf B ∧ B ⊆ Ioo (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) d ∧
      B ∩ (Prod.snd ⁻¹' ({0} : Set ℝ)) = segment ℝ u v ∧
      B ∩ (⋃ j : ℤ, aEi r (c₀ + 32 * (j : ℝ)) '' Icc (0 : ℝ) 1) =
        aEi r (c₀ + 32 * (k : ℝ)) '' Icc a b ∧
      (⋃ j : ℤ, aEi r (c₀ + 32 * (j : ℝ)) '' Icc (0 : ℝ) 1) ∩
        segment ℝ u v = {u, v} := by
  have hf : fF (fun t => (r t).1) (Icc 0 1) :=
    hr.postcomp (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  obtain ⟨n, d, hn, hd, jhF, acf8, sW⟩ :=
    acf7 hf hreg habove
  let c₀ := c + 32 * (n : ℝ)
  have hc₀ : c ≤ c₀ := by
    have hn' : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [c₀]; linarith
  have hshift (j : ℤ) : c₀ + 32 * (j : ℝ) = c + 32 * ((n + j : ℤ) : ℝ) := by
    dsimp [c₀]
    rw [Int.cast_add]
    ring
  have cyb (j : ℤ) : {t ∈ Icc (0 : ℝ) 1 | (r t).1 = c₀ + 32 * (j : ℝ)}.Finite := by
    rw [hshift]
    exact hfinite.subset (fun t ht => ⟨ht.1, n + j, ht.2⟩)
  have a2v (j : ℤ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1)
      (hfx : (r x).1 = c₀ + 32 * (j : ℝ)) :
      ∃ u v m : ℝ, u < x ∧ x < v ∧ m ≠ 0 ∧
        ∀ y ∈ Icc u v, (r y).1 - (c₀ + 32 * (j : ℝ)) = m * (y - x) := by
    rw [hshift] at hfx ⊢
    obtain ⟨u, v, m, _, hux, hxv, _, hm, oA⟩ := hreg x (n + j) hx hfx
    exact ⟨u, v, m, hux, hxv, hm, oA⟩
  have ceR (j : ℤ) : (r 0).1 ≠ c₀ + 32 * (j : ℝ) := by
    intro h
    rw [hshift] at h
    obtain ⟨u, v, m, hu, hux, _⟩ := hreg 0 (n + j) ⟨le_rfl, zero_le_one⟩ h
    linarith
  have c13 (j : ℤ) : (r 1).1 ≠ c₀ + 32 * (j : ℝ) := by
    intro h
    rw [hshift] at h
    obtain ⟨u, v, m, _, _, hxv, hv, _⟩ := hreg 1 (n + j) ⟨zero_le_one, le_rfl⟩ h
    linarith
  obtain ⟨k, a, b, u, v, B, akj⟩ := acf9
    hr hi ju kZ acR htop aXZ
    (by rw [gYM]; exact hc.trans_le hc₀)
    (by rw [gYN]; exact hc.trans_le hc₀)
    acf8 sW ceR c13 cyb a2v
  exact ⟨c₀, d, k, a, b, u, v, B, hc₀, ⟨n, rfl⟩, hd, jhF, akj⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ unitInterval
namespace PoincareMT.aY.br8
open PoincareMT.aY.dO
local notation "Ann" => m9 8 1
local notation "V3" => (Fin 3 → ℝ)
theorem acd0
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → Qa X V3} {R U B : Set X}
    (he : j3 e R) (hR : Qf R) (hne : (interior R).Nonempty)
    (hU : IsOpen U) (hBU : frontier R ⊆ U)
    (A : Ann ≃ₜ B) (hBS : B ⊆ frontier R) (hB : IsClosed B)
    (j : (ℝ × ℝ) → X) (hj : e5 e j Ann)
    (aOM : ∀ z : Ann, j z = (A z : X))
    (hopen : IsOpen ((Subtype.val : frontier R → X) ⁻¹' a6b A))
    (H : I → Ann ≃ₜ Ann)
    (hc : Qh (fun z : I × Ann => H z.1 z.2))
    (hci : Qh (fun z : I × Ann => (H z.1).symm z.2))
    (hzero : ∀ x : Ann, H 0 x = x)
    (hfix : ∀ t (x : Ann), depth 8 (x : ℝ × ℝ) = -1 ∨
      depth 8 (x : ℝ × ℝ) = 1 → H t x = x)
    (track : (ℝ × (ℝ × ℝ)) → (ℝ × ℝ))
    (bnK : fF track (Icc (0 : ℝ) 1 ×ˢ Ann))
    (hvalue : ∀ t : I, ∀ x : Ann, track ((t : ℝ), x) = (H t x : ℝ × ℝ)) :
    ∃ G : I → R ≃ₜ R,
      Qh (fun z : I × R => G z.1 z.2) ∧
      Qh (fun z : I × R => (G z.1).symm z.2) ∧ G 0 = Homeomorph.refl R ∧
      (∀ t : I, bbz e e (G t)) ∧
      (∀ t : I, ∀ z : Ann,
        (G t ⟨A z, he.closed.frontier_subset (hBS (A z).property)⟩ : X) = A (H t z)) ∧
      (∀ t : I, ∀ x : R, (x : X) ∉ U → G t x = x) ∧
      (∀ t : I, ∀ x : R, (x : X) ∈ frontier R →
        (x : X) ∉ a6b A → G t x = x) := by
  classical
  obtain ⟨s, K, HB, c, delta, hK, hd, _, apZ, _, _, _, hbase, aR1⟩ :=
    rve he hR hne hU hBU
  let f (x : s → ℝ × V3) : X := c (x, 0)
  let bwC : (s → ℝ × V3) →ᴬ[ℝ] ((s → ℝ × V3) × ℝ) :=
    (ContinuousAffineMap.id ℝ (s → ℝ × V3)).prod (ContinuousAffineMap.const ℝ _ 0)
  have hf : e5 e f K.space :=
    apZ.afH K hK
      (K.wY bwC |>.afb hK)
      (fun x hx => ⟨hx, le_rfl, hd.le⟩)
  have hfv (x : K.space) : f x = (HB x : X) := hbase x
  obtain ⟨C, hCK, q, _, hC, hq, _, _, abR, _⟩ :=
    acd1 e he.compatible HB f hf hfv A hBS j hj aOM
  let eEp := ncy HB A q hCK abR hopen
  let J (t : I) := dvt q hCK hC eEp (H t) (hfix t)
  have hJc : Qh (fun z : I × K.space => J z.1 z.2) :=
    rvg q hCK hC eEp H hc hfix
  have gdM : Qh (fun z : I × K.space => (J z.1).symm z.2) :=
    acd2 q hCK hC eEp H hci hfix
  have bCu : ∀ x : K.space, J 0 x = x := by
    intro x
    change dvt q hCK hC eEp (H 0) (hfix 0) x = x
    rw [acd3 q hCK hC eEp (H 0) (hfix 0) hzero]
    rfl
  obtain ⟨g, hg, hgv⟩ := acd4
    K hK q hq hCK hC eEp H hc hfix track bnK hvalue
  obtain ⟨G, hGc, ejS, aoQ, anu, o9, hout, _, _⟩ :=
    aR1 J hJc gdM bCu g hg hgv
  have fq (t : I) (x : frontier R) :
      (G t ⟨x, he.closed.frontier_subset x.property⟩ : X) =
        (dvt A hBS hB hopen (H t) (hfix t) x : X) := by
    have h := o9 t (HB.symm x)
    have hx : (⟨HB (HB.symm x), he.closed.frontier_subset (HB (HB.symm x)).property⟩ : R) =
        ⟨x, he.closed.frontier_subset x.property⟩ :=
      Subtype.ext (congrArg (fun y : frontier R => (y : X)) (HB.apply_symm_apply x))
    rw [hx] at h
    rw [h]
    exact congrArg Subtype.val (by
      simpa only [HB.apply_symm_apply] using
        acd5 HB A q hCK hBS hC hB abR hopen
          (H t) (hfix t) (HB.symm x))
  refine ⟨G, hGc, ejS, aoQ, anu, ?_, hout, ?_⟩
  · intro t z
    rw [fq t ⟨A z, hBS (A z).property⟩,
      gYH]
  · intro t x hx hmark
    apply Subtype.ext
    rw [fq t ⟨x, hx⟩,
      i1F A hBS hB hopen (H t) (hfix t) ⟨x, hx⟩ hmark]
end PoincareMT.aY.br8
end
section
open Set Metric
namespace PoincareMT.aY.bh0
local notation "V3" => (Fin 3 → ℝ)
theorem abrc {S : Set V3}
    (hS : bh0 S) :
    ∃ U V O : Set V3, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ U ∪ V = Sᶜ ∧
      frontier U = S ∧ frontier V = S ∧ Qf (closure U) ∧
      frontier (closure U) = S ∧ IsOpen O ∧ S ⊆ O ∧
      ∃ H : (S × Ioo (-1 : ℝ) 1) ≃ₜ O,
        (∀ s, (H (amA.aT1 s) : V3) = (s : V3)) ∧
        (∀ z, (z.2 : ℝ) < 0 → (H z : V3) ∈ U) ∧
        (∀ z, 0 < (z.2 : ℝ) → (H z : V3) ∈ V) := by
  let : CompactSpace (sphere (0 : V3) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : V3) 1)
  let : CompactSpace S := hS.parametrization.compactSpace
  let : SimplyConnectedSpace S := hS.dHU.1
  have hcS : Qf S := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨U, V, hU, hV, _, _, hdis, hunion, a6F, a80, _, _,
      hcompact, cW, alR⟩ := hS.iMT
  obtain ⟨O, hO, hSO, H, hbase⟩ := hS.rcM
  obtain ⟨G, cth, ga7, bbN⟩ := amA.abrv
    hcS.isClosed hO H hbase alR
  exact ⟨U, V, O, hU, hV, hdis, hunion, a6F, a80, hcompact,
    cW, hO, hSO, G, cth, ga7, bbN⟩
end PoincareMT.aY.bh0
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => (ℝ × V2)
local notation "W" => (ℝ × (ℝ × ℝ))
local notation "Q" => sphere (0 : V2) 1
local notation "J" => Icc (-1 : ℝ) 1
local notation "C8" => AddCircle (4 * (2 : ℝ))
local notation "Param" => Set.prod J Q
private theorem knQ (x : Param) :
    cp0 x ∈ aNn := by
  refine ⟨x.property.1, mem_sphere_zero_iff_norm.mpr ?_⟩
  change ‖(3 / 2 : ℝ) • ((x : V).2 0, (x : V).2 1)‖ = 3 / 2
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), ei4,
    mem_sphere_zero_iff_norm.mp x.property.2, mul_one]
private theorem abJ4 {x : W} (hx : x ∈ bc7) : x ∈ aNn := by
  refine ⟨?_, hx.2⟩
  rcases hx.1 with hx | hx
  · change x.1 = -1 at hx
    rw [hx]
    norm_num
  · change x.1 = 1 at hx
    rw [hx]
    norm_num
private theorem abJ5 {x : W} (hx : x ∈ aoP)
    (hs : x.1 = -1 ∨ x.1 = 1) : x ∈ frontier aoP := by
  refine ⟨subset_closure hx, ?_⟩
  intro hi
  rw [aoP, interior_prod_eq, interior_Icc] at hi
  rcases hs with hs | hs
  · exact (lt_irrefl (-1 : ℝ)) (hs ▸ hi.1.1)
  · exact (lt_irrefl (1 : ℝ)) (hs ▸ hi.1.2)
theorem abJ6
    (A : W ≃ₜ W) (hAL : A '' aoP = aoP)
    (hAf : EqOn A id (frontier aoP)) {T : Set W}
    (hTL : T ⊆ aoP) (apy : T ∩ frontier aoP = bc7)
    (tau : aNn ≃ₜ T) (kB : tau.f8)
    (hfix : ∀ x : aNn, (x : W) ∈ bc7 → (tau x : W) = x)
    (unit : Param ≃ₜ T) (gW4 : unit.f8)
    (hunit : ∀ x : Param, ∀ hx : cp0 x ∈ aNn,
      (tau ⟨cp0 x, hx⟩ : W) = unit x)
    (hKT : Disjoint (A '' bVd) T) :
    ∃ (marked : aNn ≃ₜ T) (f : ℝ → W) (ell : C(J, ℝ)),
      marked.f8 ∧
      (∀ x : aNn, (x : W) ∈ bc7 → (marked x : W) = x) ∧
      fF f J ∧ InjOn f J ∧
      (∀ s : J, f s ∈ T) ∧
      (∀ (s : J) (hx : cp0
          ((s : ℝ), (av8 (0 : C8) : V2)) ∈ aNn),
        f s = marked ⟨cp0
          ((s : ℝ), (av8 (0 : C8) : V2)), hx⟩) ∧
      f (-1) = (-1, (-(3 / 2), -(3 / 2))) ∧
      f 1 = (1, (-(3 / 2), -(3 / 2))) ∧
      (∀ s ∈ J, (f s).1 = -1 → s = -1) ∧
      (∀ s ∈ J, (f s).1 = 1 → s = 1) ∧
      (∀ s ∈ J, ‖(f s).2‖ < 2) ∧
      ell ⟨-1, by norm_num⟩ = 0 ∧ ell ⟨1, by norm_num⟩ = 0 ∧
      ∀ s : J, (A.symm (f s)).2 = ‖(A.symm (f s)).2‖ •
        ((av8 ((ell s : ℝ) : C8) : V2) 0,
          (av8 ((ell s : ℝ) : C8) : V2) 1) := by
  have hTE : T ⊆ bwZ (A '' bVd) := by
    intro x hx
    exact subset_closure ⟨hTL hx, fun hk => Set.disjoint_left.mp hKT hk hx⟩
  obtain ⟨rho, aA8, jD⟩ := rkb A hAL hAf
  let c := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  have hnorm (w : ℝ × ℝ) : ‖c.symm w‖ = ‖w‖ := by
    have h := ei4 (c.symm w)
    change ‖c (c.symm w)‖ = ‖c.symm w‖ at h
    rw [c.apply_symm_apply] at h
    exact h.symm
  let j : C(J × Q, bwZ (A '' bVd)) :=
    ⟨fun z => ⟨unit ⟨((z.1 : ℝ), (z.2 : V2)), z.1.property, z.2.property⟩,
      hTE (unit _).property⟩,
      ((continuous_subtype_val.comp unit.continuous).comp
        (Homeomorph.Set.prod J Q).symm.continuous).subtype_mk _⟩
  let rkc : C(J × Q, Q) :=
    ⟨fun z => ⟨c.symm (rho (j z) : ℝ × ℝ), mem_sphere_zero_iff_norm.mpr (by
      rw [hnorm, mem_sphere_zero_iff_norm.mp (rho (j z)).property])⟩,
      (c.symm.continuous.comp
        (continuous_subtype_val.comp (rho.continuous.comp j.continuous))).subtype_mk _⟩
  have knR (x : Param) (hx : (x : V).1 = -1 ∨ (x : V).1 = 1) :
      (unit x : W) = cp0 x := by
    refine (hunit x (knQ x)).symm.trans (hfix _ ?_)
    refine ⟨?_, (knQ x).2⟩
    change (x : V).1 ∈ ({-1, 1} : Set ℝ)
    simpa only [mem_insert_iff, mem_singleton_iff] using hx
  have j6 (s : J) (hs : (s : ℝ) = -1 ∨ (s : ℝ) = 1) (u : Q) : rkc (s, u) = u := by
    let u' : sphere (0 : ℝ × ℝ) 1 := ⟨c (u : V2), mem_sphere_zero_iff_norm.mpr (by
      rw [show ‖c (u : V2)‖ = ‖(u : V2)‖ from ei4 u,
        mem_sphere_zero_iff_norm.mp u.property])⟩
    have hj : (j (s, u) : W) = ((s : ℝ), (3 / 2 : ℝ) • (u' : ℝ × ℝ)) :=
      knR ⟨((s : ℝ), (u : V2)), s.property, u.property⟩ hs
    have h := jD s hs u' (j (s, u)) hj
    apply Subtype.ext
    change c.symm (rho (j (s, u)) : ℝ × ℝ) = (u : V2)
    rw [h]
    exact c.symm_apply_apply (u : V2)
  obtain ⟨m, m5n, f, ell, gXj, asx, hfinj, abJ7, ckq,
    fxC, c2O, dfP, iYU, help, hang⟩ :=
    abJ8 unit gW4 rkc
      (j6 ⟨-1, by norm_num⟩ (Or.inl rfl))
      (j6 ⟨1, by norm_num⟩ (Or.inr rfl))
  let v : Param ≃ₜ aNn := unit.trans tau.symm
  have bY1 : v.f8 := gW4.trans kB.symm
  have atL (x : Param) : (v x : W) = cp0 x := by
    have h : tau (v x) = tau ⟨cp0 x, knQ x⟩ := by
      change tau (tau.symm (unit x)) = _
      rw [tau.apply_symm_apply]
      exact Subtype.ext (hunit x (knQ x)).symm
    exact congrArg Subtype.val (tau.injective h)
  let marked := v.symm.trans m5n
  have abJ9 (x : aNn) (hx : (x : W) ∈ bc7) :
      (marked x : W) = x := by
    let u := v.symm x
    have aw6 : cp0 u = (x : W) :=
      (atL u).symm.trans (congrArg Subtype.val (v.apply_symm_apply x))
    have hs : (u : V).1 = -1 ∨ (u : V).1 = 1 := by
      have hfst := congrArg Prod.fst aw6
      change (u : V).1 = (x : W).1 at hfst
      rw [hfst]
      simpa only [mem_insert_iff, mem_singleton_iff] using hx.1
    change (m5n u : W) = (x : W)
    rw [fxC u hs, knR u hs, aw6]
  have hfT (s : J) : f s ∈ T := by
    rw [ckq s]
    exact (unit _).property
  have abKa (x : Param) (hx : (unit x : W) ∈ bc7) :
      (x : V).1 = (unit x : W).1 := by
    let y : aNn := ⟨unit x, abJ4 hx⟩
    have hy : tau y = unit x := Subtype.ext (hfix y hx)
    have hv : (v x : W) = (unit x : W) := by
      change (tau.symm (unit x) : W) = _
      rw [← hy, tau.symm_apply_apply]
      exact (hfix y hx).symm
    exact congrArg Prod.fst ((atL x).symm.trans hv)
  have bKu (s : J) (b : ℝ) (hb : b = -1 ∨ b = 1) (hs : (f s).1 = b) :
      (s : ℝ) = b := by
    let x : Param := ⟨((s : ℝ),
      (av8 ((-4 * (m : ℝ) * ((s : ℝ) + 1) : ℝ) : C8) : V2)),
        s.property, (av8 _).property⟩
    have hx : (unit x : W) ∈ bc7 := by
      rw [← ckq s]
      exact apy ▸ ⟨hfT s, abJ5 (hTL (hfT s)) (by rwa [hs])⟩
    have h := abKa x hx
    change (s : ℝ) = (unit x : W).1 at h
    rw [← ckq s] at h
    exact h.trans hs
  have o9 (x : W) (hx : x ∈ T) : ‖x.2‖ < 2 := by
    have hle := mem_closedBall_zero_iff.mp (hTL hx).2
    apply lt_of_le_of_ne hle
    intro heq
    have hf : x ∈ frontier aoP := by
      refine ⟨subset_closure (hTL hx), ?_⟩
      intro hi
      rw [aoP, interior_prod_eq, interior_closedBall _ (by norm_num)] at hi
      have hi2 := mem_ball_zero_iff.mp hi.2
      linarith
    have hr : x ∈ bc7 := apy ▸ ⟨hx, hf⟩
    have hn := mem_sphere_zero_iff_norm.mp hr.2
    linarith
  refine ⟨marked, f, ell, bY1.symm.trans gXj, abJ9, asx, hfinj, hfT,
    ?_, ?_, ?_, ?_, ?_, ?_, iYU, help, ?_⟩
  · intro s hx
    let x : Param := ⟨((s : ℝ), (av8 (0 : C8) : V2)),
      s.property, (av8 _).property⟩
    have hxv : (⟨cp0 x, hx⟩ : aNn) = v x :=
      Subtype.ext (atL x).symm
    rw [hxv]
    change f s = m5n (v.symm (v x))
    rw [v.symm_apply_apply]
    exact abJ7 s
  · rw [c2O, knR _ (Or.inl rfl)]
    change (-1, (3 / 2 : ℝ) •
      ((av8 (0 : C8) : V2) 0, (av8 (0 : C8) : V2) 1)) = _
    rw [gch]
    norm_num
  · rw [dfP, knR _ (Or.inr rfl)]
    change (1, (3 / 2 : ℝ) •
      ((av8 (0 : C8) : V2) 0, (av8 (0 : C8) : V2) 1)) = _
    rw [gch]
    norm_num
  · intro s hs hf
    exact bKu ⟨s, hs⟩ (-1) (Or.inl rfl) hf
  · intro s hs hf
    exact bKu ⟨s, hs⟩ 1 (Or.inr rfl) hf
  · intro s hs
    exact o9 (f s) (hfT ⟨s, hs⟩)
  · intro s
    let z : J × Q := (s,
      av8 ((-4 * (m : ℝ) * ((s : ℝ) + 1) : ℝ) : C8))
    have hj : (j z : W) = f s := (ckq s).symm
    have hdir : (rho (j z) : ℝ × ℝ) =
        c (av8 ((ell s : ℝ) : C8) : V2) := by
      have h := congrArg (fun u : Q => c (u : V2)) (hang s)
      change c (c.symm (rho (j z) : ℝ × ℝ)) = _ at h
      simpa only [c.apply_symm_apply] using h
    have hp := aA8 (j z)
    rw [hdir, hj] at hp
    exact hp
end PoincareMT.aY.afP
end
section
open Set Metric
namespace PoincareMT.aY
theorem abL9
    (κ : Type*) [Finite κ] [Nonempty κ] :
    IsConnected ({bKt κ}ᶜ :
      Set ((κ → ℝ) ⧸ (afI κ).toAddSubgroup)) := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  let : Fact (0 < 4 * (128 : ℝ)) := ⟨by norm_num⟩
  let C := AddCircle (4 * (128 : ℝ))
  let p : C := (256 : ℝ)
  let Q := AddCircle.openPartialHomeomorphCoe (4 * (128 : ℝ)) 256
  have hsource : IsConnected Q.source := by
    change IsConnected (Ioo (256 : ℝ) (256 + 4 * 128))
    exact isConnected_Ioo (by norm_num)
  have bHC : IsConnected ({p}ᶜ : Set C) := by
    have h := hsource.image Q Q.continuousOn
    rw [Q.image_source_eq_target] at h
    exact h
  have oL : IsConnected (univ : Set C) := isConnected_univ
  let s : κ → Set (κ → C) := fun i =>
    pi univ (fun j => if j = i then {p}ᶜ else univ)
  have hs (i : κ) : IsConnected (s i) := by
    apply isConnected_univ_pi.mpr
    intro j
    by_cases hji : j = i
    · simpa only [hji, if_pos rfl, if_true] using bHC
    · simpa only [if_neg hji] using oL
  obtain ⟨y, hy⟩ := bHC.nonempty
  have agh (i : κ) : (fun _ : κ => y) ∈ s i := by
    intro j _
    change y ∈ if j = i then {p}ᶜ else univ
    split_ifs
    · exact hy
    · exact mem_univ _
  have hconn : IsConnected (⋃ i, s i) :=
    ⟨⟨fun _ => y, mem_iUnion.mpr ⟨Classical.arbitrary κ, agh _⟩⟩,
      isPreconnected_iUnion ⟨fun _ => y, mem_iInter.mpr agh⟩ (fun i => (hs i).isPreconnected)⟩
  have hunion : (⋃ i, s i) = ({fun _ : κ => p}ᶜ : Set (κ → C)) := by
    ext z
    constructor
    · intro hz heq
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      have hzi : z i ≠ p := by
        simpa only [s, mem_pi, mem_univ, forall_const, if_pos rfl, if_true,
          mem_compl_iff, mem_singleton_iff] using
          hi i (mem_univ i)
      exact hzi (congrFun (mem_singleton_iff.mp heq) i)
    · intro hz
      have hne : ∃ i, z i ≠ p := by
        by_contra hn
        push Not at hn
        exact hz (mem_singleton_iff.mpr (funext hn))
      obtain ⟨i, hi⟩ := hne
      refine mem_iUnion.mpr ⟨i, ?_⟩
      intro j _
      change z j ∈ if j = i then {p}ᶜ else univ
      by_cases hji : j = i
      · simpa only [hji, if_pos rfl, if_true, mem_compl_iff, mem_singleton_iff] using hi
      · simp only [if_neg hji, mem_univ]
  rw [hunion] at hconn
  let t := aHc κ
  have hp : t (bKt κ) = fun _ : κ => p := rfl
  have hpre : t ⁻¹' ({fun _ : κ => p}ᶜ : Set (κ → C)) =
      {bKt κ}ᶜ := by
    ext z
    simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, ← hp, t.injective.eq_iff]
  have h := t.isConnected_preimage.mpr hconn
  simpa only [hpre] using h
theorem abMa
    {ι κ : Type*} [Fintype ι] [Finite κ] [Nonempty κ]
    {a b : ℝ} (hb : 1 < b)
    (U : TopologicalSpace.Opens
      (lY ι κ (afI κ)))
    (hU : (U : Set (lY ι κ (afI κ))) =
      (ball (0 : ι → ℝ) b ×ˢ {bKt κ}ᶜ) ∪
        ({x : ι → ℝ | a < ‖x‖ ∧ ‖x‖ < b} ×ˢ univ)) :
    IsConnected ((Subtype.val : U → _) ⁻¹'
      p7 ι κ (afI κ)) := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  let : Fact (0 < 4 * (128 : ℝ)) := ⟨by norm_num⟩
  let T := ((κ → ℝ) ⧸ (afI κ).toAddSubgroup)
  let W := lY ι κ (afI κ)
  let p := bKt κ
  let : ConnectedSpace T := (aHc κ).connectedSpace_iff.mpr inferInstance
  have bHC : IsConnected ({p}ᶜ : Set T) := abL9 κ
  have hball : IsConnected (closedBall (0 : ι → ℝ) 1) :=
    (convex_closedBall (0 : ι → ℝ) 1).isConnected ⟨0, mem_closedBall_self (by norm_num)⟩
  let base : Set W := closedBall (0 : ι → ℝ) 1 ×ˢ {p}ᶜ
  let D : Set W := {z | ‖z.1‖ ≤ 1 ∧ (z.2 ≠ p ∨ a < ‖z.1‖)}
  have hbase : IsConnected base := hball.prod bHC
  have eNG : base ⊆ D :=
    fun _ hz => ⟨mem_closedBall_zero_iff.mp hz.1, Or.inl hz.2⟩
  obtain ⟨y, hy⟩ := bHC.nonempty
  let z0 : W := (0, y)
  have hz0 : z0 ∈ base := ⟨mem_closedBall_self (by norm_num), hy⟩
  have hD : IsConnected D := by
    refine ⟨⟨z0, eNG hz0⟩, isPreconnected_of_forall z0 ?_⟩
    intro z hz
    rcases hz.2 with hzp | hza
    · exact ⟨base, eNG, hz0, ⟨mem_closedBall_zero_iff.mpr hz.1, hzp⟩,
        hbase.isPreconnected⟩
    · let fiber : Set W := {z.1} ×ˢ univ
      have aiS : IsConnected fiber := isConnected_singleton.prod isConnected_univ
      have hinter : (base ∩ fiber).Nonempty :=
        ⟨(z.1, y), ⟨⟨mem_closedBall_zero_iff.mpr hz.1, hy⟩, rfl, mem_univ _⟩⟩
      refine ⟨base ∪ fiber, ?_, Or.inl hz0, Or.inr ⟨rfl, mem_univ _⟩,
        (hbase.union hinter aiS).isPreconnected⟩
      intro w hw
      rcases hw with hw | hw
      · exact eNG hw
      · have hwz : w.1 = z.1 := hw.1
        exact ⟨by simpa only [hwz] using hz.1, Or.inr (by simpa only [hwz] using hza)⟩
  let R : Set U := (Subtype.val : U → W) ⁻¹'
    p7 ι κ (afI κ)
  have himage : (Subtype.val : U → W) '' R = D := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨mem_closedBall_zero_iff.mp hx.1, ?_⟩
      have hxu := x.property
      change (x : W) ∈ (U : Set W) at hxu
      rw [hU] at hxu
      rcases hxu with hxu | hxu
      · exact Or.inl hxu.2
      · exact Or.inr hxu.1.1
    · intro hz
      have hnorm : ‖z.1‖ < b := hz.1.trans_lt hb
      have hzu : z ∈ (U : Set W) := by
        rw [hU]
        rcases hz.2 with hzp | hza
        · exact Or.inl ⟨mem_ball_zero_iff.mpr hnorm, hzp⟩
        · exact Or.inr ⟨⟨hza, hnorm⟩, mem_univ _⟩
      exact ⟨⟨z, hzu⟩, ⟨mem_closedBall_zero_iff.mpr hz.1, mem_univ _⟩, rfl⟩
  have hpre : IsPreconnected R := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    change IsPreconnected ((Subtype.val : U → W) '' R)
    rw [himage]
    exact hD.isPreconnected
  obtain ⟨z, hz⟩ := hD.nonempty
  rw [← himage] at hz
  obtain ⟨x, hx, _⟩ := hz
  exact ⟨⟨x, hx⟩, hpre⟩
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY
private theorem abLo
    {E F T Y : Type*} [Qc E] [Qg ℝ E]
    [FiniteDimensional ℝ E] [Qc F] [Qg ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [TopologicalSpace Y] (Q : Qa F T)
    (h0 : (0 : F) ∈ Q.source) (hdim : 2 < Module.finrank ℝ (E × F))
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (j : Y → closedBall (0 : E) 1 × T) (hj : Topology.IsEmbedding j)
    (hrange : range j = {z | ‖(z.1 : E)‖ ≤ a ∧ z.2 = Q 0}ᶜ) :
    bKn Y := by
  intro C hC
  let A := j '' C
  let Z := {z : closedBall (0 : E) 1 × T | ‖(z.1 : E)‖ ≤ a ∧ z.2 = Q 0}
  have hA : Qf A := hC.image hj.continuous
  have hdis : Disjoint A Z := by
    apply Set.disjoint_left.mpr
    intro z hz hzZ
    have hzR : z ∈ range j := image_subset_range j C hz
    rw [hrange] at hzR
    exact hzR hzZ
  obtain ⟨K, hK, hAK, hKZ, hsc⟩ :=
    Q.abLq hdim h0 ha ha1 hA hdis
  let D : Set Y := j ⁻¹' K
  have hKrange : K ⊆ range j := by
    rw [hrange]
    exact fun z hz hzZ => Set.disjoint_left.mp hKZ hz hzZ
  have hD : Qf D := hj.isInducing.isCompact_preimage' hK hKrange
  have hCD : C ⊆ interior D := by
    intro x hx
    apply (isOpen_interior.preimage hj.continuous).subset_interior_iff.mpr
      (preimage_mono interior_subset)
    exact hAK (mem_image_of_mem j hx)
  have bMd : j '' Dᶜ = Kᶜ \ Z := by
    change j '' (j ⁻¹' K)ᶜ = Kᶜ \ Z
    rw [← preimage_compl, image_preimage_eq_inter_range, hrange]
    rfl
  have iY5 : IsSimplyConnected Dᶜ := by
    apply hj.isSimplyConnected_image.mp
    rw [bMd]
    exact hsc
  refine ⟨D, hD, hCD, iY5.isPathConnected.isConnected, ?_⟩
  intro x p hp
  obtain ⟨H, hH⟩ :=
    (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp iY5).2 x p hp
  refine ⟨H, fun z hz => ?_⟩
  exact hH z (interior_subset (hCD hz))
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "L" => afI κ
local notation "W" => lY ι κ L
local notation "T" => ((κ → ℝ) ⧸ (Submodule.toAddSubgroup (afI κ)))
theorem abLr
    (hdim : Fintype.card ι + Fintype.card κ = 3)
    {a b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 1 < b)
    (U : TopologicalSpace.Opens W)
    (hU : (U : Set W) =
      (ball (0 : ι → ℝ) b ×ˢ {bKt κ}ᶜ) ∪
        ({x : ι → ℝ | a < ‖x‖ ∧ ‖x‖ < b} ×ˢ univ)) :
    bKn
      ((Subtype.val : U → W) ⁻¹' p7 ι κ L) ∧
      Qf (frontier ((Subtype.val : U → W) ⁻¹' p7 ι κ L)) := by
  classical
  let : Fact (0 < 4 * (128 : ℝ)) := ⟨by norm_num⟩
  let : DiscreteTopology L := inferInstance
  let : CompactSpace T := (aHc κ).symm.compactSpace
  let : T2Space T := (aHc κ).isEmbedding.t2Space
  let R : Set U := (Subtype.val : U → W) ⁻¹' p7 ι κ L
  let j : R → abh ι κ L := fun z =>
    (⟨((z : U) : W).1, z.property.1⟩, ((z : U) : W).2)
  have hk : Topology.IsEmbedding (fun z : R =>
      (⟨((z : U) : W), z.property⟩ : p7 ι κ L)) :=
    (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal).codRestrict
      (p7 ι κ L) (fun z => z.property)
  have hj : Topology.IsEmbedding j :=
    (aoO ι κ L).isEmbedding.comp hk
  have dui : range j =
      {z : abh ι κ L | ‖(z.1 : ι → ℝ)‖ ≤ a ∧
        z.2 = bKt κ}ᶜ := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩ hz
      have hy := (y : U).property
      change ((y : U) : W) ∈ (U : Set W) at hy
      rw [hU] at hy
      rcases hy with hy | hy
      · exact hy.2 hz.2
      · exact (not_lt_of_ge hz.1) hy.1.1
    · intro hz
      let w : W := ((z.1 : ι → ℝ), z.2)
      have hwU : w ∈ (U : Set W) := by
        rw [hU]
        have hnorm : ‖(z.1 : ι → ℝ)‖ < b :=
          (mem_closedBall_zero_iff.mp z.1.property).trans_lt hb
        by_cases hzp : z.2 = bKt κ
        · exact Or.inr ⟨⟨lt_of_not_ge (fun hza => hz ⟨hza, hzp⟩), hnorm⟩, mem_univ _⟩
        · exact Or.inl ⟨mem_ball_zero_iff.mpr hnorm, hzp⟩
      exact ⟨⟨⟨w, hwU⟩, z.1.property, mem_univ _⟩, rfl⟩
  have hq : IsLocalHomeomorph (QuotientAddGroup.mk : (κ → ℝ) → T) :=
    ((afI κ).toAddSubgroup.isAddQuotientCoveringMap_of_comm
      DiscreteTopology.isDiscrete).isCoveringMap.isLocalHomeomorph
  obtain ⟨q, aWh, abR⟩ := hq (fun _ : κ => (256 : ℝ))
  let shift := (ContinuousAffineEquiv.constVAdd ℝ (κ → ℝ)
    (fun _ => (256 : ℝ))).toHomeomorph
  let Q := shift.transOpenPartialHomeomorph q
  have hQ0 : (0 : κ → ℝ) ∈ Q.source := by
    change (fun _ : κ => (256 : ℝ)) + 0 ∈ q.source
    simpa only [add_zero] using aWh
  have hp : Q 0 = bKt κ := by
    change q ((fun _ : κ => (256 : ℝ)) + 0) =
      QuotientAddGroup.mk (fun _ : κ => (256 : ℝ))
    rw [add_zero]
    exact congrFun abR.symm _
  have hfin : 2 < Module.finrank ℝ ((ι → ℝ) × (κ → ℝ)) := by
    simp only [Module.finrank_prod, Module.finrank_pi]
    omega
  refine ⟨abLo Q hQ0 hfin ha ha1 j hj
    (by simpa only [hp] using dui), ?_⟩
  let S : Set W := sphere (0 : ι → ℝ) 1 ×ˢ univ
  have hS : Qf S := (isCompact_sphere (0 : ι → ℝ) 1).prod isCompact_univ
  have hSU : S ⊆ (U : Set W) := by
    intro z hz
    have hnorm : ‖z.1‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
    rw [hU]
    exact Or.inr ⟨⟨by simpa only [hnorm] using ha1, by simpa only [hnorm] using hb⟩,
      mem_univ _⟩
  have cW : frontier R = (Subtype.val : U → W) ⁻¹' S := by
    have hopen : IsOpenMap (Subtype.val : U → W) := U.isOpen.isOpenMap_subtype_val
    have heq := hopen.preimage_frontier_eq_frontier_preimage
      (continuous_subtype_val : Qh (Subtype.val : U → W)) (p7 ι κ L)
    have hHS : frontier (p7 ι κ L) = S := by
      simp only [p7, frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero]
      rfl
    exact heq.symm.trans (congrArg (fun s => (Subtype.val : U → W) ⁻¹' s) hHS)
  rw [cW]
  exact Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hS
    (fun z hz => ⟨⟨z, hSU hz⟩, rfl⟩)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
def bwH (E : Type*)
    [Qc E] [Qg ℝ E] (J : Finset (Fin 3)) : Prop :=
  ∀ e : Qa (Fin 3 → ℝ) E,
    ap1 J ⊆ e.source →
    ∀ N : Set (Fin 3 → ℝ), IsOpen N → frontier (ap1 J) ⊆ N →
      k7 e (e.source ∩ N) →
      ∃ A : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ),
        fF (e ∘ A) (closedBall (0 : Fin 3 → ℝ) 1) ∧
        Nonempty (ContinuousMap.HomotopyWith
          (ContinuousMap.id (Fin 3 → ℝ)) ⟨A, A.continuous⟩
          (fun f => IsHomeomorph f ∧ (∀ x, 2 ≤ ‖x‖ → f x = x) ∧
            ∀ x ∈ (ap1 J)ᶜ ∪ frontier (ap1 J), f x = x))
theorem abL7
    {E : Type*} [Qc E] [Qg ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 3)
    (base : m5Q E)
    (gck : bwH E ∅)
    (gcl : ∀ J : Finset (Fin 3), J.card = 1 → bwH E J)
    (gcm : ∀ J : Finset (Fin 3), J.card = 2 → bwH E J) :
    ∀ J : Finset (Fin 3), bwH E J := by
  intro J
  classical
  have hcard : J.card ≤ 3 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card (Finset.subset_univ J)
  by_cases h0 : J.card = 0
  · have hJ := Finset.card_eq_zero.mp h0
    subst J
    exact gck
  by_cases h1 : J.card = 1
  · exact gcl J h1
  by_cases h2 : J.card = 2
  · exact gcm J h2
  have h3 : J = Finset.univ :=
    Finset.eq_univ_of_card J (by simpa using (show J.card = 3 by omega))
  subst J
  have aAA : ap1 (Finset.univ : Finset (Fin 3)) =
      closedBall (0 : Fin 3 → ℝ) 1 := by
    ext x
    simp only [ap1, mem_ofPred_eq, Finset.mem_univ, forall_true_left,
      mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Real.norm_eq_abs]
  intro e hsource N _ cW hPL
  rw [aAA] at hsource cW
  have fq : sphere (0 : Fin 3 → ℝ) 1 ⊆ e.source ∩ N := by
    intro x hx
    refine ⟨hsource (sphere_subset_closedBall hx), ?_⟩
    exact cW ((frontier_closedBall _ one_ne_zero).symm.subset hx)
  obtain ⟨_, _, _, A, _, hA, _, ⟨H⟩⟩ :=
    abL8
      hdim base e hsource hPL fq
  refine ⟨A, hA, ⟨{ H.toHomotopy with prop' := ?_ }⟩⟩
  intro t
  refine ⟨(H.prop t).1, fun x hx => (H.prop t).2 x (by linarith), ?_⟩
  intro x hx
  apply (H.prop t).2 x
  rw [aAA, frontier_closedBall _ one_ne_zero] at hx
  rcases hx with hx | hx
  · exact (not_le.mp (by simpa only [mem_compl_iff, mem_closedBall_zero_iff] using hx)).le
  · exact le_of_eq (mem_sphere_zero_iff_norm.mp hx).symm
end PoincareMT.aY
end
section
open Set Geometry aoI
namespace PoincareMT.aY
variable {E : Type*} [Qc E] [Qg ℝ E]
  [FiniteDimensional ℝ E]
theorem rk9 (hdim : Module.finrank ℝ E = 3) :
    m5Q E := by
  classical
  intro C hC a3t _hne J hJ hJC W ajv _hfinite hzero hWC oq
  obtain ⟨e, he⟩ := oq
  have kF : Qf (aqr 1) := cMf (Or.inl rfl)
  have iZo : Convex ℝ (aqr 1) := by
    rw [cMe]
    simp only [ofPred_forall]
    exact convex_iInter fun i => (convex_Iic 0).affine_preimage (ci2 1 i)
  have m7l : (interior (aqr 1)).Nonempty := c43 (Or.inl rfl)
  have m7m : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = 3 := by simp
  obtain ⟨K, hK, hKS, _, hpure, k9, abz⟩ :=
    he.m6w kF iZo m7l m7m W.height
  let eK : K.space ≃ₜ frontier (aqr 1) := (Homeomorph.setCongr hKS).trans e
  have heK : eK.f8 := (Homeomorph.cD4 hKS K hK rfl).trans he
  have hKC : K.space ⊆ interior C := hKS.symm ▸ hWC
  have hpres : ∀ c, aP9 (K.space ∩ {x | W.height x = c}) 0 := by
    intro c
    simpa only [hKS, hzero c] using W.presentation c
  have abSp : ∀ x ∈ K.space,
      x ∈ closure ((K.space ∩ {y | W.height y = W.height x}) \ {x}) →
        x ∈ closure (K.space ∩ {y | W.height y < W.height x}) ∧
          x ∈ closure (K.space ∩ {y | W.height x < W.height y}) := by
    simpa only [hKS, aIv.bwY] using ajv
  obtain ⟨B, p, q, gcq, abSq, hp, hq, hpq, a34, c3m, hBmax,
      _, abSr, abSs, _⟩ :=
    K.abOU hK hpure k9 abz
      heK kF iZo m7l m7m W.height hpres abSp
  let A : E →ᵃ[ℝ] ℝ := B - AffineMap.const ℝ E (B p)
  have hAx (x : E) : A x = B x - B p := rfl
  have fxU : A.linear ≠ 0 := by simpa [A] using gcq
  have abSt : InjOn A K.vertices := by
    intro x hx y hy hxy
    apply abSq hx hy
    exact sub_left_inj.mp (show B x - B p = B y - B p from hxy)
  have hpA : A p = 0 := by rw [hAx, sub_self]
  have hqA : 0 < A q := by rw [hAx]; exact sub_pos.mpr hpq
  have hmin (x : E) (hx : x ∈ K.space) : 0 ≤ A x := by
    rw [hAx]
    exact sub_nonneg.mpr (a34 x hx).1
  have hmax (x : E) (hx : x ∈ K.space) : A x ≤ A q := by
    rw [hAx, hAx]
    exact sub_le_sub_right (a34 x hx).2 _
  have abSu : K.space ∩ {x | A x = 0} = {p} := by
    simpa only [hAx, sub_eq_zero] using c3m
  have iX8 : K.space ∩ {x | A x = A q} = {q} := by
    simpa only [hAx, sub_left_inj] using hBmax
  have bYG : ∀ c ∈ Ioo (0 : ℝ) (A q), ∃ (n : ℕ) (P : Polygon E (n + 3)),
      P.vH ∧ Function.Injective P ∧
        P.boundary ℝ = K.space ∩ {x | A x = c} := by
    intro c hc
    have hcB : c + B p ∈ Ioo (B p) (B q) := by
      constructor <;> linarith [hc.1, hc.2, hAx q]
    obtain ⟨n, P, hPi, hPe, hPs⟩ := abSr (c + B p) hcB
    refine ⟨n, P, hPe, hPi, hPs.trans ?_⟩
    apply congrArg (fun T : Set E => K.space ∩ T)
    ext x
    change B x = c + B p ↔ A x = c
    rw [hAx]
    constructor <;> intro hx <;> linarith
  obtain ⟨disks, a5d⟩ :=
    a3B.abFN hdim A fxU bYG
  have hlocal : ∀ c ∈ Ioo (0 : ℝ) (A q), ∃ ε : ℝ, 0 < ε ∧
      ∀ u v : ℝ, u ∈ Ioo (0 : ℝ) (A q) → v ∈ Ioo (0 : ℝ) (A q) →
        |u - c| ≤ ε → |v - c| ≤ ε → u ≤ v →
          a3B.bHe K.space C (disks u) A u →
            a3B.bHe K.space C (disks v) A v := by
    intro c hc
    obtain ⟨n, P, hP, hPi, hPs⟩ := bYG c hc
    have abSv : ∀ x ∈ K.space, A x = c →
        x ∈ closure (K.space ∩ {y | A y < c}) ∧
          x ∈ closure (K.space ∩ {y | c < A y}) := by
      intro x hx hxc
      have a1i : B p < B x := by linarith [hc.1, hAx x]
      have bn4 : B x < B q := by linarith [hc.2, hAx x, hAx q]
      have km9 := abSs x hx a1i bn4
      have nW : K.space ∩ {y | A y < c} = K.space ∩ {y | B y < B x} := by
        ext y
        change y ∈ K.space ∧ A y < c ↔ y ∈ K.space ∧ B y < B x
        rw [← hxc, hAx, hAx, sub_lt_sub_iff_right]
      have tW : K.space ∩ {y | c < A y} = K.space ∩ {y | B x < B y} := by
        ext y
        change y ∈ K.space ∧ c < A y ↔ y ∈ K.space ∧ B x < B y
        rw [← hxc, hAx, hAx, sub_lt_sub_iff_right]
      exact ⟨nW.symm ▸ km9.1, tW.symm ▸ km9.2⟩
    let eta : ℝ := min c (A q - c) / 2
    have jh : 0 < eta := half_pos (lt_min hc.1 (sub_pos.mpr hc.2))
    obtain ⟨N, Q, r, tau, T, G, hQ, hQi, hQs, hr, kB,
      hG, bgb, e4h, cUC, sW⟩ :=
      a3B.abHK K hK hpure k9 abz hdim
        A fxU abSt c P hP hPi hPs abSv
        (a5d c hc).1 (a5d c hc).2.1 jh
    have abSw : ∀ t ∈ Icc (-tau) tau,
        c8 (ℝ × ℝ) (disks (c + t)) (K.space ∩ {y | A y = c + t}) ∧
          disks (c + t) ⊆ {y | A y = c + t} := by
      intro t ht
      have afAs : 2 * tau < min c (A q - c) := by
        dsimp only [eta] at kB
        linarith [kB.2]
      have hct : c + t ∈ Ioo (0 : ℝ) (A q) := by
        constructor <;> nlinarith [ht.1, ht.2, min_le_left c (A q - c),
          min_le_right c (A q - c)]
      exact ⟨(a5d (c + t) hct).1, (a5d (c + t) hct).2.1⟩
    obtain ⟨δ, hδ, _, hstep⟩ :=
      a3B.abIp hdim a3t hKC
        A fxU Q hQ hQi hQs hr.1 kB.1 G hG bgb e4h cUC sW
        disks abSw
    exact ⟨δ, hδ, fun u v _ _ => hstep u v⟩
  have aMn := a3B.abEF
    heK kF iZo m7l m7m hdim J hJ hC a3t hJC hKC A fxU
      (K.vertices_subset_space hp) (K.vertices_subset_space hq) hpA hqA hmin hmax
      abSu iX8 disks (fun c hc => (a5d c hc).1)
      (fun c hc => (a5d c hc).2.1) hlocal
  exact hKS ▸ aMn
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
noncomputable def cLf : ZMod 0 →+* ℝ := ZMod.castHom (dvd_refl 0) ℝ
@[instance_reducible]
noncomputable def mzp : MulAction (Qe 0) e8 where
  smul g p := match g with
    | .r n => (p.1, p.2 + cLf n)
    | .sr n => (-p.1, -cLf n - p.2)
  one_smul p := by
    change (p.1, p.2 + cLf 0) = p
    simp
  mul_smul g h p := by
    cases g with
    | r n =>
      cases h with
      | r m =>
        change (p.1, p.2 + cLf (n + m)) =
          (p.1, p.2 + cLf m + cLf n)
        congr 1
        rw [map_add]
        ring
      | sr m =>
        change (-p.1, -cLf (m - n) - p.2) =
          (-p.1, -cLf m - p.2 + cLf n)
        congr 1
        rw [map_sub]
        ring
    | sr n =>
      cases h with
      | r m =>
        change (-p.1, -cLf (n + m) - p.2) =
          (-p.1, -cLf n - (p.2 + cLf m))
        congr 1
        rw [map_add]
        ring
      | sr m =>
        change (p.1, p.2 + cLf (m - n)) =
          (- -p.1, -cLf n - (-cLf m - p.2))
        rw [neg_neg]
        congr 1
        rw [map_sub]
        ring
attribute [local instance] mzp
theorem qEu (n : ℤ) (p : e8) :
    (DihedralGroup.r (n : ZMod 0) : Qe 0) • p = cUK n p := rfl
theorem qEv (n : ℤ) (p : e8) :
    (DihedralGroup.sr (n : ZMod 0) : Qe 0) • p = bYs (-n) p := by
  apply Prod.ext
  · rfl
  · change -(n : ℝ) - p.2 = ((-n : ℤ) : ℝ) - p.2
    rw [Int.cast_neg]
instance afwY : ContinuousConstSMul (Qe 0) e8 where
  continuous_const_smul g := by
    cases g with
    | r n => exact continuous_fst.prodMk (continuous_snd.add continuous_const)
    | sr n =>
      exact (continuous_neg.comp continuous_fst).prodMk (continuous_const.sub continuous_snd)
theorem z7f (g : Qe 0) (p : e8)
    (h : g • p = p) : g = 1 := by
  cases g with
  | r n =>
    have ht := congrArg Prod.snd h
    change p.2 + cLf n = p.2 at ht
    have hn : n = 0 := (ZMod.castHom_injective ℝ)
      (show cLf n = cLf 0 by rw [map_zero]; linarith)
    simpa only [hn] using (DihedralGroup.r_zero (n := 0))
  | sr n =>
    have hz := congrArg Prod.fst h
    change -p.1 = p.1 at hz
    have hpair : (-p.1, -(0 : ℝ)) = (p.1, (0 : ℝ)) := by simp only [hz, neg_zero]
    exact False.elim (z7g (p.1, 0) hpair)
theorem z7h
    {Q : l5.{u}} (q : e8 → Q.carrier)
    (hq : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ q)
    (hsurj : Function.Surjective q)
    (hfibers : ∀ x y, q x = q y ↔
      ∃ n : ℤ, x = cUK n y ∨ x = bYs n y) :
    IsQuotientCoveringMap q (Qe 0) := by
  have amZ (x y : e8) : q x = q y ↔ x ∈ MulAction.orbit (Qe 0) y := by
    rw [hfibers]
    constructor
    · rintro ⟨n, h | h⟩
      · exact ⟨DihedralGroup.r (n : ZMod 0), (qEu n y).trans h.symm⟩
      · refine ⟨DihedralGroup.sr ((-n : ℤ) : ZMod 0), ?_⟩
        have he : bYs (- -n) y = bYs n y := by
          rw [neg_neg]
        exact (qEv (-n) y).trans (he.trans h.symm)
    · rintro ⟨g, hg⟩
      cases g with
      | r n =>
        obtain ⟨m, rfl⟩ := ZMod.intCast_surjective n
        exact ⟨m, Or.inl (hg.symm.trans (qEu m y))⟩
      | sr n =>
        obtain ⟨m, rfl⟩ := ZMod.intCast_surjective n
        exact ⟨-m, Or.inr (hg.symm.trans (qEv m y))⟩
  refine {
    toIsQuotientMap :=
      hq.isLocalHomeomorph.isOpenMap.isQuotientMap hq.contMDiff.continuous hsurj
    apply_eq_iff_mem_orbit := amZ _ _
    disjoint := ?_ }
  intro p
  let h := hq p
  refine ⟨h.localInverse.target, h.localInverse.open_target.mem_nhds h.localInverse_mem_target, ?_⟩
  intro g hg
  obtain ⟨x, ⟨y, hy, rfl⟩, hx⟩ := hg
  have he : q (g • y) = q y := (amZ _ _).mpr ⟨g, rfl⟩
  apply z7f g y
  calc
    g • y = h.localInverse (q (g • y)) := (h.localInverse_left_inv hx).symm
    _ = h.localInverse (q y) := congrArg h.localInverse he
    _ = y := h.localInverse_left_inv hy
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38.dHt
variable {F : kW.{u}} {T : ℝ} {hT : T ∈ F.lG}
  [Nonempty (F.slice T).carrier] {P : ∀ i, auV F T hT i}
  (H : dHt F T hT P)
theorem aai9 (J : Finset (Fin (F.event T hT).w6))
    (hJ : (J : Set (Fin (F.event T hT).w6)) ⊆ H.fso) :
    Relation.ReflTransGen bhQ
      (aN5 F T hT P Set.univ)
      (aN5 F T hT P (J : Set (Fin (F.event T hT).w6))ᶜ) := by
  classical
  revert hJ
  refine Finset.induction_on J ?_ ?_
  · intro _
    simp only [Finset.coe_empty, Set.compl_empty]
    exact .refl
  · intro i J hi ih hJ
    have hJ' : (J : Set (Fin (F.event T hT).w6)) ⊆ H.fso :=
      fun j hj => hJ (Finset.mem_insert_of_mem hj)
    have aeH := ih hJ'
    let R : Set (Fin (F.event T hT).w6) := (J : Set _)ᶜ
    let S : Set (Fin (F.event T hT).w6) := (↑(insert i J) : Set _)ᶜ
    have hiS : i ∉ S := by simp [S]
    have bVI : insert i S = R := by
      ext j
      by_cases hji : j = i
      · subst j
        simp [R, hi]
      · simp [R, S, hji]
    obtain ⟨e, rfl⟩ := hJ (Finset.mem_insert_self i J)
    have hR : Rᶜ ⊆ H.fso := by
      simpa only [R, compl_compl] using hJ'
    have j8 : (insert (H.coG e) S)ᶜ ⊆ H.fso := by
      rw [bVI]
      exact hR
    have akf := H.aai8 e (insert (H.coG e) S)
      (Set.mem_insert _ _) j8
    have hstep := aaja F T hT P S (H.coG e) hiS akf
    rw [bVI] at hstep
    exact Relation.ReflTransGen.tail aeH hstep
theorem z9d :
    Relation.ReflTransGen bhQ
      (aN5 F T hT P Set.univ)
      (aN5 F T hT P H.fr6) := by
  classical
  have h := H.aai9 H.fso.toFinset (by simp)
  simpa only [Set.coe_toFinset, fr6] using h
end PoincareMT.M38.dHt
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
open Poincare.Topology
variable (L : cZ ≃L[ℝ] cZ)
  (R : Qb ℝ (Fin 4) ≃ₗᵢ[ℝ] Qb ℝ (Fin 4))
theorem aaeM (z : aZ) (x : cZ) :
    coz.{u} R (z, 0) ≠ ciA R x := by
  intro h
  have hzero : (aOF (z, 0)).val 0 = 0 := by
    change ‖ciD (z, 0)‖⁻¹ * 0 = 0
    exact mul_zero _
  have hx := kaT x
  rcases (mBk R _ _).mp h with he | he
  · have hh := congrArg (fun a : vG => a.val 0) he
    rw [hzero] at hh
    linarith
  · have hh := congrArg (fun a : vG => a.val 0) he
    change (aOF (z, 0)).val 0 = -(dfN x).val 0 at hh
    rw [hzero] at hh
    linarith
theorem qIL (z : aZ) {t : ℝ} (ht : t ≠ 0) :
    dXe.{u} L R (z, t) = ciA R (L (t⁻¹ • z.val)) := by
  rcases lt_or_gt_of_ne ht with ht | ht
  · have he : dXe.{u} L R (z, t) =
        dXe L R (-z, -t) :=
      (qIp L R _ _).mpr (Or.inr (by simp))
    rw [he, mBb L R (-z) (neg_pos.mpr ht)]
    change ciA R (L ((-t)⁻¹ • -z.val)) = _
    rw [inv_neg, neg_smul, smul_neg, neg_neg]
  · exact mBb L R z ht
theorem aaeN (p : e8) :
    dXe.{u} L R p ∈
        (fun x => ciA R (L x)) '' Metric.closedBall 0 1 ↔
      1 ≤ |p.2| := by
  constructor
  · rintro ⟨x, hx, he⟩
    have ht : p.2 ≠ 0 := by
      intro ht
      have hp : p = (p.1, (0 : ℝ)) := Prod.ext rfl ht
      rw [hp] at he
      change ciA R (L x) =
        coz R (a4P L p.1, 0 / ‖L p.1.val‖) at he
      rw [zero_div] at he
      exact aaeM R _ _ he.symm
    have oA := qIL.{u} L R p.1 ht
    change dXe L R p = _ at oA
    have heq : x = p.2⁻¹ • p.1.val :=
      L.injective ((qIK R) (he.trans oA))
    have hn : |p.2|⁻¹ ≤ 1 := by
      rw [heq] at hx
      simpa only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, norm_eq_of_mem_sphere, mul_one] using hx
    exact (inv_le_one₀ (abs_pos.mpr ht)).mp hn
  · intro ht
    have hpos : 0 < |p.2| := zero_lt_one.trans_le ht
    have hne : p.2 ≠ 0 := abs_pos.mp hpos
    refine ⟨p.2⁻¹ • p.1.val, ?_, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, norm_eq_of_mem_sphere, mul_one] using (inv_le_one₀ hpos).mpr ht
    · exact (qIL L R p.1 hne).symm
theorem aaeo (B : ahm aTR.{u}) :
    ∃ q : e8 → aTR.{u}.carrier,
      Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ q ∧
      (∀ x y, q x = q y ↔ x = y ∨ x = (-y.1, -y.2)) ∧
      range q = {B.map 0}ᶜ ∧
      (∀ p, q p ∈ B.closedBall ↔ 1 ≤ |p.2|) ∧
      q '' (univ ×ˢ Ioo (-1 : ℝ) 1) = B.closedBallᶜ ∧
      ∀ (z : aZ) (r : ℝ), 0 < r → r ≤ 5 / 4 → q (z, r⁻¹) = B.map (r • z.val) := by
  obtain ⟨R, C, hC, hcenter⟩ := aaeH (B.map 0)
  obtain ⟨e, L, b, _, hb, _, he, _, _⟩ := mzH B C
    ⟨0, by simp, hcenter⟩
  have hc0 : C.inverse (B.map 0) = 0 := by
    rw [← hcenter]
    exact C.tA (by simp)
  let S : cZ ≃L[ℝ] cZ :=
    ((LinearEquiv.smulOfNeZero ℝ cZ b hb.ne').toContinuousLinearEquiv).trans L
  have hES (x : cZ) (hx : ‖x‖ ≤ 5 / 4) :
      e (B.map x) = ciA R (S x) := by
    rw [he x hx, hc0, zero_add, hC]
    rfl
  have he0 : e (B.map 0) = ciA R 0 := by
    simpa only [map_zero] using hES 0 (by norm_num)
  let f := dXe.{u} S R
  let q := e.symm ∘ f
  have hq : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ q := fun p =>
    (aadX S R p).comp
      (𝓡 3) aTR.carrier (e.symm.isLocalDiffeomorph _)
  have hball : e '' B.closedBall =
      (fun x => ciA R (S x)) '' Metric.closedBall 0 1 := by
    rw [ahm.closedBall, ← image_comp]
    apply image_congr
    intro x hx
    exact hES x (by have := Metric.mem_closedBall.mp hx; rw [dist_zero_right] at this; linarith)
  have hmem (p : e8) : q p ∈ B.closedBall ↔ 1 ≤ |p.2| := by
    have h₁ : q p ∈ B.closedBall ↔ f p ∈ e '' B.closedBall := by
      constructor
      · intro hp
        exact ⟨q p, hp, e.apply_symm_apply (f p)⟩
      · rintro ⟨x, hx, heq⟩
        have hqx : q p = x := (congrArg e.symm heq).symm.trans (e.symm_apply_apply x)
        exact hqx.symm ▸ hx
    rw [h₁, hball]
    exact aaeN S R p
  have hrange : range q = {B.map 0}ᶜ := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩ hy
      have hp : f p ∈ ({ciA R 0}ᶜ : Set aTR.{u}.carrier) :=
        (qIr S R).subset (mem_range_self p)
      apply hp
      have hh := congrArg e hy
      change e (e.symm (f p)) = e (B.map 0) at hh
      rwa [e.apply_symm_apply, he0] at hh
    · intro hy
      have hey : e y ≠ ciA R 0 := by
        rw [← he0]
        exact fun h => hy (e.injective h)
      obtain ⟨p, hp⟩ := (qIr S R).superset hey
      exact ⟨p, (congrArg e.symm hp).trans (e.symm_apply_apply y)⟩
  refine ⟨q, hq, ?_, hrange, hmem, ?_, ?_⟩
  · intro x y
    have hinj : Function.Injective (e.symm : aTR.carrier → aTR.carrier) :=
      e.symm.injective
    exact hinj.eq_iff.trans (qIp S R x y)
  · apply subset_antisymm
    · rintro _ ⟨p, hp, rfl⟩ hB
      exact (not_le.mpr (abs_lt.mpr hp.2)) ((hmem p).mp hB)
    · intro y hy
      have hy0 : y ≠ B.map 0 := by
        intro hy0
        apply hy
        rw [hy0]
        exact mem_image_of_mem B.map (by simp)
      obtain ⟨p, rfl⟩ := hrange.superset hy0
      exact ⟨p, ⟨mem_univ _, abs_lt.mp (lt_of_not_ge (fun hp => hy ((hmem p).mpr hp)))⟩, rfl⟩
  · intro z r hr ck0
    change e.symm (dXe S R (z, r⁻¹)) = B.map (r • z.val)
    rw [mBb S R z (inv_pos.mpr hr), inv_inv, ← hES]
    · exact e.symm_apply_apply _
    · simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere, mul_one] using ck0
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
private instance cDL : Fact (Module.finrank ℝ cZ = 2 + 1) := ⟨by simp⟩
noncomputable def dHq (n : ℤ) :
    Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      e8 e8 ∞ where
  toFun p := (p.1, p.2 - (n : ℝ) / 2)
  invFun p := (p.1, p.2 + (n : ℝ) / 2)
  left_inv _p := Prod.ext rfl (sub_add_cancel _ _)
  right_inv _p := Prod.ext rfl (add_sub_cancel_right _ _)
  contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_snd.sub contMDiff_const)
  contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_snd.add contMDiff_const)
theorem aagC (n : ℤ) (p : e8) :
    dHq n (bYs n p) =
      (-(dHq n p).1, -(dHq n p).2) := by
  apply Prod.ext
  · rfl
  · change (n : ℝ) - p.2 - (n : ℝ) / 2 = -(p.2 - (n : ℝ) / 2)
    ring
theorem aagD
    (L : Qb ℝ (Fin 4) ≃ₗᵢ[ℝ] Qb ℝ (Fin 4))
    (n : ℤ) (x y : e8) :
    coz.{u} L (dHq n x) =
        coz L (dHq n y) ↔
      x = y ∨ x = bYs n y := by
  have hinj : Function.Injective (dHq n) :=
    (dHq n).injective
  rw [qIq, ← aagC,
    hinj.eq_iff, hinj.eq_iff]
theorem aagE
    {Q : l5.{u}}
    (q : e8 → Q.carrier)
    (hq : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ q)
    (L : Qb ℝ (Fin 4) ≃ₗᵢ[ℝ] Qb ℝ (Fin 4))
    (n : ℤ) {C : Set e8} (hC : IsOpen C)
    (hfibers : ∀ x ∈ C, ∀ y ∈ C, q x = q y ↔ x = y ∨ x = bYs n y) :
    ∃ e : PartialDiffeomorph (𝓡 3) (𝓡 3) Q.carrier aTR.{u}.carrier ∞,
      e.source = q '' C ∧
      e.target = (coz L ∘ dHq n) '' C ∧
      ∀ x ∈ C, e (q x) = coz L (dHq n x) := by
  let : Nonempty e8 := ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, 0)⟩
  let f := coz.{u} L ∘ dHq n
  have hf : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f := fun x =>
    ((dHq n).isLocalDiffeomorph x).comp
      (𝓡 3) aTR.carrier (iKq L _)
  exact aadN ((𝓡 2).prod 𝓘(ℝ, ℝ)) q f hq hf hC
    (fun x hx y hy => (hfibers x hx y hy).trans (aagD L n x y).symm)
theorem z8K
    {Q : l5.{u}}
    (q : e8 → Q.carrier)
    (hq : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ q)
    (L : Qb ℝ (Fin 4) ≃ₗᵢ[ℝ] Qb ℝ (Fin 4))
    (n : ℤ) {U : Set Q.carrier} (hU : IsOpen U) (a : e8)
    {K : Set Q.carrier} (hK : IsPreconnected K) (hKU : K ⊆ U) (hKa : q a ∈ K)
    (hcompact : Qf (closure (connectedComponentIn (q ⁻¹' U) a)))
    (hfibers : ∀ x ∈ connectedComponentIn (q ⁻¹' U) a,
      ∀ y ∈ connectedComponentIn (q ⁻¹' U) a,
        q x = q y ↔ x = y ∨ x = bYs n y) :
    ∃ e : PartialDiffeomorph (𝓡 3) (𝓡 3) Q.carrier aTR.{u}.carrier ∞,
      e.source = q '' connectedComponentIn (q ⁻¹' U) a ∧ K ⊆ e.source ∧
      ∀ x ∈ connectedComponentIn (q ⁻¹' U) a,
        e (q x) = coz L (dHq n x) := by
  let : LocallyConnectedSpace aZ :=
    ChartedSpace.locallyConnectedSpace (Qb ℝ (Fin 2)) aZ
  have hC : IsOpen (connectedComponentIn (q ⁻¹' U) a) :=
    (hU.preimage hq.contMDiff.continuous).connectedComponentIn
  obtain ⟨e, hes, _, he⟩ := aagE q hq L n hC hfibers
  refine ⟨e, hes, ?_, he⟩
  rw [hes]
  exact mz0 q hq.contMDiff.continuous
    hq.isLocalHomeomorph.isOpenMap hU (hKU hKa) hcompact hK hKU hKa
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38.dHt
variable {F : kW.{u}} {T : ℝ} {hT : T ∈ F.lG}
  [Nonempty (F.slice T).carrier] {P : ∀ i, auV F T hT i}
  (H : dHt F T hT P)
  (S : Set (Fin (F.event T hT).w6)) (hS : S ⊆ H.fr6)
include hS
theorem aaaf (e : H.graph.edgeSet) : H.coG e ∉ S :=
  fun hi => hS hi (Set.mem_range_self e)
theorem aaag {x y : dsJ F T hT}
    (hxy : H.graph.Adj x y) :
    dsL F T hT P S x = dsL F T hT P S y := by
  let e : H.graph.edgeSet := ⟨s(x, y), hxy⟩
  have hi : H.coG e ∉ S := H.aaaf S hS e
  have h := z9M F T hT P S (H.coG e) hi
  have ace := H.aaah hxy
  rcases ace with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact (congrArg (dsL F T hT P S) hx).trans
      (h.trans (congrArg (dsL F T hT P S) hy).symm)
  · exact (congrArg (dsL F T hT P S) hx).trans
      (h.symm.trans (congrArg (dsL F T hT P S) hy).symm)
theorem aaai {x y : dsJ F T hT}
    (p : H.graph.Walk x y) :
    dsL F T hT P S x = dsL F T hT P S y := by
  induction p with
  | nil => rfl
  | cons hxy p ih => exact (H.aaag S hS hxy).trans ih
theorem aaaj (i : S) :
    ConnectedComponents.mk ((bYv F T hT P S (i, false)).map 0) =
      ConnectedComponents.mk ((bYv F T hT P S (i, true)).map 0) := by
  rw [qF2, qF2]
  obtain ⟨p, _⟩ := H.aaak i.val
  exact H.aaai S hS p
theorem z9e (i : Fin (F.event T hT).w6)
    (hi : i ∈ H.fr6) :
    ConnectedComponents.mk ((aMa F T hT P S i false).map 0) =
      ConnectedComponents.mk ((aMa F T hT P S i true).map 0) := by
  have hsub : insert i S ⊆ H.fr6 := Set.insert_subset hi hS
  exact H.aaaj (insert i S) hsub ⟨i, Set.mem_insert i S⟩
end PoincareMT.M38.dHt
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
  (i : Fin (F.event T hT).w6) (hi : i ∉ S)
theorem qKW (positive : Bool) (z : aZ)
    (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (cDS F T hT P S i).inverse
      (bQF F T hT P S i hi (bpn positive (z, s))) =
        (aMa F T hT P S i positive).map (a02 (z, s)) := by
  rw [iLS F T hT P S i hi positive z s hs]
  apply (cDS F T hT P S i).tA
  have hnorm := eA5 (z := (z, s)) ⟨Set.mem_univ _, hs⟩
  let x : auW := ⟨a02 (z, s), by
    simpa only [auW, TopologicalSpace.Opens.mem_mk, Metric.mem_ball, dist_zero_right]
      using hnorm.2⟩
  exact iLx F T hT P S (insert i S) (Set.subset_insert i S)
    (⟨i, Set.mem_insert i S⟩, positive) x hnorm.1
variable (C : ahm (aN5 F T hT P (insert i S)))
include hi in
theorem qKX (positive : Bool)
    (hB : (aMa F T hT P S i positive).map '' Metric.closedBall 0 (5 / 4) ⊆
      C.map '' Metric.ball 0 1)
    (z : aZ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    (aMa F T hT P S i positive).map (a02 (z, s)) ∈
      efO C (aMa F T hT P S i false)
        (aMa F T hT P S i true) := by
  have hs1 : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (by norm_num)⟩
  have hnorm := eA5 (z := (z, s)) ⟨Set.mem_univ _, hs1⟩
  let x : auW := ⟨a02 (z, s), by
    simpa only [auW, TopologicalSpace.Opens.mem_mk, Metric.mem_ball, dist_zero_right]
      using hnorm.2⟩
  have aLO := iLx F T hT P S (insert i S)
    (Set.subset_insert i S) (⟨i, Set.mem_insert i S⟩, positive) x hnorm.1
  have cQ : a02 (z, s) ∈ Metric.closedBall (0 : cZ) (5 / 4) := by
    simp only [Metric.mem_closedBall, dist_zero_right, a02, norm_smul,
      Real.norm_eq_abs, abs_of_pos (show 0 < 1 + s by linarith [hs.1]),
      show ‖z.val‖ = 1 by simp, mul_one]
    linarith [hs.2]
  refine ⟨?_, (eZZ F T hT P S i hi).subset aLO⟩
  exact (Set.image_mono (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 3 / 2)))
    (hB ⟨a02 (z, s), cQ, rfl⟩)
variable (p : aqG.{u}.carrier) {a b : ℝ}
  (ha : 0 < a) (ha8 : a ≤ 1 / 8) (hb : 0 < b) (hba : b < a)
include hb hba
theorem aaj3
    (hB₀ : (aMa F T hT P S i false).map '' Metric.closedBall 0 (5 / 4) ⊆
      C.map '' Metric.ball 0 1)
    (z : aZ) {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 0) :
    (coI C p).map
      ((cDS F T hT P S i).inverse
        (b7w (bQF F T hT P S i hi) b (z, s))) =
      (bNa (aMa F T hT P S i false) C p ha ha8 hB₀).map
        ((1 - (b / a) * s) • z.val) := by
  have hb1 : b < 1 := by linarith
  have hbs : b * s ∈ Set.Ioo (-1 : ℝ) 0 :=
    ⟨by nlinarith [mul_lt_mul_of_pos_left hs.1 hb], mul_neg_of_pos_of_neg hb hs.2⟩
  have hratio : 0 < b / a ∧ b / a < 1 :=
    ⟨div_pos hb ha, (div_lt_one ha).mpr hba⟩
  have abK : (b / a) * s ∈ Set.Ioo (-1 : ℝ) 0 :=
    ⟨by nlinarith [mul_lt_mul_of_pos_left hs.1 hratio.1],
      mul_neg_of_pos_of_neg hratio.1 hs.2⟩
  have heq : (cDS F T hT P S i).inverse
      (b7w (bQF F T hT P S i hi) b (z, s)) =
        (aMa F T hT P S i false).map ((1 - b * s) • z.val) := by
    simpa only [b7w, dW4, Bool.false_eq_true, ↓reduceIte,
      neg_neg, a02, sub_eq_add_neg] using
      qKW F T hT P S i hi false z (-(b * s))
        ⟨by linarith [hbs.2], by linarith [hbs.1]⟩
  rw [heq, aag2 (aMa F T hT P S i false)
    C p ha ha8 hB₀ z abK]
  have hcancel : a * ((b / a) * s) = b * s := by
    rw [← mul_assoc, mul_div_cancel₀ _ ha.ne']
  change (bBj p).map
      (C.inverse ((aMa F T hT P S i false).map ((1 - b * s) • z.val))) =
    (bBj p).map
      (C.inverse ((aMa F T hT P S i false).map
        ((1 - a * ((b / a) * s)) • z.val)))
  rw [hcancel]
theorem aaj4
    (hB₁ : (aMa F T hT P S i true).map '' Metric.closedBall 0 (5 / 4) ⊆
      C.map '' Metric.ball 0 1)
    (z : aZ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (coI C p).map
      ((cDS F T hT P S i).inverse
        (b7w (bQF F T hT P S i hi) b (z, s))) =
      (bNa (aMa F T hT P S i true) C p ha ha8 hB₁).map
        ((1 + (b / a) * s) • z.val) := by
  have hb1 : b < 1 := by linarith
  have hbs : b * s ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hb hs.1, by nlinarith [mul_lt_mul_of_pos_left hs.2 hb]⟩
  have hratio : 0 < b / a ∧ b / a < 1 :=
    ⟨div_pos hb ha, (div_lt_one ha).mpr hba⟩
  have abK : (b / a) * s ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hratio.1 hs.1, by nlinarith [mul_lt_mul_of_pos_left hs.2 hratio.1]⟩
  have heq : (cDS F T hT P S i).inverse
      (b7w (bQF F T hT P S i hi) b (z, s)) =
        (aMa F T hT P S i true).map ((1 + b * s) • z.val) := by
    simpa only [b7w, dW4, ↓reduceIte, a02] using
      qKW F T hT P S i hi true z (b * s) hbs
  rw [heq, aag1 (aMa F T hT P S i true)
    C p ha ha8 hB₁ z abK]
  have hcancel : a * ((b / a) * s) = b * s := by
    rw [← mul_assoc, mul_div_cancel₀ _ ha.ne']
  change (bBj p).map
      (C.inverse ((aMa F T hT P S i true).map ((1 + b * s) • z.val))) =
    (bBj p).map
      (C.inverse ((aMa F T hT P S i true).map
        ((1 + a * ((b / a) * s)) • z.val)))
  rw [hcancel]
include ha8 in
theorem aaj5
    (hB₀ : (aMa F T hT P S i false).map '' Metric.closedBall 0 (5 / 4) ⊆
      C.map '' Metric.ball 0 1)
    (hB₁ : (aMa F T hT P S i true).map '' Metric.closedBall 0 (5 / 4) ⊆
      C.map '' Metric.ball 0 1)
    (z : aZ) {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) (hs0 : s ≠ 0) :
    b7w (bQF F T hT P S i hi) b (z, s) ∈
      (cDS F T hT P S i).map ''
        efO C (aMa F T hT P S i false)
          (aMa F T hT P S i true) := by
  rcases lt_or_gt_of_ne hs0 with hneg | hpos
  · have hu : -(b * s) ∈ Set.Ioo (0 : ℝ) (1 / 4) :=
      ⟨neg_pos.mpr (mul_neg_of_pos_of_neg hb hneg),
        by nlinarith [mul_lt_mul_of_pos_left hs.1 hb]⟩
    refine ⟨(aMa F T hT P S i false).map (a02 (z, -(b * s))),
      qKX F T hT P S i hi C false hB₀ z hu, ?_⟩
    simpa only [b7w, dW4, Bool.false_eq_true, ↓reduceIte,
      neg_neg] using
      (iLS F T hT P S i hi false z (-(b * s))
        ⟨hu.1, hu.2.trans (by norm_num)⟩).symm
  · have hu : b * s ∈ Set.Ioo (0 : ℝ) (1 / 4) :=
      ⟨mul_pos hb hpos, by nlinarith [mul_lt_mul_of_pos_left hs.2 hb]⟩
    refine ⟨(aMa F T hT P S i true).map (a02 (z, b * s)),
      qKX F T hT P S i hi C true hB₁ z hu, ?_⟩
    simpa only [b7w, dW4, ↓reduceIte] using
      (iLS F T hT P S i hi true z (b * s)
        ⟨hu.1, hu.2.trans (by norm_num)⟩).symm
end PoincareMT.M38
end
section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.RiemannianMetric
theorem yEw
    {M : Type u} [TopologicalSpace M] [T3Space M]
    [ChartedSpace (Qb ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    (g : RiemannianMetric 3 M) (D : aO g)
    (hsec : D.bR0) :
    dnf (M := M) := by
  obtain ⟨O⟩ := g.tt1 D hsec
  exact lCu M O
end PoincareMT.RiemannianMetric
end
