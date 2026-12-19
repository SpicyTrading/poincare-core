/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part224
import PoincareCore.Part228
import PoincareCore.Part227
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.af4.Closing
private abbrev E3 := EuclideanSpace Real (Fin 3)
theorem qxU
    {v : E3} {b : Real} {E F Δ Λ : Set E3}
    (hEF : Disjoint E F) (hΔΛ : Disjoint Δ Λ)
    (hE : ∀ y ∈ E, inner Real v y ≤ b)
    (hF : ∀ y ∈ F, inner Real v y ≤ b)
    (hΔ : ∀ y ∈ Δ, b ≤ inner Real v y)
    (hΛ : ∀ y ∈ Λ, b ≤ inner Real v y)
    (mvE : ∀ y ∈ Δ, inner Real v y = b → y ∈ E)
    (mvF : ∀ y ∈ Λ, inner Real v y = b → y ∈ F) :
    Disjoint (E ∪ Δ) (F ∪ Λ) := by
  apply disjoint_left.mpr
  rintro y (hyE | hyΔ) (hyF | hyΛ)
  · exact disjoint_left.mp hEF hyE hyF
  · exact disjoint_left.mp hEF hyE
      (mvF y hyΛ (le_antisymm (hE y hyE) (hΛ y hyΛ)))
  · exact disjoint_left.mp hEF
      (mvE y hyΔ (le_antisymm (hF y hyF) (hΔ y hyΔ))) hyF
  · exact disjoint_left.mp hΔΛ hyΔ hyΛ
theorem zPm
    {v : E3} {b : Real} {E F Δ Λ : Set E3}
    (A B : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hA : A '' sphere (0 : E3) 1 = E ∪ Δ)
    (hB : B '' sphere (0 : E3) 1 = F ∪ Λ)
    (hEF : Disjoint E F) (hΔΛ : Disjoint Δ Λ)
    (hE : ∀ y ∈ E, inner Real v y ≤ b)
    (hF : ∀ y ∈ F, inner Real v y ≤ b)
    (hΔ : ∀ y ∈ Δ, b ≤ inner Real v y)
    (hΛ : ∀ y ∈ Λ, b ≤ inner Real v y)
    (mvE : ∀ y ∈ Δ, inner Real v y = b → y ∈ E)
    (mvF : ∀ y ∈ Λ, inner Real v y = b → y ∈ F)
    {p : E3} (hpΔ : p ∈ Δ) (hpB : p ∈ B '' ball (0 : E3) 1) :
    A '' closedBall (0 : E3) 1 ⊆ B '' ball (0 : E3) 1 := by
  apply zGB A.toHomeomorph B.toHomeomorph
  · change Disjoint (A '' sphere (0 : E3) 1) (B '' sphere (0 : E3) 1)
    rw [hA, hB]
    exact qxU hEF hΔΛ hE hF hΔ hΛ mvE mvF
  · change p ∈ A '' sphere (0 : E3) 1
    rw [hA]
    exact Or.inr hpΔ
  · exact hpB
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
namespace aAp
variable {f : S2 → E3} {v : E3} {c R : Real} (S : aAp f v c R)
private theorem qzi (q : S1) {t : Real}
    (ht : t ∈ Icc (-S.a) S.a) :
    S.T (q, t) ∉ S.ap9 '' ball (0 : E2) 1 ∪ S.apw '' ball (0 : E2) 1 := by
  have hmem : S.T (q, t) ∈ S.T '' (univ ×ˢ Icc (-S.a) S.a) :=
    mem_image_of_mem S.T ⟨mem_univ q, ht⟩
  rwa [S.f3r] at hmem
theorem qzj (q : S1) {t : Real}
    (ht : t ∈ Ioo (-S.a) S.a) :
    S.T (q, t) ∉ S.ap9 '' closedBall (0 : E2) 1 := by
  rintro ⟨x, hx, heq⟩
  have hxnot : x ∉ ball (0 : E2) 1 := by
    intro hxb
    exact S.qzi q ⟨ht.1.le, ht.2.le⟩
      (Or.inl ⟨x, hxb, heq⟩)
  have hxs : x ∈ sphere (0 : E2) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact le_antisymm (mem_closedBall_zero_iff.mp hx)
      (not_lt.mp (fun h => hxnot (mem_ball_zero_iff.mpr h)))
  have fq : S.T (q, t) ∈ range (fun q : S1 => S.T (q, -S.a)) :=
    S.eYC ▸ (show S.T (q, t) ∈ S.ap9 '' sphere (0 : E2) 1 from
      ⟨x, hxs, heq⟩)
  obtain ⟨q', heq'⟩ := fq
  have hts : (q, t) ∈ S.T.source := by
    rw [S.iG_source]
    exact ⟨mem_univ q, by linarith [ht.1, S.bgd, S.a_pos],
      by linarith [ht.2, S.bgd, S.a_pos]⟩
  have hqs : (q', -S.a) ∈ S.T.source := by
    rw [S.iG_source]
    exact ⟨mem_univ q', by linarith [S.bgd, S.a_pos],
      by linarith [S.bgd, S.a_pos]⟩
  have := congrArg Prod.snd (S.T.injOn hqs hts heq')
  exact (ne_of_lt ht.1) this
theorem qzk (q : S1) {t : Real}
    (ht : t ∈ Ioo (-S.a) S.a) :
    S.T (q, t) ∉ S.apw '' closedBall (0 : E2) 1 := by
  rintro ⟨x, hx, heq⟩
  have hxnot : x ∉ ball (0 : E2) 1 := by
    intro hxb
    exact S.qzi q ⟨ht.1.le, ht.2.le⟩
      (Or.inr ⟨x, hxb, heq⟩)
  have hxs : x ∈ sphere (0 : E2) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact le_antisymm (mem_closedBall_zero_iff.mp hx)
      (not_lt.mp (fun h => hxnot (mem_ball_zero_iff.mpr h)))
  have fq : S.T (q, t) ∈ range (fun q : S1 => S.T (q, S.a)) :=
    S.eYD ▸ (show S.T (q, t) ∈ S.apw '' sphere (0 : E2) 1 from
      ⟨x, hxs, heq⟩)
  obtain ⟨q', heq'⟩ := fq
  have hts : (q, t) ∈ S.T.source := by
    rw [S.iG_source]
    exact ⟨mem_univ q, by linarith [ht.1, S.bgd, S.a_pos],
      by linarith [ht.2, S.bgd, S.a_pos]⟩
  have hqs : (q', S.a) ∈ S.T.source := by
    rw [S.iG_source]
    exact ⟨mem_univ q', by linarith [S.bgd, S.a_pos],
      by linarith [S.bgd, S.a_pos]⟩
  have := congrArg Prod.snd (S.T.injOn hqs hts heq')
  exact (ne_of_lt ht.2) this.symm
end aAp
end Poincare.Manifold.kG
end
end
section
open Set Geometry Metric
namespace PoincareMT.aY
theorem m9V
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
    (q : C(X, Y)) {R : Set X} {a b theta : Y} (hab : a ≠ b)
    (cW : frontier R = q ⁻¹' {a, b}) (lX : theta ∈ ({a, b} : Set Y)) :
    IsOpen ((Subtype.val : frontier R → X) ⁻¹' (q ⁻¹' {theta})) := by
  have first (a b : Y) (hab : a ≠ b) (cW : frontier R = q ⁻¹' {a, b}) :
      IsOpen ((Subtype.val : frontier R → X) ⁻¹' (q ⁻¹' {a})) := by
    have heq : (Subtype.val : frontier R → X) ⁻¹' (q ⁻¹' {a}) =
        ((fun x : frontier R => q x) ⁻¹' {b})ᶜ := by
      ext x
      have hx : q x = a ∨ q x = b := by
        have hmem := cW.subset x.property
        simpa only [mem_preimage, mem_insert_iff, mem_singleton_iff] using hmem
      change q x = a ↔ q x ≠ b
      constructor
      · intro hqa hqb
        exact hab (hqa.symm.trans hqb)
      · intro hqb
        exact hx.resolve_right hqb
    rw [heq]
    exact (isClosed_singleton.preimage (q.continuous.comp continuous_subtype_val)).isOpen_compl
  rcases lX with lX | lX
  · change theta = a at lX
    subst theta
    exact first a b hab cW
  · change theta = b at lX
    subst theta
    exact first b a hab.symm (by simpa only [pair_comm] using cW)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
private instance cp3 : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
theorem ab17 {ι κ : Type*}
    (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0) :
    ∃ a ∈ Ioo ((4 * 16 : ℝ) / 4) ((4 * 16 : ℝ) / 3),
      ∃ b ∈ Ioo (2 * (4 * 16 : ℝ) / 3) (3 * (4 * 16 : ℝ) / 4),
        0 < a ∧ a < b ∧ b < 4 * 16 ∧
        let q := rG phi
        let R := q ⁻¹' AddCircle.nV (4 * 16) a b
        let S := q ⁻¹' {(a : C0), (b : C0)}
        IsCompact R ∧ j3 e R ∧ frontier R = S ∧
        IsCompact (interior R)ᶜ ∧ j3 e (interior R)ᶜ ∧
        frontier (interior R)ᶜ = S ∧
        ∀ T ∈ ({R, (interior R)ᶜ} : Set (Set X0)),
          ∀ theta ∈ ({(a : C0), (b : C0)} : Set C0),
            let M := q ⁻¹' {theta}
            ∃ hMT : M ⊆ T,
              M ⊆ frontier T ∧
              IsOpen ((Subtype.val : frontier T → X0) ⁻¹' M) ∧
              ∀ x : M,
                Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hMT) x) ∨
                  ∃ (gamma : C(Q, M)) (f : C(D, T)),
                    gamma dO.ajf = x ∧
                    (∀ z : Q, (f ⟨z, sphere_subset_closedBall z.property⟩ : X0) =
                      (gamma z : X0)) ∧
                    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
                      (dO.acZ.map gamma.continuous)) ≠ 1 := by
  obtain ⟨a, haI, b, hbI, ha, hab, hb, _, _, _, _, _,
    hR, he, cW, aec, bNG, bTn, _, _, _⟩ :=
    acbe e d hd phi jw F
  refine ⟨a, haI, b, hbI, ha, hab, hb, hR, he, cW,
    aec, bNG, bTn, ?_⟩
  intro T hT theta lX
  have gYx : frontier T = (rG phi) ⁻¹' {(a : C0), (b : C0)} := by
    rcases hT with hT | hT
    · exact hT ▸ cW
    · exact hT ▸ bTn
  have cAK : IsClosed T := by
    rcases hT with hT | hT
    · exact hT ▸ he.closed
    · exact hT ▸ bNG.closed
  have a3u : (rG phi) ⁻¹' {theta} ⊆ frontier T := by
    intro y hy
    rw [gYx]
    change rG phi y ∈ ({(a : C0), (b : C0)} : Set C0)
    change rG phi y = theta at hy
    rw [hy]
    exact lX
  have hMT := a3u.trans cAK.frontier_subset
  have bnf : (a : C0) ≠ (b : C0) := by
    intro h
    have haP : a ∈ Ico (0 : ℝ) (0 + 4 * 16) := ⟨ha.le, by linarith⟩
    have hbP : b ∈ Ico (0 : ℝ) (0 + 4 * 16) := ⟨by linarith, by linarith⟩
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico haP hbP).mp h)
  refine ⟨hMT, a3u,
    m9V (rG phi) bnf gYx lX, ?_⟩
  intro x
  rcases dO.rqu (ContinuousMap.inclusion hMT) x
    with hinj | ⟨gamma, f, hbase, hf, hnontrivial⟩
  · exact Or.inl hinj
  · exact Or.inr ⟨gamma, f, hbase, fun z => congrArg Subtype.val (hf z), hnontrivial⟩
end PoincareMT.aY
end
