/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part223
import PoincareCore.Part221
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
private theorem qzf
    (f f' : S2 → E3) (g : E2 → E3) (d e : OpenPartialHomeomorph E2 S2)
    (hds : closedBall (0 : E2) 1 ⊆ d.source)
    (hes : closedBall (0 : E2) 1 ⊆ e.source)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (dWt : d '' closedBall (0 : E2) 1 = (e '' ball (0 : E2) 1)ᶜ)
    (amm : ∀ x ∈ closedBall (0 : E2) 1, f' (d x) = g x)
    (ana : ∀ p ∈ e '' closedBall (0 : E2) 1, f' p = f p) :
    g '' sphere (0 : E2) 1 = f '' (e '' sphere (0 : E2) 1) := by
  have hde : d '' sphere (0 : E2) 1 = e '' sphere (0 : E2) 1 := by
    rw [d.bF5 hds rfl, dWt, frontier_compl,
      bBe.dcV zero_lt_one e hes he hei]
  calc
    g '' sphere (0 : E2) 1 = f' '' (d '' sphere (0 : E2) 1) := by
      rw [image_image]
      exact image_congr fun x hx => (amm x (sphere_subset_closedBall hx)).symm
    _ = f' '' (e '' sphere (0 : E2) 1) := by rw [hde]
    _ = f '' (e '' sphere (0 : E2) 1) := image_congr fun p hp =>
      ana p ((image_mono sphere_subset_closedBall) hp)
namespace aAp
variable {f : S2 → E3} {v : E3} {c R : Real} (S : aAp f v c R)
theorem zTW :
    S.aKt '' sphere (0 : E2) 1 =
      range (fun q : S1 => (c - S.a) • v + (S.γ q : E3)) := by
  rw [qzf (fun p => S.D (f p)) S.ayM S.aKt S.aWH S.ap9
    S.eYE S.cDi S.gN9 S.gOb
    S.ez0 S.dsd S.cKX, S.eYC, ← range_comp]
  apply congrArg range
  funext q
  change S.D (f (S.T (q, -S.a))) = (c - S.a) • v + (S.γ q : E3)
  rw [sub_eq_add_neg]
  exact S.cylinder q (-S.a)
    ⟨by linarith [S.bgd, S.a_pos], by linarith [S.ε_pos, S.a_pos]⟩
theorem zTX :
    S.aKs '' sphere (0 : E2) 1 =
      range (fun q : S1 => (c + S.a) • v + (S.γ q : E3)) := by
  rw [qzf (fun p => S.D (f p)) S.ay8 S.aKs S.aWI S.apw
    S.eYF S.cDj S.gOa S.gOc
    S.ez1 S.dsf S.cKY, S.eYD, ← range_comp]
  apply congrArg range
  funext q
  exact S.cylinder q S.a
    ⟨by linarith [S.ε_pos, S.a_pos], by linarith [S.bgd, S.a_pos]⟩
end aAp
end Poincare.Manifold.kG
end
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
private instance cp3 : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
theorem acbe {ι κ : Type*}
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
        IsCompact (q ⁻¹' {(a : C0)}) ∧ (q ⁻¹' {(a : C0)}).Nonempty ∧
        IsCompact (q ⁻¹' {(b : C0)}) ∧ (q ⁻¹' {(b : C0)}).Nonempty ∧
        Disjoint (q ⁻¹' {(a : C0)}) (q ⁻¹' {(b : C0)}) ∧
        IsCompact R ∧ j3 e R ∧ frontier R = S ∧
        IsCompact (interior R)ᶜ ∧ j3 e (interior R)ᶜ ∧
        frontier (interior R)ᶜ = S ∧
        (interior R).Nonempty ∧ (interior (interior R)ᶜ).Nonempty ∧
        ∀ c ∈ ({(a : C0), (b : C0)} : Set C0), ∀ x : X0, q x = c →
          ∃ (d0 : ℝ) (ell : V3 →ᴬ[ℝ] ℝ) (v : V3)
            (G : OpenPartialHomeomorph X0 V3),
            (d0 : C0) = c ∧ ell.contLinear v = 1 ∧
            x ∈ G.source ∧ ell (G x) = 0 ∧
            (∀ j, (e j).symm.trans G ∈ jz V3) ∧
            (∀ y ∈ G.source, q y = ((ell (G y) + d0 : ℝ) : C0)) ∧
            ∀ y ∈ G.source, q y = c ↔ ell (G y) = 0 := by
  let : CompactSpace X0 := isCompact_univ_iff.mp a09
  let q := rG phi
  have hq : Function.Surjective q := d0o phi F
  obtain ⟨Z, hZ, hreg⟩ := OpenPartialHomeomorph.achc
    e jw.bh2.compatible (4 * (16 : ℝ)) q
    (rwz e d hd phi jw)
  obtain ⟨a, haI, b, hbI, haZ, hbZ, ha, hab, hb⟩ :=
    AddCircle.achf (4 * (16 : ℝ)) hZ
  have l7 : ∀ c ∈ ({(a : C0), (b : C0)} : Set C0), ∀ x : X0, q x = c →
      ∃ (d0 : ℝ) (ell : V3 →ᴬ[ℝ] ℝ) (v : V3)
        (G : OpenPartialHomeomorph X0 V3),
        (d0 : C0) = c ∧ ell.contLinear v = 1 ∧
        x ∈ G.source ∧ ell (G x) = 0 ∧
        (∀ j, (e j).symm.trans G ∈ jz V3) ∧
        (∀ y ∈ G.source, q y = ((ell (G y) + d0 : ℝ) : C0)) ∧
        ∀ y ∈ G.source, q y = c ↔ ell (G y) = 0 := by
    intro c hc x hx
    apply hreg c ?_ x hx
    rcases hc with hc | hc
    · rw [hc]
      exact haZ
    · rw [hc]
      exact hbZ
  obtain ⟨hR, he, cW⟩ := ach9 e jw.bh2.cover
    jw.bh2.compatible (4 * (16 : ℝ)) q ha hab hb l7
  have hcompact (c : C0) : IsCompact (q ⁻¹' {c}) :=
    (isClosed_singleton.preimage q.continuous).isCompact
  have hnonempty (c : C0) : (q ⁻¹' {c}).Nonempty := by
    obtain ⟨x, hx⟩ := hq c
    exact ⟨x, hx⟩
  have hdisjoint : Disjoint (q ⁻¹' {(a : C0)}) (q ⁻¹' {(b : C0)}) := by
    apply disjoint_left.mpr
    intro x hxa hxb
    have hqa : q x = (a : C0) := hxa
    have hqb : q x = (b : C0) := hxb
    have haP : a ∈ Ico (0 : ℝ) (0 + 4 * 16) := ⟨ha.le, by linarith⟩
    have hbP : b ∈ Ico (0 : ℝ) (0 + 4 * 16) := ⟨by linarith, by linarith⟩
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico haP hbP).mp (hqa.symm.trans hqb))
  refine ⟨a, haI, b, hbI, ha, hab, hb, hcompact _, hnonempty _,
    hcompact _, hnonempty _, hdisjoint, hR, he, cW,
    isOpen_interior.isClosed_compl.isCompact, he.dHL,
    he.cLC.trans cW, ?_, ?_, l7⟩
  · exact rwO (4 * (16 : ℝ)) q hq ha hab hb
  · exact rwP (4 * (16 : ℝ)) q hq ha hb
end PoincareMT.aY
end
